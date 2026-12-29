import OMAStatements.S_oeis_a212733

/-!
OEIS A212733 (R. H. Hardin, May 25 2012): Number of 0..2 arrays of length 2*n+3 with sum less than 2*n in any length 2n subsequence (=less than 50% duty cycle).
From Vaclav Kotesovec, Jul 31 2013: Empirical: n*(2*n-1)*(641952*n^5 - 9661256*n^4 + 56355290*n^3 - 158324563*n^2 + 212843323*n - 108787536)*a(n) = (24394176*n^7 - 397299472*n^6 + 2605594692*n^5 - 8806725568*n^4 + 16309249503*n^3 - 16218569485*n^2 + 7794486684*n - 1330045920)*a(n-1) - 9*(14122944*n^7 - 240151568*n^6 + 1667254836*n^5 - 6073887920*n^4 + 12400532871*n^3 - 13948629407*n^2 + 7754485194*n - 1524164040)*a(n-2) + 81*(n-4)*(2*n-7)*(641952*n^5 - 6451496*n^4 + 24129786*n^3 - 40806709*n^2 + 29824803*n - 6932790)*a(n-3) Conjecture: a(n) ~ 27/2*9^n.

Every window contains the middle part of length 2n-k. Count the allowed ends
of length k using two bounds (F2). Reflecting the middle digits then reduces
the count to a linear combination of central trinomial coefficients. The
two-step transition sh2 lets us check the proposed recurrence directly.
-/

namespace OMA.S_oeis_a212733

open Finset Filter Topology


/-- The number of 0..2 arrays of length L with sum m (0 for m < 0). -/
def tri : ℕ → ℤ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | L + 1, m => tri L m + tri L (m - 1) + tri L (m - 2)

lemma tri_zero (m : ℤ) : tri 0 m = if m = 0 then 1 else 0 := rfl

lemma tri_succ (L : ℕ) (m : ℤ) : tri (L + 1) m = tri L m + tri L (m - 1) + tri L (m - 2) := rfl

lemma tri_symm (L : ℕ) (m m' : ℤ) (h : m + m' = 2 * L) : tri L m = tri L m' := by
  induction L generalizing m m' with
  | zero =>
    rw [tri_zero, tri_zero]
    push_cast at h
    split_ifs <;> omega
  | succ L ih =>
    push_cast at h
    rw [tri_succ, tri_succ, ih m (m' - 2) (by omega), ih (m - 1) (m' - 1) (by omega),
      ih (m - 2) m' (by omega)]
    ring

/-- The coefficients of (1 + x + x^2)^L satisfy
(m + 1) c(m + 1) = (L - m) c(m) + (2L - m + 1) c(m - 1). -/
lemma tri_rec (L : ℕ) (m : ℤ) :
    (m + 1) * (tri L (m + 1) : ℤ) = ((L : ℤ) - m) * tri L m + (2 * L - m + 1) * tri L (m - 1) := by
  induction L generalizing m with
  | zero =>
    simp only [tri_zero]
    split_ifs <;> norm_num <;> omega
  | succ L ih =>
    have e1 := ih m
    have e2 := ih (m - 1)
    have e3 := ih (m - 2)
    rw [show m - 1 + 1 = m by ring, show m - 1 - 1 = m - 2 by ring] at e2
    rw [show m - 2 + 1 = m - 1 by ring, show m - 2 - 1 = m - 3 by ring] at e3
    rw [tri_succ, tri_succ, tri_succ]
    rw [show m + 1 - 1 = m by ring, show m + 1 - 2 = m - 1 by ring, show m - 1 - 1 = m - 2 by ring,
      show m - 1 - 2 = m - 3 by ring]
    push_cast
    linear_combination e1 + e2 + e3

-- Split off the first digit.
lemma card_sum (L : ℕ) (m : ℤ) :
    ((univ : Finset (Fin L → Fin 3)).filter
      (fun y => ((∑ i, (y i : ℕ) : ℕ) : ℤ) = m)).card = tri L m := by
  induction L generalizing m with
  | zero =>
    rw [card_filter]
    simp [tri_zero,eq_comm]
  | succ L ih =>
    simp only [card_filter] at ih ⊢
    rw [← (Fin.consEquiv (fun _ : Fin (L+1) => Fin 3)).sum_comp,Fintype.sum_prod_type,tri_succ]
    have e (v : Fin 3) (y : Fin L → Fin 3) :
        ((∑ i, ((Fin.cons v y : Fin (L+1) → Fin 3) i : ℕ) : ℕ) : ℤ) = m ↔
        ((∑ i, (y i : ℕ) : ℕ) : ℤ) = m - (v.val : ℤ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_succ,Fin.cons_zero]
      omega
    simp only [Fin.consEquiv_apply,e,ih,Fin.sum_univ_three]
    simp

abbrev weight {L : ℕ} (y : Fin L → Fin 3) := ∑ i, (y i).val

def Gm (L j : ℕ) := ∑ y : Fin L → Fin 3, if weight y+j < L then 1 else 0

lemma Gm_zero (L : ℕ) : 2*Gm L 0 + tri L L = 3^L := by
  let E := Equiv.arrowCongr (Equiv.refl (Fin L)) (Fin.revPerm : Equiv.Perm (Fin 3))
  have flip (y : Fin L → Fin 3) : weight (E y) + weight y = 2*L := by
    unfold weight
    rw [← sum_add_distrib]
    have q (i : Fin L) : ((E y) i).val + (y i).val = 2 := by
      change (y i).rev.val + _ = 2
      rw [Fin.val_rev]
      omega
    simp [q,mul_comm]
  rw [two_mul,Gm,← card_sum,card_filter]
  conv => lhs; lhs; lhs; rw [← Equiv.sum_comp E]
  rw [← sum_add_distrib,← sum_add_distrib]
  have total : (∑ _ : Fin L → Fin 3, 1 : ℕ) = 3^L := by simp
  rw [← total]
  refine sum_congr rfl (fun y _ => ?_)
  have := flip y
  unfold weight at *
  split_ifs <;> omega

lemma Gm_succ (L j : ℕ) : (Gm L j : ℤ) = Gm L (j+1) + tri L ((L : ℤ)-j-1) := by
  rw [← Nat.cast_add,Nat.cast_inj]
  rw [Gm,Gm,← card_sum,card_filter,← sum_add_distrib]
  refine sum_congr rfl (fun y _ => ?_)
  unfold weight
  split_ifs <;> omega

def T (L : ℕ) (j : ℤ) : ℚ := (tri L (L + j) : ℚ)

lemma T_neg (L : ℕ) (j : ℤ) : T L (-j) = T L j := by
  unfold T
  rw [tri_symm L (L + -j) (L + j) (by ring)]

lemma T_succ0 (L : ℕ) : T (L + 1) 0 = T L 0 + 2 * T L 1 := by
  unfold T
  rw [show ((L + 1 : ℕ) : ℤ) + 0 = (L : ℤ) + 1 by push_cast; ring, tri_succ,
    show (L : ℤ) + 1 - 1 = L + 0 by ring, show (L : ℤ) + 1 - 2 = L + -1 by ring,
    tri_symm L (L + -1) (L + 1) (by ring)]
  push_cast
  ring

lemma T_up (L : ℕ) (j : ℤ) :
    ((L : ℚ) + j + 1) * T L (j + 1) = -(j : ℚ) * T L j + ((L : ℚ) - j + 1) * T L (j - 1) := by
  unfold T
  have h := tri_rec L (L + j)
  rw [show (L : ℤ) + j + 1 = L + (j + 1) by ring, show (L : ℤ) + j - 1 = L + (j - 1) by ring] at h
  have h' := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at h'
  linear_combination h'

lemma T_succ1 (L : ℕ) : ((L : ℚ) + 2) * T (L + 1) 1 = ((L : ℚ) + 1) * (2 * T L 0 + T L 1) := by
  have h2 := T_up L 1
  have hs : T (L + 1) 1 = T L 2 + T L 1 + T L 0 := by
    unfold T
    rw [show ((L + 1 : ℕ) : ℤ) + 1 = (L : ℤ) + 2 by push_cast; ring, tri_succ,
      show (L : ℤ) + 2 - 1 = L + 1 by ring, show (L : ℤ) + 2 - 2 = L + 0 by ring]
    push_cast
    ring
  rw [hs]
  norm_num at h2 ⊢
  linear_combination h2

lemma Gm_eq (L j : ℕ) : (Gm L j : ℚ) = (3 ^ L - T L 0) / 2 - ∑ i ∈ range j, T L (i + 1) := by
  induction j with
  | zero =>
    have h := Gm_zero L
    simp only [sum_range_zero, sub_zero]
    unfold T
    rw [add_zero]
    have h' : ((2 * Gm L 0 + tri L L : ℕ) : ℚ) = ((3 ^ L : ℕ) : ℚ) := by rw [h]
    push_cast at h'
    linarith
  | succ j ih =>
    have h := Gm_succ L j
    have h' : ((Gm L j : ℤ) : ℚ) = ((Gm L (j + 1) + tri L ((L : ℤ) - j - 1) : ℤ) : ℚ) := by rw [h]
    push_cast at h'
    rw [sum_range_succ]
    have hT : (tri L ((L : ℤ) - j - 1) : ℚ) = T L ((j : ℤ) + 1) := by
      rw [← T_neg]
      unfold T
      congr 2
      ring

    linarith


def A {k : ℕ} (p : Fin k → Fin 3 × Fin 3) (i : ℕ) : ℕ :=
  ((univ.filter (fun t : Fin k => i ≤ (t : ℕ))).sum fun t => ((p t).1 : ℕ)) +
    (univ.filter (fun t : Fin k => (t : ℕ) < i)).sum fun t => ((p t).2 : ℕ)

def W {k : ℕ} (p : Fin k → Fin 3 × Fin 3) (c : ℤ) : Prop := ∀ i ≤ k, (A p i : ℤ) ≤ c

instance {k : ℕ} (c : ℤ) : DecidablePred (fun p : Fin k → Fin 3 × Fin 3 => W p c) := fun p => by
  unfold W
  infer_instance

/-- The number of outer pair sequences of length k with every window excess at most c. -/
def F (k : ℕ) (c : ℤ) : ℕ := ((univ : Finset (Fin k → Fin 3 × Fin 3)).filter (fun p => W p c)).card

abbrev Dig (k : ℕ) := Fin k → Fin 3

-- Separate the two ends of length k from the common middle of length L.
lemma ends (n k L : ℕ) (h : k+L=2*n) (u v : Dig k) (y : Dig L) :
    duty n (Fin.append (Fin.append u y) v) ↔
      W (fun i => (u i,v i)) (2*n-1-((∑ j, (y j).val : ℕ) : ℤ)) := by
  let x := Fin.append (Fin.append u y) v
  have e (i : ℕ) (hi : i ≤ k) :
      (∑ t : Fin (k+L+k), if i ≤ t.val ∧ t.val < i+2*n then (x t).val else 0) =
      A (fun j => (u j,v j)) i + ∑ j, (y j).val := by
    rw [Fin.sum_univ_add,Fin.sum_univ_add (a:=k) (b:=L)]
    simp only [x,Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,A,sum_filter]
    have hu (t : Fin k) : (i ≤ t.val ∧ t.val < i+2*n) ↔ i ≤ t.val := by omega
    have hy (t : Fin L) : i ≤ k+t.val ∧ k+t.val < i+2*n := by omega
    have hv (t : Fin k) : (i ≤ k+L+t.val ∧ k+L+t.val < i+2*n) ↔ t.val < i := by omega
    simp only [hu,hy,hv]
    ac_rfl
  simp only [duty,sum_filter,W]
  constructor
  · intro H i hi
    have p := H ⟨i,by omega⟩ (by simp only;omega)
    simp only at p
    rw [e _ hi] at p
    omega
  · intro H i hi
    rw [e _ (by omega)]
    have := H i (by omega)
    omega

lemma count_ends (n k L : ℕ) (h : k+L=2*n) :
    ((univ : Finset (Fin (2*n+k) → Fin 3)).filter (duty n)).card =
      ∑ y : Dig L, F k (2*n-1-((∑ j,(y j).val : ℕ) : ℤ)) := by
  rw [card_filter,← h,← (Fin.appendEquiv (α:=Fin 3) (k+L) k).sum_comp,Fintype.sum_prod_type,
    ← (Fin.appendEquiv (α:=Fin 3) k L).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl (fun y _ => ?_)
  rw [F,card_filter,← (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin 3) (fun _ => Fin 3)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
  change (if duty n (Fin.append (Fin.append u y) v) then 1 else 0) = _
  split_ifs with h₁ h₂ h₃ <;> try rfl
  · exact (h₂ ((ends n k L h u v y).mp h₁)).elim
  · exact (h₁ ((ends n k L h u v y).mpr h₃)).elim

lemma A_zero {k : ℕ} (p : Fin k → Fin 3 × Fin 3) : A p 0 = ∑ t, ((p t).1 : ℕ) := by
  unfold A
  rw [filter_true_of_mem (fun t _ => Nat.zero_le _),
    filter_false_of_mem (fun t _ => Nat.not_lt_zero _), sum_empty, add_zero]

lemma A_cons_succ {k : ℕ} (q : Fin 3 × Fin 3) (p : Fin k → Fin 3 × Fin 3) (i : ℕ) :
    A (Fin.cons q p : Fin (k + 1) → Fin 3 × Fin 3) (i + 1) = (q.2 : ℕ) + A p i := by
  unfold A
  rw [sum_filter, sum_filter, sum_filter, sum_filter, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, add_le_add_iff_right,
    add_lt_add_iff_right]
  split_ifs <;> omega

lemma W_cons {k : ℕ} (q : Fin 3 × Fin 3) (p : Fin k → Fin 3 × Fin 3) (c : ℤ) :
    W (Fin.cons q p : Fin (k + 1) → Fin 3 × Fin 3) c ↔
      ((q.1 : ℕ) : ℤ) + ((∑ t, ((p t).1 : ℕ) : ℕ) : ℤ) ≤ c ∧ W p (c - (q.2 : ℕ)) := by
  unfold W
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · have := h 0 (Nat.zero_le _)
      rw [A_zero, Fin.sum_univ_succ] at this
      simp only [Fin.cons_zero, Fin.cons_succ] at this
      push_cast at this ⊢
      linarith
    · have := h (i + 1) (by omega)
      rw [A_cons_succ] at this
      push_cast at this
      linarith
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero =>
      rw [A_zero, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      push_cast at h0 ⊢
      linarith
    | succ i =>
      rw [A_cons_succ]
      have := h i (by omega)
      push_cast at this ⊢
      linarith

-- Counting the first pair gives a recurrence in two upper bounds.
def F2 : ℕ → ℤ → ℤ → ℕ
  | 0, a, b => if 0 ≤ a ∧ 0 ≤ b then 1 else 0
  | k+1, a, b => ∑ q : Fin 3 × Fin 3, F2 k (min a b - (q.1.val : ℤ)) (b - q.2.val)

lemma card_F2 (k : ℕ) (a b : ℤ) :
    ((univ : Finset (Fin k → Fin 3 × Fin 3)).filter
      (fun p => ((∑ t, ((p t).1 : ℕ) : ℕ) : ℤ) ≤ a ∧ W p b)).card = F2 k a b := by
  induction k generalizing a b with
  | zero =>
    rw [card_filter,F2]
    simp [W,A]
  | succ k ih =>
    simp only [card_filter] at ih ⊢
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Fin 3 × Fin 3)).sum_comp,Fintype.sum_prod_type,F2]
    refine sum_congr rfl (fun q _ => ?_)
    rw [← ih]
    refine sum_congr rfl (fun p _ => ?_)
    split_ifs with h₁ h₂ h₃ <;> try rfl
    all_goals
      simp only [Fin.consEquiv_apply,Fin.sum_univ_succ (n:=k),Fin.cons_zero,Fin.cons_succ] at h₁
    · have hw := (W_cons q p b).mp h₁.2
      exact (h₂ ⟨by have := h₁.1; have := hw.1; omega,hw.2⟩).elim
    · have := h₃.1
      exact (h₁ ⟨by omega,(W_cons q p b).mpr ⟨by omega,h₃.2⟩⟩).elim

lemma F_eq (k : ℕ) (c : ℤ) : F k c = F2 k c c := by
  rw [← card_F2]
  unfold F
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    refine ⟨?_, h⟩
    have := h 0 (Nat.zero_le _)
    rw [A_zero] at this
    exact this
  · exact fun h => h.2

lemma A_le {k : ℕ} (p : Fin k → Fin 3 × Fin 3) (i : ℕ) : A p i ≤ 2 * k := by
  unfold A
  have h1 : ((univ.filter (fun t : Fin k => i ≤ (t : ℕ))).sum fun t => ((p t).1 : ℕ)) ≤
      (univ.filter (fun t : Fin k => i ≤ (t : ℕ))).card • 2 :=
    sum_le_card_nsmul _ _ _ (fun t _ => by have := (p t).1.isLt; omega)
  have h2 : ((univ.filter (fun t : Fin k => (t : ℕ) < i)).sum fun t => ((p t).2 : ℕ)) ≤
      (univ.filter (fun t : Fin k => (t : ℕ) < i)).card • 2 :=
    sum_le_card_nsmul _ _ _ (fun t _ => by have := (p t).2.isLt; omega)
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun t : Fin k => i ≤ (t : ℕ))
  simp only [not_le, card_univ, Fintype.card_fin] at h3
  simp only [smul_eq_mul] at h1 h2
  omega

lemma F_big (k : ℕ) (c : ℤ) (hc : 2 * (k : ℤ) ≤ c) : F k c = 9 ^ k := by
  unfold F
  rw [filter_true_of_mem (fun p _ i _ => by have := A_le p i; omega), card_univ,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

lemma F_neg (k : ℕ) (c : ℤ) (hc : c < 0) : F k c = 0 := by
  unfold F
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p _ hp
  have := hp 0 (Nat.zero_le _)
  omega

lemma a_split (k n : ℕ) (hk : k ≤ 2 * n) :
    ((univ : Finset (Fin (2 * n + k) → Fin 3)).filter (duty n)).card =
      9 ^ k * Gm (2 * n - k) k +
        ∑ c ∈ range (2 * k), F k c * tri (2 * n - k) (2 * (n : ℤ) - 1 - c) := by
  simp only [count_ends n k (2*n-k) (by omega),Gm,← card_sum,card_filter,mul_sum]
  rw [sum_comm (s:=range (2*k)),← sum_add_distrib]
  refine sum_congr rfl (fun y _ => ?_)
  let m := weight y
  change F k (2*n-1-(m:ℤ)) = 9^k*(if m+k < 2*n-k then 1 else 0) +
    ∑ c ∈ range (2*k), F k c * (if (m:ℤ) = 2*n-1-c then 1 else 0)
  by_cases h : m+2*k < 2*n
  · rw [F_big k _ (by omega),if_pos (by omega),
      sum_eq_zero (fun c hc => by rw [mem_range] at hc; rw [if_neg (by omega),mul_zero])]
    simp
  rw [if_neg (by omega),mul_zero,zero_add]
  by_cases h' : 2*n ≤ m
  · rw [F_neg k _ (by omega),sum_eq_zero (fun c _ => by rw [if_neg (by omega),mul_zero])]
  rw [sum_eq_single (2*n-1-m)]
  · rw [if_pos (by omega),mul_one,show ((2*n-1-m : ℕ):ℤ) = 2*n-1-m by omega]
  · intro c _ hc
    rw [if_neg (by omega),mul_zero]
  · intro hc
    rw [mem_range] at hc
    omega

lemma tri_T (B : ℕ) (m j : ℤ) (h : m = (B : ℤ) + j) : (tri B m : ℚ) = T B j := by
  unfold T
  rw [h]

lemma T_nonneg (L : ℕ) (j : ℤ) : 0 ≤ T L j := by
  unfold T
  positivity

lemma T_pascal (L : ℕ) (j : ℤ) : T L (j + 1) ≤ T (L + 1) j := by
  unfold T
  rw [show ((L + 1 : ℕ) : ℤ) + j = (L : ℤ) + (j + 1) by push_cast; ring, tri_succ]
  push_cast
  have h1 : (0 : ℚ) ≤ (tri L (L + (j + 1) - 1) : ℚ) := by positivity
  have h2 : (0 : ℚ) ≤ (tri L (L + (j + 1) - 2) : ℚ) := by positivity
  linarith

lemma T0_mono (L d : ℕ) : T L 0 ≤ T (L + d) 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, T_succ0]
    have := T_nonneg (L + d) 1
    linarith

lemma T_le_top (L j d : ℕ) (hj : j ≤ d) : T L j ≤ T (L + d) 0 := by
  induction j generalizing L d with
  | zero =>
    exact T0_mono L d
  | succ j ih =>
    have h1 := T_pascal L j
    have h2 := ih (L + 1) (d - 1) (by omega)
    rw [show L + 1 + (d - 1) = L + d by omega] at h2
    push_cast
    linarith

lemma central (L : ℕ) :
    ((L : ℚ) + 2) * T (L + 2) 0 = (2 * L + 3) * T (L + 1) 0 + 3 * (L + 1) * T L 0 := by
  have h1 := T_succ0 (L + 1)
  have h2 := T_succ1 L
  have h3 := T_succ0 L
  rw [show L + 1 + 1 = L + 2 by ring] at h1
  linear_combination ((L : ℚ) + 2) * h1 + 2 * h2 - ((L : ℚ) + 1) * h3

/-- The central trinomial coefficients are o(3^L). -/
lemma P_tendsto : Tendsto (fun L : ℕ => (T L 0 : ℝ) / 3 ^ L) atTop (𝓝 0) := by
  set P : ℕ → ℝ := fun L => (T L 0 : ℝ) / 3 ^ L with hP
  have hpos : ∀ L, 0 ≤ P L := fun L => div_nonneg (by exact_mod_cast T_nonneg L 0) (by positivity)
  have hq : ∀ L, P L * 3 ^ L = T L 0 := fun L => div_mul_cancel₀ _ (by positivity)
  have hR : ∀ L : ℕ, 3 * ((L : ℝ) + 2) * P (L + 2) = (2 * L + 3) * P (L + 1) + (L + 1) * P L := by
    intro L
    have h := central L
    rify at h
    have q0 := hq L
    have q1 := hq (L + 1)
    have q2 := hq (L + 2)
    rw [pow_succ] at q1
    rw [pow_succ, pow_succ] at q2
    apply mul_right_cancel₀ (show (3 : ℝ) ^ L * 3 ≠ 0 by positivity)
    linear_combination ((L : ℝ) + 2) * q2 - (2 * L + 3) * q1 - 3 * ((L : ℝ) + 1) * q0 + h
  have hP0 : P 0 = 1 := by
    simp only [hP, T, tri_zero]
    norm_num
  have hP1 : P 1 = 1 / 3 := by
    simp only [hP, T, tri_succ, tri_zero]
    norm_num
  have hS : ∀ L : ℕ, P (L + 1) ≤ P L ∧ (3 * (L : ℝ) + 1) * P L ≤ 3 * (L + 1) * P (L + 1) := by
    intro L
    induction L with
    | zero =>
      rw [hP0, show (0 : ℕ) + 1 = 1 from rfl, hP1]
      norm_num
    | succ L ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hr := hR L
      have hp0 := hpos L
      have hp1 := hpos (L + 1)
      have hL : (0 : ℝ) ≤ L := by positivity
      push_cast
      rw [show L + 1 + 1 = L + 2 by ring]
      have key : ((L : ℝ) + 1) * P L ≤ ((L : ℝ) + 3) * P (L + 1) := by
        nlinarith [mul_le_mul_of_nonneg_left ih2 (show (0 : ℝ) ≤ L + 1 by positivity)]
      constructor
      · nlinarith
      · nlinarith
  have hD : ∀ L : ℕ, 3 * ((L : ℝ) + 2) * P (L + 2) ≤ (3 * L + 4) * P L := by
    intro L
    have := hR L
    have := (hS L).1
    nlinarith [hpos L, hpos (L + 1)]
  have hQ : ∀ L : ℕ, ((L : ℝ) + 2) * P L ^ 3 ≤ 2 ∧ ((L : ℝ) + 3) * P (L + 1) ^ 3 ≤ 2 := by
    intro L
    induction L with
    | zero =>
      rw [hP0, show (0 : ℕ) + 1 = 1 from rfl, hP1]
      norm_num
    | succ L ih =>
      refine ⟨by push_cast; linarith [ih.2], ?_⟩
      have hd := hD L
      have ha := hpos (L + 2)
      have hb := hpos L
      have hL : (0 : ℝ) ≤ L := by positivity
      have h1 : P (L + 2) ≤ (3 * L + 4) / (3 * L + 6) * P L := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      have h2 : P (L + 2) ^ 3 ≤ ((3 * L + 4) / (3 * L + 6)) ^ 3 * P L ^ 3 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ ha h1 3
      have h3 : ((L : ℝ) + 4) * ((3 * L + 4) / (3 * L + 6)) ^ 3 ≤ L + 2 := by
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (L : ℝ), mul_nonneg hL (sq_nonneg (L : ℝ))]
      have h4 : ((L : ℝ) + 4) * P (L + 2) ^ 3 ≤ ((L : ℝ) + 2) * P L ^ 3 := by
        calc ((L : ℝ) + 4) * P (L + 2) ^ 3
            ≤ ((L : ℝ) + 4) * (((3 * L + 4) / (3 * L + 6)) ^ 3 * P L ^ 3) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (((L : ℝ) + 4) * ((3 * L + 4) / (3 * L + 6)) ^ 3) * P L ^ 3 := by ring
          _ ≤ ((L : ℝ) + 2) * P L ^ 3 := mul_le_mul_of_nonneg_right h3 (by positivity)
      push_cast
      rw [show L + 1 + 1 = L + 2 by ring]
      linarith [ih.1]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε ^ 3)
  refine ⟨N, fun L hL => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpos L)]
  by_contra h
  have h1 : ε ^ 3 ≤ P L ^ 3 := pow_le_pow_left₀ hε.le (not_lt.mp h) 3
  have h2 : (2 : ℝ) / ε ^ 3 < L + 2 := by
    have : (N : ℝ) ≤ L := Nat.cast_le.mpr hL
    linarith
  rw [div_lt_iff₀ (by positivity)] at h2
  have h3 := (hQ L).1
  nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ L + 2 by positivity)]

lemma T2 (L : ℕ) : T L 2 = (((L : ℚ)) * T L 0 + (-1) * T L 1) / (((L : ℚ) + 2)) := by
  have h := T_up L 1
  rw [eq_div_iff (by positivity)]
  norm_num at h
  linear_combination h

lemma T3 (L : ℕ) : T L 3 = ((-2 * (L : ℚ)) * T L 0 + ((L : ℚ) + (L : ℚ) ^ 2) * T L 1) / (((L : ℚ) + 2) * ((L : ℚ) + 3)) := by
  have h := T_up L 2
  have e : T L 3 = (-2 * T L 2 + ((L : ℚ) - 1) * T L 1) / ((L : ℚ) + 3) := by
    rw [eq_div_iff (by positivity)]
    norm_num at h
    linear_combination h
  rw [e, T2 L]
  field_simp
  ring

lemma sh1 (L : ℕ) : T (L + 1) 0 = T L 0 + 2 * T L 1 ∧
    T (L + 1) 1 = ((2 + 2 * (L : ℚ)) * T L 0 + (1 + (L : ℚ)) * T L 1) / (((L : ℚ) + 2)) := by
  refine ⟨T_succ0 L, ?_⟩
  rw [eq_div_iff (by positivity)]
  linear_combination T_succ1 L

lemma sh2 (L : ℕ) : T (L + 2) 0 = ((6 + 5 * (L : ℚ)) * T L 0 + (6 + 4 * (L : ℚ)) * T L 1) / (((L : ℚ) + 2)) ∧
      T (L + 2) 1 = ((6 + 4 * (L : ℚ)) * T L 0 + (9 + 5 * (L : ℚ)) * T L 1) / (((L : ℚ) + 3)) := by
  obtain ⟨a1, b1⟩ := sh1 (L + 1)
  obtain ⟨a0, b0⟩ := sh1 L
  rw [show L + 1 + 1 = L + 2 by ring] at a1 b1
  rw [a1, b1, a0, b0]
  push_cast
  constructor
  · field_simp
    ring
  · field_simp
    ring

def ts (L : ℕ) : ℚ := (-(577 / 2)) * T L 0 + (-483) * T L 1 + (-262) * T L 2 + (-81) * T L 3

lemma ts_eq (L : ℕ) : ts L = ((-1731 - (4133 / 2) * (L : ℚ) - (1101 / 2) * (L : ℚ) ^ 2) * T L 0 + (-2112 - 2234 * (L : ℚ) - 564 * (L : ℚ) ^ 2) * T L 1) / (((L : ℚ) + 2) * ((L : ℚ) + 3)) := by
  unfold ts
  rw [T3 L, T2 L]
  field_simp
  ring

lemma Fv : F 3 0 = 1 ∧ F 3 1 = 13 ∧ F 3 2 = 76 ∧ F 3 3 = 233 ∧ F 3 4 = 466 ∧ F 3 5 = 648 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [F_eq] <;> decide +kernel

/-- a(n) = 3^k 9^n / 2 + ts (2n - k). -/
lemma rep (n : ℕ) (hn : 3 ≤ 2 * n) : (a n : ℚ) = 3 ^ 3 / 2 * 9 ^ n + ts (2 * n - 3) := by
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := Fv
  have h := a_split 3 n hn
  have h' : (a n : ℚ) = ((9 ^ 3 * Gm (2 * n - 3) 3 + ∑ c ∈ range (2 * 3),
      F 3 c * tri (2 * n - 3) (2 * (n : ℤ) - 1 - c) : ℕ) : ℚ) := by
    unfold a
    rw [h]
  rw [h']
  push_cast
  rw [sum_congr rfl (fun c _ => by
    rw [tri_T (2 * n - 3) (2 * (n : ℤ) - 1 - c) (3 - 1 - c) (by omega)]), Gm_eq]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  norm_num [f0, f1, f2, f3, f4, f5, T_neg]
  have h3 : (3 : ℚ) ^ (2 * n - 3) * 3 ^ 3 = 9 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hn, pow_mul]
    norm_num
  unfold ts
  linear_combination ((3 : ℚ) ^ 3 / 2) * h3

lemma controls : a 1 = 13 ∧ a 2 = 322 ∧ a 3 = 4057 ∧ a 4 = 43050 := by
  refine ⟨by decide +kernel,?_,?_,?_⟩
  all_goals
    qify
    rw [rep _ (by decide)]
    norm_num [ts,T,tri]

end OMA.S_oeis_a212733

open Finset Filter Topology OMA.S_oeis_a212733 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a212733.main := by
  constructor
  · intro n hn
    rcases (show n = 4 ∨ 5 ≤ n by omega) with rfl | hn
    · obtain ⟨c1, c2, c3, c4⟩ := controls
      norm_num [c1, c2, c3, c4]
    have r0 := rep n (by omega)
    have r1 := rep (n - 1) (by omega)
    have r2 := rep (n - 2) (by omega)
    have r3 := rep (n - 3) (by omega)
    obtain ⟨x, hx⟩ : ∃ x, 2*n-3 = x+6 := ⟨2*n-3-6,by omega⟩
    rw [hx] at r0
    rw [show 2*(n-1)-3=x+4 by omega] at r1
    rw [show 2*(n-2)-3=x+2 by omega] at r2
    rw [show 2*(n-3)-3=x by omega] at r3
    have hq : (n : ℚ) = ((x : ℚ)+9)/2 := by
      have he : 2*n=x+9 := by omega
      qify at he
      linarith
    qify
    rw [r0,r1,r2,r3,hq]
    have hn' : ∀ m ≤ 3, (9:ℚ)^(n-m) = 9^(n-3)*9^(3-m) := by
      intro m hm
      rw [← pow_add,show n-3+(3-m) = n-m by omega]
    rw [show (9:ℚ)^n = 9^(n-3)*9^3 from hn' 0 (by decide),hn' 1 (by decide),hn' 2 (by decide)]
    rw [ts_eq,ts_eq,ts_eq,ts_eq]
    rw [(sh2 (x+4)).1,(sh2 (x+4)).2,(sh2 (x+2)).1,(sh2 (x+2)).2,(sh2 x).1,(sh2 x).2]
    simp only [Nat.reduceSub,Nat.cast_add,Nat.cast_ofNat]
    field_simp
    ring
  · apply Asymptotics.isEquivalent_of_tendsto_one
    have hb : ∀ n : ℕ, 2 ≤ n →
        |(a n : ℝ) / (27 / 2 * 9 ^ n) - 1| ≤ (743 / 9) * ((T (2 * n) 0 : ℝ) / 3 ^ (2 * n)) := by
      intro n hn
      have r := rep n (by omega)
      have hT : ∀ j : ℕ, j ≤ 3 → T (2 * n - 3) j ≤ T (2 * n) 0 := by
        intro j hj
        have := T_le_top (2 * n - 3) j 3 hj
        rwa [show 2 * n - 3 + 3 = 2 * n by omega] at this
      have t0 := hT 0 (by norm_num)
      have z0 := T_nonneg (2 * n - 3) 0
      have t1 := hT 1 (by norm_num)
      have z1 := T_nonneg (2 * n - 3) 1
      have t2 := hT 2 (by norm_num)
      have z2 := T_nonneg (2 * n - 3) 2
      have t3 := hT 3 (by norm_num)
      have z3 := T_nonneg (2 * n - 3) 3
      rify at r t0 z0 t1 z1 t2 z2 t3 z3
      rw [r,show (9 : ℝ) ^ n = 3 ^ (2*n) by rw [pow_mul]; norm_num, abs_le]
      unfold ts
      push_cast at *
      constructor <;> field_simp <;> linarith
    have hp : Tendsto (fun n : ℕ => (T (2 * n) 0 : ℝ) / 3 ^ (2 * n)) atTop (𝓝 0) :=
      P_tendsto.comp (tendsto_atTop_atTop.2 fun b => ⟨b, fun m hm => by omega⟩)
    have h0 : Tendsto (fun n : ℕ => (a n : ℝ) / (27 / 2 * 9 ^ n) - 1) atTop (𝓝 0) := by
      have hp' := hp.const_mul ((743 / 9) : ℝ)
      rw [mul_zero] at hp'
      refine squeeze_zero_norm' ?_ hp'
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [Real.norm_eq_abs]
      exact hb n hn
    have h1 := h0.add_const 1
    simp only [sub_add_cancel, zero_add] at h1
    exact h1
