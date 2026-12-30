import OMAStatements.S_oeis_a225034

-- Credit: @mbilenko03 (first-letter recurrence and coefficient identity)
-- Credit: @StarrySky123123 (two-state diagonal recurrence)
-- Source: https://oeis.org/A225034
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/14261

/-!
The count W n k is the number of words with n+1 ones and at most k zeros.
The diagonal is A n = W n (n+1). The preceding entry B n = W n n
gives a closed pair of first-order recurrences. The identity
W n (n+2) = 2 * A n follows by subtracting neighbouring instances
of the coefficient relation.
-/

namespace OMA.S_oeis_a225034

def V (n z : ℕ) : Set (List Bool) :=
  {w | w.count true = n ∧ w.count false = z ∧ ¬ [true, false, true] <:+: w}

def Tset (n z : ℕ) : Set (List Bool) := {w | w ∈ V n z ∧ w.head? = some true}

noncomputable def N (n z : ℕ) : ℕ := (V n z).ncard
noncomputable def T (n z : ℕ) : ℕ := (Tset n z).ncard

lemma len_eq (w : List Bool) : w.length = w.count true + w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.length_cons, ih]; cases b <;> simp <;> omega

lemma V_fin (n z : ℕ) : (V n z).Finite :=
  (List.finite_length_eq Bool (n + z)).subset (fun w hw => by
    simp only [Set.mem_ofPred_eq]; rw [len_eq, hw.1, hw.2.1])

lemma T_fin (n z : ℕ) : (Tset n z).Finite := (V_fin n z).subset (fun _ hw => hw.1)

lemma inf_false (w : List Bool) :
    [true, false, true] <:+: (false :: w) ↔ [true, false, true] <:+: w := by
  rw [List.infix_cons_iff]; simp

lemma inf_true (w : List Bool) :
    [true, false, true] <:+: (true :: w) ↔ ([false, true] <+: w ∨ [true, false, true] <:+: w) := by
  rw [List.infix_cons_iff, List.cons_prefix_cons]; simp

lemma cons_inj (b : Bool) : Function.Injective (List.cons b) := fun _ _ h => List.cons_injective h

-- FA
lemma V_succ (n z : ℕ) : V n (z+1) = Tset n (z+1) ∪ (List.cons false) '' V n z := by
  ext w
  simp only [Tset, V, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases w with _ | ⟨b, w⟩
    · simp at h2
    · cases b
      · right; refine ⟨w, ⟨?_, ?_, ?_⟩, rfl⟩
        · simpa [List.count_cons] using h1
        · simpa [List.count_cons] using h2
        · exact fun h => h3 ((inf_false w).2 h)
      · left; exact ⟨⟨h1, h2, h3⟩, rfl⟩
  · rintro (⟨h, -⟩ | ⟨w', ⟨h1, h2, h3⟩, rfl⟩)
    · exact h
    · refine ⟨?_, ?_, ?_⟩
      · simpa [List.count_cons] using h1
      · simp [h2]
      · rw [inf_false]; exact h3

lemma FA (n z : ℕ) : N n (z+1) = N n z + T n (z+1) := by
  unfold N T
  rw [V_succ, Set.ncard_union_eq _ (T_fin _ _) ((V_fin _ _).image _),
    Set.ncard_image_of_injective _ (cons_inj false)]
  · ring
  · rw [Set.disjoint_left]
    rintro w ⟨-, hw⟩ ⟨w', -, rfl⟩
    simp at hw

lemma FA0 (n : ℕ) : N (n+1) 0 = T (n+1) 0 := by
  unfold N T
  congr 1
  ext w
  simp only [Tset, Set.mem_ofPred_eq, iff_self_and]
  rintro ⟨h1, h2, -⟩
  rcases w with _ | ⟨b, w⟩
  · simp at h1
  · cases b
    · simp at h2
    · rfl

lemma T_zero (z : ℕ) : T 0 z = 0 := by
  unfold T
  rw [Set.ncard_eq_zero (T_fin _ _)]
  ext w
  simp only [Tset, V, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨h1, -, -⟩, h⟩
  rcases w with _ | ⟨b, w⟩
  · simp at h
  · simp at h; subst h; simp at h1

lemma N_zero (z : ℕ) : N 0 z = 1 := by
  induction z with
  | zero =>
    unfold N
    rw [Set.ncard_eq_one]
    refine ⟨[], ?_⟩
    ext w
    simp only [V, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, -⟩
      have := len_eq w
      rw [h1, h2] at this
      exact List.eq_nil_of_length_eq_zero this
    · rintro rfl; simp
  | succ z ih => rw [FA, ih, T_zero]

-- Tset (n+1) z = cons true '' {w ∈ V n z | ¬ [false,true] <+: w}
lemma T_succ (n z : ℕ) :
    Tset (n+1) z = (List.cons true) '' {w | w ∈ V n z ∧ ¬ [false, true] <+: w} := by
  ext w
  simp only [Tset, V, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    rcases w with _ | ⟨b, w⟩
    · simp at h4
    · simp at h4; subst h4
      rw [inf_true] at h3
      refine ⟨w, ⟨⟨?_, ?_, fun h => h3 (Or.inr h)⟩, fun h => h3 (Or.inl h)⟩, rfl⟩
      · simpa [List.count_cons] using h1
      · simpa [List.count_cons] using h2
  · rintro ⟨w', ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
    · simp [h1]
    · simpa [List.count_cons] using h2
    · rw [inf_true]; rintro (h | h)
      · exact h4 h
      · exact h3 h

lemma P_succ (n z : ℕ) :
    {w | w ∈ V n (z+1) ∧ [false, true] <+: w} = (List.cons false) '' Tset n z := by
  ext w
  simp only [Tset, V, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    rcases w with _ | ⟨b, w⟩
    · simp at h4
    · rw [List.cons_prefix_cons] at h4
      obtain ⟨rfl, h4⟩ := h4
      refine ⟨w, ⟨⟨?_, ?_, fun h => h3 ((inf_false w).2 h)⟩, ?_⟩, rfl⟩
      · simpa [List.count_cons] using h1
      · simpa [List.count_cons] using h2
      · rcases w with _ | ⟨c, w⟩
        · simp at h4
        · rw [List.cons_prefix_cons] at h4; rw [h4.1]; rfl
  · rintro ⟨w', ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simpa [List.count_cons] using h1
    · simp [h2]
    · rw [inf_false]; exact h3
    · rcases w' with _ | ⟨c, w'⟩
      · simp at h4
      · simp at h4; subst h4; simp

lemma P_zero (n : ℕ) : {w | w ∈ V n 0 ∧ [false, true] <+: w} = ∅ := by
  ext w
  simp only [V, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨-, h2, -⟩, h4⟩
  rcases w with _ | ⟨b, w⟩
  · simp at h4
  · rw [List.cons_prefix_cons] at h4
    obtain ⟨rfl, -⟩ := h4
    simp at h2

lemma split_card (n z : ℕ) :
    ({w | w ∈ V n z ∧ ¬ [false, true] <+: w}).ncard + ({w | w ∈ V n z ∧ [false, true] <+: w}).ncard
      = N n z := by
  unfold N
  have : {w | w ∈ V n z ∧ ¬ [false, true] <+: w} = V n z \ {w | w ∈ V n z ∧ [false, true] <+: w} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; tauto
  rw [this]
  exact Set.ncard_sdiff_add_ncard_of_subset (fun _ hw => hw.1) (V_fin n z)

lemma FB (n z : ℕ) : T (n+1) (z+1) + T n z = N n (z+1) := by
  rw [← split_card, P_succ, Set.ncard_image_of_injective _ (cons_inj false)]
  unfold T
  rw [T_succ, Set.ncard_image_of_injective _ (cons_inj true)]

lemma FB0 (n : ℕ) : T (n+1) 0 = N n 0 := by
  rw [← split_card, P_zero, Set.ncard_empty, add_zero]
  unfold T
  rw [T_succ, Set.ncard_image_of_injective _ (cons_inj true)]


noncomputable def Sn (n k : ℕ) : ℕ := ∑ z ∈ Finset.range (k+1), N (n+1) z

noncomputable def W (n : ℕ) (k : ℤ) : ℤ := if k < 0 then 0 else (Sn n k.toNat : ℤ)

lemma W_nat (n j : ℕ) : W n j = Sn n j := by simp [W]

lemma W_neg (n : ℕ) (k : ℤ) (h : k < 0) : W n k = 0 := by simp [W, h]

lemma Sn_succ (n j : ℕ) : Sn n (j+1) = Sn n j + N (n+1) (j+1) := by
  simp [Sn, Finset.sum_range_succ]

lemma Sn_zero (n : ℕ) : Sn n 0 = N (n+1) 0 := by simp [Sn]

lemma N_one (z : ℕ) : N 1 z = z + 1 := by
  induction z with
  | zero => rw [FA0 0, FB0 0, N_zero]
  | succ z ih =>
    have h : T 1 (z+1) + T 0 z = N 0 (z+1) := FB 0 z
    rw [T_zero, N_zero] at h
    rw [FA, ih]; omega

lemma W0 (k : ℤ) (hk : -2 ≤ k) : 2 * W 0 k = (k+1)*(k+2) := by
  rcases lt_or_ge k 0 with h | h
  · rw [W_neg _ _ h]
    have : k = -1 ∨ k = -2 := by omega
    rcases this with rfl | rfl <;> norm_num
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
    rw [W_nat]
    induction j with
    | zero => simp [Sn_zero, N_one]
    | succ j ih =>
      rw [Sn_succ, N_one]; push_cast
      have := ih (by omega) (by omega)
      linear_combination this

lemma KN0 (n : ℕ) : N (n+2) 0 = Sn n 0 := by
  rw [Sn_zero, show N (n+2) 0 = T (n+2) 0 from FA0 (n+1), show T (n+2) 0 = N (n+1) 0 from FB0 (n+1)]

lemma KN (n j : ℕ) : N (n+2) (j+1) + N (n+1) j = Sn n (j+1) := by
  induction j with
  | zero =>
    have h1 : T (n+2) 1 + T (n+1) 0 = N (n+1) 1 := FB (n+1) 0
    have h2 : N (n+2) 1 = N (n+2) 0 + T (n+2) 1 := FA (n+2) 0
    have h3 := KN0 n
    have h4 : N (n+1) 0 = T (n+1) 0 := FA0 n
    have h5 := Sn_succ n 0
    simp only [Nat.zero_add] at *
    omega
  | succ j ih =>
    have h1 : T (n+2) (j+2) + T (n+1) (j+1) = N (n+1) (j+2) := FB (n+1) (j+1)
    have h2 : N (n+2) (j+2) = N (n+2) (j+1) + T (n+2) (j+2) := FA (n+2) (j+1)
    have h4 : N (n+1) (j+1) = N (n+1) j + T (n+1) (j+1) := FA (n+1) j
    have h5 : Sn n (j+2) = Sn n (j+1) + N (n+1) (j+2) := Sn_succ n (j+1)
    show N (n+2) (j+2) + N (n+1) (j+1) = Sn n (j+2)
    omega

/-- A coefficient of the first difference is an exact zero count. -/
lemma diff (n j : ℕ) : W n j - W n ((j:ℤ)-1) = N (n+1) j := by
  cases j with
  | zero => rw [W_nat, W_neg _ _ (by norm_num), Sn_zero, sub_zero]
  | succ j =>
    rw [show ((j+1 : ℕ) : ℤ) - 1 = j by omega,W_nat,W_nat,Sn_succ]
    push_cast
    omega

lemma D_rel (n : ℕ) (k : ℤ) :
    W (n+1) k - W (n+1) (k-1) = W n k - W n (k-1) + W n (k-2) := by
  by_cases neg : k < 0
  · simp only [W_neg _ k neg,W_neg _ (k-1) (by omega),W_neg _ (k-2) (by omega)]
    norm_num
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat,by omega⟩
  rw [diff,W_nat]
  cases j with
  | zero => rw [W_neg _ _ (by norm_num), W_neg _ _ (by norm_num), KN0]; ring
  | succ j =>
    have h := diff n j
    have g := KN n j
    rw [show n+1+1 = n+2 from rfl]
    rw [show ((j+1 : ℕ) : ℤ) - 1 = j by omega,
        show ((j+1 : ℕ) : ℤ) - 2 = (j:ℤ)-1 by omega]
    omega

noncomputable def Rel (n : ℕ) (k : ℤ) : ℤ :=
  (k+1) * W n (k+1) - 2*k * W n k + 2*(k-1) * W n (k-1) - (k-2) * W n (k-2) - 3 * W n k
    - (2*(n:ℤ)-3) * W n (k-1) - (3-(n:ℤ)) * W n (k-2)

lemma Rel_low (n : ℕ) (k : ℤ) (hk : k ≤ -2) : Rel n k = 0 := by
  unfold Rel
  rw [W_neg _ _ (by omega), W_neg _ _ (by omega), W_neg _ _ (by omega), W_neg _ _ (by omega)]
  ring

lemma Rel_base (k : ℤ) : Rel 0 k = 0 := by
  rcases lt_or_ge k 0 with h | h
  · rcases lt_or_ge k (-1) with h' | h'
    · exact Rel_low _ _ (by omega)
    · have : k = -1 := by omega
      subst this; unfold Rel
      rw [W_neg 0 (-1) (by norm_num), W_neg 0 (-1-1) (by norm_num), W_neg 0 (-1-2) (by norm_num)]; ring
  · have h1 := W0 (k+1) (by omega)
    have h2 := W0 k (by omega)
    have h3 := W0 (k-1) (by omega)
    have h4 := W0 (k-2) (by omega)
    have : 2 * Rel 0 k = 0 := by
      unfold Rel
      push_cast
      linear_combination (k+1) * h1 - (2*k+3) * h2 + (2*k+1) * h3 - (k+1) * h4
    omega

lemma Rel_zero : ∀ n k, Rel n k = 0
  | 0, k => Rel_base k
  | n+1, k => by
    have step : ∀ k : ℤ, Rel (n+1) k = Rel (n+1) (k-1) := by
      intro k
      have d1 := D_rel n (k-2)
      have d2 := D_rel n (k-1)
      have d3 := D_rel n k
      have d4 := D_rel n (k+1)
      have r1 := Rel_zero n (k-2)
      have r2 := Rel_zero n (k-1)
      have r3 := Rel_zero n k
      unfold Rel at *
      push_cast at *
      ring_nf at *
      linear_combination (↑n+1-k) * d1 + (2*k-2*↑n-2) * d2 + (-2*k-2) * d3 + (k+1) * d4
        + r1 - r2 + r3
    rcases le_or_gt k (-2) with h | h
    · exact Rel_low _ _ h
    · induction k, (show (-2:ℤ) ≤ k by omega) using Int.leInduction with
      | base => exact Rel_low _ _ le_rfl
      | succ k hk ih =>
        rw [step, show k + 1 - 1 = k by ring]
        rcases eq_or_lt_of_le hk with h' | h'
        · rw [← h']; exact Rel_low _ _ le_rfl
        · exact ih (by omega)

/-- On the first two diagonals the coefficient identity loses
one term. Its difference with the preceding row then gives a
factor n+1. No polynomial elimination at distant indices is needed. -/
lemma twice (n : ℕ) :
    W n ((n:ℤ)+2) = 2 * W n ((n:ℤ)+1) := by
  have u := Rel_zero n ((n:ℤ)-1)
  have v := Rel_zero n (n:ℤ)
  have w := Rel_zero n ((n:ℤ)+1)
  unfold Rel at u v w
  ring_nf at u v w ⊢
  have d : W n ((n:ℤ)+1) - 3*W n (n:ℤ) + 2*W n ((n:ℤ)-1) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (show (n:ℤ)+1 ≠ 0 by omega)
    ring_nf
    linear_combination v - u
  apply mul_left_cancel₀ (show (n:ℤ)+2 ≠ 0 by omega)
  ring_nf at d ⊢
  linear_combination w + d

/-- The two states are the diagonal A and its immediate neighbour B. -/
noncomputable def A (n : ℕ) := W n ((n:ℤ)+1)
noncomputable def B (n : ℕ) := W n (n:ℤ)

lemma move (n : ℕ) : A (n+1) - B (n+1) = A n + B n := by
  have h := D_rel n ((n:ℤ)+2)
  have z := twice n
  unfold A B
  push_cast
  ring_nf at h z ⊢
  linear_combination h + z

lemma scale (n : ℕ) : ((n:ℤ)+3) * A (n+1) = 3*((n:ℤ)+2) * A n + 3 * B n := by
  have h := D_rel n ((n:ℤ)+3)
  have r := Rel_zero n ((n:ℤ)+2)
  have z := twice n
  have w := twice (n+1)
  unfold A B
  unfold Rel at r
  push_cast at w ⊢
  ring_nf at h r z w ⊢
  linear_combination ((n:ℤ)+3) * (h - w - z) + r + (2*(n:ℤ)+7) * z

lemma main_count (n : ℕ) : (a (n+1) : ℤ) = A n := by
  unfold A
  rw [show (n:ℤ)+1 = ((n+1 : ℕ) : ℤ) by simp,W_nat]
  unfold a Sn
  rfl

end OMA.S_oeis_a225034

open OMA.S_oeis_a225034 in
theorem OMA.solution : type_of% @OMA.S_oeis_a225034.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 2 := ⟨n-2,by omega⟩
  rw [show m+2-1=m+1 by omega,show m+2-2=m by omega,main_count (m+1),main_count m]
  cases m with
  | zero =>
    have h := scale 0
    have g := W0 0 (by decide)
    have k := W0 1 (by decide)
    unfold A B at *
    norm_num at *
    linarith
  | succ n =>
    rw [main_count]
    have h := scale (n+1)
    have g := scale n
    have f := move n
    push_cast at h ⊢
    linear_combination h + g - 3*f
