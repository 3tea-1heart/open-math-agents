import OMAStatements.S_oeis_a204070

-- The weights below count continuations from the last row.
namespace ProofA204070
open OMA.S_oeis_a204070 Finset PowerSeries
abbrev R := Fin 3 → Fin 3
abbrev S := Finset (Fin 3)
abbrev isValid (n : ℕ) (x : Fin (n+1) → R) := SubblockCondition x ∧ NewValuesInOrder x

def seen {m : ℕ} (x : Fin m → R) : S := univ.filter fun v => ∃ i j, x i j = v
def addRow (s : S) (r : R) := s ∪ univ.image r
def before {m : ℕ} (x : Fin m → R) (i : Fin m) (j : Fin 3) (v : Fin 3) :=
  ∃ a b, 3*a.val + b.val < 3*i.val + j.val ∧ x a b = v

abbrev edge (p r : R) := ∀ j : Fin 2, p j.castSucc = r j.succ ∨ p j.succ = r j.castSucc
abbrev allowed (s : S) (p r : R) := edge p r ∧
  ∀ j v, v < r j → v ∈ s ∨ ∃ k : Fin 3, k < j ∧ r k = v

lemma seen_snoc {m : ℕ} (x : Fin m → R) (r : R) :
    seen (Fin.snoc x r : Fin (m+1) → R) = addRow (seen x) r := by
  ext
  simp [seen, addRow, Fin.exists_fin_succ' (n := m)]

lemma valid_snoc (n : ℕ) (x : Fin (n+1) → R) (r : R) :
    isValid (n+1) (Fin.snoc x r) ↔ isValid n x ∧ allowed (seen x) (x (Fin.last n)) r := by
  let y : Fin (n+2) → R := Fin.snoc x r
  have old (i : Fin (n+1)) (j : Fin 3) (v : Fin 3) :
      before y i.castSucc j v ↔ before x i j v := by
    simp only [before, y, Fin.exists_fin_succ' (n := n+1), Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last]
    exact or_iff_left (by rintro ⟨b,h,_⟩; omega)
  have last (j : Fin 3) (v : Fin 3) : before y (Fin.last _) j v ↔
      v ∈ seen x ∨ ∃ k : Fin 3, k < j ∧ r k = v := by
    have h (a : Fin (n+1)) (b : Fin 3) : 3*a.val + b.val < 3*(n+1) + j.val := by omega
    simp only [before,y,seen,mem_filter,mem_univ,true_and,Fin.exists_fin_succ' (n := n+1),
      Fin.val_castSucc, Fin.snoc_castSucc,Fin.snoc_last,Fin.val_last,h,Nat.add_lt_add_iff_left,Fin.lt_def]
  change ((∀ i : Fin (n+1), edge (y i.castSucc) (y i.succ)) ∧
    ∀ i j v, v < y i j → before y i j v) ↔ _
  rw [Fin.forall_fin_succ', Fin.forall_fin_succ' (n := n+1)]
  simp only [old, last, Fin.succ_castSucc, y, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last]
  exact and_and_and_comm


-- After two symbols have appeared only equality of the outside entries matters.
def w (i : ℕ) (s : S) (p : R) :=
  (if s.card = 1 then [1,6,49,426]
   else if p 0 = p 2 then [1,11,97,851] else [1,7,61,535]).getD i 0

lemma step : ∀ (s : S) (p : R), (∀ j, p j ∈ s) →
    (∀ v ∈ s, ∀ u < v, u ∈ s) → ∀ i < 3,
    (∑ r : R, if allowed s p r then w i (addRow s r) r else 0) = w (i+1) s p := by
  decide +kernel

def f (n i : ℕ) : ℕ :=
  ∑ x : Fin (n+1) → R, if isValid n x then w i (seen x) (x (Fin.last n)) else 0

set_option maxHeartbeats 450000 in
lemma grow (n i : ℕ) (hi : i < 3) : f (n+1) i = f n (i+1) := by
  unfold f
  rw [← (Fin.snocEquiv (fun _ : Fin (n+2) => R)).sum_comp,
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  change (∑ r : R, if isValid (n+1) (Fin.snoc x r) then w i (seen (Fin.snoc x r : Fin (n+2) → R)) ((Fin.snoc x r : Fin (n+2) → R) (Fin.last (n+1))) else 0) = _
  simp only [Fin.snoc_last]
  by_cases h : isValid n x
  · simp only [valid_snoc, iff_true_intro h, true_and, if_true, seen_snoc]
    refine step (seen x) (x (Fin.last n)) ?_ ?_ i hi
    · intro j
      exact mem_filter.mpr ⟨mem_univ _, Fin.last _, j, rfl⟩
    · intro v hv u hu
      obtain ⟨a,b,rfl⟩ := (mem_filter.mp hv).2
      obtain ⟨c,d,_,e⟩ := h.2 a b u hu
      exact mem_filter.mpr ⟨mem_univ _, c,d,e⟩
  · simp [valid_snoc,h]

lemma tally (n i : ℕ) (hi : i ≤ 3) : a (n+i) = f n i := by
  induction i generalizing n with
  | zero =>
    rw [a, card_filter]
    unfold f
    refine sum_congr rfl (fun x _ => ?_)
    simp only [isValid,w]
    split_ifs <;> rfl
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih _ (by omega), grow n i hi]

lemma a_rec (m : ℕ) : (a (m + 4) : ℤ) - 10 * a (m + 3) + 11 * a (m + 2) - 2 * a (m + 1) = 0 := by
  have rel (s : S) (p : R) : w 3 s p + 11*w 1 s p = 10*w 2 s p + 2*w 0 s p := by
    unfold w
    split_ifs <;> decide
  have reln (n : ℕ) : a (n+3) + 11*a (n+1) = 10*a (n+2) + 2*a n := by
    rw [tally n 3 (by decide), tally n 1 (by decide), tally n 2 (by decide), show a n = f n 0 from tally n 0 (by decide)]
    simp only [f,mul_sum,← sum_add_distrib]
    refine sum_congr rfl (fun x _ => ?_)
    split_ifs
    · exact rel _ _
    · simp
  have h := reln (m+1)
  simp [Nat.add_assoc] at h
  omega

lemma a1 : a 1 = 38 := (tally 0 1 (by decide)).trans (by decide +kernel)
lemma a2 : a 2 = 329 := (tally 0 2 (by decide)).trans (by decide +kernel)
lemma a3 : a 3 = 2882 := (tally 0 3 (by decide)).trans (by decide +kernel)

theorem gf :
    (1 - X) * (1 - 9 * X + 2 * X ^ 2) * PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ)) =
      (X * (38 - 51 * X + 10 * X ^ 2) : PowerSeries ℤ) := by
  have den : (1-X : PowerSeries ℤ) * (1-9*X+2*X^2) = 1-10*X+11*X^2-2*X^3 := by ring
  rw [den, mul_comm]
  ext (_|_|_|_|m) <;>
    simp [a1, a2, a3, pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_succ_mul_X,
      coeff_X, coeff_mul_C, ← map_ofNat (C : ℤ →+* _), -eq_intCast]; try norm_num
  linear_combination a_rec m

/-- The closed form, written with the roots `(9 ± √73) / 2` and without division by `√73`. -/
noncomputable def T (n : ℕ) : ℝ :=
  1 / 2 + (3 * ((9 + Real.sqrt 73) / 2) ^ n * (23 * Real.sqrt 73 + 219) +
    ((9 - Real.sqrt 73) / 2) ^ n * (657 - 69 * Real.sqrt 73)) / 292

lemma pow_step (x : ℝ) (h : x ^ 2 = 9 * x - 2) (j : ℕ) :
    x ^ (j + 3) = 10 * x ^ (j + 2) - 11 * x ^ (j + 1) + 2 * x ^ j := by
  linear_combination (x ^ j * (x - 1)) * h

lemma T_rec (j : ℕ) : T (j + 3) = 10 * T (j + 2) - 11 * T (j + 1) + 2 * T j := by
  have hs : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have ha : ((9 + Real.sqrt 73) / 2) ^ 2 = 9 * ((9 + Real.sqrt 73) / 2) - 2 := by
    linear_combination hs / 4
  have hb : ((9 - Real.sqrt 73) / 2) ^ 2 = 9 * ((9 - Real.sqrt 73) / 2) - 2 := by
    linear_combination hs / 4
  have e1 := pow_step _ ha j
  have e2 := pow_step _ hb j
  unfold T
  linear_combination (3 * (23 * Real.sqrt 73 + 219) / 292) * e1 +
    ((657 - 69 * Real.sqrt 73) / 292) * e2

lemma closed (m : ℕ) : (a (m + 1) : ℝ) = T (m + 1) ∧ (a (m + 2) : ℝ) = T (m + 2) ∧
    (a (m + 3) : ℝ) = T (m + 3) := by
  have hs : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · rw [a1, T]; push_cast; linear_combination (-69 / 292 : ℝ) * hs
    · rw [a2, T]; push_cast; linear_combination (-1899 / 584 : ℝ) * hs
    · rw [a3, T]; push_cast
      linear_combination (-69 * Real.sqrt 73 ^ 2 / 1168 - 39543 / 1168 : ℝ) * hs
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h2, h3, ?_⟩
    have hr : (a (m + 4) : ℝ) = 10 * a (m + 3) - 11 * a (m + 2) + 2 * a (m + 1) := by
      have := a_rec m
      have h' : (a (m + 4) : ℤ) = 10 * a (m + 3) - 11 * a (m + 2) + 2 * a (m + 1) := by
        linarith
      exact_mod_cast h'
    rw [T_rec (m + 1)]
    rw [show m + 1 + 3 = m + 4 by ring, hr, show m + 1 + 2 = m + 3 by ring,
      show m + 1 + 1 = m + 2 by ring, h1, h2, h3]

lemma T_eq (n : ℕ) : T n = 1 / 2 + (2 ^ (-2 - (n : ℤ)) * (3 * (9 + Real.sqrt 73) ^ n *
    (23 + 3 * Real.sqrt 73) + (9 - Real.sqrt 73) ^ n * (-69 + 9 * Real.sqrt 73))) /
    Real.sqrt 73 := by
  have hs : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 73 ≠ 0 := by positivity
  have hz : (2 : ℝ) ^ (-2 - (n : ℤ)) = (2 ^ n)⁻¹ / 4 := by
    rw [show (-2 - (n : ℤ)) = -(n : ℤ) + (-2) by ring, zpow_add₀ two_ne_zero, zpow_neg,
      zpow_natCast]
    norm_num
    ring
  have hdiv : ∀ x : ℝ, x / Real.sqrt 73 = x * Real.sqrt 73 / 73 := by
    intro x
    rw [div_eq_div_iff h0 (by norm_num)]
    linear_combination (-x) * hs
  rw [T, hz, div_pow, div_pow, hdiv]
  linear_combination (-9 * (2 ^ n)⁻¹ * ((9 + Real.sqrt 73) ^ n + (9 - Real.sqrt 73) ^ n) / 292) * hs

end ProofA204070

theorem OMA.solution : type_of% @OMA.S_oeis_a204070.main := by
  refine ⟨ProofA204070.gf, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [(ProofA204070.closed m).1, ProofA204070.T_eq]

