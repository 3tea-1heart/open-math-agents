import OMAStatements.S_oeis_a283650

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d7b7f485cf0b725ef6cbcabfb7b3f26f43e2b8fe/proofs/oeis-a283650.lean (via LTS Wiki)

namespace OMA.S_oeis_a283650

def W : ℕ := 1

def decode (s : Bool × List ℕ) (p : ℤ × ℤ) : Bool :=
  if -(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W then
    (s.2.getD (p.2 + W).toNat 0).testBit (p.1 + W).toNat
  else s.1

lemma dout (s : Bool × List ℕ) (x y : ℤ) (h : x < -W ∨ W < x ∨ y < -W ∨ W < y) :
    decode s (x, y) = s.1 := if_neg (by dsimp only; omega)

def ok (s s' : Bool × List ℕ) : Bool :=
  (s'.1 == rule s.1 (cond s.1 4 0)) && (List.range (2 * W + 3)).all fun i => (List.range (2 * W + 3)).all fun j =>
    let p : ℤ × ℤ := (i - W - 1, j - W - 1)
    decode s' p == rule (decode s p) ((nbrs p).countP (decode s))

lemma stp {s s' : Bool × List ℕ} (h : ok s s' = true) (x y : ℤ) :
    rule (decode s (x, y)) ((nbrs (x, y)).countP (decode s)) = decode s' (x, y) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  by_cases hw : -(W : ℤ) - 1 ≤ x ∧ x ≤ W + 1 ∧ -(W : ℤ) - 1 ≤ y ∧ y ≤ W + 1
  · have := h.2 (x + W + 1).toNat (by omega) (y + W + 1).toNat (by omega)
    rwa [show ((x + W + 1).toNat : ℤ) - W - 1 = x by omega,
      show ((y + W + 1).toNat : ℤ) - W - 1 = y by omega, eq_comm] at this
  · simp only [nbrs, List.countP_cons, List.countP_nil, dout s x y (by omega), dout s' x y (by omega),
      dout s (x + 1) y (by omega), dout s (x - 1) y (by omega), dout s x (y + 1) (by omega),
      dout s x (y - 1) (by omega), h.1]
    cases s.1 <;> rfl

/-- Outside the central three-by-three square the background is uniform.
Only the center changes after stage three. -/
def stages : List (Bool × List ℕ) :=
  [(false, [0,2,0]), (true, [5,0,5]), (true, [2,7,2]),
    (true, [0,2,0]), (true, [0,0,0])]

def ix (t : ℕ) : ℕ := if t < 3 then t else 3 + (t - 3) % 2

lemma hok : ((List.range (2 * W + 1)).all fun i => (List.range (2 * W + 1)).all fun j =>
    decode (stages.getD 0 default) (i - W, j - W) == decide (((i : ℤ) - W, (j : ℤ) - W) = (0, 0))) ∧
    ∀ i < 5, ok (stages.getD i default) (stages.getD (ix (i + 1)) default) := by
  decide +kernel

lemma key (t : ℕ) : state t = decode (stages.getD (ix t) default) := by
  induction t with
  | zero =>
    funext ⟨x, y⟩
    have h := hok.1
    simp only [beq_iff_eq, List.all_eq_true, List.mem_range] at h
    by_cases hw : -(W : ℤ) ≤ x ∧ x ≤ W ∧ -(W : ℤ) ≤ y ∧ y ≤ W
    · have := h (x + W).toNat (by omega) (y + W).toNat (by omega)
      rwa [show ((x + W).toNat : ℤ) - W = x by omega, show ((y + W).toNat : ℤ) - W = y by omega, eq_comm] at this
    · rw [dout _ _ _ (by omega)]
      simp [state, ix, stages]
      omega
  | succ t ih =>
    funext ⟨x, y⟩
    have := stp (hok.2 (ix t) (by unfold ix; split_ifs <;> omega)) x y
    rwa [show ix (ix t + 1) = ix (t + 1) by unfold ix; split_ifs <;> omega, ← ih] at this

lemma low_form (n : ℕ) :
    a n = ∑ d ∈ Finset.range (n + 1), if state n (-(d : ℤ), 0) then 2 ^ d else 0 := by
  unfold a
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d < n + 1 := Finset.mem_range.mp hd
  rw [show n + 1 - 1 - d = n - d by omega, show n - (n - d) = d by omega]
  congr 2
  push_cast [show d ≤ n by omega]
  ring

lemma values : a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 7 := by
  simp only [a, key]
  decide +kernel

lemma closed (n : ℕ) :
    (a (n+3) : ℚ) = 2^(n+4) - if n%2=0 then 3 else 4 := by
  have hx (k : ℕ) : state (n+3) (-((k+1+1:ℕ):ℤ),0) = true := by
    rw [key, dout _ _ _ (by unfold W; omega)]
    rw [ix, if_neg (by omega), Nat.add_sub_cancel]
    rcases show n%2=0 ∨ n%2=1 by omega with h|h <;> rw [h] <;> rfl
  have h0 : state (n+3) (0,0) = decide (n%2=0) ∧ state (n+3) (-1,0) = false := by
    rw [key, ix, if_neg (by omega), Nat.add_sub_cancel]
    rcases show n%2=0 ∨ n%2=1 by omega with h|h <;> rw [h] <;> decide +kernel
  have g (m : ℕ) : (∑ k ∈ Finset.range m, (2:ℚ)^(k+1+1)) = 2^(m+2)-4 := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [low_form, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [hx, Nat.cast_zero, neg_zero, Nat.zero_add, Nat.cast_one, h0.1, h0.2, decide_eq_true_eq, if_true, Bool.false_eq_true, if_false]
  split <;> push_cast <;> rw [g] <;> ring

lemma recQ (n : ℕ) (hn : 6 ≤ n) :
    (a n : ℚ) = 2 * a (n-1) + a (n-2) - 2 * a (n-3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+6 := ⟨n-6, by omega⟩
  have d (m : ℕ) : (a (m+3) : ℚ) = _ := closed m
  change (a (k+3+3) : ℚ) = 2 * a (k+2+3) + a (k+1+3) - 2 * a (k+3)
  simp only [d]
  split_ifs <;> first | omega | ring

end OMA.S_oeis_a283650

open OMA.S_oeis_a283650 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a283650.main := by
  refine ⟨?_, ?_, ?_, fun n h => by qify; exact recQ n h⟩
  · rw [A, eq_mul_inv_iff_mul_eq (by simp),
      show (((1-X)*(1+X)*(1-2*X)) : ℚ⟦X⟧) = 1-2*X-X^2+2*X^3 by ring]
    ext (_|_|_|_|_|_|m) <;>
      simp [values, closed, mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', ← map_ofNat C] <;> norm_num
    have h := recQ (m+6) (by omega)
    simp [closed] at h
    grind
  all_goals
    intro n hn hp
    obtain ⟨k, rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
    rw [closed]
    simp only [Nat.even_iff, Nat.odd_iff] at hp
    split <;> first | omega | ring
