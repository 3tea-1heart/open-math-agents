import OMAStatements.S_oeis_a269684

-- Problem: A269684: Number of length-n 0..2 arrays with no repeated value differing from the previous repeated value by plus or minus one modulo 2+1.
-- Upstream: formal-conjectures statements/oeis-a269684.lean:0 (declaration OMA.S_oeis_a269684.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Original argument by @agchua, retained for context. The shorter proof below
-- verifies the recurrence at all starting states instead of introducing G and T.
-- Proof idea: let V(m, p, v) count the admissible arrays of length m+1 that start with v when p
-- is the latest repeated value before them. Splitting off the second entry u (Fin.consEquiv):
-- V(m+1, p, v) = [compat p v] V(m, v, v) + Sum_{u != v} V(m, p, u). On 0..2 a repeated value is
-- compatible with r iff it equals r. With F = Sum_v V(., none, v), G = Sum_r V(., r, r) and
-- T = Sum_r Sum_v V(., r, v) this gives F' = 2F + G, G' = T, T' = G + 2T, so a(n+1) = F(n)
-- satisfies a(n+3) = 4a(n+2) - 3a(n+1) - 2a(n), with a(1), a(2), a(3) = 3, 9, 27. The closed form
-- follows by induction (2 and 1 +- sqrt 2 are the roots of x^3 - 4x^2 + 3x + 2), and the g.f. by
-- comparing coefficients.

open PowerSeries
namespace P1A269684

open OMA.S_oeis_a269684

open Finset
abbrev D := Fin 3

-- Count suffixes, keeping only the most recent repeated digit and the last digit.
def W : ℕ → Option D → D → ℕ
  | 0,_,_ => 1
  | n+1,p,x => ∑ y : D,
    if x = y then (if compat (p.map Fin.val) x then W n (some x) y else 0)
    else W n p y

lemma count (n : ℕ) (p : Option D) (x : D) :
    (∑ t : Fin n → D, if ok (p.map Fin.val) (x.val :: List.ofFn fun i => (t i).val)
      then 1 else 0) = W n p x := by
  induction n generalizing p x with
  | zero => simp [W,ok]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => D).sum_comp,Fintype.sum_prod_type,W]
    refine sum_congr rfl fun y _ => ?_
    by_cases e : x = y
    · subst y
      cases h : compat (p.map Fin.val) x <;>
        simp [Fin.consEquiv,List.ofFn_succ,ok,h,← ih]
    · simp [Fin.consEquiv,List.ofFn_succ,ok,e,mt Fin.ext e,← ih]

def F (n : ℕ) := ∑ x : D, W n none x

lemma hAa (n : ℕ) : a (n+1) = F n := by
  rw [a,card_filter,← (Fin.consEquiv fun _ => D).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp [Fin.consEquiv,List.ofFn_succ,← count]

-- The same order-three recurrence holds in every state, so just check it at zero.
lemma base : ∀ p x, W 3 p x + 3*W 1 p x + 2*W 0 p x = 4*W 2 p x := by
  decide +kernel

lemma recur (n : ℕ) (p : Option D) (x : D) :
    W (n+3) p x + 3*W (n+1) p x + 2*W n p x = 4*W (n+2) p x := by
  induction n generalizing p x with
  | zero => exact base p x
  | succ n ih =>
    rw [W,W.eq_2 p x (n+1),W.eq_2 p x n,W.eq_2 p x (n+2),
      mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [ih]

lemma hrecF (m : ℕ) : F (m+3) + 3*F (m+1) + 2*F m = 4*F (m+2) := by
  unfold F
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun x _ => recur m none x

lemma hF0 : F 0 = 3 ∧ F 1 = 9 ∧ F 2 = 27 := by decide +kernel

end P1A269684

open OMA.S_oeis_a269684 P1A269684 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269684.main := by
  have hAa := hAa
  have hF0 := hF0
  have hrecF := hrecF
  generalize P1A269684.F = F at hAa hF0 hrecF
  refine ⟨?_, ?_⟩
  · ext (_|_|_|_|m) <;>
      simp [hAa,hF0,coeff_succ_X_mul,pow_succ,mul_sub,sub_mul,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)]
    all_goals try (norm_num; done)
    have h := congrArg (Nat.cast : ℕ → ℚ) (hrecF m)
    push_cast at h
    linear_combination h
  · have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ x, c x = 3 * (-2 ^ (1 + x) + (1 - Real.sqrt 2) ^ (1 + x) +
        (1 + Real.sqrt 2) ^ (1 + x)) / 2 := ⟨_, fun _ => rfl⟩
    have trip : ∀ m, (F m : ℝ) = c (m + 1) ∧ (F (m + 1) : ℝ) = c (m + 2) ∧
        (F (m + 2) : ℝ) = c (m + 3) := by
      intro m
      induction m with
      | zero =>
        simp only [hc, hF0, zero_add]
        norm_num
        refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hsq]
      | succ k ih =>
        obtain ⟨i1, i2, i3⟩ := ih
        refine ⟨i2, i3, ?_⟩
        rw [hc] at i1 i2 i3 ⊢
        have h := hrecF k
        rify at h
        linear_combination h + 4 * i3 - 3 * i2 - 2 * i1 -
          (3 / 2) * ((1 + Real.sqrt 2) ^ (k + 2) * (Real.sqrt 2 - 1) -
            (1 - Real.sqrt 2) ^ (k + 2) * (1 + Real.sqrt 2)) * hsq
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hAa m, (trip m).1, hc]
