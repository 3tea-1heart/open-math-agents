import OMAReductions.R_mo_429059_R1

/-!
# A one-prime criterion for the smooth-pair sieve in MO 429059

Use empirical marginals. A lower bound on their product gives an admissible odd
truncation of order log z. A second induction adds the largest prime of each
subset last and controls the truncated total discrepancy by the sum of the
one-prime error budgets times the product of the factors 1+g.
-/

-- Reduction mo-429059.R1.H2.R2 of step mo-429059.R1.H2
-- Credit: @GTXFerrari

namespace OMA.R_mo_429059_R1_H2_R2

open scoped Classical

/-- An aggregate lower bound using only the individual divisibility frequencies. -/
def H1 : Prop :=
  ∃ X₀ : ℕ, ∀ X ≥ X₀,
    let y := Real.exp (Real.log (X : ℝ) / Real.log (Real.log (4 * X + 1 : ℝ)))
    let z := ⌈Real.exp ((Real.log (4 * X + 1 : ℝ)) ^ ((1 : ℝ) / 4))⌉₊
    let A := (Finset.Icc X (2 * X)).filter fun n ↦
      ∀ p : ℕ, p.Prime → p ∣ n * (2 * n + 1) → (p : ℝ) ≤ y
    let P := (Finset.range z).filter Nat.Prime
    let g := fun p : ℕ ↦ ((A.filter fun n ↦ p ∣ n * (2 * n + 1)).card : ℝ) / A.card
    (1 / ((z : ℝ) + 1)) ^ 6 ≤ ∏ p ∈ P, (1 - g p)

/-- The effect of adding one larger prime to a prescribed set of smaller
ones. Each prime has its own error budget, uniform over the allowed prefixes. -/
def H2 : Prop :=
  ∃ X₀ : ℕ, ∀ X ≥ X₀,
    let y := Real.exp (Real.log (X : ℝ) / Real.log (Real.log (4 * X + 1 : ℝ)))
    let z := ⌈Real.exp ((Real.log (4 * X + 1 : ℝ)) ^ ((1 : ℝ) / 4))⌉₊
    let A := (Finset.Icc X (2 * X)).filter fun n ↦
      ∀ p : ℕ, p.Prime → p ∣ n * (2 * n + 1) → (p : ℝ) ≤ y
    let P := (Finset.range z).filter Nat.Prime
    let g := fun p : ℕ ↦ ((A.filter fun n ↦ p ∣ n * (2 * n + 1)).card : ℝ) / A.card
    let D := fun S : Finset ℕ ↦
      ((A.filter fun n ↦ ∀ p ∈ S, p ∣ n * (2 * n + 1)).card : ℝ)
    let V := ∏ p ∈ P, (1 - g p)
    let U := ∏ p ∈ P, (1 + g p)
    ∃ δ : ℕ → ℝ, (∀ p ∈ P, 0 ≤ δ p) ∧ (∑ p ∈ P, δ p) * U ≤ V / 4 ∧
      ∀ p ∈ P, ∀ S ⊆ P, (∀ q ∈ S, q < p) → S.card < 18 * (Nat.log2 z + 1) + 3 →
        |D (insert p S) - g p * D S| ≤ (A.card : ℝ) * δ p * ∏ q ∈ S, g q

/-- The full product over integers telescopes without prime estimates. -/
lemma telescope (n : ℕ) :
    (∏ p ∈ Finset.range n, (((p : ℝ) + 1) / (p + 2))) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

/-- One sufficient envelope for the product hypothesis. It is only needed
if one chooses to bound every marginal separately. -/
lemma small_product {P : Finset ℕ} {z : ℕ} (sub : P ⊆ Finset.range z)
    {g : ℕ → ℝ} (env : ∀ p ∈ P, g p ≤ 1 - (((p : ℝ) + 1) / (p + 2)) ^ 6) :
    (1 / ((z : ℝ) + 1)) ^ 6 ≤ ∏ p ∈ P, (1 - g p) := by
  let f (p : ℕ) := ((p : ℝ) + 1) / (p + 2)
  have pos (p : ℕ) : 0 ≤ f p := by unfold f; positivity
  have le (p : ℕ) : f p ≤ 1 :=
    (div_le_one (by positivity : (0 : ℝ) < p + 2)).mpr (by linarith)
  have hsubset : ∏ p ∈ Finset.range z, f p ≤ ∏ p ∈ P, f p :=
    Finset.prod_le_prod_of_subset_of_le_one sub (fun p _ => pos p) (fun p _ _ => le p)
  rw [← telescope z]
  apply le_trans (pow_le_pow_left₀ (Finset.prod_nonneg (fun p _ => pos p)) hsubset 6)
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod (fun p _ => pow_nonneg (pos p) _)
  intro p hp
  unfold f
  linarith [env p hp]

lemma product_tail {P : Finset ℕ} {z : ℕ} {g : ℕ → ℝ}
    (bound : (1 / ((z : ℝ) + 1)) ^ 6 ≤ ∏ p ∈ P, (1 - g p))
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) :
    (∏ p ∈ P, (1 + 2 * g p)) ≤
      (2 : ℝ) ^ (18 * (Nat.log2 z + 1) + 3) * (∏ p ∈ P, (1 - g p)) / 4 := by
  let V := ∏ p ∈ P, (1 - g p)
  have hv : 0 < V := Finset.prod_pos (fun p hp => sub_pos.mpr (hg p hp).2)
  have hU : (∏ p ∈ P, (1 + 2 * g p)) * V ^ 2 ≤ 1 := by
    unfold V
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_one
    · intro i hi
      have h := (hg i hi).1
      positivity
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := hg i hi
    nlinarith [mul_nonneg (sq_nonneg (g i)) (show 0 ≤ 3 - 2 * g i by linarith)]
  have hz' : (z : ℝ) + 1 ≤ 2 ^ (Nat.log2 z + 1) := by
    exact_mod_cast (show z + 1 ≤ 2 ^ (Nat.log2 z + 1) from Nat.lt_log2_self)
  have hV : (1 / (2 : ℝ) ^ (Nat.log2 z + 1)) ^ 6 ≤ V :=
    (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity) hz') 6).trans
      bound
  have hb : 4 ≤ (2 : ℝ) ^ (18 * (Nat.log2 z + 1) + 3) * V ^ 3 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hV 3)
      (by positivity))
    rw [Nat.mul_comm 18, pow_add, pow_mul]
    generalize he : (2 : ℝ) ^ (Nat.log2 z + 1) = w
    have hw : 0 < w := he ▸ (by positivity)
    field_simp
    nlinarith
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hv)
  change _ ≤ (2 : ℝ) ^ _ * V / 4 * V ^ 2
  linarith

/-- The odd cutoff used below is eventually within the prescribed budget.
The constants are deliberately coarse to use only elementary log bounds. -/
lemma depth (X : ℕ) (hX : 2 ^ (400 ^ 2) ≤ X) :
    let z := ⌈Real.exp ((Real.log (4 * X + 1 : ℝ)) ^ ((1 : ℝ) / 4))⌉₊
    18 * (Nat.log2 z + 1) + 3 ≤ 2 * Nat.sqrt (Nat.log2 X) + 1 := by
  let L := Nat.log2 X
  let m := Nat.sqrt L
  let u := (Real.log (4 * X + 1 : ℝ)) ^ ((1 : ℝ) / 4)
  let z := ⌈Real.exp u⌉₊
  have hL : X < 2 ^ (L + 1) := Nat.lt_log2_self
  have hl : 400 ^ 2 ≤ L := by
    have lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hX.trans_lt hL)
    omega
  have hm : 400 ≤ m := Nat.le_sqrt.mpr (by simpa only [sq] using hl)
  have hlog : 0 ≤ Real.log (4 * X + 1 : ℝ) := Real.log_nonneg (by simp)
  have hu : 0 ≤ u := Real.rpow_nonneg hlog _
  have hu4 : u ^ 4 = Real.log (4 * X + 1 : ℝ) := by
    unfold u
    rw [← Real.rpow_mul_natCast hlog]
    norm_num
  have hpow : (4 * X + 1 : ℝ) ≤ 2 ^ (L+4) := by
    have hX' : (X : ℝ) + 1 ≤ (2 : ℝ) ^ (L+1) := by
      exact_mod_cast (show X + 1 ≤ 2 ^ (L+1) from hL)
    rw [show L+4 = L+1+3 by omega, pow_add]
    linarith [Nat.cast_nonneg (α := ℝ) X]
  have bound : u ^ 4 ≤ (L : ℝ) + 4 := by
    rw [hu4]
    apply le_trans (Real.log_le_log (by positivity) hpow)
    rw [Real.log_pow]
    push_cast
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  have hm' : (L : ℝ) < (m + 1 : ℝ) * (m + 1) := by
    exact_mod_cast (show L < (m+1)*(m+1) from Nat.lt_succ_sqrt L)
  have hu2 : u ^ 2 ≤ (m : ℝ) + 3 := by
    by_contra! bad
    have h := pow_lt_pow_left₀ bad (by positivity) (by decide : (2 : ℕ) ≠ 0)
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hz : 2 ^ (Nat.log2 z) ≤ z := Nat.log2_self_le
    (Nat.ceil_pos.mpr (Real.exp_pos u)).ne'
  have hz' : (2 : ℝ) ^ (Nat.log2 z) ≤ 2 * Real.exp u := by
    have hh : (2 : ℝ) ^ (Nat.log2 z) ≤ (z : ℝ) := by exact_mod_cast hz
    have hc : (z : ℝ) < Real.exp u + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    linarith [Real.add_one_le_exp u]
  have ht := Real.log_le_log (by positivity) hz'
  rw [Real.log_pow, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at ht
  have hw : (Nat.log2 z : ℝ) ≤ 2 * (1 + u) := by
    nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log2 z)]
  have hm400 : (400 : ℝ) ≤ m := by exact_mod_cast hm
  have he : (18 : ℝ) * (Nat.log2 z + 1 : ℝ) + 3 ≤ 2 * m + 1 := by
    nlinarith [sq_nonneg (u - 18)]
  change 18 * (Nat.log2 z + 1) + 3 ≤ 2 * m + 1
  exact_mod_cast he

/-- A truncated product approximation by adjoining the largest prime.
This works for arbitrary real counts D, including a zero initial mass. -/
lemma propagation (P : Finset ℕ) (k : ℕ) (D : Finset ℕ → ℝ) (g δ : ℕ → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (h0 : D ∅ = a)
    (hg : ∀ p ∈ P, 0 ≤ g p) (hd : ∀ p ∈ P, 0 ≤ δ p)
    (step : ∀ p ∈ P, ∀ S ⊆ P, (∀ q ∈ S, q < p) → S.card < k →
      |D (insert p S) - g p * D S| ≤ a * δ p * ∏ q ∈ S, g q) :
    (∑ S ∈ P.powerset.filter (fun S ↦ S.card ≤ k), |D S - a * ∏ q ∈ S, g q|) ≤
      a * (∑ p ∈ P, δ p) * ∏ p ∈ P, (1 + g p) := by
  let E (S : Finset ℕ) : ℝ := if S.card ≤ k then |D S - a * ∏ q ∈ S, g q| else 0
  have ne (S : Finset ℕ) : 0 ≤ E S := by unfold E; split <;> positivity
  have aux (T : Finset ℕ) (sub : T ⊆ P) :
      ∑ S ∈ T.powerset, E S ≤ a * (∑ p ∈ T, δ p) * ∏ p ∈ T, (1 + g p) := by
    induction T using Finset.induction_on_max with
    | empty => simp [E,h0]
    | insert p T lt ih =>
      have hpt : p ∉ T := fun h => (lt p h).false
      have hp := sub (Finset.mem_insert_self _ _)
      have sub' : T ⊆ P := (Finset.subset_insert _ _).trans sub
      have gp := hg p hp
      have dp := hd p hp
      have one (S : Finset ℕ) (hs : S ∈ T.powerset) :
          E (insert p S) ≤ g p * E S + a * δ p * ∏ q ∈ S, g q := by
        have st := Finset.mem_powerset.mp hs
        have sp : p ∉ S := fun h => hpt (st h)
        have ps := st.trans sub'
        have gg : 0 ≤ ∏ q ∈ S, g q := Finset.prod_nonneg fun q hq => hg q (ps hq)
        by_cases hc : S.card < k
        · have h := step p hp S ps (fun q hq => lt q (st hq)) hc
          have hcard : (insert p S).card ≤ k := by rw [Finset.card_insert_of_notMem sp]; omega
          unfold E
          rw [if_pos hcard, if_pos hc.le, Finset.prod_insert sp]
          have he : D (insert p S) - a * (g p * ∏ q ∈ S, g q) =
              g p * (D S - a * ∏ q ∈ S, g q) + (D (insert p S) - g p * D S) := by ring
          rw [he]
          apply le_trans (abs_add_le _ _)
          rw [abs_mul, abs_of_nonneg gp]
          exact add_le_add le_rfl h
        · have hcard : ¬ (insert p S).card ≤ k := by rw [Finset.card_insert_of_notMem sp]; omega
          have he : E (insert p S) = 0 := if_neg hcard
          rw [he]
          exact add_nonneg (mul_nonneg gp (ne S)) (by positivity)
      have hh := Finset.sum_le_sum one
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.prod_one_add] at hh
      rw [Finset.sum_powerset_insert hpt, Finset.sum_insert hpt, Finset.prod_insert hpt]
      have hprod : 0 ≤ ∏ q ∈ T, (1 + g q) :=
        Finset.prod_nonneg fun q hq => add_nonneg zero_le_one (hg q (sub' hq))
      have prev := ih sub'
      have prev' := mul_le_mul_of_nonneg_left prev gp
      have extra : 0 ≤ a * δ p * g p * ∏ q ∈ T, (1 + g q) := by positivity
      linarith
  rw [Finset.sum_filter]
  exact aux P (Finset.Subset.refl P)

/-- A simpler (potentially more stringent) error budget also suffices. -/
lemma finish_budget {P : Finset ℕ} (g δ : ℕ → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (budget : (∑ p ∈ P, δ p) ≤ (∏ p ∈ P, (1 - g p)) ^ 2 / 4) :
    (∑ p ∈ P, δ p) * (∏ p ∈ P, (1 + g p)) ≤ (∏ p ∈ P, (1 - g p)) / 4 := by
  let U := ∏ p ∈ P, (1 + g p)
  let V := ∏ p ∈ P, (1 - g p)
  have hu : 0 ≤ U := Finset.prod_nonneg fun p hp => add_nonneg zero_le_one (hg p hp).1
  have hv : 0 ≤ V := Finset.prod_nonneg fun p hp => sub_nonneg.mpr (hg p hp).2.le
  have one : V * U ≤ 1 := by
    unfold V U
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_one
    · exact fun p hp => mul_nonneg (sub_nonneg.mpr (hg p hp).2.le)
        (add_nonneg zero_le_one (hg p hp).1)
    exact fun p _ => by nlinarith [sq_nonneg (g p)]
  change _ ≤ V ^ 2 / 4 at budget
  change _ * U ≤ V / 4
  apply le_trans (mul_le_mul_of_nonneg_right budget hu)
  linarith [mul_le_mul_of_nonneg_left one hv]

theorem main : H1 → H2 → OMA.R_mo_429059_R1.H2 := by
  rintro ⟨x₁,h₁⟩ ⟨x₂,h₂⟩
  refine ⟨max (max x₁ x₂) (2 ^ (400 ^ 2)), ?_⟩
  intro X hX
  obtain ⟨hx,ht⟩ := max_le_iff.mp hX
  obtain ⟨hxa,hxb⟩ := max_le_iff.mp hx
  let y := Real.exp (Real.log (X : ℝ) / Real.log (Real.log (4 * X + 1 : ℝ)))
  let z := ⌈Real.exp ((Real.log (4 * X + 1 : ℝ)) ^ ((1 : ℝ) / 4))⌉₊
  let A := (Finset.Icc X (2 * X)).filter fun n ↦
    ∀ p : ℕ, p.Prime → p ∣ n * (2 * n + 1) → (p : ℝ) ≤ y
  let P := (Finset.range z).filter Nat.Prime
  let g := fun p : ℕ ↦ ((A.filter fun n ↦ p ∣ n * (2 * n + 1)).card : ℝ) / A.card
  let D := fun S : Finset ℕ ↦
    ((A.filter fun n ↦ ∀ p ∈ S, p ∣ n * (2 * n + 1)).card : ℝ)
  let k := 18 * (Nat.log2 z + 1) + 3
  have bound : (1 / ((z : ℝ) + 1)) ^ 6 ≤ ∏ p ∈ P, (1 - g p) := h₁ X hxa
  have hv : 0 < ∏ p ∈ P, (1 - g p) := lt_of_lt_of_le (by positivity) bound
  have hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1 := by
    intro p hp
    refine ⟨by unfold g; positivity, ?_⟩
    have hle : g p ≤ 1 := by
      unfold g
      exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)
    refine hle.lt_of_ne fun h => ?_
    exact hv.ne' (Finset.prod_eq_zero hp (sub_eq_zero.mpr h.symm))
  obtain ⟨δ,hd,budget,step⟩ := h₂ X hxb
  have h0 : D ∅ = (A.card : ℝ) := by simp [D]
  have ho : Odd k := ⟨9 * (Nat.log2 z + 1) + 1, by unfold k; omega⟩
  refine ⟨g,k,hg,ho,depth X ht,product_tail bound hg,?_⟩
  apply le_trans (propagation P k D g δ _ (Nat.cast_nonneg A.card) h0
    (fun p hp => (hg p hp).1) hd step)
  rw [mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg A.card)

end OMA.R_mo_429059_R1_H2_R2
