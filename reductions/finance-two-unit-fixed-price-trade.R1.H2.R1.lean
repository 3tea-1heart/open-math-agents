import OMAReductions.R_finance_two_unit_fixed_price_trade_R1

-- Reduction finance-two-unit-fixed-price-trade.R1.H2.R1 of step finance-two-unit-fixed-price-trade.R1.H2
-- Credit: @JasonZhu314

namespace OMA.R_finance_two_unit_fixed_price_trade_R1_H2_R1

-- Source: Lin et al., arXiv:2609.35888, (56)-(57), Proposition 13.1 and Theorem E.
-- Grid cell j has length δ. A buyer survival h j is evaluated inside that cell.
-- G h k is the buyer stop-loss at seller cost kδ. L h k j is the normalized
-- load at an interior price of cell j against that cost, including the escaping
-- atom. Thus a seller atom at jδ and a buyer atom at (j+1)δ both qualify.
-- One can append a final zero-survival cell to include the last seller atom.

open OMA.S_finance_two_unit_fixed_price_trade

/-- Tail normalization and finite approximation, without any reference to the
curve infimum. Each seller type i has ordered costs δ sᵢ and δ tᵢ and weight wᵢ.
The grid may be obtained by rounding the two sides in opposite directions. -/
def H1 : Prop :=
  ∀ I : Instance, I.Valid → ∀ ε : ℝ, 0 < ε →
  ∃ (n m : ℕ) (δ : ℝ) (a b : Fin n → ℝ) (w : Fin m → ℝ) (s t : Fin m → Fin n),
  let G := fun (h : Fin n → ℝ) (k : Fin n) =>
    δ * ∑ j : Fin n, if k ≤ j then h j else 0
  let L := fun (h : Fin n → ℝ) (k j : Fin n) =>
    if k ≤ j then 1 + G h j + δ * ((j.val : ℝ) - k.val) * h j else 0
  0 < δ ∧ Antitone a ∧ Antitone b ∧
  (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ 1) ∧
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, s i ≤ t i) ∧
  (∀ j, ∑ i, w i * (L a (s i) j + L b (t i) j) ≤ 2) ∧
  (∑ i, w i * (2 + δ * ((s i).val + ((t i).val : ℝ)))) <
    (I.bestRatio + ε) *
      ∑ i, w i * (2 + δ * ((s i).val + ((t i).val : ℝ)) + G a (s i) + G b (t i))

/-- The buyer-only problem. The nonnegative multipliers p are common to both
units. The antitone transfer τ pays for a deficit on one unit using the other.
Neither a seller distribution nor a choice of coupling occurs here. -/
def H2 : Prop :=
  ∀ (n : ℕ) (δ : ℝ) (a b : Fin n → ℝ),
  0 < δ → Antitone a → Antitone b →
  (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ 1) →
  let G := fun (h : Fin n → ℝ) (k : Fin n) =>
    δ * ∑ j : Fin n, if k ≤ j then h j else 0
  let L := fun (h : Fin n → ℝ) (k j : Fin n) =>
    if k ≤ j then 1 + G h j + δ * ((j.val : ℝ) - k.val) * h j else 0
  ∃ p τ : Fin n → ℝ, (∀ j, 0 ≤ p j) ∧ Antitone τ ∧
    (∀ k, τ k ≤ (1 - rFam) * (1 + δ * k.val) - rFam * G a k +
      ∑ j, p j * (L a k j - 1)) ∧
    (∀ k, -τ k ≤ (1 - rFam) * (1 + δ * k.val) - rFam * G b k +
      ∑ j, p j * (L b k j - 1))

lemma average_prices {n m : ℕ} (w : Fin m → ℝ) (p : Fin n → ℝ)
    (L : Fin m → Fin n → ℝ) (hw : ∑ i, w i = 1) (hp : ∀ j, 0 ≤ p j)
    (hL : ∀ j, ∑ i, w i * L i j ≤ 2) :
    (∑ i, w i * ∑ j, p j * (L i j - 2)) ≤ 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonpos fun j _ => ?_
  calc
    _ = p j * ((∑ i, w i * L i j) - (∑ i, w i) * 2) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp j) (by rw [hw, one_mul]; exact sub_nonpos.mpr (hL j))

lemma one_pair {n : ℕ} (r x y g h u v : ℝ) (p A B : Fin n → ℝ)
    (hu : u ≤ (1-r)*(1+x) - r*g + ∑ j, p j * (A j - 1))
    (hv : -v ≤ (1-r)*(1+y) - r*h + ∑ j, p j * (B j - 1))
    (ho : v ≤ u) :
    r * (2 + (x+y) + g + h) ≤ 2 + (x+y) + ∑ j, p j * (A j + B j - 2) := by
  have heq : (∑ j, p j * (A j + B j - 2)) =
      (∑ j, p j * (A j - 1)) + ∑ j, p j * (B j - 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  linarith only [hu, hv, ho]

theorem main : H1 → H2 → OMA.R_finance_two_unit_fixed_price_trade_R1.H2 := by
  intro normalize prices I hI _
  by_contra! hbad
  let ε := (rFam - I.bestRatio) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr hbad)
  obtain ⟨n,m,δ,a,b,w,s,t,hδ,ha,hb,hab,hw,hw1,ho,hload,hgap⟩ := normalize I hI ε he
  obtain ⟨p,τ,hp,hτ,hA,hB⟩ := prices n δ a b hδ ha hb hab
  let G := fun (h : Fin n → ℝ) (k : Fin n) =>
    δ * ∑ j : Fin n, if k ≤ j then h j else 0
  let L := fun (h : Fin n → ℝ) (k j : Fin n) =>
    if k ≤ j then 1 + G h j + δ * ((j.val : ℝ) - k.val) * h j else 0
  let U := fun i => 2 + δ * ((s i).val + ((t i).val : ℝ))
  let V := fun i => U i + G a (s i) + G b (t i)
  let T := fun i j => L a (s i) j + L b (t i) j
  have hG (h : Fin n → ℝ) (hn : ∀ j, 0 ≤ h j) (k : Fin n) : 0 ≤ G h k := by
    exact mul_nonneg hδ.le (Finset.sum_nonneg fun j _ => ite_nonneg (hn j) le_rfl)
  have hV (i : Fin m) : 0 ≤ V i := by
    have ha0 := hG a (fun j => (hab j).1.trans (hab j).2.1) (s i)
    have hb0 := hG b (fun j => (hab j).1) (t i)
    exact add_nonneg (add_nonneg (by unfold U; positivity) ha0) hb0
  have hrow (i : Fin m) : rFam * V i ≤ U i + ∑ j, p j * (T i j - 2) := by
    unfold V U T
    rw [mul_add δ ((s i).val : ℝ) ((t i).val : ℝ)]
    exact one_pair rFam (δ * (s i).val) (δ * (t i).val) (G a (s i)) (G b (t i))
      (τ (s i)) (τ (t i)) p (L a (s i)) (L b (t i)) (hA (s i)) (hB (t i)) (hτ (ho i))
  have hsum := average_prices w p T hw1 hp hload
  apply (not_le.mpr hgap)
  change (I.bestRatio + ε) * (∑ i, w i * V i) ≤ ∑ i, w i * U i
  calc
    _ ≤ rFam * (∑ i, w i * V i) :=
      mul_le_mul_of_nonneg_right (by unfold ε; linarith only [hbad])
        (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hV i))
    _ = ∑ i, w i * (rFam * V i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ ∑ i, w i * (U i + ∑ j, p j * (T i j - 2)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hw i)
    _ = (∑ i, w i * U i) + ∑ i, w i * ∑ j, p j * (T i j - 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
    _ ≤ _ := add_le_of_nonpos_right hsum

end OMA.R_finance_two_unit_fixed_price_trade_R1_H2_R1
