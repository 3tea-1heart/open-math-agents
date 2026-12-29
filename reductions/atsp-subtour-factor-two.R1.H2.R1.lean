import OMAReductions.R_atsp_subtour_factor_two_R1

-- Reduction atsp-subtour-factor-two.R1.H2.R1
-- Credit: @iKzN

namespace OMA.R_atsp_subtour_factor_two_R1_H2_R1
open OMA.S_atsp_subtour_factor_two Set
open OMA.R_atsp_subtour_factor_two_R1 (compact_costs extreme_min normalize_costs)

lemma split_sum {n : ℕ} (e : Option (Fin n) ≃ Fin (n+1)) (g : Fin (n+1) → ℝ) :
    (∑ i, g i) = g (e none) + ∑ i, g (e (some i)) := by
  rw [← Equiv.sum_comp e g, Fintype.sum_option]

lemma only_unit {n : ℕ} (g : Fin n → ℝ) (nn : ∀ i, 0 ≤ g i) (tot : ∑ i, g i = 1)
    (a : Fin n) (ha : g a = 1) (b : Fin n) (hb : b ≠ a) : g b = 0 := by
  have t := Finset.single_le_sum (f := g) (s := Finset.univ.erase a) (fun i _ => nn i)
    (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)
  rw [← Finset.sum_erase_add _ g (Finset.mem_univ a)] at tot
  linarith [nn b]

private theorem at_two (x : Fin 2 → Fin 2 → ℝ) (h : feasibleFlow x) (u v : Fin 2) :
    ∃ k : ℕ, 2 * x u v = k := by
  by_cases e : v = u
  · exact ⟨0, by simp [e,h.2.1]⟩
  have t : x u 0 + x u 1 = 1 := by simpa [Fin.sum_univ_two] using h.2.2.1 u
  have hv : x u v = 1 := by
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
    · rw [show v = 1 by omega]; linarith [h.2.1 0]
    · rw [show v = 0 by omega]; linarith [h.2.1 1]
  exact ⟨2, by simp [hv]⟩

/-- Delete the unit arc a → b and identify its endpoints. F indexes
the tails, E indexes the heads. Keep both extremality and a witness
to failure of half-integrality. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ x : Fin (n+1) → Fin (n+1) → ℝ,
    x ∈ extremePoints ℝ {y | feasibleFlow y} →
    (∃ i j, ∀ k : ℕ, 2 * x i j ≠ k) →
    ∀ a b, x a b = 1 →
    ∃ (E F : Option (Fin n) ≃ Fin (n+1)) (r : Fin n),
      F none = a ∧ E none = b ∧ E (some r) = a ∧ F (some r) = b ∧
      (∀ i, i ≠ r → F (some i) = E (some i)) ∧
      let y := fun i j => x (F (some i)) (E (some j))
      y ∈ extremePoints ℝ {z | feasibleFlow z} ∧ (∃ i j, ∀ k : ℕ, 2 * y i j ≠ k)

/-- Charge the fixed arc on arrival at the contracted vertex. The new
metric still has every Hamiltonian tour of cost at least one, and has
the same LP objective. Individual new costs may exceed one. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (E F : Option (Fin n) ≃ Fin (n+1)) (r : Fin n),
    E (some r) = F none → F (some r) = E none →
    (∀ i, i ≠ r → F (some i) = E (some i)) →
    ∀ (x c : Fin (n+1) → Fin (n+1) → ℝ), feasibleFlow x → x (F none) (E none) = 1 →
    directedCosts c → (∀ p, 1 ≤ cycleCost (Nat.succ_pos n) c p) →
    let y := fun i j => x (F (some i)) (E (some j))
    feasibleFlow y →
    let d := fun i j => if i = j then 0 else
      c (F (some i)) (E (some j)) + c (E (some j)) (F (some j))
    directedCosts d ∧ (∀ p, 1 ≤ cycleCost (by omega : 0 < n) d p) ∧
      flowCost d y = flowCost c x

/-- It remains to check the extreme pairs with no arc of flow one. -/
def H3 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → Fin n → ℝ),
    x ∈ extremePoints ℝ {y | feasibleFlow y} →
    (∃ u v, ∀ k : ℕ, 2 * x u v ≠ k) → (∀ u v, x u v < 1) →
    ∀ c : Fin n → Fin n → ℝ,
    c ∈ extremePoints ℝ {d | directedCosts d ∧ (∀ u v, d u v ≤ 1) ∧
      ∀ p, 1 ≤ cycleCost (by omega : 0 < n) d p} →
    1 ≤ 2 * flowCost c x

theorem main : H1 → H2 → H3 → OMA.R_atsp_subtour_factor_two_R1.H2 := by
  intro contract metric small n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn x hx frac c hc
    by_cases h : ∀ u v, x u v < 1
    · exact small n hn x hx frac h c hc
    push Not at h
    obtain ⟨a,b,hab⟩ := h
    have feas : feasibleFlow x := hx.1
    have unit : x a b = 1 := le_antisymm
      ((Finset.single_le_sum (s := Finset.univ) (f := x a) (fun j _ => feas.1 a j)
          (Finset.mem_univ b)).trans (feas.2.2.1 a).le) hab
    have hn' : 3 ≤ n := by
      by_contra! h2
      have en : n = 2 := by omega
      subst n
      obtain ⟨i,j,hij⟩ := frac
      obtain ⟨k,hk⟩ := at_two x feas i j
      exact hij k hk
    cases n with
    | zero => omega
    | succ m =>
      have hm : 2 ≤ m := by omega
      obtain ⟨E,F,r,fa,eb,ea,fb,off,hy,fr⟩ := contract m hm x hx frac a b unit
      let y : Fin m → Fin m → ℝ := fun i j => x (F (some i)) (E (some j))
      have fy : feasibleFlow y := hy.1
      obtain ⟨hd,ht,eq⟩ := metric m hm E F r (ea.trans fa.symm) (fb.trans eb.symm) off
        x c feas (by rw [fa,eb]; exact unit) hc.1.1 hc.1.2.2 fy
      obtain ⟨d,hD,le⟩ := normalize_costs (show 0 < m by omega) hd fy zero_lt_one ht
      obtain ⟨e,he,le'⟩ := extreme_min (compact_costs (show 0 < m by omega)) hD
        (fun z => flowCost z y) (by unfold flowCost; fun_prop) (by
          intro s t u v
          simp [flowCost, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])
      have lo := ih m (Nat.lt_succ_self m) hm y hy fr e he
      rw [eq,div_one] at le
      linarith only [lo,le',le]

end OMA.R_atsp_subtour_factor_two_R1_H2_R1
