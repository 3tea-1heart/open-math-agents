import OMAStatements.S_mo_126546

namespace BinomialPutParity

open OMA.S_mo_126546 Set

private theorem up_pos {u : ℝ} (hu : 0 < u) : 0 < upProb u := by unfold upProb; positivity

private theorem down_pos {u : ℝ} (hu : 0 < u) : 0 < downProb u := by unfold downProb; positivity

-- A tree step is a weighted average, hence monotone in the two values it averages.
private theorem avg_le {u a b c d : ℝ} (hu : 0 < u) (h : a ≤ c) (h' : b ≤ d) :
    upProb u*a + downProb u*b ≤ upProb u*c + downProb u*d :=
  add_le_add (mul_le_mul_of_nonneg_left h (up_pos hu).le)
    (mul_le_mul_of_nonneg_left h' (down_pos hu).le)

-- Jensen: the two successors of s average back to s.
private theorem jensen {u : ℝ} (hu : 0 < u) {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (s : ℝ) :
    f s ≤ step u f s := by
  have h := hf.2 (mem_univ (s*u)) (mem_univ (s/u)) (up_pos hu).le (down_pos hu).le
    (show upProb u + downProb u = 1 by unfold upProb downProb; field_simp)
  have e : upProb u • (s*u) + downProb u • (s/u) = s := by
    simp only [smul_eq_mul, upProb, downProb]
    field_simp; ring
  rwa [e] at h

private theorem payoff_convex : ConvexOn ℝ univ payoff :=
  ((convexOn_const 1 convex_univ).sub (concaveOn_id convex_univ)).sup (convexOn_const 0 convex_univ)

private theorem european_convex {u : ℝ} (hu : 0 < u) : ∀ n, ConvexOn ℝ univ (european u n)
  | 0 => payoff_convex
  | n+1 =>
    (((european_convex hu n).comp_linearMap (LinearMap.mulRight ℝ u)).smul (up_pos hu).le).add
      (((european_convex hu n).comp_linearMap (LinearMap.mulRight ℝ u⁻¹)).smul (down_pos hu).le)

private theorem european_dominates {u : ℝ} (hu : 0 < u) (s : ℝ) : ∀ n, payoff s ≤ european u n s
  | 0 => le_rfl
  | n+1 => (european_dominates hu s n).trans (jensen hu (european_convex hu n) s)

theorem american_eq {u : ℝ} (hu : 0 < u) : ∀ n s, american u n s = european u n s
  | 0, _ => rfl
  | n+1, s => by
    rw [american, funext (american_eq hu n)]
    exact max_eq_right (european_dominates hu s (n+1))

-- The first n steps of the tree can be read as a lattice walk over the value at depth m.
private theorem tree {u : ℝ} (hu : 0 < u) (m : ℕ) : ∀ n z,
    european u (n+m) (u^z) = lattice u n (fun j => european u m (u^j)) z
  | 0, z => by rw [Nat.zero_add]; rfl
  | n+1, z => by
    rw [Nat.add_right_comm]
    simp only [european, step, lattice, ← zpow_add_one₀ hu.ne', div_eq_mul_inv,
      ← zpow_sub_one₀ hu.ne', tree hu m n]

private theorem lattice_add (u c : ℝ) (f g : ℤ → ℝ) : ∀ n z,
    lattice u n (fun x => f x + c*g x) z = lattice u n f z + c*lattice u n g z
  | 0, _ => rfl
  | n+1, z => by simp only [lattice, lattice_add u c f g n]; ring

private theorem lattice_mono {u : ℝ} (hu : 0 < u) {f g : ℤ → ℝ} (h : ∀ z, f z ≤ g z) :
    ∀ n z, lattice u n f z ≤ lattice u n g z
  | 0, z => h z
  | n+1, _ => avg_le hu (lattice_mono hu h n _) (lattice_mono hu h n _)

private theorem lattice_nonneg {u : ℝ} (hu : 0 < u) : ∀ n z, 0 ≤ lattice u n atStrike z
  | 0, z => by unfold lattice atStrike; positivity
  | n+1, _ => add_nonneg (mul_nonneg (up_pos hu).le (lattice_nonneg hu n _))
      (mul_nonneg (down_pos hu).le (lattice_nonneg hu n _))

private theorem central_positive {u : ℝ} (hu : 0 < u) : ∀ k, 0 < lattice u (2*k) atStrike 0
  | 0 => by norm_num [lattice, atStrike]
  | k+1 => by
    have := central_positive hu k
    have := up_pos hu
    have := down_pos hu
    have := lattice_nonneg hu (2*k) 2
    have := lattice_nonneg hu (2*k) (-2)
    show 0 < lattice u (2*k+1+1) atStrike 0
    simp only [lattice]
    norm_num
    positivity

private theorem odd_zero (u : ℝ) : ∀ (n : ℕ) (z : ℤ), (z+(n : ℤ))%2 ≠ 0 → lattice u n atStrike z = 0
  | 0, _, h => if_neg (by omega)
  | n+1, z, h => by simp (disch := omega) only [lattice, odd_zero u n, mul_zero, add_zero]

-- One extra step changes the value only at the strike.
private theorem one_step_gain {u : ℝ} (hu : 1 < u) (z : ℤ) :
    european u 1 (u^z) = european u 0 (u^z) + (u-1)/(u+1)*atStrike z := by
  have hu0 : 0 < u := by linarith
  have h2 : u^z/u ≤ u^z := div_le_self (by positivity) hu.le
  have h3 : u^z ≤ u^z*u := le_mul_of_one_le_right (by positivity) hu.le
  change upProb u * max (1-u^z*u) 0 + downProb u * max (1-u^z/u) 0 = max (1-u^z) 0 + _
  unfold upProb downProb atStrike
  rcases lt_trichotomy z 0 with h | rfl | h
  · have h1 : u^z*u ≤ 1 := zpow_add_one₀ hu0.ne' z ▸ zpow_le_one_of_nonpos₀ hu.le h
    rw [max_eq_left (sub_nonneg.2 h1), max_eq_left (sub_nonneg.2 (h3.trans h1)),
      max_eq_left (sub_nonneg.2 (h2.trans (h3.trans h1))), if_neg h.ne]
    field_simp; ring
  · simp only [zpow_zero, if_true] at h2 h3 ⊢
    rw [max_eq_right (sub_nonpos.2 h3), max_eq_left (sub_nonneg.2 h2), sub_self, max_self]
    field_simp; ring
  · have h1 : 1 ≤ u^z/u := by
      rw [div_eq_mul_inv, ← zpow_sub_one₀ hu0.ne']; exact one_le_zpow₀ hu.le (by omega)
    rw [max_eq_right (sub_nonpos.2 h1), max_eq_right (sub_nonpos.2 (h1.trans h2)),
      max_eq_right (sub_nonpos.2 (h1.trans (h2.trans h3))), if_neg h.ne']
    ring

private theorem strike_step {u : ℝ} (hu : 1 < u) : european u 1 1 = (u-1)/(u+1) := by
  simpa [european, payoff, atStrike] using one_step_gain hu 0

private theorem horizon_gain {u : ℝ} (hu : 1 < u) (n : ℕ) :
    european u (n+1) 1 = european u n 1 + (u-1)/(u+1)*lattice u n atStrike 0 := by
  have hu0 : 0 < u := by linarith
  have h := lattice_add u ((u-1)/(u+1)) (fun j => european u 0 (u^j)) atStrike n 0
  rw [← funext (one_step_gain hu), ← tree hu0, ← tree hu0, zpow_zero] at h
  exact h

theorem exact_parity (u : ℝ) (hu : 1 < u) (k : ℕ) :
    0 < centralMass u k ∧
    american u (2*k+2) 1 = american u (2*k+1) 1 ∧
    american u (2*k+1) 1 - american u (2*k) 1 = centralMass u k * ((u-1)/(u+1)) := by
  have hu0 : 0 < u := by linarith
  refine ⟨central_positive hu0 k, ?_, ?_⟩ <;> simp only [american_eq hu0]
  · rw [horizon_gain hu (2*k+1), odd_zero u (2*k+1) 0 (by omega), mul_zero, add_zero]
  · rw [horizon_gain hu, centralMass]; ring

-- At the strike the one-step value increases with u, everywhere else it does not decrease.
private theorem step_spread {u v : ℝ} (hu : 1 < u) (huv : u ≤ v) (s : ℝ) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ univ f) : step u f s ≤ step v f s := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have h3 : 0 ≤ u*v-1 := by nlinarith
  have h4 : 0 ≤ v-u := by linarith
  have h5 : 0 < v^2-1 := by nlinarith
  have h6 : v^2-1 ≠ 0 := h5.ne'
  have key (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (h : a*(s*v)+b*(s/v) = x) :
      f x ≤ a*f (s*v) + b*f (s/v) := h ▸ hf.2 (mem_univ _) (mem_univ _) ha hb hab
  refine (avg_le hu0
    (key ((u*v-1)/(v^2-1)) (v*(v-u)/(v^2-1)) (s*u) (by positivity) (by positivity)
      (by field_simp; ring) (by field_simp; ring))
    (key ((v-u)/(u*(v^2-1))) (v*(u*v-1)/(u*(v^2-1))) (s/u) (by positivity) (by positivity)
      (by field_simp; ring) (by field_simp; ring))).trans_eq ?_
  unfold step upProb downProb
  field_simp
  ring

private theorem mixed_bound {u v : ℝ} (hu : 1 < u) (huv : u ≤ v) : ∀ n z,
    lattice u n (fun j => european v 1 (u^j)) z ≤ european v (n+1) (u^z)
  | 0, _ => le_rfl
  | n+1, _ => by
    have hu0 : 0 < u := by linarith
    refine (avg_le hu0 (mixed_bound hu huv n _) (mixed_bound hu huv n _)).trans ?_
    rw [zpow_add_one₀ hu0.ne', zpow_sub_one₀ hu0.ne', ← div_eq_mul_inv]
    exact step_spread hu huv _ (european_convex (hu0.trans_le huv) _)

private theorem odd_price_strict {u v : ℝ} (hu : 1 < u) (huv : u < v) (k : ℕ) :
    european u (2*k+1) 1 < european v (2*k+1) 1 := by
  have hu0 : 0 < u := by linarith
  have hd : european u 1 1 < european v 1 1 := by
    rw [strike_step hu, strike_step (hu.trans huv), div_lt_div_iff₀] <;> linarith
  have h := lattice_mono hu0
    (f := fun z => european u 1 (u^z) + (european v 1 1 - european u 1 1)*atStrike z)
    (g := fun z => european v 1 (u^z)) (fun z => by
      unfold atStrike
      split_ifs with hz
      · simp [hz]
      · rw [mul_zero, add_zero]
        exact step_spread hu huv.le _ payoff_convex) (2*k) 0
  rw [lattice_add, ← tree hu0, zpow_zero] at h
  refine (lt_add_of_pos_right _ (mul_pos (sub_pos.2 hd) (central_positive hu0 k))).trans_le
    (h.trans ?_)
  simpa only [zpow_zero] using mixed_bound hu huv.le (2*k) 0

theorem scaled_parity (a : ℝ) (ha : 0 < a) (k : ℕ) :
    american (scaledUp a (2*k+2)) (2*k+2) 1 <
      american (scaledUp a (2*k+1)) (2*k+1) 1 := by
  have hu : 1 < scaledUp a (2*k+2) := Real.one_lt_exp_iff.2 (by positivity)
  have hle : scaledUp a (2*k+2) < scaledUp a (2*k+1) :=
    Real.exp_lt_exp.2 (div_lt_div_of_pos_left ha (by positivity)
      (Real.sqrt_lt_sqrt (by positivity) (by norm_num)))
  rw [(exact_parity _ hu k).2.1, american_eq (zero_lt_one.trans hu),
    american_eq (zero_lt_one.trans (hu.trans hle))]
  exact odd_price_strict hu hle k

end BinomialPutParity

theorem OMA.solution : type_of% @OMA.S_mo_126546.main :=
  ⟨fun _ hu => BinomialPutParity.american_eq (zero_lt_one.trans hu),
    BinomialPutParity.exact_parity, BinomialPutParity.scaled_parity⟩
