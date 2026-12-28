import OMAStatements.S_lennard_jones_plane_ground_state_triangular
import Mathlib

/-!
# Planar Lennard–Jones crystallization via a rational moment inequality

Credit: @remuonageru

Put A = ∑ r⁻⁶ and B = ∑ r⁻¹² over unordered pairs. A uniform rescaling
changes the energy to t² B - 2 t A, with t the inverse sixth power of
the scale. The inequality A² ≤ C N B removes that scale entirely.
It suffices to test integer point sets because the inequality is homogeneous.
H2 asks for one finite rational certificate for each integer configuration.
The certificate bounds the energy advantage of a trial triangular lattice
by summing in a finite box. Every omitted term has the favorable sign.

Conversely, if the proposed bound holds, every finite cluster satisfies it
strictly. A second, distant copy would otherwise violate it. Applying this to
the optimally scaled cluster leaves room to approximate the triangular
optimum by a rational scale parameter and one finite box (lemma necessary).
Thus, given the convergence H1, the certificate criterion is equivalent to
the universal bound.

Clusters of up to nine sites need no H2. For eight sites, split into
two groups of four. In each group some squared distance is at least
twice another, forcing a loss of at least 49/65 from ideal pair binding.
For nine points, Turán's theorem gives nine pairs of squared length at
least twice the shortest squared length. Sharing the shortest pair's
loss among them gives a total loss of at least 441/73. A radius-two
lattice box at u = 21/20 certifies the required benchmark 333/100.

Blanc and Lewin, https://arxiv.org/abs/1504.01153, §§1.2–1.3.
Bétermin, https://arxiv.org/abs/2104.09795, Definition 2.2 and Theorem 1.1.
The benchmark sums run over both signs of a lattice vector, which accounts
for the factor two in comparison with unordered pairs in a cluster.
-/

namespace OMA.R_lennard_jones_plane_ground_state_triangular_R1
open OMA.S_lennard_jones_plane_ground_state_triangular Filter Topology
open scoped Classical


/-- Convergence of the triangular Epstein series above dimension two. -/
def H1 : Prop :=
  ∀ s : ℝ, 2 < s → Summable (fun ab : ℤ × ℤ =>
    if ab = 0 then (0 : ℝ) else ‖triangular ab.1 ab.2‖ ^ (-s))

lemma triangular_sq (a b : ℤ) :
    ‖triangular a b‖ ^ 2 = (a : ℝ)^2 + a*b + (b : ℝ)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [triangular, div_pow, mul_pow, Real.sq_sqrt]
  ring

/-- The squared length is a positive integer off the origin. -/
lemma triangular_min {a b : ℤ} (h : (a,b) ≠ 0) : 1 ≤ ‖triangular a b‖ := by
  have q : 0 < a^2 + a*b + b^2 := by
    by_cases ha : a = 0
    · subst a
      have hb : b ≠ 0 := fun hb => h (by simp [hb])
      simpa using sq_pos_of_ne_zero hb
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg (a+b), sq_nonneg b]
  have hsq : 1 ≤ ‖triangular a b‖ ^ 2 := by
    rw [triangular_sq]
    exact_mod_cast (show 1 ≤ a^2 + a*b + b^2 by omega)
  nlinarith [norm_nonneg (triangular a b)]

/-- The six unit vectors contribute six at both exponents. All other
lengths are at least one, so raising the exponent decreases the sum. -/
lemma zeta_bounds (h : H1) : 0 < zeta 12 ∧ 3 ≤ zeta 6 ^ 2 / (2 * zeta 12) := by
  let f := fun (s : ℝ) (ab : ℤ × ℤ) =>
    if ab = 0 then (0 : ℝ) else ‖triangular ab.1 ab.2‖ ^ (-s)
  let shell : Finset (ℤ × ℤ) := {(1,0), (-1,0), (0,1), (0,-1), (1,-1), (-1,1)}
  have card : shell.card = 6 := by decide
  have unit : ∀ p ∈ shell, p ≠ 0 ∧ p.1^2 + p.1*p.2 + p.2^2 = 1 := by decide
  have six (s : ℝ) (hs : 2 < s) : 6 ≤ zeta s := by
    have sum : ∑ p ∈ shell, f s p = 6 := by
      calc
        _ = ∑ _p ∈ shell, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          obtain ⟨h0,hq⟩ := unit p hp
          have hsq : ‖triangular p.1 p.2‖ ^ 2 = 1 := by
            rw [triangular_sq]
            exact_mod_cast hq
          have hn : ‖triangular p.1 p.2‖ = 1 := by
            nlinarith [norm_nonneg (triangular p.1 p.2)]
          simp [f, h0, hn]
        _ = 6 := by simp [card]
    rw [← sum]
    exact (h s hs).sum_le_tsum shell (fun p _ => by unfold f; split_ifs <;> positivity)
  have hle : zeta 12 ≤ zeta 6 := by
    apply (h 12 (by norm_num)).tsum_le_tsum _ (h 6 (by norm_num))
    rintro ⟨a,b⟩
    by_cases hp : (a,b) = 0
    · simp [hp]
    simp only [if_neg hp]
    exact Real.rpow_le_rpow_of_exponent_le (triangular_min hp) (by norm_num)
  have h6 := six 6 (by norm_num)
  have h12 := six 12 (by norm_num)
  refine ⟨by linarith, (le_div_iff₀ (by linarith : 0 < 2 * zeta 12)).mpr ?_⟩
  nlinarith

/-- A certificate consists of a rational scale parameter u and an integer
box radius m. The first bound ensures the omitted terms are nonnegative. -/
def H2 : Prop :=
  let Z := fun (k : ℕ) (S : Finset (ℤ × ℤ)) =>
    ∑ p ∈ S, ((((p.1:ℚ)^2 + (p.1:ℚ)*p.2 + (p.2:ℚ)^2) ^ k)⁻¹)
  let box := fun m : ℕ => Finset.Icc (-(m : ℤ), -(m : ℤ)) ((m : ℤ), (m : ℤ))
  ∀ N : ℕ, 10 ≤ N → ∀ z : Fin N → Fin 2 → ℤ, Function.Injective z →
    let D := fun i j => ∑ k : Fin 2, (((z i k : ℚ) - z j k) ^ 2)
    let A := ∑ i, ∑ j ∈ Finset.Ioi i, ((D i j) ^ 3)⁻¹
    let B := ∑ i, ∑ j ∈ Finset.Ioi i, ((D i j) ^ 6)⁻¹
    ∃ (u : ℚ) (m : ℕ), 0 < u ∧ 4*u ≤ ((m:ℚ)+1)^6 ∧
      2*A^2 < (2*u*Z 3 (box m) - u^2*Z 6 (box m)) * N * B

lemma cluster_bound (x y c : ℝ) (hy : 0 < y) (h : x^2 ≤ c*y) : -c ≤ y - 2*x := by
  apply le_of_mul_le_mul_right _ hy
  nlinarith [sq_nonneg (x-y)]

lemma small_cluster {N : ℕ} (hN : 2 ≤ N) (h : N < 8) (x : Fin N → E2)
    {C : ℝ} (hc : 3 ≤ C) : -C * N ≤ energy x := by
  have cnt (k : ℕ) (hk : 2 ≤ k) (hk' : k < 8) :
      (∑ i : Fin k, (Finset.Ioi i).card) ≤ 3*k := by
    interval_cases k <;> decide
  have c : (∑ i : Fin N, ((Finset.Ioi i).card : ℝ)) ≤ 3 * (N:ℝ) :=
    by exact_mod_cast cnt N hN h
  calc
    _ ≤ -(∑ i : Fin N, ((Finset.Ioi i).card : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) N)]
    _ = ∑ i : Fin N, ∑ _j ∈ Finset.Ioi i, (-1:ℝ) := by simp
    _ ≤ energy x := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [show (12:ℕ) = 6*2 from rfl, pow_mul, ← inv_pow]
      nlinarith [sq_nonneg (((dist (x i) (x j))^6)⁻¹ - 1)]

lemma partial_zeta (h : H1) (k : ℕ) (hk : 1 < k) :
    Tendsto (fun S : Finset (ℤ × ℤ) =>
      (((∑ p ∈ S, ((((p.1:ℚ)^2 + (p.1:ℚ)*p.2 + (p.2:ℚ)^2) ^ k)⁻¹)) : ℚ) : ℝ))
      atTop (𝓝 (zeta (2 * (k:ℝ)))) := by
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have hsum := (h (2 * k) (by linarith)).hasSum
  apply Tendsto.congr' _ hsum
  filter_upwards with S
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with hp
  · subst p
    simp [show k ≠ 0 by omega]
  · rw [Real.rpow_neg (norm_nonneg _), Real.rpow_mul (norm_nonneg _), Real.rpow_two,
      Real.rpow_natCast, triangular_sq]
    push_cast
    rfl

/-- Outside a large enough box every lattice summand has the desired sign. -/
lemma tail_pos {m : ℕ} {u : ℚ} (hu : 0 ≤ u) (hm : 4*u ≤ ((m : ℚ)+1)^6)
    (p : ℤ × ℤ) (hp : p ∉ Finset.Icc (-(m : ℤ), -(m : ℤ)) ((m : ℤ), (m : ℤ))) :
    let q := (p.1 : ℚ)^2 + (p.1 : ℚ)*p.2 + (p.2 : ℚ)^2
    0 ≤ 2*u*(q^3)⁻¹ - u^2*(q^6)⁻¹ := by
  intro q
  have outside : (m : ℤ) + 1 ≤ |p.1| ∨ (m : ℤ) + 1 ≤ |p.2| := by
    by_contra! h
    simp only [abs_lt] at h
    apply hp
    exact Finset.mem_Icc.mpr ⟨⟨by dsimp; omega, by dsimp; omega⟩,
      ⟨by dsimp; omega, by dsimp; omega⟩⟩
  have lower : ((m : ℚ) + 1)^2 ≤ 2*q := by
    have hb : (m : ℚ) + 1 ≤ |(p.1 : ℚ)| ∨ (m : ℚ) + 1 ≤ |(p.2 : ℚ)| := by
      exact_mod_cast outside
    have hsum := sq_nonneg ((p.1 : ℚ) + p.2)
    unfold q
    rcases hb with h|h
    · have hs := pow_le_pow_left₀ (by positivity) h 2
      rw [sq_abs] at hs
      nlinarith [sq_nonneg (p.2 : ℚ)]
    · have hs := pow_le_pow_left₀ (by positivity) h 2
      rw [sq_abs] at hs
      nlinarith [sq_nonneg (p.1 : ℚ)]
  have hq : 0 < q := by nlinarith [show (0 : ℚ) < ((m : ℚ)+1)^2 by positivity]
  have huq : u ≤ 2*q^3 := by
    have hh := pow_le_pow_left₀ (by positivity) lower 3
    rw [← pow_mul, mul_pow] at hh
    norm_num at hh
    linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left huq hu]

lemma exhaust_boxes :
    Tendsto (fun m : ℕ => Finset.Icc (-(m : ℤ), -(m : ℤ)) ((m : ℤ), (m : ℤ)))
      atTop atTop := by
  exact (Finset.tendsto_Icc_neg_atTop_atTop (α := ℤ × ℤ)).comp
    (tendsto_atTop_diagonal.comp tendsto_natCast_atTop_atTop)

lemma potential_limit (h : H1) (u : ℚ) :
  let Z := fun (k : ℕ) (S : Finset (ℤ × ℤ)) =>
    ∑ p ∈ S, ((((p.1:ℚ)^2 + (p.1:ℚ)*p.2 + (p.2:ℚ)^2) ^ k)⁻¹)
  Tendsto (fun S => ((2*u*Z 3 S - u^2*Z 6 S : ℚ) : ℝ)) atTop
      (𝓝 (2*(u:ℝ)*zeta 6 - (u:ℝ)^2*zeta 12)) := by
  intro Z
  have p := partial_zeta h 3 (by decide)
  have q := partial_zeta h 6 (by decide)
  norm_num only [Nat.cast_ofNat, show (2:ℝ) * 3 = 6 by norm_num,
    show (2:ℝ) * 6 = 12 by norm_num] at p q
  simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow]
  exact (p.const_mul (2*(u:ℝ))).sub (q.const_mul ((u:ℝ)^2))

lemma potential_lower (h : H1) {u : ℚ} {m : ℕ} (hu : 0 < u)
    (hm : 4*u ≤ ((m:ℚ)+1)^6) :
  let Z := fun (k : ℕ) (S : Finset (ℤ × ℤ)) =>
    ∑ p ∈ S, ((((p.1:ℚ)^2 + (p.1:ℚ)*p.2 + (p.2:ℚ)^2) ^ k)⁻¹)
  let box := fun m : ℕ => Finset.Icc (-(m : ℤ), -(m : ℤ)) ((m : ℤ), (m : ℤ))
  ((2*u*Z 3 (box m) - u^2*Z 6 (box m) : ℚ) : ℝ) ≤
      2 * (zeta 6 ^ 2 / (2 * zeta 12)) := by
  intro Z box
  have hp := (zeta_bounds h).1
  refine le_trans (b := 2*(u:ℝ)*zeta 6 - (u:ℝ)^2*zeta 12) ?_ ?_
  · apply ge_of_tendsto (potential_limit h u)
    filter_upwards [eventually_ge_atTop (box m)] with S hS
    apply Rat.cast_le.mpr
    unfold Z
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS fun p _ hp' => tail_pos hu.le hm p hp'
  · field_simp
    nlinarith [sq_nonneg (zeta 6 - (u:ℝ)*zeta 12)]

lemma certificate_exists (h : H1) {a b : ℚ} {N : ℕ}
    (ha : (a:ℝ)^2 < (zeta 6 ^ 2 / (2 * zeta 12) * N) * (b : ℝ)) :
  let Z := fun (k : ℕ) (S : Finset (ℤ × ℤ)) =>
    ∑ p ∈ S, ((((p.1:ℚ)^2 + (p.1:ℚ)*p.2 + (p.2:ℚ)^2) ^ k)⁻¹)
  let box := fun m : ℕ => Finset.Icc (-(m : ℤ), -(m : ℤ)) ((m : ℤ), (m : ℤ))
  ∃ (u : ℚ) (m : ℕ), 0 < u ∧ 4*u ≤ ((m:ℚ)+1)^6 ∧
      2*a^2 < (2*u*Z 3 (box m) - u^2*Z 6 (box m)) * N * b := by
  intro Z box
  have hp := (zeta_bounds h).1
  have hp' : 0 < zeta 6 := by
    have hp6 : 0 ≤ zeta 6 := tsum_nonneg fun i => by split_ifs <;> positivity
    have hc := (zeta_bounds h).2
    rw [le_div_iff₀ (by positivity)] at hc
    nlinarith
  let v := zeta 6 / zeta 12
  let f := fun t : ℝ => (2*t*zeta 6 - t^2*zeta 12) * N * b
  have hv : 0 < v := div_pos hp' hp
  have ht : 2*(a:ℝ)^2 < f v := by
    have e : f v = 2 * ((zeta 6 ^ 2 / (2 * zeta 12) * N) * (b:ℝ)) := by
      unfold f v
      field_simp
      ring
    rw [e]
    linarith
  have near : ∀ᶠ t in 𝓝 v, 0 < t ∧ 2 * (a:ℝ)^2 < f t :=
    (lt_mem_nhds hv).and ((show Continuous f by unfold f; fun_prop).continuousAt.eventually
      (lt_mem_nhds ht))
  obtain ⟨l,r,⟨hl,hr⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  obtain ⟨u, hu, hu'⟩ := exists_rat_btwn (hl.trans hr)
  obtain ⟨hu0,hf⟩ := hs (show (u:ℝ) ∈ Set.Ioo l r from ⟨hu,hu'⟩)
  have pp := potential_limit h u
  have lim := ((pp.comp exhaust_boxes).mul_const (N:ℝ)).mul_const (b:ℝ)
  obtain ⟨k,hk⟩ := exists_nat_gt (4*u)
  obtain ⟨m, hm, hm'⟩ := ((eventually_ge_atTop k).and (lim.eventually (lt_mem_nhds hf))).exists
  refine ⟨u,m,by exact_mod_cast hu0,?_,?_⟩
  · have hkm : (k:ℚ) ≤ m := by exact_mod_cast hm
    exact (hk.le.trans hkm).trans ((show (m:ℚ) ≤ m+1 by linarith).trans
      (le_self_pow₀ (by simp) (by decide)))
  · change 2 * (a:ℝ)^2 < ((2*u*Z 3 (box m) - u^2*Z 6 (box m) : ℚ):ℝ) * N * b at hm'
    exact_mod_cast hm'

lemma moments (h₁ : H1) (h₂ : H2) {N : ℕ} (hN : 10 ≤ N)
    (z : Fin N → Fin 2 → ℤ) (hz : Function.Injective z) :
    let D := fun i j => ∑ k : Fin 2, (((z i k : ℝ) - z j k) ^ 2)
    (∑ i, ∑ j ∈ Finset.Ioi i, ((D i j) ^ 3)⁻¹)^2 ≤
      (zeta 6 ^ 2 / (2 * zeta 12) * N) * ∑ i, ∑ j ∈ Finset.Ioi i, ((D i j) ^ 6)⁻¹ := by
  let d := fun i j => ∑ k : Fin 2, (((z i k : ℚ) - z j k) ^ 2)
  let a := ∑ i, ∑ j ∈ Finset.Ioi i, ((d i j) ^ 3)⁻¹
  let b := ∑ i, ∑ j ∈ Finset.Ioi i, ((d i j) ^ 6)⁻¹
  obtain ⟨u,m,hu,hm,hc⟩ := h₂ N hN z hz
  let Z := fun (k : ℕ) (S : Finset (ℤ × ℤ)) =>
    ∑ p ∈ S, ((((p.1:ℚ)^2 + (p.1:ℚ)*p.2 + (p.2:ℚ)^2) ^ k)⁻¹)
  let box := fun m : ℕ => Finset.Icc (-(m : ℤ), -(m : ℤ)) ((m : ℤ), (m : ℤ))
  let t : ℚ := 2*u*Z 3 (box m) - u^2*Z 6 (box m)
  change 2*a^2 < t * N * b at hc
  have hct : 2*(a:ℝ)^2 < (t:ℝ) * N * b := by exact_mod_cast hc
  have hb : 0 ≤ (b:ℝ) := by
    have hn : 0 ≤ b := by
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      dsimp only [d]
      positivity
    exact_mod_cast hn
  have htu := potential_lower h₁ hu hm
  have htb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right htu (Nat.cast_nonneg N)) hb
  have hh : (a:ℝ)^2 ≤ (zeta 6^2 / (2*zeta 12) * N) * b := by
    unfold t at hct
    linarith only [hct,htb]
  dsimp only [a,b,d] at hh
  push_cast at hh
  exact hh



section GridApproximation

open Filter
open scoped Topology

/-- Floor rounding on a mesh of size 1/m converges even for negative coordinates. -/
private lemma grid_scalar (x : ℝ) :
    Tendsto (fun m : ℕ => (m:ℝ)⁻¹ * (⌊(m:ℝ) * x⌋ : ℝ)) atTop (𝓝 x) := by
  have hi : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun m : ℕ => x - (m : ℝ)⁻¹) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hp : 0 < (m:ℝ) := by exact_mod_cast hm
    rw [le_inv_mul_iff₀ hp, mul_sub, mul_inv_cancel₀ hp.ne']
    linarith [Int.lt_floor_add_one ((m:ℝ)*x)]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hp : 0 < (m:ℝ) := by exact_mod_cast hm
    rw [inv_mul_le_iff₀ hp]
    exact Int.floor_le _

/-- Integer squared distances suffice on the rescaled grid. -/
private lemma grid_power {N : ℕ} (z : Fin N → Fin 2 → ℤ) (m k : ℕ) :
    let D := fun i j => ∑ t : Fin 2, (((z i t : ℝ) - z j t)^2)
    let y := fun i => (m:ℝ)⁻¹ • (WithLp.toLp 2 (fun t => (z i t : ℝ)) : E2)
    (∑ i, ∑ j ∈ Finset.Ioi i, (dist (y i) (y j) ^ (2*k))⁻¹) =
      (m:ℝ)^(2*k) * ∑ i, ∑ j ∈ Finset.Ioi i, ((D i j) ^ k)⁻¹ := by
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
    inv_pow, mul_inv, inv_inv, dist_eq_norm, pow_mul, pow_mul, EuclideanSpace.real_norm_sq_eq]
  rfl

private lemma grid_inverse_limit {N : ℕ} {x : Fin N → E2} (hx : Function.Injective x)
    {y : ℕ → Fin N → E2} (hy : ∀ i, Tendsto (fun m => y m i) atTop (𝓝 (x i))) (k : ℕ) :
    Tendsto (fun m => ∑ i, ∑ j ∈ Finset.Ioi i, (dist (y m i) (y m j) ^ k)⁻¹)
      atTop (𝓝 (∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ k)⁻¹)) := by
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j hj => ?_
  have hne : x i ≠ x j := hx.ne (Finset.mem_Ioi.mp hj).ne
  exact (((hy i).dist (hy j)).pow k).inv₀ (pow_ne_zero k (dist_ne_zero.mpr hne))

/-- The scale-invariant comparison on distinct integer sites extends to real
configurations. Floor rounding may cause collisions on coarse grids, but
injectivity persists eventually because the set of pairs is finite. -/
lemma grid_dense {N : ℕ} (C : ℝ)
    (h : ∀ z : Fin N → Fin 2 → ℤ, Function.Injective z →
      let D := fun i j => ∑ k : Fin 2, (((z i k : ℝ) - z j k) ^ 2)
      (∑ i, ∑ j ∈ Finset.Ioi i, ((D i j) ^ 3)⁻¹)^2 ≤
        C * ∑ i, ∑ j ∈ Finset.Ioi i, ((D i j) ^ 6)⁻¹)
    (x : Fin N → E2) (hx : Function.Injective x) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ 6)⁻¹)^2 ≤
      C * ∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ 12)⁻¹ := by
  let z := fun (m : ℕ) (i : Fin N) (k : Fin 2) => ⌊(m : ℝ) * x i k⌋
  let y := fun (m : ℕ) i => (m : ℝ)⁻¹ • (WithLp.toLp 2 (fun k => (z m i k : ℝ)) : E2)
  have hy (i) : Tendsto (fun m => y m i) atTop (𝓝 (x i)) := by
    have ho : Tendsto (fun m : ℕ => fun k => (m:ℝ)⁻¹ * (z m i k : ℝ))
        atTop (𝓝 (x i).ofLp) := tendsto_pi_nhds.mpr fun k => grid_scalar (x i k)
    exact (PiLp.continuous_toLp 2 _ |>.tendsto _).comp ho
  have hi : ∀ᶠ m in atTop, ∀ i j : Fin N, z m i = z m j → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    have hd := ((hy i).dist (hy j)).eventually_ne (dist_ne_zero.mpr (hx.ne hij))
    filter_upwards [hd] with m hm
    intro he
    exact False.elim (hm (dist_eq_zero.mpr (by simp only [y, he])))
  refine le_of_tendsto_of_tendsto ((grid_inverse_limit hx hy 6).pow 2)
    ((grid_inverse_limit hx hy 12).const_mul C) ?_
  filter_upwards [hi] with m hm
  have hz := h (z m) (fun {i j} he => hm i j he)
  have e₃ := grid_power (z m) m 3
  have e₆ := grid_power (z m) m 6
  change (∑ i, ∑ j ∈ Finset.Ioi i, (dist (y m i) (y m j) ^ (2*3:ℕ))⁻¹)^2 ≤
    C * ∑ i, ∑ j ∈ Finset.Ioi i, (dist (y m i) (y m j) ^ (2*6:ℕ))⁻¹
  rw [e₃, e₆, mul_pow, ← pow_mul, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hz (by positivity)

end GridApproximation

/-- A finite cluster cannot attain a universal linear lower bound. A distant
translated copy contributes the same internal energy and strictly negative
cross interactions. -/
lemma strict_energy {C : ℝ}
    (h : ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → E2, Function.Injective x → -C * N ≤ energy x)
    {N : ℕ} (hN : 2 ≤ N) (x : Fin N → E2) (hx : Function.Injective x) :
    -C * N < energy x := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun p : Fin N × Fin N => dist (x p.1) (x p.2))).bddAbove
  obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ E2 (B + 1)
  have far (i j : Fin N) : 1 < dist (x i) (x j + v) := by
    have hle : dist (x i) (x j) ≤ B := hB (Set.mem_range_self (f := fun p : Fin N × Fin N =>
      dist (x p.1) (x p.2)) (i,j))
    have ht := dist_triangle (x j) (x i) (x j + v)
    rw [dist_comm (x j) (x i), dist_self_add_right] at ht
    linarith
  let y : Fin (N + N) → E2 :=
    (Sum.elim x (fun j => x j + v)) ∘ finSumFinEquiv.symm
  have hy : Function.Injective y := by
    refine (hx.sumElim (g := fun j => x j + v) ?_ ?_).comp finSumFinEquiv.symm.injective
    · exact fun _ _ he => hx (add_right_cancel he)
    · exact fun i j => dist_ne_zero.mp (show dist (x i) (x j + v) ≠ 0 by linarith [far i j])
  have hneg (i j : Fin N) :
      (dist (x i) (x j + v) ^ 12)⁻¹ - 2 * (dist (x i) (x j + v) ^ 6)⁻¹ < 0 := by
    have hd := far i j
    have hp : 0 < (dist (x i) (x j + v) ^ 6)⁻¹ := by positivity
    have hle := inv_le_one_of_one_le₀ (one_le_pow₀ hd.le (n := 6))
    rw [show (12:ℕ) = 6*2 from rfl, pow_mul, ← inv_pow]
    nlinarith
  have hn : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have cross : (∑ i, ∑ j, ((dist (x i) (x j + v) ^ 12)⁻¹ -
      2 * (dist (x i) (x j + v) ^ 6)⁻¹)) < 0 :=
    Finset.sum_neg (fun i _ => Finset.sum_neg (fun j _ => hneg i j) hn) hn
  have hcast (i j : Fin N) : Fin.castAdd N i < Fin.castAdd N j ↔ i < j := Iff.rfl
  have hlr (i j : Fin N) : Fin.castAdd N i < Fin.natAdd N j := by
    change i.val < N + j.val
    omega
  have hrl (i j : Fin N) : ¬ Fin.natAdd N i < Fin.castAdd N j := (hlr j i).not_gt
  have he : energy y < energy x + energy x := by
    simp only [energy, ← Finset.filter_lt_eq_Ioi, Finset.sum_filter, Fin.sum_univ_add,
      y, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Sum.elim_inl, Sum.elim_inr, hcast, hlr, hrl, Fin.natAdd_lt_natAdd_iff, if_true, if_false,
      dist_add_right, Finset.sum_const_zero, Finset.sum_add_distrib]
    rw [add_zero, ← add_assoc]
    exact add_lt_add_left (add_lt_of_neg_right _ cross) _
  have bound := (h (N + N) (by omega) y hy).trans_lt he
  rw [Nat.cast_add] at bound
  linarith


/-- A strict per-particle lower bound entails a strict moment inequality.
For each shape, scale it so that the inverse sixth power of the scale is
A/B, the minimizer of the quadratic energy in that variable. -/
lemma strict_moments {C : ℝ}
    (h : ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → E2, Function.Injective x → -C * N < energy x)
    {N : ℕ} (hN : 2 ≤ N) (z : Fin N → Fin 2 → ℤ) (hz : Function.Injective z) :
    let D := fun i j => ∑ k : Fin 2, (((z i k : ℚ) - z j k) ^ 2)
    let A := ∑ i, ∑ j ∈ Finset.Ioi i, ((D i j) ^ 3)⁻¹
    let B := ∑ i, ∑ j ∈ Finset.Ioi i, ((D i j) ^ 6)⁻¹
    0 < B ∧ (A : ℝ) ^ 2 < (C * N) * (B : ℝ) := by
  intro D A B
  let x : Fin N → E2 := fun i => WithLp.toLp 2 (fun k => (z i k : ℝ))
  have hx : Function.Injective x := by
    intro i j he
    apply hz
    funext k
    have h' : (z i k : ℝ) = (z j k : ℝ) := congrArg (fun u : E2 => u k) he
    exact_mod_cast h'
  have hd (i j) : dist (x i) (x j) ^ 2 = (D i j : ℝ) := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    dsimp only [D]
    push_cast
    rfl
  have hpos (k : ℕ) : 0 < ∑ i, ∑ j ∈ Finset.Ioi i, ((D i j) ^ k)⁻¹ := by
    have nonneg (a b) : 0 ≤ D a b := by unfold D; positivity
    let i : Fin N := ⟨0, by omega⟩
    let j : Fin N := ⟨1, by omega⟩
    have hj : j ∈ Finset.Ioi i := Finset.mem_Ioi.mpr (show (0:ℕ) < 1 by decide)
    have hdist := dist_pos.mpr (hx.ne (Finset.mem_Ioi.mp hj).ne)
    have hD : 0 < D i j := by
      have hp : 0 < (D i j : ℝ) := by rw [← hd]; positivity
      exact_mod_cast hp
    refine Finset.sum_pos'
      (fun a _ => Finset.sum_nonneg fun b _ => inv_nonneg.mpr (pow_nonneg (nonneg a b) _))
      ⟨i, Finset.mem_univ i, ?_⟩
    exact Finset.sum_pos' (fun b _ => inv_nonneg.mpr (pow_nonneg (nonneg i b) _))
      ⟨j, hj, by positivity⟩
  have hA : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A from hpos 3)
  have hB : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B from hpos 6)
  refine ⟨hpos 6, ?_⟩
  let r := ((B : ℝ) / A) ^ (1/6 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr6 : r ^ 6 = (B : ℝ) / A := by
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  let y := fun i => r • x i
  have hy : Function.Injective y := by
    intro i j he
    have hd' : 0 = r * dist (x i) (x j) := by
      rw [← abs_of_pos hr, ← Real.norm_eq_abs, ← dist_smul₀]
      exact (dist_eq_zero.mpr he).symm
    exact hx (dist_eq_zero.mp ((mul_eq_zero.mp hd'.symm).resolve_left hr.ne'))
  have scale (k : ℕ) :
      (∑ i, ∑ j ∈ Finset.Ioi i, (dist (y i) (y j) ^ (2*k))⁻¹) =
      (r^(2*k))⁻¹ * ((∑ i, ∑ j ∈ Finset.Ioi i, ((D i j)^k)⁻¹ : ℚ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show dist (y i) (y j) = r * dist (x i) (x j) by
      rw [show y i = r • x i by rfl, show y j = r • x j by rfl,
        dist_smul₀, Real.norm_eq_abs, abs_of_pos hr]]
    rw [mul_pow, mul_inv, pow_mul (dist (x i) (x j)), hd]
  have he : energy y = -((A : ℝ)^2 / B) := by
    simp only [energy, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h₆ : (∑ i, ∑ j ∈ Finset.Ioi i, (dist (y i) (y j) ^ 6)⁻¹) =
        (r^6)⁻¹ * (A:ℝ) := scale 3
    have h₁₂ : (∑ i, ∑ j ∈ Finset.Ioi i, (dist (y i) (y j) ^ 12)⁻¹) =
        (r^12)⁻¹ * (B:ℝ) := scale 6
    rw [h₆, h₁₂, show r^12 = (r^6)^2 by ring, hr6]
    field_simp
    ring
  have hopt := h N hN y hy
  rw [he, neg_mul, neg_lt_neg_iff] at hopt
  exact (div_lt_iff₀ hB).mp hopt

/-- An explicit rational certificate on the 25 lattice sites of the radius-two box. -/
lemma sharp_zeta (h : H1) : (333/100:ℝ) ≤ zeta 6 ^ 2 / (2 * zeta 12) := by
  let Z := fun (k : ℕ) (S : Finset (ℤ × ℤ)) =>
    ∑ p ∈ S, ((((p.1:ℚ)^2 + (p.1:ℚ)*p.2 + (p.2:ℚ)^2) ^ k)⁻¹)
  let box := fun m : ℕ => Finset.Icc (-(m : ℤ), -(m : ℤ)) ((m : ℤ), (m : ℤ))
  have lb := potential_lower h (u := 21/20) (m := 2) (by norm_num) (by norm_num)
  have cert : (333/50:ℚ) ≤ 2*(21/20)*Z 3 (box 2) - (21/20)^2*Z 6 (box 2) := by
    have pts : Finset.Icc (-2 : ℤ) 2 = {-2,-1,0,1,2} := by
      ext a
      simp
      omega
    norm_num [Z, box, Finset.Icc_prod_def, pts, Finset.sum_product, Finset.sum_insert]
  have comp := (Rat.cast_le.mpr cert).trans lb
  norm_num at comp
  linarith

/-- The squared-distance matrix vanishes as a quadratic form on affine dependencies. -/
private lemma four_cancel (x : Fin 4 → E2) (a : Fin 4 → ℝ)
    (ha : ∑ i, a i = 0) (hb : ∑ i, a i • x i = 0) :
    ∑ i, ∑ j, 4 * a i * a j * dist (x i) (x j) ^ 2 = 0 := by
  have eq (i j : Fin 4) : 4 * a i * a j * dist (x i) (x j) ^ 2 =
      (4 * a i * ‖x i‖ ^ 2) * a j + a i * (4 * a j * ‖x j‖ ^ 2) -
      8 * inner ℝ (a i • x i) (a j • x j) := by
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← inner_sum, hb, inner_zero_right,
    ha, mul_zero, Finset.sum_const_zero, zero_mul, zero_add, sub_zero]

/-- For four sites, the diagonal correction cancels both square terms. -/
private lemma four_majorant (a : Fin 4 → ℝ) (ha : ∑ i, a i = 0) (m : ℝ) :
    ∑ i, ∑ j, m * (6 * a i * a j + a i ^ 2 + a j ^ 2 -
      (if i = j then 8 * a i ^ 2 else 0)) = 0 := by
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ha, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_zero, zero_add]
  ring

private lemma four_strict {m d a b : ℝ} (hm : 0 < m) (hlo : m < d) (hhi : d < 2 * m)
    (ha : a ≠ 0) : 4 * a * b * d < m * (6 * a * b + a ^ 2 + b ^ 2) := by
  rcases lt_trichotomy (a*b) 0 with h | h | h
  · linarith only [mul_lt_mul_of_neg_left hlo h, mul_nonneg hm.le (sq_nonneg (a + b))]
  · have hb := (mul_eq_zero.mp h).resolve_left ha
    subst b
    simp only [mul_zero, zero_mul, zero_add, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    exact mul_pos hm (sq_pos_of_ne_zero ha)
  · linarith only [mul_lt_mul_of_pos_left hhi h, mul_nonneg hm.le (sq_nonneg (a - b))]

/-- In any four distinct planar sites the diameter is at least √2 times
the minimum separation. Otherwise an affine dependence would make a
strict pointwise bound on the squared-distance form sum to 0 < 0. -/
lemma plane_four (x : Fin 4 → E2) (hx : Function.Injective x) :
    ∃ i j k l : Fin 4, i < j ∧ k < l ∧ 2 * dist (x i) (x j) ^ 2 ≤ dist (x k) (x l) ^ 2 := by
  let P := Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2)
  let D := fun p : Fin 4 × Fin 4 => dist (x p.1) (x p.2) ^ 2
  have hp : P.Nonempty := ⟨(0,1), by simp [P]⟩
  obtain ⟨p, hp, hlo⟩ := Finset.exists_min_image P D hp
  obtain ⟨q, hq, hhi⟩ := Finset.exists_max_image P D ⟨p,hp⟩
  have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
  refine ⟨p.1, p.2, q.1, q.2, hp', hq', ?_⟩
  change 2 * D p ≤ D q
  by_contra! hc
  obtain ⟨m, hm₁, hm₂⟩ := exists_between (show D q / 2 < D p by linarith)
  have hm : 0 < m := by
    have hd : 0 < D q := sq_pos_of_ne_zero (dist_ne_zero.mpr (hx.ne hq'.ne))
    linarith
  have bounds (i j : Fin 4) (hij : i ≠ j) :
      m < dist (x i) (x j) ^ 2 ∧ dist (x i) (x j) ^ 2 < 2 * m := by
    have h (r : Fin 4 × Fin 4) (hr : r ∈ P) : m < D r ∧ D r < 2 * m :=
      ⟨hm₂.trans_le (hlo r hr), (hhi r hr).trans_lt (by linarith)⟩
    rcases hij.lt_or_gt with hij | hij
    · exact h (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    · rw [dist_comm]
      exact h (j,i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  have hdep : ¬ LinearIndependent ℝ (fun i => ((1:ℝ), x i)) := by
    intro h
    simpa [Module.finrank_prod, E2] using h.fintype_card_le_finrank
  obtain ⟨a, hs, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have ha : ∑ i, a i = 0 := by
    simpa [Prod.fst_sum] using congrArg Prod.fst hs
  have hb : ∑ i, a i • x i = 0 := by
    simpa [Prod.snd_sum] using congrArg Prod.snd hs
  let L := fun i j => 4 * a i * a j * dist (x i) (x j) ^ 2
  let R := fun i j => m * (6 * a i * a j + a i ^ 2 + a j ^ 2 -
      (if i = j then 8 * a i ^ 2 else 0))
  have strict (i j : Fin 4) (hi : a i ≠ 0) (hij : i ≠ j) : L i j < R i j := by
    unfold L R
    rw [if_neg hij, sub_zero]
    exact four_strict hm (bounds i j hij).1 (bounds i j hij).2 hi
  have weak (i j : Fin 4) : L i j ≤ R i j := by
    by_cases hij : i = j
    · subst j
      simp [L, R]
      linarith
    by_cases hi : a i = 0
    · simp [L, R, hij, hi]
      positivity
    exact (strict i j hi hij).le
  have lt : (∑ i, ∑ j, L i j) < ∑ i, ∑ j, R i j := by
    refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => weak i j) ?_
    obtain ⟨l, hl⟩ := exists_ne k
    exact ⟨k, Finset.mem_univ _, Finset.sum_lt_sum (fun j _ => weak k j)
      ⟨l, Finset.mem_univ _, strict k l hk hl.symm⟩⟩
  exact (lt.ne ((four_cancel x a ha hb).trans (four_majorant a ha m).symm))

section EightCluster

/-- The squared deviations from the single-bond optimum cannot both be
small when one bond has at least twice the other's squared length.
The closest point of u ≥ 8v to (1,1) is (72/65, 9/65). -/
private lemma two_bond_gap {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (h : 2 * r^2 ≤ t^2) :
    (49/65 : ℝ) ≤ ((r^6)⁻¹ - 1)^2 + ((t^6)⁻¹ - 1)^2 := by
  have hp : 8 * r^6 ≤ t^6 := by
    calc
      _ = (2*r^2)^3 := by ring
      _ ≤ (t^2)^3 := pow_le_pow_left₀ (by positivity) h _
      _ = _ := by ring
  have hv : 8 * (t^6)⁻¹ ≤ (r^6)⁻¹ := by
    field_simp
    linarith
  have gap (u v : ℝ) (huv : 8 * v ≤ u) :
      (49/65 : ℝ) ≤ (u-1)^2 + (v-1)^2 := by
    nlinarith [sq_nonneg (u - 72/65), sq_nonneg (v - 9/65)]
  exact gap _ _ hv

/-- Each of two disjoint four-site groups supplies a penalty of 49/65
above the ideal pair energy. All other squared deviations are nonnegative. -/
lemma cluster_eight
    (four : ∀ x : Fin 4 → E2, Function.Injective x →
      ∃ i j k l : Fin 4, i < j ∧ k < l ∧ 2 * dist (x i) (x j) ^ 2 ≤ dist (x k) (x l) ^ 2)
    (x : Fin 8 → E2) (hx : Function.Injective x) : -(53/2:ℝ) ≤ energy x := by
  let P := (Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun p => p.1 < p.2)
  let F := fun p : Fin 8 × Fin 8 => ((dist (x p.1) (x p.2) ^ 6)⁻¹ - 1)^2
  have hcard : P.card = 28 := by decide
  have he : energy x = (∑ p ∈ P, F p) - 28 := by
    have hc : (∑ _p ∈ P, (1:ℝ)) = 28 := by simp [hcard]
    rw [← hc, ← Finset.sum_sub_distrib, energy]
    unfold P
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : Finset.univ.filter (fun j : Fin 8 => i < j) = Finset.Ioi i := by ext; simp
    dsimp only
    rw [← Finset.sum_filter, hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [F]
    rw [show (12:ℕ) = 6*2 from rfl, pow_mul, ← inv_pow]
    ring
  have penalty (G : Finset (Fin 8 × Fin 8)) (e : Fin 4 → Fin 8) (he : StrictMono e)
      (hm : ∀ i j, i < j → (e i, e j) ∈ G) : (49/65 : ℝ) ≤ ∑ p ∈ G, F p := by
    obtain ⟨i,j,k,l,hij,hkl,hd⟩ := four (x ∘ e) (hx.comp he.injective)
    have hr := dist_pos.mpr (hx.ne (he hij).ne)
    have ht := dist_pos.mpr (hx.ne (he hkl).ne)
    have hne : (e i,e j) ≠ (e k,e l) := by
      intro heq
      have h₁ : e i = e k := congrArg Prod.fst heq
      have h₂ : e j = e l := congrArg Prod.snd heq
      simp only [Function.comp_apply, h₁, h₂] at hd
      nlinarith
    have hs : ({(e i, e j), (e k, e l)} : Finset (Fin 8 × Fin 8)) ⊆ G := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hm i j hij, hm k l hkl⟩
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := F) hs
      (fun p _ _ => sq_nonneg _))
    rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
    exact two_bond_gap hr ht hd
  let f := fun p : Fin 8 × Fin 8 => p.1.val < 4
  let e₁ : Fin 4 → Fin 8 := fun i => ⟨i.val, by omega⟩
  let e₂ : Fin 4 → Fin 8 := fun i => ⟨i.val + 4, by omega⟩
  have h₁ : StrictMono e₁ := by intro i j hij; exact hij
  have h₂ : StrictMono e₂ := by
    intro i j hij
    exact Nat.add_lt_add_right hij 4
  have lo := penalty (P.filter f) e₁ h₁ (fun i j hij =>
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁ hij⟩, i.isLt⟩)
  have hi := penalty (P.filter (fun p => ¬f p)) e₂ h₂ (fun i j hij =>
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂ hij⟩,
      show ¬ i.val + 4 < 4 by omega⟩)
  have hb := add_le_add lo hi
  rw [Finset.sum_filter_add_sum_filter_not] at hb
  rw [he]
  linarith

end EightCluster

/-- Turán's theorem leaves at least nine distant pairs among nine sites.
The graph of close pairs is K₄-free by the four-point estimate. -/
lemma many_far (four : ∀ x : Fin 4 → E2, Function.Injective x →
    ∃ i j k l : Fin 4, i < j ∧ k < l ∧ 2 * dist (x i) (x j) ^ 2 ≤ dist (x k) (x l) ^ 2)
    (x : Fin 9 → E2) (hx : Function.Injective x) {r : ℝ}
    (hr : ∀ i j : Fin 9, i < j → r ≤ dist (x i) (x j)) (hr0 : 0 < r) :
    9 ≤ ((Finset.univ : Finset (Fin 9 × Fin 9)).filter
      (fun p => p.1 < p.2 ∧ 2*r^2 ≤ dist (x p.1) (x p.2)^2)).card := by
  let G : SimpleGraph (Fin 9) :=
    { Adj := fun i j => i ≠ j ∧ dist (x i) (x j)^2 < 2*r^2
      symm := ⟨fun i j h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have cf : G.CliqueFree (3 + 1) := by
    by_contra h
    let e := SimpleGraph.topEmbeddingOfNotCliqueFree h
    obtain ⟨i,j,k,l,hij,hkl,hfour⟩ := four (x ∘ e) (hx.comp e.injective)
    have hclose : G.Adj (e k) (e l) := e.map_adj_iff.mpr hkl.ne
    have hlow : r ≤ dist (x (e i)) (x (e j)) := by
      rcases lt_or_gt_of_ne (e.injective.ne hij.ne) with hlt|hgt
      · exact hr _ _ hlt
      · rw [dist_comm]
        exact hr _ _ hgt
    exact hclose.2.not_ge ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr0.le hlow 2) (by norm_num : (0:ℝ) ≤ 2)).trans hfour)
  have bound : G.edgeFinset.card ≤ 27 := cf.card_edgeFinset_le.trans (by norm_num)
  let pairs := (Finset.univ : Finset (Fin 9 × Fin 9)).filter (fun p => p.1 < p.2)
  let close := fun p : Fin 9 × Fin 9 => dist (x p.1) (x p.2)^2 < 2*r^2
  have total : pairs.card = 36 := by decide
  have few : (pairs.filter close).card ≤ 27 := by
    refine le_trans ?_ bound
    refine Finset.card_le_card_of_injOn (fun p => s(p.1,p.2)) ?_ ?_
    · intro p hp
      obtain ⟨hpair,hnear⟩ := Finset.mem_filter.mp hp
      exact SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr
        ⟨(Finset.mem_filter.mp hpair).2.ne, hnear⟩)
    · intro p hp q hq he
      have h₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have h₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      rcases Sym2.eq_iff.mp he with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
      · exact Prod.ext h₃ h₄
      · exact False.elim ((not_lt_of_ge h₂.le) (by rw [← h₄, ← h₃]; exact h₁))
  have partition := Finset.card_filter_add_card_filter_not (s := pairs) close
  have far : 9 ≤ (pairs.filter (fun p => ¬close p)).card := by omega
  simpa only [pairs, close, Finset.filter_filter, not_lt] using far


section NineCluster

/-- Share the shortest bond's squared deviation equally among nine far bonds.
The resulting weighted two-bond minimum occurs at (136/73,17/73). -/
private lemma weighted_bond_gap {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (h : 2 * r^2 ≤ t^2) :
    (49/73 : ℝ) ≤ ((r^6)⁻¹ - 1)^2 / 9 + ((t^6)⁻¹ - 1)^2 := by
  have hp : 8 * r^6 ≤ t^6 := by
    calc
      _ = (2*r^2)^3 := by ring
      _ ≤ (t^2)^3 := pow_le_pow_left₀ (by positivity) h _
      _ = _ := by ring
  have hv : 8 * (t^6)⁻¹ ≤ (r^6)⁻¹ := by
    field_simp
    linarith
  have gap (u v : ℝ) (huv : 8 * v ≤ u) :
      (49/73 : ℝ) ≤ (u-1)^2 / 9 + (v-1)^2 := by
    nlinarith [sq_nonneg (u - 136/73), sq_nonneg (v - 17/73)]
  exact gap _ _ hv

/-- The shortest bond and nine far bonds force a combined penalty of 441/73. -/
lemma cluster_nine (x : Fin 9 → E2) (hx : Function.Injective x)
    (many : ∀ {r : ℝ}, (∀ i j : Fin 9, i < j → r ≤ dist (x i) (x j)) → 0 < r →
      9 ≤ ((Finset.univ : Finset (Fin 9 × Fin 9)).filter
        (fun p => p.1 < p.2 ∧ 2*r^2 ≤ dist (x p.1) (x p.2)^2)).card) :
    -(2997/100:ℝ) ≤ energy x := by
  let P := (Finset.univ : Finset (Fin 9 × Fin 9)).filter (fun p => p.1 < p.2)
  let F := fun p : Fin 9 × Fin 9 => ((dist (x p.1) (x p.2) ^ 6)⁻¹ - 1)^2
  have hcard : P.card = 36 := by decide
  have he : energy x = (∑ p ∈ P, F p) - 36 := by
    have hc : (∑ _p ∈ P, (1:ℝ)) = 36 := by simp [hcard]
    rw [← hc, ← Finset.sum_sub_distrib, energy]
    unfold P
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : Finset.univ.filter (fun j : Fin 9 => i < j) = Finset.Ioi i := by ext; simp
    dsimp only
    rw [← Finset.sum_filter, hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [F]
    rw [show (12:ℕ) = 6*2 from rfl, pow_mul, ← inv_pow]
    ring
  let D := fun p : Fin 9 × Fin 9 => dist (x p.1) (x p.2)
  obtain ⟨p,hp,hmin⟩ := P.exists_min_image D (Finset.card_pos.mp (by omega))
  have hr : 0 < D p := dist_pos.mpr (hx.ne (Finset.mem_filter.mp hp).2.ne)
  have hm : ∀ i j : Fin 9, i < j → D p ≤ dist (x i) (x j) :=
    fun i j hij => hmin (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  obtain ⟨S,hS,hsize⟩ := Finset.exists_subset_card_eq (many hm hr)
  have hnot : p ∉ S := by
    intro h
    have hd : 2 * D p ^ 2 ≤ D p ^ 2 := (Finset.mem_filter.mp (hS h)).2.2
    nlinarith
  have hs : insert p S ⊆ P := by
    refine Finset.insert_subset_iff.mpr ⟨hp, fun q hq => ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hS hq)).2.1⟩
  have hsum : (∑ _q ∈ S, (49/73 : ℝ)) ≤ ∑ q ∈ S, (F p / 9 + F q) := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hq₁,hq₂⟩ := (Finset.mem_filter.mp (hS hq)).2
    exact weighted_bond_gap hr (dist_pos.mpr (hx.ne hq₁.ne)) hq₂
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hsize, nsmul_eq_mul,
    nsmul_eq_mul] at hsum
  have hb := Finset.sum_le_sum_of_subset_of_nonneg (f := F) hs (fun q _ _ => sq_nonneg _)
  rw [Finset.sum_insert hnot] at hb
  rw [he]
  norm_num at hsum
  linarith

end NineCluster

/-- Every finite configuration has a finite certificate if the proposed
bound holds. Strictness is essential for the rational approximation. -/
lemma necessary (h₁ : H1) (h : type_of% @OMA.S_lennard_jones_plane_ground_state_triangular.main) :
    H2 := by
  intro N hN z hz
  have hs := strict_moments (C := zeta 6 ^ 2 / (2 * zeta 12))
    (fun _ hn x hx => strict_energy h hn x hx) (le_trans (by decide : 2 ≤ 10) hN) z hz
  exact certificate_exists h₁ hs.2

theorem main : H1 → H2 → type_of% @OMA.S_lennard_jones_plane_ground_state_triangular.main := by
  intro h₁ h₂ N hN x hx
  obtain ⟨_, hc⟩ := zeta_bounds h₁
  by_cases h : N < 8
  · exact small_cluster hN h x hc
  by_cases he : N = 8
  · subst N
    refine le_trans ?_ (cluster_eight plane_four x hx)
    norm_num
    linarith [sharp_zeta h₁]
  by_cases hn : N = 9
  · subst N
    refine le_trans ?_ (cluster_nine x hx (fun hr hr0 => many_far plane_four x hx hr hr0))
    norm_num
    linarith [sharp_zeta h₁]
  let A := ∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ 6)⁻¹
  let B := ∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ 12)⁻¹
  let C := zeta 6 ^ 2 / (2 * zeta 12)
  have hm : A ^ 2 ≤ C * N * B :=
    grid_dense _ (moments h₁ h₂ (by omega)) x hx
  have he : energy x = B - 2 * A := by
    simp only [energy, A, B, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [he, neg_mul]
  have hb : 0 < B := by
    let i : Fin N := ⟨0, by omega⟩
    let j : Fin N := ⟨1, by omega⟩
    have hj : j ∈ Finset.Ioi i := Finset.mem_Ioi.mpr (show (0:ℕ) < 1 by decide)
    have hd : 0 < dist (x i) (x j) := dist_pos.mpr (hx.ne (Finset.mem_Ioi.mp hj).ne)
    apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
    refine ⟨i, Finset.mem_univ _, ?_⟩
    exact Finset.sum_pos' (fun _ _ => by positivity) ⟨j, hj, by positivity⟩
  exact cluster_bound A B (C * N) hb hm
end OMA.R_lennard_jones_plane_ground_state_triangular_R1
