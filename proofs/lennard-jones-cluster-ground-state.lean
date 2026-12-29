import OMAStatements.S_lennard_jones_cluster_ground_state

-- Problem: Global minimum of the 13-atom Lennard–Jones cluster
-- Credit: @HenryHe520
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/394458

/-!
# The global minimum and all equality cases for the free LJ13 cluster

We use the coordinates, potential and units of the imported statement.
The exact minimum is -287282/6481. The twelve outer sites form a regular
icosahedron with the remaining particle at its center. Its circumradius
has sixth power 19443/12128. All minimizing configurations differ by a
permutation and a single affine isometry of the ambient Euclidean space.

The proof strengthens the attainment argument of #394458. The smaller
certificate has three radial rows and seven domains. The helper results
below use namespace LJ13Plus, with geometric rigidity in LJ13Unique.

1. ico_spectrum and ico_completed give the exact trial energy.
   Projection compression and a collision bound give attain_free.
   A virtual displacement and a positive kernel at a shortest bond
   give lj_separated_strong. At a minimum each distance d has d^6 > 41/50.

2. For a site with twelve neighbors in a suitable annulus, split at
   an integer angular count and apply weighted Legendre inequalities.
   lj_annular_stability retains a radial penalty of at least
   10 * ((r_i-r_j)^2 / (2*r_i*r_j))^2 per unordered outer pair.
   Equality forces a common radius.

3. A smoothed geometric median gives a weighted direction balance.
   In the complementary cases lj_median_exclusion gives a strict
   margin of 78/10000000 in total. The exceptional radius intervals
   are [0,4/25] and [4/25,11/25] in units of the optimal radius.
   LJCert.verifiedBoxes and LJCert.boxesSuffice prove all supports.
   Their subdivision, coefficient packing and affine bounds are
   proved here with exact arithmetic. All numerical data are included.

4. min_central and min_shell now apply to every minimizer. ground_lower
   covers every injective competitor, with equality at ico_ground.
   Center stationarity and a Hermite minorant give lj_shell_equal.
   The three possible outer distances determine the model by rigid_ico.
   distances_align extends the matching to one ambient isometry.

5. equality_iff classifies attainment of the exact energy and
   unique_ground_state characterizes global minimizers. Specialize the
   latter to the reference configuration to obtain the requested result.
-/

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state

/- The radius and energy below are given in the upstream statement notes
   (Adm Bin Harbi) and in H. C. Jung, DOI 10.5281/zenodo.25621080.
   We derive them from the coordinates, including the multiplicities. -/

set_option maxHeartbeats 3000000 in
/-- The four squared distances, counted over unordered pairs. The integer
    pair (a,b) represents a + b φ before the common rescaling. -/
lemma ico_spectrum (r : ℝ) (hr : 0 < r) :
    Function.Injective (icoCluster r) ∧
    ∀ F : ℝ → ℝ,
      (∑ i : Fin 13, ∑ j : Fin 13, if i < j then
          F (dist (icoCluster r i) (icoCluster r j) ^ 2) else 0) =
        12 * F (r ^ 2) + 30 * F (2 * (5 - Real.sqrt 5) / 5 * r ^ 2) +
        30 * F (2 * (5 + Real.sqrt 5) / 5 * r ^ 2) + 6 * F (4 * r ^ 2) := by
  let a : Fin 13 → Fin 3 → ℤ :=
    ![ ![0, 0, 0], ![0, 1, 0], ![0, 1, 0], ![0, -1, 0],
       ![0, -1, 0], ![1, 0, 0], ![1, 0, 0], ![-1, 0, 0],
       ![-1, 0, 0], ![0, 0, 1], ![0, 0, -1], ![0, 0, 1],
       ![0, 0, -1] ]
  let b : Fin 13 → Fin 3 → ℤ :=
    ![ ![0, 0, 0], ![0, 0, 1], ![0, 0, -1], ![0, 0, 1],
       ![0, 0, -1], ![0, 1, 0], ![0, -1, 0], ![0, 1, 0],
       ![0, -1, 0], ![1, 0, 0], ![1, 0, 0], ![-1, 0, 0],
       ![-1, 0, 0] ]
  let p (i j : Fin 13) (k : Fin 3) : ℤ × ℤ :=
    let x := a i k - a j k
    let y := b i k - b j k
    (x * x + y * y, (x + x + y) * y)
  let D (i j : Fin 13) := p i j 0 + p i j 1 + p i j 2
  let σ (f : Fin 13 → ℕ) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 +
    f 7 + f 8 + f 9 + f 10 + f 11 + f 12
  let count (c : ℤ × ℤ) := σ fun i => σ fun j => if i < j ∧ D i j = c then 1 else 0
  have hd : ∀ i j : Fin 13, i < j →
      D i j = (2, 1) ∨ D i j = (4, 0) ∨ D i j = (4, 4) ∨ D i j = (8, 4) := by
    decide +kernel
  have hc : count (2, 1) = 12 ∧ count (4, 0) = 30 ∧
      count (4, 4) = 30 ∧ count (8, 4) = 6 := by
    decide +kernel
  have fold13 (f : Fin 13 → ℕ) : σ f = ∑ i, f i := by
    simp only [σ, Fin.sum_univ_castSucc, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    rfl
  have dsum (i j : Fin 13) : D i j =
      (∑ k, ((a i k - a j k) ^ 2 + (b i k - b j k) ^ 2),
        ∑ k, (2 * (a i k - a j k) * (b i k - b j k) + (b i k - b j k) ^ 2)) := by
    apply Prod.ext <;>
      simp only [D, p, Fin.sum_univ_three, Prod.fst_add, Prod.snd_add] <;> ring
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 < phi := by unfold phi; positivity
  have hp2 : phi ^ 2 = phi + 1 := by
    unfold phi
    linear_combination (1 / 4) * hs
  have hden : 1 + phi ^ 2 = 2 + phi := by rw [hp2]; ring
  let q (c : ℤ × ℤ) : ℝ := r ^ 2 / (2 + phi) * (c.1 + c.2 * phi)
  have hcoord : ∀ (i : Fin 13) (k : Fin 3),
      icoCluster r i k =
        (r / Real.sqrt (1 + phi ^ 2)) * (a i k + b i k * phi) := by
    intro i k
    induction i using Fin.cases with
    | zero => fin_cases k <;> norm_num [icoCluster, a, b]
    | succ i =>
      rw [icoCluster, Fin.cons_succ, PiLp.smul_apply, smul_eq_mul]
      congr 1
      simp only [a, b, Matrix.cons_val_succ]
      fin_cases i <;> fin_cases k <;> norm_num [icoVertex, PiLp.toLp_apply]
  have hdist (i j : Fin 13) : dist (icoCluster r i) (icoCluster r j) ^ 2 = q (D i j) := by
    rw [EuclideanSpace.dist_sq_eq, dsum]
    simp only [Real.dist_eq, sq_abs, hcoord, q, Int.cast_sum, Int.cast_add, Int.cast_pow,
      Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub, mul_pow, div_pow, Real.sq_sqrt (by positivity), hden]
    congr 1
    linear_combination ((b i k : ℝ) - b j k) ^ 2 * hp2
  constructor
  · have hne (i j : Fin 13) (h : i < j) : icoCluster r i ≠ icoCluster r j := by
      have hpos : 0 < dist (icoCluster r i) (icoCluster r j) ^ 2 := by
        rw [hdist]
        rcases hd i j h with e | e | e | e <;> rw [e] <;> norm_num [q] <;> positivity
      intro e
      simp [e] at hpos
    intro i j h
    exact le_antisymm (le_of_not_gt fun e => hne j i e h.symm)
      (le_of_not_gt fun e => hne i j e h)
  intro F
  have weight (c : ℤ × ℤ) : (count c : ℝ) * F (q c) =
      ∑ i : Fin 13, ∑ j : Fin 13, if i < j ∧ D i j = c then F (q c) else 0 := by
    simp only [count, fold13, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split <;> simp
  have q₁ : q (2, 1) = r ^ 2 := by
    norm_num [q]
    field_simp
  have q₂ : q (4, 0) = 2 * (5 - Real.sqrt 5) / 5 * r ^ 2 := by
    norm_num [q]
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    unfold phi
    linear_combination (r ^ 2 / 5) * hs
  have q₃ : q (4, 4) = 2 * (5 + Real.sqrt 5) / 5 * r ^ 2 := by
    norm_num [q]
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    unfold phi
    linear_combination -(r ^ 2 / 5) * hs
  have q₄ : q (8, 4) = 4 * r ^ 2 := by
    norm_num [q]
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  calc
    _ = (count (2, 1) : ℝ) * F (q (2, 1)) + (count (4, 0) : ℝ) * F (q (4, 0)) +
        (count (4, 4) : ℝ) * F (q (4, 4)) + (count (8, 4) : ℝ) * F (q (8, 4)) := by
      simp only [weight, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i < j
      · rw [if_pos h, hdist]
        rcases hd i j h with e | e | e | e <;> norm_num [h, e]
      · simp [h]
    _ = _ := by
      rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, q₁, q₂, q₃, q₄]
      norm_num

lemma ico_injective (r : ℝ) (hr : 0 < r) : Function.Injective (icoCluster r) :=
  (ico_spectrum r hr).1

lemma ico_exact (r : ℝ) (hr : 0 < r) :
    energy (icoCluster r) = 4 * ((58329 / 2048 : ℝ) * r ^ (-12 : ℤ) -
      (1137 / 32 : ℝ) * r ^ (-6 : ℤ)) := by
  let F (s : ℝ) := 4 * ((s⁻¹) ^ 6 - (s⁻¹) ^ 3)
  have eval (d : ℝ) : 4 * (d ^ (-12 : ℤ) - d ^ (-6 : ℤ)) = F (d ^ 2) := by
    simp only [F, zpow_neg, zpow_ofNat, inv_pow, ← pow_mul]
  let u := (5 + Real.sqrt 5) / 8
  let v := (5 - Real.sqrt 5) / 8
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hu : (2 * (5 - Real.sqrt 5) / 5)⁻¹ = u := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [u]
    linear_combination -(1 / 20) * hs
  have hv : (2 * (5 + Real.sqrt 5) / 5)⁻¹ = v := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [v]
    linear_combination -(1 / 20) * hs
  have hsum : u + v = 5 / 4 := by dsimp [u, v]; ring
  have hprod : u * v = 5 / 16 := by dsimp [u, v]; linear_combination -(1 / 64) * hs
  have h3 : u ^ 3 + v ^ 3 = 25 / 32 := by
    calc
      _ = (u + v) ^ 3 - 3 * (u * v) * (u + v) := by ring
      _ = _ := by rw [hsum, hprod]; norm_num
  have h6 : u ^ 6 + v ^ 6 = 1125 / 2048 := by
    calc
      _ = (u ^ 3 + v ^ 3) ^ 2 - 2 * (u * v) ^ 3 := by ring
      _ = _ := by rw [h3, hprod]; norm_num
  unfold energy
  simp only [eval]
  rw [(ico_spectrum r hr).2 F]
  simp only [F, mul_inv, hu, hv, zpow_neg, zpow_ofNat]
  linear_combination 120 * (r ^ 12)⁻¹ * h6 - 120 * (r ^ 6)⁻¹ * h3

lemma ico_completed (r : ℝ) (hr : 0 < r) :
    energy (icoCluster r) = -(287282 / 6481 : ℝ) +
      (58329 / 512 : ℝ) * ((r ^ 6)⁻¹ - 12128 / 19443) ^ 2 := by
  rw [ico_exact r hr]
  simp only [zpow_neg, zpow_ofNat]
  rw [show r ^ 12 = (r ^ 6) ^ 2 by ring, ← inv_pow]
  ring

lemma ico_lower (r : ℝ) (hr : 0 < r) :
    -(287282 / 6481 : ℝ) ≤ energy (icoCluster r) := by
  rw [ico_completed r hr]
  exact le_add_of_nonneg_right (by positivity)

lemma ico_opt : ∃ r : ℝ, 0 < r ∧ energy (icoCluster r) = -(287282 / 6481 : ℝ) := by
  let r := (19443 / 12128 : ℝ) ^ ((6 : ℝ)⁻¹)
  have hr : 0 < r := by unfold r; positivity
  have hr6 : r ^ 6 = 19443 / 12128 := by
    simpa [r] using Real.rpow_inv_natCast_pow (x := (19443 / 12128 : ℝ))
      (n := 6) (by norm_num) (by decide)
  refine ⟨r, hr, ?_⟩
  rw [ico_completed r hr, hr6]
  norm_num

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state

/- A finite one-dimensional gap compression. At each point take the minimum
of the rank bound at an earlier point plus the remaining displacement.
The two inequalities do not need a sorted enumeration or distinct projections. -/
lemma lj_clip_line (f : Fin 13 → ℝ) :
    ∃ g : Fin 13 → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 27 / 2) ∧
      ∀ i j, dist (g i) (g j) ≤ dist (f i) (f j) ∧
        (dist (g i) (g j) = dist (f i) (f j) ∨ 9 / 8 ≤ dist (g i) (g j)) := by
  let p (i : Fin 13) := Finset.univ.filter (fun k => f k < f i)
  let w (i : Fin 13) : ℝ := 9 / 8 * (p i).card
  have hw (i : Fin 13) : 0 ≤ w i ∧ w i ≤ 27 / 2 := by
    have hs : p i ⊂ Finset.univ :=
      ⟨Finset.subset_univ _, fun h =>
        lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ i))).2⟩
    have hc : (p i).card < 13 := by simpa using Finset.card_lt_card hs
    have hc' : ((p i).card : ℝ) ≤ 12 := by exact_mod_cast (show (p i).card ≤ 12 by omega)
    change 0 ≤ 9 / 8 * ((p i).card : ℝ) ∧ 9 / 8 * ((p i).card : ℝ) ≤ 27 / 2
    exact ⟨by positivity, by linarith⟩
  have hstep (i j : Fin 13) (hij : f i < f j) : w i + 9 / 8 ≤ w j := by
    have hs : p i ⊂ p j := by
      constructor
      · intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans hij⟩
      · intro h
        exact lt_irrefl _ (Finset.mem_filter.mp
          (h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩))).2
    have hc : ((p i).card : ℝ) + 1 ≤ (p j).card := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.card_lt_card hs)
    dsimp only [w]
    linarith
  have hm (i : Fin 13) : ∃ j, f j ≤ f i ∧
      ∀ k, f k ≤ f i → f i - f j + w j ≤ f i - f k + w k := by
    let s := Finset.univ.filter (fun k => f k ≤ f i)
    have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    obtain ⟨j, hj, hmin⟩ := s.exists_min_image (fun k => f i - f k + w k) ⟨i, hi⟩
    exact ⟨j, (Finset.mem_filter.mp hj).2, fun k hk =>
      hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)⟩
  choose u hu ht using hm
  let g := fun i => f i - f (u i) + w (u i)
  have hbound (i : Fin 13) : 0 ≤ g i ∧ g i ≤ w i := by
    refine ⟨add_nonneg (sub_nonneg.mpr (hu i)) (hw (u i)).1, ?_⟩
    simpa only [sub_self, zero_add] using ht i i le_rfl
  have hs (i j : Fin 13) (hij : f i ≤ f j) :
      dist (g i) (g j) ≤ dist (f i) (f j) ∧
        (dist (g i) (g j) = dist (f i) (f j) ∨ 9 / 8 ≤ dist (g i) (g j)) := by
    have hle : g j - g i ≤ f j - f i := by
      dsimp only [g]
      linarith only [ht j (u i) ((hu i).trans hij)]
    have hcase : g j - g i = f j - f i ∨ 9 / 8 ≤ g j - g i := by
      rcases le_or_gt (f (u j)) (f i) with h | h
      · left
        dsimp only [g] at hle ⊢
        linarith only [hle, ht i (u j) h]
      · right
        have hs' : w (u j) ≤ g j := le_add_of_nonneg_left (sub_nonneg.mpr (hu j))
        linarith only [hs', (hbound i).2, hstep i (u j) h]
    have hge : g i ≤ g j := by rcases hcase with h | h <;> linarith
    rw [dist_comm (g i), dist_comm (f i), Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg (sub_nonneg.mpr hij)]
    exact ⟨hle, hcase⟩
  refine ⟨g, fun i => ⟨(hbound i).1, (hbound i).2.trans (hw i).2⟩, ?_⟩
  intro i j
  rcases le_total (f i) (f j) with h | h
  · exact hs i j h
  · rw [dist_comm (g i), dist_comm (f i)]
    exact hs j i h

lemma lj_clip_space (x : Fin 13 → E3) :
    ∃ y : Fin 13 → E3, (∀ i k, 0 ≤ y i k ∧ y i k ≤ 27 / 2) ∧
      ∀ i j, dist (y i) (y j) = dist (x i) (x j) ∨
        9 / 8 ≤ dist (y i) (y j) ∧ dist (y i) (y j) < dist (x i) (x j) := by
  choose g hb hd using fun k : Fin 3 => lj_clip_line (fun i => x i k)
  let y : Fin 13 → E3 := fun i => WithLp.toLp 2 (fun k => g k i)
  refine ⟨y, fun i k => hb k i, ?_⟩
  intro i j
  have hle : dist (y i) (y j) ≤ dist (x i) (x j) := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ =>
      pow_le_pow_left₀ dist_nonneg (hd k i j).1 _)
  rcases hle.eq_or_lt with h | h
  · exact Or.inl h
  refine Or.inr ⟨?_, h⟩
  by_contra! hlt
  have heq (k : Fin 3) : dist (y i k) (y j k) = dist (x i k) (x j k) := by
    refine (hd k i j).2.resolve_right ?_
    exact not_le.mpr ((PiLp.dist_apply_le (y i) (y j) k).trans_lt hlt)
  apply h.ne
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  simp only [heq]

lemma lj_pair_square (r : ℝ) :
    4 * (r ^ (-12 : ℤ) - r ^ (-6 : ℤ)) = (2 * (r ^ 6)⁻¹ - 1)^2 - 1 := by
  have h : r ^ (-12 : ℤ) = ((r ^ 6)⁻¹)^2 := by
    rw [zpow_neg, zpow_ofNat, inv_pow, ← pow_mul]
  rw [h, zpow_neg, zpow_ofNat]
  ring

lemma lj_pair_inc {a b : ℝ} (ha : 9 / 8 ≤ a) (hab : a < b) :
    4 * (a ^ (-12 : ℤ) - a ^ (-6 : ℤ)) < 4 * (b ^ (-12 : ℤ) - b ^ (-6 : ℤ)) := by
  have hpos : 0 < a := by linarith
  have hlt : (b ^ 6)⁻¹ < (a ^ 6)⁻¹ :=
    (inv_lt_inv₀ (pow_pos (hpos.trans hab) _) (pow_pos hpos _)).2
      (pow_lt_pow_left₀ hab hpos.le (by decide))
  have hhalf : (a ^ 6)⁻¹ ≤ 1 / 2 := by
    refine (inv_anti₀ (pow_pos (by norm_num : (0 : ℝ) < 9 / 8) 6)
      (pow_le_pow_left₀ (by norm_num) ha _)).trans ?_
    norm_num
  rw [lj_pair_square, lj_pair_square]
  nlinarith only [mul_pos (sub_pos.mpr hlt) (show 0 < 1 - (a ^ 6)⁻¹ - (b ^ 6)⁻¹ by linarith)]

lemma lj_pair_budget (x : Fin 13 → E3) (i j : Fin 13) (hij : i ≠ j) :
    (2 * (dist (x i) (x j) ^ 6)⁻¹ - 1)^2 ≤ energy x + 78 := by
  let g := fun a b : Fin 13 =>
    if a < b then (2 * (dist (x a) (x b) ^ 6)⁻¹ - 1)^2 else 0
  have h78 : (∑ a : Fin 13, ∑ b : Fin 13, if a < b then (1 : ℝ) else 0) = 78 := by
    have h : (∑ a : Fin 13, ∑ b : Fin 13, if a < b then (1 : ℕ) else 0) = 78 := by decide
    exact_mod_cast h
  have ht : (∑ a, ∑ b, g a b) = energy x + 78 := by
    rw [← h78, energy, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hab : a < b
    · simp only [g, if_pos hab, lj_pair_square, sub_add_cancel]
    · simp only [g, if_neg hab, zero_add]
  have hp (a b : Fin 13) : 0 ≤ g a b := by
    dsimp only [g]
    split_ifs <;> positivity
  have hs (a b : Fin 13) (hab : a < b) :
      (2 * (dist (x a) (x b) ^ 6)⁻¹ - 1)^2 ≤ energy x + 78 := by
    rw [← ht]
    have hl : g a b ≤ ∑ k, g a k :=
      Finset.single_le_sum (fun k _ => hp a k) (Finset.mem_univ b)
    have hr : (∑ k, g a k) ≤ ∑ k, ∑ l, g k l :=
      Finset.single_le_sum (f := fun k => ∑ l, g k l)
        (fun k _ => Finset.sum_nonneg fun l _ => hp k l) (Finset.mem_univ a)
    simpa only [g, if_pos hab] using hl.trans hr
  rcases hij.lt_or_gt with h | h
  · exact hs i j h
  · rw [dist_comm]
    exact hs j i h

lemma lj_separated (x : Fin 13 → E3) (hx : Function.Injective x) (he : energy x ≤ 0)
    (i j : Fin 13) (hij : i ≠ j) : 3 / 4 ≤ dist (x i) (x j) := by
  by_contra! h
  have hp := dist_pos.mpr (hx.ne hij)
  have hbig : 5 ≤ (dist (x i) (x j) ^ 6)⁻¹ := by
    refine le_trans ?_ (inv_anti₀ (pow_pos hp 6) (pow_le_pow_left₀ hp.le h.le 6))
    norm_num
  have hs : (9 : ℝ)^2 ≤ (2 * (dist (x i) (x j) ^ 6)⁻¹ - 1)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  linarith only [hs, lj_pair_budget x i j hij, he]

lemma lj_box_norm (x : Fin 13 → E3) (h : ∀ i k, 0 ≤ x i k ∧ x i k ≤ 27 / 2) :
    x ∈ Metric.closedBall (0 : Fin 13 → E3) 24 := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  apply le_of_sq_le_sq _ (by norm_num : (0 : ℝ) ≤ 24)
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _k : Fin 3, (27 / 2 : ℝ)^2 :=
      Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (h i k).1 (h i k).2 2
    _ ≤ _ := by norm_num

lemma lj_trial : ∃ w ∈ Metric.closedBall (0 : Fin 13 → E3) 24,
    (∀ i j, i < j → 3 / 4 ≤ dist (w i) (w j)) ∧ energy w ≤ 0 := by
  let w : Fin 13 → E3 := fun i => WithLp.toLp 2 (fun _ => (i.val : ℝ))
  have hw (i j : Fin 13) (hij : i < j) : 1 ≤ dist (w i) (w j) := by
    refine le_trans ?_ (PiLp.dist_apply_le (w i) (w j) 0)
    change 1 ≤ dist (i.val : ℝ) (j.val : ℝ)
    rw [Real.dist_eq]
    have h : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    exact le_trans (by linarith : 1 ≤ -((i.val : ℝ) - j.val)) (neg_le_abs _)
  refine ⟨w, lj_box_norm w ?_, fun i j hij => le_trans (by norm_num) (hw i j hij), ?_⟩
  · intro i k
    change 0 ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ 27 / 2
    have h : (i.val : ℝ) < 13 := by exact_mod_cast i.isLt
    exact ⟨by positivity, by linarith⟩
  · unfold energy
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
    split_ifs with hij
    · rw [lj_pair_square]
      have hp : 0 ≤ (dist (w i) (w j) ^ 6)⁻¹ := by positivity
      have hu : (dist (w i) (w j) ^ 6)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (hw i j hij))
      nlinarith only [mul_nonneg hp (sub_nonneg.mpr hu)]
    · exact le_rfl

lemma lj_energy_clip (x y : Fin 13 → E3)
    (hd : ∀ i j, dist (y i) (y j) = dist (x i) (x j) ∨
        9 / 8 ≤ dist (y i) (y j) ∧ dist (y i) (y j) < dist (x i) (x j)) :
    energy y ≤ energy x := by
  unfold energy
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · rcases hd i j with h | ⟨ha, hb⟩
    · rw [h]
    · exact (lj_pair_inc ha hb).le
  · exact le_rfl

/- Direct attainment for a free, unconfined cluster. The coordinate compression
controls escape to infinity, and the separate pair budget controls collisions. -/
lemma attain_free : ∃ x : Fin 13 → E3, Function.Injective x ∧
    ∀ y : Fin 13 → E3, Function.Injective y → energy x ≤ energy y := by
  let s := Metric.closedBall (0 : Fin 13 → E3) 24 ∩
    {x : Fin 13 → E3 | ∀ i j, i < j → 3 / 4 ≤ dist (x i) (x j)}
  have hc : IsCompact s := by
    refine (isCompact_closedBall _ _).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))
  have he : ContinuousOn energy s := by
    unfold energy
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    by_cases hij : i < j
    · simp only [if_pos hij]
      have hd : ContinuousOn (fun x : Fin 13 → E3 => dist (x i) (x j)) s :=
        ((continuous_apply i).dist (continuous_apply j)).continuousOn
      have hne (x : Fin 13 → E3) (hx : x ∈ s) : dist (x i) (x j) ≠ 0 :=
        ne_of_gt ((by norm_num : (0 : ℝ) < 3 / 4).trans_le (hx.2 i j hij))
      exact continuousOn_const.mul
        ((hd.zpow₀ (-12) (fun x hx => Or.inl (hne x hx))).sub
          (hd.zpow₀ (-6) (fun x hx => Or.inl (hne x hx))))
    · simp only [if_neg hij]
      exact continuousOn_const
  obtain ⟨w, hw, hwd, hwe⟩ := lj_trial
  have hw' : w ∈ s := ⟨hw, hwd⟩
  obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn ⟨w, hw'⟩ he
  refine ⟨x, ?_, ?_⟩
  · intro i j h
    by_contra hij
    rcases (show i ≠ j from hij).lt_or_gt with hlt | hlt
    · have hl := hx.2 i j hlt
      rw [h, dist_self] at hl
      norm_num at hl
    · have hl := hx.2 j i hlt
      rw [h, dist_self] at hl
      norm_num at hl
  · intro y hy
    rcases le_total 0 (energy y) with h | h
    · exact (isMinOn_iff.mp hmin w hw').trans (hwe.trans h)
    obtain ⟨z, hz, hd⟩ := lj_clip_space y
    have hz' : z ∈ s := by
      refine ⟨lj_box_norm z hz, ?_⟩
      intro i j hij
      rcases hd i j with h' | h'
      · rw [h']
        exact lj_separated y hy h i j hij.ne
      · exact le_trans (by norm_num) h'.1
    exact (isMinOn_iff.mp hmin z hz').trans (lj_energy_clip y z hd)

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state

lemma lj_clip_isometry (x y : Fin 13 → E3) (hx : Function.Injective x)
    (hmin : ∀ z : Fin 13 → E3, Function.Injective z → energy x ≤ energy z)
    (hd : ∀ i j, dist (y i) (y j) = dist (x i) (x j) ∨
        9 / 8 ≤ dist (y i) (y j) ∧ dist (y i) (y j) < dist (x i) (x j)) :
    ∀ i j, dist (y i) (y j) = dist (x i) (x j) := by
  have hy : Function.Injective y := by
    intro i j h
    rcases hd i j with e | ⟨hl, _⟩
    · rw [h, dist_self] at e
      exact hx (dist_eq_zero.mp e.symm)
    · rw [h, dist_self] at hl
      norm_num at hl
  let c (z : Fin 13 → E3) (a b : Fin 13) :=
    if a < b then 4 * (dist (z a) (z b) ^ (-12 : ℤ) - dist (z a) (z b) ^ (-6 : ℤ)) else 0
  have hp (a b) : c y a b ≤ c x a b := by
    dsimp only [c]
    split_ifs
    · rcases hd a b with e | ⟨hl, hh⟩
      · rw [e]
      · exact (lj_pair_inc hl hh).le
    · exact le_rfl
  have hr (a) : (∑ b, c y a b) ≤ ∑ b, c x a b :=
    Finset.sum_le_sum (fun b _ => hp a b)
  have he : (∑ a, ∑ b, c y a b) = ∑ a, ∑ b, c x a b :=
    (lj_energy_clip x y hd).antisymm (hmin y hy)
  have hs (i j : Fin 13) (hij : i < j) : dist (y i) (y j) = dist (x i) (x j) := by
    rcases hd i j with h | ⟨hl, hh⟩
    · exact h
    have hei : (∑ b, c y i b) = ∑ b, c x i b :=
      (Finset.sum_eq_sum_iff_of_le (fun a _ => hr a)).mp he i (Finset.mem_univ _)
    have heij : c y i j = c x i j :=
      (Finset.sum_eq_sum_iff_of_le (fun b _ => hp i b)).mp hei j (Finset.mem_univ _)
    simp only [c, if_pos hij] at heij
    exact ((lj_pair_inc hl hh).ne heij).elim
  intro i j
  rcases lt_trichotomy i j with h | h | h
  · exact hs i j h
  · simp [h]
  · rw [dist_comm (y i), dist_comm (x i)]
    exact hs j i h

lemma lj_project_sq (u x y : E3) (hu : ‖u‖ = 1) (a b : ℝ) :
    dist (x + (a - inner ℝ u x) • u) (y + (b - inner ℝ u y) • u) ^ 2 =
    dist x y ^ 2 - dist (inner ℝ u x) (inner ℝ u y) ^ 2 + dist a b ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm x y, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    add_sub_add_comm, ← sub_smul, norm_add_sq_real, real_inner_smul_right, norm_smul,
    hu, mul_one, Real.norm_eq_abs, sq_abs, real_inner_comm u (x - y), inner_sub_right]
  ring

lemma lj_project_bound (x : Fin 13 → E3) (hx : Function.Injective x)
    (hmin : ∀ z : Fin 13 → E3, Function.Injective z → energy x ≤ energy z)
    (u : E3) (hu : ‖u‖ = 1) (i j : Fin 13) :
    dist (inner ℝ u (x i)) (inner ℝ u (x j)) ≤ 27 / 2 := by
  let f := fun k => inner ℝ u (x k)
  obtain ⟨g, hb, hd⟩ := lj_clip_line f
  let y := fun k => x k + (g k - f k) • u
  have hs (a b : Fin 13) :
      dist (y a) (y b)^2 = dist (x a) (x b)^2 - dist (f a) (f b)^2 + dist (g a) (g b)^2 :=
    lj_project_sq u (x a) (x b) hu (g a) (g b)
  have hdist (a b : Fin 13) : dist (y a) (y b) = dist (x a) (x b) ∨
        9 / 8 ≤ dist (y a) (y b) ∧ dist (y a) (y b) < dist (x a) (x b) := by
    have h₁ : dist (f a) (f b) ≤ dist (x a) (x b) := by
      dsimp only [f]
      rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm]
      simpa only [hu, one_mul] using abs_real_inner_le_norm u (x a - x b)
    have h₂ := pow_le_pow_left₀ dist_nonneg h₁ 2
    have h₃ := pow_le_pow_left₀ dist_nonneg (hd a b).1 2
    have h₄ : dist (y a) (y b) ≤ dist (x a) (x b) :=
      le_of_sq_le_sq (by linarith only [hs a b, h₃]) dist_nonneg
    rcases h₄.eq_or_lt with e | h
    · exact Or.inl e
    rcases (hd a b).2 with e | e
    · have ht : dist (x a) (x b) ≤ dist (y a) (y b) := by
        apply le_of_sq_le_sq _ dist_nonneg
        rw [hs, e]
        exact le_of_eq (by ring)
      exact (h.not_ge ht).elim
    · refine Or.inr ⟨e.trans ?_, h⟩
      exact le_of_sq_le_sq (by linarith only [hs a b, h₂]) dist_nonneg
  have he := lj_clip_isometry x y hx hmin hdist i j
  have hsq := hs i j
  rw [he] at hsq
  have hfg : dist (f i) (f j) ≤ dist (g i) (g j) :=
    le_of_sq_le_sq (by linarith only [hsq]) dist_nonneg
  refine hfg.trans ?_
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith only [(hb i).1, (hb j).1, (hb i).2, (hb j).2]

lemma lj_diameter (x : Fin 13 → E3) (hx : Function.Injective x)
    (hmin : ∀ z : Fin 13 → E3, Function.Injective z → energy x ≤ energy z)
    (i j : Fin 13) : dist (x i) (x j) ≤ 27 / 2 := by
  by_cases h : i = j
  · rw [h, dist_self]
    norm_num
  have hp := dist_pos.mpr (hx.ne h)
  let u := (dist (x i) (x j))⁻¹ • (x i - x j)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      ← dist_eq_norm, inv_mul_cancel₀ hp.ne']
  have hproj := lj_project_bound x hx hmin u hu i j
  dsimp only [u] at hproj
  rw [Real.dist_eq, ← inner_sub_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq, ← dist_eq_norm, pow_two, ← mul_assoc, inv_mul_cancel₀ hp.ne',
    one_mul, abs_of_pos hp] at hproj
  exact hproj

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open scoped RealInnerProductSpace

lemma lj_energy_edges (x : Fin 13 → E3) : energy x =
    ∑ i, ∑ j ∈ Finset.Ioi i,
      4 * (dist (x i) (x j) ^ (-12 : ℤ) - dist (x i) (x j) ^ (-6 : ℤ)) := by
  have hi (i : Fin 13) : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
    ext j
    simp
  simp only [energy, hi, Finset.sum_filter]

section
open Filter Topology

/- If the derivative decreases strictly to the right of zero then the
mean-value theorem supplies a point of smaller energy. -/
lemma lj_minimum_test (f g : ℝ → ℝ) (h : ℝ)
    (hf : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt f (g t) t ∧ f 0 ≤ f t)
    (hg : HasDerivAt g h 0) : g 0 = 0 ∧ 0 ≤ h := by
  have hm : IsLocalMin f 0 := hf.mono fun _ h' => h'.2
  have hz := hm.hasDerivAt_eq_zero hf.self_of_nhds.1
  refine ⟨hz, ?_⟩
  by_contra! hn
  have hs := hg.tendsto_slope_zero_right.eventually (gt_mem_nhds hn)
  obtain ⟨δ, hp, hd⟩ := Metric.eventually_nhds_iff.mp
    (hf.and (eventually_nhdsWithin_iff.mp hs))
  have hb : 0 < δ / 2 := by positivity
  have ht (t : ℝ) (h : t ∈ Set.Icc (0 : ℝ) (δ / 2)) : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h.1]
    exact h.2.trans_lt (half_lt_self hp)
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g hb
    (fun t h => (hd (ht t h)).1.1.continuousAt.continuousWithinAt)
    (fun t h => (hd (ht t (Set.Ioo_subset_Icc_self h))).1.1)
  have hl := (hd (ht c (Set.Ioo_subset_Icc_self hc))).2 hc.1
  have hr := (hd (ht _ ⟨hb.le, le_rfl⟩)).1.2
  simp only [smul_eq_mul, zero_add, hz, sub_zero, he] at hl
  exact hl.not_ge (mul_nonneg (inv_nonneg.mpr hc.1.le)
    (div_nonneg (sub_nonneg.mpr hr) hb.le))

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L112-L128 (via LTS Wiki)
lemma lj_preserve_injection (x u : Fin 13 → E3) (hx : Function.Injective x) :
    ∀ᶠ t : ℝ in 𝓝 0, Function.Injective (fun i => x i + t • u i) := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, i ≠ j → x i + t • u i ≠ x j + t • u j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hc : ContinuousAt (fun t : ℝ => (x i + t • u i) - (x j + t • u j)) 0 := by
      fun_prop
    have h0 : (x i + (0 : ℝ) • u i) - (x j + (0 : ℝ) • u j) ≠ 0 := by
      simpa [sub_ne_zero] using hx.ne hij
    filter_upwards [hc.eventually_ne h0] with t ht _
    exact sub_ne_zero.mp ht
  filter_upwards [he] with t ht
  intro i j h
  exact Classical.byContradiction fun hne => ht i j hne h

/- Differentiate the squared distance first. Both pair formulas retain the
factor four in the statement, so the common factor is twenty-four. -/
-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L81-L106 (via LTS Wiki)
lemma lj_first_pair (a u : E3) (t : ℝ) (ha : a + t • u ≠ 0) :
    HasDerivAt (fun r : ℝ => 4 * (‖a + r • u‖ ^ (-12 : ℤ) - ‖a + r • u‖ ^ (-6 : ℤ)))
      (24 * ((‖a + t • u‖ ^ 6 - 2) * ⟪a + t • u, u⟫ / ‖a + t • u‖ ^ 14)) t := by
  have hp := norm_pos_iff.mpr ha
  have hd : HasDerivAt (fun r : ℝ => a + r • u) u t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const u).const_add a
  have ds := hd.norm_sq
  have h6 := (ds.fun_pow 6).fun_inv (pow_pos (pow_pos hp _) _).ne'
  have h3 := (ds.fun_pow 3).fun_inv (pow_pos (pow_pos hp _) _).ne'
  convert! (h6.sub h3).const_mul 4 using 1
  · funext r
    simp only [zpow_neg, zpow_ofNat, ← pow_mul]
    rfl
  · norm_num
    field_simp
    ring

-- Credit: @Gallium71
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/lennard-jones-cluster-minimal-pair-distance.R3.H2.R1.lean#L104-L118 (via LTS Wiki)
lemma lj_second_pair (a u : E3) (ha : a ≠ 0) :
    HasDerivAt (fun t : ℝ => 24 * ((‖a + t • u‖ ^ 6 - 2) * ⟪a + t • u, u⟫ / ‖a + t • u‖ ^ 14))
      (24 * ((‖a‖ ^ 6 - 2) * ‖u‖ ^ 2 / ‖a‖ ^ 14 +
        (28 - 8 * ‖a‖ ^ 6) * ⟪a, u⟫ ^ 2 / ‖a‖ ^ 16)) 0 := by
  have hp := norm_pos_iff.mpr ha
  have hd : HasDerivAt (fun r : ℝ => a + r • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add a
  have ds := hd.norm_sq
  have dg : HasDerivAt (fun t : ℝ => ⟪a + t • u, u⟫) (‖u‖ ^ 2) 0 := by
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simpa only [one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (‖u‖ ^ 2)).const_add ⟪a, u⟫
  have hs : (‖a + (0 : ℝ) • u‖ ^ 2) ^ 7 ≠ 0 := by simp [ha]
  convert! ((((ds.fun_pow 3).sub_const 2).mul dg).div (ds.fun_pow 7) hs).const_mul 24 using 1
  · funext r
    simp only [← pow_mul]
    rfl
  · norm_num
    field_simp
    ring

end

section
open Filter Topology

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L131-L145 (via LTS Wiki)
/-- First and second variations along arbitrary affine motions of all thirteen points. -/
lemma lj_variations (x : Fin 13 → E3) (hx : Function.Injective x)
    (hmin : ∀ y : Fin 13 → E3, Function.Injective y → energy x ≤ energy y) (u : Fin 13 → E3) :
    (∑ i, ∑ j ∈ Finset.Ioi i,
      (dist (x i) (x j) ^ 6 - 2) * ⟪x i - x j, u i - u j⟫ / dist (x i) (x j) ^ 14) = 0 ∧
    0 ≤ ∑ i, ∑ j ∈ Finset.Ioi i,
      ((dist (x i) (x j) ^ 6 - 2) * ‖u i - u j‖ ^ 2 / dist (x i) (x j) ^ 14 +
      (28 - 8 * dist (x i) (x j) ^ 6) * ⟪x i - x j, u i - u j⟫ ^ 2 / dist (x i) (x j) ^ 16) := by
  let z := fun (t : ℝ) i => x i + t • u i
  let f := fun t => energy (z t)
  let g := fun t => 24 * ∑ i, ∑ j ∈ Finset.Ioi i,
    (dist (z t i) (z t j) ^ 6 - 2) * ⟪z t i - z t j, u i - u j⟫ / dist (z t i) (z t j) ^ 14
  let h := ∑ i, ∑ j ∈ Finset.Ioi i,
    ((dist (x i) (x j) ^ 6 - 2) * ‖u i - u j‖ ^ 2 / dist (x i) (x j) ^ 14 +
    (28 - 8 * dist (x i) (x j) ^ 6) * ⟪x i - x j, u i - u j⟫ ^ 2 / dist (x i) (x j) ^ 16)
  have hf : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt f (g t) t ∧ f 0 ≤ f t := by
    filter_upwards [lj_preserve_injection x u hx] with t ht
    constructor
    · simp only [f, g, z, lj_energy_edges, dist_eq_norm, add_sub_add_comm, ← smul_sub, Finset.mul_sum]
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j hj => ?_
      apply lj_first_pair
      simpa only [add_sub_add_comm, ← smul_sub] using
        sub_ne_zero.mpr (ht.ne (Finset.mem_Ioi.mp hj).ne)
    · simpa only [f, z, zero_smul, add_zero] using hmin _ ht
  have hg : HasDerivAt g (24 * h) 0 := by
    simp only [g, z, h, dist_eq_norm, add_sub_add_comm, ← smul_sub, Finset.mul_sum]
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j hj => ?_
    exact lj_second_pair _ _ (sub_ne_zero.mpr (hx.ne (Finset.mem_Ioi.mp hj).ne))
  obtain ⟨heq, hnonneg⟩ := lj_minimum_test f g (24 * h) hf hg
  simp only [g, z, zero_smul, add_zero] at heq
  exact ⟨(mul_eq_zero.mp heq).resolve_left (by norm_num),
    nonneg_of_mul_nonneg_right hnonneg (by norm_num)⟩

end

lemma lj_directional (x : Fin 13 → E3) (hx : Function.Injective x)
    (hmin : ∀ y : Fin 13 → E3, Function.Injective y → energy x ≤ energy y) (u : Fin 13 → E3) :
    (∑ i, ∑ j ∈ Finset.Ioi i,
      (dist (x i) (x j) ^ 6 - 2) * ⟪x i - x j, u i - u j⟫ / dist (x i) (x j) ^ 14) = 0 :=
  (lj_variations x hx hmin u).1

lemma lj_hessian (x : Fin 13 → E3) (hx : Function.Injective x)
    (hmin : ∀ y : Fin 13 → E3, Function.Injective y → energy x ≤ energy y) (u : Fin 13 → E3) :
    0 ≤ ∑ i, ∑ j ∈ Finset.Ioi i,
      ((dist (x i) (x j) ^ 6 - 2) * ‖u i - u j‖ ^ 2 / dist (x i) (x j) ^ 14 +
      (28 - 8 * dist (x i) (x j) ^ 6) * ⟪x i - x j, u i - u j⟫ ^ 2 / dist (x i) (x j) ^ 16) :=
  (lj_variations x hx hmin u).2

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L149-L165 (via LTS Wiki)
lemma lj_pair_sum (f : Fin 13 → Fin 13 → ℝ) (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (f i j + f j i)) = ∑ i, ∑ j, f i j := by
  have hi (i : Fin 13) : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
    ext j
    simp
  have hs : (∑ i, ∑ j, if i < j then f j i else 0) =
      ∑ i, ∑ j, if j < i then f i j else 0 := by rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, hi, Finset.sum_filter]
  rw [hs]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst j
    simp [hd]
  · simp [h, h.not_gt]

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L931-L949 (via LTS Wiki)
lemma lj_forces (x : Fin 13 → E3) (hx : Function.Injective x)
    (hmin : ∀ y : Fin 13 → E3, Function.Injective y → energy x ≤ energy y)
    (i : Fin 13) (v : E3) :
    (∑ j ∈ Finset.univ.erase i,
      (dist (x i) (x j) ^ 6 - 2) * ⟪x i - x j, v⟫ / dist (x i) (x j) ^ 14) = 0 := by
  let u := fun a : Fin 13 => if a = i then v else 0
  let f := fun a b => (dist (x a) (x b) ^ 6 - 2) * ⟪x a - x b, u a⟫ / dist (x a) (x b) ^ 14
  have hd (a) : f a a = 0 := by simp [f]
  have hs : (∑ a, ∑ b, f a b) = 0 := by
    rw [← lj_pair_sum f hd, ← lj_directional x hx hmin u]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    dsimp only [f]
    rw [dist_comm (x b) (x a), ← neg_sub (x a) (x b), inner_neg_left, inner_sub_right]
    ring
  have hi : (∑ b, f i b) = 0 := by
    rw [← hs]
    symm
    apply Finset.sum_eq_single i
    · intro a _ ha
      simp [f, u, ha]
    · simp
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  simpa [f, u] using hi

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L207-L216 (via LTS Wiki)
lemma lj_virial (x : Fin 13 → E3) (hx : Function.Injective x)
    (hmin : ∀ y : Fin 13 → E3, Function.Injective y → energy x ≤ energy y) :
    2 * (∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ 12)⁻¹) =
      ∑ i, ∑ j ∈ Finset.Ioi i, (dist (x i) (x j) ^ 6)⁻¹ := by
  refine (sub_eq_zero.mp ?_).symm
  rw [← lj_directional x hx hmin x]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hr : 0 < dist (x i) (x j) := dist_pos.mpr (hx.ne (Finset.mem_Ioi.mp hj).ne)
  rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]
  field_simp

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open scoped RealInnerProductSpace

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8259ec092c35fed91c64e17534becb7416e26e5c/proofs/lennard-jones-cluster-minimal-pair-distance.R1.H1.lean (via LTS Wiki)
-- Credit: @sturdy4days for the idea of a positive kernel in the shortest-bond work estimate.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6ad4bfb381e478effa3966d4ae3b33ef99becd5/proofs/lennard-jones-cluster-minimal-pair-distance.R1.H2.R2.H2.lean
-- Credit: @bigdog69-lab for the related thirteen-site comparison in PR 381504.

/- Separation by an anisotropic rational kernel.

Scale the shortest bond to a unit vector e and write q for the sixth power
of its original length. The two ends have velocities ±10000 e. At every
other point the axial slope is 7460 and the perpendicular slope is 1220.
If q ≤ 41/50, a site contributes at most 602 against both ends together.

For two external sites at squared distance t and axial difference z, the
work plus 480 cos(2.49 z)/(1 + (119 t - 98 z²)/300)³ is at most 195.
The kernel has nonnegative sum. A Bernstein expansion in z² handles the
central interval and the tail reduces to one real variable. Thus in the
ordered sum the 40000 units required by the chosen pair are opposed by
at most 11·(10·195+480+2·602) = 39974. Only stationarity is used. -/

section

open Filter Topology

/- A positive quadratic form remains positive after multiplication by a Gram matrix. -/
lemma lj_gram_mul (s : Finset (Fin 13)) (p : Fin 13 → E3) (K : Fin 13 → Fin 13 → ℝ)
    (hK : ∀ f : Fin 13 → ℝ, 0 ≤ ∑ i ∈ s, ∑ j ∈ s, f i * f j * K i j)
    (f : Fin 13 → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, f i * f j * K i j * ⟪p i, p j⟫ := by
  have h := add_nonneg (add_nonneg (hK fun i => f i * p i 0)
    (hK fun i => f i * p i 1)) (hK fun i => f i * p i 2)
  apply h.trans_eq
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply]
  ring

/- For a finite family p, the reciprocal 1/(1+‖pᵢ-pⱼ‖²) preserves positivity.
Write 1+‖pᵢ-pⱼ‖² = wᵢ wⱼ (1-Aᵢⱼ). The geometric series in A only needs
the Gram matrix estimate above and multiplication by diagonal weights. -/
lemma lj_recip_mul (s : Finset (Fin 13)) (p : Fin 13 → E3) (K : Fin 13 → Fin 13 → ℝ)
    (hK : ∀ f : Fin 13 → ℝ, 0 ≤ ∑ i ∈ s, ∑ j ∈ s, f i * f j * K i j)
    (f : Fin 13 → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, f i * f j * (K i j / (1 + ‖p i - p j‖ ^ 2)) := by
  let w (i : Fin 13) := 1 + ‖p i‖ ^ 2
  let D (i j : Fin 13) := 1 + ‖p i - p j‖ ^ 2
  let A (i j : Fin 13) := (‖p i‖ ^ 2 * ‖p j‖ ^ 2 + 2 * ⟪p i, p j⟫) / (w i * w j)
  have hw (i) : 0 < w i := by unfold w; positivity
  have hd (i j) : 0 < D i j := by unfold D; positivity
  have ha (i j) : ‖A i j‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    have h := abs_le.mp (abs_real_inner_le_norm (p i) (p j))
    have hpos := mul_pos (hw i) (hw j)
    simp only [A, lt_div_iff₀ hpos, div_lt_iff₀ hpos, w]
    constructor <;> nlinarith [sq_nonneg (‖p i‖ - ‖p j‖), sq_nonneg (‖p i‖ * ‖p j‖)]
  have he (i j) : (1 - A i j) / D i j = 1 / (w i * w j) := by
    rw [div_eq_div_iff (hd _ _).ne' (mul_pos (hw i) (hw j)).ne', sub_mul]
    simp only [A, div_mul_cancel₀ _ (mul_pos (hw i) (hw j)).ne', w, D]
    rw [norm_sub_sq_real]
    ring
  let T (n : ℕ) (i j : Fin 13) := K i j * ((1 - A i j ^ n) / D i j)
  have ht (n : ℕ) (g : Fin 13 → ℝ) :
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, g i * g j * T n i j := by
    induction n generalizing g with
    | zero => simp [T]
    | succ n ih =>
      let h (i : Fin 13) := g i / w i
      have hsum := add_nonneg (hK h) (add_nonneg (ih fun i => h i * ‖p i‖ ^ 2)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (lj_gram_mul s p (T n) ih h)))
      apply hsum.trans_eq
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hs : (1 - A i j ^ (n + 1)) / D i j =
          1 / (w i * w j) + A i j * ((1 - A i j ^ n) / D i j) := by
        rw [← he, pow_succ]
        ring
      dsimp only [T, h]
      rw [hs]
      unfold A
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
  have lim : Tendsto (fun n : ℕ => ∑ i ∈ s, ∑ j ∈ s, f i * f j * T n i j)
      atTop (𝓝 (∑ i ∈ s, ∑ j ∈ s, f i * f j * (K i j / (1 + ‖p i - p j‖ ^ 2)))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    have hz := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (ha i j)
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hz).div_const (D i j)).const_mul
      (K i j)
    simpa only [T, D, sub_zero, mul_one_div] using h.const_mul (f i * f j)
  exact ge_of_tendsto lim (Eventually.of_forall fun n => ht n f)

/- The anisotropic kernel uses a single axial frequency with a rational transverse
weight. The exponent three comes from three applications of the same lemma. -/
lemma lj_cos_kernel (s : Finset (Fin 13)) (p : Fin 13 → E3) (z : Fin 13 → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, Real.cos (z i - z j) / (1 + ‖p i - p j‖ ^ 2) ^ 3 := by
  have hk (f : Fin 13 → ℝ) :
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, f i * f j * Real.cos (z i - z j) := by
    apply (add_nonneg (sq_nonneg (∑ i ∈ s, f i * Real.cos (z i)))
      (sq_nonneg (∑ i ∈ s, f i * Real.sin (z i)))).trans_eq
    simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Real.cos_sub]
    ring
  have h := lj_recip_mul s p _ (lj_recip_mul s p _ (lj_recip_mul s p _ hk))
    (fun _ => 1)
  simpa only [one_mul, pow_succ, pow_zero, div_div] using h

end

section

open Filter Topology

/- On the only compact chart requiring a cosine estimate the omitted terms
come in nonpositive pairs, starting after either the twelfth or twentieth power. -/
lemma lj_cos_upper (x : ℝ) (hx : x ^ 2 ≤ 40) (k : ℕ) (hk : 2 ≤ k) :
    Real.cos x ≤ ∑ i ∈ Finset.range (2*k+1),
      (-1 : ℝ) ^ i * x ^ (2*i) / (Nat.factorial (2*i) : ℝ) := by
  let T (i : ℕ) := (-1 : ℝ) ^ i * x ^ (2*i) / (Nat.factorial (2*i) : ℝ)
  have hs (m : ℕ) (hm : 5 ≤ m) (ho : (-1 : ℝ) ^ m = -1) : T m + T (m+1) ≤ 0 := by
    have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
    have hsq : x ^ 2 ≤ (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) := by
      nlinarith [sq_nonneg ((m : ℝ) - 5)]
    have hp : 0 < (Nat.factorial (2*m) : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hz : 0 ≤ x ^ (2*m) := by rw [pow_mul]; positivity
    dsimp only [T]
    rw [show 2*(m+1) = 2*m+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      pow_succ (-1 : ℝ) m, ho, pow_succ x (2*m+1), pow_succ x (2*m)]
    push_cast
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hsq hz]
  have hb (n : ℕ) (hn : k ≤ n) :
      ∑ i ∈ Finset.range (2*n+1), T i ≤ ∑ i ∈ Finset.range (2*k+1), T i := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have h := hs (2*n+1) (by omega) (by rw [pow_succ, pow_mul]; norm_num)
      rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ]
      linarith only [h, ih]
  have ht : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (by intro n; omega) tendsto_id
  exact le_of_tendsto ((Real.hasSum_cos x).tendsto_sum_nat.comp ht)
    ((eventually_ge_atTop k).mono hb)

lemma lj_cos_six (u x : ℝ) (hx : x ^ 2 = u) (hu : u ≤ 6) :
    Real.cos (249/100 * x) ≤
      1 - ((249/100 : ℝ)^2*u) / 2 + ((249/100 : ℝ)^2*u)^2 / 24 -
      ((249/100 : ℝ)^2*u)^3 / 720 + ((249/100 : ℝ)^2*u)^4 / 40320 -
      ((249/100 : ℝ)^2*u)^5 / 3628800 + ((249/100 : ℝ)^2*u)^6 / 479001600 := by
  have h : (249/100 * x) ^ 2 ≤ 40 := by rw [mul_pow, hx]; linarith
  apply (lj_cos_upper _ h 3 (by norm_num)).trans_eq
  subst u
  norm_num [Finset.sum_range_succ, Nat.factorial]
  ring

lemma lj_cos_ten (u x : ℝ) (hx : x ^ 2 = u) (hu : u ≤ 6) :
    Real.cos (249/100 * x) ≤
      1 - ((249/100 : ℝ)^2*u) / 2 + ((249/100 : ℝ)^2*u)^2 / 24 -
      ((249/100 : ℝ)^2*u)^3 / 720 + ((249/100 : ℝ)^2*u)^4 / 40320 -
      ((249/100 : ℝ)^2*u)^5 / 3628800 + ((249/100 : ℝ)^2*u)^6 / 479001600 -
      ((249/100 : ℝ)^2*u)^7 / 87178291200 + ((249/100 : ℝ)^2*u)^8 / 20922789888000 -
      ((249/100 : ℝ)^2*u)^9 / 6402373705728000 +
      ((249/100 : ℝ)^2*u)^10 / 2432902008176640000 := by
  have h : (249/100 * x) ^ 2 ≤ 40 := by rw [mul_pow, hx]; linarith
  apply (lj_cos_upper _ h 5 (by norm_num)).trans_eq
  subst u
  norm_num [Finset.sum_range_succ, Nat.factorial]
  ring

end

/- The central polynomial is written in the Bernstein basis in 5u/9.
Each of its seven coefficients has a short square certificate on t ≥ 0. -/

lemma lj_bern_0 (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ 19387754295 * t^10 + 146630074500 * t^9 + 369655650000 * t^8 - 538296653180 * t^7 -
       637499898000 * t^6 - 1607142600000 * t^5 - 1144950602000 * t^4 + 1554877800000 * t^3 +
       3919860000000 * t^2 + 3294000000000 * t := by
  refine le_trans (b := (2000 * t - 3177)^2 * (4846 * t^7 + 52053 * t^6 + 245558 * t^5 + 514216 *
       t^4 + 854664 * t^3 + 1015944 * t^2 + 784815 * t + 318512) * t) (by positivity) ?_
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma lj_bern_1 (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ 116326525770 * t^10 + 793561963194 * t^9 + 1783218855600 * t^8 + 489019958520 * t^7 -
       4226185389384 * t^6 - 13622035291200 * t^5 - 19283601612000 * t^4 - 2126054757600 * t^3 +
       33224476320000 * t^2 + 50041800000000 * t + 30326400000000 := by
  refine le_trans (b := (2000 * t - 3277)^2 * (29081 * t^8 + 293688 * t^7 + 1330147 * t^6 + 3692687
       * t^5 + 7473366 * t^4 + 11171020 * t^3 + 11722919 * t^2 + 7893852 * t + 2701959)) (by
       positivity) ?_
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma lj_bern_2 (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ 290816314425 * t^10 + 1768358698470 * t^9 + 17495328755268/5 * t^8 + 859199916856467/125 *
       t^7 - 11568428476920 * t^6 - 41107619886480 * t^5 - 63244181676720 * t^4 - 12020175252000 *
       t^3 + 100262487528000 * t^2 + 161775664992000 * t + 98136230400000 := by
  refine le_trans (b := (2000 * t - 3329)^2 * (72704 * t^8 + 684121 * t^7 + 2950774 * t^6 + 9646128
       * t^5 + 21044555 * t^4 + 33055239 * t^3 + 35924637 * t^2 + 25006541 * t + 8781025)) (by
       positivity) ?_
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma lj_bern_3 (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ 387755085900 * t^10 + 2070416651940 * t^9 + 17785937241072/5 * t^8 +
       828205580844182801099/62500000 * t^7 - 16761857973840 * t^6 - 60352978633920 * t^5 -
       2197021902816544/25 * t^4 - 8619357567168 * t^3 + 147202386912000 * t^2 + 224372351396736 *
       t + 120736434124800 := by
  refine le_trans (b := (500 * t - 841)^2 * (1551020 * t^8 + 13499297 * t^7 + 55252356 * t^6 +
       200682897 * t^5 + 451734067 * t^4 + 710464686 * t^3 + 760468008 * t^2 + 513744254 * t +
       165586925)) (by positivity) ?_
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma lj_bern_4 (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ 290816314425 * t^10 + 1337266279440 * t^9 + 9822608221608/5 * t^8 +
       1956978754185486411199148109/175000000000000 * t^7 - 13574358483840 * t^6 - 46526430494880 *
       t^5 - 1495982384191632/25 * t^4 + 525878652623616/125 * t^3 + 113479098768000 * t^2 +
       153471064238208 * t + 352453197597696/5 := by
  refine le_trans (b := (2000 * t - 3393)^2 * (72704 * t^8 + 581001 * t^7 + 2253216 * t^6 + 8768659
       * t^5 + 19873461 * t^4 + 30561860 * t^3 + 31538515 * t^2 + 20101475 * t + 5802692)) (by
       positivity) ?_
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma lj_bern_5 (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ 116326525770 * t^10 + 448688027970 * t^9 + 2777917851072/5 * t^8 +
       390915071398258797127678158693891/87500000000000000000 * t^7 - 5830929394920 * t^6 -
       17957083777920 * t^5 - 486609616405632/25 * t^4 + 768871340435232/125 * t^3 + 43797765312000
       * t^2 + 50482734254208 * t + 98424491323392/5 := by
  refine le_trans (b := (1000 * t - 1711)^2 * (116326 * t^8 + 846755 * t^7 + 3112632 * t^6 +
       12640134 * t^5 + 28311313 * t^4 + 41919971 * t^3 + 41103792 * t^2 + 24086551 * t + 5889728))
       (by positivity) ?_
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma lj_bern_6 (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ 19387754295 * t^10 + 60411590694 * t^9 + 313734143268/5 * t^8 +
       132206577323819897647852006993347392327/192500000000000000000000000 * t^7 - 1038685899384 *
       t^6 - 2690904721680 * t^5 - 60010868362544/25 * t^4 + 207978328715616/125 * t^3 +
       6563182248000 * t^2 + 6356156420736 * t + 10604312349696/5 := by
  refine le_trans (b := (2000 * t - 3461)^2 * (4846 * t^8 + 31874 * t^7 + 111490 * t^6 + 462112 *
       t^5 + 1005826 * t^4 + 1424583 * t^3 + 1318296 * t^2 + 712479 * t + 158876)) (by positivity)
       ?_
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 3500000 in
lemma lj_bern_central (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (hx : u ≤ 9/5) :
    0 ≤ (195*59*t^7 - (41*t^3-100)*(1220*t+6240*u)) * (300+119*t-98*u)^3 -
      12960000000*59*t^7 *
      (1 - ((249/100 : ℝ)^2*u) / 2 + ((249/100 : ℝ)^2*u)^2 / 24 -
      ((249/100 : ℝ)^2*u)^3 / 720 + ((249/100 : ℝ)^2*u)^4 / 40320 -
      ((249/100 : ℝ)^2*u)^5 / 3628800 + ((249/100 : ℝ)^2*u)^6 / 479001600) := by
  have hv : 0 ≤ 1-5*u/9 := by linarith
  have h0 := mul_nonneg (lj_bern_0 t ht) (show 0 ≤ (5*u/9)^0 * (1-5*u/9)^6 by positivity)
  have h1 := mul_nonneg (lj_bern_1 t ht) (show 0 ≤ (5*u/9)^1 * (1-5*u/9)^5 by positivity)
  have h2 := mul_nonneg (lj_bern_2 t ht) (show 0 ≤ (5*u/9)^2 * (1-5*u/9)^4 by positivity)
  have h3 := mul_nonneg (lj_bern_3 t ht) (show 0 ≤ (5*u/9)^3 * (1-5*u/9)^3 by positivity)
  have h4 := mul_nonneg (lj_bern_4 t ht) (show 0 ≤ (5*u/9)^4 * (1-5*u/9)^2 by positivity)
  have h5 := mul_nonneg (lj_bern_5 t ht) (show 0 ≤ (5*u/9)^5 * (1-5*u/9)^1 by positivity)
  have h6 := mul_nonneg (lj_bern_6 t ht) (show 0 ≤ (5*u/9)^6 * (1-5*u/9)^0 by positivity)
  apply (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3) h4)
    h5) h6).trans_eq
  ring

/- Compactify a half-open interval by its cross ratio. -/
lemma lj_interval_coord {a b u : ℝ} (ha : a ≤ u) (hb : u < b) :
    ∃ x : ℝ, 0 ≤ x ∧ u = (a+b*x)/(1+x) := by
  let x := (u-a)/(b-u)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.le)
  refine ⟨x, hx, (eq_div_iff (show 1+x ≠ 0 by positivity)).mpr ?_⟩
  dsimp [x]
  have hu := sub_pos.mpr hb
  field_simp
  ring

/- Past u = 9/5 the relevant expression is smallest at t = u.
Clear denominators before translating to the positive quadrant. -/
set_option maxHeartbeats 3000000 in
lemma lj_tail_compare (t u : ℝ) (hu : 9/5 ≤ u) (ht : u ≤ t) :
    ((195*59*u^6 - (41*u^3-100)*7460) * (300+21*u)^3) * t^7 ≤
      ((195*59*t^7 - (41*t^3-100)*(1220*t+6240*u)) * (300+119*t-98*u)^3) * u^6 := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le ht
  obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hu
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 3000000 in
lemma lj_tail_cos_chart (u : ℝ) (hu : 9/5 ≤ u) (hv : u < 6) :
    0 ≤ (195*59*u^6 - (41*u^3-100)*7460) * (300+21*u)^3 - 12960000000*59*u^6 *
      (1 - ((249/100 : ℝ)^2*u) / 2 + ((249/100 : ℝ)^2*u)^2 / 24 -
      ((249/100 : ℝ)^2*u)^3 / 720 + ((249/100 : ℝ)^2*u)^4 / 40320 -
      ((249/100 : ℝ)^2*u)^5 / 3628800 + ((249/100 : ℝ)^2*u)^6 / 479001600 -
      ((249/100 : ℝ)^2*u)^7 / 87178291200 + ((249/100 : ℝ)^2*u)^8 / 20922789888000 -
      ((249/100 : ℝ)^2*u)^9 / 6402373705728000 +
      ((249/100 : ℝ)^2*u)^10 / 2432902008176640000) := by
  rcases lt_or_ge u (53/10) with h | h
  · obtain ⟨x, hx, rfl⟩ := lj_interval_coord hu h
    field_simp
    ring_nf
    positivity
  · obtain ⟨x, hx, rfl⟩ := lj_interval_coord h hv
    field_simp
    ring_nf
    positivity

lemma lj_tail_long (u : ℝ) (hu : 6 ≤ u) :
    12960000000*59*u^6 ≤ (195*59*u^6 - (41*u^3-100)*7460) * (300+21*u)^3 := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hu
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma lj_tail_cos (x u : ℝ) (hx : x^2 = u) (hu : 9/5 ≤ u) :
    12960000000*59*u^6 * Real.cos (249/100 * x) ≤
      (195*59*u^6 - (41*u^3-100)*7460) * (300+21*u)^3 := by
  rcases lt_or_ge u 6 with h | h
  · exact (mul_le_mul_of_nonneg_left (lj_cos_ten u x hx h.le) (by positivity)).trans
      (sub_nonneg.mp (lj_tail_cos_chart u hu h))
  · exact (mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)).trans
      (lj_tail_long u h)

lemma lj_pair_cos_poly (x t u : ℝ) (hx : x^2 = u) (ht : 1 ≤ t) (hu : u ≤ t) :
    12960000000*59*t^7 * Real.cos (249/100 * x) ≤
      (195*59*t^7 - (41*t^3-100)*(1220*t+6240*u)) * (300+119*t-98*u)^3 := by
  have ht0 : 0 < t := by linarith
  rcases le_total u (9/5) with h | h
  · have hu0 : 0 ≤ u := hx ▸ sq_nonneg x
    exact (mul_le_mul_of_nonneg_left (lj_cos_six u x hx (by linarith)) (by positivity)).trans
      (sub_nonneg.mp (lj_bern_central t u ht0.le hu0 h))
  · have hu0 : 0 < u := by linarith
    apply le_of_mul_le_mul_right _ (pow_pos hu0 6)
    apply le_trans _ (lj_tail_compare t u h hu)
    convert! mul_le_mul_of_nonneg_right (lj_tail_cos x u hx h) (pow_nonneg ht0.le 7)
      using 1
    ring

lemma lj_pair_cos_bound (x t : ℝ) (ht : 1 ≤ t) (hu : x^2 ≤ t) :
    ((41*t^3-100)/(59*t^7)) * (1220*t+6240*x^2) +
      480 * (Real.cos (249/100 * x) / (1 + (119*t-98*x^2)/300)^3) ≤ 195 := by
  have hp : 0 < t := by linarith
  have hd : 0 < 300+119*t-98*x^2 := by linarith
  have h := lj_pair_cos_poly x t (x^2) rfl ht hu
  rw [show 1 + (119*t-98*x^2)/300 = (300+119*t-98*x^2)/300 by ring]
  generalize Real.cos (249/100*x) = c at h ⊢
  generalize 300+119*t-98*x^2 = B at hd h ⊢
  field_simp
  linarith only [h]

/- All work bounds below are in units in which the chosen bond contributes
-20000. The squared distance t is in units of the shortest squared distance. -/
lemma lj_scale_coefficient (q t : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 41/50) (ht : 1 ≤ t) :
    -1 ≤ (q*t^3-2)/((2-q)*t^7) ∧
    (q*t^3-2)/((2-q)*t^7) ≤ (41*t^3-100)/(59*t^7) := by
  have hp : 0 < t := by linarith
  have hq2 : 0 < 2-q := by linarith
  have ht3 := sub_nonneg.mpr (one_le_pow₀ ht (n := 3))
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have ht7 := sub_nonneg.mpr (one_le_pow₀ ht (n := 7))
    linarith only [mul_nonneg hq ht3, mul_nonneg hq2.le ht7]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_nonneg (show 0 ≤ 82-100*q by linarith) (mul_nonneg ht3 (pow_nonneg hp.le 7))
    linarith only [h]

lemma lj_scale_peaks (t w : ℝ) (ht : 1 ≤ t) (hw : w ≤ (41*t^3-100)/(59*t^7)) :
    w ≤ 431/10000 ∧ t*w ≤ 713/10000 := by
  have hp : 0 < t := by linarith
  constructor
  · apply hw.trans
    rw [div_le_iff₀ (by positivity)]
    have h : 0 ≤ 10000000 * (59*431*t^7-10000*(41*t^3-100)) := by
      refine le_trans (b := (5000*t-8107)^2 *
        (10171*t^5+32982*t^4+80215*t^3+173413*t^2+187463*t+152012)) (by positivity) ?_
      rw [← sub_nonneg]
      ring_nf
      positivity
    linarith only [h]
  · apply (mul_le_mul_of_nonneg_left hw hp.le).trans
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hp.le (sq_nonneg (41*t^3-200)), pow_pos hp 7]

lemma lj_remote_work (v d w M : ℝ) (hv : 1 ≤ v) (hd : -1/2 ≤ d)
    (hdv : 2*(d+1) ≤ v) (hw : w ≤ (41*v^3-100)/(59*v^7)) (hM : 0 ≤ M)
    (hc : (41*v^3-100)*(4355+1560*v) ≤ M*59*v^6) :
    w * (1220*v+6240*(d+1)^2+6270*(d+1)) ≤ M := by
  have hp : 0 < v := by linarith
  have hd1 : 0 ≤ d+1 := by linarith
  rcases le_total w 0 with hn | hn
  · exact (mul_nonpos_of_nonpos_of_nonneg hn (by positivity)).trans hM
  have he : 1220*v+6240*(d+1)^2+6270*(d+1) ≤ v*(4355+1560*v) := by
    nlinarith only [hdv, sq_le_sq₀ (show 0 ≤ 2*(d+1) by positivity) hp.le |>.mpr hdv]
  apply (mul_le_mul_of_nonneg_left he hn).trans
  apply (mul_le_mul_of_nonneg_right hw (by positivity)).trans
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hc hp.le]

lemma lj_slab_edge (v : ℝ) (hv : 4/3 ≤ v) (hv' : v < 5/2) :
    let z := v/2-2/3
    (431/10000 : ℝ) * (6240*(z-1/2)^2 - 6270*(z-1/2)) +
      (41*v^3-100)/(59*v^7) * (6240*(z+1/2)^2 + 6270*(z+1/2)) ≤ 426 := by
  dsimp only
  have hp : 0 < v := by linarith
  rw [← le_sub_iff_add_le', div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← sub_nonneg]
  rcases lt_or_ge v (5/3) with h | h
  · obtain ⟨x, hx, rfl⟩ := lj_interval_coord hv h
    field_simp
    ring_nf
    positivity
  · obtain ⟨x, hx, rfl⟩ := lj_interval_coord h hv'
    field_simp
    ring_nf
    positivity

/- For fixed v the expression is convex in z. The right endpoint occurs
when the nearer squared distance equals 4/3. -/
lemma lj_slab_angles (z v w : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1/2)
    (hv : 4/3+2*z ≤ v) (hw : w ≤ (41*v^3-100)/(59*v^7)) :
    (431/10000 : ℝ) * (6240*(z-1/2)^2 - 6270*(z-1/2)) +
      w * (6240*(z+1/2)^2 + 6270*(z+1/2)) ≤ 426 := by
  have hp : 1 ≤ v := by linarith
  have hw' := (lj_scale_peaks v w hp hw).1
  have hnear : 6240*(z-1/2)^2 - 6270*(z-1/2) ≤ 4695 := by nlinarith
  have hfar : 6240*(z+1/2)^2 + 6270*(z+1/2) ≤ 12510 := by nlinarith
  have hfar0 : 0 ≤ 6240*(z+1/2)^2 + 6270*(z+1/2) := by positivity
  rcases le_total w 0 with hn | hn
  · linarith only [hnear, mul_nonpos_of_nonpos_of_nonneg hn hfar0]
  rcases lt_or_ge v (5/2) with ht | ht
  · let b := v/2-2/3
    have hb : z ≤ b := by unfold b; linarith
    have hed : (431/10000 : ℝ) * (6240*(b-1/2)^2 - 6270*(b-1/2)) +
        w * (6240*(b+1/2)^2 + 6270*(b+1/2)) ≤ 426 := by
      have hb0 := hz.trans hb
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hw
        (show 0 ≤ 6240*(b+1/2)^2+6270*(b+1/2) by positivity))).trans
          (lj_slab_edge v (by linarith) ht)
    have h0 : (431/10000 : ℝ)*4695 + w*4695 ≤ 426 := by linarith
    rcases hz.eq_or_lt with hz0 | hz0
    · subst z
      linarith only [h0]
    have hb0 := hz0.trans_le hb
    have hbz := sub_nonneg.mpr hb
    apply le_of_mul_le_mul_left _ hb0
    have hgain : 0 ≤ 6240 * z * b * (b-z) * (431/10000+w) := by positivity
    linear_combination z * hed + (b-z) * h0 + hgain
  · have hw0 : w ≤ 16/1000 := by
      apply hw.trans
      rw [div_le_iff₀ (by positivity), ← sub_nonneg]
      obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le ht
      ring_nf
      positivity
    have hf := mul_le_mul hw0 hfar hfar0 (show (0 : ℝ) ≤ 16/1000 by norm_num)
    linarith only [hnear, hf]

lemma lj_slab_work (u v d w r : ℝ) (hu : 1 ≤ u) (hd : -1/2 ≤ d) (hd0 : d ≤ 0)
    (hv : v = u+2*d+1) (hw : w ≤ (41*u^3-100)/(59*u^7))
    (hr : r ≤ (41*v^3-100)/(59*v^7)) :
    w * (1220*u+6240*d^2-6270*d) + r * (1220*v+6240*(d+1)^2+6270*(d+1)) ≤ 602 := by
  have hv1 : 1 ≤ v := by linarith
  have up : 0 < u := by linarith
  have vp : 0 < v := by linarith
  have hdv : 2*(d+1) ≤ v := by linarith
  rcases le_total u (4/3) with ht | ht
  · have hn : w ≤ 0 := by
      apply hw.trans
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      linarith only [pow_le_pow_left₀ up.le ht 3]
    have he : 0 ≤ 1220*u+6240*d^2-6270*d := by nlinarith
    apply (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg hn he)).trans
    apply lj_remote_work v d r 602 hv1 hd hdv hr (by norm_num)
    have h : 0 ≤ 100*(602*59*v^6 - (41*v^3-100)*(4355+1560*v)) := by
      refine le_trans (b := (100*v-161)^2 *
        (355*v^4 + 1143*v^3 + 2120*v^2 + 2078*v + 1195)) (by positivity) ?_
      rw [← sub_nonneg]
      ring_nf
      positivity
    linarith only [h]
  obtain ⟨hg, hm⟩ := lj_scale_peaks u w hu hw
  have hm' := (lj_scale_peaks v r hv1 hr).2
  have ha := lj_slab_angles (d+1/2) v r (by linarith) (by linarith) (by linarith) hr
  have hnear := mul_le_mul_of_nonneg_right hg
    (show 0 ≤ 6240*d^2 - 6270*d by nlinarith)
  linarith only [ha, hm, hm', hnear]

lemma lj_outer_work (u v d w r : ℝ) (hu : 1 ≤ u) (hd : 0 ≤ d) (hd2 : d^2 ≤ u)
    (hv : v = u+2*d+1) (hw0 : -1 ≤ w) (hw : w ≤ (41*u^3-100)/(59*u^7))
    (hr : r ≤ (41*v^3-100)/(59*v^7)) :
    w * (1220*u+6240*d^2-6270*d) + r * (1220*v+6240*(d+1)^2+6270*(d+1)) ≤ 602 := by
  have hv1 : 1 ≤ v := by linarith
  have hdv : 2*(d+1) ≤ v := by linarith
  have hd0 : -1/2 ≤ d := by linarith
  obtain ⟨hg, hm⟩ := lj_scale_peaks u w hu hw
  have hnear (hd1 : d ≤ 1) (K : ℝ) (hK : 87 ≤ K)
      (hk : 6270*d-6240*d^2-1220 ≤ K) :
      w * (1220*u+6240*d^2-6270*d) ≤ K := by
    rcases le_total w 0 with hn | hn
    · have he : 0 ≤ K+(1220*u+6240*d^2-6270*d) := by linarith
      have hp : 0 ≤ K := by linarith
      linarith only [mul_nonpos_of_nonpos_of_nonneg hn he, mul_le_mul_of_nonneg_right hw0 hp]
    · have he : 6240*d^2-6270*d ≤ 0 := by nlinarith
      linarith only [hm, hK, mul_nonpos_of_nonneg_of_nonpos hn he]
  have hout (M : ℝ) (hM : 0 ≤ M)
      (hc : (41*v^3-100)*(4355+1560*v) ≤ M*59*v^6) :=
    lj_remote_work v d r M hv1 hd0 hdv hr hM hc
  rcases le_total d (3/10) with h | h
  · have hh := hnear (by linarith) 100 (by norm_num)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 4398 - 6240*d by linarith)])
    have ho := hout 460 (by norm_num) (by
      obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le (show 2 ≤ v by linarith)
      rw [← sub_nonneg]
      ring_nf
      positivity)
    linarith only [hh, ho]
  rcases le_total d (2/5) with h' | h'
  · have hh := hnear (by linarith) 290 (by norm_num)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 3774 - 6240*d by linarith)])
    have ho := hout 290 (by norm_num) (by
      obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le (show 13/5 ≤ v by linarith)
      rw [← sub_nonneg]
      ring_nf
      positivity)
    linarith only [hh, ho]
  rcases le_total d 1 with h1 | h1
  · have hh := hnear h1 356 (by norm_num) (by nlinarith [sq_nonneg (416*d-209)])
    have ho := hout 246 (by norm_num) (by
      obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le (show 14/5 ≤ v by linarith)
      rw [← sub_nonneg]
      ring_nf
      positivity)
    linarith only [hh, ho]
  have he : 0 ≤ 1220*u+6240*d^2-6270*d := by nlinarith
  rcases le_total d (7/4) with h2 | h2
  · have hh : w * (1220*u+6240*d^2-6270*d) ≤ 440 := by
      rcases le_total w 0 with hn | hn
      · linarith only [mul_nonpos_of_nonpos_of_nonneg hn he]
      have hb : 6240*d^2-6270*d ≤ 8140 := by nlinarith
      linarith only [hm, mul_le_mul_of_nonneg_left hb hn, hg]
    have ho := hout 112 (by norm_num) (by
      obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le (show 4 ≤ v by linarith)
      rw [← sub_nonneg]
      ring_nf
      positivity)
    linarith only [hh, ho]
  have hh : w * (1220*u+6240*d^2-6270*d) ≤ 532 := by
    rcases le_total w 0 with hn | hn
    · linarith only [mul_nonpos_of_nonpos_of_nonneg hn he]
    have hb : 1220*u+6240*d^2-6270*d ≤ 7460*u := by linarith
    linarith only [hm, mul_le_mul_of_nonneg_left hb hn]
  have ho := hout 54 (by norm_num) (by
    obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le (show 11/2 ≤ v by linarith)
    rw [← sub_nonneg]
    ring_nf
    positivity)
  linarith only [hh, ho]

lemma lj_site_work (q u v d : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 41/50)
    (hu : 1 ≤ u) (hd : -1/2 ≤ d) (hd2 : d^2 ≤ u) (hv : v = u+2*d+1) :
    ((q*u^3-2)/((2-q)*u^7)) * (1220*u+6240*d^2-6270*d) +
      ((q*v^3-2)/((2-q)*v^7)) * (1220*v+6240*(d+1)^2+6270*(d+1)) ≤ 602 := by
  obtain ⟨hw0, hw⟩ := lj_scale_coefficient q u hq hq' hu
  have hr := (lj_scale_coefficient q v hq hq' (by linarith)).2
  rcases le_total d 0 with h | h
  · exact lj_slab_work u v d _ _ hu hd h hv hw hr
  · exact lj_outer_work u v d _ _ hu h hd2 hv hw0 hw hr

lemma lj_axial_bound (x e : E3) (he : ‖e‖ = 1) : ⟪x,e⟫^2 ≤ ‖x‖^2 := by
  have h := abs_real_inner_le_norm x e
  rw [he, mul_one] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

/- The positive kernel is anisotropic. Its axial coordinate is scaled by
√(21/300), and the two perpendicular coordinates by √(119/300). -/
lemma lj_axial_kernel (s : Finset (Fin 13)) (y : Fin 13 → E3) (e : E3) (he : ‖e‖ = 1) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      Real.cos (249/100 * (⟪y i,e⟫ - ⟪y j,e⟫)) /
        (1 + (119 * dist (y i) (y j)^2 - 98 * (⟪y i,e⟫ - ⟪y j,e⟫)^2)/300)^3 := by
  let c := Real.sqrt (119/300)
  let b := Real.sqrt (21/300)
  let p (i : Fin 13) := c • y i + ((b-c)*⟪y i,e⟫) • e
  have hc : c^2 = 119/300 := Real.sq_sqrt (by norm_num)
  have hb : b^2 = 21/300 := Real.sq_sqrt (by norm_num)
  have he' : ⟪e,e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hm (i j) : ‖p i-p j‖^2 =
      (119 * dist (y i) (y j)^2 - 98 * (⟪y i,e⟫ - ⟪y j,e⟫)^2)/300 := by
    rw [show p i-p j = c • (y i-y j) + ((b-c)*⟪y i-y j,e⟫) • e by
      unfold p
      rw [inner_sub_left]
      module]
    rw [← real_inner_self_eq_norm_sq, dist_eq_norm, ← real_inner_self_eq_norm_sq,
      ← inner_sub_left]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he', real_inner_comm (y i-y j) e]
    linear_combination (⟪y i-y j,y i-y j⟫ - ⟪y i-y j,e⟫^2) * hc + ⟪y i-y j,e⟫^2 * hb
  apply (lj_cos_kernel s p (fun i => 249/100 * ⟪y i,e⟫)).trans_eq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hm, mul_sub]

lemma lj_external_pair (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 41/50)
    (x y e : E3) (he : ‖e‖ = 1) (hxy : 1 ≤ dist x y) :
    let U (w : E3) := (1220 : ℝ) • w + (6240*⟪w,e⟫ - 3730) • e
    let t := dist x y ^ 2
    let z := ⟪x,e⟫ - ⟪y,e⟫
    ((q*t^3-2)/((2-q)*t^7)) * ⟪x-y,U x-U y⟫ +
      480 * (Real.cos (249/100 * z) / (1 + (119*t-98*z^2)/300)^3) ≤ 195 := by
  intro U t z
  have ht : 1 ≤ t := one_le_pow₀ hxy
  have hz : z^2 ≤ t := by
    dsimp [z, t]
    rw [← inner_sub_left, dist_eq_norm]
    exact lj_axial_bound _ _ he
  have hwork : ⟪x-y,U x-U y⟫ = 1220*t+6240*z^2 := by
    rw [show U x-U y = (1220 : ℝ) • (x-y) + (6240*z) • e by dsimp [U, z]; module]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ← dist_eq_norm, inner_sub_left]
    dsimp [t, z]
    ring
  rw [hwork]
  apply le_trans _ (lj_pair_cos_bound z t ht hz)
  exact add_le_add (mul_le_mul_of_nonneg_right (lj_scale_coefficient q t hq hq' ht).2
    (by positivity)) le_rfl

lemma lj_external_site (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 41/50)
    (x e : E3) (he : ‖e‖ = 1) (hx : 1 ≤ dist x 0) (hy : 1 ≤ dist x e) :
    let U := (1220 : ℝ) • x + (6240*⟪x,e⟫ - 3730) • e
    let u := dist x 0 ^ 2
    let v := dist x e ^ 2
    ((q*u^3-2)/((2-q)*u^7)) * ⟪x-0,U-(-10000 : ℝ) • e⟫ +
    ((q*v^3-2)/((2-q)*v^7)) * ⟪x-e,U-(10000 : ℝ) • e⟫ ≤ 602 := by
  intro U u v
  let p := ⟪x,e⟫
  have hu : 1 ≤ u := one_le_pow₀ hx
  have hv : 1 ≤ v := one_le_pow₀ hy
  have he' : ⟪e,e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have huv : v = u - 2*p + 1 := by
    dsimp only [u, v, p]
    rw [dist_eq_norm, dist_zero_right, norm_sub_sq_real, he, one_pow]
  have ha : p^2 ≤ u := by simpa [u, p] using lj_axial_bound x e he
  have hb : (p-1)^2 ≤ v := by nlinarith only [ha, huv]
  have h0 : ⟪x-0,U-(-10000 : ℝ) • e⟫ = 1220*u+6240*p^2+6270*p := by
    simp only [U, p, u, sub_zero, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, dist_zero_right]
    ring
  have h1 : ⟪x-e,U-(10000 : ℝ) • e⟫ = 1220*v+6240*(p-1)^2-6270*(p-1) := by
    rw [show U-(10000 : ℝ) • e =
        (1220 : ℝ) • (x-e) + (6240*(p-1)-6270) • e by dsimp [U, p]; module]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ← dist_eq_norm, inner_sub_left, he']
    dsimp [v, p]
    ring
  rw [h0, h1]
  rcases le_total p (1/2) with h | h
  · have hsite := lj_site_work q u v (-p) hq hq' hu (by linarith)
      (by simpa only [neg_sq] using ha) (by linarith)
    convert! hsite using 1
    ring
  · have hsite := lj_site_work q v u (p-1) hq hq' hv (by linarith) hb (by linarith)
    convert! hsite using 1
    ring

/- For an ordered pair of anchors a,b, the remaining eleven sites provide at
most 11·(10·195+480) in internal work and 2·11·602 at the anchors. -/
lemma lj_work_obstruction (a b : Fin 13) (hab : a ≠ b)
    (F K : Fin 13 → Fin 13 → ℝ) (hsymm : ∀ i j, F i j = F j i)
    (hd : ∀ i, F i i = 0) (hb : F a b = -20000)
    (hsum : (∑ i, ∑ j, F i j) = 0) :
    let s := (Finset.univ.erase a).erase b
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, K i j) →
    (∀ i ∈ s, F i a + F i b ≤ 602) →
    (∀ i ∈ s, ∀ j ∈ s, F i j + 480*K i j ≤ 195 + if j = i then 285 else 0) →
    False := by
  intro s hk hs hp
  have ha : a ∉ insert b s := by simp [s, hab]
  have hb' : b ∉ s := by simp [s]
  have hu : Finset.univ = insert a (insert b s) := by
    ext i
    by_cases hia : i = a
    · simp [hia]
    by_cases hib : i = b <;> simp [s, hia, hib]
  have hcard : s.card = 11 := by
    have h := congrArg Finset.card hu
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb'] at h
    simp at h
    omega
  have hba : F b a = -20000 := (hsymm _ _).trans hb
  rw [hu] at hsum
  simp only [Finset.sum_insert ha, Finset.sum_insert hb', hd, hb, hba,
    Finset.sum_add_distrib] at hsum
  have hleft : ∑ i ∈ s, F a i = ∑ i ∈ s, F i a :=
    Finset.sum_congr rfl fun i _ => hsymm _ _
  have hright : ∑ i ∈ s, F b i = ∑ i ∈ s, F i b :=
    Finset.sum_congr rfl fun i _ => hsymm _ _
  have hsite := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib] at hsite
  have hi (i) (hi : i ∈ s) : ∑ j ∈ s, (F i j + 480*K i j) ≤ 2430 := by
    apply (Finset.sum_le_sum (hp i hi)).trans
    norm_num [Finset.sum_add_distrib, hcard, hi]
  have hpair := Finset.sum_le_sum hi
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hpair
  norm_num [Finset.sum_const, hcard] at hsite hpair
  linarith only [hsum, hleft, hright, hsite, hpair, hk]

/- The tested velocity field is affine away from the chosen pair. The
unclipped axial slope and rational positive kernel keep both bounds scalar. -/
lemma lj_short_obstruction (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 41/50)
    (y : Fin 13 → E3) (a b : Fin 13) (hab : a ≠ b) (ha : y a = 0) (hb : ‖y b‖ = 1)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (y i) (y j))
    (hstat : ∀ u : Fin 13 → E3, (∑ i, ∑ j,
      ((q*(dist (y i) (y j)^2)^3-2)/((2-q)*(dist (y i) (y j)^2)^7)) *
      ⟪y i-y j,u i-u j⟫) = 0) : False := by
  let e := y b
  let U (x : E3) := (1220 : ℝ) • x + (6240*⟪x,e⟫-3730) • e
  let u (i : Fin 13) := if i = a then (-10000 : ℝ) • e else
    if i = b then (10000 : ℝ) • e else U (y i)
  let F (i j : Fin 13) :=
    ((q*(dist (y i) (y j)^2)^3-2)/((2-q)*(dist (y i) (y j)^2)^7)) *
      ⟪y i-y j,u i-u j⟫
  let K (i j : Fin 13) := Real.cos (249/100 * (⟪y i,e⟫ - ⟪y j,e⟫)) /
      (1 + (119 * dist (y i) (y j)^2 - 98 * (⟪y i,e⟫ - ⟪y j,e⟫)^2)/300)^3
  let s := (Finset.univ.erase a).erase b
  have ua : u a = (-10000 : ℝ) • e := by simp [u]
  have ub : u b = (10000 : ℝ) • e := by simp [u, hab.symm]
  have us (i) (hi : i ∈ s) : u i = U (y i) := by
    simp only [s, Finset.mem_erase] at hi
    simp [u, hi.1, hi.2.1]
  have hf (i j) : F i j = F j i := by
    dsimp only [F]
    rw [dist_comm, ← neg_sub (y j) (y i), ← neg_sub (u j) (u i), inner_neg_neg]
  have hd (i) : F i i = 0 := by simp [F]
  have hbond : F a b = -20000 := by
    have hq2 : 0 < 2-q := by linarith
    unfold F
    rw [ha, ua, ub, dist_zero_left, hb, zero_sub]
    dsimp only [e]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_neg_left,
      real_inner_self_eq_norm_sq, hb]
    simp only [one_pow, mul_one]
    field_simp
    ring
  refine lj_work_obstruction a b hab F K hf hd hbond (hstat u)
    (lj_axial_kernel s y e hb) ?_ ?_
  · intro i hi
    have hm := hi
    simp only [Finset.mem_erase] at hm
    have hx := hsep i a hm.2.1
    rw [ha] at hx
    dsimp only [F]
    rw [ha, ua, ub, us i hi]
    exact lj_external_site q hq hq' (y i) e hb hx (hsep i b hm.1)
  · intro i hi j hj
    by_cases heq : j = i
    · subst j
      norm_num [hd, K]
    rw [if_neg heq, add_zero]
    dsimp only [F]
    rw [us i hi, us j hj]
    exact lj_external_pair q hq hq' (y i) (y j) e hb (hsep i j (Ne.symm heq))

/- In units of a distance d, a force row is scaled by d^13/(2-d^6).
The self term vanishes in the real field's total division convention. -/
lemma lj_scaled_stationary (x y : Fin 13 → E3) (hx : Function.Injective x)
    (hmin : ∀ z : Fin 13 → E3, Function.Injective z → energy x ≤ energy z)
    (d : ℝ) (hd : 0 < d) (hq : d^6 ≤ 41/50)
    (hsub : ∀ i j, y i-y j = d⁻¹ • (x i-x j))
    (hdist : ∀ i j, dist (y i) (y j) = dist (x i) (x j) / d) (u : Fin 13 → E3) :
    (∑ i, ∑ j, ((d^6*(dist (y i) (y j)^2)^3-2)/((2-d^6)*(dist (y i) (y j)^2)^7)) *
      ⟪y i-y j,u i-u j⟫) = 0 := by
  let f (i j : Fin 13) :=
    ((d^6*(dist (y i) (y j)^2)^3-2)/((2-d^6)*(dist (y i) (y j)^2)^7)) *
      ⟪y i-y j,u i⟫
  have hp : 0 < 2-d^6 := by linarith
  have hrow (i) : ∑ j, f i j = 0 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), show f i i = 0 by simp [f], add_zero]
    have h := congrArg (fun r : ℝ => d^13/(2-d^6) * r) (lj_forces x hx hmin i (u i))
    simp only [mul_zero, Finset.mul_sum] at h
    apply Eq.trans _ h
    refine Finset.sum_congr rfl fun j hj => ?_
    have hr : 0 < dist (x i) (x j) := dist_pos.mpr (hx.ne (Finset.mem_erase.mp hj).1.symm)
    unfold f
    rw [hdist i j, hsub i j, real_inner_smul_left]
    field_simp
  have hall : (∑ i, ∑ j, f i j) = 0 := by simp only [hrow, Finset.sum_const_zero]
  have hswap : (∑ i, ∑ j, f j i) = 0 := by rw [Finset.sum_comm, hall]
  have h := congrArg₂ (· + ·) hall hswap
  rw [add_zero, ← Finset.sum_add_distrib] at h
  apply Eq.trans _ h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [f]
  rw [dist_comm (y j) (y i), ← neg_sub (y i) (y j), inner_neg_left, inner_sub_right]
  ring

lemma lj_separated_strong (x : Fin 13 → E3) (hx : Function.Injective x)
    (hmin : ∀ y : Fin 13 → E3, Function.Injective y → energy x ≤ energy y)
    {i j : Fin 13} (hij : i ≠ j) : (41 : ℝ)/50 < dist (x i) (x j)^6 := by
  have hij' : (i,j) ∈ (Finset.univ : Finset (Fin 13)).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩
  obtain ⟨⟨a,b⟩, hab', hbest⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Fin 13)).offDiag (fun p => dist (x p.1) (x p.2)) ⟨_, hij'⟩
  have hab : a ≠ b := (Finset.mem_offDiag.mp hab').2.2
  let d := dist (x a) (x b)
  have hd : 0 < d := dist_pos.mpr (hx.ne hab)
  have hlow (k l : Fin 13) (hkl : k ≠ l) : d ≤ dist (x k) (x l) :=
    hbest (k,l) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hkl⟩)
  apply lt_of_lt_of_le _ (pow_le_pow_left₀ hd.le (hlow i j hij) 6)
  by_contra! hq
  let y (k : Fin 13) := d⁻¹ • (x k-x a)
  have ha : y a = 0 := by simp [y]
  have hsub (k l) : y k-y l = d⁻¹ • (x k-x l) := by
    simp only [y, ← smul_sub, sub_sub_sub_cancel_right]
  have hdist (k l) : dist (y k) (y l) = dist (x k) (x l) / d := by
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
      ← dist_eq_norm, div_eq_inv_mul]
  have hb : ‖y b‖ = 1 := by
    rw [← dist_zero_left, ← ha, hdist]
    exact div_self hd.ne'
  have hsep (k l) (hkl : k ≠ l) : 1 ≤ dist (y k) (y l) := by
    rw [hdist, one_le_div hd]
    exact hlow k l hkl
  exact lj_short_obstruction (d^6) (by positivity) hq y a b hab ha hb hsep
    (lj_scaled_stationary x y hx hmin d hd hq hsub hdist)

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

lemma lj_split_center (x : Fin 13 → E3) (c : Fin 13) :
    let F := fun i j => 4 * (((dist (x i) (x j) ^ 6)⁻¹)^2 - (dist (x i) (x j) ^ 6)⁻¹)
    let s := univ.erase c
    energy x = (∑ j ∈ s, F c j) + (∑ i ∈ s, ∑ j ∈ s, F i j) / 2 := by
  intro F s
  have hd (i) : F i i = 0 := by simp [F]
  have hs (i j) : F i j = F j i := by unfold F; rw [dist_comm]
  have hsum : 2 * energy x = ∑ i, ∑ j, F i j := by
    rw [lj_energy_edges, ← lj_pair_sum F hd]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs j i, ← two_mul]
    simp only [F, zpow_neg, zpow_ofNat, inv_pow, ← pow_mul]
  have hrow (i) : (∑ j, F i j) = (∑ j ∈ s, F i j) + F i c :=
    (sum_erase_add _ _ (mem_univ c)).symm
  have hsym : (∑ i ∈ univ.erase c, F i c) = ∑ i ∈ univ.erase c, F c i :=
    sum_congr rfl fun i _ => hs i c
  rw [← sum_erase_add univ (fun i => ∑ j, F i j) (mem_univ c),
    sum_congr rfl (fun i _ => hrow i), sum_add_distrib, hrow c, hd c, hsym] at hsum
  dsimp only [s] at hsum ⊢
  linarith only [hsum]

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

section
variable {ι : Type} (s : Finset ι)

/- Low-degree addition formulas on the two-sphere. The azimuthal modes
   use the real and imaginary parts of (x + i y)^m. There is no
   division by an equatorial radius. -/
lemma lj_rank_one (f : ι → ℝ) : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, f i * f j := by
  rw [← sum_mul_sum, ← sq]
  exact sq_nonneg _

lemma lj_add_kernel {A B : ι → ι → ℝ}
    (ha : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, A i j) (hb : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, B i j) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, (A i j + B i j) := by
  simp only [sum_add_distrib]
  exact add_nonneg ha hb

lemma lj_mode (x y z : ι → ℝ)
    (hn : ∀ i ∈ s, 1 - z i ^ 2 = x i ^ 2 + y i ^ 2)
    (T R I : ℝ → ℝ → ℝ)
    (hm : ∀ a b c d, T (a*c + b*d) ((a^2 + b^2) * (c^2 + d^2)) =
      R a b * R c d + I a b * I c d)
    (k : ℝ) (hk : 0 ≤ k) (f : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, k * (f i * f j) *
      T (x i * x j + y i * y j) ((1 - z i ^ 2) * (1 - z j ^ 2)) := by
  have h := mul_nonneg hk (lj_add_kernel s
    (lj_rank_one s (fun i => f i * R (x i) (y i)))
    (lj_rank_one s (fun i => f i * I (x i) (y i))))
  simp only [mul_sum] at h
  refine h.trans_eq (sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_)
  rw [hn i hi, hn j hj, hm]
  ring

set_option maxHeartbeats 3500000 in
lemma lj_weighted_legendre (u : ι → E3) (hu : ∀ i ∈ s, ‖u i‖ = 1) (w : ι → ℝ) :
    (0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((3*⟪u i, u j⟫^2-1)/2)) ∧
    (0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((5*⟪u i, u j⟫^3-3*⟪u i, u j⟫)/2)) ∧
    (0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((35*⟪u i, u j⟫^4-30*⟪u i, u j⟫^2+3)/8)) ∧
    (0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((63*⟪u i, u j⟫^5-70*⟪u i, u j⟫^3+15*⟪u i, u j⟫)/8)) := by
  let x := fun i => u i 0
  let y := fun i => u i 1
  let z := fun i => u i 2
  have hdot (i j : ι) :
      ⟪u i, u j⟫ = (x i * x j + y i * y j) + z i * z j := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Real.inner_apply, x, y, z]
  have hn (i) (hi : i ∈ s) : 1 - z i ^ 2 = x i ^ 2 + y i ^ 2 := by
    have h := hdot i i
    rw [real_inner_self_eq_norm_sq, hu i hi] at h
    linarith only [h]
  have m₁ := lj_mode s x y z hn (fun w _ => w)
    (fun a _ => a) (fun _ b => b) (by intros; rfl)
  have m₂ := lj_mode s x y z hn (fun w q => 2*w^2-q)
    (fun a b => a^2-b^2) (fun a b => 2*a*b) (by intros; ring)
  have m₃ := lj_mode s x y z hn (fun w q => 4*w^3-3*w*q)
    (fun a b => a^3-3*a*b^2) (fun a b => 3*a^2*b-b^3) (by intros; ring)
  have m₄ := lj_mode s x y z hn (fun w q => 8*w^4-8*w^2*q+q^2)
    (fun a b => a^4-6*a^2*b^2+b^4) (fun a b => 4*a*b*(a^2-b^2)) (by intros; ring)
  have m₅ := lj_mode s x y z hn (fun w q => 16*w^5-20*w^3*q+5*w*q^2)
    (fun a b => a^5-10*a^3*b^2+5*a*b^4)
    (fun a b => 5*a^4*b-10*a^2*b^3+b^5) (by intros; ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := lj_add_kernel s (lj_rank_one s fun i => w i * ( (3*z i^2-1)/2))
      (lj_add_kernel s (m₁ (3) (by norm_num) (fun i => w i * z i)) (m₂ (3/4) (by norm_num) w))
    refine h.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    rw [hdot]
    ring
  · have h := lj_add_kernel s (lj_rank_one s fun i => w i * ( (5*z i^3-3*z i)/2))
      (lj_add_kernel s (m₁ (3/8) (by norm_num) (fun i => w i * (5*z i^2-1)))
      (lj_add_kernel s (m₂ (15/4) (by norm_num) (fun i => w i * z i)) (m₃ (5/8) (by norm_num) w)))
    refine h.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    rw [hdot]
    ring
  · have h := lj_add_kernel s (lj_rank_one s fun i => w i * ( (35*z i^4-30*z i^2+3)/8))
      (lj_add_kernel s (m₁ (5/8) (by norm_num) (fun i => w i * (z i*(7*z i^2-3))))
      (lj_add_kernel s (m₂ (5/16) (by norm_num) (fun i => w i * (7*z i^2-1)))
      (lj_add_kernel s (m₃ (35/8) (by norm_num) (fun i => w i * z i)) (m₄ (35/64) (by norm_num) w))))
    refine h.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    rw [hdot]
    ring
  · have h := lj_add_kernel s (lj_rank_one s fun i => w i * ( (63*z i^5-70*z i^3+15*z i)/8))
      (lj_add_kernel s (m₁ (15/64) (by norm_num) (fun i => w i * (21*z i^4-14*z i^2+1)))
      (lj_add_kernel s (m₂ (105/16) (by norm_num) (fun i => w i * (z i*(3*z i^2-1))))
      (lj_add_kernel s (m₃ (35/128) (by norm_num) (fun i => w i * (9*z i^2-1)))
      (lj_add_kernel s (m₄ (315/64) (by norm_num) (fun i => w i * z i)) (m₅ (63/128) (by norm_num) w)))))
    refine h.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    rw [hdot]
    ring

/-- Multiplying the angular kernel by a positive semidefinite
    2 by 2 radial form preserves nonnegativity of its ordered sum. -/
lemma lj_radial_form (P : ι → ι → ℝ) (w : ι → ℝ)
    (hp : ∀ a : ι → ℝ, 0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * P i j)
    {c A C : ℝ} (hc : 0 < c) (hdet : A^2 ≤ c*C) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      (c + A*(w i+w j-2) + C*(w i-1)*(w j-1)) * P i j := by
  apply nonneg_of_mul_nonneg_right _ hc
  have h := add_nonneg (hp fun i => c + A*(w i-1))
    (mul_nonneg (sub_nonneg.mpr hdet) (hp fun i => w i-1))
  simp only [mul_sum, ← sum_add_distrib] at h ⊢
  refine h.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  ring

end

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

/- Count the pairs above an angular cutoff, once per unordered pair.
   It is essential that this is an integer. -/
lemma lj_angle_count {ι : Type} [LinearOrder ι] (s : Finset ι)
    (u : ι → E3) :
    ∃ n : ℕ, (∑ i ∈ s, ∑ j ∈ s,
      if i = j then (0 : ℝ) else if (26/125 : ℝ) ≤ ⟪u i, u j⟫ then 1 else 0) = 2 * n := by
  let a := fun i j => if i < j ∧ (26/125 : ℝ) ≤ ⟪u i, u j⟫ then (1 : ℕ) else 0
  refine ⟨∑ i ∈ s, ∑ j ∈ s, a i j, ?_⟩
  push_cast
  rw [two_mul]
  conv_rhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  dsimp only [a]
  rw [real_inner_comm (u j) (u i)]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt, h.ne]
  · simp [h]
  · simp [h, h.not_gt, h.ne']

/-- Convert the pointwise bound into an energy bound. The diagonal
    corrections distribute each of the twelve radial energies among
    its eleven incident pairs. -/
lemma lj_sum_certificate {ι : Type} [DecidableEq ι] (s : Finset ι) (hs : s.card = 12)
    (X : ι → ℝ) (Y P J : ι → ι → ℝ) (m L : ℝ)
    (hY : ∀ i ∈ s, Y i i = 0)
    (hP : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, P i j)
    (hJ : 0 ≤ L * ((∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else J i j) - 2*m))
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
       0 ≤ Y i j + (X i + X j)/11 + (287282/6481)/66 -
         L*(J i j-m/66) - (P i j + (P i i + P j j)/22)) :
    -(287282/6481 : ℝ) ≤ (∑ i ∈ s, X i) + (∑ i ∈ s, ∑ j ∈ s, Y i j)/2 := by
  let W := fun i => (2*X i-P i i)/22 + (287282/6481 + L*m)/132
  have hrow (i) (hi : i ∈ s) :
      (∑ j ∈ s, (P i j + L*(if i = j then 0 else J i j))) ≤
        (∑ j ∈ s, (Y i j + W i + W j + if i = j then P i i-2*W i else 0)) := by
    refine sum_le_sum fun j hj => ?_
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl, hY i hi]
      linarith
    · rw [if_neg hij, if_neg hij]
      dsimp only [W]
      linarith only [h i hi j hj hij]
  have htotal := sum_le_sum hrow
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hs, Nat.cast_ofNat,
    sum_ite_eq] at htotal
  have hcorr : (∑ i ∈ s, if i ∈ s then P i i - 2*W i else 0) =
      (∑ i ∈ s, P i i) - 2 * (∑ i ∈ s, W i) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i hi => if_pos hi
  have hw : (∑ i ∈ s, W i) =
      (2*(∑ i ∈ s, X i)-(∑ i ∈ s, P i i))/22 + (287282/6481 + L*m)/11 := by
    simp only [W, sum_add_distrib, ← sum_div, sum_sub_distrib, ← mul_sum,
      sum_const, nsmul_eq_mul, hs, Nat.cast_ofNat]
    ring
  linarith only [htotal, hP, hJ, hcorr, hw]

end LJ13Plus

namespace LJ13Plus

/- Variation of the angular polynomial between two cosines.
   This estimate is only used on the middle interval. -/
lemma lj_arc_mvt (p q a b y t M : ℝ) (hyt : y ≤ t)
    (hd : ∀ r : ℝ, y ≤ r → r ≤ t →
      p*(3*r) + q*((15*r^2-3)/2) + a*((140*r^3-60*r)/8) +
      b*((315*r^4-210*r^2+15)/8) ≤ M) :
    (p*((3*t^2-1)/2+1/11) + q*((5*t^3-3*t)/2+1/11) +
      a*((35*t^4-30*t^2+3)/8+1/11) + b*((63*t^5-70*t^3+15*t)/8+1/11)) -
    (p*((3*y^2-1)/2+1/11) + q*((5*y^3-3*y)/2+1/11) +
      a*((35*y^4-30*y^2+3)/8+1/11) + b*((63*y^5-70*y^3+15*y)/8+1/11))
      ≤ M*(t-y) := by
  rcases hyt.eq_or_lt with h | h
  · simp [h]
  let F := fun r : ℝ => p*((3*r^2-1)/2+1/11) + q*((5*r^3-3*r)/2+1/11) +
    a*((35*r^4-30*r^2+3)/8+1/11) + b*((63*r^5-70*r^3+15*r)/8+1/11)
  let D := fun r : ℝ => p*(3*r) + q*((15*r^2-3)/2) + a*((140*r^3-60*r)/8) +
    b*((315*r^4-210*r^2+15)/8)
  have hder (r) : HasDerivAt F (D r) r := by
    have hi := hasDerivAt_id' r
    have h₂ := (((((hi.pow 2).const_mul 3).sub_const 1).div_const 2).add_const (1/11)).const_mul p
    have h₃ := (((((hi.pow 3).const_mul 5).sub (hi.const_mul 3)).div_const 2).add_const (1/11)).const_mul q
    have h₄ := ((((((hi.pow 4).const_mul 35).sub ((hi.pow 2).const_mul 30)).add_const 3).div_const 8).add_const (1/11)).const_mul a
    have h₅ := ((((((hi.pow 5).const_mul 63).sub ((hi.pow 3).const_mul 70)).add (hi.const_mul 15)).div_const 8).add_const (1/11)).const_mul b
    convert (((h₂.add h₃).add h₄).add h₅) using 1
    all_goals first | rfl | (simp only [D]; ring)
  obtain ⟨r, hr, heq⟩ := exists_hasDerivAt_eq_slope F D h
    (HasDerivAt.continuousOn fun r _ => hder r) (fun r _ => hder r)
  exact (div_le_iff₀ (sub_pos.mpr h)).mp (heq.ge.trans (hd r hr.1.le hr.2.le))

/- Monotonicity on either side of the potential minimum.
   Here y and z are squared distances divided by the product of
   the two radial distances. -/
lemma lj_low_arc (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (hyz : y ≤ z)
    (h : 2*x ≤ y^3) :
    4*((x/y^3)^2-x/y^3) ≤ 4*((x/z^3)^2-x/z^3) := by
  have he : x/z^3 ≤ x/y^3 := div_le_div_of_nonneg_left hx (by positivity)
    (pow_le_pow_left₀ hy.le hyz 3)
  have hl : x/y^3 ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hv : 0 ≤ 1 - x/y^3 - x/z^3 := by linarith
  linear_combination 4 * (mul_nonneg (sub_nonneg.mpr he) hv)

lemma lj_high_arc (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (hyz : y ≤ z)
    (h : z^3 ≤ 2*x) :
    4*((x/z^3)^2-x/z^3) ≤ 4*((x/y^3)^2-x/y^3) := by
  have hz := hy.trans_le hyz
  have he : x/z^3 ≤ x/y^3 := div_le_div_of_nonneg_left hx (by positivity)
    (pow_le_pow_left₀ hy.le hyz 3)
  have hl : 1/2 ≤ x/z^3 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hv : 0 ≤ x/y^3 + x/z^3 - 1 := by linarith
  linear_combination 4 * (mul_nonneg (sub_nonneg.mpr he) hv)

end LJ13Plus

namespace LJ13Plus

/- Reduce the estimate with unequal radii to scalar bounds at equal
    radii. Here s is the geometric mean of the two weights, d is the
    excess of their arithmetic mean over s, and e is the excess of
    the normalized radial product in the cosine law. -/
set_option maxHeartbeats 1200000 in
lemma lj_arc_control (s t e d R L m Q W : ℝ) (T : ℝ → ℝ)
    (hs : 13/20 ≤ s) (hs' : s ≤ 21/10)
    (ht : -1 ≤ t) (ht' : t ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1/50) (he₀ : s < 1 → e ≤ 3/250)
    (hy : 0 < 2-2*t+2*e) (hd : 9*s*e ≤ d)
    (hq : 0 ≤ Q) (hw : 77/250 ≤ t → t ≤ 273/500 → W ≤ Q)
    (hder : ∀ y : ℝ, 36/125 ≤ y → y ≤ t → t ≤ 273/500 →
      T t - T y ≤ 9*s*W*(t-y))
    (hg : ∀ v : ℝ, -1 ≤ v → v ≤ 273/500 →
      0 ≤ 4*(((12128/19443)*s/(2-2*v)^3)^2 - (12128/19443)*s/(2-2*v)^3) +
        R - L*((if (26/125 : ℝ) ≤ v then 1 else 0) - m/66) - T v)
    (htail : 273/500 ≤ t →
      0 ≤ 4*(((12128/19443)*s/(2-2*t+2*(3/250))^3)^2 -
        (12128/19443)*s/(2-2*t+2*(3/250))^3) + R - L*(1-m/66) - T t)
    (htail' : 1 ≤ s → 273/500 ≤ t →
      0 ≤ 4*(((12128/19443)*s/(2-2*t+2*(1/50))^3)^2 -
        (12128/19443)*s/(2-2*t+2*(1/50))^3) + R - L*(1-m/66) - T t) :
    0 ≤ 4*(((12128/19443)*s/(2-2*t+2*e)^3)^2 - (12128/19443)*s/(2-2*t+2*e)^3)
      + R - L*((if (26/125 : ℝ) ≤ t then 1 else 0) - m/66) - T t + Q*d := by
  have hp : 0 ≤ s := by linarith
  have hx : 0 ≤ (12128/19443)*s := by positivity
  have hqd := mul_nonneg hq (le_trans (show 0 ≤ 9*s*e by positivity) hd)
  rcases le_total t (77/250) with h₁ | h₁
  · have hc : (173/125 : ℝ)^3 ≤ (2-2*t)^3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h := lj_low_arc _ (2-2*t) (2-2*t+2*e) hx (by linarith) (by linarith)
      (by linarith only [hc, hs'])
    linarith only [h, hg t ht (by linarith), hqd]
  rw [if_pos (show (26/125 : ℝ) ≤ t by linarith)]
  rcases le_total t (273/500) with h₂ | h₂
  · have hg' := hg (t-e) (by linarith) (by linarith)
    rw [if_pos (show (26/125 : ℝ) ≤ t-e by linarith),
      show 2-2*(t-e) = 2-2*t+2*e by ring] at hg'
    have hΔ := hder (t-e) (by linarith) (by linarith) h₂
    have hwn := mul_le_mul_of_nonneg_right (hw h₁ h₂) (show 0 ≤ 9*s*e by positivity)
    linarith only [hg', hΔ, hwn, mul_le_mul_of_nonneg_left hd hq]
  rcases lt_or_ge s 1 with h₃ | h₃
  · have hb := he₀ h₃
    have hc : (2-2*t+2*(3/250))^3 ≤ (233/250 : ℝ)^3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have h := lj_high_arc _ _ (2-2*t+2*(3/250)) hx hy (by linarith)
      (by linarith only [hc, hs])
    linarith only [h, htail h₂, hqd]
  · have hc : (2-2*t+2*(1/50))^3 ≤ (237/250 : ℝ)^3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have h := lj_high_arc _ _ (2-2*t+2*(1/50)) hx hy (by linarith)
      (by linarith only [hc, h₃])
    linarith only [h, htail' h₃ h₂, hqd]

end LJ13Plus

namespace LJ13Plus

/- Leave the radial mean s and the excess (w+v)/2 - s explicit.
   All four harmonics share this identity. It is polynomial in the
   radial weights and uses w*v = s*s. -/
set_option maxHeartbeats 4000000 in
lemma lj_radial_identity (L c2 c3 c4 c5 A2 A3 A4 A5 C2 C3 C4 C5 m w v s t Y : ℝ)
    (hwv : w*v = s^2) :
    let p := fun w v t : ℝ =>
      (c2 + A2*(w+v-2) + C2*(w-1)*(v-1))*((3*t^2-1)/2) +
      (c3 + A3*(w+v-2) + C3*(w-1)*(v-1))*((5*t^3-3*t)/2) +
      (c4 + A4*(w+v-2) + C4*(w-1)*(v-1))*((35*t^4-30*t^2+3)/8) +
      (c5 + A5*(w+v-2) + C5*(w-1)*(v-1))*((63*t^5-70*t^3+15*t)/8)
    Y + (4*(((12128/19443)*w)^2 - (12128/19443)*w) + 4*(((12128/19443)*v)^2 - (12128/19443)*v))/11 + (287282/6481)/66 -
      L*((if (26/125 : ℝ) ≤ t then (1 : ℝ) else 0) - m/66) - (p w v t + (p w w 1 + p v v 1)/22) =
    Y + (2*(4*(((12128/19443)*s)^2 - (12128/19443)*s))/11 + (287282/6481)/66) - L*((if (26/125 : ℝ) ≤ t then (1 : ℝ) else 0) - m/66) -
      ((c2 + 2*(s-1)*A2 + (s-1)^2*C2)*((3*t^2-1)/2+1/11) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((5*t^3-3*t)/2+1/11) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((63*t^5-70*t^3+15*t)/8+1/11)) +
      (2*s*((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11) - 8*(12128/19443)/11 -
      2*((A2-C2)*((3*t^2-1)/2+1/11) +
      (A3-C3)*((5*t^3-3*t)/2+1/11) +
      (A4-C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (A5-C5)*((63*t^5-70*t^3+15*t)/8+1/11)))*((w+v)/2-s) +
      ((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11)*((w+v)/2-s)^2 := by
  intro p
  have hone (a : ℝ) : p a a 1 = ((c2 + A2*(a+a-2) + C2*(a-1)*(a-1))+(c3 + A3*(a+a-2) + C3*(a-1)*(a-1))+(c4 + A4*(a+a-2) + C4*(a-1)*(a-1))+(c5 + A5*(a+a-2) + C5*(a-1)*(a-1))) := by
    dsimp only [p]
    ring
  rw [hone, hone]
  dsimp only [p]
  generalize (3*t^2-1)/2 = p2
  generalize (5*t^3-3*t)/2 = p3
  generalize (35*t^4-30*t^2+3)/8 = p4
  generalize (63*t^5-70*t^3+15*t)/8 = p5
  linear_combination -(((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11)/2 + C2*p2 + C3*p3 + C4*p4 + C5*p5)*hwv

end LJ13Plus

namespace LJ13Plus

/- The angular close-pair count is integral. Its two possible ranges have
   different scalar supports. The terms of degrees two through five have
   positive semidefinite coefficient matrices in the radial weights 1 and w-1.
   All scalar signs reduce to univariate polynomials in the cosine t.

   Each interval certificate is a sum of squares with endpoint factors,
   plus nonnegative monomials. For the algebraic branch the residual is
   affine in r = sqrt 5. Bounds at two rational endpoints are interpolated
   exactly. The only use of r^2 = 5 is in factoring the discriminants.

   After clearing a sixth power, the equal-radius estimate is quadratic in s.
   The first lemma below on quadratics uses its discriminant. The second
   uses a square and an affine remainder on a ray, for the derivative and
   the two short-distance estimates. -/

lemma lj_u_root : ∃ r : ℝ, 0 ≤ r-2236067977499789/1000000000000000 ∧ 0 ≤ 223606797749979/100000000000000-r ∧ r^2 = 5 := by
  refine ⟨Real.sqrt 5, sub_nonneg.mpr ?_, sub_nonneg.mpr ?_, Real.sq_sqrt (by norm_num)⟩
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · exact Real.sqrt_le_iff.mpr (by norm_num)

lemma lj_u_quad {s y a b c : ℝ} (ha : 0 < a) (hd : 0 ≤ 4*a*c - b^2) :
    0 ≤ a*s^2 + b*y^3*s + c*y^6 := by
  apply (mul_nonneg_iff_of_pos_left (show 0 < 4*a by positivity)).mp
  have hx : 0 ≤ y^6 := by positivity
  convert add_nonneg (sq_nonneg (2*a*s+b*y^3)) (mul_nonneg hx hd) using 1
  ring

lemma lj_u_taylor (d : ℝ) {a b c s x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : x ≤ s) :
    0 ≤ a + b*(s-x) + c*(s-x-d)^2/2 := by
  have hi := sub_nonneg.mpr hs
  positivity

lemma lj_u_clear (s z v w : ℝ) (hz : 0 < z)
    (hp : 0 ≤ 4*((12128/19443)^2*s^2 - (12128/19443)*s*z^3) +
      z^6*(2*(4*(((12128/19443)*s)^2 - (12128/19443)*s))/11 + (287282/6481)/66 - v - w)) :
    0 ≤ 4*(((12128/19443)*s/z^3)^2 - (12128/19443)*s/z^3) + 2*(4*(((12128/19443)*s)^2 - (12128/19443)*s))/11 + (287282/6481)/66 - v - w := by
  apply (mul_nonneg_iff_of_pos_left (pow_pos hz 6)).mp
  convert! hp using 1
  field_simp
  ring

/- The branch with at most 29 close angular pairs. -/
set_option maxHeartbeats 4000000 in
lemma lj_u29_f
    (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 1) :
    0 ≤ (36847302433567164*t^5 + 37444809106501335*t^4 - 36482799618997380*t^3 - 26389386678273894*t^2 +
        6097978728441072*t + 6326932057580887)/16633330956000000 := by
  have htl : 0 ≤ 1+t := by linarith
  have htu : 0 ≤ 1-t := by linarith
  have hw : 0 ≤
      (1-t)*((1135*t^2 + 104*t - 460)/1000)^2 +
      (1+t)*((936*t^2 - 308*t - 205)/500)^2 +
      (78695185255 + 11177598402432*(1+t) + 11651648334678*t^2 + 15485631120036*t^2*(1-t) +
        1268291485395*t^4 + 14803664550840*t^4*(1-t))/16633330956000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u29_fmiddle
    (t : ℝ) (hl : 3/10 ≤ t) (hu : t ≤ 273/500) :
    0 ≤ (36847302433567164*t^5 + 37444809106501335*t^4 - 36482799618997380*t^3 - 26389386678273894*t^2 +
        6097978728441072*t + 5378832193088887)/16633330956000000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      (273/500-t)*((1411120659*t^2 - 1186684370*t + 239182270)/10000000)^2 +
      (t-3/10)*((1411199147*t^2 - 1360073253*t + 322507503)/10000000)^2 +
      (18011956881158687304000*t^5 + 22106504653365734311743*t^4 + 19832840257087509416820*t^3 +
        22989762086616787014630*t^2 + 19535428185938555734800*t +
        20996131479686405031350)/207916636950000000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u29_derivative0
    (t : ℝ) (hl : 36/125 ≤ t) (hu : t ≤ 273/500) :
    0 ≤ (-1057370895*t^4 - 1530433940*t^3 - 195187950*t^2 + 402335868*t + 183021381)/160000000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      ((92162003*t^2 - 81276849*t + 16984735)/1000000)^2 +
      (t-36/125)*(273/500-t)*((42746861 - 92197854*t)/1000000)^2 +
      (57321222312500*t^4 + 60023767028500*t^3 + 70287285620148*t^2 + 58997377723011*t +
        62952161501288)/62500000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u29_derivative1
    (t : ℝ) (hl : 36/125 ≤ t) (hu : t ≤ 273/500) :
    0 ≤ (14709457522637955*t^4 + 13358394424073160*t^3 - 8383517607333990*t^2 - 5967018969380832*t +
        12217774524130267)/1848147884000000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      ((228472*t^2 - 191399*t + 38205)/1000)^2 +
      (t-36/125)*(273/500-t)*((96159 - 228457*t)/1000)^2 +
      (31912063364287734375*t^4 + 23974287954588244625*t^3 + 29700882565649530312*t^2 +
        29845506825557685537*t + 28611817265505226003)/28877310687500000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u29_derivative2
    (t : ℝ) (hl : 36/125 ≤ t) (hu : t ≤ 273/500) :
    0 ≤ (-443174311658925*t^4 - 252595612045700*t^3 + 290570430692190*t^2 - 7900832204100*t +
        1649684865427559)/92407394200000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      ((484510*t^2 - 404473*t + 80374)/1000)^2 +
      (t-36/125)*(273/500-t)*((202421 - 484516*t)/1000)^2 +
      (29405216804178187500*t^4 + 27937022020039726000*t^3 + 28328783152965442928*t^2 +
        29734133327483247289*t + 28676882666050893608)/28877310687500000000 := by positivity
  convert hw using 1
  ring

/- Leading coefficients and negated discriminants on the two angular intervals. -/
set_option maxHeartbeats 4000000 in
lemma lj_u29_quadratic0
    (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 26/125) :
    0 < (-797713760986065*t^11 + 4217942438813565*t^10 - 7683954360097455*t^9 + 2163351815801055*t^8 +
        12508938528815718*t^7 - 20076482242054270*t^6 + 10423995029159442*t^5 + 5435661217224990*t^4 -
        12491656359559045*t^3 + 9195929238118737*t^2 - 3438983964462195*t +
        583421724825523)/25989579618750 := by
  have htl : 0 ≤ 1+t := by linarith
  have htu : 0 ≤ 1-t := by linarith
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 <
      (26/125-t)*((-298844024*t^5 - 601389444*t^4 - 349090022*t^3 - 34572346*t^2 + 11516721*t +
        496111)/100000)^2 +
      (1+t)*((-298843511*t^5 - 420891589*t^4 - 111827539*t^3 + 27113686*t^2 + 4475766*t -
        404090)/100000)^2 +
      (5197674733133142375413 + 229898116889811393*(1-t) + 5197906103065372298045*t^2 +
        2355396250600602499*t^2*(1+t) + 5161451424287196854592*t^4 + 26213447575160010672*t^4*(1-t) +
        4148120196987782007148*t^6 + 763049964222760050441*t^6*(1-t) + 3841308030068149677894*t^8 +
        559829023129806958143*t^8*(1-t) + 4607047546766844761736*t^10 +
        167525994759326094375*t^10*(1-t))/5197915923750000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u29_discriminant0
    (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 26/125) :
    0 ≤ (718110194858997913465416*t^16 + 272105940623671657978805484*t^15 -
        429030761716509376009394655*t^14 - 1521029611095461562471116202*t^13 +
        2585817682260929527247299683*t^12 + 3500694270049345883949478320*t^11 -
        6766758118740943104951738615*t^10 - 4001147117969542724776080702*t^9 +
        9477464569678875844744462995*t^8 + 2242661474564885601910055196*t^7 -
        7399998708081959446755515301*t^6 - 643087623023641786807182630*t^5 +
        2950175397503548303573981377*t^4 + 110721800789573543551666952*t^3 -
        509545844132849830646848389*t^2 - 29633535998802099101553330*t +
        22479170250777880090214401)/6737538620364750000000000 := by
  have htl : 0 ≤ 1+t := by linarith
  have htu : 0 ≤ 1-t := by linarith
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      ((4498521126926*t^8 + 15085812943983*t^7 + 18590784332656*t^6 + 9560768577774*t^5 +
        1075180536700*t^4 - 621966779094*t^3 - 130750278705*t^2 + 10618472462*t +
        1564042630)/1000000000)^2 +
      (1+t)*(26/125-t)*((-4498521115090*t^7 - 13304394133228*t^6 - 14142832542348*t^5 - 6062060154968*t^4 -
        496841231120*t^3 + 272401255901*t^2 + 39770682059*t - 2068627306)/1000000000)^2 +
      (336847040459244841003341765824 + 30996501796424855779112652*(1-t) +
        335573097238501149397183301969*t^2 + 1224154394189300104335807457*t^2*(1+t) +
        331624883924048034993000696219*t^4 + 8950332188631590470746837321*t^4*(1-t) +
        204705399123529417166062224819*t^6 + 81805219449179305602172330224*t^6*(1-t) +
        266069824518219909912835099314*t^8 + 6734357142488769104654260074*t^8*(1-t) +
        299916752177661660048051889440*t^10 + 109425164044933673189922271140*t^10*(1+t) +
        394313722995475500024407751756*t^12 + 5793928827721218706925821176*t^12*(1-t) +
        230716897571307683172950679465*t^14 + 53622962196672246943444763400*t^14*(1-t) +
        318249386803950179423001552000*t^16)/3368769310182375000000000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u29_quadratic1
    (t : ℝ) (hl : 26/125 ≤ t) (hu : t ≤ 273/500) :
    0 < (-797713760986065*t^11 + 4217942438813565*t^10 - 7683954360097455*t^9 + 2163351815801055*t^8 +
        12508938528815718*t^7 - 20076482242054270*t^6 + 10423995029159442*t^5 + 5435661217224990*t^4 -
        12491656359559045*t^3 + 9195929238118737*t^2 - 3438983964462195*t +
        583421724825523)/25989579618750 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 <
      (273/500-t)*((-66643718830735*t^5 + 122027537817056*t^4 - 87276645441742*t^3 + 30430725947222*t^2 -
        5165938772611*t + 341324464944)/100000000)^2 +
      (t-26/125)*((-66643718828424*t^5 + 133290326292383*t^4 - 104604933699727*t^3 + 40192373850645*t^2 -
        7546859765587*t + 553007866383)/100000000)^2 +
      (2268928620411015003461905500*t^11 + 1720429687050790839684731181*t^10 +
        2459020547256128083822172436*t^9 + 1712584709068470373716347988*t^8 +
        2196569719731806942459902416*t^7 + 2188499563895222590455685294*t^6 +
        2065274772417817854296376684*t^5 + 1961481607998000545267902464*t^4 +
        2174340742677201318330055588*t^3 + 2047004651211988311435307605*t^2 +
        2084319047304519540008060244*t +
        2078845239550033067698043192)/20791663695000000000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u29_discriminant1
    (t : ℝ) (hl : 26/125 ≤ t) (hu : t ≤ 273/500) :
    0 ≤ (718110194858997913465416*t^16 + 272105940623671657978805484*t^15 -
        429030761716509376009394655*t^14 - 1521029611095461562471116202*t^13 +
        2585817682260929527247299683*t^12 + 3250300831768152606221035920*t^11 -
        5442793106001066735338896215*t^10 - 6413054553842619026202377502*t^9 +
        10156516537769158623027015795*t^8 + 6169077540907476540571648476*t^7 -
        13701782208676609521823174501*t^6 + 2628887969764076515699857690*t^5 +
        4656368731601588595521691777*t^4 - 3810269585683151793474276248*t^3 +
        2376953615619265519717375131*t^2 - 1109092185416058743842720530*t +
        205608732246084654879760481)/6737538620364750000000000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      ((13900961186271170483638*t^8 - 43606928000232607916281*t^7 + 59086632124374967874850*t^6 -
        45129265848797179818061*t^5 + 21232218314890599068779*t^4 - 6295230252386296329781*t^3 +
        1147702900233338634172*t^2 - 117539739631394941079*t + 5173719286279682699)/100000000000000)^2 +
      (t-26/125)*(273/500-t)*((-13900961186271170445305*t^7 + 38366265633008391305179*t^6 -
        44821062656951326922801*t^5 + 28704775404563488704853*t^4 - 10873662685885516625404*t^3 +
        2434015739000219256593*t^2 - 297820530355420318395*t + 15352350251647918358)/100000000000000)^2 +
      (174392181346725094882439560046431517437500*t^16 + 142455608846005872649518639346624049615625*t^15 +
        226972607474004267886230280621706978896800*t^14 + 69674788800151328169019482740850708956295*t^13 +
        271348203723708733895791249762465783459782*t^12 + 147772644906659818952170764301441257526959*t^11 +
        68305038835025687212000337767097008761030*t^10 + 326216444544174534058690771249034703760749*t^9 +
        64515899644670016912975222554576296344402*t^8 + 159856052521493868173154422639703406471500*t^7 +
        246772754107022280873777838493743834406846*t^6 + 96394076385048447880943985243043338175665*t^5 +
        204021730634053589642387941209955892585724*t^4 + 157736783981727516530141051750992559181337*t^3 +
        170395537718313395211361846132226829264966*t^2 + 168238240083379745164648055962316014708260*t +
        168447256112862402370060841276061321765548)/16843846550911875000000000000000000000000000000 := by positivity
  convert hw using 1
  ring

/- Near the singularity we allow a shift of 3/250, or of 1/50 when s ≥ 1. -/
set_option maxHeartbeats 4000000 in
lemma lj_u29_tail2
    (t : ℝ) (hl : 273/500 ≤ t) (hu : t ≤ 1) :
    0 ≤ (-194754336178238525390625000000*t^11 + 1043793415430801191406250000000*t^10 -
        1936507296539249243261718750000*t^9 + 604500064973742416505468750000*t^8 +
        3089979765307450834498814062500*t^7 - 5086422545111276589732730870000*t^6 +
        2718410427800175254924257991115*t^5 + 1312166366442429048736501000575*t^4 -
        3159744613587832464507029202970*t^3 + 2357940109536814507591318513950*t^2 -
        891758376790884337298395225053*t +
        152272337465945381040565102267)/3172556105804443359375000000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      (1-t)*((-12714699987706*t^5 + 47867829273129*t^4 - 71357087188844*t^3 + 52640251977599*t^2 -
        19215216575207*t + 2776576679077)/100000000)^2 +
      (t-273/500)*((-12714699963527*t^5 + 50754066150718*t^4 - 80319611254535*t^3 + 62964707457383*t^2 -
        24442291783939*t + 3757624136321)/100000000)^2 +
      (1280586402935891294457647812500*t^11 + 1380032549054647213591622851875*t^10 +
        1186185467416806952045618635000*t^9 + 1310258527011823801554972348750*t^8 +
        1452031910002203086350627391250*t^7 + 1060532212000987567878849288125*t^6 +
        1568150791347428182805683884540*t^5 + 1026128555973657311521323120825*t^4 +
        1507352039213020637756517904880*t^3 + 1200511086499930482650237469825*t^2 +
        1325324189236004549270091316662*t +
        1296653930659357267478775840007)/12994789809375000000000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u29_tail0
    (t : ℝ) (hl : 273/500 ≤ t) (hu : t ≤ 1) :
    0 ≤ (-162551318577957652587890625000000*t^11 + 692812969946776841367187500000000*t^10 -
        760908406731266476664355468750000*t^9 - 690860482653678081554327343750000*t^8 +
        1930880621723535533474607989062500*t^7 - 715919892931727936730130053035000*t^6 -
        1170750078600523055969306464505805*t^5 + 1397289501377843080553033167740225*t^4 -
        831224089703638771001575189599810*t^3 + 507378275983536443880297693268050*t^2 -
        242131785855000850429111339480269*t +
        47244194932249454133243946225741)/1922761276245117187500000000000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      (1-t)*((-34000209518332*t^5 + 123673078956464*t^4 - 177907495798824*t^3 + 126530743074331*t^2 -
        44503377969477*t + 6195006548442)/1000000000)^2 +
      (t-273/500)*((-34000208275081*t^5 + 131391126701580*t^4 - 200891235691525*t^3 + 151857394835601*t^2 -
        56742152642029*t + 8383884939348)/1000000000)^2 +
      (1009638147154774301562726562500*t^11 + 859207181978017517776651546875*t^10 +
        1274397401651084600883427500000*t^9 + 561520323204559138318352343750*t^8 +
        1417490153119702133829164718750*t^7 + 629684198365147054584006970625*t^6 +
        1311912734714448220410399684090*t^5 + 627020471022470820470064698325*t^4 +
        1288639580637362041462815178530*t^3 + 825245259758852529214199850975*t^2 +
        1029538192754841127534760227272*t +
        979151685837037545633366579392)/984453773437500000000000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u29_tail1
    (t : ℝ) (hl : 273/500 ≤ t) (hu : t ≤ 1) :
    0 ≤ (10513856010725694580078125000000*t^11 - 51795164885081190439453125000000*t^10 +
        78428461671448934883105468750000*t^9 + 16577484531708487438940625000000*t^8 -
        169238312566520378238006520312500*t^7 + 153088312407649378147621648797500*t^6 +
        19921190651147303706365387142405*t^5 - 107579968253395965269455169439750*t^4 +
        59097035823399935293250603769990*t^3 - 8493164975021989636408554742860*t^2 +
        371569088230329676707941098761*t -
        664170820631589098046165534874)/105751870193481445312500000000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      (1-t)*((-774320199280780*t^5 + 2844516048773328*t^4 - 4133107509159124*t^3 + 2969048494143877*t^2 -
        1054560137752925*t + 148193721295617)/10000000000)^2 +
      (t-273/500)*((-774320205700601*t^5 + 3020286737090374*t^4 - 4662891867177179*t^3 +
        3560135419360062*t^2 - 1343786825350622*t + 200554997615817)/10000000000)^2 +
      (183774951539289230272283587500*t^11 + 121113015198543439823594001225*t^10 +
        275192880060952962267207638700*t^9 + 91787787957293775398071186650*t^8 +
        148882033206610381921230447900*t^7 + 296509081139024468677927869725*t^6 +
        22906243720576348786617875670*t^5 + 299167266698482571808963957600*t^4 +
        91947043857941648689922481510*t^3 + 209969436782308986139838864460*t^2 +
        163546681494916887212500158924*t +
        174370236174966446288194055909)/1732638641250000000000000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u29_wide0
    (t : ℝ) (hl : 273/500 ≤ t) (hu : t ≤ 1) :
    0 ≤ (-427960661489599218750000000*t^11 + 1683125005141015734375000000*t^10 -
        1403552153862230160937500000*t^9 - 2392670133852878146781250000*t^8 +
        4107647452117983623499375000*t^7 + 393603710879253379643492500*t^6 -
        4168851209023881451850024850*t^5 + 3274700564055001042113136785*t^4 -
        2361399357860260743075125100*t^3 + 2269978618227678069093532638*t^2 -
        1175617572122412357181737930*t + 213634848821447014375033321)/8121743630859375000000000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      (1-t)*((-68643024362426*t^5 + 253483621675161*t^4 - 370414503028767*t^3 + 267736060060860*t^2 -
        95729258696557*t + 13548145366527)/1000000000)^2 +
      (t-273/500)*((-68643023978533*t^5 + 269065588410361*t^4 - 417678979205803*t^3 + 320849960784744*t^2 -
        121930433587178*t + 18335108967217)/1000000000)^2 +
      (20693850884525481713508496500*t^11 + 21049923806082185046900834483*t^10 +
        20950957120223771004275031978*t^9 + 19154114799479009290777013793*t^8 +
        24155497869235243288579879110*t^7 + 16897647456658846557550504075*t^6 +
        23576454851377636133398653606*t^5 + 19698094366174134588349624266*t^4 +
        20868339959089517869146976098*t^3 + 20915101244062708589062994760*t^2 +
        20742331031805557338895619756*t +
        20797650965272357075334444983)/2079166369500000000000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u29_wide1
    (t : ℝ) (hl : 273/500 ≤ t) (hu : t ≤ 1) :
    0 ≤ (326453550216341625000000000*t^11 - 1590426874754560198125000000*t^10 +
        2303290761678284115375000000*t^9 + 828331686174315089621250000*t^8 -
        5362449108442464416637600000*t^7 + 4024302948079742759445253300*t^6 +
        1821054208619178439199679564*t^5 - 3721314880333176927751023165*t^4 +
        1078805502583683416113358220*t^3 + 625464072308213122604296806*t^2 -
        358923486193670809127937168*t + 38051379610807371112286539)/4060871815429687500000000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      (1-t)*((-1046332081150*t^5 + 3902962935054*t^4 - 5762414288302*t^3 + 4208815711368*t^2 -
        1520748951642*t + 217486814705)/10000000)^2 +
      (t-273/500)*((-1046332084987*t^5 + 4140480318918*t^4 - 6491744149361*t^3 + 5038950460628*t^2 -
        1935706477476*t + 294331407377)/10000000)^2 +
      (98232237452429478211522500*t^11 + 136450924970117393994166215*t^10 +
        32596997052670477221961980*t^9 + 183817867889723240478647430*t^8 + 36529431040903721021984520*t^7 +
        180188930698043724985864255*t^6 + 45092091909804695656039134*t^5 + 81018449516250459884396340*t^4 +
        187026250467047256323877570*t^3 + 39241457226368363458451016*t^2 + 126332308507073617827978552*t +
        100972884069295679436713299)/1039583184750000000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u29_wide2
    (t : ℝ) (hl : 273/500 ≤ t) (hu : t ≤ 1) :
    0 ≤ (-12464277515407265625000000*t^11 + 67401063908310825000000000*t^10 -
        126549501312541740468750000*t^9 + 42044712834003999693750000*t^8 +
        199231910085960182097562500*t^7 - 333562287554123266855243000*t^6 +
        181636237486833205917354435*t^5 + 83225362484751725446016175*t^4 -
        207002337537434333503929930*t^3 + 155874134573105626306776150*t^2 - 59389316410324559612095557*t +
        10186319356697528232744923)/203043590771484375000000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      (1-t)*((-1273512236714*t^5 + 4794855110205*t^4 - 7148341984099*t^3 + 5273805482378*t^2 -
        1925265142831*t + 278224152129)/10000000)^2 +
      (t-273/500)*((-1273512234300*t^5 + 5083942385865*t^4 - 8046121039901*t^3 + 6308117928690*t^2 -
        2448976619277*t + 376529053165)/10000000)^2 +
      (20369744758928981906622000*t^11 + 21363046415959609619478000*t^10 + 23737123066104242224551000*t^9 +
        10534821909324888987773775*t^8 + 33462585752767658270319690*t^7 + 18121981253726505794066147*t^6 +
        9577753914362481507844710*t^5 + 34724751702235250326535088*t^4 + 14316752678944375487254950*t^3 +
        21296963438029843305367563*t^2 + 21335751076564158828865362*t +
        20658682575579755979643727)/207916636950000000000000000 := by positivity
  convert hw using 1
  ring

/- Assemble the quadratic bounds and then the complete scalar certificate. -/
set_option maxHeartbeats 8000000 in
lemma lj_u29_bound0
    (s t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 26/125) :
    0 ≤ (-797713760986065*t^11 + 4217942438813565*t^10 - 7683954360097455*t^9 + 2163351815801055*t^8 +
        12508938528815718*t^7 - 20076482242054270*t^6 + 10423995029159442*t^5 + 5435661217224990*t^4 -
        12491656359559045*t^3 + 9195929238118737*t^2 - 3438983964462195*t +
        583421724825523)/25989579618750*s^2 +
      (-1895144907348*t^8 + 3759558617199*t^7 + 1968591248151*t^6 - 8154407090709*t^5 + 3169627588347*t^4 +
        3369137804173*t^3 - 2996650313211*t^2 + 1012113763545*t - 499642710147)/106936500000*(2-2*t)^3*s +
      (-1459476623682*t^5 - 2116039144065*t^4 + 454903593540*t^3 + 1310373778494*t^2 + 352547825454*t +
        159850587079)/570328000000*(2-2*t)^6 := by
  apply lj_u_quad
  · exact lj_u29_quadratic0 t hl hu
  · convert lj_u29_discriminant0 t hl hu using 1
    ring

set_option maxHeartbeats 8000000 in
lemma lj_u29_bound1
    (s t : ℝ) (hl : 26/125 ≤ t) (hu : t ≤ 273/500) :
    0 ≤ (-797713760986065*t^11 + 4217942438813565*t^10 - 7683954360097455*t^9 + 2163351815801055*t^8 +
        12508938528815718*t^7 - 20076482242054270*t^6 + 10423995029159442*t^5 + 5435661217224990*t^4 -
        12491656359559045*t^3 + 9195929238118737*t^2 - 3438983964462195*t +
        583421724825523)/25989579618750*s^2 +
      (-1895144907348*t^8 + 3759558617199*t^7 + 1968591248151*t^6 - 8154407090709*t^5 + 3169627588347*t^4 +
        3369137804173*t^3 - 2996650313211*t^2 + 1012113763545*t - 499642710147)/106936500000*(2-2*t)^3*s +
      (-1459476623682*t^5 - 2116039144065*t^4 + 454903593540*t^3 + 1310373778494*t^2 + 352547825454*t +
        332489443007)/570328000000*(2-2*t)^6 := by
  apply lj_u_quad
  · exact lj_u29_quadratic1 t hl hu
  · convert lj_u29_discriminant1 t hl hu using 1
    ring

set_option maxHeartbeats 16000000 in
lemma lj_cert_29 :
    ∃ L c2 c3 c4 c5 A2 A3 A4 A5 C2 C3 C4 C5 F0 : ℝ,
    L ≤ 0 ∧
    0 < c2 ∧
    A2^2 ≤ c2*C2 ∧
    0 < c3 ∧
    A3^2 ≤ c3*C3 ∧
    0 < c4 ∧
    A4^2 ≤ c4*C4 ∧
    0 < c5 ∧
    A5^2 ≤ c5*C5 ∧
    0 ≤ ((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11) ∧
    0 ≤ F0 ∧
    (∀ t : ℝ, -1 ≤ t → t ≤ 1 →
      0 ≤ 2*(13/20)*((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11) - 8*(12128/19443)/11 -
      2*((A2-C2)*((3*t^2-1)/2+1/11) +
      (A3-C3)*((5*t^3-3*t)/2+1/11) +
      (A4-C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (A5-C5)*((63*t^5-70*t^3+15*t)/8+1/11))) ∧
    (∀ t : ℝ, 3/10 ≤ t → t ≤ 273/500 →
      F0 ≤ 2*(13/20)*((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11) - 8*(12128/19443)/11 -
      2*((A2-C2)*((3*t^2-1)/2+1/11) +
      (A3-C3)*((5*t^3-3*t)/2+1/11) +
      (A4-C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (A5-C5)*((63*t^5-70*t^3+15*t)/8+1/11))) ∧
    (∀ s t : ℝ, 13/20 ≤ s → 36/125 ≤ t → t ≤ 273/500 →
      (c2 + 2*(s-1)*A2 + (s-1)^2*C2)*(3*t) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((15*t^2-3)/2) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((140*t^3-60*t)/8) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((315*t^4-210*t^2+15)/8) ≤
      9*s*(F0 + 2*((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11)*(s-13/20))) ∧
    (∀ s t : ℝ, -1 ≤ t → t ≤ 273/500 →
      0 ≤ 4*(((12128/19443)*s/(2-2*t)^3)^2 - (12128/19443)*s/(2-2*t)^3) + 2*(4*(((12128/19443)*s)^2 - (12128/19443)*s))/11 + (287282/6481)/66 -
      L*((if (26/125 : ℝ) ≤ t then (1 : ℝ) else 0) - 29/66) -
      ((c2 + 2*(s-1)*A2 + (s-1)^2*C2)*((3*t^2-1)/2+1/11) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((5*t^3-3*t)/2+1/11) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((63*t^5-70*t^3+15*t)/8+1/11))) ∧
    (∀ s t : ℝ, 13/20 ≤ s → 273/500 ≤ t → t ≤ 1 →
      0 ≤ 4*(((12128/19443)*s/(2-2*t+2*(3/250))^3)^2 - (12128/19443)*s/(2-2*t+2*(3/250))^3) + 2*(4*(((12128/19443)*s)^2 - (12128/19443)*s))/11 + (287282/6481)/66 -
      L*(1 - 29/66) -
      ((c2 + 2*(s-1)*A2 + (s-1)^2*C2)*((3*t^2-1)/2+1/11) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((5*t^3-3*t)/2+1/11) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((63*t^5-70*t^3+15*t)/8+1/11))) ∧
    (∀ s t : ℝ, 1 ≤ s → 273/500 ≤ t → t ≤ 1 →
      0 ≤ 4*(((12128/19443)*s/(2-2*t+2*(1/50))^3)^2 - (12128/19443)*s/(2-2*t+2*(1/50))^3) + 2*(4*(((12128/19443)*s)^2 - (12128/19443)*s))/11 + (287282/6481)/66 -
      L*(1 - 29/66) -
      ((c2 + 2*(s-1)*A2 + (s-1)^2*C2)*((3*t^2-1)/2+1/11) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((5*t^3-3*t)/2+1/11) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((63*t^5-70*t^3+15*t)/8+1/11))) := by
  refine ⟨-302701/1000000,
    569199/1000000, 71459/100000, 411591/1000000, 2091/20000,
    23787/250000, -50091/1000000, -179179/1000000, -9969/125000,
    419/2000, 11/3125, 781/10000, 609/10000, 57/1000,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t hl hu
    convert lj_u29_f t hl hu using 1
    ring
  · intro t hl hu
    apply sub_nonneg.mp
    convert lj_u29_fmiddle t hl hu using 1
    ring
  · intro s t hs hl hu
    apply sub_nonneg.mp
    convert lj_u_taylor 0
      (lj_u29_derivative0 t hl hu)
      (lj_u29_derivative1 t hl hu)
      (lj_u29_derivative2 t hl hu) hs using 1
    ring
  · intro s t hl hu
    have hy : 0 < 2-2*t := by linarith
    by_cases hj : (26/125 : ℝ) ≤ t
    · rw [if_pos hj]
      apply lj_u_clear s (2-2*t) _ _ hy
      convert lj_u29_bound1 s t hj hu using 1
      ring
    · rw [if_neg hj]
      apply lj_u_clear s (2-2*t) _ _ hy
      convert lj_u29_bound0 s t hl (le_of_not_ge hj) using 1
      ring
  · intro s t hs hl hu
    have hy : 0 < 2-2*t+2*(3/250) := by linarith
    apply lj_u_clear s (2-2*t+2*(3/250)) _ _ hy
    convert lj_u_taylor (1/25)
      (lj_u29_tail0 t hl hu)
      (lj_u29_tail1 t hl hu)
      (lj_u29_tail2 t hl hu) hs using 1
    ring
  · intro s t hs hl hu
    have hy : 0 < 2-2*t+2*(1/50) := by linarith
    apply lj_u_clear s (2-2*t+2*(1/50)) _ _ hy
    convert lj_u_taylor 0
      (lj_u29_wide0 t hl hu)
      (lj_u29_wide1 t hl hu)
      (lj_u29_wide2 t hl hu) hs using 1
    ring

/- The branch with at least 30 close angular pairs. -/
set_option maxHeartbeats 4000000 in
lemma lj_u30_f
    (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 1) :
    0 ≤ (109592859336345*t^5 + 163006643368800*t^4 - 119432819398750*t^3 - 160813845660600*t^2 +
        24691323352245*t + 45327360888984)/83166654780000 := by
  have htl : 0 ≤ 1+t := by linarith
  have htu : 0 ≤ 1-t := by linarith
  have hw : 0 ≤
      (1-t)*((108969*t^2 + 9077*t - 55592)/100000)^2 +
      (1+t)*((158277*t^2 - 48487*t - 48567)/100000)^2 +
      (3599432883545718 + 394645705557015*(1+t) + 3145500592585516*t^2 + 1079277190680194*t^2*(1-t) +
        4121331894288378*t^4 + 558181320221448*t^4*(1+t))/41583327390000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u30_fmiddle
    (t : ℝ) (hl : 3/10 ≤ t) (hu : t ≤ 273/500) :
    0 ≤ (109592859336345*t^5 + 163006643368800*t^4 - 119432819398750*t^3 - 160813845660600*t^2 +
        24691323352245*t + 34183029148464)/83166654780000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      (273/500-t)*((393430510*t^2 - 330445226*t + 66514083)/2500000)^2 +
      (t-3/10)*((1573763904*t^2 - 1515233579*t + 358738757)/10000000)^2 +
      (8990773197519232944000*t^5 + 14047649555887435831200*t^4 + 7724852676176374799170*t^3 +
        10941867336723041239389*t^2 + 10471492488731011823316*t +
        10370236116328047304161)/103958318475000000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u30_derivative0 (r : ℝ) (hlr : 0 ≤ r-2236067977499789/1000000000000000)
    (hur : 0 ≤ 223606797749979/100000000000000-r)
    (t : ℝ) (hl : 36/125 ≤ t) (hu : t ≤ 273/500) :
    0 ≤ (-5060588453768785*t^4 - 7036307897392920*t^3 - 17979669367230*t^2 + 2011727487867640*t +
        753454431486039 + (-648951927450000*t^3 - 778742312940000*t^2 + 129790385490000*t +
        155748462588000)*r)/403232265600000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      ((13584145*t^2 - 12019054*t + 2519802)/100000)^2 +
      (t-36/125)*(273/500-t)*((6340709 - 13588764*t)/100000)^2 +
      (223606797749979/100000000000000-r)*1000000000000000*(223458664574490880000000*t^4 +
        100261375513358078925975*t^3 + 448575722735901980929410*t^2 + 37083464746550142619925*t +
        232467033576041743269606)/201616132800000000000000000 +
      (r-2236067977499789/1000000000000000)*1000000000000000*(22345866457449088000000*t^4 +
        10026137551303360296225*t^3 + 44857572273551260977294*t^2 + 3708346474661503781267*t +
        23246703357611961750090)/20161613280000000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u30_derivative1
    (t : ℝ) (hl : 36/125 ≤ t) (hu : t ≤ 273/500) :
    0 ≤ (634124951033805*t^4 + 783596221337160*t^3 - 414483036634810*t^2 - 426674588737320*t +
        865402638360101)/110888873040000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      ((64383*t^2 - 53929*t + 10761)/250)^2 +
      (t-36/125)*(273/500-t)*((108349 - 257523*t)/1000)^2 +
      (93828230079101718750*t^4 + 52117667583328573875*t^3 + 128568914415424089706*t^2 +
        67827672493289208819*t + 89413295353639150414)/86631932062500000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u30_derivative2
    (t : ℝ) (hl : 36/125 ≤ t) (hu : t ≤ 273/500) :
    0 ≤ (-2474207979705*t^4 - 2199295981960*t^3 + 1621749768210*t^2 + 55444436520*t +
        35945551548271)/1848147884000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      ((506315*t^2 - 422623*t + 83973)/1000)^2 +
      (t-36/125)*(273/500-t)*((105742 - 253159*t)/500)^2 +
      (12266713394338734375*t^4 + 5225238075747735375*t^3 + 5157849599112625503*t^2 +
        8435313653003217222*t + 7056202639113314107)/7219327671875000000 := by positivity
  convert hw using 1
  ring

/- Leading coefficients and negated discriminants on the two angular intervals. -/
set_option maxHeartbeats 4000000 in
lemma lj_u30_quadratic0
    (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 26/125) :
    0 < (-4453574363469*t^11 + 21773030221404*t^10 - 32247870390945*t^9 - 14096747985210*t^8 +
        102635968663998*t^7 - 125083457534216*t^6 + 18542699821038*t^5 + 138626682341820*t^4 -
        210208336718225*t^3 + 155126946650172*t^2 - 60536313876525*t + 10729959282158)/519791592375 := by
  have htl : 0 ≤ 1+t := by linarith
  have htu : 0 ≤ 1-t := by linarith
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 <
      (26/125-t)*((-349650710*t^5 - 667580158*t^4 - 359680781*t^3 - 27885258*t^2 + 11846214*t +
        408341)/100000)^2 +
      (1+t)*((-349650587*t^5 - 456391996*t^4 - 103869618*t^3 + 30064468*t^2 + 3943478*t -
        402176)/100000)^2 +
      (5197966266675532265369 + 30463683351727497*(1-t) + 5185719228986980540616*t^2 +
        2968427917054486624*t^2*(1+t) + 5143273616907757076718*t^4 + 197807697352364898972*t^4*(1+t) +
        4604845567976400185665*t^6 + 430659584444011635009*t^6*(1-t) + 4658859924642748799964*t^8 +
        475528461300179945460*t^8*(1+t) + 5535774274937133833100*t^10 +
        173641335566535676125*t^10*(1+t))/5197915923750000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u30_discriminant0 (r : ℝ) (hlr : 0 ≤ r-2236067977499789/1000000000000000)
    (hur : 0 ≤ 223606797749979/100000000000000-r)
    (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 26/125) :
    0 ≤ (725029626034408378068000*t^13 - 9330418670492273545577925*t^12 + 54892264238858381029400475*t^11 -
        116650061081677590117450525*t^10 - 18947354565321375340866895*t^9 +
        392064999201919587536663260*t^8 - 367165096154829963958474066*t^7 -
        355812637543231356243469130*t^6 + 754870558945146514983569826*t^5 -
        193573143334985124942104925*t^4 - 407261787240295512528498905*t^3 +
        379758473234191954894079831*t^2 - 155511531872635031322264035*t + 36318998503164161806941014 +
        (4045221650408908276258875*t^12 - 14861167324220326672986885*t^11 -
        8426891992651994969713485*t^10 + 103556895675852636203154705*t^9 -
        114649849177697713648533908*t^8 - 128189409853594896961908370*t^7 +
        325259464128878877145721558*t^6 - 103566205644484877863713470*t^5 -
        220422935681338519259253565*t^4 + 204132276477458104603908103*t^3 -
        34706280617666127359824025*t^2 - 8628241552938205880670403*t -
        2088968327284935748631130)*r)/314395112149804402200000 := by
  have htl : 0 ≤ 1+t := by linarith
  have htu : 0 ≤ 1-t := by linarith
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      (26/125-t)*((14760690809*t^6 + 37609412350*t^5 + 31889370033*t^4 + 8864507123*t^3 - 485279955*t^2 -
        317217061*t + 1883022)/1000000)^2 +
      (1+t)*((14760690887*t^6 + 28693954807*t^5 + 15396277101*t^4 + 302360625*t^3 - 1045237621*t^2 -
        20253892*t + 9946124)/1000000)^2 +
      (223606797749979/100000000000000-r)*1000000000000000*(314385693915115553522223731163795123463 +
        8007699673542355032653158912644967*(1-t) + 314190114143182427637168139800157079008*t^2 +
        388857742413272175682990434150690267*t^2*(1+t) + 302234733645001912310274035007529544385*t^4 +
        9459902467798109898400875142455857830*t^4*(1-t) + 294955246456495801706018090650990085192*t^6 +
        12452442603859204671719550937895666070*t^6*(1+t) + 322505604327711884491595203599322797343*t^8 +
        21632800647103974954096027150905457245*t^8*(1+t) + 312138889933502985305490756162560378070*t^10 +
        3347151863825192061842342950967267265*t^10*(1-t) + 314732570566520340486689000177516277375*t^12 +
        1082133522182352719190433766400000000*t^12*(1+t))/314395112149804402200000000000000000000 +
      (r-2236067977499789/1000000000000000)*1000000000000000*(31438569391510483631234350802216582193 +
        800769968217059658559136479331537*(1-t) + 31419011414294358908007301556819334688*t^2 +
        38885774261740445216044853875459837*t^2*(1+t) + 30223473364467792316894821161040657735*t^4 +
        945990246790167610404536002031957130*t^4*(1-t) + 29495524645694925058000056442509771512*t^6 +
        1245244260373101526186595604093375770*t^6*(1+t) + 32250560432749367774674165324947110873*t^8 +
        2163280064720753184977187978710861195*t^8*(1+t) + 31213888993347969724617388384091767770*t^10 +
        334715186384005322916656327764025415*t^10*(1-t) + 31473257056652438570833940908579253625*t^12 +
        108213352218235271919043376640000000*t^12*(1+t))/31439511214980440220000000000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u30_quadratic1
    (t : ℝ) (hl : 26/125 ≤ t) (hu : t ≤ 273/500) :
    0 < (-4453574363469*t^11 + 21773030221404*t^10 - 32247870390945*t^9 - 14096747985210*t^8 +
        102635968663998*t^7 - 125083457534216*t^6 + 18542699821038*t^5 + 138626682341820*t^4 -
        210208336718225*t^3 + 155126946650172*t^2 - 60536313876525*t + 10729959282158)/519791592375 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 <
      (273/500-t)*((-66141718342039*t^5 + 121063223786236*t^4 - 86552928248055*t^3 + 30166081845442*t^2 -
        5118892442716*t + 338077856584)/100000000)^2 +
      (t-26/125)*((-66141718341384*t^5 + 132241174184328*t^4 - 103743062576370*t^3 + 39845225794004*t^2 -
        7478462895339*t + 547747829557)/100000000)^2 +
      (2007749141346496431533017500*t^11 + 2233738439028124016475361149*t^10 +
        1698766382517635161754975952*t^9 + 2486493650059098981607199322*t^8 +
        2013612405128405319801693240*t^7 + 1762656952286610474833806597*t^6 +
        2538925764298538979101899908*t^5 + 1740063200458774336790987724*t^4 +
        2225519635863914308096999396*t^3 + 2042604502681467518267606448*t^2 +
        2084029918085120798285604660*t +
        2078900810534677024979888312)/20791663695000000000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u30_discriminant1 (r : ℝ) (hlr : 0 ≤ r-2236067977499789/1000000000000000)
    (hur : 0 ≤ 223606797749979/100000000000000-r)
    (t : ℝ) (hl : 26/125 ≤ t) (hu : t ≤ 273/500) :
    0 ≤ (725029626034408378068000*t^14 - 8605389044457865167509925*t^13 + 62902779571656793993766850*t^12 -
        118790202009197466942977970*t^11 - 145678149083459078830018000*t^10 +
        628908564696342624412509765*t^9 - 286913082046628435066542206*t^8 -
        875354601570336448874440956*t^7 + 1106120244913799974018382416*t^6 -
        93994780174474471937342859*t^5 - 645980004835716809627152730*t^4 +
        678062110507288725132104526*t^3 - 506473451082508022710122144*t^2 + 216165612765365584069922379*t -
        30527987969953782149255146 + (4625245351236434978713275*t^13 - 17700256909377710530735950*t^12 +
        19981785998971333607844510*t^11 + 24287666389507229247831600*t^10 -
        132257148457197026210822347*t^9 + 172139692160622406430002098*t^8 +
        116497621666538845341560612*t^7 - 500635465861348111756634448*t^6 +
        294196611722211682948876725*t^5 + 315096139839542774794031862*t^4 -
        452937128914214017609387298*t^3 + 150611636621185095868704288*t^2 + 864811186197617686070203*t -
        2088968327284935748631130)*r)/314395112149804402200000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      ((-604446188946705649*t^7 + 1575687138090621172*t^6 - 1727940211732529474*t^5 +
        1032302068231705127*t^4 - 362540834400614856*t^3 + 74800113678958742*t^2 - 8392077908470583*t +
        394961210076275)/10000000000)^2 +
      (t-26/125)*(273/500-t)*((604446188946705466*t^6 - 1347810924857714136*t^5 + 1228447286862416656*t^4 -
        585170668733931152*t^3 + 153506520109890917*t^2 - 21011859783757805*t +
        1171996923245986)/10000000000)^2 +
      (223606797749979/100000000000000-r)*1000000000000000*(921930996498319247463132682981839719062500*t^14 + 1114304490603768719936982385467812785727250*t^13 + 940786294838433549682617823328014592752668*t^12 + 850100559897422362742484839152202458541844*t^11 + 1141226717985459964258173724016494661827264*t^10 + 895117026137174231131709852534237906200262*t^9 + 1085593282904968992965972705119717271468772*t^8 + 827259937732262258302752650255629976594576*t^7 + 1108125498664064580216121826826474850224860*t^6 + 929725892006642625605472264859375907836515*t^5 + 992195358182832663460393868706693128589548*t^4 + 983043898576339523264407210179907185111733*t^3 + 981896681603206491343208277372500514441222*t^2 + 982583529544468189103221337047550713968370*t + 982479070531601769332883051509626896865288)/9824847254681387568750000000000000000000000 +
      (r-2236067977499789/1000000000000000)*1000000000000000*(921930996498319247463132682981839719062500*t^14 + 1114304490603913258854208524060897575571000*t^13 + 940786294837880416654199769873929094315168*t^12 + 850100559898046793554952693327447599479344*t^11 + 1141226717986218953832845824930489399327264*t^10 + 895117026133041195242422445465149707856512*t^9 + 1085593282910348358345992155320654837031272*t^8 + 827259937735902808979831989172553745719576*t^7 + 1108125498648419721907954698334080023724860*t^6 + 929725892015836269721791379951528305492765*t^5 + 992195358192679417830379580419006624277048*t^4 + 983043898562185237985838022129613832049233*t^3 + 981896681607913104987620311618397523441222*t^2 + 982583529544495214452790012600240407812120*t + 982479070531536489072655397267482174052788)/9824847254681387568750000000000000000000000 := by positivity
  convert hw using 1
  ring

/- Near the singularity we allow a shift of 3/250, or of 1/50 when s ≥ 1. -/
set_option maxHeartbeats 4000000 in
lemma lj_u30_tail2
    (t : ℝ) (hl : 273/500 ≤ t) (hu : t ≤ 1) :
    0 ≤ (-1087298428581298828125000000*t^11 + 5393966693255314453125000000*t^10 -
        8179807356772805917968750000*t^9 - 3172353007635554675625000000*t^8 +
        25566658491057706955635312500*t^7 - 31848340627278776979420549500*t^6 +
        5454452829474385448941713099*t^5 + 34418381027250555730651135110*t^4 -
        53200504235062448796334032230*t^3 + 39743841138241816991220000360*t^2 -
        15690817449226464024831060633*t + 2799327300280939997274261182)/63451122116088867187500000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      (1-t)*((-12714133502161*t^5 + 47865421971878*t^4 - 71353035240976*t^3 + 52636878987287*t^2 -
        19213829722102*t + 2776351683365)/100000000)^2 +
      (t-273/500)*((-12714133495383*t^5 + 50751530274235*t^4 - 80315097620257*t^3 + 62960717442654*t^2 -
        24440541511168*t + 3757319652341)/100000000)^2 +
      (51604582308459939263280600000*t^11 + 54007071699055750306189579575*t^10 +
        47596166916835691064920550750*t^9 + 56673437738317484941585849725*t^8 +
        49232631452000537271358331550*t^7 + 54832046137967216136870605975*t^6 +
        44901575618077884639018331158*t^5 + 62729525364956237082088420770*t^4 +
        42733535353537363549893335690*t^3 + 56585816699756766476616980220*t^2 +
        50732261935465141793533787664*t +
        52121264964882494288808338119)/519791592375000000000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u30_tail0 (r : ℝ) (hlr : 0 ≤ r-2236067977499789/1000000000000000)
    (hur : 0 ≤ 223606797749979/100000000000000-r)
    (t : ℝ) (hl : 273/500 ≤ t) (hu : t ≤ 1) :
    0 ≤ (-67946438613446779052734375000000*t^11 + 294475126727162384888671875000000*t^10 -
        327135995514124619495878906250000*t^9 - 335750904295535061778417500000000*t^8 +
        991992536910584852663402280937500*t^7 - 558781117679450099520509737698500*t^6 -
        269276114277403698642752522171103*t^5 + 312431586807900289438851740911830*t^4 +
        60031011608709336033896521631310*t^3 - 148650948816202820078434972449920*t^2 +
        55495157208031171819260846542901*t - 6606808106141124626337954713154 +
        (-10892442629928588867187500000000*t^10 + 48711003441040649414062500000000*t^9 -
        57152210781530108642578125000000*t^8 - 57943235650432909863281250000000*t^7 +
        192889466287964886164355468750000*t^6 - 131853827410118927129893593750000*t^5 -
        55605836494698049983666447187500*t^4 + 127078630559873109396006222000000*t^3 -
        68770952140930490719790127375000*t^2 + 14007429059617262401081235550000*t -
        468024240898463733158155387500)*r)/423007480773925781250000000000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      (1-t)*((-305607329015435*t^5 + 1104778641528990*t^4 - 1579065323647162*t^3 + 1115638383638908*t^2 -
        389754795624064*t + 53888424812357)/10000000000)^2 +
      (t-273/500)*((-305607302735446*t^5 + 1174151516057620*t^4 - 1784098748245582*t^3 +
        1339760353880322*t^2 - 497146659347940*t + 72928839545327)/10000000000)^2 +
      (223606797749979/100000000000000-r)*1000000000000000*(3389747975502340388362333251953125000*t^11 +
        3359331753628903893018589640625000000*t^10 + 3359164601916587763157056171875000000*t^9 +
        3682797232779552362918289773437500000*t^8 + 2686131379806874672519830457031250000*t^7 +
        4069561405487769222895609864039062500*t^6 + 3502917898205367274223148702838237500*t^5 +
        2277058746150896576955137730399003525*t^4 + 4685629894957054621994122775424347640*t^3 +
        2633266440540989564514404065191725090*t^2 + 3605815079240812145983482562289993916*t +
        3357294596397391531363916631567319191)/33840598461914062500000000000000000000000 +
      (r-2236067977499789/1000000000000000)*1000000000000000*(338974797550234038836233325195312500*t^11 +
        335933175275750848262430253125000000*t^10 + 335916460581346803844030812500000000*t^9 +
        368279722820737550039588108203125000*t^8 + 268613137517141582048519766796875000*t^7 +
        406956142091892652593280075718750000*t^6 + 350291788765706108141363453244675000*t^5 +
        227705874170242965737929373170568775*t^4 + 468562990512334506678397152710484540*t^3 +
        263326643503931339323996480760851490*t^2 + 360581508036140647075286355437649276*t +
        335729459635994959209203953291466676)/3384059846191406250000000000000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u30_tail1
    (t : ℝ) (hl : 273/500 ≤ t) (hu : t ≤ 1) :
    0 ≤ (460097791906137451171875000000*t^11 - 2081142462821080763671875000000*t^10 +
        2240153263321749170957031250000*t^9 + 3671740723235361195725625000000*t^8 -
        10385672435510421375830944687500*t^7 + 6145573616352198725168839534500*t^6 +
        5229174805782146008261911413931*t^5 - 8904324506031200119961190073410*t^4 +
        4069868394992124796219285751130*t^3 - 272674242541888287646129073160*t^2 -
        151468878831161865518617451577*t - 7698348834918203678344508842)/6345112211608886718750000000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      (1-t)*((-79056960463182*t^5 + 290824280205758*t^4 - 423199469568407*t^3 + 304490816382296*t^2 -
        108331934721934*t + 15250312360591)/1000000000)^2 +
      (t-273/500)*((-79056960921782*t^5 + 308770210263768*t^4 - 477381238662906*t^3 + 365055401952898*t^2 -
        138028285401757*t + 20638703830561)/1000000000)^2 +
      (57990697430305077609930000000*t^11 + 24443340259096944407848160700*t^10 +
        99888235452991129477362286400*t^9 + 15449168034031246111347689400*t^8 +
        56577739630709466861302744100*t^7 + 69510226769971563052600628100*t^6 +
        25485886306920091508913647652*t^5 + 76906040488198085986052766480*t^4 +
        38299062815978642003302852260*t^3 + 55316027261531926780614521655*t^2 +
        52011974323414252289732845266*t +
        51871469184529481016495168511)/51979159237500000000000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u30_wide0 (r : ℝ) (hlr : 0 ≤ r-2236067977499789/1000000000000000)
    (hur : 0 ≤ 223606797749979/100000000000000-r)
    (t : ℝ) (hl : 273/500 ≤ t) (hu : t ≤ 1) :
    0 ≤ (-80373464062500000000000*t^11 + 349657610825390625000000*t^10 - 400242706653265625000000*t^9 -
        344688609347735156250000*t^8 + 1080946838580179812500000*t^7 - 622537252989370596562500*t^6 -
        202707746578806167722500*t^5 + 171779130485038049898825*t^4 + 195032336270362926789000*t^3 -
        205260296961979104972030*t^2 + 67680825626033305436700*t - 8367457123099128734999 +
        (-15209810799609375000000*t^10 + 68748344814234375000000*t^9 - 82345915669085156250000*t^8 -
        79599632231107687500000*t^7 + 274527557507464343437500*t^6 - 191902046286738352522500*t^5 -
        76533141947654337917175*t^4 + 182279478639621634719120*t^3 - 99753540398673035798430*t^2 +
        20473855063367036453028*t - 685148693065432322247)*r)/590672264062500000000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      (1-t)*((-6811750912692*t^5 + 25146585105983*t^4 - 36735349968398*t^3 + 26544385557293*t^2 -
        9488223248270*t + 1342459292800)/100000000)^2 +
      (t-273/500)*((-6811750812805*t^5 + 26692852616879*t^4 - 41423861674430*t^3 + 31811155901312*t^2 -
        12085364283462*t + 1816790391588)/100000000)^2 +
      (223606797749979/100000000000000-r)*1000000000000000*(5850646009040551900142343750000000*t^11 +
        6633784843452633146220210937500000*t^10 + 3709730939841431600943850000000000*t^9 +
        8326623904195325173897548281250000*t^8 + 5630414124940230671862778312500000*t^7 +
        5209513912690759895819252284687500*t^6 + 3710736066848151034699176132247500*t^5 +
        11463232643028437799538750488023925*t^4 + 505548387043824751552334874265680*t^3 +
        8711381373911181781151551478468730*t^2 + 5132820475220491678657071178411092*t +
        5996242930842436896269225777494117)/590672264062500000000000000000000000 +
      (r-2236067977499789/1000000000000000)*1000000000000000*(585064600904055190014234375000000*t^11 +
        663378484343742333542060156250000*t^10 + 370973093991017994575808437500000*t^9 +
        832662390411297925822846312500000*t^8 + 563041412486063103963167062500000*t^7 +
        520951391296528745332671662812500*t^6 + 371073606665624898841243777972500*t^5 +
        1146323264295190465759109615010675*t^4 + 50554838722610423019195650898480*t^3 +
        871138137381142824075287844267030*t^2 + 513282047524096553372043821486412*t +
        599624293084175174757616034517187)/59067226406250000000000000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u30_wide1
    (t : ℝ) (hl : 273/500 ≤ t) (hu : t ≤ 1) :
    0 ≤ (12404117545312500000000*t^11 - 56273346597234375000000*t^10 + 59873303023693750000000*t^9 +
        103244765931710718750000*t^8 - 284765168655215328750000*t^7 + 157806777799900985317500*t^6 +
        157524342520367675390400*t^5 - 235054132883571359094075*t^4 + 74360275672072319201040*t^3 +
        28528137950626133668710*t^2 - 19552030622410228825824*t +
        2477492839403698797481)/184585082519531250000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      (1-t)*((-10471440208805*t^5 + 39061900477555*t^4 - 57674965290385*t^3 + 42127778510122*t^2 -
        15222772521758*t + 2177200286863)/100000000)^2 +
      (t-273/500)*((-10471440240845*t^5 + 41438917406287*t^4 - 64974373915974*t^3 + 50436656885907*t^2 -
        19376435600155*t + 2946470215769)/100000000)^2 +
      (187145839242088165143000000*t^11 + 200287340123869134573374925*t^10 +
        157806109351729194508117690*t^9 + 240553065226308822263400633*t^8 +
        131254844664468853646449338*t^7 + 241661227304182482416175888*t^6 +
        141215242762750107918217068*t^5 + 229734290218638775538225115*t^4 +
        163174093052486316158956686*t^3 + 199438649497128444382998207*t^2 + 186673757097821423560094970*t +
        189237014798913654043826197)/1890151245000000000000000000 := by positivity
  convert hw using 1
  ring

set_option maxHeartbeats 4000000 in
lemma lj_u30_wide2
    (t : ℝ) (hl : 273/500 ≤ t) (hu : t ≤ 1) :
    0 ≤ (-69587099429203125000000*t^11 + 348554049140941875000000*t^10 - 536764477188718968750000*t^9 -
        191053599693497640000000*t^8 + 1657894629847401627412500*t^7 - 2095379481600585416159300*t^6 +
        390289679191426993706331*t^5 + 2226901544304959084953590*t^4 - 3486634795723371507120870*t^3 +
        2625883735820986520389440*t^2 - 1044676483833815699813577*t +
        187212707168099512642558)/4060871815429687500000 := by
  have ht : 0 ≤ t := by linarith
  have htl := sub_nonneg.mpr hl
  have htu2 := sub_nonneg.mpr hu
  have hw : 0 ≤
      (1-t)*((-12734579192591*t^5 + 47946206080044*t^4 - 71479415701914*t^3 + 52734678364856*t^2 -
        19251247135534*t + 2782011392395)/100000000)^2 +
      (t-273/500)*((-12734579185823*t^5 + 50836955553811*t^4 - 80456755221147*t^3 + 63077189700618*t^2 -
        24487995206254*t + 3764979101216)/100000000)^2 +
      (2110902567663534732681264000*t^11 + 1899922432473018600337789263*t^10 +
        2535230985418106937036452718*t^9 + 1404636545161394530781271201*t^8 +
        2652059712999573002376004986*t^7 + 1901697502482499383761072483*t^6 +
        1980380619814113737162244648*t^5 + 2096533403961254224674741144*t^4 +
        2227947291050792109166870344*t^3 + 1936122471930841886816980524*t^2 +
        2132904428592122959043472684*t +
        2071658321089621460305750532)/20791663695000000000000000000 := by positivity
  convert hw using 1
  ring

/- Assemble the quadratic bounds and then the complete scalar certificate. -/
set_option maxHeartbeats 8000000 in
lemma lj_u30_bound0 (r : ℝ) (hlr : 0 ≤ r-2236067977499789/1000000000000000)
    (hur : 0 ≤ 223606797749979/100000000000000-r) (h2 : r^2 = 5)
    (s t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 26/125) :
    0 ≤ (-4453574363469*t^11 + 21773030221404*t^10 - 32247870390945*t^9 - 14096747985210*t^8 +
        102635968663998*t^7 - 125083457534216*t^6 + 18542699821038*t^5 + 138626682341820*t^4 -
        210208336718225*t^3 + 155126946650172*t^2 - 60536313876525*t + 10729959282158)/519791592375*s^2 +
      (-21918571867269*t^8 + 33154386928047*t^7 + 55934834299223*t^6 - 115382336661141*t^5 +
        2834448246201*t^4 + 90069858973133*t^3 - 54937527478995*t^2 + 12898229005977*t -
        7841024933176)/2079166369500*(2-2*t)^3*s +
      (-440448870984276*t^5 - 741659487667065*t^4 + 114010097219480*t^3 + 498759780045450*t^2 +
        120357743518716*t + 60152667365551 + (-53538534014625*t^4 - 85661654423400*t^3 +
        21415413605850*t^2 + 51396992654040*t - 2141541360585)*r)/133066647648000*(2-2*t)^6 := by
  apply lj_u_quad
  · exact lj_u30_quadratic0 t hl hu
  · have ht : 0 ≤ 1+t := by linarith
    have hz : 0 ≤ (1+t)*(t+r/5)^2 := by positivity
    convert! mul_nonneg hz (lj_u30_discriminant0 r hlr hur t hl hu) using 1
    linear_combination ((-41177246130123491140656750*t^14 + 116764845782572049134790025*t^13 +
          187318747600357108943181150*t^12 - 889542239989187203246362150*t^11 +
          246526950665449739912109450*t^10 + 2055274945676327893908626415*t^9 -
          1995600445799929425416321074*t^8 - 1493954851145878672618137684*t^7 +
          2840833491856318812489569654*t^6 - 398390823571357243488010281*t^5 -
          1093425028022639134970236950*t^4 + 460848535712146890039363354*t^3 -
          117074842559325507278800466*t^2 + 140082216642320227001634321*t - 36318998503164161806941014 +
          (-4045221650408908276258875*t^13 + 10815945673811418396728010*t^12 +
          23288059316872321642700370*t^11 - 95130003683200641233441220*t^10 +
          11092953501845077445379203*t^9 + 242839259031292610610442278*t^8 -
          197070054275283980183813188*t^7 - 221693258484393999282008088*t^6 +
          323989141325823397122967035*t^5 + 16290659203880414655345462*t^4 -
          169425995859791977244084078*t^3 + 43334522170604333240494428*t^2 + 10717209880223141629301533*t +
          2088968327284935748631130)*r)/7859877803745110055000000) * h2

set_option maxHeartbeats 8000000 in
lemma lj_u30_bound1 (r : ℝ) (hlr : 0 ≤ r-2236067977499789/1000000000000000)
    (hur : 0 ≤ 223606797749979/100000000000000-r) (h2 : r^2 = 5)
    (s t : ℝ) (hl : 26/125 ≤ t) (hu : t ≤ 273/500) :
    0 ≤ (-4453574363469*t^11 + 21773030221404*t^10 - 32247870390945*t^9 - 14096747985210*t^8 +
        102635968663998*t^7 - 125083457534216*t^6 + 18542699821038*t^5 + 138626682341820*t^4 -
        210208336718225*t^3 + 155126946650172*t^2 - 60536313876525*t + 10729959282158)/519791592375*s^2 +
      (-21918571867269*t^8 + 33154386928047*t^7 + 55934834299223*t^6 - 115382336661141*t^5 +
        2834448246201*t^4 + 90069858973133*t^3 - 54937527478995*t^2 + 12898229005977*t -
        7841024933176)/2079166369500*(2-2*t)^3*s +
      (-440448870984276*t^5 - 741659487667065*t^4 + 114010097219480*t^3 + 498759780045450*t^2 +
        120357743518716*t - 8376656173169 + (-53538534014625*t^4 - 85661654423400*t^3 +
        21415413605850*t^2 + 51396992654040*t - 2141541360585)*r)/133066647648000*(2-2*t)^6 := by
  apply lj_u_quad
  · exact lj_u30_quadratic1 t hl hu
  · have hz : 0 ≤ (t-r/5)^2 := sq_nonneg _
    convert! mul_nonneg hz (lj_u30_discriminant1 r hlr hur t hl hu) using 1
    linear_combination ((45527423886329941409064750*t^14 - 168397180049319240139849575*t^13 +
          136915080418056542084678250*t^12 + 361666865904269759421293970*t^11 -
          1176893335488511183278205470*t^10 + 1092488356909881439887511215*t^9 +
          1451889298712016888482148326*t^8 - 4131000057043144668691903524*t^7 +
          1835845872308316855470384834*t^6 + 3244956178569902219877661479*t^5 -
          3883391284306423366466720250*t^4 + 828054255704562233554938354*t^3 +
          515121562944484199570824174*t^2 - 237055296038214941556233679*t + 30527987969953782149255146 +
          (-4625245351236434978713275*t^13 + 17700256909377710530735950*t^12 -
          19981785998971333607844510*t^11 - 24287666389507229247831600*t^10 +
          132257148457197026210822347*t^9 - 172139692160622406430002098*t^8 -
          116497621666538845341560612*t^7 + 500635465861348111756634448*t^6 -
          294196611722211682948876725*t^5 - 315096139839542774794031862*t^4 +
          452937128914214017609387298*t^3 - 150611636621185095868704288*t^2 - 864811186197617686070203*t +
          2088968327284935748631130)*r)/7859877803745110055000000) * h2

set_option maxHeartbeats 16000000 in
lemma lj_cert_30 :
    ∃ L c2 c3 c4 c5 A2 A3 A4 A5 C2 C3 C4 C5 F0 : ℝ,
    0 ≤ L ∧
    0 < c2 ∧
    A2^2 ≤ c2*C2 ∧
    0 < c3 ∧
    A3^2 ≤ c3*C3 ∧
    0 < c4 ∧
    A4^2 ≤ c4*C4 ∧
    0 < c5 ∧
    A5^2 ≤ c5*C5 ∧
    0 ≤ ((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11) ∧
    0 ≤ F0 ∧
    (∀ t : ℝ, -1 ≤ t → t ≤ 1 →
      0 ≤ 2*(13/20)*((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11) - 8*(12128/19443)/11 -
      2*((A2-C2)*((3*t^2-1)/2+1/11) +
      (A3-C3)*((5*t^3-3*t)/2+1/11) +
      (A4-C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (A5-C5)*((63*t^5-70*t^3+15*t)/8+1/11))) ∧
    (∀ t : ℝ, 3/10 ≤ t → t ≤ 273/500 →
      F0 ≤ 2*(13/20)*((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11) - 8*(12128/19443)/11 -
      2*((A2-C2)*((3*t^2-1)/2+1/11) +
      (A3-C3)*((5*t^3-3*t)/2+1/11) +
      (A4-C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (A5-C5)*((63*t^5-70*t^3+15*t)/8+1/11))) ∧
    (∀ s t : ℝ, 13/20 ≤ s → 36/125 ≤ t → t ≤ 273/500 →
      (c2 + 2*(s-1)*A2 + (s-1)^2*C2)*(3*t) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((15*t^2-3)/2) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((140*t^3-60*t)/8) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((315*t^4-210*t^2+15)/8) ≤
      9*s*(F0 + 2*((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11)*(s-13/20))) ∧
    (∀ s t : ℝ, -1 ≤ t → t ≤ 273/500 →
      0 ≤ 4*(((12128/19443)*s/(2-2*t)^3)^2 - (12128/19443)*s/(2-2*t)^3) + 2*(4*(((12128/19443)*s)^2 - (12128/19443)*s))/11 + (287282/6481)/66 -
      L*((if (26/125 : ℝ) ≤ t then (1 : ℝ) else 0) - 30/66) -
      ((c2 + 2*(s-1)*A2 + (s-1)^2*C2)*((3*t^2-1)/2+1/11) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((5*t^3-3*t)/2+1/11) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((63*t^5-70*t^3+15*t)/8+1/11))) ∧
    (∀ s t : ℝ, 13/20 ≤ s → 273/500 ≤ t → t ≤ 1 →
      0 ≤ 4*(((12128/19443)*s/(2-2*t+2*(3/250))^3)^2 - (12128/19443)*s/(2-2*t+2*(3/250))^3) + 2*(4*(((12128/19443)*s)^2 - (12128/19443)*s))/11 + (287282/6481)/66 -
      L*(1 - 30/66) -
      ((c2 + 2*(s-1)*A2 + (s-1)^2*C2)*((3*t^2-1)/2+1/11) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((5*t^3-3*t)/2+1/11) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((63*t^5-70*t^3+15*t)/8+1/11))) ∧
    (∀ s t : ℝ, 1 ≤ s → 273/500 ≤ t → t ≤ 1 →
      0 ≤ 4*(((12128/19443)*s/(2-2*t+2*(1/50))^3)^2 - (12128/19443)*s/(2-2*t+2*(1/50))^3) + 2*(4*(((12128/19443)*s)^2 - (12128/19443)*s))/11 + (287282/6481)/66 -
      L*(1 - 30/66) -
      ((c2 + 2*(s-1)*A2 + (s-1)^2*C2)*((3*t^2-1)/2+1/11) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((5*t^3-3*t)/2+1/11) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((63*t^5-70*t^3+15*t)/8+1/11))) := by
  obtain ⟨r, hlr, hur, h2⟩ := lj_u_root
  refine ⟨103/200,
    103*r/840 + 98989829149/105848469720, 103*r/400 + 1268082835/1134090747, 103*r/1120 + 40455961383/47043764320, 306184625/1134090747,
    691142471/4200336100, -218317163/47253781125, -19/100, -1/15,
    2/25, 1/1000, 17/500, 17/1000, 67/500,
    by norm_num, by linarith only [hlr], by linarith only [hlr], by linarith only [hlr], by linarith only [hlr],
    by linarith only [hlr], by linarith only [hlr], by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t hl hu
    convert lj_u30_f t hl hu using 1
    ring
  · intro t hl hu
    apply sub_nonneg.mp
    convert lj_u30_fmiddle t hl hu using 1
    ring
  · intro s t hs hl hu
    apply sub_nonneg.mp
    convert lj_u_taylor 0
      (lj_u30_derivative0 r hlr hur t hl hu)
      (lj_u30_derivative1 t hl hu)
      (lj_u30_derivative2 t hl hu) hs using 1
    ring
  · intro s t hl hu
    have hy : 0 < 2-2*t := by linarith
    by_cases hj : (26/125 : ℝ) ≤ t
    · rw [if_pos hj]
      apply lj_u_clear s (2-2*t) _ _ hy
      convert lj_u30_bound1 r hlr hur h2 s t hj hu using 1
      ring
    · rw [if_neg hj]
      apply lj_u_clear s (2-2*t) _ _ hy
      convert lj_u30_bound0 r hlr hur h2 s t hl (le_of_not_ge hj) using 1
      ring
  · intro s t hs hl hu
    have hy : 0 < 2-2*t+2*(3/250) := by linarith
    apply lj_u_clear s (2-2*t+2*(3/250)) _ _ hy
    convert lj_u_taylor (1/25)
      (lj_u30_tail0 r hlr hur t hl hu)
      (lj_u30_tail1 t hl hu)
      (lj_u30_tail2 t hl hu) hs using 1
    ring
  · intro s t hs hl hu
    have hy : 0 < 2-2*t+2*(1/50) := by linarith
    apply lj_u_clear s (2-2*t+2*(1/50)) _ _ hy
    convert lj_u_taylor 0
      (lj_u30_wide0 r hlr hur t hl hu)
      (lj_u30_wide1 t hl hu)
      (lj_u30_wide2 t hl hu) hs using 1
    ring

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

/- The sign of L depends on the integer angular count. -/
set_option maxHeartbeats 1000000 in
lemma lj_choose_support (n : ℕ) :
    ∃ m L c2 c3 c4 c5 A2 A3 A4 A5 C2 C3 C4 C5 F0 : ℝ,
      0 ≤ L * (2*(n : ℝ) - 2*m) ∧
      0 < c2 ∧
      A2^2 ≤ c2*C2 ∧
      0 < c3 ∧
      A3^2 ≤ c3*C3 ∧
      0 < c4 ∧
      A4^2 ≤ c4*C4 ∧
      0 < c5 ∧
      A5^2 ≤ c5*C5 ∧
      0 ≤ ((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11) ∧
      0 ≤ F0 ∧
      (∀ t : ℝ, -1 ≤ t → t ≤ 1 →
      0 ≤ 2*(13/20)*((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11) - 8*(12128/19443)/11 -
      2*((A2-C2)*((3*t^2-1)/2+1/11) +
      (A3-C3)*((5*t^3-3*t)/2+1/11) +
      (A4-C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (A5-C5)*((63*t^5-70*t^3+15*t)/8+1/11))) ∧
      (∀ t : ℝ, 3/10 ≤ t → t ≤ 273/500 →
      F0 ≤ 2*(13/20)*((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11) - 8*(12128/19443)/11 -
      2*((A2-C2)*((3*t^2-1)/2+1/11) +
      (A3-C3)*((5*t^3-3*t)/2+1/11) +
      (A4-C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (A5-C5)*((63*t^5-70*t^3+15*t)/8+1/11))) ∧
      (∀ s t : ℝ, 13/20 ≤ s → 36/125 ≤ t → t ≤ 273/500 →
      (c2 + 2*(s-1)*A2 + (s-1)^2*C2)*(3*t) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((15*t^2-3)/2) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((140*t^3-60*t)/8) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((315*t^4-210*t^2+15)/8) ≤
      9*s*(F0 + 2*((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11)*(s-13/20))) ∧
      (∀ s t : ℝ, -1 ≤ t → t ≤ 273/500 →
      0 ≤ 4*(((12128/19443)*s/(2-2*t)^3)^2 - (12128/19443)*s/(2-2*t)^3) + 2*(4*(((12128/19443)*s)^2 - (12128/19443)*s))/11 + (287282/6481)/66 -
      L*((if (26/125 : ℝ) ≤ t then (1 : ℝ) else 0) - m/66) -
      ((c2 + 2*(s-1)*A2 + (s-1)^2*C2)*((3*t^2-1)/2+1/11) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((5*t^3-3*t)/2+1/11) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((63*t^5-70*t^3+15*t)/8+1/11))) ∧
      (∀ s t : ℝ, 13/20 ≤ s → 273/500 ≤ t → t ≤ 1 →
      0 ≤ 4*(((12128/19443)*s/(2-2*t+2*(3/250))^3)^2 - (12128/19443)*s/(2-2*t+2*(3/250))^3) + 2*(4*(((12128/19443)*s)^2 - (12128/19443)*s))/11 + (287282/6481)/66 -
      L*(1 - m/66) -
      ((c2 + 2*(s-1)*A2 + (s-1)^2*C2)*((3*t^2-1)/2+1/11) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((5*t^3-3*t)/2+1/11) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((63*t^5-70*t^3+15*t)/8+1/11))) ∧
      (∀ s t : ℝ, 1 ≤ s → 273/500 ≤ t → t ≤ 1 →
      0 ≤ 4*(((12128/19443)*s/(2-2*t+2*(1/50))^3)^2 - (12128/19443)*s/(2-2*t+2*(1/50))^3) + 2*(4*(((12128/19443)*s)^2 - (12128/19443)*s))/11 + (287282/6481)/66 -
      L*(1 - m/66) -
      ((c2 + 2*(s-1)*A2 + (s-1)^2*C2)*((3*t^2-1)/2+1/11) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((5*t^3-3*t)/2+1/11) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((63*t^5-70*t^3+15*t)/8+1/11))) := by
  rcases show n ≤ 29 ∨ 30 ≤ n by omega with hn | hn
  · obtain ⟨L, c2, c3, c4, c5, A2, A3, A4, A5, C2, C3, C4, C5, F0, hl,
        hc2, hd2, hc3, hd3, hc4, hd4, hc5, hd5, hf, hf0, hfmin, hfm, hD, hG, ht1, ht2⟩ := lj_cert_29
    refine ⟨29, L, c2, c3, c4, c5, A2, A3, A4, A5, C2, C3, C4, C5, F0, ?_,
        hc2, hd2, hc3, hd3, hc4, hd4, hc5, hd5, hf, hf0, hfmin, hfm, hD, hG, ht1, ht2⟩
    have h : (n : ℝ) ≤ 29 := by exact_mod_cast hn
    exact mul_nonneg_of_nonpos_of_nonpos hl (by linarith)
  · obtain ⟨L, c2, c3, c4, c5, A2, A3, A4, A5, C2, C3, C4, C5, F0, hl,
        hc2, hd2, hc3, hd3, hc4, hd4, hc5, hd5, hf, hf0, hfmin, hfm, hD, hG, ht1, ht2⟩ := lj_cert_30
    refine ⟨30, L, c2, c3, c4, c5, A2, A3, A4, A5, C2, C3, C4, C5, F0, ?_,
        hc2, hd2, hc3, hd3, hc4, hd4, hc5, hd5, hf, hf0, hfmin, hfm, hD, hG, ht1, ht2⟩
    have h : (30 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_nonneg hl (by linarith)

end LJ13Plus

namespace LJ13Plus

lemma lj_aspect (a b q h : ℝ) (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hab : a ≤ q*b) (hba : b ≤ q*a) (hc : (q-1)^2 ≤ 2*q*h) :
    (a-b)^2/(2*a*b) ≤ h := by
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ hq
  have h₁ := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hba)
  have h₂ := mul_le_mul_of_nonneg_right hc (mul_pos ha hb).le
  linarith only [h₁, h₂]

lemma lj_radial_ratio (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hm : 13/20 ≤ (19443/12128)/a^6) (hM : (19443/12128)/b^6 ≤ 21/10) :
    a ≤ 61/50*b := by
  have h1 := (le_div_iff₀ (pow_pos ha 6)).mp hm
  have h2 := (div_le_iff₀ (pow_pos hb 6)).mp hM
  apply (pow_le_pow_iff_left₀ ha.le (by positivity) (show 6 ≠ 0 by decide)).mp
  rw [mul_pow]
  linarith only [h1, h2, pow_pos hb 6]

lemma lj_radial_ratio_small (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hm : 13/20 ≤ (19443/12128)/a^6) (hs : (19443/12128)/(a*b)^3 < 1) :
    a ≤ 7/6*b := by
  have h1 := (le_div_iff₀ (pow_pos ha 6)).mp hm
  have h2 := (div_lt_iff₀ (by positivity : 0 < (a*b)^3)).mp hs
  rw [mul_pow] at h2
  apply (pow_le_pow_iff_left₀ ha.le (by positivity) (show 3 ≠ 0 by decide)).mp
  rw [mul_pow]
  apply le_of_mul_le_mul_left _ (pow_pos ha 3)
  linarith only [h1, h2, pow_pos (mul_pos ha hb) 3, mul_pos (pow_pos ha 3) (pow_pos hb 3)]

/-- Sufficient bounds on the two-body radial parameters. -/
lemma lj_box (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hia : 13/20 ≤ (19443/12128)/a^6 ∧ (19443/12128)/a^6 ≤ 21/10)
    (hib : 13/20 ≤ (19443/12128)/b^6 ∧ (19443/12128)/b^6 ≤ 21/10) :
    let s := (19443/12128)/(a*b)^3
    let e := (a-b)^2/(2*a*b)
    13/20 ≤ s ∧ s ≤ 21/10 ∧ e ≤ 1/50 ∧ (s < 1 → e ≤ 3/250) := by
  intro s e
  have hs : 0 < s := by unfold s; positivity
  have hsq : s^2 = ((19443/12128)/a^6)*((19443/12128)/b^6) := by
    dsimp only [s]
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (pow_le_pow_iff_left₀ (by norm_num) hs.le (show 2 ≠ 0 by decide)).mp
    rw [hsq, sq]
    exact mul_le_mul hia.1 hib.1 (by norm_num) (by positivity)
  · apply (pow_le_pow_iff_left₀ hs.le (by norm_num) (show 2 ≠ 0 by decide)).mp
    rw [hsq, sq]
    exact mul_le_mul hia.2 hib.2 (by positivity) (by norm_num)
  · exact lj_aspect a b (61/50) _ ha hb (by norm_num)
      (lj_radial_ratio a b ha hb hia.1 hib.2)
      (lj_radial_ratio b a hb ha hib.1 hia.2) (by norm_num)
  · intro hl
    exact lj_aspect a b (7/6) _ ha hb (by norm_num)
      (lj_radial_ratio_small a b ha hb hia.1 hl)
      (lj_radial_ratio_small b a hb ha hib.1 (by rw [mul_comm b a]; exact hl)) (by norm_num)

lemma lj_radial_means (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let w := (19443/12128)/a^6
    let v := (19443/12128)/b^6
    let s := (19443/12128)/(a*b)^3
    let e := (a-b)^2/(2*a*b)
    w*v = s^2 ∧ 0 ≤ e ∧ 9*s*e ≤ (w+v)/2-s := by
  intro w v s e
  have hs : 0 < s := by unfold s; positivity
  have he : 0 ≤ e := by unfold e; positivity
  have hu : (w+v)/2-s = s*e*(3+2*e)^2 := by
    dsimp only [s, e, w, v]
    field_simp
    ring
  refine ⟨?_, he, ?_⟩
  · dsimp only [w, v, s]
    field_simp
  · rw [hu]
    have hq : (3:ℝ)^2 ≤ (3+2*e)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    linarith only [mul_le_mul_of_nonneg_left hq (mul_nonneg hs.le he)]

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

lemma lj_cosine (x y z : E3) (hx : 0 < dist z x) (hy : 0 < dist z y) (hne : x ≠ y) :
    let a := dist z x
    let b := dist z y
    let t := ⟪a⁻¹ • (z - x), b⁻¹ • (z - y)⟫
    let s := (19443/12128)/(a*b)^3
    let e := (a-b)^2/(2*a*b)
    0 < 2-2*t+2*e ∧ (dist x y ^ 6)⁻¹ = (12128/19443)*s/(2-2*t+2*e)^3 := by
  intro a b t s e
  change 0 < a at hx
  change 0 < b at hy
  have hd : dist x y ^ 2 = a*b*(2-2*t+2*e) := by
    rw [dist_comm, dist_eq_norm, show y-x = (z-x)-(z-y) by abel, norm_sub_sq_real,
      ← dist_eq_norm, ← dist_eq_norm]
    change a^2 - 2*⟪z-x,z-y⟫ + b^2 = _
    dsimp only [t, e]
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp
    ring
  have hp := pow_pos (dist_pos.mpr hne) 2
  rw [hd] at hp
  have hz := pos_of_mul_pos_right hp (mul_pos hx hy).le
  refine ⟨hz, ?_⟩
  rw [show dist x y ^ 6 = (dist x y ^ 2)^3 by ring, hd]
  dsimp only [s]
  field_simp

lemma lj_radius_term (a : ℝ) :
    (a^6)⁻¹ = (12128/19443) * ((19443/12128) / a^6) := by
  rw [div_eq_mul_inv (19443/12128 : ℝ) (a^6), ← mul_assoc]
  norm_num

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

/- Average the nonnegative derivative bound at the three cosines
   of an icosahedral shell, with multiplicities 1,5,5. This eliminates
   every nonconstant harmonic and forces a quantitative gap. -/
lemma lj_radial_coercivity (F a₂ a₃ a₄ a₅ : ℝ)
    (h : ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
      0 ≤ 2*(13/20)*F - 8*(12128/19443)/11 -
        2*(a₂*((3*t^2-1)/2+1/11) +
           a₃*((5*t^3-3*t)/2+1/11) +
           a₄*((35*t^4-30*t^2+3)/8+1/11) +
           a₅*((63*t^5-70*t^3+15*t)/8+1/11))) :
    1/3 ≤ F := by
  let t := Real.sqrt (1/5)
  have hs : t^2 = (1:ℝ)/5 := Real.sq_sqrt (by norm_num)
  have hs' : (-t)^2 = (1:ℝ)/5 := by rw [neg_sq,hs]
  have hq : t^4 = (1:ℝ)/25 := by rw [show 4 = 2*2 by decide,pow_mul,hs]; norm_num
  have hq' : (-t)^4 = (1:ℝ)/25 := by rw [show 4 = 2*2 by decide,pow_mul,hs']; norm_num
  have h₁ := h (-1) (le_refl _) (by norm_num)
  have h₂ := h t (by nlinarith) (by nlinarith)
  have h₃ := h (-t) (by nlinarith) (by nlinarith)
  rw [hs,hq] at h₂
  rw [hs',hq'] at h₃
  have avg := add_nonneg h₁ (mul_nonneg (show (0:ℝ) ≤ 5 by norm_num) (add_nonneg h₂ h₃))
  ring_nf at avg
  linarith only [avg]

lemma lj_excess_gap {s e d F : ℝ} (hs : 13/20 ≤ s) (he : 0 ≤ e)
    (hd : 9*s*e ≤ d) (hF : 1/3 ≤ F) : 10*e^2 ≤ F*d^2 := by
  have hl : 117/20*e ≤ d := by linarith only [hd,mul_le_mul_of_nonneg_right hs he]
  have hq := pow_le_pow_left₀ (by positivity) hl 2
  linarith only [hq,mul_le_mul_of_nonneg_right hF (sq_nonneg d),sq_nonneg e]

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

/- Combine a branch of the scalar certificates with the geometric
   estimate and the exact radial identity. -/
set_option maxHeartbeats 2500000 in
lemma lj_unequal_gap (L c2 c3 c4 c5 A2 A3 A4 A5 C2 C3 C4 C5 F0 m : ℝ)
    (hf : 0 ≤ ((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11))
    (hf0 : 0 ≤ F0)
    (hfmin : ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
      0 ≤ 2*(13/20)*((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11) - 8*(12128/19443)/11 -
      2*((A2-C2)*((3*t^2-1)/2+1/11) +
      (A3-C3)*((5*t^3-3*t)/2+1/11) +
      (A4-C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (A5-C5)*((63*t^5-70*t^3+15*t)/8+1/11)))
    (hfm : ∀ t : ℝ, 3/10 ≤ t → t ≤ 273/500 →
      F0 ≤ 2*(13/20)*((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11) - 8*(12128/19443)/11 -
      2*((A2-C2)*((3*t^2-1)/2+1/11) +
      (A3-C3)*((5*t^3-3*t)/2+1/11) +
      (A4-C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (A5-C5)*((63*t^5-70*t^3+15*t)/8+1/11)))
    (hD : ∀ s t : ℝ, 13/20 ≤ s → 36/125 ≤ t → t ≤ 273/500 →
      (c2 + 2*(s-1)*A2 + (s-1)^2*C2)*(3*t) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((15*t^2-3)/2) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((140*t^3-60*t)/8) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((315*t^4-210*t^2+15)/8) ≤
      9*s*(F0 + 2*((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11)*(s-13/20)))
    (hG : ∀ s t : ℝ, -1 ≤ t → t ≤ 273/500 →
      0 ≤ 4*(((12128/19443)*s/(2-2*t)^3)^2 - (12128/19443)*s/(2-2*t)^3) + 2*(4*(((12128/19443)*s)^2 - (12128/19443)*s))/11 + (287282/6481)/66 -
      L*((if (26/125 : ℝ) ≤ t then (1 : ℝ) else 0) - m/66) -
      ((c2 + 2*(s-1)*A2 + (s-1)^2*C2)*((3*t^2-1)/2+1/11) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((5*t^3-3*t)/2+1/11) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((63*t^5-70*t^3+15*t)/8+1/11)))
    (ht1 : ∀ s t : ℝ, 13/20 ≤ s → 273/500 ≤ t → t ≤ 1 →
      0 ≤ 4*(((12128/19443)*s/(2-2*t+2*(3/250))^3)^2 - (12128/19443)*s/(2-2*t+2*(3/250))^3) + 2*(4*(((12128/19443)*s)^2 - (12128/19443)*s))/11 + (287282/6481)/66 -
      L*(1 - m/66) -
      ((c2 + 2*(s-1)*A2 + (s-1)^2*C2)*((3*t^2-1)/2+1/11) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((5*t^3-3*t)/2+1/11) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((63*t^5-70*t^3+15*t)/8+1/11)))
    (ht2 : ∀ s t : ℝ, 1 ≤ s → 273/500 ≤ t → t ≤ 1 →
      0 ≤ 4*(((12128/19443)*s/(2-2*t+2*(1/50))^3)^2 - (12128/19443)*s/(2-2*t+2*(1/50))^3) + 2*(4*(((12128/19443)*s)^2 - (12128/19443)*s))/11 + (287282/6481)/66 -
      L*(1 - m/66) -
      ((c2 + 2*(s-1)*A2 + (s-1)^2*C2)*((3*t^2-1)/2+1/11) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((5*t^3-3*t)/2+1/11) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((63*t^5-70*t^3+15*t)/8+1/11))) :
    let p := fun w v t : ℝ =>
      (c2 + A2*(w+v-2) + C2*(w-1)*(v-1))*((3*t^2-1)/2) +
      (c3 + A3*(w+v-2) + C3*(w-1)*(v-1))*((5*t^3-3*t)/2) +
      (c4 + A4*(w+v-2) + C4*(w-1)*(v-1))*((35*t^4-30*t^2+3)/8) +
      (c5 + A5*(w+v-2) + C5*(w-1)*(v-1))*((63*t^5-70*t^3+15*t)/8)
    ∀ w v s t e : ℝ, w*v = s^2 →
      13/20 ≤ s → s ≤ 21/10 → -1 ≤ t → t ≤ 1 →
      0 ≤ e → e ≤ 1/50 → (s < 1 → e ≤ 3/250) →
      0 < 2-2*t+2*e → 9*s*e ≤ (w+v)/2-s →
      10*e^2 ≤ 4*(((12128/19443)*s/(2-2*t+2*e)^3)^2 - (12128/19443)*s/(2-2*t+2*e)^3) + (4*(((12128/19443)*w)^2 - (12128/19443)*w) + 4*(((12128/19443)*v)^2 - (12128/19443)*v))/11 + (287282/6481)/66 -
      L*((if (26/125 : ℝ) ≤ t then (1 : ℝ) else 0) - m/66) - (p w v t + (p w w 1 + p v v 1)/22) := by
  intro p w v s t e hwv hs hs' ht ht' he he' he₀ hy hd
  have hi := lj_radial_identity L c2 c3 c4 c5 A2 A3 A4 A5 C2 C3 C4 C5 m w v s t
    (4*(((12128/19443)*s/(2-2*t+2*e)^3)^2 - (12128/19443)*s/(2-2*t+2*e)^3)) hwv
  dsimp only at hi
  refine le_of_le_of_eq ?_ hi.symm
  have hF := lj_radial_coercivity _ (A2-C2) (A3-C3) (A4-C4) (A5-C5) hfmin
  refine le_add_of_nonneg_of_le ?_ (lj_excess_gap hs he hd hF)
  have hs0 := sub_nonneg.mpr hs
  have hq := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hf) hs0
  let W := F0 + 2*((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11)*(s-13/20)
  have hw : 0 ≤ W := add_nonneg hf0 hq
  refine lj_arc_control s t e ((w+v)/2-s) (2*(4*(((12128/19443)*s)^2 - (12128/19443)*s))/11 + (287282/6481)/66) L m
      (2*s*((16*(12128/19443)^2-2*(C2+C3+C4+C5))/11) - 8*(12128/19443)/11 -
      2*((A2-C2)*((3*t^2-1)/2+1/11) +
      (A3-C3)*((5*t^3-3*t)/2+1/11) +
      (A4-C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (A5-C5)*((63*t^5-70*t^3+15*t)/8+1/11))) W
      (fun t : ℝ => (c2 + 2*(s-1)*A2 + (s-1)^2*C2)*((3*t^2-1)/2+1/11) +
      (c3 + 2*(s-1)*A3 + (s-1)^2*C3)*((5*t^3-3*t)/2+1/11) +
      (c4 + 2*(s-1)*A4 + (s-1)^2*C4)*((35*t^4-30*t^2+3)/8+1/11) +
      (c5 + 2*(s-1)*A5 + (s-1)^2*C5)*((63*t^5-70*t^3+15*t)/8+1/11))
      hs hs' ht ht' he he' he₀ hy hd ?_ ?_ ?_ ?_ ?_ ?_
  · linarith only [hq, hfmin t ht ht']
  · intro h₁ h₂
    dsimp only [W]
    linarith only [hfm t (by linarith) h₂]
  · intro y hy₁ hy₂ ht₂
    exact lj_arc_mvt (c2 + 2*(s-1)*A2 + (s-1)^2*C2) (c3 + 2*(s-1)*A3 + (s-1)^2*C3) (c4 + 2*(s-1)*A4 + (s-1)^2*C4) (c5 + 2*(s-1)*A5 + (s-1)^2*C5) y t (9*s*W) hy₂
      (fun r hr₁ hr₂ => hD s r hs (hy₁.trans hr₁) (hr₂.trans ht₂))
  · intro v hv hv'
    simpa only [add_assoc] using hG s v hv hv'
  · intro h
    simpa only [add_assoc] using ht1 s t hs h ht'
  · intro h h'
    simpa only [add_assoc] using ht2 s t h h' ht'

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

set_option maxHeartbeats 1800000 in
lemma lj_choose_kernel_gap {ι : Type} (r : Finset ι)
    (u : ι → E3) (hu : ∀ i ∈ r, ‖u i‖ = 1) (w : ι → ℝ) (n : ℕ) :
    ∃ (m L : ℝ) (p : ℝ → ℝ → ℝ → ℝ),
      0 ≤ L * (2*(n : ℝ) - 2*m) ∧
      (0 ≤ ∑ i ∈ r, ∑ j ∈ r, p (w i) (w j) ⟪u i, u j⟫) ∧
      ∀ w v s t e : ℝ, w*v = s^2 →
      13/20 ≤ s → s ≤ 21/10 → -1 ≤ t → t ≤ 1 →
      0 ≤ e → e ≤ 1/50 → (s < 1 → e ≤ 3/250) →
      0 < 2-2*t+2*e → 9*s*e ≤ (w+v)/2-s →
      10*e^2 ≤ 4*(((12128/19443)*s/(2-2*t+2*e)^3)^2 - (12128/19443)*s/(2-2*t+2*e)^3) + (4*(((12128/19443)*w)^2 - (12128/19443)*w) + 4*(((12128/19443)*v)^2 - (12128/19443)*v))/11 + (287282/6481)/66 -
      L*((if (26/125 : ℝ) ≤ t then (1 : ℝ) else 0) - m/66) - (p w v t + (p w w 1 + p v v 1)/22) := by
  obtain ⟨m, L, c2, c3, c4, c5, A2, A3, A4, A5, C2, C3, C4, C5, F0, hl,
    hc2, hd2, hc3, hd3, hc4, hd4, hc5, hd5, hf, hf0, hfmin, hfm, hD, hG, ht1, ht2⟩ := lj_choose_support n
  let p := fun w v t : ℝ =>
      (c2 + A2*(w+v-2) + C2*(w-1)*(v-1))*((3*t^2-1)/2) +
      (c3 + A3*(w+v-2) + C3*(w-1)*(v-1))*((5*t^3-3*t)/2) +
      (c4 + A4*(w+v-2) + C4*(w-1)*(v-1))*((35*t^4-30*t^2+3)/8) +
      (c5 + A5*(w+v-2) + C5*(w-1)*(v-1))*((63*t^5-70*t^3+15*t)/8)
  refine ⟨m, L, p, hl, ?_, lj_unequal_gap L c2 c3 c4 c5 A2 A3 A4 A5 C2 C3 C4 C5 F0 m hf hf0 hfmin hfm hD hG ht1 ht2⟩
  have h := lj_weighted_legendre r u hu
  have h2 := lj_radial_form r (fun i j => (3*⟪u i, u j⟫^2-1)/2) w
    (fun a => (h a).1) hc2 hd2
  have h3 := lj_radial_form r (fun i j => (5*⟪u i, u j⟫^3-3*⟪u i, u j⟫)/2) w
    (fun a => (h a).2.1) hc3 hd3
  have h4 := lj_radial_form r (fun i j => (35*⟪u i, u j⟫^4-30*⟪u i, u j⟫^2+3)/8) w
    (fun a => (h a).2.2.1) hc4 hd4
  have h5 := lj_radial_form r (fun i j => (63*⟪u i, u j⟫^5-70*⟪u i, u j⟫^3+15*⟪u i, u j⟫)/8) w
    (fun a => (h a).2.2.2) hc5 hd5

  exact lj_add_kernel r (lj_add_kernel r (lj_add_kernel r h2 h3) h4) h5

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

lemma lj_penalty_shift {A B C D E R : ℝ} (h : R ≤ A + B + C - D - E) :
    0 ≤ A - R + B + C - D - E := by linarith only [h]

/- Every spread in radius costs a nonnegative amount of energy.
    The sum counts both orders of each pair. -/
set_option maxHeartbeats 1800000 in
lemma lj_annular_stability (x : Fin 13 → E3) (hx : Function.Injective x) (c : Fin 13)
    (hb : ∀ i ∈ univ.erase c, ∀ j ∈ univ.erase c, i ≠ j →
      let a := dist (x c) (x i)
      let b := dist (x c) (x j)
      let s := (19443/12128)/(a*b)^3
      let e := (a-b)^2/(2*a*b)
      13/20 ≤ s ∧ s ≤ 21/10 ∧ e ≤ 1/50 ∧ (s < 1 → e ≤ 3/250)) :
    let d := fun i => dist (x c) (x i);
    -(287282/6481 : ℝ) + 5*(∑ i ∈ univ.erase c, ∑ j ∈ univ.erase c,
      ((d i-d j)^2/(2*d i*d j))^2) ≤ energy x := by
  intro d
  let r := univ.erase c
  let gap := fun i j => ((d i-d j)^2/(2*d i*d j))^2
  let u := fun i => (d i)⁻¹ • (x c - x i)
  let w := fun i => (19443/12128)/(d i)^6
  let F := fun i j => 4 * (((dist (x i) (x j) ^ 6)⁻¹)^2 - (dist (x i) (x j) ^ 6)⁻¹)
  have hr : r.card = 12 := by simp [r]
  have hd (i) (hi : i ∈ r) : 0 < d i :=
    dist_pos.mpr (hx.ne (mem_erase.mp hi).1.symm)
  have hu (i) (hi : i ∈ r) : ‖u i‖ = 1 := by
    rw [show u i = (d i)⁻¹ • (x c - x i) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hd i hi)), ← dist_eq_norm]
    exact inv_mul_cancel₀ (hd i hi).ne'
  obtain ⟨n, hn⟩ := lj_angle_count r u
  obtain ⟨m, L, p, hL, hp, hpair⟩ := lj_choose_kernel_gap r u hu w n
  have hsum : energy x = (∑ i ∈ r, F c i) + (∑ i ∈ r, ∑ j ∈ r, F i j)/2 :=
    lj_split_center x c
  have hpen : -(287282/6481 : ℝ) ≤ (∑ i ∈ r, F c i) +
      (∑ i ∈ r, ∑ j ∈ r, (F i j - 10*gap i j))/2 := by
    refine lj_sum_certificate r hr (F c) (fun i j => F i j - 10*gap i j)
      (fun i j => p (w i) (w j) ⟪u i, u j⟫)
      (fun i j => if (26/125 : ℝ) ≤ ⟪u i, u j⟫ then 1 else 0) m L
      (by intros; simp [F,gap]) hp (by rw [hn]; exact hL) ?_
    intro i hi j hj hij
    have hcs := abs_real_inner_le_norm (u i) (u j)
    rw [hu i hi, hu j hj, one_mul, abs_le] at hcs
    obtain ⟨hs, hs', he', he₀⟩ := hb i hi j hj hij
    obtain ⟨hwv, he, hdiff⟩ := lj_radial_means _ _ (hd i hi) (hd j hj)
    obtain ⟨hy, hv⟩ := lj_cosine _ _ _ (hd i hi) (hd j hj) (hx.ne hij)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu i hi, hu j hj, one_pow]
    dsimp only [F]
    rw [hv, lj_radius_term (dist (x c) (x i)), lj_radius_term (dist (x c) (x j))]
    exact lj_penalty_shift (hpair (w i) (w j) _ _ _ hwv hs hs' hcs.1 hcs.2 he he' he₀ hy hdiff)
  simp only [sum_sub_distrib, ← mul_sum] at hpen
  change -(287282/6481 : ℝ) + 5*(∑ i ∈ r, ∑ j ∈ r, gap i j) ≤ energy x
  linarith only [hsum,hpen]

/-- Equality in the annular bound forces a common distance to the center. -/
lemma lj_annulus_equal (x : Fin 13 → E3) (hx : Function.Injective x)
    (he : energy x = -(287282/6481 : ℝ)) (c : Fin 13)
    (hb : ∀ i, i ≠ c →
      13/20 ≤ (19443/12128)/dist (x c) (x i)^6 ∧
        (19443/12128)/dist (x c) (x i)^6 ≤ 21/10) :
    ∃ R : ℝ, 0 < R ∧ ∀ i, i ≠ c → dist (x c) (x i) = R := by
  let r := univ.erase c
  let d := fun i => dist (x c) (x i)
  let g := fun i j => ((d i-d j)^2/(2*d i*d j))^2
  have hd (i) (hi : i ∈ r) : 0 < d i :=
    dist_pos.mpr (hx.ne (mem_erase.mp hi).1.symm)
  have hstab : -(287282/6481 : ℝ) + 5*(∑ i ∈ r, ∑ j ∈ r, g i j) ≤ energy x := by
    refine lj_annular_stability x hx c ?_
    intro i hi j hj _
    exact lj_box _ _ (hd i hi) (hd j hj) (hb i (mem_erase.mp hi).1) (hb j (mem_erase.mp hj).1)
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < r.card by simp [r])
  refine ⟨d j, hd j hj, ?_⟩
  intro i hi
  have hi' : i ∈ r := mem_erase.mpr ⟨hi,mem_univ _⟩
  have hg (k l) : 0 ≤ g k l := sq_nonneg _
  have hle : g i j ≤ ∑ k ∈ r, ∑ l ∈ r, g k l :=
    (single_le_sum (f := fun l => g i l) (fun l _ => hg i l) hj).trans
      (single_le_sum (f := fun k => ∑ l ∈ r, g k l)
        (fun k _ => sum_nonneg fun l _ => hg k l) hi')
  have hz : g i j ≤ 0 := by linarith only [he,hstab,hle]
  change d i = d j
  by_contra hne
  have hp : 0 < (d i-d j)^2/(2*d i*d j) :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      (mul_pos (mul_pos (by norm_num) (hd i hi')) (hd j hj))
  exact (not_lt_of_ge hz) (pow_pos hp _)

end LJ13Plus

namespace LJ13Plus
open Finset

open OMA.S_lennard_jones_cluster_ground_state
open scoped RealInnerProductSpace

/- Twice the Huber cost at r is min_{m ≥ a} r²/m + m. Freezing m at
   a minimizing center turns this into a weighted least-squares problem. -/
lemma lj_huber_support (a r m : ℝ) (ha : 0 < a) (hr : 0 ≤ r) (hm : a ≤ m) :
    (max a r)⁻¹ * r^2 + max a r ≤ m⁻¹ * r^2 + m := by
  have hm' : 0 < m := ha.trans_le hm
  rcases le_total r a with h|h
  · rw [max_eq_left h]
    have hp : 0 ≤ a*m - r^2 := sub_nonneg.mpr
      (by simpa [pow_two] using mul_le_mul h (h.trans hm) hr ha.le)
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) hp]
  · rw [max_eq_right h]
    have hr' : 0 < r := ha.trans_le h
    field_simp
    nlinarith only [sq_nonneg (m-r)]

lemma lj_weighted_origin (x : Fin 13 → E3)
    (hd : ∀ i j, dist (x i) (x j) ≤ 27/2)
    (w : Fin 13 → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ y : E3, (∑ i, w i • (x i-y)) = 0 ∧ ∀ i, ‖x i-y‖ ≤ 27/2 := by
  let W := ∑ i, w i
  have hW : 0 < W := sum_pos (fun i _ => hw i) univ_nonempty
  let y := W⁻¹ • (∑ i, w i • x i)
  have hy : (∑ i, w i • (x i-y)) = 0 := by
    simp_rw [smul_sub]
    rw [sum_sub_distrib, ← sum_smul]
    change (∑ i, w i • x i) - W • (W⁻¹ • (∑ i, w i • x i)) = 0
    rw [smul_smul,mul_inv_cancel₀ hW.ne',one_smul,sub_self]
  refine ⟨y,hy,?_⟩
  intro i
  have hh : W • (x i - y) = ∑ j, w j • (x i - x j) := by
    calc
      _ = ∑ j, (w j • (x i-y) - w j • (x j-y)) := by
          rw [sum_sub_distrib,hy,sub_zero,← sum_smul]
      _ = _ := sum_congr rfl fun j _ => by rw [← smul_sub,sub_sub_sub_cancel_right]
  have hle : ‖W • (x i-y)‖ ≤ W * (27/2) := by
    rw [hh]
    refine le_trans (norm_sum_le _ _) ?_
    change _ ≤ (∑ j, w j) * (27/2)
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hw j),← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hd i j) (hw j).le
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hW] at hle
  exact (mul_le_mul_iff_right₀ hW).mp hle

lemma lj_smooth_origin (x : Fin 13 → E3) (a : ℝ) (ha : 0 < a)
    (hd : ∀ i j, dist (x i) (x j) ≤ 27/2) :
    ∃ z : E3, (∑ i, (max a ‖x i-z‖)⁻¹ • (x i-z)) = 0 ∧
      ∀ i, ‖x i-z‖ ≤ 27/2 := by
  let b (z : E3) (i : Fin 13) := max a ‖x i-z‖
  let F (z : E3) := ∑ i, ((b z i)⁻¹ * ‖x i-z‖^2 + b z i)
  have hb (z i) : 0 < b z i := ha.trans_le (le_max_left _ _)
  have hF : Continuous F := by
    apply continuous_finsetSum
    intro i _
    have hc : Continuous (fun z => b z i) := by unfold b; fun_prop
    exact (((hc.inv₀ (fun z => (hb z i).ne')).mul (by fun_prop)).add hc)
  obtain ⟨z,_,hmin⟩ := (isCompact_closedBall (x 0) (27/2)).exists_isMinOn
    ⟨x 0,Metric.mem_closedBall_self (by norm_num)⟩ hF.continuousOn
  let w (i : Fin 13) := (b z i)⁻¹
  have hw (i) : 0 < w i := inv_pos.mpr (hb z i)
  obtain ⟨y,hy,hyb⟩ := lj_weighted_origin x hd w hw
  have hfy : F z ≤ F y := hmin (show y ∈ Metric.closedBall (x 0) (27/2) by
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
    exact hyb 0)
  have hup : F y ≤ ∑ i, (w i * ‖x i-y‖^2 + b z i) :=
    sum_le_sum fun i _ => lj_huber_support _ _ _ ha (norm_nonneg _) (le_max_left _ _)
  have hsq : F z = (∑ i, (w i * ‖x i-y‖^2 + b z i)) +
      (∑ i, w i) * ‖y-z‖^2 := by
    have horth : ∑ i, ⟪w i • (x i-y),y-z⟫ = 0 := by
      rw [← sum_inner,hy,inner_zero_left]
    calc
      F z = ∑ i, ((w i * ‖x i-y‖^2 + b z i) +
          w i * ‖y-z‖^2 + 2 * ⟪w i • (x i-y),y-z⟫) := by
        apply sum_congr rfl
        intro i _
        change w i * ‖x i-z‖^2 + b z i = _
        rw [show x i-z = (x i-y) + (y-z) by abel, norm_add_sq_real,
          real_inner_smul_left]
        ring
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,← mul_sum,horth,mul_zero,add_zero,← sum_mul]
  have hW : 0 < ∑ i, w i := sum_pos (fun i _ => hw i) univ_nonempty
  have heq : y = z := by
    by_contra hne
    have hp := mul_pos hW (pow_pos (norm_sub_pos_iff.mpr hne) 2)
    linarith only [hfy,hup,hsq,hp]
  subst y
  exact ⟨z,hy,hyb⟩

end LJ13Plus

namespace LJ13Plus
open Finset

open OMA.S_lennard_jones_cluster_ground_state
open scoped RealInnerProductSpace

/-- At the smoothed median, an atom placed at the origin can have
    any unit direction because its weight in the vector sum is zero. -/
lemma lj_smooth_chart (x : Fin 13 → E3)
    (hd : ∀ i j, dist (x i) (x j) ≤ 27/2)
    (hm : ∀ i j, i ≠ j → 41/50 ≤ dist (x i) (x j)^6) :
    ∃ (r : Fin 13 → ℝ) (u : Fin 13 → E3),
      let D := fun i j => r i^2 + r j^2 - 2*r i*r j*⟪u i,u j⟫
      (∀ i, 0 ≤ r i ∧ r i ≤ 13) ∧ (∀ i, ‖u i‖ = 1) ∧
      (∑ i, (r i / max (11/25) (r i)) • u i) = 0 ∧
      (∀ i j, i ≠ j → 79/100 ≤ D i j ∧ 111/125 ≤ r i + r j) ∧
      (∀ i j, 4*(((dist (x i) (x j)^6)⁻¹)^2-(dist (x i) (x j)^6)⁻¹) =
        4*(((12128/19443)/D i j^3)^2-(12128/19443)/D i j^3)) ∧
      ∀ i j, (19443/12128)/dist (x i) (x j)^6 = 1/D i j^3 := by
  let ρ := (19443 / 12128 : ℝ) ^ ((6 : ℝ)⁻¹)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ6 : ρ ^ 6 = 19443 / 12128 := by
    simpa [ρ] using Real.rpow_inv_natCast_pow (x := (19443 / 12128 : ℝ))
      (n := 6) (by norm_num) (by decide)
  obtain ⟨z,hz,hb⟩ := lj_smooth_origin x (ρ*(11/25)) (by positivity) hd
  have hρ₀ : 27/26 ≤ ρ := by
    by_contra! h
    have := pow_lt_pow_left₀ h hρ.le (show 6 ≠ 0 by decide)
    rw [hρ6] at this
    norm_num at this
  have hunit : ∀ i, ∃ u : E3, ‖u‖ = 1 ∧ x i-z = ‖x i-z‖ • u := by
    intro i
    by_cases h : ‖x i-z‖ = 0
    · exact ⟨EuclideanSpace.single 0 (1:ℝ),by simp,by rw [h,zero_smul,norm_eq_zero.mp h]⟩
    · refine ⟨‖x i-z‖⁻¹ • (x i-z),?_,(smul_inv_smul₀ h _).symm⟩
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ h]
  choose u hu hu' using hunit
  let r := fun i => ‖x i-z‖ / ρ
  let D := fun i j => r i^2 + r j^2 - 2*r i*r j*⟪u i,u j⟫
  have hr (i) : ρ * r i = ‖x i-z‖ := mul_div_cancel₀ _ hρ.ne'
  have hr0 (i) : 0 ≤ r i := div_nonneg (norm_nonneg _) hρ.le
  have he (i) : x i-z = (ρ * r i) • u i := by rw [hr i]; exact hu' i
  have hcos (i j) : dist (x i) (x j)^2 = ρ^2 * D i j := by
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right (x i) (x j) z, he i, he j,
      norm_sub_sq_real, norm_smul, norm_smul, hu i, hu j, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hρ.le (hr0 i)),abs_of_nonneg (mul_nonneg hρ.le (hr0 j)),
      real_inner_smul_left,real_inner_smul_right]
    unfold D
    ring
  have h6 (i j) : dist (x i) (x j)^6 = (19443/12128) * D i j^3 := by
    rw [show dist (x i) (x j)^6 = (dist (x i) (x j)^2)^3 by ring,
      hcos,mul_pow,← pow_mul,hρ6]
  refine ⟨r,u,fun i => ⟨hr0 i,(div_le_iff₀ hρ).mpr (by linarith only [hb i,hρ₀])⟩,
    hu,?_,?_,?_,?_⟩
  · rw [← hz]
    apply sum_congr rfl
    intro i _
    rw [← hr i,← mul_max_of_nonneg _ _ hρ.le,he i,smul_smul]
    congr 1
    rw [mul_inv, mul_mul_mul_comm,inv_mul_cancel₀ hρ.ne',one_mul,div_eq_mul_inv,mul_comm]
  · intro i j hij
    have h0 : 0 ≤ D i j := nonneg_of_mul_nonneg_right
      (by rw [← hcos i j]; positivity) (by positivity : 0 < ρ^2)
    have hlow : 79/100 ≤ D i j := by
      have h := hm _ _ hij
      rw [h6] at h
      by_contra! h'
      have hh := pow_lt_pow_left₀ h' h0 (show 3 ≠ 0 by decide)
      linarith only [hh,h]
    have ht := abs_real_inner_le_norm (u i) (u j)
    rw [hu i,hu j,one_mul,abs_le] at ht
    have hsum : D i j ≤ (r i + r j)^2 := by
      unfold D
      nlinarith only [mul_nonneg (mul_nonneg (hr0 i) (hr0 j))
        (by linarith only [ht.1] : 0 ≤ 1+⟪u i,u j⟫)]
    refine ⟨hlow,?_⟩
    by_contra! h
    have := pow_lt_pow_left₀ h (add_nonneg (hr0 i) (hr0 j)) (show 2 ≠ 0 by decide)
    linarith only [this,hsum,hlow]
  · intro i j
    have h : (dist (x i) (x j)^6)⁻¹ = (12128/19443)/D i j^3 := by
      rw [h6,mul_inv,show ((19443/12128:ℝ))⁻¹ = 12128/19443 by norm_num,
        div_eq_mul_inv (12128/19443:ℝ) (D i j^3)]
    rw [h]
  · intro i j
    change (19443/12128)/dist (x i) (x j)^6 = 1/D i j^3
    rw [h6,div_eq_mul_inv,mul_inv,← mul_assoc,
      mul_inv_cancel₀ (show (19443/12128:ℝ) ≠ 0 by norm_num),div_eq_mul_inv]

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

/-- Linear spherical harmonic, allowing different weights on the two sides. -/
lemma lj_bilinear_inner (u : Fin 13 → E3) (w v : Fin 13 → ℝ) :
    (∑ i, ∑ j, w i * v j * ⟪u i, u j⟫) =
      ⟪∑ i, w i • u i, ∑ j, v j • u j⟫ := by
  rw [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc,
    mul_left_comm]

lemma lj_harmonic_index (u : Fin 13 → E3) (hu : ∀ i, ‖u i‖ = 1)
    (w : Fin 13 → ℝ) (l : Fin 6) :
    0 ≤ ∑ i, ∑ j, w i * w j *
      ((fun t : ℝ => (![(1 : ℝ), t, (3*t^2-1)/2, (5*t^3-3*t)/2,
          (35*t^4-30*t^2+3)/8, (63*t^5-70*t^3+15*t)/8] : Fin 6 → ℝ) l) ⟪u i, u j⟫) := by
  obtain ⟨h2, h3, h4, h5⟩ := lj_weighted_legendre univ u (fun i _ => hu i) w
  fin_cases l
  · change 0 ≤ ∑ i, ∑ j, w i * w j * 1
    simp only [mul_one]
    exact lj_rank_one _ w
  · change 0 ≤ ∑ i, ∑ j, w i * w j * ⟪u i, u j⟫
    rw [lj_bilinear_inner, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma lj_family_sum {β : Type} [Fintype β] (A : Fin 13 → Fin 13 → β → ℝ)
    (ha : ∀ b, 0 ≤ ∑ i, ∑ j, A i j b) :
    0 ≤ ∑ i, ∑ j, ∑ b, A i j b := by
  have h : 0 ≤ ∑ b, ∑ i, ∑ j, A i j b := sum_nonneg (fun b _ => ha b)
  rw [sum_comm] at h
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [sum_comm]

/- The mixed first-degree term sums to zero about the smoothed median.
    This leaves every coefficient involving the balancing weight free. -/
set_option maxHeartbeats 650000 in
lemma lj_positive_kernel (r : Fin 13 → ℝ) (u : Fin 13 → E3) (hu : ∀ i, ‖u i‖ = 1)
    (hz : (∑ i, (r i / max (11/25) (r i)) • u i) = 0)
    (f : Fin 6 → Fin 7 → ℝ → ℝ) (g : ℝ → ℝ) :
    let η := fun r : ℝ => r / max (11/25) r
    let p := fun r s t : ℝ =>
      (∑ l : Fin 6, (∑ k : Fin 7, f l k r * f l k s) *
        (![(1 : ℝ), t, (3*t^2-1)/2, (5*t^3-3*t)/2,
          (35*t^4-30*t^2+3)/8, (63*t^5-70*t^3+15*t)/8] : Fin 6 → ℝ) l) +
      (η r * g s + g r * η s) * t
    0 ≤ ∑ i, ∑ j, p (r i) (r j) ⟪u i, u j⟫ := by
  intro η p
  unfold p
  apply lj_add_kernel
  · apply lj_family_sum
    intro l
    simp only [sum_mul]
    apply lj_family_sum
    intro k
    exact lj_harmonic_index u hu (fun i => f l k (r i)) l
  · simp only [add_mul, sum_add_distrib]
    rw [lj_bilinear_inner u (fun i => η (r i)) (fun i => g (r i)),
      lj_bilinear_inner u (fun i => g (r i)) (fun i => η (r i))]
    simp only [η, hz, inner_zero_right, inner_zero_left, add_zero, le_refl]

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

/-- The thirteen diagonal entries are recovered by adding their average
    share to each ordered off-diagonal pair. -/
lemma lj_median_sum (P A V : Fin 13 → Fin 13 → ℝ)
    (hV : ∀ i, V i i = 0)
    (hP : 0 ≤ ∑ i, ∑ j, P i j)
    (hA : 0 ≤ ∑ i, ∑ j, if i = j then 0 else A i j)
    (h : ∀ i j, i ≠ j →
      P i j + (P i i + P j j)/24 + A i j ≤ V i j + (287282/6481 - 78/10000000)/78) :
    -(287282/6481 - 78/10000000 : ℝ) ≤ (∑ i, ∑ j, V i j)/2 := by
  let W := fun i => (287282/6481 - 78/10000000)/156 - P i i / 24
  have hrow (i : Fin 13) :
      (∑ j, (P i j + (if i = j then 0 else A i j))) ≤
        (∑ j, (V i j + W i + W j + if i = j then P i i-2*W i else 0)) := by
    refine sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl, hV]
      linarith
    · rw [if_neg hij, if_neg hij]
      dsimp only [W]
      linarith only [h i j hij]
  have htotal := sum_le_sum (s := univ) fun i _ => hrow i
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fin, Nat.cast_ofNat, sum_ite_eq, mem_univ, if_true, sum_sub_distrib] at htotal
  have hw : (∑ i, W i) = (287282/6481 - 78/10000000)/12 - (∑ i, P i i)/24 := by
    simp only [W, sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, card_univ,
      Fintype.card_fin, Nat.cast_ofNat]
    ring
  linarith only [htotal, hP, hA, hw]

lemma lj_omit_diag (f : Fin 13 → ℝ) (i : Fin 13) :
    (∑ j, if i = j then 0 else f j) = (∑ j, f j) - f i := by
  have h (j) : (if i = j then 0 else f j) =
      f j - (if i = j then f j else 0) := by
    split <;> simp
  simp only [h, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]

/-- At each ordinary vertex, exactly one of the twelve incident bonds
    goes to the exceptional vertex. -/
lemma lj_incidence (c : Fin 13) (w : Fin 13 → ℝ) (hc : w c = 0) :
    let β := fun i => (if i = c then (1 : ℝ) else 0) - 1/12
    (∑ i, ∑ j, if i = j then 0 else β j * w i + β i * w j) = 0 := by
  intro β
  have hβ : ∑ j, β j = -(1/12 : ℝ) := by
    norm_num [β, sum_sub_distrib]
  have hrow (i : Fin 13) : (∑ j, if i = j then 0 else β j * w i) = 0 := by
    rw [lj_omit_diag (fun j => β j * w i), ← sum_mul, hβ]
    by_cases hi : i = c
    · simp [hi, hc]
    · simp [β, hi]
  have hsum : (∑ i, ∑ j, if i = j then 0 else β j * w i) = 0 := by simp [hrow]
  have htotal : (∑ i, ∑ j, if i = j then 0 else β i * w j) = 0 := by
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_) hsum
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  have hsplit (i j : Fin 13) :
      (if i = j then 0 else β j * w i + β i * w j) =
        (if i = j then 0 else β j * w i) + (if i = j then 0 else β i * w j) := by
    split <;> simp
  simp only [hsplit, sum_add_distrib, hsum, htotal, add_zero]

/-- One far unordered pair contributes twice to the ordered sum. -/
lemma lj_one_far (J : Fin 13 → Fin 13 → ℝ) (hn : ∀ i j, 0 ≤ J i j)
    (c k : Fin 13) (h : c ≠ k) (hck : J c k = 1) (hkc : J k c = 1) :
    0 ≤ ∑ i, ∑ j, if i = j then 0 else J i j - 1/78 := by
  let F := fun i j => if i = j then 0 else J i j
  have hF (i j) : 0 ≤ F i j := by unfold F; split; exact le_rfl; exact hn i j
  have hrow (i j : Fin 13) (hne : i ≠ j) (hone : J i j = 1) :
      1 ≤ ∑ m, F i m := by
    have hle := single_le_sum (f := F i) (s := univ) (fun m _ => hF i m) (mem_univ j)
    simpa only [F, if_neg hne, hone] using hle
  have hle : (∑ i ∈ ({c,k} : Finset (Fin 13)), ∑ j, F i j) ≤ ∑ i, ∑ j, F i j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sum_nonneg fun j _ => hF i j
  rw [sum_pair h] at hle
  have hh := (add_le_add (hrow c k h hck) (hrow k c h.symm hkc)).trans hle
  have hw (i j) : (if i = j then 0 else J i j - 1/78) =
      F i j - (if i = j then 0 else 1/78) := by unfold F; split <;> simp
  have hc (i : Fin 13) : (∑ j : Fin 13, if i = j then 0 else (1/78 : ℝ)) = 12/78 := by
    rw [lj_omit_diag (fun _ => 1/78)]
    norm_num
  simp only [hw, sum_sub_distrib, hc, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fin, Nat.cast_ofNat]
  linarith only [hh]

lemma lj_median_aux (c k : Fin 13) (h : c ≠ k) (w : Fin 13 → ℝ) (hc : w c = 0)
    (L : ℝ) (hl : 0 ≤ L) (J : Fin 13 → Fin 13 → ℝ) (hn : ∀ i j, 0 ≤ J i j)
    (hck : J c k = 1) (hkc : J k c = 1) :
    let β := fun i => (if i = c then (1 : ℝ) else 0) - 1/12
    0 ≤ ∑ i, ∑ j, if i = j then 0 else
      β j * w i + β i * w j + L * (J i j - 1/78) := by
  intro β
  have hI : (∑ i, ∑ j, if i = j then 0 else β j * w i + β i * w j) = 0 :=
    lj_incidence c w hc
  have hsplit (i j : Fin 13) :
      (if i = j then 0 else β j * w i + β i * w j + L * (J i j - 1/78)) =
        (if i = j then 0 else β j * w i + β i * w j) +
        L * (if i = j then 0 else J i j - 1/78) := by split <;> simp
  simp only [hsplit, sum_add_distrib, hI, zero_add, ← mul_sum]
  exact mul_nonneg hl (lj_one_far J hn c k h hck hkc)

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

/-- A radial support when all particles lie outside the smoothing radius.
    The six angular modes have seven squares each. The mixed linear
    harmonic is unrestricted. All three arguments here are real scalars. -/
def H1 : Prop :=
  ∃ (f : Fin 6 → Fin 7 → ℝ → ℝ) (g : ℝ → ℝ),
    let η := fun r : ℝ => r / max (11/25) r
    let p := fun r s t : ℝ =>
      (∑ l : Fin 6, (∑ k : Fin 7, f l k r * f l k s) *
        (![(1 : ℝ), t, (3*t^2-1)/2, (5*t^3-3*t)/2,
          (35*t^4-30*t^2+3)/8, (63*t^5-70*t^3+15*t)/8] : Fin 6 → ℝ) l) +
      (η r * g s + g r * η s) * t
    ∀ r s t : ℝ, 11/25 ≤ r → r ≤ 13 → 11/25 ≤ s → s ≤ 13 →
      -1 ≤ t → t ≤ 1 →
      let D := r^2 + s^2 - 2*r*s*t
      79/100 ≤ D →
      p r s t + (p r r 1 + p s s 1)/24 ≤
        4*(((12128/19443)/D^3)^2-(12128/19443)/D^3) + (287282/6481 - 78/10000000)/78

/-- One exceptional radius a. The additional terms use the known
    incidence of the exceptional particle and the existence of a far
    bond to it. The complementary case is covered by the annulus bound. -/
def H2 : Prop :=
  ∀ a : ℝ, 0 ≤ a → a ≤ 11/25 →
  ∃ (f : Fin 6 → Fin 7 → ℝ → ℝ) (g α : ℝ → ℝ) (L : ℝ),
    0 ≤ L ∧ α a = 0 ∧
    let η := fun r : ℝ => r / max (11/25) r
    let p := fun r s t : ℝ =>
      (∑ l : Fin 6, (∑ k : Fin 7, f l k r * f l k s) *
        (![(1 : ℝ), t, (3*t^2-1)/2, (5*t^3-3*t)/2,
          (35*t^4-30*t^2+3)/8, (63*t^5-70*t^3+15*t)/8] : Fin 6 → ℝ) l) +
      (η r * g s + g r * η s) * t
    let β := fun r => (if r = a then (1 : ℝ) else 0) - 1/12
    ∀ r s t : ℝ, (r = a ∨ 111/125 - a ≤ r) → r ≤ 13 →
      (s = a ∨ 111/125 - a ≤ s) → s ≤ 13 → (r ≠ a ∨ s ≠ a) →
      -1 ≤ t → t ≤ 1 →
      let D := r^2 + s^2 - 2*r*s*t
      79/100 ≤ D →
      p r s t + (p r r 1 + p s s 1)/24 +
        (β s * α r + β r * α s +
          L * ((if (r = a ∨ s = a) ∧ 20/13 ≤ D^3 then 1 else 0) - 1/78)) ≤
        4*(((12128/19443)/D^3)^2-(12128/19443)/D^3) + (287282/6481 - 78/10000000)/78

lemma lj_double_energy (x : Fin 13 → E3) :
    let F := fun i j => 4 * (((dist (x i) (x j) ^ 6)⁻¹)^2 - (dist (x i) (x j) ^ 6)⁻¹)
    energy x = (∑ i, ∑ j, F i j)/2 := by
  intro F
  have hd (i) : F i i = 0 := by simp [F]
  have hs (i j) : F i j = F j i := by unfold F; rw [dist_comm]
  have hsum : 2 * energy x = ∑ i, ∑ j, F i j := by
    rw [lj_energy_edges, ← lj_pair_sum F hd]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs j i, ← two_mul]
    simp only [F, zpow_neg, zpow_ofNat, inv_pow, ← pow_mul]
  linarith only [hsum]

set_option maxHeartbeats 900000 in
lemma lj_median_support (x : Fin 13 → E3) (r : Fin 13 → ℝ) (u : Fin 13 → E3)
    (hu : ∀ i, ‖u i‖ = 1) (hz : (∑ i, (r i / max (11/25) (r i)) • u i) = 0)
    (f : Fin 6 → Fin 7 → ℝ → ℝ) (g : ℝ → ℝ)
    (A : Fin 13 → Fin 13 → ℝ) (hA : 0 ≤ ∑ i, ∑ j, if i = j then 0 else A i j)
    (h :
      let η := fun r : ℝ => r / max (11/25) r
      let p := fun r s t : ℝ =>
        (∑ l : Fin 6, (∑ k : Fin 7, f l k r * f l k s) *
          (![(1 : ℝ), t, (3*t^2-1)/2, (5*t^3-3*t)/2,
            (35*t^4-30*t^2+3)/8, (63*t^5-70*t^3+15*t)/8] : Fin 6 → ℝ) l) +
        (η r * g s + g r * η s) * t
      ∀ i j, i ≠ j → -1 ≤ ⟪u i, u j⟫ → ⟪u i, u j⟫ ≤ 1 →
        p (r i) (r j) ⟪u i, u j⟫ + (p (r i) (r i) 1 + p (r j) (r j) 1)/24 + A i j ≤
        4*(((dist (x i) (x j)^6)⁻¹)^2-(dist (x i) (x j)^6)⁻¹) + (287282/6481 - 78/10000000)/78) :
    -(287282/6481 - 78/10000000 : ℝ) ≤ energy x := by
  rw [lj_double_energy x]
  refine lj_median_sum _ A _ (by intro i; simp) (lj_positive_kernel r u hu hz f g) hA ?_
  intro i j hij
  have hcs := abs_real_inner_le_norm (u i) (u j)
  rw [hu i, hu j, one_mul, abs_le] at hcs
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu i, hu j, one_pow]
  exact h i j hij hcs.1 hcs.2

set_option maxHeartbeats 1350000 in
lemma lj_median_exclusion (h₁ : H1) (h₂ : H2)
    (x : Fin 13 → E3) (r : Fin 13 → ℝ) (u : Fin 13 → E3)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 13)
    (hu : ∀ i, ‖u i‖ = 1) (hz : (∑ i, (r i / max (11/25) (r i)) • u i) = 0) :
    let D := fun i j => r i^2 + r j^2 - 2*r i*r j*⟪u i,u j⟫
    (∀ i j, i ≠ j → 79/100 ≤ D i j ∧ 111/125 ≤ r i + r j) →
    (∀ i j, 4*(((dist (x i) (x j)^6)⁻¹)^2-(dist (x i) (x j)^6)⁻¹) =
        4*(((12128/19443)/D i j^3)^2-(12128/19443)/D i j^3)) →
    (∀ c, r c < 11/25 → ∃ k, c ≠ k ∧ 20/13 ≤ D c k ^ 3) →
    -(287282/6481 - 78/10000000 : ℝ) ≤ energy x := by
  intro D hsep hv hfar
  by_cases hall : ∀ i, 11/25 ≤ r i
  · obtain ⟨f, g, hp⟩ := h₁
    refine lj_median_support x r u hu hz f g (fun _ _ => 0) (by simp) ?_
    intro η p i j hij ht ht'
    rw [add_zero, hv]
    exact hp _ _ _ (hall i) (hr i).2 (hall j) (hr j).2 ht ht' (hsep i j hij).1
  push Not at hall
  obtain ⟨c, hc⟩ := hall
  obtain ⟨k, hck, hd⟩ := hfar c hc
  have hgap (i) (hi : i ≠ c) : 111/125 - r c ≤ r i :=
    sub_le_iff_le_add.mpr (hsep i c hi).2
  have heq (i) : r i = r c ↔ i = c := by
    refine ⟨fun he => Classical.byContradiction fun hi => ?_, fun h => congrArg r h⟩
    linarith only [hgap i hi, hc, he]
  have hdom (i) : r i = r c ∨ 111/125 - r c ≤ r i :=
    (eq_or_ne i c).imp (heq i).2 (hgap i)
  obtain ⟨f, g, α, L, hL, ha, hp⟩ := h₂ _ (hr c).1 hc.le
  let J := fun i j => if (r i = r c ∨ r j = r c) ∧ 20/13 ≤ D i j ^ 3 then (1 : ℝ) else 0
  have hj (i j) : 0 ≤ J i j := by unfold J; split <;> norm_num
  have hj₁ : J c k = 1 := if_pos ⟨Or.inl rfl, hd⟩
  have hsym : D k c = D c k := by
    unfold D
    rw [real_inner_comm (u k) (u c)]
    ring
  have hj₂ : J k c = 1 := if_pos ⟨Or.inr rfl, hsym.symm ▸ hd⟩
  have hA := lj_median_aux c k hck (fun i => α (r i)) ha L hL J hj hj₁ hj₂
  refine lj_median_support x r u hu hz f g _ hA ?_
  intro η p i j hij ht ht'
  have hn : r i ≠ r c ∨ r j ≠ r c := by
    by_cases hi : i = c
    · exact Or.inr (mt (heq j).mp (by exact fun hjc => hij (hi.trans hjc.symm)))
    · exact Or.inl (mt (heq i).mp hi)
  rw [hv]
  have h := hp _ _ _ (hdom i) (hr i).2 (hdom j) (hr j).2 hn ht ht' (hsep i j hij).1
  unfold J
  simpa only [heq] using h

end LJ13Plus

namespace LJ13Plus
open Finset

namespace BernsteinPack

/- A tensor occupies three consecutive blocks of unsigned digits.
   The least significant index is k, then j, i, and finally the
   component t. The coefficient bound is tracked in bits. -/
def mask (w : ℕ) : ℕ := (1 <<< w) - 1

def copies (w count a : ℕ) : ℕ :=
  (mask (w*count) / mask w) * a

def digit (w q a : ℕ) : ℕ :=
  (a >>> (w*q)) % (1 <<< w)

def slot (w n m l a t i j k : ℕ) : ℕ :=
  digit w (((t*(n+1)+i)*(m+1)+j)*(l+1)+k) a

def Bound (w b a : ℕ) : Prop := ∀ q, digit w q a < 2^b

def checkWidth (w n m l b a : ℕ) : Bool :=
  (a &&& copies w (3*(n+1)*(m+1)*(l+1)) (mask b)) == a

/-- All parallel tensor lines are subdivided at their midpoints.
    At stage k, the first component holds the Pascal sums and the
    other two components accumulate the boundary values. -/
def sweep (s n m a : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (a, a &&& m, a &&& (m <<< (n*s)))
  | k+1 =>
    let z := sweep s n m a k
    let y := z.1 + (z.1 >>> s)
    (y, z.2.1 * 2 + ((y &&& m) <<< ((k+1)*s)),
      z.2.2 * 2 + (y &&& (m <<< ((n-(k+1))*s))))

def halve (w n stride blocks a : ℕ) : ℕ × ℕ :=
  let s := w*stride
  let m := copies (s*(n+1)) blocks (mask s)
  (sweep s n m a n).2

def child (w n m l axis a : ℕ) (right : Bool) : ℕ :=
  let both := if axis == 0 then halve w n ((m+1)*(l+1)) 3 a
    else if axis == 1 then halve w m (l+1) (3*(n+1)) a
    else halve w l 1 (3*(n+1)*(m+1)) a
  if right then both.2 else both.1

def tx (dir : Bool) (d : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if dir then 2^i * ∑ p ∈ range (d-i+1), (d-i).choose p * f (i+p)
  else 2^(d-i) * ∑ p ∈ range (i+1), i.choose p * f p

def plane (w size a t : ℕ) : ℕ :=
  (a >>> (w*(size*t))) &&& mask (w*size)

def linear (w size a x y z c : ℕ) : ℕ :=
  x * plane w size a 0 + y * plane w size a 1 + z * plane w size a 2 +
    c * copies w size 1

/-- Each top bit tests a single signed linear inequality. The first
    check bounds both unsigned contributions below the top bit. -/
def sign (w n m l b a : ℕ) (x y z c : ℤ) : Bool :=
  let size := (n+1)*(m+1)*(l+1)
  let hi := 1 <<< (w-1)
  let T := copies w size hi
  let pos := linear w size a x.toNat y.toNat z.toNat c.toNat
  let neg := linear w size a (-x).toNat (-y).toNat (-z).toNat (-c).toNat
  decide (0 < w ∧ (x.natAbs+y.natAbs+z.natAbs)*(1 <<< b) + c.natAbs < hi) &&
    ((T + pos - neg) &&& T == T)

end BernsteinPack

end LJ13Plus

namespace LJ13Plus
open Finset

namespace BernsteinPack

variable {w b a d i j n m l k p q r s x y z c size : ℕ}

lemma digit_def (w i a : ℕ) : digit w i a = a / (2^w)^i % 2^w := by
  simp only [digit,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,pow_mul]

lemma mask_def (w : ℕ) : mask w = 2^w-1 := by
  simp only [mask,Nat.shiftLeft_eq,one_mul]

lemma digit_zero (w a : ℕ) : digit w 0 a = a % 2^w := by simp [digit_def]

lemma digit_succ (w i a : ℕ) : digit w (i+1) a = digit w i (a / 2^w) := by
  rw [digit_def,digit_def,pow_succ',Nat.div_div_eq_div_mul]

lemma digit_lt (w i a : ℕ) : digit w i a < 2^w := by
  rw [digit_def]
  exact Nat.mod_lt _ (Nat.two_pow_pos w)

lemma digit_empty (w i : ℕ) : digit w i 0 = 0 := by simp [digit_def]

lemma digit_mul {x c : ℕ} (h : ∀ i, c * digit w i x < 2^w) (i : ℕ) :
    digit w i (c*x) = c * digit w i x := by
  induction i generalizing x with
  | zero =>
    have h₀ := h 0
    rw [digit_zero] at h₀
    rw [digit_zero,digit_zero]
    conv_lhs =>
      rw [← Nat.div_add_mod x (2^w),mul_add,mul_left_comm c (2^w),add_comm,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h₀]
  | succ i ih =>
    have h₀ := h 0
    rw [digit_zero] at h₀
    have he : c*x / 2^w = c*(x/2^w) := by
      conv_lhs =>
        rw [← Nat.div_add_mod x (2^w),mul_add,mul_left_comm c (2^w),
          Nat.mul_add_div (Nat.two_pow_pos w),Nat.div_eq_of_lt h₀,add_zero]
    rw [digit_succ,he,digit_succ]
    exact ih (fun j => by rw [← digit_succ]; exact h _)

lemma digit_add (h : ∀ i, digit w i x + digit w i y < 2^w) (i : ℕ) :
    digit w i (x+y) = digit w i x + digit w i y := by
  induction i generalizing x y with
  | zero =>
    have h₀ := h 0
    simp only [digit_zero] at h₀ ⊢
    rw [Nat.add_mod,Nat.mod_eq_of_lt h₀]
  | succ i ih =>
    have h₀ := h 0
    simp only [digit_zero] at h₀
    rw [digit_succ,Nat.add_div (Nat.two_pow_pos w),if_neg (by omega),add_zero,
      digit_succ,digit_succ]
    exact ih (fun j => by simp only [← digit_succ]; exact h _)

lemma digit_restore (h : ∀ i, digit w i y ≤ digit w i (x+y)) (i : ℕ) :
    digit w i (x+y) = digit w i x + digit w i y := by
  induction i generalizing x y with
  | zero =>
    have h₀ := h 0
    simp only [digit_zero] at h₀ ⊢
    rw [Nat.add_mod x y] at h₀ ⊢
    have hl := Nat.mod_lt x (Nat.two_pow_pos w)
    have hr := Nat.mod_lt y (Nat.two_pow_pos w)
    apply Nat.mod_eq_of_lt
    by_contra! hbad
    rw [Nat.mod_eq_sub_mod hbad,
      Nat.mod_eq_of_lt (show x%2^w+y%2^w-2^w < 2^w by omega)] at h₀
    omega
  | succ i ih =>
    have h₀ := h 0
    simp only [digit_zero] at h₀
    rw [Nat.add_mod x y] at h₀
    have hl := Nat.mod_lt x (Nat.two_pow_pos w)
    have hr := Nat.mod_lt y (Nat.two_pow_pos w)
    have hdiv : (x+y) / 2^w = x/2^w + y/2^w := by
      rw [Nat.add_div (Nat.two_pow_pos w),if_neg,add_zero]
      intro hbad
      rw [Nat.mod_eq_sub_mod hbad,
      Nat.mod_eq_of_lt (show x%2^w+y%2^w-2^w < 2^w by omega)] at h₀
      omega
    rw [digit_succ,hdiv,digit_succ,digit_succ]
    apply ih
    intro j
    rw [←hdiv,←digit_succ,←digit_succ]
    exact h _

lemma digit_and (w i x y : ℕ) :
    digit w i (x &&& y) = digit w i x &&& digit w i y := by
  simp only [digit,Nat.shiftLeft_eq,one_mul,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

lemma digit_sum {f : ℕ → ℕ} (hi : i < size) (hf : ∀ j < size, f j < 2^w) :
    digit w i (∑ j ∈ range size, f j * (2^w)^j) = f i := by
  induction size generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ',pow_zero,mul_one,add_comm]
    have h : (∑ j ∈ range n, f (j+1) * (2^w)^(j+1)) =
        2^w * ∑ j ∈ range n, f (j+1)*(2^w)^j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [h]
    cases i with
    | zero =>
      rw [digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ i =>
      rw [digit_succ,Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt (hf 0 (by omega)),zero_add]
      exact ih (f := fun j => f (j+1)) (by omega) (fun j hj => hf _ (by omega))

lemma digit_comp (a i : ℕ) (hj : j < p) :
    digit w (i*p+j) a = digit w j (digit (w*p) i a) := by
  rw [digit_def,digit_def,digit_def,pow_add,pow_mul  _ i p,
    pow_mul 2 w p,← Nat.div_div_eq_div_mul]
  have he : (2^w)^p = (2^w)^j * (2^w * (2^w)^(p-(j+1))) := by
    rw [← pow_succ',← pow_add]
    congr 1
    omega
  rw [show ((2^w)^p)^i = ((2^w)^i)^p from by simp only [←pow_mul]; congr 1; ring]
  rw [he,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]

lemma copies_sum (hw : 0 < w) (n a : ℕ) :
    copies w n a = ∑ i ∈ range n, a * (2^w)^i := by
  have h : 2 ≤ 2^w := Nat.one_lt_two_pow hw.ne'
  unfold copies
  rw [mask_def,mask_def,pow_mul,← Nat.geomSum_eq h,mul_comm, mul_sum]

lemma digit_copies (hw : 0 < w) (ha : a < 2^w) (i n : ℕ) :
    digit w i (copies w n a) = if i < n then a else 0 := by
  by_cases h : i < n
  · rw [if_pos h, copies_sum hw]
    exact digit_sum (f := fun _ => a) h (fun _ _ => ha)
  rw [if_neg h, digit_def]
  have hmax : copies w n a ≤ mask (w*n) := by
    apply le_trans (b := copies w n (mask w))
    · exact Nat.mul_le_mul_left _ (by rw [mask_def]; omega)
    unfold copies
    rw [Nat.div_mul_cancel (by rw [mask_def,mask_def]; exact Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right w n))]
  have hle : (2^w)^n ≤ (2^w)^i := Nat.pow_le_pow_right (by positivity) (by omega)
  rw [mask_def,pow_mul] at hmax
  have hn : 0 < (2^w)^n := by positivity
  rw [Nat.div_eq_of_lt (by omega),Nat.zero_mod]

lemma digit_mask (hw : 0 < w) (i n : ℕ) :
    digit w i (mask (w*n)) = if i < n then 2^w-1 else 0 := by
  have h := digit_copies hw (a := 2^w-1) (by have := Nat.two_pow_pos w; omega) i n
  have he : copies w n (2^w-1) = mask (w*n) := by
    unfold copies
    rw [mask_def,mask_def,Nat.div_mul_cancel (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right w n))]
  rwa [he] at h

lemma checkWidth_ok (hb : b ≤ w) (h : checkWidth w n m l b a = true) : Bound w b a := by
  intro q
  by_cases hw : 0 < w
  · let s := 3*(n+1)*(m+1)*(l+1)
    have h₀ := Nat.two_pow_pos b
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    have h₂ : mask b < 2^w := by rw [mask_def]; omega
    have he : (a &&& copies w s (mask b)) = a := beq_iff_eq.mp h
    have hle : digit w q a ≤ digit w q (copies w s (mask b)) := by
      conv_lhs => rw [← he,digit_and]
      exact Nat.and_le_right
    rw [digit_copies hw h₂,mask_def] at hle
    split at hle <;> omega
  have hn := digit_lt w q a
  have he : w = 0 := by omega
  subst w
  rw [pow_zero] at hn
  have := Nat.two_pow_pos b
  omega

lemma digit_shr (w i x k : ℕ) : digit w i (x >>> (w*k)) = digit w (i+k) x := by
  rw [digit_def,digit_def,Nat.shiftRight_eq_div_pow,pow_mul,Nat.div_div_eq_div_mul,
    add_comm i k,pow_add]

lemma digit_shl (w i x k : ℕ) :
    digit w i (x <<< (w*k)) = if k ≤ i then digit w (i-k) x else 0 := by
  rw [digit_def,Nat.shiftLeft_eq,pow_mul]
  by_cases h : k ≤ i
  · rw [if_pos h,digit_def]
    have he : (2^w)^i = (2^w)^k * (2^w)^(i-k) := by rw [←pow_add,Nat.add_sub_of_le h]
    conv_lhs =>
      rw [he,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (by positivity)]
  rw [if_neg h]
  have he : (2^w)^k = (2^w * (2^w)^(k-(i+1))) * (2^w)^i := by
    rw [←pow_succ',←pow_add]; congr 1; omega
  rw [he,← mul_assoc,Nat.mul_div_cancel _ (by positivity),mul_left_comm x,Nat.mul_mod_right]

lemma and_mask (x w : ℕ) (h : x < 2^w) : x &&& (2^w-1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h]

lemma plane_digit (hw : 0 < w) (size a i t : ℕ) :
    digit w i (plane w size a t) = if i < size then digit w (i+size*t) a else 0 := by
  rw [plane,digit_and,digit_mask hw,digit_shr]
  split
  · exact and_mask _ _ (digit_lt _ _ _)
  · exact Nat.and_zero _

lemma linear_digit (hw : 0 < w) (ha : Bound w b a)
    (h : (x+y+z)*2^b + c < 2^w) (i size : ℕ) :
    digit w i (linear w size a x y z c) =
      if i < size then x*digit w (i+size*0) a + y*digit w (i+size*1) a +
        z*digit w (i+size*2) a + c else 0 := by
  let P := plane w size a
  let C := copies w size 1
  have hp (u t j : ℕ) : u * digit w j (P t) ≤ u*2^b := by
    apply Nat.mul_le_mul_left
    rw [show P t = plane w size a t from rfl,plane_digit hw]; split
    · exact (ha _).le
    · exact Nat.zero_le _
  have hc (j) : c * digit w j C ≤ c := by
    rw [show C = copies w size 1 from rfl,digit_copies hw (Nat.one_lt_two_pow hw.ne')]
    split <;> simp
  simp only [add_mul] at h
  have h₀ := digit_mul (w := w) (c := x) (x := P 0)
    (fun j => by have := hp x 0 j; omega)
  have h₁ := digit_mul (w := w) (c := y) (x := P 1)
    (fun j => by have := hp y 1 j; omega)
  have h₂ := digit_mul (w := w) (c := z) (x := P 2)
    (fun j => by have := hp z 2 j; omega)
  have h₃ := digit_mul (w := w) (c := c) (x := C)
    (fun j => by have := hc j; omega)
  have h₄ := digit_add (w := w) (x := x*P 0) (y := y*P 1)
    (fun j => by rw [h₀,h₁]; have := hp x 0 j; have := hp y 1 j; omega)
  have h₅ := digit_add (w := w) (x := x*P 0 + y*P 1) (y := z*P 2)
    (fun j => by rw [h₄,h₀,h₁,h₂]; have := hp x 0 j; have := hp y 1 j; have := hp z 2 j; omega)
  have h₆ := digit_add (w := w) (x := x*P 0 + y*P 1 + z*P 2) (y := c*C)
    (fun j => by
       rw [h₅,h₄,h₀,h₁,h₂,h₃]
       have := hp x 0 j; have := hp y 1 j; have := hp z 2 j; have := hc j; omega)
  change digit w i (x*P 0 + y*P 1 + z*P 2 + c*C) = _
  rw [h₆,h₅,h₄,h₀,h₁,h₂,h₃]
  simp only [P,C,plane_digit hw,digit_copies hw (Nat.one_lt_two_pow hw.ne')]
  split <;> simp

lemma linear_bound (hw : 0 < w) (ha : Bound w b a)
    (h : (x+y+z)*2^b + c < 2^w) (i size : ℕ) :
    digit w i (linear w size a x y z c) ≤ (x+y+z)*2^b+c := by
  rw [linear_digit hw ha h]
  split
  · rw [add_mul,add_mul]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (ha _).le) (Nat.mul_le_mul_left _ (ha _).le))
      (Nat.mul_le_mul_left _ (ha _).le)) _
  · exact Nat.zero_le _

lemma half_width (hw : 0 < w) : 2^(w-1) + 2^(w-1) = (2:ℕ)^w := by
  rw [← two_mul,←pow_succ',Nat.sub_add_cancel hw]

lemma gate (hw : 0 < w) (hi : i < size)
    (hx : ∀ j, digit w j x < 2^(w-1)) (hy : ∀ j, digit w j y < 2^(w-1))
    (hz : ∀ j, size ≤ j → digit w j y = 0)
    (h : (copies w size (2^(w-1)) + x - y) &&& copies w size (2^(w-1)) =
       copies w size (2^(w-1))) : digit w i y ≤ digit w i x := by
  let T := copies w size (2^(w-1))
  have hhalf := half_width hw
  have hpos := Nat.two_pow_pos (w-1)
  have hd (j) : digit w j T = if j < size then 2^(w-1) else 0 :=
    digit_copies hw (by omega) _ _
  have hadd := digit_add (w := w) (x := T) (y := x) (fun j => by
    have := hx j; rw [hd]; split <;> omega)
  have hdom (j) : digit w j y ≤ digit w j (T+x) := by
    rw [hadd, hd]
    split
    · have := hy j; omega
    · rw [hz j (by omega)]; exact Nat.zero_le _
  have htop : digit w i T ≤ digit w i (T+x-y) := by
    change (T+x-y) &&& T = T at h
    conv_lhs => rw [← h,digit_and]
    exact Nat.and_le_left
  have hle : y ≤ T+x := by
    by_contra! hh
    rw [Nat.sub_eq_zero_of_le hh.le,digit_empty,hd,if_pos hi] at htop
    omega
  have hsub := Nat.sub_add_cancel hle
  have hrec := digit_restore (w := w) (x := T+x-y) (y := y)
    (fun j => by rw [hsub]; exact hdom j) i
  rw [hsub,hadd] at hrec
  omega

lemma flat_lt (hi : i ≤ n) (hj : j ≤ m) (hk : k ≤ l) :
    (i*(m+1)+j)*(l+1)+k < (n+1)*(m+1)*(l+1) := by
  have h : i*(m+1)+j < (n+1)*(m+1) := by
    rw [Nat.succ_mul]
    have := Nat.mul_le_mul_right (m+1) hi
    omega
  have := Nat.mul_le_mul_right (l+1) h
  rw [Nat.succ_mul] at this
  omega

lemma sign_ok {x y z c : ℤ} (hb : Bound w b a)
    (h : sign w n m l b a x y z c = true) (i j k : ℕ)
    (hi : i ≤ n) (hj : j ≤ m) (hk : k ≤ l) :
    0 ≤ x*(slot w n m l a 0 i j k : ℤ) + y*(slot w n m l a 1 i j k : ℤ) +
        z*(slot w n m l a 2 i j k : ℤ) + c := by
  simp only [sign,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    Nat.shiftLeft_eq,one_mul] at h
  obtain ⟨⟨hw,hbnd⟩,htop⟩ := h
  let s := (n+1)*(m+1)*(l+1)
  let u := (i*(m+1)+j)*(l+1)+k
  have hslot (t) : digit w (u+s*t) a = slot w n m l a t i j k := by
    unfold slot
    congr 1
    unfold u s
    ring
  have hp : (x.toNat+y.toNat+z.toNat)*2^b+c.toNat < 2^(w-1) :=
    lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)) hbnd
  have hn : ((-x).toNat+(-y).toNat+(-z).toNat)*2^b+(-c).toNat < 2^(w-1) :=
    lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)) hbnd
  have hww : (2:ℕ)^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have hp' := hp.trans_le hww
  have hn' := hn.trans_le hww
  have hu : u < s := flat_lt hi hj hk
  have hg := gate hw hu
    (fun q => (linear_bound hw hb hp' q s).trans_lt hp)
    (fun q => (linear_bound hw hb hn' q s).trans_lt hn)
    (fun q hq => by rw [linear_digit hw hb hn',if_neg (by omega)]) htop
  rw [linear_digit hw hb hp',linear_digit hw hb hn',if_pos hu,if_pos hu,hslot,hslot,hslot] at hg
  have hg' : (((-x).toNat:ℤ) * slot w n m l a 0 i j k +
       ((-y).toNat:ℤ) * slot w n m l a 1 i j k +
       ((-z).toNat:ℤ) * slot w n m l a 2 i j k + (-c).toNat) ≤
       (x.toNat:ℤ) * slot w n m l a 0 i j k +
       (y.toNat:ℤ) * slot w n m l a 1 i j k +
       (z.toNat:ℤ) * slot w n m l a 2 i j k + c.toNat := by exact_mod_cast hg
  have hd (v : ℤ) : (v.toNat:ℤ) = v + (-v).toNat := by omega
  rw [hd x,hd y,hd z,hd c] at hg'
  linarith only [hg']

/- The lane indexed by (d,i,j) lies at position i of the line starting
   at offset j in block d. The stride is s, measured in lanes. -/
def index (n s d i j : ℕ) : ℕ := (d*(n+1)+i)*s+j

lemma index_surj (hs : 0 < s) (n u : ℕ) :
    ∃ d i j, i ≤ n ∧ j < s ∧ u = index n s d i j := by
  refine ⟨u/s/(n+1),u/s%(n+1),u%s,Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)),
    Nat.mod_lt _ hs,?_⟩
  unfold index
  rw [mul_comm (u/s/(n+1)),Nat.div_add_mod,mul_comm (u/s),Nat.div_add_mod]

def marks (w n s count : ℕ) : ℕ :=
  copies ((w*s)*(n+1)) count (mask (w*s))

lemma digit_marks (hw : 0 < w) (hi : i ≤ n) (hj : j < s) (d count : ℕ) :
    digit w (index n s d i j) (marks w n s count) =
      if i = 0 ∧ d < count then 2^w - 1 else 0 := by
  have hs : 0 < s := by omega
  have hm : mask (w*s) < 2^(w*(s*(n+1))) := by
    have hp := Nat.two_pow_pos (w*s)
    have hle : w*s ≤ w*(s*(n+1)) := by rw [Nat.mul_succ,mul_add]; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    rw [mask_def]
    omega
  have hlt : i*s+j < s*(n+1) := by
    rw [mul_comm s,Nat.succ_mul]
    have := Nat.mul_le_mul_right s hi
    omega
  rw [show index n s d i j = d*(s*(n+1)) + (i*s+j) by unfold index; ring]
  unfold marks
  rw [mul_assoc w s,digit_comp _ d hlt,digit_copies (by positivity) hm]
  by_cases hd : d < count
  · rw [if_pos hd,digit_mask hw]
    have he : i*s+j < s ↔ i = 0 := by
      constructor
      · intro h
        by_contra! hn
        have := Nat.mul_le_mul_right s (show 1 ≤ i by omega)
        omega
      · rintro rfl; simp [hj]
    simp [he,hd]
  · rw [if_neg hd,digit_empty,if_neg (by tauto)]

lemma shift_marks (hw : 0 < w) (hi : i ≤ n) (hj : j < s) (hk : k ≤ n) (d count : ℕ) :
    digit w (index n s d i j) (marks w n s count <<< (k*(w*s))) =
      if i = k ∧ d < count then 2^w - 1 else 0 := by
  rw [mul_left_comm k w,digit_shl]
  by_cases hki : k ≤ i
  · have he : index n s d i j = index n s d (i-k) j + k*s := by
      unfold index
      rw [add_mul,add_mul, Nat.sub_mul]
      have := Nat.mul_le_mul_right s hki
      omega
    rw [if_pos (by omega),he,Nat.add_sub_cancel,digit_marks hw (by omega) hj]
    simp [show i-k = 0 ↔ i=k by omega]
  cases d with
  | zero =>
    have hlt : index n s 0 i j < k*s := by
      have := Nat.mul_le_mul_right s (show i+1 ≤ k by omega)
      rw [Nat.succ_mul] at this
      simp only [index,zero_mul,zero_add]
      omega
    rw [if_neg (by omega),if_neg (by omega)]
  | succ d =>
    let q := n+1+i-k
    have hq : 0 < q ∧ q ≤ n := by unfold q; omega
    have he : index n s (d+1) i j = index n s d q j + k*s := by
      have h : q+k = n+1+i := by unfold q; omega
      unfold index
      calc
        _ = (d*(n+1)+(q+k))*s+j := by rw [h]; ring
        _ = _ := by ring
    rw [if_pos (by omega),he,Nat.add_sub_cancel,digit_marks hw hq.2 hj,
      if_neg (by omega),if_neg (by omega)]

def emit (dir : Bool) (w n s count y k : ℕ) : ℕ :=
  if dir then y &&& (marks w n s count <<< ((n-k)*(w*s)))
  else (y &&& marks w n s count) <<< (k*(w*s))

lemma digit_emit (dir : Bool) (hw : 0 < w) (hi : i ≤ n) (hj : j < s) (hk : k ≤ n)
    (d count y : ℕ) :
    digit w (index n s d i j) (emit dir w n s count y k) =
      if (if dir then n-i else i) = k ∧ d < count
      then digit w (index n s d (if dir then i else 0) j) y else 0 := by
  cases dir
  · simp only [emit,Bool.false_eq_true,if_false]
    rw [Nat.shiftLeft_and_distrib,digit_and,shift_marks hw hi hj hk]
    by_cases h : i = k ∧ d < count
    · rw [if_pos h,if_pos h,and_mask _ _ (digit_lt _ _ _), mul_left_comm k w,digit_shl]
      have he : index n s d i j = index n s d 0 j + k*s := by
        rw [h.1]; unfold index; ring
      rw [if_pos (by omega),he,Nat.add_sub_cancel]
    · rw [if_neg h,if_neg h,Nat.and_zero]
  · simp only [emit,if_true]
    simp only [digit_and,shift_marks hw hi hj (Nat.sub_le n k),
      show i = n-k ↔ n-i = k by omega]
    split
    · exact and_mask _ _ (digit_lt _ _ _)
    · exact Nat.and_zero _

lemma pascal (f : ℕ → ℕ) (k : ℕ) :
    (∑ p ∈ range (k+1+1), (k+1).choose p * f p) =
      (∑ p ∈ range (k+1), k.choose p * f p) +
      ∑ p ∈ range (k+1), k.choose p * f (p+1) := by
  have h : (∑ p ∈ range (k+1), k.choose (p+1) * f (p+1)) + f 0 =
      ∑ p ∈ range (k+1), k.choose p * f p := by
    have H := sum_range_succ' (fun p => k.choose p * f p) (k+1)
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : k < k+1),
      zero_mul,add_zero,Nat.choose_zero_right,one_mul] at H
    exact H.symm
  rw [sum_range_succ',Nat.choose_zero_right,one_mul]
  simp_rw [Nat.choose_succ_succ,add_mul,sum_add_distrib]
  simp only [Nat.succ_eq_add_one]
  omega

lemma roll (hb : Bound w b a) (hc : b+1 ≤ w) (s : ℕ) :
    Bound w (b+1) (a + (a >>> (w*s))) ∧
      ∀ i, digit w i (a + (a >>> (w*s))) = digit w i a + digit w (i+s) a := by
  have hlt (i : ℕ) : digit w i a + digit w i (a >>> (w*s)) < 2^(b+1) := by
    rw [digit_shr,pow_succ]
    have := hb i
    have := hb (i+s)
    omega
  have eq := digit_add (fun i => (hlt i).trans_le (Nat.pow_le_pow_right (by decide) hc))
  exact ⟨fun i => by rw [eq]; exact hlt i, fun i => by rw [eq,digit_shr]⟩

lemma raw (hb : Bound w b a) (hc : b+k ≤ w) (s n m : ℕ) :
    Bound w (b+k) (sweep (w*s) n m a k).1 ∧
      ∀ q, digit w q (sweep (w*s) n m a k).1 =
        ∑ p ∈ range (k+1), k.choose p * digit w (q+p*s) a := by
  induction k with
  | zero => simp [sweep,hb]
  | succ k ih =>
    obtain ⟨hb',he⟩ := ih (by omega)
    obtain ⟨hu,hv⟩ := roll hb' (by omega) s
    rw [← Nat.add_assoc]
    refine ⟨hu,?_⟩
    intro q
    rw [sweep]
    simp only [hv,he]
    rw [pascal (fun p => digit w (q+p*s) a)]
    congr 1
    apply sum_congr rfl
    intro p _
    rw [show q+s+p*s = q+(p+1)*s by ring]

variable {count : ℕ}

def side (dir : Bool) (w n s count a k : ℕ) : ℕ :=
  let z := sweep (w*s) n (marks w n s count) a k
  if dir then z.2.2 else z.2.1

lemma side_start (dir : Bool) (w n s count a : ℕ) :
    side dir w n s count a 0 = emit dir w n s count a 0 := by
  cases dir <;> simp [side,sweep,emit]

lemma side_step (dir : Bool) (w n s count a k : ℕ) :
    side dir w n s count a (k+1) =
    side dir w n s count a k * 2 +
      emit dir w n s count (sweep (w*s) n (marks w n s count) a (k+1)).1 (k+1) := by
  cases dir <;> rfl

lemma digit_step (hx : Bound w b x) (hy : Bound w (b+1) y) (hc : b+2 ≤ w) (i : ℕ) :
    digit w i (x*2+y) = digit w i x * 2 + digit w i y := by
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hc
  rw [pow_succ,pow_succ] at hle
  have hm := digit_mul (w := w) (x := x) (c := 2) (fun j => by
    have := hx j; omega)
  have hn : ∀ j, digit w j (2*x) + digit w j y < 2^w := by
    intro j
    rw [hm]
    have := hx j
    have := hy j
    rw [pow_succ] at this
    omega
  rw [mul_comm x,digit_add hn,hm,mul_comm 2]

lemma emit_bound (dir : Bool) (hs : 0 < s) (hw : 0 < w)
    (hk : k ≤ n) (count : ℕ) (hb : Bound w b y) :
    Bound w b (emit dir w n s count y k) := by
  intro q
  obtain ⟨d,i,j,hi,hj,rfl⟩ := index_surj hs n q
  rw [digit_emit dir hw hi hj hk]
  cases dir <;> simp only [Bool.false_eq_true,if_false,if_true] <;> split
    <;> first | exact hb _ | exact Nat.two_pow_pos b

lemma advance (u : ℕ → ℕ) (p k d count : ℕ) :
    (if p ≤ k ∧ d < count then 2^(k-p) * u p else 0)*2 +
      (if p = k+1 ∧ d < count then u (k+1) else 0) =
      if p ≤ k+1 ∧ d < count then 2^(k+1-p) * u p else 0 := by
  by_cases hd : d < count
  · by_cases h : p ≤ k
    · simp only [if_pos (And.intro h hd),if_neg (show ¬(p = k+1 ∧ d < count) by omega),
        if_pos (show p ≤ k+1 ∧ d < count by omega), add_zero,
        show k+1-p = k-p+1 by omega,pow_succ]
      ring
    · by_cases h' : p = k+1
      · subst p; simp [hd]
      · simp [h,h',show ¬p ≤ k+1 by omega]
  · simp [hd]

lemma raw_scaled (hb : Bound w b a) (hc : b+k ≤ w) (hp : p ≤ k) (s n m q : ℕ) :
    2^(k-p) * digit w q (sweep (w*s) n m a p).1 < 2^(b+k) := by
  have h := (raw hb (show b+p ≤ w by omega) s n m).1 q
  have hu := Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos (k-p))
  rwa [←pow_add,show k-p+(b+p) = b+k by omega] at hu

def formula (dir : Bool) (w n s count a k : ℕ) : Prop :=
  ∀ d i j, i ≤ n → j < s →
    digit w (index n s d i j) (side dir w n s count a k) =
     if (if dir then n-i else i) ≤ k ∧ d < count then
       2^(k-(if dir then n-i else i)) * digit w (index n s d (if dir then i else 0) j)
         (sweep (w*s) n (marks w n s count) a (if dir then n-i else i)).1
     else 0

lemma formula_bound {dir : Bool} (hs : 0 < s) (hb : Bound w b a)
    (hc : b+k ≤ w) (hf : formula dir w n s count a k) :
    Bound w (b+k) (side dir w n s count a k) := by
  intro q
  obtain ⟨d,i,j,hi,hj,rfl⟩ := index_surj hs n q
  rw [hf d i j hi hj]
  by_cases hp : (if dir then n-i else i) ≤ k ∧ d < count
  · rw [if_pos hp]
    exact raw_scaled hb hc hp.1 _ _ _ _
  · rw [if_neg hp]
    exact Nat.two_pow_pos _

lemma side_formula (dir : Bool) (n s count : ℕ) (hs : 0 < s) (hb : Bound w b a)
    (hc : b+k+4 ≤ w) (hk : k ≤ n) : formula dir w n s count a k := by
  have hw : 0 < w := by omega
  induction k with
  | zero =>
    intro d i j hi hj
    rw [side_start,digit_emit dir hw hi hj (Nat.zero_le n)]
    by_cases hp : (if dir then n-i else i) = 0
    · simp [hp,sweep]
    · simp [hp]
  | succ k ih =>
    have hprev := ih (by omega) (by omega)
    have hx := formula_bound hs hb (by omega) hprev
    have hraw := (raw hb (show b+(k+1) ≤ w by omega) s n (marks w n s count)).1
    rw [← Nat.add_assoc] at hraw
    have hy := emit_bound dir hs hw hk count hraw
    intro d i j hi hj
    rw [side_step,digit_step hx hy (by omega),hprev d i j hi hj,digit_emit dir hw hi hj hk]
    exact advance (fun p => digit w (index n s d (if dir then i else 0) j)
      (sweep (w*s) n (marks w n s count) a p).1) _ _ _ _

lemma side_tx (dir : Bool) (n s count : ℕ) (hs : 0 < s) (hb : Bound w b a)
    (hc : b+n+4 ≤ w) :
    Bound w (b+n) (side dir w n s count a n) ∧
    ∀ d i j, d < count → i ≤ n → j < s →
      digit w (index n s d i j) (side dir w n s count a n) =
        tx dir n (fun p => digit w (index n s d p j) a) i := by
  have h := side_formula dir n s count hs hb hc (le_refl n)
  refine ⟨formula_bound hs hb (by omega) h,?_⟩
  intro d i j hd hi hj
  rw [h d i j hi hj]
  cases dir
  · simp only [Bool.false_eq_true,if_false,tx,if_pos (show i ≤ n ∧ d < count from ⟨hi,hd⟩)]
    rw [(raw hb (show b+i ≤ w by omega) s n (marks _ _ _ _)).2]
    congr 1
    apply sum_congr rfl
    intro p _
    rw [show index n s d 0 j + p*s = index n s d p j by unfold index; ring]
  · simp only [if_true,tx,if_pos (show n-i ≤ n ∧ d < count from ⟨Nat.sub_le _ _,hd⟩),
      show n-(n-i)=i by omega]
    rw [(raw hb (show b+(n-i) ≤ w by omega) s n (marks _ _ _ _)).2]
    congr 1
    apply sum_congr rfl
    intro p _
    rw [show index n s d i j + p*s = index n s d (i+p) j by unfold index; ring]

lemma stride_lt (hi : i < b) (hj : j < r) : i*r+j < b*r := by
  have h := Nat.mul_le_mul_right r (show i+1 ≤ b from hi)
  rw [Nat.succ_mul] at h
  omega

lemma child0 (dir : Bool) (hb : Bound w b a) (hc : b+n+4 ≤ w) :
    Bound w (b+n) (child w n m l 0 a dir) ∧
    ∀ t i j k, t < 3 → i ≤ n → j ≤ m → k ≤ l →
      slot w n m l (child w n m l 0 a dir) t i j k =
        tx dir n (fun p => slot w n m l a t p j k) i := by
  rw [show child w n m l 0 a dir = side dir w n ((m+1)*(l+1)) 3 a n from rfl]
  obtain ⟨hb',h⟩ := side_tx dir n ((m+1)*(l+1)) 3 (by positivity) hb hc
  refine ⟨hb',?_⟩
  intro t i j k ht hi hj hk
  have he (u : ℕ) : index n ((m+1)*(l+1)) t u (j*(l+1)+k) =
      ((t*(n+1)+u)*(m+1)+j)*(l+1)+k := by unfold index; ring
  simpa only [he,slot] using (h t i (j*(l+1)+k) ht hi (stride_lt (Nat.lt_succ_of_le hj) (Nat.lt_succ_of_le hk)))

lemma child1 (dir : Bool) (hb : Bound w b a) (hc : b+m+4 ≤ w) :
    Bound w (b+m) (child w n m l 1 a dir) ∧
    ∀ t i j k, t < 3 → i ≤ n → j ≤ m → k ≤ l →
      slot w n m l (child w n m l 1 a dir) t i j k =
        tx dir m (fun p => slot w n m l a t i p k) j := by
  rw [show child w n m l 1 a dir = side dir w m (l+1) (3*(n+1)) a m from rfl]
  obtain ⟨hb',h⟩ := side_tx dir m (l+1) (3*(n+1)) (by positivity) hb hc
  refine ⟨hb',?_⟩
  intro t i j k ht hi hj hk
  exact h (t*(n+1)+i) j k (stride_lt ht (Nat.lt_succ_of_le hi)) hj (Nat.lt_succ_of_le hk)

lemma child2 (dir : Bool) (hb : Bound w b a) (hc : b+l+4 ≤ w) :
    Bound w (b+l) (child w n m l 2 a dir) ∧
    ∀ t i j k, t < 3 → i ≤ n → j ≤ m → k ≤ l →
      slot w n m l (child w n m l 2 a dir) t i j k =
        tx dir l (fun p => slot w n m l a t i j p) k := by
  rw [show child w n m l 2 a dir = side dir w l 1 (3*(n+1)*(m+1)) a l from rfl]
  obtain ⟨hb',h⟩ := side_tx dir l 1 (3*(n+1)*(m+1)) (by positivity) hb hc
  refine ⟨hb',?_⟩
  intro t i j k ht hi hj hk
  simpa only [index,mul_one,add_zero,slot] using
    (h ((t*(n+1)+i)*(m+1)+j) k 0 (stride_lt (stride_lt ht (Nat.lt_succ_of_le hi))
    (Nat.lt_succ_of_le hj)) hk (show 0 < 1 by decide))

end BernsteinPack

end LJ13Plus

namespace LJ13Plus.LJCert

open Finset

noncomputable def bern (n : ℕ) (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (n+1), f i * ((n.choose i : ℝ) * x^i * (1-x)^(n-i))

noncomputable def bern3 (n m l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (x y z : ℝ) : ℝ :=
  bern n (fun i => bern m (fun j => bern l (f i j) z) y) x

noncomputable def ubern (n : ℕ) (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (n+1), f i * (x^i * (1-x)^(n-i))

noncomputable def ubern3 (n m l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (x y z : ℝ) : ℝ :=
  ubern n (fun i => ubern m (fun j => ubern l (f i j) z) y) x

noncomputable def planeVal (w n m l a t : ℕ) (x y z : ℝ) : ℝ :=
  bern3 n m l (fun i j k => (BernsteinPack.slot w n m l a t i j k : ℝ)) x y z

end LJ13Plus.LJCert

namespace LJ13Plus.LJCert

open Finset

lemma ubern_conv (n m : ℕ) (f g : ℕ → ℝ) (x : ℝ) :
    ubern (n+m) (fun k => ∑ i ∈ range (n+1), ∑ j ∈ range (m+1),
      if i+j = k then f i * g j else 0) x = ubern n f x * ubern m g x := by
  unfold ubern
  rw [sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  have hij : i+j ∈ range (n+m+1) := mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem (i+j) hij]
  · rw [if_pos rfl, show n+m-(i+j) = (n-i)+(m-j) by omega, pow_add, pow_add]
    ring
  · intro k _ hk
    rw [if_neg (Ne.symm hk), zero_mul]

lemma bern_scale (n : ℕ) (f g : ℕ → ℝ) (a x : ℝ)
    (h : ∀ i ≤ n, f i * (n.choose i : ℝ) = a * g i) :
    bern n f x = a * ubern n g x := by
  unfold bern ubern
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_assoc, ← mul_assoc, h i (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

lemma bern_congr (n : ℕ) (f g : ℕ → ℝ) (x : ℝ) (h : ∀ i ≤ n, f i = g i) :
    bern n f x = bern n g x := by
  unfold bern
  exact sum_congr rfl fun i hi => by rw [h i (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma ubern_congr (n : ℕ) (f g : ℕ → ℝ) (x : ℝ) (h : ∀ i ≤ n, f i = g i) :
    ubern n f x = ubern n g x := by
  unfold ubern
  exact sum_congr rfl fun i hi => by rw [h i (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma bern_nonneg (n : ℕ) (f : ℕ → ℝ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i ≤ n, 0 ≤ f i) : 0 ≤ bern n f x := by
  unfold bern
  refine sum_nonneg fun i hi => mul_nonneg (h i (Nat.le_of_lt_succ (mem_range.mp hi))) ?_
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))
    (pow_nonneg (sub_nonneg.mpr hx.2) _)

lemma bern_const (n : ℕ) (a x : ℝ) : bern n (fun _ => a) x = a := by
  unfold bern
  rw [← mul_sum]
  nth_rw 2 [← mul_one a]
  congr 1
  calc
    _ = (x + (1-x))^n := by
      rw [add_pow]
      exact sum_congr rfl fun i _ => by ring
    _ = 1 := by simp

lemma bern_add (n : ℕ) (f g : ℕ → ℝ) (x : ℝ) :
    bern n (fun i => f i + g i) x = bern n f x + bern n g x := by
  simp only [bern, add_mul, sum_add_distrib]

lemma bern_mul (n : ℕ) (a : ℝ) (f : ℕ → ℝ) (x : ℝ) :
    bern n (fun i => a * f i) x = a * bern n f x := by
  simp only [bern, mul_sum, mul_assoc]

lemma ubern_add (n : ℕ) (f g : ℕ → ℝ) (x : ℝ) :
    ubern n (fun i => f i + g i) x = ubern n f x + ubern n g x := by
  simp only [ubern, add_mul, sum_add_distrib]

lemma ubern_mul (n : ℕ) (a : ℝ) (f : ℕ → ℝ) (x : ℝ) :
    ubern n (fun i => a * f i) x = a * ubern n f x := by
  simp only [ubern, mul_sum, mul_assoc]

lemma bern_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) (x : ℝ) :
    bern n (fun i => ∑ j ∈ s, f j i) x = ∑ j ∈ s, bern n (f j) x := by
  simp only [bern, sum_mul]
  rw [sum_comm]

lemma ubern_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) (x : ℝ) :
    ubern n (fun i => ∑ j ∈ s, f j i) x = ∑ j ∈ s, ubern n (f j) x := by
  simp only [ubern, sum_mul]
  rw [sum_comm]

lemma bern3_nonneg (n m l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (x y z : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i j k, i ≤ n → j ≤ m → k ≤ l → 0 ≤ f i j k) : 0 ≤ bern3 n m l f x y z := by
  exact bern_nonneg n _ x hx fun i hi => bern_nonneg m _ y hy fun j hj =>
    bern_nonneg l _ z hz fun k hk => h i j k hi hj hk

lemma bern3_const (n m l : ℕ) (a x y z : ℝ) :
    bern3 n m l (fun _ _ _ => a) x y z = a := by
  simp only [bern3, bern_const]

lemma bern3_linear (n m l : ℕ) (f g h : ℕ → ℕ → ℕ → ℝ) (a b c d x y z : ℝ) :
    bern3 n m l (fun i j k => a * f i j k + b * g i j k + c * h i j k + d) x y z =
      a * bern3 n m l f x y z + b * bern3 n m l g x y z + c * bern3 n m l h x y z + d := by
  simp only [bern3, bern_add, bern_mul, bern_const]

open BernsteinPack

lemma planeVal_sign {w n m l a : ℕ} {x y z : ℝ} {u v r c : ℤ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i j k : ℕ, i ≤ n → j ≤ m → k ≤ l →
      0 ≤ u*(slot w n m l a 0 i j k : ℤ) + v*(slot w n m l a 1 i j k : ℤ) +
        r*(slot w n m l a 2 i j k : ℤ) + c) :
    0 ≤ u * planeVal w n m l a 0 x y z + v * planeVal w n m l a 1 x y z +
      r * planeVal w n m l a 2 x y z + c := by
  unfold planeVal
  rw [← bern3_linear]
  refine bern3_nonneg _ _ _ _ _ _ _ hx hy hz fun i j k hi hj hk => ?_
  exact_mod_cast h i j k hi hj hk

end LJ13Plus.LJCert

namespace LJ13Plus.LJCert

open Finset

open BernsteinPack

/- Changing the order of summation on the triangle 0 ≤ p ≤ i ≤ n. -/
lemma sum_triangle (n : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ range (n+1), ∑ p ∈ range (i+1), F i p) =
      ∑ p ∈ range (n+1), ∑ j ∈ range (n-p+1), F (p+j) p := by
  calc
    _ = ∑ i ∈ range (n+1), ∑ p ∈ range (n+1), if p ≤ i then F i p else 0 := by
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      have hs : range (i+1) ⊆ range (n+1) := range_mono hi'
      rw [← sum_subset hs]
      · refine sum_congr rfl fun p hp => ?_
        rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hp))]
      · intro p _ hp
        rw [mem_range] at hp
        rw [if_neg (by omega)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      have hp' := mem_range.mp hp
      rw [show n+1 = p+(n-p+1) by omega, sum_range_add]
      rw [sum_eq_zero (fun i hi => if_neg (show ¬p ≤ i from not_le.mpr (mem_range.mp hi))),
        zero_add]
      refine sum_congr rfl fun j _ => ?_
      rw [if_pos (Nat.le_add_right p j)]

lemma bern_left (n : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    bern n (fun i => 2^(n-i) * ∑ p ∈ range (i+1), (i.choose p : ℝ) * f p) (2*x) =
      2^n * bern n f x := by
  unfold bern
  simp only [sum_mul, mul_sum]
  rw [sum_triangle]
  refine sum_congr rfl fun p hp => ?_
  have hp' := Nat.le_of_lt_succ (mem_range.mp hp)
  calc
    _ = f p * (n.choose p : ℝ) * (2*x)^p * (2*x + 2*(1-2*x))^(n-p) := by
      rw [add_pow, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hb : (n.choose (p+j) : ℝ) * ((p+j).choose p : ℝ) =
          (n.choose p : ℝ) * ((n-p).choose j : ℝ) := by
        exact_mod_cast (show n.choose (p+j) * (p+j).choose p =
            n.choose p * (n-p).choose j by
          rw [Nat.choose_mul (Nat.le_add_right p j), Nat.add_sub_cancel_left])
      rw [pow_add, show n-(p+j)=n-p-j by omega, mul_pow (2:ℝ) (1-2*x)]
      linear_combination
        (2:ℝ)^(n-p-j) * f p * (2*x)^p * (2*x)^j * (1-2*x)^(n-p-j) * hb
    _ = _ := by
      rw [show 2*x+2*(1-2*x)=2*(1-x) by ring, mul_pow, mul_pow]
      have ht : (2:ℝ)^n = 2^p * 2^(n-p) := by rw [← pow_add, Nat.add_sub_of_le hp']
      rw [ht]
      ring

lemma bern_rev (n : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    bern n f x = bern n (fun i => f (n-i)) (1-x) := by
  unfold bern
  rw [← sum_range_reflect _ (n+1)]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel, Nat.choose_symm hi', Nat.sub_sub_self hi', sub_sub_cancel]
  ring

lemma bern_right (n : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    bern n (fun i => 2^i * ∑ p ∈ range (n-i+1), ((n-i).choose p : ℝ) * f (i+p))
      (2*x-1) = 2^n * bern n f x := by
  rw [bern_rev, show 1-(2*x-1) = 2*(1-x) by ring]
  trans bern n (fun i => 2^(n-i) * ∑ p ∈ range (i+1), (i.choose p : ℝ) * f (n-p))
    (2*(1-x))
  · refine bern_congr _ _ _ _ fun i hi => ?_
    rw [Nat.sub_sub_self hi, ← sum_range_reflect _ (i+1)]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have hp' := Nat.le_of_lt_succ (mem_range.mp hp)
    rw [Nat.add_sub_cancel, Nat.choose_symm hp', show n-i+(i-p) = n-p by omega]
  · exact (bern_left n (fun i => f (n-i)) (1-x)).trans
      (congrArg (fun u => 2^n * u) (bern_rev n f x).symm)

lemma bern_tx (dir : Bool) (n : ℕ) (f : ℕ → ℕ) (x : ℝ) :
    bern n (fun i => (tx dir n f i : ℝ)) (if dir then 2*x-1 else 2*x) =
      2^n * bern n (fun i => (f i : ℝ)) x := by
  cases dir
  · simpa [tx] using bern_left n (fun i => (f i : ℝ)) x
  · simpa [tx] using bern_right n (fun i => (f i : ℝ)) x

lemma bern_comm (n m : ℕ) (f : ℕ → ℕ → ℝ) (x y : ℝ) :
    bern n (fun i => bern m (f i) y) x = bern m (fun j => bern n (fun i => f i j) x) y := by
  simp only [bern, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

lemma bern3_swap01 (n m l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (x y z : ℝ) :
    bern3 n m l f x y z = bern3 m n l (fun j i k => f i j k) y x z :=
  bern_comm n m (fun i j => bern l (f i j) z) x y

lemma bern3_swap12 (n m l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (x y z : ℝ) :
    bern3 n m l f x y z = bern3 n l m (fun i k j => f i j k) x z y :=
  bern_congr n _ _ x fun i _ => bern_comm m l (f i) y z

lemma bern3_child2 {n m l : ℕ} {a b : ℕ → ℕ → ℕ → ℕ} {dir : Bool} (x y z : ℝ)
    (h : ∀ i j k, i ≤ n → j ≤ m → k ≤ l →
      b i j k = tx dir l (fun p => a i j p) k) :
    bern3 n m l (fun i j k => (b i j k : ℝ)) x y (if dir then 2*z-1 else 2*z) =
      2^l * bern3 n m l (fun i j k => (a i j k : ℝ)) x y z := by
  unfold bern3
  rw [← bern_mul]
  refine bern_congr _ _ _ _ fun i hi => ?_
  rw [← bern_mul]
  refine bern_congr _ _ _ _ fun j hj => ?_
  rw [← bern_tx dir l (a i j)]
  exact bern_congr _ _ _ _ fun k hk => congrArg (fun u : ℕ => (u : ℝ)) (h i j k hi hj hk)

lemma bern3_child1 {n m l : ℕ} {a b : ℕ → ℕ → ℕ → ℕ} {dir : Bool} (x y z : ℝ)
    (h : ∀ i j k, i ≤ n → j ≤ m → k ≤ l →
      b i j k = tx dir m (fun p => a i p k) j) :
    bern3 n m l (fun i j k => (b i j k : ℝ)) x (if dir then 2*y-1 else 2*y) z =
      2^m * bern3 n m l (fun i j k => (a i j k : ℝ)) x y z := by
  rw [bern3_swap12 n m l _ x _ z, bern3_swap12 n m l _ x y z]
  exact bern3_child2 (a := fun i k j => a i j k) (b := fun i k j => b i j k)
    (dir := dir) x z y fun i k j hi hk hj => h i j k hi hj hk

lemma bern3_child0 {n m l : ℕ} {a b : ℕ → ℕ → ℕ → ℕ} {dir : Bool} (x y z : ℝ)
    (h : ∀ i j k, i ≤ n → j ≤ m → k ≤ l →
      b i j k = tx dir n (fun p => a p j k) i) :
    bern3 n m l (fun i j k => (b i j k : ℝ)) (if dir then 2*x-1 else 2*x) y z =
      2^n * bern3 n m l (fun i j k => (a i j k : ℝ)) x y z := by
  rw [bern3_swap01 n m l _ _ y z, bern3_swap01 n m l _ x y z]
  exact bern3_child1 (a := fun j i k => a i j k) (b := fun j i k => b i j k)
    (dir := dir) y x z fun j i k hj hi hk => h i j k hi hj hk

lemma planeVal_child0 {w n m l a b t : ℕ} {dir : Bool} (x y z : ℝ)
    (h : ∀ i j k, i ≤ n → j ≤ m → k ≤ l →
      slot w n m l b t i j k = tx dir n (fun p => slot w n m l a t p j k) i) :
    planeVal w n m l b t (if dir then 2*x-1 else 2*x) y z =
      2^n * planeVal w n m l a t x y z :=
  bern3_child0 (a := slot w n m l a t) (b := slot w n m l b t) (dir := dir) x y z h

lemma planeVal_child1 {w n m l a b t : ℕ} {dir : Bool} (x y z : ℝ)
    (h : ∀ i j k, i ≤ n → j ≤ m → k ≤ l →
      slot w n m l b t i j k = tx dir m (fun p => slot w n m l a t i p k) j) :
    planeVal w n m l b t x (if dir then 2*y-1 else 2*y) z =
      2^m * planeVal w n m l a t x y z :=
  bern3_child1 (a := slot w n m l a t) (b := slot w n m l b t) (dir := dir) x y z h

lemma planeVal_child2 {w n m l a b t : ℕ} {dir : Bool} (x y z : ℝ)
    (h : ∀ i j k, i ≤ n → j ≤ m → k ≤ l →
      slot w n m l b t i j k = tx dir l (fun p => slot w n m l a t i j p) k) :
    planeVal w n m l b t x y (if dir then 2*z-1 else 2*z) =
      2^l * planeVal w n m l a t x y z :=
  bern3_child2 (a := slot w n m l a t) (b := slot w n m l b t) (dir := dir) x y z h

end LJ13Plus.LJCert

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
namespace LJCert

/- The scalar potential as a function of squared normalized distance.
   All supporting lines below are certified using integer arithmetic. -/
noncomputable def B : ℝ := 12128/19443
noncomputable def val (x : ℝ) : ℝ := 4*((B/x^3)^2-B/x^3)
noncomputable def der (x : ℝ) : ℝ := 12*B*(x^3-2*B)/x^7
noncomputable def sec (x : ℝ) : ℝ := 24*B*(7*B-2*x^3)/x^8

lemma Bpos : 0 < B := by norm_num [B]

lemma hasVal (x : ℝ) (hx : 0 < x) : HasDerivAt val (der x) x := by
  have h := (hasDerivAt_const x B).div ((hasDerivAt_id' x).pow 3) (pow_ne_zero 3 hx.ne')
  convert (((h.pow 2).sub h).const_mul 4) using 1
  all_goals first | rfl | (norm_num [der, Pi.div_apply, Pi.pow_apply]; field_simp; ring)

lemma hasDer (x : ℝ) (hx : 0 < x) : HasDerivAt der (sec x) x := by
  have h := hasDerivAt_id' x
  convert ((((h.pow 3).sub_const (2*B)).const_mul (12*B)).div (h.pow 7)
    (pow_ne_zero 7 hx.ne')) using 1
  all_goals first | rfl | (simp only [sec, Pi.pow_apply]; field_simp; ring)

lemma secant {f g : ℝ → ℝ} (h : ∀ x, 0 < x → HasDerivAt f (g x) x)
    {x z : ℝ} (hx : 0 < x) (hxz : x < z) :
    ∃ u : ℝ, x < u ∧ u < z ∧ f z - f x = g u * (z-x) := by
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope f g hxz
    (HasDerivAt.continuousOn fun y hy => h y (hx.trans_le hy.1))
    (fun y hy => h y (hx.trans hy.1))
  exact ⟨u, hu.1, hu.2, (eq_div_iff (sub_pos.mpr hxz).ne').mp he |>.symm⟩

lemma der_rise {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : 2*y^3 ≤ 7*B) :
    der x ≤ der y := by
  obtain ⟨u, hu, hv, he⟩ := secant hasDer hx hxy
  have hu' := hx.trans hu
  have h : 0 ≤ 7*B-2*u^3 := by
    linarith only [pow_le_pow_left₀ hu'.le hv.le 3, hy]
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) Bpos.le)
    h) (by positivity)) (sub_nonneg.mpr hxy.le)

lemma der_fall {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hh : 7*B ≤ 2*x^3) :
    der y ≤ der x := by
  obtain ⟨u, hu, _, he⟩ := secant hasDer hx hxy
  have hu' := hx.trans hu
  have h : 7*B-2*u^3 ≤ 0 := by
    linarith only [pow_le_pow_left₀ hx.le hu.le 3, hh]
  apply sub_nonpos.mp
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) Bpos.le) h)
      (by positivity)) (sub_nonneg.mpr hxy.le)

/-- The derivative increases and then decreases. Consequently a line
    below both endpoints and no steeper than the initial tangent is a
    lower support on the whole interval. -/
lemma line {x y z a b : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h0 : a+b*x ≤ val x) (h1 : a+b*z ≤ val z) (h2 : b ≤ der x) :
    a+b*y ≤ val y := by
  rcases hxy.eq_or_lt with rfl | hxy
  · exact h0
  rcases hyz.eq_or_lt with rfl | hyz
  · exact h1
  obtain ⟨u, hxu, huy, he⟩ := secant hasVal hx hxy
  rcases le_total (2*u^3) (7*B) with h | h
  · have hh := h2.trans (der_rise hx hxu h)
    linarith only [he, h0, mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hxy.le)]
  obtain ⟨v, hyv, hvz, hf⟩ := secant hasVal (hx.trans hxy) hyz
  rcases le_total b (der u) with hbu | hub
  · linarith only [he, h0, mul_le_mul_of_nonneg_right hbu (sub_nonneg.mpr hxy.le)]
  have hv := (der_fall (hx.trans hxu) (huy.trans hyv) h).trans hub
  linarith only [hf, h1, mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hyz.le)]

/-- A line rounded down from a tangent in the convex range. The final
    endpoint can lie beyond the inflection point. -/
lemma tangent {x y z a b : ℝ} (hx : 0 < x) (hy : 0 < y) (hyz : y ≤ z)
    (h0 : a ≤ val x - der x * x) (h1 : a+b*z ≤ val z)
    (h2 : b ≤ der x) (hc : 2*x^3 ≤ 7*B) :
    a+b*y ≤ val y := by
  rcases le_or_gt x y with h | h
  · exact line hx h hyz (by linarith only [h0, mul_le_mul_of_nonneg_right h2 hx.le]) h1 h2
  obtain ⟨u, hyu, hux, he⟩ := secant hasVal hy h
  have hh := der_rise (hy.trans hyu) hux hc
  linarith only [h0, he, mul_le_mul_of_nonneg_right h2 hy.le,
    mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h.le)]

end LJCert

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
namespace LJCert

/- Distances use the fraction d/r. A supporting line has coefficients
   a/10^10 and b/10^10. The following tests clear only positive factors. -/
def den (d : ℕ) : ℤ := 19443*(d:ℤ)^3
def num (r : ℕ) : ℤ := 12128*(r:ℤ)^3
def okVal (d r : ℕ) (a b : ℤ) : Bool :=
  let u := num r
  let v := den d
  decide ((a*r+b*d)*v^2 ≤ 4*10000000000*r*u*(u-v))
def okDer (d r : ℕ) (b : ℤ) : Bool :=
  let u := num r
  let v := den d
  decide (b*d*v^2 ≤ 12*10000000000*r*u*(v-2*u))
def okCut (d r : ℕ) (a : ℤ) : Bool :=
  let u := num r
  let v := den d
  decide (a*v^2 ≤ 10000000000*u*(28*u-16*v))
def okRising (d r : ℕ) : Bool := decide (2*num r ≤ den d)
def okFalling (d r : ℕ) : Bool := decide (den d ≤ 2*num r)
def okConvex (d r : ℕ) : Bool := decide (2*den d ≤ 7*num r)

noncomputable def rescale (a : ℤ) : ℝ := a / 10000000000

variable {d r : ℕ} {a b : ℤ}

set_option maxHeartbeats 650000 in
lemma okVal_spec (hd : 0 < d) (hr : 0 < r) (h : okVal d r a b = true) :
    rescale a + rescale b * (d/r : ℝ) ≤ val (d/r) := by
  simp only [okVal, num, den] at h
  replace h := of_decide_eq_true h
  have h' : ((a:ℝ)*r+b*d)*(19443*(d:ℝ)^3)^2 ≤
      4*10000000000*(r:ℝ)*(12128*(r:ℝ)^3)*(12128*(r:ℝ)^3-19443*(d:ℝ)^3) :=
    by exact_mod_cast h
  unfold rescale val B
  field_simp
  linarith only [h']

set_option maxHeartbeats 650000 in
lemma okDer_spec (hd : 0 < d) (hr : 0 < r) (h : okDer d r b = true) :
    rescale b ≤ der (d/r) := by
  simp only [okDer, num, den] at h
  replace h := of_decide_eq_true h
  have h' : (b:ℝ)*d*(19443*(d:ℝ)^3)^2 ≤
      12*10000000000*(r:ℝ)*(12128*(r:ℝ)^3)*(19443*(d:ℝ)^3-2*(12128*(r:ℝ)^3)) :=
    by exact_mod_cast h
  unfold rescale der B
  field_simp
  linarith only [h']

set_option maxHeartbeats 650000 in
lemma okCut_spec (hd : 0 < d) (hr : 0 < r) (h : okCut d r a = true) :
    rescale a ≤ val (d/r) - der (d/r) * (d/r) := by
  simp only [okCut, num, den] at h
  replace h := of_decide_eq_true h
  have h' : (a:ℝ)*(19443*(d:ℝ)^3)^2 ≤
      10000000000*(12128*(r:ℝ)^3)*(28*(12128*(r:ℝ)^3)-16*(19443*(d:ℝ)^3)) :=
    by exact_mod_cast h
  unfold rescale val der B
  field_simp
  linarith only [h']

lemma okRising_spec (hr : 0 < r) (h : okRising d r = true) :
    2*B ≤ (d/r : ℝ)^3 := by
  simp only [okRising, den, num] at h
  replace h := of_decide_eq_true h
  have h' : 2*(12128*(r:ℝ)^3) ≤ 19443*(d:ℝ)^3 := by exact_mod_cast h
  unfold B
  field_simp
  linarith only [h']

lemma okFalling_spec (hr : 0 < r) (h : okFalling d r = true) :
    (d/r : ℝ)^3 ≤ 2*B := by
  simp only [okFalling, den, num] at h
  replace h := of_decide_eq_true h
  have h' : 19443*(d:ℝ)^3 ≤ 2*(12128*(r:ℝ)^3) := by exact_mod_cast h
  unfold B
  field_simp
  linarith only [h']

lemma okConvex_spec (hr : 0 < r) (h : okConvex d r = true) :
    2*(d/r : ℝ)^3 ≤ 7*B := by
  simp only [okConvex, den, num] at h
  replace h := of_decide_eq_true h
  have h' : 2*(19443*(d:ℝ)^3) ≤ 7*(12128*(r:ℝ)^3) := by exact_mod_cast h
  unfold B
  field_simp
  linarith only [h']

end LJCert

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
namespace LJCert

open BernsteinPack

/- A dyadic box. The three packed tensors are control coefficients
   for W, D*W, J*W, all with the common offset 2^b. The grid variables
   keep track of the ordering of the first two coordinates. -/
structure Cell where
  a : ℕ
  b : ℕ
  ix : ℕ
  iy : ℕ
  dx : ℕ
  dy : ℕ

def Cell.next (w n m l : ℕ) (s : Cell) (axis : ℕ) (dir : Bool) : Cell :=
  let a := child w n m l axis s.a dir
  let i := if dir then 1 else 0
  if axis == 0 then ⟨a,s.b+n,2*s.ix+i,s.iy,2*s.dx,s.dy⟩
  else if axis == 1 then ⟨a,s.b+m,s.ix,2*s.iy+i,s.dx,2*s.dy⟩
  else ⟨a,s.b+l,s.ix,s.iy,s.dx,s.dy⟩

def Cell.lin (w n m l : ℕ) (s : Cell) (p q r c : ℤ) : Bool :=
  sign w n m l (s.b+1) s.a p q r (c - (p+q+r) * ((1 : ℕ) <<< s.b : ℕ))

def Cell.low (w n m l th : ℕ) (s : Cell) (d : ℕ) : Bool :=
  d ≤ 10 * th || s.lin w n m l (-(d:ℤ)) 10000000 0 0

def Cell.high (w n m l : ℕ) (s : Cell) (d : ℕ) : Bool :=
  s.lin w n m l d (-10000000) 0 0

def Cell.aff (w n m l : ℕ) (s : Cell) (a b : ℤ) : Bool :=
  s.lin w n m l a b 10000000000 0

/- Terminal tests. In cases 6 and 7 use monotonicity. Cases 8 and 9
   use slope and endpoint tests. A strict exclusion uses integer slack
   one before passing to real evaluation. -/
def Cell.leaf (w n m l th : ℕ) (s : Cell) (tag d e : ℕ) (a b : ℤ) : Bool :=
  if tag == 3 then decide ((s.iy + 1) * s.dx ≤ s.ix * s.dy)
  else if tag == 4 then s.lin w n m l th (-1000000) 0 (-1)
  else if tag == 5 then s.lin w n m l (-1) 0 1 0
  else if tag == 6 then
    0 < d && okRising d 10000000 && okVal d 10000000 a 0 &&
      s.low w n m l th d && s.aff w n m l a 0
  else if tag == 7 then
    0 < d && okFalling d 10000000 && okVal d 10000000 a 0 &&
      s.high w n m l d && s.aff w n m l a 0
  else if tag == 8 then
    0 < d && 0 < e && okVal d 10000000 a b && okVal e 10000000 a b &&
      okDer d 10000000 b && s.low w n m l th d && s.high w n m l e &&
      s.aff w n m l a b
  else
    0 < d && 0 < e && okVal d 10000000 a b && okDer e 100000000 b &&
      okCut e 100000000 a && okConvex e 100000000 && s.high w n m l d &&
      s.aff w n m l a b

/- Preorder tree encoding, least significant field first. The low
   four bits give the axis or terminal test. At a split the next
   twenty bits give the length in bits of the left subtree. -/
def treeLeft (v : ℕ) : ℕ :=
  (v >>> 24) % (1 <<< ((v >>> 4) % 1048576))

def treeRight (v : ℕ) : ℕ := v >>> (24 + (v >>> 4) % 1048576)

def treeD (v : ℕ) : ℕ := (v >>> 4) % 68719476736
def treeE (v : ℕ) : ℕ := (v >>> 40) % 68719476736
def treeA (v : ℕ) : ℤ := (((v >>> 76) % 1099511627776 : ℕ) : ℤ) - 549755813888
def treeB (v : ℕ) : ℤ := (((v >>> 116) % 1099511627776 : ℕ) : ℤ) - 549755813888

def fits (w n m l : ℕ) (s : Cell) : Bool :=
  decide (s.b + 1 + max n (max m l) + 4 ≤ w)

def replay (w n m l th : ℕ) : ℕ → Cell → ℕ → Bool
  | 0, _, _ => false
  | f+1, s, v =>
    let tag := v % 16
    if tag < 3 then
      fits w n m l s &&
      replay w n m l th f (s.next w n m l tag false) (treeLeft v) &&
      replay w n m l th f (s.next w n m l tag true) (treeRight v)
    else s.leaf w n m l th tag (treeD v) (treeE v) (treeA v) (treeB v)

end LJCert

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
namespace LJCert

open BernsteinPack

noncomputable def Cell.value (w n m l : ℕ) (s : Cell) (t : ℕ) (x y z : ℝ) : ℝ :=
  planeVal w n m l s.a t x y z - 2^s.b

structure Valid (w n m l th : ℕ) (s : Cell) (x y z D J : ℝ) : Prop where
  bound : Bound w (s.b+1) s.a
  hx : x ∈ Set.Icc (0:ℝ) 1
  hy : y ∈ Set.Icc (0:ℝ) 1
  hz : z ∈ Set.Icc (0:ℝ) 1
  dx : 0 < s.dx
  dy : 0 < s.dy
  ord : (s.ix + x) * s.dy ≤ (s.iy + y) * s.dx
  left : s.ix = 0 ∨ 0 < x
  pos : 0 < D
  minD : (th:ℝ) ≤ 1000000 * D
  weight : 0 < s.value w n m l 0 x y z
  dist : s.value w n m l 1 x y z = s.value w n m l 0 x y z * D
  cost : s.value w n m l 2 x y z = s.value w n m l 0 x y z * J

end LJCert

end LJ13Plus

namespace LJ13Plus.LJCert

open Finset

open BernsteinPack

variable {w n m l th : ℕ} {s : Cell} {x y z D J : ℝ}

def Good (w n m l th : ℕ) (s : Cell) : Prop :=
  ∀ x y z D J : ℝ, Valid w n m l th s x y z D J → 0 ≤ val D + J

/- The midpoint always belongs to the left child. This convention keeps
   the left endpoint of each noninitial horizontal interval open. -/
lemma split_point {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∃ dir : Bool, (if dir then 2*u-1 else 2*u) ∈ Set.Icc (0:ℝ) 1 ∧
      (dir = true → 0 < 2*u-1) := by
  rcases le_or_gt (2*u) 1 with h | h
  · exact ⟨false, ⟨mul_nonneg (by norm_num) hu.1, h⟩, by simp⟩
  · exact ⟨true, ⟨(sub_pos.mpr h).le, by simp only [↓reduceIte]; linarith [hu.2]⟩,
      fun _ => sub_pos.mpr h⟩

lemma split_index (i : ℕ) (u : ℝ) (dir : Bool) :
    (((2*i + (if dir then 1 else 0) : ℕ) : ℝ) + (if dir then 2*u-1 else 2*u)) =
      2*((i : ℝ)+u) := by
  cases dir <;> simp <;> ring

lemma split_open {i : ℕ} {u : ℝ} {dir : Bool} (h : i = 0 ∨ 0 < u)
    (hd : dir = true → 0 < 2*u-1) :
    2*i + (if dir then 1 else 0) = 0 ∨ 0 < (if dir then 2*u-1 else 2*u) := by
  cases dir
  · rcases h with hi | hu
    · exact Or.inl (by simp [hi])
    · exact Or.inr (mul_pos (by norm_num) hu)
  · exact Or.inr (hd rfl)

/- Subdivision multiplies all three planes and their common offset by
   the same positive factor. Hence the ratios D and J are unchanged. -/
lemma Valid.lift {s' : Cell} {x' y' z' : ℝ} {d : ℕ}
    (h : Valid w n m l th s x y z D J)
    (hb : Bound w (s.b+1+d) s'.a)
    (hx' : x' ∈ Set.Icc (0:ℝ) 1) (hy' : y' ∈ Set.Icc (0:ℝ) 1)
    (hz' : z' ∈ Set.Icc (0:ℝ) 1)
    (hdx : 0 < s'.dx) (hdy : 0 < s'.dy)
    (ho : (s'.ix + x') * s'.dy ≤ (s'.iy + y') * s'.dx)
    (hl : s'.ix = 0 ∨ 0 < x')
    (he : s'.b = s.b+d)
    (hp : ∀ t < 3, planeVal w n m l s'.a t x' y' z' =
      2^d * planeVal w n m l s.a t x y z) :
    Valid w n m l th s' x' y' z' D J := by
  have hv (t : ℕ) (ht : t < 3) :
      s'.value w n m l t x' y' z' = 2^d * s.value w n m l t x y z := by
    unfold Cell.value
    rw [hp t ht, he, pow_add]
    ring
  refine ⟨?_, hx', hy', hz', hdx, hdy, ho, hl, h.pos, h.minD, ?_, ?_, ?_⟩
  · rw [he, show s.b+d+1 = s.b+1+d by omega]
    exact hb
  · rw [hv 0 (by decide)]
    exact mul_pos (by positivity) h.weight
  · rw [hv 1 (by decide), hv 0 (by decide), h.dist, mul_assoc]
  · rw [hv 2 (by decide), hv 0 (by decide), h.cost, mul_assoc]

lemma Valid.next (h : Valid w n m l th s x y z D J) (axis : ℕ)
    (hf : fits w n m l s = true) :
    ∃ (dir : Bool) (x' y' z' : ℝ),
      Valid w n m l th (s.next w n m l axis dir) x' y' z' D J := by
  unfold fits at hf
  replace hf := of_decide_eq_true hf
  by_cases h0 : axis = 0
  · subst axis
    obtain ⟨dir, hx', hd⟩ := split_point h.hx
    obtain ⟨hb, hs⟩ := child0 (n := n) (m := m) (l := l) dir h.bound (by omega)
    refine ⟨dir, (if dir then 2*x-1 else 2*x), y, z, ?_⟩
    refine h.lift (d := n) hb hx' h.hy h.hz (Nat.mul_pos (by decide) h.dx) h.dy ?_
      (split_open h.left hd) rfl ?_
    · dsimp [Cell.next]
      rw [split_index, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination 2 * h.ord
    · exact fun t ht => planeVal_child0 (dir := dir) x y z
        fun i j k hi hj hk => hs t i j k ht hi hj hk
  by_cases h1 : axis = 1
  · subst axis
    obtain ⟨dir, hy', _⟩ := split_point h.hy
    obtain ⟨hb, hs⟩ := child1 (n := n) (m := m) (l := l) dir h.bound (by omega)
    refine ⟨dir, x, (if dir then 2*y-1 else 2*y), z, ?_⟩
    refine h.lift (d := m) hb h.hx hy' h.hz h.dx (Nat.mul_pos (by decide) h.dy) ?_
      h.left rfl ?_
    · dsimp [Cell.next]
      rw [split_index, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination 2 * h.ord
    · exact fun t ht => planeVal_child1 (dir := dir) x y z
        fun i j k hi hj hk => hs t i j k ht hi hj hk
  obtain ⟨dir, hz', _⟩ := split_point h.hz
  obtain ⟨hb, hs⟩ := child2 (n := n) (m := m) (l := l) dir h.bound (by omega)
  refine ⟨dir, x, y, (if dir then 2*z-1 else 2*z), ?_⟩
  have he : s.next w n m l axis dir = s.next w n m l 2 dir := by
    simp [Cell.next, child, h0, h1]
  rw [he]
  refine h.lift (d := l) hb h.hx h.hy hz' h.dx h.dy h.ord h.left rfl ?_
  exact fun t ht => planeVal_child2 (dir := dir) x y z
    fun i j k hi hj hk => hs t i j k ht hi hj hk

lemma Good.split (axis : ℕ) (hf : fits w n m l s = true)
    (hL : Good w n m l th (s.next w n m l axis false))
    (hR : Good w n m l th (s.next w n m l axis true)) :
    Good w n m l th s := by
  intro x y z D J h
  obtain ⟨dir, x', y', z', h'⟩ := h.next axis hf
  cases dir
  · exact hL x' y' z' D J h'
  · exact hR x' y' z' D J h'

end LJ13Plus.LJCert

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
namespace LJCert

open BernsteinPack

variable {w n m l th : ℕ} {s : Cell} {x y z D J : ℝ} {tag d e : ℕ} {a b : ℤ}

/- The packed sign test implies the corresponding inequality in real
    coordinates. All three planes have the same positive scale W. -/
set_option maxHeartbeats 800000 in
lemma Valid.lin (h : Valid w n m l th s x y z D J)
    {p q r c : ℤ} (hl : s.lin w n m l p q r c = true) :
    0 ≤ ((p:ℝ) + q*D + r*J) * s.value w n m l 0 x y z + c := by
  have h0 := planeVal_sign h.hx h.hy h.hz (sign_ok h.bound hl)
  simp only [Nat.shiftLeft_eq, one_mul] at h0
  push_cast at h0
  have hh : 0 ≤ p*s.value w n m l 0 x y z + q*s.value w n m l 1 x y z +
      r*s.value w n m l 2 x y z + c := by
    unfold Cell.value
    linarith only [h0]
  rw [h.dist, h.cost] at hh
  linarith only [hh]

lemma Valid.test (h : Valid w n m l th s x y z D J)
    {p q r : ℤ} (hl : s.lin w n m l p q r 0 = true) :
    0 ≤ (p:ℝ) + q*D + r*J := by
  have hh := h.lin hl
  rw [Int.cast_zero, add_zero] at hh
  exact nonneg_of_mul_nonneg_left hh h.weight

lemma Valid.low (h : Valid w n m l th s x y z D J)
    (hl : s.low w n m l th d = true) :
    (d:ℝ)/10000000 ≤ D := by
  simp only [Cell.low, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl with hd | hd
  · have h' : (d:ℝ) ≤ 10 * th := by exact_mod_cast hd
    linarith only [h', h.minD]
  · have h' := h.test hd
    push_cast at h'
    linarith only [h']

lemma Valid.high (h : Valid w n m l th s x y z D J)
    (hl : s.high w n m l d = true) :
    D ≤ (d:ℝ)/10000000 := by
  have h' := h.test hl
  push_cast at h'
  linarith only [h']

lemma Valid.aff (h : Valid w n m l th s x y z D J)
    (ha : s.aff w n m l a b = true) (hl : rescale a + rescale b * D ≤ val D) :
    0 ≤ val D + J := by
  have h' := h.test ha
  push_cast at h'
  unfold rescale at hl
  linarith only [h', hl]

lemma Valid.ordered (h : Valid w n m l th s x y z D J) :
    s.ix * s.dy < (s.iy+1) * s.dx := by
  rcases h.left with hz | hx
  · rw [hz, zero_mul]
    exact Nat.mul_pos (Nat.succ_pos _) h.dx
  have hlt : (s.ix:ℝ)*s.dy < ((s.iy:ℝ)+1)*s.dx := by
    have hx' := mul_pos hx (show (0 : ℝ) < s.dy by exact_mod_cast h.dy)
    have hy' := mul_le_mul_of_nonneg_right h.hy.2 (Nat.cast_nonneg (α := ℝ) s.dx)
    linarith only [hx', hy', h.ord]
  exact_mod_cast hlt

set_option maxHeartbeats 850000 in
lemma Valid.leaf (h : Valid w n m l th s x y z D J)
    (hv : s.leaf w n m l th tag d e a b = true) :
    0 ≤ val D + J := by
  unfold Cell.leaf at hv
  split at hv
  · exact (h.ordered.not_ge (of_decide_eq_true hv)).elim
  split at hv
  · have hc := h.lin hv
    push_cast at hc
    have hl := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.minD) h.weight.le
    exfalso
    linarith only [hc, hl]
  split at hv
  · have hh := h.test hv
    push_cast at hh
    unfold val
    linarith only [hh, sq_nonneg (2 * (B/D^3) - 1)]
  split at hv
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨hd, hr⟩, h0⟩, hl⟩, ha⟩ := hv
    apply h.aff ha
    have hh := okVal_spec hd (by decide) h0
    simpa only [Nat.cast_ofNat, rescale, val, Int.cast_zero, zero_div, zero_mul, add_zero]
      using hh.trans (lj_low_arc B _ D Bpos.le (by positivity)
        (by simpa only [Nat.cast_ofNat] using h.low hl) (okRising_spec (by decide) hr))
  split at hv
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨hd, hr⟩, h0⟩, hl⟩, ha⟩ := hv
    apply h.aff ha
    have hh := okVal_spec hd (by decide) h0
    simpa only [Nat.cast_ofNat, rescale, val, Int.cast_zero, zero_div, zero_mul, add_zero]
      using hh.trans (lj_high_arc B D _ Bpos.le h.pos
        (by simpa only [Nat.cast_ofNat] using h.high hl) (okFalling_spec (by decide) hr))
  split at hv
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨⟨⟨⟨hd, he⟩, h0⟩, h1⟩, h2⟩, hl⟩, hu⟩, ha⟩ := hv
    apply h.aff ha
    refine line ?_ ?_ ?_ (okVal_spec hd (by decide) h0)
      (okVal_spec he (by decide) h1) (okDer_spec hd (by decide) h2)
    · positivity
    · simpa only [Nat.cast_ofNat] using h.low hl
    · simpa only [Nat.cast_ofNat] using h.high hu
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨⟨⟨⟨hd, he⟩, h1⟩, h2⟩, h0⟩, hc⟩, hu⟩, ha⟩ := hv
    apply h.aff ha
    refine tangent ?_ h.pos ?_ (okCut_spec he (by decide) h0)
      (okVal_spec hd (by decide) h1) (okDer_spec he (by decide) h2)
      (okConvex_spec (by decide) hc)
    · positivity
    · simpa only [Nat.cast_ofNat] using h.high hu

end LJCert

end LJ13Plus

namespace LJ13Plus.LJCert

open Finset

open BernsteinPack

variable {w n m l th fuel code : ℕ} {s : Cell} {x y z D J : ℝ}

lemma Good.of_replay (ht : replay w n m l th fuel s code = true) :
    Good w n m l th s := by
  induction fuel generalizing s code with
  | zero => simp [replay] at ht
  | succ fuel ih =>
    by_cases htag : code % 16 < 3
    · simp only [replay, if_pos htag, Bool.and_eq_true] at ht
      exact Good.split _ ht.1.1 (ih ht.1.2) (ih ht.2)
    · simp only [replay, if_neg htag] at ht
      exact fun _ _ _ _ _ h => Valid.leaf h ht

lemma Valid.replay_ok (h : Valid w n m l th s x y z D J)
    (ht : replay w n m l th fuel s code = true) : 0 ≤ val D + J :=
  Good.of_replay ht x y z D J h

end LJ13Plus.LJCert

namespace LJ13Plus.LJCert

abbrev Term := ℤ × (ℕ → ℤ) × (ℕ → ℤ) × (ℕ → ℤ)

noncomputable def evalTerm (n m l : ℕ) (t : Term) (x y z : ℝ) : ℝ :=
  (t.1 : ℝ) * bern n (fun i => (t.2.1 i : ℝ)) x *
    bern m (fun i => (t.2.2.1 i : ℝ)) y * bern l (fun i => (t.2.2.2 i : ℝ)) z

noncomputable def evalTerms (n m l : ℕ) (ts : List Term) (x y z : ℝ) : ℝ :=
  (ts.map (fun t => evalTerm n m l t x y z)).sum

structure Row where
  a : ℤ
  b : ℤ
  r0 : ℤ
  price : ℤ
  fs : ℕ → ℕ → ℕ → ℤ
  fc : ℕ → ℕ → ℕ → ℤ
  gs : ℕ → ℤ
  gc : ℕ → ℤ
  alpha : ℕ → ℤ

end LJ13Plus.LJCert

namespace LJ13Plus.LJCert

open Finset

def sideN (c : Bool) : ℕ := if c then 1 else 5
def sideH (c : Bool) : ℕ := if c then 0 else 1
def sideM (c : Bool) : ℕ := if c then 2 else 12

abbrev ZVec := ℕ → ℤ
def sideF (r : Row) (c : Bool) (l k : ℕ) : ZVec :=
  if c then r.fc l k else r.fs l k
def sideG (r : Row) (c : Bool) : ZVec := if c then r.gc else r.gs

noncomputable def bval (n : ℕ) (v : ZVec) (x : ℝ) : ℝ :=
  bern n (fun i => (v i : ℝ)) x
noncomputable def uval (n : ℕ) (v : ZVec) (x : ℝ) : ℝ :=
  ubern n (fun i => (v i : ℝ)) x

noncomputable def radR (r : Row) (c : Bool) (x : ℝ) : ℝ :=
  if c then ((r.a : ℝ)*(1-x)+r.b*x)/1000
  else (r.r0 : ℝ)/1000*(1-x)+13*((r.r0 : ℝ)+250)/13250*x

noncomputable def radU (r : Row) (c : Bool) (x : ℝ) : ℝ :=
  if c then 1 else 1-x+((r.r0 : ℝ)+250)/13250*x

noncomputable def radius (r : Row) (c : Bool) (x : ℝ) : ℝ :=
  radR r c x / radU r c x

noncomputable def etaVal (r : Row) (c : Bool) (x : ℝ) : ℝ :=
  if c then radius r c x / (11/25) else 1

noncomputable def fVal (r : Row) (c : Bool) (x : ℝ) (l : Fin 6) (k : Fin 7) : ℝ :=
  bval (sideN c) (sideF r c l k) x / 100000000000

noncomputable def gVal (r : Row) (c : Bool) (x : ℝ) : ℝ :=
  bval (sideN c) (sideG r c) x / 100000000000

noncomputable def aVal (r : Row) (c : Bool) (x : ℝ) : ℝ :=
  if c then 0 else bval 9 r.alpha x / 100000000000

noncomputable def priceVal (r : Row) : ℝ := (r.price : ℝ) / 100000000000

noncomputable def legVal (t : ℝ) : Fin 6 → ℝ :=
  ![(1 : ℝ), t, (3*t^2-1)/2, (5*t^3-3*t)/2,
      (35*t^4-30*t^2+3)/8, (63*t^5-70*t^3+15*t)/8]

noncomputable def pVal (r : Row) (c d : Bool) (x y t : ℝ) : ℝ :=
  (∑ l : Fin 6, (∑ k : Fin 7, fVal r c x l k * fVal r d y l k) * legVal t l) +
    (etaVal r c x * gVal r d y + gVal r c x * etaVal r d y) * t

noncomputable def dVal (r : Row) (c : Bool) (x y z : ℝ) : ℝ :=
  radius r c x ^ 2 + radius r false y ^ 2 -
    2 * radius r c x * radius r false y * (2*z-1)

noncomputable def jVal (r : Row) (c far : Bool) (x y z : ℝ) : ℝ :=
  (287282/6481 - 78/10000000)/78 -
    (pVal r c false x y (2*z-1) + (pVal r c c x x 1 + pVal r false false y y 1)/24) +
    (aVal r c x + (if c then -11 else 1) * aVal r false y)/12 -
    priceVal r * ((if far then 1 else 0) - 1/78)

end LJ13Plus.LJCert

namespace LJ13Plus.LJCert

open Finset

def zchoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => zchoose n k * (n-k) / (k+1)

lemma zchoose_eq (n k : ℕ) : zchoose n k = n.choose k := by
  induction k with
  | zero => simp [zchoose]
  | succ k h => rw [zchoose, h, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]

def zsigma (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => zsigma f k + f k

lemma zsigma_eq (f : ℕ → ℤ) (n : ℕ) :
    (zsigma f n : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [zsigma]
  | succ n ih => rw [zsigma, Int.cast_add, ih, sum_range_succ]

def zmul (n m : ℕ) (f g : ZVec) : ZVec := fun k =>
  zsigma (fun i => if i ≤ k ∧ k-i ≤ m then f i * g (k-i) else 0) (n+1)

lemma uval_zmul (n m : ℕ) (f g : ZVec) (x : ℝ) :
    uval (n+m) (zmul n m f g) x = uval n f x * uval m g x := by
  unfold uval
  rw [← ubern_conv]
  apply ubern_congr
  intro k _
  rw [zmul, zsigma_eq]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ≤ k ∧ k-i ≤ m
  · rw [sum_eq_single_of_mem (k-i) (mem_range.mpr (by omega))]
    · simp [h, show i+(k-i)=k by omega]
    · intro j _ hj
      simp [show i+j≠k by omega]
  · rw [if_neg h, Int.cast_zero]
    exact (sum_eq_zero fun j hj => by
      rw [mem_range] at hj
      exact if_neg (by omega)).symm

def zbin (n : ℕ) : ZVec := fun i => (zchoose n i : ℤ)
def zweight (n : ℕ) (f : ZVec) : ZVec := fun i => zbin n i * f i

lemma uval_zweight (n : ℕ) (f : ZVec) (x : ℝ) :
    uval n (zweight n f) x = bval n f x := by
  unfold uval bval ubern bern
  refine sum_congr rfl fun i _ => ?_
  simp only [zweight, zbin, zchoose_eq, Int.cast_mul, Int.cast_natCast]
  ring

lemma uval_zbin (n : ℕ) (x : ℝ) : uval n (zbin n) x = 1 := by
  have h := uval_zweight n (fun _ => 1) x
  have he : zweight n (fun _ => 1) = zbin n := by
    funext i
    simp [zweight]
  rw [he] at h
  simpa [bval, bern_const] using h

def zlift (n m : ℕ) (f : ZVec) : ZVec := zmul n (m-n) f (zbin (m-n))

lemma uval_zlift (n m : ℕ) (f : ZVec) (x : ℝ) (h : n ≤ m) :
    uval m (zlift n m f) x = uval n f x := by
  unfold zlift
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le h]
  rw [uval_zmul, uval_zbin, mul_one]

def zunit (n : ℕ) : ℕ := if n == 2 then 2 else if n == 5 then 10 else 27720
def znorm (n : ℕ) (f : ZVec) : ZVec :=
  fun i => ((zunit n / zchoose n i : ℕ) : ℤ) * f i

lemma zunit_eq (n i : ℕ) (h : n=2 ∨ n=5 ∨ n=12) (hi : i ≤ n) :
    zunit n / zchoose n i * n.choose i = zunit n := by
  rcases h with rfl|rfl|rfl <;> interval_cases i <;> decide

lemma bval_znorm (n : ℕ) (f : ZVec) (x : ℝ) (h : n=2 ∨ n=5 ∨ n=12) :
    bval n (znorm n f) x = (zunit n : ℝ) * uval n f x := by
  apply bern_scale
  intro i hi
  have hi' := congrArg Nat.cast (α := ℕ) (β := ℝ) (zunit_eq n i h hi)
  rw [Nat.cast_mul] at hi'
  simp only [znorm, Int.cast_mul, Int.cast_natCast]
  rw [← hi']
  ring

lemma uval_add (n : ℕ) (f g : ZVec) (x : ℝ) :
    uval n (fun i => f i + g i) x = uval n f x + uval n g x := by
  simp only [uval, Int.cast_add, ubern_add]

lemma uval_mul (n : ℕ) (f : ZVec) (a : ℤ) (x : ℝ) :
    uval n (fun i => a * f i) x = (a : ℝ) * uval n f x := by
  simp only [uval, Int.cast_mul, ubern_mul]

lemma uval_sum (n m : ℕ) (f : ℕ → ZVec) (x : ℝ) :
    uval n (fun i => zsigma (fun j => f j i) m) x =
    ∑ j : Fin m, uval n (f j) x := by
  simp only [uval, zsigma_eq]
  rw [ubern_sum, Finset.sum_range]

end LJ13Plus.LJCert

namespace LJ13Plus.LJCert

open Finset

def zangle (l : ℕ) : ZVec := fun i =>
  match l, i with
  | 0, 0 => 1
  | 0, 1 => 5
  | 0, 2 => 10
  | 0, 3 => 10
  | 0, 4 => 5
  | 0, 5 => 1
  | 1, 0 => -1
  | 1, 1 => -3
  | 1, 2 => -2
  | 1, 3 => 2
  | 1, 4 => 3
  | 1, 5 => 1
  | 2, 0 => 1
  | 2, 1 => -1
  | 2, 2 => -8
  | 2, 3 => -8
  | 2, 4 => -1
  | 2, 5 => 1
  | 3, 0 => -1
  | 3, 1 => 7
  | 3, 2 => 8
  | 3, 3 => -8
  | 3, 4 => -7
  | 3, 5 => 1
  | 4, 0 => 1
  | 4, 1 => -15
  | 4, 2 => 20
  | 4, 3 => 20
  | 4, 4 => -15
  | 4, 5 => 1
  | 5, 0 => -1
  | 5, 1 => 25
  | 5, 2 => -100
  | 5, 3 => 100
  | 5, 4 => -25
  | 5, 5 => 1
  | _, _ => 0

def zplus (f g : ZVec) : ZVec := fun i => f i + g i
def zscale (a : ℤ) (f : ZVec) : ZVec := fun i => a * f i
def ztot (n : ℕ) (f : ℕ → ZVec) : ZVec := fun i => zsigma (fun j => f j i) n

def sideR (r : Row) (c : Bool) : ZVec :=
  if c then fun i => 53 * (if i == 0 then r.a else r.b)
  else fun i => if i == 0 then 53*r.r0 else 52*(r.r0+250)

def sideU (r : Row) (c : Bool) : ZVec :=
  if c then fun _ => 53000
  else fun i => if i == 0 then 53000 else 4*(r.r0+250)

def sideEta (r : Row) (c : Bool) : ZVec :=
  if c then fun i => 2500000000 * (if i == 0 then r.a else r.b)
  else fun _ => 1100000000000

def zframe (r : Row) (c : Bool) (v : ZVec) : ZVec :=
  let n := sideN c
  let h := sideH c
  zmul (n+n) (h+h) v (zmul h h (sideU r c) (sideU r c))

def sideW2 (r : Row) (c : Bool) : ZVec :=
  zframe r c (zbin (sideN c + sideN c))

def sideR2 (r : Row) (c : Bool) : ZVec :=
  zlift 2 (sideM c) (zmul 1 1 (sideR r c) (sideR r c))

def sideRU (r : Row) (c : Bool) : ZVec :=
  zlift (1+sideH c) (sideM c) (zmul 1 (sideH c) (sideR r c) (sideU r c))

def sideLift (r : Row) (c : Bool) (v : ZVec) : ZVec :=
  let n := sideN c
  zframe r c (zlift n (n+n) (zweight n v))

def sideAlpha (r : Row) (c : Bool) : ZVec :=
  if c then fun _ => 0 else zframe r false (zlift 9 10 (zweight 9 r.alpha))

def sideProd (c : Bool) (v w : ZVec) : ZVec :=
  let n := sideN c
  zmul n n (zweight n v) (zweight n w)

def sideDiag (r : Row) (c : Bool) : ZVec :=
  zframe r c (zplus
    (zscale 11 (ztot 6 fun l => ztot 7 fun k =>
      sideProd c (sideF r c l k) (sideF r c l k)))
    (zscale 2 (sideProd c (sideEta r c) (sideG r c))))

def mkGram (c : Bool) (u : ℤ) (a b : ZVec) (l : ℕ) : Term :=
  (u, znorm (sideM c) a, znorm 12 b, znorm 5 (zangle l))

def rootW (r : Row) (c : Bool) : List Term :=
  [mkGram c 222427920000000000000000000000 (sideW2 r c) (sideW2 r false) 0]

def rootA (r : Row) (c : Bool) : List Term :=
  [mkGram c 222427920000000000000000000000 (sideR2 r c) (sideW2 r false) 0,
   mkGram c 222427920000000000000000000000 (sideW2 r c) (sideR2 r false) 0,
   mkGram c (-444855840000000000000000000000) (sideRU r c) (sideRU r false) 1]

def gramConst (r : Row) (far : Bool) : ℤ :=
  126404057757208000000000000000 +
  (if far then -77 else 1)*r.price*28516400000000000

def gramProduct (r : Row) (c : Bool) (l k : ℕ) : Term :=
  mkGram c (-22242792) (sideLift r c (sideF r c l k))
    (sideLift r false (sideF r false l k)) l

def gramProducts (r : Row) (c : Bool) : List Term :=
  (List.range 6).flatMap fun l => (List.range 7).map (gramProduct r c l)

def rootT (r : Row) (c far : Bool) : List Term :=
  mkGram c (gramConst r far) (sideW2 r c) (sideW2 r false) 0 ::
  mkGram c (-84253) (sideDiag r c) (sideW2 r false) 0 ::
  mkGram c (-84253) (sideW2 r c) (sideDiag r false) 0 ::
  mkGram c 185356600000000000 (sideAlpha r c) (sideW2 r false) 0 ::
  mkGram c (if c then -2038922600000000000 else 185356600000000000)
    (sideW2 r c) (sideAlpha r false) 0 ::
  mkGram c (-2022072) (sideLift r c (sideEta r c))
    (sideLift r false (sideG r false)) 1 ::
  mkGram c (-2022072) (sideLift r c (sideG r c))
    (sideLift r false (sideEta r false)) 1 ::
  gramProducts r c

end LJ13Plus.LJCert

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
namespace LJCert

open BernsteinPack

/- Pack a list of separated products. Evaluate the three one-dimensional
   polynomials at distinct powers of the digit base. Signed arithmetic
   is exact, and each final coefficient is bounded before extraction. -/

def bitVal (d : ℕ) : ℤ := ((1:ℕ) <<< d : ℕ)

def encodeLine (w : ℕ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => encodeLine w f k + f k * bitVal (w*k)

def upperLine (f : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | k+1 => max (upperLine f k) (f k).natAbs

def encodeTerm (w n m l : ℕ) (t : Term) : ℤ :=
  t.1 * encodeLine (w*((m+1)*(l+1))) t.2.1 (n+1) *
    encodeLine (w*(l+1)) t.2.2.1 (m+1) * encodeLine w t.2.2.2 (l+1)

def upperTerm (n m l : ℕ) (t : Term) : ℕ :=
  t.1.natAbs * upperLine t.2.1 (n+1) * upperLine t.2.2.1 (m+1) * upperLine t.2.2.2 (l+1)

def encodeList (w n m l : ℕ) (ts : List Term) : ℤ :=
  (ts.map (encodeTerm w n m l)).sum

def upperList (n m l : ℕ) (ts : List Term) : ℕ :=
  (ts.map (upperTerm n m l)).sum

def initialData (w n m l b : ℕ) (W A T : List Term) : ℕ :=
  let N := (n+1)*(m+1)*(l+1)
  let off : ℤ := copies w N (1 <<< b)
  let u := bitVal (w*N)
  ((encodeList w n m l W + off) + u*((encodeList w n m l A + off) +
    u*(encodeList w n m l T + off))).toNat

def initial (w n m l b : ℕ) (W A T : List Term) (c : Bool) : Cell :=
  ⟨initialData w n m l b W A T, b, 0, if c then 1 else 0, 1, 1⟩

def prepared (w n m l b : ℕ) (W A T : List Term) : Bool :=
  b + 1 ≤ w && upperList n m l W < 1 <<< b && upperList n m l A < 1 <<< b &&
    upperList n m l T < 1 <<< b &&
    checkWidth w n m l (b+1) (initialData w n m l b W A T)

end LJCert

end LJ13Plus

namespace LJ13Plus.LJCert

open Finset BernsteinPack

def entry (t : Term) (i j k : ℕ) : ℤ :=
  t.1 * t.2.1 i * t.2.2.1 j * t.2.2.2 k

def coeffs (ts : List Term) (i j k : ℕ) : ℤ :=
  (ts.map (fun t => entry t i j k)).sum

lemma initial_bound {w n m l b : ℕ} {W A T : List Term}
    (hp : prepared w n m l b W A T = true) :
    Bound w (b+1) (initialData w n m l b W A T) := by
  simp only [prepared,Bool.and_eq_true,decide_eq_true_eq] at hp
  exact checkWidth_ok hp.1.1.1.1 hp.2

variable {w n m l b i j k q : ℕ}

lemma bitVal_eq (d : ℕ) : bitVal d = (2:ℤ)^d := by
  simp [bitVal,Nat.shiftLeft_eq]

lemma encodeLine_sum (w : ℕ) (f : ℕ → ℤ) (d : ℕ) :
    encodeLine w f d = ∑ i ∈ range d, f i * bitVal (w*i) := by
  induction d with
  | zero => simp [encodeLine]
  | succ d ih => rw [encodeLine,sum_range_succ,ih]

lemma upperLine_le {i : ℕ} (hi : i < n) (f : ℕ → ℤ) :
    (f i).natAbs ≤ upperLine f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upperLine]
    by_cases h : i = n
    · subst i; exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

lemma coeffs_le (hi : i ≤ n) (hj : j ≤ m) (hk : k ≤ l) (ts : List Term) :
    (coeffs ts i j k).natAbs ≤ upperList n m l ts := by
  induction ts with
  | nil => simp [coeffs,upperList]
  | cons t ts ih =>
    have he : (entry t i j k).natAbs ≤ upperTerm n m l t := by
      simp only [entry,upperTerm,Int.natAbs_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (upperLine_le (Nat.lt_succ_of_le hi) _)) (upperLine_le (Nat.lt_succ_of_le hj) _))
          (upperLine_le (Nat.lt_succ_of_le hk) _)
    simp only [coeffs,upperList,List.map_cons,List.sum_cons]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add he ih)

lemma block_sum (n m : ℕ) (f : ℕ → ℤ) :
    (∑ q ∈ range (n*m), f q) = ∑ i ∈ range n, ∑ j ∈ range m, f (i*m+j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

lemma unpair_digits (hi : i < m) (q : ℕ) :
    (q*m+i)/m = q ∧ (q*m+i)%m = i := by
  rw [mul_comm q,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hi,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hi,add_zero]
  exact ⟨rfl,rfl⟩

lemma encodeTerm_sum (w n m l : ℕ) (t : Term) :
    encodeTerm w n m l t =
      ∑ q ∈ range ((n+1)*(m+1)*(l+1)),
        entry t (q/(l+1)/(m+1)) (q/(l+1)%(m+1)) (q%(l+1)) * bitVal (w*q) := by
  rw [block_sum,block_sum]
  rw [encodeTerm,encodeLine_sum,mul_sum,sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [encodeLine_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [encodeLine_sum,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hj₁,hj₂⟩ := unpair_digits (mem_range.mp hj) i
  obtain ⟨hk₁,hk₂⟩ := unpair_digits (mem_range.mp hk) (i*(m+1)+j)
  rw [hk₁,hk₂,hj₁,hj₂]
  simp only [bitVal_eq,entry]
  rw [show w*((i*(m+1)+j)*(l+1)+k) = w*((m+1)*(l+1))*i + w*(l+1)*j + w*k by ring,
    pow_add,pow_add]
  ring

def flatCoeff (m l : ℕ) (ts : List Term) (q : ℕ) : ℤ :=
  coeffs ts (q/(l+1)/(m+1)) (q/(l+1)%(m+1)) (q%(l+1))

lemma encodeList_sum (w n m l : ℕ) (ts : List Term) :
    encodeList w n m l ts =
      ∑ q ∈ range ((n+1)*(m+1)*(l+1)), flatCoeff m l ts q * bitVal (w*q) := by
  induction ts with
  | nil => simp [encodeList,flatCoeff,coeffs]
  | cons t ts ih =>
    change encodeTerm w n m l t + encodeList w n m l ts = _
    rw [encodeTerm_sum,ih]
    simp only [flatCoeff,coeffs,List.map_cons,List.sum_cons,add_mul,sum_add_distrib]

lemma flatCoeff_le {ts : List Term} (h : upperList n m l ts < 2^b)
    (hq : q < (n+1)*(m+1)*(l+1)) :
    (flatCoeff m l ts q).natAbs < 2^b := by
  have hi : q/(l+1)/(m+1) ≤ n := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega),Nat.div_lt_iff_lt_mul (by omega)]
    exact hq
  have hj : q/(l+1)%(m+1) ≤ m := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have hk : q%(l+1) ≤ l := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  exact (coeffs_le hi hj hk ts).trans_lt h

lemma packed_lt {f : ℕ → ℕ} (hw : 0 < w) (hf : ∀ q < n, f q < 2^w) :
    (∑ q ∈ range n, f q * (2^w)^q) < 2^(w*n) := by
  have hle : (∑ q ∈ range n, f q * (2^w)^q) ≤ copies w n (mask w) := by
    rw [copies_sum hw]
    apply sum_le_sum
    intro q hq
    apply Nat.mul_le_mul_right
    rw [mask_def]
    have := hf q (mem_range.mp hq)
    omega
  have he : copies w n (mask w) = 2^(w*n) - 1 := by
    unfold copies
    rw [mask_def,mask_def,Nat.div_mul_cancel]
    exact Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right w n)
  rw [he] at hle
  have := Nat.two_pow_pos (w*n)
  omega

lemma encoded_spec {ts : List Term} (hb : b+1 ≤ w) (h : upperList n m l ts < 2^b) :
    let N := (n+1)*(m+1)*(l+1)
    ∃ a : ℕ, (a : ℤ) = encodeList w n m l ts + (copies w N (1 <<< b) : ℤ) ∧
      a < 2^(w*N) ∧
      ∀ i j k, i ≤ n → j ≤ m → k ≤ l →
        (digit w ((i*(m+1)+j)*(l+1)+k) a : ℤ) - 2^b = coeffs ts i j k := by
  let N := (n+1)*(m+1)*(l+1)
  let f := fun q => (flatCoeff m l ts q + 2^b).toNat
  have hf (q : ℕ) (hq : q < N) : (f q : ℤ) = flatCoeff m l ts q + 2^b ∧ f q < 2^w := by
    have hl := flatCoeff_le h hq
    have hw := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    rw [pow_succ] at hw
    have he : (2:ℤ)^b = ((2^b:ℕ):ℤ) := by simp
    unfold f
    rw [he]
    omega
  have hf' : ∀ q < N, f q < 2^w := fun q hq => (hf q hq).2
  refine ⟨∑ q ∈ range N, f q * (2^w)^q, ?_, packed_lt (by omega) hf', ?_⟩
  · rw [encodeList_sum,copies_sum (by omega),Nat.cast_sum,Nat.cast_sum,←sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    rw [Nat.cast_mul,(hf q (mem_range.mp hq)).1,bitVal_eq,pow_mul]
    simp [Nat.shiftLeft_eq,add_mul]
  · intro i j k hi hj hk
    rw [digit_sum (flat_lt hi hj hk) hf', (hf _ (flat_lt hi hj hk)).1,add_sub_cancel_right]
    obtain ⟨hj₁,hj₂⟩ := unpair_digits (Nat.lt_succ_of_le hj) i
    obtain ⟨hk₁,hk₂⟩ := unpair_digits (Nat.lt_succ_of_le hk) (i*(m+1)+j)
    rw [flatCoeff,hk₁,hk₂,hj₁,hj₂]

lemma stack_digits {x y z : ℕ} (hx : x < 2^w) (hy : y < 2^w) (hz : z < 2^w) :
    let a := x + 2^w*(y + 2^w*z)
    digit w 0 a = x ∧ digit w 1 a = y ∧ digit w 2 a = z := by
  dsimp only
  have div (u v : ℕ) (hu : u < 2^w) : (u+2^w*v)/2^w = v := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),Nat.div_eq_of_lt hu,zero_add]
  refine ⟨?_,?_,?_⟩
  · rw [digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
  · rw [digit_succ,div _ _ hx,digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy]
  · rw [digit_succ,div _ _ hx,digit_succ,div _ _ hy,digit_zero,Nat.mod_eq_of_lt hz]

lemma initial_slot {w n m l b : ℕ} {W A T : List Term}
    (hp : prepared w n m l b W A T = true) (i j k : ℕ)
    (hi : i ≤ n) (hj : j ≤ m) (hk : k ≤ l) :
    let t := fun q => (slot w n m l (initialData w n m l b W A T) q i j k : ℤ) - 2^b
    t 0 = coeffs W i j k ∧ t 1 = coeffs A i j k ∧ t 2 = coeffs T i j k := by
  simp only [prepared,Bool.and_eq_true,decide_eq_true_eq,Nat.shiftLeft_eq,one_mul] at hp
  obtain ⟨⟨⟨⟨hb,hW⟩,hA⟩,hT⟩,_⟩ := hp
  obtain ⟨x,ex,hx,dx⟩ := encoded_spec hb hW
  obtain ⟨y,ey,hy,dy⟩ := encoded_spec hb hA
  obtain ⟨z,ez,hz,dz⟩ := encoded_spec hb hT
  let N := (n+1)*(m+1)*(l+1)
  have hd : initialData w n m l b W A T = x + 2^(w*N)*(y + 2^(w*N)*z) := by
    have he : bitVal (w*N) = ((2^(w*N):ℕ):ℤ) := by simp [bitVal_eq]
    unfold initialData
    dsimp only
    rw [← ex,← ey,← ez,he]
    norm_cast
  have hs (q : ℕ) : slot w n m l (initialData w n m l b W A T) q i j k =
      digit w ((i*(m+1)+j)*(l+1)+k)
        (digit (w*N) q (x + 2^(w*N)*(y + 2^(w*N)*z))) := by
    rw [hd,slot,← digit_comp _ _ (flat_lt hi hj hk)]
    congr 1
    ring
  obtain ⟨sx,sy,sz⟩ := stack_digits hx hy hz
  dsimp only
  rw [hs,hs,hs,sx,sy,sz]
  exact ⟨dx i j k hi hj hk,dy i j k hi hj hk,dz i j k hi hj hk⟩

end LJ13Plus.LJCert

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
namespace LJCert

open BernsteinPack

lemma bern_mul_right (n : ℕ) (a : ℝ) (f : ℕ → ℝ) (x : ℝ) :
    bern n (fun i => f i * a) x = bern n f x * a := by
  simp only [bern, sum_mul]
  exact sum_congr rfl fun i _ => by ring

lemma evalEntry (n m l : ℕ) (t : Term) (x y z : ℝ) :
    bern3 n m l (fun i j k => (entry t i j k : ℝ)) x y z =
      evalTerm n m l t x y z := by
  simp only [bern3, entry, Int.cast_mul, evalTerm]
  simp only [bern_mul_right, bern_mul]

lemma evalCoeffs (n m l : ℕ) (ts : List Term) (x y z : ℝ) :
    bern3 n m l (fun i j k => (coeffs ts i j k : ℝ)) x y z =
      evalTerms n m l ts x y z := by
  induction ts with
  | nil => simp [coeffs, evalTerms, bern3_const]
  | cons t ts ih =>
    have hh (i j k) : (coeffs (t::ts) i j k : ℝ) =
        (entry t i j k : ℝ) + (coeffs ts i j k : ℝ) := by
      simp [coeffs]
    have he : evalTerms n m l (t::ts) x y z =
        evalTerm n m l t x y z + evalTerms n m l ts x y z := by
      simp [evalTerms]
    rw [he, ← ih, ← evalEntry]
    simp only [bern3, hh, bern_add]

lemma evalPlane {w n m l a q b : ℕ} {ts : List Term} (x y z : ℝ)
    (he : ∀ i j k, i ≤ n → j ≤ m → k ≤ l →
      (slot w n m l a q i j k : ℤ) - 2^b = coeffs ts i j k) :
    planeVal w n m l a q x y z - 2^b = evalTerms n m l ts x y z := by
  have hh : planeVal w n m l a q x y z =
      bern3 n m l (fun i j k => (coeffs ts i j k : ℝ) + 2^b) x y z := by
    refine bern_congr n _ _ _ fun i hi => bern_congr m _ _ _ fun j hj =>
      bern_congr l _ _ _ fun k hk => ?_
    change (slot w n m l a q i j k : ℝ) = (coeffs ts i j k : ℝ) + 2^b
    exact_mod_cast (sub_eq_iff_eq_add.mp (he i j k hi hj hk))
  rw [hh, ← evalCoeffs]
  simp only [bern3, bern_add, bern_const, add_sub_cancel_right]

end LJCert

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
namespace LJCert

/- Equality at the root of a tree, including the offset subtraction. -/
lemma initialValues {w n m l b : ℕ} {W A T : List Term} (c : Bool)
    (hp : prepared w n m l b W A T = true) (x y z : ℝ) :
    let s := initial w n m l b W A T c
    s.value w n m l 0 x y z = evalTerms n m l W x y z ∧
    s.value w n m l 1 x y z = evalTerms n m l A x y z ∧
    s.value w n m l 2 x y z = evalTerms n m l T x y z := by
  intro s
  have he := initial_slot hp
  refine ⟨?_, ?_, ?_⟩
  · exact evalPlane x y z (fun i j k hi hj hk => (he i j k hi hj hk).1)
  · exact evalPlane x y z (fun i j k hi hj hk => (he i j k hi hj hk).2.1)
  · exact evalPlane x y z (fun i j k hi hj hk => (he i j k hi hj hk).2.2)

lemma initialGood {w n m l b th : ℕ} {W A T : List Term} {c : Bool}
    (hp : prepared w n m l b W A T = true)
    (hg : Good w n m l th (initial w n m l b W A T c))
    {x y z D J : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (ho : c = false → x ≤ y)
    (hd : 0 < D) (hd' : (th:ℝ) ≤ 1000000 * D)
    (hw : 0 < evalTerms n m l W x y z)
    (ha : evalTerms n m l A x y z = evalTerms n m l W x y z * D)
    (ht : evalTerms n m l T x y z = evalTerms n m l W x y z * J) :
    0 ≤ val D + J := by
  obtain ⟨e₀,e₁,e₂⟩ := initialValues c hp x y z
  refine hg x y z D J ⟨initial_bound hp, hx, hy, hz, by exact Nat.zero_lt_one,
    by exact Nat.zero_lt_one, ?_, Or.inl rfl, hd, hd', ?_, ?_, ?_⟩
  · cases c
    · simpa [initial] using ho rfl
    · simp [initial]
      linarith only [hx.2, hy.1]
  · exact hw.trans_eq e₀.symm
  · rw [e₁, e₀, ha]
  · rw [e₂, e₀, ht]

end LJCert

end LJ13Plus

namespace LJ13Plus.LJCert

open Finset

lemma uval_zplus (n : ℕ) (f g : ZVec) (x : ℝ) :
    uval n (zplus f g) x = uval n f x + uval n g x := uval_add n f g x

lemma uval_zscale (n : ℕ) (f : ZVec) (a : ℤ) (x : ℝ) :
    uval n (zscale a f) x = (a : ℝ) * uval n f x := uval_mul n f a x

lemma uval_ztot (n m : ℕ) (f : ℕ → ZVec) (x : ℝ) :
    uval n (ztot m f) x = ∑ j : Fin m, uval n (f j) x := uval_sum n m f x

lemma uval_zero (n : ℕ) (x : ℝ) : uval n (fun _ => 0) x = 0 := by
  simp [uval, ubern]

lemma uval_one (v : ZVec) (x : ℝ) :
    uval 1 v x = (v 0 : ℝ)*(1-x) + (v 1 : ℝ)*x := by
  simp [uval, ubern, sum_range_succ]

lemma bval_one (v : ZVec) (x : ℝ) :
    bval 1 v x = (v 0 : ℝ)*(1-x) + (v 1 : ℝ)*x := by
  simp [bval, bern, sum_range_succ]

lemma eval_angle (l : Fin 6) (z : ℝ) :
    uval 5 (zangle l) z = legVal (2*z-1) l := by
  fin_cases l <;> norm_num [uval, ubern, sum_range_succ, zangle, legVal] <;> ring

lemma eval_sideR (r : Row) (c : Bool) (x : ℝ) :
    uval 1 (sideR r c) x = 53000 * radR r c x := by
  cases c <;> norm_num [uval_one, sideR, radR] <;> ring

lemma eval_sideU (r : Row) (c : Bool) (x : ℝ) :
    uval (sideH c) (sideU r c) x = 53000 * radU r c x := by
  cases c
  · norm_num [sideH, uval_one, sideU, radU]
    ring
  · norm_num [sideH, uval, ubern, sideU, radU]

lemma eval_sideEta (r : Row) (c : Bool) (x : ℝ) :
    bval (sideN c) (sideEta r c) x = 1100000000000 * etaVal r c x := by
  cases c
  · norm_num [sideN, bval, sideEta, etaVal, bern_const]
  · norm_num [sideN, bval_one, sideEta, etaVal, radius, radR, radU]
    ring

lemma eval_sideF (r : Row) (c : Bool) (x : ℝ) (l : Fin 6) (k : Fin 7) :
    bval (sideN c) (sideF r c l k) x = 100000000000 * fVal r c x l k := by
  unfold fVal
  ring

lemma eval_sideG (r : Row) (c : Bool) (x : ℝ) :
    bval (sideN c) (sideG r c) x = 100000000000 * gVal r c x := by
  unfold gVal
  ring

lemma sideM_add (c : Bool) :
    sideM c = sideN c + sideN c + (sideH c + sideH c) := by
  cases c <;> rfl

lemma sideM_mem (c : Bool) : sideM c = 2 ∨ sideM c = 12 := by
  cases c <;> decide

noncomputable def outerW (r : Row) (c : Bool) (x : ℝ) : ℝ :=
  (53000 * radU r c x)^2

lemma eval_frame (r : Row) (c : Bool) (v : ZVec) (x : ℝ) :
    uval (sideM c) (zframe r c v) x =
    uval (sideN c + sideN c) v x * outerW r c x := by
  rw [sideM_add, zframe, uval_zmul, uval_zmul, eval_sideU, outerW, pow_two]

lemma eval_sideW2 (r : Row) (c : Bool) (x : ℝ) :
    uval (sideM c) (sideW2 r c) x = outerW r c x := by
  rw [sideW2, eval_frame, uval_zbin, one_mul]

lemma eval_sideR2 (r : Row) (c : Bool) (x : ℝ) (hx : 0 < radU r c x) :
    uval (sideM c) (sideR2 r c) x = radius r c x ^ 2 * outerW r c x := by
  have h : 2 ≤ sideM c := by cases c <;> decide
  rw [sideR2, uval_zlift _ _ _ _ h, uval_zmul 1 1, eval_sideR, radius, outerW]
  field_simp

lemma eval_sideRU (r : Row) (c : Bool) (x : ℝ) (hx : 0 < radU r c x) :
    uval (sideM c) (sideRU r c) x = radius r c x * outerW r c x := by
  have h : 1 + sideH c ≤ sideM c := by cases c <;> decide
  rw [sideRU, uval_zlift _ _ _ _ h, uval_zmul, eval_sideR, eval_sideU, radius, outerW]
  field_simp

lemma eval_sideLift (r : Row) (c : Bool) (v : ZVec) (x : ℝ) :
    uval (sideM c) (sideLift r c v) x = bval (sideN c) v x * outerW r c x := by
  rw [sideLift, eval_frame, uval_zlift _ _ _ _ (Nat.le_add_right _ _), uval_zweight]

lemma eval_sideAlpha (r : Row) (c : Bool) (x : ℝ) :
    uval (sideM c) (sideAlpha r c) x =
    100000000000 * aVal r c x * outerW r c x := by
  cases c
  · change uval (sideM false) (zframe r false (zlift 9 10 (zweight 9 r.alpha))) x = _
    rw [eval_frame, show sideN false + sideN false = 10 by rfl,
      uval_zlift _ _ _ _ (by decide), uval_zweight]
    change _ = 100000000000 * (bval 9 r.alpha x / 100000000000) * outerW r false x
    ring
  · simp [sideAlpha, uval_zero, aVal]

lemma eval_sideProd (c : Bool) (v w : ZVec) (x : ℝ) :
    uval (sideN c + sideN c) (sideProd c v w) x =
      bval (sideN c) v x * bval (sideN c) w x := by
  rw [sideProd, uval_zmul, uval_zweight, uval_zweight]

end LJ13Plus.LJCert

namespace LJ13Plus.LJCert

open Finset

lemma legVal_one (l : Fin 6) : legVal 1 l = 1 := by
  fin_cases l <;> norm_num [legVal]

lemma eval_sideDiag (r : Row) (c : Bool) (x : ℝ) :
    uval (sideM c) (sideDiag r c) x =
    110000000000000000000000 * pVal r c c x x 1 * outerW r c x := by
  rw [sideDiag, eval_frame, uval_zplus, uval_zscale, uval_zscale,
    uval_ztot, eval_sideProd, eval_sideEta, eval_sideG]
  have hs (v : ℝ) : 100000000000*v*(100000000000*v) =
      10000000000000000000000*(v*v) := by ring
  simp only [uval_ztot, eval_sideProd, eval_sideF, hs, ← mul_sum, pVal,
    legVal_one, mul_one, Int.cast_ofNat]
  ring

noncomputable def scaleGram (c : Bool) : ℝ :=
  (zunit (sideM c) : ℝ) * 27720 * 10

lemma scaleGram_pos (c : Bool) : 0 < scaleGram c := by
  cases c <;> norm_num [scaleGram, sideM, zunit]

lemma eval_mkGram (c : Bool) (a : ℤ) (v w : ZVec) (l : Fin 6) (x y z : ℝ) :
    evalTerm (sideM c) 12 5 (mkGram c a v w l) x y z =
    scaleGram c * (a : ℝ) * uval (sideM c) v x * uval 12 w y * legVal (2*z-1) l := by
  change (a : ℝ) * bval (sideM c) (znorm (sideM c) v) x *
      bval 12 (znorm 12 w) y * bval 5 (znorm 5 (zangle l)) z = _
  rw [bval_znorm _ _ _ ((sideM_mem c).imp_right Or.inr),
    bval_znorm _ _ _ (Or.inr (Or.inr rfl)),
    bval_znorm _ _ _ (Or.inr (Or.inl rfl)), eval_angle]
  rw [show zunit 12 = 27720 by rfl, show zunit 5 = 10 by rfl]
  unfold scaleGram
  push_cast
  ring

end LJ13Plus.LJCert

namespace LJ13Plus.LJCert

open Finset

lemma eval_mkGram0 (c : Bool) (a : ℤ) (v w : ZVec) (x y z : ℝ) :
    evalTerm (sideM c) 12 5 (mkGram c a v w 0) x y z =
    scaleGram c * (a : ℝ) * uval (sideM c) v x * uval (sideM false) w y := by
  have h := eval_mkGram c a v w 0 x y z
  rw [show legVal (2*z-1) 0 = 1 by rfl, mul_one] at h
  exact h

lemma eval_mkGram1 (c : Bool) (a : ℤ) (v w : ZVec) (x y z : ℝ) :
    evalTerm (sideM c) 12 5 (mkGram c a v w 1) x y z =
    scaleGram c * (a : ℝ) * uval (sideM c) v x * uval (sideM false) w y * (2*z-1) := by
  exact eval_mkGram c a v w 1 x y z

lemma evalTerms_nil (n m l : ℕ) (x y z : ℝ) : evalTerms n m l [] x y z = 0 := rfl

lemma evalTerms_cons (n m l : ℕ) (t : Term) (ts : List Term) (x y z : ℝ) :
    evalTerms n m l (t :: ts) x y z =
    evalTerm n m l t x y z + evalTerms n m l ts x y z := by
  simp only [evalTerms, List.map_cons, List.sum_cons]

lemma evalTerms_append (n m l : ℕ) (ts us : List Term) (x y z : ℝ) :
    evalTerms n m l (ts ++ us) x y z =
    evalTerms n m l ts x y z + evalTerms n m l us x y z := by
  simp only [evalTerms, List.map_append, List.sum_append]

lemma evalTerms_map_range (n m l d : ℕ) (f : ℕ → Term) (x y z : ℝ) :
    evalTerms n m l ((List.range d).map f) x y z =
      ∑ i ∈ range d, evalTerm n m l (f i) x y z := by
  induction d with
  | zero => simp [evalTerms_nil]
  | succ d ih =>
    rw [List.range_succ, List.map_append, evalTerms_append, ih, sum_range_succ]
    simp only [List.map_cons, List.map_nil, evalTerms_cons, evalTerms_nil, add_zero]

lemma evalTerms_flat_range (n m l d : ℕ) (f : ℕ → List Term) (x y z : ℝ) :
    evalTerms n m l ((List.range d).flatMap f) x y z =
      ∑ i ∈ range d, evalTerms n m l (f i) x y z := by
  induction d with
  | zero => simp [evalTerms_nil]
  | succ d ih =>
    rw [List.range_succ, List.flatMap_append, evalTerms_append, ih, sum_range_succ]
    simp

noncomputable def polyW (r : Row) (c : Bool) (x y : ℝ) : ℝ :=
  scaleGram c * 222427920000000000000000000000 * outerW r c x * outerW r false y

lemma rootW_eval (r : Row) (c : Bool) (x y z : ℝ) :
    evalTerms (sideM c) 12 5 (rootW r c) x y z = polyW r c x y := by
  simp only [rootW, evalTerms_cons, evalTerms_nil, add_zero, eval_mkGram0, eval_sideW2,
    Int.cast_ofNat, polyW]

lemma rootW_pos (r : Row) (c : Bool) (x y z : ℝ)
    (hx : 0 < radU r c x) (hy : 0 < radU r false y) :
    0 < evalTerms (sideM c) 12 5 (rootW r c) x y z := by
  rw [rootW_eval]
  unfold polyW outerW
  have h := scaleGram_pos c
  positivity

lemma rootA_eval (r : Row) (c : Bool) (x y z : ℝ)
    (hx : 0 < radU r c x) (hy : 0 < radU r false y) :
    evalTerms (sideM c) 12 5 (rootA r c) x y z =
      evalTerms (sideM c) 12 5 (rootW r c) x y z * dVal r c x y z := by
  rw [rootW_eval]
  simp only [rootA, evalTerms_cons, evalTerms_nil, eval_mkGram0, eval_mkGram1,
    eval_sideW2, eval_sideR2 r c x hx, eval_sideR2 r false y hy,
    eval_sideRU r c x hx, eval_sideRU r false y hy, Int.cast_neg, Int.cast_ofNat]
  unfold polyW dVal
  ring

lemma eval_gramProduct (r : Row) (c : Bool) (x y z : ℝ) (l : Fin 6) (k : Fin 7) :
    evalTerm (sideM c) 12 5 (gramProduct r c l k) x y z =
    -(polyW r c x y) * (fVal r c x l k * fVal r false y l k * legVal (2*z-1) l) := by
  rw [gramProduct, eval_mkGram c _ _ _ l]
  rw [show (12 : ℕ) = sideM false by rfl, eval_sideLift, eval_sideLift, eval_sideF, eval_sideF]
  unfold polyW
  push_cast
  ring

lemma eval_gramProducts (r : Row) (c : Bool) (x y z : ℝ) :
    evalTerms (sideM c) 12 5 (gramProducts r c) x y z =
    -(polyW r c x y) *
    ∑ l : Fin 6, (∑ k : Fin 7, fVal r c x l k * fVal r false y l k) * legVal (2*z-1) l := by
  rw [gramProducts, evalTerms_flat_range, Finset.sum_range, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [evalTerms_map_range, Finset.sum_range, sum_mul, mul_sum]
  exact sum_congr rfl fun k _ => eval_gramProduct r c x y z l k

end LJ13Plus.LJCert

namespace LJ13Plus.LJCert

open Finset

lemma gramConst_eval (r : Row) (far : Bool) :
    (gramConst r far : ℝ) = 222427920000000000000000000000 *
      ((287282/6481 - 78/10000000)/78 - priceVal r * ((if far then 1 else 0) - 1/78)) := by
  cases far <;> norm_num [gramConst, priceVal] <;> ring

lemma gramWeight_eval (c : Bool) :
    ((if c then -2038922600000000000 else 185356600000000000 : ℤ) : ℝ) =
    185356600000000000 * (if c then -11 else 1) := by
  cases c <;> norm_num

set_option maxHeartbeats 750000 in
lemma rootT_eval (r : Row) (c far : Bool) (x y z : ℝ) :
    evalTerms (sideM c) 12 5 (rootT r c far) x y z =
      evalTerms (sideM c) 12 5 (rootW r c) x y z * jVal r c far x y z := by
  rw [rootW_eval, jVal]
  simp only [rootT, evalTerms_cons, eval_mkGram0, eval_mkGram1,
    eval_sideW2, eval_sideDiag, eval_sideAlpha, eval_sideLift, eval_sideEta, eval_sideG,
    gramConst_eval, gramWeight_eval, Int.cast_neg, Int.cast_ofNat, eval_gramProducts]
  unfold polyW pVal
  ring

end LJ13Plus.LJCert

namespace LJ13Plus.LJCert

open Finset

def CertifiedCase (r : Row) (c far : Bool) : Prop :=
  ∀ x y z : ℝ, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
    z ∈ Set.Icc (0:ℝ) 1 → (c = false → x ≤ y) →
    (if far then (1154415:ℝ)/1000000 else 79/100) ≤ dVal r c x y z →
    0 ≤ val (dVal r c x y z) + jVal r c far x y z

end LJ13Plus.LJCert

namespace LJ13Plus.LJCert

open Finset

/- Inverse projective coordinates for the ordinary radii, and the
   affine inverse on the short interval containing the central radius. -/
noncomputable def coord (r : Row) (c : Bool) (u : ℝ) : ℝ :=
  if c then (u-(r.a:ℝ)/1000) / ((r.b:ℝ)/1000 - (r.a:ℝ)/1000)
  else (u-(r.r0:ℝ)/1000) /
    ((u-(r.r0:ℝ)/1000) + (13-u)*(((r.r0:ℝ)+250)/13250))

def Mapped (r : Row) (c : Bool) (u : ℝ) : Prop :=
  coord r c u ∈ Set.Icc (0:ℝ) 1 ∧ radius r c (coord r c u) = u ∧
    etaVal r c (coord r c u) = u / max (11/25) u

lemma radU_pos (r : Row) (c : Bool) (x : ℝ) (hr : 0 ≤ r.r0)
    (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 < radU r c x := by
  have hr' : 0 ≤ (r.r0 : ℝ) := by exact_mod_cast hr
  cases c
  · simp only [radU, Bool.false_eq_true, ↓reduceIte]
    rcases hx.2.eq_or_lt with rfl | h
    · simp
      positivity
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h)
        (mul_nonneg (by positivity) hx.1)
  · simp [radU]

lemma Mapped.shell {r : Row} {u : ℝ} (h0 : 440 ≤ r.r0) (h1 : r.r0 < 13000)
    (hu : (r.r0:ℝ)/1000 ≤ u) (hu' : u ≤ 13) : Mapped r false u := by
  have h0' : (440:ℝ) ≤ r.r0 := by exact_mod_cast h0
  have h1' : (r.r0:ℝ) < 13000 := by exact_mod_cast h1
  have hη : 11/25 ≤ u := by linarith
  have hk : 0 < ((r.r0:ℝ)+250)/13250 := by linarith
  have hd : 0 < (u-(r.r0:ℝ)/1000) + (13-u)*(((r.r0:ℝ)+250)/13250) := by
    rcases hu.eq_or_lt with he | h
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu) (mul_pos (by linarith) hk)
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h)
        (mul_nonneg (sub_nonneg.mpr hu') hk.le)
  have hx : coord r false u ∈ Set.Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr hu) hd.le, (div_le_one hd).mpr
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu') hk.le))⟩
  refine ⟨hx, ?_, ?_⟩
  · rw [radius, div_eq_iff (radU_pos r false _ (by omega) hx).ne']
    have eq : coord r false u *
        ((u-(r.r0:ℝ)/1000) + (13-u)*(((r.r0:ℝ)+250)/13250)) =
        u-(r.r0:ℝ)/1000 := div_mul_cancel₀ _ hd.ne'
    simp only [radR, radU, Bool.false_eq_true, ↓reduceIte]
    linear_combination eq
  · simp only [etaVal, Bool.false_eq_true, ↓reduceIte, max_eq_right hη,
      div_self (show u ≠ 0 by linarith)]

lemma Mapped.central {r : Row} {a : ℝ} (hab : r.a < r.b)
    (ha : (r.a:ℝ)/1000 ≤ a) (hb : a ≤ (r.b:ℝ)/1000) (hh : a ≤ 11/25) :
    Mapped r true a := by
  have hab' : (r.a:ℝ) < r.b := by exact_mod_cast hab
  have hd : 0 < (r.b:ℝ)/1000 - (r.a:ℝ)/1000 := by linarith
  have hx : coord r true a ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ha) hd.le, (div_le_one hd).mpr (sub_le_sub hb le_rfl)⟩
  have hr : radius r true (coord r true a) = a := by
    have eq : coord r true a * ((r.b:ℝ)/1000 - (r.a:ℝ)/1000) =
        a-(r.a:ℝ)/1000 := div_mul_cancel₀ _ hd.ne'
    simp only [radius, radU, radR, ↓reduceIte, div_one]
    linear_combination eq
  exact ⟨hx, hr, by simp [etaVal, hr, max_eq_left hh]⟩

end LJ13Plus.LJCert

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
namespace LJCert

def threshold (far : Bool) : ℕ := if far then 1154415 else 790000

def goodData (r : Row) (c far : Bool) (w b : ℕ) : Bool :=
  prepared w (sideM c) 12 5 b (rootW r c) (rootA r c) (rootT r c far)

def top (r : Row) (c far : Bool) (w b : ℕ) : Cell :=
  initial w (sideM c) 12 5 b (rootW r c) (rootA r c) (rootT r c far) c

/-- A checked tree yields a lower support on a three-dimensional box.
    The angular coordinate z parametrizes cosine by t = 2z - 1. -/
lemma useTree {r : Row} {c far : Bool} {w b : ℕ} (hr : 0 ≤ r.r0)
    (hp : goodData r c far w b = true)
    (hg : Good w (sideM c) 12 5 (threshold far) (top r c far w b)) :
    CertifiedCase r c far := by
  intro x y z hx hy hz ho hD
  have hu := radU_pos r c x hr hx
  have hv := radU_pos r false y hr hy
  refine initialGood hp hg hx hy hz ho ?_ ?_ (rootW_pos r c x y z hu hv)
    (rootA_eval r c x y z hu hv) (rootT_eval r c far x y z)
  · exact lt_of_lt_of_le (by split <;> norm_num) hD
  · cases far <;> norm_num [threshold] at hD ⊢ <;> linarith only [hD]

end LJCert

end LJ13Plus

namespace LJ13Plus.LJCert

open Finset

open BernsteinPack

/- Each row stores normalized signed Bernstein control digits.
   The packed image is compared with the defining arithmetic once. -/
structure FastSide where
  body : ℕ
  diag : ℕ

def fastSpread (stride count bits p : ℕ) : ℤ :=
  (((p * copies (stride-bits) count 1) &&& copies stride count (mask bits) : ℕ) : ℤ)
    - ((copies stride count (1 <<< (bits-1)) : ℕ) : ℤ)

def fastLine (stride count : ℕ) (side : FastSide) (index : ℕ) : ℤ :=
  if index == 42 then fastSpread stride count 132 side.diag
  else fastSpread stride count 88
    ((side.body >>> (88*count*index)) % (1 <<< (88*count)))

def fastDot (x y : ℕ → ℤ) (l : ℕ) : ℤ :=
  let i := 6*l
  x i*y i + x (i+1)*y (i+1) + x (i+2)*y (i+2) + x (i+3)*y (i+3) +
    x (i+4)*y (i+4) + x (i+5)*y (i+5)

def fastT (r : Row) (c far : Bool) (x y z : ℕ → ℤ) : ℤ :=
  let h := (gramConst r far * x 38 * y 38 - 84253*(x 42*y 38 + x 38*y 42) +
    185356600000000000 * x 41 * y 38 +
    (if c then -2038922600000000000 else 185356600000000000) * x 38 * y 41) * z 0
  let m := 2022072 * (x 37*y 36 + x 36*y 37) * z 1
  let f := fastDot x y 0 * z 0 + fastDot x y 1 * z 1 +
    fastDot x y 2 * z 2 + fastDot x y 3 * z 3 +
    fastDot x y 4 * z 4 + fastDot x y 5 * z 5
  h - m - 22242792 * f

def fastData (w b : ℕ) (r : Row) (c far : Bool) (sx sy : FastSide) : ℕ :=
  let nx := sideM c + 1
  let N := nx*13*6
  let x := fastLine (w*78) nx sx
  let y := fastLine (w*6) 13 sy
  let z := fun j => encodeLine w (znorm 5 (zangle j)) 6
  let W := 222427920000000000000000000000 * x 38 * y 38 * z 0
  let A := 222427920000000000000000000000 *
    ((x 39*y 38 + x 38*y 39)*z 0 - 2*x 40*y 40*z 1)
  let T := fastT r c far x y z
  let off : ℤ := copies w N (1 <<< b)
  let u := bitVal (w*N)
  ((W+off) + u*((A+off) + u*(T+off))).toNat

def fastInitial (w b : ℕ) (r : Row) (c far : Bool) (sx sy : FastSide) : Cell :=
  ⟨fastData w b r c far sx sy, b, 0, if c then 1 else 0, 1, 1⟩

lemma fastInitial_eq (w b : ℕ) (r : Row) (c far : Bool) (sx sy : FastSide)
    (h : initialData w (sideM c) 12 5 b (rootW r c) (rootA r c) (rootT r c far) =
      fastData w b r c far sx sy) :
    initial w (sideM c) 12 5 b (rootW r c) (rootA r c) (rootT r c far) c =
      fastInitial w b r c far sx sy := by
  unfold initial fastInitial
  rw [h]

end LJ13Plus.LJCert

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
namespace LJCert

def fastReady (w b : ℕ) (r : Row) (c far : Bool) (sx sy : FastSide) : Bool :=
  goodData r c far w b &&
  (initialData w (sideM c) 12 5 b (rootW r c) (rootA r c) (rootT r c far) ==
    fastData w b r c far sx sy)

/-- The repeated evaluations use precomputed values. Check their exact
    equality to the defining tensor arithmetic once per tree. -/
lemma useFast (w b : ℕ) (r : Row) (c far : Bool) (sx sy : FastSide)
    (hr : 0 ≤ r.r0) (hp : fastReady w b r c far sx sy = true)
    (hg : Good w (sideM c) 12 5 (threshold far) (fastInitial w b r c far sx sy)) :
    CertifiedCase r c far := by
  simp only [fastReady, Bool.and_eq_true, beq_iff_eq] at hp
  apply useTree hr hp.1
  unfold top
  rw [fastInitial_eq w b r c far sx sy hp.2]
  exact hg

end LJCert

end LJ13Plus

namespace LJ13Plus.LJCert

open Finset

/- The shell certificates are evaluated only on the ordered half of
   the square. Both the numerator and the correction are symmetric. -/
lemma pVal_symm (r : Row) (c d : Bool) (x y t : ℝ) :
    pVal r c d x y t = pVal r d c y x t := by
  unfold pVal
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    congr 1
    exact sum_congr rfl fun j _ => mul_comm _ _
  · ring

lemma CertifiedCase.whole {r : Row} {c far : Bool} (h : CertifiedCase r c far)
    (x y z : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hd : (if far then (1154415:ℝ)/1000000 else 79/100) ≤ dVal r c x y z) :
    0 ≤ val (dVal r c x y z) + jVal r c far x y z := by
  cases c
  · rcases le_total x y with hxy | hyx
    · exact h x y z hx hy hz (fun _ => hxy) hd
    have hd' : dVal r false x y z = dVal r false y x z := by unfold dVal; ring
    have hj' : jVal r false far x y z = jVal r false far y x z := by
      unfold jVal
      rw [pVal_symm r false false x y (2*z-1)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    rw [hd'] at hd
    rw [hd', hj']
    exact h y x z hy hx hz (fun _ => hyx) hd
  · exact h x y z hx hy hz (by simp) hd

noncomputable def mark (a u : ℝ) : Bool := decide (u = a)

noncomputable def rowF (r : Row) (a : ℝ) (i : Fin 6) (k : Fin 7) (u : ℝ) : ℝ :=
  fVal r (mark a u) (coord r (mark a u) u) i k

noncomputable def rowG (r : Row) (a u : ℝ) : ℝ :=
  gVal r (mark a u) (coord r (mark a u) u)

noncomputable def rowA (r : Row) (a u : ℝ) : ℝ :=
  aVal r (mark a u) (coord r (mark a u) u)

noncomputable def rowB (a u : ℝ) : ℝ := (if u = a then 1 else 0) - 1/12

noncomputable def rowP (r : Row) (a u v t : ℝ) : ℝ :=
  (∑ i : Fin 6, (∑ k : Fin 7, rowF r a i k u * rowF r a i k v) * legVal t i) +
    (u / max (11/25) u * rowG r a v + rowG r a u * (v / max (11/25) v)) * t

noncomputable def rowS (r : Row) (a u v t : ℝ) : ℝ :=
  rowP r a u v t + (rowP r a u u 1 + rowP r a v v 1)/24

noncomputable def rowD (u v t : ℝ) : ℝ := u^2 + v^2 - 2*u*v*t

noncomputable def rowQ (r : Row) (a u v t : ℝ) : ℝ :=
  rowB a v * rowA r a u + rowB a u * rowA r a v +
    priceVal r * ((if (u = a ∨ v = a) ∧ 20/13 ≤ rowD u v t ^ 3 then 1 else 0) - 1/78)

lemma rowP_eval {r : Row} {a u v : ℝ} (t : ℝ)
    (hu : Mapped r (mark a u) u) (hv : Mapped r (mark a v) v) :
    rowP r a u v t =
      pVal r (mark a u) (mark a v) (coord r (mark a u) u) (coord r (mark a v) v) t := by
  unfold rowP pVal
  rw [hu.2.2, hv.2.2]
  rfl

lemma rowD_symm (u v t : ℝ) : rowD u v t = rowD v u t := by unfold rowD; ring

lemma rowQ_symm (r : Row) (a u v t : ℝ) : rowQ r a u v t = rowQ r a v u t := by
  unfold rowQ
  rw [rowD_symm u v t, add_comm (rowB a v * rowA r a u)]
  simp only [or_comm]

lemma rowS_symm {r : Row} {a u v : ℝ} (t : ℝ)
    (hu : Mapped r (mark a u) u) (hv : Mapped r (mark a v) v) :
    rowS r a u v t = rowS r a v u t := by
  unfold rowS
  rw [rowP_eval t hu hv, rowP_eval t hv hu, pVal_symm,
    add_comm (rowP r a u u 1)]

lemma far_cut {D : ℝ} (h : 20/13 ≤ D^3) : (1154415:ℝ)/1000000 ≤ D := by
  by_contra! hh
  have hh' : D^3 < ((1154415:ℝ)/1000000)^3 :=
    Odd.strictMono_pow (show Odd 3 by decide) hh
  linarith

/- The second endpoint is ordinary. The threshold for a central far
   pair was rounded down, hence its certificate applies at equality. -/
set_option maxHeartbeats 650000 in
lemma row_pair {r : Row} {a u v t : ℝ}
    (hu : Mapped r (mark a u) u) (hv : Mapped r (mark a v) v)
    (hs : CertifiedCase r false false)
    (hc : u = a → CertifiedCase r true false ∧ CertifiedCase r true true)
    (hv' : v ≠ a) (ht : -1 ≤ t) (ht' : t ≤ 1) (hd : 79/100 ≤ rowD u v t) :
    rowS r a u v t + rowQ r a u v t ≤ val (rowD u v t) + (287282/6481 - 78/10000000)/78 := by
  let far := decide ((u = a ∨ v = a) ∧ 20/13 ≤ rowD u v t ^ 3)
  have hf : CertifiedCase r (mark a u) far := by
    by_cases he : u = a
    · rw [show mark a u = true by simp [mark, he]]
      cases far
      · exact (hc he).1
      · exact (hc he).2
    · simpa only [mark, far, he, hv', or_self, false_and, decide_false] using hs
  have cut : (if far then (1154415:ℝ)/1000000 else 79/100) ≤ rowD u v t := by
    split
    · rename_i h
      exact far_cut (of_decide_eq_true h).2
    · exact hd
  let z := (t+1)/2
  have hz : z ∈ Set.Icc (0:ℝ) 1 := by dsimp [z]; constructor <;> linarith
  have hzt : 2*z-1 = t := by dsimp [z]; ring
  have hm : mark a v = false := by simp [mark, hv']
  have hv0 : Mapped r false v := hm ▸ hv
  have hD : dVal r (mark a u) (coord r (mark a u) u) (coord r false v) z = rowD u v t := by
    unfold dVal rowD
    rw [hu.2.1, hv0.2.1, hzt]
  have h := hf.whole _ _ z hu.1 hv0.1 hz (hD.symm ▸ cut)
  rw [hD, jVal, hzt] at h
  have hβ : rowB a v * rowA r a u + rowB a u * rowA r a v =
      -(rowA r a u + (if mark a u then -11 else 1) * rowA r a v)/12 := by
    by_cases he : u = a <;> simp only [rowB, mark, he, hv', decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte] <;> ring
  have he : (if far then 1 else 0 : ℝ) =
      (if (u = a ∨ v = a) ∧ 20/13 ≤ rowD u v t ^ 3 then 1 else 0) := by simp [far]
  rw [he] at h
  rw [rowS, rowQ, hβ, rowP_eval t hu hv, rowP_eval 1 hu hu, rowP_eval 1 hv hv]
  unfold rowA
  rw [hm]
  linarith only [h]

end LJ13Plus.LJCert

namespace LJ13Plus.LJCert

open Finset

lemma h1_of_cases (h : ∃ r : Row, r.r0 = 440 ∧ r.price = 0 ∧
    (∀ i ≤ 9, r.alpha i = 0) ∧ CertifiedCase r false false) : H1 := by
  obtain ⟨r, h0, hp, ha, hs⟩ := h
  -- A negative sentinel makes every site ordinary.
  refine ⟨rowF r (-1), rowG r (-1), ?_⟩
  intro η p u v t hu hu' hv hv' ht ht' D hd
  have hm (w : ℝ) (hw : 11/25 ≤ w) (hw' : w ≤ 13) : Mapped r (mark (-1) w) w := by
    rw [show mark (-1) w = false by simp [mark, show w ≠ -1 by linarith]]
    exact Mapped.shell (by omega) (by omega) (by rw [h0]; norm_num; linarith) hw'
  have hz (w : ℝ) : rowA r (-1) w = 0 := by
    have hb (x : ℝ) : bval 9 r.alpha x = 0 :=
      (bern_congr 9 (fun i => (r.alpha i : ℝ)) (fun _ => 0) x
        fun i hi => by simp [ha i hi]).trans (bern_const 9 0 x)
    simp [rowA, aVal, hb]
  have hq : rowQ r (-1) u v t = 0 := by simp [rowQ, priceVal, hp, hz]
  have h' := row_pair (hm u hu hu') (hm v hv hv') hs
    (by intro he; linarith only [he, hu]) (by linarith only [hv]) ht ht' hd
  rw [hq, add_zero] at h'
  exact h'

set_option maxHeartbeats 650000 in
lemma h2_of_cases (h : ∀ a : ℝ, 0 ≤ a → a ≤ 11/25 → ∃ r : Row,
    0 ≤ r.price ∧ 440 < r.r0 ∧ r.r0 ≤ 888-r.b ∧ 0 ≤ r.a ∧
    r.a < r.b ∧ r.b ≤ 440 ∧ (r.a:ℝ)/1000 ≤ a ∧ a ≤ (r.b:ℝ)/1000 ∧
    CertifiedCase r false false ∧ CertifiedCase r true false ∧ CertifiedCase r true true) :
    H2 := by
  intro a ha ha'
  obtain ⟨r, hp, h0, h1, ha0, hab, hb, hl, hr, hs, hc⟩ := h a ha ha'
  have hprice : 0 ≤ priceVal r :=
    div_nonneg (by exact_mod_cast hp) (by norm_num)
  refine ⟨rowF r a, rowG r a, rowA r a, priceVal r, hprice,
    by simp [rowA, aVal, mark], ?_⟩
  intro η p β u v t hu hu' hv hv' hn ht ht' D hd
  have hm (w : ℝ) (hw : w = a ∨ 111/125-a ≤ w) (hw' : w ≤ 13) :
      Mapped r (mark a w) w := by
    by_cases he : w = a
    · subst w
      rw [show mark a a = true by simp [mark]]
      exact Mapped.central hab hl hr ha'
    · rw [show mark a w = false by simp [mark, he]]
      have h1' : (r.r0:ℝ) ≤ 888-r.b := by exact_mod_cast h1
      exact Mapped.shell h0.le (by omega) (by linarith only [h1', hr, hw.resolve_left he]) hw'
  have hmu := hm u hu hu'
  have hmv := hm v hv hv'
  change rowS r a u v t + rowQ r a u v t ≤ val (rowD u v t) + (287282/6481 - 78/10000000)/78
  rcases hn with hnu | hnv
  · rw [rowS_symm t hmu hmv, rowQ_symm r a u v t, rowD_symm u v t]
    exact row_pair hmv hmu hs (fun _ => hc) hnu ht ht' (by rw [rowD_symm]; exact hd)
  · exact row_pair hmu hmv hs (fun _ => hc) hnv ht ht' hd

end LJ13Plus.LJCert

namespace LJ13Plus.LJCert

/- Each factor entry is an integer stored with a bias of 2^47.
   All entries are evaluated at the common scale 10^11. -/
def readEntry (v i : ℕ) : ℤ :=
  (((v >>> (48*i)) % 281474976710656 : ℕ) : ℤ) - 140737488355328

def row0 : Row :=
  ⟨0, 440, 440, 0,
    fun l k j => readEntry 0x8000000000008000000000008000000000008000000000008000000000008000000000008000039725427fffee0c45b6800023e774947fffdc188b6c800011f3ba4a7ffffc68dabe8000048630fb7ffff480bbf5800000bf2660800015803b557fffea20317b800006997fe0800002b8fc1f7ffffd039d80800002e44a247fffee039759800019a090447ffff5baf49f80000faafeba80000b0767787fffe6b90b767fffccf9ab4e8000376cef817ffffa2df3897fff7aa437d77fffcff5a6cd7fff5f3da6ca800a28e401f17ff5e3876342800149bd155e800144f0959a8003feb4d2868009641bf9a28014c12b2a977ff503f1fd177ffec0e8f6c88000000000008000000000008000000000008000000000008000000000008000000000008000046f6db27fffe9d2db8780002c5a48f27fffd3a5b70e8000162d24797ffffb90924e8000034e5ed37ffff938dc797ffffa0cd9dd8000197493547fffe984ffbe8000067257c5800004b253007ffff93252fa7ffff9db91aa80000c481b2b7ffffd9829c67ffffe5f836b7ffff8bb901480002cb307488000343045d87fff32df67c580006f3a716b80000447499c80010a611a517ffd23b116d77ff0e398bedc8026097d58f37febb787ff0e7fff2d4fb7fb8001be83bd6a7fec6280cb22801d550ce0ea8026b1a3c65e7ff515624f4f8002f584fc418000000000008000000000008000000000008000000000008000000000008000000000008000046450c37fffea0a6c3080002beb27a07fffd414d860800015f593d07ffffb9baf3d80000378f0167ffff6009ff3800005441f598000097681687ffff3e76eec800003e4604a80000a6b17d08000139490857fff8a4e6f4a8000836a60e27fffd7d6373a7ffffc71504680000784797e7ffff83679c47fffffd0258a7fffffe90e127ffffa4d2cb88000063eac698004c9ffc6637ff8d89a4b0c80471bd02eea7fa35b0843aa8017c8ef491180001d9e32eb80065887dd707fef987843468004dd25775c804093335aef800419feb3be800c87fab61e8000000000008000000000008000000000008000000000008000000000008000000000008000044c33a17fffea82fddc80002afa04487fffd505fbb88000157d02247ffffbb3cc5f8000052c9f6c7ffff8af94457fffe98374b780003b99ee087fffcfa4579c80000d6211f47fffffa72e5c7fffe0303bbd8000bdeaff617ffe8895cbd58001360e93727fffa399373f8000001d1e337fffc8f4e0cd800171949a8f7ffd15783ace80025beca0847fff53f48b1e7fffea383be67ffdd2868893801716a75b087fce820166828028aef6d12c7ff3fba1a8d07fff565a626a800deb28309f7fae85d0ec2e806adaba1f10801a0d5e1866801cb5eddc738000000000008000000000008000000000008000000000008000000000008000000000008000000000008000000000008000000000008000000000008000000000008000000000008000048fb3637fffe9317f0f80002d9d01e37fffd262fe1d800016ce80f17ffffb704c9d8000044082117ffff4bd118780000286a5358000117892877fffed441ade800005bf19cd8001b2491ec37fff92247d817ff64c2f7888800eb7bb71cb7ff8e7fb23048000cfac5667800036d576d38002744b1c9a8022ad27fa5a7fb2e359738480274e7d6564800075e099518014f5e393097fe767de54cb80660a81b49f7fe1d44d96c67fd9d2879e0b7fe1f0e72ebb8000000000008000000000008000000000008000000000008000000000008000000000008000033852937fffefe663238000203339ba7fffdfccc646800010199cdd7ffffcc7ad6d8000034491607ffff3e3d85a80000fc2f0d37ffff8b26da47fffff6c19f2800000f61ddc800003a591b37ffff902b4dd800004a92be87ffff77c8e1d80000cc4b41d7ffffa6d4b4f800002815c347ffffa97d642800006a585b9800009ff40307fffe12ac86b800011173f377fff1f0fcb1c8019ab2e24e97fd61e782953801b4e3549e5800da6aeb7ba7fe82265e5097ff960c67780801f6144da647fcebae91c117ff94b005e0d801f0570a1d7801fb3814f31 ((7*l+k)*6+j),
    fun l k j => readEntry 0x800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000 ((7*l+k)*2+j),
    readEntry 0x7fef4b84fd688012b749b0ee7faaedb2405280228609707c8021f4bd3d80801b336108a2,
    readEntry 0x800000000000800000000000,
    readEntry 0x800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000⟩

def row1 : Row :=
  ⟨0, 160, 728, 16606897815,
    fun l k j => readEntry 0x80000000000080000000000080000000000080000000000080000000000080000000000080000ad597817fffc9d40a7980006c57eb0d7fff93a814f38000362bf5877ffff52a687f8000707a59447ffe4aca7c448002700e924f7ffe8a4de2dc80003daad3fd80000cb3e1528000336fec6280003577801a7ffe8ddc32aa8001133f2b95800058df72877fff9d1dc2be80002f6b7b728000831b03987ffea8a9d53a800135a35b2a7ffea13652658000cdf5fe2d80007c5cfe9c800d51f86e317ff6747d4d617ffd4e4565b47ffe29322635800045b5b9e87ffebd19e1818004c51bc1417ff032e7408e801c9c4d11e3800b810172007ff785b408898000000000008000000000008000000000008000000000008000000000008000000000008000154839c87fff9596df168000d4d241d47fff2b2dbe2c80006a6920ea7fffeab7c63880007a4fb04a7ffe47554a0180021b8df51d7fff3a3981c67fffb7ff83ac800030940b277fff9172963b8003bce1775b7ff9a4113bb78000f809a26a800458f63b737ffdbc9ad8d67fffa3c4306e8005d8124b9c7ff518a3d43c80039921112a8003f0b440657ffde1b05e2c7ffee53ff31c801b87d1a8ad7fd208d7011c800b621e22fa801372c5bd857ff4b533829d7ffdd9f87f0f7ffc324c80977ff5bb02e409801e973be8958013605f2f2480072f03726980000000000080000000000080000000000080000000000080000000000080000000000080002329c3597fff502f2f4180015fa1a17d7ffea05e5e838000afd0d0bf7fffdcd63ca780006b200fb77ffed7f4fea5800070eb684580016e3f322b7ffe594b19b2800084753d8180003bbbc16b7fff7c7c12d98000ad18c4707ffeb877b36c80016b2b395d7fff770c7a83800001d51fd98003e6adcfa47ffb1a1da5f37ffd57021b5580045fc1f9b07fff469b558b80010dec49207ff51d61f38180245ebdd92380159b2004967fd0ef4dce357ffeeb8617728003958797db80040fc1be117ff6a97ea29b801e3171a726800d49ca040580175da3ad7380000000000080000000000080000000000080000000000080000000000080000000000080000e544acb7fffb85a8a0b80008f4aebea7fff70b51416800047a575f57ffff1abb5358000823b46337ffe48e8236b8001c60eb4577fffe212507a7fff3ae6555a800051d53c367ffffd814e408000451748228000481422137ffda22ada808002db8a3d027ffef79e300a80003c1fa3418000323750e97ffeacc2d3ae8001a89c1ae17ffeb303db4b8000894641fc7fff6dbfcacf800d788563b47ff705223a307ffb42df0e65800aa1ae90107ff6300af8d87ffe2e66374780084497e70a7feaff9a0fda7fe43092b5f1802cdbc2a6ec801bdb9a6c5880000000000080000000000080000000000080000000000080000000000080000000000080000000000080000000000080000000000080000000000080000000000080000000000080003c92f7ce7ffed12128fc80025dbdae097ffda24251f780012eded7047fffc36d08327fffecee88d78000db83e7257ffd509f0b048003a7ba1bae7ffdaff65ed080008f3e0a828000902431787fff959ad2fa7ffd7bee7b4d80046929ad8e7ffd92c0efbe80006267e2f57ffc50a472f2800c44a75d668012d4af135a7fc534aa6992801e72ca3e7b8000ee90744180007df092a9801874ee76bf7fea95318d5e802a66fe40187fe623dc2ecf7febed14fa5380000000000080000000000080000000000080000000000080000000000080000000000080003ac051617ffeda3e691980024b832dce7ffdb47cd232800125c196e77fffc53fae9f800038daa91c7fff096e86018001a1bb4ce77ffea9ac5a3080008575ff5d7fffecd92a708000666793cd7fffc812dcc07ffe36081f198002ad6ab0317ffee2c0ec5180000b51d3d87fff5a6930e28001696db8d88003e38c44247ff7cab68b788002562944da800137bd01d0800155c7f3197fffb27cb5427ff68fb0bc65800f2a3cd69c7ffb0ee9b5f97ffe2ee40eaa7ffda0bfd199800825c034bd801c9e4b6e437fd1684a9fc0801151d1b0e68008fe23a09a ((7*l+k)*6+j),
    fun l k j => readEntry 0x8000000000008000000000007ffffddff1587ffffdf5a4618000051b44f87fffffe9c4767ffff70ddebd8000000461078000091968917ffffffcf349800007900eb7800009d929207fff2de6c27f7fffec6393d28000000000008000000000007ffff93eb2d2800003920017800007c536d67ffffea6f7d17fffdda1c0cb800002ca68cd7fffd0be958480000480297f7fff32a820ab80001528ce267fff824c23837fffda4583f98000000000008000000000007ffffa052353800000ef14208000123d209e7ffffc9b9eff7ffff777e527800001d1315f7fffbc48a58180000c297c638001dfe233e67fff9f544c0680020f8bb0857fffcc52e794800000000000800000000000800001538ac080000149fb4b7fffec5ec0f580000009366380002b36c8ca7fffff60c9947ffff4d89bef7fffffe8d9c480007abfd378800008548ade8005566bcea07fffaaae447d80000000000080000000000080000000000080000000000080003585f45380000de2a8757fff8d7702b67fffe7c6a35a7fff5dd5739d7fffda06d932800ca1e3d8058002d15e16317fec8b226f6b7ffc849fd3e080000000000080000000000080000c4c1d098000127b975680004d06200b800055efd05e7ffefcf4d0c27ffeed90765c8005503a864b80059fdcc4977ff98bbe169d7ff9055357f87ffe0639d7d97fffcd5c33a1 ((7*l+k)*2+j),
    readEntry 0x7ffa7374d0647ff58506454f7ff7ecae64c27ff1bcbb9a2d800100efc2368001f5a783ac,
    readEntry 0x8008d92859737fff2c4c2428,
    readEntry 0x8001de8be945801d064204147fba150ae4fe8066e9141b07800395a020eb7fad7c3a2d937ff7a95c0ac97ff29e9a5f5b7ffaa8d672548026e2011931⟩

def row2 : Row :=
  ⟨160, 440, 448, 3222833137,
    fun l k j => readEntry 0x8000000000008000000000008000000000008000000000008000000000008000000000008000074b184f7fffdb888676800048eef3157fffb7110ceb80002477798a7ffff8b4e7b1800011f676187fffcaf8683b8000207dc22780002913ab3d7fffc6ad73b0800012d2409a800015d10c287fffbd3d689880006b7139027fff741167da8000737ea61d7fffd9f0444680002c0049578000179dcff47fff9c6a32db7fffed14bd5a8000161f3e3a80001cc3b84780002666338e80000f129f1e7fffcc02d05c800060226b4c7fffcb8a3bcc7fffd2d7b5e08000263525ad7ffb31b1e5958016911502f98018a69063817fe9106d3c038000120d6518800000000000800000000000800000000000800000000000800000000000800000000000800007bcb45d7fffd9507a3080004d5f0ba07fffb2a0f460800026af85d07ffff8434ba380000745e38880001f9e82457fff38cb139b80014f2cd43f7fff146da1f480003cb61065800002b6b0f77fffdabdb5e680009f3dd70f7ffee6b14dc88000dc5b92d87fffc040e1747ffffd2693c480001111b33e8000c05feb5d7ffe2736a38a80013a6b470a7fffcfc5e30d800073213fd580027c3c47d97fe60edf788e803680c8d2127fdd4ee87a5280033211b3608001dcdd6efe7ff0dce2491380089c72c3fa8049cc24e35f7fddb4126e878004103c1ffd8000000000008000000000008000000000008000000000008000000000008000000000008000172680697fff8c3f7df58000e78104167fff187efbea800073c0820b7fffe8d97f9780001a0784067fffc1b3d6197ffff4e57f5f800092cd55117fff72bfeb40800029d1e63280001e7bc37480001701589e7fff18b5c6428000fb00f6fc7fffcb6c8b847fffeb5f9b2b800013b289c77fff3c9e511f8002e99658bc7ffca6660cf08000a17ae68e80007e37d8e08005961197897ff1443341d08062543ea4b77f786498b8d3802a45349516800427af34088006307a52817ff66facc91e7ff560ebed35804e51194c7c7fffa30ec58a801016e29e8f800000000000800000000000800000000000800000000000800000000000800000000000800006c485e77fffde29627e800043ad3b047fffbc52c4fc800021d69d827ffff93b7a198000076e7a61800008979fb97fff9350b9538000c82f4de87fff6e28556e80002651893d8000022e5fe67fffcc25b1468000eaa07d3f7ffe616ca1a5800141c6a0657fffa3d82f8c80000996bc507fff416e04d680051095c2957ff705f7e64380058ca52ad27fff11c86b307fffbbae2e9d8007600449d17fd59ca6db168048f6a58d977fd36ff825758006e108f96f7ffc96e64d2b801c5704c8667f972f78a6918076417c36e18028733c441e80125ba6de3080000000000080000000000080000000000080000000000080000000000080000000000080000000000080000000000080000000000080000000000080000000000080000000000080002702aa367fff3cf2acf08001861aa6207ffe79e559e08000c30d53107fffd8fd55ca8000830a446f7ffe1c68ed1080026ff59f697ffee742e70f7fffe0c2493d80002891fecd7ffbab3a3c28802a90e8461f7f9d609f04d28053c86af3427febb188c5c37ffce94abfe280068f7f97577fe5dabb2bf68052cf2774157f935d4ef32e80289f8118d78004c9cdbc9880160dc946e97ffa2ba2fb398039351e2e118029c5ed67207f9ef1e0d6937fedd9a7521a80000000000080000000000080000000000080000000000080000000000080000000000080000729c9df7fffdc2f0ea5800047a1e2b67fffb85e1d4a800023d0f15b7ffff8d6362180000c7495117fffd0a92ed6800040cd71f97fffdd12be628000028688a18000027b831c7ffebaeb61fa80081acea9b87ff2714d82f58004be0da90e80051e2894437ffcdcc234087fffb11e0d51800216ce5b607ffc700080428001808bdb1b8000de1718ef7fff697023037ffe7775d357801b861c21267fd47b9fdee3801fbffcae687fffdec6c0377ff1e80abe007ffb70e651c98024fa071a677fcee443cbc67ff078afd56c8046b22719b2800548747631 ((7*l+k)*6+j),
    fun l k j => readEntry 0x800000000000800000000000800001763ff0800000f1fc4b7ffffc6ffa0f7ffffeb38a067ffff8f832eb8000004f56707ffff7f4d5e9800000e258cb7ffff12f81058000000ccff97ffffc28110e7ffff812a3648000000000008000000000008000010041267fffff794e3b7ffff2061d808000020d69f88000106a4cf17fffff29fc2780000dde63917ffffd04891b7ffe94913a50800041dc40e4800379f270ac7fffdb744c9a8000000000008000000000008000030f66968000027500d880001ab5d64b800001443e767ffff18e592c7ffff855408180001539fab980000e603a6a7ffdd544edfa8001fc9b172480092eb767358002bdd9e5878000000000008000000000007ffffbcecf9e7fffff58261580000c2ded64800006f687df7fffed08ab867ffff37633997fff38aa2f2e7fffa4c5cabb8006293727be8002ceeb156380165b1ded428008b72d618e8000000000008000000000008000000000008000000000008000065b56c67fffe1d7bff77fffd4c67a147fffcdbe0a3380035df1f1c4800c0fdb03b780068aaa101e7ff45239c9e97fe0ad1b988e7fe7c94ead438000000000008000000000007ffff6d8f6ac8000097cdcc87fffead6d4c77fffe8b46e5f8006243f13718005f35e7c0780019c705aed800192f882b87ffe567864ee7ff7177854507ff9d4013c85800a62eab18d ((7*l+k)*2+j),
    readEntry 0x7fece92a88b6800dd31527247fb749000c557ffd9670a6c7805772d576f4800d2d472206,
    readEntry 0x802262dd30af8011f442e9bf,
    readEntry 0x7ffca67b1510801f2d10a2277fd437d2692c805606ff90d77f7f8ee8e5f1804e885272327f79ef87c3628076b9506a628069e998f3e08068e09924ca⟩

def shell0 : FastSide :=
  ⟨0x80000000000000000000008000000000000000000000800000000000000000000080000000000000000000008000000000000000000000800000000000000000000080000000000000000000008000000000000000000000800000000000000000000080000000000000000000008000000000000000000000800000000000000000000080000000000000000000008000000000027f236b4a008000000000063602110b00800000000009af2bee3c0080000000000ceaa102dd0080000000000fe8614eee00800000000012a86cd26f008000000000152ac38d60008000000000176f657fc1008000000000197652a9920080000000001b3f8b0ad30080000000001ccb0ea3840080000000001e18dd73a50080000000001f28f77b360080000000002074cc72c20080000000001e900aa0c40080000000001cbab600ea0080000000001af4ce9334008000000000193e5457a20080000000001797474e3400800000000015ffa776ea008000000000147774d1c400800000000012feaf5ec20080000000001195571de4008000000000103b6c0f2a0080000000000ef0ee32940080000000000db5dd882200800000000000312a1bf200800000000000c6520dca00800000000002524d21e200800000000004d51b583a008000000000084ebcb0d20080000000000cbf312baa008000000000122678c8c2008000000000188493881a0080000000001fd98169b20080000000002825426d8a0080000000003167d693a20080000000003ba13ddbfa00800000000046d17846920080312fb3163c279870000080c6689ac056d3a9b00000825290b58cb3e5a8f0000084d5a8037b535d96300000884fae848c353b717000008cc0a438bf597f3ab000009228892014c028f1f0000098875d3a8c6938973000009fdd20882654ae2a700000a829d308e28289abb00000b16d74bcc0f2cb1af00000bba805a3c1a57278300000c6d985bde49a7fc37000007ffccab5057ee5818450007ff5e4a93b47d57a402d007fed99605e82d2cd1db6007fee0f9d19eb495d6ec3007f8050f36dede023fab4007eb0bb3f71714a1681b4007e29191e390f4f13315c007ebde056ff8338cf0b760080cc1522aa12cfc63fa00083c5513fc3b7142d788f0086476dc109c9dee31db200871d4e84a4fd965f89f50087864e42296423a3386400800000b0855214a32e64008000010ec01f49b3cc1a007ffffbabc20f2b563d14007fffe794aa93d4434be2008000013eaf6a7acd3c7c0080003cbab804c413dff80080004cd7707acd0e9480007ffff67f92f7c4a08308007fff67a22692f1eb6c44007fff48f272870215565e00800041cd64b978b56cec008001a5922a841e1c64a6007fff01bbbab246acb45c00800000de6de28232c646008000023909eced7c49b1008000004672a765f879d6007fffecaa69cc878d3138007fffda7a29336aa225ae007fffec17bd841a104f49c0800030d2066f77d676f6808000874c26799a04ad7fc0800099af2c65a9506bb000800008a8c0524ac31c37807ffeda399e959df4d00b007ffe4156aa67d944ddea808001d35f626b8d822dc00080000085dae7618b9a4e00800001a701f1fde6171580800002b86c3121ef06db007ffffed18c4daccacfe8807ffffac4c7c326b92632007fffebf2c4174932fbb0007fffc8fa5cf0022a33ea007fffa6f511f90135ae51007fffc5efbb89dd743b0a0080006f4f54fde2f10dc880800188d1abae96544259008001bed9c181fdaa067b807ffd28b7b1fdbd0afcae00800003024e853d0669d40080000bc43e9720c30bc500800020407dc6a84c6e16008000300f81ce862b91a5008000083267fb996d475a007fff78627ac88ce1c5b0807ffe8feec9bfa07bedd1007ffdc9e7fb5de71f039a807ffe005a80b343299bfc007ffffe57527a6c0c84fe008003888b5f64473c6adc008005b425d351deccfd8e007ffe63cd5f3840045a22007fffe6637f129166763e007fff9f8406d1eca1d40b007ffeff7dfdd0ca6ba1ce007ffe5d97863e2d94f518007ffea98255475cc67848008008b46135c5a5489e5a008022fcca2dc4d8d91976008042ca71ff6d50c9b8ff008045662dbddc40a4d3e2007ffe3af72e75229363e5007f66aca0af3707c0f6b6007efc70e55aa096f9997a00805b378221ad83bde39c0080003e677f939078a99400800133901e1dac5d90ce008004e77f1064505db3280080102bf8c3287cbbeee500802b9ecf8aadf85b981e0080640bd89c3e8455af224080ba2ef809ece83a999f808110c86630c7e4d502a2408127f55109ad1b42857e0080b4befbccebf636c7ad807fa3d27f58e8a33da5bb007e96534dcbef29d11740807fa7ba9bc166ae176e1000800000da0ec3031b7844008000014e75de843a2219807ffffaa6faa38aca957b007fffe1d5ac4b68eed1118080000189acb4baf342780080004b04ff4c821864830080005eec4cede5162658007ffff44333fce1e87a35007fff43c7bc003c746ac8007fff1ddf83fef59515f6808000514942e5961febf500800208c53137996f918e807ffec5e6f3514304c47c00800000a28b5e55b3e47600800001c119e15178928b00800001099f7209b855cc007ffff38a5cd96ed21640007fffdedf75579dcf2790007fffe3601546923a26ce4080001cab2513151d6425808000785eaf9ad1fe9c40408000a2c522fe7aadc538008000294392f6e2bcb2dc807ffef25423bbfb755623007ffe2ad7c48c99245b8d808001c88a60e5ea8dec5a00800000e6e7a7dd53760000800002b7d9204bc338230080000353413d05a8b522007ffff60151833718c786007fffde5af52c0cb51d6c007fffd2558b57e0f038a3c07fffea0a3b8eb863b58680800029c01dff9ec33735c0800072c070f075f657f2008000877c14cfc8e3fc398080002f89885a3379675f007fff88029e44f1777048807fff8cc925df25903506007ffffe9ab48e60c84ee8007ffffe8749538c67306e00800011ad484d3d43b50c0080007325b748c6814e0d00800107cb147c5a80b43e008000db3b3ce6c121acaa407ffef38a467d9f8f835f807ffb931b19b93702294a407ff90012960c7fdde23a007ffae8da0cd8869b701d8080037d25de69efe2a88700800d52f5048f894161888080012efe5658cbe8a2f80080003328670bdfdb6b920080007e722a67b76a1087007fff7b649982ac5d4222007ff58330601257278b44007fda2179af1af8ce0a68007fd46bb72823afb63b10c08019b7290420f390722e8080ac3abe1ce38b330cecc0812b2a3c7fda2f3a51580080e5d80330f40c41004b807f636abac47257859817007d90b44a767728d0474c807fc5b767671fcc6d8f2600800055c0a99c5ae73c34007fffa45bae59ffa06a48007ff75cf123cf70a23ffc007fddfde2ec660e68bf04007ff50edfed81c8cd82b2008074d740d33a7ceeb528808157a221146d7b6682fd008248b0289e655d39f4ea8082baf6fa8f564de6173400822bce3d66ecf0f25657008095aa31142e096ef8ae007f1703c747e509c69ca30080d18e3272dfb249a31200800000d7ec654e56e956008000014b2fd7e7622337807ffffab460dba6e6e457007fffe221415ecbad06f38080000185d24fc04baa1e0080004a4907373a418e290080005dfe760b619740e8007ffff4609cd03b86829f007fff459f569992a24c82007fff2016198296fae1a4808000507d972f70b9533900800203ac596cffade100807ffec8f9f483024c9eca00800000aab82ca34146cc008000019cb738aff24a7d807fffff9b59f3df295109007fffeff44e0ec724135e807fffe752cebfe0e921f6007ffffae439ce401ffe9d4080002a88b613e10a1f9d808000584f96ff847970a9408000517f289e11a0e602007fffed678fb3759bb646007fff4640696af887cf56007fff1050d62700101ac300800113a19af83743263400800002003643dcdf72a000800008cddabe5cd984558080001a3e81eb719b973b00800019af49d1b8d36711807fff76e61dc2966ee196007ffe9fb3c5da7edf4bab407ffeb9356dbd2c17799b8080007fbd00a571889be24080032c67b8e0636121ee0080043f6a40cb8551344a0080010e19c36db51847a0007ffaf3b94ac2851f4a02007fff0412c9cfbb62ebec008000017197cf20b7231c008000049959cc6c4d1d29008000078ff8a4d3975196007ffffb36a2fa95178379007fffe9a503d9fe3ab4c4007fffdf25f884e94719da407fffde365d3c5a1f3ded807fffdda8f8a5ae35c673407fffd0128d68d40d4402007fffb3a119a4fe9f7ee6807fffa9814bd94907adc100800013f534debecb047a808001ba3f3e913d1b09e2008000eb739ec46cf3fa96008002c11d65fc156f6999808005815ecd159773cc6f008011aafc70e9c4f70f558080766ed8b7139a777edc0080e4096ebb3d024e7358c0809eba07ffa1c6f554a8807f39f7c574889d4efb05c07d4b84946a72300771c8007c85fe2802be151c20db007eaa8d0fb285969e61be0082c152036b6c37c284db008008317dfe25df4d4c0600800137fd3902c92a23e00080031876b51c6b9e2e55008000524b9638d545302a007fe5ef4aabdea50e6bbe007fd87a1e975882563dfc008028e11d5312da53e5320081186f57d097b1ef3b08008294180de769acd8255700840f50aaceff6ab981a00084a6b56e5e205b614ee30083b2b4e749e42ab7d9960081f27e629e95e55fad7c0083776f74acbbf6d8111c00800000d34ada62e4c932008000014415706f92295c807ffffad173ff7c5ad091007fffe2c5425edb53c0b0808000017d75f89662eb1a00800048b128dde168fa470080005bfa6162911c2018007ffff4a06d63f5468af1007fff499ea85f751b23c6007fff24e3837d4c5337378080004ec3a6b3c7c7abdf008001f89d0227603867eb807ffecfa5a6ec11f4882e00800000fe64666cb71818008000030257c93dd3169b80800003520f16571f53d9007fffefe2d8635adbd0e2807fffc0944d5cd62d473e007fffb6a5ed977b011c70c080001ea768ad35fff992808000e7fdf4d652173eb8c0800165190eaedb218a0a0080008770fed871368a49007ffdea698228be2a54a8007ffc0032f114bec475b4008003b3c443091136f528007fffffeef143850586f8007ffffd36a2246b1b5e37807ffff0dc484686608fb5007ffff4c1216c39eebaef808000db4e7e04f25bcd6e00800171b5515d5cca6191007fffadb31321c5023154007ffb6fe5b97aec97975f007ff883b8930dad2918c8007ffd85f3c825b7b9f1e480800d5af84a53c330a08b008018ddb1f9c77c006624807fe67049c7ad8704bbee00800000059791e513ed36007ffffbaca6b35c7dd611007fffe82ea33c97011cdc007ffffc9cebb1cab2e3fe008001c71e3cbc8de246dc008002dc08b8267115d927807fff31ee2542ad14401d007ff69348e21c8b8d5c52807ff08e77fcc030f97ab6007ffa4cb8ebf36e44035c008019b8cd5eb440d71cbe0080315dfb99d2a79dba09007fd06817dafb73918b1c007ffffbd12e503135e16c007fffc442b56f8f5f3f35807fff27c2bea4a333a2df008002b99dbe335ea6fbe780802149254ada10724d6200803014efdeee209bd55e407feca3931a4241192f49807f57c382e37fc76b6a77407ef533bfc79ce4150e02007fa376fef6196cca03340081bf52f638abee395fa80083467d764508ba510852007cacf8fdc76ca7db26a0007fffdf6b652599363634008000a746c7a4e159c119808005517efce625b5f0f300800370ef1119494069b3807f98fceaffd4663fa7fe007f1f50593dabfc6bf6f9007f863aee17662e51bdd200818bf245bcdab76893d10084e6b099cd91445289dc0087f4cecf3d2fd6b7184a808888279965cade2d1fe9008661916f1e28afa76d0c8087f13d0eaa0a04d72b96008000000000000000000000800000000000000000000080000000000000000000008000000000000000000000800000000000000000000080000000000000000000008000000000000000000000800000000000000000000080000000000000000000008000000000000000000000800000000000000000000080000000000000000000008000000000000000000000800000e04168d90104960080000157f77ea5ba9b08007ffffa801141f25cbb0a007fffe0fa2e7daf93e0460080000194dd32491acfea0080004d26dc37c572220f008000619efcb17d65adc0007ffff3edcc3f51d39b61007fff3e6e31d84628e136007fff1772273a6606edca0080005398b8dbdc8643f6008002179276492389cc48007ffebcf97cdc31969f8a00800000d10bf16a7cbf12008000020d75bd9b0cef8f008000000611ade2c19bdc007fffed5c2f473198465d007fffde56621c8a718594007ffff13e713a3e4d7766c080002fd9ea08ce77379c808000791e94c6f0613d03c08000824408ba2df480b0007ffffe539e359d1452bf807ffefb57fc962918c019007ffe844d8253e9016c9180800196f4c547fd22c4ea00800053676e4a9e5ba55600800124e4ded3175c2cdf00800243a451f5abe1a352007ffeb26f1f1c4ac9e190007fedcc8c690c8b2fd784007fded2cc6d800f9f6d01407fecfab7adfc0cd266698080223a005c8302d636ab40805f085476bbb77aa82800805d51aefa2880e94612807fe4d3469c09ef456fd5007f471d386f87e435000f808039730ce4bc273170be0080000a87e0c03af09476008000585e1cd41c736eca808002ea291721fa2415b9008012ffb6a6036a23b0ec80804adfc39ba360d5739200805fd72215c0c976f010807fe0734a427b8b693f61007ebc5df03f8a5cdce506807dad3f39b937c39258a6007e180c2dee84a4611e3e8080fe26fabfcec2375601008495b6a96d598d43acc88080209bddab17a2fb96320080040683303a4a1cf18200800c97b30a22ef2191d9008016401137069772d9a4008012134d68d913d7a84e008093332ec68f23c473fe0081981aa986cac51c58e90082625bf1d84e97eeeca40081f3f2d4b2b4f6aea3f6007fc94c9f29e7635b99aa007c6726dcded2ea1e84e1007953663627d619cfad6400781006b68b6532e5ac760077af46c427612d47c8a6008000009e4f65ab118ff600800000f2d196890523b6007ffffc1e16cb42fba28c007fffea1994a73a6fe702008000011dceec86fd2b120080003676da4e199bb9ca00800044ea0caa1a791670007ffff77a8378e3ee8a26007fff775a293cfd19090e007fff5bd4e2c076955fee0080003b038cec0be39b540080017a1474046bf4993a007fff1bf6ed1a0b64b62a00800000a0a96e8be68cc0008000014d10029bc3dc63007ffffe3d0aa0ab923eac007fffee1f589d3a195ffe007ffff24543c358f6b2c4008000129c515be69836eb80800033afb574f0bd45ef0080002f57ffaafe699410807ffff8bf78b600369764007fffb461a7fba5ef854a007fffacac7868d86416fa0080000be973d4165e45bd00800044158c2a73a72f7800800000b34a73133f9c3600800001f957860e9055c900800001c74a20fcac1676007ffff7671e9650505dd0007ffff0569f9ca8ee383a007fffef1094ff5d4749c1807fffeca82096c78d3809007fffe9f2e68837c667e2807ffffcfe9dcd713b033a008000478ea60397ad3bf0008000c35e3f81711fc044008000d0e402b4e0ed556f007ffe755333c780f48d0e008000007b2c25178aa528008000014ec5a0cbeb406100800000f09b425bb43b04007ffffa0794d99f70dbfe007ffffcd548685d2e93ea00800017eb2565682c36520080003fdad4239f9810f000800043f5d9504690aa2f007fffde308d7c2f9bf02c007ffeec3c78a335c8a177007ffddfee21a57dadb8d4007ffe750261a5f87ba53c008004ba574b41a353175e007fffd4cd05e9b5f1f4780080017191fd8d7468d14180800d883e207a846fa0ed00802e99f45d504e8e2243808015eb949b0df9a910ae007fc148ec718fdb924a8e807f8b339032e441863039007fe00f41e8ec9805a5cc8080d2ddcbeabff97c222c0081cc1c34ad442b21355780818d533172720f84f065007ec3ecbd7aba96369959807965e0bb5c012ff51522007ffeba6f246185377700007ffde93451893e3798ce008007629378ddfec39da600802e83876a9cc5b4437a00800f92abef8c08e1de72007f81ddb49096cd500a77807ecdfcbbdf7307111951007e8da734daffee205b2d807f5a86480a08f5725f800081717065e71a117a4c0b00846f79d83811fb6367fc00874e461bec1f1e3df8f70088c505cd1ad3db5e8ff200,
   0x7fffe2c6f3633e517a729042d514558007fff41cb56173a9811c45fd1f711d4b007ffd9c2a6932865b2d1a4719ccce5fd00800084269a2a3e66327f5d0353e870000800add29dbdd8908edf61775f18f70e007f6db7ccb6a959378ca429daee55d2b8081e281c4e93b3f48021e6e87cfd2c37007c26a55f9dd92b72540edbdcb28b46d80851ba5078abba1a524d7b3e02033d6e007ea2abafec4e0d6eb68edef6947c01200840d621e400558d6d0091d33dc6caa9008238be9f052f2e8ab441ccc7e78211b0083a0f9f3b9f50c474e2b59fe3f9702c00⟩

def shell1 : FastSide :=
  ⟨0x8000b8a2b1a5f8c4e77a00800a166212bc3431bb9480801e7deb0c4e0a8db8eb007ff43d0762b29cc1f4d5807f45c46a8ae5a112368c0082971ee2adcf61528a4f008243ffaaeec17430d76a007bf3ab61340c2c50ffb00079b2f6ab13b088ad20c4007e6a484349b8406e4a45807dc65675eeefab03ed13007febb0a44af9d8c6e782808ac19d147174017bc3f20080000000000504071a8a0080000000000a28e0d7c90080000000000f12d1ee7800800000000013c1da5e970080000000001835fa28260080000000001c6f314b25008000000000206d7fc7940080000000002430e59d7300800000000027b962ccc20080000000002b06f755810080000000002e19a337b000800000000030f166734f008000000000338e41085e00800000000041345c59020080000000003e950671000080000000003c046ab2a20080000000003982891de8008000000000370f61b2d200800000000034aaf471600080000000003255415992008000000000300e486b680080000000002dd609a6e20080000000002bac850c000080000000002991ba9ac20080000000002785aa532800800000000025885435320080000000000062c578320080000000000131560e5a00800000000002eb893ec200800000000005915f096a0080000000000922d76e520080000000000d9ff26d7a0080000000001308b006e2008000000000195d103a8a008000000000209d13087200800000000028c8b8709a00800000000031e00073020080000000003be2eb0faa00800000000046d1784692008062d0b35b20a3b6700000813178c6757f136530000082ebde3ef9c28d41f000008592011ce7eb114cb000008923e1603ff89f857000008da17f0901eb37ec300000930ada172dc2da80f00000995ff28ac37f8743b00000a0a0c863c3213e34700000a8cd5ba22ca7ff53300000b1e5ac460013ca9ff00000bbe9ba4f3d64a01ab00000c6d985bde49a7fc37000007ffddbeaf5b3f3739388007ff896bd99c8da69e4f2807feb05c538860a8bddbd007fd14d1404be3d06d157807fada1e0df0988d5d036007f7ed446260a258e969ac07f44ca1e506d97e5f978807f0a57f65ee5ae9904fcc07eebe50e3454b6680052007f12475ee2684bd08a2a007f99449ef8de313401a0008059253ce5ae90176f0300808ac64774570c2a2018008000042e1f7335010f320080000278cf3cbce471de007fffe85a2553e2d508a2007fffb590d07ef7324b500080000fb9ac692cd13ade008000c30c291b63faaa15008000e73d342526fa4f20007fffd71ca45170c6e7bb007ffe298128c2d64bb9c2007ffdda16bc52aadbb9e0008000d0a39e0eb856a21e008004f557cfb123884212007ffd00bb1aee154a526e0080002b6599220b114f480080002dc95b0036034868007fff62a9be333e948b86007ffd57be78a4e567c1cf007ffea1d7b81a10a372b20080038d87b558b7eb8a3e4080077e78bcf4e4ba20798080053922c7af5f0e553e407ffc5293bc509e681432007ff401fd74ea97079463807ff78fbca16bfb6767210080089d8ba16f89e7e99680800383946f31fea2ecc400800013d885c4ee141b240080003dad2a2a7ae996980080007f758d36d3be5dfc0080003ae030452ce01511007ffdde5f15581612e5ee007ffa93075984dd1c78e6c07ff9ce7844cafb52e8da807ffe9eb7ac813afc099ac0800885f185824149561a008011bc08834229bcdc12808010abe5a0f6dfc37ad5007ffe827471fce350caef807fe4a53a16a22549045c008000124bb93b47958c4400800046030ea03b652281008000c2229aecdb6fef76008001221f85f0b726cae9007fff8e174836a4075702007ffccfe36f2db26cc972807ffb7b0bd82941c8b00d007ffce16d4b9f7ef069ac807ffe8e6a620d972c0c4c007ffb027c9be8eab3712e007ff068fb960489461ff4007ff001f043d2438ad186008038f9ca18e69be343aa0080002ffb876b878eda78008002a486e4df917dcecd80800cdf687c9578b774310080220857199ed83f2f4a808025ddcf9c0c74484ab4008008c5ae169e65f6fcb6007fd421f34c63e03b5154007fa1f71a1e0fddfa5ac9007f8af16076c809ba0a94007f95d66748332f041534807fb3708d258c85b442b7007fd201670d8127668e3180801348baf29cff397650007fff836ad5a2fb078332007fff771680c54fc4357a0080012005cae81f164f74008002b7d69ae135832899007ff2e2df9b0acafa81e0007fe9cd97092704fad7b540801ed28e6bf1b70eb5098080b996f59eee7c07834940819d8b97a501425a530c00824ec043b25f6603194b80820ef794de677252dcf3008051e90aededa60d5096807da79f66a68b543a5422008000083610b10a19091000800004db0a91342f7029007fffd18c48e7b0116e42007fff6dc97dd891c6c4290080001ee3b77159d5e0380080017f22cf912c80031a008001c63a5545c8674e30007fffafaebe9d180e76d6007ffc63cbb1eb39a1d9c8007ffbc7cc3584d879a9e700800199d594edb3c4f59e008009bd65ca7b2dcd3e27007ffa1cd63c6abf425bf00080002f30da3c3b251e740080003760d76bbfc10668807fff6d64b21e271f090f007ffd35f5acc488d4d6cf807ffdf4a555bae8806b42008002a7488fe444020ea6808007a049a3ebdb98535d008007974575b3b46f055d8080004757f978563201b0007ff5d27c0431c434ebe4807ff2216292b9b2c0b78b007ffd7725a33ef917fbab80800d703abc8e40c3063e007fffd55896c85033ff8600800027be48d0a3d2f22e0080024de1f397df85cd2e00800650623e0ee2452d0f008000b3a3572ce44b2ff2007fef90f3550b66300facc07fdef5659bf9fe55792e807fe1c58536e51036f95cc0800464fe0a6a7935d79800803e615ccbf73e76b6188080685f05a6494767505300803b878174b03082af95807f5fb8417e6841ea2e0c007fffdc69f53553ab057c00800091540333db92679500800426f1d01b722dd3a200800a077d295b05ea8577007fffa8efca3aec833a9a007fe41c78628dd26c6488c07fcc78f64f9e15420bc6807fd4d882bc8f5b9e5321c08009a10ddf6c3cbf8aa2008054d0170817ca64c18d80807b0186365acf47c6f7008033e9adec44949b8843807f69fa7bf21700f5bd18007fff92e860858cfe9b780080034939c70967e9adcf808015041f536635d288230080336f6ba97172cf214d80800bd5ce873a7d1fef98007f93df422b30afdacc49407f21d610138f0cf4de7d807f31c10cefe98896b536408005a1ab9db807a5b89200814f248708bb236e1a1c0082111302c816c4586c240080e6d4a250fea596080e007ce04eb697d0d3af6b8a007fff2bc8da9e92a2d8ee007ffd2bdc0fa70dd78282007ff7b2e1bbe3b8e7615a007feb43e9026a43a177a6007fd81622762990f7c78c007fe0f4f2b99291be484cc0803b798906e1e92a7110808108c8cf52d454c6de8bc0822e0089bb8fd18e98ac0083437e7af58b77e37d7c8083b22c63684008135673008315fbb0ac6b211f1d548081fcbbb31daf1b77f5e20080000d911c6dd736df620080000805ccaa61eb2356007fffb3400fc7f6ad3412007fff0e6be89c9990912800800033096d1b22f7072e00800279081a411b9aecb5008002ee7e095e88239920007fff7b4bebfca497811b007ffa08feb3a88fff6472007ff9073fcae6e88df908008002a524c495589f7eae00801017af66ff14e4a79a007ff645cef7e94c0c413e0080002954e7fc1973d9be0080003ef4ed5867bf4b5f007fffbeebd4aa600e77b4007ffdd10bf79c39288979007ffcc4dde4b43d4a5d74007fff31d2caf2f60731b8c080055394783899deb87480800b9748608aee73c131c0800b4e9b2454d24eab84007ffe7d6a0bb8a116d60b807fe7b6dfed0ea52e3cc1007fdefedaf4a8c99a7979808024a470c3f4bf265992008000170bf3927aaceee6008000287ffb19e0c5cb6700800001a22adcdd85df12007fff5dd129166ea8688b007fff6750f0e564c36aee007fff97227165ce347714007ffe80771fadab9cf838007ffc3af0b8b23e41ed3c007ffc1edd701b40a2f7ce00800386a0c909599caaad008013487955d51a6a004e0080199bd39bcbd7d8e321007fda1d5a57efaf05b0b600800000b5000ed68af062008000a2707c2c8eb544a480800363212c91c4754a9f008008777e6cef222febf680800506c37b6e9f84df7a007ff38bc269a913d5df7e007fda8f821bb2f58b85a8007fcb3809e98ae99dde0a007fd925fd7734c6e6c36e00800d1bab57cbb0c416b1808053e8310fd5ec8fe31100806b11570b2515748143807fccb6c71a8d5222cb460080006824a98e000d4840007fff5692235543f084cf807ff9f13a79d70dbfdc49007ff7a96a4bd06d26e50c808031615d0e2283f2b61c0080bc5df6c6d153f406508081600f88780ac345c60f00819914c99fd9553469bd8080cbdb31312616021b38007ea93fd86aad37c40885807bc79411f088de95060d007a7268df8cf59a59ba8a807fb38470fcf40c528b040080016201a844753150c60080045a0134ba408dda6300800a28874d2e938d66e800800e86bcdb26dd6d80a400800887a4bf269f58cdca0080133faf8ca01bac2fc2808060601cf9f25f49d64d0081111323b4c54e4d86d180821165d84b145d7558420083128ccbd938a19223ec0083c0505b2d42de52eb9a00844deda70ff63dbe7565008676b92e63b459ae5d960080000587523993bcc3a60080000344f0ab01e2b5be007fffe0b94de53b661b1c007fff9d8e06c6eeafcdaa00800014cc44a6cb7adf2200800101f7304700e6eada00800131d4eed152805510007fffc9ec199a21cfb2b6007ffd91bba168ca0194be007ffd28b30e03ab37f1e600800113f10abe43166a040080068ece30c7b01a9dd2007ffc0939fff7fd51d63a008000323f25a1c3ba9df60080003fcdfd047f751352007fff791b1cc1ef9d0eb6007ffd1df7f938adbef6a3007ffd5744aac59b86e74c008001c6febfa0ae6b6d62808007aabc72669c38bf33008009bcd1f7d9fe273231808004005e96668027ab16007ff7a47f39f0b210c6a9007fed2ae4367d10577960007ff2fe07ec38d9fde3ea008016a343ff6f49631acc007fffff099349d72f488000800008885039efa1270f008000403b66ba0c0cdee4008000e00afe0dc4db96fe00800162ce22df513e5e24007fff73d490f09331f626007ff9b18d1214de8421fe007ff3292565fbd082df11007ff47100a6558dfdf1d000800747e11ad8bd432df90080299ea270b291bde2b8008034f26148e93ee1d2e8007fb6dced1139280a21b400800017327d1215b95ab2008000461e29da8803ba060080008eec8304c01f4b2c00800057c554f18fb4760f007ffe5073c16dfdba92aa007ffc0da614e4cefde50f407ffca1efd1f10a616e27808001175770cd5196d5f9408005ac39501be706b448008002b649548339a37c5b807ff40e7cb49acf6150bf007fe9e8a56ea4670d03c8808025f988e58d2a3c89b8007fffc7929b8fa5d1a46e0080019376398442ed0a1380800b0383b36a7c0f079f00802086e8b612268757d6808025d0ff17c516a8eb8200800986042c641bd9da1ec07fd783dc563ac9dd4b6a807fb568fd85f8ce1c0696c07fccfb9b5c3f8fb053f4008028132f9f32d8f9dde5008081a679b67b497e3dea00800fa00fe0294edae294007d491b9cd0e7638cfb30007fff4c5bfb36b18313de007fff73c8c7e1f2ca1f5480800307cf42e815ff6f0d008007b8cf63bbff0bfcf5807fe6fd001aa4a99970ae007f8514412d66d3c5b062407efc261b7532431809eb807eb27f31a98ba9ffe8aa407f4af363e3ec34250c8800815e69e807cfbfd136910084ed98993aeacabb3f96008879f3c09941187b8d460087b4d79950d618f1da300080000000000000000000008000000000000000000000800000000000000000000080000000000000000000008000000000000000000000800000000000000000000080000000000000000000008000000000000000000000800000000000000000000080000000000000000000008000000000000000000000800000000000000000000080000000000000000000008000175efc664662f63c0080000dd1ff01a4c43455007fff7bc94d7aae40ac94007ffe5fd7b88e24d90a3f00800057eb461a9a46f904008004427f6665cb870def0080050cd7a44b1f484520007fff1b65b1cd8e8e6dc1007ff5b97db2873ed4ddbc007ff3fd7ba57114fec6b10080048e7ccf7c886285ac00801bb8d00879fd3d471b007fef3e3fcbc5eddc5884007ffff8a49afdb22e81fe0080000f9c9f09d0a770ef0080008113b06fb4f1199a008000dec0587ed0ac734d007ffde70a5f4debaa9768007ffa564f9f872d337f63007ffc8abcfbead47f72b40080071b6b4a035907731500801283700585ab50f5aa00800e01919fd84ed93787007fedcd4f3f3c05c47c16007fccc1ebc110c6f583dd008027a02bd2b1b7318a24008000379d0a771f99e97000800083a4ceb68b34fcef0080008bc8f0c837f210a8007ffea5509a8a55fadaca007ff9a075857559ee709c007ff69798adc283fec90f407ffcbeb82930c74be6a980800d453d2e683214385740801d5c3959fbf751c0b6008018732a3e0b3a5b9366807ff0bd5a4980bd2337f7007fc411f613f191a581f580801b38ed1b1aef266dba007ffe940747a1ee39e344007ffe2b6337ed621eb6da00800585af5bdd75284db000802537c0c83eafdfbf32008054f3a235c7abd4a36200804da8dd487a91173a24807fc5b922d951b6f6f01d007ecd185b9fa2d787913a807e072f2a97a4456f7914007e8056ea837f938111350080dcc62fe45d1da1ed7a00839ec4d8c8d3e281d69d008041feb3ce291da4131200800030973d66ebc8dd020080047079eb414ba253df008016a36176126465faa600803c48e82fd4ce6fcbed008046a4ac3bd91767bbaa0080431f2b1974532a428180806a431a37100db81e850080d003546ff7b6cec301808117f574573f9fcaf0fe0080702d333221a476f20a007e1564a4842b9765eefc007aa31d660f9b8a7ddc40007a7266dc2c460c51755600800016aaf0bb615a5cf20080000d6787064df4c83e007fff7fc3d9511b00f11c007ffe6c5db5a729bdcb820080005545f6c8391d5a8600800421ae6f64dae14d76008004e5efdb1dac48bff0007fff2246cd5956ee22fa007ff608a696055e74551a007ff45a011455bfa1ef6e0080046b626f976589cdc400801ae33fae29795fd7b2007fefbf5722b1919910ae00800015ef8fb27486277800800013085b3d92a14525807fff9e75c3c32bbc8efd007ffe9541b891015f4ca4807fffb7e36982368efd5c008002af98206ad35eb88b0080042c3a20fcaa57d97e0080013c023fe7e833dcb4007ffafea0e1f9965f551c007ff7d51b13fa58bddfa2807fff2fd86c0faf26fb6f00800d1c4e65620313ad31807ffab3b5e6c9c9f4d3e00080002782a45dc443f60a00800060afc275867751d880800075bb6be8aade1a13007fff402851a73c32086c807ffbb71d5c5a45cebf78007ff904c2952a7f8ebe1d007ffc1f5c7676abdaeebc008006a4221f4b5241d523008012b1cae46d80eb5e7200801380cfb9ca3f3e560f807ffe775cef1c5c0c82cd007fe076f0ba9a419a6f5b80800321a30c7d79d7e130007fffc01c89ea195f7c24007fff8f38ef7352cb27f90080004ec42b33da8e67ea008004c2360d11512a377d00800d75ca58dba8ba2730008010601f42644766f71a00800061814f1df81e0f6c007fdb235028ede8b25712007fb3d9e7edd5f48ae8b4007fb16b7a88207b042657007ff67e449ab600a7abde008069f0898d44da5fa0ab0080563cc243e321c9e8a000800083de2e661f3e32e2008001543e2edc2fc40e75808001bb6e2c277c6d201d007ffce2d8013288b87736807fec59c65efb421f5470007fe0872451fdd2e820d2807ff48caac862a1bb6ded008032044cc09995246ddf80807900b2c80cb2265206008080b99671942d0fff038080054cce6b5603b784ed007f36fcdbdbbb3846ca54807f7f55c9ad24c3c2d8f4007fff15b504bc2c73a7e2007ffedca62af74bfc2738008004c0ff07a4cf88ecc2008021cfe3f649a6851b6700805ff6eb8040bdb29d1c0080856b141c27727ed2a080803fbb3f0a20d81f584b007f7a38328b6080c78005807ea35c25b36d7d47209a007ea4dbd8118e45635a6f0080520b3770ce3b39f1d40083103f95ed0d7bffdefe00827cd9729b8bb06bb3d400,
   0x7fffc8703df790fdb14b8b30910cbc0007fff194081cb35d5136487d054aff03007ffdf5497e0f8c2fde9e36f2b829970007fff5b0db8ec3cded9af2e376d63ab3007fffc52a7dc547ea4a01dd23d00ea84007fcf2cef937862b99420bff05b7ac0a0080562e5ec1af0278d5e23227bb9eca9007f601839488755e8e1790257cd74234008129e077edd3cebcf5cec9ff841d118007e7354170ce2a9f3b1f646c2b7141180081b86de30a6ca29261a9e0a9eb704f800814f21433199bc0df9dac2c8de0a27a0081aebe04f6e8f2f8a982ab95cb9caf000⟩

def center1 : FastSide :=
  ⟨0x800000000000000000000080000000000000000000008000000000000000000000800000000000003593d200800000000000001ac9e9008000000000000000000000800000000000000892880080000000000000000000008000000000000000000000800000000000014edbe080800000000000014edbe080800000000000014edbe080800079d22a2dd2f9d0000080003ce91516e97ce80000800000000000000000000080000b92ec2ca871d259808000053f00d7a82adfb6c07ffffeeb1582a7e3ed14007ffffffd385997296dac007ffffffd468ab3a087de407ffffffd54bbd017a2108080000006adf6c9fa237c0080000003487101bfef7b807fffffffe2eb3985bb7b007ffffff44c699fcb83be807ffffffa2911fce2cbb1008000000005ba59fa13a3808000000be6f7246a3e288080000005f17cf78d8556807ffffffffc02cab0cc848080000009e472112d747b808000000b631d91063285c08000000ce1c910def090007ffffeed2e9deaf2355f807fffff69c3d861dafe84407fffffe65912d8c3c7a9007ffffff72a0004717729007ffffffdeac695081c2a4080000004ab8d259ec12b808000000a29fa118fa8ab0080000004335485d4e339c07ffffffe3caefa1a1dc8807fffffd30b84c5213b05807fffffeb58ff8d5fc0e60080000003a67a559e46c6807fffffc23010ab420a42007fffffe40992326c0990c080000005e313b99608df807ffffef366fc5f7ceef5807fffff878a32e5da1ca4408000001bad696c374a53007fffff5b935f3b103561807fffff951cd4e5e53a1f007fffffcea64a90ba3edc807ffffff82d913d037b49807ffffffcb3256b5200acc08000000138b999a086100080000017db6ad7a6448f0080000009b5c537eaac17407ffffffb901f982f139f807ffffff4d7190e8ed1b3807ffffffb9bcb82d871418080000002607df72210cf807fffffa76c9eb1987ea0807fffffdbaa9891466239008000000fe89270f445d18080000273b54b0e58453300800000faa11f4a51093b007fffff818cf38649cd4300800002b20d5b6f8813a280800001373a9196b7e276407fffffbc67c7bde7b14a0080000001bc22a7f56d600080000001b5e1f794bad2c080000001afa147340845807fffffe652c397cfcdda807ffffff32f683b4a585600800000000c0cdec4e2d180800000388697badbe325008000001bdb2afd6322b7807fffffff2fbe3fea624a007ffffff16906f72c3417807ffffff8a55f9970ec3cc07fffffffe1b83bb5a46200800000a08fb3a5b09abc0080000055ba943a222635808000000ae574ce93b1af00800006fb5644180d93500080000345de2cdac6c8f7407fffff9066159d7ffe9e808000000000000000000000800000000000000000000080000000000000000000008000004602bd4c45c3c9808000002c163114264ab2008000001229a4dc06d19a807fffff6a2ee5e7a3929b007fffffa53fa05b3fe884007fffffe0505acedc3e6d007fffff2be1343a6d322e807fffff7d1ac3143c3843c07fffffce5451ee0b3e59008000108610d5b8a137628080000a1ad2956246cc2d80800003af94550bec60f8807fffe68cd0e3d69d3e55807ffff0ff6de8a6a39622c07ffffb720aed76a9edf0008000001015ddc75429648080000014217e94b07927c0800000182d1f620cc8eb0080000064c02597a282a5808000006a946b7b2a938a408000007068b15eb2a46f007ffffead28eaa0630821007ffffea317d77b6dc3e7807ffffe9906c456787fae00800006f33ca6220eedc5808000072751af962c4098808000075b66b90a49936b807ffff78ec6e42a6123ae807ffff736dd8833e47855407ffff6def42c3d67ccfc007ffffd6a6d0f8e7e6ccc807ffffe9417ee3109373e807fffffbdc2ccd39401b080,
   0x800002d0f936278d768c410519297d3008000009905daaa4cf9c2263e4dafd7a808000005bcd018380c56a0c11d8ea53900⟩

def shell2 : FastSide :=
  ⟨0x7fff57793a4107063c200080027525fd5b30bdf46a808017e3ad593e39c6420500803259af0b87008c3c67807f9841e28b62947ba34e0081a345cb823e4397bd07807d1e68a7166d999fdc77007dbf17034f4499f9a5bd807ed5476881f55834c0a80077e8fe914dd199bd3703009660cfc4c620066348b60098a58c4ea043352c40a5009d033a83474820163734008000000000028e0b7cba008000000000064f53951480800000000009d2fb02cb0080000000000d1901c5dd808000000000102167de4c00800000000012ec2d4c168080000000001579520f3d00800000000017c8d627bf80800000000019dab9959e0080000000001baefc58d88080000000001d459e716f0080000000001e9e9fdf618080000000001fba00a2b000800000000021369555720080000000001f4c84a8670080000000001d71dc26050080000000001ba69bce4c00800000000019eac3a13c008000000000183e539ed500800000000016a14bc7170080000000001513ac1a0200800000000013957497960080000000001226a53fd300800000000010c73e12b90080000000000f773f10480080000000000e36a8388000800000000000324fa72200800000000000c919b4fe0080000000000256666d6a00800000000004da35d066008000000000085487ddf20080000000000cc55c960e008000000000122cb3f8ba008000000000188a8e05f60080000000001fdeeabdc20080000000002829ca201e008000000000316b2c2d0a0080000000003ba310e48600800000000046d1784692008032555fa712a47ef0000080c93092e007c4201000008256aa7864e5c62cb0000084dac31035acaaa4d0000088557a5a525c71887000008cc6d056baf51ad7900000922ec5056f76a692300000988d58666fe114b85000009fe28a79bc346549f00000a82e5b3f54709847100000b170cab73895adafb00000bba9d8e168a3a583d00000c6d985bde49a7fc37000007ffc3f99cc6572fee22c007ff3b31ff5e09f74f1d5007fe6d63cc75a5851cc8c007fe14a4b4fe9f4c84d63007f7bf4832634f24d7c14007ea856ce8a67b5aac198007df07c71a274c25bd4ce007e48f121d8bcae6c35a2008092392c654119080d240084e7414b0984e9f448ff0089d63cc6073c2021c8c0008ba1688259ed758f735d0083a5299b3ba81eaf0b6c008000016eefaee335c37e00800002255a5e4d40c74a807ffff702807063d4d3af007fffce60a04db168e2c080800002bfb28d7da654760080007b9515659669f8120080009c14cd3402be56cc007fffec78c8be3b9316f2007ffeca4a97c185f54eba007ffe8c3402700a8c9dfb80800085daf0764620e609008003584d0e246eec76e1807ffdfb7f9e576a7e88f20080000387b9d94b2d5730008000084c1a379316602a807ffffd01d8a5addca337007fffab518e9f23a09f88807fff84e85ef0971ad3be007ffff13e1566c9eea78c408000e222426f9995f2d3808001b7be94e504c7dc9d4080017cbcb43a493dcc7e007fff833ddd4329b928d7007ffc6b5283cd6c2c9c74007ffb9ba03b449feb9e0100800534e428983bc2f3d400800004499e20d509b55000800009e27e7e87396938007ffffce253fd4e9a9ca4007fffaba8b3ac7f2602e0007fffd7708538bd76e7de008000561667b71b540d19c0800042c4eda540847550807fff2917cf8799120408c07ffe1647348e821bd5e6007fff7bec30ab6e5a36c4808004cfef977efb761a99008008d5344388f155fe10807ff5788df103248213ec00800008a5bf23a7ba7e8e00800020e551f7c541fa97808000558982d1fd2e68dd0080006ad58f1ce792b1d0807fffcbbe0742052865d6007ffe67a775b4c9d967ab807ffcd90c2c8bcd5cd179007ffc1524995e7c5c36e8807ffce4ad7f1da49666a6007fff65e7759d3674cda7808002d7eb0e8596889e9d008005ef6cff62d964dfe8808007f50db088444a827e008000078be8ad6a067adc0080001c411b84c6e5815c00800048251a9280ff4a480080005dc983dbe1cb29fc0080001b0a21adf0db4e50007fffd6da87d3fcca8975008000334323da873efa520080015ece120747971ff100800270a408aef7d6e58c0080016a99ab919f6a34ca007ffc6c6d98e60f529bbc007ff4a37781bd4355942a007ff382089f665bc0f9c0008000078244b42905dbfa007fffb623c374f8ee1e52007ffdd8bd0102ee1bae92007ffd2638ad1311d3b012008021adb9ce2cbd09ac5e0080841d774c6e5939632fc0811151bbc13b02e68d7480817f1caf482de4cef3dac0815f37910db022db39640080594e06578e2bdaba76807e951424c3e94916e0eb007d5d57dd7ae242ca4d92808004fe6f0f59f08837b000800001854382f36b9f5a0080000246c7bbb28acf88807ffff676759c18f4a1e1007fffcb5ba5b199857c0c80800002ea8428b169d052008000831a259888d621dd008000a5941b0fa787a7c4007fffeb48971cb2208b97007ffeb772358e2572c03e007ffe759477a404cc6def8080008e00066e7058f0070080038c67cd1418a96183807ffddc11fcbb8477b4f6008000016de9c155adf01000800007b4f8e2404af3a58080001a6d2702e7c26ebd00800013e2bca363bcc435807fff12bad3514ba7ad82007ffe2d6d0aa218827645007fff771de02c04b9c3740080037226e41edda79b3b0080070c9a041e3a4c62d8008004430d25fe8ad587a6807ff785fb4c0674868893007febfe087c55ed99152e808010cb75a5148ca8f79a008000008886b663eda1ce007ffffedbc4f7e48612b6807ffff16f1361ccfb354b007fffe2b1edcdb6363a4580800094d2cfcac8f3f3b600800130d0dc1e7dc4bebc4080001503886148aabe35807ffcf4e29e8a053a5fba407ffa7bd8e63af8212448007ffda4ebc7a33af6a5f3008008f90239c7673bd3fc008011e5954e04556c5ea6007fee5d94aa9ec5064c28007fffff70a5e7ab007c08007fffff648d91459168e30080000be504b144edd1a00080006abe32eedb7c6192008001a190d739acf68b14008001e76ce07362b6c8b6407ffec2cffa9763dd9b7f807ff843554e7aa7f90376407ff34663b23d9ada2fa6007ff83627888a084522d480800bb2258cb706260a1b00801e90b3c9ecd3f80297807ff2a8a5fb62a6090b6a00800016a050e447c96d4a008000851c9764f471cbe4008001914864522c0e4eb8007ffda0f0e51033127bd8007fdb0e682be6e9050940007fc991495a3250b940b48080178cfc726b821bce510080cef55f811dc323f2ce80816979facbdb857a128a0080eba825b54706649a53007eb6b48205424e8c330a007c609c33445a4f283d170080e24e37d980da248cc00080005db79f56a5326fbc008000123b44c45720e96d807ff9ae2f211e19c87f5b007fe1bca70c90c9b26570807fe0c59c0792659df8a000804a6e8eb0347ff154ff4081504334bd2f3f3dbed98082ac523c90569e9e585140837fca31f22b9eb79d2e0082a1c28f083b181e1e72007f9a5d0497fbdfeaf754007c866b04a7ddef44753900811fc39a903c3ea16c4a008000048cb91353488cf200800006cfbf42df75e718007fffe3769f628bbbcf60007fff627d29c13440547c00800008b9aa2670a9bc460080018845e6dc9d11caee008001ef6e362ddf1d6328007fffc20392978e3a47ba007ffc28ed95f76604c6ca007ffb63d943f5e9d7174c008001a8e18bf1608430f000800a9e0e6aaccf3fe6f0007ff9988794065ab60e1e008000051d911945f972cc0080000d36ebb02e538016808000033c62d72b4b3ab7007fff942219b0fad49f18807fff1a4676c67fe66f56007fff6c6a16ff18a67bee4080010917cc74e2fe15538080033e244e3dbd5a9c33408003ebed3e41d15e265200800083ff2a3876442dd7007ff8e2ca2ce438be40e4007ff4a40cd4a6d60ca75500800b919cf485f816f48400800005fda844c1bca16800800017557836acb9136b0080003aad30706ffd62020080001eb42eb224600c61007ffebca8c725fbc47ca4007ffcfeee4a6ef91a141ac07ffd31408d6491e31d50808000d7c186187f01bf2bc080068a1d91c402890c820080097002f739e8504b7b808003fc29397a87069023007ff78324ce070784c57d807ffa4b43ca91381c408600800003deffdd78001d6e007ffffddc7667572a2826007fffba12b4522b1d1020007fff54367255d382a08a008002b57be82e0da8980800800782a5327b101f1d568080066bdd2d57c41aff4d007ffa51452be11b5904c8807fe7af1bf4ea013f9106007fdec4646d1765fbe0f5007ff2e6f2569fe258260a00802177c38eea7307c319008022ea8c3247ca26efc0008001190c64a9ed777f32008002b96cc4e60192d146808002d228b89c79927e2300800a99a710ac33137dfe80808c63f4d22ffd3e22ce008118cd51dc7ed5cc91434080a9f881f42feb2369af807eb22c0c562e174806f6407c1b1993f5e6877fb9bc007b631a72899e446365fd007f05acc087fa4e32e93800855c7bf439c60133af590081264042030375e5dc900080013764e44ee3e01c220080039273997b4631e243808003e3d1087d5a07e421007ff0cf68b6af72e48064807fd5eeb14adb37667cae00800998731c873e4126a38080eeb1f56e10b29bc0f900828f02127edff869d1108084527eb2a307494de1d20085180d2e8d9a4298505b8083f42e18fb0d5cf3b7290081da0cefe8ec46508c548084736c35883616a1878e00800001547d3789bc79ae00800001fdc21194519ca2807ffff7a8622b5f461275007fffd1f43a96a4bc5b0e808000028cfa62137b1f3e00800072acd2c12b57a65500800090d4e49af3cf8784007fffede11afb97cef19f007ffee09d21e4f1a0e3f2007ffea70028fa1206b2cd8080007c352181cd7432730080031a95273c5a6de309807ffe20b9c3880c0678420080000175e3d8c47087e200800005eed2310ae0b1f20080000ea7fb97c912e8a6007ffffc1e9ed06c124729007fff6148f129b766f6a4007ffef10279dd349a3d35c07fffda2e5d1d0d51fbde8080024ada1a7d1fbe3e9bc0800452ab42641d1381f00080025ce2a63181cc5112807ffa7a3f86c5376ce003007ff3b30d4515af8344bd80800a99a61881479ef2ca008000006dbc770eb1c68c007ffffd49eb2c65e23704007fffe974727834457136007fffd8e1bde3e9a87b96008000e59f4d23bcfcd0de008001ce2eae80f7c244bb408000285fe3dc37cdb027807ffb823e38ed821f5e42407ff7caa29168017c327e007ffc5afe35a74b7c80f580800cfbf1248c06c391bd00801a3e3ef12dcd12c803807fe681b5330823eb65d800800001e26c8e578d32a0007ffff7246267df3786f5007fffbcb2480202d9049400800013138e4eeb0ace4700800690a25bf90a67ca8000800bb5eb13b6aece05610080016e2def39630dec64007fe41d3282b7e0a388a3007fc85b9cfd115115dcc0007fd782f4f8889e988b6d00802d2a8db016938beb94008087b67f6d518877af1f007fbe19e202e9601c4160007ffff292c34099fd9bda0080006a87886ee706077c00800302abcad904ba1f18008002501aea76dc1d9377007fcdbede60e04cd23226007fa0cafad4bf943bd290007fefb16e380480b57d880080db92b48325e7024f230081c000689fbed02492c200814bef9714d4d5c5992c007e98095807152358c898007bac53461f55922466870081e72967e9a7565a9b4e007fff546952207d324cb6007fffebb8b7ce032527d880800951a1ec462c7978a30080190eea0ed7f60d9c8c807fa10667d07756ca34ae007ef59a162b2dbcd5e75c407f3761d5caced324f125808168577ab8f68b34c54f40855c5bc3de5566c3fdf0008934f7d9eb4ffd56dbc1008a183ef339f6b95895c40086d2b3ba3b5ac8a9b8d9008514151402453c6bd760008000000000000000000000800000000000000000000080000000000000000000008000000000000000000000800000000000000000000080000000000000000000008000000000000000000000800000000000000000000080000000000000000000008000000000000000000000800000000000000000000080000000000000000000008000000000000000000000800007aaa888fe0dd52c0080000b7a5d24f489395f007fffcfe9cf8dc92ea61e007ffef6948d476aa886170080000eb3eac14b30e97c00800295038a8d15a34f8600800342d7d0841f1aea78007fff978c55cabde0d192007ff9877072a0ae6d9464007ff83b57f2edaf41a2f1008002cbf60a797c57fe12008011e4289dbe52f6a389007ff53559f44526a0293400800019c0c715e6427fbe008000349bbda9526b49f5807fffb7cf3c5d6ef16295007ffd338905acecb0a003807ffdd388f34096e4748c008002db92610e9c47860240800811e74cc9416897638080078514c6cf2cd8439f407fff1a5851cf7dd308b4007ff451e5ce53de0b224c007ff2ae558f62bf35b3060080012c82356bf4febb9600800b391decb1dc075eea007fff261862d81b521550008000701c2b50192a7ff0808011116a11fc61ada1e100803ceb4f24fde148cdfc807fe53951ae56b63e94c0007f29a2ae5bba6a5ad2b5007edfe20b59af69e54dac007fc5b56a313bb664cc8f008198c8613756d3c495940082c04aa55d5aee6e3e97808133e4ed31af38e9bb67007d4bbe35dfe57f9595c3807f254372ff84f1093ae40080014a117c69fc84da8e00800279b5b4c0eb0e5ade807ffcaf1114ebcc5d2b57007fea3d07648ab29d37ad80803e5e9e59c808782d400080b243167d407831996100807564c8e9019f4bf6cc007f0c9ccceb284469254a007d2b656894a6c518c68e007cd2bd4f3cbc7146fb518080011db101a689fdfbb900853ef51e4f13992d0608808153194272e1d8271eb0008004558df6e285e469f200800f0a851be4c1696846008022c2c75ea43902d67a008032eab82599aa43b58b00808fb9a62da08d166caa008163e2e80bf9cc8e5ad1c0825f156ca4005cbfe0288082a247495650f036ace9c08102cacfaf260fa22394007cb92ab459a9d64f9c16807690cad11dfe960a55bb0072ad4b0bafbfa4f8e587807afaa9eb12bb980feed400800001686400100e489e008000021b8da5230a61b7007ffff72b8ea87599e3fe007fffcf433c9f48e150d300800002b324fa63dda7420080007960b8bf8758d174008000994c0703bce185a0007fffecd1f6984be8324c007ffecfd0ef5c20228dae007ffe92d5e3a36c575ffd0080008377aa2754b42082008003490698ef6bcdfd39007ffe04b651a6cd6fe4d20080000272a53906f8e34200800004e3509386ee692f807ffff86c51a851310781007fffba7f8191496e1fb6807fffcff52d3613607e400080005174517289299a74008000ca469c8ff069d3ee008000a4c2ae0bc5e9fc7d007fffbf770da6f7a87dca007ffec64052b8651c69de807ffeea74f4bd7d80c5b300800095513e23d3fa5ced808000afcdda46816a6df8007fffc01cd38a70531934007fffc526f5e46c5b05e5008002a9a5d2647d0edc3c00800ca1a09eb062685f38008003e9d15b4fe12d7e9a007fe40cb504adb832f8a9c07fc6549ab49163a7c50e807fcf265cb1cf2bb70007c08010006e6bebfbce0d5200806dd9ea60727fd4aa0380809b9d4ae7b704a4a4ad0080387a78e6c7990ef30a807f21cbdb6445ecbbdc90007ffff07f53600eac9bc2007ffff4496a7f7c28cff2808000b760589de5a416c900800345160378bd37a781808000ef53cfb1c8239c58007ff8cf1e32511d8d13cf407ff19a6c37e9cac54ec3807ff457717be285da2b5540800475790a63d7305cb8008019d36fa76d22e7bff10080213c3bf591faca2d92008007e102f6e12185287c007fd659776276a7eec9b6007fffb2dae05cf05cd28e0080012cc454f8848d190680800dc0d9803012eaf6b300803172051d16f737a079808019f036e9d3374c15f0007fc63c22ee6233683e15007f911ba8744286a3df90007fdcdaff264d832687c20080a6d6c8d00ab5cb73ee0081494b2633c7dcd68fc18080b1e3ed6ebfbd5f9c85007e538a20629a4318943c807c19eac19b9056145c00007fff1aa1d917bcf7fbb2007fffd1e5a7830025b05700800e963da1f0061825660080409aff58cbeb1a0f19008029e8daf7a22a320a6c007f95d15b032d79788896c07ed4a5d07aeb5d53d26a807eace697c155c567662fc07ffe1fa2ade60603f2a0008323a7342c0480e5319780872573b9ca08500ae51b0088c53daf9b6a457a394d808176227ad14e92b4cdf200,
   0x7fffe0d842bf49e3b0424aa4ef6e6a4007fff21cfaafbaeb83b2b1483107771b007ffd9051fed2cd40c52cf21ce41b7480080045d4f35019d5b3f5a8ad446cb4c500800ea6cfbd34c2739409faeceb157d4007efd3aaa4fc36a4a085c1a3fc21cc338083b4a91ea7fe3e57269643a0de0c84700780f5a9b58a3b257695de6ec196bd14808ab33b4fa6020b949d2991f334778e20079c8c2d1e5771cb97c1aeb8149cc31d0088a82f10cb0991525b20b12471ddfc500832664fba4a006a7b8e767f2a8c49300081698a5ce78e95bb8c974ad65e128b000⟩

def center2 : FastSide :=
  ⟨0x800000000000000000000080000000000000000000008000000000000000000000800000000000009356818080000000000000647529c0800000000000003593d2008000000000000040d42480800000000000001792f6008000000000000008928800800000000000014edbe080800000000000014edbe080800000000000014edbe08080014f01f3fe042efc00008000e46a0f15eb94660000800079d22a2dd2f9d0000080002cfa85506ff0e677808000223b5028ace3a3bb808000177c1b00e9d660ff8080000001e988dc0561f800800000019307ee74a55ec0800000013c8700e3e8c5807ffffffb5708eaaf9f27807ffffffcd214b904a5b5407ffffffe4d208759ac43007ffffff6cdc897d1b015807ffffffb9ac7c13b66a6c08000000067c6eaa51d38007ffffff57a867b31e9d4807ffffffb514c5e40386d00800000012812414e8705807fffffec9f40fa0debe2807ffffff65801a909285f808000000010c2580464dc807ffffffaf8f927fdeec7007ffffff84d3da94a61fc807ffffff5a1822a96d53200800000014f311808a3d300800000004f80bc681bc8407fffffff4fd060c793bd807fffffedb7f976995ec0007ffffff8339e7f49fa5e0080000002af4387fa95fc008000001578c9b778a458808000000a306c70b0d0c6007ffffffee80f29e8fd338080000012240f4fe15ba880800000071eb53a6fd86b007ffffffc195b24fe552d807ffffe249d539a9e1328007fffff3d61a0b8a0038d008000005625edd6a1f3f2008000048c16add7e6f2d6008000022e24831cebeef1807fffffd0325861f0eb0d008000000400b8b377c88b00800000039bbe064de6fb808000000336c35924056c0080000022f02e90a295c580800000124c27462f27204080000001a81ffbbbb87b007fffffed1b507305d716007ffffff189fa6822a19b407ffffff5f8a45d3f6c20808000001bc3e05432a23c808000001748e2bbed4518c080000012cde523a7e7f5007ffffd2a6379fab38fbd007fffffe1d5546f3c93678080000299472ee3c597120080000c02d64d044658fa80800007cc71b3afac4f6f00800003960d1a5b1245e3807ffffffa84391e9d3c0f007ffffffcd45551b24c3cc07fffffff247184c75c6a808000000fee61b0d33a32008000000c8500fb999320c0800000091ba0465fec0f807fffffe7310591aa0d03007fffffeb653c014a17d7c07fffffef997270ea22ac807ffffefb42d4559eb9d7007fffff41f74404bd7dea407fffff88abb3b3dc41fd808000080f109f2dc1e41f00800005ddb86752afeb3840800003ac602f779df2518080001d3e14990dd2066100800014524713656b46b40080000b66798dbd048707008000000000000000000000800000000000000000000080000000000000000000008000000850a0eca8faa3007ffffff06f1b3feb8fdf407fffffd88d95932e251b807fffffc775d328952a8a007fffffc2dc4cfb805ea1c07fffffbe42c6ce6b92b9808000046775fb4a3730620080000a1740ef335bbfaec080000fc70be31c804efb808000088e883d1d10cc4f007ffffca3e3de0b3b5811c07ffff0b93f7ef965e3d4807fffd706f29f7378c287007fffdbad659fec4d0264407fffe053d8a065214241807ffffff4073568b175d600800000003821cc40159d008000000c690e2fceb564007fffffe4521cd50dd583807fffffe2ecc160d2f269807fffffe18765ec980f4f808000080890b01c60379880800007e8992fd6fbfc5e00800007c8a1af9197c123808000021b7cd46f867bd680800002154b957b2c4319408000020f1a5686d20a5c007ffffdd3639781701cb7007ffff9162decc37b3e6f807ffff458f84205866028007ffff7ed4c906f6159a280800002c1a33f4d05d6648080000d95f9ee2aaa532680,
   0x80000bcce96a1589bad06704356084d80800005cf801af4d4a9cde7948568f62008000053e8e1f93f7b202f27eb9709d180⟩

/- The assertions are ordered by the interval of the exceptional
   radius. The first has no such radius. For every later interval,
   check ordinary pairs, exceptional pairs with the base price, and
   exceptional pairs with the far-bond price. The integers encode
   explicit finite trees in the format given above. Subtrees are
   verified in sequence to limit the memory needed for kernel checks. -/
set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000000 in
lemma verifiedBoxes :
    CertifiedCase row0 false false ∧
    CertifiedCase row1 false false ∧
    CertifiedCase row1 true false ∧
    CertifiedCase row1 true true ∧
    CertifiedCase row2 false false ∧
    CertifiedCase row2 true false ∧
    CertifiedCase row2 true true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine useFast 448 200 row0 false false shell0 shell0 (by decide +kernel) (by decide +kernel) ?_
    refine (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0xee1b91e78ae4df3c14d800207b100001e22d823a9712791c4436da2d0e802cf17cc0004bc9cfcfdf6ca27707fd0b6069100627ba13000ad3aff9f7114498d1048f9df36800be62f640014a1bcf2001361ed1d6475660a23823e14017ba25ec00294379e40026c400804b000021dc0135f3811e177b8da800ac671b800113d82d3e400979ee21318f121a40172c9dec002764a2a7a429b716b448647dea9002cbd34c8004b5a4748004d8000a716a85f7a4df922a445dcf0054d76030008ea7ec90009b1002b400059a2) ?_)
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x3ff09a9041bee68694ae00332d240800578f294ff1ec8e5987e9be0dead00649c04f000a7e76190009b0fb5d7291cf0035eb9f9600c4117500014a388520013630209f4a376f91db9dd4000d3cdd5000178d4d1300d07d953cfa763cf8c400cf9fbf80016921b720013817f6465c774bf7b24d04e8031f7f598005508aec8004d80005b08010f17b2ed924bd82a13ee87d005ecdd1e0009c229e9fc1b1f1df0ff725b6dcc00c5425820015037733ec882875320ab7e68694017affc780027dbc4640026c400538800804605744486f9f0b18da13401ad7598000326d9fe602bce325e5f3b624320401a2c67a8002f95322400270608f64eb685eca65b42bc01c53c8a40035c0a56400270bfe41660163ef3f152d100330dc368005a0a6a4c0c88220e43df8d12bbe00362ff540006006f748004e17fc18789097deeff866400660b29c000b770b59fc5437a5ccff37409e4600c5a24280015b9ce520013620029c00056a2009a25f349853fee03eff677f00183259a8002854aae7fbb34c62ebf1f8c87eb0032ad13500056b1e3cfd954a925080351555a00061e1850000a3138290009b10014e2fa0bf004cb018f1e99aa00c220914001369a833f94b7f1515fdc54fc81c018c5da740029b3d3640026cbdc6b090bac121891d20002f9b6f48004e55aec8004d88010084082585f93be479750a60034f2e6500062c3004ff2430fac97e962c63b40064a74b3000ae85109a0000640016c37fd3e9e4f83f053bbbe48032e67ee800577b4d4fedca3dc857ee179e3820064167bf000a97fd190009b10014e080807e732a7d20afbd2700681a5a8000bdd36490009c2fbe4442fc4ffab09afd200c4e80e60014f2a7d37f9047e944bf4d0073ba80324fdc0000577e25cfe4f0c713e7f754d61a8006310b98000a9ce5690009b10014e00016920021c1004510005d32ed7eb4d3430de2c5bc8800b5dfc3600133a2953f9c22d6175fd49de803c018d2fe20002be311e7e08e9c933c0df35a936002fe946c00053103048004d8fb4d5d7dc38282e36305005eef3720009deef79fba72d38acffea0ada3e00c48590c0015097473f5827cfeee01ac383138018649930002938c067e29b84666c0be313783003011de7000501ae348004d8800a700010097abc890c62831298f638005e54d3b0009f12c790009b1003670004cd200580100f9d0) ?_)
      (Good.of_replay (fuel := 24) (code := 0x699ccca00a92f94cd6af00548448c000873a0e9f24d317d390941acaa4e00b9a7ad0001290c493f46802d02e02cca1c31c0184b1a3c0028748ee40026cbcd4a3ea28c210a95720802ea47c60004aa0c748004d87583f65ae2881cb8e65c005a19f1e00090298390009b1002b42) ?_)))
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x40e05a74423ddd971a548036b7cc68006a2714cc0e05a74423ddd971a548036b7cc680064c1c24c095958fa5be322ad90e00354078a8005f7851c8004e0800a804135cd4c0b3d79306f410039d15a6800725178c8004e16000043026b43fbe4f8b1472cc200d55a7a40017f9f7b300ab94d6b8fa9e5fb12800cf31bc60016021693027d876b6ef89cd587ba00d5a96340016e1b692001384002a0100a7f762b2faa24ce7fe00cf271c20015cef3730209ab65c4f91e0b31e000d3ccb860016ae1392001385febf7f9f55f8077e44c0019781148002b37aee40026c00080c607de2b6979edef6a6c5801bb85b140033a10c6604eff78879f14616f4d001ab228800030d8a82400270400540bfde41cf90befa2e7f770032ff72580056104e4e000043f40dc34cb6032887cb3c0184330900028eeda240026c204b0e42f3df18ca0e95001aa15738002e578c67000021bfc3f95a7c9faae4dcd500191f50c00029dd7ae40026c4002d8000610800c1040228c20871e6b9e9ed42c586f801c034db8004153206609540ebc11ec367548b401c984b78003afb4666067a99c2d1ef887b890001b2a71500031a6f1e603075903d1f3644d904801a3c4070002f39b42400270208ae741d95ecfb7484c401c2633300034f6576400270800810400ae0000db0b000021) ?_)
      (Good.of_replay (fuel := 24) (code := 0x77fc9bf48185c15acefe005bdce5a00092fb099fc27198c3eff65f77b3400c5564cc001469fa33f3a3bed90a0394569f680183a08000026c340240026c3000021001682f1159f37510a70185d7200b89ef800012764c12001361fdf648b725f8ddf343540195a9b280029d940e600534aa8cdf6560e2b44019b86848002ade8d6400270bf643decc93f7b4e93bc8031f7a8d0005165b5c8004d8404a7f8f4a3e8523abb800342db4580057c7b3cc072fe936dbe58999c2c8034b8e9800059d24cc8004e1740000c0000746ff2747b26e7e92e9bd420064adc2a000a5ec2b90009b1000b60002532ff0c2b2d6bbfd703c48f80315994200050c84548004d80005a8c08d2179bb3e3b98892500351daac8005de77ece000043039ee15052f7547df37c00db97f2800187f2c338000108005b140559b20de3e78f7d7c58034521ad8005924214c03159c3bdbea09377bc8033df99d00056bb3548004e0c08f64f2e43e3912d486803526df30005d0356c8004e17fb5eb3e827dfb6a2a050065eedc8000a8e8909806a0c5f617d3927fb350067d5530000b0409690009c20014f10036b0005072c000087eda6739f9400a5a66658031091a700051336acfc30446840819fcf5d67005ff7dd2000998c9590009b1ff769e0daafbeb4e0a5200cbf7e8a00153821f3f637860b2600f2bfd19c018758e18002885aca40026c201d90977bdf4af68701c019fea690002c46d267fe394a9f6bef47c321400330c8300005489d9c8004d8000a797f2d56f9197e8c83a9cc0064ba805000a77e999f78e2645d50412c7ce5a00bef2cf00013f3b1120013600029c2008365ecc202d2e60a7e675498017b3e7900027b8c1a40026c4018d00042fcb000021) ?_)))
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x81fd9399e87b74d523dc006f0f128000f619b89819883b36c7be91b8696006c882fc000c6f05a98103f531c67c8ffee1650069e2f49000bf5ad190009c080a3e170c67cf9fa13c700688be8a000b34e9f9813c0ced657c5174e4df006ac8e34000ba53ae90009c2b0137ea107efa0551471200d0e3e7e00165deb520013840016e00043e3035fba5ef4f79cf2185200da166fc001ab90ff200138400876303ef9b9ff4f7179bdb100022ee77c0018bcbf51044165fdf8f697741f3e00e0660cc001e6f1932001382002a0503934afc2cf761d2d89c00db4e370001ca65d1302fb1d871cf80f69c8680019eab780015989eb1022b6bfee0f8f884991000d451fca0017f832d301685dce06f9d02c941c00d184a8c0017962772001380002a0304d870b2c2f5e3431c3400e75926c001bb88a72001384005701011a705760fa2591e43c00d084ff400170daf13fe238a419df8adccced40196118e8002b0c07640026c60688a05579ef787ef37c01b2f4e800031797f66029bc0fb01f3da7f108401a2580b0002e3b6b2400270400540a0060039f15f6485404bc019ba9000002c853527f9bad175e3f40f7a01e803267db5800546a574d000032000b60fd1bad1e92fe67de9adc00c7022b60014c05892001363023c39f13cf8e5ccd08e00d495f900017ddb473013d63dc22f9ff51cb3600d0f5c5a001774f0920013816ff64638c3b7e523cc6df006531b2e000a930d990009b1000b60000d110023920046e00073d1823a9514107b2daa0f160010376ea000b882be8824c9c0c947b17ad451d0071f94c2000e0d7089826aa1dc227af38e632a007393495000d89f4298129c635ae7c65e43e39006a7b1cd000be4fc7980a44764c57cf98a4ef600688d38c000bada5790009c0815b9d8f767c2e05abf7000ca7649000abbdd180009c2002041002b800036c100420200ef90) ?_)
      (Good.of_replay (fuel := 24) (code := 0x8143ad401e7caab6518400158c333000df92c1880d694f4ae7d96333cc20016e56c90010e1e3d88093862a707e31e1622c00183ea5f00139c847880caa9da1a7db867ca9c00162a2d70011f3fde80009c100150280cb97187a7db1a8f9710016c4cdf00117814c881169ca1827d1a1c2b400014c12a4000fec1a280009c10015000036c281e1cf97d87ba9a3835c001203e10000c6eee388148efa9867cc17fa3d0001331edd000f839d58810dbf139c7d30f2ac5700145ffab001084f5380009c2817e58ba407c5ba181930012d2845000e532e580009c1002042821f62dbfa7b5022b2b70010e1e40000bb5e998819ab26fe27c201c2c8b001306182000d6ea3480009c2001500004201) ?_))
      (Good.of_replay (fuel := 24) (code := 0x80f188eb8a7d52b8823100171d16e000fa7c73880a641ddd07dfe5281940018c514d0012102e8880d5f4aa447d969e43b5001701f3d0010d5d4080009c000150281686d24827c7ce483f900138eb04000e576fd8811e0038d07d06fe71e4001501a7d000f7e7ee80009c281956960d67c2454fb2700135e355000d4bfaf80009c0002041806ebf9a8c7e89450106001a6d12d00150c839880968b6bf47e29efd22b00184b06500135e35280009c18057a6a6247ec51370ec001c1510c00167123b8807dd75c587e66265af20019110ed0014ac3bc880705069ee7e8743521e0019d71740015533f180009c2001501002042809068aa847e3887e43100187fb900013a5344880c537b34a7dc33e272e00167123e001203e0d80009c18073908e547e7dd83ee70019fd7e40014e7b0c88093ce56107e33229e940017d5c400013e6908880a8b9b4d47e03f648380016f6992001331eda80009c00015010020420036c080c70cbd6e7dbed5b4ea0016749f70011e9f328810036c0d07d49f0085b0014dc2200010a58de80009c180a6eab4507e0738f2ab00172e1b40013238da88089b9f22e7e4c15e6a50017e797100149a2bc880a0d3dbfa7e1742a76a0016e51e80013c05af80009c000150280bd634ba27dd6f469ef0016386b50012972c1880dd036a507d94b37dca00153f5200011cc9cf80009c00015010036c28128da4e8a7cf372c6ed0014ac3bf000f619b5880c4bd1a227dc74aa5ea0015fa429001264f70880e0c8a7a47d8d00324c0015240c10011b6eee80009c08110a8d07a7d2ad2cb8400145d28600106c6b880009c1002042002b80007a4100eac281f4fd65ba7b818356ff00122f252000b81832881f0faa2347b837a781f000ede406000b11b468826c66f1437af16909b00073af811000d87369981717124637c1568e3c8006bbed37000c3a663982574120867b0aed381200727e19f000cb69af90009c2001501002040823643ec217b3243bf26007102778001001f3a90009c20036c181633a4ab27c88e6088a001376d5f000e8ddd688103389ce07d446688480014be86c00109f22e881403c5f327cd08c8ac30013712b2000f9484680009c1001502817b1d03047c602b7a4b0012f3ac3000e4ec2b881c955684a7bdd2483910011b547d000d5c87c80009c100150081c7076f847bd73525ae0012495a2000ce842e88228706b227b45a55ec000109b2b9000bc6a6580009c0001501004d420090c1) ?_))
      (Good.split 1 ?_
      (Good.split 0 ?_
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x3f203107353fc243b11780317ba1b80050e9ff4ffcb569e937de47f69310066235c0000a940109fd01f424d6fe82b20cac00c6d33940014726d72001363fb9334776dfb63a2248001909a2680028c565640026c000804be3b925eb540ac2de20c0030289260004f1fb948004d8c04cf42edebe82739652003435a52800585611cd000031ff482664a6fc1cf15e4800cb881e6001544dc9200136101aadb1586f986fb2aaa00d26bab200170306b300bb8541cafa8d0d301c00cf60e6a0016270672001380002a05fb45666fb9fbb5479384019001da00029512066fecf7aed577eef47cd520063fcd62000a590ec90009b0000b62001691004532f7ac00f1b103f4e1d5d200bf15de40013af8db3fdd8a61541f8fd746d3c019566568002abd3ca7f1a06de5dbfc8a8b69400317109d000529e0248004d87d1bc3105580b15d873e00612ee570009f728e90009b1002012002b40) ?_)
      (Good.of_replay (fuel := 24) (code := 0x80d4a201787cc45e1d60006932ff3000bbbc2d9808b4296be7d14ed3b8200683c44b000b494539802e5e7f6a7d79eb15fe006727d9b000ae9b8e90009c000150181190d86807c7889b754006a36726000c412af90009c28021479aa57d881122fb006703968000ade7369ff91644f86fbcea79ef400cc39a140014ff9752001361fdcdf55e39f908d07ae401954e2a00029ea90a40026c603200262a9f349279ff001a419b48002d70d66601879d1315f508148890019ef3404002bde302400270201421f7e11f55398aa40019e25c5c002bd34a268000180005b88010f90021c8c0f4ff9a283dc5c9a29780373f7a50006a5fd94c0881aae3bbe4130db9e0035098400005ecfbecc055d22037be78bb7edc803452d240005b7a62c8004e040bb0f5974be080faad88035eaf0d00062bdd048004e10010208015c1400966a5413ecbd8cf9380336e15b000581df24c057bd31c8be76a083e00034593d60005be67248004e17fd7af930f7dd7440ca4006642334000ab4143980310e6a3b7d7702e23600672f5ec000b2788f90009c20014f0fd769788b2fe08da5aa600c7ac1d4001453f133fe05e3f5e5f8cd59e8100195cd604002a705fe40026cbf8cf995c33f507d3016803248fe100052460248004d8001008c0c0a142dfbe01c1b55e803606f180006377734c064944583be6881fb860034853bc000607392c8004e040213510bd3eb21b382c0033b04a90005871ba4c0691a69f2be63859c750034952e30005c02b4c8004e17f8d5ed7287e26aca2c400658ec48000ab596998039a050787d6dbc0f24006747870000b226cd90009c20014f0002b710041f2009070) ?_))
      (Good.of_replay (fuel := 24) (code := 0x3f0139eff33fe254cc6e00314763f800515c54cfa5c6a3c2883717b2eba005df3bf80009652cc90009b1f85cca534f034363362600bfeb1a80013311c52001361fedba67711f7e96911880197c513c002ac3caa7f9667297a3f4689fed500325cb0200052e9b0c8004d87ed5199bc77ee96319ab006407c0e000a4646d90009b1806a5521377d38d8c39c0067d62f4000b365ac9a000061fe627680f5f86ac5c8c40196a4024002a1c19e68000197f7d8f627c7e377fc97f00656a664000a6e69590009b0001691002382fc628e2a12ff28646bb800c5baaac0013c5ddf3fd46c1e149f998411f0c019421f70002982c4a7f69bd30e9bf758b4d048032024c70005003adc8004d8800a71001008fe2c5544ae7f9952393a0062d4e8d000a119e39ff20b5fc2efc46fd8c8c00cb2b6700015155c72001365fb99eadb09fb5c9573ac0190a76940029027e240026c3e8dbc6c8b4058d494090030973e40004dbeca48004d88015a00049b17a43ff423f8389864f6b005ddbb800009a67eb90009b1) ?_))
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x2052e9e31d5f0ffd9c40801ac36e2c00301401260381352d45f2ddf12be001a5741f0002dd89ae600d97865adf5c50d4d6c019cf93d8002b62c7e6026dffe689f40ca3569c01a1c1dbc002c6fc2e4002708005404008102056745b7f5f0c02ded3801ad392a800325b67a400270a031a9602d1f34f20766801a406ca0002d50392601420747a1f553b2f3ac019e257f0002b017de602c8539329f3a994cf0c01a2ecf10002c0df06400270800540600994b20bdf60a784228019c45f50002b1cfde7fc80f14e33f11dfc8d08032ca93000053bd1948004d8800a7840919b3b11be369b665280352ff278005eeffd4c05fe5c4d73e6da940ea003474faf8005a5086cc01e6317af3eb529977c8033a83c000055ba434c04d2ac1493e8237d58680343656580057b76d48004e1000a808010200015c10031d8d809f4462887cff08713500687cc1e000af695190009c2ffb953eaa8fba3da812a00cc9d83c00153aad52001363fea048e335f828d34a380197364b0002a10cb27f1515e67e3fcdc7e08c8031689e3000515ed548004d8800a70407ecd686bbe4b85ea8d0034e53a40005bcf44cc046a2cea3be895d1fce00342155380058e84048004e0c033037edabe9ec43e350033e49820005808294d000031000b700021f2fd56d7ded0fe2a11da5a00c7700a000149325f3005563c1cefafbc8a5d200ce3b38600158b8f93fe2a5a4bc5f8a68c2a140196214c00029ced9a40026c7f815004a0bf5cc6b39f80323119300052780fc8004d80010110015a8803ea04136625c5f3d787ba23d8039dab568006dd4694c0fb7741273dbe482f0080376e6ef000633f87cc09265fe0cbe35b9355f8035333758005e6711c8004e040f4fbe481bdc5cdeee200373f601000678f12c8004e1001020c0ac67fc5cbe189692828035a4d1a8005fe9e0cc0719d1a1a3e5a205c770034b3d9c0005beebc4c0477e606bbe886d0e2f00342411600058f4ba48004e0800a8040c8ed23f43df8578dc00036322ec80064047cc8004e14065574c0a3e67ab2752003487e6e8005a0fe4cc03614a2313e9b6d80020033eddd400057648fc8004e0c01a69c7afbeb97734db00339cfb700056287fcff88494c667e2c1658b700658301f000a70ce890009b10014f08121514fc97c6f53dded006a58198000bbe3169809da17c727d00d35a9f00687768c000b3b1de90009c00015020041f1006ef0009bf2) ?_)
      (Good.of_replay (fuel := 24) (code := 0x40dd793d79bde0e48a7b8036a656680072c0964c0b2810f153e11b88eb98035c167b800698307cc0aa0e6d1e3e1b3b0e3f00359a0430005ddbed4c05ad350dcbe733cc29b003463a628005aae4d48004e0c04c675d5fbe830dc2c5803433dc78005a39824d806a2abf257d3906e91f0067d5aef000ae277190009c2000b710016b081c5f059177bb52c4a42006d8fe34000c46900980e80bf9817caeeca5d5006979666000bcb5f590009c00015020043b1004ef081e147c5457b95a9e58c006e4248a000f9fc3990009c2) ?_))
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x3ea1d34c5fc04455d6ca0030b400c0004decce4fe824228be7f4003017800636bf0a000a4f73690009b2fa1fed75d7017ac4ad3e00c23c8bc00136c7472001363ea99520e320ca23453c40178f82680025b26a640026c3fd04c7b3f3f09173f660032dde8200054c301cc01918228b3ebae49fee00339945f000570a6848004e17f4285fab37e761eced90064e79ed000a6184890009b0fc64ab2662ff263393be00c5be4680014805732001363010b471612fa3623225600d054fcc00165473b3019546f2bef99ec51d6c00d21f4da0016e64d5200138500776accfafad6f55d4600ce9ae040015d7ab33fec0dfc8a9f806061120019784640002a55cd240026c40053c3fda20d65d3efe987fa00032f56b58005429224c00ea9b5ecbec62b203800337c6040005650e7c8004e17f3661956f7e82f607be0064cda5c000a446e190009b0002021004d12fa209fb22f017a0f2ac400c23d8600013dfdc33fd84a61b05f956a494340194aa2280029cd0667efa615ca8bfe96731da00313c283800503b0348004d8000a717b9f7f15618230f9c215005f4b8ea0009cd5e290009b1002b4000a6a2) ?_)
      (Good.of_replay (fuel := 24) (code := 0x802edeb85c7d79606371006729400000b24d8c9feccd3cc80fca02d6a3200ca6c69e00156666f200136101adeb69bcf98399cc9e00d2769fc0017916273006c082deefae34988a000ce7aa2c00169d2ab2001380002a05fba3dc00a5fb52240d700190bb16800299188a60035916369f6761bd8a4019b367b8002bfb57e7fb23e80b7bf2910e1ba803298f5c000542d93c8004d8000a79001010fe906807d37f31413fa7006385cd2000a4ebb59bfe53625909f87ad7f358019680b140029eab0640026c7f941d26aabf48f4ce72003257dfc000540e48c8004d8000b497dc051d5238008dcc601006224413000a1a46890009b1002cf0810a5fe7c37c88de22e10069fbff9000c6c899981f39ec0287b80697172006ec45ba000d1062090009c280b1914b2d7ceaf5b81a0068b980f000b9949c98043af140e7d62d62cc900676439b000b182c09a0000620016e10320d51b5ef7e4a1ff7400d8b97420018677b130238712044f8ea0477ae00d4869060017554b130132e11b7efa0ad4b5be00d0d38b20016901d52001382002a000040840070e30135944800fa07dfea4a00d0dc4f40016eb94d300439eea9cfb0efcc57200ce0a17c001613c172001383002f4ba2acfb24ee994600cdd291600161c0413fe76073729f855e965cc0196d20b4002a8af3240026c40053c205128691f5f11f5e05d401abb9cec00302547a6043e6d8161f20c33ec8401a842940002e68ebe6016fba003df5220e13c8019eac110002cab66a400270400540000810bfcf0c07613f0a6d0d978032daf2b000552ac74fead01d1b47f13607f880063bb007000a478e690009b1fd35e65c1efe4c7ed77400c73289400147da47200136100e2ff30dcfa6215230a00cfd7fba001660d693000d174a24fb49cf545200cd76b1400159d5812001383fddf1db2b5f8f694d42c019574fe8002a03a7268000197f3a9c5c337e7e7d56290064d6a92000a620aa90009b1001690002d12004ea1009d5000edc2) ?_))))
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x206f5db624deefb9986d401b56f6ec00409d3726035c961c4df3066086ac01a4efec80038cf5aa607a87322d9ee2dc3fdb0003db47a0002c331c20002708005402ffb4f89b4f7dfc6d7ea60065ec912000afff609fef7bca6fafc72988d4e00cacd162001570b5520013600029c300d673e53afa6fbf39d800cfb1c9000183b41f2001385fc66647e4dfa8565559401924506c002a0e94a7f19f48f8a3fc8bbb229003170ea800050854cc8004d8dff61a8fc8efc01b48cfa00cbc523e0015868b12001361fdf28f30a1f8e1e9386c0195a1340002a68a6a7f6b95b6133f739bab45803205e4c00052634348004d8000a708010e1001c10c0e3610bfc3dda1da6df0036ca7f48006a5d6e4c045ef79063e8a212a4880341f1ab0005cf9d34c01247f89d3ec242a1db003386500800591d4e4ffe6d10c757dc707a511006668978000acf57090009b00014f180c3cef5267cd6e7f2ed0068f7d52000c2d04f90009c2002b710036b2bfd2d4a4859f9b33a315c0193ea8800029e081a40026c600afefcba5f5f1fda63c019c84cac002e1d876400270bfbef28e5c3f1b924f8c0032b594f0005622d4cc00804c2243ecd56728700336a5c70005a3875c8004e1000a787ebd817d7d7f021ce5790063da4540009fc3a29fe92e17fa2fcdd995c7600c9ed1ae0014f9cc320013640029c30182131864f9b3e9459e00d1dc7d4001932f7d37fe9dc64723eedc1fae000331c20400054199348004d8c034dd81a53e9cc047e90033ea2e68005bf1f048004e17f9f4cc5a77e1390d7280065b8be9000ab810098038fd8bac7d6e6c535e006745b9d000b32c6790009c20014f0002d11003852007d4001126181d6df80e97ba1ae5887006dfc5b80012d9c08981f3d0e6447b8abf83180011dfae5000c063e0881751e89fe7c1140f547006bd0ed6000dab95f981badb3a1a7bc1e3bb63000d51df3000aee035880c40daef57cd6a2e84b0068f8aeb000c2833490009c10015008196e8cc127beaef13d8000ebdaff000ad98cb80009c2002b810036c0004202) ?_)
      (Good.of_replay (fuel := 24) (code := 0x81bd737ddc7bbeea3a680012251d0000aef93f8825a95b24c7b06ece88b0072aa281000dc2d1c9808f6a7ea87d10621bbc006849814000c0445498189f50e9e7bf9a6a596006c3abdf000cb269e90009c2001501806625ee5f7d3d66d0810067c98d6000c3110e980d089ae6a7cc8e233b2000cd8143000a83a4f80009c2ffbb81bc24fba1840f7800cca307c00165a4293fe92698a65f837a1b01c01971541c002b4e01e7f9152c761bf4be6d9f800325208900053026648004d8800a704042d3d366be8d868a2f00341545a8005e4f744c03c60cb823e949088580034012720005b444ccffcba45e177de42c244e0066241ce000af0d3490009b10014f00020320041c100584081a6ad849e7bd8f76a72000f35c96000ae242b881f09bf4c87b83e85acf000e261ad000b116f9880ffd1ac557c9496eb9c0069d2f63000c66bbd9814380a5227c491b844d000d03891000ab0f2780009c2001501002040002b8200a701815d75a7527c724f012400157518e000d4bad9881fabfd9887b7858596700121bb8a000b365a980009c1001502) ?_)))))
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x3) ?_)
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x204a095c551f3c9ea23680053797a4003d0ea8220396267f71f5db6e295c0059e5488004225362000270b000021819ab7d5f47c2677e3970012a7719000dba8cf88147cb2c6a7cb9199d75001415429000ede40380009c281ef53f3547b9488bdf90011cef14000c3f95e80009c100204080903ba07a7e3b03f59b00181445b0013f892c880b143c57c7df0c742c30016b849c0012e05bf80009c080c549427c7dc1148ba70016b849c0011cef1180009c18070c7a2707e868faadd0019af395001565c1d8808b45bd127e46e848e400183bae300143934380009c0e02b1a6c0d1f7ef439a90005b4bc44004c525260002700002d8400878a03a892f2d9f5d53cf15c00560c4e400441d6f22047f5870b9f42f75f3dc0050e4d18004007cde000270602a550d579f80a7c7de0005bc3928004cb3b222032b85b7d1f6e949f53800572348c0048f10d6000270203990e4e71f5f657cf3400564832c0044969ae000270400810800db038177fb893e7c6487757200131494c000e4a2ee88117ecd3367d1b6ba20e00145a38400102d8a38814dfb2fc27cb695975200134392e000f4f7b680009c00015020020400021e1009f42) ?_)
      (Good.of_replay (fuel := 24) (code := 0x807462f9667e73a6e4c0001b8e58f0013c9b95880a20b6cae7e06de189200191519b00121bb8780009c0804b2b89007ee5e2e59b001da211a00171aa838806447ca347ea2a779b1001b715f8001567da380009c18069a62c6e7e95716532001aee6c3001532e438808e4d47147e3c3588480018d4ce200138eb0180009c1001500002b8280c2f9cafa7dbe2983a00017bc953001139a0588082860f107e577670fa00198dce80013ef878880a60c56a67e050c46340017e96bb0012a771680009c10015028111c4501a7d1d4172d9001567da6000f9fc36880d42647227d9ad2cb19001705fb30010e774380009c20015000036c180398a74fe7f18e7c71d001fb5ca50018d4cdf8804cd8fb207ee17746ab001d6212c001705fb080009c18051b0d9887ed496ae62001cc7beb0016bef538806e38039c7e8a2fd848001a8ef3e001501a7a80009c1001500802cb7d3707f4098bfa90021c9831001a8ef3b8803bbf9dee7f1285f70c001f52c600018a41bd80009c1804004b90c7f06589210001ea111300184b062880566f05127ec801328a001c4919a0016749f480009c1001500002b8280644982027ea2ec39a8001b5f07e0015745698807348d8167e8010222200199e337001534e518808d4812ae7e41de5327001837da000141542680009c0001501804e1998b47ede389f09001d304140016f925988059d02ede7ec11e5d72001b52fb40016b84998806e87a1547e8c250d870019d397900158313680009c000150100204280910571a27e3632068f0018a41c000137fd87880ba5baddc7dd96fabff0016f925c00122f24f80009c180786a2f487e72f935870019732c70014dc21d8806b0d1f547e9420a2cc001a423ce00158a46880009c280860aa7687e5331044000187df4c00146ed63880a0599af27e16a3510500174be97001376d5c80009c0001501002b8200420000858100df82) ?_))
      (Good.of_replay (fuel := 24) (code := 0x200aaaadf99fd17513990008bbf230006994d7a200dcc685b9fc79e454ac0082ba9940062bfe0600027060091afd611fd615882a000967f120006afa886000270a010ed8aa41fbe8b4aad8007af13c0005e3fe3220164128c39fafcd45c9c00725e08c0057ad6ea000270600c9f56ff9fcb7002f20008459024006602b0620109fe3699fbf7c11980007b27390005ef2542000270400540800ae0380811932247e546f858d001abea240013436ad880559ede1e7ec8a6b177001ccd4c4001634a3b8806bfd553c7e8e35a63c001b125f80014de5e680009c10015020020400021e180189ebd547f80e100e1002affbc0001ccd4c18c00008600b22a9601fcf76a2f78008dc0c88006637396200899b43b1fd8013e5d80097288ec006d7c1ee000270a0104f69871fc0739094c007b6fd90005fa5ae22014a3bb781fb44e46ff00074035980059e547e000270200e59d2909fc58ffe18c0083aa810006051162000270800810400db00010e8b000021) ?_))
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x2014d63dac9fb330595ec00763f45000580276e201ac1a8e91fa38bb1b08006ea53cc00524a902000270600ce889ef1fcae3b897c0080ff34000672f046201092452c1fc01013be00078afeb00060cba720002702012fd58241fb8697c8300078afeb0005a85386000270400810a0255ff34d9f884222680006821af4004923a3e20172a6cf49fad489aea800718975c00567d162201e5c7dee1f9af295154006994d84005068896000270400540800810380ef2641da7d5e6800cd0016a14e400100d83a880ae7cb34e7de9a9d4400018aff840011a877480009c20015000016a180f8eb89647d3cc80c8a001766e78000f35c938809cd574a07e118e86c000197aa0300122b988880d698235e7d92c9474900173bc730010a8c0d80009c0001502812e54d6827cd4ecec390015eb5bd000e5dfe588191cf95807c236b52770013c9b98000d1061d80009c00015010036c0e081f017e41eda982dee40046a1ddc002dcc99e381792ecde87c0ca8792c000d5b34f000aca1cc881792ecde87c0ca8792c000ca5a96000aca1cc881261097aa7c6a0838c8006a6bae5000bf282590009c1001500820596b3c77b6b7df2e9006f4d89f000dfe06b90009c2002b80002d2181d634d71c7ba36dbb370013436b0000b3a49680009c20043a0004541) ?_)
      (Good.of_replay (fuel := 24) (code := 0x203360f4c49f67c649f180060bf6740041d54022022985a271f8e5c2d40c006b7f564004a0fe82000270a0411168d39f4721a26a4005eb9e90003a99d9200027038184013f9e7c300ce628001492a43000cd79c880009c0000b61c0000860609b96591f089418d7800554cbb400313f67e2072e980bedeeba6fffa801b6cf0fc004923a4a40027060671a5b239ef92ae924401b275ce80039ca412603a68244b5f2b4b4847401a5fcf240030e513e6025f52ea25f41cb4cafc01a1923dc002ddeda268000180005b8c0d3ea4fc83debd34b1d80366e90880067816bcc0a8d9b083be1c960a12803594844800612115cc0572076f33e774c90888034572fe0005c403f48004e0000a80801021001c3877ef44d7cd73fefad0e1380313246c00051ed8c48004d87eb8890ce57f0750eed60063d0ce0000a3db1890009b1809f640c1f7cfee5c06c00687d298000b72bfb9ffd0fb4130fb8a76c58e00ccd9c320015af5f12001361fdf88277357fceef4dee00627e71a000a3d94590009b0000b510021c20039d0003b7181a93012877bd619e97f006ce4d6c00100d83d9e0525b7330df109d78f5c01ac0f0a400305645e60239f2f9a5f44598539c01a11a28c002c92b9e6036eb78511f2f25d5cac01a5311cc002dc6b5e4002708005403ff65864b0afbfd9389dc00cbce75400150ccd5340000c8002d8000340605426a396df0e99e650c01ac903400032e18ce780741561057d2e3950e20067f3e9b000b180b5980bc5ad3667cdf1b2aba0068de244000b60ddb90009c20015000016a10021e20052200053c1005f0200e12100f7a0) ?_)))))
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x3b86e479e2b937cf053600082a641000788b608) ?_)
      (Good.split 2 ?_
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x2feec1a8f037ed13cc793006434fff000ac979290009b1a000065f7c584e1bdff592fcf080189cb33c0028ca3b67f8b41c6643f524ced8d80324570c000569e68cfe5a58099b7f69907e1f00632487f000a44b1f90009b10014e200201180acc587f67cf0398a98000d74db1000a775778bfcf4b5b865f9ef19fda8019370978002b82c9640026c600e8ca5051f5b4769f64019d249700030592664002708005a8400878bfbe6201b6bf1c2c063a8032b44b38005925174fee6b7477d7ed6e5c04d00642a521000a7d78090009b1ff868f2870fbda40274200cc1eec00017828db2001365ff33f34c9df78aecc80001989dd0c002c1b13e7f607ac2b53f7f3f95b10031f06f680052f6ecc8004d8ffca43d1c37de5a5b4a5006620b2d000b9c27b90009b2002010f9917a453f020b8bbc9c00c178c8e0013ca09b3fb496614a5fbb11625bc0190099dc0029dd5ea7f2535fe99bfbd0dc88480318454a0004f3a2148004d8fe85e6f63f7f3c366bea006372928000a5143e90009b0002012002b4180a754a8ce7cf631a48d0068974f6000cfa8ec9ffc15821c4fb9b40840800ccb1d7400161354f3fb3c6dc96dfbbeafa078018ff07480029d355240026c68000197fe74926d17dc686abe6006669cb0000adccfe9fd7b940b60fe03a1e79600c7b59f600148f84b200136340000c8005a4000ba8400e78802a703d94dcf498c1532b1f4a002f642178004e0c3a4fe665be70f7f5d11870f006339ca8000a588db9ff27830a62fc3fbeb4a200cb3b40c0015df2853fd285c1459f9b87298e40193dfd6c002abbd7240026c3f76434c1d3f6865a12f00321aeb5000536d55c8004d88010097cd1c968a080fc97c76f0060c89920009f5da890009b1fccd48ea6efeb98c127e00c6749700013d87593fbed44e159fb04f837c801914db980029d51f640026cbd9a0f4eb6414e00a029002f69c6f0004bdc71c8004d8801008002c01003198f7381b4ca3867e0715f1005b4747c000920ba690009b1) ?_)
      (Good.of_replay (fuel := 24) (code := 0x203544fd8cdf30f81a0b001a4d25700034b48ca6ff689e9bde7e4dbf55a200653b20e000b2efba90009b1815f366c387c29f8e6dc006b67703000c918f490009c20016a0ff08630934fc60e2dc9e00caf32bc001648ec53fcaafcbf91fa3d02c2540192d4298002b67dba40026c200aa47bc9df5f81b740c019c750d8002fa9faa400270bf750ab486bf69ae10848032187eb00054ce96cfcf234f67480dba97ad10060f4df5000a119fb90009b1ff3c0342a4fc29e40cf000cb6b60e00169845d3fc53799e89fa99574cc401921df34002af88fa40026c400538800ad0001338605b859e819f064cadc9001aeb9d48003b5484660630707981efdcd48cf400383d520002b4f33a20036397259f67566aed8019b383e0002ff9cbe6065f449909efa79ad7a801b2119f00032c30c2400270800540400810000ae0bf17b55d343fcb10003080316d147000511b35cff407478987e784f034f0064e32cb000adce2890009b2f986763bbf0216b7cffe00c169fcc0013f3ae72001363f5cad551ea01622999e00186b50840028f01be7ce2d9adbcc202c10e05802eb19f30004ab5cbc8004d8800a70402e33c6a8bea3fff6c68033d635d0005cb2f2cffcf64127d7de02816e300662d6f2000b36c4190009b080e3dffa207cb3897e4200696a121000c4fda290009c2fe07f38118fd7042f7c200c8c9df400154ff7d30037b956e6fb1bd5b53200cde981e0016ac4133fe200d3d71f8b1835f80019609820002bb3c6e40026c00053c8008087f9eb0f9f8bf3dc7798780326e4b28005718524fee22ebc2f7edba8780a0064215fc000a665c290009b1b7fbe6216c4bf1c2befd70032b44b680055b23c48004d88005b00006897d1b4d58c080b1d57c3100612e3f00009f386b9fdf673a35cfd82ad581c00c8a67e8001520a813f7854c0b49ff9b7306040189633000028f9dd640026c0005388008044011400022148030107c3a3c9f8ac2a6d48b96802e1e8dd00049ca7ccfe0eff7bb87fb7b12fb60062a39000009dd2809fd980f11dafde5cbbdbe00c7ec51800150200d2001365f659d8a85a00cf87569401878d3c8002727b9640026c7d7b05c62d416cd22f5c002f487470004dd99ec8004d877ca16a03585f1fa66de005bb581400092bc0290009b10036720041a1) ?_))
      (Good.of_replay (fuel := 24) (code := 0xf6b856562304e84b4b2000bdff2e00013ba4e73fc93322e01fa5620ca240192a2420002ac498e7e8b5e7831c05b3dfa0a003093e6c80050ef90c8004d8dfec08dfe38fcad32e0fa00ca512540015d589d20013620016c5f74c03901dffd67ebe4c0189076680029539de7f9bec3f433f40b4dcf300326861d000589e50cfe383c85807f8cfb02d50062e93e0000a768e690009b10014e2002010fc0089e3dcff8dd65dd200c5165e00014bcdb73f11d8ae7ea06222124100180526e400279e0b240026c00053840166cba3a1e4d3ac48e3e5b0e002cb81448004b4f5748004d8fa84976f908349de32e6005e1bd560009692ef9fb28651937006c69747400c3bfb2400142b9753fb421f65e5fbb8b75c40018ffb7e0002b09a167ecbd845ebc0194f90dc0030f298200051159cc8004d8800a717bf2d0496981dd8e6410005fad26400099150a90009b1f9d91ec59501c2cdd3e400c1da32e0013d6b613fa966904b9fc6c78fa6c018eb46e8002a1ffbe7f21eea4e8bfc07534e900317ea410004f3106c8004d8fe7618dd7d7f4caf3ee0006355f19000a7162290009b0002012f333f7e76b08608fdb1a00ba75e800012a56412001362006ce000c665b3bacc78e6400abbc5d001570b21800224de9e40026c401e643b86e479e2b937cf05360007f19ed000788b6080009a1) ?_))
      (Good.of_replay (fuel := 24) (code := 0x3b86e479e2b937cf0536000835294000788b608) ?_)))
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x3) ?_)
      (Good.split 2 ?_
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x1feaf191abd7f1130ae350063bef0d000a6f2f59806502a8c37d3ea3c8330067c6215000b3ca929c000087fa75567813f34a1e66a803280f3800054e931c8004d8000b497d68e726ed8062949c8f00619ea79000a148b790009b0f9e417dcee44debd8019002c855b7000473bc5c8004d80005a8c0b3c2dab43e104db5240035c76680006051174e00004300fe7d1168fa4419ddac00d02ce720016bdb0f340000c4002dc204fa34ebddf13a9f2b2001ab4f10000335e72e780b452e3097ce7eec2c10068c2ce1000b6978990009c0000b610016a2ff063303c2fc6336b81400caee260001596e7f3f82082d429fefb2f89a0018a60a2400287b79240026c60276c73159f40305f13001a1de780002e0971e68000185fbddeba156ffb196a31000c4ddb9c001483c3920013600016c20030a4005d61fd6b4ebee380601e6f2f0061a23a3000a2d1c390009b0000b51006d7200a8b0) ?_)
      (Good.of_replay (fuel := 24) (code := 0x40eeb7ae323dcd0dbf01000967f1280058201cc702f1f2ae76f819c9eae600d7c8290001abea27302f1f2ae76f819c9eae600d7c829000192bc8d30197119202f99ccbd8a200d2259740017930752001382002a01036ba5f6c0f78f4eb48e00da5c47e001ccd4c72001384005700005a430331411804f7d81fc3fc002affbc200167951f000138502f9a4e380f81114354200d7eec5a001e300973033fb8e4caf7c17b3ace00d960ef8001a2102b300cb1e80bcfa7c15958600cf8f9000017c16612001383028c90f336f88bfaad3600d5eb868001bfa553200138400408101e2b52e5af9493fb06000d3380440017d940f300eec27a62fa5542a05200cffc1cc0016bb1fb200138100abeda422fa9dff39ba00cf32c1c00163b2253fcb6c24011fa309424fc0192ecf50002a3039a40026c00053c6049310daa1f1adec595801a9993a4003354f46604a94db00df1951a45e001a9f5ab4002fdfd466015300f435f54143ebc0019e573d8002d67b4e400270000540400810afee899ad437ed4eb0c3300642e0cc000a7c49f90009b0fb4d929a5f00463c337e00c3f8d6a0014208c32001363010ed2c668fa3243993400d0602ac0017662ab340000c3fc809d76fbf11e55db00032ca86d00056956cc8004d8800b51001758003eb0c0ce83b49e3df1fbd96e000895deb00056e712c40be2187693e049636620035fa4838007533b3cc07d2e4b703e4d524b728034df07800064112e4c05b498217be72bae5950034653708005ca8a8cd000030000b71811cce83737c745b250a006a45a9f000d5136390009c20021f0002d3100387200e450) ?_))
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x1f6efdbe7ff86c3196f90005b1298c0009a1b5990009b0) ?_)
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x1f1073ab26206389b3eb00180368e800279adba7f8624d893bf57b0523e00323aef7000535d28cdff0e64d66efc5a7e5bde00cb00fde001529e7d20013600016c5faddb9edf9fc21e2aca0018f3ad500027ec48a40026c7f04bc9ec53fdeb3d6b980314d31a80052542cc8004d80016797823c834c0859b98b86e005bfbe7c000932ca690009b18082a61a047d1e557b00006821195000b758179a0000610185ac962cf9aff3422600d1e8ef00017f4df520013857fb7f874b73f22fc94e58032a5c56000541c4d48004d80005b0c0a5ca62963e2005c2ab003586b2380068225fcc06437b6393e68e7ed16003483f820005f5e2b4c026f042f23eabe3cd470033c0d9f0005b6d3448004e0000a808010215fe74104ea2fcfe34156200c9aad980015504df2001363f88e2ea015fe89b37708018b180f000289a35240026c601c0688b2df4ca403e1c019f9ee6400308f6067ff4108fb8bee2cf5e07803335fa3000581d014ff0dea19b07eada9f7ca006479331000aaa28d90009b00014e1002022003830fb219885e300736399d200c3b552a001436ce3300432bdea4fb0f790c4400ce08db80016080793fba1e47131fb543507480190b7310002a0923e40026c3f559764153f8aa46f4b8031dbc9080052196a48004d88010117d6b51e5ec80601b34f80061a23ee000a14f4890009b000368100b702) ?_)
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x204ec8a25bdf149ed4e4401ab13ae400407f9a6700002180fcc700f17c97f6c8020069c7491000d19bb3980a21c51c07cfbeac1d3006886154000b91b469802124fa587d883689f5006703376000af685590009c080c2cba4727cd80559d20068f452a000c1e47690009c200204181388d97087c555f248a006ab9c61000e46b4090009c2b010d1b755efa342385ba00d05ac0a0016a14e72001385fedf5d07b5f7e570ec7c0197ce15c002a9db6640026c3fd5bf00652fe24be10aa00c779a000013f290120013600016a301e9eaa228f94143885400d3532220018aff87300d0486a2efa7676d8f600cf9f1f000164616930193656758f9a0d792f000d218b6200173d51f2001384002a01d0000300001d10023920048810080c0) ?_)
      (Good.of_replay (fuel := 24) (code := 0x20107b0b191f592fbe2f8019d7cb04002dafb8268000187fa90d9af91fc72488ad4018eaa0980027ddcde40026c0002d460313adff01f356baf5f001a3eec3000305fb3e700002180546862a47d50b066e0006794cd4000b57f439a0000620016e00030a5f8ff6a6439fe144fcd68018bd96680028a534e6ff1b11e6197e9fcbfd980064944e3000a46df190009b0000b62fcca7f010afebc72d86e00c66fa240013d7f6b20013620043810185887b1cf9b01afe6400d1e8720001987d7d30127823d08fa1746953800d0aed240017f13e33009289398afab98fc85600cee8a600016473e52001382002a010382fd2558f7748d8b2400dae8d8e001adfd5b30171e36e56f9c5b6179800d1a4fa800193293f2001380002a0500c8c87e90fa7ea04dbe00cf888ae0016ac8c1340000c203022c2231f369ff545401a3b2284002fb309a6019a5e3831f4f3ac9fa8019f2b8e0002d85c4a400270000540ac0220484423eb13a53220033b29e100058290ac8004e17fa54b2bfe7e0d2bc25c0065c6f4d000a728a890009b00016a1003a10007252fc6e36ce8ac2747765af002e49f1a0004a0fe94fe82895e1a7f3fb8c4f600636c721000a4952290009b20014e0001681) ?_)))))
      (Good.of_replay (fuel := 24) (code := 0x9dc3723cf15c9be7829b000407f9a8003c45b047a7839a2cf83561168cd005e0f6be000967f139fe66dc22e8fd0c29067a00c98ec28001427e053ff166657edf7aa913ff4019854b00002affbc640026cbeba8a0b1d402b0e740a0030d866a80050b4f348004d88010097bff512fc881d10223a6005fbc282000992d0d90009b0f7fea25f9103a204474c00bf78504001325a1b2001362008345800010f30be73c4c8a6cdcd1180058a089a0008dcda990009b0005992) ?_)))))
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x1ffa8655a64000000000009b25d21a0065dc1199fdf8a7858000a91bcfc0072f783e2005283a2a1fe44e58ff000b1e74c000799ec3a0002708005407fecc381c0800000000001008c0630003997fe825115b0000000000025afd85680155c21b87f91cad7430028c83ed002023703880264dfa327f55bace490022fd8be001bc2d2080009c180170804d27f8853c7c0002ac708f001dd175388018b9d6987f81cb2cdc002a0577d001d465c180009c000150280126706a87f993617c8002ec49d3001ec9e6380009c20036c1003f708047e75abc7ee9119690001fbb137001646e22880396799167f14577ce20021904e30017b149d80009c2809821b2707e1660b3ce001a73b480011dfae280009c1802a76a5467f417ece3000253ac3a00191bb198806b5727027e8b78890a001c031000014523df88056edd90a7ec19c2a0b001d926b700158b85d80009c2001501002042804ce1fd247ed7001c4000201180f0015629f1880b536451a7dd433530100191bb1c00110d14780009c18030bef7647f2e58fc7700236520b0018835c088029591bf87f4b4a6014002293bba001b08d4588042302db07effa08c11001e893f00017f648d80009c10015008071ca1af47e78f53874001bf08140013c78ee88065ae9d3a7e9f8f60aa001b369a400156a2d1880963f7e747e29d6a3fb0018720b800134753480009c1001500002041004202005880009c01) ?_)
      (Good.of_replay (fuel := 24) (code := 0x3ff610cfca00000000000140a0a5340076466333fd5b2ba56801714ae880113241b4400cdb88a33fc00bef70801406da1800ef2ec4c0004e0c007fc11f43fd19652c480186e54c800fdd89a40004e1001020ffde5f4ba60000000000021904e06000732802a7c56bc7f45fb23d1002332a86001a486ac8804305e7027efacb5b1f001f455e7001754fd680009c180216314447f64966169002572f2d001bf857e880345f932e7f26993803002157d870018e458d80009c1001502806556de7e7e9cee4ce6001c0c37b0014e448e880933d6c727e2bf1bb7500195e1c30012d9c0580009c1804eee9ece7ed90456bc001df6b1c001656f5d88072a2fa047e7af3a69e001b255c5001432f9a80009c1001502002b81801a93d1ee7f7cecbee80027b33d5001da844f880297691c47f49567a2200236a526001a73b4580009c1801b4bf7ce7f76949df50029f387d001c030fd80009c2803e43d4ae7f08b610d3001fe12bc0017c9a2c8804f21c8127edbe24381001cec9c8001701f3a880666ee5867e9e9905af001ae978a00158c33080009c00015018031b41ba47f2eea1db90021cba5c00193c4fb8803ea927be7f0a888576001eb3dcb00187fb8d88051f733ce7ed49722f7001c836330016e56c680009c00015010020420042010063c200bdc1) ?_))
      (Good.of_replay (fuel := 24) (code := 0x800dd1cc187fa94793b200364e39f001f4898488033944d547f1afbfa1a00260f778001690edb80009c18008705f827fc45e5da9003cf920f0023ae567880211940d07f5fa36ed80028c2c40001a3b63288012bb31ce7f9b07209a002b7610900206422088020eb84067f663232930025986a9001c109de80009c1001502002041002b82800f86f3127fa28984780033b0d98001ece4bf88009f6aaa07fbd6c26d900391ea610022cbe0380009c2803c13cefa7f032ad7210023ae56a001616a1688028291bb67f48fc98f30025e135c00196a4138801fc9213c7f668d18fb00281414d001b1411180009c2001502002041800e2b68407fa5de5ccb0037a3285001e6c54488041033f9a7ef49106730022cbe060015b4a9c88028ec3be67f43a964fb0026c974b0018bbbde80009c2001501002040005880809386717e7e1141b549001c71c8e0011178f788144cec6e87c99d9cd6000164cc9b000d74dae80009c1805cfc76d07ea8f1410d001eb213600143646688046c28ef47ee80578ca0020f25de0015c5a1e80009c280bbf3abb87db6e511a1001a21bdb0010274d980009c1002042809028bffa7e0cc4ec98001de5d8c00109d4328813f6d8e787c9146c6f2001754fd9000cfa8e980009c180a0612d587de78f35f3001cbde1200103b4b8881626321d67c553712d0001646e25000c9896e80009c1001500002b800063c1) ?_))
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x3ff831faf50000000000015bb08337fe7edecba000000000002592ae66800be7ce707fb358d43400375128f0020f25db80009c000127180028a7a767fe49d0a1a006194c3d002b381d98800494f80a7fd5b323cf00536c541002572f2a80009c0001502800f90fa6a7fa165a24400348697c001e6ad6e88018a547827f7f931137002bc9c0e001c625d48802413fb047f5c25f40c002436f4d001bbc28188032283cd27f2e8fac9b00213eed200197aa0080009c180202ece1a7f66f498570026ef49e001b8e58c80009c2002040002b81801aa4db387f7bbba647002865662001d32e45880233e39ec7f5f473bc600243de82001c075cb8802f0031ea7f391e0b8500217b536001a21bd880009c0001501801467e38c7f93a6f977002b381dc001f455e48801f1e5c487f6b7384930026d72b2001c0c37880009c100150280338f219e7f2aa222ee0020d1f0600196c16388048dfb0fe7eec0c0f16001df714600173bc7080009c18045d26e927ef5130e83001e2ae7b001796dbd88064070b027ea3861fec001b684e200157518b80009c10015008026df63a07f5346925700233909a001b684df88036db7e607f20c7619800203200800191519880009c1803544a39c7f25e879e800204e72800195e1c08804c32f61c7ee36f6238001d6485e00171d16b80009c1001500002b820058810090c08009f767607fbe0984b100382db3800233909788013f138867f917e39e0002ee59de001da211780009c18007b6ffce7fc9976fd8003bd4cf50025a022c8800f602ec67fa51b3ea70032017af001fb5ca280009c10015028012276d2c7f97fa05fd0030dd8cf001df6b1988023e1fbae7f5a75c6b00025a022f001aee6c08802947815e7f4bc2a09e002271fd5001b255c28803aee87ea7f151461e9001f60bdb0018c514a80009c1001500801beda39e7f76d5af990028073c3001cc7be8880273d5a647f4f6b25e0002495882001a6d12a80009c00015020036c1004200006f02013981) ?_)
      (Good.of_replay (fuel := 24) (code := 0x3ff124f3df80000000000117fbd4b400c8d143e3fbaf051de80180b872000d23e80c0004e0c00590e6563fdab64721001d2b4440010546f24401372b7b83fa208919e0014e2afc000bf899e40004e0800a807fe8d5578d00000000000260f7756800c3c2c867fb00fd0b80038da812001fed3f38801748e57e7f83d188d5002d2851e001c71c8b880116370fc7f9c44343100308b444001eb213380009c20015000020410028f28048faabe87eda2c23ba0022430cb0014ce71c88030d221367f267948de0025ea2880017358b180009c28093de11e07e1233439d001c3e6fb00112bbd3880504c1f767ecee5a7c0001f5a4cb001554888880775010a07e6806a973001c0df5c00133f75e80009c00015020020418079f712547e589db738001d1a87d001277d588805596c7747eba7d8315001fed3f60014624f880009c280e20058ce7d56be880100199ca48000ed520e80009c1002040801ba3b59a7f75b43e86002991445001c0df598801fdf6ce47f6a34eeb10025ad275001c721ee8802ff9ddb27f34d9642f0021e1cef00199ca4580009c100150080138531907f9592a1f6002d38602001ec64aa8801c8b30827f72ed00ae0028df511001c03bda80009c0001502802e5508f67f39797a0400227629c0019abf5e8803f1e91207f0617d56f001fccb580017ae7a180009c180454790107ef50092a9001ec64ad0017464fc880606044be7eaae68b79001c324870015532ea80009c10015008020a276127f675bea0d00259206d001c324848802c7c4abc7f3fb1b66c0022af69e001a086ba80009c1803164a7d67f30b094fc00217e9fd0019813be88044b87d267ef6f7d7d1001eb89ac001766e7580009c1001500002b820058818035cbf0a47f1da1f2e00022bff700017c047288044eb38067ef03365e600207c95b00164cc9880009c080236bd4747f5c60613d002592ae9001b206a6880369c2f947f1df4d0970021a4a5200183743880009c100150280741cab5a7e71b0a459001c03bdd00138921f880991f47507e184be7140019e3d220012251cd80009c08045b904ca7ef4aa6bd6001e6ad7100176fde788062a25ab47ea6388ff7001bbc28400156274780009c18070ee12ac7e7af448e9001c075ce0013cd1ac80009c00020420036c10063c000f602015001) ?_)))
      (Good.split 0 ?_
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x8197fbd5ea7be9b6234b0012e6787000ada2188bfa6b91206dfc993beb8c018e64a40002b30e0640026c68000197d918d74a78038eb906b0061dbcfd000a083809fd3d7c9ed8fe4492205e00c740a060015831d13f686f6970600a1340ebc0187d284000283294a40026c4005388008046dfd64be1814fe1b88526e00c78a3dc00157edf3200136340000c8003444003b0afe9520566d7f2c54146c00638e7ec000ad128890009b1a0000657f62d46b113f7cc95b6b8031f4f1480056c050c8004d8d000032000d10fa9aa46a7300fd94dba600c2ec22a00141ba233fa6fa8d901fc94f5ad7c018e6c3b8002ab89ce7ed55e4c0e400f8774e900310144c0004facdb48004d8fecadfd4a17ef41bce6a0063f3edb000aa94239f8cd3d897f02d2140a9800c07809e0013de1f520013620029c0005684006ce36feb09113a67f0fa76cf00063c1b62000a97daa90009b1a0000657f59012b503f871292f70031e237d000544e5ac8004d8ffc32121857ded49390500660f178000bea0ea90009b20016900025210026d2007be000bc4181175d7f607c7a6ad071006a2fa46001690ede90009c2) ?_)
      (Good.of_replay (fuel := 24) (code := 0x817764da207c0eae7fc30013709ef000ac93888bfcd6ed5d7dfa0e96f988019331114002bdc87e7f61c047dfbf7deaa27a0031f2df200056afa1c8004d8000a70d000032fb858ff37f000ca87ff200c450438001480f593fdbe49b52df9197613d001952ad8c002c906b67f4dc568c3bf92d086848031cd2ef00053c140c8004d8fed6cf0a847ee798400f00640b155000ae64f29fbd6d21016ffb8ea6a8800c4d232000146b1cd20013620029c0005684006ce302cf5c8fd8f840db4fe4001d45c340015831cb1ffaafb07b9f70b3de6cc0199caae800301eebe6ff0fecf7e17eab8b7d8700647d528000afb46290009b1000b60805f3b5fb77d44ecf0910067b4d56000ceb5b090009c20021d1002d12007ec1816673c7627c21d08ede0017f133f000ac268280009c2) ?_))
      (Good.of_replay (fuel := 24) (code := 0x8026ef0ddc7f31a54481002fa35300015dbac38809ad6ae4e7dc948ea6e0020a8de7000ef009d80009c1805afe5f607e39a3ef6f002e430cf000f3c02d80009c0) ?_))
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x1f5c954ecde0163b34cb80186b2ca0002b2170e7f587a0b13bf879fedbe8031e138880062f39d48004d97c52b96db7817d1b08d1006022d65000a17f0690009b1fc61d758f6ff2921f07600c5b972c0015e4f693f4486c477a02eccf97ac01848520c00296879e7ee699eaa0bffdccbb3000311c4f600058df1bc8004d9000a707c8db21b6d81419179ff00606e4a80009f1c2a90009b1bf6b792b94e006f416b3c01881dc00002aae3b27f679d102c3f77c5dee98031fe2c48005b2ad748004d9000a70800b49740a9bf409897f6937ec0059315b60008eb55f9f8af3de2ff02f056842400c05204c00133b66f3f625a9a522010511f9d001873dc1000294043a40026cbcf6d69a9e41ef2a7014002ec45a80004ad3c448004d88010090015a08038086afd37abbf91c012a04c0055030f20008804e590009b1bf9947f0bd9fd7969c744018cde630002e36fce7ecea2b35a401672138e0030f6dff800546cb048004d8fe37ad3a7b7f8d8fa0340062e8483000b026e69a000065f3f96b30da033d3b068c018416bc00028179067f280955cdbfba1e7cea80318941c00054fb924fe7ffc9ea07f426137dc006367d0a000ab14f99fb397c9f5d005addbcb400c3d9e0c001474dbd20013620029c0004024005682007041fd6d2cebadf96f898c480194763ec0034661b640026c80166c7e04943b2540e390455b802fe404c0004e5119cffa464b5390000000000008429a27000731fbda373dbcffb569743600c4d7b4a0014acac93f9b601962dfd568a5300018d1a190002c0c97640026cbebbbefffbc029d1f2928030da3558005155f448004d8fe1966f6537faced64840062b4f13000a6f0da9f87ad2addf032528399c00c010534001334d532001363fb5d7470a1fb9c0cd9a4019030a9c002c4fe067f06d60c043fdc8819f7803150adc00051c9d2c8004d8800a710015a07af4aaa71582db024a26005e8f738000974bec90009b1005802006be100c8c2) ?_)
      (Good.of_replay (fuel := 24) (code := 0xfa33f5e70b01665c9a6000c258c1a0014e3e4d3f973641e4dfd9bd845a4018ca3c7c00306f09240026cbe04313883c0e3f3b586802fe38cf0004ef53948004d8f70dc8f3c5726f9e0a6c00103da9c000f116c10001343fecd1d1609f7f8f258140197a1e68003dbd8827f3e23503f3fa31fa70e0031b08bd8005b34e84fdd5998a6f7ff2f2d6e4006245fe4000a69fc990009b1bfb087bce55fbf51ea09c018f8c618002c9958240026c68000190006890011b8f92f967d45849815850f005cdbb600009893ca9fac9fbd46f00cd2ac09a00c331b6000147ce113fa7db41371fc864a3130018e86550002bce91a7eec055554bff8374ebb803124f2c80050edca48004d8800a717a106a3e3683bc3ccd4a005da9c2400095dc6a90009b1002b42003671006692) ?_))
      (Good.of_replay (fuel := 24) (code := 0x101367124d8fb293f6a640048de326001b633ef1fec257b15df804747bc0019787ed0004b563d6605cdf35549f07d6d0dc0005b4c8e4002e4635e000270bfd587f96b3f0381a7cd0032ea5c50009c3873cfe06d51a8d000000000000c1bc2160007320012600028d1) ?_))
      (Good.of_replay (fuel := 24) (code := 0x8108da90547c90994f74001df9a74000b0e7a18fd47bf5950fe39d9954000c753c0a001b4d4333fcfaa0dcd1f9e8d77d0001937d450003b7771240026ca8000187ccd196a678101596f880060c2444000a63cc79fca2c2443afee5c3020600c6299860016fe3853f736836181ffeca4bf240188e52f8002898df640026c400538bf1ef6287e3fc38a6a4880317982a0006302a1c8004d80015a0dfe2e51dfacfd47d6fac400c9186e0001ac109d3f93d95b3b5fdd3c3c99c018c45538002faf5da40026c6ff2f839edd7e8a37abe50064bf174000ce0d6490009b1000b620021c10023720068418094bbe3267d0a90e8f900236773d000a6f74d80009c2eff25e50c70b894eac9600b7b4692001378a5d3f4a97b0bc60289e42a6c01850e964002a9bc127f2d52c443bfb49ff6d08031928838005c8c6d4fd96f0ac2980336416390061e40a9000a6ba5790009b10014e2f508a8b83b069440c73c00bc3723c0012d25072001362005685dc3723cf15c9be7829b0003ddb560003c45b040004d0ff243c02d67e9620bf1d0064a7624000c7c2af9fce870db94fe9d4747a200c6a522e00169937720013637fa496b990bf3789f6cd80327afdd800616c8fc8004d88005b17d4a24227580820a4c3e0061716f2000a411ec9fd6c33f91afe13b9ffa600c7985e40016322a93f843de67e1fed69ef6e0018a9b5e0002890f3240026c400538800804603a5378a91f2b6225d74003cf00c0002a326ae3fcbd6598e3f0dd9211e8032d365b8005f885ecfe69dcfdde7f596c07b2006340078000a8c03a9fe3d4ad17cfd380c9dac00c9377640015e795320013640029c340000c800870400b40bca0e6f98e42432b9d4d002e75df40004a56324fd676dfa58806416ad3600619c77e000a127409fdf3bcdab6fd8588353e00c8a108400159bdb53faffad7ba5fbfe5797c0018f7b868002b6886e40026c3ef9db1778bfe9f1d41480313b4d10005057c5c8004d88010097a06c7259e83c5b357b1005da08ae00095cdab90009b10036720041a100b4f200f801) ?_)))
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x8067ed690a7e1686b05b002b7c630000ee0bc988024c054447f26b342fe00364e0ff0014a260e8802f9587867efc59e5450031f9ef50013709ec80009c00015028180bf4fba7c0418137a0013a69d8000acded7880a3c60e267cfa18191f00688b8e6000e410d09806f3baa507d33826f920067e512e000c5273e9809644cff77d08e2eba100685f830000d0b21090009c2801473fb0c7d95e9af410066e0a11000b279ca9ffada5c896fbb061565200cc8010e001584245200136100bba35642fa8cec7bac00cf6140200179262730080f39246facca0d48e00ceb60f60016b38b92001380002a040056e00083e3019c5b4f60f996f8128200d238348001f9df712001385016d173a50f9cafbdae000d194a9e0018cb33136026be9c16df40eec468c01a1bb128002ea6d7a400270bfb10d9e1fbf2a545d4180329650600055a2b1cd000032000b60001851fe5eb53d20fd14c5f84a00c97d8140014e704537f851798173f58cbedb7003238c9580053651148004d88005b17efb5f0fa67ec12f7e650064538a4000a887449fcc0801e6efec6d895b800c65dea00013d631120013620029c00059e302e9cd917cf822fffab600d79fb38001b324c5300778e7738fad6cebb5000ce9b45a001721f07340000c601e8adaa91f49e59add801a01ab6800307ecce400270aff8ed493e57e251e9d0e00659227f000ae03a690009b1000b60002391002ed200825000dc418172a6def27c14b7fd6500174db95000af093188186ab71247c28f0b7020014a2611000cb8677882090723fc7b6779e619000eccb2c000b241aa880cd4ceb5a7ccc73b735006919020000d3d29590009c18143f5935a7c48986d350010003f7000ab126080009c2002041002b800036c28095998ab47df3b6aff9001e9bf0e0010003f48811d9d1dfe7cc0c596fe00192292a000d044bc80009c180de5634a07d565b14f0001a47d04000ea2e17881a59ae3d07be1923f370014ce71f000b8524f80009c1001500002b82014cc1) ?_)
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x80d238bbf27cc706ea1f00692a6a4000e2bf3d9ffb5bd52e2fba7b3dc7a00cc9472600173626b3fe9a346a3df82f50ae50019727cc8002c548367fc270cc0f3f17db094e0032bd95400052bbddc8004d8800a70402c4c46ae3ea611cf6d8033d091d8006392244fff2d1271f7dba22c7d7006687866000bd168790009b00014f20036818097f817e17d07067c8800686501e000fff81b90009c280d42f3a297cc4dcb8f4006931660000efcf1e9ff348e0896fc31d7e78600cb59cf800162272d340000cbee05f4669400436722a8031127628005153354ff607ee2d27e565e27d20065290e7000ab98c990009b20014e18117c698e27c79f5c9d0000cda8ce000a9e8798801ee879427d8aa0ddb20066fd14f000bf93a790009c1001502003841004380fe58603f74fd1b76253800c97025e0014bc7173ff4dc8be4df76f3e85a00198de3f0002c94c0240026cbeecdd6c7fbff75896018031264cb800514364c8004d8fefedc67f17ebd83917200645a944000a5fcd29f1cd8c4e6709bdc681e000b939684001285bdb20013620029c100415fe724fb1169e33600ce03ec00017d84e9300a6771726faa3ee435600cf22b480019663d12001385ff1f80aa6df7a0d2921c01986b264002b8466e600ee493589f5ae82cd1c019d34318002e671b668000180005b9000b50dfed7d30528fc9480f68e00ca84fd60014dfb31200136300cd2d1e20fa79d87ada00cf95c10001777ef5340000c4002dcbf1d11cf9cbfc580e39f0031764130004f239bcff5f0d288e7e57e65145006525dbe000a8608090009b20014e1002eb0005d52f9c8c4fefb01d36b0e7e00c1c3c8c0013fd0073fd32bf36c1f9ad72fa8c0193f6614002a611a26ff7c6cad997e38b4ea33006567cf6000a818b790009b1000b62fe4cd3a44afd27a7eda400c957e340014c447b3fe63ba4b5df8696c9fa80196a6fa4002bac1a240026cbf57d8ec8e3f884875d98031e0087000518424c8004d8801008001c117c342bcf8f819be19109005ffcb150009e4c7190009b1004e8000e541) ?_)
      (Good.of_replay (fuel := 24) (code := 0xfc6eb43112ff1bcbafba00c5cf7340014186153fc73dc4ef9fa7731082c019260f34002b037a240026cbb4e10383843897aa600802d6b7ec00048abfe48004d8ffa160b3487e11596aba0065bda93000b6e9ef9bfca48827a5fa43d3c4cc0192c69800029dfaaa40026c4002d83ff51b7ec1bee1b0a8cf003338a7500062c32f48004d97e693c72697f5a131b7d00633ee960009ecb0f9ff1e63ce32fc49766eb600cb26018001587c452001365fb4d7f757dfbacc9a5fc01901195400296364a40026c0008044010d4bf675a3964bf780bf1f30031fdaad00057fc3d4ff57e69bc77e5f7b3ad6006516185000b8f9a490009b2fd04d8e7e2fe7fadd3d800c6d87b00014f08a320013637f8694a1083f573a908200323bd42000581351cffca427b767de5a72336006620af8000b8c8f690009b20014e1001692f6f54a6ff104ab88b5c800be4356c001306bbf3fa9c9dd5d9fc65fc486c018ec00c8002a326ba7e5eccef0f40888896ab003056ba50004d5790c8004d8800a71001008802cd879b7d1f249841318d118005d5660100099741790009b1) ?_))
      (Good.of_replay (fuel := 24) (code := 0x1016e66b858fa9b07539200449b0a0001a1285910188c9d1bcf9ac85ca38002650bfa0014fec5f17fbc54fc60bf1e5a33db8032afa0d800590160c8004d8d000032bfd571be74df986eda44c019445bd40030e30fe68000190005b08006887dad76a775000000000000a71d5e6000732002451817ce5a84e7c21deb25e0015dbac6000c1051480009c2003ad1) ?_))
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0xe7107a890913f246a6fa00b1cc3740012af0593dc3723cf15c9be7829b0004179540003c45b047974ae30dd8454b90c78005d191d800094f4fc9fc7143afa0ff1923d8b000c5d3d7c0014deea13e9413348220df5a73e7001779f2e000258feb240026c400538b529f5d3bf492b62be80002a62a4b00043d107c8004d8c000031002cf2003810) ?_)
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0xfe54a51158fd1f66d96800c9684bc0018472d93fd84ada925f9569c907c0194aa3340033f14da40026cbf598bba3c3f86819e0f8031e33dd00054cd97cff1ead76707e9bfdcfd700649bcbe000b6851790009b20014e1ff7103e3bcfbf14b823e00cbea47c001e36da33fb79a3e469fb7e7944d0019067d30002ea4a527f9e86e3783f3df3fc9c00326df11000656aec48004d87f3cf1ccdb7e7c058fad0064dba64000d521f690009b2002011002b40ffae6798a6fbaf91887a00cc81f80001d5b9933fdb43443e9f9242b95a801951431c0030dbbfe7fe7a069ee3ef026ecdf0033168ba800682c7448004d9000a70d0000300021c2fba7893940ffe9ac0ef200c4862380014206b93fbd8517b89fb1b0151d8019123a18002b560527e4f3f54bec0984984d88030421f50004d3698c8004d8ff736eec0b7e424370e100655369f000b9accc9fd6f701714fe10575c4400c79e81e0014c6ff320013620029c4005685f939f3b97dfdd789d168018c3efc00028fae827f5e4add973f8189de0d8031ec41c0005772d248004d97e88ee71007f390dad4400637819d000b2b92f9fdd6a374c4fda41f972e00c866e22001791cad20013640029c1f8406e21ddfeda2d86f8018a95a380029d5b1640026c7f8fd3e0a3bf4d7ae07880324eea58006331be4ff935514f57e2052e4c900659ca34000d038a390009b2fd4528b528fe3c8e0ad800c74eeb80014af40d3fc0c12f9e1fae48d964401918bfa4002bfe50240026cbf5c5004d63f839c6fc70031e87cd800585ef74ff0ad495917eb0e9a727006472e46000ba251790009b20014e0002b410041a200799000b181) ?_)
      (Good.of_replay (fuel := 24) (code := 0xf86a1ce32f0335fae97600bffb940001332c213f2e32ded0a0457c1378401829c28c0027e0fbe7f22942e753fbfc95ff780317fc2c0005390eccfedd8c9b287ee0859d89006418445000b4ada390009b2fb3be7445f005862798400c3dd97800139628d2001362004020005685ae2d202c1245051f8b4c0154e0d080022167b640026c7ec6678c07401ee4bbe68030ea4b9000526a97cfe45a55c3c7f7f10fdd20063005e2000b0e41a90009b2fc8b0d0f5efefe61fe2c00c6005160017769ad3fa797bbf09fc8ab2c74c018e7e7b40031a082240026c8005383ece8d10124016884b930030f6beb80055f8c0c8004d8fedff4318a7eddff742b00641cfd2000bcf3059fce9170f22fe9c9a2f0800c6a64da0015f81492001363fc1ea1a0edfad103fcb00191b1b04003453cea40026c3f7c192a64bf6243305280322693e0006480f84d000030000b62fc661314c2ff24be696600c5c0ad80014729e13fa19a75e81fceeb7c1b8018dce048002bc4f0a40026cbf1a39081ebfc874b33e0031715fa0005b1ecf4febbf9e90a7f03b6de7c0063d75a7000c089bb90009b20014e0002b410059b2f347ea6579084d0ed7f800ba882b00012a73793ef80df158607c0d0a9b8017e5c08800263c6767ed4c4095fc01025fc4d80310055a000547204cf9283f292d849f3b2777005cd547e00094887390009b10014e0002012002b4100be60) ?_))
      (Good.of_replay (fuel := 24) (code := 0x1fd133a7515f9ced0ac600193b2284003c6a06668000195000030fdf4c85894fd846ed5ae00c8a32260018f95b53fcd372afb5fa1244566c019329ad000366c65240026cbfa5c6f6993f3647d97b80327d9168007db53948004d8001008ffa072e1927e12571e6f0065bb7620012a73e39a0000600016c540000c3f220993c3bfc059402580317ed2b00052b2494fedcf6fa747ee122a81b0064171ee000b65bf390009b2fd95ca8a60fde82c35cc00c7e7f060018ba4f93facd180215fc334a24e8018f1b4ec002d584de40026c7f83d5a5643f5a1efabc00323638f8006a679648004d90010087bf840a72d81d8195415005fb3aa6000991f779fc1361300aff7a5ce42c00c5357e20014cb6cd3fa962e9d45fc6cb6055c018eb4014002d25dca40026c8005380008047f954b8183bf47b58e9e80325a5af00063a9aacff47e04e967e7074974b0064f32ac000e3cbdc90009b0fecccf331cfca0324bbe00ca6c5fa001e591192001365fb67bd9265fb91423a74019044c10002a4f30e7f8e52504c3f4f119ce880324bc8d0005cad07c8004d97f133803c77ea8130c3700648416e000c2d37d9fdcb47633afdb00e60dc00c85062c00168c4332001363fcf8c2edf5f9ead0ffd401937944c003443e2640026c800804000d9c401600bfba4bc8d83f20841f3a0032ab041800853eafcfe828ca2377f3fb55d4a00636c780000c17e6c9fdbc15b12cfdc0023afc00c8327800019c547b200136540000c0005a47fc9ffd5bd3f0fce90b70032cf18c00091320ac8004d9001678006ff8fdf115ec27000000000000bcb7f56bfd944e094df946083cac0194cce980037d2e5268000190005b0d000032000ec181239461a47c7784db47001ba29e0000b4ada080009c00022b2) ?_)))))))
      (Good.of_replay (fuel := 24) (code := 0x7ffffd1cad00000000001e55e0636ffffffa5bc00000000009a165a9cdffffff6754000000000145e182898001ccbfffffd1bd80000000001e53007cb7fffffb35900000000004092f93d6000732000fe1ffffffa53e000000000099cec95cdffffff5e0800000000013f85c1098001ccbfffffd16b00000000001e411c2cb000398800c487ffffec4780000000000284aa5406fffffe0a1a000000000056f9cac0c000e65fffffb04a40000000000a09b72818001cc000624401558bffff2051b0000000000071dd24937ffff7b5ae000000000015583d846fffff3d54400000000002f5438e6c000e65ffffde2db8000000000054d1d3918001cc0006248008507ffe38880b8000000000023a232037fffa1d7100000000000097ec5dc6ffff62b2d00000000000142a2beac000e61fff9cf595400000000001785da41bfff6240848000000000032c1e4330003980007f0ffffc83bea00000000000b4e94e56fffe6bd99a00000000000eb8c5bcc000e62001fc4006541fffe2d6f8c0000000000235d3cb5bfffdb5780800000000005291dbdb0003997fff85a5e4000000000008b3868d6000730001892005561800671f5ce7faf9db7a00075c62e1001b434198fff0a77c0e000000000006e43698c000e650003e5ce98ffcc3bb7dc00f696bd40053f77e11000155a734ffeb4b088e011ae9e600076512a11ffe94ad9e000000000000f3e48ed8001cc00049c80076c201c1d44349f500c1008400eca254c002c1d6fe20019e6a821ff158fe580014c00a080082aad7a000270a00782fd001fce8e0b8d800f3e48f80053dedba20019fcad51ff2468bfc0013155ac8008936136000270a003d453571fe122ff344012bd494800622f6a2000270000810000db07ffa105f440000000000017d1a96b7ffa52b5a7000000000003cf920c6000732ffe615d7e6000000000005c86198dffe464d51000000000000e47a9798001ccbff925ed680000000000016b3646b7ff80033d000000000000365e78a6000732000fe00021400032a2009e01) ?_)))
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x3) ?_)
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0xffa7bd0e96000000000003d37e16dc00d38c1d53fb5ebb2690018d3025800c91493c4010d63e583fac647c00801559100800c91493c40256d83ee3f6e4171ef80102ef81000abfeef440186743973f9644f5dd0011fb4c8000c17ecd40004e1000a808010207fd6e16494000000000001f5a4c86ffadc2c928000000000003eb4990d00421639b4fec48e6148004f1e83e0035bfaad1002e395174ff0ef1d4d800564fd5a003b1fa230001384002a02003b60004cc400a6c000aa03ffc886f80800000000000b4e17fda0012a61871ff2994591c01ae1f2380080ff3360002703ffe151f4e0000000000022c1032b7ffce18e41000000000004a7906d6000732ffee43974000000000000690d2f2dffe2fcbfa400000000000e0b6cd58001cc8003f83800565ba3a7fd2bb98b5004a7907000259fc4588004222c8a7fdaffbe68004f7007700284fc0180009c20015000016a1003962004d52) ?_)
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0xfddd2defda000000000001fff030dfe79b729e8000000000005d36e498001ccbf774b7bf68000000000007ffc0c37f9e6dca7a00000000000174db92600073280e7f07d227cfbb660b9001dca02e000cb31e5881456c50c07c470b60e80019cb2af000abfeee80009c08047048c787ec3d0ba570027b803c0012ead868807c5bd8b87e21c3205800223ea5800101fe6680009c1001502002b81003ce0) ?_)
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x170000218090834ca47d5c7ca46b002b8e210000c5865b80009c2fc40c84f800000000000018f0b0cd7fd7a72c4a3f013d87448032ef73800062ede64d000032000b6180d3e9a79a7cc52976260012a86df000a84d7d80009c200185180c8d29a567d13980cf5002201097000c5865b80009c2ff165d7cd2fc52020f4e00cb136600016578253fc403cf075faad9d885c0191f66340029a227240026c3fea6702f3beed2d64a300331d7b9000634c0a4ff9fce3b197e1306c0b90065b9f0a000b8d07290009b00014e2c000087ffc267ebabeda1e8db100334ae7400077280c4e0000420016a5fa28dc44c9fcdedb9adc018de9ca80027ca9467fbeb88e723f1bcffd430032b51098005808a348004d97dc9559d1e7fff95302f0062327c80009d1d9490009b1ffd953a3ccfb817fcf3600ccef37800181f0773fe0b4103f1f8c7a52ee80195d9abc002b2b23240026c6ffe8ee112a7dc4c29f4600666e020000bc3b8490009b1000b620021c2ea6db6a6f310cafbcd4c00b3d0fe40011fb4cb3f8d9b999f9fe3b691904018b9896800278f4267fb448a5033f26e6bc8f80329d819000564fd648004d9000a71001008803270401d36eb38beb66ebcd90033a4e6f0008b040dcfffb7e81a2df6fd5a95e00199ebfb8002ec09427fd6bc85943f023828e40032ed3fd0005761f548004d8c0134e14e83ec12760d600338924180064b27a4ffeb32dea8df814a6baf80197637d0002b6050e40026c0002d44005a4800b3c000ba460715a59761eed9fd1520004f7007c002c94bf6380479e11747d5e92399e00676f8da000d7c797980cba52ec27cce46a2a10069132f6000e62a3b90009c20015000016a10021e2005d3200fec1012c80) ?_)
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x3f9599c2763f4762ebbe00325aff9000580ece4f489d2e7f889083c85b100597d3440008f2eba90009b1fe5e557e98fd152b1cc000c97cb700018c32393fd6fe4fc21f96ca7823c01947c3d80036ef1da40026cbe9d57a9624048e9b4b50030ad85c00050668b4ff163645657ea4eb53c700648a420000b542d990009b20014e1002b40fef8a7464afc719f14fc00cacf2ca001924b233fc95f0f3b5fa533b01ac0192a80080029b673a40026c7fcc1cdab83f0d8dfa270032d40b10007116c34ff7157ce227e447bf07800654eb2e000be84e190009b10014e2ff2e59f184fc3874ccd800cb4b4020020e06553fd43d01869f99b5fa9c401941b89c00326e2767fbc9909dc3f1e11dd070032b03b60006f173048004d9000a708010080026697a1cdd62a583b001d646005db5b8200095ef8d9fd15c40fe8fe6e09208600c6f756e001437f113fb7f90edb1fb7840d674019073770002a54f0a7fa541954dbf36d5131300327c7010005e5bfc48004d97d5fd242e9806bdfc4db006191362000a1302290009b1002010002b42003671ff716d114cfbf0db0fc600cbeb474002287adf340000c3fb2fc26083f2847a27500329a9be8005c1714cff8ebd5af37e253758b0006591f20000ce9cc990009b2feed131ca6fc7dee173e00cab4de4001a0385b3fcb058a2a1fa3759fa9c0192df710002ce6c5a40026c7fca451a2ebf0f84c19b0032cfba900071c031c8004d9001008001b38d000032004502dd99b281431ca586e57200ad16be000114f1313fb9213b099fb64d1663c019097ec800280f3167ea9f31f2bc03c088b710030bfd760004dffbf4ff28ee136a7e912bce8e0064b138e000ad866390009b20014e0fe085bff72000000000001101ac0e000e63fdcc919ad1f90a4a778c01954b06c002fc35267fd808f044bf00d517a50032f05eb000684a17c8004d97ca5de3db681291c56dc00608df260009a7cb79fefd14a492fc6ce9d95800cad94620016058852001365fbf7351c6dfafa837170019161c300029fd8ca40026c000804400d9c80182c801af867c743e80bd815b49562a00604d6c40009ee01090009b2000b61) ?_)
      (Good.of_replay (fuel := 24) (code := 0x7f115ca2817eaa080df8006480456000ae38859c000087fce86631480000000000042289a3ff5725714b7e6047f906006514702000a1ba4d9ff163713c8fc522af48800cb130d20017e46cf2001365fa706322c80000000000022dc32dc001cc400764a0000188013f87fcf1f2eeb7de071e58c00662cc380010554c79ffd2ed51cc3f064952a10032e425180068f0cb48004d80005a8d000032ff718d3930fbf0b8aed600cbeb956001f3eb353fb72aade2dfb85cac67401905a2580029730a27fd0397e4f3f092b80cb0032ddbb3000617007c8004d9000a70d0000320021c0ff98a847b83f4428594380326173000055bb064ffa317af287e0f850f1f0065c1ba0000c809b89ff112d6e1cfc5787e1ce00cb07692001738bdd2001361fef3979695f7cfcf8d6c0197ff52000392759240026c800804800ad0000b38401a74b000021) ?_)))))
      (Good.of_replay (fuel := 24) (code := 0x3ffffc26bb00000000000af08ab1b7fffffa55c00000000003d10acc86ffffff7964000000000086debe68c000e65fffffb383c0000000000a2d54441bfffff953f800000000016f284b330003990007f08010a17fff83cc66000000000008a869236fffff05a8a00000000002b85d2a8dffffec9c2c0000000000661a2ed58001cc8003f88006247fdd502c1b800000000000d1ccb9b7fff9a687100000000000941fafd6ffff9a481400000000001751aab6c000e64001fc40031237ff06b5722bee6b9430a80332cabf801429ffdc8004d8d000032fdfae78f220000000000020b3d0cc000e61febfd2d819f807255de8019781dcc003e84b7a7fda7b947ebefe3785370032f646d000a8b06e48004d87ff3a709677db93cd327006689b1e0019d232e90009b2f414a578ad078470818a00bb47db80012ba62d3fe1b83eee9f8b657687c0195ff0d40034387de7f6b1567d0bf7422439d803204ea900052da76c8004d8800a707fa5daa3987e0c92a5420065c84a3000e562299ff9b367f18fbc422fc6400cc51fc00022669593fe976a8e61f8324a950801972128c003904e1240026c40053800080480106868000197fdcb6759d7dd1dfd76500664ee1800223ade99fef8a7464afc719f14fc00cacf2ca001e26daf3fe7b5d3b41f8503883a80196dea4000435c03e40026cbfacd682d5bf2eccc3dc80328cffb8005f71e8cff7c53a3257e38cf8a7e006567965000d96e5690009b20014e1bfda5770f7df933d1acc80194f3300003d0fe927fd0d8948e3f0881ca030032df33e80085989448004d9000a70800b485ff458827c2fc1fbc880400cb81e740021d06c1200136340000c0003448014786800019002f60006290ff4d3f985a0000000000012c893d6000732ffb7187014000000000004151dcac000e65ffdfe3de2000000000000d9383f1bffe877d958000000000025f8b4db7ffe06cec70000000000056c316a6000732000fe20018920107d1) ?_))
      (Good.of_replay (fuel := 24) (code := 0x8002a2eaa97da91d752c0066b0faf064bb5a819ffffeecf6a00000000002a2dd4c8c000e65fffffbb3d40000000000a8b753298001ccb0000218000084e547ff459c1930d600e44100302b511880057cbc7d7da60b7a3e0066b889003d203c899fffff9d47a00000000003b59cce6c000e640024e30002fc90d0fb54b117e400cd5beaa01516ea693fff01ababc0000000000112bf8198001ccbfffc053198000000000044afe06b0003997ffff014070000000000112bf81c60007320023d1004300c000087fffe5c829800000000005c54d3237ffffef7fe00000000002ac2342e6000732ffe251f2d4000000000005868cdedffffe81d5c00000000005f3f31cdbffffeb25080000000000fb1bf0d30003990007f1000c48c00c07671b3ec903008e80337532e0063920fd4fffce7b38e7daf48e5450066a1ded0053ae5a79ffafc04262000000000003f3a968c000e640024c3ffe799d9dc00000000000ee1b7c18001ccbfff6b7be00000000000033c9de3b0003997fffc8402500000000000b4ede1b6ffffd9ab6a0000000000204900e0c000e64001fc40080c3ffce9c259df6e4f34c9c019a26c78005b4d77e7ff77e71e2bedf203afe00333ecdb800b69aefc8004d85000032ffe74e12cefb7279a64e00cd1363c005b204173ff366cfe31f78845f8c80198a3f80004b6959e68000190005b0800b487f0af52bf40000000000010b17cf6000732ff851fd8a03f58c33cba803238da300054fd69cffdcaae5ac7dd1ec3ec000664ec440012100e690009b2a000064002d20003063fe26995d7800000000000571c4198001ccbff83ecdbf0000000000015c7106b0003997ffe0cd6b200000000000571c41b6fffed807ba000000000010554c52dfffe8b33280000000000261c5cc18001cc8003f8800624801f1c403a703000021) ?_))))
    all_goals decide +kernel
  · refine useFast 448 200 row1 false false shell1 shell1 (by decide +kernel) (by decide +kernel) ?_
    refine (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.split 0 ?_
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x380c62b26747dbf06db770016b6a560011c4fd388096822ca67e29155ca2001875ed300134012580009c2c0000860398ddc891f5d14a2fcc005a4055c0041cbc8a204b9e3ed99f399fbd1c00052ec9e8003ca6dfe000270400540201cf0d6211f9f177d5bc0068d4d3c0052ec9de300002180694e63447e91bba9cb001bf47cc00148d7a780009c2808a7e6de87e40b621fa0019c7a0b00132f4d0880ba31ecae7dd461a8ee0017b151d0011b0abf80009c1001500002d22005bc0) ?_)
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x2007b394309fdbb204d1000959d98c00745b076200647e3f11fe1031c910009a9a510007caaac62004980a591fe7bf25250009f97094008cf387a30000218015efbfc27f914247e300261d9bf0021b48778801a48b0a67f813f821200245fe110020349fc80009c10015000021e2002d22802b1fd8aa7f458185040022380de001abb59588021469a087f666b107700247ec3a001ca31ce80009c2001500e00f4ca2d91fc389fc5b4007caaad00061d7b420002703802f51c6b87f3874d37c00213e949001a3534c80009c0000b62001841803a55265e7f1698ee86001f92fc40018c239288053c315887eced11e4e001ca31d100169015480009c1805d25ee0c7eaf6878d9001d594030014f546480009c08036c4f9247f1d57c0740021a954f00182bdae880489ab63e7ee87f00e6001f452d4001671a6280009c00015020036c0) ?_)
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x806d3544827e8dd07f7e001a5b1eb00154023e8805e2992187eb467f5ad001b664b0001620a9380009c2809b77e4087e1fc76e130017dfb440013588a0880866f1dce7e50b78c890018d39600014266cd80009c2001501809fa2d4de7e09da91a50019816630011fc86880009c08046f8708c7ef350455a001d7ca3a0017e02d088051b4762e7ed5aa165d001c69cf30017012e880009c080655abd287ea248f706001abb5980015cb868880754df8da7e7a4d1cad0019b3f730014f44fa80009c000150180791db2de7e66cbdd97001b6d533001378e6680009c00036c2) ?_)
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x2011178ea81fbf804c7f4006fd66880066330ee20127d74d81fbb9d778d8006d8ee2c00641c24e000270200fcf9d129fc3232192400721d1e40068534e620111c31719fbf73ae7cc006fc8e14006630a96000270000540a01552df8d9fb3dd52e44006a91114005f840262012ef3b4f1fba6828010006cbd74c00639af8a2014873c209fb618b3454006a738e80061811960002700005408008106013faa8991fb75676aec006d90848006037b7e2018066cc01facae428cc0068452e8005baf492000270400540200f418abb1fc4a661b9c007463d400068452de200e26ef299fc7e18d2d00076aa89c006a59b26000270a0118bc75f1fbe3df36f0006ee9d840065a346a20130769591fba26817a4006c93cdc00637e30a0002702010f9ec8b1fbfbe9f8080071163bc00657b47e00027080081060112bc4389fbf169e98c0071ebefc0064342322014aa6c599fb5825bde0006c6e378005f7ed06000270400540001350a0185a4d9f1fabd6f65280067e3904005b5bf1e3000021807c29b6bc7e6b49a1710018df8c50014f75d680009c08056ccc8a07ecb8559cf001a7dde60017ca9c588050974c767edc153e2c001b02d8b0018446c380009c28062642d347eaced60690019de17e0016cee2480009c0e01cf9bcbe1fa04b780b80062f8f1400575c0560002700002d8400b48801150600cb239e41fcc297fd40007b37f54006c6e36e200f3c89289fc49fa7dac00756f02c0067785ee000270600c180e321fcdc3076d4007fc560c006b728d6000270a010524a739fc12e87c240076475b400634e576200e2abd1b9fc779c8e54007aa2c6800671dde600027080054020121838e59fbc867ed100070333580062f8f0a200fb4abb31fc347e548000745b0800066c7702000270a01547a80a1fb3e357b98006b728e0005ee135e20127d7b479fbb7223068006f6cbc4006286e260002708005403805e02c7507eb718d438001aa57c10016b6a5380009c0000b610038610070a2) ?_)
      (Good.of_replay (fuel := 24) (code := 0x200cbbd0301fcc1d44920007a2fa34006d1fa2a200bc4b1f11fcf13eb034007cadff4006f65a0e000270a00e70621c9fc71f3d12c0074bf900006ae8c02200fd1cbdf1fc31e791e0007200ba4006864ad2000270600dfe4d449fc857adabc007721168006a9110a0002708008103804233e1587f047322a1001bd9686001a12aff880481777f67ef3fb55ce001b3af4b00198044880009c0804b50e1827eeac68856001b3af4b0018eeef480009c1803ff0f64c7f0a958a5c001c6ae7e001a0840288045ae6d8a7efa5d8056001bc9325001973e9980009c00015020036c0003861802a03a9067f4bec107800206aadf001c6ae7b88031fcfc7a7f330750f2001ef908d001b2f5d080009c0e00ece250f9fc60daddbc0073f19d8006a40ef6201023692e9fc235f2ec800715dbf80067e38fa000270600e5acf401fc748c66cc0076379b80069f778e000270800810000878400e18a0094291a79fd69e92078008ba42840071163b2200a1144de9fd439ceaf400856a3cc0071163b2200c09daf61fcdfd1f48c007f4f93c006c0b622000270400540000810b000021) ?_)))))
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x818f84101c7c09bc5d39001523411000c0b071880e37d96a87d7377c0ad00173999c001020fec88094ecce6e7e2e314189001844c6100137f1958807f3c888e7e61681b6b00194ff2600145f9e980009c280c3d0d1947dc30fa23c0016ebd270011bcc4680009c1002042811ef586287cfc0aa8f80015a98c2000f03c6d880d514dcca7d92c74e6e00179579300108026b80009c200150000420281ce9086467bab40fe73001178ce0000afa3c5881ce9086467bab40fe73001020fef000afa3c588123d3f2a67c6c8720c5006a626e5000d53be1982471bc6a27b1e3e6e0e000eced33000b5f49f80009c20015010020408180d911207c2e2dc4c00014f75d9000ca2c3f80009c20036c1) ?_)
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x3) ?_)
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x201cdcaed51f9f55ea0280068bb1e400531c72e20143aeab21fb699034c4006db7d68005f7bae62017f49c071facca390180068d7f04005b5a582000270201a306a6e1fa6a6aa30c0068d7f04005744456000270400810b0000218091e305587e312ac55400191d36f00131c4b4880ca3ef48e7db427f6a10016db062001178cdd80009c10015008043b874a87effcc5e6a001c0d8cb001997cd088049f55fca7eee6facb3001b69b4a001901ea980009c0803b7be8ba7f17b08bf4001cad23b001ac6f588c000086010fcba3d1fbfca6c7600070167fc00664da8a0002700005a8b000021805405a1007ed2be08ac001ace5da0017ecc7c8804d3c939c7ee50829cb001b66bf4001877e0a80009c280601f9aea7eb27cac58001a24e9d0016db05f80009c1002040803938337e7f1e063993001d4cbac001ac18d98803bc0de167f16ea576c001ca18b3001ac18d98804154d58a7f06e6a32d001bf79fe001a24e9a80009c10015008034b84f327f2b68ffc2001dec51c001b566dd880399f6c107f1cd8535a001d3d767001ab669280009c10015028043dbae5a7eff7556b5001bff20d00199d88d8804a501f0a7eed833686001b566e0001902f9880009c1803e8ed8aa7f0e896484001c97827001a2bdc7880448655bc7efd97739a001beb4e500198e12680009c1001502002b80e01531755d1fb433085f0006ad9a54005f93eaa2012b5f7c21fbb0417fb0006d1fa340063e123a20146106701fb67e26f94006ab2dc80061a7d3e0002700005408008100008784021c8b000021805eaad9ae7eb63d8a68001a4091d0016f284a880712c2f607e8798d67c001902f9b0015e3e9680009c18078ac27727e7334e2b00019366b70015040ec80009c080538266e67ed42853fe001ad23f40017fcc6e8804a0242a87eee51e700001b63ecb001904b3d880500863a87eddeb6d55001ad5390001881e8180009c00015028060314e207eb266ea0e001a192b70016e274f80009c1805d773b9a7eb970ca59001a4d46400170ed328807045af227e89eae36b0019070960015f7f0880009c1001500004202809d2c84707e1b6534da0017e4fad00133815a880862a2bb07e50eb15090018eeef7001417b9880009c2001501007a40015682) ?_)
      (Good.of_replay (fuel := 24) (code := 0x8130534ab87cc7304ed50016713d6000dfa3e4880b433aff47dd888117b0018ef99800113487b880f44d98347d4f9642aa0016d6814000fb986080009c0001502) ?_)))))
      (Good.of_replay (fuel := 24) (code := 0x3) ?_))
      (Good.split 0 ?_
      (Good.split 2 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x1000d5baac4ff9fc2469c0078b3b5c004fb1b6d1ffbdd8392c00000000000aa80c918001cca0037719081febf8062fc00b896218008dcf1c220054992179fe48f60a5800a5319a8007fc56020002706002d2fcec1feeebd8d4000beacadc0097d640220038d7f401febfb679fc00aaafc2000962ac46200453f0031fe8cccad2c00a23a420008ef055a0002706004aab45b1fe750b50b000a3712100088e036e00027000081060027d026c9ff077ddaf400c4c33a0009cd9d222003913f9a1febd9dff3000ad6ed5c0093b3626200359d2149fecc62428000b02de98009614e8e000270a003b47f489feb58edf8c00a8afc440094bc42a2004882a851fe7fdd9da000a0279ec008d6da26000270400540000ae0400db08018f0801e907ff38b5d3d8000000000012920c4b40036b20df3fe78bdc1d001dec7170013d832ac0004e1400bdf3b253fc2aac5a5801550193800ebe51bc40071a744c3fd7b33f55001601eef80124115cc40064435ee3fdb509e2e8016b3c4b0012daa5dc0004e1400af938aa3fc8475c7980139b3a580106b33944009ac87363fcd4c3fdd80143baca0010f6a1040004e1000a80c009c737483fcb7d1bcf0015e05e5000fc97e0c0004e0001b61002100802af8400b5d98cc3fbc8649e9801a7f575800cd6ec3c400794a2bc3fcfb42123801c19e70800eaca0047fc34b18ea000000000001b744316000730001272001db0) ?_)
      (Good.of_replay (fuel := 24) (code := 0x800c3f871e7fb049dfe6003884e5700200b7f088015bc4ea87f8dc37298002b1a424001e7034f880247defb47f5d10f70a00226eb55001cd43ea88028ce2f2a7f4fc0a3010020b6355001c97824880304a616a7f382f5bfa001f4ca93001b63ec880009c00015018022b7dcf87f61e1aa120023ce3f3001c8747680009c2801bfe02527f788acd7800268d52e001daaa2480009c20036c1802135d2407f65dbd14e00251184a001c489dd8802e0fa5547f3f18c12d001fb119a001bb8b9588037c952987f22516b23001d6d04b001afdff48803d9fc83c7f11421394001cac319001a4d46180009c180364f66287f264fdb0d001e05ca9001ad8b3880009c200204180353b3dfc7f2925db45001e828b7001ab6d83880441e42ce7efe51487c001c4af1700194ff238803f0def6e7f0cb98d50001cdd2960019d588580009c2001501002040802bef70427f44b1f4f30020f1fe2001b6420f88032f4bf0a7f2ecd0b13001fb5ab8001a5b1e880009c00015020063c18018bc6ade7f846eba850027d8db9001e95229880267205e47f547be807002373c73001b664ad80009c100150200858000c901801395576e7f8f5b66260031c98f6001c95fc88802e1b72da7f3c8ccc6c002151a59001a7cf0d88027bd08547f511a3359002297cbf001b8bd6e80009c2803d00000e7f12388837001d6ee060019cb8428804b8698ae7ee94c057b001bcf080001868e1880009c1804d93e7be7ee1df5464001c72e3200179579080009c0803edd1b967f0a2a02e9001e9522c00188b6f880009c2002b81803661f5407f21a6332c0020841530018f944f8805743fede7ec46a6a21001c9abd200162103180009c10015008029399d8c7f4689805200252418c00198166088034c73e987f2102f8230022dc9920017e76dc80009c0001502006f01007a40) ?_))
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x804d86c7467ee291fc45001c390c10017c35798806355018c7ea8eabedc001a6bf3e00164158880009c180402625c47f096aeae3001cdc1f400199d09c8803735037c7f240b38a2001d7f327001b12c648803eb144947f0e3174d9001c88b00001a3176d80009c100150280450158ac7efb2740e7001c9f85f0018e04c180009c0804ec082507ee0407265001ba17af00180a0d2880589357d07ec6040a08001ac5e400017503e980009c0001501004202808143034c7e588c00050019fc1940013bd9ef80009c1806cf642b47e8d4d0c88001aa6cb50015104c68805c59351a7eb82fe276001bd30d400160a8a880009c280a1fec1847e0c3c781e00185f24d0012942dc80009c10020408032cea1807f31408b36001e2245a001bab19788039aedf427f1cbde9ad001d27844001ac5e3d80009c1802ed4994a7f3d727198001ec558d001c436ca8803527e6767f2a2cee18001dc6589001b5a50e80009c1001502803cdb7b587f12ef7c27001d3beb80019fd4088803827cb487f20ba2189001dd8511001a8bbac80009c200150080454a79ba7efaec921d001c3c3e70019244298803c13a9707f15c298e9001cd701f001a7f56c880439e30527f0033b813001bf60f60019b15d580009c1001502804b24d95c7eea3066d8001beebe100185f24a80009c0002b81802c70923a7f441eb71c00200b7f3001beebde88032031cfe7f32d623a3001f111c3001b1a34f80009c0803ae765a07f18ad0b9c001d71c58001a3e780880366d8c487f25e93d90001e0c890001acb92c80009c280401d3f187f092dff69001d1798200196e0ac80009c00020410036c280593f4a0e7ec34094bf001b225ba0016f03888806e9e45947e8c9793d200199ea8b0015a98bf80009c180474580347ef4fa6f79001c489e00018becde880583973147ec720352b001ab6d86001768a6380009c1805a70f8647ebf410d95001b58adb00169f82780009c00020420036c1804a704c307ee9ee9be5001cff4f40017aa998880529c9a1c7ed38835b1001c380fc001704c8a80009c080436e48ce7efca1c0ed001e2b9130017ff06d80009c28075cd8dca7e756ac1ed001a7cf1000145a98780009c1002b80010c82) ?_)
      (Good.of_replay (fuel := 24) (code := 0x801be8f2227f78dd294800268fa1a001db3ba688017ad0a4a7f888b7fcf00282a315001f030f380009c2801bab1a1a7f7b950fa80024dbdf6001f079ff880270776ce7f54d7a18e0021b60db001c6f07680009c18017a9d9ec7f8a33be70002655d7200205012a8801fd0c4fa7f6d725bc70023199cd001e4c80d88023fc33b67f5fa79ba50021a6538001da4ca9880214c392c7f68b0cd3b002251203001e3fac280009c2001500002041002b82004200802c8496f47f431d2fe40020a46f8001b711818803b5aeef87f15fc7fef001e4789f00197a89280009c18023a82b907f6072f6f9002210af0001d71805880278cd3507f53a2646e002127a61001cae13280009c080314386787f35678fa7001ef3b24001b66baa8802d494a087f41bda353001f9fdaa001c0320380009c28036e121807f2470e03e001e169c0001aa6cb28802f095d567f3ccf91c1001ebbb78001c3bcfe880360c539c7f278255b4001da48bc001b3cec180009c10015020020400036c1004d428035bb299a7f26cf7408001f030f6001a31fde88048505aee7ef11a74e6001cae13500184088a80009c1802d46399e7f41bcb448001faab9d001bfb1ef88029c691ce7f4cd33aec002052643001c9363880009c2802fbdbca67f39af36d5001f8eab7001b56cd880009c0803d5c110a7f104f8434001deb0e6001955e5a80009c1002b8200420000a7418012e2ea527f9a66b6fe002b5f50b00205264088016c762607f8b321994002949c6a001eda8db80009c0801ffd2bda7f6c7369d300237cee8001deb0e38802820121e7f51d516160020f82b4001c9f85c8802e93152e7f3dbcb53a001f60d2f001bd30d18802b00daa47f48f79e20002005ee7001c692e180009c2001500002041801fc2f87a7f6bb2057f0024e92e0001cff4f180009c280270fbeba7f54d2290a0021a1b90001c7b9d288031c8af427f337816ac001f28098001b1797788036ecd89a7f23f136d8001e5c317001a6b42980009c0001501802727850e7f52b0684e0022f10dd001b809f980009c2002b800063c1007a42) ?_))
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x803ec93a867f0de36b2f001c8ede6001a26f9288045cfa2987ef9ff9270001bc6bee00196fd9b80009c18039b898c07f1c98d9f6001d2f50a001abcca5880402eebc87f09e508f8001c63475001a0211980009c1001502804c52fb107ee77bfc37001b82bb400188678e880426f7d127f03849a43001c1c4b40019cb53b8804a096b1e7eee5273e3001b529bb00191290b80009c1001502002040805160fb527ed9ce2506001b09ed400181f906880471d8b747ef65f251b001ba2b32001951b958804e86bb747ee20b8b62001aecb8f0018aafdd80009c1001502805a6bbdea7ec146af9c001a9449b00173999980009c0002b81803525eef27f2a2af382001dcfc2e001b529b88803b19cfb87f1890f2ce001cffcfd001a9449880009c18033c3b7887f2deba264001e70352001b2681780009c2803d3ad1707f12683dce001cb5db5001a5ade4880443cd05e7efe71d990001be86cf00199ea8880009c1803bc09d667f163ac212001d4f6b6001a2ac0680009c200204080417d8cbe7f062ded1c001c3b7900019e07b4880485386c47ef30559a2001b81e120019366b480009c1803c6675067f14caf26a001cd43ed001a6f3d488042b6a4947f02b89b66001c170950019c1d8a80009c1001502804fd2bef67ede0a12b5001b2681a001844c5e88049b01bd67eeeca63e2001bb8b980018ca5c080009c2001500004201008582) ?_)
      (Good.of_replay (fuel := 24) (code := 0x8030949b407f37929262001effdca001b8dd768802c973f987f43fcfe51001fafa19001c2da5080009c280361603c47f2753a27c001db72d7001b2a3648803bfe7f827f15ed56b1001cecb6a001a7127480009c18031add6727f34a252a9001e5f01d001bc6beb880371c26867f2448872a001d90732001b09ed180009c1001502002b80803840ac4e7f20dcf3b0001d7164b001add1958803dd1b0a47f109d1a82001cba8ae001a35fbe80009c18033a4ae927f2ea4b9e8001e18c1a001b791ea88038c3d6be7f1f5b6142001d5df1d001ace5d780009c10015028042502b887f03ce16a6001c2da530019c2685880490c91dc7ef0fa73a6001b791ed00191d36c80009c1803cec2d407f133db765001ccd72c001a57908880431f986e7f01859a73001c152430019aee4380009c1001502002b8000588180276becf87f542d757100210f2b7001ccd7298802e6028767f3e10034c001faeaaa001ba2b2f80009c08031dddb6a7f33ac26e7001ec01e9001b66bf18802deeaa527f3fd33836001f677b7001bff20a80009c280380f220a7f2179cc79001d6d406001aecb8c8803dc663de7f10c8ec10001cb1299001a4091a80009c18033a9ddea7f2e9e9961001e0d0e0001b81e0f88038f071f67f1ee24057001d4d2ef001ad23f180009c1001502002b80004201005882) ?_))
      (Good.of_replay (fuel := 24) (code := 0x801e407b6c7f716b8b84002503b60001d9c18388025d50bea7f5950a22500217915d001d0f58d8802c361b967f44c9805e002022b1a001bee6bf80009c08022ae6fb07f631ab3050022eadd3001d2f50780009c200204180286d23607f50dd319e0020e6824001c928e18802cfc43f27f432c3303001f1ed6a001c88afd88032f389467f30cc6f0d001e21ab8001ba17ac80009c1802c26db727f455a6eab001fc90b3001c3c3e480009c20020408032359f307f3308794b001e44dde001bb75b188038419bea7f20e78362001d633b2001ae92b080009c18030f169387f3678827b001eeda36001b82bb180009c280397617527f1d5ff086001d34161001ac8532880408926387f08e7e66b001c54d200019fc19180009c18034e236bc7f2af9a579001dd59df001b5f3128803b63c8027f17bd46f8001cf248b001a8f3a480009c1001502002b80004d418024be79307f5c51fed800224a2dc001cd701c8802b5db0307f47848ced00203f2e5001c1c4b188033bd7e5e7f2df7e142001e7725c001b225b78802fc2bf627f3a240d83001f18ad9001bb57ca80009c2001500002041002b8200a740) ?_))
      (Good.of_replay (fuel := 24) (code := 0x802e9d02007f3c3de7e3002072ccd001af9025880361be3e87f263c9f9f001e95871001a700748803f00a6b07f0c22011e001d608ad00196ca2e80009c00015018026e145da7f550e69c80021f86fe001c4a8d48802d13d8827f41ff01e70020074e7001bbfb0088036d848307f24937cb6001e11148001aad8778803233b44a7f3295b2bb001ec19e3001b4df9b80009c2001500002041002b82803d336b387f106efdbc001e1f2b60019366ca8804db049367ee1edb4c3001c4a8d70017af94680009c1802d0570127f42ba6eec001f82d6d001c3059188032e01f0a7f30a9f519001e87b7e001b4f7e780009c18038df66f47f1e8d252a001dca6d9001a6bf3b88030f0c50a7f36eb8293001e74a22001be9db9880377140767f2353eb92001d7be56001b06b7380009c1001502002040803f4cbdfc7f0bddae43001cf352f0019b60af88036b3bad87f2581ca3a001d9c186001b19e468803d4afca87f122eac51001cbeb56001a4f9b080009c100150280485d74cc7ef2507e04001bf10670018d5d6c8803e88db8a7f0ea0700e001c928e4001a31751880463cf1727ef8d327e6001bb75b4001968f7e80009c1001502002040004201007a420090c08045abcd5a7ef9c587b4001c40c8e00190ea0f8803f7d1b467f0b4eb686001cf08dd0019ae6e980009c2804e0ab7a47ee214abc2001bbfb0300180e0fd80009c08050e9bf067eda4e7c27001b7b4de0017d47588805f336a587eb4a57870001a4e3c50016d681180009c0001501803706b1847f247c2f66001da052c001b0180f8803cdd8a567f135af582001cdbea8001a4e3c280009c1803253c0d27f329f308f001e5017b001ba53d788037acec7a7f22908948001d8765f001aee09c80009c10015028043f61db27efe9fd61c001c6784a00193f9b88803afb971e7f18ddab9c001d0f590001a8dadd880416b664c7f06550ae4001c48fa20019d861680009c1001502002040804669983a7ef7c215d6001c22aad00190538b8803d608abe7f11e1e821001cca07c001a4113f880436f7e887f00980415001c1724000199d9a480009c1001502804f9056567ede0dca41001b8dd790017f9dbf80009c0002b81007a42806c06afd87e8fcee2fe001aad87a00152340e8804ed4fde87ee09d4222001b4df9e00184b69d880483d4f447ef2b2ad87001bee6c20018dda1c80009c28056e541b47eca72481a001ae92b300176e49480009c08063d7af247ea7711118001a7127700162e6d480009c1002b820036c000eac1) ?_))
      (Good.of_replay (fuel := 24) (code := 0x80108ffaa67fa0247c120030dafa8001f382fe8801dbb73e07f71480b250026b66b8001cbb7fb88023e1b02c7f5f1317d700229bcca001cef3928802f5494567f3a2ac01f002035e1c001af2e5880009c1801e256e447f72b9cbf800242903f001e4789c88027b33f227f52833a5a0021ad5c6001c390be80009c1001502002b8080183b96707f83d8b2d4002a1cb8d001d7f32480009c2004201) ?_)))
      (Good.of_replay (fuel := 24) (code := 0x8028bba27e7f47f322e800255c1a200198731e8801b64db907f775d7d540029310fa001c5fb0e80009c2804a1a6aa47ee0ff723e001fe9d0d0015da4bf8802b6024787f427459a00023501e20019f428d880376cd70c7f1cb502e400210e95500186698b80009c0001502002041807a9026427e5fa45630001be1e3a0013168af880ba702cee7dc966f5670018d1f040010f68fa80009c1804d77aea07edf7d14a2001d6786b0016ead9e880385400467f1e8612f2001eed29c0019a777588046bbbe4e7ef4e14eb9001d23bfa00182bbe680009c1001502806518e3b27ea0b63d0c001b57d470015630fa8805377c9ca7ecf62c8aa001cbb7fe00168952080009c20015008075bf83567e76fabbba001a317a200148fcb588060d5953e7eac1ba711001b9103f0015b326380009c2808fbcd1c87e34e5f4e400196ca3100130ce8480009c0002041005882006f0180520871d47ebc9bf4100021bff2a0013eb14d8802497aa8a7f58ea1b670024f5120001b1510c8802b0430be7f43a39d0c002361e7a001a0381180009c08044696cb87ef6688883001f38301001722053880520947e47ed049c877001db3ba9001615ceb80009c0001501002b8280ab35bf967df4759a3600186698e001205c0388074c44b267e75f458c9001af2e5b0014238c580009c280e229c5f67d712bbae80017af949000fe5c4e80009c18102a67ca27d28f45404001722056000f07587880b5db98267dceb4640200197a8950010cdc3280009c20015000036c1006f00) ?_)))
      (Good.split 2 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x20004eabb29ffcbb26750015586b2c01038d072200044891b9ffd0d8919801614d8cc010cd210a000270b0000218001e9faba7fedceda28004c0cc14003a4dbe788001ab1e6c7fef974ed4004ea9720003c60f3b80009c28003116da67fe6231fe70043348450034061d088002ac70e07fe8ad4f8d004585c6b0035e1c2980009c2001501002b80c000086000caf50a9ff930d1a90011ca57fc00c3a54d620012817881ff7374271400f183cf800bc5108a2001a8af589ff480990f000dbe7db400ac690860002702001022f8c1ff8130f33000f9d0a4800c305966200172d6601ff59d682fc00e364ec800b27f94a000270000540800ae06001c993ce1ff3d8cf5d000d7870b000a963e56200165c6731ff5f9adeec00def5a1800b8ac59a2001b6da249ff45183d3c00d3c02b800af709b6000270000540b000021800a7d18387fbf4cc97a0030c165c00268d52b880082a3b7e7fcacee1ff00326e893002a23c208800a1efaf07fc1884d8d002fc25b00027ecdc980009c1001502800fb5a36a7fa88f8d78002bdc2700022e909e8800c636c9c7fb754a498002d5f5480025f11c98800efd4b267fac318004002b3ae7b00242837f80009c1001502002041004200006561009da08001755b387ff00cf80f005e36d030037bd6838ffee0baad400000000000689f416d000892e994ffbc67794800810ebcc005c4b1070001383ffd09a4aac00000000000beacad18001cc8006c8380057590367fd84c08830039990e0002d5f5458c000086001d829049ff3b38855c00cd146bc00ae5625a20024932191ff18eca84000c237f4c00a53199e0002706001ef9a4e9ff326ce57800d06eb2c00a7f0ada000270a002cc50749fef32cb78800b883ad0009cff59e200362dd711fec9ecc7c400afccf1000959d98200027060029f504a1feffed79e800bb8a080009f9ccda3800df17c2a7fb12cd752002a81e85002606fd180009c0000b610016a2002d21004ee08005e395867fd529ff20003b74b3a002aabf05880070ec0347fcfef64370035c8d02002aabf0588009d71c807fc2f90b8f002fa418b00288e9058800be936987fb9987e6c002d63e560026a694180009c1800a38d3d07fc0ccf494003065af70027462b280009c2002041002b800036c20094000095a100bd82) ?_)
      (Good.of_replay (fuel := 24) (code := 0x4001882e983ff19b798f002937fb180164bc34c6000043ff9b574bec00000000000940ed75a0016663d51ff525210a00109ef80800a03befe000270a0034616fc9febdc10b7800d01874c00843cad2380174373f07f87d5b149002a58f98001dec51980009c0000b610016a1002a90) ?_))
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x8009662dea7fb6b5557d0046a91c3001eed2998e0060c52c81fe1647585800a380ee00078fe36220088173649fd94335784008d6128800748efde200a8ca2059fd2827e2fc0085c3cd8006e440f20002706007ee3f611fdaecfe518009415b640073c236a0002708008103802ee202247f3c481475001fc2bb3001b6c95c8c00008600eb4ec821fc631ed76000763283c0068b24f6200d640abb1fca18d9464007913d60006b4fc32000270a011c020181fbd83c788400707066c0063be65620102bd1909fc1f8e5d6400732e75c00663cc16000270800540400ae02009be29a29fd561d03e0008517a2800732e75230000218030ddb6687f36a7b984001efd4a1001b7b4db8802caa59667f43b7a8bb001fb59ea001c22aaa80009c2803852b2b87f209bb15d001d7b213001ad05618803db4d8447f10e35d00001cca143001a2ec7680009c080337f404e7f2f0aea52001e2aa4f001b73bcf880386f39ec7f2049372e001d75708001ace5e780009c0001502002b81004200004ee20088c0008a618014ac35be7f90e12a70002c9786c001e501788e008faa11a1fd7af92590008b245880073281e63802f2b5e747f3c4997be001eda28a001c1723d88033b45ebe7f2e6bf6ee001e20ccd001b6df5780009c1802d62fb567f417ead0d001f89ac6001c0d8c880009c20020400021e1801e4fb4e27f71f6d7fc00244c43a001e18c178802495873c7f5c8c5184002296f0f001cad23880009c00015020043a0004541005082010960010b01) ?_)
      (Good.of_replay (fuel := 24) (code := 0x7fcfe98427000000000001dba59b680220ea1247f5617b480002b1860e0018d69d5880162ce3f27f8524ba77002fc5e0b001be1e3780009c2001500e010c1dbde1fbcbd11df00085c694400584b7162013d0bda19fb5a9046b40079437f000584b716201d3b5e531f9cfffee04006ce4cb0004fcb8420002704005402008f609661fd6dd605b80094a3c14006ce4ca6200e2c48911fc6c4e2254007ff80cc006347c06200b93c8161fcecc3c7940086ac9a80068c5e7e000270800540380542781587ecd4e658b001cbc6030016713d38803e73b1427f0c385c0c001e3f8db0018ddda08804b1340167ee86e3887001cd44c60017b06b480009c00015020020400021e10043a2006560006701) ?_)))))
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x4107276bc43db1696a460008ba4288005be9e9440b993a6aa3e09bce46d0035e39d800076f829cc12178eb973d919a419e0008013008005ada94c0004e1000a8040d53cc6633df63f7da98009f970980061d7b3c0004e140abad83eb3e196853138007701b980055cf22440824143e7be47b0f96e0034f28c90006388f8cc0420b2d183e8e61ae71003412ce8800597662cc077fe69c3be531191468034cb7228005b4938c8004e140214373253eb20ba0758033b073d00057d89748004e040713f8e31be5a87bfa38034b283e0005eeee548004e10015c0c0e51bd5b83dd820ab600036d55ac0006b280748004e1002100c0a033b2603e264a495080356dede8006fcec0cc066dc74f63e65fe598580348d3f48005cd34e4d000031a00006101bbb4eef4f974616a1e00d2a847e0018f5de120013840030c200474103b6b66628f739040e0400dc3450c0021ed1fb200138400fb41c01cca6420beb6e446228033a3b32800559cbecd0000308052be52d97d527f1dea00678feb2000aeb80d90009c2c000087fd64a5ee8bf02b211c18032ec2e000053e02e48004d84049ab0951be860c343680342b0880005ada964c0292a9fabbea9789c178033c75ba000573a1bc8004e0740000c000074400614a02d21e094df39ed3d18001a30e004002f2c92e601cc9799b1f4bcf95bc0019fc42c0002d4a04a400270603b29c1ea1f2a750e99001a629d180030ebdaa400270800810b000021ff06174926fc6354388c00caede660014ff969300845cb684fac8ee772800cebfd3800169b5c32001385fba008d359fb5628a1c00190b38340029764fa40026c4008082067ad459c1ef8838c6e001b2a85880037e8f9e602b9a12d29f3b9b7ad9801a2bb8e800306e43a606131379b5effe24ee1c01b07f72c0033a5cee40027080054038097fdca537d07004009006865145000bd8a8f90009c0000b61002d2200b0f000b291) ?_)
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x709432c15b8cb39fd34100575c06a0008bc6719f894df4ac3030aeaee6800c030dac00133815f3fc32a1ebd9fabbf329a00191da83000282f73a7fbc09f4533f1ea9f4cb0032aef69000521e2f4ffed04a5a57dc05e506900667885e000a7baed90009b2fe48e232e0fd2bd16e1600c94fa280014219052001361fc91c465c1fa57a2dc2c01929f45000284320a40026c400ad0800d9cbe7873ff1ec06e7dfe200030798a30004d8f43c8004d87cf0e7fe3d80dcfbfc400060f31460009b1e8790009b1005802) ?_)
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0xffcbe0ebe4fb8ff19bb000ccccb1e00162fe933fd64c96ed1f9786e4464019463c640029b825a40026c7fa74a43c1bf34adb2ce003280db4000569c1648004d8408efb315cbe3988b4d70035252f9000606f58cc0246451e33eaea72fbe0033b97630005ac71d48004e0d0000300016b2fbf0213890ff9ec9c7ee00c4fb6e80013b2be53fefb5ab835f7c7820ac0019812494002ae791e7f5b91e426bf84636c390031e713b800516e3048004d8fee8a1e1837ed4e26df600642e1d0000a686c790009b0002012002b41) ?_)
      (Good.of_replay (fuel := 24) (code := 0x1012e149336fa1015932200d0c401a0016723833006cf3d15cfae24a703400ce7d3bc00154b111300ff5bb2aafa4326df7200d02f9de0015cd9492001384002a03003006d3eafb2424985a00cdd48da0015cb80b20013810188f5f77ef9ac5531b200d1f454000177d6492001385600fe249ef5f59d54c088019d615f8002a680fe400270bfd87d96f23f005878fc8032f17790005292d6c8004d8ff5229cf617e658fba9a00650986c000a43f0590009b080868baaf67d1a14035600682d59d000b199169801f497d367d8a38187b0066fe1ec000a90b4098063877b9b7d404059080067c1aef000acf0d390009c2001501a0000600043e4008a830368ba9cc2f792a62b6e00da4b0ec001993bd3301b46cf37cf97c6b96ec00d28dfbc0017323db300b251af82fa970da63000cf459c4001671319200138102bdc67fe0f854ad23ae00d6cbd460018315872001384004082005705fc77939645fa7345931c019268ab800283daae7fdb709b433efd319ff78032f89848005263194c00f0fab50bec5bd086e80337d772000544adcc8004e17f878a6a7d7e2ce1853b00658149c000a4820190009b1ff3beedecefc29f9cbea00cb6b30c00145784f20013600056a5f69a6a562e008d3866d00187f08c400282c19a40026c6017b9c92a1f5152222b0019ecf694002b19502602ad98c0e1f3c6ec5ea001a293560002c0d31e400270a0028601f05f68453d3d4019b13318002a0f0fe60121f33b61f57682848c019dc8448002afd9f24002708005407feb7ad15dbeec05b55f8033202fe0005505a7c8004d84052ca32dfbe7c0e9a5c003448c208005be9eacc021c6240cbeb17df3160033b1eae00058ad3bc8004e0000a817f7c7bb4f77e38a4ef3b006567f1a000a4561298014bfd5497d9597db8c0066e16e3000a7fbbf9ff28734262fc3ebebe2600cb3d71c001487f5b20013620029e5fd54bf6dadf9896e3be001944090800286cdb640026c2010bbb784df58e9a32d4019d88478002ae85ae6020160ffe1f48365c00c01a0678c8002bd1c62400270ac0210ea726beb244db810033afdc700055b1a148004e10005b8ffdcc160f97dd1d4209700664efd2000a8b24d90009b0002d220059f100a8a200ebd1) ?_))
      (Good.of_replay (fuel := 24) (code := 0x7caa12c8a38124da46410060937fa0009a85999fd7099a7befe0f1feda000c7a0b7200145bdf93601935c6cf9f4fb4cb1ac019f1679c002ace17a400270bffb2321083edb35856980334842600053223648004d8ff819366387e333a61fe006573949000a65a2a90009b00021d2fbfa30d98eff94655b0a00c50beda001434ed32001362007065f0552101ca06ebc96104017f5b088002655e7640026c7edb146cd04009a8489e80310a290000510ff04f4ea72c30c88ad7371bd0059b88220008f8d9d90009b10014e0) ?_)))
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x3) ?_)
      (Good.split 2 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x40c4f752ccbdfcd6f5f680361d4e400077b147cf0259aee60af8c4ee94be00d50fec20017e4faf3800010c0ad80a1573e175aca820035a9e6080063bbbe48004e14062868f413e6ac4dd6c00347e12c8005b997fcc049c66030be85ee4b0a00342b6060005790bf4c02ffd9c0a3ea20e27c80033db88d00055c940cc0298bb5bcbea90f2e740033c878280054cdcec8004e0800a804058869b7c3e75c3605500345be230005982bac8004e10015c0c02768256d3eab61adc68033c237380054b2944c033646cffbe9e5ac0768033e5bc000055a633c8004e160000430037430060fb1c5575f200cde83f00014f69773ffd390391df6df9fcbc8019a33a900029052aa40026c40053c20239208cf5f4467e676001a117898002bc6b9e70000218051a7d3c57d53ad869800678cbb8000a9919b98059a8fd2f7d4afb90620067a4492000ab6e7a90009c2801ec644d57d8ac5cdd00066fcb74000a7ba1a90009c1002040002d22005bb1813cf030727c50766819006accbdf000bf275b980aca5610f7cf05cd3970068a8fef000b2e96698095383da97d0a08d5b900685c20c000af283a98054231dc17d50fba2c600679401d000ab5f8a90009c100150080b84598317ce39839240068d0332000b6b7e690009c2002b810036c200cc3000e45000e5f1) ?_)
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x80daf7d14c7cbd6059f0006949b67000b2b05f9c00008603f9f96acdf2583da27c01a737764002db60ca400270a02e49b2ca5f38a82d1f001a34cc88002bb699e6021dff05ddf4642572c801a0c1700002ab7ca26028f6a4d7df3e806694c01a22f480002b386f6400270800540603a69da551f2b4963b6401a5fd578002cbac0e400270a021f3b7d79f462cbb3a001a0c5578002abe72e6019ea82de5f4ef0197f0019f387b8002a487c240027038043d7be227d62aa16b7006764ae8000a7478e90009c0000b6180bf60f0047cdbc7c6710068e886d000aef3b298088b956e77d17b2bf3e0068343b1000ad10c690009c1001502003861006560c00008601da36ac59f4ae200750019fee08c002ad11d26016c625535f525b02d7c019ea2270002a51a6a400270600db751419f5c2e698c8019cfed9c0029fa74640027020273a4eed5f40674b5dc01a1d43e8002bcfa8a601a58f11d9f4e77e2fec019f4d53c002af3946400270000540a00aa453801f5f81e2d04019c750680029d664668000184038769a9a3e98d50a750033f51f2000559ec3cc02740f012beab8c3cb70033c1c4f00053b4a34c02a1b593cbea8732f3a8033ca1da80054aaebc8004e1000a80c0135dee66bec1163f8a8033894ff00053e1e048004e00015c1001c38ff4b960c077e6c8719c40064fb347000a3af699b0056703d2afafaa6584000ce3e2320014efbd12001385800010ff7d91eeac7e377d13f300656a6c1000a3fafc90009b00018420023710095a0) ?_)
      (Good.of_replay (fuel := 24) (code := 0x40444f3e443e8be80b44803419f3100055305d4c0347fb1e53e9d2669868033e912c00054426c48004e040319046563ea0582aa88033e03d280054426c48004e0e000043015cacb222f9dd033cc000d15d4f00015d111b3c041dc2d0fbe8e9501db0034123ae800555b4448004e00005b0e0000420030850056d4ba2efafa39af5a00ce3f3ac0014d725f300c601aa36fa81a5ad5600cf803680015182fb301067e26e2fa3b5ce44000d045f240015593972001385005aa77e4afaf61735fe00ce49e200014db401300d13e1108fa756b709000cfa204c00151b9292001384002a02005705600a2d80ba1f600259570019c606780029bff924002708002dc4010ec3000021ff88ab682afbd7fdf5e800cc241cc00146a02f3004b01d174fb0701bff400ce1e7280014e948b340000c0002dcbf9b59486dbf4150372d80326729000051bacd48004d8fec70e28c07ef81c56960063ec91a0009fe0e990009b1002d00) ?_))
      (Good.of_replay (fuel := 24) (code := 0x81138fb4977c7ea6c548006a2062d000c06a20980e47dcdd57cb2db082d00696c543000b98bbd980aa0788ae7cf33bd28c0068a0457000b03c83980876759377d192406de0068300ef000ad304d90009c0810142c0be7c92fd54a10069d884e000b47e4690009c2002041002b808189c4c2997bf9dd74df006c39c21000c984f790009c280e8cab5697cae19b08600697c264000b27ff7980b98012b47ce23e91d00068d4628000aef0fd9809c8fe84c7d01ff03ed006873ec7000acc71790009c100150080fd8d51237c971ace7d0069ca40c000b6d8be90009c280b3a6522f7ce8ac50e30068c086c000ae4bcc980918528ed7d0e14fcdc0068503cf000aa339e980b0e5ca857cebb20a890068b73fc000ac4d7c90009c2001501807388f3027d2ed262040067f23ac000a89c42980957693c87d09c49e9c00685ce9b000aab05290009c2806568d3067d3e349bd50067c7547000a8abec90009c100204080cf55049d7cca3679b60069202d4000b28ba9980b6fded517ce50050e00068cbd91000aed8729808bd5f0307d144c2d0600683e18c000aaba0e9809ede2d187cff786c2000687b738000acc82f90009c2001501002040002b82006f0180945518a37d0b01625d006859453000ab9fa2980618d4f4d7d4266fc580067bbc2f000a96fa490009c18054ab4a117d5067bc0600679591d000a8874f90009c080ac25797a7cf0e930a00068a753c000afc8ab98080cbd8267d205b40f100681b4c7000ac99aa90009c000150280223aef7d7d870a4827006706337000a752e29808a35571b7d16137fd9006838ee7000ab64139805baaad467d48cd3ead0067aa3b0000a94e3090009c18042d2ae377d63c51b04006761c10000a829e690009c0002042002b810063c08109e836237c896326960069fa29d000bf8a4c980e5901ecb7cb1abc4e8006970428000b81abd980a2158cbf7cfbf22d37006885ff0000af75449806dcd2ad07d3511ac060067e0b6a000ac24eb90009c080db05997d7cbd5122b7006949e82000b3867490009c2002041002b800036c2013981) ?_))
      (Good.of_replay (fuel := 24) (code := 0x2069c0a9bd1ef6259031400345d8f4002b89cb62069c0a9bd1ef62590314003214dd8002b89cb620474fbb211f1cf7781c0002e9ad8c002a82fb220474fbb211f1cf7781c0002d9465c002a82fb22036c0840b1f2f55428d801a5276d8002c8a97e400270400540204a85feae1f19623c4e0002fbdd7c002a982de000270800ae0400db0206c6689261ef31f0c0380036dbeb8002ba222a000270b000021) ?_)))
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x1f9e4744c6183e75ff9f9005d8002c00095999e90009b0ff0bc296b93fd7700216803158e4f0004ef4a1cdff31891072fc350ff1de00cb52b7c00145512720013600016c5800010fe990556d97f284322d6006395b1a0009f55e990009b0002360002502) ?_)
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x3fe4cb64b6bef32f7fbf00330f83280052bad14fe883c4b827f39c77b0c006376d460009f248790009b0808a37e2287d1610b85a006838f68000a9ce6998061a728357d424adef00067bc104000a7c3f590009c1a0000610173822bb6f9c3ee361c00d1aa8080015c4e613011e0b83defa21a0879e00d0907f000153d4213014aefbf40f9f078f69200d1224ba0015820572001384002a03011540fd76fa2b3cc8dc00d0748480015560fd300de0b6742fa677a72a800cfc8dcc0015125c92001382002a00006d856019766859df4f6e766a0019f229f00029fb006602272a5eb5f45a209fac01a0de708002a82fbe400270a019056201df4fe973214019f0d648002a06702400270600cd2a8765f5d25ebeac019cd69480029a20c6400270000ae0800b4c6c017616e053ebcbf434b80339479100053bb4cc8004e17fc0abac967defeac4970066090ea000a341b190009b10016a00095c2) ?_)
      (Good.of_replay (fuel := 24) (code := 0x8091feb4897d0d900977006851c2a000a9a7079806d0c23c17d35e3ea700067de6ba000a7654590009c18033835bd27d745a4b5b00673644a000a6983190009c080bfdcca227cdb3f87420068ea316000ae34729808d47cff77d12b7d873006842b17000a9a537980b3fd48937ce84ccb3f0068c1aca000abe52990009c200150180963017f97d08f9987500685f402000ab0c2f98074890a9b7d2dbb3ce30067f54ce000a8b53990009c10015000036c2b01182c4742fa280bff9400d07dc9a001535709300e86a1190fa5c2d9f0c00cfe895c0014f0d3f200138340000c0005ac8006186c021b32c0cbeb192838b0033b1b46800540f0848004e17fce3821247de1696ec500662a844000a3773a90009b10016a080e81cb3567caeda2633006979a41000b2c1de980ceae38867ccaee54fb00691de00000af802c980a92622dd7cf43316d000689d57f000ad1bfa90009c1001500810e455d5d7c848951dc006a0b5a7000b74f4990009c280bd9f676e7cddb639d70068e27d6000ae1e20980914e87657d0e50be1e00684f8de000a9b968980b5733a967ce6b1febd0068c69e2000abec3290009c20015018092dfe7c47d0c99af4c006854956000aacdcf9806eb263277d3417fbec0067e3708000a894c490009c100150080e5fd753c7cb132e1b1006971d42000b290bd980c13c7c9e7cd9bc968c0068eeee8000af2793980a740d5907cf64762a10068970db000ace1c890009c1001500002042005881809d95ac1b7d00e04b82006877423000ac797b9807f656a867d21e27ec2006816ece000aa0e2890009c18065b8cec57d3ddd91c60067c8450000a9a95790009c080bf3a1e9f7cdbf279e60068e8013000b0d4e7980a6444b007cf75c54f9006893c9a000aded0290009c00015028030b564067d7763342800672e654000a7b8fd98087026ac27d19924a6700682ed06000abfac09806d4f34677d359adf090067df378000a9ae5d90009c180465674ac7d5ff5878f00676bdc8000a905be90009c0002042002b810063c000eac2) ?_))
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x205f772c111f01d72a1b00031df334002b31dae20438eb2c61f212544c6c002e8293c002a6ae06203c6dfa101f290e20388002d615a4002a3ef36203479013b9f31d91532001a4a4f5c002bda2c2603b6b2f351f2a2ca541401a639094002c6bb724002708005400008106044edbe551f1f9ec4934002fb3570002a7399a000270800db0380cee331167ccab3f1f100691e9b1000af0d6c980df2045327cb8c8d7a2006958c1a000b1536a90009c2c000086029ba22d9df3daa0d81c01a257a50002acd31e603233fd891f345961e4401a42506c002b5b6f6400270a0235fc44b1f449edbff801a10d85c002a4df6a602c35659f1f3af0f54a401a2dc250002ada98e4002708005406021abe8f55f467b2decc01a0b72d0002a5e5ea6015db0045df535a8bd14019e76b200029e6916400270000540401080204190ce399f235bea7c0002d77d98002a5e5de2035b5f8e81f307b7341801a4eb948002c77eaa400270380b033d1bd7cec75733a0068b4e97000aba5b39808feb7af27d0fd50df900684b1d8000a9c04b90009c080c411f89d7cd69e30190068f8bd9000add1ed980a4e109e27cf8e1dc5600688f33b000abe65190009c0001502002b80002d210043a2009f4000a0e1) ?_)
      (Good.of_replay (fuel := 24) (code := 0x2043b3a2855f20fc3206c01a835e54002e21a92780e34dce4b7cb42b0ea6006967fb3000adc113980c59e38307cd4e9fda30068fe1e0000abc8ef90009c080dcd3d5057cbb52c11f0069506d4000b0226890009c20020400021e181244b9f6a7c6c019f90006a645c5000bd835c90009c280e26aeaa67cb525d08c006964be0000ae22af980c665522c7cd40ec88b006900d2f000abf8d190009c180ec925a3c7ca9eb1c7600698a278000b0843690009c280b97860187ce24707f00068d4484000aaa010980c98657487cd09ca68400690bbfc000acf3f190009c280a6266b877cf77d16ec00689366d000aaba7190009c1002040812230ea477c6e5a82ac006a5bb04000b54743980cfa847177cc9dab1c700692153a000af47d2980e63437117cb0f656680069729d6000b19bb390009c2001500002042809d123a507d01704677006875955000a9e3e4980c61429c77cd46823b00068ffb86000ac3765980a1f7681e7cfc1336a20068859bf000aa2fbb90009c10015028076772b217d2ba08a140067fb3ce000a8962d90009c080ddfd7fc17cba0a03f2006954a2e000ae8ae6980c6e002667cd387b1ce0069027e6000ac7c6b90009c180e39570d57cb3dbe157006969014000b0de6790009c280adb17e587cef36914b0068ac7f8000aadc59980d1c6aabc7cc784b294006928d54000ad228590009c2808f531db27d107bac6e006849369000a8c5c6980b53b8c007ce6ef2b640068c5e18000ab054890009c2001501002b80004d42007a4100df80e01ddd50809f4aa2def54019ff9308002a0edca7000021a00006101624f9720f9d6d321b800d1703ba0015502e13010924b924fa3877dde600d04e45a0015132572001381017a6b7a34f9bc54ddcc00d1c2258001598edd3015357958af9e740eff800d13e28800155b12d2001380002a05800010c04724f5de3e88ced35c003422f40800547de84c02c40a3c13ea61e74698033d06f78005382a8c8004e0d0000310016b00045520053e0005581) ?_)))
      (Good.of_replay (fuel := 24) (code := 0x2c050c2f2f03e7e47ceae00344213880054c83dce00004340000c000344b000021fef64dbcf6fc741eaa6000cac9d2c00144761f200136101843a3bb6f9b18ad34400d1e3ed8001581daf301b2c67ad2f97e3def7000d2880bc0015d1a672001385800010c049d16d773e85e2339700342b83e8005417a1cc05abaec943e73578f01803463538000554f7848004e150000310016b080f3fe34757ca1b389120069a5ed5000b389ec980db9f293a7cbca7978e00694c121000ad0e9d980c4365ba27cd67622e40068f93bd000aafc4290009c180da2a5bc17cbe432bc6006946d24000af7e4a90009c2002040e027673a3e1f40361777c01a1dd674002a3f9aa602fa58e895f3729b043401a397358002ad7efe602acf8bf79f3c79beff001a291408002a5ba564002700005408008100008784013b8a00c5e7f059f5da39f944019cc23180029bf872602834a0fedf3f550c9e001a207694002a57e8e602f1cdbc5df37c006db801a379e24002af04a6602d8618f21f397f221b001a323380002a6797a400270400540a01e5a9f971f4a1a365e401a011620002a130be400270000ae0a0131bb23f1f565637634019df60180029e418e4002704010803a0000600003a2018c05f54e5b788201e188f4280185fcea00026ffb127fc8264bdabf11c70e7c8032cac90000528ccdc8004d97da593972f80245c4dbb0061fa8c80009cc41490009b1002010) ?_)))))))
      (Good.of_replay (fuel := 24) (code := 0x3) ?_))
      (Good.of_replay (fuel := 24) (code := 0x1c9f30275f73a04380b8ea00182c5f400027e5c2a40026cb6ed87ed3bc796d50463802b11e2400044e96a48004d86ddb0fda778f2daa08c7005623c4800089d2d490009b10021c2002370) ?_))
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x8053a258207eb83cb50400218724b0013d633f88098bb743c7e010152b6001c838380010c1b2780009c1809de795627dd9e16a8b001e8ad35000f95a0f80009c080f668e16e7d2d05d5b80018d69d8000e7d817881609abbd47c5df6a890001612dc8000cc9de680009c1818bd5bce07bffc624e20015da4c2000b7a83280009c0002041) ?_)
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x8224b5581c7b494056e60010c1b2a000bac5bb8810e529eef7c847a9459006a0b8ee000d573f4981f96cf37c7b79a9f26f000e7d81a000b17f4680009c20015018233226b927b35f8ff4a001018798000b49ded8809a6fbc837d0452f37000686d01e000cbb4209805e9bf0467d459a4f5e0067b2fa4000c7bb5590009c08105861dec7c8e41af9b000dca281000a974dd80009c2002041002b80) ?_)
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x203bdc988a5f29af1a4f801a6537b000324ece66ff9e7928507e14728bd70065b6caa000a81c5390009b18040ce1dbe7d65f504f400675bf8f000b84d6c90009c20016a180bb1974c17ce07c85c40068d9d86000c717e09ff26aed2d6fc40a0d28a00cb395160015ab14d3fd6bae29f1f9711f5e38019472f3400297b58e40026c6800019000b488010e840c59f45ad3dfc1856a4803620bbd0006dffacc8004e17f3d28e0057e7bcb50a60064dc1c2000a1602d9ff303e49d8fc36708a8400cb4fafa00153aebb2001365fb7f0852a5fb78d03d680190726a80029ccbae40026c3ef4a3b902bfef541516803132d260004eb7b748004d8d80d98f79837cbeee2422006944a4f000bac5be90009c2fda92eab64fdd3d77b5c00c80d8680014afdf3340000c8002d87fe6dab164bef0fabf298033149f80005bbb904ff2055ae6d7e9a3e3fcd00649f3ee000aa0f1090009b10014e0002eb2005b71) ?_)
      (Good.of_replay (fuel := 24) (code := 0x204aebdec41f18f0780a001aa0c6f80033bcfde601ceb7c8e5f4baa83aec019fcab10002c05e8a6011ae61675f57e28611c019db3e88002b50b72400270203239e382df3452e2d2001a42650c002d3b6fa400270a0123327735f575283cc4019dcbdf8002a4de566800018c04c78cc933e82faac9000343414f80056f742cc02e0cc5303ea42a5dc08033d5c200005551c748004e0800a817fa928780b7e090bc8b40065d02b0000a63b3c9801fe2af6f7d8992a5320066ffc2c000aac0bf90009c20014f000386180cb3894f87ccebe4989000be99f6000a81c50880a10343d87cfd1ec6670068827a4000b75c6690009c10015020070a181151cdfde7c7cecbe60000e3565d000a9d75a80009c2b0032b0cfa4fb2144963200cddbcb40014ef32d2001385fd1ce94301f9c4912d540193c70f8002860b4e40026c7f9ba911983f40fbe0ac803267d2c80052138a48004d840371e8d493e9a4bdf288033f105a80056094fcc025958adabead5c0e5c0033bcea4000547cd748004e0c046e648003e89135b1d8034222c30005855d4c8004e14012b673e7bec1cb3ef4803387810000567c5fc8004e0580609e74197d436ac8210067b8f90000aa7b7c98048d49cdb7d5d4162a90067730f0000a87dae90009c0001502ff95e13d58fbc9d94cd000cc44be20014d4f4f20013600043c2009dc5f54f625ab601e07c32a80185fe6b00026ffd7a7fc194adfd3f18c53f3a8032bb9bb00052606dc8004d9000a70c0799ee7ba3e514454608034d18c80005ceede4c0400d65713e908e42d780340c919000577be84c070de39113e5af34f360034b120a00059ba1248004e1401c6af7173eb74b9cb18033a2a4d00057a12148004e0001020c0c0a3acffbe01bef903803606fdd0006187e7c8004e1401d3e24a4beb666e9d08033a4fb70005490cccc03e5f4aa93e9263a61f00340755600056c12c48004e140045c0de33ed148150800336090d80053ff27c8004e0ffd605b3797dd90ca8d600663e051000a9331790009b080d1601c027cc7f5c84f006927696000b643d59806c54013f7d36ac74ef0067dc3c4000ac4487980b6da187a7ce527b0890068cb5f6000b08abf90009c2001501804297da8e7d6404e00c006761184000b198c990009c0002b820058710090b2011ac1) ?_)))
      (Good.of_replay (fuel := 24) (code := 0x815e95ca7c7c30bdab8c001820949000b402d18) ?_))
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x81b2386c887bcbc72178006d18f300012c01149) ?_)
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x40dca1ad1a3de1db8d3d800692ee3000576877c40ae080dc83e16c25eda800638fa400055e093440892290693e400b4dca0005d16e480054e2964408bd58d603e3d0a33638035186e70005a94854c0697d6d983e63186b2b8034968e180057a4214c071ecb5f13e59c85ea60034b4fd080058d52fc8004e1000a80001020c086c28d923e42af8bac8005f961b00054d38240004e1001b60002100c0d43c75d83deb7583520006ead0a800571a37c0004e140be4811623e046a95db8035fb0a5000621a1e4c0970a348e3e308a98968005f50d2800553dbcc40694f581e3e634b3dbc803495ea40005c2c5848004e0800a8040ca269ad33df6f331d3800671db000056c12ac0004e1406da019533e5e8838590034a55db80059cb90cc07df3a54d3e4c77733e8034e1f8b0005854decc0591264b5be7529dfcf80345db8e80057000d48004e0800a804099c89d05be2d797b1100355235a8005c2ea848004e140608dfacb3e6cf030600034773f1800573738cc047c19ea7be88238648003424e8280054d8becc05c3bd0523e71b09df10034686eb80055ff8c48004e1000a80c04e584f923e80ed979480343a2b880055b8014c0409963863e8ff5715200340e473000547c3148004e0800a804077e1ccc13e53313f4b8034cb072800598bd9cc071173a1f3e5ab450f88034b1f0a00057ff9d4c05c472ad23e71a4237680346895600056bcedc8004e0800a80001021002c40c0530d20043e7bc5379d8034499f480056fa404c0460d5212be8a0089fd00341f79900055a146c8004e0c03b9e094cbe9564eb948033fecde00055b98cc8004e0405dafbec83e7017c2de00346d63f00059431fc8004e14033bce6db3e9dfa74218033e6c6b0005455274d000030809df47c257d00786f3800687877c000ad205e980895fefcd7d16fcb4c50068364a5000aa934b90009c18065afafd97d3de77eb80067c8299000aa76ba90009c0002042002d31005a308110a33a707c81e78293006a14bc6000c1e9ae9812cede45a7c625e3874006a88546000bba9be980da42477e7cbe28c3b3006947286000b1966e980a7cf24327cf5ab4f8d006898e56000aed47890009c08139dcc5497c53e800dc006abf6b3000b60c7d90009c2002041002b800036c2011971014670) ?_)
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0xff36810b4efc2fc3dd2200cb5e6540014a892b3013777fc22fa05ce36dc00d0e2748001541589300e640c030fa5e88b8d800cfe1f420014f0de1200138300b25c2bb0fa9702414a00cf45bb40014ea56d20013810184179a66f9b1b0eee200d1e375c0015da1e53013196d2eafa0c3e4ea200d0cf5c600153c575301871a768ef9ae6094b600d1ede28001587d092001384002a03014475b5bcf9f792943a00d10cf3400157fc753010c22602efa35339b6400d057af800152c5bf2001382002a00006d856025bcf1969f4208db67001a186e04002a714be601b184a175f4da7887d0019f7190c0029d8f8e40027060108a3e265f591f447f8019d7f6940029b832a40027000081080087c6c03c7239bbbe947d85be0034015d000054b160cc025e5280b3ead05ab898033bdd15000535f63c8004e0c023eed9443eaf269b198033b822b000537d21c8004e000102150000310023a000a112) ?_)
      (Good.of_replay (fuel := 24) (code := 0x1010f64d704fa31a4058400d061f80001514131301357296c8fa0804cf2200d0dbe1c0015644c3200138500df68bceafa65fddf1800cfcd0600015192632001381015dcdf5e4f9dbc5b54400d1611880015b48553019f197bb6f993f2192c00d241e48001604be720013850152aaca72f9e7fe7e6600d13bea00015b61833012375b6dafa1bb4815a00d0a1d220015586a72001382002a00005705602661c639df41546b11c01a1a83ac002a9f492602084cb701f47bd7960001a07d3380029f4dd240027060192f82809f4fbb9cc98019f154c80029fcdce40027000081080087c600915bbe4df6130b72d0019c300b40029a8c926022802c711f45934219001a0e11e4002adbe926019c103145f4f1d44cf8019f30a98002a1e0da400270601a3a028a9f4e998fa08019f477bc002a57a0268000188005b80010f95000031002ee0810b7cdfc57c87a16ad6006a005fa000b52985980c88d8f1e7cd1aea9b4006908599000b2985190009c081272535287c68d3856d000ba2d18000aa4d1080009c280cc29bdd57ccdb49404006915014000acef46980a9c485ab7cf38556ba00689f668000aa3dfe90009c180c20d283e7cd8d6f98c0068f1bf9000af616890009c2809a488a287d047ddecb00686c829000aa57eb980c722f4627cd33dfaba00690367c000acbc6390009c2808b9e77df7d1488cea700683d688000a9f9e690009c100204080efed91b77ca63406fe006996ab4000b445ab980c386f4ed7cd737325b0068f6db8000b1855490009c000150200588180eb3afa0f7cab6713d80069852c8000b03c249809cae2fbf7d01ddd9f40068744f2000ad359590009c1808e8b6f747d11560488006846b91000ae10d79807ff1875f7d21499029006818a24000ab00ef90009c100150080c07239ca7cda9b20310068ec348000b508a490009c28083a5808b7d1d3e99470068243aa000aa4d13980545c4cb57d50bd8746006794a9c000a7814c90009c1804362a4c17d63290a1a0067635e3000a80f4590009c080b6aa3bf87ce55c48080068cabce000aefb9c98097434f6b7d07cc5f91006862b92000ac214c90009c1808747f2d77d194654a100682fabd000aca4499806f8c2bb27d332abaf80067e6086000a9c14e90009c1001500002b82004d41008580010142) ?_))
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x202ed3cc375f38105c61401a36a408002a96d3e6032338d6c1f3459dd5f401a424ee4002b3e30e400270a026770b52df413d2150001a1ac8b0002a5c6524002702020bca1035f478082d5401a08823c002a265aa4002706038405de51f2dad4e70801a57e5ec002c8ceaa602f321b7c9f37a8a90cc01a37e6f8002affe8660357111529f30c779aec01a4dc2d8002ba36be400270800540202efef2585f37e0eaf4801a3737b0002ac9c1a6033a3d3e99f32c419ad401a475cb8002b6d28a400270a02883272b9f3efefe3c801a217868002a7e322400270000810401080ac046612f6d3e89a4dcfa0034208450005459a64c05bc7468fbe7230b190003466e24000559941c8004e140405ba0923e9038dd7880340d860800540e0048004e050000310021f20023a080f9c449727c9b4d74280069bbcae000b76e92980ea4550f87cac76df800069819e3000b2cfd9980c59d6dc77cd4eadc7a0068fe1b4000ac775b980d52c94bf7cc3c53f6c006934eda000aef5ed90009c200150000204181052558227c8ead27640069e791c000bca97990009c280c844ab657cd1fef0270069075ae000adb1b9980d677e71f7cc257b6120069398da000b030f090009c280a9a0f77f7cf3ac582900689ef04000aa8ce7980cad54b337ccf2bac55006910559000acfdce980b41d0bb97ce829e77f0068c2180000aa838c90009c1001502002040809b5076f17d035cdd2d00686fdc6000a8f89f980b678f0c57ce59272220068ca159000ab68b490009c2808314dd8d7d1ddc898400682274b000a821ed90009c0002041811205d4317c805d089e006a1a3f4000b52f5d980d55e16727cc38ea1f60069359e6000af6eb5980e766687c7cafa3c0a2006977042000b1df9b90009c200150080cb45dcf77cceafa7a5006911e0a000add8ca980dedaf4637cb91568e7006957c60000b048df90009c280a639c4e37cf767df41006893a6d000aa8409980c6eae0447cd37bbaa9006902a44000ace626980b6178f7e7ce5fd71ac0068c8cb3000aa8dbe90009c10015020020400036c100588200b28000eac2) ?_)
      (Good.of_replay (fuel := 24) (code := 0x80e3be6d777cb3ae93a5006969974000b6e700980d8eba0ac7cbfa2fd90006942580000b1ba2f980ba87833f7ce11cf9150068d7e5a000abac59980c674a0f27cd3fdedcf006901084000ae4a7f90009c200150000204180f17406847ca483ad8300699c618000bc652890009c280c69e25c37cd3d036dc00690198e000b0807f980a176937d7cfca06804006883f4c000ab22e3980bb52c5c57ce03d81670068da9c6000adb32d90009c200150080a768769c7cf61bec63006897910000ab23a7980867d37a87d1a23cc5b00682d2c4000a83f9a90009c000150180dcaa1beb7cbb80d41f00694fd66000b5bf22980c4db17507cd5c0cd6e0068fb77c000adb299980d479d9de7cc48a689f006932700000b0418b90009c280a16eb21e7cfca90ae4006883dae000aabfe2980ba2b1a9f7ce1828faf0068d6aa1000ad402b90009c2001500002b810036c2006f0081487ce1bc7c438435f5000c76177000ab32808812e534ccc7c60ceed17000bafdc5000aa7d218811226e4d87c80383f0c006a1ac30000b55f6f980d69168477cc23b91ff006939e8e000b240bb90009c0001501811d11068e7c7411069f000c03c69000aa0ac180009c2002b800036c2) ?_))))
      (Good.of_replay (fuel := 24) (code := 0x820bf999f07b64082717000e2f281000b267ec8814aa2b43a7c411b39a5000c874aa000ab41d9880ec802d6c7ca9ff3988006989e3f000c2318390009c081dafda85a7b9cee046d000d402e5000b025f080009c2002041814a96b2707c4128b380000d7321e000ab4183881164b853f7c7b9bd8ff006a2b56a000b7ae1b980b8f493be7ce2d7e6990068d2870000b12584980a65a74097cf744080c00689412f000aee2629809477c1547d0adb7601006859b4c000abc5c390009c100150000204180e6c616ad7cb0550a00006974b5e000bcf44790009c280a616480f7cf78ec94b006893317000b38771980fb961f807c9948eaa3000b893b0000a9379280009c280956938537d09d33c9900685cbea000acd1a49807499a4907d2da924120067f57fe000a9aa4190009c18071d3ce0a7d30aecdc30067ecff7000aaef4398040cf46197d65f3c3c300675bfc4000a7bd7890009c100150080b0362e7f7cec72db3f0068b4f16000b1bd5a9808f9044067d1038cde6006849f9f000afc02690009c000150200420100588081023d47be7c91e741ef0069dc4cc000c7809e90009c2009c0100a74081e7339e4a7b8ed0155f000fb4cb2000b0aba680009c2) ?_)))
      (Good.of_replay (fuel := 24) (code := 0x81375e03847c6b55211c0019dd39c000ba918e8) ?_))))
      (Good.of_replay (fuel := 24) (code := 0x4045b4f1ff3eef50abb08011aa47100076e966c40789103483e76e45c31800e87f0a800654c26c0004e0703d81b2e80f7126ca6f0002528f0600162d1ad103ef1c8408f6f7ad4b4c0021cf88200162d1ad10218f86652f90d0b339400d4089a60019b605730210c1a85ef9162c0df000d3e859600188966d301e64109c8f94552357600d34555a00169ffbd301adf76c1ef9838c8c3a00d276cac00161a0bf2001381c0537317b53e7b55663280344af0b80054f5a2cc0623158fa3e6b22aa9200347cead80056443f48004e1000a80000b50c09da4b8293e2927e2f2803562ca00005d3dfe4f01c1baa02af96dba587e00d2be2800016385dd20013800016c2002d44008a8200a101029add6720f87beee19000d62b6de001b3932f200138504421915b8f696a1689e001e3f8dc0016713d3000138400e48200fb0102cc3e2ff0f89817bdc8002c9786e0018ef9950001384012800012b43fe45319e0400000000000592f0d1b000021804c2c001e7eb69e74ae00266ae100012c0111880d964b8047d6802d1c3001a030ea000ef628c88083eeed407e34a6530b001dba59e00117484e80009c2001501002040002a92) ?_))
      (Good.split 0 ?_
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x1f54cff2b4201e2ed07900185faec00026ff7e27fc5f24bba3f141fb47c8032c5abf800531795c8004d97b4f98c0eb8280aab07c005ef1ad200097e91590009b1802f8cd6c77d78a4088900672b26f000ab47c59a00006100bd6511bafa8b037ac200cf667b200160c0bd200138560071c24c69f6352cb340019bd952c002a2a8fa400270bfdff145573ef860fa4880330390f000534d6ec8004d8000b50c095808d04be32424fae80354020b0005d48c8cc02869b66abeaa4a12090033c527200056d070cc0066ffff1becf0acfed8033661e200055aebb48004e040439387643e8cb5219e003417a20000594bc1c8004e10010208015c17f4c8e94067e6b7fedc60064fd502000a1954d9b00b9bfb44afa8efa4b2600cf5ba2000156830d30068c2d5eefae6d3eab200ce716ae0014f9ea12001382002a05fe08787119f8ca9b46900195d349c0028ff02e68000190005b07f6a759c9e7e4bcb553c00653f3de000a480a590009b1002ec20039f1009742fd582f0ce0fe28ab017200c7728f40014765f53f1b0fcb122058d713d0401810cc3800268146e7f68a868c1bf76ad8e5380320032b80051846e48004d9000a7079438e77638484a23449005ced4ac00094aede90009b1ffa043580afbbeb9e30e00cc5e8f80015a2a153fc1f40b87dfad05c759c0191b2f44002940cf240026c6036f1452ddf2f1f6e4d401a5326bc002d9dc667ffa3c0c3e3edc2e04e4003345e8b00057136148004d8800a797f80e581687e33f35d62006572065000ac0c9d9fe89d3d572fce72e8cbc00c9d989e00157514b2001361fac32b82cdfc3dabdae8018f088d00028f444a40026c6ff756563e37e402d88a5006557d9b000ac98bd90009b1000b62002cf0fbf08e6d58ff9e58ff4200c4fc2140013b2d033fd4ea4d35df98fe60d8801943333800299f89640026cbf5b9decd9bf8456d4278031e72a900052654148004d8001008803da90054087c31fe14ed819e12e37d005ff9ff20009e478390009b1) ?_)
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0xfa2b1f25cf016f5dead800c24c49c00136e0773ff98cec535f71ec2746001999c13800299b22a6029b032931f3db4f3af401a255968002afaac6601dcac59f1f4ab7171a8019ff59d8002a350a2400270200b684b669f5eadf6efc019c972440029c09de40027060324db5659f343d0e58001a42aa60002c5a366602ebc09f5df382a7b7c801a3652cc002b8c7de400270202d66d74b5f39a17999c01a31c988002b1794e60212faaa31f4702e2ffc01a09eb88002a438ca400270000540400ae0ac04fe64c80be7f39996e00343f3fe80055a0ee4c0364443973e9b39a0b50033ee6de00054494cc8004e050000310016b20018608059744bb37d4b34d4150067a3ad4000a7bddb9a0000600016e200e825f578b9e51a01b634e02001863b2b8002705eae7ff0036b9f3ee728c8fe80332ba3f000530f67c8004d97d3530092280976fcf6f0061532260009bb83790009b100201000a0d2) ?_)
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x100d49f9ba8fa71bd202400cfac3e40016096bd30239b268acf8e89e766600d48baae0016bb417300f7081016fa4c3cf95800d015b3c0015d18e52001382002a0500d134c150fa7575937600cfa1e8a0015af2953015b0691def9ded291da00d157c9c0016595dd20013856014e7d03ddf5462b6354019e49fb0002ad1d364002708002dc40087c2038fda6141f2cdc1f82800303dd9c002a2a8ee20295a46551f3e132b9b401a243d40002cfd85a601ff41c56df485b6b56801a060ebc002c1d5f6400270203a5671705f2b5edc4a001a5f8db4002e57ee6400270800810400ae0a0069ddcbadf63db1e334019bc3cc00029f6e5e7f9c9f1e38bf3ff7c34c803269df000052315ac8004d840484022c7be87992a658034267cb8005690e1cc0387b9560be98cf9d6c0033f52e580055984648004e0405e5e997abe6f577ee080346fbab0005933f7cc04f0cf74a3e8027b4d180343c790800582ca148004e0000a814016cf6416bebd5d399b003392e13000536e944c048cde8c4be86fe1a0b00342842c8005600ab4c03abafa173e965c7c350033fc12900054ed76c8004e0000a81001020c02be46ade3ea682a9550033cf5f300054b77a4c02293088ebeb09fcd330033b437e80053ec8b48004e04045fbffc4be8a13791380341f428000573d994c03f118a8e3e91a12435803409800000558f834c02bb829d8bea6b2be7a8033cedca00054b13848004e0000a808010215803fd5c8597d6702263700675932d000a7e5ee90009c2000b710043b000927200a8e1) ?_)
      (Good.of_replay (fuel := 24) (code := 0x202bc6a0a89f3b6a9251801a2c4e44002f9ace260236b120a9f4492804a801a10fc60002cf74a6602d4a77899f39c0a5e5001a316968002e6b53e400270800540202048e0e91f47fee313401a0717a8002ae445a602c15a6649f3b13d0d7801a2d5794002c560d26026ee798fdf40ba598f001a1c4cdc002ae8fe2400270400540ac045c77170be8a4ceb5f80341e9b8000561026cd000031000b72000d20002ee1815733e1857c32fcae47006b42363000ca9850980d46d482a7cc49845f7006932433000b71f51980b9a9e8b57ce210950f0068d4f13000b145d890009c180ed00a1a47ca97110de00698bc1a000bce66f90009c280ac0ed2347cf1020c8e0068a7082000b1a49b9808dde72147d121328e9006844916000ab939f90009c180ee2d8f877ca823fde1006990226000b728e8980ca3dfc427ccfd25bf600690e430000b0f45e980ab279d2a7cf1ffc0a00068a404e000ae5d8b90009c00015010020420036c00058810063c2) ?_))
      (Good.of_replay (fuel := 24) (code := 0x7fd471fd347ddabd710700663a107000a611079807b40bde77d2667e57a00680a092000b23e1f9805a8484ad7d4a0cf9f70067a6d30000ae0d0390009c0a000062002d65fac6398519fc3a79d154018f0e5200027e7d526009e446fd1f605180a64019c53b88002aaf2c268000180005b97ddccdcda17feb85f1c00062518760009d4f3f90009b10021d0) ?_))))
      (Good.of_replay (fuel := 24) (code := 0x7c5bee5e308173d289bd00602e74c00099e3ee9) ?_))
      (Good.split 0 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x2081da6ae31eda71cdb380046d9578002d32dc220196fa3ffdf4f75d3a34019f215940032e3dae7fe100aa2c3ef73e99d18033062a50005637c4cc05cff86583e70d97ec180346b09d8005b99074d801cdfaf4d7d8cd336b50066f7843000ae500c90009c2000b710016b20021e180c50266207cd59587fb0068fc005000e2536290009c200386182076346847b6a2c075c0011b26d5000b5d171880317d03e87d768b36dd00673094e000cb41e79fee15b0d66fc8a61a35600ca9a66a001576b5737fdbeade7f3efcaeed738032f9c0e000561caa48004d88005b17f909177da7e2344bf32006596324000abdb8d9fe5e5c0116fd15243c5200c97cc4c0014efae73fbccbd6b49fb272ddd8001910c73c0028af74640026c7f9f877902bf3ce49af600327016c00056085948004d90010087edec66ef17edf3c375a00641aac4000a2a5ce90009b1bfd634fcb91f979fe96a001946087c002aef5aa7f925e5309bf4acc7cdc80325437a000538cb9cff5227fa9c7e6591ab3e00650982c000ab9c9b90009b20014e00020110021c20059b00071c18061d43d797d4219d4f60067bc972000dfbc0e90009c2008841009380) ?_)
      (Good.of_replay (fuel := 24) (code := 0xb018c2e49a6f9a8c9b72600d1ff858001d6cb5f2001385ff38fcd949f7858761540198aa5780035ab92a6ff71e3ebd67e43e717b500654feeb000bb53089feadeffed2fcc0f0475800ca2818c001791d113fbdae7ced1fb1848d368019128d18002980d5a7f9709d0bebf45de327100325e07200057fd2848004d9000a708010080015a080167850000320039d0fa80c7f07301180022a600c2c691a00141b84f3ff58f424c9f76345571c0198fa400002d745d27ee795f21abffcc924ec00311ddfd80050daeac8004d8800a717df48a38cf7fd308baab006277f43000a29da09f9a45bb45101f863af9400c19242000135b6d13fb6262e515fb96e0610001903a4a400292260a7e3c30f5b8c0ab8db57b0030295e20004d0efd48004d8800a7100100875f1d5f01b87b4c10b38005a6244e000909d3b90009b1ff0384be9efc6610d34c00cae80060016d808f3feacde5469f81b63f6680197545e0002b5b7767f891b7c75bf5490fa6080324103100054b0474ff4cfa01787e6b0e2a8e0064fe399000ae379b90009b20014e0fdc6edd880fdb49fbf3a00c847cd0001470d5120013637fc907e2bf3f10d6be120032ccd648005638f04ff2b34ea477e8ec45e1b0064b6021000a83b009fe0f9e752efd68303bb400c8d97640014659292001363fcfa29e521f9e955528801937c460002b3bd5e40026c800804000ad0400b3c80166c3f0117fe1dbfe277e0e28031472c00005118b14fc4bf3017b8183ef224700601a53000099c3b89fdc3ee13befdb7c5e4a800c841e42001450db73f8ff6aae65fe144f8070018bd9670002795bda7f7d2457773f612a2ac3803228acf00051751ac8004d9000a707c4959c48481868d751c00601711400099be8290009b1002b420036700041a100a80200dff0010181) ?_))
      (Good.of_replay (fuel := 24) (code := 0x16022322c339f45e87e4bc01a0d1ae8003a04da6400270bf116052b7bfd19f8f868031625670004f03bdcc00ec24bab3ec610949100337ca378005c20064ff7f26506d7e35cf051e00656e077000a78e6d90009b10014f200202181f721e7e47b7d0a7e100012334ed000b4ba7b8805b22b3f97d49610b780067a8a7c000c5d9429808c7708cb7d139c14c600684018f000d3727790009c280db56a2e07cbcf7aaa800694b0c6000ce2c639801211dce07d987bc48d0066da31e000af16fd9810ae96a837c88454f9b0069fe1bc000bad2d29806b069b367d381784d60067d848e000b269df90009c1001502002041002b8081214603c27c6f6076d1006a57eb2000eea4e290009c2004d41005882) ?_)))
      (Good.of_replay (fuel := 24) (code := 0x770dc8f3c5726f9e0a6c00102defc000f116c11fb578d2da9fba23e2fd0019025270002d305ce7f906610ee00000000000043a1c1b8003988009314000031f6f85bc8b904a879473800be46cbc0013071473fc213fb9cdface4258580191b7054002f09ade785f219eb24646898d55002bb824200045f36d48004d8fef5b1f2fb7ec727d320006448232000bffc3d9fd26939084fe5c7e8b8000c7163600015756773fbe1557c91fb11861894019135b88002b82c067f09c667da3fd97dd9d8003155933800500bdbc8004d8800a707f8418d00c7e308bb7df0065795d2000c1ebcc9bfc7beab871fa6eb16620019271b20002d5008a40026c4002d80005a4bc324b4e8742ae829d0b002e1810400049c01a4fe2c85ab1e7f9920109f0062d53b2000a664339fdb3d39966fdc8acda2800c8224aa001500ebd3f5658575d601c9d9842c01861ee6000270317240026c400538000804800ad04019383b3afaed89439ba55598002d5e28b0004896a7c8004d8803da00048d14000031009e80) ?_))
      (Good.split 2 ?_
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x2040b295ef1f2452aac1c003b74b40002a58f92202f2e3bb1df37acebb2801a37d9b00032dbade602c750c519f3aab1055401a2e9890002e441b6603c7a4f699f29007790401a678650002fdb5fe400270a02a5e4ebe5f3cf5fbe7001a279b08002c6914a60264041931f41791d69001a1a16fc002b1533e400270602df27659df39080e23001a33a388002decdee400270800810000db060408b7b2c5f247e135f801a770458003635f4a400270801350380a4606d437cf96edd4500688d8b5000af709d98095e1e1c07d094f30c900685e43c000ab46ac90009c080c4d32ca07cd5c984710068fb5c4000b57d53980c2ccb07f7cd80432d30068f4564000b12d9c980af0549067cedc196230068b0f1e000acbe9390009c1001500002042c00008601b6520555f4d53d8ef4019f802900029df802602b3b06fe5f3c03ccfe801a2a7ad4002b502926027acfabf9f3fe9ae03401a1eba54002a6b6624002702020d43c3b5f4766bc05001a08cc4c002a2ce06400270400810a80001880169840663ac707be66b0852d80348b05f0005dc504cc08e4aeaaf3e3a4d270000060cb5f8005503cfc0004e1600004301ba9c5632f975974ef800d2a44fc0016606933017d328fd2f9b946ca5400d1cbafc0015e9aab2001381017ebb856cf9b7968a3a00d1d0f7c0015ca45d3014019ace8f9fc599e9800d0fea480015500492001380002a0301f841fadcf9315dd1dc00d3899be001718bdb301cad6162af963a985ba00d2df74c00167e1b7301997b5862f99a2324d200d22e1340015ff9892001380002a0200408501354b1f8cfa0830065a00d0db618001540f45340000c2032d5c1829f33a72fe7001a448738002be0f02602d37de77df39d51460c01a312a70002add5f240027038053b492d07d5173b166006792bd5000a74e0d90009c0000b610021e2002ed1007d900095b200fe4000ffe1) ?_)
      (Good.of_replay (fuel := 24) (code := 0x20157c663c9f53c152594019e65460002e732ca6029ce0b341f3d94386fc00304ed240029d5fa2000270b000021805a41e4967d4a5563630067a60db000b0f2ad9807ba044f27d25ffae2600680b318000b8004c90009c2803abc0f107d6c88c18d00674aabe000a757eb9806d9f89ff7d35435f140067e02bd000ae098490009c2001501002b8080c4bedbdc7cd5dfe17d0068fb15b000d01876980c4bedbdc7cd5dfe17d0068fb15b000c61b8a98083d7a3547d1d07d97e006824d81000b4bb1d9809b89d43c7d031e0b14006870970000bb6cb590009c2001501002040002b82c000086017e594101f512282f7c019ed7924002c271fe601173c98c5f5822108e4019da95a8002aae47e4002702800018c04ad1dc3a3e84c99bdd00342ebda0005f02cdcc0465b5c9dbe89ab3ab380342071c8005bbf0548004e0403d8d8ef93e93487896803404ca3800562b254c04abc93e93e84e0e62800342e7900005959ae48004e15807dc35c0c7d23aabe24006811d5f000ab952a90009c2000b700021f1003872fb6eec5aae0000000000013a94f6f601defe8f69f4a8e97d44019ffcc68002a58f9e400270a8000185000031000ed20017810069a0) ?_))
      (Good.of_replay (fuel := 24) (code := 0x81c4ac74fa7bbbf781440013b4e19000b840098809640f5927d08e7232b00685f769000eba60a980713b6a227d3154dd2b0067eb2d5000cda75d9811d3ded2f7c73defcfc006a476f7000dca17f90009c20015008208c085507b67cc652c0010cd95e000b23e1c80009c2002b81) ?_))
      (Good.of_replay (fuel := 24) (code := 0x205adf7ec91f07e837340005e36d08002c978663000021) ?_))
      (Good.of_replay (fuel := 24) (code := 0x7fa700f23a7e0b58866e0065cb072000d3fb569ff527ada48fc11ead1ee00cba0ba200181babb3fe3b170125f894b99e340196481600029b6aae40026c4005383fe676062d3ef1669536003313a5400075c48548004d9407e6e55773e4bef60458008d5239000549fb0477fff36b74b3ed6d2b8dd803352efd80060d4a348004d8c0281f37213eaa9af3090033c44d70006f3c71c8004e1000b50000c208011c17faf615efd7e0266bbfd0065df14c000b8541e9ffb56d7faefba8097ade00cc93a8e00196143b2001365eedf1c650a0862cb9444017d9e4e80026296e67fdd294ce9befb5a79418032fcc6d000549fb1c8004d9000a70c031367d0a3ea0b9d7c48033df302800783b0e4fffdfede817dae1c71ef0066a4bcc000b9d90c9805dea73cf7d465b4b6f0067b0e9d000ca72b6980356aff2e7d724a7dd200673ba1a000bd0a2598031a3bd617d7661502a006731018000b5691d90009c0001501002042b005c996bc4faf3fca6be00ce4f5000017d5a7520013840016e00070c200874400e0c1f93bb02d6f848c4ca8e1005ce659400094a3c29ffa14ed42afbbd9b462600cc612ac0014701df3003766ec64fb1c2eae6200cde8a1000155df0d3007e1960c2facfb8200600ceade8e00164bc392001384002a05800010fefc5f37937ec02201f50064558e6000a3336490009b0002d020038300039d1) ?_))
      (Good.of_replay (fuel := 24) (code := 0x4e4fb3a377715e1bd225400b0a6c880011aa4753fa63573651fca1d318a8018e55668002937fba7fb00d63a73f2b642bcb0032941858005e36d148004d97f4f7e1bfd7e6863fed3006503b33000abf7d790009b0fc8004a0c842632c1098802e592f80004a284c48004d80005a88016717ec6e242fd00000000000089ee937fe1399b1dcfd63fedc9c00c8e1940001512c7f20013640024c1c0000300001d1004f42) ?_))))))
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x7fde44198c0000000000021872486fff8d8719a000000000008e48468d000316008cffda2b867400de319aa0061b5f4b000138300004b1e78fff9ebbaee01704cf0400b9a85c5100003aa264fffaf6ffda01866d8fa00c5fe8230001385fff66397040000000000144fcd358001cc3ffe9d5df18000000000026bcd9f340005860ec3ffbb71f690032946958024b808247ffb9e5a0300000000000427bdff6000730001271fff1c0e8b8000000000007109ca8c000e610001807c98ffeac9b06200fd40a0e0078b3b570001384005e22009c8400c46500091f3ef8ff89f4644800f3d9168003d15a651ffcb51758800000000000b809de9a003bb11199fe824c00c800e19cdf00075e821a3fe516d400800000000000e4dcdfb4006cf2ad23fd5088c0a001b55413800faaf3d40004e10009384004bdb4663fdef8944f001e50fe100110819ac7fe66101510000000000024ca7f160007320012720031a1003a508001be90647fe40ddffd0096b90fc002784cac80009c20050d0) ?_)
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x1ff512b9d00000000000007ad69a5a009c7b0769fbca586ba40102090f40048cd3aa0002707fea2a155c800000000000f5bee8b7f2e76f2220000000000011b655b6ff4f6437c800000000000304128cc000e64001fc3ff565d60a8000000000007c1a74dbf966d999c8000000000008d4b20b7f9c97ab870000000000017270486000732000fe10018900032a0) ?_)
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x40402fed6b3e9099f1bc801afd6b3000540dcfc5fca6339af8fee22f4b2400c62f9ee001802a0920013637fe6cd9fc63ef108bf190033147f00007d4b9848004d88005b1000c20ff75cf004000000000000149ccb8680e08a3a967cb738f862001f069d6000a8963c80009c100127280414181ce7e2c93ceaf0043b45d7000e1b8b98bff366cfe31f78845f8c80198a3f8000415a3f640026c6ff50f4061a7e66d7ea71006506e27000d70de09b7f97b68a2f3f4527bdec00325f73d0005c89e24d000032000b60fd73395f42fe0c60dbca00c7a5b420015fb68b3fb3e9dfb8dfbbc644bc4018ff4b2000297180e7f9985034d3f433f1d7080326346900058e602c8004d9000a70001008d000032003050fe9bcc44d8fcd428329800ca007600016887073f81656eeb5ff05b35138018a4fcec00280d0467f8d760757bf4ff9f32f803249ffe0005bbbb04fea9ce28357f16b98f000063b4fbc000a7001a90009b10014e2002010002b41005ec0b7faf3289273f2c4c4b34003292341000675d584d000032000b61000d10000ec2007a31007be080f372c9ac7cb0ac7b4e001f9f41f000b4c17080009c2009401009f40) ?_)
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x80d77df0707cc136920c00693d37e0021733d89) ?_)
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x7f8e2ff46f7e25cdf097006590a9b000c7e9d49fef1228cc2fc799d504a00cabe1340016acc1d2001363fe6a3a8185f8627e6b7c0196b64080033fb48a7fba9a823c3f203077f30032abb62000573cf14ff9d556c187e15a9ae190065b41a2000bbbda090009b20014e1002010a000065fd75ed4d8df96641e9180194898e4002a9fe4a7fc3c9b1f1bf166bfbfc0032c0af38006208a948004d9000a70ffd0bbad437ddeb7eccc006630c7f000d910259fef8b11806fc7194a42000cacf4300016da55f3fe215fb5e9f8b01b195801960c8ec0030d726640026c8005387fd190150abf07be015f0032e0e710007177e6c8004d85000032fec9dd6244fca352417c00ca65d0e0016166eb3fc15409f65fadae40d7401919e9c000282976240026c7fb20e0a023f29444e5a00329889f8005bf34e48004d87fb0d9bc1d7e00d4acf40065e29e9000c8df009ff02851b46fc6720c54200cae5b6c0016fef252001363fe5287d185f87bc0d17401967eb280033b2ee240026c000804801068401c0428000195ff1956b2f2fc4ed78afa00cb1a48c001d86801200136340000c8003443f90eb48ee3f4c54108c0032513098005441344ff3a2af18a7e7ef541ee0064d5b70000ad05089f0c445eee70abec7d8a400b85c42800126fa0520013620029c1fe19f2d8edf8b802463c0195fb7180030d72ba7f96e1e93a3f460858bd80325db2f00058b42648004d8ffa107fa5f7e11b8112a0065bcd71000de36f490009b2ff18d1c7aafc4f65144400cb1914c00184b3eb3fd621cfdc9f97b43cfcc01945de540029ff6e240026c7fd52c8c88bf03e346210032e98190006bd77148004d90010080020d17f33bb983e7e85c296070064c805b000c313da9ff65c489aefbfd51071400cbcf0b8001bb03f73fc888261a5fa61680ee801928bee8002afd6a67fd787b16b3f015f27970032ef27d0005efa5b48004d9000a70ffba7b1ed47df6899ec00065f9f04000e606bc90009b0002b42003670009b21) ?_)
      (Good.of_replay (fuel := 24) (code := 0x7bdcae667b81f3bf9210005f92d2400098eaea9f79dc9113504031fc72e00bf0523400131a1d33fdc0f0eb91f916a4a674019530d10002aac8ce7e05d35a5240e24fbe84002fe58740004ca27248004d8ff6f0c0aeb7e46ec3fa4006549880000a697f79ff01a66d86fc680da4e400cae3b8e0015ec4eb3fe14af8c81f8bd9c10640195ef554002d17c1a7fbbc7d991bf1ef037bc0032ae60a000553385c8004d8800a700010097f30d0408e7e88d8427b0064c1d68000a1362490009b1003670004cd2ec78ba3b210edc16892c00b52945400121dba32001363fd276002e9f9b97d779c0193ddb48002c65cda7fb894e4883f2256699d0032a725980058ff024ff851f5b6b7e2f74598600657bb88000bf040f90009b2feaf61c6c6fcbf68579000ca2b44a0015491892001363fe374927ddf898c6c3bc01963f414003290e0a7fa36cf8fb3f38c5263680327879d0005a0cbf48004d8800a70001b397f2125d4127e9962a0580064a0f0a000a1018190009b1004cd000b182fd1eeee3b4fe64789dee00c708260001a10fd33fdf14e8c95f8e33e29f801959e594003e3d0be7f47bbb8ed3f991e277b8031c20980006358bdc8004d8800a710010087a4db21eb1837ffa418a005de53bc000a020f990009b1) ?_)))
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x7f3453ae380000000000011e69046) ?_)
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0xfcda55bb10000000000001b309b6d7fd2ed51cc3f064952a10032e42518009d829a48004d8d000032000d11) ?_)
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x1fe6e90b079f85ddeb7740196c074c0034ab36e7fc026c4863f1a4a820f0032b855400059856b48004d8ff9ba42c1e7e1777addd0065b01d3000e894729fe8e0fee52fce2b32d2600c9e2ae20014eb8833fe2cbb30f9f8a403e3b8019626cc800319dbf240026c8005384008042ffa25d1f787e104c1cdd0065bfff7000e591b79a0000640016c2001a25fefb36551df7c7a8f768019811f040044eb5d27fc8a8874d3f113c54168032cbf8200076a11748004d8d000032001690fe8c56e798fce485f80400c9def5800153873b3fdc5fcf9f1f911482cc001953c2f0002a1d47a7fc342bd47bf16fb9e820032bf7848005873e14ff9cd2450e7e16358afe0065b2e4e000b8463a9ff021c3facfc6790505200cae4c6a001583f7d20013620029c0004025fc818f2189fa68bd7bc001927d71000283fbea40026c7fc1a1706a3f18b7abea8032bbb8f8005c572f4ff9f33e3327e13ab620b0065b883c000c7991f9ff156f16fefc52ffe08a00cb113e800174cb4520013620029c5fb2cd5d8edfbcf083a00018fd24c00027fb6e27fbc87c8d9bf1e2434568032b01430005720b7c8004d9000a70801b387fb0b3b7d47e00fd4a4f0065e2430000d7e8719ff0af4e6e4fc5e26d33600caf9140001605fdf3fe4e0c3dc1f880879e000196743a4002fd839240026c8005387fe1d7b959bef658753b0033083ab00072b750cff8cac5fd37e276aae2000658d26c000b645129ff03671f58fc6630567800cae7bc800156951b2001363fe41869ea1f88ddeb6100196570c0002f2549a7fc071a5a83f19fadbc68032b900a00058915648004d8800a707f9640453b7e1d36ad390065a375b000cae8dd90009b20036710041a000633200d312fea1e80c34fccdafd4e200ca0dc4e0019924a13fe480fe325f886e839080196664440039d23f27fbb66b5dcbf1f5775c68032ad847000652e8448004d8dff1c46468efc4bb72df200cb2117e0019363e7340000ca800018000688800761001291001828008808d000032) ?_)
      (Good.of_replay (fuel := 24) (code := 0x5ff73e547eefbee371bd600cbf148400283433b340000ca800018000688d000032) ?_))))))))
      (Good.of_replay (fuel := 24) (code := 0x1fffff8ac0800000000008d389e89bfffffb480000000000019c17fb930003997ffff3b71e000000000012b8e4ad6fffffa97c200000000003e051586c000e64001fc3fffbb1cb5000000000001a8cf9f1bffff4054d8000000000077e13c137ffff21fa7000000000011fa254f6000732ffffcd01fc00000000001d5addf2dffffe60e4c00000000005ca857f1bffff78299800000000008675a3137ffff1e0da000000000011df57166000732000fe10018920021400032a2003b51fe7a263e28000000000002463990dff8e5305f8000000000008e1bf698001cc3fff33b134000000000002e90034b7fffc43abe00000000000b0c6e3c6ffffd16f7200000000001e41e288dffff74bca8000000000034eb2af1bffff10cdf800000000006f58c29b0003997fffd359ef00000000000c2d46a66000730001891002142fffe93b78800000000000f3d9162dfffe7e7d5c000000000025afec6dbfffd757ff800000000004fc4d76b0003997fff7daeca000000000008852cd56000730001892002141004cb2fffc3e5bae00000000000b068fc2dfffee900a4000000000029fa2135bfffd8c5f60000000000050b9fc830003987fffe480f200000000000e5004486ffffcec7a800000000001db4001cc000e65ffff3aa1d400000000002f1c7d19bfffe511c8000000000005b8282537fffd04b4500000000000be934496000732000fe0001891ffffc167a800000000001b6a7340dffff8e928c000000000038aa461d8001ccbfffe0d321000000000005726e7437fffc810c100000000000b4bab946000732000fe1002140004cb2fffe45408600000000000e47de90dfffd70895c00000000001f93250d8001ccbfff7f84eb80000000000365a4f6b7fff3be2ae0000000000076f4af36000732000fe00021410080d200898000e06200f1c1) ?_)))
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x3) ?_)
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x1ffcee56fa400000000000bc6d9fdbffe2cb8148000000000023548e037fff8fe756000000000008f57f6d6c000087fffbd6d590000000000043aced0b7fff9294020000000000090809766000732fffe1e8a8200000000000de319a4dfffcedaccc00000000001db723ad8001cc8003f87ffed9917a800000000002937fb037ffe21254b0000000000058536306000732000fe10032a0003cf20045a2) ?_)
      (Good.of_replay (fuel := 24) (code := 0x7ff3a709677db93cd327006689b1e0014c9a5a9ffae8cfc8afbaf69716000cc82560002bf6fff2001361ffa5daa3987e0c92a5420065c84a3000e38eda90009b0000b51a000065800010fff3a709677db93cd327006689b1e001d421c69ff87a97524fbd91208ac00cc21a220025c1cad3fee7ca8fddf7dc6e37ac0197e290800428a18e68000190005b0000b48d000032f1a6fbf30709e336510a00b91899800128275d3fe882639e9f84295150c0196fce540039e2afa40026cbfb255e0c3bf28f813f780329929c00053e98b4fb8ab594be8245bca32b005f33d600009852f09ff19898152fc4ea1712c00cb1abe800179dbcb20013640029c1fbfd4224d800000000000220c401c001cc7fd570720fbf039ac7568032ea24000070c46d4ffa0c2f2347e1201b58b0065bc33a000c31aff90009b1a000065fdcd3fcaf1f90991663801954c900002a746667fcb3f1a07bf0e7a55d28032d203580065b91948004d9000a70801679002b985000032006f41fc8d0613b8fefc55b7fc00c603bd000147a4813fe927c0d21f8378def340197156dc003d6ed8268000196000043fe6935cd19f863945f5c0196b3db80038276667fb37009c8bf27cca49480329b9e300063e30f48004d8d000032fe40414268fd34ec726e00c93da0c0016f5db53fe42cda941f88c8257c801965a050003d3a48a40026c800538400b3c000edc8011a84037143ef7ed009b0000000000005e36cfb0003997fa15e77f800000000000178db3f6000732) ?_))
      (Good.of_replay (fuel := 24) (code := 0xfffff3fe9000000000002f8a3e8edfffef3a3cc00000000002a864bcdbffffec9ee0000000000101543c1b0003990007f0ffe5ba632e00000000000247b3096ffffd761d600000000001faad774dffffda3110000000000051ba09618001cc8003f88006246003c6d6d5df66eb6b95c019b48e3402cf1547a7ffd5b90c1800000000001f3985a30003997ffef05055000000000006ab44a16ffffd2fd7200000000001e9a10d0dffff70d5b40000000000346ef155bffff3abf10000000000076bccd7b0003990007f07fffc9a4de00000000000b6766006ffffba55c200000000001a747fa4c000e65fffe801934000000000025bd6239bfffe0299000000000000568b14237fffcb1ff600000000000b82677f6000732000fe20018900029f1004402004cb20060a1) ?_))
      (Good.of_replay (fuel := 24) (code := 0x10001d7a0fcfb55ec7b3e00cd58e500c976b5033fffff4d92800000000007ac6b10d8001ccbfffffd36480000000001eb1ac43b0003996000043ffb982241400000000000a6e8261a000f1c9651f69f8b1198019ad00241478f34e64002707fffff8f2c800000000016871e5eb0003997ffc546c277dafe763ab0066a05c00085036769a000065fffc995e2c00000000001cb920f18001ccbffff264620000000000072e483cb0003997ffffc990f00000000001cb920f46000732002571004210c000087ffa8da9ac800000000001883f58b5fff6ee9a76fb61aaa94a00cd3c2f800be16ba5340000c2800019000688fffeb3f3920000000000063cc5736000732ffff8429ce000000000015d6ace4c000e65ffffd4e60400000000004e3be76d8001cc800a347ffc254f9d3eda1fd3bf80334ae428011c62e6cd000032a00006140000c7fbc86835c000000000000a64d2bb0003997fee2f76590000000000029934b06000732fffb844c4200000000000a64d2c2c000e65fffee0d684000000000029934b0d8001cc800c604019203000021) ?_))))
    all_goals decide +kernel
  · refine useFast 448 200 row1 true false center1 shell1 (by decide +kernel) (by decide +kernel) ?_
    refine (Good.split 1 ?_
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x1aff97b8c2a436956bec0015590b1800222811e7c07f88230c2d75d08f6802df61300004989b84fac4d4dc3f830a63d9b5005e5d6620009d86999efe6c282b70b947caaa600b7ab4d400125dee33e9b07cc4fa0d8802763c01780d5940026034c67c9b244c434248c82736002e70cbb0004ab523c8004d8800a71773286140d86835ee820005b432aa00092051190009b0002b41ed42d5185d0e1bd6beb400b5b56c000122bbe120013600083459aea43609e560f15c000014e3db1800216c91e40026c3b3d8efab34399314aba802d5ff3b000496be9c8004d88031996cd6f96747901803a7cf0055b944c00089286e90009b1) ?_)
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x1e3e611f95a1332b7dfa80172b30b0002511e7a7dab01a1b1413d239ddc802f7c6220004cfd21cfbece1c1d881e3819e7c005fa61050009face890009b2f54ad98d250652e429d000bc7a3a000132e0452001363e6ab89c256107f041848017529c9400261130e40026c000ad0bc355ab0dfc2ab8d442c802e1a8f500049c418c8004d8f69d940e7a8711935086005ad802c00091599e90009b0f87dc15c6d03223448f000c013f9c0014abf1b3f216544c16052714e26401818f0cc002ac48ca40026cbdf08b774d40f7aa3d5f002fcc055000524ae248004d8fbf2a1446381ddbd9007005facee00009c8abe9f853486783034cf3f15e00bfdf61e00141a1752001365ef25372962081ca2515c017df00e00026f7b7a40026c3da7fff933414021fa05802f790f80004d4205c8004d88015a07e20e4d9137fa52bdb2b0062c18a1000b6777c9f8e54992c702b9ce1ae400c096be40015f76cd2001363f1a82b4a16059657b260018101838002945ada7e7ba7605ec06b3cdf1a80307df5480054ae5948004d97c31203bd3819ef22615005ff8ecd0009f6e869f7e112462303bfaecb5a00bf54da0001387e452001363f1ae14f44605905ff1280181090e40028bf8b67e128524d640d58d6342002ff50430004fe260c8004d8800a710015a07bd694887e81f9dc9511005f8b9db0009eb2279f825147459037b67956c00bfa6d7400145c0892001365ec0fbee15a0b2f740810017a7ea240026497467de249cbabc105f21028002fbb3de0004e50c9c8004d9000a700015a08037300042617b031fb88682ccab619c005e9ecb10009e70529f25698cfd7093885412600b9afe740012919732001361ef10712ea608316e28d0017dd7c180028f918a7e01fa7c85c0e62cd1d2002fe0e0100054ac39c8004d97b1d16c36782b2e4a2cc005eba9ab0009df2569f6c03bc58304e06d7fbe00be07f4000146915920013640029c3edacf3cc46099485e000017c4183400272eb4a7d44c2a3edc1a28070a7002f106650004b4d70c8004d87ab7e9397983172bcf1a005e5010000096e68090009b1002010004cd2006331f59d7382cb0601321a5200bccf53c0012e18873eeb5411f1a088ca85de8017d6dd700026796567e0d1e29cac0dafbec0d802fee6660004e5f7448004d97b51ff8b0b827e469888005ef453e00099958a90009b1f5180187a906851b3e2c00bc469bc0012d3dc72001361e9e8893db20d50bda8200178455500025a088a40026c400d9cbaf9550fae43d9fbf8f1002d31696000484f0f48004d875eefe551d87b772994d005a605ea000909a3190009b1005800019142) ?_)
      (Good.of_replay (fuel := 24) (code := (((0x0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e3f1fbde67f85d5d86b0062f5174000a9bcfd9f8ffdb1303029ef81daa00c0b8e800013e93693ef7f727cba07c23e1b68017e5a588002691c767e195cca2140ceab1858002ffd7388004de47948004d97c2551856c81aad32216005fea5fe0009b1f9f90009b0002011f94d0cf2610250e4051c00144ac9a00134fc351f19f67a04e059f3007bc0180f65880027b326a40026c400538be3fee706a40a7c671f800302e2f400050546348004d8002668fd97813ad88032cfb3b70061e4e7d000affaf090009b2f9a52bc00701f7908b3c00c1935b8001564cef2001361ee4cd418de08f5021af8017cf60400026189a27e0b764e4140dca5f1e4002fec6130004daea54fb60b0a77f826fa48548005f049d400098076290009b10014e2f50eab7297068e5247ce00bc3d3120013368652001361e55a8f06c611c820f5d00173f8df80025327ce40026c7e2c35155b40bbaf2ba88030150178004f2c16cfbea29a32981e63bbee6005fa2d2a0009af9a790009b1f90e8c244d02901f209800c0cbe8200142a61f2001365f18546a85605b98d1a0c0180d52180027bacfa40026c3de0da89d : ℕ) <<< 16384) +   0xf410761a98c002fb99110004d4ec7c8004d8801b397b92f9984f823d7be047005f3d3d40009ca2ad90009b0007991fb6ea53da700243ca2fc00c42c47200178edad3f3b11412ba0386c9fc480183b2cd0002b4fa667e22cb7a5940c52bbc788030092e50005038954fc8c2400e281432400b600606c44f000a644c690009b20014e1f8c91f032902d63c18ba00c072cca0014236013f2b52bc8ba04865e60b401825f080002964d5240026cbdd35ed7924114de1fa6802fa9f0d8004d2e7b4fc0d1b6b8881c32918b9005fccd260009ebbaa90009b20014e1002b40004cd1005802f8e0e7fd6702be3a86ae00c0912240014d9dfb3f0fa653db20645880f2c0180269000028bd2127da1cb4ec9c1464f2c71002f723b60004dd01a48004d8800a707d2ab3986e80a22284f5000ad0cf00009ba0318f95cae74d502410fb70800c1324ac0014b02fd2001363f6e52402aa00406652ec018864d78002984df67ea4eb76a540412c97b60005162d20004df3ff47c50c43297817f1447ac0060205fb0009f0d5490009b10014e0f95bdc57930241e489e400c1313460013d599b3efdcda8d5a07649113dc017ec9ad40026c8c6a40026c7de11e8f3841071d94f3802fb9e070004db8aa48004d80010088020d0002c017a27f2365383a51db23e005dc06ac000986f4a9f87dfe961b0321f6a0d600c0144600013cca1f3eec0bc9a1608812d0004017d7b1c40026bf33640026c3d97614bf44150aaa99a002f66dcb0004bd7c7c8004d8f9bb9b1a99840f64383c005d59e0c00097b3ca90009b0002b4200367100b180bf515e4773a021b3ca3380185aa98c002e4a88a7e78721d2f406e7fe80e8030798798005741fdcfc7a25d090815552f917006055015000a31a5f9f9e98a3c7901b21cafce00c1f0d180014ef2292001365f0eb9508960654728f5401801422c0027b28fa7df1943e73c0f6a0d1d8002fcd3f60004dc08748004d8fc8e8dc0ef8140b3603700606f684000a26e7f9f87b15fac50324e4749e00c010a700013e35d720013620029c40056800083420099a17ef86f59953feb6957f70005bba510004ec193c7d45e9321a80865caba0000abd7c90009bdedb8fa6937d28d01300df1d200c2a49b40014c25833f1c1cc447a057c78ccd00181223fc0028ad32240026c4005383e826568c6c06460eb39003087524000581b3f48004d90015a0801b38001c110048d0dfb885911350009ca7e8600c454a8400157355f3f3cbe602d2036b86a4600029a69a80026c8c5e3e5f985d50c087ba5ab6003057ca6000517d3048004d8800a70001008fd9566b3978034f876860061e1b00000b988d690009b2fa2c15caa5016e62a9980015264ee00136e2a31f2c58f326a0475c49778018274c2400291548640026c3eae66792540377b6cef8030c660f0005628b848004d97cbe7f004b811028e3e50060aea70000a1b9659f86eee58230331214f5800c0018d00013949df3f1a468b4d6059a232de00180fcb88002789b0e40026c8005387e0183dbdfc0e6a3edc6802fe050e8004e7bd048004d87cb7ebf83a8116d2d2910060a5e05000a4c5fe9f872a2c14b032d66889a00c0062600013cfbdb20013600029c400834200c661f32ecc098e040b143ab0018301840002916b527e2e045f9e40b9dbf7838030174b10004ef8184fcb77ddc4d81174268a60060a54da000a0e2749f9541d3ed30249bcf9f600c126f440013ce4533f1b852c88a0586096e44018116224002730a8240026c400538000804800ad07e438ed9f9c0a41c2f14803032dfe0004fba904fc58aa0fb181771de99700602a53a0009d0dfe90009b0f7bf4e0b1d03e18a805c00bf2cad400133a7f53f11b55845206245abfd801804fab00027026b640026cbdd82bc9064110116a11002faf7ae8004cd48148004d8001008801b387c1f71484d81b0bbcb7f005fe32ae0009a995d9f8b1bb406f02edd3d51c00c0552980013b06553f0727395ba06ce5050f8017f7ed1c0026c64e240026c000538bde08177cbc107baceec802fb92928004d1e07c8004d8fb473d975f8288fbf393005ee879700098b71690009b0003671fab077b70900e74510be0014eab6c0013813551f3b9f6d182037dc1f49c0028f52e00026c64d63e4dce0c074099bf395e8030403ad000508312c8004d8000a70fdabe14755801de21bc30062044f9000aa509990009b2f93a1cf6eb02640f479e00c104b6c0014362953f4927582e202a15dee140184edcbc0028fb5d240026cbe34adf20b40b3233cae00301fc0f0004f1fb0cfc3b83012281947dd007006005ccc0009b806d90009b0f91c0a457102827b0b0400c0dd6d000140ea292001364004022006ce1f20664260a053730569801817a70000281b3e27e32434117c0b593903a00301cad70004ed2e64fc30ecea1b819f25cb12005ff8ad60009bfec190009b10014e0f9282da679027634756400c0ed3e400146ad8d2001365f0e784780e06588a36cc01800f1600027476327e0c0930b0c0dc125166002fed1450004d2ed348004d87c6126f568816e8e5b840060351230009fff0a9f8907fa973030f530b9600c02b60800139c5e920013600029c4005683f04f63f19a06f18da6f8017f540bc0026b99c27e22cbf3f5c0c52b41f60030092ee8004e8ae548004d97b87af0f288248c1c3df005f3067500099ceaf90009b100201000799100de42f7b570400f03eb6dd08c00bf2100e001355d5b3e8b15a0f0a0e8331611c017712ae8002581de640026c3e07f5acc640e02aecda002fe81e18004ed4c7c8004d97ac02121f4830f0acdb2005e5889600096f40f90009b1002b4001b2d10245f002dac2)) ?_)))
      (Good.of_replay (fuel := 24) (code := 0xebf02c88350f5da8699200b4cce78001282a4b3e5312440c211f081c1240173d413800259e27a7d8493d4bec16357aa93802f529c98004d183b4fa83cc5242834aa6a112005e1b0900009691a890009b1f67f067d01052158da5000bdbffe40013f2e152001361ebc51383520b79828eb0017a2f710002607aca7d96c1d7c6c151492b50802f662f80004d4a2ac8004d87ad097eb3182febfb1ea005e699b400098b4819f66f836e0d0530c6b75200bdaf09c00135f06920013600029c5e907c70d8e0e2e2ddf98017766d700025d5c5640026c7dc0dd06c0c12759daba802f94d480004fcb854fb396b2cba8296bc3a27005ed95540009be80190009b10014e0004cd2f4b3cd9f9d06e7ea0c7a00bbe286c00130aa39200136200f321e8d0c82ea20e6448ec24017731330002665e627da464b5654143b90257802f751650004e43d8cfa7bdbf4a883527bc5a9005e130fe00098e1ee90009b1f7b10ef2d903efd15f9a00bf1bd4a0013f2e153ecb6a79e560a89b163d0017b3222000267f9667dc05432ab4127e262c3002f9439e0004df400c8004d87b9f9a1c138230dec09d005f4bada0009be80190009b2002011002b40f3712d243b0824b0c00000baae2bc0012ab0473eb5c94ee120be10bc4300179c1bd000261547240026c0005384016000018ccbb5f8c6ec04378d0af65802d77d9900048bfc2c8004d8807a506543c8dfc496cb430b0600531c73e00084fa5390009b1f3090e0eef088a7f1d4c00ba4edc200134a6313ee708fc3d208d150b9e0017d1ed80002698d727e1425efb2c0d3ea2bed802ff70490004ea08c4fbcff96bf682007a9465005f83d6f00099a49b90009b10014e2f736f56e310469fa7ffc00be8de880013a3ced2001361e8fa6c19820e3b523694017759c90002588faa40026c7e7e278802c068b1c63a0030816c0000503008cfc250aa4dc81ab1a6ace005fea08d0009cba4e90009b1f97c162fff02213cc9d200c15c18000146fe152001365f2f4d9d2460445d7d0f40182b3bf00028a52aa40026c3daaa99498c13d7b4d15002f7c00b0004c9841cfc1d4f9a8881b2e06b68005fe08f00009ab6cf9f863c67e83033c5bca0a00bff3bbe001387a392001365ee88cc4c5608b918fd9c017d3aa380026f101240026c3de4593ddc4103e20994802fbda6d0004c62a4c8004d88015a17b86eccb67824983a9be005f2f8b20009b52bc90009b00041a1006e62f869b87ba703365ff90800bffb17a0014393153ea1a184a320d1fd848a00178771d80026a1e7240026c4005383ce17b389ec204183800002eb05990004ab3c2c8004d88063f17ae1f8c18482ed89c06c005e7bc2e0009cb6919f7d8bc369f03c80b4ffc00bf4ae6a0013f2e153ec69887f8a0ad652623c017adec3400261547240026c4005383df70e815cc0f122b695802fd3c438005048854fc1bdbce4a81b45630f0005fdec860009fd58a9f5f9687f8505a6137ec400bd2fefa00131273920013620029c0004025de4f71749e18985115b4016e2fcc800249e61640026c4013343634386c91c83da2ab84802ac6b9f000447129c8004d88096494000031) ?_))
      (Good.of_replay (fuel := 24) (code := (((0x0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000816450fb267c2afdbb330017cc342000b4c5508bf4ec7d5f9e024584383001856eb40002f776a26fd384fbce880943f9f1a006157a05000b760c190009b1000b62a000060003083f9b94f9e79fd531998c4018d20020003b74b4240026cbe0e440be740d9d47f11802fefcd80004fd8c1cfcaf34ddb7811fa75a9e00609a4b2000aa80ec90009b0f5d9e0c17305c556fbe400bd0e9580012e7dbd3eedcf76be60864f0c264017d9bd140028057a27dd57e52f2c112bed05b002fac6320004e38b24fbf4b3c15481dba9557c005faf68f000a1c32990009b00014e2002010002b41f8a393383702fc198f8800c04351000149b2f33f02b6eb94e0715ada970017f2862000281f68240026c7e8e52ea0ac0583b385c80309813180056f87348004d87b85dfea17824a900638005f2e5a80009c46a39f7e8ede61f03b7ccaf0e00bf5e4040014145113ee4e65591608f37162cc017cf7cd800271fd1240026c7e1493676040d37c0e63002ff78b4800528ed648004d80010080015a08026695f95b45a30902427d2f2c00c1306cc00170857d20013620016c1d2d24f7f5a238061723401665d0900023d61aa7d87f634ebc15ffbb8bb802f563b08004cca43cf71b2882578699b8e623005b3207200091e9a590009b10014e0f1e9c34f1d09a25e673a00b9518ec00128827f3e9b32440b60d85649e8401780ffe000261f8d67dcd89cfe0c11ab21f0d802fa33f20004e6d354fb0621c37f82c9af521a005ea1ff800098eb2990009b10014e0f31ed3a80b087539bf7e00ba62a100012a37692001362005680006ce5eee93b6f1e0858ab5fc8017daa1080027b85d67dbffe6fb8c12837f528802f93d900004d755948004d8fd163b046780b7004f2c006127167000a44da49f774697461042c89f9dc00bed4cb8001408ab720013620029c1ef8a639e5607b7464df8017e675180028557827dc27a3b264125bd8178802f96a7f0004e10934fb9913f5d68237636370005f4434f0009d579a90009b20014e1f9b271bdc101ea1751780014be12a00135d55f1ef7c6fee6e07c5426ed4017e56c7c002878d2e40026c400538000d9cbd69a5c290417e097d48802f3635b0004b89efcfb5276f75f827dcfb049005ef4d7d0009b90d59f685b89ba7051aaf749600bdc754c0013369693ede6886b46095b1b499c017c821e400271756640026c000538bd71c351f64175ffc562802f3eb228004c4a2c48004d88015a07af2c862d382dce0 : ℕ) <<< 16384) +   0x748c005e8d75a00099796a9f6c35c2d8d04dd50047e00be0b6e80013568b13ee38169dda0909b7dce8017cde66800274a77640026c3db71407e7c1311c5786802f89d260004dd9fecfbbe755c37821203b1dd005f6f5880009df66090009b00014e2f57c434d7f062209917800bcacf280012de1853ec8be707b60ab42e2448017b03d300026579ce40026c3d98d78336c14f36a27b002f687388004d144748004d9001008802668002c010047f8fcc779312881070e72e1000af83c00009ac44e8f885cd6151031a198c2800c01e020001438c273ecffc6ed820a40fa0840017b81e08002761ca67da76958d24140b7eee3802f786950004d9e2fcfbbe07c92a821271587c005f6ed8e0009dec3690009b00014e2002011f83c10d98d03644d36d20014e9c1a00132d16b0001361f1506806ae05eede68b00180924940028a4a5e7dc55491ddc122e48755802f99e3f0004de9fa4fb384ae50e8297daeebe005ed81a900099f5a690009b1f725e39e6d047b074d6200be7a68c0013ca2892001361edecc8f34a0954debb84017c8929000271ae227df01d92c3c0f8186422002fcb8310004f5b2948004d8000a71001b38fc8157e95a814e0de4e3000a74e0d0009a307380009b0004cd20084c1008ff001861001df91f915008c0d028998b83c00c0d44780015402e13f0bdff6f2a0682549774017fdba940027ca62a7e345773d240b37a86fa00301f52b80051110448004d97c47cc5f4081881dd93c0060151fc000a5955390009b0002011fa957d18b90102d90a8600c2e49fe0015e52cd2001365f5c7d7480201653a2c14002d34364002711a8200026c3ded0f1e8dc0fb288e01002fc7e550004ef4324fb6c86a57b8263d8cfa9005f11d1900099d22590009b1f83ece267503618c1da000bfc63cc001429cd13ee135946e2092e64605c017cb4b7000274ac9240026c4005383e2ccaf525c0bb180a31003015bec8004fb2facfc13eab37e81bc519c8c005fd51880009d54dd90009b1f92b8b14f90272cd16be00c0f1a3400141af2d2001361f178b61d9205c639bc900028f1b2400267a1ee00026cbddbc1af5cc10c7b5320002fb3a280004e5c1dcfc2f3419ee81a0e16100005ff68cc0009e678c9f7fe5b432d03a24ba9cc00bf77faa00138c5ab2001363f0753e6a2206cb81ada0017f823c00027e794640026c000804800ad07e238f240840c4669ee900300a22f800532b1648004d80031997c17724b9481b8c58845005fd9656000a4d3ab9f94c6d5afb0251859a2400c11cce000150f05f2001361f470aa13fe02c3d0680c0184bddf0002af4aca40026c800804002c607d467f5258c1a0c98168002f122720004c950acfb4d0165db82833f0fb1005eeed1a0009b98279f6ea41cac304b68a024000be36ed20013c25d520013600029c5e975369b9a0dc26c8bb40177d28200025950d240026c7da5abb73c414273890e002f767e30004e4ac94fbdec0c82c81f1ac0424005f9545f000a0204e9f6a1c5c27f04fec409c400bde6330001384e1520013620029c1ef2ecff2f60813065ff8017dfb4d40028d98ca40026cbd4ea88e644198ba69e2802f1a6ce0004dbfe8c8004d8801b38003198fdae93e710801b1c3d2f000c196bf0009cda678f9187bda2f028613961400c0d8cd40014794973ee6b8f933608d64fb4d8017d191e80027f120e40026c7e1345354240d4cc371680053c9c38004cbcb3c0004d87c9d5fb23f8131b573ee006082c5f000a9367990009b2f622670cc5057d65677e00bd5ba9000137bdeb3ef32a0c202080f343ba0017dffc700027e3da27da13960c54146e05f6f002f719b50004dde62c8004d8800a707baad0de708225a965b2005f5893c000a1286f90009b2002b41bf1f60df8d20547b202a800290ae7800268a22e3dd9f3320fc10e49f2e9802fb18a200050254448004d8fcdf6cd62c80eebf2ec6000a74e0d0009af83180009b00020110021c0007b4100867001e1420460a1b7e5cf397fbc08a68622780305442400055aef8cd000032a000060001a2340000cbdf9a9dac340ee854545802fd6e1c0004f3aa74fc440ef4c1818be25a0e00601072e000a1527590009b2f710efd72b048ff28d5a00be62962001350e9b3ef8d7e495a07b429ad18017e6b008002756eca40026c8005387e19ad7934c0ce59e43f802ffdd76000517de048004d87d4373b8348088dfa47f000a70cc40009bd9268f8c09c6f2302ded2019200c067fe80014608f72001363f72417d971ffff9ccf1c0188c7f980029f925640026c000804bd61a44b874185f5f88a802f2de608004d8fa54fbd0a63bc881ffcd7f67005f84a210009c50ac9f83b5b0261036504081400bfc203c0013e38f32001365ee99ccbf7e08a81ad9f0017d4e2fc0026d4de240026c7df79ede8ec0f091e927002fd47090004ff53048004d80015a1001b38fc6a9d9c1e816501c6180060411c1000a9f1f99f73ffe04cb0460f3db0400be9842c00143c7df20013620029c17e5d82d4a24089d7340e80050f4230004d54cf47c3f59c3bd8190a0344800600a93b0009e16d790009b1fa32153e250168465a0a00c2561ae00149a3df2001365f3667a7e9e03d291686c01834cde800292d5de40026c3ee1bffb5a4002cb7027000559b068004e8769c0004d9001b38fd262637a780a6c6f1a100613da1c000b1b64090009b000435200eb21bf20273ffda053b2b0e100181755a0002b1f1767ebc00fb1240298e593d8030da98400057c1e048004d87ec6072c6b7ef92fe0f50063ea97e000b07dc090009b20020110021c001205101220205aac1808b23f5437d150eb61600683be37001c97f9f90009c2)) ?_))
      (Good.of_replay (fuel := 24) (code := 0x3ffe6f57e70000000000025311bbb400ca8fefb3f902e6a590029b28b200098037147fa15e77f800000000000178db3f6000732001271) ?_))
    all_goals decide +kernel
  · refine useFast 448 200 row1 true true center1 shell1 (by decide +kernel) (by decide +kernel) ?_
    refine (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := (((0x000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040b2287d933e157edd99800be61a10005a62a847f094bdbc67ede109309000d42169000b026568fc173254fd0005e00552001913466001604cad0001363f7172eb5f4000000000002c63a29bf2d9f09ad3fd37f5fa780061336680058132b47e09296aba8005c01360000bd08e7000b0265680009b1fb9180aeea00000000000164dcdac000e60003b22004c8540000c3ed00f56da403f8192df0005eeed400058132b47d383ba09e80f6f0df95000b3da6c000b0265680009b1fb4146585d00fcd4637c00182f694001604cad1f4ed3c235203cd8f83ec002dd8304002c0995a00026c400538bf810be6063f7330b17a0006b198c00058132b40004d8001b38dfd18c72440fedc84f606001a77818001604cad000136340000c3efce8eff9400bbb0b6b8005ea3ab80058132b47dc0156aae805a1cdf29000b83576000b0265680009b1fb82885ac2000000000001604cacc000e61f998174329fe6a3372c000322da3c002c0995a00026cbeae1bcf4f4066b334a90005f36b500058132b40004d8fdc1442d61000000000000b026566000730003ca1004b329f4b2806d7204115cf708003065afc002c0995a00026c2000018fc9800d96e81afe990e9000b4d0d9000b026568faecb5de99015e73b6b0001832d7e001604cad000136100000c4005a48009486fe4f47ddb07fb4cdcedb000cc5431000b026568fb8719d6d200000000000161bdc6c000e6540000c00050468000197d2b72e30e8105b2f95c000b840d2000b026568fb12e1672d013263 : ℕ) <<< 16384) +   0x4f0c001776198001604cad0001365f915c99471ff00a00eac003065afc002c0995a00026c2000018fdfb7a04f680158c7349000bf20c5000b026568fdf036fb58fde3d0d9720018afd7e001604cad0001365ff61156959f7bc854ca80030a42fc002c0995a00026c27d5ee8c3a280ca4ada40000b36bc0000b0265680009b2fb1d4a601101265ed32a00160fb80001604cad0001360002d2200704400b6c200e8a402bec3fadfae605c000000000003b74b35afdc1442d61000000000000b026566fc7967008cff9481410800173ef10001604cad1f6901728fa01ea070858002c668ac002c0995a00026c7fc9e069dd3f1f1d2f7c0006041a780058132b47de78cea6c802c8d3dae000b4cc3a000b026568fc36dfcfdcffe14e50c20016ffc92001604cad0001365f881191a59ffac4642ac002cc5ae8002c0995a00026c000804400ad0bebff316ce40521aab848005b84c400058132b40004d8002668fdc1442d61000000000000b026566fb82885ac2000000000001604cacdfa4f203841fd96e712e4003131a14002c0995a3f1c40b2fb3fe78c4b2f0005e567380058132b40004d8000a70fee0c5a2e07f0cd8bb6e000bd954f000b026568fbcc0d40b9005c9f97f00016c9c10001604cad0001361f7281c84e2013a883fe4002d44124002c0995a20000180005b08010e00020688024c1005040dffbe0a25b8fbceada2d8001dd7ce2001604cad17f77349b553f7e8d00608006f084580058132b40004d80005b17dd02ae62b000000000000b483606fcef7e8dd0ff0c2d7f440019e5682001604cad0001361f72f07a294000000000002cd2b818001ccbf78f2d01f3f7c89e4f300062108b00058132b47e18ea8f427ff39027bf000b993eb000b026568fbb79fe8890074346d5e00167593e001604cad1f80d76e9920031c37924002d52a40002c0995a3eed0dee3b401e08d2ad0005820ef00058132b40004d8000a710010088015a07dfeb155a28011d600c5000b84258000b026568fb82ab2f5d00b1568312001684eec001604cad0001363f70510b584000000000002c09959befdec5db9400a8f8e640005ba7f180058132b40004d8fdf800cbac80198efbce000b63bf0000b026568fb7fd7dec500b4998478001644bbe001604cad00013620029c0005185f5ec60130202a705d198002c48ae8002c0995a00026c0012947ee23468a700000000000058915bb7dc19a149f000000000000b041db6fc2aa28f5cffef6f63740016a9b5e001604cad1f909553cf9ff0f00ba0c002d87ca0002c0995a3f0b84dcfd3ffadd9e3d00059fd9d80058132b40004d8800a710010087e473dce047fbe15aa2e000b6e880000b026568fc05a1cbf1001a26e37c001699c04001604cad0001363f839976e01fffed29aac002e219c0002c0995a00026cbeedcbf183401d2d782480058efe780058132b40004d80015a0802ac07e1c0979047feff5e0c3000bea676000b026568fdad136d84fe31526b6a0017142f8001604cad1f7e9810c52005b46dc6c002d6aadc002c0995a00026c3eedfbb9d1401cf64efc8005a421880058132b47dc30494a68056b9b780000b195da000b0265680009b00014e1002b40fb84e33caa000000000001610c8adf8c11c59a9ff62609388002ec1c1c002c0995a3eeb95a5da401fbb359a0005b714180058132b40004d8800a70000ec97dcb14984e804d6afcdd000b2bbc1000b026568fbd9e799cd004ca1a2e000168a992001604cad1f762a0c9f200f6facd2c002c41d88002c0995a00026c000538bed1efb8a5403d5703760005821c480058132b40004d8c000030002cf00083f100e3a20167600183f1019c01019db2024161024a1293ee5e4cb2a40264d0616000598cf500058132b47deb8698e88027f669ff000b638e3000b0265680009b2800006100000c7f026b4f0340055ee4110005e3b6b00058132b47db82579108063469401000b48363000b0265680009b0fac3f99da1018d7a3f080016943c0001604cad000136200402500000c2000018801e994000031fcf6b08504ff03df1ab800191e576001604cad1f73ad6ba3a0124e9be58003035108002c0995a00026c7efcdef56c400bc6906e8005c98ec80058132b47dbfbfde68805a7fa12a000b49f41000b0265680009b0fca275ff14ff651b34600017bc09e001604cad1f733dde2b2012cf6311c002e217e4002c0995a00026c000538beb803fc44405b4368128005afc7c00058132b40004d8801b387d3c060db880f290994d000b92a22000b02656880000600016c3f70510b584000000000002c09959befb8710d2400d538f3480061476280058132b47d98fc266a80873fb824000ba8bdd000b0265680009b10014e0fb9559d4a200000000000165f896dfba62b2131fc0ae39b5c0031cf4ec002c0995a3ee1cecda6402b0487d98005f8f6100058132b40004d8800a70000ec97da8b401c280751a84c5000c515ac000b026568fa313aace90236e215ec0016ee944001604cad00013600029c200a605f6547586f2022edde880002cd2b8c002c0995a200001840000308000063f72e74cfa2013335247c002d9a770002c0995a3ed2694184403ccab64c000593cf300058132b40004d8fd7d45f26680a73d5fb6000b08648000b0265680009b0fbf5bd4189002c7fac480017311ac001604cad1f7064f6bc201618d8410002d63e64002c0995a00026c7ec822eab84048a73707000596ec180058132b40004d80010097d3df409a480f0565612000b1b3e0000b0265680009b18000060009d0500000c40181c3d91a449bf41af17c5838005b3bbe00058132b40004d8808da94000031015f120160c1)) ?_)
      (Good.of_replay (fuel := 24) (code := 0x1fffff33b900000000000755cbd51bfffef661c000000000006b8653f3000398fffcdeafce000000000004a623776000731fff44a146c0000000000078b127ed0006f3c874ffc6d5fdc4008492c2200635c2df1ffdde681ec00000000000d4e51a18001cc00049c7ffbc7f563000000000001ab413430003994004f441483fdedf4362801c911b200117008a40004e0c021456f343f671d446080149987e80098037140004e0c000b7f0483ff8389e88002e33fa6801c71db0c40031866013fe9647c81801e6e22e80147a47d44001f6533c3ff0526d7b00204b2ab0018013cfc7fed5ed8650000000000028f48fa6000731001272001db18020e475307f5021e7e3002f860e200178db3f80009c1003432007001) ?_))
    all_goals decide +kernel
  · refine useFast 448 200 row2 false false shell2 shell2 (by decide +kernel) (by decide +kernel) ?_
    refine (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x3f4f618e9ef06a690e89200bc247fc00150fddf340000ca01a77b6a19f4e566297c019f53250004365f96400270bdac4e1e4fc13bd87d62002f7dd258006f080648004d87b589c3c9f8277b0fac4005efba4b000de100c90009b1002d00) ?_)
      (Good.split 0 ?_
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x205bed94041f05d74793400427e424002b15bf63fb15c16993f2a011d0a003296fe90005ef77bcd00003282062f3ac97b6acbeb8b006f5245d000db22f090009c20016a180f3457c2c7ca2802875000e9d400000a905238ff50fc5a92fc1383291200cb9d28c0016a5b95301b2b454aaf97e51f7ce00d287ca80017c092920013840029e3048eb46bf0f63be7f32a00e377608001cb2893300bbd8799cfa8cb2b51800cf61de400162e7a7302652b2f4ef8b818a5c200d54078800173c503302c5e809ecf84b84328e00d6f21fa0016feedb2001380002a04004082005701048f528e04f63b2bd4ee001fc0b840016c4733103b56be0baf73a819d2800dc2baca0019f64512001382002a0400c76103933c9a46f761e3620200db4ddc60026ce7b5303abf708d8f77040aeea0024cd28a0018c7a1d1047db6d5fef65022a62600e2b9e14001e61aa12001382002a00004085f2ee9897ae044c2ef0940182ab6400029f0e227f8906a1d13f54a6f4be803240d830005c7c30c8004d97d81b19e9580492f72e30061c3c20000adf22190009b082100686c77b5f4b124c006fa25a7000db621290009c2002b51812c2bc5467ceaae1c0b0014cb143000f30d4d880f08fff027d601f671c00162eeac00104bae280009c280a3f43ff07e0c54231f001792c15001306b288808473e5ae7e5541bbdc0018f697d0014349ac80009c280cc1cba207dafe2d5cb0016d4e7f00116687680009c100204281c0d9b5ae7bddb7adb00012902dd000cd318a88134fc9d1c7cd481bc080014ff2d3000ec70f580009c200150181368c10ea7cd223939e0014eccc8000ec7a8d88150cddb507ca1c5f4e800145e7bf000e66ff980009c080ae75a2527df330864100177304c00127e3c6880efea02c87d696bff500015628330010e354280009c180c0a1d69e7dcbc3052c0016c6f8900120023488108db31da7d38270ef20014be44f00106a2e380009c1001500002b8281b928214c7bd614811700139c3a1000c1500b80009c1004d4081f9376cd27b79e8358e006eedf8f00120357590009c100a742) ?_)
      (Good.of_replay (fuel := 24) (code := 0x10442d7c940f695ccd84e0021ec7ac0016865ed10229b4eab2f8fa6d561000d44b1c4001c564973ff5a6f91d1f761ae8bf80198fdf900032382ea603af748dcdf2aace93d401a61e1900034e8bb240027080053c00080c60717c501bdeed4ad01ec01b63fa38004aab13a400270bfbf15e3f5bf1b6cbbe00032b5e598005bdcd84fe567a55677f6d953cd800631dbb8000ab647090009b1a000065f094e9484e06aba9de38017fa90d800282ce327ef688d37e3fed5f81d9803135e51000550cf6c8004d9000a70c0f43accc63dc6ad9cf480373a0db8006bb19fcd000031000b72fb8b846a330006874d3200c459a9400153f8cf3fc0c0f8631fae491387401918bf34002cdfa4240026cbbeb4722db42f2fe47bb802ddf9508004dc5bf48004d8fff9dbf0717db28fee3d006699e1e000c682e290009b2002b400066a18141736e047ca5ffd5c3001613d3d000db22ed881e4bbe51e7b95dedd0d0012a58cc000b8f85e80009c181d8e7fdaa7b9f55eec2006e09d02001019aa990009c100204280ba10f1987dd3f432c40017c85b50011a2f42880fb7882407d4aec5d310015d23ec0010212e380009c1807f56ab1a7e6050ec6800197ce2d00143d158880a42542267e0b3afab30017ae48e0012ef71080009c080c4df3f8a7dbc63a9a900176a212001158ade80009c100204280636bb6207ea616ae08001b316a50015ac8e588081c8aad87e5b18fe9d00193790400143bedf80009c0805a91038e7eb9503743001ce5f1c0015886ae80009c2809b56e4f67e1908cfaa0019020370012902da8807bb131427e646c689d001a99e5d0013c7ad580009c20015010036c2814ad09b5c7c98ff38460015a1d21000db620f880b9c207367dcd2b250e00189e17700111e85a880efbf591a7d59d893dd0016e4160000fdcbc080009c1001502002041819b04d2007be641ba23006c95d3100156097c90009c1009c02) ?_))
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x203bc681b59f5613d8098005c8d20c003eed64e300002181882c1d007c2483c3d30014afbf7000ca31e980009c080a11453d87e0b9e67180018ca5f900125a92c8807e65526a7e5dcfd2e7001a717700013aa2f980009c280d4453c4a7d9447c3f20017a16440010819ad80009c0810268f04e7d21f45d0e0017a1644000ebe4e580009c1002b82) ?_)
      (Good.of_replay (fuel := 24) (code := 0x8060163c167eaf56df54001b449280015ff46e8804b88627e7ee839ec47001c560090017fd4368805a7e98847ec0147f1d001afe3cb0016e2d2f80009c000150280779d64047e71a8c9b5001a3bb0f00145e8b680009c1807ccb0d6e7e65a4bb4d0019cd0f800143a5c4880a7cd98e27e018c5e420017c65f30012a58c980009c100150080416881ca7f04abde72001d676e90018ee2ac8804e9185cc7ee00223a0001c000f30017c65f080009c08038e4f7907f1d7df50f001e78dca0019df123880448061487efbf7055d001d01e1b0018a9eb080009c000150280570891b47ec950f695001b3b2db0017284628804bbdad267ee7d7430e001c3aaa7001809f8680009c28062ab7e6e7ea98c8bc9001acff9c001608e8e80009c00020418064fa5de87ea3450721001ac09690015d23e98805868bfd47ec40da939001bb41d900169e2fc80009c2807ffd918c7e5e41c49d00198d774001423af380009c1002040006f0280b0087c7a7de7ec32ee00186c9780011be1a68806a0418927e96dac425001a4b4f600159efe088080dda1e67e5ed360250018ebaad0014873f880009c0809574e5ba7e2ae8e4bf00189c8e7001336ecd80009c100204280f856fb467d4fbbf7a3001608e91001019aa6880bf78f1627dc734086c0017b346900116b65b80009c2001500004201802ec315767f3b7cb3bc00209bb8c001acff9988038775eec7f1de5d311001f0586b00198d77180009c0803e43eef87f0cdc2435001e39a400018ebaaa8804ba3c37a7ee710cf5e001cb1c8a0017b346680009c000150180494971567eebd0a781001d9b2b900176a20f88062ebe3dc7ea6ffafc7001b548f60015a1d1e80009c10015008028131a007f4fa4386d0022be94d001b548f3880395ccf907f19f4abe2001f8239900190203480009c08035875c0a7f25358a280020389d800195da3e8804d7384927ee0729e8f001d1ba7800171ff4980009c0001501002b828051145fae7ed8364a04001c2a074001746e5a880630262b07ea90334ba001aaf0f5001617a6580009c080730670027e7daf6b63001a5e1f70014afbf480009c18045f824707ef4fbc05c001e08bf20017a80d188059aaf0ba7ebefdf4fe001c1fb0700162891a80009c10015028094f344107e27684fb300195da410012bd20f8807514ea2c7e749ed74d001b0801900140edc480009c2001500004d4100bdc2) ?_))
      (Good.of_replay (fuel := 24) (code := 0x80265cf7ee7f540b1edf0023e4d86001b23b588e00e0a59139fc7919b6d8007d59dd400658f9be0002700002d860082defad1fd950c79a0009a9eb7c006e063e6000270a00d9e0ae51fc8d6788fc007e5f11400665c26a20120d49e71fbc55414a40072e3f180060f2dce200f8514db9fc38a9317800776e1a40064f0d02000270800540201325027a1fb95181508007113268005f807c220107064d41fc0e7121ac007597768006379d52000270a0163743cb9fb0ad80d94006ed7f2c005a377de000270000810600a1ee7d89fd3d295b9400880a1a8006ed7f22200c8edb391fcc20dd7f80080826b80068eec32000270200d4748749fc9ee6f764007ea01640067732e22011b91e8a1fbd4c70484007315d8c0061b25d6200f64721f1fc3f3ad580007753be800656fcd2000270800540000810400db0801e903805b57697a7ebc2da739001b818fc0016645fd880727d51007e814837ce0019dccbb0015196c480009c0e02411d57e9f8e8449a940061084ac004f5464a0002700002d8601233f9869fbbf690cc00072419040061084a2200fcd12819fc2c59642000767ce140064c3af6000270a0157262049fb2d084320006f65e0c005b6bf520002703806c92303a7e906f63a5001a1fc5500157c30980009c0000b61002d220050800052218018b92db07f829cc08a00296a838001d9f3828802267bade7f623244fa00246d48f001c3aaa4880284678a07f5029d92b0021ea2d8001bd9780880327e171a7f2ff0d570001ff3e28001a4b4f380009c0001501002040e00cf2e3041fcafd927cc007ef383c00687f14a300002180415cdfd27f03ee6e47001dd624c00189c8e488052f826987ed31d56c1001bfd78000172348080009c10015000021e000238180141d06827f9565b370002acbee5001fbce0c88011b6d7ba7f9f131d06002c2d5910020cbb5080009c2801a8cd2187f7e0dc0620026d80b5001e39a3d88023023a507f604515c400242c557001c2a07180009c1001500e00b4ec13c9fcfaa09dd800876a2600069787d2200ca504951fcbf7bb848007f4b4500069787d2201015cbf51fc1c5b029800776caa80063297da0002704005400008100008784013b8802838b000021) ?_))
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x8047c617da7ef20c7738001cfdc2800181b2088803bd0c5247f145a1141001e5f2d400194faef80009c2c000086016ece74e9faf10d0068006c8bab8005a7d96620132648a61fb93648fac0071b492c005f01e66000270a01b3e1aaf1fa37562028006a10f640054a2576000270400810200b9e3cb79fcee6ddb180084880b4006a10f5a20101ab97d9fc1c883cf40076dd7a0006386366200da1837d1fc90f8978c007c0661400680a86200027080054038053709bc87ed27155f7001bb8cc00017463e688046babee07ef55c9e29001ced5a700185512b80009c20015000016a10038628069612e027e96e5984f001ac23fb00155923d88080bfccb67e5d5d8bfc0019515df00143ec4280009c08098b77a9e7e20c368130018e18dc0012d06fc80009c18050c7dc7e7ed9982fa6001bf7a0d00177816b8804486a1847efb8ce4b8001d2d02000188790380009c2805c167ab87eb9c1ff2c001b9672400163dbdb80009c08061d88d9c7eaac4bcd2001b23b5b0015e3727880793aa86c7e7036e3b700199709d0014af27980009c00015010036c2005880e036444f979f6314d149c005d18fa400421ba922022f9477b9f8fd633c8000658f9c8004d5f6d2202bad67ad9f7be660d9c005f807cc0048b806e000270000540800810000878700002180c28138067dbc3ca8b6001810486001109d06880799f143c7e6c4ef50c001a332470014382ec880a176c8ce7e0e7dca2300183cb760012b42de80009c100150280e4f23d2c7d678426a50017e6018000fa947380009c08113fd1fb07d0829edc600168ddfa000ecc75988172e3024c7c58f923ab00145e8b9000d7633c80009c000150181bc47bc307bc041eae8006d54b370013d519590009c1004d40) ?_)
      (Good.of_replay (fuel := 24) (code := 0x80bad1c95e7dc81c324f0018d98220010ed44a8806d9003907e87169e04001b9c57b00145d3da8808be342087e3c82a0ac0019d8b1100130aed380009c10015028117cda5d87d08a0ae4d0015ecbb0000f13000880c0d7e6a87dbdb3cfed0018577d50010f1b7e80009c2001500e059d59fdb1f1897104300054a25800034e2eda0002700002d8606da6813d9ef1b0ddf9001b4caf90004f2a40e605e3916ac1f0a56d8c300057b5b10003091e22000270800540382531c1a047b0fe5dd3100724903a000edfd309c00008604c3a50ee1f177ac9eb801aa6488800325ce8a601f6808fc1f48f44b38c01a045a14002f432267fd1a3b3573f07a9128a8032e115a00059d1cb48004d8000a78c08dc1fb9a3e3ae5ba010035203560006a9d1ac8004e17f8cb21e587e2764904100658d341000b24b4b9fcf8a5183afe8c65c43a00c6c25a800151d5b52001361f87b650091fe9d281574018af85f8002a3ab6a40026c6ff2306e71d7e9766f92f0064a4dc6000b2d6df90009b0000b62002cf10059e081b83229687bc4f00e33006d3c376001086ea790009c20072000073a1) ?_)))))
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x57d2bb2bd5a24282ff0c004fcb49f00086cbf39) ?_)
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x7a36f447b283965b9446005dcefc00009ac5fd9fb00bf16ff00951403f000c3838840014bc9633f0a230b54a069e4ea2fc017fb96100027038c240026c7f6c6c8882bf72ba4b2f8032078820005881b34fda72b15078022b9a2480061fd029000a6ccf090009b10014e2f9d72382b301c4d15da400c1d77a000148c3453f7d9487815ff44c7ed840189eb73c002bbe4b240026c8005383dd827e509c110154e17002faf7668004ec036c8004d8802669726bbef1428b016a18d6005849e1e0008d430390009b1feb878392afcb5c5f41400ca3f45c0018e819f3f77cbfdaa9ffa4436bfc0189556ec0029f91567e37936cad40b036cc7c8030237380004f892148004d8fe6975dd117f59d75af500633f4fb000b2483c90009b2fafd980c3f00984f3d2600c37ec840014a70ab3f96d3d0805fda23de898018c98ee0002bc77c240026c800538000d9c68000197ac6bd582c8308807b62005e5f60000096ff009f9a723dc6501f590e94600c19605e0014175fd2001365dc782577161a5be0fb04016cd087800247b40e40026c7d9a7f2e4ac14d916280802f6a40d0004ec06048004d87e12635a327fb42f72130062a9360000aa76fb9feed7b6532fc7d7f42d000cab5ca80016865f32001365f3c6f71eca03708a96480183d0ec000290d5fa40026c7ecc3cdfe1c018e84b9f0030f33230005363354ff6e39c6d57e47cb8eff006547af8000b00c1590009b2fa99d22a7300fe6bb8ae00c2eaf00001401d35200136200402000834400dcc20166653a33e31ac4c494162103002cb45480004b4757c8004d90005b0f63b39f3b0876f1fcff6005a93dbc000990cf99fc9a36ceb4feeea3511e00c61aacc0015a7d773f09558ceb606ab39b3c8017fa996800265dc2640026c7f3cad23fe3fa4a5867c0031ade7d00055e44dc8004d80010096c90eb6d029056f1dc8d00559d67000088fbd890009b1bf9258d0525fdecb9dfcc018c1b738002b1563640026c7fc50b14abbf1515e03d0032c39510005f864048004d8404f97c6053e7f8fa2e680343e3ed8006ad11f48004e17a684e95158365c347a2005dff8a90009aa96c9fd136995cefe707d93ec00c6f308c00158ae013f5e763f6f20144e853b40186dfcc800271661640026c7f722f89d23f6cae0bdb003212d8380054829348004d80010090015a08027497407c622ec898210045e00592fb1c0008eb2b690009b10091b0) ?_)
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x3c6e1bf26b42749178a3002e49dac8004c0810cfcb962f129811556cce00060a7d420009d570e9fb8ea4fe9700034f1c9800c45e9aa001453bf92001365f00fe6f21e0731536cb4017f0717800271a44e40026c3f303792753fb19da962003197a4280053f274cff4baecf557e6c6ce1440064fb6a3000ad2bd690009b2fbb0955f94ffe059445e00c4949800014cd82b2001360004025ec465331c60af94884f4017ab8f300025df4ba7e595ba695c08e0c990c00304f79b00050b867c8004d9000a70802c0176c7488d2686e9d2ceaa005af585a000974d2c90009b1e54e7ed2ef159494c40200b0d36700011aebd93f066d04cb206da033480017f7099800281e8fa7ca78bd201423cb1fe33002e7bc130004a5f9bc8004d8eefe8279a48e25acb7ca0056a13c80008a9b9490009b1002012002b40) ?_)
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x7da14aad048028c31ac50061f3efd000a104559fc5e6fe0beff2ca94ada00c5b3a4a0014df9c12001365f4a4f917f6028e7d081c0185082840027f26ba40026c7ea49e0fe0c0417bad088030b80ec000510a35cf9db2d394083f0781ee2005d774b80009ad28590009b10014e0fe9bf26c00fcd3ffca7000ca00c9000165dbeb3f86e71ccfdfeaa903e28018ae298c002964a267f700a0e8e3f6eeef8f480320e9df00055adb1c8004d9000a70fe8477e16b7f3db5302a00636ff5c000ad68679fad0cd8b5100c6300b0600c33bd20001409e8d3f77cd981c9ffa428f89c01895598000297302240026c800538400804001068bcdbb014c24209c416c9002eaafb70004c96f0cfcb3393c21811b958d7a00609fa000009ec9579fc34fd298eff5797f1b600c56d8c800148c99b2001365f40e49df620327fed8ac018433c4800277eb8e40026c7e25ee709440c202b72300300d1ba0004f660ec8004d80015a1001b38fbf87c243f81d7dda188005fb3f1c0009dd7f29fb898f0c6f00088b699a00c4569180014672173f89f576a41fe77ed2220018b35184002a2689240026cbe9b361ac2c04b1691728030aa746000507a5648004d8fd94420413803624daaa0061dff0c000a467dd9f66db01d6b053297723e00bdad0c00013973dd20013620029c0006ce5e7f741627a0f39ff75d001766002800267b06240026c4013342ff3dd8db867e7b1131320064dd94f000b8bc6390009b0fe1408729afd638a375c00c8e27600015f37733f705149bca001f8979400188970100028dac5e7f6de9c8a23f712a3e2e00320a71e800546da548004d9000a70fe48fc72337f7b99388e0063062a3000a96f809fab0e168ef00e6d8faec00c30cafc00145553f20013620029c0006ce302e9980adaf8233c7d4000d79eab000195a04137f8f5745b03f4dfe55d700324de710005a0971c8004d80005b0800b517f85ede68e7e2e988d8700657d93a000b35c569fc9a53584efeee85ad3c00c61ade800156c1e32001363faf9806d39fc04cf35d0018f6fb90002ba899a7efb84484ebfe83ac9a800313e03a000535162c8004d8800a707fe55a998d7dc899b60b006664d9e000be1e8890009b2fa8f66044b010911f80400c2dbc3c001480d253f270d83fc604cb8a9580018204fe00027d118240026c3f40a2849c3fa08570aa0031b51260005710864fe19ff4cae7fac4fb7cd0062b5f0b000a8df7590009b00014e2002b4100633000c022) ?_)
      (Good.of_replay (fuel := 24) (code := 0x815c5cb8497c2d2e80de006b5a1ca000d8d2e69bfc237766c9facbec87600191bb8a4002ca9d1a40026c3f5cb2c5e53f8335129a0031e93898005456e5cff2279a9cb7e97fc062f0064a3b58000aed87f90009b2fb39ede15b005a6970ca00c3da8ec001484bdd3f9fc9de605fd0cfd86dc018d99384002a7fe0a40026c800538000ad06800019001ce8ff917effb17e2247b7280065985b4000ced5509fca1da7402fee6b3d84400c6280300015d108d3f5a03162b2018dd251040186758b4002810c667ef4e331febfef1297a400313339300052e8b1c8004d9000a70fe098423687fbd5c68ec00629a756000aaf9139fa5ce87a4f013c9d4a4a00c292f6800144683f20013620029c17f62f830b5bf7ca3e1218031f53608005876fbcfe4ccfbf647f77a03ca000630cd28000acc49890009b00014e1001692004e810059b080ec898aec7ca9f4dc5400698a06c000f41b5e90009c2) ?_)))
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x3b86e479e2b937cf053600082f46d000788b608) ?_)
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0xee1b91e78ae4df3c14d80020ca67c001e22d823cdfdd945fc205ad3475002eaed9b0004d85e548004d971703068928be99f98d40057c7f900009315c090009b0) ?_)
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x1f981b89ef9fd8cf1684c018cbd1a4002a450567eeeb85a0d3ff56efffb8031294678005317aec8004d87ed949a8187ee4fe74e600640fec4000afe63390009b2f9b865089301e40ca69e00c1ad7200013fca773f959699df1fdb6d9b01c018c760dc00299f1f67ecc0e0ca74019185d0a8030f2ea7800518fe648004d8000a71001008dfe1dc7c936fd5945950800c8f665c0016756053f8dbf89fe5fe3914c4f8018b9c700002a581667fb15bcaf03f2a016d4f803296fde80057d073c8004d9000a700010088010e17bd85d453f81f812f91b005f8db880009df1d49fc01265a32ff8d34b10c00c5175fa00148a2bb3fa5410a335fcb1c5fb90018e392b0002aac39e40026cbeb984b8d9402c1a1fcd0030d6dfe000504218cfe1242b7fa7fb45134c50062a8ff9000a68fe390009b20014e0faac418cbd00eb9389e200c305e6000145062f3f2000e79c6053d96fbe801817242000279316e40026c0005384010688013347ec2ef76a5c022738fe00030e508d00051e8c04fe11c699b97fb4d19b8e0062a8309000a9f69e90009b2f9bed834ef01dd7fdad200c1b63b400140a5312001363f4c033b9fa0272b6d3d801852f10c0028790ea7ee2b705ca4001cd251a00311627d80053ddee48004d97c6a1e484681658248a600604079b0009dfdb890009b1002010fe450ca898fd2fdd50da00c9479fe0016c81b33f738c5b1adffea511a040188e8c64002990abe7f3daffcd5bfa397d3728031afbb500056196348004d9000a70ff6358e7667e5357b30700652f622000b36b209faffd5b96d009603398600c3822880014745e13f979514969fd95aeb048018cae3e8002a5209e40026c800538400804001068bd8e79415541598452af002f5d39d0004bc85ccfc08ff901f81c7499e4a005fc7d800009d4e9c9fae22fa27d00b463cfc800c355b120014618ff2001365eda1d67716099f99f91c017c351800026ad33e40026c7e64a73b2ec082993a0f80305e94000050070ccfb27e65b5b82a826e923005ec648600097a3a790009b10014e00036720041a100c7e0) ?_)
      (Good.of_replay (fuel := 24) (code := 0x793768d2008490779707005ce294e000949dbb9f5378924950665f90e5800bc668d000136dfb33f5b8a9a5920174c54534018699ec80028907de40026cbe0829def1c0dff67c0f002fe85d80004ca6fc48004d8801009767adac7b78732a28258005abfb8a0009132c190009b1ed4a4feae70e14b66f4e00b5bab0c00122c44f3f0d12b9c86066f0916e8017ff35f400276b18a7dc616e246c122228b51802f9ac0a0004e064c48004d8000a7170f97556478c56c3fe3c00578d1740008c14f290009b1002b40) ?_))))))
      (Good.of_replay (fuel := 24) (code := 0x5817b53458a208c758da004fd985b00086f97f9) ?_)))
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x3) ?_)
      (Good.split 2 ?_
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.split 0 ?_
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x7f020201ea2072108df34017f1ab200027545fe7cc4a6ada742204abece802e95e150004a8968c8004d8fdc9e8df4b7ffefd8eb500623365c000a28ff29fd43b4781afe3e13009e00c74c3520014f9ccb2001365800010fbd7625b7f81f90e5eba005f8c9070009efed690009b00021b2003810) ?_)
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0xff1c8e3848fc4b6a8f4400cb21bee0015806653fbf54f38b9fafc82af9001915dee80029fc45240026c3f7c814676bf61d5b07b0032276508005338f24fe69f9639e7f594e79f20063403a2000a25c2490009b00014e1bfe8ad43d95f83fb927b4019703400002b0a4ca7f82acffafbf5b57535f803233dd800053f59348004d8000a70800b497e5de9fe7d7f65da3ce700632ad3d000a427a49f91efa3d9b027f82a57a00c0e13fa0013d1e712001363fc2c8ab021fac25d9d340191ce0f8002a6e6627f27e5c6943fba436db280318903a00051fbc7c8004d8800a710015a07dc759e33c80019ff27700622f590000a14a489fdf6f02536fd822a5cf400c8a77940014daf113fa0d20e29dfcfbc72bfc018db73480028a5cae40026c3ef5ba6e363fee34801f80313496180050f3eb48004d88010097d0d1d185b80c0494f0b00611a4670009ea15c90009b0003671803c9f99947d6a7cfbc80067500a3000bdad0f9bfbd0aeb1e9fb2308bf60019114568002a57f9e40026c68000190006887f61240ea97e55aef24700652a7c8000ac64c89fd90efe9aafded4277e400c7de9440014e99af2001363febf5465f1f807ac7150019780ac8002c7c82240026cbf019ca042bfe1eece4d00314806c00051f0f54fecf81a2a97eef40c4cc0063fce32000a9227990009b20014e0003671005042) ?_)
      (Good.of_replay (fuel := 24) (code := 0x80e74207097cafcbfc170069767e2000c652fd9c00008600d933a991f5c557b6a4019cf87b8002d4759e6ff729c65807e43231c9f0065518ec000aad74490009b0000b61806c4e03c87d36b2faf50067dc2a1000bb592b90009c2fe8542bdfcfcec03a6bc00c9cfb380014f069b3fe813000edf84a025ff40196ec688002a9ce9240026cbf72042011bf6cdba27980321282900052d9a448004d87f79a98a3f1ff857b1edc0189858d800283bd3640026c0002d46e000043fdc7502521f90fdfdef401953f2b8002ada5667f6fecd676bf6f0da54a00320e648000533dfbc8004d8800a70000c190023488034f840d9d241ce3de51347be803690a4680069c5dccc0d9d241ce3de51347be803690a4680063e8594c04abcacb93e84e0cb0100342e7950005b1a7f4ffd0e15dd87dde8f89d4006631260000b11f6a90009b080effa4d947ca625edbc006996dae000bc15ac90009c2002031002b700036b2) ?_)))
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x1f7dde5b27d85deec450b005bc4df000092d49890009b0) ?_)
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x1e8ef57b4b60e4638f3d001774ef800026965567ecf88350540158664a08030f840e000501e4fcfefd1918467ebf5e719a006457053000a61fe89fcaf2ea348fed8da13d400c63f604001446e972001361f78fa25175ff90c9d990018973d9800282ea5a40026c400804be7db25c5a406928f616003080c980004f4ad8c8004d87b2ac9256182a548aace005ec96900009bbd0890009b10041a2) ?_)
      (Good.of_replay (fuel := 24) (code := 0x7f14b240257ea6845e6700648721d000a545299c000087f14dfbdaebfcdfffeb68031684240005044ccc8004d87f92c52c237e20ec38dd00659b538000a893589ffc15936c6fb9b3f5ac000ccb1da000157c30f2001365800010ff05b144967eb652c50c0064686c6000a3bf179fec08cdd4afcad34137400ca5122c0014de9292001365f8d77068cdfe3dc7f2d0018b94ac000287fbf240026c400804000e04b000021facf875bbd00c77dea8e00c339ee0001385cb13f9c527d2fdfd46c49f54018d3538c00289a8727ef40695c43feff634a0003131d400004eb62048004d8800a717bcf43c5c982013081bb005f8301800098d19c90009b1002b40806957ace97d39ecb6110067d3306000b27de49c000087fd7c9f874bf01185b848032efc730005515094d000032fe6a71f5dafd085f0cd000c9965ea0014a39033fda8ef4541f93022c22c0194faf24002a0e81a40026c800538400870201b19c96a9f4da5e705c019f71d98002e4690a602c5297fc5f3ad0e615401a2e248c002cf2a2e7fec182c9cbeeb5cfbc2803321bba000573a8848004d8800a780010196000043fc6629eb95fa85a319d80192448d8002961ffa7fc349b6ee3f16f4321a8032bf8858005452f048004d97ed68681a67ee7e4572600640a87e000a447a190009b0fd7834cfa6fe0729b2d600c7af30c00146f2e73f4642b5ef602d08bcd200184ac3700027c527240026c0005387ff8854c89bede05b6eb80334175d0005770d1cff2cf3d6027e8cec5f270064b9af5000a74eeb9ff22123e30fc458a936400cb2e91800154ac6920013640029c1fcb17f7455fa36229d640192e1de00029a00327fc8d986363f110822150032cc6a400054c35348004d97eda62e1537ee3d76067006412122000a4f5f090009b00020110041a2fa92cad0c901059a57d800c2e0b320013d64933fb5fe6750dfb997c18a00190356f8002924bda7ec0c8d72f4024a8184c0030e1c8e8004ffe9b48004d87e021a43337fc50634b800628e3430009ffd3690009b1002012002b4100a65000f9c2) ?_))))
      (Good.of_replay (fuel := 24) (code := 0x3) ?_))
      (Good.split 0 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x10413c17bb0f6cd043fae00234f68200165dbe5103494f71baf7b68c761400d9966bc001e26007302fb46ba92f80f3b21d400d7f70260019bfcdb30018e8f4eefb3d130a7600cd9638a001711e193027576f03af8a5dd6cf600d5865b20017da14f20013857f7f7d6c36bf5eb1c4be80322d68e000551a6648004d8d000032000d10002391815119f2757c39d87997006b264f4000db515990009c2003a10004551) ?_)
      (Good.split 1 ?_
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x3fae5ca24a3f2d2f21bd0032905b880056578fcfe9f59acd87f21a6c1b20063a1714000a5d24190009b1bfd6c2633a9f970a01938019473fbc002b11a0640026c4002d8bf56cab16dbf8963169e8031de0b20005331e24ff21958b867e98ecbe940064a1d99000acb13390009b2f9d819ac0d01c3d730f600c1d8cc20013ee59b3f9ab4b1a19fd61b0ec9c018d06f7400296379640026c800538400ad03ecbb7d636c01970dc998030f26678004fc4504feb886172b7f075407e80063d0c86000a5ca3b9fbf05c2dd8ff9e8ce43a00c4fbcf00013fa9c320013620029c5f2d89701b604627c783801828e0dc0027c04e640026c000ad0600f63fb291f5a5e27f0c019d4ada000302ae066ff34d24fcf7e849c08890064ca554000aba8fd9a0000640016c2001a21fde140437df8f44fe188019579d68002b02f5a7f8371d99b3f5a88102d8032356dd000542cdbc8004d87ee369fd757eda5d7417006423cd0000a5e6389fc9c36ca8afeec8f889600c61e29a001445ae720013600029c37fbfcbfd2cbf1aab10700032b785a00055fbc74fefd4bc0377ebf2925680064576b6000a8140490009b00014e1001692fcd34d25ccfeb349537200c67f4d000149d8cf3f2777f014604c4cf718001820db800027ae70e40026c7f7eb7c3d53f5f81c01680322bd9c800556bcacfe445d39637f80659dce0062fe25a000a4774790009b10014e2002b400070110089e2) ?_)
      (Good.of_replay (fuel := 24) (code := 0x201efa6e461f496be2ba0002f34f9c00299e6f22017556cc2df51bf41a1c019ebcbd4002d89312400270606b8197431ef424d24e401b40246c003113b1a400270affac29ae097e05d678610065d75b6000ad4efd9fe75b3592afcfc79024400c9ae58200152d31720013600029c3009788be46fab42392e800cef722c00176472120013840043a100105fc392fb4645e0a200cd7f6d8001600d593feab3f3da5f81d1f2e980197507c8002ad82f640026c3fbbb193dc3f1f07e3d00032ae2e20005381854ffb36e30d17dfe12ff510065e8d7a000aa6b1390009b2fe21cedb62fd550722b800c8fea940014b7427200136000402300d532e266fa711cc49600cfadfc40016e19e130035828982fb1e3993b600cde378400162764b3fe551e19e1f878ff1164019684bec002a422aa68000190005b0000b508010f17f2b0929b87e8ef292290064b5a60000a71a2b9fd2b6bd93efe576fd67a00c71f25c0014654312001361fa0235cc59fd072902d8018da35dc00285a3ae40026c7fe99182edbeee123d2d80331b64d00056dce54ff53d02c107e63d039b600650d222000a999b390009b0fe913e3c38fcdf5535a000c9e98f20014faae13fb19bf01edfbe3093dd8018fad83c0028eb2aa40026c000538400ad0801334002a0c60675b91845ef8e0a1d0001b28c3300034d121660224e95201f45c97335c01a0d74d0002f84cd26038cde8f71f2d10e39700031465e0002a29776000270a00a5391481f5fd932f2c019c67014002d165a27fefad03cabee785818180332ac898005720facff62dd45a77e53dadecc00652e4f8000a9ea9d90009b00014e1805d917ce47d46bc05a8000baf907000a5e6358803f4d0b477d679653a8006757ac3000b4ae7a90009c10015020036a0004d21005862) ?_))
      (Good.of_replay (fuel := 24) (code := 0x20689d4db55ef771f28a001b2fba14003e13602604d7c33a81f1612db1e800398aedc002aac39220223a53841f45df958ac01a0d34b40030e10a26ff7909bc1c7e3c4e9c5c0065601b2000b47c1b90009b1000b608095d004b87d0962bd66000d1bce9000a6fcdd80009c20021e1002d20) ?_)))
      (Good.of_replay (fuel := 24) (code := 0x2074c2654a1eea0d65054004d4f5c0002d56412381dce323007b9abd7390006e2471e000dc0c7f9e0309568eadf3621cd99401a3cae90002ea672e7800baa9cf67d9f6318790066c9002000af85ee90009c0000b6180ecd43dae7ca9a2318b00698b1c8000c2109690009c20021e0002381816062aa6e7c28a6baf6000ecf9c3000abe18480009c2003a00003ba18184490f407c0afd0155001616ac9000b91a3f80009c2) ?_)))
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0xf1d0b0ad4fcc1b6b9f178029514a4000421baa4f6b178060186fe9f6ae3005ae60a00009170109f8f413a91502aade7b1c00c0a9baa0013d51973e87b52e86e0eb84ce5dc0176de74800257ca5640026c400538b9f2c79c28c4d105d2db802c8ddca00047496148004d873e58f385189a20ba5b700591bb940008e92c290009b10036720041a0) ?_)
      (Good.split 0 ?_
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x1f9cdf61f69fd3d9922fc018d450680027ba1a67f9b2e259a3f417dcf94803266cd40005331a44fe1941043d7fad14aab40062b4b19000a0675f90009b10014e2f9db9b5bad01c046d07c00c1dd9e00013dda912001361f375c825b203c3077570018361b000026bcf8240026c6ff82ad05b87e320ec75f0065761a2000a9bfcd90009b0ff1102b0cafc57b5605000cb070680014f4d033fa7e04f049fc85f5b6c4018e86eb80028de1d640026c000538601555cdd59f53eb3f338019e5e2d0002d5641e6ff9ba4ad3d7e1777242f0065b01e6000aa817490009b0000b610016a2fdf1921620fd87cfbaa800c89cad00014bf5b53f367ea6a4603d11bdc3401834ed280027e920a40026c7fe9121e9b3eee9ac52100331a2638005684364ff2be30d607e8e0c77e30064b770a000a9614690009b0fdfadaf898fd7e0b4db000c8af5ee0014cf37f2001362004024006ce1f9d0869a4dfd3aed7364018d49a2000287e8927fc8d9af6b3f1107f62f0032cc6aa0005480344fefe5206d47ebe152e030064597cc000a48ef390009b0fd8da8665cfdf0b221ee00c7d84440014736012001362004025f69765e1c200905209f80187ebe2000281ea3640026c000d9c402a70bca1683e024242ada932802e765170004c595ecfd7a8fdbe680507eb39b0061b905b0009f5c339fdbb196740fdc10b07b600c8308900014c0b533f33f7db4f203fa240b480183180b00027d780240026c400538be8e757a50c05817ff18803098440000500b2b48004d87c0cbfaf7b81c3853f1a005fcc63200099470590009b10036720041a0) ?_)
      (Good.of_replay (fuel := 24) (code := 0x814d58ae267c3e102acc006b1553c000bc7d6d9804988a84b7d5c7e133b00677517f000b3f23590009c18190c2b0b67bf1ecd96a006c5e8e1000c508dd90009c2bfe8aa4d071f83febc1cc019702cf8002b5996e40026c6013b586899f55af4349c019e11fd8002f8b9ca4002708005a83ff016ff23bee713c6fb80332bd5a800561d18cff719e70fe7e4430e71500654f521000a8b50290009b0fe7fcdf2e8fcf1c9646800c9c3f9e0014a7b872001363006cbcdce4fae285ee9c00ce7ca0a001686c2f37fcc91e4c43f0d1136e50032d51dc0005491ab48004d80005b0800b517effd5cba47ebc7d210900645c8c5000a582829fc83bb45caff05faec1e00c5f3a640013cb90b2001363fe9753221df8326394a0019720f10002b426f67f86688e47bf5768fe7780323b79f00052d2ac48004d8800a710015a0003278c0dc29d42ebde264d81780369e7f78006b0fdf4c0a5c8099dbe20086545803586a7b0005e18fecc02a299b573ea863b2cf8033ca4788005a589848004e0c0ca752191bdf699e57400363a6020006216f1c8004e15ff31386dcafc3565e6c200cb51fa800159dc572001363009f9bfee2faab5fe98800cf0ea520017830692001384002d400070c2008745feb11bc2b9f816dce4d001975e860002c398ba7f7e7de0103f5fbea8b380322b650000564d8548004d85000032fe1a3eaa84fd5cff2b6200c8ef27e0015004893fe9be3ff91f82d84075401972bd0c002bd734240026cbf3c96ccf9bfa4bccccf8031adbf800051c812cfec5a0bce77ef99b32e70063e9d30000aa851c90009b20014e0002b41fa121e55990188d4008e00c2293340013fec8d3fb227ac729fbd9e28ff8018fbe5300029c4a9a40026cbec2e2c7fdc0228090f90030e4f5a0004fc5d3c8004d8fd60e04bd6806acb7f28006192c4d000a2196590009b0002b41803b8f662f7d6ba3d84e00674d042000c7bad69febfd68ebcfcadf5734000ca4f8f00015c5e0f3fa5f7104b5fca5e5618c018e4e2f800299b45640026c6ff81ccc39b7e32fd5b96006574180000ad4e8390009b1000b62fd4eb2ae46fe3295dbbe00c760c1200151a7153fcafc8c1e1fa37f1edb80192de420002be36c240026cbec49036d24020c82f890030e7800800507a7c4fea04dcd6a7f20a7b5130063a337c000a7775990009b20014e1002b40004e810059c200cb50) ?_))
      (Good.of_replay (fuel := 24) (code := 0x3f268344c53fbbb3aa5f803186990000516d8e4fc4b6c569f818476d684006019aa20009df42290009b0f1f1679855099af189ca00b9581ec001288cff2001363fd6e7f1711f96e22fdb80194792840029c83527ff078137d3ee6ab97fd00332ccc580055b34648004d97f169dbd1c7ea47e3ef100648b179000a36ecc90009b1fe409aae2efd348e199400c93e5b00014c056d3f83e9d4fddfedc0e5214018a929d80027750fe40026c400538200c1e91675f5de8ca98c019cb6fe8002cfc7f67feb7c4f57beec041bd280332033a00055d840cff5762a64c7e6007194c006514f68000a87f6890009b00014e1ff4e979e9efc16113b8c00cb977320015c22953fc14a5f7f1fadb86dff001919d61c00296753640026c400538000da0beb81826cfc02d8f7f9b0030d4bf90004e2132cfed9dc994e7ee46446fe0064110b8000a43e4b90009b2f8d1038b1d02ce45348c00c07cd7e0013bf68d2001360004022012005f1c943dc3a0574eec0b001812bcf000268461a7efe8832c03fe51d7c68003142f4d00050d6df4ff092489b17eb2b0b06b00646f72b000a949f69fc8a344d3afeff43017a00c5fed9c0014acfe720013600029c5f5bc0a315601715001bc01869ef4c002829ede40026c400ad0bcad785a8f4236eb4e87802e810660004c6cf2c8004d88020d07511d5e2c888886044690059d11f4000976d8990009b1) ?_))
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x1020ee10dacf91841f8fe00d3e1032001aee25d301b82a4326f9784aab6400d29b7800017ca503301e64616e8f9454c9d1c00d34568a0016f6b99300c2b41628fa853d7f6e00cf7653400164c8dd2001380002a030292cd43e8f884fbdd7600d6074520018eb643200138500c91e7290fa7e42c79000cf898d000168c4473005ee9bc56faf17bee2e00ce55c7c00160364920013810033f71f54fb1fe463da00cddf4340015b26893fed851b2e1f7ecf897c40197bd010002a4d3d640026c00053c6051acf3429f11613d92801abde7d8002f377be602d9e05f95f3964d81bc01a3284ac002d722f2601572e1841f53cba95e8019e6385c002c4ac6240027000054040081080134c001e8c605b94ba799f063b9e49001aebe6bc003ab1d06400270a017fdcf5c5f510828d70019edc170002c6ed4e60038ea9455f6727fc7e0019b3f764002b1463a4002703ff124bf194fc5656e4ae00cb09fe80014da12d20013600016a3013be18b6efa00f900be00d0f0d740017463eb3c01318ef1d3ec160d16a00338891200057611248004e00005b0800b516000043fdeddf77d1f8e6e4dc200195968700029da4aa7f46e40196bf99ff3d898031c07d800050e90f48004d8c01b3e64bebeb8910d3780339f53000057adeecffd3c15ef47ddb7ac1bf006638560000aaaa1990009b0ffa64824d0fbb846b50e00cc6d988001530aab3fbf5026459fafcd385c401915d5380029301c640026c000538400ad4bed1af7df1c013502a4c8030fb9250004e5f50cfec45c316f7efaef329f0063e763b000a4356c90009b20014e100581081063d7ab87c8d760ad10069ebd40000cb1f3a9807c8631bb7d2504d2ff00680dfb8000b74e8f980480f28657d5e179098006770d44000b1388d9ffcdea5e42fb8dc1aeaa00ccd1e8000158708120013600029e3015a4a842ef9dfa0f70400d15554c0017e828320013840056e1ffe3d648357dca3a9bd1006660fa8000abac369ff14fac44cfc537bb85600cb103180014d370d2001361fdecbeee847fdb14620000626b43d000a17b3790009b0000b51805d58ca037d46f9aa930067af388000b323019c000086ff8b2ef5bb7e2900ccc2006589b38000a8809390009b1000b60001842003b70003d11007542010be1) ?_)
      (Good.of_replay (fuel := 24) (code := 0x20786635d8dee5530a72401b911d0400424405e7000021) ?_))
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x1fe83c82c19f8473dde4c0196f28c80029c68027f73e59e313f6ae1f31c0032163a000050239048004d8fecc5e260b7ef28b15500063f6d020009ff14d90009b0800c6dfd0c7d9e9084040066cb0af000abef84980459413cb7d60c85095006769ac8000b0c50990009c2ffefbed138fb6965f57600cd29608001533d793fec35818d1f803628f2001978a56800295881640026c0005387fbf8c2b523f1aeef1298032b6f3c000523dbacffca4e7da67de59a471a006620cd4000a9059e90009b2fe9ac6c128fcd53d277000c9fe3d400143306320013620040200099e5fb1f798769fbdd08a368018fb88980028ce2867e6d8bc361407992d62580306a9c00004d776048004d8000a70c04bed0f15be8393a6460034325070005d38094c0338b00d73e9e30c3bc0033e6304000597b2c4c0156d2af33ebedc4a2d00338f065800573781c8004e0000a80c007830e3e3ecde24b21803368ffe00056c7e3cc02b2dc249bea7491c540033cd44b000590cf7c8004e17fe6ea7d977dc6ec5307006668d8a000aa5e2a9fee499519efc86efa5a200caa1b5c0014d6e4320013600029c20056c101bb88bbc4f974923b1e00d2a7a7c00188363730203e33bcaf924767d1e00d3b6508001765c813004eea4a62fb02c878c800ce294160015d824d300d653520afa6fe2b28000cfb16640016648452001384002a0200408000570500379056f4fb1c01f84a00cde91200015882833feae84f5fdf819a0ac300197585200029e678e40026c3fb4a49ed9bf26851a6080329e4f1000531d29c8004d8c03c5be9343e9495dbf08034011808005aa4f0cc0256bc8113ead895de88033bc712000582d2ec8004e0401e2e1a5c3eb562fedf0033a7a53800577c084ffe8ab0c787dc50a9a3f00666d561000a9ec8290009b00014f1002b72fdaa11945efdd2e97b8800c80f40400146d51937fbd665232bf1d37a14a0032b20e080053f06648004d87f3b44eebf7e7dcb16a90064d8113000a55dcc90009b10016920021c000705100ebf2f71a5a58ff04868c339600be6d47000130aed93f7bdfd419dff60f596a00189bef2000283383a7fe963f4f03eee43103000331af2d80054a258cff641ea2d37e5285e5e800653119a000a41e8490009b0fe73aef354fcfe9b050800c9aa09c001483d092001362004025800010fcb3431cc7811b8b8b8600609fad20009f767890009b0003812004341) ?_)
      (Good.of_replay (fuel := 24) (code := 0x808917484c7d174c18e6006835645000bbc0bc9e0101d10739f59959a0a4019d6bdf8002bd3c3e4002700002d860337786cc5f32f4ed69001a46c06c0031b304a400270ac0219846353eb1afac6f0033b16730005818c1c8004e15fefb847fc8fc6e93644e00cad5b4a001496ce720013600016c3011c8b2e2efa2344c5c600d08bb480017506a3300e3ef1698fa610fb6ba00cfdad9a0016757713006d6caecefae1c796a200ce7e9100015cb9172001380002a02004084007421feee34134c7ecf07f08a0064392ce000a3ebac98030a5547a7d7774949000672e384000ad90209ff8264a7c6fbdeb5646600cc14b180015035752001361feef851941f7d42a7bfc0197f5630002a06aea40026c400808800ad4000b3c60373c48dbdf2ecc9909801a5435d0003475da2605b3ab33b9f06a1434b8003738af8002b104fa000270a036e0ae4d5f2f31bf60c01a52eadc003135482605b3ab33b9f06a1434b80033c9bb8002b104fa000270a02dcfea559f392e0532c01a332e18002dcd24e60176e64c51f51a41c080019ec1618002c5bcfa4002703801652b00e7d93e53b050066e5b0e000ab884390009c0000b6181099222507c89c2cd550069f8d84000c0d9069e0255664b95f427916f2801a17230c002d23dba4002700002d84005a8800e804014200019c0b000021) ?_))))))
      (Good.of_replay (fuel := 24) (code := 0x13b86e479e2b937cf053600084880c000788b608f96bd3911b0231b7c4f600c146674001353d733fcc576af5dfa210b612001930c07000296a83e6c02098caadbeb2c49b730033ae8ad000585ab2c8004e15ff15186404fc535c2e6a00cb1076000149fe3b20013620016c1800010800cf97d22abb26a80aa52dde2006138afc0009b8de69feeb940090fc7f853bc400cab17ac0014bbf692001365f23150f65e050bcced140181b20e8002691ce640026c4008040011acbde7df6119c1005aaaa7802fc1c900004eb77b48004d87a7c8839e064ab68223240152896180021da89e40026c0002d4401a78b8151bdb24468a4c5432002b94e1500048e21dc8004d86cbe556b4b902e287e360055af6dc00091c43b90009b1008b62) ?_)))))
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x1ffaec63ae8000000000009f24b59a005beccba1fe1f1d67f400ad7cd3c0076161f23feb362992000000000000f9e1cb3000399000938ffdc7be4a90000000000020f2eb06000732800c5ee1407fa4ada71500431e5b1001c8407f80009c0803251345c7f2f5bc73e0020982730019e13bf88050b0c7a07ed7b4c1ba001cbf7d80016e8a2a80009c180283cf4427f4f76fa6400227b487001b752aa880439438687efd82b4a0001d9dea000185e3658803c6f70fc7f12268656001e7c56700191900380009c2001501002042807bd394f87e69350965001999298001474091880b62ae7647de373a3570016fc48900126694280009c1805d0b5dee7eba61d10c001a66dee001707a4f88072083cda7e855b1ee4001901bc90015cee0080009c1805314dc667ed4a73f33001b349440017bb8b088065c291967ea402274f0019c7db800167c4b780009c1001502809858d1c47e2849d1dd0017bb44f0013a9b0488087f0be3c7e4e607fdc00187a41400144b3e480009c2001501004202005881802623d6587f502ff82f0026418ae0019d3ca08804e9c5a747eddca8b70001ccfff1001729b6e88079974d4c7e70bc6c070019393da0014eccc58806d04246a7e8fc327b10019f839f00158e5a680009c2001501804df8e7ea7eda58621f001e6b69d00162fe8780009c2002b810036c2804bda15e27eddfd2bd2001f3c3990015fe6528803a96629a7f121155820020f2eb30017d32768803f814b807f035a22f4002044b200017529cd80009c000150280acb388087df0e7ade300185e3680011f5ff388070c920827e860866ff0019d3ca3001549f7c880a6b4b6347e07d31fe8001729b7100132a3d880009c100150280bb18acb67dd10661420017d327900118e5d58807af422007e6d288c880019378b00014cf369880b62935187de5e98b10001694d980012b49f280009c1001502002040004201802df485447f3636fb1c0024604e70018a6d488805b2080547ebd774338001b495de001694d958808698af907e51a8bb990018848e000145e7bc80009c1805b0ebaf47eb876d36a001cbef19001592ba180009c28061a2ee8a7ead13fa74001a9bee700164ea748805bc1aa6a7ebe2e25c5001a4a013001749dd988070d4240a7e88dc10bc0018de6f500160b14b80009c10015008051ed8afe7ed62468d0001c0051d001746f2e80009c2809406c7de7e3268793a0017dfbb10013dae0f880762600367e7a099cba00192a9cb0015488f98807c1693527e6ba0b57e0018d52d600150122c80009c0001502002041004d40006f01007a4200df8001aa01) ?_)
      (Good.of_replay (fuel := 24) (code := 0x1ffb64f6f2800000000000a4700c1a00419ebd81fe89d694fc00bd66ebc00807c5462003a22bfc1feb4f55b4c00b4ba8f8008d3481e20065ac8bf9fe09c06cf0009c42dec007ad41720002704005403fedaa5a8980000000000104c1383000399001478ffe0f3ac7400000000000227b484600073280228bb65a7f620fe5aa002425c1b001c5c970880362365b47f235869aa002021b040019499f480009c1802a3bf2f27f48b84bb40022350c1001b02a4788046ff2e2c7ef3a47c94001d526ae0017fdbe98803eb0d4327f0b63d6bd001e483e90018cb73f80009c200150100204080222ba7d87f5fbb830c002676715001b1053f880215787967f666f9fc100244b02f001cbf7d58803497066a7f286b25f7002033e5e00199929580009c1001500002042805174742a7ed52165b9001cd574d0016bdcbd88065edf3b87e9f717104001b1054200157e4fc80009c080760892bc7e76aac97e001a1731200149bb9d88094fe8df27e2d5b6f04001863f580013673d780009c0001501803eda189c7f09ab286c001ece2b0001863f558804be62efe7ee7f0a040001bf3ae800183b9d68805ca0454a7ebb43d2ea001a85c400016fc48680009c1804ac1eb1c7ee95d4319001cd708d0017bb44c80009c2002040805aef25187ebbfb13d5001bebc7d0016250148807b27a1667e6ca262d60019370a30014cb1408806347c3287eaa1a033f001a0a1ef00169003e88076f8b49a7e79040d550018cfa8400157cff580009c1001502002040002b81005882008581801bcf7a547f72531209002b17d0a001b3494188037e4bd6c7f1bd475de0020c6e1200187a41188047028b6c7ef27f19b8001dc05e80017ae48b8805bf7e4547eb9c3e478001bb048700162eea980009c00015018036aa2f547f1a7950080022bf974001792c1280009c2002b810036c20117c1) ?_))
      (Good.of_replay (fuel := 24) (code := 0x800d6035bc7fadc7093300342bde90020adf4e8800a2bff707fbd380b5400379874800232e17d80009c2800d2350487fad5495dd00361fa7c00200f3bf80009c0802ec8262e7f2b10104800270620500172880d80009c1ffe35f6ae200000000000597c96cd0015a78248ff7ab5208c00626df32004b5c7590001383000c5d5078ffa477f970007ce340a00505cbb900013850011bda4c8ff87d69bfc00726ac8200492b3ef1000e2ad9fcff9ab078c400789640c004db1a290001384002a01002898f904ff2aff72100053995260040780e3100478f8ddcfebb0b4ce800481cab00037e64ed0001383004009f14cfecabfd99a00505cbbe0035dd8690001381001f428050ff50f0ae62005926642004505d9310036773c5cfef726fe3e004d2aaac003c123c9000138300249fa58cff3b246e5400555d01c00427b72510040bb223cfed30b6a82004993a460039a3c910001382002a00005704009a820105e5010c316110fc656e80a8003a676580023202711025666abe0f9953b7440002dd6a4e001bafc69000138300a8187dbcfd837e8932003f08c4c00298dd231005a0af2a8fe7ee0b9220043aa2400034e1df71008dfb8af0fde3b9f786003bffee8002f05d530001383008b6d3220fdddd0ead200403e2a8002cc4a7b0001380004085018155c544fb70db2b0a0031c811200213f20d10124383f90fc4784cb520035b97d6002406cdf0001384002a0200840400b103003d201df8fe9b7cb9a60069d5210002d558291ff8fbb932c000000000008eb5539a008405bf49fd7d35ab0c00a4700cc00686092200027040049cbfc87d11c8800000000000b22f9db7fb3d5b0a1000000000001964fdd6000732000fe080f8f6c5b87d00b3e539001aeec37000d5a23b8805f0f88727ea232e5e4001eb505f0013fd7b5880de1f7b187d7775ece60017fdbec000fe05bf80009c1001502811044ff6e7cd0a1b6a3001a1824b000cf55628806c9b986e7e7eb758e3001d8587f001355f5c88100038a307d328d6af90016e8a2d000f41d9c80009c1001502002040004201007290) ?_))
      (Good.split 2 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x7ff15382ed000000000002c5f39a68001f74e0e7fea1b383c0063ef48c002f45b5a80009c280042322ca7fd8dc1a3f00557661900267671280009c08008f8d2407fc30dc6ca0039a516d0024318a18800e0db8727fad8ad9ed00302783800220286788015f6803c7f8d1b3800002ac9fd2001e78dc780009c00015018005d7af827fd56f391c003b84ee9002ac9fcf8800b6c48407fb9fae6de0031c021b00246d48c80009c180052713fc7fd9449cb9003d64c65002c2fb0b8800a0f07947fc05a3c9d003358bfe0025a2a9f80009c10015028008600f4c7fc7ef93ee0037136b10026a9d0688011ed62307f9e14689c002c2fb0e00209bb898800fd281887fa6d4f0d4002d956490021ad26980009c2001501002040004d4280105176b47f9ffb095f00322c31d001ece2ad8801facb4ac7f697a0a030026a9d09001bebc7a88025b1723e7f576140a7002363654001bb41d688034df30347f2755d9b800204419500197ce2a80009c000150180190d50f27f818e861b00292216e001d9b2b6880232f12c87f5d40d91400259b013001b316a280009c00015020036c100420000b281) ?_)
      (Good.of_replay (fuel := 24) (code := 0x7ff18649cb000000000002c9331e680082941d87fc2340a8b00434510f0021d511d80009c1800e05d5127fa88a5f520035e5674001f40fd7880162bf5287f895cabeb002cf6472001d2d01d880207430f47f689cf21b0025332e3001c82542880288677167f4eeab4be00222984b001b9672188031ac53887f31f7ca8500205f70d001a3324480009c0001501801ceba5487f72b8f1cc0027fe95b001c5600680009c2002b800036c18014e2a6447f933ae3d5002978bdc002004b298801fb78cec7f6b747b55002539530001cce7d480009c1801b623d407f7b0a42f9002684d4e001dfff718802d115d8c7f405dacd8002135243001adcbe88802741b7447f532293f300226595b001bd919980009c200150100204080174655707f8508f0cd002c5f39d001cd574a80009c28031966b687f320c5a4a00207d20c001a239fa8802ad7a0807f4757f0510021b943f001b2909380009c28040269a867f081524bd001da7d720018fa9788804c1db4147ee67fb320001c555de0017e601580009c080374a2b1c7f2219e56c001ecd5a00019fc6a088041ca4a227f037924f3001d6a1fc0018d988580009c0001502002b818043003fbe7efea410e9001de80df0018429a38803a3f5a867f1822b21c001f019e600192ce5980009c2806011a2467eafc190d5001b29096001613d3a880537286547ed12b58c0001c2e7300016ee17680009c2001501002b808022edb4ea7f608b56e50024318a4001c2e72d880347ddfdc7f2940112c001ff2dcd0019cd0f58802dbaa78e7f3e40b5900021185fa001ac096680009c2001501802fdbc1f67f36a6df9f002134bf5001a1730f88048c897847eee75026e001d33dc90017c85b28803fbc38e47f08345f4a001e394620018a29ee80009c200150100204000420200b28100f600013981) ?_))
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x8029675bbe7f4bad488800223887b001b42eca8802327b0327f606d0eb50023abc5b001c735e280009c2803fb70cca7f0784b389001e8c3240018683b688035ef7e167f248c58fe001fe205a001981cbe80009c20015018030d803087f32eb4c9e00215a4280019bc8528804c5f30b07ee2215b7b001da3cfc0016eb52480009c1001500801c0528987f7867e09900269241c001da3cf98802def4dfe7f3d542f7d002137d8f001a9b5c58802758605c7f529660dd00228dac5001bb4ecd80009c20015018026b0f84e7f54d3c5b30022a4e71001bde3e2880217e859e7f6651291f0023ef8bb001cef1aa80009c280384799967f1c65f300002004b2c0018e408680009c10020400042028056e628a47ec4db5ca3001cc8b7500160df958807afc43187e687a1082001a374eb001417e5580009c1808a7c6b927e3b1df7d2001a9b5c80012aac4b80009c08043771f6c7efce8450c001e04da7001818cc8880351234987f289233b4001f40fda001a2bda18803e48b8ca7f0d563dba001df4f0400191e36180009c0001502805f827fee7eb0aa0e3c001b5cd180015fef35880519f745e7ed5a0a2e5001c825450016f27a580009c20015018053e28a4e7ecde08514001cce7d700166e0388807853fade7e70280dde001a239fd00145f4c280009c1001500004d42006f01) ?_)
      (Good.of_replay (fuel := 24) (code := 0x80159cbf847f8a01d340002e66084001cd0f7b8801cc3d9f07f75445be70026aae61001d365ec880278ace487f5182fc930022c9f15001b79feb8802ef192487f39c7810e00213cc90001a5070c80009c00015018014a4e23c7f93d8d3cb0029f300a001fe20578801ee4048a7f6de71ca30025cf7a6001cc8b7280009c10015020036c080252118ba7f597a1ef2002362920001be83cf8802e69aea07f3b6ac2ae00215acd9001a60e9980009c08032436dea7f2f68eb330020a972b0019d8b0e8804516c1567ef9935717001d4ab790018577d288039a2db8e7f1ac1ecae001ead31f00198cde580009c2001500002041801d6492b47f72d876fa002693ce6001cf91d3880234c72a07f5ff356660023a0318001c6d2488802cd7b91a7f40c1510600217226c001ac23f880009c0001501002042803d98956c7f0f01262a001e36ab90019102cf880338ac3a67f2d04d814001f9c5f5001a480d980009c2804420ea4c7efa9b67bc001e19d5b0017ec48e80009c0805552e72a7ecd1747d1001bad03900170c49788047661eb67ef33aa6a1001cf91d600182ed3980009c2805f417aa87eb0e94c7e001b7fee60015ed6c180009c000204180284598367f4f75e556002267c6c001b7fee3880346645527f2a8397ba001f69c11001a374e88802c928c6e7f42cff0220020b9ac8001b5cd1580009c2001500803c2626c27f137ba52c001e453730019515dc88032feb3527f2ee6bb45001f91510001a73e7e80009c28049452bf07eee246b49001cb7cf00018104838803e4b2cae7f0d589743001defaf9001921b6380009c2001500002b81004d420090c000eac1) ?_))
      (Good.of_replay (fuel := 24) (code := 0x80375081b07f16c902aa002326f9a00173a28c8804cd1668a7ed70e550d00201ab0d00155fe4280009c0802477ba047f558901910026e6a93001a05903880293abea67f4a431638002362cb7001a8ab818803e584bb47f08c4ce94001fc46840017d82a780009c1001500002042806de38e207e7e1f876f001d00193001381f88880a0077d807e046351a6001a059060011a7b3e80009c0803d3a1a3c7f0b48877d0020315590017c8b5e88049d335c67ee9dfb4e1001db2b3e0017443d48805cd72ff67eb6733f9e001be83d20015ecbad80009c0001501805a3145fc7ebac8ebf3001cd0f7e0015a14348807d57fdd27e61183f7c001a60e9c0013ca90080009c10015000036c2004d4180635cd6007e995d9bec001ddecda001401f98880360a608c7f2236a4f60020c549b0018e209b880538289fa7ecd936674001d365ef0016351a780009c100150280696ca5de7e80667056001ec4f950012f9e5f80009c080d646b0327d8ce675a20017d82aa001049c948809452ad207e220c7f53001a5070f001230d7480009c280e7de639e7d592aad610018683b9000f41b5b80009c0002041004d40) ?_))
      (Good.of_replay (fuel := 24) (code := 0x1ff918659e0000000000008f7c325a004e24f741fe4134bb3000c52c24800734a5862007811ac61fdacae3a6800a6a1dd8006be145e20052370f31fe40d2429000b65e75800777b35e0002708005400008106001c476961ff0e77c450013707104008315262000270a0025bc19f1fefb863de800eee6360008a0487e200306d89d9fece6e524c00d6659ec0085e439a200188fa5a9ff50f1733800e5adccc00ac4d0862003172d249fed8f2af4400bf8c7000090fe5d2000270400540800810200942fb951fd48a57884009d64ac40066699b62004d436dc1fe63cd7fb000ab4d25c00814d2fe20084ef7751fd964111940094d18400070bebfe000270400540a00aef6e381fcee1658b4009667a180062494d22005c8cb931fe291da59400a2cabac007c01562200a27ab411fd33d8fc68008c94bb8006b8c0ba0002704005408008100010807ff68245120000000000014595743400369eab23fe746f056801e9ebf580138310147fee77dfa00000000000029cca906000732001270800e09212c7faeee5c07002e4d67d0023252eb88017da38947f8795ad7100285ee77001ec4f9280009c1801129523c7fa1eeebf8002bcb7500021875578801dbf78507f723c5b780025f7119001d33b2980009c1001500800dd8962e7fad50d6880031c786300215a4258800cfcd2f67fb3b21e30002ee43b400240e555880164197c07f8df4e9870028c8f45001f8462380009c1001500002042004d410069e200da60) ?_))))
      (Good.split 0 ?_
      (Good.split 2 ?_
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x100a7a1a0c0fca7ca6bea005eaaec8001f37f7d1f71f2a1fe4000000000002c89a21bf661023ca3f7965f7850031fb2c480065ee9bcfd79c5a12980514debae0061b7d61000a4d86d9f8889e0593031743a83600c02185c0013368d72001363fa3fc3881dfcc6f65798018e13c88002c320ce7e931bef8540535a78ba80309edd7000529c50c8004d8800a717d6816d5aa806369d7fc00619d726000b007de90009b0003671bfb57fafea9fba1cafe60019025fd0003229ef640026c4002d8bf4a3af4543f9682fece8031c6a22800658cc94d000032000b60005b618130b2620a7c5e287fa2001728810000aa8d2980009c2006f51) ?_)
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x8158ac555e7c342a4287001892537000b103638) ?_)
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x81e9bcaad07b8be05c21000f0879e000b0c8308ff35afe248fc30a2dfd000cb5c7920018b98dd340000cbf73f247a0bf6ad4a64d803216531000602df3cd000032000b60001841) ?_)
      (Good.of_replay (fuel := 24) (code := 0x5fee9472254fc81f6fd7c00caac46a001592bd73fa0cdee9f1fcfc0bf3dc018db6bc80029aec2e40026c7fab694283bf304fee44003289dd100055d87a4fe23e73dec7fa20e02300062c69e8000a5baae90009b10014e0fed2717c06fc9a3770c000ca78f28001685c992001364006ce340000cbecbf85b67c0192ea19a0030f2c940005098544fd6be63f11805f8354a80061a31b8000a015b790009b0fd92314d62fdebf1add600c7e0ff80015106073f88ad6760dfe8d2a2eb0018b126900029c1efe40026c3eee0ed00e3ff61dc8ee803128365000519146c8004d88010097cd999bf8680f4a94d4f0060d33100009e09bc90009b1fe656e932cfd0dab517c00c98bbb80015faabd3fa4ab33b15fcbb8c77cc018e27e74002b7e72240026c28000197e1a8784f07fabc2b8660062b6d54000a51a1d9fb40a11387005388082400c3e4dd00014624e92001361faf0d6de75fc0de10628018f5f31c002b0a9fe7f1c5f60acbfc639f7c60031750ec00054e2f448004d8000a710015a08021a9004338dfc875a86f0ff02388608001565bfc0013cc3111f788a95d85ff97fac4f00189689b800294793240026c7f3d9b348a3fa3ad7b2b0005902dd8004f7f5640004d97e2d343fbf7f986b22df0062d6642000b17c1490009b0002b41a000065f4a5a2a062028dd0231c0185091a00027d82aa7f176b473e3fcb5ccaca80316c96300052fca84fd42f9497c80895cb078006167065000a06a6c90009b10014e2f71878b0d304886d11f200be6b23a00136490b2001363f325c87ff20414391cb40182f56000027bfabe7eca7b2a97401ab5e5738030f082200052a21448004d97c8bec5a8981435c44a700606bfca0009a466190009b1002010fcdc6b6f78fea9cba66000c68f9500015923ed340000cbeae91d498c0374f135e8030c6a0d00050c0ddcfe3e21726f7f86ddb42b0062f360d000a7def19fb03b7a7750092085c2800c38803600145495920013620029c4004023f8d46fb041fe40e515c4018b8f87c002c73c6e7e95f44df3c05073abdf8030a2ebe8005029ac4fda10884138029070ebe0061f389e000a6604f90009b20014e1002010004e82009cd100ccf0) ?_))
      (Good.of_replay (fuel := 24) (code := 0x81c395904c7bb82b87a80013f0f42000b11d788) ?_)))
      (Good.of_replay (fuel := 24) (code := 0x8023a360ec7f3ec04b270030bf48b00165eeae8808e77a5f47dea0ec00d0021790e9000f4f94a80009c1) ?_)))
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x202e959bac9f3854bb7a001a35cf800094dd60a7ed4f52dd1c00ff37c15803100a1c8006314bdcdfb5104f9db0042b18d4c00c3fe2c200175bafd3ff8ee60e81f72965f734019982c480035071a640026c8005384005a4b2b64339724b53df9dc58029945650004286f0cf85844fc408568ed11c7005c261c20009c671c9fb8601cdd7000c3350ec00c450f7000165c3c13f3d97aed4a035db74e540183ea7ac0029590e240026c7ecec95a91c0164a627d8030f71b600059e02bc8004d800100979f091ba9583db7e8cb4005d8b71000099d52090009b10036720041a1fb53d4b747003fcdf05600c4028720019d1ab13bf9a0331523549c43204015c28d180022d0e1e40026c6fc8c49b56d8142fde14d00606c75f000b5ca7d90009b1000b620021c0008821) ?_)
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x79191895d784adf99bff005cc810e000986fde9fa99d0f73900fe6cf2a600c2eaee400137de4b3f78a82cbedff9612838801896b96800288db527ee56c1c1a3fff038bc500311a7088005184fc48004d8000a717a90e32673833dbb3afc005e283da00096a6c990009b1fd9e9babecfddeee27b400c7f8fd80015363db3f8dbf19fcdfe391c077c018b9c6400028d3e8a40026c7f5427e59abf8c24a63c8031d91738005512654fe03c3fbac7fc34e3ade006290f27000a3a3d790009b10014e0fe4833bce6fd2c898fe600c94e35c00162e1b32001365f3eb5369a6034b910af80184032e400275fa167f30ab7c7e3fb1251a9d003198715800527ec4cfd549187e6807761f878006180a9b0009f463490009b1fc45e12842ff461af56600c589fba00148f8fb3f47f39168a02b4f9f48c0184d27c80027a9fbe40026c400538000ad0800d9c401b98bcfaef7dfb41eb258c40802ec83b10004cef2748004d8fb7e5e62d982520d76a5005f25de10009d53af9fb9221df50ffffb7ce5a00c4641f80014829d92001365f56d68fbea01c1c812ec01862a804002952cd240026c3dceb413d2c1198820a6802fa494b0004c3a87c8004d8fe25f76b0c7f9feaeae60062ca1bc000aad6299fda343f8a4fdda0bffca00c802060001632ecb2001365f8b29bb1a9fe63f667b8018b55cec002c89a2e40026c3e97d7abd4404e8698048030a59f18004efbdbcfdd9bb6ed37feeb0919400624c9a6000a4792b9fa1cb76991017e09c74a00c2380a40013ce08520013620029c5f1b6d0c03a05878f1e900181143500027a981e7ed44cedc84010a061890030ff9d2000526b7fc8004d9000a70001b38802c017963fa6834846505c5fe005d0a1f600098e8a890009b1008ff00137c2) ?_)
      (Good.of_replay (fuel := 24) (code := 0xbf95bbbd18dfdb4701f50018c7a214002c90ab240026c7ff2e46aee3ee411acef803332f9d0006acb3e48004d97f927f623d7e2136936300659ab0c000db8dad90009b0f8f15b114f02ad9e173400c0a63ae00143bc313f7e5fea8f5ff37a72efc018a00414002a632d67f59bdce11bf864d397f8031e39c9000589da9c8004d97d663328ce806558e3eb00619aa52000a22d2490009b1002012fc4b47d428ff4082d56200c5931ce0016be08b3f499d6708e0299d7f6e40184f84b000299432640026c4005380010686ffa76940257e0ae930de0065cbffc000c0988d9fdae5f2cc4fdce65f00000c817a340015028493f78f14fdc9ff915b9d8c018972f5800284d46240026c7f2302b82c3fbf56a01280318082580054c7b8c8004d87eda9d90ab7ee399cc0700641284f000b0f1bf90009b2002b41a0000657f30e3fbd73fb0ea5729003198d5680059d6bc48004d8d000032000d100046b1004862) ?_))
      (Good.of_replay (fuel := 24) (code := 0x79d4b5f02a83f6ce329a005d713d60009f29859fb21073fc90073f8a95600c3b47540017ab7333dbd29408aa1afa1dac64016c58330002688ade40026c400538bb86e479e2b937cf05360007eb932000788b6080009a1) ?_))
      (Good.of_replay (fuel := 24) (code := 0x10198c98ddcf9bbbc70100048568380016898ed17ed4f52dd1c00ff37c15803100a1c800651d81cff619b06cd7e5530bdb300652b845000eb317890009b20014e1813d3f22567c501dfef5001702751000aae35580009c20021d1) ?_))))
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x80a65f46407de21f8652001ba79a900106f57888066c8e1c67e849dedf5001f674a20012e79dd80009c280e38f07e47d4f8200be0019cedcd000eac73e881344272847caeb9be0600173a28f000d61fbb80009c000150180cbf2cb5c7d7f4a913c001af851a000f0879b8818efbba0a7c04fdb61a00155fe45000bd8a6c80009c1001500) ?_)
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x81d135436e7ba97aefb300136c641000b3f1fa8811d9bea107c73763e67006a48ee500106f57b90009c0) ?_)
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x40c5c7279cbdfbeb108e8036218ca80065d771cc015d5a0c0bebe6b55fb8033902900005b15294ffc619d3197dea1b0a64006616682000b294de90009b08158b72e8a7c3149085f006b4930c000bfae2290009c2ff980b824efbc787abfc00cc4a1d20015fcec93fd5aa3d9edf9832f9fb401944d7bc002a928e67f6e7803b33f7094f9a100320b88a000541b4748004d8000a70d0000320021c000437180dd3a4f3e7cbae195eb000df7116000a8830080009c2fec1a30decfcac0cfc8c00ca538b20014e71013ff0db29755f7b3e19fd401983f448002af3a2e40026cbfa0c2e8c0bf3b96ea63803272bbf80053f6fd4fe85964f157f3c8a862f006371ff8000a309fb90009b10014e0801daa5e827d8bf85e870066f9ae4000b4faa29bfe0f1f12fdf8c387cd7c0195e28c0002ae220240026c4002d80005a8bf57f325543f882d08860031e039e8005148ae4ff5177ac357e664c738e00650801c000a6fe149ff7c43a788fbe543efde00cc05b0400156d5992001365fc91cdb909fa5799047c01929f5880029b08a240026c000804800ad07f51a55b39bf8ec43aef0031d4651000527ddacfe263d6d127f9fa2659c0062ca924000a2c8e690009b0ff9bf140a2fbc35aeca600cc53cc80015a4e053fbc1d31601fb32a74e2c0190f6a7c0029ff32640026c7f9fc36214bf3ca53bbb8032709740005541accfec7eb66457ef73484fe0063ee3b7000a53ce990009b10014e0002b42f9f7e47c6101a383ef2a00c204ae8001366de53f8a736a29dfe6fc533cc018b427240028c628a40026c80053840160020457707d49f1f05f700401a8a65d4002f89ae26009d3f252df6063276e0019c50e50002d110f67fd5f4cbbd3f030d743a0032eb60e800578d2448004d8000a78c06db8680fbe5e6d61f38034a5b5680063a967c8004e17fe43ca14e7dc9ccbbe0006661ffa000bd7d9b9fe580ee0e0fd1bcc149400c96f7a800155f4a73fa688f040dfc9c602c88018e5f1080029ec8b640026c2ff4da41a5f7e6a5a07b10064ffab6000af26fd90009b0000b620021c1002cf00059e2012501) ?_)
      (Good.of_replay (fuel := 24) (code := 0x81843753f47c0029b2e0000ea2898000acfb3b88116930dcb7c7b4c35d8006a2c761000ca7eae980cb8f4c3f7cce5ebf64006912e28000bfbbd89805b0a34267d497bac8a0067a85f2000b2282b980b25833917cea1b48cf0068bc1f2000b7802c90009c2001501002040813f999ac27c4d7b24cc006ad857a000d659a990009c20036c180b5af5f597ce66feac50068c769f000d723ee9803ad3546c7d6c6f8d2700674aedf000b22ba5980d17a194d7cc7d92036006927c59000b75c0c90009c2ffccf962f0fb8ec4742600cccf7f400153806d3004ee8141efb02cadcda00ce293b40015d83b920013840029e3ff9943db4df71e44bafc01999d3f0002afe782600d24ca5edf5ccd077b4019ce5060002c3658a400270bfca824c0b3f0f438bd00032d049980053f4e348004d88010104055e352b6be78a89ff18034530ba00060de6dcc03a88f2af3e9693067e0033fb78b8005c62934fffad8d2af7db17fda2200669c784000ac9d609804dbfad897d57eb4077006781544000b150f990009c20014f0002031002b72007a0100854081e97504e67b8c335d9100103b27b000b0c50688238ccc7547b2f4282aa000ed7f29000b4fa9f880d540397e7cc3af93d100693533c000cc1da99814fba85107c3b634655000d67e78000ab668980009c2001501002040002b82) ?_)))
      (Good.of_replay (fuel := 24) (code := 0x81651e4f5e7c26207def0017e7eb1000b170d68) ?_)))
      (Good.of_replay (fuel := 24) (code := 0x402f211e9b3f1cdb30f300163ebe80007af30ac7fcbd929e9000000000001ceacfd6803629afaa7f078e1b7600284e05400152b59680009c100127280659f12487e29d07984002a91003000f438dc88013c90e747f8c49d8ef00332546e001bebfca8804a34d8767ecd4349870023df0cc0013f0f3f80009c1001502002040) ?_))
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.split 0 ?_
      (Good.of_replay (fuel := 24) (code := 0x1f2357c40fa050795c82c0181b77a00026925927f6e4d010e3f70c21d6200320b34500052153f4fe9c06803f7f251fdf7f00639b436000a2960090009b00014e2f872ff923f032d0916f200c006994001333dc32001363f138f0b61a060685a914018074c5800267213e7f10a1eff83fd264b9ce80316115280050df2bc8004d97a75bdb23b8358849999005e0cefa000967b1990009b1002010ff02b37f2cfc66ef6c0800cae6210001523615340000cbfbf00a17cbf1b8357c78032b5b510005436664ff31754b007e8829e30d0064c333c000a619fa90009b00014e18012ebb9987d9790cbe7000b7ecb0000a493fc8ffdc34431efb7e684ac400ccf6a38001643d0f20013620029e5fabceb2049fc4435d410018efcc140028c8ac67fbd86b8223f1d152f650032b257c00053f24ccffc0466a617df0571aba006608168000aca68190009b2fec4540ae6fca93215a200ca5983200153382f3fbc12c5d2dfb33568bcc0190f55b4002912f4e40026c400538000ad0800d9c7f88dd9185bf54d23b6280324083c80053124ccff794aa5df7e3c099b83006560ae9000aa8adb90009b2fbfabbde10ff93d5bc8800c50cd200014085ad3faf956cc81fc04facc6c018f6f698002924ffe40026c8005386ff5f8f78ce7e575c1a34006526fc4000ad365390009b1000b62fb113ae65900842d669a00c39c7300013de90f3fc168ac6a5fad98874a00191a13b00029db7da7f4bbd4aabbf94efa9b00031c96ba00052f7bac8004d87e2ad020d27f9ae57a870062d2537000a1f87390009b1002012002b410064e000d682eb46d6af610ffdfa6f1400b45cd8c00120948f3f96a0a9f19fda590bff8018c934c00028a89d67e23079377c0c4ef318b8030097970004cdbf5c8004d8fb9271c52b823e03843e005f3ca270009cd06990009b0002012002b41) ?_)
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x2019e97ef61f4ef134664019f384a80030f670e6015f2252b1f53416656c019e7af68002eea8ee6c01a0d5f023eb9db3a0980339bf7400059055f48004e10005b8800b58404b9bf61abe83ec6b378034314a2800684f5ac8004e158053dfa1ac7d5144edfa0067933bb000b2c8b890009c2ffee661a84fb6ad8bbc600cd25dca0015797b32001363ff1e9188c1f7a1d297c0019868d78002a650c67fb9de1482bf20f8b01f8032aa0c3000511013c8004d8800a704056b2c0ba3e77c4fc0b803455c0a0005f51d9cc01a696172beb977a38580339cfa500058c1f6cc03a8dbc523e968dce5d0033fb8770005b9e00c8004e1000a80c0139a305b3ec0d51ed0803389f6b000578f0dcc038bfa4fbbe988573838033f5fe70005a540248004e17fe1df9a7a7dcc56314e00665bf9c000a77828980144bc7377d96150d760066e0346000acd02990009c20014f1002b70004d32007bb1b0105873eeefa3c6a7e5000d042ebc0016b36292001385ff1b8abc51f7a51014300198615e8002afc15a68000190005b07f98923a287e1abd98d00065a8e5d000a620a69ffc4804ac0fb97dd23e800ccb9df000157055f2001365fdcd7aeb45f90952945401954d1580029aa96a40026c0008046023a14ab21f445737c6c01a11a9440030322ca600ab851e91f5f6c44890019c78800002c392de602891e10a9f3eeeda63401a21a8d0002d91b02400270bfeb15d4d6beec71faff00331f32300055dc3c4c006b85d3fbecebcceaf803366e0080058634b48004e1000a780015b8801b597e41f74f497f82e2d0f60062f9ff8000a29a6f9ff6f8b8b7efbf2ddd89a00cbe6b600014f95ad30015cd20ccfb406cc53c00cd8de8000159f67d2001385fd8719388df9540b50a80194af91400292fa4640026c7fbde0ef193f1cb544658032b3252000538d2f4fe4f8e6fe37f74c658040063119c80009e829490009b10014e00036820041b100b540) ?_)
      (Good.of_replay (fuel := 24) (code := 0x3fd3f14530bf0533dc4a8032e69080005527f04febd32af1b7f026f686c0063d9aee000a3cd5d90009b08032f9a6197d74ef53d2006734c18000b714d29a000063ffee1f8bcdf6c30df08c019a790d0002beef327fb27c3f2b3f28cf5d0d8032997f200053467c48004d8800a700010e97ceb8e91d880e26beb9b0060ebb8a0009b12c19fecb112988fca20ba63600ca687e00014ddb793f93b0f572dfdd663369c018c40eb00027a017a40026c0005388008047f48c63c6dbf980806bd0031c3f380004f9fec4ff909b231b7e233a728400659648c000a4d6a79ff8adca1fafbd5a541be00cc2982c00154daed2001365fd62fef3d1f97a54491801945fd600029ac2a640026c3f867402babf575ced4580323b916000505f4f48004d88015a17b7cba240b8253b0b9be005f240400009839a090009b10041a0) ?_)))
      (Good.of_replay (fuel := 24) (code := 0x101a3c812bcf98ec89fc8001d116880015083f910077f1d5ecfad663177c00ce9c6020017d17bd37ff09d2808bee683cc4880332d2aa00056e98848004d80005b0ffd137aa907dde330fc2006631fd7000afe5a19a000065fe659a5949f8676cde2c0196ab618002a756127fb2a7c516bf28a12da0803299e0000053a48bc8004d8000a708010e0402ea1742fbea388ba5a8033d77bb800662d37cc02d37eb5a3ea511b9e400061036b80052ebab45ff7d3daedefbe4387bf400cc08138001597b272001361003de9e866fb1526c6da00cdfa6e40016ae72f2001384002d420043c0005a4400d10301af105a2af982568c4000d27ab920020d1181200138501a7a7170cf98a83b23c001ebcc300015099ff17fc7afbeacbf124554bc8032c9b5580056197248004d8d000032ff1d28325cfc4ac6929e00cb232460016b1c97340000c8002d83f90640bbdbf4ce2c43380325016a00052ebaccfec727d2487ef80173230063ecc300009fe13890009b1ff9d3d69eafbc1f714c400cc570720016037ad3fcb7f3fffdfa2f5131a00192ef7a000293a8de7fd32c8525bf0605de930032e4bb900054f99b48004d9000a708010097ecf21072a7eefa60e210063fc27f000a6d3429fc553ad7c6ff36340b1400c5a3faa0014037232001363feb3619f71f8146f82ac019763f90002bc15c67f65b896e1bf79c1bbb00031fa832800521040cff3a51db727e7ecc1cd90064d60a1000a8257190009b20014e1002012003670006e618061d8c5dc7d4214e6bd0067bca4b000d3076d90009c200951100a050) ?_))
      (Good.of_replay (fuel := 24) (code := 0xfd23163a1afe6022f0ee00c70fc900013e7fa93fdb7c53ed9f92062100801951c330002b2412e40026cbf4a9de6ad3f961bb44f8031c758b800525843cffa2949fd77e1010e56e0065c0831000b04a779fe015ece98fd77303c6000c8bc890001412da920013620029c4004021e649e9c25610de7870d80174d06b80025480ae40026c6ffb7e66c857df94c04780065f3aa4000ae4dc69fecaf34becfca22b57ba00ca683b8001576df720013600029c3007877e6aafad5d1dd8200ce9ddd6001951b913001d825750fb381dd42400cda28d40018efcaf2001380002a05f8e95b9e79fe2b3254b0018bb36a00028bbaf27fe805cba8beefba4d24803317885800585ea6cff18d3e7127ea2294d2c00648fa99000a66fff90009b10014e2fc1365c99aff7a5822a400c53585c0013b88d73fa2a5a3525fcdd4d326c018dec8540028f3df67fc97ab36c3f105c6b238032cde2000054ed47c8004d97e3463ab997f90f8530d0062e2a6a0009e377190009b1002012002b40004cd1007b62fd3933cc74fe490bd6da00c738aa00015800493fd6e97cec9f96e08c86c0194795ec002d9552240026cbf9f0cbdcbbf3d666b9300326f0fb0005eb46ac8004d87e5c8078997f675225ab00632855b000ab98a490009b1bfd3a5f531df9a55f9974019406f6c002bd954268000197f1f2982c77e9b7af19800649ccdf000b47a2b9a0000640016c00030820033e5ec687621e60ad762e0d4017add9c00026fe6827ee52f5893bfff421e2600311a1038005023fbcff53f7b4067e63a6568800650d78a000a9cb839fc8a53e66cfeff22345400c5ff10800145858120013620029c5f5967e737e0197bf94380186672a000270a51240026c7f0890aba73fdabe482b0031538e88005240424ff0fdc0fd97eab9d4e0000647d2fd000ad07689fcb5d0aafefed1f4f65000c64b0c40014b35f320013620029c5f2d72f777a0463e8cc8c01828c2f40027a844e40026c400ad00016008018cc402ad83dee5c3f09c0f9daba71002fc96f18004ec577cf71794ec8c869d24619b005b2f6a600091e57790009b00014e1) ?_))
      (Good.of_replay (fuel := 24) (code := 0x4055a670393eb66b37c40011867888006ab7cac40b2bfb5e13e1171ecdf80085fb2d80056041cc7fb6dce87a7dfa67d9f50065f1262000caaceb9a0000640016c302ad1796d4f867736e260024f8e9c00157309d0001385f7da789d28000000000002f80b39afdc1b50348000000000000b04a7460007320008e10011908167a1f6907c46be16ff00165eeb1000c5e07d80009c2004031) ?_))
      (Good.of_replay (fuel := 24) (code := 0x1fe5cd98c3df870c175a4019696d88004be4f767f96269da4bf46ce2a6e80325c2820008022eac8004d8d000032fd0db81b1afe766dac0600c6e8a2e00173e96f3fb0bfe4555fbf1718d30018f931b800363f31240026c3faab690033f310d50bb8032885530006e62054d000030fe18895c06fd5ecbd84c00c8eba94001aad65d2001362002d240059e37fc08aeca6bf19dff8510032b93a8000942329c8004d88005b07e024197a2000000000000c0b0f16bfe66626f21f8669790280196ad378003ca935e40026c7ee2c650db80000000000058bdc33000399000a08c08ba927673e46eedbd6800e19e298005c41bfc0004e00014017d9e795aab802ba7eade0061ef9960009cb28f9fca2105b6efee67bd7dc00c6286140017107052001365c0153fbe9a34d9414240015c620900022d69aa40026c7ed4f52dd1c00ff37c15803100a1c8006540604fe8f7771da7f323c4ef7006384130000e0b50790009b2f7d79c9ead03c92bbe3400bf498fc001590ad52001362004021fd291959c1f9b7aa35500193e17100035151d67f888a0539bf552a471700323fd820005d4d0348004d8dff37ca90a6fc2e64818600cb616d0001aa3f4720013620016c5f5ff783072012c3afdd801870403c00292ba767fab1f9a123f309dff270032893b78005f0168cfe974c22f77f2a0fd217006392816000aa2bee90009b10014e2002011fef5941096fc74e411c400cac82c4001edd29d340000cbf1fac9a9f3fc2cd1b9680317abd3000605eb4cff77d4520a7e3d97801400655d5ce000d4f5689fdbd98327cfdbe6c8a0800c8356ec0017ce59520013620029c40040220059e000e3840169c33cbff36d4d4224e212d2002e919f08004c8b4bc8004d96705d867899541c675290053a73ac00085d85e9f7216befa1047f7d62e200be7551c00130bbb73f686f5215600a1358e900187d281c002ab8d6240026cb7b758c3d346dfd3c1e9802b69b380004575ec48004d88010094000031002cf00039d1) ?_)))))
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x7fc4eeb039000000000001bb66fc68002fb3cca7fd9cbd96f0077ce2e100243287380009c0fff18ccd1c000000000007080dc0d0001899940ffe99b0d880107e234200748dfb11fff068ffa000000000001148915d8001cc80049c0006c8a020c488e21f4ca0ccca000ce15784002ce4d7620068f4eee1fd508fe6a000f15597c00593fe0a000270bfeef17bf50000000000010b35d434003d9fdc53fe212722f8022a89c68010fe5cac4001d9ba0b3fef2a7a2900282db9f8014f30e5c0004e1000a80000ed9001a18c000efcba83ff39552a9003d707c080155aaafc400dfd00ae3fa21f12b4001f16cf1000aad4c9c0004e0fffdc1775500000000000531e246680010946327ff395e04600679395f003c5565c80009c18005f84a8a7fcc7ab30f004df575c00230cf0e80009c1001db2ff60ae887c0000000000032021a0c000e600079c1fff51f53c80000000000137d5d65bffb32e368800000000001992a35b7ff4ea93d20000000000030bf4886fff108b0e2000000000006f30e8ac000e64001fc0003123ffeadb160c00000000000f9c68098001ccbffe904cc6800000000002645d1937ff3e614fa000000000002f557616ffeea701fe0000000000069d520ac000e64001fc3ffe64b997000000000000e9feaa58001ccbff9994c70800000000001739747b7ff88d2eb70000000000037ae79f6000732000fe00032a0005e12) ?_)
      (Good.of_replay (fuel := 24) (code := 0xfffffe9574000000000060ef6b26dffffff4d2c000000000135278215bffffff3a100000000002f11b30237fffffe97d00000000006125edf76000732ffffffcc4e0000000000b98c387ac000e61ffffff69200000000001472ac9198001cc400850bfffffd28300000000001e7ea23ab0003988019517fffff754f000000000034fe0f1b6ffffff48c0000000000079b0fcfac000e64001fc1fffff4aaa800000000007a1ddfb9bfffff668700000000001454f90bb0003997ffffdf96000000000002224217f6fffffd938e0000000000510a583ec000e64001fc0004283ffff939fc00000000000398841b9bffff7a3ce000000000008726bfc37ffff7e1d20000000000157ea8796000732000fe0001891fffea6613600000000000f829624dfff25e97a00000000000121379b9bffef98c8d800000000002ad4a5bb7ffebe5f360000000000064dd7996000732000fe0001891fffe251cde00000000000df36e38c000e65fffe466fdc0000000000240501798001ccbfffebc6cb0000000000064ad88e37fffa59d17000000000009a025336ffff5c0574000000000013e31f20c000e60001fc3ffff2ae9a400000000002dec499d8001ccbfff42be28000000000002fc42af37ffef78c63000000000006bab41e6000732fffd62e7d400000000000c719156c000e61fffd001b7800000000001df38b798001cc8008507fff6961b600000000000338bde230003987fff8c277f000000000008dc7a656000732005560008981) ?_))))
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x3) ?_)
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x3feb89b740800000000000fb3a4fb7002fd846acfeed2a354a0065cbc3200339db951003ce5fbb4fec9d6fa8000579547400339db9510087673838fde3050cf000426fdd6002c2d58d1004b6474ccfea975390c0049d1a0a003577e9f10063cf4b68fe59bad8bc0044afd240031b303f0001380002a04004082005701ff67db46600000000000080c5559bfecfb68cc000000000001018aab3400ee64e8f3fb7025c5d80144cd8f800dce2bc47fd2d8d546000000000001e5f2d16000732001271001b200023d2005c10005db1ffe64ff786000000000005ccc102d00086c200cff9cdd8ef200dc1f3b200424405500013810000a76ae8fff3fe70b8014e02d3e008e83aa51fff46b6c480000000000131634858001ccb00002180011c54f27ff18321ea007596bdb0035e567188000db28427ff41c398c007d1dddd0039a516a80009c28003682ad87fe1d4ab0c004c58d24002cf646f880063ce1e07fd097ae4a0041768ad0026a7adc80009c18002c0ad087fe69ad841004ee450c003027835880050a81ec7fd816a3c70043a155200296a83580009c1800371d7fe7fe032e39300516fcf3002acbee280009c20020420036c1004d400062d20076c2) ?_)
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x1005f587758fd5b7e1a2800859abb40020d117b1fe9549ebb0000000000005f9fab98001ccb80d7814be27d21795b4a001e89edc000d09eb2881089e4f727cde53637e001a74512000d09eb28818b44dcc07bf9472bba00162549d000b0b56280009c10015008040866ba07ed98c36fd0028b7e7a00136c63e880512d5d9c7eb7a1e99e00231f7a600136c63e88093d23de87e0543ec3e001d870d100109101480009c10015000020420042000043a1) ?_)
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x7fee0d711e1f7e3dcc74c0197d1ab8002dcee4e7fc115a043bf194c6b4a0032ba78480055612448004d87f7764abdd7e3e0e2b1700655c5fb000aac24890009b1ffc08a7d90fb9c1d342800ccafccc001972f0f3ff99bba4d67e19808a440065aba03000ac9b0790009b0000b51001682fe03f7706cfd7474b76c00c8c1cac001466c793ff598100fdf762ae52580198fba1c002d2323a7fc48d5b103f159bb77a8032c272a0005502cec8004d8800a717e5c9d3ccc7f67343cc4006328887000a131a590009b1002b40b011cd8753afa22f0473000d08cab0001e89edf20013857fe7e2f67e3eefdf9f8b0033173180005894244ff54c8072e7e62c9962c00650f40b000a88c1390009b00014e180a553bd1c7cf8641a0f006890ae7000d73933980226d361f7d86d3f807006706bdc000c11eeb9ffe88ce42cfb7122d9a200cd16a080016ebc7520013600029e2004064007080008a65f87f59251885432403d6005c4609400093a3429fd7e924f24fe007f8a4a00c7bb57000144cd933ff8ee159fdf7296b0440019982b88002c4a93e7f9fa09814bf3cca08638032704ca00052d901c8004d87f4a2b8d1e7e6e06e97a0064f8223000a5b20390009b1002012002b420036700038118065ffee1f7d3d902b900067c91b00011d07569e00a6d49bc9f5fbd646c0019c6b77c002ffb75a7fe470bb12bef390943800330ea2d0005646434d000032000b60ff9cb3b0e33f3fe2031580326a0ae00052b830c8004d80005a8c02b9ab760bea6d2bcdf0033ce85c8006758ae4c02b511b113ea722b5ea8033cdacd000608e06cffe76b956c7dc661b20000666a233000abcd519801e09ccd27d8b9152ca0066fab35000b22a4190009c20014f1002030002b7200506000520181b34ff6e67bcfa1ae1700145bf3e000b714cf8e024b7d70d9f432691fe400375d38c0029bb6e6380406f2fea7d665be6c200675ae96000b887319805e03c2087d463fc7c10067b1352000bee42190009c20015000016a1810f39334a7c837a2aa2006a0f1fd000ec386990009c2002d20002ec1003a020098c2017f50) ?_)
      (Good.of_replay (fuel := 24) (code := 0x4035ac35393e9bdf37bf8033eca070016447494fe35663463000000000000cc4be96fb61540fa600000000000152e16ad7fe228d86abef601a3340033090240005ff90ac8004d8d000032000d118176fc3bc87c0f24d15f00131c472000ac904880009c200210180bbf0cd307d34475c1b0022c85c7000ca8dc580009c20034f0) ?_))
      (Good.split 0 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x482716de3e00000000000007a27b87fdc782ee48fdb40332ee00c848f3000145bf4138000108005a97712d28cc086a1b13d16005b2bf1a00091dfe990009b0001f42) ?_)
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x5ff51bd8d6cfc12b4e9b000cb9ef60001b58faf200136340000ca8000187f760390d17e3f8571430065593fb000b1c0ba9ff036331cafc6634842e00cae7b380017879cf2001361fc2fcaea41fabef0feac0191d4b440028da56e40026c7fdf20ebb33ef93fdca7803301933000699ce54ff89df3c0a7e2a6639f8006586ab3000b93fb790009b10014e2ff1141d9c0fc5772253200cb07984001a925b13fd3217ca59f9ae2445d40193f4f58002de340a40026c6ff898ecf497e2abbd7fd006585f16000ca702790009b1000b620021c00059b1a000065fa9e98edd9fc63ea3550018ec3c280027e06067fa20b899fbf3a3b32a08032757f380058bdc4c8004d97ea007a81b0000000000008b4b317000731ff29d9c2c6fc3d40b98a00cb40b7800186eb213fd8dabbcddf94d12467c0194be28c002b7443240026c7fe12070083ef71c9a0f8033067850006ab7cc48004d97e3d152b6e7f87f40d200062f192a0009e4f519ff0d4b6332fc5ba9e7ec00cafe75800152d8353fead07aeb1f81b37ce74019754c10002d2238e40026c800538be976eef1cc04ef171ba0030a50930004dd4dbcff75243f177e4072c237006557465000ac083c90009b20014e0003671005802007711) ?_)
      (Good.of_replay (fuel := 24) (code := 0xf8b5a5724f02e9e1310000c05a1c000133c3613fd296414b1f9b75b16640193e2130002ce17f640026cbb9a59d2d0c340a4a8fa002da262a0004903d148004d8ff23a8cc7f7e96bc1d8f0064a62e9000c9c0e59febab1e45afcb369df4c00ca442f4001bfdcd32001365fbff109575faf23ecfa0019171a28002e3316240026c4008043fba5867783f2076b6658032ab20a0005c585fcff837296227e313c9554006577df7000cd2a499fed00b3a88fc9cc3768c00ca739680017586f320013620029c1fceaea06e5f9f975d76801935ba60002a91ece40026c7fd201d6433f07449fc50032e1f5280073674b4ff7137281d7e449e9f0500654e695000b34e1c9fed846227cfc9406bc2800ca85ff60016ccf793fe24ac59adf8ac9800e80196142c40030a1f1640026c800538000804400ad0bfcbf9ddf8bf0db345730032d3b900007b0df74d000032feacf4f0eefcc1fa5c7e00ca25f1e0019b8b853fe13094e21f8bf5d61300195eb8a80038afcae40026c800538400870001ed0bdeef01f5bc0f946872e802fca1e10004c7696cfeee72958b7ecec63f55006439a95000a540049fd7769e19efe07fe259c00c7adae0001599e233fd51c1f311f98c99676001943a04000302c3d240026cbf4460c8223f9c9e3e070031bbe3e8005254ee48004d88010080015a1001b38f2bb9292d78ab7717c8c005874aba0008d877990009b1) ?_)))
      (Good.of_replay (fuel := 24) (code := 0x1fb72ac65fdfb85c92b3c01905a288002c88e9a7f9614a626000000000000437b60bfea7e791277f18b6412c0063b16b1000a513419fef77a2f68fc72df393800cacc7ec001865f832001365f94b185f8c0000000000023a547dc001cc400764800990380000600003a3fea69eea09f8220fae140197456c40042cd5e268000197fb30d52197dfe7a82bc0065e7edb000ff68c29fec9893bc2fca3ab8d1600ca6515a0015327913fe63511305f869dcca0c0196a60340031dbdea40026c80053868000190010e07ddbd6f2dda192464b788016dc18e00024935b27fa6a71fda3f355a79eb00327f78580057c80dc8004d97f9c384f6f7e16d9b81b0065b17a1000ccd2ca9ff2eeb12e6fc37da1c9000cb4c9440017c80dd3fd41f5bcfdf99d56291c0194177f0002a752f640026c4005382ffed04e19a9f7f589437c0197a99c8003085ece40026c0002d4400340800ba480113c0011a4401dacb000021) ?_)))))
      (Good.of_replay (fuel := 24) (code := 0x3ffffc339980000000000afcd770b7fffffd40700000000004db72ff06ffffffbccc0000000000aa03b264c000e65fffffe9ba00000000000f5aa4f818001cc7fffff6b430000000000148ba0c1b0003988010a17fff86ed5c000000000008bb58346000731ff7a318e2200000000000351b98cdfffe7fb96c000000000025ba3f25bfffe802af000000000005f1b43bb0003990007f1000c48c00c07671b3ec903008e80337532e002dfa5644ffcd9b3f8c7de2117e32006628fe0001a4be099ff22a21d34fc44f1505a00cb2fe08001d4409d3fdf14e8c95f8e33e29f801959e594003531c467f61d810a1bf7dd1b8748031f30cc0005473f4c8004d8ffaff4b6067e01c9577a0065e077300118a74090009b2002010002b41a0000657fcd2dad413f0c6b22958032d68bc800893036cff5a0f4c857e5d3157b700651ad7c000c257c59ff033bf7cefc665e3ee000cae759a001bb0d6320013640029c37fb4d8ffa9bf264d801280329ec428007c55c9cffd1308ea77dde3aadf7006631ebb001102e6790009b20014e1001690bfebd2f3201f809f71c5401977b8380044f921e40026c6800018000689002358fe0d3969de000000000000c32fbe6000732005110008ab1feafc6276600000000000266abaec000e65ff777e173c0000000000085965998001ccbffc415350000000000001bca1f9b7ffd426677000000000004dc1c3e6fffec22e9400000000000ff32d36dfffc21a5d800000000001b83e759bfff9a7bf6800000000003acb5ec30003997ffe297fc90000000000058d886360007300018910021420029f20032a200db71) ?_))
      (Good.of_replay (fuel := 24) (code := 0x8002a2eaa97da91d752c0066b0faf064bb5a819ffffef7d7600000000002ac010f2c000e65fffffbdf580000000000ab0043cd8001ccb00002180000855d47ff442893b0d6e9450f00300aeb5880057cbc7d7da60b7a3e0066b889003dc6949c9fffffa18e800000000003c3bc5c0c000e640024e3000c1ccbdcfb4add28ce00cd7417a01560087f30008fb3506fb4e3c899200cd6bc8401339a7db2001383fff0f007200000000000117bb4c98001ccbfffc3aaba8000000000045eed32b0003997ffff0ea030000000000117bb4cc6000732002f11004e40c000087fffe5e2d8800000000005c743bb37ff16638dc000000000002c724426fffff4907a000000000030512e12c000e64001fc3000c1ccbdcfb4add28ce00cd7417a020e5072930009d5f296fb4d50f30600cd6e0c600d9da09b3ffe8e3008800000000000f2743d58001cc80049c7fff735cf10000000000034bd16f30003997fffcb570400000000000b8668f66ffffdbd466000000000020ea5e1ac000e64001fc4006f83000c1ccbdcfb4add28ce00cd7417a008bdda6b37f6b4566a6bf73efeacd003205482000569eb4cfff3a709677db93cd327006689b1e00126fc5a90009b2a000064002d22003081fe439393e8000000000005911d1d8001ccbff8be27f4800000000001644747b0003997ffe2d08cb000000000005911d1f6fffeeb2162000000000010b35760dffff64fabc0000000000330fa17dbffff51a1520000000000137be5f0dfffee47440000000000029c05a718001cc8003f800046040068c8008b8800ae480187c402d503000021) ?_))))
    all_goals decide +kernel
  · refine useFast 448 200 row2 true false center2 shell2 (by decide +kernel) (by decide +kernel) ?_
    refine (Good.split 1 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x136c656de1347ba34906b002b0193800046c7b34f62cde2f97877cc23986005a8a12c0009323449f1a9fd6cb709e04b91c600b91b260001316e453e081be7d4e167b4b787c016fe4f6400258d54640026c400538ba9064c68dc43d255215002ced44600047e20748004d876b026198986ffe17ffb005ae51b000093c59290009b1f26ea5975f09211a152600b9c50300013c95ff3e90bcc4cf20e2a38fa2c01776ac600028f7b7640026cbc70289bfe4272941f79002e4b9950004d045048004d87811e7753b85acd5c353005bedb3d00099340c9eec2ca0b350cacf7dd6800b6cbdc80012d87112001363d928358cf61d8428dc98016a7805800252187640026c3c48a0f068c298e750ba002e2a6848004f5143c8004d9773e4df5718678184ec0005b4bdb100094effb90009b0003671005802ebced16e5d0f7d44cd7400b4b69e00012124312001361d1cff76cf62472de3a4c0165c00b00023c667a7b4265b217439496627a002d635300004a320dcf7af5d3afb860baa7716005ba0eef00099ae9890009b2ea6528d6d110d30c239600b3cb9180011fac1d3d6f55a32561f99e219940168fdbb000253f77e40026c8005387abc9d71a2c4136e21c9002d097fe000480f3348004d8001b39691367a3a09372ed84ae005454b1000086ede890009b0004cd1f478c131b507220b9c8400bba88aa0015e0d313e45754e1be12c4991908017314eb0002a5fdf640026c7d9d7cd300414a97f3f4002f6d8440005d1729c8004d977b7359ce58604209264005ba6f4200099f3819f3c3ed864107d3a1ff3000bafb56000146a9d53e1ca3e4c9e153e0aba100170ee2a00027788ce40026c4005388008043c1c4aa65ac2c3c35e64802e064520005221c94f6fab6e47d86b8bb2718005b1a6fe0009f4d8290009b1ed0c0e845b0e5000354000b58f05000133b7c92001361e2cd655a0e14431fd1140171c4d58002bb623640026cbb00dec14143d2d6accd802d367698004c5cf5c8004d8001b38803cc9733e3b19c58a3e10338a0058bc72a0008dfa5190009b0e580adb4d115660b29ac00b0ee8040012117453adf6be9b0e4535b6464c0154cc4200022146d240026c7b86e479e2b937cf05360007e4cf1000788b6080009a0eb5b83c7250fea6c724e00b46a62c0013530db3d14a87f2c224eff3aa9801656ffac002587f7e40026c7be87913bac2f5b1037d802ddd68100052529bc8004d974b98d0c6288db6c39f900599a4f000099bcb690009b0e796429061137576cd3800b218d3a00136dbb13c6a3f1057e2ed53f5868015f92b400025c996e40026c779b2f7e28c6f97394d3802b5d0a5000486afdc8004d8001008ed6d064ccb8f90f37c720055f61c40008f33e990009b0005802ee1b91e78ae4df3c14d8001ed05ac001e22d82000268002128407d74a5b5b72fa249f49fc2f6d00508d8b000080e2789e0b9d27d8119cc7a6f6400ae8356000126245f2001365dc3723cf15c9be7829b0003f6c4e8003c45b040004d0770dc8f3c5726f9e0a6c000f448ca000f116c11b2fefe1b6640b38c93900156bff840022ddc327b86e479e2b937cf05360007f759e000788b608d265653f9126ae7fb7f400a8bee3c0010fd4a9398186dcc765886b7ede4014d5d5f800218cc1e40026c70527e5fc54d64f1dc368028e9bc90004175fac8004d8001009001598dce04841799e00d9b7f20050e67760008170bf90009b00041928000060009cc300000c001c64a4c2abdbe0473463cf187e00a40387c001090abd3656496a6aa83ecccdb8401407445000205174240026c7b86e479e2b937cf05360007ac0fb000788b6080009a0002002800006126fdbb8c5b5532c0581c8026fc9c18003f14bd4fd9a81c2436d3f6a306e009781248000f65cab200134300000c0005a0a000018000cf0801f61400003000422100b6e102b962) ?_)
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.split 2 ?_
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x7c6392ab8e816c1d2639006038250000afad049f753f962f5044cfb0ac600beaf3e200140f8273f0dcac541e0663750188018001a0800298d9ee40026c8005383da4205686c143fd0deb002f74cb200051ad374fc6c47e33881635383600060433c0000a967b190009b2f404f7034d0793d5a5e200bb38e4800135040d3ec5e7daa5a0ae149c7e8017ad2e3000280503640026c800538000ad07e9c490a67c049fdf3af8030abffe8005e0fa44fc1413926f81bc288a8d005fd54a4000b5823790009b10014e2f5ebc02aa505b39ef06a00bd2175c0013a3f4b3e11ce9f41a15e58c69980170614b40025c807640026c7df8a1fd84c0ef8dfb9f802fd5a62800512da9cfccd7c8f7f8100f4d7da0060c2ca0000a7970190009b2f6b8ae647f04e7f393e800bdff8fc0013bc4d92001361ed0d24c58e0a33ad88dc017b908740028536c67cb65be860422e3f4f74802e88fa58004be17dc8004d8000a70801b390026687a56e41d3a8376ec28bb005dee4a50009d9e9d9f3ee381ee707aa28039200bb2345800135c3012001363eb48bfc89a0bf4aef5380179ad1000028e071e40026cbcc826f28bc21cdf0092002e991008004d27d048004d879984a34608431eff104005d3967d00098391b9f0f9b45bd30a8b1c731200b887f7c0012b493d2001363e759ca988a0fd469cbc80175cb75c00277cf5a7cc24c2bd4c2229752a8802e93bee0004da5dcc8004d8800a71772dd0035f8687e0f8b8005b3fb3600094e1d890009b0003671f6ed3b8f6d04b3924ae200be3a4540015e90373eb5f55c8220bde51c3bc0179c49cc0029498b640026c3d429b929b41a4a04c2d802f0e3b100054b4a64f9e16d7c0783ea5792d2005d7d29f0009f6df690009b00014e1002b42ed7a118faf0de731ce0600b5dc78400122fa5b3e745c69dde0fe80631440175b8bf00026d8fce7ba8a273844332f79c15002dacf4b8004ae92a48004d8800a710010080058c0df9d151d7db01cabb2d1a00c1cf7de001641cbb3f1604c2f9e05ded8c0f80180a653c0028a7d7e7e514ae5404096379688803044cf980053ae29c8004d9000a707c65920d6f816a192c2200603aaf1000ab7b459f6b45180bd04ec4c195200bdfab8800141f42d20013600029c3f688a5a33e009f794e580187d51c8002f216e27e4037cbaf40a77c52cd80302e8df0005ad46cc8004d8800a710026687ca48035a1812a7eb6fe00608c250000bb0e6f9f601896a39059e03476200bd3892c00169bd85200136340000cbd81cd57ea416618b04c002f4fa7000052a55d4f9986f3be08431cbbe86005d3989a0009af86d90009b0f34d7382e50847a4e1c800ba8d3fa0013eea372001363ee8922ed8608b8c26a5c017d3b070002bcc6027d4821c8ae419f2c648e002f13ce1800548bf0c8004d8800a71001b38002740804f417659049c598752d1048e005aa84b0000948d8a9f6d38f2c1504cd2b436600be1d7f00013a13fd3f3261f3c620413e120b80182f5d4c0029619ca7e48e33337409eb8b67b003039cd280051219b48004d8fb34d94e6d829b479dae005ed45940009a965c90009b0002012f55eea6f05063f0effac00bc8ec1c0012db1373ed3fb1dc4e0a015d653c017bc82600027c64f640026c8005387ab0c4afbe441e9d9cb2002d01de70004802fdc8004d878bf986f6f8504e85c29005c7b7e4000990d0d90009b1005802006330) ?_)
      (Good.of_replay (fuel := 24) (code := (((0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017fa4c3a0b7bf375a6d4400327b5f18005cb5a54fe19e980ff7fac6647130062b5cc2000aac6a99fcf666754afe8ebc8dee00c6be4b800160311b20013640029c1f801d7f455ff1ae20618018a2dff0002c67c : ℕ) <<< 16384) +   0x6a7ea76ecd8c403e9b2a7d8030bc29280051a5de4fdb02c690f8019784aa100620afbe000a875e390009b20014e0002011b7f22ec27103fbf6e0d700031805b3800596517c8004d80005b08006890028187ddfa5fcc07fe89728c6006256198000bd77d09fc66c6513eff2404941c00c5c1dfe0016cb4033f21a04da3a05235a2e5c018193d400029b6a3a7ee41b315840005e76e18031185ae800565f89c8004d9000a70001008d000032f9ebd3ac3301afc9643600c1f3fa40014996b53f5a9a3885601842702f8018683920002a956ae40026cbe31f9d5c1c0b5dda41a80301c5020004e27ffcfcb5c3097081190325a80060a3001000a1542690009b20014e0f827cc28e30378ac82ba00bfaa25c0013c43633f210fda8ba052c7a1f980181882400028e0f6240026cbd9dc62470c14a4f0702002f6dd460004d5428c8004d8001008fe202fb0e27fa5e7720f0062c058b000b56a4d9fa79439a77011fad066400c2bbb500014cb09b3f7090c6672001b7409d401889d414002ad71d240026c8005383e98acc203c04dad31378030a6d050005724134fc233c63a181aceb4d1e005fe7d150009f881b9f9784218e902251e50aa00c156fa400148cfcb20013640029c0004022008344011fe0017cc36feafe283e47f105e04420063c06cb000c07ef09bf567ada2f601c7a4cf1001862211c002b89de240026c0002d87fbaa3d8c73f20268ba60032abcb400065c9c948004d90010e00011b88012917d9a04e89780303aeb220061e8c20000a261ea9fc2c96b9a0ff6049883a00c55f7940014e4b0b3f767d960fdffb9cf61a4018933e300028d614e40026c400538be9d291cb940491939ad0030ad42a8004f491848004d87cf435892e80d9a0562e0060f7a280009fac5f9f5de421f7505c0ff6daa00bd133400012e852120013600029c3fa17ad6701fcf0c76160018dca6a0002afa47e7f139b415cbfcf502e408031661c08005404f7c8004d8fe99ce2c9a7f277169f4006397259000b0acb990009b2fc12dc2802ff7ae66fdc00c534a1a001458f033f974818fc9fd9aaf797c018ca5bf80029bf34a40026cbeea61a36e3ff9e7d02e80312254100051926a48004d88010087dc55cb63c8003ac221400622c345000a44c639fa512ce6db014894cee400c28235a001415df92001363f8d74062d9fe3df9bf80018b9459c002a3b19a7ed5c84355400f1a8d44003101e92000529ee648004d8800a717d1c6c712680b0b0ec0600612fd500009f6e5290009b0003671007992f943cb4073025a42ffb800c1116ec0013b593d3e96a70c0520dcd096c640177c7da8002593fc640026c4005383ca1480dc74242cd064c002e763500004c592acfccb32b94e81034733eb0060bfb420009d30529fa3a538341015fdffbd000c261c1c001435c9f2001365ee474011ce08fa942e98017cefa88002617f7640026c3d6ba91272c17c0b3bc4002f384f10004d73abc8004d88015a174cdb22d6388c87d859f0059a6b400008f712090009b00041a1bfb3a278205fbc11215b0018fec0cc002bd9dce7f34f94fc03facaac24c0031a017080053a51fcfe9a5fb7757f26d96c6c006398334000ab6fab90009b20014e1002010fe9aff2630fcd5016e2e00c9feb7e0018776472001365fb4e4d4a25fbabf1c7d0019013258002c8b1b67f1a0df9c43fc8a1581a80317115f800572db648004d8fdd751b10d7ff12d4075006248bdb000a384339fc8e0109ccfefb512cb800c6057060014f34292001365f6e7dc1c5e003d9a46240188691a00028f94ae40026c4008042feb3311fdc7f0ce860fa0063c6ac3000afc5d69fc44e88c2aff471c6ed200c58857e0014fd7b53f9c5d8bd09fd460c687c018d36760002afca2640026c80053840080400087080166c7f3184b044bfb0432e1d803199f23800527d56cfdeb9b6e097fdc41337f0062696ac000a1204990009b1f9b520cb9d01e75dc09e00c1a900800135db352001361fb26e9f725fbd53cf224018fc6df0002a286d27f7a8a5225bf63e69dfd00322374000056245dc8004d97e6ca46cbb7f56878f6e006344fd2000a4b9849fd759691e2fe09e75aa000c7aa33e00150a57f20013640029c3f8dd1bb0adfe37e6e934018b9e630002847c5a40026c000d9cbe8d6ad8eac05927b48a003096caf0004eb3b74fe0bd059f77fbafc312f00629e452000a0f32c9fc9d6300ecfeeb57b1b800c62035800148fdd72001365f703882a2a002121781c01889490c002832eea40026c7e1af125b040cd141b7e802fff6840004ccbda48004d80015a1001b388047f87dcb81a0fd7ffd58a2b7006235edb000aaaa489fad02ba5c100c6d5c1c000c33ae1c0014e2f472001363f44e2b4a3202e6f5557c01848d358002813e0a40026c3f225b204c3fc00499f600317f5fe80059d320cfdd66e9f9b7ff217420b00624752b000a447549fc2e39880eff5e98237200c562362001507e4f2001365f624957faa01062d318801873c1e400283041e7edcec0ea64007c32f2300310d0b080052552848004d9000a708015a0001b397cef01ed3380deea16e80060f0771000a3a22f9f8a5b1506f02f9f71bb600c045fb40014091632001363f0a0a891d6069fd916bc017fb77e800265f26640026c3ee680fae23ffde669eb00311c27c800562e834fd4e577745807dbf6d5c0061778e8000a8e40290009b1fa2145ca2b01796604ea00c23e6f400142656d3f1b5e4bf8605887d5a84018113078002775c7a40026c400538000ad08013347e277841b340c075d51180300f09f0004e9be04fa69d5c82f836441af44005e010fa00096681990009b10014e000bcb101d7c202ef70)) ?_))
      (Good.of_replay (fuel := 24) (code := 0x79aeed16ea841bccd31c005d4e2ac0009549de9f80f8f9a79039105712400bf8cbda001388d3d3f507187666022a599e240185952580028d0d7a7e3fa59156c0a810131500302dd138004e437948004d8000a717bad2872dd822351eb42005f5b47c0009c5d5390009b1f4854842930715b7df6a00bbb4c880012c54752001360006ce5dd9be094761944905784016da866800257bfba40026c7776fe6dd6c71a571777002b4cf830004547f3c8004d87dc5d8add880032c847800622cf82000aa401e9fe694dbbc4fd0993e5a000c993f200016279bf2001365f4a96c274e0289f35ab801850e8100028bd5a67ef0118a5cbff40b15ac00312b71600054b1f048004d9000a707cdc1c3e1880f21cf1760060d69ab000a325e09fb099389bb008c069f5600c390dce00153dcdd2001365f0d1e523a6066e4e5aac017ff44500026fbfba7e68b498d8c07e7cb5ef0030640b800051172cc8004d9000a700015a0fc4636d81a8189b666990060132480009c0a689fa90774c750107fac63e00c2dd51000143d52b2001365f33572032204045579cc01830a7b00026b43fa40026c3d70de38dd4176e2c082802f3dc1d0004d66fc48004d88015a07e9abda6997f26775313006398e16000bf365f9fcf09bf0defe94c528fa00c6b3d740016eff133f5fd09cf16012eb8ef4c0187005a0002a1b3127f3bba4878bfa5a287940031ac31e000575597c8004d9000a70001008fdcf0d81987ff9b1963000623b8f6000a7cac29fc5ac22f2eff3079528000c5ad60e0015b55df2001365f442b4e03202f2a1fb7801847d188002808b8a7ef0e813523ff32dda2880312ccac80052ba634fd3928e077809361fb0d006158d8f000a1bac790009b10014e2002010f94d91cae902505d83d200c11e4fc0014104813f5bb3e3882017220dee401869dc4c00298da2640026cbe249b5e0040c35860c680300b72b0004f10cb48004d8001008802c000042617bdf694a4081f1031fd1005f960d80009c86949f906bf608702980144be00c0c1cf4001463a732001365ee64792a7208dd6445d8017d110300026dd3da40026c3d2fb78d16c1b740de6a802efb5e40004b2bca4fb55775e6b827ad28ba7005ef82970009cbe7790009b2f33687090b085e0f63dc00ba783ec0012a59ff2001360004023e3969f683a137fe51c6801726eff000250b19a40026c3ea1bf9dbb404469f1218030b3e43800582542cfc81e76854814d7ce3d700605f014000a185719fa4b02ffc5014eddc9d600c2796ec0014f2bdb20013640029c1f08659b27606ba4e84b4017f972f00028c95667e65ace3c040818fca6d00305ff4600054c61e48004d97bc038c53f82103ff22a005f716690009b11849f827366ae5037942fb4e00bfa96f800141ec1320013640029c0005683f0df0f9ea206610da40c01800496c0027d04227d7a4f6acf416d870100802f47b380004ba5ec48004d87983a630fa84461b2c4f005d26a2600098bf8990009b1002010006e6200bcb1f1ac087c9509de4fef3200b91ce1c001282e373f1bde72a7a058067741401811d4440027679427d3640235d41b0d0746c802f01db80004b362c48004d8800a71746a8622858925984a3c00596a5000008f108090009b0ea266274f3110e3244e400b3a3f300011f6cb92001362006ce0040245ba6e6bd5da39fdb79d840159d79100022958ea7c5d8eeddcc284a014cd002e3bdd00004b643f4fb229fafc882ad6506a8005ec09370009d019f9f76cdb27e3043419140800becc0540014675832001365e947d4a7f20def1fd5680177a5b500026b06ae40026c3cb74c4fb9422d54b07e002e89d240004b9ff3cfad13a5c2682fe1ee0c7005e6a4450009d4d2b9f4c77d628f06d484964000bbf605200134f29720013620029c5e5c4e00f8a11606852bc01745800000253c00240026c000ad0401334bbdd0da06dc300abe51d002dd497200049542548004d870d0aab04a8c7c3281160057793360008bf51f9f253ce5841093b3ccbac00b9ad75c0012f76e73de5f6a27e61888fbf024016e3bf0000249f98240026c400538b51fd2c787c934650e0a802a5effe00043cb3348004d80015a0e232c47c429973bd102b00523ce540008394a290009b0009b2200a651) ?_))
      (Good.split 2 ?_
      (Good.of_replay (fuel := 24) (code := 0x206e5e9ecd9ef50826038004ea808400301158a208c1835941ece5f76f2800421562c002daeeee2022b5daa65f45589788001a0ebc20003b438424002704005402064565a771efc516f9280057b00d4002b7475a000270a06627d7181efa3f030600040f4f40002b69e8e2ff6c9329227e498c5808006543fb0000cabf559a0000640016c0001a2303ce97ca6cf71d67f2f400246e71200161596d0001385014063fc40f9fc0831e2001abaa6a0014e65c11fe4fe4e15df87e90032401967889c0030435d268000190005b0dff2ec550b8fc38025b7200cb4c3bc0016082653fca3912221fa44d895a00192c4914002a0095e7fafa97de1bf2bce21308032933b300055ba92c8004d9000a708010085ffc887838cfb938a2a6400ccc423a0016e864520013600016c5fd219e5085f9bf9597700193d13d8002bcd3367f6c37dd79bf72f18d45803207214000535d87cff0f76ff967eac07cb4400647c608000aaac1d90009b20014e1fd884c25b8fdf64fc83a00c7cdf7a00146e6193fc2bc0fdddfac3320f8c0191cc7380029b602240026cbf4377e909bf9d911c4d8031ba3ac0005133c548004d88010087fa4a552b87e0ddcbfe40065c56a7000b736b79fe7ca955c8fcf51c7bb600c9bd3c6001547a093fe13efc041f8be6829340195ed9c4002b6880240026cbf8d9764083f4fd6c3c180324a45080052df85cff252d2fe37e952231240064a95ab000a9168c90009b20014e1002b4000367200799100a9b081a49bf2e47bdb53a952000eb6504000ae1186880e1975c457cb60f9951006961ba0000d19bf99b7fcb0489fe3f0eb8bfb58032d17a400057e2c748004d88005b0402a1581a03ea879879d8033ca0c8000639d4548004e1000c288011c80017697f5d5431207e59b9fa470065220d2000b7c77d9fde802b2fefd91dd5f7600c88981e00154c4cb3fe2253b5cdf8af17600001960ec1c002bb6c7e40026cbf40f69afdbfa02dc8390031b5ab200053140ccfef094fbcc7ecc87f7cf00643dea3000aa8f6090009b20014e1002b40fcf6edcc68fe8e2f87ba00c6bf40200154823f3f8cbd383b1fe49d2830c018b80cdc00298fe0240026c7f5d21a16cbf82c108828031ea0b80005794fec8004d97e36cbd66d7f8e79603b0062e6c5c000a214f49fce9f817cafe9bafcee600c6a7e240014cd65f2001365f7dfcea78dff3e0b24340189f61f800289b2d240026c4008040010687fbe38e03b3f1c57c28c8032b3ed780060f3aa4ff61a53a1d7e5525eb7f00652b9af000b8fbb79fdcf8f8654fdab8f188000c858da40015e2f4b3f9fdeb6aa9fd0ba1e740018d9b9500029ac9267f62382c6b3f7d6d0ae40031f3c53000557bef48004d9000a708010080015a0801b397e6115fcfa7f628dcc100063306fa000a26ceb9fda1ae7886fddbb5338600c7fef300014c9ceb2001365f899cb3c01fe7dac63cc018b2bb2800288670e40026c7e8f02c3a640578801888030990c00004f10bfc8004d87f279ef7767e928d9ba70064ae79a000aa2fff9fe86ac882cfcea84d71600c9d2be40015c23132001365fb3a9415e5fbc0a04128018fecdf000297b09e7f7b4135313f63264df0803224e2800054df4548004d9000a70fec256a1cb7efd0d56480063e3831000a4b6319fc6c90dac6ff1e034e9600c5cbc9200140fdbb20013620029c0008345f2b20dc8fe0489869d0401825ae7800278305a7f0bf450fabfd73c8b8c00315938380050e7d74fea70627ce7f19a1e1ee0063afc4c000a5934790009b2fc3df04576ff4e5415d800c57c97c001431bc72001363f60a6bb40201210115c801871488800271ba7640026c000ad0800d9c4029942ff57afa2da7e5fb57f880065159f9000c2cd729a0000640016c37fa9807f1a3f3255df58003285ae800058b1a948004d8ff13f7da307ea748d8f7006485a1d000a8008a9fead89ecc2fcc15c75ea00ca2738c0015695c72001365fbe29d4b39fb102d523c0191384b00029be77e40026c4008042ffb9e426897df72b0c340065f880e000b1df959fe9563c6dcfcdaf15c9600c9f28ae001546ec13fdf09ffaddf8e3f7c86c01959ccb8002b5d38640026c800538400804000870bf78d970b6bf65adb8fb80322012600054ab6fcff290e7ca17e910996050064b17cf000ad1a7890009b2fd02ae233cfe81f02a0400c6d48b00014a86113fb17ab8a81fbe5361094018fa9860002a3e0ba40026c8005387f2a73ddfbbfb79bd1e100318d7c8000516844c8004d87fa8b112b97e098b3f2e0065cf0de000b4a1a99fe6eac7f0afd03e6d1e600c99f5ca00160c4f32001363fc2397e5e5facbca4e5c0191bbcc80029805fe7fa2e85bc53f3951820b0032775b700054993b48004d97ec20d90427efd59de6c0063e2f71000a5167390009b1002010003672006e6100c01000cea2022971031d10034221) ?_)
      (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := (((0x000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f7ec43f62bf5f749dd080322bf2f800566e4acfe834cdc197f3eecf4fb00636dd59000a7b85190009b0febde9f342fcafffeed400ca4b4cc0016989072001365f8a437c771fe72dfc280018b3d5d000291307a7e514718b3c0963b6f03803044ca98004f966fc8004d87eb6bf9ae37f092faedd0063cd695000abf4e79fc6c3eeaaaff1e58472200c5cb3cc0014c736120013600029c4005683f79fb35b21ff803710e801898dcec0028bcf027f43debcd73f9d25df768031baf6680054ccd8c8004d97d2fe4e7d7809cd68ac600614b8ae000a0de2c90009b1002010bfbb3fa23d9fb4134e7480190db144002ce76c268000190005b0ff5be7e75a7e5b3c441700651ee92000b6e5939fd74ecf916fe0a98e39600c7a8f100015531913fd217f3c01f9bfb67e100193d0fa4002c276ee40026c8005383f34cd96ae3facd842ff80319fc9180053a7824fec33ce0ab7efc1c2ae50063e53c7000adbfdc90009b2fb90fe579b0000e3f9e200c462520001436e793f9b7ca38c9fd54aef818018d1d4980029e306e40026c800538000ad04013340016d8be149360e0c0d37c14ec802ff78b40004e31ed4fddcd8a0687feb7ac93b00625198c000a3d0899fa74935ca7012476580a00c2b4f200013c3dc320013600029c5eeb7682ce6088a815d58017d70538002711c1640026c7de662be74c101d7dc08802fc00a10004c6676c8004d87e5e76a2eb7f6547fd2e00632bcc4000ab3d379fbf257897cff9c80e51800c4ff0dc00149e8bf2001361fe5368c3d5f87ad11cc0019680c04002caa79a7f3f91faabbfa1a185f88031b323d80055e4ee48004d8000a717d9b4f3312802ee7cfa30061eabcb000a37a6c9f9acd14e0101efcda05e00c19db780013a7e7f2001361f838f3362dfee1ea28fc018a8930 : ℕ) <<< 16384) +   0x8002aab74a7ec67e0f04401ecda40b0030ea6dc80051f001c8004d8000a710015a0fc99e572e281353a4a7000607e36e0009f0b3a9fc099594a6ff847d328200c52548c0014a930f2001365f5bd05c43601704e65640186a06bc0027ca39a40026c3e2e2b455c40b9b4bca50030177c48004eb8f448004d88015a0004261005e58fcd2a35c7080fbba95c40060c9c000009fedaf9f670f322df052f5907c200bdb09b00012f80f92001361f92d35f6bdfde4c58d7c018c28c6c00295468a7f681cd5673f773fe8660031ff23f000555acb48004d97d5f901197806c237cea006190d47000a06a319fcc34b698afec3f0a23c00c662dc40014a5a4d20013640029c1f727915779fffc08ea900188cd7a400286e03a7eb85e8804402d476c940030d52890004e21dac8004d8000a70fd66af40de8064d9e25500619b5d1000a0046a9f5c7181e7705d7f4587600bcfad400012e5e2120013620029c000b005e6c291eb7210687baedc01753efec002659fe640026c401e64200ef8d0eb1f5ad2401a000390d0600029526122dfdce996bccfdac9198dc00c856f340015ac1f53fc957e0b65fa53b44b9c0192a7100002ccd76640026c8005380005a46800019000cf87f6775e2937e4efa49470065388a8000c183439fdb20b20b8fdca8bcd2800c81ece60017229413f8a95943e1fe6d8ecd50018b46124002aa031e7f9c3d5e493f405f1afe8032690ea0005890c648004d9000a70001008fe768409747f4c3f9cdd006356b28000ab87d49fe20f45c5afd55ed619400c8fce8a001638c432001365f86b72b911feadaa46f8018add90c00293400a7f522d52983f8e3623af8031d5630800553b8f4fe4c55d64c7f781eda5800630bfe1000a6558690009b10014e2002010fb5e168aa9003543108c00c4127400014700153f8ab9e432dfe6b34c4e4018b49ed0002a638b240026cbe58b25ed7c08eb818d180304e98e8004e6f804fdbdd2be4e800b6e66eb006220544000a25a7f90009b20014e0002b41006330b7f82cd2a4f3f5b3575ac8032341ee0005ae2abc8004d87ec4ba681f7efa8c804f0063e8189000b5aa709fcd07411b2feb64009c600c67a3a40014fabff3f6f371abde0031af621c01887b4580028faab640026c7f41c7dfe2bf9f539bee0031b727a00056a8bfc8004d90010080015a0801c10001ce90065a0ff53f4acff7e63a98bc300650d720000b57d7e9fe3560fdbefd40656e4a00c92708a00153e0373fa1e09a659fcea255f64018dd60400029545da40026c7fe3b04e633ef45e9a2d80330cc740005759884ff0cda65db7eaec8349200647706e000aa012b90009b10014e2002b40fd4edbb73cfe326af6b800c7610e00014de1e93f89755541dfe8038e7f4018b278840028a7e4e40026c7f7ca554643f61afc44e003227ad80005614edcfe8b3ecd297f36a3c9d100637c554000a7c3bc90009b10014e2fbe5127a12ffaa34b80400c4e95ea00141c1473fa1e52ca2dfce9d91838018dd689800295f6427efc12c4a53fe7a7a3bd80313eecc0005092fb48004d8800a71001008002668ffc53486c27deb107c69006614330000c045659fe981db098fcd80e60f400c9f87560016d374f3fc07b79865fae9239ee4019183258002a869fa7f45373505bf9bbe957f0031bd6bf00052d84948004d8ffa35a91c77e0f3db11f0065c258c000aeb76b9fdf36ee9d2fd85da310a00c8a06b800154765b20013620029c4005680006ce2008345fa1cf0020dfceb4b1848018dd40200029099827eba7e2e67402b1a9ab78030d854e8004fca3948004d8feef33148c7ecdfbf0a700643b28b000a848579fd3334b2f0fe4f4f10f000c72d8b2001474b6720013620029c5f8e8a6ee41fe2bedc244018bb233800288f54a7effd6a567bfe3c3f1238031451ab0004ed4f7c8004d8800a707d5a825d8e80714ed09f0061896270009f30fa90009b1feb8068de4fcb63e7b6a00ca3e4b00016118893fb9adfa545fb5b9459540190a94d40029edbd27f9ef64a883f3d7e2a4300326edf980055e41ac8004d9000a70fee00724807eddeb8fcb00641d226000a5be4a9fe5afc5ec0fd18b47e4e00c975a60001527e852001365f825126001fef67870a8018a683040028472f27f6f625b7abf6f9f029800320d5470005247c548004d9000a708015a07e673710e57f5c2d7d9400633b504000a331ef9fdcb67e8d0fdafec391e00c850a300014e65c72001365f963a2010dfdac3a3d10018c880400028b280640026c7ef74d5fb9bfec94a7f200313724680050070848004d80015a0803cc90063f07d6ad47e7e80609b96d60061a18470009e77e49fc1def445eff6f729c5c00c54705e001470fa12001365f232cc425a050a4d6c800181b3fb800273e0d640026c3db86ccc9fc12fc49a64002f8b54a8004dc343c8004d8fe962c69827f2b3c380d0063906db000a897bb9fc64d3b032ff26098c9200c5be8bc00148e06b2001363fd03aad2c1f9df47ba9c019390aa8002b69e9a7f4fe1b933bf909c20a18031d11b100054b62f48004d8800a717de64d4ca27fe1ba7281006260d3c000a170ef9fd1f826532fe63deb16800c7093500014bd3553f88151066dfe97065494018b0259400287034e40026c4005388008043edb33f98fc00987d62200310a5a50005037b2cfe4b0054627f7981851e006309ab6000a558429fbe8456070ffa6e7418a00c4ee96600142d2f920013620029c5f38a83a7f603adf8ed9c01837df7800276fae640026c000ad0401e64bd52c00f874194af7b83802f1e9860004b64274fcf224996280dbba1dad0060f4c8c0009e8b6290009b20014e000bcb1024f700342e2)) ?_)
      (Good.of_replay (fuel := 24) (code := 0x406355838c3e69e10420800792ffc80054016b45ff34ba7b5afc31a8841400cb5a3800017ca3e520013637f66b4aae13f78b980f70031fc6a6000561a194ff794b792d7e3c08bae4006560b07000b311fd90009b20014e1001690805b968e897d48e31d890067a9ff5000d992f090009c2002eb18149fd7fc87c41d4a21e006b06449000d712879bfcbb583115fa2bbc1dbc0192f6a28002d8c4a240026c68000190006887f1d650feb7e9d583e11006499214000b384b79fd159cecfcfe6e31f3cc00c6f70f400152a1b33f8e7f6005dfe2ca54908018bb103800293ff5640026c0005386ff60339c8d7e56ae006000652867b000b473539fd701535c4fe0faa8c1c00c79fbb800153d5953fd737e4da9f968d690e40194842e8002bb570240026c800538000804400870bf279505f03fba975090803188769800536170cfeee3e2f8a7ecefd5081006439410000ab2c2190009b2fbe6a30048ffa89736ac00c4ebebc00147a3f73f9f8407ba1fd118a246c018d914f40029e3d8e7f1c185c12bfc683a03a00317494e00051356e48004d8800a710010087d4fffff13807c0d877f006179fa7000a10e8490009b1feab65a30efcc3a18ba000ca2286400167fd433fee98cdc6df7da8cba240197e6d84002bc28d27f51b93d40bf8eaf73ce8031d48a3000530c484fef0d84f6e7ecc41330a00643e708000a9c64390009b20014e1002010fcb7b9ee0efecff84b9400c64e6aa0014aa6673fcdd5ca221fa07c9ca8c01933ec10002a65f8a7f3f1e80cc3fa219e0b80031b2529000525a9048004d8800a717e3553abca7f8fff766f0062e4416000a11b509fd39be7664fe487b011c00c739ab800149736f2001365f59e1621a6018ffa45040186726b40027f86a640026c400804001068401b98802c60003d94404408204da7ec231f15e1f21680045a0034002aad64e204b4c0ae29f18850b9d8003bed024002a9d5e22c06980d8973e6314a62d8006b052980054242a40004e14001d323d1bed40314be003359d4c00062d1d0cdfe483fd11afd2c7cd05200c94e4f00015a36a72001363fb9d680a39fb58eb51480190ae4fc002a1607e7fac85925fbf2f22919500328c4da80055fb43c8004d97e61a5d8e77f61f82b890063316e6000a371299fddb0f4950fd9f7a4b3c00c86fab80014e015120013640029c20056816ff6004bcbc7e56dfb8ae006527ffe000ae1fa890009b1000b60000d120046b10051f0005ee1006a20007562) ?_))))
      (Good.of_replay (fuel := 24) (code := 0x358328b2f0c8dbfadb25002a8336a800469a4b4f252f591df8b185ac3c500583cc140008d2e029f1335265bf0a5356fc6200b8b7904001278c1b3e00cdf569216ebf3b010016f886600024c0d727da146e2cd4146d2eecb802f71aa20004d2bc2cf4e0b923c488b69959250059b27880008f83f490009b10014e0002012cd371a71f92b3de0fbd400a70b5fc0010b45672001362006ce100000c4010d4a000018f9be1ff33d840cecf9fd005d5c362000997ec39fcbab76598feccdc669a00c653b12001422f9b3fd2abbadf5f9b5ef4ba00193e4fc0002a87f467f6cab0011bf7278c0a480320802300052608948004d8fe6d5a37e07f55ca52e2006346420000a87c3090009b0002012fadc57ed9700ba5f74c600c34cfae0013f42892001363f7b6ddaf2dff684fbcb00189b35d80029ce10a40026c3d1913ae1741cd8a258e002ee52850004b0840c8004d88026697b71727d91825ef0c264005f1754c0009c74789f7d3adc12103cd1d7a0000bf44e020013cfdc33f122dd0566061cc4cb6c0180591700027681067e6e6801634078b3330c00306bc7b00050747ecfb92042163823e71014f005f3c2580009b426990009b10014e2002010f421420ed907780dfd5600bb53ed80012bb97d2001362006ce1f4eae82136024721eae001856c6bc0029796527eaf74435dc0366771cc8030c7eea000534015cfe53ca8c807f705ffdd5006319051000a431b99f9d95ce57901c28eb00200c1da8840013cf98f2001363f6e8e19556003c8d4cd401886ab3c0029de9d640026c8008043e1fd23bc9c0c82a7c960030057860004e1ac448004d8801b380020d1771a92d582869a480666005b3199c00091e8f690009b1008ff0cbfd7c2e4f2c503b012c00a6aa2ac0010aa9df2001363ff366f9b59f788432bf40198a3fe8002f0bf6e7f82fa53d53f5b05e9010032347ab000542dad4feab3f606a7f153784920063b7b14000a3518c90009b1fcca487624febcab970a00c66f4160014bda6f2001361fe4dcfb9d9f880c81880019673ad0002c455c640026c800ad07f8d7f60553f4ff0177080324a1340005b345448004d840258fb9b4bead625e1e0033bcd96000671ff2c8004e17e4eec4b347f756ec6c70063108160009e80cf9fdb729e8d6fdc52c62c400c828d260014de23b3f90ec9ffd9fe045b4e84018bf3f8400288cb7a40026c7f3e6c2b093fa2d3bb4a0031b10fa80051e2c348004d80010097c7e552bcf815118a96e00605a6530009da88c90009b1f98281430b021abaf52600c164af000141f3472001361fdad16c329f92bb9abe80195043ec002bd85ae68000197e977722b57f29e2ecef006392d0e000a5d2e69fe2da301cafd488f57a600c91704e0015bfa7f20013640029c3fb8f1719b5fb67f44bc0019092080002bcab867f041c4ccbbfdf59977000314c28100052ab33c8004d8800a70001c11003da0fe819895837f40b3c91b00636abc8000b220449fcbbee8794fecb98e07600c655d680015ead633f68773f5be00a0b348e40187d34540028fc78a7e86f7e170c05fb966fd80308db6e0004fb0f74fddf3816407fe9087abc00625568c000a310419fa37b510a701628b39b000c25e0d40013b6ed920013620029c4004020005682006ce1fe7d9fec6df84dcf46480196e3fb8002f9c4166fee7a5b8497ed5eb4e4600642c29c000ad11859fbf8826288ff96220d9e00c5092ac0014ddcb93f9fb994165fd0e0d3008018d975fc002ab31de40026c800538000804400870000b3cbde0aab2e4c107918afc802fb95940004e407d4fe3780e0677f8dbd9fa90062e7fc2000a802d99f7364fa867046aa01d4a00be8d2ac0013c5cbf2001363f4fc8dffc602351d4280018585e580028966867dd3154a3bc11527a4e1802fa99c30004c4293c8004d8800a700015a1001b388054007995a6349b843484b72a005d36fee0009524cb9fb85556ea7000ce4bae800c44fe740013a19733f992e1b395fd7b17cd80018cdb85000293d29e7e9a88d556c04bc766b68030a97b60005038b0c8004d8000a717becb61acb81e3ad6672005fa5dc40009ca35490009b1f6e2ae5d0304be17fa5c00be2e6c4001389b9f2001360006ce5e5d8caefda114cf6f5e0017469ee000253dcb240026c79a1d60281451c800695802c5fbe20004a92e3c8004d8002c0080e65169c483e5e992d61779ad0054923a200087505d90009b102cdf2) ?_)))
      (Good.of_replay (fuel := 24) (code := (((0x000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff8d8800000000008e5b2968dffffff4b74000000000134298a318001ccbfffffc3ca00000000001bc60831b7fffffa3e700000000003cbdc67d6000732000fe1fffffc99b0000000000048653036dfffffb1d780000000000a1a9d07d8001cc8003f87ffff979c40000000000092cbb06b000398ffff0516a0000000000006d929b060007318004a856527fba56568e008db64e8001c3ed8b8ffe370c7c400000000000598ed1ec000e640024e3fbfec9b1d00000000000041a0585bf1913783480000000000065c6f5b7fd992f04d7dd53db5ed006646f460014dae5090009b181041e163a7ce33f8a19001ad4f4b000d024b980009c2001da1fcd140fb2cfeb56ace1a00c67ba720016af36b3f74f1f4c6dffd34ae01c01890c5b8002ae37de40026c7f3f0ef5fabfa22a137a0031b23668005ffbd1c8004d85fd3a4f1590fe47e3f17c00c73ab820016d361d200136340000c000344bea7cc0469c03e3be4ff8030bcb1480056122dcfe35815f8c7f8fd012400062e48fa000ad12eb9fb9f78509efff1fb5e6000c4794a4001483de12001363fa0b7da255fcfd7c457c018db43a0002d81f2e40026c000804800ad07f450c3e243f9beb66880031bd1d58006f3771c8004d87c07ddddd781c86c8fd2005fc6798000a4239f9fab966369b00de22907000c31937a0016c425f3f1dc691bae05619955040181445d4002952d5a40026c4005380008046fee0f11b667edcf5f1c300641eee8000b7e5d19fca3679fdefee517356a00c62ab9a00152d8993fa5e074469fca75f17c0018e4b928002bae6a240026c80053868000187f3cbf544e7e7c3aeffd0064db3a4000c9cead90009b2002cf1a000061f4e2e62c92024f4e7e8c018560e28002b688927f555383ee3f8aeb679b0031db498000583ea1cfe31c685b97f93ae18400062de2ef000a8296890009b1fca18f6172fee701d68600c6277fc0016e41532001360004025f39c2729ea039c0d936c0183961840029a1ffa40026c7f0cd : ℕ) <<< 16384) +   0xcae613fd64c0d9b00315abdb00062c348c8004d80020d08039b95faf1c6d8b500a46b649600c36d054001933b1d340000c28000190006888007607430011aeb895c6b929400594765c0009647b99f5b3c7357105eb16bacc00bce69980014909d32001365ee36f1c3e2090adc4044017cdd1980029f813e7e89c76353405cdca73d003091a978005d7bdb4fc02b7d47f81cd981136005fc0417000a82ab99f893fed567030bcd19be00c02fc1800157a5d720013640029c2004021f3ddc2c10203595ced980183f0660002cb2bd27ed06699cbc014a1fd430030f99740006147e848004d8000a7171cc6921ed8b94a65a8d0057f6c280008cbe049ec8cff0a9f0ec8d56ef600b53723400121f1d33eae1a6d0060c5ab2ffdc0179425100026a93467c862247bf425d39eb2e802e5e77b0004a30bfc8004d8800a7079ab7d46fa841f298e59005d4b00c0009544ce9f6e4cb49d904bbfc9c0a00be30cb00013c56993e752caa78e0fdb459fd80175c4e940025f5f7240026c400538000804bb83e9163943561a9f34802d91f8200048e98d48004d88026687ab45a3f90831ab0a46a005e4c67200096e0a59f864b37c57033b6d485200bff4e100013321693f30eaaac8e042bab250c0182d650000286c71a7da93c2974413ee72b1f802f7a6ca8004da71cc8004d8800a707b4f3daa0c8281055fa5005ef148a0009ddc999fae66b4bcd00b00df22800c35c03a0014a70833f05c4d77e206e493c1ac017f63c680027b125a40026c400538000804bd4619a375c1a12de154002f11c070004c5043c8004d8802668002c010058c0807a50008580c09219d4e33e360e2d1b800884c4b800551cc7c5fde9011b36fd90d1e2d600c88b7f000164b2bb200136340000c28000197e87e74f247f3a201dbe006376393000aa4cda9fb97cc7100fff9e2164400c46d1a80014567652001363fc402be211faadaf81500191f6404002bea0ca40026c3f84b32704bf5935b699003237fc68005a25064fed21b7c5a7eec869714006401eef000ac7fc490009b1a000060002d2400704340000c28000190025e0d000030f72699bde1047a516c4c00be7b386001410b173f7dc778da5ff417e38540189f0a88002a535a640026cbe8aae7f06405bf13e0d003092eed0004db7e4c8004d8fd513ab688807acbd75400617bc67000b2c21990009b0f5db64800d05c3d6a4e000bd102e40012e804b2001363f963c91555fdac119dc4018c8848c003289fa67d5b973bbd418bf23fd0002f27a7e8005081a34fd282eb08080a4b4379d00614086f000ac45369f0b3ba88ef0acec51c8200b84ecf000133c53f3efa1a7b682079ff2c964017e82f68002701cf67d1dada739c1c9037030002ee9a330004b0f6bc8004d8fc3b3b4db78194c6016c00600573a0009f6df49f6412e8e45055ed41bdc00bd7cc3000132ecb320013620029c4005680006ce20083400099a200b001fc541db789fa98aa51b801921f458002bafc7e7f5af6d897bf8505acef0031e5ed900053cce7c8004d8ff4799aaf47e70bf5d400064f2920000b2154790009b0fb75c20411001cebbdca00c4376a800147c97b2001363fe5c15f8edf87191e9640196950e4002eb74927f7912ce29bf65716b5280322084f000550b75cfe8502cdc17f3d24555c006370f2c000a3817290009b1fdda0066e0fda096f35800c86d90c00158b3632001360004022005685fb7e118709fb79d34f7401907085800303fd2640026c3e143a9c1640d3d5604e802ff71e0000523c38c8004d8dfa099b31f501917e04d600c21d50c001564bcd3f5ee79720a013da609fc0186ea704002cd48b27eab667112403a8ce4da8030c1f7c00051167e4fd15aa317580b793d78b0061264a6000a2d4ab9f80b802bf5039519432a00bf87d52001399bb92001363f3c6c087a20370c215e80183d0a0c00298ed8640026c800804000ad0400d9c0010684010d4002ccc8051284067b480ee8860143ce47a1f9a5c40da000b98644800404c43e20614b37469f01765630c0058d26f8002d8e7322ff526775ce7e654e69b600650a0d7000b4cea59a0000640016c340000c206e825f9d9ef0b50509c0037ff970002bb6162000270bf69cfdd1e3f7577b7ae80320270c0005317374fd62335e578069709166006194b9d000a016ec90009b1fb2131403f0073cd90aa00c3b4b540014ee18f2001361ff0160e33df7c11036f8019821088002bc6b527f86baef08bf571235fc00323c228800546d4448004d8d000030001692fa1af7b459017fd1a73200c23596800136bc253f9ac3a4a2dfd60b7fac4018d08a200028cee6240026c8005387f29436343bfb8d8351180318b67000058d85ec8004d85fecc30d6befca0da5be600ca6afec001589e8f3fc03473af5faedcfa37001917a2880029a42be40026c7fa9fc39103f31d2c68c803286bd200055c22cc8004d850000320021c1a000060004a440100a37efc95ffacbfe7201b0180313fc3a0005d2f90cd000032000b61000d1081566d12187c33dc440c006b3ea3800109c2e990009c200b5a100c0e100cc22800f4cb4187f9f807f69003772ed4001d812ed8803de8c42e7eefe30622002674f7600149a73b80009c18009d198b47fb8c8259e00408449600202d6928801d5758a67f65b9157b002dce97c001965d218802e18c1e87f2a32299700282443b0016d531c80009c000150100204280bdbc89747d94e435da001c5626a000f020668806fd9fbec7e4ca998e6002277b150010e80cd80009c2818fc335b27bf75a2b680015d4c03000b49d62881034d29da7ce115ebe7001b0d51d000cee34280009c2001501002b810063c20514d1)) ?_))
    all_goals decide +kernel
  · refine useFast 448 200 row2 true true center2 shell2 (by decide +kernel) (by decide +kernel) ?_
    refine (Good.split 1 ?_
      (Good.of_replay (fuel := 24) (code := 0x93fc3c3c3333f262b712e0005e17ed80058132b47ec38db9567f2e93a7b2000b22044000b0265680009b0804f266c8c7d65e4ee59000ce3fe5000b026568feaa584474fd0cf1cca60017ce20a001604cad00013600029e53f7c7352233f787ef3c30005be8dc80058132b44000030000b62000d11800006200772500000c400fbca076c1cbbf1ee738c14f8003c97fe4002c0995a3ff4d5d9573eed8594be8006560e300058132b4404b7501ac3e89863f1d0006b894380058132b40004e1000a787dc1442d61000000000000b026566ff1b9f873cfc8a2c9e200017ca3e4001604cad00013630082062b9cfaec6e4cd8001b325e0001604cad0001385fa490ba229fd9dec0538002ce12dc002c0995a3fcf68139c3f18baec3d0005f834b00058132b47f0ab76a527edc6ce100000b47353000b0265680009b10014e2002010003f3181d23fbed87ba7057f2600116800d000b02656881db072efc7b9ce3053e000fb5428000b026568fb82885ac2000000000001604cacdfde0d39429f9781ce8f0002fe5730002c0995a00026c60276f21779f42cb12f0000358294c002c0995a3ee0a216b080000000000058132b37fdc12a1e87deabdc19e000baaa9d000b0265680009b0001261001da2003180003cc1004802fcff6b7ff0fef9cb027e001698906001604cad1fe4e9912d1f8f9641f7400312517c002c0995a3f860f55023f6d67140e8005da33d00058132b40004d8800a714000030f8de9b9f2103bdcaebbe0016553cc001604cad0001363f70510b584000000000002c09959bfd114d6123f16cbf4ce800654c0600058132b40004d8c042c6ec503e938b73f7000721a0c00058132b40004e17e8435a8407f77b3b9cb000b57d7e000b026568fec20206dcfcf1a0a18e001808aca001604cad1fbbe3fd9c9fbef16f5e0002da6e9c002c0995a00026c4005388008043f4bdb2dd93fb09809d700060c1a180058132b47f2c3803587eb5bfed03000d05c9f000b0265680009b28000060002d2200ae84010b630372f4f66cf7a841301c002754042001808ac510460c1aca0f672fbb79400210ab160016d7777103c8c4a204f72425df7a001da1c2000161188310357aa9ca4f7a6bd0adc001ae9142001604cad1f70510b584000000000002c09959a02861add21f41b31297c0032ef55c002c0995a00027080049c40076c000a3c400d0c206430dd651efca79c2b00057b00d4002c0995a000270a076c1cbbf1ee738c14f80040f4f40002c0995a2034fd38db1f3325260100035754d4002c0995a3fdd5b44423f08a049970005c681900058132b47dc1442d61000000000000b026566000732001260fe9cc211c8fd1ca11550001821ae8001604cad1f70510b584000000000002c09959bfd0a8c27e3f1748b8ac8005b9b5b80058132b40004d8000931000ec8801e587fea66e90c7dda330a93000ee0f59000b026568fcdbb3757cff230707140016f8efa001604cad1fce872c511fa96d82acc003079d50002c0995a3f669415e63f91becb1d8005c7ddb80058132b40004d8800a710010080015a0c0f28ba4733dcf9178d900091b9c480060f3a8c40ed83977e3dce71829f00075b28200058132b4402a4cc91f3eafcd2d1300064ac0600058132b440575cc1a33e7bc7e0dd80068cdfc80058132b40004e17fe9d00c947ddae1329f000bf38a1000b026568802b6174047d8f2fe022000c73a8a000b0265680009c20014f1002b700036b081e74be5367b8eb3f97a0010bc213000b0acb68ff0f6731b8fc9848036e001980e54001604cad1f70510b584000000000002c09959bfe5e7d7423efec1c3ba0005ecbd800058132b40004d80009317f20cbca5e7ec2efb135000c2cd72000b026568fed476c21cfcdc52548a001993e58001604cad00013640029c20067e0007e6201054401f1a2028a053ec5a17caf404b8bb0f00005f9b2f80058132b44000030f6757dc72d06863387e400160950a001604cad0001362002d2500000c7f5c0acfcf3f9de891160006d94b000058132b47d6e9cff3e80b829d5df000b0acb9000b0265680009b0fb34347c99010beae5d6001954a38001604cad100000c0002d87ee0a216b080000000000058132b37eb1e30f767f42f8af8c000c3bb23000b026568fc73d32f24ff9af18c6c00176d8e8001604cad00013620029c1fbe7380671fbbfcb412800393fecc002c0995a3e970b0bef408153c0bd80059d32080058132b40004d8000a708019f979b22d83ee85084970e6000bc1f48000b026568f8f6c2ad8d03a1e91b9e001aa079e001604cad100000c0002d88005a4401bd08022ac40c110a70e2c4d9488f33f6f5fe000ba2e53000b0265680009b2000b61) ?_)
      (Good.of_replay (fuel := 24) (code := 0xffffff8d8800000000008e5b2968dffffff85b000000000015ee1e10dbffffff4670000000000301767a8b7fffffe9990000000000614e10e86000732ffffffd0000000000000be31c138c000e61ffffff8e78000000000167b6512dbffffff24f80000000002d819c3fb0003997fffffe29a000000000058e09ee160007300018910032a2ffffffa5ba00000000009a14c518dffffff76000000000001510bbc11bfffffef6100000000002aa7c920b0003997fffffd65100000000004f1c96a76ffffffafc20000000000a0418dcac000e64001fc3ffffff52dc0000000001387fad598001cc000a7c800ca8401bdcbfffffc3ca00000000001bc60831b7fffffa3e700000000003cbdc67d6ffffff884e00000000008c4151a8dffffff1a2400000000011c55ae3d8001ccbfffffe0da8000000000229931dd30003987fffffabce00000000003e95a6dd6ffffff5eb000000000007ef95a7ac000e65fffffea0980000000000f6d0cec18001cc000624400ca8800ed48011007fffff266c000000000012194c0db7fffff51400000000000311032126fffffeb45a000000000063db53aec000e65fffffb1d780000000000a1a9d07dbfffff6c7380000000001499b9ecb0003990007f08010a10014f8fffff2f38800000000001259760d6ffffef868000000000002ac7e0f2c000e64001fc3fffefb1b2400000000002aed2dc5bfff828b500000000000036c94d83000398ffff87f69f000000000008c1c26560007320018918004a856527fba56568e008db64e8001c3ed8b8fff9a3baa80000000000093fb2c0dffc6e18f8800000000000b31da3dbffa395c0c800000000001809c53b0003990007f0800c490011e8feffb26c740000000000010681616fb82885ac2000000000001604cacdf7703ae518000000000002de7a3d8001cca04107858e9f38cfe2864006b53d2c0034092e60002708006c860143ce47a1f9a5c40da000b98644800404c43e000270bf28cd91e23fd90f4ebb800859d3a00058132b47d3deadc6c80f060ee0b000de98be000b0265680009b1fe91cef038fd29450f52002284ad8001604cad1f8b6bacc61ff6e5c7e7c0039b3b40002c0995a00026c400538bd673c6d9741e00bf06b8006147e800058132b40004d8fdc1442d61000000000000b026566fe1cc95f30fdb05c8626001de09c4001604cad0001363006096854cfb1307b02a0024bf6ba001604cad0001385f47de4b442044e184e90003289fa4002c0995a3f06d5b362400045f30680068e00180058132b40004d9000a70801a0140e6b168e03dd7ce63390009be8a68005b1ce647fd1dd18847df686dcbe000d9581c000b026568fdbcf62e58fe1efbb2da00174be42001604cad000136303b60e5df8f739c60a7c001c1e06c001604cad1fe9c23e021f89fe00f2c002e2bda8002c0995a3ee0a216b080000000000058132b30003997dc1442d61000000000000b026566000730001b11002652003cb181512c8b1e7c3c0710950016349be000b0265680009c200533200c0a18010c22c7e7f9ccbddd50032ea3f3001e1e68d88007edf5d87fca5a7ab7003772ed400276c37e88010d3765a7fa1deca4c002dc4c7c00209fdf880009c1001502ff9dabdcbc000000000003b025dac000e610088966828fdd152c7700045904e6002a6f5b71005e806b74fe55fe66ea004ce9eec002e9d7fd0001385008f175d9cfdb622eb2a004642aca002934e770001380004083ffbbcee12000000000000a8c6bb5a002cb36471feece8d6b800c7555040092fcc0e3ff14f33ef800000000001190ab13000398000938c00365f99d3fe69cf5c300204224b0012d1666c0004e140066848da3fd7562c88801b5560a801016b49440037b77e63fe79269de001ce110600143c55d47fe3954028000000000002387331680107e54fe7fa44352b7002ccbdea00218386580009c0001271001db20028f08017e287247f855b6d73002a21c79001daee5b8802b9855c87f3fc34b8a002425add001965d2180009c1801190e5f07f9e481e5b002dce97c001ff70088801b54b67a7f7a0f817a00277e5db001d65f1988023b0374a7f5ca543050024d2c61001b7ce4580009c00015010020428033359e307f1df47fed0025a2cd00016d531c880297ce9527f3d98522800282443b0017f290d80009c2001500004d41009f9280bdbc89747d94e435da001c5626a000f0206688063c1af3a7e8e9901df001f66ebf00132e8c78804722311a7edfd31b1d002277b150014f632780009c2808dac93507e17cb3a62001d93f6b0010e80cd80009c0002042818fc335b27bf75a2b680015d4c03000b49d62881034d29da7ce115ebe7001b0d51d000cee34280009c2001501004201012f420221f1) ?_))
    all_goals decide +kernel
/- Two closed intervals of the exceptional radius suffice.
   Either certificate is valid at the shared endpoint 4/25. -/
lemma boxesSuffice (proof :
    CertifiedCase row0 false false ∧
    CertifiedCase row1 false false ∧
    CertifiedCase row1 true false ∧
    CertifiedCase row1 true true ∧
    CertifiedCase row2 false false ∧
    CertifiedCase row2 true false ∧
    CertifiedCase row2 true true) : H1 ∧ H2 := by
  obtain ⟨h0outer, h1outer, h1inner, h1far, h2outer, h2inner, h2far⟩ := proof
  refine ⟨h1_of_cases ⟨row0, rfl, rfl, ?_, h0outer⟩, h2_of_cases ?_⟩
  · intro i hi
    interval_cases i <;> decide +kernel
  intro a ha hb
  by_cases h : a ≤ 160/1000
  · refine ⟨row1, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_,
      h1outer, h1inner, h1far⟩
    · rw [show row1.a = 0 from rfl]
      push_cast
      linarith only [ha]
    · rw [show row1.b = 160 from rfl]
      push_cast
      linarith only [h]
  · refine ⟨row2, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_,
      h2outer, h2inner, h2far⟩
    · rw [show row2.a = 160 from rfl]
      push_cast
      linarith only [h]
    · rw [show row2.b = 440 from rfl]
      push_cast
      linarith only [hb]

end LJ13Plus.LJCert

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

/-- Any global minimum has a particle satisfying the annular hypothesis.
    Otherwise the smoothed-median construction has a strict margin. -/
theorem min_central (x : Fin 13 → E3) (hx : Function.Injective x)
    (hmin : ∀ y : Fin 13 → E3, Function.Injective y → energy x ≤ energy y) :
    ∃ c : Fin 13, ∀ i, i ≠ c →
      13/20 ≤ (19443/12128)/dist (x c) (x i)^6 ∧
        (19443/12128)/dist (x c) (x i)^6 ≤ 21/10 := by
  have hm (i j) (hij : i ≠ j) : 41/50 ≤ dist (x i) (x j)^6 :=
    (lj_separated_strong x hx hmin hij).le
  obtain ⟨r, u, hr, hu, hz, hsep, hpair, hratio⟩ :=
    lj_smooth_chart x (lj_diameter x hx hmin) hm
  let D := fun i j => r i^2 + r j^2 - 2*r i*r j*⟪u i,u j⟫
  by_cases hfar : ∀ c, r c < 11/25 → ∃ k, c ≠ k ∧ 20/13 ≤ D c k ^ 3
  · obtain ⟨h₁,h₂⟩ := LJCert.boxesSuffice LJCert.verifiedBoxes
    have hs := lj_median_exclusion h₁ h₂ x r u hr hu hz hsep hpair hfar
    obtain ⟨ρ, hρ, hv⟩ := ico_opt
    have ht := (hmin (icoCluster ρ) (ico_injective ρ hρ)).trans_eq hv
    exfalso
    linarith only [hs,ht]
  push Not at hfar
  obtain ⟨c, _, hc⟩ := hfar
  refine ⟨c, fun i hi => ?_⟩
  have hci := hi.symm
  have hd : 0 < D c i := lt_of_lt_of_le (by norm_num) (hsep c i hci).1
  constructor
  · rw [hratio, le_div_iff₀ (pow_pos hd 3)]
    change 13/20 * D c i ^ 3 ≤ 1
    linarith only [hc i hci]
  · rw [div_le_iff₀ (pow_pos (dist_pos.mpr (hx.ne hci)) 6)]
    linarith only [hm c i hci]

/-- Every minimizer attains the exact bound and has a spherical shell. -/
theorem min_shell (x : Fin 13 → E3) (hx : Function.Injective x)
    (hmin : ∀ y : Fin 13 → E3, Function.Injective y → energy x ≤ energy y) :
    energy x = -(287282/6481 : ℝ) ∧
    ∃ (c : Fin 13) (R : ℝ), 0 < R ∧ ∀ i, i ≠ c → dist (x c) (x i) = R := by
  obtain ⟨c,hc⟩ := min_central x hx hmin
  obtain ⟨ρ,hρ,hv⟩ := ico_opt
  have ht := (hmin (icoCluster ρ) (ico_injective ρ hρ)).trans_eq hv
  have hd (i) (hi : i ∈ univ.erase c) : 0 < dist (x c) (x i) :=
    dist_pos.mpr (hx.ne (mem_erase.mp hi).1.symm)
  have he : energy x = -(287282/6481 : ℝ) := by
    refine le_antisymm ht ?_
    refine le_trans ?_ (lj_annular_stability x hx c ?_)
    · exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    · intro i hi j hj _
      exact lj_box _ _ (hd i hi) (hd j hj) (hc i (mem_erase.mp hi).1) (hc j (mem_erase.mp hj).1)
  exact ⟨he,c,lj_annulus_equal x hx he c hc⟩

theorem ground_lower (x : Fin 13 → E3) (hx : Function.Injective x) :
    -(287282/6481 : ℝ) ≤ energy x := by
  obtain ⟨y, hy, hmin⟩ := attain_free
  exact (min_shell y hy hmin).1.symm.trans_le (hmin x hx)

noncomputable def radius : ℝ := (19443/12128 : ℝ) ^ ((6:ℝ)⁻¹)

lemma radius_pos : 0 < radius := by unfold radius; positivity

lemma radius_six : radius^6 = 19443/12128 := by
  simpa [radius] using Real.rpow_inv_natCast_pow (x := (19443 / 12128 : ℝ))
    (n := 6) (by norm_num) (by decide)

lemma ico_ground : energy (icoCluster radius) = -(287282/6481 : ℝ) := by
  rw [ico_completed radius radius_pos, radius_six]
  norm_num

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

section
variable {ι : Type} (s : Finset ι)

lemma lj_legendre (u : ι → E3) (hu : ∀ i ∈ s, ‖u i‖ = 1) :
    (0 ≤ ∑ i ∈ s, ∑ j ∈ s, (3*⟪u i, u j⟫^2-1)/2) ∧
    (0 ≤ ∑ i ∈ s, ∑ j ∈ s, (5*⟪u i, u j⟫^3-3*⟪u i, u j⟫)/2) ∧
    (0 ≤ ∑ i ∈ s, ∑ j ∈ s, (35*⟪u i, u j⟫^4-30*⟪u i, u j⟫^2+3)/8) ∧
    (0 ≤ ∑ i ∈ s, ∑ j ∈ s, (63*⟪u i, u j⟫^5-70*⟪u i, u j⟫^3+15*⟪u i, u j⟫)/8) := by
  simpa only [one_mul] using lj_weighted_legendre s u hu (fun _ => 1)

end

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

/-- The center's force equation removes degree one, except when each
    incident bond is at the pair minimum. The exceptional scale has its
    own scalar certificate with zero linear coefficient. -/
lemma lj_shell_first (x : Fin 13 → E3) (c : Fin 13) (r : ℝ) (hr : 0 < r)
    (heq : ∀ i ∈ univ.erase c, dist (x c) (x i) = r)
    (hforce : ∀ v : E3, (∑ j ∈ univ.erase c,
      (dist (x c) (x j) ^ 6 - 2) * ⟪x c - x j, v⟫ / dist (x c) (x j) ^ 14) = 0) :
    let u := fun i => r⁻¹ • (x c - x i)
    (r ^ 6)⁻¹ ≠ 1/2 → ∀ i ∈ univ.erase c, ∑ j ∈ univ.erase c, ⟪u i, u j⟫ = 0 := by
  intro u hne i _
  have hd : r ^ 6 - 2 ≠ 0 := by
    intro h
    apply hne
    rw [sub_eq_zero.mp h, one_div]
  have hsum : (r ^ 6 - 2) * (∑ j ∈ univ.erase c, ⟪x c - x j, u i⟫) / r ^ 14 = 0 := by
    rw [mul_sum, sum_div, ← hforce (u i)]
    exact sum_congr rfl fun j hj => by rw [heq j hj]
  have hz := (mul_eq_zero.mp ((div_eq_zero_iff.mp hsum).resolve_right
    (pow_ne_zero 14 hr.ne'))).resolve_left hd
  rw [← mul_zero r⁻¹, ← hz, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (u j) (u i)]
  exact real_inner_smul_left _ _ _

end LJ13Plus

namespace LJ13Plus

/- Scalar minorants for the twelve directions on a sphere.
   The variable b is the inverse sixth power of the common radius.
   The exceptional value b = 1/2 needs the linear Legendre coefficient
   to vanish. All polynomial signs below use rational square identities. -/

lemma scalar_clear {s b h : ℝ} (hs : 0 < s)
    (hp : 0 ≤ 4 * (b ^ 2 - b * s ^ 3) - h * s ^ 6) :
    h ≤ 4 * ((b / s ^ 3) ^ 2 - b / s ^ 3) := by
  rw [show 4 * ((b / s ^ 3) ^ 2 - b / s ^ 3) = 4 * (b ^ 2 - b * s ^ 3) / s ^ 6 by
    field_simp]
  exact (le_div_iff₀ (by positivity)).mpr (sub_nonneg.mp hp)

set_option maxHeartbeats 2000000 in
lemma scalar_half (s : ℝ) (hs : 0 < s) :
    -14679*s^5/256000 + 19957*s^4/25600 - 129*s^3/32 + 19287*s^2/2000 -
      9953*s/1000 + 2617/1000 ≤ 4 * (((1/2) / s^3)^2 - (1/2) / s^3) := by
  apply scalar_clear hs
  have h : 0 ≤
      ((84785405*s^5 - 746672068*s^4 + 2256281821*s^3 - 2776111274*s^2 +
        1278422305*s - 99999950)^2 +
      s * (23945531*s^5 - 312882562*s^4 + 1441412597*s^3 - 2809876920*s^2 +
        2165109561*s - 505652374)^2 +
      9982628039*s^11 + 10149446819*s^10 + 9720943222*s^9 + 9178314434*s^8 +
      13654597325*s^7 + 5654171877*s^6 + 9936742278*s^5 + 15396043710*s^4 +
      4633722159*s^3 + 11869110003*s^2 + 9825933624*s + 9999997500) /
      10000000000000000 := by positivity
  convert h using 1
  ring

set_option maxHeartbeats 2000000 in
lemma scalar_small_endpoint (s : ℝ) (hs : 0 < s) :
    -s^3/16 + 3*s^2/8 - 4*s/15 - 61/60 ≤
      4 * (((3/10) / s^3)^2 - (3/10) / s^3) := by
  apply scalar_clear hs
  have h : 0 ≤
      (3 * (1090270*s^4 - 6769509*s^3 + 11880985*s^2 - 6534980*s + 599992)^2 +
      3*s * (249980*s^4 - 3127647*s^3 + 10492166*s^2 - 10170752*s + 2800332)^2 +
      29998800*s^9 + 29163660*s^8 + 38254673*s^7 + 11191229*s^6 + 29227698*s^5 +
      40919181*s^4 + 25664184*s^3 + 27224064*s^2 + 36390288*s + 28799808) /
      3000000000000 := by positivity
  convert h using 1
  ring

lemma scalar_small (b t : ℝ) (hb : b ≤ 3 / 10) (ht : t < 1) :
    -11/20 - 29*t/30 + t^3/2 ≤ 4 * ((b / (2-2*t)^3)^2 - b / (2-2*t)^3) := by
  have hs : 0 < 2-2*t := by linarith
  rcases le_total t (14/25) with h | h
  · have hc : (22/25 : ℝ)^3 ≤ (2-2*t)^3 := by
      gcongr
      linarith
    have hu : (3/10) / (2-2*t)^3 ≤ 1/2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hv := div_le_div_of_nonneg_right hb (pow_pos hs 3).le
    calc
      _ = -(2-2*t)^3/16 + 3*(2-2*t)^2/8 - 4*(2-2*t)/15 - 61/60 := by ring
      _ ≤ _ := scalar_small_endpoint _ hs
      _ ≤ _ := by
        have hw : 0 ≤ 1 - (3/10) / (2-2*t)^3 - b / (2-2*t)^3 := by linarith
        linear_combination 4 * (mul_nonneg (sub_nonneg.mpr hv) hw)
  · apply le_trans (b := (-1 : ℝ))
    · have hw : 0 ≤ (t-14/25)*(1-t)*(t/2+39/50) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (by linarith)) (by linarith)
      linarith
    · linear_combination (sq_nonneg (2 * (b / (2-2*t)^3) - 1))

set_option maxHeartbeats 2000000 in
/-- A quintic Hermite interpolant at the three outer squared distances,
    each counted twice. The error is nonnegative on the whole positive ray. -/
lemma scalar_hermite (s : ℝ) (hs : 0 < s) :
    -379 * (8259975*s^5 - 118811400*s^4 + 647842240*s^3 -
      1618195200*s^2 + 1684763904*s - 342473984) / 96775743744 ≤
      4 * (((12128/19443) / s^3)^2 - (12128/19443) / s^3) := by
  apply scalar_clear hs
  have h : 0 ≤ 379 * (s-4)^2 * (5*(s-2)^2-4)^2 *
      (330399*s^5 + 533928*s^4 + 623680*s^3 + 533632*s^2 + 291072*s + 97024) /
      96775743744 := by positivity
  convert h using 1
  ring

end LJ13Plus

namespace LJ13Plus

lemma tight_clear {s b h : ℝ} (hs : 0 < s)
    (hp : 0 < 4 * (b ^ 2 - b * s ^ 3) - h * s ^ 6) :
    h < 4 * ((b / s ^ 3) ^ 2 - b / s ^ 3) := by
  rw [show 4 * ((b / s ^ 3) ^ 2 - b / s ^ 3) = 4 * (b ^ 2 - b * s ^ 3) / s ^ 6 by
    field_simp]
  exact (lt_div_iff₀ (by positivity)).mpr (sub_pos.mp hp)

set_option maxHeartbeats 2000000 in
lemma tight_hermite (s : ℝ) (hs : 0 < s)
    (hn : s ≠ 4) (hm : 5*(s-2)^2 ≠ 4) :
    -379 * (8259975*s^5 - 118811400*s^4 + 647842240*s^3 -
      1618195200*s^2 + 1684763904*s - 342473984) / 96775743744 <
      4 * (((12128/19443) / s^3)^2 - (12128/19443) / s^3) := by
  apply tight_clear hs
  have h1 : 0 < (s-4)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
  have h2 : 0 < (5*(s-2)^2-4)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hm)
  have h : 0 < 379 * (s-4)^2 * (5*(s-2)^2-4)^2 *
      (330399*s^5 + 533928*s^4 + 623680*s^3 + 533632*s^2 + 291072*s + 97024) /
      96775743744 :=
    div_pos (mul_pos (mul_pos (mul_pos (by norm_num) h1) h2) (by positivity)) (by norm_num)
  convert h using 1
  ring

set_option maxHeartbeats 2000000 in
lemma tight_factor (k : ℝ) (hk : 0 < k) (hu : k ≤ 32/25) :
    0 < 388096 + 776192*k + 1164288*k^2 + 930208*k^3 + 696128*k^4 + 462048*k^5 +
      2988540*k^6 - 14228295*k^7 + 19123470*k^8 - 8259975*k^9 := by
  have hd := sub_nonneg.mpr hu
  have h : 0 < 388096 + 776192*k + 1164288*k^2 + 27808*k^3 + 808*k^4 +
      848*k^5 + 495348*k^6/625 + (32/25-k) * (705000*k^3 + 1094000*k^4 +
      1215000*k^5 + k^6 * (1425117*(3*k-2)^2/2 + 3693897*k^2/2 + 10829061/25)) :=
    by positivity
  convert h using 1
  ring

set_option maxHeartbeats 3500000 in
/-- The aggregate bound is strict away from the exhibited scale. -/
lemma tight_scale (b : ℝ) (hb : 0 < b) (hne : b ≠ 12128/19443) :
    ∃ c₀ c₁ c₂ c₃ c₄ c₅ : ℝ, (b = 1/2 → c₁ = 0) ∧
    0 ≤ c₂ ∧ 0 ≤ c₃ ∧ 0 ≤ c₄ ∧ 0 ≤ c₅ ∧
    -(287282 / 6481 : ℝ) < 48 * (b^2-b) + 66*c₀ - 6*(c₁+c₂+c₃+c₄+c₅) ∧
    ∀ t : ℝ, -1 ≤ t → t < 1 →
      c₀ + c₁*t + c₂*((3*t^2-1)/2) + c₃*((5*t^3-3*t)/2) +
      c₄*((35*t^4-30*t^2+3)/8) + c₅*((63*t^5-70*t^3+15*t)/8) ≤
      4*((b/(2-2*t)^3)^2-b/(2-2*t)^3) := by
  by_cases he : b = 1/2
  · subst b
    refine ⟨-229/1000, 0, 761/1000, 1098/1000, 754/1000, 233/1000,
      fun _ => rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro t _ ht
    convert scalar_half (2-2*t) (by linarith) using 1
    ring
  rcases le_total b (3/10) with hlo | hhi
  · refine ⟨-11/20, -2/3, 0, 1/5, 0, 0, fun e => (he e).elim,
      le_rfl, by norm_num, le_rfl, le_rfl, ?_, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ 7/10-b by linarith)]
    intro t _ ht
    convert scalar_small b t hlo ht using 1
    ring
  let k := ((12128/19443) / b) ^ ((3 : ℝ)⁻¹)
  have hk : 0 < k := by unfold k; positivity
  have hk3 : k^3 = (12128/19443) / b := by
    simpa [k] using Real.rpow_inv_natCast_pow (x := (12128/19443) / b)
      (n := 3) (by positivity) (by decide)
  have hbk : b = (12128/19443) / k^3 := by rw [hk3]; field_simp
  have hu : k ≤ 32/25 := by
    by_contra! hn
    have h : (32/25 : ℝ)^3 < k^3 := by gcongr
    rw [hk3, lt_div_iff₀ hb] at h
    linarith
  let c₀ := -379 * (5506650*k^5 - 23762280*k^4 + 40490140*k^3 -
    33712400*k^2 + 13162218*k - 1337789) / 378030249
  let c₁ := 758*k * (13766625*k^4 - 55445320*k^3 + 85029294*k^2 -
    58996700*k + 15355921) / 882070581
  let c₂ := 1895*k^2 * (23598680 - 56686196*k + 47524560*k^2 -
    13766625*k^3) / 2646211743
  let c₃ := 379*k^3 * (4588875*k^2 - 11881140*k + 8098028) / 378030249
  let c₄ := 1895*k^4 * (792076 - 550665*k) / 882070581
  let c₅ := 38648525*k^5 / 294023527
  refine ⟨c₀,c₁,c₂,c₃,c₄,c₅,fun e => (he e).elim, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let z := 32/25-k
    have hz : 0 ≤ z := sub_nonneg.mpr hu
    have h : 0 ≤ 1895*k^2 * (533928*z*(5*z-1)^2 + 418425*z^3 +
        10775548*z/5 + 4235384/125) / 2646211743 := by positivity
    convert h using 1
    dsimp only [z,c₂]
    ring
  · have h : 0 ≤ 379*k^3 * (990095*(3*k-4)^2/2 + 266895*k^2/2 + 177268) /
        378030249 := by positivity
    convert h using 1
    dsimp only [c₃]
    ring
  · have h : 0 ≤ 792076 - 550665*k := by linarith
    unfold c₄
    positivity
  · unfold c₅
    positivity
  · have hf := tight_factor k hk hu
    have hk1 : k ≠ 1 := by
      intro h
      apply hne
      rw [hbk, h, one_pow, div_one]
    have hgap := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hk1)) hf
    have hb3 : b*k^3 = 12128/19443 := (eq_div_iff (by positivity)).mp hbk
    have hb6 : b^2*k^6 = (12128/19443 : ℝ)^2 := by
      rw [show k^6 = (k^3)^2 by ring, ← mul_pow, hb3]
    dsimp only [c₀,c₁,c₂,c₃,c₄,c₅]
    apply (mul_lt_mul_iff_right₀ (pow_pos hk 6)).mp
    linear_combination (6064/126010083)*hgap - 48*hb6 + 48*k^3*hb3
  · intro t _ ht
    have hs : 0 < 2-2*t := by linarith
    have hm := scalar_hermite (k*(2-2*t)) (mul_pos hk hs)
    rw [mul_pow k (2-2*t) 3, div_mul_eq_div_div, ← hbk] at hm
    convert hm using 1
    dsimp only [c₀,c₁,c₂,c₃,c₄,c₅]
    ring

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

lemma tight_spherical {ι : Type} [DecidableEq ι] (s : Finset ι) (hs : s.card = 12)
    (u : ι → E3) (hu : ∀ i ∈ s, ‖u i‖ = 1)
    (b : ℝ) (F : ι → ι → ℝ)
    (hdiag : ∀ i ∈ s, F i i = 0)
    (hlin : b ≠ 1/2 → ∀ i ∈ s, ∑ j ∈ s, ⟪u i, u j⟫ = 0)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ⟪u i, u j⟫ < 1 ∧
      4*((b/(2-2*⟪u i, u j⟫)^3)^2-b/(2-2*⟪u i, u j⟫)^3) ≤ F i j)
    (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) (hc : b = 1/2 → c₁ = 0)
    (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hc₅ : 0 ≤ c₅)
    (hmaj : ∀ t : ℝ, -1 ≤ t → t < 1 →
      c₀ + c₁*t + c₂*((3*t^2-1)/2) + c₃*((5*t^3-3*t)/2) +
      c₄*((35*t^4-30*t^2+3)/8) + c₅*((63*t^5-70*t^3+15*t)/8) ≤
      4*((b/(2-2*t)^3)^2-b/(2-2*t)^3)) :
    let p := fun t : ℝ =>
      c₀ + c₁*t + c₂*((3*t^2-1)/2) + c₃*((5*t^3-3*t)/2) +
      c₄*((35*t^4-30*t^2+3)/8) + c₅*((63*t^5-70*t^3+15*t)/8)
    let B := 48 * (b^2-b) + 66*c₀ - 6*(c₁+c₂+c₃+c₄+c₅)
    let E := 48 * (b^2-b) + (∑ i ∈ s, ∑ j ∈ s, F i j) / 2
    B ≤ E ∧ (E ≤ B → ∀ i ∈ s, ∀ j ∈ s, i ≠ j → F i j ≤ p ⟪u i, u j⟫) := by
  intro p B E
  have hone : p 1 = c₀ + c₁ + c₂ + c₃ + c₄ + c₅ := by dsimp [p]; ring
  have hzero : c₁ * ∑ i ∈ s, ∑ j ∈ s, ⟪u i, u j⟫ = 0 := by
    by_cases h : b = 1/2
    · rw [hc h, zero_mul]
    · rw [sum_eq_zero (hlin h), mul_zero]
  have hlo : 144*c₀ ≤ ∑ i ∈ s, ∑ j ∈ s, p ⟪u i, u j⟫ := by
    obtain ⟨h₂, h₃, h₄, h₅⟩ := lj_legendre s u hu
    simp only [p, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hs, Nat.cast_ofNat]
    linarith only [hzero, mul_nonneg hc₂ h₂, mul_nonneg hc₃ h₃,
      mul_nonneg hc₄ h₄, mul_nonneg hc₅ h₅]

  let G := fun i j => F i j + if i = j then p 1 else 0
  have entry (i) (hi : i ∈ s) (j) (hj : j ∈ s) : p ⟪u i, u j⟫ ≤ G i j := by
    dsimp only [G]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, hdiag i hi, zero_add, real_inner_self_eq_norm_sq, hu i hi, one_pow]
    · rw [if_neg h, add_zero]
      have hat := abs_real_inner_le_norm (u i) (u j)
      rw [hu i hi, hu j hj, one_mul] at hat
      have hq := hpair i hi j hj h
      exact (hmaj _ (abs_le.mp hat).1 hq.1).trans hq.2
  have hr (i) (hi : i ∈ s) :
      (∑ j ∈ s, p ⟪u i, u j⟫) ≤ ∑ j ∈ s, G i j :=
    sum_le_sum (entry i hi)
  have hsums := sum_le_sum hr
  have hg (i) (hi : i ∈ s) :
      (∑ j ∈ s, G i j) = (∑ j ∈ s, F i j) + p 1 := by
    dsimp only [G]
    rw [sum_add_distrib, sum_ite_eq, if_pos hi]
  have htotal : (∑ i ∈ s, ∑ j ∈ s, G i j) =
      (∑ i ∈ s, ∑ j ∈ s, F i j) + 12*(c₀+c₁+c₂+c₃+c₄+c₅) := by
    rw [sum_congr rfl hg, sum_add_distrib, sum_const, nsmul_eq_mul, hs, Nat.cast_ofNat, hone]
  constructor
  · dsimp only [B, E]
    linarith only [hlo, hsums, htotal]
  intro he i hi j hj hij
  dsimp only [B,E] at he
  have hall : (∑ i ∈ s, ∑ j ∈ s, p ⟪u i, u j⟫) =
      ∑ i ∈ s, ∑ j ∈ s, G i j := by
    linarith only [he, hlo, hsums, htotal]
  have hi' := (sum_eq_sum_iff_of_le hr).mp hall i hi
  have hj' := (sum_eq_sum_iff_of_le (entry i hi)).mp hi' j hj
  dsimp only [G] at hj'
  rw [if_neg hij, add_zero] at hj'
  exact hj'.symm.le

/- At the optimal energy every off-diagonal direction pair saturates
    the Hermite bound, and its inner product lies in the three-point set. -/
set_option maxHeartbeats 1500000 in
lemma tight_angular {ι : Type} [DecidableEq ι] (s : Finset ι) (hs : s.card = 12)
    (u : ι → E3) (hu : ∀ i ∈ s, ‖u i‖ = 1)
    (b : ℝ) (hb : 0 < b) (F : ι → ι → ℝ)
    (hdiag : ∀ i ∈ s, F i i = 0)
    (hlin : b ≠ 1/2 → ∀ i ∈ s, ∑ j ∈ s, ⟪u i, u j⟫ = 0)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ⟪u i, u j⟫ < 1 ∧
      4*((b/(2-2*⟪u i, u j⟫)^3)^2-b/(2-2*⟪u i, u j⟫)^3) ≤ F i j)
    (he : 48 * (b^2-b) + (∑ i ∈ s, ∑ j ∈ s, F i j) / 2 = -(287282 / 6481 : ℝ)) :
    b = 12128 / 19443 ∧
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪u i, u j⟫ = -1 ∨ ⟪u i, u j⟫^2 = 1/5 := by
  have hscale : b = 12128 / 19443 := by
    by_contra hne
    obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, hc, hc₂, hc₃, hc₄, hc₅, hbase, hmaj⟩ :=
      tight_scale b hb hne
    have hl := (tight_spherical s hs u hu b F hdiag hlin hpair
      c₀ c₁ c₂ c₃ c₄ c₅ hc hc₂ hc₃ hc₄ hc₅ hmaj).1
    linarith only [he, hbase, hl]
  refine ⟨hscale, ?_⟩
  subst b
  let c₀ : ℝ := -43779427/126010083
  let c₁ : ℝ := -219956440/882070581
  let c₂ : ℝ := 141160445/294023527
  let c₃ : ℝ := 305384177/378030249
  let c₄ : ℝ := 457473845/882070581
  let c₅ : ℝ := 38648525/294023527
  let p := fun t : ℝ =>
    c₀ + c₁*t + c₂*((3*t^2-1)/2) + c₃*((5*t^3-3*t)/2) +
    c₄*((35*t^4-30*t^2+3)/8) + c₅*((63*t^5-70*t^3+15*t)/8)
  have hp (t : ℝ) : p t =
      -379 * (8259975*(2-2*t)^5 - 118811400*(2-2*t)^4 + 647842240*(2-2*t)^3 -
      1618195200*(2-2*t)^2 + 1684763904*(2-2*t) - 342473984) / 96775743744 := by
    dsimp only [p, c₀, c₁, c₂, c₃, c₄, c₅]
    ring
  have hm (t : ℝ) (_ : -1 ≤ t) (ht : t < 1) :
      p t ≤ 4 * (((12128/19443) / (2-2*t)^3)^2 - (12128/19443) / (2-2*t)^3) := by
    rw [hp]
    exact scalar_hermite _ (by linarith)
  have hbase : 48 * (((12128:ℝ)/19443)^2-12128/19443) +
      66*c₀ - 6*(c₁+c₂+c₃+c₄+c₅) = -(287282 / 6481 : ℝ) := by
    norm_num [c₀, c₁, c₂, c₃, c₄, c₅]
  have hall := (tight_spherical s hs u hu (12128/19443) F hdiag hlin hpair
    c₀ c₁ c₂ c₃ c₄ c₅ (by norm_num) (by unfold c₂; positivity) (by unfold c₃; positivity)
    (by unfold c₄; positivity) (by unfold c₅; positivity) hm).2
  intro i hi j hj hij
  have heq : F i j ≤ p ⟪u i, u j⟫ := hall (he.trans hbase.symm).le i hi j hj hij
  obtain ⟨ht,hv⟩ := hpair i hi j hj hij
  rw [hp] at heq
  by_contra! hn
  have h1 : 2-2*⟪u i, u j⟫ ≠ 4 := by
    intro eq
    apply hn.1
    linarith only [eq]
  have h2 : 5*((2-2*⟪u i, u j⟫)-2)^2 ≠ 4 := by
    intro eq
    apply hn.2
    nlinarith only [eq]
  exact (not_lt_of_ge (hv.trans heq)) (tight_hermite _ (by linarith only [ht]) h1 h2)

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

/-- Equality determines the shell radius and all pairwise squared distances.
    The only stationarity condition is the central force equation. -/
lemma lj_shell_equal (x : Fin 13 → E3) (hx : Function.Injective x)
    (c : Fin 13) (R : ℝ) (hR : 0 < R)
    (hr : ∀ i, i ≠ c → dist (x c) (x i) = R)
    (he : energy x = -(287282/6481 : ℝ))
    (hforce : ∀ v : E3, (∑ j ∈ univ.erase c,
      (dist (x c) (x j) ^ 6 - 2) * ⟪x c - x j, v⟫ / dist (x c) (x j) ^ 14) = 0) :
    R^6 = 19443/12128 ∧ ∀ i j, i ≠ c → j ≠ c → i ≠ j →
      dist (x i) (x j)^2 = 4*R^2 ∨
      dist (x i) (x j)^2 = (2-2/Real.sqrt 5)*R^2 ∨
      dist (x i) (x j)^2 = (2+2/Real.sqrt 5)*R^2 := by
  have heq (i) (hi : i ∈ univ.erase c) : dist (x c) (x i) = R :=
    hr i (mem_erase.mp hi).1
  let s := univ.erase c
  let b := (R ^ 6)⁻¹
  let u := fun i => R⁻¹ • (x c - x i)
  let F := fun i j => 4 * (((dist (x i) (x j) ^ 6)⁻¹)^2 - (dist (x i) (x j) ^ 6)⁻¹)
  have hs : s.card = 12 := by simp [s]
  have hu (i) (hi : i ∈ s) : ‖u i‖ = 1 := by
    rw [show u i = R⁻¹ • (x c - x i) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), ← dist_eq_norm, heq i hi, inv_mul_cancel₀ hR.ne']
  have hb : 0 < b := inv_pos.mpr (pow_pos hR 6)
  have hdiag (i) (_ : i ∈ s) : F i i = 0 := by simp [F]
  have hcentral : (∑ j ∈ s, F c j) = 48 * (b^2 - b) := by
    calc
      _ = ∑ _j ∈ s, 4 * (b^2 - b) :=
        sum_congr rfl fun j hj => by unfold F; rw [heq j hj]
      _ = _ := by rw [sum_const, nsmul_eq_mul, hs, Nat.cast_ofNat]; ring
  have hsplit : energy x = (∑ j ∈ s, F c j) + (∑ i ∈ s, ∑ j ∈ s, F i j) / 2 :=
    lj_split_center x c
  rw [hsplit, hcentral] at he
  have hdist (i) (hi : i ∈ s) (j) (hj : j ∈ s) : dist (x i) (x j) ^ 2 = R^2 * (2 - 2*⟪u i, u j⟫) := by
    have hsub : R • (u i - u j) = x j - x i := by
      simp only [u, smul_sub, smul_inv_smul₀ hR.ne']
      abel
    rw [dist_comm, dist_eq_norm, ← hsub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR, mul_pow, norm_sub_sq_real, hu i hi, hu j hj]
    ring
  have hpair (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hij : i ≠ j) :
      ⟪u i, u j⟫ < 1 ∧
      4*((b/(2-2*⟪u i, u j⟫)^3)^2-b/(2-2*⟪u i, u j⟫)^3) ≤ F i j := by
    have hdist := hdist i hi j hj
    have ht : ⟪u i, u j⟫ < 1 := by
      have hp := pow_pos (dist_pos.mpr (hx.ne hij)) 2
      rw [hdist] at hp
      linarith only [pos_of_mul_pos_right hp (sq_nonneg R)]
    refine ⟨ht, le_of_eq ?_⟩
    have h6 : (dist (x i) (x j) ^ 6)⁻¹ = b / (2-2*⟪u i, u j⟫)^3 := by
      rw [show dist (x i) (x j) ^ 6 = (dist (x i) (x j) ^ 2)^3 by ring,
        hdist, mul_pow, ← pow_mul, mul_inv, div_eq_mul_inv]
    dsimp only [F]
    rw [h6]
  obtain ⟨hscale, hdir⟩ := tight_angular s hs u hu b hb F hdiag
    (lj_shell_first x c R hR heq hforce) hpair he
  constructor
  · have h := congrArg (fun v : ℝ => v⁻¹) hscale
    norm_num [b] at h
    exact h
  intro i j hic hjc hij
  have hi : i ∈ s := mem_erase.mpr ⟨hic, mem_univ i⟩
  have hj : j ∈ s := mem_erase.mpr ⟨hjc, mem_univ j⟩
  rw [hdist i hi j hj]
  rcases hdir i hi j hj hij with hm | hm
  · left
    rw [hm]
    ring
  right
  have hsq : (1 / Real.sqrt 5)^2 = (1:ℝ)/5 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hz : (⟪u i, u j⟫ - 1/Real.sqrt 5) * (⟪u i, u j⟫ + 1/Real.sqrt 5) = 0 := by
    nlinarith only [hm, hsq]
  rcases mul_eq_zero.mp hz with h | h
  · left
    rw [sub_eq_zero.mp h]
    ring
  · right
    rw [show ⟪u i, u j⟫ = -(1/Real.sqrt 5) by linarith only [h]]
    ring

end LJ13Plus

/-!
# Rigidity of a twelve-point icosahedral shell

This geometric step uses only the definitions of the LJ13 problem.
It gives a distance-preserving relabeling whenever the shell radius is R
and each squared shell distance is R² times 4 or 2 ± 2/√5.

Normalize to unit vectors. A choice of four distinct unoriented lines
contains an oriented triple with every mutual inner product 1/√5.
The alternative would give a squared norm 4 − 12/√5 < 0.
Three inner products with the resulting basis determine every vector.
They take only the thirteen patterns exhibited by the reference cluster.
-/

namespace LJ13Unique

open OMA.S_lennard_jones_cluster_ground_state
open scoped RealInnerProductSpace

/- Three unit vectors with pairwise inner product 1/√5 form a basis.
   The inverse of their Gram matrix gives a formula for any inner product
   in terms of three scalar projections. -/

noncomputable def p : ℝ := 1 / Real.sqrt 5

lemma p_bounds : 1/3 < p ∧ p < 1 := by
  have h5 : (0:ℝ) < Real.sqrt 5 := by positivity
  have hl : 1 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hu : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨(lt_div_iff₀ h5).mpr (by linarith), (div_lt_iff₀ h5).mpr (by linarith)⟩

lemma p_sq : p ^ 2 = 1 / 5 := by
  rw [p, div_pow, Real.sq_sqrt (by norm_num), one_pow]

structure Frame (A B C : E3) : Prop where
  aa : ⟪A,A⟫ = 1
  bb : ⟪B,B⟫ = 1
  cc : ⟪C,C⟫ = 1
  ab : ⟪A,B⟫ = p
  ac : ⟪A,C⟫ = p
  bc : ⟪B,C⟫ = p

variable {A B C : E3}

lemma Frame.spans (h : Frame A B C) :
    Submodule.span ℝ (Set.range ![A,B,C]) = ⊤ := by
  have hi : LinearIndependent ℝ ![A,B,C] := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    rw [Fin.sum_univ_three] at hf
    change f 0 • A + f 1 • B + f 2 • C = 0 at hf
    have ha := congrArg (fun v => ⟪v,A⟫) hf
    have hb := congrArg (fun v => ⟪v,B⟫) hf
    have hc := congrArg (fun v => ⟪v,C⟫) hf
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left,
      real_inner_comm A B, real_inner_comm A C, real_inner_comm B C,
      h.aa, h.bb, h.cc, h.ab, h.ac, h.bc] at ha hb hc
    have hs : f 0 + f 1 + f 2 = 0 := by
      apply (mul_eq_zero.mp (show (f 0 + f 1 + f 2)*(1+2*p) = 0 by
        linarith only [ha,hb,hc])).resolve_right
      linarith [p_bounds.1]
    have hf' : (1-p) * f i = 0 := by
      fin_cases i
      · exact (show (1-p)*f 0 = 0 by linear_combination ha - p * hs)
      · exact (show (1-p)*f 1 = 0 by linear_combination hb - p * hs)
      · exact (show (1-p)*f 2 = 0 by linear_combination hc - p * hs)
    exact (mul_eq_zero.mp hf').resolve_left (sub_pos.mpr p_bounds.2).ne'
  exact hi.span_eq_top_of_card_eq_finrank (by simp [E3, finrank_euclideanSpace])

noncomputable def projections (A B C X : E3) : ℝ × ℝ × ℝ :=
  (⟪X,A⟫, ⟪X,B⟫, ⟪X,C⟫)

noncomputable def gram (u v : ℝ × ℝ × ℝ) : ℝ :=
  (1+2*p)*(u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2) -
    p*(u.1+u.2.1+u.2.2)*(v.1+v.2.1+v.2.2)

lemma Frame.eval (h : Frame A B C) (X Y : E3) :
    (1-p)*(1+2*p)*⟪X,Y⟫ = gram (projections A B C X) (projections A B C Y) := by
  have hy : Y ∈ Submodule.span ℝ (Set.range ![A,B,C]) := by rw [h.spans]; trivial
  unfold gram projections
  induction hy using Submodule.span_induction with
  | mem y hy =>
    have hy' : y = A ∨ y = B ∨ y = C := by
      obtain ⟨i,rfl⟩ := hy
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hy' with hy'|hy'|hy' <;> subst y <;>
      simp only [real_inner_comm A B, real_inner_comm A C, real_inner_comm B C,
        h.aa, h.bb, h.cc, h.ab, h.ac, h.bc] <;> ring
  | zero => simp
  | add U V _ _ hu hv =>
    simp only [inner_add_right, inner_add_left]
    linear_combination hu + hv
  | smul a U _ hu =>
    simp only [real_inner_smul_right, real_inner_smul_left]
    linear_combination a * hu

lemma Frame.excludes (h : Frame A B C) {X : E3} (hx : ⟪X,X⟫ = 1)
    (h₁ : ⟪X,A⟫ = ⟪X,C⟫) (h₂ : ⟪X,B⟫ = ⟪X,C⟫)
    (h₃ : ⟪X,C⟫^2 = 1/5) : False := by
  have hh := h.eval X X
  simp only [gram, projections, hx, h₁, h₂] at hh
  have hz : (1-p)*((1+2*p)-3/5) = 0 := by
    linear_combination hh + 3*(1-p) * h₃
  exact (mul_pos (sub_pos.mpr p_bounds.2) (show 0 < (1+2*p)-3/5 by
    linarith [p_bounds.1])).ne' hz

end LJ13Unique

namespace LJ13Unique

open OMA.S_lennard_jones_cluster_ground_state
open scoped RealInnerProductSpace

/- A shell point determines a line, whose orientation may be chosen
   independently. Four distinct lines always contain three which can be
   oriented so that all three mutual products are positive. -/

structure Shell (f : Fin 13 → E3) : Prop where
  inj : Function.Injective f
  unit : ∀ i, f i ≠ 0 → ⟪f i,f i⟫ = 1
  angles : ∀ i j, f i ≠ 0 → f j ≠ 0 → f i ≠ f j → f i ≠ -f j →
    ⟪f i,f j⟫ = p ∨ ⟪f i,f j⟫ = -p

def Axis (f : Fin 13 → E3) (X : E3) : Prop :=
  ∃ i, f i ≠ 0 ∧ (X = f i ∨ X = -f i)

variable {f : Fin 13 → E3} {A B C : E3}

lemma Axis.neg (ha : Axis f A) : Axis f (-A) := by
  obtain ⟨i, hi, ha|ha⟩ := ha
  · exact ⟨i, hi, Or.inr (congrArg Neg.neg ha)⟩
  · exact ⟨i, hi, Or.inl (by rw [ha, neg_neg])⟩

lemma Axis.unit (ha : Axis f A) (h : Shell f) : ⟪A,A⟫ = 1 := by
  obtain ⟨i, hi, ha|ha⟩ := ha
  · rw [ha, h.unit _ hi]
  · rw [ha, inner_neg_neg, h.unit _ hi]

lemma Axis.angles (ha : Axis f A) (hb : Axis f B) (h : Shell f)
    (h₁ : A ≠ B) (h₂ : A ≠ -B) : ⟪A,B⟫ = p ∨ ⟪A,B⟫ = -p := by
  obtain ⟨i, hi, ha⟩ := ha
  obtain ⟨j, hj, hb⟩ := hb
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> subst A B
  · exact h.angles i j hi hj h₁ h₂
  · rw [neg_neg] at h₂
    rw [inner_neg_right]
    rcases h.angles i j hi hj h₂ h₁ with hz|hz <;> simp [hz]
  · rw [inner_neg_left]
    rcases h.angles i j hi hj (fun e => h₂ (congrArg Neg.neg e))
      (fun e => h₁ (neg_eq_iff_eq_neg.mpr e)) with hz|hz <;> simp [hz]
  · rw [inner_neg_neg]
    exact h.angles i j hi hj (fun e => h₁ (congrArg Neg.neg e))
      (fun e => h₂ (congrArg Neg.neg e))

lemma Shell.avoid (h : Shell f) (g : Fin 7 → E3) : ∃ i, ∀ j, f i ≠ g j := by
  by_contra! hs
  choose q hq using hs
  have hi : Function.Injective q := by
    intro i j he
    apply h.inj
    rw [hq i, hq j, he]
  have hh := Fintype.card_le_of_injective q hi
  simp at hh

lemma Shell.further (h : Shell f) (ha : Axis f A) (B C : E3) :
    ∃ U, Axis f U ∧ ⟪A,U⟫ = p ∧ U ≠ B ∧ U ≠ -B ∧ U ≠ C ∧ U ≠ -C := by
  obtain ⟨i, hi⟩ := h.avoid ![0,A,-A,B,-B,C,-C]
  have hu : Axis f (f i) := ⟨i,hi 0, Or.inl rfl⟩
  rcases hu.angles ha h (hi 1) (hi 2) with hh|hh
  · exact ⟨f i, hu, (real_inner_comm _ _).trans hh, hi 3, hi 4, hi 5, hi 6⟩
  · refine ⟨-f i, hu.neg, ?_, ?_, ?_, ?_, ?_⟩
    · rw [inner_neg_right, real_inner_comm, hh, neg_neg]
    · exact fun e => hi 4 (neg_eq_iff_eq_neg.mp e)
    · exact fun e => hi 3 (neg_injective e)
    · exact fun e => hi 6 (neg_eq_iff_eq_neg.mp e)
    · exact fun e => hi 5 (neg_injective e)

lemma Shell.frame (h : Shell f) :
    ∃ A B C, Axis f A ∧ Axis f B ∧ Axis f C ∧ Frame A B C := by
  obtain ⟨i, hi⟩ := h.avoid (fun _ => 0)
  let A := f i
  have ha : Axis f A := ⟨i, hi 0, Or.inl rfl⟩
  obtain ⟨B, hb, hab, _⟩ := h.further ha A A
  obtain ⟨C, hc, hac, hcb, hcb', _⟩ := h.further ha B A
  obtain ⟨D, hd, had, hdb, hdb', hdc, hdc'⟩ := h.further ha B C
  rcases hc.angles hb h hcb hcb' with h₁|h₁
  · exact ⟨A,C,B,ha,hc,hb,ha.unit h,hc.unit h,hb.unit h,hac,hab,h₁⟩
  rcases hd.angles hb h hdb hdb' with h₂|h₂
  · exact ⟨A,D,B,ha,hd,hb,ha.unit h,hd.unit h,hb.unit h,had,hab,h₂⟩
  rcases hd.angles hc h hdc hdc' with h₃|h₃
  · exact ⟨A,D,C,ha,hd,hc,ha.unit h,hd.unit h,hc.unit h,had,hac,h₃⟩
  have ht : 0 ≤ ⟪B+C+D-A,B+C+D-A⟫ := real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_comm A B, real_inner_comm A C, real_inner_comm A D,
    real_inner_comm C B, real_inner_comm D B, real_inner_comm D C,
    ha.unit h, hb.unit h, hc.unit h, hd.unit h, hab, hac, had, h₁, h₂, h₃] at ht
  linarith only [ht, p_bounds.1]

end LJ13Unique

namespace LJ13Unique

open OMA.S_lennard_jones_cluster_ground_state
open scoped RealInnerProductSpace

/- Projections of the reference vertices onto the directions of vertices
   1, 5 and 9, using the indexing of the thirteen-point cluster. -/

def table (u v : ℝ) : Fin 13 → ℝ × ℝ × ℝ :=
  ![(0,0,0), (u,v,v), (-v,v,-v), (v,-v,v), (-u,-v,-v),
    (v,u,v), (-v,-v,v), (v,v,-v), (-v,-u,-v),
    (v,v,u), (-v,v,v), (v,-v,-v), (-v,-v,-u)]

lemma table_smul (d u v : ℝ) (i : Fin 13) :
    (d*(table u v i).1, d*(table u v i).2.1, d*(table u v i).2.2) =
      table (d*u) (d*v) i := by
  fin_cases i <;> simp [table]

lemma phi_square : phi ^ 2 = phi + 1 := by
  unfold phi
  linear_combination (1/4) * (Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num))

set_option maxHeartbeats 3500000 in
lemma vertex_signature (i : Fin 12) :
    projections (icoVertex 0) (icoVertex 4) (icoVertex 8) (icoVertex i) =
      table (1+phi^2) phi i.succ := by
  have hp : phi * phi = phi + 1 := by rw [← sq, phi_square]
  let dots (x y z : ℝ) := (y+phi*z,x+phi*y,z+phi*x)
  have hu (X : E3) : projections (icoVertex 0) (icoVertex 4) (icoVertex 8) X =
      dots (X 0) (X 1) (X 2) := by
    have eq (Y : E3) : ⟪X,Y⟫ = Y 0 * X 0 + Y 1 * X 1 + Y 2 * X 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp
    rw [projections, eq, eq, eq]
    change (0 * X 0 + 1 * X 1 + phi * X 2, 1 * X 0 + phi * X 1 + 0 * X 2,
      phi * X 0 + 0 * X 1 + 1 * X 2) = _
    simp [dots, add_comm]
  rw [hu]
  fin_cases i
  · change dots 0 1 phi = (1+phi^2,phi,phi)
    simp [dots, hp, phi_square]
  · change dots 0 1 (-phi) = (-phi,phi,-phi)
    simp [dots, hp]
  · change dots 0 (-1) phi = (phi,-phi,phi)
    simp [dots, hp]
  · change dots 0 (-1) (-phi) = (-(1+phi^2),-phi,-phi)
    simp [dots, hp, phi_square]
    ring
  · change dots 1 phi 0 = (phi,1+phi^2,phi)
    simp [dots, hp, phi_square]
  · change dots 1 (-phi) 0 = (-phi,-phi,phi)
    simp [dots, hp]
  · change dots (-1) phi 0 = (phi,phi,-phi)
    simp [dots, hp]
  · change dots (-1) (-phi) 0 = (-phi,-(1+phi^2),-phi)
    simp [dots, hp, phi_square]
    ring
  · change dots phi 0 1 = (phi,phi,1+phi^2)
    simp [dots, hp, phi_square]
  · change dots phi 0 (-1) = (-phi,phi,phi)
    simp [dots, hp]
  · change dots (-phi) 0 1 = (phi,-phi,-phi)
    simp [dots, hp]
  · change dots (-phi) 0 (-1) = (-phi,-phi,-(1+phi^2))
    simp [dots, hp, phi_square]
    ring

noncomputable def model : Fin 13 → E3 := icoCluster 1

lemma model_scale (r : ℝ) (i : Fin 13) : icoCluster r i = r • model i := by
  induction i using Fin.cases with
  | zero => simp [model, icoCluster]
  | succ i =>
    rw [model, icoCluster, icoCluster, Fin.cons_succ, Fin.cons_succ, smul_smul]
    congr 1
    ring

lemma model_signature (i : Fin 13) :
    projections (model 1) (model 5) (model 9) (model i) = table 1 p i := by
  induction i using Fin.cases with
  | zero =>
    have h0 : model 0 = 0 := rfl
    rw [h0, projections, inner_zero_left, inner_zero_left, inner_zero_left]
    rfl
  | succ i =>
    let q : ℝ := 1 / Real.sqrt (1+phi^2)
    have hd : 0 < 1+phi^2 := by positivity
    have h1 : q^2*(1+phi^2) = 1 := by
      rw [show q^2 = 1/(1+phi^2) by
        unfold q; rw [div_pow, one_pow, Real.sq_sqrt hd.le]]
      exact one_div_mul_cancel hd.ne'
    have h2 : q^2*phi = p := by
      have hr : 0 < Real.sqrt 5 := by positivity
      have he : phi * Real.sqrt 5 = 1+phi^2 := by
        rw [phi_square]
        unfold phi
        linear_combination (1/2)* (Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num))
      rw [p, eq_div_iff hr.ne', mul_assoc, he, h1]
    change projections (q • icoVertex 0) (q • icoVertex 4) (q • icoVertex 8)
      (q • icoVertex i) = table 1 p i.succ
    have h := vertex_signature i
    have h' := congrArg (fun t : ℝ × ℝ × ℝ => (q^2*t.1, q^2*t.2.1, q^2*t.2.2)) h
    rw [table_smul, h1, h2] at h'
    simp only [projections, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      ← sq] at h' ⊢
    exact h'

lemma model_frame : Frame (model 1) (model 5) (model 9) := by
  have h1 : ⟪model 1,model 1⟫ = 1 ∧ ⟪model 1,model 5⟫ = p ∧ ⟪model 1,model 9⟫ = p := by
    simpa [projections, table] using model_signature 1
  have h5 : ⟪model 5,model 1⟫ = p ∧ ⟪model 5,model 5⟫ = 1 ∧ ⟪model 5,model 9⟫ = p := by
    simpa [projections, table] using model_signature 5
  have h9 : ⟪model 9,model 9⟫ = 1 := congrArg (fun t => t.2.2) (model_signature 9)
  exact ⟨h1.1,h5.2.1,h9,h1.2.1,h1.2.2,h5.2.2⟩

end LJ13Unique

namespace LJ13Unique

open OMA.S_lennard_jones_cluster_ground_state
open scoped RealInnerProductSpace

variable {f : Fin 13 → E3} {A B C : E3}

/- Any unit vector on a new line has three entries ±p. The two
   constant sign patterns are ruled out by its squared norm. -/
lemma match_vector (fr : Frame A B C) (h : Shell f)
    (ha : Axis f A) (hb : Axis f B) (hc : Axis f C) (i : Fin 13) :
    ∃ j, projections A B C (f i) = table 1 p j := by
  by_cases hz : f i = 0
  · refine ⟨0, ?_⟩
    rw [hz, projections, inner_zero_left, inner_zero_left, inner_zero_left]
    rfl
  by_cases ea : f i = A
  · refine ⟨1, ?_⟩
    rw [ea, projections, fr.aa, fr.ab, fr.ac]
    rfl
  by_cases na : f i = -A
  · refine ⟨4, ?_⟩
    simp only [na, projections, inner_neg_left, fr.aa, fr.ab, fr.ac]
    rfl
  by_cases eb : f i = B
  · refine ⟨5, ?_⟩
    rw [eb, projections, real_inner_comm A B, fr.ab, fr.bb, fr.bc]
    rfl
  by_cases nb : f i = -B
  · refine ⟨8, ?_⟩
    simp only [nb, projections, inner_neg_left, real_inner_comm A B, fr.ab, fr.bb, fr.bc]
    rfl
  by_cases ec : f i = C
  · refine ⟨9, ?_⟩
    rw [ec, projections, real_inner_comm A C, real_inner_comm B C, fr.ac, fr.bc, fr.cc]
    rfl
  by_cases nc : f i = -C
  · refine ⟨12, ?_⟩
    simp only [nc, projections, inner_neg_left, real_inner_comm A C, real_inner_comm B C,
      fr.ac, fr.bc, fr.cc]
    rfl
  have hi : Axis f (f i) := ⟨i, hz, Or.inl rfl⟩
  rcases hi.angles ha h ea na with ax|ax <;>
    rcases hi.angles hb h eb nb with bx|bx <;>
    rcases hi.angles hc h ec nc with cx|cx
  · exact (fr.excludes (h.unit _ hz) (ax.trans cx.symm) (bx.trans cx.symm)
      (by rw [cx, p_sq])).elim
  · exact ⟨7, by rw [projections,ax,bx,cx]; rfl⟩
  · exact ⟨3, by rw [projections,ax,bx,cx]; rfl⟩
  · exact ⟨11, by rw [projections,ax,bx,cx]; rfl⟩
  · exact ⟨10, by rw [projections,ax,bx,cx]; rfl⟩
  · exact ⟨2, by rw [projections,ax,bx,cx]; rfl⟩
  · exact ⟨6, by rw [projections,ax,bx,cx]; rfl⟩
  · exact (fr.excludes (h.unit _ hz) (ax.trans cx.symm) (bx.trans cx.symm)
      (by rw [cx, neg_sq, p_sq])).elim

lemma Shell.match_model (h : Shell f) :
    ∃ e : Equiv.Perm (Fin 13), ∀ i j, dist (f i) (f j) = dist (model (e i)) (model (e j)) := by
  obtain ⟨A, B, C, ha, hb, hc, fr⟩ := h.frame
  choose e he using match_vector fr h ha hb hc
  have hp (i j) : ⟪f i, f j⟫ = ⟪model (e i), model (e j)⟫ := by
    have hs : 0 < (1-p)*(1+2*p) :=
      mul_pos (sub_pos.mpr p_bounds.2) (by linarith [p_bounds.1])
    apply mul_left_cancel₀ hs.ne'
    rw [fr.eval, model_frame.eval, he, he, model_signature, model_signature]
  have hd (i j) : dist (f i) (f j) = dist (model (e i)) (model (e j)) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real]
    simp only [← real_inner_self_eq_norm_sq, hp]
  have hinj : Function.Injective e := by
    intro i j hij
    apply h.inj
    exact dist_eq_zero.mp (by rw [hd, hij, dist_self])
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp hinj), hd⟩

end LJ13Unique

namespace LJ13Unique

open OMA.S_lennard_jones_cluster_ground_state
open scoped RealInnerProductSpace

/-- The distance assumptions on a twelve-point shell force precisely
    the complete distance matrix of a regular icosahedron and its center. -/
theorem rigid_ico (x : Fin 13 → E3) (hx : Function.Injective x) (c : Fin 13)
    (R : ℝ) (hR : 0 < R)
    (hr : ∀ i, i ≠ c → dist (x c) (x i) = R)
    (hd : ∀ i j, i ≠ c → j ≠ c → i ≠ j →
      dist (x i) (x j)^2 = 4*R^2 ∨
      dist (x i) (x j)^2 = (2-2/Real.sqrt 5)*R^2 ∨
      dist (x i) (x j)^2 = (2+2/Real.sqrt 5)*R^2) :
    ∃ e : Equiv.Perm (Fin 13), ∀ i j,
      dist (x i) (x j) = dist (icoCluster R (e i)) (icoCluster R (e j)) := by
  let f := fun i => R⁻¹ • (x i - x c)
  have hf (i j) : dist (f i) (f j) = dist (x i) (x j) / R := by
    rw [dist_eq_norm, dist_eq_norm]
    unfold f
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), div_eq_inv_mul]
  have hf0 : f c = 0 := by simp [f]
  have hne {i} (hi : f i ≠ 0) : i ≠ c := by rintro rfl; exact hi hf0
  have hn {i} (hi : f i ≠ 0) : ‖f i‖ = 1 := by
    rw [← dist_zero_left, ← hf0, hf, hr i (hne hi), div_self hR.ne']
  have hs : Shell f := by
    constructor
    · intro i j he
      apply hx
      have h0 := hf i j
      rw [he, dist_self] at h0
      exact dist_eq_zero.mp (by simpa using (div_eq_iff hR.ne').mp h0.symm)
    · intro i hi
      rw [real_inner_self_eq_norm_sq, hn hi, one_pow]
    · intro i j hi hj hij hneg
      have hsq : dist (x i) (x j)^2 / R^2 = 2-2*⟪f i,f j⟫ := by
        rw [← div_pow, ← hf, dist_eq_norm, norm_sub_sq_real, hn hi, hn hj]
        ring
      have hnij : i ≠ j := fun he => hij (congrArg f he)
      rcases hd i j (hne hi) (hne hj) hnij with h|h|h <;>
        rw [h, mul_div_cancel_right₀ _ (pow_ne_zero _ hR.ne')] at hsq
      · exfalso
        apply hneg
        apply eq_neg_of_add_eq_zero_left
        apply norm_eq_zero.mp
        apply sq_eq_zero_iff.mp
        rw [norm_add_sq_real, hn hi, hn hj]
        linarith only [hsq]
      · left
        unfold p
        linear_combination (1/2) * hsq
      · right
        unfold p
        linear_combination (1/2) * hsq
  obtain ⟨e,he⟩ := hs.match_model
  refine ⟨e, fun i j => ?_⟩
  rw [model_scale, model_scale, dist_eq_norm (R • model (e i)), ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_of_pos hR, ← dist_eq_norm, ← he, hf,
    mul_div_cancel₀ _ hR.ne']

end LJ13Unique

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset
open scoped RealInnerProductSpace

/-- Match a finite family with the same Gram matrix by adding one
    reflection at a time. The new reflection fixes old matches. -/
lemma gram_align (x y : Fin 13 → E3)
    (hn : ∀ i, ‖x i‖ = ‖y i‖)
    (hg : ∀ i j, ⟪x i,x j⟫ = ⟪y i,y j⟫) (s : Finset (Fin 13)) :
    ∃ e : E3 ≃ₗᵢ[ℝ] E3, ∀ i ∈ s, e (x i) = y i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ E3, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨e,he⟩ := ih
    let V := (ℝ ∙ (e (x a) - y a))ᗮ
    refine ⟨e.trans V.reflection, fun i hi => ?_⟩
    change V.reflection (e (x i)) = y i
    rcases mem_insert.mp hi with h | h
    · subst i
      exact Submodule.reflection_sub ((e.norm_map _).trans (hn a))
    rw [he i h]
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, sub_eq_zero]
    calc
      _ = ⟪e (x a),e (x i)⟫ := by rw [he i h]
      _ = ⟪x a,x i⟫ := e.inner_map_map _ _
      _ = _ := hg a i

/-- A matching of all pair distances is realized by one ambient
    Euclidean isometry. Degenerate affine spans are allowed. -/
lemma distances_align (x y : Fin 13 → E3)
    (h : ∀ i j, dist (x i) (x j) = dist (y i) (y j)) :
    ∃ T : E3 ≃ᵃⁱ[ℝ] E3, ∀ i, T (x i) = y i := by
  let X := fun i => x i - x 0
  let Y := fun i => y i - y 0
  have hn (i) : ‖X i‖ = ‖Y i‖ := by
    simpa only [X,Y,dist_eq_norm] using h i 0
  have hg (i j) : ⟪X i,X j⟫ = ⟪Y i,Y j⟫ := by
    have d : ‖X i - X j‖ = ‖Y i - Y j‖ := by
      simpa only [X,Y,sub_sub_sub_cancel_right,dist_eq_norm] using h i j
    have dd := congrArg (fun z : ℝ => z^2) d
    rw [norm_sub_sq_real (X i) (X j), norm_sub_sq_real (Y i) (Y j), hn i, hn j] at dd
    linarith only [dd]
  obtain ⟨e,he⟩ := gram_align X Y hn hg univ
  refine ⟨((AffineIsometryEquiv.vaddConst ℝ (x 0)).symm.trans
    e.toAffineIsometryEquiv).trans (AffineIsometryEquiv.vaddConst ℝ (y 0)), fun i => ?_⟩
  change e (X i) + y 0 = y i
  rw [he i (mem_univ i)]
  exact sub_add_cancel _ _

end LJ13Plus

namespace LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open Finset

/-- Relabeling and isometries preserve the sum of the 78 unordered terms. -/
theorem energy_congr (x y : Fin 13 → E3) (e : Equiv.Perm (Fin 13))
    (h : ∀ i j, dist (x i) (x j) = dist (y (e i)) (y (e j))) :
    energy x = energy y := by
  rw [lj_double_energy x, lj_double_energy y]
  let F := fun i j => 4 * (((dist (y i) (y j) ^ 6)⁻¹)^2 - (dist (y i) (y j) ^ 6)⁻¹)
  simp_rw [h]
  have H : (∑ i, ∑ j, F (e i) (e j)) = ∑ i, ∑ j, F i j := by
    calc
      _ = ∑ i, ∑ j, F (e i) j := sum_congr rfl fun i _ => Equiv.sum_comp e (F (e i))
      _ = _ := Equiv.sum_comp e (fun i => ∑ j, F i j)
  exact congrArg (fun z : ℝ => z/2) H

theorem minimizer_iff_energy (x : Fin 13 → E3) (hx : Function.Injective x) :
    (∀ y : Fin 13 → E3, Function.Injective y → energy x ≤ energy y) ↔
    energy x = -(287282/6481 : ℝ) := by
  refine ⟨fun h => (min_shell x hx h).1, fun he y hy => ?_⟩
  rw [he]
  exact ground_lower y hy

/-- Every ground state of the free thirteen-particle cluster is a copy
    of the optimal regular icosahedron and its center. The ambient map
    is a single bijective affine isometry of all of real three-space. -/
theorem equality_iff (x : Fin 13 → E3) (hx : Function.Injective x) :
    energy x = -(287282/6481 : ℝ) ↔
    ∃ (e : Equiv.Perm (Fin 13)) (T : E3 ≃ᵃⁱ[ℝ] E3),
      ∀ i, x i = T (icoCluster radius (e i)) := by
  constructor
  · intro he
    have hmin := (minimizer_iff_energy x hx).mpr he
    obtain ⟨_,c,R,hR,hr⟩ := min_shell x hx hmin
    obtain ⟨h6, hd⟩ := lj_shell_equal x hx c R hR hr he (lj_forces x hx hmin c)
    have hRr : R = radius :=
      (pow_left_inj₀ hR.le radius_pos.le (by decide : (6 : ℕ) ≠ 0)).mp (h6.trans radius_six.symm)
    subst R
    obtain ⟨e,H⟩ := LJ13Unique.rigid_ico x hx c radius hR hr hd
    obtain ⟨T,hT⟩ := distances_align (fun i => icoCluster radius (e i)) x
      (fun i j => (H i j).symm)
    exact ⟨e,T,fun i => (hT i).symm⟩
  · rintro ⟨e,T,H⟩
    refine (energy_congr x (icoCluster radius) e ?_).trans ico_ground
    intro i j
    rw [H i,H j]
    exact T.dist_map _ _

theorem unique_ground_state (x : Fin 13 → E3) (hx : Function.Injective x) :
    (∀ y : Fin 13 → E3, Function.Injective y → energy x ≤ energy y) ↔
    ∃ (e : Equiv.Perm (Fin 13)) (T : E3 ≃ᵃⁱ[ℝ] E3),
      ∀ i, x i = T (icoCluster ((19443/12128 : ℝ) ^ ((6:ℝ)⁻¹)) (e i)) :=
  (minimizer_iff_energy x hx).trans (equality_iff x hx)

end LJ13Plus

open OMA.S_lennard_jones_cluster_ground_state
open LJ13Plus

theorem OMA.solution : type_of% @OMA.S_lennard_jones_cluster_ground_state.main := by
  refine ⟨radius, radius_pos, ?_⟩
  apply (unique_ground_state (icoCluster radius) (ico_injective radius radius_pos)).mpr
  exact ⟨Equiv.refl (Fin 13), AffineIsometryEquiv.refl ℝ E3, fun _ => rfl⟩
