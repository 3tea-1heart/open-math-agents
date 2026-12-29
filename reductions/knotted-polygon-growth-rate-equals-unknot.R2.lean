import OMAStatements.S_knotted_polygon_growth_rate_equals_unknot

-- Reduction knotted-polygon-growth-rate-equals-unknot.R2
-- Credit: @evdimitrov99-coder

/-!
# Sparse changes of edge directions

A rooted oriented lattice polygon is determined by its word of unit directions.
For a family of polygons within Hamming radius r of an unknot of the same
length n, the count is at most U(n) * (1 + 5*t)^n / t^r for every 0 < t ≤ 1.
The comparison unknots may vary freely, with no bound on multiplicities.

Thus it suffices to find a subfamily of relative size at least 2^(-r)
at distance at most r from the unknots, for some r = o(n). Changing two
directions may translate an arbitrarily long strand. This condition does
not require a short arc carrying a local knot or even typical repairability.
H1 strengthens the lower bound of Soteros, Sumners and Whittington (1992)
to a fixed Hamming neighborhood. With H1 alone, sparse_rate gives the exact
growth rate inside any sublinear radius eventually at least the perimeter
of q plus one. H2 asks for the population share of such neighborhoods.
The conclusion concerns the full lattice.
-/

namespace OMA.R_knotted_polygon_growth_rate_equals_unknot_R2

open Filter Topology Finset OMA.S_knotted_polygon_growth_rate_equals_unknot

/-- Compare two joins along the same edge, inserting either q or an unknotted
rectangle of the same perimeter. Both joined words agree off the insertion. -/
def H1 : Prop :=
  ∀ (n₀ : ℕ) (q : Fin n₀ → Fin 3 → ℤ), q ∈ polygons n₀ →
    Even n₀ ∧ ∀ n : ℕ, knotCount n square ≤ 4 * {w ∈ polygons (n + n₀) | AmbientIsotopic (curve w) (curve q) ∧
        ∃ u ∈ polygons (n + n₀), AmbientIsotopic (curve u) (curve square) ∧
          hammingDist (fun j => w (finRotate (n + n₀) j) - w j)
            (fun j => u (finRotate (n + n₀) j) - u j) ≤ n₀ + 1}.ncard

/-- A subexponentially large fraction admits sparse repairs in direction space.
The budget r can absorb both the number of edits and the log loss in population. -/
def H2 : Prop :=
  ∀ (n₀ : ℕ) (q : Fin n₀ → Fin 3 → ℤ), q ∈ polygons n₀ →
    ∃ r : ℕ → ℕ, Tendsto (fun k : ℕ => (r k : ℝ) / (2 * (k : ℝ))) atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∃ s : Finset (Fin (2 * k) → Fin 3 → ℤ),
        knotCount (2 * k) q ≤ 2 ^ r k * s.card ∧
        ∀ w ∈ s, w ∈ polygons (2 * k) ∧ AmbientIsotopic (curve w) (curve q) ∧
          ∃ u ∈ polygons (2 * k), AmbientIsotopic (curve u) (curve square) ∧
            hammingDist (fun i => w (finRotate (2 * k) i) - w i)
              (fun i => u (finRotate (2 * k) i) - u i) ≤ r k

/-- The root fixes the translation of the direction word. -/
lemma direction_injective {n : ℕ} :
    Set.InjOn (fun w : Fin n → Fin 3 → ℤ => fun i => w (finRotate n i) - w i) (polygons n) := by
  intro w hw v hv he
  funext i
  have hn := hw.1
  suffices ∀ j : ℕ, ∀ h : j < n, w ⟨j, h⟩ = v ⟨j, h⟩ from this i i.isLt
  intro j
  induction j with
  | zero =>
    intro h
    exact (hw.2.2.1 ⟨0,h⟩ rfl).trans (hv.2.2.1 ⟨0,h⟩ rfl).symm
  | succ j ih =>
    intro hj
    have hj' : j < n := by omega
    have e : finRotate n ⟨j,hj'⟩ = ⟨j+1,hj⟩ := by
      have : NeZero n := ⟨by omega⟩
      rw [finRotate_apply]
      ext
      change (j + (1 : Fin n).val) % n = j + 1
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hj]
    have h := congrFun he ⟨j,hj'⟩
    dsimp only at h
    rw [e, ih hj'] at h
    exact sub_left_inj.mp h

/-- Six possible unit steps. Only injectivity on actual steps is needed. -/
lemma six_steps :
    ∃ f : (Fin 3 → ℤ) → Fin 3 × Bool, ∀ x y u v : Fin 3 → ℤ,
      Adjacent x y → Adjacent u v → f (y - x) = f (v - u) → y - x = v - u := by
  let g : Fin 3 × Bool → Fin 3 → ℤ := fun p j =>
    if j = p.1 then (if p.2 then 1 else -1) else 0
  have cover : ∀ x y : Fin 3 → ℤ, Adjacent x y → y - x ∈ Set.range g := by
    intro x y h
    have hex : ∃ i : Fin 3, |x i - y i| = 1 := by
      simp only [Adjacent, Fin.sum_univ_three] at h
      have a := abs_nonneg (x 0 - y 0)
      have b := abs_nonneg (x 1 - y 1)
      have c := abs_nonneg (x 2 - y 2)
      by_cases h0 : |x 0 - y 0| = 1
      · exact ⟨0,h0⟩
      by_cases h1 : |x 1 - y 1| = 1
      · exact ⟨1,h1⟩
      exact ⟨2, by omega⟩
    obtain ⟨i,hi⟩ := hex
    refine ⟨(i,decide (x i < y i)), ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      simp only [g, if_true, decide_eq_true_eq, Pi.sub_apply]
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hi with ha | ha <;> split <;> omega
    · have hle : |x i - y i| + |x j - y j| ≤ ∑ a, |x a - y a| := by
        have hsub : ({i,j} : Finset (Fin 3)) ⊆ univ := subset_univ _
        simpa [Ne.symm hj] using sum_le_sum_of_subset_of_nonneg (f := fun a => |x a - y a|)
          hsub (fun a _ _ => abs_nonneg _)
      unfold Adjacent at h
      simp only [g, if_neg hj, Pi.sub_apply]
      have hz : |x j - y j| = 0 := by have := abs_nonneg (x j - y j); omega
      have := abs_eq_zero.mp hz
      omega
  refine ⟨Function.invFun g, fun x y u v h₁ h₂ e => ?_⟩
  have h := congrArg g e
  rwa [Function.invFun_eq (cover x y h₁), Function.invFun_eq (cover u v h₂)] at h

/-- Exact generating polynomial for distances from a word, including words
which do not describe polygons. -/
lemma sparse_weight {n : ℕ} (x : Fin n → Fin 3 × Bool) (t : ℝ) :
    ∑ y : Fin n → Fin 3 × Bool, t ^ hammingDist y x = (1 + 5*t)^n := by
  let f : Fin n → Fin 3 × Bool → ℝ := fun i a => if a ≠ x i then t else 1
  have hrow (i : Fin n) : ∑ a, f i a = 1 + 5*t := by
    have he (a : Fin 3 × Bool) : f i a = t + (if a = x i then 1 - t else 0) := by
      by_cases h : a = x i <;> simp [h, f]
    simp_rw [he]
    rw [sum_add_distrib]
    simp
    ring
  calc
    _ = ∑ y : Fin n → Fin 3 × Bool, ∏ i, f i (y i) := by
      refine sum_congr rfl fun y _ => ?_
      simp only [f, hammingDist, ← prod_filter, prod_const]
    _ = ∏ i, ∑ a, f i a := (Fintype.prod_sum f).symm
    _ = _ := by simp [hrow]

lemma poly_finite (n : ℕ) : (polygons n).Finite := by
  obtain ⟨f, hf⟩ := six_steps
  let code : (Fin n → Fin 3 → ℤ) → Fin n → Fin 3 × Bool := fun w i => f (w (finRotate n i) - w i)
  have hc : Set.InjOn code (polygons n) := by
    intro w hw v hv he
    apply direction_injective hw hv
    funext j
    exact hf _ _ _ _ (hw.2.2.2 j) (hv.2.2.2 j) (congrFun he j)
  exact Set.Finite.of_injOn (Set.mapsTo_univ code _) hc (Set.finite_univ)

/-- The factor 5 counts the possible replacements of one letter.
Summing weights avoids any uniformity assumption on the choice of repairs. -/
lemma ball_bound {n r : ℕ} (s : Finset (Fin n → Fin 3 → ℤ))
    (hs : ∀ w ∈ s, w ∈ polygons n ∧
      ∃ u ∈ polygons n, AmbientIsotopic (curve u) (curve square) ∧
        hammingDist (fun i => w (finRotate n i) - w i) (fun i => u (finRotate n i) - u i) ≤ r)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (s.card : ℝ) * t ^ r ≤ (knotCount n square : ℝ) * (1 + 5*t)^n := by
  classical
  obtain ⟨f, hf⟩ := six_steps
  let code : (Fin n → Fin 3 → ℤ) → Fin n → Fin 3 × Bool := fun w i => f (w (finRotate n i) - w i)
  have hc : Set.InjOn code (polygons n) := by
    intro w hw v hv he
    apply direction_injective hw hv
    funext j
    exact hf _ _ _ _ (hw.2.2.2 j) (hv.2.2.2 j) (congrFun he j)
  have hp := poly_finite n
  let U := {u ∈ polygons n | AmbientIsotopic (curve u) (curve square)}
  have hu : U.Finite := hp.subset (Set.sep_subset _ _)
  let b := hu.toFinset
  have hb : b.card = knotCount n square := (Set.ncard_eq_toFinset_card U hu).symm
  have hinj : Set.InjOn code (↑s : Set (Fin n → Fin 3 → ℤ)) :=
    hc.mono fun w hw => (hs w hw).1
  calc
    _ = ∑ _w ∈ s, t ^ r := by simp
    _ ≤ ∑ w ∈ s, ∑ u ∈ b, t ^ hammingDist (code w) (code u) := by
      refine sum_le_sum fun w hw => ?_
      obtain ⟨_,u,hu₁,hu₂,hd⟩ := hs w hw
      have hub : u ∈ b := hu.mem_toFinset.mpr ⟨hu₁,hu₂⟩
      have he : hammingDist (code w) (code u) ≤ r :=
        (hammingDist_comp_le_hammingDist (fun _ => f)
          (x := fun i => w (finRotate n i) - w i)
          (y := fun i => u (finRotate n i) - u i)).trans hd
      exact (pow_le_pow_of_le_one ht.le ht' he).trans
        (single_le_sum (f := fun z => t ^ hammingDist (code w) (code z))
          (fun _ _ => by positivity) hub)
    _ = ∑ u ∈ b, ∑ w ∈ s, t ^ hammingDist (code w) (code u) := sum_comm
    _ ≤ ∑ _u ∈ b, (1 + 5*t)^n := by
      refine sum_le_sum fun u _ => ?_
      rw [← sparse_weight (code u) t]
      have h := sum_le_sum_of_subset_of_nonneg
        (f := fun y => t ^ hammingDist y (code u)) (subset_univ (s.image code))
        (fun _ _ _ => by positivity)
      rw [sum_image hinj] at h
      exact h
    _ = _ := by simp [hb]

/-- Take roots before sending the weight parameter down to zero. -/
lemma root_bound {a b c r n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (ha : a ≤ 2 ^ r * c) (hb : (c : ℝ) * t ^ r ≤ (b : ℝ) * (1 + 5*t)^n) :
    (a : ℝ) ^ (1 / (n : ℝ)) ≤
      (2/t) ^ ((r : ℝ) / (n : ℝ)) * (b : ℝ) ^ (1 / (n : ℝ)) * (1 + 5*t) := by
  have ha' : (a : ℝ) ≤ (2 : ℝ) ^ r * c := by exact_mod_cast ha
  have hh : (a : ℝ) ≤ (2/t)^r * b * (1 + 5*t)^n := by
    calc
      _ ≤ (2 : ℝ)^r * c := ha'
      _ = (2/t)^r * (c * t^r) := by rw [div_pow]; field_simp
      _ ≤ (2/t)^r * (b * (1 + 5*t)^n) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  have h := Real.rpow_le_rpow (by positivity) hh (by positivity : 0 ≤ (1 : ℝ) / n)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ 2/t)] at h
  rw [show (r : ℝ) * (1 / (n : ℝ)) = (r : ℝ) / n by ring,
    one_div, Real.pow_rpow_inv_natCast (by positivity) hn.ne'] at h
  simpa only [one_div] using h

/-- No assumption about the convergence of the knotted counts is needed. -/
lemma upper {a r : ℕ → ℕ}
    (hr : Tendsto (fun k : ℕ => (r k : ℝ) / (2 * (k : ℝ))) atTop (𝓝 0))
    (hcover : ∀ᶠ k : ℕ in atTop, ∃ s : Finset (Fin (2 * k) → Fin 3 → ℤ),
      a k ≤ 2 ^ r k * s.card ∧
      ∀ w ∈ s, w ∈ polygons (2 * k) ∧
        ∃ u ∈ polygons (2 * k), AmbientIsotopic (curve u) (curve square) ∧
          hammingDist (fun i => w (finRotate (2 * k) i) - w i)
            (fun i => u (finRotate (2 * k) i) - u i) ≤ r k)
    {μ : ℝ} (hμ : Tendsto (fun k : ℕ =>
      (knotCount (2 * k) square : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ)))) atTop (𝓝 μ))
    {b : ℝ} (hb : μ < b) :
    ∀ᶠ k : ℕ in atTop, (a k : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) < b := by
  have hlim : Tendsto (fun t : ℝ => μ * (1 + 5*t)) (𝓝[>] 0) (𝓝 μ) := by
    have hh : Continuous (fun t : ℝ => μ * (1 + 5*t)) := by fun_prop
    simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t,ht,ht',htb⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ μ * (1 + 5*t) < b := by
    exact ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)).and
      (((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).and
      (hlim.eventually_lt_const hb))).exists
  have hfactor : Tendsto (fun k : ℕ => (2/t) ^ ((r k : ℝ) / (2 * (k : ℝ))))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (2/t))).rpow hr (Or.inl (by positivity))
  have htop := (hfactor.mul hμ).mul_const (1 + 5*t)
  rw [one_mul] at htop
  filter_upwards [hcover, eventually_ge_atTop 1, htop.eventually_lt_const htb]
    with k hsk hk hlt
  obtain ⟨s,hs,hnear⟩ := hsk
  have hc := ball_bound (r := r k) s hnear ht ht'.le
  have hn : 0 < 2 * k := by omega
  have hroot := root_bound hn ht hs hc
  push_cast at hroot
  exact lt_of_le_of_lt hroot hlt

/-- A fixed shift of even lengths and a constant loss preserve the lower rate. -/
lemma shifted_lower (B : ℕ → ℕ) (m : ℕ) {μ₀ : ℝ}
    (h : Tendsto (fun k : ℕ => (knotCount (2 * k) square : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ)))) atTop (𝓝 μ₀))
    (hshift : ∀ᶠ k : ℕ in atTop, knotCount (2 * k) square ≤ 4 * B (k + m))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, μ₀ - ε ≤ (B k : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) := by
  let a : ℕ → ℝ := fun k => knotCount (2 * k) square
  let b : ℕ → ℝ := fun k => B k
  have hab : ∀ᶠ k : ℕ in atTop, a k ≤ 4 * b (k + m) := by
    filter_upwards [hshift] with k hk
    dsimp only [a,b]
    exact_mod_cast hk
  have hr : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + m)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (m : ℝ)
  have hs : Tendsto (fun k : ℕ => (1 : ℝ) / (2 * ((k : ℝ) + m))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop two_pos
  have hL : Tendsto (fun k : ℕ => (a k ^ ((1 : ℝ) / (2 * (k : ℝ)))) ^ ((k : ℝ) / ((k : ℝ) + m)) *
      (1 / 4 : ℝ) ^ ((1 : ℝ) / (2 * ((k : ℝ) + m)))) atTop (𝓝 μ₀) := by
    have h1 := h.rpow hr (Or.inr one_pos)
    have h2 := (tendsto_const_nhds (x := (1 / 4 : ℝ))).rpow hs (Or.inl (by norm_num))
    simpa using h1.mul h2
  have hle : ∀ k : ℕ, 1 ≤ k → a k ≤ 4 * b (k + m) → (a k ^ ((1 : ℝ) / (2 * (k : ℝ)))) ^ ((k : ℝ) / ((k : ℝ) + m)) *
      (1 / 4 : ℝ) ^ ((1 : ℝ) / (2 * ((k : ℝ) + m))) ≤ b (k + m) ^ ((1 : ℝ) / (2 * ((k : ℝ) + m))) := by
    intro k hk hkbound
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have ha0 : 0 ≤ a k := Nat.cast_nonneg _
    have e : (1 : ℝ) / (2 * (k : ℝ)) * ((k : ℝ) / ((k : ℝ) + m)) = 1 / (2 * ((k : ℝ) + m)) := by
      have : (0 : ℝ) < (k : ℝ) + m := by positivity
      field_simp
    rw [← Real.rpow_mul ha0, e, ← Real.mul_rpow ha0 (by norm_num)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    linarith [hkbound]
  have hev : ∀ᶠ k : ℕ in atTop, μ₀ - ε ≤ b (k + m) ^ ((1 : ℝ) / (2 * ((k : ℝ) + m))) := by
    filter_upwards [hL.eventually_const_lt (by linarith : μ₀ - ε < μ₀), eventually_ge_atTop 1, hab]
      with k h1 h2 h3
    exact h1.le.trans (hle k h2 h3)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine eventually_atTop.2 ⟨N + m, fun k hk => ?_⟩
  have h1 := hN (k - m) (by omega)
  have e : k - m + m = k := by omega
  have e' : ((k - m : ℕ) : ℝ) + m = k := by exact_mod_cast e
  rw [e, e'] at h1
  exact h1

/-- For every fixed type the part in any sufficiently wide sublinear
direction neighborhood has exactly the unknot growth rate. -/
theorem sparse_rate (h₁ : H1) {n₀ : ℕ} {q : Fin n₀ → Fin 3 → ℤ} (hq : q ∈ polygons n₀)
    {μ : ℝ} (hμ : Tendsto (fun k : ℕ =>
      (knotCount (2 * k) square : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ)))) atTop (𝓝 μ))
    (r : ℕ → ℕ) (hr : Tendsto (fun k : ℕ => (r k : ℝ) / (2 * (k : ℝ))) atTop (𝓝 0))
    (hw : ∀ᶠ k : ℕ in atTop, n₀ + 1 ≤ r k) :
    Tendsto (fun k : ℕ => ({w ∈ polygons (2 * k) | AmbientIsotopic (curve w) (curve q) ∧
        ∃ u ∈ polygons (2 * k), AmbientIsotopic (curve u) (curve square) ∧
          hammingDist (fun j => w (finRotate (2 * k) j) - w j)
            (fun j => u (finRotate (2 * k) j) - u j) ≤ r k}.ncard : ℝ) ^
        ((1 : ℝ) / (2 * (k : ℝ)))) atTop (𝓝 μ) := by
  let S := fun k : ℕ => {w ∈ polygons (2 * k) | AmbientIsotopic (curve w) (curve q) ∧
        ∃ u ∈ polygons (2 * k), AmbientIsotopic (curve u) (curve square) ∧
          hammingDist (fun j => w (finRotate (2 * k) j) - w j)
            (fun j => u (finRotate (2 * k) j) - u j) ≤ r k}
  have hf (k : ℕ) : (S k).Finite := (poly_finite _).subset (fun _ hx => hx.1)
  obtain ⟨⟨m, hm⟩, hcount⟩ := h₁ n₀ q hq
  have hshift : ∀ᶠ k : ℕ in atTop, knotCount (2*k) square ≤ 4 * (S (k+m)).ncard := by
    filter_upwards [(tendsto_add_atTop_nat m).eventually hw] with k hk
    have hc := hcount (2*k)
    rw [show 2*k+n₀ = 2*(k+m) by omega] at hc
    refine hc.trans (Nat.mul_le_mul_left 4 (Set.ncard_le_ncard ?_ (hf (k+m))))
    rintro w ⟨hp, ht, u, hu, hi, hd⟩
    exact ⟨hp, ht, u, hu, hi, hd.trans hk⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [shifted_lower (fun k => (S k).ncard) m hμ hshift
      (show 0 < (μ-a)/2 by linarith)] with k hk
    exact lt_of_lt_of_le (by linarith : a < μ - (μ-a)/2) hk
  · intro b hb
    refine upper (a := fun k => (S k).ncard) hr ?_ hμ hb
    refine Eventually.of_forall fun k => ⟨(hf k).toFinset, ?_, ?_⟩
    · rw [← Set.ncard_eq_toFinset_card _ (hf k)]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    · intro w hw'
      have h := (hf k).mem_toFinset.mp hw'
      exact ⟨h.1, h.2.2⟩

theorem main : H1 → H2 → type_of% @OMA.S_knotted_polygon_growth_rate_equals_unknot.main := by
  intro h₁ h₂ n₀ q hq μ hμ
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hr : Tendsto (fun k : ℕ => ((n₀+1 : ℕ) : ℝ) / (2 * (k : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have h := sparse_rate h₁ hq hμ (fun _ => n₀ + 1) hr (Eventually.of_forall fun _ => le_rfl)
    filter_upwards [h.eventually_const_lt ha] with k hk
    refine lt_of_lt_of_le hk (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
    apply Nat.cast_le.mpr
    exact Set.ncard_le_ncard (fun _ hw => ⟨hw.1,hw.2.1⟩)
      ((poly_finite _).subset (fun _ hw => hw.1))
  · intro b hb
    obtain ⟨r, hr, hcover⟩ := h₂ n₀ q hq
    refine upper (a := fun k => knotCount (2 * k) q) hr ?_ hμ hb
    filter_upwards [hcover] with k hk
    obtain ⟨s,hs,hnear⟩ := hk
    exact ⟨s,hs,fun w hw => ⟨(hnear w hw).1,(hnear w hw).2.2⟩⟩

end OMA.R_knotted_polygon_growth_rate_equals_unknot_R2
