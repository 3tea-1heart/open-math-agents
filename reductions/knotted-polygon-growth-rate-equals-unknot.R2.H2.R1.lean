import OMAReductions.R_knotted_polygon_growth_rate_equals_unknot_R2

-- Reduction knotted-polygon-growth-rate-equals-unknot.R2.H2.R1
-- Credit: @evdimitrov99-coder

/-!
# A finite concatenation estimate and a test at multiples

With k denoting half-length, write D(k) = log P(2k) - log U(2k) for a
fixed knot type, where P and U are the rooted counts of that type and of
the unknot. If D(k) exceeds 2*a*k, then at all sufficiently large such k,
for EVERY N at least 1, all but an arbitrarily small fraction of the N
multiples 2k,3k,...,(N+1)k have D greater than a*k. This follows by
telescoping the nonnegative shortfalls against the log unknot counts.

Thus the population estimate follows if, for each sufficiently large k,
one can find ANY sample size N with a positive fraction below that
threshold. N may depend on k without any growth restriction. No limit is
assumed. The sampling hypothesis is open.
-/
namespace OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1

open Filter Topology Real Finset OMA.S_knotted_polygon_growth_rate_equals_unknot
open OMA.R_knotted_polygon_growth_rate_equals_unknot_R2 (poly_finite six_steps direction_injective)

/-- Finite geometry. A rectangle of even length m is available. Join either
it or an arbitrary m-edge representative of the given type to an n-edge
unknot, along the same edge. Recovery costs one index and two quarter turns. -/
def H1 : Prop :=
  ∀ m : ℕ, ((4 ≤ m ∧ Even m) ∨ (polygons m).Nonempty) → 0 < knotCount m square ∧
    ∀ (n d : ℕ) (p : Fin d → Fin 3 → ℤ),
      knotCount n square * knotCount m p ≤ 16 * m *
      {x ∈ polygons (n+m) | AmbientIsotopic (curve x) (curve p) ∧
      ∃ y ∈ polygons (n+m), AmbientIsotopic (curve y) (curve square) ∧
        hammingDist (fun j => x (finRotate (n+m) j) - x j)
          (fun j => y (finRotate (n+m) j) - y j) ≤ m+1}.ncard

/-- Sampling only. Keep the tolerance at scale k even when the tested
multiple is much larger. The fraction c is chosen before k and N. -/
def H2 : Prop :=
  ∀ (d : ℕ) (q : Fin d → Fin 3 → ℤ), q ∈ polygons d →
    ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, 1 ≤ N ∧
        c * (N:ℝ) ≤ (((range N).filter (fun i =>
          log (knotCount (2 * ((i+2)*k)) q : ℝ) -
          log (knotCount (2 * ((i+2)*k)) square : ℝ) ≤ a*k)).card : ℝ)

/-- Counts have the elementary six-direction exponential bound. -/
lemma six_pow (n : ℕ) {d : ℕ} (p : Fin d → (Fin 3 → ℤ)) : knotCount n p ≤ 6^n := by
  obtain ⟨f, hf⟩ := six_steps
  let code : (Fin n → (Fin 3 → ℤ)) → Fin n → Fin 3 × Bool := fun w i => f (w (finRotate n i) - w i)
  have hc : Set.InjOn code (polygons n) := by
    intro w hw v hv he
    apply direction_injective hw hv
    funext j
    exact hf _ _ _ _ (hw.2.2.2 j) (hv.2.2.2 j) (congrFun he j)
  let U := {w ∈ polygons n | AmbientIsotopic (curve w) (curve p)}
  have h := Set.ncard_le_ncard_of_injOn code (fun w (_ : w ∈ U) => Set.mem_univ _)
    (hc.mono fun _ hw => hw.1) Set.finite_univ
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_bool,Fintype.card_fin] at h
  exact h


lemma U_pos (h : H1) {k : ℕ} (hk : 2 ≤ k) : 0 < knotCount (2*k) square :=
  (h _ (Or.inl ⟨by omega,⟨k,by omega⟩⟩)).1

lemma mix (h : H1) (n k : ℕ) {d : ℕ} (q : Fin d → Fin 3 → ℤ) (hk : 2 ≤ k) :
    knotCount (2*n) square * knotCount (2*k) q ≤ 32*k*knotCount (2*(n+k)) q := by
  have hh := (h (2*k) (Or.inl ⟨by omega, ⟨k, by omega⟩⟩)).2 (2*n) d q
  rw [← Nat.mul_add,show 16*(2*k) = 32*k by ring] at hh
  refine hh.trans (Nat.mul_le_mul_left _ ?_)
  exact Set.ncard_le_ncard (fun _ hw => ⟨hw.1,hw.2.1⟩)
    ((poly_finite _).subset (fun _ hw => hw.1))

lemma log_mix (h : H1) {k l : ℕ} (hl : 2 ≤ l) (hk : 2 ≤ k)
    {d : ℕ} (q : Fin d → Fin 3 → ℤ) (hp : 0 < knotCount (2*k) q) :
    log (knotCount (2*l) square : ℝ) + log (knotCount (2*k) q : ℝ) ≤
      log (32*(k:ℝ)) + log (knotCount (2*(l+k)) q : ℝ) := by
  have hv : (knotCount (2*l) square : ℝ) * (knotCount (2*k) q : ℝ)
      ≤ (32*(k:ℝ)) * (knotCount (2*(l+k)) q : ℝ) := by exact_mod_cast mix h l k q hk
  have ha : (0 : ℝ) < knotCount (2*l) square := Nat.cast_pos.mpr (U_pos h hl)
  have hb : (0 : ℝ) < knotCount (2*k) q := Nat.cast_pos.mpr hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hc : 0 < (knotCount (2*(l+k)) q : ℝ) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos ha hb) hv) (by positivity)
  have e := log_le_log (mul_pos ha hb) hv
  rwa [log_mul ha.ne' hb.ne',log_mul (by positivity) hc.ne'] at e

lemma log_penalty : Tendsto (fun k : ℕ => log (32*(k : ℝ)) / (k : ℝ)) atTop (𝓝 0) := by
  have hl : Tendsto (fun k : ℕ => log (k : ℝ)/(k : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hc := (tendsto_const_nhds (x := log 32)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := hc.add hl
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Real.log_mul (by norm_num) (by positivity), add_div]


/-- A fixed-length block can be appended at constant multiplicity cost.
This gives the rate needed for the averaging argument. -/
lemma log_limit (H : H1) :
    ∃ γ : ℝ, Tendsto (fun k : ℕ => log (knotCount (2*k) square : ℝ) / k) atTop (𝓝 γ) := by
  let L := fun k : ℕ => log (knotCount (2*k) square : ℝ)
  let net := fun m : ℕ => (L m - log (32*(m : ℝ))) / (m : ℝ)
  let free := sSup (net '' Set.Ici 2)
  have net_le (m : ℕ) (hm : 2 ≤ m) : net m ≤ free := by
    have hb : BddAbove (net '' Set.Ici 2) := by
      refine ⟨2 * log 6, ?_⟩
      rintro _ ⟨k,hk,rfl⟩
      change 2 ≤ k at hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hlog : L k ≤ 2 * (k : ℝ) * log 6 := by
        have h := Real.log_le_log (Nat.cast_pos.mpr (U_pos H hk))
          (show (knotCount (2*k) square : ℝ) ≤ (6 : ℝ)^(2*k) by exact_mod_cast six_pow (2*k) square)
        rw [Real.log_pow] at h
        push_cast at h
        exact h
      have hl := Real.log_nonneg (show (1:ℝ) ≤ 32*k by
        have : (2:ℝ) ≤ k := by exact_mod_cast hk
        linarith)
      exact (div_le_iff₀ hk').mpr (by linarith)
    exact le_csSup hb ⟨m,hm,rfl⟩
  have lower_affine (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
      (k : ℝ)*net m - ((m : ℝ)+2)*|net m| ≤ L k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases h : k < m + 2
      · have hkm : (k : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast h.le
        have h1 := mul_le_mul_of_nonneg_left (le_abs_self (net m)) (Nat.cast_nonneg (α := ℝ) k)
        have h2 := mul_le_mul_of_nonneg_right hkm (abs_nonneg (net m))
        have h3 : 0 ≤ L k := Real.log_natCast_nonneg _
        linarith
      · have hp : L (k-m) + L m - log (32 * (m:ℝ)) ≤ L (k-m+m) := by
          have hs := log_mix H (k := m) (l := k-m) (by omega) hm square (U_pos H hm)
          dsimp only [L]
          linarith
        rw [Nat.sub_add_cancel (by omega)] at hp
        have hi := ih (k-m) (by omega)
        rw [Nat.cast_sub (by omega : m ≤ k)] at hi
        have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
        have he : (m : ℝ)*net m = L m - log (32*(m : ℝ)) := by
          unfold net
          field_simp
        linarith
  refine ⟨free, ?_⟩
  change Tendsto (fun k : ℕ => L k / (k:ℝ)) atTop (𝓝 free)
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨_,⟨m,hm,rfl⟩,ham⟩ := exists_lt_of_lt_csSup
      (show (net '' Set.Ici 2).Nonempty from ⟨net 2,2,Set.mem_Ici.mpr le_rfl,rfl⟩) ha
    have hc := (tendsto_const_nhds (x := ((m : ℝ)+2)*|net m|)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [hc.eventually_lt_const (show 0 < net m - a by linarith),
      eventually_gt_atTop 0] with k hk hk'
    have hkp : (0 : ℝ) < k := by exact_mod_cast hk'
    rw [div_lt_iff₀ hkp] at hk
    exact (lt_div_iff₀ hkp).mpr (by linarith [lower_affine m hm k])
  · intro b hb
    filter_upwards [log_penalty.eventually_lt_const (show 0 < b-free by linarith),
      eventually_ge_atTop 2] with k hk hk'
    have h := net_le k hk'
    rw [show net k = (L k - log (32*(k:ℝ))) / k from rfl, sub_div] at h
    linarith



lemma bound_sum (L : ℕ → ℝ) (D : ℕ → ℕ → ℝ) (k N : ℕ)
    (hD : ∀ i, D k i ≤ L ((i+2)*k) - L ((i+1)*k) - (L k - log (32*(k:ℝ)))) :
    ∑ i ∈ range N, D k i ≤ L ((N+1)*k) - L k - N * (L k - log (32*(k:ℝ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h := hD N
    change _ ≤ L ((N+2)*k) - L k - ((N:ℝ)+1) * (L k - log (32*(k:ℝ)))
    linarith


/-- Shortfalls have total size o(N*k), uniformly in N. -/
lemma bound_average (L : ℕ → ℝ) (D : ℕ → ℕ → ℝ) {free : ℝ}
    (hL : Tendsto (fun k : ℕ => L k / (k : ℝ)) atTop (𝓝 free))
    (hD : ∀ᶠ k : ℕ in atTop, ∀ i,
      D k i ≤ L ((i+2)*k) - L ((i+1)*k) - (L k - log (32*(k:ℝ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 1 ≤ N →
      ∑ i ∈ range N, D k i ≤ ε * (N:ℝ) * (k:ℝ) := by
  let η := ε/6
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (hL.eventually_lt_const (show free < free+η by linarith))
  filter_upwards [hD, eventually_ge_atTop M, eventually_ge_atTop 2,
    hL.eventually_const_lt (show free-η < free by linarith),
    log_penalty.eventually_lt_const hη] with k hs hkm hk hlo hpen
  intro N hN
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he : k ≤ (N+1)*k := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hmax := (div_lt_iff₀ (by exact_mod_cast (show 0 < (N+1)*k by omega) :
       (0:ℝ) < (((N+1)*k : ℕ):ℝ))).mp (hM _ (hkm.trans he))
  push_cast at hmax
  have hlow := (lt_div_iff₀ hk').mp hlo
  have hcost := (div_lt_iff₀ hk').mp hpen
  have hcostN := mul_le_mul_of_nonneg_left hcost.le (Nat.cast_nonneg (α := ℝ) N)
  have hlowN := mul_le_mul_of_nonneg_left hlow.le (Nat.cast_nonneg (α := ℝ) N)
  have hb : (0:ℝ) ≤ ((N:ℝ)-1)*η*k :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hN)) hη.le) hk'.le
  have hid : ε * (N:ℝ) * k = 6 * η * N * k := by dsimp [η]; ring
  refine (bound_sum L D k N hs).trans ?_
  linarith [mul_pos hη hk']


lemma few (G : ℕ → ℝ) {L : ℕ → ℝ} {free : ℝ}
    (hL : Tendsto (fun k : ℕ => L k / (k : ℝ)) atTop (𝓝 free))
    (hD : ∀ᶠ k : ℕ in atTop, ∀ i, max (G k - G ((i+2)*k)) 0 ≤
      L ((i+2)*k) - L ((i+1)*k) - (L k - log (32*(k:ℝ))))
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, 2*a*k ≤ G k → ∀ N : ℕ, 1 ≤ N →
      (((range N).filter (fun i => G ((i+2)*k) ≤ a*k)).card : ℝ) < c*N := by
  let D := fun k i : ℕ => max (G k - G ((i+2)*k)) 0
  filter_upwards [bound_average L D hL hD (show 0 < a*c/2 by positivity),
    eventually_gt_atTop 0] with k hdrop hk
  intro hg N hN
  let s := (range N).filter (fun i => G ((i+2)*k) ≤ a*k)
  have h1 : (s.card : ℝ) * (a*k) ≤ ∑ i ∈ range N, D k i := by
    calc
      _ = ∑ _i ∈ s, a*(k:ℝ) := by simp
      _ ≤ ∑ i ∈ s, D k i := by
        apply sum_le_sum
        intro i hi
        have h := (mem_filter.mp hi).2
        exact le_trans (by linarith : a*(k:ℝ) ≤ G k - G ((i+2)*k))
          (le_max_left _ _)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => le_max_right _ _)
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < a * (k:ℝ))).mp
  change (s.card:ℝ) * _ < _
  linarith [hdrop N hN, show (0:ℝ) < a*c*N*k by positivity]


/-- Convert an asymptotically negligible log loss into an integer bit budget.
The fixed offset d+1 also budgets the geometric changes from paired insertion. -/
lemma loss {free : ℝ} {a c : ℕ → ℕ} (d : ℕ)
    (hp : ∀ᶠ k in atTop, 0 < c k ∧ c k ≤ a k)
    (ha : Tendsto (fun k : ℕ => log (a k : ℝ) / k) atTop (𝓝 free))
    (hc : Tendsto (fun k : ℕ => log (c k : ℝ) / k) atTop (𝓝 free)) :
    ∃ r : ℕ → ℕ, Tendsto (fun k : ℕ => (r k : ℝ) / (2 * (k : ℝ))) atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, d+1 ≤ r k ∧ a k ≤ 2 ^ r k * c k := by
  let b := fun k => (log (a k : ℝ) - log (c k : ℝ)) / log 2
  let r := fun k => ⌈b k⌉₊ + (d+1)
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨r,?_,?_⟩
  · have hh := ((ha.sub hc).div_const (log 2)).div_const (2:ℝ)
    rw [sub_self, zero_div, zero_div] at hh
    have hu := (tendsto_const_nhds (x := (d:ℝ)+2)).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have ht := hh.add hu
    rw [add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ))) ht
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [hp] with k hk
    have hb : 0 ≤ b k := div_nonneg
      (sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr hk.1) (Nat.cast_le.mpr hk.2))) hl.le
    have hceil := Nat.ceil_lt_add_one hb
    calc
      _ ≤ (b k + ((d : ℝ)+2)) / (2*(k:ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp only [r]
        push_cast
        linarith
      _ = _ := by dsimp [b]; ring
  · filter_upwards [hp] with k hk
    refine ⟨Nat.le_add_left _ _, ?_⟩
    have he : b k ≤ (r k : ℝ) :=
      (Nat.le_ceil (b k)).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
    have hloss := (div_le_iff₀ hl).mp he
    have hcp : (0:ℝ) < c k := Nat.cast_pos.mpr hk.1
    have hap : (0:ℝ) < a k := Nat.cast_pos.mpr (hk.1.trans_le hk.2)
    have h : (a k : ℝ) ≤ (2:ℝ)^(r k) * c k := by
      apply (log_le_log_iff hap (by positivity)).mp
      rw [log_mul (by positivity) hcp.ne', log_pow]
      linarith
    exact_mod_cast h



lemma shifted_rate {L : ℕ → ℝ} {free : ℝ} (m : ℕ)
    (hL : Tendsto (fun k : ℕ => L k / (k : ℝ)) atTop (𝓝 free)) (b : ℝ) :
    Tendsto (fun k : ℕ => (L (k-m) - b) / k) atTop (𝓝 free) := by
  have hc := (tendsto_const_nhds (x := (m : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd := (tendsto_const_nhds (x := b)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ((hL.comp (tendsto_sub_atTop_nat m)).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub hc)).sub hd
  simp only [sub_zero,mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop m] with k hk
  have h1 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h2 : (m : ℝ) < k := by exact_mod_cast hk
  dsimp only [Function.comp_apply]
  rw [Nat.cast_sub hk.le]
  have h3 := sub_pos.mpr h2
  field_simp

lemma order_squeeze {A C L : ℕ → ℝ} {free : ℝ}
    (hL : Tendsto (fun k : ℕ => L k / (k : ℝ)) atTop (𝓝 free))
    (hlo : ∀ a < free, ∀ᶠ k : ℕ in atTop, a < C k / k)
    (hle : ∀ᶠ k : ℕ in atTop, C k ≤ A k)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, A k - L k < ε*k) :
    Tendsto (fun k : ℕ => A k / k) atTop (𝓝 free) ∧
    Tendsto (fun k : ℕ => C k / k) atTop (𝓝 free) := by
  have ht : ∀ b > free, ∀ᶠ k : ℕ in atTop, A k / k < b := by
    intro b hb
    filter_upwards [hL.eventually_lt_const (show free < (free+b)/2 by linarith),
      hu ((b-free)/2) (by linarith), eventually_gt_atTop 0] with k hk h hk0
    have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk0
    apply (div_lt_iff₀ hp).mpr
    linarith [(div_lt_iff₀ hp).mp hk]
  refine ⟨tendsto_order.mpr ⟨?_,ht⟩,tendsto_order.mpr ⟨hlo,?_⟩⟩
  · intro a ha
    filter_upwards [hlo a ha,hle] with k h he
    exact h.trans_le (div_le_div_of_nonneg_right he (Nat.cast_nonneg _))
  · intro b hb
    filter_upwards [ht b hb,hle] with k h he
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right he (Nat.cast_nonneg _)) h


theorem main : H1 → H2 → OMA.R_knotted_polygon_growth_rate_equals_unknot_R2.H2 := by
  intro H hs d q hq
  obtain ⟨free,hL⟩ := log_limit H
  let L := fun k : ℕ => log (knotCount (2*k) square : ℝ)
  let A := fun k : ℕ => knotCount (2*k) q
  let G := fun k : ℕ => log (A k : ℝ) - L k
  let S := fun k : ℕ => {w ∈ polygons (2*k) | AmbientIsotopic (curve w) (curve q) ∧
    ∃ u ∈ polygons (2*k), AmbientIsotopic (curve u) (curve square) ∧
      hammingDist (fun i => w (finRotate (2*k) i) - w i)
        (fun i => u (finRotate (2*k) i) - u i) ≤ d+1}
  let C := fun k => (S k).ncard
  have hf (k : ℕ) : (S k).Finite := (poly_finite _).subset (fun _ hw => hw.1)
  have hca (k : ℕ) : C k ≤ A k :=
    Set.ncard_le_ncard (fun _ hw => ⟨hw.1,hw.2.1⟩) ((poly_finite _).subset (fun _ hw => hw.1))
  have hd := H d (Or.inr ⟨q,hq⟩)
  have hqp : 0 < knotCount d q := by
    have hfin : {x ∈ polygons d | AmbientIsotopic (curve x) (curve q)}.Finite :=
      (poly_finite _).subset (Set.sep_subset _ _)
    exact (Set.ncard_pos hfin).mpr ⟨q,hq,fun _ => Homeomorph.refl _,continuous_snd,rfl,by simp⟩
  have heven : Even d := by
    have han : ∀ i : Fin d, ∃ t : ℤ,
        (∑ j, q (finRotate d i) j) - (∑ j, q i j) = 2*t+1 := by
      intro i
      have ha := hq.2.2.2 i
      simp only [Adjacent, Fin.sum_univ_three] at ha ⊢
      let x := q i
      let y := q (finRotate d i)
      have e : ∀ j, y j - x j = |x j - y j| ∨ y j - x j = -|x j - y j| := by
        intro j
        rcases abs_cases (x j - y j) with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
      change |x 0-y 0| + |x 1-y 1| + |x 2-y 2| = 1 at ha
      change ∃ t : ℤ, y 0+y 1+y 2-(x 0+x 1+x 2)=2*t+1
      have := abs_nonneg (x 0-y 0)
      have := abs_nonneg (x 1-y 1)
      have := abs_nonneg (x 2-y 2)
      have hor : y 0+y 1+y 2-(x 0+x 1+x 2)=1 ∨ y 0+y 1+y 2-(x 0+x 1+x 2)= -1 := by
        rcases e 0 with e0 | e0 <;> rcases e 1 with e1 | e1 <;> rcases e 2 with e2 | e2 <;> omega
      rcases hor with h | h
      · exact ⟨0,by omega⟩
      · exact ⟨-1,by omega⟩
    choose t ht using han
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => ht i)
    rw [Finset.sum_sub_distrib,Equiv.sum_comp (finRotate d) (fun i => ∑ j, q i j),
      sub_self,Finset.sum_add_distrib, ← Finset.mul_sum] at hh
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
    rw [Nat.even_iff]
    omega
  obtain ⟨m,hm⟩ := heven
  have hshift (k : ℕ) (hk : m ≤ k) : knotCount (2*(k-m)) square ≤ 16*d*C k := by
    have h := hd.2 (2*(k-m)) d q
    rw [show 2*(k-m)+d = 2*k by omega] at h
    exact (Nat.le_mul_of_pos_right _ hqp).trans h
  have ht : ∀ᶠ k : ℕ in atTop, 0 < C k ∧ C k ≤ A k := by
    filter_upwards [eventually_ge_atTop (m+2)] with k hk
    have hu := U_pos H (k := k-m) (by omega)
    have h := hu.trans_le (hshift k (by omega))
    exact ⟨Nat.pos_of_mul_pos_left h,hca k⟩
  have hlower : ∀ a < free, ∀ᶠ k : ℕ in atTop, a < log (C k : ℝ) / k := by
    intro a ha
    have h := shifted_rate (L := L) m hL (log (16*(d:ℝ)))
    filter_upwards [h.eventually_const_lt ha,ht,eventually_ge_atTop (m+2)] with k hk hp hkm
    have hmul : (knotCount (2*(k-m)) square : ℝ) ≤ (16*(d:ℝ)) * C k := by
      exact_mod_cast hshift k (by omega)
    have hh := log_le_log (Nat.cast_pos.mpr (U_pos H (k := k-m) (by omega))) hmul
    have hd' : 0 < d := lt_of_lt_of_le (by decide : 0 < 3) hq.1
    rw [log_mul (by positivity) (Nat.cast_pos.mpr hp.1).ne'] at hh
    apply lt_of_lt_of_le hk
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    dsimp only [L]
    linarith
  have hD : ∀ᶠ k : ℕ in atTop, ∀ i, max (G k - G ((i+2)*k)) 0 ≤
      L ((i+2)*k) - L ((i+1)*k) - (L k - log (32*(k:ℝ))) := by
    filter_upwards [ht,eventually_ge_atTop 2] with k hp hk
    intro i
    have he : (i+1)*k+k = (i+2)*k := by ring
    have hl : 2 ≤ (i+1)*k := hk.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have ha := log_mix H hl hk q (hp.1.trans_le hp.2)
    have hb := log_mix H hl hk square (U_pos H hk)
    rw [he] at ha hb
    dsimp only [G,L,A]
    exact max_le (by linarith) (by linarith)
  have hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, G k < ε*k := by
    intro ε hε
    obtain ⟨c,hc,h⟩ := hs d q hq (ε/2) (by positivity)
    filter_upwards [h,few G (L := L) hL hD (by positivity : 0 < ε/2) hc] with k hwin hgap
    obtain ⟨N,hN,hn⟩ := hwin
    by_contra! hbad
    exact hn.not_gt (hgap (by linarith) N hN)
  have hle : ∀ᶠ k in atTop, log (C k : ℝ) ≤ log (A k : ℝ) :=
    ht.mono fun _ h => log_le_log (Nat.cast_pos.mpr h.1) (Nat.cast_le.mpr h.2)
  obtain ⟨ha,hc⟩ := order_squeeze (A := fun k => log (A k : ℝ))
    (C := fun k => log (C k : ℝ)) (L := L) hL hlower hle hu
  obtain ⟨r,hr,hb⟩ := loss d ht ha hc
  refine ⟨r,hr,?_⟩
  filter_upwards [hb] with k hk
  refine ⟨(hf k).toFinset,?_,?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ (hf k)]
    exact hk.2
  · intro w hw
    obtain ⟨hw',hi,u,hu',hu'',hd'⟩ := (hf k).mem_toFinset.mp hw
    exact ⟨hw',hi,u,hu',hu'',hd'.trans hk.1⟩

end OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1
