import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

open Set Topology Metric
open scoped ContinuousMap
namespace OMA_Helpers
section cubes
variable {ι : Type} [Fintype ι]

def Cl (k : ℕ) (x y : ι → ℝ) : Prop :=
  ∀ i (m : ℤ), ((m:ℝ) ≤ 2^k * x i → (m:ℝ) ≤ 2^k * y i) ∧ (2^k * x i ≤ m → 2^k * y i ≤ m)

omit [Fintype ι] in
theorem Cl.refl (k : ℕ) (x : ι → ℝ) : Cl k x x := fun _ _ => ⟨id, id⟩

omit [Fintype ι] in
theorem Cl.trans {k : ℕ} {x y z : ι → ℝ} (h : Cl k x y) (h' : Cl k y z) : Cl k x z :=
  fun i m => ⟨fun a => (h' i m).1 ((h i m).1 a), fun a => (h' i m).2 ((h i m).2 a)⟩

omit [Fintype ι] in
theorem Cl.down {j k : ℕ} (hjk : j ≤ k) {x y : ι → ℝ} (h : Cl k x y) : Cl j x y := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hjk
  intro i m
  have p : (0:ℝ) < 2^l := by positivity
  have := h i (m * 2^l)
  push_cast at this
  rw [pow_add] at this
  constructor
  · intro hm
    have q := this.1 (by nlinarith)
    exact le_of_mul_le_mul_right (a := (2:ℝ)^l) (by linarith) p
  · intro hm
    have q := this.2 (by nlinarith)
    exact le_of_mul_le_mul_right (a := (2:ℝ)^l) (by linarith) p

omit [Fintype ι] in
theorem Cl.dist {k : ℕ} {x y : ι → ℝ} (h : Cl k x y) (i : ι) :
    |x i - y i| ≤ (1/2)^k := by
  have h1 := (h i ⌊2^k * x i⌋).1 (Int.floor_le _)
  have h2 := (h i ⌈2^k * x i⌉).2 (Int.le_ceil _)
  have h3 := Int.lt_floor_add_one (2^k * x i)
  have h4 := Int.ceil_lt_add_one (2^k * x i)
  have p : (0:ℝ) < 2^k := by positivity
  have e : |x i - y i| * 2^k = |(x i - y i) * 2^k| := by rw [abs_mul, abs_of_pos p]
  rw [one_div, inv_pow, ← one_div, le_div_iff₀ p, e, abs_le]
  constructor <;> linarith

def Fi (W : Set (ι → ℝ)) (k : ℕ) (x : ι → ℝ) : Prop :=
  ∀ w z, Cl k w x → Cl k w z → z ∈ W

def Good (W : Set (ι → ℝ)) (k : ℕ) (x : ι → ℝ) : Prop :=
  Fi W k x ∧ ∀ j < k, ¬ Fi W j x

omit [Fintype ι] in
theorem Fi.mono {W : Set (ι → ℝ)} {k : ℕ} {x y : ι → ℝ} (h : Cl k x y) (f : Fi W k y) : Fi W k x :=
  fun w z a b => f w z (a.trans h) b

omit [Fintype ι] in
theorem Good.same {W : Set (ι → ℝ)} {k : ℕ} {x y : ι → ℝ} (h : Cl k x y) (h' : Cl k y x)
    (g : Good W k x) : Good W k y :=
  ⟨g.1.mono h', fun j hj f => g.2 j hj (f.mono (h.down hj.le))⟩

omit [Fintype ι] in
theorem Good.uniq {W : Set (ι → ℝ)} {k l : ℕ} {x : ι → ℝ} (h : Good W k x) (h' : Good W l x) :
    k = l := by
  rcases lt_trichotomy k l with a | a | a
  · exact absurd h.1 (h'.2 _ a)
  · exact a
  · exact absurd h'.1 (h.2 _ a)

theorem local_bound {W : Set (ι → ℝ)} (hW : IsOpen W) {z : ι → ℝ} (hz : z ∈ W) :
    ∃ ε > 0, ∃ K, ∀ x, dist x z < ε → Fi W K x := by
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hW z hz
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < δ/4 by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  refine ⟨δ/2, by positivity, K, fun x hx w y a b => hb ?_⟩
  have : dist y x ≤ 2 * (1/2)^K := by
    rw [dist_pi_le_iff (by positivity)]
    intro i
    have h1 := abs_le.mp (a.dist i)
    have h2 := abs_le.mp (b.dist i)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  rw [mem_ball]
  linarith [dist_triangle y x z]

theorem exists_good {W : Set (ι → ℝ)} (hW : IsOpen W) {z : ι → ℝ} (hz : z ∈ W) :
    ∃ k, Good W k z := by
  classical
  obtain ⟨ε, hε, K, h⟩ := local_bound hW hz
  have ex : ∃ k, Fi W k z := ⟨K, h z (by simpa using hε)⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, fun j hj => Nat.find_min ex hj⟩

abbrev Tr (ι : Type) := ℕ × (ι → ℤ) × Finset ι

def inO (t : Tr ι) (x : ι → ℝ) : Prop :=
  ∀ i, (i ∈ t.2.2 → (t.2.1 i : ℝ) < 2^t.1 * x i ∧ 2^t.1 * x i < t.2.1 i + 1) ∧
    (i ∉ t.2.2 → 2^t.1 * x i = t.2.1 i)

def inC (t : Tr ι) (x : ι → ℝ) : Prop :=
  ∀ i, (i ∈ t.2.2 → (t.2.1 i : ℝ) ≤ 2^t.1 * x i ∧ 2^t.1 * x i ≤ t.2.1 i + 1) ∧
    (i ∉ t.2.2 → 2^t.1 * x i = t.2.1 i)

omit [Fintype ι] in
theorem inO.toC {t : Tr ι} {x : ι → ℝ} (h : inO t x) : inC t x :=
  fun i => ⟨fun a => ⟨((h i).1 a).1.le, ((h i).1 a).2.le⟩, (h i).2⟩

omit [Fintype ι] in
theorem inO.cl {t : Tr ι} {x y : ι → ℝ} (h : inO t x) (h' : inC t y) : Cl t.1 x y := by
  intro i m
  by_cases hi : i ∈ t.2.2
  · obtain ⟨a, b⟩ := (h i).1 hi
    obtain ⟨c, d⟩ := (h' i).1 hi
    constructor
    · intro hm
      have : m < t.2.1 i + 1 := by exact_mod_cast hm.trans_lt b
      have : (m:ℝ) ≤ t.2.1 i := by exact_mod_cast Int.lt_add_one_iff.mp this
      linarith
    · intro hm
      have : t.2.1 i < m := by exact_mod_cast a.trans_le hm
      have : ((t.2.1 i : ℝ)) + 1 ≤ m := by exact_mod_cast this
      linarith
  · rw [(h i).2 hi, (h' i).2 hi]; exact ⟨id, id⟩

omit [Fintype ι] in
theorem inO.uniq {k : ℕ} {a a' : ι → ℤ} {D D' : Finset ι} {x : ι → ℝ}
    (h : inO (k, a, D) x) (h' : inO (k, a', D') x) : a = a' ∧ D = D' := by
  have key : ∀ i, a i = a' i ∧ (i ∈ D ↔ i ∈ D') := by
    intro i
    have h1 := h i
    have h2 := h' i
    simp only at h1 h2
    by_cases hi : i ∈ D <;> by_cases hi' : i ∈ D'
    · obtain ⟨p, q⟩ := h1.1 hi
      obtain ⟨p', q'⟩ := h2.1 hi'
      have e1 : a i < a' i + 1 := by exact_mod_cast p.trans q'
      have e2 : a' i < a i + 1 := by exact_mod_cast p'.trans q
      exact ⟨by omega, by tauto⟩
    · obtain ⟨p, q⟩ := h1.1 hi
      rw [h2.2 hi'] at p q
      have e1 : a i < a' i := by exact_mod_cast p
      have e2 : a' i < a i + 1 := by exact_mod_cast q
      omega
    · obtain ⟨p, q⟩ := h2.1 hi'
      rw [h1.2 hi] at p q
      have e1 : a' i < a i := by exact_mod_cast p
      have e2 : a i < a' i + 1 := by exact_mod_cast q
      omega
    · refine ⟨?_, by tauto⟩
      have := (h1.2 hi).symm.trans (h2.2 hi')
      exact_mod_cast this
  exact ⟨funext fun i => (key i).1, Finset.ext fun i => (key i).2⟩

theorem exists_inO (k : ℕ) (x : ι → ℝ) : ∃ (a : ι → ℤ) (D : Finset ι), inO (k, a, D) x ∧
    ∀ i ∈ D, ∀ m : ℤ, 2^k * x i ≠ m := by
  classical
  refine ⟨fun i => ⌊2^k * x i⌋, Finset.univ.filter fun i => 2^k * x i ≠ (⌊2^k * x i⌋ : ℤ), ?_, ?_⟩
  · intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact ⟨fun h => ⟨lt_of_le_of_ne (Int.floor_le _) (Ne.symm h), Int.lt_floor_add_one _⟩, id⟩
  · intro i hi m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    apply hi
    rw [hm, Int.floor_intCast]

def Idx (W : Set (ι → ℝ)) (n : ℕ) : Type :=
  {t : Tr ι // t.2.2.card = n ∧ ∃ x, inO t x ∧ Good W t.1 x}

theorem locFin {W : Set (ι → ℝ)} (hW : IsOpen W) :
    LocallyFinite (fun τ : Σ m, Idx W m => {x : ↥W | inC τ.2.1 x.1}) := by
  classical
  intro z
  obtain ⟨ε, hε, K, hK⟩ := local_bound hW z.2
  refine ⟨{x | dist x.1 z.1 < ε}, ?_, ?_⟩
  · exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hε)
  let M : ℤ := ⌈2^K * (‖z.1‖ + ε) + 1⌉
  have fin : (Set.Iic K ×ˢ (Set.pi univ fun _ : ι => Set.Icc (-M) M) ×ˢ
      (univ : Set (Finset ι))).Finite :=
    (Set.finite_Iic K).prod ((Set.Finite.pi fun _ => Set.finite_Icc _ _).prod Set.finite_univ)
  have inj : Function.Injective (fun τ : Σ m, Idx W m => (τ.2.1 : Tr ι)) := by
    rintro ⟨n, t, h1, hx⟩ ⟨n', t', h1', hx'⟩ h
    dsimp at h
    subst h
    subst h1
    subst h1'
    rfl
  refine (fin.preimage inj.injOn).subset ?_
  rintro ⟨n, t, hn, x, hx, hg⟩ ⟨y, hy, hyz⟩
  change inC t y.1 at hy
  change dist y.1 z.1 < ε at hyz
  have hkK : t.1 ≤ K := by
    by_contra hlt
    push Not at hlt
    exact hg.2 K hlt ((hK _ hyz).mono ((hx.cl hy).down hlt.le))
  refine ⟨hkK, ?_, mem_univ _⟩
  intro i _
  have b1 : |y.1 i| ≤ ‖z.1‖ + ε := by
    have e1 := norm_le_pi_norm z.1 i
    have e2 := (dist_le_pi_dist y.1 z.1 i).trans_lt hyz
    rw [Real.norm_eq_abs] at e1
    rw [Real.dist_eq] at e2
    have := abs_sub_abs_le_abs_sub (y.1 i) (z.1 i)
    linarith
  have b2 : |2^t.1 * y.1 i| ≤ 2^K * (‖z.1‖ + ε) := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^t.1)]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hkK) b1 (abs_nonneg _) (by positivity)
  have b3 : (t.2.1 i : ℝ) ≤ 2^t.1 * y.1 i ∧ 2^t.1 * y.1 i ≤ t.2.1 i + 1 := by
    by_cases hi : i ∈ t.2.2
    · exact (hy i).1 hi
    · rw [(hy i).2 hi]; constructor <;> linarith
  have b4 : 2^K * (‖z.1‖ + ε) + 1 ≤ (M:ℝ) := Int.le_ceil _
  have b5 := abs_le.mp b2
  change -M ≤ t.2.1 i ∧ t.2.1 i ≤ M
  constructor
  · have : (-(M:ℝ)) ≤ t.2.1 i := by linarith
    exact_mod_cast this
  · have : (t.2.1 i : ℝ) ≤ M := by linarith
    exact_mod_cast this

open Classical in
noncomputable def val (t : Tr ι) {n : ℕ} (e : t.2.2 ≃ Fin n) (u : Fin n → ℝ) : ι → ℝ := fun i =>
  if h : i ∈ t.2.2 then ((t.2.1 i : ℝ) + (1 + max (-1) (min 1 (u (e ⟨i, h⟩)))) / 2) / 2^t.1
  else (t.2.1 i : ℝ) / 2^t.1

omit [Fintype ι] in
theorem val_mem (t : Tr ι) {n : ℕ} (e : t.2.2 ≃ Fin n) (u : Fin n → ℝ) : inC t (val t e u) := by
  intro i
  have p : (2:ℝ)^t.1 ≠ 0 := by positivity
  constructor
  · intro h
    have h1 : -1 ≤ max (-1) (min 1 (u (e ⟨i, h⟩))) := le_max_left _ _
    have h2 : max (-1) (min 1 (u (e ⟨i, h⟩))) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    rw [val, dif_pos h, mul_div_cancel₀ _ p]
    constructor <;> linarith
  · intro h
    rw [val, dif_neg h, mul_div_cancel₀ _ p]

omit [Fintype ι] in
theorem val_cont (t : Tr ι) {n : ℕ} (e : t.2.2 ≃ Fin n) : Continuous (val t e) := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ t.2.2
  · simp only [val, dif_pos h]; fun_prop
  · simp only [val, dif_neg h]; fun_prop

omit [Fintype ι] in
theorem Idx.sub {W : Set (ι → ℝ)} {n : ℕ} (σ : Idx W n) {y : ι → ℝ} (h : inC σ.1 y) : y ∈ W := by
  obtain ⟨x, hx, hg⟩ := σ.2.2
  exact hg.1 x y (Cl.refl _ _) (hx.cl h)

noncomputable def cube {W : Set (ι → ℝ)} {n : ℕ} (σ : Idx W n) : PartialEquiv (Fin n → ℝ) ↥W where
  toFun u := ⟨val σ.1 (σ.1.2.2.equivFinOfCardEq σ.2.1) u, σ.sub (val_mem _ _ _)⟩
  invFun x := fun j => 2 * (2^σ.1.1 * x.1 ((σ.1.2.2.equivFinOfCardEq σ.2.1).symm j) -
    σ.1.2.1 ((σ.1.2.2.equivFinOfCardEq σ.2.1).symm j)) - 1
  source := ball 0 1
  target := {x | inO σ.1 x.1}
  map_source' u hu := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos] at hu
    intro i
    refine ⟨fun h => ?_, (val_mem _ _ _ i).2⟩
    have p : (2:ℝ)^σ.1.1 ≠ 0 := by positivity
    have := abs_lt.mp (hu (σ.1.2.2.equivFinOfCardEq σ.2.1 ⟨i, h⟩))
    simp only [val, dif_pos h]
    rw [mul_div_cancel₀ _ p, min_eq_right this.2.le, max_eq_right this.1.le]
    constructor <;> linarith
  map_target' x hx := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    intro j
    have := (hx _).1 ((σ.1.2.2.equivFinOfCardEq σ.2.1).symm j).2
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  left_inv' u hu := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos] at hu
    funext j
    have p : (2:ℝ)^σ.1.1 ≠ 0 := by positivity
    have := abs_lt.mp (hu j)
    simp only [val, dif_pos ((σ.1.2.2.equivFinOfCardEq σ.2.1).symm j).2]
    rw [mul_div_cancel₀ _ p]
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
    rw [min_eq_right this.2.le, max_eq_right this.1.le]
    ring
  right_inv' x hx := by
    apply Subtype.ext
    funext i
    have p : (2:ℝ)^σ.1.1 ≠ 0 := by positivity
    by_cases h : i ∈ σ.1.2.2
    · have := (hx i).1 h
      simp only [val, dif_pos h, Equiv.symm_apply_apply]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      field_simp
      ring
    · have := (hx i).2 h
      simp only [val, dif_neg h]
      rw [← this]
      field_simp

theorem cube_cont {W : Set (ι → ℝ)} {n : ℕ} (σ : Idx W n) : Continuous (cube σ) :=
  (val_cont _ _).subtype_mk _

theorem cube_image {W : Set (ι → ℝ)} {n : ℕ} (σ : Idx W n) :
    cube σ '' ball 0 1 = {x | inO σ.1 x.1} := (cube σ).image_source_eq_target

theorem exists_cell {W : Set (ι → ℝ)} {k : ℕ} {x : ι → ℝ} (g : Good W k x) :
    ∃ (n : ℕ) (σ : Idx W n), σ.1.1 = k ∧ inO σ.1 x ∧ ∀ i ∈ σ.1.2.2, ∀ m : ℤ, 2^k * x i ≠ m := by
  obtain ⟨a, D, h, h'⟩ := exists_inO k x
  exact ⟨D.card, ⟨(k, a, D), rfl, x, h, g⟩, rfl, h, h'⟩

noncomputable def cwOpen {W : Set (ι → ℝ)} (hW : IsOpen W) :
    Topology.CWComplex (univ : Set ↥W) where
  cell n := Idx W n
  map n σ := cube σ
  source_eq n σ := rfl
  continuousOn n σ := (cube_cont σ).continuousOn
  continuousOn_symm n σ := by
    apply Continuous.continuousOn
    change Continuous (fun x : ↥W => fun j =>
      2 * (2^σ.1.1 * x.1 ((σ.1.2.2.equivFinOfCardEq σ.2.1).symm j) -
        (σ.1.2.1 ((σ.1.2.2.equivFinOfCardEq σ.2.1).symm j) : ℝ)) - 1)
    refine continuous_pi fun j => ?_
    exact (continuous_const.mul ((continuous_const.mul
      ((continuous_apply _).comp continuous_subtype_val)).sub continuous_const)).sub
        continuous_const
  pairwiseDisjoint' := by
    rintro ⟨n, σ⟩ - ⟨n', σ'⟩ - hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    apply hne
    simp only [cube_image] at hx hx'
    obtain ⟨⟨k, a, D⟩, hn, w, hw, hg⟩ := σ
    obtain ⟨⟨k', a', D'⟩, hn', w', hw', hg'⟩ := σ'
    change inO (k, a, D) x.1 at hx
    change inO (k', a', D') x.1 at hx'
    have g1 : Good W k x.1 := hg.same (hw.cl hx.toC) (hx.cl hw.toC)
    have g2 : Good W k' x.1 := hg'.same (hw'.cl hx'.toC) (hx'.cl hw'.toC)
    obtain rfl := g1.uniq g2
    obtain ⟨rfl, rfl⟩ := hx.uniq hx'
    subst hn
    subst hn'
    rfl
  mapsTo' n σ := by
    classical
    have hK : IsCompact (cube σ '' closedBall 0 1) :=
      (isCompact_closedBall _ _).image (cube_cont σ)
    have hfin := (locFin hW).finite_nonempty_inter_compact hK
    refine ⟨fun m => (hfin.preimage (sigma_mk_injective (i := m)).injOn).toFinset, ?_⟩
    intro u hu
    have hyC : inC σ.1 (cube σ u).1 := val_mem _ _ _
    obtain ⟨k', g⟩ := exists_good hW (cube σ u).2
    obtain ⟨n', τ, hk, hO, hnon⟩ := exists_cell g
    obtain ⟨x, hx, hg⟩ := σ.2.2
    have hcl := hx.cl hyC
    have hkk : σ.1.1 ≤ k' := by
      by_contra hlt
      push Not at hlt
      exact hg.2 k' hlt (g.1.mono (hcl.down hlt.le))
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hkk
    have nonint : ∀ i ∈ τ.1.2.2, ∀ m : ℤ, 2^σ.1.1 * (cube σ u).1 i ≠ m := by
      intro i hi m hm
      apply hnon i hi (m * 2^l)
      push_cast
      rw [← hm, hl, pow_add]
      ring
    have hu1 : ‖u‖ = 1 := by simpa using hu
    have hj : ∃ j, 1 ≤ ‖u j‖ := by
      by_contra hc
      push Not at hc
      have := (pi_norm_lt_iff (x := u) one_pos).mpr hc
      linarith
    obtain ⟨j, hj⟩ := hj
    have hlt : n' < n := by
      rw [← τ.2.1, ← σ.2.1]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨((σ.1.2.2.equivFinOfCardEq σ.2.1).symm j).1,
          ((σ.1.2.2.equivFinOfCardEq σ.2.1).symm j).2, fun hmem => ?_⟩
        have p : (2:ℝ)^σ.1.1 ≠ 0 := by positivity
        have hv : 2^σ.1.1 * (cube σ u).1 ((σ.1.2.2.equivFinOfCardEq σ.2.1).symm j).1 =
            σ.1.2.1 ((σ.1.2.2.equivFinOfCardEq σ.2.1).symm j).1 +
              (1 + max (-1) (min 1 (u j))) / 2 := by
          change 2^σ.1.1 * val _ _ _ _ = _
          simp only [val, dif_pos ((σ.1.2.2.equivFinOfCardEq σ.2.1).symm j).2]
          rw [mul_div_cancel₀ _ p]
          simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
        rw [Real.norm_eq_abs] at hj
        rcases le_abs.mp hj with h | h
        · apply nonint _ hmem (σ.1.2.1 ((σ.1.2.2.equivFinOfCardEq σ.2.1).symm j).1 + 1)
          rw [hv, min_eq_left h, max_eq_right (by norm_num)]
          push_cast; ring
        · apply nonint _ hmem (σ.1.2.1 ((σ.1.2.2.equivFinOfCardEq σ.2.1).symm j).1)
          rw [hv, min_eq_right (by linarith), max_eq_left (by linarith)]
          ring
      · intro i hi
        by_contra hni
        exact nonint i hi _ ((hyC i).2 hni)
    simp only [mem_iUnion]
    refine ⟨n', hlt, τ, ?_, ?_⟩
    · simp only [Set.Finite.mem_toFinset, mem_preimage, mem_setOf_eq]
      exact ⟨cube σ u, hO.toC, u, sphere_subset_closedBall hu, rfl⟩
    · apply image_mono ball_subset_closedBall
      rw [cube_image]
      exact hO
  closed' A _ h := by
    have e : A = ⋃ τ : Σ m, Idx W m, A ∩ cube τ.2 '' closedBall 0 1 := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, exists_and_left]
      constructor
      · intro hx
        obtain ⟨k, g⟩ := exists_good hW x.2
        obtain ⟨n, σ, -, hO, -⟩ := exists_cell g
        refine ⟨hx, ⟨n, σ⟩, image_mono ball_subset_closedBall ?_⟩
        rw [cube_image]; exact hO
      · exact fun h => h.1
    rw [e]
    apply LocallyFinite.isClosed_iUnion
    · refine (locFin hW).subset ?_
      rintro τ x ⟨-, u, -, rfl⟩
      exact val_mem _ _ _
    · exact fun τ => h τ.1 τ.2
  union' := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨k, g⟩ := exists_good hW x.2
    obtain ⟨n, σ, -, hO, -⟩ := exists_cell g
    simp only [mem_iUnion]
    refine ⟨n, σ, image_mono ball_subset_closedBall ?_⟩
    rw [cube_image]; exact hO

theorem open_cw {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {W : Set F} (hW : IsOpen W) {Y : Type} [TopologicalSpace Y]
    (h : ContinuousMap.HomotopyEquiv Y ↥W) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (C : Set X) (_ : Topology.CWComplex C),
        Nonempty (ContinuousMap.HomotopyEquiv Y ↥C) := by
  let φ : (Fin (Module.finrank ℝ F) → ℝ) ≃L[ℝ] F :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let W' := φ ⁻¹' W
  have hW' : IsOpen W' := hW.preimage φ.continuous
  let ψ : ↥W' ≃ₜ ↥W := φ.toHomeomorph.sets rfl
  exact ⟨↥W', inferInstance, inferInstance, univ, cwOpen hW',
    ⟨h.trans (ψ.symm.trans (Homeomorph.Set.univ ↥W').symm).toHomotopyEquiv⟩⟩

end cubes

section tel
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cu (n : ℤ) (q : E × E) : E := if Even n then q.1 else q.2
def mk (n : ℤ) (a b : E) : E × E := if Even n then (a, b) else (b, a)

omit [NormedSpace ℝ E] in
theorem cu_mk (n : ℤ) (a b : E) : cu n (mk n a b) = a := by
  unfold cu mk; split_ifs <;> rfl
omit [NormedSpace ℝ E] in
theorem cu_mk' (n : ℤ) (a b : E) : cu (n+1) (mk n a b) = b := by
  unfold cu mk; by_cases h : Even n <;> simp [h, Int.even_add_one]
omit [NormedSpace ℝ E] in
theorem cu_two (n : ℤ) (q : E × E) : cu (n+1+1) q = cu n q := by
  unfold cu; by_cases h : Even n <;> simp [h, Int.even_add_one]
omit [NormedSpace ℝ E] in
theorem mk_cu (n : ℤ) (q : E × E) : mk n (cu n q) (cu (n+1) q) = q := by
  unfold cu mk
  by_cases h : Even n
  · have h' : ¬ Even (n+1) := by rw [Int.even_add_one]; exact not_not.mpr h
    simp only [if_pos h, if_neg h']
  · have h' : Even (n+1) := by rw [Int.even_add_one]; exact h
    simp only [if_neg h, if_pos h']
omit [NormedSpace ℝ E] in
theorem mk_swap (n : ℤ) (a b : E) : mk (n+1) a b = mk n b a := by
  unfold mk; by_cases h : Even n <;> simp [h, Int.even_add_one]
omit [NormedSpace ℝ E] in
theorem mk_diag (n : ℤ) (a : E) : mk n a a = (a, a) := by
  unfold mk; split_ifs <;> rfl
omit [NormedSpace ℝ E] in
theorem cu_diag (n : ℤ) (a : E) : cu n (a, a) = a := by
  unfold cu; split_ifs <;> rfl
omit [NormedSpace ℝ E] in
theorem cu_cont (n : ℤ) : Continuous (cu n : E × E → E) := by
  unfold cu; split_ifs <;> fun_prop

def N (V : Set E) (a b : E) : Prop := ∀ u ∈ Icc (0:ℝ) 1, a + u • (b - a) ∈ V

theorem N_refl {V : Set E} {a : E} (h : a ∈ V) : N V a a := fun u _ => by simpa using h
theorem N_right {V : Set E} {a b : E} (h : N V a b) : b ∈ V := by
  simpa using h 1 (by norm_num)
theorem N_star {V : Set E} {a b : E} (h : N V a b) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    N V a (b + w • (a - b)) := by
  intro u hu
  have := h (u * (1 - w)) ⟨mul_nonneg hu.1 (by linarith [hw.2]),
    mul_le_one₀ hu.2 (by linarith [hw.2]) (by linarith [hw.1])⟩
  convert this using 1
  module

theorem isOpen_N {V : Set E} (hV : IsOpen V) : IsOpen {q : E × E | N V q.1 q.2} := by
  rw [← isClosed_compl_iff]
  have hc : IsClosed {z : (E × E) × Icc (0:ℝ) 1 | z.1.1 + (z.2:ℝ) • (z.1.2 - z.1.1) ∈ Vᶜ} :=
    hV.isClosed_compl.preimage (by fun_prop)
  have := isClosedMap_fst_of_compactSpace _ hc
  convert this using 1
  ext q
  simp only [N, mem_compl_iff, mem_setOf_eq, mem_image, not_forall]
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨(q, ⟨u, hu⟩), h, rfl⟩
  · rintro ⟨⟨q', u⟩, h, rfl⟩
    exact ⟨u.1, u.2, h⟩

def Te (V : Set E) (e : E → E) : Set ((E × E) × ℝ) :=
  {p | ∃ n : ℤ, ((n:ℝ) < p.2 ∧ p.2 < n + 1/2 ∧ cu n p.1 ∈ V) ∨
    ((n:ℝ) < p.2 ∧ p.2 < n + 3/2 ∧ cu n p.1 ∈ V ∧ N V (e (cu n p.1)) (cu (n+1) p.1))}

theorem isOpen_Te {V : Set E} (hV : IsOpen V) {e : E → E} (he : ContinuousOn e V) :
    IsOpen (Te V e) := by
  have key : Te V e = ⋃ n : ℤ, (({p : (E × E) × ℝ | (n:ℝ) < p.2} ∩
      {p : (E × E) × ℝ | p.2 < (n:ℝ) + 1/2}) ∩ {p : (E × E) × ℝ | cu n p.1 ∈ V}) ∪
      (({p : (E × E) × ℝ | (n:ℝ) < p.2} ∩ {p : (E × E) × ℝ | p.2 < (n:ℝ) + 3/2}) ∩
        ({p : (E × E) × ℝ | cu n p.1 ∈ V} ∩
          (fun p : (E × E) × ℝ => (e (cu n p.1), cu (n+1) p.1)) ⁻¹'
          {q : E × E | N V q.1 q.2})) := by
    ext p
    simp only [Te, mem_setOf_eq, mem_iUnion, mem_union, mem_inter_iff, mem_preimage, and_assoc]
  rw [key]
  refine isOpen_iUnion fun n => ?_
  have h1 : IsOpen {p : (E × E) × ℝ | (n:ℝ) < p.2} := isOpen_lt continuous_const continuous_snd
  have h2 (a : ℝ) : IsOpen {p : (E × E) × ℝ | p.2 < a} := isOpen_lt continuous_snd continuous_const
  have h3 : IsOpen {p : (E × E) × ℝ | cu n p.1 ∈ V} :=
    hV.preimage ((cu_cont n).comp continuous_fst)
  refine ((h1.inter (h2 _)).inter h3).union ((h1.inter (h2 _)).inter ?_)
  refine ContinuousOn.isOpen_inter_preimage ?_ h3 (isOpen_N hV)
  exact (he.comp ((cu_cont n).comp continuous_fst).continuousOn fun p hp => hp).prodMk
    ((cu_cont (n+1)).comp continuous_fst).continuousOn

theorem stage {V : Set E} {e : E → E} {p : (E × E) × ℝ} (hp : p ∈ Te V e) {n : ℤ}
    (h1 : (n:ℝ) ≤ p.2) (h2 : p.2 ≤ n + 1) :
    cu n p.1 ∈ V ∧ ((n:ℝ) + 1/2 ≤ p.2 → N V (e (cu n p.1)) (cu (n+1) p.1)) := by
  obtain ⟨m, ⟨a, b, c⟩ | ⟨a, b, c, d⟩⟩ := hp
  · have e1 : m < n + 1 := by exact_mod_cast a.trans_le h2
    have e2 : n < m + 1 := by
      have : (n:ℝ) < m + 1 := by linarith
      exact_mod_cast this
    obtain rfl : m = n := by omega
    exact ⟨c, fun h => absurd b (not_lt.mpr h)⟩
  · have e1 : m < n + 1 := by exact_mod_cast a.trans_le h2
    have e2 : n < m + 2 := by
      have : (n:ℝ) < m + 2 := by linarith
      exact_mod_cast this
    obtain rfl | rfl : m = n ∨ n = m + 1 := by omega
    · exact ⟨c, fun _ => d⟩
    · refine ⟨N_right d, fun h => ?_⟩
      push_cast at h
      linarith

theorem diag_mem {V : Set E} {e : E → E} {z : E} (hz : z ∈ V) (h : e z = z) (T : ℝ) :
    ((z, z), T) ∈ Te V e := by
  refine ⟨⌈T⌉ - 1, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
  · push_cast; linarith [Int.ceil_lt_add_one T]
  · push_cast; linarith [Int.le_ceil T]
  · simpa only [cu_diag] using hz
  · simp only [cu_diag, h]; exact N_refl hz

noncomputable def ka (z : ℝ) : ℝ := max 0 (min 1 z)
theorem ka0 {z : ℝ} (h : z ≤ 0) : ka z = 0 := max_eq_left ((min_le_right _ _).trans h)
theorem ka1 {z : ℝ} (h : 1 ≤ z) : ka z = 1 := by
  unfold ka; rw [min_eq_left h]; norm_num

noncomputable def M (e : E → E) (c o : E) (s : ℝ) : E := o + (min 1 (2 - 2*s)) • (e c - o)
noncomputable def fs (e : E → E) (c o : E) (s S : ℝ) : E :=
  c + ka (4*(S-1)) • (e (M e c o s) - c)
noncomputable def sn (e : E → E) (c o : E) (s S u : ℝ) : E :=
  o + (u * min 1 (min (4*S) (2-2*s))) • (e c - o) + ka (4*(S-2)) • (e (M e c o s) - M e c o s)

noncomputable def P (e : E → E) (n : ℤ) (p : (E × E) × ℝ) (T u : ℝ) : E × E :=
  mk n (fs e (cu n p.1) (cu (n+1) p.1) (p.2 - n) (T - n))
    (sn e (cu n p.1) (cu (n+1) p.1) (p.2 - n) (T - n) u)

theorem core1 {e : E → E} {c o : E} (h : e (e o) = e o) {S u : ℝ} (hS : 1 ≤ S)
    (hu : S = 1 ∨ u = 1) : fs e c o 1 S = sn e o c 0 (S-1) u := by
  have m1 : M e c o 1 = o := by simp [M]
  have m2 : M e o c 0 = e o := by simp [M]
  rw [fs, sn, m1, m2, h, sub_self, smul_zero, add_zero]
  congr 2
  rcases hu with rfl | rfl
  · rw [ka0 (by norm_num)]; norm_num
  · rw [one_mul, ka, max_eq_right (le_min (by norm_num) (by linarith))]
    rw [min_comm (4*(S-1)), ← min_assoc, min_eq_left (show (1:ℝ) ≤ 2 - 2*0 by norm_num)]

theorem core2 {e : E → E} {c o : E} (h : e (e o) = e o) {S u : ℝ} (hS : 1 ≤ S) :
    sn e c o 1 S u = fs e o c 0 (S-1) := by
  have m1 : M e c o 1 = o := by simp [M]
  have m2 : M e o c 0 = e o := by simp [M]
  rw [fs, sn, m1, m2, h, show (2:ℝ) - 2*1 = 0 by norm_num, min_eq_right (by linarith : (0:ℝ) ≤ 4*S),
    min_eq_right (zero_le_one), mul_zero, zero_smul, add_zero, show S - 1 - 1 = S - 2 by ring]

theorem compat {e : E → E} {n : ℤ} {p : (E × E) × ℝ} (h : e (e (cu (n+1) p.1)) = e (cu (n+1) p.1))
    (ht : p.2 = n + 1) {T u : ℝ} (hT : p.2 ≤ T) (hu : T = p.2 ∨ u = 1) :
    P e (n+1) p T u = P e n p T u := by
  rw [P, P, mk_swap, cu_two]
  have a : p.2 - ((n+1 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have b : p.2 - (n:ℝ) = 1 := by linarith
  have c : T - ((n+1 : ℤ) : ℝ) = (T - n) - 1 := by push_cast; ring
  rw [a, b, c, ← core2 h (u := u) (by linarith), ← core1 h (by linarith)
    (hu.imp (fun h => by linarith) id)]

theorem M_mem {V : Set E} {e : E → E} (hm : ∀ x ∈ V, e x ∈ V) {c o : E} {s : ℝ} (hc : c ∈ V)
    (hs : s ≤ 1) (hN : 1/2 ≤ s → N V (e c) o) : M e c o s ∈ V := by
  unfold M
  by_cases h : 1/2 ≤ s
  · exact N_right (N_star (hN h) ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩)
  · rw [min_eq_left (by linarith)]
    simpa using hm c hc

theorem P_final {e : E → E} {n : ℤ} {p : (E × E) × ℝ} {T : ℝ} (h1 : (n:ℝ) ≤ p.2)
    (hT : (n:ℝ) + 5/2 ≤ T) : P e n p T 1 =
      (e (M e (cu n p.1) (cu (n+1) p.1) (p.2 - n)), e (M e (cu n p.1) (cu (n+1) p.1) (p.2 - n))) := by
  have a : fs e (cu n p.1) (cu (n+1) p.1) (p.2 - n) (T - n) =
      e (M e (cu n p.1) (cu (n+1) p.1) (p.2 - n)) := by
    rw [fs, ka1 (by linarith)]; simp
  have b : sn e (cu n p.1) (cu (n+1) p.1) (p.2 - n) (T - n) 1 =
      e (M e (cu n p.1) (cu (n+1) p.1) (p.2 - n)) := by
    rw [sn, ka1 (by linarith), min_eq_right (by linarith : 2 - 2*(p.2 - n) ≤ 4*(T-n)), one_mul]
    change M e _ _ _ + _ = _
    simp
  rw [P, a, b, mk_diag]

theorem P_mem {V : Set E} {e : E → E} (hm : ∀ x ∈ V, e x ∈ V) (hi : ∀ x ∈ V, e (e x) = e x)
    {p : (E × E) × ℝ} (hp : p ∈ Te V e) {n : ℤ}
    (h1 : (n:ℝ) ≤ p.2) (h2 : p.2 ≤ n + 1) {T u : ℝ} (hT : p.2 ≤ T) (hu : T = p.2 ∨ u = 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : (P e n p T u, T) ∈ Te V e := by
  obtain ⟨hc, hN⟩ := stage hp h1 h2
  have hM := M_mem hm (s := p.2 - n) hc (by linarith) (fun h => hN (by linarith))
  have f0 : T ≤ n + 1 → fs e (cu n p.1) (cu (n+1) p.1) (p.2 - n) (T - n) = cu n p.1 := by
    intro h; rw [fs, ka0 (by linarith), zero_smul, add_zero]
  have f1 : n + 3/2 ≤ T → fs e (cu n p.1) (cu (n+1) p.1) (p.2 - n) (T - n) =
      e (M e (cu n p.1) (cu (n+1) p.1) (p.2 - n)) := by
    intro h; rw [fs, ka1 (by linarith)]; simp
  have s0 : T ≤ n + 2 → sn e (cu n p.1) (cu (n+1) p.1) (p.2 - n) (T - n) u =
      cu (n+1) p.1 + (u * min 1 (min (4*(T-n)) (2-2*(p.2-n)))) • (e (cu n p.1) - cu (n+1) p.1) := by
    intro h; rw [sn, ka0 (by linarith), zero_smul, add_zero]
  have s1 : n + 1 < T → T ≤ n + 2 → sn e (cu n p.1) (cu (n+1) p.1) (p.2 - n) (T - n) u =
      M e (cu n p.1) (cu (n+1) p.1) (p.2 - n) := by
    intro h h'
    have hu' : u = 1 := hu.resolve_left (by intro h; linarith)
    rw [s0 h', hu', one_mul, min_eq_right (by linarith : 2 - 2*(p.2 - n) ≤ 4*(T-n)), M]
  by_cases c1 : T < n + 1/2
  · rcases h1.trans hT |>.eq_or_lt with c0 | c0
    · have ht : p.2 = n := by linarith
      have : P e n p T u = p.1 := by
        rw [P, f0 (by linarith), s0 (by linarith), ← c0, sub_self, mul_zero,
          min_eq_left (by linarith : (0:ℝ) ≤ 2 - 2*(p.2 - n)), min_eq_right zero_le_one, mul_zero,
          zero_smul, add_zero, mk_cu]
      rw [this, show T = p.2 by linarith]
      exact hp
    · refine ⟨n, Or.inl ⟨c0, c1, ?_⟩⟩
      rw [P, cu_mk, f0 (by linarith)]; exact hc
  push Not at c1
  by_cases c2 : T ≤ n + 1
  · refine ⟨n, Or.inr ⟨by dsimp only; linarith, by dsimp only; linarith, ?_, ?_⟩⟩
    · rw [P, cu_mk, f0 c2]; exact hc
    · rw [P, cu_mk, cu_mk', f0 c2, s0 (by linarith)]
      by_cases ht : n + 1/2 ≤ p.2
      · refine N_star (hN ht) ⟨mul_nonneg hu0 ?_, mul_le_one₀ hu1 ?_ (min_le_left _ _)⟩ <;>
          exact le_min (by norm_num) (le_min (by linarith) (by linarith))
      · push Not at ht
        have hu' : u = 1 := hu.resolve_left (by intro h; linarith)
        rw [hu', one_mul, min_eq_left (le_min (by linarith) (by linarith)), one_smul,
          add_sub_cancel]
        exact N_refl (hm _ hc)
  push Not at c2
  by_cases c3 : T < n + 3/2
  · refine ⟨n+1, Or.inl ⟨by push_cast; linarith, by push_cast; linarith, ?_⟩⟩
    rw [P, cu_mk', s1 c2 (by linarith)]; exact hM
  push Not at c3
  by_cases c4 : T ≤ n + 2
  · refine ⟨n+1, Or.inr ⟨by push_cast; linarith, by push_cast; linarith, ?_, ?_⟩⟩
    · rw [P, cu_mk', s1 c2 c4]; exact hM
    · rw [P, cu_two, cu_mk', cu_mk, s1 c2 c4, f1 c3]; exact N_refl (hm _ hM)
  push Not at c4
  by_cases c5 : T < n + 5/2
  · refine ⟨n+1+1, Or.inl ⟨by push_cast; linarith, by push_cast; linarith, ?_⟩⟩
    rw [P, cu_two, cu_mk, f1 c3]; exact hm _ hM
  push Not at c5
  have hu' : u = 1 := hu.resolve_left (by intro h; linarith)
  rw [hu', P_final h1 c5]
  exact diag_mem (hm _ hM) (hi _ hM) T

theorem P_cont {V : Set E} {e : E → E} (he : ContinuousOn e V) (hm : ∀ x ∈ V, e x ∈ V)
    {D : Type} [TopologicalSpace D] {q : D → (E × E) × ℝ} (hq : Continuous q)
    (hqm : ∀ d, q d ∈ Te V e) {T u : D → ℝ} (hT : Continuous T) (hu : Continuous u) (n : ℤ) :
    ContinuousOn (fun d => P e n (q d) (T d) (u d)) {d | (n:ℝ) ≤ (q d).2 ∧ (q d).2 ≤ n + 1} := by
  set S := {d | (n:ℝ) ≤ (q d).2 ∧ (q d).2 ≤ n + 1}
  have hc : ContinuousOn (fun d => cu n (q d).1) S :=
    ((cu_cont n).comp (continuous_fst.comp hq)).continuousOn
  have ho : ContinuousOn (fun d => cu (n+1) (q d).1) S :=
    ((cu_cont (n+1)).comp (continuous_fst.comp hq)).continuousOn
  have hec : ContinuousOn (fun d => e (cu n (q d).1)) S :=
    he.comp hc fun d hd => (stage (hqm d) hd.1 hd.2).1
  have hM : ContinuousOn (fun d => M e (cu n (q d).1) (cu (n+1) (q d).1) ((q d).2 - n)) S := by
    unfold M
    exact ho.add ((by fun_prop : Continuous fun d => min 1 (2 - 2*((q d).2 - n))).continuousOn.smul
      (hec.sub ho))
  have heM : ContinuousOn (fun d => e (M e (cu n (q d).1) (cu (n+1) (q d).1) ((q d).2 - n))) S := by
    refine he.comp hM fun d hd => ?_
    obtain ⟨a, b⟩ := stage (hqm d) hd.1 hd.2
    exact M_mem hm a (by linarith [hd.2]) (fun h => b (by linarith))
  have h1 : ContinuousOn (fun d => fs e (cu n (q d).1) (cu (n+1) (q d).1) ((q d).2 - n) (T d - n)) S := by
    unfold fs ka
    exact hc.add ((by fun_prop : Continuous fun d =>
      max 0 (min 1 (4 * (T d - n - 1)))).continuousOn.smul (heM.sub hc))
  have h2 : ContinuousOn (fun d => sn e (cu n (q d).1) (cu (n+1) (q d).1) ((q d).2 - n) (T d - n) (u d)) S := by
    unfold sn ka
    exact (ho.add ((by fun_prop : Continuous fun d =>
      u d * min 1 (min (4 * (T d - n)) (2 - 2 * ((q d).2 - n)))).continuousOn.smul
        (hec.sub ho))).add ((by fun_prop : Continuous fun d =>
      max 0 (min 1 (4 * (T d - n - 2)))).continuousOn.smul (heM.sub hM))
  unfold P mk
  split_ifs
  · exact h1.prodMk h2
  · exact h2.prodMk h1

theorem locfin_Icc : LocallyFinite (fun n : ℤ => Icc (n:ℝ) (n+1)) := by
  intro x
  refine ⟨Ioo (x-1) (x+1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  refine (Set.finite_Icc (⌊x⌋ - 3) (⌊x⌋ + 3)).subset ?_
  rintro n ⟨y, ⟨a, b⟩, c, d⟩
  have e1 := Int.floor_le x
  have e2 := Int.lt_floor_add_one x
  constructor
  · have : ((⌊x⌋ - 3 : ℤ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  · have : (n:ℝ) ≤ ((⌊x⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

theorem telescope {V : Set E} (hV : IsOpen V) {Y : Type} [TopologicalSpace Y]
    (i : C(Y, V)) (r : C(V, Y)) (hr : Function.LeftInverse r i) :
    ∃ W : Set ((E × E) × ℝ), IsOpen W ∧ Nonempty (ContinuousMap.HomotopyEquiv Y ↥W) := by
  classical
  let e : E → E := fun x => if h : x ∈ V then (i (r ⟨x, h⟩)).1 else 0
  have e_of (x : V) : e x.1 = (i (r x)).1 := by simp [e]
  have he : ContinuousOn e V := by
    rw [continuousOn_iff_continuous_restrict]
    have h0 : Continuous fun x : V => (i (r x)).1 := by fun_prop
    exact h0.congr fun x => (e_of x).symm
  have hm : ∀ x ∈ V, e x ∈ V := fun x hx => by rw [e_of ⟨x, hx⟩]; exact (i _).2
  have hi : ∀ x ∈ V, e (e x) = e x := fun x hx => by
    rw [e_of ⟨x, hx⟩, e_of (i (r ⟨x, hx⟩)), hr]
  have eiy (y : Y) : e (i y).1 = (i y).1 := by rw [e_of, hr]
  let H : ↥(Te V e) × unitInterval → E × E := fun d =>
    P e ⌊d.1.1.2⌋ d.1.1 (d.1.1.2 + max 0 (6*(d.2:ℝ) - 3)) (min 1 (2*(d.2:ℝ)))
  have cond (d : ↥(Te V e) × unitInterval) :
      d.1.1.2 + max 0 (6*(d.2:ℝ) - 3) = d.1.1.2 ∨ min 1 (2*(d.2:ℝ)) = 1 := by
    rcases le_total (d.2:ℝ) (1/2) with h | h
    · left; rw [max_eq_left (by linarith), add_zero]
    · right; exact min_eq_left (by linarith)
  have hH (n : ℤ) (d : ↥(Te V e) × unitInterval) (h1 : (n:ℝ) ≤ d.1.1.2) (h2 : d.1.1.2 ≤ n + 1) :
      H d = P e n d.1.1 (d.1.1.2 + max 0 (6*(d.2:ℝ) - 3)) (min 1 (2*(d.2:ℝ))) := by
    rcases h2.eq_or_lt with h | h
    · have hf : ⌊d.1.1.2⌋ = n + 1 := by
        rw [h]; exact_mod_cast Int.floor_intCast (R := ℝ) (n+1)
      have hs := (stage d.1.2 (n := n+1) (by push_cast; linarith) (by push_cast; linarith)).1
      change P e ⌊d.1.1.2⌋ _ _ _ = _
      rw [hf]
      exact compat (hi _ hs) h (by linarith [le_max_left 0 (6*(d.2:ℝ) - 3)]) (cond d)
    · have hf : ⌊d.1.1.2⌋ = n := Int.floor_eq_iff.mpr ⟨h1, h⟩
      change P e ⌊d.1.1.2⌋ _ _ _ = _
      rw [hf]
  have Hc : Continuous H := by
    have lf := locfin_Icc.preimage_continuous
      (g := fun d : ↥(Te V e) × unitInterval => d.1.1.2) (by fun_prop)
    refine lf.continuous ?_ (fun n => isClosed_Icc.preimage (by fun_prop)) (fun n => ?_)
    · refine eq_univ_of_forall fun d => mem_iUnion.mpr ⟨⌊d.1.1.2⌋, Int.floor_le _, ?_⟩
      exact (Int.lt_floor_add_one _).le
    · refine (P_cont he hm (q := fun d : ↥(Te V e) × unitInterval => d.1.1) (by fun_prop)
        (fun d => d.1.2) (T := fun d => d.1.1.2 + max 0 (6*(d.2:ℝ) - 3))
        (u := fun d => min 1 (2*(d.2:ℝ))) (by fun_prop) (by fun_prop) n).congr ?_
      exact fun d hd => hH n d hd.1 hd.2
  have Hm (d : ↥(Te V e) × unitInterval) :
      (H d, d.1.1.2 + max 0 (6*(d.2:ℝ) - 3)) ∈ Te V e :=
    P_mem hm hi d.1.2 (Int.floor_le _) (Int.lt_floor_add_one _).le
      (by linarith [le_max_left 0 (6*(d.2:ℝ) - 3)]) (cond d)
      (le_min zero_le_one (by linarith [d.2.2.1])) (min_le_left _ _)
  have H0 (p : ↥(Te V e)) : H (p, 0) = p.1.1 := by
    change P e _ _ _ _ = _
    have a : max 0 (6*(((0:unitInterval)):ℝ) - 3) = 0 := by norm_num
    have b : min 1 (2*(((0:unitInterval)):ℝ)) = 0 := by norm_num
    dsimp only
    rw [a, b, P, fs, sn, ka0 (by linarith [Int.lt_floor_add_one p.1.2]),
      ka0 (by linarith [Int.lt_floor_add_one p.1.2])]
    simp only [zero_mul, zero_smul, add_zero, mk_cu]
  let z : ↥(Te V e) → E := fun p =>
    e (M e (cu ⌊p.1.2⌋ p.1.1) (cu (⌊p.1.2⌋+1) p.1.1) (p.1.2 - ⌊p.1.2⌋))
  have a3 : max 0 (6*(((1:unitInterval)):ℝ) - 3) = 3 := by norm_num
  have H1 (p : ↥(Te V e)) : H (p, 1) = (z p, z p) := by
    change P e _ _ _ _ = _
    have b : min 1 (2*(((1:unitInterval)):ℝ)) = 1 := by norm_num
    dsimp only
    rw [a3, b, P_final (Int.floor_le _) (by linarith [Int.floor_le p.1.2])]
  have Mm (p : ↥(Te V e)) :
      M e (cu ⌊p.1.2⌋ p.1.1) (cu (⌊p.1.2⌋+1) p.1.1) (p.1.2 - ⌊p.1.2⌋) ∈ V := by
    obtain ⟨a, b⟩ := stage p.2 (Int.floor_le _) (Int.lt_floor_add_one _).le
    exact M_mem hm a (by linarith [Int.lt_floor_add_one p.1.2]) (fun h => b (by linarith))
  have zV (p : ↥(Te V e)) : z p ∈ V := hm _ (Mm p)
  have ez (p : ↥(Te V e)) : e (z p) = z p := hi _ (Mm p)
  have zc : Continuous z := by
    have : z = fun p => (H (p, 1)).1 := funext fun p => by rw [H1]
    rw [this]; fun_prop
  let f : C(Y, ↥(Te V e)) :=
    ⟨fun y => ⟨(((i y).1, (i y).1), 0), diag_mem (i y).2 (eiy y) 0⟩, by fun_prop⟩
  let g : C(↥(Te V e), Y) := ⟨fun p => r ⟨z p, zV p⟩, by fun_prop⟩
  have ig (p : ↥(Te V e)) : (i (g p)).1 = z p := by
    change (i (r ⟨z p, zV p⟩)).1 = z p
    rw [← e_of ⟨z p, zV p⟩]; exact ez p
  let G : C(↥(Te V e), ↥(Te V e)) :=
    ⟨fun p => ⟨((z p, z p), p.1.2 + 3), diag_mem (zV p) (ez p) _⟩, by fun_prop⟩
  let K : ContinuousMap.Homotopy (ContinuousMap.id ↥(Te V e)) G :=
    { toFun := fun q => ⟨(H (q.2, q.1), q.2.1.2 + max 0 (6*(q.1:ℝ) - 3)), Hm (q.2, q.1)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun p => by
        apply Subtype.ext
        change (H (p, 0), p.1.2 + max 0 (6*(((0:unitInterval)):ℝ) - 3)) = p.1
        rw [H0, show max 0 (6*(((0:unitInterval)):ℝ) - 3) = 0 by norm_num, add_zero]
      map_one_left := fun p => by
        apply Subtype.ext
        change (H (p, 1), p.1.2 + max 0 (6*(((1:unitInterval)):ℝ) - 3)) = ((z p, z p), p.1.2 + 3)
        rw [H1, a3] }
  let L : ContinuousMap.Homotopy (f.comp g) G :=
    { toFun := fun q => ⟨((z q.2, z q.2), (q.1:ℝ) * (q.2.1.2 + 3)), diag_mem (zV _) (ez _) _⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun p => by
        apply Subtype.ext
        change ((z p, z p), (((0:unitInterval)):ℝ) * (p.1.2 + 3)) = (((i (g p)).1, (i (g p)).1), 0)
        rw [ig]; simp
      map_one_left := fun p => by
        apply Subtype.ext
        change ((z p, z p), (((1:unitInterval)):ℝ) * (p.1.2 + 3)) = ((z p, z p), p.1.2 + 3)
        simp }
  have gf : g.comp f = ContinuousMap.id Y := by
    ext y
    change r ⟨z (f y), zV (f y)⟩ = y
    have : z (f y) = (i y).1 := by
      change e (M e (cu ⌊(0:ℝ)⌋ ((i y).1, (i y).1)) (cu (⌊(0:ℝ)⌋+1) ((i y).1, (i y).1)) _) = _
      rw [cu_diag, cu_diag, M, eiy, sub_self, smul_zero, add_zero, eiy]
    have h2 : (⟨z (f y), zV (f y)⟩ : V) = i y := Subtype.ext this
    rw [h2, hr]
  refine ⟨Te V e, isOpen_Te hV he, ⟨⟨f, g, ?_, ?_⟩⟩⟩
  · rw [gf]
  · exact ContinuousMap.Homotopic.trans ⟨L⟩ ⟨K.symm⟩

end tel
end OMA_Helpers

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro d V hV Y _ i r hr
  obtain ⟨W, hW, ⟨h⟩⟩ := OMA_Helpers.telescope hV i r hr
  exact OMA_Helpers.open_cw hW h
