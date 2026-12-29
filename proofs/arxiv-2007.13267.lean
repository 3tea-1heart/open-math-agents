import OMAStatements.S_arxiv_2007_13267
import Mathlib

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2007_13267
open scoped ENNReal Topology

namespace BRWH

structure Geo {Γ : Type*} [Group Γ] (S : Finset Γ) : Prop where
  symm : ∀ x ∈ S, x⁻¹ ∈ S
  gen : GeneratesSemigroup (S : Set Γ)
  hyp : IsWordHyperbolic S

/-- Gromov product at the identity. -/
noncomputable def gp {Γ : Type*} [Group Γ] (S : Finset Γ) (x y : Γ) : ℝ := gromovProduct S 1 x y

/-- `T` freely generates a quasi-geodesic semigroup, all constants at most `L`. -/
structure FreeSet {Γ : Type*} [Group Γ] (S T : Finset Γ) (L : ℝ) : Prop where
  sep : ∀ z ∈ T, ∀ z' ∈ T, z ≠ z' → ∀ u u' : List Γ, (∀ y ∈ u, y ∈ T) → (∀ y ∈ u', y ∈ T) →
    gp S (z * u.prod) (z' * u'.prod) ≤ L
  len : ∀ z ∈ T, (wordLength S z : ℝ) ≤ L
  prog : ∀ u u' : List Γ, (∀ y ∈ u, y ∈ T) → (∀ y ∈ u', y ∈ T) →
    (u.length : ℝ) - L ≤ gp S u.prod (u.prod * u'.prod)

noncomputable def R {Γ : Type*} [Group Γ] (μ : PMF Γ) : ℝ≥0∞ := ENNReal.ofReal (spectralRadius μ)⁻¹

noncomputable def Gr {Γ : Type*} [Group Γ] (μ : PMF Γ) (r : ℝ≥0∞) (x : Γ) : ℝ≥0∞ :=
  ∑' n, walkLaw μ n x * r ^ n

open Classical in
/-- Probability that the walk from `1` first hits `x` at time `n`. -/
noncomputable def fp {Γ : Type*} [Group Γ] (μ : PMF Γ) : ℕ → Γ → ℝ≥0∞
  | 0, x => if x = 1 then 1 else 0
  | n + 1, x => if x = 1 then 0 else ∑' s, μ s * fp μ n (s⁻¹ * x)

open Classical in
/-- Walk from `1` killed on `D`: mass at `y` at time `n` of the paths all of whose positions avoid `D`. -/
noncomputable def kwalk {Γ : Type*} [Group Γ] (μ : PMF Γ) (D : Set Γ) : ℕ → Γ → ℝ≥0∞
  | 0, y => if y = 1 ∧ y ∉ D then 1 else 0
  | n + 1, y => if y ∈ D then 0 else ∑' s, kwalk μ D n (y * s⁻¹) * μ s

/-- Mean of the offspring law truncated at `Q`. -/
noncomputable def lamQ (ν : PMF ℕ) (Q : ℕ) : ℝ≥0∞ := ∑' k : ℕ, ((min k Q : ℕ) : ℝ≥0∞) * ν k

/-- Word at address `s` (addresses are reversed, as in the statement). -/
def treeWord {Γ : Type*} [Group Γ] {b : ℕ} (e : List (Fin b) → Fin b → Γ) : List (Fin b) → Γ
  | [] => 1
  | i :: s => treeWord e s * e s i

def visited {Γ : Type*} [Group Γ] (mark : List ℕ → ℕ × Γ) : Set Γ :=
  position mark '' {u | isVertex mark u}

/-- The sites that a path to `x` normally passes. -/
def good {Γ : Type*} [Group Γ] (S : Finset Γ) (ε : ℝ) (x : Γ) : Set Γ :=
  {y | (wordLength S y : ℝ) ≤ (1 - ε) * wordLength S x ∧ (1 - 3 * ε) * wordLength S x ≤ gp S x y}

/-- Word metric. -/
noncomputable def geo_d {Γ : Type*} [Group Γ] (S : Finset Γ) (x y : Γ) : ℝ := wordLength S (x⁻¹ * y)

section Geometry
variable {Γ : Type*} [Group Γ] {S : Finset Γ}

theorem geo_wl_spec (h : Geo S) (x : Γ) :
    ∃ w : List Γ, (∀ y ∈ w, y ∈ S) ∧ w.prod = x ∧ w.length = wordLength S x := by
  have hne : {n | ∃ w : List Γ, (∀ y ∈ w, y ∈ S) ∧ w.prod = x ∧ w.length = n}.Nonempty := by
    obtain ⟨w, -, hw, hx⟩ := h.gen x
    exact ⟨w.length, w, fun y hy => by simpa using hw y hy, hx, rfl⟩
  exact Nat.sInf_mem hne

theorem geo_wl_le {w : List Γ} (hw : ∀ y ∈ w, y ∈ S) : wordLength S w.prod ≤ w.length :=
  Nat.sInf_le ⟨w, hw, rfl, rfl⟩

theorem geo_wl_one : wordLength S (1 : Γ) = 0 := by
  have := geo_wl_le (S := S) (w := []) (by simp)
  simpa using this

theorem geo_wl_mul (h : Geo S) (x y : Γ) :
    wordLength S (x * y) ≤ wordLength S x + wordLength S y := by
  obtain ⟨u, hu, rfl, hul⟩ := geo_wl_spec h x
  obtain ⟨v, hv, rfl, hvl⟩ := geo_wl_spec h y
  have := geo_wl_le (S := S) (w := u ++ v) (by
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    exacts [hu z hz, hv z hz])
  rw [List.prod_append, List.length_append] at this
  omega

theorem geo_wl_inv_le (h : Geo S) (x : Γ) : wordLength S x⁻¹ ≤ wordLength S x := by
  obtain ⟨u, hu, rfl, hul⟩ := geo_wl_spec h x
  rw [← hul, List.prod_inv_reverse]
  refine (geo_wl_le ?_).trans (by simp)
  intro y hy
  simp only [List.mem_reverse, List.mem_map] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact h.symm z (hu z hz)

theorem geo_ball_finite (h : Geo S) (n : ℕ) : {x : Γ | wordLength S x ≤ n}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton (1 : Γ)).subset ?_
    intro x hx
    obtain ⟨u, hu, rfl, hul⟩ := geo_wl_spec h x
    have hx' : wordLength S u.prod ≤ 0 := hx
    have : u = [] := List.length_eq_zero_iff.1 (by omega)
    simp [this]
  | succ n ih =>
    refine ((Set.finite_singleton (1 : Γ)).union
      (Set.Finite.image2 (· * ·) S.finite_toSet ih)).subset ?_
    intro x hx
    obtain ⟨u, hu, rfl, hul⟩ := geo_wl_spec h x
    rcases u with _ | ⟨s, u⟩
    · left; simp
    · right
      refine ⟨s, by simpa using hu s (by simp), u.prod, ?_, by simp⟩
      have := geo_wl_le (S := S) (w := u) (fun y hy => hu y (by simp [hy]))
      simp only [Set.mem_ofPred_eq, List.length_cons] at hx hul ⊢
      omega

theorem geo_d_nonneg (x y : Γ) : 0 ≤ geo_d S x y := Nat.cast_nonneg _

theorem geo_d_self (x : Γ) : geo_d S x x = 0 := by simp [geo_d, geo_wl_one]

theorem geo_d_comm (h : Geo S) (x y : Γ) : geo_d S x y = geo_d S y x := by
  have a := geo_wl_inv_le h (x⁻¹ * y)
  have b := geo_wl_inv_le h (y⁻¹ * x)
  simp only [mul_inv_rev, inv_inv] at a b
  simp only [geo_d]
  exact_mod_cast le_antisymm b a

theorem geo_d_tri (h : Geo S) (x y z : Γ) : geo_d S x z ≤ geo_d S x y + geo_d S y z := by
  have a := geo_wl_mul h (x⁻¹ * y) (y⁻¹ * z)
  rw [show x⁻¹ * y * (y⁻¹ * z) = x⁻¹ * z by group] at a
  simp only [geo_d]
  exact_mod_cast a

theorem geo_d_mul (g x y : Γ) : geo_d S (g * x) (g * y) = geo_d S x y := by
  simp only [geo_d]
  rw [show (g * x)⁻¹ * (g * y) = x⁻¹ * y by group]

theorem geo_d_act (f y : Γ) : geo_d S 1 (f * y) = geo_d S f⁻¹ y := by simp [geo_d]

theorem geo_d_inv (f : Γ) : geo_d S f⁻¹ 1 = geo_d S 1 f := by simp [geo_d]

theorem geo_wl_d (x : Γ) : (wordLength S x : ℝ) = geo_d S 1 x := by simp [geo_d]

theorem geo_gp_d (x y : Γ) : gp S x y = (geo_d S 1 x + geo_d S 1 y - geo_d S x y) / 2 := by
  simp [gp, gromovProduct, geo_d]

theorem geo_gp_comm (h : Geo S) (x y : Γ) : gp S x y = gp S y x := by
  rw [geo_gp_d, geo_gp_d, geo_d_comm h x y]; ring

/-- The four point condition and its form for Gromov products. -/
def geo_hyp {Γ : Type*} [Group Γ] (S : Finset Γ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ (∀ w x y z : Γ, geo_d S x y + geo_d S w z ≤
    max (geo_d S w y + geo_d S x z) (geo_d S w x + geo_d S y z) + 2 * δ) ∧
  ∀ (a : ℝ) (x z y : Γ), a ≤ gp S x z → a ≤ gp S z y → a - δ ≤ gp S x y

theorem geo_exists_hyp (h : Geo S) : ∃ δ : ℝ, geo_hyp S δ := by
  obtain ⟨δ, h0, hd⟩ := h.hyp
  refine ⟨δ, h0, ?_, ?_⟩
  · intro w x y z
    have := hd w x y z
    simp only [gromovProduct] at this
    simp only [geo_d]
    rcases min_choice (((wordLength S (w⁻¹ * x) : ℝ) + wordLength S (w⁻¹ * z) -
      wordLength S (x⁻¹ * z)) / 2) (((wordLength S (w⁻¹ * y) : ℝ) + wordLength S (w⁻¹ * z) -
      wordLength S (y⁻¹ * z)) / 2) with e | e
    · rw [e] at this
      have := le_max_left ((wordLength S (w⁻¹ * y) : ℝ) + wordLength S (x⁻¹ * z))
        ((wordLength S (w⁻¹ * x) : ℝ) + wordLength S (y⁻¹ * z))
      linarith
    · rw [e] at this
      have := le_max_right ((wordLength S (w⁻¹ * y) : ℝ) + wordLength S (x⁻¹ * z))
        ((wordLength S (w⁻¹ * x) : ℝ) + wordLength S (y⁻¹ * z))
      linarith
  · intro a x z y h1 h2
    have := hd 1 x y z
    rw [geo_gp_comm h] at h2
    exact (sub_le_sub_right (le_min h1 h2) δ).trans this

theorem geo_prefix (h : Geo S) (x : Γ) (n : ℕ) (hn : (n : ℝ) ≤ geo_d S 1 x) :
    ∃ p, geo_d S 1 p = n ∧ geo_d S p x = geo_d S 1 x - n := by
  rw [← geo_wl_d] at hn
  have hn : n ≤ wordLength S x := by exact_mod_cast hn
  obtain ⟨u, hu, rfl, hul⟩ := geo_wl_spec h x
  have a := geo_wl_le (S := S) (w := u.take n) (fun y hy => hu y (List.mem_of_mem_take hy))
  have b := geo_wl_le (S := S) (w := u.drop n) (fun y hy => hu y (List.mem_of_mem_drop hy))
  have e : (u.take n).prod * (u.drop n).prod = u.prod := List.prod_take_mul_prod_drop ..
  have e' : (u.take n).prod⁻¹ * u.prod = (u.drop n).prod := by rw [← e]; group
  have c := geo_wl_mul h (u.take n).prod (u.drop n).prod
  rw [e] at c
  simp only [List.length_take, List.length_drop] at a b
  refine ⟨(u.take n).prod, ?_, ?_⟩
  · rw [← geo_wl_d]; norm_cast; omega
  · rw [← geo_wl_d, geo_d, e', eq_sub_iff_add_eq]; norm_cast; omega

theorem geo_far_point (h : Geo S) {δ : ℝ} (hδ : geo_hyp S δ) (H : Subgroup Γ)
    (hx : ∀ N : ℕ, ∃ x : Γ, ∀ f ∈ H, geo_d S 1 f ≤ N → (N : ℝ) ≤ gp S (f * x) x) (N : ℕ) :
    ∃ p : Γ, (N : ℝ) ≤ geo_d S 1 p ∧ ∀ f ∈ H, geo_d S 1 f ≤ N →
      geo_d S (f * p) p ≤ |geo_d S 1 (f * p) - geo_d S 1 p| + 6 * δ := by
  obtain ⟨h0, h4, h3⟩ := hδ
  obtain ⟨m, hm⟩ := exists_nat_gt δ
  obtain ⟨x, hx⟩ := hx (2 * N + m)
  have h1 := hx 1 H.one_mem (by rw [geo_d_self]; positivity)
  rw [one_mul, geo_gp_d, geo_d_self] at h1
  push_cast at h1 hx
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  obtain ⟨p, hp, hpx⟩ := geo_prefix h x (N + m) (by push_cast; linarith)
  push_cast at hp hpx
  refine ⟨p, by linarith, fun f hfH hf => ?_⟩
  have g1 := hx f hfH (by linarith)
  have g2 := h4 1 f⁻¹ p x
  have g3 := geo_d_tri h 1 f⁻¹ p
  have g4 := geo_d_tri h f⁻¹ 1 p
  have g5 := geo_d_inv (S := S) f
  rw [geo_d_comm h 1 f⁻¹] at g2 g3
  rw [← geo_d_act f p] at g2 g3 g4
  rw [← geo_d_act f x] at g2
  have g6 : geo_d S 1 (f * p) + geo_d S 1 x ≤ geo_d S 1 p + geo_d S 1 (f * x) + 2 * δ := by
    rcases max_choice (geo_d S 1 p + geo_d S 1 (f * x)) (geo_d S f⁻¹ 1 + geo_d S p x) with e | e
    · rw [e] at g2; exact g2
    · rw [e] at g2; linarith
  have g7 : geo_d S 1 (f * p) - δ ≤ gp S (f * p) (f * x) := by
    rw [geo_gp_d, geo_d_mul]; linarith
  have g8 : geo_d S 1 p ≤ gp S x p := by
    rw [geo_gp_d, geo_d_comm h x p]; linarith
  have key : ∀ a, a ≤ geo_d S 1 (f * p) → a ≤ geo_d S 1 p → a - 3 * δ ≤ gp S (f * p) p := by
    intro a a1 a2
    have b1 := h3 (a - δ) (f * p) (f * x) x (by linarith) (by linarith)
    have b2 := h3 (a - δ - δ) (f * p) x p b1 (by linarith)
    linarith
  rw [geo_gp_d] at key
  rcases le_total (geo_d S 1 (f * p)) (geo_d S 1 p) with e | e
  · have := key _ le_rfl e
    rw [abs_of_nonpos (by linarith)]; linarith
  · have := key _ e le_rfl
    rw [abs_of_nonneg (by linarith)]; linarith

theorem geo_tau (h : Geo S) {δ D : ℝ} (hδ : geo_hyp S δ) (H : Subgroup Γ) (p : ℕ → Γ)
    (hp : ∀ N : ℕ, (N : ℝ) ≤ geo_d S 1 (p N))
    (hD : ∀ N : ℕ, ∀ f ∈ H, geo_d S 1 f ≤ N →
      geo_d S (f * p N) (p N) ≤ |geo_d S 1 (f * p N) - geo_d S 1 (p N)| + D) :
    ∃ τ : H → ℝ, (∀ f g, |τ (f * g) - τ f - τ g| ≤ 2 * δ) ∧ ∀ K : ℝ, {f | |τ f| ≤ K}.Finite := by
  obtain ⟨h0, h4, h3⟩ := hδ
  have hU : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hbd : ∀ (f : Γ) (N : ℕ), |geo_d S 1 (f * p N) - geo_d S 1 (p N)| ≤ geo_d S 1 f := by
    intro f N
    have g3 := geo_d_tri h 1 f⁻¹ (p N)
    have g4 := geo_d_tri h f⁻¹ 1 (p N)
    rw [geo_d_comm h 1 f⁻¹] at g3
    rw [geo_d_inv, ← geo_d_act] at g3 g4
    rw [abs_le]
    constructor <;> linarith
  have hlim : ∀ f : H, ∃ t : ℝ, Tendsto (fun N => geo_d S 1 (f * p N) - geo_d S 1 (p N))
      (hyperfilter ℕ : Ultrafilter ℕ) (𝓝 t) := by
    intro f
    obtain ⟨t, -, ht⟩ := (isCompact_Icc (a := -geo_d S 1 (f : Γ))
      (b := geo_d S 1 (f : Γ))).ultrafilter_le_nhds
      ((hyperfilter ℕ).map (fun N => geo_d S 1 (f * p N) - geo_d S 1 (p N))) (by
        rw [le_principal_iff]
        exact Filter.mem_map.2 (Filter.univ_mem' fun N => abs_le.1 (hbd f N)))
    exact ⟨t, ht⟩
  choose τ hτ using hlim
  refine ⟨τ, fun f g => ?_, fun K => ?_⟩
  · refine le_of_tendsto (((hτ (f * g)).sub (hτ f)).sub (hτ g)).abs ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (geo_d S 1 (f : Γ) + geo_d S 1 (g : Γ) + δ + |D|)
    filter_upwards [hU (eventually_ge_atTop m)] with N hN
    have hN' : (m : ℝ) ≤ N := by exact_mod_cast hN
    have hpN := hp N
    have n1 := geo_d_nonneg (S := S) 1 (f : Γ)
    have n2 := geo_d_nonneg (S := S) 1 (g : Γ)
    have n3 := abs_nonneg D
    have n4 := le_abs_self D
    have a1 := h4 1 (f : Γ)⁻¹ (g * p N) (p N)
    have a2 := h4 1 (f : Γ)⁻¹ (p N) (g * p N)
    have a3 := hD N g g.2 (by linarith)
    have b1 := hbd f N
    have b2 := hbd g N
    have b3 := abs_le.1 (hbd (f * g) N)
    have b4 := geo_wl_mul h (f : Γ) g
    have b4 : geo_d S 1 (f * g : Γ) ≤ geo_d S 1 (f : Γ) + geo_d S 1 (g : Γ) := by
      rw [← geo_wl_d, ← geo_wl_d, ← geo_wl_d]
      exact_mod_cast b4
    have a3 := a3.trans (add_le_add_left b2 D)
    have b1 := abs_le.1 b1
    have b2 := abs_le.1 b2
    rw [geo_d_comm h 1 (f : Γ)⁻¹, geo_d_inv] at a1 a2
    rw [geo_d_comm h (p N) (g * p N)] at a2
    rw [← geo_d_act, ← geo_d_act (f : Γ) (p N), ← mul_assoc] at a1
    rw [← geo_d_act, ← geo_d_act (f : Γ) (g * p N), ← mul_assoc] at a2
    simp only [Subgroup.coe_mul]
    have c1 : geo_d S 1 (f * g * p N : Γ) + geo_d S 1 (p N) ≤
        geo_d S 1 (f * p N : Γ) + geo_d S 1 (g * p N : Γ) + 2 * δ := by
      by_contra hc
      push Not at hc
      rcases le_max_iff.1 (sub_le_iff_le_add.2 a1) with e | e <;> linarith [b1.1, b2.1, b3.1]
    have c2 : geo_d S 1 (f * p N : Γ) + geo_d S 1 (g * p N : Γ) ≤
        geo_d S 1 (f * g * p N : Γ) + geo_d S 1 (p N) + 2 * δ := by
      by_contra hc
      push Not at hc
      rcases le_max_iff.1 (sub_le_iff_le_add.2 a2) with e | e <;> linarith [b1.1, b2.1, b3.1]
    rw [abs_le]
    constructor <;> linarith
  · by_contra hinf
    obtain ⟨m, hm⟩ := exists_nat_ge (K + 1 + D)
    obtain ⟨A, hA, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      ((geo_ball_finite h m).toFinset.card + 1)
    have ev : ∀ᶠ N : ℕ in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), ∀ f ∈ A,
        geo_d S 1 (f : Γ) ≤ N ∧ |geo_d S 1 (f * p N) - geo_d S 1 (p N)| < K + 1 := by
      rw [Filter.eventually_all_finset]
      intro f hf
      obtain ⟨k, hk⟩ := exists_nat_ge (geo_d S 1 (f : Γ))
      filter_upwards [hU (eventually_ge_atTop k), (hτ f).abs.eventually_lt_const
        (lt_of_le_of_lt (hA hf) (lt_add_one K))] with N h1 h2
      exact ⟨hk.trans (by exact_mod_cast h1), h2⟩
    obtain ⟨N, hN⟩ := ev.exists
    have := Finset.card_le_card_of_injOn (fun f : H => ((f : Γ) * p N)⁻¹ * p N) (s := A)
      (t := (geo_ball_finite h m).toFinset) (by
        intro f hf
        have a := hD N f f.2 (hN f hf).1
        have b := (hN f hf).2
        have c : geo_d S (f * p N) (p N) ≤ m := by linarith
        simp only [geo_d] at c
        simpa using (by exact_mod_cast c : wordLength S (((f : Γ) * p N)⁻¹ * p N) ≤ m)) (by
        intro f _ g _ hfg
        simpa using hfg)
    omega

theorem geo_vc (τ : Γ → ℝ) {E : ℝ} (hE : 0 ≤ E) (hq : ∀ f g, |τ (f * g) - τ f - τ g| ≤ E)
    (hfin : ∀ K : ℝ, {f | |τ f| ≤ K}.Finite) : ∃ g : Γ, (Subgroup.zpowers g).FiniteIndex := by
  by_cases hb : ∃ K, ∀ f, |τ f| ≤ K
  · obtain ⟨K, hK⟩ := hb
    have : Finite Γ := Set.finite_univ_iff.1 ((hfin K).subset (fun f _ => hK f))
    exact ⟨1, inferInstance⟩
  · push Not at hb
    obtain ⟨T, hT⟩ : ∃ h, E + 1 ≤ τ h := by
      obtain ⟨h, hh⟩ := hb (3 * E + 1)
      rcases le_or_gt 0 (τ h) with h0 | h0
      · rw [abs_of_nonneg h0] at hh
        exact ⟨h, by linarith⟩
      · rw [abs_of_neg h0] at hh
        have a := hq 1 1
        have b := hq h h⁻¹
        rw [mul_one, abs_le] at a
        rw [mul_inv_cancel, abs_le] at b
        exact ⟨h⁻¹, by linarith [a.1, a.2, b.1, b.2]⟩
    have key : ∀ m : ℕ, ∀ f, |τ f| ≤ τ T + E + m → ∃ n : ℤ, |τ (T ^ n * f)| ≤ τ T + E := by
      intro m
      induction m with
      | zero => intro f hf; exact ⟨0, by simpa using hf⟩
      | succ m ih =>
        intro f hf
        by_cases hs : |τ f| ≤ τ T + E
        · exact ⟨0, by simpa using hs⟩
        push Not at hs
        push_cast at hf
        rcases le_total (τ f) 0 with h0 | h0
        · rw [abs_of_nonpos h0] at hf hs
          have a := abs_le.1 (hq T f)
          obtain ⟨n, hn⟩ := ih (T * f) (abs_le.2 ⟨by linarith [a.1, a.2], by linarith [a.1, a.2]⟩)
          exact ⟨n + 1, by rwa [zpow_add_one, mul_assoc]⟩
        · rw [abs_of_nonneg h0] at hf hs
          have a := hq T (T⁻¹ * f)
          rw [mul_inv_cancel_left, abs_le] at a
          obtain ⟨n, hn⟩ := ih (T⁻¹ * f) (abs_le.2 ⟨by linarith [a.1, a.2], by linarith [a.1, a.2]⟩)
          exact ⟨n - 1, by rwa [zpow_sub_one, mul_assoc]⟩
    have : Finite (Γ ⧸ Subgroup.zpowers T) := by
      refine Set.finite_univ_iff.1 (((hfin (τ T + E)).image
        (fun b => (QuotientGroup.mk b⁻¹ : Γ ⧸ Subgroup.zpowers T))).subset ?_)
      intro q _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨m, hm⟩ := exists_nat_ge (|τ g⁻¹|)
      obtain ⟨n, hn⟩ := key m g⁻¹ (by linarith)
      refine ⟨T ^ n * g⁻¹, hn, QuotientGroup.eq.2 ?_⟩
      simp
    exact ⟨T, Subgroup.finiteIndex_of_finite_quotient⟩

/-- A subgroup of finite index that fixes a direction makes the group virtually cyclic. -/
theorem geo_dir (h : Geo S) (H : Subgroup Γ) (hH : H.FiniteIndex)
    (hx : ∀ N : ℕ, ∃ x : Γ, ∀ f ∈ H, geo_d S 1 f ≤ N → (N : ℝ) ≤ gp S (f * x) x) :
    ∃ g : Γ, (Subgroup.zpowers g).FiniteIndex := by
  obtain ⟨δ, hδ⟩ := geo_exists_hyp h
  choose p hp hD using geo_far_point h hδ H hx
  obtain ⟨τ, hq, hfin⟩ := geo_tau h hδ H p hp hD
  obtain ⟨g, hg⟩ := geo_vc τ (by linarith [hδ.1]) hq hfin
  refine ⟨g, ⟨?_⟩⟩
  have e : Subgroup.zpowers (g : Γ) = (Subgroup.zpowers g).map H.subtype := by
    rw [MonoidHom.map_zpowers]; rfl
  rw [e, Subgroup.index_map_subtype]
  exact mul_ne_zero hg.index_ne_zero hH.index_ne_zero

/-- Extension lemma. -/
theorem geo_ext (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex) :
    ∃ M : ℕ, ∀ x y : Γ, ∃ f, geo_d S 1 f ≤ M ∧ gp S (f * x) y ≤ M := by
  obtain ⟨δ, hδ⟩ := geo_exists_hyp h
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hm⟩ := exists_nat_gt δ
  obtain ⟨g, hg⟩ := geo_dir h ⊤ inferInstance (by
    intro N
    obtain ⟨x, y, hxy⟩ := hcon (N + m)
    push_cast at hxy
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    refine ⟨x, fun f _ hf => ?_⟩
    have a := hxy f (by linarith)
    have b := hxy 1 (by rw [geo_d_self]; linarith)
    rw [one_mul, geo_gp_comm h] at b
    have := hδ.2.2 (N + m) (f * x) y x a.le b.le
    linarith)
  exact hne g hg

theorem geo_far (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex) (r : ℝ) :
    ∃ u : Γ, r ≤ geo_d S 1 u := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn⟩ := exists_nat_ge r
  have : Finite Γ := Set.finite_univ_iff.1 ((geo_ball_finite h n).subset (fun x _ => by
    have := (hcon x).le.trans hn
    rw [← geo_wl_d] at this
    exact_mod_cast this))
  exact hne 1 inferInstance

theorem geo_len_act (h : Geo S) (g a : Γ) : |geo_d S 1 (g * a) - geo_d S 1 a| ≤ geo_d S 1 g := by
  have g3 := geo_d_tri h 1 g⁻¹ a
  have g4 := geo_d_tri h g⁻¹ 1 a
  rw [geo_d_comm h 1 g⁻¹] at g3
  rw [geo_d_inv, ← geo_d_act] at g3 g4
  rw [abs_le]
  constructor <;> linarith

theorem geo_gp_act (h : Geo S) (g a b : Γ) : |gp S (g * a) (g * b) - gp S a b| ≤ geo_d S 1 g := by
  have a1 := abs_le.1 (geo_len_act h g a)
  have a2 := abs_le.1 (geo_len_act h g b)
  rw [geo_gp_d, geo_gp_d, geo_d_mul, abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

theorem geo_gp_self (x : Γ) : gp S x x = geo_d S 1 x := by
  rw [geo_gp_d, geo_d_self]; ring

/-- Three directions. -/
theorem geo_three (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex) :
    ∃ m : ℕ, ∀ n : ℕ, ∃ u v w : Γ, (n : ℝ) ≤ geo_d S 1 u ∧ (n : ℝ) ≤ geo_d S 1 v ∧
      (n : ℝ) ≤ geo_d S 1 w ∧ gp S u v ≤ m ∧ gp S v w ≤ m ∧ gp S u w ≤ m := by
  obtain ⟨δ, h0, h4, h3⟩ := geo_exists_hyp h
  obtain ⟨M, hM⟩ := geo_ext h hne
  by_contra hcon
  push Not at hcon
  choose n hn using hcon
  choose x hx using fun N : ℕ => geo_far h hne ((n (N + M) : ℝ) + N + M)
  choose f₀ hf₀ hf₀' using fun N : ℕ => hM (x N) (x N)
  have hU : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) (hyperfilter ℕ : Ultrafilter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.mono_left hU
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have alt : ∀ f : Γ, ∀ N : ℕ, geo_d S 1 f ≤ N →
      (N : ℝ) ≤ gp S (f * x N) (x N) ∨ (N : ℝ) ≤ gp S (f * x N) (f₀ N * x N) := by
    intro f N hf
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    by_contra hc
    push Not at hc
    have a1 := abs_le.1 (geo_len_act h f (x N))
    have a2 := abs_le.1 (geo_len_act h (f₀ N) (x N))
    have a3 := hx N
    have a4 := hf₀ N
    have a5 := hf₀' N
    rw [geo_gp_comm h] at a5
    have := hn (N + M) (f * x N) (x N) (f₀ N * x N) (by linarith [a1.1]) (by linarith)
      (by linarith [a2.1]) (by push_cast; linarith [hc.1]) (by push_cast; linarith)
    push_cast at this
    linarith [hc.2]
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, ∀ᶠ N : ℕ in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), f₀ N = g₀ := by
    have : ∀ᶠ N : ℕ in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
        ∃ g ∈ {x : Γ | wordLength S x ≤ M}, f₀ N = g := by
      refine Filter.Eventually.of_forall fun N => ⟨f₀ N, ?_, rfl⟩
      have := hf₀ N
      rw [← geo_wl_d] at this
      exact_mod_cast this
    obtain ⟨g, -, hg⟩ := (Ultrafilter.eventually_exists_mem_iff (geo_ball_finite h M)).1 this
    exact ⟨g, hg⟩
  have x_far : Tendsto (fun N => geo_d S 1 (x N)) (hyperfilter ℕ : Ultrafilter ℕ) atTop :=
    tendsto_atTop_mono (fun N => by
      have := hx N
      have : (0 : ℝ) ≤ n (N + M) := Nat.cast_nonneg _
      linarith) hcast
  let H : Subgroup Γ :=
    { carrier := {f | Tendsto (fun N => gp S (f * x N) (x N)) (hyperfilter ℕ : Ultrafilter ℕ) atTop}
      one_mem' := by
        simpa [geo_gp_self] using x_far
      mul_mem' := by
        intro f g hf hg
        refine tendsto_atTop.2 fun b => ?_
        filter_upwards [tendsto_atTop.1 hf (b + δ),
          tendsto_atTop.1 hg (b + δ + geo_d S 1 f)] with N h1 h2
        have a := abs_le.1 (geo_gp_act h f (g * x N) (x N))
        rw [← mul_assoc] at a
        have := h3 (b + δ) (f * g * x N) (f * x N) (x N) (by linarith [a.1]) h1
        linarith
      inv_mem' := by
        intro f hf
        refine tendsto_atTop.2 fun b => ?_
        filter_upwards [tendsto_atTop.1 hf (b + geo_d S 1 f)] with N h1
        have a := abs_le.1 (geo_gp_act h f (f⁻¹ * x N) (x N))
        rw [mul_inv_cancel_left, geo_gp_comm h (x N)] at a
        linarith [a.2] }
  have hcos : ∀ f : Γ, f ∈ H ∨ g₀⁻¹ * f ∈ H := by
    intro f
    obtain ⟨k, hk⟩ := exists_nat_ge (geo_d S 1 f)
    have ev : ∀ᶠ N : ℕ in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
        (N : ℝ) ≤ gp S (f * x N) (x N) ∨ (N : ℝ) ≤ gp S (f * x N) (g₀ * x N) := by
      filter_upwards [hU (eventually_ge_atTop k), hg₀] with N h1 h2
      rw [← h2]
      exact alt f N (hk.trans (by exact_mod_cast h1))
    rcases Ultrafilter.eventually_or.1 ev with ev | ev
    · left
      exact tendsto_atTop_mono' _ ev hcast
    · right
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [ev, tendsto_atTop.1 hcast (b + geo_d S 1 g₀)] with N h1 h2
      have a := abs_le.1 (geo_gp_act h g₀ (g₀⁻¹ * f * x N) (x N))
      rw [mul_assoc, mul_inv_cancel_left] at a
      rw [mul_assoc]
      linarith [a.1, a.2]
  have hfinq : Finite (Γ ⧸ H) := by
    refine Set.finite_univ_iff.1 ((Set.toFinite
      {(QuotientGroup.mk 1 : Γ ⧸ H), QuotientGroup.mk g₀}).subset ?_)
    intro q _
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective q
    rcases hcos f with hf | hf
    · left; exact (QuotientGroup.eq.2 (by simpa using hf)).symm
    · right; exact (QuotientGroup.eq.2 hf).symm
  obtain ⟨g, hg⟩ := geo_dir h H Subgroup.finiteIndex_of_finite_quotient (by
    intro N
    have ev : ∀ᶠ k : ℕ in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
        ∀ f ∈ {x : Γ | wordLength S x ≤ N}, f ∈ H → (N : ℝ) ≤ gp S (f * x k) (x k) := by
      rw [Filter.eventually_all_finite (geo_ball_finite h N)]
      intro f _
      by_cases hf : f ∈ H
      · filter_upwards [tendsto_atTop.1 (show Tendsto _ _ _ from hf) (N : ℝ)] with k hk _
        exact hk
      · exact Filter.Eventually.of_forall fun k hf' => absurd hf' hf
    obtain ⟨k, hk⟩ := ev.exists
    refine ⟨x k, fun f hf hfN => hk f ?_ hf⟩
    rw [← geo_wl_d] at hfN
    exact_mod_cast hfN)
  exact hne g hg

/-- Two far extensions of a point. -/
theorem geo_split (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Γ) (n : ℕ), geo_d S 1 z + C ≤ n → ∃ e : Bool → Γ,
      (∀ b, geo_d S 1 (e b) = n ∧ geo_d S 1 z - C ≤ gp S z (e b)) ∧
      gp S (e false) (e true) ≤ geo_d S 1 z + C := by
  obtain ⟨δ, h0, h4, h3⟩ := geo_exists_hyp h
  obtain ⟨m, hm⟩ := geo_three h hne
  obtain ⟨D, hD⟩ := exists_nat_ge δ
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have one : ∀ (z v : Γ) (n : ℕ), geo_d S 1 z ≤ n → (n : ℝ) + 2 * (m + δ + 1) ≤ geo_d S 1 v →
      gp S v z⁻¹ ≤ m + δ + 1 → ∃ e, geo_d S 1 e = n ∧ geo_d S 1 z - (m + 2 * δ + 1) ≤ gp S z e ∧
        (n : ℝ) ≤ gp S (z * v) e := by
    intro z v n hzn hv hg
    have hz := geo_d_nonneg (S := S) 1 z
    rw [geo_gp_d, geo_d_comm h v z⁻¹, ← geo_d_act, geo_d_comm h 1 z⁻¹, geo_d_inv] at hg
    obtain ⟨e, he, he'⟩ := geo_prefix h (z * v) n (by linarith)
    have a1 : (n : ℝ) ≤ gp S (z * v) e := by
      rw [geo_gp_d, geo_d_comm h (z * v) e]; linarith
    have a2 : geo_d S z (z * v) = geo_d S 1 v := by simp [geo_d]
    have a3 : geo_d S 1 z - (m + δ + 1) ≤ gp S z (z * v) := by
      rw [geo_gp_d, a2]; linarith
    exact ⟨e, he, by have := h3 _ z (z * v) e a3 (by linarith); linarith, a1⟩
  refine ⟨m + 2 * δ + 2, by linarith, fun z n hn => ?_⟩
  obtain ⟨u, v, w, hu, hv, hw, huv, hvw, huw⟩ := hm (n + 2 * (m + D + 1))
  push_cast at hu hv hw
  have two : ∃ a b : Γ, (n : ℝ) + 2 * (m + δ + 1) ≤ geo_d S 1 a ∧
      (n : ℝ) + 2 * (m + δ + 1) ≤ geo_d S 1 b ∧ gp S a b ≤ m ∧ gp S a z⁻¹ ≤ m + δ + 1 ∧
      gp S b z⁻¹ ≤ m + δ + 1 := by
    have bad : ∀ a b, gp S a b ≤ m → gp S a z⁻¹ ≤ m + δ + 1 ∨ gp S b z⁻¹ ≤ m + δ + 1 := by
      intro a b hab
      by_contra hc
      push Not at hc
      have := h3 _ a z⁻¹ b hc.1.le (by rw [geo_gp_comm h]; exact hc.2.le)
      linarith
    by_cases c1 : gp S u z⁻¹ ≤ m + δ + 1
    · by_cases c2 : gp S v z⁻¹ ≤ m + δ + 1
      · exact ⟨u, v, by linarith, by linarith, huv, c1, c2⟩
      · exact ⟨u, w, by linarith, by linarith, huw, c1, (bad v w hvw).resolve_left c2⟩
    · exact ⟨v, w, by linarith, by linarith, hvw, (bad u v huv).resolve_left c1,
        (bad u w huw).resolve_left c1⟩
  obtain ⟨a, b, ha, hb, hab, ha', hb'⟩ := two
  obtain ⟨e, he, he1, he2⟩ := one z a n (by linarith) ha ha'
  obtain ⟨e', he', he1', he2'⟩ := one z b n (by linarith) hb hb'
  refine ⟨fun t => if t then e' else e, ?_, ?_⟩
  · intro t
    cases t
    · exact ⟨by simpa using he, by simp only [Bool.false_eq_true, if_false]; linarith⟩
    · exact ⟨by simpa using he', by simp only [if_true]; linarith⟩
  · simp only [Bool.false_eq_true, if_false, if_true]
    by_contra hc
    push Not at hc
    have a1 := h3 (geo_d S 1 z + (m + 2 * δ + 2)) e' e (z * a)
      (by rw [geo_gp_comm h]; exact hc.le) (by rw [geo_gp_comm h]; linarith)
    have a2 := h3 (geo_d S 1 z + (m + 2 * δ + 2) - δ) (z * a) e' (z * b)
      (by rw [geo_gp_comm h]; exact a1) (by rw [geo_gp_comm h]; linarith)
    have a3 := abs_le.1 (geo_len_act h z a)
    have a4 := abs_le.1 (geo_len_act h z b)
    rw [geo_gp_d, geo_d_mul] at a2
    rw [geo_gp_d] at hab
    linarith [a3.2, a4.2]

theorem geo_many (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex) (k : ℕ) :
    ∃ m : ℝ, ∀ n : ℕ, m ≤ n → ∃ A : Finset Γ, (∀ z ∈ A, geo_d S 1 z = n) ∧ 2 ^ k ≤ A.card ∧
      ∀ z ∈ A, ∀ z' ∈ A, z ≠ z' → gp S z z' ≤ m := by
  classical
  obtain ⟨δ, h0, h4, h3⟩ := geo_exists_hyp h
  obtain ⟨C, hC, hsplit⟩ := geo_split h hne
  induction k with
  | zero =>
    refine ⟨0, fun n _ => ?_⟩
    obtain ⟨u, hu⟩ := geo_far h hne n
    obtain ⟨p, hp, -⟩ := geo_prefix h u n hu
    refine ⟨{p}, by simpa using hp, by simp, ?_⟩
    intro z hz z' hz' hzz
    rw [Finset.mem_singleton] at hz hz'
    exact absurd (hz.trans hz'.symm) hzz
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge (|m| + 2 * δ + 1 + C)
    have hmm := le_abs_self m
    obtain ⟨A, hA, hcard, hsep⟩ := hm n₁ (by linarith)
    refine ⟨n₁ + C + 1, fun n hn => ?_⟩
    have : ∀ z, ∃ e : Bool → Γ, z ∈ A → (∀ b, geo_d S 1 (e b) = n ∧
        geo_d S 1 z - C ≤ gp S z (e b)) ∧ gp S (e false) (e true) ≤ geo_d S 1 z + C := by
      intro z
      by_cases hz : z ∈ A
      · obtain ⟨e, he⟩ := hsplit z n (by rw [hA z hz]; linarith)
        exact ⟨e, fun _ => he⟩
      · exact ⟨fun _ => 1, fun hz' => absurd hz' hz⟩
    choose e he using this
    have cross : ∀ z ∈ A, ∀ z' ∈ A, ∀ b b', (z, b) ≠ (z', b') →
        gp S (e z b) (e z' b') ≤ n₁ + C := by
      intro z hz z' hz' b b' hne'
      by_cases hzz : z = z'
      · subst hzz
        have a := (he z hz).2
        rw [hA z hz] at a
        cases b <;> cases b'
        · exact absurd rfl hne'
        · exact a
        · rw [geo_gp_comm h]; exact a
        · exact absurd rfl hne'
      · by_contra hc
        push Not at hc
        have a1 := ((he z hz).1 b).2
        have a2 := ((he z' hz').1 b').2
        rw [hA z hz] at a1
        rw [hA z' hz'] at a2
        have b1 := h3 (n₁ - C) z (e z b) (e z' b') a1 (by linarith)
        have b2 := h3 (n₁ - C - δ) z (e z' b') z' b1 (by rw [geo_gp_comm h]; linarith)
        linarith [hsep z hz z' hz' hzz]
    have inj : Set.InjOn (fun q : Γ × Bool => e q.1 q.2) (A ×ˢ (Finset.univ : Finset Bool) : Finset _) := by
      rintro ⟨z, b⟩ hq ⟨z', b'⟩ hq' hqq
      have hz : z ∈ A := by simpa using hq
      have hz' : z' ∈ A := by simpa using hq'
      by_contra hc
      have a := cross z hz z' hz' b b' hc
      have hqq : e z b = e z' b' := hqq
      rw [← hqq, geo_gp_self, ((he z hz).1 b).1] at a
      linarith
    refine ⟨(A ×ˢ (Finset.univ : Finset Bool)).image (fun q => e q.1 q.2), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨z, b⟩, hq, rfl⟩ := Finset.mem_image.1 hx
      exact ((he z (by simpa using hq)).1 b).1
    · rw [Finset.card_image_of_injOn inj, Finset.card_product, Finset.card_univ, Fintype.card_bool,
        pow_succ]
      exact Nat.mul_le_mul_right 2 hcard
    · intro x hx y hy hxy
      obtain ⟨⟨z, b⟩, hq, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨⟨z', b'⟩, hq', rfl⟩ := Finset.mem_image.1 hy
      have := cross z (by simpa using hq) z' (by simpa using hq') b b'
        (fun hc => hxy (by rw [Prod.mk.injEq] at hc; rw [hc.1, hc.2]))
      linarith

theorem sphere_card_unbounded (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (K n₀ : ℕ) : ∃ n ≥ n₀, ∃ A : Finset Γ, (∀ z ∈ A, wordLength S z = n) ∧ K ≤ A.card := by
  obtain ⟨m, hm⟩ := geo_many h hne K
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge m
  obtain ⟨A, hA, hcard, -⟩ := hm (max n₀ n₁) (hn₁.trans (by exact_mod_cast le_max_right _ _))
  refine ⟨max n₀ n₁, le_max_left _ _, A, fun z hz => ?_, Nat.lt_two_pow_self.le.trans hcard⟩
  have := hA z hz
  rw [← geo_wl_d] at this
  exact_mod_cast this

/-- Words over a set whose elements do not cancel each other. -/
theorem geo_concat (h : Geo S) {δ C : ℝ} (hδ : geo_hyp S δ) (hC : 0 ≤ C) (T : Finset Γ)
    (hT : ∀ t ∈ T, ∀ t' ∈ T, gp S t⁻¹ t' ≤ C) (hl : ∀ t ∈ T, 2 * C + 2 * δ + 1 ≤ geo_d S 1 t)
    (u : List Γ) (hu : ∀ y ∈ u, y ∈ T) : ∀ t ∈ T, gp S t⁻¹ u.prod ≤ C + δ := by
  obtain ⟨h0, h4, h3⟩ := hδ
  induction u with
  | nil =>
    intro t _
    rw [List.prod_nil, geo_gp_d, geo_d_self, geo_d_comm h 1 t⁻¹]; linarith
  | cons s v ih =>
    intro t ht
    have hs : s ∈ T := hu s (by simp)
    have a := ih (fun y hy => hu y (by simp [hy])) s hs
    rw [List.prod_cons]
    have b : geo_d S 1 s - (C + δ) ≤ gp S (s * v.prod) s := by
      have e : geo_d S (s * v.prod) s = geo_d S 1 v.prod := by
        rw [geo_d_comm h]; simp [geo_d]
      rw [geo_gp_d, ← geo_d_act, geo_d_comm h 1 s⁻¹, geo_d_inv] at a
      rw [geo_gp_d, e]; linarith
    by_contra hc
    push Not at hc
    obtain ⟨c, hc1, hc2⟩ := exists_between (lt_min hc
      (show C + δ < geo_d S 1 s - (C + δ) by linarith [hl s hs]))
    have := h3 c t⁻¹ (s * v.prod) s (hc2.le.trans (min_le_left _ _))
      ((hc2.le.trans (min_le_right _ _)).trans b)
    linarith [hT t ht s hs]

theorem geo_prog (h : Geo S) {δ C : ℝ} (hδ : geo_hyp S δ) (hC : 0 ≤ C) (T : Finset Γ)
    (hT : ∀ t ∈ T, ∀ t' ∈ T, gp S t⁻¹ t' ≤ C) (hl : ∀ t ∈ T, 2 * C + 2 * δ + 1 ≤ geo_d S 1 t)
    (u u' : List Γ) (hu : ∀ y ∈ u, y ∈ T) (hu' : ∀ y ∈ u', y ∈ T) :
    (u.length : ℝ) ≤ gp S u.prod (u.prod * u'.prod) := by
  induction u with
  | nil =>
    rw [List.prod_nil, geo_gp_d, geo_d_self, one_mul]; simp
  | cons s v ih =>
    have hs : s ∈ T := hu s (by simp)
    have hv : ∀ y ∈ v, y ∈ T := fun y hy => hu y (by simp [hy])
    have a := ih hv
    have b := geo_concat h hδ hC T hT hl v hv s hs
    have c := geo_concat h hδ hC T hT hl (v ++ u') (by
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      exacts [hv y hy, hu' y hy]) s hs
    rw [List.prod_append] at c
    rw [geo_gp_d, ← geo_d_act, geo_d_comm h 1 s⁻¹, geo_d_inv] at b c
    rw [List.prod_cons, mul_assoc, geo_gp_d, geo_d_mul, List.length_cons]
    rw [geo_gp_d] at a
    push_cast
    linarith [hl s hs]

theorem geo_d_right (a s : Γ) : geo_d S a (a * s) = geo_d S 1 s := by simp [geo_d]

theorem geo_freeSet_of (h : Geo S) {δ M : ℝ} (hδ : geo_hyp S δ) (hM : 0 ≤ M) (A : Finset Γ) (f : Γ)
    (n : ℕ) (hA : ∀ z ∈ A, geo_d S 1 z = n) (hf : geo_d S 1 f ≤ M)
    (hC : ∀ z ∈ A, ∀ z' ∈ A, gp S (f * z⁻¹) z' ≤ M + 2 * δ + 1)
    (hsep : ∀ z ∈ A, ∀ z' ∈ A, z ≠ z' → 10 * M + 10 * δ + 2 < geo_d S z z')
    (hn : 5 * M + 6 * δ + 3 ≤ n) :
    FreeSet S (A.map (mulRightEmbedding f⁻¹)) (n + M) := by
  have h0 := hδ.1
  have h3 := hδ.2.2
  have hf' : geo_d S 1 f⁻¹ ≤ M := by rwa [geo_d_comm h, geo_d_inv]
  have r1 : ∀ z, geo_d S z (z * f⁻¹) ≤ M := fun z => by rwa [geo_d_right]
  have hlen : ∀ z ∈ A, geo_d S 1 (z * f⁻¹) ≤ n + M ∧ n - M ≤ geo_d S 1 (z * f⁻¹) := by
    intro z hz
    have a1 := geo_d_tri h 1 z (z * f⁻¹)
    have a2 := geo_d_tri h 1 (z * f⁻¹) z
    rw [geo_d_comm h (z * f⁻¹) z] at a2
    have a3 := r1 z
    rw [hA z hz] at a1 a2
    constructor <;> linarith
  have hT : ∀ t ∈ A.map (mulRightEmbedding f⁻¹), ∀ t' ∈ A.map (mulRightEmbedding f⁻¹),
      gp S t⁻¹ t' ≤ 2 * M + 2 * δ + 1 := by
    intro t ht t' ht'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 ht
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 ht'
    rw [mulRightEmbedding_apply, mulRightEmbedding_apply, mul_inv_rev, inv_inv]
    have a := hC z hz z' hz'
    have a1 := geo_d_tri h 1 z' (z' * f⁻¹)
    have a2 := geo_d_tri h (f * z⁻¹) (z' * f⁻¹) z'
    rw [geo_d_comm h (z' * f⁻¹) z'] at a2
    have a3 := r1 z'
    rw [geo_gp_d] at a ⊢
    linarith
  have hl : ∀ t ∈ A.map (mulRightEmbedding f⁻¹),
      2 * (2 * M + 2 * δ + 1) + 2 * δ + 1 ≤ geo_d S 1 t := by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 ht
    rw [mulRightEmbedding_apply]
    linarith [(hlen z hz).2]
  have hC0 : 0 ≤ 2 * M + 2 * δ + 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro t ht t' ht' htt u u' hu hu'
    have b1 := geo_concat h hδ hC0 _ hT hl u hu t ht
    have b2 := geo_concat h hδ hC0 _ hT hl u' hu' t' ht'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 ht
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 ht'
    have hzz : z ≠ z' := fun e => htt (by rw [e])
    rw [mulRightEmbedding_apply] at b1 b2
    simp only [mulRightEmbedding_apply]
    have c1 := hlen z hz
    have c2 := hlen z' hz'
    have d1 : (n : ℝ) - 3 * M - 3 * δ - 1 ≤ gp S (z * f⁻¹) (z * f⁻¹ * u.prod) := by
      rw [geo_gp_d, ← geo_d_act, geo_d_comm h 1 (z * f⁻¹)⁻¹, geo_d_inv] at b1
      rw [geo_gp_d, geo_d_right]; linarith
    have d2 : (n : ℝ) - 3 * M - 3 * δ - 1 ≤ gp S (z' * f⁻¹) (z' * f⁻¹ * u'.prod) := by
      rw [geo_gp_d, ← geo_d_act, geo_d_comm h 1 (z' * f⁻¹)⁻¹, geo_d_inv] at b2
      rw [geo_gp_d, geo_d_right]; linarith
    by_contra hc
    push Not at hc
    have e1 := h3 _ _ _ (z' * f⁻¹ * u'.prod) d1 (by linarith)
    have e2 := h3 _ _ _ (z' * f⁻¹) e1 (by rw [geo_gp_comm h]; linarith)
    rw [geo_gp_d] at e2
    have e3 := geo_d_tri h z (z * f⁻¹) z'
    have e4 := geo_d_tri h (z * f⁻¹) (z' * f⁻¹) z'
    rw [geo_d_comm h (z' * f⁻¹) z'] at e4
    linarith [hsep z hz z' hz' hzz, r1 z, r1 z']
  · intro t ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 ht
    rw [geo_wl_d, mulRightEmbedding_apply]
    exact (hlen z hz).1
  · intro u u' hu hu'
    have := geo_prog h hδ hC0 _ hT hl u u' hu hu'
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith

open Classical in
theorem geo_greedy {α : Type*} (r : α → α → Prop) (hr : ∀ z, r z z) (hs : ∀ z z', r z z' → r z' z)
    (M : ℕ) (g : α → ℝ≥0∞) (V : Finset α) (hM : ∀ z, (V.filter (r z)).card ≤ M) :
    ∃ A ⊆ V, (∀ z ∈ A, ∀ z' ∈ A, z ≠ z' → ¬ r z z') ∧ ∑ z ∈ V, g z ≤ M * ∑ z ∈ A, g z := by
  induction V using Finset.strongInduction with
  | H V ih =>
    rcases V.eq_empty_or_nonempty with rfl | hV
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨z, hz, hmax⟩ := V.exists_max_image g hV
    have hss : V.filter (fun x => ¬ r z x) ⊂ V :=
      Finset.filter_ssubset.2 ⟨z, hz, fun hc => hc (hr z)⟩
    obtain ⟨A, hAV, hA, hsum⟩ := ih _ hss (fun x =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hss.1)).trans (hM x))
    have hAr : ∀ x ∈ A, ¬ r z x := fun x hx => (Finset.mem_filter.1 (hAV hx)).2
    have hzA : z ∉ A := fun hc => hAr z hc (hr z)
    refine ⟨insert z A, Finset.insert_subset hz (hAV.trans hss.1), ?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact absurd rfl hxy
      · exact hAr y hy'
      · exact fun hc => hAr x hx' (hs _ _ hc)
      · exact hA x hx' y hy' hxy
    · rw [Finset.sum_insert hzA, mul_add, ← Finset.sum_filter_add_sum_filter_not V (r z) g]
      refine add_le_add ?_ hsum
      refine (Finset.sum_le_card_nsmul _ _ (g z)
        (fun x hx => hmax x (Finset.mem_filter.1 hx).1)).trans ?_
      rw [nsmul_eq_mul]
      gcongr
      exact hM z

theorem exists_freeSet (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex) :
    ∃ (F : Finset Γ) (c : ℝ≥0∞) (C : ℝ) (n₀ : ℕ), 0 < c ∧ 0 ≤ C ∧ ∀ n ≥ n₀, ∀ g : Γ → ℝ≥0∞,
      ∃ f ∈ F, ∃ A : Finset Γ, (∀ z ∈ A, wordLength S z = n) ∧
        c * ∑' x : {x : Γ // wordLength S x = n}, g x ≤ ∑ z ∈ A, g z ∧
        FreeSet S (A.map (mulRightEmbedding f)) (n + C) := by
  classical
  obtain ⟨δ, hδ⟩ := geo_exists_hyp h
  have h0 := hδ.1
  have h3 := hδ.2.2
  obtain ⟨M, hM⟩ := geo_ext h hne
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  obtain ⟨l, hl⟩ := exists_nat_ge (2 * M + 3 * δ + 1 : ℝ)
  obtain ⟨D, hD⟩ := exists_nat_ge (10 * M + 10 * δ + 2 : ℝ)
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (5 * M + 6 * δ + 3 : ℝ)
  have hq : ∀ x : Γ, ∃ p, wordLength S p ≤ l ∧ ((l : ℝ) ≤ geo_d S 1 x → (l : ℝ) ≤ gp S x p) := by
    intro x
    by_cases hx : (l : ℝ) ≤ geo_d S 1 x
    · obtain ⟨p, hp, hp'⟩ := geo_prefix h x l hx
      refine ⟨p, ?_, fun _ => ?_⟩
      · rw [← geo_wl_d] at hp
        exact_mod_cast hp.le
      · rw [geo_gp_d, geo_d_comm h x p]; linarith
    · exact ⟨1, by rw [geo_wl_one]; exact Nat.zero_le _, fun hc => absurd hc hx⟩
  choose q hql hq using hq
  have hq2 : ∀ x y : Γ, (l : ℝ) ≤ geo_d S 1 x → (l : ℝ) ≤ geo_d S 1 y → q x = q y →
      (l : ℝ) - δ ≤ gp S x y := by
    intro x y hx hy hxy
    exact h3 l x (q x) y (hq x hx) (by rw [hxy, geo_gp_comm h]; exact hq y hy)
  let Bl : Finset Γ := (geo_ball_finite h l).toFinset
  let BD : Finset Γ := (geo_ball_finite h D).toFinset
  have hBl : (Bl ×ˢ Bl).Nonempty := ⟨(1, 1), by simp [Bl, geo_wl_one]⟩
  refine ⟨(geo_ball_finite h M).toFinset, (((Bl ×ˢ Bl).card * BD.card : ℕ) : ℝ≥0∞)⁻¹, M,
    max l n₁, ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _), hM0, fun n hn g => ?_⟩
  have hln : (l : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hnn : (n₁ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  let Sn : Finset Γ := (geo_ball_finite h n).toFinset.filter (fun x => wordLength S x = n)
  have hSn : ∀ x, x ∈ Sn ↔ wordLength S x = n := by
    intro x
    simp only [Sn, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun hx => hx.2, fun hx => ⟨hx.le, hx⟩⟩
  have hts : ∑' x : {x : Γ // wordLength S x = n}, g x = ∑ z ∈ Sn, g z := by
    rw [← Finset.tsum_subtype Sn g]
    exact ((Equiv.subtypeEquivRight hSn).tsum_eq (fun x => g x)).symm
  obtain ⟨k, hk, hkmax⟩ := (Bl ×ˢ Bl).exists_max_image
    (fun k => ∑ z ∈ Sn.filter (fun z => (q z, q z⁻¹) = k), g z) hBl
  have hsum1 : ∑ z ∈ Sn, g z ≤
      (Bl ×ˢ Bl).card * ∑ z ∈ Sn.filter (fun z => (q z, q z⁻¹) = k), g z := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Sn) (t := Bl ×ˢ Bl) (g := fun z => (q z, q z⁻¹))
      (fun z _ => by simp [Bl, hql]) g, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hkmax
  set V := Sn.filter (fun z => (q z, q z⁻¹) = k) with hV
  have hVn : ∀ z ∈ V, geo_d S 1 z = n := by
    intro z hz
    rw [← geo_wl_d, (hSn z).1 (Finset.mem_filter.1 hz).1]
  have hVinv : ∀ z ∈ V, geo_d S 1 z⁻¹ = n := by
    intro z hz
    rw [geo_d_comm h, geo_d_inv, hVn z hz]
  obtain ⟨A, hAV, hAsep, hsum2⟩ := geo_greedy (fun z z' : Γ => geo_d S z z' ≤ D)
    (fun z => by rw [geo_d_self]; exact Nat.cast_nonneg _)
    (fun z z' hz => by rwa [geo_d_comm h]) BD.card g V (by
      intro z
      refine Finset.card_le_card_of_injOn (fun x => z⁻¹ * x) ?_ ?_
      · intro x hx
        have : geo_d S z x ≤ D := (Finset.mem_filter.1 hx).2
        simp only [geo_d] at this
        simpa [BD] using (by exact_mod_cast this : wordLength S (z⁻¹ * x) ≤ D)
      · intro x _ y _ hxy
        simpa using hxy)
  obtain ⟨f, hf, hfV⟩ : ∃ f, geo_d S 1 f ≤ M ∧
      ∀ z ∈ V, ∀ z' ∈ V, gp S (f * z⁻¹) z' ≤ M + 2 * δ + 1 := by
    rcases V.eq_empty_or_nonempty with hVe | ⟨z₀, hz₀⟩
    · exact ⟨1, by rw [geo_d_self]; exact hM0, by simp [hVe]⟩
    obtain ⟨f, hf, hf'⟩ := hM z₀⁻¹ z₀
    refine ⟨f, hf, fun z hz z' hz' => ?_⟩
    have e0 := (Finset.mem_filter.1 hz₀).2
    have e1 := (Finset.mem_filter.1 hz).2
    have e2 := (Finset.mem_filter.1 hz').2
    have a1 := hq2 z₀⁻¹ z⁻¹ (by rw [hVinv z₀ hz₀]; exact hln) (by rw [hVinv z hz]; exact hln)
      (Prod.mk.inj (e0.trans e1.symm)).2
    have a2 := hq2 z' z₀ (by rw [hVn z' hz']; exact hln) (by rw [hVn z₀ hz₀]; exact hln)
      (Prod.mk.inj (e2.trans e0.symm)).1
    have a3 := (abs_le.1 (geo_gp_act h f z₀⁻¹ z⁻¹)).1
    by_contra hc
    push Not at hc
    have b1 := h3 (M + 2 * δ + 1) (f * z₀⁻¹) (f * z⁻¹) z' (by linarith) hc.le
    have b2 := h3 (M + 2 * δ + 1 - δ) (f * z₀⁻¹) z' z₀ b1 (by linarith)
    linarith
  refine ⟨f⁻¹, ?_, A, fun z hz => (hSn z).1 (Finset.mem_filter.1 (hAV hz)).1, ?_, ?_⟩
  · have hf1 : geo_d S 1 f⁻¹ ≤ M := by rwa [geo_d_comm h, geo_d_inv]
    rw [← geo_wl_d] at hf1
    simpa using (by exact_mod_cast hf1 : wordLength S f⁻¹ ≤ M)
  · have hB1 : (Bl ×ˢ Bl).card ≠ 0 := Finset.card_ne_zero.2 hBl
    have hB2 : BD.card ≠ 0 := Finset.card_ne_zero.2 ⟨1, by simp [BD, geo_wl_one]⟩
    rw [hts, ENNReal.inv_mul_le_iff (by exact_mod_cast mul_ne_zero hB1 hB2)
      (ENNReal.natCast_ne_top _)]
    push_cast
    rw [mul_assoc]
    exact hsum1.trans (by gcongr)
  · exact geo_freeSet_of h hδ hM0 A f n (fun z hz => hVn z (hAV hz)) hf
      (fun z hz z' hz' => hfV z (hAV hz) z' (hAV hz'))
      (fun z hz z' hz' hzz => hD.trans_lt (not_le.1 (hAsep z hz z' hz' hzz))) (by linarith)

theorem geo_gp_nonneg (h : Geo S) (x y : Γ) : 0 ≤ gp S x y := by
  have := geo_d_tri h x 1 y
  rw [geo_d_comm h x 1] at this
  rw [geo_gp_d]; linarith

theorem geo_gp_le_left (h : Geo S) (x y : Γ) : gp S x y ≤ geo_d S 1 x := by
  have := geo_d_tri h 1 x y
  rw [geo_gp_d]; linarith

theorem geo_countable (h : Geo S) : Countable Γ := by
  have : (⋃ n : ℕ, {x : Γ | wordLength S x ≤ n}).Countable :=
    Set.countable_iUnion fun n => (geo_ball_finite h n).countable
  refine Set.countable_univ_iff.1 (this.mono fun x _ => ?_)
  exact Set.mem_iUnion.2 ⟨wordLength S x, le_refl (wordLength S x)⟩

/-- Following the good sites down to length about `T`. -/
theorem geo_chain (h : Geo S) {δ ε T : ℝ} (hδ : geo_hyp S δ) (hε : 0 < ε) (hε' : ε < 1 / 8)
    (hT : 0 < T) (hT' : 4 * δ ≤ ε * T) {V : Set Γ}
    (hstep : ∀ x ∈ V, T ≤ geo_d S 1 x → ∃ y ∈ V, y ∈ good S ε x) (x : Γ) (hx : x ∈ V)
    (hxT : T ≤ geo_d S 1 x) :
    ∃ y ∈ V, T / 2 ≤ geo_d S 1 y ∧ geo_d S 1 y ≤ T ∧ (1 - 4 * ε) * geo_d S 1 y ≤ gp S y x := by
  have h0 := hδ.1
  have h3 := hδ.2.2
  have main : ∀ n : ℕ, ∀ y ∈ V, wordLength S y = n → T ≤ geo_d S 1 y →
      (1 - 3 * ε) * geo_d S 1 y ≤ (1 - ε) * (gp S y x + δ) →
      ∃ y ∈ V, T / 2 ≤ geo_d S 1 y ∧ geo_d S 1 y ≤ T ∧
        (1 - 4 * ε) * geo_d S 1 y ≤ gp S y x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hy hyn hyT hinv
      obtain ⟨z, hz, hz1, hz2⟩ := hstep y hy hyT
      rw [geo_wl_d, geo_wl_d] at hz1
      rw [geo_wl_d] at hz2
      have hyp : 0 < geo_d S 1 y := hT.trans_le hyT
      have hεy : ε * T ≤ ε * geo_d S 1 y := mul_le_mul_of_nonneg_left hyT hε.le
      have hinv' : (1 - 3 * ε) * geo_d S 1 z ≤ (1 - ε) * (gp S z x + δ) := by
        have k1 : (1 - 3 * ε) * geo_d S 1 z ≤ (1 - 3 * ε) * ((1 - ε) * geo_d S 1 y) :=
          mul_le_mul_of_nonneg_left hz1 (by linarith)
        rcases le_total ((1 - 3 * ε) * geo_d S 1 y) (gp S y x) with c | c
        · have b := h3 _ z y x (by rw [geo_gp_comm h]; exact hz2) c
          have k2 : (1 - ε) * ((1 - 3 * ε) * geo_d S 1 y) ≤ (1 - ε) * (gp S z x + δ) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          linarith
        · have b := h3 _ z y x (by rw [geo_gp_comm h z y]; exact c.trans hz2) le_rfl
          have k2 : (1 - ε) * gp S y x ≤ (1 - ε) * (gp S z x + δ) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have k3 : (1 - ε) * δ ≤ δ := by nlinarith
          have k4 : δ ≤ (1 - 3 * ε) * (ε * geo_d S 1 y) := by nlinarith
          linarith
      have hz3 : geo_d S 1 y / 2 ≤ geo_d S 1 z := by
        have := geo_gp_le_left h z y
        rw [geo_gp_comm h] at this
        nlinarith
      rcases le_total T (geo_d S 1 z) with c | c
      · refine ih (wordLength S z) ?_ z hz rfl c hinv'
        have : geo_d S 1 z < geo_d S 1 y := by nlinarith
        rw [← geo_wl_d, ← geo_wl_d, hyn] at this
        exact_mod_cast this
      · refine ⟨z, hz, by linarith, c, ?_⟩
        have k5 : ε * (T / 2) ≤ ε * geo_d S 1 z :=
          mul_le_mul_of_nonneg_left (by linarith) hε.le
        have k6 : (1 - ε) * (gp S z x + δ) ≤ gp S z x + δ := by
          nlinarith [geo_gp_nonneg h z x]
        linarith
  refine main _ x hx rfl hxT ?_
  rw [geo_gp_self]
  nlinarith [geo_d_nonneg (S := S) 1 x]

theorem geo_dist_le {X : Type*} [MetricSpace X] {a C : ℝ} {ι : Γ → X}
    (ha : 1 < a) (hC : 1 ≤ C) (hι : ∀ x y : Γ, x ≠ y →
      a ^ (-gromovProduct S 1 x y) / C ≤ dist (ι x) (ι y) ∧
      dist (ι x) (ι y) ≤ C * a ^ (-gromovProduct S 1 x y)) (x y : Γ) (q : ℝ) (hq : q ≤ gp S x y) :
    dist (ι x) (ι y) ≤ C * a ^ (-q) := by
  have ha0 : 0 < a := by linarith
  by_cases hxy : x = y
  · rw [hxy, dist_self]; positivity
  · refine (hι x y hxy).2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact Real.rpow_le_rpow_of_exponent_le ha.le (neg_le_neg hq)

end Geometry

/-- Deterministic covering bound. -/
theorem dim_le_of_cover {Γ : Type*} [Group Γ] {S : Finset Γ} (h : Geo S) {X : Type*} [MetricSpace X]
    [CompactSpace X] {a : ℝ} {ι : Γ → X} (ha : 1 < a) (hι : IsVisualCompactification S a ι)
    {V : Set Γ} {ε s : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 8) (hs : 0 < s)
    (hgood : ∀ᶠ m : ℕ in atTop, ∀ x ∈ V, wordLength S x = m → ∃ y ∈ V, y ∈ good S ε x)
    (hsum : ∑' x : V, ENNReal.ofReal (a ^ (-(s * (1 - 4 * ε) * wordLength S (x : Γ)))) ≠ ⊤) :
    dimH (closure (ι '' V) \ Set.range ι) ≤ ENNReal.ofReal s := by
  obtain ⟨δ, hδ⟩ := geo_exists_hyp h
  obtain ⟨-, -, C, hC, hvis⟩ := hι
  have ha0 : 0 < a := by linarith
  have hC0 : 0 < C := by linarith
  have : Countable Γ := geo_countable h
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hgood
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge (4 * δ / ε)
  let ρ : Γ → ℝ := fun y => C * a ^ (-((1 - 4 * ε) * geo_d S 1 y))
  have hρ : ∀ y, 0 ≤ ρ y := fun y => by positivity
  have hcov : ∀ n : ℕ, m₀ + m₁ + 1 ≤ n → closure (ι '' V) \ Set.range ι ⊆
      ⋃ i : {y : V // (n : ℝ) / 2 ≤ geo_d S 1 (y : Γ)}, Metric.closedBall (ι i) (ρ i) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (m₁ : ℝ) ≤ n := by exact_mod_cast (by omega : m₁ ≤ n)
    let W : Set Γ := {y | y ∈ V ∧ (n : ℝ) / 2 ≤ geo_d S 1 y ∧ geo_d S 1 y ≤ n}
    have hball : {y : Γ | geo_d S 1 y ≤ n}.Finite := (geo_ball_finite h n).subset fun y hy => by
      have hy : geo_d S 1 y ≤ n := hy
      rw [← geo_wl_d] at hy
      exact_mod_cast hy
    have hW : W.Finite := hball.subset fun y hy => hy.2.2
    have hclosed : IsClosed (ι '' {y : Γ | geo_d S 1 y ≤ n} ∪
        ⋃ y ∈ W, Metric.closedBall (ι y) (ρ y)) :=
      (hball.image ι).isClosed.union (hW.isClosed_biUnion fun y _ => Metric.isClosed_closedBall)
    have hsub : ι '' V ⊆ ι '' {y : Γ | geo_d S 1 y ≤ n} ∪
        ⋃ y ∈ W, Metric.closedBall (ι y) (ρ y) := by
      rintro _ ⟨x, hx, rfl⟩
      rcases le_total (geo_d S 1 x) n with c | c
      · exact Or.inl ⟨x, c, rfl⟩
      · right
        obtain ⟨y, hy, hy1, hy2, hy3⟩ := geo_chain h hδ hε hε' hn0 (by
          have := (div_le_iff₀ hε).1 (hm₁.trans hn1)
          linarith) (fun x hx hxn => hm₀ (wordLength S x) (by
            rw [← geo_wl_d] at hxn
            have : n ≤ wordLength S x := by exact_mod_cast hxn
            omega) x hx rfl) x hx c
        refine Set.mem_biUnion (show y ∈ W from ⟨hy, hy1, hy2⟩) ?_
        rw [Metric.mem_closedBall, dist_comm]
        exact geo_dist_le ha hC hvis y x _ hy3
    rintro ξ ⟨hξ, hξ'⟩
    rcases closure_minimal hsub hclosed hξ with hc | hc
    · exact absurd (Set.image_subset_range _ _ hc) hξ'
    · obtain ⟨y, hy, hyξ⟩ := Set.mem_iUnion₂.1 hc
      exact Set.mem_iUnion.2 ⟨⟨⟨y, hy.1⟩, hy.2.1⟩, hyξ⟩
  borelize X
  have hs' : ((s.toNNReal : NNReal) : ℝ) = s := Real.coe_toNNReal _ hs.le
  refine dimH_le_of_hausdorffMeasure_ne_top (d := s.toNNReal) (ne_top_of_le_ne_top
    (b := (2 * ENNReal.ofReal C) ^ s *
      ∑' x : V, ENNReal.ofReal (a ^ (-(s * (1 - 4 * ε) * wordLength S (x : Γ))))) ?_ ?_)
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hs.le
      (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)) hsum
  rw [hs']
  have hdiam : ∀ y, Metric.ediam (Metric.closedBall (ι y) (ρ y)) ≤ 2 * ENNReal.ofReal (ρ y) := by
    intro y
    refine (Metric.ediam_le_of_forall_dist_le (C := 2 * ρ y) fun u hu v hv => ?_).trans ?_
    · have := dist_triangle_right u v (ι y)
      linarith [Metric.mem_closedBall.1 hu, Metric.mem_closedBall.1 hv]
    · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hr : Tendsto (fun n : ℕ => 2 * ENNReal.ofReal (C * a ^ (-((1 - 4 * ε) * ((n : ℝ) / 2)))))
      atTop (𝓝 0) := by
    have l1 : Tendsto (fun n : ℕ => -((1 - 4 * ε) * ((n : ℝ) / 2))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (by linarith)
        (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)))
    have l2 := ((tendsto_rpow_atBot_of_base_gt_one a ha).comp l1).const_mul C
    have l3 := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.tendsto_ofReal l2) (Or.inr (by simp))
    simpa using l3
  refine (Measure.hausdorffMeasure_le_liminf_tsum s _ _ hr
    (fun (n : ℕ) (i : {y : V // (n : ℝ) / 2 ≤ geo_d S 1 (y : Γ)}) =>
      Metric.closedBall (ι i) (ρ i)) ?_ ?_).trans ?_
  · refine Eventually.of_forall fun n i => (hdiam i).trans ?_
    have k : ρ i ≤ C * a ^ (-((1 - 4 * ε) * ((n : ℝ) / 2))) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha.le
        (neg_le_neg (mul_le_mul_of_nonneg_left i.2 (by linarith)))) hC0.le
    gcongr
  · exact eventually_atTop.2 ⟨_, hcov⟩
  · refine (liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans (liminf_const _).le
    calc ∑' i : {y : V // (n : ℝ) / 2 ≤ geo_d S 1 (y : Γ)},
          Metric.ediam (Metric.closedBall (ι i) (ρ i)) ^ s
        ≤ ∑' i : {y : V // (n : ℝ) / 2 ≤ geo_d S 1 (y : Γ)}, (2 * ENNReal.ofReal C) ^ s *
          ENNReal.ofReal (a ^ (-(s * (1 - 4 * ε) * wordLength S (i : Γ)))) := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          refine (ENNReal.rpow_le_rpow (hdiam i) hs.le).trans (le_of_eq ?_)
          simp only [ρ]
          rw [ENNReal.ofReal_mul hC0.le, ← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hs.le,
            ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul ha0.le, geo_wl_d]
          congr 3
          ring
      _ = (2 * ENNReal.ofReal C) ^ s * ∑' i : {y : V // (n : ℝ) / 2 ≤ geo_d S 1 (y : Γ)},
          ENNReal.ofReal (a ^ (-(s * (1 - 4 * ε) * wordLength S (i : Γ)))) := ENNReal.tsum_mul_left
      _ ≤ _ := by
          gcongr
          exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
            (fun x : V => ENNReal.ofReal (a ^ (-(s * (1 - 4 * ε) * wordLength S (x : Γ)))))

/-- Reversed prefixes of an infinite branch. -/
def geo_addr {b : ℕ} (σ : ℕ → Fin b) : ℕ → List (Fin b)
  | 0 => []
  | n + 1 => σ n :: geo_addr σ n

theorem geo_addr_congr {b : ℕ} (σ τ : ℕ → Fin b) (i : ℕ) (h : ∀ k < i, σ k = τ k) :
    geo_addr σ i = geo_addr τ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [geo_addr]
    rw [h i (Nat.lt_succ_self i), ih fun k hk => h k (hk.trans (Nat.lt_succ_self i))]

section Tree
variable {Γ : Type*} [Group Γ] {S B : Finset Γ} {b : ℕ} {e : List (Fin b) → Fin b → Γ}

theorem geo_tree_rest (heB : ∀ s i, e s i ∈ B) (σ : ℕ → Fin b) (m k : ℕ) :
    ∃ u : List Γ, (∀ y ∈ u, y ∈ B) ∧ u.length = k ∧
      treeWord e (geo_addr σ (m + k)) = treeWord e (geo_addr σ m) * u.prod := by
  induction k with
  | zero => exact ⟨[], by simp, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu, hul, hup⟩ := ih
    refine ⟨u ++ [e (geo_addr σ (m + k)) (σ (m + k))], ?_, by simp [hul], ?_⟩
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact hu y hy
      · rw [List.mem_singleton.1 hy]; exact heB _ _
    · rw [List.prod_append, List.prod_singleton, ← mul_assoc, ← hup]
      rfl

theorem geo_word_len (h : Geo S) {L : ℝ} (hB : FreeSet S B L) (u : List Γ) (hu : ∀ y ∈ u, y ∈ B) :
    geo_d S 1 u.prod ≤ u.length * L := by
  induction u with
  | nil => simp [geo_d_self]
  | cons z v ih =>
    have a := ih fun y hy => hu y (by simp [hy])
    have c := hB.len z (hu z (by simp))
    have d := (abs_le.1 (geo_len_act h z v.prod)).2
    rw [geo_wl_d] at c
    rw [List.prod_cons, List.length_cons]
    push_cast
    linarith

theorem geo_branch_sep (h : Geo S) {L : ℝ} (hB : FreeSet S B L) (he : ∀ s, Function.Injective (e s))
    (heB : ∀ s i, e s i ∈ B) (x₀ : Γ) (σ τ : ℕ → Fin b) (i : ℕ) (hi : ∀ k < i, σ k = τ k)
    (hi' : σ i ≠ τ i) (n : ℕ) (hn : i + 1 ≤ n) :
    gp S (x₀ * treeWord e (geo_addr σ n)) (x₀ * treeWord e (geo_addr τ n)) ≤
      geo_d S 1 x₀ + i * L + L := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨u, hu, -, hup⟩ := geo_tree_rest heB σ (i + 1) k
  obtain ⟨v, hv, -, hvp⟩ := geo_tree_rest heB τ (i + 1) k
  obtain ⟨w, hw, hwl, hwp⟩ := geo_tree_rest heB σ 0 i
  have e1 : treeWord e (geo_addr σ (i + 1)) =
      treeWord e (geo_addr σ i) * e (geo_addr σ i) (σ i) := rfl
  have e2 : treeWord e (geo_addr τ (i + 1)) =
      treeWord e (geo_addr σ i) * e (geo_addr σ i) (τ i) := by
    rw [geo_addr_congr σ τ i hi]; rfl
  have e3 : treeWord e (geo_addr σ i) = w.prod := by
    rw [Nat.zero_add] at hwp
    rw [hwp]; exact one_mul _
  have a1 := geo_word_len h hB w hw
  rw [hwl, ← e3] at a1
  rw [hup, hvp, e1, e2, mul_assoc, mul_assoc]
  have a2 := (abs_le.1 (geo_gp_act h x₀
    (treeWord e (geo_addr σ i) * (e (geo_addr σ i) (σ i) * u.prod))
    (treeWord e (geo_addr σ i) * (e (geo_addr σ i) (τ i) * v.prod)))).2
  have a3 := (abs_le.1 (geo_gp_act h (treeWord e (geo_addr σ i))
    (e (geo_addr σ i) (σ i) * u.prod) (e (geo_addr σ i) (τ i) * v.prod))).2
  have a4 := hB.sep _ (heB (geo_addr σ i) (σ i)) _ (heB (geo_addr σ i) (τ i))
    (fun hc => hi' (he _ hc)) u v hu hv
  linarith

theorem geo_branch_far (h : Geo S) {L : ℝ} (hB : FreeSet S B L)
    (heB : ∀ s i, e s i ∈ B) (x₀ : Γ) (σ : ℕ → Fin b) (n : ℕ) :
    n - L - geo_d S 1 x₀ ≤ geo_d S 1 (x₀ * treeWord e (geo_addr σ n)) := by
  obtain ⟨w, hw, hwl, hwp⟩ := geo_tree_rest heB σ 0 n
  have e3 : treeWord e (geo_addr σ n) = w.prod := by
    rw [Nat.zero_add] at hwp
    rw [hwp]; exact one_mul _
  have a := hB.prog w [] hw (by simp)
  rw [List.prod_nil, mul_one, geo_gp_self, hwl] at a
  rw [e3]
  linarith [(abs_le.1 (geo_len_act h x₀ w.prod)).1]
end Tree

section Geometry
variable {Γ : Type*} [Group Γ] {S : Finset Γ}

theorem dim_ge_of_tree (h : Geo S) {X : Type*} [MetricSpace X] [CompactSpace X] {a : ℝ} {ι : Γ → X}
    (ha : 1 < a) (hι : IsVisualCompactification S a ι) {B : Finset Γ} {L : ℝ} {b : ℕ} (hL : 0 < L)
    (hb : 2 ≤ b) (hB : FreeSet S B L) {V : Set Γ} (x₀ : Γ) (e : List (Fin b) → Fin b → Γ)
    (he : ∀ s, Function.Injective (e s)) (heB : ∀ s i, e s i ∈ B)
    (hV : ∀ s, x₀ * treeWord e s ∈ V) :
    ENNReal.ofReal (Real.logb a b / L) ≤ dimH (closure (ι '' V) \ Set.range ι) := by
  classical
  obtain ⟨-, -, C, hC, hvis⟩ := hι
  have ha0 : 0 < a := by linarith
  have hC0 : 0 < C := by linarith
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hU : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  -- a limit point of every branch
  have hlim : ∀ σ : ℕ → Fin b, ∃ ξ : X, Tendsto (fun n => ι (x₀ * treeWord e (geo_addr σ n)))
      (hyperfilter ℕ : Ultrafilter ℕ) (𝓝 ξ) := by
    intro σ
    obtain ⟨ξ, -, hξ⟩ := isCompact_univ.ultrafilter_le_nhds
      ((hyperfilter ℕ).map fun n => ι (x₀ * treeWord e (geo_addr σ n))) (by simp)
    exact ⟨ξ, hξ⟩
  choose Φ hΦ using hlim
  have hfar : ∀ (σ : ℕ → Fin b) (K : ℝ), ∀ᶠ n : ℕ in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      K < geo_d S 1 (x₀ * treeWord e (geo_addr σ n)) := by
    intro σ K
    obtain ⟨m, hm⟩ := exists_nat_gt (K + L + geo_d S 1 x₀)
    filter_upwards [hU (eventually_ge_atTop m)] with n hn
    have hn' : (m : ℝ) ≤ n := by exact_mod_cast hn
    linarith [geo_branch_far h hB heB x₀ σ n]
  have hE : Set.range Φ ⊆ closure (ι '' V) \ Set.range ι := by
    rintro _ ⟨σ, rfl⟩
    refine ⟨mem_closure_of_tendsto (hΦ σ) (Eventually.of_forall fun n =>
      Set.mem_image_of_mem ι (hV _)), ?_⟩
    rintro ⟨y, hy⟩
    have l1 := (hΦ σ).dist (tendsto_const_nhds (x := ι y))
    have l2 : a ^ (-geo_d S 1 y) / C ≤ dist (Φ σ) (ι y) := by
      refine ge_of_tendsto l1 ?_
      filter_upwards [hfar σ (geo_d S 1 y)] with n hn
      refine le_trans ?_ (hvis _ y (fun hc => by rw [hc] at hn; exact lt_irrefl _ hn)).1
      have := geo_gp_le_left h y (x₀ * treeWord e (geo_addr σ n))
      rw [geo_gp_comm h] at this
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le ha.le (neg_le_neg this)) hC0.le
    rw [hy, dist_self] at l2
    have : 0 < a ^ (-geo_d S 1 y) / C := by positivity
    linarith
  have hsep : ∀ (σ τ : ℕ → Fin b) (i : ℕ), (∀ k < i, σ k = τ k) → σ i ≠ τ i →
      a ^ (-(geo_d S 1 x₀ + i * L + L)) / C ≤ dist (Φ σ) (Φ τ) := by
    intro σ τ i hi hi'
    refine ge_of_tendsto ((hΦ σ).dist (hΦ τ)) ?_
    filter_upwards [hfar σ (geo_d S 1 x₀ + i * L + L), hU (eventually_ge_atTop (i + 1))]
      with n hn hn'
    have k := geo_branch_sep h hB he heB x₀ σ τ i hi hi' n hn'
    refine le_trans ?_ (hvis _ _ (fun hc => by
      rw [← hc, geo_gp_self] at k; linarith)).1
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le ha.le (neg_le_neg k)) hC0.le
  have hfirst : ∀ σ τ : ℕ → Fin b, σ ≠ τ → ∃ i, (∀ k < i, σ k = τ k) ∧ σ i ≠ τ i := by
    intro σ τ hστ
    have hex := Function.ne_iff.1 hστ
    exact ⟨Nat.find hex, fun k hk => not_not.1 (Nat.find_min hex hk), Nat.find_spec hex⟩
  have hinj : Function.Injective Φ := by
    intro σ τ hστ
    by_contra hne
    obtain ⟨i, hi, hi'⟩ := hfirst σ τ hne
    have k := hsep σ τ i hi hi'
    rw [hστ, dist_self] at k
    have : 0 < a ^ (-(geo_d S 1 x₀ + i * L + L)) / C := by positivity
    linarith
  set r : ℝ := Real.logb a b / L with hr
  have hr0 : 0 < r := div_pos (Real.logb_pos ha hb1) hL
  have hbr : a ^ (L * r) = b := by
    rw [hr, mul_div_cancel₀ _ hL.ne']
    exact Real.rpow_logb ha0 ha.ne' (by linarith)
  let f : X → ℝ := Function.extend Φ (Real.ofDigits (b := b)) 0
  have hf : ∀ σ, f (Φ σ) = Real.ofDigits σ := fun σ => hinj.extend_apply _ _ σ
  let K : ℝ := (C * a ^ (geo_d S 1 x₀ + L)) ^ r
  have hK : 0 ≤ K := by positivity
  have hreal : ∀ σ τ, dist (f (Φ σ)) (f (Φ τ)) ≤ K * dist (Φ σ) (Φ τ) ^ r := by
    intro σ τ
    by_cases hστ : σ = τ
    · rw [hστ, dist_self]; positivity
    obtain ⟨i, hi, hi'⟩ := hfirst σ τ hστ
    rw [hf, hf, Real.dist_eq]
    refine (Real.abs_ofDigits_sub_ofDigits_le hi).trans ?_
    have k := hsep σ τ i hi hi'
    rw [div_le_iff₀ hC0] at k
    have k1 : a ^ (-(i * L)) ≤ C * a ^ (geo_d S 1 x₀ + L) * dist (Φ σ) (Φ τ) := by
      have : a ^ (-(i * L)) = a ^ (geo_d S 1 x₀ + L) * a ^ (-(geo_d S 1 x₀ + i * L + L)) := by
        rw [← Real.rpow_add ha0]; congr 1; ring
      rw [this]
      calc _ ≤ a ^ (geo_d S 1 x₀ + L) * (dist (Φ σ) (Φ τ) * C) := by gcongr
        _ = _ := by ring
    have k2 : ((b : ℝ)⁻¹) ^ i = (a ^ (-(i * L))) ^ r := by
      rw [← hbr, ← Real.rpow_neg ha0.le, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le,
        ← Real.rpow_mul ha0.le]
      congr 1; ring
    have k3 := Real.rpow_le_rpow (by positivity) k1 hr0.le
    rw [Real.mul_rpow (by positivity) dist_nonneg] at k3
    rw [inv_pow] at k2
    exact k2.le.trans k3
  have hhol : HolderOnWith K.toNNReal r.toNNReal f (Set.range Φ) := by
    rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩
    rw [edist_dist, edist_dist, Real.coe_toNNReal _ hr0.le,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hr0.le]
    change _ ≤ ENNReal.ofReal K * _
    rw [← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hreal σ τ)
  have hdim := hhol.dimH_image_le (Real.toNNReal_pos.2 hr0)
  have : NeZero b := ⟨by omega⟩
  have hsurj : Set.Icc (0 : ℝ) 1 ⊆ f '' Set.range Φ := by
    intro t ht
    obtain ⟨σ, -, hσ⟩ := Real.ofDigits_SurjOn (b := b) (by omega) ht
    exact ⟨Φ σ, ⟨σ, rfl⟩, (hf σ).trans hσ⟩
  have hone : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num⟩)]
    simp
  have h1 : 1 ≤ dimH (Set.range Φ) / (r.toNNReal : ℝ≥0∞) :=
    hone.symm.le.trans ((dimH_mono hsurj).trans hdim)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hr0)) (Or.inl ENNReal.coe_ne_top),
    one_mul] at h1
  exact h1.trans (dimH_mono hE)
end Geometry

section Walk
variable {Γ : Type*} [Group Γ] {S : Finset Γ} {μ : PMF Γ}

theorem walk_aux_succ (n : ℕ) (z : Γ) :
    walkLaw μ (n + 1) z = ∑' x, walkLaw μ n x * μ (x⁻¹ * z) := by
  classical
  rw [walkLaw, PMF.bind_apply]
  refine tsum_congr fun x => ?_
  congr 1
  rw [PMF.map_apply, tsum_eq_single (x⁻¹ * z)]
  · simp
  · intro b hb
    rw [if_neg]
    rintro rfl
    simp at hb

theorem walk_aux_conv (m n : ℕ) (z : Γ) :
    walkLaw μ (m + n) z = ∑' y, walkLaw μ m y * walkLaw μ n (y⁻¹ * z) := by
  classical
  induction n generalizing z with
  | zero =>
    rw [tsum_eq_single z]
    · simp [walkLaw]
    · intro b hb
      have : ¬ (b⁻¹ * z = 1) := fun h => hb (inv_mul_eq_one.1 h)
      simp [walkLaw, this]
  | succ n ih =>
    rw [← add_assoc, walk_aux_succ]
    simp_rw [ih, walk_aux_succ n, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun y => ?_
    rw [← (Equiv.mulLeft y).tsum_eq
      (fun x => walkLaw μ m y * walkLaw μ n (y⁻¹ * x) * μ (x⁻¹ * z))]
    refine tsum_congr fun x => ?_
    simp [mul_assoc]

theorem walk_aux_one (z : Γ) : walkLaw μ 1 z = μ z := by
  classical
  rw [walk_aux_succ 0, tsum_eq_single 1]
  · simp [walkLaw]
  · intro b hb
    simp [walkLaw, hb]

theorem walk_aux_succ' (n : ℕ) (z : Γ) :
    walkLaw μ (n + 1) z = ∑' s, μ s * walkLaw μ n (s⁻¹ * z) := by
  rw [add_comm, walk_aux_conv]
  simp_rw [walk_aux_one]

theorem walk_aux_symm (hsym : ∀ x, μ x⁻¹ = μ x) (n : ℕ) (x : Γ) :
    walkLaw μ n x⁻¹ = walkLaw μ n x := by
  classical
  induction n generalizing x with
  | zero => simp [walkLaw]
  | succ n ih =>
    rw [walk_aux_succ, walk_aux_succ', ← (Equiv.mulLeft x⁻¹).tsum_eq]
    refine tsum_congr fun s => ?_
    have h1 : walkLaw μ n (x⁻¹ * s) = walkLaw μ n (s⁻¹ * x) := by
      rw [← ih (s⁻¹ * x)]; simp
    have h2 : (x⁻¹ * s)⁻¹ * x⁻¹ = s⁻¹ := by group
    rw [Equiv.coe_mulLeft, h1, h2, hsym, mul_comm]

theorem walk_aux_mul_le (m n : ℕ) (x y : Γ) :
    walkLaw μ m x * walkLaw μ n y ≤ walkLaw μ (m + n) (x * y) := by
  rw [walk_aux_conv]
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum x)
  simp

theorem walk_aux_pow (m k : ℕ) : walkLaw μ m (1 : Γ) ^ k ≤ walkLaw μ (m * k) 1 := by
  classical
  induction k with
  | zero => simp [walkLaw]
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    calc _ ≤ walkLaw μ (m * k) (1 : Γ) * walkLaw μ m 1 := by gcongr
      _ ≤ _ := by simpa using walk_aux_mul_le (μ := μ) (m * k) m 1 1

theorem walk_aux_sq (hsym : ∀ x, μ x⁻¹ = μ x) (n : ℕ) (x : Γ) :
    walkLaw μ n x ^ 2 ≤ walkLaw μ (2 * n) 1 := by
  have := walk_aux_mul_le (μ := μ) n n x x⁻¹
  rwa [walk_aux_symm hsym, ← sq, mul_inv_cancel, ← two_mul] at this

theorem walk_aux_bdd : IsBoundedUnder (· ≤ ·) atTop
    (fun n : ℕ => ((walkLaw μ n (1 : Γ)).toReal) ^ (1 / (n : ℝ))) := by
  refine isBoundedUnder_of ⟨1, fun n => ?_⟩
  refine Real.rpow_le_one ENNReal.toReal_nonneg ?_ (by positivity)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)

theorem walk_aux_root {m : ℕ} (hm : m ≠ 0) :
    ((walkLaw μ m (1 : Γ)).toReal) ^ ((m : ℝ)⁻¹) ≤ spectralRadius μ := by
  refine le_limsup_of_frequently_le ?_ walk_aux_bdd
  refine frequently_atTop.2 fun N => ⟨m * (N + 1), ?_, ?_⟩
  · nlinarith [Nat.pos_of_ne_zero hm]
  · have h1 : (walkLaw μ m (1 : Γ)).toReal ^ (N + 1) ≤ (walkLaw μ (m * (N + 1)) (1 : Γ)).toReal := by
      rw [← ENNReal.toReal_pow]
      exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (walk_aux_pow m (N + 1))
    calc _ = ((walkLaw μ m (1 : Γ)).toReal ^ (N + 1)) ^ (1 / ((m * (N + 1) : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
          congr 1
          have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
          push_cast
          field_simp
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by positivity)

theorem walk_aux_rho_pos (hsym : ∀ x, μ x⁻¹ = μ x) : 0 < spectralRadius μ := by
  obtain ⟨s, hs⟩ := μ.support_nonempty
  have h1 := walk_aux_sq hsym 1 s
  rw [walk_aux_one] at h1
  have h2 : 0 < walkLaw μ (2 * 1) (1 : Γ) :=
    lt_of_lt_of_le (ENNReal.pow_pos (pos_iff_ne_zero.2 hs) 2) h1
  refine lt_of_lt_of_le ?_ (walk_aux_root (μ := μ) (m := 2 * 1) (by norm_num))
  exact Real.rpow_pos_of_pos (ENNReal.toReal_pos h2.ne' (PMF.apply_ne_top _ _)) _

theorem R_facts (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) :
    1 ≤ R μ ∧ R μ ≠ ⊤ ∧ 0 < spectralRadius μ := by
  have h0 := walk_aux_rho_pos hsym
  refine ⟨?_, ENNReal.ofReal_ne_top, h0⟩
  rw [R, ENNReal.one_le_ofReal]
  refine (one_le_inv₀ h0).2 ?_
  refine limsup_le_of_le ?_ (Eventually.of_forall fun n => ?_)
  · exact IsCoboundedUnder.of_frequently_ge (a := 0)
      (Frequently.of_forall fun n => by positivity)
  · refine Real.rpow_le_one ENNReal.toReal_nonneg ?_ (by positivity)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)

theorem walk_le (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) (n : ℕ) (x : Γ) :
    walkLaw μ n x * R μ ^ n ≤ 1 := by
  have h0 := walk_aux_rho_pos hsym
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using PMF.coe_le_one _ _
  have h1 : walkLaw μ (2 * n) (1 : Γ) ≤ ENNReal.ofReal (spectralRadius μ) ^ (2 * n) := by
    rw [← ENNReal.ofReal_pow h0.le]
    refine (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)).2 ?_
    have h2n : 2 * n ≠ 0 := by omega
    rw [← Real.rpow_inv_natCast_pow (x := (walkLaw μ (2 * n) (1 : Γ)).toReal)
      ENNReal.toReal_nonneg h2n]
    exact pow_le_pow_left₀ (by positivity) (walk_aux_root h2n) _
  refine (pow_le_one_iff two_ne_zero).1 ?_
  calc (walkLaw μ n x * R μ ^ n) ^ 2 = walkLaw μ n x ^ 2 * R μ ^ (2 * n) := by ring
    _ ≤ ENNReal.ofReal (spectralRadius μ) ^ (2 * n) * R μ ^ (2 * n) := by
      exact mul_le_mul' ((walk_aux_sq hsym n x).trans h1) le_rfl
    _ = 1 := by
      rw [← mul_pow, R, ← ENNReal.ofReal_mul h0.le, mul_inv_cancel₀ h0.ne']
      simp

theorem walk_aux_cauchy (f g : ℕ → ℝ≥0∞) (r : ℝ≥0∞) :
    (∑' i, f i * r ^ i) * (∑' j, g j * r ^ j) =
      ∑' n, (∑ i ∈ Finset.range (n + 1), f i * g (n - i)) * r ^ n := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod (f := fun i j => f i * r ^ i * (g j * r ^ j)),
    ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [tsum_fintype, Finset.sum_mul,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j * r ^ n),
    Finset.univ_eq_attach]
  refine (Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal n)
    (fun p : ℕ × ℕ => f p.1 * r ^ p.1 * (g p.2 * r ^ p.2))).trans ?_
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]
  ring

theorem walk_aux_fp_conv (n : ℕ) (z w : Γ) :
    ∑ i ∈ Finset.range (n + 1), fp μ i z * walkLaw μ (n - i) w ≤ walkLaw μ n (z * w) ∧
    (w = 1 → ∑ i ∈ Finset.range (n + 1), fp μ i z * walkLaw μ (n - i) w = walkLaw μ n (z * w)) := by
  classical
  induction n generalizing z with
  | zero =>
    by_cases hz : z = 1
    · simp [fp, hz]
    · refine ⟨by simp [fp, hz], ?_⟩
      rintro rfl
      simp [fp, hz, walkLaw]
  | succ n ih =>
    by_cases hz : z = 1
    · subst hz
      rw [Finset.sum_range_succ']
      simp [fp]
    · have h0 : fp μ 0 z = 0 := by simp [fp, hz]
      have h : ∀ i, fp μ (i + 1) z = ∑' s, μ s * fp μ i (s⁻¹ * z) := fun i => by simp [fp, hz]
      have key : ∑ i ∈ Finset.range (n + 1 + 1), fp μ i z * walkLaw μ (n + 1 - i) w =
          ∑' s, μ s * ∑ i ∈ Finset.range (n + 1), fp μ i (s⁻¹ * z) * walkLaw μ (n - i) w := by
        rw [Finset.sum_range_succ', h0, zero_mul, add_zero]
        simp_rw [Finset.mul_sum]
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h, ← ENNReal.tsum_mul_right, Nat.add_sub_add_right]
        exact tsum_congr fun s => mul_assoc _ _ _
      rw [key, walk_aux_succ']
      constructor
      · refine ENNReal.tsum_le_tsum fun s => ?_
        rw [← mul_assoc]
        exact mul_le_mul' le_rfl (ih (s⁻¹ * z)).1
      · intro hw
        refine tsum_congr fun s => ?_
        rw [(ih (s⁻¹ * z)).2 hw, mul_assoc]

theorem fp_conv (n : ℕ) (z w : Γ) :
    ∑ i ∈ Finset.range (n + 1), fp μ i z * walkLaw μ (n - i) w ≤ walkLaw μ n (z * w) :=
  (walk_aux_fp_conv n z w).1

theorem green_fp (r : ℝ≥0∞) (x : Γ) : Gr μ r x = (∑' i, fp μ i x * r ^ i) * Gr μ r 1 := by
  rw [Gr, Gr, walk_aux_cauchy]
  refine tsum_congr fun n => ?_
  rw [(walk_aux_fp_conv n x 1).2 rfl, mul_one]

/-- First passage generating function. -/
noncomputable def walk_aux_F (μ : PMF Γ) (r : ℝ≥0∞) (x : Γ) : ℝ≥0∞ := ∑' i, fp μ i x * r ^ i

theorem walk_aux_F_mul_Gr (r : ℝ≥0∞) (x w : Γ) :
    walk_aux_F μ r x * Gr μ r w ≤ Gr μ r (x * w) := by
  rw [walk_aux_F, Gr, walk_aux_cauchy, Gr]
  refine ENNReal.tsum_le_tsum fun n => ?_
  gcongr
  exact fp_conv n x w

theorem walk_aux_one_le_Gr (r : ℝ≥0∞) : 1 ≤ Gr μ r (1 : Γ) :=
  le_trans (by simp [walkLaw]) (ENNReal.le_tsum 0)

theorem walk_aux_Gr_ne_zero (r : ℝ≥0∞) : Gr μ r (1 : Γ) ≠ 0 :=
  (one_pos.trans_le (walk_aux_one_le_Gr r)).ne'

theorem walk_aux_F_one (r : ℝ≥0∞) : walk_aux_F μ r (1 : Γ) = 1 := by
  rw [walk_aux_F, tsum_eq_single 0]
  · simp [fp]
  · intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ n => simp [fp]

theorem walk_aux_F_mul {r : ℝ≥0∞} (h : Gr μ r (1 : Γ) ≠ ⊤) (x y : Γ) :
    walk_aux_F μ r x * walk_aux_F μ r y ≤ walk_aux_F μ r (x * y) := by
  have h1 := walk_aux_F_mul_Gr (μ := μ) r x y
  rw [green_fp r y, green_fp r (x * y), ← mul_assoc] at h1
  exact (ENNReal.mul_le_mul_iff_left (walk_aux_Gr_ne_zero r) h).1 h1

theorem walk_aux_F_inv (hsym : ∀ x, μ x⁻¹ = μ x) {r : ℝ≥0∞} (h : Gr μ r (1 : Γ) ≠ ⊤) (x : Γ) :
    walk_aux_F μ r x⁻¹ = walk_aux_F μ r x := by
  refine (ENNReal.mul_left_inj (walk_aux_Gr_ne_zero (μ := μ) r) h).1 ?_
  have h1 := green_fp (μ := μ) r x
  have h2 := green_fp (μ := μ) r x⁻¹
  rw [walk_aux_F, walk_aux_F, ← h1, ← h2, Gr, Gr]
  simp_rw [walk_aux_symm hsym]

theorem walk_aux_F_le_one (hsym : ∀ x, μ x⁻¹ = μ x) {r : ℝ≥0∞} (h : Gr μ r (1 : Γ) ≠ ⊤) (x : Γ) :
    walk_aux_F μ r x ≤ 1 := by
  have h1 := walk_aux_F_mul h x x⁻¹
  rw [walk_aux_F_inv hsym h, mul_inv_cancel, walk_aux_F_one, ← sq] at h1
  exact (pow_le_one_iff two_ne_zero).1 h1

/-- Left continuity of power series with bounded coefficients. -/
theorem walk_aux_tendsto {a : ℕ → ℝ≥0∞} (ha : ∀ i, a i ≠ ⊤) (ρ : ℝ≥0∞) :
    Tendsto (fun r => ∑' i, a i * r ^ i) (𝓝[<] ρ) (𝓝 (∑' i, a i * ρ ^ i)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nat_tsum _).eventually (lt_mem_nhds hc)).exists
    have h1 : Tendsto (fun r : ℝ≥0∞ => ∑ i ∈ Finset.range n, a i * r ^ i) (𝓝[<] ρ)
        (𝓝 (∑ i ∈ Finset.range n, a i * ρ ^ i)) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      exact ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.pow (tendsto_id.mono_left nhdsWithin_le_nhds)) (Or.inr (ha i))
    filter_upwards [h1.eventually (lt_mem_nhds hn)] with r hr
    exact hr.trans_le (ENNReal.sum_le_tsum _)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_) hc
    gcongr
    exact le_of_lt hr

theorem walk_aux_wl_one : wordLength S (1 : Γ) = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨[], by simp, rfl, rfl⟩)

theorem walk_aux_wl_spec (h : Geo S) (x : Γ) :
    ∃ w : List Γ, (∀ y ∈ w, y ∈ S) ∧ w.prod = x ∧ w.length = wordLength S x := by
  obtain ⟨w, -, hw, hp⟩ := h.gen x
  exact Nat.sInf_mem (s := {n | ∃ w : List Γ, (∀ y ∈ w, y ∈ S) ∧ w.prod = x ∧ w.length = n})
    ⟨w.length, w, hw, hp, rfl⟩

theorem walk_aux_wl_mul (h : Geo S) (x y : Γ) :
    wordLength S (x * y) ≤ wordLength S x + wordLength S y := by
  obtain ⟨u, hu, hu1, hu2⟩ := walk_aux_wl_spec h x
  obtain ⟨v, hv, hv1, hv2⟩ := walk_aux_wl_spec h y
  refine Nat.sInf_le ⟨u ++ v, ?_, by simp [hu1, hv1], by simp [hu2, hv2]⟩
  intro z hz
  rcases List.mem_append.1 hz with hz | hz
  · exact hu z hz
  · exact hv z hz

theorem walk_aux_gp_self (x : Γ) : gp S x x = wordLength S x := by
  simp [gp, gromovProduct, walk_aux_wl_one]

theorem walk_aux_gp_mul (h : Geo S) (g x y : Γ) :
    gp S (g * x) (g * y) ≤ wordLength S g + gp S x y := by
  have h1 : (wordLength S (g * x) : ℝ) ≤ wordLength S g + wordLength S x := by
    exact_mod_cast walk_aux_wl_mul h g x
  have h2 : (wordLength S (g * y) : ℝ) ≤ wordLength S g + wordLength S y := by
    exact_mod_cast walk_aux_wl_mul h g y
  have h3 : (g * x)⁻¹ * (g * y) = x⁻¹ * y := by group
  simp only [gp, gromovProduct, h3, inv_one, one_mul]
  linarith

open Classical in
/-- Products of `k` elements of `T`. -/
noncomputable def walk_aux_pw (T : Finset Γ) : ℕ → Finset Γ
  | 0 => {1}
  | k + 1 => (T ×ˢ walk_aux_pw T k).image (fun p => p.1 * p.2)

theorem walk_aux_mem_pw (T : Finset Γ) (k : ℕ) (x : Γ) :
    x ∈ walk_aux_pw T k ↔ ∃ u : List Γ, (∀ y ∈ u, y ∈ T) ∧ u.length = k ∧ u.prod = x := by
  classical
  induction k generalizing x with
  | zero =>
    simp only [walk_aux_pw, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      exact ⟨[], by simp, rfl, rfl⟩
    · rintro ⟨u, -, rfl, rfl⟩
      rfl
  | succ k ih =>
    simp only [walk_aux_pw, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨z, w, ⟨hz, hw⟩, rfl⟩
      obtain ⟨u, hu, hl, rfl⟩ := (ih w).1 hw
      exact ⟨z :: u, by simpa using ⟨hz, hu⟩, by simp [hl], by simp⟩
    · rintro ⟨u, hu, hl, rfl⟩
      cases u with
      | nil => simp at hl
      | cons z u =>
        simp only [List.mem_cons, forall_eq_or_imp] at hu
        exact ⟨z, u.prod, ⟨hu.1, (ih _).2 ⟨u, hu.2, by simpa using hl, rfl⟩⟩, by simp⟩

theorem walk_aux_card_pw (T : Finset Γ) (k : ℕ) : (walk_aux_pw T k).card ≤ T.card ^ k := by
  classical
  induction k with
  | zero => simp [walk_aux_pw]
  | succ k ih =>
    rw [walk_aux_pw]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, pow_succ']
    exact Nat.mul_le_mul_left _ ih

theorem walk_aux_sphere_subset (h : Geo S) (n : ℕ) :
    {x : Γ | wordLength S x = n} ⊆ (walk_aux_pw S n : Set Γ) := by
  intro x hx
  obtain ⟨u, hu, hu1, hu2⟩ := walk_aux_wl_spec h x
  exact (walk_aux_mem_pw S n x).2 ⟨u, hu, hu2.trans hx, hu1⟩

theorem walk_aux_sphere_sum (h : Geo S) (n : ℕ) {g : Γ → ℝ≥0∞} {M : ℝ≥0∞} (hg : ∀ x, g x ≤ M) :
    ∑' x : {x : Γ // wordLength S x = n}, g x ≤ (S.card : ℝ≥0∞) ^ n * M := by
  calc ∑' x : {x : Γ // wordLength S x = n}, g x
      ≤ ∑' x : (walk_aux_pw S n : Set Γ), g x :=
        ENNReal.tsum_mono_subtype g (walk_aux_sphere_subset h n)
    _ = ∑ x ∈ walk_aux_pw S n, g x := Finset.tsum_subtype _ g
    _ ≤ (walk_aux_pw S n).card • M := Finset.sum_le_card_nsmul _ _ _ fun x _ => hg x
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      refine mul_le_mul' ?_ le_rfl
      exact_mod_cast walk_aux_card_pw S n

theorem walk_aux_free_len {T : Finset Γ} {L : ℝ} (hT : FreeSet S T L) (u : List Γ)
    (hu : ∀ y ∈ u, y ∈ T) : (u.length : ℝ) - L ≤ wordLength S u.prod := by
  have := hT.prog u [] hu (by simp)
  rwa [List.prod_nil, mul_one, walk_aux_gp_self] at this

theorem walk_aux_free_nonneg {T : Finset Γ} {L : ℝ} (hT : FreeSet S T L) : 0 ≤ L := by
  have := walk_aux_free_len hT [] (by simp)
  simp [walk_aux_wl_one] at this
  exact this

theorem walk_aux_free_inj {T : Finset Γ} {L : ℝ} (hT : FreeSet S T L) :
    ∀ u u' : List Γ, (∀ y ∈ u, y ∈ T) → (∀ y ∈ u', y ∈ T) → u.length = u'.length →
      u.prod = u'.prod → u = u'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | z :: u, z' :: u', hu, hu', hl, hp => by
    have hu1 := hu
    have hu1' := hu'
    simp only [List.mem_cons, forall_eq_or_imp] at hu hu'
    simp only [List.prod_cons] at hp
    by_cases hz : z = z'
    · subst hz
      rw [walk_aux_free_inj hT u u' hu.2 hu'.2 (by simpa using hl) (mul_left_cancel hp)]
    · exfalso
      obtain ⟨m, hm⟩ := exists_nat_gt (2 * L)
      have hr : ∀ y ∈ List.replicate m z, y ∈ T := fun y hy => by
        rw [List.eq_of_mem_replicate hy]; exact hu.1
      have hv : ∀ y ∈ u ++ List.replicate m z, y ∈ T := fun y hy =>
        (List.mem_append.1 hy).elim (hu.2 y) (hr y)
      have hv' : ∀ y ∈ u' ++ List.replicate m z, y ∈ T := fun y hy =>
        (List.mem_append.1 hy).elim (hu'.2 y) (hr y)
      have h1 := hT.sep z hu.1 z' hu'.1 hz _ _ hv hv'
      have h2 : z' * (u' ++ List.replicate m z).prod = z * (u ++ List.replicate m z).prod := by
        rw [List.prod_append, List.prod_append, ← mul_assoc, ← mul_assoc, hp]
      rw [h2, walk_aux_gp_self] at h1
      have h3 := walk_aux_free_len hT (z :: (u ++ List.replicate m z))
        (List.forall_mem_cons.2 ⟨hu.1, hv⟩)
      rw [List.prod_cons] at h3
      simp only [List.length_cons, List.length_append, List.length_replicate] at h3
      push_cast at h3
      have : (0 : ℝ) ≤ u.length := by positivity
      linarith

theorem walk_aux_free_sep (h : Geo S) {T : Finset Γ} {L : ℝ} (hT : FreeSet S T L)
    (v v' : List Γ) (hv : ∀ y ∈ v, y ∈ T) (hv' : ∀ y ∈ v', y ∈ T) :
    ∀ u u' : List Γ, (∀ y ∈ u, y ∈ T) → (∀ y ∈ u', y ∈ T) → u.length = u'.length → u ≠ u' →
      gp S (u.prod * v.prod) (u'.prod * v'.prod) ≤ u.length * L
  | [], [], _, _, _, hne => absurd rfl hne
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | z :: u, z' :: u', hu, hu', hl, hne => by
    simp only [List.mem_cons, forall_eq_or_imp] at hu hu'
    have hL := walk_aux_free_nonneg hT
    have hlen : (0 : ℝ) ≤ u.length := by positivity
    simp only [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, mul_assoc]
    by_cases hz : z = z'
    · subst hz
      have h1 := walk_aux_free_sep h hT v v' hv hv' u u' hu.2 hu'.2 (by simpa using hl)
        (fun h => hne (by rw [h]))
      have h2 := walk_aux_gp_mul h z (u.prod * v.prod) (u'.prod * v'.prod)
      have h3 := hT.len z hu.1
      linarith
    · have h1 := hT.sep z hu.1 z' hu'.1 hz (u ++ v) (u' ++ v')
        (fun y hy => (List.mem_append.1 hy).elim (hu.2 y) (hv y))
        (fun y hy => (List.mem_append.1 hy).elim (hu'.2 y) (hv' y))
      rw [List.prod_append, List.prod_append] at h1
      nlinarith

theorem walk_aux_free_wl (h : Geo S) {T : Finset Γ} {L : ℝ} (hT : FreeSet S T L) (u : List Γ)
    (hu : ∀ y ∈ u, y ∈ T) : (wordLength S u.prod : ℝ) ≤ u.length * L := by
  induction u with
  | nil => simp [walk_aux_wl_one]
  | cons z u ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hu
    have h1 := ih hu.2
    have h2 : (wordLength S (z * u.prod) : ℝ) ≤ wordLength S z + wordLength S u.prod := by
      exact_mod_cast walk_aux_wl_mul h z u.prod
    have h3 := hT.len z hu.1
    simp only [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem walk_aux_flat {T : Finset Γ} {k : ℕ} (u : List Γ) (hu : ∀ y ∈ u, y ∈ walk_aux_pw T k) :
    ∃ v : List Γ, (∀ y ∈ v, y ∈ T) ∧ v.length = k * u.length ∧ v.prod = u.prod := by
  induction u with
  | nil => exact ⟨[], by simp, by simp, rfl⟩
  | cons z u ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hu
    obtain ⟨v, hv, hl, hp⟩ := ih hu.2
    obtain ⟨a, ha, hal, hap⟩ := (walk_aux_mem_pw T k z).1 hu.1
    refine ⟨a ++ v, fun y hy => (List.mem_append.1 hy).elim (ha y) (hv y), ?_, ?_⟩
    · rw [List.length_append, List.length_cons, hal, hl]; ring
    · rw [List.prod_append, List.prod_cons, hap, hp]

theorem walk_aux_pw_free (h : Geo S) {T : Finset Γ} {L : ℝ} (hT : FreeSet S T L) {k : ℕ}
    (hk : 1 ≤ k) : FreeSet S (walk_aux_pw T k) (k * L) := by
  have hL := walk_aux_free_nonneg hT
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_⟩
  · intro z hz z' hz' hne u u' hu hu'
    obtain ⟨v, hv, -, hp⟩ := walk_aux_flat u hu
    obtain ⟨v', hv', -, hp'⟩ := walk_aux_flat u' hu'
    obtain ⟨a, ha, hal, rfl⟩ := (walk_aux_mem_pw T k z).1 hz
    obtain ⟨a', ha', hal', rfl⟩ := (walk_aux_mem_pw T k z').1 hz'
    rw [← hp, ← hp', ← hal]
    exact walk_aux_free_sep h hT v v' hv hv' a a' ha ha' (hal.trans hal'.symm)
      (fun h => hne (by rw [h]))
  · intro z hz
    obtain ⟨a, ha, hal, rfl⟩ := (walk_aux_mem_pw T k z).1 hz
    rw [← hal]
    exact walk_aux_free_wl h hT a ha
  · intro u u' hu hu'
    obtain ⟨v, hv, hl, hp⟩ := walk_aux_flat u hu
    obtain ⟨v', hv', -, hp'⟩ := walk_aux_flat u' hu'
    have h1 := hT.prog v v' hv hv'
    rw [hp, hp', hl] at h1
    push_cast at h1
    have : (0 : ℝ) ≤ u.length := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hk') (add_nonneg this hL)]

theorem walk_aux_sum_pw {T : Finset Γ} {L : ℝ} (hT : FreeSet S T L) (k : ℕ) (H : Γ → ℝ≥0∞) :
    ∑ w ∈ walk_aux_pw T (k + 1), H w = ∑ z ∈ T, ∑ w ∈ walk_aux_pw T k, H (z * w) := by
  classical
  rw [walk_aux_pw, Finset.sum_image, Finset.sum_product]
  rintro ⟨z, w⟩ hzw ⟨z', w'⟩ hzw' heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hzw hzw' heq
  obtain ⟨a, ha, hal, rfl⟩ := (walk_aux_mem_pw T k w).1 hzw.2
  obtain ⟨a', ha', hal', rfl⟩ := (walk_aux_mem_pw T k w').1 hzw'.2
  have := walk_aux_free_inj hT (z :: a) (z' :: a') (by simpa using ⟨hzw.1, ha⟩)
    (by simpa using ⟨hzw'.1, ha'⟩) (by simp [hal, hal']) (by simpa using heq)
  simp only [List.cons.injEq] at this
  rw [this.1, this.2]

theorem walk_aux_R_ne_zero (hsym : ∀ x, μ x⁻¹ = μ x) : R μ ≠ 0 := by
  rw [R, Ne, ENNReal.ofReal_eq_zero, not_le]
  exact inv_pos.2 (walk_aux_rho_pos hsym)

theorem walk_aux_term (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x)
    (r : ℝ≥0∞) (n : ℕ) (x : Γ) : walkLaw μ n x * r ^ n ≤ (r / R μ) ^ n := by
  have hr : r = r / R μ * R μ :=
    (ENNReal.div_mul_cancel (walk_aux_R_ne_zero hsym) ENNReal.ofReal_ne_top).symm
  calc walkLaw μ n x * r ^ n = walkLaw μ n x * R μ ^ n * (r / R μ) ^ n := by
        nth_rw 1 [hr]
        rw [mul_pow]
        ring
    _ ≤ 1 * (r / R μ) ^ n := mul_le_mul' (walk_le hgen hsym n x) le_rfl
    _ = _ := one_mul _

theorem walk_aux_Gr_sq (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x)
    {r : ℝ≥0∞} (hr : r < R μ) : ∑' x, Gr μ r x ^ 2 ≠ ⊤ := by
  have hq : r / R μ < 1 := by
    refine (ENNReal.div_lt_iff (Or.inl (walk_aux_R_ne_zero hsym))
      (Or.inl ENNReal.ofReal_ne_top)).2 ?_
    rwa [one_mul]
  have h1 : ∑' x, Gr μ r x ^ 2 ≤ (∑' n : ℕ, 1 * (r / R μ) ^ n) * (∑' n : ℕ, 1 * (r / R μ) ^ n) := by
    simp_rw [sq, Gr]
    simp_rw [walk_aux_cauchy]
    rw [ENNReal.tsum_comm]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [ENNReal.tsum_mul_right, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    have h2 : ∀ i ∈ Finset.range (n + 1),
        ∑' x, walkLaw μ i x * walkLaw μ (n - i) x = walkLaw μ n (1 : Γ) := by
      intro i hi
      have hi' : i + (n - i) = n := by have := Finset.mem_range.1 hi; omega
      conv_rhs => rw [← hi', walk_aux_conv]
      refine tsum_congr fun x => ?_
      rw [mul_one, walk_aux_symm hsym]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    simpa using walk_aux_term hgen hsym r n 1
  refine ne_top_of_le_ne_top ?_ h1
  simp_rw [one_mul]
  rw [ENNReal.tsum_geometric]
  have h3 : (1 - r / R μ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq).ne'
  exact ENNReal.mul_ne_top h3 h3

theorem walk_aux_Gr_one_ne_top (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x)
    {r : ℝ≥0∞} (hr : r < R μ) : Gr μ r (1 : Γ) ≠ ⊤ := by
  intro h
  refine walk_aux_Gr_sq hgen hsym hr (top_le_iff.1 ?_)
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (1 : Γ))
  rw [h]; simp

theorem walk_aux_F_le_Gr (r : ℝ≥0∞) (x : Γ) : walk_aux_F μ r x ≤ Gr μ r x := by
  rw [green_fp r x]
  exact le_mul_of_one_le_right' (walk_aux_one_le_Gr r)

theorem walk_aux_T_le (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x)
    {r : ℝ≥0∞} (hr : r < R μ) {T : Finset Γ} {L : ℝ} (hT : FreeSet S T L) :
    ∑ z ∈ T, walk_aux_F μ r z ^ 2 ≤ 1 := by
  have hG := walk_aux_Gr_one_ne_top hgen hsym hr
  have h1 : ∀ k, (∑ z ∈ T, walk_aux_F μ r z ^ 2) ^ k ≤
      ∑ w ∈ walk_aux_pw T k, walk_aux_F μ r w ^ 2 := by
    intro k
    induction k with
    | zero => simp [walk_aux_pw, walk_aux_F_one]
    | succ k ih =>
      rw [walk_aux_sum_pw hT, pow_succ']
      refine (mul_le_mul' le_rfl ih).trans ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left' (walk_aux_F_mul hG z w) 2
  by_contra hq
  rw [not_le] at hq
  have h2 : ∀ k, (∑ z ∈ T, walk_aux_F μ r z ^ 2) ^ k ≤ ∑' x, Gr μ r x ^ 2 := fun k =>
    ((h1 k).trans (ENNReal.sum_le_tsum _)).trans
      (ENNReal.tsum_le_tsum fun x => pow_le_pow_left' (walk_aux_F_le_Gr r x) 2)
  have h3 := le_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_top_iff.2 hq)
    (Eventually.of_forall h2)
  exact walk_aux_Gr_sq hgen hsym hr (top_le_iff.1 h3)

theorem walk_aux_pos (hgen : GeneratesSemigroup μ.support) (x : Γ) :
    ∃ n, walkLaw μ n x ≠ 0 := by
  obtain ⟨w, -, hw, rfl⟩ := hgen x
  induction w with
  | nil => exact ⟨0, by simp [walkLaw]⟩
  | cons s w ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hw
    obtain ⟨n, hn⟩ := ih hw.2
    refine ⟨1 + n, ?_⟩
    have h1 := walk_aux_mul_le (μ := μ) 1 n s w.prod
    rw [walk_aux_one] at h1
    rw [List.prod_cons]
    exact fun h => mul_ne_zero ((PMF.mem_support_iff _ _).1 hw.1) hn (nonpos_iff_eq_zero.1 (h ▸ h1))

theorem walk_aux_F_pos (hgen : GeneratesSemigroup μ.support) {r : ℝ≥0∞} (hr : r ≠ 0) (x : Γ) :
    0 < walk_aux_F μ r x := by
  rw [pos_iff_ne_zero]
  intro h
  have h1 : Gr μ r x = 0 := by
    have := green_fp (μ := μ) r x
    rw [← walk_aux_F, h, zero_mul] at this
    exact this
  obtain ⟨n, hn⟩ := walk_aux_pos hgen x
  have h2 := ENNReal.tsum_eq_zero.1 h1 n
  exact mul_ne_zero hn (pow_ne_zero n hr) h2

theorem walk_aux_F_mono {r r' : ℝ≥0∞} (h : r ≤ r') (x : Γ) :
    walk_aux_F μ r x ≤ walk_aux_F μ r' x := by
  refine ENNReal.tsum_le_tsum fun i => ?_
  gcongr

theorem walk_aux_F_low (hgen : GeneratesSemigroup μ.support) (F : Finset Γ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ f ∈ F, ∀ r, 2⁻¹ ≤ r → c ≤ walk_aux_F μ r f := by
  refine ⟨F.inf (walk_aux_F μ 2⁻¹), ?_, fun f hf r hr => ?_⟩
  · exact (Finset.lt_inf_iff ENNReal.zero_lt_top).2 fun f _ => walk_aux_F_pos hgen (by simp) f
  · exact (Finset.inf_le hf).trans (walk_aux_F_mono hr f)

theorem walk_aux_sphere_r (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) :
    ∃ (C : ℝ≥0∞) (n₀ : ℕ), C ≠ ⊤ ∧ ∀ n ≥ n₀, ∀ r, 2⁻¹ ≤ r → r < R μ →
      ∑' x : {x : Γ // wordLength S x = n}, walk_aux_F μ r x ^ 2 ≤ C := by
  obtain ⟨F, c, C, n₀, hc, -, hF⟩ := exists_freeSet h hne
  obtain ⟨c1, hc1, hlow⟩ := walk_aux_F_low (μ := μ) hgen F
  refine ⟨(c1 ^ 2 * c)⁻¹, n₀, ENNReal.inv_ne_top.2 (mul_ne_zero (pow_ne_zero 2 hc1.ne') hc.ne'),
    fun n hn r hr hrR => ?_⟩
  obtain ⟨f, hf, A, -, hA, hfree⟩ := hF n hn (fun x => walk_aux_F μ r x ^ 2)
  have h1 := walk_aux_T_le hgen hsym hrR hfree
  rw [Finset.sum_map] at h1
  rw [ENNReal.le_inv_iff_mul_le, mul_comm, mul_assoc]
  refine le_trans ?_ h1
  refine (mul_le_mul' le_rfl hA).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← mul_pow, mul_comm]
  refine pow_le_pow_left' ?_ 2
  exact (mul_le_mul' le_rfl (hlow f hf r hr)).trans
    (walk_aux_F_mul (walk_aux_Gr_one_ne_top hgen hsym hrR) z f)

theorem walk_aux_fp_ne_top (i : ℕ) (x : Γ) : fp μ i x ≠ ⊤ := by
  classical
  have h1 := fp_conv (μ := μ) i x 1
  have h2 := (Finset.single_le_sum (f := fun j => fp μ j x * walkLaw μ (i - j) (1 : Γ))
    (fun _ _ => zero_le) (Finset.self_mem_range_succ i)).trans h1
  simp [walkLaw] at h2
  exact ne_top_of_le_ne_top (PMF.apply_ne_top _ _) h2

theorem walk_aux_F_tendsto (r : ℝ≥0∞) (x : Γ) :
    Tendsto (fun r => walk_aux_F μ r x) (𝓝[<] r) (𝓝 (walk_aux_F μ r x)) :=
  walk_aux_tendsto (fun i => walk_aux_fp_ne_top i x) r

theorem walk_aux_half_lt (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) :
    2⁻¹ < R μ :=
  lt_of_lt_of_le (by simp) (R_facts hgen hsym).1

theorem walk_aux_neBot (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) :
    (𝓝[<] R μ).NeBot :=
  nhdsLT_neBot_of_exists_lt ⟨_, walk_aux_half_lt hgen hsym⟩

theorem walk_aux_sphere_R (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) :
    ∃ (C : ℝ≥0∞) (n₀ : ℕ), C ≠ ⊤ ∧ ∀ n ≥ n₀,
      ∑' x : {x : Γ // wordLength S x = n}, walk_aux_F μ (R μ) x ^ 2 ≤ C := by
  obtain ⟨C, n₀, hC, H⟩ := walk_aux_sphere_r h hne hgen hsym
  refine ⟨C, n₀, hC, fun n hn => ?_⟩
  have := walk_aux_neBot hgen hsym
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  refine le_of_tendsto (tendsto_finsetSum s fun x _ =>
    ENNReal.Tendsto.pow (walk_aux_F_tendsto (μ := μ) (R μ) (x : Γ)) (n := 2)) ?_
  filter_upwards [Ioo_mem_nhdsLT (walk_aux_half_lt hgen hsym)] with r hr
  exact (ENNReal.sum_le_tsum (f := fun x : {x : Γ // wordLength S x = n} =>
    walk_aux_F μ r x ^ 2) s).trans (H n hn r hr.1.le hr.2)

theorem walk_aux_G_rec (r : ℝ≥0∞) :
    Gr μ r (1 : Γ) = 1 + r * (∑' s, μ s * walk_aux_F μ r s⁻¹) * Gr μ r 1 := by
  have h1 : ∑' n, walkLaw μ (n + 1) (1 : Γ) * r ^ (n + 1) = r * ∑' s, μ s * Gr μ r s⁻¹ := by
    simp_rw [walk_aux_succ', Gr, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun s => tsum_congr fun n => ?_
    rw [mul_one, pow_succ]
    ring
  conv_lhs => rw [Gr, tsum_eq_zero_add' ENNReal.summable, h1]
  congr 1
  · simp [walkLaw]
  · rw [mul_assoc, ← ENNReal.tsum_mul_right]
    congr 1
    refine tsum_congr fun s => ?_
    rw [mul_assoc]
    congr 1
    exact green_fp r s⁻¹

theorem walk_aux_F_rec (r : ℝ≥0∞) {x : Γ} (hx : x ≠ 1) :
    walk_aux_F μ r x = r * ∑' s, μ s * walk_aux_F μ r (s⁻¹ * x) := by
  have h0 : fp μ 0 x = 0 := by simp [fp, hx]
  have h : ∀ i, fp μ (i + 1) x = ∑' s, μ s * fp μ i (s⁻¹ * x) := fun i => by simp [fp, hx]
  conv_lhs => rw [walk_aux_F, tsum_eq_zero_add' ENNReal.summable, h0, zero_mul, zero_add]
  simp_rw [h, walk_aux_F, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun s => tsum_congr fun n => ?_
  rw [pow_succ]
  ring

theorem walk_aux_FR_le_one (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x)
    (x : Γ) : walk_aux_F μ (R μ) x ≤ 1 := by
  have := walk_aux_neBot hgen hsym
  refine le_of_tendsto (walk_aux_F_tendsto (R μ) x) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact walk_aux_F_le_one hsym (walk_aux_Gr_one_ne_top hgen hsym hr) x

theorem walk_aux_FR_mul (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x)
    (x y : Γ) : walk_aux_F μ (R μ) x * walk_aux_F μ (R μ) y ≤ walk_aux_F μ (R μ) (x * y) := by
  have := walk_aux_neBot hgen hsym
  have hx := ne_top_of_le_ne_top ENNReal.one_ne_top (walk_aux_FR_le_one hgen hsym x)
  have hy := ne_top_of_le_ne_top ENNReal.one_ne_top (walk_aux_FR_le_one hgen hsym y)
  refine le_of_tendsto_of_tendsto
    (ENNReal.Tendsto.mul (walk_aux_F_tendsto (R μ) x) (Or.inr hy)
      (walk_aux_F_tendsto (R μ) y) (Or.inr hx)) (walk_aux_F_tendsto (R μ) (x * y)) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact walk_aux_F_mul (walk_aux_Gr_one_ne_top hgen hsym hr) x y

theorem walk_aux_U (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x)
    (hG : Gr μ (R μ) (1 : Γ) = ⊤) : 1 ≤ R μ * ∑' s, μ s * walk_aux_F μ (R μ) s⁻¹ := by
  by_contra hu
  rw [not_le] at hu
  have := walk_aux_neBot hgen hsym
  have h1 : Gr μ (R μ) (1 : Γ) ≤ (1 - R μ * ∑' s, μ s * walk_aux_F μ (R μ) s⁻¹)⁻¹ := by
    refine le_of_tendsto (walk_aux_tendsto (fun i => PMF.apply_ne_top (walkLaw μ i) (1 : Γ)) (R μ)) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change Gr μ r (1 : Γ) ≤ _
    have hr' : r ≤ R μ := le_of_lt hr
    have hfin := walk_aux_Gr_one_ne_top hgen hsym hr
    rw [ENNReal.le_inv_iff_mul_le, ENNReal.mul_sub (fun _ _ => hfin), mul_one,
      tsub_le_iff_right]
    nth_rw 1 [walk_aux_G_rec r]
    refine add_le_add le_rfl ?_
    rw [mul_comm]
    refine mul_le_mul' le_rfl (mul_le_mul' hr' (ENNReal.tsum_le_tsum fun s => ?_))
    exact mul_le_mul' le_rfl (walk_aux_F_mono hr' _)
  rw [hG, top_le_iff] at h1
  exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hu).ne' h1

theorem walk_aux_F_supp (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x)
    (hG : Gr μ (R μ) (1 : Γ) = ⊤) {s : Γ} (hs : μ s ≠ 0) : 1 ≤ walk_aux_F μ (R μ) s := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [walk_aux_F_one]
  have hU := walk_aux_U hgen hsym hG
  set F := walk_aux_F μ (R μ) with hF
  have hR0 := walk_aux_R_ne_zero hsym
  have hle : ∀ u, R μ * (μ u * (F u⁻¹ * F s)) ≤ R μ * (μ u * F (u⁻¹ * s)) := fun u =>
    mul_le_mul' le_rfl (mul_le_mul' le_rfl (walk_aux_FR_mul hgen hsym _ _))
  have h1 : F s = ∑' u, R μ * (μ u * F (u⁻¹ * s)) := by
    rw [ENNReal.tsum_mul_left]
    exact walk_aux_F_rec (R μ) hs1
  have h2 : F s ≤ ∑' u, R μ * (μ u * (F u⁻¹ * F s)) := by
    calc F s = 1 * F s := (one_mul _).symm
      _ ≤ _ := mul_le_mul' hU le_rfl
      _ = _ := by
        simp_rw [← mul_assoc]
        rw [ENNReal.tsum_mul_right]
        simp_rw [mul_assoc]
        rw [ENNReal.tsum_mul_left, mul_assoc]
  have h3 : ¬ R μ * (μ s * (F s⁻¹ * F s)) < R μ * (μ s * F (s⁻¹ * s)) := by
    intro hlt
    have hfin : ∑' u, R μ * (μ u * (F u⁻¹ * F s)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum hle).trans ?_)
      rw [← h1]
      exact walk_aux_FR_le_one hgen hsym s
    have h4 := ENNReal.tsum_lt_tsum hfin hle hlt
    rw [← h1] at h4
    exact absurd h2 (not_le.2 h4)
  rw [not_lt, ENNReal.mul_le_mul_iff_right hR0 ENNReal.ofReal_ne_top,
    ENNReal.mul_le_mul_iff_right hs (PMF.apply_ne_top _ _), inv_mul_cancel, hF,
    walk_aux_F_one] at h3
  refine h3.trans ?_
  calc _ ≤ 1 * walk_aux_F μ (R μ) s := mul_le_mul' (walk_aux_FR_le_one hgen hsym _) le_rfl
    _ = _ := one_mul _

theorem walk_aux_F_all (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x)
    (hG : Gr μ (R μ) (1 : Γ) = ⊤) (x : Γ) : 1 ≤ walk_aux_F μ (R μ) x := by
  obtain ⟨w, -, hw, rfl⟩ := hgen x
  induction w with
  | nil => rw [List.prod_nil, walk_aux_F_one]
  | cons s w ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hw
    rw [List.prod_cons]
    refine le_trans ?_ (walk_aux_FR_mul hgen hsym s w.prod)
    exact one_le_mul (walk_aux_F_supp hgen hsym hG ((PMF.mem_support_iff _ _).1 hw.1)) (ih hw.2)

theorem Gr_ne_top (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) (x : Γ) :
    Gr μ (R μ) x ≤ Gr μ (R μ) 1 ∧ Gr μ (R μ) 1 ≠ ⊤ := by
  constructor
  · rw [green_fp]
    exact mul_le_of_le_one_left' (walk_aux_FR_le_one hgen hsym x)
  · intro hG
    obtain ⟨C, n₀, hC, H⟩ := walk_aux_sphere_R (μ := μ) h hne hgen hsym
    obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hC
    obtain ⟨n, hn, A, hA, hKA⟩ := sphere_card_unbounded h hne K n₀
    refine absurd (H n hn) (not_le.2 (hK.trans_le ?_))
    calc (K : ℝ≥0∞) ≤ A.card := by exact_mod_cast hKA
      _ = ∑ x ∈ A, 1 := by simp
      _ ≤ ∑ x ∈ A, walk_aux_F μ (R μ) x ^ 2 :=
        Finset.sum_le_sum fun x _ => one_le_pow_of_one_le' (walk_aux_F_all hgen hsym hG x) 2
      _ = ∑' x : (A : Set Γ), walk_aux_F μ (R μ) x ^ 2 :=
        (Finset.tsum_subtype A fun x => walk_aux_F μ (R μ) x ^ 2).symm
      _ ≤ _ := ENNReal.tsum_mono_subtype (fun x => walk_aux_F μ (R μ) x ^ 2)
        (s := (A : Set Γ)) (t := {x : Γ | wordLength S x = n}) fun x hx => hA x hx

theorem sphere_sq (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n, ∑' x : {x : Γ // wordLength S x = n}, Gr μ (R μ) x ^ 2 ≤ C := by
  obtain ⟨C, n₀, hC, H⟩ := walk_aux_sphere_R (μ := μ) h hne hgen hsym
  have hG := (Gr_ne_top h hne hgen hsym 1).2
  have hG2 : Gr μ (R μ) (1 : Γ) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hG
  refine ⟨C * Gr μ (R μ) 1 ^ 2 +
    ∑ n ∈ Finset.range n₀, (S.card : ℝ≥0∞) ^ n * Gr μ (R μ) 1 ^ 2, ?_, fun n => ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hC hG2, ENNReal.sum_ne_top.2 fun n _ => ?_⟩
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hG2
  · rcases lt_or_ge n n₀ with hn | hn
    · refine le_trans ?_ le_add_self
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun n => (S.card : ℝ≥0∞) ^ n * Gr μ (R μ) (1 : Γ) ^ 2)
        (fun _ _ => zero_le) (Finset.mem_range.2 hn))
      exact walk_aux_sphere_sum h n (g := fun x => Gr μ (R μ) x ^ 2)
        fun x => pow_le_pow_left' (Gr_ne_top h hne hgen hsym x).1 2
    · refine le_trans (le_of_eq ?_) (le_add_right (mul_le_mul' (H n hn) le_rfl))
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun x => ?_
      rw [green_fp (R μ) (x : Γ), mul_pow]
      rfl

theorem walk_aux_green (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) (x : Γ) :
    greenAtIdentity μ (spectralRadius μ)⁻¹ x = (Gr μ (R μ) x).toReal := by
  have h0 := (R_facts hgen hsym).2.2
  rw [greenAtIdentity, Gr, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun n => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, R, ENNReal.toReal_ofReal (inv_pos.2 h0).le]
  · exact fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (walk_le hgen hsym n x)

theorem walk_aux_growth (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) :
    greenGrowth S μ (spectralRadius μ)⁻¹ = limsup (fun n : ℕ =>
      (∑' x : {x : Γ // wordLength S x = n}, Gr μ (R μ) x).toReal ^ (1 / (n : ℝ))) atTop := by
  rw [greenGrowth]
  congr 1
  funext n
  rw [ENNReal.tsum_toReal_eq]
  · simp_rw [walk_aux_green hgen hsym]
  · exact fun x => ne_top_of_le_ne_top (Gr_ne_top h hne hgen hsym 1).2
      (Gr_ne_top h hne hgen hsym x).1

theorem walk_aux_sphere_fin (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) (n : ℕ) :
    ∑' x : {x : Γ // wordLength S x = n}, Gr μ (R μ) x ≤
      (S.card : ℝ≥0∞) ^ n * Gr μ (R μ) 1 ∧
    ∑' x : {x : Γ // wordLength S x = n}, Gr μ (R μ) x ≠ ⊤ := by
  have h1 := walk_aux_sphere_sum h n (g := fun x => Gr μ (R μ) x)
    fun x => (Gr_ne_top h hne hgen hsym x).1
  refine ⟨h1, ne_top_of_le_ne_top ?_ h1⟩
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
    (Gr_ne_top h hne hgen hsym 1).2

theorem growth_lt (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) {t : ℝ}
    (ht : greenGrowth S μ (spectralRadius μ)⁻¹ < t) :
    ∀ᶠ n : ℕ in atTop, ∑' x : {x : Γ // wordLength S x = n}, Gr μ (R μ) x ≤ ENNReal.ofReal t ^ n := by
  rw [walk_aux_growth h hne hgen hsym] at ht
  have hG := (Gr_ne_top h hne hgen hsym 1).2
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ =>
      (∑' x : {x : Γ // wordLength S x = n}, Gr μ (R μ) x).toReal ^ (1 / (n : ℝ))) := by
    refine isBoundedUnder_of_eventually_le (a := ((S.card : ℝ≥0∞) * Gr μ (R μ) (1 : Γ)).toReal) ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [← Real.pow_rpow_inv_natCast (x := ((S.card : ℝ≥0∞) * Gr μ (R μ) (1 : Γ)).toReal)
      ENNReal.toReal_nonneg hn, one_div]
    refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by positivity)
    rw [← ENNReal.toReal_pow]
    refine ENNReal.toReal_mono (ENNReal.pow_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hG)) ?_
    refine (walk_aux_sphere_fin h hne hgen hsym n).1.trans ?_
    rw [mul_pow]
    exact mul_le_mul' le_rfl (le_self_pow (walk_aux_one_le_Gr _) hn)
  filter_upwards [eventually_lt_of_limsup_lt ht hb, eventually_ne_atTop 0] with n hn hn0
  have h0 : 0 ≤ (∑' x : {x : Γ // wordLength S x = n}, Gr μ (R μ) x).toReal ^ (1 / (n : ℝ)) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  have ht0 : 0 ≤ t := h0.trans hn.le
  rw [← ENNReal.ofReal_pow ht0, ENNReal.le_ofReal_iff_toReal_le
    (walk_aux_sphere_fin h hne hgen hsym n).2 (by positivity)]
  rw [one_div] at hn h0
  rw [← Real.rpow_inv_natCast_pow (x := (∑' x : {x : Γ // wordLength S x = n},
    Gr μ (R μ) x).toReal) ENNReal.toReal_nonneg hn0]
  exact pow_le_pow_left₀ h0 hn.le n

theorem lt_growth (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < greenGrowth S μ (spectralRadius μ)⁻¹) :
    ∃ᶠ n : ℕ in atTop, ENNReal.ofReal t ^ n ≤ ∑' x : {x : Γ // wordLength S x = n}, Gr μ (R μ) x := by
  rw [walk_aux_growth h hne hgen hsym] at ht
  have hc : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ =>
      (∑' x : {x : Γ // wordLength S x = n}, Gr μ (R μ) x).toReal ^ (1 / (n : ℝ))) :=
    IsCoboundedUnder.of_frequently_ge (a := 0)
      (Frequently.of_forall fun n => Real.rpow_nonneg ENNReal.toReal_nonneg _)
  refine ((frequently_lt_of_lt_limsup hc ht).and_eventually (eventually_ne_atTop 0)).mono ?_
  rintro n ⟨hn, hn0⟩
  rw [← ENNReal.ofReal_pow ht0, ENNReal.ofReal_le_iff_le_toReal
    (walk_aux_sphere_fin h hne hgen hsym n).2]
  rw [one_div] at hn
  rw [← Real.rpow_inv_natCast_pow (x := (∑' x : {x : Γ // wordLength S x = n},
    Gr μ (R μ) x).toReal) ENNReal.toReal_nonneg hn0]
  exact pow_le_pow_left₀ ht0 hn.le n

theorem walk_aux_lamQ {ν : PMF ℕ}
    (hν : HasSum (fun k : ℕ => (k : ℝ) * (ν k).toReal) (spectralRadius μ)⁻¹) :
    Tendsto (lamQ ν) atTop (𝓝 (R μ)) := by
  have hR : R μ = ∑' k : ℕ, (k : ℝ≥0∞) * ν k := by
    rw [R, ← hν.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hν.summable]
    refine tsum_congr fun k => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  rw [hR]
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => Eventually.of_forall fun Q => ?_⟩
  · obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nat_tsum _).eventually (lt_mem_nhds hc)).exists
    filter_upwards [eventually_ge_atTop n] with Q hQ
    refine hn.trans_le (le_trans (Finset.sum_le_sum fun k hk => ?_)
      (ENNReal.sum_le_tsum (Finset.range n)))
    have hk' := Finset.mem_range.1 hk
    rw [min_eq_left (by omega)]
  · refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => ?_) hc
    refine mul_le_mul' ?_ le_rfl
    exact_mod_cast min_le_left k Q

theorem walk_aux_trunc (lam : ℝ≥0∞) (K M : ℕ) (z w : Γ) :
    (∑ i ∈ Finset.range (K + 1), fp μ i z * lam ^ i) *
      (∑ j ∈ Finset.range (M + 1), walkLaw μ j w * lam ^ j) ≤
      ∑ N ∈ Finset.range (K + M + 1), walkLaw μ N (z * w) * lam ^ N := by
  classical
  rw [Finset.sum_mul_sum, ← Finset.sum_product',
    ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
      (t := Finset.range (K + M + 1))]
  · refine Finset.sum_le_sum fun N _ => ?_
    refine le_trans ?_ (mul_le_mul' (fp_conv N z w) le_rfl)
    rw [Finset.sum_mul, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => fp μ i z * walkLaw μ j w * lam ^ N)]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p hp => ?_))
      (Finset.sum_le_sum_of_subset fun p hp => ?_)
    · rw [← (Finset.mem_filter.1 hp).2, pow_add]
      ring
    · exact Finset.HasAntidiagonal.mem_antidiagonal.2 (Finset.mem_filter.1 hp).2
  · intro p hp
    have h1 := Finset.mem_range.1 (Finset.mem_product.1 hp).1
    have h2 := Finset.mem_range.1 (Finset.mem_product.1 hp).2
    exact Finset.mem_range.2 (by omega)

theorem walk_aux_pw_low {T : Finset Γ} {L : ℝ} (hT : FreeSet S T L) (lam : ℝ≥0∞) (K k : ℕ) :
    (∑ z ∈ T, ∑ i ∈ Finset.range (K + 1), fp μ i z * lam ^ i) ^ k ≤
      ∑ w ∈ walk_aux_pw T k, ∑ N ∈ Finset.range (k * K + 1), walkLaw μ N w * lam ^ N := by
  induction k with
  | zero =>
    have h0 : walkLaw μ 0 (1 : Γ) = 1 := by simp [walkLaw]
    simp [walk_aux_pw, h0]
  | succ k ih =>
    rw [walk_aux_sum_pw hT, pow_succ']
    refine (mul_le_mul' le_rfl ih).trans ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
    have h1 : (k + 1) * K + 1 = K + k * K + 1 := by ring
    rw [h1]
    exact walk_aux_trunc lam K (k * K) z w

theorem walk_aux_pick (D : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ D * k ^ 3 ≤ 2 ^ k := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 3 (one_lt_two (α := ℝ))
  have h1 := h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (D + 1) by positivity))
  obtain ⟨k, hk, hk1⟩ := (h1.and (eventually_ge_atTop 1)).exists
  refine ⟨k, hk1, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hk
  have h2 : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
  have : ((D * k ^ 3 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast this

theorem walk_aux_nat {k K Q t : ℕ} (hk : 1 ≤ k) :
    1 + 2 * (k * K) * (64 * (1 + Q * (k * K)) * (1 + k * t)) ≤
      (1 + 128 * K * (1 + Q * K) * (1 + t)) * k ^ 3 := by
  have h1 : 1 + Q * (k * K) ≤ k * (1 + Q * K) := by nlinarith
  have h2 : 1 + k * t ≤ k * (1 + t) := by nlinarith
  have h3 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ hk
  calc 1 + 2 * (k * K) * (64 * (1 + Q * (k * K)) * (1 + k * t))
      ≤ k ^ 3 + 2 * (k * K) * (64 * (k * (1 + Q * K)) * (k * (1 + t))) := by gcongr
    _ = _ := by ring

theorem walk_aux_count {T : Finset Γ} {k K Q b : ℕ} {lam θ m : ℝ≥0∞} (hk : 1 ≤ k)
    (hD : (1 + 128 * K * (1 + Q * K) * (1 + T.card)) * k ^ 3 ≤ 2 ^ k) (hθ : 1 ≤ θ)
    (hb : (b : ℝ≥0∞) ≤ 2 * θ ^ k) (hm : 2 * θ < m)
    (hlow : m ^ k ≤ ∑ w ∈ walk_aux_pw T k, ∑ N ∈ Finset.range (k * K + 1),
      walkLaw μ N w * lam ^ N) :
    ∃ N : ℕ, 0 < N ∧
      (b : ℝ≥0∞) * (64 * (1 + Q * N) * (1 + Nat.log 2 (walk_aux_pw T k).card)) ≤
        ∑ w ∈ walk_aux_pw T k, lam ^ N * walkLaw μ N w := by
  by_contra H
  have H' : ∀ N : ℕ, 0 < N → ∑ w ∈ walk_aux_pw T k, lam ^ N * walkLaw μ N w ≤
      (b : ℝ≥0∞) * (64 * (1 + Q * N) * (1 + Nat.log 2 (walk_aux_pw T k).card)) := fun N hN =>
    le_of_not_ge fun h => H ⟨N, hN, h⟩
  have hlog : Nat.log 2 (walk_aux_pw T k).card ≤ k * T.card := by
    calc _ ≤ Nat.log 2 (2 ^ (k * T.card)) := by
          refine Nat.log_mono_right ((walk_aux_card_pw T k).trans ?_)
          rw [mul_comm, pow_mul]
          exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
      _ = _ := Nat.log_pow one_lt_two _
  have h1 : ∀ N ∈ Finset.range (k * K),
      ∑ w ∈ walk_aux_pw T k, walkLaw μ (N + 1) w * lam ^ (N + 1) ≤
        2 * θ ^ k * ((64 * (1 + Q * (k * K)) * (1 + k * T.card) : ℕ) : ℝ≥0∞) := by
    intro N hN
    have hN' : N + 1 ≤ k * K := Finset.mem_range.1 hN
    have h2 := H' (N + 1) N.succ_pos
    simp_rw [mul_comm (walkLaw μ (N + 1) _)]
    refine h2.trans (mul_le_mul' hb ?_)
    have h3 : 64 * (1 + Q * (N + 1)) * (1 + Nat.log 2 (walk_aux_pw T k).card) ≤
        64 * (1 + Q * (k * K)) * (1 + k * T.card) := by gcongr
    exact_mod_cast h3
  have h0 : ∑ w ∈ walk_aux_pw T k, walkLaw μ 0 w * lam ^ 0 ≤ 1 := by
    simp_rw [pow_zero, mul_one]
    exact (ENNReal.sum_le_tsum _).trans (PMF.tsum_coe _).le
  have h2 : m ^ k ≤ 1 + ((k * K : ℕ) : ℝ≥0∞) *
      (2 * θ ^ k * ((64 * (1 + Q * (k * K)) * (1 + k * T.card) : ℕ) : ℝ≥0∞)) := by
    refine hlow.trans ?_
    rw [Finset.sum_comm, Finset.sum_range_succ', add_comm]
    refine add_le_add h0 ((Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_))
    rw [Finset.card_range, nsmul_eq_mul]
  have h3 : m ^ k ≤ (2 * θ) ^ k := by
    calc m ^ k ≤ _ := h2
      _ ≤ θ ^ k + ((k * K : ℕ) : ℝ≥0∞) *
          (2 * θ ^ k * ((64 * (1 + Q * (k * K)) * (1 + k * T.card) : ℕ) : ℝ≥0∞)) :=
        add_le_add (one_le_pow_of_one_le' hθ k) le_rfl
      _ = θ ^ k * ((1 + 2 * (k * K) * (64 * (1 + Q * (k * K)) * (1 + k * T.card)) : ℕ) :
          ℝ≥0∞) := by
        push_cast
        ring
      _ ≤ θ ^ k * ((2 ^ k : ℕ) : ℝ≥0∞) := by
        refine mul_le_mul' le_rfl ?_
        exact_mod_cast (walk_aux_nat hk).trans hD
      _ = _ := by
        rw [mul_pow, mul_comm]
        push_cast
        rfl
  exact absurd h3 (not_le.2 (ENNReal.pow_right_strictMono (by omega) hm))

theorem walk_aux_mass (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) {t : ℝ} (ht1 : 1 < t)
    (ht : t < greenGrowth S μ (spectralRadius μ)⁻¹) :
    ∃ (n : ℕ) (C : ℝ) (T : Finset Γ), 1 ≤ n ∧ 0 ≤ C ∧ FreeSet S T (n + C) ∧
      2 * ENNReal.ofReal (t ^ (n + C)) < ∑ z ∈ T, walk_aux_F μ (R μ) z := by
  obtain ⟨F, c, C, n₀, hc, hC, hF⟩ := exists_freeSet h hne
  obtain ⟨c1, hc1, hlow⟩ := walk_aux_F_low (μ := μ) hgen F
  obtain ⟨t', htt, ht'⟩ := exists_between ht
  have ht0 : 0 < t := by linarith
  have hG := (Gr_ne_top h hne hgen hsym 1).2
  have hG0 := walk_aux_Gr_ne_zero (μ := μ) (R μ)
  -- the constant
  set κ : ℝ≥0∞ := min c1 1 * min c 1 * (Gr μ (R μ) (1 : Γ))⁻¹ with hκ
  have hκ0 : κ ≠ 0 := mul_ne_zero (mul_ne_zero (lt_min hc1 one_pos).ne' (lt_min hc one_pos).ne')
    (ENNReal.inv_ne_zero.2 hG)
  have hκT : κ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))) (ENNReal.inv_ne_top.2 hG0)
  have hκr : 0 < κ.toReal := ENNReal.toReal_pos hκ0 hκT
  have hev : ∀ᶠ n : ℕ in atTop, 2 * t ^ C / κ.toReal < (t' / t) ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ht0).2 htt)).eventually_gt_atTop _
  obtain ⟨n, hn, hn1, hn2, hn3⟩ := ((lt_growth h hne hgen hsym (ht0.le.trans htt.le)
    ht').and_eventually ((eventually_ge_atTop 1).and
      ((eventually_ge_atTop n₀).and hev))).exists
  obtain ⟨f, hf, A, -, hA, hfree⟩ := hF n hn2 (walk_aux_F μ (R μ))
  refine ⟨n, C, _, hn1, hC, hfree, ?_⟩
  have h1 : 2 * ENNReal.ofReal (t ^ (n + C)) < κ * ENNReal.ofReal t' ^ n := by
    have ht'0 : 0 < t' := ht0.trans htt
    rw [← ENNReal.ofReal_toReal hκT, ← ENNReal.ofReal_pow ht'0.le,
      ← ENNReal.ofReal_mul hκr.le, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    rw [Real.rpow_add ht0, Real.rpow_natCast]
    rw [div_pow, div_lt_div_iff₀ hκr (by positivity)] at hn3
    nlinarith
  refine h1.trans_le ?_
  have h2 : ∑' x : {x : Γ // wordLength S x = n}, Gr μ (R μ) x =
      (∑' x : {x : Γ // wordLength S x = n}, walk_aux_F μ (R μ) x) * Gr μ (R μ) 1 := by
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun x => green_fp (R μ) (x : Γ)
  rw [h2] at hn
  calc κ * ENNReal.ofReal t' ^ n
      ≤ κ * ((∑' x : {x : Γ // wordLength S x = n}, walk_aux_F μ (R μ) x) * Gr μ (R μ) 1) :=
        mul_le_mul' le_rfl hn
    _ = min c1 1 * (min c 1 * ∑' x : {x : Γ // wordLength S x = n}, walk_aux_F μ (R μ) x) *
        ((Gr μ (R μ) (1 : Γ))⁻¹ * Gr μ (R μ) 1) := by rw [hκ]; ring
    _ = min c1 1 * (min c 1 * ∑' x : {x : Γ // wordLength S x = n}, walk_aux_F μ (R μ) x) := by
        rw [ENNReal.inv_mul_cancel hG0 hG, mul_one]
    _ ≤ c1 * (c * ∑' x : {x : Γ // wordLength S x = n}, walk_aux_F μ (R μ) x) :=
        mul_le_mul' (min_le_left _ _) (mul_le_mul' (min_le_left _ _) le_rfl)
    _ ≤ c1 * ∑ z ∈ A, walk_aux_F μ (R μ) z := mul_le_mul' le_rfl hA
    _ ≤ _ := by
        rw [Finset.sum_map, Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [mul_comm]
        exact (mul_le_mul' le_rfl (hlow f hf (R μ) (walk_aux_half_lt hgen hsym).le)).trans
          (walk_aux_FR_mul hgen hsym z f)

theorem exists_good_block (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) {ν : PMF ℕ}
    (hν : HasSum (fun k : ℕ => (k : ℝ) * (ν k).toReal) (spectralRadius μ)⁻¹) {t : ℝ} (ht1 : 1 < t)
    (ht : t < greenGrowth S μ (spectralRadius μ)⁻¹) :
    ∃ (Q N : ℕ) (B : Finset Γ) (L : ℝ) (b : ℕ), 0 < N ∧ 2 ≤ b ∧ 0 < L ∧ FreeSet S B L ∧
      t ^ L ≤ (b : ℝ) ∧
      (b : ℝ≥0∞) * (64 * (1 + Q * N) * (1 + Nat.log 2 B.card)) ≤ ∑ w ∈ B, lamQ ν Q ^ N * walkLaw μ N w := by
  obtain ⟨n, C, T, hn, hC, hT, hmass⟩ := walk_aux_mass h hne hgen hsym ht1 ht
  have ht0 : 0 < t := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hτ : 1 < t ^ (n + C) := Real.one_lt_rpow ht1 (by linarith)
  -- truncate the first passage series
  have h1 : Tendsto (fun K : ℕ => ∑ z ∈ T, ∑ i ∈ Finset.range (K + 1), fp μ i z * R μ ^ i) atTop
      (𝓝 (∑ z ∈ T, walk_aux_F μ (R μ) z)) :=
    tendsto_finsetSum T fun z _ => (ENNReal.tendsto_nat_tsum _).comp (tendsto_add_atTop_nat 1)
  obtain ⟨K, hK⟩ := (h1.eventually (lt_mem_nhds hmass)).exists
  have h2 : Tendsto (fun Q : ℕ => ∑ z ∈ T, ∑ i ∈ Finset.range (K + 1), fp μ i z * lamQ ν Q ^ i)
      atTop (𝓝 (∑ z ∈ T, ∑ i ∈ Finset.range (K + 1), fp μ i z * R μ ^ i)) :=
    tendsto_finsetSum T fun z _ => tendsto_finsetSum _ fun i _ =>
      ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (walk_aux_lamQ hν))
        (Or.inr (walk_aux_fp_ne_top i z))
  obtain ⟨Q, hQ⟩ := (h2.eventually (lt_mem_nhds hK)).exists
  obtain ⟨k, hk, hD⟩ := walk_aux_pick (1 + 128 * K * (1 + Q * K) * (1 + T.card))
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 0 < (k : ℝ) * (n + C) := by positivity
  have hpow : t ^ ((k : ℝ) * (n + C)) = (t ^ (n + C)) ^ k := by
    rw [mul_comm, Real.rpow_mul_natCast ht0.le]
  have hbig : 1 < t ^ ((k : ℝ) * (n + C)) := Real.one_lt_rpow ht1 hL
  have hb : ((⌈t ^ ((k : ℝ) * (n + C))⌉₊ : ℕ) : ℝ≥0∞) ≤
      2 * ENNReal.ofReal (t ^ (n + C)) ^ k := by
    rw [← ENNReal.ofReal_pow (by positivity), ← hpow, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Nat.ceil_lt_add_one (zero_le_one.trans hbig.le)
    linarith
  obtain ⟨N, hN, hfinal⟩ := walk_aux_count hk hD (ENNReal.one_le_ofReal.2 hτ.le) hb hQ
    (walk_aux_pw_low hT (lamQ ν Q) K k)
  refine ⟨Q, N, walk_aux_pw T k, k * (n + C), ⌈t ^ ((k : ℝ) * (n + C))⌉₊, hN, ?_, hL,
    walk_aux_pw_free h hT hk, Nat.le_ceil _, hfinal⟩
  exact Nat.lt_ceil.2 (by exact_mod_cast hbig)

end Walk

section TreeAux
variable {Γ : Type*} [Group Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ]
  {μ : PMF Γ} {ν : PMF ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {marks : List ℕ → Ω → ℕ × Γ}

/-- The marks split into offspring counts and displacements. -/
def tree_aux_X (marks : List ℕ → Ω → ℕ × Γ) (i : List ℕ × Bool) (ω : Ω) : ℕ × Γ :=
  if i.2 then (0, (marks i.1 ω).2) else ((marks i.1 ω).1, 1)

omit [IsProbabilityMeasure P] [Countable Γ] [MeasurableSingletonClass Γ] in
theorem tree_aux_X_meas (hm : ∀ u, Measurable (marks u)) (i : List ℕ × Bool) :
    Measurable (tree_aux_X marks i) := by
  rcases i with ⟨u, b⟩
  cases b
  · have : tree_aux_X marks (u, false) = fun ω => ((marks u ω).1, (1 : Γ)) := by
      funext ω; simp [tree_aux_X]
    rw [this]; exact (hm u).fst.prodMk measurable_const
  · have : tree_aux_X marks (u, true) = fun ω => ((0 : ℕ), (marks u ω).2) := by
      funext ω; simp [tree_aux_X]
    rw [this]; exact measurable_const.prodMk (hm u).snd

theorem tree_aux_iIndep (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (hind : iIndepFun marks P) :
    iIndepFun (tree_aux_X marks) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let T := S.image Prod.fst
  let A : List ℕ → Set ℕ := fun u => {k | (u, false) ∈ S → (k, (1 : Γ)) ∈ sets (u, false)}
  let B : List ℕ → Set Γ := fun u => {g | (u, true) ∈ S → ((0 : ℕ), g) ∈ sets (u, true)}
  have hA : ∀ u, MeasurableSet (A u) := fun u => (Set.to_countable _).measurableSet
  have hB : ∀ u, MeasurableSet (B u) := fun u => (Set.to_countable _).measurableSet
  have h1 : (⋂ i ∈ S, tree_aux_X marks i ⁻¹' sets i) = ⋂ u ∈ T, marks u ⁻¹' (A u ×ˢ B u) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod]
    constructor
    · intro h u _
      exact ⟨fun hu => by simpa [tree_aux_X] using h _ hu,
        fun hu => by simpa [tree_aux_X] using h _ hu⟩
    · rintro h ⟨u, b⟩ hi
      have := h u (Finset.mem_image_of_mem Prod.fst hi)
      cases b
      · simpa [tree_aux_X] using this.1 hi
      · simpa [tree_aux_X] using this.2 hi
  have h2 : ∀ u, P (marks u ⁻¹' (A u ×ˢ B u)) = ν.toMeasure (A u) * μ.toMeasure (B u) := by
    intro u
    rw [← Measure.map_apply (hm u) ((hA u).prod (hB u)), hlaw u, Measure.prod_prod]
  have h3 : ∀ u, (u, false) ∈ S →
      P (tree_aux_X marks (u, false) ⁻¹' sets (u, false)) = ν.toMeasure (A u) := by
    intro u hu
    have : tree_aux_X marks (u, false) ⁻¹' sets (u, false) = marks u ⁻¹' (A u ×ˢ Set.univ) := by
      ext ω; simp [tree_aux_X, A, hu]
    rw [this, ← Measure.map_apply (hm u) ((hA u).prod .univ), hlaw u, Measure.prod_prod,
      measure_univ, mul_one]
  have h4 : ∀ u, (u, true) ∈ S →
      P (tree_aux_X marks (u, true) ⁻¹' sets (u, true)) = μ.toMeasure (B u) := by
    intro u hu
    have : tree_aux_X marks (u, true) ⁻¹' sets (u, true) = marks u ⁻¹' (Set.univ ×ˢ B u) := by
      ext ω; simp [tree_aux_X, B, hu]
    rw [this, ← Measure.map_apply (hm u) (MeasurableSet.univ.prod (hB u)), hlaw u,
      Measure.prod_prod, measure_univ, one_mul]
  have h5 : ∀ u, (u, false) ∉ S → ν.toMeasure (A u) = 1 := by
    intro u hu
    have : A u = Set.univ := by ext; simp [A, hu]
    rw [this, measure_univ]
  have h6 : ∀ u, (u, true) ∉ S → μ.toMeasure (B u) = 1 := by
    intro u hu
    have : B u = Set.univ := by ext; simp [B, hu]
    rw [this, measure_univ]
  let G : List ℕ × Bool → ℝ≥0∞ :=
    fun i => if i.2 then μ.toMeasure (B i.1) else ν.toMeasure (A i.1)
  have h7 : ∏ i ∈ S, P (tree_aux_X marks i ⁻¹' sets i) = ∏ i ∈ S, G i := by
    refine Finset.prod_congr rfl ?_
    rintro ⟨u, b⟩ hi
    cases b
    · simpa [G] using h3 u hi
    · simpa [G] using h4 u hi
  have h8 : ∏ i ∈ S, G i = ∏ i ∈ T ×ˢ (Finset.univ : Finset Bool), G i := by
    refine Finset.prod_subset ?_ ?_
    · rintro ⟨u, b⟩ hi
      exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem Prod.fst hi, Finset.mem_univ _⟩
    · rintro ⟨u, b⟩ _ hi
      cases b
      · simpa [G] using h5 u hi
      · simpa [G] using h6 u hi
  rw [h1, (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind) T
    (fun u _ => (hA u).prod (hB u)), h7, h8, Finset.prod_product]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [h2]
  simp [G, mul_comm]

/-- Sigma-algebra generated by the coordinates in `I`. -/
def tree_aux_FF (marks : List ℕ → Ω → ℕ × Γ) (I : Set (List ℕ × Bool)) : MeasurableSpace Ω :=
  ⨆ i ∈ I, MeasurableSpace.comap (tree_aux_X marks i) inferInstance

theorem tree_aux_indep (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (hind : iIndepFun marks P)
    {I J : Set (List ℕ × Bool)} (hIJ : Disjoint I J) {E F : Set Ω}
    (hE : MeasurableSet[tree_aux_FF marks I] E) (hF : MeasurableSet[tree_aux_FF marks J] F) :
    P (E ∩ F) = P E * P F := by
  have h := indep_iSup_of_disjoint (fun i => (tree_aux_X_meas hm i).comap_le)
    (tree_aux_iIndep hm hlaw hind) hIJ
  exact (Indep_iff _ _ _).1 h E F hE hF

omit [Countable Γ] [MeasurableSingletonClass Γ] in
theorem tree_aux_FF_le (hm : ∀ u, Measurable (marks u)) (I : Set (List ℕ × Bool)) :
    tree_aux_FF marks I ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun i _ => (tree_aux_X_meas hm i).comap_le

omit [Countable Γ] [MeasurableSingletonClass Γ] [MeasurableSpace Ω] in
theorem tree_aux_FF_X {I : Set (List ℕ × Bool)} {i : List ℕ × Bool} (hi : i ∈ I) :
    Measurable[tree_aux_FF marks I] (tree_aux_X marks i) := by
  have h : MeasurableSpace.comap (tree_aux_X marks i) inferInstance ≤ tree_aux_FF marks I :=
    le_iSup₂ (f := fun i (_ : i ∈ I) => MeasurableSpace.comap (tree_aux_X marks i) inferInstance) i hi
  exact (comap_measurable (tree_aux_X marks i)).mono h le_rfl

omit [Countable Γ] [MeasurableSingletonClass Γ] [MeasurableSpace Ω] in
theorem tree_aux_FF_cnt {I : Set (List ℕ × Bool)} {u : List ℕ} (hi : (u, false) ∈ I) :
    Measurable[tree_aux_FF marks I] (fun ω => (marks u ω).1) := by
  have h := measurable_fst.comp (tree_aux_FF_X (marks := marks) hi)
  have e : (fun ω => (marks u ω).1) = Prod.fst ∘ tree_aux_X marks (u, false) := by
    funext ω; simp [tree_aux_X]
  rw [e]; exact h

omit [Countable Γ] [MeasurableSingletonClass Γ] [MeasurableSpace Ω] in
theorem tree_aux_FF_disp {I : Set (List ℕ × Bool)} {u : List ℕ} (hi : (u, true) ∈ I) :
    Measurable[tree_aux_FF marks I] (fun ω => (marks u ω).2) := by
  have h := measurable_snd.comp (tree_aux_FF_X (marks := marks) hi)
  have e : (fun ω => (marks u ω).2) = Prod.snd ∘ tree_aux_X marks (u, true) := by
    funext ω; simp [tree_aux_X]
  rw [e]; exact h

/-- Coordinates seen by the first `n` generations. -/
def tree_aux_past (n : ℕ) : Set (List ℕ × Bool) :=
  {i | (i.2 = false ∧ i.1.length < n) ∨ (i.2 = true ∧ i.1.length ≤ n)}

omit [MeasurableSpace Ω] in
theorem tree_aux_pos_meas {n : ℕ} (u : List ℕ) (hu : u.length ≤ n) :
    Measurable[tree_aux_FF marks (tree_aux_past n)]
      (fun ω => position (fun v => marks v ω) u) := by
  induction u with
  | nil => exact measurable_const
  | cons i u ih =>
    have h1 := ih (by simp at hu; omega)
    have h2 : Measurable[tree_aux_FF marks (tree_aux_past n)] (fun ω => (marks (i :: u) ω).2) :=
      tree_aux_FF_disp (Or.inr ⟨rfl, hu⟩)
    exact (Measurable.of_discrete (f := fun p : Γ × Γ => p.1 * p.2)).comp (h1.prodMk h2)

omit [MeasurableSpace Ω] [Countable Γ] [MeasurableSingletonClass Γ] in
theorem tree_aux_vert_meas {n : ℕ} (u : List ℕ) (hu : u.length ≤ n) :
    MeasurableSet[tree_aux_FF marks (tree_aux_past n)]
      {ω | isVertex (fun v => marks v ω) u} := by
  induction u with
  | nil => exact MeasurableSet.univ
  | cons i u ih =>
    simp only [List.length_cons] at hu
    have h1 := ih (by omega)
    have h2 : Measurable[tree_aux_FF marks (tree_aux_past n)] (fun ω => (marks u ω).1) :=
      tree_aux_FF_cnt (Or.inl ⟨rfl, by simp; omega⟩)
    exact h1.inter (h2 (measurableSet_Ioi (a := i)))

theorem tree_aux_cnt_prob (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (u : List ℕ) (A : Set ℕ) :
    P {ω | (marks u ω).1 ∈ A} = ν.toMeasure A := by
  have hA : MeasurableSet A := (Set.to_countable _).measurableSet
  have : {ω | (marks u ω).1 ∈ A} = marks u ⁻¹' (A ×ˢ Set.univ) := by ext ω; simp
  rw [this, ← Measure.map_apply (hm u) (hA.prod .univ), hlaw u, Measure.prod_prod,
      measure_univ, mul_one]

theorem tree_aux_disp_prob (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (u : List ℕ) (s : Γ) :
    P {ω | (marks u ω).2 = s} = μ s := by
  have hA : MeasurableSet ({s} : Set Γ) := measurableSet_singleton s
  have : {ω | (marks u ω).2 = s} = marks u ⁻¹' (Set.univ ×ˢ {s}) := by ext ω; simp
  rw [this, ← Measure.map_apply (hm u) (MeasurableSet.univ.prod hA), hlaw u, Measure.prod_prod,
      measure_univ, one_mul, μ.toMeasure_apply_singleton _ hA]

/-- Weight of an address: the probability that all its steps exist. -/
noncomputable def tree_aux_wt (ν : PMF ℕ) : List ℕ → ℝ≥0∞
  | [] => 1
  | i :: u => ν.toMeasure (Set.Ioi i) * tree_aux_wt ν u

theorem tree_aux_tail_sum (ν : PMF ℕ) :
    ∑' i : ℕ, ν.toMeasure (Set.Ioi i) = ∑' k : ℕ, (k : ℝ≥0∞) * ν k := by
  have h : ∀ i : ℕ, ν.toMeasure (Set.Ioi i) = ∑' k : ℕ, if i < k then ν k else 0 := by
    intro i
    rw [ν.toMeasure_apply measurableSet_Ioi]
    refine tsum_congr fun k => ?_
    simp [Set.indicator_apply]
  simp_rw [h]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun k => ?_
  rw [tsum_eq_sum (s := Finset.range k) (by intro i hi; simp at hi; simp; intro h; omega)]
  rw [Finset.sum_congr rfl (g := fun _ => ν k) (by intro i hi; simp at hi; simp [hi])]
  simp

theorem tree_aux_wt_sum (ν : PMF ℕ) (n : ℕ) :
    ∑' u : {u : List ℕ // u.length = n}, tree_aux_wt ν u = (∑' k : ℕ, (k : ℝ≥0∞) * ν k) ^ n := by
  induction n with
  | zero =>
    rw [tsum_eq_single ⟨[], rfl⟩]
    · simp [tree_aux_wt]
    · rintro ⟨u, hu⟩ hne
      exact absurd (Subtype.ext (List.length_eq_zero_iff.1 hu)) hne
  | succ n ih =>
    let e : ℕ × {u : List ℕ // u.length = n} ≃ {u : List ℕ // u.length = n + 1} :=
      { toFun := fun p => ⟨p.1 :: p.2.1, by simp [p.2.2]⟩
        invFun := fun u => match u with
          | ⟨i :: v, h⟩ => (i, ⟨v, by simpa using h⟩)
        left_inv := by rintro ⟨i, v, h⟩; rfl
        right_inv := by
          rintro ⟨u, h⟩
          match u, h with
          | i :: v, h => rfl }
    rw [← e.tsum_eq, ENNReal.tsum_prod']
    have : ∀ (i : ℕ) (v : {u : List ℕ // u.length = n}),
        tree_aux_wt ν (e (i, v)) = ν.toMeasure (Set.Ioi i) * tree_aux_wt ν v := fun i v => rfl
    simp_rw [this, ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]
    rw [tree_aux_tail_sum, pow_succ, mul_comm]

theorem tree_aux_killed_addr (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (hind : iIndepFun marks P)
    (D : Set Γ) (u : List ℕ) : ∀ y : Γ,
    P {ω | isVertex (fun u => marks u ω) u ∧ position (fun u => marks u ω) u = y ∧
        ∀ v, v <:+ u → position (fun u => marks u ω) v ∉ D} ≤
      kwalk μ D u.length y * tree_aux_wt ν u := by
  induction u with
  | nil =>
    intro y
    by_cases h : y = 1 ∧ y ∉ D
    · simp only [List.length_nil, kwalk, tree_aux_wt, if_pos h, mul_one]
      exact prob_le_one
    · have : {ω | isVertex (fun u => marks u ω) [] ∧ position (fun u => marks u ω) [] = y ∧
        ∀ v, v <:+ [] → position (fun u => marks u ω) v ∉ D} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, h1, h2⟩
        have h3 := h2 [] (List.suffix_refl _)
        exact h ⟨h1.symm, h1 ▸ h3⟩
      rw [this]; simp
  | cons i u ih =>
    intro y
    by_cases hy : y ∈ D
    · have : {ω | isVertex (fun u => marks u ω) (i :: u) ∧ position (fun u => marks u ω) (i :: u) = y ∧
        ∀ v, v <:+ (i :: u) → position (fun u => marks u ω) v ∉ D} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, h1, h2⟩
        exact h2 _ (List.suffix_refl _) (h1 ▸ hy)
      rw [this]; simp
    · let K : Γ → Set Ω := fun z => {ω | isVertex (fun u => marks u ω) u ∧
        position (fun u => marks u ω) u = z ∧ ∀ v, v <:+ u → position (fun u => marks u ω) v ∉ D}
      have hK : ∀ z, MeasurableSet[tree_aux_FF marks (tree_aux_past u.length)] (K z) := by
        intro z
        refine (tree_aux_vert_meas u le_rfl).inter ?_
        refine ((tree_aux_pos_meas u le_rfl) (measurableSet_singleton z)).inter ?_
        have : {ω | ∀ v, v <:+ u → position (fun u => marks u ω) v ∉ D} =
            ⋂ v : List ℕ, ⋂ _ : v <:+ u, (fun ω => position (fun u => marks u ω) v) ⁻¹' Dᶜ := by
          ext ω; simp
        have h2 : MeasurableSet[tree_aux_FF marks (tree_aux_past u.length)]
            {ω | ∀ v, v <:+ u → position (fun u => marks u ω) v ∉ D} := by
          rw [this]
          exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun hv =>
            (tree_aux_pos_meas v hv.length_le) (Set.to_countable _).measurableSet
        exact h2
      have hsub : {ω | isVertex (fun u => marks u ω) (i :: u) ∧
          position (fun u => marks u ω) (i :: u) = y ∧
          ∀ v, v <:+ (i :: u) → position (fun u => marks u ω) v ∉ D} ⊆
          ⋃ s : Γ, K (y * s⁻¹) ∩ ({ω | (marks u ω).1 ∈ Set.Ioi i} ∩ {ω | (marks (i :: u) ω).2 = s}) := by
        rintro ω ⟨h1, h2, h3⟩
        refine Set.mem_iUnion.2 ⟨(marks (i :: u) ω).2, ⟨h1.1, ?_, ?_⟩, h1.2, rfl⟩
        · exact eq_mul_inv_of_mul_eq h2
        · exact fun v hv => h3 v (hv.trans (List.suffix_cons i u))
      have hprob : ∀ s : Γ, P (K (y * s⁻¹) ∩ ({ω | (marks u ω).1 ∈ Set.Ioi i} ∩
          {ω | (marks (i :: u) ω).2 = s})) =
          P (K (y * s⁻¹)) * (ν.toMeasure (Set.Ioi i) * μ s) := by
        intro s
        have hd1 : Disjoint (tree_aux_past u.length)
            ({(u, false), (i :: u, true)} : Set (List ℕ × Bool)) := by
          rw [Set.disjoint_left]
          rintro ⟨v, b⟩ h1 h2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h2
          simp only [tree_aux_past, Set.mem_setOf_eq] at h1
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h1
        have hd2 : Disjoint ({(u, false)} : Set (List ℕ × Bool)) {(i :: u, true)} := by simp
        have m1 : ∀ I : Set (List ℕ × Bool), (u, false) ∈ I → MeasurableSet[tree_aux_FF marks I]
            {ω | (marks u ω).1 ∈ Set.Ioi i} := fun I hI => tree_aux_FF_cnt hI measurableSet_Ioi
        have m2 : ∀ I : Set (List ℕ × Bool), (i :: u, true) ∈ I → MeasurableSet[tree_aux_FF marks I]
            {ω | (marks (i :: u) ω).2 = s} := fun I hI => tree_aux_FF_disp hI (measurableSet_singleton s)
        rw [tree_aux_indep hm hlaw hind hd1 (hK _) ((m1 _ (by simp)).inter (m2 _ (by simp))),
          tree_aux_indep hm hlaw hind hd2 (m1 _ (by simp)) (m2 _ (by simp)),
          tree_aux_cnt_prob hm hlaw, tree_aux_disp_prob hm hlaw]
      calc _ ≤ P (⋃ s : Γ, K (y * s⁻¹) ∩ ({ω | (marks u ω).1 ∈ Set.Ioi i} ∩
              {ω | (marks (i :: u) ω).2 = s})) := measure_mono hsub
        _ ≤ ∑' s : Γ, P (K (y * s⁻¹) ∩ ({ω | (marks u ω).1 ∈ Set.Ioi i} ∩
              {ω | (marks (i :: u) ω).2 = s})) := measure_iUnion_le _
        _ ≤ ∑' s : Γ, (kwalk μ D u.length (y * s⁻¹) * μ s) *
              (ν.toMeasure (Set.Ioi i) * tree_aux_wt ν u) := by
            refine ENNReal.tsum_le_tsum fun s => ?_
            rw [hprob s]
            calc _ ≤ (kwalk μ D u.length (y * s⁻¹) * tree_aux_wt ν u) *
                  (ν.toMeasure (Set.Ioi i) * μ s) := mul_le_mul' (ih _) le_rfl
              _ = _ := by ring
        _ = _ := by
            rw [ENNReal.tsum_mul_right]
            simp [kwalk, tree_aux_wt, hy]

/-- First moment of the visits to `x` along ancestral lines that avoid `D`. -/
theorem prob_killed_le (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (hind : iIndepFun marks P)
    (D : Set Γ) (x : Γ) :
    P {ω | ∃ u, isVertex (fun u => marks u ω) u ∧ position (fun u => marks u ω) u = x ∧
        ∀ v, v <:+ u → position (fun u => marks u ω) v ∉ D} ≤
      ∑' n, kwalk μ D n x * (∑' k : ℕ, (k : ℝ≥0∞) * ν k) ^ n := by
  have hsub : {ω | ∃ u, isVertex (fun u => marks u ω) u ∧ position (fun u => marks u ω) u = x ∧
        ∀ v, v <:+ u → position (fun u => marks u ω) v ∉ D} ⊆
      ⋃ n : ℕ, ⋃ u : {u : List ℕ // u.length = n}, {ω | isVertex (fun u => marks u ω) u.1 ∧
        position (fun u => marks u ω) u.1 = x ∧
        ∀ v, v <:+ u.1 → position (fun u => marks u ω) v ∉ D} := by
    rintro ω ⟨u, hu⟩
    exact Set.mem_iUnion.2 ⟨u.length, Set.mem_iUnion.2 ⟨⟨u, rfl⟩, hu⟩⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_))
  refine (measure_iUnion_le _).trans ?_
  rw [← tree_aux_wt_sum ν n, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun u => ?_
  have := tree_aux_killed_addr hm hlaw hind D u.1 x
  rwa [u.2] at this

theorem tree_aux_cheb {W : Type*} (s : Finset W) (A : W → Set Ω)
    (C : Set Ω) (hC : MeasurableSet C) (hA : ∀ w ∈ s, MeasurableSet (A w)) (p : ℝ) (hp0 : 0 ≤ p)
    (h1 : ∀ w ∈ s, P.real (A w ∩ C) = P.real C * p)
    (h2 : ∀ w ∈ s, ∀ w' ∈ s, w ≠ w' → P.real ((A w ∩ A w') ∩ C) = P.real C * (p * p))
    {b : ℕ} (hb : 1 ≤ b) (hp : 16 * (b : ℝ) ≤ s.card * p) :
    P.real C ≤ 2 * P.real (C ∩ {ω | ∃ F : Finset W, F ⊆ s ∧ b ≤ F.card ∧ ∀ w ∈ F, ω ∈ A w}) := by
  classical
  let m := P.restrict C
  let I : Set Ω → Ω → ℝ := fun A => A.indicator (fun _ => (1 : ℝ))
  have hI : ∀ A : Set Ω, MeasurableSet A → Integrable (I A) m := fun A hA =>
    (integrable_const (1 : ℝ)).indicator hA
  have hIv : ∀ A : Set Ω, MeasurableSet A → ∫ ω, I A ω ∂m = P.real (A ∩ C) := by
    intro A hA
    have := integral_indicator_const (μ := m) (1 : ℝ) hA
    rw [smul_eq_mul, mul_one, measureReal_restrict_apply hA] at this
    exact this
  have hconst : ∀ c : ℝ, ∫ _ω, c ∂m = P.real C * c := by
    intro c
    rw [integral_const, smul_eq_mul, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter]
  let g : W → W → Ω → ℝ := fun w w' ω => I (A w ∩ A w') ω - p * I (A w) ω - p * I (A w') ω + p * p
  have hgI : ∀ w ∈ s, ∀ w' ∈ s, Integrable (g w w') m := fun w hw w' hw' =>
    (((hI _ ((hA w hw).inter (hA w' hw'))).sub ((hI _ (hA w hw)).const_mul p)).sub
      ((hI _ (hA w' hw')).const_mul p)).add (integrable_const _)
  have hgv : ∀ w ∈ s, ∀ w' ∈ s, ∫ ω, g w w' ω ∂m =
      P.real ((A w ∩ A w') ∩ C) - P.real C * (p * p) := by
    intro w hw w' hw'
    have i1 := hI _ ((hA w hw).inter (hA w' hw'))
    have i2 := (hI _ (hA w hw)).const_mul p
    have i3 := (hI _ (hA w' hw')).const_mul p
    have e1 : ∫ ω, g w w' ω ∂m = (∫ ω, I (A w ∩ A w') ω ∂m - ∫ ω, p * I (A w) ω ∂m
        - ∫ ω, p * I (A w') ω ∂m) + ∫ _ω, p * p ∂m := by
      have i12 : Integrable (fun ω => I (A w ∩ A w') ω - p * I (A w) ω) m := i1.sub i2
      have i123 : Integrable (fun ω => I (A w ∩ A w') ω - p * I (A w) ω - p * I (A w') ω) m :=
        i12.sub i3
      rw [← integral_sub i1 i2, ← integral_sub i12 i3,
        ← integral_add i123 (integrable_const _)]
    rw [e1, integral_const_mul, integral_const_mul, hIv _ ((hA w hw).inter (hA w' hw')),
      hIv _ (hA w hw), hIv _ (hA w' hw'), h1 w hw, h1 w' hw', hconst]
    ring
  let f : Ω → ℝ := fun ω => ∑ w ∈ s, (I (A w) ω - p)
  have hf2 : ∀ ω, f ω ^ 2 = ∑ w ∈ s, ∑ w' ∈ s, g w w' ω := by
    intro ω
    simp only [f, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
    have : I (A w ∩ A w') ω = I (A w) ω * I (A w') ω := by
      simp only [I, Set.indicator_apply, Set.mem_inter_iff]
      by_cases h : ω ∈ A w <;> by_cases h' : ω ∈ A w' <;> simp [h, h']
    simp only [g, this]
    ring
  have hfI : Integrable (fun ω => f ω ^ 2) m := by
    simp_rw [hf2]
    exact integrable_finset_sum _ fun w hw => integrable_finset_sum _ fun w' hw' => hgI w hw w' hw'
  have hint : ∫ ω, f ω ^ 2 ∂m ≤ P.real C * (s.card * p) := by
    simp_rw [hf2]
    rw [integral_finset_sum _ fun w hw => integrable_finset_sum _ fun w' hw' => hgI w hw w' hw']
    calc _ ≤ ∑ w ∈ s, P.real C * p := by
          refine Finset.sum_le_sum fun w hw => ?_
          rw [integral_finset_sum _ fun w' hw' => hgI w hw w' hw']
          rw [Finset.sum_eq_single_of_mem w hw]
          · rw [hgv w hw w hw, Set.inter_self, h1 w hw]
            have : 0 ≤ P.real C * (p * p) := by positivity
            linarith
          · intro w' hw' hne
            rw [hgv w hw w' hw', h2 w hw w' hw' hne.symm, sub_self]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  set k : ℝ := s.card * p with hk
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := m) (f := fun ω => f ω ^ 2)
    (Eventually.of_forall fun ω => sq_nonneg _) hfI (k ^ 2 / 4)
  rw [measureReal_restrict_apply' hC] at hmk
  set Gd := {ω | ∃ F : Finset W, F ⊆ s ∧ b ≤ F.card ∧ ∀ w ∈ F, ω ∈ A w} with hGd
  have hcov : C ⊆ (C ∩ Gd) ∪ ({ω | k ^ 2 / 4 ≤ f ω ^ 2} ∩ C) := by
    intro ω hω
    by_cases h : ω ∈ Gd
    · exact Or.inl ⟨hω, h⟩
    · refine Or.inr ⟨?_, hω⟩
      have hc : (s.filter (fun w => ω ∈ A w)).card < b := by
        by_contra hcon
        exact h ⟨s.filter (fun w => ω ∈ A w), Finset.filter_subset _ _, not_lt.1 hcon,
          fun w hw => (Finset.mem_filter.1 hw).2⟩
      have hc' : ((s.filter (fun w => ω ∈ A w)).card : ℝ) ≤ b := by exact_mod_cast hc.le
      have hfv : f ω = (s.filter (fun w => ω ∈ A w)).card - k := by
        simp only [f, I, Finset.sum_sub_distrib, Set.indicator_apply, Finset.sum_const,
          nsmul_eq_mul, hk]
        congr 1
        simp
      show k ^ 2 / 4 ≤ f ω ^ 2
      rw [hfv]
      nlinarith
  have hu := (measureReal_mono hcov (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have hk16 : 16 ≤ k := by linarith
  set z := P.real ({ω | k ^ 2 / 4 ≤ f ω ^ 2} ∩ C)
  have hz : 0 ≤ z := measureReal_nonneg
  have h3 : k ^ 2 / 4 * z ≤ P.real C * k := hmk.trans hint
  have h4 : k * z ≤ 4 * P.real C := by
    have : k * (k * z) ≤ k * (4 * P.real C) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  nlinarith

theorem tree_aux_select {Ω : Type*} (m0 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W U : Type*} [Finite W] [Countable U]
    (hm0 : m0 ≤ mΩ) (E : W → U → Set Ω)
    (hE : ∀ w u, MeasurableSet[m0] (E w u)) (A : U → Set Ω) (hA : ∀ u, MeasurableSet (A u)) (p : ℝ)
    (hp0 : 0 ≤ p)
    (h1 : ∀ C, MeasurableSet[m0] C → ∀ u, P.real (A u ∩ C) = P.real C * p)
    (h2 : ∀ C, MeasurableSet[m0] C → ∀ u u', u ≠ u' →
      P.real ((A u ∩ A u') ∩ C) = P.real C * (p * p))
    (hinj : ∀ ω w w' u, ω ∈ E w u → ω ∈ E w' u → w = w')
    {b b' : ℕ} (hb : 1 ≤ b) (hp : 16 * (b : ℝ) ≤ b' * p) :
    P {ω | ∃ F : Finset W, b' ≤ F.card ∧ ∀ w ∈ F, ∃ u, ω ∈ E w u} ≤
      2 * P {ω | ∃ F : Finset W, b ≤ F.card ∧ ∀ w ∈ F, ∃ u, ω ∈ E w u ∧ ω ∈ A u} := by
  classical
  have := Fintype.ofFinite W
  have := Encodable.ofCountable U
  let Q : Option U → W → Set Ω := fun o w => match o with
    | none => ⋂ u, (E w u)ᶜ
    | some u => E w u ∩ ⋂ u', ⋂ _ : Encodable.encode u' < Encodable.encode u, (E w u')ᶜ
  have hQm : ∀ o w, MeasurableSet[m0] (Q o w) := by
    intro o w
    rcases o with _ | u
    · exact MeasurableSet.iInter fun u => (hE w u).compl
    · exact (hE w u).inter (MeasurableSet.iInter fun u' => MeasurableSet.iInter fun _ =>
        (hE w u').compl)
  have hQcov : ∀ ω w, ∃ o, ω ∈ Q o w := by
    intro ω w
    by_cases h : ∃ u, ω ∈ E w u
    · let R : Set U := {u | ω ∈ E w u}
      have hwf := (measure (Encodable.encode : U → ℕ)).wf
      refine ⟨some (hwf.min R h), hwf.min_mem R h, ?_⟩
      simp only [Set.mem_iInter]
      intro u' hu' hcon
      exact hwf.not_lt_min R hcon hu'
    · refine ⟨none, ?_⟩
      simp only [Q, Set.mem_iInter]
      exact fun u hu => h ⟨u, hu⟩
  have hQdis : ∀ ω w o o', ω ∈ Q o w → ω ∈ Q o' w → o = o' := by
    intro ω w o o' h h'
    rcases o with _ | u <;> rcases o' with _ | u'
    · rfl
    · exact absurd h'.1 (Set.mem_iInter.1 h u')
    · exact absurd h.1 (Set.mem_iInter.1 h' u)
    · have a1 := h.2
      have a2 := h'.2
      simp only [Set.mem_iInter] at a1 a2
      rcases lt_trichotomy (Encodable.encode u) (Encodable.encode u') with hlt | heq | hlt
      · exact absurd h.1 (a2 u hlt)
      · rw [Encodable.encode_injective heq]
      · exact absurd h'.1 (a1 u' hlt)
  let At : (W → Option U) → Set Ω := fun σ => ⋂ w, Q (σ w) w
  have hAtm : ∀ σ, MeasurableSet[m0] (At σ) := fun σ => MeasurableSet.iInter fun w => hQm _ _
  have hAtcov : ∀ ω, ∃ σ, ω ∈ At σ := by
    intro ω
    choose σ hσ using hQcov ω
    exact ⟨σ, Set.mem_iInter.2 hσ⟩
  have hAtdis : ∀ σ σ', σ ≠ σ' → Disjoint (At σ) (At σ') := by
    intro σ σ' hne
    rw [Set.disjoint_left]
    intro ω h h'
    exact hne (funext fun w => hQdis ω w _ _ (Set.mem_iInter.1 h w) (Set.mem_iInter.1 h' w))
  set S := {ω | ∃ F : Finset W, b' ≤ F.card ∧ ∀ w ∈ F, ∃ u, ω ∈ E w u} with hS
  set T := {ω | ∃ F : Finset W, b ≤ F.card ∧ ∀ w ∈ F, ∃ u, ω ∈ E w u ∧ ω ∈ A u} with hT
  have hTm : MeasurableSet T := by
    have : T = ⋃ F : Finset W, ⋃ _ : b ≤ F.card, ⋂ w ∈ F, ⋃ u, E w u ∩ A u := by
      ext ω; simp [hT]
    rw [this]
    exact MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ =>
      Finset.measurableSet_biInter F fun w _ => MeasurableSet.iUnion fun u =>
        (hm0 _ (hE w u)).inter (hA u)
  have key : ∀ σ, P (S ∩ At σ) ≤ 2 * P (T ∩ At σ) := by
    intro σ
    rcases (S ∩ At σ).eq_empty_or_nonempty with he | ⟨ω0, ⟨F, hF, hF'⟩, hω0⟩
    · rw [he]; simp
    · let s : Finset W := Finset.univ.filter fun w => σ w ≠ none
      have hFs : F ⊆ s := by
        intro w hw
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hn => ?_⟩
        obtain ⟨u, hu⟩ := hF' w hw
        have := Set.mem_iInter.1 hω0 w
        rw [hn] at this
        exact Set.mem_iInter.1 this u hu
      let A' : W → Set Ω := fun w => match σ w with
        | none => ∅
        | some u => A u
      have hs : ∀ w ∈ s, ∃ u, σ w = some u ∧ A' w = A u := by
        intro w hw
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 hw).2
        exact ⟨u, hu, by simp only [A', hu]⟩
      have hσE : ∀ ω ∈ At σ, ∀ w u, σ w = some u → ω ∈ E w u := by
        intro ω hω w u hu
        have := Set.mem_iInter.1 hω w
        rw [hu] at this
        exact this.1
      have hch := tree_aux_cheb (P := P) s A' (At σ) (hm0 _ (hAtm σ))
        (by intro w hw; obtain ⟨u, _, e⟩ := hs w hw; rw [e]; exact hA u) p hp0
        (by intro w hw; obtain ⟨u, _, e⟩ := hs w hw; rw [e]; exact h1 _ (hAtm σ) u)
        (by
          intro w hw w' hw' hne
          obtain ⟨u, hu, e⟩ := hs w hw
          obtain ⟨u', hu', e'⟩ := hs w' hw'
          rw [e, e']
          refine h2 _ (hAtm σ) u u' ?_
          rintro rfl
          exact hne (hinj ω0 w w' u (hσE ω0 hω0 w u hu) (hσE ω0 hω0 w' u hu')))
        hb (hp.trans (by
          have : (b' : ℝ) ≤ s.card := by exact_mod_cast hF.trans (Finset.card_le_card hFs)
          exact mul_le_mul_of_nonneg_right this hp0))
      have hsub : At σ ∩ {ω | ∃ F : Finset W, F ⊆ s ∧ b ≤ F.card ∧ ∀ w ∈ F, ω ∈ A' w} ⊆
          T ∩ At σ := by
        rintro ω ⟨hω, F, hFs, hFb, hF⟩
        refine ⟨⟨F, hFb, fun w hw => ?_⟩, hω⟩
        obtain ⟨u, hu, e⟩ := hs w (hFs hw)
        exact ⟨u, hσE ω hω w u hu, e ▸ hF w hw⟩
      have h3 : P.real (At σ) ≤ 2 * P.real (T ∩ At σ) :=
        hch.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P _)) (by norm_num))
      have h4 : P (At σ) ≤ 2 * P (T ∩ At σ) := by
        rw [← ENNReal.toReal_le_toReal (measure_ne_top P _)
          (ENNReal.mul_ne_top (by norm_num) (measure_ne_top P _)), ENNReal.toReal_mul]
        exact h3
      exact (measure_mono Set.inter_subset_right).trans h4
  calc P S ≤ P (⋃ σ, S ∩ At σ) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨σ, hσ⟩ := hAtcov ω
        exact Set.mem_iUnion.2 ⟨σ, hω, hσ⟩
    _ ≤ ∑' σ, P (S ∩ At σ) := measure_iUnion_le _
    _ ≤ ∑' σ, 2 * P (T ∩ At σ) := ENNReal.tsum_le_tsum key
    _ = 2 * P (⋃ σ, T ∩ At σ) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion]
        · intro σ σ' hne
          exact (hAtdis σ σ' hne).mono Set.inter_subset_right Set.inter_subset_right
        · exact fun σ => hTm.inter (hm0 _ (hAtm σ))
    _ ≤ 2 * P T := by
        refine mul_le_mul_right (measure_mono ?_) _
        exact Set.iUnion_subset fun σ => Set.inter_subset_left

/-- Marks seen from the vertex `u`. -/
def tree_aux_sub (m : List ℕ → ℕ × Γ) (u : List ℕ) : List ℕ → ℕ × Γ := fun v => m (v ++ u)

/-- Forget the displacement of the root. -/
def tree_aux_er (m : List ℕ → ℕ × Γ) : List ℕ → ℕ × Γ :=
  fun v => ((m v).1, if v = [] then 1 else (m v).2)

omit [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ] in
theorem tree_aux_vert_append (m : List ℕ → ℕ × Γ) (u v : List ℕ) :
    isVertex m (v ++ u) ↔ isVertex m u ∧ isVertex (tree_aux_sub m u) v := by
  induction v with
  | nil => simp [isVertex]
  | cons i v ih =>
    simp only [List.cons_append, isVertex, ih, tree_aux_sub, and_assoc]

omit [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ] in
theorem tree_aux_pos_append (m : List ℕ → ℕ × Γ) (u v : List ℕ) :
    position m (v ++ u) = position m u * position (tree_aux_sub m u) v := by
  induction v with
  | nil => simp [position]
  | cons i v ih =>
    simp only [List.cons_append, position, ih, tree_aux_sub, mul_assoc]

omit [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ] in
theorem tree_aux_vert_er (m : List ℕ → ℕ × Γ) (v : List ℕ) :
    isVertex (tree_aux_er m) v ↔ isVertex m v := by
  induction v with
  | nil => simp [isVertex]
  | cons i v ih => simp only [isVertex, ih, tree_aux_er]

omit [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ] in
theorem tree_aux_pos_er (m : List ℕ → ℕ × Γ) (v : List ℕ) :
    position (tree_aux_er m) v = position m v := by
  induction v with
  | nil => simp [position]
  | cons i v ih => simp [position, ih, tree_aux_er]

omit [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ] in
theorem tree_aux_sub_er (m : List ℕ → ℕ × Γ) {u : List ℕ} (hu : u ≠ []) :
    tree_aux_sub (tree_aux_er m) u = tree_aux_sub m u := by
  funext v
  simp [tree_aux_sub, tree_aux_er, hu]

omit [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ] in
theorem tree_aux_sub_sub (m : List ℕ → ℕ × Γ) (u v : List ℕ) :
    tree_aux_sub (tree_aux_sub m u) v = tree_aux_sub m (v ++ u) := by
  funext x
  simp [tree_aux_sub, List.append_assoc]

/-- Coordinates of the subtree at `u`, without the displacement of `u`. -/
def tree_aux_fut (u : List ℕ) : Set (List ℕ × Bool) :=
  {i | ∃ v, i.1 = v ++ u ∧ (i.2 = true → v ≠ [])}

omit [Countable Γ] [MeasurableSingletonClass Γ] [MeasurableSpace Ω] in
theorem tree_aux_fut_meas (u : List ℕ) {A : Set (List ℕ → ℕ × Γ)} (hA : MeasurableSet A)
    (hinv : ∀ m, tree_aux_er m ∈ A ↔ m ∈ A) :
    MeasurableSet[tree_aux_FF marks (tree_aux_fut u)]
      {ω | tree_aux_sub (fun v => marks v ω) u ∈ A} := by
  letI : MeasurableSpace Ω := tree_aux_FF marks (tree_aux_fut u)
  have h : Measurable (fun ω => tree_aux_er (tree_aux_sub (fun v => marks v ω) u)) := by
    refine measurable_pi_iff.2 fun v => ?_
    refine Measurable.prodMk (tree_aux_FF_cnt ⟨v, rfl, by simp⟩) ?_
    by_cases hv : v = []
    · simp only [hv, if_true]; exact measurable_const
    · simp only [hv, if_false]
      exact tree_aux_FF_disp ⟨v, rfl, fun _ => hv⟩
  have h2 := h hA
  have e : {ω | tree_aux_sub (fun v => marks v ω) u ∈ A} =
      (fun ω => tree_aux_er (tree_aux_sub (fun v => marks v ω) u)) ⁻¹' A := by
    ext ω; exact (hinv _).symm
  rw [e]; exact h2

theorem tree_aux_past_fut {n : ℕ} {u : List ℕ} (hu : u.length = n) :
    Disjoint (tree_aux_past n) (tree_aux_fut u) := by
  rw [Set.disjoint_left]
  rintro ⟨w, b⟩ h1 ⟨v, h2, h3⟩
  simp only at h2 h3
  subst h2
  rcases h1 with ⟨hb, hl⟩ | ⟨hb, hl⟩
  · simp only [List.length_append] at hl; omega
  · have := List.length_pos_iff.2 (h3 hb)
    simp only [List.length_append] at hl; omega

theorem tree_aux_fut_fut {u u' : List ℕ} (hu : u.length = u'.length) (hne : u ≠ u') :
    Disjoint (tree_aux_fut u) (tree_aux_fut u') := by
  rw [Set.disjoint_left]
  rintro ⟨w, b⟩ ⟨v, h2, _⟩ ⟨v', h2', _⟩
  simp only at h2 h2'
  exact hne (List.append_inj' (h2.symm.trans h2') hu).2

theorem tree_aux_law (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (hind : iIndepFun marks P)
    (u : List ℕ) {A : Set (List ℕ → ℕ × Γ)} (hA : MeasurableSet A) :
    P {ω | tree_aux_sub (fun v => marks v ω) u ∈ A} = P {ω | (fun v => marks v ω) ∈ A} := by
  have hinj : Function.Injective (fun v : List ℕ => v ++ u) := fun a b h => List.append_cancel_right h
  have h1 := (hind.precomp hinj).map_fun_eq_infinitePi_map (fun v => hm (v ++ u))
  have h2 := hind.map_fun_eq_infinitePi_map hm
  simp only [hlaw] at h1 h2
  have m1 : Measurable (fun ω (v : List ℕ) => marks (v ++ u) ω) :=
    measurable_pi_iff.2 fun v => hm (v ++ u)
  have m2 : Measurable (fun ω (v : List ℕ) => marks v ω) := measurable_pi_iff.2 hm
  have e1 : P {ω | tree_aux_sub (fun v => marks v ω) u ∈ A} =
      P.map (fun ω (v : List ℕ) => marks (v ++ u) ω) A := (Measure.map_apply m1 hA).symm
  have e2 : P {ω | (fun v => marks v ω) ∈ A} =
      P.map (fun ω (v : List ℕ) => marks v ω) A := (Measure.map_apply m2 hA).symm
  rw [e1, e2, h1, h2]

/-- Marks whose tree contains a `b`-ary tree of depth `j`, by blocks of `N` generations with words in `B`. -/
def tree_aux_G (N b : ℕ) (B : Finset Γ) : ℕ → Set (List ℕ → ℕ × Γ)
  | 0 => Set.univ
  | j + 1 => {m | ∃ F : Finset B, b ≤ F.card ∧ ∀ w ∈ F, ∃ u : {u : List ℕ // u.length = N},
      (isVertex m u.1 ∧ position m u.1 = w.1) ∧ tree_aux_sub m u.1 ∈ tree_aux_G N b B j}

omit [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ] in
theorem tree_aux_G_er {N b : ℕ} {B : Finset Γ} (hN : 0 < N) (j : ℕ) (m : List ℕ → ℕ × Γ) :
    tree_aux_er m ∈ tree_aux_G N b B j ↔ m ∈ tree_aux_G N b B j := by
  cases j with
  | zero => simp [tree_aux_G]
  | succ j =>
    have h : ∀ u : {u : List ℕ // u.length = N}, tree_aux_sub (tree_aux_er m) u.1 = tree_aux_sub m u.1 :=
      fun u => tree_aux_sub_er m (List.ne_nil_of_length_pos (by rw [u.2]; exact hN))
    show (∃ F : Finset B, _ ∧ _) ↔ (∃ F : Finset B, _ ∧ _)
    simp only [h, tree_aux_vert_er, tree_aux_pos_er]

theorem tree_aux_vp_meas (u : List ℕ) (x : Γ) :
    MeasurableSet {m : List ℕ → ℕ × Γ | isVertex m u ∧ position m u = x} := by
  have hm : ∀ u : List ℕ, Measurable (fun m : List ℕ → ℕ × Γ => m u) := fun u => measurable_pi_apply u
  have h1 := tree_aux_FF_le hm _ _ (tree_aux_vert_meas (marks := fun u (m : List ℕ → ℕ × Γ) => m u) u le_rfl)
  have h2 := tree_aux_FF_le hm _ _ (tree_aux_pos_meas (marks := fun u (m : List ℕ → ℕ × Γ) => m u) u le_rfl
    (measurableSet_singleton x))
  exact h1.inter h2

omit [Group Γ] [MeasurableSingletonClass Γ] [Countable Γ] in
theorem tree_aux_sub_meas (u : List ℕ) :
    Measurable (fun m : List ℕ → ℕ × Γ => tree_aux_sub m u) :=
  measurable_pi_iff.2 fun v => measurable_pi_apply (v ++ u)

theorem tree_aux_G_meas {N b : ℕ} {B : Finset Γ} (j : ℕ) : MeasurableSet (tree_aux_G N b B j) := by
  induction j with
  | zero => exact MeasurableSet.univ
  | succ j ih =>
    have : tree_aux_G N b B (j + 1) = ⋃ F : Finset B, ⋃ _ : b ≤ F.card, ⋂ w ∈ F,
        ⋃ u : {u : List ℕ // u.length = N}, {m | isVertex m u.1 ∧ position m u.1 = w.1} ∩
          (fun m => tree_aux_sub m u.1) ⁻¹' tree_aux_G N b B j := by
      ext m
      simp only [tree_aux_G, Set.mem_iUnion, Set.mem_iInter, exists_prop]
      rfl
    rw [this]
    exact MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ =>
      Finset.measurableSet_biInter F fun w _ => MeasurableSet.iUnion fun u =>
        (tree_aux_vp_meas u.1 w.1).inter (tree_aux_sub_meas u.1 ih)

omit [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ] in
theorem tree_aux_G_anti {N b : ℕ} {B : Finset Γ} : Antitone (tree_aux_G N b B) := by
  refine antitone_nat_of_succ_le fun j => ?_
  induction j with
  | zero => exact Set.subset_univ _
  | succ j ih =>
    rintro m ⟨F, hF, h⟩
    refine ⟨F, hF, fun w hw => ?_⟩
    obtain ⟨u, hu, hu'⟩ := h w hw
    exact ⟨u, hu, ih hu'⟩

theorem tree_aux_G_prob (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (hind : iIndepFun marks P)
    {N b b' : ℕ} {B : Finset Γ} (hN : 0 < N) (hb : 1 ≤ b) (q : ℝ≥0∞)
    (hq : q = P {ω | ∃ F : Finset B, b' ≤ F.card ∧ ∀ w ∈ F, ∃ u : {u : List ℕ // u.length = N},
      ω ∈ {ω | isVertex (fun v => marks v ω) u.1 ∧ position (fun v => marks v ω) u.1 = w.1}})
    (hbq : 32 * (b : ℝ≥0∞) ≤ b' * q) (j : ℕ) :
    q ≤ 2 * P {ω | (fun v => marks v ω) ∈ tree_aux_G N b B j} := by
  have hq1 : q ≤ 1 := hq ▸ prob_le_one
  have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq1
  induction j with
  | zero =>
    have : {ω | (fun v => marks v ω) ∈ tree_aux_G N b B 0} = Set.univ := by
      ext ω; simp [tree_aux_G]
    rw [this, measure_univ, mul_one]
    exact hq1.trans (by norm_num)
  | succ j ih =>
    let A : {u : List ℕ // u.length = N} → Set Ω :=
      fun u => {ω | tree_aux_sub (fun v => marks v ω) u.1 ∈ tree_aux_G N b B j}
    have hAm : ∀ u, MeasurableSet[tree_aux_FF marks (tree_aux_fut u.1)] (A u) := fun u =>
      tree_aux_fut_meas u.1 (tree_aux_G_meas j) (tree_aux_G_er hN j)
    have hAp : ∀ u, P (A u) = P {ω | (fun v => marks v ω) ∈ tree_aux_G N b B j} := fun u =>
      tree_aux_law hm hlaw hind u.1 (tree_aux_G_meas j)
    set p := P {ω | (fun v => marks v ω) ∈ tree_aux_G N b B j} with hp
    have hpt : p ≠ ⊤ := measure_ne_top P _
    have hind1 : ∀ C, MeasurableSet[tree_aux_FF marks (tree_aux_past N)] C → ∀ u,
        P (A u ∩ C) = p * P C := by
      intro C hC u
      rw [tree_aux_indep hm hlaw hind (tree_aux_past_fut u.2).symm (hAm u) hC, hAp]
    have hle : ∀ (I J : Set (List ℕ × Bool)), I ⊆ J → tree_aux_FF marks I ≤ tree_aux_FF marks J :=
      fun I J h => biSup_mono h
    have hsel := tree_aux_select (P := P) (W := B) (tree_aux_FF marks (tree_aux_past N))
      (tree_aux_FF_le hm _)
      (fun (w : B) (u : {u : List ℕ // u.length = N}) =>
        {ω | isVertex (fun v => marks v ω) u.1 ∧ position (fun v => marks v ω) u.1 = w.1})
      (fun w u => (tree_aux_vert_meas u.1 u.2.le).inter
        (tree_aux_pos_meas u.1 u.2.le (measurableSet_singleton w.1)))
      A (fun u => tree_aux_FF_le hm _ _ (hAm u)) p.toReal ENNReal.toReal_nonneg
      (by
        intro C hC u
        rw [measureReal_def, measureReal_def, hind1 C hC u, ENNReal.toReal_mul, mul_comm])
      (by
        intro C hC u u' hne
        have hd : Disjoint (tree_aux_fut u.1) (tree_aux_fut u'.1 ∪ tree_aux_past N) :=
          Set.disjoint_union_right.2 ⟨tree_aux_fut_fut (u.2.trans u'.2.symm)
            (fun h => hne (Subtype.ext h)), (tree_aux_past_fut u.2).symm⟩
        have hm2 : MeasurableSet[tree_aux_FF marks (tree_aux_fut u'.1 ∪ tree_aux_past N)] (A u' ∩ C) :=
          MeasurableSet.inter (hle _ _ Set.subset_union_left _ (hAm u'))
            (hle _ _ Set.subset_union_right _ hC)
        rw [Set.inter_assoc, measureReal_def, measureReal_def,
          tree_aux_indep hm hlaw hind hd (hAm u) hm2, hind1 C hC u', hAp, ENNReal.toReal_mul,
          ENNReal.toReal_mul]
        ring)
      (by
        rintro ω w w' u ⟨_, h1⟩ ⟨_, h2⟩
        exact Subtype.ext (h1.symm.trans h2))
      (b := b) (b' := b') hb
      (by
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hqt) hbq
        have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hpt) ih
        simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at h1 h2
        have h3 : (b' : ℝ) * q.toReal ≤ b' * (2 * p.toReal) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        linarith)
    rw [hq]
    exact hsel

omit [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ] [Group Γ] in
theorem tree_aux_gen_finite (m : List ℕ → ℕ × Γ) (n : ℕ) :
    {u : List ℕ | u.length = n ∧ isVertex m u}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton []).subset ?_
    rintro u ⟨hu, _⟩
    exact List.length_eq_zero_iff.1 hu
  | succ n ih =>
    refine (ih.biUnion (t := fun u => (fun i => i :: u) '' Set.Iio (m u).1)
      (fun u _ => (Set.finite_Iio _).image _)).subset ?_
    rintro u ⟨hu, hv⟩
    match u, hu, hv with
    | i :: u, hu, hv =>
      exact Set.mem_biUnion (show u ∈ {u : List ℕ | u.length = n ∧ isVertex m u} from
        ⟨by simpa using hu, hv.1⟩) ⟨i, hv.2, rfl⟩

omit [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ] in
theorem tree_aux_konig {N b : ℕ} {B : Finset Γ} (m : List ℕ → ℕ × Γ)
    (h : ∀ j, m ∈ tree_aux_G N b B j) :
    ∃ F : Finset B, b ≤ F.card ∧ ∀ w ∈ F, ∃ u : List ℕ,
      (isVertex m u ∧ position m u = w.1) ∧ ∀ j, tree_aux_sub m u ∈ tree_aux_G N b B j := by
  classical
  let F : Finset B := Finset.univ.filter fun w => ∃ u : List ℕ,
      (isVertex m u ∧ position m u = w.1) ∧ ∀ j, tree_aux_sub m u ∈ tree_aux_G N b B j
  have h1 : ∀ w : B, ∀ᶠ J in atTop, w ∉ F → ∀ u ∈ {u : List ℕ | u.length = N ∧ isVertex m u},
      position m u = w.1 → tree_aux_sub m u ∉ tree_aux_G N b B J := by
    intro w
    by_cases hw : w ∈ F
    · exact Eventually.of_forall fun J h => absurd hw h
    · have : ∀ u ∈ {u : List ℕ | u.length = N ∧ isVertex m u}, ∀ᶠ J in atTop,
          (position m u = w.1 → tree_aux_sub m u ∉ tree_aux_G N b B J) := by
        intro u hu
        by_cases hp : position m u = w.1
        · have : ∃ j, tree_aux_sub m u ∉ tree_aux_G N b B j := by
            by_contra hcon
            push_neg at hcon
            exact hw (Finset.mem_filter.2 ⟨Finset.mem_univ _, u, ⟨hu.2, hp⟩, hcon⟩)
          obtain ⟨j, hj⟩ := this
          filter_upwards [eventually_ge_atTop j] with J hJ _ hcon
          exact hj (tree_aux_G_anti hJ hcon)
        · exact Eventually.of_forall fun J h => absurd h hp
      have h2 := (eventually_all_finite (tree_aux_gen_finite m N)).2 this
      filter_upwards [h2] with J hJ _ using hJ
  obtain ⟨J, hJ⟩ := (eventually_all.2 h1).exists
  obtain ⟨F', hF', h'⟩ := h (J + 1)
  refine ⟨F, hF'.trans (Finset.card_le_card fun w hw => ?_), fun w hw => (Finset.mem_filter.1 hw).2⟩
  by_contra hcon
  obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := h' w hw
  exact hJ w hcon u.1 ⟨u.2, hu1⟩ hu2 hu3

omit [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ] in
theorem tree_aux_extract {N b : ℕ} {B : Finset Γ} (m : List ℕ → ℕ × Γ) (u₀ : List ℕ)
    (hu₀ : isVertex m u₀) (h : ∀ j, tree_aux_sub m u₀ ∈ tree_aux_G N b B j) :
    ∃ (x₀ : Γ) (e : List (Fin b) → Fin b → Γ), (∀ s, Function.Injective (e s)) ∧
      (∀ s i, e s i ∈ B) ∧ ∀ s, x₀ * treeWord e s ∈ visited m := by
  let T := {u : List ℕ // isVertex m u ∧ ∀ j, tree_aux_sub m u ∈ tree_aux_G N b B j}
  have hstep : ∀ t : T, ∃ (nx : Fin b → T) (wd : Fin b → Γ), Function.Injective wd ∧
      (∀ i, wd i ∈ B) ∧ ∀ i, position m (nx i).1 = position m t.1 * wd i := by
    rintro ⟨u, hu, hG⟩
    obtain ⟨F, hF, hF'⟩ := tree_aux_konig _ hG
    have hc : Fintype.card (Fin b) ≤ Fintype.card F := by simpa using hF
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
    choose v hv using fun i : Fin b => hF' (f i).1 (f i).2
    refine ⟨fun i => ⟨v i ++ u, (tree_aux_vert_append m u (v i)).2 ⟨hu, (hv i).1.1⟩, fun j => ?_⟩,
      fun i => (f i).1.1, ?_, fun i => (f i).1.2, fun i => ?_⟩
    · rw [← tree_aux_sub_sub]; exact (hv i).2 j
    · intro i i' hii
      exact f.injective (Subtype.ext (Subtype.ext hii))
    · rw [tree_aux_pos_append, (hv i).1.2]
  choose nx wd h1 h2 h3 using hstep
  let ad : List (Fin b) → T := fun s => s.foldr (fun i t => nx t i) ⟨u₀, hu₀, h⟩
  refine ⟨position m u₀, fun s => wd (ad s), fun s => h1 _, fun s i => h2 _ i, fun s => ?_⟩
  have : position m u₀ * treeWord (fun s => wd (ad s)) s = position m (ad s).1 := by
    induction s with
    | nil => simp [treeWord, ad]
    | cons i s ih =>
      rw [treeWord, ← mul_assoc, ih]
      exact (h3 (ad s) i).symm
  rw [this]
  exact ⟨(ad s).1, (ad s).2.1, rfl⟩

/-- Zero-one law: if the event has positive probability, some vertex starts a tree almost surely. -/
theorem tree_aux_zero_one (hν0 : ν 0 = 0) (hν1 : ν 1 ≠ 1) (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (hind : iIndepFun marks P)
    {N b : ℕ} {B : Finset Γ} (hN : 0 < N)
    (hpos : P {ω | ∀ j, (fun v => marks v ω) ∈ tree_aux_G N b B j} ≠ 0) :
    ∀ᵐ ω ∂P, ∃ u, isVertex (fun v => marks v ω) u ∧
      ∀ j, tree_aux_sub (fun v => marks v ω) u ∈ tree_aux_G N b B j := by
  let K : Set (List ℕ → ℕ × Γ) :=
    {m | ¬ ∃ u, isVertex m u ∧ ∀ j, tree_aux_sub m u ∈ tree_aux_G N b B j}
  have hvm : ∀ u : List ℕ, MeasurableSet {m : List ℕ → ℕ × Γ | isVertex m u} := fun u =>
    tree_aux_FF_le (fun u => measurable_pi_apply u) _ _
      (tree_aux_vert_meas (marks := fun u (m : List ℕ → ℕ × Γ) => m u) u le_rfl)
  have hK : MeasurableSet K := by
    have : Kᶜ = ⋃ u, {m | isVertex m u} ∩ ⋂ j, (fun m => tree_aux_sub m u) ⁻¹' tree_aux_G N b B j := by
      ext m; simp [K]
    rw [← MeasurableSet.compl_iff, this]
    exact MeasurableSet.iUnion fun u => (hvm u).inter (MeasurableSet.iInter fun j =>
      tree_aux_sub_meas u (tree_aux_G_meas j))
  have hKer : ∀ m, tree_aux_er m ∈ K ↔ m ∈ K := by
    intro m
    refine not_congr (exists_congr fun u => and_congr (tree_aux_vert_er m u) (forall_congr' fun j => ?_))
    by_cases hu : u = []
    · subst hu
      have e : ∀ m : List ℕ → ℕ × Γ, tree_aux_sub m [] = m := by
        intro m; funext v; simp [tree_aux_sub]
      rw [e, e, tree_aux_G_er hN]
    · rw [tree_aux_sub_er m hu]
  have hKs : ∀ m ∈ K, ∀ i < (m []).1, tree_aux_sub m [i] ∈ K := by
    rintro m hmK i hi ⟨v, hv, hv'⟩
    refine hmK ⟨v ++ [i], (tree_aux_vert_append m [i] v).2 ⟨⟨trivial, hi⟩, hv⟩, fun j => ?_⟩
    rw [← tree_aux_sub_sub]; exact hv' j
  let S : ℕ → Set Ω := fun i => {ω | tree_aux_sub (fun v => marks v ω) [i] ∈ K}
  have hSm : ∀ i, MeasurableSet[tree_aux_FF marks (tree_aux_fut [i])] (S i) := fun i =>
    tree_aux_fut_meas [i] hK hKer
  set θ := P {ω | (fun v => marks v ω) ∈ K} with hθ
  have hSp : ∀ i, P (S i) = θ := fun i => tree_aux_law hm hlaw hind [i] hK
  have hroot : ∀ A : Set ℕ, MeasurableSet[tree_aux_FF marks {(([] : List ℕ), false)}]
      {ω | (marks [] ω).1 ∈ A} := fun A =>
    tree_aux_FF_cnt (Set.mem_singleton _) (Set.to_countable A).measurableSet
  have hd : ∀ i, (([] : List ℕ), false) ∉ tree_aux_fut [i] := by
    rintro i ⟨v, hv, _⟩
    simp at hv
  have hle : ∀ (I J : Set (List ℕ × Bool)), I ⊆ J → tree_aux_FF marks I ≤ tree_aux_FF marks J :=
      fun I J h => biSup_mono h
  have hb1 : θ ≤ ν.toMeasure {0} + ν.toMeasure {1} * θ + ν.toMeasure (Set.Ioi 1) * (θ * θ) := by
    have hsub : {ω | (fun v => marks v ω) ∈ K} ⊆ ({ω | (marks [] ω).1 ∈ ({0} : Set ℕ)} ∪
        ({ω | (marks [] ω).1 ∈ ({1} : Set ℕ)} ∩ S 0)) ∪
        ({ω | (marks [] ω).1 ∈ Set.Ioi 1} ∩ (S 0 ∩ S 1)) := by
      intro ω hω
      have h1 := hKs _ hω
      rcases Nat.lt_trichotomy (marks [] ω).1 1 with h | h | h
      · exact Or.inl (Or.inl (by simp; omega))
      · exact Or.inl (Or.inr ⟨h, h1 0 (by simp [h])⟩)
      · exact Or.inr ⟨h, h1 0 (by omega), h1 1 h⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_))
    · rw [tree_aux_cnt_prob hm hlaw]
    · rw [tree_aux_indep hm hlaw hind (Set.disjoint_singleton_left.2 (hd 0)) (hroot _) (hSm 0),
        tree_aux_cnt_prob hm hlaw, hSp]
    · have h01 : Disjoint (tree_aux_fut [0]) (tree_aux_fut [1]) := tree_aux_fut_fut rfl (by simp)
      have hu : MeasurableSet[tree_aux_FF marks (tree_aux_fut [0] ∪ tree_aux_fut [1])] (S 0 ∩ S 1) :=
        MeasurableSet.inter (hle _ _ Set.subset_union_left _ (hSm 0))
          (hle _ _ Set.subset_union_right _ (hSm 1))
      rw [tree_aux_indep hm hlaw hind (Set.disjoint_singleton_left.2
          (by rintro (h | h); exacts [hd 0 h, hd 1 h])) (hroot _) hu,
        tree_aux_cnt_prob hm hlaw, tree_aux_indep hm hlaw hind h01 (hSm 0) (hSm 1), hSp, hSp]
  have hθ1 : θ < 1 := by
    by_contra hcon
    have h1 : θ = 1 := le_antisymm prob_le_one (not_lt.1 hcon)
    have hKm : MeasurableSet {ω | (fun v => marks v ω) ∈ K} := (measurable_pi_iff.2 hm) hK
    have h2 := (prob_compl_eq_zero_iff hKm).2 h1
    refine hpos (measure_mono_null ?_ h2)
    intro ω hω hcon'
    refine hcon' ⟨[], trivial, fun j => ?_⟩
    have e : tree_aux_sub (fun v => marks v ω) [] = fun v => marks v ω := by
      funext v; simp [tree_aux_sub]
    rw [e]; exact hω j
  have hs0 : ν.toMeasure {0} = 0 := by
    rw [ν.toMeasure_apply_singleton _ (measurableSet_singleton _), hν0]
  have hs1 : ν.toMeasure {1} = ν 1 := ν.toMeasure_apply_singleton _ (measurableSet_singleton _)
  have hs2 : ν 1 + ν.toMeasure (Set.Ioi 1) ≤ 1 := by
    rw [← hs1, ← measure_union (by simp) measurableSet_Ioi]
    exact prob_le_one
  have hθ0 : θ = 0 := by
    rw [hs0, hs1, zero_add] at hb1
    have t1 : ν 1 ≠ ⊤ := ν.apply_ne_top 1
    have t2 : ν.toMeasure (Set.Ioi 1) ≠ ⊤ := measure_ne_top _ _
    have t3 : θ ≠ ⊤ := measure_ne_top P _
    have r1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top t1 t3,
      ENNReal.mul_ne_top t2 (ENNReal.mul_ne_top t3 t3)⟩) hb1
    have r2 := ENNReal.toReal_mono ENNReal.one_ne_top hs2
    have r3 : θ.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal t3 ENNReal.one_ne_top).2 hθ1
    have r4 : (ν 1).toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal t1 ENNReal.one_ne_top).2 (lt_of_le_of_ne (ν.coe_le_one 1) hν1)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top t1 t3)
      (ENNReal.mul_ne_top t2 (ENNReal.mul_ne_top t3 t3))] at r1
    rw [ENNReal.toReal_add t1 t2] at r2
    simp only [ENNReal.toReal_mul, ENNReal.toReal_one] at r1 r2
    have r5 : 0 ≤ θ.toReal := ENNReal.toReal_nonneg
    have r6 : θ.toReal = 0 := by
      by_contra hne
      have r7 : 0 < θ.toReal := lt_of_le_of_ne r5 (Ne.symm hne)
      have r8 : θ.toReal * 1 ≤ θ.toReal * ((ν 1).toReal + (ν.toMeasure (Set.Ioi 1)).toReal * θ.toReal) := by
        linarith
      have r9 := le_of_mul_le_mul_left r8 r7
      nlinarith
    exact (ENNReal.toReal_eq_zero_iff _).1 r6 |>.resolve_right t3
  rw [ae_iff]
  exact hθ0

omit [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ] in
theorem tree_aux_walk_left (μ : PMF Γ) (n : ℕ) :
    walkLaw μ (n + 1) = μ.bind (fun s => (walkLaw μ n).map (fun z => s * z)) := by
  induction n with
  | zero =>
    simp only [walkLaw, PMF.pure_bind, PMF.pure_map, mul_one, one_mul, PMF.bind_pure]
    exact PMF.map_id μ
  | succ n ih =>
    have h1 : walkLaw μ (n + 1 + 1) =
      (walkLaw μ (n + 1)).bind (fun x => μ.map (fun y => x * y)) := rfl
    have h2 : walkLaw μ (n + 1) = (walkLaw μ n).bind (fun x => μ.map (fun y => x * y)) := rfl
    rw [h1]
    conv_lhs => rw [ih]
    rw [PMF.bind_bind, h2]
    refine congrArg _ (funext fun s => ?_)
    rw [PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun z => ?_)
    rw [PMF.map_comp]
    simp only [Function.comp_def, mul_assoc]

omit [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ] in
theorem tree_aux_walk_left_apply (μ : PMF Γ) (n : ℕ) (x : Γ) :
    walkLaw μ (n + 1) x = ∑' s, μ s * walkLaw μ n (s⁻¹ * x) := by
  classical
  rw [tree_aux_walk_left, PMF.bind_apply]
  refine tsum_congr fun s => ?_
  rw [PMF.map_apply, tsum_eq_single (s⁻¹ * x)]
  · simp
  · intro z hz
    rw [if_neg]
    rintro rfl
    exact hz (by simp)

/-- Some vertex of generation `n` sits at `x`. -/
def tree_aux_V (n : ℕ) (x : Γ) : Set (List ℕ → ℕ × Γ) :=
  {m | ∃ u : {u : List ℕ // u.length = n}, isVertex m u.1 ∧ position m u.1 = x}

/-- The same, seen from the parent of the root. -/
def tree_aux_H (n : ℕ) (x : Γ) : Set (List ℕ → ℕ × Γ) :=
  {m | m ∈ tree_aux_V n ((m []).2⁻¹ * x)}

theorem tree_aux_V_meas (n : ℕ) (x : Γ) : MeasurableSet (tree_aux_V n x) := by
  have : tree_aux_V n x = ⋃ u : {u : List ℕ // u.length = n},
      {m | isVertex m u.1 ∧ position m u.1 = x} := by
    ext m; simp [tree_aux_V]
  rw [this]
  exact MeasurableSet.iUnion fun u => tree_aux_vp_meas u.1 x

omit [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ] in
theorem tree_aux_V_er (n : ℕ) (x : Γ) (m : List ℕ → ℕ × Γ) :
    tree_aux_er m ∈ tree_aux_V n x ↔ m ∈ tree_aux_V n x := by
  show (∃ u : {u : List ℕ // u.length = n}, _ ∧ _) ↔ (∃ u : {u : List ℕ // u.length = n}, _ ∧ _)
  simp only [tree_aux_vert_er, tree_aux_pos_er]

theorem tree_aux_H_meas (n : ℕ) (x : Γ) : MeasurableSet (tree_aux_H n x) := by
  have : tree_aux_H n x = ⋃ s : Γ, {m | (m []).2 = s} ∩ tree_aux_V n (s⁻¹ * x) := by
    ext m
    simp only [tree_aux_H, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h; exact ⟨_, rfl, h⟩
    · rintro ⟨s, rfl, h⟩; exact h
  rw [this]
  exact MeasurableSet.iUnion fun s =>
    ((measurable_pi_apply ([] : List ℕ)).snd (measurableSet_singleton s)).inter (tree_aux_V_meas n _)

theorem tree_aux_H_prob (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (hind : iIndepFun marks P)
    (n : ℕ) (x : Γ) :
    P {ω | (fun v => marks v ω) ∈ tree_aux_H n x} =
      ∑' s, μ s * P {ω | (fun v => marks v ω) ∈ tree_aux_V n (s⁻¹ * x)} := by
  have e0 : ∀ ω, tree_aux_sub (fun v => marks v ω) [] = fun v => marks v ω := by
    intro ω; funext v; simp [tree_aux_sub]
  have hV : ∀ y, MeasurableSet[tree_aux_FF marks (tree_aux_fut [])]
      {ω | (fun v => marks v ω) ∈ tree_aux_V n y} := by
    intro y
    have := tree_aux_fut_meas (marks := marks) [] (tree_aux_V_meas n y) (tree_aux_V_er n y)
    simpa only [e0] using this
  have hs : ∀ s, MeasurableSet[tree_aux_FF marks {(([] : List ℕ), true)}] {ω | (marks [] ω).2 = s} :=
    fun s => tree_aux_FF_disp (Set.mem_singleton _) (measurableSet_singleton s)
  have e : {ω | (fun v => marks v ω) ∈ tree_aux_H n x} =
      ⋃ s : Γ, {ω | (marks [] ω).2 = s} ∩ {ω | (fun v => marks v ω) ∈ tree_aux_V n (s⁻¹ * x)} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h; exact ⟨_, rfl, h⟩
    · rintro ⟨s, hs, h⟩
      have hs' : (marks [] ω).2 = s := hs
      subst hs'; exact h
  rw [e, measure_iUnion]
  · refine tsum_congr fun s => ?_
    rw [tree_aux_indep hm hlaw hind _ (hs s) (hV _), tree_aux_disp_prob hm hlaw]
    rw [Set.disjoint_singleton_left]
    rintro ⟨v, hv, hv'⟩
    exact hv' rfl (by simpa using hv.symm)
  · intro s s' hne
    refine Disjoint.mono Set.inter_subset_left Set.inter_subset_left ?_
    rw [Set.disjoint_left]
    intro ω h h'
    exact hne (Eq.trans (Eq.symm h) h')
  · exact fun s => (tree_aux_FF_le hm _ _ (hs s)).inter (tree_aux_FF_le hm _ _ (hV _))

theorem tree_aux_union (E : ℕ → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (t t₀ : ℝ≥0∞) (ht : t₀ ≤ t)
    (hP : ∀ i, P (E i) = t)
    (hi : ∀ k, P ({ω | ∃ i < k, ω ∈ E i} ∩ E k) = P {ω | ∃ i < k, ω ∈ E i} * P (E k)) (k : ℕ) :
    (k : ℝ≥0∞) * t₀ ≤ P {ω | ∃ i < k, ω ∈ E i} * (1 + k * t₀) := by
  have ht1 : t ≤ 1 := hP 0 ▸ prob_le_one
  have htt : t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ht1
  have ht0 : t₀ ≠ ⊤ := ne_top_of_le_ne_top htt ht
  have hx : t₀.toReal ≤ t.toReal := ENNReal.toReal_mono htt ht
  have hy : t.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ht1
  have hx0 : 0 ≤ t₀.toReal := ENNReal.toReal_nonneg
  have key : ∀ k : ℕ, (k : ℝ) * t₀.toReal ≤ P.real {ω | ∃ i < k, ω ∈ E i} * (1 + k * t₀.toReal) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : {ω | ∃ i < k + 1, ω ∈ E i} = {ω | ∃ i < k, ω ∈ E i} ∪ E k := by
        ext ω
        constructor
        · rintro ⟨i, hi, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
          · exact Or.inl ⟨i, h1, h⟩
          · exact Or.inr (h1 ▸ h)
        · rintro (⟨i, hi, h⟩ | h)
          · exact ⟨i, by omega, h⟩
          · exact ⟨k, by omega, h⟩
      have h1 := measureReal_union_add_inter (μ := P) (s := {ω | ∃ i < k, ω ∈ E i}) (hE k)
      have h2 : P.real ({ω | ∃ i < k, ω ∈ E i} ∩ E k) =
          P.real {ω | ∃ i < k, ω ∈ E i} * t.toReal := by
        rw [measureReal_def, hi k, hP, ENNReal.toReal_mul, measureReal_def]
      have h3 : P.real (E k) = t.toReal := by rw [measureReal_def, hP]
      rw [← e, h2, h3] at h1
      have ha1 : P.real {ω | ∃ i < k, ω ∈ E i} ≤ 1 := measureReal_le_one
      have ha0 : 0 ≤ P.real {ω | ∃ i < k, ω ∈ E i} := measureReal_nonneg
      set a := P.real {ω | ∃ i < k, ω ∈ E i}
      set a' := P.real {ω | ∃ i < k + 1, ω ∈ E i}
      set x := t₀.toReal
      set y := t.toReal
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h4 : a * (1 - x) + x ≤ a' := by nlinarith
      have h5 : ((k : ℝ) + 1) * x ≤ (a * (1 - x) + x) * (1 + k * x) := by
        have := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - x by linarith)
        nlinarith
      have h6 : 0 ≤ a * (1 - x) + x := by
        have := mul_nonneg ha0 (show 0 ≤ 1 - x by linarith)
        linarith
      push_cast
      calc ((k : ℝ) + 1) * x ≤ (a * (1 - x) + x) * (1 + k * x) := h5
        _ ≤ (a * (1 - x) + x) * (1 + (k + 1) * x) :=
            mul_le_mul_of_nonneg_left (by nlinarith) h6
        _ ≤ a' * (1 + (k + 1) * x) := mul_le_mul_of_nonneg_right h4 (by positivity)
  have hk1 : (k : ℝ≥0∞) * t₀ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ht0
  have hk2 : (1 : ℝ≥0∞) + k * t₀ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hk1⟩
  rw [← ENNReal.toReal_le_toReal hk1 (ENNReal.mul_ne_top (measure_ne_top P _) hk2),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top hk1,
    ENNReal.toReal_mul, ENNReal.toReal_one, ENNReal.toReal_natCast]
  exact key k

theorem tree_aux_step (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (hind : iIndepFun marks P)
    (n Q : ℕ) (x : Γ) (t₀ : ℝ≥0∞) (ht : t₀ ≤ P {ω | (fun v => marks v ω) ∈ tree_aux_H n x}) :
    lamQ ν Q * t₀ ≤ P {ω | (fun v => marks v ω) ∈ tree_aux_V (n + 1) x} * (1 + Q * t₀) := by
  let E : ℕ → Set Ω := fun i => {ω | tree_aux_sub (fun v => marks v ω) [i] ∈ tree_aux_H n x}
  let J : ℕ → Set (List ℕ × Bool) := fun i => {p | ∃ v, p.1 = v ++ [i]}
  let J' : ℕ → Set (List ℕ × Bool) := fun k => {p | ∃ i < k, ∃ v, p.1 = v ++ [i]}
  have hle : ∀ (I J : Set (List ℕ × Bool)), I ⊆ J → tree_aux_FF marks I ≤ tree_aux_FF marks J :=
      fun I J h => biSup_mono h
  have hEJ : ∀ i, MeasurableSet[tree_aux_FF marks (J i)] (E i) := by
    intro i
    letI : MeasurableSpace Ω := tree_aux_FF marks (J i)
    have h : Measurable (fun ω => tree_aux_sub (fun v => marks v ω) [i]) := by
      refine measurable_pi_iff.2 fun v => ?_
      exact Measurable.prodMk (tree_aux_FF_cnt ⟨v, rfl⟩) (tree_aux_FF_disp ⟨v, rfl⟩)
    exact h (tree_aux_H_meas n x)
  have hUJ : ∀ k, MeasurableSet[tree_aux_FF marks (J' k)] {ω | ∃ i < k, ω ∈ E i} := by
    intro k
    have : {ω | ∃ i < k, ω ∈ E i} = ⋃ i, ⋃ _ : i < k, E i := by ext ω; simp
    rw [this]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi =>
      hle (J i) (J' k) (fun p hp => ⟨i, hi, hp⟩) _ (hEJ i)
  have hEm : ∀ i, MeasurableSet (E i) := fun i => tree_aux_FF_le hm _ _ (hEJ i)
  have hun := tree_aux_union (P := P) E hEm _ t₀ ht
    (fun i => tree_aux_law hm hlaw hind [i] (tree_aux_H_meas n x))
    (fun k => tree_aux_indep hm hlaw hind (by
      rw [Set.disjoint_left]
      rintro ⟨w, c⟩ ⟨i, hi, v, h1⟩ ⟨v', h2⟩
      have := (List.append_inj' (h1.symm.trans h2) rfl).2
      simp at this
      omega) (hUJ k) (hEJ k))
  let a : ℕ → ℝ≥0∞ := fun k => P {ω | ∃ i < k, ω ∈ E i}
  have hamono : ∀ k l, k ≤ l → a k ≤ a l := fun k l h =>
    measure_mono fun ω ⟨i, hi, h'⟩ => ⟨i, by omega, h'⟩
  have ha : ∀ k : ℕ, ((min k Q : ℕ) : ℝ≥0∞) * t₀ ≤ a k * (1 + Q * t₀) := by
    intro k
    refine (hun (min k Q)).trans (mul_le_mul' (hamono _ _ (min_le_left _ _)) ?_)
    refine add_le_add le_rfl (mul_le_mul' ?_ le_rfl)
    exact_mod_cast min_le_right k Q
  have hroot : ∀ k : ℕ, MeasurableSet[tree_aux_FF marks {(([] : List ℕ), false)}]
      {ω | (marks [] ω).1 ∈ ({k} : Set ℕ)} := fun k =>
    tree_aux_FF_cnt (Set.mem_singleton _) (measurableSet_singleton k)
  have hV : ∑' k, ν k * a k ≤ P {ω | (fun v => marks v ω) ∈ tree_aux_V (n + 1) x} := by
    calc ∑' k, ν k * a k
        = ∑' k : ℕ, P ({ω | (marks [] ω).1 ∈ ({k} : Set ℕ)} ∩ {ω | ∃ i < k, ω ∈ E i}) := by
          refine tsum_congr fun k => ?_
          rw [tree_aux_indep hm hlaw hind _ (hroot k) (hUJ k), tree_aux_cnt_prob hm hlaw,
            ν.toMeasure_apply_singleton _ (measurableSet_singleton k)]
          rw [Set.disjoint_singleton_left]
          rintro ⟨i, hi, v, hv⟩
          simp at hv
      _ = P (⋃ k : ℕ, {ω | (marks [] ω).1 ∈ ({k} : Set ℕ)} ∩ {ω | ∃ i < k, ω ∈ E i}) := by
          rw [measure_iUnion]
          · intro k l hne
            refine Disjoint.mono Set.inter_subset_left Set.inter_subset_left ?_
            rw [Set.disjoint_left]
            intro ω h h'
            exact hne (Eq.trans (Eq.symm h) h')
          · exact fun k => (tree_aux_FF_le hm _ _ (hroot k)).inter (tree_aux_FF_le hm _ _ (hUJ k))
      _ ≤ _ := by
          refine measure_mono (Set.iUnion_subset fun k => ?_)
          rintro ω ⟨hk, i, hi, ⟨u, hu⟩, hv, hp⟩
          have hk' : (marks [] ω).1 = k := hk
          refine ⟨⟨u ++ [i], by simp [hu]⟩, (tree_aux_vert_append _ [i] u).2
            ⟨⟨trivial, by rw [hk']; exact hi⟩, hv⟩, ?_⟩
          rw [tree_aux_pos_append, hp]
          simp [position, tree_aux_sub]
  calc lamQ ν Q * t₀ = ∑' k : ℕ, ν k * (((min k Q : ℕ) : ℝ≥0∞) * t₀) := by
        rw [lamQ, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun k => by ring
    _ ≤ ∑' k : ℕ, (ν k * a k) * (1 + Q * t₀) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [mul_assoc]
        exact mul_le_mul' le_rfl (ha k)
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul' hV le_rfl

theorem tree_aux_hit {Q : ℕ} (hlam : ∀ n w, lamQ ν Q ^ n * walkLaw μ n w ≤ 1)
    (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (hind : iIndepFun marks P)
    (n : ℕ) : ∀ x : Γ, lamQ ν Q ^ n * walkLaw μ n x ≤
      (1 + Q * n) * P {ω | (fun v => marks v ω) ∈ tree_aux_V n x} := by
  induction n with
  | zero =>
    intro x
    by_cases hx : x = 1
    · have : {ω | (fun v => marks v ω) ∈ tree_aux_V 0 x} = Set.univ := by
        refine Set.eq_univ_of_forall fun ω => ?_
        exact ⟨⟨[], rfl⟩, trivial, hx.symm⟩
      rw [this, measure_univ]
      simpa using hlam 0 x
    · simp [walkLaw, PMF.pure_apply, hx]
  | succ n ih =>
    intro x
    set T := lamQ ν Q ^ n * walkLaw μ (n + 1) x with hT
    have hT1 : T = ∑' s, μ s * (lamQ ν Q ^ n * walkLaw μ n (s⁻¹ * x)) := by
      rw [hT, tree_aux_walk_left_apply, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun s => by ring
    have hT2 : T ≤ 1 := by
      rw [hT1]
      calc _ ≤ ∑' s, μ s * 1 := ENNReal.tsum_le_tsum fun s => mul_le_mul' le_rfl (hlam n _)
        _ = 1 := by simp [μ.tsum_coe]
    set D : ℝ≥0∞ := 1 + Q * n with hD
    have hD0 : D ≠ 0 := by simp [hD]
    have hDt : D ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)⟩
    have hT3 : T ≤ D * P {ω | (fun v => marks v ω) ∈ tree_aux_H n x} := by
      rw [hT1, tree_aux_H_prob hm hlaw hind, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun s => ?_
      calc _ ≤ μ s * (D * P {ω | (fun v => marks v ω) ∈ tree_aux_V n (s⁻¹ * x)}) :=
            mul_le_mul' le_rfl (ih _)
        _ = _ := by ring
    have h := tree_aux_step hm hlaw hind n Q x (T / D) (ENNReal.div_le_of_le_mul' hT3)
    have hc : T / D * D = T := ENNReal.div_mul_cancel hD0 hDt
    calc lamQ ν Q ^ (n + 1) * walkLaw μ (n + 1) x = lamQ ν Q * (T / D) * D := by
          rw [mul_assoc, hc, hT]; ring
      _ ≤ P {ω | (fun v => marks v ω) ∈ tree_aux_V (n + 1) x} * (1 + Q * (T / D)) * D :=
          mul_le_mul' h le_rfl
      _ = P {ω | (fun v => marks v ω) ∈ tree_aux_V (n + 1) x} * (D + Q * (T / D * D)) := by ring
      _ ≤ P {ω | (fun v => marks v ω) ∈ tree_aux_V (n + 1) x} * (D + Q * 1) := by
          rw [hc]
          exact mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hT2))
      _ = _ := by rw [hD]; push_cast; ring

omit [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ] in
theorem tree_aux_nu_ne {Q N b : ℕ} {B : Finset Γ} (hb : 2 ≤ b)
    (hB : (b : ℝ≥0∞) * (64 * (1 + Q * N) * (1 + Nat.log 2 B.card)) ≤
      ∑ w ∈ B, lamQ ν Q ^ N * walkLaw μ N w) : ν 1 ≠ 1 := by
  intro h1
  have hs : ν.support = {1} := (PMF.apply_eq_one_iff ν 1).1 h1
  have h0 : ∀ k, k ≠ 1 → ν k = 0 := by
    intro k hk
    rw [PMF.apply_eq_zero_iff, hs]
    simpa using hk
  have hl : lamQ ν Q ≤ 1 := by
    rw [lamQ, tsum_eq_single 1 (by intro k hk; rw [h0 k hk, mul_zero]), h1, mul_one]
    exact_mod_cast min_le_left 1 Q
  have h2 : ∑ w ∈ B, lamQ ν Q ^ N * walkLaw μ N w ≤ 1 := by
    calc _ ≤ ∑ w ∈ B, walkLaw μ N w := Finset.sum_le_sum fun w _ => by
          calc _ ≤ 1 * walkLaw μ N w := mul_le_mul' (pow_le_one' hl N) le_rfl
            _ = _ := one_mul _
      _ ≤ ∑' w, walkLaw μ N w := ENNReal.sum_le_tsum B
      _ = 1 := (walkLaw μ N).tsum_coe
  have h3 : (2 : ℝ≥0∞) ≤ (b : ℝ≥0∞) * (64 * (1 + Q * N) * (1 + Nat.log 2 B.card)) := by
    have : 2 ≤ b * (64 * (1 + Q * N) * (1 + Nat.log 2 B.card)) := by
      have : 1 ≤ 64 * (1 + Q * N) * (1 + Nat.log 2 B.card) := Nat.one_le_iff_ne_zero.2 (by positivity)
      nlinarith
    exact_mod_cast this
  have h4 : (2 : ℝ≥0∞) ≤ 1 := h3.trans (hB.trans h2)
  exact absurd h4 (by norm_num)

theorem tree_aux_dyadic (n : ℕ) : n ≤ ∑ i ∈ Finset.range (Nat.log 2 n + 1), 2 ^ i := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  have h2 := Nat.geomSum_eq (m := 2) le_rfl (Nat.log 2 n + 1)
  rw [h2]
  simp only [Nat.succ_eq_add_one] at h
  omega

theorem ae_exists_tree (hν0 : ν 0 = 0) {Q N b : ℕ} {B : Finset Γ} (hN : 0 < N) (hb : 2 ≤ b)
    (hlam : ∀ n w, lamQ ν Q ^ n * walkLaw μ n w ≤ 1)
    (hB : (b : ℝ≥0∞) * (64 * (1 + Q * N) * (1 + Nat.log 2 B.card)) ≤
      ∑ w ∈ B, lamQ ν Q ^ N * walkLaw μ N w)
    (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (hind : iIndepFun marks P) :
    ∀ᵐ ω ∂P, ∃ (x₀ : Γ) (e : List (Fin b) → Fin b → Γ), (∀ s, Function.Injective (e s)) ∧
      (∀ s i, e s i ∈ B) ∧ ∀ s, x₀ * treeWord e s ∈ visited (fun u => marks u ω) := by
  classical
  let V : B → Set Ω := fun w => {ω | (fun v => marks v ω) ∈ tree_aux_V N w.1}
  have hVm : ∀ w, MeasurableSet (V w) := fun w => (measurable_pi_iff.2 hm) (tree_aux_V_meas N w.1)
  let S : ℕ → Set Ω := fun b' => {ω | ∃ F : Finset B, b' ≤ F.card ∧ ∀ w ∈ F, ω ∈ V w}
  have hSm : ∀ b', MeasurableSet (S b') := by
    intro b'
    have : S b' = ⋃ F : Finset B, ⋃ _ : b' ≤ F.card, ⋂ w ∈ F, V w := by
      ext ω; simp [S]
    rw [this]
    exact MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ =>
      Finset.measurableSet_biInter F fun w _ => hVm w
  set l := Nat.log 2 B.card with hl
  have hsum : ∑ w : B, P (V w) ≤ ∑ i ∈ Finset.range (l + 1), (2 : ℝ≥0∞) ^ i * P (S (2 ^ i)) := by
    have e1 : ∑ w : B, P (V w) = ∫⁻ ω, ∑ w : B, (V w).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
      rw [lintegral_finset_sum _ fun w _ => measurable_const.indicator (hVm w)]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [lintegral_indicator_const (hVm w), one_mul]
    have e2 : ∑ i ∈ Finset.range (l + 1), (2 : ℝ≥0∞) ^ i * P (S (2 ^ i)) =
        ∫⁻ ω, ∑ i ∈ Finset.range (l + 1), (S (2 ^ i)).indicator (fun _ => (2 : ℝ≥0∞) ^ i) ω ∂P := by
      rw [lintegral_finset_sum _ fun i _ => measurable_const.indicator (hSm _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_indicator_const (hSm _)]
    rw [e1, e2]
    refine lintegral_mono fun ω => ?_
    let F : Finset B := Finset.univ.filter fun w => ω ∈ V w
    have f1 : ∑ w : B, (V w).indicator (fun _ => (1 : ℝ≥0∞)) ω = (F.card : ℝ≥0∞) := by
      simp [F, Set.indicator_apply]
    have f2 : Nat.log 2 F.card ≤ l := Nat.log_mono_right (by
      calc F.card ≤ Fintype.card B := Finset.card_le_univ _
        _ = B.card := Fintype.card_coe B)
    show ∑ w : B, (V w).indicator (fun _ => (1 : ℝ≥0∞)) ω ≤ _
    rw [f1]
    by_cases hF0 : F.card = 0
    · rw [hF0]; simp
    calc (F.card : ℝ≥0∞) ≤ ((∑ i ∈ Finset.range (Nat.log 2 F.card + 1), 2 ^ i : ℕ) : ℝ≥0∞) := by
          exact_mod_cast tree_aux_dyadic F.card
      _ = ∑ i ∈ Finset.range (Nat.log 2 F.card + 1), (2 : ℝ≥0∞) ^ i := by push_cast; rfl
      _ = ∑ i ∈ Finset.range (Nat.log 2 F.card + 1),
            (S (2 ^ i)).indicator (fun _ => (2 : ℝ≥0∞) ^ i) ω := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have : ω ∈ S (2 ^ i) := by
            refine ⟨F, ?_, fun w hw => (Finset.mem_filter.1 hw).2⟩
            exact (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).trans
              (Nat.pow_log_le_self 2 hF0)
          rw [Set.indicator_of_mem this]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hlow : (64 * (b : ℝ≥0∞)) * (l + 1) ≤ ∑ w : B, P (V w) := by
    have hD0 : (1 + Q * N : ℝ≥0∞) ≠ 0 := by simp
    have hDt : (1 + Q * N : ℝ≥0∞) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)⟩
    refine (ENNReal.mul_le_mul_iff_right hD0 hDt).1 ?_
    calc (1 + Q * N : ℝ≥0∞) * ((64 * (b : ℝ≥0∞)) * (l + 1))
        = (b : ℝ≥0∞) * (64 * (1 + Q * N) * (1 + Nat.log 2 B.card)) := by rw [← hl]; ring
      _ ≤ ∑ w ∈ B, lamQ ν Q ^ N * walkLaw μ N w := hB
      _ ≤ ∑ w ∈ B, (1 + Q * N : ℝ≥0∞) * P {ω | (fun v => marks v ω) ∈ tree_aux_V N w} :=
          Finset.sum_le_sum fun w _ => tree_aux_hit hlam hm hlaw hind N w
      _ = _ := by
          rw [← Finset.mul_sum]
          congr 1
          exact (Finset.sum_coe_sort B
            (fun w => P {ω | (fun v => marks v ω) ∈ tree_aux_V N w})).symm
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.range (l + 1))
    (fun i => (2 : ℝ≥0∞) ^ i * P (S (2 ^ i))) ⟨0, by simp⟩
  have hbig : 64 * (b : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ i * P (S (2 ^ i)) := by
    have h1 := hlow.trans (hsum.trans (Finset.sum_le_card_nsmul _ _ _ hi))
    rw [Finset.card_range, nsmul_eq_mul, mul_comm (64 * (b : ℝ≥0∞))] at h1
    push_cast at h1
    exact (ENNReal.mul_le_mul_iff_right (by simp)
      (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)).1 h1
  set q := P (S (2 ^ i)) with hq
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hbig
    have : (64 * (b : ℝ≥0∞)) = 0 := le_antisymm hbig bot_le
    simp at this
    omega
  have hG : ∀ j, q ≤ 2 * P {ω | (fun v => marks v ω) ∈ tree_aux_G N b B j} :=
    tree_aux_G_prob (b' := 2 ^ i) hm hlaw hind hN (by omega) q hq (by
      push_cast
      refine le_trans ?_ hbig
      exact mul_le_mul' (by norm_num) le_rfl)
  have hinf : q / 2 ≤ P (⋂ j, {ω | (fun v => marks v ω) ∈ tree_aux_G N b B j}) := by
    have ht := tendsto_measure_iInter_atTop (μ := P)
      (s := fun j => {ω | (fun v => marks v ω) ∈ tree_aux_G N b B j})
      (fun j => ((measurable_pi_iff.2 hm) (tree_aux_G_meas j)).nullMeasurableSet)
      (fun j j' hjj ω hω => tree_aux_G_anti hjj hω) ⟨0, measure_ne_top P _⟩
    exact ge_of_tendsto' ht fun j => ENNReal.div_le_of_le_mul' (hG j)
  have hpos : P {ω | ∀ j, (fun v => marks v ω) ∈ tree_aux_G N b B j} ≠ 0 := by
    have e : {ω | ∀ j, (fun v => marks v ω) ∈ tree_aux_G N b B j} =
        ⋂ j, {ω | (fun v => marks v ω) ∈ tree_aux_G N b B j} := by ext ω; simp
    rw [e]
    intro h0
    rw [h0] at hinf
    have := le_antisymm hinf bot_le
    rw [ENNReal.div_eq_zero_iff] at this
    rcases this with h | h
    · exact hq0 h
    · exact absurd h (by norm_num)
  filter_upwards [tree_aux_zero_one hν0 (tree_aux_nu_ne hb hB) hm hlaw hind hN hpos] with ω hω
  obtain ⟨u, hu, hu'⟩ := hω
  exact tree_aux_extract _ u hu hu'

end TreeAux

open Classical in
/-- Killed walk from `u` to `v`: `n` steps, all positions (both ends included) avoid `D`. -/
noncomputable def bk {Γ : Type*} [Group Γ] (μ : PMF Γ) (D : Set Γ) : ℕ → Γ → Γ → ℝ≥0∞
  | 0, u, v => if u = v ∧ u ∉ D then 1 else 0
  | n + 1, u, v => if u ∈ D then 0 else ∑' z, μ (u⁻¹ * z) * bk μ D n z v

/-- Killed Green kernel. -/
noncomputable def bK {Γ : Type*} [Group Γ] (μ : PMF Γ) (D : Set Γ) (r : ℝ≥0∞) (u v : Γ) : ℝ≥0∞ :=
  ∑' n, bk μ D n u v * r ^ n

section Barrier
variable {Γ : Type*} [Group Γ] {μ : PMF Γ}

theorem fin_bk_left (D : Set Γ) (n : ℕ) {u : Γ} (v : Γ) (hu : u ∈ D) : bk μ D n u v = 0 := by
  cases n with
  | zero => rw [bk, if_neg fun h => h.2 hu]
  | succ n => rw [bk, if_pos hu]

theorem fin_bk_right (D : Set Γ) (n : ℕ) (u : Γ) {v : Γ} (hv : v ∈ D) : bk μ D n u v = 0 := by
  induction n generalizing u with
  | zero => rw [bk, if_neg]; rintro ⟨rfl, h⟩; exact h hv
  | succ n ih => rw [bk]; simp [ih]

theorem fin_bk_succ (D : Set Γ) (n : ℕ) {u : Γ} (v : Γ) (hu : u ∉ D) :
    bk μ D (n + 1) u v = ∑' z, μ (u⁻¹ * z) * bk μ D n z v := by
  rw [bk, if_neg hu]

/-- Last step decomposition. -/
theorem fin_bk_last (D : Set Γ) (n : ℕ) (u : Γ) {v : Γ} (hv : v ∉ D) :
    bk μ D (n + 1) u v = ∑' z, bk μ D n u z * μ (z⁻¹ * v) := by
  induction n generalizing u with
  | zero =>
    by_cases hu : u ∈ D
    · simp [fin_bk_left D _ _ hu]
    · rw [fin_bk_succ D _ _ hu, tsum_eq_single v, tsum_eq_single u]
      · simp [bk, hu, hv]
      · intro b hb
        simp [bk, Ne.symm hb]
      · intro b hb
        simp [bk, hb]
  | succ n ih =>
    by_cases hu : u ∈ D
    · simp [fin_bk_left D _ _ hu]
    · rw [fin_bk_succ D _ _ hu]
      simp_rw [ih, fin_bk_succ D n _ hu, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      simp_rw [mul_assoc]

theorem bar_kwalk (D : Set Γ) (n : ℕ) (x : Γ) : kwalk μ D n x = bk μ D n 1 x := by
  induction n generalizing x with
  | zero =>
    by_cases h : x = 1
    · subst h; simp [kwalk, bk]
    · simp [kwalk, bk, h, Ne.symm h]
  | succ n ih =>
    by_cases hx : x ∈ D
    · rw [kwalk, if_pos hx, fin_bk_right D _ _ hx]
    · rw [kwalk, if_neg hx, fin_bk_last D n _ hx,
        ← ((Equiv.inv Γ).trans (Equiv.mulLeft x)).tsum_eq (fun z => bk μ D n 1 z * μ (z⁻¹ * x))]
      refine tsum_congr fun s => ?_
      simp [ih]

theorem fin_bk_le (D : Set Γ) (n : ℕ) (u v : Γ) : bk μ D n u v ≤ walkLaw μ n (u⁻¹ * v) := by
  classical
  induction n generalizing u with
  | zero =>
    rw [bk]
    split_ifs with h
    · simp [walkLaw, h.1]
    · exact bot_le
  | succ n ih =>
    rw [bk, walk_aux_succ']
    split_ifs
    · exact bot_le
    · rw [← (Equiv.mulLeft u).tsum_eq]
      refine ENNReal.tsum_le_tsum fun s => ?_
      have h1 := mul_le_mul' (le_refl (μ s)) (ih (u * s))
      simpa [mul_assoc] using h1

theorem bar_le_Gr (D : Set Γ) (r : ℝ≥0∞) (u v : Γ) : bK μ D r u v ≤ Gr μ r (u⁻¹ * v) :=
  ENNReal.tsum_le_tsum fun n => mul_le_mul' (fin_bk_le D n u v) le_rfl

theorem bar_zero (D : Set Γ) (r : ℝ≥0∞) (u v : Γ) (h : u ∈ D ∨ v ∈ D) : bK μ D r u v = 0 := by
  rw [bK, ENNReal.tsum_eq_zero]
  intro n
  rcases h with h | h
  · rw [fin_bk_left D n v h, zero_mul]
  · rw [fin_bk_right D n u h, zero_mul]

/-- Paths of `n + 1` steps from `u` to `v` with one marked step weighted by `c`. -/
noncomputable def fin_E {Γ : Type*} [Group Γ] (μ : PMF Γ) (D : Set Γ) (c : Γ → Γ → ℝ≥0∞) (n : ℕ)
    (u v : Γ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range n, ∑' y, ∑' z, bk μ D j u y * c y z * bk μ D (n - 1 - j) z v

theorem fin_E_succ (D : Set Γ) (c : Γ → Γ → ℝ≥0∞) (n : ℕ) {u : Γ} (v : Γ) (hu : u ∉ D) :
    fin_E μ D c (n + 1) u v =
      ∑' z, μ (u⁻¹ * z) * fin_E μ D c n z v + ∑' z, c u z * bk μ D n z v := by
  rw [fin_E, Finset.sum_range_succ']
  congr 1
  · simp_rw [fin_E, Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
    simp_rw [hj, fin_bk_succ D j _ hu, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    calc ∑' y, ∑' z, ∑' w, μ (u⁻¹ * w) * bk μ D j w y * c y z * bk μ D (n - 1 - j) z v
        = ∑' y, ∑' w, ∑' z, μ (u⁻¹ * w) * bk μ D j w y * c y z * bk μ D (n - 1 - j) z v :=
          tsum_congr fun y => ENNReal.tsum_comm
      _ = ∑' w, ∑' y, ∑' z, μ (u⁻¹ * w) * bk μ D j w y * c y z * bk μ D (n - 1 - j) z v :=
          ENNReal.tsum_comm
      _ = _ := by simp_rw [mul_assoc]
  · rw [tsum_eq_single u]
    · refine tsum_congr fun z => ?_
      simp [bk, hu]
    · intro y hy
      simp [bk, Ne.symm hy]

theorem fin_path_step (D : Set Γ) (φ : Γ → ℝ≥0∞) (Δ : Γ → Γ → ℝ≥0∞)
    (hφ : ∀ y z, φ z ≤ φ y + Δ y z) (n : ℕ) (u v : Γ) :
    φ v * bk μ D n u v ≤ φ u * bk μ D n u v + fin_E μ D (fun y z => μ (y⁻¹ * z) * Δ y z) n u v := by
  induction n generalizing u with
  | zero =>
    by_cases h : u = v
    · subst h; exact le_self_add
    · simp [bk, h]
  | succ n ih =>
    by_cases hu : u ∈ D
    · simp [fin_bk_left D _ _ hu]
    · rw [fin_E_succ D _ n v hu, fin_bk_succ D n v hu, ← ENNReal.tsum_mul_left,
        ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun z => ?_
      calc φ v * (μ (u⁻¹ * z) * bk μ D n z v) = μ (u⁻¹ * z) * (φ v * bk μ D n z v) := by ring
        _ ≤ μ (u⁻¹ * z) * ((φ u + Δ u z) * bk μ D n z v +
              fin_E μ D (fun y z => μ (y⁻¹ * z) * Δ y z) n z v) :=
            mul_le_mul' le_rfl ((ih z).trans (add_le_add (mul_le_mul' (hφ u z) le_rfl) le_rfl))
        _ = _ := by ring

theorem fin_E_sum (D : Set Γ) (r : ℝ≥0∞) (c : Γ → Γ → ℝ≥0∞) (u v : Γ) :
    ∑' n, fin_E μ D c n u v * r ^ n = ∑' y, ∑' z, bK μ D r u y * (r * c y z) * bK μ D r z v := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  have h0 : fin_E μ D c 0 u v * r ^ 0 = 0 := by simp [fin_E]
  rw [h0, zero_add]
  have h1 : ∀ y z, bK μ D r u y * (r * c y z) * bK μ D r z v =
      ∑' n, (∑ j ∈ Finset.range (n + 1), bk μ D j u y * c y z * bk μ D (n - j) z v) * r ^ (n + 1) := by
    intro y z
    calc bK μ D r u y * (r * c y z) * bK μ D r z v
        = (r * c y z) * (bK μ D r u y * bK μ D r z v) := by ring
      _ = _ := by
        rw [bK, bK, walk_aux_cauchy, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun n => ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
  simp_rw [h1]
  have h2 : ∀ n, fin_E μ D c (n + 1) u v * r ^ (n + 1) = ∑' y, ∑' z,
      (∑ j ∈ Finset.range (n + 1), bk μ D j u y * c y z * bk μ D (n - j) z v) * r ^ (n + 1) := by
    intro n
    simp_rw [ENNReal.tsum_mul_right]
    congr 1
    rw [fin_E]
    simp_rw [Nat.add_sub_cancel]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine tsum_congr fun y => ?_
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp_rw [h2]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun y => ENNReal.tsum_comm

/-- Path inequality: the variation of `φ` along a path from `u` to `v` is at least `φ v - φ u`. -/
theorem bar_path (D : Set Γ) (r : ℝ≥0∞) (φ : Γ → ℝ≥0∞) (Δ : Γ → Γ → ℝ≥0∞)
    (hφ : ∀ y z, φ z ≤ φ y + Δ y z) (u v : Γ) :
    φ v * bK μ D r u v ≤ φ u * bK μ D r u v +
      ∑' y, ∑' z, bK μ D r u y * (r * μ (y⁻¹ * z) * Δ y z) * bK μ D r z v := by
  have h1 := fin_E_sum (μ := μ) D r (fun y z => μ (y⁻¹ * z) * Δ y z) u v
  simp_rw [← mul_assoc r] at h1
  rw [← h1, bK, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  exact mul_le_mul' (fin_path_step D φ Δ hφ n u v) le_rfl

end Barrier

section BarrierSq
variable {Γ : Type*} [Group Γ] {S : Finset Γ} {μ : PMF Γ}

theorem bsq_amgm (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  have := two_mul_le_add_sq a b
  rw [mul_assoc] at this
  exact_mod_cast this

/-- Cauchy-Schwarz with a weight. -/
theorem bsq_cs {ι : Type*} (f w : ι → ℝ≥0∞) :
    (∑' y, f y * w y) ^ 2 ≤ (∑' y, w y) * ∑' y, f y ^ 2 * w y := by
  have e1 : (∑' y, f y * w y) ^ 2 = ∑' x, ∑' y, (f x * f y) * (w x * w y) := by
    rw [sq, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun y => by ring
  have e2 : (∑' y, w y) * ∑' y, f y ^ 2 * w y = ∑' x, ∑' y, f y ^ 2 * (w x * w y) := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun y => by ring
  have e3 : (∑' y, w y) * ∑' y, f y ^ 2 * w y = ∑' x, ∑' y, f x ^ 2 * (w x * w y) := by
    rw [mul_comm, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun y => by ring
  have e4 : 2 * (∑' y, f y * w y) ^ 2 ≤ 2 * ((∑' y, w y) * ∑' y, f y ^ 2 * w y) := by
    calc 2 * (∑' y, f y * w y) ^ 2 = ∑' x, ∑' y, (2 * (f x * f y)) * (w x * w y) := by
          rw [e1, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun x => ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun y => by ring
      _ ≤ ∑' x, ∑' y, (f x ^ 2 * (w x * w y) + f y ^ 2 * (w x * w y)) := by
          refine ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y => ?_
          rw [← add_mul]
          exact mul_le_mul' (bsq_amgm _ _) le_rfl
      _ = 2 * ((∑' y, w y) * ∑' y, f y ^ 2 * w y) := by
          rw [two_mul]
          nth_rw 1 [e3]
          rw [e2, ← ENNReal.tsum_add]
          exact tsum_congr fun x => ENNReal.tsum_add
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 e4

theorem bar_conv (f k : Γ → ℝ≥0∞) :
    ∑' z, (∑' y, f y * k (y⁻¹ * z)) ^ 2 ≤ (∑' s, k s) ^ 2 * ∑' y, f y ^ 2 := by
  have h1 : ∀ z : Γ, ∑' y, k (y⁻¹ * z) = ∑' s, k s := fun z => by
    rw [← ((Equiv.inv Γ).trans (Equiv.mulRight z)).tsum_eq k]
    rfl
  have h2 : ∀ y : Γ, ∑' z, k (y⁻¹ * z) = ∑' s, k s := fun y => by
    rw [← (Equiv.mulLeft y⁻¹).tsum_eq k]
    rfl
  calc ∑' z, (∑' y, f y * k (y⁻¹ * z)) ^ 2
      ≤ ∑' z, (∑' s, k s) * ∑' y, f y ^ 2 * k (y⁻¹ * z) := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        have := bsq_cs f (fun y => k (y⁻¹ * z))
        rwa [h1 z] at this
    _ = (∑' s, k s) ^ 2 * ∑' y, f y ^ 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
        simp_rw [ENNReal.tsum_mul_left, h2]
        rw [ENNReal.tsum_mul_right]; ring

theorem bsq_exp_moment
    (hexp : ∀ b : ℝ, 0 ≤ b → Summable (fun x : Γ => Real.exp (b * wordLength S x) * (μ x).toReal))
    {b : ℝ} (hb : 0 ≤ b) : ∑' s, μ s * ENNReal.ofReal (Real.exp (b * wordLength S s)) ≠ ⊤ := by
  have := (hexp b hb).tsum_ofReal_ne_top
  convert this using 3 with s
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (μ.apply_ne_top s), mul_comm]

theorem bar_moment
    (hexp : ∀ b : ℝ, 0 ≤ b → Summable (fun x : Γ => Real.exp (b * wordLength S x) * (μ x).toReal))
    {a : ℝ} (ha : 1 < a) {b : ℝ} (hb : 0 ≤ b) :
    ∑' s, μ s * ENNReal.ofReal (a ^ (b * wordLength S s)) ≠ ⊤ := by
  have := bsq_exp_moment hexp (b := Real.log a * b) (mul_nonneg (Real.log_nonneg ha.le) hb)
  convert this using 5 with s
  rw [Real.rpow_def_of_pos (by linarith), mul_assoc]

/-- Summation over spheres. -/
theorem bsq_fib (g : Γ → ℝ≥0∞) (Φ : ℕ → ℝ≥0∞) :
    ∑' x, Φ (wordLength S x) * g x = ∑' n, Φ n * ∑' x : {x : Γ // wordLength S x = n}, g x := by
  rw [← (Equiv.sigmaFiberEquiv (wordLength S)).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  obtain ⟨x, rfl⟩ := x
  rfl

theorem bsq_volume (h : Geo S) :
    ∑' x : Γ, ENNReal.ofReal (Real.exp (-S.card * wordLength S x)) ≠ ⊤ := by
  set q : ℝ≥0∞ := S.card * ENNReal.ofReal (Real.exp (-S.card)) with hq
  have hq1 : q < 1 := by
    rw [hq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_lt_one,
      Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (S.card : ℝ)]
  have h1 := bsq_fib (S := S) (fun _ : Γ => 1)
    (fun n : ℕ => ENNReal.ofReal (Real.exp (-S.card * n)))
  simp only [mul_one] at h1
  rw [h1]
  have h2 : ∑' n : ℕ, ENNReal.ofReal (Real.exp (-S.card * n)) *
      ∑' _x : {x : Γ // wordLength S x = n}, (1 : ℝ≥0∞) ≤ ∑' n : ℕ, q ^ n := by
    refine ENNReal.tsum_le_tsum fun n => ?_
    refine (mul_le_mul' le_rfl (walk_aux_sphere_sum h n (g := fun _ => 1) (M := 1)
      fun _ => le_rfl)).trans ?_
    rw [mul_one, hq, mul_pow, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
      mul_comm (n : ℝ), mul_comm]
  refine ne_top_of_le_ne_top ?_ h2
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq1).ne'

theorem bar_big (h : Geo S)
    (hexp : ∀ b : ℝ, 0 ≤ b → Summable (fun x : Γ => Real.exp (b * wordLength S x) * (μ x).toReal))
    (C₁ : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (p : Γ) (D : ℝ),
      ∑' y, ∑' z, {q : Γ × Γ | D ≤ geo_d S p q.1 ∧ geo_d S p q.1 - C₁ ≤ geo_d S q.1 q.2}.indicator
        (fun q => μ (q.1⁻¹ * q.2)) (y, z) ≤ C * ENNReal.ofReal (Real.exp (-M * D)) := by
  set V : ℝ := (S.card : ℝ) with hV
  have hV0 : 0 ≤ V := Nat.cast_nonneg _
  set K₁ := ∑' s, μ s * ENNReal.ofReal (Real.exp ((M + V) * wordLength S s)) with hK1
  set K₂ := ∑' x : Γ, ENNReal.ofReal (Real.exp (-V * wordLength S x)) with hK2
  have h1 : K₁ ≠ ⊤ := bsq_exp_moment hexp (by positivity)
  have h2 : K₂ ≠ ⊤ := bsq_volume h
  refine ⟨ENNReal.ofReal (Real.exp ((M + V) * C₁)) * (K₁ * K₂),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top h1 h2), fun p D => ?_⟩
  set c := ENNReal.ofReal (Real.exp ((M + V) * C₁)) * ENNReal.ofReal (Real.exp (-M * D)) with hc
  have hpt : ∀ y z : Γ, {q : Γ × Γ | D ≤ geo_d S p q.1 ∧ geo_d S p q.1 - C₁ ≤ geo_d S q.1 q.2}.indicator
      (fun q => μ (q.1⁻¹ * q.2)) (y, z) ≤ c * (ENNReal.ofReal (Real.exp (-V * wordLength S (p⁻¹ * y))) *
        (μ (y⁻¹ * z) * ENNReal.ofReal (Real.exp ((M + V) * wordLength S (y⁻¹ * z))))) := by
    intro y z
    refine Set.indicator_apply_le' (fun hq => ?_) (fun _ => zero_le)
    obtain ⟨q1, q2⟩ := hq
    simp only [geo_d] at q1 q2
    have key : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ((M + V) * C₁)) * ENNReal.ofReal (Real.exp (-M * D)) *
        (ENNReal.ofReal (Real.exp (-V * wordLength S (p⁻¹ * y))) *
          ENNReal.ofReal (Real.exp ((M + V) * wordLength S (y⁻¹ * z)))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add]
      refine Real.one_le_exp ?_
      nlinarith [mul_le_mul_of_nonneg_left q1 hM, mul_le_mul_of_nonneg_left q2 (add_nonneg hM hV0)]
    calc μ (y⁻¹ * z) = 1 * μ (y⁻¹ * z) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' key le_rfl
      _ = _ := by rw [hc]; ring
  have h3 : ∀ y : Γ, ∑' z, μ (y⁻¹ * z) * ENNReal.ofReal (Real.exp ((M + V) * wordLength S (y⁻¹ * z))) = K₁ :=
    fun y => (Equiv.mulLeft y⁻¹).tsum_eq
      (fun s => μ s * ENNReal.ofReal (Real.exp ((M + V) * wordLength S s)))
  have h4 : ∑' y, ENNReal.ofReal (Real.exp (-V * wordLength S (p⁻¹ * y))) = K₂ :=
    (Equiv.mulLeft p⁻¹).tsum_eq (fun s => ENNReal.ofReal (Real.exp (-V * wordLength S s)))
  refine (ENNReal.tsum_le_tsum fun y => ENNReal.tsum_le_tsum fun z => hpt y z).trans ?_
  simp_rw [ENNReal.tsum_mul_left, h3]
  rw [ENNReal.tsum_mul_right, h4, hc]
  exact le_of_eq (by ring)

/-- Geometric weight on the integers from `D` on. -/
noncomputable def bsq_E (a D : ℝ) (t : ℤ) : ℝ≥0∞ :=
  if D ≤ t then ENNReal.ofReal (a ^ (-(t : ℝ))) else 0

theorem bsq_tail {a : ℝ} (ha : 1 < a) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ D : ℝ, ∑' t, bsq_E a D t ≤ K * ENNReal.ofReal (a ^ (-D)) := by
  have ha0 : 0 < a := by linarith
  have hq1 : ENNReal.ofReal a⁻¹ < 1 := by
    rw [ENNReal.ofReal_lt_one]; exact inv_lt_one_of_one_lt₀ ha
  refine ⟨(1 - ENNReal.ofReal a⁻¹)⁻¹, ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq1).ne', fun D => ?_⟩
  have hinj : Function.Injective (fun k : ℕ => ⌈D⌉ + (k : ℤ)) := fun k l hkl => by
    simpa using hkl
  rw [← hinj.tsum_eq, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_right]
  · refine ENNReal.tsum_le_tsum fun k => ?_
    rw [bsq_E]
    split_ifs
    · rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.rpow_natCast, Real.inv_rpow ha0.le, ← Real.rpow_neg ha0.le, ← Real.rpow_add ha0]
      refine Real.rpow_le_rpow_of_exponent_le ha.le ?_
      push_cast
      linarith [Int.le_ceil D]
    · exact zero_le
  · intro t ht
    have h1 : D ≤ t := by
      by_contra hcon
      exact ht (by rw [bsq_E, if_neg hcon])
    have h2 : ⌈D⌉ ≤ t := Int.ceil_le.2 h1
    exact ⟨(t - ⌈D⌉).toNat, by simp only; omega⟩

theorem bsq_Gr_inv (hsym : ∀ x, μ x⁻¹ = μ x) (r : ℝ≥0∞) (x : Γ) : Gr μ r x⁻¹ = Gr μ r x := by
  simp only [Gr, walk_aux_symm hsym]

theorem bar_end (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) {a : ℝ} (ha : 1 < a) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ p u : Γ,
      ∑' y, Gr μ (R μ) (u⁻¹ * y) ^ 2 * ENNReal.ofReal (a ^ (-geo_d S p y)) ≤ C ∧
      ∑' y, Gr μ (R μ) (y⁻¹ * u) ^ 2 * ENNReal.ofReal (a ^ (-geo_d S p y)) ≤ C := by
  obtain ⟨C, hC, hsq⟩ := sphere_sq h hne hgen hsym
  obtain ⟨K, hK, htail⟩ := bsq_tail ha
  have key : ∀ p u : Γ,
      ∑' y, Gr μ (R μ) (u⁻¹ * y) ^ 2 * ENNReal.ofReal (a ^ (-geo_d S p y)) ≤ (K + K) * C := by
    intro p u
    set j : ℕ := wordLength S (u⁻¹ * p) with hj
    set Φ : ℕ → ℝ≥0∞ := fun n => bsq_E a 0 ((n : ℤ) - j) + bsq_E a 0 ((j : ℤ) - n) with hΦ
    have hΦs : ∑' n, Φ n ≤ K + K := by
      have h0 := htail 0
      rw [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at h0
      rw [hΦ, ENNReal.tsum_add]
      refine add_le_add ((ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ => (n : ℤ) - j)
        (fun k l hkl => ?_) _).trans h0) ((ENNReal.tsum_comp_le_tsum_of_injective
        (f := fun n : ℕ => (j : ℤ) - n) (fun k l hkl => ?_) _).trans h0)
      · simpa using hkl
      · simpa using hkl
    have hpt : ∀ g : Γ, Gr μ (R μ) (u⁻¹ * (u * g)) ^ 2 * ENNReal.ofReal (a ^ (-geo_d S p (u * g))) ≤
        Φ (wordLength S g) * Gr μ (R μ) g ^ 2 := by
      intro g
      rw [inv_mul_cancel_left, mul_comm]
      refine mul_le_mul' ?_ le_rfl
      have e1 : geo_d S p (u * g) = wordLength S ((u⁻¹ * p)⁻¹ * g) := by
        simp only [geo_d]; congr 2; group
      have e2 : wordLength S g ≤ j + wordLength S ((u⁻¹ * p)⁻¹ * g) := by
        have := geo_wl_mul h (u⁻¹ * p) ((u⁻¹ * p)⁻¹ * g)
        rwa [mul_inv_cancel_left] at this
      have e3 : j ≤ wordLength S g + wordLength S ((u⁻¹ * p)⁻¹ * g) := by
        have a1 := geo_wl_mul h g ((u⁻¹ * p)⁻¹ * g)⁻¹
        have a2 := geo_wl_inv_le h ((u⁻¹ * p)⁻¹ * g)
        rw [show g * ((u⁻¹ * p)⁻¹ * g)⁻¹ = u⁻¹ * p by group] at a1
        omega
      rw [e1, hΦ]
      generalize wordLength S ((u⁻¹ * p)⁻¹ * g) = m at e2 e3
      generalize wordLength S g = n at e2 e3
      have e2' : (n : ℝ) ≤ j + m := by exact_mod_cast e2
      have e3' : (j : ℝ) ≤ n + m := by exact_mod_cast e3
      rcases le_total j n with hjn | hjn
      · have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
        refine le_trans ?_ le_self_add
        rw [bsq_E, if_pos (by push_cast; linarith)]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le ha.le ?_)
        push_cast; linarith
      · have hjn' : (n : ℝ) ≤ j := by exact_mod_cast hjn
        refine le_trans ?_ le_add_self
        rw [bsq_E, if_pos (by push_cast; linarith)]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le ha.le ?_)
        push_cast; linarith
    calc ∑' y, Gr μ (R μ) (u⁻¹ * y) ^ 2 * ENNReal.ofReal (a ^ (-geo_d S p y))
        = ∑' g, Gr μ (R μ) (u⁻¹ * (u * g)) ^ 2 * ENNReal.ofReal (a ^ (-geo_d S p (u * g))) :=
          ((Equiv.mulLeft u).tsum_eq
            (fun y => Gr μ (R μ) (u⁻¹ * y) ^ 2 * ENNReal.ofReal (a ^ (-geo_d S p y)))).symm
      _ ≤ ∑' g, Φ (wordLength S g) * Gr μ (R μ) g ^ 2 := ENNReal.tsum_le_tsum hpt
      _ = ∑' n, Φ n * ∑' x : {x : Γ // wordLength S x = n}, Gr μ (R μ) x ^ 2 :=
          bsq_fib (fun g => Gr μ (R μ) g ^ 2) Φ
      _ ≤ ∑' n, Φ n * C := ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl (hsq n)
      _ = (∑' n, Φ n) * C := ENNReal.tsum_mul_right
      _ ≤ (K + K) * C := mul_le_mul' hΦs le_rfl
  refine ⟨(K + K) * C, ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hK, hK⟩) hC, fun p u =>
    ⟨key p u, ?_⟩⟩
  refine le_trans (le_of_eq (tsum_congr fun y => ?_)) (key p u)
  rw [← bsq_Gr_inv hsym, mul_inv_rev, inv_inv]

/-- Near geodesics from `1` to `w`: boundedly many points at each distance. -/
theorem bsq_count (h : Geo S) (s₀ : ℝ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (w : Γ) (n : ℕ), ∑' g : {g : Γ // wordLength S g = n},
      {g : Γ | gp S g (g * w) ≤ s₀}.indicator (fun _ => (1 : ℝ≥0∞)) g ≤ B := by
  obtain ⟨δ, h0, -, h3⟩ := geo_exists_hyp h
  set r : ℕ := ⌊2 * s₀ + 2 * δ⌋₊ with hr
  have hfin := geo_ball_finite h r
  refine ⟨∑' x : Γ, {x : Γ | wordLength S x ≤ r}.indicator (fun _ => (1 : ℝ≥0∞)) x, ?_, fun w n => ?_⟩
  · rw [tsum_eq_sum (s := hfin.toFinset) (fun x hx => Set.indicator_of_notMem (by simpa using hx) _)]
    refine ENNReal.sum_ne_top.2 fun x _ => ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le)
  by_cases hex : ∃ g₀ : Γ, wordLength S g₀ = n ∧ gp S g₀ (g₀ * w) ≤ s₀
  · obtain ⟨g₀, hg0, hg0'⟩ := hex
    have hgp : ∀ g : Γ, wordLength S g = n → gp S g (g * w) ≤ s₀ → (n : ℝ) - s₀ ≤ gp S g⁻¹ w := by
      intro g hg hg'
      have a1 : geo_d S 1 g⁻¹ = n := by
        rw [geo_d_comm h]; simp only [geo_d, inv_inv, mul_one]; exact_mod_cast hg
      have a2 : geo_d S g⁻¹ w = geo_d S 1 (g * w) := by simp [geo_d]
      have a3 : geo_d S g (g * w) = geo_d S 1 w := by simp [geo_d]
      have a4 : geo_d S 1 g = n := by rw [← geo_wl_d]; exact_mod_cast hg
      rw [geo_gp_d, a3, a4] at hg'
      rw [geo_gp_d, a1, a2]
      linarith
    refine le_trans (ENNReal.tsum_le_tsum fun g => ?_) (ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun g : {g : Γ // wordLength S g = n} => g₀ * (g : Γ)⁻¹)
      (fun g g' hgg => Subtype.ext (by simpa using hgg)) _)
    refine Set.indicator_apply_le' (fun hg => ?_) (fun _ => zero_le)
    rw [Set.indicator_of_mem]
    obtain ⟨g, hgn⟩ := g
    have b1 := hgp g₀ hg0 hg0'
    have b2 := hgp g hgn hg
    have b3 := h3 _ g₀⁻¹ w g⁻¹ b1 (by
      have : gp S w g⁻¹ = gp S g⁻¹ w := by rw [geo_gp_d, geo_gp_d, geo_d_comm h w]; ring
      rw [this]; exact b2)
    have c1 : geo_d S 1 g₀⁻¹ = n := by
      rw [geo_d_comm h]; simp only [geo_d, inv_inv, mul_one]; exact_mod_cast hg0
    have c2 : geo_d S 1 g⁻¹ = n := by
      rw [geo_d_comm h]; simp only [geo_d, inv_inv, mul_one]; exact_mod_cast hgn
    have c3 : geo_d S g₀⁻¹ g⁻¹ = wordLength S (g₀ * g⁻¹) := by simp [geo_d]
    rw [geo_gp_d, c1, c2, c3] at b3
    exact Nat.le_floor (by linarith)
  · push Not at hex
    refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun g => Set.indicator_of_notMem ?_ _) zero_le
    exact fun hg => absurd hg (not_le.2 (hex g g.2))

theorem bar_HS (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) {a : ℝ} (ha : 1 < a) (s₀ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (p : Γ) (D : ℝ),
      ∑' z, ∑' y, {q : Γ × Γ | D ≤ geo_d S p q.1 ∧ D ≤ geo_d S p q.2 ∧ gp S (p⁻¹ * q.1) (p⁻¹ * q.2) ≤ s₀}.indicator
        (fun q => ENNReal.ofReal (a ^ (-geo_d S p q.1)) * ENNReal.ofReal (a ^ (-geo_d S p q.2)) *
          Gr μ (R μ) (q.1⁻¹ * q.2) ^ 2) (z, y) ≤ C * ENNReal.ofReal (a ^ (-2 * D)) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨C, hC, hsq⟩ := sphere_sq h hne hgen hsym
  obtain ⟨K, hK, htail⟩ := bsq_tail ha
  obtain ⟨B, hB, hcount⟩ := bsq_count h s₀
  refine ⟨B * C * (K * K) * ENNReal.ofReal (a ^ (2 * s₀)), ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hB hC) (ENNReal.mul_ne_top hK hK)) ENNReal.ofReal_ne_top, fun p D => ?_⟩
  set H : Γ × Γ → ℝ≥0∞ := {q : Γ × Γ | D ≤ geo_d S p q.1 ∧ D ≤ geo_d S p q.2 ∧
      gp S (p⁻¹ * q.1) (p⁻¹ * q.2) ≤ s₀}.indicator
    (fun q => ENNReal.ofReal (a ^ (-geo_d S p q.1)) * ENNReal.ofReal (a ^ (-geo_d S p q.2)) *
      Gr μ (R μ) (q.1⁻¹ * q.2) ^ 2) with hH
  set A : Γ → Γ → ℝ≥0∞ := fun w => {g : Γ | gp S g (g * w) ≤ s₀}.indicator (fun _ => (1 : ℝ≥0∞)) with hA
  have hpt : ∀ g w : Γ, H (p * g, p * g * w) ≤
      Gr μ (R μ) w ^ 2 * ((bsq_E a D (wordLength S g) *
        bsq_E a (D - 2 * s₀) ((wordLength S w : ℤ) - wordLength S g)) * A w g) := by
    intro g w
    refine Set.indicator_apply_le' (fun hq => ?_) (fun _ => zero_le)
    obtain ⟨q1, q2, q3⟩ := hq
    simp only at q1 q2 q3 ⊢
    have e1 : geo_d S p (p * g) = wordLength S g := by simp [geo_d]
    have e2 : geo_d S p (p * g * w) = wordLength S (g * w) := by simp [geo_d, mul_assoc]
    have e3 : (p * g)⁻¹ * (p * g * w) = w := by group
    have e4 : p⁻¹ * (p * g) = g := by group
    have e5 : p⁻¹ * (p * g * w) = g * w := by group
    rw [e1] at q1
    rw [e2] at q2
    rw [e4, e5] at q3
    rw [e1, e2, e3, hA]
    simp only
    rw [Set.indicator_of_mem (by exact q3), mul_one, mul_comm]
    refine mul_le_mul' le_rfl ?_
    have q4 : ((wordLength S g : ℝ) + wordLength S (g * w) - wordLength S w) / 2 ≤ s₀ := by
      have e6 : geo_d S g (g * w) = wordLength S w := by simp [geo_d]
      rwa [geo_gp_d, ← geo_wl_d, ← geo_wl_d, e6] at q3
    have q5 : (wordLength S w : ℝ) ≤ wordLength S g + wordLength S (g * w) := by
      have a1 := geo_wl_mul h g⁻¹ (g * w)
      have a2 := geo_wl_inv_le h g
      rw [inv_mul_cancel_left] at a1
      exact_mod_cast a1.trans (by omega)
    rw [bsq_E, bsq_E, if_pos (by push_cast; linarith), if_pos (by push_cast; linarith)]
    refine mul_le_mul' (le_of_eq (by push_cast; rfl)) ?_
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le ha.le ?_)
    push_cast; linarith
  have hinj : ∀ n : ℕ, Function.Injective (fun N : ℕ => (N : ℤ) - n) := fun n k l hkl => by
    simpa using hkl
  calc ∑' z, ∑' y, H (z, y) = ∑' g, ∑' w, H (p * g, p * g * w) := by
        rw [← (Equiv.mulLeft p).tsum_eq]
        refine tsum_congr fun g => ?_
        exact ((Equiv.mulLeft (p * g)).tsum_eq (fun y => H (p * g, y))).symm
    _ ≤ ∑' g, ∑' w, Gr μ (R μ) w ^ 2 * ((bsq_E a D (wordLength S g) *
        bsq_E a (D - 2 * s₀) ((wordLength S w : ℤ) - wordLength S g)) * A w g) :=
        ENNReal.tsum_le_tsum fun g => ENNReal.tsum_le_tsum fun w => hpt g w
    _ = ∑' w, Gr μ (R μ) w ^ 2 * ∑' n : ℕ, (bsq_E a D n *
          bsq_E a (D - 2 * s₀) ((wordLength S w : ℤ) - n)) *
            ∑' g : {g : Γ // wordLength S g = n}, A w g := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun w => ?_
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact bsq_fib (S := S) (A w) (fun n : ℕ => bsq_E a D n *
          bsq_E a (D - 2 * s₀) ((wordLength S w : ℤ) - n))
    _ ≤ ∑' w, Gr μ (R μ) w ^ 2 * ∑' n : ℕ, (bsq_E a D n *
          bsq_E a (D - 2 * s₀) ((wordLength S w : ℤ) - n)) * B :=
        ENNReal.tsum_le_tsum fun w => mul_le_mul' le_rfl
          (ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl (hcount w n))
    _ = ∑' n : ℕ, bsq_E a D n * B * ∑' w : Γ,
          bsq_E a (D - 2 * s₀) ((wordLength S w : ℤ) - n) * Gr μ (R μ) w ^ 2 := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun n => tsum_congr fun w => by ring
    _ ≤ ∑' n : ℕ, bsq_E a D n * B * (K * ENNReal.ofReal (a ^ (-(D - 2 * s₀))) * C) := by
        refine ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl ?_
        rw [bsq_fib (S := S) (fun w => Gr μ (R μ) w ^ 2)
          (fun N : ℕ => bsq_E a (D - 2 * s₀) ((N : ℤ) - n))]
        refine (ENNReal.tsum_le_tsum fun N => mul_le_mul' le_rfl (hsq N)).trans ?_
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul' ((ENNReal.tsum_comp_le_tsum_of_injective (hinj n) _).trans (htail _)) le_rfl
    _ = (∑' n : ℕ, bsq_E a D n) * (B * (K * ENNReal.ofReal (a ^ (-(D - 2 * s₀))) * C)) := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun n => by ring
    _ ≤ (K * ENNReal.ofReal (a ^ (-D))) * (B * (K * ENNReal.ofReal (a ^ (-(D - 2 * s₀))) * C)) :=
        mul_le_mul' ((ENNReal.tsum_comp_le_tsum_of_injective Nat.cast_injective _).trans (htail _)) le_rfl
    _ = B * C * (K * K) * ENNReal.ofReal (a ^ (2 * s₀)) * ENNReal.ofReal (a ^ (-2 * D)) := by
        have e : ENNReal.ofReal (a ^ (-D)) * ENNReal.ofReal (a ^ (-(D - 2 * s₀))) =
            ENNReal.ofReal (a ^ (2 * s₀)) * ENNReal.ofReal (a ^ (-2 * D)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← Real.rpow_add ha0, ← Real.rpow_add ha0]
          congr 2; ring
        calc _ = B * C * (K * K) * (ENNReal.ofReal (a ^ (-D)) *
              ENNReal.ofReal (a ^ (-(D - 2 * s₀)))) := by ring
          _ = _ := by rw [e]; ring

end BarrierSq

section Barr
variable {Γ : Type*} [Group Γ] {S : Finset Γ} {μ : PMF Γ}

theorem barr_cs {α : Type*} (f g : α → ℝ≥0∞) :
    (∑' i, f i * g i) ^ 2 ≤ (∑' i, f i ^ 2) * ∑' i, g i ^ 2 := by
  have h1 : ∑' i, f i * g i ≤ ((∑' i, f i ^ 2) * ∑' i, g i ^ 2) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    refine (ENNReal.inner_le_Lp_mul_Lq s f g Real.HolderConjugate.two_two).trans ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    simp only [ENNReal.rpow_two]
    exact mul_le_mul' (ENNReal.sum_le_tsum s) (ENNReal.sum_le_tsum s)
  refine (pow_le_pow_left' h1 2).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

theorem barr_sup {α : Type*} (V F : α → ℝ≥0∞) (W : ℝ≥0∞) (hV : ∀ y, V y ^ 2 ≤ W) :
    (∑' y, V y * F y) ^ 2 ≤ W * (∑' y, F y) ^ 2 := by
  have h1 : ∀ y, V y ≤ W ^ (1 / 2 : ℝ) := by
    intro y
    have := ENNReal.rpow_le_rpow (hV y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one] at this
  have h2 : ∑' y, V y * F y ≤ W ^ (1 / 2 : ℝ) * ∑' y, F y := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun y => mul_le_mul' (h1 y) le_rfl
  refine (pow_le_pow_left' h2 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_two (x := W ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul]
  norm_num

theorem barr_two (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  have key : ∀ a b : ℝ≥0∞, a ≤ b → (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
    intro a b hab
    calc (a + b) ^ 2 ≤ (b + b) ^ 2 := pow_le_pow_left' (add_le_add_left hab b) 2
      _ = 4 * b ^ 2 := by ring
      _ ≤ 4 * (a ^ 2 + b ^ 2) := mul_le_mul' le_rfl le_add_self
  rcases le_total a b with hab | hab
  · exact key a b hab
  · rw [add_comm a b, add_comm (a ^ 2)]
    exact key b a hab

theorem barr_split (K Es Eb : Γ → Γ → ℝ≥0∞) (U : Γ → ℝ≥0∞) (x : Γ) (e : ℝ≥0∞)
    (h : ∀ z, U z ≠ 0 →
      e * K z x ≤ ∑' y, ∑' z', (K z y * Es y z' * K z' x + K z y * Eb y z')) :
    e * ∑' z, U z * K z x ≤ ∑' z', (∑' y, (∑' z, U z * K z y) * Es y z') * K z' x +
      ∑' y, (∑' z, U z * K z y) * ∑' z', Eb y z' := by
  have h1 : e * ∑' z, U z * K z x ≤ ∑' z, ∑' y, ∑' z', U z * (K z y * Es y z' * K z' x) +
      ∑' z, ∑' y, ∑' z', U z * (K z y * Eb y z') := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun z => ?_
    by_cases hz : U z = 0
    · simp [hz]
    · calc e * (U z * K z x) = U z * (e * K z x) := by ring
        _ ≤ U z * ∑' y, ∑' z', (K z y * Es y z' * K z' x + K z y * Eb y z') :=
          mul_le_mul' le_rfl (h z hz)
        _ = _ := by simp only [ENNReal.tsum_add, mul_add, ENNReal.tsum_mul_left]
  refine h1.trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · simp only [← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    conv_rhs => rw [ENNReal.tsum_comm]
    refine tsum_congr fun y => ?_
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun z' => tsum_congr fun z => by ring
  · rw [ENNReal.tsum_comm]
    refine tsum_congr fun y => ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun z => ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_assoc]

theorem barr_V (K : Γ → Γ → ℝ≥0∞) (U W W' : Γ → ℝ≥0∞) (hW : ∀ z, W z * W' z = 1) (y : Γ) :
    (∑' z, U z * K z y) ^ 2 ≤ (∑' z, U z ^ 2 * W z ^ 2) *
      ∑' z, (if U z = 0 then 0 else K z y * W' z) ^ 2 := by
  refine le_trans (le_of_eq ?_) ((barr_cs (fun z => U z * W z)
    (fun z => if U z = 0 then 0 else K z y * W' z)).trans (le_of_eq ?_))
  · congr 1
    refine tsum_congr fun z => ?_
    by_cases hz : U z = 0
    · simp [hz]
    · rw [if_neg hz]
      calc U z * K z y = U z * K z y * (W z * W' z) := by rw [hW, mul_one]
        _ = _ := by ring
  · simp only [mul_pow]

theorem barr_small (K Es : Γ → Γ → ℝ≥0∞) (U W W' Wi k : Γ → ℝ≥0∞) (hW : ∀ z, W z * W' z = 1)
    (hs : ∀ y z', Es y z' * W z' ≤ Wi y * k (y⁻¹ * z')) {H : ℝ≥0∞}
    (hH : ∑' z, ∑' y, (if U z = 0 then 0 else K z y * W' z) ^ 2 * Wi y ^ 2 ≤ H) :
    ∑' z', (∑' y, (∑' z, U z * K z y) * Es y z') ^ 2 * W z' ^ 2 ≤
      (∑' s, k s) ^ 2 * ((∑' z, U z ^ 2 * W z ^ 2) * H) := by
  calc ∑' z', (∑' y, (∑' z, U z * K z y) * Es y z') ^ 2 * W z' ^ 2
      ≤ ∑' z', (∑' y, ((∑' z, U z * K z y) * Wi y) * k (y⁻¹ * z')) ^ 2 := by
        refine ENNReal.tsum_le_tsum fun z' => ?_
        rw [← mul_pow, ← ENNReal.tsum_mul_right]
        refine pow_le_pow_left' (ENNReal.tsum_le_tsum fun y => ?_) 2
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul' le_rfl (hs y z')
    _ ≤ (∑' s, k s) ^ 2 * ∑' y, ((∑' z, U z * K z y) * Wi y) ^ 2 := bar_conv _ _
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (le_trans ?_ (mul_le_mul' le_rfl hH))
        rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun y => ?_
        rw [mul_pow, ENNReal.tsum_mul_right, ← mul_assoc]
        exact mul_le_mul' (barr_V K U W W' hW y) le_rfl

/-- The clamp used on one slot. -/
noncomputable def barr_c (η t : ℝ) : ℝ := min (max t 0) η

theorem barr_c_zero {η t : ℝ} (hη : 0 < η) (ht : t ≤ 0) : barr_c η t = 0 := by
  rw [barr_c, max_eq_right ht, min_eq_left hη.le]

theorem barr_c_top {η t : ℝ} (ht : η ≤ t) : barr_c η t = η :=
  min_eq_right (ht.trans (le_max_left _ _))

theorem barr_c_diff {η : ℝ} (hη : 0 < η) (s t : ℝ) :
    |barr_c η s - barr_c η t| ≤ |s - t| ∧ |barr_c η s - barr_c η t| ≤ η := by
  constructor
  · refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  · have h1 : ∀ s, 0 ≤ barr_c η s ∧ barr_c η s ≤ η := fun s =>
      ⟨le_min (le_max_right _ _) hη.le, min_le_right _ _⟩
    rw [abs_le]
    constructor <;> linarith [h1 s, h1 t, (h1 s).1, (h1 s).2, (h1 t).1, (h1 t).2]

/-- Decay from every weighted `ℓ²` function supported on `ψ ≤ ℓ` to the target `x`. -/
def barr_claim (S : Finset Γ) (μ : PMF Γ) (D : Set Γ) (r : ℝ≥0∞) (a : ℝ) (p x : Γ) (ψ : Γ → ℝ)
    (ℓ : ℝ) (c : ℝ≥0∞) : Prop :=
  ∀ U : Γ → ℝ≥0∞, (∀ z, U z ≠ 0 → ψ z ≤ ℓ) →
    (∑' z, U z * bK μ D r z x) ^ 2 ≤ c * ∑' z, U z ^ 2 * ENNReal.ofReal (a ^ (geo_d S p z / 2)) ^ 2

theorem barr_W {a : ℝ} (ha : 1 < a) (t : ℝ) :
    ENNReal.ofReal (a ^ (t / 2)) * ENNReal.ofReal (a ^ (-(t / 2))) = 1 ∧
    ENNReal.ofReal (a ^ (t / 2)) ^ 2 = ENNReal.ofReal (a ^ t) ∧
    ENNReal.ofReal (a ^ (-(t / 2))) ^ 2 = ENNReal.ofReal (a ^ (-t)) := by
  have ha0 : 0 < a := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ha0, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  · rw [← ENNReal.ofReal_pow (by positivity), sq, ← Real.rpow_add ha0, add_halves]
  · rw [← ENNReal.ofReal_pow (by positivity), sq, ← Real.rpow_add ha0, ← neg_add, add_halves]

theorem barr_base {D : Set Γ} {r : ℝ≥0∞} {a : ℝ} (ha : 1 < a) (p x : Γ) (ψ : Γ → ℝ) {CE : ℝ≥0∞}
    (hEnd : ∀ u, ∑' y, Gr μ r (y⁻¹ * u) ^ 2 * ENNReal.ofReal (a ^ (-geo_d S p y)) ≤ CE) (ℓ : ℝ) :
    barr_claim S μ D r a p x ψ ℓ CE := by
  intro U _
  refine (barr_V (bK μ D r) U _ (fun z => ENNReal.ofReal (a ^ (-(geo_d S p z / 2))))
    (fun z => (barr_W ha (geo_d S p z)).1) x).trans ?_
  rw [mul_comm]
  refine mul_le_mul' (le_trans (ENNReal.tsum_le_tsum fun z => ?_) (hEnd x)) le_rfl
  by_cases hz : U z = 0
  · simp [hz]
  · rw [if_neg hz, mul_pow, (barr_W ha (geo_d S p z)).2.2]
    exact mul_le_mul' (pow_le_pow_left' (bar_le_Gr D r z x) 2) le_rfl

theorem barr_step {D : Set Γ} {r G CE HS BB : ℝ≥0∞} {a C₀ C₁ η D₀ : ℝ} (ha : 1 < a) (hC₀ : 0 < C₀)
    (hη : 0 < η) (p x : Γ) (ψ : Γ → ℝ) (hG : ∀ z, Gr μ r z ≤ G)
    (hEnd : ∀ u, ∑' y, Gr μ r (y⁻¹ * u) ^ 2 * ENNReal.ofReal (a ^ (-geo_d S p y)) ≤ CE)
    (hHS : ∑' z, ∑' y, {q : Γ × Γ | D₀ ≤ geo_d S p q.1 ∧ D₀ ≤ geo_d S p q.2 ∧
        gp S (p⁻¹ * q.1) (p⁻¹ * q.2) ≤ C₁}.indicator
        (fun q => ENNReal.ofReal (a ^ (-geo_d S p q.1)) * ENNReal.ofReal (a ^ (-geo_d S p q.2)) *
          Gr μ r (q.1⁻¹ * q.2) ^ 2) (z, y) ≤ HS)
    (hBB : ∑' y, ∑' z, {q : Γ × Γ | D₀ ≤ geo_d S p q.1 ∧
        geo_d S p q.1 - C₁ ≤ geo_d S q.1 q.2}.indicator (fun q => μ (q.1⁻¹ * q.2)) (y, z) ≤ BB)
    (hD : ∀ y, y ∉ D → D₀ ≤ geo_d S p y)
    (hgp : ∀ y z, gp S (p⁻¹ * y) (p⁻¹ * z) = (geo_d S p y + geo_d S p z - geo_d S y z) / 2)
    (htri : ∀ y z, geo_d S p y ≤ geo_d S p z + geo_d S y z)
    (hψ : ∀ y z, |ψ z - ψ y| ≤ C₀ * a ^ (-gp S (p⁻¹ * y) (p⁻¹ * z)))
    (hsep : ∀ y z, η ≤ |ψ z - ψ y| → gp S (p⁻¹ * y) (p⁻¹ * z) ≤ C₁)
    {ℓ : ℝ} {c : ℝ≥0∞} (hx : ℓ + 3 * η ≤ ψ x) (hc : barr_claim S μ D r a p x ψ (ℓ + 4 * η) c) :
    barr_claim S μ D r a p x ψ ℓ (4 * (ENNReal.ofReal η ^ 2)⁻¹ *
      (c * ((ENNReal.ofReal C₀ * r * ∑' s, μ s * ENNReal.ofReal (a ^ (1 / 2 * (wordLength S s : ℝ)))) ^ 2
        * HS) + CE * (BB * (r * ENNReal.ofReal η * G)) ^ 2)) := by
  classical
  intro U hU
  have ha0 : 0 < a := by linarith
  set e := ENNReal.ofReal η with he
  have he0 : e ≠ 0 := by rw [he]; simpa using hη
  have het : e ≠ ⊤ := ENNReal.ofReal_ne_top
  set K := bK μ D r with hK
  set φ : Γ → ℝ := fun y => barr_c η (ψ y - (ℓ + 2 * η)) with hφ
  set Δ : Γ → Γ → ℝ≥0∞ := fun y z => ENNReal.ofReal |φ z - φ y| with hΔ
  set Es : Γ → Γ → ℝ≥0∞ := fun y z =>
    if y ∉ D ∧ geo_d S y z < geo_d S p y - C₁ then r * μ (y⁻¹ * z) * Δ y z else 0 with hEs
  set Eb : Γ → Γ → ℝ≥0∞ := fun y z => {q : Γ × Γ | D₀ ≤ geo_d S p q.1 ∧
        geo_d S p q.1 - C₁ ≤ geo_d S q.1 q.2}.indicator (fun q => μ (q.1⁻¹ * q.2)) (y, z) *
        (r * e * G) with hEb
  set W : Γ → ℝ≥0∞ := fun z => ENNReal.ofReal (a ^ (geo_d S p z / 2)) with hW
  set W' : Γ → ℝ≥0∞ := fun z => ENNReal.ofReal (a ^ (-(geo_d S p z / 2))) with hW'
  set k : Γ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal C₀ * r * (μ s * ENNReal.ofReal (a ^ (1 / 2 * (wordLength S s : ℝ)))) with hk
  set Wi : Γ → ℝ≥0∞ := fun y => if y ∉ D ∧ ℓ + η ≤ ψ y then W' y else 0 with hWi
  have hWW : ∀ z, W z * W' z = 1 := fun z => (barr_W ha (geo_d S p z)).1
  have hW2 : ∀ z, W' z ^ 2 = ENNReal.ofReal (a ^ (-geo_d S p z)) :=
    fun z => (barr_W ha (geo_d S p z)).2.2
  have hsm : ∀ y z, geo_d S y z < geo_d S p y - C₁ → |ψ z - ψ y| < η := by
    intro y z hyz
    by_contra hcon
    have h1 := hsep y z (not_lt.1 hcon)
    rw [hgp] at h1
    linarith [htri y z]
  -- what a small edge with nonzero increment knows
  have hne : ∀ y z, Es y z ≠ 0 → y ∉ D ∧ ℓ + η ≤ ψ y ∧ ψ z ≤ ℓ + 4 * η := by
    intro y z hyz
    simp only [hEs] at hyz
    split_ifs at hyz with hcase
    · have h1 := abs_lt.1 (hsm y z hcase.2)
      have h2 : φ z ≠ φ y := by
        intro h3
        apply hyz
        simp [hΔ, h3]
      refine ⟨hcase.1, ?_, ?_⟩
      · by_contra hcon
        push Not at hcon
        apply h2
        simp only [hφ]
        rw [barr_c_zero hη (by linarith), barr_c_zero hη (by linarith)]
      · by_contra hcon
        push Not at hcon
        apply h2
        simp only [hφ]
        rw [barr_c_top (by linarith), barr_c_top (by linarith)]
    · exact absurd rfl hyz
  have h1 : ∀ z, U z ≠ 0 →
      e * K z x ≤ ∑' y, ∑' z', (K z y * Es y z' * K z' x + K z y * Eb y z') := by
    intro z hz
    have hz' := hU z hz
    have hp := bar_path (μ := μ) D r (fun y => ENNReal.ofReal (φ y)) Δ (by
      intro y z
      rw [hΔ, ← ENNReal.ofReal_add]
      · refine ENNReal.ofReal_le_ofReal ?_
        linarith [le_abs_self (φ z - φ y)]
      · exact le_min (le_max_right _ _) hη.le
      · exact abs_nonneg _) z x
    have e1 : φ x = η := barr_c_top (by linarith)
    have e2 : φ z = 0 := barr_c_zero hη (by linarith)
    simp only [e1, e2, ENNReal.ofReal_zero, zero_mul, zero_add] at hp
    refine hp.trans (ENNReal.tsum_le_tsum fun y => ENNReal.tsum_le_tsum fun z' => ?_)
    by_cases hy : y ∈ D
    · have : bK μ D r z y = 0 := bar_zero D r z y (Or.inr hy)
      rw [this]; simp
    by_cases hd : geo_d S y z' < geo_d S p y - C₁
    · have : Es y z' = r * μ (y⁻¹ * z') * Δ y z' := by
        simp only [hEs]; rw [if_pos ⟨hy, hd⟩]
      rw [this]
      exact le_self_add
    · have : Eb y z' = μ (y⁻¹ * z') * (r * e * G) := by
        simp only [hEb]
        rw [Set.indicator_of_mem]
        exact ⟨hD y hy, not_lt.1 hd⟩
      rw [this]
      refine le_trans ?_ le_add_self
      have g1 : Δ y z' ≤ e := ENNReal.ofReal_le_ofReal (barr_c_diff hη _ _).2
      have g2 : bK μ D r z' x ≤ G := (bar_le_Gr D r z' x).trans (hG _)
      calc bK μ D r z y * (r * μ (y⁻¹ * z') * Δ y z') * bK μ D r z' x
          ≤ bK μ D r z y * (r * μ (y⁻¹ * z') * e) * G := by gcongr
        _ = _ := by rw [hK]; ring
  have h2 := barr_split K Es Eb U x e h1
  -- the small part
  have h3 : (∑' z', (∑' y, (∑' z, U z * K z y) * Es y z') * K z' x) ^ 2 ≤
      c * ((∑' s, k s) ^ 2 * ((∑' z, U z ^ 2 * W z ^ 2) * HS)) := by
    refine (hc (fun z' => ∑' y, (∑' z, U z * K z y) * Es y z') ?_).trans
      (mul_le_mul' le_rfl (barr_small K Es U W W' Wi k hWW ?_ ?_))
    · intro z' hz'
      have : ∃ y, Es y z' ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hz'
        simp [hcon]
      obtain ⟨y, hy⟩ := this
      exact (hne y z' hy).2.2
    · intro y z'
      by_cases hy : Es y z' = 0
      · simp [hy]
      · have h4 := hne y z' hy
        have h5 : Wi y = W' y := by simp only [hWi]; rw [if_pos ⟨h4.1, h4.2.1⟩]
        have h6 : Es y z' ≤ r * μ (y⁻¹ * z') * Δ y z' := by
          simp only [hEs]; split_ifs
          · exact le_rfl
          · exact bot_le
        have h7 : Δ y z' ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (a ^ (-gp S (p⁻¹ * y) (p⁻¹ * z'))) := by
          rw [← ENNReal.ofReal_mul hC₀.le]
          refine ENNReal.ofReal_le_ofReal ((barr_c_diff hη _ _).1.trans (le_trans (le_of_eq ?_) (hψ y z')))
          congr 1; ring
        have h8 : ENNReal.ofReal (a ^ (-gp S (p⁻¹ * y) (p⁻¹ * z'))) * W z' =
            W' y * ENNReal.ofReal (a ^ (1 / 2 * (wordLength S (y⁻¹ * z') : ℝ))) := by
          simp only [hW, hW']
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← Real.rpow_add ha0, ← Real.rpow_add ha0, hgp]
          congr 2
          simp only [geo_d]; ring
        rw [h5]
        calc Es y z' * W z' ≤ r * μ (y⁻¹ * z') * (ENNReal.ofReal C₀ *
              ENNReal.ofReal (a ^ (-gp S (p⁻¹ * y) (p⁻¹ * z')))) * W z' := by gcongr; exact h6.trans (by gcongr)
          _ = r * μ (y⁻¹ * z') * ENNReal.ofReal C₀ *
              (ENNReal.ofReal (a ^ (-gp S (p⁻¹ * y) (p⁻¹ * z'))) * W z') := by ring
          _ = _ := by rw [h8]; simp only [hk]; ring
    · refine le_trans (ENNReal.tsum_le_tsum fun z => ENNReal.tsum_le_tsum fun y => ?_) hHS
      by_cases hz : U z = 0
      · simp [hz]
      rw [if_neg hz]
      by_cases hy : y ∉ D ∧ ℓ + η ≤ ψ y
      · by_cases hzD : z ∈ D
        · have : K z y = 0 := bar_zero D r z y (Or.inl hzD)
          simp [this]
        · have h5 : Wi y = W' y := by simp only [hWi]; rw [if_pos hy]
          rw [Set.indicator_of_mem, h5, mul_pow, hW2, hW2]
          · have h6 : K z y ≤ Gr μ r (z⁻¹ * y) := bar_le_Gr D r z y
            calc _ ≤ Gr μ r (z⁻¹ * y) ^ 2 * ENNReal.ofReal (a ^ (-geo_d S p z)) *
                  ENNReal.ofReal (a ^ (-geo_d S p y)) := by gcongr
              _ = _ := by ring
          · refine ⟨hD z hzD, hD y hy.1, hsep z y ?_⟩
            have := hU z hz
            exact (by linarith [hy.2] : η ≤ ψ y - ψ z).trans (le_abs_self _)
      · have h5 : Wi y = 0 := by simp only [hWi]; rw [if_neg hy]
        simp [h5]
  -- the big part
  have h4 : (∑' y, (∑' z, U z * K z y) * ∑' z', Eb y z') ^ 2 ≤
      (CE * ∑' z, U z ^ 2 * W z ^ 2) * (BB * (r * e * G)) ^ 2 := by
    refine (barr_sup _ _ _ fun y => barr_base (D := D) ha p y ψ hEnd (ℓ := ℓ) U hU).trans ?_
    refine mul_le_mul' le_rfl (pow_le_pow_left' ?_ 2)
    simp only [hEb, ENNReal.tsum_mul_right]
    exact mul_le_mul' hBB le_rfl
  have hks : ∑' s, k s = ENNReal.ofReal C₀ * r *
      ∑' s, μ s * ENNReal.ofReal (a ^ (1 / 2 * (wordLength S s : ℝ))) := by
    simp only [hk, ENNReal.tsum_mul_left]
  have h5 : e ^ 2 * (∑' z, U z * K z x) ^ 2 ≤ 4 * (c * ((∑' s, k s) ^ 2 * HS) +
      CE * (BB * (r * e * G)) ^ 2) * ∑' z, U z ^ 2 * W z ^ 2 := by
    rw [← mul_pow]
    refine (pow_le_pow_left' h2 2).trans ((barr_two _ _).trans ?_)
    refine (mul_le_mul' le_rfl (add_le_add h3 h4)).trans (le_of_eq ?_)
    ring
  have he2 : e ^ 2 ≠ 0 := pow_ne_zero _ he0
  have he2t : e ^ 2 ≠ ⊤ := ENNReal.pow_ne_top het
  rw [← hks]
  calc (∑' z, U z * K z x) ^ 2 = (e ^ 2)⁻¹ * (e ^ 2 * (∑' z, U z * K z x) ^ 2) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel he2 he2t, one_mul]
    _ ≤ (e ^ 2)⁻¹ * _ := mul_le_mul' le_rfl h5
    _ = _ := by ring

theorem barr_iter (P : ℝ → ℝ≥0∞ → Prop) (hmono : ∀ ℓ c c', c ≤ c' → P ℓ c → P ℓ c')
    {A B E t : ℝ≥0∞} (ht : t ≤ 1) (s : ℝ) (N : ℕ) (hbase : ∀ ℓ, P ℓ E)
    (hstep : ∀ i : ℕ, i < N → ∀ c, P (i * s + s) c → P (i * s) (A * (c * t) + B * t ^ N)) :
    ∀ j ≤ N, P ((N - j : ℕ) * s) ((fun c => A * c + B)^[j] E * t ^ j) := by
  intro j
  induction j with
  | zero => intro _; simpa using hbase _
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hstep (N - (j + 1)) (by omega) _ (by
      have : ((N - j : ℕ) : ℝ) = ((N - (j + 1) : ℕ) : ℝ) + 1 := by
        rw [show N - j = N - (j + 1) + 1 by omega]; push_cast; ring
      rw [this, add_mul, one_mul] at h1
      exact h1)
    refine hmono _ _ _ ?_ h2
    rw [Function.iterate_succ_apply', add_mul]
    refine add_le_add (le_of_eq (by ring)) (mul_le_mul' le_rfl ?_)
    exact pow_le_pow_right_of_le_one' ht hj

theorem barr_iter_top {A B E : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hE : E ≠ ⊤) (j : ℕ) :
    (fun c => A * c + B)^[j] E ≠ ⊤ := by
  induction j with
  | zero => exact hE
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hA ih, hB⟩

theorem barr_gp (p y z : Γ) :
    gp S (p⁻¹ * y) (p⁻¹ * z) = (geo_d S p y + geo_d S p z - geo_d S y z) / 2 := by
  rw [geo_gp_d, geo_d_mul]
  simp [geo_d]

theorem barr_prefix (h : Geo S) {δ ε : ℝ} (hδ : geo_hyp S δ) (hε : 0 < ε) (hε' : ε < 1 / 4) (x : Γ) :
    ∃ p, geo_d S p 1 ≤ wordLength S x ∧ gp S (p⁻¹ * x) (p⁻¹ * 1) = 0 ∧
      ∀ y, y ∉ good S ε x → ε * wordLength S x - δ - 1 ≤ geo_d S p y := by
  obtain ⟨h0, -, h3⟩ := hδ
  have hm : (0 : ℝ) ≤ wordLength S x := Nat.cast_nonneg _
  have hm2 : 0 ≤ (1 - 2 * ε) * wordLength S x := mul_nonneg (by linarith) hm
  have hn := Nat.floor_le hm2
  have hn' := Nat.lt_floor_add_one ((1 - 2 * ε) * (wordLength S x : ℝ))
  have hem : 0 ≤ ε * wordLength S x := mul_nonneg hε.le hm
  obtain ⟨p, hp, hpx⟩ := geo_prefix h x ⌊(1 - 2 * ε) * (wordLength S x : ℝ)⌋₊ (by
    rw [← geo_wl_d]; linarith)
  rw [← geo_wl_d] at hpx
  have hp1 := geo_d_comm h p 1
  refine ⟨p, by linarith, ?_, fun y hy => ?_⟩
  · rw [barr_gp, geo_d_comm h x 1, ← geo_wl_d]; linarith
  · by_contra hcon
    push Not at hcon
    apply hy
    have t1 := geo_d_tri h 1 p y
    have t2 := geo_d_tri h 1 y p
    rw [geo_d_comm h y p] at t2
    have t3 := geo_d_nonneg (S := S) p y
    refine ⟨?_, ?_⟩
    · rw [geo_wl_d y]; linarith
    · have := h3 ((1 - 3 * ε) * wordLength S x + δ) x p y (by
        rw [geo_gp_d, geo_d_comm h x p, ← geo_wl_d x]; linarith) (by
        rw [geo_gp_d]; linarith)
      linarith

theorem barrier (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x)
    (hexp : ∀ b : ℝ, 0 ≤ b → Summable (fun x : Γ => Real.exp (b * wordLength S x) * (μ x).toReal))
    {X : Type*} [MetricSpace X] {a : ℝ} {ι : Γ → X} (ha : 1 < a)
    (hι : IsVisualCompactification S a ι) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (M : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x : Γ, 0 < wordLength S x →
      ∑' n, kwalk μ (good S ε x) n x * R μ ^ n ≤ C * ENNReal.ofReal (Real.exp (-M * wordLength S x)) := by
  classical
  have ha0 : 0 < a := by linarith
  have hla : 0 < Real.log a := Real.log_pos ha
  obtain ⟨δ, hδ⟩ := geo_exists_hyp h
  obtain ⟨hinj, -, C₀, hC₀, hvis⟩ := hι
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((2 * M / Real.log a + 1) / (2 * ε))
  obtain ⟨N, hN⟩ : ∃ N, N = N₀ + 1 := ⟨_, rfl⟩
  have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
  have hNM : 2 * M + Real.log a ≤ 2 * ε * N * Real.log a := by
    have h1 : (2 * M / Real.log a + 1) / (2 * ε) ≤ N := hN₀.trans (by rw [hN]; push_cast; linarith)
    rw [div_le_iff₀ (by positivity), div_add_one hla.ne', div_le_iff₀ hla] at h1
    linarith
  have hC₀' : 0 < C₀ := by linarith
  obtain ⟨η, hη⟩ : ∃ η, η = 1 / (4 * N * C₀) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηN : 4 * N * η = 1 / C₀ := by rw [hη]; field_simp
  obtain ⟨CH, hCH, hHS⟩ := bar_HS h hne hgen hsym ha (Real.logb a (C₀ / η))
  obtain ⟨CE, hCE, hEnd⟩ := bar_end h hne hgen hsym ha
  obtain ⟨CB, hCB, hBig⟩ := bar_big h hexp (Real.logb a (C₀ / η))
    (M := N * Real.log a) (by positivity)
  have hκ := bar_moment (S := S) hexp ha (b := 1 / 2) (by norm_num)
  obtain ⟨-, hR, -⟩ := R_facts hgen hsym
  have hG := Gr_ne_top h hne hgen hsym
  set r := R μ with hr
  set G := Gr μ r 1 with hGdef
  have hGt : G ≠ ⊤ := (hG 1).2
  set κ := ∑' s, μ s * ENNReal.ofReal (a ^ (1 / 2 * (wordLength S s : ℝ))) with hκdef
  set e := ENNReal.ofReal η with he
  have he0 : e ≠ 0 := by rw [he]; simpa using hη0
  have het : e ≠ ⊤ := ENNReal.ofReal_ne_top
  set lam := ENNReal.ofReal (a ^ (2 * (δ + 1))) with hlam
  have hlamt : lam ≠ ⊤ := ENNReal.ofReal_ne_top
  have hei : (e ^ 2)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ he0)
  have h4t : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  set A := 4 * (e ^ 2)⁻¹ * ((ENNReal.ofReal C₀ * r * κ) ^ 2 * (CH * lam)) with hA
  set B := 4 * (e ^ 2)⁻¹ * (CE * (CB * (r * e * G)) ^ 2 * lam ^ N) with hB
  have hAt : A ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top h4t hei) (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR) hκ))
      (ENNReal.mul_ne_top hCH hlamt))
  have hBt : B ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top h4t hei) (ENNReal.mul_ne_top (ENNReal.mul_ne_top hCE
      (ENNReal.pow_ne_top (ENNReal.mul_ne_top hCB (ENNReal.mul_ne_top (ENNReal.mul_ne_top hR het) hGt))))
      (ENNReal.pow_ne_top hlamt))
  set Z := (fun c => A * c + B)^[N] CE with hZ
  have hZt : Z ≠ ⊤ := barr_iter_top hAt hBt hCE N
  refine ⟨Z + 1, ENNReal.add_ne_top.2 ⟨hZt, ENNReal.one_ne_top⟩, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = wordLength S x := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast hx
  obtain ⟨p, hp1, hpx, hpD⟩ := barr_prefix h hδ hε hε' x
  rw [← hm] at hp1 hpD ⊢
  set D := good S ε x with hD
  set t := ENNReal.ofReal (a ^ (-2 * (ε * m))) with ht
  have ht1 : t ≤ 1 := by
    rw [ht, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos ha.le ?_)
    have := mul_pos hε hm0
    linarith
  have hlt : ENNReal.ofReal (a ^ (-2 * (ε * m - δ - 1))) = lam * t := by
    rw [hlam, ht, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ha0]
    congr 2; ring
  have hlt2 : ENNReal.ofReal (Real.exp (-(N * Real.log a) * (ε * m - δ - 1))) ^ 2 = (lam * t) ^ N := by
    rw [← hlt, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [Real.rpow_def_of_pos ha0, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  set ψ : Γ → ℝ := fun y => dist (ι (p⁻¹ * y)) (ι (p⁻¹ * 1)) with hψ
  have hψd : ∀ y z, |ψ z - ψ y| ≤ C₀ * a ^ (-gp S (p⁻¹ * y) (p⁻¹ * z)) := by
    intro y z
    refine (abs_dist_sub_le _ _ _).trans ?_
    rw [dist_comm]
    exact geo_dist_le ha hC₀ hvis _ _ _ le_rfl
  have hsep : ∀ y z, η ≤ |ψ z - ψ y| → gp S (p⁻¹ * y) (p⁻¹ * z) ≤ Real.logb a (C₀ / η) := by
    intro y z hyz
    have h1 := hyz.trans (hψd y z)
    rw [Real.le_logb_iff_rpow_le ha (by positivity), le_div_iff₀ hη0]
    rw [Real.rpow_neg ha0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h1
    linarith
  have hψx : 1 / C₀ ≤ ψ x := by
    have hx1 : p⁻¹ * x ≠ p⁻¹ * 1 := by
      intro hcon
      have := mul_left_cancel hcon
      rw [this] at hx
      have h1 := geo_wl_d (S := S) (1 : Γ)
      rw [geo_d_self] at h1
      have h2 : wordLength S (1 : Γ) = 0 := by exact_mod_cast h1
      omega
    have h1 := (hvis _ _ hx1).1
    have h2 : gromovProduct S 1 (p⁻¹ * x) (p⁻¹ * 1) = 0 := hpx
    rwa [h2, neg_zero, Real.rpow_zero] at h1
  have key := barr_iter (barr_claim S μ D r a p x ψ) (fun ℓ c c' hc hP U hU =>
      (hP U hU).trans (mul_le_mul' hc le_rfl)) (A := A) (B := B) (E := CE) ht1 (4 * η) N
    (fun ℓ => barr_base ha p x ψ (fun u => (hEnd p u).2) ℓ) (by
      intro i hi c hc
      have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      have hs := barr_step (D := D) (D₀ := ε * m - δ - 1) ha hC₀' hη0 p x ψ (fun z => (hG z).1)
        (fun u => (hEnd p u).2) (hHS p (ε * m - δ - 1)) (hBig p (ε * m - δ - 1)) hpD (barr_gp p)
        (fun y z => by
          have := geo_d_tri h p z y
          rwa [geo_d_comm h z y] at this) hψd hsep
        (ℓ := i * (4 * η)) (by
          have : ((i : ℝ) + 1) * (4 * η) ≤ N * (4 * η) := by gcongr
          linarith) hc
      refine fun U hU => (hs U hU).trans (mul_le_mul' (le_of_eq ?_) le_rfl)
      change 4 * (e ^ 2)⁻¹ * (c * ((ENNReal.ofReal C₀ * r * κ) ^ 2 *
        (CH * ENNReal.ofReal (a ^ (-2 * (ε * m - δ - 1))))) + CE * (CB * ENNReal.ofReal
        (Real.exp (-(N * Real.log a) * (ε * m - δ - 1))) * (r * e * G)) ^ 2) = _
      rw [mul_right_comm CB, mul_pow (CB * (r * e * G)), hlt, hlt2, hA, hB, mul_pow lam]
      generalize (e ^ 2)⁻¹ = f
      ring) N le_rfl
  rw [Nat.sub_self, Nat.cast_zero, zero_mul] at key
  have h1 := key (fun z => if z = 1 then 1 else 0) (by
    intro z hz
    have : z = 1 := by by_contra hcon; exact hz (if_neg hcon)
    rw [this]; simp [hψ])
  rw [tsum_eq_single 1 (by intro z hz; simp [hz]), tsum_eq_single 1 (by intro z hz; simp [hz]),
    if_pos rfl, one_mul, one_pow, one_mul, (barr_W ha _).2.1, ← hZ] at h1
  have h2 : ∑' n, kwalk μ D n x * r ^ n = bK μ D r 1 x := by
    simp only [bar_kwalk]; rfl
  rw [h2]
  have h3 : t ^ N * ENNReal.ofReal (a ^ geo_d S p 1) ≤ ENNReal.ofReal (Real.exp (-M * m)) ^ 2 := by
    rw [ht, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_def_of_pos ha0, Real.rpow_def_of_pos ha0, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 := mul_le_mul_of_nonneg_left hp1 hla.le
    have h6 := mul_le_mul_of_nonneg_right hNM hm0.le
    push_cast
    linarith
  have h4 : bK μ D r 1 x ^ 2 ≤ ((Z + 1) * ENNReal.ofReal (Real.exp (-M * m))) ^ 2 := by
    refine h1.trans ?_
    rw [mul_assoc, mul_pow]
    refine mul_le_mul' ?_ h3
    calc Z ≤ Z + 1 := le_self_add
      _ = (Z + 1) * 1 := (mul_one _).symm
      _ ≤ (Z + 1) * (Z + 1) := mul_le_mul' le_rfl le_add_self
      _ = (Z + 1) ^ 2 := (sq _).symm
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h4

end Barr

section FinWalk
variable {Γ : Type*} [Group Γ] {S : Finset Γ} {μ : PMF Γ} {ν : PMF ℕ}

theorem fin_mean (hν : HasSum (fun k : ℕ => (k : ℝ) * (ν k).toReal) (spectralRadius μ)⁻¹) :
    ∑' k : ℕ, (k : ℝ≥0∞) * ν k = R μ := by
  rw [R, ← hν.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hν.summable]
  refine tsum_congr fun k => ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

theorem fin_lam (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x)
    (hν : HasSum (fun k : ℕ => (k : ℝ) * (ν k).toReal) (spectralRadius μ)⁻¹) (Q n : ℕ) (w : Γ) :
    lamQ ν Q ^ n * walkLaw μ n w ≤ 1 := by
  refine le_trans ?_ (walk_le hgen hsym n w)
  rw [mul_comm]
  refine mul_le_mul' le_rfl (pow_le_pow_left' ?_ n)
  rw [← fin_mean hν]
  refine ENNReal.tsum_le_tsum fun k => mul_le_mul' ?_ le_rfl
  exact_mod_cast min_le_left k Q

theorem fin_kwalk_le (D : Set Γ) (n : ℕ) (x : Γ) : kwalk μ D n x ≤ walkLaw μ n x := by
  classical
  induction n generalizing x with
  | zero =>
    rw [kwalk]
    split_ifs with h
    · simp [walkLaw, h.1]
    · exact bot_le
  | succ n ih =>
    rw [kwalk, walk_aux_succ]
    split_ifs
    · exact bot_le
    · rw [← ((Equiv.inv Γ).trans (Equiv.mulLeft x)).tsum_eq (fun z => walkLaw μ n z * μ (z⁻¹ * x))]
      refine ENNReal.tsum_le_tsum fun s => ?_
      simpa using mul_le_mul' (ih (x * s⁻¹)) (le_refl (μ s))

theorem fin_H_nonneg (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) :
    0 ≤ greenGrowth S μ (spectralRadius μ)⁻¹ := by
  have h0 := (inv_pos.2 (R_facts hgen hsym).2.2).le
  rw [greenGrowth, Filter.limsup_eq]
  refine Real.sInf_nonneg fun c hc => ?_
  obtain ⟨n, hn⟩ := Filter.Eventually.exists hc
  refine le_trans (Real.rpow_nonneg (tsum_nonneg fun x => tsum_nonneg fun n => ?_) _) hn
  exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg h0 n)

theorem fin_tsum_spheres (S : Finset Γ) (f : Γ → ℝ≥0∞) :
    ∑' x, f x = ∑' m : ℕ, ∑' x : {x : Γ // wordLength S x = m}, f x := by
  rw [← (Equiv.sigmaFiberEquiv (wordLength S)).tsum_eq f, ENNReal.tsum_sigma']
  rfl

theorem fin_geom {g : ℕ → ℝ≥0∞} {K c : ℝ≥0∞} (hg : ∀ m, g m ≠ ⊤) (hK : K ≠ ⊤) (hc : c < 1)
    (h : ∀ᶠ m in atTop, g m ≤ K * c ^ m) : ∑' m, g m ≠ ⊤ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  rw [← (ENNReal.summable (f := fun m => g (m + N))).sum_add_tsum_nat_add']
  refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun i _ => hg i, ?_⟩
  refine ne_top_of_le_ne_top (b := K * (1 - c)⁻¹) ?_ ?_
  · exact ENNReal.mul_ne_top hK (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hc).ne')
  · rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun m => (hN (m + N) (Nat.le_add_left _ _)).trans ?_
    exact mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' hc.le (Nat.le_add_right _ _))

omit [Group Γ] in
theorem fin_suffix {m : List ℕ → ℕ × Γ} {u v : List ℕ} (hu : isVertex m u) (hv : v <:+ u) :
    isVertex m v := by
  induction u with
  | nil => rw [List.suffix_nil.1 hv]; trivial
  | cons i u ih =>
    rcases List.suffix_cons_iff.1 hv with rfl | h
    · exact hu
    · exact ih hu.1 h

end FinWalk

section FinTree
variable {Γ : Type*} [Group Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Countable Γ]
  {S : Finset Γ} {μ : PMF Γ} {ν : PMF ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {marks : List ℕ → Ω → ℕ × Γ}

theorem fin_visit_meas (hm : ∀ u, Measurable (marks u)) (x : Γ) :
    MeasurableSet {ω | x ∈ visited (fun u => marks u ω)} := by
  have : {ω | x ∈ visited (fun u => marks u ω)} = ⋃ u : List ℕ, (fun ω u => marks u ω) ⁻¹'
      {m : List ℕ → ℕ × Γ | isVertex m u ∧ position m u = x} := by
    ext ω
    simp [visited]
  rw [this]
  exact MeasurableSet.iUnion fun u => measurable_pi_lambda _ hm (tree_aux_vp_meas u x)

theorem fin_visit
    (hν : HasSum (fun k : ℕ => (k : ℝ) * (ν k).toReal) (spectralRadius μ)⁻¹)
    (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (hind : iIndepFun marks P)
    (x : Γ) : P {ω | x ∈ visited (fun u => marks u ω)} ≤ Gr μ (R μ) x := by
  refine le_trans (measure_mono ?_) ((prob_killed_le hm hlaw hind ∅ x).trans ?_)
  · rintro ω ⟨u, hu, hx⟩
    exact ⟨u, hu, hx, fun v _ => Set.notMem_empty _⟩
  · rw [fin_mean hν]
    exact ENNReal.tsum_le_tsum fun n => mul_le_mul' (fin_kwalk_le _ n x) le_rfl

theorem fin_sum (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x)
    (hν : HasSum (fun k : ℕ => (k : ℝ) * (ν k).toReal) (spectralRadius μ)⁻¹)
    (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (hind : iIndepFun marks P)
    {a s t : ℝ} (ha : 1 < a) (hH : greenGrowth S μ (spectralRadius μ)⁻¹ < t) (hts : t < a ^ s) :
    ∀ᵐ ω ∂P, ∑' x : visited (fun u => marks u ω),
      ENNReal.ofReal (a ^ (-(s * wordLength S (x : Γ)))) ≠ ⊤ := by
  have ha0 : 0 < a := by linarith
  set w : Γ → ℝ≥0∞ := fun x => ENNReal.ofReal (a ^ (-(s * wordLength S x))) with hw
  have hfin : ∑' x, w x * Gr μ (R μ) x ≠ ⊤ := by
    rw [fin_tsum_spheres S]
    have hwm : ∀ m : ℕ, ∑' x : {x : Γ // wordLength S x = m}, w x * Gr μ (R μ) x =
        ENNReal.ofReal (a ^ (-s)) ^ m * ∑' x : {x : Γ // wordLength S x = m}, Gr μ (R μ) x := by
      intro m
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun x => ?_
      congr 1
      rw [hw, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
      simp only [x.2]
      congr 2
      ring
    refine fin_geom (K := 1) (c := ENNReal.ofReal (a ^ (-s)) * ENNReal.ofReal t) (fun m => ?_)
      ENNReal.one_ne_top ?_ ?_
    · rw [hwm]
      refine ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ?_
      refine ne_top_of_le_ne_top ?_ (walk_aux_sphere_sum h m (M := Gr μ (R μ) 1)
        fun x => (Gr_ne_top h hne hgen hsym x).1)
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
        (Gr_ne_top h hne hgen hsym 1).2
    · rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_one, Real.rpow_neg ha0.le,
        inv_mul_lt_one₀ (by positivity)]
      exact hts
    · filter_upwards [growth_lt h hne hgen hsym hH] with m hm
      rw [hwm, one_mul, mul_pow]
      exact mul_le_mul' le_rfl hm
  have hmeas : ∀ x : Γ, MeasurableSet {ω | x ∈ visited (fun u => marks u ω)} := fin_visit_meas hm
  have hint : ∫⁻ ω, ∑' x : Γ,
      {ω | x ∈ visited (fun u => marks u ω)}.indicator (fun _ => w x) ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun x => (measurable_const.indicator (hmeas x)).aemeasurable]
    refine ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun x => ?_)
    rw [lintegral_indicator_const (hmeas x)]
    exact mul_le_mul' le_rfl (fin_visit hν hm hlaw hind x)
  filter_upwards [ae_lt_top (Measurable.tsum
    fun x => measurable_const.indicator (hmeas x)) hint] with ω hω
  refine ne_top_of_le_ne_top hω.ne (le_of_eq ?_)
  rw [tsum_subtype (visited fun u => marks u ω) w]
  exact tsum_congr fun x => rfl

theorem fin_good (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x)
    (hexp : ∀ b : ℝ, 0 ≤ b → Summable (fun x : Γ => Real.exp (b * wordLength S x) * (μ x).toReal))
    (hν : HasSum (fun k : ℕ => (k : ℝ) * (ν k).toReal) (spectralRadius μ)⁻¹)
    (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (hind : iIndepFun marks P)
    {X : Type*} [MetricSpace X] {a : ℝ} {ι : Γ → X} (ha : 1 < a)
    (hι : IsVisualCompactification S a ι) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 8) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ∀ x ∈ visited (fun u => marks u ω), wordLength S x = m →
      ∃ y ∈ visited (fun u => marks u ω), y ∈ good S ε x := by
  have hq : (0 : ℝ) < 2 * (S.card + 1) := by positivity
  obtain ⟨C, hC, hbar⟩ := barrier h hne hgen hsym hexp ha hι hε (by linarith)
    (Real.log (2 * (S.card + 1)))
  set A : Γ → Set Ω := fun x => {ω | ∃ u, isVertex (fun u => marks u ω) u ∧
    position (fun u => marks u ω) u = x ∧
      ∀ v, v <:+ u → position (fun u => marks u ω) v ∉ good S ε x} with hAdef
  have hA : ∑' x, P (A x) ≠ ⊤ := by
    rw [fin_tsum_spheres S]
    refine fin_geom (K := C) (c := 2⁻¹) (fun m => ?_) hC (by simp) ?_
    · refine ne_top_of_le_ne_top ?_ (walk_aux_sphere_sum h m (g := fun x => P (A x)) (M := 1)
        fun x => prob_le_one)
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) ENNReal.one_ne_top
    · filter_upwards [eventually_gt_atTop 0] with m hm0
      have he : ENNReal.ofReal (Real.exp (-Real.log (2 * (S.card + 1)) * m)) =
          ENNReal.ofReal (2 * (S.card + 1))⁻¹ ^ m := by
        rw [mul_comm, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _), Real.exp_neg,
          Real.exp_log hq]
      have hc : (S.card : ℝ≥0∞) * ENNReal.ofReal (2 * (S.card + 1))⁻¹ ≤ 2⁻¹ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
        rw [h2]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_inv_le_iff₀ hq]
        linarith
      calc ∑' x : {x : Γ // wordLength S x = m}, P (A x)
          ≤ ∑' x : {x : Γ // wordLength S x = m},
              (fun _ : Γ => C * ENNReal.ofReal (2 * (S.card + 1))⁻¹ ^ m) x := by
            refine ENNReal.tsum_le_tsum fun x => ?_
            refine (prob_killed_le hm hlaw hind (good S ε x) (x : Γ)).trans ?_
            rw [fin_mean hν]
            have h3 := hbar x (by rw [x.2]; exact hm0)
            rw [x.2, he] at h3
            exact h3
        _ ≤ (S.card : ℝ≥0∞) ^ m * (C * ENNReal.ofReal (2 * (S.card + 1))⁻¹ ^ m) :=
            walk_aux_sphere_sum h m fun _ => le_rfl
        _ = C * (S.card * ENNReal.ofReal (2 * (S.card + 1))⁻¹) ^ m := by rw [mul_pow]; ring
        _ ≤ C * 2⁻¹ ^ m := mul_le_mul' le_rfl (pow_le_pow_left' hc m)
  filter_upwards [ae_finite_setOfPred_mem hA] with ω hω
  obtain ⟨N, hN⟩ := (hω.image (wordLength S)).bddAbove
  filter_upwards [eventually_gt_atTop N] with m hmN x hx hxm
  obtain ⟨u, hu, hux⟩ := hx
  by_contra hcon
  have h1 : ω ∈ A x := ⟨u, hu, hux, fun v hv hg => hcon ⟨_, ⟨v, fin_suffix hu hv, rfl⟩, hg⟩⟩
  have h2 := hN ⟨x, h1, rfl⟩
  omega

theorem fin_upper_s (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x)
    (hexp : ∀ b : ℝ, 0 ≤ b → Summable (fun x : Γ => Real.exp (b * wordLength S x) * (μ x).toReal))
    (hν : HasSum (fun k : ℕ => (k : ℝ) * (ν k).toReal) (spectralRadius μ)⁻¹)
    (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (hind : iIndepFun marks P)
    {X : Type*} [MetricSpace X] [CompactSpace X] {a : ℝ} {ι : Γ → X} (ha : 1 < a)
    (hι : IsVisualCompactification S a ι) {s : ℝ} (hs : 0 < s)
    (hH : Real.logb a (greenGrowth S μ (spectralRadius μ)⁻¹) < s) :
    ∀ᵐ ω ∂P, dimH (closure (ι '' visited (fun u => marks u ω)) \ Set.range ι) ≤ ENNReal.ofReal s := by
  have ha0 : 0 < a := by linarith
  have hlt : greenGrowth S μ (spectralRadius μ)⁻¹ < a ^ s := by
    rcases (fin_H_nonneg (S := S) hgen hsym).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · exact (Real.logb_lt_iff_lt_rpow ha h0).1 hH
  have htend : Tendsto (fun ε : ℝ => a ^ (s * (1 - 4 * ε))) (𝓝[>] 0) (𝓝 (a ^ s)) := by
    have h1 : Continuous (fun ε : ℝ => a ^ (s * (1 - 4 * ε))) :=
      continuous_const.rpow (by fun_prop) fun _ => Or.inl ha0.ne'
    have h2 := h1.tendsto 0
    simp only [mul_zero, sub_zero, mul_one] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε1, hε2⟩ := ((htend.eventually (lt_mem_nhds hlt)).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8))).exists
  obtain ⟨t, ht1, ht2⟩ := exists_between hε1
  filter_upwards [fin_good h hne hgen hsym hexp hν hm hlaw hind ha hι hε2.1 hε2.2,
    fin_sum h hne hgen hsym hν hm hlaw hind ha ht1 ht2] with ω h1 h2
  exact dim_le_of_cover h ha hι hε2.1 hε2.2 hs h1 h2

theorem fin_upper (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x)
    (hexp : ∀ b : ℝ, 0 ≤ b → Summable (fun x : Γ => Real.exp (b * wordLength S x) * (μ x).toReal))
    (hν : HasSum (fun k : ℕ => (k : ℝ) * (ν k).toReal) (spectralRadius μ)⁻¹)
    (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (hind : iIndepFun marks P)
    {X : Type*} [MetricSpace X] [CompactSpace X] {a : ℝ} {ι : Γ → X} (ha : 1 < a)
    (hι : IsVisualCompactification S a ι) :
    ∀ᵐ ω ∂P, dimH (closure (ι '' visited (fun u => marks u ω)) \ Set.range ι) ≤
      ENNReal.ofReal (Real.logb a (greenGrowth S μ (spectralRadius μ)⁻¹)) := by
  set c := Real.logb a (greenGrowth S μ (spectralRadius μ)⁻¹) with hc
  obtain ⟨s, -, hs, hlim⟩ := exists_seq_strictAnti_tendsto (max c 0)
  have h1 := ae_all_iff.2 fun k => fin_upper_s h hne hgen hsym hexp hν hm hlaw hind ha hι
    ((le_max_right c 0).trans_lt (hs k)) ((le_max_left c 0).trans_lt (hs k))
  filter_upwards [h1] with ω hω
  have h2 := ge_of_tendsto' (ENNReal.tendsto_ofReal hlim) hω
  refine h2.trans (le_of_eq ?_)
  rcases le_total c 0 with h0 | h0
  · rw [max_eq_right h0, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h0]
  · rw [max_eq_left h0]

theorem fin_lower (h : Geo S) (hne : ∀ g : Γ, ¬ (Subgroup.zpowers g).FiniteIndex)
    (hgen : GeneratesSemigroup μ.support) (hsym : ∀ x, μ x⁻¹ = μ x) (hν0 : ν 0 = 0)
    (hν : HasSum (fun k : ℕ => (k : ℝ) * (ν k).toReal) (spectralRadius μ)⁻¹)
    (hm : ∀ u, Measurable (marks u))
    (hlaw : ∀ u, Measure.map (marks u) P = ν.toMeasure.prod μ.toMeasure) (hind : iIndepFun marks P)
    {X : Type*} [MetricSpace X] [CompactSpace X] {a : ℝ} {ι : Γ → X} (ha : 1 < a)
    (hι : IsVisualCompactification S a ι) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (Real.logb a (greenGrowth S μ (spectralRadius μ)⁻¹)) ≤
      dimH (closure (ι '' visited (fun u => marks u ω)) \ Set.range ι) := by
  rcases le_or_gt (greenGrowth S μ (spectralRadius μ)⁻¹) 1 with hH | hH
  · rw [ENNReal.ofReal_of_nonpos (Real.logb_nonpos ha (fin_H_nonneg hgen hsym) hH)]
    exact Eventually.of_forall fun _ => bot_le
  obtain ⟨t, -, ht, hlim⟩ := exists_seq_strictMono_tendsto' hH
  have h1 : ∀ᵐ ω ∂P, ∀ k, ENNReal.ofReal (Real.logb a (t k)) ≤
      dimH (closure (ι '' visited (fun u => marks u ω)) \ Set.range ι) := by
    refine ae_all_iff.2 fun k => ?_
    obtain ⟨Q, N, B, L, b, hN, hb, hL, hB, htb, hsum⟩ :=
      exists_good_block h hne hgen hsym hν (ht k).1 (ht k).2
    have ht0 : 0 < t k := one_pos.trans (ht k).1
    filter_upwards [ae_exists_tree hν0 hN hb (fin_lam hgen hsym hν Q) hsum hm hlaw hind] with ω hω
    obtain ⟨x₀, e, he, heB, hV⟩ := hω
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (dim_ge_of_tree h ha hι hL hb hB x₀ e he heB hV)
    rw [le_div_iff₀ hL, mul_comm, ← Real.logb_rpow_eq_mul_logb_of_pos ht0]
    exact Real.logb_le_logb_of_le ha (by positivity) htb
  filter_upwards [h1] with ω hω
  exact le_of_tendsto' (ENNReal.tendsto_ofReal (hlim.logb (one_pos.trans hH).ne')) hω

end FinTree

end BRWH

open OMA.S_arxiv_2007_13267 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_13267.main := by
  intro Γ _ _ _ S hS hgS hhyp hne μ ν hgen hsym hexp hν0 hν X _ _ a ι ha hι Ω _ P _ marks hm hlaw hind
  have h : BRWH.Geo S := ⟨hS, hgS, hhyp⟩
  have := BRWH.geo_countable h
  filter_upwards [BRWH.fin_lower h hne hgen hsym hν0 hν hm hlaw hind ha hι,
    BRWH.fin_upper h hne hgen hsym hexp hν hm hlaw hind ha hι] with ω h1 h2
  have h3 : limitSet ι (fun u => marks u ω) =
      closure (ι '' BRWH.visited (fun u => marks u ω)) \ Set.range ι := by
    rw [limitSet, BRWH.visited, Set.image_comp]
  rw [h3]
  exact le_antisymm h2 h1

