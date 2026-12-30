import OMAStatements.S_mo_490942_c2
import Mathlib

namespace OMA.P_mo_490942_c2

open OMA.S_mo_490942_c2 MeasureTheory Filter Topology

/-- Tags in the uniform partition. -/
def Tags (n : ℕ) (τ : ℕ → ℝ) : Prop :=
  ∀ i < n, (i : ℝ) / n ≤ τ i ∧ τ i ≤ ((i : ℝ) + 1) / n

/-- Uniform Riemann sums converge. -/
def UR (g : ℝ → ℝ) (I : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ τ : ℕ → ℝ, Tags n τ →
    |(∑ i ∈ Finset.range n, g (τ i)) / n - I| ≤ ε

/-- Darboux condition for uniform partitions. -/
def DB (g : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∃ u l : ℕ → ℝ,
    (∀ i < n, ∀ x, (i : ℝ) / n ≤ x → x ≤ ((i : ℝ) + 1) / n → l i ≤ g x ∧ g x ≤ u i) ∧
    (∑ i ∈ Finset.range n, u i) / n - (∑ i ∈ Finset.range n, l i) / n ≤ ε

lemma cell_le (n i : ℕ) : (i : ℝ) / n ≤ ((i : ℝ) + 1) / n :=
  div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

lemma cell_sub {n i : ℕ} (hn : 0 < n) (hi : i < n) {x : ℝ} (h1 : (i : ℝ) / n ≤ x)
    (h2 : x ≤ ((i : ℝ) + 1) / n) : x ∈ Set.Icc (0 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  refine ⟨le_trans (by positivity) h1, h2.trans ?_⟩
  rw [div_le_one hn']; exact this

lemma floor_cell {n : ℕ} (hn : 0 < n) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    ⌊(n : ℝ) * x⌋₊ < n ∧ ((⌊(n : ℝ) * x⌋₊ : ℕ) : ℝ) / n ≤ x ∧
      x < (((⌊(n : ℝ) * x⌋₊ : ℕ) : ℝ) + 1) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : 0 ≤ (n : ℝ) * x := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.floor_lt h2]; nlinarith
  · rw [div_le_iff₀ hn']; linarith [Nat.floor_le h2]
  · rw [lt_div_iff₀ hn']; linarith [Nat.lt_floor_add_one ((n : ℝ) * x)]

open BoxIntegral in
noncomputable def cellBox (n : ℕ) (hn : 0 < n) (i : ℕ) : Box (Fin 1) :=
  ⟨fun _ => (i : ℝ) / n, fun _ => ((i : ℝ) + 1) / n, fun _ => by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_lt_div_of_pos_right (by linarith) hn'⟩

lemma cellBox_inj (n : ℕ) (hn : 0 < n) : Function.Injective (cellBox n hn) := by
  intro i j h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (i : ℝ) / n = j / n := congrFun (congrArg BoxIntegral.Box.lower h) 0
  rw [div_left_inj' hn'.ne'] at h1
  exact_mod_cast h1

lemma mem_cellBox {n : ℕ} {hn : 0 < n} {i : ℕ} {x : Fin 1 → ℝ} :
    x ∈ cellBox n hn i ↔ (i : ℝ) / n < x 0 ∧ x 0 ≤ ((i : ℝ) + 1) / n := by
  rw [BoxIntegral.Box.mem_def]
  simp [cellBox]

open BoxIntegral in
open scoped Classical in
noncomputable def unif (n : ℕ) (hn : 0 < n) (τ : ℕ → ℝ) : TaggedPrepartition unitBox where
  boxes := (Finset.range n).image (cellBox n hn)
  le_of_mem' := by
    intro J hJ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hJ
    rw [Finset.mem_range] at hi
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    intro x hx
    rw [mem_cellBox] at hx
    rw [Box.mem_def]
    intro k
    fin_cases k
    refine ⟨lt_of_le_of_lt (by change (0:ℝ) ≤ _; positivity) hx.1, hx.2.trans ?_⟩
    change _ ≤ (1 : ℝ)
    rw [div_le_one hn']; exact h1
  pairwiseDisjoint := by
    intro J hJ K hK hne
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range] at hJ hK
    obtain ⟨i, hi, rfl⟩ := hJ
    obtain ⟨j, hj, rfl⟩ := hK
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine Set.disjoint_left.2 fun x hx hy => hne ?_
    have hx' := mem_cellBox.1 ((Box.mem_coe _).1 hx)
    have hy' := mem_cellBox.1 ((Box.mem_coe _).1 hy)
    rw [div_lt_iff₀ hn', le_div_iff₀ hn'] at hx' hy'
    have a : (i : ℝ) < j + 1 := by linarith
    have b : (j : ℝ) < i + 1 := by linarith
    have a' : i < j + 1 := by exact_mod_cast a
    have b' : j < i + 1 := by exact_mod_cast b
    congr 1; omega
  tag := fun J _ => max 0 (min 1 (τ ⌊J.lower 0 * n⌋₊))
  tag_mem_Icc := by
    intro J
    rw [Box.Icc_def]
    exact ⟨fun _ => le_max_left _ _, fun _ => max_le zero_le_one (min_le_left _ _)⟩

lemma unif_tag {n : ℕ} (hn : 0 < n) {τ : ℕ → ℝ} (hτ : Tags n τ) {i : ℕ} (hi : i < n) :
    (unif n hn τ).tag (cellBox n hn i) = fun _ => τ i := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := cell_sub hn hi (hτ i hi).1 (hτ i hi).2
  funext k
  have : ⌊(cellBox n hn i).lower 0 * n⌋₊ = i := by
    change ⌊(i : ℝ) / n * n⌋₊ = i
    rw [div_mul_cancel₀ _ hn'.ne', Nat.floor_natCast]
  change max 0 (min 1 (τ ⌊(cellBox n hn i).lower 0 * n⌋₊)) = _
  rw [this, min_eq_right h.2, max_eq_right h.1]

lemma ur_of_hasIntegral {g : ℝ → ℝ} {I : ℝ}
    (h : BoxIntegral.HasIntegral unitBox BoxIntegral.IntegrationParams.Riemann
      (fun t => g (t 0)) BoxIntegral.BoxAdditiveMap.volume I) : UR g I := by
  classical
  intro ε hε
  obtain ⟨r, hr, H⟩ := BoxIntegral.hasIntegral_iff.1 h ε hε
  have hδ : (0 : ℝ) < (r 0 0 : ℝ) := (r 0 0).2
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r 0 0 : ℝ))
  refine ⟨N, fun n hnN hn τ hτ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnd : 1 / (n : ℝ) ≤ (r 0 0 : ℝ) := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hnN
    rw [div_le_iff₀ hn']
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  have key := H 0 (unif n hn τ) ⟨?_, ?_, ?_, ?_⟩ ?_
  · rw [Real.dist_eq] at key
    convert key using 3
    unfold BoxIntegral.integralSum
    change _ = ∑ J ∈ (Finset.range n).image (cellBox n hn), _
    rw [Finset.sum_image (fun a _ b _ hab => cellBox_inj n hn hab), Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [unif_tag hn hτ (Finset.mem_range.1 hi), BoxIntegral.BoxAdditiveMap.volume_apply]
    simp only [cellBox, Finset.univ_unique, Finset.prod_singleton, smul_eq_mul]
    field_simp
    ring
  · intro J hJ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hJ
    rw [Finset.mem_range] at hi
    rw [unif_tag hn hτ hi]
    intro x hx
    rw [BoxIntegral.Box.Icc_def] at hx
    have h1 : (i : ℝ) / n ≤ x 0 := hx.1 0
    have h2 : x 0 ≤ ((i : ℝ) + 1) / n := hx.2 0
    have h3 := hτ i hi
    rw [Metric.mem_closedBall, hr 0 rfl, dist_pi_le_iff hδ.le]
    intro k
    fin_cases k
    change dist (x 0) (τ i) ≤ _
    rw [Real.dist_eq, abs_le]
    have : ((i : ℝ) + 1) / n = i / n + 1 / n := by ring
    constructor <;> linarith
  · intro _ J hJ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hJ
    rw [Finset.mem_range] at hi
    rw [unif_tag hn hτ hi, BoxIntegral.Box.Icc_def]
    exact ⟨fun _ => (hτ i hi).1, fun _ => (hτ i hi).2⟩
  · intro h; exact absurd h (by simp [BoxIntegral.IntegrationParams.Riemann])
  · intro h; exact absurd h (by simp [BoxIntegral.IntegrationParams.Riemann])
  · intro x hx
    rw [BoxIntegral.Box.mem_def] at hx
    have h0 : 0 < x 0 := (hx 0).1
    have h1 : x 0 ≤ 1 := (hx 0).2
    have hp : 0 < (n : ℝ) * x 0 := by positivity
    have hc := Nat.ceil_pos.2 hp
    have hc1 := Nat.ceil_lt_add_one hp.le
    have hc2 := Nat.le_ceil ((n : ℝ) * x 0)
    have hc3 : ⌈(n : ℝ) * x 0⌉₊ ≤ n := by rw [Nat.ceil_le]; nlinarith
    obtain ⟨i, hi⟩ : ∃ i, ⌈(n : ℝ) * x 0⌉₊ = i + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc).symm⟩
    rw [hi] at hc1 hc2 hc3
    push_cast at hc1 hc2
    refine ⟨cellBox n hn i, Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)), ?_⟩
    rw [mem_cellBox, div_lt_iff₀ hn', le_div_iff₀ hn']
    constructor <;> linarith

lemma ur_unique {g : ℝ → ℝ} {I J : ℝ} (h1 : UR g I) (h2 : UR g J) : I = J := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N, hN⟩ := h1 (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ := h2 (ε / 2) (by positivity)
  have ht : Tags (N + M + 1) (fun i => (i : ℝ) / ((N + M + 1 : ℕ) : ℝ)) := fun i _ =>
    ⟨le_rfl, cell_le _ _⟩
  have a := hN (N + M + 1) (by omega) (by omega) _ ht
  have b := hM (N + M + 1) (by omega) (by omega) _ ht
  rw [Real.dist_eq]
  rw [abs_le] at *
  constructor <;> linarith [a.1, a.2, b.1, b.2]

lemma ur_cell_bdd {g : ℝ → ℝ} {I : ℝ} (h : UR g I) : ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ C := by
  obtain ⟨N, hN⟩ := h 1 one_pos
  set n := N + 1 with hn
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have ht : Tags n (fun i : ℕ => (i : ℝ) / n) := fun i _ => ⟨le_rfl, cell_le _ _⟩
  have key : ∀ i < n, ∀ x, (i : ℝ) / n ≤ x → x ≤ ((i : ℝ) + 1) / n →
      |g x - g ((i : ℝ) / n)| ≤ 2 * n := by
    intro i hi x h1 h2
    have ht' : Tags n (Function.update (fun i : ℕ => (i : ℝ) / n) i x) := by
      intro j hj
      by_cases hij : j = i
      · subst hij; simp [h1, h2]
      · simpa [Function.update_of_ne hij] using ht j hj
    have a := hN n (by omega) hn0 _ ht
    have b := hN n (by omega) hn0 _ ht'
    have e : ∑ j ∈ Finset.range n, g (Function.update (fun i : ℕ => (i : ℝ) / n) i x j)
        = ∑ j ∈ Finset.range n, g ((j : ℝ) / n) + (g x - g ((i : ℝ) / n)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi),
        ← Finset.add_sum_erase _ (fun j : ℕ => g ((j : ℝ) / n)) (Finset.mem_range.2 hi)]
      rw [Finset.sum_congr rfl (g := fun j : ℕ => g ((j : ℝ) / n)) (fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
      simp
      ring
    rw [e, add_div] at b
    have : |(g x - g ((i : ℝ) / n)) / n| ≤ 2 := by
      rw [abs_le] at *
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    rwa [abs_div, abs_of_pos hn', div_le_iff₀ hn'] at this
  refine ⟨∑ i ∈ Finset.range n, |g ((i : ℝ) / n)| + 2 * n + |g 1|, fun x hx => ?_⟩
  have hs : 0 ≤ ∑ i ∈ Finset.range n, |g ((i : ℝ) / n)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases hx.2.eq_or_lt with rfl | hx1
  · linarith
  · obtain ⟨c1, c2, c3⟩ := floor_cell hn0 hx.1 hx1
    have a := key _ c1 x c2 c3.le
    have b : |g (((⌊(n : ℝ) * x⌋₊ : ℕ) : ℝ) / n)| ≤ ∑ i ∈ Finset.range n, |g ((i : ℝ) / n)| :=
      Finset.single_le_sum (f := fun i : ℕ => |g ((i : ℝ) / n)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 c1)
    have c := abs_sub_abs_le_abs_sub (g x) (g (((⌊(n : ℝ) * x⌋₊ : ℕ) : ℝ) / n))
    have := abs_nonneg (g 1)
    linarith

lemma db_of_ur {g : ℝ → ℝ} {I : ℝ} (h : UR g I) : DB g := by
  obtain ⟨C, hC⟩ := ur_cell_bdd h
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 4) (by positivity)
  refine ⟨N, fun n hnN hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let A : ℕ → Set ℝ := fun i => g '' Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n)
  have hne : ∀ i : ℕ, (A i).Nonempty := fun i =>
    ⟨_, _, ⟨le_rfl, cell_le _ _⟩, rfl⟩
  have hA : ∀ i < n, BddAbove (A i) := by
    rintro i hi
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.1 (hC x (cell_sub hn hi hx.1 hx.2))).2
  have hB : ∀ i < n, BddBelow (A i) := by
    rintro i hi
    refine ⟨-C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.1 (hC x (cell_sub hn hi hx.1 hx.2))).1
  refine ⟨fun i => sSup (A i), fun i => sInf (A i), fun i hi x h1 h2 =>
    ⟨csInf_le (hB i hi) ⟨x, ⟨h1, h2⟩, rfl⟩, le_csSup (hA i hi) ⟨x, ⟨h1, h2⟩, rfl⟩⟩, ?_⟩
  have hs : ∀ i : ℕ, ∃ x, x ∈ Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ∧ sSup (A i) - ε / 4 < g x := by
    intro i
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := exists_lt_of_lt_csSup (hne i) (sub_lt_self (sSup (A i)) (by positivity : 0 < ε / 4))
    exact ⟨x, hx, h⟩
  have ht : ∀ i : ℕ, ∃ x, x ∈ Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ∧ g x < sInf (A i) + ε / 4 := by
    intro i
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hne i) (lt_add_of_pos_right (sInf (A i)) (by positivity : 0 < ε / 4))
    exact ⟨x, hx, h⟩
  choose s hs1 hs2 using hs
  choose t ht1 ht2 using ht
  have a := hN n hnN hn s fun i _ => hs1 i
  have b := hN n hnN hn t fun i _ => ht1 i
  have a2 : (∑ i ∈ Finset.range n, sSup (A i)) / n ≤ (∑ i ∈ Finset.range n, g (s i)) / n + ε / 4 := by
    rw [div_add' _ _ _ hn'.ne', div_le_div_iff_of_pos_right hn']
    calc _ ≤ ∑ i ∈ Finset.range n, (g (s i) + ε / 4) :=
          Finset.sum_le_sum fun i _ => by linarith [hs2 i]
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  have b2 : (∑ i ∈ Finset.range n, g (t i)) / n - ε / 4 ≤ (∑ i ∈ Finset.range n, sInf (A i)) / n := by
    rw [sub_le_iff_le_add, div_add' _ _ _ hn'.ne', div_le_div_iff_of_pos_right hn']
    calc _ ≤ ∑ i ∈ Finset.range n, (sInf (A i) + ε / 4) :=
          Finset.sum_le_sum fun i _ => by linarith [ht2 i]
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  rw [abs_le] at a b
  linarith [a.1, a.2, b.1, b.2]

lemma db_min {g : ℝ → ℝ} (h : DB g) (c : ℝ) : DB (fun x => min (g x) c) := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hnN hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨u, l, h1, h2⟩ := hN n hnN hn
  refine ⟨fun i => min (u i) c, fun i => min (l i) c, fun i hi x a b =>
    ⟨min_le_min_right _ (h1 i hi x a b).1, min_le_min_right _ (h1 i hi x a b).2⟩, le_trans ?_ h2⟩
  rw [← sub_div, ← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (div_le_div_iff_of_pos_right hn').2 (Finset.sum_le_sum fun i hi => ?_)
  have : l i ≤ u i := by
    have := h1 i (Finset.mem_range.1 hi) ((i : ℝ) / n) le_rfl (cell_le _ _)
    linarith [this.1, this.2]
  rcases le_total (u i) c with h | h <;> rcases le_total (l i) c with h' | h' <;>
    simp [min_eq_left, min_eq_right, h, h'] <;> linarith

lemma step_int (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    IntervalIntegrable (fun x => a ⌊(n : ℝ) * x⌋₊) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, a ⌊(n : ℝ) * x⌋₊ = (∑ i ∈ Finset.range n, a i) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : ∀ k : ℕ, Set.EqOn (fun x : ℝ => a ⌊x⌋₊) (fun _ => a k) (Set.Ico (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro k x hx
    have : ⌊x⌋₊ = k := by
      rw [Nat.floor_eq_iff (le_trans (by positivity) hx.1)]
      exact ⟨hx.1, by simpa using hx.2⟩
    simp [this]
  have hle : ∀ k : ℕ, (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := fun k => by push_cast; linarith
  have hae : ∀ k : ℕ, ∀ᵐ x ∂volume, x ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ) → a ⌊x⌋₊ = a k := by
    intro k
    have : ∀ᵐ x : ℝ ∂volume, x ≠ ((k + 1 : ℕ) : ℝ) := by
      simp [ae_iff, measure_singleton]
    filter_upwards [this] with x hx hx2
    rw [Set.uIoc_of_le (hle k)] at hx2
    exact hc k ⟨hx2.1.le, lt_of_le_of_ne hx2.2 hx⟩
  have hint : ∀ k : ℕ, IntervalIntegrable (fun x : ℝ => a ⌊x⌋₊) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k
    refine (intervalIntegrable_const (c := a k)).congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae k] with x hx h
    exact (hx h).symm
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun x : ℝ => a ⌊x⌋₊) (a := fun k : ℕ => (k : ℝ)) (n := n) (fun k _ => hint k)
  have hI := IntervalIntegrable.trans_iterate (μ := volume)
    (f := fun x : ℝ => a ⌊x⌋₊) (a := fun k : ℕ => (k : ℝ)) (n := n) (fun k _ => hint k)
  have hval : ∀ k : ℕ, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), a ⌊x⌋₊ = a k := by
    intro k
    rw [intervalIntegral.integral_congr_ae (hae k)]
    simp
  constructor
  · have := hI.comp_mul_left (c := (n : ℝ))
    simpa [hn'.ne'] using this
  · rw [intervalIntegral.integral_comp_mul_left (fun x => a ⌊x⌋₊) hn'.ne']
    simp only [hval] at hsum
    rw [hsum]
    simp
    ring

lemma step_le {g : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {u l : ℕ → ℝ}
    (h : ∀ i < n, ∀ x, (i : ℝ) / n ≤ x → x ≤ ((i : ℝ) + 1) / n → l i ≤ g x ∧ g x ≤ u i)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : l ⌊(n : ℝ) * x⌋₊ ≤ g x ∧ g x ≤ u ⌊(n : ℝ) * x⌋₊ := by
  obtain ⟨c1, c2, c3⟩ := floor_cell hn hx.1.le hx.2
  exact h _ c1 x c2 c3.le

lemma db_integrable {g : ℝ → ℝ} (h : DB g) : IntervalIntegrable g volume 0 1 := by
  choose N hN using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  choose u l h1 h2 using fun k : ℕ => hN k (N k + 1) (by omega) (by omega)
  let U : ℕ → ℝ → ℝ := fun k x => u k ⌊((N k + 1 : ℕ) : ℝ) * x⌋₊
  let L : ℕ → ℝ → ℝ := fun k x => l k ⌊((N k + 1 : ℕ) : ℝ) * x⌋₊
  have hUm : ∀ k, Measurable (U k) := fun k =>
    (measurable_from_nat (f := u k)).comp (Nat.measurable_floor.comp (measurable_const_mul _))
  have hLm : ∀ k, Measurable (L k) := fun k =>
    (measurable_from_nat (f := l k)).comp (Nat.measurable_floor.comp (measurable_const_mul _))
  have hs : ∀ k, ∀ x ∈ Set.Ioo (0 : ℝ) 1, L k x ≤ g x ∧ g x ≤ U k x := fun k x hx =>
    step_le (by omega) (h1 k) hx
  have hUi := fun k => step_int (u k) (n := N k + 1) (by omega)
  have hLi := fun k => step_int (l k) (n := N k + 1) (by omega)
  let D : ℝ → ENNReal := fun x => ⨅ k, ENNReal.ofReal (U k x - L k x)
  have hDm : Measurable D := Measurable.iInf fun k => ((hUm k).sub (hLm k)).ennreal_ofReal
  have hD0 : ∫⁻ x in Set.Ioo (0 : ℝ) 1, D x = 0 := by
    have hk : ∀ k : ℕ, ∫⁻ x in Set.Ioo (0 : ℝ) 1, D x ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      intro k
      have hint : IntegrableOn (fun x => U k x - L k x) (Set.Ioo (0 : ℝ) 1) := by
        have := (hUi k).1.sub (hLi k).1
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at this
        exact this
      calc _ ≤ ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (U k x - L k x) :=
            lintegral_mono fun x => iInf_le _ k
        _ = ENNReal.ofReal (∫ x in Set.Ioo (0 : ℝ) 1, (U k x - L k x)) := by
            rw [ofReal_integral_eq_lintegral_ofReal hint]
            rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
            refine Eventually.of_forall fun x hx => ?_
            have := hs k x hx
            simp only [Pi.zero_apply]
            linarith [this.1, this.2]
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
              intervalIntegral.integral_sub (hUi k).1 (hLi k).1, (hUi k).2, (hLi k).2]
            exact h2 k
    have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    exact le_antisymm (ge_of_tendsto' ht hk) bot_le
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), (⨆ k, L k x) = g x := by
    have := (lintegral_eq_zero_iff hDm).1 hD0
    filter_upwards [this, ae_restrict_mem measurableSet_Ioo] with x hx hx1
    have hbd : BddAbove (Set.range fun k => L k x) := ⟨g x, by rintro _ ⟨k, rfl⟩; exact (hs k x hx1).1⟩
    refine le_antisymm (ciSup_le fun k => (hs k x hx1).1) ?_
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have : D x < ENNReal.ofReal ε := by rw [hx]; simpa using hε
    obtain ⟨k, hk⟩ := iInf_lt_iff.1 this
    have hk := (ENNReal.ofReal_lt_ofReal_iff hε).1 hk
    linarith [le_ciSup hbd k, (hs k x hx1).2]
  have hgm : AEStronglyMeasurable g (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (Measurable.iSup hLm).aestronglyMeasurable.congr hae
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have i1 := (hUi 0).1
  have i2 := (hLi 0).1
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at i1 i2
  refine Integrable.mono' (i1.abs.add i2.abs) hgm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have := hs 0 x hx
  simp only [Real.norm_eq_abs, Pi.add_apply]
  change |g x| ≤ |U 0 x| + |L 0 x|
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (L 0 x), abs_nonneg (U 0 x), this.1]
  · linarith [le_abs_self (U 0 x), abs_nonneg (L 0 x), this.2]

lemma db_ur {g : ℝ → ℝ} (h : DB g) : UR g (∫ x in (0 : ℝ)..1, g x) := by
  have hg := db_integrable h
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hnN hn τ hτ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨u, l, h1, h2⟩ := hN n hnN hn
  have a1 : (∑ i ∈ Finset.range n, g (τ i)) / n ≤ (∑ i ∈ Finset.range n, u i) / n := by
    gcongr with i hi
    exact (h1 i (Finset.mem_range.1 hi) _ (hτ i (Finset.mem_range.1 hi)).1
      (hτ i (Finset.mem_range.1 hi)).2).2
  have a2 : (∑ i ∈ Finset.range n, l i) / n ≤ (∑ i ∈ Finset.range n, g (τ i)) / n := by
    gcongr with i hi
    exact (h1 i (Finset.mem_range.1 hi) _ (hτ i (Finset.mem_range.1 hi)).1
      (hτ i (Finset.mem_range.1 hi)).2).1
  have b1 : ∫ x in (0 : ℝ)..1, g x ≤ (∑ i ∈ Finset.range n, u i) / n := by
    rw [← (step_int u hn).2]
    exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hg (step_int u hn).1
      fun x hx => (step_le hn h1 hx).2
  have b2 : (∑ i ∈ Finset.range n, l i) / n ≤ ∫ x in (0 : ℝ)..1, g x := by
    rw [← (step_int l hn).2]
    exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (step_int l hn).1 hg
      fun x hx => (step_le hn h1 hx).1
  rw [abs_le]
  constructor <;> linarith

/-- Interchange for bounded nonnegative functions with Darboux integrable sections. -/
lemma swap_bdd {h : ℝ → ℝ → ℝ} {c : ℝ}
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |h x y| ≤ c)
    (h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, DB (fun y => h x y))
    (h2 : ∀ y ∈ Set.Icc (0 : ℝ) 1, DB (fun x => h x y)) :
    UR (fun x => ∫ y in (0 : ℝ)..1, h x y) (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, h x y) := by
  by_contra hcon
  unfold UR at hcon
  push Not at hcon
  obtain ⟨ε, hε, H⟩ := hcon
  choose n hnk hn τ hτ hbad using H
  have hn' : ∀ k, (0 : ℝ) < n k := fun k => by exact_mod_cast hn k
  have hτm : ∀ k, ∀ i ∈ Finset.range (n k), τ k i ∈ Set.Icc (0 : ℝ) 1 := fun k i hi =>
    cell_sub (hn k) (Finset.mem_range.1 hi) (hτ k i (Finset.mem_range.1 hi)).1
      (hτ k i (Finset.mem_range.1 hi)).2
  have hii : ∀ k, ∀ i ∈ Finset.range (n k), IntervalIntegrable (fun y => h (τ k i) y) volume 0 1 :=
    fun k i hi => db_integrable (h1 _ (hτm k i hi))
  have hlim : Tendsto (fun k => ∫ y in (0 : ℝ)..1, (∑ i ∈ Finset.range (n k), h (τ k i) y) / n k)
      atTop (𝓝 (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, h x y)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => c) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun k => ?_
      have := (IntervalIntegrable.sum (Finset.range (n k)) (f := fun i y => h (τ k i) y)
        (hii k)).div_const (n k : ℝ)
      have := this.aestronglyMeasurable_restrict_uIoc
      simpa [Finset.sum_apply] using this
    · refine Eventually.of_forall fun k => Eventually.of_forall fun y hy => ?_
      rw [Set.uIoc_of_le zero_le_one] at hy
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hn' k), div_le_iff₀ (hn' k)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i hi => hb _ (hτm k i hi) y ⟨hy.1.le, hy.2⟩).trans ?_
      simp [mul_comm]
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun y hy => ?_
      rw [Set.uIoc_of_le zero_le_one] at hy
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := db_ur (h2 y ⟨hy.1.le, hy.2⟩) (δ / 2) (by positivity)
      refine ⟨N, fun k hk => ?_⟩
      have := hN (n k) (hk.trans (hnk k)) (hn k) (τ k) (hτ k)
      rw [Real.dist_eq]
      linarith
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨K, hK⟩ := hlim ε hε
  have a := hK K le_rfl
  have b := hbad K
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (hii K),
    Real.dist_eq] at a
  linarith

lemma trunc_lim {f : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (h0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x y)
    (h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, UR (fun y => f x y) (F x))
    (h2 : ∀ y ∈ Set.Icc (0 : ℝ) 1, DB (fun x => f x y)) (hF : DB F) :
    Tendsto (fun c : ℕ => ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, min (f x y) c) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, F x)) := by
  have hFx : ∀ x ∈ Set.Icc (0 : ℝ) 1, F x = ∫ y in (0 : ℝ)..1, f x y := fun x hx =>
    ur_unique (h1 x hx) (db_ur (db_of_ur (h1 x hx)))
  have hm : ∀ c : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ min (f x y) (c : ℝ) :=
    fun c x hx y hy => le_min (h0 x hx y hy) (Nat.cast_nonneg c)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence F ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun c => ?_
    have := swap_bdd (h := fun x y => min (f x y) (c : ℝ)) (c := c)
      (fun x hx y hy => by rw [abs_of_nonneg (hm c x hx y hy)]; exact min_le_right _ _)
      (fun x hx => db_min (db_of_ur (h1 x hx)) c) (fun y hy => db_min (h2 y hy) c)
    exact (db_integrable (db_of_ur this)).aestronglyMeasurable_restrict_uIoc
  · refine Eventually.of_forall fun c => Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hd := db_of_ur (h1 x hx')
    rw [Real.norm_eq_abs, abs_of_nonneg
      (intervalIntegral.integral_nonneg zero_le_one fun y hy => hm c x hx' y hy), hFx x hx']
    exact intervalIntegral.integral_mono_on zero_le_one (db_integrable (db_min hd c))
      (db_integrable hd) fun y _ => min_le_left _ _
  · exact db_integrable hF
  · refine Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    obtain ⟨C, hC⟩ := ur_cell_bdd (h1 x hx')
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈C⌉₊] with c hc
    rw [hFx x hx']
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le zero_le_one] at hy
    refine (min_eq_left ?_).symm
    exact (le_abs_self _).trans ((hC y hy).trans ((Nat.le_ceil C).trans (by exact_mod_cast hc)))

lemma ur_riemannIntegral {g : ℝ → ℝ} (h : RiemannIntegrable g) : UR g (riemannIntegral g) :=
  ur_of_hasIntegral (BoxIntegral.Integrable.hasIntegral h)

end OMA.P_mo_490942_c2

open OMA.S_mo_490942_c2 OMA.P_mo_490942_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_490942_c2.main := by
  intro f h0 h1 h2 h3 h4
  have a1 := fun x hx => ur_riemannIntegral (h1 x hx)
  have a2 := ur_riemannIntegral h2
  have a3 := fun y hy => ur_riemannIntegral (h3 y hy)
  have a4 := ur_riemannIntegral h4
  have d1 := fun x hx => db_of_ur (a1 x hx)
  have d3 := fun y hy => db_of_ur (a3 y hy)
  have L := trunc_lim h0 a1 d3 (db_of_ur a2)
  have R := trunc_lim (f := fun y x => f x y) (fun y hy x hx => h0 x hx y hy) a3 d1 (db_of_ur a4)
  rw [ur_unique a2 (db_ur (db_of_ur a2)), ur_unique a4 (db_ur (db_of_ur a4))]
  refine tendsto_nhds_unique L (R.congr fun c => ?_)
  have := swap_bdd (h := fun x y => min (f x y) (c : ℝ)) (c := c)
    (fun x hx y hy => by
      rw [abs_of_nonneg (le_min (h0 x hx y hy) (Nat.cast_nonneg c))]; exact min_le_right _ _)
    (fun x hx => db_min (d1 x hx) c) (fun y hy => db_min (d3 y hy) c)
  exact ur_unique this (db_ur (db_of_ur this))
