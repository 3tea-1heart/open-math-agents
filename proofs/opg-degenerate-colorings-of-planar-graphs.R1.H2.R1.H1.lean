import OMAReductions.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R1

-- Step opg-degenerate-colorings-of-planar-graphs.R1.H2.R1.H1: hypothesis H1 of reduction opg-degenerate-colorings-of-planar-graphs.R1.H2.R1
-- Credit: @bdolan02
-- H1 := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Planar G →     ∀ (U : Finset (Fin n)) (v : Fin n), v ∈ U → (U.filter (G.Adj v)).card ≤ 3 →     ∃ F : SimpleGraph (Fin n), Planar F ∧       (∀ a ∈ U.erase v, ∀ b ∈ U.erase v, G.Adj a b → F.Adj a b) ∧       ∀ a ∈ U.filter (G.Adj v), ∀ b ∈ U.filter (G.Adj v), a ≠ b → F.Adj a b

namespace H1Proof

open OMA.S_opg_degenerate_colorings_of_planar_graphs
open scoped Classical

noncomputable instance instFintypeEdge {n : ℕ} (G : SimpleGraph (Fin n)) : Fintype (Edge G) :=
  Subtype.fintype _

noncomputable def mkFilledGraph {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (v : Fin n) :
    SimpleGraph (Fin n) where
  Adj x y := (x ∈ U.erase v ∧ y ∈ U.erase v ∧ G.Adj x y) ∨
    (x ∈ U.filter (G.Adj v) ∧ y ∈ U.filter (G.Adj v) ∧ x ≠ y)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩
    · exact Or.inl ⟨hy, hx, h.symm⟩
    · exact Or.inr ⟨hy, hx, h.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact G.loopless.irrefl x h
    · exact h rfl⟩

lemma mkFilledGraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (v x y : Fin n) :
    (mkFilledGraph G U v).Adj x y ↔
      (x ∈ U.erase v ∧ y ∈ U.erase v ∧ G.Adj x y) ∨
      (x ∈ U.filter (G.Adj v) ∧ y ∈ U.filter (G.Adj v) ∧ x ≠ y) := Iff.rfl

/-! ### Part 1: Elementary 2D Euclidean Geometry on `ℝ × ℝ` -/

abbrev P := ℝ × ℝ

def add2 (a b : P) : P := (a.1 + b.1, a.2 + b.2)
def sub2 (a b : P) : P := (a.1 - b.1, a.2 - b.2)
def smul2 (c : ℝ) (a : P) : P := (c * a.1, c * a.2)
def dot2 (a b : P) : ℝ := a.1 * b.1 + a.2 * b.2
def cross2 (a b : P) : ℝ := a.1 * b.2 - a.2 * b.1
def rot90 (a : P) : P := (-a.2, a.1)
noncomputable def norm2 (a : P) : ℝ := Real.sqrt (dot2 a a)
noncomputable def dist2 (a b : P) : ℝ := norm2 (sub2 a b)
def seg (a b : P) (t : ℝ) : P := add2 (smul2 (1 - t) a) (smul2 t b)

lemma dot2_self_nonneg (a : P) : 0 ≤ dot2 a a := by
  unfold dot2; nlinarith

lemma norm2_nonneg (a : P) : 0 ≤ norm2 a := Real.sqrt_nonneg _

lemma dist2_nonneg (a b : P) : 0 ≤ dist2 a b := norm2_nonneg _

lemma norm2_sq (a : P) : norm2 a ^ 2 = dot2 a a :=
  Real.sq_sqrt (dot2_self_nonneg a)

lemma norm2_zero_iff (a : P) : norm2 a = 0 ↔ a = (0, 0) := by
  constructor
  · intro h
    have hsq : dot2 a a = 0 := by rw [← norm2_sq, h]; norm_num
    unfold dot2 at hsq
    have h1 : a.1 = 0 := by nlinarith
    have h2 : a.2 = 0 := by nlinarith
    exact Prod.ext h1 h2
  · intro h; subst h; simp [norm2, dot2]

lemma norm2_pos_iff (a : P) : 0 < norm2 a ↔ a ≠ (0, 0) := by
  constructor
  · intro h heq; subst heq; simp [norm2, dot2] at h
  · intro hne
    exact lt_of_le_of_ne (norm2_nonneg a) (fun h => hne ((norm2_zero_iff a).mp h.symm))

lemma sub2_eq_zero_iff (a b : P) : sub2 a b = (0, 0) ↔ a = b := by
  constructor
  · intro h
    have h1 : a.1 - b.1 = 0 := congrArg Prod.fst h
    have h2 : a.2 - b.2 = 0 := congrArg Prod.snd h
    exact Prod.ext (by linarith) (by linarith)
  · intro h; subst h; simp [sub2]

lemma dist2_eq_zero_iff (a b : P) : dist2 a b = 0 ↔ a = b := by
  rw [dist2, norm2_zero_iff, sub2_eq_zero_iff]

lemma dist2_pos_iff (a b : P) : 0 < dist2 a b ↔ a ≠ b := by
  rw [dist2, norm2_pos_iff, ne_eq, sub2_eq_zero_iff]

lemma dist2_self (a : P) : dist2 a a = 0 := (dist2_eq_zero_iff a a).mpr rfl

lemma dist2_comm (a b : P) : dist2 a b = dist2 b a := by
  unfold dist2 norm2 dot2 sub2
  congr 1; ring

lemma dot2_comm (a b : P) : dot2 a b = dot2 b a := by unfold dot2; ring

lemma dot2_add_left (a b c : P) : dot2 (add2 a b) c = dot2 a c + dot2 b c := by
  unfold dot2 add2; ring

lemma dot2_add_right (a b c : P) : dot2 a (add2 b c) = dot2 a b + dot2 a c := by
  unfold dot2 add2; ring

lemma dot2_sub_left (a b c : P) : dot2 (sub2 a b) c = dot2 a c - dot2 b c := by
  unfold dot2 sub2; ring

lemma dot2_sub_right (a b c : P) : dot2 a (sub2 b c) = dot2 a b - dot2 a c := by
  unfold dot2 sub2; ring

lemma dot2_smul_left (c : ℝ) (a b : P) : dot2 (smul2 c a) b = c * dot2 a b := by
  unfold dot2 smul2; ring

lemma dot2_smul_right (c : ℝ) (a b : P) : dot2 a (smul2 c b) = c * dot2 a b := by
  unfold dot2 smul2; ring

lemma dot2_rot90_self (a : P) : dot2 (rot90 a) a = 0 := by
  unfold dot2 rot90; ring

lemma dot2_self_rot90 (a : P) : dot2 a (rot90 a) = 0 := by
  unfold dot2 rot90; ring

lemma dot2_rot90_rot90 (a b : P) : dot2 (rot90 a) (rot90 b) = dot2 a b := by
  unfold dot2 rot90; ring

lemma dot2_rot90_symm_zero (a b : P) : dot2 (rot90 a) b + dot2 (rot90 b) a = 0 := by
  unfold dot2 rot90; ring

lemma norm2_rot90 (a : P) : norm2 (rot90 a) = norm2 a := by
  unfold norm2; rw [dot2_rot90_rot90]

lemma norm2_smul (c : ℝ) (a : P) : norm2 (smul2 c a) = |c| * norm2 a := by
  unfold norm2 dot2 smul2
  have h : c * a.1 * (c * a.1) + c * a.2 * (c * a.2) = c ^ 2 * (a.1 * a.1 + a.2 * a.2) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma abs_dot2_le (a b : P) : |dot2 a b| ≤ norm2 a * norm2 b := by
  have h1 : dot2 a b ^ 2 ≤ dot2 a a * dot2 b b := by
    unfold dot2
    nlinarith [sq_nonneg (a.1 * b.2 - a.2 * b.1)]
  have h2 : (norm2 a * norm2 b) ^ 2 = dot2 a a * dot2 b b := by
    rw [mul_pow, norm2_sq, norm2_sq]
  have hnn : 0 ≤ norm2 a * norm2 b := mul_nonneg (norm2_nonneg a) (norm2_nonneg b)
  nlinarith [sq_abs (dot2 a b), abs_nonneg (dot2 a b)]

lemma dot2_le_norm2_mul (a b : P) : dot2 a b ≤ norm2 a * norm2 b :=
  le_trans (le_abs_self _) (abs_dot2_le a b)

lemma norm2_add_le (a b : P) : norm2 (add2 a b) ≤ norm2 a + norm2 b := by
  have hnn : 0 ≤ norm2 a + norm2 b := add_nonneg (norm2_nonneg a) (norm2_nonneg b)
  have hsq : dot2 (add2 a b) (add2 a b) ≤ (norm2 a + norm2 b) ^ 2 := by
    have heq : dot2 (add2 a b) (add2 a b) = dot2 a a + 2 * dot2 a b + dot2 b b := by
      unfold dot2 add2; ring
    rw [heq]
    nlinarith [norm2_sq a, norm2_sq b, dot2_le_norm2_mul a b]
  exact Real.sqrt_le_iff.mpr ⟨hnn, hsq⟩

lemma dist2_triangle (a b c : P) : dist2 a c ≤ dist2 a b + dist2 b c := by
  have h : sub2 a c = add2 (sub2 a b) (sub2 b c) := by
    ext <;> simp [sub2, add2]
  unfold dist2
  rw [h]
  exact norm2_add_le _ _

lemma norm2_sub_le (a b : P) : norm2 (sub2 a b) ≤ norm2 a + norm2 b := by
  have h : sub2 a b = add2 a (smul2 (-1) b) := by ext <;> simp [sub2, add2, smul2] <;> ring
  rw [h]
  calc norm2 (add2 a (smul2 (-1) b)) ≤ norm2 a + norm2 (smul2 (-1) b) := norm2_add_le _ _
    _ = norm2 a + norm2 b := by rw [norm2_smul]; norm_num

lemma pythagoras_unit (u : P) (hu : norm2 u = 1) (x : P) :
    dot2 x u ^ 2 + dot2 x (rot90 u) ^ 2 = dot2 x x := by
  have hu2 : u.1 * u.1 + u.2 * u.2 = 1 := by
    have := norm2_sq u; rw [hu] at this; unfold dot2 at this; linarith
  unfold dot2 rot90
  nlinarith

lemma dist_le_dist2 (a b : P) : dist a b ≤ dist2 a b := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have hnn := dist2_nonneg a b
  have hsq : (max |a.1 - b.1| |a.2 - b.2|) ^ 2 ≤ dist2 a b ^ 2 := by
    rw [dist2, norm2_sq]
    unfold dot2 sub2
    rcases max_cases |a.1 - b.1| |a.2 - b.2| with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, sq_abs]; nlinarith [sq_nonneg (a.2 - b.2)]
    · rw [h, sq_abs]; nlinarith [sq_nonneg (a.1 - b.1)]
  have hm0 : 0 ≤ max |a.1 - b.1| |a.2 - b.2| := le_max_of_le_left (abs_nonneg _)
  nlinarith

lemma dist2_le_two_mul_dist (a b : P) : dist2 a b ≤ 2 * dist a b := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  set m := max |a.1 - b.1| |a.2 - b.2|
  have hm0 : 0 ≤ m := le_max_of_le_left (abs_nonneg _)
  have h1 : |a.1 - b.1| ≤ m := le_max_left _ _
  have h2 : |a.2 - b.2| ≤ m := le_max_right _ _
  have hsq : dot2 (sub2 a b) (sub2 a b) ≤ (2 * m) ^ 2 := by
    unfold dot2 sub2
    nlinarith [sq_abs (a.1 - b.1), sq_abs (a.2 - b.2), abs_nonneg (a.1 - b.1), abs_nonneg (a.2 - b.2)]
  exact Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩

lemma continuous_dist2 : Continuous (fun z : P × P => dist2 z.1 z.2) := by
  unfold dist2 norm2 dot2 sub2
  fun_prop

lemma continuous_seg (a b : P) : Continuous (seg a b) := by
  unfold seg add2 smul2
  fun_prop

lemma seg_zero (a b : P) : seg a b 0 = a := by ext <;> simp [seg, add2, smul2]
lemma seg_one (a b : P) : seg a b 1 = b := by ext <;> simp [seg, add2, smul2]

lemma seg_sub_start (a b : P) (t : ℝ) : sub2 (seg a b t) a = smul2 t (sub2 b a) := by
  ext <;> simp [seg, add2, sub2, smul2] <;> ring

lemma dist2_seg_start (a b : P) {t : ℝ} (ht : 0 ≤ t) :
    dist2 (seg a b t) a = t * dist2 b a := by
  unfold dist2
  rw [seg_sub_start, norm2_smul, abs_of_nonneg ht]

lemma dist2_seg_le_max (a b c : P) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist2 (seg a b t) c ≤ (1 - t) * dist2 a c + t * dist2 b c := by
  have h : sub2 (seg a b t) c = add2 (smul2 (1 - t) (sub2 a c)) (smul2 t (sub2 b c)) := by
    ext <;> simp [seg, add2, sub2, smul2] <;> ring
  unfold dist2
  rw [h]
  calc norm2 (add2 (smul2 (1 - t) (sub2 a c)) (smul2 t (sub2 b c)))
      ≤ norm2 (smul2 (1 - t) (sub2 a c)) + norm2 (smul2 t (sub2 b c)) := norm2_add_le _ _
    _ = (1 - t) * norm2 (sub2 a c) + t * norm2 (sub2 b c) := by
        rw [norm2_smul, norm2_smul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]

lemma seg_injective {a b : P} (hab : a ≠ b) : Function.Injective (seg a b) := by
  intro s t h
  have hsub : sub2 (seg a b s) a = sub2 (seg a b t) a := by rw [h]
  rw [seg_sub_start, seg_sub_start] at hsub
  have h1 : (s - t) * (b.1 - a.1) = 0 := by
    have hfst := congrArg Prod.fst hsub; simp only [smul2, sub2] at hfst; linear_combination hfst
  have h2 : (s - t) * (b.2 - a.2) = 0 := by
    have hsnd := congrArg Prod.snd hsub; simp only [smul2, sub2] at hsnd; linear_combination hsnd
  by_contra hst
  have hst0 : s - t ≠ 0 := sub_ne_zero.mpr hst
  have hx : b.1 - a.1 = 0 := (mul_eq_zero.mp h1).resolve_left hst0
  have hy : b.2 - a.2 = 0 := (mul_eq_zero.mp h2).resolve_left hst0
  exact hab (Prod.ext (by linarith) (by linarith))

lemma seg_subseg_mem (a b : P) (s u t : ℝ) :
    seg (seg a b s) (seg a b u) t = seg a b ((1 - t) * s + t * u) := by
  ext <;> simp [seg, add2, smul2] <;> ring

lemma convex_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (1 - t) * a + t * b := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · linarith
  · have h1 : 0 ≤ (1 - t) * a := mul_nonneg (by linarith) (le_of_lt ha)
    have h2 : 0 < t * b := mul_pos ht0' hb
    linarith

lemma convex_ge {a b t : ℝ} (hab : a ≤ b) (ht0 : 0 ≤ t) : a ≤ (1 - t) * a + t * b := by
  have : 0 ≤ t * (b - a) := mul_nonneg ht0 (sub_nonneg.mpr hab)
  linarith

lemma convex_le {a b t : ℝ} (hab : a ≤ b) (ht1 : t ≤ 1) : (1 - t) * a + t * b ≤ b := by
  have : 0 ≤ (1 - t) * (b - a) := mul_nonneg (by linarith) (sub_nonneg.mpr hab)
  linarith

lemma convex_gt {a b t : ℝ} (hab : a < b) (ht0 : 0 < t) : a < (1 - t) * a + t * b := by
  have : 0 < t * (b - a) := mul_pos ht0 (sub_pos.mpr hab)
  linarith

/-! ### Part 2: Compactness Distance Helpers -/

lemma exists_pos_dist2_of_isCompact_disjoint {A K : Set P}
    (hA : IsCompact A) (hK : IsCompact K) (hdisj : Disjoint A K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ A, ∀ k ∈ K, δ ≤ dist2 a k := by
  by_cases hAne : A.Nonempty
  · by_cases hKne : K.Nonempty
    · have hprod : IsCompact (A ×ˢ K) := hA.prod hK
      have hne : (A ×ˢ K).Nonempty := hAne.prod hKne
      obtain ⟨⟨a₀, k₀⟩, hmem, hmin⟩ :=
        hprod.exists_isMinOn hne continuous_dist2.continuousOn
      have hne_pt : a₀ ≠ k₀ := fun heq =>
        Set.disjoint_left.mp hdisj hmem.1 (heq ▸ hmem.2)
      refine ⟨dist2 a₀ k₀, (dist2_pos_iff a₀ k₀).mpr hne_pt, ?_⟩
      intro a ha k hk
      exact hmin (a := (a, k)) ⟨ha, hk⟩
    · refine ⟨1, zero_lt_one, ?_⟩
      intro a _ k hk; exact False.elim (hKne ⟨k, hk⟩)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro a ha; exact False.elim (hAne ⟨a, ha⟩)

lemma exists_pos_dist2_of_isCompact_not_mem {p : P} {K : Set P}
    (hK : IsCompact K) (hp : p ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ K, δ ≤ dist2 p k := by
  have hdisj : Disjoint ({p} : Set P) K := Set.disjoint_singleton_left.mpr hp
  obtain ⟨δ, hδ, h⟩ := exists_pos_dist2_of_isCompact_disjoint isCompact_singleton hK hdisj
  exact ⟨δ, hδ, fun k hk => h p rfl k hk⟩

lemma exists_pos_dist2_from_ball {p : P} {r : ℝ} {A : Set P}
    (hA : IsCompact A) (hgt : ∀ a ∈ A, r < dist2 p a) :
    ∃ η : ℝ, 0 < η ∧ ∀ a ∈ A, r + η ≤ dist2 p a := by
  by_cases hAne : A.Nonempty
  · have hcont : Continuous (fun a : P => dist2 p a) :=
      continuous_dist2.comp (continuous_const.prodMk continuous_id)
    obtain ⟨a₀, ha₀, hmin⟩ := hA.exists_isMinOn hAne hcont.continuousOn
    refine ⟨dist2 p a₀ - r, sub_pos.mpr (hgt a₀ ha₀), ?_⟩
    intro a ha
    have hle : dist2 p a₀ ≤ dist2 p a := hmin ha
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro a ha; exact False.elim (hAne ⟨a, ha⟩)

/-! ### Part 3: Last Exit Time from a Closed Ball -/

lemma exists_last_exit_time {p q_end : P} {r : ℝ} {γ : ℝ → P}
    (hr : 0 < r)
    (hcont : ContinuousOn γ (Set.Icc 0 1))
    (h0 : γ 0 = p) (h1 : γ 1 = q_end)
    (hfar : r < dist2 p q_end) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ dist2 p (γ t₀) = r ∧
      ∀ t ∈ Set.Ioc t₀ 1, r < dist2 p (γ t) := by
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | dist2 p (γ t) ≤ r}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [h0, dist2_self]; exact le_of_lt hr
  have hSne : S.Nonempty := ⟨0, h0S⟩
  have hSbdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  have hSclosed : IsClosed S := by
    have hcont_d : ContinuousOn (fun t => dist2 p (γ t)) (Set.Icc 0 1) :=
      (continuous_dist2.comp (continuous_const.prodMk continuous_id)).comp_continuousOn hcont
    have hpre := hcont_d.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := r))
    convert hpre using 1
    ext t; simp [S]
  set t₀ := sSup S
  have ht₀S : t₀ ∈ S := hSclosed.csSup_mem hSne hSbdd
  have ht₀_gt : ∀ t ∈ Set.Ioc t₀ 1, r < dist2 p (γ t) := by
    intro t ht
    by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨⟨le_trans ht₀S.1.1 (le_of_lt ht.1), ht.2⟩, hle⟩
    have : t ≤ t₀ := le_csSup hSbdd htS
    linarith [ht.1]
  have ht₀_lt1 : t₀ < 1 := by
    by_contra hge
    have heq : t₀ = 1 := le_antisymm ht₀S.1.2 (by linarith)
    have hle := ht₀S.2
    rw [heq, h1] at hle
    linarith
  have ht₀_pos : 0 < t₀ := by
    have hcont0 : ContinuousWithinAt (fun t => dist2 p (γ t)) (Set.Icc 0 1) 0 :=
      (continuous_dist2.comp (continuous_const.prodMk continuous_id)).continuousAt.comp_continuousWithinAt
        (hcont 0 ⟨le_rfl, zero_le_one⟩)
    rw [Metric.continuousWithinAt_iff] at hcont0
    obtain ⟨δ, hδ, hball⟩ := hcont0 r hr
    set t₁ := min (δ / 2) 1
    have ht₁_pos : 0 < t₁ := lt_min (by linarith) zero_lt_one
    have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht₁_pos, min_le_right _ _⟩
    have ht₁_dist : dist t₁ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hd := hball ht₁_mem ht₁_dist
    rw [h0, dist2_self, Real.dist_eq, sub_zero, abs_of_nonneg (dist2_nonneg _ _)] at hd
    have ht₁S : t₁ ∈ S := ⟨ht₁_mem, le_of_lt hd⟩
    exact lt_of_lt_of_le ht₁_pos (le_csSup hSbdd ht₁S)
  have ht₀_eq : dist2 p (γ t₀) = r := by
    apply le_antisymm ht₀S.2
    by_contra hlt
    push Not at hlt
    have hcont_t : ContinuousWithinAt (fun t => dist2 p (γ t)) (Set.Icc 0 1) t₀ :=
      (continuous_dist2.comp (continuous_const.prodMk continuous_id)).continuousAt.comp_continuousWithinAt
        (hcont t₀ ht₀S.1)
    rw [Metric.continuousWithinAt_iff] at hcont_t
    obtain ⟨δ, hδ, hball⟩ := hcont_t (r - dist2 p (γ t₀)) (sub_pos.mpr hlt)
    set t₁ := min (t₀ + δ / 2) 1
    have ht₁_gt : t₀ < t₁ := lt_min (by linarith) ht₀_lt1
    have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht₀S.1.1 (le_of_lt ht₁_gt), min_le_right _ _⟩
    have ht₁_dist : dist t₁ t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
      have : t₁ ≤ t₀ + δ / 2 := min_le_left _ _
      linarith
    have hd := hball ht₁_mem ht₁_dist
    rw [Real.dist_eq] at hd
    have hle : dist2 p (γ t₁) ≤ r := by
      have := (abs_lt.mp hd).2; linarith
    have hgt := ht₀_gt t₁ ⟨ht₁_gt, min_le_right _ _⟩
    linarith
  exact ⟨t₀, ht₀_pos, ht₀_lt1, ht₀_eq, ht₀_gt⟩

/-! ### Part 4: Dyadic Path Parameterization on `[0, 1]` -/

lemma exists_dyadic_bin {t : ℝ} (ht : t < 1) :
    ∃ k : ℕ, t < 1 - (1 / 2 : ℝ) ^ (k + 1) := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr ht) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨k, ?_⟩
  have hle : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
    rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  linarith

noncomputable def dyadicBin (t : ℝ) (ht : t < 1) : ℕ :=
  Nat.find (exists_dyadic_bin ht)

lemma dyadicBin_lt {t : ℝ} (ht : t < 1) :
    t < 1 - (1 / 2 : ℝ) ^ (dyadicBin t ht + 1) :=
  Nat.find_spec (exists_dyadic_bin ht)

lemma dyadicBin_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    1 - (1 / 2 : ℝ) ^ (dyadicBin t ht1) ≤ t := by
  cases h : dyadicBin t ht1 with
  | zero => simp [ht0]
  | succ m =>
    have hlt : m < Nat.find (exists_dyadic_bin ht1) := by change m < dyadicBin t ht1; omega
    have hmin := Nat.find_min (exists_dyadic_bin ht1) hlt
    push Not at hmin
    exact hmin

lemma dyadicBin_eq_of_mem {t : ℝ} {k : ℕ} (ht1 : t < 1)
    (hlo : 1 - (1 / 2 : ℝ) ^ k ≤ t) (hhi : t < 1 - (1 / 2 : ℝ) ^ (k + 1)) :
    dyadicBin t ht1 = k := by
  have hle : dyadicBin t ht1 ≤ k := Nat.find_min' (exists_dyadic_bin ht1) hhi
  by_contra hne
  have hlt : dyadicBin t ht1 + 1 ≤ k := by omega
  have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (dyadicBin t ht1 + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
  have hlt2 := dyadicBin_lt ht1
  linarith

noncomputable def dyadicPath (a : ℕ → P) (q_end : P) (t : ℝ) : P :=
  if h : t < 1 then
    if 0 ≤ t then
      let k := dyadicBin t h
      seg (a k) (a (k + 1)) ((2 : ℝ) ^ (k + 1) * (t - (1 - (1 / 2 : ℝ) ^ k)))
    else a 0
  else q_end

lemma dyadicPath_zero (a : ℕ → P) (q_end : P) : dyadicPath a q_end 0 = a 0 := by
  unfold dyadicPath
  rw [dif_pos (by norm_num : (0 : ℝ) < 1), if_pos le_rfl]
  have hk : dyadicBin 0 (by norm_num) = 0 :=
    dyadicBin_eq_of_mem (by norm_num) (by norm_num) (by norm_num)
  simp [hk, seg_zero]

lemma dyadicPath_one (a : ℕ → P) (q_end : P) : dyadicPath a q_end 1 = q_end := by
  unfold dyadicPath
  rw [dif_neg (lt_irrefl 1)]

lemma dyadicPath_eq_on_bin (a : ℕ → P) (q_end : P) (k : ℕ) {t : ℝ}
    (hlo : 1 - (1 / 2 : ℝ) ^ k ≤ t) (hhi : t ≤ 1 - (1 / 2 : ℝ) ^ (k + 1)) :
    dyadicPath a q_end t =
      seg (a k) (a (k + 1)) ((2 : ℝ) ^ (k + 1) * (t - (1 - (1 / 2 : ℝ) ^ k))) := by
  have ht0 : 0 ≤ t := by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have ht1 : t < 1 := by
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith
  rcases lt_or_eq_of_le hhi with hlt | heq
  · unfold dyadicPath
    rw [dif_pos ht1, if_pos ht0]
    simp [dyadicBin_eq_of_mem ht1 hlo hlt]
  · subst heq
    unfold dyadicPath
    rw [dif_pos ht1, if_pos ht0]
    have hhi2 : 1 - (1 / 2 : ℝ) ^ (k + 1) < 1 - (1 / 2 : ℝ) ^ (k + 2) := by
      have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      have h2 : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2) := pow_succ _ _
      linarith
    have hk : dyadicBin (1 - (1 / 2 : ℝ) ^ (k + 1)) ht1 = k + 1 :=
      dyadicBin_eq_of_mem ht1 le_rfl hhi2
    simp only [hk, sub_self, mul_zero, seg_zero]
    have hu : (2 : ℝ) ^ (k + 1) * (1 - (1 / 2 : ℝ) ^ (k + 1) - (1 - (1 / 2 : ℝ) ^ k)) = 1 := by
      have hsub : (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; ring
      have hmul : (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (k + 1) * (1 - (1 / 2 : ℝ) ^ (k + 1) - (1 - (1 / 2 : ℝ) ^ k))
          = (2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1)) := by ring
        _ = (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) := by rw [hsub]
        _ = 1 := hmul
    rw [hu, seg_one]

lemma dyadicPath_mem_seg (a : ℕ → P) (q_end : P) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ (k : ℕ) (u : ℝ), 0 ≤ u ∧ u < 1 ∧ dyadicPath a q_end t = seg (a k) (a (k + 1)) u := by
  let k := dyadicBin t ht1
  have hlo := dyadicBin_le ht0 ht1
  have hhi := dyadicBin_lt ht1
  refine ⟨k, (2 : ℝ) ^ (k + 1) * (t - (1 - (1 / 2 : ℝ) ^ k)), ?_, ?_, ?_⟩
  · positivity [sub_nonneg.mpr hlo]
  · have hmul : (2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
      have hsub : (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; ring
      rw [hsub, ← mul_pow]; norm_num
    have hlt : t - (1 - (1 / 2 : ℝ) ^ k) < (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) := by linarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    nlinarith
  · unfold dyadicPath
    rw [dif_pos ht1, if_pos ht0]

lemma dyadicPath_continuousOn (a : ℕ → P) (q_end : P)
    (hlim : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, dist2 (a k) q_end < ε) :
    ContinuousOn (dyadicPath a q_end) (Set.Icc 0 1) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases lt_or_eq_of_le ht₀.2 with ht₀1 | rfl
  · -- t₀ ∈ [0, 1)
    let k := dyadicBin t₀ ht₀1
    have hlo : 1 - (1 / 2 : ℝ) ^ k ≤ t₀ := dyadicBin_le ht₀.1 ht₀1
    have hhi : t₀ < 1 - (1 / 2 : ℝ) ^ (k + 1) := dyadicBin_lt ht₀1
    let g₁ : ℝ → P := fun t => seg (a k) (a (k + 1)) ((2 : ℝ) ^ (k + 1) * (t - (1 - (1 / 2 : ℝ) ^ k)))
    have hg₁ : Continuous g₁ := by
      unfold g₁; exact (continuous_seg _ _).comp (by fun_prop)
    have hg₁_at : ContinuousAt g₁ t₀ := hg₁.continuousAt
    rw [Metric.continuousAt_iff] at hg₁_at
    obtain ⟨δ₁, hδ₁, hball₁⟩ := hg₁_at ε hε
    have heq₀ : dyadicPath a q_end t₀ = g₁ t₀ :=
      dyadicPath_eq_on_bin a q_end k hlo (le_of_lt hhi)
    rcases lt_or_eq_of_le hlo with hstrict | hleft
    · -- strictly inside bin k
      set δ := min δ₁ (min (t₀ - (1 - (1 / 2 : ℝ) ^ k)) ((1 - (1 / 2 : ℝ) ^ (k + 1)) - t₀))
      have hδ : 0 < δ := lt_min hδ₁ (lt_min (sub_pos.mpr hstrict) (sub_pos.mpr hhi))
      refine ⟨δ, hδ, ?_⟩
      intro t _ htd
      rw [Real.dist_eq] at htd
      have h1 : |t - t₀| < δ₁ := lt_of_lt_of_le htd (min_le_left _ _)
      have h2 : |t - t₀| < t₀ - (1 - (1 / 2 : ℝ) ^ k) :=
        lt_of_lt_of_le htd (le_trans (min_le_right _ _) (min_le_left _ _))
      have h3 : |t - t₀| < (1 - (1 / 2 : ℝ) ^ (k + 1)) - t₀ :=
        lt_of_lt_of_le htd (le_trans (min_le_right _ _) (min_le_right _ _))
      have hlo_t : 1 - (1 / 2 : ℝ) ^ k ≤ t := by linarith [(abs_lt.mp h2).1]
      have hhi_t : t ≤ 1 - (1 / 2 : ℝ) ^ (k + 1) := by linarith [(abs_lt.mp h3).2]
      rw [dyadicPath_eq_on_bin a q_end k hlo_t hhi_t, heq₀]
      exact hball₁ (by rwa [Real.dist_eq])
    · -- t₀ = 1 - 2^{-k}
      cases hk : k with
      | zero =>
        -- t₀ = 0
        have ht0z : t₀ = 0 := by rw [← hleft, hk]; norm_num
        set δ := min δ₁ (1 / 2 : ℝ)
        have hδ : 0 < δ := lt_min hδ₁ (by norm_num)
        refine ⟨δ, hδ, ?_⟩
        intro t ht htd
        rw [Real.dist_eq] at htd
        have h1 : |t - t₀| < δ₁ := lt_of_lt_of_le htd (min_le_left _ _)
        have h2 : |t - t₀| < 1 / 2 := lt_of_lt_of_le htd (min_le_right _ _)
        have hlo_t : 1 - (1 / 2 : ℝ) ^ k ≤ t := by rw [hk]; simp [ht.1]
        have hhi_t : t ≤ 1 - (1 / 2 : ℝ) ^ (k + 1) := by
          rw [hk]; linarith [(abs_lt.mp h2).2, ht0z]
        rw [dyadicPath_eq_on_bin a q_end k hlo_t hhi_t, heq₀]
        exact hball₁ (by rwa [Real.dist_eq])
      | succ m =>
        -- t₀ = 1 - 2^{-(m+1)}, join of bin m and bin m+1
        let g₀ : ℝ → P := fun t => seg (a m) (a (m + 1)) ((2 : ℝ) ^ (m + 1) * (t - (1 - (1 / 2 : ℝ) ^ m)))
        have hg₀ : Continuous g₀ := by
          unfold g₀; exact (continuous_seg _ _).comp (by fun_prop)
        have hg₀_at : ContinuousAt g₀ t₀ := hg₀.continuousAt
        rw [Metric.continuousAt_iff] at hg₀_at
        obtain ⟨δ₀, hδ₀, hball₀⟩ := hg₀_at ε hε
        have hlo_m : 1 - (1 / 2 : ℝ) ^ m < t₀ := by
          rw [← hleft, hk, pow_succ]
          have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
          linarith
        have heq₀' : dyadicPath a q_end t₀ = g₀ t₀ :=
          dyadicPath_eq_on_bin a q_end m (le_of_lt hlo_m) (by rw [← hleft, hk])
        set δ := min (min δ₀ δ₁) (min (t₀ - (1 - (1 / 2 : ℝ) ^ m)) ((1 - (1 / 2 : ℝ) ^ (k + 1)) - t₀))
        have hδ : 0 < δ :=
          lt_min (lt_min hδ₀ hδ₁) (lt_min (sub_pos.mpr hlo_m) (sub_pos.mpr hhi))
        refine ⟨δ, hδ, ?_⟩
        intro t _ htd
        rw [Real.dist_eq] at htd
        rcases le_or_gt t t₀ with hle | hgt
        · have h0 : |t - t₀| < δ₀ :=
            lt_of_lt_of_le htd (le_trans (min_le_left _ _) (min_le_left _ _))
          have h2 : |t - t₀| < t₀ - (1 - (1 / 2 : ℝ) ^ m) :=
            lt_of_lt_of_le htd (le_trans (min_le_right _ _) (min_le_left _ _))
          have hlo_t : 1 - (1 / 2 : ℝ) ^ m ≤ t := by linarith [(abs_lt.mp h2).1]
          have hhi_t : t ≤ 1 - (1 / 2 : ℝ) ^ (m + 1) := by rw [← hk, hleft]; exact hle
          rw [dyadicPath_eq_on_bin a q_end m hlo_t hhi_t, heq₀']
          exact hball₀ (by rwa [Real.dist_eq])
        · have h1 : |t - t₀| < δ₁ :=
            lt_of_lt_of_le htd (le_trans (min_le_left _ _) (min_le_right _ _))
          have h3 : |t - t₀| < (1 - (1 / 2 : ℝ) ^ (k + 1)) - t₀ :=
            lt_of_lt_of_le htd (le_trans (min_le_right _ _) (min_le_right _ _))
          have hlo_t : 1 - (1 / 2 : ℝ) ^ k ≤ t := by rw [hleft]; exact le_of_lt hgt
          have hhi_t : t ≤ 1 - (1 / 2 : ℝ) ^ (k + 1) := by linarith [(abs_lt.mp h3).2]
          rw [dyadicPath_eq_on_bin a q_end k hlo_t hhi_t, heq₀]
          exact hball₁ (by rwa [Real.dist_eq])
  · -- t₀ = 1
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨(1 / 2 : ℝ) ^ N, by positivity, ?_⟩
    intro t ht htd
    rw [dyadicPath_one]
    rcases lt_or_eq_of_le ht.2 with ht1 | rfl
    · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht1)] at htd
      have hge : 1 - (1 / 2 : ℝ) ^ N < t := by linarith
      let k := dyadicBin t ht1
      have hhi := dyadicBin_lt ht1
      have hkN : N ≤ k := by
        by_contra hlt
        push Not at hlt
        have hle : k + 1 ≤ N := by omega
        have hpow : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ (k + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
        linarith
      have hlo := dyadicBin_le ht.1 ht1
      have hpt : dyadicPath a q_end t =
          seg (a k) (a (k + 1)) ((2 : ℝ) ^ (k + 1) * (t - (1 - (1 / 2 : ℝ) ^ k))) := by
        unfold dyadicPath; rw [dif_pos ht1, if_pos ht.1]
      set u := (2 : ℝ) ^ (k + 1) * (t - (1 - (1 / 2 : ℝ) ^ k))
      have hu0 : 0 ≤ u := by positivity [sub_nonneg.mpr hlo]
      have hu1 : u ≤ 1 := by
        have hmul : (2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
          have hsub : (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by
            rw [pow_succ]; ring
          rw [hsub, ← mul_pow]; norm_num
        have hlt2 : t - (1 - (1 / 2 : ℝ) ^ k) ≤ (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) := by
          linarith
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
        nlinarith
      calc dist (dyadicPath a q_end t) q_end
          ≤ dist2 (dyadicPath a q_end t) q_end := dist_le_dist2 _ _
        _ = dist2 (seg (a k) (a (k + 1)) u) q_end := by rw [hpt]
        _ ≤ (1 - u) * dist2 (a k) q_end + u * dist2 (a (k + 1)) q_end :=
            dist2_seg_le_max _ _ _ hu0 hu1
        _ < (1 - u) * ε + u * ε := by
            have h1 := hN k hkN
            have h2 := hN (k + 1) (by omega)
            rcases eq_or_lt_of_le hu0 with hu0' | hu0'
            · rw [← hu0']; linarith
            · nlinarith
        _ = ε := by ring
    · rw [dyadicPath_one, dist_self]; exact hε

lemma dyadicPath_injOn (a : ℕ → P) (q_end : P)
    (hneq : ∀ k, a k ≠ a (k + 1))
    (hadj : ∀ k u₁ u₂, u₁ ∈ Set.Ico (0 : ℝ) 1 → u₂ ∈ Set.Ico (0 : ℝ) 1 →
      seg (a k) (a (k + 1)) u₁ ≠ seg (a (k + 1)) (a (k + 2)) u₂)
    (hfar : ∀ k r, k + 2 ≤ r → ∀ u₁ ∈ Set.Icc (0 : ℝ) 1, ∀ u₂ ∈ Set.Icc (0 : ℝ) 1,
      seg (a k) (a (k + 1)) u₁ ≠ seg (a r) (a (r + 1)) u₂)
    (hend : ∀ k u, u ∈ Set.Icc (0 : ℝ) 1 → seg (a k) (a (k + 1)) u ≠ q_end) :
    Set.InjOn (dyadicPath a q_end) (Set.Icc 0 1) := by
  intro s hs t ht heq
  rcases lt_or_eq_of_le hs.2 with hs1 | rfl
  · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
    · let ks := dyadicBin s hs1
      let kt := dyadicBin t ht1
      have hs_lo := dyadicBin_le hs.1 hs1
      have hs_hi := dyadicBin_lt hs1
      have ht_lo := dyadicBin_le ht.1 ht1
      have ht_hi := dyadicBin_lt ht1
      set us := (2 : ℝ) ^ (ks + 1) * (s - (1 - (1 / 2 : ℝ) ^ ks))
      set ut := (2 : ℝ) ^ (kt + 1) * (t - (1 - (1 / 2 : ℝ) ^ kt))
      have hus : us ∈ Set.Ico (0 : ℝ) 1 := by
        refine ⟨by positivity [sub_nonneg.mpr hs_lo], ?_⟩
        have hmul : (2 : ℝ) ^ (ks + 1) * ((1 / 2 : ℝ) ^ ks - (1 / 2 : ℝ) ^ (ks + 1)) = 1 := by
          have : (1 / 2 : ℝ) ^ ks - (1 / 2 : ℝ) ^ (ks + 1) = (1 / 2 : ℝ) ^ (ks + 1) := by
            rw [pow_succ]; ring
          rw [this, ← mul_pow]; norm_num
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (ks + 1) := by positivity
        nlinarith
      have hut : ut ∈ Set.Ico (0 : ℝ) 1 := by
        refine ⟨by positivity [sub_nonneg.mpr ht_lo], ?_⟩
        have hmul : (2 : ℝ) ^ (kt + 1) * ((1 / 2 : ℝ) ^ kt - (1 / 2 : ℝ) ^ (kt + 1)) = 1 := by
          have : (1 / 2 : ℝ) ^ kt - (1 / 2 : ℝ) ^ (kt + 1) = (1 / 2 : ℝ) ^ (kt + 1) := by
            rw [pow_succ]; ring
          rw [this, ← mul_pow]; norm_num
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (kt + 1) := by positivity
        nlinarith
      have hseg : seg (a ks) (a (ks + 1)) us = seg (a kt) (a (kt + 1)) ut := by
        unfold dyadicPath at heq
        rw [dif_pos hs1, if_pos hs.1, dif_pos ht1, if_pos ht.1] at heq
        exact heq
      rcases lt_trichotomy ks kt with hlt | hkeq | hgt
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hsucc | h2
        · rw [← hsucc] at hseg
          exact False.elim (hadj ks us ut hus hut hseg)
        · exact False.elim (hfar ks kt (by omega) us ⟨hus.1, le_of_lt hus.2⟩
            ut ⟨hut.1, le_of_lt hut.2⟩ hseg)
      · rw [hkeq] at hseg
        have hu_eq : us = ut := seg_injective (hneq kt) hseg
        have h2pos : (2 : ℝ) ^ (kt + 1) ≠ 0 := by positivity
        have hsub : s - (1 - (1 / 2 : ℝ) ^ kt) = t - (1 - (1 / 2 : ℝ) ^ kt) := by
          apply mul_left_cancel₀ h2pos
          simpa [us, ut, hkeq] using hu_eq
        linarith
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with hsucc | h2
        · rw [← hsucc] at hseg
          exact False.elim (hadj kt ut us hut hus hseg.symm)
        · exact False.elim (hfar kt ks (by omega) ut ⟨hut.1, le_of_lt hut.2⟩
            us ⟨hus.1, le_of_lt hus.2⟩ hseg.symm)
    · rw [dyadicPath_one] at heq
      obtain ⟨k, u, hu0, hu1, hpt⟩ := dyadicPath_mem_seg a q_end hs.1 hs1
      exact False.elim (hend k u ⟨hu0, le_of_lt hu1⟩ (hpt.symm.trans heq))
  · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
    · rw [dyadicPath_one] at heq
      obtain ⟨k, u, hu0, hu1, hpt⟩ := dyadicPath_mem_seg a q_end ht.1 ht1
      exact False.elim (hend k u ⟨hu0, le_of_lt hu1⟩ (hpt.symm.trans heq.symm))
    · rfl

/-! ### Part 5: Block-Tube PL Approximation + Finite Greedy Loop Erasure -/

/-- Auxiliary cumulative minimum of a positive sequence on `ℕ`. -/
noncomputable def cumMin (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n + 1 => min (cumMin f n) (f (n + 1))

lemma cumMin_pos {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) : ∀ n, 0 < cumMin f n
  | 0 => hf 0
  | n + 1 => lt_min (cumMin_pos hf n) (hf (n + 1))

lemma cumMin_le_self (f : ℕ → ℝ) : ∀ n, cumMin f n ≤ f n
  | 0 => le_rfl
  | _ + 1 => min_le_right _ _

lemma cumMin_antitone (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) : cumMin f n ≤ cumMin f m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (min_le_left _ _) ih

lemma cumMin_le_of_le (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) : cumMin f n ≤ f m :=
  le_trans (cumMin_antitone f h) (cumMin_le_self f m)

/-- Construct a chained infinite polyline approximating `γ` on `[t₀, 1)` with finite block reach,
uniform clearance from `K` and `B̄(p, r₂)`, and convergence to `q_end`. -/
lemma exists_block_tube_polyline {p q_end : P} {r₁ r₂ t₀ : ℝ} {γ : ℝ → P} {K : Set P}
    (_hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1)
    (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hinj : Set.InjOn γ (Set.Icc 0 1))
    (h1 : γ 1 = q_end)
    (ht₀_eq : dist2 p (γ t₀) = r₂)
    (ht₀_gt : ∀ t ∈ Set.Ioc t₀ 1, r₂ < dist2 p (γ t))
    (hK : IsCompact K)
    (hK_disj : ∀ t ∈ Set.Ico t₀ 1, γ t ∉ K) :
    ∃ (a : ℕ → P) (η : ℝ) (ρ : ℕ → ℝ) (κ : ℕ → ℝ) (N : ℕ → ℕ),
      0 < η ∧
      a 0 = γ t₀ ∧
      (∀ n, a n ≠ a (n + 1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (3 * r₂ + r₁) / 4 ≤ dist2 p (seg (a 0) (a 1) t)) ∧
      r₂ < dist2 p (a 1) ∧
      dist2 (a 0) (a 1) < (r₂ - r₁) / 4 ∧
      (∀ n, 1 ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1, r₂ + η ≤ dist2 p (seg (a n) (a (n + 1)) t)) ∧
      (∀ n, 0 < κ n ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k ∈ K, κ n ≤ dist2 (seg (a n) (a (n + 1)) t) k) ∧
      (∀ n, 0 < ρ n ∧ ∀ m, N n < m → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ρ n ≤ dist2 (seg (a n) (a (n + 1)) s) (seg (a m) (a (m + 1)) t)) ∧
      (∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist2 (seg (a n) (a (n + 1)) t) q_end < ε) := by
  -- Step 1: fix b₁ = (t₀ + 1) / 2 and find clearance of γ(t₀) from γ([b₁, 1]) and K.
  let b_mid := (t₀ + 1) / 2
  have hb_lo : t₀ < b_mid := by dsimp only [b_mid]; linarith
  have hb_hi : b_mid < 1 := by dsimp only [b_mid]; linarith
  have hTail0_comp : IsCompact (γ '' Set.Icc b_mid 1) :=
    isCompact_Icc.image_of_continuousOn (hcont.mono (fun t ht => ⟨by linarith [ht.1], ht.2⟩))
  have hgt0_not_tail : γ t₀ ∉ γ '' Set.Icc b_mid 1 := by
    rintro ⟨t, ht, heq⟩
    have := hinj ⟨le_of_lt ht₀0, le_of_lt ht₀1⟩ ⟨by linarith [ht.1], ht.2⟩ heq.symm
    linarith [ht.1]
  obtain ⟨δ_star, hδ_star, hδ_star_le⟩ :=
    exists_pos_dist2_of_isCompact_not_mem hTail0_comp hgt0_not_tail
  obtain ⟨δ_k0, hδ_k0, hδ_k0_le⟩ :=
    exists_pos_dist2_of_isCompact_not_mem hK (hK_disj t₀ ⟨le_rfl, ht₀1⟩)
  -- Pick s₁ ∈ (t₀, b_mid) so dist2 (γ t₀) (γ s₁) < min((r₂ - r₁)/4, δ_k0/2, δ_star/4)
  set eps0 := min ((r₂ - r₁) / 4) (min (δ_k0 / 2) (δ_star / 4))
  have heps0 : 0 < eps0 := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hcont_t0 : ContinuousWithinAt γ (Set.Icc 0 1) t₀ := hcont t₀ ⟨le_of_lt ht₀0, le_of_lt ht₀1⟩
  rw [Metric.continuousWithinAt_iff] at hcont_t0
  obtain ⟨d0, hd0, hball0⟩ := hcont_t0 (eps0 / 2) (by linarith)
  set s₁ := min (t₀ + d0 / 2) ((t₀ + b_mid) / 2)
  have hs₁_gt : t₀ < s₁ := lt_min (by linarith) (by linarith)
  have hs₁_lt : s₁ < b_mid := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hs₁_mem : s₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hs₁_dist : dist2 (γ t₀) (γ s₁) < eps0 := by
    have hd : dist s₁ t₀ < d0 := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs₁_gt)]
      have : s₁ ≤ t₀ + d0 / 2 := min_le_left _ _
      linarith
    have hγd := hball0 hs₁_mem hd
    rw [dist2_comm]
    calc dist2 (γ s₁) (γ t₀) ≤ 2 * dist (γ s₁) (γ t₀) := dist2_le_two_mul_dist _ _
      _ < 2 * (eps0 / 2) := by linarith
      _ = eps0 := by ring
  -- Uniform distance η₀ > 0 from B̄(p, r₂) to γ([s₁, 1])
  have hRest_comp : IsCompact (γ '' Set.Icc s₁ 1) :=
    isCompact_Icc.image_of_continuousOn (hcont.mono (fun t ht => ⟨by linarith [ht.1], ht.2⟩))
  obtain ⟨η₀, hη₀, hη₀_le⟩ := exists_pos_dist2_from_ball hRest_comp (by
    rintro _ ⟨t, ht, rfl⟩
    exact ht₀_gt t ⟨lt_of_lt_of_le hs₁_gt ht.1, ht.2⟩)
  -- Block endpoints b : ℕ → ℝ: b 0 = s₁, b (k+1) = 1 - (1 - b_mid) * (1/2)^k
  let b : ℕ → ℝ := fun k =>
    match k with
    | 0 => s₁
    | k + 1 => 1 - (1 - b_mid) * (1 / 2 : ℝ) ^ k
  have hb_mono : ∀ k, b k < b (k + 1) := by
    intro k
    cases k with
    | zero => simpa [b] using hs₁_lt
    | succ m =>
      simp only [b, pow_succ]
      have hpos : (0 : ℝ) < (1 - b_mid) * (1 / 2 : ℝ) ^ m := by positivity [sub_pos.mpr hb_hi]
      linarith
  have hb_le : ∀ {j k}, j ≤ k → b j ≤ b k := by
    intro j k hjk
    induction hjk with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (le_of_lt (hb_mono _))
  have hb_lt1 : ∀ k, b k < 1 := by
    intro k
    cases k with
    | zero => simpa [b] using lt_trans hs₁_lt hb_hi
    | succ m =>
      simp only [b]
      have hpos : (0 : ℝ) < (1 - b_mid) * (1 / 2 : ℝ) ^ m := by positivity [sub_pos.mpr hb_hi]
      linarith
  have hb_ge_s1 : ∀ k, s₁ ≤ b k := fun k => hb_le (Nat.zero_le k)
  -- For each k ≥ 1, block A k = γ([b(k-1), b k]) is compact and disjoint from K and T k = γ([b(k+1), 1])
  have hblock_gap : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧
      (k = 0 → δ = 3 * δ_star / 4) ∧
      (1 ≤ k →
        (∀ t ∈ Set.Icc (b (k - 1)) (b k), ∀ x ∈ K, δ ≤ dist2 (γ t) x) ∧
        (∀ t ∈ Set.Icc (b (k - 1)) (b k), ∀ s ∈ Set.Icc (b (k + 1)) 1,
          δ ≤ dist2 (γ t) (γ s))) := by
    intro k
    cases k with
    | zero =>
      exact ⟨3 * δ_star / 4, by linarith, fun _ => rfl, fun h => by omega⟩
    | succ m =>
      have hAcomp : IsCompact (γ '' Set.Icc (b m) (b (m + 1))) :=
        isCompact_Icc.image_of_continuousOn
          (hcont.mono (fun t ht => ⟨by linarith [hb_ge_s1 m, ht.1], by linarith [hb_lt1 (m + 1), ht.2]⟩))
      have hTcomp : IsCompact (γ '' Set.Icc (b (m + 2)) 1) :=
        isCompact_Icc.image_of_continuousOn
          (hcont.mono (fun t ht => ⟨by linarith [hb_ge_s1 (m + 2), ht.1], ht.2⟩))
      have hdisjK : Disjoint (γ '' Set.Icc (b m) (b (m + 1))) K := by
        rw [Set.disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ hx
        exact hK_disj t ⟨by linarith [hb_ge_s1 m, ht.1], lt_of_le_of_lt ht.2 (hb_lt1 (m + 1))⟩ hx
      have hdisjT : Disjoint (γ '' Set.Icc (b m) (b (m + 1))) (γ '' Set.Icc (b (m + 2)) 1) := by
        rw [Set.disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, heq⟩
        have hts := hinj ⟨by linarith [hb_ge_s1 m, ht.1], by linarith [hb_lt1 (m + 1), ht.2]⟩
          ⟨by linarith [hb_ge_s1 (m + 2), hs.1], hs.2⟩ heq.symm
        have hlt := hb_mono (m + 1)
        linarith [ht.2, hs.1]
      obtain ⟨dK, hdK, hleK⟩ := exists_pos_dist2_of_isCompact_disjoint hAcomp hK hdisjK
      obtain ⟨dT, hdT, hleT⟩ := exists_pos_dist2_of_isCompact_disjoint hAcomp hTcomp hdisjT
      refine ⟨min dK dT, lt_min hdK hdT, fun h => by omega, fun _ => ⟨?_, ?_⟩⟩
      · intro t ht x hx
        exact le_trans (min_le_left _ _) (hleK (γ t) ⟨t, ht, rfl⟩ x hx)
      · intro t ht s hs
        exact le_trans (min_le_right _ _) (hleT (γ t) ⟨t, ht, rfl⟩ (γ s) ⟨s, hs, rfl⟩)
  choose δ hδ_pos hδ_zero hδ_succ using hblock_gap
  -- Tube radius τ k for block k ≥ 1: τ k = (1/4) * min(cumMin δ k, min (η₀ / 2) (1 / (k + 1)))
  let τ : ℕ → ℝ := fun k => min (cumMin δ k / 4) (min (η₀ / 2) (1 / ((k : ℝ) + 1)))
  have hτ_pos : ∀ k, 0 < τ k := fun k =>
    lt_min (by linarith [cumMin_pos hδ_pos k]) (lt_min (by linarith) (by positivity))
  -- For each k ≥ 1, pick M k ≥ 1 so that subdividing [b(k-1), b k] into M k equal steps gives
  -- dist2 (γ s) (γ t) < τ k on every subinterval.
  have hsubdiv : ∀ k : ℕ, ∃ M : ℕ, 1 ≤ M ∧
      (k = 0 → M = 1) ∧
      (1 ≤ k → ∀ s ∈ Set.Icc (b (k - 1)) (b k), ∀ t ∈ Set.Icc (b (k - 1)) (b k),
        |s - t| ≤ (b k - b (k - 1)) / (M : ℝ) → dist2 (γ s) (γ t) < τ k) := by
    intro k
    cases k with
    | zero => exact ⟨1, le_rfl, fun _ => rfl, fun h => by omega⟩
    | succ m =>
      have hcont_m : ContinuousOn γ (Set.Icc (b m) (b (m + 1))) :=
        hcont.mono (fun t ht => ⟨by linarith [hb_ge_s1 m, ht.1], by linarith [hb_lt1 (m + 1), ht.2]⟩)
      have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont_m
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨d, hd, hball⟩ := huc (τ (m + 1) / 2) (by linarith [hτ_pos (m + 1)])
      obtain ⟨M, hM⟩ := exists_nat_gt ((b (m + 1) - b m) / d)
      refine ⟨M + 1, by omega, fun h => by omega, fun _ s hs t ht hst => ?_⟩
      have hstep : (b (m + 1) - b m) / ((M + 1 : ℕ) : ℝ) < d := by
        have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_iff₀ hM1]
        have hM' : (b (m + 1) - b m) / d < (M : ℝ) + 1 := by linarith
        have hmul := (div_lt_iff₀ hd).mp hM'
        push_cast; linarith
      have hd_st : dist s t < d := by
        rw [Real.dist_eq]; exact lt_of_le_of_lt hst hstep
      calc dist2 (γ s) (γ t) ≤ 2 * dist (γ s) (γ t) := dist2_le_two_mul_dist _ _
        _ < 2 * (τ (m + 1) / 2) := by linarith [hball s hs t ht hd_st]
        _ = τ (m + 1) := by ring
  choose M hM_ge1 hM_zero hM_step using hsubdiv
  -- Cumulative offset off : ℕ → ℕ
  let off : ℕ → ℕ := Nat.rec 0 (fun k acc => acc + M k)
  have hoff_zero : off 0 = 0 := rfl
  have hoff_succ : ∀ k, off (k + 1) = off k + M k := fun _ => rfl
  have hoff_one : off 1 = 1 := by simp [hoff_succ, hoff_zero, hM_zero 0 rfl]
  have hoff_strictMono : StrictMono off := by
    refine strictMono_nat_of_lt_succ (fun k => ?_)
    rw [hoff_succ]; have := hM_ge1 k; omega
  have hoff_ge : ∀ k, k ≤ off k := fun k => hoff_strictMono.id_le k
  -- Block index blk n := Nat.find (∃ k, n < off (k + 1))
  have hblk_ex : ∀ n, ∃ k, n < off (k + 1) := fun n =>
    ⟨n, lt_of_le_of_lt (hoff_ge n) (hoff_strictMono (Nat.lt_succ_self n))⟩
  let blk : ℕ → ℕ := fun n => Nat.find (hblk_ex n)
  have hblk_lt : ∀ n, n < off (blk n + 1) := fun n => Nat.find_spec (hblk_ex n)
  have hblk_le : ∀ n, off (blk n) ≤ n := by
    intro n
    cases h : blk n with
    | zero => simp [hoff_zero]
    | succ m =>
      have hlt : m < Nat.find (hblk_ex n) := by change m < blk n; omega
      have := Nat.find_min (hblk_ex n) hlt
      omega
  have hblk_eq : ∀ n k, off k ≤ n → n < off (k + 1) → blk n = k := by
    intro n k hlo hhi
    have hle : blk n ≤ k := Nat.find_min' (hblk_ex n) hhi
    by_contra hne
    have hlt : blk n + 1 ≤ k := by omega
    have h1 := hoff_strictMono.monotone hlt
    have h2 := hblk_lt n
    omega
  have hblk_zero : blk 0 = 0 := hblk_eq 0 0 (by simp [hoff_zero]) (by simp [hoff_one])
  have hblk_ge1 : ∀ n, 1 ≤ n → 1 ≤ blk n := by
    intro n hn
    by_contra h0
    have hbz : blk n = 0 := by omega
    have hlt := hblk_lt n; rw [hbz] at hlt; change n < off 1 at hlt; rw [hoff_one] at hlt; omega
  have hblk_mono : Monotone blk := by
    intro m n hmn
    exact Nat.find_min' (hblk_ex m) (lt_of_le_of_lt hmn (hblk_lt n))
  have hblk_ge_of_off : ∀ k n, off k ≤ n → k ≤ blk n := by
    intro k n hkn
    by_contra hlt
    have : blk n + 1 ≤ k := by omega
    have := hoff_strictMono.monotone this
    have := hblk_lt n
    omega
  -- Time sequence tSeq : ℕ → ℝ
  let tSeq : ℕ → ℝ := fun n =>
    if n = 0 then t₀
    else
      let k := blk n
      b (k - 1) + ((n - off k : ℕ) : ℝ) / (M k : ℝ) * (b k - b (k - 1))
  have htSeq_zero : tSeq 0 = t₀ := if_pos rfl
  have htSeq_off : ∀ k, 1 ≤ k → tSeq (off k) = b (k - 1) := by
    intro k hk
    have hne : off k ≠ 0 := by have := hoff_ge k; omega
    have hbk : blk (off k) = k :=
      hblk_eq (off k) k le_rfl (hoff_strictMono (Nat.lt_succ_self k))
    simp [tSeq, hne, hbk]
  have htSeq_one : tSeq 1 = s₁ := by
    rw [← hoff_one, htSeq_off 1 le_rfl]; rfl
  -- For n ≥ 1 with k = blk n ≥ 1: both tSeq n and tSeq (n+1) lie in [b(k-1), b k],
  -- with tSeq n < tSeq (n+1) and tSeq (n+1) - tSeq n = (b k - b (k - 1)) / M k.
  have htSeq_step : ∀ n, 1 ≤ n →
      let k := blk n
      tSeq n ∈ Set.Icc (b (k - 1)) (b k) ∧
      tSeq (n + 1) ∈ Set.Icc (b (k - 1)) (b k) ∧
      tSeq n < tSeq (n + 1) ∧
      tSeq (n + 1) - tSeq n = (b k - b (k - 1)) / (M k : ℝ) := by
    intro n hn
    set k := blk n
    have hk1 : 1 ≤ k := hblk_ge1 n hn
    have hne : n ≠ 0 := by omega
    have hlo_n : off k ≤ n := hblk_le n
    have hhi_n : n < off (k + 1) := hblk_lt n
    have hhi_n' : n - off k < M k := by rw [hoff_succ] at hhi_n; omega
    have hMk_pos : (0 : ℝ) < (M k : ℝ) := by have := hM_ge1 k; positivity
    have hbk_pos : 0 < b k - b (k - 1) := by
      have hk' : k = (k - 1) + 1 := by omega
      have hbm := hb_mono (k - 1); rw [← hk'] at hbm; linarith
    have ht_n_eq : tSeq n = b (k - 1) + ((n - off k : ℕ) : ℝ) / (M k : ℝ) * (b k - b (k - 1)) := by
      simp [tSeq, hne, k]
    have ht_n_mem : tSeq n ∈ Set.Icc (b (k - 1)) (b k) := by
      rw [ht_n_eq]
      have hfrac_le : ((n - off k : ℕ) : ℝ) / (M k : ℝ) ≤ 1 := by
        rw [div_le_one hMk_pos]; exact_mod_cast le_of_lt hhi_n'
      have hterm_nn : 0 ≤ ((n - off k : ℕ) : ℝ) / (M k : ℝ) * (b k - b (k - 1)) := by
        positivity
      exact ⟨by linarith, by nlinarith⟩
    have ht_next_eq :
        tSeq (n + 1) = b (k - 1) + (((n - off k : ℕ) : ℝ) + 1) / (M k : ℝ) * (b k - b (k - 1)) := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hhi_n) with hlt_next | heq_next
      · have hbk1 : blk (n + 1) = k := hblk_eq (n + 1) k (by omega) hlt_next
        have hsub : n + 1 - off k = (n - off k) + 1 := by omega
        simp only [tSeq, Nat.succ_ne_zero, ↓reduceIte, hbk1, hsub, Nat.cast_add, Nat.cast_one]
      · have heq_next' : n + 1 = off (k + 1) := heq_next
        have heq1 : tSeq (n + 1) = b k := by
          rw [heq_next', htSeq_off (k + 1) (by omega)]; simp
        have hr : (n - off k) + 1 = M k := by rw [hoff_succ] at heq_next'; omega
        have hr' : ((n - off k : ℕ) : ℝ) + 1 = (M k : ℝ) := by exact_mod_cast hr
        rw [heq1, hr', div_self (ne_of_gt hMk_pos), one_mul]
        ring
    have ht_next_mem : tSeq (n + 1) ∈ Set.Icc (b (k - 1)) (b k) := by
      rw [ht_next_eq]
      have hfrac_le : (((n - off k : ℕ) : ℝ) + 1) / (M k : ℝ) ≤ 1 := by
        rw [div_le_one hMk_pos]
        have : (n - off k) + 1 ≤ M k := by omega
        exact_mod_cast this
      have hterm_nn : 0 ≤ (((n - off k : ℕ) : ℝ) + 1) / (M k : ℝ) * (b k - b (k - 1)) := by
        positivity
      exact ⟨by linarith, by nlinarith⟩
    have hdiff : tSeq (n + 1) - tSeq n = (b k - b (k - 1)) / (M k : ℝ) := by
      rw [ht_next_eq, ht_n_eq]; ring
    exact ⟨ht_n_mem, ht_next_mem, by linarith [div_pos hbk_pos hMk_pos], hdiff⟩
  -- Define vertices a n := γ (tSeq n)
  let a : ℕ → P := fun n => γ (tSeq n)
  have ha0 : a 0 = γ t₀ := by simp [a, htSeq_zero]
  have ha1 : a 1 = γ s₁ := by simp [a, htSeq_one]
  -- Segment lengths in block k ≥ 1 are < τ k
  have hseg_len : ∀ n, 1 ≤ n → dist2 (a n) (a (n + 1)) < τ (blk n) := by
    intro n hn
    obtain ⟨hm1, hm2, hlt, hdiff⟩ := htSeq_step n hn
    have hk1 : 1 ≤ blk n := hblk_ge1 n hn
    apply hM_step (blk n) hk1 (tSeq n) hm1 (tSeq (n + 1)) hm2
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, hdiff]
  -- Every point on seg (a n) (a (n+1)) for n ≥ 1 is within τ (blk n) of a n = γ (tSeq n)
  have hseg_near : ∀ n, 1 ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist2 (seg (a n) (a (n + 1)) t) (a n) < τ (blk n) := by
    intro n hn t ht
    rw [dist2_seg_start (a n) (a (n + 1)) ht.1, dist2_comm]
    calc t * dist2 (a n) (a (n + 1))
        ≤ 1 * dist2 (a n) (a (n + 1)) :=
          mul_le_mul_of_nonneg_right ht.2 (dist2_nonneg _ _)
      _ = dist2 (a n) (a (n + 1)) := one_mul _
      _ < τ (blk n) := hseg_len n hn
  refine ⟨a, η₀ / 2, fun n => (if n = 0 then δ_star / 2 else δ (blk n) / 2),
          fun n => (if n = 0 then δ_k0 / 2 else 3 * δ (blk n) / 4),
          fun n => off (blk n + 2) - 1, ?_, ha0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · -- a n ≠ a (n + 1)
    intro n heq
    cases n with
    | zero =>
      rw [ha0, ha1] at heq
      have := hinj ⟨le_of_lt ht₀0, le_of_lt ht₀1⟩ hs₁_mem heq
      linarith
    | succ m =>
      obtain ⟨hm1, hm2, hlt, _⟩ := htSeq_step (m + 1) (Nat.succ_pos m)
      have hk1 : 1 ≤ blk (m + 1) := hblk_ge1 (m + 1) (Nat.succ_pos m)
      have h1_mem : tSeq (m + 1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hb_ge_s1 (blk (m + 1) - 1), hm1.1],
         by linarith [hb_lt1 (blk (m + 1)), hm1.2]⟩
      have h2_mem : tSeq (m + 2) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hb_ge_s1 (blk (m + 1) - 1), hm2.1],
         by linarith [hb_lt1 (blk (m + 1)), hm2.2]⟩
      have := hinj h1_mem h2_mem heq
      linarith
  · -- segment 0 stays at dist ≥ (3r₂ + r₁)/4 from p
    intro t ht
    have htri := dist2_triangle p (seg (a 0) (a 1) t) (a 0)
    rw [dist2_seg_start (a 0) (a 1) ht.1, dist2_comm (a 1) (a 0)] at htri
    have hpa0 : dist2 p (a 0) = r₂ := by rw [ha0, ht₀_eq]
    have ha01 : dist2 (a 0) (a 1) = dist2 (γ t₀) (γ s₁) := by rw [ha0, ha1]
    rw [hpa0, ha01] at htri
    have hle1 : t * dist2 (γ t₀) (γ s₁) ≤ dist2 (γ t₀) (γ s₁) := by
      nlinarith [dist2_nonneg (γ t₀) (γ s₁), ht.2]
    have hlt2 : dist2 (γ t₀) (γ s₁) < (r₂ - r₁) / 4 :=
      lt_of_lt_of_le hs₁_dist (min_le_left _ _)
    linarith
  · -- r₂ < dist2 p (a 1)
    rw [ha1]; exact ht₀_gt s₁ ⟨hs₁_gt, by linarith⟩
  · -- dist2 (a 0) (a 1) < (r₂ - r₁) / 4
    rw [ha0, ha1]; exact lt_of_lt_of_le hs₁_dist (min_le_left _ _)
  · -- for n ≥ 1, dist2 p (seg ...) ≥ r₂ + η₀ / 2
    intro n hn t ht
    obtain ⟨hm1, _, _, _⟩ := htSeq_step n hn
    have hts : tSeq n ∈ Set.Icc s₁ 1 :=
      ⟨le_trans (hb_ge_s1 _) hm1.1, le_trans hm1.2 (le_of_lt (hb_lt1 _))⟩
    have han : r₂ + η₀ ≤ dist2 p (a n) := hη₀_le (a n) ⟨tSeq n, hts, rfl⟩
    have hnear := hseg_near n hn t ht
    have hτ_η : τ (blk n) ≤ η₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have htri := dist2_triangle p (seg (a n) (a (n + 1)) t) (a n)
    linarith
  · -- clearance κ n from K
    intro n
    by_cases hn : n = 0
    · subst hn
      refine ⟨by dsimp only; rw [if_pos rfl]; linarith, ?_⟩
      intro t ht k hk
      dsimp only; rw [if_pos rfl]
      have h0k : δ_k0 ≤ dist2 (a 0) k := by rw [ha0]; exact hδ_k0_le k hk
      have htri := dist2_triangle (a 0) (seg (a 0) (a 1) t) k
      rw [dist2_comm (a 0) (seg (a 0) (a 1) t), dist2_seg_start (a 0) (a 1) ht.1,
          dist2_comm (a 1) (a 0)] at htri
      have ha01 : dist2 (a 0) (a 1) = dist2 (γ t₀) (γ s₁) := by rw [ha0, ha1]
      rw [ha01] at htri
      have hle1 : t * dist2 (γ t₀) (γ s₁) ≤ dist2 (γ t₀) (γ s₁) := by
        nlinarith [dist2_nonneg (γ t₀) (γ s₁), ht.2]
      have hlt2 : dist2 (γ t₀) (γ s₁) < δ_k0 / 2 :=
        lt_of_lt_of_le hs₁_dist (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith
    · have hn1 : 1 ≤ n := by omega
      have hk1 : 1 ≤ blk n := hblk_ge1 n hn1
      refine ⟨by dsimp only; rw [if_neg hn]; linarith [hδ_pos (blk n)], ?_⟩
      intro t ht k hk
      dsimp only; rw [if_neg hn]
      obtain ⟨hm1, _, _, _⟩ := htSeq_step n hn1
      have hK_an : δ (blk n) ≤ dist2 (a n) k :=
        (hδ_succ (blk n) hk1).1 (tSeq n) hm1 k hk
      have hnear := hseg_near n hn1 t ht
      have hτ_d : τ (blk n) ≤ δ (blk n) / 4 :=
        le_trans (min_le_left _ _) (div_le_div_of_nonneg_right (cumMin_le_self δ (blk n)) (by norm_num))
      have htri := dist2_triangle (a n) (seg (a n) (a (n + 1)) t) k
      rw [dist2_comm (a n) (seg (a n) (a (n + 1)) t)] at htri
      linarith
  · -- separation ρ n from segments m > off (blk n + 2) - 1
    intro n
    by_cases hn : n = 0
    · subst hn
      refine ⟨by dsimp only; rw [if_pos rfl]; linarith, ?_⟩
      intro m hm s hs t ht
      dsimp only at hm ⊢; rw [if_pos rfl]
      have hbm : 2 ≤ blk m := by
        have hpos_off : 1 ≤ off (blk 0 + 2) := by
          have := hoff_ge (blk 0 + 2); omega
        have h02 : blk 0 + 2 = 2 := by rw [hblk_zero]
        rw [h02] at hm hpos_off
        exact hblk_ge_of_off 2 m (by omega)
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun hm0 => by rw [hm0, hblk_zero] at hbm; omega)
      obtain ⟨hmm, _, _, _⟩ := htSeq_step m hm1
      have htm_tail : tSeq m ∈ Set.Icc b_mid 1 := by
        have hbm1 : b 1 ≤ b (blk m - 1) := hb_le (show 1 ≤ blk m - 1 by omega)
        have hb1_eq : b 1 = b_mid := by simp [b]
        exact ⟨by linarith [hmm.1], le_trans hmm.2 (le_of_lt (hb_lt1 _))⟩
      have hdist_am : δ_star ≤ dist2 (γ t₀) (a m) := hδ_star_le (a m) ⟨tSeq m, htm_tail, rfl⟩
      have hseg0_d : dist2 (seg (a 0) (a 1) s) (γ t₀) < δ_star / 4 := by
        rw [← ha0, dist2_seg_start (a 0) (a 1) hs.1, dist2_comm (a 1) (a 0), ha0, ha1]
        have hle1 : s * dist2 (γ t₀) (γ s₁) ≤ dist2 (γ t₀) (γ s₁) := by
          nlinarith [dist2_nonneg (γ t₀) (γ s₁), hs.2]
        have hlt2 : dist2 (γ t₀) (γ s₁) < δ_star / 4 :=
          lt_of_lt_of_le hs₁_dist (le_trans (min_le_right _ _) (min_le_right _ _))
        linarith
      have hnear_m := hseg_near m hm1 t ht
      have hτ_m : τ (blk m) ≤ δ 0 / 4 :=
        le_trans (min_le_left _ _)
          (div_le_div_of_nonneg_right (cumMin_le_of_le δ (Nat.zero_le (blk m))) (by norm_num))
      have hd0 : δ 0 = 3 * δ_star / 4 := hδ_zero 0 rfl
      have htri1 := dist2_triangle (γ t₀) (seg (a 0) (a 1) s) (a m)
      have htri2 := dist2_triangle (seg (a 0) (a 1) s) (seg (a m) (a (m + 1)) t) (a m)
      rw [dist2_comm (γ t₀) (seg (a 0) (a 1) s)] at htri1
      linarith
    · have hn1 : 1 ≤ n := by omega
      have hkn1 : 1 ≤ blk n := hblk_ge1 n hn1
      refine ⟨by dsimp only; rw [if_neg hn]; linarith [hδ_pos (blk n)], ?_⟩
      intro m hm s hs t ht
      dsimp only at hm ⊢; rw [if_neg hn]
      have hbm : blk n + 2 ≤ blk m := by
        have hpos_off : 1 ≤ off (blk n + 2) := by
          have := hoff_ge (blk n + 2); omega
        exact hblk_ge_of_off (blk n + 2) m (by omega)
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun hm0 => by rw [hm0, hblk_zero] at hbm; omega)
      obtain ⟨hmn, _, _, _⟩ := htSeq_step n hn1
      obtain ⟨hmm, _, _, _⟩ := htSeq_step m hm1
      have htm_tail : tSeq m ∈ Set.Icc (b (blk n + 1)) 1 :=
        ⟨le_trans (hb_le (show blk n + 1 ≤ blk m - 1 by omega)) hmm.1, le_trans hmm.2 (le_of_lt (hb_lt1 _))⟩
      have hdist_an_am : δ (blk n) ≤ dist2 (a n) (a m) :=
        (hδ_succ (blk n) hkn1).2 (tSeq n) hmn (tSeq m) htm_tail
      have hnear_n := hseg_near n hn1 s hs
      have hnear_m := hseg_near m hm1 t ht
      have hτ_n : τ (blk n) ≤ δ (blk n) / 4 :=
        le_trans (min_le_left _ _)
          (div_le_div_of_nonneg_right (cumMin_le_self δ (blk n)) (by norm_num))
      have hτ_m : τ (blk m) ≤ δ (blk n) / 4 :=
        le_trans (min_le_left _ _)
          (div_le_div_of_nonneg_right (cumMin_le_of_le δ (by omega)) (by norm_num))
      have htri1 := dist2_triangle (a n) (seg (a n) (a (n + 1)) s) (a m)
      have htri2 := dist2_triangle (seg (a n) (a (n + 1)) s) (seg (a m) (a (m + 1)) t) (a m)
      rw [dist2_comm (a n) (seg (a n) (a (n + 1)) s)] at htri1
      linarith
  · -- uniform convergence of seg (a n) (a (n+1)) to q_end
    intro ε hε
    have hcont1 : ContinuousWithinAt γ (Set.Icc 0 1) 1 := hcont 1 ⟨zero_le_one, le_rfl⟩
    rw [Metric.continuousWithinAt_iff] at hcont1
    obtain ⟨d1, hd1, hball1⟩ := hcont1 (ε / 4) (by linarith)
    obtain ⟨K₁, hK₁⟩ := exists_pow_lt_of_lt_one (div_pos hd1 (sub_pos.mpr hb_hi))
      (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / ε)
    set K := max (K₁ + 2) (K₂ + 1)
    have hK_ge1 : K₁ + 2 ≤ K := le_max_left _ _
    have hK_ge2 : K₂ + 1 ≤ K := le_max_right _ _
    refine ⟨off K, ?_⟩
    intro n hn t ht
    have hbk : K ≤ blk n := hblk_ge_of_off K n hn
    have hn1 : 1 ≤ n := by
      have : 1 ≤ off K := by have := hoff_ge K; omega
      omega
    obtain ⟨hmn, _, _, _⟩ := htSeq_step n hn1
    have htn_mem : tSeq n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hb_ge_s1 (blk n - 1), hmn.1], le_trans hmn.2 (le_of_lt (hb_lt1 (blk n)))⟩
    have htn_near1 : dist (tSeq n) 1 < d1 := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (lt_of_le_of_lt hmn.2 (hb_lt1 _)))]
      have hge_b : b (K₁ + 1) ≤ tSeq n := le_trans (hb_le (show K₁ + 1 ≤ blk n - 1 by omega)) hmn.1
      have hb_eq : 1 - b (K₁ + 1) = (1 - b_mid) * (1 / 2 : ℝ) ^ K₁ := by dsimp only [b]; ring
      have hlt_d1 : (1 - b_mid) * (1 / 2 : ℝ) ^ K₁ < d1 := by
        have := (lt_div_iff₀ (sub_pos.mpr hb_hi)).mp hK₁
        linarith
      linarith
    have han_q : dist2 (a n) q_end < ε / 2 := by
      rw [← h1]
      calc dist2 (γ (tSeq n)) (γ 1) ≤ 2 * dist (γ (tSeq n)) (γ 1) := dist2_le_two_mul_dist _ _
        _ < 2 * (ε / 4) := by linarith [hball1 htn_mem htn_near1]
        _ = ε / 2 := by ring
    have hnear := hseg_near n hn1 t ht
    have hτ_eps : τ (blk n) < ε / 2 := by
      have hle : τ (blk n) ≤ 1 / ((blk n : ℝ) + 1) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hK2_le : (K₂ : ℝ) < (blk n : ℝ) + 1 := by
        have : K₂ < blk n + 1 := by omega
        exact_mod_cast this
      have hlt : 1 / ((blk n : ℝ) + 1) < ε / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hε).mp hK₂
        nlinarith
      linarith
    have htri := dist2_triangle (seg (a n) (a (n + 1)) t) (a n) q_end
    linarith

/-! ### Part 6: Finite Greedy Loop Erasure -/

lemma exists_loop_erased_polyline {p q_end : P} {r₁ r₂ : ℝ} {K : Set P}
    {a : ℕ → P} {η : ℝ} {ρ : ℕ → ℝ} {κ : ℕ → ℝ} {N : ℕ → ℕ}
    (_hr₁ : 0 < r₁) (_hr₁₂ : r₁ < r₂) (hη : 0 < η)
    (ha0_r : dist2 p (a 0) = r₂)
    (_ha_ne : ∀ n, a n ≠ a (n + 1))
    (hseg0_r : ∀ t ∈ Set.Icc (0 : ℝ) 1, (3 * r₂ + r₁) / 4 ≤ dist2 p (seg (a 0) (a 1) t))
    (_ha1_gt : r₂ < dist2 p (a 1))
    (_ha01_lt : dist2 (a 0) (a 1) < (r₂ - r₁) / 4)
    (hseg_ge1_r : ∀ n, 1 ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1, r₂ + η ≤ dist2 p (seg (a n) (a (n + 1)) t))
    (hκ : ∀ n, 0 < κ n ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k ∈ K, κ n ≤ dist2 (seg (a n) (a (n + 1)) t) k)
    (hρ : ∀ n, 0 < ρ n ∧ ∀ m, N n < m → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ρ n ≤ dist2 (seg (a n) (a (n + 1)) s) (seg (a m) (a (m + 1)) t))
    (hlim : ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist2 (seg (a n) (a (n + 1)) t) q_end < ε) :
    ∃ (w : ℕ → P) (ρ' : ℕ → ℝ) (κ' : ℕ → ℝ),
      w 0 = a 0 ∧
      (∀ m, w m ≠ w (m + 1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (3 * r₂ + r₁) / 4 ≤ dist2 p (seg (w 0) (w 1) t)) ∧
      (∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧ w 1 = seg (a 0) (a 1) lam) ∧
      (∀ m, 1 ≤ m → ∀ t ∈ Set.Icc (0 : ℝ) 1, r₂ + η ≤ dist2 p (seg (w m) (w (m + 1)) t)) ∧
      (∀ m, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        seg (w m) (w (m + 1)) s = seg (w (m + 1)) (w (m + 2)) t → s = 1 ∧ t = 0) ∧
      (∀ m, 0 < ρ' m ∧ ∀ r, m + 2 ≤ r → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ρ' m ≤ dist2 (seg (w m) (w (m + 1)) s) (seg (w r) (w (r + 1)) t)) ∧
      (∀ m, 0 < κ' m ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k ∈ K, κ' m ≤ dist2 (seg (w m) (w (m + 1)) t) k) ∧
      (∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, dist2 (w m) q_end < ε) := by
  let L : ℕ → ℝ → P := fun n => seg (a n) (a (n + 1))
  let Lset : ℕ → Set P := fun n => L n '' Set.Icc 0 1
  have hL_disj : ∀ n m, N n < m → Disjoint (Lset n) (Lset m) := by
    intro n m hm
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
    have hpos := (hρ n).1
    have hle := (hρ n).2 m hm s hs t ht
    change ρ n ≤ dist2 (L n s) (L m t) at hle
    rw [heq, dist2_self] at hle
    linarith
  -- Step function for greedy loop erasure on state (i, s) with s ∈ [0, 1)
  let step : (Σ' (i : ℕ) (s : ℝ), 0 ≤ s ∧ s < 1) → (Σ' (i' : ℕ) (s' : ℝ), 0 ≤ s' ∧ s' < 1) :=
    fun ⟨i, s, hs0, hs1⟩ =>
      let T : Set P := L i '' Set.Icc s 1
      let J : Finset ℕ := (Finset.Icc (i + 1) (max (i + 1) (N i))).filter
        (fun j => (T ∩ Lset j).Nonempty)
      have hJ_mem_succ : i + 1 ∈ J := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨le_rfl, le_max_left _ _⟩, ⟨a (i + 1), ?_, ?_⟩⟩
        · exact ⟨1, ⟨le_of_lt hs1, le_rfl⟩, seg_one _ _⟩
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, seg_zero _ _⟩
      let i' : ℕ := J.max' ⟨i + 1, hJ_mem_succ⟩
      have hi'_mem : i' ∈ J := Finset.max'_mem J ⟨i + 1, hJ_mem_succ⟩
      have hi'_inter : (T ∩ Lset i').Nonempty := (Finset.mem_filter.mp hi'_mem).2
      let E : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | L i' t ∈ T}
      have hEne : E.Nonempty := by
        obtain ⟨z, hzT, ⟨t, ht, rfl⟩⟩ := hi'_inter
        exact ⟨t, ht, hzT⟩
      have hEbdd : BddAbove E := ⟨1, fun t ht => ht.1.2⟩
      have hTcomp : IsCompact T := isCompact_Icc.image_of_continuousOn (continuous_seg _ _).continuousOn
      have hEclosed : IsClosed E := by
        have hcontL : ContinuousOn (L i') (Set.Icc 0 1) := (continuous_seg _ _).continuousOn
        convert hcontL.preimage_isClosed_of_isClosed isClosed_Icc hTcomp.isClosed using 1
        ext t; simp [E]
      let s' : ℝ := sSup E
      have hs'E : s' ∈ E := hEclosed.csSup_mem hEne hEbdd
      have hs'lt1 : s' < 1 := by
        by_contra hge
        have hs'1 : s' = 1 := le_antisymm hs'E.1.2 (by linarith)
        have hmemT : a (i' + 1) ∈ T := by
          have := hs'E.2; rw [hs'1] at this; simpa [L, seg_one] using this
        have hmeet : (T ∩ Lset (i' + 1)).Nonempty :=
          ⟨a (i' + 1), hmemT, ⟨0, ⟨le_rfl, zero_le_one⟩, seg_zero _ _⟩⟩
        have hleN : i' + 1 ≤ N i := by
          by_contra hgt
          push Not at hgt
          obtain ⟨z, ⟨u, hu, rfl⟩, hz2⟩ := hmeet
          exact Set.disjoint_left.mp (hL_disj i (i' + 1) hgt)
            ⟨u, ⟨le_trans hs0 hu.1, hu.2⟩, rfl⟩ hz2
        have hmemJ : i' + 1 ∈ J := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          have hi'_ge : i + 1 ≤ i' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi'_mem).1).1
          exact ⟨⟨by omega, le_trans hleN (le_max_right _ _)⟩, hmeet⟩
        have hmax := Finset.le_max' J (i' + 1) hmemJ
        omega
      ⟨i', s', hs'E.1.1, hs'lt1⟩
  let st : ℕ → Σ' (i : ℕ) (s : ℝ), 0 ≤ s ∧ s < 1 :=
    Nat.rec ⟨0, 0, le_rfl, zero_lt_one⟩ (fun _ cur => step cur)
  let idx : ℕ → ℕ := fun m => (st m).1
  let par : ℕ → ℝ := fun m => (st m).2.1
  have hpar0 : ∀ m, 0 ≤ par m := fun m => (st m).2.2.1
  have hpar1 : ∀ m, par m < 1 := fun m => (st m).2.2.2
  let w : ℕ → P := fun m => L (idx m) (par m)
  let Ttail : ℕ → Set P := fun m => L (idx m) '' Set.Icc (par m) 1
  -- Extract step properties cleanly
  have hstep_props : ∀ m,
      idx m + 1 ≤ idx (m + 1) ∧
      w (m + 1) ∈ Ttail m ∧
      (∀ j, idx (m + 1) < j → Disjoint (Ttail m) (Lset j)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, L (idx (m + 1)) t ∈ Ttail m → t ≤ par (m + 1)) := by
    intro m
    -- Unfold st (m + 1) = step (st m)
    rcases hst : st m with ⟨i, s, hs0, hs1⟩
    have hidx_m : idx m = i := by simp [idx, hst]
    have hpar_m : par m = s := by simp [par, hst]
    have hTm : Ttail m = L i '' Set.Icc s 1 := by simp [Ttail, hidx_m, hpar_m]
    have hst_next : st (m + 1) = step ⟨i, s, hs0, hs1⟩ := by simp [st, hst]
    dsimp only [step] at hst_next
    set J : Finset ℕ := (Finset.Icc (i + 1) (max (i + 1) (N i))).filter
      (fun j => ((L i '' Set.Icc s 1) ∩ Lset j).Nonempty)
    have hJ_succ : i + 1 ∈ J := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨le_rfl, le_max_left _ _⟩, ⟨a (i + 1),
        ⟨1, ⟨le_of_lt hs1, le_rfl⟩, seg_one _ _⟩,
        ⟨0, ⟨le_rfl, zero_le_one⟩, seg_zero _ _⟩⟩⟩
    have hidx_next : idx (m + 1) = J.max' ⟨i + 1, hJ_succ⟩ := by
      change (st (m + 1)).1 = _; rw [hst_next]
    set i' := J.max' ⟨i + 1, hJ_succ⟩
    have hi'_mem : i' ∈ J := Finset.max'_mem J ⟨i + 1, hJ_succ⟩
    set E : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | L i' t ∈ L i '' Set.Icc s 1}
    have hpar_next : par (m + 1) = sSup E := by
      change (st (m + 1)).2.1 = _; rw [hst_next]
    have hEne : E.Nonempty := by
      obtain ⟨z, hzT, ⟨t, ht, rfl⟩⟩ := (Finset.mem_filter.mp hi'_mem).2
      exact ⟨t, ht, hzT⟩
    have hEbdd : BddAbove E := ⟨1, fun t ht => ht.1.2⟩
    have hTcomp : IsCompact (L i '' Set.Icc s 1) :=
      isCompact_Icc.image_of_continuousOn (continuous_seg _ _).continuousOn
    have hEclosed : IsClosed E := by
      have hcontL : ContinuousOn (L i') (Set.Icc 0 1) := (continuous_seg _ _).continuousOn
      convert hcontL.preimage_isClosed_of_isClosed isClosed_Icc hTcomp.isClosed using 1
      ext t; simp [E]
    have hs'E : sSup E ∈ E := hEclosed.csSup_mem hEne hEbdd
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hidx_m, hidx_next]
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hi'_mem).1).1
    · rw [hTm]; change L (idx (m + 1)) (par (m + 1)) ∈ _; rw [hidx_next, hpar_next]
      exact hs'E.2
    · intro j hj
      rw [hTm, Set.disjoint_left]
      intro z hzT hzL
      have hjN : j ≤ N i := by
        by_contra hgt; push Not at hgt
        obtain ⟨u, hu, rfl⟩ := hzT
        exact Set.disjoint_left.mp (hL_disj i j hgt)
          ⟨u, ⟨le_trans hs0 hu.1, hu.2⟩, rfl⟩ hzL
      have hjJ : j ∈ J := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hi'_ge : i + 1 ≤ i' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi'_mem).1).1
        rw [hidx_next] at hj
        exact ⟨⟨by omega, le_trans hjN (le_max_right _ _)⟩, ⟨z, hzT, hzL⟩⟩
      have hmax := Finset.le_max' J j hjJ
      rw [hidx_next] at hj
      omega
    · intro t ht hmem
      rw [hTm] at hmem; rw [hidx_next] at hmem; rw [hpar_next]
      exact le_csSup hEbdd ⟨ht, hmem⟩
  have hidx_strict : StrictMono idx :=
    strictMono_nat_of_lt_succ (fun m => Nat.lt_of_succ_le (hstep_props m).1)
  have hidx_ge : ∀ m, m ≤ idx m := fun m => hidx_strict.id_le m
  have hidx0 : idx 0 = 0 := rfl
  have hpar0_eq : par 0 = 0 := rfl
  have hw0 : w 0 = a 0 := by simp [w, hidx0, hpar0_eq, L, seg_zero]
  -- Prove w m ≠ w (m + 1) for all m
  have hw_ne : ∀ m, w m ≠ w (m + 1) := by
    intro m heq
    cases m with
    | zero =>
      have hi1 : 1 ≤ idx 1 := by have := (hstep_props 0).1; rw [hidx0] at this; omega
      have hgt := hseg_ge1_r (idx 1) hi1 (par 1) ⟨hpar0 1, le_of_lt (hpar1 1)⟩
      change r₂ + η ≤ dist2 p (w 1) at hgt
      change w 0 = w 1 at heq
      rw [← heq, hw0, ha0_r] at hgt
      linarith
    | succ k =>
      -- w (k + 1) ∈ Ttail k and w (k + 2) ∈ Lset (idx (k + 2))
      have h1 : w (k + 1) ∈ Ttail k := (hstep_props k).2.1
      have h2 : w (k + 2) ∈ Lset (idx (k + 2)) :=
        ⟨par (k + 2), ⟨hpar0 (k + 2), le_of_lt (hpar1 (k + 2))⟩, rfl⟩
      have hgt : idx (k + 1) < idx (k + 2) := hidx_strict (Nat.lt_succ_self (k + 1))
      exact Set.disjoint_left.mp ((hstep_props k).2.2.1 (idx (k + 2)) hgt) h1 (heq ▸ h2)
  -- Each w (m + 1) = L (idx m) u_m with par m < u_m ≤ 1
  have hu_ex : ∀ m, ∃ u : ℝ, par m < u ∧ u ≤ 1 ∧ w (m + 1) = L (idx m) u := by
    intro m
    obtain ⟨u, hu, heq⟩ := (hstep_props m).2.1
    refine ⟨u, ?_, hu.2, heq.symm⟩
    rcases lt_or_eq_of_le hu.1 with hlt | rfl
    · exact hlt
    · exact False.elim (hw_ne m heq)
  choose u hu_gt hu_le hu_eq using hu_ex
  -- Every point on seg (w m) (w (m + 1)) lies on Ttail m ⊆ Lset (idx m)
  have hseg_eq_L : ∀ m t, seg (w m) (w (m + 1)) t =
      L (idx m) ((1 - t) * par m + t * u m) := by
    intro m t
    rw [show w m = L (idx m) (par m) from rfl, hu_eq m]
    exact seg_subseg_mem (a (idx m)) (a (idx m + 1)) (par m) (u m) t
  have hseg_in_T : ∀ m t, t ∈ Set.Icc (0 : ℝ) 1 → seg (w m) (w (m + 1)) t ∈ Ttail m := by
    intro m t ht
    rw [hseg_eq_L]
    refine ⟨(1 - t) * par m + t * u m, ⟨?_, ?_⟩, rfl⟩
    · exact convex_ge (le_of_lt (hu_gt m)) ht.1
    · exact le_trans (convex_le (le_of_lt (hu_gt m)) ht.2) (hu_le m)
  have hseg_in_L : ∀ m t, t ∈ Set.Icc (0 : ℝ) 1 →
      ∃ τ ∈ Set.Icc (0 : ℝ) 1, seg (w m) (w (m + 1)) t = L (idx m) τ := by
    intro m t ht
    obtain ⟨τ, hτ, heq⟩ := hseg_in_T m t ht
    exact ⟨τ, ⟨le_trans (hpar0 m) hτ.1, hτ.2⟩, heq.symm⟩
  -- Non-adjacent disjointness: for r ≥ m + 2, seg_m and seg_r are disjoint
  have hnonadj_disj : ∀ m r, m + 2 ≤ r →
      Disjoint (seg (w m) (w (m + 1)) '' Set.Icc 0 1)
               (seg (w r) (w (r + 1)) '' Set.Icc 0 1) := by
    intro m r hmr
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
    have h1 : seg (w m) (w (m + 1)) s ∈ Ttail m := hseg_in_T m s hs
    obtain ⟨τ, hτ, h2⟩ := hseg_in_L r t ht
    have h2' : seg (w m) (w (m + 1)) s ∈ Lset (idx r) := ⟨τ, hτ, by rw [← h2, heq]⟩
    have hgt : idx (m + 1) < idx r := hidx_strict (show m + 1 < r by omega)
    exact Set.disjoint_left.mp ((hstep_props m).2.2.1 (idx r) hgt) h1 h2'
  -- Uniform positive separation ρ' m from ALL r ≥ m + 2
  have hρ'_ex : ∀ m, ∃ d : ℝ, 0 < d ∧ ∀ r, m + 2 ≤ r →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      d ≤ dist2 (seg (w m) (w (m + 1)) s) (seg (w r) (w (r + 1)) t) := by
    intro m
    let S_fin : Finset ℕ := (Finset.Icc (m + 2) (N (idx m))).filter (fun _ => True)
    have hfin_d : ∀ r ∈ S_fin, ∃ d : ℝ, 0 < d ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        d ≤ dist2 (seg (w m) (w (m + 1)) s) (seg (w r) (w (r + 1)) t) := by
      intro r hr
      have hmr : m + 2 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      have hC1 : IsCompact (seg (w m) (w (m + 1)) '' Set.Icc 0 1) :=
        isCompact_Icc.image_of_continuousOn (continuous_seg _ _).continuousOn
      have hC2 : IsCompact (seg (w r) (w (r + 1)) '' Set.Icc 0 1) :=
        isCompact_Icc.image_of_continuousOn (continuous_seg _ _).continuousOn
      obtain ⟨d, hd, hle⟩ :=
        exists_pos_dist2_of_isCompact_disjoint hC1 hC2 (hnonadj_disj m r hmr)
      exact ⟨d, hd, fun s hs t ht => hle _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩⟩
    -- Take min over finite set + ρ (idx m)
    have hex_fin : ∃ d : ℝ, 0 < d ∧ ∀ r, m + 2 ≤ r → r ≤ N (idx m) →
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        d ≤ dist2 (seg (w m) (w (m + 1)) s) (seg (w r) (w (r + 1)) t) := by
      -- Induction on upper bound B
      suffices ∀ B : ℕ, ∃ d : ℝ, 0 < d ∧ ∀ r, m + 2 ≤ r → r ≤ B →
          ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          d ≤ dist2 (seg (w m) (w (m + 1)) s) (seg (w r) (w (r + 1)) t) from this (N (idx m))
      intro B
      induction B with
      | zero => exact ⟨1, zero_lt_one, fun r h1 h2 => by omega⟩
      | succ B ih =>
        obtain ⟨d1, hd1, h1⟩ := ih
        by_cases hB : m + 2 ≤ B + 1
        · have hC1 : IsCompact (seg (w m) (w (m + 1)) '' Set.Icc 0 1) :=
            isCompact_Icc.image_of_continuousOn (continuous_seg _ _).continuousOn
          have hC2 : IsCompact (seg (w (B + 1)) (w (B + 2)) '' Set.Icc 0 1) :=
            isCompact_Icc.image_of_continuousOn (continuous_seg _ _).continuousOn
          obtain ⟨d2, hd2, h2⟩ :=
            exists_pos_dist2_of_isCompact_disjoint hC1 hC2 (hnonadj_disj m (B + 1) hB)
          refine ⟨min d1 d2, lt_min hd1 hd2, fun r hr1 hr2 s hs t ht => ?_⟩
          rcases lt_or_eq_of_le hr2 with hlt | rfl
          · exact le_trans (min_le_left _ _) (h1 r hr1 (by omega) s hs t ht)
          · exact le_trans (min_le_right _ _) (h2 _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩)
        · exact ⟨d1, hd1, fun r hr1 hr2 => by omega⟩
    obtain ⟨d1, hd1, h1⟩ := hex_fin
    refine ⟨min d1 (ρ (idx m)), lt_min hd1 (hρ (idx m)).1, ?_⟩
    intro r hmr s hs t ht
    by_cases hle : r ≤ N (idx m)
    · exact le_trans (min_le_left _ _) (h1 r hmr hle s hs t ht)
    · have hgt : N (idx m) < idx r := lt_of_lt_of_le (by omega) (hidx_ge r)
      obtain ⟨τ1, hτ1, heq1⟩ := hseg_in_L m s hs
      obtain ⟨τ2, hτ2, heq2⟩ := hseg_in_L r t ht
      rw [heq1, heq2]
      exact le_trans (min_le_right _ _) ((hρ (idx m)).2 (idx r) hgt τ1 hτ1 τ2 hτ2)
  choose ρ' hρ'_pos hρ'_le using hρ'_ex
  refine ⟨w, ρ', fun m => κ (idx m), hw0, hw_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- seg (w 0) (w 1) stays at dist ≥ (3r₂ + r₁)/4 from p
    intro t ht
    obtain ⟨τ, hτ, heq⟩ := hseg_in_L 0 t ht
    have h01 : seg (w 0) (w 1) t = L (idx 0) τ := heq
    rw [h01, hidx0]; exact hseg0_r τ hτ
  · -- w 1 = seg (a 0) (a 1) (u 0) with 0 < u 0 ≤ 1
    refine ⟨u 0, ?_, hu_le 0, ?_⟩
    · have := hu_gt 0; rw [hpar0_eq] at this; exact this
    · have := hu_eq 0; rwa [hidx0] at this
  · -- for m ≥ 1, seg (w m) (w (m + 1)) stays at dist ≥ r₂ + η from p
    intro m hm t ht
    obtain ⟨τ, hτ, heq⟩ := hseg_in_L m t ht
    rw [heq]
    exact hseg_ge1_r (idx m) (le_trans hm (hidx_ge m)) τ hτ
  · -- adjacent segments meet only at s = 1, t = 0
    intro m s hs t ht heq
    have h1 : seg (w m) (w (m + 1)) s ∈ Ttail m := hseg_in_T m s hs
    rw [heq, hseg_eq_L (m + 1) t] at h1
    set τ := (1 - t) * par (m + 1) + t * u (m + 1)
    have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans (hpar0 (m + 1)) (convex_ge (le_of_lt (hu_gt (m + 1))) ht.1),
       le_trans (convex_le (le_of_lt (hu_gt (m + 1))) ht.2) (hu_le (m + 1))⟩
    have hτ_le : τ ≤ par (m + 1) := (hstep_props m).2.2.2 τ hτ_mem h1
    have ht0 : t = 0 := by
      have : t * (u (m + 1) - par (m + 1)) ≤ 0 := by linarith
      have hpos : 0 < u (m + 1) - par (m + 1) := sub_pos.mpr (hu_gt (m + 1))
      by_contra hne
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne)
      linarith [mul_pos htpos hpos]
    subst ht0
    have heq' : seg (w m) (w (m + 1)) s = seg (w m) (w (m + 1)) 1 := by
      rw [seg_one]; simpa [seg_zero] using heq
    exact ⟨seg_injective (hw_ne m) heq', rfl⟩
  · exact fun m => ⟨hρ'_pos m, hρ'_le m⟩
  · intro m
    refine ⟨(hκ (idx m)).1, fun t ht k hk => ?_⟩
    obtain ⟨τ, hτ, heq⟩ := hseg_in_L m t ht
    rw [heq]; exact (hκ (idx m)).2 τ hτ k hk
  · intro ε hε
    obtain ⟨M, hM⟩ := hlim ε hε
    refine ⟨M, fun m hm => ?_⟩
    exact hM (idx m) (le_trans hm (hidx_ge m)) (par m) ⟨hpar0 m, le_of_lt (hpar1 m)⟩

/-! ### Part 7: Exact Miter-Trapezoid Thickening (`thicken_star_arc`) -/

/-- Non-backtracking from adjacent segment intersection being only the shared vertex. -/
lemma one_add_dot2_pos_of_adj {a b c : P}
    (hab : a ≠ b) (hbc : b ≠ c)
    (hadj : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      seg a b s = seg b c t → s = 1 ∧ t = 0) :
    let u₁ := smul2 (1 / dist2 b a) (sub2 b a)
    let u₂ := smul2 (1 / dist2 c b) (sub2 c b)
    0 < 1 + dot2 u₁ u₂ := by
  intro u₁ u₂
  have hl₁ : 0 < dist2 b a := (dist2_pos_iff b a).mpr hab.symm
  have hl₂ : 0 < dist2 c b := (dist2_pos_iff c b).mpr hbc.symm
  have hu₁ : norm2 u₁ = 1 := by
    rw [norm2_smul, abs_of_pos (div_pos one_pos hl₁)]
    change (1 / dist2 b a) * dist2 b a = 1; field_simp [ne_of_gt hl₁]
  have hu₂ : norm2 u₂ = 1 := by
    rw [norm2_smul, abs_of_pos (div_pos one_pos hl₂)]
    change (1 / dist2 c b) * dist2 c b = 1; field_simp [ne_of_gt hl₂]
  have hge : -1 ≤ dot2 u₁ u₂ := by
    have := abs_dot2_le u₁ u₂; rw [hu₁, hu₂, mul_one] at this
    exact (abs_le.mp this).1
  by_contra hle
  have hdot : dot2 u₁ u₂ = -1 := by linarith
  have hsum0 : norm2 (add2 u₁ u₂) = 0 := by
    have hsq : dot2 (add2 u₁ u₂) (add2 u₁ u₂) = 0 := by
      have : dot2 (add2 u₁ u₂) (add2 u₁ u₂) = dot2 u₁ u₁ + 2 * dot2 u₁ u₂ + dot2 u₂ u₂ := by
        unfold dot2 add2; ring
      rw [this, ← norm2_sq u₁, ← norm2_sq u₂, hu₁, hu₂, hdot]; norm_num
    unfold norm2; rw [hsq, Real.sqrt_zero]
  have hu_eq : add2 u₁ u₂ = (0, 0) := (norm2_zero_iff _).mp hsum0
  -- Then b - a and c - b point in exact opposite directions, so seg a b and seg b c overlap!
  set l := min (dist2 b a) (dist2 c b)
  have hl_pos : 0 < l := lt_min hl₁ hl₂
  set s := 1 - l / (2 * dist2 b a)
  set t := l / (2 * dist2 c b)
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 : l / (2 * dist2 b a) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : l ≤ dist2 b a := min_le_left _ _
      linarith
    exact ⟨by linarith, by linarith [div_pos hl_pos (by positivity : (0 : ℝ) < 2 * dist2 b a)]⟩
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 : l / (2 * dist2 c b) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : l ≤ dist2 c b := min_le_right _ _
      linarith
    exact ⟨by positivity, by linarith⟩
  have hmeet : seg a b s = seg b c t := by
    have hx : (1 / dist2 b a) * (b.1 - a.1) + (1 / dist2 c b) * (c.1 - b.1) = 0 :=
      congrArg Prod.fst hu_eq
    have hy : (1 / dist2 b a) * (b.2 - a.2) + (1 / dist2 c b) * (c.2 - b.2) = 0 :=
      congrArg Prod.snd hu_eq
    have hcb1 : c.1 - b.1 = -(dist2 c b / dist2 b a) * (b.1 - a.1) := by
      field_simp [ne_of_gt hl₁, ne_of_gt hl₂] at hx ⊢; linarith
    have hcb2 : c.2 - b.2 = -(dist2 c b / dist2 b a) * (b.2 - a.2) := by
      field_simp [ne_of_gt hl₁, ne_of_gt hl₂] at hy ⊢; linarith
    ext
    · simp only [seg, add2, smul2, s, t]
      have : c.1 = b.1 - (dist2 c b / dist2 b a) * (b.1 - a.1) := by linarith
      rw [this]; field_simp [ne_of_gt hl₁, ne_of_gt hl₂]; ring
    · simp only [seg, add2, smul2, s, t]
      have : c.2 = b.2 - (dist2 c b / dist2 b a) * (b.2 - a.2) := by linarith
      rw [this]; field_simp [ne_of_gt hl₁, ne_of_gt hl₂]; ring
  have ⟨_, ht0⟩ := hadj s hs t ht hmeet
  have htpos : 0 < t := div_pos hl_pos (by positivity)
  linarith

def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Pairwise segment disjointness and unique-endpoint adjacency for a miter-thickened polyline. -/
lemma miter_seg_intersections {p u : P} {r₁ R₀ c s : ℝ} {v uj nj : ℕ → P}
    {ρ_v ℓ μ eps : ℕ → ℝ} {vS aS : Bool → ℕ → P}
    (hr₁ : 0 < r₁) (hR₀_pos : 0 < R₀) (hR₀_gt : r₁ < R₀) (hc_pos : 0 < c) (hs_pos : 0 < s)
    (hR₀c : R₀ * c = r₁) (hu_norm : norm2 u = 1)
    (hℓ_pos : ∀ j, 0 < ℓ j) (heps_pos : ∀ j, 0 < eps j) (hρ_v_pos : ∀ j, 0 < ρ_v j)
    (hμ_ρ : ∀ j, μ j ≤ cumMin ρ_v j / 4)
    (haS_succ : ∀ b j, aS b (j + 1) = vS b j)
    (haS_seg0 : ∀ b t, seg (aS b 0) (aS b 1) t =
      add2 p (smul2 ((1 - t) * r₁ + t * R₀) (add2 (smul2 c u) (smul2 (sgn b * s) (rot90 u)))))
    (hvS0_u : ∀ b, dot2 (sub2 (vS b 0) p) u = r₁)
    (hthick_dist : ∀ b j, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist2 (seg (vS b j) (vS b (j + 1)) t) (seg (v j) (v (j + 1)) t) < μ j)
    (hthick_norm_proj : ∀ b j t,
      dot2 (sub2 (seg (vS b j) (vS b (j + 1)) t) (v j)) (nj j) =
        sgn b * ((1 - t) * eps j + t * eps (j + 1)))
    (hthick_tang_prog0 : ∀ b, ℓ 0 / 2 < dot2 (sub2 (vS b 1) (vS b 0)) u)
    (hmiter_sep_left : ∀ b j, dot2 (sub2 (vS b j) (v (j + 1))) (add2 (uj j) (uj (j + 1))) < 0)
    (hmiter_sep_mid : ∀ b j, dot2 (sub2 (vS b (j + 1)) (v (j + 1))) (add2 (uj j) (uj (j + 1))) = 0)
    (hmiter_sep_right : ∀ b j, 0 < dot2 (sub2 (vS b (j + 2)) (v (j + 1))) (add2 (uj j) (uj (j + 1))))
    (hrad_k0 : ∀ b, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist2 p (seg (aS b 0) (aS b 1) t) = (1 - t) * r₁ + t * R₀)
    (hrad_ge2 : ∀ b j, 1 ≤ j → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      R₀ < dist2 p (seg (aS b (j + 1)) (aS b (j + 2)) t))
    (hρ_v_le : ∀ j r, j + 2 ≤ r → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ρ_v j ≤ dist2 (seg (v j) (v (j + 1)) s) (seg (v r) (v (r + 1)) t)) :
    (∀ k t₁ t₂, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
      seg (aS true k) (aS true (k + 1)) t₁ ≠ seg (aS false k) (aS false (k + 1)) t₂) ∧
    (∀ b₁ b₂ k t₁ t₂, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
      seg (aS b₁ k) (aS b₁ (k + 1)) t₁ = seg (aS b₂ (k + 1)) (aS b₂ (k + 2)) t₂ →
      b₁ = b₂ ∧ t₁ = 1 ∧ t₂ = 0) ∧
    (∀ b₁ b₂ k₁ k₂, k₁ + 2 ≤ k₂ →
      ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      seg (aS b₁ k₁) (aS b₁ (k₁ + 1)) t₁ ≠ seg (aS b₂ k₂) (aS b₂ (k₂ + 1)) t₂) := by
  have hu2 : dot2 u u = 1 := by have := norm2_sq u; rw [hu_norm] at this; linarith
  have hn2 : dot2 (rot90 u) (rot90 u) = 1 := by
    have := norm2_sq (rot90 u); rw [norm2_rot90, hu_norm] at this; linarith
  have hdot_seg : ∀ (x y p₀ dir : P) (t : ℝ),
      dot2 (sub2 (seg x y t) p₀) dir =
        (1 - t) * dot2 (sub2 x p₀) dir + t * dot2 (sub2 y p₀) dir := by
    intro x y p₀ dir t; unfold seg add2 sub2 smul2 dot2; ring
  refine ⟨?_, ?_, ?_⟩
  · -- k₁ = k₂, opposite sides
    intro k t₁ t₂ ht₁ ht₂ heq
    cases k with
    | zero =>
      have hproj : ∀ b t, dot2 (sub2 (seg (aS b 0) (aS b 1) t) p) (rot90 u) =
          sgn b * (((1 - t) * r₁ + t * R₀) * s) := by
        intro b t
        rw [haS_seg0 b t]
        have hsub : sub2 (add2 p (smul2 ((1 - t) * r₁ + t * R₀)
            (add2 (smul2 c u) (smul2 (sgn b * s) (rot90 u))))) p =
            smul2 ((1 - t) * r₁ + t * R₀) (add2 (smul2 c u) (smul2 (sgn b * s) (rot90 u))) := by
          ext <;> simp [add2, sub2, smul2]
        rw [hsub, dot2_smul_left ((1 - t) * r₁ + t * R₀), dot2_add_left,
            dot2_smul_left c, dot2_smul_left (sgn b * s), dot2_self_rot90, hn2]
        ring
      have hL := hproj true t₁
      have hR := hproj false t₂
      rw [heq] at hL
      have hp1 : 0 < (1 - t₁) * r₁ + t₁ * R₀ := convex_pos hr₁ hR₀_pos ht₁.1 ht₁.2
      have hp2 : 0 < (1 - t₂) * r₁ + t₂ * R₀ := convex_pos hr₁ hR₀_pos ht₂.1 ht₂.2
      simp only [sgn, ↓reduceIte, Bool.false_eq_true] at hL hR
      linarith [mul_pos hp1 hs_pos, mul_pos hp2 hs_pos]
    | succ j =>
      rw [haS_succ, haS_succ, haS_succ, haS_succ] at heq
      have hL := hthick_norm_proj true j t₁
      have hR := hthick_norm_proj false j t₂
      rw [heq] at hL
      have hp1 : 0 < (1 - t₁) * eps j + t₁ * eps (j + 1) :=
        convex_pos (heps_pos j) (heps_pos (j + 1)) ht₁.1 ht₁.2
      have hp2 : 0 < (1 - t₂) * eps j + t₂ * eps (j + 1) :=
        convex_pos (heps_pos j) (heps_pos (j + 1)) ht₂.1 ht₂.2
      simp only [sgn, ↓reduceIte, Bool.false_eq_true] at hL hR
      linarith
  · -- k₂ = k₁ + 1
    intro b₁ b₂ k t₁ t₂ ht₁ ht₂ heq
    cases k with
    | zero =>
      have hL : dot2 (sub2 (seg (aS b₁ 0) (aS b₁ 1) t₁) p) u =
          ((1 - t₁) * r₁ + t₁ * R₀) * c := by
        rw [haS_seg0 b₁ t₁]
        have hsub : sub2 (add2 p (smul2 ((1 - t₁) * r₁ + t₁ * R₀)
            (add2 (smul2 c u) (smul2 (sgn b₁ * s) (rot90 u))))) p =
            smul2 ((1 - t₁) * r₁ + t₁ * R₀) (add2 (smul2 c u) (smul2 (sgn b₁ * s) (rot90 u))) := by
          ext <;> simp [add2, sub2, smul2]
        rw [hsub, dot2_smul_left ((1 - t₁) * r₁ + t₁ * R₀), dot2_add_left,
            dot2_smul_left c, dot2_smul_left (sgn b₁ * s), dot2_rot90_self, hu2]
        ring
      have hdu0 := hvS0_u b₂
      have hR : dot2 (sub2 (seg (vS b₂ 0) (vS b₂ 1) t₂) p) u =
          r₁ + t₂ * dot2 (sub2 (vS b₂ 1) (vS b₂ 0)) u := by
        rw [hdot_seg]
        have hdu1 : dot2 (sub2 (vS b₂ 1) p) u =
            dot2 (sub2 (vS b₂ 0) p) u + dot2 (sub2 (vS b₂ 1) (vS b₂ 0)) u := by
          unfold sub2 dot2; ring
        rw [hdu1, hdu0]; ring
      have hprog := hthick_tang_prog0 b₂
      have hL_le : dot2 (sub2 (seg (aS b₁ 0) (aS b₁ 1) t₁) p) u ≤ r₁ := by
        rw [hL]
        have heq1 : ((1 - t₁) * r₁ + t₁ * R₀) * c = r₁ - (1 - t₁) * (R₀ - r₁) * c := by
          linear_combination (1 - t₁) * hR₀c + t₁ * hR₀c
        have hnn : 0 ≤ (1 - t₁) * (R₀ - r₁) * c :=
          mul_nonneg (mul_nonneg (by linarith [ht₁.2]) (by linarith [hR₀_gt])) (le_of_lt hc_pos)
        linarith
      have hR_ge : r₁ ≤ dot2 (sub2 (seg (vS b₂ 0) (vS b₂ 1) t₂) p) u := by
        rw [hR]
        have hnn : 0 ≤ t₂ * dot2 (sub2 (vS b₂ 1) (vS b₂ 0)) u :=
          mul_nonneg ht₂.1 (le_of_lt (lt_trans (by linarith [hℓ_pos 0]) hprog))
        linarith
      rw [haS_succ b₂ 0, haS_succ b₂ 1] at heq
      have heq_dot : dot2 (sub2 (seg (aS b₁ 0) (aS b₁ 1) t₁) p) u = r₁ := by
        rw [heq] at hL_le ⊢; linarith
      have ht1_1 : t₁ = 1 := by
        rw [hL] at heq_dot
        have hz : (1 - t₁) * ((R₀ - r₁) * c) = 0 := by
          linear_combination -heq_dot + (1 - t₁) * hR₀c + t₁ * hR₀c
        have hpos : (R₀ - r₁) * c ≠ 0 := ne_of_gt (mul_pos (sub_pos.mpr hR₀_gt) hc_pos)
        have := (mul_eq_zero.mp hz).resolve_right hpos
        linarith
      have ht2_0 : t₂ = 0 := by
        rw [heq, hR] at heq_dot
        have hz : t₂ * dot2 (sub2 (vS b₂ 1) (vS b₂ 0)) u = 0 := by linarith
        exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt (lt_trans (by linarith [hℓ_pos 0]) hprog))
      subst ht1_1 ht2_0
      rw [seg_one, seg_zero, haS_succ b₁ 0] at heq
      have hb_eq : b₁ = b₂ := by
        by_contra hne
        have h1 : dot2 (sub2 (vS b₁ 0) (v 0)) (nj 0) = sgn b₁ * eps 0 := by
          have := hthick_norm_proj b₁ 0 0; rw [seg_zero] at this; linarith
        have h2 : dot2 (sub2 (vS b₂ 0) (v 0)) (nj 0) = sgn b₂ * eps 0 := by
          have := hthick_norm_proj b₂ 0 0; rw [seg_zero] at this; linarith
        rw [heq] at h1
        cases b₁ <;> cases b₂ <;> simp only [sgn, ↓reduceIte, Bool.false_eq_true] at h1 h2
        · exact hne rfl
        · linarith [heps_pos 0]
        · linarith [heps_pos 0]
        · exact hne rfl
      exact ⟨hb_eq, rfl, rfl⟩
    | succ j =>
      rw [haS_succ, haS_succ, haS_succ, haS_succ] at heq
      have hgL : dot2 (sub2 (seg (vS b₁ j) (vS b₁ (j + 1)) t₁) (v (j + 1)))
          (add2 (uj j) (uj (j + 1))) =
          (1 - t₁) * dot2 (sub2 (vS b₁ j) (v (j + 1))) (add2 (uj j) (uj (j + 1))) := by
        rw [hdot_seg, hmiter_sep_mid b₁ j, mul_zero, add_zero]
      have hgR : dot2 (sub2 (seg (vS b₂ (j + 1)) (vS b₂ (j + 2)) t₂) (v (j + 1)))
          (add2 (uj j) (uj (j + 1))) =
          t₂ * dot2 (sub2 (vS b₂ (j + 2)) (v (j + 1))) (add2 (uj j) (uj (j + 1))) := by
        rw [hdot_seg, hmiter_sep_mid b₂ j, mul_zero, zero_add]
      have hneg := hmiter_sep_left b₁ j
      have hpos := hmiter_sep_right b₂ j
      rw [heq] at hgL
      have hle0 : (1 - t₁) * dot2 (sub2 (vS b₁ j) (v (j + 1))) (add2 (uj j) (uj (j + 1))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [ht₁.2]) (le_of_lt hneg)
      have hge0 : 0 ≤ t₂ * dot2 (sub2 (vS b₂ (j + 2)) (v (j + 1))) (add2 (uj j) (uj (j + 1))) :=
        mul_nonneg ht₂.1 (le_of_lt hpos)
      have hzero1 : (1 - t₁) * dot2 (sub2 (vS b₁ j) (v (j + 1))) (add2 (uj j) (uj (j + 1))) = 0 := by
        linarith
      have hzero2 : t₂ * dot2 (sub2 (vS b₂ (j + 2)) (v (j + 1))) (add2 (uj j) (uj (j + 1))) = 0 := by
        linarith
      have ht1_1 : t₁ = 1 := by
        have := (mul_eq_zero.mp hzero1).resolve_right (ne_of_lt hneg); linarith
      have ht2_0 : t₂ = 0 := (mul_eq_zero.mp hzero2).resolve_right (ne_of_gt hpos)
      subst ht1_1 ht2_0
      rw [seg_one, seg_zero] at heq
      have hb_eq : b₁ = b₂ := by
        by_contra hne
        have h1 := hthick_norm_proj b₁ j 1; rw [seg_one] at h1
        have h2 := hthick_norm_proj b₂ j 1; rw [seg_one] at h2
        rw [heq] at h1
        cases b₁ <;> cases b₂ <;> simp only [sgn, ↓reduceIte, Bool.false_eq_true] at h1 h2
        · exact hne rfl
        · linarith [heps_pos (j + 1)]
        · linarith [heps_pos (j + 1)]
        · exact hne rfl
      exact ⟨hb_eq, rfl, rfl⟩
  · -- k₁ + 2 ≤ k₂
    intro b₁ b₂ k₁ k₂ hk t₁ ht₁ t₂ ht₂ heq
    cases k₁ with
    | zero =>
      cases k₂ with
      | zero => omega
      | succ k₂' =>
        have hk2' : 1 ≤ k₂' := by omega
        have h1 := hrad_k0 b₁ t₁ ht₁
        have h2 := hrad_ge2 b₂ k₂' hk2' t₂ ht₂
        rw [heq] at h1
        have hleR : (1 - t₁) * r₁ + t₁ * R₀ ≤ R₀ := convex_le (le_of_lt hR₀_gt) ht₁.2
        linarith
    | succ j₁ =>
      cases k₂ with
      | zero => omega
      | succ j₂ =>
        have hj : j₁ + 2 ≤ j₂ := by omega
        rw [haS_succ, haS_succ, haS_succ, haS_succ] at heq
        have hcenter := hρ_v_le j₁ j₂ hj t₁ ht₁ t₂ ht₂
        have h1 := hthick_dist b₁ j₁ t₁ ht₁
        have h2 := hthick_dist b₂ j₂ t₂ ht₂
        have hμ1 : μ j₁ ≤ ρ_v j₁ / 4 :=
          le_trans (hμ_ρ j₁) (div_le_div_of_nonneg_right (cumMin_le_self ρ_v j₁) (by norm_num))
        have hμ2 : μ j₂ ≤ ρ_v j₁ / 4 :=
          le_trans (hμ_ρ j₂) (div_le_div_of_nonneg_right (cumMin_le_of_le ρ_v (by omega)) (by norm_num))
        have htri := dist2_triangle (seg (v j₁) (v (j₁ + 1)) t₁)
            (seg (vS b₁ j₁) (vS b₁ (j₁ + 1)) t₁) (seg (v j₂) (v (j₂ + 1)) t₂)
        have h1' : dist2 (seg (v j₁) (v (j₁ + 1)) t₁) (seg (vS b₁ j₁) (vS b₁ (j₁ + 1)) t₁) < μ j₁ := by
          rw [dist2_comm]; exact h1
        have h2' : dist2 (seg (vS b₁ j₁) (vS b₁ (j₁ + 1)) t₁) (seg (v j₂) (v (j₂ + 1)) t₂) < μ j₂ := by
          rw [heq]; exact h2
        linarith [hρ_v_pos j₁]

/-- Assemble the two dyadic-parameterized disjoint arcs `γL, γR` from a verified `aS : Bool → ℕ → P`. -/
lemma dyadicPath_pair_of_aS {p q_end u : P} {r₁ r₂ σ_max R₀ c s : ℝ} {K K' : Set P}
    {aS : Bool → ℕ → P}
    (hr₁₂ : r₁ < r₂) (hR₀_gt : r₁ < R₀)
    (hc_pos : 0 < c) (hs_pos : 0 < s) (hs_lt_σ : s < σ_max) (hcs_sq : c ^ 2 + s ^ 2 = 1)
    (hK_sub : K ⊆ K') (hq_mem : q_end ∈ K') (hq_far : r₂ < dist2 p q_end)
    (haS0_true : aS true 0 = add2 p (smul2 r₁ (add2 (smul2 c u) (smul2 s (rot90 u)))))
    (haS0_false : aS false 0 = add2 p (smul2 r₁ (sub2 (smul2 c u) (smul2 s (rot90 u)))))
    (hrad_k0 : ∀ b, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist2 p (seg (aS b 0) (aS b 1) t) = (1 - t) * r₁ + t * R₀)
    (hrad_k1 : ∀ b, ∀ t ∈ Set.Icc (0 : ℝ) 1, r₁ < dist2 p (seg (aS b 1) (aS b 2) t))
    (hrad_ge2 : ∀ b j, 1 ≤ j → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      R₀ < dist2 p (seg (aS b (j + 1)) (aS b (j + 2)) t))
    (haS_ne : ∀ b k, aS b k ≠ aS b (k + 1))
    (haS_not_K' : ∀ b k, ∀ t ∈ Set.Icc (0 : ℝ) 1, seg (aS b k) (aS b (k + 1)) t ∉ K')
    (hseg_same_opp : ∀ k t₁ t₂, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
      seg (aS true k) (aS true (k + 1)) t₁ ≠ seg (aS false k) (aS false (k + 1)) t₂)
    (hseg_adj : ∀ b₁ b₂ k t₁ t₂, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
      seg (aS b₁ k) (aS b₁ (k + 1)) t₁ = seg (aS b₂ (k + 1)) (aS b₂ (k + 2)) t₂ →
      b₁ = b₂ ∧ t₁ = 1 ∧ t₂ = 0)
    (hseg_far : ∀ b₁ b₂ k₁ k₂, k₁ + 2 ≤ k₂ →
      ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      seg (aS b₁ k₁) (aS b₁ (k₁ + 1)) t₁ ≠ seg (aS b₂ k₂) (aS b₂ (k₂ + 1)) t₂)
    (haS_lim : ∀ b, ∀ ε > 0, ∃ M : ℕ, ∀ k ≥ M, dist2 (aS b k) q_end < ε) :
    let n := rot90 u
    ∃ (c' s' : ℝ) (γL γR : ℝ → P),
      0 < c' ∧ 0 < s' ∧ s' < σ_max ∧ c' ^ 2 + s' ^ 2 = 1 ∧
      ContinuousOn γL (Set.Icc 0 1) ∧ Set.InjOn γL (Set.Icc 0 1) ∧
      ContinuousOn γR (Set.Icc 0 1) ∧ Set.InjOn γR (Set.Icc 0 1) ∧
      γL 0 = add2 p (smul2 r₁ (add2 (smul2 c' u) (smul2 s' n))) ∧ γL 1 = q_end ∧
      γR 0 = add2 p (smul2 r₁ (sub2 (smul2 c' u) (smul2 s' n))) ∧ γR 1 = q_end ∧
      Disjoint (γL '' Set.Ico 0 1) (γR '' Set.Ico 0 1) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, γL t ∉ K ∧ γR t ∉ K) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, r₁ < dist2 p (γL t) ∧ r₁ < dist2 p (γR t)) := by
  intro n
  let γL := dyadicPath (aS true) q_end
  let γR := dyadicPath (aS false) q_end
  have hinj_of : ∀ b, Set.InjOn (dyadicPath (aS b) q_end) (Set.Icc 0 1) := fun b =>
    dyadicPath_injOn (aS b) q_end (haS_ne b)
      (fun k u₁ u₂ hu₁ hu₂ heq => by
        have ⟨_, h1, _⟩ := hseg_adj b b k u₁ u₂
          ⟨hu₁.1, le_of_lt hu₁.2⟩ ⟨hu₂.1, le_of_lt hu₂.2⟩ heq
        linarith [hu₁.2])
      (fun k r hkr u₁ hu₁ u₂ hu₂ => hseg_far b b k r hkr u₁ hu₁ u₂ hu₂)
      (fun k u hu heq => haS_not_K' b k u hu (by rw [heq]; exact hq_mem))
  refine ⟨c, s, γL, γR, hc_pos, hs_pos, hs_lt_σ, hcs_sq,
    dyadicPath_continuousOn (aS true) q_end (haS_lim true), hinj_of true,
    dyadicPath_continuousOn (aS false) q_end (haS_lim false), hinj_of false,
    (dyadicPath_zero (aS true) q_end).trans haS0_true, dyadicPath_one (aS true) q_end,
    (dyadicPath_zero (aS false) q_end).trans haS0_false, dyadicPath_one (aS false) q_end,
    ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    obtain ⟨k₁, u₁, hu₁0, hu₁1, hpt₁⟩ := dyadicPath_mem_seg (aS true) q_end ht₁.1 ht₁.2
    obtain ⟨k₂, u₂, hu₂0, hu₂1, hpt₂⟩ := dyadicPath_mem_seg (aS false) q_end ht₂.1 ht₂.2
    have hseg : seg (aS true k₁) (aS true (k₁ + 1)) u₁ =
        seg (aS false k₂) (aS false (k₂ + 1)) u₂ :=
      hpt₁.symm.trans (heq.symm.trans hpt₂)
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | h2
      · have ⟨hb, _, _⟩ := hseg_adj true false k₁ u₁ u₂
          ⟨hu₁0, le_of_lt hu₁1⟩ ⟨hu₂0, le_of_lt hu₂1⟩ hseg
        cases hb
      · exact hseg_far true false k₁ k₂ (by omega) u₁ ⟨hu₁0, le_of_lt hu₁1⟩
          u₂ ⟨hu₂0, le_of_lt hu₂1⟩ hseg
    · exact hseg_same_opp k₁ u₁ u₂ ⟨hu₁0, le_of_lt hu₁1⟩ ⟨hu₂0, le_of_lt hu₂1⟩ hseg
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | h2
      · have ⟨hb, _, _⟩ := hseg_adj false true k₂ u₂ u₁
          ⟨hu₂0, le_of_lt hu₂1⟩ ⟨hu₁0, le_of_lt hu₁1⟩ hseg.symm
        cases hb
      · exact hseg_far false true k₂ k₁ (by omega) u₂ ⟨hu₂0, le_of_lt hu₂1⟩
          u₁ ⟨hu₁0, le_of_lt hu₁1⟩ hseg.symm
  · intro t ht
    obtain ⟨k₁, u₁, hu₁0, hu₁1, hpt₁⟩ := dyadicPath_mem_seg (aS true) q_end ht.1 ht.2
    obtain ⟨k₂, u₂, hu₂0, hu₂1, hpt₂⟩ := dyadicPath_mem_seg (aS false) q_end ht.1 ht.2
    exact ⟨fun hk => haS_not_K' true k₁ u₁ ⟨hu₁0, le_of_lt hu₁1⟩ (hpt₁ ▸ hK_sub hk),
           fun hk => haS_not_K' false k₂ u₂ ⟨hu₂0, le_of_lt hu₂1⟩ (hpt₂ ▸ hK_sub hk)⟩
  · intro t ht
    have hrad_of : ∀ b, r₁ < dist2 p (dyadicPath (aS b) q_end t) := by
      intro b
      rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · obtain ⟨k, u_t, hu0, hu1, hpt⟩ := dyadicPath_mem_seg (aS b) q_end (le_of_lt ht.1) ht1
        rw [hpt]
        cases k with
        | zero =>
          have hut_pos : 0 < u_t := by
            by_contra h0
            have hu0' : u_t = 0 := le_antisymm (by linarith) hu0
            have heq0 : dyadicPath (aS b) q_end t = dyadicPath (aS b) q_end 0 := by
              rw [hpt, hu0', seg_zero, dyadicPath_zero]
            have ht0 := hinj_of b ⟨le_of_lt ht.1, ht.2⟩ ⟨le_rfl, zero_le_one⟩ heq0
            linarith [ht.1]
          rw [hrad_k0 b u_t ⟨hu0, le_of_lt hu1⟩]
          exact convex_gt hR₀_gt hut_pos
        | succ j =>
          cases j with
          | zero => exact hrad_k1 b u_t ⟨hu0, le_of_lt hu1⟩
          | succ j' => exact lt_trans hR₀_gt (hrad_ge2 b (j' + 1) (Nat.succ_pos j') u_t ⟨hu0, le_of_lt hu1⟩)
      · rw [dyadicPath_one]
        exact lt_trans hr₁₂ hq_far
    exact ⟨hrad_of true, hrad_of false⟩

/-- Exact miter-trapezoid thickening of a simple infinite polyline starting with a radial stub
`[p + r₁ u, p + r₂ u]` and converging to `q_end`. -/
lemma miter_thicken_polyline {p q_end u : P} {r₁ r₂ σ_max η : ℝ} {K K' : Set P}
    {v : ℕ → P} {ρ_v κ_v : ℕ → ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hσ : 0 < σ_max) (hη : 0 < η)
    (hu_norm : norm2 u = 1)
    (hK_sub : K ⊆ K') (hq_mem : q_end ∈ K') (hq_far : r₂ < dist2 p q_end)
    (hv0 : v 0 = add2 p (smul2 r₁ u))
    (hv1 : v 1 = add2 p (smul2 r₂ u))
    (hv_ne : ∀ j, v j ≠ v (j + 1))
    (hv_adj : ∀ j, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      seg (v j) (v (j + 1)) s = seg (v (j + 1)) (v (j + 2)) t → s = 1 ∧ t = 0)
    (hv_far1 : ∀ j, 1 ≤ j → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (3 * r₂ + r₁) / 4 ≤ dist2 p (seg (v j) (v (j + 1)) t))
    (hρ_v_pos : ∀ j, 0 < ρ_v j)
    (hρ_v_le : ∀ j r, j + 2 ≤ r → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ρ_v j ≤ dist2 (seg (v j) (v (j + 1)) s) (seg (v r) (v (r + 1)) t))
    (hκ_v_pos : ∀ j, 0 < κ_v j)
    (hκ_v_le : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k ∈ K',
      κ_v j ≤ dist2 (seg (v j) (v (j + 1)) t) k)
    (hv_lim : ∀ ε > 0, ∃ M : ℕ, ∀ j ≥ M, dist2 (v j) q_end < ε) :
    let n := rot90 u
    ∃ (c s : ℝ) (γL γR : ℝ → P),
      0 < c ∧ 0 < s ∧ s < σ_max ∧ c ^ 2 + s ^ 2 = 1 ∧
      ContinuousOn γL (Set.Icc 0 1) ∧ Set.InjOn γL (Set.Icc 0 1) ∧
      ContinuousOn γR (Set.Icc 0 1) ∧ Set.InjOn γR (Set.Icc 0 1) ∧
      γL 0 = add2 p (smul2 r₁ (add2 (smul2 c u) (smul2 s n))) ∧ γL 1 = q_end ∧
      γR 0 = add2 p (smul2 r₁ (sub2 (smul2 c u) (smul2 s n))) ∧ γR 1 = q_end ∧
      Disjoint (γL '' Set.Ico 0 1) (γR '' Set.Ico 0 1) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, γL t ∉ K ∧ γR t ∉ K) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, r₁ < dist2 p (γL t) ∧ r₁ < dist2 p (γR t)) := by
  intro n
  have hn_norm : norm2 n = 1 := by rw [norm2_rot90, hu_norm]
  let q₁ : P := add2 p (smul2 r₁ u)
  let ℓ : ℕ → ℝ := fun j => dist2 (v (j + 1)) (v j)
  have hℓ_pos : ∀ j, 0 < ℓ j := fun j => (dist2_pos_iff _ _).mpr (hv_ne j).symm
  have hℓ0 : ℓ 0 = r₂ - r₁ := by
    change dist2 (v 1) (v 0) = r₂ - r₁
    rw [hv0, hv1, dist2]
    have : sub2 (add2 p (smul2 r₂ u)) (add2 p (smul2 r₁ u)) = smul2 (r₂ - r₁) u := by
      ext <;> simp [add2, sub2, smul2] <;> ring
    rw [this, norm2_smul (r₂ - r₁), hu_norm, mul_one, abs_of_pos (sub_pos.mpr hr₁₂)]
  let uj : ℕ → P := fun j => smul2 (1 / ℓ j) (sub2 (v (j + 1)) (v j))
  let nj : ℕ → P := fun j => rot90 (uj j)
  have huj_norm : ∀ j, norm2 (uj j) = 1 := fun j => by
    rw [norm2_smul, abs_of_pos (div_pos one_pos (hℓ_pos j))]
    change (1 / ℓ j) * ℓ j = 1; field_simp [ne_of_gt (hℓ_pos j)]
  have hnj_norm : ∀ j, norm2 (nj j) = 1 := fun j => by rw [norm2_rot90, huj_norm]
  have hu0_eq : uj 0 = u := by
    have hsub : sub2 (v 1) (v 0) = smul2 (r₂ - r₁) u := by
      rw [hv0, hv1]; ext <;> simp [add2, sub2, smul2] <;> ring
    simp only [uj, hℓ0, hsub]
    ext <;> simp [smul2] <;> field_simp [ne_of_gt (sub_pos.mpr hr₁₂)]
  have hn0_eq : nj 0 = n := by simp [nj, n, hu0_eq]
  have hsub_v : ∀ j, sub2 (v (j + 1)) (v j) = smul2 (ℓ j) (uj j) := fun j => by
    ext <;> simp [uj, smul2] <;> field_simp [ne_of_gt (hℓ_pos j)]
  have hturn : ∀ j, 0 < 1 + dot2 (uj j) (uj (j + 1)) := fun j =>
    one_add_dot2_pos_of_adj (hv_ne j) (hv_ne (j + 1)) (hv_adj j)
  -- Miter vectors m_j
  let mj : ℕ → P := fun j =>
    match j with
    | 0 => nj 0
    | j + 1 => smul2 (1 / (1 + dot2 (uj j) (uj (j + 1)))) (add2 (nj j) (nj (j + 1)))
  have hmj_dot_nj : ∀ j, dot2 (mj j) (nj j) = 1 := by
    intro j
    cases j with
    | zero =>
      simp only [mj]
      have := norm2_sq (nj 0); rw [hnj_norm 0] at this; linarith
    | succ k =>
      simp only [mj, dot2_smul_left, dot2_add_left]
      have h1 : dot2 (nj (k + 1)) (nj (k + 1)) = 1 := by
        have := norm2_sq (nj (k + 1)); rw [hnj_norm] at this; linarith
      have h2 : dot2 (nj k) (nj (k + 1)) = dot2 (uj k) (uj (k + 1)) := dot2_rot90_rot90 _ _
      rw [h1, h2]; field_simp [ne_of_gt (hturn k)]; ring
  have hmj_succ_dot_nj : ∀ j, dot2 (mj (j + 1)) (nj j) = 1 := by
    intro j
    simp only [mj, dot2_smul_left, dot2_add_left]
    have h1 : dot2 (nj j) (nj j) = 1 := by
      have := norm2_sq (nj j); rw [hnj_norm] at this; linarith
    have h2 : dot2 (nj (j + 1)) (nj j) = dot2 (uj j) (uj (j + 1)) := by
      rw [dot2_comm, dot2_rot90_rot90]
    rw [h1, h2]; field_simp [ne_of_gt (hturn j)]
  have hmj_ortho_bis : ∀ j, dot2 (mj (j + 1)) (add2 (uj j) (uj (j + 1))) = 0 := by
    intro j
    simp only [mj, dot2_smul_left, dot2_add_left, dot2_add_right]
    have h01 : dot2 (nj j) (uj j) = 0 := dot2_rot90_self _
    have h02 : dot2 (nj (j + 1)) (uj (j + 1)) = 0 := dot2_rot90_self _
    have h03 : dot2 (nj j) (uj (j + 1)) + dot2 (nj (j + 1)) (uj j) = 0 :=
      dot2_rot90_symm_zero _ _
    rw [h01, h02]
    linear_combination (1 / (1 + dot2 (uj j) (uj (j + 1)))) * h03
  have hmj_norm_ge1 : ∀ j, 1 ≤ norm2 (mj j) := by
    intro j
    have h1 := dot2_le_norm2_mul (mj j) (nj j)
    rw [hmj_dot_nj j, hnj_norm j, mul_one] at h1
    exact h1
  have hmj_norm_pos : ∀ j, 0 < norm2 (mj j) := fun j => lt_of_lt_of_le zero_lt_one (hmj_norm_ge1 j)
  -- Non-recursive width bounds μ_j and ε_j
  let μ : ℕ → ℝ := fun j =>
    min (min (ℓ j / 4) (cumMin ρ_v j / 4))
        (min (min (κ_v j / 4) (1 / ((j : ℝ) + 1)))
             (min ((r₂ - r₁) / 8) (η / 4)))
  have hμ_pos : ∀ j, 0 < μ j := fun j =>
    lt_min (lt_min (by linarith [hℓ_pos j]) (by linarith [cumMin_pos hρ_v_pos j]))
      (lt_min (lt_min (by linarith [hκ_v_pos j]) (by positivity))
              (lt_min (by linarith) (by linarith)))
  -- Local bound B_j on ε_j * norm2 (mj j)
  let B : ℕ → ℝ := fun j =>
    let b_self := min (μ j) (ℓ j * (1 + dot2 (uj j) (uj (j + 1))) / 4)
    let b_prev := match j with | 0 => min (r₁ * σ_max) ((r₂ - r₁) / 8) | k + 1 => μ k
    let b_prev2 := match j with
      | 0 => 1
      | 1 => 1
      | k + 2 => ℓ (k + 1) * (1 + dot2 (uj k) (uj (k + 1))) / 4
    min b_self (min b_prev b_prev2)
  have hB_pos : ∀ j, 0 < B j := by
    intro j
    dsimp only [B]
    refine lt_min (lt_min (hμ_pos j) (by positivity [hℓ_pos j, hturn j])) (lt_min ?_ ?_)
    · cases j with
      | zero => exact lt_min (mul_pos hr₁ hσ) (by linarith)
      | succ k => exact hμ_pos k
    · cases j with
      | zero => exact zero_lt_one
      | succ j' =>
        cases j' with
        | zero => exact zero_lt_one
        | succ k => positivity [hℓ_pos (k + 1), hturn k]
  let eps : ℕ → ℝ := fun j => B j / (2 * norm2 (mj j))
  have heps_pos : ∀ j, 0 < eps j := fun j =>
    div_pos (hB_pos j) (by linarith [hmj_norm_pos j])
  have heps_norm_lt : ∀ j, eps j * norm2 (mj j) < B j := fun j => by
    have hm := hmj_norm_pos j
    have hB := hB_pos j
    have : eps j * norm2 (mj j) = B j / 2 := by simp only [eps]; field_simp [ne_of_gt hm]
    linarith
  have heps_lt_μ_self : ∀ j, eps j * norm2 (mj j) < μ j := fun j =>
    lt_of_lt_of_le (heps_norm_lt j) (le_trans (min_le_left _ _) (min_le_left _ _))
  have heps_lt_μ_prev : ∀ j, eps (j + 1) * norm2 (mj (j + 1)) < μ j := fun j =>
    lt_of_lt_of_le (heps_norm_lt (j + 1))
      (le_trans (min_le_right _ _) (min_le_left _ _))
  have heps_turn_left : ∀ j, eps j * norm2 (mj j) < ℓ j * (1 + dot2 (uj j) (uj (j + 1))) / 4 :=
    fun j => lt_of_lt_of_le (heps_norm_lt j) (le_trans (min_le_left _ _) (min_le_right _ _))
  have heps_turn_right : ∀ j,
      eps (j + 2) * norm2 (mj (j + 2)) < ℓ (j + 1) * (1 + dot2 (uj j) (uj (j + 1))) / 4 :=
    fun j => lt_of_lt_of_le (heps_norm_lt (j + 2))
      (le_trans (min_le_right _ _) (min_le_right _ _))
  have heps0_lt_σ : eps 0 < r₁ * σ_max := by
    have hm0 : norm2 (mj 0) = 1 := hnj_norm 0
    have h1 := heps_norm_lt 0; rw [hm0, mul_one] at h1
    exact lt_of_lt_of_le h1 (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have heps0_lt_r : eps 0 < (r₂ - r₁) / 8 := by
    have hm0 : norm2 (mj 0) = 1 := hnj_norm 0
    have h1 := heps_norm_lt 0; rw [hm0, mul_one] at h1
    exact lt_of_lt_of_le h1 (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have heps0_lt_κ0 : eps 0 < κ_v 0 / 4 := by
    have hm0 : norm2 (mj 0) = 1 := hnj_norm 0
    have h1 := heps_lt_μ_self 0; rw [hm0, mul_one] at h1
    exact lt_of_lt_of_le h1 (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  -- Thickened polyline vertices vL, vR and circle points qL, qR
  let vL : ℕ → P := fun j => add2 (v j) (smul2 (eps j) (mj j))
  let vR : ℕ → P := fun j => sub2 (v j) (smul2 (eps j) (mj j))
  let R₀ : ℝ := Real.sqrt (r₁ ^ 2 + eps 0 ^ 2)
  have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr (by positivity)
  have hR₀_sq : R₀ ^ 2 = r₁ ^ 2 + eps 0 ^ 2 := Real.sq_sqrt (by positivity)
  have hR₀_gt : r₁ < R₀ := by
    by_contra hle; push Not at hle
    have h1 := pow_le_pow_left₀ (le_of_lt hR₀_pos) hle 2
    have h2 : 0 < eps 0 ^ 2 := sq_pos_of_pos (heps_pos 0)
    linarith [hR₀_sq]
  have hR₀_lt : R₀ < r₁ + eps 0 := by
    by_contra hle; push Not at hle
    have h1 := pow_le_pow_left₀ (by linarith [heps_pos 0]) hle 2
    have h2 : (r₁ + eps 0) ^ 2 = r₁ ^ 2 + 2 * r₁ * eps 0 + eps 0 ^ 2 := by ring
    have h3 : 0 < r₁ * eps 0 := mul_pos hr₁ (heps_pos 0)
    linarith [hR₀_sq]
  let c : ℝ := r₁ / R₀
  let s : ℝ := eps 0 / R₀
  have hc_pos : 0 < c := div_pos hr₁ hR₀_pos
  have hs_pos : 0 < s := div_pos (heps_pos 0) hR₀_pos
  have hs_lt_σ : s < σ_max := by
    have : eps 0 / R₀ < eps 0 / r₁ :=
      div_lt_div_of_pos_left (heps_pos 0) hr₁ hR₀_gt
    have h2 : eps 0 / r₁ < σ_max := (div_lt_iff₀ hr₁).mpr (by linarith [heps0_lt_σ])
    linarith
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    simp only [c, s]; field_simp [ne_of_gt hR₀_pos]; linarith [hR₀_sq]
  let dirL : P := add2 (smul2 c u) (smul2 s n)
  let dirR : P := sub2 (smul2 c u) (smul2 s n)
  let qL : P := add2 p (smul2 r₁ dirL)
  let qR : P := add2 p (smul2 r₁ dirR)
  -- Prepend qL, qR as index 0 of our dyadic sequences aL, aR
  let aL : ℕ → P := fun k => match k with | 0 => qL | j + 1 => vL j
  let aR : ℕ → P := fun k => match k with | 0 => qR | j + 1 => vR j
  -- Helper identities for v0^L and v0^R
  have hvL0_eq : vL 0 = add2 p (smul2 R₀ dirL) := by
    simp only [vL, hv0, mj, hn0_eq, dirL, c, s]
    ext <;> simp [add2, smul2] <;> field_simp [ne_of_gt hR₀_pos] <;> ring
  have hvR0_eq : vR 0 = add2 p (smul2 R₀ dirR) := by
    simp only [vR, hv0, mj, hn0_eq, dirR, c, s]
    ext <;> simp [add2, sub2, smul2] <;> field_simp [ne_of_gt hR₀_pos] <;> ring
  have hdirL_norm : norm2 dirL = 1 := by
    have hsq : dot2 dirL dirL = 1 := by
      have hu2 : dot2 u u = 1 := by have := norm2_sq u; rw [hu_norm] at this; linarith
      have hn2 : dot2 n n = 1 := by have := norm2_sq n; rw [hn_norm] at this; linarith
      have hun : dot2 u n = 0 := dot2_self_rot90 u
      have : dot2 dirL dirL = c ^ 2 * dot2 u u + 2 * c * s * dot2 u n + s ^ 2 * dot2 n n := by
        unfold dirL dot2 add2 smul2; ring
      rw [this, hu2, hn2, hun]; linarith [hcs_sq]
    unfold norm2; rw [hsq, Real.sqrt_one]
  have hdirR_norm : norm2 dirR = 1 := by
    have hsq : dot2 dirR dirR = 1 := by
      have hu2 : dot2 u u = 1 := by have := norm2_sq u; rw [hu_norm] at this; linarith
      have hn2 : dot2 n n = 1 := by have := norm2_sq n; rw [hn_norm] at this; linarith
      have hun : dot2 u n = 0 := dot2_self_rot90 u
      have : dot2 dirR dirR = c ^ 2 * dot2 u u - 2 * c * s * dot2 u n + s ^ 2 * dot2 n n := by
        unfold dirR dot2 sub2 smul2; ring
      rw [this, hu2, hn2, hun]; linarith [hcs_sq]
    unfold norm2; rw [hsq, Real.sqrt_one]
  -- Radial connector parametrization
  have hradL : ∀ t, seg (aL 0) (aL 1) t = add2 p (smul2 ((1 - t) * r₁ + t * R₀) dirL) := by
    intro t; simp only [aL, hvL0_eq, qL]; ext <;> simp [seg, add2, smul2] <;> ring
  have hradR : ∀ t, seg (aR 0) (aR 1) t = add2 p (smul2 ((1 - t) * r₁ + t * R₀) dirR) := by
    intro t; simp only [aR, hvR0_eq, qR]; ext <;> simp [seg, add2, smul2] <;> ring
  -- Unified signed vertex vS (σ : Bool) j: true => L (+1), false => R (-1)
  let vS : Bool → ℕ → P := fun b j => add2 (v j) (smul2 (sgn b * eps j) (mj j))
  have hvS_true : ∀ j, vS true j = vL j := fun j => by
    ext <;> simp [vS, vL, sgn, add2, smul2]
  have hvS_false : ∀ j, vS false j = vR j := fun j => by
    ext <;> simp [vS, vR, sgn, add2, sub2, smul2] <;> ring
  -- Key properties of thickened segment seg (vS b j) (vS b (j + 1)) for j ≥ 0:
  -- (A) Distance to centerline seg (v j) (v (j + 1)) is < μ j
  have hthick_dist : ∀ b j t, t ∈ Set.Icc (0 : ℝ) 1 →
      dist2 (seg (vS b j) (vS b (j + 1)) t) (seg (v j) (v (j + 1)) t) < μ j := by
    intro b j t ht
    have hdiff : sub2 (seg (vS b j) (vS b (j + 1)) t) (seg (v j) (v (j + 1)) t) =
        add2 (smul2 ((1 - t) * sgn b * eps j) (mj j))
             (smul2 (t * sgn b * eps (j + 1)) (mj (j + 1))) := by
      ext <;> simp [seg, vS, add2, sub2, smul2] <;> ring
    have hsgn_abs : |sgn b| = 1 := by cases b <;> norm_num [sgn]
    have h1 : norm2 (smul2 ((1 - t) * sgn b * eps j) (mj j)) =
        (1 - t) * (eps j * norm2 (mj j)) := by
      rw [norm2_smul, abs_mul, abs_mul, hsgn_abs, abs_of_nonneg (by linarith [ht.2]),
          abs_of_pos (heps_pos j)]; ring
    have h2 : norm2 (smul2 (t * sgn b * eps (j + 1)) (mj (j + 1))) =
        t * (eps (j + 1) * norm2 (mj (j + 1))) := by
      rw [norm2_smul, abs_mul, abs_mul, hsgn_abs, abs_of_nonneg ht.1,
          abs_of_pos (heps_pos (j + 1))]; ring
    unfold dist2; rw [hdiff]
    calc norm2 _ ≤ norm2 _ + norm2 _ := norm2_add_le _ _
      _ = (1 - t) * (eps j * norm2 (mj j)) + t * (eps (j + 1) * norm2 (mj (j + 1))) := by
          rw [h1, h2]
      _ < (1 - t) * μ j + t * μ j := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · simp [heps_lt_μ_self j]
          · have h1' : (1 - t) * (eps j * norm2 (mj j)) ≤ (1 - t) * μ j :=
              mul_le_mul_of_nonneg_left (le_of_lt (heps_lt_μ_self j)) (by linarith [ht.2])
            have h2' : t * (eps (j + 1) * norm2 (mj (j + 1))) < t * μ j :=
              mul_lt_mul_of_pos_left (heps_lt_μ_prev j) ht0
            linarith
      _ = μ j := by ring
  -- (B) Normal projection along nj j has exact sign sgn b * ((1-t)*eps j + t*eps(j+1))
  have hthick_norm_proj : ∀ b j t,
      dot2 (sub2 (seg (vS b j) (vS b (j + 1)) t) (v j)) (nj j) =
        sgn b * ((1 - t) * eps j + t * eps (j + 1)) := by
    intro b j t
    have hsub : sub2 (seg (vS b j) (vS b (j + 1)) t) (v j) =
        add2 (smul2 (t * ℓ j) (uj j))
             (add2 (smul2 ((1 - t) * sgn b * eps j) (mj j))
                   (smul2 (t * sgn b * eps (j + 1)) (mj (j + 1)))) := by
      have hv1' : v (j + 1) = add2 (v j) (smul2 (ℓ j) (uj j)) := by
        have := hsub_v j
        ext
        · have h1 := congrArg Prod.fst this; simp [sub2, add2, smul2] at h1 ⊢; linarith
        · have h2 := congrArg Prod.snd this; simp [sub2, add2, smul2] at h2 ⊢; linarith
      rw [show seg (vS b j) (vS b (j + 1)) t =
          add2 (smul2 (1 - t) (vS b j)) (smul2 t (vS b (j + 1))) from rfl]
      simp only [vS, hv1']
      ext <;> simp [add2, sub2, smul2] <;> ring
    rw [hsub, dot2_add_left, dot2_add_left,
        dot2_smul_left (t * ℓ j), dot2_smul_left ((1 - t) * sgn b * eps j),
        dot2_smul_left (t * sgn b * eps (j + 1)),
        dot2_self_rot90, hmj_dot_nj j, hmj_succ_dot_nj j]
    ring
  -- (C) Tangent progress along uj j is strictly positive (≥ ℓ j / 2)
  have hthick_tang_prog : ∀ b j,
      ℓ j / 2 < dot2 (sub2 (vS b (j + 1)) (vS b j)) (uj j) := by
    intro b j
    have hsub : sub2 (vS b (j + 1)) (vS b j) =
        add2 (smul2 (ℓ j) (uj j))
             (sub2 (smul2 (sgn b * eps (j + 1)) (mj (j + 1)))
                   (smul2 (sgn b * eps j) (mj j))) := by
      have hv1' := hsub_v j
      ext
      · have h1 := congrArg Prod.fst hv1'; simp [vS, add2, sub2, smul2] at h1 ⊢; linarith
      · have h2 := congrArg Prod.snd hv1'; simp [vS, add2, sub2, smul2] at h2 ⊢; linarith
    rw [hsub, dot2_add_left, dot2_sub_left,
        dot2_smul_left (ℓ j), dot2_smul_left (sgn b * eps (j + 1)),
        dot2_smul_left (sgn b * eps j)]
    have hu2 : dot2 (uj j) (uj j) = 1 := by
      have := norm2_sq (uj j); rw [huj_norm j] at this; linarith
    have hsgn_abs : |sgn b| = 1 := by cases b <;> norm_num [sgn]
    have h1 : |sgn b * eps j * dot2 (mj j) (uj j)| ≤ eps j * norm2 (mj j) := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos (heps_pos j)]
      calc eps j * |dot2 (mj j) (uj j)|
          ≤ eps j * (norm2 (mj j) * norm2 (uj j)) :=
            mul_le_mul_of_nonneg_left (abs_dot2_le _ _) (le_of_lt (heps_pos j))
        _ = eps j * norm2 (mj j) := by rw [huj_norm j, mul_one]
    have h2 : |sgn b * eps (j + 1) * dot2 (mj (j + 1)) (uj j)| ≤
        eps (j + 1) * norm2 (mj (j + 1)) := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos (heps_pos (j + 1))]
      calc eps (j + 1) * |dot2 (mj (j + 1)) (uj j)|
          ≤ eps (j + 1) * (norm2 (mj (j + 1)) * norm2 (uj j)) :=
            mul_le_mul_of_nonneg_left (abs_dot2_le _ _) (le_of_lt (heps_pos (j + 1)))
        _ = eps (j + 1) * norm2 (mj (j + 1)) := by rw [huj_norm j, mul_one]
    have hμ_l : μ j ≤ ℓ j / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hb1 := lt_of_lt_of_le (heps_lt_μ_self j) hμ_l
    have hb2 := lt_of_lt_of_le (heps_lt_μ_prev j) hμ_l
    rw [hu2, mul_one]
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
  -- (D) Miter hyperplane separation at v (j + 1) along bisector (uj j + uj (j + 1)):
  --     g(vS b j) < 0, g(vS b (j + 1)) = 0, g(vS b (j + 2)) > 0!
  have hmiter_sep_left : ∀ b j,
      dot2 (sub2 (vS b j) (v (j + 1))) (add2 (uj j) (uj (j + 1))) < 0 := by
    intro b j
    have hsub : sub2 (vS b j) (v (j + 1)) =
        add2 (smul2 (-ℓ j) (uj j)) (smul2 (sgn b * eps j) (mj j)) := by
      have hv1' := hsub_v j
      ext
      · have h1 := congrArg Prod.fst hv1'; simp [vS, add2, sub2, smul2] at h1 ⊢; linarith
      · have h2 := congrArg Prod.snd hv1'; simp [vS, add2, sub2, smul2] at h2 ⊢; linarith
    rw [hsub, dot2_add_left, dot2_smul_left (-ℓ j), dot2_smul_left (sgn b * eps j),
        dot2_add_right (uj j)]
    have hu2 : dot2 (uj j) (uj j) = 1 := by
      have := norm2_sq (uj j); rw [huj_norm j] at this; linarith
    have hnorm_sum : norm2 (add2 (uj j) (uj (j + 1))) ≤ 2 := by
      calc norm2 (add2 (uj j) (uj (j + 1)))
          ≤ norm2 (uj j) + norm2 (uj (j + 1)) := norm2_add_le _ _
        _ = 2 := by rw [huj_norm, huj_norm]; norm_num
    have hsgn_abs : |sgn b| = 1 := by cases b <;> norm_num [sgn]
    have hbound : |sgn b * eps j * dot2 (mj j) (add2 (uj j) (uj (j + 1)))| ≤
        2 * (eps j * norm2 (mj j)) := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos (heps_pos j)]
      calc eps j * |dot2 (mj j) (add2 (uj j) (uj (j + 1)))|
          ≤ eps j * (norm2 (mj j) * norm2 (add2 (uj j) (uj (j + 1)))) :=
            mul_le_mul_of_nonneg_left (abs_dot2_le _ _) (le_of_lt (heps_pos j))
        _ ≤ eps j * (norm2 (mj j) * 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hnorm_sum (norm2_nonneg _)) (le_of_lt (heps_pos j))
        _ = 2 * (eps j * norm2 (mj j)) := by ring
    rw [hu2]
    have hneg_mul : -ℓ j * (1 + dot2 (uj j) (uj (j + 1))) = -(ℓ j * (1 + dot2 (uj j) (uj (j + 1)))) := by ring
    have hpos_prod : 0 < ℓ j * (1 + dot2 (uj j) (uj (j + 1))) := mul_pos (hℓ_pos j) (hturn j)
    rw [hneg_mul]
    linarith [(abs_le.mp hbound).2, heps_turn_left j]
  have hmiter_sep_mid : ∀ b j,
      dot2 (sub2 (vS b (j + 1)) (v (j + 1))) (add2 (uj j) (uj (j + 1))) = 0 := by
    intro b j
    have hsub : sub2 (vS b (j + 1)) (v (j + 1)) = smul2 (sgn b * eps (j + 1)) (mj (j + 1)) := by
      ext <;> simp [vS, add2, sub2, smul2]
    rw [hsub, dot2_smul_left (sgn b * eps (j + 1)), hmj_ortho_bis j, mul_zero]
  have hmiter_sep_right : ∀ b j,
      0 < dot2 (sub2 (vS b (j + 2)) (v (j + 1))) (add2 (uj j) (uj (j + 1))) := by
    intro b j
    have hsub : sub2 (vS b (j + 2)) (v (j + 1)) =
        add2 (smul2 (ℓ (j + 1)) (uj (j + 1))) (smul2 (sgn b * eps (j + 2)) (mj (j + 2))) := by
      have hv1' := hsub_v (j + 1)
      ext
      · have h1 := congrArg Prod.fst hv1'; simp [vS, add2, sub2, smul2] at h1 ⊢; linarith
      · have h2 := congrArg Prod.snd hv1'; simp [vS, add2, sub2, smul2] at h2 ⊢; linarith
    rw [hsub, dot2_add_left, dot2_smul_left (ℓ (j + 1)), dot2_smul_left (sgn b * eps (j + 2)),
        dot2_add_right (uj (j + 1))]
    have hu2 : dot2 (uj (j + 1)) (uj (j + 1)) = 1 := by
      have := norm2_sq (uj (j + 1)); rw [huj_norm] at this; linarith
    have hnorm_sum : norm2 (add2 (uj j) (uj (j + 1))) ≤ 2 := by
      calc norm2 (add2 (uj j) (uj (j + 1)))
          ≤ norm2 (uj j) + norm2 (uj (j + 1)) := norm2_add_le _ _
        _ = 2 := by rw [huj_norm, huj_norm]; norm_num
    have hsgn_abs : |sgn b| = 1 := by cases b <;> norm_num [sgn]
    have hbound : |sgn b * eps (j + 2) * dot2 (mj (j + 2)) (add2 (uj j) (uj (j + 1)))| ≤
        2 * (eps (j + 2) * norm2 (mj (j + 2))) := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos (heps_pos (j + 2))]
      calc eps (j + 2) * |dot2 (mj (j + 2)) (add2 (uj j) (uj (j + 1)))|
          ≤ eps (j + 2) * (norm2 (mj (j + 2)) * norm2 (add2 (uj j) (uj (j + 1)))) :=
            mul_le_mul_of_nonneg_left (abs_dot2_le _ _) (le_of_lt (heps_pos (j + 2)))
        _ ≤ eps (j + 2) * (norm2 (mj (j + 2)) * 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hnorm_sum (norm2_nonneg _)) (le_of_lt (heps_pos (j + 2)))
        _ = 2 * (eps (j + 2) * norm2 (mj (j + 2))) := by ring
    rw [hu2, dot2_comm (uj (j + 1)) (uj j), add_comm (dot2 (uj j) (uj (j + 1))) 1]
    have hpos_prod : 0 < ℓ (j + 1) * (1 + dot2 (uj j) (uj (j + 1))) := mul_pos (hℓ_pos (j + 1)) (hturn j)
    linarith [(abs_le.mp hbound).1, heps_turn_right j]
  -- Linear interpolation of dot2 along seg:
  have hdot_seg : ∀ (x y p₀ dir : P) (t : ℝ),
      dot2 (sub2 (seg x y t) p₀) dir =
        (1 - t) * dot2 (sub2 x p₀) dir + t * dot2 (sub2 y p₀) dir := by
    intro x y p₀ dir t; unfold seg add2 sub2 smul2 dot2; ring
  -- Unified signed sequence aS b: index 0 is qL/qR, index j+1 is vS b j
  let aS : Bool → ℕ → P := fun b k =>
    match k with
    | 0 => if b then qL else qR
    | j + 1 => vS b j
  have haS_true : aS true = aL := by
    funext k; cases k with | zero => rfl | succ j => exact hvS_true j
  have haS_false : aS false = aR := by
    funext k; cases k with | zero => rfl | succ j => exact hvS_false j
  -- Properties of seg (aS b k) (aS b (k + 1)):
  -- (1) Radius from p: > r₁ on all k ≥ 1, and = (1-t)r₁ + t R₀ on k = 0
  have hrad_k0 : ∀ b t, t ∈ Set.Icc (0 : ℝ) 1 →
      dist2 p (seg (aS b 0) (aS b 1) t) = (1 - t) * r₁ + t * R₀ := by
    intro b t ht
    have hpos : 0 < (1 - t) * r₁ + t * R₀ := convex_pos hr₁ hR₀_pos ht.1 ht.2
    cases b
    · rw [haS_false, hradR, dist2_comm, dist2]
      have : sub2 (add2 p (smul2 ((1 - t) * r₁ + t * R₀) dirR)) p =
          smul2 ((1 - t) * r₁ + t * R₀) dirR := by ext <;> simp [add2, sub2, smul2]
      rw [this, norm2_smul, hdirR_norm, mul_one, abs_of_pos hpos]
    · rw [haS_true, hradL, dist2_comm, dist2]
      have : sub2 (add2 p (smul2 ((1 - t) * r₁ + t * R₀) dirL)) p =
          smul2 ((1 - t) * r₁ + t * R₀) dirL := by ext <;> simp [add2, sub2, smul2]
      rw [this, norm2_smul, hdirL_norm, mul_one, abs_of_pos hpos]
  have hrad_k1 : ∀ b t, t ∈ Set.Icc (0 : ℝ) 1 →
      r₁ < dist2 p (seg (aS b 1) (aS b 2) t) := by
    intro b t ht
    -- Along u: dot2 (seg (vS b 0) (vS b 1) t - p) u ≥ r₁; along n: |dot2 (... - p) n| > 0
    have hdu0 : dot2 (sub2 (vS b 0) p) u = r₁ := by
      have : sub2 (vS b 0) p = add2 (smul2 r₁ u) (smul2 (sgn b * eps 0) n) := by
        simp only [vS, hv0, mj, hn0_eq]; ext <;> simp [add2, sub2, smul2] <;> ring
      rw [this, dot2_add_left, dot2_smul_left r₁, dot2_smul_left (sgn b * eps 0), dot2_rot90_self]
      have hu2 : dot2 u u = 1 := by have := norm2_sq u; rw [hu_norm] at this; linarith
      rw [hu2]; ring
    have hprog := hthick_tang_prog b 0
    rw [hu0_eq] at hprog
    have hdu : r₁ ≤ dot2 (sub2 (seg (vS b 0) (vS b 1) t) p) u := by
      rw [hdot_seg]
      have hdu1 : dot2 (sub2 (vS b 1) p) u =
          dot2 (sub2 (vS b 0) p) u + dot2 (sub2 (vS b 1) (vS b 0)) u := by
        unfold sub2 dot2; ring
      rw [hdu1, hdu0]
      have : 0 ≤ t * dot2 (sub2 (vS b 1) (vS b 0)) u :=
        mul_nonneg ht.1 (le_of_lt (lt_trans (by linarith [hℓ_pos 0]) hprog))
      linarith
    have hdn : dot2 (sub2 (seg (vS b 0) (vS b 1) t) p) n =
        sgn b * ((1 - t) * eps 0 + t * eps 1) := by
      have hdiff : sub2 (seg (vS b 0) (vS b 1) t) p =
          add2 (sub2 (seg (vS b 0) (vS b 1) t) (v 0)) (smul2 r₁ u) := by
        simp only [hv0]; ext <;> simp [add2, sub2, smul2] <;> ring
      rw [hdiff, dot2_add_left, dot2_smul_left r₁, dot2_self_rot90, mul_zero, add_zero, ← hn0_eq]
      exact hthick_norm_proj b 0 t
    have hdn_ne : dot2 (sub2 (seg (vS b 0) (vS b 1) t) p) n ≠ 0 := by
      rw [hdn]
      have hpos : 0 < (1 - t) * eps 0 + t * eps 1 := convex_pos (heps_pos 0) (heps_pos 1) ht.1 ht.2
      cases b <;> simp [sgn] <;> linarith
    have hpyth := pythagoras_unit u hu_norm (sub2 (seg (vS b 0) (vS b 1) t) p)
    have hsq : r₁ ^ 2 < dist2 p (seg (vS b 0) (vS b 1) t) ^ 2 := by
      rw [dist2_comm, dist2, norm2_sq, ← hpyth]
      have hdn_sq : 0 < dot2 (sub2 (seg (vS b 0) (vS b 1) t) p) (rot90 u) ^ 2 :=
        sq_pos_of_ne_zero hdn_ne
      have hdu_sq : r₁ ^ 2 ≤ dot2 (sub2 (seg (vS b 0) (vS b 1) t) p) u ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hr₁) hdu 2
      linarith
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ (dist2_nonneg _ _) hle 2
    linarith
  have hrad_ge2 : ∀ b j, 1 ≤ j → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      R₀ < dist2 p (seg (aS b (j + 1)) (aS b (j + 2)) t) := by
    intro b j hj t ht
    have hnear := hthick_dist b j t ht
    have hμ_r : μ j ≤ (r₂ - r₁) / 8 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hcenter : (3 * r₂ + r₁) / 4 ≤ dist2 p (seg (v j) (v (j + 1)) t) := hv_far1 j hj t ht
    have htri := dist2_triangle p (seg (vS b j) (vS b (j + 1)) t) (seg (v j) (v (j + 1)) t)
    change R₀ < dist2 p (seg (vS b j) (vS b (j + 1)) t)
    linarith [hR₀_lt, heps0_lt_r]
  -- (2) Nondegeneracy: aS b k ≠ aS b (k + 1)
  have haS_ne : ∀ b k, aS b k ≠ aS b (k + 1) := by
    intro b k heq
    cases k with
    | zero =>
      have h0 := hrad_k0 b 0 ⟨le_rfl, zero_le_one⟩
      have h1 := hrad_k0 b 1 ⟨zero_le_one, le_rfl⟩
      rw [seg_zero] at h0; rw [seg_one, ← heq] at h1
      linarith [hR₀_gt]
    | succ j =>
      have h := hthick_tang_prog b j
      change ℓ j / 2 < dot2 (sub2 (aS b (j + 2)) (aS b (j + 1))) (uj j) at h
      rw [heq] at h
      have : sub2 (aS b (j + 2)) (aS b (j + 2)) = (0, 0) := (sub2_eq_zero_iff _ _).mpr rfl
      rw [this] at h; simp [dot2] at h; linarith [hℓ_pos j]
  -- (3) Separation from K' on every segment k
  have haS_not_K' : ∀ b k t, t ∈ Set.Icc (0 : ℝ) 1 → seg (aS b k) (aS b (k + 1)) t ∉ K' := by
    intro b k t ht hk
    cases k with
    | zero =>
      -- Every point on radial connector is within 2 * eps 0 < κ₀ / 2 of v 0
      have hd_q : dist2 (aS b 0) (v 0) ≤ 2 * eps 0 := by
        have hv0_eq : v 0 = add2 p (smul2 r₁ u) := hv0
        have hc1 : c ≤ 1 := by simp only [c]; exact (div_le_one hR₀_pos).mpr (le_of_lt hR₀_gt)
        have hr1_c : r₁ * (1 - c) ≤ eps 0 := by
          have h1 : r₁ * (1 - c) = r₁ * (R₀ - r₁) / R₀ := by
            simp only [c]; field_simp [ne_of_gt hR₀_pos]
          rw [h1, div_le_iff₀ hR₀_pos]
          have hmul1 : r₁ * (R₀ - r₁) ≤ r₁ * eps 0 :=
            mul_le_mul_of_nonneg_left (by linarith [hR₀_lt]) (le_of_lt hr₁)
          have hmul2 : r₁ * eps 0 ≤ eps 0 * R₀ := by
            have := mul_le_mul_of_nonneg_right (le_of_lt hR₀_gt) (le_of_lt (heps_pos 0)); linarith
          linarith
        have hr1_s : r₁ * s ≤ eps 0 := by
          simp only [s]; rw [mul_div_assoc', div_le_iff₀ hR₀_pos]
          have := mul_le_mul_of_nonneg_right (le_of_lt hR₀_gt) (le_of_lt (heps_pos 0)); linarith
        cases b
        · have hsub : sub2 (aS false 0) (v 0) =
              add2 (smul2 (r₁ * (c - 1)) u) (smul2 (-r₁ * s) n) := by
            simp only [aS, Bool.false_eq_true, ↓reduceIte, qR, dirR, hv0_eq]
            ext <;> simp [add2, sub2, smul2] <;> ring
          unfold dist2; rw [hsub]
          calc norm2 _ ≤ norm2 (smul2 (r₁ * (c - 1)) u) + norm2 (smul2 (-r₁ * s) n) :=
                norm2_add_le _ _
            _ = |r₁ * (c - 1)| + |-r₁ * s| := by
                rw [norm2_smul (r₁ * (c - 1)), norm2_smul (-r₁ * s), hu_norm, hn_norm]; ring
            _ = r₁ * (1 - c) + r₁ * s := by
                have hnp : r₁ * (c - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr₁) (by linarith)
                have hng : -r₁ * s < 0 := by have := mul_pos hr₁ hs_pos; linarith
                rw [abs_of_nonpos hnp, abs_of_neg hng]; ring
            _ ≤ eps 0 + eps 0 := by linarith
            _ = 2 * eps 0 := by ring
        · have hsub : sub2 (aS true 0) (v 0) =
              add2 (smul2 (r₁ * (c - 1)) u) (smul2 (r₁ * s) n) := by
            simp only [aS, ↓reduceIte, qL, dirL, hv0_eq]
            ext <;> simp [add2, sub2, smul2] <;> ring
          unfold dist2; rw [hsub]
          calc norm2 _ ≤ norm2 (smul2 (r₁ * (c - 1)) u) + norm2 (smul2 (r₁ * s) n) :=
                norm2_add_le _ _
            _ = |r₁ * (c - 1)| + |r₁ * s| := by
                rw [norm2_smul (r₁ * (c - 1)), norm2_smul (r₁ * s), hu_norm, hn_norm]; ring
            _ = r₁ * (1 - c) + r₁ * s := by
                have hnp : r₁ * (c - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr₁) (by linarith)
                rw [abs_of_nonpos hnp, abs_of_pos (mul_pos hr₁ hs_pos)]; ring
            _ ≤ eps 0 + eps 0 := by linarith
            _ = 2 * eps 0 := by ring
      have hd_v0 : dist2 (aS b 1) (v 0) = eps 0 := by
        change dist2 (vS b 0) (v 0) = eps 0
        have hsub : sub2 (vS b 0) (v 0) = smul2 (sgn b * eps 0) (mj 0) := by
          ext <;> simp [vS, add2, sub2, smul2]
        unfold dist2; rw [hsub, norm2_smul (sgn b * eps 0), hnj_norm 0, mul_one, abs_mul, abs_of_pos (heps_pos 0)]
        cases b <;> norm_num [sgn]
      have hseg_v0 : dist2 (seg (aS b 0) (aS b 1) t) (v 0) ≤ 2 * eps 0 := by
        calc dist2 (seg (aS b 0) (aS b 1) t) (v 0)
            ≤ (1 - t) * dist2 (aS b 0) (v 0) + t * dist2 (aS b 1) (v 0) :=
              dist2_seg_le_max _ _ _ ht.1 ht.2
          _ ≤ (1 - t) * (2 * eps 0) + t * (2 * eps 0) :=
              add_le_add (mul_le_mul_of_nonneg_left hd_q (sub_nonneg.mpr ht.2))
                (mul_le_mul_of_nonneg_left (by linarith [hd_v0, heps_pos 0]) ht.1)
          _ = 2 * eps 0 := by ring
      have hκ0' := hκ_v_le 0 0 ⟨le_rfl, zero_le_one⟩ (seg (aS b 0) (aS b 1) t) hk
      rw [seg_zero, dist2_comm] at hκ0'
      linarith [heps0_lt_κ0, hκ_v_pos 0]
    | succ j =>
      have hnear := hthick_dist b j t ht
      have hμ_κ : μ j ≤ κ_v j / 4 :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      have hκ' := hκ_v_le j t ht (seg (vS b j) (vS b (j + 1)) t) hk
      rw [dist2_comm] at hκ'
      linarith [hκ_v_pos j]
  -- (4) Master pairwise segment intersection lemma across BOTH b₁, b₂ and ALL k₁, k₂:
  have hR₀c : R₀ * c = r₁ := by simp only [c]; field_simp [ne_of_gt hR₀_pos]
  have haS_seg0 : ∀ b t, seg (aS b 0) (aS b 1) t =
      add2 p (smul2 ((1 - t) * r₁ + t * R₀) (add2 (smul2 c u) (smul2 (sgn b * s) (rot90 u)))) := by
    intro b t
    cases b
    · rw [haS_false, hradR]; ext <;> simp only [dirR, n, sgn, Bool.false_eq_true, ↓reduceIte, add2, sub2, smul2] <;> ring
    · rw [haS_true, hradL]; ext <;> simp only [dirL, n, sgn, ↓reduceIte, add2, smul2] <;> ring
  have hvS0_u : ∀ b, dot2 (sub2 (vS b 0) p) u = r₁ := by
    intro b
    have : sub2 (vS b 0) p = add2 (smul2 r₁ u) (smul2 (sgn b * eps 0) n) := by
      simp only [vS, hv0, mj, hn0_eq]; ext <;> simp [add2, sub2, smul2] <;> ring
    rw [this, dot2_add_left, dot2_smul_left r₁, dot2_smul_left (sgn b * eps 0), dot2_rot90_self]
    have hu2 : dot2 u u = 1 := by have := norm2_sq u; rw [hu_norm] at this; linarith
    rw [hu2]; ring
  have ⟨hseg_same_opp, hseg_adj, hseg_far⟩ :=
    miter_seg_intersections hr₁ hR₀_pos hR₀_gt hc_pos hs_pos hR₀c hu_norm hℓ_pos heps_pos hρ_v_pos
      (fun j => le_trans (min_le_left _ _) (min_le_right _ _))
      (fun _ _ => rfl) haS_seg0 hvS0_u hthick_dist hthick_norm_proj
      (fun b => by simpa [hu0_eq] using hthick_tang_prog b 0)
      hmiter_sep_left hmiter_sep_mid hmiter_sep_right hrad_k0 hrad_ge2 hρ_v_le
  -- (5) Convergence of aS b k to q_end
  have haS_lim : ∀ b, ∀ ε > 0, ∃ M : ℕ, ∀ k ≥ M, dist2 (aS b k) q_end < ε := by
    intro b ε hε
    obtain ⟨M₁, hM₁⟩ := hv_lim (ε / 2) (by linarith)
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max (M₁ + 2) (M₂ + 2), fun k hk => ?_⟩
    cases k with
    | zero => omega
    | succ j =>
      have hm1 : M₁ ≤ j := by omega
      have hm2 : M₂ ≤ j := by omega
      have hw_q : dist2 (v j) q_end < ε / 2 := hM₁ j hm1
      have hsub : sub2 (vS b j) (v j) = smul2 (sgn b * eps j) (mj j) := by
        ext <;> simp [vS, add2, sub2, smul2]
      have hsgn_abs : |sgn b| = 1 := by cases b <;> norm_num [sgn]
      have hd_v : dist2 (vS b j) (v j) = eps j * norm2 (mj j) := by
        unfold dist2; rw [hsub, norm2_smul (sgn b * eps j), abs_mul, hsgn_abs, one_mul, abs_of_pos (heps_pos _)]
      have hμ_inv : μ j ≤ 1 / ((j : ℝ) + 1) :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      have hlt_eps : 1 / ((j : ℝ) + 1) < ε / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hε).mp hM₂
        have h2 : (M₂ : ℝ) < (j : ℝ) + 1 := by
          have : M₂ < j + 1 := by omega
          exact_mod_cast this
        have h3 := mul_lt_mul_of_pos_right h2 (show (0 : ℝ) < ε / 2 by linarith)
        linarith
      have htri := dist2_triangle (vS b j) (v j) q_end
      change dist2 (vS b j) q_end < ε
      linarith [heps_lt_μ_self j]
  -- Step 5: Build γL, γR via dyadicPath and verify all conclusions!
  exact dyadicPath_pair_of_aS hr₁₂ hR₀_gt hc_pos hs_pos hs_lt_σ hcs_sq hK_sub hq_mem hq_far
    rfl rfl hrad_k0 hrad_k1 hrad_ge2 haS_ne haS_not_K' hseg_same_opp hseg_adj hseg_far haS_lim

/-- Master star-thickening lemma: given a simple arc `γ` from `p` to `q_end` with last exit
`q₂ = γ t₀ ∈ S(p, r₂)` (direction `u`), inner radius `r₁ < r₂`, compact obstacle `K` disjoint from
the radial stub `[p + r₁ u, p + r₂ u]` and from `γ([t₀, 1))`, and angle tolerance `σ_max > 0`,
produces two continuous injective disjoint arcs `γL, γR : [0, 1] → P` from `p + r₁ vL`, `p + r₁ vR`
to `q_end` (where `vL = c u + s n`, `vR = c u - s n` with `c² + s² = 1`, `0 < s < σ_max`),
disjoint on `[0, 1)` from `K` and staying strictly outside `B(p, r₁)` on `(0, 1]`. -/
theorem thicken_star_arc {p q_end : P} {r₁ r₂ t₀ σ_max : ℝ} {γ : ℝ → P} {K : Set P}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hσ : 0 < σ_max)
    (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1)
    (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hinj : Set.InjOn γ (Set.Icc 0 1))
    (h1 : γ 1 = q_end)
    (ht₀_eq : dist2 p (γ t₀) = r₂)
    (ht₀_gt : ∀ t ∈ Set.Ioc t₀ 1, r₂ < dist2 p (γ t))
    (hK : IsCompact K)
    (hK_arc : ∀ t ∈ Set.Ico t₀ 1, γ t ∉ K)
    (hK_stub : let u := smul2 (1 / r₂) (sub2 (γ t₀) p)
               ∀ t ∈ Set.Icc (0 : ℝ) 1,
                 seg (add2 p (smul2 r₁ u)) (γ t₀) t ∉ K) :
    let u := smul2 (1 / r₂) (sub2 (γ t₀) p)
    let n := rot90 u
    ∃ (c s : ℝ) (γL γR : ℝ → P),
      0 < c ∧ 0 < s ∧ s < σ_max ∧ c ^ 2 + s ^ 2 = 1 ∧
      ContinuousOn γL (Set.Icc 0 1) ∧ Set.InjOn γL (Set.Icc 0 1) ∧
      ContinuousOn γR (Set.Icc 0 1) ∧ Set.InjOn γR (Set.Icc 0 1) ∧
      γL 0 = add2 p (smul2 r₁ (add2 (smul2 c u) (smul2 s n))) ∧ γL 1 = q_end ∧
      γR 0 = add2 p (smul2 r₁ (sub2 (smul2 c u) (smul2 s n))) ∧ γR 1 = q_end ∧
      Disjoint (γL '' Set.Ico 0 1) (γR '' Set.Ico 0 1) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, γL t ∉ K ∧ γR t ∉ K) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, r₁ < dist2 p (γL t) ∧ r₁ < dist2 p (γR t)) := by
  intro u n
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  -- Augment K with {q_end} so thickened segments never hit q_end
  let K' : Set P := K ∪ {q_end}
  have hK' : IsCompact K' := hK.union isCompact_singleton
  have hK'_arc : ∀ t ∈ Set.Ico t₀ 1, γ t ∉ K' := by
    intro t ht hmem
    rcases hmem with h | h
    · exact hK_arc t ht h
    · rw [Set.mem_singleton_iff, ← h1] at h
      have := hinj ⟨by linarith [ht.1], le_of_lt ht.2⟩ ⟨zero_le_one, le_rfl⟩ h
      linarith [ht.2]
  have hu_norm : norm2 u = 1 := by
    rw [norm2_smul, abs_of_pos (div_pos one_pos hr₂)]
    have : norm2 (sub2 (γ t₀) p) = r₂ := by rw [← dist2, dist2_comm, ht₀_eq]
    rw [this]; field_simp
  have hn_norm : norm2 n = 1 := by rw [norm2_rot90, hu_norm]
  have hq2_eq : add2 p (smul2 r₂ u) = γ t₀ := by
    ext <;> simp [u, add2, smul2, sub2] <;> field_simp [ne_of_gt hr₂] <;> ring
  have hK'_stub : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      seg (add2 p (smul2 r₁ u)) (γ t₀) t ∉ K' := by
    intro t ht hmem
    rcases hmem with h | h
    · exact hK_stub t ht h
    · rw [Set.mem_singleton_iff] at h
      have hfar : r₂ < dist2 p q_end := by rw [← h1]; exact ht₀_gt 1 ⟨ht₀1, le_rfl⟩
      have hseg_eq : seg (add2 p (smul2 r₁ u)) (γ t₀) t =
          add2 p (smul2 ((1 - t) * r₁ + t * r₂) u) := by
        rw [← hq2_eq]; ext <;> simp [seg, add2, smul2] <;> ring
      rw [hseg_eq] at h
      have hd : dist2 p q_end = (1 - t) * r₁ + t * r₂ := by
        rw [← h, dist2_comm, dist2]
        have : sub2 (add2 p (smul2 ((1 - t) * r₁ + t * r₂) u)) p =
            smul2 ((1 - t) * r₁ + t * r₂) u := by ext <;> simp [add2, sub2, smul2]
        rw [this, norm2_smul, hu_norm, mul_one, abs_of_pos (convex_pos hr₁ hr₂ ht.1 ht.2)]
      linarith [convex_le (le_of_lt hr₁₂) ht.2]
  -- Step 1: Block-tube PL approximation
  obtain ⟨a, η, ρ_pl, κ_pl, N_pl, hη, ha0, ha_ne, hseg0_r, ha1_gt, ha01_lt,
          hseg_ge1_r, hκ_pl, hρ_pl, hlim_pl⟩ :=
    exists_block_tube_polyline hr₁ hr₁₂ ht₀0 ht₀1 hcont hinj h1 ht₀_eq ht₀_gt hK' hK'_arc
  -- Step 2: Finite greedy loop erasure
  obtain ⟨w, ρ_w, κ_w, hw0, hw_ne, hsegw0_r, ⟨lam, hlam0, hlam1, hw1_eq⟩,
          hsegw_ge1_r, hwadj, hρ_w, hκ_w, hw_lim⟩ :=
    exists_loop_erased_polyline hr₁ hr₁₂ hη (by rw [ha0, ht₀_eq]) ha_ne hseg0_r ha1_gt ha01_lt
      hseg_ge1_r hκ_pl hρ_pl hlim_pl
  -- Step 3: Prepend radial stub v 0 = p + r₁ u, v 1 = γ t₀ = w 0, v (m + 1) = w m
  let q₁ : P := add2 p (smul2 r₁ u)
  let v : ℕ → P := fun j => match j with | 0 => q₁ | j + 1 => w j
  have hv0 : v 0 = q₁ := rfl
  have hv1 : v 1 = γ t₀ := by simp [v, hw0, ha0]
  have hv_ne : ∀ j, v j ≠ v (j + 1) := by
    intro j
    cases j with
    | zero =>
      intro heq
      have h1 : dist2 p (v 0) = r₁ := by
        rw [hv0, dist2_comm, dist2]
        have : sub2 q₁ p = smul2 r₁ u := by ext <;> simp [q₁, add2, sub2, smul2]
        rw [this, norm2_smul, hu_norm, mul_one, abs_of_pos hr₁]
      rw [heq, hv1, ht₀_eq] at h1; linarith
    | succ m => exact hw_ne m
  -- Stub clearance from K'
  have hstub_comp : IsCompact (seg (v 0) (v 1) '' Set.Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn (continuous_seg _ _).continuousOn
  have hstub_disjK : Disjoint (seg (v 0) (v 1) '' Set.Icc 0 1) K' := by
    rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ hk; rw [hv0, hv1] at *; exact hK'_stub t ht hk
  obtain ⟨κ₀, hκ₀, hκ₀_le⟩ := exists_pos_dist2_of_isCompact_disjoint hstub_comp hK' hstub_disjK
  -- Adjacent intersection property for ALL j ≥ 0 (including j = 0: stub vs seg (w 0) (w 1))
  have hv_adj : ∀ j, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      seg (v j) (v (j + 1)) s = seg (v (j + 1)) (v (j + 2)) t → s = 1 ∧ t = 0 := by
    intro j
    cases j with
    | zero =>
      intro s hs t ht heq
      -- seg q₁ (γ t₀) s = seg (w 0) (w 1) t
      have hleft_eq : seg (v 0) (v 1) s = add2 p (smul2 ((1 - s) * r₁ + s * r₂) u) := by
        rw [hv0, hv1, ← hq2_eq]; ext <;> simp [q₁, seg, add2, smul2] <;> ring
      have hright_eq : seg (v 1) (v 2) t = seg (a 0) (a 1) (t * lam) := by
        change seg (w 0) (w 1) t = _
        rw [hw0, hw1_eq]
        have := seg_subseg_mem (a 0) (a 1) 0 lam t
        simpa [seg_zero] using this
      -- If t > 0, then a 1 - a 0 is a non-positive multiple of u, contradicting dist2 p (a 1) > r₂!
      by_cases ht0 : t = 0
      · subst ht0
        have heq' : seg (v 0) (v 1) s = seg (v 0) (v 1) 1 := by
          rw [seg_one]; simpa [seg_zero] using heq
        exact ⟨seg_injective (hv_ne 0) heq', rfl⟩
      · exfalso
        have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have htl : 0 < t * lam := mul_pos htpos hlam0
        have hsub : sub2 (seg (a 0) (a 1) (t * lam)) (γ t₀) =
            smul2 (t * lam) (sub2 (a 1) (γ t₀)) := by
          rw [← ha0]; exact seg_sub_start (a 0) (a 1) (t * lam)
        have hsubL : sub2 (seg (v 0) (v 1) s) (γ t₀) = smul2 ((s - 1) * (r₂ - r₁)) u := by
          rw [hleft_eq, ← hq2_eq]; ext <;> simp [add2, sub2, smul2] <;> ring
        rw [heq, hright_eq] at hsubL
        rw [hsub] at hsubL
        -- Therefore a 1 - γ t₀ = c * u with c = ((s - 1) * (r₂ - r₁)) / (t * lam) ≤ 0
        set c := ((s - 1) * (r₂ - r₁)) / (t * lam)
        have hc_le : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (by linarith [hr₁₂])) (le_of_lt htl)
        have ha1_sub : sub2 (a 1) (γ t₀) = smul2 c u := by
          ext
          · have h1 := congrArg Prod.fst hsubL; simp [smul2, c] at h1 ⊢
            field_simp [ne_of_gt htl]; linarith
          · have h2 := congrArg Prod.snd hsubL; simp [smul2, c] at h2 ⊢
            field_simp [ne_of_gt htl]; linarith
        have hc_abs : |c| < (r₂ - r₁) / 4 := by
          have : dist2 (a 1) (γ t₀) = |c| := by
            unfold dist2; rw [ha1_sub, norm2_smul, hu_norm, mul_one]
          rw [← this, dist2_comm, ← ha0]; exact ha01_lt
        have ha1_p : sub2 (a 1) p = smul2 (r₂ + c) u := by
          have h1 : sub2 (a 1) p = add2 (sub2 (a 1) (γ t₀)) (sub2 (γ t₀) p) := by
            ext <;> simp [add2, sub2]
          rw [h1, ha1_sub, ← hq2_eq]
          ext <;> simp [add2, sub2, smul2] <;> ring
        have hdist_a1 : dist2 p (a 1) = r₂ + c := by
          rw [dist2_comm, dist2, ha1_p, norm2_smul, hu_norm, mul_one,
              abs_of_pos (by linarith [(abs_lt.mp hc_abs).1])]
        linarith
    | succ m => exact hwadj m
  -- Separation ρ_v j from r ≥ j + 2
  let ρ_v : ℕ → ℝ := fun j => match j with | 0 => η | j + 1 => ρ_w j
  have hρ_v_pos : ∀ j, 0 < ρ_v j := fun j => by
    cases j with | zero => exact hη | succ m => exact (hρ_w m).1
  have hρ_v_le : ∀ j r, j + 2 ≤ r → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ρ_v j ≤ dist2 (seg (v j) (v (j + 1)) s) (seg (v r) (v (r + 1)) t) := by
    intro j r hjr s hs t ht
    cases j with
    | zero =>
      cases r with
      | zero => omega
      | succ r' =>
        have hr'1 : 1 ≤ r' := by omega
        have hfar := hsegw_ge1_r r' hr'1 t ht
        have hleft_eq : seg (v 0) (v 1) s = add2 p (smul2 ((1 - s) * r₁ + s * r₂) u) := by
          rw [hv0, hv1, ← hq2_eq]; ext <;> simp [q₁, seg, add2, smul2] <;> ring
        have hd_s : dist2 p (seg (v 0) (v 1) s) ≤ r₂ := by
          rw [hleft_eq, dist2_comm, dist2]
          have : sub2 (add2 p (smul2 ((1 - s) * r₁ + s * r₂) u)) p =
              smul2 ((1 - s) * r₁ + s * r₂) u := by ext <;> simp [add2, sub2, smul2]
          rw [this, norm2_smul, hu_norm, mul_one, abs_of_pos (convex_pos hr₁ hr₂ hs.1 hs.2)]
          exact convex_le (le_of_lt hr₁₂) hs.2
        have htri := dist2_triangle p (seg (v 0) (v 1) s) (seg (v (r' + 1)) (v (r' + 2)) t)
        change r₂ + η ≤ dist2 p (seg (v (r' + 1)) (v (r' + 2)) t) at hfar
        simp only [ρ_v]; linarith
    | succ m =>
      cases r with
      | zero => omega
      | succ r' => exact (hρ_w m).2 r' (by omega) s hs t ht
  -- Clearance κ_v j from K'
  let κ_v : ℕ → ℝ := fun j => match j with | 0 => κ₀ | j + 1 => κ_w j
  have hκ_v_pos : ∀ j, 0 < κ_v j := fun j => by
    cases j with | zero => exact hκ₀ | succ m => exact (hκ_w m).1
  have hκ_v_le : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k ∈ K',
      κ_v j ≤ dist2 (seg (v j) (v (j + 1)) t) k := by
    intro j t ht k hk
    cases j with
    | zero => exact hκ₀_le _ ⟨t, ht, rfl⟩ k hk
    | succ m => exact (hκ_w m).2 t ht k hk
  exact miter_thicken_polyline (K' := K') hr₁ hr₁₂ hσ hη hu_norm Set.subset_union_left (Or.inr rfl)
    (by rw [← h1]; exact ht₀_gt 1 ⟨ht₀1, le_rfl⟩)
    hv0 (by rw [hv1, ← hq2_eq]) hv_ne hv_adj
    (fun j hj t ht => by
      cases j with
      | zero => omega
      | succ m =>
        cases m with
        | zero => exact hsegw0_r t ht
        | succ m' =>
          have := hsegw_ge1_r (m' + 1) (Nat.succ_pos m') t ht
          linarith)
    hρ_v_pos hρ_v_le hκ_v_pos hκ_v_le
    (fun ε hε => by
      obtain ⟨M, hM⟩ := hw_lim ε hε
      exact ⟨M + 1, fun j hj => by cases j with | zero => omega | succ m => exact hM m (by omega)⟩)

/-! ### Part 8: Arc Reversal, Concatenation, and Isolated Vertex Relocation -/

def revArc (γ : ℝ → P) (t : ℝ) : P := γ (1 - t)

lemma revArc_continuousOn {γ : ℝ → P} (h : ContinuousOn γ (Set.Icc 0 1)) :
    ContinuousOn (revArc γ) (Set.Icc 0 1) := by
  refine h.comp (continuous_const.sub continuous_id).continuousOn ?_
  intro t ht; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

lemma revArc_injOn {γ : ℝ → P} (h : Set.InjOn γ (Set.Icc 0 1)) :
    Set.InjOn (revArc γ) (Set.Icc 0 1) := by
  intro s hs t ht heq
  have h1 := h ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩ heq
  linarith

lemma revArc_zero (γ : ℝ → P) : revArc γ 0 = γ 1 := by simp [revArc]
lemma revArc_one (γ : ℝ → P) : revArc γ 1 = γ 0 := by simp [revArc]

lemma revArc_image_Ioo (γ : ℝ → P) : revArc γ '' Set.Ioo 0 1 = γ '' Set.Ioo 0 1 := by
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩; refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    simp [revArc]

lemma revArc_image_Ico (γ : ℝ → P) : revArc γ '' Set.Ico 0 1 = γ '' Set.Ioc 0 1 := by
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩; refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    simp [revArc]

noncomputable def concat2 (γ₁ γ₂ : ℝ → P) (t : ℝ) : P :=
  if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)

lemma concat2_zero (γ₁ γ₂ : ℝ → P) : concat2 γ₁ γ₂ 0 = γ₁ 0 := by
  simp [concat2]

lemma concat2_one (γ₁ γ₂ : ℝ → P) : concat2 γ₁ γ₂ 1 = γ₂ 1 := by
  unfold concat2; rw [if_neg (by norm_num)]; norm_num

lemma concat2_continuousOn {γ₁ γ₂ : ℝ → P}
    (h₁ : ContinuousOn γ₁ (Set.Icc 0 1)) (h₂ : ContinuousOn γ₂ (Set.Icc 0 1))
    (hjoin : γ₁ 1 = γ₂ 0) :
    ContinuousOn (concat2 γ₁ γ₂) (Set.Icc 0 1) := by
  have h1 : ContinuousOn (fun t : ℝ => γ₁ (2 * t)) (Set.Icc 0 (1 / 2)) :=
    h₁.comp (continuous_const.mul continuous_id).continuousOn
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have h2 : ContinuousOn (fun t : ℝ => γ₂ (2 * t - 1)) (Set.Icc (1 / 2) 1) :=
    h₂.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have h1' : ContinuousOn (concat2 γ₁ γ₂) (Set.Icc 0 (1 / 2)) :=
    h1.congr (fun t ht => by unfold concat2; rw [if_pos ht.2])
  have h2' : ContinuousOn (concat2 γ₁ γ₂) (Set.Icc (1 / 2) 1) :=
    h2.congr (fun t ht => by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · unfold concat2; rw [if_pos le_rfl]; norm_num; exact hjoin
      · unfold concat2; rw [if_neg (by linarith)])
  have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) ∪ Set.Icc (1 / 2) 1 := by
    ext t; simp only [Set.mem_Icc, Set.mem_union]; constructor
    · intro ⟨h0, h1⟩; rcases le_or_gt t (1 / 2) with h | h
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨le_of_lt h, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> exact ⟨by linarith, by linarith⟩
  rw [hunion]
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases lt_trichotomy t₀ (1 / 2) with hlt | rfl | hgt
  · have ht1 : t₀ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by rcases ht₀ with h | h <;> linarith [h.1], le_of_lt hlt⟩
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp (h1' t₀ ht1) ε hε
    refine ⟨min δ (1 / 2 - t₀), lt_min hδ (by linarith), fun t ht htd => ?_⟩
    have hlt2 : t < 1 / 2 := by
      rw [Real.dist_eq] at htd
      have := (abs_lt.mp (lt_of_lt_of_le htd (min_le_right _ _))).2; linarith
    exact hb ⟨by rcases ht with h | h <;> linarith [h.1], le_of_lt hlt2⟩
      (lt_of_lt_of_le htd (min_le_left _ _))
  · obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (h1' (1 / 2) ⟨by norm_num, le_rfl⟩) ε hε
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (h2' (1 / 2) ⟨le_rfl, by norm_num⟩) ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht htd => ?_⟩
    rcases le_or_gt t (1 / 2) with hle | hgt'
    · exact hb₁ ⟨by rcases ht with h | h <;> linarith [h.1], hle⟩ (lt_of_lt_of_le htd (min_le_left _ _))
    · exact hb₂ ⟨le_of_lt hgt', by rcases ht with h | h <;> linarith [h.2]⟩ (lt_of_lt_of_le htd (min_le_right _ _))
  · have ht2 : t₀ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨le_of_lt hgt, by rcases ht₀ with h | h <;> linarith [h.2]⟩
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp (h2' t₀ ht2) ε hε
    refine ⟨min δ (t₀ - 1 / 2), lt_min hδ (by linarith), fun t ht htd => ?_⟩
    have hgt2 : 1 / 2 < t := by
      rw [Real.dist_eq] at htd
      have := (abs_lt.mp (lt_of_lt_of_le htd (min_le_right _ _))).1; linarith
    exact hb ⟨le_of_lt hgt2, by rcases ht with h | h <;> linarith [h.2]⟩
      (lt_of_lt_of_le htd (min_le_left _ _))

lemma concat2_injOn {γ₁ γ₂ : ℝ → P}
    (h₁ : Set.InjOn γ₁ (Set.Icc 0 1)) (h₂ : Set.InjOn γ₂ (Set.Icc 0 1))
    (hjoin : γ₁ 1 = γ₂ 0)
    (hdisj : Disjoint (γ₁ '' Set.Ico 0 1) (γ₂ '' Set.Ioc 0 1)) :
    Set.InjOn (concat2 γ₁ γ₂) (Set.Icc 0 1) := by
  intro s hs t ht heq
  by_cases hs1 : s ≤ 1 / 2
  · by_cases ht1 : t ≤ 1 / 2
    · simp only [concat2, hs1, ht1, ↓reduceIte] at heq
      have := h₁ ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ heq
      linarith
    · simp only [concat2, hs1, ht1, ↓reduceIte] at heq
      rcases lt_or_eq_of_le hs1 with hslt | rfl
      · exfalso
        exact Set.disjoint_left.mp hdisj
          ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, rfl⟩
          ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, heq.symm⟩
      · exfalso
        have h1 : γ₂ 0 = γ₂ (2 * t - 1) := by
          rw [← hjoin]; simpa using heq
        have := h₂ ⟨le_rfl, zero_le_one⟩ ⟨by linarith, by linarith [ht.2]⟩ h1
        linarith
  · by_cases ht1 : t ≤ 1 / 2
    · simp only [concat2, hs1, ht1, ↓reduceIte] at heq
      rcases lt_or_eq_of_le ht1 with htlt | rfl
      · exfalso
        exact Set.disjoint_left.mp hdisj
          ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
          ⟨2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, heq⟩
      · exfalso
        have h1 : γ₂ 0 = γ₂ (2 * s - 1) := by
          rw [← hjoin]; simpa using heq.symm
        have := h₂ ⟨le_rfl, zero_le_one⟩ ⟨by linarith, by linarith [hs.2]⟩ h1
        linarith
    · simp only [concat2, hs1, ht1, ↓reduceIte] at heq
      have := h₂ ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith [ht.2]⟩ heq
      linarith

lemma concat2_image_Ioo {γ₁ γ₂ : ℝ → P} (_hjoin : γ₁ 1 = γ₂ 0) :
    concat2 γ₁ γ₂ '' Set.Ioo 0 1 ⊆
      (γ₁ '' Set.Ioo 0 1) ∪ {γ₁ 1} ∪ (γ₂ '' Set.Ioo 0 1) := by
  rintro _ ⟨t, ht, rfl⟩
  rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
  · left; left
    refine ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
    unfold concat2; rw [if_pos (le_of_lt hlt)]
  · left; right
    unfold concat2; rw [if_pos le_rfl]; norm_num
  · right
    refine ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
    unfold concat2; rw [if_neg (by linarith)]

lemma concat2_image_Ioc {γ₁ γ₂ : ℝ → P} :
    concat2 γ₁ γ₂ '' Set.Ioc 0 1 ⊆
      (γ₁ '' Set.Ioc 0 1) ∪ (γ₂ '' Set.Ioc 0 1) := by
  rintro _ ⟨t, ht, rfl⟩
  by_cases hle : t ≤ 1 / 2
  · left
    refine ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
    unfold concat2; rw [if_pos hle]
  · right
    refine ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
    unfold concat2; rw [if_neg hle]

/-- Relocate an isolated vertex `v` outside a bounding ball of all other vertices and all arcs. -/
lemma planar_relocate_isolated {n : ℕ} (F : SimpleGraph (Fin n)) (v : Fin n)
    (hiso : ∀ w, ¬ F.Adj v w)
    (pos : Fin n → P)
    (hpos_inj : ∀ a b, a ≠ v → b ≠ v → pos a = pos b → a = b)
    (arc : Edge F → ℝ → P)
    (harc_prop : ∀ e, ContinuousOn (arc e) (Set.Icc 0 1) ∧ Set.InjOn (arc e) (Set.Icc 0 1) ∧
      arc e 0 = pos e.val.1 ∧ arc e 1 = pos e.val.2)
    (harc_v : ∀ e w, w ≠ v → pos w ∉ arc e '' Set.Ioo 0 1)
    (harc_disj : ∀ e f, e ≠ f → Disjoint (arc e '' Set.Ioo 0 1) (arc f '' Set.Ioo 0 1)) :
    Planar F := by
  -- Find a uniform radius R ≥ 0 bounding all pos w (w ≠ v) and all arc e '' Icc 0 1.
  have hbd_arc : ∀ e : Edge F, ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist2 (0, 0) (arc e t) ≤ R := by
    intro e
    have hcomp : IsCompact (arc e '' Set.Icc 0 1) :=
      isCompact_Icc.image_of_continuousOn (harc_prop e).1
    have hne : (arc e '' Set.Icc 0 1).Nonempty := ⟨arc e 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hcont : Continuous (fun z : P => dist2 (0, 0) z) :=
      continuous_dist2.comp (continuous_const.prodMk continuous_id)
    obtain ⟨z₀, _, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
    exact ⟨dist2 (0, 0) z₀, dist2_nonneg _ _, fun t ht => hmax ⟨t, ht, rfl⟩⟩
  choose R_arc hR_arc0 hR_arc_le using hbd_arc
  let R : ℝ := (∑ w : Fin n, dist2 (0, 0) (pos w)) + (∑ e : Edge F, R_arc e) + 1
  have hR_pos : 0 < R := by
    have h1 : 0 ≤ ∑ w : Fin n, dist2 (0, 0) (pos w) :=
      Finset.sum_nonneg (fun w _ => dist2_nonneg _ _)
    have h2 : 0 ≤ ∑ e : Edge F, R_arc e :=
      Finset.sum_nonneg (fun e _ => hR_arc0 e)
    linarith
  have hR_v : ∀ w : Fin n, dist2 (0, 0) (pos w) < R := fun w => by
    have h1 : dist2 (0, 0) (pos w) ≤ ∑ u : Fin n, dist2 (0, 0) (pos u) :=
      Finset.single_le_sum (fun u _ => dist2_nonneg _ _) (Finset.mem_univ w)
    have h2 : 0 ≤ ∑ e : Edge F, R_arc e := Finset.sum_nonneg (fun e _ => hR_arc0 e)
    linarith
  have hR_e : ∀ e : Edge F, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist2 (0, 0) (arc e t) < R := fun e t ht => by
    have h1 : 0 ≤ ∑ u : Fin n, dist2 (0, 0) (pos u) :=
      Finset.sum_nonneg (fun u _ => dist2_nonneg _ _)
    have h2 : R_arc e ≤ ∑ f : Edge F, R_arc f :=
      Finset.single_le_sum (fun f _ => hR_arc0 f) (Finset.mem_univ e)
    have h3 := hR_arc_le e t ht
    linarith
  let pos' : Fin n → P := Function.update pos v (R, 0)
  have hdist_pv : dist2 (0, 0) (R, 0) = R := by
    unfold dist2 norm2 dot2 sub2
    have : (0 - R) * (0 - R) + (0 - 0) * (0 - 0) = R ^ 2 := by ring
    rw [this, Real.sqrt_sq (le_of_lt hR_pos)]
  have hpos'_inj : Function.Injective pos' := by
    intro a b heq
    by_cases ha : a = v
    · by_cases hb : b = v
      · exact ha.trans hb.symm
      · exfalso
        rw [ha] at heq
        simp only [pos', Function.update_self, Function.update_of_ne hb] at heq
        have := hR_v b; rw [← heq, hdist_pv] at this; linarith
    · by_cases hb : b = v
      · exfalso
        rw [hb] at heq
        simp only [pos', Function.update_self, Function.update_of_ne ha] at heq
        have := hR_v a; rw [heq, hdist_pv] at this; linarith
      · simp only [pos', Function.update_of_ne ha, Function.update_of_ne hb] at heq
        exact hpos_inj a b ha hb heq
  refine ⟨pos', hpos'_inj, arc, ?_, ?_, harc_disj⟩
  · intro e
    have h1 : e.val.1 ≠ v := fun he => hiso e.val.2 (he ▸ e.2.2)
    have h2 : e.val.2 ≠ v := fun he => hiso e.val.1 (he ▸ e.2.2.symm)
    refine ⟨(harc_prop e).1, (harc_prop e).2.1, ?_, ?_⟩
    · dsimp only [pos']; rw [Function.update_of_ne h1]; exact (harc_prop e).2.2.1
    · dsimp only [pos']; rw [Function.update_of_ne h2]; exact (harc_prop e).2.2.2
  · intro e w
    by_cases hw : w = v
    · subst hw
      simp only [pos', Function.update_self]
      rintro ⟨t, ht, heq⟩
      have := hR_e e t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      rw [heq, hdist_pv] at this
      linarith
    · dsimp only [pos']; rw [Function.update_of_ne hw]
      exact harc_v e w hw

/-! ### Part 9: Zero-Trigonometry 3-Chord Separation on the Unit Circle -/

lemma noncollinear_unit_circle {u₁ u₂ u₃ : P}
    (hu₁ : norm2 u₁ = 1) (hu₂ : norm2 u₂ = 1) (hu₃ : norm2 u₃ = 1)
    (h12 : u₁ ≠ u₂) (h23 : u₂ ≠ u₃) (h31 : u₃ ≠ u₁) :
    cross2 (sub2 u₂ u₁) (sub2 u₃ u₁) ≠ 0 := by
  intro hzero
  have hd12 : 0 < dot2 (sub2 u₂ u₁) (sub2 u₂ u₁) := by
    have hpos := (dist2_pos_iff u₂ u₁).mpr h12.symm
    rw [← norm2_sq]; exact sq_pos_of_pos hpos
  let s : ℝ := dot2 (sub2 u₃ u₁) (sub2 u₂ u₁) / dot2 (sub2 u₂ u₁) (sub2 u₂ u₁)
  -- Since cross2 (u₂ - u₁) (u₃ - u₁) = 0, u₃ - u₁ = s * (u₂ - u₁)
  have hcol : sub2 u₃ u₁ = smul2 s (sub2 u₂ u₁) := by
    have hcr : (u₂.1 - u₁.1) * (u₃.2 - u₁.2) - (u₂.2 - u₁.2) * (u₃.1 - u₁.1) = 0 := hzero
    have hd12' : (u₂.1 - u₁.1) * (u₂.1 - u₁.1) + (u₂.2 - u₁.2) * (u₂.2 - u₁.2) ≠ 0 := by
      unfold dot2 sub2 at hd12; exact ne_of_gt hd12
    ext
    · simp only [sub2, smul2, s, dot2]
      rw [div_mul_eq_mul_div, eq_div_iff hd12']
      linear_combination -(u₂.2 - u₁.2) * hcr
    · simp only [sub2, smul2, s, dot2]
      rw [div_mul_eq_mul_div, eq_div_iff hd12']
      linear_combination (u₂.1 - u₁.1) * hcr
  have hs0 : s ≠ 0 := by
    intro hs; rw [hs] at hcol
    have : sub2 u₃ u₁ = (0, 0) := by simpa [smul2] using hcol
    exact h31 ((sub2_eq_zero_iff u₃ u₁).mp this)
  have hs1 : s ≠ 1 := by
    intro hs; rw [hs] at hcol
    have : sub2 u₃ u₁ = sub2 u₂ u₁ := by simpa [smul2] using hcol
    have h1 := congrArg Prod.fst this; have h2 := congrArg Prod.snd this
    simp [sub2] at h1 h2
    exact h23 (Prod.ext (by linarith) (by linarith)).symm
  have hq1 : dot2 u₁ u₁ = 1 := by have := norm2_sq u₁; rw [hu₁] at this; linarith
  have hq2 : dot2 u₂ u₂ = 1 := by have := norm2_sq u₂; rw [hu₂] at this; linarith
  have hq3 : dot2 u₃ u₃ = 1 := by have := norm2_sq u₃; rw [hu₃] at this; linarith
  have h2dot : 2 * dot2 u₁ (sub2 u₂ u₁) = -dot2 (sub2 u₂ u₁) (sub2 u₂ u₁) := by
    have h1 : u₁.1 * u₁.1 + u₁.2 * u₁.2 = 1 := hq1
    have h2 : u₂.1 * u₂.1 + u₂.2 * u₂.2 = 1 := hq2
    unfold dot2 sub2; linarith
  have hu3_eq : u₃ = add2 u₁ (smul2 s (sub2 u₂ u₁)) := by
    ext
    · have := congrArg Prod.fst hcol; simp [sub2, add2, smul2] at this ⊢; linarith
    · have := congrArg Prod.snd hcol; simp [sub2, add2, smul2] at this ⊢; linarith
  have hq3' : dot2 u₃ u₃ =
      dot2 u₁ u₁ + 2 * s * dot2 u₁ (sub2 u₂ u₁) + s ^ 2 * dot2 (sub2 u₂ u₁) (sub2 u₂ u₁) := by
    rw [hu3_eq]; unfold dot2 add2 smul2 sub2; ring
  have hprod : s * (s - 1) * dot2 (sub2 u₂ u₁) (sub2 u₂ u₁) = 0 := by
    have hstep : dot2 u₃ u₃ = dot2 u₁ u₁ + s * (-dot2 (sub2 u₂ u₁) (sub2 u₂ u₁)) +
        s ^ 2 * dot2 (sub2 u₂ u₁) (sub2 u₂ u₁) := by
      rw [hq3']; linear_combination s * h2dot
    rw [hq3, hq1] at hstep
    linear_combination -hstep
  have hss : s * (s - 1) = 0 := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hd12)
  rcases mul_eq_zero.mp hss with h | h
  · exact hs0 h
  · exact hs1 (sub_eq_zero.mp h)

/-- One cyclic separation inequality: given unit vectors `u₁, u₂, u₃` with `Δ = cross2 (u₂ - u₁) (u₃ - u₁) > 0`,
and offsets `vL i = c_i u_i + s_i (rot90 u_i)`, `vR i = c_i u_i - s_i (rot90 u_i)` with `0 < s_i < min d₁₂ (Δ / 4)`,
the linear functional `f(x) = cross2 (u₂ - u₁) (x - u₁)` is strictly negative on `vL 1` and `vR 2`,
and strictly positive on `vR 1, vL 2, vL 3, vR 3`. -/
lemma ccw_line_sep {u₁ u₂ u₃ : P} {c₁ s₁ c₂ s₂ c₃ s₃ : ℝ}
    (hu₁ : norm2 u₁ = 1) (hu₂ : norm2 u₂ = 1) (hu₃ : norm2 u₃ = 1)
    (_hΔ : 0 < cross2 (sub2 u₂ u₁) (sub2 u₃ u₁))
    (hc₁ : 0 < c₁) (hs₁ : 0 < s₁) (hcs₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (hc₂ : 0 < c₂) (hs₂ : 0 < s₂) (hcs₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hc₃ : 0 < c₃) (hs₃ : 0 < s₃) (hcs₃ : c₃ ^ 2 + s₃ ^ 2 = 1)
    (_h12 : u₁ ≠ u₂)
    (hb₁ : s₁ < 1 - dot2 u₁ u₂)
    (hb₂ : s₂ < 1 - dot2 u₁ u₂)
    (hb₃ : 4 * s₃ < cross2 (sub2 u₂ u₁) (sub2 u₃ u₁)) :
    let f : P → ℝ := fun x => cross2 (sub2 u₂ u₁) (sub2 x u₁)
    let vL₁ := add2 (smul2 c₁ u₁) (smul2 s₁ (rot90 u₁))
    let vR₁ := sub2 (smul2 c₁ u₁) (smul2 s₁ (rot90 u₁))
    let vL₂ := add2 (smul2 c₂ u₂) (smul2 s₂ (rot90 u₂))
    let vR₂ := sub2 (smul2 c₂ u₂) (smul2 s₂ (rot90 u₂))
    let vL₃ := add2 (smul2 c₃ u₃) (smul2 s₃ (rot90 u₃))
    let vR₃ := sub2 (smul2 c₃ u₃) (smul2 s₃ (rot90 u₃))
    f vL₁ < 0 ∧ f vR₂ < 0 ∧ 0 < f vR₁ ∧ 0 < f vL₂ ∧ 0 < f vL₃ ∧ 0 < f vR₃ := by
  intro f vL₁ vR₁ vL₂ vR₂ vL₃ vR₃
  have hq1 : u₁.1 * u₁.1 + u₁.2 * u₁.2 = 1 := by
    have := norm2_sq u₁; rw [hu₁] at this; unfold dot2 at this; linarith
  have hq2 : u₂.1 * u₂.1 + u₂.2 * u₂.2 = 1 := by
    have := norm2_sq u₂; rw [hu₂] at this; unfold dot2 at this; linarith
  have hcr_abs : |cross2 u₂ u₁| ≤ 1 := by
    have : cross2 u₂ u₁ = dot2 (rot90 u₂) u₁ := by unfold cross2 dot2 rot90; ring
    rw [this]; calc |dot2 (rot90 u₂) u₁| ≤ norm2 (rot90 u₂) * norm2 u₁ := abs_dot2_le _ _
      _ = 1 := by rw [norm2_rot90, hu₂, hu₁, mul_one]
  have hcr_le : cross2 u₂ u₁ ≤ 1 := (abs_le.mp hcr_abs).2
  have hcr_ge : -1 ≤ cross2 u₂ u₁ := (abs_le.mp hcr_abs).1
  have hc1_le : 1 - c₁ ≤ s₁ ^ 2 := by nlinarith
  have hc2_le : 1 - c₂ ≤ s₂ ^ 2 := by nlinarith
  have hc3_le : 1 - c₃ ≤ s₃ ^ 2 := by nlinarith
  have hc1_lt1 : c₁ < 1 := by nlinarith
  have hc2_lt1 : c₂ < 1 := by nlinarith
  have hc3_lt1 : c₃ < 1 := by nlinarith
  have hf_vL1 : f vL₁ = (c₁ - 1) * cross2 u₂ u₁ - s₁ * (1 - dot2 u₁ u₂) := by
    unfold f vL₁ cross2 dot2 add2 sub2 smul2 rot90; linear_combination -s₁ * hq1
  have hf_vR1 : f vR₁ = (c₁ - 1) * cross2 u₂ u₁ + s₁ * (1 - dot2 u₁ u₂) := by
    unfold f vR₁ cross2 dot2 sub2 smul2 rot90; linear_combination s₁ * hq1
  have hf_vR2 : f vR₂ = (c₂ - 1) * cross2 u₂ u₁ - s₂ * (1 - dot2 u₁ u₂) := by
    unfold f vR₂ cross2 dot2 sub2 smul2 rot90; linear_combination -s₂ * hq2
  have hf_vL2 : f vL₂ = (c₂ - 1) * cross2 u₂ u₁ + s₂ * (1 - dot2 u₁ u₂) := by
    unfold f vL₂ cross2 dot2 add2 sub2 smul2 rot90; linear_combination s₂ * hq2
  have hnorm_diff : norm2 (sub2 u₂ u₁) ≤ 2 := by
    calc norm2 (sub2 u₂ u₁) ≤ norm2 u₂ + norm2 u₁ := norm2_sub_le _ _
      _ = 2 := by rw [hu₂, hu₁]; norm_num
  have h3_est : ∀ (σ : ℝ), |σ| = 1 →
      |f (add2 (smul2 c₃ u₃) (smul2 (σ * s₃) (rot90 u₃))) - f u₃| ≤ 4 * s₃ := by
    intro σ hσ
    set pt := add2 (smul2 c₃ u₃) (smul2 (σ * s₃) (rot90 u₃))
    have hdiff_f : f pt - f u₃ = dot2 (rot90 (sub2 u₂ u₁)) (sub2 pt u₃) := by
      unfold f cross2 dot2 rot90 sub2; ring
    have hpt_sub : sub2 pt u₃ = add2 (smul2 (c₃ - 1) u₃) (smul2 (σ * s₃) (rot90 u₃)) := by
      ext <;> simp [pt, add2, sub2, smul2] <;> ring
    have hnorm_pt : norm2 (sub2 pt u₃) ≤ 2 * s₃ := by
      rw [hpt_sub]
      calc norm2 _ ≤ norm2 (smul2 (c₃ - 1) u₃) + norm2 (smul2 (σ * s₃) (rot90 u₃)) :=
            norm2_add_le _ _
        _ = |c₃ - 1| + |σ * s₃| := by
            rw [norm2_smul, norm2_smul, hu₃, norm2_rot90, hu₃, mul_one, mul_one]
        _ = (1 - c₃) + s₃ := by
            rw [abs_of_neg (by linarith), abs_mul, hσ, one_mul, abs_of_pos hs₃]; ring
        _ ≤ s₃ ^ 2 + s₃ := by linarith
        _ ≤ 2 * s₃ := by
            have hs3_le1 : s₃ ≤ 1 := by
              by_contra hgt; push Not at hgt
              have : 1 < s₃ ^ 2 := by rw [sq]; exact one_lt_mul_of_lt_of_le hgt (le_of_lt hgt)
              linarith [sq_nonneg c₃]
            have : s₃ ^ 2 ≤ s₃ := by rw [sq]; exact mul_le_of_le_one_right (le_of_lt hs₃) hs3_le1
            linarith
    rw [hdiff_f]
    calc |dot2 (rot90 (sub2 u₂ u₁)) (sub2 pt u₃)|
        ≤ norm2 (rot90 (sub2 u₂ u₁)) * norm2 (sub2 pt u₃) := abs_dot2_le _ _
      _ = norm2 (sub2 u₂ u₁) * norm2 (sub2 pt u₃) := by rw [norm2_rot90]
      _ ≤ 2 * (2 * s₃) := mul_le_mul hnorm_diff hnorm_pt (norm2_nonneg _) (by norm_num)
      _ = 4 * s₃ := by ring
  have hvL3_eq : vL₃ = add2 (smul2 c₃ u₃) (smul2 (1 * s₃) (rot90 u₃)) := by
    ext <;> simp [vL₃, add2, smul2]
  have hvR3_eq : vR₃ = add2 (smul2 c₃ u₃) (smul2 ((-1) * s₃) (rot90 u₃)) := by
    ext <;> simp [vR₃, add2, sub2, smul2] <;> ring
  have hL3 := h3_est 1 (by norm_num); rw [← hvL3_eq] at hL3
  have hR3 := h3_est (-1) (by norm_num); rw [← hvR3_eq] at hR3
  have hcr1_abs : |(c₁ - 1) * cross2 u₂ u₁| ≤ s₁ ^ 2 := by
    rw [abs_mul, abs_of_neg (by linarith)]
    calc -(c₁ - 1) * |cross2 u₂ u₁| = (1 - c₁) * |cross2 u₂ u₁| := by ring
      _ ≤ s₁ ^ 2 * 1 := mul_le_mul hc1_le hcr_abs (abs_nonneg _) (sq_nonneg _)
      _ = s₁ ^ 2 := mul_one _
  have hcr2_abs : |(c₂ - 1) * cross2 u₂ u₁| ≤ s₂ ^ 2 := by
    rw [abs_mul, abs_of_neg (by linarith)]
    calc -(c₂ - 1) * |cross2 u₂ u₁| = (1 - c₂) * |cross2 u₂ u₁| := by ring
      _ ≤ s₂ ^ 2 * 1 := mul_le_mul hc2_le hcr_abs (abs_nonneg _) (sq_nonneg _)
      _ = s₂ ^ 2 := mul_one _
  have hcr1_hi : (c₁ - 1) * cross2 u₂ u₁ ≤ s₁ ^ 2 := (abs_le.mp hcr1_abs).2
  have hcr1_lo : -(s₁ ^ 2) ≤ (c₁ - 1) * cross2 u₂ u₁ := (abs_le.mp hcr1_abs).1
  have hcr2_hi : (c₂ - 1) * cross2 u₂ u₁ ≤ s₂ ^ 2 := (abs_le.mp hcr2_abs).2
  have hcr2_lo : -(s₂ ^ 2) ≤ (c₂ - 1) * cross2 u₂ u₁ := (abs_le.mp hcr2_abs).1
  have hs1_sq : s₁ ^ 2 < s₁ * (1 - dot2 u₁ u₂) := by
    have := mul_lt_mul_of_pos_left hb₁ hs₁; linarith
  have hs2_sq : s₂ ^ 2 < s₂ * (1 - dot2 u₁ u₂) := by
    have := mul_lt_mul_of_pos_left hb₂ hs₂; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_vL1]; linarith
  · rw [hf_vR2]; linarith
  · rw [hf_vR1]; linarith
  · rw [hf_vL2]; linarith
  · have := (abs_le.mp hL3).1; change 0 < f vL₃; linarith [hb₃]
  · have := (abs_le.mp hR3).1; change 0 < f vR₃; linarith [hb₃]

lemma unit_rot_ne_of_small {u₁ u₂ : P} {c₁ s₁ c₂ s₂ : ℝ}
    (hu₁ : norm2 u₁ = 1) (hu₂ : norm2 u₂ = 1)
    (hc₁ : 0 < c₁) (hs₁ : 0 < s₁) (hcs₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (hc₂ : 0 < c₂) (hs₂ : 0 < s₂) (hcs₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hsmall : 2 * s₁ + 2 * s₂ < 1 - dot2 u₁ u₂) :
    add2 (smul2 c₁ u₁) (smul2 s₁ (rot90 u₁)) ≠ sub2 (smul2 c₂ u₂) (smul2 s₂ (rot90 u₂)) := by
  intro heq
  have hq1 : u₁.1 * u₁.1 + u₁.2 * u₁.2 = 1 := by
    have := norm2_sq u₁; rw [hu₁] at this; unfold dot2 at this; linarith
  have hq2 : u₂.1 * u₂.1 + u₂.2 * u₂.2 = 1 := by
    have := norm2_sq u₂; rw [hu₂] at this; unfold dot2 at this; linarith
  have hnorm_u : dist2 u₁ u₂ ^ 2 = 2 * (1 - dot2 u₁ u₂) := by
    unfold dist2; rw [norm2_sq]; unfold dot2 sub2; linarith [hq1, hq2]
  have hle2 : dist2 u₁ u₂ ≤ 2 := by
    unfold dist2; calc norm2 (sub2 u₁ u₂) ≤ norm2 u₁ + norm2 u₂ := norm2_sub_le _ _
      _ = 2 := by rw [hu₁, hu₂]; norm_num
  have hd_le : 1 - dot2 u₁ u₂ ≤ dist2 u₁ u₂ := by
    have hnn := dist2_nonneg u₁ u₂
    nlinarith [hnorm_u, hle2]
  have hc1_le : 1 - c₁ ≤ s₁ ^ 2 := by nlinarith [hcs₁, hc₁]
  have hc2_le : 1 - c₂ ≤ s₂ ^ 2 := by nlinarith [hcs₂, hc₂]
  have hc1_lt : c₁ < 1 := by nlinarith [hcs₁, hc₁, hs₁]
  have hc2_lt : c₂ < 1 := by nlinarith [hcs₂, hc₂, hs₂]
  have h1' : dist2 (add2 (smul2 c₁ u₁) (smul2 s₁ (rot90 u₁))) u₁ ≤ 2 * s₁ := by
    unfold dist2
    have hsub : sub2 (add2 (smul2 c₁ u₁) (smul2 s₁ (rot90 u₁))) u₁ =
        add2 (smul2 (c₁ - 1) u₁) (smul2 s₁ (rot90 u₁)) := by ext <;> simp [add2, sub2, smul2] <;> ring
    rw [hsub]
    calc norm2 _ ≤ norm2 (smul2 (c₁ - 1) u₁) + norm2 (smul2 s₁ (rot90 u₁)) := norm2_add_le _ _
      _ = |c₁ - 1| + |s₁| := by rw [norm2_smul, norm2_smul, hu₁, norm2_rot90, hu₁, mul_one, mul_one]
      _ = (1 - c₁) + s₁ := by rw [abs_of_neg (by linarith), abs_of_pos hs₁]; ring
      _ ≤ s₁ ^ 2 + s₁ := by linarith
      _ ≤ 2 * s₁ := by nlinarith [hcs₁, hc₁, hs₁]
  have h2' : dist2 (sub2 (smul2 c₂ u₂) (smul2 s₂ (rot90 u₂))) u₂ ≤ 2 * s₂ := by
    unfold dist2
    have hsub : sub2 (sub2 (smul2 c₂ u₂) (smul2 s₂ (rot90 u₂))) u₂ =
        add2 (smul2 (c₂ - 1) u₂) (smul2 (-s₂) (rot90 u₂)) := by ext <;> simp [add2, sub2, smul2] <;> ring
    rw [hsub]
    calc norm2 _ ≤ norm2 (smul2 (c₂ - 1) u₂) + norm2 (smul2 (-s₂) (rot90 u₂)) := norm2_add_le _ _
      _ = |c₂ - 1| + |-s₂| := by rw [norm2_smul, norm2_smul, hu₂, norm2_rot90, hu₂, mul_one, mul_one]
      _ = (1 - c₂) + s₂ := by rw [abs_of_neg (by linarith), abs_neg, abs_of_pos hs₂]; ring
      _ ≤ s₂ ^ 2 + s₂ := by linarith
      _ ≤ 2 * s₂ := by nlinarith [hcs₂, hc₂, hs₂]
  have htri := dist2_triangle u₁ (add2 (smul2 c₁ u₁) (smul2 s₁ (rot90 u₁))) u₂
  have h2'' : dist2 (add2 (smul2 c₁ u₁) (smul2 s₁ (rot90 u₁))) u₂ ≤ 2 * s₂ := heq ▸ h2'
  rw [dist2_comm u₁ (add2 (smul2 c₁ u₁) (smul2 s₁ (rot90 u₁)))] at htri
  linarith

lemma norm2_seg_unit_lt_one {v₁ v₂ : P} (h₁ : norm2 v₁ = 1) (h₂ : norm2 v₂ = 1)
    (hne : v₁ ≠ v₂) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    norm2 (seg v₁ v₂ t) < 1 := by
  have hq1 : v₁.1 * v₁.1 + v₁.2 * v₁.2 = 1 := by
    have := norm2_sq v₁; rw [h₁] at this; unfold dot2 at this; linarith
  have hq2 : v₂.1 * v₂.1 + v₂.2 * v₂.2 = 1 := by
    have := norm2_sq v₂; rw [h₂] at this; unfold dot2 at this; linarith
  have hdiff_pos : 0 < dot2 (sub2 v₁ v₂) (sub2 v₁ v₂) := by
    rw [← norm2_sq]; exact sq_pos_of_pos ((dist2_pos_iff v₁ v₂).mpr hne)
  have hdot_lt : dot2 v₁ v₂ < 1 := by
    unfold dot2 sub2 at hdiff_pos; unfold dot2; linarith [hq1, hq2]
  have hsq : dot2 (seg v₁ v₂ t) (seg v₁ v₂ t) =
      1 - 2 * t * (1 - t) * (1 - dot2 v₁ v₂) := by
    unfold seg add2 smul2 dot2; linear_combination (1 - t) ^ 2 * hq1 + t ^ 2 * hq2
  have hlt1 : dot2 (seg v₁ v₂ t) (seg v₁ v₂ t) < 1 := by
    rw [hsq]; nlinarith [mul_pos ht0 (sub_pos.mpr ht1)]
  have hnn := norm2_nonneg (seg v₁ v₂ t)
  nlinarith [norm2_sq (seg v₁ v₂ t)]

lemma seg_disj_of_cross2_sep {u₁ u₂ a b c d : P}
    (ha : cross2 (sub2 u₂ u₁) (sub2 a u₁) < 0)
    (hb : cross2 (sub2 u₂ u₁) (sub2 b u₁) < 0)
    (hc : 0 < cross2 (sub2 u₂ u₁) (sub2 c u₁))
    (hd : 0 < cross2 (sub2 u₂ u₁) (sub2 d u₁)) :
    Disjoint (seg a b '' Set.Icc 0 1) (seg c d '' Set.Icc 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
  have hlin : ∀ x y (τ : ℝ),
      cross2 (sub2 u₂ u₁) (sub2 (seg x y τ) u₁) =
        (1 - τ) * cross2 (sub2 u₂ u₁) (sub2 x u₁) + τ * cross2 (sub2 u₂ u₁) (sub2 y u₁) := by
    intro x y τ; unfold cross2 sub2 seg add2 smul2; ring
  have hneg : cross2 (sub2 u₂ u₁) (sub2 (seg a b s) u₁) < 0 := by
    rw [hlin]; rcases eq_or_lt_of_le hs.1 with rfl | hs0 <;> nlinarith [hs.2, ha, hb]
  have hpos : 0 < cross2 (sub2 u₂ u₁) (sub2 (seg c d t) u₁) := by
    rw [hlin]; rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.2, hc, hd]
  rw [heq] at hpos; linarith

/-! ### Part 10: Main Proof of `OMA.solution` -/

/-- Oriented arc of a planar drawing `G` from `pos x` to `pos y`. -/
noncomputable def orientedArc {n : ℕ} {G : SimpleGraph (Fin n)}
    (arc : Edge G → ℝ → P) (x y : Fin n) (hxy : G.Adj x y) : ℝ → P :=
  if h : x < y then arc ⟨(x, y), h, hxy⟩
  else revArc (arc ⟨(y, x), lt_of_le_of_ne (not_lt.mp h) (hxy.ne.symm), hxy.symm⟩)

lemma orientedArc_props {n : ℕ} {G : SimpleGraph (Fin n)}
    {pos : Fin n → P} {arc : Edge G → ℝ → P}
    (harc : ∀ e, ContinuousOn (arc e) (Set.Icc 0 1) ∧ Set.InjOn (arc e) (Set.Icc 0 1) ∧
      arc e 0 = pos e.val.1 ∧ arc e 1 = pos e.val.2)
    {x y : Fin n} (hxy : G.Adj x y) :
    ContinuousOn (orientedArc arc x y hxy) (Set.Icc 0 1) ∧
    Set.InjOn (orientedArc arc x y hxy) (Set.Icc 0 1) ∧
    orientedArc arc x y hxy 0 = pos x ∧
    orientedArc arc x y hxy 1 = pos y := by
  unfold orientedArc
  split_ifs with h
  · exact harc ⟨(x, y), h, hxy⟩
  · let e : Edge G := ⟨(y, x), lt_of_le_of_ne (not_lt.mp h) (hxy.ne.symm), hxy.symm⟩
    exact ⟨revArc_continuousOn (harc e).1, revArc_injOn (harc e).2.1,
           by rw [revArc_zero]; exact (harc e).2.2.2,
           by rw [revArc_one]; exact (harc e).2.2.1⟩

lemma orientedArc_image_Ioo {n : ℕ} {G : SimpleGraph (Fin n)}
    (arc : Edge G → ℝ → P) {x y : Fin n} (hxy : G.Adj x y) :
    ∃ e : Edge G, (e.val = (x, y) ∨ e.val = (y, x)) ∧
      orientedArc arc x y hxy '' Set.Ioo 0 1 = arc e '' Set.Ioo 0 1 := by
  unfold orientedArc
  split_ifs with h
  · exact ⟨⟨(x, y), h, hxy⟩, Or.inl rfl, rfl⟩
  · exact ⟨⟨(y, x), lt_of_le_of_ne (not_lt.mp h) (hxy.ne.symm), hxy.symm⟩, Or.inr rfl,
           revArc_image_Ioo _⟩

/-- Helper: build a 3-piece arc `revArc γL_x ++ chord ++ γR_y` and verify all its properties. -/
lemma three_piece_arc_props {p q₁ q₂ : P} {r₁ : ℝ} {γL γR : ℝ → P}
    (hL_cont : ContinuousOn γL (Set.Icc 0 1)) (hL_inj : Set.InjOn γL (Set.Icc 0 1))
    (hL1 : γL 1 = q₁)
    (hR_cont : ContinuousOn γR (Set.Icc 0 1)) (hR_inj : Set.InjOn γR (Set.Icc 0 1))
    (hR1 : γR 1 = q₂)
    (hch_ne : γL 0 ≠ γR 0)
    (hL_rad : ∀ t ∈ Set.Ioc (0 : ℝ) 1, r₁ < dist2 p (γL t))
    (hR_rad : ∀ t ∈ Set.Ioc (0 : ℝ) 1, r₁ < dist2 p (γR t))
    (hch_rad : ∀ t ∈ Set.Ioo (0 : ℝ) 1, dist2 p (seg (γL 0) (γR 0) t) < r₁)
    (hqL_rad : dist2 p (γL 0) = r₁) (hqR_rad : dist2 p (γR 0) = r₁)
    (hLR_disj : Disjoint (γL '' Set.Ioc 0 1) (γR '' Set.Ioc 0 1)) :
    let arc3 := concat2 (revArc γL) (concat2 (seg (γL 0) (γR 0)) γR)
    ContinuousOn arc3 (Set.Icc 0 1) ∧
    Set.InjOn arc3 (Set.Icc 0 1) ∧
    arc3 0 = q₁ ∧ arc3 1 = q₂ ∧
    arc3 '' Set.Ioo 0 1 ⊆
      (γL '' Set.Ico 0 1) ∪ (seg (γL 0) (γR 0) '' Set.Ioo 0 1) ∪ (γR '' Set.Ico 0 1) := by
  intro arc3
  let ch := seg (γL 0) (γR 0)
  let tail := concat2 ch γR
  have hch_cont : ContinuousOn ch (Set.Icc 0 1) := (continuous_seg _ _).continuousOn
  have hch_inj : Set.InjOn ch (Set.Icc 0 1) := (seg_injective hch_ne).injOn
  have htail_cont : ContinuousOn tail (Set.Icc 0 1) :=
    concat2_continuousOn hch_cont hR_cont (seg_one _ _)
  have htail_disj : Disjoint (ch '' Set.Ico 0 1) (γR '' Set.Ioc 0 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
    have hgt := hR_rad t ht
    rw [heq] at hgt; dsimp only [ch] at hgt
    rcases eq_or_lt_of_le hs.1 with rfl | hspos
    · rw [seg_zero, hqL_rad] at hgt; linarith
    · have := hch_rad s ⟨hspos, hs.2⟩; linarith
  have htail_inj : Set.InjOn tail (Set.Icc 0 1) :=
    concat2_injOn hch_inj hR_inj (seg_one _ _) htail_disj
  have hmain_disj : Disjoint (revArc γL '' Set.Ico 0 1) (tail '' Set.Ioc 0 1) := by
    rw [revArc_image_Ico, Set.disjoint_left]
    intro z hzL hzT
    have hgt : r₁ < dist2 p z := by
      obtain ⟨s, hs, rfl⟩ := hzL; exact hL_rad s hs
    have hzT' := concat2_image_Ioc hzT
    rcases hzT' with ⟨t, ht, rfl⟩ | hzR
    · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · have := hch_rad t ⟨ht.1, ht1⟩; linarith
      · dsimp only [ch] at hgt; rw [seg_one, hqR_rad] at hgt; linarith
    · exact Set.disjoint_left.mp hLR_disj hzL hzR
  refine ⟨concat2_continuousOn (revArc_continuousOn hL_cont) htail_cont
            (by rw [revArc_one, concat2_zero, seg_zero]),
          concat2_injOn (revArc_injOn hL_inj) htail_inj
            (by rw [revArc_one, concat2_zero, seg_zero]) hmain_disj,
          by dsimp only [arc3]; rw [concat2_zero, revArc_zero, hL1],
          by dsimp only [arc3]; rw [concat2_one, concat2_one, hR1], ?_⟩
  intro z hz
  have h1 := concat2_image_Ioo (by rw [revArc_one, concat2_zero, seg_zero]) hz
  rcases h1 with (hzL | hzqL) | hzT
  · rw [revArc_image_Ioo] at hzL
    obtain ⟨t, ht, rfl⟩ := hzL
    exact Or.inl (Or.inl ⟨t, ⟨le_of_lt ht.1, ht.2⟩, rfl⟩)
  · rw [Set.mem_singleton_iff, revArc_one] at hzqL
    exact Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_lt_one⟩, hzqL.symm⟩)
  · have h2 := concat2_image_Ioo (seg_one (γL 0) (γR 0)) hzT
    rcases h2 with (hzch | hzqR) | hzR
    · exact Or.inl (Or.inr hzch)
    · rw [Set.mem_singleton_iff, seg_one] at hzqR
      exact Or.inr ⟨0, ⟨le_rfl, zero_lt_one⟩, hzqR.symm⟩
    · obtain ⟨t, ht, rfl⟩ := hzR
      exact Or.inr ⟨t, ⟨le_of_lt ht.1, ht.2⟩, rfl⟩

/-- Case `|N| = 3` when the three exit directions `(u₁, u₂, u₃)` are oriented counter-clockwise. -/
lemma case_three_ccw {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {v a b c : Fin n}
    (pos : Fin n → P) (hpos_inj : Function.Injective pos)
    (arc : Edge G → ℝ → P)
    (harc_prop : ∀ e, ContinuousOn (arc e) (Set.Icc 0 1) ∧ Set.InjOn (arc e) (Set.Icc 0 1) ∧
      arc e 0 = pos e.val.1 ∧ arc e 1 = pos e.val.2)
    (harc_v : ∀ e w, pos w ∉ arc e '' Set.Ioo 0 1)
    (harc_disj : ∀ e f, e ≠ f → Disjoint (arc e '' Set.Ioo 0 1) (arc f '' Set.Ioo 0 1))
    (hN_eq : U.filter (G.Adj v) = {a, b, c})
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (r₁ r₂ tₐ t_b t_c : ℝ) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (htₐ0 : 0 < tₐ) (htₐ1 : tₐ < 1) (ht_b0 : 0 < t_b) (ht_b1 : t_b < 1)
    (ht_c0 : 0 < t_c) (ht_c1 : t_c < 1)
    (hD_far : let D_base : Set P :=
                (⋃ e ∈ (Finset.univ.filter (fun e : Edge G => e.val.1 ≠ v ∧ e.val.2 ≠ v)),
                  arc e '' Set.Icc 0 1) ∪
                (⋃ w ∈ Finset.univ.erase v, {pos w})
              ∀ z ∈ D_base, r₂ < dist2 (pos v) z)
    (heq_a : dist2 (pos v) (orientedArc arc v a hva tₐ) = r₂)
    (hgt_a : ∀ t ∈ Set.Ioc tₐ 1, r₂ < dist2 (pos v) (orientedArc arc v a hva t))
    (heq_b : dist2 (pos v) (orientedArc arc v b hvb t_b) = r₂)
    (hgt_b : ∀ t ∈ Set.Ioc t_b 1, r₂ < dist2 (pos v) (orientedArc arc v b hvb t))
    (heq_c : dist2 (pos v) (orientedArc arc v c hvc t_c) = r₂)
    (hgt_c : ∀ t ∈ Set.Ioc t_c 1, r₂ < dist2 (pos v) (orientedArc arc v c hvc t))
    (hccw : let u₁ := smul2 (1 / r₂) (sub2 (orientedArc arc v a hva tₐ) (pos v))
            let u₂ := smul2 (1 / r₂) (sub2 (orientedArc arc v b hvb t_b) (pos v))
            let u₃ := smul2 (1 / r₂) (sub2 (orientedArc arc v c hvc t_c) (pos v))
            0 < cross2 (sub2 u₂ u₁) (sub2 u₃ u₁)) :
    Planar (mkFilledGraph G U v) := by
  let F := mkFilledGraph G U v
  let p := pos v
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  let γₐ := orientedArc arc v a hva
  let γ_b := orientedArc arc v b hvb
  let γ_c := orientedArc arc v c hvc
  have hγₐ := orientedArc_props harc_prop hva
  have hγ_b := orientedArc_props harc_prop hvb
  have hγ_c := orientedArc_props harc_prop hvc
  let u₁ := smul2 (1 / r₂) (sub2 (γₐ tₐ) p)
  let u₂ := smul2 (1 / r₂) (sub2 (γ_b t_b) p)
  let u₃ := smul2 (1 / r₂) (sub2 (γ_c t_c) p)
  have hu₁ : norm2 u₁ = 1 := by
    rw [norm2_smul, abs_of_pos (div_pos one_pos hr₂)]
    have : norm2 (sub2 (γₐ tₐ) p) = r₂ := by rw [← dist2, dist2_comm, heq_a]
    rw [this]; field_simp
  have hu₂ : norm2 u₂ = 1 := by
    rw [norm2_smul, abs_of_pos (div_pos one_pos hr₂)]
    have : norm2 (sub2 (γ_b t_b) p) = r₂ := by rw [← dist2, dist2_comm, heq_b]
    rw [this]; field_simp
  have hu₃ : norm2 u₃ = 1 := by
    rw [norm2_smul, abs_of_pos (div_pos one_pos hr₂)]
    have : norm2 (sub2 (γ_c t_c) p) = r₂ := by rw [← dist2, dist2_comm, heq_c]
    rw [this]; field_simp
  -- Compact base set D_base: all G-edges not incident to v and all pos w for w ≠ v
  let E_keep : Finset (Edge G) := Finset.univ.filter (fun e : Edge G => e.val.1 ≠ v ∧ e.val.2 ≠ v)
  let D_base : Set P :=
    (⋃ e ∈ E_keep, arc e '' Set.Icc 0 1) ∪ (⋃ w ∈ Finset.univ.erase v, {pos w})
  have hD_comp : IsCompact D_base := by
    refine IsCompact.union ?_ ?_
    · exact E_keep.finite_toSet.isCompact_biUnion (fun e _ =>
        isCompact_Icc.image_of_continuousOn (harc_prop e).1)
    · exact (Finset.univ.erase v).finite_toSet.isCompact_biUnion (fun w _ => isCompact_singleton)
  -- Helper: open interiors of γ_x (x ∈ {a, b, c}) are disjoint from D_base and from each other
  have hopen_disj_D : ∀ {x : Fin n} (hvx : G.Adj v x),
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, orientedArc arc v x hvx t ∉ D_base := by
    intro x hvx t ht hmem
    obtain ⟨e₀, he₀_ends, he₀_img⟩ := orientedArc_image_Ioo arc hvx
    have hpt : orientedArc arc v x hvx t ∈ arc e₀ '' Set.Ioo 0 1 := by
      rw [← he₀_img]; exact ⟨t, ht, rfl⟩
    rcases hmem with hE | hW
    · simp only [Set.mem_iUnion] at hE
      obtain ⟨e, heK, s, hs, heq⟩ := hE
      have heK' := (Finset.mem_filter.mp heK).2
      have hne_e : e ≠ e₀ := by
        intro heq_e; subst heq_e
        rcases he₀_ends with h | h
        · exact heK'.1 (congrArg Prod.fst h)
        · exact heK'.2 (congrArg Prod.snd h)
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · rw [(harc_prop e).2.2.1] at heq
        exact harc_v e₀ e.val.1 (heq ▸ hpt)
      · rcases lt_or_eq_of_le hs.2 with hs1 | rfl
        · exact Set.disjoint_left.mp (harc_disj e e₀ hne_e) ⟨s, ⟨hs0, hs1⟩, heq⟩ hpt
        · rw [(harc_prop e).2.2.2] at heq
          exact harc_v e₀ e.val.2 (heq ▸ hpt)
    · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hW
      obtain ⟨w, _, heq⟩ := hW
      exact harc_v e₀ w (heq ▸ hpt)
  have hopen_disj_pair : ∀ {x y : Fin n} (hvx : G.Adj v x) (hvy : G.Adj v y), x ≠ y →
      Disjoint (orientedArc arc v x hvx '' Set.Ioo 0 1) (orientedArc arc v y hvy '' Set.Ioo 0 1) := by
    intro x y hvx hvy hxy
    obtain ⟨ex, hex, hix⟩ := orientedArc_image_Ioo arc hvx
    obtain ⟨ey, hey, hiy⟩ := orientedArc_image_Ioo arc hvy
    rw [hix, hiy]
    apply harc_disj ex ey
    intro heq; subst heq
    rcases hex with hx | hx <;> rcases hey with hy | hy
    · exact hxy (congrArg Prod.snd (hx.symm.trans hy))
    · have : v = y := congrArg Prod.fst (hx.symm.trans hy); exact hvy.ne this
    · have : x = v := congrArg Prod.fst (hx.symm.trans hy); exact hvx.ne this.symm
    · exact hxy (congrArg Prod.fst (hx.symm.trans hy))
  -- Distinct exit directions u₁, u₂, u₃
  have hu_ne : ∀ {x y : Fin n} (hvx : G.Adj v x) (hvy : G.Adj v y) {tx ty : ℝ},
      x ≠ y → tx ∈ Set.Ioo (0 : ℝ) 1 → ty ∈ Set.Ioo (0 : ℝ) 1 →
      smul2 (1 / r₂) (sub2 (orientedArc arc v x hvx tx) p) ≠
        smul2 (1 / r₂) (sub2 (orientedArc arc v y hvy ty) p) := by
    intro x y hvx hvy tx ty hxy htx hty heq
    have hpt : orientedArc arc v x hvx tx = orientedArc arc v y hvy ty := by
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      simp only [smul2, sub2] at h1 h2
      have hne0 : (1 / r₂ : ℝ) ≠ 0 := div_ne_zero one_ne_zero (ne_of_gt hr₂)
      have hx := mul_left_cancel₀ hne0 h1
      have hy := mul_left_cancel₀ hne0 h2
      exact Prod.ext (by linarith) (by linarith)
    exact Set.disjoint_left.mp (hopen_disj_pair hvx hvy hxy)
      ⟨tx, htx, rfl⟩ ⟨ty, hty, hpt.symm⟩
  have hu12 : u₁ ≠ u₂ := hu_ne hva hvb hab ⟨htₐ0, htₐ1⟩ ⟨ht_b0, ht_b1⟩
  have hu23 : u₂ ≠ u₃ := hu_ne hvb hvc hbc ⟨ht_b0, ht_b1⟩ ⟨ht_c0, ht_c1⟩
  have hu31 : u₃ ≠ u₁ := hu_ne hvc hva hca ⟨ht_c0, ht_c1⟩ ⟨htₐ0, htₐ1⟩
  -- Angle tolerance σ_max > 0
  let d12 := 1 - dot2 u₁ u₂
  let d23 := 1 - dot2 u₂ u₃
  let d31 := 1 - dot2 u₃ u₁
  have hd_pos : ∀ {x y : P}, norm2 x = 1 → norm2 y = 1 → x ≠ y → 0 < 1 - dot2 x y := by
    intro x y hx hy hne
    have hq1 : x.1 * x.1 + x.2 * x.2 = 1 := by
      have := norm2_sq x; rw [hx] at this; unfold dot2 at this; linarith
    have hq2 : y.1 * y.1 + y.2 * y.2 = 1 := by
      have := norm2_sq y; rw [hy] at this; unfold dot2 at this; linarith
    have hpos : 0 < dot2 (sub2 x y) (sub2 x y) := by
      rw [← norm2_sq]; exact sq_pos_of_pos ((dist2_pos_iff x y).mpr hne)
    unfold dot2 sub2 at hpos; unfold dot2; linarith
  have hd12 : 0 < d12 := hd_pos hu₁ hu₂ hu12
  have hd23 : 0 < d23 := hd_pos hu₂ hu₃ hu23
  have hd31 : 0 < d31 := hd_pos hu₃ hu₁ hu31
  let Δ := cross2 (sub2 u₂ u₁) (sub2 u₃ u₁)
  let σ_max : ℝ := (1 / 4) * min (min d12 d23) (min d31 Δ)
  have hσ_max : 0 < σ_max := mul_pos (by norm_num) (lt_min (lt_min hd12 hd23) (lt_min hd31 hccw))
  -- Compact truncated stars S_a, S_b, S_c
  let stub_a : ℝ → P := seg (add2 p (smul2 r₁ u₁)) (γₐ tₐ)
  let stub_b : ℝ → P := seg (add2 p (smul2 r₁ u₂)) (γ_b t_b)
  let stub_c : ℝ → P := seg (add2 p (smul2 r₁ u₃)) (γ_c t_c)
  let S_a : Set P := (stub_a '' Set.Icc 0 1) ∪ (γₐ '' Set.Icc tₐ 1)
  let S_b : Set P := (stub_b '' Set.Icc 0 1) ∪ (γ_b '' Set.Icc t_b 1)
  let S_c : Set P := (stub_c '' Set.Icc 0 1) ∪ (γ_c '' Set.Icc t_c 1)
  have hS_comp : ∀ {γ : ℝ → P} {t₀ : ℝ} {u : P},
      ContinuousOn γ (Set.Icc 0 1) → 0 < t₀ → t₀ < 1 →
      IsCompact ((seg (add2 p (smul2 r₁ u)) (γ t₀) '' Set.Icc 0 1) ∪ (γ '' Set.Icc t₀ 1)) := by
    intro γ t₀ u hcont ht0 ht1
    exact (isCompact_Icc.image_of_continuousOn (continuous_seg _ _).continuousOn).union
      (isCompact_Icc.image_of_continuousOn (hcont.mono (fun t ht => ⟨by linarith [ht.1], ht.2⟩)))
  have hSa_comp : IsCompact S_a := hS_comp hγₐ.1 htₐ0 htₐ1
  have hSb_comp : IsCompact S_b := hS_comp hγ_b.1 ht_b0 ht_b1
  have hSc_comp : IsCompact S_c := hS_comp hγ_c.1 ht_c0 ht_c1
  -- Stub points have dist2 p z ≤ r₂ (so disjoint from D_base) and lie on ray u_x
  have hstub_ray : ∀ {q₂ : P} (hq₂ : dist2 p q₂ = r₂) (t : ℝ),
      let u := smul2 (1 / r₂) (sub2 q₂ p)
      seg (add2 p (smul2 r₁ u)) q₂ t = add2 p (smul2 ((1 - t) * r₁ + t * r₂) u) := by
    intro q₂ _ t u
    have hq2_eq : add2 p (smul2 r₂ u) = q₂ := by
      ext <;> simp [u, add2, smul2, sub2] <;> field_simp [ne_of_gt hr₂] <;> ring
    rw [← hq2_eq]; ext <;> simp [seg, add2, smul2] <;> ring
  have hstub_dist : ∀ {q₂ : P} (hq₂ : dist2 p q₂ = r₂) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      let u := smul2 (1 / r₂) (sub2 q₂ p)
      dist2 p (seg (add2 p (smul2 r₁ u)) q₂ t) = (1 - t) * r₁ + t * r₂ := by
    intro q₂ hq₂ t ht u
    have hu_n : norm2 u = 1 := by
      rw [norm2_smul, abs_of_pos (div_pos one_pos hr₂)]
      have : norm2 (sub2 q₂ p) = r₂ := by rw [← dist2, dist2_comm, hq₂]
      rw [this]; field_simp
    rw [hstub_ray hq₂ t, dist2_comm, dist2]
    have : sub2 (add2 p (smul2 ((1 - t) * r₁ + t * r₂) u)) p =
        smul2 ((1 - t) * r₁ + t * r₂) u := by ext <;> simp [add2, sub2, smul2]
    rw [this, norm2_smul, hu_n, mul_one, abs_of_pos (by nlinarith [ht.1, ht.2])]
  -- Pairwise disjointness of truncated stars S_x and S_y for distinct neighbors x ≠ y
  have hS_disj : ∀ {x y : Fin n} (hvx : G.Adj v x) (hvy : G.Adj v y) {tx ty : ℝ},
      x ≠ y → 0 < tx → tx < 1 → 0 < ty → ty < 1 →
      dist2 p (orientedArc arc v x hvx tx) = r₂ →
      (∀ t ∈ Set.Ioc tx 1, r₂ < dist2 p (orientedArc arc v x hvx t)) →
      dist2 p (orientedArc arc v y hvy ty) = r₂ →
      (∀ t ∈ Set.Ioc ty 1, r₂ < dist2 p (orientedArc arc v y hvy t)) →
      Disjoint
        ((seg (add2 p (smul2 r₁ (smul2 (1 / r₂) (sub2 (orientedArc arc v x hvx tx) p))))
              (orientedArc arc v x hvx tx) '' Set.Icc 0 1) ∪
          (orientedArc arc v x hvx '' Set.Icc tx 1))
        ((seg (add2 p (smul2 r₁ (smul2 (1 / r₂) (sub2 (orientedArc arc v y hvy ty) p))))
              (orientedArc arc v y hvy ty) '' Set.Icc 0 1) ∪
          (orientedArc arc v y hvy '' Set.Icc ty 1)) := by
    intro x y hvx hvy tx ty hxy htx0 htx1 hty0 hty1 heqx hgtx heqy hgty
    set ux := smul2 (1 / r₂) (sub2 (orientedArc arc v x hvx tx) p)
    set uy := smul2 (1 / r₂) (sub2 (orientedArc arc v y hvy ty) p)
    have hux_n : norm2 ux = 1 := by
      rw [norm2_smul, abs_of_pos (div_pos one_pos hr₂)]
      have : norm2 (sub2 (orientedArc arc v x hvx tx) p) = r₂ := by rw [← dist2, dist2_comm, heqx]
      rw [this]; field_simp
    have huy_n : norm2 uy = 1 := by
      rw [norm2_smul, abs_of_pos (div_pos one_pos hr₂)]
      have : norm2 (sub2 (orientedArc arc v y hvy ty) p) = r₂ := by rw [← dist2, dist2_comm, heqy]
      rw [this]; field_simp
    have huxy : ux ≠ uy := hu_ne hvx hvy hxy ⟨htx0, htx1⟩ ⟨hty0, hty1⟩
    rw [Set.disjoint_left]
    rintro z (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) (⟨t, ht, heq⟩ | ⟨t, ht, heq⟩)
    · -- stub_x vs stub_y
      have h1 := hstub_dist heqx hs
      have h2 := hstub_dist heqy ht
      dsimp only at h1 h2
      rw [heq] at h2
      have hrad_eq : (1 - s) * r₁ + s * r₂ = (1 - t) * r₁ + t * r₂ := by linarith
      have hrad_pos : 0 < (1 - s) * r₁ + s * r₂ := convex_pos hr₁ hr₂ hs.1 hs.2
      have hray1 := hstub_ray heqx s; have hray2 := hstub_ray heqy t
      dsimp only at hray1 hray2
      rw [hray1, hray2, hrad_eq] at heq
      change add2 p (smul2 ((1 - t) * r₁ + t * r₂) uy) = add2 p (smul2 ((1 - t) * r₁ + t * r₂) ux) at heq
      have hsub : smul2 ((1 - t) * r₁ + t * r₂) uy = smul2 ((1 - t) * r₁ + t * r₂) ux := by
        ext
        · have h1 := congrArg Prod.fst heq; dsimp only [add2, smul2] at h1 ⊢; linarith
        · have h2 := congrArg Prod.snd heq; dsimp only [add2, smul2] at h2 ⊢; linarith
      apply huxy
      have hpos' : (1 - t) * r₁ + t * r₂ ≠ 0 := by linarith
      ext
      · exact (mul_left_cancel₀ hpos' (congrArg Prod.fst hsub)).symm
      · exact (mul_left_cancel₀ hpos' (congrArg Prod.snd hsub)).symm
    · -- stub_x vs γ_y [ty, 1]
      have h1 := hstub_dist heqx hs; dsimp only at h1
      rcases eq_or_lt_of_le ht.1 with rfl | htgt
      · rw [← heq, heqy] at h1
        have hs1 : s = 1 := by
          have hz : (1 - s) * (r₂ - r₁) = 0 := by linarith
          have := (mul_eq_zero.mp hz).resolve_right (ne_of_gt (sub_pos.mpr hr₁₂)); linarith
        subst hs1; rw [seg_one] at heq
        exact Set.disjoint_left.mp (hopen_disj_pair hvx hvy hxy)
          ⟨tx, ⟨htx0, htx1⟩, rfl⟩ ⟨ty, ⟨hty0, hty1⟩, heq⟩
      · have hgt := hgty t ⟨htgt, ht.2⟩
        rw [heq] at hgt
        linarith [convex_le (le_of_lt hr₁₂) hs.2]
    · -- γ_x [tx, 1] vs stub_y
      have h2 := hstub_dist heqy ht; dsimp only at h2
      rcases eq_or_lt_of_le hs.1 with rfl | hsgt
      · rw [heq, heqx] at h2
        have ht1 : t = 1 := by
          have hz : (1 - t) * (r₂ - r₁) = 0 := by linarith
          have := (mul_eq_zero.mp hz).resolve_right (ne_of_gt (sub_pos.mpr hr₁₂)); linarith
        subst ht1; rw [seg_one] at heq
        exact Set.disjoint_left.mp (hopen_disj_pair hvx hvy hxy)
          ⟨tx, ⟨htx0, htx1⟩, rfl⟩ ⟨ty, ⟨hty0, hty1⟩, heq⟩
      · have hgt := hgtx s ⟨hsgt, hs.2⟩
        rw [← heq] at hgt
        linarith [convex_le (le_of_lt hr₁₂) ht.2]
    · -- γ_x [tx, 1] vs γ_y [ty, 1]
      rcases lt_or_eq_of_le hs.2 with hs1 | rfl
      · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
        · exact Set.disjoint_left.mp (hopen_disj_pair hvx hvy hxy)
            ⟨s, ⟨lt_of_lt_of_le htx0 hs.1, hs1⟩, rfl⟩
            ⟨t, ⟨lt_of_lt_of_le hty0 ht.1, ht1⟩, heq⟩
        · rw [(orientedArc_props harc_prop hvy).2.2.2] at heq
          obtain ⟨ex, _, hix⟩ := orientedArc_image_Ioo arc hvx
          exact harc_v ex y (by rw [← hix]; exact ⟨s, ⟨lt_of_lt_of_le htx0 hs.1, hs1⟩, heq.symm⟩)
      · rw [(orientedArc_props harc_prop hvx).2.2.2] at heq
        rcases lt_or_eq_of_le ht.2 with ht1 | rfl
        · obtain ⟨ey, _, hiy⟩ := orientedArc_image_Ioo arc hvy
          exact harc_v ey x (by rw [← hiy]; exact ⟨t, ⟨lt_of_lt_of_le hty0 ht.1, ht1⟩, heq⟩)
        · rw [(orientedArc_props harc_prop hvy).2.2.2] at heq
          exact hxy (hpos_inj heq.symm)
  have hSab_disj : Disjoint S_a S_b := hS_disj hva hvb hab htₐ0 htₐ1 ht_b0 ht_b1 heq_a hgt_a heq_b hgt_b
  have hSbc_disj : Disjoint S_b S_c := hS_disj hvb hvc hbc ht_b0 ht_b1 ht_c0 ht_c1 heq_b hgt_b heq_c hgt_c
  have hSca_disj : Disjoint S_c S_a := hS_disj hvc hva hca ht_c0 ht_c1 htₐ0 htₐ1 heq_c hgt_c heq_a hgt_a
  -- Stub is disjoint from D_base (since dist2 p z ≤ r₂ < dist2 p d for d ∈ D_base)
  have hstub_disj_D : ∀ {q₂ : P} (hq₂ : dist2 p q₂ = r₂) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      seg (add2 p (smul2 r₁ (smul2 (1 / r₂) (sub2 q₂ p)))) q₂ t ∉ D_base := by
    intro q₂ hq₂ t ht hmem
    have h1 := hstub_dist hq₂ ht; dsimp only at h1
    have h2 := hD_far _ hmem
    linarith [convex_le (le_of_lt hr₁₂) ht.2]
  -- === Sequential thickening 1: star a against K_a := D_base ∪ S_b ∪ S_c ===
  let K_a : Set P := D_base ∪ S_b ∪ S_c
  have hKa_comp : IsCompact K_a := (hD_comp.union hSb_comp).union hSc_comp
  obtain ⟨c₁, s₁, γL₁, γR₁, hc₁, hs₁, hs₁_lt, hcs₁,
          hL₁_cont, hL₁_inj, hR₁_cont, hR₁_inj, hL₁0, hL₁1, hR₁0, hR₁1,
          hLR₁_disj, hLR₁_notK, hLR₁_rad⟩ :=
    thicken_star_arc hr₁ hr₁₂ hσ_max htₐ0 htₐ1 hγₐ.1 hγₐ.2.1 hγₐ.2.2.2 heq_a hgt_a hKa_comp
      (fun t ht hmem => by
        rcases hmem with (hD | hSb) | hSc
        · exact hopen_disj_D hva t ⟨lt_of_lt_of_le htₐ0 ht.1, ht.2⟩ hD
        · exact Set.disjoint_left.mp hSab_disj (Or.inr ⟨t, ⟨ht.1, le_of_lt ht.2⟩, rfl⟩) hSb
        · exact Set.disjoint_right.mp hSca_disj (Or.inr ⟨t, ⟨ht.1, le_of_lt ht.2⟩, rfl⟩) hSc)
      (fun t ht hmem => by
        rcases hmem with (hD | hSb) | hSc
        · exact hstub_disj_D heq_a t ht hD
        · exact Set.disjoint_left.mp hSab_disj (Or.inl ⟨t, ht, rfl⟩) hSb
        · exact Set.disjoint_right.mp hSca_disj (Or.inl ⟨t, ht, rfl⟩) hSc)
  let T_a : Set P := (γL₁ '' Set.Icc 0 1) ∪ (γR₁ '' Set.Icc 0 1)
  have hTa_comp : IsCompact T_a :=
    (isCompact_Icc.image_of_continuousOn hL₁_cont).union (isCompact_Icc.image_of_continuousOn hR₁_cont)
  -- Helper: pos a ∉ S_b and pos a ∉ S_c (since pos a ∈ S_a)
  have hposa_Sa : pos a ∈ S_a := Or.inr ⟨1, ⟨le_of_lt htₐ1, le_rfl⟩, hγₐ.2.2.2⟩
  have hposb_Sb : pos b ∈ S_b := Or.inr ⟨1, ⟨le_of_lt ht_b1, le_rfl⟩, hγ_b.2.2.2⟩
  have hposc_Sc : pos c ∈ S_c := Or.inr ⟨1, ⟨le_of_lt ht_c1, le_rfl⟩, hγ_c.2.2.2⟩
  have hTa_disj_Sb : Disjoint T_a S_b := by
    rw [Set.disjoint_left]
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) hz
    · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · exact (hLR₁_notK t ⟨ht.1, ht1⟩).1 (Or.inl (Or.inr hz))
      · rw [hL₁1] at hz; exact Set.disjoint_left.mp hSab_disj hposa_Sa hz
    · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · exact (hLR₁_notK t ⟨ht.1, ht1⟩).2 (Or.inl (Or.inr hz))
      · rw [hR₁1] at hz; exact Set.disjoint_left.mp hSab_disj hposa_Sa hz
  have hTa_disj_Sc : Disjoint T_a S_c := by
    rw [Set.disjoint_left]
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) hz
    · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · exact (hLR₁_notK t ⟨ht.1, ht1⟩).1 (Or.inr hz)
      · rw [hL₁1] at hz; exact Set.disjoint_right.mp hSca_disj hposa_Sa hz
    · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · exact (hLR₁_notK t ⟨ht.1, ht1⟩).2 (Or.inr hz)
      · rw [hR₁1] at hz; exact Set.disjoint_right.mp hSca_disj hposa_Sa hz
  -- === Sequential thickening 2: star b against K_b := D_base ∪ T_a ∪ S_c ===
  let K_b : Set P := D_base ∪ T_a ∪ S_c
  have hKb_comp : IsCompact K_b := (hD_comp.union hTa_comp).union hSc_comp
  obtain ⟨c₂, s₂, γL₂, γR₂, hc₂, hs₂, hs₂_lt, hcs₂,
          hL₂_cont, hL₂_inj, hR₂_cont, hR₂_inj, hL₂0, hL₂1, hR₂0, hR₂1,
          hLR₂_disj, hLR₂_notK, hLR₂_rad⟩ :=
    thicken_star_arc hr₁ hr₁₂ hσ_max ht_b0 ht_b1 hγ_b.1 hγ_b.2.1 hγ_b.2.2.2 heq_b hgt_b hKb_comp
      (fun t ht hmem => by
        rcases hmem with (hD | hTa) | hSc
        · exact hopen_disj_D hvb t ⟨lt_of_lt_of_le ht_b0 ht.1, ht.2⟩ hD
        · exact Set.disjoint_left.mp hTa_disj_Sb hTa (Or.inr ⟨t, ⟨ht.1, le_of_lt ht.2⟩, rfl⟩)
        · exact Set.disjoint_left.mp hSbc_disj (Or.inr ⟨t, ⟨ht.1, le_of_lt ht.2⟩, rfl⟩) hSc)
      (fun t ht hmem => by
        rcases hmem with (hD | hTa) | hSc
        · exact hstub_disj_D heq_b t ht hD
        · exact Set.disjoint_left.mp hTa_disj_Sb hTa (Or.inl ⟨t, ht, rfl⟩)
        · exact Set.disjoint_left.mp hSbc_disj (Or.inl ⟨t, ht, rfl⟩) hSc)
  let T_b : Set P := (γL₂ '' Set.Icc 0 1) ∪ (γR₂ '' Set.Icc 0 1)
  have hTb_comp : IsCompact T_b :=
    (isCompact_Icc.image_of_continuousOn hL₂_cont).union (isCompact_Icc.image_of_continuousOn hR₂_cont)
  have hTb_disj_Sc : Disjoint T_b S_c := by
    rw [Set.disjoint_left]
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) hz
    · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · exact (hLR₂_notK t ⟨ht.1, ht1⟩).1 (Or.inr hz)
      · rw [hL₂1] at hz; exact Set.disjoint_left.mp hSbc_disj hposb_Sb hz
    · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · exact (hLR₂_notK t ⟨ht.1, ht1⟩).2 (Or.inr hz)
      · rw [hR₂1] at hz; exact Set.disjoint_left.mp hSbc_disj hposb_Sb hz
  -- === Sequential thickening 3: star c against K_c := D_base ∪ T_a ∪ T_b ===
  let K_c : Set P := D_base ∪ T_a ∪ T_b
  have hKc_comp : IsCompact K_c := (hD_comp.union hTa_comp).union hTb_comp
  obtain ⟨c₃, s₃, γL₃, γR₃, hc₃, hs₃, hs₃_lt, hcs₃,
          hL₃_cont, hL₃_inj, hR₃_cont, hR₃_inj, hL₃0, hL₃1, hR₃0, hR₃1,
          hLR₃_disj, hLR₃_notK, hLR₃_rad⟩ :=
    thicken_star_arc hr₁ hr₁₂ hσ_max ht_c0 ht_c1 hγ_c.1 hγ_c.2.1 hγ_c.2.2.2 heq_c hgt_c hKc_comp
      (fun t ht hmem => by
        rcases hmem with (hD | hTa) | hTb
        · exact hopen_disj_D hvc t ⟨lt_of_lt_of_le ht_c0 ht.1, ht.2⟩ hD
        · exact Set.disjoint_left.mp hTa_disj_Sc hTa (Or.inr ⟨t, ⟨ht.1, le_of_lt ht.2⟩, rfl⟩)
        · exact Set.disjoint_left.mp hTb_disj_Sc hTb (Or.inr ⟨t, ⟨ht.1, le_of_lt ht.2⟩, rfl⟩))
      (fun t ht hmem => by
        rcases hmem with (hD | hTa) | hTb
        · exact hstub_disj_D heq_c t ht hD
        · exact Set.disjoint_left.mp hTa_disj_Sc hTa (Or.inl ⟨t, ht, rfl⟩)
        · exact Set.disjoint_left.mp hTb_disj_Sc hTb (Or.inl ⟨t, ht, rfl⟩))
  -- Pairwise disjointness of T_a, T_b, T_c!
  have hTa_disj_Tb : Disjoint T_a T_b := by
    rw [Set.disjoint_left]
    rintro z hzTa (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · exact (hLR₂_notK t ⟨ht.1, ht1⟩).1 (Or.inl (Or.inr hzTa))
      · rw [hL₂1] at hzTa; exact Set.disjoint_left.mp hTa_disj_Sb hzTa hposb_Sb
    · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · exact (hLR₂_notK t ⟨ht.1, ht1⟩).2 (Or.inl (Or.inr hzTa))
      · rw [hR₂1] at hzTa; exact Set.disjoint_left.mp hTa_disj_Sb hzTa hposb_Sb
  have hTa_disj_Tc : Disjoint T_a ((γL₃ '' Set.Icc 0 1) ∪ (γR₃ '' Set.Icc 0 1)) := by
    rw [Set.disjoint_left]
    rintro z hzTa (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · exact (hLR₃_notK t ⟨ht.1, ht1⟩).1 (Or.inl (Or.inr hzTa))
      · rw [hL₃1] at hzTa; exact Set.disjoint_left.mp hTa_disj_Sc hzTa hposc_Sc
    · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · exact (hLR₃_notK t ⟨ht.1, ht1⟩).2 (Or.inl (Or.inr hzTa))
      · rw [hR₃1] at hzTa; exact Set.disjoint_left.mp hTa_disj_Sc hzTa hposc_Sc
  have hTb_disj_Tc : Disjoint T_b ((γL₃ '' Set.Icc 0 1) ∪ (γR₃ '' Set.Icc 0 1)) := by
    rw [Set.disjoint_left]
    rintro z hzTb (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · exact (hLR₃_notK t ⟨ht.1, ht1⟩).1 (Or.inr hzTb)
      · rw [hL₃1] at hzTb; exact Set.disjoint_left.mp hTb_disj_Sc hzTb hposc_Sc
    · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · exact (hLR₃_notK t ⟨ht.1, ht1⟩).2 (Or.inr hzTb)
      · rw [hR₃1] at hzTb; exact Set.disjoint_left.mp hTb_disj_Sc hzTb hposc_Sc
  -- === 3-Chord separation inside B̄(p, r₁) ===
  let vL₁ := add2 (smul2 c₁ u₁) (smul2 s₁ (rot90 u₁))
  let vR₁ := sub2 (smul2 c₁ u₁) (smul2 s₁ (rot90 u₁))
  let vL₂ := add2 (smul2 c₂ u₂) (smul2 s₂ (rot90 u₂))
  let vR₂ := sub2 (smul2 c₂ u₂) (smul2 s₂ (rot90 u₂))
  let vL₃ := add2 (smul2 c₃ u₃) (smul2 s₃ (rot90 u₃))
  let vR₃ := sub2 (smul2 c₃ u₃) (smul2 s₃ (rot90 u₃))
  have hunit_rot : ∀ {u : P} {c s : ℝ}, norm2 u = 1 → c ^ 2 + s ^ 2 = 1 →
      norm2 (add2 (smul2 c u) (smul2 s (rot90 u))) = 1 ∧
      norm2 (sub2 (smul2 c u) (smul2 s (rot90 u))) = 1 := by
    intro u c s hu hcs
    have hq : dot2 u u = 1 := by have := norm2_sq u; rw [hu] at this; linarith
    have hn : dot2 (rot90 u) (rot90 u) = 1 := by rw [dot2_rot90_rot90, hq]
    have h0 : dot2 u (rot90 u) = 0 := dot2_self_rot90 u
    constructor
    · unfold norm2
      have : dot2 (add2 (smul2 c u) (smul2 s (rot90 u))) (add2 (smul2 c u) (smul2 s (rot90 u))) =
          c ^ 2 * dot2 u u + 2 * c * s * dot2 u (rot90 u) + s ^ 2 * dot2 (rot90 u) (rot90 u) := by
        unfold dot2 add2 smul2; ring
      rw [this, hq, hn, h0]; simp [hcs]
    · unfold norm2
      have : dot2 (sub2 (smul2 c u) (smul2 s (rot90 u))) (sub2 (smul2 c u) (smul2 s (rot90 u))) =
          c ^ 2 * dot2 u u - 2 * c * s * dot2 u (rot90 u) + s ^ 2 * dot2 (rot90 u) (rot90 u) := by
        unfold dot2 sub2 smul2; ring
      rw [this, hq, hn, h0]; simp [hcs]
  have ⟨hvL₁_n, hvR₁_n⟩ := hunit_rot hu₁ hcs₁
  have ⟨hvL₂_n, hvR₂_n⟩ := hunit_rot hu₂ hcs₂
  have ⟨hvL₃_n, hvR₃_n⟩ := hunit_rot hu₃ hcs₃
  have hΔ_cyc1 : cross2 (sub2 u₃ u₂) (sub2 u₁ u₂) = Δ := by unfold Δ cross2 sub2; ring
  have hΔ_cyc2 : cross2 (sub2 u₁ u₃) (sub2 u₂ u₃) = Δ := by unfold Δ cross2 sub2; ring
  have hs_le_all : ∀ {s : ℝ}, s < σ_max → s < d12 ∧ s < d23 ∧ s < d31 ∧ 4 * s < Δ := by
    intro s hs
    have h1 : σ_max ≤ d12 / 4 := by
      have hm := le_trans (min_le_left (min d12 d23) (min d31 Δ)) (min_le_left d12 d23)
      change (1 / 4) * min (min d12 d23) (min d31 Δ) ≤ d12 / 4; linarith
    have h2 : σ_max ≤ d23 / 4 := by
      have hm := le_trans (min_le_left (min d12 d23) (min d31 Δ)) (min_le_right d12 d23)
      change (1 / 4) * min (min d12 d23) (min d31 Δ) ≤ d23 / 4; linarith
    have h3 : σ_max ≤ d31 / 4 := by
      have hm := le_trans (min_le_right (min d12 d23) (min d31 Δ)) (min_le_left d31 Δ)
      change (1 / 4) * min (min d12 d23) (min d31 Δ) ≤ d31 / 4; linarith
    have h4 : 4 * σ_max ≤ Δ := by
      have hm := le_trans (min_le_right (min d12 d23) (min d31 Δ)) (min_le_right d31 Δ)
      change 4 * ((1 / 4) * min (min d12 d23) (min d31 Δ)) ≤ Δ; linarith
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have ⟨hs1_12, hs1_23, hs1_31, hs1_Δ⟩ := hs_le_all hs₁_lt
  have ⟨hs2_12, hs2_23, hs2_31, hs2_Δ⟩ := hs_le_all hs₂_lt
  have ⟨hs3_12, hs3_23, hs3_31, hs3_Δ⟩ := hs_le_all hs₃_lt
  have hsep12 := ccw_line_sep hu₁ hu₂ hu₃ hccw hc₁ hs₁ hcs₁ hc₂ hs₂ hcs₂ hc₃ hs₃ hcs₃ hu12
    hs1_12 hs2_12 hs3_Δ
  have hsep23 := ccw_line_sep hu₂ hu₃ hu₁ (by rw [hΔ_cyc1]; exact hccw)
    hc₂ hs₂ hcs₂ hc₃ hs₃ hcs₃ hc₁ hs₁ hcs₁ hu23 hs2_23 hs3_23 (by rw [hΔ_cyc1]; exact hs1_Δ)
  have hsep31 := ccw_line_sep hu₃ hu₁ hu₂ (by rw [hΔ_cyc2]; exact hccw)
    hc₃ hs₃ hcs₃ hc₁ hs₁ hcs₁ hc₂ hs₂ hcs₂ hu31 hs3_31 hs1_31 (by rw [hΔ_cyc2]; exact hs2_Δ)
  -- Scale+translate map φ(x) = p + r₁ * x
  let φ : P → P := fun x => add2 p (smul2 r₁ x)
  have hφ_inj : Function.Injective φ := by
    intro x y heq
    ext
    · have := congrArg Prod.fst heq; simp [φ, add2, smul2] at this; exact this.resolve_right (ne_of_gt hr₁)
    · have := congrArg Prod.snd heq; simp [φ, add2, smul2] at this; exact this.resolve_right (ne_of_gt hr₁)
  have hφ_seg : ∀ x y t, seg (φ x) (φ y) t = φ (seg x y t) := by
    intro x y t; ext <;> simp [φ, seg, add2, smul2] <;> ring
  have hφ_dist : ∀ x, dist2 p (φ x) = r₁ * norm2 x := by
    intro x; rw [dist2_comm, dist2]
    have : sub2 (φ x) p = smul2 r₁ x := by ext <;> simp [φ, add2, sub2, smul2]
    rw [this, norm2_smul, abs_of_pos hr₁]
  have hqL1 : γL₁ 0 = φ vL₁ := hL₁0
  have hqR1 : γR₁ 0 = φ vR₁ := hR₁0
  have hqL2 : γL₂ 0 = φ vL₂ := hL₂0
  have hqR2 : γR₂ 0 = φ vR₂ := hR₂0
  have hqL3 : γL₃ 0 = φ vL₃ := hL₃0
  have hqR3 : γR₃ 0 = φ vR₃ := hR₃0
  -- Chord endpoint distinctness via standalone lemma unit_rot_ne_of_small
  have hσ_12 : σ_max ≤ d12 / 4 := by
    have hm := le_trans (min_le_left (min d12 d23) (min d31 Δ)) (min_le_left d12 d23)
    change (1 / 4) * min (min d12 d23) (min d31 Δ) ≤ d12 / 4; linarith
  have hσ_23 : σ_max ≤ d23 / 4 := by
    have hm := le_trans (min_le_left (min d12 d23) (min d31 Δ)) (min_le_right d12 d23)
    change (1 / 4) * min (min d12 d23) (min d31 Δ) ≤ d23 / 4; linarith
  have hσ_31 : σ_max ≤ d31 / 4 := by
    have hm := le_trans (min_le_right (min d12 d23) (min d31 Δ)) (min_le_left d31 Δ)
    change (1 / 4) * min (min d12 d23) (min d31 Δ) ≤ d31 / 4; linarith
  have hv_ne12 : vL₁ ≠ vR₂ :=
    unit_rot_ne_of_small hu₁ hu₂ hc₁ hs₁ hcs₁ hc₂ hs₂ hcs₂ (by change 2 * s₁ + 2 * s₂ < d12; linarith)
  have hv_ne23 : vL₂ ≠ vR₃ :=
    unit_rot_ne_of_small hu₂ hu₃ hc₂ hs₂ hcs₂ hc₃ hs₃ hcs₃ (by change 2 * s₂ + 2 * s₃ < d23; linarith)
  have hv_ne31 : vL₃ ≠ vR₁ :=
    unit_rot_ne_of_small hu₃ hu₁ hc₃ hs₃ hcs₃ hc₁ hs₁ hcs₁ (by change 2 * s₃ + 2 * s₁ < d31; linarith)
  -- Pairwise disjointness of the 3 closed chords on S(p, r₁)
  have hch_disj_12_23 : Disjoint (seg (γL₁ 0) (γR₂ 0) '' Set.Icc 0 1) (seg (γL₂ 0) (γR₃ 0) '' Set.Icc 0 1) := by
    rw [hqL1, hqR2, hqL2, hqR3, Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
    rw [hφ_seg, hφ_seg] at heq
    exact Set.disjoint_left.mp (seg_disj_of_cross2_sep hsep12.1 hsep12.2.1 hsep12.2.2.2.1 hsep12.2.2.2.2.2)
      ⟨s, hs, rfl⟩ ⟨t, ht, hφ_inj heq⟩
  have hch_disj_12_31 : Disjoint (seg (γL₁ 0) (γR₂ 0) '' Set.Icc 0 1) (seg (γL₃ 0) (γR₁ 0) '' Set.Icc 0 1) := by
    rw [hqL1, hqR2, hqL3, hqR1, Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
    rw [hφ_seg, hφ_seg] at heq
    exact Set.disjoint_left.mp (seg_disj_of_cross2_sep hsep12.1 hsep12.2.1 hsep12.2.2.2.2.1 hsep12.2.2.1)
      ⟨s, hs, rfl⟩ ⟨t, ht, hφ_inj heq⟩
  have hch_disj_23_31 : Disjoint (seg (γL₂ 0) (γR₃ 0) '' Set.Icc 0 1) (seg (γL₃ 0) (γR₁ 0) '' Set.Icc 0 1) := by
    rw [hqL2, hqR3, hqL3, hqR1, Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
    rw [hφ_seg, hφ_seg] at heq
    exact Set.disjoint_left.mp (seg_disj_of_cross2_sep hsep23.1 hsep23.2.1 hsep23.2.2.2.1 hsep23.2.2.2.2.2)
      ⟨s, hs, rfl⟩ ⟨t, ht, hφ_inj heq⟩
  have hch12_lt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, dist2 p (seg (γL₁ 0) (γR₂ 0) t) < r₁ := by
    intro t ht; rw [hqL1, hqR2, hφ_seg, hφ_dist]
    have := mul_lt_mul_of_pos_left (norm2_seg_unit_lt_one hvL₁_n hvR₂_n hv_ne12 ht.1 ht.2) hr₁
    linarith
  have hch23_lt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, dist2 p (seg (γL₂ 0) (γR₃ 0) t) < r₁ := by
    intro t ht; rw [hqL2, hqR3, hφ_seg, hφ_dist]
    have := mul_lt_mul_of_pos_left (norm2_seg_unit_lt_one hvL₂_n hvR₃_n hv_ne23 ht.1 ht.2) hr₁
    linarith
  have hch31_lt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, dist2 p (seg (γL₃ 0) (γR₁ 0) t) < r₁ := by
    intro t ht; rw [hqL3, hqR1, hφ_seg, hφ_dist]
    have := mul_lt_mul_of_pos_left (norm2_seg_unit_lt_one hvL₃_n hvR₁_n hv_ne31 ht.1 ht.2) hr₁
    linarith
  -- Build the 3 new simple arcs arc_ab (a→b), arc_bc (b→c), arc_ca (c→a)
  let arc_ab := concat2 (revArc γL₁) (concat2 (seg (γL₁ 0) (γR₂ 0)) γR₂)
  let arc_bc := concat2 (revArc γL₂) (concat2 (seg (γL₂ 0) (γR₃ 0)) γR₃)
  let arc_ca := concat2 (revArc γL₃) (concat2 (seg (γL₃ 0) (γR₁ 0)) γR₁)
  have h_ab := three_piece_arc_props hL₁_cont hL₁_inj hL₁1 hR₂_cont hR₂_inj hR₂1
    (by rw [hqL1, hqR2]; exact fun h => hv_ne12 (hφ_inj h))
    (fun t ht => (hLR₁_rad t ht).1) (fun t ht => (hLR₂_rad t ht).2) hch12_lt
    (by rw [hqL1, hφ_dist, hvL₁_n, mul_one]) (by rw [hqR2, hφ_dist, hvR₂_n, mul_one])
    (Set.disjoint_of_subset
      (fun _ ⟨t, ht, h⟩ => Or.inl ⟨t, ⟨le_of_lt ht.1, ht.2⟩, h⟩)
      (fun _ ⟨t, ht, h⟩ => Or.inr ⟨t, ⟨le_of_lt ht.1, ht.2⟩, h⟩)
      hTa_disj_Tb)
  have h_bc := three_piece_arc_props hL₂_cont hL₂_inj hL₂1 hR₃_cont hR₃_inj hR₃1
    (by rw [hqL2, hqR3]; exact fun h => hv_ne23 (hφ_inj h))
    (fun t ht => (hLR₂_rad t ht).1) (fun t ht => (hLR₃_rad t ht).2) hch23_lt
    (by rw [hqL2, hφ_dist, hvL₂_n, mul_one]) (by rw [hqR3, hφ_dist, hvR₃_n, mul_one])
    (Set.disjoint_of_subset
      (fun _ ⟨t, ht, h⟩ => Or.inl ⟨t, ⟨le_of_lt ht.1, ht.2⟩, h⟩)
      (fun _ ⟨t, ht, h⟩ => Or.inr ⟨t, ⟨le_of_lt ht.1, ht.2⟩, h⟩)
      hTb_disj_Tc)
  have h_ca := three_piece_arc_props hL₃_cont hL₃_inj hL₃1 hR₁_cont hR₁_inj hR₁1
    (by rw [hqL3, hqR1]; exact fun h => hv_ne31 (hφ_inj h))
    (fun t ht => (hLR₃_rad t ht).1) (fun t ht => (hLR₁_rad t ht).2) hch31_lt
    (by rw [hqL3, hφ_dist, hvL₃_n, mul_one]) (by rw [hqR1, hφ_dist, hvR₁_n, mul_one])
    (Set.disjoint_of_subset
      (fun _ ⟨t, ht, h⟩ => Or.inl ⟨t, ⟨le_of_lt ht.1, ht.2⟩, h⟩)
      (fun _ ⟨t, ht, h⟩ => Or.inr ⟨t, ⟨le_of_lt ht.1, ht.2⟩, h⟩)
      hTa_disj_Tc.symm)
  -- Open interiors of arc_ab, arc_bc, arc_ca are disjoint from D_base!
  have hnew_disj_D : ∀ {z : P},
      (z ∈ arc_ab '' Set.Ioo 0 1 ∨ z ∈ arc_bc '' Set.Ioo 0 1 ∨ z ∈ arc_ca '' Set.Ioo 0 1) →
      z ∉ D_base := by
    intro z hz hD
    have hD_r : r₂ < dist2 p z := hD_far z hD
    rcases hz with hab_z | hbc_z | hca_z
    · rcases h_ab.2.2.2.2 hab_z with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
      · exact (hLR₁_notK t ht).1 (Or.inl (Or.inl hD))
      · linarith [hch12_lt t ht]
      · exact (hLR₂_notK t ht).2 (Or.inl (Or.inl hD))
    · rcases h_bc.2.2.2.2 hbc_z with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
      · exact (hLR₂_notK t ht).1 (Or.inl (Or.inl hD))
      · linarith [hch23_lt t ht]
      · exact (hLR₃_notK t ht).2 (Or.inl (Or.inl hD))
    · rcases h_ca.2.2.2.2 hca_z with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
      · exact (hLR₃_notK t ht).1 (Or.inl (Or.inl hD))
      · linarith [hch31_lt t ht]
      · exact (hLR₁_notK t ht).2 (Or.inl (Or.inl hD))
  -- Helper: outer half-arcs stay at dist ≥ r₁ from p
  have houter_ge : ∀ {z : P},
      (z ∈ γL₁ '' Set.Ico 0 1 ∨ z ∈ γR₁ '' Set.Ico 0 1 ∨
       z ∈ γL₂ '' Set.Ico 0 1 ∨ z ∈ γR₂ '' Set.Ico 0 1 ∨
       z ∈ γL₃ '' Set.Ico 0 1 ∨ z ∈ γR₃ '' Set.Ico 0 1) → r₁ ≤ dist2 p z := by
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · rcases eq_or_lt_of_le ht.1 with rfl | hp
      · rw [hqL1, hφ_dist, hvL₁_n, mul_one]
      · exact le_of_lt (hLR₁_rad t ⟨hp, le_of_lt ht.2⟩).1
    · rcases eq_or_lt_of_le ht.1 with rfl | hp
      · rw [hqR1, hφ_dist, hvR₁_n, mul_one]
      · exact le_of_lt (hLR₁_rad t ⟨hp, le_of_lt ht.2⟩).2
    · rcases eq_or_lt_of_le ht.1 with rfl | hp
      · rw [hqL2, hφ_dist, hvL₂_n, mul_one]
      · exact le_of_lt (hLR₂_rad t ⟨hp, le_of_lt ht.2⟩).1
    · rcases eq_or_lt_of_le ht.1 with rfl | hp
      · rw [hqR2, hφ_dist, hvR₂_n, mul_one]
      · exact le_of_lt (hLR₂_rad t ⟨hp, le_of_lt ht.2⟩).2
    · rcases eq_or_lt_of_le ht.1 with rfl | hp
      · rw [hqL3, hφ_dist, hvL₃_n, mul_one]
      · exact le_of_lt (hLR₃_rad t ⟨hp, le_of_lt ht.2⟩).1
    · rcases eq_or_lt_of_le ht.1 with rfl | hp
      · rw [hqR3, hφ_dist, hvR₃_n, mul_one]
      · exact le_of_lt (hLR₃_rad t ⟨hp, le_of_lt ht.2⟩).2
  -- Pairwise disjointness of open interiors of arc_ab, arc_bc, arc_ca!
  have hab_bc_disj : Disjoint (arc_ab '' Set.Ioo 0 1) (arc_bc '' Set.Ioo 0 1) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    rcases h_ab.2.2.2.2 hz1 with (hL1 | hch12) | hR2 <;>
    rcases h_bc.2.2.2.2 hz2 with (hL2 | hch23) | hR3
    · exact Set.disjoint_left.mp hTa_disj_Tb
        (Or.inl (by obtain ⟨t, ht, h⟩ := hL1; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
        (Or.inl (by obtain ⟨t, ht, h⟩ := hL2; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
    · obtain ⟨t, ht, rfl⟩ := hch23; linarith [houter_ge (Or.inl hL1), hch23_lt t ht]
    · exact Set.disjoint_left.mp hTa_disj_Tc
        (Or.inl (by obtain ⟨t, ht, h⟩ := hL1; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
        (Or.inr (by obtain ⟨t, ht, h⟩ := hR3; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
    · obtain ⟨t, ht, rfl⟩ := hch12; linarith [houter_ge (Or.inr (Or.inr (Or.inl hL2))), hch12_lt t ht]
    · obtain ⟨s, hs, rfl⟩ := hch12; obtain ⟨t, ht, heq⟩ := hch23
      exact Set.disjoint_left.mp hch_disj_12_23
        ⟨s, ⟨le_of_lt hs.1, le_of_lt hs.2⟩, rfl⟩ ⟨t, ⟨le_of_lt ht.1, le_of_lt ht.2⟩, heq⟩
    · obtain ⟨t, ht, rfl⟩ := hch12
      linarith [houter_ge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hR3))))), hch12_lt t ht]
    · exact Set.disjoint_right.mp hLR₂_disj hR2 hL2
    · obtain ⟨t, ht, rfl⟩ := hch23
      linarith [houter_ge (Or.inr (Or.inr (Or.inr (Or.inl hR2)))), hch23_lt t ht]
    · exact Set.disjoint_left.mp hTb_disj_Tc
        (Or.inr (by obtain ⟨t, ht, h⟩ := hR2; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
        (Or.inr (by obtain ⟨t, ht, h⟩ := hR3; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
  have hab_ca_disj : Disjoint (arc_ab '' Set.Ioo 0 1) (arc_ca '' Set.Ioo 0 1) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    rcases h_ab.2.2.2.2 hz1 with (hL1 | hch12) | hR2 <;>
    rcases h_ca.2.2.2.2 hz2 with (hL3 | hch31) | hR1
    · exact Set.disjoint_left.mp hTa_disj_Tc
        (Or.inl (by obtain ⟨t, ht, h⟩ := hL1; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
        (Or.inl (by obtain ⟨t, ht, h⟩ := hL3; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
    · obtain ⟨t, ht, rfl⟩ := hch31; linarith [houter_ge (Or.inl hL1), hch31_lt t ht]
    · exact Set.disjoint_left.mp hLR₁_disj hL1 hR1
    · obtain ⟨t, ht, rfl⟩ := hch12
      linarith [houter_ge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hL3))))), hch12_lt t ht]
    · obtain ⟨s, hs, rfl⟩ := hch12; obtain ⟨t, ht, heq⟩ := hch31
      exact Set.disjoint_left.mp hch_disj_12_31
        ⟨s, ⟨le_of_lt hs.1, le_of_lt hs.2⟩, rfl⟩ ⟨t, ⟨le_of_lt ht.1, le_of_lt ht.2⟩, heq⟩
    · obtain ⟨t, ht, rfl⟩ := hch12; linarith [houter_ge (Or.inr (Or.inl hR1)), hch12_lt t ht]
    · exact Set.disjoint_left.mp hTb_disj_Tc
        (Or.inr (by obtain ⟨t, ht, h⟩ := hR2; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
        (Or.inl (by obtain ⟨t, ht, h⟩ := hL3; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
    · obtain ⟨t, ht, rfl⟩ := hch31
      linarith [houter_ge (Or.inr (Or.inr (Or.inr (Or.inl hR2)))), hch31_lt t ht]
    · exact Set.disjoint_right.mp hTa_disj_Tb
        (Or.inr (by obtain ⟨t, ht, h⟩ := hR2; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
        (Or.inr (by obtain ⟨t, ht, h⟩ := hR1; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
  have hbc_ca_disj : Disjoint (arc_bc '' Set.Ioo 0 1) (arc_ca '' Set.Ioo 0 1) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    rcases h_bc.2.2.2.2 hz1 with (hL2 | hch23) | hR3 <;>
    rcases h_ca.2.2.2.2 hz2 with (hL3 | hch31) | hR1
    · exact Set.disjoint_left.mp hTb_disj_Tc
        (Or.inl (by obtain ⟨t, ht, h⟩ := hL2; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
        (Or.inl (by obtain ⟨t, ht, h⟩ := hL3; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
    · obtain ⟨t, ht, rfl⟩ := hch31
      linarith [houter_ge (Or.inr (Or.inr (Or.inl hL2))), hch31_lt t ht]
    · exact Set.disjoint_right.mp hTa_disj_Tb
        (Or.inl (by obtain ⟨t, ht, h⟩ := hL2; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
        (Or.inr (by obtain ⟨t, ht, h⟩ := hR1; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
    · obtain ⟨t, ht, rfl⟩ := hch23
      linarith [houter_ge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hL3))))), hch23_lt t ht]
    · obtain ⟨s, hs, rfl⟩ := hch23; obtain ⟨t, ht, heq⟩ := hch31
      exact Set.disjoint_left.mp hch_disj_23_31
        ⟨s, ⟨le_of_lt hs.1, le_of_lt hs.2⟩, rfl⟩ ⟨t, ⟨le_of_lt ht.1, le_of_lt ht.2⟩, heq⟩
    · obtain ⟨t, ht, rfl⟩ := hch23; linarith [houter_ge (Or.inr (Or.inl hR1)), hch23_lt t ht]
    · exact Set.disjoint_right.mp hLR₃_disj hR3 hL3
    · obtain ⟨t, ht, rfl⟩ := hch31
      linarith [houter_ge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hR3))))), hch31_lt t ht]
    · exact Set.disjoint_right.mp hTa_disj_Tc
        (Or.inr (by obtain ⟨t, ht, h⟩ := hR3; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
        (Or.inr (by obtain ⟨t, ht, h⟩ := hR1; exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, h⟩))
  -- Now define arcF for every Edge F
  let arcF : Edge F → ℝ → P := fun e =>
    if h : G.Adj e.val.1 e.val.2 then arc ⟨e.val, e.2.1, h⟩
    else if e.val = (a, b) then arc_ab
    else if e.val = (b, a) then revArc arc_ab
    else if e.val = (b, c) then arc_bc
    else if e.val = (c, b) then revArc arc_bc
    else if e.val = (c, a) then arc_ca
    else revArc arc_ca
  -- Helper: any edge of F with ¬ G.Adj e.1 e.2 is one of the 6 ordered pairs of {a, b, c}
  have hedge_cases : ∀ e : Edge F, ¬ G.Adj e.val.1 e.val.2 →
      e.val = (a, b) ∨ e.val = (b, a) ∨ e.val = (b, c) ∨ e.val = (c, b) ∨
      e.val = (c, a) ∨ e.val = (a, c) := by
    intro e hng
    rcases (mkFilledGraph_adj G U v e.val.1 e.val.2).mp e.2.2 with ⟨_, _, hg⟩ | ⟨h1, h2, hne⟩
    · exact False.elim (hng hg)
    · rw [hN_eq] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · exact False.elim (hne (h1.trans h2.symm))
      · left; exact Prod.ext h1 h2
      · right; right; right; right; right; exact Prod.ext h1 h2
      · right; left; exact Prod.ext h1 h2
      · exact False.elim (hne (h1.trans h2.symm))
      · right; right; left; exact Prod.ext h1 h2
      · right; right; right; right; left; exact Prod.ext h1 h2
      · right; right; right; left; exact Prod.ext h1 h2
      · exact False.elim (hne (h1.trans h2.symm))
  have hF_iso : ∀ w, ¬ F.Adj v w := by
    intro w h
    rcases (mkFilledGraph_adj G U v v w).mp h with ⟨hv, _, _⟩ | ⟨hv, _, _⟩
    · exact (Finset.mem_erase.mp hv).1 rfl
    · exact G.loopless.irrefl v (Finset.mem_filter.mp hv).2
  -- Helper: open interior of a new edge arcF e (when ¬ G.Adj e.1 e.2)
  have hnew_img : ∀ e : Edge F, ¬ G.Adj e.val.1 e.val.2 →
      ((e.val = (a, b) ∨ e.val = (b, a)) ∧ arcF e '' Set.Ioo 0 1 = arc_ab '' Set.Ioo 0 1) ∨
      ((e.val = (b, c) ∨ e.val = (c, b)) ∧ arcF e '' Set.Ioo 0 1 = arc_bc '' Set.Ioo 0 1) ∨
      ((e.val = (c, a) ∨ e.val = (a, c)) ∧ arcF e '' Set.Ioo 0 1 = arc_ca '' Set.Ioo 0 1) := by
    intro e hng
    rcases hedge_cases e hng with h | h | h | h | h | h
    · left; refine ⟨Or.inl h, ?_⟩; simp only [arcF, dif_neg hng, if_pos h]
    · left; refine ⟨Or.inr h, ?_⟩
      have hne1 : e.val ≠ (a, b) := by rw [h]; intro he; exact hab (congrArg Prod.fst he).symm
      simp only [arcF, dif_neg hng, if_neg hne1, if_pos h, revArc_image_Ioo]
    · right; left; refine ⟨Or.inl h, ?_⟩
      have hne1 : e.val ≠ (a, b) := by rw [h]; intro he; exact hab (congrArg Prod.fst he).symm
      have hne2 : e.val ≠ (b, a) := by rw [h]; intro he; exact hca (congrArg Prod.snd he)
      simp only [arcF, dif_neg hng, if_neg hne1, if_neg hne2, if_pos h]
    · right; left; refine ⟨Or.inr h, ?_⟩
      have hne1 : e.val ≠ (a, b) := by rw [h]; intro he; exact hca (congrArg Prod.fst he)
      have hne2 : e.val ≠ (b, a) := by rw [h]; intro he; exact hbc (congrArg Prod.fst he).symm
      have hne3 : e.val ≠ (b, c) := by rw [h]; intro he; exact hbc (congrArg Prod.fst he).symm
      simp only [arcF, dif_neg hng, if_neg hne1, if_neg hne2, if_neg hne3, if_pos h, revArc_image_Ioo]
    · right; right; refine ⟨Or.inl h, ?_⟩
      have hne1 : e.val ≠ (a, b) := by rw [h]; intro he; exact hca (congrArg Prod.fst he)
      have hne2 : e.val ≠ (b, a) := by rw [h]; intro he; exact hbc (congrArg Prod.fst he).symm
      have hne3 : e.val ≠ (b, c) := by rw [h]; intro he; exact hbc (congrArg Prod.fst he).symm
      have hne4 : e.val ≠ (c, b) := by rw [h]; intro he; exact hab (congrArg Prod.snd he)
      simp only [arcF, dif_neg hng, if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4, if_pos h]
    · right; right; refine ⟨Or.inr h, ?_⟩
      have hne1 : e.val ≠ (a, b) := by rw [h]; intro he; exact hbc (congrArg Prod.snd he).symm
      have hne2 : e.val ≠ (b, a) := by rw [h]; intro he; exact hab (congrArg Prod.fst he)
      have hne3 : e.val ≠ (b, c) := by rw [h]; intro he; exact hab (congrArg Prod.fst he)
      have hne4 : e.val ≠ (c, b) := by rw [h]; intro he; exact hca (congrArg Prod.fst he).symm
      have hne5 : e.val ≠ (c, a) := by rw [h]; intro he; exact hca (congrArg Prod.fst he).symm
      simp only [arcF, dif_neg hng, if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4, if_neg hne5, revArc_image_Ioo]
  have hab0 : arc_ab 0 = pos a := h_ab.2.2.1
  have hab1 : arc_ab 1 = pos b := h_ab.2.2.2.1
  have hbc0 : arc_bc 0 = pos b := h_bc.2.2.1
  have hbc1 : arc_bc 1 = pos c := h_bc.2.2.2.1
  have hca0 : arc_ca 0 = pos c := h_ca.2.2.1
  have hca1 : arc_ca 1 = pos a := h_ca.2.2.2.1
  apply planar_relocate_isolated F v hF_iso pos (fun _ _ _ _ h => hpos_inj h) arcF
  · intro e
    by_cases hg : G.Adj e.val.1 e.val.2
    · simp only [arcF, dif_pos hg]; exact harc_prop ⟨e.val, e.2.1, hg⟩
    · rcases hedge_cases e hg with h | h | h | h | h | h
      · simp only [arcF, dif_neg hg, if_pos h]
        have h1 : e.val.1 = a := congrArg Prod.fst h
        have h2 : e.val.2 = b := congrArg Prod.snd h
        rw [h1, h2]; exact ⟨h_ab.1, h_ab.2.1, hab0, hab1⟩
      · have hne1 : e.val ≠ (a, b) := by rw [h]; intro he; exact hab (congrArg Prod.fst he).symm
        simp only [arcF, dif_neg hg, if_neg hne1, if_pos h]
        have h1 : e.val.1 = b := congrArg Prod.fst h
        have h2 : e.val.2 = a := congrArg Prod.snd h
        rw [h1, h2]
        exact ⟨revArc_continuousOn h_ab.1, revArc_injOn h_ab.2.1,
               by rw [revArc_zero, hab1], by rw [revArc_one, hab0]⟩
      · have hne1 : e.val ≠ (a, b) := by rw [h]; intro he; exact hab (congrArg Prod.fst he).symm
        have hne2 : e.val ≠ (b, a) := by rw [h]; intro he; exact hca (congrArg Prod.snd he)
        simp only [arcF, dif_neg hg, if_neg hne1, if_neg hne2, if_pos h]
        have h1 : e.val.1 = b := congrArg Prod.fst h
        have h2 : e.val.2 = c := congrArg Prod.snd h
        rw [h1, h2]; exact ⟨h_bc.1, h_bc.2.1, hbc0, hbc1⟩
      · have hne1 : e.val ≠ (a, b) := by rw [h]; intro he; exact hca (congrArg Prod.fst he)
        have hne2 : e.val ≠ (b, a) := by rw [h]; intro he; exact hbc (congrArg Prod.fst he).symm
        have hne3 : e.val ≠ (b, c) := by rw [h]; intro he; exact hbc (congrArg Prod.fst he).symm
        simp only [arcF, dif_neg hg, if_neg hne1, if_neg hne2, if_neg hne3, if_pos h]
        have h1 : e.val.1 = c := congrArg Prod.fst h
        have h2 : e.val.2 = b := congrArg Prod.snd h
        rw [h1, h2]
        exact ⟨revArc_continuousOn h_bc.1, revArc_injOn h_bc.2.1,
               by rw [revArc_zero, hbc1], by rw [revArc_one, hbc0]⟩
      · have hne1 : e.val ≠ (a, b) := by rw [h]; intro he; exact hca (congrArg Prod.fst he)
        have hne2 : e.val ≠ (b, a) := by rw [h]; intro he; exact hbc (congrArg Prod.fst he).symm
        have hne3 : e.val ≠ (b, c) := by rw [h]; intro he; exact hbc (congrArg Prod.fst he).symm
        have hne4 : e.val ≠ (c, b) := by rw [h]; intro he; exact hab (congrArg Prod.snd he)
        simp only [arcF, dif_neg hg, if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4, if_pos h]
        have h1 : e.val.1 = c := congrArg Prod.fst h
        have h2 : e.val.2 = a := congrArg Prod.snd h
        rw [h1, h2]; exact ⟨h_ca.1, h_ca.2.1, hca0, hca1⟩
      · have hne1 : e.val ≠ (a, b) := by rw [h]; intro he; exact hbc (congrArg Prod.snd he).symm
        have hne2 : e.val ≠ (b, a) := by rw [h]; intro he; exact hab (congrArg Prod.fst he)
        have hne3 : e.val ≠ (b, c) := by rw [h]; intro he; exact hab (congrArg Prod.fst he)
        have hne4 : e.val ≠ (c, b) := by rw [h]; intro he; exact hca (congrArg Prod.fst he).symm
        have hne5 : e.val ≠ (c, a) := by rw [h]; intro he; exact hca (congrArg Prod.fst he).symm
        simp only [arcF, dif_neg hg, if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4, if_neg hne5]
        have h1 : e.val.1 = a := congrArg Prod.fst h
        have h2 : e.val.2 = c := congrArg Prod.snd h
        rw [h1, h2]
        exact ⟨revArc_continuousOn h_ca.1, revArc_injOn h_ca.2.1,
               by rw [revArc_zero, hca1], by rw [revArc_one, hca0]⟩
  · intro e w hw hmem
    by_cases hg : G.Adj e.val.1 e.val.2
    · simp only [arcF, dif_pos hg] at hmem
      exact harc_v ⟨e.val, e.2.1, hg⟩ w hmem
    · have hwD : pos w ∈ D_base :=
        Or.inr (Set.mem_iUnion₂.mpr ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩, rfl⟩)
      rcases hnew_img e hg with ⟨_, himg⟩ | ⟨_, himg⟩ | ⟨_, himg⟩
      · rw [himg] at hmem; exact hnew_disj_D (Or.inl hmem) hwD
      · rw [himg] at hmem; exact hnew_disj_D (Or.inr (Or.inl hmem)) hwD
      · rw [himg] at hmem; exact hnew_disj_D (Or.inr (Or.inr hmem)) hwD
  · intro e f hef
    by_cases hge : G.Adj e.val.1 e.val.2 <;> by_cases hgf : G.Adj f.val.1 f.val.2
    · simp only [arcF, dif_pos hge, dif_pos hgf]
      apply harc_disj ⟨e.val, e.2.1, hge⟩ ⟨f.val, f.2.1, hgf⟩
      intro heq; apply hef; exact Subtype.ext (congrArg (fun x : Edge G => x.val) heq)
    · simp only [arcF, dif_pos hge]
      rw [Set.disjoint_left]
      intro z hze hzf
      have heK : (⟨e.val, e.2.1, hge⟩ : Edge G) ∈ E_keep :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hF_iso e.val.2 (h ▸ e.2.2),
          fun h => hF_iso e.val.1 (h ▸ e.2.2.symm)⟩
      have hzD : z ∈ D_base := by
        obtain ⟨t, ht, rfl⟩ := hze
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨⟨e.val, e.2.1, hge⟩, heK, t, ⟨le_of_lt ht.1, le_of_lt ht.2⟩, rfl⟩)
      rcases hnew_img f hgf with ⟨_, himg⟩ | ⟨_, himg⟩ | ⟨_, himg⟩
      · rw [himg] at hzf; exact hnew_disj_D (Or.inl hzf) hzD
      · rw [himg] at hzf; exact hnew_disj_D (Or.inr (Or.inl hzf)) hzD
      · rw [himg] at hzf; exact hnew_disj_D (Or.inr (Or.inr hzf)) hzD
    · simp only [arcF, dif_pos hgf]
      rw [Set.disjoint_right]
      intro z hzf hze
      have hfK : (⟨f.val, f.2.1, hgf⟩ : Edge G) ∈ E_keep :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hF_iso f.val.2 (h ▸ f.2.2),
          fun h => hF_iso f.val.1 (h ▸ f.2.2.symm)⟩
      have hzD : z ∈ D_base := by
        obtain ⟨t, ht, rfl⟩ := hzf
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨⟨f.val, f.2.1, hgf⟩, hfK, t, ⟨le_of_lt ht.1, le_of_lt ht.2⟩, rfl⟩)
      rcases hnew_img e hge with ⟨_, himg⟩ | ⟨_, himg⟩ | ⟨_, himg⟩
      · rw [himg] at hze; exact hnew_disj_D (Or.inl hze) hzD
      · rw [himg] at hze; exact hnew_disj_D (Or.inr (Or.inl hze)) hzD
      · rw [himg] at hze; exact hnew_disj_D (Or.inr (Or.inr hze)) hzD
    · -- Both e and f are new edges; since e ≠ f and e.1 < e.2, f.1 < f.2, they correspond to
      -- different unordered pairs among {a, b}, {b, c}, {c, a}!
      have hpair_ne : ∀ x y : Fin n,
          (e.val = (x, y) ∨ e.val = (y, x)) → (f.val = (x, y) ∨ f.val = (y, x)) → False := by
        intro x y he hf
        rcases he with he | he <;> rcases hf with hf | hf
        · exact hef (Subtype.ext (he.trans hf.symm))
        · have h1 := e.2.1; have h2 := f.2.1; rw [he] at h1; rw [hf] at h2; exact lt_asymm h1 h2
        · have h1 := e.2.1; have h2 := f.2.1; rw [he] at h1; rw [hf] at h2; exact lt_asymm h1 h2
        · exact hef (Subtype.ext (he.trans hf.symm))
      rcases hnew_img e hge with ⟨he, hie⟩ | ⟨he, hie⟩ | ⟨he, hie⟩ <;>
      rcases hnew_img f hgf with ⟨hf, hif⟩ | ⟨hf, hif⟩ | ⟨hf, hif⟩
      · exact False.elim (hpair_ne a b he hf)
      · rw [hie, hif]; exact hab_bc_disj
      · rw [hie, hif]; exact hab_ca_disj
      · rw [hie, hif]; exact hab_bc_disj.symm
      · exact False.elim (hpair_ne b c he hf)
      · rw [hie, hif]; exact hbc_ca_disj
      · rw [hie, hif]; exact hab_ca_disj.symm
      · rw [hie, hif]; exact hbc_ca_disj.symm
      · exact False.elim (hpair_ne c a he hf)

end H1Proof

open scoped Classical in
theorem OMA.solution : OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R1.H1 := by
  intro n G hPlanar U v _ hcard
  open OMA.S_opg_degenerate_colorings_of_planar_graphs in
  open H1Proof in
  let N := U.filter (G.Adj v)
  let F : SimpleGraph (Fin n) := mkFilledGraph G U v
  refine ⟨F, ?_, fun a ha b hb hab => (mkFilledGraph_adj G U v a b).mpr (Or.inl ⟨ha, hb, hab⟩),
          fun a ha b hb hne => (mkFilledGraph_adj G U v a b).mpr (Or.inr ⟨ha, hb, hne⟩)⟩
  obtain ⟨pos, hpos_inj, arc, harc_prop, harc_v, harc_disj⟩ := hPlanar
  -- Helper: if every edge of F is already in G, Planar F follows immediately from Planar G
  have hsub_planar : (∀ e : Edge F, G.Adj e.val.1 e.val.2) → Planar F := by
    intro hsub
    refine ⟨pos, hpos_inj, fun e => arc ⟨e.val, e.2.1, hsub e⟩,
      fun e => harc_prop ⟨e.val, e.2.1, hsub e⟩,
      fun e w => harc_v ⟨e.val, e.2.1, hsub e⟩ w,
      fun e f hef => harc_disj ⟨e.val, e.2.1, hsub e⟩ ⟨f.val, f.2.1, hsub f⟩
        (fun h => hef (Subtype.ext (congrArg (fun x : Edge G => x.val) h)))⟩
  have hN_le : N.card ≤ 3 := hcard
  have hcard_cases : N.card ≤ 1 ∨ N.card = 2 ∨ N.card = 3 := by omega
  rcases hcard_cases with hle1 | h2 | h3
  · -- Case |N| ≤ 1: no distinct pairs in N, so F ≤ G
    apply hsub_planar
    intro e
    rcases (mkFilledGraph_adj G U v e.val.1 e.val.2).mp e.2.2 with ⟨_, _, hg⟩ | ⟨h1, h2, hne⟩
    · exact hg
    · exfalso
      have hcard2 : 2 ≤ N.card := by
        have hsub : ({e.val.1, e.val.2} : Finset (Fin n)) ⊆ N := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at this; exact this
      omega
  · -- Case |N| = 2: N = {a, b}
    obtain ⟨a, b, hab, hNeq⟩ := Finset.card_eq_two.mp h2
    by_cases hGab : G.Adj a b
    · apply hsub_planar
      intro e
      rcases (mkFilledGraph_adj G U v e.val.1 e.val.2).mp e.2.2 with ⟨_, _, hg⟩ | ⟨h1, h2, hne⟩
      · exact hg
      · change e.val.1 ∈ N at h1; change e.val.2 ∈ N at h2
        rw [hNeq] at h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact False.elim (hne (h1.trans h2.symm))
        · rw [h1, h2]; exact hGab
        · rw [h1, h2]; exact hGab.symm
        · exact False.elim (hne (h1.trans h2.symm))
    · -- Single new edge between a and b: concatenate orientedArc a v ++ orientedArc v b at pos v
      have hva : G.Adj v a := (Finset.mem_filter.mp (hNeq ▸ Finset.mem_insert_self a {b})).2
      have hvb : G.Adj v b :=
        (Finset.mem_filter.mp (hNeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
      have hF_iso : ∀ w, ¬ F.Adj v w := by
        intro w h
        rcases (mkFilledGraph_adj G U v v w).mp h with ⟨hv, _, _⟩ | ⟨hv, _, _⟩
        · exact (Finset.mem_erase.mp hv).1 rfl
        · exact G.loopless.irrefl v (Finset.mem_filter.mp hv).2
      let γ₁ := orientedArc arc a v hva.symm
      let γ₂ := orientedArc arc v b hvb
      have hγ₁ := orientedArc_props harc_prop hva.symm
      have hγ₂ := orientedArc_props harc_prop hvb
      let arc_ab := concat2 γ₁ γ₂
      obtain ⟨ea, hea, hia⟩ := orientedArc_image_Ioo arc hva.symm
      obtain ⟨eb, heb, hib⟩ := orientedArc_image_Ioo arc hvb
      have heab_ne : ea ≠ eb := by
        intro heq; subst heq
        rcases hea with ha | ha <;> rcases heb with hb | hb
        · have : a = v := congrArg Prod.fst (ha.symm.trans hb); exact hva.ne this.symm
        · exact hab (congrArg Prod.fst (ha.symm.trans hb))
        · exact hab (congrArg Prod.snd (ha.symm.trans hb))
        · have : v = b := congrArg Prod.fst (ha.symm.trans hb); exact hvb.ne this
      have hγ₁0 : γ₁ 0 = pos a := hγ₁.2.2.1
      have hγ₁1 : γ₁ 1 = pos v := hγ₁.2.2.2
      have hγ₂0 : γ₂ 0 = pos v := hγ₂.2.2.1
      have hγ₂1 : γ₂ 1 = pos b := hγ₂.2.2.2
      have hab_disj12 : Disjoint (γ₁ '' Set.Ico 0 1) (γ₂ '' Set.Ioc 0 1) := by
        rw [Set.disjoint_left]
        rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · rw [hγ₁0] at heq
          rcases lt_or_eq_of_le ht.2 with ht1 | rfl
          · exact harc_v eb a (by rw [← hib]; exact ⟨t, ⟨ht.1, ht1⟩, heq⟩)
          · rw [hγ₂1] at heq; exact hab (hpos_inj heq.symm)
        · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
          · exact Set.disjoint_left.mp (harc_disj ea eb heab_ne)
              (by rw [← hia]; exact ⟨s, ⟨hs0, hs.2⟩, rfl⟩)
              (by rw [← hib]; exact ⟨t, ⟨ht.1, ht1⟩, heq⟩)
          · rw [hγ₂1] at heq
            exact harc_v ea b (by rw [← hia]; exact ⟨s, ⟨hs0, hs.2⟩, heq.symm⟩)
      have hab_cont : ContinuousOn arc_ab (Set.Icc 0 1) :=
        concat2_continuousOn hγ₁.1 hγ₂.1 (by rw [hγ₁1, hγ₂0])
      have hab_inj : Set.InjOn arc_ab (Set.Icc 0 1) :=
        concat2_injOn hγ₁.2.1 hγ₂.2.1 (by rw [hγ₁1, hγ₂0]) hab_disj12
      let arcF : Edge F → ℝ → P := fun e =>
        if h : G.Adj e.val.1 e.val.2 then arc ⟨e.val, e.2.1, h⟩
        else if e.val = (a, b) then arc_ab else revArc arc_ab
      have hedge2 : ∀ e : Edge F, ¬ G.Adj e.val.1 e.val.2 → e.val = (a, b) ∨ e.val = (b, a) := by
        intro e hng
        rcases (mkFilledGraph_adj G U v e.val.1 e.val.2).mp e.2.2 with ⟨_, _, hg⟩ | ⟨h1, h2, hne⟩
        · exact False.elim (hng hg)
        · change e.val.1 ∈ N at h1; change e.val.2 ∈ N at h2
          rw [hNeq] at h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact False.elim (hne (h1.trans h2.symm))
          · exact Or.inl (Prod.ext h1 h2)
          · exact Or.inr (Prod.ext h1 h2)
          · exact False.elim (hne (h1.trans h2.symm))
      have hab_img_sub : arc_ab '' Set.Ioo 0 1 ⊆
          (arc ea '' Set.Ioo 0 1) ∪ {pos v} ∪ (arc eb '' Set.Ioo 0 1) := by
        intro z hz
        have h1 := concat2_image_Ioo (by rw [hγ₁1, hγ₂0]) hz
        change z ∈ (γ₁ '' Set.Ioo 0 1) ∪ {γ₁ 1} ∪ (γ₂ '' Set.Ioo 0 1) at h1
        rw [hγ₁1] at h1
        have hia' : γ₁ '' Set.Ioo 0 1 = arc ea '' Set.Ioo 0 1 := hia
        have hib' : γ₂ '' Set.Ioo 0 1 = arc eb '' Set.Ioo 0 1 := hib
        rw [hia', hib'] at h1; exact h1
      apply planar_relocate_isolated F v hF_iso pos (fun _ _ _ _ h => hpos_inj h) arcF
      · intro e
        by_cases hg : G.Adj e.val.1 e.val.2
        · simp only [arcF, dif_pos hg]; exact harc_prop ⟨e.val, e.2.1, hg⟩
        · rcases hedge2 e hg with h | h
          · simp only [arcF, dif_neg hg, if_pos h]
            have h1 : e.val.1 = a := congrArg Prod.fst h
            have h2 : e.val.2 = b := congrArg Prod.snd h
            rw [h1, h2]
            exact ⟨hab_cont, hab_inj, by dsimp only [arc_ab]; rw [concat2_zero, hγ₁0],
                   by dsimp only [arc_ab]; rw [concat2_one, hγ₂1]⟩
          · have hne1 : e.val ≠ (a, b) := by rw [h]; intro he; exact hab (congrArg Prod.fst he).symm
            simp only [arcF, dif_neg hg, if_neg hne1]
            have h1 : e.val.1 = b := congrArg Prod.fst h
            have h2 : e.val.2 = a := congrArg Prod.snd h
            rw [h1, h2]
            exact ⟨revArc_continuousOn hab_cont, revArc_injOn hab_inj,
                   by rw [revArc_zero]; dsimp only [arc_ab]; rw [concat2_one, hγ₂1],
                   by rw [revArc_one]; dsimp only [arc_ab]; rw [concat2_zero, hγ₁0]⟩
      · intro e w hw hmem
        by_cases hg : G.Adj e.val.1 e.val.2
        · simp only [arcF, dif_pos hg] at hmem; exact harc_v ⟨e.val, e.2.1, hg⟩ w hmem
        · have hmem' : pos w ∈ arc_ab '' Set.Ioo 0 1 := by
            rcases hedge2 e hg with h | h
            · simpa [arcF, dif_neg hg, if_pos h] using hmem
            · have hne1 : e.val ≠ (a, b) := by rw [h]; intro he; exact hab (congrArg Prod.fst he).symm
              simpa [arcF, dif_neg hg, if_neg hne1, revArc_image_Ioo] using hmem
          rcases hab_img_sub hmem' with (h1 | h2) | h3
          · exact harc_v ea w h1
          · exact hw (hpos_inj h2)
          · exact harc_v eb w h3
      · intro e f hef
        by_cases hge : G.Adj e.val.1 e.val.2 <;> by_cases hgf : G.Adj f.val.1 f.val.2
        · simp only [arcF, dif_pos hge, dif_pos hgf]
          exact harc_disj ⟨e.val, e.2.1, hge⟩ ⟨f.val, f.2.1, hgf⟩
            (fun h => hef (Subtype.ext (congrArg (fun x : Edge G => x.val) h)))
        · simp only [arcF, dif_pos hge]
          rw [Set.disjoint_left]
          intro z hze hzf
          have hzf' : z ∈ arc_ab '' Set.Ioo 0 1 := by
            rcases hedge2 f hgf with h | h
            · simpa [arcF, dif_neg hgf, if_pos h] using hzf
            · have hne1 : f.val ≠ (a, b) := by rw [h]; intro he; exact hab (congrArg Prod.fst he).symm
              simpa [arcF, dif_neg hgf, if_neg hne1, revArc_image_Ioo] using hzf
          have hne_ea : (⟨e.val, e.2.1, hge⟩ : Edge G) ≠ ea := by
            intro heq
            have hv : e.val = ea.val := congrArg Subtype.val heq
            rcases hea with h | h
            · have hv2 : e.val.2 = v := by rw [hv, h]
              exact hF_iso e.val.1 (hv2 ▸ e.2.2.symm)
            · have hv1 : e.val.1 = v := by rw [hv, h]
              exact hF_iso e.val.2 (hv1 ▸ e.2.2)
          have hne_eb : (⟨e.val, e.2.1, hge⟩ : Edge G) ≠ eb := by
            intro heq
            have hv : e.val = eb.val := congrArg Subtype.val heq
            rcases heb with h | h
            · have hv1 : e.val.1 = v := by rw [hv, h]
              exact hF_iso e.val.2 (hv1 ▸ e.2.2)
            · have hv2 : e.val.2 = v := by rw [hv, h]
              exact hF_iso e.val.1 (hv2 ▸ e.2.2.symm)
          rcases hab_img_sub hzf' with (h1 | h2) | h3
          · exact Set.disjoint_left.mp (harc_disj ⟨e.val, e.2.1, hge⟩ ea hne_ea) hze h1
          · rw [Set.mem_singleton_iff] at h2; subst h2; exact harc_v ⟨e.val, e.2.1, hge⟩ v hze
          · exact Set.disjoint_left.mp (harc_disj ⟨e.val, e.2.1, hge⟩ eb hne_eb) hze h3
        · simp only [arcF, dif_pos hgf]
          rw [Set.disjoint_right]
          intro z hzf hze
          have hze' : z ∈ arc_ab '' Set.Ioo 0 1 := by
            rcases hedge2 e hge with h | h
            · simpa [arcF, dif_neg hge, if_pos h] using hze
            · have hne1 : e.val ≠ (a, b) := by rw [h]; intro he; exact hab (congrArg Prod.fst he).symm
              simpa [arcF, dif_neg hge, if_neg hne1, revArc_image_Ioo] using hze
          have hne_ea : (⟨f.val, f.2.1, hgf⟩ : Edge G) ≠ ea := by
            intro heq
            have hv : f.val = ea.val := congrArg Subtype.val heq
            rcases hea with h | h
            · have hv2 : f.val.2 = v := by rw [hv, h]
              exact hF_iso f.val.1 (hv2 ▸ f.2.2.symm)
            · have hv1 : f.val.1 = v := by rw [hv, h]
              exact hF_iso f.val.2 (hv1 ▸ f.2.2)
          have hne_eb : (⟨f.val, f.2.1, hgf⟩ : Edge G) ≠ eb := by
            intro heq
            have hv : f.val = eb.val := congrArg Subtype.val heq
            rcases heb with h | h
            · have hv1 : f.val.1 = v := by rw [hv, h]
              exact hF_iso f.val.2 (hv1 ▸ f.2.2)
            · have hv2 : f.val.2 = v := by rw [hv, h]
              exact hF_iso f.val.1 (hv2 ▸ f.2.2.symm)
          rcases hab_img_sub hze' with (h1 | h2) | h3
          · exact Set.disjoint_left.mp (harc_disj ⟨f.val, f.2.1, hgf⟩ ea hne_ea) hzf h1
          · rw [Set.mem_singleton_iff] at h2; subst h2; exact harc_v ⟨f.val, f.2.1, hgf⟩ v hzf
          · exact Set.disjoint_left.mp (harc_disj ⟨f.val, f.2.1, hgf⟩ eb hne_eb) hzf h3
        · exfalso
          rcases hedge2 e hge with he | he <;> rcases hedge2 f hgf with hf | hf
          · exact hef (Subtype.ext (he.trans hf.symm))
          · have h1 := e.2.1; have h2 := f.2.1; rw [he] at h1; rw [hf] at h2; exact lt_asymm h1 h2
          · have h1 := e.2.1; have h2 := f.2.1; rw [he] at h1; rw [hf] at h2; exact lt_asymm h1 h2
          · exact hef (Subtype.ext (he.trans hf.symm))
  · -- Case |N| = 3: N = {a, b, c}
    obtain ⟨a, b, c, hab, hca', hbc, hNeq⟩ := Finset.card_eq_three.mp h3
    have hca : c ≠ a := hca'.symm
    have hva : G.Adj v a := (Finset.mem_filter.mp (hNeq ▸ Finset.mem_insert_self a {b, c})).2
    have hvb : G.Adj v b :=
      (Finset.mem_filter.mp (hNeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b {c}))).2
    have hvc : G.Adj v c :=
      (Finset.mem_filter.mp
        (hNeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))).2
    -- Compact base set D_base avoiding pos v
    let E_keep : Finset (Edge G) := Finset.univ.filter (fun e : Edge G => e.val.1 ≠ v ∧ e.val.2 ≠ v)
    let D_base : Set P :=
      (⋃ e ∈ E_keep, arc e '' Set.Icc 0 1) ∪ (⋃ w ∈ Finset.univ.erase v, {pos w})
    have hD_comp : IsCompact D_base :=
      (E_keep.finite_toSet.isCompact_biUnion (fun e _ =>
        isCompact_Icc.image_of_continuousOn (harc_prop e).1)).union
      ((Finset.univ.erase v).finite_toSet.isCompact_biUnion (fun _ _ => isCompact_singleton))
    have hp_not_D : pos v ∉ D_base := by
      rintro (hE | hW)
      · simp only [Set.mem_iUnion] at hE
        obtain ⟨e, heK, t, ht, heq⟩ := hE
        have heK' := (Finset.mem_filter.mp heK).2
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rw [(harc_prop e).2.2.1] at heq; exact heK'.1 (hpos_inj heq)
        · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
          · exact harc_v e v ⟨t, ⟨ht0, ht1⟩, heq⟩
          · rw [(harc_prop e).2.2.2] at heq; exact heK'.2 (hpos_inj heq)
      · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hW
        obtain ⟨w, hw, heq⟩ := hW
        exact (Finset.mem_erase.mp hw).1 (hpos_inj heq.symm)
    obtain ⟨r_base, hr_base, hr_base_le⟩ :=
      exists_pos_dist2_of_isCompact_not_mem hD_comp hp_not_D
    let r₂ : ℝ := r_base / 2
    let r₁ : ℝ := r₂ / 2
    have hr₂ : 0 < r₂ := by dsimp only [r₂]; linarith
    have hr₁ : 0 < r₁ := by dsimp only [r₁]; linarith
    have hr₁₂ : r₁ < r₂ := by dsimp only [r₁]; linarith
    have hD_far : ∀ z ∈ D_base, r₂ < dist2 (pos v) z := fun z hz => by
      have := hr_base_le z hz; dsimp only [r₂]; linarith
    have hfar_x : ∀ {x : Fin n}, x ≠ v → r₂ < dist2 (pos v) (pos x) := fun {x} hx =>
      hD_far (pos x) (Or.inr (Set.mem_iUnion₂.mpr ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩, rfl⟩))
    have hγₐ := orientedArc_props harc_prop hva
    have hγ_b := orientedArc_props harc_prop hvb
    have hγ_c := orientedArc_props harc_prop hvc
    obtain ⟨tₐ, htₐ0, htₐ1, heq_a, hgt_a⟩ :=
      exists_last_exit_time hr₂ hγₐ.1 hγₐ.2.2.1 hγₐ.2.2.2 (hfar_x hva.ne.symm)
    obtain ⟨t_b, ht_b0, ht_b1, heq_b, hgt_b⟩ :=
      exists_last_exit_time hr₂ hγ_b.1 hγ_b.2.2.1 hγ_b.2.2.2 (hfar_x hvb.ne.symm)
    obtain ⟨t_c, ht_c0, ht_c1, heq_c, hgt_c⟩ :=
      exists_last_exit_time hr₂ hγ_c.1 hγ_c.2.2.1 hγ_c.2.2.2 (hfar_x hvc.ne.symm)
    let u₁ := smul2 (1 / r₂) (sub2 (orientedArc arc v a hva tₐ) (pos v))
    let u₂ := smul2 (1 / r₂) (sub2 (orientedArc arc v b hvb t_b) (pos v))
    let u₃ := smul2 (1 / r₂) (sub2 (orientedArc arc v c hvc t_c) (pos v))
    have hu₁ : norm2 u₁ = 1 := by
      rw [norm2_smul, abs_of_pos (div_pos one_pos hr₂)]
      have : norm2 (sub2 (orientedArc arc v a hva tₐ) (pos v)) = r₂ := by
        rw [← dist2, dist2_comm, heq_a]
      rw [this]; field_simp
    have hu₂ : norm2 u₂ = 1 := by
      rw [norm2_smul, abs_of_pos (div_pos one_pos hr₂)]
      have : norm2 (sub2 (orientedArc arc v b hvb t_b) (pos v)) = r₂ := by
        rw [← dist2, dist2_comm, heq_b]
      rw [this]; field_simp
    have hu₃ : norm2 u₃ = 1 := by
      rw [norm2_smul, abs_of_pos (div_pos one_pos hr₂)]
      have : norm2 (sub2 (orientedArc arc v c hvc t_c) (pos v)) = r₂ := by
        rw [← dist2, dist2_comm, heq_c]
      rw [this]; field_simp
    have hu_ne : ∀ {x y : Fin n} (hvx : G.Adj v x) (hvy : G.Adj v y) {tx ty : ℝ},
        x ≠ y → tx ∈ Set.Ioo (0 : ℝ) 1 → ty ∈ Set.Ioo (0 : ℝ) 1 →
        smul2 (1 / r₂) (sub2 (orientedArc arc v x hvx tx) (pos v)) ≠
          smul2 (1 / r₂) (sub2 (orientedArc arc v y hvy ty) (pos v)) := by
      intro x y hvx hvy tx ty hxy htx hty heq
      have hpt : orientedArc arc v x hvx tx = orientedArc arc v y hvy ty := by
        have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        simp only [smul2, sub2] at h1 h2
        have hne0 : (1 / r₂ : ℝ) ≠ 0 := div_ne_zero one_ne_zero (ne_of_gt hr₂)
        exact Prod.ext (by linarith [mul_left_cancel₀ hne0 h1]) (by linarith [mul_left_cancel₀ hne0 h2])
      obtain ⟨ex, hex, hix⟩ := orientedArc_image_Ioo arc hvx
      obtain ⟨ey, hey, hiy⟩ := orientedArc_image_Ioo arc hvy
      have hne_e : ex ≠ ey := by
        intro heq_e; subst heq_e
        rcases hex with hx | hx <;> rcases hey with hy | hy
        · exact hxy (congrArg Prod.snd (hx.symm.trans hy))
        · exact hvy.ne (congrArg Prod.fst (hx.symm.trans hy))
        · exact hvx.ne (congrArg Prod.fst (hx.symm.trans hy)).symm
        · exact hxy (congrArg Prod.fst (hx.symm.trans hy))
      exact Set.disjoint_left.mp (harc_disj ex ey hne_e)
        (by rw [← hix]; exact ⟨tx, htx, rfl⟩)
        (by rw [← hiy]; exact ⟨ty, hty, hpt.symm⟩)
    have hΔ_ne : cross2 (sub2 u₂ u₁) (sub2 u₃ u₁) ≠ 0 :=
      noncollinear_unit_circle hu₁ hu₂ hu₃
        (hu_ne hva hvb hab ⟨htₐ0, htₐ1⟩ ⟨ht_b0, ht_b1⟩)
        (hu_ne hvb hvc hbc ⟨ht_b0, ht_b1⟩ ⟨ht_c0, ht_c1⟩)
        (hu_ne hvc hva hca ⟨ht_c0, ht_c1⟩ ⟨htₐ0, htₐ1⟩)
    rcases lt_or_gt_of_ne hΔ_ne with hneg | hpos
    · -- Swap b and c to make orientation counter-clockwise!
      have hNeq' : U.filter (G.Adj v) = {a, c, b} := by
        change N = {a, c, b}
        rw [hNeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hpos' : 0 < cross2 (sub2 u₃ u₁) (sub2 u₂ u₁) := by
        have : cross2 (sub2 u₃ u₁) (sub2 u₂ u₁) = -cross2 (sub2 u₂ u₁) (sub2 u₃ u₁) := by
          unfold cross2 sub2; ring
        linarith
      exact case_three_ccw pos hpos_inj arc harc_prop harc_v harc_disj hNeq'
        hca' hbc.symm hab.symm hva hvc hvb r₁ r₂ tₐ t_c t_b hr₁ hr₁₂
        htₐ0 htₐ1 ht_c0 ht_c1 ht_b0 ht_b1 hD_far heq_a hgt_a heq_c hgt_c heq_b hgt_b hpos'
    · exact case_three_ccw pos hpos_inj arc harc_prop harc_v harc_disj hNeq
        hab hbc hca hva hvb hvc r₁ r₂ tₐ t_b t_c hr₁ hr₁₂
        htₐ0 htₐ1 ht_b0 ht_b1 ht_c0 ht_c1 hD_far heq_a hgt_a heq_b hgt_b heq_c hgt_c hpos

