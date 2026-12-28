import OMAStatements.S_mo_393590
open OMA.S_mo_393590

namespace AmenAut

variable {G A σ : Type} [Group G]

/-! ## Definitions -/

def Near (Z : Subgroup G) (g : G) (B : Set G) (x : G) : Prop :=
  ∃ z ∈ Z, ∃ b ∈ B, x = g * z * b

def Bdd (f : G → ℝ) : Prop := ∃ C : ℝ, ∀ g, |f g| ≤ C

structure IsMean (H : Subgroup G) (m : (G → ℝ) → ℝ) : Prop where
  add : ∀ f g, Bdd f → Bdd g → m (fun x => f x + g x) = m f + m g
  smul : ∀ (c : ℝ) f, Bdd f → m (fun x => c * f x) = c * m f
  nonneg : ∀ f, Bdd f → (∀ x ∈ H, 0 ≤ f x) → 0 ≤ m f
  one : m (fun _ => 1) = 1
  inv : ∀ y ∈ H, ∀ f, Bdd f → m (fun g => f (g * y)) = m f

noncomputable def ind (E : Set G) : G → ℝ := E.indicator (fun _ => 1)

def Null (m : (G → ℝ) → ℝ) (E : Set G) : Prop := m (ind E) = 0

def Mult (e : A → G) (H Z : Subgroup G) (S : Set (List A)) : Prop :=
  ∀ B : Set G, B.Finite → ∃ C : ℕ, ∀ g ∈ H, {w | w ∈ S ∧ Near Z g B (wordVal e w)}.encard ≤ C

def Fel (e : A → G) (H Z : Subgroup G) (S : Set (List A)) : Prop :=
  ∀ B : Set G, B.Finite → ∃ K : Set G, K.Finite ∧ ∀ g ∈ H, ∀ u ∈ S, ∀ v ∈ S,
    Near Z g B (wordVal e u) → Near Z g B (wordVal e v) →
      ∀ t : ℕ, (wordVal e (u.take t))⁻¹ * wordVal e (v.take t) ∈ K

/-- All prefixes of words of S. -/
def Pref (S : Set (List A)) : Set (List A) := {p | ∃ q, p ++ q ∈ S}

def DepAt (e : A → G) (M : DFA A σ) (Z : Subgroup G) (v : List A) (t : σ) : Prop :=
  ∃ (y x : List A) (a : ℕ), 0 < a ∧ x ≠ [] ∧ M.eval (v ++ y) = t ∧ M.evalFrom t x = t ∧
    wordVal e (v ++ y) * wordVal e x ^ a * (wordVal e (v ++ y))⁻¹ ∈ Z

structure Stage (e : A → G) (M : DFA A σ) (H Z : Subgroup G) (S : Language A) (i : ℕ) : Prop where
  hfin : H.FiniteIndex
  hZH : Z ≤ H
  hcent : ∀ z ∈ Z, ∀ h ∈ H, z * h = h * z
  reg : S.IsRegular
  mult : Mult e H Z S
  fel : Fel e H Z S
  pre : ∀ v ∈ S, ∃ q, v ++ q ∈ M.accepts
  dep : ∀ v ∈ S, ∃ D : Finset σ, D.card = i ∧ ∀ t ∈ D, DepAt e M Z v t
  cov : ∃ m, IsMean H m ∧ ∃ B : Set G, B.Finite ∧
    Null m {g | g ∈ H ∧ ¬ ∃ w ∈ S, Near Z g B (wordVal e w)}

/-! ## Part 1: means (helper 1) -/

theorem h1_ind_mem {E : Set G} {x : G} (h : x ∈ E) : ind E x = 1 := by
  simp [ind, h]

theorem h1_ind_not_mem {E : Set G} {x : G} (h : x ∉ E) : ind E x = 0 := by
  simp [ind, h]

theorem h1_ind_nonneg (E : Set G) (x : G) : 0 ≤ ind E x := by
  by_cases h : x ∈ E
  · rw [h1_ind_mem h]; exact zero_le_one
  · rw [h1_ind_not_mem h]

theorem h1_ind_le_one (E : Set G) (x : G) : ind E x ≤ 1 := by
  by_cases h : x ∈ E
  · rw [h1_ind_mem h]
  · rw [h1_ind_not_mem h]; exact zero_le_one

theorem h1_bdd_ind (E : Set G) : Bdd (ind E) :=
  ⟨1, fun g => by rw [abs_of_nonneg (h1_ind_nonneg E g)]; exact h1_ind_le_one E g⟩

theorem h1_bdd_const (c : ℝ) : Bdd (fun _ : G => c) := ⟨|c|, fun _ => le_rfl⟩

theorem h1_bdd_add {f g : G → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x + g x) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem h1_bdd_mul {f g : G → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C * D, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

theorem h1_bdd_trans {f : G → ℝ} (hf : Bdd f) (y : G) : Bdd (fun x => f (x * y)) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun x => hC _⟩

theorem h1_bdd_sum {ι : Type} (s : Finset ι) {f : ι → G → ℝ} (hf : ∀ i ∈ s, Bdd (f i)) :
    Bdd (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h1_bdd_const (G := G) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact h1_bdd_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem h1_zero {H : Subgroup G} {m} (hm : IsMean H m) : m (fun _ => 0) = 0 := by
  have h := hm.smul 0 (fun _ => 1) (h1_bdd_const 1)
  simpa using h

theorem h1_mono {H : Subgroup G} {m} (hm : IsMean H m) {f g : G → ℝ} (hf : Bdd f) (hg : Bdd g)
    (h : ∀ x ∈ H, f x ≤ g x) : m f ≤ m g := by
  have hf' : Bdd (fun x => (-1 : ℝ) * f x) := h1_bdd_mul (h1_bdd_const _) hf
  have h1 := hm.nonneg (fun x => g x + (-1 : ℝ) * f x) (h1_bdd_add hg hf')
    (fun x hx => by have := h x hx; linarith)
  rw [hm.add _ _ hg hf', hm.smul _ _ hf] at h1
  linarith

theorem h1_sum {H : Subgroup G} {m} (hm : IsMean H m) {ι : Type} (s : Finset ι) {f : ι → G → ℝ}
    (hf : ∀ i ∈ s, Bdd (f i)) : m (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h1_zero hm
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs : ∀ i ∈ s, Bdd (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hm.add _ _ (hf a (Finset.mem_insert_self _ _)) (h1_bdd_sum s hs), ih hs]

theorem h1_ind_m_nonneg {H : Subgroup G} {m} (hm : IsMean H m) (E : Set G) : 0 ≤ m (ind E) :=
  hm.nonneg _ (h1_bdd_ind E) (fun x _ => h1_ind_nonneg E x)

/-- A function bounded by a multiple of the indicator of a null set has mean zero. -/
theorem h1_dom {H : Subgroup G} {m} (hm : IsMean H m) {f : G → ℝ} (hf : Bdd f) {E : Set G}
    (hE : Null m E) (C : ℝ) (h : ∀ x ∈ H, |f x| ≤ C * ind E x) : m f = 0 := by
  have hb (c : ℝ) : Bdd (fun x => c * ind E x) := h1_bdd_mul (h1_bdd_const _) (h1_bdd_ind E)
  have h0 (c : ℝ) : m (fun x => c * ind E x) = 0 := by
    rw [hm.smul _ _ (h1_bdd_ind E), hE, mul_zero]
  have h1 := h1_mono hm hf (hb C) (fun x hx => (le_abs_self _).trans (h x hx))
  have h2 := h1_mono hm (hb (-C)) hf (fun x hx => by have := (abs_le.mp (h x hx)).1; linarith)
  rw [h0] at h1 h2
  exact le_antisymm h1 h2

/-- Average of f over the inverse of the finite set F. -/
noncomputable def h1_avg (F : Finset G) (f : G → ℝ) : ℝ := (∑ x ∈ F, f x⁻¹) / F.card

theorem h1_avg_bdd {F : Finset G} (hF : F.Nonempty) {f : G → ℝ} {C : ℝ} (hC : ∀ g, |f g| ≤ C) :
    |h1_avg F f| ≤ C := by
  have hc : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  rw [h1_avg, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul F _ C fun x _ => hC _).trans ?_
  rw [nsmul_eq_mul, mul_comm]

theorem h1_avg_trans {F : Finset G} (hF : F.Nonempty) {f : G → ℝ} {C : ℝ} (hC : ∀ g, |f g| ≤ C)
    {y : G} {ε : ℝ}
    (h : ((((fun x => y⁻¹ * x) '' (F : Set G)) \ (F : Set G)).ncard : ℝ) ≤ ε * F.card) :
    |h1_avg F (fun g => f (g * y)) - h1_avg F f| ≤ 2 * C * ε := by
  classical
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1)
  have hc : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  let F' : Finset G := F.image fun x => y⁻¹ * x
  have hinj : Function.Injective fun x : G => y⁻¹ * x := mul_right_injective _
  have hcard : F'.card = F.card := Finset.card_image_of_injective _ hinj
  have h1 : ((F' \ F).card : ℝ) ≤ ε * F.card := by
    rw [← Finset.coe_image, ← Finset.coe_sdiff, Set.ncard_coe_finset] at h
    exact h
  have h2 : ((F \ F').card : ℝ) ≤ ε * F.card := by
    rw [Finset.card_sdiff_comm hcard.symm]; exact h1
  have h3 : ∑ x ∈ F, f (x⁻¹ * y) = ∑ x ∈ F', f x⁻¹ := by
    rw [Finset.sum_image fun a _ b _ hab => hinj hab]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  have h4 (s : Finset G) : |∑ x ∈ s, f x⁻¹| ≤ C * s.card := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul s _ C fun x _ => hC _).trans ?_
    rw [nsmul_eq_mul, mul_comm]
  rw [h1_avg, h1_avg, ← sub_div, h3, ← Finset.sum_sdiff_sub_sum_sdiff, abs_div, abs_of_pos hc,
    div_le_iff₀ hc]
  refine (abs_sub _ _).trans ?_
  have h5 := h4 (F' \ F)
  have h6 := h4 (F \ F')
  have h7 := mul_le_mul_of_nonneg_left h1 hC0
  have h8 := mul_le_mul_of_nonneg_left h2 hC0
  linarith

theorem exists_mean (h : IsAmenable G) : ∃ m, IsMean (⊤ : Subgroup G) m := by
  classical
  have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  choose F hF hFol using fun i : Finset G × ℕ => h i.1 (1 / ((i.2 : ℝ) + 1)) (hpos i.2)
  let U : Ultrafilter (Finset G × ℕ) := Ultrafilter.of Filter.atTop
  have hU : (U : Filter (Finset G × ℕ)) ≤ Filter.atTop := Ultrafilter.of_le _
  let m (f : G → ℝ) : ℝ := Filter.limUnder (U : Filter (Finset G × ℕ)) fun i => h1_avg (F i) f
  have hm {f : G → ℝ} (hf : Bdd f) :
      Filter.Tendsto (fun i => h1_avg (F i) f) (U : Filter (Finset G × ℕ)) (nhds (m f)) := by
    obtain ⟨C, hC⟩ := hf
    refine tendsto_nhds_limUnder ?_
    obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds
      (U.map fun i => h1_avg (F i) f) (by
        rw [Filter.le_principal_iff]
        refine Filter.mem_map.mpr (Filter.univ_mem' fun i => ?_)
        exact abs_le.mp (h1_avg_bdd (hF i) hC))
    exact ⟨x, hx⟩
  refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g hf hg
    refine tendsto_nhds_unique (hm (h1_bdd_add hf hg)) (((hm hf).add (hm hg)).congr fun i => ?_)
    simp only [h1_avg, Finset.sum_add_distrib, add_div]
  · intro c f hf
    refine tendsto_nhds_unique (hm (h1_bdd_mul (h1_bdd_const c) hf))
      (((hm hf).const_mul c).congr fun i => ?_)
    simp only [h1_avg, ← Finset.mul_sum, mul_div_assoc]
  · intro f hf h0
    refine ge_of_tendsto' (hm hf) fun i => ?_
    exact div_nonneg (Finset.sum_nonneg fun x _ => h0 _ (Subgroup.mem_top _)) (Nat.cast_nonneg _)
  · refine tendsto_nhds_unique (hm (h1_bdd_const 1)) (tendsto_const_nhds.congr fun i => ?_)
    have hc : ((F i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hF i).card_pos.ne'
    simp [h1_avg, hc]
  · intro y _ f hf
    refine sub_eq_zero.mp (tendsto_nhds_unique ((hm (h1_bdd_trans hf y)).sub (hm hf)) ?_)
    obtain ⟨C, hC⟩ := hf
    have h1 : Filter.Tendsto (fun i : Finset G × ℕ => 2 * C * (1 / ((i.2 : ℝ) + 1)))
        (U : Filter (Finset G × ℕ)) (nhds 0) := by
      have h2 : Filter.Tendsto (fun i : Finset G × ℕ => i.2) Filter.atTop Filter.atTop := by
        rw [← Filter.prod_atTop_atTop_eq]
        exact Filter.tendsto_snd
      have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (h2.mono_left hU)
      simpa using h3.const_mul (2 * C)
    refine squeeze_zero_norm' ?_ h1
    have h4 : ∀ᶠ i : Finset G × ℕ in U, ({y⁻¹}, 0) ≤ i := hU (Filter.eventually_ge_atTop _)
    filter_upwards [h4] with i hi
    rw [Real.norm_eq_abs]
    exact h1_avg_trans (hF i) hC (hFol i y⁻¹ (hi.1 (Finset.mem_singleton_self _)))

theorem Null.mono {H : Subgroup G} {m} (hm : IsMean H m) {E E' : Set G}
    (h : ∀ g ∈ H, g ∈ E → g ∈ E') (hE : Null m E') : Null m E := by
  refine h1_dom hm (h1_bdd_ind E) hE 1 (fun x hx => ?_)
  rw [abs_of_nonneg (h1_ind_nonneg E x), one_mul]
  by_cases hxE : x ∈ E
  · rw [h1_ind_mem hxE, h1_ind_mem (h x hx hxE)]
  · rw [h1_ind_not_mem hxE]; exact h1_ind_nonneg _ _

theorem Null.union {H : Subgroup G} {m} (hm : IsMean H m) {E E' : Set G}
    (h : Null m E) (h' : Null m E') : Null m (E ∪ E') := by
  have h1 := h1_mono hm (h1_bdd_ind (E ∪ E')) (h1_bdd_add (h1_bdd_ind E) (h1_bdd_ind E'))
    (fun x _ => by
      have h1 := h1_ind_nonneg E x
      have h2 := h1_ind_nonneg E' x
      by_cases hx : x ∈ E ∪ E'
      · rw [h1_ind_mem hx]
        rcases hx with hx | hx <;> rw [h1_ind_mem hx] <;> linarith
      · rw [h1_ind_not_mem hx]; linarith)
  rw [hm.add _ _ (h1_bdd_ind E) (h1_bdd_ind E'), h, h', add_zero] at h1
  exact le_antisymm h1 (h1_ind_m_nonneg hm _)

theorem h1_null_empty {H : Subgroup G} {m} (hm : IsMean H m) : Null m (∅ : Set G) := by
  have : ind (∅ : Set G) = fun _ => 0 := funext fun x => h1_ind_not_mem (Set.notMem_empty x)
  rw [Null, this]
  exact h1_zero hm

theorem Null.biUnion {H : Subgroup G} {m} (hm : IsMean H m) {ι : Type} {s : Set ι} (hs : s.Finite)
    {E : ι → Set G} (h : ∀ i ∈ s, Null m (E i)) : Null m (⋃ i ∈ s, E i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using h1_null_empty hm
  | insert _ _ ih =>
    rw [Set.biUnion_insert]
    exact Null.union hm (h _ (Set.mem_insert _ _)) (ih fun i hi => h i (Set.mem_insert_of_mem _ hi))

theorem Null.translate {H : Subgroup G} {m} (hm : IsMean H m) {E : Set G} (h : Null m E)
    {y : G} (hy : y ∈ H) : Null m {g | g * y ∈ E} :=
  (hm.inv y hy (ind E) (h1_bdd_ind E)).trans h

theorem Null.exists_not_mem {H : Subgroup G} {m} (hm : IsMean H m) {E : Set G} (h : Null m E) :
    ∃ g ∈ H, g ∉ E := by
  by_contra hc
  push Not at hc
  have h1 := h1_mono hm (h1_bdd_const 1) (h1_bdd_ind E) (fun x hx => by rw [h1_ind_mem (hc x hx)])
  rw [hm.one, h] at h1
  linarith

/-- Restrict a mean to an almost invariant set of positive mean: m' f = m (f * ind W) / m (ind W). -/
theorem restrict_mean {H H' : Subgroup G} {m} (hm : IsMean H m) (hH : H' ≤ H) {W : Set G}
    (hW : W ⊆ H') (hpos : ¬ Null m W) (hinv : ∀ y ∈ H', Null m {g | g ∈ W ∧ g * y ∉ W}) :
    ∃ m', IsMean H' m' ∧ (∀ E, Null m E → Null m' E) ∧ Null m' Wᶜ := by
  have hb {f : G → ℝ} (hf : Bdd f) : Bdd (fun x => f x * ind W x) := h1_bdd_mul hf (h1_bdd_ind W)
  have hW0 : 0 < m (ind W) := lt_of_le_of_ne (h1_ind_m_nonneg hm W) (Ne.symm hpos)
  refine ⟨fun f => m (fun x => f x * ind W x) / m (ind W), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro f g hf hg
    simp only [add_mul]
    rw [hm.add _ _ (hb hf) (hb hg), add_div]
  · intro c f hf
    simp only [mul_assoc]
    rw [hm.smul c _ (hb hf), mul_div_assoc]
  · intro f hf h
    refine div_nonneg (hm.nonneg _ (hb hf) fun x _ => ?_) hW0.le
    by_cases hx : x ∈ W
    · exact mul_nonneg (h x (hW hx)) (h1_ind_nonneg _ _)
    · rw [h1_ind_not_mem hx, mul_zero]
  · simp only [one_mul]
    exact div_self hW0.ne'
  · intro y hy f hf
    congr 1
    rw [← hm.inv y (hH hy) _ (hb hf)]
    have hn1 := hinv y hy
    have hn2 := Null.translate hm (hinv y⁻¹ (H'.inv_mem hy)) (hH hy)
    have hn := Null.union hm hn1 hn2
    obtain ⟨C, hC⟩ := hf
    have hf : Bdd f := ⟨C, hC⟩
    have hb1 : Bdd (fun x => f (x * y) * ind W (x * y)) := h1_bdd_trans (hb hf) y
    have hb2 : Bdd (fun x => f (x * y) * ind W x) := hb (h1_bdd_trans hf y)
    have hb3 : Bdd (fun x => (-1 : ℝ) * (f (x * y) * ind W (x * y))) :=
      h1_bdd_mul (h1_bdd_const _) hb1
    have h0 : m (fun x => f (x * y) * ind W x + (-1 : ℝ) * (f (x * y) * ind W (x * y))) = 0 := by
      refine h1_dom hm (h1_bdd_add hb2 hb3) hn C (fun x _ => ?_)
      have hfx := hC (x * y)
      have hC0 : 0 ≤ C := (abs_nonneg _).trans hfx
      by_cases h1 : x ∈ W <;> by_cases h2 : x * y ∈ W
      · rw [h1_ind_mem h1, h1_ind_mem h2]
        have : f (x * y) * 1 + -1 * (f (x * y) * 1) = 0 := by ring
        rw [this, abs_zero]
        exact mul_nonneg hC0 (h1_ind_nonneg _ _)
      · have h3 : x ∈ {g | g ∈ W ∧ g * y ∉ W} ∪ {g | g * y ∈ {g | g ∈ W ∧ g * y⁻¹ ∉ W}} :=
          Or.inl ⟨h1, h2⟩
        rw [h1_ind_mem h1, h1_ind_not_mem h2, h1_ind_mem h3]
        simpa using hfx
      · have h3 : x ∈ {g | g ∈ W ∧ g * y ∉ W} ∪ {g | g * y ∈ {g | g ∈ W ∧ g * y⁻¹ ∉ W}} :=
          Or.inr ⟨h2, by simpa using h1⟩
        rw [h1_ind_not_mem h1, h1_ind_mem h2, h1_ind_mem h3]
        simpa using hfx
      · rw [h1_ind_not_mem h1, h1_ind_not_mem h2]
        simpa using mul_nonneg hC0 (h1_ind_nonneg _ _)
    rw [hm.add _ _ hb2 hb3, hm.smul _ _ hb1] at h0
    linarith
  · intro E hE
    have : m (fun x => ind E x * ind W x) = 0 := by
      refine h1_dom hm (hb (h1_bdd_ind E)) hE 1 (fun x _ => ?_)
      rw [abs_of_nonneg (mul_nonneg (h1_ind_nonneg _ _) (h1_ind_nonneg _ _)), one_mul]
      exact mul_le_of_le_one_right (h1_ind_nonneg _ _) (h1_ind_le_one _ _)
    change m (fun x => ind E x * ind W x) / m (ind W) = 0
    rw [this, zero_div]
  · have : (fun x => ind Wᶜ x * ind W x) = fun _ => 0 := by
      funext x
      by_cases hx : x ∈ W
      · rw [h1_ind_not_mem (Set.notMem_compl_iff.mpr hx), zero_mul]
      · rw [h1_ind_not_mem hx, mul_zero]
    change m (fun x => ind Wᶜ x * ind W x) / m (ind W) = 0
    rw [this, h1_zero hm, zero_div]

/-- Finitely many right translates g * r of H' cover H. -/
theorem inter_not_null {H H' : Subgroup G} {m} (hm : IsMean H m) (hH : H' ≤ H)
    (hfin : H'.FiniteIndex) {W : Set G} (hW : W ⊆ H) (hpos : ¬ Null m W)
    (hinv : ∀ y ∈ H, Null m {g | g ∈ W ∧ g * y ∉ W}) : ¬ Null m (W ∩ H') := by
  intro h0
  apply hpos
  have : Finite (G ⧸ H') := H'.finite_quotient_of_finiteIndex
  have hR : (Set.range (fun q : G ⧸ H' => q.out) ∩ H).Finite := (Set.finite_range _).inter_of_left _
  refine Null.mono hm ?_ (Null.biUnion hm hR (E := fun r => {g | g ∈ W ∧ g * r ∉ W} ∪
    {g | g * r ∈ W ∩ H'}) fun r hr => Null.union hm (hinv r hr.2) (Null.translate hm h0 hr.2))
  intro g hg hgW
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H' g⁻¹
  have hr : ((g⁻¹ : G) : G ⧸ H').out ∈ H := by
    rw [hh]; exact H.mul_mem (H.inv_mem hg) (hH h.2)
  refine Set.mem_biUnion (x := ((g⁻¹ : G) : G ⧸ H').out) ⟨⟨_, rfl⟩, hr⟩ ?_
  by_cases hc : g * ((g⁻¹ : G) : G ⧸ H').out ∈ W
  · refine Or.inr ⟨hc, ?_⟩
    rw [hh]
    simp
  · exact Or.inl ⟨hgW, hc⟩

/-- The translates x Z y = x y Z for y in H fill infinitely many disjoint left cosets of Z. -/
theorem coset_null {H Z : Subgroup G} {m} (hm : IsMean H m) (hH : H.FiniteIndex) (hZH : Z ≤ H)
    (hcent : ∀ z ∈ Z, ∀ h ∈ H, z * h = h * z) (hZ : ¬ Z.FiniteIndex) (x : G) :
    Null m {g | ∃ z ∈ Z, g = x * z} := by
  classical
  set E : Set G := {g | ∃ z ∈ Z, g = x * z} with hE
  have hinf : Infinite (H ⧸ Z.subgroupOf H) := by
    by_contra hc
    rw [not_infinite_iff_finite] at hc
    apply hZ
    refine ⟨?_⟩
    rw [← Subgroup.relIndex_mul_index hZH]
    refine mul_ne_zero ?_ hH.index_ne_zero
    exact Subgroup.index_ne_zero_of_finite (H := Z.subgroupOf H)
  have key (N : ℕ) : (N : ℝ) * m (ind E) ≤ 1 := by
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (H ⧸ Z.subgroupOf H) N
    have hb : ∀ q ∈ s, Bdd (fun g : G => ind E (g * (q.out : G))) :=
      fun q _ => h1_bdd_trans (h1_bdd_ind E) _
    have h1 := h1_mono hm (h1_bdd_sum s hb) (h1_bdd_const 1) (fun g _ => by
      have : ∑ q ∈ s, ind E (g * (q.out : G)) =
          ((s.filter fun q => g * (q.out : G) ∈ E).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : g * (q.out : G) ∈ E
        · rw [h1_ind_mem hq, if_pos hq, Nat.cast_one]
        · rw [h1_ind_not_mem hq, if_neg hq, Nat.cast_zero]
      rw [this]
      have : (s.filter fun q => g * (q.out : G) ∈ E).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro q hq q' hq'
        obtain ⟨z, hz, h⟩ := (Finset.mem_filter.mp hq).2
        obtain ⟨z', hz', h'⟩ := (Finset.mem_filter.mp hq').2
        rw [← q.out_eq, ← q'.out_eq]
        refine QuotientGroup.eq.mpr ?_
        rw [Subgroup.mem_subgroupOf]
        have : ((q.out⁻¹ * q'.out : H) : G) = z⁻¹ * z' := by
          have e : (q.out : G) = g⁻¹ * (x * z) := by rw [← h]; group
          have e' : (q'.out : G) = g⁻¹ * (x * z') := by rw [← h']; group
          rw [Subgroup.coe_mul, Subgroup.coe_inv, e, e']
          group
        rw [this]
        exact Z.mul_mem (Z.inv_mem hz) hz'
      exact_mod_cast this)
    rw [h1_sum hm s hb, hm.one, Finset.sum_congr rfl
      (fun q _ => hm.inv (q.out : G) q.out.2 (ind E) (h1_bdd_ind E)), Finset.sum_const, hs,
      nsmul_eq_mul] at h1
    exact h1
  refine le_antisymm ?_ (h1_ind_m_nonneg hm E)
  by_contra hc
  push Not at hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / m (ind E))
  have := key N
  rw [div_lt_iff₀ hc] at hN
  linarith

/-- Mass transport. X is a prefix-closed set of words in which every word has a child; psi moves by
elements of a finite subset Y of H along edges; fibres mod Z are bounded. Then for almost every g no
word over g Z has two children. -/
theorem transport [Fintype A] {H Z : Subgroup G} {m} (hm : IsMean H m) (hZH : Z ≤ H)
    (hcent : ∀ z ∈ Z, ∀ h ∈ H, z * h = h * z) (X : Set (List A)) (ψ : List A → G)
    (hψ : ∀ p, ψ p ∈ H) (Y : Set G) (hY : Y.Finite)
    (hstep : ∀ p a, p ++ [a] ∈ X → (ψ p)⁻¹ * ψ (p ++ [a]) ∈ Y)
    (hclosed : ∀ p a, p ++ [a] ∈ X → p ∈ X) (hchild : ∀ p ∈ X, ∃ a, p ++ [a] ∈ X)
    (C : ℕ) (hC : ∀ g ∈ H, {p | p ∈ X ∧ (ψ p)⁻¹ * g ∈ Z}.encard ≤ C) :
    Null m {g | g ∈ H ∧ ∃ p ∈ X, (ψ p)⁻¹ * g ∈ Z ∧
      ∃ a b, a ≠ b ∧ p ++ [a] ∈ X ∧ p ++ [b] ∈ X} := by
  classical
  set Bad : Set G := {g | g ∈ H ∧ ∃ p ∈ X, (ψ p)⁻¹ * g ∈ Z ∧
      ∃ a b, a ≠ b ∧ p ++ [a] ∈ X ∧ p ++ [b] ∈ X} with hBad
  have hC' (g : G) : {p | p ∈ X ∧ (ψ p)⁻¹ * g ∈ Z}.encard ≤ C := by
    by_cases hg : g ∈ H
    · exact hC g hg
    · have : {p | p ∈ X ∧ (ψ p)⁻¹ * g ∈ Z} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun p hp => hg ?_
        have := H.mul_mem (hψ p) (hZH hp.2)
        simpa using this
      rw [this, Set.encard_empty]
      exact bot_le
  have hfin (g : G) : {p | p ∈ X ∧ (ψ p)⁻¹ * g ∈ Z}.Finite :=
    Set.finite_of_encard_le_coe (hC' g)
  let T (g : G) : Finset (List A) := (hfin g).toFinset
  have hT (g : G) (p : List A) : p ∈ T g ↔ p ∈ X ∧ (ψ p)⁻¹ * g ∈ Z := by simp [T]
  have hTC (g : G) : (T g).card ≤ C := by
    have := hC' g
    rw [(hfin g).encard_eq_coe_toFinset_card] at this
    exact_mod_cast this
  let Y' : Finset G := hY.toFinset.filter (· ∈ H)
  let I : Finset (A × G) := Finset.univ ×ˢ Y'
  let F (i : A × G) (g : G) : ℝ :=
    (((T g).filter fun p => p ++ [i.1] ∈ X ∧ (ψ p)⁻¹ * ψ (p ++ [i.1]) = i.2).card : ℝ)
  have hF (i : A × G) : Bdd (F i) := by
    refine ⟨C, fun g => ?_⟩
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (hTC g))
  have hc : Bdd (fun g => ((T g).card : ℝ)) := by
    refine ⟨C, fun g => ?_⟩
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (hTC g)
  have hI (i : A × G) (hi : i ∈ I) : i.2 ∈ H :=
    (Finset.mem_filter.mp (Finset.mem_product.mp hi).2).2
  -- every node other than the root has one parent
  have up (g : G) : ∑ i ∈ I, F i (g * i.2⁻¹) ≤ ((T g).card : ℝ) := by
    change ∑ i ∈ I, (((T (g * i.2⁻¹)).filter
      fun p => p ++ [i.1] ∈ X ∧ (ψ p)⁻¹ * ψ (p ++ [i.1]) = i.2).card : ℝ) ≤ _
    rw [← Nat.cast_sum, ← Finset.card_sigma]
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun x => x.2 ++ [x.1.1]) ?_ ?_)
    · rintro ⟨⟨a, y⟩, p⟩ h
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter] at h
      obtain ⟨hi, h1, h2, h3⟩ := h
      have hy : y ∈ H := hI _ hi
      refine (hT _ _).mpr ⟨h2, ?_⟩
      have h4 := ((hT _ _).mp h1).2
      change (ψ (p ++ [a]))⁻¹ * g ∈ Z
      have h5 := hcent _ h4 y hy
      have h6 : ψ (p ++ [a]) = ψ p * y := by rw [← h3]; group
      have h7 : (ψ (p ++ [a]))⁻¹ * g = (ψ p)⁻¹ * (g * y⁻¹) := by
        rw [h6, mul_inv_rev, mul_assoc, inv_mul_eq_iff_eq_mul, ← h5]
        group
      rw [h7]
      exact h4
    · rintro ⟨⟨a, y⟩, p⟩ h ⟨⟨a', y'⟩, p'⟩ h' heq
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter] at h h'
      have h1 := List.append_inj' heq rfl
      obtain ⟨rfl, h2⟩ := h1
      obtain rfl : a = a' := by simpa using h2
      obtain rfl : y = y' := h.2.2.2.symm.trans h'.2.2.2
      rfl
  -- every node has a child, and a bad one has two
  have down (g : G) (hg : g ∈ H) : ((T g).card : ℝ) + ind Bad g ≤ ∑ i ∈ I, F i g := by
    let k (p : List A) : ℕ := (Finset.univ.filter fun a => p ++ [a] ∈ X).card
    have h1 : ∑ i ∈ I, F i g = ((∑ p ∈ T g, k p : ℕ) : ℝ) := by
      change ∑ i ∈ I, (((T g).filter
        fun p => p ++ [i.1] ∈ X ∧ (ψ p)⁻¹ * ψ (p ++ [i.1]) = i.2).card : ℝ) = _
      rw [← Nat.cast_sum]
      congr 1
      simp only [Finset.card_filter, k]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : p ++ [a] ∈ X
      · have : (ψ p)⁻¹ * ψ (p ++ [a]) ∈ Y' := by
          simp only [Y', Finset.mem_filter, Set.Finite.mem_toFinset]
          exact ⟨hstep p a ha, H.mul_mem (H.inv_mem (hψ p)) (hψ _)⟩
        simp [ha, this]
      · simp [ha]
    have hk (p : List A) (hp : p ∈ T g) : 1 ≤ k p := by
      obtain ⟨a, ha⟩ := hchild p ((hT _ _).mp hp).1
      exact Finset.card_pos.mpr ⟨a, by simpa using ha⟩
    rw [h1]
    by_cases hb : g ∈ Bad
    · rw [h1_ind_mem hb]
      obtain ⟨_, p, hp, hz, a, b, hab, ha, hb⟩ := hb
      have h2 : ∑ p ∈ T g, 1 < ∑ p ∈ T g, k p := by
        refine Finset.sum_lt_sum hk ⟨p, (hT _ _).mpr ⟨hp, hz⟩, ?_⟩
        exact Finset.one_lt_card.mpr ⟨a, by simpa using ha, b, by simpa using hb, hab⟩
      rw [Finset.sum_const, smul_eq_mul, mul_one] at h2
      exact_mod_cast h2
    · rw [h1_ind_not_mem hb, add_zero]
      have h2 : ∑ p ∈ T g, 1 ≤ ∑ p ∈ T g, k p := Finset.sum_le_sum hk
      rw [Finset.sum_const, smul_eq_mul, mul_one] at h2
      exact_mod_cast h2
  have hFt (i : A × G) : Bdd (fun g => F i (g * i.2⁻¹)) := h1_bdd_trans (hF i) _
  have e1 := h1_mono hm (h1_bdd_sum I fun i _ => hFt i) hc (fun g _ => up g)
  have e2 := h1_mono hm (h1_bdd_add hc (h1_bdd_ind Bad)) (h1_bdd_sum I fun i _ => hF i) down
  rw [h1_sum hm I (fun i _ => hFt i), Finset.sum_congr rfl
    (fun i hi => hm.inv i.2⁻¹ (H.inv_mem (hI i hi)) (F i) (hF i))] at e1
  rw [h1_sum hm I (fun i _ => hF i), hm.add _ _ hc (h1_bdd_ind Bad)] at e2
  exact le_antisymm (by linarith) (h1_ind_m_nonneg hm Bad)

/-! ## Part 2: automata (helper 2) -/

section Auto
variable {τ : Type}

/-- Infinitely many accepted continuations. -/
def Live (N : DFA A τ) (s : τ) : Prop := {q : List A | N.evalFrom s q ∈ N.accept}.Infinite

/-- Live with at most one live child. -/
def Good (N : DFA A τ) (s : τ) : Prop :=
  Live N s ∧ ∀ a b, Live N (N.step s a) → Live N (N.step s b) → a = b

open Classical in
noncomputable def nxt (N : DFA A τ) (s : τ) : τ :=
  if h : ∃ a, Live N (N.step s a) then N.step s h.choose else s

open Classical in
noncomputable def ray (N : DFA A τ) : τ → ℕ → List A
  | _, 0 => []
  | s, n + 1 => if h : ∃ a, Live N (N.step s a) then h.choose :: ray N (nxt N s) n else []

noncomputable def per (_N : DFA A τ) [Fintype τ] : ℕ := (Fintype.card τ).factorial

/-- The state lies on a cycle all of whose states have exactly one live child. -/
def Cyc [Fintype τ] (N : DFA A τ) (s : τ) : Prop :=
  (nxt N)^[per N] s = s ∧ ∀ i, Good N ((nxt N)^[i] s)

noncomputable def loop [Fintype τ] (N : DFA A τ) (s : τ) : List A := ray N s (per N)

def pw (x : List A) (n : ℕ) : List A := (List.replicate n x).flatten

/-- First entries into cyclic states. -/
def Entry [Fintype τ] (N : DFA A τ) (v : List A) : Prop :=
  Cyc N (N.eval v) ∧ ∀ u, u <+: v → u ≠ v → ¬ Cyc N (N.eval u)

/-- First entries whose loop, to the power n, points in the direction z. -/
def entryLang [Fintype τ] (e : A → G) (N : DFA A τ) (z : G) (n : ℕ) : Language A :=
  {v | Entry N v ∧ wordVal e v * wordVal e (loop N (N.eval v)) ^ n * (wordVal e v)⁻¹ = z}

variable [Fintype A] [Fintype τ] (N : DFA A τ)

theorem wordVal_append (e : A → G) (u w : List A) :
    wordVal e (u ++ w) = wordVal e u * wordVal e w := by
  simp [wordVal]

theorem h2_pw_zero (x : List A) : pw x 0 = [] := rfl

theorem h2_pw_succ (x : List A) (n : ℕ) : pw x (n + 1) = x ++ pw x n := by
  simp [pw, List.replicate_succ]

theorem h2_pw_length (x : List A) (n : ℕ) : (pw x n).length = n * x.length := by
  simp [pw]

theorem h2_eval_append (u w : List A) : N.eval (u ++ w) = N.evalFrom (N.eval u) w :=
  N.evalFrom_of_append N.start u w

theorem h2_evalFrom_pw {s : τ} {x : List A} (h : N.evalFrom s x = s) (n : ℕ) :
    N.evalFrom s (pw x n) = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [h2_pw_succ, DFA.evalFrom_of_append, h, ih]

theorem wordVal_pw (e : A → G) (x : List A) (n : ℕ) :
    wordVal e (pw x n) = wordVal e x ^ n := by
  induction n with
  | zero => simp [h2_pw_zero, wordVal]
  | succ n ih => rw [h2_pw_succ, wordVal_append, ih, pow_succ']

theorem live_of_step {s : τ} {a : A} (h : Live N (N.step s a)) : Live N s := by
  refine (Set.Infinite.image (f := List.cons a) (fun _ _ _ _ h => (List.cons.inj h).2) h).mono ?_
  rintro _ ⟨q, hq, rfl⟩
  exact hq

theorem live_child {s : τ} (h : Live N s) : ∃ a, Live N (N.step s a) := by
  by_contra hn
  refine h (((Set.finite_singleton ([] : List A)).union (Set.finite_iUnion fun a =>
    (Set.not_infinite.mp (fun h' => hn ⟨a, h'⟩)).image (List.cons a))).subset ?_)
  rintro (_ | ⟨a, q⟩) hq
  · exact Or.inl rfl
  · exact Or.inr (Set.mem_iUnion.mpr ⟨a, q, hq, rfl⟩)

/-- A long accepted continuation can be pumped. -/
theorem live_of_long {s : τ} {w : List A} (hw : N.evalFrom s w ∈ N.accept)
    (hlen : Fintype.card τ ≤ w.length) : Live N s := by
  obtain ⟨q, a, b, c, he, _, hb, ha, hq, hc⟩ := N.evalFrom_split hlen rfl
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => a ++ pw b n ++ c) ?_ ?_
  · intro m n hmn
    have h1 := congrArg List.length hmn
    have h2 : 0 < b.length := List.length_pos_iff.mpr hb
    simp only [List.length_append, h2_pw_length] at h1
    exact Nat.eq_of_mul_eq_mul_right h2 (by omega)
  · intro n
    change N.evalFrom s (a ++ pw b n ++ c) ∈ N.accept
    rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, ha, h2_evalFrom_pw N hq, hc]
    exact hw

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/mo-393590.R1.lean (via LTS Wiki)
theorem h2_short_path {s t : τ} (w : List A) (hw : N.evalFrom s w = t) :
    ∃ v : List A, v.length < Fintype.card τ ∧ N.evalFrom s v = t := by
  classical
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases hn : n < Fintype.card τ
    · exact ⟨w, h ▸ hn, hw⟩
    · obtain ⟨q, a, b, c, he, _, hb, ha, _, hc⟩ :=
        N.evalFrom_split (by omega) hw
      have hlt : (a ++ c).length < n := by
        have hlen := congrArg List.length he
        have hpos : 0 < b.length := List.length_pos_iff.mpr hb
        simp only [List.length_append] at hlen ⊢
        omega
      exact ih _ hlt (a ++ c) (by rwa [DFA.evalFrom_of_append, ha]) rfl

theorem short_ext {s : τ} (h : ∃ q, N.evalFrom s q ∈ N.accept) :
    ∃ q : List A, q.length < Fintype.card τ ∧ N.evalFrom s q ∈ N.accept := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨v, hv, he⟩ := h2_short_path N q rfl
  exact ⟨v, hv, he ▸ hq⟩

theorem h2_live_evalFrom {s : τ} {q : List A} (h : Live N (N.evalFrom s q)) : Live N s := by
  induction q generalizing s with
  | nil => exact h
  | cons a q ih => exact live_of_step N (ih h)

theorem h2_ray_succ {s : τ} (h : Live N s) : ∃ a, Live N (N.step s a) ∧ nxt N s = N.step s a ∧
    ∀ n, ray N s (n + 1) = a :: ray N (nxt N s) n := by
  have h' := live_child N h
  refine ⟨h'.choose, h'.choose_spec, ?_, fun n => ?_⟩
  · rw [nxt, dif_pos h']
  · rw [ray, dif_pos h']

theorem h2_live_nxt {s : τ} (h : Live N s) : Live N (nxt N s) := by
  obtain ⟨a, ha, he, _⟩ := h2_ray_succ N h
  rwa [he]

theorem h2_ray_length {s : τ} (h : Live N s) (n : ℕ) : (ray N s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a, ha, he, hr⟩ := h2_ray_succ N h
    rw [hr, List.length_cons, ih (h2_live_nxt N h)]

theorem ray_length {s : τ} (h : ∀ i, Good N ((nxt N)^[i] s)) (n : ℕ) : (ray N s n).length = n :=
  h2_ray_length N (h 0).1 n

theorem h2_ray_eval {s : τ} (h : Live N s) (n : ℕ) :
    N.evalFrom s (ray N s n) = (nxt N)^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a, ha, he, hr⟩ := h2_ray_succ N h
    rw [hr, DFA.evalFrom_cons, ← he, ih (h2_live_nxt N h), Function.iterate_succ_apply]

theorem ray_eval {s : τ} (h : ∀ i, Good N ((nxt N)^[i] s)) (n : ℕ) :
    N.evalFrom s (ray N s n) = (nxt N)^[n] s :=
  h2_ray_eval N (h 0).1 n

theorem h2_ray_add {s : τ} (h : Live N s) (a b : ℕ) :
    ray N s (a + b) = ray N s a ++ ray N ((nxt N)^[a] s) b := by
  induction a generalizing s with
  | zero => simp [ray]
  | succ a ih =>
    obtain ⟨c, hc, he, hr⟩ := h2_ray_succ N h
    rw [Nat.succ_add, hr, hr, ih (h2_live_nxt N h), Function.iterate_succ_apply, List.cons_append]

theorem ray_add {s : τ} (h : ∀ i, Good N ((nxt N)^[i] s)) (a b : ℕ) :
    ray N s (a + b) = ray N s a ++ ray N ((nxt N)^[a] s) b :=
  h2_ray_add N (h 0).1 a b

theorem per_pos : 0 < per N := Nat.factorial_pos _

theorem cyc_nxt {s : τ} (h : Cyc N s) (i : ℕ) : Cyc N ((nxt N)^[i] s) := by
  refine ⟨?_, fun j => ?_⟩
  · rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, h.1]
  · rw [← Function.iterate_add_apply]
    exact h.2 _

theorem loop_eval {s : τ} (h : Cyc N s) : N.evalFrom s (loop N s) = s := by
  rw [loop, ray_eval N h.2, h.1]

theorem loop_pw {s : τ} (h : Cyc N s) (n : ℕ) : pw (loop N s) n = ray N s (per N * n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [h2_pw_succ, ih, Nat.mul_succ, add_comm, ray_add N h.2, h.1, loop]

/-- ray s j ++ loop (state after j) = loop s ++ ray s j. -/
theorem loop_conj (e : A → G) {s : τ} (h : Cyc N s) (j n : ℕ) :
    wordVal e (ray N s j) * wordVal e (loop N ((nxt N)^[j] s)) ^ n * (wordVal e (ray N s j))⁻¹ =
      wordVal e (loop N s) ^ n := by
  have h1 : ray N s j ++ loop N ((nxt N)^[j] s) = loop N s ++ ray N s j := by
    have h2 := ray_add N h.2 (per N) j
    rw [h.1] at h2
    rw [loop, ← ray_add N h.2, add_comm, h2, loop]
  have h3 := congrArg (wordVal e) h1
  rw [wordVal_append, wordVal_append] at h3
  rw [← conj_pow, h3, mul_inv_cancel_right]

theorem h2_orbit (f : τ → τ) (s : τ) :
    (∀ m, Fintype.card τ ≤ m → f^[(Fintype.card τ).factorial + m] s = f^[m] s) ∧
      ∀ m, ∃ m' ≤ Fintype.card τ, f^[m] s = f^[m'] s := by
  obtain ⟨a, k, hk, hak, he⟩ : ∃ a k, 0 < k ∧ a + k ≤ Fintype.card τ ∧ f^[k + a] s = f^[a] s := by
    obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card τ + 1) => f^[(i : ℕ)] s) (by simp)
    have hne : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
    have hx := x.2
    have hy := y.2
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x, y - x, by omega, by omega, by rw [Nat.sub_add_cancel h.le, he]⟩
    · exact ⟨y, x - y, by omega, by omega, by rw [Nat.sub_add_cancel h.le, he]⟩
  have hs : ∀ m, a ≤ m → f^[k + m] s = f^[m] s := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [show k + (d + a) = d + (k + a) by omega, Function.iterate_add_apply, he,
      ← Function.iterate_add_apply]
  constructor
  · intro m hm
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk (show k ≤ Fintype.card τ by omega)
    rw [hc]
    clear hc
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Nat.mul_succ, show k * c + k + m = k + (k * c + m) by omega, hs _ (by omega), ih]
  · intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m ≤ Fintype.card τ
      · exact ⟨m, hm, rfl⟩
      · obtain ⟨m', hm', h⟩ := ih (m - k) (by omega)
        refine ⟨m', hm', ?_⟩
        rw [← h, ← hs (m - k) (by omega), show k + (m - k) = m by omega]

theorem h2_path {s : τ} {q : List A} (hg : ∀ i ≤ q.length, Good N (N.evalFrom s (q.take i))) :
    q = ray N s q.length ∧ ∀ i ≤ q.length, N.evalFrom s (q.take i) = (nxt N)^[i] s := by
  induction q generalizing s with
  | nil =>
    refine ⟨rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by simpa using hi
    rfl
  | cons a q ih =>
    have h0 : Good N s := hg 0 (by simp)
    have h1 : Good N (N.step s a) := by simpa using hg 1 (by simp)
    obtain ⟨c, hc, he, hr⟩ := h2_ray_succ N h0.1
    obtain rfl := h0.2 _ _ h1.1 hc
    have h2 := ih (s := N.step s a) (fun i hi => by simpa using hg (i + 1) (by simpa using hi))
    constructor
    · rw [List.length_cons, hr, he, ← h2.1]
    · intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.take_succ_cons, DFA.evalFrom_cons, h2.2 i (by simpa using hi),
          Function.iterate_succ_apply, he]

/-- If the last J states of w are good and J is large, w ends in i copies of the loop of its state. -/
theorem past {w : List A} {J i : ℕ} (hJ : J ≤ w.length)
    (hgood : ∀ j ≤ J, Good N (N.eval (w.take (w.length - j))))
    (hi : 1 ≤ i) (hbig : Fintype.card τ + per N * i ≤ J) :
    Cyc N (N.eval w) ∧ ∃ w', w = w' ++ pw (loop N (N.eval w)) i ∧ N.eval w' = N.eval w := by
  obtain ⟨s, hs⟩ : ∃ s, s = N.eval (w.take (w.length - J)) := ⟨_, rfl⟩
  have hq : (w.drop (w.length - J)).length = J := by simp; omega
  have hp := h2_path N (s := s) (q := w.drop (w.length - J)) (fun i hi => by
    rw [hs, ← h2_eval_append, ← List.take_add]
    have := hgood (J - i) (by omega)
    rwa [show w.length - (J - i) = w.length - J + i by omega] at this)
  rw [hq] at hp
  have hgi : ∀ i ≤ J, Good N ((nxt N)^[i] s) := by
    intro i hi
    rw [← hp.2 i hi, hs, ← h2_eval_append, ← List.take_add]
    have := hgood (J - i) (by omega)
    rwa [show w.length - (J - i) = w.length - J + i by omega] at this
  have hw : w = w.take (w.length - J) ++ ray N s J := by
    rw [← hp.1, List.take_append_drop]
  have hlive : Live N s := (hgi 0 (by omega)).1
  have he : N.eval w = (nxt N)^[J] s := by
    conv_lhs => rw [hw]
    rw [h2_eval_append, ← hs, h2_ray_eval N hlive]
  obtain ⟨o1, o2⟩ := h2_orbit (nxt N) s
  have hcyc : Cyc N (N.eval w) := by
    refine ⟨?_, fun j => ?_⟩
    · rw [he, ← Function.iterate_add_apply]
      exact o1 J (by omega)
    · rw [he, ← Function.iterate_add_apply]
      obtain ⟨m, hm, h⟩ := o2 (j + J)
      rw [h]
      exact hgi m (by omega)
  have hback : ∀ c, per N * c + Fintype.card τ ≤ J →
      (nxt N)^[J - per N * c] s = (nxt N)^[J] s := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      intro hc
      rw [Nat.mul_succ] at hc ⊢
      rw [← ih (by omega), ← o1 (J - (per N * c + per N)) (by omega)]
      congr 2
      change per N + (J - (per N * c + per N)) = J - per N * c
      omega
  have hb := hback i (by omega)
  refine ⟨hcyc, w.take (w.length - J) ++ ray N s (J - per N * i), ?_, ?_⟩
  · rw [loop_pw N hcyc, he, ← hb, List.append_assoc, ← h2_ray_add N hlive,
      Nat.sub_add_cancel (by omega)]
    exact hw
  · rw [h2_eval_append, ← hs, h2_ray_eval N hlive, hb, he]

theorem h2_ray_of_live {s : τ} {q : List A} (h : ∀ i, Good N ((nxt N)^[i] s))
    (hl : Live N (N.evalFrom s q)) : q = ray N s q.length := by
  induction q generalizing s with
  | nil => rfl
  | cons a q ih =>
    have h0 : Good N s := h 0
    obtain ⟨c, hc, he, hr⟩ := h2_ray_succ N h0.1
    obtain rfl := h0.2 _ _ (h2_live_evalFrom N hl) hc
    rw [List.length_cons, hr, he]
    congr 1
    refine ih (fun i => ?_) hl
    rw [← he, ← Function.iterate_succ_apply]
    exact h (i + 1)

theorem entry_exists {w : List A} (h : Cyc N (N.eval w)) :
    ∃ v n, Entry N v ∧ w = v ++ ray N (N.eval v) n := by
  classical
  have hex : ∃ k, Cyc N (N.eval (w.take k)) := ⟨w.length, by rwa [List.take_length]⟩
  have hk := Nat.find_spec hex
  refine ⟨w.take (Nat.find hex), (w.drop (Nat.find hex)).length, ⟨hk, ?_⟩, ?_⟩
  · intro u hu hne hc
    have hlt : u.length < Nat.find hex := by
      by_contra hge
      apply hne
      refine hu.eq_of_length_le ?_
      rw [List.length_take]
      omega
    refine Nat.find_min hex hlt ?_
    rwa [← List.prefix_iff_eq_take.mp (hu.trans (List.take_prefix _ _))]
  · rw [← h2_ray_of_live N hk.2, List.take_append_drop]
    rw [← h2_eval_append, List.take_append_drop]
    exact (h.2 0).1

theorem entry_unique {v v' : List A} (h : Entry N v) (h' : Entry N v') {n n' : ℕ}
    (heq : v ++ ray N (N.eval v) n = v' ++ ray N (N.eval v') n') : v = v' := by
  by_contra hne
  rcases List.prefix_or_prefix_of_prefix (List.prefix_append v (ray N (N.eval v) n))
    (heq ▸ List.prefix_append v' (ray N (N.eval v') n')) with hp | hp
  · exact h'.2 v hp hne h.1
  · exact h.2 v' hp (Ne.symm hne) h'.1

/-- States: Option τ (dead after the first cyclic state) times the finite set of conjugates of z. -/
theorem entry_regular (e : A → G) (z : G) (n : ℕ)
    (hz : {x | ∃ g : G, x = g⁻¹ * z * g}.Finite) : (entryLang e N z n).IsRegular := by
  classical
  apply Language.IsRegular.of_finite_range_leftQuotient
  let F : τ → G → Language A := fun s c => {y | Cyc N (N.evalFrom s y) ∧
    (∀ y', y' <+: y → y' ≠ y → ¬ Cyc N (N.evalFrom s y')) ∧
      (wordVal e y)⁻¹ * c * wordVal e y = wordVal e (loop N (N.evalFrom s y)) ^ n}
  refine ((Set.finite_singleton (∅ : Set (List A))).union
    (Set.Finite.image2 F (Set.finite_univ (α := τ)) hz)).subset ?_
  rintro _ ⟨u, rfl⟩
  by_cases hu : ∃ u', u' <+: u ∧ u' ≠ u ∧ Cyc N (N.eval u')
  · left
    obtain ⟨u', h1, h2, h3⟩ := hu
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    refine hy.1.2 u' (h1.trans (List.prefix_append u y)) (fun h => h2 ?_) h3
    refine h1.eq_of_length_le ?_
    rw [h, List.length_append]
    omega
  · right
    refine ⟨N.eval u, Set.mem_univ _, (wordVal e u)⁻¹ * z * wordVal e u, ⟨_, rfl⟩, ?_⟩
    ext y
    change (Cyc N (N.evalFrom (N.eval u) y) ∧
      (∀ y', y' <+: y → y' ≠ y → ¬ Cyc N (N.evalFrom (N.eval u) y')) ∧
      (wordVal e y)⁻¹ * ((wordVal e u)⁻¹ * z * wordVal e u) * wordVal e y =
        wordVal e (loop N (N.evalFrom (N.eval u) y)) ^ n) ↔
      ((Cyc N (N.eval (u ++ y)) ∧ ∀ v, v <+: u ++ y → v ≠ u ++ y → ¬ Cyc N (N.eval v)) ∧
      wordVal e (u ++ y) * wordVal e (loop N (N.eval (u ++ y))) ^ n * (wordVal e (u ++ y))⁻¹ = z)
    rw [h2_eval_append, wordVal_append, and_assoc]
    refine and_congr_right fun _ => and_congr ⟨fun h v hv hne hc => ?_, fun h y' hy' hne hc => ?_⟩ ?_
    · rcases List.prefix_or_prefix_of_prefix hv (List.prefix_append u y) with h1 | ⟨y', rfl⟩
      · by_cases h2 : v = u
        · subst h2
          refine h [] List.nil_prefix (fun h3 => hne ?_) hc
          rw [← h3, List.append_nil]
        · exact hu ⟨v, h1, h2, hc⟩
      · rw [h2_eval_append] at hc
        exact h y' ((List.prefix_append_right_inj u).mp hv) (fun h3 => hne (by rw [h3])) hc
    · refine h (u ++ y') ((List.prefix_append_right_inj u).mpr hy')
        (fun h3 => hne (List.append_cancel_left h3)) ?_
      rwa [h2_eval_append]
    · constructor
      · intro h
        rw [← h]
        group
      · intro h
        rw [← h]
        group

theorem live_iff_pref {p : List A} (h : Live N (N.eval p)) : p ∈ Pref (N.accepts : Set (List A)) := by
  obtain ⟨q, hq⟩ := h.nonempty
  refine ⟨q, ?_⟩
  change N.eval (p ++ q) ∈ N.accept
  rwa [h2_eval_append]

/-- Values of the words shorter than m. -/
def h2_R (e : A → G) (m : ℕ) : Set G := wordVal e '' {q : List A | q.length < m}

theorem h2_R_finite (e : A → G) (m : ℕ) : (h2_R e m).Finite :=
  (List.finite_length_lt A m).image _

theorem h2_pref_ext {p : List A} (h : p ∈ Pref (N.accepts : Set (List A))) :
    ∃ q : List A, q.length < Fintype.card τ ∧ p ++ q ∈ (N.accepts : Set (List A)) := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨r, hr, hr'⟩ := short_ext N (s := N.eval p) ⟨q, by rw [← h2_eval_append]; exact hq⟩
  refine ⟨r, hr, ?_⟩
  change N.eval (p ++ r) ∈ N.accept
  rwa [h2_eval_append]

theorem h2_near_append {e : A → G} {Z : Subgroup G} {g : G} {B : Set G} {p q : List A} {m : ℕ}
    (h : Near Z g B (wordVal e p)) (hq : q.length < m) :
    Near Z g (Set.image2 (· * ·) B (h2_R e m)) (wordVal e (p ++ q)) := by
  obtain ⟨z, hz, b, hb, h⟩ := h
  refine ⟨z, hz, b * wordVal e q, ⟨b, hb, _, ⟨q, hq, rfl⟩, rfl⟩, ?_⟩
  rw [wordVal_append, h]
  group

theorem mult_pref {e : A → G} {H Z : Subgroup G} (h : Mult e H Z N.accepts) :
    Mult e H Z (Pref N.accepts) := by
  intro B hB
  obtain ⟨C, hC⟩ := h _ (hB.image2 (· * ·) (h2_R_finite e (Fintype.card τ)))
  refine ⟨C * Fintype.card τ, fun g hg => ?_⟩
  let T := {w | w ∈ (N.accepts : Set (List A)) ∧
    Near Z g (Set.image2 (· * ·) B (h2_R e (Fintype.card τ))) (wordVal e w)}
  have hsub : {w | w ∈ Pref (N.accepts : Set (List A)) ∧ Near Z g B (wordVal e w)} ⊆
      (fun x : List A × ℕ => x.1.take (x.1.length - x.2)) ''
        (T ×ˢ ((Finset.range (Fintype.card τ) : Finset ℕ) : Set ℕ)) := by
    rintro p ⟨hp, hn⟩
    obtain ⟨q, hq, hpq⟩ := h2_pref_ext N hp
    refine ⟨(p ++ q, q.length), ⟨⟨hpq, h2_near_append hn hq⟩, by simpa using hq⟩, ?_⟩
    simp
  refine (Set.encard_le_encard hsub).trans ((Set.encard_image_le _ _).trans ?_)
  rw [Set.encard_prod, Set.encard_coe_eq_coe_finsetCard, Finset.card_range, Nat.cast_mul]
  exact mul_le_mul_left (hC g hg) _

theorem h2_take_append (e : A → G) (p q : List A) (t : ℕ) :
    wordVal e ((p ++ q).take t) = wordVal e (p.take t) * wordVal e (q.take (t - p.length)) := by
  rw [List.take_append, wordVal_append]

theorem fel_pref {e : A → G} {H Z : Subgroup G} (h : Fel e H Z N.accepts) :
    Fel e H Z (Pref N.accepts) := by
  intro B hB
  have hR := h2_R_finite e (Fintype.card τ)
  obtain ⟨K, hK, hf⟩ := h _ (hB.image2 (· * ·) hR)
  refine ⟨(fun x : G × G × G => x.1 * x.2.1 * x.2.2⁻¹) ''
    (h2_R e (Fintype.card τ) ×ˢ K ×ˢ h2_R e (Fintype.card τ)),
    (hR.prod (hK.prod hR)).image _, ?_⟩
  intro g hg u hu v hv hgu hgv t
  obtain ⟨q, hq, hq'⟩ := h2_pref_ext N hu
  obtain ⟨r, hr, hr'⟩ := h2_pref_ext N hv
  have := hf g hg _ hq' _ hr' (h2_near_append hgu hq) (h2_near_append hgv hr) t
  refine ⟨(wordVal e (q.take (t - u.length)), _, wordVal e (r.take (t - v.length))),
    ⟨⟨_, ?_, rfl⟩, this, ⟨_, ?_, rfl⟩⟩, ?_⟩
  · exact (List.length_take_le' _ _).trans_lt hq
  · exact (List.length_take_le' _ _).trans_lt hr
  · simp only [h2_take_append]
    group

theorem h2_eval_push {p : List A} (hp : Cyc N (N.eval p)) (n : ℕ) :
    N.eval (p ++ pw (loop N (N.eval p)) n) = N.eval p := by
  rw [h2_eval_append, h2_evalFrom_pw N (loop_eval N hp)]

theorem h2_push_pref {p : List A} (hp : Cyc N (N.eval p)) (n : ℕ) :
    p ++ pw (loop N (N.eval p)) n ∈ Pref (N.accepts : Set (List A)) := by
  apply live_iff_pref
  rw [h2_eval_push N hp]
  exact (hp.2 0).1

theorem h2_push_val (e : A → G) {p : List A} {n : ℕ} {z : G}
    (hz : wordVal e p * wordVal e (loop N (N.eval p)) ^ n * (wordVal e p)⁻¹ = z) (k : ℕ) :
    wordVal e (p ++ pw (loop N (N.eval p)) (n * k)) = z ^ k * wordVal e p := by
  rw [wordVal_append, wordVal_pw, ← hz, conj_pow, inv_mul_cancel_right, pow_mul]

theorem h2_push_length {p : List A} (hp : Cyc N (N.eval p)) (n : ℕ) :
    (p ++ pw (loop N (N.eval p)) n).length = p.length + n * per N := by
  rw [List.length_append, h2_pw_length, loop, ray_length N hp.2]

/-- z has infinite order modulo Z: the nodes p loop^(n k c) have values z^(k c) val p. -/
theorem infinite_order {e : A → G} {H Z : Subgroup G} (hmul : Mult e H Z N.accepts)
    {p : List A} (hp : Cyc N (N.eval p)) {n : ℕ} (hn : 0 < n) {z : G}
    (hz : wordVal e p * wordVal e (loop N (N.eval p)) ^ n * (wordVal e p)⁻¹ = z) :
    ∀ k, 0 < k → z ^ k ∉ Z := by
  intro k hk hkZ
  obtain ⟨C, hC⟩ := mult_pref N hmul {wordVal e p} (Set.finite_singleton _)
  refine Set.infinite_of_injective_forall_mem
    (f := fun c : ℕ => p ++ pw (loop N (N.eval p)) (n * (k * c))) ?_ ?_
    (Set.finite_of_encard_le_coe (hC 1 H.one_mem))
  · intro c d hcd
    have h1 := congrArg List.length hcd
    simp only [h2_push_length N hp] at h1
    have h2 := Nat.eq_of_mul_eq_mul_right (per_pos N) (Nat.add_left_cancel h1)
    exact Nat.eq_of_mul_eq_mul_left hk (Nat.eq_of_mul_eq_mul_left hn h2)
  · intro c
    refine ⟨h2_push_pref N hp _, (z ^ k) ^ c, Z.pow_mem hkZ c, _, rfl, ?_⟩
    rw [h2_push_val N e hz, pow_mul, one_mul]

theorem h2_mem_sup {Z : Subgroup G} {z : G} (hc : ∀ ζ ∈ Z, ζ * z = z * ζ) {x : G}
    (hx : x ∈ Z ⊔ Subgroup.zpowers z) : ∃ ζ ∈ Z, ∃ i : ℤ, x = ζ * z ^ i := by
  have hc' : ∀ ζ ∈ Z, ∀ i : ℤ, z ^ i * ζ = ζ * z ^ i := fun ζ hζ i =>
    ((show Commute ζ z from hc ζ hζ).zpow_right i).eq.symm
  let S : Subgroup G :=
    { carrier := {x | ∃ ζ ∈ Z, ∃ i : ℤ, x = ζ * z ^ i}
      one_mem' := ⟨1, Z.one_mem, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, i, rfl⟩ ⟨b, hb, j, rfl⟩
        refine ⟨a * b, Z.mul_mem ha hb, i + j, ?_⟩
        rw [zpow_add, mul_assoc, ← mul_assoc (z ^ i), hc' b hb i]
        simp only [mul_assoc]
      inv_mem' := by
        rintro _ ⟨a, ha, i, rfl⟩
        refine ⟨a⁻¹, Z.inv_mem ha, -i, ?_⟩
        rw [mul_inv_rev, ← zpow_neg, hc' _ (Z.inv_mem ha)] }
  have hS : Z ⊔ Subgroup.zpowers z ≤ S := by
    refine sup_le (fun a ha => ⟨a, ha, 0, by simp⟩) ?_
    rw [Subgroup.zpowers_le]
    exact ⟨1, Z.one_mem, 1, by simp⟩
  exact hS hx

/-- Pushing an entry word along its ray moves it to the coset of g z^I. -/
theorem h2_push_near {e : A → G} {Z : Subgroup G} {z g : G} {B : Set G} {n : ℕ} {v : List A}
    (hc : ∀ ζ ∈ Z, ζ * z = z * ζ) (hg : g * z = z * g)
    (hv : wordVal e v * wordVal e (loop N (N.eval v)) ^ n * (wordVal e v)⁻¹ = z)
    (hn : Near (Z ⊔ Subgroup.zpowers z) g B (wordVal e v)) :
    ∃ i : ℤ, ∀ I : ℤ, i ≤ I →
      Near Z (g * z ^ I) B (wordVal e (v ++ pw (loop N (N.eval v)) (n * (I - i).toNat))) := by
  obtain ⟨y, hy, b, hb, h⟩ := hn
  obtain ⟨ζ, hζ, i, rfl⟩ := h2_mem_sup hc hy
  refine ⟨i, fun I hI => ⟨ζ, hζ, b, hb, ?_⟩⟩
  obtain ⟨d, rfl⟩ := Int.le.dest hI
  have h1 : z ^ d * g = g * z ^ d := ((show Commute g z from hg).pow_right d).eq.symm
  have h2 : z ^ d * ζ = ζ * z ^ d := ((show Commute ζ z from hc ζ hζ).pow_right d).eq.symm
  have h3 : z ^ (i + (d : ℤ)) * ζ = ζ * z ^ (i + (d : ℤ)) :=
    ((show Commute ζ z from hc ζ hζ).zpow_right _).eq.symm
  rw [show (i + (d : ℤ) - i).toNat = d by simp, h2_push_val N e hv, h]
  calc z ^ d * (g * (ζ * z ^ i) * b) = z ^ d * g * ζ * z ^ i * b := by simp only [mul_assoc]
    _ = g * (z ^ d * ζ) * z ^ i * b := by rw [h1]; simp only [mul_assoc]
    _ = g * (ζ * z ^ (i + (d : ℤ))) * b := by
      rw [h2, add_comm, zpow_add, zpow_natCast]
      simp only [mul_assoc]
    _ = g * z ^ (i + (d : ℤ)) * ζ * b := by rw [← h3]; simp only [mul_assoc]

theorem h2_encard_le {α : Type} {S : Set α} {C : ℕ}
    (h : ∀ F : Finset α, (F : Set α) ⊆ S → F.card ≤ C) : S.encard ≤ C := by
  by_contra hn
  have h1 : ((C + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt (not_le.mp hn)
  obtain ⟨t, ht, hc⟩ := Set.exists_subset_encard_eq h1
  have hfin : t.Finite := Set.finite_of_encard_eq_coe hc
  have h2 := h hfin.toFinset (by simpa using ht)
  rw [hfin.encard_eq_coe_toFinset_card] at hc
  have h3 : hfin.toFinset.card = C + 1 := by exact_mod_cast hc
  omega

theorem mult_step {e : A → G} {H Z : Subgroup G} (hZH : Z ≤ H)
    (hcent : ∀ z ∈ Z, ∀ h ∈ H, z * h = h * z) (hmul : Mult e H Z N.accepts)
    {n : ℕ} (hn : 0 < n) {z : G} (hzH : z ∈ H) :
    Mult e (H ⊓ Subgroup.centralizer {z}) (Z ⊔ Subgroup.zpowers z) (entryLang e N z n) := by
  classical
  intro B hB
  obtain ⟨C, hC⟩ := mult_pref N hmul B hB
  refine ⟨C, fun g hg => ?_⟩
  obtain ⟨hgH, hgz⟩ := Subgroup.mem_inf.mp hg
  rw [Subgroup.mem_centralizer_singleton_iff] at hgz
  have hcz : ∀ ζ ∈ Z, ζ * z = z * ζ := fun ζ hζ => hcent ζ hζ z hzH
  refine h2_encard_le fun F hF => ?_
  have hp : ∀ w, ∃ i : ℤ, w ∈ F → ∀ I : ℤ, i ≤ I → Near Z (g * z ^ I) B
      (wordVal e (w ++ pw (loop N (N.eval w)) (n * (I - i).toNat))) := fun w => by
    by_cases hw : w ∈ F
    · obtain ⟨i, hi⟩ := h2_push_near N hcz hgz (hF hw).1.2 (hF hw).2
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => (hw h).elim⟩
  choose i hi using hp
  obtain ⟨I, hI⟩ := (F.image i).bddAbove
  have hI' : ∀ w ∈ F, i w ≤ I := fun w hw => hI (Finset.mem_coe.mpr (Finset.mem_image_of_mem i hw))
  let P : List A → List A := fun w => w ++ pw (loop N (N.eval w)) (n * (I - i w).toNat)
  have hinj : Set.InjOn P F := by
    intro v hv w hw h
    have h1 := (hF hv).1.1
    have h2 := (hF hw).1.1
    refine entry_unique N h1 h2 (n := per N * (n * (I - i v).toNat))
      (n' := per N * (n * (I - i w).toNat)) ?_
    rw [← loop_pw N h1.1, ← loop_pw N h2.1]
    exact h
  have h3 : ((F.image P : Finset (List A)) : Set (List A)) ⊆
      {w | w ∈ Pref (N.accepts : Set (List A)) ∧ Near Z (g * z ^ I) B (wordVal e w)} := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact ⟨h2_push_pref N (hF hw).1.1.1 _, hi w hw I (hI' w hw)⟩
  have h4 := (Set.encard_le_encard h3).trans (hC (g * z ^ I) (H.mul_mem hgH (H.zpow_mem hzH I)))
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj] at h4
  exact_mod_cast h4

theorem h2_ray_take {s : τ} (h : Live N s) {i j : ℕ} (hij : i ≤ j) :
    (ray N s j).take i = ray N s i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [h2_ray_add N h, List.take_left' (h2_ray_length N h i)]

theorem h2_ray_div {s : τ} (h : Cyc N s) (n j : ℕ) :
    ray N s j = pw (loop N s) (n * (j / (n * per N))) ++ ray N s (j % (n * per N)) := by
  have h1 : n * per N * (j / (n * per N)) = per N * (n * (j / (n * per N))) := by ring
  conv_lhs => rw [← Nat.div_add_mod j (n * per N), h1, ray_add N h.2]
  rw [← loop_pw N h, ← ray_eval N h.2, ← loop_pw N h, h2_evalFrom_pw N (loop_eval N h)]

theorem h2_fel_aux {e : A → G} {H Z : Subgroup G} (hZH : Z ≤ H)
    (hcent : ∀ z ∈ Z, ∀ h ∈ H, z * h = h * z) (hmul : Mult e H Z N.accepts)
    (hfel : Fel e H Z N.accepts) {n : ℕ} (hn : 0 < n) {z : G} (hzH : z ∈ H)
    (hz : {x | ∃ g : G, x = g⁻¹ * z * g}.Finite) {B : Set G} (hB : B.Finite) :
    ∃ K : Set G, K.Finite ∧ ∀ g ∈ H ⊓ Subgroup.centralizer {z},
      ∀ u ∈ (entryLang e N z n : Set (List A)), ∀ v ∈ (entryLang e N z n : Set (List A)),
      Near (Z ⊔ Subgroup.zpowers z) g B (wordVal e u) →
      Near (Z ⊔ Subgroup.zpowers z) g B (wordVal e v) → u.length ≤ v.length →
      ∀ t : ℕ, (wordVal e (u.take t))⁻¹ * wordVal e (v.take t) ∈ K := by
  classical
  obtain ⟨K, hK, hf⟩ := fel_pref N hfel B hB
  obtain ⟨τ', _, M, hM⟩ := entry_regular N e z n hz
  have hm1 := mult_step N hZH hcent hmul hn hzH
  rw [← hM] at hm1
  obtain ⟨C, hC⟩ := mult_pref M hm1
    (Set.image2 (· * ·) (Set.image2 (· * ·) B (h2_R e (n * per N))) K)
    ((hB.image2 _ (h2_R_finite e _)).image2 _ hK)
  refine ⟨Set.image2 (· * ·) (h2_R e (C + 1)) K, (h2_R_finite e _).image2 _ hK, ?_⟩
  intro g hg u hu v hv hgu hgv huv
  have hgu' := hgu
  obtain ⟨hgH, hgz⟩ := Subgroup.mem_inf.mp hg
  rw [Subgroup.mem_centralizer_singleton_iff] at hgz
  have hcz : ∀ ζ ∈ Z, ζ * z = z * ζ := fun ζ hζ => hcent ζ hζ z hzH
  have hcu : Cyc N (N.eval u) := hu.1.1
  have hlu : Live N (N.eval u) := (hcu.2 0).1
  have hcv : Cyc N (N.eval v) := hv.1.1
  obtain ⟨iu, hiu⟩ := h2_push_near N hcz hgz hu.2 hgu
  obtain ⟨iv, hiv⟩ := h2_push_near N hcz hgz hv.2 hgv
  obtain ⟨I, hI1, hI2⟩ : ∃ I : ℤ, iu + v.length ≤ I ∧ iv ≤ I :=
    ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  have hd := hf _ (H.mul_mem hgH (H.zpow_mem hzH I)) _ (h2_push_pref N hcu _) _
    (h2_push_pref N hcv _) (hiu I (by omega)) (hiv I hI2)
  have hd' : ∀ t ≤ v.length, (wordVal e (u.take t) *
      wordVal e (ray N (N.eval u) (t - u.length)))⁻¹ * wordVal e (v.take t) ∈ K := by
    intro t ht
    have h1 := hd t
    have h2 : t - u.length ≤ per N * (n * (I - iu).toNat) := by
      have h3 : v.length ≤ (I - iu).toNat := by omega
      have h4 : (I - iu).toNat ≤ per N * n * (I - iu).toNat :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos (per_pos N) hn)
      rw [← mul_assoc]
      omega
    rwa [h2_take_append, loop_pw N hcu, h2_ray_take N hlu h2,
      List.take_append_of_le_length ht] at h1
  have hdiff : v.length - u.length ≤ C := by
    have h1 : (((Finset.Icc u.length v.length).image (fun t => v.take t) : Finset (List A)) :
        Set (List A)) ⊆ {w | w ∈ Pref (M.accepts : Set (List A)) ∧
          Near (Z ⊔ Subgroup.zpowers z) g
            (Set.image2 (· * ·) (Set.image2 (· * ·) B (h2_R e (n * per N))) K) (wordVal e w)} := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
      refine ⟨⟨v.drop t, ?_⟩, ?_⟩
      · rw [List.take_append_drop, hM]
        exact hv
      · have hk := hd' t ht2
        rw [List.take_of_length_le ht1] at hk
        obtain ⟨k, hk'⟩ : ∃ k, k = (wordVal e u *
          wordVal e (ray N (N.eval u) (t - u.length)))⁻¹ * wordVal e (v.take t) := ⟨_, rfl⟩
        rw [← hk'] at hk
        rw [eq_inv_mul_iff_mul_eq, h2_ray_div N hcu n, wordVal_append, ← mul_assoc,
          ← wordVal_append, h2_push_val N e hu.2] at hk'
        obtain ⟨y, hy, b, hb, h⟩ := hgu'
        refine ⟨z ^ ((t - u.length) / (n * per N)) * y, Subgroup.mul_mem _ (Subgroup.pow_mem _
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers z)) _) hy, _, ⟨_, ⟨b, hb, _, ⟨ray N (N.eval u)
          ((t - u.length) % (n * per N)), ?_, rfl⟩, rfl⟩, k, hk, rfl⟩, ?_⟩
        · change (ray N (N.eval u) ((t - u.length) % (n * per N))).length < _
          rw [ray_length N hcu.2]
          exact Nat.mod_lt _ (Nat.mul_pos hn (per_pos N))
        · have h1 : z ^ ((t - u.length) / (n * per N)) * g = g * z ^ ((t - u.length) / (n * per N)) :=
            ((show Commute g z from hgz).pow_right _).eq.symm
          rw [← hk', h]
          simp only [← mul_assoc]
          rw [h1]
    have h2 := (Set.encard_le_encard h1).trans (hC g hg)
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn, Nat.card_Icc] at h2
    · have h3 : v.length + 1 - u.length ≤ C := by exact_mod_cast h2
      omega
    · intro a ha b hb hab
      have ha' := (Finset.mem_Icc.mp (Finset.mem_coe.mp ha)).2
      have hb' := (Finset.mem_Icc.mp (Finset.mem_coe.mp hb)).2
      have := congrArg List.length hab
      simp only [List.length_take] at this
      omega
  have hmain : ∀ t ≤ v.length, (wordVal e (u.take t))⁻¹ * wordVal e (v.take t) ∈
      Set.image2 (· * ·) (h2_R e (C + 1)) K := by
    intro t ht
    refine ⟨_, ⟨ray N (N.eval u) (t - u.length), ?_, rfl⟩, _, hd' t ht, by group⟩
    change (ray N (N.eval u) (t - u.length)).length < _
    rw [ray_length N hcu.2]
    omega
  intro t
  rcases le_total t v.length with ht | ht
  · exact hmain t ht
  · have h1 := hmain v.length le_rfl
    rw [List.take_of_length_le huv, List.take_length] at h1
    rwa [List.take_of_length_le (huv.trans ht), List.take_of_length_le ht]

theorem fel_step {e : A → G} {H Z : Subgroup G} (hZH : Z ≤ H)
    (hcent : ∀ z ∈ Z, ∀ h ∈ H, z * h = h * z) (hmul : Mult e H Z N.accepts)
    (hfel : Fel e H Z N.accepts) {n : ℕ} (hn : 0 < n) {z : G} (hzH : z ∈ H)
    (hz : {x | ∃ g : G, x = g⁻¹ * z * g}.Finite) :
    Fel e (H ⊓ Subgroup.centralizer {z}) (Z ⊔ Subgroup.zpowers z) (entryLang e N z n) := by
  intro B hB
  obtain ⟨K, hK, h⟩ := h2_fel_aux N hZH hcent hmul hfel hn hzH hz hB
  refine ⟨K ∪ (fun x => x⁻¹) '' K, hK.union (hK.image _), ?_⟩
  intro g hg u hu v hv hgu hgv t
  rcases le_total u.length v.length with hl | hl
  · exact Or.inl (h g hg u hu v hv hgu hgv hl t)
  · exact Or.inr ⟨_, h g hg v hv u hu hgv hgu hl t, by group⟩

end Auto

/-! ## Part 3: the direction z (key) -/

theorem h3_null_empty {H : Subgroup G} {m} (hm : IsMean H m) : Null m (∅ : Set G) := by
  have := Null.biUnion hm (ι := ℕ) Set.finite_empty (E := fun _ => (∅ : Set G)) (by simp)
  simpa using this

/-- Final selection: an almost invariant assignment g -> c with values conjugate into a finite set. -/
theorem h3_select {H : Subgroup G} {m} (hm : IsMean H m) {Y : Set G} (hY1 : 1 ∈ Y)
    (hYH : Subgroup.closure Y = H) (R : G → G → Prop) {E : Set G} (hE : E.Finite)
    (hEH : ∀ x ∈ E, x ∈ H)
    (F1 : Null m {g | g ∈ H ∧ ¬ ∃ c, R g c})
    (F2 : ∀ g ∈ H, ∀ y ∈ Y, ∀ c c', R g c → R (g * y) c' → c = c')
    (F3 : ∀ g ∈ H, ∀ c, R g c → g⁻¹ * c * g ∈ E) :
    ∃ z ∈ H, {x | ∃ η ∈ H, x = η⁻¹ * z * η}.Finite ∧ ¬ Null m {g | g ∈ H ∧ R g z} ∧
      ∀ y ∈ H, Null m {g | g ∈ {g | g ∈ H ∧ R g z} ∧ g * y ∉ {g | g ∈ H ∧ R g z}} := by
  have hinv : ∀ y ∈ H, Null m {g | g ∈ H ∧ ∃ c c', R g c ∧ R (g * y) c' ∧ c ≠ c'} := by
    intro y hy
    rw [← hYH] at hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      refine Null.mono hm ?_ (h3_null_empty hm)
      rintro g hg ⟨-, c, c', h1, h2, h3⟩
      exact absurd (F2 g hg y hy c c' h1 h2) h3
    | one =>
      refine Null.mono hm ?_ (h3_null_empty hm)
      rintro g hg ⟨-, c, c', h1, h2, h3⟩
      exact absurd (F2 g hg 1 hY1 c c' h1 h2) h3
    | mul a b ha hb iha ihb =>
      rw [hYH] at ha hb
      refine Null.mono hm ?_ (Null.union hm iha
        (Null.union hm (Null.translate hm ihb ha) (Null.translate hm F1 ha)))
      rintro g hg ⟨-, c, c', h1, h2, h3⟩
      by_cases h4 : ∃ d, R (g * a) d
      · obtain ⟨d, hd⟩ := h4
        by_cases h5 : c = d
        · refine Or.inr (Or.inl ⟨H.mul_mem hg ha, d, c', hd, by rwa [mul_assoc], ?_⟩)
          rwa [← h5]
        · exact Or.inl ⟨hg, c, d, h1, hd, h5⟩
      · exact Or.inr (Or.inr ⟨H.mul_mem hg ha, h4⟩)
    | inv a ha iha =>
      rw [hYH] at ha
      refine Null.mono hm ?_ (Null.translate hm iha (H.inv_mem ha))
      rintro g hg ⟨-, c, c', h1, h2, h3⟩
      exact ⟨H.mul_mem hg (H.inv_mem ha), c', c, h2, by simpa using h1, Ne.symm h3⟩
  have hch : ∀ x : G, ∃ η ∈ H, (η⁻¹ * x * η ∈ E → ∀ η ∈ H, η⁻¹ * x * η ∈ E) := by
    intro x
    by_cases h : ∀ η ∈ H, η⁻¹ * x * η ∈ E
    · exact ⟨1, H.one_mem, fun _ => h⟩
    · push Not at h
      obtain ⟨η, h1, h2⟩ := h
      exact ⟨η, h1, fun h3 => absurd h3 h2⟩
  choose η hηH hη using hch
  have hcov : Null m {g | g ∈ H ∧ ¬ ∃ c ∈ E, (∀ η ∈ H, η⁻¹ * c * η ∈ E) ∧ R g c} := by
    refine Null.mono hm ?_ (Null.union hm F1 (Null.biUnion hm hE (fun x _ => Null.union hm
      (hinv (η x) (hηH x)) (Null.translate hm F1 (hηH x)))))
    rintro g hg ⟨-, h1⟩
    by_contra h2
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at h2
    obtain ⟨h3, h4⟩ := h2
    have h5 : ∃ c, R g c := by
      by_contra h6
      exact h3 ⟨hg, fun x hx => h6 ⟨x, hx⟩⟩
    obtain ⟨c, hc⟩ := h5
    have hx := F3 g hg c hc
    obtain ⟨h6, h7⟩ := h4 _ hx
    have h8 : ∃ d, R (g * η (g⁻¹ * c * g)) d := by
      by_contra h9
      exact h7 ⟨H.mul_mem hg (hηH _), fun x hx => h9 ⟨x, hx⟩⟩
    obtain ⟨d, hd⟩ := h8
    have hcd : c = d := by
      by_contra h9
      exact h6 ⟨hg, c, d, hc, hd, h9⟩
    subst hcd
    have h10 := F3 _ (H.mul_mem hg (hηH _)) c hd
    have h11 := hη (g⁻¹ * c * g) (by
      convert h10 using 1
      group)
    have h12 : ∀ θ ∈ H, θ⁻¹ * c * θ ∈ E := by
      intro θ hθ
      have := h11 (g⁻¹ * θ) (H.mul_mem (H.inv_mem hg) hθ)
      convert this using 1
      group
    exact h1 ⟨c, by simpa using h12 1 H.one_mem, h12, hc⟩
  have hex : ∃ c ∈ E, (∀ η ∈ H, η⁻¹ * c * η ∈ E) ∧ ¬ Null m {g | g ∈ H ∧ R g c} := by
    by_contra h
    push Not at h
    have hE' : {c | c ∈ E ∧ ∀ η ∈ H, η⁻¹ * c * η ∈ E}.Finite := hE.subset fun c hc => hc.1
    obtain ⟨g, hg, h1⟩ := Null.exists_not_mem hm (Null.union hm hcov
      (Null.biUnion hm hE' (E := fun c => {g | g ∈ H ∧ R g c}) (fun c hc => h c hc.1 hc.2)))
    apply h1
    by_cases h2 : ∃ c ∈ E, (∀ η ∈ H, η⁻¹ * c * η ∈ E) ∧ R g c
    · obtain ⟨c, h3, h4, h5⟩ := h2
      right
      simp only [Set.mem_iUnion]
      exact ⟨c, ⟨h3, h4⟩, hg, h5⟩
    · exact Or.inl ⟨hg, h2⟩
  obtain ⟨z, hzE, hz, hpos⟩ := hex
  refine ⟨z, hEH z hzE, hE.subset ?_, hpos, ?_⟩
  · rintro x ⟨θ, hθ, rfl⟩
    exact hz θ hθ
  · intro y hy
    refine Null.mono hm ?_ (Null.union hm (hinv y hy) (Null.translate hm F1 hy))
    rintro g hg ⟨⟨-, h1⟩, h2⟩
    have h3 : ¬ R (g * y) z := fun h => h2 ⟨H.mul_mem hg hy, h⟩
    by_cases h4 : ∃ c, R (g * y) c
    · obtain ⟨c, hc⟩ := h4
      refine Or.inl ⟨hg, z, c, h1, hc, ?_⟩
      rintro rfl
      exact h3 hc
    · exact Or.inr ⟨H.mul_mem hg hy, h4⟩

/-- For almost every g all live nodes near g are good. -/
theorem h3_good_ae [Fintype A] {τ : Type} [Fintype τ] (N : DFA A τ) {e : A → G} {H Z : Subgroup G}
    (hfin : H.FiniteIndex) (hZH : Z ≤ H) (hcent : ∀ z ∈ Z, ∀ h ∈ H, z * h = h * z)
    (hmul : Mult e H Z N.accepts) {m} (hm : IsMean H m) {B : Set G} (hB : B.Finite) :
    Null m {g | g ∈ H ∧ ∃ p, Live N (N.eval p) ∧ Near Z g B (wordVal e p) ∧
      ¬ Good N (N.eval p)} := by
  have := hfin
  let out : G ⧸ H → G := Quotient.out
  let Th : Set G := Set.range out
  have hTh : Th.Finite := Set.finite_range out
  let θ : List A → G := fun p => out (QuotientGroup.mk (wordVal e p)⁻¹)
  have hθ : ∀ p, θ p ∈ Th := fun p => ⟨_, rfl⟩
  let ψ : List A → G := fun p => wordVal e p * θ p
  have hψ : ∀ p, ψ p ∈ H := by
    intro p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H (wordVal e p)⁻¹
    have : ψ p = h := by
      change wordVal e p * (QuotientGroup.mk (wordVal e p)⁻¹ : G ⧸ H).out = h
      rw [hh]; group
    rw [this]; exact h.2
  let X : Set (List A) := {p | Live N (N.eval p)}
  let Y : Set G := ⋃ a : A, Set.image2 (fun t t' => t⁻¹ * e a * t') Th Th
  have hY : Y.Finite := Set.finite_iUnion fun a => hTh.image2 _ hTh
  obtain ⟨C, hC⟩ := mult_pref N hmul (Th⁻¹) hTh.inv
  have hT := transport hm hZH hcent X ψ hψ Y hY
    (by
      intro p a _
      refine Set.mem_iUnion.2 ⟨a, θ p, hθ p, θ (p ++ [a]), hθ _, ?_⟩
      have : wordVal e (p ++ [a]) = wordVal e p * e a := by simp [wordVal]
      simp only [ψ, this]
      group)
    (by
      intro p a h
      have h' : Live N (N.eval (p ++ [a])) := h
      rw [DFA.eval_append_singleton] at h'
      exact live_of_step N h')
    (by
      intro p h
      obtain ⟨a, ha⟩ := live_child N h
      refine ⟨a, ?_⟩
      change Live N (N.eval (p ++ [a]))
      rwa [DFA.eval_append_singleton])
    C
    (by
      intro g hg
      refine le_trans (Set.encard_le_encard ?_) (hC g hg)
      rintro p ⟨hp, hz⟩
      refine ⟨live_iff_pref N hp, _, Z.inv_mem hz, (θ p)⁻¹, by simpa using hθ p, ?_⟩
      simp only [ψ]
      group)
  have hD : (Set.image2 (fun b t => b * t) B Th ∩ (H : Set G)).Finite :=
    (hB.image2 _ hTh).subset Set.inter_subset_left
  refine Null.mono hm ?_ (Null.biUnion hm hD (fun y hy => Null.translate hm hT hy.2))
  rintro g hg ⟨-, p, hp, ⟨z, hz, b, hb, hval⟩, hbad⟩
  have hy : b * θ p ∈ H := by
    have : b * θ p = (g * z)⁻¹ * ψ p := by
      simp only [ψ, hval]; group
    rw [this]
    exact H.mul_mem (H.inv_mem (H.mul_mem hg (hZH hz))) (hψ p)
  simp only [Set.mem_iUnion]
  refine ⟨b * θ p, ⟨⟨b, hb, θ p, hθ p, rfl⟩, hy⟩, H.mul_mem hg hy, p, hp, ?_, ?_⟩
  · have h1 : (ψ p)⁻¹ * (g * (b * θ p)) = (b * θ p)⁻¹ * (z⁻¹ * (b * θ p)) := by
      simp only [ψ, hval]; group
    rw [h1, hcent _ (Z.inv_mem hz) _ hy, inv_mul_cancel_left]
    exact Z.inv_mem hz
  · have : ¬ ∀ a b, Live N (N.step (N.eval p) a) → Live N (N.step (N.eval p) b) → a = b :=
      fun h => hbad ⟨hp, h⟩
    push Not at this
    obtain ⟨a, b, h1, h2, h3⟩ := this
    refine ⟨a, b, h3, ?_, ?_⟩
    · change Live N (N.eval (p ++ [a]))
      rwa [DFA.eval_append_singleton]
    · change Live N (N.eval (p ++ [b]))
      rwa [DFA.eval_append_singleton]

/-- Almost every g has no short word near it. -/
theorem h3_short_ae [Fintype A] {e : A → G} {H Z : Subgroup G}
    (hfin : H.FiniteIndex) (hZH : Z ≤ H) (hcent : ∀ z ∈ Z, ∀ h ∈ H, z * h = h * z)
    (hZ : ¬ Z.FiniteIndex) {m} (hm : IsMean H m) {B : Set G} (hB : B.Finite) (R : ℕ) :
    Null m {g | g ∈ H ∧ ∃ w : List A, w.length < R ∧ Near Z g B (wordVal e w)} := by
  have hD : (Set.image2 (fun w b => wordVal e w * b⁻¹) {w : List A | w.length < R} B).Finite :=
    (List.finite_length_lt A R).image2 _ hB
  refine Null.mono hm ?_ (Null.biUnion hm hD (fun x _ => coset_null hm hfin hZH hcent hZ x))
  rintro g hg ⟨-, w, hw, z, hz, b, hb, hval⟩
  simp only [Set.mem_iUnion]
  refine ⟨wordVal e w * b⁻¹, ⟨w, hw, b, hb, rfl⟩, z⁻¹, Z.inv_mem hz, ?_⟩
  rw [hval]; group

/-- The direction of the loop at p, to the power n. -/
noncomputable def h3_dir {τ : Type} [Fintype τ] (N : DFA A τ) (e : A → G) (n : ℕ) (p : List A) : G :=
  wordVal e p * wordVal e (loop N (N.eval p)) ^ n * (wordVal e p)⁻¹

theorem h3_ray_of_good {τ : Type} (N : DFA A τ) : ∀ (u : List A) (s : τ),
    (∀ i ≤ u.length, Good N (N.evalFrom s (u.take i))) → u = ray N s u.length
  | [], s, _ => by simp [ray]
  | a :: u, s, h => by
    have h0 : Good N s := by simpa using h 0 (Nat.zero_le _)
    have h1 : Good N (N.step s a) := by simpa using h 1 (by simp)
    have hex : ∃ a, Live N (N.step s a) := ⟨a, h1.1⟩
    have hc : hex.choose = a := h0.2 _ _ hex.choose_spec h1.1
    have hn : nxt N s = N.step s a := by rw [nxt, dif_pos hex, hc]
    have ih := h3_ray_of_good N u (N.step s a) (fun i hi => by
      simpa using h (i + 1) (by simpa using hi))
    rw [List.length_cons, ray, dif_pos hex, hc, hn, ← ih]

/-- FACT 2, part 1: going back along the past multiplies by inverse powers of the loop. -/
theorem h3_back [Fintype A] {τ : Type} [Fintype τ] (N : DFA A τ) (e : A → G) {w : List A}
    {T J j : ℕ} (hT : T ≤ w.length) (hJT : J ≤ T)
    (hgood : ∀ i ≤ J, Good N (N.eval (w.take (T - i)))) (hj : 1 ≤ j)
    (hbig : Fintype.card τ + per N * j ≤ J) :
    Cyc N (N.eval (w.take T)) ∧ wordVal e (w.take (T - per N * j)) =
      wordVal e (w.take T) * (wordVal e (loop N (N.eval (w.take T))) ^ j)⁻¹ := by
  have hlen : (w.take T).length = T := by simp [hT]
  obtain ⟨hcyc, w', hw', -⟩ := past N (w := w.take T) (J := J) (i := j) (by rw [hlen]; exact hJT)
    (by
      intro i hi
      rw [hlen, List.take_take, min_eq_left (Nat.sub_le _ _)]
      exact hgood i hi) hj hbig
  refine ⟨hcyc, ?_⟩
  have hl : (pw (loop N (N.eval (w.take T))) j).length = per N * j := by
    rw [loop_pw N hcyc, ray_length N hcyc.2]
  have hl' : w'.length = T - per N * j := by
    have := congrArg List.length hw'
    rw [hlen, List.length_append, hl] at this
    omega
  have hw'' : w.take (T - per N * j) = w' := by
    have h1 : (w.take T).take (T - per N * j) = w' := by
      rw [hw', ← hl', List.take_left']
      rfl
    rwa [List.take_take, min_eq_left (Nat.sub_le _ _)] at h1
  have h2 : wordVal e (w.take T) = wordVal e w' * wordVal e (loop N (N.eval (w.take T))) ^ j := by
    rw [← wordVal_pw, ← wordVal_append, ← hw']
  rw [hw'']
  rw [h2]
  generalize wordVal e (loop N (N.eval (w.take T))) = x
  group

/-- FACT 2, part 2: the direction does not change along good nodes. -/
theorem h3_dir_fwd [Fintype A] {τ : Type} [Fintype τ] (N : DFA A τ) (e : A → G) (n : ℕ)
    {w : List A} {T T' : ℕ} (hT : T ≤ T') (hT' : T' ≤ w.length)
    (hgood : ∀ t, T ≤ t → t ≤ T' → Good N (N.eval (w.take t))) (hcyc : Cyc N (N.eval (w.take T))) :
    h3_dir N e n (w.take T') = h3_dir N e n (w.take T) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hT
  have hlen : ((w.drop T).take d).length = d := by
    simp; omega
  have h1 := h3_ray_of_good N ((w.drop T).take d) (N.eval (w.take T)) (by
    intro i hi
    rw [hlen] at hi
    have := hgood (T + i) (by omega) (by omega)
    rw [List.take_add, DFA.eval, DFA.evalFrom_of_append] at this
    rwa [List.take_take, min_eq_left hi])
  rw [hlen] at h1
  have h2 : N.eval (w.take (T + d)) = (nxt N)^[d] (N.eval (w.take T)) := by
    rw [List.take_add, h1, DFA.eval, DFA.evalFrom_of_append]
    exact ray_eval N hcyc.2 d
  have h3 := loop_conj N e hcyc d n
  unfold h3_dir
  rw [h2, List.take_add, h1, wordVal_append, ← h3]
  group

/-- FACT 2, part 3: two words with displacements in K have lengths that differ by at most C. -/
theorem h3_len {e : A → G} {H Z : Subgroup G} {S : Set (List A)} {B K : Set G} {C : ℕ}
    (hC : ∀ g ∈ H, {w | w ∈ Pref S ∧ Near Z g (Set.image2 (fun b k => b * k) B K)
      (wordVal e w)}.encard ≤ C) {g : G} (hg : g ∈ H) {w w' : List A} (hw' : w' ∈ S)
    (hnear : Near Z g B (wordVal e w))
    (hfel : ∀ t : ℕ, (wordVal e (w.take t))⁻¹ * wordVal e (w'.take t) ∈ K) :
    w'.length ≤ w.length + C := by
  by_contra hlt
  push Not at hlt
  have h1 : ((fun t => w'.take t) '' (Finset.Icc w.length w'.length : Set ℕ)).encard ≤ C := by
    refine le_trans (Set.encard_le_encard ?_) (hC g hg)
    rintro _ ⟨t, ht, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Icc] at ht
    refine ⟨⟨w'.drop t, by simpa using hw'⟩, ?_⟩
    obtain ⟨z, hz, b, hb, hval⟩ := hnear
    refine ⟨z, hz, _, ⟨b, hb, _, hfel t, rfl⟩, ?_⟩
    rw [List.take_of_length_le ht.1, hval]
    group
  rw [Set.InjOn.encard_image, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc] at h1
  · have : w'.length + 1 - w.length ≤ C := by exact_mod_cast h1
    omega
  · intro s hs t ht hst
    rw [Finset.mem_coe, Finset.mem_Icc] at hs ht
    have := congrArg List.length hst
    simp only [List.length_take] at this
    omega

/-- FACT 2: words near neighbouring elements have the same direction. -/
theorem h3_fact2 [Fintype A] {τ : Type} [Fintype τ] (N : DFA A τ) {e : A → G} {K : Set G}
    (hK : K.Finite) {n C J k : ℕ} (hn : ∀ j, 0 < j → j ≤ K.ncard → j ∣ n)
    (hJ : C + Fintype.card τ + per N * (K.ncard + 1) ≤ J) {w w' : List A}
    (hlen : w.length ≤ w'.length) (hdiff : w'.length ≤ w.length + C)
    (hfel : ∀ t : ℕ, (wordVal e (w.take t))⁻¹ * wordVal e (w'.take t) ∈ K)
    (hw : k + J ≤ w.length)
    (hg : ∀ j ≤ J, Good N (N.eval (w.take (w.length - k - j))))
    (hg' : ∀ j ≤ J, Good N (N.eval (w'.take (w'.length - k - j)))) :
    h3_dir N e n (w.take (w.length - k)) = h3_dir N e n (w'.take (w'.length - k)) := by
  obtain ⟨T, hT⟩ : ∃ T, T = w.length - k := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T', T' = w'.length - k := ⟨_, rfl⟩
  rw [← hT] at hg ⊢
  rw [← hT'] at hg' ⊢
  have hmono : ∀ j ≤ K.ncard + 1, per N * j ≤ per N * (K.ncard + 1) :=
    fun j hj => Nat.mul_le_mul_left _ hj
  have b1 : ∀ j, 1 ≤ j → j ≤ K.ncard + 1 → _ := fun j h1 h2 =>
    h3_back N e (w := w) (T := T) (J := J) (j := j) (by omega) (by omega) hg h1
      (by have := hmono j h2; omega)
  have b2 : ∀ j, 1 ≤ j → j ≤ K.ncard + 1 → _ := fun j h1 h2 =>
    h3_back N e (w := w') (T := T) (J := Fintype.card τ + per N * (K.ncard + 1)) (j := j)
      (by omega) (by omega)
      (by
        intro i hi
        have := hg' (T' - T + i) (by omega)
        rwa [show T' - (T' - T + i) = T - i by omega] at this) h1
      (by have := hmono j h2; omega)
  have c2 := (b2 1 le_rfl (by omega)).1
  have hfwd := h3_dir_fwd N e n (w := w') (T := T) (T' := T') (by omega) (by omega)
    (by
      intro t h1 h2
      have := hg' (T' - t) (by omega)
      rwa [show T' - (T' - t) = t by omega] at this) c2
  rw [hfwd]
  unfold h3_dir
  generalize wordVal e (loop N (N.eval (w.take T))) = x at b1 ⊢
  generalize wordVal e (loop N (N.eval (w'.take T))) = x' at b2 ⊢
  obtain ⟨d, hd⟩ : ∃ d, d = (wordVal e (w.take T))⁻¹ * wordVal e (w'.take T) := ⟨_, rfl⟩
  have hq : wordVal e (w'.take T) = wordVal e (w.take T) * d := by rw [hd]; group
  have hmem : ∀ j, 1 ≤ j → j ≤ K.ncard + 1 → x ^ j * d * (x' ^ j)⁻¹ ∈ K := by
    intro j h1 h2
    have := hfel (T - per N * j)
    rw [(b1 j h1 h2).2, (b2 j h1 h2).2, hq] at this
    convert this using 1
    group
  have claim : ∀ i j, i < j → j ≤ K.ncard → x ^ (i + 1) * d * (x' ^ (i + 1))⁻¹ =
      x ^ (j + 1) * d * (x' ^ (j + 1))⁻¹ → d * x' ^ n = x ^ n * d := by
    intro i j hij hj heq
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hij
    obtain ⟨s, hs⟩ := hn (r + 1) (by omega) (by omega)
    have h1 : SemiconjBy d (x' ^ (r + 1)) (x ^ (r + 1)) := by
      rw [show i + r + 1 + 1 = (i + 1) + (r + 1) by omega, pow_add x (i + 1) (r + 1),
        pow_add x' (i + 1) (r + 1), mul_inv_rev] at heq
      have h2 : d = x ^ (r + 1) * d * (x' ^ (r + 1))⁻¹ := by
        have h3 := congrArg (fun y => (x ^ (i + 1))⁻¹ * y * x' ^ (i + 1)) heq
        simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at h3
        rw [mul_assoc]
        exact h3
      change d * x' ^ (r + 1) = x ^ (r + 1) * d
      nth_rewrite 1 [h2]
      group
    have h2 := h1.pow_right s
    rw [← pow_mul, ← pow_mul, ← hs] at h2
    exact h2
  have hfin : d * x' ^ n = x ^ n * d := by
    obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (K.ncard + 1)) (t := hK.toFinset)
      (f := fun j => x ^ (j + 1) * d * (x' ^ (j + 1))⁻¹)
      (by rw [← Set.ncard_eq_toFinset_card K hK]; simp)
      (by
        intro j hj
        rw [Finset.coe_range, Set.mem_Iio] at hj
        simpa using hmem (j + 1) (by omega) (by omega))
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact claim i j h (by omega) heq
    · exact claim j i h (by omega) heq.symm
  rw [hq]
  calc wordVal e (w.take T) * x ^ n * (wordVal e (w.take T))⁻¹
      = wordVal e (w.take T) * (x ^ n * d) * d⁻¹ * (wordVal e (w.take T))⁻¹ := by group
    _ = _ := by rw [← hfin]; group

theorem h3_wv_append (e : A → G) (u w : List A) :
    wordVal e (u ++ w) = wordVal e u * wordVal e w := by
  simp [wordVal]

theorem h3_wv_pw (e : A → G) (x : List A) (n : ℕ) :
    wordVal e (pw x n) = wordVal e x ^ n := by
  induction n with
  | zero => simp [pw, wordVal]
  | succ n ih =>
    have : pw x (n + 1) = x ++ pw x n := by simp [pw, List.replicate_succ]
    rw [this, h3_wv_append, ih, pow_succ']

theorem h3_near_take {e : A → G} {Z : Subgroup G} {B : Set G} {g : G} {w : List A} {j R : ℕ}
    (hj : j ≤ w.length) (hjR : j ≤ R) (h : Near Z g B (wordVal e w)) :
    Near Z g (Set.image2 (fun b u => b * (wordVal e u)⁻¹) B {u : List A | u.length ≤ R})
      (wordVal e (w.take (w.length - j))) := by
  obtain ⟨z, hz, b, hb, hval⟩ := h
  refine ⟨z, hz, _, ⟨b, hb, w.drop (w.length - j), ?_, rfl⟩, ?_⟩
  · change (w.drop (w.length - j)).length ≤ R
    rw [List.length_drop]; omega
  · have h1 : wordVal e w = wordVal e (w.take (w.length - j)) *
        wordVal e (w.drop (w.length - j)) := by
      rw [← h3_wv_append, List.take_append_drop]
    rw [← mul_assoc, ← hval, h1]
    group

theorem key [Fintype A] {τ : Type} [Fintype τ] (N : DFA A τ) {e : A → G} {H Z : Subgroup G}
    (hgen : ∀ g : G, ∃ w : List A, wordVal e w = g)
    (hfin : H.FiniteIndex) (hZH : Z ≤ H) (hcent : ∀ z ∈ Z, ∀ h ∈ H, z * h = h * z)
    (hmul : Mult e H Z N.accepts) (hfel : Fel e H Z N.accepts) {m} (hm : IsMean H m)
    {B : Set G} (hB : B.Finite)
    (hcov : Null m {g | g ∈ H ∧ ¬ ∃ w ∈ N.accepts, Near Z g B (wordVal e w)})
    (hZ : ¬ Z.FiniteIndex) :
    ∃ (n : ℕ) (z : G) (W B' : Set G), 0 < n ∧ z ∈ H ∧ {x | ∃ η ∈ H, x = η⁻¹ * z * η}.Finite ∧
      W ⊆ H ∧ ¬ Null m W ∧ (∀ y ∈ H, Null m {g | g ∈ W ∧ g * y ∉ W}) ∧ B'.Finite ∧
      ∀ g ∈ W, ∃ p, Cyc N (N.eval p) ∧ Near Z g B' (wordVal e p) ∧
        wordVal e p * wordVal e (loop N (N.eval p)) ^ n * (wordVal e p)⁻¹ = z := by
  have := hfin
  have hFG : Group.FG G := by
    refine Group.fg_iff.2 ⟨Set.range e, ?_, Set.finite_range e⟩
    rw [eq_top_iff]
    intro g _
    obtain ⟨w, rfl⟩ := hgen g
    refine Subgroup.list_prod_mem _ ?_
    intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact Subgroup.subset_closure ⟨a, rfl⟩
  obtain ⟨Y0, hY0, hY0f⟩ := (Subgroup.fg_iff H).1 ((Group.fg_iff_subgroup_fg H).1 inferInstance)
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = insert 1 Y0 := ⟨_, rfl⟩
  have hY1 : (1 : G) ∈ Y := by rw [hYdef]; exact Set.mem_insert _ _
  have hYf : Y.Finite := by rw [hYdef]; exact hY0f.insert 1
  have hYH : Subgroup.closure Y = H := by rw [hYdef, Subgroup.closure_insert_one, hY0]
  have hYsub : ∀ y ∈ Y, y ∈ H := fun y hy => by
    rw [← hYH]; exact Subgroup.subset_closure hy
  have hB0 : (Set.image2 (fun y b => y * b) Y B).Finite := hYf.image2 _ hB
  obtain ⟨K, hK, hKf⟩ := hfel _ hB0
  obtain ⟨n, hndef⟩ : ∃ n, n = K.ncard.factorial * H.index.factorial := ⟨_, rfl⟩
  have hn0 : 0 < n := by
    rw [hndef]; exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hnK : ∀ j, 0 < j → j ≤ K.ncard → j ∣ n := fun j h1 h2 => by
    rw [hndef]; exact (Nat.dvd_factorial h1 h2).mul_right _
  have hnH : ∀ a : G, a ^ n ∈ H := by
    intro a
    obtain ⟨r, h1, h2, h3⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hfin.index_ne_zero a
    obtain ⟨s, hs⟩ : r ∣ n := by
      rw [hndef]; exact (Nat.dvd_factorial h1 h2).mul_left _
    rw [hs, pow_mul]
    exact H.pow_mem h3 s
  obtain ⟨C, hC⟩ := mult_pref N hmul _ (hB0.image2 (fun b k => b * k) hK)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = Fintype.card τ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = C + k + per N * (K.ncard + 1) := ⟨_, rfl⟩
  have hB2 : (Set.image2 (fun b u => b * (wordVal e u)⁻¹) B
      {u : List A | u.length ≤ k + J}).Finite := hB.image2 _ (List.finite_length_le A (k + J))
  obtain ⟨R, hR⟩ : ∃ R : G → G → Prop, ∀ g c, R g c ↔ ∃ w ∈ N.accepts, Near Z g B (wordVal e w) ∧
      k + J ≤ w.length ∧ (∀ j ≤ J, Good N (N.eval (w.take (w.length - k - j)))) ∧
      h3_dir N e n (w.take (w.length - k)) = c := ⟨_, fun g c => Iff.rfl⟩
  have F1 : Null m {g | g ∈ H ∧ ¬ ∃ c, R g c} := by
    refine Null.mono hm ?_ (Null.union hm hcov (Null.union hm
      (h3_short_ae (e := e) hfin hZH hcent hZ hm hB (k + J)) (h3_good_ae N (e := e) hfin hZH hcent hmul hm hB2)))
    intro g hg h1
    replace h1 := h1.2
    by_cases h2 : ∃ w ∈ N.accepts, Near Z g B (wordVal e w)
    · obtain ⟨w, hw, hnear⟩ := h2
      by_cases h3 : w.length < k + J
      · exact Or.inr (Or.inl ⟨hg, w, h3, hnear⟩)
      · by_cases h4 : ∀ j ≤ J, Good N (N.eval (w.take (w.length - k - j)))
        · exact absurd ⟨_, (hR _ _).2 ⟨w, hw, hnear, by omega, h4, rfl⟩⟩ h1
        · push Not at h4
          obtain ⟨j, hj, h5⟩ := h4
          refine Or.inr (Or.inr ⟨hg, w.take (w.length - k - j), ?_, ?_, h5⟩)
          · refine live_of_long N (w := w.drop (w.length - k - j)) ?_ ?_
            · change N.evalFrom (N.evalFrom N.start _) _ ∈ N.accept
              rw [← DFA.evalFrom_of_append, List.take_append_drop]
              exact hw
            · rw [List.length_drop]; omega
          · rw [Nat.sub_sub]
            exact h3_near_take (by omega) (by omega) hnear
    · exact Or.inl ⟨hg, h2⟩
  have F2 : ∀ g ∈ H, ∀ y ∈ Y, ∀ c c', R g c → R (g * y) c' → c = c' := by
    intro g hg y hy c c' h1 h2
    obtain ⟨w, hw, hnear, hl, hgood, rfl⟩ := (hR _ _).1 h1
    obtain ⟨w', hw', hnear', hl', hgood', rfl⟩ := (hR _ _).1 h2
    have hn1 : Near Z g (Set.image2 (fun y b => y * b) Y B) (wordVal e w) := by
      obtain ⟨z, hz, b, hb, hval⟩ := hnear
      exact ⟨z, hz, _, ⟨1, hY1, b, hb, rfl⟩, by simpa using hval⟩
    have hn2 : Near Z g (Set.image2 (fun y b => y * b) Y B) (wordVal e w') := by
      obtain ⟨z, hz, b, hb, hval⟩ := hnear'
      refine ⟨z, hz, _, ⟨y, hy, b, hb, rfl⟩, ?_⟩
      rw [hval, mul_assoc g y z, ← hcent z hz y (hYsub y hy)]
      group
    rcases le_total w.length w'.length with h | h
    · have hf := hKf g hg w hw w' hw' hn1 hn2
      exact h3_fact2 N hK hnK (by omega) h (h3_len hC hg hw' hn1 hf) hf hl hgood hgood'
    · have hf := hKf g hg w' hw' w hw hn2 hn1
      exact (h3_fact2 N hK hnK (by omega) h (h3_len hC hg hw hn2 hf) hf hl' hgood' hgood).symm
  have hE : ({x | x ∈ H ∧ x ∈ Set.image2 (fun b s => b * wordVal e (loop N s) ^ n * b⁻¹)
      (Set.image2 (fun b u => b * (wordVal e u)⁻¹) B {u : List A | u.length ≤ k + J})
      (Set.univ : Set τ)}).Finite :=
    (hB2.image2 _ Set.finite_univ).subset fun x hx => hx.2
  have F3 : ∀ g ∈ H, ∀ c, R g c → g⁻¹ * c * g ∈
      {x | x ∈ H ∧ x ∈ Set.image2 (fun b s => b * wordVal e (loop N s) ^ n * b⁻¹)
      (Set.image2 (fun b u => b * (wordVal e u)⁻¹) B {u : List A | u.length ≤ k + J})
      (Set.univ : Set τ)} := by
    intro g hg c h1
    obtain ⟨w, hw, hnear, hl, hgood, rfl⟩ := (hR _ _).1 h1
    obtain ⟨z, hz, b, hb, hval⟩ := h3_near_take (j := k) (R := k + J) (by omega) (by omega) hnear
    have h2 : b * wordVal e (loop N (N.eval (w.take (w.length - k)))) ^ n * b⁻¹ ∈ H := by
      rw [← conj_pow]; exact hnH _
    have h3 : g⁻¹ * h3_dir N e n (w.take (w.length - k)) * g =
        b * wordVal e (loop N (N.eval (w.take (w.length - k)))) ^ n * b⁻¹ := by
      unfold h3_dir
      rw [hval]
      generalize wordVal e (loop N (N.eval (w.take (w.length - k)))) = x at h2 ⊢
      have h4 := hcent z hz _ h2
      calc g⁻¹ * (g * z * b * x ^ n * (g * z * b)⁻¹) * g
          = z * (b * x ^ n * b⁻¹) * z⁻¹ := by group
        _ = _ := by rw [h4]; group
    rw [h3]
    exact ⟨h2, b, hb, _, Set.mem_univ _, rfl⟩
  obtain ⟨z, hzH, hzfin, hpos, hinv⟩ := h3_select hm hY1 hYH R hE (fun x hx => hx.1) F1 F2 F3
  refine ⟨n, z, {g | g ∈ H ∧ R g z}, _, hn0, hzH, hzfin, fun g hg => hg.1, hpos, hinv, hB2, ?_⟩
  rintro g ⟨hg, h1⟩
  obtain ⟨w, hw, hnear, hl, hgood, h2⟩ := (hR _ _).1 h1
  have hper : per N * 1 ≤ per N * (K.ncard + 1) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨w.take (w.length - k), ?_, h3_near_take (by omega) (by omega) hnear, h2⟩
  exact (h3_back N e (w := w) (T := w.length - k) (J := J) (j := 1) (by omega) (by omega) hgood
    le_rfl (by omega)).1

theorem h3_pw_add (x : List A) (a b : ℕ) : pw x (a + b) = pw x a ++ pw x b := by
  unfold pw
  rw [List.replicate_add, List.flatten_append]

theorem h3_pw_ne_nil {x : List A} (hx : x ≠ []) {n : ℕ} (hn : 0 < n) : pw x n ≠ [] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [pw, List.replicate_succ, hx]

theorem h3_pw_loop {M : DFA A σ} {t : σ} {x : List A} (h : M.evalFrom t x = t) (n : ℕ) :
    M.evalFrom t (pw x n) = t := by
  induction n with
  | zero => simp [pw]
  | succ n ih =>
    have : pw x (n + 1) = x ++ pw x n := by simp [pw, List.replicate_succ]
    rw [this, DFA.evalFrom_of_append, h, ih]

theorem h3_pw_length (x : List A) (n : ℕ) : (pw x n).length = n * x.length := by
  simp [pw]

/-- Two loops at one state whose values commute have equal powers. -/
theorem h3_loop_claim {e : A → G} {M : DFA A σ} (hinj : Set.InjOn (wordVal e) M.accepts)
    {p s : List A} {t : σ} (hp : M.eval p = t) (hs : M.evalFrom t s ∈ M.accept) {U V : List A}
    (hU : M.evalFrom t U = t) (hV : M.evalFrom t V = t)
    (hc : Commute (wordVal e U) (wordVal e V)) :
    wordVal e U ^ V.length = wordVal e V ^ U.length := by
  have h1 : ∀ U' V' : List A, M.evalFrom t U' = t → M.evalFrom t V' = t →
      p ++ (U' ++ (V' ++ s)) ∈ M.accepts := by
    intro U' V' h1 h2
    change M.evalFrom M.start _ ∈ M.accept
    rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, DFA.evalFrom_of_append]
    change M.evalFrom (M.evalFrom (M.evalFrom (M.eval p) U') V') s ∈ M.accept
    rw [hp, h1, h2]; exact hs
  have h2 := h1 _ _ (h3_pw_loop hU V.length) (h3_pw_loop hV U.length)
  have h3 := h1 _ _ (h3_pw_loop hV U.length) (h3_pw_loop hU V.length)
  have h4 := hinj h2 h3 (by
    simp only [h3_wv_append, h3_wv_pw]
    have := (hc.pow_pow V.length U.length).eq
    rw [← mul_assoc (wordVal e U ^ V.length), this, mul_assoc])
  have h5 := (List.append_inj (List.append_cancel_left h4) (by
    rw [h3_pw_length, h3_pw_length, mul_comm])).1
  rw [← h3_wv_pw, ← h3_wv_pw, h5]

/-- A power of any element commutes with an element that has finitely many conjugates. -/
theorem h3_fc_pow {u : G} (hfc : {x | ∃ g : G, x = g⁻¹ * u * g}.Finite) (g : G) :
    ∃ c, 0 < c ∧ Commute (g ^ c) u := by
  have h1 : ¬ Function.Injective (fun k : ℕ => (g ^ k)⁻¹ * u * g ^ k) := fun h =>
    Set.infinite_range_of_injective h (hfc.subset (by rintro _ ⟨k, rfl⟩; exact ⟨g ^ k, rfl⟩))
  have claim : ∀ a b : ℕ, a < b → (g ^ a)⁻¹ * u * g ^ a = (g ^ b)⁻¹ * u * g ^ b →
      ∃ c, 0 < c ∧ Commute (g ^ c) u := by
    intro a b hab h
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hab
    refine ⟨r + 1, Nat.succ_pos _, ?_⟩
    rw [show a + r + 1 = (r + 1) + a by omega, pow_add g (r + 1) a, mul_inv_rev] at h
    have h2 : u = (g ^ (r + 1))⁻¹ * u * g ^ (r + 1) := by
      have h3 := congrArg (fun y => g ^ a * y * (g ^ a)⁻¹) h
      simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at h3
      rw [mul_assoc]
      exact h3
    change g ^ (r + 1) * u = u * g ^ (r + 1)
    nth_rewrite 1 [h2]
    group
  rw [Function.Injective] at h1
  push Not at h1
  obtain ⟨a, b, h2, h3⟩ := h1
  rcases lt_or_gt_of_ne h3 with h | h
  · exact claim a b h h2
  · exact claim b a h h2.symm

/-- Loops at one state of M commute as words up to powers as soon as one has an FC power. -/
theorem dep_step [Finite σ] {e : A → G} {M : DFA A σ} (hinj : Set.InjOn (wordVal e) M.accepts)
    {Z Z' : Subgroup G} {S : Set (List A)} {i : ℕ}
    (hpre : ∀ v ∈ S, ∃ q, v ++ q ∈ M.accepts)
    (hdep : ∀ v ∈ S, ∃ D : Finset σ, D.card = i ∧ ∀ t ∈ D, DepAt e M Z v t)
    {v x : List A} (hx : x ≠ []) (hv : ∀ j, v ++ pw x j ∈ Pref S) {n : ℕ} (hn : 0 < n) {z : G}
    (hz : wordVal e v * wordVal e x ^ n * (wordVal e v)⁻¹ = z)
    (hfc : {x | ∃ g : G, x = g⁻¹ * z * g}.Finite) (hord : ∀ k, 0 < k → z ^ k ∉ Z)
    (hZZ : Z ≤ Z') (hzZ : z ∈ Z') :
    ∃ D : Finset σ, D.card = i + 1 ∧ ∀ t ∈ D, DepAt e M Z' v t := by
  classical
  obtain ⟨j0, a0, ha0, heq⟩ : ∃ j0 a0, 0 < a0 ∧
      M.eval (v ++ pw x j0) = M.eval (v ++ pw x (j0 + a0)) := by
    obtain ⟨a, b, h1, h2⟩ := Finite.exists_ne_map_eq_of_infinite (fun j => M.eval (v ++ pw x j))
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨a, b - a, by omega, by rw [Nat.add_sub_cancel' h.le]; exact h2⟩
    · exact ⟨b, a - b, by omega, by rw [Nat.add_sub_cancel' h.le]; exact h2.symm⟩
  obtain ⟨t', ht'⟩ : ∃ t', t' = M.eval (v ++ pw x j0) := ⟨_, rfl⟩
  have hX : M.evalFrom t' (pw x a0) = t' := by
    have h1 : M.eval (v ++ pw x (j0 + a0)) = M.evalFrom (M.eval (v ++ pw x j0)) (pw x a0) := by
      rw [h3_pw_add, ← List.append_assoc]
      exact DFA.evalFrom_of_append _ _ _ _
    rw [ht', ← h1]; exact heq.symm
  obtain ⟨q, hq⟩ := hv j0
  obtain ⟨q', hq'⟩ := hpre _ hq
  obtain ⟨D, hD, hDt⟩ := hdep _ hq
  have hs : M.evalFrom t' (q ++ q') ∈ M.accept := by
    have : M.evalFrom M.start (v ++ pw x j0 ++ q ++ q') ∈ M.accept := hq'
    rw [List.append_assoc (v ++ pw x j0), DFA.evalFrom_of_append] at this
    rw [ht']; exact this
  have hzv : ∀ k, wordVal e v * wordVal e x ^ (n * k) * (wordVal e v)⁻¹ = z ^ k := by
    intro k
    rw [← hz, conj_pow, pow_mul]
  have hnot : t' ∉ D := by
    intro hmem
    obtain ⟨y, x1, a, ha, hx1, h1, h2, h3⟩ := hDt t' hmem
    have hY : M.evalFrom t' (q ++ y) = t' := by
      rw [List.append_assoc (v ++ pw x j0), DFA.eval, DFA.evalFrom_of_append] at h1
      nth_rewrite 1 [ht']; exact h1
    have hfc' : {y | ∃ g : G, y = g⁻¹ * (wordVal e x ^ n) * g}.Finite := by
      refine hfc.subset ?_
      rintro _ ⟨g, rfl⟩
      refine ⟨wordVal e v * g, ?_⟩
      rw [← hz]; group
    -- powers of a loop agree with powers of X
    have hloop : ∀ U : List A, U ≠ [] → M.evalFrom t' U = t' →
        ∃ r s, 0 < r ∧ 0 < s ∧ wordVal e U ^ r = wordVal e (pw x a0) ^ s := by
      intro U hU0 hU
      obtain ⟨c, hc, hcom⟩ := h3_fc_pow hfc' (wordVal e U)
      have h4 := h3_loop_claim hinj ht'.symm hs (h3_pw_loop hU c) (h3_pw_loop hX n) (by
        rw [h3_wv_pw, h3_wv_pw, h3_wv_pw, ← pow_mul, mul_comm a0 n, pow_mul]
        exact hcom.pow_right a0)
      rw [h3_wv_pw, h3_wv_pw e (pw x a0), ← pow_mul, ← pow_mul] at h4
      exact ⟨_, _, Nat.mul_pos hc (List.length_pos_iff.2 (h3_pw_ne_nil
        (h3_pw_ne_nil hx ha0) hn)), Nat.mul_pos hn (List.length_pos_iff.2
        (h3_pw_ne_nil hU0 hc)), h4⟩
    obtain ⟨r, s, hr, hs', hrs⟩ := hloop x1 hx1 h2
    obtain ⟨s2, hs2, hcom⟩ : ∃ s2, 0 < s2 ∧
        Commute (wordVal e (q ++ y)) (wordVal e (pw x a0) ^ s2) := by
      by_cases hY0 : q ++ y = []
      · refine ⟨1, one_pos, ?_⟩
        rw [hY0]
        simp [wordVal]
      · obtain ⟨r2, s2, -, h5, h6⟩ := hloop _ hY0 hY
        exact ⟨s2, h5, by rw [← h6]; exact Commute.self_pow _ _⟩
    refine hord (a0 * (s2 * (s * a))) (by positivity) ?_
    have h7 := Z.pow_mem h3 (r * (s2 * n))
    rw [conj_pow, ← pow_mul] at h7
    convert h7 using 1
    rw [← hzv, List.append_assoc (v ++ pw x j0), h3_wv_append e (v ++ pw x j0),
      h3_wv_append e v, h3_wv_pw]
    have h8 : wordVal e x1 ^ (a * (r * (s2 * n))) =
        (wordVal e (pw x a0) ^ s2) ^ (s * a * n) := by
      rw [show a * (r * (s2 * n)) = r * (a * s2 * n) by ring, pow_mul, hrs, ← pow_mul, ← pow_mul]
      congr 1; ring
    have h9 := (hcom.pow_right (s * a * n)).eq
    rw [h8]
    have h10 : (wordVal e (pw x a0) ^ s2) ^ (s * a * n) =
        wordVal e x ^ (n * (a0 * (s2 * (s * a)))) := by
      rw [h3_wv_pw, ← pow_mul, ← pow_mul]
      congr 1; ring
    rw [h10] at h9 ⊢
    generalize wordVal e (q ++ y) = Y at h9 ⊢
    generalize n * (a0 * (s2 * (s * a))) = k at h9 ⊢
    calc wordVal e v * wordVal e x ^ k * (wordVal e v)⁻¹
        = wordVal e v * wordVal e x ^ j0 * (wordVal e x ^ k * Y) * Y⁻¹ *
            (wordVal e v * wordVal e x ^ j0)⁻¹ := by group
      _ = _ := by rw [← h9]; group
  refine ⟨insert t' D, by rw [Finset.card_insert_of_notMem hnot, hD], ?_⟩
  intro t ht
  rcases Finset.mem_insert.1 ht with rfl | ht
  · refine ⟨pw x j0, pw x a0, n, hn, h3_pw_ne_nil hx ha0, ht'.symm, hX, ?_⟩
    have h1 : wordVal e (v ++ pw x j0) * wordVal e (pw x a0) ^ n *
        (wordVal e (v ++ pw x j0))⁻¹ = z ^ a0 := by
      rw [← hzv, h3_wv_append, h3_wv_pw, h3_wv_pw]
      generalize wordVal e x = X
      rw [← pow_mul, mul_comm a0 n]
      group
    rw [h1]
    exact Z'.pow_mem hzZ _
  · obtain ⟨y, x1, a, ha, hx1, h1, h2, h3⟩ := hDt t ht
    refine ⟨pw x j0 ++ q ++ y, x1, a, ha, hx1, ?_, h2, ?_⟩
    · simpa only [List.append_assoc] using h1
    · simpa only [List.append_assoc] using hZZ h3

/-! ## Part 4: stages -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/mo-393590.R1.H1.lean (via LTS Wiki)
namespace NormalLanguage

/-- Displacements are expressed in coordinates based at the first point. -/
lemma displacement {e : A → G} {k : ℕ} {g h : G} (d : WordDistLE e k g h) :
    WordDistLE e k 1 (g⁻¹ * h) := by
  obtain ⟨l, hl, ha, rfl⟩ := d
  exact ⟨l, hl, ha, by simp⟩

/-- There are only finitely many displacements with length at most k. -/
lemma finite_ball [Fintype A] (e : A → G) (k : ℕ) : Set.Finite {g | WordDistLE e k 1 g} := by
  have hs := (Set.finite_range e).union (Set.finite_range (fun a => (e a)⁻¹))
  induction k with
  | zero =>
    refine (Set.finite_singleton (1 : G)).subset ?_
    rintro g ⟨l, hl, _, rfl⟩
    have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [he]
  | succ k ih =>
    refine ((Set.finite_singleton (1 : G)).union (hs.image2 (· * ·) ih)).subset ?_
    rintro g ⟨l, hl, ha, rfl⟩
    cases l with
    | nil => simp
    | cons x xs =>
      right
      refine ⟨x, ?_, xs.prod, ⟨xs, by simpa using hl, ?_, one_mul _⟩, by simp⟩
      · rcases ha x (by simp) with hx | ⟨a, eq⟩
        · exact Or.inl hx
        · exact Or.inr ⟨a, by simp [eq]⟩
      · intro a h
        exact ha a (List.mem_cons_of_mem _ h)

lemma val_append (e : A → G) (u w : List A) :
    wordVal e (u ++ w) = wordVal e u * wordVal e w := by
  simp [wordVal]

lemma generate (e : A → G) (w : List A) : WordDistLE e w.length 1 (wordVal e w) := by
  refine ⟨w.map e, by simp, ?_, one_mul _⟩
  intro g hg
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  exact Or.inl ⟨a, rfl⟩

lemma eval_append (M : DFA A σ) (u w : List A) :
    M.eval (u ++ w) = M.evalFrom (M.eval u) w :=
  M.evalFrom_of_append M.start u w

section Order

variable [LinearOrder A]

/-- Compare first by length, then by lexicographic order. -/
def earlier (v u : List A) : Prop := v.length < u.length ∨ v.length = u.length ∧ v < u

lemma lex_split {u v : List A} (h : v.length = u.length) (x y : List A) :
    v ++ y < u ++ x ↔ v < u ∨ v = u ∧ y < x := by
  induction v generalizing u with
  | nil =>
    have : u = [] := List.length_eq_zero_iff.mp h.symm
    subst u
    simp
  | cons a v ih =>
    cases u with
    | nil => simp at h
    | cons b u =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, List.cons_lt_cons_iff, List.cons.injEq, ih h]
      tauto

/-- Keep the first representative of each group element in the original language. -/
def normal (e : A → G) (M : DFA A σ) : Language A :=
  {u | u ∈ M.accepts ∧ ∀ v ∈ M.accepts, wordVal e v = wordVal e u → ¬ earlier v u}

lemma exists_normal [Fintype A] {e : A → G} {M : DFA A σ}
    (surj : ∀ g : G, ∃ w ∈ M.accepts, wordVal e w = g) (g : G) :
    ∃ w ∈ normal e M, wordVal e w = g := by
  have wf : WellFounded (List.Shortlex ((· < ·) : A → A → Prop)) :=
    List.Shortlex.wf wellFounded_lt
  obtain ⟨w, ⟨hw, vw⟩, small⟩ :=
    wf.has_min {v : List A | v ∈ M.accepts ∧ wordVal e v = g} (surj g)
  refine ⟨w, ⟨hw, ?_⟩, vw⟩
  intro v hv eq
  exact fun h => small v ⟨hv, eq.trans vw⟩ (List.shortlex_def.mpr h)

lemma unique_normal (e : A → G) (M : DFA A σ) :
    Set.InjOn (wordVal e) (normal e M : Set (List A)) := by
  intro u hu v hv eq
  have h₁ := hu.2 v hv.1 eq.symm
  have h₂ := hv.2 u hu.1 eq
  unfold earlier at h₁ h₂
  have h : u.length = v.length := by omega
  exact le_antisymm (le_of_not_gt fun t => h₁ (.inr ⟨h.symm, t⟩))
    (le_of_not_gt fun t => h₂ (.inr ⟨h, t⟩))

/-- Each comparison records whether the second prefix has ended, and how it
compares with the first prefix if the lengths coincide. -/
def profile (e : A → G) (M : DFA A σ) (k : ℕ) (u : List A) (s : σ)
    (d : {g : G // WordDistLE e k 1 g}) (short less same : Prop) : Prop :=
  ∃ v : List A, v.length ≤ u.length ∧ M.eval v = s ∧
    (wordVal e u)⁻¹ * wordVal e v = d.val ∧
    (v.length < u.length ↔ short) ∧ (v < u ↔ less) ∧ (v = u ↔ same)

lemma profile_range [Fintype A] [Fintype σ] (e : A → G) (M : DFA A σ) (k : ℕ) :
    (Set.range (fun u => (M.eval u, profile e M k u))).Finite := by
  classical
  let _ : Fintype {g : G // WordDistLE e k 1 g} := (finite_ball e k).fintype
  exact Set.finite_univ.subset (Set.subset_univ _)

lemma transfer_order {u v u' v' x y : List A}
    (hv : v.length ≤ u.length) (hv' : v'.length ≤ u'.length)
    (hs : v'.length < u'.length ↔ v.length < u.length)
    (hl : v' < u' ↔ v < u) (he : v' = u' ↔ v = u)
    (hy : v.length < u.length → y = []) (h : earlier (v ++ y) (u ++ x)) :
    earlier (v' ++ y) (u' ++ x) := by
  unfold earlier at h ⊢
  simp only [List.length_append] at h ⊢
  by_cases b : v.length < u.length
  · have := hs.mpr b
    rw [hy b]
    left
    simp only [List.length_nil]
    omega
  · have b' := mt hs.mp b
    have e₁ : v.length = u.length := by omega
    have e₂ : v'.length = u'.length := by omega
    rcases h with h | ⟨len, cmp⟩
    · left
      omega
    · right
      refine ⟨by omega, (lex_split e₂ x y).mpr ?_⟩
      rw [hl, he]
      exact (lex_split e₁ x y).mp cmp

/-- Prefixes of representatives of adjacent elements stay a bounded distance apart. -/
def Fellow (e : A → G) (M : DFA A σ) (k : ℕ) : Prop :=
  ∀ u ∈ M.accepts, ∀ v ∈ M.accepts, WordDistLE e 1 (wordVal e u) (wordVal e v) →
    ∀ t, WordDistLE e k (wordVal e (u.take t)) (wordVal e (v.take t))

omit [LinearOrder A] in
lemma transfer_accept {M : DFA A σ} {u u' x : List A} (eq : M.eval u = M.eval u')
    (h : u ++ x ∈ M.accepts) : u' ++ x ∈ M.accepts := by
  rw [DFA.mem_accepts, eval_append, eq] at h
  rwa [DFA.mem_accepts, eval_append]

/-- Transfer a competing word at the cut between the prefix and the suffix.
A shorter competitor may have finished before the cut. In that case the
transferred prefix is already an entire word. -/
lemma transfer_normal {e : A → G} {M : DFA A σ} {k : ℕ} (h : Fellow e M k)
    {u u' x : List A} (eq : M.eval u = M.eval u') (hp : profile e M k u = profile e M k u')
    (hu : u ++ x ∈ normal e M) : u' ++ x ∈ normal e M := by
  have hu' := transfer_accept eq hu.1
  refine ⟨hu', ?_⟩
  intro z hz ev cmp
  let v := z.take u'.length
  let y := z.drop u'.length
  have hv : v.length ≤ u'.length := by simp [v]
  have hxy : v ++ y = z := List.take_append_drop _ _
  have hprefix : WordDistLE e k (wordVal e u') (wordVal e v) := by
    have hdist : WordDistLE e 1 (wordVal e (u' ++ x)) (wordVal e z) :=
      ⟨[], by simp, by simp, by simp [ev]⟩
    have hh := h _ hu' _ hz hdist u'.length
    simpa [List.take_append, v] using hh
  let d : {g : G // WordDistLE e k 1 g} := ⟨_, displacement hprefix⟩
  have hex : profile e M k u (M.eval v) d (v.length < u'.length) (v < u') (v = u') := by
    rw [hp]
    exact ⟨v, hv, rfl, rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  obtain ⟨w, hw, st, val, hs, hl, he⟩ := hex
  have hy : v.length < u'.length → y = [] := by
    simp only [v, List.length_take]
    intro hlt
    exact List.drop_eq_nil_of_le (by omega)
  rw [← hxy] at hz ev cmp
  refine hu.2 (w ++ y) (transfer_accept st.symm hz) ?_ (transfer_order hv hw hs hl he hy cmp)
  rw [val_append, val_append] at ev ⊢
  change (wordVal e u)⁻¹ * wordVal e w = (wordVal e u')⁻¹ * wordVal e v at val
  rw [inv_mul_eq_iff_eq_mul.mp val, mul_assoc, mul_assoc, ev, inv_mul_cancel_left]

/-- Words with the same state and comparison profile have the same left quotient. -/
lemma regular_normal [Fintype A] [Fintype σ] {e : A → G} {M : DFA A σ} {k : ℕ}
    (h : Fellow e M k) : (normal e M).IsRegular := by
  let key := fun u => (M.eval u, profile e M k u)
  have fact : Function.FactorsThrough (normal e M).leftQuotient key := by
    intro u v huv
    obtain ⟨eq, hp⟩ := Prod.mk.inj huv
    ext x
    simp only [Language.mem_leftQuotient]
    exact ⟨transfer_normal h eq hp, transfer_normal h eq.symm hp.symm⟩
  obtain ⟨f, hf⟩ := (Function.factorsThrough_iff _).mp fact
  apply Language.isRegular_iff_finite_range_leftQuotient.mpr
  rw [hf, Set.range_comp]
  exact (profile_range e M k).image f

end Order

end NormalLanguage

theorem centralizer_finiteIndex {H : Subgroup G} (hfin : H.FiniteIndex) {z : G}
    (hz : {x | ∃ η ∈ H, x = η⁻¹ * z * η}.Finite) :
    (H ⊓ Subgroup.centralizer {z}).FiniteIndex := by
  have : Finite {x | ∃ η ∈ H, x = η⁻¹ * z * η} := hz
  let f (q : H ⧸ (Subgroup.centralizer {z}).subgroupOf H) : {x | ∃ η ∈ H, x = η⁻¹ * z * η} :=
    ⟨(q.out : G) * z * (q.out : G)⁻¹, (q.out : G)⁻¹, H.inv_mem q.out.2, by rw [inv_inv]⟩
  have hf : Function.Injective f := by
    intro q q' h
    have h1 : (q.out : G) * z * (q.out : G)⁻¹ = (q'.out : G) * z * (q'.out : G)⁻¹ :=
      congrArg Subtype.val h
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.mpr ?_
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff, Subgroup.coe_mul,
      Subgroup.coe_inv]
    have h2 : (q.out : G)⁻¹ * ((q.out : G) * z * (q.out : G)⁻¹) * (q'.out : G) =
        (q.out : G)⁻¹ * ((q'.out : G) * z * (q'.out : G)⁻¹) * (q'.out : G) := by rw [h1]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at h2 ⊢
    first | exact h2 | exact h2.symm
  have : Finite (H ⧸ (Subgroup.centralizer {z}).subgroupOf H) := Finite.of_injective f hf
  refine ⟨?_⟩
  rw [← Subgroup.relIndex_mul_index (inf_le_left : H ⊓ Subgroup.centralizer {z} ≤ H),
    Subgroup.inf_relIndex_left]
  exact mul_ne_zero (Subgroup.index_ne_zero_of_finite
    (H := (Subgroup.centralizer {z}).subgroupOf H)) hfin.index_ne_zero

theorem conj_finite {z : G} {H : Subgroup G} (hfin : H.FiniteIndex) (hH : ∀ h ∈ H, h * z = z * h) :
    {x | ∃ g : G, x = g⁻¹ * z * g}.Finite := by
  have : Finite (G ⧸ H) := H.finite_quotient_of_finiteIndex
  refine (Set.finite_range fun q : G ⧸ H => q.out * z * q.out⁻¹).subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
  refine ⟨((g⁻¹ : G) : G ⧸ H), ?_⟩
  change ((g⁻¹ : G) : G ⧸ H).out * z * (((g⁻¹ : G) : G ⧸ H).out)⁻¹ = _
  have h1 := hH h h.2
  calc ((g⁻¹ : G) : G ⧸ H).out * z * (((g⁻¹ : G) : G ⧸ H).out)⁻¹
      = g⁻¹ * ((h : G) * z) * (h : G)⁻¹ * g := by rw [hh]; group
    _ = g⁻¹ * z * g := by rw [h1]; group

theorem stage_bound [Fintype σ] {e : A → G} {M : DFA A σ} {H Z : Subgroup G} {S : Language A}
    {i : ℕ} (h : Stage e M H Z S i) : i ≤ Fintype.card σ := by
  obtain ⟨m, hm, B, _, hn⟩ := h.cov
  obtain ⟨g, hg, hn⟩ := Null.exists_not_mem hm hn
  have h1 : ∃ w ∈ S, Near Z g B (wordVal e w) := by
    by_contra hc
    exact hn ⟨hg, hc⟩
  obtain ⟨w, hw, _⟩ := h1
  obtain ⟨D, hD, _⟩ := h.dep w hw
  rw [← hD]
  exact Finset.card_le_univ D

theorem h1_dist_trans {e : A → G} {a b : ℕ} {x y z : G} (h : WordDistLE e a x y)
    (h' : WordDistLE e b y z) : WordDistLE e (a + b) x z := by
  obtain ⟨l, hl, hA, rfl⟩ := h
  obtain ⟨l', hl', hA', rfl⟩ := h'
  refine ⟨l ++ l', by rw [List.length_append]; omega, ?_, by rw [List.prod_append, mul_assoc]⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hA x hx
  · exact hA' x hx

/-- Representatives of elements at distance r have prefixes at distance r k. -/
theorem h1_chain {e : A → G} {M : DFA A σ} {k : ℕ} (htr : NormalLanguage.Fellow e M k)
    (surj : ∀ g : G, ∃ w ∈ M.accepts, wordVal e w = g) (l : List G)
    (hl : ∀ a ∈ l, a ∈ Set.range e ∨ a⁻¹ ∈ Set.range e) {u v : List A} (hu : u ∈ M.accepts)
    (hv : v ∈ M.accepts) (h : wordVal e u * l.prod = wordVal e v) (t : ℕ) :
    WordDistLE e ((l.length + 1) * k) (wordVal e (u.take t)) (wordVal e (v.take t)) := by
  induction l generalizing u with
  | nil =>
    have h1 := htr u hu v hv ⟨[], by simp, by simp, h⟩ t
    simpa using h1
  | cons a l ih =>
    obtain ⟨w, hw, hwa⟩ := surj (wordVal e u * a)
    have h1 := htr u hu w hw ⟨[a], by simp, by simpa using hl a (by simp), by simp [hwa]⟩ t
    have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hw
      (by rw [hwa, mul_assoc, ← List.prod_cons, h])
    have h3 := h1_dist_trans h1 h2
    have h4 : k + (l.length + 1) * k = ((a :: l).length + 1) * k := by
      rw [List.length_cons]; ring
    rwa [h4] at h3

theorem stage_zero (ha : IsAutomatic G) (hm : IsAmenable G) :
    ∃ (A σ : Type) (_ : Fintype A) (_ : Fintype σ) (e : A → G) (M : DFA A σ),
      Set.InjOn (wordVal e) M.accepts ∧ (∀ g : G, ∃ w : List A, wordVal e w = g) ∧
      Stage e M ⊤ ⊥ M.accepts 0 := by
  classical
  obtain ⟨A, fa, e, L, k, ⟨σ, fs, M, rfl⟩, cover, fellow⟩ := ha
  let _ : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  have hreg := NormalLanguage.regular_normal (e := e) (M := M) (k := k) fellow
  obtain ⟨τ, ft, N, lang⟩ := hreg
  have unique : Set.InjOn (wordVal e) N.accepts := by
    rw [lang]
    exact NormalLanguage.unique_normal e M
  have onto : ∀ g : G, ∃ w ∈ N.accepts, wordVal e w = g := by
    rw [lang]
    exact NormalLanguage.exists_normal cover
  have travel : NormalLanguage.Fellow e N k := by
    unfold NormalLanguage.Fellow
    rw [lang]
    exact fun u hu v hv => fellow u hu.1 v hv.1
  have near {g : G} {B : Set G} {x : G} (h : Near ⊥ g B x) : ∃ b ∈ B, x = g * b := by
    obtain ⟨z, hz, b, hb, rfl⟩ := h
    rw [Subgroup.mem_bot] at hz
    exact ⟨b, hb, by rw [hz, mul_one]⟩
  refine ⟨A, τ, fa, ft, e, N, unique, fun g => ?_, ?_⟩
  · obtain ⟨w, _, hw⟩ := onto g
    exact ⟨w, hw⟩
  refine ⟨inferInstance, bot_le, ?_, ⟨τ, ft, N, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz h _
    rw [Subgroup.mem_bot] at hz
    rw [hz, one_mul, mul_one]
  · intro B hB
    refine ⟨B.ncard, fun g _ => ?_⟩
    rw [hB.cast_ncard_eq]
    refine Set.encard_le_encard_of_injOn (f := fun w => g⁻¹ * wordVal e w) ?_ ?_
    · rintro w ⟨_, hw⟩
      obtain ⟨b, hb, h⟩ := near hw
      change g⁻¹ * wordVal e w ∈ B
      rw [h, inv_mul_cancel_left]
      exact hb
    · intro u hu v hv h
      exact unique hu.1 hv.1 (mul_left_cancel h)
  · intro B hB
    have hd : ∀ d : G, ∃ l : List G, (∀ a ∈ l, a ∈ Set.range e ∨ a⁻¹ ∈ Set.range e) ∧
        l.prod = d := by
      intro d
      obtain ⟨w, _, hw⟩ := onto d
      obtain ⟨l, _, hl, h⟩ := NormalLanguage.generate e w
      exact ⟨l, hl, by rw [← hw, ← h, one_mul]⟩
    choose l hl hld using hd
    refine ⟨⋃ b ∈ B ×ˢ B, {d | WordDistLE e (((l (b.1⁻¹ * b.2)).length + 1) * k) 1 d},
      (hB.prod hB).biUnion fun b _ => NormalLanguage.finite_ball e _, ?_⟩
    intro g _ u hu v hv hgu hgv t
    obtain ⟨b, hb, h⟩ := near hgu
    obtain ⟨b', hb', h'⟩ := near hgv
    refine Set.mem_biUnion (x := (b, b')) ⟨hb, hb'⟩ ?_
    refine NormalLanguage.displacement (h1_chain travel onto _ (hl _) hu hv ?_ t)
    rw [hld, h, h']
    group
  · intro v hv
    exact ⟨[], by rwa [List.append_nil]⟩
  · intro v _
    exact ⟨∅, rfl, fun t ht => absurd ht (Finset.notMem_empty t)⟩
  · obtain ⟨m, hm⟩ := exists_mean hm
    refine ⟨m, hm, {1}, Set.finite_singleton 1, Null.mono hm ?_ (h1_null_empty hm)⟩
    rintro g _ ⟨_, hg⟩
    exfalso
    obtain ⟨w, hw, h⟩ := onto g
    exact hg ⟨w, hw, 1, Subgroup.mem_bot.mpr rfl, 1, rfl, by rw [h, mul_one, mul_one]⟩

theorem stage_step [Fintype A] [Finite σ] {e : A → G} {M : DFA A σ}
    (hinj : Set.InjOn (wordVal e) M.accepts) (hgen : ∀ g : G, ∃ w : List A, wordVal e w = g)
    {H Z : Subgroup G} {S : Language A} {i : ℕ} (h : Stage e M H Z S i) (hZ : ¬ Z.FiniteIndex) :
    ∃ H' Z' S', Stage e M H' Z' S' (i + 1) := by
  obtain ⟨τ, _, N, rfl⟩ := h.reg
  obtain ⟨m, hm, B, hB, hcov⟩ := h.cov
  obtain ⟨n, z, W, B', hn, hzH, hzfin, hWH, hpos, hinv, hB', hW⟩ :=
    key N hgen h.hfin h.hZH h.hcent h.mult h.fel hm hB hcov hZ
  have hle : H ⊓ Subgroup.centralizer {z} ≤ H := inf_le_left
  have hcz : ∀ g ∈ H ⊓ Subgroup.centralizer {z}, g * z = z * g := fun g hg =>
    (Subgroup.mem_centralizer_iff.1 (Subgroup.mem_inf.1 hg).2 z rfl).symm
  have hfin' := centralizer_finiteIndex h.hfin hzfin
  have hzfc := conj_finite hfin' hcz
  have hpos' := inter_not_null hm hle hfin' hWH hpos hinv
  obtain ⟨m', hm', -, hcompl⟩ := restrict_mean hm hle
    (W := W ∩ (H ⊓ Subgroup.centralizer {z} : Subgroup G)) Set.inter_subset_right hpos' (by
      intro y hy
      refine Null.mono hm ?_ (hinv y (hle hy))
      rintro g hg ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun h4 => h3 ⟨h4, Subgroup.mul_mem _ h2 hy⟩⟩)
  have hzZ' : z ∈ Z ⊔ Subgroup.zpowers z :=
    (le_sup_right : Subgroup.zpowers z ≤ _) (Subgroup.mem_zpowers z)
  have hcent' : Z ⊔ Subgroup.zpowers z ≤
      Subgroup.centralizer ((H ⊓ Subgroup.centralizer {z} : Subgroup G) : Set G) := by
    refine sup_le ?_ ?_
    · intro ζ hζ
      exact Subgroup.mem_centralizer_iff.2 fun g hg => (h.hcent ζ hζ g (hle hg)).symm
    · rw [Subgroup.zpowers_le]
      exact Subgroup.mem_centralizer_iff.2 fun g hg => hcz g hg
  refine ⟨H ⊓ Subgroup.centralizer {z}, Z ⊔ Subgroup.zpowers z, entryLang e N z n, ?_⟩
  refine
    { hfin := hfin'
      hZH := ?_
      hcent := fun ζ hζ g hg => (Subgroup.mem_centralizer_iff.1 (hcent' hζ) g hg).symm
      reg := entry_regular N e z n hzfc
      mult := mult_step N h.hZH h.hcent h.mult hn hzH
      fel := fel_step N h.hZH h.hcent h.mult h.fel hn hzH hzfc
      pre := ?_
      dep := ?_
      cov := ?_ }
  · refine sup_le (le_inf h.hZH ?_) ?_
    · intro ζ hζ
      refine Subgroup.mem_centralizer_iff.2 ?_
      rintro _ rfl
      exact (h.hcent ζ hζ _ hzH).symm
    · rw [Subgroup.zpowers_le]
      refine Subgroup.mem_inf.2 ⟨hzH, Subgroup.mem_centralizer_iff.2 ?_⟩
      rintro _ rfl
      rfl
  · intro v hv
    have hv' : Entry N v ∧ _ := hv
    obtain ⟨q, hq⟩ := live_iff_pref N (hv'.1.1.2 0).1
    obtain ⟨q', hq'⟩ := h.pre _ hq
    exact ⟨q ++ q', by rwa [← List.append_assoc]⟩
  · intro v hv
    have hv' : Entry N v ∧
      wordVal e v * wordVal e (loop N (N.eval v)) ^ n * (wordVal e v)⁻¹ = z := hv
    have hs := hv'.1.1
    refine dep_step hinj (S := (N.accepts : Set (List A))) h.pre h.dep
      (x := loop N (N.eval v)) ?_ ?_ hn hv'.2 hzfc
      (infinite_order N h.mult hs hn hv'.2) le_sup_left hzZ'
    · intro h0
      have h1 : (loop N (N.eval v)).length = per N := ray_length N hs.2 _
      rw [h0] at h1
      have := per_pos N
      simp at h1
      omega
    · intro j
      refine live_iff_pref N ?_
      have h1 : N.eval (v ++ pw (loop N (N.eval v)) j) = N.eval v := by
        rw [DFA.eval, DFA.evalFrom_of_append]
        exact h3_pw_loop (loop_eval N hs) j
      rw [h1]
      exact (hs.2 0).1
  · refine ⟨m', hm', _, hB'.image2 (fun b u => b * (wordVal e u)⁻¹)
      (List.finite_length_le A (per N * n)), Null.mono hm' ?_ hcompl⟩
    rintro g hg ⟨-, h1⟩ ⟨hgW, -⟩
    apply h1
    obtain ⟨p, hcyc, ⟨ζ, hζ, b, hb, hval⟩, hdir⟩ := hW g hgW
    obtain ⟨v, d, hent, hpv⟩ := entry_exists N hcyc
    have hs := hent.1
    have hevalp : N.eval p = (nxt N)^[d] (N.eval v) := by
      rw [hpv, DFA.eval, DFA.evalFrom_of_append]
      exact ray_eval N hs.2 d
    have hvp : wordVal e p = wordVal e v * wordVal e (ray N (N.eval v) d) := by
      rw [← h3_wv_append, ← hpv]
    have hdirv : wordVal e v * wordVal e (loop N (N.eval v)) ^ n * (wordVal e v)⁻¹ = z := by
      rw [← hdir, hevalp, hvp, ← loop_conj N e hs d n]
      group
    obtain ⟨a, r, hr, hd⟩ : ∃ a r, r ≤ per N * n ∧ d = per N * (n * a) + r :=
      ⟨d / (per N * n), d % (per N * n), (Nat.mod_lt _ (Nat.mul_pos (per_pos N) hn)).le, by
        rw [← mul_assoc]; exact (Nat.div_add_mod _ _).symm⟩
    have hfix : (nxt N)^[per N * (n * a)] (N.eval v) = N.eval v := by
      rw [Function.iterate_mul]
      exact Function.iterate_fixed hs.1 _
    have hray : wordVal e (ray N (N.eval v) d) =
        wordVal e (loop N (N.eval v)) ^ (n * a) * wordVal e (ray N (N.eval v) r) := by
      rw [hd, ray_add N hs.2, h3_wv_append, hfix, ← loop_pw N hs, h3_wv_pw]
    have hza : wordVal e v * wordVal e (loop N (N.eval v)) ^ (n * a) * (wordVal e v)⁻¹ = z ^ a := by
      rw [← hdirv, conj_pow, pow_mul]
    have hu : (ray N (N.eval v) r).length ≤ per N * n := by
      rw [ray_length N hs.2]; exact hr
    have hgz : Commute (z ^ a) (g * ζ) := by
      refine Commute.pow_left (Commute.mul_right ?_ ?_) a
      · exact (hcz g hg).symm
      · exact (h.hcent ζ hζ z hzH).symm
    refine ⟨v, (show Entry N v ∧ _ from ⟨hent, hdirv⟩), ζ * (z ^ a)⁻¹,
      Subgroup.mul_mem _ ((le_sup_left : Z ≤ _) hζ) (Subgroup.inv_mem _
        (Subgroup.pow_mem _ hzZ' a)), b * (wordVal e (ray N (N.eval v) r))⁻¹, ⟨b, hb, _, hu, rfl⟩, ?_⟩
    rw [hvp, hray] at hval
    generalize wordVal e (ray N (N.eval v) r) = β at hval ⊢
    have h2 : z ^ a * wordVal e v * β = g * ζ * b := by
      rw [← hval, ← hza]; group
    have h3 := hgz.inv_left.eq
    calc wordVal e v = (z ^ a)⁻¹ * (z ^ a * wordVal e v * β) * β⁻¹ := by group
      _ = ((z ^ a)⁻¹ * (g * ζ)) * b * β⁻¹ := by rw [h2]; group
      _ = _ := by rw [h3]; group

end AmenAut

open AmenAut in
theorem OMA.solution : type_of% @OMA.S_mo_393590.main := by
  intro G _ ha hm
  by_contra hna
  obtain ⟨A, σ, _, _, e, M, hinj, hgen, h0⟩ := stage_zero ha hm
  have hall : ∀ i, ∃ H Z S, Stage e M H Z S i := by
    intro i
    induction i with
    | zero => exact ⟨_, _, _, h0⟩
    | succ i ih =>
      obtain ⟨H, Z, S, h⟩ := ih
      refine stage_step hinj hgen h (fun hZ => hna ⟨Z, hZ, fun a ha b hb => ?_⟩)
      exact h.hcent a ha b (h.hZH hb)
  obtain ⟨H, Z, S, h⟩ := hall (Fintype.card σ + 1)
  have := stage_bound h
  omega
