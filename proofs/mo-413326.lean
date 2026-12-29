import OMAStatements.S_mo_413326
import Mathlib

noncomputable section

open Set Metric Function Topology

namespace LocalCW

universe u v

abbrev Box (n : ℕ) := Fin n → ℝ
abbrev Target (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n))

def faults {A B : Type*} (s : Set A) (f : A → B) : Set A :=
  {x | x ∈ s ∧ ∃ y ∈ s, x ≠ y ∧ f x = f y}

def SmallFibers {A B : Type*} (s : Set A) (f : A → B) : Prop :=
  (faults s f).Finite

def thin (n : ℕ) (K : Set (Target n)) : Prop :=
  ∃ L : Set (Set (Target n)), L.Countable ∧ K ⊆ ⋃₀ L ∧
    ∀ A ∈ L, ∃ (m : ℕ) (_ : m < n) (s : Set (Box m)) (g : Box m → Target n),
      IsOpen s ∧ ContDiffOn ℝ 1 g s ∧ A = g '' s

section Layers

variable {I : Type u} {n : ℕ} {Y : Type v}

def cubes (I : Type u) (n : ℕ) : Set (I × Box n) := univ ×ˢ closedBall 0 1
def core (I : Type u) (n : ℕ) : Set (I × Box n) := univ ×ˢ ball 0 1
def rim (I : Type u) (n : ℕ) : Set (I × Box n) := univ ×ˢ sphere 0 1

variable [TopologicalSpace I] [TopologicalSpace Y]

structure Layer (K : Set Y) (g F : I × Box n → Y) : Prop where
  cont : ContinuousOn F (cubes I n)
  agrees : EqOn F g (rim I n)
  avoids : ∀ x ∈ core I n, F x ∉ K
  few : SmallFibers (core I n) F

end Layers

section Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radialMax (c : E) (φ : E → ℝ) (x : E) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ) 1, (t : ℝ) * φ (c + (t : ℝ) • (x - c))

def radialMap (c : E) (φ : E → ℝ) (x : E) : E :=
  c + Real.sqrt (radialMax c φ x) • (x - c)

structure Pinch (c : E) (C V : Set E) (q : E → E) : Prop where
  cont : Continuous q
  onto : Surjective q
  fiber : ∀ x, q x = c ↔ x ∈ C
  inj : InjOn q Cᶜ
  fixed : ∀ x ∉ V, q x = x

private theorem radial_term {c x : E} {φ : E → ℝ} (hb : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (t : Set.Icc (0 : ℝ) 1) :
    (t : ℝ) * φ (c + (t : ℝ) • (x - c)) ≤ radialMax c φ x := by
  apply le_ciSup _ t
  refine ⟨1, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact (mul_le_of_le_one_right s.2.1 (hb _).2).trans s.2.2

private theorem radial_bounds {φ : E → ℝ} (hb : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (c x : E) : φ x ≤ radialMax c φ x ∧ radialMax c φ x ≤ 1 := by
  constructor
  · simpa [add_comm] using radial_term (c := c) (x := x) hb ⟨1, by simp⟩
  · exact ciSup_le fun s => (mul_le_of_le_one_right s.2.1 (hb _).2).trans s.2.2

private theorem radial_cont_off {c : E} {φ : E → ℝ} (hb : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hcont : ContinuousOn φ {c}ᶜ) :
    ContinuousOn (radialMax c φ) {c}ᶜ := by
  let A := ({c}ᶜ : Set E)
  let T := Set.Icc (0 : ℝ) 1
  let u : A × T → E := fun p => c + (p.2 : ℝ) • ((p.1 : E) - c)
  have hu : Continuous u := by unfold u; fun_prop
  let f : A × T → ℝ := fun p => (p.2 : ℝ) * φ (u p)
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro p
    have ht : ContinuousAt (fun q : A × T => (q.2 : ℝ)) p := by fun_prop
    by_cases h : (p.2 : ℝ) = 0
    · have h0 : f p = 0 := by simp [f, h]
      rw [ContinuousAt, h0]
      rw [ContinuousAt, h] at ht
      exact squeeze_zero (fun q => mul_nonneg q.2.2.1 (hb _).1)
        (fun q => mul_le_of_le_one_right q.2.2.1 (hb _).2) ht
    · have hx : (p.1 : E) ≠ c := p.1.2
      have hm : u p ∈ ({c}ᶜ : Set E) := by
        simp [u, h, sub_eq_zero, hx]
      exact ht.mul ((hcont.continuousAt (isOpen_compl_singleton.mem_nhds hm)).comp
        hu.continuousAt)
  let g : C(A, C(T, ℝ)) := ContinuousMap.curry ⟨f,hf⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine g.continuous.norm.congr fun x => ?_
  rw [ContinuousMap.norm_eq_iSup_norm]
  apply iSup_congr
  intro t
  exact Real.norm_of_nonneg (mul_nonneg t.2.1 (hb _).1)

private theorem radial_cont {c : E} {φ : E → ℝ} (hb : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hcont : ContinuousOn φ {c}ᶜ) : Continuous (radialMap c φ) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = c
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε he
    refine ⟨ε, he, fun y hy => ?_⟩
    have h := (radial_bounds hb c y).2
    have hl : Real.sqrt (radialMax c φ y) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt h
    simp only [radialMap, sub_self, smul_zero, add_zero, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hl) (by rwa [← dist_eq_norm])
  · have hm : x ∈ ({c}ᶜ : Set E) := hx
    have hr := (radial_cont_off hb hcont).continuousAt (isOpen_compl_singleton.mem_nhds hm)
    exact continuousAt_const.add (hr.sqrt.smul (continuousAt_id.sub continuousAt_const))

private theorem radial_inj_aux {c x y : E} {φ : E → ℝ} (hb : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 < radialMax c φ x) (hy : 0 < radialMax c φ y)
    (he : radialMap c φ x = radialMap c φ y)
    (hle : Real.sqrt (radialMax c φ x) ≤ Real.sqrt (radialMax c φ y)) : x = y := by
  let a := Real.sqrt (radialMax c φ x)
  let b := Real.sqrt (radialMax c φ y)
  have ha : 0 < a := Real.sqrt_pos.mpr hx
  have hb' : 0 < b := Real.sqrt_pos.mpr hy
  have he' : a • (x - c) = b • (y - c) := add_left_cancel he
  have hxy : y - c = (a / b) • (x - c) := by
    rw [div_eq_inv_mul, mul_smul, he', inv_smul_smul₀ hb'.ne']
  have hp := div_pos ha hb'
  have hr : radialMax c φ y ≤ radialMax c φ x / (a / b) := by
    apply ciSup_le
    intro t
    rw [le_div_iff₀' hp]
    let s : Set.Icc (0 : ℝ) 1 :=
      ⟨a / b * t, mul_nonneg hp.le t.2.1,
       (mul_le_of_le_one_right hp.le t.2.2).trans ((div_le_one hb').mpr hle)⟩
    rw [← mul_assoc, hxy, smul_smul, mul_comm (t : ℝ) (a / b)]
    exact radial_term hb s
  have hq := (le_div_iff₀' hp).mp hr
  rw [← Real.sq_sqrt hx.le, ← Real.sq_sqrt hy.le] at hq
  change a / b * b ^ 2 ≤ a ^ 2 at hq
  have hab : a = b := by
    have hmul : a * b ≤ a * a := by
      field_simp at hq
      nlinarith
    exact le_antisymm hle (le_of_mul_le_mul_left hmul ha)
  rw [hab, div_self hb'.ne', one_smul] at hxy
  exact (sub_left_inj.mp hxy).symm

private theorem radial_onto {c : E} {V : Set E} {φ : E → ℝ}
    (hb : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hcont : ContinuousOn φ {c}ᶜ)
    (ho : ∀ x ∉ V, x ≠ c → φ x = 1)
    (hv : Bornology.IsBounded V) : Surjective (radialMap c φ) := by
  intro y
  by_cases hy : y = c
  · exact ⟨c, by simp [hy, radialMap]⟩
  obtain ⟨r, hr⟩ := hv.subset_closedBall c
  obtain ⟨R, hR⟩ := exists_gt (max 1 (r / ‖y-c‖))
  have h1 := (le_max_left _ _).trans hR.le
  have h0 : 0 < R := lt_of_lt_of_le zero_lt_one h1
  let l : ℝ → E := fun t => c + t • (y-c)
  have hl : Continuous l := by unfold l; fun_prop
  have hn : ∀ t : ℝ, 1 / 2 ≤ t → l t ≠ c := by
    intro t ht
    have ht' : t ≠ 0 := by linarith
    simp [l, ht', sub_eq_zero, hy]
  have hV : l R ∉ V := by
    intro h
    have hdist := mem_closedBall.mp (hr h)
    rw [dist_eq_norm, show l R - c = R • (y-c) by simp [l], norm_smul,
      Real.norm_of_nonneg h0.le] at hdist
    exact (not_lt_of_ge hdist) ((div_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hy))).mp
      ((le_max_right _ _).trans_lt hR))
  let f : ℝ → ℝ := fun t => Real.sqrt (radialMax c φ (l t)) * t
  have hf : ContinuousOn f (Set.Icc (1 / 2) R) :=
    ((radial_cont_off hb hcont).comp hl.continuousOn
      (fun _ ht => hn _ ht.1)).sqrt.mul continuousOn_id
  have hm : (1 : ℝ) ∈ Set.Icc (f (1 / 2)) (f R) := by
    have hu : Real.sqrt (radialMax c φ (l (1 / 2))) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (radial_bounds hb c (l (1 / 2))).2
    have hd : 1 ≤ radialMax c φ (l R) :=
      (ho _ hV (hn R (by linarith))).symm.le.trans (radial_bounds hb c _).1
    have hh : 1 ≤ Real.sqrt (radialMax c φ (l R)) := by simpa using Real.sqrt_le_sqrt hd
    exact ⟨by unfold f; linarith, h1.trans (le_mul_of_one_le_left h0.le hh)⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : (1:ℝ) / 2 ≤ R) hf hm
  refine ⟨l t, ?_⟩
  change Real.sqrt (radialMax c φ (l t)) * t = 1 at ht
  rw [radialMap, show l t - c = t • (y-c) by simp [l], smul_smul, ht, one_smul]
  abel

theorem radial_pinch {c : E} {C V : Set E} {φ : E → ℝ}
    (hc : c ∈ C) (hstar : StarConvex ℝ c C)
    (hb : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hcont : ContinuousOn φ {c}ᶜ)
    (hz : ∀ x, φ x = 0 ↔ x ∈ C)
    (ho : ∀ x ∉ V, x ≠ c → φ x = 1)
    (hv : Bornology.IsBounded V) :
    Pinch c C V (radialMap c φ) := by
  have hp : ∀ x ∉ C, 0 < radialMax c φ x := by
    intro x hx
    exact (lt_of_le_of_ne (hb x).1 (Ne.symm (mt (hz x).mp hx))).trans_le
      (radial_bounds hb c x).1
  refine ⟨radial_cont hb hcont, radial_onto hb hcont ho hv, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro h
      by_contra hx
      have hne : x ≠ c := fun e => hx (e.symm ▸ hc)
      simp [radialMap, (Real.sqrt_pos.mpr (hp x hx)).ne', sub_eq_zero, hne] at h
    · intro hx
      have h0 : radialMax c φ x ≤ 0 := by
        apply ciSup_le
        intro t
        have hm : c + (t : ℝ) • (x-c) ∈ C := by
          rw [show c + (t : ℝ) • (x-c) = (1-(t:ℝ)) • c + (t:ℝ) • x by module]
          exact hstar hx (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
        rw [(hz _).mpr hm, mul_zero]
      simp [radialMap, Real.sqrt_eq_zero_of_nonpos h0]
  · intro x hx y hy he
    rcases le_total (Real.sqrt (radialMax c φ x)) (Real.sqrt (radialMax c φ y)) with h|h
    · exact radial_inj_aux hb (hp x hx) (hp y hy) he h
    · exact (radial_inj_aux hb (hp y hy) (hp x hx) he.symm h).symm
  · intro x hx
    by_cases h : x = c
    · simp [radialMap, h]
    have h1 := radial_bounds hb c x
    rw [ho _ hx h] at h1
    rw [radialMap, le_antisymm h1.2 h1.1, Real.sqrt_one, one_smul]
    abel

theorem single_pinch {c : E} {C V : Set E} (hc : c ∈ C)
    (hstar : StarConvex ℝ c C) (hC : IsClosed C)
    (ho : IsOpen V) (hv : Bornology.IsBounded V) (hsub : C ⊆ insert c V) :
    ∃ q, Pinch c C V q := by
  let D := insert c Vᶜ
  have hd : IsClosed D := isClosed_singleton.union ho.isClosed_compl
  have hn : D.Nonempty := ⟨c, mem_insert _ _⟩
  have hcn : C.Nonempty := ⟨c,hc⟩
  let φ := fun x => infDist x C / (infDist x C + infDist x D)
  have hp : ∀ x, x ≠ c → 0 < infDist x C + infDist x D := by
    intro x hx
    by_cases h : x ∈ C
    · have hvx := (mem_insert_iff.mp (hsub h)).resolve_left hx
      have hdx : x ∉ D := by simp [D, hx, hvx]
      exact add_pos_of_nonneg_of_pos infDist_nonneg ((hd.notMem_iff_infDist_pos hn).mp hdx)
    · exact add_pos_of_pos_of_nonneg ((hC.notMem_iff_infDist_pos hcn).mp h) infDist_nonneg
  refine ⟨radialMap c φ, radial_pinch hc hstar ?_ ?_ ?_ ?_ hv⟩
  · intro x
    refine ⟨div_nonneg infDist_nonneg (add_nonneg infDist_nonneg infDist_nonneg), ?_⟩
    by_cases hx : x = c
    · simp [φ, hx, infDist_zero_of_mem hc]
    · exact (div_le_one (hp x hx)).mpr (le_add_of_nonneg_right infDist_nonneg)
  · exact (continuous_infDist_pt C).continuousOn.div
      ((continuous_infDist_pt C).add (continuous_infDist_pt D)).continuousOn
      (fun x hx => (hp x hx).ne')
  · intro x
    by_cases hx : x ∈ C
    · simp [φ, hx, infDist_zero_of_mem hx]
    · have hn' : x ≠ c := fun h => hx (h.symm ▸ hc)
      exact iff_of_false (div_pos ((hC.notMem_iff_infDist_pos hcn).mp hx) (hp x hn')).ne' hx
  · intro x hx hn'
    have hd' : x ∈ D := Or.inr hx
    have h := hp x hn'
    rw [infDist_zero_of_mem hd', add_zero] at h
    simp [φ, infDist_zero_of_mem hd', h.ne']

structure Stars {J : Type*} (S : Set E) (c : J → E) (C : J → Set E) : Prop where
  closed : IsClosed S
  centers : ∀ i, c i ∈ S
  mem : ∀ i, c i ∈ C i
  compact : ∀ i, IsCompact (C i)
  star : ∀ i, StarConvex ℝ (c i) (C i)
  touch : ∀ i, ∀ x ∈ C i, x ∈ S → x = c i
  apart : ∀ i j, ∀ x ∈ C i, x ∈ C j → c i = c j
  small : ∀ ε : ℝ, 0 < ε → {i | ∃ x ∈ C i, ε ≤ dist x (c i)}.Finite

structure Collapse {J : Type*} (S : Set E) (c : J → E) (C : J → Set E)
    (q : E → E) : Prop where
  cont : Continuous q
  onto : Surjective q
  fixed : EqOn q id S
  center : ∀ i, ∀ x ∈ C i, q x = c i
  outside : ∀ x ∉ S, (∀ i, x ∉ C i) → q x ∉ S
  inj : InjOn q (S ∪ ⋃ i, C i)ᶜ

def Shrinkable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ {J : Type u} {S : Set E} {c : J → E} {C : J → Set E}, Stars S c C →
    ∃ q, Collapse S c C q

section Families

open Filter

variable {J : Type u} {S : Set E} {c : J → E} {C : J → Set E}

private def clusterAt (c : J → E) (C : J → Set E) (b : E) : Set E :=
  {b} ∪ ⋃ i, ⋃ (_ : c i = b), C i

private def rivals (S : Set E) (c : J → E) (C : J → Set E) (b : E) : Set E :=
  S ∪ ⋃ i, ⋃ (_ : c i ≠ b), C i

private def zone (S : Set E) (c : J → E) (C : J → Set E) (b : E) : Set E :=
  {x | b ∈ S ∧ infDist x (clusterAt c C b) < infDist x (rivals S c C b) / 2}

private theorem stars_closed (h : Stars S c C) (T : Set E) (ht : IsClosed T)
    (p : J → Prop) (hp : ∀ i, p i → c i ∈ T) :
    IsClosed (T ∪ ⋃ i, ⋃ (_ : p i), C i) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hxt : x ∉ T := fun h' => hx (Or.inl h')
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp (ht.isOpen_compl.mem_nhds hxt)
  let A := {i | ∃ z ∈ C i, r/2 ≤ dist z (c i)}
  have hA : A.Finite := h.small _ (half_pos hr)
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ A, p i → y ∉ C i := by
    rw [eventually_all_finite hA]
    intro i _
    by_cases hi : p i
    · have hn : x ∉ C i := fun hm => hx (Or.inr (mem_iUnion₂.mpr ⟨i, hi, hm⟩))
      filter_upwards [(h.compact i).isClosed.isOpen_compl.mem_nhds hn] with y hy
      exact fun _ => hy
    · exact Eventually.of_forall fun y h' => (hi h').elim
  filter_upwards [he, ball_mem_nhds x (half_pos hr)] with y hy hxy
  change dist y x < r/2 at hxy
  rintro (hyT | hyC)
  · exact hd (mem_ball.mpr (show dist y x < r by linarith)) hyT
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hyC
  have hci : r ≤ dist (c i) x :=
    le_of_not_gt fun h' => hd (mem_ball.mpr h') (hp i hi)
  exact hy i ⟨y,hyi, by linarith [dist_triangle_left (c i) x y]⟩ hi hyi

private theorem cluster_star (h : Stars S c C) (b : E) :
    StarConvex ℝ b (clusterAt c C b) := by
  intro y hy s t hs ht he
  rcases hy with h'|h'
  · rw [mem_singleton_iff.mp h', ← add_smul, he, one_smul]
    exact Or.inl rfl
  · obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp h'
    subst b
    exact Or.inr (mem_iUnion₂.mpr ⟨i,rfl,h.star i hi' hs ht he⟩)

omit [NormedSpace ℝ E] in
private theorem zone_disjoint {b d x : E} (hx : x ∈ zone S c C b)
    (hy : x ∈ zone S c C d) : b = d := by
  have aux : ∀ u v : E, x ∈ zone S c C u → u ≠ v →
      infDist x (rivals S c C v) ≤ infDist x (clusterAt c C u) := by
    intro u v hu huv
    have hus : u ∈ S := hu.1
    apply infDist_le_infDist_of_subset _ ⟨u, Or.inl rfl⟩
    rintro y (h|h)
    · exact Or.inl ((mem_singleton_iff.mp h).symm ▸ hus)
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp h
    exact Or.inr (mem_iUnion₂.mpr ⟨i,hi.trans_ne huv,hi'⟩)
  by_contra h
  linarith [hx.2, hy.2, aux b d hx h, aux d b hy (Ne.symm h), show 0 ≤ infDist x (clusterAt c C b) from infDist_nonneg,
    show 0 ≤ infDist x (clusterAt c C d) from infDist_nonneg]

omit [NormedSpace ℝ E] in
private theorem zone_open (S : Set E) (c : J → E) (C : J → Set E) (b : E) :
    IsOpen (zone S c C b) := by
  by_cases hb : b ∈ S
  · simp only [zone, hb, true_and]
    exact isOpen_lt (continuous_infDist_pt _) ((continuous_infDist_pt _).div_const 2)
  · simp [zone, hb]

omit [NormedSpace ℝ E] in
private theorem zone_out {b x : E} (hx : x ∈ zone S c C b) : x ∉ S := by
  intro h
  have hd := hx.2
  rw [infDist_zero_of_mem (show x ∈ rivals S c C b from Or.inl h), zero_div] at hd
  exact hd.not_ge infDist_nonneg

private theorem zone_contains (h : Stars S c C) (b : E) :
    clusterAt c C b ⊆ insert b (zone S c C b) := by
  intro x hx
  by_cases he : x = b
  · exact Or.inl he
  have hz := infDist_zero_of_mem hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hx.resolve_left he)
  subst b
  have hd : IsClosed (rivals S c C (c i)) := stars_closed h S h.closed _ (fun j _ => h.centers j)
  have hn : x ∉ rivals S c C (c i) := by
    rintro (hs|hs)
    · exact he (h.touch i x hxi hs)
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hs
    exact hj (h.apart j i x hxj hxi)
  exact Or.inr ⟨h.centers i, hz.trans_lt
    (half_pos ((hd.notMem_iff_infDist_pos ⟨c i, Or.inl (h.centers i)⟩).mp hn))⟩

omit [NormedSpace ℝ E] in
private theorem zone_radius {b x : E} (hx : x ∈ zone S c C b) :
    ∃ i, c i = b ∧ ∃ y ∈ C i, dist x b < 2 * dist y b := by
  obtain ⟨y,hy,hxy⟩ := (infDist_lt_iff (show (clusterAt c C b).Nonempty from
    ⟨b,Or.inl rfl⟩)).mp hx.2
  have hl := infDist_le_dist_of_mem (x := x) (show b ∈ rivals S c C b from Or.inl hx.1)
  rcases hy with he|hm
  · rw [mem_singleton_iff.mp he] at hxy
    linarith [dist_nonneg (x := x) (y := b)]
  obtain ⟨i,hi,hy'⟩ := mem_iUnion₂.mp hm
  exact ⟨i,hi,y,hy',by linarith [dist_triangle x y b]⟩

private theorem zone_bounded (h : Stars S c C) (b : E) :
    Bornology.IsBounded (zone S c C b) := by
  let A := {i | ∃ y ∈ C i, 1 ≤ dist y (c i)}
  have hA : A.Finite := h.small 1 one_pos
  have hb : Bornology.IsBounded (⋃ i ∈ A, C i) :=
    (Bornology.isBounded_biUnion hA).mpr fun i _ => (h.compact i).isBounded
  obtain ⟨r,hr⟩ := hb.subset_closedBall b
  apply (Metric.isBounded_iff_subset_ball b).mpr
  refine ⟨2 * max r 1, ?_⟩
  intro x hx
  obtain ⟨i,hi,y,hy,hxy⟩ := zone_radius hx
  subst b
  have hy' : dist y (c i) ≤ max r 1 := by
    by_cases he : 1 ≤ dist y (c i)
    · have hm : i ∈ A := ⟨y,hy,he⟩
      exact (mem_closedBall.mp (hr (mem_iUnion₂.mpr ⟨i,hm,hy⟩))).trans (le_max_left _ _)
    · exact (le_of_not_ge he).trans (le_max_right _ _)
  exact mem_ball.mpr (by linarith)

private theorem zone_finite (h : Stars S c C) (ε : ℝ) (he : 0 < ε) :
    {b | ∃ x ∈ zone S c C b, ε ≤ dist x b}.Finite := by
  apply ((h.small _ (half_pos he)).image c).subset
  rintro b ⟨x,hx,hd⟩
  obtain ⟨i,hi,y,hy,hxy⟩ := zone_radius hx
  subst b
  exact ⟨i,⟨y,hy,by linarith⟩,rfl⟩

omit [NormedSpace ℝ E] in
private theorem pinch_inside {b x : E} {q : E → E}
    (hp : Pinch b (clusterAt c C b) (zone S c C b) q) (hx : x ∈ zone S c C b)
    (hne : x ∉ clusterAt c C b) : q x ∈ zone S c C b := by
  by_contra h
  have hfix := hp.fixed _ h
  have hn : q x ≠ b := mt (hp.fiber x).mp hne
  have hn' : q x ∉ clusterAt c C b := fun hm => hn (hfix.symm.trans ((hp.fiber _).mpr hm))
  exact h ((hp.inj hn' hne hfix).symm ▸ hx)

private theorem paste_continuous (h : Stars S c C) (P : E → E → E)
    (hp : ∀ b, Pinch b (clusterAt c C b) (zone S c C b) (P b))
    (q : E → E) (hon : ∀ b x, x ∈ zone S c C b → q x = P b x)
    (hoff : ∀ x, (∀ b, x ∉ zone S c C b) → q x = x) : Continuous q := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : ∃ b, x ∈ zone S c C b
  · obtain ⟨b,hb⟩ := hx
    apply (hp b).cont.continuousAt.congr
    filter_upwards [(zone_open S c C b).mem_nhds hb] with y hy
    exact (hon b y hy).symm
  push Not at hx
  rw [Metric.continuousAt_iff', hoff x hx]
  intro ε he
  let A := {b | ∃ y ∈ zone S c C b, ε / 4 ≤ dist y b}
  have hf : A.Finite := zone_finite h _ (by positivity)
  have he' : ∀ᶠ y in 𝓝 x, ∀ b ∈ A, dist (P b y) x < ε := by
    rw [eventually_all_finite hf]
    intro b _
    have ht := Metric.continuousAt_iff'.mp ((hp b).cont.continuousAt (x := x)) ε he
    rwa [(hp b).fixed _ (hx b)] at ht
  filter_upwards [he', ball_mem_nhds x (show 0 < ε / 4 by positivity)] with y hy hxy
  change dist y x < ε / 4 at hxy
  by_cases hzone : ∃ b, y ∈ zone S c C b
  · obtain ⟨b,hb⟩ := hzone
    rw [hon b y hb]
    by_cases ha : b ∈ A
    · exact hy b ha
    have hd : ∀ z ∈ zone S c C b, dist z b < ε / 4 :=
      fun z hz => lt_of_not_ge fun hn => ha ⟨z,hz,hn⟩
    have hq : dist (P b y) b < ε / 4 := by
      by_cases hcl : y ∈ clusterAt c C b
      · rw [((hp b).fiber _).mpr hcl, dist_self]
        positivity
      exact hd _ (pinch_inside (hp b) hb hcl)
    linarith [dist_triangle_right (P b y) y b, dist_triangle (P b y) y x, hd _ hb]
  · rw [hoff _ (not_exists.mp hzone)]
    linarith

private theorem paste_collapse (h : Stars S c C) (P : E → E → E)
    (hp : ∀ b, Pinch b (clusterAt c C b) (zone S c C b) (P b))
    (q : E → E) (hon : ∀ b x, x ∈ zone S c C b → q x = P b x)
    (hoff : ∀ x, (∀ b, x ∉ zone S c C b) → q x = x) : Collapse S c C q := by
  have hf : EqOn q id S := fun x hx => hoff x (fun _ hm => zone_out hm hx)
  have ho : ∀ x ∈ (S ∪ ⋃ i, C i)ᶜ, ∀ b, x ∉ clusterAt c C b ∨ x = b := by
    intro x hx b
    by_cases he : x = b
    · exact Or.inr he
    left
    intro hm
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp (hm.resolve_left he)
    exact hx (Or.inr (mem_iUnion_of_mem i hi))
  have hz : ∀ x ∈ (S ∪ ⋃ i, C i)ᶜ, ∀ b, x ∈ zone S c C b ↔ q x ∈ zone S c C b := by
    intro x hx b
    by_cases hs : ∃ d, x ∈ zone S c C d
    · obtain ⟨d,hd⟩ := hs
      have ne : x ≠ d := fun e => zone_out hd (e.symm ▸ hd.1)
      have hqd : q x ∈ zone S c C d := by
        rw [hon d x hd]
        exact pinch_inside (hp d) hd ((ho x hx d).resolve_right ne)
      exact ⟨fun h' => (zone_disjoint hd h') ▸ hqd, fun h' => (zone_disjoint hqd h') ▸ hd⟩
    · rw [hoff _ (not_exists.mp hs)]
  refine ⟨paste_continuous h P hp q hon hoff, ?_, hf, ?_, ?_, ?_⟩
  · intro y
    by_cases hs : ∃ b, y ∈ zone S c C b
    · obtain ⟨b,hb⟩ := hs
      obtain ⟨x,rfl⟩ := (hp b).onto y
      have hx : x ∈ zone S c C b := by
        by_contra hn
        rw [(hp b).fixed _ hn] at hb
        exact hn hb
      exact ⟨x,hon b x hx⟩
    exact ⟨y,hoff _ (not_exists.mp hs)⟩
  · intro i x hx
    have hm : x ∈ clusterAt c C (c i) := Or.inr (mem_iUnion₂.mpr ⟨i,rfl,hx⟩)
    rcases zone_contains h _ hm with he|hz'
    · rw [he]
      exact hf (h.centers i)
    · rw [hon _ _ hz']
      exact ((hp _).fiber _).mpr hm
  · intro x hx hxc
    have hm : x ∈ (S ∪ ⋃ i, C i)ᶜ := by simp [hx,hxc]
    by_cases hs : ∃ b, x ∈ zone S c C b
    · obtain ⟨b,hb⟩ := hs
      exact zone_out ((hz x hm b).mp hb)
    rwa [hoff _ (not_exists.mp hs)]
  · intro x hx y hy he
    have hb : ∀ b, x ∈ zone S c C b ↔ y ∈ zone S c C b := by
      intro b
      rw [hz x hx, hz y hy, he]
    by_cases hs : ∃ b, x ∈ zone S c C b
    · obtain ⟨b,hx'⟩ := hs
      have hy' := (hb b).mp hx'
      rw [hon b x hx', hon b y hy'] at he
      exact (hp b).inj ((ho x hx b).resolve_right fun e => zone_out hx' (e.symm ▸ hx'.1))
        ((ho y hy b).resolve_right fun e => zone_out hy' (e.symm ▸ hy'.1)) he
    rwa [hoff _ (not_exists.mp hs), hoff _ (fun b h' => hs ⟨b,(hb b).mpr h'⟩)] at he

end Families

theorem shrinkable : Shrinkable.{u, _} E := by
  classical
  intro J S c C h
  have hP : ∀ b, ∃ q, Pinch b (clusterAt c C b) (zone S c C b) q := by
    intro b
    exact single_pinch (Or.inl rfl) (cluster_star h b)
      (stars_closed h {b} isClosed_singleton _ (fun _ hi => hi))
      (zone_open S c C b) (zone_bounded h b) (zone_contains h b)
  choose P hp using hP
  let q := fun x => if hx : ∃ b, x ∈ zone S c C b then P hx.choose x else x
  refine ⟨q, paste_collapse h P hp q ?_ ?_⟩
  · intro b x hx
    have he : ∃ d, x ∈ zone S c C d := ⟨b,hx⟩
    unfold q
    rw [dif_pos he, zone_disjoint he.choose_spec hx]
  · intro x hx
    exact dif_neg (not_exists.mpr hx)

end Collapse

theorem compact_descent {A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] [T2Space B] {s : Set A} {f : A → B} {h : A → Y}
    (g₀ : B → Y) (hs : IsCompact s) (hf : ContinuousOn f s) (hh : ContinuousOn h s)
    (he : ∀ x ∈ s, ∀ y ∈ s, f x = f y → h x = h y) :
    ∃ g : B → Y, ContinuousOn g (f '' s) ∧ ∀ x ∈ s, g (f x) = h x := by
  classical
  let g := fun b => if hb : b ∈ f '' s then h hb.choose else g₀ b
  have hg : ∀ x ∈ s, g (f x) = h x := by
    intro x hx
    have hm : f x ∈ f '' s := ⟨x,hx,rfl⟩
    unfold g
    rw [dif_pos hm]
    exact he _ hm.choose_spec.1 _ hx hm.choose_spec.2
  refine ⟨g, continuousOn_iff_isClosed.mpr ?_, hg⟩
  intro t ht
  obtain ⟨u,hu,heq⟩ := continuousOn_iff_isClosed.mp hh t ht
  have hc : IsCompact (h ⁻¹' t ∩ s) := by
    rw [heq,inter_comm]
    exact hs.inter_right hu
  refine ⟨f '' (h ⁻¹' t ∩ s), (hc.image_of_continuousOn (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext b
  constructor
  · rintro ⟨hbt,x,hx,rfl⟩
    exact ⟨⟨x,⟨show h x ∈ t from hg x hx ▸ (show g (f x) ∈ t from hbt),hx⟩,rfl⟩,x,hx,rfl⟩
  · rintro ⟨⟨x,⟨htx,hx⟩,rfl⟩,hm⟩
    exact ⟨show g (f x) ∈ t from (hg x hx).symm ▸ (show h x ∈ t from htx),hm⟩

section Extensions

open Filter

variable {m n : ℕ}

theorem smooth_open_extension {s : Set (Box m)} (hs : IsOpen s)
    {f : Box m → Target n} (hf : Continuous f) :
    ∃ F : Box m → Target n, Continuous F ∧ EqOn F f sᶜ ∧ ContDiffOn ℝ 2 F s := by
  classical
  obtain ⟨d,hd,hd',hr⟩ := hs.exists_contDiff_support_eq (n := 2)
  have hd0 : ∀ x ∉ s, d x = 0 := by
    intro x hx
    by_contra h
    exact hx (hd ▸ (show x ∈ Function.support d from h))
  have hdp : ∀ x ∈ s, 0 < d x := by
    intro x hx
    have h : x ∈ Function.support d := hd.symm ▸ hx
    exact lt_of_le_of_ne (hr (mem_range_self x)).1 (Ne.symm h)
  let ε : Box m × ℝ → ℝ := fun p => (1+|p.2|)⁻¹
  have he : Continuous ε := by
    unfold ε
    exact ((continuous_const (y := (1:ℝ))).add continuous_snd.abs).inv₀ (fun p => (add_pos_of_pos_of_nonneg one_pos (abs_nonneg p.2)).ne')
  obtain ⟨g,hg,ha,_⟩ :=
    (hf.comp (continuous_fst (Y := ℝ))).exists_contDiff_approx 2 he
      (fun _ => by unfold ε; positivity)
  let F := fun x => if x ∈ s then g (x,(d x)⁻¹) else f x
  have hout : EqOn F f sᶜ := fun _ hx => if_neg hx
  have hsm : ContDiffOn ℝ 2 F s := by
    have hpair : ContDiffOn ℝ 2 (fun x => (x,(d x)⁻¹)) s :=
      contDiff_id.contDiffOn.prodMk (hd'.contDiffOn.inv (fun _ hx => (hdp _ hx).ne'))
    exact (hg.comp_contDiffOn hpair).congr fun _ hx => if_pos hx
  have hbound : ∀ x, dist (F x) (f x) ≤ d x := by
    intro x
    by_cases hx : x ∈ s
    · have hp := hdp x hx
      refine (show dist (F x) (f x) < (1+|(d x)⁻¹|)⁻¹ from ?_).le.trans ?_
      · rw [show F x = g (x,(d x)⁻¹) from if_pos hx]
        exact ha (x,(d x)⁻¹)
      · have hn := inv_pos.mpr hp
        rw [abs_of_pos hn]
        simpa using (inv_le_inv₀ (add_pos one_pos hn) hn).mpr (le_add_of_nonneg_left zero_le_one)
    · rw [hout hx,dist_self,hd0 x hx]
  refine ⟨F,?_,hout,hsm⟩
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ s
  · exact hsm.continuousOn.continuousAt (hs.mem_nhds hx)
  rw [Metric.continuousAt_iff',hout hx]
  intro r hr'
  have ht : Continuous (fun y => d y + dist (f y) (f x)) :=
    hd'.continuous.add (hf.dist continuous_const)
  have hm : d x + dist (f x) (f x) < r := by simpa [hd0 x hx] using hr'
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hm)] with y hy
  exact lt_of_le_of_lt ((dist_triangle _ (f y) _).trans (add_le_add_left (hbound y) _)) hy

theorem smooth_boundary {b : Box m → Target n} (hb : ContinuousOn b (sphere 0 1)) :
    ∃ F : Box m → Target n, Continuous F ∧ EqOn F b (sphere 0 1) ∧
      ContDiffOn ℝ 2 F (ball 0 1) := by
  let : TietzeExtension.{0,0} (Target n) := TietzeExtension.of_tvs ℝ
  let h : C(↥(sphere (0 : Box m) 1), Target n) :=
    ⟨_,continuousOn_iff_continuous_domRestrict.mp hb⟩
  obtain ⟨f,he⟩ := h.exists_restrict_eq isClosed_sphere
  obtain ⟨F,hf,ha,hc⟩ := smooth_open_extension (isOpen_ball (x := (0 : Box m)) (ε := 1)) f.continuous
  refine ⟨F,hf,?_,hc⟩
  intro x hx
  have hn : x ∉ ball 0 1 := fun h' => (mem_ball.mp h').ne (mem_sphere.mp hx)
  exact (ha hn).trans (congrArg (fun k : C(↥(sphere (0 : Box m) 1), Target n) => k ⟨x,hx⟩) he)

end Extensions

section Directions

open scoped ENNReal

theorem dim_image_open {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set D} (hs : IsOpen s) {f : D → E} (hf : ContDiffOn ℝ 1 f s) :
    dimH (f '' s) ≤ Module.finrank ℝ D := by
  have hl : dimH (f '' s) ≤ dimH s := by
    apply dimH_image_le_of_locally_lipschitzOn
    intro x hx
    obtain ⟨K,t,ht,h⟩ := (hf.contDiffAt (hs.mem_nhds hx)).exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,h⟩
  exact hl.trans ((dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank D))

variable {n : ℕ}

private def directions (A B : Set (Target n)) : Set (Target n) :=
  {v | ∃ x ∈ A, ∃ y ∈ B, ∃ r : ℝ, r • (x-y) = v}

private theorem dim_directions {m l : ℕ} (hm : m < n) (hl : l < n)
    {s : Set (Box m)} {t : Set (Box l)} {f : Box m → Target n} {g : Box l → Target n}
    (hs : IsOpen s) (ht : IsOpen t) (hf : ContDiffOn ℝ 1 f s) (hg : ContDiffOn ℝ 1 g t) :
    dimH (directions (f '' s) (g '' t)) ≤ ((2*n-1 : ℕ) : ℝ≥0∞) := by
  let D := s ×ˢ t ×ˢ (univ : Set ℝ)
  let h : Box m × Box l × ℝ → Target n := fun p => p.2.2 • (f p.1 - g p.2.1)
  have hsub : directions (f '' s) (g '' t) ⊆ h '' D := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,r,rfl⟩
    exact ⟨(x,y,r),⟨hx,hy,trivial⟩,rfl⟩
  have hsm : ContDiffOn ℝ 1 h D :=
    contDiffOn_snd.snd.smul ((hf.comp contDiffOn_fst (fun _ hp => hp.1)).sub
      (hg.comp contDiffOn_snd.fst (fun _ hp => hp.2.1)))
  refine (dimH_mono hsub).trans ((dim_image_open (hs.prod (ht.prod isOpen_univ)) hsm).trans ?_)
  apply Nat.cast_le.mpr
  simp only [Module.finrank_prod,Box,Module.finrank_self,Module.finrank_pi, Fintype.card_fin]
  omega

theorem thin_direction (hn : 0 < n) {K : Set (Target n)} (ht : thin n K) :
    ∃ v : Target n, ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ,
      x + a • v = y + b • v → x = y ∧ a = b := by
  obtain ⟨L,hc,hk,hl⟩ := ht
  let S := ⋃ A ∈ L, ⋃ B ∈ L, directions A B
  have hd : dimH S ≤ ((2*n-1 : ℕ) : ℝ≥0∞) := by
    unfold S
    rw [dimH_bUnion hc]
    refine iSup₂_le fun A ha => ?_
    rw [dimH_bUnion hc]
    refine iSup₂_le fun B hb => ?_
    obtain ⟨m,hm,s,f,hs,hf,rfl⟩ := hl A ha
    obtain ⟨l,hl,t,g,ht,hg,rfl⟩ := hl B hb
    exact dim_directions hm hl hs ht hf hg
  have hn' : dimH S < Module.finrank ℝ (Target n) := by
    apply hd.trans_lt
    apply Nat.cast_lt.mpr
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨v,hv⟩ := (dense_compl_of_dimH_lt_finrank hn').nonempty
  refine ⟨v,?_⟩
  intro x hx y hy a b he
  by_cases h : a = b
  · subst b
    exact ⟨add_right_cancel he,rfl⟩
  obtain ⟨A,hA,hx'⟩ := mem_sUnion.mp (hk hx)
  obtain ⟨B,hB,hy'⟩ := mem_sUnion.mp (hk hy)
  exfalso
  apply hv
  refine mem_iUnion₂.mpr ⟨A,hA,mem_iUnion₂.mpr ⟨B,hB,x,hx',y,hy',(b-a)⁻¹,?_⟩⟩
  have he' : x-y = (b-a) • v := by
    rw [sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
  rw [he',inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm h))]

end Directions

section LowDimensionalLayers

variable {I : Type u} {m n : ℕ} {K : Set (Target n)}

private theorem thin_with_cells [Finite I] (hlt : m < n) (ht : thin n K)
    {F : I × Box m → Target n} (hf : ∀ i, ContDiffOn ℝ 1 (fun x => F (i,x)) (ball 0 1)) :
    thin n (K ∪ F '' core I m) := by
  obtain ⟨L,hc,hk,hl⟩ := ht
  let A := fun i : I => (fun x => F (i,x)) '' ball 0 1
  refine ⟨L ∪ range A,hc.union (countable_range A),?_,?_⟩
  · rintro y (hy|⟨⟨i,x⟩,hx,rfl⟩)
    · obtain ⟨U,hU,hy'⟩ := mem_sUnion.mp (hk hy)
      exact mem_sUnion.mpr ⟨U,Or.inl hU,hy'⟩
    · exact mem_sUnion.mpr ⟨A i,Or.inr ⟨i,rfl⟩,x,hx.2,rfl⟩
  · rintro U (h|⟨i,rfl⟩)
    · exact hl U h
    · exact ⟨m,hlt,ball 0 1,fun x => F (i,x),isOpen_ball,hf i,rfl⟩

private theorem add_features [Finite I] {J : Type*} (hlt : m < n) (ht : thin n K)
    {b : I × Box m → Target n} (hb : ∀ i, ContinuousOn (fun x => b (i,x)) (sphere 0 1))
    (w : J → I × Box m → ℝ) (hw : ∀ j i, ContDiff ℝ 1 (fun x => w j (i,x)))
    (hz : ∀ j, ∀ x ∈ rim I m, w j x = 0) (s : Finset J) :
    ∃ F : I × Box m → Target n,
      (∀ i, Continuous (fun x => F (i,x))) ∧ EqOn F b (rim I m) ∧
      (∀ i, ContDiffOn ℝ 1 (fun x => F (i,x)) (ball 0 1)) ∧
      (∀ x ∈ core I m, F x ∈ K → ∀ j ∈ s, w j x = 0) ∧
      (∀ x ∈ core I m, ∀ y ∈ core I m, F x = F y → ∀ j ∈ s, w j x = w j y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    choose f hf he hd using fun i => smooth_boundary (hb i)
    exact ⟨fun x => f x.1 x.2,hf,fun z h => he z.1 h.2,
      fun i => (hd i).of_le (by norm_num),by simp,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨F,hf,he,hd,ha,hi⟩ := ih
    obtain ⟨v,hv⟩ := thin_direction (by omega) (thin_with_cells hlt ht hd)
    let G := fun x => F x + w j x • v
    have hmem : ∀ x ∈ core I m, F x ∈ K ∪ F '' core I m :=
      fun x hx => Or.inr ⟨x,hx,rfl⟩
    refine ⟨G,fun i => (hf i).add ((hw j i).continuous.smul continuous_const),
      ?_,fun i => (hd i).add ((hw j i).contDiffOn.smul contDiffOn_const),?_,?_⟩
    · intro x hx
      simp only [G,hz j x hx,zero_smul,add_zero,he hx]
    · intro x hx hK l hl
      have hh := hv _ (hmem x hx) _ (Or.inl hK) (w j x) 0 (by simp [G])
      rcases Finset.mem_insert.mp hl with rfl|hl'
      · exact hh.2
      · exact ha x hx (hh.1.symm ▸ hK) l hl'
    · intro x hx y hy hxy l hl
      have hh := hv _ (hmem x hx) _ (hmem y hy) _ _ hxy
      rcases Finset.mem_insert.mp hl with rfl|hl'
      · exact hh.2
      · exact hi x hx y hy hh.1 l hl'

variable [TopologicalSpace I] [DiscreteTopology I] [Finite I]

theorem lower_layer {m : ℕ} (hlt : m < n) (_hk : IsCompact K) (ht : thin n K)
    {b : I × Box m → Target n}
    (hg : ContinuousOn b (rim I m)) (_hm : MapsTo b (rim I m) K) :
    ∃ G, Layer K b G ∧ InjOn G (core I m) ∧ thin n (K ∪ G '' core I m) := by
  obtain ⟨d,hd,hc,_⟩ := (isOpen_ball (x := (0 : Box m)) (ε := 1)).exists_contDiff_support_eq (n := 1)
  obtain ⟨k,hk'⟩ := Countable.exists_injective_nat I
  let w : Option (Option (Fin m)) → I × Box m → ℝ :=
    fun j x => d x.2 * (match j with
      | none => 1
      | some none => (k x.1 : ℝ)
      | some (some l) => x.2 l)
  have hw : ∀ j i, ContDiff ℝ 1 (fun x => w j (i,x)) := by
    rintro (_|(_|l)) i <;> simp only [w] <;> fun_prop
  have hz : ∀ j, ∀ x ∈ rim I m, w j x = 0 := by
    intro j x hx
    have h0 : d x.2 = 0 := by
      by_contra hn
      have hb' : x.2 ∈ ball 0 1 := hd ▸ (show x.2 ∈ Function.support d from hn)
      exact (mem_ball.mp hb').ne (mem_sphere.mp hx.2)
    simp [w,h0]
  have hbc : ∀ i, ContinuousOn (fun x => b (i,x)) (sphere 0 1) :=
    fun i => (continuousOn_prod_of_discrete_left.mp hg i).mono (fun _ h => ⟨trivial,h⟩)
  obtain ⟨G,hG,he,hsm,ha,hi⟩ := add_features hlt ht hbc w hw hz Finset.univ
  have hne : ∀ x ∈ core I m, d x.2 ≠ 0 :=
    fun x hx => (show x.2 ∈ Function.support d from hd.symm ▸ hx.2)
  have hinj : InjOn G (core I m) := by
    intro x hx y hy hxy
    have hh := hi _ hx _ hy hxy
    have he' : d x.2 = d y.2 := by simpa [w] using hh none (Finset.mem_univ _)
    have hl : d x.2 * (k x.1 : ℝ) = d y.2 * (k y.1 : ℝ) := hh (some none) (Finset.mem_univ _)
    rw [← he'] at hl
    refine Prod.ext (hk' (Nat.cast_injective (R := ℝ) (mul_left_cancel₀ (hne x hx) hl))) ?_
    funext l
    have he'' : d x.2 * x.2 l = d y.2 * y.2 l := hh (some (some l)) (Finset.mem_univ _)
    rw [← he'] at he''
    exact mul_left_cancel₀ (hne x hx) he''
  refine ⟨G,⟨(continuous_prod_of_discrete_left.mpr hG).continuousOn,he,?_,?_⟩,
    hinj,thin_with_cells hlt ht hsm⟩
  · intro x hx hK
    exact hne x hx (by simpa [w] using ha x hx hK none (Finset.mem_univ _))
  · apply Set.finite_empty.subset
    rintro x ⟨hx,y,hy,hn,he'⟩
    exact (hn (hinj hx hy he')).elim

end LowDimensionalLayers

section Genericity

open Filter TopologicalSpace

theorem residual_local {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] {s : Set X} (hs : IsOpen s)
    {Q : P → X → Prop} (ho : IsOpen {z : P × X | z.2 ∈ s ∧ Q z.1 z.2})
    (hd : ∀ x ∈ s, ∃ U ∈ 𝓝 x, Dense {p | ∀ y ∈ U, Q p y}) :
    ∀ᶠ p in residual P, ∀ x ∈ s, Q p x := by
  have h : ∀ x ∈ s, ∃ K ∈ 𝓝 x, ∀ᶠ p in residual P, ∀ y ∈ K, Q p y := by
    intro x hx
    obtain ⟨U,hU,hD⟩ := hd x hx
    obtain ⟨K,hxK,hKU,hK⟩ := LocallyCompactSpace.local_compact_nhds x _
      (inter_mem (hs.mem_nhds hx) hU)
    refine ⟨K,hxK,?_⟩
    change {p | ∀ y ∈ K, Q p y} ∈ residual P
    apply residual_of_dense_open
    · rw [isOpen_iff_mem_nhds]
      intro p hp
      have hsub : ({p} : Set P) ×ˢ K ⊆ {z : P × X | z.2 ∈ s ∧ Q z.1 z.2} := by
        rintro ⟨z,y⟩ ⟨hz,hy⟩
        change z = p at hz
        subst z
        exact ⟨(hKU hy).1,hp _ hy⟩
      obtain ⟨u,v,hu,_,hpu,hv,huv⟩ := generalized_tube_lemma isCompact_singleton hK ho hsub
      exact mem_of_superset (hu.mem_nhds (hpu rfl)) fun a ha y hy =>
        (huv (show (a,y) ∈ u ×ˢ v from ⟨ha,hv hy⟩)).2
    · apply hD.mono
      intro p hp y hy
      exact hp _ (hKU hy).2
  choose K hk hr using h
  obtain ⟨t,ht,hcov⟩ := (show IsLindelof s from IsLindelof.of_coe).elim_nhds_subcover' K hk
  have he : ∀ᶠ p in residual P, ∀ x ∈ t, ∀ y ∈ K x x.2, Q p y :=
    (eventually_countable_ball ht).mpr fun x _ => hr x x.2
  filter_upwards [he] with p hp y hy
  obtain ⟨x,hx,hy'⟩ := mem_iUnion₂.mp (hcov hy)
  exact hp _ hx _ hy'

end Genericity
section Parameters

open Filter TopologicalSpace

abbrev Jet (n : ℕ) := C(Box n, Target n) × C(Box n, Box n →L[ℝ] Target n)

def trial (n : ℕ) : Set (Jet n) :=
  {p | ContDiff ℝ 2 p.1 ∧ (∀ x, HasFDerivAt p.1 (p.2 x) x) ∧
    ∀ x ∉ ball 0 1, p.1 x = 0}

abbrev Variation (n : ℕ) := ↥(closure (trial n))

variable {n : ℕ}

theorem zero_trial (n : ℕ) : (0 : Jet n) ∈ trial n := by
  exact ⟨contDiff_const,fun _ => hasFDerivAt_const _ _,fun _ _ => rfl⟩

theorem variation_baire {I : Type*} [Finite I] (n : ℕ) :
    BaireSpace (I → Variation n) := by
  have : IsCompletelyMetrizableSpace (Jet n) :=
    IsCompletelyMetrizableSpace.of_completeSpace_metrizable (X := Jet n)
  have : IsCompletelyMetrizableSpace (Variation n) := isClosed_closure.isCompletelyMetrizableSpace
  infer_instance

theorem variation_properties (p : Variation n) :
    (∀ x, HasFDerivAt p.val.1 (p.val.2 x) x) ∧ ∀ x ∉ ball 0 1, p.val.1 x = 0 := by
  obtain ⟨q,hq,ht⟩ := mem_closure_iff_seq_limit.mp p.2
  have h0 : ∀ x, Tendsto (fun k => (q k).1 x) atTop (𝓝 (p.val.1 x)) := by
    intro x
    have hc : Continuous (fun a : Jet n => a.1 x) := by fun_prop
    exact (hc.tendsto _).comp ht
  have h1 : TendstoLocallyUniformlyOn (fun k => ((q k).2 : Box n → Box n →L[ℝ] Target n))
      p.val.2 atTop univ := by
    rw [tendstoLocallyUniformlyOn_univ]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ((continuous_snd.tendsto _).comp ht)
  constructor
  · intro x
    exact hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ h1
      (fun k y _ => (hq k).2.1 y) (fun y _ => h0 y) (mem_univ x)
  · intro x hx
    exact tendsto_nhds_unique (h0 x) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun k => ((hq k).2.2 _ hx).symm))

theorem variation_smooth (p : Variation n) : ContDiff ℝ 1 p.val.1 :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨p.val.2,p.val.2.continuous,(variation_properties p).1⟩

theorem variation_dense {I : Type*} [Finite I] (n : ℕ) :
    Dense {p : I → Variation n | ∀ i, (p i).val ∈ trial n} := by
  classical
  intro p
  have aux : ∀ i, ∃ q : ℕ → Variation n,
      (∀ k, (q k).val ∈ trial n) ∧ Tendsto q atTop (𝓝 (p i)) := by
    intro i
    obtain ⟨q,hq,ht⟩ := mem_closure_iff_seq_limit.mp (p i).2
    exact ⟨fun k => ⟨q k,subset_closure (hq k)⟩,hq,tendsto_subtype_rng.mpr ht⟩
  choose q hq ht using aux
  exact mem_closure_iff_seq_limit.mpr ⟨fun k i => q i k,fun k i => hq i k,
    tendsto_pi_nhds.mpr ht⟩

end Parameters
section Masks

open Filter TopologicalSpace

variable {n : ℕ}

theorem trial_add {p q : Jet n} (hp : p ∈ trial n) (hq : q ∈ trial n) : p + q ∈ trial n := by
  refine ⟨hp.1.add hq.1,fun x => (hp.2.1 x).add (hq.2.1 x),?_⟩
  intro x hx
  change p.1 x + q.1 x = 0
  rw [hp.2.2 x hx,hq.2.2 x hx,add_zero]

theorem trial_mask {w : Box n → ℝ} (hw : ContDiff ℝ 2 w) (hz : ∀ x ∉ ball 0 1, w x = 0) :
    ∃ a : Target n → Jet n, Continuous a ∧ a 0 = 0 ∧
      (∀ v, a v ∈ trial n) ∧ (∀ v x, (a v).1 x = w x • v) := by
  let A : C(Target n × Box n, Target n) :=
    ⟨fun p => w p.2 • p.1,(hw.continuous.comp continuous_snd).smul continuous_fst⟩
  let L := ContinuousLinearMap.smulRightL ℝ (Box n) (Target n)
  have hd := hw.continuous_fderiv (by norm_num)
  let B : C(Target n × Box n, Box n →L[ℝ] Target n) :=
    ⟨fun p => L (fderiv ℝ w p.2) p.1,
      (L.continuous.comp (hd.comp continuous_snd)).clm_apply continuous_fst⟩
  refine ⟨fun v => (A.curry v,B.curry v),A.curry.continuous.prodMk B.curry.continuous,
    ?_,?_,fun _ _ => rfl⟩
  · refine Prod.ext ?_ ?_
    · apply ContinuousMap.ext
      intro x
      change w x • (0 : Target n) = 0
      rw [smul_zero]
    · apply ContinuousMap.ext
      intro x
      exact map_zero (L (fderiv ℝ w x))
  · intro v
    refine ⟨hw.smul contDiff_const,?_,?_⟩
    · intro x
      exact ((hw.differentiable (by norm_num) x).hasFDerivAt.smul_const v)
    · intro x hx
      change w x • v = 0
      rw [hz x hx,zero_smul]

theorem smooth_cutoff {x : Box n} {U : Set (Box n)} (hu : U ∈ 𝓝 x) :
    ∃ w : Box n → ℝ, ContDiff ℝ 2 w ∧ (∀ᶠ z in 𝓝 x, w z = 1) ∧ ∀ z ∉ U, w z = 0 := by
  obtain ⟨f,hf,_,hc,_,he⟩ := exists_contDiff_tsupport_subset (n := 2) hu
  let g : ContDiffBump (1:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  refine ⟨g ∘ f,g.contDiff.comp hc,?_,?_⟩
  · have ht : Tendsto f (𝓝 x) (𝓝 1) := he ▸ hc.continuous.tendsto x
    exact ht.eventually g.eventuallyEq_one
  · intro z hz
    have h0 : f z = 0 := by
      by_contra hn
      exact hz (hf (subset_closure (show z ∈ Function.support f from hn)))
    rw [comp_apply,h0]
    apply g.zero_of_le_dist
    change (1:ℝ)/2 ≤ dist 0 (1:ℝ)
    norm_num

end Masks
section Avoidance

open Filter TopologicalSpace

theorem residual_by_motion {P X V : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [TopologicalSpace V] [Zero V] {A : Set P} (ha : Dense A)
    {s : Set X} (hs : IsOpen s) {Q : P → X → Prop}
    (ho : IsOpen {z : P × X | z.2 ∈ s ∧ Q z.1 z.2})
    (hd : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ p ∈ A, ∃ a : V → P, Continuous a ∧ a 0 = p ∧
      Dense {t | ∀ y ∈ U, Q (a t) y}) :
    ∀ᶠ p in residual P, ∀ x ∈ s, Q p x := by
  apply residual_local hs ho
  intro x hx
  obtain ⟨U,hU,h⟩ := hd x hx
  refine ⟨U,hU,?_⟩
  intro y
  refine closure_minimal (s := A) ?_ isClosed_closure (ha y)
  intro p hp
  obtain ⟨a,ca,ea,da⟩ := h p hp
  rw [← ea]
  exact ca.closure_preimage_subset {q | ∀ z ∈ U, Q q z} (da 0)

theorem residual_avoid {P X V : Type*} [TopologicalSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hlt : Module.finrank ℝ X < Module.finrank ℝ V)
    {A : Set P} (ha : Dense A) {s : Set X} (hs : IsOpen s) {Q : P → X → Prop}
    (ho : IsOpen {z : P × X | z.2 ∈ s ∧ Q z.1 z.2})
    (hd : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ p ∈ A, ∃ a : V → P, Continuous a ∧ a 0 = p ∧
      ∃ f : X → V, ContDiffOn ℝ 1 f s ∧ ∀ y ∈ U, ∀ t, ¬Q (a t) y → t = f y) :
    ∀ᶠ p in residual P, ∀ x ∈ s, Q p x := by
  apply residual_by_motion (V := V) ha hs ho
  intro x hx
  obtain ⟨U,hU,h⟩ := hd x hx
  refine ⟨s ∩ U,inter_mem (hs.mem_nhds hx) hU,?_⟩
  intro p hp
  obtain ⟨a,ca,ea,f,hf,he⟩ := h p hp
  refine ⟨a,ca,ea,?_⟩
  have hh : Dense (f '' s)ᶜ :=
    dense_compl_of_dimH_lt_finrank ((dim_image_open hs hf).trans_lt (Nat.cast_lt.mpr hlt))
  apply hh.mono
  intro t ht y hy
  by_contra hn
  exact ht ⟨y,hy.1,(he _ hy.2 t hn).symm⟩

end Avoidance

section Motion

open Filter TopologicalSpace

variable {I : Type u} {J : Type v} {n : ℕ}

def evalVar (p : I → Variation n) (x : I × Box n) : Target n :=
  (p x.1).val.1 x.2

theorem trial_sum {a : J → Jet n} (ha : ∀ j, a j ∈ trial n) (s : Finset J) :
    ∑ j ∈ s, a j ∈ trial n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_trial n
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact trial_add (ha j) ih

variable [TopologicalSpace I] [DiscreteTopology I]

theorem site_mask (p : I × Box n) (hp : p ∈ core I n)
    (s : Set (I × Box n)) (hs : s.Finite) (hne : p ∉ s) :
    ∃ w : I → Box n → ℝ, (∀ i, ContDiff ℝ 2 (w i)) ∧
      (∀ i, ∀ x ∉ ball 0 1, w i x = 0) ∧
      (∀ᶠ z in 𝓝 p, w z.1 z.2 = 1) ∧ ∀ y ∈ s, ∀ᶠ z in 𝓝 y, w z.1 z.2 = 0 := by
  classical
  have ho : IsOpen (core I n \ s) := (isOpen_univ.prod isOpen_ball).sdiff hs.isClosed
  obtain ⟨S,hS,hc,he⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds ⟨hp,hne⟩)
  have ht : Continuous (fun x : Box n => (p.1,x)) := continuous_const.prodMk continuous_id
  obtain ⟨f,hf,h1,h0⟩ := smooth_cutoff ((ht.tendsto p.2) hS)
  let w : I → Box n → ℝ := fun i => if i = p.1 then f else 0
  have hw : ∀ z : I × Box n, z ∉ S → w z.1 z.2 = 0 := by
    rintro ⟨i,x⟩ hx
    by_cases hi : i = p.1
    · subst i
      simpa [w] using h0 x hx
    · simp [w,hi]
  refine ⟨w,?_,?_,?_,?_⟩
  · intro i
    unfold w
    split
    · exact hf
    · exact contDiff_const
  · intro i x hx
    exact hw (i,x) (fun h => hx (he h).1.2)
  · have hi : ∀ᶠ z in 𝓝 p, z.1 = p.1 :=
      (continuous_fst.tendsto p) ((isOpen_discrete {p.1}).mem_nhds rfl)
    filter_upwards [hi, (continuous_snd.tendsto p).eventually h1] with z hz hz'
    simp only [w,if_pos hz]
    exact hz'
  · intro y hy
    have hy' : y ∈ Sᶜ := fun h => (he h).2 hy
    filter_upwards [hc.isOpen_compl.mem_nhds hy'] with z hz
    exact hw z hz

variable [Fintype J]

theorem move_sites (f : J → I × Box n) (hf : Injective f) (hi : ∀ j, f j ∈ core I n) :
    ∃ U : J → Set (I × Box n), (∀ j, U j ∈ 𝓝 (f j)) ∧
      ∀ p : I → Variation n, (∀ i, (p i).val ∈ trial n) →
      ∃ a : (J → Target n) → I → Variation n, Continuous a ∧ a 0 = p ∧
        ∀ j, ∀ z ∈ U j, ∀ t, evalVar (a t) z = evalVar p z + t j := by
  classical
  have hb : ∀ j, ∃ w : I → Box n → ℝ, (∀ i, ContDiff ℝ 2 (w i)) ∧
      (∀ i, ∀ x ∉ ball 0 1, w i x = 0) ∧
      ∀ k, ∀ᶠ z in 𝓝 (f k), w z.1 z.2 = if j = k then 1 else 0 := by
    intro j
    obtain ⟨w,hw,hz,h1,h0⟩ := site_mask (f j) (hi j) (f '' {j}ᶜ)
      ((toFinite _).image f) (by rintro ⟨k,hk,h⟩; exact hk (hf h))
    refine ⟨w,hw,hz,?_⟩
    intro k
    by_cases hj : j = k
    · subst k
      simpa using h1
    · rw [if_neg hj]
      exact h0 (f k) ⟨k,Ne.symm hj,rfl⟩
  choose w hw hz h using hb
  choose b cb eb tb vb using fun j i => trial_mask (hw j i) (hz j i)
  let U := fun k => {z : I × Box n | ∀ j, w j z.1 z.2 = if j = k then 1 else 0}
  refine ⟨U,fun k => eventually_all.mpr (fun j => h j k),?_⟩
  intro p hp
  let a : (J → Target n) → I → Jet n := fun t i => (p i).val + ∑ j, b j i (t j)
  have ha : ∀ t i, a t i ∈ closure (trial n) :=
    fun t i => subset_closure (trial_add (hp i) (trial_sum (fun j => tb j i (t j)) _))
  refine ⟨fun t i => ⟨a t i,ha t i⟩,?_,?_,?_⟩
  · apply continuous_pi
    intro i
    exact (continuous_const.add (continuous_finsetSum _ fun j _ =>
      (cb j i).comp (continuous_apply j))).subtype_mk _
  · funext i
    apply Subtype.ext
    change a 0 i = (p i).val
    simp [a,eb]
  · intro j z hU t
    change (a t z.1).1 z.2 = (p z.1).val.1 z.2 + t j
    simp only [a,Prod.fst_add,ContinuousMap.add_apply,Prod.fst_sum,ContinuousMap.sum_apply,vb]
    have hh : ∀ k, w k z.1 z.2 = if k = j then 1 else 0 := hU
    simp [hh,ite_smul]

end Motion

section Values

open Filter TopologicalSpace

variable {I : Type u} {n : ℕ}

def pert (B : I × Box n → Target n) (p : I → Variation n) (x : I × Box n) :=
  B x + evalVar p x

structure Initial (B : I × Box n → Target n) : Prop where
  cont : ∀ i, Continuous (fun x => B (i,x))
  smooth : ∀ i, ContDiffOn ℝ 2 (fun x => B (i,x)) (ball 0 1)

variable {B : I × Box n → Target n}

theorem Initial.cont_at_label (h : Initial B) (i : I) :
    Continuous (fun z : (I → Variation n) × Box n => pert B z.1 (i,z.2)) := by
  have h1 : Continuous (fun p : I → Variation n => (p i).val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp (continuous_apply i))
  exact ((h.cont i).comp continuous_snd).add
    ((h1.comp continuous_fst).eval continuous_snd)

theorem Initial.smooth_pert (h : Initial B) (p : I → Variation n) (i : I) :
    ContDiffOn ℝ 1 (fun x => pert B p (i,x)) (ball 0 1) :=
  ((h.smooth i).of_le (by norm_num)).add (variation_smooth (p i)).contDiffOn

variable [TopologicalSpace I] [DiscreteTopology I]

theorem initial_exists {g : I × Box n → Target n} (hg : ContinuousOn g (rim I n)) :
    ∃ B, Initial B ∧ ∀ p, Continuous (pert B p) ∧ EqOn (pert B p) g (rim I n) := by
  have hbc : ∀ i, ContinuousOn (fun x => g (i,x)) (sphere 0 1) :=
    fun i => (continuousOn_prod_of_discrete_left.mp hg i).mono (fun _ h => ⟨trivial,h⟩)
  choose f hf he hd using fun i => smooth_boundary (hbc i)
  let B := fun z : I × Box n => f z.1 z.2
  have hi : Initial B := ⟨hf,hd⟩
  refine ⟨B,hi,?_⟩
  intro p
  refine ⟨continuous_prod_of_discrete_left.mpr fun i => (hf i).add (p i).val.1.continuous,?_⟩
  rintro ⟨i,x⟩ hx
  have h : x ∉ ball 0 1 := fun h' => (mem_ball.mp h').ne (mem_sphere.mp hx.2)
  change f i x + (p i).val.1 x = g (i,x)
  rw [(variation_properties (p i)).2 x h,add_zero,he i hx.2]

variable [Finite I] {J : Type} [Fintype J]
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [Finite I] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem move_repeated {f : J → I × Box n} (hi : ∀ j, f j ∈ core I n)
    (A : V → J → Target n) (ha : Continuous A) (ha0 : A 0 = 0)
    (hs : ∀ j k, f j = f k → ∀ t, A t j = A t k) :
    ∃ U : J → Set (I × Box n), (∀ j, U j ∈ 𝓝 (f j)) ∧
      ∀ p : I → Variation n, (∀ i, (p i).val ∈ trial n) →
      ∃ a : V → I → Variation n, Continuous a ∧ a 0 = p ∧
        ∀ j, ∀ z ∈ U j, ∀ t, evalVar (a t) z = evalVar p z + A t j := by
  classical
  let : Fintype (range f) := (finite_range f).fintype
  choose k hk using (fun x : range f => x.property : ∀ x : range f, ∃ j, f j = x.val)
  have hr : ∀ x : range f, x.val ∈ core I n := fun x => hk x ▸ hi (k x)
  obtain ⟨U,hU,hu⟩ := move_sites (fun x : range f => x.val) Subtype.val_injective hr
  let r : J → range f := fun j => ⟨f j,mem_range_self j⟩
  refine ⟨U ∘ r,fun j => hU (r j),?_⟩
  intro p hp
  obtain ⟨a,ca,ea,ev⟩ := hu p hp
  let C := fun t x => A t (k x)
  have cC : Continuous C := continuous_pi fun x => (continuous_apply (k x)).comp ha
  have eC : C 0 = 0 := by funext x; simp [C,ha0]
  refine ⟨a ∘ C,ca.comp cC,by rw [comp_apply,eC,ea],?_⟩
  intro j z hz t
  exact (ev (r j) z hz (C t)).trans (congrArg (evalVar p z + ·) (hs _ j (hk (r j)) t))

theorem avoid_repeated (h : Initial B) (hlt : Module.finrank ℝ X < Module.finrank ℝ V)
    {s : Set X} (hs : IsOpen s) (i : J → I) (f : J → X → Box n)
    (hf : ∀ j, ContDiffOn ℝ 1 (f j) s)
    (hm : ∀ x ∈ s, ∀ j, f j x ∈ ball 0 1)
    (W : X → (J → Target n) → V)
    (hw : ContDiffOn ℝ 1 (uncurry W) (s ×ˢ univ))
    (A : V → J → Target n) (ha : Continuous A) (ha0 : A 0 = 0)
    (hi : ∀ x ∈ s, ∀ j k, (i j,f j x) = (i k,f k x) → ∀ t, A t j = A t k)
    (he : ∀ x ∈ s, ∀ w t, W x (w + A t) = W x w + t) :
    ∀ᶠ p in residual (I → Variation n), ∀ x ∈ s,
      W x (fun j => pert B p (i j,f j x)) ≠ 0 := by
  let vals : (I → Variation n) → X → J → Target n :=
    fun p x j => pert B p (i j,f j x)
  have hd : ∀ p, ContDiffOn ℝ 1 (fun x => W x (vals p x)) s := by
    intro p
    have hv : ContDiffOn ℝ 1 (vals p) s :=
      contDiffOn_pi.mpr fun j => (h.smooth_pert p (i j)).comp (hf j) (fun x hx => hm x hx j)
    exact hw.comp (contDiffOn_id.prodMk hv) (fun _ hx => ⟨hx,trivial⟩)
  have ho : IsOpen {z : (I → Variation n) × X | z.2 ∈ s ∧ W z.2 (vals z.1 z.2) ≠ 0} := by
    let D : Set ((I → Variation n) × X) := Prod.snd ⁻¹' s
    have hv : ContinuousOn (fun z : (I → Variation n) × X => vals z.1 z.2) D := by
      apply continuousOn_pi.mpr
      intro j
      exact (h.cont_at_label (i j)).comp_continuousOn
        (continuous_fst.continuousOn.prodMk ((hf j).continuousOn.comp
          continuous_snd.continuousOn (fun _ hx => hx)))
    have hc : ContinuousOn (fun z : (I → Variation n) × X => W z.2 (vals z.1 z.2)) D :=
      hw.continuousOn.comp (continuous_snd.continuousOn.prodMk hv) (fun _ hx => ⟨hx,trivial⟩)
    exact hc.isOpen_inter_preimage (hs.preimage continuous_snd)
      (isClosed_singleton (x := (0 : V))).isOpen_compl
  apply residual_avoid hlt (variation_dense n) hs ho
  intro x hx
  obtain ⟨U,hU,hu⟩ := move_repeated (f := fun j => (i j,f j x))
    (fun j => ⟨trivial,hm x hx j⟩) A ha ha0 (hi x hx)
  have hn : ∀ᶠ y in 𝓝 x, ∀ j, (i j,f j y) ∈ U j :=
    eventually_all.mpr fun j => (continuousAt_const.prodMk
      ((hf j).continuousOn.continuousAt (hs.mem_nhds hx))) (hU j)
  refine ⟨{y | y ∈ s ∧ ∀ j, (i j,f j y) ∈ U j},inter_mem (hs.mem_nhds hx) hn,?_⟩
  intro p hp
  obtain ⟨a,ca,ea,ev⟩ := hu p hp
  refine ⟨a,ca,ea,fun y => -W y (vals p y),(hd p).neg,?_⟩
  intro y hy t ht
  have e : vals (a t) y = vals p y + A t := by
    funext j
    simp only [vals,pert,ev j _ (hy.2 j),Pi.add_apply,add_assoc]
  change ¬ W y (vals (a t) y) ≠ 0 at ht
  rw [e,he y hy.1] at ht
  exact eq_neg_of_add_eq_zero_right (not_ne_iff.mp ht)

theorem avoid_values (h : Initial B) (hlt : Module.finrank ℝ X < Module.finrank ℝ V)
    {s : Set X} (hs : IsOpen s) (i : J → I) (f : J → X → Box n)
    (hf : ∀ j, ContDiffOn ℝ 1 (f j) s)
    (hm : ∀ x ∈ s, ∀ j, f j x ∈ ball 0 1)
    (hi : ∀ x ∈ s, Injective fun j => (i j,f j x))
    (W : X → (J → Target n) → V)
    (hw : ContDiffOn ℝ 1 (uncurry W) (s ×ˢ univ))
    (A : V → J → Target n) (ha : Continuous A) (ha0 : A 0 = 0)
    (he : ∀ x ∈ s, ∀ w t, W x (w + A t) = W x w + t) :
    ∀ᶠ p in residual (I → Variation n), ∀ x ∈ s,
      W x (fun j => pert B p (i j,f j x)) ≠ 0 := by
  exact avoid_repeated h hlt hs i f hf hm W hw A ha ha0
    (fun x hx j k h' t => congrArg (A t) (hi x hx h')) he

end Values

section Configs

open Filter TopologicalSpace

variable {I : Type u} [TopologicalSpace I] [DiscreteTopology I] [Finite I]
variable {n : ℕ} {B : I × Box n → Target n}
variable {J : Type} [Fintype J]
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem avoid_grouped (h : Initial B) (hlt : Module.finrank ℝ X < Module.finrank ℝ V)
    {s : Set X} (hs : IsOpen s) (i : J → I) (f : J → X → Box n)
    (hf : ∀ j, ContDiffOn ℝ 1 (f j) s)
    (W : X → (J → Target n) → V)
    (hw : ContDiffOn ℝ 1 (uncurry W) (s ×ˢ univ))
    (A : V → J → Target n) (ha : Continuous A) (ha0 : A 0 = 0)
    (he : ∀ x ∈ s, ∀ w t, W x (w + A t) = W x w + t) :
    ∀ᶠ p in residual (I → Variation n), ∀ x ∈ s,
      (∀ j, f j x ∈ ball 0 1) → (∀ j k, (i j,f j x) = (i k,f k x) → ∀ t, A t j = A t k) →
      W x (fun j => pert B p (i j,f j x)) ≠ 0 := by
  let D := {x | x ∈ s ∧ (∀ j, f j x ∈ ball 0 1) ∧ (∀ j k, (i j,f j x) = (i k,f k x) → ∀ t, A t j = A t k)}
  have ho : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx,hc,hi⟩
    have ht := fun j => (hf j).continuousOn.continuousAt (hs.mem_nhds hx)
    have hu : ∀ᶠ y in 𝓝 x, ∀ j, f j y ∈ ball 0 1 :=
      eventually_all.mpr fun j => ht j (isOpen_ball.mem_nhds (hc j))
    have hv : ∀ᶠ y in 𝓝 x, ∀ j k, (i j,f j y) = (i k,f k y) → ∀ t, A t j = A t k := by
      apply eventually_all.mpr
      intro j
      apply eventually_all.mpr
      intro k
      by_cases hj : (i j,f j x) = (i k,f k x)
      · exact Eventually.of_forall fun _ _ => hi j k hj
      have hc' : ∀ l, ContinuousAt (fun y => (i l,f l y)) x :=
        fun l => continuousAt_const.prodMk (ht l)
      exact (((hc' j).ne_iff_eventually_ne (hc' k)).mp hj).mono fun _ h' hh => (h' hh).elim
    filter_upwards [hs.mem_nhds hx,hu,hv] with y hy hy' hy''
    exact ⟨hy,hy',hy''⟩
  have hd : D ⊆ s := fun _ hx => hx.1
  have hh := avoid_repeated h hlt ho i f (fun j => (hf j).mono hd) (fun _ hx => hx.2.1)
    W (hw.mono (prod_mono hd (Subset.refl _))) A ha ha0 (fun _ hx => hx.2.2)
      (fun x hx => he x hx.1)
  exact hh.mono fun _ hp x hx hm hi => hp x ⟨hx,hm,hi⟩

theorem avoid_configs (h : Initial B) (hlt : Module.finrank ℝ X < Module.finrank ℝ V)
    {s : Set X} (hs : IsOpen s) (i : J → I) (f : J → X → Box n)
    (hf : ∀ j, ContDiffOn ℝ 1 (f j) s)
    (W : X → (J → Target n) → V)
    (hw : ContDiffOn ℝ 1 (uncurry W) (s ×ˢ univ))
    (A : V → J → Target n) (ha : Continuous A) (ha0 : A 0 = 0)
    (he : ∀ x ∈ s, ∀ w t, W x (w + A t) = W x w + t) :
    ∀ᶠ p in residual (I → Variation n), ∀ x ∈ s,
      (∀ j, f j x ∈ ball 0 1) → Injective (fun j => (i j,f j x)) →
      W x (fun j => pert B p (i j,f j x)) ≠ 0 := by
  filter_upwards [avoid_grouped h hlt hs i f hf W hw A ha ha0 he] with p hp x hx hm hi
  exact hp x hx hm (fun j k h' t => congrArg (A t) (hi h'))

theorem avoids_chart (h : Initial B) (i : I) {m : ℕ} (hm : m < n)
    {s : Set (Box m)} {g : Box m → Target n} (hs : IsOpen s) (hg : ContDiffOn ℝ 1 g s) :
    ∀ᶠ p in residual (I → Variation n), ∀ x ∈ ball 0 1, pert B p (i,x) ∉ g '' s := by
  let D : Set (Box n × Box m) := ball 0 1 ×ˢ s
  have hd : Module.finrank ℝ (Box n × Box m) < Module.finrank ℝ (Target n) := by
    simp only [Module.finrank_prod,Box,Module.finrank_pi,Fintype.card_fin,Target,finrank_euclideanSpace_fin]
    omega
  let W : Box n × Box m → (Unit → Target n) → Target n := fun x w => w () - g x.2
  have hw : ContDiffOn ℝ 1 (uncurry W) (D ×ˢ univ) :=
    ((contDiff_apply ℝ (Target n) ()).comp contDiff_snd).contDiffOn.sub
      (hg.comp contDiffOn_fst.snd (fun _ hz => hz.1.2))
  have he := avoid_values h hd (isOpen_ball.prod hs) (fun _ : Unit => i) (fun _ => Prod.fst)
    (fun _ => contDiffOn_fst) (fun _ hx _ => hx.1) (fun _ _ _ _ _ => Subsingleton.elim _ _)
    W hw (fun t _ => t) (continuous_pi fun _ => continuous_id) rfl
    (by intros; simp only [W,Pi.add_apply]; abel)
  filter_upwards [he] with p hp x hx
  rintro ⟨y,hy,he'⟩
  exact hp (x,y) ⟨hx,hy⟩ (sub_eq_zero.mpr he'.symm)

theorem avoids_thin (h : Initial B) {K : Set (Target n)} (ht : thin n K) :
    ∀ᶠ p in residual (I → Variation n), ∀ x ∈ core I n, pert B p x ∉ K := by
  obtain ⟨L,hc,hk,hl⟩ := ht
  have hall : ∀ᶠ p in residual (I → Variation n), ∀ A ∈ L,
      ∀ i, ∀ x ∈ ball 0 1, pert B p (i,x) ∉ A := by
    apply (eventually_countable_ball hc).mpr
    intro A hA
    obtain ⟨m,hm,s,g,hs,hg,rfl⟩ := hl A hA
    exact eventually_all.mpr fun i => avoids_chart h i hm hs hg
  filter_upwards [hall] with p hp x hx hK
  obtain ⟨A,hA,he⟩ := mem_sUnion.mp (hk hK)
  exact hp A hA x.1 x.2 hx.2 he

end Configs
section Triples

open Filter TopologicalSpace

variable {I : Type u} [TopologicalSpace I] [DiscreteTopology I] [Finite I]
variable {n : ℕ} {B : I × Box n → Target n}

theorem no_triple_labels (h : Initial B) (hn : 0 < n) (i j k : I) :
    ∀ᶠ p in residual (I → Variation n),
      ∀ x ∈ ball 0 1, ∀ y ∈ ball 0 1, ∀ z ∈ ball 0 1,
      (i,x) ≠ (j,y) → (i,x) ≠ (k,z) →
      pert B p (i,x) = pert B p (j,y) → pert B p (i,x) = pert B p (k,z) → (j,y) = (k,z) := by
  let X := Box n × Box n × Box n
  let V := Target n × Target n
  have hd : Module.finrank ℝ X < Module.finrank ℝ V := by
    simp only [X,V,Module.finrank_prod,Box,Module.finrank_pi,Fintype.card_fin,Target,finrank_euclideanSpace_fin]
    omega
  let f : Fin 3 → X → Box n := ![Prod.fst,fun x => x.2.1,fun x => x.2.2]
  let W : X → (Fin 3 → Target n) → V := fun _ w => (w 1 - w 0,w 2 - w 0)
  let A : V → Fin 3 → Target n := fun t => ![0,t.1,t.2]
  have hf : ∀ l, ContDiffOn ℝ 1 (f l) univ := by
    intro l
    fin_cases l
    · exact contDiffOn_fst
    · exact contDiffOn_snd.fst
    · exact contDiffOn_snd.snd
  have hw : ContDiffOn ℝ 1 (uncurry W) (univ ×ˢ univ) := by
    have hc : ∀ l : Fin 3, ContDiff ℝ 1
        (fun z : X × (Fin 3 → Target n) => z.2 l) :=
      fun l => (contDiff_apply ℝ _ l).comp contDiff_snd
    exact (((hc 1).sub (hc 0)).prodMk ((hc 2).sub (hc 0))).contDiffOn
  have ha : Continuous A := by
    apply continuous_pi
    intro l
    fin_cases l
    · exact continuous_const
    · exact continuous_fst
    · exact continuous_snd
  have ha0 : A 0 = 0 := by
    funext l
    fin_cases l <;> rfl
  have he : ∀ x ∈ univ, ∀ w t, W x (w + A t) = W x w + t := by
    intro x _ w t
    change (w 1 + t.1 - (w 0 + 0),w 2 + t.2 - (w 0 + 0)) =
      (w 1 - w 0 + t.1,w 2 - w 0 + t.2)
    congr 1 <;> abel
  have hh := avoid_configs h hd isOpen_univ ![i,j,k] f hf W hw A ha ha0 he
  filter_upwards [hh] with p hp x hx y hy z hz hxy hxz exy exz
  by_contra hyz
  have hm : ∀ l, f l (x,y,z) ∈ ball 0 1 := by
    intro l
    fin_cases l
    · exact hx
    · exact hy
    · exact hz
  refine hp (x,y,z) trivial hm ?_ (Prod.ext (sub_eq_zero.mpr exy.symm) (sub_eq_zero.mpr exz.symm))
  intro a b hab
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | exact (hxy hab).elim
    | exact (hxz hab).elim
    | exact (hyz hab).elim
    | exact (hxy hab.symm).elim
    | exact (hxz hab.symm).elim
    | exact (hyz hab.symm).elim

theorem no_triple (h : Initial B) (hn : 0 < n) :
    ∀ᶠ p in residual (I → Variation n), ∀ x ∈ core I n, ∀ y ∈ core I n, ∀ z ∈ core I n,
      x ≠ y → x ≠ z → pert B p x = pert B p y → pert B p x = pert B p z → y = z := by
  have he := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun k => no_triple_labels h hn i j k
  exact he.mono fun _ hp x hx y hy z hz => hp x.1 y.1 z.1 x.2 hx.2 y.2 hy.2 z.2 hz.2

end Triples

section Slopes

open Filter TopologicalSpace

variable {I : Type u} {n : ℕ} {B : I × Box n → Target n}

def slope (B : I × Box n → Target n) (p : I → Variation n) (i : I) (x : Box n) :=
  fderiv ℝ (fun y => B (i,y)) x + (p i).val.2 x

theorem Initial.deriv (h : Initial B) (p : I → Variation n) (i : I)
    {x : Box n} (hx : x ∈ ball 0 1) :
    HasFDerivAt (fun y => pert B p (i,y)) (slope B p i x) x :=
  (((h.smooth i).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt
    (by norm_num)).hasFDerivAt.add ((variation_properties (p i)).1 x)

theorem Initial.slope_cont (h : Initial B) (i : I) :
    ContinuousOn (fun z : (I → Variation n) × Box n => slope B z.1 i z.2)
      (univ ×ˢ ball 0 1) := by
  have h1 : Continuous (fun p : I → Variation n => (p i).val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp (continuous_apply i))
  exact (((h.smooth i).continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).comp
    continuous_snd.continuousOn (fun _ hx => hx.2)).add
      ((h1.comp continuous_fst).eval continuous_snd).continuousOn

theorem Initial.slope_smooth (h : Initial B) {p : I → Variation n}
    (hp : ∀ i, (p i).val ∈ trial n) (i : I) :
    ContDiffOn ℝ 1 (slope B p i) (ball 0 1) := by
  have hs : ContDiff ℝ 1 (p i).val.2 := by
    have he' : ⇑(p i).val.2 = fderiv ℝ (p i).val.1 := funext fun x =>
      ((variation_properties (p i)).1 x).fderiv.symm
    rw [he']
    exact (hp i).1.fderiv_right (by norm_num)
  exact ((h.smooth i).fderiv_of_isOpen isOpen_ball (by norm_num)).add hs.contDiffOn

theorem move_slope (i : I) (j : Fin n) {x : Box n} (hx : x ∈ ball 0 1) :
    ∃ U ∈ 𝓝 x, ∀ p : I → Variation n, (∀ l, (p l).val ∈ trial n) →
      ∃ a : Target n → I → Variation n, Continuous a ∧ a 0 = p ∧
        ∀ y ∈ U, ∀ v : Box n, v j = 1 → ∀ t, slope B (a t) i y v = slope B p i y v + t := by
  obtain ⟨w,hw,ho,hz⟩ := smooth_cutoff (isOpen_ball.mem_nhds hx)
  have hc : ContDiff ℝ 2 (fun y => w y * y j) := hw.mul (contDiff_apply ℝ ℝ j)
  obtain ⟨b,cb,eb,tb,vb⟩ := trial_mask hc (fun y hy => by rw [hz y hy,zero_mul])
  refine ⟨{y | ∀ᶠ z in 𝓝 y, w z = 1},ho.eventually_nhds,?_⟩
  intro p hp
  let a : Target n → I → Variation n :=
    fun t l => ⟨(p l).val + b t,subset_closure (trial_add (hp l) (tb t))⟩
  refine ⟨a,continuous_pi fun l => (continuous_const.add cb).subtype_mk _,?_,?_⟩
  · funext l
    apply Subtype.ext
    change (p l).val + b 0 = (p l).val
    rw [eb,add_zero]
  intro y hy v hv t
  have hd : HasFDerivAt (b t).1 ((ContinuousLinearMap.proj j : Box n →L[ℝ] ℝ).smulRight t) y := by
    apply (((ContinuousLinearMap.proj j : Box n →L[ℝ] ℝ).hasFDerivAt).smul_const t).congr_of_eventuallyEq
    filter_upwards [show ∀ᶠ z in 𝓝 y, w z = 1 from hy] with z hz'
    rw [vb,hz',one_mul]
    rfl
  have he := ((tb t).2.1 y).unique hd
  change fderiv ℝ (fun z => B (i,z)) y v + ((p i).val.2 y v + (b t).2 y v) =
    (fderiv ℝ (fun z => B (i,z)) y v + (p i).val.2 y v) + t
  rw [he,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,hv,one_smul,add_assoc]

def zeroCoord (j : Fin n) : Submodule ℝ (Box n) :=
  LinearMap.ker (LinearMap.proj j : Box n →ₗ[ℝ] ℝ)

theorem zeroCoord_lt (j : Fin n) :
    Module.finrank ℝ (zeroCoord j) < n := by
  have h : zeroCoord j ≠ ⊤ := by
    intro he
    have ho : (1 : Box n) ∈ zeroCoord j := he.symm ▸ Submodule.mem_top
    exact one_ne_zero (α := ℝ) ho
  simpa [Box,Module.finrank_pi] using Submodule.finrank_lt h

def normalized (j : Fin n) (v : zeroCoord j) : Box n := 1 + v.val

theorem normalized_at (j : Fin n) (v : zeroCoord j) : normalized j v j = 1 := by
  have h : v.val j = 0 := v.property
  simp [normalized,h]

theorem normalized_smooth (j : Fin n) : ContDiff ℝ 1 (normalized j) :=
  contDiff_const.add (zeroCoord j).subtypeL.contDiff

end Slopes
section Immersion

open Filter TopologicalSpace

variable {I : Type u} [Finite I] {n : ℕ} {B : I × Box n → Target n}

theorem normalized_clear (h : Initial B) (i : I) (j : Fin n) :
    ∀ᶠ p in residual (I → Variation n), ∀ x ∈ ball 0 1, ∀ v : zeroCoord j,
      slope B p i x (normalized j v) ≠ 0 := by
  let X := Box n × zeroCoord j
  let s : Set X := ball 0 1 ×ˢ univ
  let R : (I → Variation n) → X → Target n :=
    fun p x => slope B p i x.1 (normalized j x.2)
  have hs : IsOpen s := isOpen_ball.prod isOpen_univ
  have hd : Module.finrank ℝ X < Module.finrank ℝ (Target n) := by
    have hh := zeroCoord_lt j
    simp only [X,Module.finrank_prod,Box,Module.finrank_pi,Fintype.card_fin,Target,finrank_euclideanSpace_fin]
    rw [two_mul]
    exact Nat.add_lt_add_left hh n
  have ho : IsOpen {z : (I → Variation n) × X | z.2 ∈ s ∧ R z.1 z.2 ≠ 0} := by
    let D : Set ((I → Variation n) × X) := Prod.snd ⁻¹' s
    have hl : ContinuousOn (fun z : (I → Variation n) × X => slope B z.1 i z.2.1) D :=
      (h.slope_cont i).comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
        (fun _ hz => ⟨trivial,hz.1⟩)
    have hc : ContinuousOn (fun z : (I → Variation n) × X => R z.1 z.2) D :=
      hl.clm_apply ((normalized_smooth j).continuous.comp continuous_snd.snd).continuousOn
    exact hc.isOpen_inter_preimage (hs.preimage continuous_snd)
      (isClosed_singleton (x := (0 : Target n))).isOpen_compl
  suffices he : ∀ᶠ p in residual (I → Variation n), ∀ x ∈ s, R p x ≠ 0 from
    he.mono fun _ hp x hx v => hp (x,v) ⟨hx,trivial⟩
  apply residual_avoid hd (variation_dense n) hs ho
  intro x hx
  obtain ⟨U,hU,hu⟩ := move_slope (B := B) i j hx.1
  refine ⟨Prod.fst ⁻¹' U,continuous_fst.tendsto x hU,?_⟩
  intro p hp
  obtain ⟨a,ca,ea,ev⟩ := hu p hp
  have hr : ContDiffOn ℝ 1 (R p) s :=
    ((h.slope_smooth hp i).comp contDiffOn_fst (fun _ hy => hy.1)).clm_apply
      ((normalized_smooth j).comp contDiff_snd).contDiffOn
  refine ⟨a,ca,ea,fun x => -R p x,hr.neg,?_⟩
  intro y hy t ht
  apply eq_neg_of_add_eq_zero_right
  have he : R (a t) y = R p y + t := ev y.1 hy _ (normalized_at j y.2) t
  rw [← he]
  exact not_ne_iff.mp ht

theorem full_rank (h : Initial B) :
    ∀ᶠ p in residual (I → Variation n), ∀ i, ∀ x ∈ ball 0 1, Injective (slope B p i x) := by
  have he := eventually_all.mpr fun i => eventually_all.mpr fun j => normalized_clear h i j
  filter_upwards [he] with p hp i x hx u v huv
  by_contra hn
  have hne : ∃ j, (u-v) j ≠ 0 := by
    by_contra! h'
    exact hn (sub_eq_zero.mp (funext h'))
  obtain ⟨j,hj⟩ := hne
  let w := ((u-v) j)⁻¹ • (u-v)
  have hw : w - 1 ∈ zeroCoord j := by
    change ((u-v) j)⁻¹ * (u-v) j - 1 = 0
    rw [inv_mul_cancel₀ hj,sub_self]
  have hw' : normalized j ⟨w-1,hw⟩ = w := add_sub_cancel _ _
  apply hp i j x hx ⟨w-1,hw⟩
  rw [hw']
  simp only [w,map_smul,map_sub,huv,sub_self,smul_zero]

theorem local_inj_of_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : E →L[ℝ] F} {x : E} (hs : ContDiffAt ℝ 1 f x)
    (hd : HasFDerivAt f L x) (hi : Injective L) :
    ∃ U ∈ 𝓝 x, InjOn f U := by
  obtain ⟨K,hK,ha⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hi
  obtain ⟨c,hc,hc'⟩ := exists_between (inv_pos.mpr hK)
  obtain ⟨U,hU,hu⟩ := (hs.hasStrictFDerivAt' hd one_ne_zero).approximates_deriv_on_nhds
    (Or.inr hc)
  refine ⟨U,hU,injOn_iff_injective.mpr ?_⟩
  have ha' : AntilipschitzWith K L := ha
  have h' := (ha'.domRestrict U).add_lipschitzWith hu.lipschitz_sub hc'
  simpa [domRestrict] using! h'.injective

theorem local_immersion (h : Initial B) :
    ∀ᶠ p in residual (I → Variation n), ∀ i, ∀ x ∈ ball 0 1,
      ∃ U ∈ 𝓝 x, InjOn (fun y => pert B p (i,y)) U := by
  filter_upwards [full_rank h] with p hp i x hx
  exact local_inj_of_deriv ((h.smooth_pert p i).contDiffAt (isOpen_ball.mem_nhds hx))
    (h.deriv p i hx) (hp i x hx)

end Immersion

section Critical

open Filter TopologicalSpace MeasureTheory

variable {P E : Type*} [TopologicalSpace P]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem regular_translation [MeasurableSpace E] [BorelSpace E]
    {s : Set E} {f : E → E} {L : E → E →L[ℝ] E}
    (hd : ∀ x ∈ s, HasFDerivAt f (L x) x) :
    Dense {t | ∀ x ∈ s, f x = t → (L x).det ≠ 0} := by
  let C := {x | x ∈ s ∧ (L x).det = 0}
  let μ := (Module.finBasis ℝ E).addHaar
  have hn : μ (f '' C) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := L)
      (fun x hx => (hd x hx.1).hasFDerivWithinAt) (fun _ hx => hx.2)
  have he : Dense (f '' C)ᶜ := by
    rw [dense_iff_closure_eq,closure_compl,compl_univ_iff]
    exact μ.interior_eq_empty_of_null hn
  apply he.mono
  intro t ht x hx he' hz
  exact ht ⟨x,⟨hx,hz⟩,he'⟩

theorem residual_isolated [MeasurableSpace E] [BorelSpace E]
    {s : Set E} (hs : IsOpen s)
    (R : P → E → E) (L : P → E → E →L[ℝ] E)
    (hr : ContinuousOn (uncurry R) (univ ×ˢ s))
    (hl : ContinuousOn (uncurry L) (univ ×ˢ s))
    (hd : ∀ p, ∀ x ∈ s, HasFDerivAt (R p) (L p x) x)
    {A : Set P} (ha : Dense A)
    (hm : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ p ∈ A, ∃ a : E → P, Continuous a ∧ a 0 = p ∧
      ∀ y ∈ U, ∀ t, R (a t) y = R p y - t) :
    ∀ᶠ p in residual P, ∀ x ∈ s, R p x = 0 → ∃ U ∈ 𝓝 x, InjOn (R p) U := by
  let Q : P → E → Prop := fun p x => R p x ≠ 0 ∨ (L p x).det ≠ 0
  have ho : IsOpen {z : P × E | z.2 ∈ s ∧ Q z.1 z.2} := by
    have ha := hr.isOpen_inter_preimage (isOpen_univ.prod hs)
      (isClosed_singleton (x := (0 : E))).isOpen_compl
    have hb := (ContinuousLinearMap.continuous_det.comp_continuousOn hl).isOpen_inter_preimage
      (isOpen_univ.prod hs) (isClosed_singleton (x := (0 : ℝ))).isOpen_compl
    convert ha.union hb using 1
    ext z
    change (z.2 ∈ s ∧ Q z.1 z.2) ↔
      ((z.1 ∈ univ ∧ z.2 ∈ s) ∧ R z.1 z.2 ≠ 0) ∨
      ((z.1 ∈ univ ∧ z.2 ∈ s) ∧ (L z.1 z.2).det ≠ 0)
    simp only [Q,mem_univ,true_and,and_or_left]
  have he : ∀ᶠ p in residual P, ∀ x ∈ s, Q p x := by
    apply residual_by_motion (V := E) ha hs ho
    intro x hx
    obtain ⟨U,hU,hu⟩ := hm x hx
    refine ⟨s ∩ interior U,inter_mem (hs.mem_nhds hx) (interior_mem_nhds.mpr hU),?_⟩
    intro p hp
    obtain ⟨a,ca,ea,ev⟩ := hu p hp
    refine ⟨a,ca,ea,?_⟩
    apply (regular_translation (hd p)).mono
    intro t ht y hy
    by_cases hz : R (a t) y = 0
    · right
      have hder : HasFDerivAt (R (a t)) (L p y) y := by
        apply ((hasFDerivAt_sub_const_iff t).mpr (hd p y hy.1)).congr_of_eventuallyEq
        filter_upwards [mem_interior_iff_mem_nhds.mp hy.2] with z hz'
        exact ev z hz' t
      rw [(hd (a t) y hy.1).unique hder]
      rw [ev y (interior_subset hy.2) t] at hz
      exact ht y hy.1 (sub_eq_zero.mp hz)
    · exact Or.inl hz
  filter_upwards [he] with p hp x hx hz
  have hu : IsUnit (L p x).toLinearMap.det :=
    isUnit_iff_ne_zero.mpr ((hp x hx).resolve_left (not_not.mpr hz))
  have hi : Injective (L p x) := by
    intro a b hab
    apply (LinearMap.equivOfIsUnitDet hu).injective
    simpa only [LinearMap.equivOfIsUnitDet_apply] using! hab
  have hc : ContinuousOn (L p) s :=
    hl.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨trivial,hy⟩)
  have hd' : ContDiffOn ℝ 1 (R p) s := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hs).mpr
    refine ⟨fun y hy => (hd p y hy).differentiableAt.differentiableWithinAt,?_,
      contDiffOn_zero.mpr (hc.congr fun y hy => (hd p y hy).fderiv)⟩
    simp
  exact local_inj_of_deriv (hd'.contDiffAt (hs.mem_nhds hx)) (hd p x hx) hi

end Critical
section Doubles

open Filter TopologicalSpace

variable {I : Type u} [TopologicalSpace I] [DiscreteTopology I] [Finite I]
variable {n : ℕ} {B : I × Box n → Target n}

theorem isolate_by_label (h : Initial B) (i j : I) :
    ∀ᶠ p in residual (I → Variation n), ∀ x ∈ ball 0 1, ∀ y ∈ ball 0 1,
      (i,x) ≠ (j,y) → pert B p (i,x) = pert B p (j,y) →
      ∃ U ∈ 𝓝 (x,y), ∀ z ∈ U, pert B p (i,z.1) = pert B p (j,z.2) → z = (x,y) := by
  let X := Box n × Box n
  let D := {z : X | (z.1 ∈ ball 0 1 ∧ z.2 ∈ ball 0 1) ∧ (i,z.1) ≠ (j,z.2)}
  have hd : IsOpen D := (isOpen_ball.prod isOpen_ball).inter
    (isOpen_ne_fun (continuous_const.prodMk continuous_fst) (continuous_const.prodMk continuous_snd))
  have hn : Module.finrank ℝ (Target n) = Module.finrank ℝ X := by
    simp only [X,Module.finrank_prod,Box,Module.finrank_pi,Fintype.card_fin,Target,finrank_euclideanSpace_fin,two_mul]
  let e : Target n ≃L[ℝ] X := ContinuousLinearEquiv.ofFinrankEq hn
  let R := fun (p : I → Variation n) (z : X) => e (pert B p (i,z.1) - pert B p (j,z.2))
  let L := fun (p : I → Variation n) (z : X) =>
    e.toContinuousLinearMap.comp
      (((slope B p i z.1).comp (ContinuousLinearMap.fst ℝ (Box n) (Box n))) -
        ((slope B p j z.2).comp (ContinuousLinearMap.snd ℝ (Box n) (Box n))))
  have hr : ContinuousOn (uncurry R) (univ ×ˢ D) :=
    (e.continuous.comp (((h.cont_at_label i).comp
      (continuous_fst.prodMk continuous_snd.fst)).sub
      ((h.cont_at_label j).comp (continuous_fst.prodMk continuous_snd.snd)))).continuousOn
  have hl : ContinuousOn (uncurry L) (univ ×ˢ D) := by
    have h1 : ContinuousOn (fun z : (I → Variation n) × X => slope B z.1 i z.2.1) (univ ×ˢ D) :=
      (h.slope_cont i).comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
        (fun _ hz => ⟨trivial,hz.2.1.1⟩)
    have h2 : ContinuousOn (fun z : (I → Variation n) × X => slope B z.1 j z.2.2) (univ ×ˢ D) :=
      (h.slope_cont j).comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
        (fun _ hz => ⟨trivial,hz.2.1.2⟩)
    exact (continuousOn_const (c := e.toContinuousLinearMap)).clm_comp
      ((h1.clm_comp (continuousOn_const (c := ContinuousLinearMap.fst ℝ (Box n) (Box n)))).sub
        (h2.clm_comp (continuousOn_const (c := ContinuousLinearMap.snd ℝ (Box n) (Box n)))))
  have hder : ∀ p, ∀ z ∈ D, HasFDerivAt (R p) (L p z) z := by
    intro p z hz
    have h1 := (h.deriv p i hz.1.1).comp z hasFDerivAt_fst
    have h2 := (h.deriv p j hz.1.2).comp z hasFDerivAt_snd
    exact e.toContinuousLinearMap.hasFDerivAt.comp z (h1.sub h2)
  have hm : ∀ z ∈ D, ∃ U ∈ 𝓝 z, ∀ p : I → Variation n, (∀ l, (p l).val ∈ trial n) →
      ∃ a : X → I → Variation n,
      Continuous a ∧ a 0 = p ∧ ∀ y ∈ U, ∀ t, R (a t) y = R p y - t := by
    intro z hz
    let f : Bool → I × Box n := fun k => if k then (j,z.2) else (i,z.1)
    have hi : Injective f := by
      rintro (_|_) (_|_) he <;> first | rfl | exact (hz.2 he).elim | exact (hz.2 he.symm).elim
    have hc : ∀ k, f k ∈ core I n := by
      rintro (_|_)
      · exact ⟨trivial,hz.1.1⟩
      · exact ⟨trivial,hz.1.2⟩
    obtain ⟨U,hU,hu⟩ := move_sites f hi hc
    have hn' : ∀ᶠ y in 𝓝 z, (i,y.1) ∈ U false ∧ (j,y.2) ∈ U true :=
      inter_mem ((continuous_const.prodMk continuous_fst).tendsto z (hU false))
        ((continuous_const.prodMk continuous_snd).tendsto z (hU true))
    refine ⟨{y : X | (i,y.1) ∈ U false ∧ (j,y.2) ∈ U true},hn',?_⟩
    intro p hp
    obtain ⟨a,ca,ea,ev⟩ := hu p hp
    let A : X → Bool → Target n := fun t k => if k then e.symm t else 0
    have ca' : Continuous A := by
      apply continuous_pi
      rintro (_|_)
      · exact continuous_const
      · exact e.symm.continuous
    have ea' : A 0 = 0 := by funext k; simp [A]
    refine ⟨a ∘ A,ca.comp ca',by rw [comp_apply,ea',ea],?_⟩
    intro y hy t
    have h0 := ev false (i,y.1) hy.1 (A t)
    have h1 := ev true (j,y.2) hy.2 (A t)
    simp only [R,pert,comp_apply,h0,h1]
    simp [A,← add_assoc,sub_add_eq_sub_sub]
  have he := residual_isolated hd R L hr hl hder (variation_dense n) hm
  have hz : ∀ p z, pert B p (i,z.1) = pert B p (j,z.2) → R p z = 0 :=
    fun p z e' => by simp [R,e']
  filter_upwards [he] with p hp x hx y hy hne hxy
  obtain ⟨U,hU,hu⟩ := hp (x,y) ⟨⟨hx,hy⟩,hne⟩ (hz p _ hxy)
  exact ⟨U,hU,fun z h he' => hu h (mem_of_mem_nhds hU) ((hz p z he').trans (hz p _ hxy).symm)⟩

end Doubles

section DiscreteDoubles

open Filter TopologicalSpace

variable {I : Type u} [TopologicalSpace I] [DiscreteTopology I] [Finite I]
variable {n : ℕ} {B : I × Box n → Target n} {K : Set (Target n)}

theorem finite_doubles {F : I × Box n → Target n}
    (hf : Continuous F) (hr : MapsTo F (rim I n) K)
    (ha : ∀ x ∈ core I n, F x ∉ K)
    (hi : ∀ i, ∀ x ∈ ball 0 1, ∃ U ∈ 𝓝 x, InjOn (fun y => F (i,y)) U)
    (hd : ∀ i j, ∀ x ∈ ball 0 1, ∀ y ∈ ball 0 1,
      (i,x) ≠ (j,y) → F (i,x) = F (j,y) →
      ∃ U ∈ 𝓝 (x,y), ∀ z ∈ U, F (i,z.1) = F (j,z.2) → z = (x,y))
    (L : Set (I × Box n)) (hL : L ⊆ core I n) (hc : IsCompact L) :
    (L ∩ faults (core I n) F).Finite := by
  let T := {z ∈ L ×ˢ cubes I n | F z.1 = F z.2}
  let S := {z ∈ T | z.1 ≠ z.2}
  have hT : IsCompact T := by
    have hD : IsCompact (cubes I n) := isCompact_univ.prod (isCompact_closedBall _ _)
    exact (hc.prod hD).inter_right (isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd))
  suffices hS : S.Finite by
    apply (hS.image Prod.fst).subset
    rintro x ⟨hl,hx,y,hy,hn,he⟩
    exact ⟨(x,y),⟨⟨⟨hl,trivial,ball_subset_closedBall hy.2⟩,he⟩,hn⟩,rfl⟩
  by_contra hinf
  obtain ⟨⟨⟨i,x⟩,⟨j,y⟩⟩,⟨⟨hx,hy⟩,he⟩,hp⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf hT (fun _ hz => hz.1)
  have hxi := hL hx
  have hyi : (j,y) ∈ core I n := by
    have h := hy.2
    rw [← ball_union_sphere] at h
    rcases h with h|h
    · exact ⟨trivial,h⟩
    · exact (ha _ hxi (he.symm ▸ hr (show (j,y) ∈ rim I n from ⟨trivial,h⟩))).elim
  let a := ((i,x),(j,y))
  have hl : ∀ᶠ z in 𝓝 a, z.1.1 = i ∧ z.2.1 = j := by
    have h1 : ∀ᶠ z in 𝓝 a, z.1.1 = i :=
      (continuous_fst.fst.tendsto a) ((isOpen_discrete {i}).mem_nhds rfl)
    have h2 : ∀ᶠ z in 𝓝 a, z.2.1 = j :=
      (continuous_snd.fst.tendsto a) ((isOpen_discrete {j}).mem_nhds rfl)
    exact h1.and h2
  have hu : ∀ᶠ z in 𝓝 a, z ∈ S → z = a := by
    by_cases hne : (i,x) = (j,y)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hne
      obtain ⟨U,hU,hu⟩ := hi i x hxi.2
      have h1 : ∀ᶠ z in 𝓝 a, z.1.2 ∈ U := continuous_fst.snd.tendsto a hU
      have h2 : ∀ᶠ z in 𝓝 a, z.2.2 ∈ U := continuous_snd.snd.tendsto a hU
      filter_upwards [hl,h1,h2] with z hz hz1 hz2 hs
      exfalso
      apply hs.2
      apply Prod.ext (hz.1.trans hz.2.symm)
      apply hu hz1 hz2
      change F (i,z.1.2) = F (i,z.2.2)
      rw [← hz.1,show (z.1.1,z.2.2) = z.2 from Prod.ext (hz.1.trans hz.2.symm) rfl]
      exact hs.1.2
    · obtain ⟨U,hU,hu⟩ := hd i j x hxi.2 y hyi.2 hne he
      have ht : ∀ᶠ z in 𝓝 a, (z.1.2,z.2.2) ∈ U :=
        (continuous_fst.snd.prodMk continuous_snd.snd).tendsto a hU
      filter_upwards [hl,ht] with z hz hz' hs
      have he' : F (i,z.1.2) = F (j,z.2.2) := by
        rw [← hz.1,← hz.2]
        exact hs.1.2
      have eq := Prod.mk.inj (hu _ hz' he')
      exact Prod.ext (Prod.ext hz.1 eq.1) (Prod.ext hz.2 eq.2)
  exact (accPt_iff_frequently.mp hp) (hu.mono fun _ hz h => h.1 (hz h.2))

end DiscreteDoubles

section GeneralPosition

open Filter TopologicalSpace

variable {I : Type u} [TopologicalSpace I] [DiscreteTopology I] [Finite I]
variable {n : ℕ} {B g : I × Box n → Target n} {K : Set (Target n)}

theorem residual_finite (h : Initial B) (ht : thin n K)
    (hb : ∀ p, Continuous (pert B p) ∧ EqOn (pert B p) g (rim I n))
    (hm : MapsTo g (rim I n) K) :
    ∀ᶠ p in residual (I → Variation n), ∀ L ⊆ core I n, IsCompact L →
      (L ∩ faults (core I n) (pert B p)).Finite := by
  have hd := eventually_all.mpr fun i => eventually_all.mpr fun j => isolate_by_label h i j
  filter_upwards [hd,local_immersion h,avoids_thin h ht] with p hp hi ha
  exact finite_doubles (hb p).1
    (fun x hx => by rw [(hb p).2 hx]; exact hm hx) ha hi hp

end GeneralPosition

section Coincidences

open Filter TopologicalSpace

variable {I : Type u} [TopologicalSpace I] [DiscreteTopology I] [Finite I]
variable {n : ℕ} {B : I × Box n → Target n}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem avoid_match (h : Initial B) (hlt : Module.finrank ℝ X < 2*n)
    (i j : I) (f g : X → Box n) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ∀ᶠ p in residual (I → Variation n), ∀ x, f x ∈ ball 0 1 → g x ∈ ball 0 1 →
      (i,f x) ≠ (j,g x) → pert B p (i,f x) ≠ pert B p (j,g x) := by
  have hd : Module.finrank ℝ X < Module.finrank ℝ (Target n) := by
    simpa only [Target,finrank_euclideanSpace_fin] using hlt
  let W : X → (Fin 2 → Target n) → Target n := fun _ w => w 0 - w 1
  let A : Target n → Fin 2 → Target n := fun v => ![v,0]
  have hf' : ∀ l : Fin 2, ContDiffOn ℝ 1 (![f,g] l) univ := by
    intro l
    fin_cases l
    · exact hf.contDiffOn
    · exact hg.contDiffOn
  have hw : ContDiffOn ℝ 1 (uncurry W) (univ ×ˢ univ) := by
    have hc : ∀ l : Fin 2, ContDiff ℝ 1
        (fun z : X × (Fin 2 → Target n) => z.2 l) :=
      fun l => (contDiff_apply ℝ _ l).comp contDiff_snd
    exact ((hc 0).sub (hc 1)).contDiffOn
  have ha : Continuous A := by
    apply continuous_pi
    intro l
    fin_cases l
    · exact continuous_id
    · exact continuous_const
  have ha0 : A 0 = 0 := by funext l; fin_cases l <;> rfl
  have he : ∀ x ∈ univ, ∀ w t, W x (w + A t) = W x w + t := by
    intro x _ w t
    change w 0 + t - (w 1 + 0) = w 0 - w 1 + t
    abel
  have hh := avoid_configs h hd isOpen_univ ![i,j] ![f,g] hf' W hw A ha ha0 he
  filter_upwards [hh] with p hp x hx hy hne heq
  refine hp x trivial ?_ ?_ (sub_eq_zero.mpr heq)
  · intro l
    fin_cases l
    · exact hx
    · exact hy
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact (hne hab).elim | exact (hne hab.symm).elim

theorem avoid_two_matches (h : Initial B) (hlt : Module.finrank ℝ X < 2*n)
    (i j k l : I) (f g : X → Box n) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ∀ᶠ p in residual (I → Variation n), ∀ x, f x ∈ ball 0 1 → g x ∈ ball 0 1 →
      ∀ y ∈ ball 0 1, ∀ z ∈ ball 0 1,
        (i,f x) ≠ (k,y) → (j,g x) ≠ (l,z) →
        pert B p (i,f x) = pert B p (k,y) → pert B p (j,g x) = pert B p (l,z) →
        pert B p (i,f x) = pert B p (j,g x) := by
  let D := X × Box n × Box n
  let V := Target n × Target n
  have hd : Module.finrank ℝ D < Module.finrank ℝ V := by
    simp only [D,V,Module.finrank_prod,Box,Module.finrank_pi,Fintype.card_fin,Target,finrank_euclideanSpace_fin]
    omega
  let sites : Fin 4 → D → Box n := ![fun d => f d.1,fun d => g d.1,fun d => d.2.1,fun d => d.2.2]
  let W : D → (Fin 4 → Target n) → V := fun _ w => (w 0 - w 2,w 1 - w 3)
  let A : V → Fin 4 → Target n := fun v => ![v.1,v.2,0,0]
  have hf' : ∀ r, ContDiffOn ℝ 1 (sites r) univ := by
    intro r
    fin_cases r
    · exact (hf.comp contDiff_fst).contDiffOn
    · exact (hg.comp contDiff_fst).contDiffOn
    · exact contDiffOn_snd.fst
    · exact contDiffOn_snd.snd
  have hw : ContDiffOn ℝ 1 (uncurry W) (univ ×ˢ univ) := by
    have hc : ∀ r : Fin 4, ContDiff ℝ 1
        (fun z : D × (Fin 4 → Target n) => z.2 r) :=
      fun r => (contDiff_apply ℝ _ r).comp contDiff_snd
    exact (((hc 0).sub (hc 2)).prodMk ((hc 1).sub (hc 3))).contDiffOn
  have ha : Continuous A := by
    apply continuous_pi
    intro r
    fin_cases r
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
    · exact continuous_const
  have ha0 : A 0 = 0 := by funext r; fin_cases r <;> rfl
  have he : ∀ x ∈ univ, ∀ w t, W x (w + A t) = W x w + t := by
    intro x _ w t
    change (w 0 + t.1 - (w 2 + 0),w 1 + t.2 - (w 3 + 0)) =
      (w 0 - w 2 + t.1,w 1 - w 3 + t.2)
    congr 1 <;> abel
  have hh := avoid_configs h hd isOpen_univ ![i,j,k,l] sites hf' W hw A ha ha0 he
  filter_upwards [hh] with p hp x hx hx' y hy z hz h02 h13 e02 e13
  by_contra hn
  have h01 : (i,f x) ≠ (j,g x) := fun heq => hn (congrArg (pert B p) heq)
  have h03 : (i,f x) ≠ (l,z) := fun heq => hn ((congrArg (pert B p) heq).trans e13.symm)
  have h12 : (j,g x) ≠ (k,y) := fun heq => hn (e02.trans (congrArg (pert B p) heq.symm))
  have h23 : (k,y) ≠ (l,z) := fun heq =>
    hn (e02.trans ((congrArg (pert B p) heq).trans e13.symm))
  refine hp (x,y,z) trivial ?_ ?_ (Prod.ext (sub_eq_zero.mpr e02) (sub_eq_zero.mpr e13))
  · intro r
    fin_cases r
    · exact hx
    · exact hx'
    · exact hy
    · exact hz
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact (h01 hab).elim
      | exact (h02 hab).elim
      | exact (h03 hab).elim
      | exact (h12 hab).elim
      | exact (h13 hab).elim
      | exact (h23 hab).elim
      | exact (h01 hab.symm).elim
      | exact (h02 hab.symm).elim
      | exact (h03 hab.symm).elim
      | exact (h12 hab.symm).elim
      | exact (h13 hab.symm).elim
      | exact (h23 hab.symm).elim

theorem avoid_root_pair (h : Initial B) (hlt : Module.finrank ℝ X < 2*n)
    (i j : I) (f g : X → Box n) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ∀ᶠ p in residual (I → Variation n), ∀ x,
      (i,f x) ∈ faults (core I n) (pert B p) → (j,g x) ∈ faults (core I n) (pert B p) →
      (i,f x) = (j,g x) := by
  have ha := eventually_all.mpr fun k => eventually_all.mpr fun l =>
    avoid_two_matches h hlt i j k l f g hf hg
  filter_upwards [ha,avoid_match h hlt i j f g hf hg] with p hp hp' x hx hy
  obtain ⟨hc,⟨k,y⟩,hy',hne,he⟩ := hx
  obtain ⟨hc',⟨l,z⟩,hz',hne',he'⟩ := hy
  exact by_contra fun hn => hp' x hc.2 hc'.2 hn
    (hp k l x hc.2 hc'.2 y hy'.2 z hz'.2 hne hne' he he')

end Coincidences

section Radii

open Filter TopologicalSpace

def towards {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c v : E) (s : ℝ) : E := (1-s) • c + s • v

theorem smooth_towards {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X} {c v : X → E} {t : X → ℝ}
    (hc : ContDiffOn ℝ 1 c s) (hv : ContDiffOn ℝ 1 v s) (ht : ContDiffOn ℝ 1 t s) :
    ContDiffOn ℝ 1 (fun x => towards (c x) (v x) (t x)) s :=
  ((contDiffOn_const.sub ht).smul hc).add (ht.smul hv)

private theorem compat_three {Y T : Type*} {x y z : Y} (hyx : y ≠ x) (hyz : y ≠ z)
    (u v : T) : ∀ j k : Fin 3, ![y,x,z] j = ![y,x,z] k → ![u,v,v] j = ![u,v,v] k := by
  intro j k
  fin_cases j <;> fin_cases k <;> simp [hyx,hyz,Ne.symm hyx,Ne.symm hyz]

private theorem compat_four {Y T : Type*} {x y z w : Y} (hyx : y ≠ x) (hyz : y ≠ z)
    (hyw : y ≠ w) (hxw : x ≠ w) (hzw : z ≠ w) (u v r : T) :
    ∀ j k : Fin 4, ![y,x,z,w] j = ![y,x,z,w] k → ![u,v,v,r] j = ![u,v,v,r] k := by
  intro j k
  fin_cases j <;> fin_cases k <;>
    simp [hyx,hyz,hyw,hxw,hzw,Ne.symm hyx,Ne.symm hyz,Ne.symm hyw,Ne.symm hxw,Ne.symm hzw]

private theorem compat_six {Y T : Type*} {x y z a b c : Y} (hyx : y ≠ x) (hyz : y ≠ z)
    (hba : b ≠ a) (hbc : b ≠ c)
    (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c)
    (u v r s : T) :
    ∀ j k : Fin 6, ![y,x,z,b,a,c] j = ![y,x,z,b,a,c] k →
      ![u,v,v,r,s,s] j = ![u,v,v,r,s,s] k := by
  intro j k
  fin_cases j <;> fin_cases k <;>
    simp [hyx,hyz,hba,hbc,hya,hyb,hyc,hxa,hxb,hxc,hza,hzb,hzc,
      Ne.symm hyx,Ne.symm hyz,Ne.symm hba,Ne.symm hbc,Ne.symm hya,Ne.symm hyb,Ne.symm hyc,
      Ne.symm hxa,Ne.symm hxb,Ne.symm hxc,Ne.symm hza,Ne.symm hzb,Ne.symm hzc]

variable {I : Type u} [TopologicalSpace I] [DiscreteTopology I] [Finite I]
variable {n : ℕ} {B : I × Box n → Target n}

theorem radius_chart (h : Initial B) (hn : 3 ≤ n) (i j : I) (a : Box n) (c : Target n)
    {m : ℕ} (hm : m < n) {s : Set (Box m)} {g : Box m → Target n}
    (hs : IsOpen s) (hg : ContDiffOn ℝ 1 g s) :
    ∀ᶠ p in residual (I → Variation n),
      ∀ x ∈ ball 0 1, ∀ y ∈ ball 0 1, ∀ t r : ℝ, ∀ d ∈ s,
        towards x a t ∈ ball 0 1 →
        (j,y) ≠ (i,x) → (j,y) ≠ (i,towards x a t) →
        pert B p (j,y) = pert B p (i,x) →
        pert B p (i,towards x a t) ≠ towards c (g d) r := by
  let X := (Box n × Box n × ℝ × ℝ) × Box m
  let S : Set X := univ ×ˢ s
  let V := Target n × Target n
  have hd : Module.finrank ℝ X < Module.finrank ℝ V := by
    simp only [X,V,Module.finrank_prod,Box,Module.finrank_pi,Fintype.card_fin,Target,
      finrank_euclideanSpace_fin,Module.finrank_self]
    omega
  let labels : Fin 3 → I := ![j,i,i]
  let f : Fin 3 → X → Box n := ![fun q => q.1.2.1,fun q => q.1.1,
    fun q => towards q.1.1 a q.1.2.2.1]
  let W : X → (Fin 3 → Target n) → V :=
    fun q w => (w 0 - w 1,w 2 - towards c (g q.2) q.1.2.2.2)
  let A : V → Fin 3 → Target n := fun t => ![t.1+t.2,t.2,t.2]
  have hf : ∀ l, ContDiffOn ℝ 1 (f l) S := by
    intro l
    fin_cases l
    · exact contDiffOn_fst.snd.fst
    · exact contDiffOn_fst.fst
    · exact smooth_towards contDiffOn_fst.fst contDiffOn_const contDiffOn_fst.snd.snd.fst
  have hw : ContDiffOn ℝ 1 (uncurry W) (S ×ˢ univ) := by
    have hc : ∀ l : Fin 3, ContDiffOn ℝ 1
        (fun z : X × (Fin 3 → Target n) => z.2 l) (S ×ˢ univ) :=
      fun l => ((contDiff_apply ℝ _ l).comp contDiff_snd).contDiffOn
    have hg' : ContDiffOn ℝ 1 (fun z : X × (Fin 3 → Target n) => g z.1.2) (S ×ˢ univ) :=
      hg.comp contDiffOn_fst.snd (fun _ hz => hz.1.2)
    exact ((hc 0).sub (hc 1)).prodMk ((hc 2).sub
      (smooth_towards contDiffOn_const hg' contDiffOn_fst.fst.snd.snd.snd))
  have ha : Continuous A := by
    apply continuous_pi
    intro l
    fin_cases l
    · exact continuous_fst.add continuous_snd
    · exact continuous_snd
    · exact continuous_snd
  have ha0 : A 0 = 0 := by funext l; fin_cases l <;> simp [A]
  have he : ∀ x ∈ S, ∀ w t, W x (w + A t) = W x w + t := by
    intro x _ w t
    let u := towards c (g x.2) x.1.2.2.2
    change (w 0 + (t.1+t.2) - (w 1 + t.2),w 2 + t.2 - u) =
      (w 0 - w 1 + t.1,w 2 - u + t.2)
    congr 1 <;> abel
  have hh := avoid_grouped h hd (isOpen_univ.prod hs) labels f hf W hw A ha ha0 he
  filter_upwards [hh] with p hp x hx y hy t r d hd' hz hyx hyz heq he'
  let q : X := ((x,y,t,r),d)
  have heq' : (fun l => (labels l,f l q)) = ![(j,y),(i,x),(i,towards x a t)] := by
    funext l
    fin_cases l <;> rfl
  refine hp q ⟨trivial,hd'⟩ ?_ ?_ (Prod.ext (sub_eq_zero.mpr heq) (sub_eq_zero.mpr he'))
  · intro l
    fin_cases l
    · exact hy
    · exact hx
    · exact hz
  · intro l k hl v
    have hh' : (labels l,f l q) = (labels k,f k q) := hl
    have he1 := (congrFun heq' l).symm.trans (hh'.trans (congrFun heq' k))
    exact compat_three hyx hyz (v.1+v.2) v.2 l k he1

theorem radius_site (h : Initial B) (hn : 3 ≤ n) (i j k : I) (a : Box n) (c : Target n) :
    ∀ᶠ p in residual (I → Variation n),
      ∀ x ∈ ball 0 1, ∀ y ∈ ball 0 1, ∀ t r : ℝ, ∀ d ∈ ball 0 1,
        towards x a t ∈ ball 0 1 →
        (j,y) ≠ (i,x) → (j,y) ≠ (i,towards x a t) →
        (j,y) ≠ (k,d) → (i,x) ≠ (k,d) → (i,towards x a t) ≠ (k,d) →
        pert B p (j,y) = pert B p (i,x) →
        pert B p (i,towards x a t) ≠ towards c (pert B p (k,d)) r := by
  let X := (Box n × Box n × ℝ × ℝ) × Box n
  let V := Target n × Target n
  have hd : Module.finrank ℝ X < Module.finrank ℝ V := by
    simp only [X,V,Module.finrank_prod,Box,Module.finrank_pi,Fintype.card_fin,Target,
      finrank_euclideanSpace_fin,Module.finrank_self]
    omega
  let labels : Fin 4 → I := ![j,i,i,k]
  let f : Fin 4 → X → Box n := ![fun q => q.1.2.1,fun q => q.1.1,
    fun q => towards q.1.1 a q.1.2.2.1,fun q => q.2]
  let W : X → (Fin 4 → Target n) → V :=
    fun q w => (w 0 - w 1,w 2 - towards c (w 3) q.1.2.2.2)
  let A : V → Fin 4 → Target n := fun t => ![t.1+t.2,t.2,t.2,0]
  have hf : ∀ l, ContDiffOn ℝ 1 (f l) univ := by
    intro l
    fin_cases l
    · exact contDiffOn_fst.snd.fst
    · exact contDiffOn_fst.fst
    · exact smooth_towards contDiffOn_fst.fst contDiffOn_const contDiffOn_fst.snd.snd.fst
    · exact contDiffOn_snd
  have hw : ContDiffOn ℝ 1 (uncurry W) (univ ×ˢ univ) := by
    have hc : ∀ l : Fin 4, ContDiffOn ℝ 1
        (fun z : X × (Fin 4 → Target n) => z.2 l) (univ ×ˢ univ) :=
      fun l => ((contDiff_apply ℝ _ l).comp contDiff_snd).contDiffOn
    exact ((hc 0).sub (hc 1)).prodMk ((hc 2).sub
      (smooth_towards contDiffOn_const (hc 3) contDiffOn_fst.fst.snd.snd.snd))
  have ha : Continuous A := by
    apply continuous_pi
    intro l
    fin_cases l
    · exact continuous_fst.add continuous_snd
    · exact continuous_snd
    · exact continuous_snd
    · exact continuous_const
  have ha0 : A 0 = 0 := by funext l; fin_cases l <;> simp [A]
  have he : ∀ x ∈ univ, ∀ w t, W x (w + A t) = W x w + t := by
    intro x _ w t
    change (w 0 + (t.1+t.2) - (w 1 + t.2),w 2 + t.2 - towards c (w 3 + 0) x.1.2.2.2) =
      (w 0 - w 1 + t.1,w 2 - towards c (w 3) x.1.2.2.2 + t.2)
    rw [add_zero]
    congr 1 <;> abel
  have hh := avoid_grouped h hd isOpen_univ labels f hf W hw A ha ha0 he
  filter_upwards [hh] with p hp x hx y hy t r d hd' hz hyx hyz hyw hxw hzw heq he'
  let q : X := ((x,y,t,r),d)
  have heq' : (fun l => (labels l,f l q)) = ![(j,y),(i,x),(i,towards x a t),(k,d)] := by
    funext l
    fin_cases l <;> rfl
  refine hp q trivial ?_ ?_ (Prod.ext (sub_eq_zero.mpr heq) (sub_eq_zero.mpr he'))
  · intro l
    fin_cases l
    · exact hy
    · exact hx
    · exact hz
    · exact hd'
  · intro l m hl v
    have hh' : (labels l,f l q) = (labels m,f m q) := hl
    have he1 := (congrFun heq' l).symm.trans (hh'.trans (congrFun heq' m))
    exact compat_four hyx hyz hyw hxw hzw (v.1+v.2) v.2 0 l m he1

theorem radius_pair (h : Initial B) (hn : 3 ≤ n) (i j k l : I)
    (a b : Box n) (c d : Target n) :
    ∀ᶠ p in residual (I → Variation n),
      ∀ x ∈ ball 0 1, ∀ y ∈ ball 0 1, ∀ t r : ℝ,
      ∀ X ∈ ball 0 1, ∀ Y ∈ ball 0 1, ∀ T R : ℝ,
        towards x a t ∈ ball 0 1 → towards X b T ∈ ball 0 1 →
        (j,y) ≠ (i,x) → (j,y) ≠ (i,towards x a t) →
        (l,Y) ≠ (k,X) → (l,Y) ≠ (k,towards X b T) →
        (j,y) ≠ (k,X) → (j,y) ≠ (l,Y) → (j,y) ≠ (k,towards X b T) →
        (i,x) ≠ (k,X) → (i,x) ≠ (l,Y) → (i,x) ≠ (k,towards X b T) →
        (i,towards x a t) ≠ (k,X) → (i,towards x a t) ≠ (l,Y) →
        (i,towards x a t) ≠ (k,towards X b T) →
        pert B p (j,y) = pert B p (i,x) → pert B p (l,Y) = pert B p (k,X) →
        pert B p (i,towards x a t) ≠ towards c (towards d (pert B p (k,towards X b T)) R) r := by
  let D := (Box n × Box n × ℝ × ℝ) × (Box n × Box n × ℝ × ℝ)
  let V := (Target n × Target n) × Target n
  have hd : Module.finrank ℝ D < Module.finrank ℝ V := by
    simp only [D,V,Module.finrank_prod,Box,Module.finrank_pi,Fintype.card_fin,Target,
      finrank_euclideanSpace_fin,Module.finrank_self]
    omega
  let labels : Fin 6 → I := ![j,i,i,l,k,k]
  let f : Fin 6 → D → Box n := ![fun q => q.1.2.1,fun q => q.1.1,
    fun q => towards q.1.1 a q.1.2.2.1,fun q => q.2.2.1,fun q => q.2.1,
    fun q => towards q.2.1 b q.2.2.2.1]
  let W : D → (Fin 6 → Target n) → V := fun q w =>
    ((w 0 - w 1,w 2 - towards c (towards d (w 5) q.2.2.2.2) q.1.2.2.2),w 3 - w 4)
  let A : V → Fin 6 → Target n := fun t => ![t.1.1+t.1.2,t.1.2,t.1.2,t.2,0,0]
  have hf : ∀ m, ContDiffOn ℝ 1 (f m) univ := by
    intro m
    fin_cases m
    · exact contDiffOn_fst.snd.fst
    · exact contDiffOn_fst.fst
    · exact smooth_towards contDiffOn_fst.fst contDiffOn_const contDiffOn_fst.snd.snd.fst
    · exact contDiffOn_snd.snd.fst
    · exact contDiffOn_snd.fst
    · exact smooth_towards contDiffOn_snd.fst contDiffOn_const contDiffOn_snd.snd.snd.fst
  have hw : ContDiffOn ℝ 1 (uncurry W) (univ ×ˢ univ) := by
    have hc : ∀ m : Fin 6, ContDiffOn ℝ 1
        (fun z : D × (Fin 6 → Target n) => z.2 m) (univ ×ˢ univ) :=
      fun m => ((contDiff_apply ℝ _ m).comp contDiff_snd).contDiffOn
    exact (((hc 0).sub (hc 1)).prodMk ((hc 2).sub
      (smooth_towards contDiffOn_const
        (smooth_towards contDiffOn_const (hc 5) contDiffOn_fst.snd.snd.snd.snd)
        contDiffOn_fst.fst.snd.snd.snd))).prodMk ((hc 3).sub (hc 4))
  have ha : Continuous A := by
    apply continuous_pi
    intro m
    fin_cases m
    · exact continuous_fst.fst.add continuous_fst.snd
    · exact continuous_fst.snd
    · exact continuous_fst.snd
    · exact continuous_snd
    · exact continuous_const
    · exact continuous_const
  have ha0 : A 0 = 0 := by funext m; fin_cases m <;> simp [A]
  have he : ∀ x ∈ univ, ∀ w t, W x (w + A t) = W x w + t := by
    intro x _ w t
    change ((w 0 + (t.1.1+t.1.2) - (w 1 + t.1.2),
      w 2 + t.1.2 - towards c (towards d (w 5 + 0) x.2.2.2.2) x.1.2.2.2),
      w 3 + t.2 - (w 4 + 0)) =
      ((w 0 - w 1 + t.1.1,w 2 - towards c (towards d (w 5) x.2.2.2.2) x.1.2.2.2 + t.1.2),
      w 3 - w 4 + t.2)
    rw [add_zero,add_zero]
    exact Prod.ext (Prod.ext (by abel_nf) (by abel_nf)) (by abel_nf)
  have hh := avoid_grouped h hd isOpen_univ labels f hf W hw A ha ha0 he
  filter_upwards [hh] with p hp x hx y hy t r X hX Y hY T R hz hZ hyx hyz hYX hYZ
    hyX hyY hyZ hxX hxY hxZ hzX hzY hzZ heq heq' he'
  let q : D := ((x,y,t,r),(X,Y,T,R))
  have e : (fun m => (labels m,f m q)) =
      ![(j,y),(i,x),(i,towards x a t),(l,Y),(k,X),(k,towards X b T)] := by
    funext m
    fin_cases m <;> rfl
  refine hp q trivial ?_ ?_ (Prod.ext (Prod.ext (sub_eq_zero.mpr heq) (sub_eq_zero.mpr he'))
    (sub_eq_zero.mpr heq'))
  · intro m
    fin_cases m
    · exact hy
    · exact hx
    · exact hz
    · exact hY
    · exact hX
    · exact hZ
  · intro m o hl v
    have hh' : (labels m,f m q) = (labels o,f o q) := hl
    have e1 := (congrFun e m).symm.trans (hh'.trans (congrFun e o))
    exact compat_six hyx hyz hYX hYZ hyX hyY hyZ hxX hxY hxZ hzX hzY hzZ
      (v.1.1+v.1.2) v.1.2 v.2 0 m o e1

end Radii

section Routing

variable {I : Type u} {n : ℕ}

def spoke (x a : I × Box n) : Set (I × Box n) :=
  {x.1} ×ˢ segment ℝ x.2 a.2

def fan (F : I × Box n → Target n) (x a : I × Box n) : Set (Target n) :=
  ⋃ z ∈ spoke x a, segment ℝ (F a) (F z)

def ties (g : I × Box n → Target n) : Set ((I × Box n) × I × Box n) :=
  {p | p.1 ∈ rim I n ∧ p.2 ∈ rim I n ∧ g p.1 = g p.2}

structure Routed (K : Set (Target n)) (F : I × Box n → Target n)
    (T : Set (I × Box n)) (a : I × Box n → I × Box n) : Prop where
  roots : T ⊆ faults (core I n) F
  rest : (faults (core I n) F \ T).Finite
  ends : ∀ x ∈ T, a x ∈ rim I n ∧ (a x).1 = x.1
  short : ∀ ε : ℝ, 0 < ε → {x | x ∈ T ∧ ε ≤ dist x.2 (a x).2}.Finite
  split : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ spoke x (a x), z ∈ spoke y (a y) → a x = a y
  clear : ∀ x ∈ T, ∀ z ∈ fan F x (a x), z ∈ K → z = F (a x)
  meet : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ fan F x (a x), z ∈ fan F y (a y) →
    F (a x) = F (a y)
  preim : ∀ x ∈ T, ∀ z ∈ core I n, F z ∈ fan F x (a x) →
    ∃ y ∈ T, z ∈ spoke y (a y)

private theorem segment_touch {x y z : Box n} (hx : x ∈ ball 0 1)
    (hy : y ∈ sphere 0 1) (hz : z ∈ segment ℝ x y) (hn : z ∉ ball 0 1) : z = y := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hz
  rw [mem_ball, dist_zero_right] at hx hn
  rw [mem_sphere, dist_zero_right] at hy
  rcases hs.eq_or_lt with he|hp
  · subst s
    rw [zero_add] at hst
    simp [hst]
  have hh := norm_add_le (s • x) (t • y)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht, hy] at hh
  linarith [mul_lt_mul_of_pos_left hx hp]

private theorem segment_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

private def marks (T : Set (I × Box n)) (i : I) :=
  {x : I × Box n | x ∈ T ∧ x.1 = i}

private theorem domain_stars {K : Set (Target n)} {F : I × Box n → Target n}
    {T : Set (I × Box n)} {a : I × Box n → I × Box n}
    (hr : Routed K F T a) (i : I) :
    Stars (ball (0 : Box n) 1)ᶜ (fun x : marks T i => (a x).2)
      (fun x => segment ℝ x.val.2 (a x).2) := by
  have hx (x : marks T i) : x.val.2 ∈ ball 0 1 := (hr.roots x.2.1).1.2
  have ha (x : marks T i) : (a x).2 ∈ sphere 0 1 := (hr.ends _ x.2.1).1.2
  refine ⟨isOpen_ball.isClosed_compl, ?_, fun _ => right_mem_segment ℝ _ _,
    fun _ => segment_compact _ _, fun _ => (convex_segment _ _).starConvex
      (right_mem_segment ℝ _ _), ?_, ?_, ?_⟩
  · intro x hm
    exact (mem_ball.mp hm).ne (mem_sphere.mp (ha x))
  · exact fun x _ hz h => segment_touch (hx x) (ha x) hz h
  · intro x y z hx' hy'
    have he := hr.split _ x.2.1 _ y.2.1 (i,z) ⟨x.2.2.symm,hx'⟩ ⟨y.2.2.symm,hy'⟩
    exact congrArg Prod.snd he
  · intro ε he
    apply Set.Finite.of_finite_image (f := fun x : marks T i => x.val) _
      Subtype.val_injective.injOn
    apply (hr.short ε he).subset
    rintro _ ⟨x,⟨z,hz,hd⟩,rfl⟩
    exact ⟨x.2.1, hd.trans (mem_closedBall.mp (segment_subset_closedBall_right _ _ hz))⟩

private def clean (T : Set (I × Box n)) (a : I × Box n → I × Box n) : Set (I × Box n) :=
  {z | z ∈ core I n ∧ ∀ x ∈ T, z ∉ spoke x (a x)}

private structure DomainMap (T : Set (I × Box n)) (a R : I × Box n → I × Box n)
    [TopologicalSpace I] : Prop where
  cont : Continuous R
  onto : Surjective R
  fixed : ∀ x ∉ core I n, R x = x
  center : ∀ x ∈ T, ∀ z ∈ spoke x (a x), R z = a x
  remaining : ∀ z ∈ clean T a, R z ∈ core I n
  inj : InjOn R (clean T a)

private theorem domain_map [TopologicalSpace I] [DiscreteTopology I]
    {K : Set (Target n)} {F : I × Box n → Target n}
    {T : Set (I × Box n)} {a : I × Box n → I × Box n}
    (hr : Routed K F T a) (hD : Shrinkable.{u,0} (Box n)) :
    ∃ R, DomainMap T a R := by
  choose P hp using fun i => hD (domain_stars hr i)
  let R := fun z : I × Box n => (z.1, P z.1 z.2)
  have hclean : ∀ z ∈ clean T a, ∀ x : marks T z.1, z.2 ∉ segment ℝ x.val.2 (a x).2 :=
    fun z hz x hm => hz.2 _ x.2.1 ⟨x.2.2.symm,hm⟩
  have hgood : ∀ z ∈ clean T a, z.2 ∈ ((ball 0 1)ᶜ ∪
      ⋃ x : marks T z.1, segment ℝ x.val.2 (a x).2)ᶜ := by
    intro z hz
    rintro (hn|hm)
    · exact hn hz.1.2
    · obtain ⟨x,hx⟩ := mem_iUnion.mp hm
      exact hclean z hz x hx
  refine ⟨R, continuous_prod_of_discrete_left.mpr (fun i =>
    continuous_const.prodMk (hp i).cont), ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i,y⟩
    obtain ⟨x,rfl⟩ := (hp i).onto y
    exact ⟨(i,x),rfl⟩
  · rintro ⟨i,z⟩ hz
    exact Prod.ext rfl ((hp i).fixed (show z ∈ (ball 0 1)ᶜ from fun h => hz ⟨trivial,h⟩))
  · intro x hx z hz
    refine Prod.ext (hz.1.trans (hr.ends x hx).2.symm) ?_
    exact (hp z.1).center ⟨x,hx,(show z.1 = x.1 from hz.1).symm⟩ z.2 hz.2
  · intro z hz
    have h := (hp z.1).outside z.2 (fun hn => hn hz.1.2) (hclean z hz)
    exact ⟨trivial,not_not.mp h⟩
  · rintro ⟨i,x⟩ hx ⟨j,y⟩ hy he
    have he' : i = j := congrArg Prod.fst he
    subst j
    exact Prod.ext rfl ((hp i).inj (hgood _ hx) (hgood _ hy) (congrArg Prod.snd he))

section Resolve
private theorem spoke_self (x a : I × Box n) : x ∈ spoke x a :=
  ⟨rfl,left_mem_segment ℝ _ _⟩

private theorem spoke_subset {x a : I × Box n} (hx : x ∈ core I n) (ha : a ∈ rim I n) :
    spoke x a ⊆ cubes I n := by
  intro z hz
  exact ⟨trivial, (convex_closedBall _ _).segment_subset (ball_subset_closedBall hx.2)
    (sphere_subset_closedBall ha.2) hz.2⟩

private theorem fan_compact [TopologicalSpace I] {x a : I × Box n} {F : I × Box n → Target n}
    (hf : ContinuousOn F (cubes I n)) (hx : x ∈ core I n) (ha : a ∈ rim I n) :
    IsCompact (fan F x a) := by
  let L : Target n × ℝ → Target n := fun p => (1 - p.2) • F a + p.2 • p.1
  have hl : Continuous L := by unfold L; fun_prop
  have he : fan F x a = L '' ((F '' spoke x a) ×ˢ Icc (0:ℝ) 1) := by
    ext y
    constructor
    · intro h
      obtain ⟨z,hz,hy⟩ := mem_iUnion₂.mp h
      rw [segment_eq_image] at hy
      obtain ⟨t,ht,he⟩ := hy
      exact ⟨(F z,t),⟨⟨z,hz,rfl⟩,ht⟩,he⟩
    · rintro ⟨⟨v,t⟩,⟨⟨z,hz,rfl⟩,ht⟩,rfl⟩
      refine mem_iUnion₂.mpr ⟨z,hz,?_⟩
      rw [segment_eq_image]
      exact ⟨t,ht,rfl⟩
  have hc : IsCompact (spoke x a) := isCompact_singleton.prod (segment_compact _ _)
  rw [he]
  exact ((hc.image_of_continuousOn (hf.mono (spoke_subset hx ha))).prod isCompact_Icc).image hl

private theorem fan_star (F : I × Box n → Target n) (x a : I × Box n) :
    StarConvex ℝ (F a) (fan F x a) := by
  intro z hz s t hs ht he
  obtain ⟨w,hw,hz'⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨w,hw,(convex_segment _ _).starConvex
    (left_mem_segment ℝ _ _) hz' hs ht he⟩

variable [TopologicalSpace I] [DiscreteTopology I] [Finite I]
variable {K : Set (Target n)} {g F : I × Box n → Target n}
variable {T : Set (I × Box n)} {a : I × Box n → I × Box n}

private theorem fan_small (hf : ContinuousOn F (cubes I n)) (hr : Routed K F T a)
    (ε : ℝ) (he : 0 < ε) :
    {x : T | ∃ z ∈ fan F x (a x), ε ≤ dist z (F (a x))}.Finite := by
  have hu : ∀ i : I, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ closedBall (0 : Box n) 1,
      ∀ z ∈ closedBall (0 : Box n) 1, dist y z < δ → dist (F (i,y)) (F (i,z)) < ε := by
    intro i
    have hh : ContinuousOn (fun z => F (i,z)) (closedBall (0 : Box n) 1) :=
      (continuousOn_prod_of_discrete_left.mp hf i).mono (fun _ h => ⟨trivial,h⟩)
    exact Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous hh) ε he
  choose δ hd hu using hu
  apply Set.Finite.of_finite_image (f := fun x : T => x.val) _ Subtype.val_injective.injOn
  apply (Set.finite_iUnion fun i => hr.short (δ i) (hd i)).subset
  rintro _ ⟨x,⟨z,hz,hdz⟩,rfl⟩
  refine mem_iUnion.mpr ⟨x.val.1,x.2,le_of_not_gt ?_⟩
  intro hlt
  obtain ⟨w,hw,hwz⟩ := mem_iUnion₂.mp hz
  have ha := hr.ends x x.2
  have hm := spoke_subset (hr.roots x.2).1 ha.1 hw
  have hdist := (mem_closedBall.mp (segment_subset_closedBall_right _ _ hw.2)).trans_lt hlt
  have hh := hu x.val.1 w.2 hm.2 (a x).2 (sphere_subset_closedBall ha.1.2) hdist
  have hw1 : w.1 = x.val.1 := hw.1
  rw [← hw1, Prod.mk.eta, hw1, ← ha.2, Prod.mk.eta, dist_comm] at hh
  exact (hdz.trans (mem_closedBall.mp (segment_subset_closedBall_left _ _ hwz))).not_gt hh

private theorem target_stars (hk : IsCompact K) (hm : MapsTo g (rim I n) K)
    (hf : ContinuousOn F (cubes I n)) (he : EqOn F g (rim I n)) (hr : Routed K F T a) :
    Stars K (fun x : T => F (a x)) (fun x => fan F x (a x)) := by
  refine ⟨hk.isClosed, ?_, ?_, ?_, fun _ => fan_star _ _ _,
    fun i => hr.clear _ i.2, fun i j => hr.meet _ i.2 _ j.2, fan_small hf hr⟩
  · intro i
    rw [he (hr.ends i i.2).1]
    exact hm (hr.ends i i.2).1
  · intro i
    exact mem_iUnion₂.mpr ⟨i.val,spoke_self _ _,left_mem_segment ℝ _ _⟩
  · intro i
    exact fan_compact hf (hr.roots i.2).1 (hr.ends i i.2).1

omit [TopologicalSpace I] [DiscreteTopology I] [Finite I] in
private theorem rim_not_core {x : I × Box n} (hx : x ∈ rim I n) : x ∉ core I n :=
  fun hm => (mem_ball.mp hm.2).ne (mem_sphere.mp hx.2)

omit [TopologicalSpace I] [DiscreteTopology I] [Finite I] in
private theorem core_cube {x : I × Box n} (hx : x ∈ core I n) : x ∈ cubes I n :=
  ⟨trivial,ball_subset_closedBall hx.2⟩

omit [TopologicalSpace I] [DiscreteTopology I] [Finite I] in
private theorem rim_cube {x : I × Box n} (hx : x ∈ rim I n) : x ∈ cubes I n :=
  ⟨trivial,sphere_subset_closedBall hx.2⟩

omit [TopologicalSpace I] [DiscreteTopology I] [Finite I] in
private theorem on_clean {Q : Target n → Target n}
    (hQ : Collapse K (fun x : T => F (a x)) (fun x => fan F x (a x)) Q)
    (hmiss : ∀ x ∈ core I n, F x ∉ K) (hr : Routed K F T a)
    {x : I × Box n} (hx : x ∈ clean T a) :
    F x ∈ (K ∪ ⋃ i : T, fan F i (a i))ᶜ ∧ Q (F x) ∉ K := by
  have ho : ∀ i : T, F x ∉ fan F i (a i) := by
    intro i hi
    obtain ⟨y,hy,hz⟩ := hr.preim _ i.2 _ hx.1 hi
    exact hx.2 _ hy hz
  refine ⟨?_,hQ.outside _ (hmiss _ hx.1) ho⟩
  rintro (hm|hm)
  · exact hmiss _ hx.1 hm
  obtain ⟨i,hi⟩ := mem_iUnion.mp hm
  exact ho _ hi

omit [DiscreteTopology I] [Finite I] in
private theorem classify {R : I × Box n → I × Box n} {Q : Target n → Target n}
    (hR : DomainMap T a R)
    (hQ : Collapse K (fun x : T => F (a x)) (fun x => fan F x (a x)) Q)
    (hm : MapsTo g (rim I n) K) (he : EqOn F g (rim I n)) (hr : Routed K F T a)
    {x : I × Box n} (hx : x ∈ cubes I n) :
    x ∈ clean T a ∨ R x ∈ rim I n ∧ Q (F x) = g (R x) := by
  by_cases h : x ∈ core I n
  · by_cases h' : ∃ i ∈ T, x ∈ spoke i (a i)
    · obtain ⟨i,hi,hx'⟩ := h'
      right
      rw [hR.center i hi x hx']
      exact ⟨(hr.ends i hi).1,(hQ.center ⟨i,hi⟩ _
        (mem_iUnion₂.mpr ⟨x,hx',right_mem_segment ℝ _ _⟩)).trans (he (hr.ends i hi).1)⟩
    · exact Or.inl ⟨h,fun i hi hx' => h' ⟨i,hi,hx'⟩⟩
  · have hb : x ∈ rim I n := by
      refine ⟨trivial,?_⟩
      rw [← closedBall_sdiff_ball]
      exact ⟨hx.2,fun h' => h ⟨trivial,h'⟩⟩
    right
    rw [hR.fixed x h, he hb]
    exact ⟨hb,hQ.fixed (hm hb)⟩

theorem route_quotient (hk : IsCompact K) (hm : MapsTo g (rim I n) K)
    (hf : ContinuousOn F (cubes I n)) (he : EqOn F g (rim I n))
    (hmiss : ∀ x ∈ core I n, F x ∉ K)
    {T : Set (I × Box n)} {a : I × Box n → I × Box n} (hr : Routed K F T a)
    (hD : Shrinkable.{u, 0} (Box n)) (hE : Shrinkable.{u, 0} (Target n)) :
    ∃ G, Layer K g G := by
  obtain ⟨R,hR⟩ := domain_map hr hD
  obtain ⟨Q,hQ⟩ := hE (target_stars hk hm hf he hr)
  have hclass := fun {x} (hx : x ∈ cubes I n) => classify hR hQ hm he hr hx
  have heq : R '' cubes I n = cubes I n := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      rcases hclass hz with h|h
      · exact core_cube (hR.remaining _ h)
      · exact rim_cube h.1
    · intro x hx
      obtain ⟨z,rfl⟩ := hR.onto x
      refine ⟨z,?_,rfl⟩
      by_cases hz : z ∈ core I n
      · exact core_cube hz
      rwa [hR.fixed _ hz] at hx
  have hl : ∀ x ∈ core I n, ∃ z ∈ clean T a, R z = x := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := (show x ∈ R '' cubes I n by rw [heq]; exact core_cube hx)
    exact ⟨z,(hclass hz).resolve_right (fun h => rim_not_core h.1 hx),rfl⟩
  have hc : IsCompact (cubes I n) := isCompact_univ.prod (isCompact_closedBall _ _)
  have hfib : ∀ x ∈ cubes I n, ∀ y ∈ cubes I n, R x = R y → Q (F x) = Q (F y) := by
    intro x hx y hy hxy
    rcases hclass hx with xh|xh <;> rcases hclass hy with yh|yh
    · rw [hR.inj xh yh hxy]
    · exact (rim_not_core yh.1 (hxy ▸ hR.remaining x xh)).elim
    · exact (rim_not_core xh.1 (hxy.symm ▸ hR.remaining y yh)).elim
    · rw [xh.2,yh.2,hxy]
  obtain ⟨G,hG,hgf⟩ := compact_descent g hc hR.cont.continuousOn
    (hQ.cont.comp_continuousOn hf) hfib
  rw [heq] at hG
  refine ⟨G,hG,?_,?_,?_⟩
  · intro x hx
    have he' := hgf _ (rim_cube hx)
    rw [hR.fixed _ (rim_not_core hx),comp_apply,he hx] at he'
    exact he'.trans (hQ.fixed (hm hx))
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := hl _ hx
    rw [hgf _ (core_cube hz.1)]
    exact (on_clean hQ hmiss hr hz).2
  · apply (hr.rest.image R).subset
    rintro x ⟨hx,y,hy,hne,he'⟩
    obtain ⟨z,hz,rfl⟩ := hl _ hx
    obtain ⟨w,hw,rfl⟩ := hl _ hy
    rw [hgf _ (core_cube hz.1),hgf _ (core_cube hw.1)] at he'
    have he'' := hQ.inj (on_clean hQ hmiss hr hz).1 (on_clean hQ hmiss hr hw).1 he'
    exact ⟨z,⟨⟨hz.1,w,hw.1,fun h => hne (congrArg R h),he''⟩,
      fun h => hz.2 z h (spoke_self _ _)⟩,rfl⟩
end Resolve

structure Regular (K : Set (Target n)) (F : I × Box n → Target n)
    (H : Set (I × Box n)) [TopologicalSpace I] : Prop where
  avoids : ∀ x ∈ core I n, F x ∉ K
  finiteOn : ∀ L ⊆ core I n, IsCompact L → (L ∩ faults (core I n) F).Finite
  mate : ∀ x ∈ core I n, ∀ y ∈ core I n, ∀ z ∈ core I n,
    x ≠ y → x ≠ z → F x = F y → F x = F z → y = z
  separate : ∀ x ∈ faults (core I n) F, ∀ a ∈ H, a.1 = x.1 →
    ∀ y ∈ faults (core I n) F, ∀ b ∈ H, b.1 = y.1 → x ≠ y →
    ∀ z ∈ spoke x a, z ∈ spoke y b → z = a ∧ z = b
  clear : ∀ x ∈ faults (core I n) F, ∀ a ∈ H, a.1 = x.1 →
    ∀ z ∈ fan F x a, z ∈ K → z = F a
  meet : ∀ x ∈ faults (core I n) F, ∀ a ∈ H, a.1 = x.1 →
    ∀ y ∈ faults (core I n) F, ∀ b ∈ H, b.1 = y.1 → F x ≠ F y →
    ∀ z ∈ fan F x a, z ∈ fan F y b → z = F a ∧ z = F b
  preim : ∀ x ∈ faults (core I n) F, ∀ a ∈ H, a.1 = x.1 →
    ∀ z ∈ core I n, F z ∈ fan F x a → z ∈ spoke x a ∨ F z = F x

variable [TopologicalSpace I] [DiscreteTopology I] [Finite I]
variable {K : Set (Target n)} {g F : I × Box n → Target n}

open Filter TopologicalSpace

private theorem intersect_affine {x y a b z : Box n} (ha : z ∈ segment ℝ x a)
    (hb : z ∈ segment ℝ y b) (hne : z ≠ b) :
    ∃ s t : ℝ, y = x + s • (a-x) + t • (b-x) := by
  obtain ⟨u,v,_,_,huv,ha⟩ := ha
  obtain ⟨w,r,_,_,hwr,hb⟩ := hb
  have hw : w ≠ 0 := by
    intro hw
    subst w
    rw [zero_add] at hwr
    exact hne (by simpa [hwr] using hb.symm)
  refine ⟨v/w,(-r)/w,?_⟩
  apply smul_right_injective (Box n) hw
  simp only [smul_add,smul_smul,mul_div_cancel₀ _ hw]
  have he : w • y = u • x + v • a - r • b :=
    eq_sub_of_add_eq (hb.trans ha.symm)
  rw [he,show u = 1-v from eq_sub_of_add_eq huv,show w = 1-r from eq_sub_of_add_eq hwr]
  module

theorem residual_separate {B : I × Box n → Target n} (h : Initial B) (hn : 3 ≤ n)
    {H : Set (I × Box n)} (hc : H.Countable) (hs : H ⊆ rim I n) :
    ∀ᶠ p in residual (I → Variation n),
      ∀ x ∈ faults (core I n) (pert B p), ∀ a ∈ H, a.1 = x.1 →
      ∀ y ∈ faults (core I n) (pert B p), ∀ b ∈ H, b.1 = y.1 → x ≠ y →
      ∀ z ∈ spoke x a, z ∈ spoke y b → z = a ∧ z = b := by
  let D := Box n × ℝ × ℝ
  let g := fun (a b : I × Box n) (d : D) =>
    d.1 + d.2.1 • (a.2-d.1) + d.2.2 • (b.2-d.1)
  have hg : ∀ a b, ContDiff ℝ 1 (g a b) := by
    intro a b
    unfold g
    fun_prop
  have hlt : Module.finrank ℝ D < 2*n := by
    simp only [D,Box,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,Module.finrank_self]
    omega
  have hh : ∀ᶠ p in residual (I → Variation n), ∀ a ∈ H, ∀ b ∈ H, ∀ d : D,
      (a.1,d.1) ∈ faults (core I n) (pert B p) →
      (b.1,g a b d) ∈ faults (core I n) (pert B p) → (a.1,d.1) = (b.1,g a b d) :=
    (eventually_countable_ball hc).mpr fun a _ => (eventually_countable_ball hc).mpr fun b _ =>
      avoid_root_pair h hlt a.1 b.1 Prod.fst (g a b) contDiff_fst (hg a b)
  filter_upwards [hh] with p hp x hx a ha hax y hy b hb hby hne z hz hz'
  have hza : z.1 = a.1 := (show z.1 = x.1 from hz.1).trans hax.symm
  have hzb : z.1 = b.1 := (show z.1 = y.1 from hz'.1).trans hby.symm
  have hout : z.2 ∉ ball 0 1 := by
    intro hzc
    have hnb : z.2 ≠ b.2 := (mem_ball.mp hzc).ne ∘
      (fun e => (congrArg (fun t => dist t 0) e).trans (mem_sphere.mp (hs hb).2))
    obtain ⟨s,t,he⟩ := intersect_affine hz.2 hz'.2 hnb
    have he' : y = (b.1,g a b (x.2,s,t)) := Prod.ext hby.symm he
    have hx' : x = (a.1,x.2) := Prod.ext hax.symm rfl
    exact hne (hx'.trans ((hp a ha b hb (x.2,s,t) (hx' ▸ hx) (he' ▸ hy)).trans he'.symm))
  exact ⟨Prod.ext hza (segment_touch hx.1.2 (hs ha).2 hz.2 hout),
    Prod.ext hzb (segment_touch hy.1.2 (hs hb).2 hz'.2 hout)⟩

def SplitSpokes (F : I × Box n → Target n) (H : Set (I × Box n)) : Prop :=
  ∀ x ∈ faults (core I n) F, ∀ a ∈ H, a.1 = x.1 →
    ∀ y ∈ faults (core I n) F, ∀ b ∈ H, b.1 = y.1 → x ≠ y →
    ∀ z ∈ spoke x a, z ∈ spoke y b → z = a ∧ z = b

def strictFan (F : I × Box n → Target n) (x a : I × Box n) : Set (Target n) :=
  ⋃ z ∈ spoke x a ∩ core I n, openSegment ℝ (F a) (F z)

structure SafeFans (K : Set (Target n)) (F : I × Box n → Target n)
    (H : Set (I × Box n)) : Prop where
  off : ∀ x ∈ faults (core I n) F, ∀ a ∈ H, a.1 = x.1 →
    ∀ u ∈ strictFan F x a, u ∉ K
  hit : ∀ x ∈ faults (core I n) F, ∀ a ∈ H, a.1 = x.1 →
    ∀ z ∈ core I n, F z ∈ strictFan F x a → F z = F x
  apart : ∀ x ∈ faults (core I n) F, ∀ a ∈ H, a.1 = x.1 →
    ∀ y ∈ faults (core I n) F, ∀ b ∈ H, b.1 = y.1 → F x ≠ F y →
    Disjoint (strictFan F x a) (strictFan F y b)

section FanChecks

variable {H : Set (I × Box n)} {x y a b : I × Box n}

omit [TopologicalSpace I] [DiscreteTopology I] [Finite I] in
theorem spoke_fault (hs : H ⊆ rim I n) (hp : SplitSpokes F H)
    (hx : x ∈ faults (core I n) F) (ha : a ∈ H) (hl : a.1 = x.1)
    (hy : y ∈ faults (core I n) F) (hz : y ∈ spoke x a) : y = x := by
  by_contra hn
  have hl' : a.1 = y.1 := hl.trans (show y.1 = x.1 from hz.1).symm
  have he := (hp x hx a ha hl y hy a ha hl' (Ne.symm hn) y hz (spoke_self _ _)).1
  exact rim_not_core (hs ha) (he ▸ hy.1)

omit [TopologicalSpace I] [DiscreteTopology I] [Finite I] in
private theorem fan_classify (hx : x ∈ faults (core I n) F)
    (ha : a ∈ rim I n) (hl : a.1 = x.1) {u : Target n} (hu : u ∈ fan F x a) :
    u = F a ∨ (∃ z ∈ spoke x a ∩ core I n, u = F z) ∨ u ∈ strictFan F x a := by
  obtain ⟨z,hz,hu⟩ := mem_iUnion₂.mp hu
  by_cases hc : z ∈ core I n
  · rw [← insert_endpoints_openSegment] at hu
    rcases hu with he|(he|he)
    · exact Or.inl he
    · exact Or.inr (Or.inl ⟨z,⟨hz,hc⟩,he⟩)
    · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨z,⟨hz,hc⟩,he⟩))
  have he : z = a := Prod.ext ((show z.1 = x.1 from hz.1).trans hl.symm)
    (segment_touch hx.1.2 ha.2 hz.2 (fun h => hc ⟨trivial,h⟩))
  rw [he,segment_same] at hu
  exact Or.inl hu

omit [TopologicalSpace I] [DiscreteTopology I] [Finite I] in
private theorem fan_no_end (hs : H ⊆ rim I n) (hp : SplitSpokes F H)
    (hpre : ∀ y ∈ faults (core I n) F, ∀ b ∈ H, b.1 = y.1 →
      ∀ z ∈ core I n, F z ∈ fan F y b → z ∈ spoke y b ∨ F z = F y)
    (hx : x ∈ faults (core I n) F) (ha : a ∈ H) (hl : a.1 = x.1)
    (hy : y ∈ faults (core I n) F) (hb : b ∈ H) (hr : b.1 = y.1)
    (hne : F x ≠ F y) {z : I × Box n} (hz : z ∈ spoke x a ∩ core I n)
    (hu : F z ∈ fan F y b) : False := by
  rcases hpre y hy b hb hr z hz.2 hu with h|h
  · have hn : x ≠ y := fun e => hne (congrArg F e)
    have he := (hp x hx a ha hl y hy b hb hr hn z hz.1 h).1
    exact rim_not_core (hs ha) (he ▸ hz.2)
  · have hf : z ∈ faults (core I n) F := by
      by_cases he : z = y
      · exact he.symm ▸ hy
      exact ⟨hz.2,y,hy.1,he,h⟩
    exact hne ((congrArg F (spoke_fault hs hp hx ha hl hf hz.1)).symm.trans h)

omit [DiscreteTopology I] [Finite I] in
theorem regular_of_safe (hs : H ⊆ rim I n) (hm : MapsTo F (rim I n) K)
    (ha : ∀ x ∈ core I n, F x ∉ K)
    (hf : ∀ L ⊆ core I n, IsCompact L → (L ∩ faults (core I n) F).Finite)
    (ht : ∀ x ∈ core I n, ∀ y ∈ core I n, ∀ z ∈ core I n,
      x ≠ y → x ≠ z → F x = F y → F x = F z → y = z)
    (hp : SplitSpokes F H) (hu : SafeFans K F H) : Regular K F H := by
  have hclear : ∀ x ∈ faults (core I n) F, ∀ a ∈ H, a.1 = x.1 →
      ∀ z ∈ fan F x a, z ∈ K → z = F a := by
    intro x hx a hb hl z hz hk
    rcases fan_classify hx (hs hb) hl hz with he|⟨y,hy,rfl⟩|he
    · exact he
    · exact (ha _ hy.2 hk).elim
    · exact (hu.off x hx a hb hl z he hk).elim
  have hpre : ∀ x ∈ faults (core I n) F, ∀ a ∈ H, a.1 = x.1 →
      ∀ z ∈ core I n, F z ∈ fan F x a → z ∈ spoke x a ∨ F z = F x := by
    intro x hx a hb hl z hz hk
    rcases fan_classify hx (hs hb) hl hk with he|⟨y,hy,he⟩|he
    · exact (ha z hz (he.symm ▸ hm (hs hb))).elim
    · by_cases hn : z = y
      · exact Or.inl (hn.symm ▸ hy.1)
      have hfy : y ∈ faults (core I n) F := ⟨hy.2,z,hz,Ne.symm hn,he.symm⟩
      exact Or.inr (he.trans (congrArg F (spoke_fault hs hp hx hb hl hfy hy.1)))
    · exact Or.inr (hu.hit x hx a hb hl z hz he)
  refine ⟨ha,hf,ht,hp,hclear,?_,hpre⟩
  intro x hx a hb hl y hy b hc hr hn u hux huy
  by_cases hk : u ∈ K
  · exact ⟨hclear x hx a hb hl u hux hk,hclear y hy b hc hr u huy hk⟩
  exfalso
  rcases fan_classify hx (hs hb) hl hux with he|⟨z,hz,rfl⟩|he
  · exact hk (he.symm ▸ hm (hs hb))
  · exact fan_no_end hs hp hpre hx hb hl hy hc hr hn hz huy
  rcases fan_classify hy (hs hc) hr huy with he'|⟨z,hz,rfl⟩|he'
  · exact hk (he'.symm ▸ hm (hs hc))
  · exact fan_no_end hs hp hpre hy hc hr hx hb hl (Ne.symm hn) hz hux
  · exact Set.disjoint_left.mp (hu.apart x hx a hb hl y hy b hc hr hn) he he'

end FanChecks

section Branches

variable {H : Set (I × Box n)} {x y a b : I × Box n}

def axisPoint (x a : I × Box n) (t : ℝ) : I × Box n :=
  (x.1,towards x.2 a.2 t)

structure Branch (F : I × Box n → Target n) (x a y : I × Box n) (t : ℝ) : Prop where
  root : x ∈ faults (core I n) F
  mate : y ∈ faults (core I n) F
  ne : y ≠ x
  eq : F y = F x
  label : a.1 = x.1
  along : axisPoint x a t ∈ spoke x a
  inside : axisPoint x a t ∈ core I n
  apart : y ≠ axisPoint x a t

omit [TopologicalSpace I] [DiscreteTopology I] [Finite I] in
private theorem strict_witness (hs : H ⊆ rim I n) (hp : SplitSpokes F H)
    (hx : x ∈ faults (core I n) F) (ha : a ∈ H) (hl : a.1 = x.1)
    {u : Target n} (hu : u ∈ strictFan F x a) :
    ∃ y t r, Branch F x a y t ∧ F (axisPoint x a t) = towards (F a) u r ∧
      (∃ s, u = towards (F a) (F (axisPoint x a t)) s) ∧
      (F (axisPoint x a t) ≠ F a → u ≠ F (axisPoint x a t)) := by
  obtain ⟨z,⟨hz,hc⟩,hu⟩ := mem_iUnion₂.mp hu
  have hseg := hz.2
  rw [segment_eq_image] at hseg
  obtain ⟨t,_,ht⟩ := hseg
  have ez : z = axisPoint x a t := Prod.ext hz.1 ht.symm
  subst z
  rw [openSegment_eq_image] at hu
  obtain ⟨s,hs',he⟩ := hu
  obtain ⟨y,hy,hne,heq⟩ := hx.2
  have hy' : y ∈ faults (core I n) F := ⟨hy,x,hx.1,Ne.symm hne,heq.symm⟩
  have hny : y ≠ axisPoint x a t := by
    intro e
    exact hne (spoke_fault hs hp hx ha hl hy' (e.symm ▸ hz)).symm
  refine ⟨y,t,s⁻¹,⟨hx,hy',Ne.symm hne,heq.symm,hl,hz,hc,hny⟩,?_,⟨s,he.symm⟩,?_⟩
  · rw [← he]
    unfold towards
    rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hs'.1.ne',one_smul]
    rw [mul_sub,mul_one,inv_mul_cancel₀ hs'.1.ne']
    module
  · intro hne' h
    have he' := he.trans h
    have hzero : (1-s) • (F a - F (axisPoint x a t)) = 0 := by
      calc
        _ = (1-s) • F a + s • F (axisPoint x a t) - F (axisPoint x a t) := by module
        _ = 0 := sub_eq_zero.mpr he'
    exact hne' (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left
      (sub_ne_zero.mpr hs'.2.ne'))).symm

omit [TopologicalSpace I] [DiscreteTopology I] [Finite I] in
private theorem branch_other {v : I × Box n} {t : ℝ}
    (hs : H ⊆ rim I n) (hp : SplitSpokes F H)
    (ha : a ∈ H) (hb : Branch F x a y t)
    (hv : v ∈ faults (core I n) F) (hne : F x ≠ F v) :
    axisPoint x a t ≠ v := by
  intro he
  have hv' := spoke_fault hs hp hb.root ha hb.label hv (he ▸ hb.along)
  exact hne (congrArg F hv'.symm)

end Branches

section FinishRadii

variable {B : I × Box n → Target n} {H : Set (I × Box n)}

private theorem chart_safe (h : Initial B)
    (hb : ∀ p, Continuous (pert B p) ∧ EqOn (pert B p) g (rim I n))
    (hn : 3 ≤ n) (hc : H.Countable) (hs : H ⊆ rim I n)
    {m : ℕ} (hm : m < n) {s : Set (Box m)} {f : Box m → Target n}
    (ho : IsOpen s) (hf : ContDiffOn ℝ 1 f s) :
    ∀ᶠ p in residual (I → Variation n), SplitSpokes (pert B p) H →
      ∀ x ∈ faults (core I n) (pert B p), ∀ a ∈ H, a.1 = x.1 →
        ∀ u ∈ strictFan (pert B p) x a, u ∉ f '' s := by
  have he := (eventually_countable_ball hc).mpr fun a _ =>
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      radius_chart h hn i j a.2 (g a) hm ho hf
  filter_upwards [he] with p hp hsp x hx a ha hl u hu
  obtain ⟨y,t,r,br,heq,_,_⟩ := strict_witness hs hsp hx ha hl hu
  rintro ⟨d,hd,rfl⟩
  rw [(hb p).2 (hs ha)] at heq
  exact hp a ha x.1 y.1 x.2 hx.1.2 y.2 br.mate.1.2 t r d hd br.inside.2
    br.ne br.apart br.eq heq

private theorem site_safe (h : Initial B)
    (hb : ∀ p, Continuous (pert B p) ∧ EqOn (pert B p) g (rim I n))
    (hn : 3 ≤ n) (hm : MapsTo g (rim I n) K) (hc : H.Countable) (hs : H ⊆ rim I n) :
    ∀ᶠ p in residual (I → Variation n),
      (∀ x ∈ core I n, pert B p x ∉ K) → SplitSpokes (pert B p) H →
      ∀ x ∈ faults (core I n) (pert B p), ∀ a ∈ H, a.1 = x.1 →
        ∀ z ∈ core I n, pert B p z ∈ strictFan (pert B p) x a → pert B p z = pert B p x := by
  have he := (eventually_countable_ball hc).mpr fun a _ =>
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
      radius_site h hn i j k a.2 (g a)
  filter_upwards [he] with p hp hmiss hsp x hx a ha hl z hz hu
  obtain ⟨y,t,r,br,heq,_,hne⟩ := strict_witness hs hsp hx ha hl hu
  have hm' : pert B p a ∈ K := by rw [(hb p).2 (hs ha)]; exact hm (hs ha)
  have hzc : pert B p (axisPoint x a t) ≠ pert B p a :=
    fun e => hmiss _ br.inside (e.symm ▸ hm')
  have hnz : axisPoint x a t ≠ z := fun e => hne hzc (congrArg (pert B p) e.symm)
  by_contra hf
  have hny : y ≠ z := fun e => hf ((congrArg (pert B p) e.symm).trans br.eq)
  have hnx : x ≠ z := fun e => hf (congrArg (pert B p) e.symm)
  rw [(hb p).2 (hs ha)] at heq
  exact hp a ha x.1 y.1 z.1 x.2 hx.1.2 y.2 br.mate.1.2 t r z.2 hz.2 br.inside.2
    br.ne br.apart hny hnx hnz br.eq heq

private theorem pair_safe (h : Initial B)
    (hb : ∀ p, Continuous (pert B p) ∧ EqOn (pert B p) g (rim I n))
    (hn : 3 ≤ n) (hc : H.Countable) (hs : H ⊆ rim I n) :
    ∀ᶠ p in residual (I → Variation n), SplitSpokes (pert B p) H →
      ∀ x ∈ faults (core I n) (pert B p), ∀ a ∈ H, a.1 = x.1 →
      ∀ y ∈ faults (core I n) (pert B p), ∀ b ∈ H, b.1 = y.1 →
        pert B p x ≠ pert B p y → Disjoint (strictFan (pert B p) x a) (strictFan (pert B p) y b) := by
  have he := (eventually_countable_ball hc).mpr fun a _ =>
    (eventually_countable_ball hc).mpr fun b _ =>
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        eventually_all.mpr fun k => eventually_all.mpr fun l =>
          radius_pair h hn i j k l a.2 b.2 (g a) (g b)
  filter_upwards [he] with p hp hsp x hx a ha hl X hX b hb' hL hne
  rw [Set.disjoint_left]
  intro u hu hu'
  obtain ⟨y,t,r,br,heq,_,_⟩ := strict_witness hs hsp hx ha hl hu
  obtain ⟨Y,T,_,br',_,⟨R,hR⟩,_⟩ := strict_witness hs hsp hX hb' hL hu'
  have hyX : pert B p y ≠ pert B p X := fun e => hne (br.eq.symm.trans e)
  have hxY : pert B p x ≠ pert B p Y := fun e => hne (e.trans br'.eq)
  have hyY : pert B p y ≠ pert B p Y := fun e => hyX (e.trans br'.eq)
  have aux : ∀ {q w}, pert B p q ≠ pert B p w → q ≠ w :=
    fun {_ _} h' e => h' (congrArg (pert B p) e)
  have hzZ : axisPoint x a t ≠ axisPoint X b T := by
    intro e
    have he' := (hsp x hx a ha hl X hX b hb' hL (aux hne) _ br.along
      (e.symm ▸ br'.along)).1
    exact rim_not_core (hs ha) (he' ▸ br.inside)
  rw [hR,(hb p).2 (hs ha),(hb p).2 (hs hb')] at heq
  exact hp a ha b hb' x.1 y.1 X.1 Y.1
    x.2 hx.1.2 y.2 br.mate.1.2 t r X.2 hX.1.2 Y.2 br'.mate.1.2 T R
    br.inside.2 br'.inside.2 br.ne br.apart br'.ne br'.apart
    (aux hyX) (aux hyY) (Ne.symm (branch_other hs hsp hb' br' br.mate (Ne.symm hyX)))
    (aux hne) (aux hxY) (Ne.symm (branch_other hs hsp hb' br' hx (Ne.symm hne)))
    (branch_other hs hsp ha br hX hne) (branch_other hs hsp ha br br'.mate hxY)
    hzZ br.eq br'.eq heq

end FinishRadii

theorem residual_strict {B : I × Box n → Target n} (h : Initial B)
    (hb : ∀ p, Continuous (pert B p) ∧ EqOn (pert B p) g (rim I n))
    (hn : 3 ≤ n) (ht : thin n K) (hm : MapsTo g (rim I n) K)
    {H : Set (I × Box n)} (hc : H.Countable) (hs : H ⊆ rim I n) :
    ∀ᶠ p in residual (I → Variation n),
      (∀ x ∈ core I n, pert B p x ∉ K) → SplitSpokes (pert B p) H →
      SafeFans K (pert B p) H := by

  obtain ⟨L,hL,hK,hf⟩ := ht
  have hd : ∀ᶠ p in residual (I → Variation n), ∀ A ∈ L, SplitSpokes (pert B p) H →
      ∀ x ∈ faults (core I n) (pert B p), ∀ a ∈ H, a.1 = x.1 →
        ∀ u ∈ strictFan (pert B p) x a, u ∉ A := by
    apply (eventually_countable_ball hL).mpr
    intro A hA
    obtain ⟨m,hm',s,f,ho,hsm,rfl⟩ := hf A hA
    exact chart_safe h hb hn hc hs hm' ho hsm
  filter_upwards [hd,site_safe h hb hn hm hc hs,pair_safe h hb hn hc hs] with p hp hq hr ha hsp
  refine ⟨?_,hq ha hsp,hr hsp⟩
  intro x hx a he hl u hu hk
  obtain ⟨A,hA,hU⟩ := mem_sUnion.mp (hK hk)
  exact hp A hA hsp x hx a he hl u hu hU

theorem generic_top (hn : 3 ≤ n) (_hk : IsCompact K) (ht : thin n K)
    (hg : ContinuousOn g (rim I n)) (hm : MapsTo g (rim I n) K)
    {H : Set (I × Box n)} (hc : H.Countable) (hs : H ⊆ rim I n) :
    ∃ F, ContinuousOn F (cubes I n) ∧ EqOn F g (rim I n) ∧ Regular K F H := by
  obtain ⟨B,h,hb⟩ := initial_exists hg
  have : BaireSpace (I → Variation n) := variation_baire n
  have : Nonempty (I → Variation n) := ⟨fun _ => ⟨0,subset_closure (zero_trial n)⟩⟩
  have hr : ∀ᶠ p in residual (I → Variation n), Regular K (pert B p) H := by
    filter_upwards [avoids_thin h ht,residual_finite h ht hb hm,no_triple h (by omega),
      residual_separate h hn hc hs,residual_strict h hb hn ht hm hc hs] with p ha hf hm' hp hu
    exact regular_of_safe hs (fun x hx => by rw [(hb p).2 hx]; exact hm hx)
      ha hf hm' hp (hu ha hp)
  obtain ⟨p,hp⟩ := (dense_of_mem_residual hr).nonempty
  exact ⟨pert B p,(hb p).1.continuousOn,(hb p).2,hp⟩

private def nearEnd (a : I × Box n) (r : ℝ) : Set (I × Box n) :=
  {x | x.1 = a.1 ∧ dist x.2 a.2 < r}

omit [Finite I] in
private theorem nearEnd_open (a : I × Box n) (r : ℝ) : IsOpen (nearEnd a r) :=
  ((isOpen_discrete ({a.1} : Set I)).preimage continuous_fst).inter
    (isOpen_ball.preimage continuous_snd)

private def feasible (F : I × Box n → Target n) (H : Set (I × Box n))
    (v b : Target n) (r : ℝ) : Prop :=
  ∀ x ∈ core I n, F x = v → ∃ z ∈ H, x ∈ nearEnd z r ∧ F z = b

private def costs (F : I × Box n → Target n) (H : Set (I × Box n)) (v : Target n) : Set ℝ :=
  {r | ∃ b, feasible F H v b r}

private theorem missing_finite
    (hm : MapsTo g (rim I n) K)
    {A : Set ((I × Box n) × I × Box n)} (ha : A ⊆ ties g)
    (hd : ties g ⊆ closure A)
    (hf : ContinuousOn F (cubes I n)) (he : EqOn F g (rim I n))
    (hr : Regular K F (Prod.fst '' A ∪ Prod.snd '' A))
    (r : ℝ) (hpos : 0 < r) :
    {x | x ∈ faults (core I n) F ∧
      r ∉ costs F (Prod.fst '' A ∪ Prod.snd '' A) (F x)}.Finite := by
  let O := ⋃ p ∈ A, nearEnd p.1 r ×ˢ nearEnd p.2 r
  have ho : IsOpen O := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    (nearEnd_open _ _).prod (nearEnd_open _ _)
  have hsub : ties g ⊆ O := by
    intro p hp
    have hn := ((nearEnd_open p.1 r).prod (nearEnd_open p.2 r)).mem_nhds
      (show p ∈ nearEnd p.1 r ×ˢ nearEnd p.2 r from
        ⟨⟨rfl,by simpa using hpos⟩,⟨rfl,by simpa using hpos⟩⟩)
    obtain ⟨q,⟨hq,hq'⟩,hqa⟩ := mem_closure_iff_nhds.mp (hd hp) _ hn
    exact mem_iUnion₂.mpr ⟨q,hqa,⟨hq.1.symm, (dist_comm _ _).trans_lt hq.2⟩,
      ⟨hq'.1.symm, (dist_comm _ _).trans_lt hq'.2⟩⟩
  let D := cubes I n ×ˢ cubes I n
  let L := {p ∈ D | F p.1 = F p.2} \ O
  have hc : IsCompact (cubes I n) := isCompact_univ.prod (isCompact_closedBall _ _)
  have hD : IsCompact D := hc.prod hc
  have hl : IsCompact L := by
    apply IsCompact.diff _ ho
    have h₁ : ContinuousOn (fun p => F p.1) D := hf.comp continuous_fst.continuousOn
      (fun _ h => h.1)
    have h₂ : ContinuousOn (fun p => F p.2) D := hf.comp continuous_snd.continuousOn
      (fun _ h => h.2)
    exact hD.of_isClosed_subset (hD.isClosed.isClosed_eq h₁ h₂) (fun _ h => h.1)
  have hcore : Prod.fst '' L ⊆ core I n := by
    rintro _ ⟨⟨x,y⟩,⟨⟨⟨hx,hy⟩,hxy⟩,hn⟩,rfl⟩
    by_contra hn'
    have aux : ∀ z ∈ cubes I n, z ∉ core I n → z ∈ rim I n := by
      intro z hz hz'
      refine ⟨trivial,?_⟩
      rw [← closedBall_sdiff_ball]
      exact ⟨hz.2,fun h => hz' ⟨trivial,h⟩⟩
    have hxb := aux x hx hn'
    change F x = F y at hxy
    have hyb := aux y hy (fun h => hr.avoids _ h (by rw [← hxy,he hxb]; exact hm hxb))
    exact hn (hsub ⟨hxb,hyb,(he hxb).symm.trans (hxy.trans (he hyb))⟩)
  apply (hr.finiteOn _ hcore (hl.image continuous_fst)).subset
  rintro x ⟨hx,hn⟩
  obtain ⟨hxc,y,hy,hne,hxy⟩ := hx
  refine ⟨⟨(x,y),⟨⟨⟨core_cube hxc,core_cube hy⟩,hxy⟩,?_⟩,rfl⟩,hxc,y,hy,hne,hxy⟩
  intro ho'
  obtain ⟨p,hp,hxp,hyp⟩ := mem_iUnion₂.mp ho'
  obtain ⟨h₁,h₂,h₃⟩ := ha hp
  apply hn
  refine ⟨F p.1,?_⟩
  intro z hz heq
  by_cases he' : x = z
  · subst z
    exact ⟨p.1,Or.inl ⟨p,hp,rfl⟩,hxp,rfl⟩
  have hyz := hr.mate x hxc y hy z hz hne he' hxy heq.symm
  subst z
  exact ⟨p.2,Or.inr ⟨p,hp,rfl⟩,hyp,(he h₂).trans (h₃.symm.trans (he h₁).symm)⟩

omit [TopologicalSpace I] [DiscreteTopology I] [Finite I] in
private theorem good_cost {H : Set (I × Box n)} (hs : H ⊆ rim I n)
    (v : Target n) (hv : ∃ x ∈ core I n, F x = v)
    (hc : (costs F H v).Nonempty) :
    ∃ b r, feasible F H v b r ∧ ∀ s ∈ costs F H v, r < 2 * s := by
  obtain ⟨x,hx,rfl⟩ := hv
  have hn : 0 < 1 - dist x.2 0 := sub_pos.mpr (mem_ball.mp hx.2)
  have hl : 1 - dist x.2 0 ∈ lowerBounds (costs F H (F x)) := by
    rintro r ⟨b,hb⟩
    obtain ⟨z,hz,hxz,_⟩ := hb _ hx rfl
    have ht := dist_triangle_left z.2 (0 : Box n) x.2
    rw [mem_sphere.mp (hs hz).2] at ht
    linarith [hxz.2]
  have hi := hn.trans_le (le_csInf hc hl)
  obtain ⟨r,⟨b,hb⟩,hr⟩ := exists_lt_of_csInf_lt hc (show sInf (costs F H (F x)) <
    2 * sInf (costs F H (F x)) by linarith)
  refine ⟨b,r,hb,?_⟩
  intro s hs'
  linarith [csInf_le (show BddBelow (costs F H (F x)) from ⟨_,hl⟩) hs']

theorem route_selection (_hk : IsCompact K)
    (_hg : ContinuousOn g (rim I n)) (hm : MapsTo g (rim I n) K)
    {A : Set ((I × Box n) × I × Box n)} (ha : A ⊆ ties g)
    (hd : ties g ⊆ closure A)
    (hf : ContinuousOn F (cubes I n)) (he : EqOn F g (rim I n))
    (hr : Regular K F (Prod.fst '' A ∪ Prod.snd '' A)) :
    ∃ T a, Routed K F T a := by
  classical
  let H := Prod.fst '' A ∪ Prod.snd '' A
  have hs : H ⊆ rim I n := by
    rintro _ (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
    · exact (ha hp).1
    · exact (ha hp).2.1
  let T := {x | x ∈ faults (core I n) F ∧ (costs F H (F x)).Nonempty}
  have ht : T ⊆ faults (core I n) F := fun _ hx => hx.1
  have hcenter : ∀ v : Target n, ∃ b r, (∃ x ∈ T, F x = v) →
      feasible F H v b r ∧ ∀ s ∈ costs F H v, r < 2 * s := by
    intro v
    by_cases hv : ∃ x ∈ T, F x = v
    · obtain ⟨x,hx,rfl⟩ := hv
      obtain ⟨b,r,h⟩ := good_cost hs (F x) ⟨x,(ht hx).1,rfl⟩ hx.2
      exact ⟨b,r,fun _ => h⟩
    · exact ⟨0,0,fun he' => (hv he').elim⟩
  choose b r hb using hcenter
  have hchoose : ∀ x, ∃ z, x ∈ T →
      z ∈ H ∧ x ∈ nearEnd z (r (F x)) ∧ F z = b (F x) := by
    intro x
    by_cases hx : x ∈ T
    · obtain ⟨z,hz⟩ := (hb (F x) ⟨x,hx,rfl⟩).1 _ (ht hx).1 rfl
      exact ⟨z,fun _ => hz⟩
    · exact ⟨x,fun h => (hx h).elim⟩
  choose a h using hchoose
  have h1 : ∀ x ∈ T, (a x).1 = x.1 := fun x hx => (h x hx).2.1.1.symm
  have hfew := missing_finite hm ha hd hf he hr
  refine ⟨T,a,ht,?_,fun x hx => ⟨hs (h x hx).1,h1 x hx⟩,?_,?_,?_,?_,?_⟩
  · apply (hfew 1 one_pos).subset
    exact fun x hx => ⟨hx.1,fun hm' => hx.2 ⟨hx.1,1,hm'⟩⟩
  · intro ε he'
    apply (hfew (ε/2) (half_pos he')).subset
    rintro x ⟨hx,hx'⟩
    refine ⟨ht hx,fun hm' => ?_⟩
    have hh := (hb _ ⟨x,hx,rfl⟩).2 _ hm'
    have hh' : dist x.2 (a x).2 < r (F x) := (h x hx).2.1.2
    linarith
  · intro x hx y hy z hz hz'
    by_cases hxy : x = y
    · rw [hxy]
    have hh := hr.separate _ (ht hx) _ (h x hx).1 (h1 _ hx) _ (ht hy) _
      (h y hy).1 (h1 _ hy) hxy z hz hz'
    exact hh.1.symm.trans hh.2
  · exact fun x hx => hr.clear _ (ht hx) _ (h x hx).1 (h1 _ hx)
  · intro x hx y hy z hz hz'
    by_cases hxy : F x = F y
    · rw [(h x hx).2.2,(h y hy).2.2,hxy]
    have hh := hr.meet _ (ht hx) _ (h x hx).1 (h1 _ hx) _ (ht hy) _
      (h y hy).1 (h1 _ hy) hxy z hz hz'
    exact hh.1.symm.trans hh.2
  · intro x hx z hz hz'
    rcases hr.preim _ (ht hx) _ (h x hx).1 (h1 _ hx) z hz hz' with h'|h'
    · exact ⟨x,hx,h'⟩
    by_cases he' : z = x
    · subst z
      exact ⟨x,hx,spoke_self _ _⟩
    exact ⟨z,⟨⟨hz,x,(ht hx).1,he',h'⟩,by rw [h']; exact hx.2⟩,spoke_self _ _⟩

theorem top_layer (hn : 3 ≤ n) (hk : IsCompact K) (ht : thin n K)
    (hg : ContinuousOn g (rim I n)) (hm : MapsTo g (rim I n) K) :
    ∃ G, Layer K g G := by
  obtain ⟨A,ha,hc,hd⟩ := (TopologicalSpace.IsSeparable.of_subtype (ties g)).exists_countable_dense_subset
  have hs : Prod.fst '' A ∪ Prod.snd '' A ⊆ rim I n := by
    rintro _ (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
    · exact (ha hp).1
    · exact (ha hp).2.1
  obtain ⟨F,hf,he,hr⟩ := generic_top hn hk ht hg hm
    ((hc.image Prod.fst).union (hc.image Prod.snd)) hs
  obtain ⟨T,a,ha'⟩ := route_selection hk hg hm ha hd hf he hr
  exact route_quotient hk hm hf he hr.avoids ha' shrinkable shrinkable

end Routing

section Assembly

variable {X : Type u} [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] [CWComplex.Finite (univ : Set X)]
variable {Y : Type v} [TopologicalSpace Y]

def stage (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] (m : ℕ) : Set X :=
  CWComplex.skeletonLT (univ : Set X) m

abbrev Labels (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)] (m : ℕ) :=
  RelCWComplex.cell (univ : Set X) m

def chars (m : ℕ) (p : Labels X m × Box m) : X := RelCWComplex.map m p.1 p.2

omit [T2Space X] in
theorem labels_finite (m : ℕ) : Finite (Labels X m) :=
  RelCWComplex.FiniteType.finite_cell _

omit [CWComplex.Finite (univ : Set X)] in
theorem stage_zero : stage X 0 = ∅ := by
  rw [stage, Nat.cast_zero]
  exact CWComplex.skeletonLT_zero_eq_empty

omit [CWComplex.Finite (univ : Set X)] in
theorem stage_step (m : ℕ) :
    stage X (m+1) = stage X m ∪ chars m '' cubes (Labels X m) m := by
  rw [stage, Nat.cast_succ, ← RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]
  apply congrArg (fun s => stage X m ∪ s)
  ext x
  constructor
  · intro hx
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact ⟨(i,y),⟨trivial,hy⟩,rfl⟩
  · rintro ⟨⟨i,y⟩,hy,rfl⟩
    exact mem_iUnion.mpr ⟨i,y,hy.2,rfl⟩

omit [CWComplex.Finite (univ : Set X)] in
theorem stage_full {n : ℕ} (hd : ∀ m, n < m → IsEmpty (Labels X m)) :
    stage X (n + 1) = univ := by
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ ⋃ (m : ℕ) (i : Labels X m), RelCWComplex.openCell m i := by
    rw [CWComplex.iUnion_openCell_eq_complex]
    exact mem_univ _
  obtain ⟨m,i,hi⟩ := mem_iUnion₂.mp hx
  apply CWComplex.mem_skeletonLT_iff.mpr
  refine ⟨m,ENat.natCast_lt_natCast.mpr (Nat.lt_succ_of_le ?_),i,hi⟩
  exact le_of_not_gt fun h => (hd m h).false i

theorem stage_compact (m : ℕ) : IsCompact (stage X m) := by
  induction m with
  | zero => rw [stage_zero]; exact isCompact_empty
  | succ m ih =>
    let := labels_finite (X := X) m
    rw [stage, Nat.cast_succ, ← RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]
    exact ih.union (isCompact_iUnion fun _ => RelCWComplex.isCompact_closedCell)

omit [T2Space X] [CWComplex.Finite (univ : Set X)] in
theorem chars_cont {m : ℕ} [TopologicalSpace (Labels X m)] [DiscreteTopology (Labels X m)] :
    ContinuousOn (chars (X := X) m) (cubes (Labels X m) m) := by
  rw [continuousOn_prod_of_discrete_left]
  intro i
  exact (RelCWComplex.continuousOn m i).mono fun _ h => h.2

omit [CWComplex.Finite (univ : Set X)] in
theorem chars_rim {m : ℕ} :
    MapsTo (chars (X := X) m) (rim (Labels X m) m) (stage X m) :=
  fun z hz => RelCWComplex.cellFrontier_subset_skeletonLT m z.1 ⟨z.2,hz.2,rfl⟩

omit [CWComplex.Finite (univ : Set X)] in
theorem chars_core {m : ℕ} {z : Labels X m × Box m}
    (hz : z ∈ core (Labels X m) m) : chars m z ∉ stage X m :=
  fun hx => Set.disjoint_left.mp
    (RelCWComplex.disjoint_skeletonLT_openCell (j := z.1) le_rfl) hx ⟨z.2,hz.2,rfl⟩

omit [T2Space X] [CWComplex.Finite (univ : Set X)] in
theorem chars_inj {m : ℕ} :
    InjOn (chars (X := X) m) (core (Labels X m) m) := by
  rintro ⟨i,x⟩ hx ⟨j,y⟩ hy he
  have hne : ¬Disjoint (RelCWComplex.openCell m i) (RelCWComplex.openCell m j) := by
    intro h
    exact Set.disjoint_left.mp h ⟨x,hx.2,rfl⟩ ⟨y,hy.2,he.symm⟩
  have hij : i = j := sigma_mk_injective (RelCWComplex.eq_of_not_disjoint_openCell hne)
  subst j
  have hinj := (RelCWComplex.map m i).injOn
  rw [RelCWComplex.source_eq] at hinj
  exact Prod.ext rfl (hinj hx.2 hy.2 he)

omit [CWComplex (univ : Set X)] [CWComplex.Finite (univ : Set X)] [TopologicalSpace Y] in
theorem local_of_few {f : X → Y} (hf : SmallFibers univ f) : IsLocallyInjective f := by
  intro x
  unfold SmallFibers at hf
  refine ⟨(faults univ f \ {x})ᶜ,hf.sdiff.isClosed.isOpen_compl,by simp,?_⟩
  intro y hy z hz he
  by_contra hn
  have hy' : y = x := by
    by_contra hne
    exact hy ⟨⟨trivial,z,trivial,hn,he⟩,hne⟩
  have hz' : z = x := by
    by_contra hne
    exact hz ⟨⟨trivial,y,trivial,Ne.symm hn,he.symm⟩,hne⟩
  exact hn (hy'.trans hz'.symm)

private theorem cube_cases {I : Type u} {m : ℕ} {z : I × Box m} (hz : z ∈ cubes I m) :
    z ∈ core I m ∨ z ∈ rim I m := by
  have h := hz.2
  rw [← ball_union_sphere] at h
  exact h.imp (fun h => ⟨trivial,h⟩) (fun h => ⟨trivial,h⟩)

omit [CWComplex.Finite (univ : Set X)] in
theorem stage_open_step (m : ℕ) :
    stage X (m+1) = stage X m ∪ chars m '' core (Labels X m) m := by
  rw [stage_step]
  apply Subset.antisymm
  · rintro x (hx|⟨z,hz,rfl⟩)
    · exact Or.inl hx
    rcases cube_cases hz with h|h
    · exact Or.inr ⟨z,h,rfl⟩
    · exact Or.inl (chars_rim h)
  exact union_subset_union_right _ (image_mono (fun z hz => ⟨trivial,ball_subset_closedBall hz.2⟩))

omit [TopologicalSpace Y] [CWComplex.Finite (univ : Set X)] in
private theorem chars_compatible {m : ℕ}
    {f : X → Y} {F : Labels X m × Box m → Y}
    (h : EqOn F (f ∘ chars m) (rim (Labels X m) m)) :
    ∀ x ∈ cubes (Labels X m) m, ∀ y ∈ cubes (Labels X m) m,
      chars m x = chars m y → F x = F y := by
  intro x hx y hy he
  rcases cube_cases hx with xc|xr <;> rcases cube_cases hy with yc|yr
  · exact congrArg F (chars_inj xc yc he)
  · exact (chars_core xc (he.symm ▸ chars_rim yr)).elim
  · exact (chars_core yc (he ▸ chars_rim xr)).elim
  · rw [h xr,h yr,comp_apply,comp_apply,he]

theorem few_of_inj {A B : Type*} {s : Set A} {f : A → B} (h : InjOn f s) :
    SmallFibers s f := by
  apply Set.finite_empty.subset
  rintro x ⟨hx,y,hy,hne,he⟩
  exact (hne (h hx hy he)).elim

private theorem glue_faults {A B Z : Type*} {s : Set A} {t : Set B} {p : B → A}
    {g f : A → Z} {F : B → Z} (hs : EqOn g f s)
    (ht : ∀ z ∈ t, g (p z) = F z) (ha : ∀ z ∈ t, F z ∉ f '' s) :
    faults (s ∪ p '' t) g ⊆ faults s f ∪ p '' faults t F := by
  rintro x ⟨hx,y,hy,hne,he⟩
  rcases hx with hx|⟨z,hz,rfl⟩ <;> rcases hy with hy|⟨w,hw,rfl⟩
  · exact Or.inl ⟨hx,y,hy,hne,(hs hx).symm.trans (he.trans (hs hy))⟩
  · exact (ha w hw ⟨x,hx,(hs hx).symm.trans (he.trans (ht _ hw))⟩).elim
  · exact (ha z hz ⟨y,hy,(hs hy).symm.trans (he.symm.trans (ht _ hz))⟩).elim
  · exact Or.inr ⟨z,⟨hz,w,hw,fun h => hne (congrArg p h),
      (ht _ hz).symm.trans (he.trans (ht _ hw))⟩,rfl⟩

theorem attach {m : ℕ} [TopologicalSpace (Labels X m)] [DiscreteTopology (Labels X m)]
    {f : X → Y} (hf : ContinuousOn f (stage X m)) (hs : SmallFibers (stage X m) f)
    {F : Labels X m × Box m → Y}
    (h : Layer (f '' stage X m) (f ∘ chars m) F) :
    ∃ g : X → Y, ContinuousOn g (stage X (m + 1)) ∧ SmallFibers (stage X (m + 1)) g ∧
      g '' stage X (m + 1) = f '' stage X m ∪ F '' core (Labels X m) m ∧
      (InjOn f (stage X m) → InjOn F (core (Labels X m) m) → InjOn g (stage X (m + 1))) := by
  classical
  let := labels_finite (X := X) m
  have hc : IsCompact (cubes (Labels X m) m) := isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨b,hb,hbf⟩ := compact_descent f hc chars_cont h.cont (chars_compatible h.agrees)
  let g := fun x => if x ∈ stage X m then f x else b x
  have hg : EqOn g f (stage X m) := fun x hx => if_pos hx
  have hg' : ∀ z ∈ core (Labels X m) m, g (chars m z) = F z := by
    intro z hz
    exact (if_neg (chars_core hz)).trans (hbf _ ⟨trivial,ball_subset_closedBall hz.2⟩)
  have hgb : EqOn g b (chars m '' cubes (Labels X m) m) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hbf _ hz]
    rcases cube_cases hz with h'|h'
    · exact hg' _ h'
    · exact (hg (chars_rim h')).trans (h.agrees h').symm
  have hsub := glue_faults hg hg' h.avoids
  refine ⟨g,?_,?_,?_,?_⟩
  · rw [stage_step]
    exact (hf.congr hg).union_of_isClosed (hb.congr hgb) (stage_compact _).isClosed
      (hc.image_of_continuousOn chars_cont).isClosed
  · rw [stage_open_step]
    unfold SmallFibers at hs
    exact (hs.union (Set.Finite.image (chars m) h.few)).subset hsub
  · rw [stage_open_step, image_union, image_image, image_congr hg, image_congr hg']
  · rw [stage_open_step]
    intro ho hn x hx y hy he
    by_contra hne
    rcases hsub ⟨hx,y,hy,hne,he⟩ with ⟨hx',z,hz,hne',he'⟩ | ⟨z,⟨hz,w,hw,hne',he'⟩,_⟩
    · exact hne' (ho hx' hz he')
    · exact hne' (hn hz hw he')

theorem lower_stage (n m : ℕ) (hm : m ≤ n) :
    ∃ f : X → Target n, ContinuousOn f (stage X m) ∧ InjOn f (stage X m) ∧
      thin n (f '' stage X m) := by
  induction m with
  | zero =>
    rw [stage_zero]
    refine ⟨fun _ => 0,continuousOn_empty _,injOn_empty _,?_⟩
    rw [image_empty]
    exact ⟨∅,countable_empty,empty_subset _,by simp⟩
  | succ m ih =>
    let : TopologicalSpace (Labels X m) := ⊥
    let : DiscreteTopology (Labels X m) := ⟨rfl⟩
    let := labels_finite (X := X) m
    obtain ⟨f,hf,hi,ht⟩ := ih (Nat.le_of_succ_le hm)
    have hk := (stage_compact m).image_of_continuousOn hf
    have hc := hf.comp (chars_cont (X := X) (m := m) |>.mono (t := rim (Labels X m) m)
      (fun _ h => ⟨trivial,sphere_subset_closedBall h.2⟩)) chars_rim
    obtain ⟨G,hG,hGi,ht'⟩ := lower_layer (show m < n from hm) hk ht hc
      (fun x hx => ⟨_,chars_rim hx,rfl⟩)
    obtain ⟨g,hg,_,he,hg'⟩ := attach hf (few_of_inj hi) hG
    exact ⟨g,hg,hg' hi hGi,he.symm ▸ ht'⟩

theorem high_stage (n : ℕ) (hn : 3 ≤ n) :
    ∃ f : X → Target n, ContinuousOn f (stage X (n+1)) ∧ SmallFibers (stage X (n+1)) f := by
  let : TopologicalSpace (Labels X n) := ⊥
  let : DiscreteTopology (Labels X n) := ⟨rfl⟩
  let := labels_finite (X := X) n
  obtain ⟨f,hf,hi,ht⟩ := lower_stage (X := X) n n le_rfl
  have hk := (stage_compact n).image_of_continuousOn hf
  have hc := hf.comp (chars_cont (X := X) (m := n) |>.mono (t := rim (Labels X n) n)
    (fun _ h => ⟨trivial,sphere_subset_closedBall h.2⟩)) chars_rim
  obtain ⟨G,hG⟩ := top_layer hn hk ht hc (fun x hx => ⟨_,chars_rim hx,rfl⟩)
  obtain ⟨g,hg,hg',_⟩ := attach hf (few_of_inj hi) hG
  exact ⟨g,hg,hg'⟩

abbrev Plane := ℝ × ℝ

theorem vertices_finite : (stage X 1).Finite := by
  let := labels_finite (X := X) 0
  rw [show 1 = 0 + 1 from rfl, stage_step, stage_zero, empty_union]
  exact (Set.toFinite _).image _

private theorem norm_one_box (s : Box 1) : ‖s‖ = |s 0| := by
  have he : s = fun _ => s 0 := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
  calc
    ‖s‖ = ‖fun _ : Fin 1 => s 0‖ := congrArg norm he
    _ = |s 0| := by rw [pi_norm_const,Real.norm_eq_abs]

private def edgePic {I : Type*} (c : I → ℝ) (z : I × Box 1) : Plane :=
  (1 - |z.2 0|, c z.1 * z.2 0 * (1 - |z.2 0|))

private theorem edge_unique {I : Type*} {c : I → ℝ} (hp : ∀ i, 0 < c i)
    (hc : Injective c) {x y : I × Box 1} (hx : x ∈ core I 1)
    (he : edgePic c x = edgePic c y) (hn : x.2 0 ≠ 0) : x = y := by
  have h1 : 1 - |x.2 0| = 1 - |y.2 0| := congrArg Prod.fst he
  have h2 : c x.1 * x.2 0 * (1 - |x.2 0|) = c y.1 * y.2 0 * (1 - |y.2 0|) :=
    congrArg Prod.snd he
  have ha : |x.2 0| < 1 := by
    rw [← norm_one_box,← dist_zero_right]
    exact mem_ball.mp hx.2
  rw [← h1] at h2
  have he' := mul_right_cancel₀ (sub_pos.mpr ha).ne' h2
  have hh := congrArg abs he'
  rw [abs_mul,abs_mul,abs_of_pos (hp _),abs_of_pos (hp _),← sub_right_inj.mp h1] at hh
  have hi := hc (mul_right_cancel₀ (abs_pos.mpr hn).ne' hh)
  rw [← hi] at he'
  refine Prod.ext hi ?_
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact mul_left_cancel₀ (hp _).ne' he'

private theorem edge_few {I : Type*} [Finite I] {c : I → ℝ} (hp : ∀ i, 0 < c i)
    (hc : Injective c) : SmallFibers (core I 1) (edgePic c) := by
  apply (Set.finite_univ.image (fun i : I => (i, (0 : Box 1)))).subset
  rintro x ⟨hx,y,_,hne,he⟩
  have hn : x.2 0 = 0 := by_contra fun h => hne (edge_unique hp hc hx he h)
  refine ⟨x.1,trivial,Prod.ext rfl ?_⟩
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact hn.symm

private theorem edge_vertical {I : Type*} [Finite I] (c : I → ℝ) (r : ℝ) :
    {s | (r,s) ∈ edgePic c '' core I 1}.Finite := by
  apply ((Set.finite_univ.image (fun i : I => c i * (1-r) * r)).union
    (Set.finite_univ.image (fun i : I => c i * (-(1-r)) * r))).subset
  rintro s ⟨x,_,he⟩
  have h1 : 1 - |x.2 0| = r := congrArg Prod.fst he
  have h2 : c x.1 * x.2 0 * (1 - |x.2 0|) = s := congrArg Prod.snd he
  rw [h1] at h2
  rcases le_total 0 (x.2 0) with h|h
  · rw [abs_of_nonneg h] at h1
    exact Or.inl ⟨x.1,trivial,by rw [show 1-r = x.2 0 by linarith]; exact h2⟩
  · rw [abs_of_nonpos h] at h1
    exact Or.inr ⟨x.1,trivial,by rw [show -(1-r) = x.2 0 by linarith]; exact h2⟩

theorem graph_stage :
    ∃ f : X → Plane, ContinuousOn f (stage X 2) ∧ SmallFibers (stage X 2) f ∧
      ∀ r : ℝ, {s : ℝ | (r,s) ∈ f '' stage X 2}.Finite := by
  let := labels_finite (X := X) 1
  let : TopologicalSpace (Labels X 1) := ⊥
  let : DiscreteTopology (Labels X 1) := ⟨rfl⟩
  obtain ⟨k,hk⟩ := Countable.exists_injective_nat (Labels X 1)
  let c : Labels X 1 → ℝ := fun i => (k i : ℝ) + 1
  have hp : ∀ i, 0 < c i := fun i => by unfold c; positivity
  have hc : Injective c := by
    intro i j he
    exact hk (Nat.cast_injective (R := ℝ) (add_right_cancel he))
  let f := fun _ : X => (0 : Plane)
  have h0 : SmallFibers (stage X 1) f := vertices_finite.subset fun _ h => h.1
  have hL : Layer (f '' stage X 1) (f ∘ chars 1) (edgePic c) := by
    refine ⟨?_,?_,?_,edge_few hp hc⟩
    · apply Continuous.continuousOn
      rw [continuous_prod_of_discrete_left]
      intro i
      unfold edgePic
      fun_prop
    · intro z hz
      have he := mem_sphere.mp hz.2
      rw [dist_zero_right,norm_one_box] at he
      simp [edgePic, he, f]
    · intro z hz
      have he := mem_ball.mp hz.2
      rw [dist_zero_right,norm_one_box] at he
      rintro ⟨x,_,hx⟩
      exact (sub_pos.mpr he).ne (congrArg Prod.fst hx)
  obtain ⟨g,hg,hg',he,_⟩ := attach (continuousOn_const (c := (0 : Plane))) h0 hL
  refine ⟨g,hg,hg',?_⟩
  intro r
  rw [he]
  apply ((Set.finite_singleton (0:ℝ)).union (edge_vertical c r)).subset
  rintro s (⟨x,_,he'⟩|hs)
  · exact Or.inl (show s = 0 from (congrArg Prod.snd he').symm)
  · exact Or.inr hs

section Chords

private abbrev RoundPlane := EuclideanSpace ℝ (Fin 2)

private theorem round_homeo :
    ∃ h : Box 2 ≃ₜ RoundPlane, h '' ball 0 1 = ball 0 1 ∧
      h '' closedBall 0 1 = closedBall 0 1 ∧ h '' sphere 0 1 = sphere 0 1 := by
  let e : Box 2 ≃L[ℝ] RoundPlane := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Box,RoundPlane])
  let f := e.toHomeomorph
  let B : Set (Box 2) := ball 0 1
  have hc : Convex ℝ (f '' B) := (convex_ball _ _).linear_image e.toLinearEquiv.toLinearMap
  have ho : IsOpen (f '' B) := f.isOpenMap _ isOpen_ball
  have hn : (interior (f '' B)).Nonempty := by
    rw [ho.interior_eq]
    exact ⟨f 0,0,mem_ball_self one_pos,rfl⟩
  have hb : Bornology.IsBounded (f '' B) :=
    ((isCompact_closedBall (0 : Box 2) 1).image f.continuous).isBounded.subset
      (image_mono ball_subset_closedBall)
  obtain ⟨g,h₁,h₂,h₃⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hn hb
  rw [ho.interior_eq] at h₁
  rw [← f.image_closure,show closure B = closedBall 0 1 from closure_ball _ one_ne_zero] at h₂
  rw [← f.image_frontier,show frontier B = sphere 0 1 from frontier_ball _ one_ne_zero] at h₃
  rw [image_image] at h₁ h₂ h₃
  exact ⟨f.trans g,h₁,h₂,h₃⟩

private def rect : Set Plane := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

private def chord (p : Plane) : RoundPlane :=
  !₂[1 - 2*p.1*(1-p.2^2), 2*p.1*p.2*Real.sqrt (1-p.2^2)]

private def tip : RoundPlane := !₂[1,0]

private theorem chord_cont : Continuous chord := by
  rw [show chord = WithLp.toLp 2 ∘ (fun p : Plane =>
    ![1 - 2*p.1*(1-p.2^2), 2*p.1*p.2*Real.sqrt (1-p.2^2)]) from rfl]
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private theorem round_sq (x : RoundPlane) : ‖x‖^2 = (x 0)^2 + (x 1)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

private theorem tip_mem : tip ∈ sphere 0 1 := by
  rw [mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,round_sq]
  norm_num [tip]

private theorem round_ext {x y : RoundPlane} (h : x 0 = y 0) (h' : x 1 = y 1) :
    x = y := by
  ext i
  fin_cases i
  · exact h
  · exact h'

private theorem side_pos {p : Plane} (hp : p ∈ rect) : 0 ≤ 1 - p.2^2 := by
  nlinarith [hp.2.1,hp.2.2]

private theorem chord_sq {p : Plane} (hp : p ∈ rect) :
    1 - ‖chord p‖^2 = 4*p.1*(1-p.1)*(1-p.2^2) := by
  rw [round_sq]
  change 1 - ((1 - 2*p.1*(1-p.2^2))^2 + (2*p.1*p.2*Real.sqrt (1-p.2^2))^2) = _
  rw [mul_pow (2*p.1*p.2),Real.sq_sqrt (side_pos hp)]
  ring

private theorem chord_mem {p : Plane} (hp : p ∈ rect) : chord p ∈ closedBall 0 1 := by
  rw [mem_closedBall,dist_zero_right]
  have h := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    hp.1.1) (sub_nonneg.mpr hp.1.2)) (side_pos hp)
  nlinarith [chord_sq hp]

private theorem chord_end {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) :
    chord (1,s) ∈ sphere 0 1 := by
  have h := chord_sq (show (1,s) ∈ rect from ⟨⟨zero_le_one,le_rfl⟩,hs⟩)
  rw [mem_sphere,dist_zero_right]
  simp only [sub_self, mul_zero, zero_mul] at h
  nlinarith [norm_nonneg (chord (1,s))]

private theorem chord_first {x : RoundPlane} (hx : x ∈ closedBall 0 1) (hne : x ≠ tip) :
    0 < 1 - x 0 := by
  rw [mem_closedBall,dist_zero_right] at hx
  have hh : (x 0)^2 + (x 1)^2 ≤ 1 := by nlinarith [round_sq x,norm_nonneg x]
  by_contra h
  apply hne
  apply round_ext
  · change x 0 = 1
    nlinarith [sq_nonneg (x 1)]
  · change x 1 = 0
    nlinarith

private theorem chord_onto : chord '' rect = closedBall 0 1 := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ hp => chord_mem hp) ?_
  intro x hx
  by_cases he : x = tip
  · refine ⟨(0,0),by norm_num [rect],?_⟩
    rw [he]
    exact round_ext (by norm_num [chord,tip]) (by norm_num [chord,tip])
  let u := 1 - x 0
  let d := u^2 + (x 1)^2
  have hu : 0 < u := chord_first hx he
  have hd : 0 < d := by unfold d; positivity
  have hsq : d ≤ 2*u := by
    rw [mem_closedBall,dist_zero_right] at hx
    unfold d u
    nlinarith [round_sq x,norm_nonneg x]
  let s := x 1 / Real.sqrt d
  have hs : 1 - s^2 = u^2 / d := by
    simp only [s,div_pow,Real.sq_sqrt hd.le]
    field_simp
    unfold d
    ring
  have hs' : s ∈ Icc (-1:ℝ) 1 := by
    have h : 0 ≤ 1-s^2 := hs.symm ▸ div_nonneg (sq_nonneg u) hd.le
    exact ⟨by nlinarith,by nlinarith⟩
  refine ⟨(d/(2*u),s),⟨⟨by positivity,(div_le_one (by positivity)).mpr hsq⟩,hs'⟩,?_⟩
  apply round_ext
  · change 1 - 2*(d/(2*u))*(1-s^2) = x 0
    rw [hs,show x 0 = 1-u by unfold u; ring]
    field_simp
  · change 2*(d/(2*u))*s*Real.sqrt (1-s^2) = x 1
    rw [hs,Real.sqrt_div (sq_nonneg u),Real.sqrt_sq hu.le]
    unfold s
    have hr := Real.sqrt_pos.mpr hd
    field_simp
    rw [Real.sq_sqrt hd.le,mul_comm]

private theorem chord_height {p : Plane} (hp : p ∈ rect) :
    1 - ‖chord p‖^2 = 2*(1-p.1)*(1-chord p 0) := by
  rw [chord_sq hp]
  change _ = 2*(1-p.1)*(1-(1-2*p.1*(1-p.2^2)))
  ring

private theorem chord_unique {p q : Plane} (hp : p ∈ rect) (hq : q ∈ rect)
    (he : chord p = chord q) (hn : chord p ≠ tip) : p = q := by
  have hu := chord_first (chord_mem hp) hn
  have h := chord_height hq
  rw [← he] at h
  have h₁ : p.1 = q.1 := by
    have ht := mul_right_cancel₀ hu.ne' ((chord_height hp).symm.trans h)
    linarith
  change 0 < 1 - (1-2*p.1*(1-p.2^2)) at hu
  have hp' : 0 < p.1 := by
    rcases hp.1.1.eq_or_lt with h0|h'
    · simp [← h0] at hu
    · exact h'
  have hs : 0 < 1-p.2^2 := by
    rcases (side_pos hp).eq_or_lt with h0|h'
    · simp [← h0] at hu
    · exact h'
  have he₁ : 1-2*p.1*(1-p.2^2) = 1-2*q.1*(1-q.2^2) := congrArg (fun z : RoundPlane => z 0) he
  have he₂ : 2*p.1*p.2*Real.sqrt (1-p.2^2) =
      2*q.1*q.2*Real.sqrt (1-q.2^2) := congrArg (fun z : RoundPlane => z 1) he
  rw [← h₁] at he₁ he₂
  have hne : 2*p.1 ≠ 0 := by positivity
  have he' := mul_left_cancel₀ hne (sub_right_inj.mp he₁)
  rw [← he'] at he₂
  exact Prod.ext h₁ (mul_left_cancel₀ hne (mul_right_cancel₀ (Real.sqrt_pos.mpr hs).ne' he₂))

private theorem chord_tip {p : Plane} (he : chord p = tip) :
    p.1 = 0 ∨ chord (1,p.2) = tip := by
  have h : 1-2*p.1*(1-p.2^2) = 1 := congrArg (fun z : RoundPlane => z 0) he
  have h' : p.1 * (1-p.2^2) = 0 := by linarith
  rcases mul_eq_zero.mp h' with hz|hz
  · exact Or.inl hz
  right
  apply round_ext <;> simp [chord,tip,hz]

private theorem boundary_chord {p : Plane} (hp : p ∈ rect) (hb : chord p ∈ sphere 0 1) :
    chord p = tip ∨ p.1 = 1 := by
  by_cases h : chord p = tip
  · exact Or.inl h
  have hx := chord_height hp
  rw [mem_sphere,dist_zero_right] at hb
  rw [hb] at hx
  have he := chord_first (chord_mem hp) h
  right
  have : 2*(1-p.1) = 0 := mul_right_cancel₀ he.ne' (by linarith)
  linarith

private theorem shift_plane {K : Set Plane}
    (hk : ∀ r : ℝ, {s : ℝ | (r,s) ∈ K}.Finite) (p : Plane) :
    ∃ w : Plane, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ y ∈ K, y - p + r • w ≠ 0 := by
  let B := {s : ℝ | (p.1,s) ∈ K} \ {p.2}
  have hb : IsClosed B := (hk p.1).sdiff.isClosed
  obtain ⟨δ,hd,hd'⟩ := Metric.mem_nhds_iff.mp
    (hb.isOpen_compl.mem_nhds (show p.2 ∈ Bᶜ by simp [B]))
  refine ⟨(0,δ/2),?_⟩
  rintro r hr hr' ⟨x,y⟩ hy he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp at h1 h2
  have hx : x = p.1 := by linarith
  have he' : y - p.2 = -(r * (δ/2)) := by linarith
  have hp : 0 < r * (δ/2) := by positivity
  have hne : y ≠ p.2 := by linarith
  have ht : y ∈ ball p.2 δ := by
    rw [mem_ball,dist_eq_norm,Real.norm_eq_abs,he',abs_neg,abs_of_pos hp]
    nlinarith
  subst x
  exact hd' ht ⟨hy,hne⟩

private def level (p : Plane) := 1 - ‖chord p‖^2

private def drawing (g : RoundPlane → Plane) (w : Plane) (j : ℕ) (p : Plane) : Plane × Plane :=
  (g tip + p.1 • (g (chord (1,p.2)) - g tip + level p • w),
    level p, level p * (3 * (j : ℝ) + p.2))

private theorem drawing_boundary {p : Plane} (hp : p ∈ rect) (hb : chord p ∈ sphere 0 1)
    (g : RoundPlane → Plane) (w : Plane) (j : ℕ) :
    drawing g w j p = (g (chord p), (0 : Plane)) := by
  have hl : level p = 0 := by
    rw [mem_sphere,dist_zero_right] at hb
    simp [level,hb]
  unfold drawing
  rw [hl,zero_smul, add_zero, zero_mul]
  rcases boundary_chord hp hb with h|h
  · rw [h]
    rcases chord_tip h with h0|h1
    · rw [h0,zero_smul,add_zero]
      rfl
    · rw [h1,sub_self,smul_zero,add_zero]
      rfl
  · have he : (1,p.2) = p := Prod.ext h.symm rfl
    rw [he,h,one_smul,add_comm,sub_add_cancel]
    rfl

private theorem drawing_cont {g : RoundPlane → Plane} (hg : ContinuousOn g (sphere 0 1))
    (w : Plane) (j : ℕ) : ContinuousOn (drawing g w j) rect := by
  have h1 : ContinuousOn (fun p : Plane => g (chord (1,p.2))) rect :=
    hg.comp (chord_cont.comp (continuous_const.prodMk continuous_snd)).continuousOn
      (fun _ hp => chord_end hp.2)
  have h2 : Continuous level := continuous_const.sub (chord_cont.norm.pow 2)
  exact (continuousOn_const.add (continuous_fst.continuousOn.smul
    ((h1.sub continuousOn_const).add (h2.continuousOn.smul continuousOn_const)))).prodMk
      (h2.continuousOn.prodMk (h2.continuousOn.mul (continuousOn_const.add
        continuous_snd.continuousOn)))

private theorem drawing_descend {g : RoundPlane → Plane} (hg : ContinuousOn g (sphere 0 1))
    (w : Plane) (j : ℕ) :
    ∃ G, ContinuousOn G (closedBall (0 : RoundPlane) 1) ∧
      (∀ p ∈ rect, G (chord p) = drawing g w j p) ∧
      (∀ x ∈ sphere 0 1, G x = (g x, (0 : Plane))) := by
  have hc : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  have hh : ∀ p ∈ rect, ∀ q ∈ rect, chord p = chord q → drawing g w j p = drawing g w j q := by
    intro p hp q hq he
    by_cases h : chord p = tip
    · have hb : chord p ∈ sphere 0 1 := h.symm ▸ tip_mem
      rw [drawing_boundary hp hb, drawing_boundary hq (he ▸ hb),he]
    rw [chord_unique hp hq he h]
  obtain ⟨G,hG,hge⟩ := compact_descent (fun _ => 0) hc chord_cont.continuousOn
    (drawing_cont hg w j) hh
  rw [chord_onto] at hG
  refine ⟨G,hG,hge,?_⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := (show x ∈ chord '' rect by rw [chord_onto]; exact sphere_subset_closedBall hx)
  exact (hge p hp).trans (drawing_boundary hp hx g w j)

private theorem level_pos {p : Plane} (h : chord p ∈ ball 0 1) : 0 < level p := by
  rw [mem_ball,dist_zero_right] at h
  unfold level
  nlinarith [norm_nonneg (chord p)]

private theorem drawing_unique {I : Type*} (k : I → ℕ) (hk : Injective k)
    (B : I → RoundPlane → Plane) (w : I → Plane)
    (hw : ∀ i, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ y ∈ sphere (0 : RoundPlane) 1,
      B i y - B i tip + r • w i ≠ 0)
    {i j : I} {p q : Plane} (hp : p ∈ rect) (hq : q ∈ rect)
    (hi : chord p ∈ ball 0 1)
    (he : drawing (B i) (w i) (k i) p = drawing (B j) (w j) (k j) q) :
    i = j ∧ p = q := by
  have hl : level p = level q := congrArg (fun z => z.2.1) he
  have ht : level p * (3 * (k i : ℝ) + p.2) =
      level q * (3 * (k j : ℝ) + q.2) := congrArg (fun z => z.2.2) he
  rw [← hl] at ht
  have ht' := mul_left_cancel₀ (level_pos hi).ne' ht
  have hij : i = j := by
    apply hk
    rcases lt_trichotomy (k i) (k j) with h|h|h
    · have h' : (k i : ℝ)+1 ≤ k j := by exact_mod_cast h
      linarith [hp.2.2,hq.2.1]
    · exact h
    · have h' : (k j : ℝ)+1 ≤ k i := by exact_mod_cast h
      linarith [hq.2.2,hp.2.1]
  subst j
  have h2 : p.2 = q.2 := add_left_cancel ht'
  have h1 := congrArg Prod.fst he
  simp only [drawing,← hl,← h2] at h1
  have hm : level p ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hne := hw i _ (level_pos hi) hm _ (chord_end hp.2)
  exact ⟨rfl,Prod.ext ((smul_left_inj hne).mp (add_left_cancel h1)) h2⟩

theorem disk_layer {I : Type u} [TopologicalSpace I] [DiscreteTopology I] [Finite I]
    {K : Set Plane} (hk : ∀ r : ℝ, {s : ℝ | (r,s) ∈ K}.Finite)
    {g : I × Box 2 → Plane} (hg : ContinuousOn g (rim I 2)) (hm : MapsTo g (rim I 2) K) :
    ∃ G, Layer ((fun p => (p, (0 : Plane))) '' K) (fun x => (g x, (0 : Plane))) G := by
  obtain ⟨e,he,hc,hs⟩ := round_homeo
  obtain ⟨k,hki⟩ := Countable.exists_injective_nat I
  let B := fun (i : I) (z : RoundPlane) => g (i,e.symm z)
  have hem : MapsTo e.symm (sphere 0 1) (sphere 0 1) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (show x ∈ e '' sphere 0 1 by rwa [hs])
    rwa [e.symm_apply_apply]
  have hB : ∀ i, ContinuousOn (B i) (sphere 0 1) := fun i =>
    hg.comp (continuous_const.prodMk e.symm.continuous).continuousOn (fun _ h => ⟨trivial,hem h⟩)
  choose w hw using fun i => shift_plane hk (B i tip)
  choose G hG hdraw hbd using fun i => drawing_descend (hB i) (w i) (k i)
  let F := fun x : I × Box 2 => G x.1 (e x.2)
  have rep : ∀ x ∈ core I 2, ∃ p ∈ rect, chord p = e x.2 ∧ chord p ∈ ball 0 1 ∧
      F x = drawing (B x.1) (w x.1) (k x.1) p := by
    intro x hx
    have hball : e x.2 ∈ ball 0 1 := mapsTo_iff_image_subset.mpr he.le hx.2
    obtain ⟨p,hp,h⟩ := (show e x.2 ∈ chord '' rect by
      rw [chord_onto]; exact ball_subset_closedBall hball)
    refine ⟨p,hp,h,by rwa [h],?_⟩
    exact (congrArg (G x.1) h.symm).trans (hdraw x.1 p hp)
  refine ⟨F,?_,?_,?_,?_⟩
  · rw [continuousOn_prod_of_discrete_left]
    intro i
    exact (hG i).comp e.continuous.continuousOn
      (fun _ h => mapsTo_iff_image_subset.mpr hc.le h.2)
  · intro x hx
    have h := hbd x.1 _ (mapsTo_iff_image_subset.mpr hs.le hx.2)
    simpa only [F,B,e.symm_apply_apply,Prod.mk.eta] using h
  · intro x hx
    obtain ⟨p,_,_,hball,hd⟩ := rep x hx
    rintro ⟨v,_,he'⟩
    rw [hd] at he'
    exact (level_pos hball).ne (congrArg (fun z => z.2.1) he')
  · apply few_of_inj
    intro x hx y hy hxy
    obtain ⟨p,hp,hpx,hpi,hdp⟩ := rep x hx
    obtain ⟨q,hq,hqy,_,hdq⟩ := rep y hy
    rw [hdp,hdq] at hxy
    obtain ⟨hij,hpq⟩ := drawing_unique k hki B w
      (fun i r hr hle z hz => hw i r hr hle _ (hm ⟨trivial,hem hz⟩)) hp hq hpi hxy
    exact Prod.ext hij (e.injective (hpx.symm.trans ((congrArg chord hpq).trans hqy)))

end Chords

private theorem few_post {A B D : Type*} {s : Set A} {f : A → B} {g : B → D}
    (hf : SmallFibers s f) (hg : Injective g) : SmallFibers s (g ∘ f) := by
  apply Set.Finite.subset hf
  rintro x ⟨hx,y,hy,hn,he⟩
  exact ⟨hx,y,hy,hn,hg he⟩

omit [CWComplex.Finite (univ : Set X)] in
private theorem transfer_stage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hd : Module.finrank ℝ E = 2*n)
    {f : X → E} (hc : ContinuousOn f (stage X (n+1))) (hf : SmallFibers (stage X (n+1)) f) :
    ∃ g : X → Target n, ContinuousOn g (stage X (n+1)) ∧ SmallFibers (stage X (n+1)) g := by
  let e : E ≃L[ℝ] Target n := ContinuousLinearEquiv.ofFinrankEq (hd.trans finrank_euclideanSpace_fin.symm)
  exact ⟨e ∘ f,e.continuous.comp_continuousOn hc,few_post hf e.injective⟩

theorem low_stage (n : ℕ) (hn : n < 3) :
    ∃ f : X → Target n, ContinuousOn f (stage X (n+1)) ∧ SmallFibers (stage X (n+1)) f := by
  have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hn' with rfl|rfl|rfl
  · exact ⟨fun _ => 0, continuousOn_const, vertices_finite.subset fun _ h => h.1⟩
  · obtain ⟨f,hf,hs,_⟩ := graph_stage (X := X)
    exact transfer_stage (by simp [Plane,Module.finrank_prod]) hf hs
  · let := labels_finite (X := X) 2
    let : TopologicalSpace (Labels X 2) := ⊥
    let : DiscreteTopology (Labels X 2) := ⟨rfl⟩
    obtain ⟨f,hf,hs,hv⟩ := graph_stage (X := X)
    let e := fun p : Plane => (p, (0 : Plane))
    have hi : Injective e := fun _ _ h => congrArg Prod.fst h
    have he : Continuous e := by unfold e; fun_prop
    have hch := hf.comp (chars_cont (X := X) (m := 2) |>.mono (t := rim (Labels X 2) 2)
      (fun _ h => ⟨trivial,sphere_subset_closedBall h.2⟩)) chars_rim
    obtain ⟨G,hG⟩ := disk_layer hv hch (fun _ h => ⟨_,chars_rim h,rfl⟩)
    rw [image_image] at hG
    obtain ⟨g,hg,hg',_⟩ := attach (he.comp_continuousOn hf) (few_post hs hi) hG
    exact transfer_stage (by simp [Plane,Module.finrank_prod]) hg hg'

end Assembly

end LocalCW

open LocalCW

theorem OMA.solution : type_of% @OMA.S_mo_413326.main := by
  intro n X _ _ _ _ h
  obtain ⟨f, hc, hf⟩ : ∃ f : X → Target n, ContinuousOn f (stage X (n+1)) ∧
      SmallFibers (stage X (n+1)) f :=
    if hn : 3 ≤ n then high_stage n hn else low_stage n (Nat.lt_of_not_ge hn)
  rw [stage_full h.2] at hc hf
  exact ⟨⟨f, continuousOn_univ.mp hc⟩, local_of_few hf⟩
