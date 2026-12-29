import OMAStatements.S_mo_294379_c2

namespace OMA.P_mo_294379_c2

open OMA.S_mo_294379_c2 Filter Topology

variable {W : Type} [LinearOrder W] [WellFoundedLT W] [Nonempty W]

def Cl (g : W → W) : Set W := {d | (∃ b, b < d) ∧ ∀ b < d, g b < d}

def Pos (E : Set W) : Prop := ∀ g : W → W, ∃ d ∈ E, d ∈ Cl g

theorem cl_countable (hb : ∀ s : Set W, s.Countable → ∃ a, ∀ x ∈ s, x < a)
    (G : ℕ → W → W) : ∃ h, ∀ d ∈ Cl h, ∀ n, d ∈ Cl (G n) := by
  have := fun b : W => hb (Set.range fun n => G n b) (Set.countable_range _)
  choose h hh using this
  exact ⟨h, fun d hd n => ⟨hd.1, fun b hbd => (hh b _ ⟨n, rfl⟩).trans (hd.2 b hbd)⟩⟩

theorem cl_diag (hc : ∀ a : W, (Set.Iic a).Countable)
    (hb : ∀ s : Set W, s.Countable → ∃ a, ∀ x ∈ s, x < a)
    (G : W → W → W) : ∃ h, ∀ d ∈ Cl h, ∀ a < d, d ∈ Cl (G a) := by
  have := fun c : W => hb ((fun p : W × W => G p.1 p.2) '' (Set.Iic c ×ˢ Set.Iic c))
    (((hc c).prod (hc c)).image _)
  choose h hh using this
  refine ⟨h, fun d hd a had => ⟨hd.1, fun b hbd => ?_⟩⟩
  exact (hh (max a b) _ ⟨(a, b), ⟨le_max_left _ _, le_max_right _ _⟩, rfl⟩).trans
    (hd.2 _ (max_lt had hbd))

theorem cl_nonempty (hc : ∀ a : W, (Set.Iic a).Countable)
    (hb : ∀ s : Set W, s.Countable → ∃ a, ∀ x ∈ s, x < a) (g : W → W) : ∃ d, d ∈ Cl g := by
  have := fun c : W => hb (insert c (g '' (Set.Iic c))) (((hc c).image _).insert _)
  choose h hh using this
  let u : ℕ → W := fun n => h^[n] (Classical.arbitrary W)
  have hu : ∀ n, u (n+1) = h (u n) := fun n => Function.iterate_succ_apply' _ _ _
  let U : Set W := {d | ∀ n, u n < d}
  have hU : U.Nonempty := by
    obtain ⟨a, ha⟩ := hb (Set.range u) (Set.countable_range _)
    exact ⟨a, fun n => ha _ ⟨n, rfl⟩⟩
  have hm : ∀ n, u n < wellFounded_lt.min U hU := wellFounded_lt.min_mem U hU
  refine ⟨wellFounded_lt.min U hU, ⟨u 0, hm 0⟩, fun b hbd => ?_⟩
  have : b ∉ U := fun h => wellFounded_lt.not_lt_min U h hbd
  simp only [U, Set.mem_ofPred_eq, not_forall, not_lt] at this
  obtain ⟨n, hn⟩ := this
  refine lt_trans ?_ (hm (n+1))
  rw [hu]
  exact hh _ _ (Set.mem_insert_of_mem _ ⟨b, hn, rfl⟩)

theorem pos_inter (hb : ∀ s : Set W, s.Countable → ∃ a, ∀ x ∈ s, x < a) {E : Set W}
    (hE : Pos E) (g : W → W) : Pos (E ∩ Cl g) := by
  intro g'
  obtain ⟨h, hh⟩ := cl_countable hb (fun n => if n = 0 then g else g')
  obtain ⟨d, hd, hd'⟩ := hE h
  exact ⟨d, ⟨hd, by simpa using hh d hd' 0⟩, by simpa using hh d hd' 1⟩

theorem fodor (hc : ∀ a : W, (Set.Iic a).Countable)
    (hb : ∀ s : Set W, s.Countable → ∃ a, ∀ x ∈ s, x < a) {E : Set W} (hE : Pos E)
    (r : W → W) (hr : ∀ d ∈ E, (∃ b, b < d) → r d < d) : ∃ c, Pos {d | d ∈ E ∧ r d = c} := by
  by_contra H
  simp only [Pos, not_exists, not_forall, not_and] at H
  choose G hG using H
  obtain ⟨h, hh⟩ := cl_diag hc hb G
  obtain ⟨d, hd, hd'⟩ := hE h
  exact hG (r d) d ⟨hd, rfl⟩ (hh d hd' _ (hr d hd hd'.1))

theorem pos_part (hb : ∀ s : Set W, s.Countable → ∃ a, ∀ x ∈ s, x < a) {E : Set W}
    (hE : Pos E) (r : W → ℕ) : ∃ c, Pos {d | d ∈ E ∧ r d = c} := by
  by_contra H
  simp only [Pos, not_exists, not_forall, not_and] at H
  choose G hG using H
  obtain ⟨h, hh⟩ := cl_countable hb G
  obtain ⟨d, hd, hd'⟩ := hE h
  exact hG (r d) d ⟨hd, rfl⟩ (hh d hd' _)

theorem recur (a : Set W → W → W) (E : Set W) :
    ∃ g : W → W, ∀ b, g b = a {d | d ∈ E ∩ Cl g ∧ d ≤ b} b := by
  let F : ∀ b : W, (∀ c, c < b → W) → W := fun b ih =>
    a {d | ∃ hd : d ≤ b, d ∈ E ∧ (∃ c, c < d) ∧ ∀ c (h : c < d), ih c (h.trans_le hd) < d} b
  refine ⟨wellFounded_lt.fix F, fun b => ?_⟩
  rw [WellFounded.fix_eq]
  show a _ b = a _ b
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Cl]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h2, h3, h4⟩, h1⟩
  · rintro ⟨⟨h2, h3, h4⟩, h1⟩; exact ⟨h1, h2, h3, h4⟩

/-- one point added to the discrete `W` -/
def X (W : Type) : Type := Option W

instance : TopologicalSpace (X W) where
  IsOpen U := (none : Option W) ∈ U → ∃ g : W → W, ∀ d ∈ Cl g, (some d : Option W) ∈ U
  isOpen_univ := fun _ => ⟨id, fun _ _ => trivial⟩
  isOpen_inter := by
    rintro s t hs ht ⟨h1, h2⟩
    obtain ⟨g, hg⟩ := hs h1
    obtain ⟨g', hg'⟩ := ht h2
    refine ⟨fun b => max (g b) (g' b), fun d hd => ⟨hg d ⟨hd.1, fun b hb => ?_⟩,
      hg' d ⟨hd.1, fun b hb => ?_⟩⟩⟩
    · exact (le_max_left _ _).trans_lt (hd.2 b hb)
    · exact (le_max_right _ _).trans_lt (hd.2 b hb)
  isOpen_sUnion := by
    rintro s hs ⟨t, ht, h⟩
    obtain ⟨g, hg⟩ := hs t ht h
    exact ⟨g, fun d hd => ⟨t, ht, hg d hd⟩⟩

theorem open_iff (U : Set (X W)) : IsOpen U ↔
    ((none : Option W) ∈ U → ∃ g : W → W, ∀ d ∈ Cl g, (some d : Option W) ∈ U) := Iff.rfl

theorem usc_iff (hb : ∀ s : Set W, s.Countable → ∃ a, ∀ x ∈ s, x < a) (f : X W → ℝ) :
    UpperSemicontinuous f ↔ ∃ g : W → W, ∀ d ∈ Cl g, f (some d) ≤ f none := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  constructor
  · intro h
    have : ∀ n : ℕ, ∃ g : W → W, ∀ d ∈ Cl g, f (some d) < f none + 1 / (n + 1) := by
      intro n
      refine (open_iff _).1 (h (f none + 1 / (n + 1))) ?_
      show f none < _
      have : (0:ℝ) < 1 / (n+1) := by positivity
      linarith
    choose G hG using this
    obtain ⟨g, hg⟩ := cl_countable hb G
    refine ⟨g, fun d hd => le_of_forall_pos_lt_add fun e he => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
    have := hG n d (hg d hd n)
    linarith
  · rintro ⟨g, hg⟩ y
    rw [open_iff]
    intro h
    exact ⟨g, fun d hd => (hg d hd).trans_lt h⟩

theorem clopen_of_not_mem {K : Set (X W)} (hK : IsClosed K) (h : (none : Option W) ∉ K) :
    IsClopen K := ⟨hK, (open_iff _).2 fun h' => absurd h' h⟩

theorem closed_single (hb : ∀ s : Set W, s.Countable → ∃ a, ∀ x ∈ s, x < a) (x : X W) :
    IsClosed ({x} : Set (X W)) := by
  rw [← isOpen_compl_iff, open_iff]
  intro h
  rcases x with _ | c
  · exact absurd rfl h
  · obtain ⟨a, ha⟩ := hb {c} (Set.countable_singleton _)
    refine ⟨fun _ => a, fun d hd h' => ?_⟩
    obtain ⟨b, hb'⟩ := hd.1
    have h1 := (ha c rfl).trans (hd.2 b hb')
    have : d = c := Option.some.inj h'
    exact absurd h1 (by rw [this]; exact lt_irrefl _)

theorem t35 (hb : ∀ s : Set W, s.Countable → ∃ a, ∀ x ∈ s, x < a) : T35Space (X W) := by
  have : T1Space (X W) := ⟨closed_single hb⟩
  have : CompletelyRegularSpace (X W) := by
    refine ⟨fun x K hK hx => ?_⟩
    obtain ⟨V, hV, hxV, hVK⟩ : ∃ V : Set (X W), IsClopen V ∧ x ∈ V ∧ Disjoint V K := by
      rcases x with _ | c
      · exact ⟨Kᶜ, (clopen_of_not_mem hK hx).compl, hx, disjoint_compl_left⟩
      · exact ⟨{some c}, clopen_of_not_mem (closed_single hb _) (by intro h; cases h), rfl,
          Set.disjoint_singleton_left.2 hx⟩
    classical
    refine ⟨V.piecewise (fun _ => 0) (fun _ => 1), ?_, ?_, ?_⟩
    · refine continuous_const.piecewise ?_ continuous_const
      intro a ha
      rw [hV.frontier_eq] at ha
      exact ha.elim
    · exact Set.piecewise_eq_of_mem _ _ _ hxV
    · intro y hy
      exact Set.piecewise_eq_of_notMem _ _ _ (fun h => Set.disjoint_left.1 hVK h hy)
  exact {}


/-- a continuous function on the function space is determined near a point by countably many
coordinates -/
theorem countable_det {Y : Type} [TopologicalSpace Y] {R : Set ℝ} (G : USC Y R → ℝ)
    (hG : Continuous G) (y : USC Y R) :
    ∃ A : Set Y, A.Countable ∧ ∀ y' : USC Y R, (∀ x ∈ A, y'.1 x = y.1 x) → G y' = G y := by
  have key : ∀ n : ℕ, ∃ F : Set Y, F.Finite ∧ ∀ y' : USC Y R, (∀ x ∈ F, y'.1 x = y.1 x) →
      |G y' - G y| < 1 / (n + 1) := by
    intro n
    have h1 : {y' : USC Y R | |G y' - G y| < 1 / ((n:ℝ) + 1)} ∈ 𝓝 y := by
      have hp : (0:ℝ) < 1 / (n + 1) := by positivity
      have := hG.continuousAt (x := y) (Metric.ball_mem_nhds _ hp)
      simpa [Metric.ball, Real.dist_eq] using this
    rw [nhds_subtype_eq_comap, mem_comap] at h1
    obtain ⟨t, ht, hts⟩ := h1
    rw [nhds_pi, Filter.mem_pi] at ht
    obtain ⟨I, hI, u, hu, hut⟩ := ht
    refine ⟨I, hI, fun y' hy' => hts (hut ?_)⟩
    intro x hx
    rw [hy' x hx]
    exact mem_of_mem_nhds (hu x)
  choose F hF hF' using key
  refine ⟨⋃ n, F n, Set.countable_iUnion fun n => (hF n).countable, fun y' hy' => ?_⟩
  by_contra hne
  have : 0 < |G y' - G y| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt this
  exact absurd (hF' n y' fun x hx => hy' x (Set.mem_iUnion.2 ⟨n, hx⟩)) (not_lt.2 hn.le)

/-- the test functions -/
noncomputable def yf (B : Set W) (e : ℝ) : X W → ℝ := by
  classical
  exact fun x => match x with
    | none => 1 / 2
    | some d => if d ∈ B then 1 / 2 + e else 1 / 2

theorem yf_none (B : Set W) (e : ℝ) : yf B e none = 1 / 2 := rfl
theorem yf_mem {B : Set W} (e : ℝ) {d : W} (h : d ∈ B) : yf B e (some d) = 1 / 2 + e := by
  simp [yf, h]
theorem yf_not_mem {B : Set W} (e : ℝ) {d : W} (h : d ∉ B) : yf B e (some d) = 1 / 2 := by
  simp [yf, h]

theorem yf_usc (hb : ∀ s : Set W, s.Countable → ∃ a, ∀ x ∈ s, x < a) {R : Set ℝ}
    (hR : Set.Icc 0 1 ⊆ R) (B : Set W) (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1 / 2) (b : W)
    (hB : ∀ d ∈ B, d ≤ b) : UpperSemicontinuous (yf B e) ∧ ∀ x, yf B e x ∈ R := by
  constructor
  · rw [usc_iff hb]
    obtain ⟨a, ha⟩ := hb {b} (Set.countable_singleton _)
    refine ⟨fun _ => a, fun d hd => ?_⟩
    obtain ⟨c, hc⟩ := hd.1
    rw [yf_not_mem, yf_none]
    intro h
    exact absurd ((ha b rfl).trans (hd.2 c hc)) (not_lt.2 (hB d h))
  · intro x
    apply hR
    rcases x with _ | d
    · rw [yf_none]; constructor <;> norm_num
    · by_cases h : d ∈ B
      · rw [yf_mem e h]; constructor <;> linarith
      · rw [yf_not_mem e h]; constructor <;> norm_num

theorem not_hom (hc : ∀ a : W, (Set.Iic a).Countable)
    (hb : ∀ s : Set W, s.Countable → ∃ a, ∀ x ∈ s, x < a) {R : Set ℝ}
    (hR : Set.Icc 0 1 ⊆ R) : ¬ Homogeneous (USC (X W) R) := by
  classical
  intro H
  let w0 : W := Classical.arbitrary W
  let f1 : USC (X W) R := ⟨yf ∅ 0, yf_usc hb hR ∅ 0 le_rfl (by norm_num) w0 (by simp)⟩
  have hf2 : UpperSemicontinuous (fun x : X W => match x with | none => (1:ℝ)/2 | some _ => 0) ∧
      ∀ x : X W, (match x with | none => (1:ℝ)/2 | some _ => 0) ∈ R := by
    constructor
    · rw [usc_iff hb]; exact ⟨id, fun d _ => by norm_num⟩
    · intro x; apply hR; rcases x with _ | d <;> constructor <;> norm_num
  let f2 : USC (X W) R := ⟨_, hf2⟩
  obtain ⟨φ, hφ⟩ := H f1 f2
  have hcont : ∀ x : X W, Continuous fun y : USC (X W) R => (φ y).1 x := fun x =>
    (continuous_apply x).comp (continuous_subtype_val.comp φ.continuous)
  -- step A
  have stepA : ∀ d : W, ∃ (r : W) (n : ℕ), ((∃ b, b < d) → r < d) ∧
      ∀ (B : Set W) (h : UpperSemicontinuous (yf B (1/(n+2))) ∧ ∀ x, yf B (1/(n+2)) x ∈ R),
        (∀ c ∈ B, r < c ∧ c ≤ d) → (φ ⟨_, h⟩).1 (some d) < (φ ⟨_, h⟩).1 none := by
    intro d
    have h1 : {y : USC (X W) R | (φ y).1 (some d) < (φ y).1 none} ∈ 𝓝 f1 := by
      refine (isOpen_lt (hcont _) (hcont _)).mem_nhds ?_
      show (φ f1).1 (some d) < (φ f1).1 none
      rw [hφ]
      show (0:ℝ) < 1/2
      norm_num
    rw [nhds_subtype_eq_comap, mem_comap] at h1
    obtain ⟨t, ht, hts⟩ := h1
    rw [nhds_pi, Filter.mem_pi] at ht
    obtain ⟨I, hI, u, hu, hut⟩ := ht
    have hf1 : ∀ x, f1.1 x = 1/2 := by
      intro x; rcases x with _ | c
      · rfl
      · exact yf_not_mem _ (by simp)
    -- the neighbourhood at the coordinate d
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (1/2 + 1/((n:ℝ)+2)) ∈ u (some d) := by
      have h2 : u (some d) ∈ 𝓝 (1/2 : ℝ) := (hf1 (some d)) ▸ hu (some d)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h2
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨n, hball ?_⟩
      have h3 : 1/((n:ℝ)+2) < 1/((n:ℝ)+1) := by
        apply one_div_lt_one_div_of_lt <;> [positivity; linarith]
      have h4 : 0 < 1/((n:ℝ)+2) := by positivity
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos h4]
      linarith
    -- the largest element of I below d
    obtain ⟨r, hr, hr'⟩ : ∃ r : W, ((∃ b, b < d) → r < d) ∧
        ∀ c : W, (some c : X W) ∈ I → c < d → c ≤ r := by
      have hfin : {c : W | (some c : X W) ∈ I ∧ c < d}.Finite :=
        (hI.preimage (f := fun c : W => (some c : X W))
          (fun a _ b _ h => Option.some.inj h)).subset fun c hc => hc.1
      by_cases hne : {c : W | (some c : X W) ∈ I ∧ c < d}.Nonempty
      · obtain ⟨r, hr, hr'⟩ := hfin.exists_maximal hne
        refine ⟨r, fun _ => hr.2, fun c h1 h2 => ?_⟩
        rcases le_total c r with h | h
        · exact h
        · exact hr' ⟨h1, h2⟩ h
      · by_cases hbd : ∃ b, b < d
        · exact ⟨hbd.choose, fun _ => hbd.choose_spec, fun c h1 h2 => absurd ⟨c, h1, h2⟩ hne⟩
        · exact ⟨d, fun h => absurd h hbd, fun c h1 h2 => absurd ⟨c, h1, h2⟩ hne⟩
    refine ⟨r, n, hr, fun B h hB => ?_⟩
    refine hts (a := ⟨_, h⟩) (hut ?_)
    intro x hx
    show yf B _ x ∈ u x
    have hbase : yf B (1/((n:ℝ)+2)) x = 1/2 → yf B (1/((n:ℝ)+2)) x ∈ u x := by
      intro h
      rw [h, ← hf1 x]; exact mem_of_mem_nhds (hu x)
    rcases x with _ | c
    · exact hbase rfl
    · by_cases hcB : c ∈ B
      · rcases (hB c hcB).2.lt_or_eq with h | h
        · exact absurd (hr' c hx h) (not_le.2 (hB c hcB).1)
        · subst h
          rw [yf_mem _ hcB]; exact hn
      · exact hbase (yf_not_mem _ hcB)
  choose r n hr hA using stepA
  have huniv : Pos (Set.univ : Set W) := fun g => by
    obtain ⟨d, hd⟩ := cl_nonempty hc hb g
    exact ⟨d, trivial, hd⟩
  obtain ⟨c0, hE1⟩ := fodor hc hb huniv r fun d _ => hr d
  obtain ⟨k, hE2⟩ := pos_part hb hE1 n
  obtain ⟨c1, hc1⟩ := hb {c0} (Set.countable_singleton _)
  have hE3 := pos_inter hb hE2 (fun _ => c1)
  set E := {d | d ∈ {d | d ∈ (Set.univ : Set W) ∧ r d = c0} ∧ n d = k} ∩ Cl (fun _ => c1) with hE
  have hEr : ∀ d ∈ E, r d = c0 ∧ n d = k ∧ c0 < d := by
    rintro d ⟨⟨⟨_, h1⟩, h2⟩, h3⟩
    obtain ⟨b, hbd⟩ := h3.1
    exact ⟨h1, h2, (hc1 c0 rfl).trans (h3.2 b hbd)⟩
  let e : ℝ := 1/((k:ℝ)+2)
  have he : 0 < e := by positivity
  have he' : e ≤ 1/2 := by
    apply one_div_le_one_div_of_le <;> [norm_num; linarith [Nat.cast_nonneg (α := ℝ) k]]
  -- local determination
  have stepB : ∀ (B : Set W) (b : W), ∃ a : W, b ≤ a ∧
      ∀ (h : UpperSemicontinuous (yf B e) ∧ ∀ x, yf B e x ∈ R) (y' : USC (X W) R),
      y'.1 none = 1/2 → (∀ c ≤ a, y'.1 (some c) = yf B e (some c)) →
      (φ y').1 (some b) = (φ ⟨_, h⟩).1 (some b) ∧ (φ y').1 none = (φ ⟨_, h⟩).1 none := by
    intro B b
    by_cases h : UpperSemicontinuous (yf B e) ∧ ∀ x, yf B e x ∈ R
    · obtain ⟨A, hAc, hA'⟩ := countable_det _ (hcont (some b)) ⟨_, h⟩
      obtain ⟨A2, hAc2, hA2'⟩ := countable_det _ (hcont none) ⟨_, h⟩
      obtain ⟨a, ha⟩ := hb (insert b ((fun c : W => (some c : X W)) ⁻¹' (A ∪ A2)))
        (((hAc.union hAc2).preimage (fun a b h => Option.some.inj h)).insert _)
      refine ⟨a, (ha b (Set.mem_insert _ _)).le, fun _ y' h1 h2 => ⟨hA' y' ?_, hA2' y' ?_⟩⟩
      · intro x hx
        rcases x with _ | c
        · exact h1
        · exact h2 c (ha c (Set.mem_insert_of_mem _ (Or.inl hx))).le
      · intro x hx
        rcases x with _ | c
        · exact h1
        · exact h2 c (ha c (Set.mem_insert_of_mem _ (Or.inr hx))).le
    · exact ⟨b, le_rfl, fun h' => absurd h' h⟩
  choose a hab ha using stepB
  obtain ⟨g, hg⟩ := recur a E
  let P : Set W := E ∩ Cl g
  have hP : Pos P := pos_inter hb hE3 g
  let T : W → Set W := fun b => {d | d ∈ P ∧ d ≤ b}
  have hT : ∀ b, UpperSemicontinuous (yf (T b) e) ∧ ∀ x, yf (T b) e x ∈ R := fun b =>
    yf_usc hb hR _ e he.le he' b fun d hd => hd.2
  let y : W → USC (X W) R := fun b => ⟨_, hT b⟩
  have hyn : ∀ b, (y b).1 none = 1/2 := fun b => rfl
  have hy1 : ∀ b d, d ∈ P → d ≤ b → (y b).1 (some d) = 1/2 + e := fun b d h1 h2 =>
    yf_mem _ ⟨h1, h2⟩
  have hy2 : ∀ b d, d ∉ P → (y b).1 (some d) = 1/2 := fun b d h1 =>
    yf_not_mem _ fun h => h1 h.1
  have hy3 : ∀ b d, b < d → (y b).1 (some d) = 1/2 := fun b d h1 =>
    yf_not_mem _ fun h => absurd h.2 (not_le.2 h1)
  -- stability
  have stab : ∀ b b', b ≤ b' → (φ (y b')).1 (some b) = (φ (y b)).1 (some b) ∧
      (φ (y b')).1 none = (φ (y b)).1 none := by
    intro b b' hbb
    refine ha (T b) b (hT b) (y b') rfl fun c hca => ?_
    show (y b').1 (some c) = (y b).1 (some c)
    by_cases hcP : c ∈ P
    · have hcb : c ≤ b := by
        by_contra hlt
        have := hcP.2.2 b (not_le.1 hlt)
        rw [hg b] at this
        exact absurd this (not_lt.2 hca)
      rw [hy1 b' c hcP (hcb.trans hbb), hy1 b c hcP hcb]
    · rw [hy2 b' c hcP, hy2 b c hcP]
  let v : ℝ := (φ (y w0)).1 none
  have hv : ∀ b, (φ (y b)).1 none = v := by
    intro b
    rcases le_total b w0 with h | h
    · exact ((stab b w0 h).2).symm
    · exact (stab w0 b h).2
  -- the limit function
  let wf : X W → ℝ := fun x => match x with
    | none => v
    | some d => (φ (y d)).1 (some d)
  have hwR : ∀ x, wf x ∈ R := by
    intro x
    rcases x with _ | d
    · exact (φ (y w0)).2.2 _
    · exact (φ (y d)).2.2 _
  have hwU : UpperSemicontinuous wf := by
    rw [usc_iff hb]
    have := fun b => (usc_iff hb _).1 (φ (y b)).2.1
    choose G hG using this
    obtain ⟨h, hh⟩ := cl_diag hc hb G
    refine ⟨h, fun d hd => ?_⟩
    show (φ (y d)).1 (some d) ≤ v
    by_cases hdP : d ∈ P
    · obtain ⟨h1, h2, h3⟩ := hEr d hdP.1
      have := hA d (T d) (by rw [h2]; exact hT d)
        (fun c hcT => ⟨by rw [h1]; exact (hEr c hcT.1.1).2.2, hcT.2⟩)
      have h4 : (φ (y d)).1 (some d) < (φ (y d)).1 none := by
        subst h2
        exact this
      rw [hv] at h4
      exact h4.le
    · have : Nonempty (Set.Iio d) := ⟨⟨hd.1.choose, hd.1.choose_spec⟩⟩
      have hlim : Tendsto (fun b : Set.Iio d => y b.1) atTop (𝓝 (y d)) := by
        rw [tendsto_subtype_rng, tendsto_pi_nhds]
        intro x
        rcases x with _ | c
        · exact tendsto_const_nhds
        · by_cases hcP : c ∈ P
          · rcases lt_trichotomy c d with hcd | hcd | hcd
            · refine tendsto_const_nhds.congr' ?_
              filter_upwards [eventually_ge_atTop (⟨c, hcd⟩ : Set.Iio d)] with b hb
              rw [hy1 d c hcP hcd.le, hy1 b.1 c hcP hb]
            · exact absurd (hcd ▸ hcP) hdP
            · refine tendsto_const_nhds.congr fun b => ?_
              rw [hy3 d c hcd, hy3 b.1 c (lt_trans b.2 hcd)]
          · refine tendsto_const_nhds.congr fun b => ?_
            rw [hy2 d c hcP, hy2 b.1 c hcP]
      refine le_of_tendsto' (((hcont (some d)).tendsto (y d)).comp hlim) fun b => ?_
      have := hG b.1 d (hh d hd b.1 b.2)
      rw [hv] at this
      exact this
  let w : USC (X W) R := ⟨wf, hwU, hwR⟩
  have hlim : Tendsto (fun b => φ (y b)) atTop (𝓝 w) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro x
    rcases x with _ | d
    · exact tendsto_const_nhds.congr fun b => (hv b).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop d] with b hb
      exact (stab d b hb).1.symm
  have hlim2 : Tendsto y atTop (𝓝 (φ.symm w)) := by
    have := (φ.symm.continuous.tendsto w).comp hlim
    simpa [Function.comp_def] using this
  rw [tendsto_subtype_rng, tendsto_pi_nhds] at hlim2
  have hz0 : (φ.symm w).1 none = 1/2 :=
    tendsto_nhds_unique (hlim2 none) (tendsto_const_nhds.congr fun b => (hyn b).symm)
  obtain ⟨g', hg'⟩ := (usc_iff hb _).1 (φ.symm w).2.1
  obtain ⟨d, hdP, hd⟩ := hP g'
  have hz1 : (φ.symm w).1 (some d) = 1/2 + e := by
    refine tendsto_nhds_unique (hlim2 (some d)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop d] with b hb
    exact (hy1 b d hdP hb).symm
  have := hg' d hd
  rw [hz0, hz1] at this
  linarith

theorem second (Y : Type) [TopologicalSpace Y] [T35Space Y] [TopologicalSpace.SeparableSpace Y]
    [Uncountable Y] : ¬ Homogeneous (USC Y (Set.Icc 0 1)) := by
  classical
  intro H
  let o : USC Y (Set.Icc 0 1) := ⟨fun _ => 1, upperSemicontinuous_const, fun _ => by simp⟩
  let z : USC Y (Set.Icc 0 1) := ⟨fun _ => 0, upperSemicontinuous_const, fun _ => by simp⟩
  obtain ⟨φ, hφ⟩ := H z o
  have hcont : ∀ x : Y, Continuous fun y : USC Y (Set.Icc 0 1) => (φ y).1 x := fun x =>
    (continuous_apply x).comp (continuous_subtype_val.comp φ.continuous)
  obtain ⟨A, hAc, hAd⟩ := TopologicalSpace.exists_countable_dense Y
  choose B hB hB' using fun x => countable_det _ (hcont x) z
  have hC : (⋃ x ∈ A, B x).Countable := hAc.biUnion fun x _ => hB x
  obtain ⟨p, hp⟩ : ∃ p, p ∉ ⋃ x ∈ A, B x := by
    by_contra h
    push Not at h
    exact Set.not_countable_univ (hC.mono fun x _ => h x)
  let q : USC Y (Set.Icc 0 1) := ⟨Set.indicator {p} fun _ => 1,
    isClosed_singleton.upperSemicontinuous_indicator zero_le_one, fun x => by
      by_cases h : x = p <;> simp [h]⟩
  have h1 : ∀ x ∈ A, (φ q).1 x = 1 := by
    intro x hx
    have := hB' x q fun c hc => ?_
    · refine Eq.trans this ?_
      show (φ z).1 x = 1
      rw [hφ]
    · have hne : c ≠ p := fun h => hp (h ▸ Set.mem_biUnion hx hc)
      show Set.indicator {p} (fun _ => (1:ℝ)) c = 0
      simp [hne]
  have h2 : φ q = o := by
    apply Subtype.ext
    funext x
    refine le_antisymm ((φ q).2.2 x).2 ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hc, hcA⟩ := hAd.inter_open_nonempty _
      (upperSemicontinuous_iff_isOpen_preimage.1 (φ q).2.1 1) ⟨x, hlt⟩
    have h3 : (φ q).1 c < 1 := hc
    rw [h1 c hcA] at h3
    exact lt_irrefl _ h3
  have h3 : q = z := φ.injective (h2.trans hφ.symm)
  have h4 := congrFun (congrArg Subtype.val h3) p
  have h5 : Set.indicator {p} (fun _ => (1:ℝ)) p = 0 := h4
  simp at h5

end OMA.P_mo_294379_c2

open OMA.P_mo_294379_c2 Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_294379_c2.main := by
  refine ⟨?_, fun Y _ _ _ _ => second Y⟩
  let W : Type := (Cardinal.aleph 1).ord.ToType
  have hW : #W = Cardinal.aleph 1 := Cardinal.mk_ord_toType _
  have hne : Nonempty W := by
    rw [← Cardinal.mk_ne_zero_iff, hW]; exact (Cardinal.aleph_pos 1).ne'
  have hc' : ∀ a : W, (Set.Iio a).Countable := fun a => by
    rw [Cardinal.countable_iff_lt_aleph_one]
    exact Cardinal.mk_Iio_toType_ord_lt a
  have hc : ∀ a : W, (Set.Iic a).Countable := fun a => by
    rw [← Set.Iio_insert]; exact (hc' a).insert _
  have hb : ∀ s : Set W, s.Countable → ∃ a, ∀ x ∈ s, x < a := by
    intro s hs
    by_contra h
    push Not at h
    have h1 : (Set.univ : Set W).Countable := by
      refine (hs.biUnion fun x _ => hc x).mono fun a _ => ?_
      obtain ⟨x, hx, hxa⟩ := h a
      exact Set.mem_biUnion hx hxa
    rw [Cardinal.countable_iff_lt_aleph_one, Cardinal.mk_univ, hW] at h1
    exact lt_irrefl _ h1
  exact ⟨X W, inferInstance, t35 hb, not_hom hc hb (Set.subset_univ _),
    not_hom hc hb (fun x hx => hx.1), not_hom hc hb subset_rfl⟩
