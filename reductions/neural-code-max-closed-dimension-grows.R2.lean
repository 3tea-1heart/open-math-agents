import OMAStatements.S_neural_code_max_closed_dimension_grows

-- Credit: @Alex-Bouchet
/-!
Jeffs, arXiv:2111.01010, Conjecture 6.2 (closed case, n ≥ 2).

For the intersection-complete case see Cruz, Giusti, Itskov and Kronholm,
arXiv:1609.03502, Section 5.5, and Jeffs, arXiv:1909.13406, Theorem 1.9.
Here a single polytope of complement indicators is pulled back under
coordinate differences, eliminating one coordinate. The same construction
realizes the simplex boundary, where Helly gives the reverse inequality.

We also treat codes covered by two words, first forcing their intersection
by connectedness, then constructing a planar realization. Of the remaining
codes only those attaining a new maximum with the fewest words are needed.
The open steps distinguish missing intersections of maximal words from
missing intersections that always involve a nonmaximal word.
-/

namespace OMA.R_neural_code_max_closed_dimension_grows_R2

open OMA.S_neural_code_max_closed_dimension_grows

/-- Under strict convex mixing the zero set is the intersection of the two zero sets. -/
lemma zeroHull (n : ℕ) (C : Set (Finset (Fin n)))
    (h : ∀ a ∈ C, ∀ b ∈ C, a ∩ b ∈ C) :
    Convex ℝ {y : Fin n → ℝ | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∃ s ∈ C, ∀ i, y i = 0 ↔ i ∈ s} := by
  apply convex_iff_forall_pos.mpr
  rintro x ⟨hx, s, hs, xs⟩ y ⟨hy, t, ht, yt⟩ a b ha hb hab
  refine ⟨fun i => ?_, s ∩ t, h s hs t ht, fun i => ?_⟩
  · change 0 ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ 1
    refine ⟨add_nonneg (mul_nonneg ha.le (hx i).1) (mul_nonneg hb.le (hy i).1), ?_⟩
    exact (add_le_add (mul_le_of_le_one_right ha.le (hx i).2)
      (mul_le_of_le_one_right hb.le (hy i).2)).trans hab.le
  · change a * x i + b * y i = 0 ↔ i ∈ s ∩ t
    rw [Finset.mem_inter, ← xs i, ← yt i,
      add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (hx i).1) (mul_nonneg hb.le (hy i).1)]
    simp [mul_eq_zero, ha.ne', hb.ne']

lemma meetBound (m : ℕ) (hm : 0 < m) (C : Set (Finset (Fin (m + 1))))
    (he : ∅ ∈ C) (h : ∀ a ∈ C, ∀ b ∈ C, a ∩ b ∈ C) : RealizableIn C m := by
  classical
  let v (s : Finset (Fin (m + 1))) (j : Fin (m + 1)) : ℝ := if j ∈ s then 0 else 1
  let K := convexHull ℝ (v '' C)
  have closed : IsClosed K := ((Set.toFinite C).image v).isClosed_convexHull ℝ
  have good : K ⊆ {y : Fin (m + 1) → ℝ |
      (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∃ s ∈ C, ∀ i, y i = 0 ↔ i ∈ s} := by
    refine convexHull_min ?_ (zeroHull _ C h)
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨fun i => ?_, s, hs, fun i => ?_⟩ <;> by_cases hi : i ∈ s <;> simp [v, hi]
  let P : Fin (m + 1) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
    Fin.cases 0 (fun j => (EuclideanSpace.proj j).toLinearMap)
  let L (i : Fin (m + 1)) := LinearMap.pi fun j => P j - P i
  let U (i : Fin (m + 1)) := L i ⁻¹' K
  have bounds (x) (i) (hi : x ∈ U i) (j) :
      0 ≤ P j x - P i x ∧ P j x - P i x ≤ 1 := (good hi).1 j
  refine ⟨U, ?_, fun i => ⟨closed.preimage (L i).continuous_of_finiteDimensional,
    (convex_convexHull ℝ _).linear_preimage (L i)⟩⟩
  intro s
  constructor
  · intro hs
    by_cases h0 : s = ∅
    · subst s
      let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m => (2 : ℝ))
      refine ⟨x, fun i => iff_of_false ?_ (Finset.notMem_empty _)⟩
      intro hi
      have lo := (bounds x i hi 0).1
      have up := (bounds x i hi (Fin.succ ⟨0, hm⟩)).2
      change 0 ≤ (0 : ℝ) - P i x at lo
      change (2 : ℝ) - P i x ≤ 1 at up
      linarith
    obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    let x : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun j : Fin m => v s j.succ - v s 0)
    have px (j) : P j x = v s j - v s 0 := by
      cases j using Fin.cases with
      | zero => exact (sub_self _).symm
      | succ j => rfl
    refine ⟨x, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · by_contra hn
      have lo := (bounds x i hi k).1
      rw [px, px] at lo
      simp only [v, if_pos hk, if_neg hn] at lo
      linarith
    · have eq : L i x = v s := by
        funext j
        change P j x - P i x = v s j
        rw [px, px, show v s i = 0 by simp [v, hi]]
        ring
      change L i x ∈ K
      rw [eq]
      exact subset_convexHull ℝ _ ⟨s, hs, rfl⟩
  · rintro ⟨x, hx⟩
    by_cases h0 : s = ∅
    · rwa [h0]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have ui := (hx i).mpr hi
    obtain ⟨t, ht, hzero⟩ := (good ui).2
    have eq : s = t := by
      ext j
      rw [← hx j, ← hzero j]
      change x ∈ U j ↔ P j x - P i x = 0
      constructor
      · intro uj
        exact le_antisymm (sub_nonpos.mpr (sub_nonneg.mp (bounds x j uj i).1))
          (bounds x i ui j).1
      · intro hz
        have same : L j x = L i x := by
          funext k
          change P k x - P j x = P k x - P i x
          rw [sub_eq_zero.mp hz]
        exact (show L j x ∈ K by rw [same]; exact ui)
    rwa [eq]

/-- Every proper subfamily of the boundary code intersects, while the whole family does not. -/
lemma boundaryDim (n : ℕ) (hn : 0 < n) :
    IsLeast {d | RealizableIn {s : Finset (Fin (n + 1)) | s ≠ Finset.univ} d} n := by
  constructor
  · refine meetBound n hn _ (Ne.symm (Finset.univ_nonempty.ne_empty)) ?_
    intro a ha b _ hab
    apply ha
    apply Finset.eq_univ_of_forall
    intro i
    exact Finset.inter_subset_left (s₂ := b) (by rw [hab]; exact Finset.mem_univ i)
  · rintro d ⟨U, hu, hg⟩
    by_contra! hlt
    have small (I : Finset (Fin (n + 1))) (_ : I ⊆ Finset.univ)
        (hi : I.card ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1) :
        (⋂ i ∈ I, U i).Nonempty := by
      have proper : I ≠ Finset.univ := by
        intro heq
        rw [heq, Finset.card_univ, Fintype.card_fin, finrank_euclideanSpace_fin] at hi
        omega
      obtain ⟨x, hx⟩ := (hu I).mp proper
      exact ⟨x, Set.mem_iInter₂.mpr fun i h => (hx i).mpr h⟩
    obtain ⟨x, hx⟩ := Convex.helly_theorem' (fun i _ => (hg i).2) small
    exact (hu Finset.univ).mpr ⟨x, fun i => ⟨fun _ => Finset.mem_univ _,
      fun h => Set.mem_iInter₂.mp hx i h⟩⟩ rfl

/-- Pull back along a linear retraction to pad a realization with extra coordinates. -/
lemma pad {n d e : ℕ} {C : Set (Finset (Fin n))} (h : RealizableIn C d) (hle : d ≤ e) :
    RealizableIn C e := by
  obtain ⟨U, hu, hg⟩ := h
  have cmp : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin e)) := by
    simpa only [finrank_euclideanSpace_fin] using hle
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp cmp
  obtain ⟨g, hg'⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨fun i => g ⁻¹' U i, ?_, fun i => ⟨(hg i).1.preimage g.continuous_of_finiteDimensional,
    (hg i).2.linear_preimage g⟩⟩
  intro s
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := (hu s).mp hs
    refine ⟨f x, fun i => ?_⟩
    change (g.comp f) x ∈ U i ↔ i ∈ s
    rw [hg']
    exact hx i
  · rintro ⟨x, hx⟩
    exact (hu s).mpr ⟨g x, hx⟩

lemma leastDim {n : ℕ} {C : Set (Finset (Fin n))} (h : ∃ k, RealizableIn C k) :
    ∃ d, IsLeast {k | RealizableIn C k} d := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hk => Nat.find_min' h hk⟩

/-- At each fixed size select a maximizer, breaking ties in favor of fewer words. -/
lemma extremal {n : ℕ} {A : Set (Finset (Fin n))} {a : ℕ}
    (ha : ∅ ∈ A) (hla : IsLeast {k | RealizableIn A k} a) :
    ∃ (C : Set (Finset (Fin n))) (d : ℕ), ∅ ∈ C ∧ IsLeast {k | RealizableIn C k} d ∧
      (∀ B : Set (Finset (Fin n)), ∅ ∈ B → ∀ b : ℕ, IsLeast {k | RealizableIn B k} b → b ≤ d) ∧
      (∀ B : Set (Finset (Fin n)), ∅ ∈ B → B.ncard < C.ncard →
        (∃ k, RealizableIn B k) → RealizableIn B (d - 1)) := by
  let S : Set (Set (Finset (Fin n)) × ℕ) :=
    {p | ∅ ∈ p.1 ∧ IsLeast {k | RealizableIn p.1 k} p.2}
  have fin : S.Finite := by
    refine Set.Finite.of_finite_image (Set.toFinite (Prod.fst '' S)) ?_
    rintro ⟨B, b⟩ ⟨_, hb⟩ ⟨D, e⟩ ⟨_, he⟩ (eq : B = D)
    subst D
    exact Prod.ext rfl (hb.unique he)
  obtain ⟨p, hp, top⟩ := Set.exists_max_image S Prod.snd fin ⟨(A,a), ha, hla⟩
  let T := {B : Set (Finset (Fin n)) | (B, p.2) ∈ S}
  obtain ⟨C, hc, low⟩ := Set.exists_min_image T Set.ncard (Set.toFinite T) ⟨p.1, hp⟩
  refine ⟨C, p.2, hc.1, hc.2, fun B hB b hb => top (B,b) ⟨hB,hb⟩, ?_⟩
  intro B hB fewer hr
  obtain ⟨b, hb⟩ := leastDim hr
  have le : b ≤ p.2 := top (B,b) ⟨hB,hb⟩
  have ne : b ≠ p.2 := by
    intro eq
    subst b
    exact (low B ⟨hB,hb⟩).not_gt fewer
  exact pad hb.1 (by omega)

/-- A missing intersection has a common index and an exclusive index on each side. -/
lemma three {n : ℕ} {C : Set (Finset (Fin n))} (hc : ∅ ∈ C)
    {a b : Finset (Fin n)} (ha : a ∈ C) (hb : b ∈ C) (bad : a ∩ b ∉ C) : 3 ≤ n := by
  have pos : 0 < (a ∩ b).card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (fun e => bad (e.symm ▸ hc)))
  have strict : a ∩ b ⊂ a := by
    refine ⟨Finset.inter_subset_left, fun h => bad ?_⟩
    rwa [Finset.Subset.antisymm Finset.inter_subset_left h]
  have lt : a ⊂ Finset.univ := by
    refine ⟨Finset.subset_univ _, fun h => bad ?_⟩
    rw [Finset.Subset.antisymm (Finset.subset_univ a) h, Finset.univ_inter]
    exact hb
  have h₁ := Finset.card_lt_card strict
  have h₂ := Finset.card_lt_card lt
  rw [Finset.card_univ, Fintype.card_fin] at h₂
  omega

/-- If two words cover the code downwards, the common trunk cannot split into
two disjoint closed parts avoiding their intersection label. -/
lemma twoMeet {n d : ℕ} {C : Set (Finset (Fin n))} (r : RealizableIn C d)
    {a b : Finset (Fin n)} (ha : a ∈ C) (hb : b ∈ C)
    (cover : ∀ s ∈ C, s ⊆ a ∨ s ⊆ b) : a ∩ b ∈ C := by
  classical
  by_contra hbad
  obtain ⟨U, hu, hg⟩ := r
  let K := ⋂ i ∈ a ∩ b, U i
  let V (t : Finset (Fin n)) := ⋃ i ∈ Finset.univ \ t, U i
  have closed (t) : IsClosed (V t) := isClosed_biUnion_finset (fun i _ => (hg i).1)
  have out (t) (x) : x ∈ V t ↔ ∃ i, i ∉ t ∧ x ∈ U i := by
    simp [V]
  have sep (x) : x ∈ V a → x ∈ V b → False := by
    intro xa xb
    let s := Finset.univ.filter (fun i => x ∈ U i)
    have hs : s ∈ C := (hu s).mpr ⟨x, fun i => by simp [s]⟩
    rcases cover s hs with h | h
    · obtain ⟨i, hi, xi⟩ := (out _ _).mp xa
      exact hi (h (by simp [s, xi]))
    · obtain ⟨i, hi, xi⟩ := (out _ _).mp xb
      exact hi (h (by simp [s, xi]))
  have allK : K ⊆ V a ∪ V b := by
    intro x hx
    by_contra h
    apply hbad
    refine (hu _).mpr ⟨x, fun i => ⟨fun xi => ?_, fun hi => Set.mem_iInter₂.mp hx i hi⟩⟩
    exact Finset.mem_inter.mpr ⟨Classical.byContradiction fun hia => h (Or.inl ((out _ _).mpr ⟨i, hia, xi⟩)),
      Classical.byContradiction fun hib => h (Or.inr ((out _ _).mpr ⟨i, hib, xi⟩))⟩
  have ck : Convex ℝ K := convex_iInter₂ (fun i _ => (hg i).2)
  obtain ⟨x, hx⟩ := (hu a).mp ha
  obtain ⟨y, hy⟩ := (hu b).mp hb
  have xk : x ∈ K := Set.mem_iInter₂.mpr fun i hi => (hx i).mpr (Finset.mem_inter.mp hi).1
  have yk : y ∈ K := Set.mem_iInter₂.mpr fun i hi => (hy i).mpr (Finset.mem_inter.mp hi).2
  have nx : x ∉ V a := by
    rw [out]
    rintro ⟨i, hi, xi⟩
    exact hi ((hx i).mp xi)
  have ny : y ∉ V b := by
    rw [out]
    rintro ⟨i, hi, yi⟩
    exact hi ((hy i).mp yi)
  obtain ⟨z, _, za, zb⟩ := isPreconnected_closed_iff.mp ck.isPreconnected (V a) (V b)
    (closed _) (closed _) allK ⟨y, yk, (allK yk).resolve_right ny⟩
      ⟨x, xk, (allK xk).resolve_left nx⟩
  exact sep z za zb

lemma capRange {x y t : ℝ} (h : x ^ 2 ≤ y)
    (ht : ¬ 2 * t * x - y ≤ t ^ 2 - 1 / 4) :
    t - 1 / 2 < x ∧ x < t + 1 / 2 := by
  have hgt := lt_of_not_ge ht
  constructor <;> nlinarith [sq_nonneg (x - t - 1 / 2), sq_nonneg (x - t + 1 / 2)]

lemma capUnique {x y : ℝ} {a b : ℤ} (h : x ^ 2 ≤ y)
    (ha : ¬ 2 * (a : ℝ) * x - y ≤ (a : ℝ) ^ 2 - 1 / 4)
    (hb : ¬ 2 * (b : ℝ) * x - y ≤ (b : ℝ) ^ 2 - 1 / 4) : a = b := by
  obtain ⟨al, ar⟩ := capRange h ha
  obtain ⟨bl, br⟩ := capRange h hb
  have ab : (a : ℝ) < (b : ℝ) + 1 := by linarith
  have ba : (b : ℝ) < (a : ℝ) + 1 := by linarith
  have h₁ : a < b + 1 := by exact_mod_cast ab
  have h₂ : b < a + 1 := by exact_mod_cast ba
  omega

/-- The two-maximal-word case of Cruz et al., arXiv:1609.03502, Theorem 1.2.
Above the parabola the left, middle and right labels are a, a ∩ b and b.
One raised tangent cuts out each desired word at a separate integer site. -/
lemma twoPlane {n : ℕ} {C : Set (Finset (Fin n))} (hc : ∅ ∈ C)
    {a b : Finset (Fin n)} (ha : a ∈ C) (hb : b ∈ C) (hab : a ∩ b ∈ C)
    (cover : ∀ s ∈ C, s ⊆ a ∨ s ⊆ b) : RealizableIn C 2 := by
  classical
  let e := Fintype.equivFin (Finset (Fin n))
  let t (s : Finset (Fin n)) : ℤ :=
    if s ⊆ a then -((e s).val : ℤ) - 2 else ((e s).val : ℤ) + 2
  have inj : Function.Injective t := by
    intro s w h
    apply e.injective
    apply Fin.ext
    unfold t at h
    split_ifs at h <;> omega
  let X : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := (EuclideanSpace.proj 0).toLinearMap
  let Y : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := (EuclideanSpace.proj 1).toLinearMap
  let L (r : ℝ) := (2 * r) • X - Y
  let H (r c : ℝ) := {z | L r z ≤ c}
  let U (i : Fin n) :=
    (⋂ r : ℝ, H r (r ^ 2)) ∩
    (⋂ (_ : i ∉ a), {z | 1 ≤ X z}) ∩
    (⋂ (_ : i ∉ b), {z | X z ≤ -1}) ∩
    (⋂ s : C, ⋂ (_ : i ∉ s.val), H (t s.val) ((t s.val : ℝ) ^ 2 - 1 / 4))
  have mem (z) (i) : z ∈ U i ↔
      (∀ r : ℝ, 2 * r * X z - Y z ≤ r ^ 2) ∧
      (i ∉ a → 1 ≤ X z) ∧ (i ∉ b → X z ≤ -1) ∧
      (∀ s : C, i ∉ s.val →
        2 * (t s.val : ℝ) * X z - Y z ≤ (t s.val : ℝ) ^ 2 - 1 / 4) := by
    simp only [U, H, L, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
  have geom (i) : IsClosed (U i) ∧ Convex ℝ (U i) := by
    have cl (r c) : IsClosed (H r c) :=
      isClosed_le (L r).continuous_of_finiteDimensional continuous_const
    have cv (r c) : Convex ℝ (H r c) := convex_halfSpace_le (L r).isLinear c
    constructor
    · exact (((isClosed_iInter fun r => cl _ _).inter (isClosed_iInter fun _ =>
        isClosed_le continuous_const X.continuous_of_finiteDimensional)).inter
        (isClosed_iInter fun _ => isClosed_le X.continuous_of_finiteDimensional
          continuous_const)).inter (isClosed_iInter fun _ => isClosed_iInter fun _ => cl _ _)
    · exact (((convex_iInter fun r => cv _ _).inter (convex_iInter fun _ =>
        convex_halfSpace_ge X.isLinear 1)).inter
        (convex_iInter fun _ => convex_halfSpace_le X.isLinear (-1))).inter
          (convex_iInter fun _ => convex_iInter fun _ => cv _ _)
  have sides (s : C) (x : ℝ) (range : (t s.val : ℝ) - 1/2 < x ∧ x < (t s.val : ℝ) + 1/2)
      (i) (hi : i ∈ s.val) : (i ∉ a → 1 ≤ x) ∧ (i ∉ b → x ≤ -1) := by
    constructor
    · intro hn
      have ns : ¬ s.val ⊆ a := fun sub => hn (sub hi)
      have ht : 2 ≤ t s.val := by simp only [t, if_neg ns]; omega
      have ht' : (2 : ℝ) ≤ t s.val := by exact_mod_cast ht
      linarith [range.1]
    · intro hn
      have sub := (cover s.val s.property).resolve_right (fun sub => hn (sub hi))
      have ht : t s.val ≤ -2 := by simp only [t, if_pos sub]; omega
      have ht' : (t s.val : ℝ) ≤ -2 := by exact_mod_cast ht
      linarith [range.2]
  have atCap (z) (base : ∀ r : ℝ, 2 * r * X z - Y z ≤ r ^ 2) (s : C)
      (bad : ¬ 2 * (t s.val : ℝ) * X z - Y z ≤ (t s.val : ℝ) ^ 2 - 1/4) :
      ∀ i, z ∈ U i ↔ i ∈ s.val := by
    have para : X z ^ 2 ≤ Y z := by nlinarith [base (X z)]
    intro i
    rw [mem]
    constructor
    · intro h
      exact Classical.byContradiction fun hi => bad (h.2.2.2 s hi)
    · intro hi
      obtain ⟨hl, hr⟩ := sides s _ (capRange para bad) i hi
      refine ⟨base, hl, hr, fun w hw => ?_⟩
      by_contra fail
      exact hw (inj (capUnique para bad fail) ▸ hi)
  refine ⟨U, ?_, geom⟩
  intro s
  constructor
  · intro hs
    let u : ℝ := t s
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, u ^ 2]
    refine ⟨z, atCap z ?_ ⟨s, hs⟩ ?_⟩
    · intro r
      change 2 * r * u - u ^ 2 ≤ r ^ 2
      nlinarith [sq_nonneg (u - r)]
    · change ¬ 2 * u * u - u ^ 2 ≤ u ^ 2 - 1/4
      nlinarith
  · rintro ⟨z, hz⟩
    by_cases h0 : s = ∅
    · rwa [h0]
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have base := ((mem z j).mp ((hz j).mpr hj)).1
    by_cases all : ∀ w : C, 2 * (t w.val : ℝ) * X z - Y z ≤ (t w.val : ℝ) ^ 2 - 1/4
    · have eq (i) : i ∈ s ↔ (i ∉ a → 1 ≤ X z) ∧ (i ∉ b → X z ≤ -1) := by
        rw [← hz, mem]
        exact ⟨fun h => ⟨h.2.1,h.2.2.1⟩, fun h => ⟨base,h.1,h.2,fun w _ => all w⟩⟩
      by_cases hl : X z ≤ -1
      · have hr : ¬ 1 ≤ X z := by linarith
        have h : s = a := by ext i; simp [eq, hl, hr]
        rwa [h]
      by_cases hr : 1 ≤ X z
      · have h : s = b := by ext i; simp [eq, hl, hr]
        rwa [h]
      have h : s = a ∩ b := by ext i; simp [eq, hl, hr]
      rwa [h]
    · obtain ⟨w, hw⟩ := not_forall.mp all
      have h : s = w.val := Finset.ext fun i => (hz i).symm.trans (atCap z base w hw i)
      exact h.symm ▸ w.property

/-- Every pair of maximal words has an allowed intersection. -/
def H1 : Prop :=
  ∀ (n d : ℕ), 3 ≤ n → n ≤ d → ∀ C : Set (Finset (Fin n)),
    ∅ ∈ C → IsLeast {k | RealizableIn C k} d →
    (∀ B : Set (Finset (Fin n)), ∅ ∈ B → (∃ k, RealizableIn B k) → RealizableIn B d) →
    (∀ B : Set (Finset (Fin n)), ∅ ∈ B → B.ncard < C.ncard →
      (∃ k, RealizableIn B k) → RealizableIn B (d - 1)) →
    (∀ B : Set (Finset (Fin (n - 1))), ∅ ∈ B →
      (∃ k, RealizableIn B k) → RealizableIn B (d - 1)) →
    (∀ a ∈ C, ∀ b ∈ C, ∃ s ∈ C, ¬ s ⊆ a ∧ ¬ s ⊆ b) →
    (∃ a ∈ C, ∃ b ∈ C, a ∩ b ∉ C) →
    (∀ a b, Maximal (· ∈ C) a → Maximal (· ∈ C) b → a ∩ b ∈ C) →
    ∃ D : Set (Finset (Fin (n + 1))), ∅ ∈ D ∧ (∃ k, RealizableIn D k) ∧ ¬ RealizableIn D d

/-- Some pair of maximal words has a missing intersection. -/
def H2 : Prop :=
  ∀ (n d : ℕ), 3 ≤ n → n ≤ d → ∀ C : Set (Finset (Fin n)),
    ∅ ∈ C → IsLeast {k | RealizableIn C k} d →
    (∀ B : Set (Finset (Fin n)), ∅ ∈ B → (∃ k, RealizableIn B k) → RealizableIn B d) →
    (∀ B : Set (Finset (Fin n)), ∅ ∈ B → B.ncard < C.ncard →
      (∃ k, RealizableIn B k) → RealizableIn B (d - 1)) →
    (∀ B : Set (Finset (Fin (n - 1))), ∅ ∈ B →
      (∃ k, RealizableIn B k) → RealizableIn B (d - 1)) →
    (∀ a ∈ C, ∀ b ∈ C, ∃ s ∈ C, ¬ s ⊆ a ∧ ¬ s ⊆ b) →
    (∃ a ∈ C, ∃ b ∈ C, a ∩ b ∉ C) →
    (∃ a b, Maximal (· ∈ C) a ∧ Maximal (· ∈ C) b ∧ a ∩ b ∉ C) →
    ∃ D : Set (Finset (Fin (n + 1))), ∅ ∈ D ∧ (∃ k, RealizableIn D k) ∧ ¬ RealizableIn D d

/-- Only maximizers with the fewest words above the simplex bound
need be considered. In the first possible failure, even the previous base size
fits below d. A witness for the next size only needs to exclude dimension d. -/
theorem main : H1 → H2 → type_of% @OMA.S_neural_code_max_closed_dimension_grows.main := by
  classical
  intro goodPair badPair n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn A ha a hla
    obtain ⟨C, d, hc, hd, top, few⟩ := extremal ha hla
    have ad := top A ha a hla
    by_cases small : d < n
    · exact ⟨{s | s ≠ Finset.univ}, n, Ne.symm Finset.univ_nonempty.ne_empty,
        ad.trans_lt small, boundaryDim n (by omega)⟩
    have nd := le_of_not_gt small
    have gap : ∃ s ∈ C, ∃ t ∈ C, s ∩ t ∉ C := by
      by_contra! h
      cases n with
      | zero => omega
      | succ m =>
        have le : d ≤ m := hd.2 (meetBound m (by omega) C hc h)
        omega
    obtain ⟨s, hs, t, ht, hst⟩ := gap
    have hn3 := three hc hs ht hst
    have width : ∀ s ∈ C, ∀ t ∈ C, ∃ w ∈ C, ¬ w ⊆ s ∧ ¬ w ⊆ t := by
      intro u hu v hv
      by_contra! narrow
      have cover : ∀ w ∈ C, w ⊆ u ∨ w ⊆ v :=
        fun w hw => or_iff_not_imp_left.mpr (narrow w hw)
      have le : d ≤ 2 := hd.2 (twoPlane hc hu hv (twoMeet hd.1 hu hv cover) cover)
      omega
    have same : ∀ B : Set (Finset (Fin n)), ∅ ∈ B →
        (∃ k, RealizableIn B k) → RealizableIn B d := by
      intro B hB hr
      obtain ⟨b, hb⟩ := leastDim hr
      exact pad hb.1 (top B hB b hb)
    have prev : ∀ B : Set (Finset (Fin (n - 1))), ∅ ∈ B →
        (∃ k, RealizableIn B k) → RealizableIn B (d - 1) := by
      intro B hB hr
      obtain ⟨b, hb⟩ := leastDim hr
      have better := ih (n - 1) (by omega) (by omega) B hB b hb
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at better
      obtain ⟨D, e, hD, he, hle⟩ := better
      have := top D hD e hle
      exact pad hb.1 (by omega)
    have grow : ∃ D : Set (Finset (Fin (n + 1))),
        ∅ ∈ D ∧ (∃ k, RealizableIn D k) ∧ ¬ RealizableIn D d := by
      by_cases good : ∀ u v, Maximal (· ∈ C) u → Maximal (· ∈ C) v → u ∩ v ∈ C
      · exact goodPair n d hn3 nd C hc hd same few prev width ⟨s,hs,t,ht,hst⟩ good
      · push Not at good
        exact badPair n d hn3 nd C hc hd same few prev width ⟨s,hs,t,ht,hst⟩ good
    obtain ⟨D, hD, hr, forbid⟩ := grow
    obtain ⟨e, he⟩ := leastDim hr
    have de : d < e := lt_of_not_ge (fun eq => forbid (pad he.1 eq))
    exact ⟨D, e, hD, ad.trans_lt de, he⟩

end OMA.R_neural_code_max_closed_dimension_grows_R2
