import OMAReductions.R_arxiv_2504_16678_R1_H3_R1
import Mathlib

/-!
# Degree-one Hodge-Riemann relations: geometry separated from finite algebra

Credit: @bigdegenenergy

For a finite arrangement `E` choose a unit conormal `u L` on every line `L`. A polytope supported
by `E` has a facet mass at `u L` and at `-u L`. The class of a degree-one generator depends only
on these masses. We split them in an even part `e` and an odd part `g`.

* `H1` (vertex formula): a product of `n` generators is a finite sum over `n`-tuples of lines.
* `H2` (top factor): a factor of dilation degree `n` splits off as a volume.
* `H3` (Minkowski): facet masses are balanced and determine the pairing with degree-one classes.
* `H4` (even part): a finite Alexandrov-Fenchel inequality for `|det|`, with its equality case.

The odd part is proved here (`odd_part`): after projection along `n - 2` lines it is a planar
inequality for the kernel `-|t - t'|`, and its equality case follows by descent on flats.
The proof also shows that the cone representatives have equal positive masses at `u L` and `-u L`,
that the mixed even-odd terms cancel, and that primitivity passes to the even part.
-/

namespace OMA.R_arxiv_2504_16678_R1_H3_R1_H3_R1

open OMA.S_arxiv_2504_16678 MeasureTheory

/-- Volume of the prism of height `u` over the face of `P` exposed by `u`. For a unit vector `u`
this is the `(n-1)`-dimensional volume of that face. -/
private noncomputable def facetMass {n : ℕ} (P : Set (Space n)) (u : Space n) : ℝ :=
  (volume {y : Space n | ∃ x ∈ P, (∀ z ∈ P, dot u z ≤ dot u x) ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, y = x + t • u}).toReal

/-- The matrix with rows `u (f i)`. -/
private def rows {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => u (f i)

/-- The sign of the coordinate of `ξ` at `u (f i)` in the basis `u ∘ f` (Cramer's rule). -/
private noncomputable def vsign {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) (f : Fin n → ι)
    (i : Fin n) : ℝ :=
  Real.sign (((rows u f).updateRow i ξ).det * (rows u f).det)

/-- `ξ` is in no hyperplane spanned by members of the family. -/
private def generic {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) : Prop :=
  ∀ (f : Fin n → ι) (i : Fin n), (rows u f).det ≠ 0 → ((rows u f).updateRow i ξ).det ≠ 0

/-- A choice of a unit vector on every line of `E`. -/
private def unitConormals {n : ℕ} (E : Lines n) (u : E → Space n) : Prop :=
  ∀ L : E, u L ∈ L.1 ∧ dot (u L) (u L) = 1

/-- Vertex formula for the product of `n` generators. -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (E : Lines n), spanningLines E →
    ∀ u : E → Space n, unitConormals E u → ∀ ξ : Space n, generic u ξ →
    ∀ P : Fin n → Polytope n, (∀ i, supportedBy E (P i)) →
      scalarProduct (generatorFactors (List.ofFn P)) =
        ∑ f : Fin n → E, |(rows u f).det| *
          ∏ i, facetMass (P i).val (vsign u ξ f i • u (f i))

/-- A factor of dilation degree `n` splits off as a volume. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (P : Fin n → Polytope n) (Q : Polytope n),
    scalarProduct (generatorFactors (List.ofFn P) ++ [(n, Q.val)]) =
      (volume Q.val).toReal * scalarProduct (generatorFactors (List.ofFn P))

/-- Minkowski balance, and the pairing of a generator with a degree-one dilation class. -/
def H3 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (E : Lines n), spanningLines E →
    ∀ u : E → Space n, unitConormals E u →
    (∀ P : Polytope n, supportedBy E P →
      ∑ L : E, (facetMass P.val (u L) - facetMass P.val (-u L)) • u L = 0) ∧
    (∀ Q : Polytope n, ∃ h h' : E → ℝ, ∀ P : Polytope n, supportedBy E P →
      scalarProduct [(n - 1, P.val), (1, Q.val)] =
        ∑ L : E, (facetMass P.val (u L) * h L + facetMass P.val (-u L) * h' L))

/-- Finite Alexandrov-Fenchel inequality for `|det|` with equality case. -/
def H4 : Prop :=
  ∀ (m : ℕ) (ι : Type) [Fintype ι] (u : ι → Space (m + 2)),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    ∀ (c₀ : ι → ℝ) (c : Fin m → ι → ℝ), (∀ i, 0 < c₀ i) → (∀ k i, 0 < c k i) → ∀ e : ι → ℝ,
      ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        (e (f 0) * (c₀ (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) = 0 →
      ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        (e (f 0) * (e (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) ≤ 0 ∧
      (∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        (e (f 0) * (e (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) = 0 → e = 0)

/-! ### Facet masses -/

lemma dot_neg_left {n : ℕ} (u x : Space n) : dot (-u) x = - dot u x := by
  simp [dot]

lemma dot_sub_right {n : ℕ} (u x y : Space n) : dot u (x - y) = dot u x - dot u y := by
  simp [dot, mul_sub]

lemma dot_add_right {n : ℕ} (u x y : Space n) : dot u (x + y) = dot u x + dot u y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_smul_right {n : ℕ} (r : ℝ) (u x : Space n) : dot u (r • x) = r * dot u x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dot_smul_left {n : ℕ} (r : ℝ) (u x : Space n) : dot (r • u) x = r * dot u x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A point reflection exchanges the masses at `w` and `-w`. -/
lemma facetMass_reflect {n : ℕ} (A B : Set (Space n)) (c w : Space n)
    (h : ∀ x, x ∈ A ↔ c - x ∈ B) : facetMass A w = facetMass B (-w) := by
  unfold facetMass
  congr 1
  have key := MeasurePreserving.measure_preimage_equiv (f := MeasurableEquiv.subLeft c)
    (Measure.measurePreserving_sub_left (volume : Measure (Space n)) c)
    {y : Space n | ∃ x ∈ B, (∀ z ∈ B, dot (-w) z ≤ dot (-w) x) ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1, y = x + t • -w}
  rw [← key]
  congr 1
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_preimage]
  constructor
  · rintro ⟨x, hx, hm, t, ht, rfl⟩
    refine ⟨c - x, (h x).1 hx, fun z hz => ?_, t, ht, ?_⟩
    · have := hm (c - z) ((h _).2 (by simpa using hz))
      simp only [dot_neg_left, dot_sub_right] at this ⊢
      linarith
    · show c - (x + t • w) = _
      rw [smul_neg]; abel
  · rintro ⟨x, hx, hm, t, ht, hy⟩
    refine ⟨c - x, (h _).2 (by simpa using hx), fun z hz => ?_, t, ht, ?_⟩
    · have := hm (c - z) ((h _).1 hz)
      simp only [dot_neg_left, dot_sub_right] at this ⊢
      linarith
    · have hy' : c - y = x + t • (-w) := hy
      have : y = c - (x + t • (-w)) := by rw [← hy']; abel
      rw [this, smul_neg]; abel

lemma polytope_compact {n : ℕ} (P : Polytope n) : IsCompact P.val := by
  obtain ⟨s, hs⟩ := P.2
  rw [← hs]
  exact s.finite_toSet.isCompact_convexHull ℝ

lemma polytope_convex {n : ℕ} (P : Polytope n) : Convex ℝ P.val := by
  obtain ⟨s, hs⟩ := P.2
  rw [← hs]
  exact convex_convexHull ℝ _

/-- A facet has positive mass. -/
lemma facetMass_pos {n : ℕ} (hn : 1 ≤ n) (P : Polytope n) (w : Space n) (hw : dot w w = 1)
    (hf : facetConormal P w) : 0 < facetMass P.val w := by
  obtain ⟨-, a, hle, ⟨x₀, hx₀⟩, hdim⟩ := hf
  set F : Set (Space n) := {x ∈ P.val | dot w x = a} with hF
  set S : Set (Space n) := {y : Space n | ∃ x ∈ P.val, (∀ z ∈ P.val, dot w z ≤ dot w x) ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, y = x + t • w} with hS
  have hSF : ∀ y, y ∈ S ↔ ∃ x ∈ F, ∃ t ∈ Set.Icc (0 : ℝ) 1, y = x + t • w := by
    intro y
    constructor
    · rintro ⟨x, hx, hm, t, ht, rfl⟩
      refine ⟨x, ⟨hx, le_antisymm (hle x hx) ?_⟩, t, ht, rfl⟩
      have := hm x₀ hx₀.1
      rwa [hx₀.2] at this
    · rintro ⟨x, hx, t, ht, rfl⟩
      exact ⟨x, hx.1, fun z hz => (hle z hz).trans hx.2.ge, t, ht, rfl⟩
  have hconv : Convex ℝ S := by
    intro y hy z hz p q hp hq hpq
    obtain ⟨x, hx, t, ht, rfl⟩ := (hSF y).1 hy
    obtain ⟨x', hx', t', ht', rfl⟩ := (hSF z).1 hz
    refine (hSF _).2 ⟨p • x + q • x', ⟨polytope_convex P hx.1 hx'.1 hp hq hpq, ?_⟩,
      p * t + q * t', ⟨?_, ?_⟩, ?_⟩
    · rw [dot_add_right, dot_smul_right, dot_smul_right, hx.2, hx'.2, ← add_mul, hpq, one_mul]
    · have := ht.1; have := ht'.1; positivity
    · nlinarith [ht.2, ht'.2, mul_le_mul_of_nonneg_left ht.2 hp,
        mul_le_mul_of_nonneg_left ht'.2 hq]
    · rw [add_smul, mul_smul, mul_smul, smul_add, smul_add]; abel
  have hFS : F ⊆ S := fun x hx => (hSF x).2 ⟨x, hx, 0, by simp, by simp⟩
  have hspan : vectorSpan ℝ S = ⊤ := by
    have hFd : Module.finrank ℝ (vectorSpan ℝ F) = n - 1 := by
      rw [← direction_affineSpan]; exact hdim
    have hle1 : vectorSpan ℝ F ≤ vectorSpan ℝ S := vectorSpan_mono ℝ hFS
    have hwS : w ∈ vectorSpan ℝ S := by
      have h1 : x₀ + (1 : ℝ) • w ∈ S := (hSF _).2 ⟨x₀, hx₀, 1, by simp, rfl⟩
      have := vsub_mem_vectorSpan ℝ h1 (hFS hx₀)
      simpa using this
    have hwF : w ∉ vectorSpan ℝ F := by
      intro hmem
      have hker : ∀ v ∈ vectorSpan ℝ F, dot w v = 0 := by
        intro v hv
        rw [vectorSpan_def] at hv
        induction hv using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨p, hp, q, hq, rfl⟩ := hv
          show dot w (p - q) = 0
          rw [dot_sub_right, hp.2, hq.2, sub_self]
        | zero => simp [dot]
        | add p q _ _ hp hq => rw [dot_add_right, hp, hq, add_zero]
        | smul r p _ hp => rw [dot_smul_right, hp, mul_zero]
      rw [hker w hmem] at hw
      exact zero_ne_one hw
    have hlt : vectorSpan ℝ F < vectorSpan ℝ S :=
      lt_of_le_of_ne hle1 fun h => hwF (h ▸ hwS)
    have h2 := Submodule.finrank_lt_finrank_of_lt hlt
    apply Submodule.eq_top_of_finrank_eq
    have h3 := Submodule.finrank_le (vectorSpan ℝ S)
    rw [Module.finrank_fin_fun] at h3 ⊢
    omega
  have hint : (interior S).Nonempty := by
    rw [hconv.interior_nonempty_iff_affineSpan_eq_top]
    exact (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
      ⟨x₀, hFS hx₀⟩).2 hspan
  have hpos : 0 < volume S := Measure.measure_pos_of_nonempty_interior _ hint
  have hfin : volume S ≠ ⊤ := by
    have hc : IsCompact ((fun p : Space n × ℝ => p.1 + p.2 • w) '' (P.val ×ˢ Set.Icc (0 : ℝ) 1)) :=
      ((polytope_compact P).prod isCompact_Icc).image (by fun_prop)
    refine ne_top_of_le_ne_top hc.measure_lt_top.ne (measure_mono ?_)
    rintro y ⟨x, hx, -, t, ht, rfl⟩
    exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
  exact ENNReal.toReal_pos hpos.ne' hfin

lemma facetConormal_smul {n : ℕ} (P : Polytope n) (w : Space n) (r : ℝ) (hr : 0 < r)
    (h : facetConormal P (r • w)) : facetConormal P w := by
  obtain ⟨h0, a, hle, hne, hdim⟩ := h
  have hset : {x ∈ P.val | dot w x = a / r} = {x ∈ P.val | dot (r • w) x = a} := by
    ext x
    simp only [Set.mem_setOf_eq, dot_smul_left, eq_div_iff hr.ne', mul_comm]
  refine ⟨fun h => h0 (by rw [h, smul_zero]), a / r, fun x hx => ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hr, mul_comm, ← dot_smul_left]; exact hle x hx
  · rw [hset]; exact hne
  · rw [hset]; exact hdim

/-- Cone representatives have equal positive masses at `u L` and `-u L`. -/
lemma cone_mass {n : ℕ} (hn : 1 ≤ n) (E : Lines n) (hE : spanningLines E) (u : E → Space n)
    (hu : unitConormals E u) (C : Polytope n) (hC : coneRepresentative E C) (L : E) :
    facetMass C.val (-u L) = facetMass C.val (u L) ∧ 0 < facetMass C.val (u L) := by
  obtain ⟨-, ⟨c, hc⟩, hf⟩ := hC
  have hsym : facetMass C.val (u L) = facetMass C.val (-u L) :=
    facetMass_reflect _ _ ((2 : ℝ) • c) _ hc
  refine ⟨hsym.symm, ?_⟩
  obtain ⟨v, hv, hfv⟩ := hf L.1 L.2
  have hu0 : (⟨u L, (hu L).1⟩ : L.1) ≠ 0 := by
    intro h
    have h' : u L = 0 := congrArg Subtype.val h
    have := (hu L).2
    rw [h'] at this
    simp [dot] at this
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' _ hu0).1 (hE.1 L.1 L.2) ⟨v, hv⟩
  have hr' : r • u L = v := congrArg Subtype.val hr
  rcases lt_trichotomy r 0 with h | h | h
  · rw [hsym]
    refine facetMass_pos hn C _ ?_ (facetConormal_smul C _ (-r) (by linarith) ?_)
    · simpa [dot] using (hu L).2
    · rw [smul_neg, neg_smul, neg_neg, hr']; exact hfv
  · rw [h, zero_smul] at hr'
    exact absurd hr'.symm hfv.1
  · refine facetMass_pos hn C _ (hu L).2 (facetConormal_smul C _ r h ?_)
    rw [hr']; exact hfv

/-! ### Reflection of a polytope -/

/-- The reflected polytope. -/
private def refl {n : ℕ} (P : Polytope n) : Polytope n :=
  ⟨(fun x : Space n => -x) '' P.val, by
    classical
    obtain ⟨s, hs⟩ := P.2
    refine ⟨s.image (fun x => -x), ?_⟩
    rw [← hs, Finset.coe_image]
    exact ((LinearMap.image_convexHull (-LinearMap.id : Space n →ₗ[ℝ] Space n) _)).symm⟩

lemma mem_refl {n : ℕ} (P : Polytope n) (x : Space n) : x ∈ (refl P).val ↔ 0 - x ∈ P.val := by
  show x ∈ (fun x : Space n => -x) '' P.val ↔ _
  simp

lemma refl_mass {n : ℕ} (P : Polytope n) (w : Space n) :
    facetMass (refl P).val w = facetMass P.val (-w) :=
  facetMass_reflect _ _ 0 w (mem_refl P)

lemma refl_supported {n : ℕ} (E : Lines n) (P : Polytope n) (h : supportedBy E P) :
    supportedBy E (refl P) := by
  rintro v ⟨h0, a, hle, hne, hdim⟩
  have hset : {x ∈ (refl P).val | dot v x = a} =
      (LinearEquiv.neg ℝ : Space n ≃ₗ[ℝ] Space n).toLinearMap.toAffineMap ''
        {x ∈ P.val | dot (-v) x = a} := by
    ext x
    simp only [Set.mem_setOf_eq, mem_refl, Set.mem_image]
    constructor
    · rintro ⟨hx, ha⟩
      refine ⟨-x, ⟨by simpa using hx, ?_⟩, by simp⟩
      simpa [dot] using ha
    · rintro ⟨y, ⟨hy, ha⟩, rfl⟩
      refine ⟨by simpa using hy, ?_⟩
      simpa [dot] using ha
  have hf : facetConormal P (-v) := by
    refine ⟨neg_ne_zero.2 h0, a, fun x hx => ?_, ?_, ?_⟩
    · have := hle (-x) ((mem_refl P _).2 (by simpa using hx))
      simpa [dot] using this
    · rw [hset] at hne
      exact Set.image_nonempty.1 hne
    · rw [hset, direction_affineSpan, ← AffineMap.vectorSpan_image_eq_submodule_map] at hdim
      rw [direction_affineSpan, ← hdim]
      exact (LinearEquiv.finrank_map_eq (LinearEquiv.neg ℝ : Space n ≃ₗ[ℝ] Space n) _).symm
  obtain ⟨L, hL, hv⟩ := h (-v) hf
  exact ⟨L, hL, by simpa using L.neg_mem hv⟩

/-! ### Choices -/

lemma exists_unit {n : ℕ} (E : Lines n) (hE : spanningLines E) :
    ∃ u : E → Space n, unitConormals E u := by
  have : ∀ L : E, ∃ v : Space n, v ∈ L.1 ∧ dot v v = 1 := by
    intro L
    have h1 := hE.1 L.1 L.2
    have hne : L.1 ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at h1; exact zero_ne_one h1
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hpos : 0 < dot v v := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
        ⟨j, Finset.mem_univ j, mul_self_pos.2 hj⟩
    refine ⟨(Real.sqrt (dot v v))⁻¹ • v, L.1.smul_mem _ hv, ?_⟩
    rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le,
      inv_mul_cancel₀ hpos.ne']
  choose u hu using this
  exact ⟨u, hu⟩

/-- The determinant as a linear function of one row. -/
private noncomputable def rowMap {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Space n →ₗ[ℝ] ℝ where
  toFun v := (M.updateRow i v).det
  map_add' v w := Matrix.det_updateRow_add M i v w
  map_smul' r v := by simpa using Matrix.det_updateRow_smul M i r v

lemma exists_generic {n : ℕ} {ι : Type} [Finite ι] (u : ι → Space n) : ∃ ξ, generic u ξ := by
  obtain ⟨ξ, hξ⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun p : {p : (Fin n → ι) × Fin n // (rows u p.1).det ≠ 0} => rowMap (rows u p.1.1) p.1.2)
    (fun p => ⟨rows u p.1.1 p.1.2, by
      show ((rows u p.1.1).updateRow p.1.2 _).det ≠ 0
      rw [Matrix.updateRow_eq_self]; exact p.2⟩)
  exact ⟨ξ, fun f i h => hξ ⟨(f, i), h⟩⟩

lemma vsign_cases {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) (hξ : generic u ξ)
    (f : Fin n → ι) (h : (rows u f).det ≠ 0) (i : Fin n) :
    vsign u ξ f i = 1 ∨ vsign u ξ f i = -1 :=
  (Real.sign_apply_eq_of_ne_zero _ (mul_ne_zero (hξ f i h) h)).symm

lemma unit_indep {n : ℕ} (E : Lines n) (hE : spanningLines E) (u : E → Space n)
    (hu : unitConormals E u) (L M : E) (h : L ≠ M) : LinearIndependent ℝ ![u L, u M] := by
  have hne : ∀ L, u L ≠ 0 := fun L h0 => by
    have := (hu L).2; rw [h0] at this; simp [dot] at this
  have hspan : ∀ L : E, L.1 = Submodule.span ℝ {u L} := fun L => by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact (hu L).1
    · rw [finrank_span_singleton (hne L), hE.1 L.1 L.2]
  rw [LinearIndependent.pair_iff' (hne L)]
  intro r hr
  apply h
  apply Subtype.ext
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [hspan M, Submodule.span_singleton_le_iff_mem, ← hr]
    exact L.1.smul_mem _ (hu L).1
  · rw [hE.1 L.1 L.2, hE.1 M.1 M.2]

lemma unit_span {n : ℕ} (E : Lines n) (hE : spanningLines E) (u : E → Space n)
    (hu : unitConormals E u) : Submodule.span ℝ (Set.range u) = ⊤ := by
  rw [← top_le_iff, ← hE.2, Submodule.span_le]
  rintro v ⟨L, hL, hv⟩
  have hu0 : (⟨u ⟨L, hL⟩, (hu ⟨L, hL⟩).1⟩ : L) ≠ 0 := by
    intro h
    have h' : u ⟨L, hL⟩ = 0 := congrArg Subtype.val h
    have := (hu ⟨L, hL⟩).2
    rw [h'] at this
    simp [dot] at this
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' _ hu0).1 (hE.1 L hL) ⟨v, hv⟩
  have hr' : r • u ⟨L, hL⟩ = v := congrArg Subtype.val hr
  rw [← hr']
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

lemma exists_volume (n : ℕ) : ∃ Q : Polytope n, (volume Q.val).toReal ≠ 0 := by
  classical
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (k := ℝ) (P := Space n)
    (ι := Fin (n + 1)) (by simp)
  let Q : Polytope n := ⟨convexHull ℝ (Set.range b), ⟨Finset.univ.image b, by simp⟩⟩
  refine ⟨Q, (ENNReal.toReal_pos ?_ (polytope_compact Q).measure_lt_top.ne).ne'⟩
  exact (Measure.measure_pos_of_nonempty_interior _ ⟨_, b.centroid_mem_interior_convexHull⟩).ne'

/-! ### Finite sums -/

lemma list_sum_comm {α ι : Type*} [Fintype ι] (l : List α) (G : α → ι → ℝ) :
    (l.map (fun a => ∑ f, G a f)).sum = ∑ f, (l.map (fun a => G a f)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

lemma list_sum_add {α : Type*} (l : List α) (F G : α → ℝ) :
    (l.map (fun a => F a + G a)).sum = (l.map F).sum + (l.map G).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma list_sum_mul {α : Type*} (l : List α) (F : α → ℝ) (r : ℝ) :
    (l.map (fun a => F a * r)).sum = (l.map F).sum * r := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma abs_mul_sign (d D : ℝ) : |d| * Real.sign (D * d) = d * Real.sign D := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · rcases lt_trichotomy D 0 with hD | rfl | hD
    · rw [abs_of_neg hd, Real.sign_of_pos (mul_pos_of_neg_of_neg hD hd), Real.sign_of_neg hD]; ring
    · simp
    · rw [abs_of_neg hd, Real.sign_of_neg (mul_neg_of_pos_of_neg hD hd), Real.sign_of_pos hD]; ring
  · simp
  · rcases lt_trichotomy D 0 with hD | rfl | hD
    · rw [abs_of_pos hd, Real.sign_of_neg (mul_neg_of_neg_of_pos hD hd), Real.sign_of_neg hD]
    · simp
    · rw [abs_of_pos hd, Real.sign_of_pos (mul_pos hD hd), Real.sign_of_pos hD]

/-- Balanced odd masses pair to zero with even masses. -/
lemma odd_pair {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2)) (ξ : Space (m + 2))
    (g : ι → ℝ) (hg : ∑ i, g i • u i = 0) (K : (Fin (m + 1) → ι) → ℝ) :
    ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
      ((vsign u ξ f 0 * g (f 0)) * K (fun k => f k.succ)) = 0 := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 2) => ι)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  let M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    Matrix.of (Fin.cons (0 : Space (m + 2)) (fun k => u (p k)))
  have hrow : ∀ i, rows u (Fin.cons i p : Fin (m + 2) → ι) = M.updateRow 0 (u i) := by
    intro i
    ext a b
    refine Fin.cases ?_ (fun a => ?_) a
    · simp [rows]
    · simp [rows, M]
  have hterm : ∀ i, |(rows u (Fin.cons i p : Fin (m + 2) → ι)).det| *
      ((vsign u ξ (Fin.cons i p : Fin (m + 2) → ι) 0 * g i) * K p) =
      (g i * rowMap M 0 (u i)) * (Real.sign (rowMap M 0 ξ) * K p) := by
    intro i
    have h := abs_mul_sign (rows u (Fin.cons i p : Fin (m + 2) → ι)).det
      ((rows u (Fin.cons i p : Fin (m + 2) → ι)).updateRow 0 ξ).det
    have h1 : ((rows u (Fin.cons i p : Fin (m + 2) → ι)).updateRow 0 ξ).det = rowMap M 0 ξ := by
      rw [hrow, Matrix.updateRow_idem]; rfl
    have h2 : (rows u (Fin.cons i p : Fin (m + 2) → ι)).det = rowMap M 0 (u i) := by
      rw [hrow]; rfl
    unfold vsign
    rw [← mul_assoc, ← mul_assoc, h, h1, h2]; ring
  have hz : ∑ i, g i * rowMap M 0 (u i) = 0 := by
    have := congrArg (rowMap M 0) hg
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using this
  calc _ = ∑ i, (g i * rowMap M 0 (u i)) * (Real.sign (rowMap M 0 ξ) * K p) :=
        Finset.sum_congr rfl fun i _ => by
          rw [← hterm i]
          simp [Fin.consEquiv]
    _ = 0 := by rw [← Finset.sum_mul, hz, zero_mul]

/-- The two mixed even-odd terms agree. -/
lemma mixed_swap {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2)) (ξ : Space (m + 2))
    (e g : ι → ℝ) (c : Fin m → ι → ℝ) :
    ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        ((vsign u ξ f 0 * g (f 0)) * (e (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) =
      ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        (e (f 0) * ((vsign u ξ f 1 * g (f 1)) * ∏ k : Fin m, c k (f k.succ.succ))) := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  rw [← (Equiv.arrowCongr (Equiv.swap (0 : Fin (m + 2)) 1) (Equiv.refl ι)).sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  set f' := (Equiv.arrowCongr (Equiv.swap (0 : Fin (m + 2)) 1) (Equiv.refl ι)) f with hf'
  have hf : ∀ i, f' i = f (Equiv.swap 0 1 i) := fun i => by
    simp [hf', Equiv.arrowCongr]
  have hd : (rows u f').det = -(rows u f).det := by
    have : rows u f' = (rows u f).submatrix (Equiv.swap 0 1) id := by
      ext a b; simp [rows, hf]
    rw [this, Matrix.det_permute, Equiv.Perm.sign_swap h01]; simp
  have hd' : ((rows u f').updateRow 0 ξ).det = -((rows u f).updateRow 1 ξ).det := by
    have : (rows u f').updateRow 0 ξ =
        ((rows u f).updateRow 1 ξ).submatrix (Equiv.swap 0 1) id := by
      ext a b
      by_cases ha : a = 0
      · subst ha; simp
      · have hb : Equiv.swap (0 : Fin (m + 2)) 1 a ≠ 1 := by
          intro h
          apply ha
          have := congrArg (Equiv.swap (0 : Fin (m + 2)) 1) h
          simpa using this
        simp [Matrix.updateRow_ne ha, Matrix.updateRow_ne hb, rows, hf]
    rw [this, Matrix.det_permute, Equiv.Perm.sign_swap h01]; simp
  have hs : vsign u ξ f' 0 = vsign u ξ f 1 := by
    unfold vsign; rw [hd, hd', neg_mul_neg]
  have hk : ∀ k : Fin m, f' k.succ.succ = f k.succ.succ := fun k => by
    rw [hf, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
    intro h
    have : k.succ = 0 := Fin.succ_injective _ (by simpa using h)
    exact Fin.succ_ne_zero _ this
  have h0 : f' 0 = f 1 := by rw [hf, Equiv.swap_apply_left]
  have h1 : f' 1 = f 0 := by rw [hf, Equiv.swap_apply_right]
  simp only [hd, hs, hk, h0, h1, abs_neg]
  ring

/-! ### The odd part -/

/-- The kernel `min (t i) (t j) - a` is positive semidefinite, and its null vectors have zero sum
on every level set of `t`. -/
lemma min_kernel {ι : Type} (H t : ι → ℝ) (S : Finset ι) : ∀ a : ℝ, (∀ i ∈ S, a ≤ t i) →
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - a) ∧
    ((∀ i ∈ S, a < t i) → ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - a) = 0 →
      ∀ s, ∑ i ∈ S with t i = s, H i = 0) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    intro a ha
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image t hne
    set b := t i₀ with hb
    set S' := S.filter (fun i => b < t i) with hS'
    have hss : S' ⊂ S := by
      refine Finset.filter_ssubset.2 ⟨i₀, hi₀, by simp [hb]⟩
    have hsplit : ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - a) =
        ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - b) + (b - a) * (∑ i ∈ S, H i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hzero : ∀ i ∈ S, i ∉ S' → t i = b := fun i hi hi' => by
      have h1 := hmin i hi
      have h2 : ¬ b < t i := fun h => hi' (Finset.mem_filter.2 ⟨hi, h⟩)
      exact le_antisymm (not_lt.1 h2) h1
    have hred : ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - b) =
        ∑ i ∈ S', ∑ j ∈ S', H i * H j * (min (t i) (t j) - b) := by
      symm
      rw [← Finset.sum_subset hss.1 (fun i hi hi' => ?_)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        refine Finset.sum_subset hss.1 fun j hj hj' => ?_
        rw [hzero j hj hj', min_eq_right (hmin i (hss.1 hi))]; ring
      · refine Finset.sum_eq_zero fun j hj => ?_
        rw [hzero i hi hi', min_eq_left (hmin j hj)]; ring
    obtain ⟨hn, hz⟩ := ih S' hss b (fun i hi => (Finset.mem_filter.1 hi).2.le)
    have hab : a ≤ b := ha i₀ hi₀
    have hsq : 0 ≤ (b - a) * (∑ i ∈ S, H i) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    rw [hsplit, hred]
    refine ⟨by linarith, fun hlt h0 s => ?_⟩
    have hab' : 0 < b - a := by linarith [hlt i₀ hi₀]
    have hS0 : ∑ i ∈ S, H i = 0 := by
      have : (b - a) * (∑ i ∈ S, H i) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left hab'.ne')
    have hcl := hz (fun i hi => (Finset.mem_filter.1 hi).2) (by linarith)
    have hsum' : ∑ i ∈ S', H i = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := S') (t := S'.image t) (g := t)
        (fun i hi => Finset.mem_image_of_mem t hi)]
      exact Finset.sum_eq_zero fun s _ => hcl s
    by_cases hs : s = b
    · subst hs
      have h1 := Finset.sum_filter_add_sum_filter_not S (fun i => t i = b) H
      have h2 : S.filter (fun i => ¬ t i = b) = S' := by
        refine Finset.filter_congr fun i hi => ?_
        exact ⟨fun h => lt_of_le_of_ne (hmin i hi) (Ne.symm h), fun h => h.ne'⟩
      rw [h2, hsum', hS0, add_zero] at h1
      exact h1
    · rw [← hcl s]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [hS', Finset.mem_filter]
      constructor
      · rintro ⟨hi, rfl⟩
        exact ⟨⟨hi, lt_of_le_of_ne (hmin i hi) (Ne.symm hs)⟩, rfl⟩
      · rintro ⟨⟨hi, -⟩, h⟩
        exact ⟨hi, h⟩

/-- `-|t i - t j|` is positive semidefinite on vectors of sum zero. -/
lemma abs_kernel {ι : Type} [Fintype ι] (H t : ι → ℝ) (hH : ∑ i, H i = 0) :
    0 ≤ -∑ i, ∑ j, H i * H j * |t i - t j| ∧
    (-∑ i, ∑ j, H i * H j * |t i - t j| = 0 → ∀ s, ∑ i with t i = s, H i = 0) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, ∀ i, a < t i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨0, fun i => h.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min t
      exact ⟨t i - 1, fun j => by linarith [hi j]⟩
  have key : -∑ i, ∑ j, H i * H j * |t i - t j| =
      2 * ∑ i, ∑ j, H i * H j * (min (t i) (t j) - a) := by
    have h1 : ∀ i j, H i * H j * |t i - t j| = H i * (t i - a) * H j + H i * (H j * (t j - a)) -
        2 * (H i * H j * (min (t i) (t j) - a)) := by
      intro i j
      rcases le_total (t i) (t j) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hH,
      ← Finset.sum_mul, mul_zero, zero_mul, Finset.sum_const_zero]
    ring
  obtain ⟨h1, h2⟩ := min_kernel H t Finset.univ a (fun i _ => (ha i).le)
  rw [key]
  exact ⟨by linarith, fun h s => h2 (fun i _ => ha i) (by linarith) s⟩

/-- The determinant with first rows `v`, `w` and the other rows `u ∘ p`. -/
private noncomputable def phi {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι)
    (v w : Space (m + 2)) : ℝ :=
  Matrix.det (Matrix.of (Fin.cons v (Fin.cons w (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
    Fin (m + 2) → Space (m + 2)))

lemma phi_right {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v : Space (m + 2)) :
    ∃ L : Space (m + 2) →ₗ[ℝ] ℝ, ∀ w, phi u p v w = L w := by
  refine ⟨rowMap (Matrix.of (Fin.cons v (Fin.cons 0 (fun k => u (p k)) :
    Fin (m + 1) → Space (m + 2)) : Fin (m + 2) → Space (m + 2))) 1, fun w => ?_⟩
  show Matrix.det _ = Matrix.det _
  congr 1
  ext a b
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
  · simp [Matrix.updateRow_apply]
  · simp [Matrix.updateRow_apply]
  · have : (a.succ.succ : Fin (m + 2)) ≠ 1 := by
      intro h; exact Fin.succ_ne_zero a (Fin.succ_injective _ (by simpa using h))
    simp [Matrix.updateRow_apply, this]

lemma phi_self {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v : Space (m + 2)) :
    phi u p v v = 0 :=
  Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by simp) (by
    funext b
    simp only [Matrix.of_apply]
    rw [← Fin.succ_zero_eq_one]; simp)

lemma phi_mem {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v : Space (m + 2))
    (k : Fin m) : phi u p v (u (p k)) = 0 := by
  refine Matrix.det_zero_of_row_eq (i := 1) (j := k.succ.succ) ?_ ?_
  · intro h; exact Fin.succ_ne_zero k (Fin.succ_injective _ (by simpa using h.symm))
  · funext b
    simp only [Matrix.of_apply]
    rw [← Fin.succ_zero_eq_one]; simp

lemma phi_swap {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v w : Space (m + 2)) :
    phi u p v w = - phi u p w v := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  have : (Matrix.of (Fin.cons v (Fin.cons w (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
      Fin (m + 2) → Space (m + 2))) =
      (Matrix.of (Fin.cons w (Fin.cons v (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
      Fin (m + 2) → Space (m + 2))).submatrix (Equiv.swap 0 1) id := by
    ext a b
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
    · rw [Matrix.submatrix_apply, Equiv.swap_apply_left, ← Fin.succ_zero_eq_one]; simp
    · rw [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Equiv.swap_apply_right,
        ← Fin.succ_zero_eq_one]; simp
    · rw [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
      · simp
      · intro h; exact Fin.succ_ne_zero a (Fin.succ_injective _ (by simpa using h))
  unfold phi
  rw [this, Matrix.det_permute, Equiv.Perm.sign_swap h01]; simp

lemma phi_indep {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v w : Space (m + 2)) :
    phi u p v w ≠ 0 ↔ LinearIndependent ℝ
      (Fin.cons v (Fin.cons w (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
        Fin (m + 2) → Space (m + 2)) := by
  unfold phi
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  rfl

/-- Plücker relation. -/
lemma phi_plucker {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι)
    (ξ η v w : Space (m + 2)) (h : phi u p ξ η ≠ 0) :
    phi u p ξ η * phi u p v w = phi u p v η * phi u p ξ w - phi u p ξ v * phi u p w η := by
  have hli := (phi_indep u p ξ η).1 h
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hv : v ∈ Submodule.span ℝ (Set.range
      (Fin.cons ξ (Fin.cons η (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
        Fin (m + 2) → Space (m + 2))) := by rw [htop]; trivial
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hr
  simp only [Fin.cons_zero, Fin.cons_succ] at hr
  have hlin : ∀ y, phi u p v y = r 0 * phi u p ξ y + r (Fin.succ 0) * phi u p η y := by
    intro y
    obtain ⟨L, hL⟩ := phi_right u p y
    have h1 : L v = r 0 * L ξ + r (Fin.succ 0) * L η := by
      rw [← hr, map_add, map_add, map_smul, map_smul, map_sum]
      have : ∑ k : Fin m, L (r k.succ.succ • u (p k)) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [map_smul, ← hL, phi_mem, smul_zero]
      rw [this, add_zero]; rfl
    rw [phi_swap, phi_swap u p ξ, phi_swap u p η, hL, hL, hL, h1]; ring
  have h2 := hlin w
  have h3 := hlin η
  have h4 := hlin ξ
  rw [phi_self] at h3 h4
  rw [phi_swap u p η ξ] at h4
  rw [phi_swap u p ξ v, h4, h3, h2, phi_swap u p w η]; ring

/-- One term of the odd form: the sum over the first two lines. -/
lemma plane_term {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2)) (p : Fin m → ι)
    (ξ : Space (m + 2))
    (g : ι → ℝ) (hg : ∑ i, g i • u i = 0) :
    0 ≤ -∑ i, ∑ j, |phi u p (u i) (u j)| * (Real.sign (phi u p ξ (u i)) * g i) *
      (Real.sign (phi u p ξ (u j)) * g j) ∧
    (-∑ i, ∑ j, |phi u p (u i) (u j)| * (Real.sign (phi u p ξ (u i)) * g i) *
      (Real.sign (phi u p ξ (u j)) * g j) = 0 →
      ∀ j, phi u p ξ (u j) ≠ 0 →
        ∀ T : Finset ι, (∀ i, i ∈ T ↔ phi u p (u i) (u j) = 0) →
          ∑ i ∈ T, g i * phi u p ξ (u i) = 0) := by
  classical
  by_cases hall : ∀ j, phi u p ξ (u j) = 0
  · refine ⟨?_, fun _ j hj => absurd (hall j) hj⟩
    simp [hall]
  push Not at hall
  obtain ⟨j₀, hj₀⟩ := hall
  set A : ι → ℝ := fun i => phi u p ξ (u i) with hA
  set B : ι → ℝ := fun i => phi u p (u i) (u j₀) with hB
  set F := A j₀ with hF
  have hF0 : F ≠ 0 := hj₀
  have hpl : ∀ i j, F * phi u p (u i) (u j) = B i * A j - A i * B j := fun i j =>
    phi_plucker u p ξ (u j₀) (u i) (u j) hj₀
  set H : ι → ℝ := fun i => g i * A i with hH
  set t : ι → ℝ := fun i => B i / (A i * F) with ht
  have hsum : ∑ i, H i = 0 := by
    obtain ⟨L, hL⟩ := phi_right u p ξ
    have := congrArg L hg
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by simp only [hH, hA, hL]
  have hphi : ∀ i j, A i ≠ 0 → A j ≠ 0 → phi u p (u i) (u j) = A i * A j * (t i - t j) := by
    intro i j hi hj
    have h1 := hpl i j
    have h2 : F * (A i * A j * (t i - t j)) = B i * A j - A i * B j := by
      simp only [ht]; field_simp
    exact mul_left_cancel₀ hF0 (h1.trans h2.symm)
  have hterm : ∀ i j, |phi u p (u i) (u j)| * (Real.sign (A i) * g i) * (Real.sign (A j) * g j) =
      H i * H j * |t i - t j| := by
    intro i j
    by_cases hi : A i = 0
    · simp [hH, hi]
    by_cases hj : A j = 0
    · simp [hH, hj]
    rw [hphi i j hi hj, abs_mul, abs_mul]
    have hs : ∀ a : ℝ, |a| * Real.sign a = a := by
      intro a
      rcases lt_trichotomy a 0 with h | rfl | h
      · rw [abs_of_neg h, Real.sign_of_neg h]; ring
      · simp
      · rw [abs_of_pos h, Real.sign_of_pos h]; ring
    calc _ = (|A i| * Real.sign (A i)) * (|A j| * Real.sign (A j)) * (g i * g j * |t i - t j|) := by
          ring
      _ = _ := by rw [hs, hs]; simp only [hH]; ring
  obtain ⟨h1, h2⟩ := abs_kernel H t hsum
  have hsumeq : ∑ i, ∑ j, |phi u p (u i) (u j)| * (Real.sign (A i) * g i) *
      (Real.sign (A j) * g j) = ∑ i, ∑ j, H i * H j * |t i - t j| :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
  show 0 ≤ -∑ i, ∑ j, |phi u p (u i) (u j)| * (Real.sign (A i) * g i) *
      (Real.sign (A j) * g j) ∧ _
  refine ⟨by rw [hsumeq]; exact h1, fun h0 j hj T hT => ?_⟩
  have h3 := h2 (by rw [← hsumeq]; exact h0) (t j)
  rw [← h3, ← Finset.sum_filter_add_sum_filter_not T (fun i => A i = 0),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun i => t i = t j)
      (fun i => A i = 0)]
  rw [Finset.sum_eq_zero (s := T.filter _) (fun i hi => by
      have : A i = 0 := (Finset.mem_filter.1 hi).2
      show g i * A i = 0
      rw [this, mul_zero]),
    Finset.sum_eq_zero (s := (Finset.univ.filter fun i => t i = t j).filter fun i => A i = 0)
      (fun i hi => by
      have : A i = 0 := (Finset.mem_filter.1 hi).2
      show g i * A i = 0
      rw [this, mul_zero])]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT]
  refine and_congr_left fun hi => ?_
  rw [hphi i j hi hj]
  constructor
  · intro h
    have := (mul_eq_zero.1 h).resolve_left (mul_ne_zero hi hj)
    linarith
  · intro h; rw [h, sub_self, mul_zero]

/-- The balanced sum over members of a hyperplane vanishes. -/
lemma hyper_zero {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2))
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (ξ : Space (m + 2))
    (hξ : ∀ (p : Fin m → ι) i j, phi u p (u i) (u j) ≠ 0 → phi u p ξ (u j) ≠ 0) (g : ι → ℝ)
    (hstar : ∀ p : Fin m → ι, ∀ j, phi u p ξ (u j) ≠ 0 →
        ∀ T : Finset ι, (∀ i, i ∈ T ↔ phi u p (u i) (u j) = 0) →
          ∑ i ∈ T, g i * phi u p ξ (u i) = 0)
    (q : Fin (m + 1) → ι) (hq : LinearIndependent ℝ (fun k => u (q k))) (T : Finset ι)
    (hT : ∀ i, i ∈ T ↔ u i ∈ Submodule.span ℝ (Set.range fun k => u (q k))) :
    ∑ i ∈ T, g i • u i = 0 := by
  have hmem : ∑ i ∈ T, g i • u i ∈ Submodule.span ℝ (Set.range fun k => u (q k)) :=
    Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ((hT i).1 hi)
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  obtain ⟨i₁, hi₁⟩ : ∃ i, u i ∉ Submodule.span ℝ (Set.range fun k => u (q k)) := by
    by_contra hcon
    push Not at hcon
    have h1 : (⊤ : Submodule ℝ (Space (m + 2))) ≤ Submodule.span ℝ (Set.range fun k => u (q k)) := by
      rw [← hsp, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hcon i
    have h2 := finrank_range_le_card (R := ℝ) (fun k => u (q k))
    rw [Set.finrank, top_le_iff.1 h1, finrank_top] at h2
    simp at h2
  have hr0 : ∀ k₀, r k₀ = 0 := by
    intro k₀
    set p : Fin m → ι := fun k => q (k₀.succAbove k) with hp
    have hσ : (Fin.cons (u (q k₀)) (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) =
        (fun k => u (q k)) ∘ (Fin.cons k₀ k₀.succAbove : Fin (m + 1) → Fin (m + 1)) := by
      funext k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp [hp]
    have hinj : Function.Injective (Fin.cons k₀ k₀.succAbove : Fin (m + 1) → Fin (m + 1)) := by
      rw [Fin.cons_injective_iff]
      exact ⟨by simp, Fin.succAbove_right_injective⟩
    have hsurj := Finite.surjective_of_injective hinj
    have hrange : Set.range (Fin.cons (u (q k₀)) (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) =
        Set.range fun k => u (q k) := by
      rw [hσ]; exact hsurj.range_comp _
    have hli : LinearIndependent ℝ
        (Fin.cons (u (q k₀)) (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) := by
      rw [hσ]; exact hq.comp _ hinj
    have hiff : ∀ i, phi u p (u i) (u (q k₀)) = 0 ↔
        u i ∈ Submodule.span ℝ (Set.range fun k => u (q k)) := by
      intro i
      rw [← not_iff_not, ← ne_eq, phi_indep, linearIndependent_finCons, hrange]
      exact ⟨fun h => h.2, fun h => ⟨hli, h⟩⟩
    have hA : phi u p ξ (u (q k₀)) ≠ 0 :=
      hξ p i₁ (q k₀) fun h => hi₁ ((hiff i₁).1 h)
    have h1 := hstar p (q k₀) hA T fun i => (hT i).trans (hiff i).symm
    obtain ⟨L, hL⟩ := phi_right u p ξ
    have h2 : L (∑ i ∈ T, g i • u i) = 0 := by
      rw [← h1, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hL]; rfl
    rw [← hr, map_sum, Finset.sum_eq_single k₀] at h2
    · rw [map_smul, ← hL] at h2
      exact (mul_eq_zero.1 h2).resolve_right hA
    · intro k _ hk
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
      rw [map_smul, ← hL]
      have := phi_mem u p ξ k'
      simp only [hp] at this
      rw [this, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hr]
  exact Finset.sum_eq_zero fun k _ => by rw [hr0 k, zero_smul]

/-- Descent from hyperplanes to lines. -/
lemma flat_zero {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2))
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (g : ι → ℝ) (hg : ∑ i, g i • u i = 0)
    (hhyp : ∀ q : Fin (m + 1) → ι, LinearIndependent ℝ (fun k => u (q k)) → ∀ T : Finset ι,
      (∀ i, i ∈ T ↔ u i ∈ Submodule.span ℝ (Set.range fun k => u (q k))) →
      ∑ i ∈ T, g i • u i = 0) :
    ∀ r : ℕ, r ≤ m → ∀ W : Submodule ℝ (Space (m + 2)),
      Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ W} = W →
      Module.finrank ℝ W + r = m + 1 → ∀ T : Finset ι, (∀ i, i ∈ T ↔ u i ∈ W) →
      ∑ i ∈ T, g i • u i = 0 := by
  classical
  intro r
  induction r with
  | zero =>
    intro _ W hW hfr T hT
    obtain ⟨f, hf, hfs, hfl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
      {v | v ∈ Set.range u ∧ v ∈ W}
    replace hfs := hfs.trans hW
    have hfr' : Module.finrank ℝ (Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ W}) = m + 1 := by
      rw [hW]; omega
    have hf' : ∀ k, ∃ i, u i = f k := fun k => (hf k).1
    choose q hq using hf'
    have hcomp : (fun k => u (q (Fin.cast hfr'.symm k))) = f ∘ Fin.cast hfr'.symm := by
      funext k; simp [hq]
    refine hhyp (fun k => q (Fin.cast hfr'.symm k)) ?_ T fun i => ?_
    · rw [hcomp]; exact hfl.comp _ (Fin.cast_injective _)
    · have hs : Function.Surjective (Fin.cast hfr'.symm) := (finCongr hfr'.symm).surjective
      rw [hcomp, hs.range_comp, hfs]; exact hT i
  | succ r ih =>
    intro hr W hW hfr T hT
    -- the flat spanned by `W` and `u i`
    let V : ι → Submodule ℝ (Space (m + 2)) := fun i => W ⊔ Submodule.span ℝ {u i}
    have hWV : ∀ i, W ≤ V i := fun i => le_sup_left
    have huV : ∀ i, u i ∈ V i := fun i =>
      (le_sup_right : _ ≤ V i) (Submodule.mem_span_singleton_self _)
    have hVfr : ∀ i, u i ∉ W → Module.finrank ℝ (V i) = Module.finrank ℝ W + 1 := by
      intro i hi
      have h1 := Submodule.finrank_add_le_finrank_add_finrank W (Submodule.span ℝ {u i})
      have h2 : Module.finrank ℝ (Submodule.span ℝ {u i}) ≤ 1 := by
        simpa using finrank_span_le_card (R := ℝ) ({u i} : Set (Space (m + 2)))
      have h3 := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (hWV i) fun h => hi (h ▸ huV i))
      show Module.finrank ℝ ↥(W ⊔ Submodule.span ℝ {u i}) = _
      have h3' : Module.finrank ℝ W < Module.finrank ℝ ↥(W ⊔ Submodule.span ℝ {u i}) := h3
      omega
    have hVeq : ∀ i j, u i ∉ W → u j ∉ W → u i ∈ V j → V i = V j := by
      intro i j hi hj hij
      apply Submodule.eq_of_le_of_finrank_eq
      · exact sup_le (hWV j) ((Submodule.span_singleton_le_iff_mem _ _).2 hij)
      · rw [hVfr i hi, hVfr j hj]
    have hVspan : ∀ i, Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ V i} = V i := by
      intro i
      apply le_antisymm
      · rw [Submodule.span_le]; exact fun v hv => hv.2
      · refine sup_le ?_ ?_
        · conv_lhs => rw [← hW]
          exact Submodule.span_mono fun v hv => ⟨hv.1, hWV i hv.2⟩
        · rw [Submodule.span_singleton_le_iff_mem]
          exact Submodule.subset_span ⟨⟨i, rfl⟩, huV i⟩
    set 𝒱 : Finset (Submodule ℝ (Space (m + 2))) :=
      (Finset.univ.filter fun i => u i ∉ W).image V with h𝒱
    have h𝒱mem : ∀ F ∈ 𝒱, ∃ i, u i ∉ W ∧ V i = F := by
      intro F hF
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hF
      exact ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩
    have hzero : ∀ F ∈ 𝒱, ∑ i with u i ∈ F, g i • u i = 0 := by
      intro F hF
      obtain ⟨i, hi, rfl⟩ := h𝒱mem F hF
      exact ih (by omega) (V i) (hVspan i) (by rw [hVfr i hi]; omega) _ fun j => by simp
    have hcount : ∀ i, (∑ F ∈ 𝒱, if u i ∈ F then g i • u i else 0) =
        (if u i ∈ W then ((𝒱.card : ℝ) - 1) • (g i • u i) else 0) + g i • u i := by
      intro i
      by_cases hi : u i ∈ W
      · rw [if_pos hi, Finset.sum_congr rfl (g := fun _ => g i • u i), Finset.sum_const,
          ← Nat.cast_smul_eq_nsmul ℝ, sub_smul, one_smul, sub_add_cancel]
        intro F hF
        obtain ⟨j, -, rfl⟩ := h𝒱mem F hF
        rw [if_pos (hWV j hi)]
      · rw [if_neg hi, zero_add, Finset.sum_eq_single (V i)]
        · rw [if_pos (huV i)]
        · intro F hF hne
          obtain ⟨j, hj, rfl⟩ := h𝒱mem F hF
          rw [if_neg fun h => hne (hVeq i j hi hj h).symm]
        · intro h
          exact absurd (Finset.mem_image_of_mem V (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)) h
    have hdouble : ∑ F ∈ 𝒱, ∑ i, (if u i ∈ F then g i • u i else 0) = 0 :=
      Finset.sum_eq_zero fun F hF => by rw [← Finset.sum_filter]; exact hzero F hF
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => hcount i, Finset.sum_add_distrib, hg,
      add_zero, ← Finset.sum_filter, ← Finset.smul_sum] at hdouble
    have hT' : T = Finset.univ.filter fun i => u i ∈ W := by ext i; simp [hT]
    rw [hT']
    refine (smul_eq_zero.1 hdouble).resolve_left ?_
    -- there are at least two flats above `W`
    have hnot : ∀ W' : Submodule ℝ (Space (m + 2)), Module.finrank ℝ W' < m + 2 →
        ∃ i, u i ∉ W' := by
      intro W' hW'
      by_contra hcon
      push Not at hcon
      have h1 : (⊤ : Submodule ℝ (Space (m + 2))) ≤ W' := by
        rw [← hsp, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hcon i
      rw [top_le_iff.1 h1, finrank_top, Module.finrank_fin_fun] at hW'
      exact lt_irrefl _ hW'
    obtain ⟨i, hi⟩ := hnot W (by omega)
    obtain ⟨j, hj⟩ := hnot (V i) (by rw [hVfr i hi]; omega)
    have hjW : u j ∉ W := fun h => hj (hWV i h)
    have h2 : 1 < 𝒱.card := Finset.one_lt_card.2
      ⟨V i, Finset.mem_image_of_mem V (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩),
        V j, Finset.mem_image_of_mem V (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjW⟩),
        fun h => hj (h ▸ huV j)⟩
    have h3 : (1 : ℝ) < 𝒱.card := by exact_mod_cast h2
    exact (sub_pos.2 h3).ne'

lemma sum_cons2 {m : ℕ} {ι : Type} [Fintype ι] (G : (Fin (m + 2) → ι) → ℝ) :
    ∑ f, G f = ∑ p : Fin m → ι, ∑ i, ∑ j, G (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 2) => ι)).sum_comp, Fintype.sum_prod_type]
  have : ∀ i : ι, ∑ f' : Fin (m + 1) → ι, G (Fin.cons i f') =
      ∑ p : Fin m → ι, ∑ j, G (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι)) := by
    intro i
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ι)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    rfl
  calc _ = ∑ i : ι, ∑ f' : Fin (m + 1) → ι, G (Fin.cons i f') := rfl
    _ = _ := by rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]

/-- Finite inequality for balanced odd masses with equality case. -/
lemma odd_part (m : ℕ) (ι : Type) [Fintype ι] (u : ι → Space (m + 2))
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j])
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (ξ : Space (m + 2)) (hξ : generic u ξ)
    (c : Fin m → ι → ℝ) (hc : ∀ k i, 0 < c k i) (g : ι → ℝ) (hg : ∑ i, g i • u i = 0) :
      0 ≤ ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        ((vsign u ξ f 0 * g (f 0)) * ((vsign u ξ f 1 * g (f 1)) *
          ∏ k : Fin m, c k (f k.succ.succ))) ∧
      (∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        ((vsign u ξ f 0 * g (f 0)) * ((vsign u ξ f 1 * g (f 1)) *
          ∏ k : Fin m, c k (f k.succ.succ))) = 0 → g = 0) := by
  classical
  have hrow : ∀ (p : Fin m → ι) i j, rows u (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι)) =
      Matrix.of (Fin.cons (u i) (Fin.cons (u j) (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
        Fin (m + 2) → Space (m + 2)) := by
    intro p i j
    ext a b
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a <;> simp [rows]
  have hd : ∀ (p : Fin m → ι) i j,
      (rows u (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι))).det = phi u p (u i) (u j) := by
    intro p i j; rw [hrow]; rfl
  have hd0 : ∀ (p : Fin m → ι) i j,
      ((rows u (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι))).updateRow 0 ξ).det =
        phi u p ξ (u j) := by
    intro p i j
    rw [hrow]; unfold phi; congr 1
    ext a b
    refine Fin.cases ?_ (fun a => ?_) a
    · simp
    · simp
  have hd1 : ∀ (p : Fin m → ι) i j,
      ((rows u (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι))).updateRow 1 ξ).det =
        phi u p (u i) ξ := by
    intro p i j
    rw [hrow]; unfold phi; congr 1
    ext a b
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
    · simp [Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply]
    · have : (a.succ.succ : Fin (m + 2)) ≠ 1 := by
        intro h; exact Fin.succ_ne_zero a (Fin.succ_injective _ (by simpa using h))
      simp [Matrix.updateRow_apply, this]
  have hgj : ∀ (p : Fin m → ι) i j, phi u p (u i) (u j) ≠ 0 → phi u p ξ (u j) ≠ 0 := by
    intro p i j h
    rw [← hd0 p i j]; exact hξ _ 0 (by rw [hd]; exact h)
  have hsign : ∀ d x y : ℝ, |d| * (Real.sign (x * d) * Real.sign (-y * d)) =
      -(|d| * (Real.sign y * Real.sign x)) := by
    intro d x y
    have hm : ∀ a b : ℝ, Real.sign (a * b) = Real.sign a * Real.sign b := by
      intro a b
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · rcases lt_trichotomy b 0 with hb | rfl | hb
        · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb), Real.sign_of_neg ha,
            Real.sign_of_neg hb]; ring
        · simp
        · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb), Real.sign_of_neg ha,
            Real.sign_of_pos hb]; ring
      · simp
      · rcases lt_trichotomy b 0 with hb | rfl | hb
        · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb), Real.sign_of_pos ha,
            Real.sign_of_neg hb]; ring
        · simp
        · rw [Real.sign_of_pos (mul_pos ha hb), Real.sign_of_pos ha,
            Real.sign_of_pos hb]; ring
    rw [hm, hm, Real.sign_neg]
    rcases eq_or_ne d 0 with rfl | h
    · simp
    · rcases Real.sign_apply_eq_of_ne_zero d h with h | h <;> rw [h] <;> ring
  have hsum : ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        ((vsign u ξ f 0 * g (f 0)) * ((vsign u ξ f 1 * g (f 1)) *
          ∏ k : Fin m, c k (f k.succ.succ))) =
      ∑ p : Fin m → ι, (∏ k, c k (p k)) *
        (-∑ i, ∑ j, |phi u p (u i) (u j)| * (Real.sign (phi u p ξ (u i)) * g i) *
          (Real.sign (phi u p ξ (u j)) * g j)) := by
    rw [sum_cons2]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold vsign
    rw [hd, hd0, hd1, phi_swap u p (u i) ξ]
    have h := hsign (phi u p (u i) (u j)) (phi u p ξ (u j)) (phi u p ξ (u i))
    have e1 : (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι) : Fin (m + 2) → ι) 1 = j := by
      rw [← Fin.succ_zero_eq_one]; simp
    simp only [Fin.cons_zero, Fin.cons_succ, e1]
    linear_combination (g i * g j * ∏ k, c k (p k)) * h
  have hT := fun p => plane_term u p ξ g hg
  have hcp : ∀ p : Fin m → ι, 0 < ∏ k, c k (p k) := fun p => Finset.prod_pos fun k _ => hc k _
  rw [hsum]
  refine ⟨Finset.sum_nonneg fun p _ => mul_nonneg (hcp p).le (hT p).1, fun h0 => ?_⟩
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    fun p _ => mul_nonneg (hcp p).le (hT p).1).1 h0
  have hstar := fun p => (hT p).2 ((mul_eq_zero.1 (hz p (Finset.mem_univ p))).resolve_left (hcp p).ne')
  have hflat := flat_zero u hsp g hg (hyper_zero u hsp ξ hgj g hstar) m le_rfl
  funext i
  have hne : u i ≠ 0 := by
    by_cases h : ∃ j, i ≠ j
    · obtain ⟨j, hj⟩ := h
      exact (hind i j hj).ne_zero 0
    · push Not at h
      intro h0
      have h1 : (⊤ : Submodule ℝ (Space (m + 2))) ≤ ⊥ := by
        rw [← hsp, Submodule.span_le]; rintro _ ⟨j, rfl⟩; rw [← h j, h0]; exact Submodule.zero_mem _
      have h2 := congrArg (fun W : Submodule ℝ (Space (m + 2)) => Module.finrank ℝ W) (le_bot_iff.1 h1)
      simp at h2
  have h := hflat (Submodule.span ℝ {u i}) (by
      apply le_antisymm
      · rw [Submodule.span_le]; exact fun v hv => hv.2
      · exact Submodule.span_mono (by
          rintro _ rfl; exact ⟨⟨i, rfl⟩, Submodule.mem_span_singleton_self _⟩))
    (by rw [finrank_span_singleton hne]; omega) {i} (fun j => by
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl; exact Submodule.mem_span_singleton_self _
      · intro hj
        by_contra hne'
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hj
        exact ((LinearIndependent.pair_iff' hne).1 (hind i j (Ne.symm hne'))) r hr)
  rw [Finset.sum_singleton] at h
  exact (smul_eq_zero.1 h).resolve_right hne
/-! ### The reduction -/

lemma core (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (m : ℕ) (hm : 3 ≤ m + 2)
    (E : Lines (m + 2)) (hE : spanningLines E) (C₀ : Polytope (m + 2))
    (hC₀ : coneRepresentative E C₀) (C : Fin m → Polytope (m + 2))
    (hC : ∀ i, coneRepresentative E (C i)) (x : Combination (m + 2) 1)
    (hx : allowedCombination E x) (hv : vanishesAfter x (C₀ :: List.ofFn C)) :
    0 ≤ hodgeValue x (List.ofFn C) ∧ (hodgeValue x (List.ofFn C) = 0 → vanishesAfter x []) := by
  obtain ⟨u, hu⟩ := exists_unit E hE
  obtain ⟨ξ, hξ⟩ := exists_generic u
  have hind := unit_indep E hE u hu
  have hsp := unit_span E hE u hu
  obtain ⟨hbal, hpair⟩ := h3 (m + 2) hm E hE u hu
  set c₀ : E → ℝ := fun L => facetMass C₀.val (u L) with hc₀
  set c : Fin m → E → ℝ := fun k L => facetMass (C k).val (u L) with hc
  have hc₀p : ∀ L, 0 < c₀ L := fun L => (cone_mass (by omega) E hE u hu C₀ hC₀ L).2
  have hcp : ∀ k L, 0 < c k L := fun k L => (cone_mass (by omega) E hE u hu (C k) (hC k) L).2
  set α : E → ℝ := fun L => (x.map (fun a => a.1 * facetMass (a.2 0).val (u L))).sum with hα
  set β : E → ℝ := fun L => (x.map (fun a => a.1 * facetMass (a.2 0).val (-u L))).sum with hβ
  set e : E → ℝ := fun L => (α L + β L) / 2 with he
  set g : E → ℝ := fun L => (α L - β L) / 2 with hg
  -- mass of a cone representative at a signed conormal
  have hcone : ∀ D : Polytope (m + 2), coneRepresentative E D → ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∀ L, facetMass D.val (s • u L) = facetMass D.val (u L) := by
    rintro D hD s (rfl | rfl) L
    · rw [one_smul]
    · rw [neg_one_smul]; exact (cone_mass (by omega) E hE u hu D hD L).1
  have hxs : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ L,
      (x.map (fun a => a.1 * facetMass (a.2 0).val (s • u L))).sum = e L + s * g L := by
    rintro s (rfl | rfl) L
    · simp only [one_smul, he, hg]; show α L = _; ring
    · simp only [neg_one_smul, he, hg]; show β L = _; ring
  have hxr : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ L,
      (x.map (fun a => a.1 * facetMass (refl (a.2 0)).val (s • u L))).sum = e L - s * g L := by
    intro s hs L
    have := hxs (-s) (by rcases hs with rfl | rfl <;> simp) L
    simp only [refl_mass, ← neg_smul]
    rw [this]; ring
  -- balance of the odd part
  have hgbal : ∑ L, g L • u L = 0 := by
    have key : ∀ l : Combination (m + 2) 1, allowedCombination E l →
        ∑ L : E, ((l.map (fun a => a.1 * facetMass (a.2 0).val (u L))).sum -
          (l.map (fun a => a.1 * facetMass (a.2 0).val (-u L))).sum) • u L = 0 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a l ih =>
        intro hl
        have h1' := ih fun b hb i => hl b (List.mem_cons_of_mem _ hb) i
        have h2' := congrArg (fun v => a.1 • v) (hbal (a.2 0) (hl a List.mem_cons_self 0))
        simp only [smul_zero, Finset.smul_sum] at h2'
        have h3' := congrArg₂ (· + ·) h2' h1'
        simp only [add_zero] at h3'
        rw [← h3', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun L _ => ?_
        simp only [List.map_cons, List.sum_cons, smul_smul, ← add_smul]
        congr 1; ring
    have h := congrArg (fun v => (1 / 2 : ℝ) • v) (key x hx)
    simp only [smul_zero, Finset.smul_sum, smul_smul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun L _ => ?_
    congr 1
    simp only [hg, hα, hβ]; ring
  -- vertex formula for a product `P * P' * C`
  have hform : ∀ P P' : Polytope (m + 2), supportedBy E P → supportedBy E P' →
      scalarProduct (generatorFactors (P :: P' :: List.ofFn C)) =
        ∑ f : Fin (m + 2) → E, |(rows u f).det| *
          (facetMass P.val (vsign u ξ f 0 • u (f 0)) *
            (facetMass P'.val (vsign u ξ f 1 • u (f 1)) *
              ∏ k : Fin m, c k (f k.succ.succ))) := by
    intro P P' hP hP'
    have h := h1 (m + 2) hm E hE u hu ξ hξ
      (Fin.cons P (Fin.cons P' C) : Fin (m + 2) → Polytope (m + 2)) (by
        intro i
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
        · simpa using hP
        · simpa using hP'
        · simpa using (hC i).1)
    rw [List.ofFn_cons, List.ofFn_cons] at h
    rw [h]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hd : (rows u f).det = 0
    · simp [hd]
    · congr 1
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one]
      congr 2
      refine Finset.prod_congr rfl fun k _ => ?_
      exact hcone (C k) (hC k) _ (vsign_cases u ξ hξ f hd _) _
  -- primitivity
  have hprim : ∑ f : Fin (m + 2) → E, |(rows u f).det| *
      (e (f 0) * (c₀ (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) = 0 := by
    obtain ⟨Q, hQ⟩ := exists_volume (m + 2)
    have hz : (x.map (fun a => a.1 *
        scalarProduct (generatorFactors (a.2 0 :: C₀ :: List.ofFn C)))).sum = 0 := by
      unfold vanishesAfter at hv
      have hlen : 1 + (C₀ :: List.ofFn C).length = m + 2 := by simp; omega
      simp only [hlen, le_refl, if_true] at hv
      have hQ' := hv Q
      have hterm : ∀ a : ℝ × (Fin 1 → Polytope (m + 2)),
          a.1 * scalarProduct (generatorFactors (List.ofFn a.2 ++ C₀ :: List.ofFn C) ++
            [(m + 2, Q.val)]) =
          (a.1 * scalarProduct (generatorFactors (a.2 0 :: C₀ :: List.ofFn C))) *
            (volume Q.val).toReal := by
        intro a
        have h := h2 (m + 2) hm
          (Fin.cons (a.2 0) (Fin.cons C₀ C) : Fin (m + 2) → Polytope (m + 2)) Q
        rw [List.ofFn_cons, List.ofFn_cons] at h
        have hl : List.ofFn a.2 ++ C₀ :: List.ofFn C = a.2 0 :: C₀ :: List.ofFn C := by simp
        rw [hl, h]; ring
      simp only [hterm] at hQ'
      rw [list_sum_mul] at hQ'
      exact (mul_eq_zero.1 hQ').resolve_right hQ
    have hz2 : (x.map (fun a => a.1 *
        scalarProduct (generatorFactors (a.2 0 :: C₀ :: List.ofFn C)))).sum =
        ∑ f : Fin (m + 2) → E, |(rows u f).det| *
          ((e (f 0) + vsign u ξ f 0 * g (f 0)) *
            (c₀ (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) := by
      have hstep : x.map (fun a => a.1 *
          scalarProduct (generatorFactors (a.2 0 :: C₀ :: List.ofFn C))) =
          x.map (fun a => ∑ f : Fin (m + 2) → E,
            (a.1 * facetMass (a.2 0).val (vsign u ξ f 0 • u (f 0))) *
            (|(rows u f).det| * (facetMass C₀.val (vsign u ξ f 1 • u (f 1)) *
              ∏ k : Fin m, c k (f k.succ.succ)))) := by
        refine List.map_congr_left fun a ha => ?_
        rw [hform _ _ (hx a ha 0) hC₀.1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [hstep, list_sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [list_sum_mul]
      by_cases hd : (rows u f).det = 0
      · simp [hd]
      · rw [hxs _ (vsign_cases u ξ hξ f hd _), hcone C₀ hC₀ _ (vsign_cases u ξ hξ f hd _)]
        ring
    rw [hz] at hz2
    have hodd := odd_pair u ξ g hgbal (fun p => c₀ (p 0) * ∏ k : Fin m, c k (p k.succ))
    simp only [Fin.succ_zero_eq_one] at hodd
    have hsplit : ∑ f : Fin (m + 2) → E, |(rows u f).det| *
          ((e (f 0) + vsign u ξ f 0 * g (f 0)) *
            (c₀ (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) =
        ∑ f : Fin (m + 2) → E, |(rows u f).det| *
          (e (f 0) * (c₀ (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) +
        ∑ f : Fin (m + 2) → E, |(rows u f).det| *
          ((vsign u ξ f 0 * g (f 0)) * (c₀ (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [hsplit, hodd, add_zero] at hz2
    exact hz2.symm
  obtain ⟨hev, hev0⟩ := h4 m E u hind hsp c₀ c hc₀p hcp e hprim
  obtain ⟨hod, hod0⟩ := odd_part m E u hind hsp ξ hξ c hcp g hgbal
  -- the Hodge value
  have hval : hodgeValue x (List.ofFn C) =
      -(∑ f : Fin (m + 2) → E, |(rows u f).det| *
        (e (f 0) * (e (f 1) * ∏ k : Fin m, c k (f k.succ.succ)))) +
      ∑ f : Fin (m + 2) → E, |(rows u f).det| *
        ((vsign u ξ f 0 * g (f 0)) * ((vsign u ξ f 1 * g (f 1)) *
          ∏ k : Fin m, c k (f k.succ.succ))) := by
    have hin : ∀ a ∈ x, (x.map (fun b => (-1 : ℝ) ^ 1 * a.1 * b.1 *
        scalarProduct (reflectedFactors (List.ofFn a.2) ++
          generatorFactors (List.ofFn b.2 ++ List.ofFn C)))).sum =
        ∑ f : Fin (m + 2) → E,
          (a.1 * facetMass (refl (a.2 0)).val (vsign u ξ f 0 • u (f 0))) *
          (-(|(rows u f).det| * ((e (f 1) + vsign u ξ f 1 * g (f 1)) *
              ∏ k : Fin m, c k (f k.succ.succ)))) := by
      intro a ha
      have hstep : x.map (fun b => (-1 : ℝ) ^ 1 * a.1 * b.1 *
          scalarProduct (reflectedFactors (List.ofFn a.2) ++
            generatorFactors (List.ofFn b.2 ++ List.ofFn C))) =
          x.map (fun b => ∑ f : Fin (m + 2) → E,
            (b.1 * facetMass (b.2 0).val (vsign u ξ f 1 • u (f 1))) *
            (-(a.1 * facetMass (refl (a.2 0)).val (vsign u ξ f 0 • u (f 0)) *
              (|(rows u f).det| * ∏ k : Fin m, c k (f k.succ.succ))))) := by
        refine List.map_congr_left fun b hb => ?_
        have hl : reflectedFactors (List.ofFn a.2) ++
            generatorFactors (List.ofFn b.2 ++ List.ofFn C) =
            generatorFactors (refl (a.2 0) :: b.2 0 :: List.ofFn C) := by
          simp [reflectedFactors, generatorFactors, refl]
        rw [hl, hform _ _ (refl_supported E _ (hx a ha 0)) (hx b hb 0), Finset.mul_sum]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [hstep, list_sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [list_sum_mul]
      by_cases hd : (rows u f).det = 0
      · simp [hd]
      · rw [hxs _ (vsign_cases u ξ hξ f hd _)]; ring
    unfold hodgeValue
    rw [List.map_congr_left hin, list_sum_comm]
    have hm1 := mixed_swap u ξ e g c
    have hall : ∀ f : Fin (m + 2) → E, (x.map (fun a =>
          (a.1 * facetMass (refl (a.2 0)).val (vsign u ξ f 0 • u (f 0))) *
          (-(|(rows u f).det| * ((e (f 1) + vsign u ξ f 1 * g (f 1)) *
              ∏ k : Fin m, c k (f k.succ.succ)))))).sum =
        -(|(rows u f).det| * (e (f 0) * (e (f 1) * ∏ k : Fin m, c k (f k.succ.succ)))) +
        |(rows u f).det| * ((vsign u ξ f 0 * g (f 0)) * ((vsign u ξ f 1 * g (f 1)) *
          ∏ k : Fin m, c k (f k.succ.succ))) +
        (|(rows u f).det| *
          ((vsign u ξ f 0 * g (f 0)) * (e (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) -
        |(rows u f).det| *
          (e (f 0) * ((vsign u ξ f 1 * g (f 1)) * ∏ k : Fin m, c k (f k.succ.succ)))) := by
      intro f
      rw [list_sum_mul]
      by_cases hd : (rows u f).det = 0
      · simp [hd]
      · rw [hxr _ (vsign_cases u ξ hξ f hd _)]; ring
    rw [Finset.sum_congr rfl fun f _ => hall f, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hm1, sub_self, add_zero, Finset.sum_neg_distrib]
  refine ⟨by rw [hval]; linarith, fun h0 => ?_⟩
  rw [hval] at h0
  have he0 := hev0 (by linarith)
  have hg0 := hod0 (by linarith)
  have hαβ : ∀ L, α L = 0 ∧ β L = 0 := fun L => by
    have h1' : (α L + β L) / 2 = 0 := congrFun he0 L
    have h2' : (α L - β L) / 2 = 0 := congrFun hg0 L
    constructor <;> linarith
  unfold vanishesAfter
  rw [if_pos (by simp)]
  intro Q
  obtain ⟨h, h', hh⟩ := hpair Q
  have hstep : x.map (fun a => a.1 * scalarProduct
      (generatorFactors (List.ofFn a.2 ++ []) ++
        [(1 + ([] : List (Polytope (m + 2))).length, Q.val)])) =
      x.map (fun a => ∑ L : E, ((a.1 * facetMass (a.2 0).val (u L)) * h L +
        (a.1 * facetMass (a.2 0).val (-u L)) * h' L)) := by
    refine List.map_congr_left fun a ha => ?_
    have hl : generatorFactors (List.ofFn a.2 ++ []) ++
        [(1 + ([] : List (Polytope (m + 2))).length, Q.val)] =
        [(m + 2 - 1, (a.2 0).val), (1, Q.val)] := by
      simp [generatorFactors]
    rw [hl, hh _ (hx a ha 0), Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [hstep, list_sum_comm]
  refine Finset.sum_eq_zero fun L _ => ?_
  rw [list_sum_add, list_sum_mul, list_sum_mul]
  have h1' : (x.map (fun a => a.1 * facetMass (a.2 0).val (u L))).sum = 0 := (hαβ L).1
  have h2' : (x.map (fun a => a.1 * facetMass (a.2 0).val (-u L))).sum = 0 := (hαβ L).2
  rw [h1', h2']; ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2504_16678_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 n hn E hE C₀ hC₀ C hC x hx hv
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact core h1 h2 h3 h4 m hn E hE C₀ hC₀ C hC x hx hv

end OMA.R_arxiv_2504_16678_R1_H3_R1_H3_R1

namespace Child0

/-!
# The vertex formula for products of generators

The scalar product is a sum of volumes of cells of a coherent mixed subdivision. A generic
functional gives each cell of full type exactly one tuple of facet conormals, and the cells over
one tuple fill the image of a product of facets.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H1
open MeasureTheory Set Filter Topology OMA.S_arxiv_2504_16678
open scoped Pointwise

section Lexi

variable {I : Type*} [Fintype I]

/-- negative in the lexicographic order given by a list of functionals -/
def Neg : List ((I → ℝ) →ₗ[ℝ] ℝ) → (I → ℝ) → Prop
  | [], _ => False
  | f :: fs, d => f d < 0 ∨ (f d = 0 ∧ Neg fs d)

lemma Neg.smul {fs : List ((I → ℝ) →ₗ[ℝ] ℝ)} {d : I → ℝ} (h : Neg fs d) {e : ℝ} (he : 0 < e) :
    Neg fs (e • d) := by
  induction fs with
  | nil => exact h
  | cons f fs ih =>
    rcases h with h | ⟨h, h'⟩
    · left; rw [map_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg he h
    · right; exact ⟨by rw [map_smul, h, smul_zero], ih h'⟩

lemma exists_min (fs : List ((I → ℝ) →ₗ[ℝ] ℝ)) : ∀ K : Set (I → ℝ), IsCompact K → K.Nonempty →
    ∃ l ∈ K, ∀ m ∈ K, ¬ Neg fs (m - l) := by
  induction fs with
  | nil => rintro K _ ⟨l, hl⟩; exact ⟨l, hl, fun m _ h => h⟩
  | cons f fs ih =>
    intro K hK hKn
    have hf : Continuous f := f.continuous_of_finiteDimensional
    obtain ⟨l0, hl0, hmin⟩ := hK.exists_isMinOn hKn hf.continuousOn
    obtain ⟨l, ⟨hl, hl1⟩, h⟩ := ih (K ∩ {m | f m = f l0})
      (hK.inter_right (isClosed_eq hf continuous_const)) ⟨l0, hl0, rfl⟩
    have hl1 : f l = f l0 := hl1
    refine ⟨l, hl, fun m hm hn => ?_⟩
    have h0 : f l0 ≤ f m := hmin hm
    rcases hn with hn | ⟨hn, hn'⟩
    · rw [map_sub] at hn; linarith
    · rw [map_sub] at hn
      exact h m ⟨hm, show f m = f l0 by linarith⟩ hn'

lemma zero_of_not_neg (fs : List ((I → ℝ) →ₗ[ℝ] ℝ)) (d : I → ℝ) (h1 : ¬ Neg fs d)
    (h2 : ¬ Neg fs (-d)) : ∀ f ∈ fs, f d = 0 := by
  induction fs with
  | nil => intro f hf; simp at hf
  | cons g fs ih =>
    have a1 : ¬ g d < 0 := fun h => h1 (Or.inl h)
    have a2 : ¬ g (-d) < 0 := fun h => h2 (Or.inl h)
    rw [map_neg] at a2
    have a3 : g d = 0 := by linarith
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact a3
    · exact ih (fun h => h1 (Or.inr ⟨a3, h⟩))
        (fun h => h2 (Or.inr ⟨by rw [map_neg, a3, neg_zero], h⟩)) f hf

end Lexi

section Cells

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} (κ : I → Fin k)
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  [FiniteDimensional ℝ Z] (μ : Measure Z) [μ.IsAddHaarMeasure] (w : I → Z)

/-- evaluation of a combination -/
noncomputable def B : (I → ℝ) →ₗ[ℝ] Z := Fintype.linearCombination ℝ w

lemma B_apply (l : I → ℝ) : B w l = ∑ j, l j • w j := Fintype.linearCombination_apply _ _ _

/-- colour sums -/
noncomputable def col : (I → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.pi fun i => ∑ j ∈ Finset.univ.filter (fun j => κ j = i), LinearMap.proj j

lemma col_apply (l : I → ℝ) (i : Fin k) :
    col κ l i = ∑ j ∈ Finset.univ.filter (fun j => κ j = i), l j := by
  simp [col]

/-- the order: first a given cost, then the coordinates -/
noncomputable def ord (c : I → ℝ) : List ((I → ℝ) →ₗ[ℝ] ℝ) :=
  Fintype.linearCombination ℝ c :: (Finset.univ : Finset I).toList.map (fun j => LinearMap.proj j)

lemma zero_of_ord {c d : I → ℝ} (h1 : ¬ Neg (ord c) d) (h2 : ¬ Neg (ord c) (-d)) : d = 0 := by
  have h := zero_of_not_neg _ d h1 h2
  funext j
  refine h (LinearMap.proj j) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, by simp, rfl⟩))

/-- lexicographically minimal representation -/
def Opt (c l : I → ℝ) : Prop :=
  ∀ m : I → ℝ, (∀ j, 0 ≤ m j) → col κ m = col κ l → B w m = B w l → ¬ Neg (ord c) (m - l)

/-- support exactly `τ` -/
def Sup (τ : Finset I) (l : I → ℝ) : Prop := (∀ j ∈ τ, 0 < l j) ∧ ∀ j, j ∉ τ → l j = 0

lemma Sup.nonneg {τ : Finset I} {l : I → ℝ} (h : Sup τ l) (j : I) : 0 ≤ l j := by
  by_cases hj : j ∈ τ
  · exact (h.1 j hj).le
  · exact (h.2 j hj).ge

omit [DecidableEq I] in
lemma small {τ : Finset I} {l d : I → ℝ} (h : ∀ j ∈ τ, 0 < l j) :
    ∃ e : ℝ, 0 < e ∧ ∀ j ∈ τ, 0 < l j + e * d j := by
  have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ j ∈ τ, 0 < l j + e * d j := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hc : Continuous fun e : ℝ => l j + e * d j := by fun_prop
    have : Tendsto (fun e : ℝ => l j + e * d j) (𝓝 0) (𝓝 (l j)) := by simpa using hc.tendsto 0
    exact nhdsWithin_le_nhds (this.eventually (lt_mem_nhds (h j hj)))
  obtain ⟨e, h1, h2⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨e, h2, h1⟩

lemma opt_unique {c l m : I → ℝ} (hl : ∀ j, 0 ≤ l j) (hm : ∀ j, 0 ≤ m j) (h1 : Opt κ w c l)
    (h2 : Opt κ w c m) (hc : col κ m = col κ l) (hB : B w m = B w l) : m = l := by
  have a1 := h1 m hm hc hB
  have a2 := h2 l hl hc.symm hB.symm
  rw [← neg_sub] at a2
  exact sub_eq_zero.mp (zero_of_ord a1 a2)

lemma opt_transfer {τ : Finset I} {c l m : I → ℝ} (hl : Sup τ l) (hm : Sup τ m)
    (h : Opt κ w c l) : Opt κ w c m := by
  intro m' hm' hc hB hn
  obtain ⟨e, he, h1⟩ := small (d := m' - m) hl.1
  refine h (l + e • (m' - m)) (fun j => ?_) ?_ ?_ ?_
  · by_cases hj : j ∈ τ
    · exact (h1 j hj).le
    · have a1 := hl.2 j hj
      have a2 := hm.2 j hj
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, a1, a2, sub_zero, zero_add]
      exact mul_nonneg he.le (hm' j)
  · rw [map_add, map_smul, map_sub, hc, sub_self, smul_zero, add_zero]
  · rw [map_add, map_smul, map_sub, hB, sub_self, smul_zero, add_zero]
  · rw [add_sub_cancel_left]; exact hn.smul he

/-- the support is a cell of the decomposition -/
def Cell (c : I → ℝ) (τ : Finset I) : Prop := ∀ l, Sup τ l → Opt κ w c l

/-- the points in the cell -/
def U (τ : Finset I) (t : Fin k → ℝ) : Set Z := B w '' {l | Sup τ l ∧ col κ l = t}

/-- the sum of the dilated bodies -/
def ZZ (t : Fin k → ℝ) : Set Z := B w '' {l | (∀ j, 0 ≤ l j) ∧ col κ l = t}

omit [MeasurableSpace Z] [BorelSpace Z] in
lemma exists_opt (c : I → ℝ) (t : Fin k → ℝ) {z : Z} (hz : z ∈ ZZ κ w t) :
    ∃ l, (∀ j, 0 ≤ l j) ∧ col κ l = t ∧ B w l = z ∧ Opt κ w c l := by
  obtain ⟨l0, ⟨h0, h1⟩, h2⟩ := hz
  set K : Set (I → ℝ) := {l | (∀ j, 0 ≤ l j) ∧ col κ l = t ∧ B w l = z} with hK
  have hKc : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : I → ℝ)) (b := fun j => t (κ j))) ?_ ?_
    · refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
      · have : {l : I → ℝ | ∀ j, 0 ≤ l j} = ⋂ j, {l | 0 ≤ l j} := by ext; simp
        have h : IsClosed {l : I → ℝ | ∀ j, 0 ≤ l j} := by
          rw [this]
          exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
        exact h
      · exact isClosed_eq (col κ).continuous_of_finiteDimensional continuous_const
      · exact isClosed_eq (B w).continuous_of_finiteDimensional continuous_const
    · rintro l ⟨a1, a2, _⟩
      refine ⟨a1, fun j => ?_⟩
      rw [← a2]
      change l j ≤ col κ l (κ j)
      rw [col_apply]
      exact Finset.single_le_sum (f := l) (fun i _ => a1 i) (by simp)
  obtain ⟨l, ⟨a1, a2, a3⟩, h⟩ := exists_min (ord c) K hKc ⟨l0, h0, h1, h2⟩
  exact ⟨l, a1, a2, a3, fun m m1 m2 m3 => h m ⟨m1, m2.trans a2, m3.trans a3⟩⟩

lemma sup_support {l : I → ℝ} (h : ∀ j, 0 ≤ l j) :
    Sup (Finset.univ.filter fun j => l j ≠ 0) l := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · exact lt_of_le_of_ne (h j) (Ne.symm (Finset.mem_filter.mp hj).2)
  · by_contra h0
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)

/-- directions in a cell of one colour -/
def X (τ : Finset I) (i : Fin k) : Submodule ℝ (I → ℝ) where
  carrier := {d | (∀ j, ¬ (j ∈ τ ∧ κ j = i) → d j = 0) ∧ ∑ j, d j = 0}
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  add_mem' := by
    rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
    exact ⟨fun j hj => by simp [a1 j hj, b1 j hj], by simp [Finset.sum_add_distrib, a2, b2]⟩
  smul_mem' := by
    rintro r a ⟨a1, a2⟩
    exact ⟨fun j hj => by simp [a1 j hj], by simp [← Finset.mul_sum, a2]⟩

/-- colour components of a direction -/
def dec (τ : Finset I) (d : I → ℝ) (h1 : ∀ j, j ∉ τ → d j = 0) (h2 : col κ d = 0) :
    ∀ i, X κ τ i := fun i => ⟨fun j => if κ j = i then d j else 0, by
  refine ⟨fun j hj => ?_, ?_⟩
  · change (if κ j = i then d j else 0) = 0
    split_ifs with h
    · exact h1 j fun hj' => hj ⟨hj', h⟩
    · rfl
  · rw [← Finset.sum_filter, ← col_apply, h2]; rfl⟩

/-- total direction -/
def tot (τ : Finset I) : (∀ i, X κ τ i) →ₗ[ℝ] (I → ℝ) :=
  ∑ i, (X κ τ i).subtype.comp (LinearMap.proj i)

lemma tot_apply (τ : Finset I) (d : ∀ i, X κ τ i) (j : I) :
    tot κ τ d j = (d (κ j)).1 j := by
  have : tot κ τ d j = ∑ i, (d i).1 j := by simp [tot]
  rw [this, Finset.sum_eq_single (κ j)]
  · intro i _ hi
    exact (d i).2.1 j fun h => hi h.2.symm
  · intro h; exact absurd (Finset.mem_univ _) h

lemma tot_dec (τ : Finset I) (d : I → ℝ) (h1 : ∀ j, j ∉ τ → d j = 0) (h2 : col κ d = 0) :
    tot κ τ (dec κ τ d h1 h2) = d := by
  funext j
  rw [tot_apply]
  change (if κ j = κ j then d j else 0) = d j
  rw [if_pos rfl]

lemma tot_supp (τ : Finset I) (d : ∀ i, X κ τ i) (j : I) (hj : j ∉ τ) : tot κ τ d j = 0 := by
  rw [tot_apply]; exact (d (κ j)).2.1 j fun h => hj h.1

lemma tot_col (τ : Finset I) (d : ∀ i, X κ τ i) : col κ (tot κ τ d) = 0 := by
  funext i
  rw [col_apply]
  have h := (d i).2.2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => κ j = i)] at h
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun j => ¬ κ j = i), add_zero] at h
  · rw [Pi.zero_apply, ← h]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [tot_apply, (Finset.mem_filter.mp hj).2]
  · intro j hj
    exact (d i).2.1 j fun h => (Finset.mem_filter.mp hj).2 h.2

/-- scaling by colours on directions -/
def scl (τ : Finset I) (t : Fin k → ℝ) : (∀ i, X κ τ i) →ₗ[ℝ] (∀ i, X κ τ i) :=
  LinearMap.pi fun i => t i • LinearMap.proj i

lemma det_scl (τ : Finset I) (t : Fin k → ℝ) :
    LinearMap.det (scl κ τ t) = ∏ i, t i ^ Module.finrank ℝ (X κ τ i) := by
  set b := Pi.basis fun i => Module.finBasis ℝ (X κ τ i) with hb
  have h1 : ∀ j, scl κ τ t (b j) = t j.1 • b j := by
    rintro ⟨i, a⟩
    funext i'
    change t i' • (b ⟨i, a⟩ i') = t i • (b ⟨i, a⟩ i')
    by_cases h : i' = i
    · rw [h]
    · have : b ⟨i, a⟩ i' = 0 := by rw [hb, Pi.basis_apply]; exact Pi.single_eq_of_ne h _
      rw [this, smul_zero, smul_zero]
  have h2 : LinearMap.toMatrix b b (scl κ τ t) = Matrix.diagonal fun j => t j.1 := by
    ext i j
    rw [LinearMap.toMatrix_apply, h1, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Matrix.diagonal_apply, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), smul_zero]
  rw [← LinearMap.det_toMatrix b, h2, Matrix.det_diagonal, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => by simp

lemma tot_scl (τ : Finset I) (t : Fin k → ℝ) (d : ∀ i, X κ τ i) (j : I) :
    tot κ τ (scl κ τ t d) j = t (κ j) * tot κ τ d j := by
  rw [tot_apply, tot_apply]; rfl

lemma U_scale {c : I → ℝ} {τ : Finset I} (hτ : Cell κ w c τ) {t : Fin k → ℝ} (ht : ∀ i, 0 < t i) :
    (μ (U κ w τ t)).toReal = (μ (U κ w τ 1)).toReal * ∏ i, t i ^ Module.finrank ℝ (X κ τ i) ∧
    (μ (U κ w τ 1) ≠ 0 → Module.finrank ℝ Z = ∑ i, Module.finrank ℝ (X κ τ i) ∧
      ∀ i, ∀ d ∈ X κ τ i, B w d = 0 → d = 0) := by
  have hsc : ∀ {s t : Fin k → ℝ}, (∀ i, 0 < s i) → ∀ {l : I → ℝ}, Sup τ l → col κ l = t →
      Sup τ (fun j => s (κ j) * l j) ∧ col κ (fun j => s (κ j) * l j) = s * t := by
    intro s t hs l hl hc
    refine ⟨⟨fun j hj => mul_pos (hs _) (hl.1 j hj), fun j hj => by
      change s (κ j) * l j = 0
      rw [hl.2 j hj, mul_zero]⟩, ?_⟩
    funext i
    rw [col_apply, Pi.mul_apply, ← hc, col_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  by_cases hne : ∃ l, Sup τ l ∧ col κ l = 1
  swap
  · have e1 : U κ w τ 1 = ∅ := by
      rw [U, image_eq_empty, eq_empty_iff_forall_notMem]; exact fun l hl => hne ⟨l, hl⟩
    have e2 : U κ w τ t = ∅ := by
      rw [U, image_eq_empty, eq_empty_iff_forall_notMem]
      rintro l ⟨h1, h2⟩
      have h3 := hsc (s := t⁻¹) (fun i => inv_pos.mpr (ht i)) h1 h2
      refine hne ⟨_, h3.1, h3.2.trans ?_⟩
      funext i; exact inv_mul_cancel₀ (ht i).ne'
    rw [e1, e2]; simp
  obtain ⟨l0, hl0, hc0⟩ := hne
  set B' : (∀ i, X κ τ i) →ₗ[ℝ] Z := (B w).comp (tot κ τ) with hB'
  have hker : ∀ D : I → ℝ, (∀ j, j ∉ τ → D j = 0) → col κ D = 0 → B w D = 0 → D = 0 := by
    intro D h1 h2 h3
    obtain ⟨e, he, h4⟩ := small (d := D) hl0.1
    have hs : Sup τ (l0 + e • D) := ⟨h4, fun j hj => by simp [hl0.2 j hj, h1 j hj]⟩
    have := opt_unique κ w hl0.nonneg hs.nonneg (hτ _ hl0) (hτ _ hs)
      (by rw [map_add, map_smul, h2, smul_zero, add_zero])
      (by rw [map_add, map_smul, h3, smul_zero, add_zero])
    have h5 : e • D = 0 := by simpa using this
    exact (smul_eq_zero.mp h5).resolve_left he.ne'
  have hinj : Function.Injective B' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    have h1 := hker (tot κ τ d) (tot_supp κ τ d) (tot_col κ τ d) hd
    funext i
    apply Subtype.ext
    funext j
    by_cases hj : κ j = i
    · subst hj; rw [← tot_apply, h1]; rfl
    · exact (d i).2.1 j fun h => hj h.2
  have hdiff : ∀ {s : Fin k → ℝ} {l m : I → ℝ}, Sup τ l → col κ l = s → Sup τ m → col κ m = s →
      ∃ d, tot κ τ d = m - l := by
    intro s l m h1 h2 h3 h4
    exact ⟨_, tot_dec κ τ (m - l) (fun j hj => by simp [h1.2 j hj, h3.2 j hj])
      (by rw [map_sub, h2, h4, sub_self])⟩
  have hsingle : ∀ i, ∀ d ∈ X κ τ i, B w d = 0 → d = 0 := by
    rintro i d ⟨h1, h2⟩ h3
    refine hker d (fun j hj => h1 j fun h => hj h.1) ?_ h3
    funext i'
    rw [col_apply, Pi.zero_apply]
    by_cases hi : i' = i
    · subst hi
      rw [← h2, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rfl
      · exact (h1 j fun h' => h h'.2).symm
    · refine Finset.sum_eq_zero fun j hj => h1 j fun h => hi ?_
      rw [← (Finset.mem_filter.mp hj).2, h.2]
  by_cases hsurj : Function.Surjective B'
  · set e := LinearEquiv.ofBijective B' ⟨hinj, hsurj⟩ with he
    refine ⟨?_, fun _ => ⟨?_, hsingle⟩⟩
    · set A : Z →ₗ[ℝ] Z := (e : _ →ₗ[ℝ] Z) ∘ₗ (scl κ τ t ∘ₗ (e.symm : Z →ₗ[ℝ] _)) with hA
      have hdet : LinearMap.det A = ∏ i, t i ^ Module.finrank ℝ (X κ τ i) := by
        rw [hA, LinearMap.det_conj, det_scl]
      set tl : (I → ℝ) → (I → ℝ) := fun l j => t (κ j) * l j with htl
      have hU : U κ w τ t = (fun z => (B w (tl l0) - A (B w l0)) + z) '' (A '' U κ w τ 1) := by
        have key : ∀ l, Sup τ l → col κ l = 1 →
            (B w (tl l0) - A (B w l0)) + A (B w l) = B w (tl l) := by
          intro l h1 h2
          obtain ⟨d, hd⟩ := hdiff hl0 hc0 h1 h2
          have h3 : B w l = B w l0 + e d := by
            change _ = _ + B w (tot κ τ d)
            rw [hd, map_sub]; abel
          have h4 : tl l = tl l0 + tot κ τ (scl κ τ t d) := by
            funext j
            rw [Pi.add_apply, tot_scl, hd]
            simp only [htl, Pi.sub_apply]; ring
          have h5 : A (e d) = B w (tot κ τ (scl κ τ t d)) := by
            change e (scl κ τ t (e.symm (e d))) = _
            rw [e.symm_apply_apply]; rfl
          rw [h3, h4, map_add, map_add, h5]; abel
        ext z
        constructor
        · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
          have h3 := hsc (s := t⁻¹) (fun i => inv_pos.mpr (ht i)) h1 h2
          have h4 : t⁻¹ * t = 1 := by funext i; exact inv_mul_cancel₀ (ht i).ne'
          refine ⟨_, ⟨_, ⟨_, ⟨h3.1, h3.2.trans h4⟩, rfl⟩, rfl⟩, ?_⟩
          refine (key _ h3.1 (h3.2.trans h4)).trans ?_
          congr 1
          funext j
          simp only [htl, Pi.inv_apply]
          rw [← mul_assoc, mul_inv_cancel₀ (ht _).ne', one_mul]
        · rintro ⟨_, ⟨_, ⟨l, ⟨h1, h2⟩, rfl⟩, rfl⟩, rfl⟩
          have h3 := hsc ht h1 h2
          exact ⟨_, ⟨h3.1, h3.2.trans (mul_one _)⟩, (key l h1 h2).symm⟩
      rw [hU, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, hdet,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_of_pos (Finset.prod_pos fun i _ => pow_pos (ht i) _), mul_comm]
    · rw [← e.finrank_eq, Module.finrank_pi_fintype]
  · have hz : ∀ s : Fin k → ℝ, μ (U κ w τ s) = 0 := by
      intro s
      by_cases hs : ∃ l, Sup τ l ∧ col κ l = s
      · obtain ⟨l, h1, h2⟩ := hs
        have hsub : U κ w τ s ⊆ (fun z => B w l + z) '' (LinearMap.range B' : Set Z) := by
          rintro _ ⟨m, ⟨h3, h4⟩, rfl⟩
          obtain ⟨d, hd⟩ := hdiff h1 h2 h3 h4
          refine ⟨B' d, ⟨d, rfl⟩, ?_⟩
          change B w l + B w (tot κ τ d) = _
          rw [hd, map_sub]; abel
        refine measure_mono_null hsub ?_
        rw [image_add_left, measure_preimage_add]
        exact Measure.addHaar_submodule μ _ fun h => hsurj (LinearMap.range_eq_top.mp h)
      · have : U κ w τ s = ∅ := by
          rw [U, image_eq_empty, eq_empty_iff_forall_notMem]; exact fun l hl => hs ⟨l, hl⟩
        rw [this, measure_empty]
    rw [hz, hz]
    exact ⟨by simp, fun h => absurd rfl h⟩

lemma U_convex (τ : Finset I) (t : Fin k → ℝ) : Convex ℝ (U κ w τ t) := by
  refine Convex.linear_image ?_ (B w)
  rintro x ⟨⟨x1, x2⟩, x3⟩ y ⟨⟨y1, y2⟩, y3⟩ a b ha hb hab
  refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
  · have := x1 j hj
    have := y1 j hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; simpa
    · have := mul_pos ha (x1 j hj)
      have := mul_nonneg hb (y1 j hj).le
      linarith
  · simp [x2 j hj, y2 j hj]
  · rw [map_add, map_smul, map_smul, x3, y3, ← add_smul, hab, one_smul]

open Classical in
/-- the volume is a sum of monomials with nonnegative coefficients -/
lemma vol_cells (c : I → ℝ) (t : Fin k → ℝ) (ht : ∀ i, 0 < t i) :
    (μ (ZZ κ w t)).toReal = ∑ τ ∈ Finset.univ.filter (fun τ => Cell κ w c τ),
      (μ (U κ w τ 1)).toReal * ∏ i, t i ^ Module.finrank ℝ (X κ τ i) := by
  have hU : ZZ κ w t = ⋃ τ ∈ Finset.univ.filter (fun τ => Cell κ w c τ), U κ w τ t := by
    ext z
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · intro hz
      obtain ⟨l, h1, h2, h3, h4⟩ := exists_opt κ w c t hz
      exact ⟨_, fun m hm => opt_transfer κ w (sup_support h1) hm h4, l, ⟨sup_support h1, h2⟩, h3⟩
    · rintro ⟨τ, _, l, ⟨h1, h2⟩, h3⟩
      exact ⟨l, ⟨h1.nonneg, h2⟩, h3⟩
  have hd : Set.Pairwise (↑(Finset.univ.filter (fun τ => Cell κ w c τ)) : Set (Finset I))
      (Function.onFun (AEDisjoint μ) fun τ => U κ w τ t) := by
    intro τ hτ σ hσ hne
    apply Disjoint.aedisjoint
    rw [Set.disjoint_left]
    rintro z ⟨l, ⟨h1, h2⟩, h3⟩ ⟨m, ⟨h4, h5⟩, h6⟩
    have hτ := (Finset.mem_filter.mp (Finset.mem_coe.mp hτ)).2
    have hσ := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2
    have := opt_unique κ w h1.nonneg h4.nonneg (hτ _ h1) (hσ _ h4) (h5.trans h2.symm)
      (h6.trans h3.symm)
    subst this
    apply hne
    ext j
    constructor
    · intro hj; by_contra hj'; exact (h1.1 j hj).ne' (h4.2 j hj')
    · intro hj; by_contra hj'; exact (h4.1 j hj).ne' (h1.2 j hj')
  have hfin : ∀ τ, μ (U κ w τ t) ≠ ⊤ := by
    intro τ
    have hb : Bornology.IsBounded {l : I → ℝ | Sup τ l ∧ col κ l = t} := by
      refine (isCompact_Icc (a := (0 : I → ℝ)) (b := fun j => t (κ j))).isBounded.subset ?_
      rintro l ⟨a1, a2⟩
      refine ⟨a1.nonneg, fun j => ?_⟩
      rw [← a2]
      change l j ≤ col κ l (κ j)
      rw [col_apply]
      exact Finset.single_le_sum (f := l) (fun i _ => a1.nonneg i) (by simp)
    have hK := hb.isCompact_closure.image (B w).continuous_of_finiteDimensional
    exact ((measure_mono (image_mono subset_closure)).trans_lt hK.measure_lt_top).ne
  rw [hU, measure_biUnion_finset₀ hd fun τ _ => (U_convex κ w τ t).nullMeasurableSet μ,
    ENNReal.toReal_sum fun τ _ => hfin τ]
  exact Finset.sum_congr rfl fun τ hτ => (U_scale κ μ w (Finset.mem_filter.mp hτ).2 ht).1

end Cells

section Bodies

variable {m n : ℕ}

section Poly
open Polynomial

lemma pw_eq (n d s : ℕ) : projectionWeight n d s =
    (Lagrange.basis (Finset.Icc 1 (n+1)) (fun j : ℕ => (j : ℝ)) s).coeff d := by
  unfold projectionWeight Lagrange.basis Lagrange.basisDivisor
  simp only [mul_comm]

/-- the weights extract a coefficient -/
lemma pw_coeff (n d : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ n) :
    ∑ s : Fin (n+1), projectionWeight n d (s.val+1) * q.eval (((s.val+1 : ℕ) : ℝ)) = q.coeff d := by
  have hdeg : q.degree < (Finset.Icc 1 (n+1)).card := by
    rw [Nat.card_Icc]
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast (by omega : q.natDegree < n + 1 + 1 - 1)
  have h := Lagrange.eq_interpolate (s := Finset.Icc 1 (n+1)) (v := fun j : ℕ => (j : ℝ))
    (fun a _ b _ hab => Nat.cast_injective hab) hdeg
  conv_rhs => rw [h, Lagrange.interpolate_apply, finset_sum_coeff]
  rw [Fin.sum_univ_eq_sum_range (fun s => projectionWeight n d (s+1) * q.eval (((s+1 : ℕ) : ℝ)))]
  rw [← Finset.sum_image (s := Finset.range (n+1)) (g := fun s => s + 1)
    (f := fun s => projectionWeight n d s * q.eval ((s : ℕ) : ℝ))
    (fun a _ b _ hab => by simpa using hab)]
  have : (Finset.range (n+1)).image (fun s => s + 1) = Finset.Icc 1 (n+1) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ha, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
  rw [this]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_C_mul, pw_eq, mul_comm]

end Poly

/-- the translation set -/
def TS (A : Set (Space n)) (l : List (Set (Space n))) : Set (Fin l.length → Space n) :=
  {z | ∃ x ∈ A, ∀ i, x - z i ∈ l.get i}

lemma rtv_cons (A : Set (Space n)) (l : List (Set (Space n))) :
    relativeTranslationVolume (A :: l) = (volume (TS A l)).toReal := rfl

/-- the scalar product as an iterated sum -/
noncomputable def S : List (Factor n) → (List (Set (Space n)) → ℝ) → ℝ
  | [], φ => φ []
  | p :: L, φ => ∑ s : Fin (n+1), projectionWeight n p.1 (s.val+1) *
      S L (fun l => φ ((((s.val+1 : ℕ) : ℝ) • p.2) :: l))

lemma sum_S (L : List (Factor n)) : ∀ φ : List (Set (Space n)) → ℝ,
    ∑ t : Fin L.length → Fin (n+1),
      (∏ i : Fin L.length, projectionWeight n (L.get i).1 ((t i).val+1)) *
        φ (List.ofFn fun i : Fin L.length => (((t i).val+1 : ℕ) : ℝ) • (L.get i).2) = S L φ := by
  induction L with
  | nil =>
    intro φ
    change ∑ t : Fin 0 → Fin (n+1), (∏ i : Fin 0, _) * φ [] = φ []
    simp
  | cons p L ih =>
    intro φ
    change ∑ t : Fin (L.length + 1) → Fin (n+1), _ = _
    rw [← (Fin.consEquiv (fun _ : Fin (L.length + 1) => Fin (n+1))).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc]
    congr 1
    · exact Fin.prod_univ_succ _
    · exact congrArg φ (List.ofFn_succ)

lemma sp_eq (L : List (Factor n)) : scalarProduct L = S L relativeTranslationVolume :=
  sum_S L _

section Hull
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
lemma mem_smul_hull {S : Finset Z} (hS : S.Nonempty) {c : ℝ} (hc : 0 ≤ c) (x : Z) :
    x ∈ c • convexHull ℝ (S : Set Z) ↔
      ∃ w : Z → ℝ, (∀ y ∈ S, 0 ≤ w y) ∧ ∑ y ∈ S, w y = c ∧ ∑ y ∈ S, w y • y = x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, h1, h2, h3⟩ := Finset.mem_convexHull'.mp hy
    refine ⟨fun y => c * w y, fun y hy => mul_nonneg hc (h1 y hy), ?_, ?_⟩
    · rw [← Finset.mul_sum, h2, mul_one]
    · simp_rw [mul_smul]
      rw [← Finset.smul_sum, h3]
  · rintro ⟨w, h1, h2, rfl⟩
    rcases hc.eq_or_lt with rfl | hc
    · have h0 : ∀ y ∈ S, w y = 0 := (Finset.sum_eq_zero_iff_of_nonneg h1).mp h2
      rw [Finset.sum_eq_zero fun y hy => by rw [h0 y hy, zero_smul]]
      obtain ⟨y, hy⟩ := hS
      exact ⟨y, subset_convexHull ℝ _ hy, zero_smul _ _⟩
    · refine ⟨∑ y ∈ S, (w y / c) • y, Finset.mem_convexHull'.mpr ⟨fun y => w y / c,
        fun y hy => div_nonneg (h1 y hy) hc.le, ?_, rfl⟩, ?_⟩
      · rw [← Finset.sum_div, h2, div_self hc.ne']
      · change c • _ = _
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ hc.ne']

end Hull


lemma pw_mono (n d e : ℕ) (he : e ≤ n) :
    ∑ s : Fin (n+1), projectionWeight n d (s.val+1) * (((s.val+1 : ℕ) : ℝ)) ^ e =
      if d = e then 1 else 0 := by
  have h := pw_coeff n d (Polynomial.X ^ e) (by rw [Polynomial.natDegree_X_pow]; exact he)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow] at h
  exact h

lemma S_ofFn : ∀ (m : ℕ) (f : Fin m → Factor n) (φ : List (Set (Space n)) → ℝ),
    S (List.ofFn f) φ = ∑ t : Fin m → Fin (n+1),
      (∏ i, projectionWeight n (f i).1 ((t i).val+1)) *
        φ (List.ofFn fun i => (((t i).val+1 : ℕ) : ℝ) • (f i).2) := by
  intro m
  induction m with
  | zero => intro f φ; simp [S]
  | succ m ih =>
    intro f φ
    rw [List.ofFn_succ, ← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin (n+1))).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc]
    congr 1
    · rw [Fin.prod_univ_succ]; rfl
    · refine congrArg φ ?_
      rw [List.ofFn_succ]; rfl

/-- differences with the first point -/
def Phi (m n : ℕ) : (Fin (m+1) → Space n) →ₗ[ℝ] (Fin m → Space n) :=
  LinearMap.pi fun i => LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => Space n) 0 -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => Space n) i.succ

lemma Phi_apply (y : Fin (m+1) → Space n) (i : Fin m) : Phi m n y i = y 0 - y i.succ := rfl

lemma rtv_ofFn (C : Fin (m+1) → Set (Space n)) :
    relativeTranslationVolume (List.ofFn C) = (volume (Phi m n '' univ.pi C)).toReal := by
  rw [List.ofFn_succ, rtv_cons]
  set g : Fin m → Set (Space n) := fun i => C i.succ with hg
  set e : Fin (List.ofFn g).length ≃ Fin m := finCongr List.length_ofFn with he
  have hget : ∀ i, (List.ofFn g).get i = g (e i) := fun i => List.get_ofFn g i
  have h : (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl (Space n))) ⁻¹'
      (Phi m n '' univ.pi C) = TS (C 0) (List.ofFn g) := by
    ext z
    constructor
    · rintro ⟨y, hy, h⟩
      refine ⟨y 0, hy 0 (mem_univ _), fun i => ?_⟩
      have h1 : y 0 - y (e i).succ = z (e.symm (e i)) := congrFun h (e i)
      rw [e.symm_apply_apply] at h1
      rw [hget, ← h1, sub_sub_cancel]
      exact hy _ (mem_univ _)
    · rintro ⟨x, hx, h⟩
      refine ⟨Fin.cons x fun i => x - z (e.symm i), ?_, ?_⟩
      · intro i _
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hx
        · have := h (e.symm j)
          rw [hget, e.apply_symm_apply] at this
          exact this
      · funext i
        change x - (x - z (e.symm i)) = z (e.symm i)
        exact sub_sub_cancel _ _
  rw [← h]
  exact congrArg ENNReal.toReal ((volume_preserving_arrowCongr' e (MeasurableEquiv.refl (Space n))
    (MeasurePreserving.id _)).measure_preimage_equiv _)

lemma Phi_single (y : Fin (m+1) → Space n) :
    Phi m n y = ∑ i, Phi m n (Pi.single i (y i)) := by
  rw [← map_sum, Finset.univ_sum_single]

/-- the functional of a conormal -/
def dl (u : Space n) : Space n →ₗ[ℝ] ℝ where
  toFun := dot u
  map_add' x y := by simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma ker_finrank {u : Space n} (hu : u ≠ 0) : Module.finrank ℝ (LinearMap.ker (dl u)) = n - 1 := by
  have hs : Function.Surjective (dl u) := by
    apply LinearMap.surjective
    intro h
    apply hu
    have h1 : dot u u = 0 := congrArg (fun f => f u) h
    simp only [dot] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (u i)).mp h1
    funext i
    exact mul_self_eq_zero.mp (h2 i (Finset.mem_univ _))
  have h := LinearMap.finrank_range_add_finrank_ker (dl u)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  omega

/-- the exposed face -/
def Fa (K : Set (Space n)) (u : Space n) (a : ℝ) : Set (Space n) := {x ∈ K | dot u x = a}

lemma face_span {K : Set (Space n)} {u : Space n} {a : ℝ} (hu : u ≠ 0)
    (h : Module.finrank ℝ (affineSpan ℝ (Fa K u a)).direction = n - 1) :
    vectorSpan ℝ (Fa K u a) = LinearMap.ker (dl u) := by
  rw [direction_affineSpan] at h
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have h1 : dl u x = a := hx.2
    have h2 : dl u y = a := hy.2
    simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, h1, h2, sub_self]
  · rw [h, ker_finrank hu]

/-- the facet cell has positive volume -/
lemma facet_vol {C : Fin (m+1) → Set (Space (m+1))} (hC : ∀ i, IsCompact (C i))
    (hCc : ∀ i, Convex ℝ (C i)) {u : Fin (m+1) → Space (m+1)} {a : Fin (m+1) → ℝ}
    (hu : LinearIndependent ℝ u) (hne : ∀ i, (Fa (C i) (u i) (a i)).Nonempty)
    (hr : ∀ i, Module.finrank ℝ (affineSpan ℝ (Fa (C i) (u i) (a i))).direction = m + 1 - 1) :
    volume (Phi m (m+1) '' univ.pi fun i => Fa (C i) (u i) (a i)) ≠ 0 := by
  classical
  set W := Phi m (m+1) '' univ.pi fun i => Fa (C i) (u i) (a i) with hW
  choose y0 hy0 using hne
  have hWc : Convex ℝ W := by
    refine Convex.linear_image (convex_pi fun i _ => ?_) _
    intro x hx y hy p q hp hq hpq
    refine ⟨hCc i hx.1 hy.1 hp hq hpq, ?_⟩
    have h1 : dl (u i) x = a i := hx.2
    have h2 : dl (u i) y = a i := hy.2
    change dl (u i) (p • x + q • y) = a i
    rw [map_add, map_smul, map_smul, h1, h2, ← add_smul, hpq, one_smul]
  have hWn : W.Nonempty := ⟨_, y0, fun i _ => hy0 i, rfl⟩
  have hsing : ∀ i, ∀ v ∈ LinearMap.ker (dl (u i)),
      Phi m (m+1) (Pi.single i v) ∈ vectorSpan ℝ W := by
    intro i v hv
    rw [← face_span (hu.ne_zero i) (hr i), vectorSpan_def] at hv
    have hle : Submodule.span ℝ (Fa (C i) (u i) (a i) -ᵥ Fa (C i) (u i) (a i)) ≤
        (vectorSpan ℝ W).comap ((Phi m (m+1)).comp
          (LinearMap.single ℝ (fun _ : Fin (m+1) => Space (m+1)) i)) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hup : ∀ x ∈ Fa (C i) (u i) (a i), Phi m (m+1) (Function.update y0 i x) ∈ W := by
        intro x hx
        refine ⟨_, fun j _ => ?_, rfl⟩
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact hx
        · rw [Function.update_of_ne hj]; exact hy0 j
      have h1 := vsub_mem_vectorSpan ℝ (hup x hx) (hup y hy)
      rw [vsub_eq_sub, ← map_sub] at h1
      have h2 : Function.update y0 i x - Function.update y0 i y = Pi.single i (x - y) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
      rw [h2] at h1
      exact h1
    exact hle hv
  have htop : vectorSpan ℝ W = ⊤ := by
    rw [eq_top_iff]
    intro z _
    set A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.of u with hA
    have hAu : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.mp hu
    set r : Fin (m+1) → ℝ := Fin.cons 0 fun i => dot (u i.succ) (z i) with hrr
    set x : Space (m+1) := A⁻¹.mulVec r with hx
    have hAx : A.mulVec x = r := by
      rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hAu),
        Matrix.one_mulVec]
    have hd : ∀ i, dot (u i) x = r i := fun i => congrFun hAx i
    set y : Fin (m+1) → Space (m+1) := Fin.cons x fun i => x - z i with hy
    have hz : z = Phi m (m+1) y := by
      funext i
      change z i = x - (x - z i)
      rw [sub_sub_cancel]
    rw [hz, Phi_single]
    refine Submodule.sum_mem _ fun i _ => hsing i _ ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hd 0
    · change dl (u j.succ) (x - z j) = 0
      rw [map_sub]
      have h1 : dl (u j.succ) x = dl (u j.succ) (z j) := hd j.succ
      rw [h1, sub_self]
  have hint : (interior W).Nonempty := by
    rw [hWc.interior_nonempty_iff_affineSpan_eq_top]
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).mpr hWn),
      direction_affineSpan, htop]
  exact ((isOpen_interior.measure_pos volume hint).trans_le (measure_mono interior_subset)).ne'

lemma hull_mem {T : Finset (Space n)} (hT : T.Nonempty) {c : ℝ} (hc : 0 < c) (x : Space n) :
    x ∈ c • convexHull ℝ (T : Set (Space n)) ↔
      ∃ g : T → ℝ, (∀ s, 0 ≤ g s) ∧ ∑ s, g s = c ∧ ∑ s, g s • (s : Space n) = x := by
  classical
  rw [mem_smul_hull hT hc.le]
  constructor
  · rintro ⟨w, h1, h2, h3⟩
    refine ⟨fun s => w s, fun s => h1 s s.2, ?_, ?_⟩
    · rw [← h2]; exact Finset.sum_coe_sort T w
    · rw [← h3]; exact Finset.sum_coe_sort T fun s => w s • s
  · rintro ⟨g, h1, h2, h3⟩
    refine ⟨fun y => if h : y ∈ T then g ⟨y, h⟩ else 0, fun y hy => ?_, ?_, ?_⟩
    · change 0 ≤ dite _ _ _
      rw [dif_pos hy]; exact h1 _
    · rw [← h2, ← Finset.sum_coe_sort T]
      exact Finset.sum_congr rfl fun s _ => by simp
    · rw [← h3, ← Finset.sum_coe_sort T fun y => (if h : y ∈ T then g ⟨y, h⟩ else 0) • y]
      exact Finset.sum_congr rfl fun s _ => by simp

variable (T : Fin (m+1) → Finset (Space n))

/-- all vertices of all bodies -/
abbrev Ix := Σ i : Fin (m+1), T i

/-- colour of a vertex -/
def ka (j : Ix T) : Fin (m+1) := j.1

/-- vector of a vertex -/
noncomputable def ww (j : Ix T) : Fin m → Space n := Phi m n (Pi.single j.1 (j.2 : Space n))

open Classical in
lemma col_ka (l : Ix T → ℝ) (i : Fin (m+1)) : col (ka T) l i = ∑ s : T i, l ⟨i, s⟩ := by
  rw [col_apply, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun s _ => if_pos rfl
  · intro i' _ h
    exact Finset.sum_eq_zero fun s _ => if_neg h
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
lemma B_ww (l : Ix T → ℝ) :
    B (ww T) l = Phi m n (fun i => ∑ s : T i, l ⟨i, s⟩ • (s : Space n)) := by
  rw [B_apply, Phi_single, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Pi.single i (∑ s : T i, l ⟨i, s⟩ • (s : Space n)) =
      ∑ s : T i, l ⟨i, s⟩ • (Pi.single i (s : Space n) : Fin (m+1) → Space n) := by
    rw [← LinearMap.single_apply (R := ℝ) (φ := fun _ : Fin (m+1) => Space n), map_sum]
    exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun s _ => (map_smul _ _ _).symm

open Classical in
lemma ZZ_eq (hT : ∀ i, (T i).Nonempty) {t : Fin (m+1) → ℝ} (ht : ∀ i, 0 < t i) :
    ZZ (ka T) (ww T) t =
      Phi m n '' univ.pi fun i => t i • convexHull ℝ (T i : Set (Space n)) := by
  ext z
  constructor
  · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
    refine ⟨_, fun i _ => ?_, (B_ww T l).symm⟩
    exact (hull_mem (hT i) (ht i) _).mpr ⟨fun s => l ⟨i, s⟩, fun s => h1 _, by
      rw [← col_ka, h2], rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have h := fun i => (hull_mem (hT i) (ht i) _).mp (hy i (mem_univ i))
    choose g h1 h2 h3 using h
    refine ⟨fun j => g j.1 j.2, ⟨fun j => h1 _ _, ?_⟩, ?_⟩
    · funext i; rw [col_ka]; exact h2 i
    · rw [B_ww]
      congr 1
      funext i; exact h3 i

end Bodies



/-! ### Volume of a product of facets -/

section FaceVol
variable {m : ℕ}

def prism {n : ℕ} (F : Set (Space n)) (a : Space n) : Set (Space n) :=
  {y | ∃ x ∈ F, ∃ t ∈ Icc (0 : ℝ) 1, y = x + t • a}

lemma face_vol (F : Fin (m+1) → Set (Space (m+1))) (hF : ∀ i, IsCompact (F i))
    (a : Fin (m+1) → Space (m+1)) (lv : Fin (m+1) → ℝ) (hlv : ∀ i, ∀ x ∈ F i, dl (a i) x = lv i)
    (ha : ∀ i, dl (a i) (a i) = 1) (hdet : (Matrix.of a).det ≠ 0) :
    (volume (Phi m (m+1) '' univ.pi F)).toReal =
      |(Matrix.of a).det| * ∏ i, (volume (prism (F i) (a i))).toReal := by
  set K := Phi m (m+1) '' univ.pi F with hK
  have hKc : IsCompact K := (isCompact_univ_pi hF).image (Phi m (m+1)).continuous_of_finiteDimensional
  set N : Space (m+1) →ₗ[ℝ] Space (m+1) := Matrix.toLin' (Matrix.of a) with hN
  have hNi : ∀ x i, N x i = dl (a i) x := fun x i => by
    rw [hN, Matrix.toLin'_apply]; rfl
  have hNdet : LinearMap.det N ≠ 0 := by rw [hN, LinearMap.det_toLin']; exact hdet
  have hN0 : ∀ x, (∀ i, dl (a i) x = 0) → x = 0 := by
    intro x hx
    have h1 : N x = 0 := by funext i; rw [hNi]; exact hx i
    exact (LinearMap.equivOfDetNeZero N hNdet).injective (by simpa using h1)
  let sh : (Fin m → Space (m+1)) → Space (m+1) := fun z =>
    Fin.cons (lv 0) fun i => dl (a i.succ) (z i) + lv i.succ
  let psi : Space (m+1) → (Fin m → Space (m+1)) := fun t => Phi m (m+1) fun i => t i • a i
  set C : Set (Space (m+1) × (Fin m → Space (m+1))) :=
    {p | p.1 ∈ Icc (0 : Space (m+1)) 1 ∧ p.2 - psi p.1 ∈ K} with hC
  have hpsi : Continuous psi :=
    (Phi m (m+1)).continuous_of_finiteDimensional.comp (by fun_prop)
  have hCm : MeasurableSet C := by
    refine IsClosed.measurableSet ?_
    exact (isClosed_Icc.preimage continuous_fst).inter
      (hKc.isClosed.preimage (continuous_snd.sub (hpsi.comp continuous_fst)))
  set R' : Set (Space (m+1) × (Fin m → Space (m+1))) :=
    prism (F 0) (a 0) ×ˢ univ.pi fun i => prism (F i.succ) (a i.succ) with hR'
  set R : Set (Space (m+1) × (Fin m → Space (m+1))) :=
    {p | p.1 ∈ prism (F 0) (a 0) ∧ ∀ i, p.1 - p.2 i ∈ prism (F i.succ) (a i.succ)} with hR
  have hprc : ∀ i, IsCompact (prism (F i) (a i)) := by
    intro i
    have : prism (F i) (a i) = (fun p : Space (m+1) × ℝ => p.1 + p.2 • a i) '' (F i ×ˢ Icc (0 : ℝ) 1) := by
      ext y
      constructor
      · rintro ⟨x, hx, t, ht, rfl⟩; exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; exact ⟨x, hx, t, ht, rfl⟩
    rw [this]
    exact ((hF i).prod isCompact_Icc).image (by fun_prop)
  have hR'm : MeasurableSet R' :=
    (hprc 0).measurableSet.prod (MeasurableSet.univ_pi fun i => (hprc i.succ).measurableSet)
  have hlin : ∀ i x t, dl (a i) (x + t • a i) = dl (a i) x + t := fun i x t => by
    rw [map_add, map_smul, ha, smul_eq_mul, mul_one]
  have hRC : ∀ x z, (x, z) ∈ R ↔ (N x - sh z, z) ∈ C := by
    intro x z
    have ht0 : (N x - sh z) 0 = dl (a 0) x - lv 0 := by
      rw [Pi.sub_apply, hNi]; rfl
    have hts : ∀ i : Fin m, (N x - sh z) i.succ = dl (a i.succ) (x - z i) - lv i.succ := fun i => by
      rw [Pi.sub_apply, hNi, map_sub]
      show _ - (dl (a i.succ) (z i) + lv i.succ) = _
      ring
    constructor
    · rintro ⟨⟨x0, hx0, t0, ht0', hx⟩, h⟩
      choose y hy t ht hyt using h
      have hx : x = x0 + t0 • a 0 := hx
      have hyt : ∀ i, x - z i = y i + t i • a i.succ := hyt
      have e0 : (N x - sh z) 0 = t0 := by rw [ht0, hx, hlin, hlv 0 x0 hx0]; ring
      have es : ∀ i : Fin m, (N x - sh z) i.succ = t i := fun i => by
        rw [hts, hyt, hlin, hlv _ _ (hy i)]; ring
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · show 0 ≤ (N x - sh z) 0; rw [e0]; exact ht0'.1
        · show 0 ≤ (N x - sh z) i.succ; rw [es]; exact (ht i).1
      · refine Fin.cases ?_ (fun i => ?_) i
        · show (N x - sh z) 0 ≤ 1; rw [e0]; exact ht0'.2
        · show (N x - sh z) i.succ ≤ 1; rw [es]; exact (ht i).2
      · refine ⟨Fin.cons x0 y, fun i _ => ?_, ?_⟩
        · refine Fin.cases ?_ (fun i => ?_) i
          · exact hx0
          · exact hy i
        · funext i
          rw [Phi_apply]
          show x0 - y i = z i - ((N x - sh z) 0 • a 0 - (N x - sh z) i.succ • a i.succ)
          rw [e0, es]
          have h1 : z i = x - (y i + t i • a i.succ) := by rw [← hyt i]; abel
          rw [h1, hx]; abel
    · rintro ⟨⟨h0, h1⟩, y, hy, hyz⟩
      set t := N x - sh z with ht
      have hyz' : ∀ i : Fin m, y 0 - y i.succ = z i - (t 0 • a 0 - t i.succ • a i.succ) :=
        fun i => congrFun hyz i
      have hδ : x - t 0 • a 0 - y 0 = 0 := by
        apply hN0
        intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [map_sub, map_sub, map_smul, ha, hlv 0 _ (hy 0 (mem_univ _)), smul_eq_mul, ht0]; ring
        · have e1 : x - t 0 • a 0 - y 0 = x - z i - t i.succ • a i.succ - y i.succ := by
            have : z i = y 0 - y i.succ + (t 0 • a 0 - t i.succ • a i.succ) := by rw [hyz' i]; abel
            rw [this]; abel
          rw [e1, map_sub, map_sub, map_smul, ha, hlv _ _ (hy i.succ (mem_univ _)), smul_eq_mul, hts]
          ring
      have hx0 : x = y 0 + t 0 • a 0 := by
        have := sub_eq_zero.1 hδ; rw [← this]; abel
      refine ⟨⟨y 0, hy 0 (mem_univ _), t 0, ⟨h0 0, h1 0⟩, hx0⟩, fun i => ?_⟩
      refine ⟨y i.succ, hy _ (mem_univ _), t i.succ, ⟨h0 i.succ, h1 i.succ⟩, ?_⟩
      show x - z i = _
      have : z i = y 0 - y i.succ + (t 0 • a 0 - t i.succ • a i.succ) := by rw [hyz' i]; abel
      rw [this]
      nth_rewrite 1 [hx0]
      abel
  have hRm : MeasurableSet R := by
    have : R = (fun p : Space (m+1) × (Fin m → Space (m+1)) => (p.1, fun i => p.1 - p.2 i)) ⁻¹' R' := by
      ext p
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun i _ => h2 i⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => h2 i (mem_univ i)⟩
    rw [this]
    exact (by fun_prop : Measurable fun p : Space (m+1) × (Fin m → Space (m+1)) =>
      (p.1, fun i => p.1 - p.2 i)) hR'm
  have hv1 : volume R = volume R' := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hRm, Measure.prod_apply hR'm]
    refine lintegral_congr fun x => ?_
    have h := MeasurePreserving.measure_preimage_equiv
      (f := MeasurableEquiv.subLeft (fun _ : Fin m => x))
      (Measure.measurePreserving_sub_left (volume : Measure (Fin m → Space (m+1))) (fun _ => x))
      (Prod.mk x ⁻¹' R')
    rw [← h]
    congr 1
    ext z
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun i _ => h2 i⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => h2 i (mem_univ i)⟩
  have hv2 : volume R = ENNReal.ofReal |(LinearMap.det N)⁻¹| * volume C := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hRm, Measure.prod_apply_symm hCm,
      ← lintegral_const_mul _ (measurable_measure_prodMk_right hCm)]
    refine lintegral_congr fun z => ?_
    have : (fun x => (x, z)) ⁻¹' R = N ⁻¹' ((fun t => t - sh z) ⁻¹' ((fun x => (x, z)) ⁻¹' C)) := by
      ext x; exact hRC x z
    have hs : ∀ (v : Space (m+1)) (A : Set (Space (m+1))),
        volume ((fun t => t - v) ⁻¹' A) = volume A := fun v A => by
      simp only [sub_eq_add_neg]; exact measure_preimage_add_right _ _ _
    rw [this, Measure.addHaar_preimage_linearMap _ hNdet, hs]
  have hv3 : volume C = volume K := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hCm]
    have : ∀ t : Space (m+1), volume (Prod.mk t ⁻¹' C) =
        (Icc (0 : Space (m+1)) 1).indicator (fun _ => volume K) t := by
      intro t
      by_cases ht : t ∈ Icc (0 : Space (m+1)) 1
      · rw [indicator_of_mem ht]
        have : Prod.mk t ⁻¹' C = (fun z => z - psi t) ⁻¹' K := by
          ext z; exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
        rw [this]
        simp only [sub_eq_add_neg]
        exact measure_preimage_add_right _ _ _
      · rw [indicator_of_notMem ht]
        have : Prod.mk t ⁻¹' C = ∅ := by
          ext z; exact ⟨fun h => (ht h.1).elim, fun h => h.elim⟩
        rw [this, measure_empty]
    rw [lintegral_congr this, lintegral_indicator measurableSet_Icc, setLIntegral_const,
      Real.volume_Icc_pi]
    simp
  have hv4 : volume R' = ∏ i, volume (prism (F i) (a i)) := by
    rw [Measure.volume_eq_prod, hR', Measure.prod_prod, volume_pi_pi, Fin.prod_univ_succ]
  have hfin : ∏ i, (volume (prism (F i) (a i))).toReal =
      |((Matrix.of a).det)⁻¹| * (volume K).toReal := by
    rw [← ENNReal.toReal_prod, ← hv4, ← hv1, hv2, hv3, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), hN, LinearMap.det_toLin']
  rw [hfin, ← mul_assoc, ← abs_mul, mul_inv_cancel₀ hdet, abs_one, one_mul]

end FaceVol
/-! ### Cells and facets -/

section Main
variable {m : ℕ} (T : Fin (m+1) → Finset (Space (m+1)))

/-- the face of `K` exposed by `b` -/
def Ex {n : ℕ} (K : Set (Space n)) (b : Space n) : Set (Space n) :=
  {x | x ∈ K ∧ ∀ z ∈ K, dl b z ≤ dl b x}

/-- cost of a vertex: `-ξ` on the first body -/
noncomputable def cst (ξ : Space (m+1)) (j : Ix T) : ℝ := if j.1 = 0 then -dl ξ j.2 else 0

noncomputable def YY (l : Ix T → ℝ) (i : Fin (m+1)) : Space (m+1) :=
  ∑ s : T i, l ⟨i, s⟩ • (s : Space (m+1))

lemma dl_YY (b : Space (m+1)) (l : Ix T → ℝ) (i : Fin (m+1)) :
    dl b (YY T l i) = ∑ s : T i, l ⟨i, s⟩ * dl b (s : Space (m+1)) := by
  unfold YY
  rw [map_sum]; exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul]

lemma cost_YY (ξ : Space (m+1)) (l : Ix T → ℝ) :
    Fintype.linearCombination ℝ (cst T ξ) l = -dl ξ (YY T l 0) := by
  rw [Fintype.linearCombination_apply, Fintype.sum_sigma, Finset.sum_eq_single 0]
  · rw [dl_YY, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [cst]
  · intro i _ hi
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [cst, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- all vertices of the cell lie in the faces exposed by `b` -/
def In (b : Fin (m+1) → Space (m+1)) (τ : Finset (Ix T)) : Prop :=
  ∀ j ∈ τ, (j.2 : Space (m+1)) ∈ Ex (convexHull ℝ (T j.1 : Set (Space (m+1)))) (b j.1)

lemma mem_hullT (i : Fin (m+1)) (s : T i) :
    (s : Space (m+1)) ∈ convexHull ℝ (T i : Set (Space (m+1))) :=
  subset_convexHull ℝ _ (Finset.mem_coe.mpr s.2)

open Classical in
lemma face_cells (hT : ∀ i, (T i).Nonempty) (ξ : Space (m+1)) (b : Fin (m+1) → Space (m+1))
    (r : Fin (m+1) → ℝ) (hr : ∀ i, 0 < r i) (hξ : ∀ x, dl ξ x = ∑ i, r i * dl (b i) x) :
    Phi m (m+1) '' univ.pi (fun i => Ex (convexHull ℝ (T i : Set (Space (m+1)))) (b i)) =
      ⋃ τ ∈ (Finset.univ.filter fun τ => Cell (ka T) (ww T) (cst T ξ) τ ∧ In T b τ),
        U (ka T) (ww T) τ 1 := by
  ext z
  simp only [mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : ∀ i, y i ∈ (1:ℝ) • convexHull ℝ (T i : Set (Space (m+1))) := fun i => by
      rw [one_smul]; exact (hy i (mem_univ i)).1
    have h := fun i => (hull_mem (hT i) one_pos _).mp (hy' i)
    choose g g1 g2 g3 using h
    set l : Ix T → ℝ := fun j => g j.1 j.2 with hl
    have l1 : ∀ j, 0 ≤ l j := fun j => g1 _ _
    have l2 : col (ka T) l = 1 := by funext i; rw [col_ka]; exact g2 i
    have lY : ∀ i, YY T l i = y i := fun i => g3 i
    have l3 : B (ww T) l = Phi m (m+1) y := by
      rw [B_ww]; congr 1; funext i; exact g3 i
    obtain ⟨l', p1, p2, p3, p4⟩ := exists_opt (ka T) (ww T) (cst T ξ) 1 (z := Phi m (m+1) y)
      ⟨l, ⟨l1, l2⟩, l3⟩
    have q2 : ∀ i, ∑ s : T i, l' ⟨i, s⟩ = 1 := fun i => by rw [← col_ka, p2]; rfl
    have p5 : dl ξ (y 0) ≤ dl ξ (YY T l' 0) := by
      by_contra h
      push Not at h
      refine p4 l l1 (l2.trans p2.symm) (l3.trans p3.symm) (Or.inl ?_)
      rw [map_sub, cost_YY, cost_YY, lY]; linarith
    have hYK : ∀ i, YY T l' i ∈ convexHull ℝ (T i : Set (Space (m+1))) := fun i => by
      have := (hull_mem (hT i) one_pos (YY T l' i)).mpr ⟨fun s => l' ⟨i, s⟩, fun s => p1 _, q2 i, rfl⟩
      rwa [one_smul] at this
    -- the two representations differ by a common translation
    have hδ : ∀ i, YY T l' i - y i = YY T l' 0 - y 0 := by
      intro i
      refine Fin.cases rfl (fun i => ?_) i
      have h1 : Phi m (m+1) (YY T l') = Phi m (m+1) y := by rw [← p3, B_ww]; rfl
      have h2 := congrFun h1 i
      rw [Phi_apply, Phi_apply] at h2
      have h3 : YY T l' i.succ = YY T l' 0 - (y 0 - y i.succ) := by rw [← h2]; abel
      rw [h3]; abel
    set δ := YY T l' 0 - y 0 with hδd
    have hle : ∀ i, dl (b i) δ ≤ 0 := fun i => by
      rw [← hδ i, map_sub]
      linarith [(hy i (mem_univ i)).2 _ (hYK i)]
    have hge : 0 ≤ ∑ i, r i * dl (b i) δ := by
      rw [← hξ, hδd, map_sub]; linarith
    have hz : ∀ i, dl (b i) δ = 0 := by
      have h1 : ∀ i ∈ Finset.univ, r i * dl (b i) δ ≤ 0 := fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (hr i).le (hle i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonpos h1).1 (le_antisymm (Finset.sum_nonpos h1) hge)
      exact fun i => (mul_eq_zero.1 (h2 i (Finset.mem_univ i))).resolve_left (hr i).ne'
    refine ⟨Finset.univ.filter fun j => l' j ≠ 0, ⟨fun k hk =>
      opt_transfer (ka T) (ww T) (sup_support p1) hk p4, ?_⟩, l', ⟨sup_support p1, p2⟩, p3⟩
    rintro ⟨i, s⟩ hj
    have hj : l' ⟨i, s⟩ ≠ 0 := (Finset.mem_filter.1 hj).2
    have hM : dl (b i) (YY T l' i) = dl (b i) (y i) := by
      have := hz i
      rw [← hδ i, map_sub] at this; linarith
    have hsum : ∑ s : T i, l' ⟨i, s⟩ * (dl (b i) (y i) - dl (b i) (s : Space (m+1))) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, q2, ← dl_YY, hM]; ring
    have hnn : ∀ s ∈ (Finset.univ : Finset (T i)),
        0 ≤ l' ⟨i, s⟩ * (dl (b i) (y i) - dl (b i) (s : Space (m+1))) := fun s _ =>
      mul_nonneg (p1 _) (by linarith [(hy i (mem_univ i)).2 _ (mem_hullT T i s)])
    have h4 := ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum) s (Finset.mem_univ s)
    have h5 : dl (b i) (y i) - dl (b i) (s : Space (m+1)) = 0 := (mul_eq_zero.1 h4).resolve_left hj
    refine ⟨mem_hullT T i s, fun z hz => ?_⟩
    have := (hy i (mem_univ i)).2 z hz
    show dl (b i) z ≤ dl (b i) (s : Space (m+1))
    linarith
  · rintro ⟨τ, ⟨-, hin⟩, l, ⟨hl, hcol⟩, rfl⟩
    have q2 : ∀ i, ∑ s : T i, l ⟨i, s⟩ = 1 := fun i => by rw [← col_ka, hcol]; rfl
    refine ⟨YY T l, fun i _ => ⟨?_, fun z hz => ?_⟩, (B_ww T l).symm⟩
    · have := (hull_mem (hT i) one_pos (YY T l i)).mpr ⟨fun s => l ⟨i, s⟩, fun s => hl.nonneg _, q2 i, rfl⟩
      rwa [one_smul] at this
    · rw [dl_YY]
      calc dl (b i) z = ∑ s : T i, l ⟨i, s⟩ * dl (b i) z := by rw [← Finset.sum_mul, q2, one_mul]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hs : (⟨i, s⟩ : Ix T) ∈ τ
          · exact mul_le_mul_of_nonneg_left ((hin _ hs).2 z hz) (hl.nonneg _)
          · rw [hl.2 _ hs, zero_mul, zero_mul]

lemma U_sub_ZZ (τ : Finset (Ix T)) : U (ka T) (ww T) τ 1 ⊆ ZZ (ka T) (ww T) 1 := by
  rintro z ⟨l, ⟨p1, p2⟩, p3⟩
  exact ⟨l, ⟨p1.nonneg, p2⟩, p3⟩

open Classical in
lemma U_fin (hT : ∀ i, (T i).Nonempty) (τ : Finset (Ix T)) :
    volume (U (ka T) (ww T) τ 1) ≠ ⊤ := by
  have hK : IsCompact (Phi m (m+1) '' univ.pi fun i =>
      (1 : Fin (m+1) → ℝ) i • convexHull ℝ (T i : Set (Space (m+1)))) :=
    (isCompact_univ_pi fun i => ((T i).finite_toSet.isCompact_convexHull ℝ).smul _).image
      (Phi m (m+1)).continuous_of_finiteDimensional
  rw [← ZZ_eq T hT (t := 1) fun _ => one_pos] at hK
  exact ((measure_mono (U_sub_ZZ T τ)).trans_lt hK.measure_lt_top).ne

open Classical in
lemma face_vol_cells (hT : ∀ i, (T i).Nonempty) (ξ : Space (m+1)) (b : Fin (m+1) → Space (m+1))
    (r : Fin (m+1) → ℝ) (hr : ∀ i, 0 < r i) (hξ : ∀ x, dl ξ x = ∑ i, r i * dl (b i) x) :
    (volume (Phi m (m+1) '' univ.pi
      (fun i => Ex (convexHull ℝ (T i : Set (Space (m+1)))) (b i)))).toReal =
      ∑ τ ∈ Finset.univ.filter (fun τ => Cell (ka T) (ww T) (cst T ξ) τ ∧ In T b τ),
        (volume (U (ka T) (ww T) τ 1)).toReal := by
  rw [face_cells T hT ξ b r hr hξ, measure_biUnion_finset₀, ENNReal.toReal_sum]
  · exact fun τ _ => U_fin T hT τ
  · intro τ hτ τ' hτ' hne
    refine Disjoint.aedisjoint ?_
    rw [Set.disjoint_left]
    rintro z ⟨l, ⟨h1, h2⟩, h3⟩ ⟨l', ⟨h1', h2'⟩, h3'⟩
    apply hne
    have hc := (Finset.mem_filter.1 hτ).2.1 l h1
    have hc' := (Finset.mem_filter.1 hτ').2.1 l' h1'
    have := opt_unique (ka T) (ww T) h1.nonneg h1'.nonneg hc hc' (h2'.trans h2.symm) (h3'.trans h3.symm)
    subst this
    ext j
    constructor
    · intro hj; by_contra h; exact (h1.1 j hj).ne' (h1'.2 j h)
    · intro hj; by_contra h; exact (h1'.1 j hj).ne' (h1.2 j h)
  · exact fun τ _ => (U_convex (ka T) (ww T) τ 1).nullMeasurableSet volume

/-- the direction space of a colour of a cell, in the ambient space -/
noncomputable def Dr (τ : Finset (Ix T)) (i : Fin (m+1)) : X (ka T) τ i →ₗ[ℝ] Space (m+1) :=
  (Fintype.linearCombination ℝ fun j : Ix T => (j.2 : Space (m+1))).comp (X (ka T) τ i).subtype

open Classical in
lemma YY_X (τ : Finset (Ix T)) (i : Fin (m+1)) (d : X (ka T) τ i) (k : Fin (m+1)) :
    YY T d.1 k = if k = i then Dr T τ i d else 0 := by
  have hz : ∀ i'', i'' ≠ i → ∑ s : T i'', d.1 ⟨i'', s⟩ • (s : Space (m+1)) = 0 := fun i'' h =>
    Finset.sum_eq_zero fun s _ => by rw [d.2.1 ⟨i'', s⟩ fun h' => h h'.2, zero_smul]
  split_ifs with h
  · subst h
    show _ = Fintype.linearCombination ℝ (fun j : Ix T => (j.2 : Space (m+1))) d.1
    rw [Fintype.linearCombination_apply, Fintype.sum_sigma,
      Finset.sum_eq_single k (fun i'' _ h => hz i'' h) (fun h => absurd (Finset.mem_univ _) h)]
    rfl
  · exact hz k h

/-- the scalar product is the sum of the volumes of the cells of type `(m, ..., m)` -/
lemma sp_cells (hT : ∀ i, (T i).Nonempty) (c : Ix T → ℝ) : by
    classical exact scalarProduct (List.ofFn fun i =>
      ((m + 1 - 1, convexHull ℝ (T i : Set (Space (m+1)))) : Factor (m+1))) =
      ∑ τ ∈ Finset.univ.filter (fun τ => Cell (ka T) (ww T) c τ),
        (volume (U (ka T) (ww T) τ 1)).toReal *
          (if ∀ i, Module.finrank ℝ (X (ka T) τ i) = m then 1 else 0) := by
  classical
  set G := Finset.univ.filter (fun τ => Cell (ka T) (ww T) c τ) with hG
  set v : Finset (Ix T) → ℝ := fun τ =>
    (volume (U (ka T) (ww T) τ 1)).toReal with hv
  set e : Finset (Ix T) → Fin (m+1) → ℕ := fun τ i => Module.finrank ℝ (X (ka T) τ i) with he
  have hbd : ∀ τ ∈ G, volume (U (ka T) (ww T) τ 1) ≠ 0 → ∀ i, e τ i ≤ m + 1 := by
    intro τ hτ hne i
    obtain ⟨-, g2⟩ := (U_scale (ka T) volume (ww T) (Finset.mem_filter.mp hτ).2
      (t := 1) fun _ => one_pos).2 hne
    have hPi : Function.Injective (Dr T τ i) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro d hd
      apply Subtype.ext
      refine g2 i d.1 d.2 ?_
      rw [B_ww]
      have : (fun k => ∑ s : T k, d.1 ⟨k, s⟩ • (s : Space (m+1))) = 0 := by
        funext k
        have := YY_X T τ i d k
        rw [hd, ite_self] at this
        exact this
      rw [this, map_zero]
    exact (LinearMap.finrank_le_finrank_of_injective hPi).trans (Module.finrank_fin_fun ℝ).le
  rw [sp_eq, S_ofFn]
  have h4 : ∀ t : Fin (m+1) → Fin (m+1+1), relativeTranslationVolume (List.ofFn fun i =>
      (((t i).val+1 : ℕ) : ℝ) • convexHull ℝ (T i : Set (Space (m+1)))) =
      ∑ τ ∈ G, v τ * ∏ i, ((((t i).val+1 : ℕ) : ℝ)) ^ e τ i := fun t => by
    have ht : ∀ i, (0:ℝ) < (((t i).val+1 : ℕ) : ℝ) := fun i => by positivity
    rw [rtv_ofFn, ← ZZ_eq T hT ht]
    exact vol_cells (ka T) volume (ww T) c _ ht
  simp only [h4]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  by_cases hv0 : volume (U (ka T) (ww T) τ 1) = 0
  · have : v τ = 0 := by simp only [hv]; rw [hv0]; rfl
    rw [show (volume (U (ka T) (ww T) τ 1)).toReal = 0 from this]
    simp [this]
  have h5 : ∏ i, ∑ s : Fin (m+1+1),
      projectionWeight (m+1) (m+1-1) (s.val+1) * (((s.val+1 : ℕ) : ℝ)) ^ e τ i =
      if ∀ i, Module.finrank ℝ (X (ka T) τ i) = m then (1:ℝ) else 0 := by
    rw [Finset.prod_congr rfl fun i _ => pw_mono (m+1) (m+1-1) (e τ i) (hbd τ hτ hv0 i)]
    split_ifs with h
    · exact Finset.prod_eq_one fun i _ => if_pos (h i).symm
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun h => hi h.symm)
  rw [← h5, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib]; ring

lemma dl_add (a b x : Space (m+1)) : dl (a + b) x = dl a x + dl b x := by
  show dot _ _ = dot _ _ + dot _ _
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dl_smul (c : ℝ) (a x : Space (m+1)) : dl (c • a) x = c * dl a x := by
  show dot _ _ = _ * dot _ _
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dl_sum {ι : Type*} (S : Finset ι) (a : ι → Space (m+1)) (x : Space (m+1)) :
    dl (∑ i ∈ S, a i) x = ∑ i ∈ S, dl (a i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => show dot _ _ = _; simp [dot]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dl_add, ih]

lemma dl_self_zero {a : Space (m+1)} (h : dl a a = 0) : a = 0 := by
  have h1 : ∑ i, a i * a i = 0 := h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (a i)).mp h1
  funext i
  exact mul_self_eq_zero.mp (h2 i (Finset.mem_univ _))

lemma det_of_inj (a : Fin (m+1) → Space (m+1)) (h : ∀ x, (∀ i, dl (a i) x = 0) → x = 0) :
    (Matrix.of a).det ≠ 0 := by
  rw [← LinearMap.det_toLin']
  intro h0
  have hlt := LinearMap.bot_lt_ker_of_det_eq_zero h0
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlt.ne'
  apply hne
  apply h
  intro i
  have := congrFun (LinearMap.mem_ker.1 hx) i
  rw [Matrix.toLin'_apply] at this
  exact this

lemma inj_of_det (a : Fin (m+1) → Space (m+1)) (h : (Matrix.of a).det ≠ 0) :
    ∀ x, (∀ i, dl (a i) x = 0) → x = 0 := by
  intro x hx
  rw [← LinearMap.det_toLin'] at h
  have h1 : Matrix.toLin' (Matrix.of a) x = 0 := by
    funext i; rw [Matrix.toLin'_apply]; exact hx i
  exact (LinearMap.equivOfDetNeZero _ h).injective (by simpa using h1)

lemma solve (a : Fin (m+1) → Space (m+1)) (h : (Matrix.of a).det ≠ 0) (t : Space (m+1)) :
    ∃ x, ∀ i, dl (a i) x = t i := by
  rw [← LinearMap.det_toLin'] at h
  obtain ⟨x, hx⟩ := (LinearMap.equivOfDetNeZero _ h).surjective t
  refine ⟨x, fun i => ?_⟩
  have := congrFun hx i
  rw [← this]
  show _ = Matrix.toLin' (Matrix.of a) x i
  rw [Matrix.toLin'_apply]; rfl

lemma expand (a : Fin (m+1) → Space (m+1)) (h : (Matrix.of a).det ≠ 0) (ξ : Space (m+1)) :
    ∃ r : Fin (m+1) → ℝ, ξ = ∑ i, r i • a i := by
  have hli : LinearIndependent ℝ (Matrix.of a).row :=
    Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hv : ξ ∈ Submodule.span ℝ (Set.range (Matrix.of a).row) := by rw [htop]; trivial
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  exact ⟨r, hr.symm⟩

lemma det_row (a : Fin (m+1) → Space (m+1)) (r : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    ((Matrix.of a).updateRow i (∑ k, r k • a k)).det = r i * (Matrix.of a).det := by
  let φ : Space (m+1) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ((Matrix.of a).updateRow i v).det
      map_add' := fun v w => Matrix.det_updateRow_add _ i v w
      map_smul' := fun r v => by simpa using Matrix.det_updateRow_smul (Matrix.of a) i r v }
  show φ (∑ k, r k • a k) = _
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, smul_eq_mul]
    show r i * ((Matrix.of a).updateRow i ((Matrix.of a) i)).det = _
    rw [Matrix.updateRow_eq_self]
  · intro k _ hk
    rw [map_smul]
    have : φ (a k) = 0 := by
      refine Matrix.det_zero_of_row_eq hk ?_
      rw [Matrix.updateRow_self, Matrix.updateRow_ne hk]; rfl
    rw [this, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- a nonnegative perturbation does not improve a cell -/
lemma perturb (c : Ix T → ℝ) (τ : Finset (Ix T)) (hcell : by
      classical exact Cell (ka T) (ww T) c τ) (d : Ix T → ℝ)
    (h1 : ∀ j, j ∉ τ → 0 ≤ d j) (h2 : ∀ k, ∑ s : T k, d ⟨k, s⟩ = 0) (δ : Space (m+1))
    (h3 : ∀ k, YY T d k = δ) : ¬ Neg (ord c) d := by
  classical
  intro hneg
  set l : Ix T → ℝ := fun j => if j ∈ τ then 1 else 0 with hl
  have hsup : Sup τ l := ⟨fun j hj => by simp [hl, hj], fun j hj => by simp [hl, hj]⟩
  obtain ⟨ε, hε, hs⟩ := small (τ := τ) (l := l) (d := d) hsup.1
  refine hcell l hsup (l + ε • d) (fun j => ?_) ?_ ?_ ?_
  · by_cases hj : j ∈ τ
    · exact (hs j hj).le
    · show 0 ≤ l j + ε * d j
      rw [hsup.2 j hj, zero_add]; exact mul_nonneg hε.le (h1 j hj)
  · rw [map_add, map_smul]
    have : col (ka T) d = 0 := by funext k; rw [col_ka]; exact h2 k
    rw [this, smul_zero, add_zero]
  · rw [map_add, map_smul]
    have : B (ww T) d = 0 := by
      rw [B_ww]
      funext i
      rw [Phi_apply]
      show YY T d 0 - YY T d i.succ = 0
      rw [h3, h3, sub_self]
    rw [this, smul_zero, add_zero]
  · rw [add_sub_cancel_left]; exact hneg.smul hε

lemma YY_add (l l' : Ix T → ℝ) (k : Fin (m+1)) : YY T (l + l') k = YY T l k + YY T l' k := by
  unfold YY
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => add_smul _ _ _

lemma YY_fsum {ι : Type*} (S : Finset ι) (l : ι → Ix T → ℝ) (k : Fin (m+1)) :
    YY T (∑ i ∈ S, l i) k = ∑ i ∈ S, YY T (l i) k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [YY]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, YY_add, ih]

/-- combine directions of all colours -/
lemma combine (τ : Finset (Ix T)) (v : Fin (m+1) → Space (m+1))
    (hv : ∀ i, v i ∈ LinearMap.range (Dr T τ i)) :
    ∃ d : Ix T → ℝ, (∀ j, j ∉ τ → d j = 0) ∧ (∀ k, ∑ s : T k, d ⟨k, s⟩ = 0) ∧
      ∀ k, YY T d k = v k := by
  classical
  choose d hd using hv
  refine ⟨∑ i, (d i).1, fun j hj => ?_, fun k => ?_, fun k => ?_⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (d i).2.1 j fun h => hj h.1
  · simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hk : k = i
    · subst hk
      have h := (d k).2.2
      rw [Fintype.sum_sigma, Finset.sum_eq_single k] at h
      · exact h
      · intro k' _ hk'
        exact Finset.sum_eq_zero fun s _ => (d k).2.1 _ fun h => hk' h.2
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun s _ => (d i).2.1 _ fun h => hk h.2
  · rw [YY_fsum, Finset.sum_eq_single k]
    · rw [YY_X, if_pos rfl, hd]
    · intro i _ hi; rw [YY_X, if_neg (Ne.symm hi)]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- normals of a cell of type `(m, ..., m)` -/
lemma cell_normals (ξ : Space (m+1)) (τ : Finset (Ix T)) (hcell : by
      classical exact Cell (ka T) (ww T) (cst T ξ) τ)
    (hm : ∀ i, Module.finrank ℝ (LinearMap.range (Dr T τ i)) = m) :
    ∃ w : Fin (m+1) → Space (m+1), ∃ σ : Fin (m+1) → ℝ,
      (∀ i, LinearMap.range (Dr T τ i) = LinearMap.ker (dl (w i))) ∧ (Matrix.of w).det ≠ 0 ∧
      ξ = ∑ i, σ i • w i ∧ ∀ i, ∀ j : T i, (⟨i, j⟩ : Ix T) ∈ τ → ∀ s : T i,
        σ i * dl (w i) (s : Space (m+1)) ≤ σ i * dl (w i) (j : Space (m+1)) := by
  classical
  have hw : ∀ i, ∃ w : Space (m+1), LinearMap.range (Dr T τ i) = LinearMap.ker (dl w) := by
    intro i
    have hlt : LinearMap.range (Dr T τ i) < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => ?_
      have := hm i
      rw [h, finrank_top, Module.finrank_fin_fun] at this
      omega
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    have hfw : f = dl (fun k => f (Pi.single k 1)) := by
      ext k
      show f (Pi.single k 1) = dot _ _
      simp [dot, Pi.single_apply]
    refine ⟨fun k => f (Pi.single k 1), ?_⟩
    have hne : (fun k => f (Pi.single k 1)) ≠ (0 : Space (m+1)) := by
      intro h
      apply hf0
      rw [hfw, h]
      ext k
      show dot _ _ = _
      simp [dot]
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [← hfw]; exact hf
    · rw [hm i, ker_finrank hne]; rfl
  choose w hw using hw
  have hinj : ∀ δ, (∀ i, dl (w i) δ = 0) → δ = 0 := by
    intro δ hδ
    obtain ⟨d, d1, d2, d3⟩ := combine T τ (fun _ => δ) fun i => by
      rw [hw]; exact hδ i
    have e1 := perturb T _ τ hcell d (fun j hj => (d1 j hj).ge) d2 δ d3
    have e2 := perturb T _ τ hcell (-d) (fun j hj => by simp [d1 j hj])
      (fun k => by
        show ∑ s : T k, -(d ⟨k, s⟩) = 0
        rw [Finset.sum_neg_distrib, d2, neg_zero]) (-δ) (fun k => by
        rw [← d3 k]; simp [YY])
    have := zero_of_ord e1 e2
    rw [← d3 0, this]; simp [YY]
  have hdet := det_of_inj w hinj
  obtain ⟨σ, hσ⟩ := expand w hdet ξ
  refine ⟨w, σ, hw, hdet, hσ, fun i j hj s => ?_⟩
  obtain ⟨δ, hδ⟩ := solve w hdet
    (Pi.single i (dl (w i) (s : Space (m+1)) - dl (w i) (j : Space (m+1))))
  have hξδ : dl ξ δ = σ i * (dl (w i) (s : Space (m+1)) - dl (w i) (j : Space (m+1))) := by
    rw [hσ, dl_sum, Finset.sum_eq_single i]
    · rw [dl_smul, hδ, Pi.single_eq_same]
    · intro k _ hk; rw [dl_smul, hδ, Pi.single_eq_of_ne hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨d, d1, d2, d3⟩ := combine T τ
    (fun k => δ - if k = i then (s : Space (m+1)) - (j : Space (m+1)) else 0) fun k => by
      rw [hw, LinearMap.mem_ker, map_sub, hδ]
      by_cases hk : k = i
      · subst hk; rw [if_pos rfl, Pi.single_eq_same, map_sub, sub_self]
      · rw [if_neg hk, Pi.single_eq_of_ne hk, map_zero, sub_zero]
  have hsingY : ∀ (q : T i) k, YY T (Pi.single (⟨i, q⟩ : Ix T) (1:ℝ)) k =
      if k = i then (q : Space (m+1)) else 0 := by
    intro q k
    unfold YY
    by_cases hk : k = i
    · subst hk
      rw [if_pos rfl, Finset.sum_eq_single q]
      · rw [Pi.single_eq_same, one_smul]
      · intro q' _ hq'
        rw [Pi.single_eq_of_ne, zero_smul]
        intro h; exact hq' (by simpa using h)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [Pi.single_eq_of_ne, zero_smul]
      intro h; exact hk (congrArg Sigma.fst h)
  have hsingS : ∀ (q : T i) k, ∑ s : T k, (Pi.single (⟨i, q⟩ : Ix T) (1:ℝ) : Ix T → ℝ) ⟨k, s⟩ =
      if k = i then 1 else 0 := by
    intro q k
    by_cases hk : k = i
    · subst hk
      rw [if_pos rfl, Finset.sum_eq_single q]
      · rw [Pi.single_eq_same]
      · intro q' _ hq'
        rw [Pi.single_eq_of_ne]
        intro h; exact hq' (by simpa using h)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [Pi.single_eq_of_ne]
      intro h; exact hk (congrArg Sigma.fst h)
  have hneg1 : ∀ (l : Ix T → ℝ) k, YY T (-l) k = -YY T l k := fun l k => by simp [YY]
  have hN := perturb T _ τ hcell (d + (Pi.single (⟨i, s⟩ : Ix T) (1:ℝ) + -Pi.single (⟨i, j⟩ : Ix T) (1:ℝ)))
    (fun q hq => by
      have h1 : (Pi.single (⟨i, j⟩ : Ix T) (1:ℝ) : Ix T → ℝ) q = 0 :=
        Pi.single_eq_of_ne (fun h => hq (by rw [h]; exact hj)) _
      have h2 : 0 ≤ (Pi.single (⟨i, s⟩ : Ix T) (1:ℝ) : Ix T → ℝ) q := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      rw [Pi.add_apply, Pi.add_apply, Pi.neg_apply, h1, d1 q hq]; linarith)
    (fun k => by
      simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [d2, hsingS, hsingS]; ring) δ (fun k => by
      rw [YY_add, YY_add, hneg1, d3, hsingY, hsingY]
      split_ifs <;> abel)
  have hc : ¬ Fintype.linearCombination ℝ (cst T ξ)
      (d + (Pi.single (⟨i, s⟩ : Ix T) (1:ℝ) + -Pi.single (⟨i, j⟩ : Ix T) (1:ℝ))) < 0 :=
    fun h => hN (Or.inl h)
  rw [cost_YY, YY_add, YY_add, hneg1, d3, hsingY, hsingY] at hc
  have e : δ - (if (0 : Fin (m+1)) = i then (s : Space (m+1)) - (j : Space (m+1)) else 0) +
      ((if (0 : Fin (m+1)) = i then (s : Space (m+1)) else 0) +
        -(if (0 : Fin (m+1)) = i then (j : Space (m+1)) else 0)) = δ := by
    split_ifs <;> abel
  rw [e, hξδ] at hc
  linarith

/-! ### Assembly -/

noncomputable def facetMass {n : ℕ} (P : Set (Space n)) (u : Space n) : ℝ :=
  (volume {y : Space n | ∃ x ∈ P, (∀ z ∈ P, dot u z ≤ dot u x) ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, y = x + t • u}).toReal

def rows {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => u (f i)

noncomputable def vsign {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) (f : Fin n → ι)
    (i : Fin n) : ℝ :=
  Real.sign (((rows u f).updateRow i ξ).det * (rows u f).det)

def generic {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) : Prop :=
  ∀ (f : Fin n → ι) (i : Fin n), (rows u f).det ≠ 0 → ((rows u f).updateRow i ξ).det ≠ 0

def unitConormals {n : ℕ} (E : Lines n) (u : E → Space n) : Prop :=
  ∀ L : E, u L ∈ L.1 ∧ dot (u L) (u L) = 1

lemma facetMass_eq {n : ℕ} (P : Set (Space n)) (u : Space n) :
    facetMass P u = (volume (prism (Ex P u) u)).toReal := by
  unfold facetMass
  congr 2
  ext y
  constructor
  · rintro ⟨x, h1, h2, h3⟩; exact ⟨x, ⟨h1, h2⟩, h3⟩
  · rintro ⟨x, ⟨h1, h2⟩, h3⟩; exact ⟨x, h1, h2, h3⟩

lemma Ex_compact {n : ℕ} {K : Set (Space n)} (hK : IsCompact K) (b : Space n) :
    IsCompact (Ex K b) := by
  have : Ex K b = K ∩ ⋂ z ∈ K, {x | dl b z ≤ dl b x} := by
    ext x; simp [Ex]
  rw [this]
  exact hK.inter_right (isClosed_biInter fun z _ =>
    isClosed_le continuous_const (dl b).continuous_of_finiteDimensional)

lemma Ex_level {n : ℕ} (K : Set (Space n)) (b : Space n) : ∃ a, ∀ x ∈ Ex K b, dl b x = a := by
  by_cases h : (Ex K b).Nonempty
  · obtain ⟨e, he⟩ := h
    exact ⟨dl b e, fun x hx => le_antisymm (he.2 x hx.1) (hx.2 e he.1)⟩
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ h⟩

lemma vsign_eq {ι : Type} (u : ι → Space (m+1)) (ξ : Space (m+1)) (f : Fin (m+1) → ι)
    (h : (rows u f).det ≠ 0) (r : Fin (m+1) → ℝ) (hr : ξ = ∑ i, r i • u (f i)) (i : Fin (m+1)) :
    ((rows u f).updateRow i ξ).det = r i * (rows u f).det ∧ vsign u ξ f i = Real.sign (r i) := by
  have h1 : ((rows u f).updateRow i ξ).det = r i * (rows u f).det := by
    rw [hr]; exact det_row (fun i => u (f i)) r i
  refine ⟨h1, ?_⟩
  unfold vsign
  rw [h1, mul_assoc]
  have h2 : 0 < (rows u f).det * (rows u f).det := mul_self_pos.2 h
  rcases lt_trichotomy (r i) 0 with h3 | h3 | h3
  · rw [Real.sign_of_neg h3, Real.sign_of_neg (mul_neg_of_neg_of_pos h3 h2)]
  · rw [h3, zero_mul]
  · rw [Real.sign_of_pos h3, Real.sign_of_pos (mul_pos h3 h2)]

lemma sign_facts {r : ℝ} (h : r ≠ 0) :
    |Real.sign r| = 1 ∧ Real.sign r * Real.sign r = 1 ∧ |r| * Real.sign r = r := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; norm_num
  · rw [Real.sign_of_pos h, abs_of_pos h]; norm_num

open Classical in
/-- one vertex of the arrangement -/
lemma vertex_term (hT : ∀ i, (T i).Nonempty) {ι : Type} (u : ι → Space (m+1))
    (hu : ∀ j, dl (u j) (u j) = 1) (ξ : Space (m+1)) (hξ : generic u ξ) (f : Fin (m+1) → ι)
    (h : (rows u f).det ≠ 0) :
    |(rows u f).det| * ∏ i, facetMass (convexHull ℝ (T i : Set (Space (m+1))))
      (vsign u ξ f i • u (f i)) =
      ∑ τ ∈ Finset.univ.filter (fun τ => Cell (ka T) (ww T) (cst T ξ) τ ∧
        In T (fun i => vsign u ξ f i • u (f i)) τ), (volume (U (ka T) (ww T) τ 1)).toReal := by
  obtain ⟨r, hr⟩ := expand (fun i => u (f i)) h ξ
  have hv := fun i => vsign_eq u ξ f h r hr i
  have hr0 : ∀ i, r i ≠ 0 := fun i h0 => hξ f i h (by rw [(hv i).1, h0, zero_mul])
  set b : Fin (m+1) → Space (m+1) := fun i => vsign u ξ f i • u (f i) with hb
  have hbs : ∀ i, b i = Real.sign (r i) • u (f i) := fun i => by rw [hb]; simp only [(hv i).2]
  have hdet : (Matrix.of b).det = (∏ i, Real.sign (r i)) * (rows u f).det := by
    have : Matrix.of b = Matrix.of fun i j => Real.sign (r i) * (rows u f) i j := by
      ext i j
      show b i j = _
      rw [hbs]; rfl
    rw [this, Matrix.det_mul_column]
  have habs : |(Matrix.of b).det| = |(rows u f).det| := by
    rw [hdet, abs_mul, Finset.abs_prod, Finset.prod_eq_one fun i _ => (sign_facts (hr0 i)).1, one_mul]
  choose lv hlv using fun i => Ex_level (convexHull ℝ (T i : Set (Space (m+1)))) (b i)
  rw [← face_vol_cells T hT ξ b (fun i => |r i|) (fun i => abs_pos.2 (hr0 i)) (fun x => by
      rw [hr, dl_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hbs, dl_smul, dl_smul, ← mul_assoc, (sign_facts (hr0 i)).2.2]),
    face_vol (fun i => Ex (convexHull ℝ (T i : Set (Space (m+1)))) (b i))
      (fun i => Ex_compact ((T i).finite_toSet.isCompact_convexHull ℝ) _) b lv hlv
      (fun i => by
        rw [hbs, dl_smul, map_smul, hu, smul_eq_mul, mul_one, (sign_facts (hr0 i)).2.1])
      (by rw [← abs_ne_zero, habs]; exact abs_ne_zero.2 h), habs]
  congr 1
  exact Finset.prod_congr rfl fun i _ => facetMass_eq _ _

lemma par_of_ker {a a' : Space (m+1)} (ha : dl a a = 1)
    (h : LinearMap.ker (dl a) = LinearMap.ker (dl a')) : ∃ c : ℝ, c • a = a' := by
  refine ⟨dl a a', ?_⟩
  have h1 : a' - dl a a' • a ∈ LinearMap.ker (dl a) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, ha, smul_eq_mul, mul_one, sub_self]
  have h2 := h1
  rw [h, LinearMap.mem_ker] at h2
  rw [LinearMap.mem_ker] at h1
  have h3 : dl (a' - dl a a' • a) (a' - dl a a' • a) = 0 := by
    have e : ∀ x, dl (a' - dl a a' • a) x = dl a' x - dl a a' * dl a x := fun x => by
      rw [sub_eq_add_neg, ← neg_smul, dl_add, dl_smul]; ring
    rw [e, h1, h2, mul_zero, sub_zero]
  exact (sub_eq_zero.1 (dl_self_zero h3)).symm

lemma Dr_YY (τ : Finset (Ix T)) (i : Fin (m+1)) (d : X (ka T) τ i) : Dr T τ i d = YY T d.1 i := by
  classical
  rw [YY_X, if_pos rfl]

lemma X_sum (τ : Finset (Ix T)) (i : Fin (m+1)) (d : X (ka T) τ i) :
    ∑ s : T i, d.1 ⟨i, s⟩ = 0 := by
  have h := d.2.2
  rw [Fintype.sum_sigma, Finset.sum_eq_single i] at h
  · exact h
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun s _ => d.2.1 _ fun h => hk' h.2
  · intro h; exact absurd (Finset.mem_univ _) h

lemma range_le (τ : Finset (Ix T)) (i : Fin (m+1)) (b : Space (m+1)) (a : ℝ)
    (h : ∀ s : T i, (⟨i, s⟩ : Ix T) ∈ τ → dl b (s : Space (m+1)) = a) :
    LinearMap.range (Dr T τ i) ≤ LinearMap.ker (dl b) := by
  rintro _ ⟨d, rfl⟩
  rw [LinearMap.mem_ker, Dr_YY, dl_YY]
  calc _ = ∑ s : T i, d.1 ⟨i, s⟩ * a := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : (⟨i, s⟩ : Ix T) ∈ τ
        · rw [h s hs]
        · rw [d.2.1 _ fun h => hs h.1, zero_mul, zero_mul]
    _ = 0 := by rw [← Finset.sum_mul, X_sum, zero_mul]

lemma range_le_span (τ : Finset (Ix T)) (i : Fin (m+1)) (F : Set (Space (m+1)))
    (h : ∀ s : T i, (⟨i, s⟩ : Ix T) ∈ τ → (s : Space (m+1)) ∈ F) (e : Space (m+1)) (he : e ∈ F) :
    LinearMap.range (Dr T τ i) ≤ vectorSpan ℝ F := by
  rintro _ ⟨d, rfl⟩
  have : Dr T τ i d = ∑ s : T i, d.1 ⟨i, s⟩ • ((s : Space (m+1)) - e) := by
    rw [Dr_YY]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, X_sum, zero_smul, sub_zero]; rfl
  rw [this]
  refine Submodule.sum_mem _ fun s _ => ?_
  by_cases hs : (⟨i, s⟩ : Ix T) ∈ τ
  · exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (h s hs) he)
  · rw [d.2.1 _ fun h => hs h.1, zero_smul]; exact Submodule.zero_mem _

/-- replace the normals with coefficient zero by members of the family -/
lemma exchange {ι : Type} (u : ι → Space (m+1)) (hsp : Submodule.span ℝ (range u) = ⊤)
    (ξ : Space (m+1)) (w : Fin (m+1) → Space (m+1)) (σ : Fin (m+1) → ℝ)
    (hdet : (Matrix.of w).det ≠ 0) (hξ : ξ = ∑ i, σ i • w i)
    (hw : ∀ i, σ i ≠ 0 → ∃ L, ∃ k : ℝ, w i = k • u L) (S : Finset (Fin (m+1))) :
    ∃ w' : Fin (m+1) → Space (m+1), (Matrix.of w').det ≠ 0 ∧ ξ = ∑ i, σ i • w' i ∧
      (∀ i, σ i ≠ 0 → w' i = w i) ∧ ∀ i ∈ S, ∃ L, ∃ k : ℝ, w' i = k • u L := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨w, hdet, hξ, fun _ _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i S hi ih =>
    obtain ⟨w', h1, h2, h3, h4⟩ := ih
    by_cases hσ : σ i = 0
    · let φ : Space (m+1) →ₗ[ℝ] ℝ :=
        { toFun := fun v => ((Matrix.of w').updateRow i v).det
          map_add' := fun v w => Matrix.det_updateRow_add _ i v w
          map_smul' := fun r v => by simpa using Matrix.det_updateRow_smul (Matrix.of w') i r v }
      have hL : ∃ L, φ (u L) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have hle : Submodule.span ℝ (range u) ≤ LinearMap.ker φ := by
          rw [Submodule.span_le]; rintro _ ⟨L, rfl⟩; exact hcon L
        rw [hsp] at hle
        have : φ (w' i) = 0 := hle (Submodule.mem_top (x := w' i))
        apply h1
        have e : ((Matrix.of w').updateRow i ((Matrix.of w') i)).det = 0 := this
        rwa [Matrix.updateRow_eq_self] at e
      obtain ⟨L, hL⟩ := hL
      refine ⟨Function.update w' i (u L), hL, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rw [h2]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji; rw [hσ, zero_smul, zero_smul]
        · rw [Function.update_of_ne hji]
      · have hji : j ≠ i := fun h => hj (h ▸ hσ)
        rw [Function.update_of_ne hji]; exact h3 j hj
      · by_cases hji : j = i
        · subst hji; exact ⟨L, 1, by rw [Function.update_self, one_smul]⟩
        · rw [Function.update_of_ne hji]
          exact h4 j ((Finset.mem_insert.1 hj).resolve_left hji)
    · refine ⟨w', h1, h2, h3, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [h3 j hσ]; exact hw j hσ
      · exact h4 j hj

open Classical in
/-- each cell of positive volume lies over exactly one vertex, or over none -/
lemma count (hT : ∀ i, (T i).Nonempty) (E : Lines (m+1))
    (hP : ∀ i, ∀ v : Space (m+1), v ≠ 0 → (∃ a : ℝ,
      (∀ x ∈ convexHull ℝ (T i : Set (Space (m+1))), dot v x ≤ a) ∧
      {x ∈ convexHull ℝ (T i : Set (Space (m+1))) | dot v x = a}.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ {x ∈ convexHull ℝ (T i : Set (Space (m+1))) |
        dot v x = a}).direction = m + 1 - 1) → ∃ L ∈ E, v ∈ L)
    (u : E → Space (m+1)) (hu : ∀ j, dl (u j) (u j) = 1)
    (hpar : ∀ L : E, ∀ v ∈ L.1, ∃ k : ℝ, v = k • u L)
    (hne : ∀ L M : E, (∃ c : ℝ, c • u L = u M) → L = M)
    (hsp : Submodule.span ℝ (range u) = ⊤)
    (ξ : Space (m+1)) (hξ : generic u ξ) (τ : Finset (Ix T))
    (hcell : Cell (ka T) (ww T) (cst T ξ) τ) (hv : volume (U (ka T) (ww T) τ 1) ≠ 0) :
    (∑ f : Fin (m+1) → E, if (rows u f).det ≠ 0 ∧ In T (fun i => vsign u ξ f i • u (f i)) τ
      then (1:ℝ) else 0) = if ∀ i, Module.finrank ℝ (X (ka T) τ i) = m then 1 else 0 := by
  obtain ⟨g1, g2⟩ := (U_scale (ka T) volume (ww T) hcell (t := 1) fun _ => one_pos).2 hv
  have hPi : ∀ i, Function.Injective (Dr T τ i) := fun i => by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    apply Subtype.ext
    refine g2 i d.1 d.2 ?_
    rw [B_ww]
    have : (fun k => ∑ s : T k, d.1 ⟨k, s⟩ • (s : Space (m+1))) = 0 := by
      funext k
      have := YY_X T τ i d k
      rw [hd, ite_self] at this
      exact this
    rw [this, map_zero]
  have hrk : ∀ i, Module.finrank ℝ (LinearMap.range (Dr T τ i)) =
      Module.finrank ℝ (X (ka T) τ i) := fun i => LinearMap.finrank_range_of_inj (hPi i)
  have hne' : ∀ i, ∃ s : T i, (⟨i, s⟩ : Ix T) ∈ τ := by
    intro i
    have : (U (ka T) (ww T) τ 1).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro h; rw [h] at hv; exact hv measure_empty
    obtain ⟨_, l, ⟨hl, hcol⟩, -⟩ := this
    by_contra hcon
    push Not at hcon
    have h1 : ∑ s : T i, l ⟨i, s⟩ = 1 := by rw [← col_ka, hcol]; rfl
    rw [Finset.sum_eq_zero fun s _ => hl.2 _ (hcon s)] at h1
    exact zero_ne_one h1
  have hsig : ∀ f : Fin (m+1) → E, (rows u f).det ≠ 0 → ∀ i, |vsign u ξ f i| = 1 := by
    intro f hf i
    obtain ⟨r, hr⟩ := expand (fun i => u (f i)) hf ξ
    have hv := vsign_eq u ξ f hf r hr i
    rw [hv.2]
    exact (sign_facts fun h0 => hξ f i hf (by rw [hv.1, h0, zero_mul])).1
  have hu0 : ∀ L, u L ≠ 0 := fun L h => by
    have := hu L; rw [h, map_zero] at this; exact zero_ne_one this
  -- a vertex over the cell fixes the direction spaces
  have key : ∀ f : Fin (m+1) → E, (rows u f).det ≠ 0 →
      In T (fun i => vsign u ξ f i • u (f i)) τ →
      (∀ i, Module.finrank ℝ (X (ka T) τ i) = m) ∧
      ∀ i, LinearMap.range (Dr T τ i) = LinearMap.ker (dl (u (f i))) := by
    intro f hf hin
    have hle : ∀ i, LinearMap.range (Dr T τ i) ≤ LinearMap.ker (dl (u (f i))) := by
      intro i
      obtain ⟨a, ha⟩ := Ex_level (convexHull ℝ (T i : Set (Space (m+1)))) (vsign u ξ f i • u (f i))
      have h1 := range_le T τ i (vsign u ξ f i • u (f i)) a fun s hs => ha _ (hin _ hs)
      intro x hx
      have h2 := h1 hx
      rw [LinearMap.mem_ker, dl_smul] at h2
      refine LinearMap.mem_ker.2 ((mul_eq_zero.1 h2).resolve_left fun h0 => ?_)
      have := hsig f hf i
      rw [h0, abs_zero] at this; exact zero_ne_one this
    have hker : ∀ i, Module.finrank ℝ (LinearMap.ker (dl (u (f i)))) = m := fun i =>
      ker_finrank (hu0 _)
    have hle' : ∀ i ∈ (Finset.univ : Finset (Fin (m+1))), Module.finrank ℝ (X (ka T) τ i) ≤ m :=
      fun i _ => (hrk i).symm.le.trans ((Submodule.finrank_mono (hle i)).trans (hker i).le)
    have hall : ∀ i, Module.finrank ℝ (X (ka T) τ i) = m := by
      have h1 : ∑ i, Module.finrank ℝ (X (ka T) τ i) = ∑ _i : Fin (m+1), m := by
        rw [← g1, Module.finrank_pi_fintype]
        simp [mul_comm]
      exact fun i => (Finset.sum_eq_sum_iff_of_le hle').1 h1 i (Finset.mem_univ i)
    exact ⟨hall, fun i => Submodule.eq_of_le_of_finrank_eq (hle i) (by rw [hrk, hall, hker])⟩
  by_cases hall : ∀ i, Module.finrank ℝ (X (ka T) τ i) = m
  swap
  · rw [if_neg hall]
    exact Finset.sum_eq_zero fun f _ => if_neg fun h => hall (key f h.1 h.2).1
  rw [if_pos hall]
  obtain ⟨w, σ, w1, w2, w3, w4⟩ := cell_normals T ξ τ (by convert hcell) fun i =>
    (hrk i).trans (hall i)
  have hw0 : ∀ i, w i ≠ 0 := fun i h => w2 (Matrix.det_eq_zero_of_row_eq_zero i fun j => by
    show w i j = 0; rw [h]; rfl)
  have hmax : ∀ i, ∀ s : T i, (⟨i, s⟩ : Ix T) ∈ τ →
      ∀ z ∈ convexHull ℝ (T i : Set (Space (m+1))),
        dl (σ i • w i) z ≤ dl (σ i • w i) (s : Space (m+1)) := by
    intro i s hs z hz
    have hsub : (T i : Set (Space (m+1))) ⊆
        {z | dl (σ i • w i) z ≤ dl (σ i • w i) (s : Space (m+1))} := by
      intro z hz
      show dl (σ i • w i) z ≤ dl (σ i • w i) (s : Space (m+1))
      rw [dl_smul, dl_smul]
      exact w4 i s hs ⟨z, Finset.mem_coe.1 hz⟩
    exact convexHull_min hsub (convex_halfSpace_le (dl (σ i • w i)).isLinear _) hz
  have hfac : ∀ i, σ i ≠ 0 → ∃ L, ∃ k : ℝ, w i = k • u L := by
    intro i hσ
    obtain ⟨s, hs⟩ := hne' i
    have hkk : LinearMap.ker (dl (σ i • w i)) = LinearMap.ker (dl (w i)) := by
      ext x; rw [LinearMap.mem_ker, LinearMap.mem_ker, dl_smul, mul_eq_zero, or_iff_right hσ]
    obtain ⟨L, hL, hmem⟩ := hP i (σ i • w i) (smul_ne_zero hσ (hw0 i))
      ⟨dl (σ i • w i) (s : Space (m+1)), hmax i s hs, ⟨s, mem_hullT T i s, rfl⟩, by
        rw [direction_affineSpan]
        have e : vectorSpan ℝ {x ∈ convexHull ℝ (T i : Set (Space (m+1))) |
            dot (σ i • w i) x = dl (σ i • w i) (s : Space (m+1))} = LinearMap.ker (dl (w i)) := by
          apply le_antisymm
          · rw [← hkk, vectorSpan_def, Submodule.span_le]
            rintro _ ⟨x, hx, y, hy, rfl⟩
            show dl (σ i • w i) (x - y) = 0
            rw [map_sub, sub_eq_zero]
            exact hx.2.trans hy.2.symm
          · rw [← w1 i]
            exact range_le_span T τ i _ (fun s' hs' => ⟨mem_hullT T i s',
              le_antisymm (hmax i s hs _ (mem_hullT T i s')) (hmax i s' hs' _ (mem_hullT T i s))⟩)
              s ⟨mem_hullT T i s, rfl⟩
        rw [e, ker_finrank (hw0 i)]⟩
    obtain ⟨k, hk⟩ := hpar ⟨L, hL⟩ _ hmem
    exact ⟨⟨L, hL⟩, (σ i)⁻¹ * k, by rw [mul_smul, ← hk, smul_smul, inv_mul_cancel₀ hσ, one_smul]⟩
  obtain ⟨w', p1, p2, p3, p4⟩ := exchange u hsp ξ w σ w2 w3 hfac Finset.univ
  choose f k hfk using fun i => p4 i (Finset.mem_univ i)
  have hdf : (Matrix.of w').det = (∏ i, k i) * (rows u f).det := by
    have : Matrix.of w' = Matrix.of fun i j => k i * (rows u f) i j := by
      ext i j
      show w' i j = _
      rw [hfk]; rfl
    rw [this, Matrix.det_mul_column]
  have hf : (rows u f).det ≠ 0 := fun h => p1 (by rw [hdf, h, mul_zero])
  have hexp : ξ = ∑ i, (σ i * k i) • u (f i) := by
    rw [p2]; exact Finset.sum_congr rfl fun i _ => by rw [hfk, smul_smul]
  have hvs := fun i => vsign_eq u ξ f hf (fun i => σ i * k i) hexp i
  have hsk : ∀ i, σ i * k i ≠ 0 := fun i h0 => hξ f i hf (by rw [(hvs i).1, h0, zero_mul])
  have hin : In T (fun i => vsign u ξ f i • u (f i)) τ := by
    rintro ⟨i, s⟩ hs
    refine ⟨mem_hullT T i s, fun z hz => ?_⟩
    have h1 := hmax i s hs z hz
    have h2 : σ i • w i = |σ i * k i| • (vsign u ξ f i • u (f i)) := by
      rw [(hvs i).2, smul_smul, (sign_facts (hsk i)).2.2, mul_smul, ← hfk,
        p3 i (left_ne_zero_of_mul (hsk i))]
    rw [h2, dl_smul (|σ i * k i|), dl_smul (|σ i * k i|)] at h1
    exact le_of_mul_le_mul_left h1 (abs_pos.2 (hsk i))
  rw [Finset.sum_eq_single f]
  · exact if_pos ⟨hf, hin⟩
  · intro f' _ hne2
    refine if_neg fun h => hne2 ?_
    funext i
    refine (hne (f i) (f' i) (par_of_ker (hu _) ?_)).symm
    rw [← (key f hf hin).2 i, ← (key f' h.1 h.2).2 i]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma vertex_formula (E : Lines (m+1)) (hE : spanningLines E) (u : E → Space (m+1))
    (hu : unitConormals E u) (ξ : Space (m+1)) (hξ : generic u ξ)
    (P : Fin (m+1) → Polytope (m+1)) (hP : ∀ i, supportedBy E (P i)) :
    scalarProduct (generatorFactors (List.ofFn P)) =
      ∑ f : Fin (m+1) → E, |(rows u f).det| *
        ∏ i, facetMass (P i).val (vsign u ξ f i • u (f i)) := by
  classical
  choose T hT using fun i => (P i).2
  have hgen : generatorFactors (List.ofFn P) = List.ofFn fun i =>
      ((m + 1 - 1, convexHull ℝ (T i : Set (Space (m+1)))) : Factor (m+1)) := by
    unfold generatorFactors
    rw [List.map_ofFn]
    congr 1
    funext i
    show (_, (P i).val) = _
    rw [← hT i]
  have hPv : ∀ i, (P i).val = convexHull ℝ (T i : Set (Space (m+1))) := fun i => (hT i).symm
  rw [hgen]
  simp only [hPv]
  by_cases hne : ∀ i, (T i).Nonempty
  swap
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    have h1 : convexHull ℝ (T i : Set (Space (m+1))) = ∅ := by rw [hi]; simp
    rw [Finset.sum_eq_zero fun f _ => by
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      unfold facetMass; rw [h1]; simp]
    rw [sp_eq, S_ofFn]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [rtv_ofFn, Set.univ_pi_eq_empty (i := i) (by simp only [h1, smul_set_empty])]
    simp
  have hu1 : ∀ L, dl (u L) (u L) = 1 := fun L => (hu L).2
  have hu0 : ∀ L, u L ≠ 0 := fun L h => by
    have := hu1 L; rw [h, map_zero] at this; exact zero_ne_one this
  have hpar : ∀ L : E, ∀ v ∈ L.1, ∃ k : ℝ, v = k • u L := by
    intro L v hv
    have h0 : (⟨u L, (hu L).1⟩ : L.1) ≠ 0 := fun h => hu0 L (congrArg Subtype.val h)
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1 (hE.1 L.1 L.2) ⟨v, hv⟩
    exact ⟨r, (congrArg Subtype.val hr).symm⟩
  have hinj : ∀ L M : E, (∃ c : ℝ, c • u L = u M) → L = M := by
    rintro L M ⟨c, hc⟩
    apply Subtype.ext
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · intro v hv
      obtain ⟨k, rfl⟩ := hpar M v hv
      rw [← hc]
      exact L.1.smul_mem _ (L.1.smul_mem _ (hu L).1)
    · rw [hE.1 L.1 L.2, hE.1 M.1 M.2]
  have hsp : Submodule.span ℝ (range u) = ⊤ := by
    rw [← top_le_iff, ← hE.2, Submodule.span_le]
    rintro v ⟨L, hL, hv⟩
    obtain ⟨k, rfl⟩ := hpar ⟨L, hL⟩ v hv
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  rw [sp_cells T hne (cst T ξ)]
  have hR : ∀ f : Fin (m+1) → E, |(rows u f).det| *
      ∏ i, facetMass (convexHull ℝ (T i : Set (Space (m+1)))) (vsign u ξ f i • u (f i)) =
      ∑ τ ∈ Finset.univ.filter (fun τ => Cell (ka T) (ww T) (cst T ξ) τ),
        (volume (U (ka T) (ww T) τ 1)).toReal *
        if (rows u f).det ≠ 0 ∧ In T (fun i => vsign u ξ f i • u (f i)) τ then (1:ℝ) else 0 := by
    intro f
    by_cases hf : (rows u f).det = 0
    · rw [hf, abs_zero, zero_mul]
      exact (Finset.sum_eq_zero fun τ _ => by rw [if_neg fun h => h.1 rfl, mul_zero]).symm
    · rw [vertex_term T hne u hu1 ξ hξ f hf, ← Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h : In T (fun i => vsign u ξ f i • u (f i)) τ
      · rw [if_pos h, if_pos ⟨hf, h⟩, mul_one]
      · rw [if_neg h, if_neg fun h' => h h'.2, mul_zero]
  rw [Finset.sum_congr rfl fun f _ => hR f, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [← Finset.mul_sum]
  by_cases hv : volume (U (ka T) (ww T) τ 1) = 0
  · rw [hv]; simp
  congr 1
  symm
  refine count T hne E (fun i v hv0 hv1 => ?_) u hu1 hpar hinj hsp ξ hξ τ (Finset.mem_filter.1 hτ).2 hv
  refine hP i v ⟨hv0, ?_⟩
  rw [hPv]; exact hv1
end Main
end OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H1
theorem result : OMA.R_arxiv_2504_16678_R1_H3_R1_H3_R1.H1 := by
  intro n hn E hE u hu ξ hξ P hP
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H1.vertex_formula E hE u hu ξ hξ P hP

end Child0

namespace Child1

/-!
# A factor of dilation degree `n` splits off as a volume

Credit: @bigdegenenergy

The volume of relative translations with a dilated polytope `s • Q` is a polynomial in `s` of
degree at most `n`. Dominated convergence identifies its coefficient of degree `n`: it is the
volume of `Q` times the volume without `Q`. The first sections (polynomiality, permutation
invariance, Fubini) are the ones of the proof of `arxiv-2504.16678.R1.H3.R1.H2`.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H2
open MeasureTheory Set Filter Topology OMA.S_arxiv_2504_16678
open scoped Pointwise

section InclusionExclusion

open Classical in
/-- one if the set is nonempty, else zero -/
noncomputable def ne {X : Type*} (S : Set X) : ℝ := if S.Nonempty then 1 else 0

lemma ne_of {X : Type*} {S : Set X} (h : S.Nonempty) : ne S = 1 := if_pos h
lemma ne_not {X : Type*} {S : Set X} (h : ¬ S.Nonempty) : ne S = 0 := if_neg h

variable {ι : Type*}

lemma cut {X : Set (ι → ℝ)} (hX : Convex ℝ X) (a : ι) :
    ne X - ne (X ∩ {l | 1 ≤ l a}) = ne (X ∩ {l | l a ≤ 1}) - ne (X ∩ {l | l a = 1}) := by
  by_cases h0 : X.Nonempty
  swap
  · have h : ∀ Y : Set (ι → ℝ), ne (X ∩ Y) = 0 := fun Y => ne_not fun h => h0 h.left
    rw [h, h, h, ne_not h0]
  rw [ne_of h0]
  by_cases h1 : (X ∩ {l | 1 ≤ l a}).Nonempty
  · by_cases h2 : (X ∩ {l | l a ≤ 1}).Nonempty
    · have h3 : (X ∩ {l | l a = 1}).Nonempty := by
        obtain ⟨x, hx, hx1⟩ := h1
        obtain ⟨y, hy, hy1⟩ := h2
        have hc := (hX.linear_image (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a)).ordConnected
        obtain ⟨z, hz, hz1⟩ := hc.out ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ ⟨hy1, hx1⟩
        exact ⟨z, hz, hz1⟩
      rw [ne_of h1, ne_of h2, ne_of h3]
    · have h3 : ¬ (X ∩ {l | l a = 1}).Nonempty := fun ⟨z, hz, h⟩ => h2 ⟨z, hz, le_of_eq h⟩
      rw [ne_of h1, ne_not h2, ne_not h3]; norm_num
  · have h2 : (X ∩ {l | l a ≤ 1}).Nonempty := by
      obtain ⟨x, hx⟩ := h0
      refine ⟨x, hx, ?_⟩
      change x a ≤ 1
      by_contra h
      exact h1 ⟨x, hx, (not_le.mp h).le⟩
    have h3 : ¬ (X ∩ {l | l a = 1}).Nonempty := fun ⟨z, hz, h⟩ => h1 ⟨z, hz, ge_of_eq h⟩
    rw [ne_not h1, ne_of h2, ne_not h3]

lemma ie [DecidableEq ι] (S : Finset ι) : ∀ {L : Set (ι → ℝ)}, Convex ℝ L →
    (∀ l ∈ L, ∃ i ∈ S, 1 ≤ l i) →
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ne (L ∩ {l | ∀ i ∈ T, 1 ≤ l i}) = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro L _ hcov
    have : ¬ L.Nonempty := fun ⟨l, hl⟩ => by simpa using hcov l hl
    simp [ne_not this]
  | @insert a S ha ih =>
    intro L hL hcov
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    have hT : ∀ T : Finset ι, Convex ℝ (L ∩ {l | ∀ i ∈ T, 1 ≤ l i}) := fun T => by
      refine hL.inter ?_
      intro x hx y hy p q hp hq hpq i hi
      have := hx i hi
      have := hy i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    have key : ∀ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ne (L ∩ {l | ∀ i ∈ T, 1 ≤ l i}) +
        (-1 : ℝ) ^ (insert a T).card * ne (L ∩ {l | ∀ i ∈ insert a T, 1 ≤ l i}) =
        (-1 : ℝ) ^ T.card * (ne (L ∩ {l | ∀ i ∈ T, 1 ≤ l i}) -
          ne ((L ∩ {l | ∀ i ∈ T, 1 ≤ l i}) ∩ {l | 1 ≤ l a})) := by
      intro T hTS
      have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hTS h)
      have : L ∩ {l | ∀ i ∈ insert a T, 1 ≤ l i} =
          (L ∩ {l | ∀ i ∈ T, 1 ≤ l i}) ∩ {l | 1 ≤ l a} := by
        ext l
        simp only [mem_inter_iff, mem_setOf_eq, Finset.forall_mem_insert]
        tauto
      rw [Finset.card_insert_of_notMem haT, this, pow_succ]
      ring
    rw [Finset.sum_congr rfl key]
    by_cases hB : ∃ m ∈ L, m a < 1
    · obtain ⟨m, hm, hma⟩ := hB
      have hcov' : ∀ l ∈ L, l a ≤ 1 → ∃ i ∈ S, 1 ≤ l i := by
        intro l hl hla
        by_contra hcon
        push Not at hcon
        have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ S, (1 - t) * l i + t * m i < 1 := by
          rw [Filter.eventually_all_finset]
          intro i hi
          have hc : Continuous fun t : ℝ => (1 - t) * l i + t * m i := by fun_prop
          have : Tendsto (fun t : ℝ => (1 - t) * l i + t * m i) (𝓝 0) (𝓝 (l i)) := by
            simpa using hc.tendsto 0
          exact nhdsWithin_le_nhds (this.eventually (gt_mem_nhds (hcon i hi)))
        have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
          nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
        obtain ⟨t, h1, h2, h3⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
        have h3 : 0 < t := h3
        have hmem := hL hl hm (by linarith : 0 ≤ 1 - t) h3.le (by ring)
        obtain ⟨i, hi, h4⟩ := hcov _ hmem
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h4
        rcases Finset.mem_insert.mp hi with rfl | hi
        · nlinarith
        · exact absurd (h1 i hi) (not_lt.mpr h4)
      have e : ∀ T : Finset ι, ∀ Y : Set (ι → ℝ), (L ∩ {l | ∀ i ∈ T, 1 ≤ l i}) ∩ Y =
          (L ∩ Y) ∩ {l | ∀ i ∈ T, 1 ≤ l i} := fun T Y => inter_right_comm _ _ _
      simp_rw [cut (hT _) a, mul_sub, Finset.sum_sub_distrib, e]
      rw [ih, ih, sub_zero]
      · refine hL.inter ?_
        intro x hx y hy p q hp hq hpq
        have hx : x a = 1 := hx
        have hy : y a = 1 := hy
        simp only [mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, hy]
        linarith
      · exact fun l hl => hcov' l hl.1 (le_of_eq hl.2)
      · refine hL.inter ?_
        intro x hx y hy p q hp hq hpq
        have hx : x a ≤ 1 := hx
        have hy : y a ≤ 1 := hy
        simp only [mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
      · exact fun l hl => hcov' l hl.1 hl.2
    · push Not at hB
      refine Finset.sum_eq_zero fun T _ => ?_
      have : (L ∩ {l | ∀ i ∈ T, 1 ≤ l i}) ∩ {l | 1 ≤ l a} = L ∩ {l | ∀ i ∈ T, 1 ≤ l i} :=
        inter_eq_left.mpr fun l hl => hB l hl.1
      rw [this, sub_self, mul_zero]

end InclusionExclusion

section Poly
open Polynomial

/-- sequences given by a polynomial of degree at most `n` -/
def PolyN (n : ℕ) : Submodule ℝ (ℕ → ℝ) where
  carrier := {f | ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ s : ℕ, f s = p.eval (s : ℝ)}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨p, hp, h1⟩ ⟨q, hq, h2⟩
    exact ⟨p + q, (natDegree_add_le _ _).trans (max_le hp hq), fun s => by simp [h1, h2]⟩
  smul_mem' := by
    rintro c f ⟨p, hp, h1⟩
    exact ⟨C c * p, (natDegree_C_mul_le _ _).trans hp, fun s => by simp [h1]⟩

lemma poly_of_diff (f : ℕ → ℝ) (m : ℕ) (h : ∀ s, (fwdDiff 1)^[m] f s = 0) :
    ∃ p : ℝ[X], ∀ s : ℕ, f s = p.eval (s : ℝ) := by
  have hz : ∀ k, m ≤ k → (fwdDiff 1)^[k] f 0 = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Function.iterate_add_apply]
    have h0 : (fwdDiff 1)^[m] f = 0 := funext h
    rw [h0]
    have : ∀ j : ℕ, (fwdDiff 1)^[j] (0 : ℕ → ℝ) = 0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih]; funext x; simp [fwdDiff]
    rw [this]; rfl
  refine ⟨∑ k ∈ Finset.range m, C ((fwdDiff 1)^[k] f 0 / (k.factorial : ℝ)) *
    descPochhammer ℝ k, fun s => ?_⟩
  have h1 := shift_eq_sum_fwdDiff_iter 1 f s 0
  rw [smul_eq_mul, mul_one, zero_add] at h1
  rw [h1, eval_finset_sum]
  have h2 : ∀ k, (C ((fwdDiff 1)^[k] f 0 / (k.factorial : ℝ)) * descPochhammer ℝ k).eval (s : ℝ) =
      s.choose k • (fwdDiff 1)^[k] f 0 := by
    intro k
    rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      nsmul_eq_mul]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  simp_rw [h2]
  have a1 : ∑ k ∈ Finset.range (s + 1), s.choose k • (fwdDiff 1)^[k] f 0 =
      ∑ k ∈ Finset.range (s + 1 + m), s.choose k • (fwdDiff 1)^[k] f 0 := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
  have a2 : ∑ k ∈ Finset.range m, s.choose k • (fwdDiff 1)^[k] f 0 =
      ∑ k ∈ Finset.range (s + 1 + m), s.choose k • (fwdDiff 1)^[k] f 0 := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [hz k hk, smul_zero]
  rw [a1, a2]

lemma deg_bound (p : ℝ[X]) (n : ℕ) (c : ℝ) (h : ∀ s : ℕ, |p.eval (s : ℝ)| ≤ c * ((s : ℝ) + 1) ^ n) :
    p.natDegree ≤ n := by
  by_contra hcon
  push Not at hcon
  have hq : ((X + C (1 : ℝ)) ^ n).natDegree = n := by
    rw [natDegree_pow, natDegree_X_add_C, mul_one]
  have hq0 : (X + C (1 : ℝ)) ^ n ≠ 0 := pow_ne_zero _ (X_add_C_ne_zero _)
  have hdeg : ((X + C (1 : ℝ)) ^ n).degree < p.degree := by
    apply degree_lt_degree; rw [hq]; exact hcon
  have ht := (abs_div_tendsto_atTop_of_degree_gt p _ hdeg hq0).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨s, hs⟩ := (ht.eventually (eventually_gt_atTop c)).exists
  simp only [Function.comp, eval_pow, eval_add, eval_X, eval_C] at hs
  have hp : 0 < ((s : ℝ) + 1) ^ n := by positivity
  rw [abs_div, abs_of_pos hp, lt_div_iff₀ hp] at hs
  exact absurd (h s) (not_le.mpr hs)

lemma pw_eq (n d s : ℕ) : projectionWeight n d s =
    (Lagrange.basis (Finset.Icc 1 (n+1)) (fun j : ℕ => (j : ℝ)) s).coeff d := by
  unfold projectionWeight Lagrange.basis Lagrange.basisDivisor
  simp only [mul_comm]

/-- the weights extract a coefficient -/
lemma pw_coeff (n d : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ n) :
    ∑ s : Fin (n+1), projectionWeight n d (s.val+1) * q.eval (((s.val+1 : ℕ) : ℝ)) = q.coeff d := by
  have hdeg : q.degree < (Finset.Icc 1 (n+1)).card := by
    rw [Nat.card_Icc]
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast (by omega : q.natDegree < n + 1 + 1 - 1)
  have h := Lagrange.eq_interpolate (s := Finset.Icc 1 (n+1)) (v := fun j : ℕ => (j : ℝ))
    (fun a _ b _ hab => Nat.cast_injective hab) hdeg
  conv_rhs => rw [h, Lagrange.interpolate_apply, finset_sum_coeff]
  rw [Fin.sum_univ_eq_sum_range (fun s => projectionWeight n d (s+1) * q.eval (((s+1 : ℕ) : ℝ)))]
  rw [← Finset.sum_image (s := Finset.range (n+1)) (g := fun s => s + 1)
    (f := fun s => projectionWeight n d s * q.eval ((s : ℕ) : ℝ))
    (fun a _ b _ hab => by simpa using hab)]
  have : (Finset.range (n+1)).image (fun s => s + 1) = Finset.Icc 1 (n+1) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ha, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
  rw [this]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_C_mul, pw_eq, mul_comm]

lemma pw_scale (n d m : ℕ) {f : ℕ → ℝ} (hf : f ∈ PolyN n) :
    ∑ s : Fin (n+1), projectionWeight n d (s.val+1) * f (m * (s.val+1)) =
      (m : ℝ) ^ d * ∑ s : Fin (n+1), projectionWeight n d (s.val+1) * f (s.val+1) := by
  obtain ⟨p, hp, h⟩ := hf
  simp only [h]
  rw [pw_coeff n d p hp]
  have h2 := pw_coeff n d (p.comp (C (m:ℝ) * X))
    ((natDegree_comp_le).trans (by
      calc p.natDegree * (C (m:ℝ) * X).natDegree ≤ p.natDegree * 1 :=
            Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)
        _ ≤ n := by omega))
  rw [comp_C_mul_X_coeff] at h2
  rw [mul_comm, ← h2]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [eval_comp, eval_mul, eval_C, eval_X]
  push_cast; ring

lemma pw_total (n : ℕ) {f : ℕ → ℝ} (hf : f ∈ PolyN n) :
    ∑ d ∈ Finset.range (n+1), ∑ s : Fin (n+1), projectionWeight n d (s.val+1) * f (s.val+1) =
      f 1 := by
  obtain ⟨p, hp, h⟩ := hf
  simp only [h, pw_coeff n _ p hp]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp

end Poly

section Volume

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  [FiniteDimensional ℝ Z] (μ : Measure Z) [μ.IsAddHaarMeasure]

lemma mem_smul_hull {S : Finset Z} (hS : S.Nonempty) {c : ℝ} (hc : 0 ≤ c) (x : Z) :
    x ∈ c • convexHull ℝ (S : Set Z) ↔
      ∃ w : Z → ℝ, (∀ y ∈ S, 0 ≤ w y) ∧ ∑ y ∈ S, w y = c ∧ ∑ y ∈ S, w y • y = x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, h1, h2, h3⟩ := Finset.mem_convexHull'.mp hy
    refine ⟨fun y => c * w y, fun y hy => mul_nonneg hc (h1 y hy), ?_, ?_⟩
    · rw [← Finset.mul_sum, h2, mul_one]
    · simp_rw [mul_smul]
      rw [← Finset.smul_sum, h3]
  · rintro ⟨w, h1, h2, rfl⟩
    rcases hc.eq_or_lt with rfl | hc
    · have h0 : ∀ y ∈ S, w y = 0 := (Finset.sum_eq_zero_iff_of_nonneg h1).mp h2
      rw [Finset.sum_eq_zero fun y hy => by rw [h0 y hy, zero_smul]]
      obtain ⟨y, hy⟩ := hS
      exact ⟨y, subset_convexHull ℝ _ hy, zero_smul _ _⟩
    · refine ⟨∑ y ∈ S, (w y / c) • y, Finset.mem_convexHull'.mpr ⟨fun y => w y / c,
        fun y hy => div_nonneg (h1 y hy) hc.le, ?_, rfl⟩, ?_⟩
      · rw [← Finset.sum_div, h2, div_self hc.ne']
      · change c • _ = _
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ hc.ne']

lemma vol_diff {M : Set Z} (hM : IsCompact M) (hMc : Convex ℝ M) (S : Finset Z)
    (hS : S.Nonempty) (s : ℕ) :
    (fwdDiff 1)^[S.card] (fun s : ℕ => (μ (M + (s : ℝ) • convexHull ℝ (S : Set Z))).toReal) s
      = 0 := by
  classical
  set K := convexHull ℝ (S : Set Z) with hK
  have hKk : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  set A : ℕ → Set Z := fun j => M + ((s + (S.card - j) : ℕ) : ℝ) • K with hA
  have hAk : ∀ j, IsCompact (A j) := fun j => hM.add (hKk.smul _)
  have hpt : ∀ z : Z, ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card *
      (A T.card).indicator (fun _ => (1 : ℝ)) (z - ∑ y ∈ T, y) = 0 := by
    intro z
    set L : Set (Z → ℝ) := {l | (∀ y ∈ S, 0 ≤ l y) ∧ ∑ y ∈ S, l y = s + S.card ∧
      z - ∑ y ∈ S, l y • y ∈ M} with hL
    have hLc : Convex ℝ L := by
      rintro x ⟨x1, x2, x3⟩ y ⟨y1, y2, y3⟩ p q hp hq hpq
      refine ⟨fun i hi => ?_, ?_, ?_⟩
      · have := x1 i hi
        have := y1 i hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, x2, y2, ← add_mul, hpq,
          one_mul]
      · have := hMc x3 y3 hp hq hpq
        have e : p • (z - ∑ y ∈ S, x y • y) + q • (z - ∑ i ∈ S, y i • i) =
            z - ∑ i ∈ S, (p • x + q • y) i • i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
            Finset.sum_add_distrib, ← Finset.smul_sum]
          have : z = (p + q) • z := by rw [hpq, one_smul]
          conv_rhs => rw [this]
          module
        rw [e] at this; exact this
    have hcov : ∀ l ∈ L, ∃ i ∈ S, 1 ≤ l i := by
      rintro l ⟨l1, l2, l3⟩
      by_contra hcon
      push Not at hcon
      have := Finset.sum_lt_sum_of_nonempty hS hcon
      rw [l2] at this
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
      have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      linarith
    rw [← ie S hLc hcov]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTS := Finset.mem_powerset.mp hT
    congr 1
    have hcard : ((s + (S.card - T.card) : ℕ) : ℝ) = s + S.card - T.card := by
      rw [Nat.cast_add, Nat.cast_sub (Finset.card_le_card hTS)]; ring
    have hs1 : ∑ y ∈ S, (if y ∈ T then (1:ℝ) else 0) = T.card := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTS]; simp
    have hs2 : ∑ y ∈ S, (if y ∈ T then (1:ℝ) else 0) • y = ∑ y ∈ T, y := by
      simp_rw [ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTS]
    have hiff : z - ∑ y ∈ T, y ∈ A T.card ↔ (L ∩ {l | ∀ i ∈ T, 1 ≤ l i}).Nonempty := by
      constructor
      · rintro ⟨m, hm, k, hk, h⟩
        obtain ⟨w, w1, w2, w3⟩ := (mem_smul_hull hS (Nat.cast_nonneg _) k).mp hk
        refine ⟨fun y => w y + if y ∈ T then 1 else 0, ⟨fun y hy => ?_, ?_, ?_⟩, fun y hy => ?_⟩
        · have := w1 y hy
          change 0 ≤ w y + _
          split_ifs <;> linarith
        · rw [Finset.sum_add_distrib, w2, hs1, hcard]; ring
        · simp_rw [add_smul]
          rw [Finset.sum_add_distrib, w3, hs2]
          have h : m + k = z - ∑ y ∈ T, y := h
          have : z - (k + ∑ y ∈ T, y) = m := by rw [add_comm k, ← sub_sub, ← h]; abel
          rw [this]; exact hm
        · change 1 ≤ w y + _
          rw [if_pos hy]; linarith [w1 y (hTS hy)]
      · rintro ⟨l, ⟨l1, l2, l3⟩, l4⟩
        refine ⟨_, l3, ∑ y ∈ S, (l y - if y ∈ T then (1:ℝ) else 0) • y,
          (mem_smul_hull hS (Nat.cast_nonneg _) _).mpr
            ⟨fun y => l y - if y ∈ T then 1 else 0, fun y hy => ?_, ?_, rfl⟩, ?_⟩
        · change 0 ≤ l y - _
          split_ifs with h
          · linarith [l4 y h]
          · linarith [l1 y hy]
        · rw [Finset.sum_sub_distrib, l2, hs1, hcard]
        · simp_rw [sub_smul]
          rw [Finset.sum_sub_distrib, hs2]
          change _ + _ = _
          abel
    by_cases h : z - ∑ y ∈ T, y ∈ A T.card
    · rw [indicator_of_mem h, ne_of (hiff.mp h)]
    · rw [indicator_of_notMem h, ne_not fun h' => h (hiff.mpr h')]
  have hint : ∀ T : Finset Z, Integrable (fun z => (-1 : ℝ) ^ T.card *
      (A T.card).indicator (fun _ => (1 : ℝ)) (z - ∑ y ∈ T, y)) μ := fun T => by
    refine Integrable.const_mul ?_ _
    exact ((integrable_indicator_iff (hAk _).measurableSet).mpr
      (integrableOn_const (hAk _).measure_lt_top.ne)).comp_sub_right _
  have hI : ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * (μ (A T.card)).toReal = 0 := by
    have h1 : ∫ z, ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card *
      (A T.card).indicator (fun _ => (1 : ℝ)) (z - ∑ y ∈ T, y) ∂μ = 0 := by
      simp_rw [hpt]; simp
    rw [integral_finsetSum _ fun T _ => hint T] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [integral_const_mul, integral_sub_right_eq_self
      (fun z => (A T.card).indicator (fun _ => (1 : ℝ)) z),
      integral_indicator_const _ (hAk _).measurableSet, smul_eq_mul, mul_one]
    rfl
  rw [Finset.sum_powerset_apply_card (fun j => (-1 : ℝ) ^ j * (μ (A j)).toReal)] at hI
  rw [fwdDiff_iter_eq_sum_shift, ← Finset.sum_range_reflect, ← hI]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ S.card := by rw [Finset.mem_range] at hj; omega
  have e1 : S.card + 1 - 1 - j = S.card - j := by omega
  have e2 : S.card - (S.card - j) = j := by omega
  rw [e1, e2, Nat.choose_symm hj]
  simp only [hA, smul_eq_mul, mul_one, nsmul_eq_mul, zsmul_eq_mul]
  push_cast; ring

lemma vol_growth {n : ℕ} (J : (Fin n → ℝ) →ₗ[ℝ] Z) {M : Set Z} (hM : IsCompact M)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    ∃ c : ℝ, ∀ s : ℕ, (μ (M + (s : ℝ) • (J '' K))).toReal ≤ c * ((s : ℝ) + 1) ^ n := by
  obtain ⟨R0, hR0⟩ := hK.isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := exists_nat_ge R0
  set D : Set Z := M + J '' (Icc 0 1) with hD
  have hDk : IsCompact D := hM.add (isCompact_Icc.image J.continuous_of_finiteDimensional)
  refine ⟨(2 * R + 1) ^ n * (μ D).toReal, fun s => ?_⟩
  set y : (Fin n → Fin (2 * s * R + 1)) → (Fin n → ℝ) := fun j i => (j i : ℝ) - s * R with hy
  have hsub : M + (s : ℝ) • (J '' K) ⊆ ⋃ j, (fun z => J (y j) + z) '' D := by
    rintro _ ⟨m, hm, _, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
    have hki : ∀ i, |k i| ≤ R := fun i =>
      ((norm_le_pi_norm k i).trans (hR0 k hk)).trans hR
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have h0 : ∀ i, 0 ≤ s * k i + s * R := fun i => by
      have := (abs_le.mp (hki i)).1; nlinarith
    have hlt : ∀ i, ⌊s * k i + s * R⌋₊ < 2 * s * R + 1 := fun i => by
      rw [Nat.lt_succ_iff]
      apply Nat.floor_le_of_le
      have := (abs_le.mp (hki i)).2
      push_cast; nlinarith
    set j : Fin n → Fin (2 * s * R + 1) := fun i => ⟨⌊s * k i + s * R⌋₊, hlt i⟩ with hj
    have hji : ∀ i, ((j i : ℕ) : ℝ) = (⌊s * k i + s * R⌋₊ : ℝ) := fun i => rfl
    rw [mem_iUnion]
    refine ⟨j, m + J ((s : ℝ) • k - y j),
      ⟨m, hm, J ((s : ℝ) • k - y j), ⟨(s : ℝ) • k - y j, ?_, rfl⟩, rfl⟩, ?_⟩
    · constructor
      · intro i
        have := Nat.floor_le (h0 i)
        simp only [hy, hji, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
      · intro i
        have := Nat.lt_floor_add_one (s * k i + s * R)
        simp only [hy, hji, Pi.one_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
    · change J (y j) + (m + J ((s : ℝ) • k - y j)) = m + (s : ℝ) • J k
      rw [map_sub, map_smul]; abel
  have hle : μ (M + (s : ℝ) • (J '' K)) ≤ ((2 * s * R + 1) ^ n : ℕ) * μ D := by
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    simp only [image_add_left, measure_preimage_add]
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hfin := hDk.measure_lt_top (μ := μ)
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin.ne) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
  refine h1.trans ?_
  have e : (2 * (R:ℝ) + 1) ^ n * (μ D).toReal * ((s : ℝ) + 1) ^ n =
      ((2 * (R:ℝ) + 1) * ((s : ℝ) + 1)) ^ n * (μ D).toReal := by rw [mul_pow]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  have : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have : (0:ℝ) ≤ R := Nat.cast_nonneg R
  nlinarith

lemma vol_poly {n : ℕ} (J : (Fin n → ℝ) →ₗ[ℝ] Z) {M : Set Z} (hM : IsCompact M)
    (hMc : Convex ℝ M) (P : Polytope n) :
    (fun s : ℕ => (μ (M + (s : ℝ) • (J '' P.val))).toReal) ∈ PolyN n := by
  classical
  obtain ⟨_, S, rfl⟩ := P
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨0, by simp, fun s => by simp⟩
  have hK := S.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨c, hc⟩ := vol_growth μ J hM hK
  have e : J '' convexHull ℝ (S : Set (Fin n → ℝ)) = convexHull ℝ ((S.image J : Finset Z) : Set Z) := by
    rw [Finset.coe_image]; exact J.image_convexHull _
  obtain ⟨p, hp⟩ := poly_of_diff (fun s : ℕ => (μ (M + (s : ℝ) •
    convexHull ℝ ((S.image J : Finset Z) : Set Z))).toReal) _
      (vol_diff μ hM hMc (S.image J) (hS.image J))
  refine ⟨p, deg_bound p n c fun s => ?_, fun s => ?_⟩
  · rw [← hp s, abs_of_nonneg ENNReal.toReal_nonneg, ← e]; exact hc s
  · rw [← hp s, ← e]

end Volume

section Lists

variable {n : ℕ}

/-- compact convex -/
def Kc (K : Set (Space n)) : Prop := IsCompact K ∧ Convex ℝ K

/-- all members compact convex -/
def CC (l : List (Set (Space n))) : Prop := ∀ K ∈ l, Kc K

lemma CC.cons {K : Set (Space n)} {l : List (Set (Space n))} (hK : Kc K) (hl : CC l) :
    CC (K :: l) := by
  intro A hA
  rcases List.mem_cons.mp hA with rfl | hA
  · exact hK
  · exact hl A hA

lemma CC.append {l l' : List (Set (Space n))} (h : CC l) (h' : CC l') : CC (l ++ l') := by
  intro A hA
  rcases List.mem_append.mp hA with hA | hA
  · exact h A hA
  · exact h' A hA

lemma Kc.smul {K : Set (Space n)} (hK : Kc K) (c : ℝ) : Kc (c • K) := ⟨hK.1.smul c, hK.2.smul c⟩

lemma poly_Kc (P : Polytope n) : Kc P.val := by
  obtain ⟨P, s, rfl⟩ := P
  exact ⟨s.finite_toSet.isCompact_convexHull ℝ, convex_convexHull ℝ _⟩

lemma poly_smul (c : ℝ) (P : Polytope n) : ∃ Q : Polytope n, Q.val = c • P.val := by
  classical
  obtain ⟨P, s, rfl⟩ := P
  refine ⟨⟨_, s.image (fun x => c • x), rfl⟩, ?_⟩
  change convexHull ℝ _ = _
  rw [Finset.coe_image, image_smul, convexHull_smul]

lemma poly_neg (P : Polytope n) : ∃ Q : Polytope n, Q.val = (fun x : Space n => -x) '' P.val := by
  obtain ⟨Q, hQ⟩ := poly_smul (-1) P
  refine ⟨Q, hQ.trans ?_⟩
  rw [← image_smul]
  exact image_congr fun x _ => by simp

/-- the translation set -/
def TS (A : Set (Space n)) (l : List (Set (Space n))) : Set (Fin l.length → Space n) :=
  {z | ∃ x ∈ A, ∀ i, x - z i ∈ l.get i}

lemma rtv_cons (A : Set (Space n)) (l : List (Set (Space n))) :
    relativeTranslationVolume (A :: l) = (volume (TS A l)).toReal := rfl

/-- the diagonal map -/
def diag (n m : ℕ) : Space n →ₗ[ℝ] (Fin m → Space n) := LinearMap.pi fun _ => LinearMap.id

/-- translations with base point zero -/
def MM (l : List (Set (Space n))) : Set (Fin l.length → Space n) := {z | ∀ i, -z i ∈ l.get i}

lemma TS_eq (A : Set (Space n)) (l : List (Set (Space n))) :
    TS A l = MM l + diag n l.length '' A := by
  ext z
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨fun i => z i - x, fun i => ?_, _, ⟨x, hx, rfl⟩, ?_⟩
    · have := h i
      rwa [← neg_sub] at this
    · funext i; exact sub_add_cancel _ _
  · rintro ⟨m, hm, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, fun i => ?_⟩
    have h : x - (m i + x) ∈ l.get i := by
      have := hm i
      rwa [show x - (m i + x) = -m i by abel]
    exact h

lemma MM_compact {l : List (Set (Space n))} (hl : CC l) : IsCompact (MM l) := by
  have : MM l = univ.pi fun i => -(l.get i) := by
    ext z; simp [MM]
  rw [this]
  exact isCompact_univ_pi fun i => (hl _ (List.get_mem l i)).1.neg

lemma MM_convex {l : List (Set (Space n))} (hl : CC l) : Convex ℝ (MM l) := by
  have : MM l = univ.pi fun i => -(l.get i) := by
    ext z; simp [MM]
  rw [this]
  exact convex_pi fun i _ => (hl _ (List.get_mem l i)).2.neg

lemma TS_compact {A : Set (Space n)} {l : List (Set (Space n))} (hA : IsCompact A) (hl : CC l) :
    IsCompact (TS A l) := by
  rw [TS_eq]
  exact (MM_compact hl).add (hA.image (diag n l.length).continuous_of_finiteDimensional)

lemma TS_convex {A : Set (Space n)} {l : List (Set (Space n))} (hA : Convex ℝ A) (hl : CC l) :
    Convex ℝ (TS A l) := by
  rw [TS_eq]
  exact (MM_convex hl).add (hA.linear_image _)

lemma rtv_poly (P : Polytope n) {l : List (Set (Space n))} (hl : CC l) :
    (fun s : ℕ => relativeTranslationVolume (((s : ℝ) • P.val) :: l)) ∈ PolyN n := by
  have h := vol_poly (volume : Measure (Fin l.length → Space n)) (diag n l.length)
    (MM_compact hl) (MM_convex hl) P
  convert h using 1
  funext s
  rw [rtv_cons, TS_eq]
  have : diag n l.length '' ((s : ℝ) • P.val) = (s : ℝ) • (diag n l.length '' P.val) := by
    rw [← image_smul, ← image_smul, image_image, image_image]
    exact image_congr fun x _ => map_smul _ _ _
  rw [this]

/-- reindexing and scaling -/
lemma rtv_reindex (K : Set (Space n)) (l l' : List (Set (Space n))) (c : ℝ) (hc : 0 < c)
    (e : Fin l'.length ≃ Fin l.length) (he : ∀ i, l'.get i = c • l.get (e i)) :
    relativeTranslationVolume ((c • K) :: l') =
      c ^ (n * l.length) * relativeTranslationVolume (K :: l) := by
  have h : (MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl (Space n))) ⁻¹'
      (TS (c • K) l') = c • TS K l := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne']
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨c⁻¹ • x, (mem_smul_set_iff_inv_smul_mem₀ hc.ne' _ _).mp hx, fun i => ?_⟩
      have h1 : x - z (e (e.symm i)) ∈ l'.get (e.symm i) := h (e.symm i)
      rw [he, e.apply_symm_apply, mem_smul_set_iff_inv_smul_mem₀ hc.ne', smul_sub] at h1
      exact h1
    · rintro ⟨x, hx, h⟩
      refine ⟨c • x, smul_mem_smul_set hx, fun i => ?_⟩
      change c • x - z (e i) ∈ l'.get i
      rw [he, mem_smul_set_iff_inv_smul_mem₀ hc.ne', smul_sub, inv_smul_smul₀ hc.ne']
      exact h (e i)
  have hv := (volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl (Space n))
    (MeasurePreserving.id _)).measure_preimage_equiv (TS (c • K) l')
  rw [rtv_cons, rtv_cons, ← hv, h, Measure.addHaar_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity)]
  congr 2
  simp [Module.finrank_pi_fintype, mul_comm]

lemma perm_equiv {α : Type*} {l l' : List α} (h : l.Perm l') :
    ∃ e : Fin l'.length ≃ Fin l.length, ∀ i, l'.get i = l.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => rfl⟩
  | @cons a l l' _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨((finSuccEquiv l'.length).trans (Equiv.optionCongr e)).trans
      (finSuccEquiv l.length).symm, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · have : (((finSuccEquiv l'.length).trans (Equiv.optionCongr e)).trans
        (finSuccEquiv l.length).symm) j.succ = (e j).succ := by simp
      rw [this]
      exact he j
  | swap a b l =>
    refine ⟨Equiv.swap (0 : Fin (l.length + 2)) 1, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Equiv.swap_apply_left]; rfl
    · refine Fin.cases ?_ (fun j => ?_) j
      · have : Equiv.swap (0 : Fin (l.length + 2)) 1 (Fin.succ 0) = 0 :=
          Equiv.swap_apply_right _ _
        rw [this]; rfl
      · have : Equiv.swap (0 : Fin (l.length + 2)) 1 j.succ.succ = j.succ.succ :=
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            (fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h))
        rw [this]; rfl
  | trans _ _ ih1 ih2 =>
    obtain ⟨e1, h1⟩ := ih1
    obtain ⟨e2, h2⟩ := ih2
    exact ⟨e2.trans e1, fun i => (h2 i).trans (h1 _)⟩

lemma rtv_perm_tail (K : Set (Space n)) {l l' : List (Set (Space n))} (h : l.Perm l') :
    relativeTranslationVolume (K :: l) = relativeTranslationVolume (K :: l') := by
  obtain ⟨e, he⟩ := perm_equiv h
  have := rtv_reindex K l l' 1 one_pos e (fun i => by rw [one_smul]; exact he i)
  rw [one_smul, one_pow, one_mul] at this
  exact this.symm

/-- change of base point -/
def flip (n m : ℕ) : (Fin (m+1) → Space n) →ₗ[ℝ] (Fin (m+1) → Space n) where
  toFun z := Fin.cons (-z 0) (fun j => z j.succ - z 0)
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, Pi.add_apply]; abel
    · simp only [Fin.cons_succ, Pi.add_apply]; abel
  map_smul' c x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, Pi.smul_apply, RingHom.id_apply, smul_neg]
    · simp only [Fin.cons_succ, Pi.smul_apply, RingHom.id_apply, smul_sub]

lemma flip_flip (n m : ℕ) : (flip n m).comp (flip n m) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change -(-z 0) = z 0; exact neg_neg _
  · change (z j.succ - z 0) - (-z 0) = z j.succ; abel

lemma rtv_swap (A B : Set (Space n)) (l : List (Set (Space n))) :
    relativeTranslationVolume (A :: B :: l) = relativeTranslationVolume (B :: A :: l) := by
  have hd : LinearMap.det (flip n l.length) * LinearMap.det (flip n l.length) = 1 := by
    rw [← LinearMap.det_comp, flip_flip, LinearMap.det_id]
  have hd0 : LinearMap.det (flip n l.length) ≠ 0 := fun h => by rw [h] at hd; simp at hd
  have habs : |(LinearMap.det (flip n l.length))⁻¹| = 1 := by
    rw [abs_inv]
    have : |LinearMap.det (flip n l.length)| = 1 := by
      rcases mul_self_eq_one_iff.mp hd with h | h <;> rw [h] <;> simp
    rw [this, inv_one]
  have h : (flip n l.length) ⁻¹' (TS B (A :: l)) = TS A (B :: l) := by
    ext z
    constructor
    · rintro ⟨y, hy, h⟩
      have h0 : y - (-z 0) ∈ A := h 0
      refine ⟨y - (-z 0), h0, fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · change y - (-z 0) - z 0 ∈ B
        rwa [show y - (-z 0) - z 0 = y by abel]
      · have hj : y - (z j.succ - z 0) ∈ l.get j := h j.succ
        change y - (-z 0) - z j.succ ∈ l.get j
        rwa [show y - (-z 0) - z j.succ = y - (z j.succ - z 0) by abel]
    · rintro ⟨x, hx, h⟩
      have h0 : x - z 0 ∈ B := h 0
      refine ⟨x - z 0, h0, fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · change x - z 0 - (-z 0) ∈ A
        rwa [show x - z 0 - (-z 0) = x by abel]
      · have hj : x - z j.succ ∈ l.get j := h j.succ
        change x - z 0 - (z j.succ - z 0) ∈ l.get j
        rwa [show x - z 0 - (z j.succ - z 0) = x - z j.succ by abel]
  have hv := Measure.addHaar_preimage_linearMap (volume : Measure (Fin (l.length+1) → Space n))
    hd0 (TS B (A :: l))
  rw [habs, ENNReal.ofReal_one, one_mul] at hv
  rw [rtv_cons, rtv_cons, ← h]
  exact congrArg ENNReal.toReal hv

/-- invariance under permutation -/
def PI (φ : List (Set (Space n)) → ℝ) : Prop := ∀ l l', l.Perm l' → φ l = φ l'

lemma rtv_PI : PI (relativeTranslationVolume (n := n)) := by
  intro l l' h
  induction h with
  | nil => rfl
  | cons a h _ => exact rtv_perm_tail a h
  | swap a b l => exact rtv_swap b a l
  | trans _ _ h1 h2 => exact h1.trans h2

/-- the scalar product as an iterated sum -/
noncomputable def S : List (Factor n) → (List (Set (Space n)) → ℝ) → ℝ
  | [], φ => φ []
  | p :: L, φ => ∑ s : Fin (n+1), projectionWeight n p.1 (s.val+1) *
      S L (fun l => φ ((((s.val+1 : ℕ) : ℝ) • p.2) :: l))

lemma sum_S (L : List (Factor n)) : ∀ φ : List (Set (Space n)) → ℝ,
    ∑ t : Fin L.length → Fin (n+1),
      (∏ i : Fin L.length, projectionWeight n (L.get i).1 ((t i).val+1)) *
        φ (List.ofFn fun i : Fin L.length => (((t i).val+1 : ℕ) : ℝ) • (L.get i).2) = S L φ := by
  induction L with
  | nil =>
    intro φ
    change ∑ t : Fin 0 → Fin (n+1), (∏ i : Fin 0, _) * φ [] = φ []
    simp
  | cons p L ih =>
    intro φ
    change ∑ t : Fin (L.length + 1) → Fin (n+1), _ = _
    rw [← (Fin.consEquiv (fun _ : Fin (L.length + 1) => Fin (n+1))).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc]
    congr 1
    · exact Fin.prod_univ_succ _
    · exact congrArg φ (List.ofFn_succ)

lemma sp_eq (L : List (Factor n)) : scalarProduct L = S L relativeTranslationVolume :=
  sum_S L _

lemma PI.cons {φ : List (Set (Space n)) → ℝ} (h : PI φ) (A : Set (Space n)) :
    PI fun l => φ (A :: l) := fun _ _ hl => h _ _ (hl.cons A)

lemma S_perm {L L' : List (Factor n)} (h : L.Perm L') : ∀ φ : List (Set (Space n)) → ℝ, PI φ →
    S L φ = S L' φ := by
  induction h with
  | nil => intro φ _; rfl
  | cons a h ih =>
    intro φ hφ
    exact Finset.sum_congr rfl fun s _ => by rw [ih _ (hφ.cons _)]
  | swap a b l =>
    intro φ hφ
    simp only [S, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    have : ∀ A B : Set (Space n), (fun l => φ (A :: B :: l)) = fun l => φ (B :: A :: l) :=
      fun A B => funext fun l => hφ _ _ (List.Perm.swap _ _ _)
    rw [this]; ring
  | trans _ _ h1 h2 => intro φ hφ; exact (h1 φ hφ).trans (h2 φ hφ)

/-- finite linear combinations of evaluations at compact convex lists of fixed length -/
def IsRep (H : (List (Set (Space n)) → ℝ) → ℝ) (m : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (ls : J → List (Set (Space n))),
    (∀ j, CC (ls j) ∧ (ls j).length = m) ∧ ∀ φ, H φ = ∑ j, c j * φ (ls j)

lemma rep_S (L : List (Factor n)) (hL : ∀ p ∈ L, Kc p.2) : IsRep (S L) L.length := by
  induction L with
  | nil =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => [], fun _ => ⟨?_, rfl⟩, fun φ => ?_⟩
    · intro K hK; simp at hK
    · simp [S]
  | cons p L ih =>
    obtain ⟨J, _, c, ls, h1, h2⟩ := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    refine ⟨Fin (n+1) × J, inferInstance, fun q => projectionWeight n p.1 (q.1.val+1) * c q.2,
      fun q => (((q.1.val+1 : ℕ) : ℝ) • p.2) :: ls q.2, fun q => ⟨?_, ?_⟩, fun φ => ?_⟩
    · exact CC.cons ((hL p List.mem_cons_self).smul _) (h1 q.2).1
    · rw [List.length_cons, (h1 q.2).2, List.length_cons]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

lemma rep_sum {α : Type*} (x : List α) (c : α → ℝ) (H : α → (List (Set (Space n)) → ℝ) → ℝ)
    (m : ℕ) (h : ∀ a, IsRep (H a) m) : IsRep (fun φ => (x.map fun a => c a * H a φ).sum) m := by
  induction x with
  | nil => exact ⟨Empty, inferInstance, fun _ => 0, fun _ => [], fun j => j.elim, fun φ => by simp⟩
  | cons a x ih =>
    obtain ⟨J, _, d, ls, h1, h2⟩ := h a
    obtain ⟨J', _, d', ls', h1', h2'⟩ := ih
    refine ⟨J ⊕ J', inferInstance, Sum.elim (fun j => c a * d j) d', Sum.elim ls ls',
      fun j => ?_, fun φ => ?_⟩
    · rcases j with j | j
      · exact h1 j
      · exact h1' j
    · rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [List.map_cons, List.sum_cons, h2, Finset.mul_sum, ← h2']
      simp only [mul_assoc]

lemma rep_poly {H : (List (Set (Space n)) → ℝ) → ℝ} {m : ℕ} (hH : IsRep H m)
    (φ : ℕ → List (Set (Space n)) → ℝ) (h : ∀ l, CC l → (fun s => φ s l) ∈ PolyN n) :
    (fun s => H (φ s)) ∈ PolyN n := by
  obtain ⟨J, _, c, ls, h1, h2⟩ := hH
  have : (fun s => H (φ s)) = ∑ j, c j • fun s => φ s (ls j) := by
    funext s
    rw [h2, Finset.sum_apply]; rfl
  rw [this]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h _ (h1 j).1)

/-- permutation invariant and polynomial in dilations -/
def Good (φ : List (Set (Space n)) → ℝ) : Prop :=
  PI φ ∧ ∀ (P : Polytope n) (l : List (Set (Space n))), CC l →
    (fun s : ℕ => φ (((s : ℝ) • P.val) :: l)) ∈ PolyN n

lemma Good.cons {φ : List (Set (Space n)) → ℝ} (h : Good φ) (Q : Polytope n) :
    Good fun l => φ (Q.val :: l) := by
  refine ⟨h.1.cons _, fun P l hl => ?_⟩
  have := h.2 P (Q.val :: l) (hl.cons (poly_Kc Q))
  convert this using 1
  funext s
  exact h.1 _ _ (List.Perm.swap _ _ _)

lemma hom (L : List (Factor n)) (hL : ∀ p ∈ L, ∃ P : Polytope n, P.val = p.2) :
    ∀ φ : List (Set (Space n)) → ℝ, Good φ →
      S L (fun l => φ (l.map fun A => (2 : ℝ) • A)) = 2 ^ (L.map Prod.fst).sum * S L φ := by
  induction L with
  | nil => intro φ _; simp [S]
  | cons p L ih =>
    intro φ hφ
    have hL' : ∀ q ∈ L, ∃ P : Polytope n, P.val = q.2 := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨P, hP⟩ := hL p List.mem_cons_self
    have hrep : IsRep (S L) L.length := rep_S L fun q hq => by
      obtain ⟨Q, hQ⟩ := hL' q hq
      rw [← hQ]; exact poly_Kc Q
    have hp : (fun t : ℕ => S L (fun l => φ (((t : ℝ) • P.val) :: l))) ∈ PolyN n :=
      rep_poly hrep (fun t l => φ (((t : ℝ) • P.val) :: l)) fun l hl => hφ.2 P l hl
    have h1 := pw_scale n p.1 2 hp
    simp only [S, List.map_cons, List.sum_cons]
    rw [← hP]
    have h2 : ∀ s : Fin (n+1), S L (fun l => φ (((2 : ℝ) • ((s.val+1 : ℕ) : ℝ) • P.val) ::
        l.map fun A => (2 : ℝ) • A)) = 2 ^ (L.map Prod.fst).sum *
        S L (fun l => φ ((((2 * (s.val+1) : ℕ) : ℝ) • P.val) :: l)) := fun s => by
      obtain ⟨Q, hQ⟩ := poly_smul ((2 * (s.val+1) : ℕ) : ℝ) P
      have e : (2 : ℝ) • ((s.val+1 : ℕ) : ℝ) • P.val = Q.val := by
        rw [hQ, smul_smul]; push_cast; rfl
      rw [e, ← hQ]
      exact ih hL' _ (hφ.cons Q)
    simp_rw [h2]
    have h3 : ∀ s : Fin (n+1), projectionWeight n p.1 (s.val+1) * (2 ^ (L.map Prod.fst).sum *
        S L (fun l => φ ((((2 * (s.val+1) : ℕ) : ℝ) • P.val) :: l))) =
        2 ^ (L.map Prod.fst).sum * (projectionWeight n p.1 (s.val+1) *
        S L (fun l => φ ((((2 * (s.val+1) : ℕ) : ℝ) • P.val) :: l))) := fun s => by ring
    simp_rw [h3]
    rw [← Finset.mul_sum, h1, pow_add]
    push_cast; ring

lemma rtv_double (l : List (Set (Space n))) (hl : l ≠ []) :
    relativeTranslationVolume (l.map fun A => (2 : ℝ) • A) =
      2 ^ (n * (l.length - 1)) * relativeTranslationVolume l := by
  obtain ⟨K, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [List.map_cons]
  exact rtv_reindex K l _ 2 two_pos (finCongr (List.length_map _)) fun i => by simp

lemma sp_zero (L : List (Factor n)) (hL : ∀ p ∈ L, ∃ P : Polytope n, P.val = p.2) (hne : L ≠ [])
    (hd : (L.map Prod.fst).sum ≠ n * (L.length - 1)) : scalarProduct L = 0 := by
  have h1 := hom L hL _ ⟨rtv_PI, fun P l hl => rtv_poly P hl⟩
  obtain ⟨J, _, c, ls, h2, h3⟩ := rep_S L fun q hq => by
    obtain ⟨Q, hQ⟩ := hL q hq
    rw [← hQ]; exact poly_Kc Q
  have h4 : S L (fun l => relativeTranslationVolume (l.map fun A => (2 : ℝ) • A)) =
      2 ^ (n * (L.length - 1)) * S L relativeTranslationVolume := by
    rw [h3, h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hl : ls j ≠ [] := fun h => by
      have := (h2 j).2
      rw [h] at this
      exact hne (List.length_eq_zero_iff.mp this.symm)
    rw [rtv_double _ hl, (h2 j).2]; ring
  rw [h4] at h1
  rw [sp_eq]
  by_contra h0
  have h5 := mul_right_cancel₀ h0 h1
  exact hd (Nat.pow_right_injective le_rfl (by exact_mod_cast h5)).symm

end Lists

section Products

variable {n : ℕ}

/-- intersection with a translate -/
def KK (A B : Set (Space n)) (z : Space n) : Set (Space n) := A ∩ {x | x - z ∈ B}

lemma KK_Kc {A B : Set (Space n)} (hA : Kc A) (hB : Kc B) (z : Space n) : Kc (KK A B z) := by
  refine ⟨hA.1.inter_right (hB.1.isClosed.preimage (by fun_prop : Continuous fun x : Space n => x - z)),
    hA.2.inter ?_⟩
  intro x hx y hy a b ha hb hab
  have := hB.2 hx hy ha hb hab
  have e : a • (x - z) + b • (y - z) = a • x + b • y - z := by
    have : z = (a + b) • z := by rw [hab, one_smul]
    conv_rhs => rw [this]
    module
  rw [e] at this
  exact this

/-- Fubini for one factor -/
lemma merge {A B : Set (Space n)} (hA : Kc A) (hB : Kc B) {l : List (Set (Space n))} (hl : CC l) :
    Integrable (fun z : Space n => relativeTranslationVolume (KK A B z :: l)) ∧
    relativeTranslationVolume (A :: B :: l) =
      ∫ z : Space n, relativeTranslationVolume (KK A B z :: l) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l.length + 1) => Space n) 0 with he
  set T : Set (Space n × (Fin l.length → Space n)) :=
    {p | ∃ x ∈ A, x - p.1 ∈ B ∧ ∀ i, x - p.2 i ∈ l.get i} with hT
  have hTc : IsCompact T := by
    have h1 : T = (fun p : Space n × Space n × (Fin l.length → Space n) =>
        (p.1 - p.2.1, fun i => p.1 - p.2.2 i)) '' (A ×ˢ B ×ˢ (univ.pi fun i => l.get i)) := by
      ext p
      constructor
      · rintro ⟨x, hx, h1, h2⟩
        exact ⟨(x, x - p.1, fun i => x - p.2 i), ⟨hx, h1, fun i _ => h2 i⟩, by
          ext <;> simp⟩
      · rintro ⟨⟨x, c, q⟩, ⟨hx, hc, hq⟩, rfl⟩
        exact ⟨x, hx, by simpa using hc, fun i => by simpa using hq i (mem_univ i)⟩
    rw [h1]
    exact (hA.1.prod (hB.1.prod (isCompact_univ_pi fun i => (hl _ (List.get_mem l i)).1))).image
      (by fun_prop)
  have hTm : MeasurableSet T := hTc.measurableSet
  have hsl : ∀ z, Prod.mk z ⁻¹' T = TS (KK A B z) l := by
    intro z; ext y
    constructor
    · rintro ⟨x, hx, h1, h2⟩
      exact ⟨x, ⟨hx, h1⟩, h2⟩
    · rintro ⟨x, ⟨hx, h1⟩, h2⟩
      exact ⟨x, hx, h1, h2⟩
  have hvol : volume T = ∫⁻ z, volume (TS (KK A B z) l) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hTm]
    simp_rw [hsl]
  have hmeas : Measurable fun z => volume (TS (KK A B z) l) := by
    have := measurable_measure_prodMk_left (ν := (volume : Measure (Fin l.length → Space n))) hTm
    simp_rw [hsl] at this; exact this
  have hfin : ∫⁻ z, volume (TS (KK A B z) l) ≠ ⊤ := by
    rw [← hvol]; exact hTc.measure_lt_top.ne
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hfin, ?_⟩
  simp only [rtv_cons]
  rw [integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfin), ← hvol]
  have : TS A (B :: l) = e ⁻¹' T := by
    ext z
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, h 0, fun i => h i.succ⟩
    · rintro ⟨x, hx, h1, h2⟩
      exact ⟨x, hx, fun i => Fin.cases h1 h2 i⟩
  rw [this]
  exact congrArg ENNReal.toReal ((volume_preserving_piFinSuccAbove
    (fun _ : Fin (l.length + 1) => Space n) 0).measure_preimage_equiv _)

lemma CC_append_ls {l l' : List (Set (Space n))} (h : CC l) (h' : CC l') : CC (l ++ l') :=
  h.append h'

/-- a functional that kills every single factor kills every product -/
lemma kill_products {H : (List (Set (Space n)) → ℝ) → ℝ} {m : ℕ} (hH : IsRep H m)
    (h0 : ∀ K, Kc K → H (fun l => relativeTranslationVolume (K :: l)) = 0) :
    ∀ Bs : List (Set (Space n)), CC Bs → ∀ K, Kc K →
      H (fun l => relativeTranslationVolume (K :: (Bs ++ l))) = 0 := by
  intro Bs
  induction Bs with
  | nil => intro _ K hK; exact h0 K hK
  | cons B Bs ih =>
    intro hBs K hK
    have hB : Kc B := hBs B List.mem_cons_self
    have hBs' : CC Bs := fun A hA => hBs A (List.mem_cons_of_mem _ hA)
    obtain ⟨J, _, c, ls, h1, h2⟩ := hH
    have hm := fun j => merge hK hB (hBs'.append (h1 j).1)
    have hz : ∀ z, ∑ j, c j * relativeTranslationVolume (KK K B z :: (Bs ++ ls j)) = 0 :=
      fun z => by rw [← h2 (fun l => relativeTranslationVolume (KK K B z :: (Bs ++ l)))]
                  exact ih hBs' _ (KK_Kc hK hB z)
    rw [h2]
    have h3 : ∀ j, c j * relativeTranslationVolume (K :: (B :: Bs ++ ls j)) =
        ∫ z, c j * relativeTranslationVolume (KK K B z :: (Bs ++ ls j)) := fun j => by
      rw [integral_const_mul, ← (hm j).2]; rfl
    simp_rw [h3]
    rw [← integral_finsetSum _ fun j _ => (hm j).1.const_mul _]
    simp_rw [hz]; simp

/-- approximation of a compact convex set by polytopes -/
lemma approx {K : Set (Space n)} (hK : Kc K) : ∃ Q : ℕ → Polytope n, ∀ l, CC l →
    Tendsto (fun m => relativeTranslationVolume ((Q m).val :: l)) atTop
      (𝓝 (relativeTranslationVolume (K :: l))) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKn
  · refine ⟨fun _ => ⟨∅, ∅, by simp⟩, fun l _ => tendsto_const_nhds⟩
  haveI : Nonempty K := hKn.to_subtype
  set u : ℕ → Space n := fun k => (TopologicalSpace.denseSeq K k : Space n) with hu
  have huK : ∀ k, u k ∈ K := fun k => (TopologicalSpace.denseSeq K k).2
  set P : ℕ → Set (Space n) := fun m =>
    convexHull ℝ (((Finset.range m).image u : Finset (Space n)) : Set (Space n)) with hP
  have hmono : Monotone P := fun a b hab => convexHull_mono (by
    exact_mod_cast Finset.image_subset_image (Finset.range_mono hab))
  have hPK : ∀ m, P m ⊆ K := fun m => convexHull_min (by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact huK k) hK.2
  have hdense : K ⊆ closure (⋃ m, P m) := by
    have h1 : K ⊆ closure (range u) := by
      intro x hx
      have := (TopologicalSpace.denseRange_denseSeq K) ⟨x, hx⟩
      have h2 := image_closure_subset_closure_image (continuous_subtype_val (p := (· ∈ K)))
        (mem_image_of_mem _ this)
      rwa [← range_comp] at h2
    refine h1.trans (closure_mono ?_)
    rintro _ ⟨k, rfl⟩
    refine mem_iUnion.mpr ⟨k + 1, subset_convexHull ℝ _ ?_⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.self_mem_range_succ k))
  refine ⟨fun m => ⟨P m, _, rfl⟩, fun l hl => ?_⟩
  have hTmono : Monotone fun m => TS (P m) l := fun a b hab z ⟨x, hx, h⟩ => ⟨x, hmono hab hx, h⟩
  have hTK : ∀ m, TS (P m) l ⊆ TS K l := fun m z ⟨x, hx, h⟩ => ⟨x, hPK m hx, h⟩
  have hUc : Convex ℝ (⋃ m, TS (P m) l) :=
    (hTmono.directed_le).convex_iUnion fun m => TS_convex (convex_convexHull ℝ _) hl
  have hcl : TS K l ⊆ closure (⋃ m, TS (P m) l) := by
    rintro z ⟨x, hx, h⟩
    have hc : Continuous fun y : Space n => (fun i : Fin l.length => y - (x - z i)) := by fun_prop
    have h2 := image_closure_subset_closure_image hc (mem_image_of_mem _ (hdense hx))
    have h3 : (fun i : Fin l.length => x - (x - z i)) = z := by funext i; abel
    simp only [h3] at h2
    refine closure_mono ?_ h2
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨m, hm⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨m, y, hm, fun i => ?_⟩
    change y - (y - (x - z i)) ∈ l.get i
    rw [sub_sub_cancel]; exact h i
  have hvol : volume (⋃ m, TS (P m) l) = volume (TS K l) := by
    apply le_antisymm (measure_mono (iUnion_subset hTK))
    refine (measure_mono hcl).trans ?_
    rw [closure_eq_self_union_frontier]
    refine (measure_union_le _ _).trans ?_
    rw [hUc.addHaar_frontier volume, add_zero]
  have ht := tendsto_measure_iUnion_atTop (μ := volume) hTmono
  rw [hvol] at ht
  exact (ENNReal.tendsto_toReal (TS_compact hK.1 hl).measure_lt_top.ne).comp ht

/-- cube of side `2 r` -/
def cube (n : ℕ) (r : ℝ) : Set (Space n) := Icc (fun _ => -r) (fun _ => r)

lemma cube_Kc (r : ℝ) : Kc (cube n r) := ⟨isCompact_Icc, convex_Icc _ _⟩

lemma cube_vol {r : ℝ} (hr : 0 ≤ r) : (volume (cube n r)).toReal = (2 * r) ^ n := by
  rw [cube, Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => by linarith)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; ring

lemma mem_cube {r : ℝ} {x : Space n} : x ∈ cube n r ↔ ∀ i, |x i| ≤ r := by
  simp only [cube, mem_Icc, Pi.le_def, abs_le]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma rtv_mono {A B : Set (Space n)} (h : A ⊆ B) (hB : Kc B) {l : List (Set (Space n))} (hl : CC l) :
    relativeTranslationVolume (A :: l) ≤ relativeTranslationVolume (B :: l) := by
  rw [rtv_cons, rtv_cons]
  exact ENNReal.toReal_mono (TS_compact hB.1 hl).measure_lt_top.ne
    (measure_mono fun z ⟨x, hx, hz⟩ => ⟨x, h hx, hz⟩)

lemma rtv_translate (B : Set (Space n)) (z : Space n) (l : List (Set (Space n))) :
    relativeTranslationVolume ({x | x - z ∈ B} :: l) = relativeTranslationVolume (B :: l) := by
  rw [rtv_cons, rtv_cons]
  have : TS {x | x - z ∈ B} l = (fun w => w + fun _ => -z) ⁻¹' TS B l := by
    ext w
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨x - z, hx, fun i => ?_⟩
      change x - z - (w i + -z) ∈ l.get i
      rw [show x - z - (w i + -z) = x - w i by abel]; exact h i
    · rintro ⟨x, hx, h⟩
      refine ⟨x + z, by simpa using hx, fun i => ?_⟩
      have h : x - (w i + -z) ∈ l.get i := h i
      rwa [show x - (w i + -z) = x + z - w i by abel] at h
  rw [this, measure_preimage_add_right]

/-- a huge cube acts as the unit up to its volume -/
lemma cube_limit {l : List (Set (Space n))} (hl : CC l) (hne : l ≠ []) :
    Tendsto (fun R : ℕ => relativeTranslationVolume (cube n R :: l) / (2 * (R : ℝ)) ^ n) atTop
      (𝓝 (relativeTranslationVolume l)) := by
  obtain ⟨B, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hB : Kc B := hl B List.mem_cons_self
  have hl' : CC l := fun A hA => hl A (List.mem_cons_of_mem _ hA)
  obtain ⟨r0, hr0⟩ := hB.1.isBounded.exists_norm_le
  obtain ⟨r, hr⟩ := exists_nat_ge r0
  have hBr : ∀ x ∈ B, ∀ i, |x i| ≤ r := fun x hx i =>
    ((norm_le_pi_norm x i).trans (hr0 x hx)).trans hr
  set v := relativeTranslationVolume (B :: l) with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hr1 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hci : ∀ (t c : ℝ), Integrable ((cube n t).indicator fun _ => c) := fun t c =>
    (integrable_indicator_iff (cube_Kc t).1.measurableSet).mpr
      (integrableOn_const (cube_Kc t).1.measure_lt_top.ne)
  have hcI : ∀ t : ℝ, 0 ≤ t → ∫ z, (cube n t).indicator (fun _ => v) z = (2 * t) ^ n * v :=
    fun t ht => by
      rw [integral_indicator_const _ (cube_Kc t).1.measurableSet, smul_eq_mul]
      congr 1
      exact cube_vol ht
  have hup : ∀ R : ℕ, relativeTranslationVolume (cube n R :: B :: l) ≤ (2 * ((R:ℝ) + r)) ^ n * v := by
    intro R
    obtain ⟨h1, h2⟩ := merge (cube_Kc (n := n) R) hB hl'
    rw [h2, ← hcI _ (by positivity)]
    refine integral_mono h1 (hci _ _) fun z => ?_
    change relativeTranslationVolume (KK (cube n R) B z :: l) ≤ _
    by_cases hz : z ∈ cube n (R + r)
    · rw [indicator_of_mem hz, hv, ← rtv_translate B z l]
      refine rtv_mono inter_subset_right ?_ hl'
      have h3 : {x | x - z ∈ B} = KK {x | x - z ∈ B} {x | x - z ∈ B} 0 := by
        ext x; simp [KK]
      refine ⟨?_, ?_⟩
      · have : {x | x - z ∈ B} = (fun x => x + z) '' B := by
          ext x
          exact ⟨fun h => ⟨x - z, h, sub_add_cancel _ _⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
        rw [this]; exact hB.1.image (by fun_prop)
      · have : {x | x - z ∈ B} = (fun x => x + z) '' B := by
          ext x
          exact ⟨fun h => ⟨x - z, h, sub_add_cancel _ _⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
        rw [this]
        have h5 := hB.2.translate z
        simpa [add_comm] using h5
    · rw [indicator_of_notMem hz]
      have : KK (cube n R) B z = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨hx, hxz⟩
        apply hz
        rw [mem_cube] at hx ⊢
        intro i
        have h4 := hBr _ hxz i
        have h5 := hx i
        rw [Pi.sub_apply] at h4
        rw [abs_le] at h4 h5 ⊢
        constructor <;> linarith
      rw [this, rtv_cons]
      have : TS (∅ : Set (Space n)) l = ∅ := by
        ext w; simp [TS]
      simp [this]
  have hlo : ∀ R : ℕ, r ≤ R → (2 * ((R:ℝ) - r)) ^ n * v ≤
      relativeTranslationVolume (cube n R :: B :: l) := by
    intro R hR
    have hR' : (r:ℝ) ≤ R := by exact_mod_cast hR
    obtain ⟨h1, h2⟩ := merge (cube_Kc (n := n) R) hB hl'
    rw [h2, ← hcI _ (by linarith)]
    refine integral_mono (hci _ _) h1 fun z => ?_
    change _ ≤ relativeTranslationVolume (KK (cube n R) B z :: l)
    by_cases hz : z ∈ cube n (R - r)
    · rw [indicator_of_mem hz, hv, ← rtv_translate B z l]
      refine rtv_mono ?_ (KK_Kc (cube_Kc _) hB z) hl'
      intro x hx
      refine ⟨?_, hx⟩
      rw [mem_cube] at hz ⊢
      intro i
      have h4 := hBr _ hx i
      have h5 := hz i
      rw [Pi.sub_apply] at h4
      rw [abs_le] at h4 h5 ⊢
      constructor <;> linarith
    · rw [indicator_of_notMem hz]; exact ENNReal.toReal_nonneg
  have hinv : Tendsto (fun R : ℕ => (r : ℝ) / R) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have t1 : Tendsto (fun R : ℕ => (1 - (r:ℝ) / R) ^ n * v) atTop (𝓝 v) := by
    have := ((tendsto_const_nhds (x := (1:ℝ))).sub hinv).pow n |>.mul_const v
    simpa using this
  have t2 : Tendsto (fun R : ℕ => (1 + (r:ℝ) / R) ^ n * v) atTop (𝓝 v) := by
    have := ((tendsto_const_nhds (x := (1:ℝ))).add hinv).pow n |>.mul_const v
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 t2 ?_ ?_
  · filter_upwards [eventually_ge_atTop (r + 1)] with R hR
    have hR0 : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (hlo R (by omega))
    rw [mul_right_comm, ← mul_pow]
    congr 2; field_simp
  · filter_upwards [eventually_ge_atTop (r + 1)] with R hR
    have hR0 : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    rw [div_le_iff₀ (by positivity)]
    refine (hup R).trans (le_of_eq ?_)
    rw [mul_right_comm, ← mul_pow]
    congr 2; field_simp

/-- a functional that kills every single factor kills the plain volume -/
lemma kill_unit {H : (List (Set (Space n)) → ℝ) → ℝ} {m : ℕ} (hH : IsRep H m) (hm : m ≠ 0)
    (h0 : ∀ K, Kc K → H (fun l => relativeTranslationVolume (K :: l)) = 0) :
    H relativeTranslationVolume = 0 := by
  obtain ⟨J, _, c, ls, h1, h2⟩ := hH
  have ht : Tendsto (fun R : ℕ => ∑ j, c j *
      (relativeTranslationVolume (cube n R :: ls j) / (2 * (R : ℝ)) ^ n)) atTop
      (𝓝 (∑ j, c j * relativeTranslationVolume (ls j))) :=
    tendsto_finset_sum _ fun j _ => (cube_limit (h1 j).1 fun h => hm (by
      rw [← (h1 j).2, h]; rfl)).const_mul _
  have hz : ∀ R : ℕ, ∑ j, c j *
      (relativeTranslationVolume (cube n R :: ls j) / (2 * (R : ℝ)) ^ n) = 0 := fun R => by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, ← h2 (fun l => relativeTranslationVolume (cube n R :: l)),
      h0 _ (cube_Kc _), zero_div]
  simp_rw [hz] at ht
  rw [h2]
  exact tendsto_nhds_unique ht tendsto_const_nhds

lemma list_sum_comm {α ι : Type*} [Fintype ι] (x : List α) (c : α → ℝ) (w : ι → ℝ)
    (g : α → ι → ℝ) : (x.map fun a => c a * ∑ s, w s * g a s).sum =
      ∑ s, w s * (x.map fun a => c a * g a s).sum := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [List.map_cons, List.sum_cons, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [List.map_cons, List.sum_cons]; ring

/-- killing all polytopes in the correct degree means killing all compact convex sets -/
lemma kill_single {α : Type*} (hn : 0 < n) (x : List α) (c : α → ℝ) (F : α → List (Factor n))
    (r : ℕ) (hr : r ≤ n) (hF : ∀ a, ∀ p ∈ F a, ∃ P : Polytope n, P.val = p.2)
    (hlen : ∀ a, (F a).length = r) (hsum : ∀ a, ((F a).map Prod.fst).sum = r * (n - 1))
    (h : ∀ Q : Polytope n, (x.map fun a => c a * scalarProduct (F a ++ [(r, Q.val)])).sum = 0) :
    ∀ K, Kc K →
      (x.map fun a => c a * S (F a) fun l => relativeTranslationVolume (K :: l)).sum = 0 := by
  have hrep : IsRep (fun φ => (x.map fun a => c a * S (F a) φ).sum) r :=
    rep_sum x c (fun a => S (F a)) r fun a => by
      rw [← hlen a]
      exact rep_S _ fun p hp => by
        obtain ⟨P, hP⟩ := hF a p hp
        rw [← hP]; exact poly_Kc P
  have hQ : ∀ Q : Polytope n,
      (x.map fun a => c a * S (F a) fun l => relativeTranslationVolume (Q.val :: l)).sum = 0 := by
    intro Q
    have hp := rep_poly hrep (fun (t : ℕ) l => relativeTranslationVolume (((t : ℝ) • Q.val) :: l))
      fun l hl => rtv_poly Q hl
    have h1 := pw_total n hp
    simp only [Nat.cast_one, one_smul] at h1
    rw [← h1]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [← list_sum_comm x c (fun s : Fin (n+1) => projectionWeight n d (s.val+1))
      (fun a s => S (F a) fun l => relativeTranslationVolume ((((s.val+1 : ℕ) : ℝ) • Q.val) :: l))]
    have h2 : ∀ a, ∑ s : Fin (n+1), projectionWeight n d (s.val+1) *
        S (F a) (fun l => relativeTranslationVolume ((((s.val+1 : ℕ) : ℝ) • Q.val) :: l)) =
        scalarProduct ((d, Q.val) :: F a) := fun a => (sp_eq ((d, Q.val) :: F a)).symm
    simp_rw [h2]
    by_cases hdr : d = r
    · subst hdr
      rw [← h Q]
      congr 1
      refine List.map_congr_left fun a _ => ?_
      rw [sp_eq, sp_eq, S_perm (List.perm_append_singleton _ _).symm _ rtv_PI]
    · have h3 : ∀ a, scalarProduct ((d, Q.val) :: F a) = 0 := fun a => by
        apply sp_zero
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨Q, rfl⟩
          · exact hF a p hp
        · exact List.cons_ne_nil _ _
        · rw [List.map_cons, List.sum_cons, hsum, List.length_cons, hlen, Nat.add_sub_cancel]
          intro he
          apply hdr
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel] at he
          nlinarith
      simp [h3]
  intro K hK
  obtain ⟨Q, hQK⟩ := approx hK
  obtain ⟨J, _, d, ls, h1, h2⟩ := hrep
  have ht : Tendsto (fun m => ∑ j, d j * relativeTranslationVolume ((Q m).val :: ls j)) atTop
      (𝓝 (∑ j, d j * relativeTranslationVolume (K :: ls j))) :=
    tendsto_finset_sum _ fun j _ => (hQK _ (h1 j).1).const_mul _
  have hz : ∀ m, ∑ j, d j * relativeTranslationVolume ((Q m).val :: ls j) = 0 := fun m => by
    rw [← h2 (fun l => relativeTranslationVolume ((Q m).val :: l))]; exact hQ (Q m)
  simp_rw [hz] at ht
  refine (h2 (fun l => relativeTranslationVolume (K :: l))).trans ?_
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- a killed combination stays killed after any further factors -/
lemma kill_pre {α : Type*} (x : List α) (c : α → ℝ) (F : α → List (Factor n)) (r : ℕ)
    (hr : r ≠ 0) (hF : ∀ a, ∀ p ∈ F a, ∃ P : Polytope n, P.val = p.2)
    (hlen : ∀ a, (F a).length = r)
    (h : ∀ K, Kc K →
      (x.map fun a => c a * S (F a) fun l => relativeTranslationVolume (K :: l)).sum = 0)
    (pre : List (Factor n)) (hpre : ∀ p ∈ pre, Kc p.2) :
    (x.map fun a => c a * scalarProduct (pre ++ F a)).sum = 0 := by
  have hrep : IsRep (fun φ => (x.map fun a => c a * S (F a) φ).sum) r :=
    rep_sum x c (fun a => S (F a)) r fun a => by
      rw [← hlen a]
      exact rep_S _ fun p hp => by
        obtain ⟨P, hP⟩ := hF a p hp
        rw [← hP]; exact poly_Kc P
  have hB := kill_products hrep h
  have hN : ∀ pre : List (Factor n), (∀ p ∈ pre, Kc p.2) → ∀ Bs, CC Bs → ∀ K, Kc K →
      (x.map fun a => c a * S (pre ++ F a) fun l =>
        relativeTranslationVolume (K :: (Bs ++ l))).sum = 0 := by
    intro pre
    induction pre with
    | nil => intro _ Bs hBs K hK; exact hB Bs hBs K hK
    | cons p pre ih =>
      intro hp Bs hBs K hK
      simp only [List.cons_append, S]
      rw [list_sum_comm x c (fun s : Fin (n+1) => projectionWeight n p.1 (s.val+1))
        (fun a s => S (pre ++ F a) fun l =>
          relativeTranslationVolume (K :: (Bs ++ (((s.val+1 : ℕ) : ℝ) • p.2) :: l)))]
      refine Finset.sum_eq_zero fun s _ => ?_
      have h1 := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        (Bs ++ [((s.val+1 : ℕ) : ℝ) • p.2])
        (hBs.append (CC.cons ((hp p List.mem_cons_self).smul _) (fun A hA => by simp at hA))) K hK
      simp only [List.append_assoc, List.singleton_append] at h1
      rw [h1, mul_zero]
  simp_rw [sp_eq]
  rcases pre with _ | ⟨p, pre⟩
  · exact kill_unit hrep hr h
  · simp only [List.cons_append, S]
    rw [list_sum_comm x c (fun s : Fin (n+1) => projectionWeight n p.1 (s.val+1))
      (fun a s => S (pre ++ F a) fun l =>
        relativeTranslationVolume ((((s.val+1 : ℕ) : ℝ) • p.2) :: l))]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h1 := hN pre (fun q hq => hpre q (List.mem_cons_of_mem _ hq)) []
      (fun A hA => by simp at hA) _ ((hpre p List.mem_cons_self).smul ((s.val+1 : ℕ) : ℝ))
    simp only [List.nil_append] at h1
    rw [h1, mul_zero]

end Products


/-! ### A factor of dilation degree `n` -/

section Top
open Polynomial

variable {n : ℕ}

lemma top_limit (Q : Set (Space n)) (hQ : Kc Q) {l : List (Set (Space n))} (hl : CC l)
    (hne : l ≠ []) :
    Tendsto (fun s : ℕ => relativeTranslationVolume (((s : ℝ) • Q) :: l) / (s : ℝ) ^ n) atTop
      (𝓝 ((volume Q).toReal * relativeTranslationVolume l)) := by
  obtain ⟨B, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hB : Kc B := hl B List.mem_cons_self
  have hl' : CC l := fun A hA => hl A (List.mem_cons_of_mem _ hA)
  set v := relativeTranslationVolume (B :: l) with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  obtain ⟨b, hb⟩ := hB.1.isBounded.exists_norm_le
  obtain ⟨q, hq⟩ := hQ.1.isBounded.exists_norm_le
  have hshift : ∀ z, Kc {x | x - z ∈ B} := fun z => by
    have : {x | x - z ∈ B} = (fun x => x + z) '' B := by
      ext x
      exact ⟨fun h => ⟨x - z, h, sub_add_cancel _ _⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    rw [this]
    refine ⟨hB.1.image (by fun_prop), ?_⟩
    have h5 := hB.2.translate z
    simpa [add_comm] using h5
  set g : ℕ → Space n → ℝ := fun s z =>
    relativeTranslationVolume (KK ((s : ℝ) • Q) B z :: l) with hg
  have hgint : ∀ s, Integrable (g s) := fun s => (merge (hQ.smul s) hB hl').1
  have hgv : ∀ s z, g s z ≤ v := fun s z => by
    rw [hv, ← rtv_translate B z l]
    exact rtv_mono inter_subset_right (hshift z) hl'
  have hg0 : ∀ s z, 0 ≤ g s z := fun s z => ENNReal.toReal_nonneg
  have hgE : ∀ (s : ℕ) z, KK ((s : ℝ) • Q) B z = ∅ → g s z = 0 := fun s z h => by
    have h2 : TS (∅ : Set (Space n)) l = ∅ := by ext w; simp [TS]
    simp only [hg]
    rw [h, rtv_cons, h2]; simp
  have hgF : ∀ (s : ℕ) z, {x | x - z ∈ B} ⊆ (s : ℝ) • Q → g s z = v := fun s z h => by
    have h2 : KK ((s : ℝ) • Q) B z = {x | x - z ∈ B} :=
      Subset.antisymm inter_subset_right fun x hx => ⟨h hx, hx⟩
    simp only [hg]
    rw [h2, rtv_translate]
  have hscale : ∀ s : ℕ, 1 ≤ s →
      relativeTranslationVolume (((s : ℝ) • Q) :: B :: l) / (s : ℝ) ^ n =
        ∫ y, g s ((s : ℝ) • y) := by
    intro s hs
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
    rw [Measure.integral_comp_smul volume (g s) (s : ℝ), Module.finrank_fin_fun, (merge (hQ.smul s) hB hl').2,
      abs_of_pos (by positivity), smul_eq_mul]
    simp only [hg]
    ring
  have hlim : Tendsto (fun s : ℕ => ∫ y, g s ((s : ℝ) • y)) atTop
      (𝓝 (∫ y, Q.indicator (fun _ => v) y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      ((Metric.closedBall (0 : Space n) (q + |b|)).indicator fun _ => v) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with s hs
      have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
      exact ((integrable_comp_smul_iff volume (g s) hs0).2 (hgint s)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with s hs
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (hg0 _ _)]
      by_cases hy : y ∈ Metric.closedBall (0 : Space n) (q + |b|)
      · rw [indicator_of_mem hy]; exact hgv _ _
      · rw [indicator_of_notMem hy]
        have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
        have hs0 : (0 : ℝ) < s := by linarith
        apply le_of_eq
        apply hgE
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨hxQ, hx⟩
        have hx' : x - (s : ℝ) • y ∈ B := hx
        rw [mem_smul_set_iff_inv_smul_mem₀ hs0.ne'] at hxQ
        apply hy
        rw [mem_closedBall_zero_iff]
        have e : y = (s : ℝ)⁻¹ • x - (s : ℝ)⁻¹ • (x - (s : ℝ) • y) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]; abel
        rw [e]
        refine (norm_sub_le _ _).trans (add_le_add (hq _ hxQ) ?_)
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_eq_div, div_le_iff₀ hs0]
        have h1 := (hb _ hx').trans (le_abs_self b)
        nlinarith [abs_nonneg b]
    · exact (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
    · have hfr : ∀ᵐ y ∂(volume : Measure (Space n)), y ∉ frontier Q :=
        measure_eq_zero_iff_ae_notMem.1 (hQ.2.addHaar_frontier volume)
      filter_upwards [hfr] with y hy
      have hbs : Tendsto (fun s : ℕ => (|b| + 1) / (s : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      by_cases hyQ : y ∈ Q
      · rw [indicator_of_mem hyQ]
        have hyi : y ∈ interior Q := by
          by_contra h; exact hy ⟨subset_closure hyQ, h⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hyi
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hbs.eventually (gt_mem_nhds hδ), eventually_ge_atTop 1] with s hs hs1
        have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
        symm
        apply hgF
        intro x hx
        have hx' : x - (s : ℝ) • y ∈ B := hx
        rw [mem_smul_set_iff_inv_smul_mem₀ hs0.ne']
        apply interior_subset
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have e : (s : ℝ)⁻¹ • x - y = (s : ℝ)⁻¹ • (x - (s : ℝ) • y) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
        rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_eq_div]
        refine lt_of_le_of_lt ?_ hs
        have := hb _ hx'
        have := le_abs_self b
        gcongr; linarith
      · rw [indicator_of_notMem hyQ]
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hQ.1.isClosed.isOpen_compl y hyQ
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hbs.eventually (gt_mem_nhds hδ), eventually_ge_atTop 1] with s hs hs1
        have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
        symm
        apply hgE
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨hxQ, hx⟩
        have hx' : x - (s : ℝ) • y ∈ B := hx
        rw [mem_smul_set_iff_inv_smul_mem₀ hs0.ne'] at hxQ
        refine hball ?_ hxQ
        rw [Metric.mem_ball, dist_eq_norm]
        have e : (s : ℝ)⁻¹ • x - y = (s : ℝ)⁻¹ • (x - (s : ℝ) • y) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
        rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_eq_div]
        refine lt_of_le_of_lt ?_ hs
        have := hb _ hx'
        have := le_abs_self b
        gcongr; linarith
  rw [integral_indicator_const _ hQ.1.measurableSet, smul_eq_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  exact (hscale s hs).symm

/-- Extraction of the degree-`n` part. -/
lemma top_coeff (P : Polytope n) {l : List (Set (Space n))} (hl : CC l) (hne : l ≠ []) :
    ∑ s : Fin (n+1), projectionWeight n n (s.val+1) *
      relativeTranslationVolume ((((s.val+1 : ℕ) : ℝ) • P.val) :: l) =
      (volume P.val).toReal * relativeTranslationVolume l := by
  obtain ⟨p, hp, hpe⟩ := rtv_poly P hl
  have h1 : ∑ s : Fin (n+1), projectionWeight n n (s.val+1) *
      relativeTranslationVolume ((((s.val+1 : ℕ) : ℝ) • P.val) :: l) = p.coeff n := by
    rw [← pw_coeff n n p hp]
    exact Finset.sum_congr rfl fun s _ => by rw [← hpe (s.val+1)]
  rw [h1]
  refine tendsto_nhds_unique ?_ (top_limit P.val (poly_Kc P) hl hne)
  set q : ℝ[X] := p - C (p.coeff n) * X ^ n with hq
  have hqd : q.degree < (X ^ n : ℝ[X]).degree := by
    rw [degree_X_pow, degree_lt_iff_coeff_zero]
    intro m hm
    rw [hq, coeff_sub, coeff_C_mul, coeff_X_pow]
    rcases hm.eq_or_lt with rfl | hm
    · simp
    · rw [if_neg hm.ne', coeff_eq_zero_of_natDegree_lt (hp.trans_lt hm)]; simp
  have h2 := (Polynomial.div_tendsto_atTop_zero_of_degree_lt q (X ^ n) hqd).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h3 := h2.const_add (p.coeff n)
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have h4 := hpe s
  simp only at h4
  simp only [Function.comp_apply]
  rw [h4, hq, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  field_simp
  ring

lemma top_factor (L : List (Factor n)) (hL : ∀ p ∈ L, Kc p.2) (hne : L ≠ []) (Q : Polytope n) :
    scalarProduct (L ++ [(n, Q.val)]) = (volume Q.val).toReal * scalarProduct L := by
  have hperm : (L ++ [(n, Q.val)]).Perm ((n, Q.val) :: L) := List.perm_append_singleton _ _
  rw [sp_eq, S_perm hperm _ rtv_PI, sp_eq]
  show ∑ s : Fin (n+1), projectionWeight n n (s.val+1) *
      S L (fun l => relativeTranslationVolume ((((s.val+1 : ℕ) : ℝ) • Q.val) :: l)) = _
  simp only [← sum_S, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hcc : CC (List.ofFn fun i : Fin L.length => (((t i).val+1 : ℕ) : ℝ) • (L.get i).2) := by
    intro A hA
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hA
    exact (hL _ (List.get_mem L i)).smul _
  have hn : (List.ofFn fun i : Fin L.length => (((t i).val+1 : ℕ) : ℝ) • (L.get i).2) ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_ofFn] at this
    exact hne (List.length_eq_zero_iff.1 this)
  have h := top_coeff Q hcc hn
  calc _ = (∏ i : Fin L.length, projectionWeight n (L.get i).1 ((t i).val+1)) *
        ∑ s : Fin (n+1), projectionWeight n n (s.val+1) *
          relativeTranslationVolume ((((s.val+1 : ℕ) : ℝ) • Q.val) ::
            List.ofFn fun i : Fin L.length => (((t i).val+1 : ℕ) : ℝ) • (L.get i).2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = _ := by rw [h]; ring

end Top

theorem final : OMA.R_arxiv_2504_16678_R1_H3_R1_H3_R1.H2 := by
  intro n hn P Q
  apply top_factor
  · intro p hp
    obtain ⟨R, -, rfl⟩ := List.mem_map.1 hp
    exact poly_Kc R
  · intro h
    have := congrArg List.length h
    simp [generatorFactors] at this
    omega

end OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H2

theorem result : OMA.R_arxiv_2504_16678_R1_H3_R1_H3_R1.H2 :=
  OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H2.final

end Child1

namespace Child2

/-!
# Minkowski balance and the pairing with a degree-one class

A coherent mixed subdivision of `P` and `Q` with cost zero at one vertex `y` of `Q`: its cells of
type `(n-1, 1)` lie over the facets of `P` joined to a segment from `y` to an extremal vertex.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H3
open MeasureTheory Set Filter Topology OMA.S_arxiv_2504_16678
open scoped Pointwise

section Lexi

variable {I : Type*} [Fintype I]

/-- negative in the lexicographic order given by a list of functionals -/
def Neg : List ((I → ℝ) →ₗ[ℝ] ℝ) → (I → ℝ) → Prop
  | [], _ => False
  | f :: fs, d => f d < 0 ∨ (f d = 0 ∧ Neg fs d)

lemma Neg.smul {fs : List ((I → ℝ) →ₗ[ℝ] ℝ)} {d : I → ℝ} (h : Neg fs d) {e : ℝ} (he : 0 < e) :
    Neg fs (e • d) := by
  induction fs with
  | nil => exact h
  | cons f fs ih =>
    rcases h with h | ⟨h, h'⟩
    · left; rw [map_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg he h
    · right; exact ⟨by rw [map_smul, h, smul_zero], ih h'⟩

lemma exists_min (fs : List ((I → ℝ) →ₗ[ℝ] ℝ)) : ∀ K : Set (I → ℝ), IsCompact K → K.Nonempty →
    ∃ l ∈ K, ∀ m ∈ K, ¬ Neg fs (m - l) := by
  induction fs with
  | nil => rintro K _ ⟨l, hl⟩; exact ⟨l, hl, fun m _ h => h⟩
  | cons f fs ih =>
    intro K hK hKn
    have hf : Continuous f := f.continuous_of_finiteDimensional
    obtain ⟨l0, hl0, hmin⟩ := hK.exists_isMinOn hKn hf.continuousOn
    obtain ⟨l, ⟨hl, hl1⟩, h⟩ := ih (K ∩ {m | f m = f l0})
      (hK.inter_right (isClosed_eq hf continuous_const)) ⟨l0, hl0, rfl⟩
    have hl1 : f l = f l0 := hl1
    refine ⟨l, hl, fun m hm hn => ?_⟩
    have h0 : f l0 ≤ f m := hmin hm
    rcases hn with hn | ⟨hn, hn'⟩
    · rw [map_sub] at hn; linarith
    · rw [map_sub] at hn
      exact h m ⟨hm, show f m = f l0 by linarith⟩ hn'

lemma zero_of_not_neg (fs : List ((I → ℝ) →ₗ[ℝ] ℝ)) (d : I → ℝ) (h1 : ¬ Neg fs d)
    (h2 : ¬ Neg fs (-d)) : ∀ f ∈ fs, f d = 0 := by
  induction fs with
  | nil => intro f hf; simp at hf
  | cons g fs ih =>
    have a1 : ¬ g d < 0 := fun h => h1 (Or.inl h)
    have a2 : ¬ g (-d) < 0 := fun h => h2 (Or.inl h)
    rw [map_neg] at a2
    have a3 : g d = 0 := by linarith
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact a3
    · exact ih (fun h => h1 (Or.inr ⟨a3, h⟩))
        (fun h => h2 (Or.inr ⟨by rw [map_neg, a3, neg_zero], h⟩)) f hf

end Lexi

section Cells

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} (κ : I → Fin k)
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  [FiniteDimensional ℝ Z] (μ : Measure Z) [μ.IsAddHaarMeasure] (w : I → Z)

/-- evaluation of a combination -/
noncomputable def B : (I → ℝ) →ₗ[ℝ] Z := Fintype.linearCombination ℝ w

lemma B_apply (l : I → ℝ) : B w l = ∑ j, l j • w j := Fintype.linearCombination_apply _ _ _

/-- colour sums -/
noncomputable def col : (I → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.pi fun i => ∑ j ∈ Finset.univ.filter (fun j => κ j = i), LinearMap.proj j

lemma col_apply (l : I → ℝ) (i : Fin k) :
    col κ l i = ∑ j ∈ Finset.univ.filter (fun j => κ j = i), l j := by
  simp [col]

/-- the order: first a given cost, then the coordinates -/
noncomputable def ord (c : I → ℝ) : List ((I → ℝ) →ₗ[ℝ] ℝ) :=
  Fintype.linearCombination ℝ c :: (Finset.univ : Finset I).toList.map (fun j => LinearMap.proj j)

lemma zero_of_ord {c d : I → ℝ} (h1 : ¬ Neg (ord c) d) (h2 : ¬ Neg (ord c) (-d)) : d = 0 := by
  have h := zero_of_not_neg _ d h1 h2
  funext j
  refine h (LinearMap.proj j) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, by simp, rfl⟩))

/-- lexicographically minimal representation -/
def Opt (c l : I → ℝ) : Prop :=
  ∀ m : I → ℝ, (∀ j, 0 ≤ m j) → col κ m = col κ l → B w m = B w l → ¬ Neg (ord c) (m - l)

/-- support exactly `τ` -/
def Sup (τ : Finset I) (l : I → ℝ) : Prop := (∀ j ∈ τ, 0 < l j) ∧ ∀ j, j ∉ τ → l j = 0

lemma Sup.nonneg {τ : Finset I} {l : I → ℝ} (h : Sup τ l) (j : I) : 0 ≤ l j := by
  by_cases hj : j ∈ τ
  · exact (h.1 j hj).le
  · exact (h.2 j hj).ge

omit [DecidableEq I] in
lemma small {τ : Finset I} {l d : I → ℝ} (h : ∀ j ∈ τ, 0 < l j) :
    ∃ e : ℝ, 0 < e ∧ ∀ j ∈ τ, 0 < l j + e * d j := by
  have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ j ∈ τ, 0 < l j + e * d j := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hc : Continuous fun e : ℝ => l j + e * d j := by fun_prop
    have : Tendsto (fun e : ℝ => l j + e * d j) (𝓝 0) (𝓝 (l j)) := by simpa using hc.tendsto 0
    exact nhdsWithin_le_nhds (this.eventually (lt_mem_nhds (h j hj)))
  obtain ⟨e, h1, h2⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨e, h2, h1⟩

lemma opt_unique {c l m : I → ℝ} (hl : ∀ j, 0 ≤ l j) (hm : ∀ j, 0 ≤ m j) (h1 : Opt κ w c l)
    (h2 : Opt κ w c m) (hc : col κ m = col κ l) (hB : B w m = B w l) : m = l := by
  have a1 := h1 m hm hc hB
  have a2 := h2 l hl hc.symm hB.symm
  rw [← neg_sub] at a2
  exact sub_eq_zero.mp (zero_of_ord a1 a2)

lemma opt_transfer {τ : Finset I} {c l m : I → ℝ} (hl : Sup τ l) (hm : Sup τ m)
    (h : Opt κ w c l) : Opt κ w c m := by
  intro m' hm' hc hB hn
  obtain ⟨e, he, h1⟩ := small (d := m' - m) hl.1
  refine h (l + e • (m' - m)) (fun j => ?_) ?_ ?_ ?_
  · by_cases hj : j ∈ τ
    · exact (h1 j hj).le
    · have a1 := hl.2 j hj
      have a2 := hm.2 j hj
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, a1, a2, sub_zero, zero_add]
      exact mul_nonneg he.le (hm' j)
  · rw [map_add, map_smul, map_sub, hc, sub_self, smul_zero, add_zero]
  · rw [map_add, map_smul, map_sub, hB, sub_self, smul_zero, add_zero]
  · rw [add_sub_cancel_left]; exact hn.smul he

/-- the support is a cell of the decomposition -/
def Cell (c : I → ℝ) (τ : Finset I) : Prop := ∀ l, Sup τ l → Opt κ w c l

/-- the points in the cell -/
def U (τ : Finset I) (t : Fin k → ℝ) : Set Z := B w '' {l | Sup τ l ∧ col κ l = t}

/-- the sum of the dilated bodies -/
def ZZ (t : Fin k → ℝ) : Set Z := B w '' {l | (∀ j, 0 ≤ l j) ∧ col κ l = t}

omit [MeasurableSpace Z] [BorelSpace Z] in
lemma exists_opt (c : I → ℝ) (t : Fin k → ℝ) {z : Z} (hz : z ∈ ZZ κ w t) :
    ∃ l, (∀ j, 0 ≤ l j) ∧ col κ l = t ∧ B w l = z ∧ Opt κ w c l := by
  obtain ⟨l0, ⟨h0, h1⟩, h2⟩ := hz
  set K : Set (I → ℝ) := {l | (∀ j, 0 ≤ l j) ∧ col κ l = t ∧ B w l = z} with hK
  have hKc : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : I → ℝ)) (b := fun j => t (κ j))) ?_ ?_
    · refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
      · have : {l : I → ℝ | ∀ j, 0 ≤ l j} = ⋂ j, {l | 0 ≤ l j} := by ext; simp
        have h : IsClosed {l : I → ℝ | ∀ j, 0 ≤ l j} := by
          rw [this]
          exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
        exact h
      · exact isClosed_eq (col κ).continuous_of_finiteDimensional continuous_const
      · exact isClosed_eq (B w).continuous_of_finiteDimensional continuous_const
    · rintro l ⟨a1, a2, _⟩
      refine ⟨a1, fun j => ?_⟩
      rw [← a2]
      change l j ≤ col κ l (κ j)
      rw [col_apply]
      exact Finset.single_le_sum (f := l) (fun i _ => a1 i) (by simp)
  obtain ⟨l, ⟨a1, a2, a3⟩, h⟩ := exists_min (ord c) K hKc ⟨l0, h0, h1, h2⟩
  exact ⟨l, a1, a2, a3, fun m m1 m2 m3 => h m ⟨m1, m2.trans a2, m3.trans a3⟩⟩

lemma sup_support {l : I → ℝ} (h : ∀ j, 0 ≤ l j) :
    Sup (Finset.univ.filter fun j => l j ≠ 0) l := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · exact lt_of_le_of_ne (h j) (Ne.symm (Finset.mem_filter.mp hj).2)
  · by_contra h0
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)

/-- directions in a cell of one colour -/
def X (τ : Finset I) (i : Fin k) : Submodule ℝ (I → ℝ) where
  carrier := {d | (∀ j, ¬ (j ∈ τ ∧ κ j = i) → d j = 0) ∧ ∑ j, d j = 0}
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  add_mem' := by
    rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
    exact ⟨fun j hj => by simp [a1 j hj, b1 j hj], by simp [Finset.sum_add_distrib, a2, b2]⟩
  smul_mem' := by
    rintro r a ⟨a1, a2⟩
    exact ⟨fun j hj => by simp [a1 j hj], by simp [← Finset.mul_sum, a2]⟩

/-- colour components of a direction -/
def dec (τ : Finset I) (d : I → ℝ) (h1 : ∀ j, j ∉ τ → d j = 0) (h2 : col κ d = 0) :
    ∀ i, X κ τ i := fun i => ⟨fun j => if κ j = i then d j else 0, by
  refine ⟨fun j hj => ?_, ?_⟩
  · change (if κ j = i then d j else 0) = 0
    split_ifs with h
    · exact h1 j fun hj' => hj ⟨hj', h⟩
    · rfl
  · rw [← Finset.sum_filter, ← col_apply, h2]; rfl⟩

/-- total direction -/
def tot (τ : Finset I) : (∀ i, X κ τ i) →ₗ[ℝ] (I → ℝ) :=
  ∑ i, (X κ τ i).subtype.comp (LinearMap.proj i)

lemma tot_apply (τ : Finset I) (d : ∀ i, X κ τ i) (j : I) :
    tot κ τ d j = (d (κ j)).1 j := by
  have : tot κ τ d j = ∑ i, (d i).1 j := by simp [tot]
  rw [this, Finset.sum_eq_single (κ j)]
  · intro i _ hi
    exact (d i).2.1 j fun h => hi h.2.symm
  · intro h; exact absurd (Finset.mem_univ _) h

lemma tot_dec (τ : Finset I) (d : I → ℝ) (h1 : ∀ j, j ∉ τ → d j = 0) (h2 : col κ d = 0) :
    tot κ τ (dec κ τ d h1 h2) = d := by
  funext j
  rw [tot_apply]
  change (if κ j = κ j then d j else 0) = d j
  rw [if_pos rfl]

lemma tot_supp (τ : Finset I) (d : ∀ i, X κ τ i) (j : I) (hj : j ∉ τ) : tot κ τ d j = 0 := by
  rw [tot_apply]; exact (d (κ j)).2.1 j fun h => hj h.1

lemma tot_col (τ : Finset I) (d : ∀ i, X κ τ i) : col κ (tot κ τ d) = 0 := by
  funext i
  rw [col_apply]
  have h := (d i).2.2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => κ j = i)] at h
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun j => ¬ κ j = i), add_zero] at h
  · rw [Pi.zero_apply, ← h]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [tot_apply, (Finset.mem_filter.mp hj).2]
  · intro j hj
    exact (d i).2.1 j fun h => (Finset.mem_filter.mp hj).2 h.2

/-- scaling by colours on directions -/
def scl (τ : Finset I) (t : Fin k → ℝ) : (∀ i, X κ τ i) →ₗ[ℝ] (∀ i, X κ τ i) :=
  LinearMap.pi fun i => t i • LinearMap.proj i

lemma det_scl (τ : Finset I) (t : Fin k → ℝ) :
    LinearMap.det (scl κ τ t) = ∏ i, t i ^ Module.finrank ℝ (X κ τ i) := by
  set b := Pi.basis fun i => Module.finBasis ℝ (X κ τ i) with hb
  have h1 : ∀ j, scl κ τ t (b j) = t j.1 • b j := by
    rintro ⟨i, a⟩
    funext i'
    change t i' • (b ⟨i, a⟩ i') = t i • (b ⟨i, a⟩ i')
    by_cases h : i' = i
    · rw [h]
    · have : b ⟨i, a⟩ i' = 0 := by rw [hb, Pi.basis_apply]; exact Pi.single_eq_of_ne h _
      rw [this, smul_zero, smul_zero]
  have h2 : LinearMap.toMatrix b b (scl κ τ t) = Matrix.diagonal fun j => t j.1 := by
    ext i j
    rw [LinearMap.toMatrix_apply, h1, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Matrix.diagonal_apply, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), smul_zero]
  rw [← LinearMap.det_toMatrix b, h2, Matrix.det_diagonal, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => by simp

lemma tot_scl (τ : Finset I) (t : Fin k → ℝ) (d : ∀ i, X κ τ i) (j : I) :
    tot κ τ (scl κ τ t d) j = t (κ j) * tot κ τ d j := by
  rw [tot_apply, tot_apply]; rfl

lemma U_scale {c : I → ℝ} {τ : Finset I} (hτ : Cell κ w c τ) {t : Fin k → ℝ} (ht : ∀ i, 0 < t i) :
    (μ (U κ w τ t)).toReal = (μ (U κ w τ 1)).toReal * ∏ i, t i ^ Module.finrank ℝ (X κ τ i) ∧
    (μ (U κ w τ 1) ≠ 0 → Module.finrank ℝ Z = ∑ i, Module.finrank ℝ (X κ τ i) ∧
      ∀ i, ∀ d ∈ X κ τ i, B w d = 0 → d = 0) := by
  have hsc : ∀ {s t : Fin k → ℝ}, (∀ i, 0 < s i) → ∀ {l : I → ℝ}, Sup τ l → col κ l = t →
      Sup τ (fun j => s (κ j) * l j) ∧ col κ (fun j => s (κ j) * l j) = s * t := by
    intro s t hs l hl hc
    refine ⟨⟨fun j hj => mul_pos (hs _) (hl.1 j hj), fun j hj => by
      change s (κ j) * l j = 0
      rw [hl.2 j hj, mul_zero]⟩, ?_⟩
    funext i
    rw [col_apply, Pi.mul_apply, ← hc, col_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  by_cases hne : ∃ l, Sup τ l ∧ col κ l = 1
  swap
  · have e1 : U κ w τ 1 = ∅ := by
      rw [U, image_eq_empty, eq_empty_iff_forall_notMem]; exact fun l hl => hne ⟨l, hl⟩
    have e2 : U κ w τ t = ∅ := by
      rw [U, image_eq_empty, eq_empty_iff_forall_notMem]
      rintro l ⟨h1, h2⟩
      have h3 := hsc (s := t⁻¹) (fun i => inv_pos.mpr (ht i)) h1 h2
      refine hne ⟨_, h3.1, h3.2.trans ?_⟩
      funext i; exact inv_mul_cancel₀ (ht i).ne'
    rw [e1, e2]; simp
  obtain ⟨l0, hl0, hc0⟩ := hne
  set B' : (∀ i, X κ τ i) →ₗ[ℝ] Z := (B w).comp (tot κ τ) with hB'
  have hker : ∀ D : I → ℝ, (∀ j, j ∉ τ → D j = 0) → col κ D = 0 → B w D = 0 → D = 0 := by
    intro D h1 h2 h3
    obtain ⟨e, he, h4⟩ := small (d := D) hl0.1
    have hs : Sup τ (l0 + e • D) := ⟨h4, fun j hj => by simp [hl0.2 j hj, h1 j hj]⟩
    have := opt_unique κ w hl0.nonneg hs.nonneg (hτ _ hl0) (hτ _ hs)
      (by rw [map_add, map_smul, h2, smul_zero, add_zero])
      (by rw [map_add, map_smul, h3, smul_zero, add_zero])
    have h5 : e • D = 0 := by simpa using this
    exact (smul_eq_zero.mp h5).resolve_left he.ne'
  have hinj : Function.Injective B' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    have h1 := hker (tot κ τ d) (tot_supp κ τ d) (tot_col κ τ d) hd
    funext i
    apply Subtype.ext
    funext j
    by_cases hj : κ j = i
    · subst hj; rw [← tot_apply, h1]; rfl
    · exact (d i).2.1 j fun h => hj h.2
  have hdiff : ∀ {s : Fin k → ℝ} {l m : I → ℝ}, Sup τ l → col κ l = s → Sup τ m → col κ m = s →
      ∃ d, tot κ τ d = m - l := by
    intro s l m h1 h2 h3 h4
    exact ⟨_, tot_dec κ τ (m - l) (fun j hj => by simp [h1.2 j hj, h3.2 j hj])
      (by rw [map_sub, h2, h4, sub_self])⟩
  have hsingle : ∀ i, ∀ d ∈ X κ τ i, B w d = 0 → d = 0 := by
    rintro i d ⟨h1, h2⟩ h3
    refine hker d (fun j hj => h1 j fun h => hj h.1) ?_ h3
    funext i'
    rw [col_apply, Pi.zero_apply]
    by_cases hi : i' = i
    · subst hi
      rw [← h2, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rfl
      · exact (h1 j fun h' => h h'.2).symm
    · refine Finset.sum_eq_zero fun j hj => h1 j fun h => hi ?_
      rw [← (Finset.mem_filter.mp hj).2, h.2]
  by_cases hsurj : Function.Surjective B'
  · set e := LinearEquiv.ofBijective B' ⟨hinj, hsurj⟩ with he
    refine ⟨?_, fun _ => ⟨?_, hsingle⟩⟩
    · set A : Z →ₗ[ℝ] Z := (e : _ →ₗ[ℝ] Z) ∘ₗ (scl κ τ t ∘ₗ (e.symm : Z →ₗ[ℝ] _)) with hA
      have hdet : LinearMap.det A = ∏ i, t i ^ Module.finrank ℝ (X κ τ i) := by
        rw [hA, LinearMap.det_conj, det_scl]
      set tl : (I → ℝ) → (I → ℝ) := fun l j => t (κ j) * l j with htl
      have hU : U κ w τ t = (fun z => (B w (tl l0) - A (B w l0)) + z) '' (A '' U κ w τ 1) := by
        have key : ∀ l, Sup τ l → col κ l = 1 →
            (B w (tl l0) - A (B w l0)) + A (B w l) = B w (tl l) := by
          intro l h1 h2
          obtain ⟨d, hd⟩ := hdiff hl0 hc0 h1 h2
          have h3 : B w l = B w l0 + e d := by
            change _ = _ + B w (tot κ τ d)
            rw [hd, map_sub]; abel
          have h4 : tl l = tl l0 + tot κ τ (scl κ τ t d) := by
            funext j
            rw [Pi.add_apply, tot_scl, hd]
            simp only [htl, Pi.sub_apply]; ring
          have h5 : A (e d) = B w (tot κ τ (scl κ τ t d)) := by
            change e (scl κ τ t (e.symm (e d))) = _
            rw [e.symm_apply_apply]; rfl
          rw [h3, h4, map_add, map_add, h5]; abel
        ext z
        constructor
        · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
          have h3 := hsc (s := t⁻¹) (fun i => inv_pos.mpr (ht i)) h1 h2
          have h4 : t⁻¹ * t = 1 := by funext i; exact inv_mul_cancel₀ (ht i).ne'
          refine ⟨_, ⟨_, ⟨_, ⟨h3.1, h3.2.trans h4⟩, rfl⟩, rfl⟩, ?_⟩
          refine (key _ h3.1 (h3.2.trans h4)).trans ?_
          congr 1
          funext j
          simp only [htl, Pi.inv_apply]
          rw [← mul_assoc, mul_inv_cancel₀ (ht _).ne', one_mul]
        · rintro ⟨_, ⟨_, ⟨l, ⟨h1, h2⟩, rfl⟩, rfl⟩, rfl⟩
          have h3 := hsc ht h1 h2
          exact ⟨_, ⟨h3.1, h3.2.trans (mul_one _)⟩, (key l h1 h2).symm⟩
      rw [hU, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, hdet,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_of_pos (Finset.prod_pos fun i _ => pow_pos (ht i) _), mul_comm]
    · rw [← e.finrank_eq, Module.finrank_pi_fintype]
  · have hz : ∀ s : Fin k → ℝ, μ (U κ w τ s) = 0 := by
      intro s
      by_cases hs : ∃ l, Sup τ l ∧ col κ l = s
      · obtain ⟨l, h1, h2⟩ := hs
        have hsub : U κ w τ s ⊆ (fun z => B w l + z) '' (LinearMap.range B' : Set Z) := by
          rintro _ ⟨m, ⟨h3, h4⟩, rfl⟩
          obtain ⟨d, hd⟩ := hdiff h1 h2 h3 h4
          refine ⟨B' d, ⟨d, rfl⟩, ?_⟩
          change B w l + B w (tot κ τ d) = _
          rw [hd, map_sub]; abel
        refine measure_mono_null hsub ?_
        rw [image_add_left, measure_preimage_add]
        exact Measure.addHaar_submodule μ _ fun h => hsurj (LinearMap.range_eq_top.mp h)
      · have : U κ w τ s = ∅ := by
          rw [U, image_eq_empty, eq_empty_iff_forall_notMem]; exact fun l hl => hs ⟨l, hl⟩
        rw [this, measure_empty]
    rw [hz, hz]
    exact ⟨by simp, fun h => absurd rfl h⟩

lemma U_convex (τ : Finset I) (t : Fin k → ℝ) : Convex ℝ (U κ w τ t) := by
  refine Convex.linear_image ?_ (B w)
  rintro x ⟨⟨x1, x2⟩, x3⟩ y ⟨⟨y1, y2⟩, y3⟩ a b ha hb hab
  refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
  · have := x1 j hj
    have := y1 j hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; simpa
    · have := mul_pos ha (x1 j hj)
      have := mul_nonneg hb (y1 j hj).le
      linarith
  · simp [x2 j hj, y2 j hj]
  · rw [map_add, map_smul, map_smul, x3, y3, ← add_smul, hab, one_smul]

open Classical in
/-- the volume is a sum of monomials with nonnegative coefficients -/
lemma vol_cells (c : I → ℝ) (t : Fin k → ℝ) (ht : ∀ i, 0 < t i) :
    (μ (ZZ κ w t)).toReal = ∑ τ ∈ Finset.univ.filter (fun τ => Cell κ w c τ),
      (μ (U κ w τ 1)).toReal * ∏ i, t i ^ Module.finrank ℝ (X κ τ i) := by
  have hU : ZZ κ w t = ⋃ τ ∈ Finset.univ.filter (fun τ => Cell κ w c τ), U κ w τ t := by
    ext z
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · intro hz
      obtain ⟨l, h1, h2, h3, h4⟩ := exists_opt κ w c t hz
      exact ⟨_, fun m hm => opt_transfer κ w (sup_support h1) hm h4, l, ⟨sup_support h1, h2⟩, h3⟩
    · rintro ⟨τ, _, l, ⟨h1, h2⟩, h3⟩
      exact ⟨l, ⟨h1.nonneg, h2⟩, h3⟩
  have hd : Set.Pairwise (↑(Finset.univ.filter (fun τ => Cell κ w c τ)) : Set (Finset I))
      (Function.onFun (AEDisjoint μ) fun τ => U κ w τ t) := by
    intro τ hτ σ hσ hne
    apply Disjoint.aedisjoint
    rw [Set.disjoint_left]
    rintro z ⟨l, ⟨h1, h2⟩, h3⟩ ⟨m, ⟨h4, h5⟩, h6⟩
    have hτ := (Finset.mem_filter.mp (Finset.mem_coe.mp hτ)).2
    have hσ := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2
    have := opt_unique κ w h1.nonneg h4.nonneg (hτ _ h1) (hσ _ h4) (h5.trans h2.symm)
      (h6.trans h3.symm)
    subst this
    apply hne
    ext j
    constructor
    · intro hj; by_contra hj'; exact (h1.1 j hj).ne' (h4.2 j hj')
    · intro hj; by_contra hj'; exact (h4.1 j hj).ne' (h1.2 j hj')
  have hfin : ∀ τ, μ (U κ w τ t) ≠ ⊤ := by
    intro τ
    have hb : Bornology.IsBounded {l : I → ℝ | Sup τ l ∧ col κ l = t} := by
      refine (isCompact_Icc (a := (0 : I → ℝ)) (b := fun j => t (κ j))).isBounded.subset ?_
      rintro l ⟨a1, a2⟩
      refine ⟨a1.nonneg, fun j => ?_⟩
      rw [← a2]
      change l j ≤ col κ l (κ j)
      rw [col_apply]
      exact Finset.single_le_sum (f := l) (fun i _ => a1.nonneg i) (by simp)
    have hK := hb.isCompact_closure.image (B w).continuous_of_finiteDimensional
    exact ((measure_mono (image_mono subset_closure)).trans_lt hK.measure_lt_top).ne
  rw [hU, measure_biUnion_finset₀ hd fun τ _ => (U_convex κ w τ t).nullMeasurableSet μ,
    ENNReal.toReal_sum fun τ _ => hfin τ]
  exact Finset.sum_congr rfl fun τ hτ => (U_scale κ μ w (Finset.mem_filter.mp hτ).2 ht).1

end Cells

section Bodies

variable {m n : ℕ}

section Poly
open Polynomial

lemma pw_eq (n d s : ℕ) : projectionWeight n d s =
    (Lagrange.basis (Finset.Icc 1 (n+1)) (fun j : ℕ => (j : ℝ)) s).coeff d := by
  unfold projectionWeight Lagrange.basis Lagrange.basisDivisor
  simp only [mul_comm]

/-- the weights extract a coefficient -/
lemma pw_coeff (n d : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ n) :
    ∑ s : Fin (n+1), projectionWeight n d (s.val+1) * q.eval (((s.val+1 : ℕ) : ℝ)) = q.coeff d := by
  have hdeg : q.degree < (Finset.Icc 1 (n+1)).card := by
    rw [Nat.card_Icc]
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast (by omega : q.natDegree < n + 1 + 1 - 1)
  have h := Lagrange.eq_interpolate (s := Finset.Icc 1 (n+1)) (v := fun j : ℕ => (j : ℝ))
    (fun a _ b _ hab => Nat.cast_injective hab) hdeg
  conv_rhs => rw [h, Lagrange.interpolate_apply, finset_sum_coeff]
  rw [Fin.sum_univ_eq_sum_range (fun s => projectionWeight n d (s+1) * q.eval (((s+1 : ℕ) : ℝ)))]
  rw [← Finset.sum_image (s := Finset.range (n+1)) (g := fun s => s + 1)
    (f := fun s => projectionWeight n d s * q.eval ((s : ℕ) : ℝ))
    (fun a _ b _ hab => by simpa using hab)]
  have : (Finset.range (n+1)).image (fun s => s + 1) = Finset.Icc 1 (n+1) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ha, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
  rw [this]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_C_mul, pw_eq, mul_comm]

end Poly

/-- the translation set -/
def TS (A : Set (Space n)) (l : List (Set (Space n))) : Set (Fin l.length → Space n) :=
  {z | ∃ x ∈ A, ∀ i, x - z i ∈ l.get i}

lemma rtv_cons (A : Set (Space n)) (l : List (Set (Space n))) :
    relativeTranslationVolume (A :: l) = (volume (TS A l)).toReal := rfl

/-- the scalar product as an iterated sum -/
noncomputable def S : List (Factor n) → (List (Set (Space n)) → ℝ) → ℝ
  | [], φ => φ []
  | p :: L, φ => ∑ s : Fin (n+1), projectionWeight n p.1 (s.val+1) *
      S L (fun l => φ ((((s.val+1 : ℕ) : ℝ) • p.2) :: l))

lemma sum_S (L : List (Factor n)) : ∀ φ : List (Set (Space n)) → ℝ,
    ∑ t : Fin L.length → Fin (n+1),
      (∏ i : Fin L.length, projectionWeight n (L.get i).1 ((t i).val+1)) *
        φ (List.ofFn fun i : Fin L.length => (((t i).val+1 : ℕ) : ℝ) • (L.get i).2) = S L φ := by
  induction L with
  | nil =>
    intro φ
    change ∑ t : Fin 0 → Fin (n+1), (∏ i : Fin 0, _) * φ [] = φ []
    simp
  | cons p L ih =>
    intro φ
    change ∑ t : Fin (L.length + 1) → Fin (n+1), _ = _
    rw [← (Fin.consEquiv (fun _ : Fin (L.length + 1) => Fin (n+1))).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc]
    congr 1
    · exact Fin.prod_univ_succ _
    · exact congrArg φ (List.ofFn_succ)

lemma sp_eq (L : List (Factor n)) : scalarProduct L = S L relativeTranslationVolume :=
  sum_S L _

section Hull
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
lemma mem_smul_hull {S : Finset Z} (hS : S.Nonempty) {c : ℝ} (hc : 0 ≤ c) (x : Z) :
    x ∈ c • convexHull ℝ (S : Set Z) ↔
      ∃ w : Z → ℝ, (∀ y ∈ S, 0 ≤ w y) ∧ ∑ y ∈ S, w y = c ∧ ∑ y ∈ S, w y • y = x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, h1, h2, h3⟩ := Finset.mem_convexHull'.mp hy
    refine ⟨fun y => c * w y, fun y hy => mul_nonneg hc (h1 y hy), ?_, ?_⟩
    · rw [← Finset.mul_sum, h2, mul_one]
    · simp_rw [mul_smul]
      rw [← Finset.smul_sum, h3]
  · rintro ⟨w, h1, h2, rfl⟩
    rcases hc.eq_or_lt with rfl | hc
    · have h0 : ∀ y ∈ S, w y = 0 := (Finset.sum_eq_zero_iff_of_nonneg h1).mp h2
      rw [Finset.sum_eq_zero fun y hy => by rw [h0 y hy, zero_smul]]
      obtain ⟨y, hy⟩ := hS
      exact ⟨y, subset_convexHull ℝ _ hy, zero_smul _ _⟩
    · refine ⟨∑ y ∈ S, (w y / c) • y, Finset.mem_convexHull'.mpr ⟨fun y => w y / c,
        fun y hy => div_nonneg (h1 y hy) hc.le, ?_, rfl⟩, ?_⟩
      · rw [← Finset.sum_div, h2, div_self hc.ne']
      · change c • _ = _
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ hc.ne']

end Hull


lemma pw_mono (n d e : ℕ) (he : e ≤ n) :
    ∑ s : Fin (n+1), projectionWeight n d (s.val+1) * (((s.val+1 : ℕ) : ℝ)) ^ e =
      if d = e then 1 else 0 := by
  have h := pw_coeff n d (Polynomial.X ^ e) (by rw [Polynomial.natDegree_X_pow]; exact he)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow] at h
  exact h

lemma S_ofFn : ∀ (m : ℕ) (f : Fin m → Factor n) (φ : List (Set (Space n)) → ℝ),
    S (List.ofFn f) φ = ∑ t : Fin m → Fin (n+1),
      (∏ i, projectionWeight n (f i).1 ((t i).val+1)) *
        φ (List.ofFn fun i => (((t i).val+1 : ℕ) : ℝ) • (f i).2) := by
  intro m
  induction m with
  | zero => intro f φ; simp [S]
  | succ m ih =>
    intro f φ
    rw [List.ofFn_succ, ← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin (n+1))).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc]
    congr 1
    · rw [Fin.prod_univ_succ]; rfl
    · refine congrArg φ ?_
      rw [List.ofFn_succ]; rfl

/-- differences with the first point -/
def Phi (m n : ℕ) : (Fin (m+1) → Space n) →ₗ[ℝ] (Fin m → Space n) :=
  LinearMap.pi fun i => LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => Space n) 0 -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => Space n) i.succ

lemma Phi_apply (y : Fin (m+1) → Space n) (i : Fin m) : Phi m n y i = y 0 - y i.succ := rfl

lemma rtv_ofFn (C : Fin (m+1) → Set (Space n)) :
    relativeTranslationVolume (List.ofFn C) = (volume (Phi m n '' univ.pi C)).toReal := by
  rw [List.ofFn_succ, rtv_cons]
  set g : Fin m → Set (Space n) := fun i => C i.succ with hg
  set e : Fin (List.ofFn g).length ≃ Fin m := finCongr List.length_ofFn with he
  have hget : ∀ i, (List.ofFn g).get i = g (e i) := fun i => List.get_ofFn g i
  have h : (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl (Space n))) ⁻¹'
      (Phi m n '' univ.pi C) = TS (C 0) (List.ofFn g) := by
    ext z
    constructor
    · rintro ⟨y, hy, h⟩
      refine ⟨y 0, hy 0 (mem_univ _), fun i => ?_⟩
      have h1 : y 0 - y (e i).succ = z (e.symm (e i)) := congrFun h (e i)
      rw [e.symm_apply_apply] at h1
      rw [hget, ← h1, sub_sub_cancel]
      exact hy _ (mem_univ _)
    · rintro ⟨x, hx, h⟩
      refine ⟨Fin.cons x fun i => x - z (e.symm i), ?_, ?_⟩
      · intro i _
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hx
        · have := h (e.symm j)
          rw [hget, e.apply_symm_apply] at this
          exact this
      · funext i
        change x - (x - z (e.symm i)) = z (e.symm i)
        exact sub_sub_cancel _ _
  rw [← h]
  exact congrArg ENNReal.toReal ((volume_preserving_arrowCongr' e (MeasurableEquiv.refl (Space n))
    (MeasurePreserving.id _)).measure_preimage_equiv _)

lemma Phi_single (y : Fin (m+1) → Space n) :
    Phi m n y = ∑ i, Phi m n (Pi.single i (y i)) := by
  rw [← map_sum, Finset.univ_sum_single]

/-- the functional of a conormal -/
def dl (u : Space n) : Space n →ₗ[ℝ] ℝ where
  toFun := dot u
  map_add' x y := by simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma ker_finrank {u : Space n} (hu : u ≠ 0) : Module.finrank ℝ (LinearMap.ker (dl u)) = n - 1 := by
  have hs : Function.Surjective (dl u) := by
    apply LinearMap.surjective
    intro h
    apply hu
    have h1 : dot u u = 0 := congrArg (fun f => f u) h
    simp only [dot] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (u i)).mp h1
    funext i
    exact mul_self_eq_zero.mp (h2 i (Finset.mem_univ _))
  have h := LinearMap.finrank_range_add_finrank_ker (dl u)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  omega

/-- the exposed face -/
def Fa (K : Set (Space n)) (u : Space n) (a : ℝ) : Set (Space n) := {x ∈ K | dot u x = a}

lemma face_span {K : Set (Space n)} {u : Space n} {a : ℝ} (hu : u ≠ 0)
    (h : Module.finrank ℝ (affineSpan ℝ (Fa K u a)).direction = n - 1) :
    vectorSpan ℝ (Fa K u a) = LinearMap.ker (dl u) := by
  rw [direction_affineSpan] at h
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have h1 : dl u x = a := hx.2
    have h2 : dl u y = a := hy.2
    simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, h1, h2, sub_self]
  · rw [h, ker_finrank hu]

/-- the facet cell has positive volume -/
lemma facet_vol {C : Fin (m+1) → Set (Space (m+1))} (hC : ∀ i, IsCompact (C i))
    (hCc : ∀ i, Convex ℝ (C i)) {u : Fin (m+1) → Space (m+1)} {a : Fin (m+1) → ℝ}
    (hu : LinearIndependent ℝ u) (hne : ∀ i, (Fa (C i) (u i) (a i)).Nonempty)
    (hr : ∀ i, Module.finrank ℝ (affineSpan ℝ (Fa (C i) (u i) (a i))).direction = m + 1 - 1) :
    volume (Phi m (m+1) '' univ.pi fun i => Fa (C i) (u i) (a i)) ≠ 0 := by
  classical
  set W := Phi m (m+1) '' univ.pi fun i => Fa (C i) (u i) (a i) with hW
  choose y0 hy0 using hne
  have hWc : Convex ℝ W := by
    refine Convex.linear_image (convex_pi fun i _ => ?_) _
    intro x hx y hy p q hp hq hpq
    refine ⟨hCc i hx.1 hy.1 hp hq hpq, ?_⟩
    have h1 : dl (u i) x = a i := hx.2
    have h2 : dl (u i) y = a i := hy.2
    change dl (u i) (p • x + q • y) = a i
    rw [map_add, map_smul, map_smul, h1, h2, ← add_smul, hpq, one_smul]
  have hWn : W.Nonempty := ⟨_, y0, fun i _ => hy0 i, rfl⟩
  have hsing : ∀ i, ∀ v ∈ LinearMap.ker (dl (u i)),
      Phi m (m+1) (Pi.single i v) ∈ vectorSpan ℝ W := by
    intro i v hv
    rw [← face_span (hu.ne_zero i) (hr i), vectorSpan_def] at hv
    have hle : Submodule.span ℝ (Fa (C i) (u i) (a i) -ᵥ Fa (C i) (u i) (a i)) ≤
        (vectorSpan ℝ W).comap ((Phi m (m+1)).comp
          (LinearMap.single ℝ (fun _ : Fin (m+1) => Space (m+1)) i)) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hup : ∀ x ∈ Fa (C i) (u i) (a i), Phi m (m+1) (Function.update y0 i x) ∈ W := by
        intro x hx
        refine ⟨_, fun j _ => ?_, rfl⟩
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact hx
        · rw [Function.update_of_ne hj]; exact hy0 j
      have h1 := vsub_mem_vectorSpan ℝ (hup x hx) (hup y hy)
      rw [vsub_eq_sub, ← map_sub] at h1
      have h2 : Function.update y0 i x - Function.update y0 i y = Pi.single i (x - y) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
      rw [h2] at h1
      exact h1
    exact hle hv
  have htop : vectorSpan ℝ W = ⊤ := by
    rw [eq_top_iff]
    intro z _
    set A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.of u with hA
    have hAu : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.mp hu
    set r : Fin (m+1) → ℝ := Fin.cons 0 fun i => dot (u i.succ) (z i) with hrr
    set x : Space (m+1) := A⁻¹.mulVec r with hx
    have hAx : A.mulVec x = r := by
      rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hAu),
        Matrix.one_mulVec]
    have hd : ∀ i, dot (u i) x = r i := fun i => congrFun hAx i
    set y : Fin (m+1) → Space (m+1) := Fin.cons x fun i => x - z i with hy
    have hz : z = Phi m (m+1) y := by
      funext i
      change z i = x - (x - z i)
      rw [sub_sub_cancel]
    rw [hz, Phi_single]
    refine Submodule.sum_mem _ fun i _ => hsing i _ ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hd 0
    · change dl (u j.succ) (x - z j) = 0
      rw [map_sub]
      have h1 : dl (u j.succ) x = dl (u j.succ) (z j) := hd j.succ
      rw [h1, sub_self]
  have hint : (interior W).Nonempty := by
    rw [hWc.interior_nonempty_iff_affineSpan_eq_top]
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).mpr hWn),
      direction_affineSpan, htop]
  exact ((isOpen_interior.measure_pos volume hint).trans_le (measure_mono interior_subset)).ne'

lemma hull_mem {T : Finset (Space n)} (hT : T.Nonempty) {c : ℝ} (hc : 0 < c) (x : Space n) :
    x ∈ c • convexHull ℝ (T : Set (Space n)) ↔
      ∃ g : T → ℝ, (∀ s, 0 ≤ g s) ∧ ∑ s, g s = c ∧ ∑ s, g s • (s : Space n) = x := by
  classical
  rw [mem_smul_hull hT hc.le]
  constructor
  · rintro ⟨w, h1, h2, h3⟩
    refine ⟨fun s => w s, fun s => h1 s s.2, ?_, ?_⟩
    · rw [← h2]; exact Finset.sum_coe_sort T w
    · rw [← h3]; exact Finset.sum_coe_sort T fun s => w s • s
  · rintro ⟨g, h1, h2, h3⟩
    refine ⟨fun y => if h : y ∈ T then g ⟨y, h⟩ else 0, fun y hy => ?_, ?_, ?_⟩
    · change 0 ≤ dite _ _ _
      rw [dif_pos hy]; exact h1 _
    · rw [← h2, ← Finset.sum_coe_sort T]
      exact Finset.sum_congr rfl fun s _ => by simp
    · rw [← h3, ← Finset.sum_coe_sort T fun y => (if h : y ∈ T then g ⟨y, h⟩ else 0) • y]
      exact Finset.sum_congr rfl fun s _ => by simp

variable (T : Fin (m+1) → Finset (Space n))

/-- all vertices of all bodies -/
abbrev Ix := Σ i : Fin (m+1), T i

/-- colour of a vertex -/
def ka (j : Ix T) : Fin (m+1) := j.1

/-- vector of a vertex -/
noncomputable def ww (j : Ix T) : Fin m → Space n := Phi m n (Pi.single j.1 (j.2 : Space n))

open Classical in
lemma col_ka (l : Ix T → ℝ) (i : Fin (m+1)) : col (ka T) l i = ∑ s : T i, l ⟨i, s⟩ := by
  rw [col_apply, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun s _ => if_pos rfl
  · intro i' _ h
    exact Finset.sum_eq_zero fun s _ => if_neg h
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
lemma B_ww (l : Ix T → ℝ) :
    B (ww T) l = Phi m n (fun i => ∑ s : T i, l ⟨i, s⟩ • (s : Space n)) := by
  rw [B_apply, Phi_single, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Pi.single i (∑ s : T i, l ⟨i, s⟩ • (s : Space n)) =
      ∑ s : T i, l ⟨i, s⟩ • (Pi.single i (s : Space n) : Fin (m+1) → Space n) := by
    rw [← LinearMap.single_apply (R := ℝ) (φ := fun _ : Fin (m+1) => Space n), map_sum]
    exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun s _ => (map_smul _ _ _).symm

open Classical in
lemma ZZ_eq (hT : ∀ i, (T i).Nonempty) {t : Fin (m+1) → ℝ} (ht : ∀ i, 0 < t i) :
    ZZ (ka T) (ww T) t =
      Phi m n '' univ.pi fun i => t i • convexHull ℝ (T i : Set (Space n)) := by
  ext z
  constructor
  · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
    refine ⟨_, fun i _ => ?_, (B_ww T l).symm⟩
    exact (hull_mem (hT i) (ht i) _).mpr ⟨fun s => l ⟨i, s⟩, fun s => h1 _, by
      rw [← col_ka, h2], rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have h := fun i => (hull_mem (hT i) (ht i) _).mp (hy i (mem_univ i))
    choose g h1 h2 h3 using h
    refine ⟨fun j => g j.1 j.2, ⟨fun j => h1 _ _, ?_⟩, ?_⟩
    · funext i; rw [col_ka]; exact h2 i
    · rw [B_ww]
      congr 1
      funext i; exact h3 i

end Bodies



section Gen
variable {m n : ℕ} (T : Fin (m+1) → Finset (Space n))

def prism {n : ℕ} (F : Set (Space n)) (a : Space n) : Set (Space n) :=
  {y | ∃ x ∈ F, ∃ t ∈ Icc (0 : ℝ) 1, y = x + t • a}

/-- the face of `K` exposed by `b` -/
def Ex {n : ℕ} (K : Set (Space n)) (b : Space n) : Set (Space n) :=
  {x | x ∈ K ∧ ∀ z ∈ K, dl b z ≤ dl b x}

noncomputable def YY (l : Ix T → ℝ) (i : Fin (m+1)) : Space n :=
  ∑ s : T i, l ⟨i, s⟩ • (s : Space n)

lemma dl_YY (b : Space n) (l : Ix T → ℝ) (i : Fin (m+1)) :
    dl b (YY T l i) = ∑ s : T i, l ⟨i, s⟩ * dl b (s : Space n) := by
  unfold YY
  rw [map_sum]; exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul]

lemma mem_hullT (i : Fin (m+1)) (s : T i) :
    (s : Space n) ∈ convexHull ℝ (T i : Set (Space n)) :=
  subset_convexHull ℝ _ (Finset.mem_coe.mpr s.2)

lemma U_sub_ZZ (τ : Finset (Ix T)) : U (ka T) (ww T) τ 1 ⊆ ZZ (ka T) (ww T) 1 := by
  rintro z ⟨l, ⟨p1, p2⟩, p3⟩
  exact ⟨l, ⟨p1.nonneg, p2⟩, p3⟩

open Classical in
lemma U_fin (hT : ∀ i, (T i).Nonempty) (τ : Finset (Ix T)) :
    volume (U (ka T) (ww T) τ 1) ≠ ⊤ := by
  have hK : IsCompact (Phi m n '' univ.pi fun i =>
      (1 : Fin (m+1) → ℝ) i • convexHull ℝ (T i : Set (Space n))) :=
    (isCompact_univ_pi fun i => ((T i).finite_toSet.isCompact_convexHull ℝ).smul _).image
      (Phi m n).continuous_of_finiteDimensional
  rw [← ZZ_eq T hT (t := 1) fun _ => one_pos] at hK
  exact ((measure_mono (U_sub_ZZ T τ)).trans_lt hK.measure_lt_top).ne

/-- the direction space of a colour of a cell, in the ambient space -/
noncomputable def Dr (τ : Finset (Ix T)) (i : Fin (m+1)) : X (ka T) τ i →ₗ[ℝ] Space n :=
  (Fintype.linearCombination ℝ fun j : Ix T => (j.2 : Space n)).comp (X (ka T) τ i).subtype

open Classical in
lemma YY_X (τ : Finset (Ix T)) (i : Fin (m+1)) (d : X (ka T) τ i) (k : Fin (m+1)) :
    YY T d.1 k = if k = i then Dr T τ i d else 0 := by
  have hz : ∀ i'', i'' ≠ i → ∑ s : T i'', d.1 ⟨i'', s⟩ • (s : Space n) = 0 := fun i'' h =>
    Finset.sum_eq_zero fun s _ => by rw [d.2.1 ⟨i'', s⟩ fun h' => h h'.2, zero_smul]
  split_ifs with h
  · subst h
    show _ = Fintype.linearCombination ℝ (fun j : Ix T => (j.2 : Space n)) d.1
    rw [Fintype.linearCombination_apply, Fintype.sum_sigma,
      Finset.sum_eq_single k (fun i'' _ h => hz i'' h) (fun h => absurd (Finset.mem_univ _) h)]
    rfl
  · exact hz k h

/-- the scalar product is the sum of the volumes of the cells of type `(m, ..., m)` -/
lemma sp_cells (hT : ∀ i, (T i).Nonempty) (q : Fin (m+1) → ℕ) (c : Ix T → ℝ) : by
    classical exact scalarProduct (List.ofFn fun i =>
      ((q i, convexHull ℝ (T i : Set (Space n))) : Factor n)) =
      ∑ τ ∈ Finset.univ.filter (fun τ => Cell (ka T) (ww T) c τ),
        (volume (U (ka T) (ww T) τ 1)).toReal *
          (if ∀ i, Module.finrank ℝ (X (ka T) τ i) = q i then 1 else 0) := by
  classical
  set G := Finset.univ.filter (fun τ => Cell (ka T) (ww T) c τ) with hG
  set v : Finset (Ix T) → ℝ := fun τ =>
    (volume (U (ka T) (ww T) τ 1)).toReal with hv
  set e : Finset (Ix T) → Fin (m+1) → ℕ := fun τ i => Module.finrank ℝ (X (ka T) τ i) with he
  have hbd : ∀ τ ∈ G, volume (U (ka T) (ww T) τ 1) ≠ 0 → ∀ i, e τ i ≤ n := by
    intro τ hτ hne i
    obtain ⟨-, g2⟩ := (U_scale (ka T) volume (ww T) (Finset.mem_filter.mp hτ).2
      (t := 1) fun _ => one_pos).2 hne
    have hPi : Function.Injective (Dr T τ i) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro d hd
      apply Subtype.ext
      refine g2 i d.1 d.2 ?_
      rw [B_ww]
      have : (fun k => ∑ s : T k, d.1 ⟨k, s⟩ • (s : Space n)) = 0 := by
        funext k
        have := YY_X T τ i d k
        rw [hd, ite_self] at this
        exact this
      rw [this, map_zero]
    exact (LinearMap.finrank_le_finrank_of_injective hPi).trans (Module.finrank_fin_fun ℝ).le
  rw [sp_eq, S_ofFn]
  have h4 : ∀ t : Fin (m+1) → Fin (n+1), relativeTranslationVolume (List.ofFn fun i =>
      (((t i).val+1 : ℕ) : ℝ) • convexHull ℝ (T i : Set (Space n))) =
      ∑ τ ∈ G, v τ * ∏ i, ((((t i).val+1 : ℕ) : ℝ)) ^ e τ i := fun t => by
    have ht : ∀ i, (0:ℝ) < (((t i).val+1 : ℕ) : ℝ) := fun i => by positivity
    rw [rtv_ofFn, ← ZZ_eq T hT ht]
    exact vol_cells (ka T) volume (ww T) c _ ht
  simp only [h4]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  by_cases hv0 : volume (U (ka T) (ww T) τ 1) = 0
  · have : v τ = 0 := by simp only [hv]; rw [hv0]; rfl
    rw [show (volume (U (ka T) (ww T) τ 1)).toReal = 0 from this]
    simp [this]
  have h5 : ∏ i, ∑ s : Fin (n+1),
      projectionWeight n (q i) (s.val+1) * (((s.val+1 : ℕ) : ℝ)) ^ e τ i =
      if ∀ i, Module.finrank ℝ (X (ka T) τ i) = q i then (1:ℝ) else 0 := by
    rw [Finset.prod_congr rfl fun i _ => pw_mono n (q i) (e τ i) (hbd τ hτ hv0 i)]
    split_ifs with h
    · exact Finset.prod_eq_one fun i _ => if_pos (h i).symm
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun h => hi h.symm)
  rw [← h5, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib]; ring

lemma dl_add (a b x : Space n) : dl (a + b) x = dl a x + dl b x := by
  show dot _ _ = dot _ _ + dot _ _
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dl_smul (c : ℝ) (a x : Space n) : dl (c • a) x = c * dl a x := by
  show dot _ _ = _ * dot _ _
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dl_sum {ι : Type*} (S : Finset ι) (a : ι → Space n) (x : Space n) :
    dl (∑ i ∈ S, a i) x = ∑ i ∈ S, dl (a i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => show dot _ _ = _; simp [dot]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dl_add, ih]

lemma dl_self_zero {a : Space n} (h : dl a a = 0) : a = 0 := by
  have h1 : ∑ i, a i * a i = 0 := h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (a i)).mp h1
  funext i
  exact mul_self_eq_zero.mp (h2 i (Finset.mem_univ _))

/-- a nonnegative perturbation does not improve a cell -/
lemma perturb (c : Ix T → ℝ) (τ : Finset (Ix T)) (hcell : by
      classical exact Cell (ka T) (ww T) c τ) (d : Ix T → ℝ)
    (h1 : ∀ j, j ∉ τ → 0 ≤ d j) (h2 : ∀ k, ∑ s : T k, d ⟨k, s⟩ = 0) (δ : Space n)
    (h3 : ∀ k, YY T d k = δ) : ¬ Neg (ord c) d := by
  classical
  intro hneg
  set l : Ix T → ℝ := fun j => if j ∈ τ then 1 else 0 with hl
  have hsup : Sup τ l := ⟨fun j hj => by simp [hl, hj], fun j hj => by simp [hl, hj]⟩
  obtain ⟨ε, hε, hs⟩ := small (τ := τ) (l := l) (d := d) hsup.1
  refine hcell l hsup (l + ε • d) (fun j => ?_) ?_ ?_ ?_
  · by_cases hj : j ∈ τ
    · exact (hs j hj).le
    · show 0 ≤ l j + ε * d j
      rw [hsup.2 j hj, zero_add]; exact mul_nonneg hε.le (h1 j hj)
  · rw [map_add, map_smul]
    have : col (ka T) d = 0 := by funext k; rw [col_ka]; exact h2 k
    rw [this, smul_zero, add_zero]
  · rw [map_add, map_smul]
    have : B (ww T) d = 0 := by
      rw [B_ww]
      funext i
      rw [Phi_apply]
      show YY T d 0 - YY T d i.succ = 0
      rw [h3, h3, sub_self]
    rw [this, smul_zero, add_zero]
  · rw [add_sub_cancel_left]; exact hneg.smul hε

lemma YY_add (l l' : Ix T → ℝ) (k : Fin (m+1)) : YY T (l + l') k = YY T l k + YY T l' k := by
  unfold YY
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => add_smul _ _ _

noncomputable def facetMass {n : ℕ} (P : Set (Space n)) (u : Space n) : ℝ :=
  (volume {y : Space n | ∃ x ∈ P, (∀ z ∈ P, dot u z ≤ dot u x) ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, y = x + t • u}).toReal

def unitConormals {n : ℕ} (E : Lines n) (u : E → Space n) : Prop :=
  ∀ L : E, u L ∈ L.1 ∧ dot (u L) (u L) = 1

lemma facetMass_eq {n : ℕ} (P : Set (Space n)) (u : Space n) :
    facetMass P u = (volume (prism (Ex P u) u)).toReal := by
  unfold facetMass
  congr 2
  ext y
  constructor
  · rintro ⟨x, h1, h2, h3⟩; exact ⟨x, ⟨h1, h2⟩, h3⟩
  · rintro ⟨x, ⟨h1, h2⟩, h3⟩; exact ⟨x, h1, h2, h3⟩

lemma Ex_compact {n : ℕ} {K : Set (Space n)} (hK : IsCompact K) (b : Space n) :
    IsCompact (Ex K b) := by
  have : Ex K b = K ∩ ⋂ z ∈ K, {x | dl b z ≤ dl b x} := by
    ext x; simp [Ex]
  rw [this]
  exact hK.inter_right (isClosed_biInter fun z _ =>
    isClosed_le continuous_const (dl b).continuous_of_finiteDimensional)

lemma Ex_level {n : ℕ} (K : Set (Space n)) (b : Space n) : ∃ a, ∀ x ∈ Ex K b, dl b x = a := by
  by_cases h : (Ex K b).Nonempty
  · obtain ⟨e, he⟩ := h
    exact ⟨dl b e, fun x hx => le_antisymm (he.2 x hx.1) (hx.2 e he.1)⟩
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ h⟩

lemma par_of_ker {a a' : Space n} (ha : dl a a = 1)
    (h : LinearMap.ker (dl a) = LinearMap.ker (dl a')) : ∃ c : ℝ, c • a = a' := by
  refine ⟨dl a a', ?_⟩
  have h1 : a' - dl a a' • a ∈ LinearMap.ker (dl a) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, ha, smul_eq_mul, mul_one, sub_self]
  have h2 := h1
  rw [h, LinearMap.mem_ker] at h2
  rw [LinearMap.mem_ker] at h1
  have h3 : dl (a' - dl a a' • a) (a' - dl a a' • a) = 0 := by
    have e : ∀ x, dl (a' - dl a a' • a) x = dl a' x - dl a a' * dl a x := fun x => by
      rw [sub_eq_add_neg, ← neg_smul, dl_add, dl_smul]; ring
    rw [e, h1, h2, mul_zero, sub_zero]
  exact (sub_eq_zero.1 (dl_self_zero h3)).symm

lemma Dr_YY (τ : Finset (Ix T)) (i : Fin (m+1)) (d : X (ka T) τ i) : Dr T τ i d = YY T d.1 i := by
  classical
  rw [YY_X, if_pos rfl]

lemma X_sum (τ : Finset (Ix T)) (i : Fin (m+1)) (d : X (ka T) τ i) :
    ∑ s : T i, d.1 ⟨i, s⟩ = 0 := by
  have h := d.2.2
  rw [Fintype.sum_sigma, Finset.sum_eq_single i] at h
  · exact h
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun s _ => d.2.1 _ fun h => hk' h.2
  · intro h; exact absurd (Finset.mem_univ _) h

lemma range_le (τ : Finset (Ix T)) (i : Fin (m+1)) (b : Space n) (a : ℝ)
    (h : ∀ s : T i, (⟨i, s⟩ : Ix T) ∈ τ → dl b (s : Space n) = a) :
    LinearMap.range (Dr T τ i) ≤ LinearMap.ker (dl b) := by
  rintro _ ⟨d, rfl⟩
  rw [LinearMap.mem_ker, Dr_YY, dl_YY]
  calc _ = ∑ s : T i, d.1 ⟨i, s⟩ * a := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : (⟨i, s⟩ : Ix T) ∈ τ
        · rw [h s hs]
        · rw [d.2.1 _ fun h => hs h.1, zero_mul, zero_mul]
    _ = 0 := by rw [← Finset.sum_mul, X_sum, zero_mul]

lemma range_le_span (τ : Finset (Ix T)) (i : Fin (m+1)) (F : Set (Space n))
    (h : ∀ s : T i, (⟨i, s⟩ : Ix T) ∈ τ → (s : Space n) ∈ F) (e : Space n) (he : e ∈ F) :
    LinearMap.range (Dr T τ i) ≤ vectorSpan ℝ F := by
  rintro _ ⟨d, rfl⟩
  have : Dr T τ i d = ∑ s : T i, d.1 ⟨i, s⟩ • ((s : Space n) - e) := by
    rw [Dr_YY]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, X_sum, zero_smul, sub_zero]; rfl
  rw [this]
  refine Submodule.sum_mem _ fun s _ => ?_
  by_cases hs : (⟨i, s⟩ : Ix T) ∈ τ
  · exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (h s hs) he)
  · rw [d.2.1 _ fun h => hs h.1, zero_smul]; exact Submodule.zero_mem _

lemma sign_facts {r : ℝ} (h : r ≠ 0) :
    |Real.sign r| = 1 ∧ Real.sign r * Real.sign r = 1 ∧ |r| * Real.sign r = r := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; norm_num
  · rw [Real.sign_of_pos h, abs_of_pos h]; norm_num

end Gen

section Mink
variable {n : ℕ} (T : Fin (1+1) → Finset (Space n))

lemma YY_single (i : Fin (1+1)) (q : T i) (k : Fin (1+1)) :
    YY T (Pi.single (⟨i, q⟩ : Ix T) (1:ℝ)) k = if k = i then (q : Space n) else 0 := by
  classical
  unfold YY
  by_cases hk : k = i
  · subst hk
    rw [if_pos rfl, Finset.sum_eq_single q]
    · rw [Pi.single_eq_same, one_smul]
    · intro q' _ hq'
      rw [Pi.single_eq_of_ne, zero_smul]
      intro h; exact hq' (by simpa using h)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun q' _ => ?_
    rw [Pi.single_eq_of_ne, zero_smul]
    intro h; exact hk (congrArg Sigma.fst h)

lemma sum_single' (i : Fin (1+1)) (q : T i) (k : Fin (1+1)) :
    ∑ s : T k, (Pi.single (⟨i, q⟩ : Ix T) (1:ℝ) : Ix T → ℝ) ⟨k, s⟩ = if k = i then 1 else 0 := by
  classical
  by_cases hk : k = i
  · subst hk
    rw [if_pos rfl, Finset.sum_eq_single q]
    · rw [Pi.single_eq_same]
    · intro q' _ hq'
      rw [Pi.single_eq_of_ne]
      intro h; exact hq' (by simpa using h)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun q' _ => ?_
    rw [Pi.single_eq_of_ne]
    intro h; exact hk (congrArg Sigma.fst h)

lemma X_sum_all (τ : Finset (Ix T)) (i : Fin (1+1)) (d : X (ka T) τ i) (k : Fin (1+1)) :
    ∑ s : T k, d.1 ⟨k, s⟩ = 0 := by
  by_cases hk : k = i
  · subst hk; exact X_sum T τ k d
  · exact Finset.sum_eq_zero fun s _ => d.2.1 _ fun h => hk h.2

/-- first order optimality of a cell -/
lemma opt_move (c : Ix T → ℝ) (τ : Finset (Ix T)) (hcell : by
      classical exact Cell (ka T) (ww T) c τ) (a : X (ka T) τ 0) (b : X (ka T) τ 1)
    (i : Fin (1+1)) (s j : T i) (hj : (⟨i, j⟩ : Ix T) ∈ τ)
    (hbal : (if i = 0 then (s : Space n) - (j : Space n) else 0) + Dr T τ 0 a =
      (if i = 1 then (s : Space n) - (j : Space n) else 0) + Dr T τ 1 b) :
    0 ≤ c ⟨i, s⟩ - c ⟨i, j⟩ + Fintype.linearCombination ℝ c a.1 +
      Fintype.linearCombination ℝ c b.1 := by
  classical
  have hneg1 : ∀ (l : Ix T → ℝ) k, YY T (-l) k = -YY T l k := fun l k => by simp [YY]
  have hN := perturb T c τ hcell
    ((Pi.single (⟨i, s⟩ : Ix T) (1:ℝ) + -Pi.single (⟨i, j⟩ : Ix T) (1:ℝ)) + (a.1 + b.1))
    (fun q hq => by
      have h1 : (Pi.single (⟨i, j⟩ : Ix T) (1:ℝ) : Ix T → ℝ) q = 0 :=
        Pi.single_eq_of_ne (fun h => hq (by rw [h]; exact hj)) _
      have h2 : 0 ≤ (Pi.single (⟨i, s⟩ : Ix T) (1:ℝ) : Ix T → ℝ) q := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      have h3 := a.2.1 q fun h => hq h.1
      have h4 := b.2.1 q fun h => hq h.1
      rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.neg_apply, h1, h3, h4]; linarith)
    (fun k => by
      simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [X_sum_all, X_sum_all, sum_single', sum_single']; ring)
    ((if i = 0 then (s : Space n) - (j : Space n) else 0) + Dr T τ 0 a) (fun k => by
      rw [YY_add, YY_add, YY_add, hneg1, YY_single, YY_single, YY_X, YY_X]
      fin_cases k
      · fin_cases i <;> simp [sub_eq_add_neg]
      · show _ = _
        rw [hbal]
        fin_cases i <;> simp [sub_eq_add_neg])
  have hc : ¬ Fintype.linearCombination ℝ c
      ((Pi.single (⟨i, s⟩ : Ix T) (1:ℝ) + -Pi.single (⟨i, j⟩ : Ix T) (1:ℝ)) + (a.1 + b.1)) < 0 :=
    fun h => hN (Or.inl h)
  rw [not_lt] at hc
  have e : ∀ q : Ix T, Fintype.linearCombination ℝ c (Pi.single q (1:ℝ)) = c q := fun q => by
    rw [Fintype.linearCombination_apply_single, one_smul]
  rw [map_add, map_add, map_neg, e, e, map_add] at hc
  linarith

noncomputable def cg (g : Space n → ℝ) (j : Ix T) : ℝ := if j.1 = 1 then g j.2 else 0

/-- cost function on the second body that sees only the pairs `(y, q)` with `q` extremal -/
structure Good (W : Set (Space n)) (y : Space n) (g : Space n → ℝ) : Prop where
  mem : y ∈ T 1
  zero : g y = 0
  pos : ∀ q ∈ T 1, q ≠ y → 0 < g q
  inj : ∀ q ∈ T 1, ∀ q' ∈ T 1, q ≠ y → q' ≠ y → g q = g q' → q = q'
  slope : ∀ w ∈ W, ∀ q ∈ T 1, ∀ q' ∈ T 1, q ≠ y → q' ≠ y → 0 < dl w (y - q') →
    dl w (y - q') < dl w (y - q) → g q * dl w (y - q') < g q' * dl w (y - q)

lemma exists_good (W : Set (Space n)) (hW : W.Finite) (y : Space n) (hy : y ∈ T 1) :
    ∃ g, Good T W y g := by
  classical
  set e : Space n → ℝ := fun q => if h : q ∈ T 1 then (((T 1).equivFin ⟨q, h⟩).val : ℝ) else 0 with he
  have he0 : ∀ q, 0 ≤ e q := fun q => by rw [he]; dsimp only; split_ifs <;> positivity
  have hei : ∀ q ∈ T 1, ∀ q' ∈ T 1, e q = e q' → q = q' := by
    intro q hq q' hq' h
    simp only [he, dif_pos hq, dif_pos hq'] at h
    have h1 := (T 1).equivFin.injective (Fin.ext (Nat.cast_injective h))
    exact congrArg Subtype.val h1
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ w ∈ hW.toFinset, ∀ q ∈ T 1, ∀ q' ∈ T 1,
      dl w (y - q') < dl w (y - q) →
        (1 + ε * e q) * dl w (y - q') < (1 + ε * e q') * dl w (y - q) := by
    rw [Filter.eventually_all_finset]; intro w _
    rw [Filter.eventually_all_finset]; intro q _
    rw [Filter.eventually_all_finset]; intro q' _
    by_cases h : dl w (y - q') < dl w (y - q)
    · have hc : ContinuousAt (fun ε : ℝ => (1 + ε * e q') * dl w (y - q) -
          (1 + ε * e q) * dl w (y - q')) 0 := by fun_prop
      have h0 : 0 < (fun ε : ℝ => (1 + ε * e q') * dl w (y - q) -
          (1 + ε * e q) * dl w (y - q')) 0 := by
        show 0 < (1 + 0 * e q') * dl w (y - q) - (1 + 0 * e q) * dl w (y - q')
        linarith
      filter_upwards [(hc.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds] with ε hε _
      linarith
    · exact Filter.Eventually.of_forall fun ε h' => absurd h' h
  obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε0
  refine ⟨fun q => if q = y then 0 else 1 + ε * e q, hy, if_pos rfl, fun q _ hq => ?_,
    fun q hq q' hq' h1 h2 h => ?_, fun w hw q hq q' hq' h1 h2 _ h => ?_⟩
  · simp only [if_neg hq]
    have := mul_nonneg hε0.le (he0 q); linarith
  · simp only [if_neg h1, if_neg h2] at h
    exact hei q hq q' hq' (mul_left_cancel₀ hε0.ne' (by linarith))
  · simp only [if_neg h1, if_neg h2]
    exact hε w (hW.mem_toFinset.2 hw) q hq q' hq' h

variable {T}

/-- `q` is the vertex of the second body joined to `y` over the normal `w` -/
structure Best (T : Fin (1+1) → Finset (Space n)) (y : Space n) (g : Space n → ℝ) (w : Space n)
    (lam : ℝ) (q : Space n) : Prop where
  lam_pos : 0 < lam
  mem : q ∈ T 1
  ne : q ≠ y
  eq : lam * dl w (y - q) = g q
  le : ∀ q' ∈ T 1, lam * dl w (y - q') ≤ g q'

lemma Best.pos {W : Set (Space n)} {y : Space n} {g : Space n → ℝ} (hg : Good T W y g)
    {w : Space n} {lam : ℝ} {q : Space n} (h : Best T y g w lam q) : 0 < dl w (y - q) := by
  have := hg.pos q h.mem h.ne
  rw [← h.eq] at this
  exact (pos_iff_pos_of_mul_pos this).1 h.lam_pos

lemma Best.max {W : Set (Space n)} {y : Space n} {g : Space n → ℝ} (hg : Good T W y g)
    {w : Space n} (hw : w ∈ W) {lam : ℝ} {q : Space n} (h : Best T y g w lam q)
    (q' : Space n) (hq' : q' ∈ T 1) : dl w (y - q') ≤ dl w (y - q) := by
  by_contra hcon
  push Not at hcon
  have h0 := h.pos hg
  have hy : q' ≠ y := by
    rintro rfl
    rw [sub_self, map_zero] at hcon; linarith
  have h1 := hg.slope w hw q' hq' q h.mem hy h.ne h0 hcon
  have h2 := mul_le_mul_of_nonneg_right (h.le q' hq') h0.le
  rw [← h.eq] at h1
  nlinarith

lemma Best.eq_of {W : Set (Space n)} {y : Space n} {g : Space n → ℝ} (hg : Good T W y g)
    {w : Space n} (hw : w ∈ W) {lam lam' : ℝ} {q q' : Space n} (h : Best T y g w lam q)
    (h' : Best T y g w lam' q') : q = q' := by
  have h1 := le_antisymm (h.max hg hw q' h'.mem) (h'.max hg hw q h.mem)
  have a := h.le q' h'.mem
  have b := h'.le q h.mem
  rw [h1, h.eq] at a
  rw [← h1, h'.eq] at b
  exact hg.inj q h.mem q' h'.mem h.ne h'.ne (le_antisymm a b)

lemma exists_best {W : Set (Space n)} {y : Space n} {g : Space n → ℝ} (hg : Good T W y g)
    {w : Space n} (h : ∃ q ∈ T 1, 0 < dl w (y - q)) : ∃ lam q, Best T y g w lam q := by
  classical
  obtain ⟨q0, h0, h0'⟩ := h
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image ((T 1).filter fun q => 0 < dl w (y - q))
    (fun q => g q / dl w (y - q)) ⟨q0, Finset.mem_filter.2 ⟨h0, h0'⟩⟩
  obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
  have hne : q ≠ y := by rintro rfl; rw [sub_self, map_zero] at hq2; exact lt_irrefl _ hq2
  have hl : 0 < g q / dl w (y - q) := div_pos (hg.pos q hq1 hne) hq2
  refine ⟨g q / dl w (y - q), q, hl, hq1, hne, div_mul_cancel₀ _ hq2.ne', fun q' hq' => ?_⟩
  by_cases h : 0 < dl w (y - q')
  · have := hmin q' (Finset.mem_filter.2 ⟨hq', h⟩)
    rwa [le_div_iff₀ h] at this
  · have h1 : 0 ≤ g q' := by
      by_cases hy : q' = y
      · rw [hy, hg.zero]
      · exact (hg.pos q' hq' hy).le
    push Not at h
    exact (mul_nonpos_of_nonneg_of_nonpos hl.le h).trans h1

def In2 (T : Fin (1+1) → Finset (Space n)) (y w q : Space n) (τ : Finset (Ix T)) : Prop :=
  (∀ s : T 0, (⟨0, s⟩ : Ix T) ∈ τ → (s : Space n) ∈ Ex (convexHull ℝ (T 0 : Set (Space n))) w) ∧
  ∀ s : T 1, (⟨1, s⟩ : Ix T) ∈ τ → (s : Space n) = y ∨ (s : Space n) = q

lemma cost2 (g : Space n → ℝ) (l : Ix T → ℝ) :
    Fintype.linearCombination ℝ (cg T g) l = ∑ s : T 1, l ⟨1, s⟩ * g s := by
  rw [Fintype.linearCombination_apply, Fintype.sum_sigma, Fin.sum_univ_two]
  simp [cg]

def FS (T : Fin (1+1) → Finset (Space n)) (w y q : Space n) : Set (Fin (1+1) → Space n) :=
  {p | p 0 ∈ Ex (convexHull ℝ (T 0 : Set (Space n))) w ∧ p 1 ∈ segment ℝ y q}

open Classical in
/-- the set over a facet and the segment `[y, q]` is a union of cells -/
lemma face_cells2 (hT : ∀ i, (T i).Nonempty) {W : Set (Space n)} {y : Space n} {g : Space n → ℝ}
    (hg : Good T W y g) {w : Space n} (hw : w ∈ W) {lam : ℝ} {q : Space n}
    (h : Best T y g w lam q) :
    Phi 1 n '' FS T w y q =
      ⋃ τ ∈ (Finset.univ.filter fun τ => Cell (ka T) (ww T) (cg T g) τ ∧ In2 T y w q τ),
        U (ka T) (ww T) τ 1 := by
  classical
  ext z
  simp only [mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ, true_and]
  have hyq : y ≠ q := h.ne.symm
  constructor
  · rintro ⟨p, ⟨hp0, a, b, ha, hb, hab, hp1⟩, rfl⟩
    obtain ⟨u0, u1, u2, u3⟩ := (hull_mem (hT 0) one_pos (p 0)).mp (by rw [one_smul]; exact hp0.1)
    -- a representation of the point with optimal cost
    let l1 : T 1 → ℝ := a • Pi.single ⟨y, hg.mem⟩ 1 + b • Pi.single ⟨q, h.mem⟩ 1
    let l : Ix T → ℝ := fun j => Fin.cases (motive := fun i => T i → ℝ) u0
      (fun i => Fin.cases (motive := fun i : Fin 1 => T i.succ → ℝ) l1 (fun i => i.elim0) i) j.1 j.2
    have e0 : ∀ s : T 0, l ⟨0, s⟩ = u0 s := fun s => rfl
    have e1 : ∀ s : T 1, l ⟨1, s⟩ = l1 s := fun s => rfl
    have hl1 : ∀ f : T 1 → ℝ, ∑ s, l1 s * f s = a * f ⟨y, hg.mem⟩ + b * f ⟨q, h.mem⟩ := by
      intro f
      simp only [l1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      simp [Pi.single_apply]
    have hl0 : ∀ j, 0 ≤ l j := by
      rintro ⟨i, s⟩
      fin_cases i
      · exact u1 s
      · show 0 ≤ l1 s
        simp only [l1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> simp [ha, hb]
        linarith
    have hs1 : ∑ s, l1 s = 1 := by have := hl1 fun _ => 1; simpa [hab] using this
    have hcol : col (ka T) l = 1 := by
      funext i; rw [col_ka]
      fin_cases i
      · exact u2
      · exact hs1
    have hY0 : YY T l 0 = p 0 := u3
    have hY1 : YY T l 1 = p 1 := by
      rw [← hp1]
      funext k
      have := hl1 fun s => (s : Space n) k
      simpa [YY, e1, Finset.sum_apply] using this
    have hB : B (ww T) l = Phi 1 n p := by
      rw [B_ww]; congr 1; funext i
      fin_cases i
      · exact hY0
      · exact hY1
    obtain ⟨l', p1, p2, p3, p4⟩ := exists_opt (ka T) (ww T) (cg T g) 1 (z := Phi 1 n p)
      ⟨l, ⟨hl0, hcol⟩, hB⟩
    have hcost : Fintype.linearCombination ℝ (cg T g) l' ≤
        Fintype.linearCombination ℝ (cg T g) l := by
      by_contra hcon
      push Not at hcon
      refine p4 l hl0 (hcol.trans p2.symm) (hB.trans p3.symm) (Or.inl ?_)
      rw [map_sub]; linarith
    have q2 : ∀ i, ∑ s : T i, l' ⟨i, s⟩ = 1 := fun i => by rw [← col_ka, p2]; rfl
    have hcl : Fintype.linearCombination ℝ (cg T g) l = lam * dl w (y - p 1) := by
      rw [cost2]
      simp only [e1]
      rw [hl1 fun s => g s, hg.zero, ← h.eq, ← hp1]
      have : y - (a • y + b • q) = b • (y - q) := by
        rw [smul_sub]
        have : y = (a + b) • y := by rw [hab, one_smul]
        nth_rewrite 1 [this]; rw [add_smul]; abel
      rw [this, map_smul, smul_eq_mul]; ring
    have hdiff : YY T l' 0 - YY T l' 1 = p 0 - p 1 := by
      have h1 : Phi 1 n (YY T l') = Phi 1 n p := by rw [← p3, B_ww]; rfl
      exact congrFun h1 0
    have hK : YY T l' 0 ∈ convexHull ℝ (T 0 : Set (Space n)) := by
      have := (hull_mem (hT 0) one_pos (YY T l' 0)).mpr
        ⟨fun s => l' ⟨0, s⟩, fun s => p1 _, q2 0, rfl⟩
      rwa [one_smul] at this
    have hx := hp0.2 _ hK
    have hdw : dl w (YY T l' 0) - dl w (YY T l' 1) = dl w (p 0) - dl w (p 1) := by
      rw [← map_sub, hdiff, map_sub]
    have hsum1 : ∑ s : T 1, l' ⟨1, s⟩ * (g s - lam * dl w (y - s)) =
        Fintype.linearCombination ℝ (cg T g) l' - lam * dl w (y - YY T l' 1) := by
      rw [cost2, map_sub, dl_YY]
      simp only [mul_sub, Finset.sum_sub_distrib, map_sub]
      rw [← Finset.sum_mul, q2, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun s _ => by ring
    have hnn1 : ∀ s ∈ (Finset.univ : Finset (T 1)),
        0 ≤ l' ⟨1, s⟩ * (g s - lam * dl w (y - s)) := fun s _ =>
      mul_nonneg (p1 _) (sub_nonneg.2 (h.le s s.2))
    have hA := Finset.sum_nonneg hnn1
    rw [hsum1, map_sub] at hA
    rw [hcl, map_sub] at hcost
    have hxx := mul_le_mul_of_nonneg_left hx h.lam_pos.le
    have hdw' : lam * dl w (YY T l' 0) - lam * dl w (YY T l' 1) =
        lam * dl w (p 0) - lam * dl w (p 1) := by rw [← mul_sub, hdw, mul_sub]
    rw [mul_sub] at hA hcost
    have hA0 : ∑ s : T 1, l' ⟨1, s⟩ * (g s - lam * dl w (y - s)) = 0 := by
      rw [hsum1, map_sub, mul_sub]; linarith
    have hE0 : dl w (YY T l' 0) = dl w (p 0) :=
      mul_left_cancel₀ h.lam_pos.ne' (by linarith)
    refine ⟨Finset.univ.filter fun j => l' j ≠ 0, ⟨fun k hk =>
      opt_transfer (ka T) (ww T) (sup_support p1) hk p4, ?_, ?_⟩, l', ⟨sup_support p1, p2⟩, p3⟩
    · intro s hj
      have hj : l' ⟨0, s⟩ ≠ 0 := (Finset.mem_filter.1 hj).2
      have hsum : ∑ s : T 0, l' ⟨0, s⟩ * (dl w (p 0) - dl w (s : Space n)) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul, q2, ← dl_YY, hE0]; ring
      have hnn : ∀ s ∈ (Finset.univ : Finset (T 0)),
          0 ≤ l' ⟨0, s⟩ * (dl w (p 0) - dl w (s : Space n)) := fun s _ =>
        mul_nonneg (p1 _) (by linarith [hp0.2 _ (mem_hullT T 0 s)])
      have h4 := ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum) s (Finset.mem_univ s)
      have h5 := (mul_eq_zero.1 h4).resolve_left hj
      refine ⟨mem_hullT T 0 s, fun z hz => ?_⟩
      have := hp0.2 z hz
      linarith
    · intro s hj
      have hj : l' ⟨1, s⟩ ≠ 0 := (Finset.mem_filter.1 hj).2
      have h4 := ((Finset.sum_eq_zero_iff_of_nonneg hnn1).1 hA0) s (Finset.mem_univ s)
      have h5 := (mul_eq_zero.1 h4).resolve_left hj
      by_contra hcon
      push Not at hcon
      have hb : Best T y g w lam s := ⟨h.lam_pos, s.2, hcon.1, by linarith, h.le⟩
      exact hcon.2 (hb.eq_of hg hw h)
  · rintro ⟨τ, ⟨-, hin0, hin1⟩, l, ⟨hl, hcol⟩, rfl⟩
    have q2 : ∀ i, ∑ s : T i, l ⟨i, s⟩ = 1 := fun i => by rw [← col_ka, hcol]; rfl
    refine ⟨YY T l, ⟨⟨?_, fun z hz => ?_⟩, ?_⟩, (B_ww T l).symm⟩
    · have := (hull_mem (hT 0) one_pos (YY T l 0)).mpr ⟨fun s => l ⟨0, s⟩, fun s => hl.nonneg _, q2 0, rfl⟩
      rwa [one_smul] at this
    · rw [dl_YY]
      calc dl w z = ∑ s : T 0, l ⟨0, s⟩ * dl w z := by rw [← Finset.sum_mul, q2, one_mul]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hs : (⟨0, s⟩ : Ix T) ∈ τ
          · exact mul_le_mul_of_nonneg_left ((hin0 _ hs).2 z hz) (hl.nonneg _)
          · rw [hl.2 _ hs, zero_mul, zero_mul]
    · have hsum : YY T l 1 =
          ∑ s : T 1, l ⟨1, s⟩ • (if (⟨1, s⟩ : Ix T) ∈ τ then (s : Space n) else y) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs with hs
        · rfl
        · rw [hl.2 _ hs, zero_smul, zero_smul]
      rw [hsum]
      refine (convex_segment y q).sum_mem (fun s _ => hl.nonneg _) (q2 1) fun s _ => ?_
      split_ifs with hs
      · rcases hin1 s hs with h1 | h1
        · rw [h1]; exact left_mem_segment ℝ y q
        · rw [h1]; exact right_mem_segment ℝ y q
      · exact left_mem_segment ℝ y q

lemma shear_vol (F : Set (Space n)) (w v : Space n) (hw : dl w w = 1) (a : ℝ)
    (hF : ∀ x ∈ F, dl w x = a) :
    (volume {z : Space n | ∃ x ∈ F, ∃ t ∈ Icc (0:ℝ) 1, z = x + t • v}).toReal =
      |dl w v| * (volume (prism F w)).toReal := by
  set A : Space n →ₗ[ℝ] Space n := LinearMap.transvection (dl w) (v - w) with hA
  have hAa : ∀ x, A x = x + dl w x • (v - w) := fun x => by
    rw [hA, LinearMap.transvection.apply]
  have hdet : LinearMap.det A = dl w v := by
    rw [hA, LinearMap.transvection.det, map_sub, hw]; ring
  have hS : {z : Space n | ∃ x ∈ F, ∃ t ∈ Icc (0:ℝ) 1, z = x + t • v} =
      (fun z => z + a • (v - w)) ⁻¹' (A '' prism F w) := by
    have key : ∀ x ∈ F, ∀ t : ℝ, A (x + t • w) = x + t • v + a • (v - w) := by
      intro x hx t
      rw [hAa, map_add, map_smul, hw, hF x hx, smul_eq_mul, mul_one, add_smul, smul_sub t]
      abel
    ext z
    constructor
    · rintro ⟨x, hx, t, ht, rfl⟩
      exact ⟨x + t • w, ⟨x, hx, t, ht, rfl⟩, key x hx t⟩
    · rintro ⟨_, ⟨x, hx, t, ht, rfl⟩, h⟩
      refine ⟨x, hx, t, ht, ?_⟩
      rw [key x hx t] at h
      exact (add_right_cancel h).symm
  rw [hS, measure_preimage_add_right, Measure.addHaar_image_linearMap, hdet, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

open Classical in
lemma normal_term (hT : ∀ i, (T i).Nonempty) {W : Set (Space n)} {y : Space n} {g : Space n → ℝ}
    (hg : Good T W y g) {w : Space n} (hw : w ∈ W) (hw1 : dl w w = 1) {lam : ℝ} {q : Space n}
    (h : Best T y g w lam q) :
    facetMass (convexHull ℝ (T 0 : Set (Space n))) w * dl w (y - q) =
      ∑ τ ∈ (Finset.univ.filter fun τ => Cell (ka T) (ww T) (cg T g) τ ∧ In2 T y w q τ),
        (volume (U (ka T) (ww T) τ 1)).toReal := by
  have hU : (volume (Phi 1 n '' FS T w y q)).toReal =
      ∑ τ ∈ (Finset.univ.filter fun τ => Cell (ka T) (ww T) (cg T g) τ ∧ In2 T y w q τ),
        (volume (U (ka T) (ww T) τ 1)).toReal := by
    rw [face_cells2 hT hg hw h, measure_biUnion_finset₀, ENNReal.toReal_sum]
    · exact fun τ _ => U_fin T hT τ
    · intro τ hτ τ' hτ' hne
      refine Disjoint.aedisjoint ?_
      rw [Set.disjoint_left]
      rintro z ⟨l, ⟨h1, h2⟩, h3⟩ ⟨l', ⟨h1', h2'⟩, h3'⟩
      apply hne
      have hc := (Finset.mem_filter.1 hτ).2.1 l h1
      have hc' := (Finset.mem_filter.1 hτ').2.1 l' h1'
      have := opt_unique (ka T) (ww T) h1.nonneg h1'.nonneg hc hc' (h2'.trans h2.symm) (h3'.trans h3.symm)
      subst this
      ext j
      constructor
      · intro hj; by_contra h; exact (h1.1 j hj).ne' (h1'.2 j h)
      · intro hj; by_contra h; exact (h1'.1 j hj).ne' (h1.2 j h)
    · exact fun τ _ => (U_convex (ka T) (ww T) τ 1).nullMeasurableSet volume
  rw [← hU]
  obtain ⟨a, ha⟩ := Ex_level (convexHull ℝ (T 0 : Set (Space n))) w
  have h1 := shear_vol (Ex (convexHull ℝ (T 0 : Set (Space n))) w) w (y - q) hw1 a ha
  rw [abs_of_pos (h.pos hg), ← facetMass_eq] at h1
  rw [mul_comm, ← h1]
  have h2 := (volume_preserving_funUnique (Fin 1) (Space n)).measure_preimage_equiv
    ((fun z => z + y) ⁻¹' {z : Space n | ∃ x ∈ Ex (convexHull ℝ (T 0 : Set (Space n))) w,
      ∃ t ∈ Icc (0:ℝ) 1, z = x + t • (y - q)})
  rw [measure_preimage_add_right] at h2
  rw [← h2]
  congr 2
  ext z
  constructor
  · rintro ⟨x, hx, t, ht, h3⟩
    have h3 : z 0 + y = x + t • (y - q) := h3
    refine ⟨Fin.cons x fun _ => y + t • (q - y), ⟨hx, ?_⟩, ?_⟩
    · rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
    · funext i
      fin_cases i
      show x - (y + t • (q - y)) = z 0
      rw [eq_sub_of_add_eq h3, smul_sub, smul_sub]; abel
  · rintro ⟨p, ⟨hx, hp⟩, rfl⟩
    rw [segment_eq_image'] at hp
    obtain ⟨t, ht, hp⟩ := hp
    refine ⟨p 0, hx, t, ht, ?_⟩
    have hp : y + t • (q - y) = p 1 := hp
    show p 0 - p 1 + y = _
    rw [← hp, smul_sub, smul_sub]; abel

/-- a cell of type `(n-1, 1)` lies over a facet normal -/
lemma type_cell (hT : ∀ i, (T i).Nonempty) {W : Set (Space n)} {y : Space n} {g : Space n → ℝ}
    (hg : Good T W y g) (τ : Finset (Ix T)) (hcell : by
      classical exact Cell (ka T) (ww T) (cg T g) τ) (hn : 0 < n)
    (hinj : ∀ (a : X (ka T) τ 0) (b : X (ka T) τ 1), Dr T τ 0 a = Dr T τ 1 b → a = 0 ∧ b = 0)
    (h0 : Module.finrank ℝ (X (ka T) τ 0) = n - 1) (h1 : Module.finrank ℝ (X (ka T) τ 1) = 1)
    (hne : ∃ s : T 0, (⟨0, s⟩ : Ix T) ∈ τ) :
    ∃ θ : Space n, θ ≠ 0 ∧ LinearMap.range (Dr T τ 0) = LinearMap.ker (dl θ) ∧
      (∀ j : T 0, (⟨0, j⟩ : Ix T) ∈ τ → ∀ s : T 0, dl θ (s : Space n) ≤ dl θ (j : Space n)) ∧
      (∀ j : T 1, (⟨1, j⟩ : Ix T) ∈ τ → ∀ s : T 1,
        g j + dl θ (j : Space n) ≤ g s + dl θ (s : Space n)) ∧
      ∃ j : T 1, (⟨1, j⟩ : Ix T) ∈ τ ∧ (j : Space n) ≠ y := by
  classical
  have hrk : Module.finrank ℝ (LinearMap.range (Dr T τ 0)) = n - 1 := by
    rw [LinearMap.finrank_range_of_inj, h0]
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun a ha => (hinj a 0 (by rw [ha, map_zero])).1
  obtain ⟨w, hw0, hw⟩ : ∃ w : Space n, w ≠ 0 ∧ LinearMap.range (Dr T τ 0) = LinearMap.ker (dl w) := by
    have hlt : LinearMap.range (Dr T τ 0) < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => ?_
      rw [h, finrank_top, Module.finrank_fin_fun] at hrk
      omega
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    have hfw : f = dl (fun k => f (Pi.single k 1)) := by
      ext k
      show f (Pi.single k 1) = dot _ _
      simp [dot, Pi.single_apply]
    have hne : (fun k => f (Pi.single k 1)) ≠ (0 : Space n) := by
      intro h
      apply hf0
      rw [hfw, h]
      ext k
      show dot _ _ = _
      simp [dot]
    refine ⟨fun k => f (Pi.single k 1), hne, ?_⟩
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [← hfw]; exact hf
    · rw [hrk, ker_finrank hne]
  obtain ⟨d, hd0, -⟩ := finrank_eq_one_iff'.1 h1
  have hv : dl w (Dr T τ 1 d) ≠ 0 := by
    intro h
    have : Dr T τ 1 d ∈ LinearMap.range (Dr T τ 0) := by rw [hw]; exact h
    obtain ⟨a, ha⟩ := this
    exact hd0 (hinj a d ha).2
  set v := Dr T τ 1 d with hvd
  set C := Fintype.linearCombination ℝ (cg T g) d.1 with hC
  have hc0 : ∀ a : X (ka T) τ 0, Fintype.linearCombination ℝ (cg T g) a.1 = 0 := fun a => by
    rw [cost2]
    exact Finset.sum_eq_zero fun s _ => by
      rw [a.2.1 ⟨1, s⟩ fun h => absurd h.2 (by show ¬ ((1 : Fin (1+1)) = 0); decide), zero_mul]
  set θ : Space n := (-(C / dl w v)) • w with hθ
  have hθv : dl θ v = -C := by rw [hθ, dl_smul]; field_simp
  have hsolve : ∀ x : Space n, ∃ a : X (ka T) τ 0, ∃ β : ℝ, x + Dr T τ 0 a = β • v ∧
      β * C = -dl θ x := by
    intro x
    set β := dl w x / dl w v with hβ
    have : β • v - x ∈ LinearMap.range (Dr T τ 0) := by
      rw [hw, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hβ, div_mul_cancel₀ _ hv, sub_self]
    obtain ⟨a, ha⟩ := this
    refine ⟨a, β, by rw [ha]; abel, ?_⟩
    rw [hθ, dl_smul, hβ]; field_simp
  have hq : ∀ j : T 1, (⟨1, j⟩ : Ix T) ∈ τ → ∀ s : T 1,
        g j + dl θ (j : Space n) ≤ g s + dl θ (s : Space n) := by
    intro j hj s
    obtain ⟨a, β, e1, e2⟩ := hsolve ((s : Space n) - j)
    have := opt_move T (cg T g) τ hcell (-a) (-(β • d)) 1 s j hj (by
      rw [if_neg (by decide), if_pos rfl, map_neg, map_neg, map_smul, ← hvd, ← e1]; abel)
    rw [hc0] at this
    have e3 : Fintype.linearCombination ℝ (cg T g) (-(β • d)).1 = -(β * C) := by
      show Fintype.linearCombination ℝ (cg T g) (-(β • d.1)) = _
      rw [map_neg, map_smul, smul_eq_mul]
    rw [e3, e2, map_sub] at this
    simp only [cg, if_pos] at this
    linarith
  have hp : ∀ j : T 0, (⟨0, j⟩ : Ix T) ∈ τ → ∀ s : T 0,
      dl θ (s : Space n) ≤ dl θ (j : Space n) := by
    intro j hj s
    obtain ⟨a, β, e1, e2⟩ := hsolve ((s : Space n) - j)
    have := opt_move T (cg T g) τ hcell a (β • d) 0 s j hj (by
      rw [if_pos rfl, if_neg (by decide), map_smul, ← hvd, ← e1]; abel)
    rw [hc0] at this
    have e3 : Fintype.linearCombination ℝ (cg T g) (β • d).1 = β * C := by
      show Fintype.linearCombination ℝ (cg T g) (β • d.1) = _
      rw [map_smul, smul_eq_mul]
    rw [e3, e2, map_sub] at this
    simp only [cg] at this
    norm_num at this
    linarith
  have hex : ∃ j : T 1, (⟨1, j⟩ : Ix T) ∈ τ ∧ (j : Space n) ≠ y := by
    by_contra hcon
    push Not at hcon
    apply hd0
    apply Subtype.ext
    funext ⟨i, s⟩
    by_cases hs : (⟨i, s⟩ : Ix T) ∈ τ ∧ i = 1
    · obtain ⟨hs, rfl⟩ := hs
      have hsum := X_sum T τ 1 d
      rw [Finset.sum_eq_single s (fun s' _ hs' => d.2.1 _ fun h => hs' (Subtype.ext
        ((hcon s' h.1).trans (hcon s hs).symm))) (fun h => absurd (Finset.mem_univ _) h)] at hsum
      exact hsum
    · exact d.2.1 _ hs
  have hθ0 : θ ≠ 0 := by
    intro h
    obtain ⟨j, hj, hjy⟩ := hex
    have h2 := hq j hj ⟨y, hg.mem⟩
    have h3 := hg.pos j j.2 hjy
    have h4 : ∀ x, dl θ x = 0 := fun x => by rw [h, ← zero_smul ℝ (0 : Space n), dl_smul, zero_mul]
    rw [h4, h4, hg.zero] at h2
    linarith
  refine ⟨θ, hθ0, ?_, hp, hq, hex⟩
  rw [hw]
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, hθ, dl_smul, mul_eq_zero, or_iff_right]
  intro h; apply hθ0; rw [hθ, h, zero_smul]

lemma smul_pos_unit {E : Lines n} {u : E → Space n} (hu : ∀ j, dl (u j) (u j) = 1) (L : E) (k : ℝ)
    (hk : k ≠ 0) : ∃ b : Bool, ∃ lam : ℝ, 0 < lam ∧ k • u L = lam • (if b then u L else -u L) := by
  rcases lt_or_gt_of_ne hk with h | h
  · exact ⟨false, -k, by linarith, by simp⟩
  · exact ⟨true, k, h, by simp⟩

open Classical in
lemma count2 (hT : ∀ i, (T i).Nonempty) (E : Lines n) (hn : 0 < n)
    (hP : ∀ v : Space n, v ≠ 0 → (∃ a : ℝ,
      (∀ x ∈ convexHull ℝ (T 0 : Set (Space n)), dot v x ≤ a) ∧
      {x ∈ convexHull ℝ (T 0 : Set (Space n)) | dot v x = a}.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ {x ∈ convexHull ℝ (T 0 : Set (Space n)) |
        dot v x = a}).direction = n - 1) → ∃ L ∈ E, v ∈ L)
    (u : E → Space n) (hu : ∀ j, dl (u j) (u j) = 1)
    (hpar : ∀ L : E, ∀ v ∈ L.1, ∃ k : ℝ, v = k • u L)
    (hne : ∀ L M : E, (∃ c : ℝ, c • u L = u M) → L = M)
    (y : Space n) (g : Space n → ℝ)
    (hg : Good T (range fun p : E × Bool => if p.2 then u p.1 else -u p.1) y g) (τ : Finset (Ix T))
    (hcell : Cell (ka T) (ww T) (cg T g) τ) (hv : volume (U (ka T) (ww T) τ 1) ≠ 0) :
    (∑ p : E × Bool, if ∃ lam q, Best T y g (if p.2 then u p.1 else -u p.1) lam q ∧
        In2 T y (if p.2 then u p.1 else -u p.1) q τ then (1:ℝ) else 0) =
      if ∀ i, Module.finrank ℝ (X (ka T) τ i) = (![n-1, 1] : Fin (1+1) → ℕ) i then 1 else 0 := by
  set W : E × Bool → Space n := fun p => if p.2 then u p.1 else -u p.1 with hW
  have hW1 : ∀ p, dl (W p) (W p) = 1 := by
    rintro ⟨L, b⟩
    cases b
    · show dl (-u L) (-u L) = 1
      rw [← neg_one_smul ℝ (u L), dl_smul, map_smul, hu]; norm_num
    · exact hu L
  have hW0 : ∀ p, W p ≠ 0 := fun p h => by
    have := hW1 p; rw [h, map_zero] at this; exact zero_ne_one this
  obtain ⟨g1, g2⟩ := (U_scale (ka T) volume (ww T) hcell (t := 1) fun _ => one_pos).2 hv
  have hinj : ∀ (a : X (ka T) τ 0) (b : X (ka T) τ 1), Dr T τ 0 a = Dr T τ 1 b → a = 0 ∧ b = 0 := by
    intro a b hab
    have hY : ∀ k, YY T (a.1 + b.1) k = Dr T τ 0 a := fun k => by
      rw [YY_add, YY_X, YY_X]
      fin_cases k
      · simp
      · show (if (1 : Fin (1+1)) = 0 then _ else _) + (if (1 : Fin (1+1)) = 1 then _ else _) = _
        rw [if_neg (by decide), if_pos rfl, zero_add, hab]
    have e1 := perturb T _ τ (by convert hcell) (a.1 + b.1) (fun j hj => by
        rw [Pi.add_apply, a.2.1 j fun h => hj h.1, b.2.1 j fun h => hj h.1, add_zero]) (fun k => by
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        rw [X_sum_all, X_sum_all, add_zero]) (Dr T τ 0 a) hY
    have e2 := perturb T _ τ (by convert hcell) (-(a.1 + b.1)) (fun j hj => by
        rw [Pi.neg_apply, Pi.add_apply, a.2.1 j fun h => hj h.1, b.2.1 j fun h => hj h.1, add_zero,
          neg_zero]) (fun k => by
        simp only [Pi.neg_apply, Pi.add_apply, Finset.sum_neg_distrib, Finset.sum_add_distrib]
        rw [X_sum_all, X_sum_all, add_zero, neg_zero]) (-Dr T τ 0 a) (fun k => by
        refine Eq.trans ?_ (congrArg Neg.neg (hY k))
        unfold YY
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun s _ => neg_smul _ _)
    have h := zero_of_ord e1 e2
    constructor
    · apply Subtype.ext
      funext j
      by_cases hj : j.1 = 0
      · have h1 := congrFun h j
        rw [Pi.add_apply, b.2.1 j fun h' => by
          have : j.1 = 1 := h'.2
          rw [hj] at this; exact absurd this (by decide), add_zero] at h1
        exact h1
      · exact a.2.1 j fun h' => hj h'.2
    · apply Subtype.ext
      funext j
      by_cases hj : j.1 = 1
      · have h1 := congrFun h j
        rw [Pi.add_apply, a.2.1 j fun h' => by
          have : j.1 = 0 := h'.2
          rw [hj] at this; exact absurd this (by decide), zero_add] at h1
        exact h1
      · exact b.2.1 j fun h' => hj h'.2
  have hrk0 : Module.finrank ℝ (LinearMap.range (Dr T τ 0)) = Module.finrank ℝ (X (ka T) τ 0) := by
    apply LinearMap.finrank_range_of_inj
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun a ha => (hinj a 0 (by rw [ha, map_zero])).1
  have hrk1 : Module.finrank ℝ (LinearMap.range (Dr T τ 1)) = Module.finrank ℝ (X (ka T) τ 1) := by
    apply LinearMap.finrank_range_of_inj
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun a ha => (hinj 0 a (by rw [ha, map_zero])).2
  have htot : n = Module.finrank ℝ (X (ka T) τ 0) + Module.finrank ℝ (X (ka T) τ 1) := by
    rw [Module.finrank_pi_fintype, Fin.sum_univ_two] at g1
    simpa using g1
  have hne0 : ∃ s : T 0, (⟨0, s⟩ : Ix T) ∈ τ := by
    have : (U (ka T) (ww T) τ 1).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro h; rw [h] at hv; exact hv measure_empty
    obtain ⟨_, l, ⟨hl, hcol⟩, -⟩ := this
    by_contra hcon
    push Not at hcon
    have h1 : ∑ s : T 0, l ⟨0, s⟩ = 1 := by rw [← col_ka, hcol]; rfl
    rw [Finset.sum_eq_zero fun s _ => hl.2 _ (hcon s)] at h1
    exact zero_ne_one h1
  have key : ∀ p, (∃ lam q, Best T y g (W p) lam q ∧ In2 T y (W p) q τ) →
      (Module.finrank ℝ (X (ka T) τ 0) = n - 1 ∧ Module.finrank ℝ (X (ka T) τ 1) = 1) ∧
      LinearMap.range (Dr T τ 0) = LinearMap.ker (dl (W p)) := by
    rintro p ⟨lam, q, hb, hi0, hi1⟩
    obtain ⟨a, ha⟩ := Ex_level (convexHull ℝ (T 0 : Set (Space n))) (W p)
    have hle := range_le T τ 0 (W p) a fun s hs => ha _ (hi0 s hs)
    have h0 : Module.finrank ℝ (X (ka T) τ 0) ≤ n - 1 := by
      rw [← hrk0, ← ker_finrank (hW0 p)]; exact Submodule.finrank_mono hle
    have hle1 := range_le_span T τ 1 ({y, q} : Set (Space n)) (fun s hs => hi1 s hs) y (Or.inl rfl)
    have h1 : Module.finrank ℝ (X (ka T) τ 1) ≤ 1 := by
      rw [← hrk1]
      refine (Submodule.finrank_mono hle1).trans ?_
      rw [vectorSpan_pair_rev]
      simpa using finrank_span_le_card (R := ℝ) ({q - y} : Set (Space n))
    have h0' : Module.finrank ℝ (X (ka T) τ 0) = n - 1 := by omega
    refine ⟨⟨h0', by omega⟩, Submodule.eq_of_le_of_finrank_eq hle ?_⟩
    rw [hrk0, h0', ker_finrank (hW0 p)]
  by_cases hall : Module.finrank ℝ (X (ka T) τ 0) = n - 1 ∧ Module.finrank ℝ (X (ka T) τ 1) = 1
  swap
  · rw [if_neg fun h => hall ⟨h 0, h 1⟩]
    exact Finset.sum_eq_zero fun p _ => if_neg fun h => hall (key p h).1
  rw [if_pos (by intro i; fin_cases i; exacts [hall.1, hall.2])]
  obtain ⟨θ, t0, t1, t2, t3, j, hj, hjy⟩ :=
    type_cell hT hg τ (by convert hcell) hn hinj hall.1 hall.2 hne0
  have hmax : ∀ s : T 0, (⟨0, s⟩ : Ix T) ∈ τ → ∀ z ∈ convexHull ℝ (T 0 : Set (Space n)),
      dl θ z ≤ dl θ (s : Space n) := by
    intro s hs z hz
    have hsub : (T 0 : Set (Space n)) ⊆ {z | dl θ z ≤ dl θ (s : Space n)} := fun z hz =>
      t2 s hs ⟨z, Finset.mem_coe.1 hz⟩
    exact convexHull_min hsub (convex_halfSpace_le (dl θ).isLinear _) hz
  obtain ⟨s, hs⟩ := hne0
  obtain ⟨L, hL, hmem⟩ := hP θ t0 ⟨dl θ (s : Space n), hmax s hs, ⟨s, mem_hullT T 0 s, rfl⟩, by
    rw [direction_affineSpan]
    have e : vectorSpan ℝ {x ∈ convexHull ℝ (T 0 : Set (Space n)) |
        dot θ x = dl θ (s : Space n)} = LinearMap.ker (dl θ) := by
      apply le_antisymm
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        show dl θ (x - y) = 0
        rw [map_sub, sub_eq_zero]
        exact hx.2.trans hy.2.symm
      · rw [← t1]
        exact range_le_span T τ 0 _ (fun s' hs' => ⟨mem_hullT T 0 s',
          le_antisymm (hmax s hs _ (mem_hullT T 0 s')) (hmax s' hs' _ (mem_hullT T 0 s))⟩)
          s ⟨mem_hullT T 0 s, rfl⟩
    rw [e, ker_finrank t0]⟩
  obtain ⟨k, hk⟩ := hpar ⟨L, hL⟩ θ hmem
  obtain ⟨b, lam, hlam, hb⟩ := smul_pos_unit hu ⟨L, hL⟩ k (by rintro rfl; exact t0 (by rw [hk, zero_smul]))
  have hθ : θ = lam • W (⟨L, hL⟩, b) := hk.trans hb
  set p : E × Bool := (⟨L, hL⟩, b) with hp
  have hθd : ∀ x, dl θ x = lam * dl (W p) x := fun x => by rw [hθ, dl_smul]
  have hle : ∀ i : T 1, (⟨1, i⟩ : Ix T) ∈ τ → g i ≤ dl θ (y - i) := fun i hi => by
    have := t3 i hi ⟨y, hg.mem⟩
    rw [hg.zero] at this
    rw [map_sub]; linarith
  have aux : ∀ i i' : T 1, (⟨1, i⟩ : Ix T) ∈ τ → (⟨1, i'⟩ : Ix T) ∈ τ → (i : Space n) ≠ y →
      (i' : Space n) ≠ y → ¬ dl θ (y - i') < dl θ (y - i) := by
    intro i i' hi hi' hy hy' hlt
    have h1 := le_antisymm (t3 i hi i') (t3 i' hi' i)
    have h2 := hle i' hi'
    have h3 := hg.pos i' i'.2 hy'
    have h4 := hg.slope (W p) ⟨p, rfl⟩ i i.2 i' i'.2 hy hy'
      ((mul_pos_iff_of_pos_left hlam).1 (by rw [← hθd]; linarith))
      (lt_of_mul_lt_mul_left (by rw [← hθd, ← hθd]; exact hlt) hlam.le)
    have h5 := mul_lt_mul_of_pos_left h4 hlam
    have h6 : g i * dl θ (y - i') < g i' * dl θ (y - i) := by rw [hθd, hθd]; linarith
    have h7 : g i = g i' + (dl θ (y - i) - dl θ (y - i')) := by
      rw [map_sub, map_sub]; linarith
    rw [h7] at h6
    nlinarith
  have hyτ : (⟨1, ⟨y, hg.mem⟩⟩ : Ix T) ∈ τ := by
    by_contra hcon
    have hall1 : ∀ i : T 1, (⟨1, i⟩ : Ix T) ∈ τ → i = j := by
      intro i hi
      have hiy : (i : Space n) ≠ y := by
        intro h; apply hcon
        have : i = ⟨y, hg.mem⟩ := Subtype.ext h
        rw [← this]; exact hi
      have h1 := le_antisymm (not_lt.1 (aux i j hi hj hiy hjy)) (not_lt.1 (aux j i hj hi hjy hiy))
      have h2 := le_antisymm (t3 i hi j) (t3 j hj i)
      rw [map_sub, map_sub] at h1
      exact Subtype.ext (hg.inj i i.2 j j.2 hiy hjy (by linarith))
    obtain ⟨d, hd0, -⟩ := finrank_eq_one_iff'.1 hall.2
    apply hd0
    apply Subtype.ext
    funext ⟨i, s⟩
    by_cases hs : (⟨i, s⟩ : Ix T) ∈ τ ∧ i = 1
    · obtain ⟨hs, rfl⟩ := hs
      have hsum := X_sum T τ 1 d
      rw [Finset.sum_eq_single s (fun s' _ hs' => d.2.1 _ fun h => hs'
        ((hall1 s' h.1).trans (hall1 s hs).symm)) (fun h => absurd (Finset.mem_univ _) h)] at hsum
      exact hsum
    · exact d.2.1 _ hs
  have hbest : ∀ i : T 1, (⟨1, i⟩ : Ix T) ∈ τ → (i : Space n) ≠ y → Best T y g (W p) lam i := by
    intro i hi hiy
    have h1 := t3 _ hyτ i
    rw [hg.zero] at h1
    refine ⟨hlam, i.2, hiy, ?_, fun q' hq' => ?_⟩
    · rw [← hθd]; refine le_antisymm ?_ (hle i hi)
      rw [map_sub]; linarith
    · have h2 := t3 _ hyτ ⟨q', hq'⟩
      rw [hg.zero] at h2
      rw [← hθd, map_sub]; linarith
  have hgood : ∃ lam q, Best T y g (W p) lam q ∧ In2 T y (W p) q τ := by
    refine ⟨lam, j, hbest j hj hjy, fun s hs => ⟨mem_hullT T 0 s, fun z hz => ?_⟩, fun s hs => ?_⟩
    · have := hmax s hs z hz
      rw [hθd, hθd] at this
      exact le_of_mul_le_mul_left this hlam
    · by_cases h : (s : Space n) = y
      · exact Or.inl h
      · exact Or.inr ((hbest s hs h).eq_of hg ⟨p, rfl⟩ (hbest j hj hjy))
  rw [Finset.sum_eq_single p]
  · exact if_pos hgood
  · rintro ⟨L', b'⟩ _ hne2
    refine if_neg fun h => hne2 ?_
    have hk1 := (key p hgood).2.symm.trans (key (L', b') h).2
    obtain ⟨c, hc⟩ := par_of_ker (hW1 p) hk1
    have hLL : (⟨L, hL⟩ : E) = L' := by
      apply hne
      cases b <;> cases b'
      · exact ⟨c, by have : c • -u _ = -u L' := hc; rw [smul_neg] at this; exact neg_injective this⟩
      · exact ⟨-c, by have : c • -u _ = u L' := hc; rw [smul_neg] at this; rw [neg_smul]; exact this⟩
      · exact ⟨-c, by have : c • u _ = -u L' := hc; rw [neg_smul, this, neg_neg]⟩
      · exact ⟨c, hc⟩
    subst hLL
    have hbb : b' = b := by
      by_contra hbb
      obtain ⟨lam', q', hb', -, hi'⟩ := h
      have e1 : (j : Space n) = q' := (hi' j hj).resolve_left hjy
      have h1 := hb'.pos hg
      rw [← e1] at h1
      have h2 := (hbest j hj hjy).pos hg
      have h3 : ∀ x : Space n, dl (-u ⟨L, hL⟩) x = -dl (u ⟨L, hL⟩) x := fun x => by
        rw [← neg_one_smul ℝ (u _), dl_smul]; ring
      cases b <;> cases b'
      · exact hbb rfl
      · have h1 : 0 < dl (u ⟨L, hL⟩) (y - j) := h1
        have h2 : 0 < dl (-u ⟨L, hL⟩) (y - j) := h2
        rw [h3] at h2; linarith
      · have h1 : 0 < dl (-u ⟨L, hL⟩) (y - j) := h1
        have h2 : 0 < dl (u ⟨L, hL⟩) (y - j) := h2
        rw [h3] at h1; linarith
      · exact hbb rfl
    rw [hbb]
  · intro h; exact absurd (Finset.mem_univ _) h

noncomputable def HH (S : Finset (Space n)) (hS : S.Nonempty) (y w : Space n) : ℝ :=
  S.sup' hS fun q => dl w (y - q)

lemma HH_shift (S : Finset (Space n)) (hS : S.Nonempty) (y w : Space n) :
    HH S hS y w = dl w y + HH S hS 0 w := by
  have e : ∀ q, dl w (y - q) = dl w y + dl w (0 - q) := fun q => by
    rw [map_sub, map_sub, map_zero]; ring
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun q hq => ?_
    rw [e]
    exact add_le_add le_rfl (Finset.le_sup' (fun q => dl w (0 - q)) hq)
  · rw [← le_sub_iff_add_le']
    refine Finset.sup'_le _ _ fun q hq => ?_
    rw [le_sub_iff_add_le', ← e]
    exact Finset.le_sup' (fun q => dl w (y - q)) hq

lemma pairing (hT : ∀ i, (T i).Nonempty) (E : Lines n) (hE : spanningLines E) (hn : 0 < n)
    (P : Polytope n) (hP : supportedBy E P) (hPT : convexHull ℝ (T 0 : Set (Space n)) = P.val)
    (u : E → Space n) (hu : unitConormals E u) (y : Space n) (hy : y ∈ T 1) :
    scalarProduct [(n - 1, P.val), (1, convexHull ℝ (T 1 : Set (Space n)))] =
      ∑ L : E, (facetMass P.val (u L) * HH (T 1) (hT 1) y (u L) +
        facetMass P.val (-u L) * HH (T 1) (hT 1) y (-u L)) := by
  classical
  have hu1 : ∀ L, dl (u L) (u L) = 1 := fun L => (hu L).2
  have hu0 : ∀ L, u L ≠ 0 := fun L h => by
    have := hu1 L; rw [h, map_zero] at this; exact zero_ne_one this
  have hpar : ∀ L : E, ∀ v ∈ L.1, ∃ k : ℝ, v = k • u L := by
    intro L v hv
    have h0 : (⟨u L, (hu L).1⟩ : L.1) ≠ 0 := fun h => hu0 L (congrArg Subtype.val h)
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1 (hE.1 L.1 L.2) ⟨v, hv⟩
    exact ⟨r, (congrArg Subtype.val hr).symm⟩
  have hinj : ∀ L M : E, (∃ c : ℝ, c • u L = u M) → L = M := by
    rintro L M ⟨c, hc⟩
    apply Subtype.ext
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · intro v hv
      obtain ⟨k, rfl⟩ := hpar M v hv
      rw [← hc]
      exact L.1.smul_mem _ (L.1.smul_mem _ (hu L).1)
    · rw [hE.1 L.1 L.2, hE.1 M.1 M.2]
  set W : E × Bool → Space n := fun p => if p.2 then u p.1 else -u p.1 with hW
  have hW1 : ∀ p, dl (W p) (W p) = 1 := by
    rintro ⟨L, b⟩
    cases b
    · show dl (-u L) (-u L) = 1
      rw [← neg_one_smul ℝ (u L), dl_smul, map_smul, hu1]; norm_num
    · exact hu1 L
  obtain ⟨g, hg⟩ := exists_good T (range W) (finite_range W) y hy
  have hl : [((n - 1, P.val) : Factor n), (1, convexHull ℝ (T 1 : Set (Space n)))] =
      List.ofFn fun i : Fin (1+1) => (((![n-1, 1] : Fin (1+1) → ℕ) i,
        convexHull ℝ (T i : Set (Space n))) : Factor n) := by
    rw [← hPT]; rfl
  have hR : ∑ L : E, (facetMass P.val (u L) * HH (T 1) (hT 1) y (u L) +
        facetMass P.val (-u L) * HH (T 1) (hT 1) y (-u L)) =
      ∑ p : E × Bool, facetMass P.val (W p) * HH (T 1) (hT 1) y (W p) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Fintype.sum_bool]; rfl
  have hp : ∀ p : E × Bool, facetMass P.val (W p) * HH (T 1) (hT 1) y (W p) =
      ∑ τ ∈ Finset.univ.filter (fun τ => Cell (ka T) (ww T) (cg T g) τ),
        (volume (U (ka T) (ww T) τ 1)).toReal *
        if ∃ lam q, Best T y g (W p) lam q ∧ In2 T y (W p) q τ then (1:ℝ) else 0 := by
    intro p
    by_cases h : ∃ q ∈ T 1, 0 < dl (W p) (y - q)
    · obtain ⟨lam, q, hb⟩ := exists_best hg h
      have hH : HH (T 1) (hT 1) y (W p) = dl (W p) (y - q) :=
        le_antisymm (Finset.sup'_le _ _ fun q' hq' => hb.max hg ⟨p, rfl⟩ q' hq')
          (Finset.le_sup' (fun q => dl (W p) (y - q)) hb.mem)
      rw [hH, ← hPT, normal_term hT hg ⟨p, rfl⟩ (hW1 p) hb, ← Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h : In2 T y (W p) q τ
      · rw [if_pos h, if_pos ⟨lam, q, hb, h⟩, mul_one]
      · rw [if_neg h, if_neg, mul_zero]
        rintro ⟨lam', q', hb', h'⟩
        rw [hb'.eq_of hg ⟨p, rfl⟩ hb] at h'
        exact h h'
    · have hH : HH (T 1) (hT 1) y (W p) = 0 := by
        push Not at h
        refine le_antisymm (Finset.sup'_le _ _ h) ?_
        have : dl (W p) (y - y) ≤ HH (T 1) (hT 1) y (W p) :=
          Finset.le_sup' (fun q => dl (W p) (y - q)) hy
        rwa [sub_self, map_zero] at this
      rw [hH, mul_zero]
      refine (Finset.sum_eq_zero fun τ _ => ?_).symm
      rw [if_neg, mul_zero]
      rintro ⟨lam', q', hb', -⟩
      exact h ⟨q', hb'.mem, hb'.pos hg⟩
  rw [hl, sp_cells T hT (![n-1, 1]) (cg T g), hR, Finset.sum_congr rfl fun p _ => hp p,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [← Finset.mul_sum]
  by_cases hv : volume (U (ka T) (ww T) τ 1) = 0
  · rw [hv]; simp
  congr 1
  symm
  refine count2 hT E hn (fun v hv0 hv1 => ?_) u hu1 hpar hinj y g hg τ (Finset.mem_filter.1 hτ).2 hv
  refine hP v ⟨hv0, ?_⟩
  rw [← hPT]; exact hv1

end Mink

lemma mass_empty {n : ℕ} (w : Space n) : facetMass (∅ : Set (Space n)) w = 0 := by
  simp [facetMass]

lemma balance {n : ℕ} (hn : 3 ≤ n) (E : Lines n) (hE : spanningLines E) (u : E → Space n)
    (hu : unitConormals E u) (P : Polytope n) (hP : supportedBy E P) :
    ∑ L : E, (facetMass P.val (u L) - facetMass P.val (-u L)) • u L = 0 := by
  classical
  obtain ⟨S, hS⟩ := P.2
  by_cases hSe : S.Nonempty
  swap
  · have : P.val = ∅ := by rw [← hS, Finset.not_nonempty_iff_eq_empty.1 hSe]; simp
    simp [this, mass_empty]
  set v := ∑ L : E, (facetMass P.val (u L) - facetMass P.val (-u L)) • u L with hv
  apply dl_self_zero
  let T : Fin (1+1) → Finset (Space n) := Fin.cons S fun _ => {v, 0}
  have hT : ∀ i, (T i).Nonempty := by
    intro i; fin_cases i
    · exact hSe
    · exact ⟨v, Finset.mem_insert_self _ _⟩
  have a := pairing (T := T) hT E hE (by omega) P hP hS u hu v (Finset.mem_insert_self _ _)
  have b := pairing (T := T) hT E hE (by omega) P hP hS u hu 0
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [a, ← sub_eq_zero, ← Finset.sum_sub_distrib] at b
  rw [← b]
  nth_rewrite 1 [hv]
  rw [dl_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [HH_shift _ _ v (u L), HH_shift _ _ v (-u L), dl_smul, ← neg_one_smul ℝ (u L), dl_smul]
  ring

lemma mink {n : ℕ} (hn : 3 ≤ n) (E : Lines n) (hE : spanningLines E) (u : E → Space n)
    (hu : unitConormals E u) (Q : Polytope n) : ∃ h h' : E → ℝ, ∀ P : Polytope n, supportedBy E P →
      scalarProduct [(n - 1, P.val), (1, Q.val)] =
        ∑ L : E, (facetMass P.val (u L) * h L + facetMass P.val (-u L) * h' L) := by
  classical
  obtain ⟨R, hR⟩ := Q.2
  have hz : ∀ A B : Finset (Space n), (A = ∅ ∨ B = ∅) →
      scalarProduct [(n - 1, convexHull ℝ (A : Set (Space n))),
        (1, convexHull ℝ (B : Set (Space n)))] = 0 := by
    intro A B hAB
    have hl : [((n - 1, convexHull ℝ (A : Set (Space n))) : Factor n),
        (1, convexHull ℝ (B : Set (Space n)))] =
      List.ofFn fun i : Fin (1+1) => (((![n-1, 1] : Fin (1+1) → ℕ) i,
        convexHull ℝ (((![A, B] : Fin (1+1) → Finset (Space n)) i : Finset (Space n)) :
          Set (Space n))) : Factor n) := rfl
    rw [hl, sp_eq, S_ofFn]
    refine Finset.sum_eq_zero fun t _ => ?_
    rcases hAB with rfl | rfl
    · rw [rtv_ofFn, Set.univ_pi_eq_empty (i := 0) (by simp)]; simp
    · rw [rtv_ofFn, Set.univ_pi_eq_empty (i := 1) (by simp)]; simp
  by_cases hRe : R.Nonempty
  swap
  · refine ⟨0, 0, fun P _ => ?_⟩
    obtain ⟨S, hS⟩ := P.2
    rw [← hR, ← hS, hz S R (Or.inr (Finset.not_nonempty_iff_eq_empty.1 hRe))]; simp
  obtain ⟨y, hy⟩ := hRe
  refine ⟨fun L => HH R ⟨y, hy⟩ y (u L), fun L => HH R ⟨y, hy⟩ y (-u L), fun P hP => ?_⟩
  obtain ⟨S, hS⟩ := P.2
  by_cases hSe : S.Nonempty
  swap
  · have h1 : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hSe
    have : P.val = ∅ := by rw [← hS, h1]; simp
    have h2 := hz S R (Or.inl h1)
    rw [hS, hR] at h2
    rw [h2, this]; simp [mass_empty]
  let T : Fin (1+1) → Finset (Space n) := Fin.cons S fun _ => R
  have hT : ∀ i, (T i).Nonempty := by
    intro i; fin_cases i
    · exact hSe
    · exact ⟨y, hy⟩
  have a := pairing (T := T) hT E hE (by omega) P hP hS u hu y hy
  rw [← hR]
  exact a
end OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H3

theorem result : OMA.R_arxiv_2504_16678_R1_H3_R1_H3_R1.H3 := by
  intro n hn E hE u hu
  exact ⟨fun P hP => OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H3.balance hn E hE u hu P hP,
    fun Q => OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H3.mink hn E hE u hu Q⟩

end Child2

namespace Child3

/-!
# Finite Alexandrov-Fenchel inequality for `|det|`, with equality case

Credit: @bigdegenenergy

The inequality is proved by the Bochner method, by induction on the number of slots with a
positive weight. The planar base case is the kernel `-|t - t'|`. In the equality case a null
vector is a null vector of every planar form, and a descent on flats shows that it is zero.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H4

open OMA.S_arxiv_2504_16678

def rows {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => u (f i)
noncomputable def rowMap {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Space n →ₗ[ℝ] ℝ where
  toFun v := (M.updateRow i v).det
  map_add' v w := Matrix.det_updateRow_add M i v w
  map_smul' r v := by simpa using Matrix.det_updateRow_smul M i r v
/-! ### The kernel `|t - t'|` -/

/-- The kernel `min (t i) (t j) - a` is positive semidefinite, and its null vectors have zero sum
on every level set of `t`. -/
lemma min_kernel {ι : Type} (H t : ι → ℝ) (S : Finset ι) : ∀ a : ℝ, (∀ i ∈ S, a ≤ t i) →
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - a) ∧
    ((∀ i ∈ S, a < t i) → ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - a) = 0 →
      ∀ s, ∑ i ∈ S with t i = s, H i = 0) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    intro a ha
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image t hne
    set b := t i₀ with hb
    set S' := S.filter (fun i => b < t i) with hS'
    have hss : S' ⊂ S := by
      refine Finset.filter_ssubset.2 ⟨i₀, hi₀, by simp [hb]⟩
    have hsplit : ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - a) =
        ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - b) + (b - a) * (∑ i ∈ S, H i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hzero : ∀ i ∈ S, i ∉ S' → t i = b := fun i hi hi' => by
      have h1 := hmin i hi
      have h2 : ¬ b < t i := fun h => hi' (Finset.mem_filter.2 ⟨hi, h⟩)
      exact le_antisymm (not_lt.1 h2) h1
    have hred : ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - b) =
        ∑ i ∈ S', ∑ j ∈ S', H i * H j * (min (t i) (t j) - b) := by
      symm
      rw [← Finset.sum_subset hss.1 (fun i hi hi' => ?_)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        refine Finset.sum_subset hss.1 fun j hj hj' => ?_
        rw [hzero j hj hj', min_eq_right (hmin i (hss.1 hi))]; ring
      · refine Finset.sum_eq_zero fun j hj => ?_
        rw [hzero i hi hi', min_eq_left (hmin j hj)]; ring
    obtain ⟨hn, hz⟩ := ih S' hss b (fun i hi => (Finset.mem_filter.1 hi).2.le)
    have hab : a ≤ b := ha i₀ hi₀
    have hsq : 0 ≤ (b - a) * (∑ i ∈ S, H i) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    rw [hsplit, hred]
    refine ⟨by linarith, fun hlt h0 s => ?_⟩
    have hab' : 0 < b - a := by linarith [hlt i₀ hi₀]
    have hS0 : ∑ i ∈ S, H i = 0 := by
      have : (b - a) * (∑ i ∈ S, H i) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left hab'.ne')
    have hcl := hz (fun i hi => (Finset.mem_filter.1 hi).2) (by linarith)
    have hsum' : ∑ i ∈ S', H i = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := S') (t := S'.image t) (g := t)
        (fun i hi => Finset.mem_image_of_mem t hi)]
      exact Finset.sum_eq_zero fun s _ => hcl s
    by_cases hs : s = b
    · subst hs
      have h1 := Finset.sum_filter_add_sum_filter_not S (fun i => t i = b) H
      have h2 : S.filter (fun i => ¬ t i = b) = S' := by
        refine Finset.filter_congr fun i hi => ?_
        exact ⟨fun h => lt_of_le_of_ne (hmin i hi) (Ne.symm h), fun h => h.ne'⟩
      rw [h2, hsum', hS0, add_zero] at h1
      exact h1
    · rw [← hcl s]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [hS', Finset.mem_filter]
      constructor
      · rintro ⟨hi, rfl⟩
        exact ⟨⟨hi, lt_of_le_of_ne (hmin i hi) (Ne.symm hs)⟩, rfl⟩
      · rintro ⟨⟨hi, -⟩, h⟩
        exact ⟨hi, h⟩

/-- `-|t i - t j|` is positive semidefinite on vectors of sum zero. -/
lemma abs_kernel {ι : Type} [Fintype ι] (H t : ι → ℝ) (hH : ∑ i, H i = 0) :
    0 ≤ -∑ i, ∑ j, H i * H j * |t i - t j| ∧
    (-∑ i, ∑ j, H i * H j * |t i - t j| = 0 → ∀ s, ∑ i with t i = s, H i = 0) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, ∀ i, a < t i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨0, fun i => h.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min t
      exact ⟨t i - 1, fun j => by linarith [hi j]⟩
  have key : -∑ i, ∑ j, H i * H j * |t i - t j| =
      2 * ∑ i, ∑ j, H i * H j * (min (t i) (t j) - a) := by
    have h1 : ∀ i j, H i * H j * |t i - t j| = H i * (t i - a) * H j + H i * (H j * (t j - a)) -
        2 * (H i * H j * (min (t i) (t j) - a)) := by
      intro i j
      rcases le_total (t i) (t j) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hH,
      ← Finset.sum_mul, mul_zero, zero_mul, Finset.sum_const_zero]
    ring
  obtain ⟨h1, h2⟩ := min_kernel H t Finset.univ a (fun i _ => (ha i).le)
  rw [key]
  exact ⟨by linarith, fun h s => h2 (fun i _ => ha i) (by linarith) s⟩

/-- The determinant with first rows `v`, `w` and the other rows `u ∘ p`. -/
noncomputable def phi {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι)
    (v w : Space (m + 2)) : ℝ :=
  Matrix.det (Matrix.of (Fin.cons v (Fin.cons w (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
    Fin (m + 2) → Space (m + 2)))

lemma phi_right {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v : Space (m + 2)) :
    ∃ L : Space (m + 2) →ₗ[ℝ] ℝ, ∀ w, phi u p v w = L w := by
  refine ⟨rowMap (Matrix.of (Fin.cons v (Fin.cons 0 (fun k => u (p k)) :
    Fin (m + 1) → Space (m + 2)) : Fin (m + 2) → Space (m + 2))) 1, fun w => ?_⟩
  show Matrix.det _ = Matrix.det _
  congr 1
  ext a b
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
  · simp [Matrix.updateRow_apply]
  · simp [Matrix.updateRow_apply]
  · have : (a.succ.succ : Fin (m + 2)) ≠ 1 := by
      intro h; exact Fin.succ_ne_zero a (Fin.succ_injective _ (by simpa using h))
    simp [Matrix.updateRow_apply, this]

lemma phi_self {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v : Space (m + 2)) :
    phi u p v v = 0 :=
  Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by simp) (by
    funext b
    simp only [Matrix.of_apply]
    rw [← Fin.succ_zero_eq_one]; simp)

lemma phi_mem {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v : Space (m + 2))
    (k : Fin m) : phi u p v (u (p k)) = 0 := by
  refine Matrix.det_zero_of_row_eq (i := 1) (j := k.succ.succ) ?_ ?_
  · intro h; exact Fin.succ_ne_zero k (Fin.succ_injective _ (by simpa using h.symm))
  · funext b
    simp only [Matrix.of_apply]
    rw [← Fin.succ_zero_eq_one]; simp

lemma phi_swap {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v w : Space (m + 2)) :
    phi u p v w = - phi u p w v := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  have : (Matrix.of (Fin.cons v (Fin.cons w (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
      Fin (m + 2) → Space (m + 2))) =
      (Matrix.of (Fin.cons w (Fin.cons v (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
      Fin (m + 2) → Space (m + 2))).submatrix (Equiv.swap 0 1) id := by
    ext a b
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
    · rw [Matrix.submatrix_apply, Equiv.swap_apply_left, ← Fin.succ_zero_eq_one]; simp
    · rw [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Equiv.swap_apply_right,
        ← Fin.succ_zero_eq_one]; simp
    · rw [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
      · simp
      · intro h; exact Fin.succ_ne_zero a (Fin.succ_injective _ (by simpa using h))
  unfold phi
  rw [this, Matrix.det_permute, Equiv.Perm.sign_swap h01]; simp

lemma phi_indep {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v w : Space (m + 2)) :
    phi u p v w ≠ 0 ↔ LinearIndependent ℝ
      (Fin.cons v (Fin.cons w (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
        Fin (m + 2) → Space (m + 2)) := by
  unfold phi
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  rfl

/-- Plücker relation. -/
lemma phi_plucker {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι)
    (ξ η v w : Space (m + 2)) (h : phi u p ξ η ≠ 0) :
    phi u p ξ η * phi u p v w = phi u p v η * phi u p ξ w - phi u p ξ v * phi u p w η := by
  have hli := (phi_indep u p ξ η).1 h
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hv : v ∈ Submodule.span ℝ (Set.range
      (Fin.cons ξ (Fin.cons η (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
        Fin (m + 2) → Space (m + 2))) := by rw [htop]; trivial
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hr
  simp only [Fin.cons_zero, Fin.cons_succ] at hr
  have hlin : ∀ y, phi u p v y = r 0 * phi u p ξ y + r (Fin.succ 0) * phi u p η y := by
    intro y
    obtain ⟨L, hL⟩ := phi_right u p y
    have h1 : L v = r 0 * L ξ + r (Fin.succ 0) * L η := by
      rw [← hr, map_add, map_add, map_smul, map_smul, map_sum]
      have : ∑ k : Fin m, L (r k.succ.succ • u (p k)) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [map_smul, ← hL, phi_mem, smul_zero]
      rw [this, add_zero]; rfl
    rw [phi_swap, phi_swap u p ξ, phi_swap u p η, hL, hL, hL, h1]; ring
  have h2 := hlin w
  have h3 := hlin η
  have h4 := hlin ξ
  rw [phi_self] at h3 h4
  rw [phi_swap u p η ξ] at h4
  rw [phi_swap u p ξ v, h4, h3, h2, phi_swap u p w η]; ring

lemma sum_cons2 {m : ℕ} {ι : Type} [Fintype ι] (G : (Fin (m + 2) → ι) → ℝ) :
    ∑ f, G f = ∑ p : Fin m → ι, ∑ i, ∑ j, G (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 2) => ι)).sum_comp, Fintype.sum_prod_type]
  have : ∀ i : ι, ∑ f' : Fin (m + 1) → ι, G (Fin.cons i f') =
      ∑ p : Fin m → ι, ∑ j, G (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι)) := by
    intro i
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ι)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    rfl
  calc _ = ∑ i : ι, ∑ f' : Fin (m + 1) → ι, G (Fin.cons i f') := rfl
    _ = _ := by rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]

/-! ### Symmetric forms -/

noncomputable def BF {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * y j * M i j

lemma BF_comm {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (hM : ∀ i j, M i j = M j i) (x y : ι → ℝ) :
    BF M x y = BF M y x := by
  unfold BF
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hM]; ring

lemma BF_line {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (x y z : ι → ℝ) (s : ℝ) :
    BF M (fun i => x i + s * y i) z = BF M x z + s * BF M y z := by
  unfold BF
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma BF_line_sq {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (hM : ∀ i j, M i j = M j i)
    (x y : ι → ℝ) (s : ℝ) :
    BF M (fun i => x i + s * y i) (fun i => x i + s * y i) =
      BF M x x + 2 * s * BF M x y + s ^ 2 * BF M y y := by
  rw [BF_line, BF_comm M hM x, BF_comm M hM y, BF_line, BF_line, BF_comm M hM y x]; ring

lemma BF_nonneg {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (h0 : ∀ i j, 0 ≤ M i j) (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) : 0 ≤ BF M x y :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hx i) (hy j)) (h0 i j)

lemma BF_zero {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (h0 : ∀ i j, 0 ≤ M i j) (x y : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (h : BF M x y = 0) : ∀ i j, M i j = 0 := by
  intro i j
  have hn : ∀ i j, 0 ≤ x i * y j * M i j := fun i j =>
    mul_nonneg (mul_nonneg (hx i).le (hy j).le) (h0 i j)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn i j).1 h i
    (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hn i j).1 h1 j (Finset.mem_univ j)
  exact (mul_eq_zero.1 h2).resolve_left (mul_pos (hx i) (hy j)).ne'

/-- `M` is nonpositive on the orthogonal complement of every positive vector. -/
def Hyp {ι : Type} [Fintype ι] (M : ι → ι → ℝ) : Prop :=
  ∀ y : ι → ℝ, (∀ i, 0 < y i) → ∀ x, BF M x y = 0 → BF M x x ≤ 0

lemma hyp_of_functional {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (hM : ∀ i j, M i j = M j i)
    (h0 : ∀ i j, 0 ≤ M i j) (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i)
    (h : ∀ x, ∑ i, x i * α i = 0 → BF M x x ≤ 0) : Hyp M := by
  intro y hy x hxy
  by_cases hℓ : ∑ i, y i * α i = 0
  · apply h
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hy i).le (hα i)).1 hℓ
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [(mul_eq_zero.1 (this i hi)).resolve_left (hy i).ne', mul_zero]
  · set s := -(∑ i, x i * α i) / ∑ i, y i * α i with hs
    have h1 := h (fun i => x i + s * y i) (by
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hs]; field_simp; ring)
    rw [BF_line_sq M hM, hxy] at h1
    have h2 := mul_nonneg (sq_nonneg s) (BF_nonneg M h0 y y (fun i => (hy i).le) fun i => (hy i).le)
    linarith

lemma hyp_kernel {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (hM : ∀ i j, M i j = M j i)
    (h0 : ∀ i j, 0 ≤ M i j) (h : Hyp M) (y : ι → ℝ) (hy : ∀ i, 0 < y i) (x : ι → ℝ)
    (hxy : BF M x y = 0) (hxx : BF M x x = 0) (z : ι → ℝ) : BF M x z = 0 := by
  by_cases hyy : BF M y y = 0
  · have := BF_zero M h0 y y hy hy hyy
    simp [BF, this]
  set s := -(BF M z y) / BF M y y with hs
  set w : ι → ℝ := fun i => z i + s * y i with hw
  have hwy : BF M w y = 0 := by
    rw [hw, BF_line, hs]; field_simp; ring
  have hxw : BF M x w = BF M x z := by
    rw [BF_comm M hM, hw, BF_line, BF_comm M hM y x, hxy, BF_comm M hM z x]; ring
  have key : ∀ a : ℝ, 2 * a * BF M x w + a ^ 2 * BF M w w ≤ 0 := by
    intro a
    have h1 := h y hy (fun i => x i + a * w i) (by rw [BF_line, hxy, hwy]; ring)
    rw [BF_line_sq M hM, hxx] at h1
    linarith
  rw [← hxw]
  have hww : BF M w w ≤ 0 := h y hy w hwy
  by_contra hne
  have hpos : 0 < BF M x w ^ 2 := by positivity
  have h1 := key (BF M x w / (1 - BF M w w))
  have hd : 0 < 1 - BF M w w := by linarith
  have h2 : 2 * (BF M x w / (1 - BF M w w)) * BF M x w +
      (BF M x w / (1 - BF M w w)) ^ 2 * BF M w w =
      BF M x w ^ 2 * (2 - BF M w w) / (1 - BF M w w) ^ 2 := by
    field_simp; ring
  rw [h2] at h1
  have : 0 < BF M x w ^ 2 * (2 - BF M w w) / (1 - BF M w w) ^ 2 := by
    apply div_pos (mul_pos hpos (by linarith)) (by positivity)
  linarith

/-- Spectral step of the Bochner method. -/
lemma bochner {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (hM : ∀ i j, M i j = M j i)
    (h0 : ∀ i j, 0 ≤ M i j) (p : ι → ℝ) (hp : ∀ i, 0 < p i) (D : ι → ℝ)
    (hD : ∀ i, D i = ∑ j, M i j * p j)
    (hB : ∀ x, BF M x x ≤ ∑ i, p i * (∑ j, M i j * x j) ^ 2 / D i)
    (hconn : ∀ i j, D i ≠ 0 → D j ≠ 0 → ∃ k, M i k ≠ 0 ∧ M j k ≠ 0) :
    ∀ x, ∑ i, x i * D i = 0 → BF M x x ≤ 0 := by
  classical
  have hD0 : ∀ i, 0 ≤ D i := fun i => by
    rw [hD]; exact Finset.sum_nonneg fun j _ => mul_nonneg (h0 i j) (hp j).le
  have hDz : ∀ i, D i = 0 → ∀ j, M i j = 0 := by
    intro i hi j
    rw [hD] at hi
    have := (Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => mul_nonneg (h0 i j) (hp j).le).1 hi j (Finset.mem_univ j)
    exact (mul_eq_zero.1 this).resolve_right (hp j).ne'
  set s : ι → ℝ := fun i => Real.sqrt (D i / p i) with hs
  have hs2 : ∀ i, s i * s i = D i / p i := fun i =>
    Real.mul_self_sqrt (div_nonneg (hD0 i) (hp i).le)
  have hsz : ∀ i, s i = 0 ↔ D i = 0 := by
    intro i
    rw [← mul_self_eq_zero, hs2, div_eq_zero_iff]
    exact ⟨fun h => h.resolve_right (hp i).ne', Or.inl⟩
  have hMs : ∀ i j, M i j = s i * (M i j / (s i * s j)) * s j := by
    intro i j
    by_cases hi : s i = 0
    · rw [hDz i ((hsz i).1 hi) j]; simp
    by_cases hj : s j = 0
    · rw [hM, hDz j ((hsz j).1 hj) i]; simp
    field_simp
  set N : Matrix ι ι ℝ := Matrix.of fun i j => M i j / (s i * s j) with hN
  have hNsymm : N.IsHermitian := by
    ext i j
    simp only [hN, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [hM j i, mul_comm (s j)]
  -- the form of `N` at `v` is the form of `M` at `v / s`
  have hNform : ∀ v : ι → ℝ, ∑ i, v i * (N.mulVec v) i = BF M (fun i => v i / s i) (fun i => v i / s i) := by
    intro v
    unfold BF
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hN, Matrix.of_apply]
    rw [div_mul_div_comm]; ring
  have hNv : ∀ (v : ι → ℝ) i, ∑ j, M i j * (v j / s j) = s i * (N.mulVec v) i := by
    intro v i
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hN, Matrix.of_apply]
    by_cases hi : s i = 0
    · rw [hDz i ((hsz i).1 hi) j]; simp
    field_simp
  -- eigenvalues
  set b := hNsymm.eigenvectorBasis with hb
  set lam := hNsymm.eigenvalues with hlam
  have heig : ∀ a i, (N.mulVec (fun j => b a j)) i = lam a * b a i := by
    intro a i
    have := congrFun (hNsymm.mulVec_eigenvectorBasis a) i
    simpa using this
  have hnorm : ∀ a, ∑ i, b a i * b a i = 1 := by
    intro a
    have h := b.orthonormal.1 a
    have h2 : inner ℝ (b a) (b a) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h]; norm_num
    rw [PiLp.inner_apply] at h2
    simp only [← sq]; simpa using h2
  have hval : ∀ a, BF M (fun i => b a i / s i) (fun i => b a i / s i) = lam a := by
    intro a
    rw [← hNform (fun i => b a i)]
    simp only [heig]
    calc ∑ i, b a i * (lam a * b a i) = lam a * ∑ i, b a i * b a i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = lam a := by rw [hnorm, mul_one]
  have hsq : ∀ a, lam a ≤ lam a ^ 2 := by
    intro a
    have h1 := hB (fun i => b a i / s i)
    rw [hval] at h1
    refine h1.trans ?_
    calc ∑ i, p i * (∑ j, M i j * (b a j / s j)) ^ 2 / D i
        ≤ ∑ i, lam a ^ 2 * (b a i * b a i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hNv (fun j => b a j) i, heig]
          by_cases hi : D i = 0
          · rw [hi, div_zero]; exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
          · have h3 : p i * (s i * (lam a * b a i)) ^ 2 / D i =
                (s i * s i) * p i / D i * (lam a ^ 2 * (b a i * b a i)) := by ring
            rw [h3, hs2, div_mul_cancel₀ _ (hp i).ne', div_self hi, one_mul]
      _ = lam a ^ 2 := by rw [← Finset.mul_sum, hnorm, mul_one]
  -- Perron identity
  have hperron : ∀ x : ι → ℝ, ∑ i, D i / p i * x i ^ 2 - BF M x x =
      (1 / 2) * ∑ i, ∑ j, M i j * (p i * p j) * (x i / p i - x j / p j) ^ 2 := by
    intro x
    have e1 : ∑ i, D i / p i * x i ^ 2 = ∑ i, ∑ j, M i j * (p j / p i) * x i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hD, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ i, ∑ j, M i j * (p j / p i) * x i ^ 2 =
        ∑ i, ∑ j, M i j * (p i / p j) * x j ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hM]
    have e3 : ∑ i, ∑ j, M i j * (p i * p j) * (x i / p i - x j / p j) ^ 2 =
        ∑ i, ∑ j, M i j * (p j / p i) * x i ^ 2 + ∑ i, ∑ j, M i j * (p i / p j) * x j ^ 2 -
          2 * BF M x x := by
      unfold BF
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have := (hp i).ne'; have := (hp j).ne'
      field_simp
      ring
    rw [e3, ← e2, ← e1]; ring
  have hDx : ∀ a, ∑ i, D i / p i * (b a i / s i) ^ 2 ≤ 1 := by
    intro a
    rw [← hnorm a]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : s i = 0
    · rw [hi]; simpa using mul_self_nonneg (b a i)
    · rw [← hs2]; apply le_of_eq; field_simp
  have hterm : ∀ (x : ι → ℝ) i j, 0 ≤ M i j * (p i * p j) * (x i / p i - x j / p j) ^ 2 := fun x i j =>
    mul_nonneg (mul_nonneg (h0 i j) (mul_pos (hp i) (hp j)).le) (sq_nonneg _)
  -- an eigenvector of positive eigenvalue is proportional to `s * p`
  have hpar : ∀ a, 0 < lam a → ∃ r : ℝ, ∀ i, b a i = r * (s i * p i) := by
    intro a ha
    have h1 : 1 ≤ lam a := by nlinarith [hsq a]
    set x : ι → ℝ := fun i => b a i / s i with hx
    have h2 := hperron x
    have h3 : 0 ≤ ∑ i, ∑ j, M i j * (p i * p j) * (x i / p i - x j / p j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm x i j
    have h4 : ∑ i, ∑ j, M i j * (p i * p j) * (x i / p i - x j / p j) ^ 2 = 0 := by
      have h5 := hDx a
      have h6 : BF M x x = lam a := hval a
      have h7 : ∑ i, D i / p i * x i ^ 2 ≤ 1 := h5
      linarith
    have h5 : ∀ i j, M i j ≠ 0 → x i / p i = x j / p j := by
      intro i j hij
      have h6 := (Finset.sum_eq_zero_iff_of_nonneg
        fun i _ => Finset.sum_nonneg fun j _ => hterm x i j).1 h4 i (Finset.mem_univ i)
      have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm x i j).1 h6 j (Finset.mem_univ j)
      have h8 := (mul_eq_zero.1 h7).resolve_left
        (mul_ne_zero hij (mul_pos (hp i) (hp j)).ne')
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h8)
    have hbz : ∀ i, s i = 0 → b a i = 0 := by
      intro i hi
      have h6 := heig a i
      have h7 : (N.mulVec (fun j => b a j)) i = 0 := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [hN, Matrix.of_apply, hi, zero_mul, div_zero]
      rw [h7] at h6
      exact (mul_eq_zero.1 h6.symm).resolve_left ha.ne'
    by_cases hex : ∃ i₀, D i₀ ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨x i₀ / p i₀, fun i => ?_⟩
      by_cases hi : s i = 0
      · rw [hbz i hi, hi]; ring
      · obtain ⟨k, hk1, hk2⟩ := hconn i₀ i hi₀ fun h => hi ((hsz i).2 h)
        rw [h5 i₀ k hk1, ← h5 i k hk2]
        have := (hp i).ne'
        simp only [hx]; field_simp
    · push Not at hex
      exact ⟨0, fun i => by rw [hbz i ((hsz i).2 (hex i))]; ring⟩
  intro x hx
  set v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => s i * x i) with hv
  have hvi : ∀ i, v i = s i * x i := fun i => rfl
  have hform : BF M x x = ∑ i, v i * (N.mulVec (fun j => v j)) i := by
    unfold BF
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hN, Matrix.of_apply, hvi]
    conv_lhs => rw [hMs i j]
    ring
  have hinner : ∀ w y : EuclideanSpace ℝ ι, inner ℝ w y = ∑ i, w i * y i := by
    intro w y
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  set Nv : EuclideanSpace ℝ ι := WithLp.toLp 2 (N.mulVec (fun j => v j)) with hNvdef
  have hexp : BF M x x = ∑ a, lam a * (inner ℝ v (b a)) ^ 2 := by
    have h1 : BF M x x = inner ℝ v Nv := by rw [hform, hinner]
    rw [h1, ← b.sum_inner_mul_inner v Nv]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : inner ℝ (b a) Nv = lam a * inner ℝ v (b a) := by
      rw [hinner, hinner, Finset.mul_sum]
      calc ∑ i, b a i * Nv i = ∑ i, ∑ j, b a i * (N i j * v j) :=
            Finset.sum_congr rfl fun i _ => by
              show b a i * (N.mulVec (fun j => v j)) i = _
              rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        _ = ∑ j, v j * (N.mulVec (fun i => b a i)) j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have : N i j = N j i := by simpa using (hNsymm.apply i j).symm
            rw [this]; ring
        _ = _ := Finset.sum_congr rfl fun j _ => by rw [heig]; ring
    rw [h2]; ring
  rw [hexp]
  refine Finset.sum_nonpos fun a _ => ?_
  rcases le_or_gt (lam a) 0 with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
  · obtain ⟨r, hr⟩ := hpar a h
    have : inner ℝ v (b a) = 0 := by
      rw [hinner]
      calc ∑ i, v i * b a i = r * ∑ i, x i * D i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hvi, hr]
            have h3 := hs2 i
            rw [eq_div_iff (hp i).ne'] at h3
            rw [← h3]; ring
        _ = 0 := by rw [hx, mul_zero]
    rw [this]; simp

/-! ### Mixed `|det|` forms -/

/-- Entries of the mixed form with weights `c` on the last `m` slots. -/
noncomputable def Mx {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2)) (c : Fin m → ι → ℝ)
    (i j : ι) : ℝ :=
  ∑ p : Fin m → ι, |phi u p (u i) (u j)| * ∏ k, c k (p k)

lemma Mx_comm {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2)) (c : Fin m → ι → ℝ)
    (i j : ι) : Mx u c i j = Mx u c j i :=
  Finset.sum_congr rfl fun p _ => by rw [phi_swap, abs_neg]

lemma Mx_nonneg {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2)) (c : Fin m → ι → ℝ)
    (hc : ∀ k i, 0 ≤ c k i) (i j : ι) : 0 ≤ Mx u c i j :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun k _ => hc k _)

lemma prod_update_single {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (c : Fin m → ι → ℝ)
    (k₀ : Fin m) (a : ι) (p : Fin m → ι) :
    ∏ k, Function.update c k₀ (Pi.single a 1) k (p k) =
      if p k₀ = a then ∏ k ∈ Finset.univ.erase k₀, c k (p k) else 0 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
  have h : ∏ k ∈ Finset.univ.erase k₀, Function.update c k₀ (Pi.single a 1) k (p k) =
      ∏ k ∈ Finset.univ.erase k₀, c k (p k) :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [h, Function.update_self, Pi.single_apply]
  split_ifs <;> simp

/-- Expansion along a slot. -/
lemma Mx_expand {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Space (m + 2))
    (c : Fin m → ι → ℝ) (k₀ : Fin m) (i j : ι) :
    Mx u c i j = ∑ a, c k₀ a * Mx u (Function.update c k₀ (Pi.single a 1)) i j := by
  unfold Mx
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [prod_update_single]
  rw [Finset.sum_eq_single (p k₀)]
  · rw [if_pos rfl, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]; ring
  · intro a _ ha; rw [if_neg (Ne.symm ha)]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exchange of the second row with a later row. -/
lemma phi_exchange {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (k₀ : Fin m)
    (a : ι) (v : Space (m + 2)) :
    phi u (Function.update p k₀ a) v (u (p k₀)) = - phi u p v (u a) := by
  have hne : (1 : Fin (m + 2)) ≠ k₀.succ.succ := by
    intro h; exact Fin.succ_ne_zero k₀ (Fin.succ_injective _ (by simpa using h.symm))
  have : (Matrix.of (Fin.cons v (Fin.cons (u (p k₀)) (fun k => u (Function.update p k₀ a k)) :
      Fin (m + 1) → Space (m + 2)) : Fin (m + 2) → Space (m + 2))) =
      (Matrix.of (Fin.cons v (Fin.cons (u a) (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
      Fin (m + 2) → Space (m + 2))).submatrix (Equiv.swap 1 k₀.succ.succ) id := by
    ext x y
    refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x
    · rw [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne (by simp)
        (Fin.succ_ne_zero _).symm]; simp
    · rw [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Equiv.swap_apply_left,
        ← Fin.succ_zero_eq_one]; simp
    · by_cases hx : x = k₀
      · subst hx
        rw [Matrix.submatrix_apply, Equiv.swap_apply_right, ← Fin.succ_zero_eq_one]; simp
      · rw [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne]
        · simp [Function.update_of_ne hx]
        · intro h; exact Fin.succ_ne_zero x (Fin.succ_injective _ (by simpa using h))
        · intro h; exact hx (Fin.succ_injective _ (Fin.succ_injective _ h))
  unfold phi
  rw [this, Matrix.det_permute, Equiv.Perm.sign_swap hne]; simp

/-- The second slot and slot `k₀` can be exchanged. -/
lemma Mx_slot {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Space (m + 2))
    (c : Fin m → ι → ℝ) (k₀ : Fin m) (i a : ι) :
    ∑ j, Mx u (Function.update c k₀ (Pi.single a 1)) i j * c k₀ j = Mx u c i a := by
  unfold Mx
  simp only [prod_update_single, Finset.sum_mul]
  rw [← Fintype.sum_prod_type' (f := fun (j : ι) (p : Fin m → ι) => |phi u p (u i) (u j)| *
    (if p k₀ = a then ∏ k ∈ Finset.univ.erase k₀, c k (p k) else 0) * c k₀ j)]
  symm
  refine Finset.sum_of_injOn (fun p => (p k₀, Function.update p k₀ a)) ?_ ?_ ?_ ?_
  · intro p _ p' _ h
    simp only [Prod.mk.injEq] at h
    funext k
    by_cases hk : k = k₀
    · rw [hk]; exact h.1
    · have := congrFun h.2 k
      rwa [Function.update_of_ne hk, Function.update_of_ne hk] at this
  · intro p _; simp
  · rintro ⟨j, p⟩ _ hnot
    have : p k₀ ≠ a := by
      intro h
      apply hnot
      refine ⟨Function.update p k₀ j, by simp, ?_⟩
      simp [← h]
    simp [this]
  · intro p _
    simp only [Function.update_self, if_true]
    rw [phi_exchange, abs_neg, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
    have : ∏ k ∈ Finset.univ.erase k₀, c k (Function.update p k₀ a k) =
        ∏ k ∈ Finset.univ.erase k₀, c k (p k) :=
      Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [this]; ring

/-- Slots in `S` carry positive weights. The other slots carry a point mass. -/
def Good {m : ℕ} {ι : Type} [DecidableEq ι] (c : Fin m → ι → ℝ) (S : Finset (Fin m)) : Prop :=
  (∀ k ∈ S, ∀ i, 0 < c k i) ∧ ∀ k ∉ S, ∃ a, c k = Pi.single a 1

lemma Good.nonneg {m : ℕ} {ι : Type} [DecidableEq ι] {c : Fin m → ι → ℝ} {S : Finset (Fin m)}
    (h : Good c S) (k : Fin m) (i : ι) : 0 ≤ c k i := by
  by_cases hk : k ∈ S
  · exact (h.1 k hk i).le
  · obtain ⟨a, ha⟩ := h.2 k hk
    rw [ha, Pi.single_apply]; split_ifs <;> norm_num

lemma Good.update {m : ℕ} {ι : Type} [DecidableEq ι] {c : Fin m → ι → ℝ} {S : Finset (Fin m)}
    {k₀ : Fin m} (hk₀ : k₀ ∉ S) (h : Good c (insert k₀ S)) (a : ι) :
    Good (Function.update c k₀ (Pi.single a 1)) S := by
  refine ⟨fun k hk i => ?_, fun k hk => ?_⟩
  · have hne : k ≠ k₀ := fun h => hk₀ (h ▸ hk)
    rw [Function.update_of_ne hne]
    exact h.1 k (Finset.mem_insert_of_mem hk) i
  · by_cases hne : k = k₀
    · subst hne; exact ⟨a, Function.update_self _ _ _⟩
    · rw [Function.update_of_ne hne]
      exact h.2 k fun h' => (Finset.mem_insert.1 h').elim hne hk

lemma Mx_ne_zero {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2)) (c : Fin m → ι → ℝ)
    (hc : ∀ k i, 0 ≤ c k i) (i j : ι) :
    Mx u c i j ≠ 0 ↔ ∃ p : Fin m → ι, phi u p (u i) (u j) ≠ 0 ∧ ∀ k, c k (p k) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨p, abs_ne_zero.1 (left_ne_zero_of_mul hp), fun k =>
      Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hp) k (Finset.mem_univ k)⟩
  · rintro ⟨p, h1, h2⟩
    refine (Finset.sum_pos' (fun p _ => mul_nonneg (abs_nonneg _)
      (Finset.prod_nonneg fun k _ => hc k _)) ⟨p, Finset.mem_univ p, ?_⟩).ne'
    exact mul_pos (abs_pos.2 h1) (Finset.prod_pos fun k _ => lt_of_le_of_ne (hc k _) (h2 k).symm)

/-- Exchange step for bases. -/
lemma extend_row {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Space (m + 2))
    (c : Fin m → ι → ℝ) (S : Finset (Fin m)) (h : Good c S) (i j : ι) (p : Fin m → ι)
    (hp : phi u p (u i) (u j) ≠ 0) (hcp : ∀ k, c k (p k) ≠ 0) (l : ι)
    (Z : Submodule ℝ (Space (m + 2))) (hi : u i ∈ Z) (hZ : ∀ k ∉ S, u (p k) ∈ Z) (hl : u l ∉ Z) :
    Mx u c i l ≠ 0 := by
  rw [Mx_ne_zero u c h.nonneg]
  have hli := (phi_indep u p (u i) (u j)).1 hp
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hv : u l ∈ Submodule.span ℝ (Set.range
      (Fin.cons (u i) (Fin.cons (u j) (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
        Fin (m + 2) → Space (m + 2))) := by rw [htop]; trivial
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hr
  simp only [Fin.cons_zero, Fin.cons_succ] at hr
  by_cases hb : r (Fin.succ 0) = 0
  · obtain ⟨k₁, hk₁S, hk₁⟩ : ∃ k ∈ S, r k.succ.succ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hl
      rw [← hr, hb, zero_smul, zero_add]
      refine Z.add_mem (Z.smul_mem _ hi) (Z.sum_mem fun k _ => ?_)
      by_cases hk : k ∈ S
      · rw [hcon k hk, zero_smul]; exact Z.zero_mem
      · exact Z.smul_mem _ (hZ k hk)
    refine ⟨Function.update p k₁ j, ?_, fun k => ?_⟩
    · obtain ⟨L, hL⟩ := phi_right u (Function.update p k₁ j) (u i)
      have h1 : ∀ k, k ≠ k₁ → L (u (p k)) = 0 := by
        intro k hk
        have := phi_mem u (Function.update p k₁ j) (u i) k
        rwa [Function.update_of_ne hk, hL] at this
      have h2 : L (u l) = r k₁.succ.succ * L (u (p k₁)) := by
        rw [← hr, hb, zero_smul, zero_add, map_add, map_smul, ← hL (u i), phi_self, smul_zero,
          zero_add, map_sum, Finset.sum_eq_single k₁]
        · rw [map_smul]; rfl
        · intro k _ hk; rw [map_smul, h1 k hk, smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, h2, ← hL, phi_exchange]
      exact mul_ne_zero hk₁ (neg_ne_zero.2 hp)
    · by_cases hk : k = k₁
      · subst hk; exact (h.1 k hk₁S _).ne'
      · rw [Function.update_of_ne hk]; exact hcp k
  · refine ⟨p, ?_, hcp⟩
    obtain ⟨L, hL⟩ := phi_right u p (u i)
    have h2 : L (u l) = r (Fin.succ 0) * L (u j) := by
      rw [← hr, map_add, map_add, map_smul, map_smul, ← hL (u i), phi_self, smul_zero, zero_add,
        map_sum, Finset.sum_eq_zero, add_zero]
      · rfl
      · intro k _; rw [map_smul, ← hL, phi_mem, smul_zero]
    rw [hL, h2, ← hL]
    exact mul_ne_zero hb hp

lemma exists_notMem {m : ℕ} {ι : Type} (u : ι → Space (m + 2))
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (W : Submodule ℝ (Space (m + 2)))
    (hW : Module.finrank ℝ W < m + 2) : ∃ i, u i ∉ W := by
  by_contra hcon
  push Not at hcon
  have h1 : (⊤ : Submodule ℝ (Space (m + 2))) ≤ W := by
    rw [← hsp, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hcon i
  rw [top_le_iff.1 h1, finrank_top, Module.finrank_fin_fun] at hW
  exact lt_irrefl _ hW

/-- Planar case: all slots carry point masses. -/
lemma planar_hyp {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2)) (q : Fin m → ι) :
    Hyp (fun i j => |phi u q (u i) (u j)|) := by
  classical
  have hsymm : ∀ i j, |phi u q (u i) (u j)| = |phi u q (u j) (u i)| := fun i j => by
    rw [phi_swap, abs_neg]
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Space (m + 2), ∀ i j, phi u q (u i) (u j) ≠ 0 → phi u q ξ (u j) ≠ 0 := by
    obtain ⟨ξ, hξ⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
      (fun x : {x : ι × ι // phi u q (u x.1) (u x.2) ≠ 0} =>
        (phi_right u q (u x.1.2)).choose)
      (fun x => ⟨u x.1.1, by
        rw [← (phi_right u q (u x.1.2)).choose_spec, phi_swap]; exact neg_ne_zero.2 x.2⟩)
    refine ⟨ξ, fun i j h => ?_⟩
    have := hξ ⟨(i, j), h⟩
    rw [← (phi_right u q (u j)).choose_spec] at this
    rw [phi_swap]; exact neg_ne_zero.2 this
  refine hyp_of_functional _ hsymm (fun i j => abs_nonneg _) (fun i => |phi u q ξ (u i)|)
    (fun i => abs_nonneg _) fun x hx => ?_
  by_cases hall : ∀ j, phi u q ξ (u j) = 0
  · have : ∀ i j, phi u q (u i) (u j) = 0 := fun i j => by
      by_contra h; exact hξ i j h (hall j)
    simp [BF, this]
  push Not at hall
  obtain ⟨j₀, hj₀⟩ := hall
  set A : ι → ℝ := fun i => phi u q ξ (u i) with hA
  set t : ι → ℝ := fun i => phi u q (u i) (u j₀) / (A i * A j₀) with ht
  have hphi : ∀ i j, |phi u q (u i) (u j)| = |A i| * |A j| * |t i - t j| := by
    intro i j
    by_cases hi : A i = 0
    · have : phi u q (u i) (u j) = 0 := by
        by_contra h
        refine hξ j i ?_ hi
        rw [phi_swap]; exact neg_ne_zero.2 h
      rw [this, hi]; simp
    by_cases hj : A j = 0
    · have : phi u q (u i) (u j) = 0 := by
        by_contra h; exact hξ i j h hj
      rw [this, hj]; simp
    have h1 := phi_plucker u q ξ (u j₀) (u i) (u j) hj₀
    have h2 : A j₀ * (A i * A j * (t i - t j)) =
        phi u q (u i) (u j₀) * A j - A i * phi u q (u j) (u j₀) := by
      simp only [ht]
      have : A j₀ ≠ 0 := hj₀
      field_simp
    rw [mul_left_cancel₀ hj₀ (h1.trans h2.symm), abs_mul, abs_mul]
  have h := (abs_kernel (fun i => x i * |A i|) t hx).1
  have : BF (fun i j => |phi u q (u i) (u j)|) x x =
      ∑ i, ∑ j, x i * |A i| * (x j * |A j|) * |t i - t j| := by
    unfold BF
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    show x i * x j * |phi u q (u i) (u j)| = _
    rw [hphi]; ring
  rw [this]; linarith

lemma BF_expand {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Space (m + 2))
    (c : Fin m → ι → ℝ) (k₀ : Fin m) (x y : ι → ℝ) :
    BF (Mx u c) x y =
      ∑ a, c k₀ a * BF (Mx u (Function.update c k₀ (Pi.single a 1))) x y := by
  unfold BF
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
  symm
  rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Eq.symm ?_
  rw [Finset.sum_comm]
  have : ∀ i j, x i * y j * Mx u c i j =
      ∑ a, c k₀ a * (x i * y j * Mx u (Function.update c k₀ (Pi.single a 1)) i j) := by
    intro i j
    rw [Mx_expand u c k₀ i j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [this]
  calc _ = ∑ i, ∑ a, ∑ j, c k₀ a * (x i * y j * Mx u (Function.update c k₀ (Pi.single a 1)) i j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The mixed form is hyperbolic. -/
lemma mixed_hyp {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Space (m + 2))
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (S : Finset (Fin m)) :
    ∀ c : Fin m → ι → ℝ, Good c S → Hyp (Mx u c) := by
  induction S using Finset.induction_on with
  | empty =>
    intro c hc
    choose q hq using fun k => hc.2 k (Finset.notMem_empty k)
    have : Mx u c = fun i j => |phi u q (u i) (u j)| := by
      funext i j
      unfold Mx
      rw [Finset.sum_eq_single q]
      · simp [hq]
      · intro p _ hp
        obtain ⟨k, hk⟩ := Function.ne_iff.1 hp
        rw [Finset.prod_eq_zero (Finset.mem_univ k), mul_zero]
        rw [hq, Pi.single_apply, if_neg hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this]; exact planar_hyp u q
  | insert k₀ S hk₀ ih =>
    intro c hc
    set T : ι → ι → ι → ℝ := fun a => Mx u (Function.update c k₀ (Pi.single a 1)) with hT
    have hTg := fun a => hc.update hk₀ a
    have hTh : ∀ a, Hyp (T a) := fun a => ih _ (hTg a)
    have hTc : ∀ a i j, T a i j = T a j i := fun a => Mx_comm u _
    have hT0 : ∀ a i j, 0 ≤ T a i j := fun a => Mx_nonneg u _ (hTg a).nonneg
    set p : ι → ℝ := c k₀ with hpdef
    have hp : ∀ i, 0 < p i := hc.1 k₀ (Finset.mem_insert_self _ _)
    have hMc := Mx_comm u c
    have hM0 := Mx_nonneg u c hc.nonneg
    set D : ι → ℝ := fun i => ∑ j, Mx u c i j * p j with hD
    have hslot : ∀ (x : ι → ℝ) a, BF (T a) x p = ∑ j, Mx u c a j * x j := by
      intro x a
      unfold BF
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hMc a i, ← Mx_slot u c k₀ i a, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    refine hyp_of_functional _ hMc hM0 D
      (fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hM0 i j) (hp j).le) ?_
    refine bochner _ hMc hM0 p hp D (fun i => rfl) (fun x => ?_) (fun i i' hi hi' => ?_)
    · rw [BF_expand u c k₀ x x]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hp a).le
      show BF (T a) x x ≤ (∑ j, Mx u c a j * x j) ^ 2 / D a
      rw [← hslot x a]
      have hDa : D a = BF (T a) p p := (hslot p a).symm
      rw [hDa]
      by_cases hz : BF (T a) p p = 0
      · have := BF_zero _ (hT0 a) p p hp hp hz
        simp [BF, this]
      · have hpos : 0 < BF (T a) p p :=
          lt_of_le_of_ne (BF_nonneg _ (hT0 a) p p (fun i => (hp i).le) fun i => (hp i).le) (Ne.symm hz)
        have h1 := hTh a p hp (fun i => x i + (-(BF (T a) x p) / BF (T a) p p) * p i) (by
          rw [BF_line]; field_simp; ring)
        rw [BF_line_sq _ (hTc a)] at h1
        have h2 : BF (T a) x x + 2 * (-(BF (T a) x p) / BF (T a) p p) * BF (T a) x p +
            (-(BF (T a) x p) / BF (T a) p p) ^ 2 * BF (T a) p p =
            BF (T a) x x - BF (T a) x p ^ 2 / BF (T a) p p := by
          field_simp; ring
        rw [h2] at h1; linarith
    · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
      obtain ⟨j', -, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi'
      obtain ⟨f, hf, hfc⟩ := (Mx_ne_zero u c hc.nonneg i j).1 (left_ne_zero_of_mul hj)
      obtain ⟨f', hf', hfc'⟩ := (Mx_ne_zero u c hc.nonneg i' j').1 (left_ne_zero_of_mul hj')
      have hff : ∀ k ∉ insert k₀ S, f k = f' k := by
        intro k hk
        obtain ⟨a, ha⟩ := hc.2 k hk
        have h1 := hfc k
        have h2 := hfc' k
        rw [ha, Pi.single_apply] at h1 h2
        have h1' : f k = a := by by_contra h; simp [h] at h1
        have h2' : f' k = a := by by_contra h; simp [h] at h2
        rw [h1', h2']
      let G : Fin (m + 1) → Space (m + 2) :=
        Fin.cons (u i') (fun k => if k = k₀ then u i else u (f k))
      set Z : Submodule ℝ (Space (m + 2)) := Submodule.span ℝ (Set.range G) with hZ
      have hG : ∀ k, G k ∈ Z := fun k => Submodule.subset_span ⟨k, rfl⟩
      have hZfr : Module.finrank ℝ Z < m + 2 := by
        have := finrank_range_le_card (R := ℝ) G
        rw [Set.finrank, Fintype.card_fin] at this
        exact Nat.lt_succ_of_le this
      obtain ⟨l, hl⟩ := exists_notMem u hsp Z hZfr
      have hi'Z : u i' ∈ Z := by simpa [G] using hG 0
      have hiZ : u i ∈ Z := by simpa [G] using hG k₀.succ
      have hfZ : ∀ k ∉ insert k₀ S, u (f k) ∈ Z := by
        intro k hk
        have hne : k ≠ k₀ := fun h => hk (h ▸ Finset.mem_insert_self _ _)
        simpa [G, hne] using hG k.succ
      exact ⟨l, extend_row u c _ hc i j f hf hfc l Z hiZ hfZ hl,
        extend_row u c _ hc i' j' f' hf' hfc' l Z hi'Z (fun k hk => hff k hk ▸ hfZ k hk) hl⟩

/-- A null vector of a mixed form is a null vector of every planar form. -/
lemma mixed_kernel {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Space (m + 2))
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (x : ι → ℝ) (S : Finset (Fin m)) :
    ∀ c : Fin m → ι → ℝ, Good c S → (∀ z, BF (Mx u c) x z = 0) →
      ∀ q : Fin m → ι, (∀ k ∉ S, c k = Pi.single (q k) 1) →
        ∀ j, ∑ i, x i * |phi u q (u i) (u j)| = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro c hc hx q hq j
    have h := hx (Pi.single j 1)
    unfold BF at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, mul_one]
      congr 1
      unfold Mx
      rw [Finset.sum_eq_single q]
      · simp [hq]
      · intro p _ hp
        obtain ⟨k, hk⟩ := Function.ne_iff.1 hp
        rw [Finset.prod_eq_zero (Finset.mem_univ k), mul_zero]
        rw [hq k (Finset.notMem_empty k), Pi.single_apply, if_neg hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; rw [Pi.single_eq_of_ne hk]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  | insert k₀ S hk₀ ih =>
    intro c hc hx q hq j
    have hTg := fun a => hc.update hk₀ a
    have hTh := fun a => mixed_hyp u hsp S _ (hTg a)
    have hp : ∀ i, 0 < c k₀ i := hc.1 k₀ (Finset.mem_insert_self _ _)
    have h1 : ∀ a, BF (Mx u (Function.update c k₀ (Pi.single a 1))) x (c k₀) = 0 := by
      intro a
      rw [← hx (Pi.single a 1)]
      unfold BF
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : ∑ j, x i * (Pi.single a 1 : ι → ℝ) j * Mx u c i j = x i * Mx u c i a := by
        rw [Finset.sum_eq_single a (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; ring)
          (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one]
      rw [e, ← Mx_slot u c k₀ i a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∀ a, BF (Mx u (Function.update c k₀ (Pi.single a 1))) x x ≤ 0 := fun a =>
      hTh a (c k₀) hp x (h1 a)
    have h3 := hx x
    rw [BF_expand u c k₀] at h3
    have h4 := (Finset.sum_eq_zero_iff_of_nonpos fun a _ =>
      mul_nonpos_of_nonneg_of_nonpos (hp a).le (h2 a)).1 h3 (q k₀) (Finset.mem_univ _)
    have h5 := (mul_eq_zero.1 h4).resolve_left (hp _).ne'
    refine ih _ (hTg (q k₀)) (fun z => hyp_kernel _ (Mx_comm u _)
      (Mx_nonneg u _ (hTg (q k₀)).nonneg) (hTh (q k₀)) (c k₀) hp x (h1 _) h5 z) q
      (fun k hk => ?_) j
    by_cases hne : k = k₀
    · subst hne; exact Function.update_self _ _ _
    · rw [Function.update_of_ne hne]
      exact hq k fun h' => (Finset.mem_insert.1 h').elim hne hk

/-- Null vectors of all planar forms vanish: descent on flats. -/
lemma abs_descent {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2))
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (x : ι → ℝ)
    (hbase : ∀ (q : Fin m → ι) j, ∑ i, x i * |phi u q (u i) (u j)| = 0) :
    ∀ r : ℕ, r ≤ m + 1 → ∀ W : Submodule ℝ (Space (m + 2)),
      Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ W} = W →
      Module.finrank ℝ W + r = m + 2 → ∀ l : Space (m + 2) →ₗ[ℝ] ℝ,
      Module.finrank ℝ (Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ W ∧ l v = 0}) + 1 =
        Module.finrank ℝ W → ∀ T : Finset ι, (∀ i, i ∈ T ↔ u i ∈ W) →
      ∑ i ∈ T, x i * |l (u i)| = 0 := by
  classical
  intro r
  induction r with
  | zero =>
    intro _ W hW hfr l hl T hT
    obtain ⟨f, hf, hfs, hfl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
      {v | v ∈ Set.range u ∧ v ∈ W ∧ l v = 0}
    have hfr' : Module.finrank ℝ
        (Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ W ∧ l v = 0}) = m + 1 := by omega
    have hf' : ∀ k, ∃ i, u i = f k := fun k => (hf k).1
    choose q' hq' using hf'
    set q : Fin (m + 1) → ι := fun k => q' (Fin.cast hfr'.symm k) with hq
    have hqi : LinearIndependent ℝ (fun k => u (q k)) := by
      have hcomp : (fun k => u (q k)) = f ∘ Fin.cast hfr'.symm := by
        funext k; simp [hq, hq']
      rw [hcomp]; exact hfl.comp _ (Fin.cast_injective _)
    have hql : ∀ k, l (u (q k)) = 0 := fun k => by
      simp only [hq, hq']; exact (hf _).2.2
    have hWtop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_fin_fun]; omega)
    obtain ⟨i₁, hi₁⟩ := exists_notMem u hsp (Submodule.span ℝ (Set.range fun k => u (q k))) (by
      have := finrank_range_le_card (R := ℝ) (fun k => u (q k))
      rw [Set.finrank, Fintype.card_fin] at this
      exact Nat.lt_succ_of_le this)
    set p : Fin m → ι := fun k => q k.succ with hp
    have hqc : (Fin.cons (u (q 0)) (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) =
        fun k => u (q k) := by
      funext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp [hp]
    have hli : LinearIndependent ℝ (Fin.cons (u i₁) (fun k => u (q k)) :
        Fin (m + 2) → Space (m + 2)) := linearIndependent_finCons.2 ⟨hqi, hi₁⟩
    have hphi1 : phi u p (u i₁) (u (q 0)) ≠ 0 := by
      rw [phi_indep, hqc]; exact hli
    have htop := hli.span_eq_top_of_card_eq_finrank' (by simp)
    obtain ⟨L, hL⟩ := phi_right u p (u (q 0))
    have hL' : ∀ v, phi u p v (u (q 0)) = -L v := fun v => by rw [phi_swap, hL]
    have hLq : ∀ k, L (u (q k)) = 0 := by
      intro k
      rw [← hL]
      refine Fin.cases (phi_self u p _) (fun k => phi_mem u p _ k) k
    have hprop : ∀ v, L v * l (u i₁) = L (u i₁) * l v := by
      intro v
      have hv : v ∈ Submodule.span ℝ (Set.range (Fin.cons (u i₁) (fun k => u (q k)) :
        Fin (m + 2) → Space (m + 2))) := by rw [htop]; trivial
      obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
      rw [Fin.sum_univ_succ] at hr
      simp only [Fin.cons_zero, Fin.cons_succ] at hr
      have h1 : L v = r 0 * L (u i₁) := by
        rw [← hr, map_add, map_sum, map_smul, Finset.sum_eq_zero, add_zero]; · rfl
        intro k _; rw [map_smul, hLq, smul_zero]
      have h2 : l v = r 0 * l (u i₁) := by
        rw [← hr, map_add, map_sum, map_smul, Finset.sum_eq_zero, add_zero]; · rfl
        intro k _; rw [map_smul, hql, smul_zero]
      rw [h1, h2]; ring
    have hTu : T = Finset.univ := by ext i; simp [hT, hWtop]
    rw [hTu]
    have hLne : L (u i₁) ≠ 0 := by
      intro h; apply hphi1; rw [hL', h, neg_zero]
    have h1 : |L (u i₁)| * ∑ i, x i * |l (u i)| = |l (u i₁)| * ∑ i, x i * |phi u p (u i) (u (q 0))| := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : |L (u i)| * |l (u i₁)| = |L (u i₁)| * |l (u i)| := by
        rw [← abs_mul, ← abs_mul, hprop]
      rw [hL', abs_neg]
      linear_combination (-(x i)) * h2
    rw [hbase, mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (abs_ne_zero.2 hLne)
  | succ r ih =>
    intro hr V hV hfr μ hμ T hT
    set U := Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ V ∧ μ v = 0} with hU
    have hUV : U ≤ V := Submodule.span_le.2 fun v hv => hv.2.1
    have hUμ : ∀ v ∈ U, μ v = 0 := by
      have : U ≤ LinearMap.ker μ := Submodule.span_le.2 fun v hv => hv.2.2
      exact fun v hv => this hv
    obtain ⟨i₀, hi₀⟩ := exists_notMem u hsp V (by omega)
    set W := V ⊔ Submodule.span ℝ {u i₀} with hW
    have hVW : V ≤ W := le_sup_left
    have hi₀W : u i₀ ∈ W := (le_sup_right : _ ≤ W) (Submodule.mem_span_singleton_self _)
    have hWfr : Module.finrank ℝ W = Module.finrank ℝ V + 1 := by
      have h1 := Submodule.finrank_add_le_finrank_add_finrank V (Submodule.span ℝ {u i₀})
      have h2 : Module.finrank ℝ (Submodule.span ℝ {u i₀}) ≤ 1 := by
        simpa using finrank_span_le_card (R := ℝ) ({u i₀} : Set (Space (m + 2)))
      have h3 := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne hVW fun h => hi₀ (h ▸ hi₀W))
      have h1' : Module.finrank ℝ W ≤ Module.finrank ℝ V + Module.finrank ℝ (Submodule.span ℝ {u i₀}) := h1
      omega
    have hWspan : Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ W} = W := by
      apply le_antisymm
      · rw [Submodule.span_le]; exact fun v hv => hv.2
      · refine sup_le ?_ ?_
        · conv_lhs => rw [← hV]
          exact Submodule.span_mono fun v hv => ⟨hv.1, hVW hv.2⟩
        · rw [Submodule.span_singleton_le_iff_mem]
          exact Submodule.subset_span ⟨⟨i₀, rfl⟩, hi₀W⟩
    obtain ⟨B, hB0, hBV⟩ : ∃ B : Space (m + 2) →ₗ[ℝ] ℝ, B (u i₀) ≠ 0 ∧ ∀ v ∈ V, B v = 0 := by
      obtain ⟨B, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hi₀
      exact ⟨B, h1, fun v hv => h2 hv⟩
    have hBW : ∀ v ∈ W, B v = 0 → v ∈ V := by
      intro v hv hBv
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [map_add, hBV a ha, zero_add, map_smul, smul_eq_mul] at hBv
      rw [(mul_eq_zero.1 hBv).resolve_right hB0, zero_smul, add_zero]; exact ha
    obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset
      (Finset.univ.image fun k : ι => -μ (u k) / B (u k))
    set A : Space (m + 2) →ₗ[ℝ] ℝ := μ + ε • B with hA
    have hAv : ∀ v, A v = μ v + ε * B v := fun v => rfl
    have hAW : ∀ k, u k ∈ W → A (u k) = 0 → u k ∈ U := by
      intro k hk hAk
      rw [hAv] at hAk
      by_cases hBk : B (u k) = 0
      · rw [hBk, mul_zero, add_zero] at hAk
        exact Submodule.subset_span ⟨⟨k, rfl⟩, hBW _ hk hBk, hAk⟩
      · exfalso
        apply hε
        refine Finset.mem_image.2 ⟨k, Finset.mem_univ k, ?_⟩
        rw [div_eq_iff hBk]; linarith
    have hAU : ∀ v ∈ U, A v = 0 := fun v hv => by
      rw [hAv, hUμ v hv, hBV v (hUV hv)]; ring
    obtain ⟨k₀, hk₀V, hk₀μ⟩ : ∃ k, u k ∈ V ∧ μ (u k) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have : V ≤ U := by
        conv_lhs => rw [← hV]
        rw [Submodule.span_le]
        rintro _ ⟨⟨k, rfl⟩, hk⟩
        exact Submodule.subset_span ⟨⟨k, rfl⟩, hk, hcon k hk⟩
      have := Submodule.finrank_mono this
      omega
    have hAk₀ : A (u k₀) ≠ 0 := by rw [hAv, hBV _ hk₀V, mul_zero, add_zero]; exact hk₀μ
    have hAi₀ : A (u i₀) ≠ 0 := fun h => hi₀ (hUV (hAW i₀ hi₀W h))
    -- the claim one level up for the functional vanishing on `U` and `u j`
    have hup : ∀ j, u j ∈ W → A (u j) ≠ 0 →
        ∑ i with u i ∈ W, x i * |A (u j) * B (u i) - B (u j) * A (u i)| = 0 := by
      intro j hj hAj
      have hF : ∀ v, (A (u j) • B - B (u j) • A) v = A (u j) * B v - B (u j) * A v := fun v => rfl
      have := ih (by omega) W hWspan (by omega) (A (u j) • B - B (u j) • A) ?_
        (Finset.univ.filter fun i => u i ∈ W) (by simp)
      · simpa only [hF] using this
      set Y := Submodule.span ℝ
        {v | v ∈ Set.range u ∧ v ∈ W ∧ (A (u j) • B - B (u j) • A) v = 0} with hY
      have hUY : U ≤ Y := by
        rw [hU, Submodule.span_le]
        rintro v ⟨hv1, hv2, hv3⟩
        refine Submodule.subset_span ⟨hv1, hVW hv2, ?_⟩
        rw [hF, hAv v, hv3, hBV v hv2]; ring
      have hjY : u j ∈ Y := Submodule.subset_span ⟨⟨j, rfl⟩, hj, by rw [hF]; ring⟩
      have h1 := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne hUY fun h => hAj (hAU _ (h ▸ hjY)))
      have hYW : Y ≤ W := Submodule.span_le.2 fun v hv => hv.2.1
      have hYk : ∀ v ∈ Y, A (u j) * B v - B (u j) * A v = 0 := by
        have : Y ≤ LinearMap.ker (A (u j) • B - B (u j) • A) :=
          Submodule.span_le.2 fun v hv => hv.2.2
        exact fun v hv => this hv
      have h2 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hYW fun h => by
        have e1 := hYk (u k₀) (h ▸ hVW hk₀V)
        have e2 := hYk (u i₀) (h ▸ hi₀W)
        rw [hBV _ hk₀V, mul_zero, zero_sub, neg_eq_zero] at e1
        have e3 := (mul_eq_zero.1 e1).resolve_right hAk₀
        rw [e3, zero_mul, sub_zero] at e2
        exact (mul_ne_zero hAj hB0) e2)
      omega
    set t : ι → ℝ := fun k => B (u k) / A (u k) with ht
    set X : ι → ℝ := fun k => if u k ∈ W then x k * |A (u k)| else 0 with hX
    have hXz : ∀ k, ¬ (u k ∈ W ∧ A (u k) ≠ 0) → X k = 0 := by
      intro k hk
      simp only [hX]
      split_ifs with h
      · have : A (u k) = 0 := by by_contra h'; exact hk ⟨h, h'⟩
        rw [this]; simp
      · rfl
    have hFz : ∀ j, u j ∈ W → A (u j) ≠ 0 → ∑ k, X k * |t k - t j| = 0 := by
      intro j hj hAj
      have h1 := hup j hj hAj
      rw [Finset.sum_filter] at h1
      have h2 : |A (u j)| * ∑ k, X k * |t k - t j| = 0 := by
        rw [← h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : u k ∈ W
        · simp only [hX, if_pos hk]
          by_cases hAk : A (u k) = 0
          · have hUk := hAW k hk hAk
            rw [hAk, hBV _ (hUV hUk)]; simp
          · have h3 : A (u j) * B (u k) - B (u j) * A (u k) =
                A (u j) * A (u k) * (t k - t j) := by
              simp only [ht]; field_simp
            rw [h3, abs_mul, abs_mul]; ring
        · simp only [hX, if_neg hk]; ring
      exact (mul_eq_zero.1 h2).resolve_left (abs_ne_zero.2 hAj)
    set S : Finset ι := Finset.univ.filter fun k => u k ∈ W ∧ A (u k) ≠ 0 with hS
    have hSm : ∀ k, k ∈ S ↔ u k ∈ W ∧ A (u k) ≠ 0 := fun k => by simp [hS]
    have hi₀S : i₀ ∈ S := (hSm _).2 ⟨hi₀W, hAi₀⟩
    have hk₀S : k₀ ∈ S := (hSm _).2 ⟨hVW hk₀V, hAk₀⟩
    obtain ⟨a, haS, ha⟩ := S.exists_min_image t ⟨i₀, hi₀S⟩
    obtain ⟨b, hbS, hb⟩ := S.exists_max_image t ⟨i₀, hi₀S⟩
    have hti : t i₀ ≠ t k₀ := by
      simp only [ht]
      rw [hBV _ hk₀V, zero_div]
      exact div_ne_zero hB0 hAi₀
    have hab : t a < t b := by
      rcases lt_or_gt_of_ne hti with h | h
      · exact (ha _ hi₀S).trans_lt (h.trans_le (hb _ hk₀S))
      · exact (ha _ hk₀S).trans_lt (h.trans_le (hb _ hi₀S))
    have hXsum : ∑ k, X k = 0 := by
      have h1 := hFz a ((hSm a).1 haS).1 ((hSm a).1 haS).2
      have h2 := hFz b ((hSm b).1 hbS).1 ((hSm b).1 hbS).2
      have h3 : (∑ k, X k) * (t b - t a) = 0 := by
        rw [Finset.sum_mul, ← add_zero (0 : ℝ)]
        nth_rewrite 1 [← h1]
        rw [← h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ S
        · rw [abs_of_nonneg (by linarith [ha k hk]), abs_of_nonpos (by linarith [hb k hk])]; ring
        · rw [hXz k fun h => hk ((hSm k).2 h)]; ring
      exact (mul_eq_zero.1 h3).resolve_right (by linarith)
    have hquad : ∑ i, ∑ j, X i * X j * |t i - t j| = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : u j ∈ W ∧ A (u j) ≠ 0
      · have := hFz j hj.1 hj.2
        calc ∑ i, X i * X j * |t i - t j| = X j * ∑ i, X i * |t i - t j| := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [this, mul_zero]
      · exact Finset.sum_eq_zero fun i _ => by rw [hXz j hj]; ring
    have hcl := (abs_kernel X t hXsum).2 (by rw [hquad, neg_zero]) 0
    rw [← hcl]
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
    · intro k hk
      have hkV := (hT k).1 hk
      simp [ht, hBV _ hkV]
    · intro k hk
      rw [Finset.mem_sdiff, Finset.mem_filter, hT] at hk
      apply hXz
      rintro ⟨hkW, hAk⟩
      have : B (u k) / A (u k) = 0 := hk.1.2
      exact hk.2 (hBW _ hkW ((div_eq_zero_iff.1 this).resolve_right hAk))
    · intro k hk
      have hkV := (hT k).1 hk
      simp only [hX, if_pos (hVW hkV)]
      rw [hAv, hBV _ hkV, mul_zero, add_zero]

/-- The finite Alexandrov-Fenchel inequality with equality case. -/
lemma even_part (m : ℕ) (ι : Type) [Fintype ι] (u : ι → Space (m + 2))
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j])
    (hsp : Submodule.span ℝ (Set.range u) = ⊤)
    (c₀ : ι → ℝ) (c : Fin m → ι → ℝ) (hc₀ : ∀ i, 0 < c₀ i) (hc : ∀ k i, 0 < c k i) (e : ι → ℝ)
    (h0 : ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        (e (f 0) * (c₀ (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) = 0) :
      ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        (e (f 0) * (e (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) ≤ 0 ∧
      (∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        (e (f 0) * (e (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) = 0 → e = 0) := by
  classical
  have hBF : ∀ x y : ι → ℝ, ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        (x (f 0) * (y (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) = BF (Mx u c) x y := by
    intro x y
    rw [sum_cons2, Finset.sum_comm]
    unfold BF Mx
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hrow : rows u (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι)) =
        Matrix.of (Fin.cons (u i) (Fin.cons (u j) (fun k => u (p k)) :
          Fin (m + 1) → Space (m + 2)) : Fin (m + 2) → Space (m + 2)) := by
      ext a b
      refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a <;> simp [rows]
    have hd : (rows u (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι))).det = phi u p (u i) (u j) := by
      rw [hrow]; rfl
    have e1 : (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι) : Fin (m + 2) → ι) 1 = j := by
      rw [← Fin.succ_zero_eq_one]; simp
    rw [hd, e1]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  rw [hBF] at h0
  rw [hBF]
  have hgood : Good c Finset.univ := ⟨fun k _ => hc k, fun k hk => absurd (Finset.mem_univ k) hk⟩
  have hH := mixed_hyp u hsp Finset.univ c hgood
  refine ⟨hH c₀ hc₀ e h0, fun hz => ?_⟩
  have hker := hyp_kernel _ (Mx_comm u c) (Mx_nonneg u c hgood.nonneg) hH c₀ hc₀ e h0 hz
  have hbase : ∀ (q : Fin m → ι) j, ∑ i, e i * |phi u q (u i) (u j)| = 0 := fun q j =>
    mixed_kernel u hsp e Finset.univ c hgood hker q
      (fun k hk => absurd (Finset.mem_univ k) hk) j
  funext i
  have hne : u i ≠ 0 := by
    by_cases h : ∃ j, i ≠ j
    · obtain ⟨j, hj⟩ := h
      exact (hind i j hj).ne_zero 0
    · push Not at h
      intro h0
      have h1 : (⊤ : Submodule ℝ (Space (m + 2))) ≤ ⊥ := by
        rw [← hsp, Submodule.span_le]; rintro _ ⟨j, rfl⟩; rw [← h j, h0]; exact Submodule.zero_mem _
      have h2 := congrArg (fun W : Submodule ℝ (Space (m + 2)) => Module.finrank ℝ W) (le_bot_iff.1 h1)
      simp at h2
  obtain ⟨l, hl, -⟩ := Submodule.exists_le_ker_of_notMem
    (p := (⊥ : Submodule ℝ (Space (m + 2)))) (v := u i) (by simpa using hne)
  have hempty : Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ Submodule.span ℝ {u i} ∧ l v = 0} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro v ⟨-, hv, hlv⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [map_smul, smul_eq_mul] at hlv
    rw [(mul_eq_zero.1 hlv).resolve_right hl, zero_smul]
  have h := abs_descent u hsp e hbase (m + 1) le_rfl (Submodule.span ℝ {u i}) (by
      apply le_antisymm
      · rw [Submodule.span_le]; exact fun v hv => hv.2
      · exact Submodule.span_mono (by
          rintro _ rfl; exact ⟨⟨i, rfl⟩, Submodule.mem_span_singleton_self _⟩))
    (by rw [finrank_span_singleton hne]; omega) l
    (by rw [hempty, finrank_bot, finrank_span_singleton hne]) {i} (fun j => by
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl; exact Submodule.mem_span_singleton_self _
      · intro hj
        by_contra hne'
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hj
        exact ((LinearIndependent.pair_iff' hne).1 (hind i j (Ne.symm hne'))) r hr)
  rw [Finset.sum_singleton] at h
  exact (mul_eq_zero.1 h).resolve_right (abs_ne_zero.2 hl)

end OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H4

theorem result : OMA.R_arxiv_2504_16678_R1_H3_R1_H3_R1.H4 := by
  intro m ι _ u hind hsp c₀ c hc₀ hc e h0
  exact OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H4.even_part m ι u hind hsp c₀ c hc₀ hc e h0

end Child3

theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1.H3 :=
  OMA.R_arxiv_2504_16678_R1_H3_R1_H3_R1.main Child0.result Child1.result Child2.result Child3.result
