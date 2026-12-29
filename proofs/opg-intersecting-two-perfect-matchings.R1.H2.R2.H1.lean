import OMAReductions.R_opg_intersecting_two_perfect_matchings_R1_H2_R2

-- Step opg-intersecting-two-perfect-matchings.R1.H2.R2.H1: hypothesis H1 of reduction opg-intersecting-two-perfect-matchings.R1.H2.R2
-- Credit: @ebastos
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/mo-417378.lean (via LTS Wiki)

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Perfect matchings in finite multigraphs: basic definitions

To run Schrijver's induction (which shrinks vertex sets and therefore creates parallel edges),
we work with a fixed vertex type `V` and a fixed finite edge type `E`, together with

* an endpoint map `ends : E → Sym2 V`,
* an active vertex set `W : Finset V`,
* an active edge set `F : Finset E`.

All edges of `F` are required to be non-loops with endpoints in `W` (`Valid`).
Shrinking a vertex set then only changes `ends`, `W` and `F`, never the types.
-/


namespace MatchingPolytope.Multi

open Finset

variable {V E : Type*}

open Classical in
/-- The edges of `F` with exactly one endpoint in `S`. -/
noncomputable def gcut (ends : E → Sym2 V) (F : Finset E) (S : Finset V) : Finset E :=
  F.filter fun e => (∃ u ∈ ends e, u ∈ S) ∧ ∃ u ∈ ends e, u ∉ S

open Classical in
/-- The edges of `F` with both endpoints in `S`. -/
noncomputable def inside (ends : E → Sym2 V) (F : Finset E) (S : Finset V) : Finset E :=
  F.filter fun e => ∀ u ∈ ends e, u ∈ S

/-- Well-formedness: active edges are non-loops with active endpoints. -/
structure Valid (ends : E → Sym2 V) (W : Finset V) (F : Finset E) : Prop where
  sub : ∀ e ∈ F, ∀ u ∈ ends e, u ∈ W
  nodiag : ∀ e ∈ F, ¬ (ends e).IsDiag

/-- The perfect matching polytope (Edmonds' description) of the multigraph `(W, F)`. -/
def Poly (ends : E → Sym2 V) (W : Finset V) (F : Finset E) : Set (E → ℝ) :=
  {x | (∀ e, e ∉ F → x e = 0) ∧ (∀ e, 0 ≤ x e) ∧ (∀ v ∈ W, ∑ e ∈ gcut ends F {v}, x e = 1) ∧
    ∀ S ⊆ W, Odd S.card → 1 ≤ ∑ e ∈ gcut ends F S, x e}

/-- `M` is a perfect matching of `(W, F)`. -/
def IsPM (ends : E → Sym2 V) (W : Finset V) (F : Finset E) (M : Finset E) : Prop :=
  M ⊆ F ∧ ∀ v ∈ W, (gcut ends M {v}).card = 1

open Classical in
/-- Incidence vector of an edge set. -/
noncomputable def chi (M : Finset E) : E → ℝ := fun e => if e ∈ M then 1 else 0

/-- `x` is a convex combination of incidence vectors of edge sets satisfying `Q`. -/
def InHull [Fintype E] (Q : Finset E → Prop) (x : E → ℝ) : Prop :=
  ∃ w : Finset E → ℝ, (∀ M, 0 ≤ w M) ∧ (∀ M, w M ≠ 0 → Q M) ∧ ∑ M, w M = 1 ∧
    ∑ M, w M • chi M = x

open Classical in
/-- Restriction of a vector to an edge set (zero elsewhere). -/
noncomputable def restr (F : Finset E) (x : E → ℝ) : E → ℝ := fun e => if e ∈ F then x e else 0

/-- The kernel of the degree map, restricted to vectors supported on `F`. -/
def Ker (ends : E → Sym2 V) (W : Finset V) (F : Finset E) (d : E → ℝ) : Prop :=
  (∀ e, e ∉ F → d e = 0) ∧ ∀ v ∈ W, ∑ e ∈ gcut ends F {v}, d e = 0

/-! ### Endpoints -/

lemma exists_pair (z : Sym2 V) : ∃ a b, z = s(a, b) := by
  induction z using Sym2.ind with
  | h a b => exact ⟨a, b, rfl⟩

lemma mem_gcut_of_pair {ends : E → Sym2 V} {F : Finset E} {S : Finset V} {e : E} {a b : V}
    (h : ends e = s(a, b)) :
    e ∈ gcut ends F S ↔ e ∈ F ∧ (a ∈ S ∨ b ∈ S) ∧ (a ∉ S ∨ b ∉ S) := by
  simp [gcut, h]

lemma mem_inside_of_pair {ends : E → Sym2 V} {F : Finset E} {S : Finset V} {e : E} {a b : V}
    (h : ends e = s(a, b)) :
    e ∈ inside ends F S ↔ e ∈ F ∧ a ∈ S ∧ b ∈ S := by
  simp [inside, h]

variable {ends : E → Sym2 V} {W : Finset V} {F : Finset E}

lemma Valid.pair (hV : Valid ends W F) {e : E} (he : e ∈ F) :
    ∃ a b, a ≠ b ∧ a ∈ W ∧ b ∈ W ∧ ends e = s(a, b) := by
  obtain ⟨a, b, h⟩ := exists_pair (ends e)
  refine ⟨a, b, ?_, hV.sub e he a (by simp [h]), hV.sub e he b (by simp [h]), h⟩
  intro hab
  exact hV.nodiag e he (by simp [h, hab])

lemma Valid.mono {F' : Finset E} (hV : Valid ends W F) (h : F' ⊆ F) : Valid ends W F' :=
  ⟨fun e he => hV.sub e (h he), fun e he => hV.nodiag e (h he)⟩

lemma Valid.pair_of_mem (hV : Valid ends W F) {e : E} (he : e ∈ F) {v : V} (hv : v ∈ ends e) :
    ∃ b, b ≠ v ∧ b ∈ W ∧ ends e = s(v, b) := by
  obtain ⟨a, b, hab, ha, hb, h⟩ := hV.pair he
  rw [h, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · exact ⟨b, hab.symm, hb, h⟩
  · exact ⟨a, hab, ha, h.trans Sym2.eq_swap⟩

lemma mem_gcut_singleton_of_nodiag {D : Finset E} (hD : ∀ e ∈ D, ¬ (ends e).IsDiag) {e : E}
    {v : V} : e ∈ gcut ends D {v} ↔ e ∈ D ∧ v ∈ ends e := by
  classical
  constructor
  · intro h
    obtain ⟨hD', ⟨u, hu, hu'⟩, -⟩ := Finset.mem_filter.1 h
    rw [Finset.mem_singleton] at hu'
    exact ⟨hD', hu' ▸ hu⟩
  · rintro ⟨he, hv⟩
    obtain ⟨a, b, h⟩ := exists_pair (ends e)
    have hab : a ≠ b := fun hab => hD e he (by simp [h, hab])
    rw [mem_gcut_of_pair h]
    rw [h, Sym2.mem_iff] at hv
    refine ⟨he, ?_⟩
    rcases hv with rfl | rfl
    · simp [Ne.symm hab]
    · simp [hab]

lemma mem_gcut_singleton (hV : Valid ends W F) {D : Finset E} (hD : D ⊆ F) {e : E} {v : V} :
    e ∈ gcut ends D {v} ↔ e ∈ D ∧ v ∈ ends e :=
  mem_gcut_singleton_of_nodiag fun e he => hV.nodiag e (hD he)

lemma gcut_subset (D : Finset E) (S : Finset V) : gcut ends D S ⊆ D := by
  classical exact Finset.filter_subset _ _

lemma inside_subset (D : Finset E) (S : Finset V) : inside ends D S ⊆ D := by
  classical exact Finset.filter_subset _ _

lemma gcut_mono {D D' : Finset E} (h : D ⊆ D') (S : Finset V) : gcut ends D S ⊆ gcut ends D' S := by
  classical exact Finset.filter_subset_filter _ h

lemma gcut_compl [DecidableEq V] (hV : Valid ends W F) {D : Finset E} (hD : D ⊆ F) (S : Finset V) :
    gcut ends D (W \ S) = gcut ends D S := by
  ext e
  constructor
  · intro h
    have he := gcut_subset D _ h
    obtain ⟨a, b, -, ha, hb, hab⟩ := hV.pair (hD he)
    rw [mem_gcut_of_pair hab] at h ⊢
    simp only [Finset.mem_sdiff] at h
    tauto
  · intro h
    have he := gcut_subset D _ h
    obtain ⟨a, b, -, ha, hb, hab⟩ := hV.pair (hD he)
    rw [mem_gcut_of_pair hab] at h ⊢
    simp only [Finset.mem_sdiff]
    tauto

lemma gcut_self (hV : Valid ends W F) {D : Finset E} (hD : D ⊆ F) : gcut ends D W = ∅ := by
  ext e
  simp only [Finset.notMem_empty, iff_false]
  intro h
  have he := gcut_subset D _ h
  obtain ⟨a, b, -, ha, hb, hab⟩ := hV.pair (hD he)
  rw [mem_gcut_of_pair hab] at h
  tauto

lemma inside_self (hV : Valid ends W F) {D : Finset E} (hD : D ⊆ F) : inside ends D W = D := by
  ext e
  constructor
  · exact fun h => inside_subset D W h
  · intro he
    obtain ⟨a, b, -, ha, hb, hab⟩ := hV.pair (hD he)
    rw [mem_inside_of_pair hab]
    exact ⟨he, ha, hb⟩

/-- Double counting: summing degrees over `S` counts cut edges once and inner edges twice. -/
lemma sum_degree {β : Type*} [AddCommMonoid β] (hV : Valid ends W F) {D : Finset E}
    (hD : D ⊆ F) (S : Finset V) (x : E → β) :
    ∑ v ∈ S, ∑ e ∈ gcut ends D {v}, x e =
      ∑ e ∈ gcut ends D S, x e + 2 • ∑ e ∈ inside ends D S, x e := by
  classical
  have h1 : ∀ v, ∑ e ∈ gcut ends D {v}, x e = ∑ e ∈ D, if v ∈ ends e then x e else 0 := by
    intro v
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext e
    rw [mem_gcut_singleton hV hD, Finset.mem_filter]
  simp_rw [h1]
  rw [Finset.sum_comm, gcut, inside, Finset.sum_filter, Finset.sum_filter, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨a, b, hab, -, -, h⟩ := hV.pair (hD he)
  have h2 : ∀ v, (if v ∈ ends e then x e else 0) =
      (if v = a then x e else 0) + (if v = b then x e else 0) := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [h, hab]
    · simp [h, hva]
  simp_rw [h2]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [h, Sym2.mem_iff, forall_eq_or_imp, forall_eq, exists_eq_or_imp]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb, two_smul]

lemma even_card_of_mem_poly (hV : Valid ends W F) {x : E → ℝ} (hx : x ∈ Poly ends W F) :
    Even W.card := by
  by_contra h
  have := hx.2.2.2 W subset_rfl (Nat.not_even_iff_odd.1 h)
  rw [gcut_self hV subset_rfl] at this
  simp at this
  linarith

lemma sum_chi_gcut {M D : Finset E} (hM : M ⊆ D) (S : Finset V) :
    ∑ e ∈ gcut ends D S, chi M e = ((gcut ends M S).card : ℝ) := by
  classical
  simp only [chi]
  rw [Finset.sum_boole]
  congr 2
  ext e
  simp only [gcut, Finset.mem_filter]
  constructor
  · rintro ⟨⟨-, h⟩, hm⟩; exact ⟨hm, h⟩
  · rintro ⟨hm, h⟩; exact ⟨⟨hM hm, h⟩, hm⟩

lemma sum_chi_inside {M D : Finset E} (hM : M ⊆ D) (S : Finset V) :
    ∑ e ∈ inside ends D S, chi M e = ((inside ends M S).card : ℝ) := by
  classical
  simp only [chi]
  rw [Finset.sum_boole]
  congr 2
  ext e
  simp only [inside, Finset.mem_filter]
  constructor
  · rintro ⟨⟨-, h⟩, hm⟩; exact ⟨hm, h⟩
  · rintro ⟨hm, h⟩; exact ⟨⟨hM hm, h⟩, hm⟩

lemma card_gcut_odd (hV : Valid ends W F) {M : Finset E} (hM : IsPM ends W F M) {S : Finset V}
    (hS : S ⊆ W) (hodd : Odd S.card) : Odd (gcut ends M S).card := by
  have h := sum_degree (β := ℕ) hV hM.1 S (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [Finset.sum_congr rfl (fun v hv => hM.2 v (hS hv))] at h
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [h] at hodd
  rcases Nat.even_or_odd (gcut ends M S).card with he | ho
  · exfalso
    rw [Nat.odd_iff] at hodd
    obtain ⟨k, hk⟩ := he
    omega
  · exact ho

lemma chi_mem_poly (hV : Valid ends W F) {M : Finset E} (hM : IsPM ends W F M) :
    chi M ∈ Poly ends W F := by
  refine ⟨fun e he => ?_, fun e => ?_, fun v hv => ?_, fun S hS hodd => ?_⟩
  · simp only [chi, ite_eq_right_iff]; exact fun h => absurd (hM.1 h) he
  · simp only [chi]; split_ifs <;> norm_num
  · rw [sum_chi_gcut hM.1, hM.2 v hv]; simp
  · rw [sum_chi_gcut hM.1]
    have := (card_gcut_odd hV hM hS hodd).pos
    exact_mod_cast this

/-! ### Convex combinations -/

section Hull

variable [Fintype E]

lemma InHull.of_mem {Q : Finset E → Prop} {M : Finset E} (hM : Q M) : InHull Q (chi M) := by
  classical
  refine ⟨fun N => if N = M then 1 else 0, fun N => by dsimp only; split_ifs <;> norm_num,
    fun N hN => ?_, by simp, by simp⟩
  dsimp only at hN
  split_ifs at hN with h
  · exact h ▸ hM
  · exact absurd rfl hN

lemma InHull.mono {Q Q' : Finset E → Prop} (hQ : ∀ M, Q M → Q' M) {x : E → ℝ}
    (h : InHull Q x) : InHull Q' x := by
  obtain ⟨w, h0, h1, h2, h3⟩ := h
  exact ⟨w, h0, fun M hM => hQ M (h1 M hM), h2, h3⟩

lemma InHull.convex {Q : Finset E → Prop} {x y : E → ℝ} (hx : InHull Q x) (hy : InHull Q y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : InHull Q (a • x + b • y) := by
  obtain ⟨w, h0, h1, h2, h3⟩ := hx
  obtain ⟨u, g0, g1, g2, g3⟩ := hy
  refine ⟨fun M => a * w M + b * u M, fun M => by have := h0 M; have := g0 M; positivity,
    fun M hM => ?_, ?_, ?_⟩
  · by_cases hw : w M = 0
    · have : u M ≠ 0 := by intro hu; apply hM; simp [hw, hu]
      exact g1 M this
    · exact h1 M hw
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2, g2]; simpa using hab
  · rw [← h3, ← g3, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro M _
    rw [add_smul, mul_smul, mul_smul]

/-- Pushing forward a probability vector along a map to edge sets. -/
lemma InHull.push {ι : Type*} [Fintype ι] {Q : Finset E → Prop} (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hc1 : ∑ i, c i = 1) (φ : ι → Finset E) (hφ : ∀ i, c i ≠ 0 → Q (φ i)) :
    InHull Q (∑ i, c i • chi (φ i)) := by
  classical
  refine ⟨fun M => ∑ i ∈ univ.filter (fun i => φ i = M), c i,
    fun M => Finset.sum_nonneg (fun i _ => hc i), fun M hM => ?_, ?_, ?_⟩
  · obtain ⟨i, hi, hci⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
    rw [Finset.mem_filter] at hi
    exact hi.2 ▸ hφ i hci
  · rw [Finset.sum_fiberwise]; exact hc1
  · have : ∀ M, (∑ i ∈ univ.filter (fun i => φ i = M), c i) • chi M =
        ∑ i ∈ univ.filter (fun i => φ i = M), c i • chi (φ i) := by
      intro M
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.1 hi).2]
    simp_rw [this]
    rw [Finset.sum_fiberwise]

lemma InHull.exists {Q : Finset E → Prop} {x : E → ℝ} (h : InHull Q x) : ∃ M, Q M := by
  obtain ⟨w, -, h1, h2, -⟩ := h
  have : ∑ M, w M ≠ 0 := by rw [h2]; norm_num
  obtain ⟨M, -, hM⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
  exact ⟨M, h1 M hM⟩

end Hull

/-! ### Topology -/

lemma isClosed_poly (ends : E → Sym2 V) (W : Finset V) (F : Finset E) :
    IsClosed (Poly ends W F) := by
  have e1 : IsClosed {x : E → ℝ | ∀ e, e ∉ F → x e = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply e) continuous_const
  have e2 : IsClosed {x : E → ℝ | ∀ e, 0 ≤ x e} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
  have e3 : IsClosed {x : E → ℝ | ∀ v ∈ W, ∑ e ∈ gcut ends F {v}, x e = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_finsetSum _ fun e _ => continuous_apply e) continuous_const
  have e4 : IsClosed {x : E → ℝ | ∀ S ⊆ W, Odd S.card → 1 ≤ ∑ e ∈ gcut ends F S, x e} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_finsetSum _ fun e _ => continuous_apply e)
  have : Poly ends W F = {x : E → ℝ | ∀ e, e ∉ F → x e = 0} ∩ ({x | ∀ e, 0 ≤ x e} ∩
      ({x | ∀ v ∈ W, ∑ e ∈ gcut ends F {v}, x e = 1} ∩
        {x | ∀ S ⊆ W, Odd S.card → 1 ≤ ∑ e ∈ gcut ends F S, x e})) := by
    ext x; simp [Poly]
  rw [this]
  exact e1.inter (e2.inter (e3.inter e4))

end MatchingPolytope.Multi
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Shrinking a vertex set

Shrinking an active vertex set `R` to one of its vertices `r` collapses all endpoints in `R`
to `r`, deletes the edges inside `R` and keeps all other edges (possibly creating parallel
edges). If `x` lies in the polytope and the cut of `R` is tight, then the restriction of `x`
lies in the polytope of the shrunk multigraph.
-/


namespace MatchingPolytope.Multi

open Finset

variable {V E : Type*}

open Classical in
/-- Edges after shrinking `R`: those not inside `R`. -/
noncomputable def shrinkF (ends : E → Sym2 V) (F : Finset E) (R : Finset V) : Finset E :=
  F.filter fun e => ∃ u ∈ ends e, u ∉ R

section NoDec

variable {ends : E → Sym2 V} {F : Finset E}

lemma mem_shrinkF {R : Finset V} {e : E} :
    e ∈ shrinkF ends F R ↔ e ∈ F ∧ ∃ u ∈ ends e, u ∉ R := by
  classical
  simp [shrinkF]

lemma shrinkF_subset (R : Finset V) : shrinkF ends F R ⊆ F := fun _ h => (mem_shrinkF.1 h).1

lemma shrinkF_of_subset {R : Finset V} {M : Finset E} (hM : M ⊆ shrinkF ends F R) :
    shrinkF ends M R = M := by
  ext e
  rw [mem_shrinkF]
  exact ⟨fun h => h.1, fun h => ⟨h, (mem_shrinkF.1 (hM h)).2⟩⟩

end NoDec

variable [DecidableEq V]

/-- Collapse the vertices of `R` to `r`. -/
def collapse (R : Finset V) (r : V) (u : V) : V := if u ∈ R then r else u

/-- Endpoints after shrinking `R` to `r`. -/
def shrinkEnds (ends : E → Sym2 V) (R : Finset V) (r : V) : E → Sym2 V :=
  fun e => (ends e).map (collapse R r)

/-- Vertices after shrinking `R` to `r`. -/
def shrinkW (W R : Finset V) (r : V) : Finset V := insert r (W \ R)

variable {ends : E → Sym2 V} {W : Finset V} {F : Finset E}

lemma shrinkEnds_pair {R : Finset V} {r : V} {e : E} {a b : V} (h : ends e = s(a, b)) :
    shrinkEnds ends R r e = s(collapse R r a, collapse R r b) := by
  simp [shrinkEnds, h]

lemma shrink_valid (hV : Valid ends W F) {R : Finset V} {r : V} (hr : r ∈ R) :
    Valid (shrinkEnds ends R r) (shrinkW W R r) (shrinkF ends F R) := by
  constructor
  · intro e he u hu
    obtain ⟨heF, -⟩ := mem_shrinkF.1 he
    obtain ⟨a, b, -, ha, hb, h⟩ := hV.pair heF
    rw [shrinkEnds_pair h, Sym2.mem_iff] at hu
    simp only [shrinkW, Finset.mem_insert, Finset.mem_sdiff]
    rcases hu with rfl | rfl <;> simp only [collapse] <;> split_ifs <;> simp [*]
  · intro e he
    obtain ⟨heF, u, hu, huR⟩ := mem_shrinkF.1 he
    obtain ⟨a, b, hab, -, -, h⟩ := hV.pair heF
    rw [shrinkEnds_pair h, Sym2.mk_isDiag_iff]
    rw [h, Sym2.mem_iff] at hu
    simp only [collapse]
    rcases hu with rfl | rfl
    · simp only [huR, ↓reduceIte]
      split_ifs with hb
      · rintro rfl; exact huR hr
      · exact hab
    · simp only [huR, ↓reduceIte]
      split_ifs with ha
      · rintro rfl; exact huR hr
      · exact hab

lemma card_shrinkW_lt {R : Finset V} (hRW : R ⊆ W) (hR : 1 < R.card) (r : V) :
    (shrinkW W R r).card < W.card := by
  have h1 := Finset.card_insert_le r (W \ R)
  have h2 := Finset.card_sdiff_of_subset hRW
  have h3 := Finset.card_le_card hRW
  unfold shrinkW
  omega

/-- The cut of `T` in the shrunk multigraph is the cut of the preimage of `T`. -/
lemma gcut_shrink (hV : Valid ends W F) {D : Finset E} (hD : D ⊆ F) (R : Finset V) (r : V)
    (T : Finset V) :
    gcut (shrinkEnds ends R r) (shrinkF ends D R) T =
      gcut ends D (W.filter fun u => collapse R r u ∈ T) := by
  ext e
  constructor
  · intro h
    have he := shrinkF_subset R (gcut_subset _ _ h)
    obtain ⟨a, b, -, ha, hb, hab⟩ := hV.pair (hD he)
    rw [mem_gcut_of_pair (shrinkEnds_pair hab), mem_shrinkF] at h
    rw [mem_gcut_of_pair hab]
    simp only [Finset.mem_filter, ha, hb, true_and]
    exact ⟨he, h.2⟩
  · intro h
    have he := gcut_subset _ _ h
    obtain ⟨a, b, -, ha, hb, hab⟩ := hV.pair (hD he)
    rw [mem_gcut_of_pair hab] at h
    simp only [Finset.mem_filter, ha, hb, true_and] at h
    rw [mem_gcut_of_pair (shrinkEnds_pair hab), mem_shrinkF]
    refine ⟨⟨he, ?_⟩, h.2⟩
    rw [hab]
    by_contra hcon
    simp only [Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, not_or, not_not] at hcon
    simp only [collapse, hcon.1, hcon.2, ↓reduceIte] at h
    tauto

lemma filter_collapse_self {R : Finset V} {r : V} (hr : r ∈ R) (hRW : R ⊆ W) :
    W.filter (fun u => collapse R r u ∈ ({r} : Finset V)) = R := by
  ext u
  rw [Finset.mem_filter]
  simp only [Finset.mem_singleton, collapse]
  constructor
  · rintro ⟨-, h⟩
    split_ifs at h with hu
    · exact hu
    · exact h ▸ hr
  · intro hu
    exact ⟨hRW hu, by simp [hu]⟩

lemma filter_collapse_other {R : Finset V} {r : V} (hr : r ∈ R) {v : V} (hv : v ∈ W)
    (hvR : v ∉ R) : W.filter (fun u => collapse R r u ∈ ({v} : Finset V)) = {v} := by
  ext u
  rw [Finset.mem_filter]
  simp only [Finset.mem_singleton, collapse]
  constructor
  · rintro ⟨-, h⟩
    split_ifs at h with hu
    · subst h; exact absurd hr hvR
    · exact h
  · rintro rfl
    exact ⟨hv, by simp [hvR]⟩

lemma filter_collapse_odd {R : Finset V} {r : V} (hr : r ∈ R) (hRW : R ⊆ W)
    (hRodd : Odd R.card) {T : Finset V} (hT : T ⊆ shrinkW W R r) (hTodd : Odd T.card) :
    Odd (W.filter fun u => collapse R r u ∈ T).card := by
  by_cases hrT : r ∈ T
  · have hU : W.filter (fun u => collapse R r u ∈ T) = R ∪ T.erase r := by
      ext u
      rw [Finset.mem_filter]
      simp only [Finset.mem_union, Finset.mem_erase, collapse]
      constructor
      · rintro ⟨-, h⟩
        split_ifs at h with hu
        · exact Or.inl hu
        · exact Or.inr ⟨fun h' => hu (h' ▸ hr), h⟩
      · rintro (hu | ⟨hur, hu⟩)
        · exact ⟨hRW hu, by simp [hu, hrT]⟩
        · have := hT hu
          simp only [shrinkW, Finset.mem_insert, Finset.mem_sdiff] at this
          rcases this with h | ⟨huW, huR⟩
          · exact absurd h hur
          · exact ⟨huW, by simp [huR, hu]⟩
    have hdisj : Disjoint R (T.erase r) := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      rw [Finset.mem_erase] at hu'
      have := hT hu'.2
      simp only [shrinkW, Finset.mem_insert, Finset.mem_sdiff] at this
      rcases this with h | ⟨-, huR⟩
      · exact hu'.1 h
      · exact huR hu
    rw [hU, Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hrT]
    obtain ⟨k, hk⟩ := hTodd
    rw [hk]
    simpa using hRodd.add_even (even_two_mul k)
  · have hU : W.filter (fun u => collapse R r u ∈ T) = T := by
      ext u
      rw [Finset.mem_filter]
      simp only [collapse]
      constructor
      · rintro ⟨-, h⟩
        split_ifs at h with hu
        · exact absurd h hrT
        · exact h
      · intro hu
        have := hT hu
        simp only [shrinkW, Finset.mem_insert, Finset.mem_sdiff] at this
        rcases this with h | ⟨huW, huR⟩
        · exact absurd (h ▸ hu) hrT
        · exact ⟨huW, by simp [huR, hu]⟩
    rw [hU]; exact hTodd

lemma sum_restr_gcut_shrink (hV : Valid ends W F) (R : Finset V) (r : V) (T : Finset V)
    (x : E → ℝ) :
    ∑ e ∈ gcut (shrinkEnds ends R r) (shrinkF ends F R) T, restr (shrinkF ends F R) x e =
      ∑ e ∈ gcut ends F (W.filter fun u => collapse R r u ∈ T), x e := by
  rw [← gcut_shrink hV subset_rfl R r T]
  apply Finset.sum_congr rfl
  intro e he
  simp [restr, gcut_subset _ _ he]

/-- The restriction of `x` to the shrunk multigraph lies in its polytope. -/
lemma restr_mem_poly_shrink (hV : Valid ends W F) {x : E → ℝ} (hx : x ∈ Poly ends W F)
    {R : Finset V} {r : V} (hRW : R ⊆ W) (hr : r ∈ R) (hRodd : Odd R.card)
    (htight : ∑ e ∈ gcut ends F R, x e = 1) :
    restr (shrinkF ends F R) x ∈ Poly (shrinkEnds ends R r) (shrinkW W R r) (shrinkF ends F R) := by
  obtain ⟨hx0, hx1, hx2, hx3⟩ := hx
  refine ⟨fun e he => by simp [restr, he], fun e => ?_, fun v hv => ?_, fun T hT hTodd => ?_⟩
  · simp only [restr]; split_ifs
    · exact hx1 e
    · exact le_rfl
  · rw [sum_restr_gcut_shrink hV]
    simp only [shrinkW, Finset.mem_insert, Finset.mem_sdiff] at hv
    rcases hv with rfl | ⟨hvW, hvR⟩
    · rw [filter_collapse_self hr hRW]; exact htight
    · rw [filter_collapse_other hr hvW hvR]; exact hx2 v hvW
  · rw [sum_restr_gcut_shrink hV]
    exact hx3 _ (Finset.filter_subset _ _) (filter_collapse_odd hr hRW hRodd hT hTodd)

/-- A perfect matching of the shrunk multigraph, seen in the original multigraph. -/
lemma IsPM.of_shrink (hV : Valid ends W F) {R : Finset V} {r : V} (hRW : R ⊆ W) (hr : r ∈ R)
    {M : Finset E} (hM : IsPM (shrinkEnds ends R r) (shrinkW W R r) (shrinkF ends F R) M) :
    M ⊆ shrinkF ends F R ∧ (gcut ends M R).card = 1 ∧
      ∀ v ∈ W, v ∉ R → (gcut ends M {v}).card = 1 := by
  have hMF : M ⊆ F := hM.1.trans (shrinkF_subset R)
  have key : ∀ T, gcut (shrinkEnds ends R r) M T =
      gcut ends M (W.filter fun u => collapse R r u ∈ T) := by
    intro T
    rw [← gcut_shrink hV hMF R r T, shrinkF_of_subset hM.1]
  refine ⟨hM.1, ?_, fun v hv hvR => ?_⟩
  · have := hM.2 r (Finset.mem_insert_self _ _)
    rwa [key, filter_collapse_self hr hRW] at this
  · have := hM.2 v (by simp [shrinkW, hv, hvR])
    rwa [key, filter_collapse_other hr hv hvR] at this

end MatchingPolytope.Multi
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Gluing convex combinations along a tight odd cut

If `x` lies in the polytope, the odd set `S` is tight, and the restrictions of `x` to the two
multigraphs obtained by shrinking `S` and its complement are convex combinations of perfect
matchings, then so is `x`: matchings on both sides are paired up along the cut edges.
-/


namespace MatchingPolytope.Multi

open Finset

variable {V E : Type*}

/-- Weights of the glued pairs of matchings. -/
noncomputable def gw (C : Finset E) (x : E → ℝ) (w1 w2 : Finset E → ℝ)
    (p : Finset E × Finset E) : ℝ :=
  ∑ g ∈ C, chi p.1 g * chi p.2 g * w1 p.1 * w2 p.2 / x g

lemma chi_nonneg (M : Finset E) (e : E) : 0 ≤ chi M e := by
  unfold chi; split_ifs <;> norm_num

lemma chi_ne_zero {M : Finset E} {e : E} (h : chi M e ≠ 0) : e ∈ M := by
  unfold chi at h; split_ifs at h with h'
  · exact h'
  · exact absurd rfl h

lemma gw_nonneg {C : Finset E} {x : E → ℝ} (hx : ∀ g ∈ C, 0 < x g) {w1 w2 : Finset E → ℝ}
    (h1 : ∀ M, 0 ≤ w1 M) (h2 : ∀ M, 0 ≤ w2 M) (p : Finset E × Finset E) :
    0 ≤ gw C x w1 w2 p := by
  unfold gw
  apply Finset.sum_nonneg
  intro g hg
  have := hx g hg
  have := chi_nonneg p.1 g
  have := chi_nonneg p.2 g
  have := h1 p.1
  have := h2 p.2
  positivity

lemma gw_ne_zero {C : Finset E} {x : E → ℝ} {w1 w2 : Finset E → ℝ} {p : Finset E × Finset E}
    (h : gw C x w1 w2 p ≠ 0) :
    ∃ g ∈ C, g ∈ p.1 ∧ g ∈ p.2 ∧ w1 p.1 ≠ 0 ∧ w2 p.2 ≠ 0 := by
  obtain ⟨g, hg, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨g, hg, chi_ne_zero ?_, chi_ne_zero ?_, ?_, ?_⟩ <;> intro h0 <;> apply hne <;>
    simp [h0]

lemma gw_left [Fintype E] {C : Finset E} {x : E → ℝ} (hx : ∀ g ∈ C, x g ≠ 0) {w1 w2 : Finset E → ℝ}
    (h2 : ∀ g ∈ C, ∑ N, w2 N * chi N g = x g)
    (h1' : ∀ M, w1 M ≠ 0 → ∑ g ∈ C, chi M g = 1) (φ : Finset E → ℝ) :
    ∑ p, gw C x w1 w2 p * φ p.1 = ∑ M, w1 M * φ M := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro M _
  simp only [gw, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ g ∈ C, ∑ N, chi M g * chi N g * w1 M * w2 N / x g * φ M =
      chi M g * w1 M * φ M := by
    intro g hg
    have e1 : ∀ N, chi M g * chi N g * w1 M * w2 N / x g * φ M =
        (chi M g * w1 M * φ M / x g) * (w2 N * chi N g) := by
      intro N; field_simp
    simp_rw [e1]
    rw [← Finset.mul_sum, h2 g hg]
    field_simp [hx g hg]
  rw [Finset.sum_congr rfl this]
  by_cases hw : w1 M = 0
  · simp [hw]
  · rw [← Finset.sum_mul, ← Finset.sum_mul, h1' M hw]
    ring

lemma gw_swap (C : Finset E) (x : E → ℝ) (w1 w2 : Finset E → ℝ) (p : Finset E × Finset E) :
    gw C x w1 w2 p = gw C x w2 w1 p.swap := by
  unfold gw
  apply Finset.sum_congr rfl
  intro g _
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

lemma gw_right [Fintype E] {C : Finset E} {x : E → ℝ} (hx : ∀ g ∈ C, x g ≠ 0) {w1 w2 : Finset E → ℝ}
    (h1 : ∀ g ∈ C, ∑ M, w1 M * chi M g = x g)
    (h2' : ∀ N, w2 N ≠ 0 → ∑ g ∈ C, chi N g = 1) (ψ : Finset E → ℝ) :
    ∑ p, gw C x w1 w2 p * ψ p.2 = ∑ N, w2 N * ψ N := by
  rw [← gw_left hx h1 h2' ψ]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun p => by rw [gw_swap]; rfl)

variable {ends : E → Sym2 V} {W : Finset V} {F : Finset E}

lemma gcut_union [DecidableEq E] (M N : Finset E) (T : Finset V) :
    gcut ends (M ∪ N) T = gcut ends M T ∪ gcut ends N T := by
  classical
  ext e
  simp [gcut, or_and_right]

lemma gcut_subset_shrinkF {S R : Finset V} (h : ∀ u, u ∉ S → u ∉ R) :
    gcut ends F S ⊆ shrinkF ends F R := by
  intro e he
  simp only [gcut, Finset.mem_filter] at he
  obtain ⟨heF, -, u, hu, huS⟩ := he
  exact mem_shrinkF.2 ⟨heF, u, hu, h u huS⟩

variable [DecidableEq V]

/-- Gluing two matchings that agree on the cut of `S`. -/
lemma isPM_union [DecidableEq E] (hV : Valid ends W F) {S : Finset V} {M N : Finset E}
    (hM : M ⊆ shrinkF ends F S) (hN : N ⊆ shrinkF ends F (W \ S))
    (hcut : gcut ends M S = gcut ends N S)
    (hMdeg : ∀ v ∈ W, v ∉ S → (gcut ends M {v}).card = 1)
    (hNdeg : ∀ v ∈ W, v ∈ S → (gcut ends N {v}).card = 1) :
    IsPM ends W F (M ∪ N) := by
  have hMF : M ⊆ F := hM.trans (shrinkF_subset _)
  have hNF : N ⊆ F := hN.trans (shrinkF_subset _)
  refine ⟨Finset.union_subset hMF hNF, fun v hv => ?_⟩
  rw [gcut_union]
  by_cases hvS : v ∈ S
  · have : gcut ends M {v} ⊆ gcut ends N {v} := by
      intro e he
      rw [mem_gcut_singleton hV hMF] at he
      obtain ⟨heM, hve⟩ := he
      obtain ⟨-, u, hu, huS⟩ := mem_shrinkF.1 (hM heM)
      have : e ∈ gcut ends M S := by
        simp only [gcut, Finset.mem_filter]
        exact ⟨heM, ⟨v, hve, hvS⟩, ⟨u, hu, huS⟩⟩
      rw [hcut] at this
      rw [mem_gcut_singleton hV hNF]
      exact ⟨gcut_subset _ _ this, hve⟩
    rw [Finset.union_eq_right.2 this]
    exact hNdeg v hv hvS
  · have : gcut ends N {v} ⊆ gcut ends M {v} := by
      intro e he
      rw [mem_gcut_singleton hV hNF] at he
      obtain ⟨heN, hve⟩ := he
      obtain ⟨-, u, hu, huS⟩ := mem_shrinkF.1 (hN heN)
      have huS' : u ∈ S := by
        by_contra h
        exact huS (Finset.mem_sdiff.2 ⟨hV.sub e (hNF heN) u hu, h⟩)
      have : e ∈ gcut ends N S := by
        simp only [gcut, Finset.mem_filter]
        exact ⟨heN, ⟨u, hu, huS'⟩, ⟨v, hve, hvS⟩⟩
      rw [← hcut] at this
      rw [mem_gcut_singleton hV hMF]
      exact ⟨gcut_subset _ _ this, hve⟩
    rw [Finset.union_eq_left.2 this]
    exact hMdeg v hv hvS

lemma mem_gcut_of_mem_both (hV : Valid ends W F) {S : Finset V} {e : E}
    (h1 : e ∈ shrinkF ends F S) (h2 : e ∈ shrinkF ends F (W \ S)) : e ∈ gcut ends F S := by
  obtain ⟨heF, u, hu, huS⟩ := mem_shrinkF.1 h1
  obtain ⟨-, u', hu', hu'S⟩ := mem_shrinkF.1 h2
  have : u' ∈ S := by
    by_contra h
    exact hu'S (Finset.mem_sdiff.2 ⟨hV.sub e heF u' hu', h⟩)
  simp only [gcut, Finset.mem_filter]
  exact ⟨heF, ⟨u', hu', this⟩, ⟨u, hu, huS⟩⟩

lemma gcut_subset_shrinkF' (S : Finset V) :
    gcut ends F S ⊆ shrinkF ends F (W \ S) := by
  intro e he
  simp only [gcut, Finset.mem_filter] at he
  obtain ⟨heF, ⟨u, hu, huS⟩, -⟩ := he
  exact mem_shrinkF.2 ⟨heF, u, hu, fun h => (Finset.mem_sdiff.1 h).2 huS⟩

lemma mem_shrinkF_or (hV : Valid ends W F) {S : Finset V} {e : E} (he : e ∈ F) :
    e ∈ shrinkF ends F S ∨ e ∈ shrinkF ends F (W \ S) := by
  obtain ⟨a, b, -, ha, -, h⟩ := hV.pair he
  by_cases haS : a ∈ S
  · right; exact mem_shrinkF.2 ⟨he, a, by simp [h], fun h' => (Finset.mem_sdiff.1 h').2 haS⟩
  · left; exact mem_shrinkF.2 ⟨he, a, by simp [h], haS⟩

lemma eval_sum_smul_chi [Fintype E] (w : Finset E → ℝ) (e : E) :
    (∑ M, w M • chi M) e = ∑ M, w M * chi M e := by
  simp [Finset.sum_apply]

/-- The gluing step of Schrijver's proof. -/
theorem inHull_glue [Fintype E] (hV : Valid ends W F) {x : E → ℝ} (hx : x ∈ Poly ends W F)
    (hpos : ∀ e ∈ F, 0 < x e) {S : Finset V} (hSW : S ⊆ W) {s t : V} (hs : s ∈ S)
    (ht : t ∈ W \ S)
    (h1 : InHull (IsPM (shrinkEnds ends S s) (shrinkW W S s) (shrinkF ends F S))
      (restr (shrinkF ends F S) x))
    (h2 : InHull (IsPM (shrinkEnds ends (W \ S) t) (shrinkW W (W \ S) t)
      (shrinkF ends F (W \ S))) (restr (shrinkF ends F (W \ S)) x)) :
    InHull (IsPM ends W F) x := by
  classical
  set F1 := shrinkF ends F S with hF1
  set F2 := shrinkF ends F (W \ S) with hF2
  set C := gcut ends F S with hC
  obtain ⟨w1, h10, h11, h12, h13⟩ := h1
  obtain ⟨w2, h20, h21, h22, h23⟩ := h2
  have hS' : W \ S ⊆ W := Finset.sdiff_subset
  have hWS : W \ (W \ S) = S := Finset.sdiff_sdiff_eq_self hSW
  -- properties of the matchings on each side
  have pm1 : ∀ M, w1 M ≠ 0 → M ⊆ F1 ∧ (gcut ends M S).card = 1 ∧
      ∀ v ∈ W, v ∉ S → (gcut ends M {v}).card = 1 :=
    fun M hM => (h11 M hM).of_shrink hV hSW hs
  have pm2 : ∀ N, w2 N ≠ 0 → N ⊆ F2 ∧ (gcut ends N S).card = 1 ∧
      ∀ v ∈ W, v ∈ S → (gcut ends N {v}).card = 1 := by
    intro N hN
    obtain ⟨a, b, c⟩ := (h21 N hN).of_shrink hV hS' ht
    refine ⟨a, ?_, fun v hv hvS => c v hv (fun h => (Finset.mem_sdiff.1 h).2 hvS)⟩
    rwa [gcut_compl hV (a.trans (shrinkF_subset _))] at b
  have hCF1 : C ⊆ F1 := gcut_subset_shrinkF (fun u hu => hu)
  have hCF2 : C ⊆ F2 := gcut_subset_shrinkF' S
  have hxC : ∀ g ∈ C, x g ≠ 0 := fun g hg => (hpos g (gcut_subset _ _ hg)).ne'
  have ev1 : ∀ e, ∑ M, w1 M * chi M e = restr F1 x e := fun e => by
    rw [← h13, eval_sum_smul_chi]
  have ev2 : ∀ e, ∑ N, w2 N * chi N e = restr F2 x e := fun e => by
    rw [← h23, eval_sum_smul_chi]
  have hc1 : ∀ g ∈ C, ∑ M, w1 M * chi M g = x g := fun g hg => by
    rw [ev1]; simp [restr, hCF1 hg]
  have hc2 : ∀ g ∈ C, ∑ N, w2 N * chi N g = x g := fun g hg => by
    rw [ev2]; simp [restr, hCF2 hg]
  have hd1 : ∀ M, w1 M ≠ 0 → ∑ g ∈ C, chi M g = 1 := fun M hM => by
    obtain ⟨a, b, -⟩ := pm1 M hM
    rw [hC, sum_chi_gcut (a.trans (shrinkF_subset _)), b]; simp
  have hd2 : ∀ N, w2 N ≠ 0 → ∑ g ∈ C, chi N g = 1 := fun N hN => by
    obtain ⟨a, b, -⟩ := pm2 N hN
    rw [hC, sum_chi_gcut (a.trans (shrinkF_subset _)), b]; simp
  -- a nonzero glued weight gives two matchings with the same cut edge
  have hpair : ∀ p : Finset E × Finset E, gw C x w1 w2 p ≠ 0 →
      gcut ends p.1 S = gcut ends p.2 S ∧ w1 p.1 ≠ 0 ∧ w2 p.2 ≠ 0 := by
    intro p hp
    obtain ⟨g, hgC, hg1, hg2, hw1, hw2⟩ := gw_ne_zero hp
    obtain ⟨a1, b1, -⟩ := pm1 _ hw1
    obtain ⟨a2, b2, -⟩ := pm2 _ hw2
    have hgC' := hgC
    simp only [hC, gcut, Finset.mem_filter] at hgC'
    have m1 : g ∈ gcut ends p.1 S := by
      simp only [gcut, Finset.mem_filter]; exact ⟨hg1, hgC'.2⟩
    have m2 : g ∈ gcut ends p.2 S := by
      simp only [gcut, Finset.mem_filter]; exact ⟨hg2, hgC'.2⟩
    obtain ⟨g1, hg1'⟩ := Finset.card_eq_one.1 b1
    obtain ⟨g2, hg2'⟩ := Finset.card_eq_one.1 b2
    rw [hg1'] at m1 ⊢
    rw [hg2'] at m2 ⊢
    rw [Finset.mem_singleton] at m1 m2
    exact ⟨by rw [← m1, ← m2], hw1, hw2⟩
  have hsum : ∑ p, gw C x w1 w2 p = 1 := by
    have := gw_left hxC hc2 hd1 (fun _ => 1)
    simp only [mul_one] at this
    rw [this, h12]
  have key := InHull.push (Q := IsPM ends W F) (gw C x w1 w2) (gw_nonneg
    (fun g hg => hpos g (gcut_subset _ _ hg)) h10 h20) hsum (fun p => p.1 ∪ p.2) (by
      intro p hp
      obtain ⟨hcut, hw1, hw2⟩ := hpair p hp
      obtain ⟨a1, -, c1⟩ := pm1 _ hw1
      obtain ⟨a2, -, c2⟩ := pm2 _ hw2
      exact isPM_union hV a1 a2 hcut c1 c2)
  convert key using 1
  funext e
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases he : e ∈ F1 ∨ e ∉ F2
  · have hterm : ∀ p : Finset E × Finset E,
        gw C x w1 w2 p * chi (p.1 ∪ p.2) e = gw C x w1 w2 p * chi p.1 e := by
      intro p
      by_cases hp : gw C x w1 w2 p = 0
      · simp [hp]
      obtain ⟨hcut, hw1, hw2⟩ := hpair p hp
      obtain ⟨a2, -, -⟩ := pm2 _ hw2
      congr 1
      have : e ∈ p.2 → e ∈ p.1 := by
        intro he2
        have heF2 : e ∈ F2 := a2 he2
        have heF1 : e ∈ F1 := he.resolve_right (not_not.2 heF2)
        have heC : e ∈ gcut ends p.2 S := by
          have := mem_gcut_of_mem_both hV heF1 heF2
          simp only [gcut, Finset.mem_filter] at this ⊢
          exact ⟨he2, this.2⟩
        rw [← hcut] at heC
        exact gcut_subset _ _ heC
      simp only [chi, Finset.mem_union]
      by_cases h1 : e ∈ p.1
      · simp [h1]
      · simp [h1, show e ∉ p.2 from fun h => h1 (this h)]
    rw [Finset.sum_congr rfl (fun p _ => hterm p), gw_left hxC hc2 hd1 (fun M => chi M e), ev1]
    simp only [restr]
    split_ifs with h
    · rfl
    · have heF : e ∉ F := by
        intro heF
        rcases mem_shrinkF_or hV (S := S) heF with h' | h'
        · exact h h'
        · exact (he.resolve_left h) h'
      exact hx.1 e heF
  · push Not at he
    obtain ⟨he1, he2⟩ := he
    have hterm : ∀ p : Finset E × Finset E,
        gw C x w1 w2 p * chi (p.1 ∪ p.2) e = gw C x w1 w2 p * chi p.2 e := by
      intro p
      by_cases hp : gw C x w1 w2 p = 0
      · simp [hp]
      obtain ⟨-, hw1, -⟩ := hpair p hp
      obtain ⟨a1, -, -⟩ := pm1 _ hw1
      congr 1
      have : e ∉ p.1 := fun h => he1 (a1 h)
      simp [chi, this]
    rw [Finset.sum_congr rfl (fun p _ => hterm p), gw_right hxC hc1 hd2 (fun N => chi N e), ev2]
    simp [restr, he2]

end MatchingPolytope.Multi
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Schrijver's induction for the perfect matching polytope of a multigraph

We prove by strong induction on `|W| + |F|` that every point of `Poly ends W F` is a convex
combination of incidence vectors of perfect matchings.

A point `y` is *reducible* if some edge has `y e = 0` (delete the edge) or some odd set `S`
with `|S| ≥ 2` and `|W \ S| ≥ 2` is tight (shrink `S` and its complement and glue).
Reducible points are handled by the induction hypothesis. For an irreducible point `x`:

* if the degree map has a nonzero kernel vector `d` (supported on `F`), we move from `x` in the
  directions `±d` until a new constraint becomes tight; both endpoints are reducible and `x`
  is a convex combination of them;
* otherwise `|F| ≤ |W|`; if `|W| ≥ 5` every vertex has degree at least `3` (a vertex of degree
  at most `2` gives a tight odd set of size `3`), which is impossible; if `|W| ≤ 4` a perfect
  matching `M` exists and `x = χ_M` by injectivity of the degree map.
-/


namespace MatchingPolytope.Multi

open Finset

variable {V E : Type*} {ends : E → Sym2 V} {W : Finset V} {F : Finset E}

/-- A point is reducible if an edge has value zero or a nontrivial odd cut is tight. -/
def Reducible [DecidableEq V] (ends : E → Sym2 V) (W : Finset V) (F : Finset E)
    (y : E → ℝ) : Prop :=
  (∃ e ∈ F, y e = 0) ∨
    ∃ S ⊆ W, Odd S.card ∧ 1 < S.card ∧ 1 < (W \ S).card ∧ ∑ e ∈ gcut ends F S, y e = 1

lemma odd_card_sdiff [DecidableEq V] {S : Finset V} (hSW : S ⊆ W) (hW : Even W.card)
    (hS : Odd S.card) :
    Odd (W \ S).card := by
  have h := Finset.card_sdiff_add_card_eq_card hSW
  obtain ⟨a, ha⟩ := hW
  obtain ⟨b, hb⟩ := hS
  exact ⟨a - b - 1, by omega⟩

/-! ### Reducible points -/

section Reducible

lemma gcut_erase [DecidableEq E] (e : E) (T : Finset V) :
    gcut ends (F.erase e) T = (gcut ends F T).erase e := by
  classical
  ext e'
  simp only [gcut, Finset.mem_filter, Finset.mem_erase]
  tauto

lemma mem_poly_erase [DecidableEq E] {y : E → ℝ} (hy : y ∈ Poly ends W F) {e : E} (he0 : y e = 0) :
    y ∈ Poly ends W (F.erase e) := by
  obtain ⟨h0, h1, h2, h3⟩ := hy
  refine ⟨fun e' he' => ?_, h1, fun v hv => ?_, fun S hS hodd => ?_⟩
  · by_cases h : e' = e
    · rw [h, he0]
    · exact h0 e' (fun h' => he' (Finset.mem_erase.2 ⟨h, h'⟩))
  · rw [gcut_erase, Finset.sum_erase _ he0]; exact h2 v hv
  · rw [gcut_erase, Finset.sum_erase _ he0]; exact h3 S hS hodd

/-- Reducible points are in the hull, assuming the theorem for smaller multigraphs. -/
theorem inHull_of_reducible [DecidableEq V] [Fintype E]
    (IH : ∀ (ends' : E → Sym2 V) (W' : Finset V) (F' : Finset E),
      W'.card + F'.card < W.card + F.card → Valid ends' W' F' →
        ∀ x ∈ Poly ends' W' F', InHull (IsPM ends' W' F') x)
    (hV : Valid ends W F) {y : E → ℝ} (hy : y ∈ Poly ends W F) (hr : Reducible ends W F y) :
    InHull (IsPM ends W F) y := by
  classical
  by_cases h0 : ∃ e ∈ F, y e = 0
  · obtain ⟨e, he, he0⟩ := h0
    have hlt : W.card + (F.erase e).card < W.card + F.card := by
      have := Finset.card_erase_lt_of_mem he
      omega
    have := IH ends W (F.erase e) hlt (hV.mono (Finset.erase_subset _ _)) y
      (mem_poly_erase hy he0)
    exact this.mono fun M hM => ⟨hM.1.trans (Finset.erase_subset _ _), hM.2⟩
  · have hpos : ∀ e ∈ F, 0 < y e := by
      intro e he
      refine lt_of_le_of_ne (hy.2.1 e) ?_
      intro h
      exact h0 ⟨e, he, h.symm⟩
    obtain ⟨S, hSW, hSodd, hS1, hWS1, htight⟩ := hr.resolve_left h0
    have hW := even_card_of_mem_poly hV hy
    obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨t, ht⟩ : (W \ S).Nonempty := Finset.card_pos.1 (by omega)
    have hWSodd := odd_card_sdiff hSW hW hSodd
    have hS' : W \ S ⊆ W := Finset.sdiff_subset
    apply inHull_glue hV hy hpos hSW hs ht
    · apply IH _ _ _ _ (shrink_valid hV hs) _ (restr_mem_poly_shrink hV hy hSW hs hSodd htight)
      have := card_shrinkW_lt hSW hS1 s
      have := Finset.card_le_card (shrinkF_subset (ends := ends) (F := F) S)
      omega
    · apply IH _ _ _ _ (shrink_valid hV ht) _
        (restr_mem_poly_shrink hV hy hS' ht hWSodd (by rwa [gcut_compl hV subset_rfl]))
      have := card_shrinkW_lt hS' hWS1 t
      have := Finset.card_le_card (shrinkF_subset (ends := ends) (F := F) (W \ S))
      omega

end Reducible

/-! ### Moving along kernel directions -/

lemma sum_add_smul (s : Finset E) (y d : E → ℝ) (ε : ℝ) :
    ∑ e ∈ s, (y + ε • d) e = ∑ e ∈ s, y e + ε * ∑ e ∈ s, d e := by
  simp [Finset.sum_add_distrib, Finset.mul_sum]

/-- From an irreducible point one can move a little in any kernel direction. -/
lemma exists_pos_add_mem [DecidableEq V] (hV : Valid ends W F) {y d : E → ℝ}
    (hy : y ∈ Poly ends W F)
    (hirr : ¬ Reducible ends W F y) (hd : Ker ends W F d) :
    ∃ ε : ℝ, 0 < ε ∧ y + ε • d ∈ Poly ends W F := by
  have hW := even_card_of_mem_poly hV hy
  have hpos : ∀ e ∈ F, 0 < y e := by
    intro e he
    refine lt_of_le_of_ne (hy.2.1 e) ?_
    intro h
    exact hirr (Or.inl ⟨e, he, h.symm⟩)
  have hnt : ∀ S ∈ W.powerset.filter (fun S => Odd S.card ∧ 1 < S.card ∧ 1 < (W \ S).card),
      1 < ∑ e ∈ gcut ends F S, y e := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    refine lt_of_le_of_ne (hy.2.2.2 S hS.1 hS.2.1) ?_
    intro h
    exact hirr (Or.inr ⟨S, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, h.symm⟩)
  have hev : ∀ᶠ ε in nhds (0 : ℝ), (∀ e ∈ F, 0 < y e + ε * d e) ∧
      (∀ S ∈ W.powerset.filter (fun S => Odd S.card ∧ 1 < S.card ∧ 1 < (W \ S).card),
        1 < ∑ e ∈ gcut ends F S, y e + ε * ∑ e ∈ gcut ends F S, d e) := by
    refine Filter.Eventually.and ?_ ?_
    · rw [Filter.eventually_all_finset]
      intro e he
      have hc : Continuous fun ε : ℝ => y e + ε * d e := by fun_prop
      exact continuousAt_const.eventually_lt hc.continuousAt (by simpa using hpos e he)
    · rw [Filter.eventually_all_finset]
      intro S hS
      have hc : Continuous fun ε : ℝ =>
          ∑ e ∈ gcut ends F S, y e + ε * ∑ e ∈ gcut ends F S, d e := by fun_prop
      exact continuousAt_const.eventually_lt hc.continuousAt (by simpa using hnt S hS)
  obtain ⟨ε, hε, hε1, hε2⟩ := hev.exists_gt
  refine ⟨ε, hε, fun e he => ?_, fun e => ?_, fun v hv => ?_, fun S hS hodd => ?_⟩
  · simp [hy.1 e he, hd.1 e he]
  · by_cases he : e ∈ F
    · exact (hε1 e he).le
    · simp [hy.1 e he, hd.1 e he]
  · rw [sum_add_smul, hy.2.2.1 v hv, hd.2 v hv]; ring
  · rw [sum_add_smul]
    by_cases h1 : S.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
      have hv : v ∈ W := hS (Finset.mem_singleton_self v)
      rw [hy.2.2.1 v hv, hd.2 v hv]; norm_num
    by_cases h2 : (W \ S).card = 1
    · obtain ⟨v, hv'⟩ := Finset.card_eq_one.1 h2
      have hv : v ∈ W := Finset.sdiff_subset (hv' ▸ Finset.mem_singleton_self v)
      rw [← gcut_compl hV subset_rfl, hv', hy.2.2.1 v hv, hd.2 v hv]; norm_num
    have hodd' := odd_card_sdiff hS hW hodd
    have hS1 : 1 < S.card := by
      obtain ⟨k, hk⟩ := hodd; omega
    have hS2 : 1 < (W \ S).card := by
      obtain ⟨k, hk⟩ := hodd'; omega
    have := hε2 S (by rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨hS, hodd, hS1, hS2⟩)
    exact this.le

lemma exists_neg_of_ker (hV : Valid ends W F) {d : E → ℝ} (hd : Ker ends W F d) (hd0 : d ≠ 0) :
    ∃ e, d e < 0 := by
  by_contra h
  push Not at h
  apply hd0
  funext e
  by_cases he : e ∈ F
  · obtain ⟨a, b, -, ha, -, hab⟩ := hV.pair he
    have hsum := hd.2 a ha
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun e _ => h e)] at hsum
    exact hsum e ((mem_gcut_singleton hV subset_rfl).2 ⟨he, by simp [hab]⟩)
  · exact hd.1 e he

/-- Moving from an irreducible point along a nonzero kernel direction reaches a reducible
point. -/
lemma exists_reducible_along [DecidableEq V] (hV : Valid ends W F) {x d : E → ℝ}
    (hx : x ∈ Poly ends W F)
    (hirr : ¬ Reducible ends W F x) (hd : Ker ends W F d) (hd0 : d ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ x + t • d ∈ Poly ends W F ∧ Reducible ends W F (x + t • d) := by
  obtain ⟨e₀, he₀⟩ := exists_neg_of_ker hV hd hd0
  set T : Set ℝ := {t | 0 ≤ t ∧ x + t • d ∈ Poly ends W F} with hT
  have hbdd : BddAbove T := by
    refine ⟨x e₀ / -d e₀, fun t ht => ?_⟩
    have h := ht.2.2.1 e₀
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcl : IsClosed T := by
    have : T = Set.Ici 0 ∩ (fun t : ℝ => x + t • d) ⁻¹' Poly ends W F := rfl
    rw [this]
    exact isClosed_Ici.inter ((isClosed_poly ends W F).preimage (by fun_prop))
  have hne : T.Nonempty := ⟨0, le_rfl, by simpa using hx⟩
  have hmem := hcl.csSup_mem hne hbdd
  obtain ⟨ε, hε, hεmem⟩ := exists_pos_add_mem hV hx hirr hd
  have hpos : 0 < sSup T := lt_of_lt_of_le hε (le_csSup hbdd ⟨hε.le, hεmem⟩)
  refine ⟨sSup T, hpos, hmem.2, ?_⟩
  by_contra hred
  obtain ⟨ε', hε', hmem'⟩ := exists_pos_add_mem hV hmem.2 hred hd
  have : sSup T + ε' ∈ T := by
    refine ⟨by linarith, ?_⟩
    have heq : x + (sSup T + ε') • d = x + sSup T • d + ε' • d := by
      rw [add_smul, add_assoc]
    rw [heq]; exact hmem'
  have := le_csSup hbdd this
  linarith

/-! ### The injective case -/

lemma exists_ker_of_card_lt [Finite E] (hlt : W.card < F.card) :
    ∃ d, Ker ends W F d ∧ d ≠ 0 := by
  classical
  have := Fintype.ofFinite E
  let L : (E → ℝ) →ₗ[ℝ] (W → ℝ) × ((univ \ F : Finset E) → ℝ) :=
    (LinearMap.pi fun v : W => ∑ e ∈ gcut ends F {(v : V)}, LinearMap.proj e).prod
      (LinearMap.pi fun e : (univ \ F : Finset E) => LinearMap.proj (e : E))
  have hrank : Module.finrank ℝ ((W → ℝ) × ((univ \ F : Finset E) → ℝ)) <
      Module.finrank ℝ (E → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ]
    have := Finset.card_le_univ F
    omega
  obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt hrank
    (f := L))
  rw [LinearMap.mem_ker] at hd
  refine ⟨d, ⟨fun e he => ?_, fun v hv => ?_⟩, hd0⟩
  · have := congrArg (fun p => p.2 ⟨e, by simp [he]⟩) hd
    simpa [L] using this
  · have := congrArg (fun p => p.1 ⟨v, hv⟩) hd
    simpa [L] using this

lemma exists_pm_small (hV : Valid ends W F) {x : E → ℝ} (hx : x ∈ Poly ends W F)
    (hW4 : W.card ≤ 4) : ∃ M, IsPM ends W F M := by
  classical
  have hW := even_card_of_mem_poly hV hx
  rcases Nat.eq_zero_or_pos W.card with h0 | hpos
  · refine ⟨∅, Finset.empty_subset _, fun v hv => ?_⟩
    rw [Finset.card_eq_zero.1 h0] at hv
    simp at hv
  obtain ⟨a, ha⟩ := Finset.card_pos.1 hpos
  have hsa := hx.2.2.1 a ha
  obtain ⟨e, he, hxe⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsa]; norm_num :
    ∑ e ∈ gcut ends F {a}, x e ≠ 0)
  rw [mem_gcut_singleton hV subset_rfl] at he
  obtain ⟨heF, hae⟩ := he
  obtain ⟨b, hba, hbW, hab⟩ := hV.pair_of_mem heF hae
  have hxe' : 0 < x e := lt_of_le_of_ne (hx.2.1 e) (Ne.symm hxe)
  set A : Finset V := {a, b} with hA
  have hAW : A ⊆ W := by
    intro u hu; simp only [hA, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have hAcard : A.card = 2 := Finset.card_pair (Ne.symm hba)
  have hmemA : ∀ v, v ∈ ends e ↔ v ∈ A := by
    intro v; rw [hab]; simp [hA]
  obtain ⟨k, hk⟩ := hW
  have hcases : W.card = 2 ∨ W.card = 4 := by omega
  rcases hcases with h2 | h4
  · -- `W = {a, b}` and `{e}` is a perfect matching
    have hWA : W = A := (Finset.eq_of_subset_of_card_le hAW (by omega)).symm
    refine ⟨{e}, Finset.singleton_subset_iff.2 heF, fun v hv => ?_⟩
    rw [Finset.card_eq_one]
    refine ⟨e, ?_⟩
    ext e'
    rw [mem_gcut_singleton hV (Finset.singleton_subset_iff.2 heF), Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, (hmemA v).2 (hWA ▸ hv)⟩
  · set B := W \ A with hB
    have hBcard : B.card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card hAW
      rw [← hB] at this
      omega
    have hBW : B ⊆ W := Finset.sdiff_subset
    -- the inner weights of `A` and `B` agree
    have hA2 := sum_degree hV subset_rfl A x
    have hB2 := sum_degree hV subset_rfl B x
    rw [Finset.sum_congr rfl (fun v hv => hx.2.2.1 v (hAW hv))] at hA2
    rw [Finset.sum_congr rfl (fun v hv => hx.2.2.1 v (hBW hv))] at hB2
    rw [hB, gcut_compl hV subset_rfl] at hB2
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hA2 hB2
    rw [hAcard] at hA2
    rw [← hB, hBcard] at hB2
    have heA : e ∈ inside ends F A := by
      rw [mem_inside_of_pair hab]
      exact ⟨heF, by simp [hA], by simp [hA]⟩
    have hinA : x e ≤ ∑ e ∈ inside ends F A, x e :=
      Finset.single_le_sum (fun e _ => hx.2.1 e) heA
    have hinB : ∑ e ∈ inside ends F B, x e ≠ 0 := by
      push_cast at hA2 hB2
      linarith
    obtain ⟨g, hg, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hinB
    simp only [inside, Finset.mem_filter] at hg
    obtain ⟨hgF, hgB⟩ := hg
    obtain ⟨c, c', hcc', -, -, hgc⟩ := hV.pair hgF
    have hcB : c ∈ B := hgB c (by simp [hgc])
    have hc'B : c' ∈ B := hgB c' (by simp [hgc])
    have hmemB : ∀ v, v ∈ ends g ↔ v ∈ B := by
      intro v
      constructor
      · exact hgB v
      · intro hv
        by_contra hvg
        rw [hgc, Sym2.mem_iff, not_or] at hvg
        have hsub : ({v, c, c'} : Finset V) ⊆ B := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hvg.1, hvg.2]),
          Finset.card_pair hcc'] at this
        omega
    have hdisj : ∀ v, v ∈ A → v ∉ B := fun v hv hvB => (Finset.mem_sdiff.1 hvB).2 hv
    have heg : e ≠ g := by
      rintro rfl
      exact hdisj a (by simp [hA]) ((hmemB a).1 hae)
    have hMF : ({e, g} : Finset E) ⊆ F := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    refine ⟨{e, g}, hMF, fun v hv => ?_⟩
    rw [Finset.card_eq_one]
    by_cases hvA : v ∈ A
    · refine ⟨e, ?_⟩
      ext e'
      rw [mem_gcut_singleton hV hMF, Finset.mem_singleton]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rfl
        · exact absurd ((hmemB v).1 h) (hdisj v hvA)
      · rintro rfl; exact ⟨Or.inl rfl, (hmemA v).2 hvA⟩
    · have hvB : v ∈ B := Finset.mem_sdiff.2 ⟨hv, hvA⟩
      refine ⟨g, ?_⟩
      ext e'
      rw [mem_gcut_singleton hV hMF, Finset.mem_singleton]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · exact absurd ((hmemA v).1 h) hvA
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, (hmemB v).2 hvB⟩

/-- In an irreducible point of a multigraph with at least five vertices, every vertex has
degree at least three. -/
lemma three_le_card_gcut [DecidableEq V] (hV : Valid ends W F) {x : E → ℝ} (hx : x ∈ Poly ends W F)
    (hirr : ¬ Reducible ends W F x) (hW5 : 5 ≤ W.card) {v : V} (hv : v ∈ W) :
    3 ≤ (gcut ends F {v}).card := by
  classical
  by_contra hlt
  push Not at hlt
  set N : Finset V := insert v ((gcut ends F {v}).biUnion
    fun e => W.filter fun u => u ∈ ends e ∧ u ≠ v) with hN
  have hinner : ∀ e ∈ gcut ends F {v}, (W.filter fun u => u ∈ ends e ∧ u ≠ v).card ≤ 1 := by
    intro e he
    rw [mem_gcut_singleton hV subset_rfl] at he
    obtain ⟨b, -, -, hb⟩ := hV.pair_of_mem he.1 he.2
    apply Finset.card_le_one.2
    intro u hu u' hu'
    simp only [Finset.mem_filter, hb, Sym2.mem_iff] at hu hu'
    rcases hu.2.1 with h | h
    · exact absurd h hu.2.2
    rcases hu'.2.1 with h' | h'
    · exact absurd h' hu'.2.2
    rw [h, h']
  have hNcard : N.card ≤ 3 := by
    have h1 := Finset.card_insert_le v ((gcut ends F {v}).biUnion
      fun e => W.filter fun u => u ∈ ends e ∧ u ≠ v)
    have h2 := Finset.card_biUnion_le (s := gcut ends F {v})
      (t := fun e => W.filter fun u => u ∈ ends e ∧ u ≠ v)
    have h3 : ∑ e ∈ gcut ends F {v}, (W.filter fun u => u ∈ ends e ∧ u ≠ v).card ≤
        ∑ e ∈ gcut ends F {v}, 1 := Finset.sum_le_sum hinner
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h3
    rw [← hN] at h1
    omega
  have hNW : N ⊆ W := by
    intro u hu
    rw [hN, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨e, -, hu⟩
    · exact hv
    · exact (Finset.mem_filter.1 hu).1
  obtain ⟨S, hNS, hSW, hS3⟩ := Finset.exists_subsuperset_card_eq hNW hNcard (by omega)
  have hsub : gcut ends F {v} ⊆ inside ends F S := by
    intro e he
    have he' := (mem_gcut_singleton hV subset_rfl).1 he
    simp only [inside, Finset.mem_filter]
    refine ⟨he'.1, fun u hu => hNS ?_⟩
    by_cases huv : u = v
    · rw [huv, hN]; exact Finset.mem_insert_self _ _
    · rw [hN, Finset.mem_insert, Finset.mem_biUnion]
      exact Or.inr ⟨e, he, Finset.mem_filter.2 ⟨hV.sub e he'.1 u hu, hu, huv⟩⟩
  have hdeg := sum_degree hV subset_rfl S x
  rw [Finset.sum_congr rfl (fun u hu => hx.2.2.1 u (hSW hu))] at hdeg
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hS3] at hdeg
  have hin : 1 ≤ ∑ e ∈ inside ends F S, x e := by
    rw [← hx.2.2.1 v hv]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx.2.1 e)
  have hodd : Odd S.card := by rw [hS3]; decide
  have hge := hx.2.2.2 S hSW hodd
  apply hirr
  refine Or.inr ⟨S, hSW, hodd, by omega, ?_, ?_⟩
  · have := Finset.card_sdiff_add_card_eq_card hSW
    omega
  · push_cast at hdeg
    linarith

/-! ### The main induction -/

lemma inHull_step [Fintype E]
    (IH : ∀ (ends' : E → Sym2 V) (W' : Finset V) (F' : Finset E),
      W'.card + F'.card < W.card + F.card → Valid ends' W' F' →
        ∀ x ∈ Poly ends' W' F', InHull (IsPM ends' W' F') x)
    (hV : Valid ends W F) {x : E → ℝ} (hx : x ∈ Poly ends W F) :
    InHull (IsPM ends W F) x := by
  classical
  by_cases hred : Reducible ends W F x
  · exact inHull_of_reducible IH hV hx hred
  by_cases hk : ∃ d, Ker ends W F d ∧ d ≠ 0
  · obtain ⟨d, hd, hd0⟩ := hk
    have hd' : Ker ends W F (-d) :=
      ⟨fun e he => by simp [hd.1 e he], fun v hv => by simp [hd.2 v hv]⟩
    obtain ⟨t1, ht1, hm1, hr1⟩ := exists_reducible_along hV hx hred hd hd0
    obtain ⟨t2, ht2, hm2, hr2⟩ := exists_reducible_along hV hx hred hd' (neg_ne_zero.2 hd0)
    have h1 := inHull_of_reducible IH hV hm1 hr1
    have h2 := inHull_of_reducible IH hV hm2 hr2
    have hconv := h1.convex h2 (a := t2 / (t1 + t2)) (b := t1 / (t1 + t2)) (by positivity)
      (by positivity) (by field_simp; ring)
    convert hconv using 1
    funext e
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    field_simp
    ring
  push Not at hk
  have hFW : F.card ≤ W.card := by
    by_contra h
    obtain ⟨d, hd, hd0⟩ := exists_ker_of_card_lt (ends := ends) (lt_of_not_ge h)
    exact hd0 (hk d hd)
  by_cases hW4 : W.card ≤ 4
  · obtain ⟨M, hM⟩ := exists_pm_small hV hx hW4
    have hchi := chi_mem_poly hV hM
    have hker : Ker ends W F (chi M - x) := by
      refine ⟨fun e he => by simp [hchi.1 e he, hx.1 e he], fun v hv => ?_⟩
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hchi.2.2.1 v hv, hx.2.2.1 v hv, sub_self]
    have := hk _ hker
    rw [sub_eq_zero] at this
    rw [← this]
    exact InHull.of_mem hM
  · exfalso
    have hdeg := sum_degree (β := ℕ) hV subset_rfl W (fun _ => 1)
    rw [gcut_self hV subset_rfl, inside_self hV subset_rfl] at hdeg
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_empty, zero_add] at hdeg
    have h3 : ∑ v ∈ W, 3 ≤ ∑ v ∈ W, (gcut ends F {v}).card :=
      Finset.sum_le_sum fun v hv => three_le_card_gcut hV hx hred (by omega) hv
    simp only [Finset.sum_const, smul_eq_mul] at h3
    omega

/-- **Edmonds' theorem for multigraphs**: every point of the polytope is a convex combination
of perfect matchings. -/
theorem inHull_of_mem_poly [Fintype E] (ends : E → Sym2 V) (W : Finset V) (F : Finset E)
    (hV : Valid ends W F) {x : E → ℝ} (hx : x ∈ Poly ends W F) :
    InHull (IsPM ends W F) x := by
  suffices h : ∀ n : ℕ, ∀ (ends : E → Sym2 V) (W : Finset V) (F : Finset E),
      W.card + F.card = n → Valid ends W F → ∀ x ∈ Poly ends W F, InHull (IsPM ends W F) x from
    h _ ends W F rfl hV x hx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ends W F hn hV x hx
    exact inHull_step (fun ends' W' F' hlt hV' y hy => ih _ (hn ▸ hlt) ends' W' F' rfl hV' y hy)
      hV hx

end MatchingPolytope.Multi

namespace OpgPMGlue

open Finset SimpleGraph MatchingPolytope.Multi
open scoped Classical

/-- If a rational target vector is a real convex combination of rational vectors satisfying `Q`,
then it is also a rational convex combination of vectors satisfying `Q`. -/
private theorem exists_rat_convex_comb {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → κ → ℚ) (b : κ → ℚ) (Q : ι → Prop)
    (hw_ex : ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≠ 0 → Q i) ∧ (∑ i, w i = 1) ∧
      ∀ k, ∑ i, w i * (v i k : ℝ) = (b k : ℝ)) :
    ∃ q : ι → ℚ, (∀ i, 0 ≤ q i) ∧ (∀ i, q i ≠ 0 → Q i) ∧ (∑ i, q i = 1) ∧
      ∀ k, ∑ i, q i * v i k = b k := by
  let Good (w : ι → ℝ) : Prop :=
    (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≠ 0 → Q i) ∧ (∑ i, w i = 1) ∧
      ∀ k, ∑ i, w i * (v i k : ℝ) = (b k : ℝ)
  let supp (w : ι → ℝ) : Finset ι := univ.filter fun i => w i ≠ 0
  have hex_card : ∃ n : ℕ, ∃ w : ι → ℝ, Good w ∧ (supp w).card = n := by
    obtain ⟨w, hw⟩ := hw_ex
    exact ⟨(supp w).card, w, hw, rfl⟩
  let m := Nat.find hex_card
  obtain ⟨w₀, hw₀, hcard₀⟩ := Nat.find_spec hex_card
  have hmin : ∀ w : ι → ℝ, Good w → m ≤ (supp w).card :=
    fun w hw => Nat.find_min' hex_card ⟨w, hw, rfl⟩
  let S : Finset ι := supp w₀
  have hw₀_pos : ∀ i ∈ S, 0 < w₀ i := by
    intro i hi
    have hne : w₀ i ≠ 0 := (mem_filter.mp hi).2
    exact lt_of_le_of_ne (hw₀.1 i) (Ne.symm hne)
  have hw₀_zero : ∀ i, i ∉ S → w₀ i = 0 := by
    intro i hi
    by_contra hne
    exact hi (mem_filter.mpr ⟨mem_univ _, hne⟩)
  -- Claim 1: linear independence of the augmented columns on S over ℝ
  have hlin : ∀ c : ι → ℝ, (∀ i, i ∉ S → c i = 0) → (∑ i ∈ S, c i = 0) →
      (∀ k, ∑ i ∈ S, c i * (v i k : ℝ) = 0) → ∀ i ∈ S, c i = 0 := by
    intro c hc0 hcsum hcv
    by_contra hne_all
    push Not at hne_all
    obtain ⟨i₁, hi₁, hci₁⟩ := hne_all
    have hex_pos : ∃ c' : ι → ℝ, (∀ i, i ∉ S → c' i = 0) ∧ (∑ i ∈ S, c' i = 0) ∧
        (∀ k, ∑ i ∈ S, c' i * (v i k : ℝ) = 0) ∧ ∃ i ∈ S, 0 < c' i := by
      rcases lt_or_gt_of_ne hci₁ with hlt | hgt
      · refine ⟨fun i => -c i, fun i hi => by simp [hc0 i hi],
          by simp [sum_neg_distrib, hcsum],
          fun k => by simp [neg_mul, sum_neg_distrib, hcv k],
          i₁, hi₁, neg_pos.mpr hlt⟩
      · exact ⟨c, hc0, hcsum, hcv, i₁, hi₁, hgt⟩
    obtain ⟨d, hd0, hdsum, hdv, i₂, hi₂, hdi₂⟩ := hex_pos
    let P := S.filter fun i => 0 < d i
    have hPne : P.Nonempty := ⟨i₂, mem_filter.mpr ⟨hi₂, hdi₂⟩⟩
    obtain ⟨i₀, hi₀P, hi₀min⟩ := exists_min_image P (fun i => w₀ i / d i) hPne
    have hi₀S : i₀ ∈ S := (mem_filter.mp hi₀P).1
    have hdi₀ : 0 < d i₀ := (mem_filter.mp hi₀P).2
    let t : ℝ := w₀ i₀ / d i₀
    have ht_pos : 0 < t := div_pos (hw₀_pos i₀ hi₀S) hdi₀
    let w₁ (i : ι) : ℝ := w₀ i - t * d i
    have hw₁_zero_out : ∀ i, i ∉ S → w₁ i = 0 := by
      intro i hi
      simp [w₁, hw₀_zero i hi, hd0 i hi]
    have hw₁_i₀ : w₁ i₀ = 0 := by
      simp only [w₁, t]
      rw [div_mul_cancel₀ _ (ne_of_gt hdi₀), sub_self]
    have hw₁_nonneg : ∀ i, 0 ≤ w₁ i := by
      intro i
      by_cases hiS : i ∈ S
      · by_cases hdi : 0 < d i
        · have hiP : i ∈ P := mem_filter.mpr ⟨hiS, hdi⟩
          have hle : t ≤ w₀ i / d i := hi₀min i hiP
          have hmul : t * d i ≤ w₀ i := (le_div_iff₀ hdi).mp hle
          linarith
        · push Not at hdi
          have hmul : t * d i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hdi
          linarith [hw₀.1 i]
      · rw [hw₁_zero_out i hiS]
    have hw₁_good : Good w₁ := by
      refine ⟨hw₁_nonneg, ?_, ?_, ?_⟩
      · intro i hne
        have hiS : i ∈ S := by
          by_contra hi
          exact hne (hw₁_zero_out i hi)
        exact hw₀.2.1 i (mem_filter.mp hiS).2
      · have hd_all : ∑ i : ι, d i = 0 := by
          rw [← sum_subset (subset_univ S) (fun i _ hi => hd0 i hi), hdsum]
        calc ∑ i : ι, w₁ i
            = ∑ i : ι, w₀ i - t * ∑ i : ι, d i := by
                simp only [w₁, sum_sub_distrib, mul_sum]
          _ = 1 := by rw [hw₀.2.2.1, hd_all, mul_zero, sub_zero]
      · intro k
        have hdv_all : ∑ i : ι, d i * (v i k : ℝ) = 0 := by
          rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [hd0 i hi]), hdv k]
        calc ∑ i : ι, w₁ i * (v i k : ℝ)
            = ∑ i : ι, w₀ i * (v i k : ℝ) - t * ∑ i : ι, d i * (v i k : ℝ) := by
                simp only [w₁, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
          _ = (b k : ℝ) := by rw [hw₀.2.2.2 k, hdv_all, mul_zero, sub_zero]
    have hsub : supp w₁ ⊆ S.erase i₀ := by
      intro i hi
      have hne : w₁ i ≠ 0 := (mem_filter.mp hi).2
      have hiS : i ∈ S := by
        by_contra hnot
        exact hne (hw₁_zero_out i hnot)
      have hnei₀ : i ≠ i₀ := by
        intro heq
        subst heq
        exact hne hw₁_i₀
      exact mem_erase.mpr ⟨hnei₀, hiS⟩
    have hlt_card : (supp w₁).card < m := by
      have hm_eq : m = (supp w₀).card := hcard₀.symm
      rw [hm_eq]
      exact lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem hi₀S)
    exact absurd (hmin w₁ hw₁_good) (not_le_of_gt hlt_card)
  -- Claim 2: b_aug lies in the ℚ-linear span of the columns on S
  let Vaug (i : S) : κ ⊕ Unit → ℚ := Sum.elim (v i.1) (fun _ => 1)
  let baug : κ ⊕ Unit → ℚ := Sum.elim b (fun _ => 1)
  let T : (S → ℚ) →ₗ[ℚ] (κ ⊕ Unit → ℚ) :=
    { toFun := fun c j => ∑ i : S, c i * Vaug i j
      map_add' := fun c₁ c₂ => by ext j; simp [add_mul, sum_add_distrib]
      map_smul' := fun r c => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc] }
  have hmem : baug ∈ LinearMap.range T := by
    by_contra hnot
    let K := LinearMap.range T
    let u : (κ ⊕ Unit → ℚ) ⧸ K := K.mkQ baug
    have hu : u ≠ 0 := by
      intro h0
      exact hnot ((Submodule.Quotient.mk_eq_zero K).mp h0)
    let U := Submodule.span ℚ ({u} : Set ((κ ⊕ Unit → ℚ) ⧸ K))
    obtain ⟨U', hUU'⟩ := Submodule.exists_isCompl U
    let proj : ((κ ⊕ Unit → ℚ) ⧸ K) →ₗ[ℚ] U := U.projectionOnto U' hUU'
    let eU : ℚ ≃ₗ[ℚ] U := LinearEquiv.toSpanNonzeroSingleton ℚ ((κ ⊕ Unit → ℚ) ⧸ K) u hu
    let φ : (κ ⊕ Unit → ℚ) →ₗ[ℚ] ℚ := eU.symm.toLinearMap.comp (proj.comp K.mkQ)
    have hφK : ∀ x ∈ K, φ x = 0 := by
      intro x hx
      simp only [φ, LinearMap.comp_apply]
      have h0 : K.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hx
      rw [h0, map_zero, map_zero]
    have hφb : φ baug = 1 := by
      simp only [φ, LinearMap.comp_apply]
      have hpu : proj u = ⟨u, Submodule.mem_span_singleton_self u⟩ :=
        Submodule.projectionOnto_apply_left hUU' ⟨u, Submodule.mem_span_singleton_self u⟩
      change eU.symm (proj u) = 1
      rw [hpu]
      apply eU.injective
      rw [eU.apply_symm_apply]
      apply Subtype.ext
      change u = (1 : ℚ) • u
      simp
    let a (j : κ ⊕ Unit) : ℚ := φ (Pi.single j 1)
    have hφ_eq : ∀ x : κ ⊕ Unit → ℚ, φ x = ∑ j, x j * a j := by
      intro x
      have hx : x = ∑ j : κ ⊕ Unit, x j • Pi.single j (1 : ℚ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      simp [map_sum, map_smul, a, smul_eq_mul]
    have hφV : ∀ i : S, ∑ j, Vaug i j * a j = 0 := by
      intro i
      rw [← hφ_eq]
      apply hφK
      refine ⟨Pi.single i 1, ?_⟩
      ext j
      simp [T, Pi.single_apply]
    have hw₀_aug : ∀ j : κ ⊕ Unit, ∑ i : S, w₀ i.1 * (Vaug i j : ℝ) = (baug j : ℝ) := by
      intro j
      have hsum_S : ∀ f : ι → ℝ, (∀ i, i ∉ S → f i = 0) →
          ∑ i : S, f i.1 = ∑ i : ι, f i := by
        intro f hf
        rw [Finset.sum_coe_sort S f, sum_subset (subset_univ S) (fun i _ hi => hf i hi)]
      cases j with
      | inl k =>
        simpa [Vaug, baug] using (hsum_S (fun i => w₀ i * (v i k : ℝ))
          (fun i hi => by simp [hw₀_zero i hi])).trans (hw₀.2.2.2 k)
      | inr _ =>
        simpa [Vaug, baug] using (hsum_S w₀ hw₀_zero).trans hw₀.2.2.1
    have h1eq0 : (1 : ℝ) = 0 := by
      calc (1 : ℝ) = ((φ baug : ℚ) : ℝ) := by rw [hφb]; norm_num
        _ = ∑ j, (baug j : ℝ) * (a j : ℝ) := by
            rw [hφ_eq baug]; push_cast; rfl
        _ = ∑ j, (∑ i : S, w₀ i.1 * (Vaug i j : ℝ)) * (a j : ℝ) := by
            refine sum_congr rfl fun j _ => ?_; rw [hw₀_aug j]
        _ = ∑ i : S, w₀ i.1 * (∑ j, (Vaug i j : ℝ) * (a j : ℝ)) := by
            simp_rw [sum_mul, mul_sum, mul_assoc]
            rw [sum_comm]
        _ = ∑ i : S, w₀ i.1 * ((∑ j, Vaug i j * a j : ℚ) : ℝ) := by
            refine sum_congr rfl fun i _ => ?_; push_cast; rfl
        _ = 0 := by
            simp [hφV]
    norm_num at h1eq0
  obtain ⟨qS, hqS⟩ := hmem
  let q (i : ι) : ℚ := if h : i ∈ S then qS ⟨i, h⟩ else 0
  have hq_sum : ∑ i : ι, q i = 1 := by
    have h1 : ∑ i : ι, q i = ∑ i : S, qS i := by
      rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [q, hi]), ← Finset.sum_coe_sort S]
      refine sum_congr rfl fun i _ => by simp [q, i.2]
    rw [h1]
    have h2 := congrFun hqS (Sum.inr ())
    simpa [T, Vaug, baug] using h2
  have hq_eq : ∀ k, ∑ i : ι, q i * v i k = b k := by
    intro k
    have h1 : ∑ i : ι, q i * v i k = ∑ i : S, qS i * v i.1 k := by
      rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [q, hi]), ← Finset.sum_coe_sort S]
      refine sum_congr rfl fun i _ => by simp [q, i.2]
    rw [h1]
    have h2 := congrFun hqS (Sum.inl k)
    simpa [T, Vaug, baug] using h2
  -- Show (q i : ℝ) = w₀ i by Claim 1
  have hq_eq_w₀ : ∀ i ∈ S, (q i : ℝ) = w₀ i := by
    have hc := hlin (fun i => (q i : ℝ) - w₀ i)
      (fun i hi => by simp [q, hi, hw₀_zero i hi])
      (by
        have hqS' : ∑ i ∈ S, (q i : ℝ) = 1 := by
          rw [sum_subset (subset_univ S) (fun i _ hi => by simp [q, hi])]
          calc ∑ i : ι, (q i : ℝ) = ((∑ i : ι, q i : ℚ) : ℝ) := by push_cast; rfl
            _ = 1 := by rw [hq_sum]; norm_num
        have hwS' : ∑ i ∈ S, w₀ i = 1 := by
          rw [sum_subset (subset_univ S) (fun i _ hi => hw₀_zero i hi), hw₀.2.2.1]
        rw [sum_sub_distrib, hqS', hwS', sub_self])
      (fun k => by
        have hqS' : ∑ i ∈ S, (q i : ℝ) * (v i k : ℝ) = (b k : ℝ) := by
          rw [sum_subset (subset_univ S) (fun i _ hi => by simp [q, hi])]
          calc ∑ i : ι, (q i : ℝ) * (v i k : ℝ) = ((∑ i : ι, q i * v i k : ℚ) : ℝ) := by
                push_cast; rfl
            _ = (b k : ℝ) := by rw [hq_eq k]
        have hwS' : ∑ i ∈ S, w₀ i * (v i k : ℝ) = (b k : ℝ) := by
          rw [sum_subset (subset_univ S) (fun i _ hi => by simp [hw₀_zero i hi]), hw₀.2.2.2 k]
        simp only [sub_mul, sum_sub_distrib, hqS', hwS', sub_self])
    intro i hi
    linarith [hc i hi]
  refine ⟨q, ?_, ?_, hq_sum, hq_eq⟩
  · intro i
    by_cases hi : i ∈ S
    · exact Rat.cast_nonneg.mp (by rw [hq_eq_w₀ i hi]; exact hw₀.1 i)
    · simp [q, hi]
  · intro i hne
    have hi : i ∈ S := by
      by_contra hnot
      exact hne (by simp [q, hnot])
    exact hw₀.2.1 i (mem_filter.mp hi).2

/-- Given a rational convex combination of edge sets with weight `1/3` on every edge, clear
denominators to obtain a positive integer `n` and a family `Fin n → Finset E`. -/
private theorem exists_fin_family_of_rat {E : Type*} [Fintype E] [DecidableEq E]
    (Q : Finset E → Prop) (q : Finset E → ℚ)
    (hq_nonneg : ∀ M, 0 ≤ q M) (hq_supp : ∀ M, q M ≠ 0 → Q M)
    (hq_sum : ∑ M, q M = 1)
    (hq_eq : ∀ e : E, ∑ M, q M * (if e ∈ M then (1 : ℚ) else 0) = 1 / 3) :
    ∃ n : ℕ, 0 < n ∧ ∃ P : Fin n → Finset E,
      (∀ i, Q (P i)) ∧ ∀ e : E, 3 * (univ.filter fun i => e ∈ P i).card = n := by
  let D : ℕ := ∏ M : Finset E, (q M).den
  have hD_pos : 0 < D := Finset.prod_pos fun M _ => (q M).pos
  let cnt (M : Finset E) : ℕ := (q M).num.toNat * (D / (q M).den)
  have hcnt_cast : ∀ M : Finset E, (cnt M : ℚ) = q M * (D : ℚ) := by
    intro M
    have hnum_nonneg : 0 ≤ (q M).num := Rat.num_nonneg.mpr (hq_nonneg M)
    have hnum_cast : (((q M).num.toNat : ℕ) : ℚ) = ((q M).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
    have hdvd : (q M).den ∣ D := Finset.dvd_prod_of_mem _ (mem_univ M)
    have hden_ne : ((q M).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q M).den_nz
    have hmul_eq : (q M).den * (D / (q M).den) = D := Nat.mul_div_cancel' hdvd
    have hdiv_cast : ((D / (q M).den : ℕ) : ℚ) = (D : ℚ) / ((q M).den : ℚ) := by
      apply eq_div_of_mul_eq hden_ne
      rw [mul_comm]
      exact_mod_cast hmul_eq
    simp only [cnt, Nat.cast_mul, hnum_cast, hdiv_cast]
    rw [← mul_div_assoc, mul_comm ((q M).num : ℚ), mul_div_assoc, mul_comm (D : ℚ),
      Rat.num_div_den]
  have hsum_cnt : ∑ M : Finset E, cnt M = D := by
    have hq : ((∑ M : Finset E, cnt M : ℕ) : ℚ) = (D : ℚ) := by
      push_cast
      simp_rw [hcnt_cast]
      rw [← sum_mul, hq_sum, one_mul]
    exact_mod_cast hq
  have hedge_cnt : ∀ e : E, 3 * (∑ M : Finset E, if e ∈ M then cnt M else 0) = D := by
    intro e
    have hq : ((3 * (∑ M : Finset E, if e ∈ M then cnt M else 0) : ℕ) : ℚ) = (D : ℚ) := by
      push_cast
      have hrewrite : (∑ M : Finset E, if e ∈ M then (cnt M : ℚ) else 0) =
          (∑ M : Finset E, q M * (if e ∈ M then (1 : ℚ) else 0)) * (D : ℚ) := by
        rw [sum_mul]
        refine sum_congr rfl fun M _ => ?_
        by_cases he : e ∈ M <;> simp [he, hcnt_cast M]
      rw [hrewrite, hq_eq e]
      ring
    exact_mod_cast hq
  let Idx := Σ M : Finset E, Fin (cnt M)
  have hcard_idx : Fintype.card Idx = D := by
    simp [Idx, Fintype.card_sigma, hsum_cnt]
  let equiv : Fin D ≃ Idx := Fintype.equivOfCardEq (by simp [hcard_idx])
  let P : Fin D → Finset E := fun i => (equiv i).1
  refine ⟨D, hD_pos, P, ?_, ?_⟩
  · intro i
    have hpos : 0 < cnt (P i) := Fin.pos (equiv i).2
    have hne : q (P i) ≠ 0 := by
      intro h0
      have hcast := hcnt_cast (P i)
      rw [h0, zero_mul] at hcast
      have : cnt (P i) = 0 := by exact_mod_cast hcast
      omega
    exact hq_supp (P i) hne
  · intro e
    have hcard_eq : (univ.filter fun i : Fin D => e ∈ P i).card =
        ∑ M : Finset E, if e ∈ M then cnt M else 0 := by
      have hbij : (univ.filter fun i : Fin D => e ∈ P i).card =
          (univ.filter fun p : Idx => e ∈ p.1).card := by
        refine Finset.card_bij (fun i _ => equiv i) ?_ ?_ ?_
        · intro i hi
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
        · intro i₁ _ i₂ _ h
          exact equiv.injective h
        · intro p hp
          exact ⟨equiv.symm p, mem_filter.mpr ⟨mem_univ _, by simpa [P] using (mem_filter.mp hp).2⟩,
            equiv.apply_symm_apply p⟩
      rw [hbij]
      rw [show (univ.filter fun p : Idx => e ∈ p.1).card =
          ∑ p : Idx, if e ∈ p.1 then 1 else 0 by simp only [card_filter]]
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun M _ => ?_
      by_cases he : e ∈ M <;> simp [he]
    rw [hcard_eq, hedge_cnt e]

private lemma exists_pair_sym2 {V : Type*} (z : Sym2 V) : ∃ a b, z = s(a, b) := by
  induction z using Sym2.ind with
  | _ a b => exact ⟨a, b, rfl⟩

/-- A cut of size 1 in a finite simple graph must be a bridge. -/
private theorem isBridge_of_gcut_eq_singleton {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {e₀ : {e : Sym2 V // e ∈ G.edgeSet}}
    (hcut : gcut (Subtype.val : {e : Sym2 V // e ∈ G.edgeSet} → Sym2 V) univ S = {e₀}) :
    G.IsBridge e₀.1 := by
  have he₀_mem : e₀ ∈ gcut (Subtype.val : {e : Sym2 V // e ∈ G.edgeSet} → Sym2 V) univ S := by
    rw [hcut]; exact mem_singleton_self e₀
  simp only [gcut, mem_filter, mem_univ, true_and] at he₀_mem
  obtain ⟨⟨u, hu_mem, huS⟩, ⟨v, hv_mem, hvS⟩⟩ := he₀_mem
  have huv_ne : u ≠ v := fun h => hvS (h ▸ huS)
  have he₀_eq : e₀.1 = s(u, v) := by
    obtain ⟨a, b, hab⟩ := exists_pair_sym2 e₀.1
    rw [hab] at hu_mem hv_mem ⊢
    rw [Sym2.mem_iff] at hu_mem hv_mem
    rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
    · exact absurd rfl huv_ne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl huv_ne
  have hadj_uv : G.Adj u v := G.mem_edgeSet.mp (he₀_eq ▸ e₀.2)
  rw [he₀_eq]
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  have hstay : ∀ {a b : V}, (G.deleteEdges {s(u, v)}).Walk a b → a ∈ S → b ∈ S := by
    intro a b w'
    induction w' with
    | nil => exact id
    | @cons a c b hadj _ ih =>
      intro haS
      apply ih
      by_contra hcS
      rw [SimpleGraph.deleteEdges_adj] at hadj
      let e' : {e : Sym2 V // e ∈ G.edgeSet} := ⟨s(a, c), G.mem_edgeSet.mpr hadj.1⟩
      have he'_cut : e' ∈ gcut (Subtype.val : {e : Sym2 V // e ∈ G.edgeSet} → Sym2 V) univ S := by
        simp only [gcut, mem_filter, mem_univ, true_and]
        exact ⟨⟨a, by simp [e'], haS⟩, ⟨c, by simp [e'], hcS⟩⟩
      rw [hcut, mem_singleton] at he'_cut
      have hval : s(a, c) = s(u, v) := by
        calc s(a, c) = e'.1 := rfl
          _ = e₀.1 := congrArg Subtype.val he'_cut
          _ = s(u, v) := he₀_eq
      exact hadj.2 (Set.mem_singleton_iff.mpr hval)
  exact hvS (hstay w huS)

/-- Convert an `IsPM` edge-finset of `G` into a Mathlib `G.Subgraph` with `IsPerfectMatching`. -/
private def subOfPM {V : Type} [Fintype V] (G : SimpleGraph V)
    (M : Finset {e : Sym2 V // e ∈ G.edgeSet}) : G.Subgraph where
  verts := Set.univ
  Adj u v := ∃ e ∈ M, e.1 = s(u, v)
  adj_sub := by rintro u v ⟨e, _, he⟩; exact G.mem_edgeSet.mp (he ▸ e.2)
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨fun _ _ ⟨e, hM, he⟩ => ⟨e, hM, by rw [he, Sym2.eq_swap]⟩⟩

private theorem mem_edgeSet_subOfPM {V : Type} [Fintype V] (G : SimpleGraph V)
    (M : Finset {e : Sym2 V // e ∈ G.edgeSet}) (e : {e : Sym2 V // e ∈ G.edgeSet}) :
    e.1 ∈ (subOfPM G M).edgeSet ↔ e ∈ M := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    change (subOfPM G M).Adj u v ↔ ⟨s(u, v), he⟩ ∈ M
    simp only [subOfPM]
    constructor
    · rintro ⟨f, hfM, hfeq⟩
      have : f = ⟨s(u, v), he⟩ := Subtype.ext hfeq
      exact this ▸ hfM
    · intro hM
      exact ⟨⟨s(u, v), he⟩, hM, rfl⟩

private theorem isPerfectMatching_subOfPM {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    {M : Finset {e : Sym2 V // e ∈ G.edgeSet}}
    (hM : IsPM (Subtype.val : {e : Sym2 V // e ∈ G.edgeSet} → Sym2 V) univ univ M) :
    (subOfPM G M).IsPerfectMatching := by
  refine ⟨?_, fun _ => Set.mem_univ _⟩
  intro v _
  have h1 : (gcut (Subtype.val : {e : Sym2 V // e ∈ G.edgeSet} → Sym2 V) M {v}).card = 1 :=
    hM.2 v (mem_univ v)
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
  have he₀_mem : e₀ ∈ gcut (Subtype.val : {e : Sym2 V // e ∈ G.edgeSet} → Sym2 V) M {v} := by
    rw [he₀]; exact mem_singleton_self e₀
  simp only [gcut, mem_filter, mem_singleton] at he₀_mem
  obtain ⟨he₀M, ⟨a, ha_mem, ha_eq⟩, ⟨w, hw_mem, hw_ne⟩⟩ := he₀_mem
  subst ha_eq
  have he₀_eq : e₀.1 = s(a, w) := by
    obtain ⟨x, y, hxy⟩ := exists_pair_sym2 e₀.1
    rw [hxy] at ha_mem hw_mem ⊢
    rw [Sym2.mem_iff] at ha_mem hw_mem
    rcases ha_mem with rfl | rfl <;> rcases hw_mem with rfl | rfl
    · exact absurd rfl hw_ne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hw_ne
  refine ⟨w, ⟨e₀, he₀M, he₀_eq⟩, ?_⟩
  rintro w' ⟨e', he'M, he'eq⟩
  have hw'_ne : w' ≠ a := by
    intro h
    subst h
    exact G.not_isDiag_of_mem_edgeSet e'.2 (by rw [he'eq]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have he'_cut : e' ∈ gcut (Subtype.val : {e : Sym2 V // e ∈ G.edgeSet} → Sym2 V) M {a} := by
    simp only [gcut, mem_filter, mem_singleton]
    exact ⟨he'M, ⟨a, by simp [he'eq], rfl⟩, ⟨w', by simp [he'eq], hw'_ne⟩⟩
  rw [he₀, mem_singleton] at he'_cut
  have hsym : s(a, w') = s(a, w) := by
    calc s(a, w') = e'.1 := he'eq.symm
      _ = e₀.1 := congrArg Subtype.val he'_cut
      _ = s(a, w) := he₀_eq
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact absurd h.symm hw_ne

/-- Main glue theorem (parametric on `MatchingPolytope.Multi.sum_degree` and `inHull_of_mem_poly`). -/
theorem solve_H1 :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
      ∀ M : G.Subgraph, M.IsPerfectMatching →
      ∃ n : ℕ, 0 < n ∧ ∃ P : Fin n → G.Subgraph,
        (∀ i, (P i).IsPerfectMatching) ∧
        ∀ e ∈ M.edgeSet, 3 * (univ.filter fun i => e ∈ (P i).edgeSet).card ≤ n := by
  intro V _ G _ hreg hnb M _
  let E := {e : Sym2 V // e ∈ G.edgeSet}
  let ends : E → Sym2 V := Subtype.val
  have hV : Valid ends (univ : Finset V) (univ : Finset E) :=
    ⟨fun _ _ _ _ => mem_univ _, fun e _ => G.not_isDiag_of_mem_edgeSet e.2⟩
  have hdeg3 : ∀ v : V, (gcut ends (univ : Finset E) {v}).card = 3 := by
    intro v
    have hbij : (gcut ends (univ : Finset E) {v}).card = (G.incidenceFinset v).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        simp only [gcut, mem_filter, mem_univ, true_and, mem_singleton] at he
        rw [SimpleGraph.mem_incidenceFinset]
        obtain ⟨⟨a, ha, rfl⟩, _⟩ := he
        exact ⟨e.2, ha⟩
      · intro e₁ _ e₂ _ h
        exact Subtype.ext h
      · intro e he
        rw [SimpleGraph.mem_incidenceFinset] at he
        have he1 : e ∈ G.edgeSet := he.1
        have hnotdiag := G.not_isDiag_of_mem_edgeSet he1
        obtain ⟨a, b, hab⟩ := exists_pair_sym2 e
        rw [hab] at he hnotdiag
        have hne : a ≠ b := fun h => hnotdiag (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
        have hvab : v = a ∨ v = b := Sym2.mem_iff.mp he.2
        refine ⟨⟨e, he1⟩, ?_, rfl⟩
        simp only [gcut, mem_filter, mem_univ, true_and, mem_singleton, ends]
        refine ⟨⟨v, hab ▸ he.2, rfl⟩, ?_⟩
        rcases hvab with rfl | rfl
        · exact ⟨b, by simp [hab], hne.symm⟩
        · exact ⟨a, by simp [hab], hne⟩
    rw [hbij, SimpleGraph.card_incidenceFinset_eq_degree, hreg v]
  have hodd_cut : ∀ S : Finset V, Odd S.card → 3 ≤ (gcut ends (univ : Finset E) S).card := by
    intro S hSodd
    have hdeg := MatchingPolytope.Multi.sum_degree (β := ℕ) hV subset_rfl S (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hdeg3] at hdeg
    have hcard_odd : Odd (gcut ends (univ : Finset E) S).card := by
      obtain ⟨k, hk⟩ := hSodd
      refine ⟨3 * k + 1 - (inside ends (univ : Finset E) S).card, ?_⟩
      omega
    have hne1 : (gcut ends (univ : Finset E) S).card ≠ 1 := by
      intro h1
      obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
      exact hnb e₀.1 e₀.2 (isBridge_of_gcut_eq_singleton G he₀)
    obtain ⟨k, hk⟩ := hcard_odd
    omega
  let x₀ : E → ℝ := fun _ => (1 / 3 : ℝ)
  have hx₀ : x₀ ∈ Poly ends (univ : Finset V) (univ : Finset E) := by
    refine ⟨fun e he => (he (mem_univ e)).elim, fun _ => by norm_num [x₀], ?_, ?_⟩
    · intro v _
      simp only [x₀, Finset.sum_const, nsmul_eq_mul, hdeg3 v]
      norm_num
    · intro S _ hSodd
      simp only [x₀, Finset.sum_const, nsmul_eq_mul]
      have h3 : (3 : ℝ) ≤ ((gcut ends (univ : Finset E) S).card : ℝ) := by
        exact_mod_cast hodd_cut S hSodd
      linarith
  obtain ⟨w, hw_nn, hw_pm, hw_sum, hw_eq⟩ := MatchingPolytope.Multi.inHull_of_mem_poly ends univ univ hV hx₀
  have hw_coord : ∀ e : E, ∑ M' : Finset E, w M' * (((if e ∈ M' then (1 : ℚ) else 0) : ℚ) : ℝ) =
      ((1 / 3 : ℚ) : ℝ) := by
    intro e
    have h := congrFun hw_eq e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, chi, x₀] at h
    calc ∑ M' : Finset E, w M' * (((if e ∈ M' then (1 : ℚ) else 0) : ℚ) : ℝ)
        = ∑ M' : Finset E, w M' * (if e ∈ M' then (1 : ℝ) else 0) := by
            refine sum_congr rfl fun M' _ => ?_
            by_cases he : e ∈ M' <;> simp [he]
      _ = (1 / 3 : ℝ) := by
          rw [← h]
          refine sum_congr rfl fun M' _ => ?_
          by_cases he : e ∈ M' <;> simp [he]
      _ = ((1 / 3 : ℚ) : ℝ) := by norm_num
  obtain ⟨q, hq_nn, hq_pm, hq_sum, hq_eq⟩ := exists_rat_convex_comb
    (fun (M' : Finset E) (e : E) => if e ∈ M' then (1 : ℚ) else 0)
    (fun _ : E => (1 / 3 : ℚ))
    (IsPM ends univ univ)
    ⟨w, hw_nn, hw_pm, hw_sum, hw_coord⟩
  obtain ⟨n, hn_pos, Pfin, hPfin_pm, hPfin_cnt⟩ := exists_fin_family_of_rat
    (IsPM ends univ univ) q hq_nn hq_pm hq_sum hq_eq
  refine ⟨n, hn_pos, fun i => subOfPM G (Pfin i),
    fun i => isPerfectMatching_subOfPM G (hPfin_pm i), ?_⟩
  intro e heM
  let e' : E := ⟨e, M.edgeSet_subset heM⟩
  have hfilt : (univ.filter fun i : Fin n => e ∈ (subOfPM G (Pfin i)).edgeSet) =
      (univ.filter fun i : Fin n => e' ∈ Pfin i) := by
    ext i
    simp [mem_edgeSet_subOfPM G (Pfin i) e', e']
  rw [hfilt]
  exact le_of_eq (by convert hPfin_cnt e')

end OpgPMGlue

theorem OMA.solution : OMA.R_opg_intersecting_two_perfect_matchings_R1_H2_R2.H1 :=
  OpgPMGlue.solve_H1
