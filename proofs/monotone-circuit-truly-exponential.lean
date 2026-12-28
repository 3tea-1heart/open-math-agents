import OMAStatements.S_monotone_circuit_truly_exponential
import Mathlib

/- 单调电路下界及 LogFun 演算改编自 Claude, note 000153 (CC0 1.0)
https://github.com/anthropics/crypto-notes/tree/main/notes/000153-matching-monotone-exponential
及同仓库 note 000017 中的 Shared 数学库。 -/
noncomputable section

-- MonotoneMatching/Definitions.lean
section
namespace MonotoneMatching
open Finset
inductive Gate (ι G : Type)
  | input (i : ι)
  | and (children : Set G)
  | or (children : Set G)
def Gate.children {ι G : Type} : Gate ι G → Set G
  | .input _ => ∅
  | .and s | .or s => s
structure MonotoneCircuit (ι : Type) where
  size : ℕ
  gate : Fin size → Gate ι (Fin size)
  acyclic : ∀ g, ∀ g' ∈ (gate g).children, g' < g
  output : Fin size
namespace MonotoneCircuit
variable {ι : Type}
inductive Fires (C : MonotoneCircuit ι) (X : Set ι) : Fin C.size → Prop
  | input {g i} : C.gate g = .input i → i ∈ X → Fires C X g
  | and {g s} : C.gate g = .and s → (∀ g' ∈ s, Fires C X g') → Fires C X g
  | or {g s g'} : C.gate g = .or s → g' ∈ s → Fires C X g' → Fires C X g
def Accepts (C : MonotoneCircuit ι) (X : Set ι) : Prop := C.Fires X C.output
def Decides (C : MonotoneCircuit ι) (P : Set ι → Prop) : Prop := ∀ X, C.Accepts X ↔ P X
def DecidesWithin (C : MonotoneCircuit ι) (Γ : Set ι) (P : Set ι → Prop) : Prop := ∀ X ⊆ Γ, (C.Accepts X ↔ P X)
def DecidesClique {V : Type} (C : MonotoneCircuit (Sym2 V)) (k : ℕ) : Prop :=
  ∀ G : SimpleGraph V, C.Accepts G.edgeSet ↔ ∃ s, G.IsNClique k s
end MonotoneCircuit
def NeedsExponentialSize {ι : ℕ → Type} (Task : ∀ n, MonotoneCircuit (ι n) → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ C, Task n C → (2 : ℝ) ^ (c * n) ≤ C.size
structure SpanProgram (F ι : Type) [Field F] where
  (size dim : ℕ)
  vector : Fin size → Fin dim → F
  label : Fin size → ι
  target : Fin dim → F
  target_ne_zero : target ≠ 0
def SpanProgram.Accepts {F ι : Type} [Field F] (S : SpanProgram F ι) (X : Set ι) : Prop :=
  S.target ∈ Submodule.span F (S.vector '' {r | S.label r ∈ X})
abbrev BipartiteGraph (V : Type) := Set (V × V)
section
variable {V : Type}
def toSimpleGraph (X : BipartiteGraph V) : SimpleGraph (V ⊕ V) := .fromEdgeSet ((fun e => s(.inl e.1, .inr e.2)) '' X)
def HasPerfectMatching (X : BipartiteGraph V) : Prop := ∃ M : (toSimpleGraph X).Subgraph, M.IsPerfectMatching
def IsPerfectMatching (M : BipartiteGraph V) : Prop := (⊤ : (toSimpleGraph M).Subgraph).IsPerfectMatching
open Classical in
def DegreeAtMost [Fintype V] (Γ : BipartiteGraph V) (Δ : ℕ) : Prop := (toSimpleGraph Γ).maxDegree ≤ Δ
def AllComponentsEven [Finite V] (X : BipartiteGraph V) : Prop := ∀ K : (toSimpleGraph X).ConnectedComponent, Even K.supp.ncard
def HasSurplus (X : BipartiteGraph V) : Prop := ∃ L R : Finset V, (∀ e ∈ X, e.1 ∈ L ↔ e.2 ∈ R) ∧ #R = #L + 1
def MonotoneCircuit.Separates (C : MonotoneCircuit (V × V)) (Γ : BipartiteGraph V) : Prop :=
  (∀ M ⊆ Γ, IsPerfectMatching M → C.Accepts M) ∧ ∀ X ⊆ Γ, HasSurplus X → ¬C.Accepts X
def SpansOnes (F : Type) [Field F] [DecidableEq V] (X : BipartiteGraph V) : Prop :=
  (1 : V ⊕ V → F) ∈ Submodule.span F ((fun e => Pi.single (.inl e.1) 1 + Pi.single (.inr e.2) 1) '' X)
end
end MonotoneMatching
end

-- MonotoneMatching/Circuits/Basic.lean
section
namespace MonotoneMatching.MonotoneCircuit
variable {ι : Type} {C : MonotoneCircuit ι} {X Y : Set ι} {g : Fin C.size}
theorem fires_input {i : ι} (h : C.gate g = .input i) : C.Fires X g ↔ i ∈ X :=
  ⟨by rintro (⟨h', hi⟩ | ⟨h'⟩ | ⟨h'⟩) <;> cases h.symm.trans h'; exact hi, .input h⟩
theorem fires_and {s : Set (Fin C.size)} (h : C.gate g = .and s) : C.Fires X g ↔ ∀ g' ∈ s, C.Fires X g' :=
  ⟨by rintro (⟨h'⟩ | ⟨h', all⟩ | ⟨h'⟩) <;> cases h.symm.trans h'; exact all, .and h⟩
theorem fires_or {s : Set (Fin C.size)} (h : C.gate g = .or s) : C.Fires X g ↔ ∃ g' ∈ s, C.Fires X g' :=
  ⟨by rintro (⟨h'⟩ | ⟨h'⟩ | ⟨h', child, fires⟩) <;> cases h.symm.trans h'; exact ⟨_, child, fires⟩,
    fun ⟨_, child, fires⟩ => .or h child fires⟩
theorem gate_induction (C : MonotoneCircuit ι) {motive : Fin C.size → Prop}
    (input : ∀ g i, C.gate g = .input i → motive g)
    (and : ∀ g s, C.gate g = .and s → (∀ g' ∈ s, motive g') → motive g)
    (or : ∀ g s, C.gate g = .or s → (∀ g' ∈ s, motive g') → motive g) (g : Fin C.size) : motive g :=
  match h : C.gate g with
  | .input i => input g i h
  | .and s => and g s h fun g' _ => gate_induction C input and or g'
  | .or s => or g s h fun g' _ => gate_induction C input and or g'
termination_by g.val
decreasing_by all_goals exact C.acyclic g g' (by rwa [h])
theorem Fires.mono (h : C.Fires X g) (hXY : X ⊆ Y) : C.Fires Y g := by
  induction h with
  | input h hi => exact .input h (hXY hi)
  | and h _ ih => exact .and h ih
  | or h child _ ih => exact .or h child ih
theorem Accepts.mono (h : C.Accepts X) (hXY : X ⊆ Y) : C.Accepts Y := Fires.mono h hXY
end MonotoneMatching.MonotoneCircuit
end

-- MonotoneMatching/Circuits/Projection.lean
section
namespace MonotoneMatching
variable {ι κ G : Type}
def IsProjection (Φ : Set κ → Set ι) : Prop := ∀ i, (∃ b : Prop, ∀ X, i ∈ Φ X ↔ b) ∨ ∃ j, ∀ X, i ∈ Φ X ↔ j ∈ X
def Gate.project (φ : ι → κ ⊕ Bool) : Gate ι G → Gate κ G
  | .input i =>
    match φ i with
    | .inl j => .input j
    | .inr true => .and ∅
    | .inr false => .or ∅
  | .and s => .and s
  | .or s => .or s
theorem Gate.children_project (φ : ι → κ ⊕ Bool) : ∀ g : Gate ι G, (g.project φ).children = g.children
  | .input i => by rw [project]; split <;> rfl
  | .and _ | .or _ => rfl
namespace MonotoneCircuit
abbrev project (C : MonotoneCircuit ι) (φ : ι → κ ⊕ Bool) : MonotoneCircuit κ where
  size := C.size
  gate g := (C.gate g).project φ
  acyclic g := by rw [Gate.children_project]; exact C.acyclic g
  output := C.output
theorem fires_project (C : MonotoneCircuit ι) (φ : ι → κ ⊕ Bool) (X : Set κ) (g : Fin C.size) :
    (C.project φ).Fires X g ↔ C.Fires {i | (φ i).elim (· ∈ X) (· = true)} g := by
  induction g using C.gate_induction with
  | input g i h =>
    have h' : (C.project φ).gate g = (Gate.input i).project φ := congrArg (Gate.project φ) h
    rw [fires_input h]
    rcases hφ : φ i with j | _ | _ <;> simp only [Gate.project, hφ] at h'
    · simp [fires_input (C := C.project φ) h', hφ]
    · simp [fires_or (C := C.project φ) h', hφ]
    · simp [fires_and (C := C.project φ) h', hφ]
  | and g s h ih =>
    rw [fires_and h, fires_and (C := C.project φ) (congrArg (Gate.project φ) h)]
    exact forall₂_congr ih
  | or g s h ih =>
    rw [fires_or h, fires_or (C := C.project φ) (congrArg (Gate.project φ) h)]
    exact exists_congr fun g' => and_congr_right (ih g')
theorem exists_projection (C : MonotoneCircuit ι) {Φ : Set κ → Set ι} (hΦ : IsProjection Φ) :
    ∃ C' : MonotoneCircuit κ, C'.size = C.size ∧ ∀ X, C'.Accepts X ↔ C.Accepts (Φ X) := by
  classical
  have source (i : ι) : ∃ s : κ ⊕ Bool, ∀ X, i ∈ Φ X ↔ s.elim (· ∈ X) (· = true) := by
    obtain ⟨b, hb⟩ | ⟨j, hj⟩ := hΦ i
    · exact ⟨.inr (decide b), by simpa using hb⟩
    · exact ⟨.inl j, hj⟩
  choose φ hφ using source
  refine ⟨C.project φ, rfl, fun X => ?_⟩
  rw [show Φ X = {i | (φ i).elim (· ∈ X) (· = true)} from Set.ext fun i => hφ i X]
  exact C.fires_project φ X C.output
end MonotoneCircuit
end MonotoneMatching
end

-- MonotoneMatching/Graph/Bipartite.lean
section
namespace MonotoneMatching
open SimpleGraph
variable {V : Type} {Γ X Y M : BipartiteGraph V} {u w : V} {Δ : ℕ}
@[simp] theorem adj_inl_inr : (toSimpleGraph X).Adj (.inl u) (.inr w) ↔ (u, w) ∈ X := by simp [toSimpleGraph]
@[simp] theorem adj_inr_inl : (toSimpleGraph X).Adj (.inr w) (.inl u) ↔ (u, w) ∈ X := by simp [toSimpleGraph]
@[simp] theorem not_adj_inl_inl : ¬(toSimpleGraph X).Adj (.inl u) (.inl w) := by simp [toSimpleGraph]
@[simp] theorem not_adj_inr_inr : ¬(toSimpleGraph X).Adj (.inr u) (.inr w) := by simp [toSimpleGraph]
theorem isPerfectMatching_perm (σ : Equiv.Perm V) : IsPerfectMatching {e : V × V | σ e.1 = e.2} :=
  Subgraph.isPerfectMatching_iff.2 fun
    | .inl u => ⟨.inr (σ u), by simp, by simp⟩
    | .inr w => ⟨.inl (σ.symm w), by simp, by simp [Equiv.eq_symm_apply]⟩
theorem IsPerfectMatching.hasPerfectMatching (h : IsPerfectMatching M) : HasPerfectMatching M := ⟨⊤, h⟩
theorem HasPerfectMatching.mono (h : HasPerfectMatching X) (hXY : X ⊆ Y) : HasPerfectMatching Y :=
  let ⟨M, perfect⟩ := h
  ⟨{ M with adj_sub := fun edge => fromEdgeSet_mono (Set.image_mono hXY) (M.adj_sub edge) }, perfect⟩
theorem hasPerfectMatching_iff : HasPerfectMatching X ↔ ∃ σ : Equiv.Perm V, ∀ u, (u, σ u) ∈ X := by
  refine ⟨fun ⟨M, perfect⟩ => ?_, fun ⟨σ, edges⟩ => (isPerfectMatching_perm σ).hasPerfectMatching.mono ?_⟩
  · rw [Subgraph.isPerfectMatching_iff] at perfect
    have left (u) : ∃ w, M.Adj (.inl u) (.inr w) :=
      (Sum.exists.1 (perfect (.inl u)).exists).resolve_left fun ⟨_, edge⟩ => not_adj_inl_inl edge.adj_sub
    have right (w) : ∃ u, M.Adj (.inr w) (.inl u) :=
      (Sum.exists.1 (perfect (.inr w)).exists).resolve_right fun ⟨_, edge⟩ => not_adj_inr_inr edge.adj_sub
    choose f hf using left
    choose g hg using right
    exact ⟨⟨f, g, fun u => Sum.inl_injective ((perfect _).unique (hg _) (hf u).symm),
      fun w => Sum.inr_injective ((perfect _).unique (hf _) (hg w).symm)⟩, fun u => adj_inl_inr.1 (hf u).adj_sub⟩
  · rintro ⟨u, w⟩ (rfl : σ u = w)
    exact edges u
theorem HasPerfectMatching.exists_subset (h : HasPerfectMatching X) : ∃ M ⊆ X, IsPerfectMatching M := by
  obtain ⟨σ, edges⟩ := hasPerfectMatching_iff.1 h
  refine ⟨_, ?_, isPerfectMatching_perm σ⟩
  rintro ⟨u, w⟩ (rfl : σ u = w)
  exact edges u
theorem HasSurplus.not_hasPerfectMatching (h : HasSurplus X) : ¬HasPerfectMatching X := by
  rw [hasPerfectMatching_iff]
  rintro ⟨σ, edges⟩
  obtain ⟨L, R, closed, surplus⟩ := h
  have : L.card = R.card := Finset.card_equiv σ fun u => closed _ (edges u)
  omega
variable [Fintype V]
theorem degreeAtMost_iff : DegreeAtMost Γ Δ ↔ (∀ u, {w | (u, w) ∈ Γ}.ncard ≤ Δ) ∧ ∀ w, {u | (u, w) ∈ Γ}.ncard ≤ Δ := by
  classical
  have degree (a) : (toSimpleGraph Γ).degree a = ((toSimpleGraph Γ).neighborSet a).ncard := by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have row (u) : (toSimpleGraph Γ).neighborSet (.inl u) = .inr '' {w | (u, w) ∈ Γ} := by ext (_ | _) <;> simp
  have column (w) : (toSimpleGraph Γ).neighborSet (.inr w) = .inl '' {u | (u, w) ∈ Γ} := by ext (_ | _) <;> simp
  trans ∀ a, (toSimpleGraph Γ).degree a ≤ Δ
  · exact ⟨fun h a => (degree_le_maxDegree _ a).trans h, maxDegree_le_of_forall_degree_le _ _⟩
  · simp only [Sum.forall, degree, row, column, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
theorem DegreeAtMost.ncard_le {n : ℕ} {Γ : BipartiteGraph (Fin n)} (degree : DegreeAtMost Γ Δ) : Γ.ncard ≤ Δ * n := calc
  Γ.ncard = Nat.card (Σ u, {w | (u, w) ∈ Γ}) := Nat.card_congr (Equiv.setProdEquivSigma Γ)
  _ = ∑ u, {w | (u, w) ∈ Γ}.ncard := Nat.card_sigma
  _ ≤ ∑ _u : Fin n, Δ := Finset.sum_le_sum fun u _ => (degreeAtMost_iff.1 degree).1 u
  _ = Δ * n := by simp [mul_comm]
end MonotoneMatching
end

-- MonotoneMatching/Graph/Hardness.lean
section
namespace MonotoneMatching
open Finset
variable {V W : Type}
def HardToSeparate (Γ : BipartiteGraph V) (s : ℕ) : Prop := ∀ C : MonotoneCircuit (V × V), C.Separates Γ → s < C.size
theorem MonotoneCircuit.DecidesWithin.separates {C : MonotoneCircuit (V × V)} {Γ : BipartiteGraph V}
    (h : C.DecidesWithin Γ HasPerfectMatching) : C.Separates Γ :=
  ⟨fun M hM perfect => (h M hM).2 perfect.hasPerfectMatching,
    fun X hX surplus accepts => surplus.not_hasPerfectMatching ((h X hX).1 accepts)⟩
theorem HardToSeparate.reduce {Γ : BipartiteGraph V} {Γ' : BipartiteGraph W} {s : ℕ} (h : HardToSeparate Γ s)
    (Φ : BipartiteGraph V → BipartiteGraph W) (projection : IsProjection Φ) (subgraph : ∀ X ⊆ Γ, Φ X ⊆ Γ')
    (matching : ∀ X ⊆ Γ, HasPerfectMatching X → HasPerfectMatching (Φ X)) (surplus : ∀ X, HasSurplus X → HasSurplus (Φ X)) :
    HardToSeparate Γ' s := by
  rintro C ⟨accepts, rejects⟩
  obtain ⟨C', size, same⟩ := C.exists_projection projection
  refine size ▸ h C' ⟨fun M hM perfect => ?_, fun X hX hs => ?_⟩
  · obtain ⟨M', hM', perfect'⟩ := (matching M hM perfect.hasPerfectMatching).exists_subset
    exact (same M).2 ((accepts M' (hM'.trans (subgraph M hM)) perfect').mono hM')
  · exact mt (same X).1 (rejects _ (subgraph X hX) (surplus X hs))
theorem HardToSeparate.embed {Γ : BipartiteGraph V} {Γ' : BipartiteGraph W} {s : ℕ} (h : HardToSeparate Γ s)
    (f : V ↪ W) (edges : ∀ e ∈ Γ, (f e.1, f e.2) ∈ Γ') (twins : ∀ w ∉ Set.range f, (w, w) ∈ Γ') : HardToSeparate Γ' s := by
  apply h.reduce fun X => {e | (∃ u w, (u, w) ∈ X ∧ e = (f u, f w)) ∨ ∃ w ∉ Set.range f, e = (w, w)}
  case projection =>
    intro e
    by_cases old : ∃ u w, e = (f u, f w)
    · obtain ⟨u, w, rfl⟩ := old
      refine .inr ⟨(u, w), fun X => ⟨?_, fun hX => .inl ⟨u, w, hX, rfl⟩⟩⟩
      rintro (⟨u', w', hX, eq⟩ | ⟨w', new, eq⟩)
      · rwa [f.injective (Prod.mk.inj eq).1, f.injective (Prod.mk.inj eq).2]
      · exact (new ⟨u, (Prod.mk.inj eq).1⟩).elim
    · exact .inl ⟨_, fun X => or_iff_right fun ⟨u, w, _, eq⟩ => old ⟨u, w, eq⟩⟩
  case subgraph =>
    rintro X hX e (⟨u, w, edge, rfl⟩ | ⟨w, new, rfl⟩)
    exacts [edges _ (hX edge), twins w new]
  case matching =>
    simp only [hasPerfectMatching_iff]
    rintro X - ⟨σ, hσ⟩
    refine ⟨σ.viaEmbedding f, fun w => ?_⟩
    by_cases old : w ∈ Set.range f
    · obtain ⟨u, rfl⟩ := old
      exact .inl ⟨u, σ u, hσ u, congrArg _ (σ.viaEmbedding_apply f u)⟩
    · exact .inr ⟨w, old, congrArg _ (σ.viaEmbedding_apply_of_notMem f w old)⟩
  case surplus =>
    rintro X ⟨L, R, closed, surplus⟩
    refine ⟨L.map f, R.map f, ?_, by rwa [card_map, card_map]⟩
    rintro e (⟨u, w, edge, rfl⟩ | ⟨w, new, rfl⟩)
    · simpa using closed _ edge
    · have outside (S : Finset V) : w ∉ S.map f := fun hw => new ((mem_map.1 hw).imp fun _ => And.right)
      exact iff_of_false (outside L) (outside R)
end MonotoneMatching
end

-- MonotoneMatching/Graph/Pigeons.lean
section
namespace MonotoneMatching
open Finset Equiv
variable {A P : Type}
def nb (π : A → Perm P) : P ⊕ P → A → P ⊕ P
  | .inl p, i => .inr (π i p)
  | .inr h, i => .inl ((π i).symm h)
structure Expands [Fintype A] [Fintype P] [DecidableEq P] (π : A → Perm P) : Prop where
  pigeons : ∀ T : Finset P, 9 * #T ≤ Fintype.card P → 3 * #T ≤ #(T.biUnion fun p => univ.image fun i => π i p)
  holes : ∀ T : Finset P, 9 * #T ≤ Fintype.card P → 3 * #T ≤ #(T.biUnion fun h => univ.image fun i => (π i).symm h)
def Violates (π : A → Perm P) (h₀ : P) (z : P ⊕ P → A) (e : P × A) : Prop :=
  ¬(z (.inl e.1) = e.2 ↔ π e.2 e.1 ≠ h₀ ∧ z (.inr (π e.2 e.1)) = e.2)
def blowUp (π : A → Perm P) (T : Type) : BipartiteGraph ((P ⊕ P) × T) := {e | e.1.1 = e.2.1 ∨ ∃ i, nb π e.1.1 i = e.2.1}
end MonotoneMatching
end

-- Shared/Probability/Definitions.lean
section
structure Law (α : Type*) where
  ex : (α → ℝ) → ℝ
  isAverage : ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (x : ι → α),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ φ, ex φ = ∑ i, p i * φ (x i)
variable {α β γ ι : Type*}
namespace Law
open Classical in
def pr (μ : Law α) (E : α → Prop) : ℝ := μ.ex fun a => if E a then 1 else 0
def mass (μ : Law α) (a : α) : ℝ := μ.pr (· = a)
theorem finite_support (μ : Law α) : {a | μ.mass a ≠ 0}.Finite := by
  obtain ⟨ι, _, p, x, -, -, h⟩ := μ.isAverage
  refine (Set.finite_range x).subset fun a ha => ?_
  by_contra hx
  exact ha ((h _).trans (Finset.sum_eq_zero fun i _ => by rw [if_neg fun e => hx ⟨i, e⟩, mul_zero]))
def support (μ : Law α) : Finset α := μ.finite_support.toFinset
theorem ex_eq_sum_support (μ : Law α) (φ : α → ℝ) : μ.ex φ = ∑ a ∈ μ.support, μ.mass a * φ a := by
  classical
  obtain ⟨ι, _, p, x, -, -, h⟩ := μ.isAverage
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.univ.image x)) fun a _ ha => by
    rw [show μ.mass a = 0 by simpa [support] using ha, zero_mul]]
  simp only [mass, pr, h, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp
theorem mass_nonneg (μ : Law α) (a : α) : 0 ≤ μ.mass a := by
  obtain ⟨ι, _, p, x, hp, -, h⟩ := μ.isAverage
  exact (h _).ge.trans' (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (by split_ifs <;> norm_num))
theorem sum_support_mass (μ : Law α) : ∑ a ∈ μ.support, μ.mass a = 1 := by
  obtain ⟨ι, _, p, x, -, hp, h⟩ := μ.isAverage
  simpa [h, hp] using (μ.ex_eq_sum_support fun _ => 1).symm
def variance (μ : Law α) (X : α → ℝ) : ℝ := μ.ex fun a => (X a - μ.ex X) ^ 2
def ofFinset (s : Finset α) (p : α → ℝ) (nonneg : ∀ a ∈ s, 0 ≤ p a) (total : ∑ a ∈ s, p a = 1) : Law α where
  ex φ := ∑ a ∈ s, p a * φ a
  isAverage :=
    have sum (f : α → ℝ) : ∑ a ∈ s, f a = ∑ i, f (s.equivFin.symm i) :=
      (Finset.sum_coe_sort s f).symm.trans (Equiv.sum_comp s.equivFin.symm fun a => f a).symm
    ⟨Fin s.card, inferInstance, fun i => p (s.equivFin.symm i), fun i => s.equivFin.symm i,
      fun i => nonneg _ (s.equivFin.symm i).2, (sum p).symm.trans total, fun _ => sum _⟩
protected def pure (a : α) : Law α where
  ex φ := φ a
  isAverage := ⟨Unit, inferInstance, fun _ => 1, fun _ => a, by simp⟩
protected def bind (μ : Law α) (f : α → Law β) : Law β where
  ex φ := μ.ex fun a => (f a).ex φ
  isAverage := by
    obtain ⟨ι, _, p, x, p0, p1, hp⟩ := μ.isAverage
    choose κ fin q y q0 q1 hq using fun i => (f (x i)).isAverage
    refine ⟨Σ i, κ i, inferInstance, fun k => p k.1 * q k.1 k.2, fun k => y k.1 k.2,
      fun k => mul_nonneg (p0 _) (q0 _ _), ?_, fun φ => ?_⟩
    · simp only [Fintype.sum_sigma, ← Finset.mul_sum, q1, mul_one, p1]
    · simp only [Fintype.sum_sigma, hp, hq, Finset.mul_sum, mul_assoc]
def map (μ : Law α) (f : α → β) : Law β := μ.bind fun a => Law.pure (f a)
instance : Monad Law where
  pure := Law.pure
  bind := Law.bind
def prod (μ : Law α) (ν : Law β) : Law (α × β) := μ.bind fun a => ν.map fun b => (a, b)
open Classical in
def piRaw [Finite ι] {α : ι → Type*} (μ : ∀ i, Law (α i)) : Law (∀ i, α i) :=
  letI := Fintype.ofFinite ι
  ofFinset (Fintype.piFinset fun i => (μ i).support) (fun x => ∏ i, (μ i).mass (x i))
    (fun _ _ => Finset.prod_nonneg fun _ _ => mass_nonneg _ _)
    (by rw [← Finset.prod_univ_sum]; exact Finset.prod_eq_one fun i _ => sum_support_mass _)
theorem prodLawExists [Finite ι] {α : ι → Type*} (μ : ∀ i, Law (α i)) :
    ∃ ν : Law (∀ i, α i), ν = piRaw μ := ⟨_,rfl⟩
def pi [Finite ι] {α : ι → Type*} (μ : ∀ i, Law (α i)) : Law (∀ i, α i) :=
  (prodLawExists μ).choose
theorem pi_spec [Finite ι] {α : ι → Type*} (μ : ∀ i, Law (α i)) : pi μ = piRaw μ :=
  (prodLawExists μ).choose_spec
abbrev iid (μ : Law α) (ι : Type*) [Finite ι] : Law (ι → α) := pi fun _ => μ
open Classical in
protected def cond (μ : Law α) (E : α → Prop) : Law α :=
  if h : 0 < μ.pr E then
    ofFinset μ.support (fun a => μ.mass a * (if E a then 1 else 0) / μ.pr E)
      (fun a _ => div_nonneg (mul_nonneg (μ.mass_nonneg a) (by split_ifs <;> norm_num)) h.le)
      (by rw [← Finset.sum_div, ← ex_eq_sum_support]; exact div_self h.ne')
  else μ
end Law
def unifOn (s : Finset α) (h : s.Nonempty) : Law α :=
  .ofFinset s (fun _ => (s.card : ℝ)⁻¹) (fun _ _ => by positivity) (by simp [h.ne_empty])
def unif (Ω : Type*) [Finite Ω] [Nonempty Ω] : Law Ω :=
  letI := Fintype.ofFinite Ω
  unifOn Finset.univ Finset.univ_nonempty
def law {Ω : Type*} [Finite Ω] [Nonempty Ω] (X : Ω → α) : Law α := (unif Ω).map X
def coin (p : ℝ) : Law Bool :=
  .ofFinset Finset.univ (fun b => if b then max 0 (min 1 p) else 1 - max 0 (min 1 p))
    (fun b _ => by cases b <;> simp) (by simp)
def bernoulliBit (p : ℝ) : Law (ZMod 2) := (coin p).map fun b => if b then 1 else 0
def bernoulliBits (ι : Type*) [Finite ι] (p : ℝ) : Law (ι → ZMod 2) := (bernoulliBit p).iid ι
def randomSubset (ι : Type*) [Fintype ι] (p : ℝ) : Law (Finset ι) :=
  ((coin p).iid ι).map fun b => Finset.univ.filter fun i => b i
def binomial (n : ℕ) (p : ℝ) : Law ℕ := (randomSubset (Fin n) p).map Finset.card
def statDist (μ ν : Law α) : ℝ := ⨆ E : α → Prop, |μ.pr E - ν.pr E|
def Close (ε : ℝ) (μ ν : Law α) : Prop := ∀ E : α → Prop, |μ.pr E - ν.pr E| ≤ ε
namespace Law
def IsCoupling (π : Law (α × β)) (μ : Law α) (ν : Law β) : Prop := π.map Prod.fst = μ ∧ π.map Prod.snd = ν
def collision (μ : Law α) : ℝ := μ.ex μ.mass
variable {Ω : Type*}
def Indep (μ : Law Ω) (X : Ω → α) (Y : Ω → β) : Prop := (μ.map fun ω => (X ω, Y ω)) = (μ.map X).prod (μ.map Y)
def CondIndep (μ : Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  ∀ z, 0 < μ.pr (Z · = z) → (μ.cond (Z · = z)).Indep X Y
def MutuallyIndep [Finite ι] {α : ι → Type*} (μ : Law Ω) (X : ∀ i, Ω → α i) : Prop :=
  (μ.map fun ω i => X i ω) = pi fun i => μ.map (X i)
def KWiseUniform [Finite α] [Nonempty α] (μ : Law (ι → α)) (k : ℕ) : Prop :=
  ∀ S : Finset ι, S.card ≤ k → (μ.map fun x (i : S) => x i) = unif (S → α)
def IsUniversalHash [Finite β] (H : Law (α → β)) : Prop :=
  ∀ x y, x ≠ y → (H.pr fun h => h x = h y) ≤ 1 / Nat.card β
end Law
end

-- Shared/Probability/Expectation.lean
section
namespace Law
variable {α β γ ι : Type*}
theorem ext' {μ ν : Law α} (h : ∀ φ, μ.ex φ = ν.ex φ) : μ = ν := by
  obtain ⟨μ, _⟩ := μ
  obtain ⟨ν, _⟩ := ν
  obtain rfl : μ = ν := funext h
  rfl
theorem ex_congr (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a, φ a = ψ a) : μ.ex φ = μ.ex ψ := congrArg μ.ex (funext h)
theorem ex_congr_support (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a ∈ μ.support, φ a = ψ a) : μ.ex φ = μ.ex ψ := by
  simp only [ex_eq_sum_support]
  exact Finset.sum_congr rfl fun a ha => by rw [h a ha]
@[simp] theorem ex_const (μ : Law α) (c : ℝ) : (μ.ex fun _ => c) = c := by
  rw [ex_eq_sum_support, ← Finset.sum_mul, sum_support_mass, one_mul]
theorem ex_add (μ : Law α) (φ ψ : α → ℝ) : (μ.ex fun a => φ a + ψ a) = μ.ex φ + μ.ex ψ := by
  simp only [ex_eq_sum_support, mul_add, Finset.sum_add_distrib]
theorem ex_sub (μ : Law α) (φ ψ : α → ℝ) : (μ.ex fun a => φ a - ψ a) = μ.ex φ - μ.ex ψ := by
  simp only [ex_eq_sum_support, mul_sub, Finset.sum_sub_distrib]
theorem ex_neg (μ : Law α) (φ : α → ℝ) : (μ.ex fun a => -φ a) = -μ.ex φ := by
  simp only [ex_eq_sum_support, mul_neg, Finset.sum_neg_distrib]
theorem ex_const_mul (μ : Law α) (c : ℝ) (φ : α → ℝ) : (μ.ex fun a => c * φ a) = c * μ.ex φ := by
  simp only [ex_eq_sum_support, Finset.mul_sum, mul_left_comm c]
theorem ex_mul_const (μ : Law α) (φ : α → ℝ) (c : ℝ) : (μ.ex fun a => φ a * c) = μ.ex φ * c := by
  simp only [ex_eq_sum_support, Finset.sum_mul, mul_assoc]
theorem ex_div_const (μ : Law α) (φ : α → ℝ) (c : ℝ) : (μ.ex fun a => φ a / c) = μ.ex φ / c := by
  simp only [div_eq_mul_inv, ex_mul_const]
theorem ex_sum (μ : Law α) (s : Finset ι) (φ : ι → α → ℝ) :
    (μ.ex fun a => ∑ i ∈ s, φ i a) = ∑ i ∈ s, μ.ex (φ i) := by
  simp only [ex_eq_sum_support, Finset.mul_sum]
  exact Finset.sum_comm
theorem ex_comm (μ : Law α) (ν : Law β) (f : α → β → ℝ) :
    (μ.ex fun a => ν.ex fun b => f a b) = ν.ex fun b => μ.ex fun a => f a b := by
  simp only [μ.ex_eq_sum_support, ex_sum, ex_const_mul]
theorem ex_comp_mul [DecidableEq β] (μ : Law α) {c : α → β} {S : Finset β} (hc : ∀ a, c a ∈ S) (h : β → ℝ)
    (σ : α → ℝ) : (μ.ex fun a => h (c a) * σ a) = ∑ k ∈ S, h k * μ.ex fun a => if c a = k then σ a else 0 := by
  simp only [← μ.ex_const_mul, ← μ.ex_sum, mul_ite, mul_zero, Finset.sum_ite_eq, hc, ite_true]
theorem pr_eq (μ : Law α) (E : α → Prop) [DecidablePred E] : μ.pr E = μ.ex fun a => if E a then 1 else 0 :=
  μ.ex_congr fun a => by split_ifs <;> rfl
theorem mass_def (μ : Law α) (a : α) : μ.mass a = μ.pr (· = a) := rfl
theorem mem_support {μ : Law α} {a : α} : a ∈ μ.support ↔ μ.mass a ≠ 0 := by simp [support]
theorem mem_support_iff_pos {μ : Law α} {a : α} : a ∈ μ.support ↔ 0 < μ.mass a :=
  mem_support.trans ⟨fun h => lt_of_le_of_ne (μ.mass_nonneg a) h.symm, fun h => h.ne'⟩
theorem mass_pos {μ : Law α} {a : α} (h : a ∈ μ.support) : 0 < μ.mass a := mem_support_iff_pos.1 h
theorem mass_eq_zero {μ : Law α} {a : α} (h : a ∉ μ.support) : μ.mass a = 0 := not_not.1 (mt mem_support.2 h)
theorem support_nonempty (μ : Law α) : μ.support.Nonempty :=
  Finset.nonempty_iff_ne_empty.2 fun h => by simpa [h] using μ.sum_support_mass
protected theorem nonempty (μ : Law α) : Nonempty α := ⟨μ.support_nonempty.choose⟩
theorem ex_eq_sum_of_subset (μ : Law α) {s : Finset α} (h : μ.support ⊆ s) (φ : α → ℝ) :
    μ.ex φ = ∑ a ∈ s, μ.mass a * φ a :=
  (μ.ex_eq_sum_support φ).trans (Finset.sum_subset h fun a _ ha => by rw [mass_eq_zero ha, zero_mul])
theorem ex_eq_sum_mass [Fintype α] (μ : Law α) (φ : α → ℝ) : μ.ex φ = ∑ a, μ.mass a * φ a :=
  μ.ex_eq_sum_of_subset (Finset.subset_univ _) φ
theorem ex_eq_sum [Fintype α] (μ : Law α) (φ : α → ℝ) : μ.ex φ = ∑ a, μ.pr (· = a) * φ a := μ.ex_eq_sum_mass φ
theorem sum_mass_of_subset (μ : Law α) {s : Finset α} (h : μ.support ⊆ s) : ∑ a ∈ s, μ.mass a = 1 := by
  simpa using (μ.ex_eq_sum_of_subset h fun _ => 1).symm
@[simp] theorem sum_mass [Fintype α] (μ : Law α) : ∑ a, μ.mass a = 1 := μ.sum_mass_of_subset (Finset.subset_univ _)
theorem sum_pr [Fintype α] (μ : Law α) : ∑ a, μ.pr (· = a) = 1 := μ.sum_mass
theorem ex_sub_ex [Fintype α] (μ ν : Law α) (φ : α → ℝ) :
    μ.ex φ - ν.ex φ = ∑ a, (μ.pr (· = a) - ν.pr (· = a)) * φ a := by
  simp only [μ.ex_eq_sum φ, ν.ex_eq_sum φ, sub_mul, Finset.sum_sub_distrib]
theorem ext_mass {μ ν : Law α} (h : ∀ a, μ.mass a = ν.mass a) : μ = ν := by
  have : μ.support = ν.support := Finset.ext fun a => by rw [mem_support, mem_support, h]
  exact ext' fun φ => by simp only [ex_eq_sum_support, this, h]
theorem ext_pr {μ ν : Law α} (h : ∀ a, μ.pr (· = a) = ν.pr (· = a)) : μ = ν := ext_mass h
instance [Subsingleton α] : Subsingleton (Law α) := ⟨fun μ ν => ext' fun φ => by
  obtain ⟨a⟩ := μ.nonempty
  rw [show φ = fun _ => φ a from funext fun _ => congrArg φ (Subsingleton.elim _ _), μ.ex_const, ν.ex_const]⟩
instance [Nonempty α] : Nonempty (Law α) := ‹Nonempty α›.map Law.pure
theorem ex_ofFinset (s : Finset α) (p : α → ℝ) (h0 h1) (φ : α → ℝ) :
    (ofFinset s p h0 h1).ex φ = ∑ a ∈ s, p a * φ a := rfl
theorem mass_ofFinset [DecidableEq α] (s : Finset α) (p : α → ℝ) (h0 h1) (a : α) :
    (ofFinset s p h0 h1).mass a = if a ∈ s then p a else 0 := by
  rw [mass, pr_eq, ex_ofFinset]
  simp
def ofMass [Fintype α] (p : α → ℝ) (nonneg : ∀ a, 0 ≤ p a) (total : ∑ a, p a = 1) : Law α :=
  ofFinset Finset.univ p (fun a _ => nonneg a) total
theorem ex_ofMass [Fintype α] (p : α → ℝ) (h0 h1) (φ : α → ℝ) : (ofMass p h0 h1).ex φ = ∑ a, p a * φ a := rfl
@[simp] theorem mass_ofMass [Fintype α] (p : α → ℝ) (h0 h1) (a : α) : (ofMass p h0 h1).mass a = p a := by
  classical
  simp [ofMass, mass_ofFinset]
theorem ex_mono_support (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a ∈ μ.support, φ a ≤ ψ a) : μ.ex φ ≤ μ.ex ψ := by
  simp only [ex_eq_sum_support]
  exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (μ.mass_nonneg a)
theorem ex_lt_ex (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a ∈ μ.support, φ a ≤ ψ a) (lt : ∃ a ∈ μ.support, φ a < ψ a) :
    μ.ex φ < μ.ex ψ := by
  simp only [ex_eq_sum_support]
  obtain ⟨a, ha, lt⟩ := lt
  exact Finset.sum_lt_sum (fun a ha => mul_le_mul_of_nonneg_left (h a ha) (μ.mass_nonneg a))
    ⟨a, ha, mul_lt_mul_of_pos_left lt (mass_pos ha)⟩
theorem ex_mono (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a, φ a ≤ ψ a) : μ.ex φ ≤ μ.ex ψ :=
  μ.ex_mono_support fun a _ => h a
theorem ex_le_const_support (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a ∈ μ.support, φ a ≤ c) : μ.ex φ ≤ c :=
  (μ.ex_mono_support h).trans_eq (μ.ex_const c)
theorem const_le_ex_support (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a ∈ μ.support, c ≤ φ a) : c ≤ μ.ex φ :=
  (μ.ex_const c).ge.trans (μ.ex_mono_support h)
theorem ex_le_const (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a, φ a ≤ c) : μ.ex φ ≤ c :=
  μ.ex_le_const_support fun a _ => h a
theorem const_le_ex (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a, c ≤ φ a) : c ≤ μ.ex φ :=
  μ.const_le_ex_support fun a _ => h a
theorem ex_nonneg (μ : Law α) (φ : α → ℝ) (h : ∀ a, 0 ≤ φ a) : 0 ≤ μ.ex φ := μ.const_le_ex h
theorem ex_one (μ : Law α) : (μ.ex fun _ => 1) = 1 := μ.ex_const 1
theorem mass_mul_le_ex (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) (a : α) : μ.mass a * φ a ≤ μ.ex φ := by
  classical
  rw [mass, pr_eq, ← ex_mul_const]
  exact μ.ex_mono fun b => by by_cases e : b = a <;> simp [e, h]
theorem exists_mem_le_ex (μ : Law α) (φ : α → ℝ) : ∃ a ∈ μ.support, φ a ≤ μ.ex φ := by
  obtain ⟨a, ha, h⟩ := μ.support.exists_min_image φ μ.support_nonempty
  exact ⟨a, ha, μ.const_le_ex_support h⟩
theorem exists_mem_ex_le (μ : Law α) (φ : α → ℝ) : ∃ a ∈ μ.support, μ.ex φ ≤ φ a := by
  obtain ⟨a, ha, h⟩ := μ.support.exists_max_image φ μ.support_nonempty
  exact ⟨a, ha, μ.ex_le_const_support h⟩
theorem exists_le_ex (μ : Law α) (φ : α → ℝ) : ∃ a, φ a ≤ μ.ex φ := (μ.exists_mem_le_ex φ).imp fun _ h => h.2
theorem exists_ex_le (μ : Law α) (φ : α → ℝ) : ∃ a, μ.ex φ ≤ φ a := (μ.exists_mem_ex_le φ).imp fun _ h => h.2
theorem ex_pos (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 < φ a) : 0 < μ.ex φ :=
  (μ.exists_le_ex φ).elim fun a ha => (h a).trans_le ha
theorem ex_eq_zero_iff (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) : μ.ex φ = 0 ↔ ∀ a ∈ μ.support, φ a = 0 := by
  refine ⟨fun e a ha => ?_, fun e => (μ.ex_congr_support e).trans (μ.ex_const 0)⟩
  by_contra ne
  exact ((mul_pos (mass_pos ha) (lt_of_le_of_ne (h a) (Ne.symm ne))).trans_le (μ.mass_mul_le_ex h a)).ne' e
theorem abs_ex_le (μ : Law α) (φ : α → ℝ) : |μ.ex φ| ≤ μ.ex fun a => |φ a| := by
  rw [abs_le, ← ex_neg]
  exact ⟨μ.ex_mono fun a => neg_abs_le _, μ.ex_mono fun a => le_abs_self _⟩
theorem abs_ex_le_const (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a, |φ a| ≤ c) : |μ.ex φ| ≤ c :=
  (μ.abs_ex_le φ).trans (μ.ex_le_const h)
theorem abs_ex_sub_le (μ : Law α) {φ ψ e : α → ℝ} (h : ∀ a, |φ a - ψ a| ≤ e a) : |μ.ex φ - μ.ex ψ| ≤ μ.ex e :=
  μ.ex_sub φ ψ ▸ (μ.abs_ex_le _).trans (μ.ex_mono h)
theorem abs_ex_sub_le_const (μ : Law α) {φ ψ : α → ℝ} {c : ℝ} (h : ∀ a, |φ a - ψ a| ≤ c) : |μ.ex φ - μ.ex ψ| ≤ c :=
  μ.ex_const c ▸ μ.abs_ex_sub_le h
theorem abs_ex_sub_const_le (μ : Law α) {φ : α → ℝ} {b c : ℝ} (h : ∀ a, |φ a - b| ≤ c) : |μ.ex φ - b| ≤ c :=
  μ.ex_const b ▸ μ.abs_ex_sub_le_const h
theorem variance_nonneg (μ : Law α) (X : α → ℝ) : 0 ≤ μ.variance X := μ.ex_nonneg _ fun _ => sq_nonneg _
theorem variance_eq (μ : Law α) (X : α → ℝ) : μ.variance X = (μ.ex fun a => X a ^ 2) - μ.ex X ^ 2 := by
  simp only [variance, sub_sq, ex_add, ex_sub, ex_mul_const, ex_const_mul, ex_const]
  ring
theorem ex_sq_le (μ : Law α) (φ : α → ℝ) : μ.ex φ ^ 2 ≤ μ.ex fun a => φ a ^ 2 :=
  sub_nonneg.1 (μ.variance_eq φ ▸ μ.variance_nonneg φ)
theorem ex_sub_ex_sq_le (μ : Law α) {u : α → ℝ} (hu : ∀ a, |u a| ≤ 1) : (μ.ex fun a => (u a - μ.ex u) ^ 2) ≤ 1 :=
  (μ.variance_eq u).trans_le ((sub_le_self _ (sq_nonneg _)).trans
    (μ.ex_le_const fun a => (sq_le_one_iff_abs_le_one _).2 (hu a)))
theorem ex_mul_sq_le (μ : Law α) (φ ψ : α → ℝ) :
    (μ.ex fun a => φ a * ψ a) ^ 2 ≤ (μ.ex fun a => φ a ^ 2) * μ.ex fun a => ψ a ^ 2 := by
  have h : 0 ≤ μ.ex fun a => μ.ex fun b => φ a ^ 2 * ψ b ^ 2 + ψ a ^ 2 * φ b ^ 2 - 2 * ((φ a * ψ a) * (φ b * ψ b)) :=
    μ.ex_nonneg _ fun a => μ.ex_nonneg _ fun b => by linarith [sq_nonneg (φ a * ψ b - ψ a * φ b)]
  simp only [ex_add, ex_sub, ex_const_mul, ex_mul_const] at h
  linarith
@[simp] theorem ex_pure (a : α) (φ : α → ℝ) : (Law.pure a).ex φ = φ a := rfl
@[simp] theorem ex_bind (μ : Law α) (f : α → Law β) (φ : β → ℝ) : (μ.bind f).ex φ = μ.ex fun a => (f a).ex φ := rfl
@[simp] theorem ex_map (μ : Law α) (f : α → β) (φ : β → ℝ) : (μ.map f).ex φ = μ.ex fun a => φ (f a) := rfl
@[simp] theorem pr_map (μ : Law α) (f : α → β) (E : β → Prop) : (μ.map f).pr E = μ.pr fun a => E (f a) := rfl
@[simp] theorem pr_bind (μ : Law α) (f : α → Law β) (E : β → Prop) : (μ.bind f).pr E = μ.ex fun a => (f a).pr E := rfl
theorem pr_pure (a : α) (E : α → Prop) [Decidable (E a)] : (Law.pure a).pr E = if E a then 1 else 0 := by
  rw [pr, ex_pure]
  split_ifs <;> rfl
theorem mass_pure [DecidableEq α] (a b : α) : (Law.pure a).mass b = if a = b then 1 else 0 := pr_pure a (· = b)
theorem mass_map (μ : Law α) (f : α → β) (b : β) : (μ.map f).mass b = μ.pr (f · = b) := rfl
theorem mass_bind (μ : Law α) (f : α → Law β) (b : β) : (μ.bind f).mass b = μ.ex fun a => (f a).mass b := rfl
theorem mass_map_of_injective (μ : Law α) {f : α → β} (h : Function.Injective f) (a : α) :
    (μ.map f).mass (f a) = μ.mass a := by simp only [mass, pr_map, h.eq_iff]
@[simp] protected theorem pure_bind (a : α) (f : α → Law β) : (Law.pure a).bind f = f a := rfl
@[simp] protected theorem bind_pure (μ : Law α) : μ.bind Law.pure = μ := rfl
@[simp] protected theorem map_pure (a : α) (f : α → β) : (Law.pure a).map f = Law.pure (f a) := rfl
protected theorem bind_pure_comp (μ : Law α) (f : α → β) : (μ.bind fun a => Law.pure (f a)) = μ.map f := rfl
@[simp] theorem bind_bind (μ : Law α) (f : α → Law β) (g : β → Law γ) :
    (μ.bind f).bind g = μ.bind fun a => (f a).bind g := rfl
@[simp] theorem map_map (μ : Law α) (f : α → β) (g : β → γ) : (μ.map f).map g = μ.map fun a => g (f a) := rfl
@[simp] protected theorem map_bind (μ : Law α) (f : α → β) (g : β → Law γ) :
    (μ.map f).bind g = μ.bind fun a => g (f a) := rfl
@[simp] theorem bind_map (μ : Law α) (f : α → Law β) (g : β → γ) :
    (μ.bind f).map g = μ.bind fun a => (f a).map g := rfl
@[simp] theorem map_id (μ : Law α) : (μ.map fun a => a) = μ := rfl
@[simp] theorem map_id' (μ : Law α) : μ.map id = μ := rfl
@[simp] theorem bind_const (μ : Law α) (ν : Law β) : (μ.bind fun _ => ν) = ν := ext' fun _ => μ.ex_const _
@[simp] protected theorem map_const (μ : Law α) (b : β) : (μ.map fun _ => b) = Law.pure b := μ.bind_const _
protected theorem bind_congr (μ : Law α) {f g : α → Law β} (h : ∀ a, f a = g a) : μ.bind f = μ.bind g :=
  congrArg _ (funext h)
protected theorem map_congr (μ : Law α) {f g : α → β} (h : ∀ a, f a = g a) : μ.map f = μ.map g := congrArg _ (funext h)
theorem bind_congr_support (μ : Law α) {f g : α → Law β} (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g :=
  ext' fun φ => μ.ex_congr_support fun a ha => by rw [h a ha]
theorem map_congr_support (μ : Law α) {f g : α → β} (h : ∀ a ∈ μ.support, f a = g a) : μ.map f = μ.map g :=
  μ.bind_congr_support fun a ha => by rw [h a ha]
theorem bind_comm (μ : Law α) (ν : Law β) (f : α → β → Law γ) :
    (μ.bind fun a => ν.bind fun b => f a b) = ν.bind fun b => μ.bind fun a => f a b := ext' fun _ => μ.ex_comm ν _
@[simp] theorem bind_eq.{u} {α β : Type u} (μ : Law α) (f : α → Law β) : μ >>= f = μ.bind f := rfl
@[simp] theorem pure_eq (a : α) : (pure a : Law α) = Law.pure a := rfl
@[simp] theorem map_eq.{u} {α β : Type u} (μ : Law α) (f : α → β) : f <$> μ = μ.map f := rfl
instance : LawfulMonad Law := LawfulMonad.mk' Law (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
end Law
end

-- Shared/Probability/Events.lean
section
namespace Law
variable {α β ι : Type*}
theorem pr_congr (μ : Law α) {E F : α → Prop} (h : ∀ a, E a ↔ F a) : μ.pr E = μ.pr F :=
  congrArg μ.pr (funext fun a => propext (h a))
@[simp] theorem pr_true (μ : Law α) : (μ.pr fun _ => True) = 1 := by simp [pr]
@[simp] theorem pr_false (μ : Law α) : (μ.pr fun _ => False) = 0 := by simp [pr]
theorem pr_mono_support (μ : Law α) {E F : α → Prop} (h : ∀ a ∈ μ.support, E a → F a) : μ.pr E ≤ μ.pr F :=
  μ.ex_mono_support fun a ha => by
    by_cases hE : E a
    · rw [if_pos hE, if_pos (h a ha hE)]
    · rw [if_neg hE]
      split_ifs <;> norm_num
theorem pr_congr_support (μ : Law α) {E F : α → Prop} (h : ∀ a ∈ μ.support, E a ↔ F a) : μ.pr E = μ.pr F :=
  le_antisymm (μ.pr_mono_support fun a ha => (h a ha).1) (μ.pr_mono_support fun a ha => (h a ha).2)
theorem pr_mono (μ : Law α) {E E' : α → Prop} (h : ∀ a, E a → E' a) : μ.pr E ≤ μ.pr E' :=
  μ.pr_mono_support fun a _ => h a
theorem pr_nonneg (μ : Law α) (E : α → Prop) : 0 ≤ μ.pr E := μ.pr_false ▸ μ.pr_mono fun _ => False.elim
theorem pr_le_one (μ : Law α) (E : α → Prop) : μ.pr E ≤ 1 := μ.pr_true ▸ μ.pr_mono fun _ _ => trivial
theorem mass_le_one (μ : Law α) (a : α) : μ.mass a ≤ 1 := μ.pr_le_one _
theorem mass_le_pr (μ : Law α) {E : α → Prop} {a : α} (h : E a) : μ.mass a ≤ μ.pr E := μ.pr_mono fun _ e => e ▸ h
theorem pr_and_add_pr_and_not (μ : Law α) (E F : α → Prop) :
    ((μ.pr fun a => E a ∧ F a) + μ.pr fun a => E a ∧ ¬F a) = μ.pr E := by
  simp only [pr, ← ex_add]
  exact μ.ex_congr fun a => by by_cases h : E a <;> by_cases h' : F a <;> simp [h, h']
theorem pr_or_add_pr_and (μ : Law α) (E F : α → Prop) :
    ((μ.pr fun a => E a ∨ F a) + μ.pr fun a => E a ∧ F a) = μ.pr E + μ.pr F := by
  simp only [pr, ← ex_add]
  exact μ.ex_congr fun a => by by_cases h : E a <;> by_cases h' : F a <;> simp [h, h']
theorem pr_not (μ : Law α) (E : α → Prop) : (μ.pr fun a => ¬E a) = 1 - μ.pr E := by
  have h := μ.pr_and_add_pr_and_not (fun _ => True) E
  simp only [true_and, pr_true] at h
  exact eq_sub_of_add_eq' h
theorem pr_or_le (μ : Law α) (E E' : α → Prop) : (μ.pr fun a => E a ∨ E' a) ≤ μ.pr E + μ.pr E' :=
  μ.pr_or_add_pr_and E E' ▸ le_add_of_nonneg_right (μ.pr_nonneg _)
theorem pr_le_add (μ : Law α) {E F G : α → Prop} (h : ∀ a, E a → F a ∨ G a) : μ.pr E ≤ μ.pr F + μ.pr G :=
  (μ.pr_mono h).trans (μ.pr_or_le F G)
theorem le_pr_and (μ : Law α) (E F : α → Prop) : μ.pr E + μ.pr F - 1 ≤ μ.pr fun a => E a ∧ F a := by
  linarith [μ.pr_or_add_pr_and E F, μ.pr_le_one fun a => E a ∨ F a]
theorem pr_eq_zero_iff {μ : Law α} {E : α → Prop} : μ.pr E = 0 ↔ ∀ a ∈ μ.support, ¬E a :=
  ⟨fun h _ ha hE => ((mass_pos ha).trans_le (μ.mass_le_pr hE)).ne' h,
    fun h => le_antisymm ((μ.pr_mono_support h).trans_eq μ.pr_false) (μ.pr_nonneg E)⟩
theorem pr_eq_one_iff {μ : Law α} {E : α → Prop} : μ.pr E = 1 ↔ ∀ a ∈ μ.support, E a := by
  rw [eq_comm, ← sub_eq_zero, ← pr_not, pr_eq_zero_iff]
  simp only [not_not]
theorem pr_pos_iff {μ : Law α} {E : α → Prop} : 0 < μ.pr E ↔ ∃ a ∈ μ.support, E a := by
  refine ⟨fun h => ?_, fun ⟨a, ha, hE⟩ => (mass_pos ha).trans_le (μ.mass_le_pr hE)⟩
  by_contra none
  exact h.ne' (pr_eq_zero_iff.2 fun a ha hE => none ⟨a, ha, hE⟩)
theorem pr_eq_zero (μ : Law α) {E : α → Prop} (h : ∀ a, ¬E a) : μ.pr E = 0 := pr_eq_zero_iff.2 fun a _ => h a
theorem pr_eq_one (μ : Law α) {E : α → Prop} (h : ∀ a, E a) : μ.pr E = 1 := pr_eq_one_iff.2 fun a _ => h a
theorem pr_or_of_disjoint (μ : Law α) {E F : α → Prop} (h : ∀ a, E a → ¬F a) :
    (μ.pr fun a => E a ∨ F a) = μ.pr E + μ.pr F := by
  rw [← pr_or_add_pr_and, μ.pr_eq_zero (E := fun a => E a ∧ F a) fun a e => h a e.1 e.2, add_zero]
theorem exists_of_pr_pos (μ : Law α) {E : α → Prop} (h : 0 < μ.pr E) : ∃ a, E a := (pr_pos_iff.1 h).imp fun _ h => h.2
theorem exists_of_pr_lt (μ : Law α) {E F : α → Prop} (h : μ.pr F < μ.pr E) : ∃ a ∈ μ.support, E a ∧ ¬F a := by
  by_contra none
  exact not_le.2 h (μ.pr_mono_support fun a ha hE => not_not.1 fun hF => none ⟨a, ha, hE, hF⟩)
theorem exists_not_of_pr_lt_one (μ : Law α) {E : α → Prop} (h : μ.pr E < 1) : ∃ a ∈ μ.support, ¬E a :=
  pr_pos_iff.1 (μ.pr_not E ▸ sub_pos.2 h)
@[simp] theorem mem_support_map {μ : Law α} {f : α → β} {b : β} : b ∈ (μ.map f).support ↔ ∃ a ∈ μ.support, f a = b := by
  rw [mem_support_iff_pos, mass_map, pr_pos_iff]
@[simp] theorem mem_support_bind {μ : Law α} {f : α → Law β} {b : β} :
    b ∈ (μ.bind f).support ↔ ∃ a ∈ μ.support, b ∈ (f a).support := by
  simp only [mem_support (a := b), mass_bind, ne_eq, μ.ex_eq_zero_iff fun a => (f a).mass_nonneg b, not_forall,
    exists_prop]
@[simp] theorem support_pure (a : α) : (Law.pure a).support = {a} := by
  classical
  ext b
  simp [mem_support, mass_pure, @eq_comm _ a]
theorem pr_eq_sum_support (μ : Law α) (E : α → Prop) [DecidablePred E] : μ.pr E = ∑ a ∈ μ.support.filter E, μ.mass a := by
  simp only [pr_eq, ex_eq_sum_support, Finset.sum_filter, mul_ite, mul_one, mul_zero]
theorem pr_eq_sum [Fintype α] (μ : Law α) (E : α → Prop) [DecidablePred E] :
    μ.pr E = ∑ a ∈ Finset.univ.filter E, μ.mass a := by
  simp only [pr_eq, ex_eq_sum_mass, Finset.sum_filter, mul_ite, mul_one, mul_zero]
theorem pr_mem (μ : Law α) (s : Finset α) : μ.pr (· ∈ s) = ∑ a ∈ s, μ.mass a := by
  classical
  simp only [mass, pr_eq, ← ex_sum, Finset.sum_ite_eq]
theorem pr_eq_sum_fiber [Fintype β] (μ : Law α) (E : α → Prop) (X : α → β) :
    μ.pr E = ∑ b, μ.pr fun a => X a = b ∧ E a := by
  classical
  simp only [pr_eq, ← ex_sum]
  exact μ.ex_congr fun a => by by_cases h : E a <;> simp [h]
theorem ex_ite (μ : Law α) (E : α → Prop) [DecidablePred E] (x y : ℝ) :
    (μ.ex fun a => if E a then x else y) = μ.pr E * x + (1 - μ.pr E) * y := by
  rw [← pr_not, pr_eq, pr_eq, ← ex_mul_const, ← ex_mul_const, ← ex_add]
  exact μ.ex_congr fun a => by by_cases h : E a <;> simp [h]
theorem ex_card_filter (μ : Law α) (s : Finset ι) (E : ι → α → Prop) [∀ i a, Decidable (E i a)] :
    (μ.ex fun a => ((s.filter fun i => E i a).card : ℝ)) = ∑ i ∈ s, μ.pr (E i) := by
  simp only [pr_eq, ← ex_sum, Finset.sum_boole]
theorem pr_le_ex (μ : Law α) {E : α → Prop} {φ : α → ℝ} (h0 : ∀ a, 0 ≤ φ a) (h1 : ∀ a, E a → 1 ≤ φ a) :
    μ.pr E ≤ μ.ex φ :=
  μ.ex_mono fun a => by split_ifs with h; exacts [h1 a h, h0 a]
theorem pr_ge_le (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) {c : ℝ} (hc : 0 < c) :
    (μ.pr fun a => c ≤ φ a) ≤ μ.ex φ / c :=
  μ.ex_div_const φ c ▸ μ.pr_le_ex (fun a => div_nonneg (h a) hc.le) fun _ ha => (one_le_div hc).2 ha
theorem pr_gt_le (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) {c : ℝ} (hc : 0 < c) :
    (μ.pr fun a => c < φ a) ≤ μ.ex φ / c :=
  (μ.pr_mono fun _ => le_of_lt).trans (μ.pr_ge_le h hc)
theorem ex_le_add_pr (μ : Law α) {φ : α → ℝ} {bad : α → Prop} {c : ℝ} (nonneg : 0 ≤ c)
    (one : ∀ a, φ a ≤ 1) (h : ∀ a, ¬bad a → φ a ≤ c) : μ.ex φ ≤ c + μ.pr bad := by
  rw [pr, ← μ.ex_const c, ← ex_add]
  exact μ.ex_mono fun a => by split_ifs with hb; exacts [by linarith [one a], by linarith [h a hb]]
theorem ex_sub_le_mul_pr_gt (μ : Law α) {φ : α → ℝ} {M : ℝ} (h : ∀ a, φ a ≤ M) (c : ℝ) :
    μ.ex φ - c ≤ (M - c) * μ.pr fun a => c < φ a := by
  classical
  have := μ.ex_mono (φ := φ) (ψ := fun a => if c < φ a then M else c) fun a => by
    split_ifs with hc; exacts [h a, not_lt.1 hc]
  rw [ex_ite] at this
  linarith
theorem pr_exists_mem_le (μ : Law α) (s : Finset ι) (E : ι → α → Prop) :
    (μ.pr fun a => ∃ i ∈ s, E i a) ≤ ∑ i ∈ s, μ.pr (E i) := by
  classical
  rw [← ex_card_filter]
  exact μ.pr_le_ex (fun _ => Nat.cast_nonneg _) fun a ⟨i, hi, h⟩ =>
    Nat.one_le_cast.2 (Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, h⟩⟩)
theorem pr_exists_mem_le_card_mul (μ : Law α) (s : Finset ι) {E : ι → α → Prop} {p : ℝ} (h : ∀ i ∈ s, μ.pr (E i) ≤ p) :
    (μ.pr fun a => ∃ i ∈ s, E i a) ≤ s.card * p :=
  (μ.pr_exists_mem_le s E).trans ((Finset.sum_le_card_nsmul _ _ p h).trans_eq (nsmul_eq_mul _ _))
theorem pr_exists_le [Fintype ι] (μ : Law α) (E : ι → α → Prop) : (μ.pr fun a => ∃ i, E i a) ≤ ∑ i, μ.pr (E i) := by
  simpa using μ.pr_exists_mem_le Finset.univ E
theorem pr_exists_le_card_mul_const [Fintype ι] (μ : Law α) {E : ι → α → Prop} {p : ℝ} (h : ∀ i, μ.pr (E i) ≤ p) :
    (μ.pr fun a => ∃ i, E i a) ≤ Fintype.card ι * p := by
  simpa using μ.pr_exists_mem_le_card_mul Finset.univ fun i _ => h i
theorem exists_forall_not [Fintype ι] (μ : Law α) {E : ι → α → Prop} (h : ∑ i, μ.pr (E i) < 1) : ∃ ω, ∀ i, ¬E i ω :=
  (μ.exists_not_of_pr_lt_one ((μ.pr_exists_le E).trans_lt h)).imp fun _ h => not_exists.1 h.2
end Law
end

-- Shared/Probability/Product.lean
section
namespace Law
variable {α β γ δ ι κ : Type*}
theorem ex_prod (μ : Law α) (ν : Law β) (φ : α × β → ℝ) :
    (μ.prod ν).ex φ = μ.ex fun a => ν.ex fun b => φ (a, b) := rfl
theorem ex_prod' (μ : Law α) (ν : Law β) (φ : α × β → ℝ) :
    (μ.prod ν).ex φ = ν.ex fun b => μ.ex fun a => φ (a, b) := μ.ex_comm ν fun a b => φ (a, b)
theorem pr_prod (μ : Law α) (ν : Law β) (E : α × β → Prop) :
    (μ.prod ν).pr E = μ.ex fun a => ν.pr fun b => E (a, b) := rfl
theorem pr_prod' (μ : Law α) (ν : Law β) (E : α × β → Prop) :
    (μ.prod ν).pr E = ν.ex fun b => μ.pr fun a => E (a, b) := μ.ex_prod' ν _
theorem ex_prod_mul (μ : Law α) (ν : Law β) (f : α → ℝ) (g : β → ℝ) :
    ((μ.prod ν).ex fun w => f w.1 * g w.2) = μ.ex f * ν.ex g := by
  simp only [ex_prod, ex_const_mul, ex_mul_const]
theorem pr_prod_and (μ : Law α) (ν : Law β) (E : α → Prop) (F : β → Prop) :
    ((μ.prod ν).pr fun w => E w.1 ∧ F w.2) = μ.pr E * ν.pr F := by
  simp only [pr, ← ex_prod_mul]
  exact ex_congr _ fun w => by by_cases h : E w.1 <;> by_cases h' : F w.2 <;> simp [h, h']
theorem mass_prod (μ : Law α) (ν : Law β) (w : α × β) : (μ.prod ν).mass w = μ.mass w.1 * ν.mass w.2 :=
  (pr_congr _ fun _ => Prod.ext_iff).trans (μ.pr_prod_and ν (· = w.1) (· = w.2))
@[simp] theorem mem_support_prod {μ : Law α} {ν : Law β} {w : α × β} :
    w ∈ (μ.prod ν).support ↔ w.1 ∈ μ.support ∧ w.2 ∈ ν.support := by
  simp only [mem_support, mass_prod, mul_ne_zero_iff]
@[simp] theorem prod_map_fst (μ : Law α) (ν : Law β) : (μ.prod ν).map Prod.fst = μ :=
  ext' fun φ => by simp only [ex_map, ex_prod, ex_const]
@[simp] theorem prod_map_snd (μ : Law α) (ν : Law β) : (μ.prod ν).map Prod.snd = ν :=
  ext' fun φ => by simp only [ex_map, ex_prod, ex_const]
theorem prod_map_swap (μ : Law α) (ν : Law β) : (μ.prod ν).map Prod.swap = ν.prod μ := ext' fun _ => μ.ex_prod' ν _
theorem map_prod_map (μ : Law α) (ν : Law β) (f : α → γ) (g : β → δ) :
    (μ.map f).prod (ν.map g) = (μ.prod ν).map fun w => (f w.1, g w.2) := rfl
theorem prod_bind (μ : Law α) (ν : Law β) (f : α × β → Law γ) :
    (μ.prod ν).bind f = μ.bind fun a => ν.bind fun b => f (a, b) := rfl
theorem bind_prod_left (ρ : Law γ) (μ : γ → Law α) (ν : Law β) :
    (ρ.bind fun ξ => (μ ξ).prod ν) = (ρ.bind μ).prod ν := rfl
theorem bind_prod_right (ρ : Law γ) (μ : Law α) (ν : γ → Law β) :
    (ρ.bind fun ξ => μ.prod (ν ξ)) = μ.prod (ρ.bind ν) := ρ.bind_comm μ _
variable {A B : ι → Type*}
theorem mass_pi [Fintype ι] (μ : ∀ i, Law (A i)) (x : ∀ i, A i) : (pi μ).mass x = ∏ i, (μ i).mass (x i) := by
  classical
  have e : Fintype.ofFinite ι = ‹Fintype ι› := Subsingleton.elim _ _
  rw [pi_spec, piRaw, mass_ofFinset, e]
  split_ifs with h
  · rfl
  · obtain ⟨i, hi⟩ := not_forall.1 (mt Fintype.mem_piFinset.2 h)
    exact (Finset.prod_eq_zero (f := fun i => (μ i).mass (x i)) (Finset.mem_univ i) (mass_eq_zero hi)).symm
@[simp] theorem mem_support_pi [Finite ι] {μ : ∀ i, Law (A i)} {x : ∀ i, A i} :
    x ∈ (pi μ).support ↔ ∀ i, x i ∈ (μ i).support := by
  have := Fintype.ofFinite ι
  simp only [mem_support, mass_pi, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
theorem ex_pi_prod [Fintype ι] (μ : ∀ i, Law (A i)) (φ : ∀ i, A i → ℝ) :
    ((pi μ).ex fun x => ∏ i, φ i (x i)) = ∏ i, (μ i).ex (φ i) := by
  classical
  rw [ex_eq_sum_of_subset _ (s := Fintype.piFinset fun i => (μ i).support)
    fun x hx => Fintype.mem_piFinset.2 (mem_support_pi.1 hx)]
  simp only [ex_eq_sum_support, Finset.prod_univ_sum, mass_pi, Finset.prod_mul_distrib]
theorem ex_pi_prod_finset [Finite ι] (μ : ∀ i, Law (A i)) (S : Finset ι) (φ : ∀ i, A i → ℝ) :
    ((pi μ).ex fun x => ∏ i ∈ S, φ i (x i)) = ∏ i ∈ S, (μ i).ex (φ i) := by
  classical
  have := Fintype.ofFinite ι
  have all (f : ι → ℝ) : ∏ i ∈ S, f i = ∏ i, if i ∈ S then f i else 1 := by simp
  simp only [all]
  rw [ex_pi_prod μ fun i a => if i ∈ S then φ i a else 1]
  exact Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ S <;> simp [h]
theorem pr_pi_forall_mem [Finite ι] (μ : ∀ i, Law (A i)) (S : Finset ι) (E : ∀ i, A i → Prop) :
    ((pi μ).pr fun x => ∀ i ∈ S, E i (x i)) = ∏ i ∈ S, (μ i).pr (E i) := by
  classical
  simp only [pr_eq, ← ex_pi_prod_finset, Finset.prod_boole]
theorem pr_pi_forall [Fintype ι] (μ : ∀ i, Law (A i)) (E : ∀ i, A i → Prop) :
    ((pi μ).pr fun x => ∀ i, E i (x i)) = ∏ i, (μ i).pr (E i) := by
  simpa using pr_pi_forall_mem μ Finset.univ E
theorem pr_iid_forall [Fintype ι] (μ : Law α) (E : α → Prop) :
    ((μ.iid ι).pr fun x => ∀ i, E (x i)) = μ.pr E ^ Fintype.card ι := by
  simpa using pr_pi_forall (fun _ : ι => μ) fun _ => E
theorem ex_pi_apply [Finite ι] (μ : ∀ i, Law (A i)) (i : ι) (φ : A i → ℝ) :
    ((pi μ).ex fun x => φ (x i)) = (μ i).ex φ := by
  classical
  simpa using ex_pi_prod_finset μ {i} (Function.update (fun _ _ => 0) i φ)
theorem pr_pi_apply [Finite ι] (μ : ∀ i, Law (A i)) (i : ι) (E : A i → Prop) :
    ((pi μ).pr fun x => E (x i)) = (μ i).pr E := open Classical in ex_pi_apply μ i fun a => if E a then 1 else 0
@[simp] theorem pi_map_apply [Finite ι] (μ : ∀ i, Law (A i)) (i : ι) : ((pi μ).map fun x => x i) = μ i :=
  ext' (ex_pi_apply μ i)
theorem ex_pi_sum [Finite ι] (μ : ∀ i, Law (A i)) (S : Finset ι) (φ : ∀ i, A i → ℝ) :
    ((pi μ).ex fun x => ∑ i ∈ S, φ i (x i)) = ∑ i ∈ S, (μ i).ex (φ i) :=
  (ex_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ex_pi_apply μ i (φ i))
theorem pi_bind [Finite ι] (μ : ∀ i, Law (A i)) (f : ∀ i, A i → Law (B i)) :
    (pi fun i => (μ i).bind (f i)) = (pi μ).bind fun x => pi fun i => f i (x i) := by
  have := Fintype.ofFinite ι
  refine ext_mass fun y => ?_
  simp only [mass_pi, mass_bind]
  exact (ex_pi_prod μ fun i a => (f i a).mass (y i)).symm
@[simp] theorem pi_pure [Finite ι] (x : ∀ i, A i) : (pi fun i => Law.pure (x i)) = Law.pure x :=
  ext' fun φ => (ex_congr_support _ fun y hy => congrArg φ (funext (by simpa using hy))).trans (ex_const _ (φ x))
theorem pi_map [Finite ι] (μ : ∀ i, Law (A i)) (f : ∀ i, A i → B i) :
    (pi fun i => (μ i).map (f i)) = (pi μ).map fun x i => f i (x i) := by
  simp only [map, pi_bind, pi_pure]
theorem pi_map_comp [Finite ι] [Finite κ] (μ : ∀ i, Law (A i)) {e : κ → ι} (he : Function.Injective e) :
    ((pi μ).map fun x k => x (e k)) = pi fun k => μ (e k) := by
  classical
  have := Fintype.ofFinite κ
  refine ext_mass fun y => ?_
  have one (k : κ) (a : A (e k)) : (∀ j, e j = e k → HEq a (y j)) ↔ a = y k := by simp [he.eq_iff]
  have h := pr_pi_forall_mem μ (Finset.univ.map ⟨e, he⟩) fun i a => ∀ j, e j = i → HEq a (y j)
  rw [Finset.prod_map] at h
  rw [mass_pi, mass_map]
  refine ((pr_congr _ fun x => ?_).trans h).trans (Finset.prod_congr rfl fun k _ => pr_congr _ (one k))
  refine ⟨fun hx i hi => ?_, fun hx => funext fun k => (one k _).1 (hx (e k) (by simp))⟩
  obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi
  exact (one k _).2 (congrFun hx k)
theorem pi_prod [Finite ι] (μ : ∀ i, Law (A i)) (ν : ∀ i, Law (B i)) :
    (pi fun i => (μ i).prod (ν i)) = ((pi μ).prod (pi ν)).map fun w i => (w.1 i, w.2 i) := by
  simp only [prod, pi_bind, pi_map, bind_map, map_map]
theorem pi_resample [Finite ι] (μ : ∀ i, Law (A i)) (P : ι → Prop) [DecidablePred P] :
    ((pi μ).bind fun x => (pi μ).map fun y i => if P i then y i else x i) = pi μ := by
  have h := pi_bind μ fun i a => (μ i).map fun b => if P i then b else a
  simp only [pi_map] at h
  exact h.symm.trans (congrArg pi (funext fun i => by by_cases hi : P i <;> simp [hi]))
theorem pi_update [Finite ι] [DecidableEq ι] (μ : ∀ i, Law (A i)) (i : ι) (ν : Law (A i)) :
    pi (Function.update μ i ν) = (pi μ).bind fun x => ν.map (Function.update x i) := by
  have step (x : ∀ j, A j) : ν.map (Function.update x i) =
      pi fun j => (Function.update μ i ν j).map fun b => if j = i then b else x j := by
    rw [pi_map]
    conv_lhs => rw [← Function.update_self i ν μ, ← pi_map_apply (Function.update μ i ν) i, map_map]
    exact Law.map_congr _ fun y => funext fun j => by by_cases h : j = i <;> [(subst h; simp); simp [h]]
  simp only [step]
  rw [← pi_bind μ fun j a => (Function.update μ i ν j).map fun b => if j = i then b else a]
  exact congrArg pi (funext fun j => by by_cases h : j = i <;> simp [h])
theorem pi_resample_one [Finite ι] [DecidableEq ι] (μ : ∀ i, Law (A i)) (i : ι) :
    ((pi μ).bind fun x => (μ i).map (Function.update x i)) = pi μ := by rw [← pi_update, Function.update_eq_self]
theorem ex_pi_update [Finite ι] [DecidableEq ι] (μ : ∀ i, Law (A i)) (i : ι) (φ : (∀ i, A i) → ℝ) :
    (pi μ).ex φ = (pi μ).ex fun x => (μ i).ex fun a => φ (Function.update x i a) :=
  congrArg (·.ex φ) (pi_resample_one μ i).symm
theorem pr_pi_update [Finite ι] [DecidableEq ι] (μ : ∀ i, Law (A i)) (i : ι) (E : (∀ i, A i) → Prop) :
    (pi μ).pr E = (pi μ).ex fun x => (μ i).pr fun a => E (Function.update x i a) := ex_pi_update μ i _
theorem pi_of_isEmpty [Finite ι] [IsEmpty ι] (μ : ∀ i, Law (A i)) (x : ∀ i, A i) : pi μ = Law.pure x :=
  Subsingleton.elim _ _
theorem eq_map_of_mass_equiv (e : α ≃ β) {μ : Law α} {ν : Law β} (h : ∀ a, ν.mass (e a) = μ.mass a) : ν = μ.map e :=
  ext_mass fun b => by
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [mass_map_of_injective _ e.injective, h]
theorem pi_finCons {n : ℕ} {A : Fin (n + 1) → Type*} (μ : ∀ i, Law (A i)) :
    pi μ = (μ 0).bind fun a => (pi fun i : Fin n => μ i.succ).map (Fin.cons a) :=
  eq_map_of_mass_equiv (Fin.consEquiv A) (μ := (μ 0).prod (pi fun i : Fin n => μ i.succ)) fun w => by
    rw [mass_prod, mass_pi, mass_pi, Fin.prod_univ_succ]
    rfl
theorem pi_finSnoc {n : ℕ} {A : Fin (n + 1) → Type*} (μ : ∀ i, Law (A i)) :
    pi μ = (pi fun i : Fin n => μ i.castSucc).bind fun x => (μ (Fin.last n)).map (Fin.snoc x) :=
  (eq_map_of_mass_equiv (Fin.snocEquiv A) (μ := (μ (Fin.last n)).prod (pi fun i : Fin n => μ i.castSucc)) fun w => by
    rw [mass_prod, mass_pi, mass_pi, Fin.prod_univ_castSucc, mul_comm]
    simp [Fin.snocEquiv]).trans (bind_comm (μ (Fin.last n)) _ fun a x => Law.pure (Fin.snoc x a))
theorem pi_sumElim [Finite ι] [Finite κ] (μ : ι ⊕ κ → Law α) :
    pi μ = (pi fun i => μ (.inl i)).bind fun x => (pi fun k => μ (.inr k)).map (Sum.elim x) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine eq_map_of_mass_equiv (Equiv.sumArrowEquivProdArrow ι κ α).symm
    (μ := (pi fun i => μ (.inl i)).prod (pi fun k => μ (.inr k))) fun w => ?_
  rw [mass_prod, mass_pi, mass_pi, mass_pi, Fintype.prod_sum_type]
  rfl
theorem pi_uncurry [Finite ι] [Finite κ] (μ : ι × κ → Law α) :
    pi μ = (pi fun i => pi fun k => μ (i, k)).map fun x p => x p.1 p.2 := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine eq_map_of_mass_equiv (Equiv.curry ι κ α).symm fun x => ?_
  simp only [mass_pi, Fintype.prod_prod_type]
  rfl
end Law
end

-- Shared/Probability/Fourier/EfronStein.lean
section
open Finset
namespace EfronStein
variable {ι κ : Type*} [DecidableEq ι]
def altSum (S : Finset ι) (g : Finset ι → ℝ) : ℝ := ∑ T ∈ S.powerset, (-1) ^ (S.card + T.card) * g T
theorem altSum_insert {i : ι} {S : Finset ι} (h : i ∉ S) (g : Finset ι → ℝ) :
    altSum (insert i S) g = altSum S (fun T => g (insert i T)) - altSum S g := by
  rw [altSum, sum_powerset_insert h, altSum, altSum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun T hT => ?_
  rw [card_insert_of_notMem h, card_insert_of_notMem fun hi => h (mem_powerset.1 hT hi)]
  simp only [pow_add, pow_one]
  ring
theorem sum_altSum (U : Finset ι) (g : Finset ι → ℝ) : ∑ S ∈ U.powerset, altSum S g = g U := by
  induction U using Finset.induction_on generalizing g with
  | empty => simp [altSum]
  | insert i U h ih =>
    rw [sum_powerset_insert h, ← sum_add_distrib, ← ih fun T => g (insert i T)]
    exact sum_congr rfl fun S hS => by rw [altSum_insert fun hi => h (mem_powerset.1 hS hi), add_sub_cancel]
variable [Fintype ι] {A : ι → Type*} (μ : ∀ i, Law (A i)) (f g : (∀ i, A i) → ℝ)
def condEx (T : Finset ι) (x : ∀ i, A i) : ℝ := (Law.pi μ).ex fun y => f (T.piecewise x y)
def component (S : Finset ι) (x : ∀ i, A i) : ℝ := altSum S fun T => condEx μ f T x
@[simp] theorem condEx_univ : condEx μ f univ = f := funext fun x => by simp [condEx]
@[simp] theorem condEx_empty (x : ∀ i, A i) : condEx μ f ∅ x = (Law.pi μ).ex f := by simp [condEx]
theorem condEx_erase (i : ι) (x : ∀ i, A i) :
    condEx μ f (univ.erase i) x = (μ i).ex fun a => f (Function.update x i a) := by
  rw [← Law.ex_pi_apply μ i]
  exact Law.ex_congr _ fun y => congrArg f (funext fun j => by
    by_cases h : j = i <;> [(subst h; simp); simp [h]])
theorem condEx_congr {T : Finset ι} {x y : ∀ i, A i} (h : ∀ i ∈ T, x i = y i) : condEx μ f T x = condEx μ f T y :=
  Law.ex_congr _ fun z => congrArg f (funext fun i => by by_cases hi : i ∈ T <;> simp [hi, h])
theorem ex_condEx (T : Finset ι) : (Law.pi μ).ex (condEx μ f T) = (Law.pi μ).ex f :=
  (Law.ex_comm _ _ fun x y => f (T.piecewise x y)).trans (congrArg (·.ex f) (Law.pi_resample μ (· ∈ T)))
theorem condEx_condEx (T U : Finset ι) (x : ∀ i, A i) : condEx μ (condEx μ f T) U x = condEx μ f (U ∩ T) x := by
  refine Eq.trans ?_ (ex_condEx μ (fun y => f ((U ∩ T).piecewise x y)) T)
  exact Law.ex_congr _ fun y => Law.ex_congr _ fun z => congrArg f (funext fun i => by
    by_cases hU : i ∈ U <;> by_cases hT : i ∈ T <;> simp [Finset.piecewise, hU, hT])
theorem ex_condEx_mul {T : Finset ι} (h : ∀ x y, (∀ i ∈ T, x i = y i) → g x = g y) :
    ((Law.pi μ).ex fun x => condEx μ f T x * g x) = (Law.pi μ).ex fun x => f x * g x := by
  rw [← ex_condEx μ (fun x => f x * g x) T]
  refine Law.ex_congr _ fun x => (Law.ex_mul_const _ _ _).symm.trans (Law.ex_congr _ fun y => ?_)
  exact congrArg _ (h _ _ fun i hi => (piecewise_eq_of_mem _ _ _ hi).symm)
theorem sum_powerset_component (T : Finset ι) (x : ∀ i, A i) : ∑ S ∈ T.powerset, component μ f S x = condEx μ f T x :=
  sum_altSum T _
theorem sum_component (x : ∀ i, A i) : ∑ S, component μ f S x = f x := by
  rw [← powerset_univ, sum_powerset_component, condEx_univ]
@[simp] theorem component_empty (x : ∀ i, A i) : component μ f ∅ x = (Law.pi μ).ex f := by simp [component, altSum]
theorem component_singleton (i : ι) (x : ∀ i, A i) : component μ f {i} x = condEx μ f {i} x - (Law.pi μ).ex f :=
  (altSum_insert (notMem_empty i) _).trans (by simp [altSum])
theorem component_congr {S : Finset ι} {x y : ∀ i, A i} (h : ∀ i ∈ S, x i = y i) :
    component μ f S x = component μ f S y :=
  sum_congr rfl fun _ hT => congrArg _ (condEx_congr μ f fun i hi => h i (mem_powerset.1 hT hi))
theorem component_add (S : Finset ι) (x : ∀ i, A i) :
    component μ (fun y => f y + g y) S x = component μ f S x + component μ g S x := by
  simp only [component, altSum, condEx, Law.ex_add, mul_add, sum_add_distrib]
theorem component_const_mul (c : ℝ) (S : Finset ι) (x : ∀ i, A i) :
    component μ (fun y => c * f y) S x = c * component μ f S x := by
  simp only [component, altSum, condEx, Law.ex_const_mul, mul_sum, mul_left_comm c]
theorem component_sum (s : Finset κ) (f : κ → (∀ i, A i) → ℝ) (S : Finset ι) (x : ∀ i, A i) :
    component μ (fun y => ∑ k ∈ s, f k y) S x = ∑ k ∈ s, component μ (f k) S x := by
  simp only [component, altSum, condEx, Law.ex_sum, mul_sum]
  exact sum_comm
theorem component_condEx (S U : Finset ι) (x : ∀ i, A i) :
    component μ (condEx μ f U) S x = if S ⊆ U then component μ f S x else 0 := by
  simp only [component, condEx_condEx]
  split_ifs with h
  · exact sum_congr rfl fun T hT => by simp only [inter_eq_left.2 ((mem_powerset.1 hT).trans h)]
  · obtain ⟨i, hi, hU⟩ := not_subset.1 h
    rw [← insert_erase hi, altSum_insert (notMem_erase i S)]
    simp only [insert_inter_of_notMem hU, sub_self]
theorem condEx_component (S U : Finset ι) (x : ∀ i, A i) :
    condEx μ (component μ f S) U x = if S ⊆ U then component μ f S x else 0 := by
  rw [← component_condEx]
  refine (Law.ex_sum _ _ _).trans (sum_congr rfl fun T _ => (Law.ex_const_mul _ _ _).trans (congrArg _ ?_))
  exact (condEx_condEx μ f T U x).trans (inter_comm T U ▸ condEx_condEx μ f U T x).symm
theorem ex_component_update {S : Finset ι} {i : ι} (h : i ∈ S) (x : ∀ i, A i) :
    ((μ i).ex fun a => component μ f S (Function.update x i a)) = 0 := by
  rw [← condEx_erase, condEx_component, if_neg fun sub => notMem_erase i univ (sub h)]
theorem ex_component_mul_component {S T : Finset ι} (h : S ≠ T) :
    ((Law.pi μ).ex fun x => component μ f S x * component μ g T x) = 0 := by
  have half (f g : (∀ i, A i) → ℝ) {S T : Finset ι} (h : ¬S ⊆ T) :
      ((Law.pi μ).ex fun x => component μ f S x * component μ g T x) = 0 := by
    rw [← ex_condEx_mul μ _ _ fun _ _ => component_congr μ g]
    simp [condEx_component, h]
  by_cases sub : S ⊆ T
  · simpa only [mul_comm] using half g f fun sub' => h (Subset.antisymm sub sub')
  · exact half f g sub
theorem ex_component_mul (S : Finset ι) :
    ((Law.pi μ).ex fun x => component μ f S x * g x) = (Law.pi μ).ex fun x => component μ f S x * component μ g S x := by
  conv_lhs => simp only [← sum_component μ g, mul_sum, Law.ex_sum]
  exact Fintype.sum_eq_single S fun T h => ex_component_mul_component μ f g h.symm
theorem plancherel :
    ∑ S, ((Law.pi μ).ex fun x => component μ f S x * component μ g S x) = (Law.pi μ).ex fun x => f x * g x := by
  simp only [← ex_component_mul μ f g, ← Law.ex_sum, ← sum_mul, sum_component]
def weight (S : Finset ι) : ℝ := (Law.pi μ).ex fun x => component μ f S x ^ 2
theorem weight_nonneg (S : Finset ι) : 0 ≤ weight μ f S := Law.ex_nonneg _ _ fun _ => sq_nonneg _
theorem parseval : ∑ S, weight μ f S = (Law.pi μ).ex fun x => f x ^ 2 := by simp only [weight, sq, plancherel]
theorem ex_condEx_sq (T : Finset ι) :
    ((Law.pi μ).ex fun x => condEx μ f T x ^ 2) = ∑ S : Finset ι with S ⊆ T, weight μ f S := by
  rw [← parseval, sum_filter]
  exact sum_congr rfl fun S _ => by by_cases h : S ⊆ T <;> simp [weight, component_condEx, h]
theorem variance_eq : (Law.pi μ).variance f = ∑ S ∈ univ.erase ∅, weight μ f S := by
  rw [Law.variance_eq, ← parseval, sum_erase_eq_sub (mem_univ ∅)]
  simp [weight]
def influence (i : ι) : ℝ := (Law.pi μ).ex fun x => (μ i).variance fun a => f (Function.update x i a)
theorem influence_eq_sub (i : ι) : influence μ f i =
    ((Law.pi μ).ex fun x => f x ^ 2) - (Law.pi μ).ex fun x => condEx μ f (univ.erase i) x ^ 2 := by
  rw [Law.ex_pi_update μ i fun x => f x ^ 2]
  simp only [influence, Law.variance_eq, Law.ex_sub, condEx_erase]
theorem influence_eq_sum (i : ι) : influence μ f i = ∑ S : Finset ι with i ∈ S, weight μ f S := by
  rw [influence_eq_sub, ex_condEx_sq, ← parseval, sum_filter, sum_filter, ← sum_sub_distrib]
  exact sum_congr rfl fun S _ => by by_cases h : i ∈ S <;> simp [subset_erase, h]
theorem influence_eq_half (i : ι) :
    influence μ f i = ((Law.pi μ).ex fun x => (μ i).ex fun a => (f x - f (Function.update x i a)) ^ 2) / 2 := by
  rw [Law.ex_pi_update μ i fun x => (μ i).ex fun a => (f x - f (Function.update x i a)) ^ 2, ← Law.ex_div_const]
  refine Law.ex_congr _ fun x => ?_
  simp only [Function.update_idem, Law.variance_eq, sub_sq, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul,
    Law.ex_mul_const]
  ring
theorem sum_influence : ∑ i, influence μ f i = ∑ S : Finset ι, S.card * weight μ f S := by
  simp only [influence_eq_sum, sum_filter]
  rw [sum_comm]
  simp
theorem variance_le_sum_influence : (Law.pi μ).variance f ≤ ∑ i, influence μ f i := by
  rw [variance_eq, sum_influence, ← sum_erase univ (a := ∅) (f := fun S : Finset ι => S.card * weight μ f S) (by simp)]
  exact sum_le_sum fun S hS => le_mul_of_one_le_left (weight_nonneg μ f S)
    (Nat.one_le_cast.2 (card_pos.2 (nonempty_iff_ne_empty.2 (ne_of_mem_erase hS))))
theorem sum_variance_condEx_le : ∑ i, (Law.pi μ).variance (condEx μ f {i}) ≤ (Law.pi μ).variance f := by
  have one (i : ι) : (Law.pi μ).variance (condEx μ f {i}) = weight μ f {i} := by
    simp only [Law.variance, weight, component_singleton, ex_condEx]
  rw [sum_congr rfl fun i _ => one i, variance_eq, ← sum_image (g := fun i : ι => ({i} : Finset ι)) (by simp [Set.InjOn])]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 (by simp)) fun S _ _ => weight_nonneg μ f S
end EfronStein
theorem efron_stein {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} (μ : ∀ i, Law (A i)) (f : (∀ i, A i) → ℝ) :
    (Law.pi μ).variance f ≤
      (∑ i, (Law.pi μ).ex fun x => (μ i).ex fun a => (f x - f (Function.update x i a)) ^ 2) / 2 := by
  simpa only [EfronStein.influence_eq_half, sum_div] using EfronStein.variance_le_sum_influence μ f
end

-- Shared/Probability/Conditioning.lean
section
namespace Law
variable {α β ι : Type*} {μ : Law α} {E F : α → Prop}
theorem ex_cond [DecidablePred E] (h : 0 < μ.pr E) (φ : α → ℝ) :
    (μ.cond E).ex φ = (μ.ex fun a => if E a then φ a else 0) / μ.pr E := by
  rw [Law.cond, dif_pos h, ex_ofFinset, μ.ex_eq_sum_support, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
theorem cond_of_pr_eq_zero (h : μ.pr E = 0) : μ.cond E = μ := by rw [Law.cond, dif_neg (not_lt.2 h.le)]
theorem pr_mul_ex_cond (μ : Law α) (E : α → Prop) [DecidablePred E] (φ : α → ℝ) :
    μ.pr E * (μ.cond E).ex φ = μ.ex fun a => if E a then φ a else 0 := by
  rcases (μ.pr_nonneg E).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact ((μ.ex_congr_support fun a ha => if_neg (pr_eq_zero_iff.1 h.symm a ha)).trans (μ.ex_const 0)).symm
  · rw [ex_cond h, mul_div_cancel₀ _ h.ne']
theorem pr_mul_pr_cond (μ : Law α) (E F : α → Prop) : μ.pr E * (μ.cond E).pr F = μ.pr fun a => E a ∧ F a := by
  classical
  rw [(μ.cond E).pr_eq, pr_mul_ex_cond, pr_eq]
  exact μ.ex_congr fun a => by by_cases h : E a <;> simp [h]
theorem pr_cond (h : 0 < μ.pr E) (F : α → Prop) : (μ.cond E).pr F = (μ.pr fun a => E a ∧ F a) / μ.pr E := by
  rw [← pr_mul_pr_cond, mul_div_cancel_left₀ _ h.ne']
theorem pr_cond_le (h : 0 < μ.pr E) (F : α → Prop) : (μ.cond E).pr F ≤ μ.pr F / μ.pr E :=
  (pr_cond h F).trans_le (div_le_div_of_nonneg_right (μ.pr_mono fun _ h => h.2) h.le)
theorem pr_cond_self (h : 0 < μ.pr E) : (μ.cond E).pr E = 1 := by simp only [pr_cond h, and_self, div_self h.ne']
theorem mass_cond [DecidablePred E] (h : 0 < μ.pr E) (a : α) :
    (μ.cond E).mass a = if E a then μ.mass a / μ.pr E else 0 := by
  rw [mass, pr_cond h]
  split_ifs with ha
  · exact congrArg (· / _) (μ.pr_congr fun b => ⟨fun e => e.2, fun e => ⟨e ▸ ha, e⟩⟩)
  · rw [μ.pr_eq_zero fun b (e : E b ∧ b = a) => ha (e.2 ▸ e.1), zero_div]
theorem mem_support_cond (h : 0 < μ.pr E) {a : α} : a ∈ (μ.cond E).support ↔ a ∈ μ.support ∧ E a := by
  classical
  by_cases ha : E a <;> simp [mem_support, mass_cond h, ha, h.ne']
theorem support_cond_subset (μ : Law α) (E : α → Prop) : (μ.cond E).support ⊆ μ.support := by
  rcases (μ.pr_nonneg E).eq_or_lt with h | h
  · rw [cond_of_pr_eq_zero h.symm]
  · exact fun a ha => ((mem_support_cond h).1 ha).1
theorem cond_eq_self (h : ∀ a ∈ μ.support, E a) : μ.cond E = μ := ext_pr fun a => by
  rw [← one_mul (pr _ _), ← pr_eq_one_iff.2 h, pr_mul_pr_cond]
  exact μ.pr_congr_support fun b hb => and_iff_right (h b hb)
@[simp] protected theorem cond_true (μ : Law α) : (μ.cond fun _ => True) = μ := cond_eq_self fun _ _ => trivial
theorem cond_cond (h : 0 < μ.pr fun a => E a ∧ F a) : (μ.cond E).cond F = μ.cond fun a => E a ∧ F a := by
  have hE : 0 < μ.pr E := h.trans_le (μ.pr_mono fun _ h => h.1)
  have hF : 0 < (μ.cond E).pr F := (pr_cond hE F).symm ▸ div_pos h hE
  refine ext_pr fun a => ?_
  rw [pr_cond hF, pr_cond hE, pr_cond hE, pr_cond h, div_div_div_cancel_right₀ hE.ne']
  simp only [and_assoc]
theorem cond_map (μ : Law α) (f : α → β) (G : β → Prop) : (μ.map f).cond G = (μ.cond fun a => G (f a)).map f := by
  rcases (μ.pr_nonneg fun a => G (f a)).eq_or_lt with h | h
  · rw [cond_of_pr_eq_zero h.symm, cond_of_pr_eq_zero (μ := μ.map f) h.symm]
  · exact ext_pr fun b => (pr_cond (μ := μ.map f) h _).trans (pr_cond h (f · = b)).symm
theorem pr_fiber_pos (X : α → β) {a : α} (h : a ∈ μ.support) : 0 < μ.pr (X · = X a) := pr_pos_iff.2 ⟨a, h, rfl⟩
theorem ex_eq_cond_add_cond (μ : Law α) (E : α → Prop) (φ : α → ℝ) :
    μ.ex φ = μ.pr E * (μ.cond E).ex φ + (1 - μ.pr E) * (μ.cond fun a => ¬E a).ex φ := by
  classical
  rw [← pr_not, pr_mul_ex_cond, pr_mul_ex_cond, ← ex_add]
  exact μ.ex_congr fun a => by by_cases h : E a <;> simp [h]
theorem ex_ex_cond (μ : Law α) (X : α → β) (φ : β → α → ℝ) :
    ((μ.map X).ex fun x => (μ.cond (X · = x)).ex (φ x)) = μ.ex fun a => φ (X a) a := by
  classical
  rw [(μ.map X).ex_eq_sum_support]
  simp only [mass_map, pr_mul_ex_cond, ← ex_sum]
  exact μ.ex_congr_support fun a ha => by rw [Finset.sum_ite_eq, if_pos (mem_support_map.2 ⟨a, ha, rfl⟩)]
theorem map_bind_cond (μ : Law α) (X : α → β) : ((μ.map X).bind fun x => μ.cond (X · = x)) = μ :=
  ext' fun φ => μ.ex_ex_cond X fun _ => φ
theorem prod_cond {ν : Law β} {G : β → Prop} (hE : 0 < μ.pr E) (hG : 0 < ν.pr G) :
    ((μ.prod ν).cond fun w => E w.1 ∧ G w.2) = (μ.cond E).prod (ν.cond G) := by
  classical
  refine ext_mass fun w => ?_
  rw [mass_cond ((mul_pos hE hG).trans_eq (pr_prod_and ..).symm), pr_prod_and, mass_prod, mass_prod, mass_cond hE,
    mass_cond hG]
  by_cases h : E w.1 <;> by_cases h' : G w.2 <;> simp [h, h', div_mul_div_comm]
theorem pi_cond [Finite ι] {A : ι → Type*} {μ : ∀ i, Law (A i)} {E : ∀ i, A i → Prop} (h : ∀ i, 0 < (μ i).pr (E i)) :
    ((pi μ).cond fun x => ∀ i, E i (x i)) = pi fun i => (μ i).cond (E i) := by
  have := Fintype.ofFinite ι
  refine ext_mass fun x => ?_
  rw [mass_pi, mass, pr_cond ((Finset.prod_pos fun i _ => h i).trans_eq (pr_pi_forall μ E).symm), pr_pi_forall]
  simp only [mass, pr_cond (h _), Finset.prod_div_distrib, ← pr_pi_forall, forall_and, funext_iff]
def tilt (μ : Law α) (f : α → ℝ) (h0 : ∀ a, 0 ≤ f a) (h1 : μ.ex f = 1) : Law α :=
  ofFinset μ.support (fun a => μ.mass a * f a) (fun a _ => mul_nonneg (μ.mass_nonneg a) (h0 a))
    ((μ.ex_eq_sum_support f).symm.trans h1)
@[simp] theorem ex_tilt (μ : Law α) (f : α → ℝ) (h0 h1) (φ : α → ℝ) :
    (μ.tilt f h0 h1).ex φ = μ.ex fun a => f a * φ a := by
  simp only [tilt, ex_ofFinset, μ.ex_eq_sum_support, mul_assoc]
theorem mass_tilt (μ : Law α) (f : α → ℝ) (h0 h1) (a : α) : (μ.tilt f h0 h1).mass a = μ.mass a * f a := by
  simp only [mass, pr, ex_tilt, ← ex_mul_const]
  exact μ.ex_congr fun b => by by_cases h : b = a <;> simp [h]
end Law
end

-- Shared/Probability/Uniform.lean
section
variable {α β γ Ω Ω' Ξ ι : Type*}
theorem ex_unifOn (s : Finset α) (h : s.Nonempty) (φ : α → ℝ) : (unifOn s h).ex φ = (∑ a ∈ s, φ a) / s.card := by
  rw [unifOn, Law.ex_ofFinset, ← Finset.mul_sum, inv_mul_eq_div]
theorem pr_unifOn (s : Finset α) (h : s.Nonempty) (E : α → Prop) [DecidablePred E] :
    (unifOn s h).pr E = (s.filter E).card / s.card := by rw [Law.pr_eq, ex_unifOn, Finset.sum_boole]
theorem mass_unifOn [DecidableEq α] (s : Finset α) (h : s.Nonempty) (a : α) :
    (unifOn s h).mass a = if a ∈ s then 1 / (s.card : ℝ) else 0 := by rw [unifOn, Law.mass_ofFinset, one_div]
@[simp] theorem support_unifOn (s : Finset α) (h : s.Nonempty) : (unifOn s h).support = s := by
  classical
  ext a
  simp [Law.mem_support, mass_unifOn, h.ne_empty]
theorem unif_eq_unifOn (Ω : Type*) [Fintype Ω] [Nonempty Ω] : unif Ω = unifOn Finset.univ Finset.univ_nonempty := by
  rw [unif]
  exact congrArg (fun i : Fintype Ω => unifOn (@Finset.univ Ω i) (@Finset.univ_nonempty Ω i _))
    (Subsingleton.elim (Fintype.ofFinite Ω) _)
theorem ex_unif (Ω : Type*) [Fintype Ω] [Nonempty Ω] (φ : Ω → ℝ) : (unif Ω).ex φ = (∑ ω, φ ω) / Fintype.card Ω := by
  rw [unif_eq_unifOn, ex_unifOn, Finset.card_univ]
theorem sum_eq_card_mul_ex_unif [Fintype Ω] [Nonempty Ω] (φ : Ω → ℝ) : ∑ ω, φ ω = Fintype.card Ω * (unif Ω).ex φ := by
  rw [ex_unif, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
theorem pr_unif (Ω : Type*) [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) [DecidablePred E] :
    (unif Ω).pr E = (Finset.univ.filter E).card / Fintype.card Ω := by rw [unif_eq_unifOn, pr_unifOn, Finset.card_univ]
theorem pr_unif_mem [Fintype Ω] [Nonempty Ω] (s : Finset Ω) : (unif Ω).pr (· ∈ s) = s.card / Fintype.card Ω := by
  classical
  rw [pr_unif, show Finset.univ.filter (· ∈ s) = s by ext; simp]
theorem mass_unif [Fintype Ω] [Nonempty Ω] (a : Ω) : (unif Ω).mass a = 1 / Fintype.card Ω := by
  classical
  rw [unif_eq_unifOn, mass_unifOn, if_pos (Finset.mem_univ a), Finset.card_univ]
theorem pr_unif_eq [Fintype Ω] [Nonempty Ω] (a : Ω) : (unif Ω).pr (· = a) = 1 / Fintype.card Ω := mass_unif a
theorem unifOn_cond (s : Finset α) (hs : s.Nonempty) (E : α → Prop) [DecidablePred E] (h : (s.filter E).Nonempty) :
    (unifOn s hs).cond E = unifOn (s.filter E) h := by
  classical
  have pos : 0 < (unifOn s hs).pr E := Law.pr_pos_iff.2 (h.imp fun a ha => by simpa using ha)
  refine Law.ext' fun φ => ?_
  rw [Law.ex_cond pos, pr_unifOn, ex_unifOn, ex_unifOn, Finset.sum_filter,
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 (Finset.card_pos.2 hs).ne')]
theorem unif_cond [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) [DecidablePred E] (h : (Finset.univ.filter E).Nonempty) :
    (unif Ω).cond E = unifOn (Finset.univ.filter E) h := by rw [unif_eq_unifOn, unifOn_cond _ _ _ h]
theorem law_eq_unifOn_of_injective [Fintype Ω] [Nonempty Ω] {X : Ω → α} (inj : Function.Injective X) {s : Finset α}
    (h : s.Nonempty) (range : ∀ a, a ∈ s ↔ ∃ ω, X ω = a) : law X = unifOn s h := by
  obtain rfl : s = Finset.univ.map ⟨X, inj⟩ := by ext; simp [range]
  exact Law.ext' fun φ => by rw [law, Law.ex_map, ex_unif, ex_unifOn, Finset.sum_map, Finset.card_map]; rfl
section Uniform
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ξ] [Nonempty Ξ]
theorem mass_unif' (a : Ω) : (unif Ω).mass a = 1 / Nat.card Ω := by
  have := Fintype.ofFinite Ω
  rw [mass_unif, Nat.card_eq_fintype_card]
theorem pr_unif' (E : Ω → Prop) : (unif Ω).pr E = Nat.card {ω // E ω} / Nat.card Ω := by
  classical
  have := Fintype.ofFinite Ω
  rw [pr_unif, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
@[simp] theorem mem_support_unif (a : Ω) : a ∈ (unif Ω).support := by
  have := Fintype.ofFinite Ω
  simp [unif_eq_unifOn]
theorem pr_unif_pos {E : Ω → Prop} (h : ∃ ω, E ω) : 0 < (unif Ω).pr E := by simpa [Law.pr_pos_iff] using h
theorem Law.eq_unif_of_mass_eq {μ : Law Ω} (h : ∀ a b, μ.mass a = μ.mass b) : μ = unif Ω := by
  have := Fintype.ofFinite Ω
  refine Law.ext_mass fun a => ?_
  rw [mass_unif, ← μ.sum_mass, ← ex_unif, Law.ex_congr _ fun b => h b a, Law.ex_const]
theorem unif_cond_eq_law (E : Ω → Prop) [Nonempty {ω // E ω}] : (unif Ω).cond E = law (Subtype.val : {ω // E ω} → Ω) := by
  classical
  have := Fintype.ofFinite Ω
  have h : (Finset.univ.filter E).Nonempty := ‹Nonempty {ω // E ω}›.elim fun ω => ⟨ω, by simp [ω.2]⟩
  rw [unif_cond E h, law_eq_unifOn_of_injective Subtype.val_injective h (by simp)]
@[simp] theorem ex_law (X : Ω → α) (φ : α → ℝ) : (law X).ex φ = (unif Ω).ex fun ω => φ (X ω) := rfl
@[simp] theorem mem_support_law {X : Ω → α} {a : α} : a ∈ (law X).support ↔ ∃ ω, X ω = a := by
  simp only [law, Law.mem_support_map, mem_support_unif, true_and]
@[simp] theorem pr_law (X : Ω → α) (E : α → Prop) : (law X).pr E = (unif Ω).pr fun ω => E (X ω) :=
  rfl
@[simp] theorem law_id : (law fun ω : Ω => ω) = unif Ω := rfl
@[simp] theorem unif_map (X : Ω → α) : (unif Ω).map X = law X := rfl
@[simp] theorem law_map (X : Ω → α) (f : α → β) : (law X).map f = law fun ω => f (X ω) := rfl
@[simp] theorem law_bind (X : Ω → α) (f : α → Law β) : (law X).bind f = (unif Ω).bind fun ω => f (X ω) := rfl
@[simp] theorem law_const (a : α) : (law fun _ : Ω => a) = Law.pure a :=
  (unif Ω).map_const a
theorem law_congr {X Y : Ω → α} (h : ∀ ω, X ω = Y ω) : law X = law Y :=
  congrArg law (funext h)
theorem pr_eq_of_unif {A : Type*} [Fintype A] [Nonempty A] {Y : Ω → A} (h : law Y = unif A) (a : A) :
    ((unif Ω).pr fun ω => Y ω = a) = 1 / Fintype.card A :=
  (congrArg (·.pr (· = a)) h).trans (pr_unif_eq a)
theorem law_bijective {e : Ω → Ω'} (h : Function.Bijective e) : law e = unif Ω' := by
  refine (Law.eq_map_of_mass_equiv (Equiv.ofBijective e h) fun ω => ?_).symm
  rw [mass_unif', mass_unif', Nat.card_congr (Equiv.ofBijective e h)]
theorem law_equiv (e : Ω' ≃ Ω) (X : Ω → α) : (law fun ω => X (e ω)) = law X :=
  congrArg (·.map X) (law_bijective e.bijective)
theorem law_comp {e : Ω' → Ω} (h : law e = unif Ω) (X : Ω → α) : (law fun ω => X (e ω)) = law X :=
  congrArg (·.map X) h
theorem law_comp_congr {X : Ω → α} {Y : Ω' → α} (h : law X = law Y) (f : α → β) :
    (law fun ω => f (X ω)) = law fun ω => f (Y ω) :=
  congrArg (·.map f) h
theorem unif_prod_unif : (unif Ξ).prod (unif Ω) = unif (Ξ × Ω) :=
  Law.ext_mass fun w => by simp only [Law.mass_prod, mass_unif', Nat.card_prod, Nat.cast_mul, one_div, mul_inv]
theorem law_prod (X : Ξ × Ω → α) : law X = (unif Ξ).bind fun ξ => law fun ω => X (ξ, ω) :=
  congrArg (·.map X) unif_prod_unif.symm
theorem law_prod' (X : Ω × Ξ → α) : law X = (unif Ξ).bind fun ξ => law fun ω => X (ω, ξ) :=
  (law_equiv (Equiv.prodComm Ξ Ω) X).symm.trans (law_prod _)
theorem law_left_comm (X : Ω × Ξ × Ω' → α) : law X = law fun p : Ξ × Ω × Ω' => X (p.2.1, p.1, p.2.2) :=
  (law_equiv ⟨_, fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩ X).symm
theorem law_right_comm (X : (Ω × Ξ) × Ω' → α) : law X = law fun p : (Ω × Ω') × Ξ => X ((p.1.1, p.2), p.1.2) :=
  (law_equiv ⟨_, fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩ X).symm
theorem unif_prod : unif (Ξ × Ω) = (unif Ξ).bind fun ξ => (unif Ω).map fun ω => (ξ, ω) := law_prod fun p => p
theorem law_pair (X : Ω → α) (Y : Ω' → β) : (law fun p : Ω × Ω' => (X p.1, Y p.2)) = (law X).prod (law Y) :=
  law_prod _
theorem law_finCons {n : ℕ} (X : (Fin (n + 1) → Ω) → α) :
    law X = (unif Ω).bind fun a => law fun ρ => X (Fin.cons a ρ) :=
  (law_equiv (Fin.consEquiv fun _ => Ω) X).symm.trans (law_prod _)
theorem ex_unif_pair (φ : Ξ × Ω → ℝ) :
    (unif (Ξ × Ω)).ex φ = (unif Ξ).ex fun ξ => (unif Ω).ex fun ω => φ (ξ, ω) := by
  rw [unif_prod]
  rfl
theorem pr_unif_prod (E : Ξ × Ω → Prop) :
    (unif (Ξ × Ω)).pr E = (unif Ξ).ex fun ξ => (unif Ω).pr fun ω => E (ξ, ω) :=
  ex_unif_pair _
theorem law_prod_congr {X : Ξ × Ω → α} {Y : Ξ × Ω' → α} (h : ∀ ξ, (law fun ω => X (ξ, ω)) = law fun ω => Y (ξ, ω)) :
    law X = law Y := by
  rw [law_prod X, law_prod Y, funext h]
theorem law_prod_const {X : Ξ × Ω → α} {μ : Law α} (h : ∀ ξ, (law fun ω => X (ξ, ω)) = μ) : law X = μ := by
  simp only [law_prod X, h, Law.bind_const]
theorem law_comp_fst {e : Ξ → Ω' → Ω} (h : ∀ ξ, law (e ξ) = unif Ω) (X : Ω × Ξ → α) :
    (law fun p : Ω' × Ξ => X (e p.2 p.1, p.2)) = law X := by
  rw [law_prod', law_prod' X]
  exact Law.bind_congr _ fun ξ => law_comp (h ξ) fun ω => X (ω, ξ)
theorem law_comp_snd {e : Ξ → Ω' → Ω} (h : ∀ ξ, law (e ξ) = unif Ω) (X : Ξ × Ω → α) :
    (law fun p : Ξ × Ω' => X (p.1, e p.1 p.2)) = law X :=
  law_prod_congr (Y := X) fun ξ => law_comp (h ξ) fun ω => X (ξ, ω)
@[simp] theorem law_fst (X : Ω → α) : (law fun p : Ω × Ξ => X p.1) = law X :=
  (law_prod' fun p : Ω × Ξ => X p.1).trans ((unif Ξ).bind_const (law X))
@[simp] theorem law_snd (X : Ω → α) : (law fun p : Ξ × Ω => X p.2) = law X :=
  (law_prod fun p : Ξ × Ω => X p.2).trans ((unif Ξ).bind_const (law X))
theorem pr_unif_fst (E : Ω → Prop) : ((unif (Ω × Ξ)).pr fun p => E p.1) = (unif Ω).pr E :=
  congrArg (·.pr E) (law_fst fun ω => ω)
theorem pr_unif_snd (E : Ω → Prop) : ((unif (Ξ × Ω)).pr fun p => E p.2) = (unif Ω).pr E :=
  congrArg (·.pr E) (law_snd fun ω => ω)
theorem law_fst_of_bijective {e : Ξ → Ω × Ω'} (h : Function.Bijective e) : (law fun ξ => (e ξ).1) = unif Ω :=
  (law_comp (law_bijective h) Prod.fst).trans (law_fst fun ω => ω)
theorem law_pair_unif [Finite α] [Nonempty α] [Finite β] [Nonempty β] {X : Ξ → α} {Y : Ξ → Ω → β}
    (hX : law X = unif α) (hY : ∀ ξ, law (Y ξ) = unif β) : (law fun p : Ξ × Ω => (X p.1, Y p.1 p.2)) = unif (α × β) :=
  calc (law fun p : Ξ × Ω => (X p.1, Y p.1 p.2))
      = law fun p : Ξ × β => (X p.1, p.2) := law_prod_congr fun ξ => law_comp (hY ξ) fun b => (X ξ, b)
    _ = (unif β).bind fun b => law fun a : α => (a, b) :=
      (law_prod' _).trans (congrArg _ (funext fun b => law_comp hX fun a => (a, b)))
    _ = unif (α × β) := (law_prod' fun p : α × β => p).symm
theorem law_add_left [AddGroup Ω] (c : Ω) : (law fun ω : Ω => c + ω) = unif Ω :=
  law_bijective (Equiv.addLeft c).bijective
theorem law_add_right [AddGroup Ω] (c : Ω) : (law fun ω : Ω => ω + c) = unif Ω :=
  law_bijective (Equiv.addRight c).bijective
theorem law_of_surjective [AddGroup Ω] [AddGroup Ω'] (f : Ω →+ Ω') (h : Function.Surjective f) : law f = unif Ω' := by
  have shift : ∀ y, (law fun ω => f ω + y) = law f := fun y => by
    obtain ⟨c, rfl⟩ := h y
    exact (law_congr fun ω => (map_add f ω c).symm).trans (law_comp (law_add_right c) f)
  calc law f = (unif Ω').bind fun y => law fun ω => f ω + y := by simp only [shift, Law.bind_const]
    _ = law fun p : Ω × Ω' => f p.1 + p.2 := (law_prod' fun p : Ω × Ω' => f p.1 + p.2).symm
    _ = unif Ω' := by simp only [law_prod fun p : Ω × Ω' => f p.1 + p.2, law_add_left, Law.bind_const]
theorem law_eq_of_range_eq [AddGroup Ω] [AddGroup Ω'] [AddGroup α] (f : Ω →+ α) (g : Ω' →+ α) (h : f.range = g.range) :
    law f = law g := by
  have : Finite g.range := Finite.of_surjective _ g.rangeRestrict_surjective
  have hf : Function.Surjective (f.codRestrict g.range fun ω => h ▸ ⟨ω, rfl⟩) := fun ⟨y, hy⟩ => by
    obtain ⟨ω, rfl⟩ : y ∈ f.range := h ▸ hy
    exact ⟨ω, rfl⟩
  exact law_comp_congr ((law_of_surjective _ hf).trans (law_of_surjective _ g.rangeRestrict_surjective).symm)
    Subtype.val
theorem exists_perm_of_law_eq {X Y : Ω → β} (h : law X = law Y) : ∃ e : Equiv.Perm Ω, ∀ ω, Y (e ω) = X ω := by
  classical
  have := Fintype.ofFinite Ω
  have card (b : β) : Fintype.card {ω // X ω = b} = Fintype.card {ω // Y ω = b} := by
    have e := congrArg (Law.pr · (· = b)) h
    simp only [pr_law, pr_unif] at e
    rw [div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at e
    simpa only [Fintype.card_subtype] using e
  exact ⟨Equiv.ofFiberEquiv fun b => Fintype.equivOfCardEq (card b), Equiv.ofFiberEquiv_map _⟩
theorem ex_unif_comp {e : Ω' → Ω} (h : law e = unif Ω) (φ : Ω → ℝ) : ((unif Ω').ex fun ω => φ (e ω)) = (unif Ω).ex φ :=
  congrArg (·.ex φ) h
theorem pr_unif_comp {e : Ω' → Ω} (h : law e = unif Ω) (E : Ω → Prop) : ((unif Ω').pr fun ω => E (e ω)) = (unif Ω).pr E :=
  congrArg (·.pr E) h
theorem ex_unif_equiv (e : Ω' ≃ Ω) (φ : Ω → ℝ) : ((unif Ω').ex fun ω => φ (e ω)) = (unif Ω).ex φ :=
  ex_unif_comp (law_bijective e.bijective) φ
theorem pr_unif_equiv (e : Ω' ≃ Ω) (E : Ω → Prop) : ((unif Ω').pr fun ω => E (e ω)) = (unif Ω).pr E :=
  pr_unif_comp (law_bijective e.bijective) E
theorem law_mul_left [Group Ω] (c : Ω) : (law fun ω : Ω => c * ω) = unif Ω := law_bijective (Equiv.mulLeft c).bijective
theorem law_mul_right [Group Ω] (c : Ω) : (law fun ω : Ω => ω * c) = unif Ω := law_bijective (Equiv.mulRight c).bijective
theorem law_inv [Group Ω] : (law fun ω : Ω => ω⁻¹) = unif Ω := law_bijective inv_involutive.bijective
theorem law_eq_unif_of_symm {X : Ω → Ω'} (h : ∀ a b, ∃ e : Ω ≃ Ω, ∀ ω, X (e ω) = a ↔ X ω = b) : law X = unif Ω' :=
  Law.eq_unif_of_mass_eq fun a b => (h a b).elim fun e he => (pr_unif_equiv e (X · = a)).symm.trans (Law.pr_congr _ he)
end Uniform
theorem unif_pi [Finite ι] (Ω : ι → Type*) [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] :
    unif (∀ i, Ω i) = Law.pi fun i => unif (Ω i) := by
  classical
  have := Fintype.ofFinite ι
  have := fun i => Fintype.ofFinite (Ω i)
  exact Law.ext_mass fun x => by
    simp only [Law.mass_pi, mass_unif, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
theorem unif_fun (ι Ω : Type*) [Finite ι] [Finite Ω] [Nonempty Ω] : unif (ι → Ω) = (unif Ω).iid ι := unif_pi _
theorem law_pi_eq_pi [Finite ι] {Ω A : ι → Type*} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] (X : ∀ i, Ω i → A i) :
    (law fun (ω : ∀ i, Ω i) i => X i (ω i)) = Law.pi fun i => law (X i) := by
  simp only [law, Law.pi_map, unif_pi Ω]
theorem ex_unif_prod [Fintype ι] {Ω : ι → Type*} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] (φ : ∀ i, Ω i → ℝ) :
    ((unif (∀ i, Ω i)).ex fun ω => ∏ i, φ i (ω i)) = ∏ i, (unif (Ω i)).ex (φ i) := by rw [unif_pi, Law.ex_pi_prod]
theorem pr_unif_forall [Fintype ι] [Finite Ω] [Nonempty Ω] (E : Ω → Prop) :
    ((unif (ι → Ω)).pr fun ω => ∀ i, E (ω i)) = (unif Ω).pr E ^ Fintype.card ι := by rw [unif_fun, Law.pr_iid_forall]
theorem ex_unif_bool (φ : Bool → ℝ) : (unif Bool).ex φ = (φ false + φ true) / 2 := by simp [ex_unif, add_comm]
theorem ex_unif_F2 (φ : ZMod 2 → ℝ) : (unif (ZMod 2)).ex φ = (φ 0 + φ 1) / 2 := by
  rw [ex_unif, ZMod.card, show ∑ b, φ b = φ 0 + φ 1 from Fin.sum_univ_two φ, Nat.cast_ofNat]
end

-- Shared/Probability/Bernoulli.lean
section
variable {α ι : Type*} {p : ℝ}
theorem ex_coin (h0 : 0 ≤ p) (h1 : p ≤ 1) (φ : Bool → ℝ) : (coin p).ex φ = p * φ true + (1 - p) * φ false := by
  rw [coin, Law.ex_ofFinset, min_eq_right h1, max_eq_right h0]
  simp
theorem coin_eq_clamp (p : ℝ) : coin p = coin (max 0 (min 1 p)) := Law.ext' fun φ => by
  rw [ex_coin (le_max_left _ _) (by simp), coin, Law.ex_ofFinset]
  simp
theorem mass_coin (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : (coin p).mass b = if b then p else 1 - p := by
  cases b <;> simp [Law.mass, Law.pr, ex_coin h0 h1]
theorem pr_coin (h0 : 0 ≤ p) (h1 : p ≤ 1) : (coin p).pr (· = true) = p := mass_coin h0 h1 true
theorem Law.map_eq_coin (μ : Law α) (X : α → Bool) : μ.map X = coin (μ.pr (X · = true)) := Law.ext' fun φ => by
  rw [ex_coin (μ.pr_nonneg _) (μ.pr_le_one _), ← Law.ex_ite, Law.ex_map]
  exact μ.ex_congr fun a => by cases X a <;> rfl
@[simp] theorem coin_zero : coin 0 = Law.pure false := Law.ext' fun φ => by simp [ex_coin le_rfl zero_le_one]
@[simp] theorem coin_one : coin 1 = Law.pure true := Law.ext' fun φ => by simp [ex_coin zero_le_one le_rfl]
theorem coin_half : coin (1 / 2) = unif Bool := Law.ext' fun φ => by
  rw [ex_coin (by norm_num) (by norm_num), ex_unif_bool]
  ring
theorem ex_bernoulliBit (h0 : 0 ≤ p) (h1 : p ≤ 1) (φ : ZMod 2 → ℝ) : (bernoulliBit p).ex φ = p * φ 1 + (1 - p) * φ 0 :=
  ex_coin h0 h1 (fun b => φ (if b then 1 else 0))
theorem mass_bernoulliBit (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : ZMod 2) :
    (bernoulliBit p).mass b = if b = 1 then p else 1 - p := by
  have ne : (0 : ZMod 2) ≠ 1 := by decide
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b with rfl | rfl <;>
    simp [Law.mass, Law.pr, ex_bernoulliBit h0 h1, ne, ne.symm]
theorem Law.map_eq_bernoulliBit (μ : Law α) (X : α → ZMod 2) : μ.map X = bernoulliBit (μ.pr (X · = 1)) := by
  have h := μ.map_eq_coin fun a => decide (X a = 1)
  simp only [decide_eq_true_eq] at h
  rw [bernoulliBit, ← h, Law.map_map]
  exact μ.map_congr fun a => (by decide : ∀ b : ZMod 2, b = if decide (b = 1) then 1 else 0) (X a)
theorem bernoulliBit_half : bernoulliBit (1 / 2) = unif (ZMod 2) := Law.ext' fun φ => by
  rw [ex_bernoulliBit (by norm_num) (by norm_num), ex_unif_F2]
  ring
theorem mass_bernoulli [Fintype ι] (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ι → ZMod 2) :
    (bernoulliBits ι p).mass x = ∏ i, if x i = 1 then p else 1 - p := by
  simp only [bernoulliBits, Law.mass_pi, mass_bernoulliBit h0 h1]
theorem bernoulli_half [Finite ι] : bernoulliBits ι (1 / 2) = unif (ι → ZMod 2) := by
  rw [bernoulliBits, bernoulliBit_half, unif_fun]
theorem law_eq_bernoulli {Ω : Type*} [Finite ι] [Finite Ω] [Nonempty Ω] {X : Ω → ZMod 2}
    (h : ((unif Ω).pr fun ω => X ω = 1) = p) : (law fun (c : ι → Ω) i => X (c i)) = bernoulliBits ι p := by
  rw [law_pi_eq_pi fun _ : ι => X, bernoulliBits, ← h, ← Law.map_eq_bernoulliBit]
  rfl
end

-- Shared/Probability/Distance.lean
section
variable {α β Ξ ι : Type*} {ε δ : ℝ} {μ ν ρ : Law α}
theorem Close.refl (μ : Law α) : Close 0 μ μ := fun _ => by simp
theorem Close.symm (h : Close ε μ ν) : Close ε ν μ := fun E => abs_sub_comm (μ.pr E) _ ▸ h E
theorem Close.trans (h : Close ε μ ν) (h' : Close δ ν ρ) : Close (ε + δ) μ ρ :=
  fun E => (abs_sub_le _ _ _).trans (add_le_add (h E) (h' E))
theorem Close.mono (h : Close ε μ ν) (he : ε ≤ δ) : Close δ μ ν := fun E => (h E).trans he
theorem Close.nonneg (h : Close ε μ ν) : 0 ≤ ε := (abs_nonneg _).trans (h fun _ => True)
theorem Close.of_eq (h : μ = ν) (nonneg : 0 ≤ ε) : Close ε μ ν := h ▸ (Close.refl μ).mono nonneg
theorem Close.pr_le (h : Close ε μ ν) (E : α → Prop) : μ.pr E ≤ ν.pr E + ε := by linarith [(abs_le.1 (h E)).2]
theorem close_of_pr_le (h : ∀ E, μ.pr E ≤ ν.pr E + ε) : Close ε μ ν := fun E =>
  abs_le.2 ⟨by linarith [h fun a => ¬E a, μ.pr_not E, ν.pr_not E], by linarith [h E]⟩
theorem close_one (μ ν : Law α) : Close 1 μ ν := close_of_pr_le fun E => by linarith [μ.pr_le_one E, ν.pr_nonneg E]
theorem Close.map (h : Close ε μ ν) (f : α → β) : Close ε (μ.map f) (ν.map f) := fun E => h fun a => E (f a)
theorem Close.bind_ex (ρ : Law Ξ) {f g : Ξ → Law α} {e : Ξ → ℝ} (h : ∀ ξ, Close (e ξ) (f ξ) (g ξ)) :
    Close (ρ.ex e) (ρ.bind f) (ρ.bind g) := fun E => ρ.abs_ex_sub_le fun ξ => h ξ E
theorem Close.bind_support (ρ : Law Ξ) {f g : Ξ → Law α} (h : ∀ ξ ∈ ρ.support, Close ε (f ξ) (g ξ)) :
    Close ε (ρ.bind f) (ρ.bind g) := close_of_pr_le fun E =>
  (ρ.ex_mono_support fun ξ hξ => (h ξ hξ).pr_le E).trans_eq (by rw [Law.ex_add, Law.ex_const, Law.pr_bind])
theorem Close.bind (ρ : Law Ξ) {f g : Ξ → Law α} (h : ∀ ξ, Close ε (f ξ) (g ξ)) : Close ε (ρ.bind f) (ρ.bind g) :=
  .bind_support ρ fun ξ _ => h ξ
theorem Close.bind_of_bad (ρ : Law Ξ) {f g : Ξ → Law α} {bad : Ξ → Prop} (nonneg : 0 ≤ ε)
    (h : ∀ ξ, ¬bad ξ → Close ε (f ξ) (g ξ)) : Close (ε + ρ.pr bad) (ρ.bind f) (ρ.bind g) := fun E =>
  (ρ.abs_ex_sub_le fun ξ => le_refl |(f ξ).pr E - (g ξ).pr E|).trans
    (ρ.ex_le_add_pr nonneg (fun _ => close_one _ _ E) fun ξ hξ => h ξ hξ E)
theorem Close.of_bad (ρ : Law Ξ) {f g : Ξ → Law α} {bad : Ξ → Prop} (h : ∀ ξ, ¬bad ξ → f ξ = g ξ) :
    Close (ρ.pr bad) (ρ.bind f) (ρ.bind g) :=
  zero_add (ρ.pr bad) ▸ Close.bind_of_bad ρ le_rfl fun ξ hξ => .of_eq (h ξ hξ) le_rfl
theorem close_map_map (ρ : Law Ξ) (X Y : Ξ → α) : Close (ρ.pr fun ξ => X ξ ≠ Y ξ) (ρ.map X) (ρ.map Y) :=
  .of_bad ρ fun _ h => congrArg _ (not_not.1 h)
theorem Law.ex_sub_ex_le_pr_sub_pr (μ ν : Law α) {φ : α → ℝ} (h0 : ∀ a, 0 ≤ φ a) (h1 : ∀ a, φ a ≤ 1) :
    μ.ex φ - ν.ex φ ≤ (μ.pr fun a => ν.mass a < μ.mass a) - ν.pr fun a => ν.mass a < μ.mass a := by
  classical
  simp only [Law.pr_eq, μ.ex_eq_sum_of_subset (Finset.subset_union_left (s₂ := ν.support)),
    ν.ex_eq_sum_of_subset (Finset.subset_union_right (s₁ := μ.support)), ← Finset.sum_sub_distrib, ← sub_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (h1 a) (sub_nonneg.2 h.le)
  · exact mul_le_mul_of_nonpos_left (h0 a) (sub_nonpos.2 (not_lt.1 h))
theorem Close.abs_ex_sub_le (h : Close ε μ ν) {φ : α → ℝ} (h0 : ∀ a, 0 ≤ φ a) (h1 : ∀ a, φ a ≤ 1) :
    |μ.ex φ - ν.ex φ| ≤ ε :=
  abs_sub_le_iff.2 ⟨(μ.ex_sub_ex_le_pr_sub_pr ν h0 h1).trans (abs_le.1 (h _)).2,
    (ν.ex_sub_ex_le_pr_sub_pr μ h0 h1).trans (abs_le.1 (h.symm _)).2⟩
theorem Close.abs_ex_sub_le_mul (h : Close ε μ ν) {φ : α → ℝ} {l u : ℝ} (hl : ∀ a, l ≤ φ a) (hu : ∀ a, φ a ≤ u) :
    |μ.ex φ - ν.ex φ| ≤ (u - l) * ε := by
  rcases (μ.nonempty.elim fun a => (hl a).trans (hu a) : l ≤ u).eq_or_lt with rfl | lt
  · obtain rfl : φ = fun _ => l := funext fun a => le_antisymm (hu a) (hl a)
    simp
  have pos := sub_pos.2 lt
  have := h.abs_ex_sub_le (φ := fun a => (φ a - l) / (u - l)) (fun a => div_nonneg (sub_nonneg.2 (hl a)) pos.le)
    fun a => (div_le_one pos).2 (sub_le_sub_right (hu a) l)
  simp only [Law.ex_div_const, Law.ex_sub, Law.ex_const] at this
  rwa [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos pos, div_le_iff₀' pos] at this
theorem Close.bind_left (h : Close ε μ ν) (f : α → Law β) : Close ε (μ.bind f) (ν.bind f) :=
  fun E => h.abs_ex_sub_le (fun a => (f a).pr_nonneg E) fun a => (f a).pr_le_one E
theorem Close.bind_bind (h : Close ε μ ν) {f g : α → Law β} (h' : ∀ a, Close δ (f a) (g a)) :
    Close (ε + δ) (μ.bind f) (ν.bind g) := (h.bind_left f).trans (.bind ν h')
theorem Close.prod (h : Close ε μ ν) {μ' ν' : Law β} (h' : Close δ μ' ν') : Close (ε + δ) (μ.prod μ') (ν.prod ν') :=
  h.bind_bind fun _ => h'.map _
theorem Close.hybrid (H : ℕ → Law α) {e : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, Close (e i) (H i) (H (i + 1))) :
    Close (∑ i ∈ Finset.range n, e i) (H 0) (H n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact Finset.sum_range_succ e n ▸ (ih fun i hi => h i (by omega)).trans (h n (by omega))
theorem Close.pi [Fintype ι] {A : ι → Type*} {μ ν : ∀ i, Law (A i)} {e : ι → ℝ} (h : ∀ i, Close (e i) (μ i) (ν i)) :
    Close (∑ i, e i) (Law.pi μ) (Law.pi ν) := by
  classical
  suffices ∀ S : Finset ι, Close (∑ i ∈ S, e i) (Law.pi (S.piecewise μ ν)) (Law.pi ν) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using Close.refl _
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.piecewise_insert, Law.pi_update]
    refine .trans ?_ ih
    have step := Close.bind (Law.pi (S.piecewise μ ν)) fun x => (h i).map (Function.update x i)
    rwa [← Finset.piecewise_eq_of_notMem S μ ν hi, Law.pi_resample_one] at step
theorem Close.iid (h : Close ε μ ν) (ι : Type*) [Fintype ι] : Close (Fintype.card ι * ε) (μ.iid ι) (ν.iid ι) := by
  simpa using Close.pi fun _ : ι => h
theorem close_cond (μ : Law α) (E : α → Prop) : Close (μ.pr fun a => ¬E a) μ (μ.cond E) := close_of_pr_le fun F => by
  have := μ.pr_le_add (E := F) (F := fun a => E a ∧ F a) (G := fun a => ¬E a) fun a => by tauto
  rw [← Law.pr_mul_pr_cond] at this
  linarith [mul_le_of_le_one_left ((μ.cond E).pr_nonneg F) (μ.pr_le_one E)]
theorem close_statDist (μ ν : Law α) : Close (statDist μ ν) μ ν :=
  le_ciSup (f := fun E => |μ.pr E - ν.pr E|) ⟨1, by rintro _ ⟨E, rfl⟩; exact close_one μ ν E⟩
theorem Close.statDist_le (h : Close ε μ ν) : statDist μ ν ≤ ε := ciSup_le h
theorem statDist_le_iff : statDist μ ν ≤ ε ↔ Close ε μ ν := ⟨(close_statDist μ ν).mono, Close.statDist_le⟩
theorem statDist_nonneg (μ ν : Law α) : 0 ≤ statDist μ ν := (close_statDist μ ν).nonneg
theorem statDist_le_one (μ ν : Law α) : statDist μ ν ≤ 1 := (close_one μ ν).statDist_le
@[simp] theorem statDist_self (μ : Law α) : statDist μ μ = 0 := le_antisymm (Close.refl μ).statDist_le (statDist_nonneg _ _)
theorem statDist_comm (μ ν : Law α) : statDist μ ν = statDist ν μ :=
  le_antisymm (close_statDist ν μ).symm.statDist_le (close_statDist μ ν).symm.statDist_le
theorem statDist_triangle (μ ν ρ : Law α) : statDist μ ρ ≤ statDist μ ν + statDist ν ρ :=
  ((close_statDist μ ν).trans (close_statDist ν ρ)).statDist_le
theorem close_zero_iff : Close 0 μ ν ↔ μ = ν :=
  ⟨fun h => Law.ext_pr fun _ => sub_eq_zero.1 (abs_nonpos_iff.1 (h _)), fun h => .of_eq h le_rfl⟩
theorem statDist_eq_zero_iff : statDist μ ν = 0 ↔ μ = ν :=
  ⟨fun h => close_zero_iff.1 (statDist_le_iff.1 h.le), fun h => h ▸ statDist_self μ⟩
theorem statDist_map_le (μ ν : Law α) (f : α → β) : statDist (μ.map f) (ν.map f) ≤ statDist μ ν :=
  ((close_statDist μ ν).map f).statDist_le
theorem statDist_bind_le (μ ν : Law α) (f : α → Law β) : statDist (μ.bind f) (ν.bind f) ≤ statDist μ ν :=
  ((close_statDist μ ν).bind_left f).statDist_le
theorem statDist_bind_le_ex (ρ : Law Ξ) (f g : Ξ → Law α) :
    statDist (ρ.bind f) (ρ.bind g) ≤ ρ.ex fun ξ => statDist (f ξ) (g ξ) :=
  (Close.bind_ex ρ fun _ => close_statDist _ _).statDist_le
theorem statDist_eq_pr_sub_pr (μ ν : Law α) :
    statDist μ ν = (μ.pr fun a => ν.mass a < μ.mass a) - ν.pr fun a => ν.mass a < μ.mass a :=
  le_antisymm (close_of_pr_le fun _ => sub_le_iff_le_add'.1 (μ.ex_sub_ex_le_pr_sub_pr ν
    (fun _ => by split_ifs <;> norm_num) fun _ => by split_ifs <;> norm_num)).statDist_le
    (abs_le.1 (close_statDist μ ν _)).2
theorem statDist_eq_half_sum_of_subset {s : Finset α} (hμ : μ.support ⊆ s) (hν : ν.support ⊆ s) :
    statDist μ ν = (∑ a ∈ s, |μ.mass a - ν.mass a|) / 2 := by
  classical
  have one (a : α) : |μ.mass a - ν.mass a| = 2 * (μ.mass a * (if ν.mass a < μ.mass a then 1 else 0) -
      ν.mass a * (if ν.mass a < μ.mass a then 1 else 0)) - (μ.mass a - ν.mass a) := by
    split_ifs with h
    · rw [abs_of_pos (sub_pos.2 h)]; ring
    · rw [abs_of_nonpos (sub_nonpos.2 (not_lt.1 h))]; ring
  rw [statDist_eq_pr_sub_pr, Law.pr_eq, Law.pr_eq, μ.ex_eq_sum_of_subset hμ, ν.ex_eq_sum_of_subset hν]
  simp only [one, Finset.sum_sub_distrib, ← Finset.mul_sum, μ.sum_mass_of_subset hμ, ν.sum_mass_of_subset hν]
  ring
theorem statDist_eq_half_sum [Fintype α] (μ ν : Law α) : statDist μ ν = (∑ a, |μ.mass a - ν.mass a|) / 2 :=
  statDist_eq_half_sum_of_subset (Finset.subset_univ _) (Finset.subset_univ _)
theorem close_of_sum_abs [Fintype α] (h : ∑ a, |μ.pr (· = a) - ν.pr (· = a)| ≤ 2 * ε) : Close ε μ ν :=
  statDist_le_iff.1 ((statDist_eq_half_sum μ ν).trans_le ((div_le_iff₀' two_pos).2 h))
end

-- Shared/Probability/Basic.lean
section

end

-- MonotoneMatching/Lifting/Averaging.lean
section
namespace MonotoneMatching
open Finset Function
section OneNode
variable {Ω I X : Type}
structure Hides (ω : Law Ω) (τ : Ω → I → Law X) (ν : Law X) (K δ : ℝ) : Prop where
  bounded : ∀ (f : X → ℝ) i, (ω.ex fun r => (τ r i).ex f ^ 2) ≤ K * ν.ex fun x => f x ^ 2
  close : ∀ (f : X → ℝ) i i', (ω.ex fun r => ((τ r i).ex f - (τ r i').ex f) ^ 2) ≤ K * δ * ν.ex fun x => f x ^ 2
variable [Fintype I] [Nonempty I]
def part (τ : I → Law X) (f : X → ℝ) : Option I → ℝ
  | none => univ.inf' univ_nonempty fun i => (τ i).ex f
  | some i => (τ i).ex f - univ.inf' univ_nonempty fun i => (τ i).ex f
theorem part_add_part (τ : I → Law X) (f : X → ℝ) (i : I) : part τ f none + part τ f (some i) = (τ i).ex f := add_sub_cancel ..
theorem part_nonneg (τ : I → Law X) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : ∀ o, 0 ≤ part τ f o
  | none => le_inf' univ_nonempty _ fun i _ => (τ i).ex_nonneg f hf
  | some i => sub_nonneg.2 (inf'_le (fun i => (τ i).ex f) (mem_univ i))
theorem Hides.part_sq_le {ω : Law Ω} {τ : Ω → I → Law X} {ν : Law X} {K δ : ℝ} (h : Hides ω τ ν K δ) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (o : Option I) :
    (ω.ex fun r => part (τ r) f o ^ 2) ≤ K * (if o.isSome then Fintype.card I * δ else 1) * ν.ex fun x => f x ^ 2 := by
  cases o with
  | none =>
    obtain ⟨i⟩ := ‹Nonempty I›
    refine le_trans (ω.ex_mono fun r => ?_) ((h.bounded f i).trans_eq (by simp))
    exact pow_le_pow_left₀ (part_nonneg _ hf none) (inf'_le (fun i => (τ r i).ex f) (mem_univ i)) 2
  | some i =>
    calc (ω.ex fun r => part (τ r) f (some i) ^ 2)
        ≤ ω.ex fun r => ∑ i', ((τ r i).ex f - (τ r i').ex f) ^ 2 := ω.ex_mono fun r => by
          obtain ⟨i', mem, least⟩ := exists_mem_eq_inf' univ_nonempty fun i => (τ r i).ex f
          rw [part, least]
          exact single_le_sum (f := fun i' => ((τ r i).ex f - (τ r i').ex f) ^ 2) (fun _ _ => sq_nonneg _) mem
      _ ≤ ∑ _i' : I, K * δ * ν.ex fun x => f x ^ 2 := (ω.ex_sum _ _).trans_le (sum_le_sum fun i' _ => h.close f i i')
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, Option.isSome_some, ite_true]; ring
end OneNode
variable {V : Type} [DecidableEq V] {I I' X Ω : V → Type}
def fixOn (T : Finset V) (s : ∀ u, I u) (u : V) : Option (I u) := if u ∈ T then some (s u) else none
def IsConicalJunta [Fintype V] (k : ℕ) (g : (∀ u, I u) → ℝ) : Prop :=
  ∃ c : (∀ u, Option (I u)) → ℝ, (∀ σ, 0 ≤ c σ) ∧ ∀ s, g s = ∑ T : Finset V with #T ≤ k, c (fixOn T s)
def NearConicalJunta [Fintype V] {R : Type} (ρ : Law R) (F : R → (∀ u, I u) → ℝ) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ error : R → ℝ, ρ.ex error ≤ ε ∧ ∀ r, ∃ g, IsConicalJunta k g ∧ ∀ s, g s ≤ F r s ∧ F r s ≤ g s + error r
theorem NearConicalJunta.rename [Fintype V] {R : Type} {ρ : Law R} {F : R → (∀ u, I u) → ℝ} {k : ℕ} {ε : ℝ}
    (h : NearConicalJunta ρ F k ε) (φ : R → ∀ u, I' u → I u) : NearConicalJunta ρ (fun r s => F r fun u => φ r u (s u)) k ε := by
  obtain ⟨error, small, near⟩ := h
  refine ⟨error, small, fun r => ?_⟩
  obtain ⟨g, ⟨c, nonneg, eq⟩, between⟩ := near r
  refine ⟨fun s => g fun u => φ r u (s u), ⟨fun σ => c fun u => (σ u).map (φ r u), fun _ => nonneg _, fun s => ?_⟩,
    fun _ => between _⟩
  refine (eq _).trans (sum_congr rfl fun T _ => congrArg c (funext fun u => ?_))
  by_cases hu : u ∈ T <;> simp [fixOn, hu]
variable [∀ u, Fintype (I u)] [∀ u, Nonempty (I u)] {f : (∀ u, X u) → ℝ}
def weight (τ : ∀ u, I u → Law (X u)) (σ : ∀ u, Option (I u)) (f : (∀ u, X u) → ℝ) : List V → (∀ u, X u) → ℝ
  | [], x => f x
  | u :: l, x => part (τ u) (fun y => weight τ σ f l (update x u y)) (σ u)
theorem weight_nonneg (τ : ∀ u, I u → Law (X u)) (σ : ∀ u, Option (I u)) (hf : ∀ x, 0 ≤ f x) : ∀ l x, 0 ≤ weight τ σ f l x
  | [], x => hf x
  | _ :: l, _ => part_nonneg _ (fun _ => weight_nonneg τ σ hf l _) _
theorem weight_congr {τ τ' : ∀ u, I u → Law (X u)} {σ σ' : ∀ u, Option (I u)} {l : List V}
    (h : ∀ u ∈ l, τ u = τ' u ∧ σ u = σ' u) : weight τ σ f l = weight τ' σ' f l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    funext x
    simp only [weight, ih fun w hw => h w (.tail _ hw), h u (.head _)]
variable [Fintype V]
theorem sum_weight (τ : ∀ u, I u → Law (X u)) (s : ∀ u, I u) {l : List V} (hl : l.Nodup) (x : ∀ u, X u) :
    ∑ T ∈ l.toFinset.powerset, weight τ (fixOn T s) f l x =
      (Law.pi fun u => τ u (s u)).ex fun y => f fun u => if u ∈ l then y u else x u := by
  induction l generalizing x with
  | nil => simp [weight]
  | cons u l ih =>
    obtain ⟨new, hl⟩ := List.nodup_cons.1 hl
    have pair (T) (hT : T ∈ l.toFinset.powerset) :
        weight τ (fixOn T s) f (u :: l) x + weight τ (fixOn (insert u T) s) f (u :: l) x =
          (τ u (s u)).ex fun a => weight τ (fixOn T s) f l (update x u a) := by
      have free : fixOn T s u = none := if_neg fun hu => new (List.mem_toFinset.1 (mem_powerset.1 hT hu))
      have fixed : fixOn (insert u T) s u = some (s u) := if_pos (mem_insert_self u T)
      have same : weight τ (fixOn (insert u T) s) f l = weight τ (fixOn T s) f l :=
        weight_congr fun w hw => by simp [fixOn, ne_of_mem_of_not_mem hw new]
      rw [weight, weight, free, fixed, same, part_add_part]
    rw [List.toFinset_cons, sum_powerset_insert (mt List.mem_toFinset.1 new), ← sum_add_distrib, sum_congr rfl pair,
      ← Law.ex_sum, Law.ex_congr _ fun a => ih hl _, Law.ex_comm]
    refine .trans ?_ (Law.ex_pi_update _ u _).symm
    refine Law.ex_congr _ fun y => Law.ex_congr _ fun a => congrArg f (funext fun w => ?_)
    obtain rfl | ne := eq_or_ne w u
    · simp [new]
    · simp [ne]
variable {ρ : ∀ u, Law (Ω u)} {τ : (∀ u, Ω u) → ∀ u, I u → Law (X u)} {ν : ∀ u, Law (X u)} {K ε : ℝ} {δ : V → ℝ}
theorem weight_sq_le (hides : ∀ ω u, Hides (ρ u) (fun r => τ (update ω u r) u) (ν u) K (δ u)) (hK : 0 ≤ K) (hδ : ∀ u, 0 ≤ δ u)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (σ : ∀ u, Option (I u)) {l : List V}
    (order : l.Pairwise fun u w => ∀ ω r, τ (update ω u r) w = τ ω w) :
    ((Law.pi ρ).ex fun ω => (Law.pi ν).ex fun x => weight (τ ω) σ f l x ^ 2) ≤
      (l.map fun u => K * if (σ u).isSome then Fintype.card (I u) * δ u else 1).prod := by
  induction order with
  | nil => exact Law.ex_le_const _ fun _ => Law.ex_le_const _ fun x => pow_le_one₀ (hf x).1 (hf x).2
  | @cons u l independent _ ih =>
    rw [List.map_cons, List.prod_cons]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (mul_nonneg hK ?_))
    · have same (ω r) : weight (τ (update ω u r)) σ f l = weight (τ ω) σ f l :=
        weight_congr fun w hw => ⟨independent w hw ω r, rfl⟩
      rw [Law.ex_pi_update ρ u, ← Law.ex_const_mul]
      refine Law.ex_mono _ fun ω => ?_
      rw [Law.ex_comm, Law.ex_pi_update ν u fun x => weight (τ ω) σ f l x ^ 2, ← Law.ex_const_mul]
      refine Law.ex_mono _ fun x => ?_
      simp only [weight, same]
      exact (hides ω u).part_sq_le (fun _ => weight_nonneg _ _ (fun x => (hf x).1) _ _) (σ u)
    · split_ifs
      exacts [mul_nonneg (Nat.cast_nonneg _) (hδ u), zero_le_one]
theorem weight_le (hides : ∀ ω u, Hides (ρ u) (fun r => τ (update ω u r) u) (ν u) K (δ u)) (hK : 1 ≤ K) (hε : 0 ≤ ε)
    (hδ : ∀ u, 0 ≤ δ u ∧ Fintype.card (I u) ^ 3 * δ u ≤ ε ^ 2) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (σ : ∀ u, Option (I u))
    {l : List V} (nodup : l.Nodup) (order : l.Pairwise fun u w => ∀ ω r, τ (update ω u r) w = τ ω w) :
    ((Law.pi ρ).ex fun ω => (Law.pi ν).ex (weight (τ ω) σ f l)) ≤
      ∏ u ∈ l.toFinset, K * if (σ u).isSome then ε / Fintype.card (I u) else 1 := by
  have K₀ : 0 ≤ K := zero_le_one.trans hK
  have factor (u) : 0 ≤ if (σ u).isSome then ε / Fintype.card (I u) else 1 := by
    split_ifs
    exacts [div_nonneg hε (Nat.cast_nonneg _), zero_le_one]
  have excess (u) : 0 ≤ if (σ u).isSome then Fintype.card (I u) * δ u else 1 := by
    split_ifs
    exacts [mul_nonneg (Nat.cast_nonneg _) (hδ u).1, zero_le_one]
  have moment := weight_sq_le hides K₀ (fun u => (hδ u).1) hf σ order
  refine (abs_le_of_sq_le_sq' ?_ (prod_nonneg fun u _ => mul_nonneg K₀ (factor u))).2
  refine ((Law.ex_sq_le _ _).trans ((Law.ex_mono _ fun ω => Law.ex_sq_le _ _).trans moment)).trans ?_
  rw [← List.prod_toFinset _ nodup, ← prod_pow]
  refine prod_le_prod (fun u _ => mul_nonneg K₀ (excess u)) fun u _ => ?_
  rw [mul_pow]
  refine mul_le_mul (le_self_pow₀ hK two_ne_zero) ?_ (excess u) (sq_nonneg K)
  split_ifs
  · rw [div_pow, le_div_iff₀ (pow_pos (Nat.cast_pos.2 Fintype.card_pos) 2)]
    linarith [(hδ u).2]
  · simp
def withDomain (I : V → Type) [∀ u, Fintype (I u)] (T : Finset V) : Finset (∀ u, Option (I u)) :=
  Fintype.piFinset fun u => if u ∈ T then univ.map .some else {none}
theorem sum_withDomain (T : Finset V) :
    (∑ σ ∈ withDomain I T, ∏ u, K * if (σ u).isSome then ε / Fintype.card (I u) else 1) = K ^ Fintype.card V * ε ^ #T := by
  rw [withDomain, ← prod_univ_sum _ fun u (o : Option (I u)) => K * if o.isSome then ε / Fintype.card (I u) else 1,
    prod_congr rfl (g := fun u => K * if u ∈ T then ε else 1), prod_mul_distrib, prod_ite_mem]
  · simp
  · intro u _
    have : (Fintype.card (I u) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    by_cases hu : u ∈ T <;> simp [hu]
    field_simp
theorem exists_list_sorted_by (rank : V → ℕ) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = univ ∧ l.Pairwise fun u w => rank u ≤ rank w := by
  let le (u w) := decide (rank u ≤ rank w)
  refine ⟨univ.toList.mergeSort le, (List.mergeSort_perm _ _).nodup_iff.2 (nodup_toList _), by ext; simp, ?_⟩
  simpa [le] using List.pairwise_mergeSort (le := le) (by simp [le]; omega) (by simp [le]; omega) (univ : Finset V).toList
theorem averaging (rank : V → ℕ) (order : ∀ u w, u ≠ w → rank u ≤ rank w → ∀ ω r, τ (update ω u r) w = τ ω w)
    (hides : ∀ ω u, Hides (ρ u) (fun r => τ (update ω u r) u) (ν u) K (δ u)) (hK : 1 ≤ K) (hε : 0 ≤ ε ∧ ε ≤ 1)
    (hδ : ∀ u, 0 ≤ δ u ∧ Fintype.card (I u) ^ 3 * δ u ≤ ε ^ 2) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (k : ℕ) :
    NearConicalJunta (.pi ρ) (fun ω s => (Law.pi fun u => τ ω u (s u)).ex f) k ((2 * K) ^ Fintype.card V * ε ^ (k + 1)) := by
  have K₀ : 0 ≤ K ^ Fintype.card V := pow_nonneg (zero_le_one.trans hK) _
  obtain ⟨l, nodup, all, sorted⟩ := exists_list_sorted_by rank
  have independent := (List.Pairwise.and nodup sorted).imp fun h => order _ _ h.1 h.2
  let c (ω σ) := (Law.pi ν).ex (weight (τ ω) σ f l)
  have nonneg (ω σ) : 0 ≤ c ω σ := Law.ex_nonneg _ _ (weight_nonneg _ _ (fun x => (hf x).1) l)
  have total (ω s) : (Law.pi fun u => τ ω u (s u)).ex f = ∑ T, c ω (fixOn T s) := by
    have mem (u) : u ∈ l := List.mem_toFinset.1 (all ▸ mem_univ u)
    rw [← Law.ex_sum, ← powerset_univ, ← all, Law.ex_congr _ (sum_weight (τ ω) s nodup)]
    simp [mem]
  have one_domain (T : Finset V) : ((Law.pi ρ).ex fun ω => ∑ σ ∈ withDomain I T, c ω σ) ≤ K ^ Fintype.card V * ε ^ #T := by
    rw [Law.ex_sum, ← sum_withDomain (I := I), ← all]
    exact sum_le_sum fun σ _ => weight_le hides hK hε.1 hδ hf σ nodup independent
  refine ⟨fun ω => ∑ T : Finset V with ¬#T ≤ k, ∑ σ ∈ withDomain I T, c ω σ, ?_,
    fun ω => ⟨_, ⟨c ω, nonneg ω, fun _ => rfl⟩, fun s => ?_⟩⟩
  · calc _ ≤ ∑ _T : Finset V with ¬#_T ≤ k, K ^ Fintype.card V * ε ^ (k + 1) := by
          rw [Law.ex_sum]
          refine sum_le_sum fun T hT => (one_domain T).trans (mul_le_mul_of_nonneg_left ?_ K₀)
          exact pow_le_pow_of_le_one hε.1 hε.2 (not_le.1 (mem_filter.1 hT).2)
      _ ≤ ∑ _T : Finset V, K ^ Fintype.card V * ε ^ (k + 1) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_nonneg K₀ (pow_nonneg hε.1 _)
      _ = _ := by simp [mul_pow, mul_assoc]
  · dsimp only
    rw [total, ← sum_filter_add_sum_filter_not univ fun T : Finset V => #T ≤ k]
    refine ⟨le_add_of_nonneg_right (sum_nonneg fun _ _ => nonneg _ _), add_le_add le_rfl (sum_le_sum fun T _ => ?_)⟩
    refine single_le_sum (fun σ _ => nonneg ω σ) (Fintype.mem_piFinset.2 fun u => ?_)
    by_cases hu : u ∈ T <;> simp [fixOn, hu]
end MonotoneMatching
end

-- Shared/Probability/Coupling.lean
section
variable {α β γ : Type*} {μ ν : Law α} {ε : ℝ}
theorem Law.ex_le_ex_of_mass_mul_le {φ ψ : α → ℝ} (h : ∀ a, μ.mass a * φ a ≤ ν.mass a * ψ a) : μ.ex φ ≤ ν.ex ψ := by
  classical
  rw [μ.ex_eq_sum_of_subset (Finset.subset_union_left (s₂ := ν.support)),
    ν.ex_eq_sum_of_subset (Finset.subset_union_right (s₁ := μ.support))]
  exact Finset.sum_le_sum fun a _ => h a
theorem Law.ex_le_mul_ex_of_mass_le {c : ℝ} (h : ∀ a, μ.mass a ≤ c * ν.mass a) {φ : α → ℝ} (h0 : ∀ a, 0 ≤ φ a) :
    μ.ex φ ≤ c * ν.ex φ :=
  ν.ex_const_mul c φ ▸ ex_le_ex_of_mass_mul_le fun a => by linarith [mul_le_mul_of_nonneg_right (h a) (h0 a)]
theorem Law.pr_le_mul_pr_of_mass_le {c : ℝ} (h : ∀ a, μ.mass a ≤ c * ν.mass a) (E : α → Prop) : μ.pr E ≤ c * ν.pr E :=
  ex_le_mul_ex_of_mass_le h fun _ => by split_ifs <;> norm_num
theorem close_of_mass_ratio_ex {real ideal : Law α} {bad : α → Prop} {e : α → ℝ} (nonneg : ∀ a, 0 ≤ e a)
    (good : ∀ a ∈ ideal.support, ¬bad a → (1 - e a) * ideal.mass a ≤ real.mass a) :
    Close (ideal.ex e + ideal.pr bad) real ideal := by
  refine Close.symm (close_of_pr_le fun E => ?_)
  rw [← sub_le_iff_le_add]
  simp only [Law.pr, ← Law.ex_add, ← Law.ex_sub]
  refine Law.ex_le_ex_of_mass_mul_le fun a => ?_
  have := real.mass_nonneg a
  by_cases ha : a ∈ ideal.support
  · have := mul_nonneg (ideal.mass_nonneg a) (nonneg a)
    have := ideal.mass_nonneg a
    by_cases hb : bad a
    · rw [if_pos hb]; split_ifs <;> linarith
    · rw [if_neg hb]; split_ifs <;> linarith [good a ha hb]
  · rw [Law.mass_eq_zero ha, zero_mul]; split_ifs <;> linarith
theorem close_of_mass_ratio {real ideal : Law α} {bad : α → Prop} (nonneg : 0 ≤ ε)
    (good : ∀ a ∈ ideal.support, ¬bad a → (1 - ε) * ideal.mass a ≤ real.mass a) :
    Close (ε + ideal.pr bad) real ideal := by
  simpa only [Law.ex_const] using close_of_mass_ratio_ex (e := fun _ => ε) (fun _ => nonneg) good
theorem close_of_mass_le (nonneg : 0 ≤ ε) (h : ∀ a ∈ ν.support, (1 - ε) * ν.mass a ≤ μ.mass a) : Close ε μ ν := by
  simpa using close_of_mass_ratio (bad := fun _ => False) nonneg fun a ha _ => h a ha
theorem Law.exists_eq_mixture {c : ℝ} (nonneg : 0 ≤ c) (h : ∀ a, c * ν.mass a ≤ μ.mass a) :
    ∃ ρ : Law α, μ = (coin c).bind fun b => if b then ν else ρ := by
  classical
  have hμ := Finset.subset_union_left (s₁ := μ.support) (s₂ := ν.support)
  have hν := Finset.subset_union_right (s₁ := μ.support) (s₂ := ν.support)
  have le : c ≤ 1 := by
    simpa using ex_le_ex_of_mass_mul_le (μ := ν) (ν := μ) (φ := fun _ => c) (ψ := fun _ => 1) fun a => by linarith [h a]
  rcases le.eq_or_lt with rfl | lt
  · exact ⟨ν, by simpa using close_zero_iff.1 (close_of_mass_le le_rfl fun a _ => by simpa using h a)⟩
  have pos := sub_pos.2 lt
  refine ⟨ofFinset (μ.support ∪ ν.support) (fun a => (μ.mass a - c * ν.mass a) / (1 - c))
    (fun a _ => div_nonneg (sub_nonneg.2 (h a)) pos.le) ?_, ext' fun φ => ?_⟩
  · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, μ.sum_mass_of_subset hμ, ν.sum_mass_of_subset hν,
      mul_one, div_self pos.ne']
  · rw [ex_bind, ex_coin nonneg le, if_pos rfl, if_neg Bool.false_ne_true, ex_ofFinset, μ.ex_eq_sum_of_subset hμ,
      ν.ex_eq_sum_of_subset hν, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc (1 - c), mul_div_cancel₀ _ pos.ne']
    ring
theorem sum_min_mass {s : Finset α} (hμ : μ.support ⊆ s) (hν : ν.support ⊆ s) :
    ∑ a ∈ s, min (μ.mass a) (ν.mass a) = 1 - statDist μ ν := by
  have one (x y : ℝ) : |x - y| = x + y - 2 * min x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  simp only [statDist_eq_half_sum_of_subset hμ hν, one, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, μ.sum_mass_of_subset hμ, ν.sum_mass_of_subset hν]
  ring
theorem Law.IsCoupling.close {π : Law (α × α)} (h : π.IsCoupling μ ν) : Close (π.pr fun w => w.1 ≠ w.2) μ ν := by
  obtain ⟨rfl, rfl⟩ := h
  exact close_map_map π _ _
theorem exists_optimal_coupling (μ ν : Law α) :
    ∃ π : Law (α × α), π.IsCoupling μ ν ∧ (π.pr fun w => w.1 ≠ w.2) = statDist μ ν := by
  classical
  suffices ∃ π : Law (α × α), π.IsCoupling μ ν ∧ (π.pr fun w => w.1 ≠ w.2) ≤ statDist μ ν from
    this.imp fun π h => ⟨h.1, le_antisymm h.2 h.1.close.statDist_le⟩
  rcases (statDist_le_one μ ν).eq_or_lt with far | lt
  · exact ⟨μ.prod ν, ⟨μ.prod_map_fst ν, μ.prod_map_snd ν⟩, far ▸ Law.pr_le_one _ _⟩
  have pos := sub_pos.2 lt
  have min_nonneg (a : α) := le_min (μ.mass_nonneg a) (ν.mass_nonneg a)
  let common : Law α := .ofFinset (μ.support ∪ ν.support) (fun a => min (μ.mass a) (ν.mass a) / (1 - statDist μ ν))
    (fun a _ => div_nonneg (min_nonneg a) pos.le)
    (by rw [← Finset.sum_div, sum_min_mass Finset.subset_union_left Finset.subset_union_right, div_self pos.ne'])
  have le (a : α) : (1 - statDist μ ν) * common.mass a ≤ min (μ.mass a) (ν.mass a) := by
    rw [Law.mass_ofFinset]
    split_ifs
    · exact (mul_div_cancel₀ _ pos.ne').le
    · exact (mul_zero _).trans_le (min_nonneg a)
  obtain ⟨μ', hμ⟩ := Law.exists_eq_mixture pos.le fun a => (le a).trans (min_le_left _ _)
  obtain ⟨ν', hν⟩ := Law.exists_eq_mixture pos.le fun a => (le a).trans (min_le_right _ _)
  refine ⟨(coin (1 - statDist μ ν)).bind fun b => if b then common.map fun a => (a, a) else μ'.prod ν', ⟨?_, ?_⟩, ?_⟩
  · exact ((Law.bind_map ..).trans (Law.bind_congr _ fun b => by cases b <;> simp)).trans hμ.symm
  · exact ((Law.bind_map ..).trans (Law.bind_congr _ fun b => by cases b <;> simp)).trans hν.symm
  · rw [Law.pr_bind, ex_coin pos.le (sub_le_self _ (statDist_nonneg μ ν))]
    simpa using mul_le_of_le_one_right (statDist_nonneg μ ν) ((μ'.prod ν').pr_le_one fun w => w.1 ≠ w.2)
theorem Law.exists_coupling_of_map_eq {ρ : Law β} {X : α → γ} {Y : β → γ} (h : μ.map X = ρ.map Y) :
    ∃ π : Law (α × β), π.IsCoupling μ ρ ∧ ∀ w ∈ π.support, X w.1 = Y w.2 := by
  refine ⟨μ.bind fun a => (ρ.cond (Y · = X a)).map (a, ·), ⟨by simp, ?_⟩, fun w hw => ?_⟩
  · exact (congrArg (fun σ : Law γ => σ.bind fun c => ρ.cond (Y · = c)) h).trans (ρ.map_bind_cond Y)
  · obtain ⟨a, ha, hw⟩ := mem_support_bind.1 hw
    obtain ⟨b, hb, rfl⟩ := mem_support_map.1 hw
    have pos : 0 < (ρ.map Y).mass (X a) := h ▸ pr_fiber_pos X ha
    exact ((mem_support_cond (μ := ρ) pos).1 hb).2.symm
theorem statDist_map_of_injective (μ ν : Law α) {f : α → β} (h : Function.Injective f) :
    statDist (μ.map f) (ν.map f) = statDist μ ν := by
  simp only [statDist_eq_pr_sub_pr, Law.pr_map, Law.mass_map_of_injective _ h]
theorem statDist_bind_pair (ρ : Law β) (f g : β → Law α) :
    statDist (ρ.bind fun b => (f b).map (b, ·)) (ρ.bind fun b => (g b).map (b, ·)) =
      ρ.ex fun b => statDist (f b) (g b) := by
  refine le_antisymm (Close.bind_ex ρ fun b => (close_statDist _ _).map _).statDist_le ?_
  refine le_of_eq_of_le ?_ (abs_le.1 (close_statDist _ _ fun w : β × α => (g w.1).mass w.2 < (f w.1).mass w.2)).2
  simp only [statDist_eq_pr_sub_pr, Law.ex_sub, Law.pr_bind, Law.pr_map]
theorem statDist_prod_right (ρ : Law β) (μ ν : Law α) : statDist (ρ.prod μ) (ρ.prod ν) = statDist μ ν :=
  (statDist_bind_pair ρ (fun _ => μ) fun _ => ν).trans (ρ.ex_const _)
theorem statDist_prod_left (μ ν : Law α) (ρ : Law β) : statDist (μ.prod ρ) (ν.prod ρ) = statDist μ ν := by
  rw [← ρ.prod_map_swap μ, ← ρ.prod_map_swap ν, statDist_map_of_injective _ _ Prod.swap_injective, statDist_prod_right]
theorem statDist_coin {p q : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    statDist (coin p) (coin q) = |p - q| := by
  simp [statDist_eq_half_sum, mass_coin p0 p1, mass_coin q0 q1, abs_sub_comm q p]
theorem statDist_eq_of_density {f : α → ℝ} (h : ∀ a, μ.mass a = ν.mass a * f a) :
    statDist μ ν = (ν.ex fun a => |f a - 1|) / 2 := by
  have sub : μ.support ⊆ ν.support := fun a ha => Law.mem_support.2 (left_ne_zero_of_mul (h a ▸ Law.mem_support.1 ha))
  simp only [statDist_eq_half_sum_of_subset sub subset_rfl, ν.ex_eq_sum_support, h, ← mul_sub_one, abs_mul,
    abs_of_nonneg (ν.mass_nonneg _)]
end

-- MonotoneMatching/Lifting/Density.lean
section
namespace MonotoneMatching
open Finset
variable {X : Type} {K : ℝ} {μ ν : Law X}
def DensityAtMost (K : ℝ) (μ ν : Law X) : Prop := ∀ x, μ.mass x ≤ K * ν.mass x
namespace DensityAtMost
theorem of_eq (h : μ = ν) : DensityAtMost 1 μ ν := fun x => by rw [h, one_mul]
theorem mono {K' : ℝ} (h : DensityAtMost K μ ν) (hK : K ≤ K') : DensityAtMost K' μ ν := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right hK (ν.mass_nonneg x))
theorem ex_le (h : DensityAtMost K μ ν) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : μ.ex f ≤ K * ν.ex f :=
  Law.ex_le_mul_ex_of_mass_le h hf
theorem pi {V : Type} [Fintype V] {X : V → Type} {K : V → ℝ} {μ ν : ∀ u, Law (X u)} (h : ∀ u, DensityAtMost (K u) (μ u) (ν u)) :
    DensityAtMost (∏ u, K u) (.pi μ) (.pi ν) := fun x => by
  rw [Law.mass_pi, Law.mass_pi, ← prod_mul_distrib]
  exact prod_le_prod (fun u _ => Law.mass_nonneg _ _) fun u _ => h u (x u)
theorem pi_map {V : Type} [Fintype V] {Ω X : V → Type} {ρ : ∀ u, Law (Ω u)} {y : ∀ u, Ω u → X u} {ν : ∀ u, Law (X u)}
    (h : ∀ u, DensityAtMost K ((ρ u).map (y u)) (ν u)) :
    DensityAtMost (K ^ Fintype.card V) ((Law.pi ρ).map fun ω u => y u (ω u)) (.pi ν) := by
  simpa only [prod_const, card_univ, Law.pi_map] using pi h
end DensityAtMost
end MonotoneMatching
end

-- MonotoneMatching/Lifting/Tables.lean
section
namespace MonotoneMatching
def tableWith {J Λ : Type} [Finite J] [DecidableEq J] [Finite Λ] [Nonempty Λ] (y : J × Λ) : Law (J → Λ) :=
  law fun decoys : J → Λ => Function.update decoys y.1 y.2
inductive Allowed (W : Type)
  | empty
  | only (w : W)
  | either (w : W)
  deriving Fintype
def Allowed.sample {W : Type} : Allowed W → Law (Option W)
  | .empty => .pure none
  | .only w => .pure (some w)
  | .either w => law fun b : Bool => if b then some w else none
def allowedLaw (W : Type) [Finite W] [Nonempty W] : Law (Allowed W) :=
  (unif W).bind fun w => law ![.empty, .only w, .either w, .either w]
def tableIn {L W : Type} [Finite L] (y : L → Allowed W) : Law (L → Option W) := .pi fun l => (y l).sample
end MonotoneMatching
end

-- MonotoneMatching/Lifting/LongTables.lean
section
namespace MonotoneMatching
open Finset Function
def explained {L Λ : Type} [Finite L] [DecidableEq L] (μ : L → Law Λ) (f : (L → Λ) → ℝ) (l : L) : ℝ :=
  (μ l).variance fun a => (Law.pi μ).ex fun x => f (update x l a)
theorem sum_explained_le {L Λ : Type} [Fintype L] [DecidableEq L] (μ : L → Law Λ) (f : (L → Λ) → ℝ) :
    ∑ l, explained μ f l ≤ (Law.pi μ).ex fun x => f x ^ 2 := by
  refine le_trans (le_of_eq (sum_congr rfl fun l _ => ?_)) ((EfronStein.sum_variance_condEx_le μ f).trans ?_)
  · have : EfronStein.condEx μ f {l} = fun x => (Law.pi μ).ex fun y => f (update y l (x l)) :=
      funext fun x => Law.ex_congr _ fun y => congrArg f (funext fun l' => by by_cases h : l' = l <;> simp [piecewise, h])
    rw [explained, this, ← Law.pi_map_apply μ l]
    rfl
  · rw [Law.variance_eq]
    exact sub_le_self _ (sq_nonneg _)
theorem Hides.of_center {Ω I X : Type} {ω : Law Ω} {τ : Ω → I → Law X} {ν : Law X} {K δ : ℝ}
    (density : ∀ i (f : X → ℝ), (∀ x, 0 ≤ f x) → (ω.ex fun r => (τ r i).ex f) ≤ K * ν.ex f)
    (center : ∀ f : X → ℝ, ∃ m : Ω → ℝ, ∀ i, (ω.ex fun r => ((τ r i).ex f - m r) ^ 2) ≤ K * (δ / 4) * ν.ex fun x => f x ^ 2) :
    Hides ω τ ν K δ where
  bounded f i := (ω.ex_mono fun _ => Law.ex_sq_le _ f).trans (density i _ fun _ => sq_nonneg _)
  close f i i' := by
    obtain ⟨m, near⟩ := center f
    refine (ω.ex_mono (ψ := fun r => 2 * ((τ r i).ex f - m r) ^ 2 + 2 * ((τ r i').ex f - m r) ^ 2) fun r => ?_).trans ?_
    · linarith [sq_nonneg ((τ r i).ex f + (τ r i').ex f - 2 * m r)]
    · rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul]
      linarith [near i, near i']
section Decoys
variable {J Λ : Type} [Fintype J] [DecidableEq J] [Fintype Λ] [Nonempty Λ]
theorem ex_tableWith (j : J) (f : (J → Λ) → ℝ) : ((unif Λ).ex fun a => (tableWith (j, a)).ex f) = (unif (J → Λ)).ex f := by
  simp only [tableWith, ex_law, unif_fun J Λ]
  rw [Law.ex_comm]
  exact (Law.ex_pi_update (fun _ => unif Λ) j f).symm
theorem hides_tableWith [Nonempty J] {Ω I : Type} {ω : Law Ω} {y : Ω → I → J × Λ} {K : ℝ} (hK : 0 ≤ K)
    (density : ∀ i, DensityAtMost K (ω.map (y · i)) (unif (J × Λ))) :
    Hides ω (fun r i => tableWith (y r i)) (unif (J → Λ)) K (4 / Fintype.card J) := by
  refine .of_center (fun i f hf => ?_) fun f => ⟨fun _ => (unif (J → Λ)).ex f, fun i => ?_⟩
  · refine ((density i).ex_le fun y => (tableWith y).ex_nonneg f hf).trans_eq ?_
    simp only [ex_unif_pair, ex_tableWith, Law.ex_const]
  · have entry (j : J) :
        ((unif Λ).ex fun a => ((tableWith (j, a)).ex f - (unif (J → Λ)).ex f) ^ 2) = explained (fun _ => unif Λ) f j := by
      rw [← ex_tableWith j f]
      simp only [tableWith, ex_law, unif_fun J Λ]
      rfl
    calc _ ≤ K * (unif (J × Λ)).ex fun y => ((tableWith y).ex f - (unif (J → Λ)).ex f) ^ 2 :=
          (density i).ex_le fun _ => sq_nonneg _
      _ = K * ((∑ j, explained (fun _ => unif Λ) f j) / Fintype.card J) := by simp only [ex_unif_pair, entry, ex_unif J]
      _ ≤ K * (((unif (J → Λ)).ex fun x => f x ^ 2) / Fintype.card J) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (unif_fun J Λ ▸ sum_explained_le _ f) (Nat.cast_nonneg _)) hK
      _ = _ := by ring
end Decoys
structure Layout (J L W : Type) where
  external : J ↪ L
  allowed : L → Allowed W
section AllowedValues
variable {J L W : Type} [DecidableEq L]
open Classical in
def Layout.showing (κ : Layout J L W) (j : J) (a : Allowed W) : L → Allowed W :=
  update (fun l => if l ∈ Set.range κ.external then .empty else κ.allowed l) (κ.external j) a
variable [Fintype L]
theorem ex_tableIn_update (y : L → Allowed W) (l : L) (a : Allowed W) (f : (L → Option W) → ℝ) :
    (tableIn (update y l a)).ex f = a.sample.ex fun b => (tableIn y).ex fun x => f (update x l b) := by
  have : (fun l' => (update y l a l').sample) = update (fun l' => (y l').sample) l a.sample :=
    funext fun l' => by by_cases h : l' = l <;> simp [h]
  rw [tableIn, this, Law.pi_update, Law.ex_comm]
  rfl
theorem sq_sub_eq_explained (y : L → Allowed W) (l : L) (w : W) (f : (L → Option W) → ℝ) :
    ((tableIn (update y l (.only w))).ex f - (tableIn (update y l .empty)).ex f) ^ 2 =
      4 * explained (fun l' => (update y l (.either w) l').sample) f l := by
  have others (b) :
      ((tableIn (update y l (.either w))).ex fun x => f (update x l b)) = (tableIn y).ex fun x => f (update x l b) := by
    simp only [ex_tableIn_update, update_idem, Law.ex_const]
  rw [explained, ← tableIn, funext others, update_self, ex_tableIn_update, ex_tableIn_update]
  simp only [Allowed.sample, Law.variance, Law.ex_pure, ex_law, ex_unif_bool, Bool.false_eq_true, ite_true, ite_false]
  ring
variable [Fintype J] [Fintype W] [Nonempty W]
theorem one_le_mass_allowedLaw (a : Allowed W) : 1 ≤ 4 * Fintype.card W * (allowedLaw W).mass a := by
  obtain ⟨p, hp⟩ : ∃ p : W × Fin 4, ![.empty, .only p.1, .either p.1, .either p.1] p.2 = a := by
    cases a with
    | empty => exact ⟨(Classical.arbitrary W, 0), rfl⟩
    | only w => exact ⟨(w, 1), rfl⟩
    | either w => exact ⟨(w, 2), rfl⟩
  have := (unif (W × Fin 4)).mass_le_pr (E := fun p => ![.empty, .only p.1, .either p.1, .either p.1] p.2 = a) hp
  rw [mass_unif, pr_unif_prod, div_le_iff₀' (Nat.cast_pos.2 Fintype.card_pos)] at this
  exact this.trans_eq (congrArg₂ _ (by simp [mul_comm]) rfl)
theorem density_showing (ι : J ↪ L) (j : J) (a : Allowed W) :
    DensityAtMost ((4 * Fintype.card W) ^ Fintype.card J) (((allowedLaw W).iid L).map fun y => Layout.showing ⟨ι, y⟩ j a)
      ((allowedLaw W).iid L) := by
  classical
  have fixed (b : Allowed W) : DensityAtMost (4 * Fintype.card W) (.pure b) (allowedLaw W) := fun c =>
    (Law.mass_le_one _ _).trans (one_le_mass_allowedLaw c)
  have entry (l : L) : DensityAtMost (if l ∈ univ.map ι then 4 * Fintype.card W else 1)
      ((allowedLaw W).map fun b => Layout.showing ⟨ι, fun _ => b⟩ j a l) (allowedLaw W) := by
    by_cases external : ∃ j', ι j' = l
    · by_cases active : l = ι j <;> simpa [Layout.showing, active, external] using fixed _
    · simpa [Layout.showing, external, Ne.symm (not_exists.1 external j)] using DensityAtMost.of_eq rfl
  have := DensityAtMost.pi entry
  rw [prod_ite_mem, univ_inter, prod_const, card_map, card_univ, Law.pi_map] at this
  exact this
def layoutLaw (J L W : Type) [Fintype L] [Nonempty (J ↪ L)] [Fintype W] [Nonempty W] : Law (Layout J L W) :=
  (unif (J ↪ L)).bind fun ι => ((allowedLaw W).iid L).map fun y => ⟨ι, y⟩
variable [Nonempty (J ↪ L)]
theorem density_layoutLaw (j : J) (a : Allowed W) :
    DensityAtMost ((4 * Fintype.card W) ^ Fintype.card J) ((layoutLaw J L W).map (·.showing j a)) ((allowedLaw W).iid L) :=
  fun y => (unif (J ↪ L)).ex_le_const fun ι => density_showing ι j a y
set_option maxHeartbeats 800000 in
theorem hides_tableIn {I : Type} (j : J) (w : I → W) {K : ℝ} (hK : (4 * Fintype.card W) ^ Fintype.card J ≤ K) :
    Hides (layoutLaw J L W) (fun κ i => tableIn (κ.showing j (.only (w i)))) (((allowedLaw W).iid L).bind tableIn) K
      (16 / Fintype.card L) := by
  have K₀ : 0 ≤ K := (pow_nonneg (mul_nonneg zero_le_four (Nat.cast_nonneg _)) _).trans hK
  have : Nonempty L := ⟨Classical.arbitrary (J ↪ L) j⟩
  have active : (law fun ι : J ↪ L => ι j) = unif L := law_eq_unif_of_symm fun l l' =>
    ⟨Involutive.toPerm (·.trans (Equiv.swap l l').toEmbedding) fun ι => by ext; simp,
      fun ι => show Equiv.swap l l' (ι j) = l ↔ _ by simp [Equiv.swap_apply_eq_iff]⟩
  refine .of_center (fun i f hf => ((density_layoutLaw j _).mono hK).ex_le fun y => (tableIn y).ex_nonneg f hf) fun f =>
    ⟨fun κ => (tableIn (κ.showing j .empty)).ex f, fun i => ?_⟩
  let D (l : L) (y : L → Allowed W) := 4 * explained (fun l' => (y l').sample) f l
  calc _ = (unif (J ↪ L)).ex fun ι => ((allowedLaw W).iid L).ex fun y => D (ι j) (Layout.showing ⟨ι, y⟩ j (.either (w i))) :=
        Law.ex_congr (layoutLaw J L W) fun κ => sq_sub_eq_explained _ _ _ _
    _ ≤ (unif (J ↪ L)).ex fun ι => K * ((allowedLaw W).iid L).ex (D (ι j)) := Law.ex_mono _ fun ι =>
        ((density_showing ι j _).mono hK).ex_le (f := D (ι j)) fun _ => mul_nonneg zero_le_four (Law.variance_nonneg _ _)
    _ = K * ((((allowedLaw W).iid L).ex fun y => ∑ l, D l y) / Fintype.card L) := by
        rw [Law.ex_const_mul, ex_unif_comp active fun l => ((allowedLaw W).iid L).ex (D l), ex_unif, Law.ex_sum]
    _ ≤ K * ((((allowedLaw W).iid L).ex fun y => 4 * (tableIn y).ex fun x => f x ^ 2) / Fintype.card L) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Law.ex_mono _ fun y => ?_) (Nat.cast_nonneg _)) K₀
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_explained_le _ f) zero_le_four
    _ = _ := by rw [Law.ex_const_mul, Law.ex_bind]; ring
end AllowedValues
end MonotoneMatching
end

-- MonotoneMatching/Graph/Inputs.lean
section
namespace MonotoneMatching
open Finset Equiv
structure Design (A P : Type) where
  π : A → Perm P
  h₀ : P
  (JH JP L : ℕ)
  JH_pos : 0 < JH
  JH_le : JH ≤ JP
  JP_le : JP ≤ L
def isPlus {P : Type} (right : Bool) : P ⊕ P → Bool
  | .inl _ => right
  | .inr _ => !right
def Allowed.perm {Q : Type} [DecidableEq Q] : Allowed (Q × Q) → Perm Q
  | .empty => 1
  | .only w | .either w => swap w.1 w.2
namespace Design
variable {A P : Type} (G : Design A P)
abbrev J : P ⊕ P → ℕ
  | .inl _ => G.JP
  | .inr _ => G.JH
abbrev J' : P ⊕ P → ℕ
  | .inl _ => G.JH
  | .inr _ => G.JP
theorem J_le (u) : G.J u ≤ G.JP := by cases u; exacts [le_rfl, G.JH_le]
theorem J'_le (u) : G.J' u ≤ G.JP := by cases u; exacts [G.JH_le, le_rfl]
instance (u) : Nonempty (Fin (G.J u)) := ⟨0, by cases u; exacts [G.JH_pos.trans_le G.JH_le, G.JH_pos]⟩
instance (u) : Nonempty (Fin (G.J' u)) := ⟨0, by cases u; exacts [G.JH_pos, G.JH_pos.trans_le G.JH_le]⟩
abbrev Q (u : P ⊕ P) := A × Fin (G.J' u)
abbrev Vertex := Σ u, Fin G.L × G.Q u
def graph : BipartiteGraph G.Vertex := {e | e.1.1 = e.2.1 ∨ ∃ i, nb G.π e.1.1 i = e.2.1}
abbrev Kappa := ∀ u, Layout (Fin (G.J u)) (Fin G.L) (G.Q u × G.Q u)
abbrev PosTables := ∀ u, Fin (G.J u) → Perm (G.Q u)
abbrev Rho := ∀ u, Fin (G.J u) × Perm (G.Q u)
abbrev NegTables := ∀ u, Fin G.L → Option (G.Q u × G.Q u)
def firstBlocks (u : P ⊕ P) : Fin (G.J u) ↪ Fin G.L := Fin.castLEEmb ((G.J_le u).trans G.JP_le)
instance (u) : Nonempty (Fin (G.J u) ↪ Fin G.L) := ⟨G.firstBlocks u⟩
def activeAt (ρ : G.Rho) : ∀ u, A → Fin (G.J' u)
  | .inl p, i => (ρ (.inr (G.π i p))).1
  | .inr h, i => (ρ (.inl ((G.π i).symm h))).1
theorem activeAt_pigeon (ρ : G.Rho) (p i) : G.activeAt ρ (.inl p) i = (ρ (.inr (G.π i p))).1 := rfl
theorem activeAt_hole (ρ : G.Rho) (p i) : G.activeAt ρ (.inr (G.π i p)) i = (ρ (.inl p)).1 :=
  congrArg (β := Fin G.JP) (fun p => (ρ (.inl p)).1) ((G.π i).symm_apply_apply p)
def toActive (ρ : G.Rho) (u : P ⊕ P) (i : A) : G.Q u := (i, G.activeAt ρ u i)
abbrev Port := Σ u, Fin (G.J u) × G.Q u
def mate : G.Port → G.Port
  | ⟨.inl p, j, i, j'⟩ => ⟨.inr (G.π i p), j', i, j⟩
  | ⟨.inr h, j', i, j⟩ => ⟨.inl ((G.π i).symm h), j, i, j'⟩
theorem mate_involutive : G.mate.Involutive := by
  rintro ⟨p | h, j, i, j'⟩ <;> exact Sigma.ext (by simp [mate]) HEq.rfl
variable [DecidableEq P]
def external (κ : G.Kappa) (u : P ⊕ P) : Fin (G.J u) ↪ Fin G.L := if u = .inr G.h₀ then G.firstBlocks u else (κ u).external
def place (κ : G.Kappa) : G.Port ↪ G.Vertex := .sigmaMap (.refl _) fun u => (G.external κ u).prodMap (.refl _)
def wiring (κ : G.Kappa) : Perm G.Vertex := (G.mate_involutive.toPerm _).viaEmbedding (G.place κ)
variable [DecidableEq A]
def route (κ : G.Kappa) (ξ : G.PosTables) (u : P ⊕ P) : Fin G.L → Perm (G.Q u) :=
  Function.extend (G.external κ u) (ξ u) fun l => ((κ u).allowed l).perm
def endpoint (κ : G.Kappa) (ξ : G.PosTables) (right : Bool) : Perm G.Vertex :=
  sigmaCongrRight fun u => prodShear (.refl _) fun l => bif isPlus right u then (G.route κ ξ u l).symm else .refl _
def positive (κ : G.Kappa) (ξ : G.PosTables) : BipartiteGraph G.Vertex :=
  {e | ((G.endpoint κ ξ false).symm.trans ((G.wiring κ).trans (G.endpoint κ ξ true))) e.1 = e.2}
theorem positive_isPerfectMatching (κ : G.Kappa) (ξ : G.PosTables) : IsPerfectMatching (G.positive κ ξ) :=
  isPerfectMatching_perm _
theorem positive_cases {κ : G.Kappa} {ξ : G.PosTables} {motive : G.Vertex × G.Vertex → Prop}
    (internal_pigeon : ∀ p l q, l ∉ Set.range (G.external κ (.inl p)) →
      motive (⟨.inl p, l, q⟩, ⟨.inl p, l, (G.route κ ξ (.inl p) l).symm q⟩))
    (internal_hole : ∀ h l q, l ∉ Set.range (G.external κ (.inr h)) →
      motive (⟨.inr h, l, (G.route κ ξ (.inr h) l).symm q⟩, ⟨.inr h, l, q⟩))
    (minus : ∀ p i j j', motive
      (⟨.inl p, G.external κ (.inl p) j, i, j'⟩, ⟨.inr (G.π i p), G.external κ (.inr (G.π i p)) j', i, j⟩))
    (plus : ∀ p i j j', motive
      (⟨.inr (G.π i p), G.external κ (.inr (G.π i p)) j', (ξ (.inr (G.π i p)) j').symm (i, j)⟩,
        ⟨.inl p, G.external κ (.inl p) j, (ξ (.inl p) j).symm (i, j')⟩))
    {e} (he : e ∈ G.positive κ ξ) : motive e := by
  obtain ⟨v, rfl⟩ : ∃ v, e = (G.endpoint κ ξ false v, G.endpoint κ ξ true (G.wiring κ v)) :=
    ⟨(G.endpoint κ ξ false).symm e.1, Prod.ext (apply_symm_apply _ _).symm (Eq.symm he)⟩
  have entry (u j) : G.route κ ξ u (G.external κ u j) = ξ u j := (G.external κ u).injective.extend_apply _ _ j
  by_cases external : v ∈ Set.range (G.place κ)
  · obtain ⟨t, rfl⟩ := external
    rw [show G.wiring κ (G.place κ t) = G.place κ (G.mate t) from Perm.viaEmbedding_apply ..]
    obtain ⟨p | h, j, i, j'⟩ := t
    · exact minus p i j j'
    · obtain ⟨p, rfl⟩ := (G.π i).surjective h
      have := plus p i j' j
      rw [← entry, ← entry] at this
      rwa [show G.mate ⟨.inr (G.π i p), j, i, j'⟩ = _ from G.mate_involutive ⟨.inl p, j', i, j⟩]
  · rw [show G.wiring κ v = v from Perm.viaEmbedding_apply_of_notMem _ _ _ external]
    obtain ⟨u, l, q⟩ := v
    have internal : l ∉ Set.range (G.external κ u) := fun ⟨j, hj⟩ => external ⟨⟨u, j, q⟩, hj ▸ rfl⟩
    cases u
    exacts [internal_pigeon _ l q internal, internal_hole _ l q internal]
theorem positive_subset (κ : G.Kappa) (ξ : G.PosTables) : G.positive κ ξ ⊆ G.graph := fun _ he =>
  G.positive_cases (motive := (· ∈ G.graph)) (fun _ _ _ _ => .inl rfl) (fun _ _ _ _ => .inl rfl)
    (fun _ i _ _ => .inr ⟨i, rfl⟩) (fun _ i _ _ => .inr ⟨i, by simp [nb]⟩) he
variable [Zero A]
def marked (ρ : G.Rho) (x : G.NegTables) (plus : Bool) (u : P ⊕ P) (l : Fin G.L) : Option (G.Q u) :=
  if u = .inr G.h₀ then if plus = false ∧ l = G.firstBlocks u (ρ u).1 then some (G.toActive ρ u 0) else none
  else (x u l).map fun w => bif plus then w.1 else w.2
def InU (ρ : G.Rho) (x : G.NegTables) (right : Bool) (v : G.Vertex) : Prop :=
  G.marked ρ x (isPlus right v.1) v.1 v.2.1 = some v.2.2
def negative (ρ : G.Rho) (x : G.NegTables) : BipartiteGraph G.Vertex :=
  {e ∈ G.graph | G.InU ρ x false e.1 ↔ G.InU ρ x true e.2}
theorem negative_hasSurplus [Fintype A] [Fintype P] (ρ : G.Rho) (x : G.NegTables) : HasSurplus (G.negative ρ x) := by
  let U (right : Bool) : Finset G.Vertex := {v | G.marked ρ x (isPlus right v.1) v.1 v.2.1 = some v.2.2}
  have count (right) : #(U right) = ∑ u, ∑ l, if (G.marked ρ x (isPlus right u) u l).isSome then 1 else 0 := by
    rw [card_filter, Fintype.sum_sigma]
    refine sum_congr rfl fun u _ => (Fintype.sum_prod_type _).trans (sum_congr rfl fun l _ => ?_)
    have one (o : Option (G.Q u)) : (∑ q, if o = some q then 1 else 0) = if o.isSome then 1 else 0 := by cases o <;> simp
    exact .trans (sum_congr rfl fun q _ => by congr) (one (G.marked ρ x (isPlus right u) u l))
  refine ⟨U false, U true, fun e he => by simpa only [U, mem_filter, mem_univ, true_and, InU] using he.2, ?_⟩
  rw [count, count, sum_congr rfl (g := fun u =>
    (∑ l, if (G.marked ρ x (isPlus false u) u l).isSome then 1 else 0) + if u = .inr G.h₀ then 1 else 0), sum_add_distrib,
    sum_ite_eq', if_pos (mem_univ _)]
  intro u _
  obtain rfl | ordinary := eq_or_ne u (.inr G.h₀)
  · simp [marked, isPlus]
  · simp [marked, ordinary]
end Design
end MonotoneMatching
end

-- MonotoneMatching/Graph/Encoding.lean
section
namespace MonotoneMatching
open Finset Equiv
variable {A P : Type} [AddCommGroup A]
def shift {J : Type} (active : A → J) (a : A) : Perm (A × J) :=
  (Equiv.addLeft a).viaEmbedding ⟨fun i => (i, active i), fun _ _ h => congrArg Prod.fst h⟩
theorem shift_apply {J : Type} (active : A → J) (a i : A) : shift active a (i, active i) = (a + i, active (a + i)) :=
  (Equiv.addLeft a).viaEmbedding_apply ⟨fun i => (i, active i), fun _ _ h => congrArg Prod.fst h⟩ i
theorem Allowed.perm_apply {Q : Type} [DecidableEq Q] {y : Allowed (Q × Q)} {w : Q × Q} (h : some w ∈ y.sample.support) :
    y.perm w.1 = w.2 := by
  cases y <;> simp_all [Allowed.sample, Allowed.perm]
namespace Design
variable (G : Design A P)
def trueEntry (ρ : G.Rho) (u : P ⊕ P) (a : A) : Fin (G.J u) × Perm (G.Q u) := ((ρ u).1, shift (G.activeAt ρ u) a * (ρ u).2)
def truePair (ρ : G.Rho) (u : P ⊕ P) (b : A) : G.Q u × G.Q u := ((ρ u).2.symm (G.toActive ρ u b), G.toActive ρ u 0)
def encodeNeg [Finite P] (ρ : G.Rho) (κ : G.Kappa) (b : P ⊕ P → A) : Law G.NegTables :=
  .pi fun u => tableIn ((κ u).showing (ρ u).1 (.only (G.truePair ρ u (b u))))
def encodePos [Finite P] [Finite A] (ρ : G.Rho) (a : P ⊕ P → A) : Law G.PosTables :=
  .pi fun u => tableWith (G.trueEntry ρ u (a u))
variable [Finite P] [DecidableEq P] {G} {κ : G.Kappa} {ρ : G.Rho} {a b : P ⊕ P → A} {ξ : G.PosTables} {x : G.NegTables}
theorem entry_external (hx : x ∈ (G.encodeNeg ρ κ b).support) {u} (ordinary : u ≠ .inr G.h₀) (j) :
    x u (G.external κ u j) = if j = (ρ u).1 then some (G.truePair ρ u (b u)) else none := by
  have allowed := Law.mem_support_pi.1 (Law.mem_support_pi.1 hx u) ((κ u).external j)
  rw [external, if_neg ordinary]
  by_cases active : j = (ρ u).1 <;> simpa [Layout.showing, Allowed.sample, active] using allowed
theorem marked_minus (hx : x ∈ (G.encodeNeg ρ κ b).support) (u j q) :
    G.marked ρ x false u (G.external κ u j) = some q ↔ j = (ρ u).1 ∧ G.toActive ρ u 0 = q := by
  by_cases closed : u = .inr G.h₀
  · simp [marked, external, closed]
  · by_cases active : j = (ρ u).1 <;> simp [marked, closed, entry_external hx closed, active, truePair]
theorem marked_plus [Finite A] (hξ : ξ ∈ (G.encodePos ρ a).support) (hx : x ∈ (G.encodeNeg ρ κ b).support) (u j q) :
    G.marked ρ x true u (G.external κ u j) = some ((ξ u j).symm q) ↔
      u ≠ .inr G.h₀ ∧ j = (ρ u).1 ∧ G.toActive ρ u ((a + b) u) = q := by
  have entry : ξ u (ρ u).1 = shift (G.activeAt ρ u) (a u) * (ρ u).2 := by
    obtain ⟨decoys, eq⟩ := mem_support_law.1 (Law.mem_support_pi.1 hξ u)
    exact eq ▸ Function.update_self ..
  by_cases closed : u = .inr G.h₀
  · simp [marked, closed]
  · by_cases active : j = (ρ u).1
    · simp [marked, closed, entry_external hx closed, active, truePair, eq_symm_apply, entry, toActive, shift_apply]
    · simp [marked, closed, entry_external hx closed, active]
variable [DecidableEq A]
theorem marked_internal (hx : x ∈ (G.encodeNeg ρ κ b).support) {u l} (internal : l ∉ Set.range (G.external κ u)) (q) :
    G.marked ρ x true u l = some ((G.route κ ξ u l).symm q) ↔ G.marked ρ x false u l = some q := by
  rw [route, Function.extend_apply' _ _ _ internal]
  have inactive : l ≠ G.external κ u (ρ u).1 := fun h => internal ⟨_, h.symm⟩
  by_cases closed : u = .inr G.h₀
  · rw [external, if_pos closed] at inactive
    simp [marked, closed, inactive]
  · rw [external, if_neg closed] at internal inactive
    have allowed := Law.mem_support_pi.1 (Law.mem_support_pi.1 hx u) l
    rw [Layout.showing, Function.update_of_ne inactive, if_neg internal] at allowed
    cases h : x u l with
    | none => simp [marked, closed, h]
    | some w => simp [marked, closed, h, eq_symm_apply, Allowed.perm_apply (h ▸ allowed)]
theorem violates_of_leaves [Finite A] (hξ : ξ ∈ (G.encodePos ρ a).support) {e} (he : e ∈ G.positive κ ξ) :
    ∃ edge, ∀ b, ∀ x ∈ (G.encodeNeg ρ κ b).support,
      ¬(G.InU ρ x false e.1 ↔ G.InU ρ x true e.2) → Violates G.π G.h₀ (a + b) edge := by
  refine G.positive_cases (motive := fun e => ∃ edge, ∀ b, ∀ x ∈ (G.encodeNeg ρ κ b).support, ¬(G.InU ρ x false e.1 ↔ G.InU ρ x true e.2) → Violates G.π G.h₀ (a + b) edge) ?internal_pigeon ?internal_hole ?minus ?plus he
  case internal_pigeon =>
    exact fun p l q internal => ⟨(p, 0), fun b x hx leaves => (leaves (marked_internal hx internal q).symm).elim⟩
  case internal_hole =>
    exact fun h l q internal => ⟨(h, 0), fun b x hx leaves => (leaves (marked_internal hx internal q)).elim⟩
  case minus =>
    refine fun p i j j' => ⟨(p, i), fun b x hx leaves => (leaves ?_).elim⟩
    refine (marked_minus hx (.inl p) j _).trans (.trans ?_ (marked_minus hx (.inr _) j' _).symm)
    obtain rfl | other := eq_or_ne 0 i
    · simp only [toActive, activeAt_pigeon, activeAt_hole, Prod.mk.injEq, true_and]
      exact and_comm.trans (and_congr eq_comm eq_comm)
    · simp [toActive, other]
  case plus =>
    refine fun p i j j' => ⟨(p, i), fun b x hx leaves satisfied => leaves ?_⟩
    refine (marked_plus hξ hx (.inr _) j' _).trans (.trans ?_ (marked_plus hξ hx (.inl p) j _).symm)
    generalize a + b = z at satisfied
    simp only [toActive, Prod.mk.injEq, ne_eq, Sum.inr.injEq] at satisfied ⊢
    have := G.activeAt_pigeon ρ p i
    have := G.activeAt_hole ρ p i
    grind
end Design
end MonotoneMatching
end

-- MonotoneMatching/Lifting/Liar.lean
section
namespace MonotoneMatching
open Finset
variable {V A Constraint : Type}
def cube (T : Finset V) (z : V → A) : Set (V → A) := {z' | ∀ u ∈ T, z' u = z u}
theorem self_mem_cube (T : Finset V) (z : V → A) : z ∈ cube T z := fun _ _ => rfl
structure Liar (Violates : (V → A) → Constraint → Prop) (w : ℕ) where
  Allows : Finset V → (V → A) → Prop
  start : ∀ z, Allows ∅ z
  forget : ∀ {T z T' z'}, Allows T z → T' ⊆ T → z' ∈ cube T' z → Allows T' z'
  answer : ∀ {T z} T', Allows T z → T ⊆ T' → #T' ≤ w → ∃ z' ∈ cube T z, Allows T' z'
  not_caught : ∀ {T z} c, Allows T z → #T ≤ w → ∃ z' ∈ cube T z, ¬Violates z' c
end MonotoneMatching
end

-- MonotoneMatching/Lifting/Walk.lean
section
namespace MonotoneMatching
open Finset
variable {V A Constraint ι : Type} {k : ℕ}
def IsDNF (k : ℕ) (D : Set (V → A)) : Prop := ∀ a ∈ D, ∃ T : Finset V, #T ≤ k ∧ cube T a ⊆ D
variable [AddCommGroup A] {Violates : (V → A) → Constraint → Prop}
structure Labeling (Violates : (V → A) → Constraint → Prop) (k : ℕ) (C : MonotoneCircuit ι) where
  (pos neg : Fin C.size → Set (V → A))
  pos_dnf : ∀ g, IsDNF k (pos g)
  neg_dnf : ∀ g, IsDNF k (neg g)
  output : ∀ a, a ∈ pos C.output ∧ a ∈ neg C.output
  or : ∀ g s, C.gate g = .or s → (∀ a ∈ pos g, ∃ g' ∈ s, a ∈ pos g') ∧ ∀ g' ∈ s, neg g ⊆ neg g'
  and : ∀ g s, C.gate g = .and s → (∀ b ∈ neg g, ∃ g' ∈ s, b ∈ neg g') ∧ ∀ g' ∈ s, pos g ⊆ pos g'
  input : ∀ g i, C.gate g = .input i → ∀ a ∈ pos g, ∃ c, ∀ b ∈ neg g, Violates (a + b) c
namespace Liar
def Good (H : Liar Violates (4 * k)) (P N : Set (V → A)) : Prop :=
  ∃ T a b, #T ≤ 2 * k ∧ cube T a ⊆ P ∧ cube T b ⊆ N ∧ H.Allows T (a + b)
variable {H : Liar Violates (4 * k)} {P N : Set (V → A)}
theorem Good.symm : H.Good P N → H.Good N P
  | ⟨T, a, b, small, ha, hb, allowed⟩ => ⟨T, b, a, small, hb, ha, add_comm a b ▸ allowed⟩
theorem Good.step {G : Type} {s : Set G} {P' N' : G → Set (V → A)} (good : H.Good P N) (hP : ∀ g, IsDNF k (P' g))
    (hN : ∀ g, IsDNF k (N' g)) (gate : (∀ a ∈ P, ∃ g ∈ s, a ∈ P' g) ∧ ∀ g ∈ s, N ⊆ N' g) : ∃ g ∈ s, H.Good (P' g) (N' g) := by
  classical
  obtain ⟨T, a, b, small, ha, hb, allowed⟩ := good
  obtain ⟨g, child, mem⟩ := gate.1 a (ha (self_mem_cube T a))
  obtain ⟨S, narrow, hS⟩ := hP g a mem
  have card₁ := card_union_le T S
  obtain ⟨z₁, agrees₁, allowed₁⟩ := H.answer (T ∪ S) allowed subset_union_left (by omega)
  have absorbs : z₁ - a ∈ cube T b := fun u hu => by simp [agrees₁ u hu]
  obtain ⟨S', narrow', hS'⟩ := hN g _ (gate.2 g child (hb absorbs))
  have card₂ := card_union_le (T ∪ S) S'
  obtain ⟨z₂, agrees₂, allowed₂⟩ := H.answer (T ∪ S ∪ S') allowed₁ subset_union_left (by omega)
  refine ⟨g, child, S ∪ S', z₂ - (z₁ - a), z₁ - a, (card_union_le S S').trans (by omega), ?_, ?_, ?_⟩
  · exact fun x hx => hS fun u hu => by simp [hx u (mem_union_left _ hu), agrees₂ u (mem_union_right _ hu)]
  · exact fun x hx => hS' fun u hu => hx u (mem_union_right _ hu)
  · exact H.forget allowed₂ (union_subset_union subset_union_right subset_rfl) fun u _ => by simp
theorem no_labeling (H : Liar Violates (4 * k)) {C : MonotoneCircuit ι} (L : Labeling Violates k C) : False := by
  have start : H.Good (L.pos C.output) (L.neg C.output) :=
    ⟨∅, 0, 0, by simp, fun a _ => (L.output a).1, fun b _ => (L.output b).2, H.start _⟩
  suffices ∀ g, ¬H.Good (L.pos g) (L.neg g) from this _ start
  intro g
  induction g using C.gate_induction with
  | input g i h =>
    rintro ⟨T, a, b, small, ha, hb, allowed⟩
    obtain ⟨c, violated⟩ := L.input g i h a (ha (self_mem_cube T a))
    obtain ⟨z, agrees, satisfied⟩ := H.not_caught c allowed (by omega)
    exact satisfied (by simpa using violated (z - a) (hb fun u hu => by simp [agrees u hu]))
  | or g s h ih =>
    intro good
    obtain ⟨g', child, good'⟩ := good.step L.pos_dnf L.neg_dnf (L.or g s h)
    exact ih g' child good'
  | and g s h ih =>
    intro good
    obtain ⟨g', child, good'⟩ := good.symm.step L.neg_dnf L.pos_dnf (L.and g s h)
    exact ih g' child good'.symm
end Liar
end MonotoneMatching
end

-- MonotoneMatching/Removal/Property.lean
section
namespace MonotoneMatching
variable {X Y : Type}
def HasRemoval (μ : Law Y) (C : Y → Law X) (c₁ c₂ : ℝ) : Prop :=
  ∀ (A : Set X) (B : Set Y), ∃ (A₀ : Set X) (B₀ : Set Y),
    (∀ y ∈ μ.support, ∀ x ∈ (C y).support, x ∈ A → y ∈ B → x ∈ A₀ ∨ y ∈ B₀) ∧
    (μ.bind C).pr (· ∈ A₀) + μ.pr (· ∈ B₀) ≤ c₁ * (μ.ex fun y => (C y).pr fun x => x ∈ A ∧ y ∈ B) ^ c₂
end MonotoneMatching
end

-- MonotoneMatching/Lifting/Approximation.lean
section
namespace MonotoneMatching
open Finset
variable {V A R X Y : Type} [Fintype V] {k : ℕ}
def possible (encode : (V → A) → Law X) (S : Set X) : Set (V → A) := {a | ∃ x ∈ (encode a).support, x ∈ S}
def ApproximableWithin (ρ : Law R) (encode : R → (V → A) → Law X) (k : ℕ) (ν : Law X) (δ : ℝ) : Prop :=
  (∀ S : Set X, ∃ S₀ : Set X, ν.pr (· ∈ S₀) ≤ δ / 2 ^ Fintype.card V ∧
    (ρ.pr fun r => ¬∃ D, IsDNF k D ∧ possible (encode r) (S \ S₀) ⊆ D ∧ D ⊆ possible (encode r) S) ≤ 2 / 4 ^ Fintype.card V) ∧
  ∀ S₀ : Set X, ν.pr (· ∈ S₀) ≤ δ → (ρ.pr fun r => ∃ a, a ∉ possible (encode r) S₀ᶜ) ≤ 1 / 2 ^ Fintype.card V
def Approximable (ρ : Law R) (encode : R → (V → A) → Law X) (k : ℕ) : Prop := ∃ ν δ, ApproximableWithin ρ encode k ν δ
variable [DecidableEq V]
theorem IsConicalJunta.isDNF {g : (V → A) → ℝ} (h : IsConicalJunta k g) : IsDNF k {a | 0 < g a} := by
  obtain ⟨c, nonneg, eq⟩ := h
  intro a (ha : 0 < g a)
  obtain ⟨T, narrow, pos⟩ := exists_ne_zero_of_sum_ne_zero (eq a ▸ ha.ne')
  refine ⟨T, (mem_filter.1 narrow).2, fun a' agrees => ?_⟩
  have same : fixOn T a' = fixOn T a := funext fun u => by by_cases hu : u ∈ T <;> simp [fixOn, hu, agrees u]
  calc 0 < c (fixOn T a') := same ▸ (nonneg _).lt_of_ne' pos
    _ ≤ g a' := eq a' ▸ single_le_sum (f := fun T => c (fixOn T a')) (fun _ _ => nonneg _) narrow
variable [Fintype A] [Nonempty A] {ρ : Law R} {y : R → (V → A) → Y} {μ : Law Y} {C : Y → Law X}
theorem approximable_of_conditions {K θ c₁ c₂ : ℝ} (hK : 0 < K) (hθ : 0 < θ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (density : ∀ a, DensityAtMost (K ^ Fintype.card V) (ρ.map (y · a)) μ)
    (removal : HasRemoval μ C c₁ c₂) (threshold : c₁ * θ ^ c₂ ≤ 1 / (4 * Fintype.card A * K) ^ Fintype.card V)
    (junta : ∀ S : Set X, NearConicalJunta ρ (fun r a => (C (y r a)).pr (· ∈ S)) k (θ / 4 ^ Fintype.card V)) :
    ApproximableWithin ρ (fun r a => C (y r a)) k (μ.bind C) (1 / (2 * Fintype.card A * K) ^ Fintype.card V) := by
  have hd : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  have rare {E : Y → Prop} {b : ℝ} (hb : 0 < b) (hE : μ.pr E ≤ 1 / (b * Fintype.card A * K) ^ Fintype.card V) :
      (ρ.pr fun r => ∃ a, E (y r a)) ≤ 1 / b ^ Fintype.card V := by
    refine (ρ.pr_exists_le_card_mul_const fun a =>
      (Law.pr_le_mul_pr_of_mass_le (density a) E).trans (mul_le_mul_of_nonneg_left hE (pow_nonneg hK.le _))).trans_eq ?_
    rw [Fintype.card_fun, Nat.cast_pow, mul_pow, mul_pow]
    field_simp
  refine ⟨fun S => ?_, fun S₀ small => ?_⟩
  · 
    obtain ⟨S₀, B₀, cover, small⟩ := removal S {y | (C y).pr (· ∈ S) ≤ θ}
    replace small : (μ.bind C).pr (· ∈ S₀) + μ.pr (· ∈ B₀) ≤ 1 / (4 * Fintype.card A * K) ^ Fintype.card V := by
      refine small.trans (le_trans (mul_le_mul_of_nonneg_left ?_ hc₁) threshold)
      refine Real.rpow_le_rpow (μ.ex_nonneg _ fun _ => Law.pr_nonneg _ _) (μ.ex_le_const fun y => ?_) hc₂
      by_cases improbable : (C y).pr (· ∈ S) ≤ θ
      · exact (Law.pr_mono _ fun _ => And.left).trans improbable
      · exact (Law.pr_eq_zero _ fun _ h => improbable h.2).trans_le hθ.le
    refine ⟨S₀, ?_, ?_⟩
    · rw [div_div, ← mul_pow, show 2 * Fintype.card A * K * 2 = 4 * Fintype.card A * K by ring]
      linarith [μ.pr_nonneg (· ∈ B₀)]
    have avoid := rare (E := fun y => y ∈ μ.support → y ∈ B₀) four_pos <|
      (μ.pr_mono_support fun _ hy h => h hy).trans (by linarith [(μ.bind C).pr_nonneg (· ∈ S₀)])
    obtain ⟨error, mean, near⟩ := junta S
    have markov : (ρ.pr fun r => θ < error r) ≤ 1 / 4 ^ Fintype.card V := by
      refine (ρ.pr_gt_le (fun r => ?_) hθ).trans ((div_le_iff₀ hθ).2 (mean.trans_eq (by ring)))
      obtain ⟨g, -, between⟩ := near r
      linarith [(between (Classical.arbitrary _)).1, (between (Classical.arbitrary _)).2]
    refine (ρ.pr_le_add fun r fails => ?_).trans ((add_le_add avoid markov).trans_eq (by ring))
    by_contra! good
    obtain ⟨g, hg, between⟩ := near r
    refine fails ⟨_, hg.isDNF, ?_, fun a ha => Law.pr_pos_iff.1 (lt_of_lt_of_le ha (between a).1)⟩
    rintro a ⟨x, hx, mem, kept⟩
    have probable : θ < (C (y r a)).pr (· ∈ S) := not_le.1 fun h => (cover _ (good.1 a).1 x hx mem h).elim kept (good.1 a).2
    show 0 < g a
    linarith [(between a).2, good.2]
  · refine rare (E := fun y => ¬∃ x ∈ (C y).support, x ∈ S₀ᶜ) two_pos (le_trans ?_ small)
    exact μ.pr_le_ex (fun _ => Law.pr_nonneg _ _) fun y h => (Law.pr_eq_one_iff.2 (by simpa using h)).ge
def tolerance (d K N r : ℕ) : ℕ := (8 * d * K) ^ ((N + 1) * r)
theorem tolerance_pos {d K : ℕ} (hd : 0 < d) (hK : 0 < K) (N r : ℕ) : 0 < tolerance d K N r :=
  Nat.pow_pos (Nat.mul_pos (by omega) hK)
theorem long_enough {c n T J : ℕ} (hT : 0 < T) (long : c * n ^ 3 * T ^ 2 ≤ J) :
    0 ≤ (c / J : ℝ) ∧ (n : ℝ) ^ 3 * (c / J) ≤ (T : ℝ)⁻¹ ^ 2 := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have long' : (c * n ^ 3 * T ^ 2 : ℝ) ≤ J := by exact_mod_cast long
  refine ⟨by positivity, ?_⟩
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) (div_le_one_of_le₀ long' (Nat.cast_nonneg _))
theorem sqrt_two_pow_mem (v : ℕ) : 0 ≤ √2 ^ v ∧ √2 ^ v ≤ 2 ^ v :=
  ⟨by positivity, pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_iff.2 (by norm_num)) v⟩
theorem approximable_of_tolerance {K N r : ℕ} {c₁ : ℝ} (hK : 1 ≤ K) (hN : N ≠ 0) (hk : Fintype.card V ≤ r * (k + 1))
    (density : ∀ a, DensityAtMost (K ^ Fintype.card V) (ρ.map (y · a)) μ)
    (removal : HasRemoval μ C c₁ (1 / N)) (hc₁ : 0 ≤ c₁ ∧ c₁ ≤ 2 ^ Fintype.card V)
    (junta : ∀ f : X → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → NearConicalJunta ρ (fun r a => (C (y r a)).ex f) k
      ((2 * K) ^ Fintype.card V * (tolerance (Fintype.card A) K N r : ℝ)⁻¹ ^ (k + 1))) :
    Approximable ρ (fun r a => C (y r a)) k := by
  classical
  have hd : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.2 Fintype.card_pos
  have hK' : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 8 * Fintype.card A * K := ⟨_, rfl⟩
  have large : 8 * K ≤ b := by nlinarith
  have b₀ : 0 < b := by linarith
  refine ⟨_, _, approximable_of_conditions (K := K) (θ := (b⁻¹ ^ Fintype.card V) ^ N) (by linarith) (by positivity) hc₁.1
    (by positivity) density removal ?_ fun S => ?_⟩
  · rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hN]
    refine (mul_le_mul_of_nonneg_right hc₁.2 (by positivity)).trans_eq ?_
    rw [← mul_pow, ← one_div_pow, hb]
    congr 1
    ring
  · obtain ⟨error, mean, near⟩ := junta (fun x => if x ∈ S then 1 else 0) fun x => by split_ifs <;> norm_num
    refine ⟨error, mean.trans ?_, near⟩
    have small : (tolerance (Fintype.card A) K N r : ℝ)⁻¹ ^ (k + 1) ≤ (b⁻¹ ^ Fintype.card V) ^ (N + 1) := by
      rw [tolerance]
      push_cast
      rw [← hb, ← inv_pow, ← pow_mul, ← pow_mul, mul_assoc, mul_comm (Fintype.card V)]
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (Nat.mul_le_mul_left _ hk)
    calc _ ≤ (2 * K) ^ Fintype.card V * (b⁻¹ ^ Fintype.card V) ^ (N + 1) := mul_le_mul_of_nonneg_left small (by positivity)
      _ = (b⁻¹ ^ Fintype.card V) ^ N * (2 * K / b) ^ Fintype.card V := by rw [div_eq_mul_inv, mul_pow _ b⁻¹]; ring
      _ ≤ (b⁻¹ ^ Fintype.card V) ^ N * (1 / 4) ^ Fintype.card V :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ b₀).2 (by linarith)) _) (by positivity)
      _ = _ := by rw [one_div_pow, mul_one_div]
end MonotoneMatching
end

-- Shared/Probability/Entropy/Definitions.lean
section
variable {Ω α β γ : Type*}
def binaryEntropy (p : ℝ) : ℝ := -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)
namespace Law
def entropy (μ : Law α) : ℝ := μ.ex fun a => -Real.logb 2 (μ.mass a)
def condEntropy (μ : Law Ω) (X : Ω → α) (Y : Ω → β) : ℝ := (μ.map fun ω => (X ω, Y ω)).entropy - (μ.map Y).entropy
def mutualInfo (μ : Law Ω) (X : Ω → α) (Y : Ω → β) : ℝ := (μ.map X).entropy - μ.condEntropy X Y
def condMutualInfo (μ : Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  μ.condEntropy X Z - μ.condEntropy X fun ω => (Y ω, Z ω)
def HasMinEntropy (μ : Law α) (k : ℝ) : Prop := ∀ a, μ.mass a ≤ 2 ^ (-k)
def minEntropy (μ : Law α) : ℝ := -Real.logb 2 (⨆ a, μ.mass a)
def guessProb (μ : Law Ω) (X : Ω → α) (Y : Ω → β) : ℝ := ⨆ g : β → α, μ.pr fun ω => g (Y ω) = X ω
def condMinEntropy (μ : Law Ω) (X : Ω → α) (Y : Ω → β) : ℝ := -Real.logb 2 (μ.guessProb X Y)
end Law
def klDiv (μ ν : Law α) : ℝ := μ.ex fun a => Real.log (μ.mass a / ν.mass a)
def KLAtMost (μ ν : Law α) (c : ℝ) : Prop := μ.support ⊆ ν.support ∧ klDiv μ ν ≤ c
def binaryKL (p q : ℝ) : ℝ := p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))
def chiSq (μ ν : Law α) : ℝ := ν.ex fun a => (μ.mass a / ν.mass a - 1) ^ 2
def ChiSqAtMost (μ ν : Law α) (c : ℝ) : Prop := μ.support ⊆ ν.support ∧ chiSq μ ν ≤ c
def bhattacharyya (μ ν : Law α) : ℝ := ∑ a ∈ μ.support, √(μ.mass a * ν.mass a)
def hellingerSq (μ ν : Law α) : ℝ := 1 - bhattacharyya μ ν
end

-- Shared/Probability/Divergence/ChangeOfMeasure.lean
section
namespace Law
variable {α β γ ι : Type*} {μ ν : Law α}
theorem support_subset_support_unif [Finite α] [Nonempty α] (μ : Law α) : μ.support ⊆ (unif α).support :=
  fun a _ => mem_support_unif a
theorem support_subset_of_mass_le_mul {C : ℝ} (h : ∀ a, μ.mass a ≤ C * ν.mass a) : μ.support ⊆ ν.support :=
  fun a ha => mem_support.2 fun zero => not_le.2 (mass_pos ha) (by simpa [zero] using h a)
theorem support_map_mono (h : μ.support ⊆ ν.support) (f : α → β) : (μ.map f).support ⊆ (ν.map f).support :=
  fun _ hb => mem_support_map.2 ((mem_support_map.1 hb).imp fun _ ha => ⟨h ha.1, ha.2⟩)
theorem support_bind_mono (h : μ.support ⊆ ν.support) {f g : α → Law β}
    (h' : ∀ a ∈ μ.support, (f a).support ⊆ (g a).support) : (μ.bind f).support ⊆ (ν.bind g).support :=
  fun _ hb => mem_support_bind.2 ((mem_support_bind.1 hb).imp fun a ha => ⟨h ha.1, h' a ha.1 ha.2⟩)
theorem support_prod_mono (h : μ.support ⊆ ν.support) {μ' ν' : Law β} (h' : μ'.support ⊆ ν'.support) :
    (μ.prod μ').support ⊆ (ν.prod ν').support :=
  support_bind_mono h fun _ _ => support_map_mono h' _
theorem support_pi_mono [Finite ι] {A : ι → Type*} {μ ν : ∀ i, Law (A i)} (h : ∀ i, (μ i).support ⊆ (ν i).support) :
    (pi μ).support ⊆ (pi ν).support :=
  fun _ hx => mem_support_pi.2 fun i => h i (mem_support_pi.1 hx i)
theorem support_subset_support_bind (f : α → Law β) {a : α} (ha : a ∈ μ.support) :
    (f a).support ⊆ (μ.bind f).support :=
  fun _ hb => mem_support_bind.2 ⟨a, ha, hb⟩
theorem support_subset_prod_marginals (μ : Law α) (X : α → β) (Y : α → γ) :
    (μ.map fun a => (X a, Y a)).support ⊆ ((μ.map X).prod (μ.map Y)).support := fun w hw => by
  obtain ⟨a, ha, rfl⟩ := mem_support_map.1 hw
  exact mem_support_prod.2 ⟨mem_support_map.2 ⟨a, ha, rfl⟩, mem_support_map.2 ⟨a, ha, rfl⟩⟩
theorem support_subset_pi_marginals [Finite ι] {A : ι → Type*} (μ : Law (∀ i, A i)) :
    μ.support ⊆ (pi fun i => μ.map fun x => x i).support :=
  fun x hx => mem_support_pi.2 fun _ => mem_support_map.2 ⟨x, hx, rfl⟩
theorem pr_pos_of_support_subset (h : μ.support ⊆ ν.support) {E : α → Prop} (pos : 0 < μ.pr E) : 0 < ν.pr E :=
  pr_pos_iff.2 ((pr_pos_iff.1 pos).imp fun _ ha => ⟨h ha.1, ha.2⟩)
theorem support_cond_mono (h : μ.support ⊆ ν.support) {E : α → Prop} (pos : 0 < μ.pr E) :
    (μ.cond E).support ⊆ (ν.cond E).support :=
  fun _ ha => (mem_support_cond (pr_pos_of_support_subset h pos)).2 (((mem_support_cond pos).1 ha).imp_left (h ·))
theorem ratio_pos (h : μ.support ⊆ ν.support) {a : α} (ha : a ∈ μ.support) : 0 < μ.mass a / ν.mass a :=
  div_pos (mass_pos ha) (mass_pos (h ha))
theorem ex_ratio_mul (h : μ.support ⊆ ν.support) (φ : α → ℝ) :
    (ν.ex fun a => μ.mass a / ν.mass a * φ a) = μ.ex φ := by
  rw [μ.ex_eq_sum_of_subset h, ν.ex_eq_sum_support]
  exact Finset.sum_congr rfl fun a ha => by rw [← mul_assoc, mul_div_cancel₀ _ (mass_pos ha).ne']
theorem ex_ratio (h : μ.support ⊆ ν.support) : (ν.ex fun a => μ.mass a / ν.mass a) = 1 := by
  simpa using ex_ratio_mul h fun _ => 1
theorem ex_ratio_mul_le (μ ν : Law α) {φ : α → ℝ} (nonneg : ∀ a, 0 ≤ φ a) :
    (ν.ex fun a => μ.mass a / ν.mass a * φ a) ≤ μ.ex φ := by
  classical
  rw [μ.ex_eq_sum_of_subset (Finset.subset_union_left (s₂ := ν.support)), ν.ex_eq_sum_support]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a ha => ?_)) (Finset.sum_le_sum_of_subset_of_nonneg
    Finset.subset_union_right fun a _ _ => mul_nonneg (μ.mass_nonneg a) (nonneg a))
  rw [← mul_assoc, mul_div_cancel₀ _ (mass_pos ha).ne']
theorem mass_twoStep (μ : Law α) (f : α → Law β) (a : α) (b : β) :
    (μ.bind fun x => (f x).map fun y => (x, y)).mass (a, b) = μ.mass a * (f a).mass b := by
  classical
  rw [mass_bind, μ.mass_def, pr_eq, ← ex_mul_const]
  exact μ.ex_congr fun x => by by_cases h : x = a <;> simp [mass, h]
end Law
end

-- Shared/Probability/Divergence/KullbackLeibler.lean
section
open Real Law
variable {α β γ ι : Type*} {μ ν : Law α} {c d : ℝ}
theorem klDiv_eq_sum_of_subset {s : Finset α} (h : μ.support ⊆ s) (ν : Law α) :
    klDiv μ ν = ∑ a ∈ s, μ.mass a * log (μ.mass a / ν.mass a) := μ.ex_eq_sum_of_subset h _
theorem klDiv_eq_sum [Fintype α] (μ ν : Law α) : klDiv μ ν = ∑ a, μ.mass a * log (μ.mass a / ν.mass a) :=
  μ.ex_eq_sum_mass _
theorem klDiv_eq_sub (h : μ.support ⊆ ν.support) :
    klDiv μ ν = (μ.ex fun a => log (μ.mass a)) - μ.ex fun a => log (ν.mass a) := by
  rw [← ex_sub]
  exact μ.ex_congr_support fun a ha => log_div (mass_pos ha).ne' (mass_pos (h ha)).ne'
theorem klDiv_eq_ex_ratio_mul_log (h : μ.support ⊆ ν.support) :
    klDiv μ ν = ν.ex fun a => μ.mass a / ν.mass a * log (μ.mass a / ν.mass a) := (ex_ratio_mul h _).symm
@[simp] theorem klDiv_self (μ : Law α) : klDiv μ μ = 0 := by simp only [klDiv, log_div_self, ex_const]
theorem ex_log_le_klDiv_add_log (h : μ.support ⊆ ν.support) {u : α → ℝ} (nonneg : ∀ a, 0 ≤ u a)
    (pos : ∀ a ∈ μ.support, 0 < u a) : (μ.ex fun a => log (u a)) ≤ klDiv μ ν + log (ν.ex u) := by
  obtain ⟨a, ha⟩ := μ.support_nonempty
  have Z : 0 < ν.ex u := (mul_pos (mass_pos (h ha)) (pos a ha)).trans_le (ν.mass_mul_le_ex nonneg a)
  have tangent : ∀ a ∈ μ.support, log (u a) ≤
      log (μ.mass a / ν.mass a) + log (ν.ex u) + (ν.mass a / μ.mass a * u a / ν.ex u - 1) := fun a ha => by
    have r := div_pos (mass_pos (h ha)) (mass_pos ha)
    have flip : log (ν.mass a / μ.mass a) = -log (μ.mass a / ν.mass a) := by rw [← log_inv, inv_div]
    have := log_le_sub_one_of_pos (div_pos (mul_pos r (pos a ha)) Z)
    rw [log_div (mul_pos r (pos a ha)).ne' Z.ne', log_mul r.ne' (pos a ha).ne', flip] at this
    linarith
  have sum := μ.ex_mono_support tangent
  rw [ex_add, ex_add, ex_sub, ex_div_const, ex_const, ex_const] at sum
  exact sum.trans (add_le_of_nonpos_right (sub_nonpos.2 ((div_le_one Z).2 (ex_ratio_mul_le ν μ nonneg))))
theorem ex_le_klDiv_add_log_ex_exp (h : μ.support ⊆ ν.support) (φ : α → ℝ) :
    μ.ex φ ≤ klDiv μ ν + log (ν.ex fun a => exp (φ a)) := by
  simpa only [log_exp] using ex_log_le_klDiv_add_log h (fun a => (exp_pos (φ a)).le) fun a _ => exp_pos (φ a)
theorem ex_le_klDiv_add (h : μ.support ⊆ ν.support) {φ : α → ℝ} (moment : (ν.ex fun a => exp (φ a)) ≤ exp c) :
    μ.ex φ ≤ klDiv μ ν + c := by
  linarith [ex_le_klDiv_add_log_ex_exp h φ, (log_le_iff_le_exp (ν.ex_pos fun a => exp_pos (φ a))).2 moment]
theorem klDiv_nonneg (h : μ.support ⊆ ν.support) : 0 ≤ klDiv μ ν := by
  simpa using ex_le_klDiv_add_log_ex_exp h fun _ => 0
theorem Real.sum_mul_log_div_sum_le (s : Finset ι) {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (h : ∀ i ∈ s, b i = 0 → a i = 0) :
    (∑ i ∈ s, a i) * log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) ≤ ∑ i ∈ s, a i * log (a i / b i) := by
  rcases (Finset.sum_nonneg ha).eq_or_lt with A | A
  · rw [← A, zero_mul]
    exact Finset.sum_nonneg fun i hi => by rw [(Finset.sum_eq_zero_iff_of_nonneg ha).1 A.symm i hi, zero_mul]
  have B : 0 < ∑ i ∈ s, b i := lt_of_le_of_ne (Finset.sum_nonneg hb) fun e =>
    A.ne' (Finset.sum_eq_zero fun i hi => h i hi ((Finset.sum_eq_zero_iff_of_nonneg hb).1 e.symm i hi))
  have total := mul_div_cancel₀ (∑ i ∈ s, a i) B.ne'
  have pos := div_pos A B
  generalize (∑ i ∈ s, a i) / ∑ i ∈ s, b i = r at total pos ⊢
  have tangent : ∀ i ∈ s, a i * log r + (a i - b i * r) ≤ a i * log (a i / b i) := fun i hi => by
    rcases (ha i hi).eq_or_lt with ai | ai
    · simpa [← ai] using mul_nonneg (hb i hi) pos.le
    have bi : 0 < b i := lt_of_le_of_ne (hb i hi) fun e => ai.ne' (h i hi e.symm)
    have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos pos (div_pos ai bi))) ai.le
    rw [log_div pos.ne' (div_pos ai bi).ne', div_div_eq_mul_div, mul_sub, mul_sub, mul_div_cancel₀ _ ai.ne'] at this
    linarith
  have sum := Finset.sum_le_sum tangent
  rwa [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, total, sub_self,
    add_zero] at sum
theorem klDiv_map_le (h : μ.support ⊆ ν.support) (f : α → β) : klDiv (μ.map f) (ν.map f) ≤ klDiv μ ν := by
  have one := ex_ratio (support_map_mono h f)
  have := ex_log_le_klDiv_add_log h (u := fun a => (μ.map f).mass (f a) / (ν.map f).mass (f a))
    (fun _ => div_nonneg (mass_nonneg _ _) (mass_nonneg _ _))
    fun a ha => ratio_pos (support_map_mono h f) (mem_support_map.2 ⟨a, ha, rfl⟩)
  rw [ex_map] at one
  rwa [one, log_one, add_zero] at this
theorem klDiv_map_of_injective (μ ν : Law α) {f : α → β} (h : Function.Injective f) :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by simp only [klDiv, ex_map, mass_map_of_injective _ h]
theorem klDiv_twoStep (h : μ.support ⊆ ν.support) {f g : α → Law β}
    (h' : ∀ a ∈ μ.support, (f a).support ⊆ (g a).support) :
    klDiv (μ.bind fun a => (f a).map fun b => (a, b)) (ν.bind fun a => (g a).map fun b => (a, b)) =
      klDiv μ ν + μ.ex fun a => klDiv (f a) (g a) := by
  simp only [klDiv, ex_bind, ex_map, mass_twoStep]
  rw [← ex_add]
  refine μ.ex_congr_support fun a ha => ?_
  rw [← (f a).ex_const (log (μ.mass a / ν.mass a)), ← ex_add]
  exact ex_congr_support _ fun b hb => by
    rw [mul_div_mul_comm, log_mul (ratio_pos h ha).ne' (ratio_pos (h' a ha) hb).ne']
theorem klDiv_bind_le_add (h : μ.support ⊆ ν.support) {f g : α → Law β}
    (h' : ∀ a ∈ μ.support, (f a).support ⊆ (g a).support) :
    klDiv (μ.bind f) (ν.bind g) ≤ klDiv μ ν + μ.ex fun a => klDiv (f a) (g a) :=
  (klDiv_map_le (support_bind_mono h fun a ha => support_map_mono (h' a ha) fun b => (a, b)) Prod.snd).trans_eq
    (klDiv_twoStep h h')
theorem klDiv_bind_le (h : μ.support ⊆ ν.support) (f : α → Law β) : klDiv (μ.bind f) (ν.bind f) ≤ klDiv μ ν := by
  simpa using klDiv_bind_le_add h (f := f) fun _ _ => Finset.Subset.refl _
theorem klDiv_bind_le_ex (μ : Law α) {f g : α → Law β} (h : ∀ a ∈ μ.support, (f a).support ⊆ (g a).support) :
    klDiv (μ.bind f) (μ.bind g) ≤ μ.ex fun a => klDiv (f a) (g a) := by
  simpa using klDiv_bind_le_add (Finset.Subset.refl _) h
theorem klDiv_mixture_le (μ : Law α) {f : α → Law β} {ρ : Law β} (h : ∀ a ∈ μ.support, (f a).support ⊆ ρ.support) :
    klDiv (μ.bind f) ρ ≤ μ.ex fun a => klDiv (f a) ρ := by
  simpa using klDiv_bind_le_ex μ (g := fun _ => ρ) h
theorem ex_klDiv_eq_add (μ : Law α) {f : α → Law β} {ρ : Law β} (h : ∀ a ∈ μ.support, (f a).support ⊆ ρ.support) :
    (μ.ex fun a => klDiv (f a) ρ) = (μ.ex fun a => klDiv (f a) (μ.bind f)) + klDiv (μ.bind f) ρ := by
  have mix : (μ.bind f).support ⊆ ρ.support := fun b hb => (mem_support_bind.1 hb).elim fun a ha => h a ha.1 ha.2
  rw [μ.ex_congr_support fun a ha => klDiv_eq_sub (h a ha),
    μ.ex_congr_support fun a ha => klDiv_eq_sub (support_subset_support_bind f ha), klDiv_eq_sub mix]
  simp only [ex_sub, ex_bind, sub_add_sub_cancel]
theorem klDiv_prod (h : μ.support ⊆ ν.support) {μ' ν' : Law β} (h' : μ'.support ⊆ ν'.support) :
    klDiv (μ.prod μ') (ν.prod ν') = klDiv μ ν + klDiv μ' ν' :=
  (klDiv_twoStep h (f := fun _ => μ') (g := fun _ => ν') fun _ _ => h').trans (by rw [ex_const])
section Pi
variable [Fintype ι] {A : ι → Type*}
theorem klDiv_pi_right_eq_sub {μ : Law (∀ i, A i)} {ν : ∀ i, Law (A i)} (h : μ.support ⊆ (Law.pi ν).support) :
    klDiv μ (Law.pi ν) = (μ.ex fun x => log (μ.mass x)) - ∑ i, μ.ex fun x => log ((ν i).mass (x i)) := by
  rw [klDiv_eq_sub h, ← ex_sum]
  exact congrArg _ (μ.ex_congr_support fun x hx => by
    rw [mass_pi, log_prod fun i _ => (mass_pos (mem_support_pi.1 (h hx) i)).ne'])
theorem klDiv_pi {μ ν : ∀ i, Law (A i)} (h : ∀ i, (μ i).support ⊆ (ν i).support) :
    klDiv (Law.pi μ) (Law.pi ν) = ∑ i, klDiv (μ i) (ν i) := by
  simp only [klDiv, ← ex_pi_sum, mass_pi, ← Finset.prod_div_distrib]
  exact ex_congr_support _ fun x hx => log_prod fun i _ => (ratio_pos (h i) (mem_support_pi.1 hx i)).ne'
theorem klDiv_iid (h : μ.support ⊆ ν.support) : klDiv (μ.iid ι) (ν.iid ι) = Fintype.card ι * klDiv μ ν := by
  simpa using klDiv_pi fun _ : ι => h
theorem sum_klDiv_marginal_le {μ : Law (∀ i, A i)} {ν : ∀ i, Law (A i)} (h : μ.support ⊆ (Law.pi ν).support) :
    ∑ i, klDiv (μ.map fun x => x i) (ν i) ≤ klDiv μ (Law.pi ν) := by
  have one (i : ι) : (μ.map fun x => x i).support ⊆ (ν i).support := pi_map_apply ν i ▸ support_map_mono h _
  have gibbs := klDiv_nonneg (support_subset_pi_marginals μ)
  rw [klDiv_pi_right_eq_sub (support_subset_pi_marginals μ)] at gibbs
  simp only [klDiv_pi_right_eq_sub h, klDiv_eq_sub (one _), ex_map, Finset.sum_sub_distrib]
  linarith
end Pi
theorem klDiv_le_log_of_mass_le {C : ℝ} (h : ∀ a, μ.mass a ≤ C * ν.mass a) : klDiv μ ν ≤ log C :=
  have sub := support_subset_of_mass_le_mul h
  μ.ex_le_const_support fun a ha => log_le_log (ratio_pos sub ha) ((div_le_iff₀ (mass_pos (sub ha))).2 (h a))
theorem klDiv_cond_self {E : α → Prop} (pos : 0 < μ.pr E) : klDiv (μ.cond E) μ = -log (μ.pr E) := by
  classical
  refine (ex_congr_support _ fun a ha => ?_).trans (ex_const _ _)
  obtain ⟨ha, hE⟩ := (mem_support_cond pos).1 ha
  rw [mass_cond pos, if_pos hE, div_right_comm, div_self (mass_pos ha).ne', one_div, log_inv]
theorem klDiv_tilt (μ : Law α) (f : α → ℝ) (h0 h1) : klDiv (μ.tilt f h0 h1) μ = μ.ex fun a => f a * log (f a) := by
  rw [klDiv, ex_tilt]
  exact μ.ex_congr_support fun a ha => by rw [mass_tilt, mul_div_cancel_left₀ _ (mass_pos ha).ne']
namespace KLAtMost
theorem refl (μ : Law α) : KLAtMost μ μ 0 := ⟨Finset.Subset.refl _, (klDiv_self μ).le⟩
theorem nonneg (h : KLAtMost μ ν c) : 0 ≤ c := (klDiv_nonneg h.1).trans h.2
theorem mono (h : KLAtMost μ ν c) (le : c ≤ d) : KLAtMost μ ν d := ⟨h.1, h.2.trans le⟩
theorem map (h : KLAtMost μ ν c) (f : α → β) : KLAtMost (μ.map f) (ν.map f) c :=
  ⟨support_map_mono h.1 f, (klDiv_map_le h.1 f).trans h.2⟩
theorem bind (h : KLAtMost μ ν c) {f g : α → Law β} {e : α → ℝ} (h' : ∀ a ∈ μ.support, KLAtMost (f a) (g a) (e a)) :
    KLAtMost (μ.bind f) (ν.bind g) (c + μ.ex e) :=
  ⟨support_bind_mono h.1 fun a ha => (h' a ha).1, (klDiv_bind_le_add h.1 fun a ha => (h' a ha).1).trans
    (add_le_add h.2 (μ.ex_mono_support fun a ha => (h' a ha).2))⟩
theorem bind_left (h : KLAtMost μ ν c) (f : α → Law β) : KLAtMost (μ.bind f) (ν.bind f) c := by
  simpa using h.bind fun a _ => KLAtMost.refl (f a)
theorem prod (h : KLAtMost μ ν c) {μ' ν' : Law β} (h' : KLAtMost μ' ν' d) : KLAtMost (μ.prod μ') (ν.prod ν') (c + d) :=
  ⟨support_prod_mono h.1 h'.1, (klDiv_prod h.1 h'.1).trans_le (add_le_add h.2 h'.2)⟩
theorem pi [Fintype ι] {A : ι → Type*} {μ ν : ∀ i, Law (A i)} {e : ι → ℝ} (h : ∀ i, KLAtMost (μ i) (ν i) (e i)) :
    KLAtMost (Law.pi μ) (Law.pi ν) (∑ i, e i) :=
  ⟨support_pi_mono fun i => (h i).1, (klDiv_pi fun i => (h i).1).trans_le (Finset.sum_le_sum fun i _ => (h i).2)⟩
theorem of_mass_le {C : ℝ} (h : ∀ a, μ.mass a ≤ C * ν.mass a) : KLAtMost μ ν (log C) :=
  ⟨support_subset_of_mass_le_mul h, klDiv_le_log_of_mass_le h⟩
theorem of_cond {E : α → Prop} (pos : 0 < μ.pr E) : KLAtMost (μ.cond E) μ (-log (μ.pr E)) :=
  ⟨support_cond_subset μ E, (klDiv_cond_self pos).le⟩
theorem steps {S : ℕ → Type*} {μ ν : ∀ i, Law (S i)} {f g : ∀ i, S i → Law (S (i + 1))} {e : ∀ i, S i → ℝ} {n : ℕ}
    (start : μ 0 = ν 0) (hμ : ∀ i < n, μ (i + 1) = (μ i).bind (f i)) (hν : ∀ i < n, ν (i + 1) = (ν i).bind (g i))
    (h : ∀ i < n, ∀ s ∈ (μ i).support, KLAtMost (f i s) (g i s) (e i s)) :
    KLAtMost (μ n) (ν n) (∑ i ∈ Finset.range n, (μ i).ex (e i)) := by
  induction n with
  | zero => exact start ▸ KLAtMost.refl _
  | succ n ih =>
    rw [hμ n (by omega), hν n (by omega), Finset.sum_range_succ]
    exact (ih (fun i _ => hμ i (by omega)) (fun i _ => hν i (by omega)) fun i _ => h i (by omega)).bind (h n (by omega))
end KLAtMost
end

-- Shared/Probability/Divergence/ChainRule.lean
section
open Real Law
variable {α β γ ι : Type*} {μ ν : Law α}
theorem klDiv_eq_map_add_ex_cond (h : μ.support ⊆ ν.support) (X : α → β) :
    klDiv μ ν = klDiv (μ.map X) (ν.map X) + (μ.map X).ex fun x => klDiv (μ.cond (X · = x)) (ν.cond (X · = x)) := by
  classical
  simp only [klDiv]
  rw [ex_ex_cond, ex_map, ← ex_add]
  refine μ.ex_congr_support fun a ha => ?_
  have p := pr_fiber_pos X ha
  have q := pr_fiber_pos X (h ha)
  rw [mass_cond p, mass_cond q, if_pos rfl, if_pos rfl, mass_map, mass_map, div_div_div_comm,
    log_div (ratio_pos h ha).ne' (div_pos p q).ne']
  ring
theorem klDiv_map_pair (h : μ.support ⊆ ν.support) (X : α → β) (Y : α → γ) :
    klDiv (μ.map fun a => (X a, Y a)) (ν.map fun a => (X a, Y a)) = klDiv (μ.map X) (ν.map X) +
      (μ.map X).ex fun x => klDiv ((μ.cond (X · = x)).map Y) ((ν.cond (X · = x)).map Y) := by
  simp only [klDiv, ex_map _ Y]
  rw [ex_ex_cond, ex_map, ex_map, ← ex_add]
  refine μ.ex_congr_support fun a ha => ?_
  have p := pr_fiber_pos X ha
  have q := pr_fiber_pos X (h ha)
  have p' : 0 < μ.pr fun b => X b = X a ∧ Y b = Y a := pr_pos_iff.2 ⟨a, ha, rfl, rfl⟩
  simp only [mass_map, Prod.mk.injEq, pr_cond p, pr_cond q]
  rw [div_div_div_comm, log_div (div_pos p' (pr_pos_of_support_subset h p')).ne' (div_pos p q).ne']
  ring
theorem klDiv_map_family [Fintype ι] [LinearOrder ι] {B : ι → Type*} (h : μ.support ⊆ ν.support) (X : ∀ i, α → B i) :
    klDiv (μ.map fun a i => X i a) (ν.map fun a i => X i a) = ∑ i, μ.ex fun a =>
      klDiv ((μ.cond fun b => ∀ j < i, X j b = X j a).map (X i))
        ((ν.cond fun b => ∀ j < i, X j b = X j a).map (X i)) := by
  classical
  suffices ∀ S : Finset ι, (μ.ex fun a =>
      log ((μ.pr fun b => ∀ j ∈ S, X j b = X j a) / ν.pr fun b => ∀ j ∈ S, X j b = X j a)) = ∑ i ∈ S, μ.ex fun a =>
        klDiv ((μ.cond fun b => ∀ j ∈ S, j < i → X j b = X j a).map (X i))
          ((ν.cond fun b => ∀ j ∈ S, j < i → X j b = X j a).map (X i)) by
    rw [klDiv]
    simpa only [ex_map, mass_map, funext_iff, Finset.mem_univ, forall_const] using this Finset.univ
  intro S
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert k S last ih =>
    have step := klDiv_map_pair h (fun a (j : S) => X j a) (X k)
    rw [klDiv, klDiv] at step
    simp only [ex_map, mass_map, Prod.mk.injEq, funext_iff, Subtype.forall, ih] at step
    rw [Finset.sum_insert fun hk => lt_irrefl k (last k hk), add_comm]
    simp only [Finset.forall_mem_insert]
    simp only [and_comm (b := X k _ = X k _)] at step
    rw [step]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by simp only [not_lt.2 (last i hi).le, false_imp_iff, true_and]
    · simp +contextual only [lt_irrefl, false_imp_iff, true_and, last, forall_const]
theorem klDiv_eq_sum_ex_cond [Fintype ι] [LinearOrder ι] {B : ι → Type*} {μ ν : Law (∀ i, B i)}
    (h : μ.support ⊆ ν.support) :
    klDiv μ ν = ∑ i, μ.ex fun x => klDiv ((μ.cond fun y => ∀ j < i, y j = x j).map fun y => y i)
      ((ν.cond fun y => ∀ j < i, y j = x j).map fun y => y i) :=
  klDiv_map_family h fun i x => x i
end

-- MonotoneMatching/Removal/Joint.lean
section
namespace MonotoneMatching.Removal
open Law
variable {X Y : Type} {μ μ' : Law Y} {C C' : Y → Law X} {D : X → Law Y}
def joint (μ : Law Y) (C : Y → Law X) : Law (Y × X) := μ.bind fun y => (C y).map fun x => (y, x)
theorem mass_joint (μ : Law Y) (C : Y → Law X) (y : Y) (x : X) : (joint μ C).mass (y, x) = μ.mass y * (C y).mass x :=
  mass_twoStep μ C y x
theorem mem_support_joint {y : Y} {x : X} : (y, x) ∈ (joint μ C).support ↔ y ∈ μ.support ∧ x ∈ (C y).support := by
  simp only [mem_support, mass_joint, mul_ne_zero_iff]
theorem joint_map_fst (μ : Law Y) (C : Y → Law X) : (joint μ C).map Prod.fst = μ := by simp [joint]
theorem exists_eq_joint (Q : Law (Y × X)) : ∃ μ C, Q = joint μ C :=
  ⟨Q.map Prod.fst, fun y => (Q.cond (·.1 = y)).map Prod.snd,
    Law.ext' fun φ => (Q.ex_ex_cond Prod.fst fun y e => φ (y, e.2)).symm⟩
theorem support_joint_subset (h : (joint μ' C').support ⊆ (joint μ C).support) :
    μ'.support ⊆ μ.support ∧ ∀ y ∈ μ'.support, (C' y).support ⊆ (C y).support := by
  refine ⟨fun y hy => ?_, fun y hy x hx => (mem_support_joint.1 (h (mem_support_joint.2 ⟨hy, hx⟩))).2⟩
  obtain ⟨x, hx⟩ := (C' y).support_nonempty
  exact (mem_support_joint.1 (h (mem_support_joint.2 ⟨hy, hx⟩))).1
theorem klDiv_joint (h : (joint μ' C').support ⊆ (joint μ C).support) :
    klDiv (joint μ' C') (joint μ C) = klDiv μ' μ + μ'.ex fun y => klDiv (C' y) (C y) :=
  klDiv_twoStep (support_joint_subset h).1 (support_joint_subset h).2
def IsReverse (μ : Law Y) (C : Y → Law X) (D : X → Law Y) : Prop := joint (μ.bind C) D = (joint μ C).map Prod.swap
theorem exists_isReverse (μ : Law Y) (C : Y → Law X) : ∃ D, IsReverse μ C D := by
  obtain ⟨ν, D, h⟩ := exists_eq_joint ((joint μ C).map Prod.swap)
  obtain rfl : μ.bind C = ν := (congrArg (Law.map · Prod.fst) h).trans (joint_map_fst ν D)
  exact ⟨D, h.symm⟩
theorem IsReverse.ex_eq (h : IsReverse μ C D) (φ : Y → X → ℝ) :
    ((μ.bind C).ex fun x => (D x).ex fun y => φ y x) = μ.ex fun y => (C y).ex fun x => φ y x :=
  congrArg (fun R : Law (X × Y) => R.ex fun e => φ e.2 e.1) h
theorem IsReverse.mem_support (h : IsReverse μ C D) {x : X} {y : Y} (hx : x ∈ (μ.bind C).support) (hy : y ∈ (D x).support) :
    y ∈ μ.support := by
  obtain ⟨⟨y', x'⟩, mem, ⟨⟩⟩ := mem_support_map.1 (h ▸ mem_support_joint.2 ⟨hx, hy⟩)
  exact (mem_support_joint.1 mem).1
theorem IsReverse.pi {V : Type} [Finite V] {X Y : V → Type} {μ : ∀ u, Law (Y u)} {C : ∀ u, Y u → Law (X u)}
    {D : ∀ u, X u → Law (Y u)} (h : ∀ u, IsReverse (μ u) (C u) (D u)) :
    IsReverse (.pi μ) (fun y => .pi fun u => C u (y u)) fun x => .pi fun u => D u (x u) := by
  have all := congrArg (fun R : ∀ u, Law (X u × Y u) => (Law.pi R).map fun e => (fun u => (e u).1, fun u => (e u).2)) (funext h)
  simp only [joint, pi_bind, pi_map] at all
  exact all
end MonotoneMatching.Removal
end

-- MonotoneMatching/Removal/Contraction.lean
section
namespace MonotoneMatching.Removal
open Law
variable {X X' Z Z' : Type} {P : Law X} {P' : Law X'} {T : X → Law Z} {T' : X' → Law Z'} {η ζ ζ' : ℝ}
def Contracts (P : Law X) (T : X → Law Z) (η ζ : ℝ) : Prop :=
  ∀ Q : Law X, Q.support ⊆ P.support → klDiv (Q.bind T) (P.bind T) ≤ η * klDiv Q P + ζ
theorem contracts_pure (x : X) (T : X → Law Z) (η : ℝ) : Contracts (.pure x) T η 0 := by
  intro Q hQ
  obtain rfl : Q = .pure x := by
    rw [← Q.map_const x, ← Q.map_congr_support (f := fun a => a) fun a ha => by simpa using hQ ha, map_id]
  simp
theorem contracts_erase (P : Law X) (f : X → Z) (z : Z) :
    Contracts P (fun x => law fun keep : Bool => if keep then f x else z) (1 / 2) 0 := by
  intro Q hQ
  have mixture (Q : Law X) : (Q.bind fun x => law fun keep : Bool => if keep then f x else z) =
      (unif Bool).bind fun keep => Q.map fun x => if keep then f x else z := Q.bind_comm _ _
  rw [mixture, mixture]
  refine (klDiv_bind_le_ex _ fun _ _ => support_map_mono hQ _).trans ?_
  simp only [ex_unif_bool, Bool.false_eq_true, ite_false, ite_true, Law.map_const, klDiv_self]
  linarith [klDiv_map_le hQ f]
theorem Contracts.map (h : Contracts P T η ζ) {e : X → X'} (he : e.Injective) (f : Z → Z') (hP : P' = P.map e)
    (hT : ∀ x, T' (e x) = (T x).map f) : Contracts P' T' η ζ := by
  subst hP
  intro Q' hQ'
  have := P.nonempty
  obtain ⟨back, hback⟩ := he.hasLeftInverse
  obtain ⟨Q, hQ, rfl⟩ : ∃ Q : Law X, Q.support ⊆ P.support ∧ Q.map e = Q' := by
    refine ⟨Q'.map back, by simpa only [map_map, hback _, map_id] using support_map_mono hQ' back, ?_⟩
    refine Q'.map_congr_support (f := fun x' => e (back x')) (g := id) fun x' hx' => ?_
    obtain ⟨x, -, rfl⟩ := mem_support_map.1 (hQ' hx')
    exact congrArg e (hback x)
  have output (Q : Law X) : (Q.map e).bind T' = (Q.bind T).map f := Q.bind_congr hT
  rw [output, output, klDiv_map_of_injective _ _ he]
  exact (klDiv_map_le (support_bind_mono hQ fun _ _ => subset_rfl) f).trans (h Q hQ)
theorem Contracts.prod (h : Contracts P T η ζ) (h' : Contracts P' T' η ζ') :
    Contracts (P.prod P') (fun x => (T x.1).prod (T' x.2)) η (ζ + ζ') := by
  intro Q₀ hQ₀
  obtain ⟨Q, Q', rfl⟩ := exists_eq_joint Q₀
  obtain ⟨hQ, hQ'⟩ := support_joint_subset (C := fun _ => P') hQ₀
  obtain ⟨D, hD⟩ := exists_isReverse Q T
  have output : ((joint Q Q').bind fun x => (T x.1).prod (T' x.2)) =
      joint (Q.bind T) fun z => (D z).bind fun x => (Q' x).bind T' :=
    Law.ext' fun φ => (Q.ex_congr fun x => (Q' x).ex_comm (T x) fun x' z => (T' x').ex fun z' => φ (z, z')).trans
      (hD.ex_eq _).symm
  have sub (z) (hz : z ∈ (Q.bind T).support) (x) (hx : x ∈ (D z).support) :
      ((Q' x).bind T').support ⊆ (P'.bind T').support :=
    support_bind_mono (hQ' x (hD.mem_support hz hx)) fun _ _ => subset_rfl
  have second (z) (hz : z ∈ (Q.bind T).support) :
      KLAtMost ((D z).bind fun x => (Q' x).bind T') (P'.bind T') ((D z).ex fun x => η * klDiv (Q' x) P' + ζ') := by
    simpa only [bind_const, zero_add] using
      (KLAtMost.refl (D z)).bind fun x hx => ⟨sub z hz x hx, h' _ (hQ' x (hD.mem_support hz hx))⟩
  have first : KLAtMost (Q.bind T) (P.bind T) (η * klDiv Q P + ζ) := ⟨support_bind_mono hQ fun _ _ => subset_rfl, h Q hQ⟩
  have reference : ((P.prod P').bind fun x => (T x.1).prod (T' x.2)) = (P.bind T).prod (P'.bind T') := by
    simp only [prod_bind, bind_prod_right, bind_prod_left]
  rw [output, reference, show klDiv (joint Q Q') (P.prod P') = _ from klDiv_joint hQ₀]
  refine (first.bind fun z hz => (second z hz).map fun z' => (z, z')).2.trans_eq ?_
  simp only [hD.ex_eq, ex_const, ex_add, ex_const_mul]
  ring
private theorem Contracts.pi_fin {n : ℕ} {X Z : Fin n → Type} {P : ∀ u, Law (X u)} {T : ∀ u, X u → Law (Z u)}
    (h : ∀ u, Contracts (P u) (T u) η ζ) : Contracts (.pi P) (fun x => .pi fun u => T u (x u)) η (n * ζ) := by
  induction n with
  | zero =>
    rw [pi_of_isEmpty P fun u => u.elim0, Nat.cast_zero, zero_mul]
    exact contracts_pure _ _ _
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℝ) * ζ = ζ + n * ζ by push_cast; ring]
    exact ((h 0).prod (ih fun u => h u.succ)).map (Fin.consEquiv X).injective (Fin.consEquiv Z) (pi_finCons P)
      fun x => pi_finCons _
theorem Contracts.pi {V : Type} [Fintype V] {X Z : V → Type} {P : ∀ u, Law (X u)} {T : ∀ u, X u → Law (Z u)}
    (h : ∀ u, Contracts (P u) (T u) η ζ) : Contracts (.pi P) (fun x => .pi fun u => T u (x u)) η (Fintype.card V * ζ) := by
  let e := Fintype.equivFin V
  have renumber {A : V → Type} (μ : ∀ u, Law (A u)) :
      Law.pi μ = (Law.pi fun i => μ (e.symm i)).map (Equiv.piCongrLeft' A e).symm := by
    rw [← pi_map_comp μ e.symm.injective]
    exact (Law.pi μ).map_congr (f := id) fun x => ((Equiv.piCongrLeft' A e).symm_apply_apply x).symm
  refine (Contracts.pi_fin fun i => h (e.symm i)).map (Equiv.piCongrLeft' X e).symm.injective (Equiv.piCongrLeft' Z e).symm
    (renumber P) fun x => ?_
  obtain ⟨x, rfl⟩ := (Equiv.piCongrLeft' X e).surjective x
  rw [Equiv.symm_apply_apply]
  exact renumber _
end MonotoneMatching.Removal
end

-- Shared/Algebra/Graphs/Flows.lean
section
open Finset
namespace Flow
variable {V E K : Type*} [Fintype V] [DecidableEq V] [Fintype E] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable (tail head : E → V)
def netOut (f : E → K) (v : V) : K := ∑ e with tail e = v, f e - ∑ e with head e = v, f e
def capacity (c : E → K) (S : Finset V) : K := ∑ e with tail e ∈ S ∧ head e ∉ S, c e
omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem sum_netOut (f : E → K) (S : Finset V) :
    ∑ v ∈ S, netOut tail head f v = capacity tail head f S - capacity head tail f S := by
  simp only [netOut, capacity, sum_filter, ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_sub_distrib, sum_ite_eq, sum_ite_eq]
  by_cases tail e ∈ S <;> by_cases head e ∈ S <;> simp [*]
private def room (l u : E → K) (S : Finset V) (e : E) : K :=
  (if tail e ∈ S ∧ head e ∉ S then u e else 0) - if head e ∈ S ∧ tail e ∉ S then l e else 0
private theorem fix_edge [DecidableEq E] {l u : E → K} {b : V → K} (hlu : ∀ e, l e ≤ u e)
    (h : ∀ S, ∑ v ∈ S, b v ≤ ∑ e, room tail head l u S e) (a : E) : ∃ t, l a ≤ t ∧ t ≤ u a ∧
      ∀ S, ∑ v ∈ S, b v ≤ ∑ e, room tail head (Function.update l a t) (Function.update u a t) S e := by
  obtain ⟨rest, hrest⟩ : ∃ rest : Finset V → K, ∀ S,
    rest S = ∑ e ∈ univ.erase a, room tail head l u S e - ∑ v ∈ S, b v := ⟨_, fun _ => rfl⟩
  have old (S) : 0 ≤ rest S + room tail head l u S a := by
    have := h S
    rw [← add_sum_erase _ _ (mem_univ a)] at this
    rw [hrest]; linarith
  have submodular (S T) : rest (S ∪ T) + rest (S ∩ T) ≤ rest S + rest T := by
    have : ∑ e ∈ univ.erase a, (room tail head l u (S ∪ T) e + room tail head l u (S ∩ T) e) ≤
        ∑ e ∈ univ.erase a, (room tail head l u S e + room tail head l u T e) := sum_le_sum fun e _ => by
      by_cases h₁ : tail e ∈ S <;> by_cases h₂ : head e ∈ S <;> by_cases h₃ : tail e ∈ T <;> by_cases h₄ : head e ∈ T <;>
        simp [room, h₁, h₂, h₃, h₄, hlu e]
    simp only [sum_add_distrib] at this
    simp only [hrest]
    linarith [sum_union_inter (s₁ := S) (s₂ := T) (f := b)]
  let need (S : Finset V) : K := if tail a ∈ S ∧ head a ∉ S then -rest S else l a
  obtain ⟨S, -, hS⟩ := exists_max_image univ need univ_nonempty
  refine ⟨need S, by simpa [need] using hS ∅ (mem_univ _), ?_, fun T => ?_⟩
  · have := old S
    by_cases h₁ : tail a ∈ S <;> by_cases h₂ : head a ∈ S <;> simp [need, room, h₁, h₂, hlu a] at this ⊢
    linarith
  rw [← add_sum_erase _ _ (mem_univ a), sum_congr (s₁ := univ.erase a) rfl (g := room tail head l u T) fun e he => by
    simp [room, Function.update_of_ne (ne_of_mem_erase he)]]
  have hT := old T; have hU := old (S ∪ T); have hI := old (S ∩ T); have hm := hS T (mem_univ _)
  have := submodular S T; have := hrest T
  generalize ∑ e ∈ univ.erase a, room tail head l u T e = r at *
  by_cases h₁ : tail a ∈ S <;> by_cases h₂ : head a ∈ S <;> by_cases h₃ : tail a ∈ T <;> by_cases h₄ : head a ∈ T <;>
    simp only [need, room, h₁, h₂, h₃, h₄, mem_union, mem_inter, Function.update_self, not_true, not_false_iff, and_true,
      and_false, or_true, or_false, ite_true, ite_false] at hT hU hI hm ⊢ <;> linarith
theorem exists_feasible {l u : E → K} {b : V → K} (hlu : ∀ e, l e ≤ u e) (hb : ∑ v, b v = 0)
    (h : ∀ S, ∑ v ∈ S, b v ≤ capacity tail head u S - capacity head tail l S) :
    ∃ f : E → K, (∀ e, l e ≤ f e ∧ f e ≤ u e) ∧ ∀ v, netOut tail head f v = b v := by
  classical
  have eq (l u : E → K) (S) : capacity tail head u S - capacity head tail l S = ∑ e, room tail head l u S e := by
    simp only [capacity, room, sum_filter, sum_sub_distrib]
  have fix (F : Finset E) : ∃ l' u' : E → K, (∀ e, l e ≤ l' e ∧ l' e ≤ u' e ∧ u' e ≤ u e) ∧ (∀ e ∈ F, l' e = u' e) ∧
      ∀ S, ∑ v ∈ S, b v ≤ ∑ e, room tail head l' u' S e := by
    induction F using Finset.induction_on with
    | empty => exact ⟨l, u, by simpa, by simp, fun S => eq l u S ▸ h S⟩
    | insert a F _ ih =>
      obtain ⟨l', u', h₁, h₂, h₃⟩ := ih
      obtain ⟨t, lo, hi, ht⟩ := fix_edge tail head (fun e => (h₁ e).2.1) h₃ a
      refine ⟨_, _, fun e => ?_, fun e he => ?_, ht⟩ <;> obtain rfl | ne := eq_or_ne e a
      · simpa using ⟨(h₁ e).1.trans lo, hi.trans (h₁ e).2.2⟩
      · simpa [ne] using h₁ e
      · simp
      · simpa [ne] using h₂ e (by simpa [ne] using he)
  obtain ⟨f, f', h₁, h₂, h₃⟩ := fix univ
  obtain rfl : f = f' := funext fun e => h₂ e (mem_univ _)
  have le (v) : b v ≤ netOut tail head f v := by simpa [← eq, ← sum_netOut] using h₃ {v}
  refine ⟨f, fun e => ⟨(h₁ e).1, (h₁ e).2.2⟩, fun v => ((sum_eq_sum_iff_of_le (s := univ) fun v _ => le v).1 ?_ v (mem_univ _)).symm⟩
  simp [hb, sum_netOut, capacity]
omit [Fintype V] in
theorem sum_netOut_le_capacity {f c : E → K} (h : ∀ e, 0 ≤ f e ∧ f e ≤ c e) (S : Finset V) :
    ∑ v ∈ S, netOut tail head f v ≤ capacity tail head c S := by
  rw [sum_netOut]
  exact (sub_le_self _ (sum_nonneg fun e _ => (h e).1)).trans (sum_le_sum fun e _ => (h e).2)
theorem exists_flow_of_le_capacity {c : E → K} (hc : ∀ e, 0 ≤ c e) {s t : V} (hst : s ≠ t) {x : K} (hx : 0 ≤ x)
    (h : ∀ S, s ∈ S → t ∉ S → x ≤ capacity tail head c S) :
    ∃ f : E → K, (∀ e, 0 ≤ f e ∧ f e ≤ c e) ∧ (∀ v, v ≠ s → v ≠ t → netOut tail head f v = 0) ∧
      netOut tail head f s = x ∧ netOut tail head f t = -x := by
  obtain ⟨f, hf, hn⟩ := exists_feasible tail head (l := 0) (u := c)
    (b := fun v => (if v = s then x else 0) - if v = t then x else 0) hc (by simp [sum_sub_distrib]) fun S => by
      have : 0 ≤ capacity tail head c S := sum_nonneg fun e _ => hc e
      rw [sum_sub_distrib, sum_ite_eq', sum_ite_eq', show capacity head tail (0 : E → K) S = 0 by simp [capacity]]
      split_ifs with hs ht <;> first | linarith | linarith [h S hs ht]
  exact ⟨f, hf, fun v hs ht => by simp [hn, hs, ht], by simp [hn, hst], by simp [hn, hst.symm]⟩
theorem max_flow_min_cut {c : E → K} (hc : ∀ e, 0 ≤ c e) {s t : V} (hst : s ≠ t) :
    ∃ (f : E → K) (S : Finset V), (∀ e, 0 ≤ f e ∧ f e ≤ c e) ∧ (∀ v, v ≠ s → v ≠ t → netOut tail head f v = 0) ∧
      s ∈ S ∧ t ∉ S ∧ netOut tail head f s = capacity tail head c S := by
  obtain ⟨S, hS, least⟩ := exists_min_image {S : Finset V | s ∈ S ∧ t ∉ S} (capacity tail head c) ⟨{s}, by simp [hst.symm]⟩
  obtain ⟨f, h₁, h₂, h₃, -⟩ := exists_flow_of_le_capacity tail head hc hst (x := capacity tail head c S)
    (sum_nonneg fun e _ => hc e) fun T hs ht => least T (by simp [hs, ht])
  exact ⟨f, S, h₁, h₂, (mem_filter.1 hS).2.1, (mem_filter.1 hS).2.2, h₃⟩
variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq R]
theorem exists_transport (N : L → Finset R) {a : L → K} {b : R → K} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h : ∀ S : Finset L, ∑ i ∈ S, a i ≤ ∑ j ∈ S.biUnion N, b j) :
    ∃ f : L → R → K, (∀ i j, 0 ≤ f i j) ∧ (∀ i j, j ∉ N i → f i j = 0) ∧ (∀ i, ∑ j, f i j = a i) ∧ ∀ j, ∑ i, f i j ≤ b j := by
  classical
  let u : L × R ⊕ R → K := Sum.elim (fun p => if p.2 ∈ N p.1 then a p.1 else 0) b
  have hu : ∀ e, 0 ≤ u e := by
    rintro (p | j)
    · simp only [u, Sum.elim_inl]; split_ifs <;> simp [ha]
    · exact hb j
  obtain ⟨f, hf, hn⟩ := exists_feasible (V := L ⊕ Option R) (E := L × R ⊕ R) (Sum.elim (fun p => .inl p.1) fun j => .inr j)
    (Sum.elim (fun p => .inr p.2) fun _ => .inr none) (l := 0) (u := u)
    (b := Sum.elim a fun o => o.elim (-∑ i, a i) fun _ => 0) hu (by simp [Fintype.sum_sum_type, Fintype.sum_option]) fun S => by
      rw [show capacity _ _ (0 : L × R ⊕ R → K) S = 0 by simp [capacity], sub_zero, ← filter_univ_mem S, sum_filter,
        filter_univ_mem]
      simp only [Fintype.sum_sum_type, Fintype.sum_option, Sum.elim_inl, Sum.elim_inr, Option.elim, ite_self, sum_const_zero,
        add_zero]
      by_cases sink : .inr none ∈ S
      · refine le_trans ?_ (sum_nonneg fun e _ => hu e)
        rw [if_pos sink, ← sub_eq_add_neg, sub_nonpos]
        exact sum_le_sum fun i _ => by split_ifs <;> simp [ha]
      let T : Finset L := {i | ∀ j ∈ N i, .inr (some j) ∈ S}
      have hall := (h T).trans (sum_le_sum_of_subset_of_nonneg (t := {j | .inr (some j) ∈ S})
        (fun j hj => by obtain ⟨i, hi, hj⟩ := mem_biUnion.1 hj; simpa using (mem_filter.1 hi).2 j hj) fun j _ _ => hb j)
      simp only [T, sum_filter] at hall
      simp only [capacity, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, sink,
        not_false_iff, and_true, ite_false, add_zero]
      refine le_trans ?_ (add_le_add le_rfl hall)
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have nn : ∀ j ∈ univ, 0 ≤ if .inl i ∈ S ∧ .inr (some j) ∉ S then u (.inl (i, j)) else 0 := fun j _ => by
        split_ifs; exacts [hu _, le_rfl]
      have := sum_nonneg nn
      by_cases hi : .inl i ∈ S
      · by_cases all : ∀ j ∈ N i, .inr (some j) ∈ S
        · rw [if_pos hi, if_pos all]; exact le_add_of_nonneg_left this
        · rw [if_pos hi, if_neg all, add_zero]
          obtain ⟨j, hj, out⟩ : ∃ j ∈ N i, .inr (some j) ∉ S := by simpa using all
          exact le_trans (by simp [u, hi, hj, out]) (single_le_sum nn (mem_univ j))
      · rw [if_neg hi]; exact add_nonneg this (by split_ifs <;> simp [ha])
  simp only [netOut, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type] at hn
  refine ⟨fun i j => f (.inl (i, j)), fun i j => (hf _).1, fun i j n => le_antisymm ?_ (hf _).1, fun i => ?_, fun j => ?_⟩
  · simpa [u, n] using (hf (.inl (i, j))).2
  · simpa using hn (.inl i)
  · have : f (.inr j) = ∑ i, f (.inl (i, j)) := by simpa [sub_eq_zero] using hn (.inr j)
    exact this ▸ (hf (.inr j)).2
theorem exists_transport_of_defect (N : L → Finset R) {a : L → K} {b : R → K} {d : K} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h : ∀ S : Finset L, ∑ i ∈ S, a i ≤ ∑ j ∈ S.biUnion N, b j + d) :
    ∃ f : L → R → K, (∀ i j, 0 ≤ f i j) ∧ (∀ i j, j ∉ N i → f i j = 0) ∧ (∀ i, ∑ j, f i j ≤ a i) ∧ (∀ j, ∑ i, f i j ≤ b j) ∧
      ∑ i, a i - d ≤ ∑ i, ∑ j, f i j := by
  have hd : 0 ≤ d := by simpa using h ∅
  obtain ⟨f, h₁, h₂, h₃, h₄⟩ := exists_transport (fun i => insert none ((N i).image some)) (b := fun o => o.elim d b) ha
    (fun o => by cases o <;> simp [hd, hb]) fun S => by
      obtain rfl | ⟨i, hi⟩ := S.eq_empty_or_nonempty
      · simp
      rw [show (S.biUnion fun i => insert none ((N i).image some)) = insert none ((S.biUnion N).image some) by
        ext (_ | j) <;> simp; exact ⟨i, hi⟩, sum_insert (by simp), sum_image (by simp [Set.InjOn]), add_comm]
      exact h S
  simp only [Fintype.sum_option] at h₃
  refine ⟨fun i j => f i j, fun i j => h₁ i j, fun i j n => h₂ i j (by simpa), fun i => by linarith [h₃ i, h₁ i none],
    fun j => h₄ j, ?_⟩
  have : ∑ i, f i none ≤ d := h₄ none
  simp only [← h₃, sum_add_distrib]
  linarith
end Flow
end

-- MonotoneMatching/Removal/Covers.lean
section
namespace MonotoneMatching.Removal
open Finset Law
variable {X Y : Type} [Fintype X] [Fintype Y]
theorem exists_law_on_edges (μ : Law Y) (ν : Law X) (F : Y → X → Prop) {γ : ℝ} (pos : 0 < γ)
    (covers : ∀ (A₀ : Set X) (B₀ : Set Y), (∀ y x, F y x → x ∈ A₀ ∨ y ∈ B₀) → γ ≤ ν.pr (· ∈ A₀) + μ.pr (· ∈ B₀)) :
    ∃ Q : Law (Y × X), (∀ e ∈ Q.support, F e.1 e.2) ∧
      (∀ y, (Q.map Prod.fst).mass y ≤ γ⁻¹ * μ.mass y) ∧ ∀ x, (Q.map Prod.snd).mass x ≤ γ⁻¹ * ν.mass x := by
  classical
  let N (y : Y) : Finset X := {x | F y x}
  have hall (S : Finset Y) : ∑ y ∈ S, μ.mass y ≤ ∑ x ∈ S.biUnion N, ν.mass x + (1 - γ) := by
    have cover : γ ≤ ν.pr (· ∈ S.biUnion N) + μ.pr fun y => ¬y ∈ S :=
      covers {x | x ∈ S.biUnion N} {y | y ∉ S} fun y x edge =>
        (em (y ∈ S)).imp_left fun hy => mem_biUnion.2 ⟨y, hy, by simpa [N] using edge⟩
    rw [pr_not, pr_mem, pr_mem] at cover
    linarith
  obtain ⟨f, nonneg, onEdges, left, right, value⟩ := Flow.exists_transport_of_defect N μ.mass_nonneg ν.mass_nonneg hall
  rw [sum_mass, sub_sub_cancel] at value
  generalize total : ∑ y, ∑ x, f y x = s at value
  have hs := pos.trans_le value
  have scale {a b : ℝ} (hb : 0 ≤ b) (h : a ≤ b) : a / s ≤ γ⁻¹ * b := by
    rw [inv_mul_eq_div]
    gcongr
  refine ⟨ofMass (fun e => f e.1 e.2 / s) (fun e => div_nonneg (nonneg _ _) hs.le)
    (by rw [← sum_div, Fintype.sum_prod_type, total, div_self hs.ne']), fun e he => ?_, fun y => ?_, fun x => ?_⟩
  · by_contra no
    exact mem_support.1 he (by rw [mass_ofMass, onEdges _ _ (by simpa [N] using no), zero_div])
  · refine le_of_eq_of_le ?_ (scale (μ.mass_nonneg y) (left y))
    rw [mass_map, pr_eq, ex_ofMass, Fintype.sum_prod_type, sum_comm, sum_div]
    simp
  · refine le_of_eq_of_le ?_ (scale (ν.mass_nonneg x) (right x))
    rw [mass_map, pr_eq, ex_ofMass, Fintype.sum_prod_type, sum_div]
    simp
end MonotoneMatching.Removal
end

-- Shared/Probability/Independence.lean
section
namespace Law
variable {Ω Ω' α β γ δ ι κ : Type*} {μ : Law Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
theorem Indep.ex_eq (h : μ.Indep X Y) (φ : α → β → ℝ) :
    (μ.ex fun ω => φ (X ω) (Y ω)) = μ.ex fun ω => μ.ex fun ω' => φ (X ω) (Y ω') :=
  congrArg (fun ρ : Law (α × β) => ρ.ex fun w => φ w.1 w.2) h
theorem Indep.ex_mul (h : μ.Indep X Y) (f : α → ℝ) (g : β → ℝ) :
    (μ.ex fun ω => f (X ω) * g (Y ω)) = (μ.ex fun ω => f (X ω)) * μ.ex fun ω => g (Y ω) := by
  simp only [h.ex_eq fun a b => f a * g b, ex_const_mul, ex_mul_const]
theorem Indep.pr_and (h : μ.Indep X Y) (E : α → Prop) (F : β → Prop) :
    (μ.pr fun ω => E (X ω) ∧ F (Y ω)) = (μ.pr fun ω => E (X ω)) * μ.pr fun ω => F (Y ω) :=
  (congrArg (fun ρ : Law (α × β) => ρ.pr fun w => E w.1 ∧ F w.2) h).trans (pr_prod_and _ _ E F)
theorem indep_iff : μ.Indep X Y ↔ ∀ a b, (μ.pr fun ω => X ω = a ∧ Y ω = b) = μ.pr (X · = a) * μ.pr (Y · = b) :=
  ⟨fun h a b => h.pr_and (· = a) (· = b), fun h => ext_mass fun w => by
    simp only [mass_prod, mass_map, ← h, Prod.ext_iff]⟩
theorem Indep.symm (h : μ.Indep X Y) : μ.Indep Y X :=
  (congrArg (fun ρ : Law (α × β) => ρ.map Prod.swap) h).trans (prod_map_swap _ _)
theorem Indep.comp (h : μ.Indep X Y) (f : α → γ) (g : β → δ) : μ.Indep (fun ω => f (X ω)) fun ω => g (Y ω) :=
  congrArg (fun ρ : Law (α × β) => ρ.map fun w => (f w.1, g w.2)) h
theorem indep_map_iff {ρ : Law Ω'} {f : Ω' → Ω} :
    (ρ.map f).Indep X Y ↔ ρ.Indep (fun ω => X (f ω)) fun ω => Y (f ω) := Iff.rfl
theorem indep_const (μ : Law Ω) (X : Ω → α) (b : β) : μ.Indep X fun _ => b := by
  rw [Indep, Law.map_const]
  rfl
theorem indep_fst_snd (μ : Law α) (ν : Law β) : (μ.prod ν).Indep Prod.fst Prod.snd := by
  rw [Indep, prod_map_fst, prod_map_snd]
  rfl
theorem indep_of_map_eq_prod {ν : Law α} {ρ : Law β} (h : (μ.map fun ω => (X ω, Y ω)) = ν.prod ρ) : μ.Indep X Y :=
  indep_map_iff.1 (h ▸ indep_fst_snd ν ρ : (μ.map fun ω => (X ω, Y ω)).Indep Prod.fst Prod.snd)
theorem Indep.map_cond (h : μ.Indep X Y) (F : β → Prop) : (μ.cond fun ω => F (Y ω)).map X = μ.map X := by
  rcases (μ.pr_nonneg fun ω => F (Y ω)).eq_or_lt with zero | pos
  · rw [cond_of_pr_eq_zero zero.symm]
  · exact ext_pr fun a => by rw [pr_map, pr_map, pr_cond pos, h.symm.pr_and F (· = a), mul_div_cancel_left₀ _ pos.ne']
theorem condIndep_iff : μ.CondIndep X Y Z ↔ ∀ a b z,
    (μ.pr fun ω => Z ω = z ∧ X ω = a ∧ Y ω = b) * μ.pr (Z · = z) =
      (μ.pr fun ω => Z ω = z ∧ X ω = a) * μ.pr fun ω => Z ω = z ∧ Y ω = b := by
  simp only [CondIndep, indep_iff, ← μ.pr_mul_pr_cond]
  constructor
  · intro h a b z
    rcases (μ.pr_nonneg (Z · = z)).eq_or_lt with zero | pos
    · simp [← zero]
    · rw [h z pos]; ring
  · intro h z pos a b
    exact mul_left_cancel₀ (mul_pos pos pos).ne' (by linear_combination h a b z)
theorem CondIndep.symm (h : μ.CondIndep X Y Z) : μ.CondIndep Y X Z := fun z pos => (h z pos).symm
theorem CondIndep.comp {α' β' : Type*} (h : μ.CondIndep X Y Z) (f : α → α') (g : β → β') :
    μ.CondIndep (fun ω => f (X ω)) (fun ω => g (Y ω)) Z := fun z pos => (h z pos).comp f g
variable {A B : ι → Type*} [Finite ι] {W : ∀ i, Ω → A i}
theorem mutuallyIndep_pi (ν : ∀ i, Law (A i)) : (pi ν).MutuallyIndep fun i x => x i := by
  simp only [MutuallyIndep, pi_map_apply]
  rfl
theorem mutuallyIndep_of_map_eq_pi {ν : ∀ i, Law (A i)} (h : (μ.map fun ω i => W i ω) = pi ν) : μ.MutuallyIndep W :=
  (h ▸ mutuallyIndep_pi ν : (μ.map fun ω i => W i ω).MutuallyIndep fun i x => x i)
theorem indep_pi_of_disjoint (ν : ∀ i, Law (A i)) (S : ι → Prop) {f : (∀ i, A i) → α} {g : (∀ i, A i) → β}
    (hf : ∀ x y, (∀ i, S i → x i = y i) → f x = f y) (hg : ∀ x y, (∀ i, ¬S i → x i = y i) → g x = g y) :
    (pi ν).Indep f g := by
  classical
  refine Indep.symm (ext' fun φ => ?_)
  conv_lhs => rw [← pi_resample ν S]
  simp only [ex_map, ex_bind, ex_prod]
  refine ex_congr _ fun x => ex_congr _ fun y => ?_
  rw [hf (fun i => if S i then y i else x i) y fun i hi => if_pos hi,
    hg (fun i => if S i then y i else x i) x fun i hi => if_neg hi]
theorem MutuallyIndep.ex_eq (h : μ.MutuallyIndep W) (φ : (∀ i, A i) → ℝ) :
    (μ.ex fun ω => φ fun i => W i ω) = (pi fun i => μ.map (W i)).ex φ := congrArg (fun ρ : Law _ => ρ.ex φ) h
theorem MutuallyIndep.pr_eq (h : μ.MutuallyIndep W) (E : (∀ i, A i) → Prop) :
    (μ.pr fun ω => E fun i => W i ω) = (pi fun i => μ.map (W i)).pr E := congrArg (fun ρ : Law _ => ρ.pr E) h
theorem MutuallyIndep.comp (h : μ.MutuallyIndep W) (f : ∀ i, A i → B i) : μ.MutuallyIndep fun i ω => f i (W i ω) :=
  (congrArg (fun ρ : Law (∀ i, A i) => ρ.map fun x i => f i (x i)) h).trans (pi_map _ f).symm
theorem MutuallyIndep.precomp [Finite κ] (h : μ.MutuallyIndep W) {e : κ → ι} (he : Function.Injective e) :
    μ.MutuallyIndep fun k => W (e k) :=
  (congrArg (fun ρ : Law (∀ i, A i) => ρ.map fun x k => x (e k)) h).trans (pi_map_comp _ he)
theorem MutuallyIndep.ex_prod (h : μ.MutuallyIndep W) (S : Finset ι) (φ : ∀ i, A i → ℝ) :
    (μ.ex fun ω => ∏ i ∈ S, φ i (W i ω)) = ∏ i ∈ S, μ.ex fun ω => φ i (W i ω) :=
  (h.ex_eq fun x => ∏ i ∈ S, φ i (x i)).trans (ex_pi_prod_finset _ S φ)
theorem MutuallyIndep.pr_forall_mem (h : μ.MutuallyIndep W) (S : Finset ι) (E : ∀ i, A i → Prop) :
    (μ.pr fun ω => ∀ i ∈ S, E i (W i ω)) = ∏ i ∈ S, μ.pr fun ω => E i (W i ω) :=
  (h.pr_eq fun x => ∀ i ∈ S, E i (x i)).trans (pr_pi_forall_mem _ S E)
theorem MutuallyIndep.indep (h : μ.MutuallyIndep W) {i j : ι} (ne : i ≠ j) : μ.Indep (W i) (W j) := by
  have := indep_pi_of_disjoint (fun i => μ.map (W i)) (· = i) (f := fun x => x i) (g := fun x => x j)
    (fun _ _ e => e i rfl) fun _ _ e => e j ne.symm
  rw [← h] at this
  exact this
omit [Finite ι] in
theorem KWiseUniform.mono [Finite α] [Nonempty α] {ν : Law (ι → α)} {k l : ℕ} (h : ν.KWiseUniform k) (le : l ≤ k) :
    ν.KWiseUniform l := fun S hS => h S (hS.trans le)
theorem kWiseUniform_unif [Finite α] [Nonempty α] (k : ℕ) : (unif (ι → α)).KWiseUniform k := fun S _ => by
  rw [unif_fun, unif_fun]
  exact pi_map_comp _ Subtype.val_injective
theorem KWiseUniform.map_eq_law [Finite α] [Nonempty α] {ν : Law (ι → α)} {k : ℕ} (h : ν.KWiseUniform k) {S : Finset ι}
    (hS : S.card ≤ k) {f : (ι → α) → β} (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) : ν.map f = law f := by
  classical
  let g (y : S → α) : β := f fun i => if hi : i ∈ S then y ⟨i, hi⟩ else Classical.arbitrary α
  rw [show f = fun x => g fun i => x i from funext fun x => hf _ _ fun i hi => by simp [hi]]
  exact congrArg (fun ρ : Law (S → α) => ρ.map g) ((h S hS).trans (kWiseUniform_unif k S hS).symm)
end Law
end

-- MonotoneMatching/Removal/Halfway.lean
section
namespace MonotoneMatching.Removal
open Finset Law Real
variable {X Y Z : Type} {μ : Law Y} {C : Y → Law X} {T : Y → X → Law Z} {α β ζ : ℝ}
structure IsHalfway (μ : Law Y) (C : Y → Law X) (T : Y → X → Law Z) (α β ζ : ℝ) : Prop where
  indep : ∀ z, ∃ (a : Y → ℝ) (b : X → ℝ), ∀ y x, μ.mass y * (C y).mass x * (T y x).mass z = a y * b x
  given_x : ∃ D, IsReverse μ C D ∧ ∀ x, Contracts (D x) (fun y => T y x) α ζ
  given_y : ∀ y, Contracts (C y) (T y) β 0
section
variable {V : Type} [Fintype V] {X Y Z : V → Type} {μ : ∀ u, Law (Y u)} {C : ∀ u, Y u → Law (X u)}
    {T : ∀ u, Y u → X u → Law (Z u)}
theorem halfProdFactor (h : ∀ u, IsHalfway (μ u) (C u) (T u) α β ζ) (z : ∀ u, Z u) :
    ∃ (a : (∀ u, Y u) → ℝ) (b : (∀ u, X u) → ℝ), ∀ y x, (Law.pi μ).mass y *
      (Law.pi fun u => C u (y u)).mass x * (Law.pi fun u => T u (y u) (x u)).mass z = a y * b x := by
  choose a b factors using fun u => (h u).indep (z u)
  refine ⟨fun y => ∏ u, a u (y u), fun x => ∏ u, b u (x u), fun y x => ?_⟩
  rw [mass_pi, mass_pi, mass_pi, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun u _ => factors u (y u) (x u)
theorem halfProdX (h : ∀ u, IsHalfway (μ u) (C u) (T u) α β ζ) :
    ∃ D, IsReverse (Law.pi μ) (fun y => Law.pi fun u => C u (y u)) D ∧
      ∀ x, Contracts (D x) (fun y => Law.pi fun u => T u (y u) (x u)) α (Fintype.card V * ζ) := by
  choose D rev con using fun u => (h u).given_x
  refine ⟨fun x => Law.pi fun u => D u (x u), IsReverse.pi (μ := μ) (C := C) (D := D) rev, fun x => ?_⟩
  exact Contracts.pi (X := Y) (Z := Z) (P := fun u => D u (x u)) (T := fun u y => T u y (x u))
    (η := α) (ζ := ζ) (fun u => con u (x u))
theorem halfProdY (h : ∀ u, IsHalfway (μ u) (C u) (T u) α β ζ) (y : ∀ u, Y u) :
    Contracts (Law.pi fun u => C u (y u)) (fun x => Law.pi fun u => T u (y u) (x u)) β 0 := by
  have hh := Contracts.pi (X := X) (Z := Z) (P := fun u => C u (y u)) (T := fun u => T u (y u))
    (η := β) (ζ := 0) (fun u => (h u).given_y (y u))
  rw [mul_zero] at hh
  exact hh
theorem IsHalfway.pi (h : ∀ u, IsHalfway (μ u) (C u) (T u) α β ζ) :
    IsHalfway (.pi μ) (fun y => .pi fun u => C u (y u)) (fun y x => .pi fun u => T u (y u) (x u)) α β (Fintype.card V * ζ) :=
  ⟨halfProdFactor h, halfProdX h, halfProdY h⟩
end










theorem IsHalfway.condIndep [Fintype X] [Fintype Y] (h : IsHalfway μ C T α β ζ) :
    (joint (joint μ C) fun e => T e.1 e.2).CondIndep (·.1.1) (·.1.2) (·.2) := by
  classical
  refine condIndep_iff.2 fun y₀ x₀ z => ?_
  obtain ⟨a, b, factors⟩ := h.indep z
  have rectangle (B : Finset Y) (A : Finset X) :
      ((joint (joint μ C) fun e => T e.1 e.2).pr fun ω => ω.2 = z ∧ ω.1.1 ∈ B ∧ ω.1.2 ∈ A) = (∑ y ∈ B, a y) * ∑ x ∈ A, b x := by
    rw [pr_congr _ (F := (· ∈ (B ×ˢ A) ×ˢ ({z} : Finset Z))) fun ω => by simp only [mem_product, mem_singleton, and_comm],
      pr_mem, sum_mul_sum]
    simp only [sum_product, sum_singleton, mass_joint, factors]
  have both := rectangle {y₀} {x₀}
  have neither := rectangle univ univ
  have left := rectangle {y₀} univ
  have right := rectangle univ {x₀}
  simp only [mem_singleton, mem_univ, and_true, true_and] at both neither left right
  rw [both, neither, left, right]
  ring
theorem exists_resampled {Ω : Type} {Q R : Law Ω} {y : Ω → Y} {x : Ω → X} {z : Ω → Z} (indep : R.CondIndep y x z)
    (sub : Q.support ⊆ R.support) :
    ∃ Q' : Law (Y × X), Q'.IsCoupling (Q.map y) (Q.map x) ∧ KLAtMost Q' (R.map fun ω => (y ω, x ω))
      (klDiv (Q.map fun ω => (z ω, y ω)) (R.map fun ω => (z ω, y ω)) +
        klDiv (Q.map fun ω => (z ω, x ω)) (R.map fun ω => (z ω, x ω))) := by
  let given (Q : Law Ω) (c : Z) : Law (Y × X) := ((Q.cond (z · = c)).map y).prod ((Q.cond (z · = c)).map x)
  refine ⟨(Q.map z).bind (given Q), ⟨?_, ?_⟩, ?_⟩
  · rw [bind_map, Law.bind_congr _ fun c => prod_map_fst _ _, ← bind_map, map_bind_cond]
  · rw [bind_map, Law.bind_congr _ fun c => prod_map_snd _ _, ← bind_map, map_bind_cond]
  have unchanged : (R.map z).bind (given R) = R.map fun ω => (y ω, x ω) := by
    rw [← (R.map z).bind_congr_support (g := given R) fun c hc => indep c (mass_pos hc), ← bind_map, map_bind_cond]
  have subGiven (c) (hc : c ∈ (Q.map z).support) := support_cond_mono sub (E := (z · = c)) (mass_pos hc)
  have bound := KLAtMost.bind (f := given Q) (g := given R) ⟨support_map_mono sub z, le_rfl⟩ fun c hc =>
    KLAtMost.prod ⟨support_map_mono (subGiven c hc) y, le_rfl⟩ ⟨support_map_mono (subGiven c hc) x, le_rfl⟩
  refine unchanged ▸ bound.mono ?_
  rw [klDiv_map_pair sub z y, klDiv_map_pair sub z x, ex_add]
  linarith [klDiv_nonneg (support_map_mono sub z)]
theorem klDiv_with_end_le (h : ∀ y, Contracts (C y) (T y) β ζ) (hβ : 0 ≤ β) {Q : Law (Y × X)}
    (sub : Q.support ⊆ (joint μ C).support) :
    klDiv (Q.bind fun e => (T e.1 e.2).map fun z => (z, e.1)) ((joint μ C).bind fun e => (T e.1 e.2).map fun z => (z, e.1)) ≤
      klDiv (Q.map Prod.fst) μ + β * klDiv Q (joint μ C) + ζ := by
  obtain ⟨μ', C', rfl⟩ := exists_eq_joint Q
  obtain ⟨subFirst, subSecond⟩ := support_joint_subset sub
  have bound := KLAtMost.bind ⟨subFirst, le_rfl⟩ fun y hy =>
    KLAtMost.map ⟨support_bind_mono (subSecond y hy) fun _ _ => subset_rfl, h y _ (subSecond y hy)⟩ fun z => (z, y)
  refine bound.2.trans ?_
  rw [joint_map_fst, klDiv_joint sub, ex_add, ex_const, ex_const_mul]
  linarith [mul_nonneg hβ (klDiv_nonneg subFirst)]
theorem IsHalfway.resample [Fintype X] [Fintype Y] (h : IsHalfway μ C T α β ζ) (hα : 0 ≤ α) (hβ : 0 ≤ β) {μ' : Law Y} {ν' : Law X}
    {Q : Law (Y × X)} (coupling : Q.IsCoupling μ' ν') (sub : Q.support ⊆ (joint μ C).support) :
    ∃ Q' : Law (Y × X), Q'.IsCoupling μ' ν' ∧
      KLAtMost Q' (joint μ C) (klDiv μ' μ + klDiv ν' (μ.bind C) + ζ + (α + β) * klDiv Q (joint μ C)) := by
  obtain ⟨rfl, rfl⟩ := coupling
  obtain ⟨Q', coupling, close⟩ := exists_resampled (Q := joint Q fun e => T e.1 e.2) h.condIndep
    (support_bind_mono sub fun _ _ => subset_rfl)
  rw [show Law.map _ (fun ω : (Y × X) × Z => (ω.1.1, ω.1.2)) = _ from joint_map_fst (joint μ C) _] at close
  refine ⟨Q', by simpa [joint, Law.bind_pure_comp] using coupling, close.mono ?_⟩
  obtain ⟨D, reverse, contracts⟩ := h.given_x
  have withY := klDiv_with_end_le h.given_y hβ sub
  have withX := klDiv_with_end_le (μ := μ.bind C) contracts hα (reverse ▸ support_map_mono sub Prod.swap)
  rw [reverse, klDiv_map_of_injective _ _ Prod.swap_injective, show (Q.map Prod.swap).map Prod.fst = Q.map Prod.snd from rfl]
    at withX
  exact (add_le_add withY withX).trans_eq (by ring)
theorem neg_log_pr_le_klDiv {Ω : Type} {Q R : Law Ω} (sub : Q.support ⊆ R.support) {E : Ω → Prop}
    (certain : ∀ ω ∈ Q.support, E ω) : -log (R.pr E) ≤ klDiv Q R := by
  classical
  have bound := ex_log_le_klDiv_add_log sub (u := fun ω => if E ω then 1 else 0) (fun ω => by split <;> norm_num)
    fun ω hω => by simp [certain ω hω]
  rw [Q.ex_congr_support (ψ := fun _ => 0) fun ω hω => by simp [certain ω hω], ex_const, ← pr_eq] at bound
  linarith
theorem mul_le_of_shrinking {S : Set ℝ} {a c s : ℝ} (nonempty : S.Nonempty) (lower : ∀ d ∈ S, a ≤ d) (hs : s ≤ 1)
    (shrink : ∀ d ∈ S, ∃ d' ∈ S, d' ≤ c + s * d) : (1 - s) * a ≤ c := by
  refine (mul_le_mul_of_nonneg_left (le_csInf nonempty lower) (sub_nonneg.2 hs)).trans (not_lt.1 fun large => ?_)
  obtain ⟨d, hd, near⟩ := exists_lt_of_csInf_lt nonempty (lt_add_of_pos_right _ (sub_pos.2 large))
  obtain ⟨d', hd', small⟩ := shrink d hd
  linarith [csInf_le ⟨a, lower⟩ hd', mul_le_mul_of_nonneg_left (csInf_le ⟨a, lower⟩ hd) (sub_nonneg.2 hs)]
theorem IsHalfway.neg_log_pr_le [Fintype X] [Fintype Y] (h : IsHalfway μ C T α β ζ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1)
    {A : Set X} {B : Set Y} {Q : Law (Y × X)} (sub : Q.support ⊆ (joint μ C).support)
    (inside : ∀ e ∈ Q.support, e.2 ∈ A ∧ e.1 ∈ B) :
    (1 - (α + β)) * -log ((joint μ C).pr fun e => e.2 ∈ A ∧ e.1 ∈ B) ≤
      klDiv (Q.map Prod.fst) μ + klDiv (Q.map Prod.snd) (μ.bind C) + ζ := by
  refine mul_le_of_shrinking
    (S := (klDiv · (joint μ C)) '' {Q' | Q'.IsCoupling (Q.map Prod.fst) (Q.map Prod.snd) ∧ Q'.support ⊆ (joint μ C).support})
    ⟨_, Q, ⟨⟨rfl, rfl⟩, sub⟩, rfl⟩ ?_ hαβ ?_
  · 
    rintro _ ⟨Q', ⟨coupling, sub'⟩, rfl⟩
    refine neg_log_pr_le_klDiv sub' fun e he => ?_
    obtain ⟨e₁, mem₁, same₁⟩ := mem_support_map.1 (coupling.1 ▸ mem_support_map.2 ⟨e, he, rfl⟩)
    obtain ⟨e₂, mem₂, same₂⟩ := mem_support_map.1 (coupling.2 ▸ mem_support_map.2 ⟨e, he, rfl⟩)
    exact ⟨same₂ ▸ (inside e₂ mem₂).1, same₁ ▸ (inside e₁ mem₁).2⟩
  · rintro _ ⟨Q', ⟨coupling, sub'⟩, rfl⟩
    obtain ⟨Q'', coupling'', close⟩ := h.resample hα hβ coupling sub'
    exact ⟨_, ⟨Q'', ⟨coupling'', close.1⟩, rfl⟩, close.2⟩
theorem IsHalfway.hasRemoval [Finite X] [Finite Y] (h : IsHalfway μ C T α β ζ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) :
    HasRemoval μ C (exp (ζ / 2)) ((1 - (α + β)) / 2) := by
  intro A B
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let F (y : Y) (x : X) : Prop := (y, x) ∈ (joint μ C).support ∧ x ∈ A ∧ y ∈ B
  obtain ⟨⟨A₀, B₀⟩, covers, lightest⟩ := Set.exists_min_image {S : Set X × Set Y | ∀ y x, F y x → x ∈ S.1 ∨ y ∈ S.2}
    (fun S => (μ.bind C).pr (· ∈ S.1) + μ.pr (· ∈ S.2)) (Set.toFinite _) ⟨(A, B), fun _ _ edge => .inl edge.2.1⟩
  refine ⟨A₀, B₀, fun y hy x hx inA inB => covers y x ⟨mem_support_joint.2 ⟨hy, hx⟩, inA, inB⟩, ?_⟩
  show _ ≤ _ * ((joint μ C).pr fun e => e.2 ∈ A ∧ e.1 ∈ B) ^ _
  dsimp only at lightest
  generalize (μ.bind C).pr (· ∈ A₀) + μ.pr (· ∈ B₀) = γ at lightest ⊢
  obtain trivial | pos := le_or_gt γ 0
  · exact trivial.trans (mul_nonneg (exp_pos _).le (rpow_nonneg (pr_nonneg _ _) _))
  obtain ⟨Q, onEdges, left, right⟩ := exists_law_on_edges μ (μ.bind C) F pos fun A₁ B₁ => lightest (A₁, B₁)
  have bound := h.neg_log_pr_le hα hβ hαβ (fun e he => (onEdges e he).1) fun e he => (onEdges e he).2
  obtain ⟨e, he⟩ := Q.support_nonempty
  rw [rpow_def_of_pos (pr_pos_iff.2 ⟨e, onEdges e he⟩), ← exp_add, ← log_le_iff_le_exp pos]
  linarith [klDiv_le_log_of_mass_le left, klDiv_le_log_of_mass_le right, log_inv γ]
end MonotoneMatching.Removal
end

-- Shared/Probability/PMF.lean
section
namespace Law
variable {α β : Type*}
def toPMF (μ : Law α) : PMF α :=
  PMF.ofFinset (fun a => ENNReal.ofReal (μ.mass a)) μ.support
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => μ.mass_nonneg a, sum_support_mass, ENNReal.ofReal_one])
    fun a ha => by rw [mass_eq_zero ha, ENNReal.ofReal_zero]
@[simp] theorem toPMF_apply (μ : Law α) (a : α) : μ.toPMF a = ENNReal.ofReal (μ.mass a) := rfl
@[simp] theorem support_toPMF (μ : Law α) : μ.toPMF.support = μ.support := by
  ext a
  simp [mem_support_iff_pos]
theorem toPMF_injective : Function.Injective (toPMF : Law α → PMF α) := fun μ ν h =>
  ext_mass fun a => (ENNReal.ofReal_eq_ofReal_iff (μ.mass_nonneg a) (ν.mass_nonneg a)).1 (DFunLike.congr_fun h a)
theorem exists_toPMF_eq (p : PMF α) (h : p.support.Finite) : ∃ μ : Law α, μ.toPMF = p := by
  classical
  have outside (a : α) (ha : a ∉ h.toFinset) : p a = 0 := by simpa using ha
  have total : ∑ a ∈ h.toFinset, p a = 1 := (tsum_eq_sum outside).symm.trans p.tsum_coe
  refine ⟨ofFinset h.toFinset (fun a => (p a).toReal) (fun _ _ => ENNReal.toReal_nonneg)
    (by rw [← ENNReal.toReal_sum fun a _ => p.apply_ne_top a, total, ENNReal.toReal_one]), PMF.ext fun a => ?_⟩
  rw [toPMF_apply, mass_ofFinset]
  split_ifs with ha
  · exact ENNReal.ofReal_toReal (p.apply_ne_top a)
  · rw [outside a ha, ENNReal.ofReal_zero]
def equivPMF : Law α ≃ {p : PMF α // p.support.Finite} :=
  .ofBijective (fun μ => ⟨μ.toPMF, by simp⟩)
    ⟨fun _ _ h => toPMF_injective (congrArg Subtype.val h), fun p => (exists_toPMF_eq p.1 p.2).imp fun _ => Subtype.ext⟩
theorem ofReal_ex (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) :
    ENNReal.ofReal (μ.ex φ) = ∑' a, μ.toPMF a * ENNReal.ofReal (φ a) := by
  rw [tsum_eq_sum (s := μ.support) fun a ha => by simp [mass_eq_zero ha], ex_eq_sum_support,
    ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (μ.mass_nonneg a) (h a)]
  exact Finset.sum_congr rfl fun a _ => ENNReal.ofReal_mul (μ.mass_nonneg a)
theorem toPMF_toOuterMeasure (μ : Law α) (s : Set α) : μ.toPMF.toOuterMeasure s = ENNReal.ofReal (μ.pr (· ∈ s)) := by
  rw [PMF.toOuterMeasure_apply, pr, μ.ofReal_ex fun a => by split_ifs <;> norm_num]
  exact tsum_congr fun a => by by_cases h : a ∈ s <;> simp [h]
@[simp] theorem toPMF_pure (a : α) : (Law.pure a).toPMF = PMF.pure a := by
  classical
  ext b
  by_cases h : b = a <;> simp [mass_pure, h, @eq_comm _ a b]
@[simp] theorem toPMF_bind (μ : Law α) (f : α → Law β) : (μ.bind f).toPMF = μ.toPMF.bind fun a => (f a).toPMF :=
  PMF.ext fun b => μ.ofReal_ex fun a => (f a).mass_nonneg b
@[simp] theorem toPMF_map (μ : Law α) (f : α → β) : (μ.map f).toPMF = μ.toPMF.map f := by
  simp only [map, toPMF_bind, toPMF_pure]
  rfl
@[simp] theorem toPMF_unif [Fintype α] [Nonempty α] : (unif α).toPMF = PMF.uniformOfFintype α := PMF.ext fun a => by
  rw [toPMF_apply, mass_unif, PMF.uniformOfFintype_apply, one_div,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]
variable [MeasurableSpace α] [MeasurableSingletonClass α]
theorem toPMF_toMeasure_real (μ : Law α) (s : Set α) : μ.toPMF.toMeasure.real s = μ.pr (· ∈ s) := by
  rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure, toPMF_toOuterMeasure,
    ENNReal.toReal_ofReal (μ.pr_nonneg _)]
theorem integral_toPMF (μ : Law α) (φ : α → ℝ) : ∫ a, φ a ∂μ.toPMF.toMeasure = μ.ex φ := by
  have integrable : MeasureTheory.Integrable φ μ.toPMF.toMeasure := by
    rw [← PMF.restrict_toMeasure_support, support_toPMF]
    exact MeasureTheory.IntegrableOn.finset
  rw [PMF.integral_eq_tsum _ _ integrable, tsum_eq_sum (s := μ.support) fun a ha => by simp [mass_eq_zero ha],
    ex_eq_sum_support]
  simp only [toPMF_apply, ENNReal.toReal_ofReal (μ.mass_nonneg _), smul_eq_mul]
end Law
end

-- Shared/LinearAlgebra/Estimates.lean
section
open Finset Filter Topology
namespace Real
variable {x y : ℝ} {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
theorem tendsto_sum_range_exp (x : ℝ) :
    Tendsto (fun n => ∑ i ∈ range n, x ^ i / i.factorial) atTop (𝓝 (exp x)) := by
  rw [exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat
theorem exp_le_quadratic_of_nonpos (hx : x ≤ 0) : exp x ≤ 1 + x + x ^ 2 / 2 := by
  have h := quadratic_le_exp_of_nonneg (neg_nonneg.2 hx)
  have h0 : 0 ≤ 1 + x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x + 1)]
  refine le_of_mul_le_mul_right ?_ (exp_pos (-x))
  rw [← exp_add, add_neg_cancel, exp_zero]
  linarith [mul_le_mul_of_nonneg_left h h0, sq_nonneg (x ^ 2)]
theorem exp_le_one_add_add_sq (hx : x ≤ 1) : exp x ≤ 1 + x + x ^ 2 := by
  rcases le_total x 0 with h | h
  · linarith [exp_le_quadratic_of_nonpos h, sq_nonneg x]
  · linarith [(abs_le.1 (abs_exp_sub_one_sub_id_le (x := x) (by rwa [abs_of_nonneg h]))).2]
theorem exp_le_one_add_two_mul (h0 : 0 ≤ x) (h1 : x ≤ 1) : exp x ≤ 1 + 2 * x := by
  linarith [exp_le_one_add_add_sq h1, mul_le_mul_of_nonneg_left h1 h0]
theorem exp_neg_le_one_sub_half (h0 : 0 ≤ x) (h1 : x ≤ 1) : exp (-x) ≤ 1 - x / 2 := by
  linarith [exp_le_quadratic_of_nonpos (neg_nonpos.2 h0), mul_le_mul_of_nonneg_left h1 h0]
theorem exp_neg_le_inv_one_add (hx : -1 < x) : exp (-x) ≤ (1 + x)⁻¹ := by
  rw [exp_neg]; exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp x])
theorem exp_le_one_add_add_sq_div (h0 : 0 ≤ x) (h3 : x < 3) : exp x ≤ 1 + x + x ^ 2 / (2 * (1 - x / 3)) := by
  have hc : 0 < 1 - x / 3 := by linarith
  have key (n : ℕ) : (∑ i ∈ range (n + 2), x ^ i / i.factorial - (1 + x)) * (1 - x / 3) +
      x ^ (n + 2) / (n + 2).factorial ≤ x ^ 2 / 2 := by
    induction n with
    | zero => norm_num [sum_range_succ]
    | succ n ih =>
      have : x ^ (n + 2 + 1) / (n + 2 + 1).factorial ≤ x ^ (n + 2) / (n + 2).factorial * (x / 3) := by
        rw [Nat.factorial_succ (n + 2), Nat.cast_mul, pow_succ x (n + 2), mul_comm ((n + 2 + 1 : ℕ) : ℝ),
          ← div_mul_div_comm]
        gcongr
        exact_mod_cast Nat.le_add_left 3 n
      rw [show n + 1 + 2 = n + 2 + 1 from rfl, sum_range_succ _ (n + 2)]
      linarith
  refine le_of_tendsto (tendsto_sum_range_exp x) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : 0 ≤ x ^ (n + 2) / (n + 2).factorial := by positivity
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith [key n]
theorem exp_sub_exp_le (x y : ℝ) : exp y - exp x ≤ (y - x) * exp y := by
  have := mul_le_mul_of_nonneg_right (add_one_le_exp (x - y)) (exp_pos y).le
  rw [← exp_add, sub_add_cancel] at this
  linarith
theorem one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ cosh x := by
  have h := pow_le_pow_left₀ (by positivity) ((self_le_sinh_iff (x := |x| / 2)).2 (by positivity)) 2
  rw [← cosh_abs, show |x| = 2 * (|x| / 2) by ring, cosh_two_mul, cosh_sq, ← sq_abs x]
  linarith
theorem log_one_add_le (hx : -1 < x) : log (1 + x) ≤ x := by
  linarith [log_le_sub_one_of_pos (x := 1 + x) (by linarith)]
theorem log_one_sub_le (hx : x < 1) : log (1 - x) ≤ -x := by
  linarith [log_le_sub_one_of_pos (x := 1 - x) (by linarith)]
theorem log_sub_log_le (hx : 0 < x) (hy : 0 < y) : log y - log x ≤ (y - x) / x := by
  rw [← log_div hy.ne' hx.ne', sub_div, div_self hx.ne']; exact log_le_sub_one_of_pos (div_pos hy hx)
theorem le_log_sub_log (hx : 0 < x) (hy : 0 < y) : (y - x) / y ≤ log y - log x := by
  have := log_sub_log_le hy hx
  rw [← neg_sub y x, neg_div] at this
  linarith
theorem div_one_add_le_log_one_add (hx : -1 < x) : x / (1 + x) ≤ log (1 + x) := by
  simpa using le_log_sub_log (y := 1 + x) one_pos (by linarith)
theorem sub_sq_div_two_le_log_one_add (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ log (1 + x) :=
  ((le_div_iff₀ (by linarith)).2 (by linarith [pow_nonneg hx 3])).trans (le_log_one_add_of_nonneg hx)
theorem log_le_sub_inv_div_two (hx : 1 ≤ x) : log x ≤ (x - x⁻¹) / 2 :=
  (self_le_sinh_iff.2 (log_nonneg hx)).trans (sinh_log (by linarith)).le
theorem sub_inv_div_two_le_log (h0 : 0 < x) (h1 : x ≤ 1) : (x - x⁻¹) / 2 ≤ log x := by
  have := log_le_sub_inv_div_two ((one_le_inv₀ h0).2 h1)
  rw [log_inv, inv_inv] at this
  linarith
theorem log_one_sub_le_neg_sub_sq_div_two (h0 : 0 ≤ x) (h1 : x < 1) : log (1 - x) ≤ -x - x ^ 2 / 2 := by
  have hx : 0 < 1 - x := by linarith
  have h2 : x + x ^ 2 / 2 < 2 := by nlinarith
  have : x + x ^ 2 / 2 ≤ log (1 / (1 - x)) := by
    rw [le_log_iff_exp_le (by positivity)]
    refine (exp_le_two_add_div_two_sub (by positivity) h2).trans ?_
    rw [div_le_div_iff₀ (by linarith) hx]
    linarith [pow_nonneg h0 3]
  rw [one_div, log_inv] at this
  linarith
theorem sub_sq_le_log_one_add (hx : -(1 / 2) ≤ x) : x - x ^ 2 ≤ log (1 + x) := by
  rcases le_total 0 x with h | h
  · linarith [sub_sq_div_two_le_log_one_add h, sq_nonneg x]
  · have h0 : 0 < 1 + x := by linarith
    have : (1 + x)⁻¹ ≤ 1 - x + 2 * x ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ h0]; linarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 hx)]
    linarith [sub_inv_div_two_le_log h0 (by linarith)]
theorem log_one_add_le_sub_sq_div_four (h0 : -1 < x) (h1 : x ≤ 1) : log (1 + x) ≤ x - x ^ 2 / 4 := by
  rcases le_total 0 x with h | h
  · have : 1 - x + x ^ 2 / 2 ≤ (1 + x)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (by linarith)]; linarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 h1)]
    linarith [log_le_sub_inv_div_two (x := 1 + x) (by linarith)]
  · have := log_one_sub_le_neg_sub_sq_div_two (x := -x) (by linarith) (by linarith)
    rw [sub_neg_eq_add] at this
    linarith [sq_nonneg x]
theorem abs_log_one_add_sub_self_le (hx : -(1 / 2) ≤ x) : |log (1 + x) - x| ≤ x ^ 2 :=
  abs_le.2 ⟨by linarith [sub_sq_le_log_one_add hx], by linarith [log_one_add_le (x := x) (by linarith), sq_nonneg x]⟩
theorem abs_log_one_add_le (hx : |x| ≤ 1 / 2) : |log (1 + x)| ≤ 2 * |x| := by
  have h := (abs_sub_abs_le_abs_sub _ _).trans (abs_log_one_add_sub_self_le (abs_le.1 hx).1)
  rw [← sq_abs x] at h
  linarith [mul_le_mul_of_nonneg_left hx (abs_nonneg x), abs_nonneg x]
theorem exp_neg_sub_sq_le_one_sub (hx : x ≤ 1 / 2) : exp (-x - x ^ 2) ≤ 1 - x := by
  rw [← le_log_iff_exp_le (by linarith), sub_eq_add_neg 1]
  linarith [sub_sq_le_log_one_add (x := -x) (by linarith)]
theorem exp_neg_two_mul_le_one_sub (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : exp (-(2 * x)) ≤ 1 - x :=
  (exp_le_exp.2 (by nlinarith)).trans (exp_neg_sub_sq_le_one_sub h1)
theorem exp_neg_div_le_one_sub (hx : x < 1) : exp (-(x / (1 - x))) ≤ 1 - x := by
  rw [← le_log_iff_exp_le (by linarith), ← neg_div, sub_eq_add_neg]
  exact div_one_add_le_log_one_add (by linarith)
theorem exp_half_le_one_add (h0 : 0 ≤ x) (h2 : x ≤ 2) : exp (x / 2) ≤ 1 + x := by
  rw [← le_log_iff_exp_le (by linarith)]
  exact ((le_div_iff₀ (by linarith)).2 (by nlinarith)).trans (le_log_one_add_of_nonneg h0)
theorem log_le_div_exp_one (hx : 0 ≤ x) : log x ≤ x / exp 1 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · exact (le_div_iff₀' (exp_pos 1)).2 (exp_one_mul_le_exp.trans (exp_log hx).le)
theorem log_le_sqrt (hx : 0 ≤ x) : log x ≤ √x := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  · have := two_mul_le_exp (x := log √x)
    rw [exp_log (sqrt_pos.2 h), log_sqrt hx] at this
    linarith
theorem log_pow_le_factorial_mul (hx : 1 ≤ x) (k : ℕ) : log x ^ k ≤ k.factorial * x :=
  (div_le_iff₀' (by positivity)).1 ((pow_div_factorial_le_exp _ (log_nonneg hx) k).trans (exp_log (by linarith)).le)
theorem le_of_le_mul_log_add {a b : ℝ} (ha : 0 < a) (hx : 0 < x) (h : x ≤ a * log x + b) :
    x ≤ 2 * a * log (2 * a) + 2 * b := by
  have := log_sub_log_le (x := 2 * a) (by positivity) hx
  rw [le_div_iff₀ (by positivity)] at this
  linarith
theorem prod_one_add_le_exp_sum_of_neg_one_le (s : Finset ι) (hf : ∀ i ∈ s, -1 ≤ f i) :
    ∏ i ∈ s, (1 + f i) ≤ exp (∑ i ∈ s, f i) := by
  rw [exp_sum]
  gcongr with i hi
  · exact fun i hi => by linarith [hf i hi]
  · linarith [add_one_le_exp (f i)]
theorem prod_one_sub_le_exp_neg_sum (s : Finset ι) (hf : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, (1 - f i) ≤ exp (-∑ i ∈ s, f i) := by
  simpa only [sum_neg_distrib, ← sub_eq_add_neg] using
    prod_one_add_le_exp_sum_of_neg_one_le (f := fun i => -f i) s fun i hi => neg_le_neg (hf i hi)
theorem exp_neg_two_mul_sum_le_prod_one_sub (s : Finset ι) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1 / 2) :
    exp (-(2 * ∑ i ∈ s, f i)) ≤ ∏ i ∈ s, (1 - f i) := by
  rw [mul_sum, ← sum_neg_distrib, exp_sum]
  gcongr with i hi
  exact exp_neg_two_mul_le_one_sub (h0 i hi) (h1 i hi)
theorem one_sub_sum_le_prod_one_sub (s : Finset ι) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [forall_mem_cons] at h0 h1
    rw [sum_cons, prod_cons]
    linarith [mul_le_mul_of_nonneg_left (ih h0.2 h1.2) (sub_nonneg.2 h1.1), mul_nonneg h0.1 (sum_nonneg h0.2)]
theorem one_add_sum_le_prod_one_add (s : Finset ι) (h0 : ∀ i ∈ s, 0 ≤ f i) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [forall_mem_cons] at h0
    rw [sum_cons, prod_cons]
    linarith [mul_le_mul_of_nonneg_left (ih h0.2) (add_nonneg zero_le_one h0.1), mul_nonneg h0.1 (sum_nonneg h0.2)]
theorem abs_prod_sub_prod_le_sum (s : Finset ι) (hf : ∀ i ∈ s, |f i| ≤ 1) (hg : ∀ i ∈ s, |g i| ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [forall_mem_cons] at hf hg
    have hG : |∏ i ∈ s, g i| ≤ 1 := by
      rw [abs_prod, ← prod_const_one (s := s)]; gcongr with i hi; exact hg.2 i hi
    rw [sum_cons, prod_cons, prod_cons, show ∀ u v : ℝ, f a * u - g a * v = (f a - g a) * v + f a * (u - v) from
      fun _ _ => by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_of_le_one_right (abs_nonneg _) hG
    · exact (mul_le_of_le_one_left (abs_nonneg _) hf.1).trans (ih hf.2 hg.2)
theorem one_add_rpow_le_exp_mul (hx : -1 ≤ x) (hy : 0 ≤ y) : (1 + x) ^ y ≤ exp (y * x) := by
  rw [mul_comm, exp_mul]; exact rpow_le_rpow (by linarith) (by linarith [add_one_le_exp x]) hy
theorem one_sub_rpow_le_exp_neg_mul (hx : x ≤ 1) (hy : 0 ≤ y) : (1 - x) ^ y ≤ exp (-(y * x)) := by
  rw [sub_eq_add_neg, ← mul_neg]; exact one_add_rpow_le_exp_mul (neg_le_neg hx) hy
theorem one_add_pow_le_exp_mul (hx : -1 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ exp (n * x) :=
  rpow_natCast (1 + x) n ▸ one_add_rpow_le_exp_mul hx n.cast_nonneg
theorem one_sub_pow_le_exp_neg_mul (hx : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ exp (-(n * x)) :=
  rpow_natCast (1 - x) n ▸ one_sub_rpow_le_exp_neg_mul hx n.cast_nonneg
theorem exp_neg_two_mul_le_one_sub_pow (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) (n : ℕ) : exp (-(2 * n * x)) ≤ (1 - x) ^ n := by
  rw [show -(2 * n * x) = n * -(2 * x) by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (exp_neg_two_mul_le_one_sub h0 h1) n
theorem exp_mul_div_two_le_one_add_pow (h0 : 0 ≤ x) (h2 : x ≤ 2) (n : ℕ) : exp (n * x / 2) ≤ (1 + x) ^ n := by
  rw [mul_div_assoc, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (exp_half_le_one_add h0 h2) n
theorem one_sub_mul_le_one_sub_pow (hx : x ≤ 2) (n : ℕ) : 1 - n * x ≤ (1 - x) ^ n := by
  simpa only [mul_neg, ← sub_eq_add_neg] using one_add_mul_le_pow (neg_le_neg hx) n
theorem one_sub_pow_le_inv (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ (1 + n * x)⁻¹ :=
  (one_sub_pow_le_exp_neg_mul h1 n).trans (exp_neg_le_inv_one_add (neg_one_lt_zero.trans_le (by positivity)))
theorem one_sub_pow_le_one_sub_half {n : ℕ} (h0 : 0 ≤ x) (h1 : n * x ≤ 1) : (1 - x) ^ n ≤ 1 - n * x / 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact (one_sub_pow_le_exp_neg_mul ((le_mul_of_one_le_left h0 (by exact_mod_cast hn)).trans h1) n).trans
      (exp_neg_le_one_sub_half (by positivity) h1)
theorem one_add_pow_le_one_add_two_mul {n : ℕ} (h0 : 0 ≤ x) (h1 : n * x ≤ 1) : (1 + x) ^ n ≤ 1 + 2 * (n * x) :=
  (one_add_pow_le_exp_mul (by linarith) n).trans (exp_le_one_add_two_mul (by positivity) h1)
theorem one_add_div_pow_le_exp (hx : 0 ≤ x) (n : ℕ) : (1 + x / n) ^ n ≤ exp x := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using hx
  · have := one_add_pow_le_exp_mul (x := x / n) (neg_one_lt_zero.le.trans (by positivity)) n
    rwa [mul_div_cancel₀ _ (by positivity)] at this
theorem exp_neg_one_le_one_sub_inv_pow (n : ℕ) : exp (-1) ≤ (1 - ((n : ℝ) + 1)⁻¹) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have h : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [show 1 - ((n : ℝ) + 1)⁻¹ = (1 + (n : ℝ)⁻¹)⁻¹ by field_simp; ring, inv_pow, exp_neg]
    exact inv_anti₀ (by positivity) one_add_inv_pow_le_exp
theorem pow_sub_pow_le_mul (h0 : 0 ≤ x) (h : x ≤ y) (n : ℕ) : y ^ n - x ^ n ≤ n * y ^ (n - 1) * (y - x) := by
  rw [← geom_sum₂_mul, ← geom_sum₂_self]
  have hy := h0.trans h
  exact mul_le_mul_of_nonneg_right (by gcongr) (sub_nonneg.2 h)
theorem mul_le_pow_sub_pow (h0 : 0 ≤ x) (h : x ≤ y) (n : ℕ) : n * x ^ (n - 1) * (y - x) ≤ y ^ n - x ^ n := by
  rw [← geom_sum₂_mul, ← geom_sum₂_self]
  exact mul_le_mul_of_nonneg_right (by gcongr) (sub_nonneg.2 h)
theorem abs_pow_sub_pow_le_mul (hx : |x| ≤ 1) (hy : |y| ≤ 1) (n : ℕ) : |x ^ n - y ^ n| ≤ n * |x - y| := by
  simpa using abs_prod_sub_prod_le_sum (f := fun _ => x) (g := fun _ => y) (range n) (fun _ _ => hx) fun _ _ => hy
theorem sqrt_pow (hx : 0 ≤ x) (n : ℕ) : √(x ^ n) = √x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, sqrt_mul' _ hx, ih, pow_succ]
theorem sqrt_add_le (x y : ℝ) : √(x + y) ≤ √x + √y := by
  have h (z : ℝ) : z ≤ √z ^ 2 := sq_sqrt' ▸ le_max_left z 0
  exact sqrt_le_iff.2 ⟨by positivity, by linarith [h x, h y, mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]⟩
theorem sqrt_sum_le (s : Finset ι) (f : ι → ℝ) : √(∑ i ∈ s, f i) ≤ ∑ i ∈ s, √(f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [sum_cons, sum_cons]; linarith [sqrt_add_le (f a) (∑ i ∈ s, f i)]
theorem abs_sqrt_sub_sqrt_le (x y : ℝ) : |√x - √y| ≤ √|x - y| := by
  have h (x y : ℝ) : √x - √y ≤ √|x - y| :=
    sub_le_iff_le_add.2 ((sqrt_le_sqrt (by linarith [le_abs_self (x - y)])).trans (sqrt_add_le _ _))
  exact abs_sub_le_iff.2 ⟨h x y, abs_sub_comm x y ▸ h y x⟩
theorem sqrt_mul_le_add_div_two (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x * y) ≤ (x + y) / 2 :=
  sqrt_le_iff.2 ⟨by positivity, by linarith [sq_nonneg (x - y)]⟩
theorem sqrt_add_sqrt_le (hx : 0 ≤ x) (hy : 0 ≤ y) : √x + √y ≤ √(2 * (x + y)) :=
  le_sqrt_of_sq_le (by linarith [sq_sqrt hx, sq_sqrt hy, sq_nonneg (√x - √y)])
theorem sqrt_sub_sqrt_le (hx : 0 < x) (hy : 0 ≤ y) : √y - √x ≤ (y - x) / (2 * √x) :=
  (le_div_iff₀ (by positivity)).2 (by linarith [sq_sqrt hx.le, sq_sqrt hy, sq_nonneg (√x - √y)])
theorem le_sqrt_sub_sqrt (hx : 0 ≤ x) (hy : 0 < y) : (y - x) / (2 * √y) ≤ √y - √x :=
  (div_le_iff₀ (by positivity)).2 (by linarith [sq_sqrt hx, sq_sqrt hy.le, sq_nonneg (√x - √y)])
theorem sqrt_one_sub_le (hx : x ≤ 2) : √(1 - x) ≤ 1 - x / 2 :=
  sqrt_le_iff.2 ⟨by linarith, by linarith [sq_nonneg x]⟩
end Real
end

-- Shared/Probability/Concentration/SubGaussian.lean
section
open Real
theorem Real.exp_mul_le_one_sub_add_mul_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (l : ℝ) :
    exp (l * x) ≤ 1 - x + x * exp l := by
  simpa [mul_comm] using convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ l) (sub_nonneg.2 h1) h0 (sub_add_cancel 1 x)
namespace Law
variable {α β ι : Type*} {A : ι → Type*} {μ : Law α} {X : α → ℝ} {v w t : ℝ}
theorem pr_ge_le_ex_exp (μ : Law α) (X : α → ℝ) {l : ℝ} (hl : 0 ≤ l) (t : ℝ) :
    (μ.pr fun a => t ≤ X a) ≤ (μ.ex fun a => exp (l * X a)) / exp (l * t) :=
  (μ.pr_mono fun _ h => exp_le_exp.2 (mul_le_mul_of_nonneg_left h hl)).trans
    (μ.pr_ge_le (fun _ => (exp_pos _).le) (exp_pos _))
theorem pr_ge_le_of_ex_exp_le {l c : ℝ} (hl : 0 ≤ l) (h : (μ.ex fun a => exp (l * X a)) ≤ exp c) (t : ℝ) :
    (μ.pr fun a => t ≤ X a) ≤ exp (c - l * t) :=
  (μ.pr_ge_le_ex_exp X hl t).trans ((div_le_div_of_nonneg_right h (exp_pos _).le).trans_eq (exp_sub _ _).symm)
theorem pr_le_le_of_ex_exp_le {l c : ℝ} (hl : l ≤ 0) (h : (μ.ex fun a => exp (l * X a)) ≤ exp c) (t : ℝ) :
    (μ.pr fun a => X a ≤ t) ≤ exp (c - l * t) := by
  simpa using pr_ge_le_of_ex_exp_le (μ := μ) (X := fun a => -X a) (c := c) (neg_nonneg.2 hl) (by simpa using h) (-t)
theorem ex_pi_exp_sum_le [Finite ι] {μ : ∀ i, Law (A i)} {S : Finset ι} {X : ∀ i, A i → ℝ} {l : ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ S, ((μ i).ex fun a => exp (l * X i a)) ≤ exp (c i)) :
    ((pi μ).ex fun x => exp (l * ∑ i ∈ S, X i (x i))) ≤ exp (∑ i ∈ S, c i) := by
  simp only [Finset.mul_sum, exp_sum]
  rw [ex_pi_prod_finset μ S fun i a => exp (l * X i a)]
  exact Finset.prod_le_prod (fun i _ => ex_nonneg _ _ fun _ => (exp_pos _).le) h
theorem ex_exp_le_coin (h : ∀ a ∈ μ.support, 0 ≤ X a ∧ X a ≤ 1) (l : ℝ) :
    (μ.ex fun a => exp (l * X a)) ≤ 1 - μ.ex X + μ.ex X * exp l :=
  (μ.ex_mono_support fun a ha => exp_mul_le_one_sub_add_mul_exp (h a ha).1 (h a ha).2 l).trans_eq
    (by rw [ex_add, ex_sub, ex_const, ex_mul_const])
def SubGaussian (μ : Law α) (X : α → ℝ) (v : ℝ) : Prop :=
  ∀ l : ℝ, (μ.ex fun a => exp (l * (X a - μ.ex X))) ≤ exp (v * l ^ 2 / 2)
theorem subGaussian_iff_hasSubgaussianMGF [MeasurableSpace α] [MeasurableSingletonClass α] {c : NNReal} :
    μ.SubGaussian X c ↔ ProbabilityTheory.HasSubgaussianMGF (fun a => X a - μ.ex X) c μ.toPMF.toMeasure := by
  refine ⟨fun h => ⟨fun l => .of_integral_ne_zero ?_, fun l => (μ.integral_toPMF _).trans_le (h l)⟩,
    fun h l => (μ.integral_toPMF _).ge.trans (h.mgf_le l)⟩
  rw [integral_toPMF]
  exact (μ.ex_pos fun _ => exp_pos _).ne'
theorem subGaussian_of_bounded {l u : ℝ} (h : ∀ a ∈ μ.support, l ≤ X a ∧ X a ≤ u) :
    μ.SubGaussian X ((u - l) ^ 2 / 4) := by
  let _ : MeasurableSpace α := ⊤
  have := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ.toPMF.toMeasure) (X := X) (a := l) (b := u)
    measurable_from_top.aemeasurable (by
      rw [MeasureTheory.ae_iff, PMF.toMeasure_apply_eq_toOuterMeasure, toPMF_toOuterMeasure, ENNReal.ofReal_eq_zero]
      exact (pr_eq_zero_iff.2 fun a ha outside => outside (h a ha)).le)
  rw [integral_toPMF, ← subGaussian_iff_hasSubgaussianMGF] at this
  norm_num [div_pow] at this
  exact this
theorem subGaussian_of_abs_le {c : ℝ} (h : ∀ a ∈ μ.support, |X a| ≤ c) : μ.SubGaussian X (c ^ 2) :=
  (by ring : (c - -c) ^ 2 / 4 = c ^ 2) ▸ subGaussian_of_bounded fun a ha => abs_le.1 (h a ha)
theorem subGaussian_of_sub_le {c : ℝ} (h : ∀ a ∈ μ.support, ∀ b ∈ μ.support, X a - X b ≤ c) :
    μ.SubGaussian X (c ^ 2 / 4) := by
  obtain ⟨b, hb, least⟩ := μ.support.exists_min_image X μ.support_nonempty
  simpa using subGaussian_of_bounded (l := X b) (u := X b + c) fun a ha => ⟨least a ha, by linarith [h a ha b hb]⟩
theorem pr_ge_le_of_forall_ex_exp_le (h : ∀ l, 0 ≤ l → (μ.ex fun a => exp (l * X a)) ≤ exp (v * l ^ 2 / 2)) (ht : 0 ≤ t) :
    (μ.pr fun a => t ≤ X a) ≤ exp (-(t ^ 2 / (2 * v))) := by
  rcases le_or_gt v 0 with hv | hv
  · exact (μ.pr_le_one _).trans (one_le_exp (neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith))))
  refine (pr_ge_le_of_ex_exp_le (div_nonneg ht hv.le) (h _ (div_nonneg ht hv.le)) t).trans_eq (congrArg exp ?_)
  field_simp
  ring
namespace SubGaussian
theorem mono (h : μ.SubGaussian X v) (le : v ≤ w) : μ.SubGaussian X w := fun l => (h l).trans (by gcongr)
theorem const_mul (h : μ.SubGaussian X v) (c : ℝ) : μ.SubGaussian (fun a => c * X a) (c ^ 2 * v) := fun l => by
  simp only [ex_const_mul, ← mul_sub, ← mul_assoc]
  exact (h (l * c)).trans_eq (congrArg exp (by ring))
theorem div_const (h : μ.SubGaussian X v) (c : ℝ) : μ.SubGaussian (fun a => X a / c) (v / c ^ 2) := by
  simpa only [inv_pow, inv_mul_eq_div] using h.const_mul c⁻¹
protected theorem neg (h : μ.SubGaussian X v) : μ.SubGaussian (fun a => -X a) v := by simpa using h.const_mul (-1)
theorem add_const (h : μ.SubGaussian X v) (c : ℝ) : μ.SubGaussian (fun a => X a + c) v := fun l => by
  simpa only [ex_add, ex_const, add_sub_add_right_eq_sub] using h l
theorem pi_sum [Finite ι] {μ : ∀ i, Law (A i)} {S : Finset ι} {X : ∀ i, A i → ℝ} {v : ι → ℝ}
    (h : ∀ i ∈ S, (μ i).SubGaussian (X i) (v i)) :
    (pi μ).SubGaussian (fun x => ∑ i ∈ S, X i (x i)) (∑ i ∈ S, v i) := fun l => by
  simp only [ex_pi_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]
  exact ex_pi_exp_sum_le (X := fun i a => X i a - (μ i).ex (X i)) fun i hi => h i hi l
theorem sum_of_indep [Finite ι] {S : Finset ι} {X : ι → α → ℝ} {v : ι → ℝ} (indep : μ.MutuallyIndep X)
    (h : ∀ i ∈ S, μ.SubGaussian (X i) (v i)) : μ.SubGaussian (fun a => ∑ i ∈ S, X i a) (∑ i ∈ S, v i) := by
  have := pi_sum (μ := fun i => μ.map (X i)) (X := fun _ x => x) h
  rwa [← show (μ.map fun a i => X i a) = _ from indep] at this
theorem upper (h : μ.SubGaussian X v) (ht : 0 ≤ t) : (μ.pr fun a => μ.ex X + t ≤ X a) ≤ exp (-(t ^ 2 / (2 * v))) :=
  (μ.pr_mono fun _ => le_sub_iff_add_le'.2).trans (pr_ge_le_of_forall_ex_exp_le (fun l _ => h l) ht)
theorem lower (h : μ.SubGaussian X v) (ht : 0 ≤ t) : (μ.pr fun a => X a ≤ μ.ex X - t) ≤ exp (-(t ^ 2 / (2 * v))) :=
  (μ.pr_mono fun a ha => by rw [ex_neg]; linarith).trans (h.neg.upper ht)
protected theorem abs (h : μ.SubGaussian X v) (ht : 0 ≤ t) :
    (μ.pr fun a => t ≤ |X a - μ.ex X|) ≤ 2 * exp (-(t ^ 2 / (2 * v))) :=
  (μ.pr_le_add fun a ha => (le_abs.1 ha).imp (fun h => by linarith) fun h => by linarith).trans
    ((add_le_add (h.upper ht) (h.lower ht)).trans_eq (two_mul _).symm)
end SubGaussian
end Law
theorem Real.one_sub_add_mul_exp_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : ℝ) :
    1 - p + p * exp h ≤ exp (p * h + h ^ 2 / 8) := by
  have bound := Law.subGaussian_of_bounded (μ := coin p) (X := fun b => if b then 1 else 0) (l := 0) (u := 1)
    (fun b _ => by cases b <;> simp) h
  simp only [ex_coin h0 h1, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero, add_zero, mul_sub, exp_sub,
    exp_zero] at bound
  rw [exp_add, ← div_le_iff₀' (exp_pos _), mul_comm p h]
  exact le_of_eq_of_le (by ring) (bound.trans_eq (congrArg exp (by ring)))
end

-- Shared/Probability/Divergence/Pinsker.lean
section
open Real Law
variable {α β : Type*} {μ ν : Law α} {c : ℝ}
theorem Law.SubGaussian.sq_ex_sub_le_klDiv {X : α → ℝ} {v : ℝ} (hX : ν.SubGaussian X v) (pos : 0 < v)
    (h : μ.support ⊆ ν.support) : (μ.ex X - ν.ex X) ^ 2 ≤ 2 * v * klDiv μ ν := by
  obtain ⟨l, hl⟩ : ∃ l, μ.ex X - ν.ex X = v * l := ⟨_, (mul_div_cancel₀ _ pos.ne').symm⟩
  have bound := ex_le_klDiv_add h (hX l)
  rw [ex_const_mul, ex_sub, ex_const, hl] at bound
  rw [hl]
  linarith [mul_le_mul_of_nonneg_left bound pos.le]
theorem two_mul_sq_ex_sub_le_klDiv (h : μ.support ⊆ ν.support) {φ : α → ℝ} (h0 : ∀ a, 0 ≤ φ a) (h1 : ∀ a, φ a ≤ 1) :
    2 * (μ.ex φ - ν.ex φ) ^ 2 ≤ klDiv μ ν := by
  have := (subGaussian_of_bounded (μ := ν) fun a _ => ⟨h0 a, h1 a⟩).sq_ex_sub_le_klDiv (by norm_num) h
  linarith
theorem sq_ex_sub_le_two_mul_klDiv (h : μ.support ⊆ ν.support) {φ : α → ℝ} (bound : ∀ a, |φ a| ≤ 1) :
    (μ.ex φ - ν.ex φ) ^ 2 ≤ 2 * klDiv μ ν := by
  simpa using (subGaussian_of_abs_le (μ := ν) fun a _ => bound a).sq_ex_sub_le_klDiv (by norm_num) h
theorem two_mul_sq_pr_sub_le_klDiv (h : μ.support ⊆ ν.support) (E : α → Prop) : 2 * (μ.pr E - ν.pr E) ^ 2 ≤ klDiv μ ν :=
  two_mul_sq_ex_sub_le_klDiv h (fun _ => by split_ifs <;> norm_num) fun _ => by split_ifs <;> norm_num
theorem pinsker (h : μ.support ⊆ ν.support) : 2 * statDist μ ν ^ 2 ≤ klDiv μ ν := by
  rw [statDist_eq_pr_sub_pr]
  exact two_mul_sq_pr_sub_le_klDiv h _
theorem statDist_le_sqrt_klDiv (h : μ.support ⊆ ν.support) : statDist μ ν ≤ √(klDiv μ ν / 2) :=
  le_sqrt_of_sq_le (by linarith [pinsker h])
theorem KLAtMost.close (h : KLAtMost μ ν c) : Close (√(c / 2)) μ ν :=
  statDist_le_iff.1 (le_sqrt_of_sq_le (by linarith [pinsker h.1, h.2]))
theorem ex_statDist_le_sqrt_ex_klDiv (μ : Law α) {f g : α → Law β}
    (h : ∀ a ∈ μ.support, (f a).support ⊆ (g a).support) :
    (μ.ex fun a => statDist (f a) (g a)) ≤ √((μ.ex fun a => klDiv (f a) (g a)) / 2) := by
  rw [← ex_div_const]
  exact le_sqrt_of_sq_le ((μ.ex_sq_le _).trans (μ.ex_mono_support fun a ha => by linarith [pinsker (h a ha)]))
theorem klDiv_eq_zero_iff (h : μ.support ⊆ ν.support) : klDiv μ ν = 0 ↔ μ = ν :=
  ⟨fun zero => close_zero_iff.1 (by simpa using KLAtMost.close ⟨h, zero.le⟩), fun e => e ▸ klDiv_self μ⟩
end

-- Shared/Probability/Divergence/Binary.lean
section
open Real Law
variable {α : Type*} {μ ν : Law α} {p q r : ℝ}
theorem klDiv_coin (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) : klDiv (coin p) (coin q) = binaryKL p q := by
  simp [klDiv_eq_sum, mass_coin p0 p1, mass_coin q0 q1, binaryKL]
theorem klAtMost_coin (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 < q) (q1 : q < 1) : KLAtMost (coin p) (coin q) (binaryKL p q) :=
  ⟨fun b _ => mem_support_iff_pos.2 (by rw [mass_coin q0.le q1.le]; split_ifs <;> linarith),
    (klDiv_coin p0 p1 q0.le q1.le).le⟩
theorem klAtMost_bernoulli (ι : Type*) [Fintype ι] (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 < q) (q1 : q < 1) :
    KLAtMost (bernoulliBits ι p) (bernoulliBits ι q) (Fintype.card ι * binaryKL p q) :=
  (KLAtMost.pi fun _ : ι => (klAtMost_coin p0 p1 q0 q1).map fun b => if b then (1 : ZMod 2) else 0).mono (by simp)
theorem binaryKL_pr_le_klDiv (h : μ.support ⊆ ν.support) (E : α → Prop) : binaryKL (μ.pr E) (ν.pr E) ≤ klDiv μ ν := by
  classical
  have := klDiv_map_le h fun a => decide (E a)
  rw [map_eq_coin, map_eq_coin, klDiv_coin (pr_nonneg _ _) (pr_le_one _ _) (pr_nonneg _ _) (pr_le_one _ _)] at this
  simpa only [decide_eq_true_eq] using this
theorem pr_mul_neg_log_pr_le_klDiv_add (h : μ.support ⊆ ν.support) (E : α → Prop) :
    μ.pr E * -log (ν.pr E) ≤ klDiv μ ν + log 2 := by
  classical
  rcases (ν.pr_nonneg E).eq_or_lt with zero | pos
  · simpa [← zero] using add_nonneg (klDiv_nonneg h) (log_nonneg one_le_two)
  have := ex_le_klDiv_add h (φ := fun a => if E a then -log (ν.pr E) else 0) (c := log 2) (by
    simp only [apply_ite exp, ex_ite, exp_zero]
    rw [exp_neg, exp_log pos, exp_log two_pos, mul_inv_cancel₀ pos.ne']
    linarith)
  rwa [ex_ite, mul_zero, add_zero] at this
@[simp] theorem binaryKL_self (p : ℝ) : binaryKL p p = 0 := by simp only [binaryKL, log_div_self, mul_zero, add_zero]
theorem binaryKL_one_sub (p q : ℝ) : binaryKL (1 - p) (1 - q) = binaryKL p q := by
  rw [binaryKL, binaryKL, sub_sub_cancel, sub_sub_cancel, add_comm]
private theorem mul_log_div (p : ℝ) (q0 : 0 < q) : p * log (p / q) = p * log p - p * log q := by
  by_cases h : p = 0
  · simp [h]
  · rw [log_div h q0.ne', mul_sub]
theorem binaryKL_eq_sub_binaryEntropy (p : ℝ) (q0 : 0 < q) (q1 : q < 1) :
    binaryKL p q = -(p * log q) - (1 - p) * log (1 - q) - log 2 * binaryEntropy p := by
  have two : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  rw [binaryKL, mul_log_div _ q0, mul_log_div _ (sub_pos.2 q1), binaryEntropy, logb, logb, ← mul_div_assoc,
    ← mul_div_assoc, ← sub_div, mul_div_cancel₀ _ two]
  ring
theorem binaryKL_half (p : ℝ) : binaryKL p (1 / 2) = log 2 * (1 - binaryEntropy p) := by
  rw [binaryKL_eq_sub_binaryEntropy p (by norm_num) (by norm_num), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div,
    log_inv]
  ring
theorem binaryKL_nonneg (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 < q) (q1 : q < 1) : 0 ≤ binaryKL p q :=
  (klAtMost_coin p0 p1 q0 q1).nonneg
theorem two_mul_sq_le_binaryKL (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 < q) (q1 : q < 1) : 2 * (p - q) ^ 2 ≤ binaryKL p q := by
  have := two_mul_sq_pr_sub_le_klDiv (klAtMost_coin p0 p1 q0 q1).1 (· = true)
  rwa [pr_coin p0 p1, pr_coin q0.le q1.le, klDiv_coin p0 p1 q0.le q1.le] at this
private theorem term_bounds (p0 : 0 ≤ p) (q0 : 0 < q) :
    p - q ≤ p * log (p / q) ∧ p * log (p / q) ≤ p * (p / q - 1) := by
  rcases p0.eq_or_lt with rfl | p0
  · simpa using q0.le
  refine ⟨?_, mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos p0 q0)) p0.le⟩
  have := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos p0 q0)) p0.le
  rwa [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ p0.ne'] at this
theorem binaryKL_le_sq_div (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 < q) (q1 : q < 1) :
    binaryKL p q ≤ (p - q) ^ 2 / (q * (1 - q)) := by
  have := q0.ne'
  have := (sub_pos.2 q1).ne'
  refine (add_le_add (term_bounds p0 q0).2 (term_bounds (sub_nonneg.2 p1) (sub_pos.2 q1)).2).trans_eq ?_
  field_simp
  ring
theorem mul_log_div_sub_add_le_binaryKL (p1 : p ≤ 1) (q1 : q < 1) : p * log (p / q) - p + q ≤ binaryKL p q := by
  rw [binaryKL]
  linarith [(term_bounds (sub_nonneg.2 p1) (sub_pos.2 q1)).1]
theorem sq_div_add_le_binaryKL (q0 : 0 < q) (q1 : q < 1) (le : q ≤ p) (p1 : p ≤ 1) :
    (p - q) ^ 2 / (p + q) ≤ binaryKL p q := by
  have p0 := q0.trans_le le
  have bound := le_log_one_add_of_nonneg (sub_nonneg.2 ((one_le_div q0).2 le))
  have := q0.ne'
  have := (add_pos p0 q0).ne'
  rw [add_sub_cancel, show p / q - 1 + 2 = (p + q) / q by field_simp; ring] at bound
  have e : (p - q) ^ 2 / (p + q) = p * (2 * (p / q - 1) / ((p + q) / q)) - p + q := by field_simp; ring
  rw [e]
  exact (add_le_add (sub_le_sub_right (mul_le_mul_of_nonneg_left bound p0.le) p) le_rfl).trans
    (mul_log_div_sub_add_le_binaryKL p1 q1)
theorem sq_div_two_mul_le_binaryKL (q0 : 0 < q) (q1 : q < 1) (p0 : 0 ≤ p) (le : p ≤ q) :
    (p - q) ^ 2 / (2 * q) ≤ binaryKL p q := by
  have := q0.ne'
  refine le_trans ?_ (mul_log_div_sub_add_le_binaryKL (le.trans q1.le) q1)
  rcases p0.eq_or_lt with rfl | p0
  · rw [zero_mul, div_le_iff₀ (mul_pos two_pos q0)]
    linarith [sq_nonneg q]
  have := p0.ne'
  have bound := sub_inv_div_two_le_log (div_pos p0 q0) ((div_le_one q0).2 le)
  rw [inv_div] at bound
  rw [show (p - q) ^ 2 / (2 * q) = p * ((p / q - q / p) / 2) - p + q by field_simp; ring]
  exact add_le_add (sub_le_sub_right (mul_le_mul_of_nonneg_left bound p0.le) p) le_rfl
theorem binaryKL_add_binaryKL_le (q0 : 0 < q) (q1 : q < 1) (r0 : 0 < r) (r1 : r < 1)
    (between : q ≤ r ∧ r ≤ p ∨ p ≤ r ∧ r ≤ q) : binaryKL p r + binaryKL r q ≤ binaryKL p q := by
  have zero := binaryKL_self r
  have key : 0 ≤ (p - r) * (log r - log q + (log (1 - q) - log (1 - r))) := by
    rcases between with ⟨h, h'⟩ | ⟨h', h⟩
    · exact mul_nonneg (sub_nonneg.2 h') (by linarith [log_le_log q0 h, log_le_log (sub_pos.2 r1) (sub_le_sub_left h 1)])
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h')
        (by linarith [log_le_log r0 h, log_le_log (sub_pos.2 q1) (sub_le_sub_left h 1)])
  simp only [binaryKL_eq_sub_binaryEntropy _ q0 q1, binaryKL_eq_sub_binaryEntropy _ r0 r1] at zero ⊢
  linarith
end

-- MonotoneMatching/Removal/OneBit.lean
section
namespace MonotoneMatching.Removal
open Law Real
theorem tangent_add_sq_le_mul_log {x u M : ℝ} (hx : 0 ≤ x) (hu : 0 < u) (hxM : x + u ≤ M) (huM : 2 * u ≤ M) :
    x - u + (x - u) ^ 2 / M ≤ x * log x - x * log u := by
  have := hu.ne'
  obtain rfl | pos := hx.eq_or_lt
  · have : (0 - u) ^ 2 / M ≤ u := (div_le_iff₀ (by linarith)).2 (by nlinarith)
    linarith
  have := pos.ne'
  rw [← mul_sub, ← log_div pos.ne' hu.ne']
  obtain small | large := le_total x u
  · calc _ ≤ x - u + (x - u) ^ 2 / (2 * u) := by gcongr
      _ = x * ((x / u - (x / u)⁻¹) / 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_inv_div_two_le_log (div_pos pos hu) ((div_le_one hu).2 small)) hx
  · have := (add_pos pos hu).ne'
    have bound := le_log_one_add_of_nonneg (sub_nonneg.2 ((one_le_div hu).2 large))
    rw [add_sub_cancel, show x / u - 1 + 2 = (x + u) / u by field_simp; ring] at bound
    calc _ ≤ x - u + (x - u) ^ 2 / (x + u) := by gcongr
      _ = x * (2 * (x / u - 1) / ((x + u) / u)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bound hx
theorem merging_loses {a c q : ℝ} (ha : 0 < a) (hc : 0 < c) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    (a * q + c) * log ((a * q + c) / (a * (1 / 2) + c)) + a * c ^ 2 / ((a + 2 * c) * (2 * a + 3 * c)) * binaryKL q (1 / 2) ≤
      a * (q * log (q / (1 / 2))) := by
  have total : 0 < a * (1 / 2) + c := by positivity
  have hu : 0 < (a * q + c) / (a * (1 / 2) + c) := by positivity
  have below : (a * q + c) / (a * (1 / 2) + c) ≤ (a * 1 + c) / (a * (1 / 2) + c) := by gcongr
  have two : (a * 1 + c) / (a * (1 / 2) + c) ≤ 2 := (div_le_iff₀ total).2 (by linarith)
  have mean := mul_div_cancel₀ (a * q + c) total.ne'
  have margin : a * c ^ 2 / ((a + 2 * c) * (2 * a + 3 * c)) * binaryKL q (1 / 2) ≤
      a / 2 * ((2 * q - (a * q + c) / (a * (1 / 2) + c)) ^ 2 / (2 + (a * 1 + c) / (a * (1 / 2) + c))) := by
    refine (mul_le_mul_of_nonneg_left (binaryKL_le_sq_div q0 q1 (by norm_num) (by norm_num)) (by positivity)).trans_eq ?_
    field_simp
    ring
  generalize (a * q + c) / (a * (1 / 2) + c) = u at *
  generalize (a * 1 + c) / (a * (1 / 2) + c) = u₁ at *
  have first := tangent_add_sq_le_mul_log (x := 2 * q) (M := 2 + u₁) (by linarith) hu (by linarith) (by linarith)
  have second := log_le_sub_one_of_pos hu
  rw [show q / (1 / 2) = 2 * q by ring]
  linarith [mul_le_mul_of_nonneg_left first ha.le, mul_le_mul_of_nonneg_left second hc.le]
theorem contracts_of_coins {Z : Type} {T : Bool → Law Z} {η : ℝ}
    (h : ∀ q, 0 ≤ q → q ≤ 1 → klDiv ((coin q).bind T) ((coin (1 / 2)).bind T) ≤ η * binaryKL q (1 / 2)) :
    Contracts (unif Bool) T η 0 := by
  intro Q _
  obtain ⟨q, q0, q1, rfl⟩ : ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ Q = coin q := ⟨_, Q.pr_nonneg _, Q.pr_le_one _, Q.map_eq_coin id⟩
  rw [← coin_half, klDiv_coin q0 q1 (by norm_num) (by norm_num), add_zero]
  exact h q q0 q1
def bias : ℝ := 53 / 100
theorem ex_coin_bias (φ : Bool → ℝ) : (coin bias).ex φ = 53 / 100 * φ true + (1 - 53 / 100) * φ false :=
  ex_coin (p := 53 / 100) (by norm_num) (by norm_num) φ
theorem contracts_and_coin : Contracts (unif Bool) (fun b => (coin bias).map (b && ·)) (1 / 2) 0 := by
  have output {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) : ((coin q).bind fun b => (coin bias).map (b && ·)) = coin (53 / 100 * q) :=
    Law.ext' fun φ => by
      rw [ex_coin (p := 53 / 100 * q) (by linarith) (by linarith)]
      simp only [ex_bind, ex_map, ex_coin q0 q1, ex_coin_bias, Bool.true_and, Bool.false_and]
      ring
  refine contracts_of_coins fun q q0 q1 => ?_
  have loss := merging_loses (a := 53 / 100) (c := 47 / 100) (q := 1 - q) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have nonneg := binaryKL_nonneg q0 q1 (q := 1 / 2) (by norm_num) (by norm_num)
  have zero (q : ℝ) : 1 - 53 / 100 * q = 53 / 100 * (1 - q) + 47 / 100 := by ring
  rw [output q0 q1, output (by norm_num) (by norm_num), klDiv_coin (by linarith) (by linarith) (by norm_num) (by norm_num)]
  simp only [binaryKL, zero, sub_sub_cancel, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    mul_div_mul_left _ _ (show (53 / 100 : ℝ) ≠ 0 by norm_num)] at loss nonneg ⊢
  linarith
theorem contracts_biased_erase :
    Contracts (unif Bool) (fun b => (coin (if b then bias else 1 / 2)).map fun erase => if erase then none else some b)
      (1 / 2 - 1 / 300) 0 := by
  have output {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (z : Option Bool) :
      ((coin q).bind fun b => (coin (if b then bias else 1 / 2)).map fun erase => if erase then none else some b).mass z =
        match z with
        | none => 3 / 100 * q + 1 / 2
        | some true => 47 / 100 * q
        | some false => 1 / 2 * (1 - q) := by
    simp only [mass, pr, ex_bind, ex_map, ex_coin q0 q1, ite_true, Bool.false_eq_true, ite_false, ex_coin_bias,
      ex_coin (p := 1 / 2) (by norm_num) (by norm_num)]
    rcases z with _ | _ | _ <;> simp <;> ring
  refine contracts_of_coins fun q q0 q1 => ?_
  have loss := merging_loses (a := 3 / 100) (c := 1 / 2) (by norm_num) (by norm_num) q0 q1
  have nonneg := binaryKL_nonneg q0 q1 (q := 1 / 2) (by norm_num) (by norm_num)
  simp only [klDiv_eq_sum, Fintype.sum_option, Fintype.sum_bool, output q0 q1, output (q := 1 / 2) (by norm_num) (by norm_num)]
  simp only [binaryKL, mul_div_mul_left _ _ (show (47 / 100 : ℝ) ≠ 0 by norm_num),
    mul_div_mul_left _ _ (show (1 / 2 : ℝ) ≠ 0 by norm_num)] at loss nonneg ⊢
  linarith
end MonotoneMatching.Removal
end

-- MonotoneMatching/Removal/AllowedValues.lean
section
namespace MonotoneMatching
open Law
namespace Removal
variable {W : Type}
def exactly : Option W → Allowed W
  | none => .empty
  | some w => .only w
def setOrValue (y : Allowed W) (x : Option W) : Law (Allowed W) :=
  (coin (if x.isSome then bias else 1 / 2)).map fun heads => if heads then y else exactly x
theorem setOrValue_determines (z : Allowed W) :
    (∃ x₀, ∀ y x, x ∈ y.sample.support → z ∈ (setOrValue y x).support → x = x₀) ∨
      ∀ y x, z ∈ (setOrValue y x).support → y = z := by
  have cases {y x} (h : z ∈ (setOrValue y x).support) : y = z ∨ exactly x = z := by
    obtain ⟨_ | _, -, same⟩ := mem_support_map.1 h
    exacts [.inr same, .inl same]
  have single (x₀ : Option W) (hz : z = exactly x₀) (y : Allowed W) (x) (hx : x ∈ y.sample.support)
      (h : z ∈ (setOrValue y x).support) : x = x₀ := by
    obtain rfl | same := hz ▸ cases h
    · cases x₀ <;> simpa [exactly, Allowed.sample] using hx
    · cases x₀ <;> cases x <;> cases same <;> rfl
  match z with
  | .empty => exact .inl ⟨none, single _ rfl⟩
  | .only w => exact .inl ⟨some w, single _ rfl⟩
  | .either w => exact .inr fun y x h => (cases h).resolve_right (by cases x <;> simp [exactly])
theorem contracts_given_set (y : Allowed W) : Contracts y.sample (setOrValue y) (1 / 2 - 1 / 300) 0 :=
  match y with
  | .empty | .only _ => contracts_pure _ _ _
  | .either w =>
    contracts_biased_erase.map (e := fun b => if b then some w else none) (by rintro (_ | _) (_ | _) <;> simp)
      (fun z => z.elim (.either w) fun b => if b then .only w else .empty) rfl fun b => by
        cases b <;> exact Law.map_congr (coin _) (by rintro (_ | _) <;> rfl)
variable [Finite W] [Nonempty W]
def allowedGiven : Option W → Law (Allowed W)
  | none => (unif W).bind fun w => law fun b : Bool => if b then .either w else .empty
  | some w => law fun b : Bool => if b then .either w else .only w
theorem isReverse_allowedGiven : IsReverse (allowedLaw W) Allowed.sample allowedGiven := by
  have mean (φ : Allowed W → ℝ) :
      (allowedLaw W).ex φ = (unif W).ex fun w => (φ .empty + φ (.only w) + φ (.either w) + φ (.either w)) / 4 :=
    (unif W).ex_congr fun w => by simp [ex_unif, Fin.sum_univ_succ, add_assoc]
  refine Law.ext' fun φ => ?_
  simp only [joint, ex_bind, ex_map, mean, Allowed.sample, allowedGiven, ex_pure, ex_law, ex_unif_bool, ite_true, ite_false,
    Bool.false_eq_true, ex_add, ex_div_const, ex_const, Prod.swap]
  ring
theorem contracts_given_value (x : Option W) : Contracts (allowedGiven x) (setOrValue · x) (1 / 2) 0 :=
  match x with
  | none => by
    have erase := contracts_erase (allowedGiven (W := W) none) id .empty
    simp only [law, ← coin_half] at erase
    exact erase
  | some w =>
    contracts_and_coin.map (e := fun b => if b then .either w else .only w) (by rintro (_ | _) (_ | _) <;> simp)
      (fun b => if b then .either w else .only w) rfl fun b => by
        cases b <;> exact Law.map_congr (coin _) (by rintro (_ | _) <;> rfl)
theorem isHalfway_setOrValue : IsHalfway (allowedLaw W) Allowed.sample setOrValue (1 / 2) (1 / 2 - 1 / 300) 0 where
  indep z := by
    classical
    let weight (y : Allowed W) (x : Option W) : ℝ := (allowedLaw W).mass y * y.sample.mass x * (setOrValue y x).mass z
    have possible {y x} (h : weight y x ≠ 0) : x ∈ y.sample.support ∧ z ∈ (setOrValue y x).support :=
      ⟨mem_support.2 (right_ne_zero_of_mul (left_ne_zero_of_mul h)), mem_support.2 (right_ne_zero_of_mul h)⟩
    obtain ⟨x₀, determined⟩ | determined := setOrValue_determines z
    · refine ⟨(weight · x₀), fun x => if x = x₀ then 1 else 0, fun y x => ?_⟩
      by_cases same : x = x₀
      · simp [same, weight]
      · simpa only [if_neg same, mul_zero] using not_not.1 fun h => same (determined y x (possible h).1 (possible h).2)
    · refine ⟨fun y => if y = z then 1 else 0, weight z, fun y x => ?_⟩
      by_cases same : y = z
      · simp [same, weight]
      · simpa only [if_neg same, zero_mul] using not_not.1 fun h => same (determined y x (possible h).2)
  given_x := ⟨_, isReverse_allowedGiven, contracts_given_value⟩
  given_y := contracts_given_set
end Removal
theorem hasRemoval_tableIn {V : Type} [Fintype V] (L : Type) [Fintype L] (W : V → Type) [∀ u, Fintype (W u)]
    [∀ u, Nonempty (W u)] :
    HasRemoval (.pi fun u => (allowedLaw (W u)).iid L) (fun y => .pi fun u => tableIn (y u)) 1 (1 / 600) := by
  have halfway := Removal.IsHalfway.pi fun u => .pi fun _ : L => Removal.isHalfway_setOrValue (W := W u)
  have removal := halfway.hasRemoval (by norm_num) (by norm_num) (by norm_num)
  rwa [mul_zero, mul_zero, zero_div, Real.exp_zero, show ((1 - (1 / 2 + (1 / 2 - 1 / 300))) / 2 : ℝ) = 1 / 600 by norm_num]
    at removal
end MonotoneMatching
end

-- Shared/LinearAlgebra/Jensen.lean
section
open Finset
variable {𝕜 E β ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup β] [PartialOrder β]
  [Module 𝕜 β] {s s' : Set E} {f : E → β}
theorem ConvexOn.comp_of_mapsTo {φ : β → β} {t : Set β} (hφ : ConvexOn 𝕜 t φ) (hf : ConvexOn 𝕜 s f)
    (mono : MonotoneOn φ t) (hst : Set.MapsTo f s t) : ConvexOn 𝕜 s (φ ∘ f) :=
  ⟨hf.1, fun _ hx _ hy _ _ ha hb h =>
    (mono (hst (hf.1 hx hy ha hb h)) (hφ.1 (hst hx) (hst hy) ha hb h) (hf.2 hx hy ha hb h)).trans
      (hφ.2 (hst hx) (hst hy) ha hb h)⟩
theorem ConcaveOn.comp_of_mapsTo {φ : β → β} {t : Set β} (hφ : ConcaveOn 𝕜 t φ) (hf : ConcaveOn 𝕜 s f)
    (mono : MonotoneOn φ t) (hst : Set.MapsTo f s t) : ConcaveOn 𝕜 s (φ ∘ f) :=
  ⟨hf.1, fun _ hx _ hy _ _ ha hb h => (hφ.2 (hst hx) (hst hy) ha hb h).trans
    (mono (hφ.1 (hst hx) (hst hy) ha hb h) (hst (hf.1 hx hy ha hb h)) (hf.2 hx hy ha hb h))⟩
variable [IsOrderedAddMonoid β]
theorem convexOn_sum {t : Finset ι} {f : ι → E → β} (hs : Convex 𝕜 s) (hf : ∀ i ∈ t, ConvexOn 𝕜 s (f i)) :
    ConvexOn 𝕜 s fun x => ∑ i ∈ t, f i x :=
  ⟨hs, fun _ hx _ hy _ _ ha hb h => by
    rw [smul_sum, smul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i hi => (hf i hi).2 hx hy ha hb h⟩
theorem concaveOn_sum {t : Finset ι} {f : ι → E → β} (hs : Convex 𝕜 s) (hf : ∀ i ∈ t, ConcaveOn 𝕜 s (f i)) :
    ConcaveOn 𝕜 s fun x => ∑ i ∈ t, f i x :=
  ⟨hs, fun _ hx _ hy _ _ ha hb h => by
    rw [smul_sum, smul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i hi => (hf i hi).2 hx hy ha hb h⟩
variable [PosSMulMono 𝕜 β]
theorem ConvexOn.le_of_mem_convexHull (hf : ConvexOn 𝕜 s f) (h : s' ⊆ s) {r : β} (hr : ∀ y ∈ s', f y ≤ r) {x : E}
    (hx : x ∈ convexHull 𝕜 s') : f x ≤ r :=
  (convexHull_min (t := {x ∈ s | f x ≤ r}) (fun y hy => ⟨h hy, hr y hy⟩) (hf.convex_le r) hx).2
theorem ConcaveOn.le_of_mem_convexHull (hf : ConcaveOn 𝕜 s f) (h : s' ⊆ s) {r : β} (hr : ∀ y ∈ s', r ≤ f y) {x : E}
    (hx : x ∈ convexHull 𝕜 s') : r ≤ f x :=
  (convexHull_min (t := {x ∈ s | r ≤ f x}) (fun y hy => ⟨h hy, hr y hy⟩) (hf.convex_ge r) hx).2
theorem mem_convexHull_range_iff [IsStrictOrderedRing 𝕜] {p : ι → E} [Fintype ι] {x : E} :
    x ∈ convexHull 𝕜 (Set.range p) ↔ ∃ w : ι → 𝕜, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • p i = x := by
  classical
  refine ⟨fun hx => ?_, fun ⟨w, h₀, h₁, e⟩ => mem_convexHull_of_exists_fintype w p h₀ h₁ Set.mem_range_self e⟩
  have vertices : Set.range p ⊆ Fintype.linearCombination 𝕜 p '' stdSimplex 𝕜 ι :=
    Set.range_subset_iff.2 fun j => ⟨Pi.single j 1, single_mem_stdSimplex 𝕜 j, by simp⟩
  obtain ⟨w, hw, e⟩ := convexHull_min vertices ((convex_stdSimplex 𝕜 ι).linear_image _) hx
  exact ⟨w, hw.1, hw.2, e⟩
end

-- Shared/LinearAlgebra/Convexity.lean
section
open Finset Real
variable {ι : Type*} {s : Set ℝ} {f : ℝ → ℝ} {x y z : ℝ}
theorem Real.exists_combo_eq (hxy : x ≤ y) (hyz : y ≤ z) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * x + b * z = y :=
  (Convex.mem_Icc (hxy.trans hyz)).1 ⟨hxy, hyz⟩
section Jensen
variable {t : Finset ι} {w p : ι → ℝ}
theorem ConvexOn.map_sum_mul_le (hf : ConvexOn ℝ s f) (h₀ : ∀ i ∈ t, 0 ≤ w i) (h₁ : ∑ i ∈ t, w i = 1)
    (hp : ∀ i ∈ t, p i ∈ s) : f (∑ i ∈ t, w i * p i) ≤ ∑ i ∈ t, w i * f (p i) :=
  hf.map_sum_le h₀ h₁ hp
theorem ConcaveOn.le_map_sum_mul (hf : ConcaveOn ℝ s f) (h₀ : ∀ i ∈ t, 0 ≤ w i) (h₁ : ∑ i ∈ t, w i = 1)
    (hp : ∀ i ∈ t, p i ∈ s) : ∑ i ∈ t, w i * f (p i) ≤ f (∑ i ∈ t, w i * p i) :=
  hf.le_map_sum h₀ h₁ hp
theorem ConvexOn.map_weightedAverage_le (hf : ConvexOn ℝ s f) (h₀ : ∀ i ∈ t, 0 ≤ w i) (h₁ : 0 < ∑ i ∈ t, w i)
    (hp : ∀ i ∈ t, p i ∈ s) :
    f ((∑ i ∈ t, w i * p i) / ∑ i ∈ t, w i) ≤ (∑ i ∈ t, w i * f (p i)) / ∑ i ∈ t, w i := by
  have := hf.map_sum_mul_le (w := fun i => w i / ∑ j ∈ t, w j) (fun i hi => div_nonneg (h₀ i hi) h₁.le)
    (by rw [← sum_div, div_self h₁.ne']) hp
  simpa only [div_mul_eq_mul_div, ← sum_div] using this
theorem ConcaveOn.le_map_weightedAverage (hf : ConcaveOn ℝ s f) (h₀ : ∀ i ∈ t, 0 ≤ w i) (h₁ : 0 < ∑ i ∈ t, w i)
    (hp : ∀ i ∈ t, p i ∈ s) :
    (∑ i ∈ t, w i * f (p i)) / ∑ i ∈ t, w i ≤ f ((∑ i ∈ t, w i * p i) / ∑ i ∈ t, w i) := by
  simpa only [Pi.neg_apply, mul_neg, sum_neg_distrib, neg_div, neg_le_neg_iff] using
    hf.neg.map_weightedAverage_le h₀ h₁ hp
theorem ConvexOn.map_sum_div_card_le (hf : ConvexOn ℝ s f) (ht : t.Nonempty) (hp : ∀ i ∈ t, p i ∈ s) :
    f ((∑ i ∈ t, p i) / #t) ≤ (∑ i ∈ t, f (p i)) / #t := by
  simpa using hf.map_weightedAverage_le (w := fun _ => 1) (fun _ _ => zero_le_one)
    (sum_pos (fun _ _ => zero_lt_one) ht) hp
theorem ConcaveOn.le_map_sum_div_card (hf : ConcaveOn ℝ s f) (ht : t.Nonempty) (hp : ∀ i ∈ t, p i ∈ s) :
    (∑ i ∈ t, f (p i)) / #t ≤ f ((∑ i ∈ t, p i) / #t) := by
  simpa only [Pi.neg_apply, sum_neg_distrib, neg_div, neg_le_neg_iff] using hf.neg.map_sum_div_card_le ht hp
end Jensen
theorem ConvexOn.map_add_div_two_le (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) :
    f ((x + y) / 2) ≤ (f x + f y) / 2 := by
  have half : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  have := hf.2 hx hy half half (by norm_num)
  simpa only [smul_eq_mul, inv_mul_eq_div, ← add_div] using this
theorem ConcaveOn.le_map_add_div_two (hf : ConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) :
    (f x + f y) / 2 ≤ f ((x + y) / 2) := by
  have := hf.neg.map_add_div_two_le hx hy
  simp only [Pi.neg_apply] at this
  linarith
theorem ConvexOn.mul_le_chord (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hz : z ∈ s) (hxy : x ≤ y) (hyz : y ≤ z) :
    (z - x) * f y ≤ (z - y) * f x + (y - x) * f z := by
  obtain ⟨a, b, ha, hb, h, rfl⟩ := exists_combo_eq hxy hyz
  refine (mul_le_mul_of_nonneg_left (hf.2 hx hz ha hb h) (sub_nonneg.2 (hxy.trans hyz))).trans_eq ?_
  obtain rfl := eq_sub_of_add_eq h
  simp only [smul_eq_mul]
  ring
theorem ConcaveOn.chord_le_mul (hf : ConcaveOn ℝ s f) (hx : x ∈ s) (hz : z ∈ s) (hxy : x ≤ y) (hyz : y ≤ z) :
    (z - y) * f x + (y - x) * f z ≤ (z - x) * f y := by
  simpa only [Pi.neg_apply, mul_neg, ← neg_add, neg_le_neg_iff] using hf.neg.mul_le_chord hx hz hxy hyz
theorem ConvexOn.add_le_add_of_add_eq (hf : ConvexOn ℝ s f) {y' : ℝ} (hx : x ∈ s) (hz : z ∈ s) (hxy : x ≤ y)
    (hyz : y ≤ z) (e : y + y' = x + z) : f y + f y' ≤ f x + f z := by
  obtain ⟨a, b, ha, hb, h, rfl⟩ := exists_combo_eq hxy hyz
  obtain rfl : y' = b * x + a * z := by linear_combination e - (x + z) * h
  refine (add_le_add (hf.2 hx hz ha hb h) (hf.2 hx hz hb ha (by linarith))).trans_eq ?_
  simp only [smul_eq_mul]
  linear_combination (f x + f z) * h
theorem ConcaveOn.add_le_add_of_add_eq (hf : ConcaveOn ℝ s f) {y' : ℝ} (hx : x ∈ s) (hz : z ∈ s) (hxy : x ≤ y)
    (hyz : y ≤ z) (e : y + y' = x + z) : f x + f z ≤ f y + f y' := by
  simpa only [Pi.neg_apply, ← neg_add, neg_le_neg_iff] using hf.neg.add_le_add_of_add_eq hx hz hxy hyz e
theorem ConcaveOn.map_add_le (hf : ConcaveOn ℝ s f) (h₀ : 0 ∈ s) (hf₀ : 0 ≤ f 0) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ∈ s) : f (x + y) ≤ f x + f y := by
  linarith [hf.add_le_add_of_add_eq (y' := y) h₀ hxy hx (le_add_of_nonneg_right hy) (zero_add _).symm]
theorem ConvexOn.le_map_add (hf : ConvexOn ℝ s f) (h₀ : 0 ∈ s) (hf₀ : f 0 ≤ 0) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ∈ s) : f x + f y ≤ f (x + y) := by
  linarith [hf.add_le_add_of_add_eq (y' := y) h₀ hxy hx (le_add_of_nonneg_right hy) (zero_add _).symm]
theorem convexOn_of_supporting_lines (hs : Convex ℝ s) (h : ∀ m ∈ s, ∃ c, ∀ x ∈ s, f m + c * (x - m) ≤ f x) :
    ConvexOn ℝ s f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨c, hc⟩ := h _ (hs hx hy ha hb hab)
  refine le_of_eq_of_le ?_ (add_le_add (mul_le_mul_of_nonneg_left (hc x hx) ha) (mul_le_mul_of_nonneg_left (hc y hy) hb))
  generalize f (a • x + b • y) = v
  obtain rfl := eq_sub_of_add_eq hab
  simp only [smul_eq_mul]
  ring
theorem concaveOn_of_supporting_lines (hs : Convex ℝ s) (h : ∀ m ∈ s, ∃ c, ∀ x ∈ s, f x ≤ f m + c * (x - m)) :
    ConcaveOn ℝ s f :=
  neg_convexOn_iff.1 <| convexOn_of_supporting_lines hs fun m hm => by
    obtain ⟨c, hc⟩ := h m hm
    exact ⟨-c, fun x hx => by simp only [Pi.neg_apply]; linarith [hc x hx]⟩
theorem convexOn_Ici_of_supporting_lines (h : ∀ m > 0, ∃ c, ∀ x ≥ 0, f m + c * (x - m) ≤ f x) :
    ConvexOn ℝ (Set.Ici 0) f := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rcases (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)).eq_or_lt with zero | pos
  · have key {a x : ℝ} (h : a * x = 0) : a * f x = a * f 0 := by
      rcases mul_eq_zero.1 h with rfl | rfl <;> simp
    rw [← zero, key (a := a) (by linarith [mul_nonneg ha hx, mul_nonneg hb hy]),
      key (a := b) (x := y) (by linarith [mul_nonneg ha hx, mul_nonneg hb hy]), ← add_mul, hab, one_mul]
  obtain ⟨c, hc⟩ := h _ pos
  refine le_of_eq_of_le ?_ (add_le_add (mul_le_mul_of_nonneg_left (hc x hx) ha) (mul_le_mul_of_nonneg_left (hc y hy) hb))
  generalize f (a * x + b * y) = v
  obtain rfl := eq_sub_of_add_eq hab
  ring
theorem ConvexOn.comp_mul_add (hf : ConvexOn ℝ s f) {t : Set ℝ} (ht : Convex ℝ t) (c d : ℝ)
    (h : ∀ x ∈ t, c * x + d ∈ s) : ConvexOn ℝ t fun x => f (c * x + d) :=
  ⟨ht, fun x hx y hy a b ha hb hab => le_of_eq_of_le
    (congrArg f (by simp only [smul_eq_mul]; linear_combination (-d) * hab)) (hf.2 (h x hx) (h y hy) ha hb hab)⟩
theorem ConcaveOn.comp_mul_add (hf : ConcaveOn ℝ s f) {t : Set ℝ} (ht : Convex ℝ t) (c d : ℝ)
    (h : ∀ x ∈ t, c * x + d ∈ s) : ConcaveOn ℝ t fun x => f (c * x + d) :=
  neg_convexOn_iff.1 (hf.neg.comp_mul_add ht c d h)
theorem concaveOn_log_Ioi : ConcaveOn ℝ (Set.Ioi 0) log := strictConcaveOn_log_Ioi.concaveOn
theorem convexOn_rpow_of_nonpos {p : ℝ} (hp : p ≤ 0) : ConvexOn ℝ (Set.Ioi 0) fun x : ℝ => x ^ p :=
  (convexOn_exp.comp_of_mapsTo (concaveOn_log_Ioi.neg.smul (neg_nonneg.2 hp)) (fun _ _ _ _ h => exp_le_exp.2 h)
    fun _ _ => trivial).congr fun x (hx : 0 < x) => by
      simp only [Function.comp_apply, Pi.neg_apply, smul_eq_mul, neg_mul_neg, rpow_def_of_pos hx, mul_comm]
theorem Real.concaveOn_sqrt : ConcaveOn ℝ (Set.Ici 0) fun x => √x := strictConcaveOn_sqrt.concaveOn
theorem convexOn_inv : ConvexOn ℝ (Set.Ioi 0) fun x : ℝ => x⁻¹ :=
  (convexOn_rpow_of_nonpos (p := -1) (by norm_num)).congr fun x _ => rpow_neg_one x
theorem convexOn_abs : ConvexOn ℝ Set.univ fun x : ℝ => |x| := convexOn_univ_norm
theorem convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) : ConvexOn ℝ Set.univ fun x : ℝ => |x| ^ p :=
  (convexOn_rpow hp).comp_of_mapsTo convexOn_abs (monotoneOn_rpow_Ici_of_exponent_nonneg (by linarith))
    fun x _ => abs_nonneg x
theorem convexOn_abs_pow (n : ℕ) : ConvexOn ℝ Set.univ fun x : ℝ => |x| ^ n :=
  (convexOn_pow n).comp_of_mapsTo convexOn_abs (fun _ hx _ _ h => pow_le_pow_left₀ hx h n) fun x _ => abs_nonneg x
section Lattice
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} {f g : E → ℝ}
protected theorem ConvexOn.max (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g) : ConvexOn ℝ s fun x => max (f x) (g x) :=
  hf.sup hg
protected theorem ConcaveOn.min (hf : ConcaveOn ℝ s f) (hg : ConcaveOn ℝ s g) :
    ConcaveOn ℝ s fun x => min (f x) (g x) :=
  hf.inf hg
end Lattice
end

-- Shared/LinearAlgebra/Means.lean
section
open Finset
namespace Real
variable {ι κ : Type*} (s : Finset ι) {p q : ℝ}
theorem prod_le_average_pow (z : ι → ℝ) (hz : ∀ i ∈ s, 0 ≤ z i) : ∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / #s) ^ #s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have n0 : #s ≠ 0 := (card_pos.2 hs).ne'
  have := geom_mean_le_arith_mean_weighted s (fun _ => (#s : ℝ)⁻¹) z (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 n0)]) hz
  rw [finsetProd_rpow s z hz, ← mul_sum, inv_mul_eq_div] at this
  exact (rpow_inv_natCast_pow (prod_nonneg hz) n0).symm.trans_le
    (pow_le_pow_left₀ (rpow_nonneg (prod_nonneg hz) _) this _)
theorem card_sq_div_sum_le_sum_inv (z : ι → ℝ) (hz : ∀ i ∈ s, 0 < z i) :
    (#s : ℝ) ^ 2 / ∑ i ∈ s, z i ≤ ∑ i ∈ s, (z i)⁻¹ := by
  simpa using sq_sum_div_le_sum_sq_div s (fun _ => (1 : ℝ)) hz
theorem sum_prod_rpow_le_prod_sum_rpow (t : Finset κ) (θ : κ → ℝ) (f : κ → ι → ℝ) (hθ : ∀ k ∈ t, 0 ≤ θ k)
    (hθ' : ∑ k ∈ t, θ k = 1) (hf : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ f k i) :
    ∑ i ∈ s, ∏ k ∈ t, f k i ^ θ k ≤ ∏ k ∈ t, (∑ i ∈ s, f k i) ^ θ k := by
  have hS (k) (hk : k ∈ t) : 0 ≤ ∑ i ∈ s, f k i := sum_nonneg (hf k hk)
  have hP : 0 ≤ ∏ k ∈ t, (∑ i ∈ s, f k i) ^ θ k := prod_nonneg fun k hk => rpow_nonneg (hS k hk) _
  calc ∑ i ∈ s, ∏ k ∈ t, f k i ^ θ k
      = (∏ k ∈ t, (∑ i ∈ s, f k i) ^ θ k) * ∑ i ∈ s, ∏ k ∈ t, (f k i / ∑ j ∈ s, f k j) ^ θ k := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun k hk => ?_
        rw [← mul_rpow (hS k hk) (div_nonneg (hf k hk i hi) (hS k hk))]
        by_cases h : ∑ j ∈ s, f k j = 0
        · rw [(sum_eq_zero_iff_of_nonneg (hf k hk)).1 h i hi, zero_div, mul_zero]
        · rw [mul_div_cancel₀ _ h]
    _ ≤ _ := mul_le_of_le_one_right hP <| by
        refine (sum_le_sum fun i hi => geom_mean_le_arith_mean_weighted t θ _ hθ hθ' fun k hk =>
          div_nonneg (hf k hk i hi) (hS k hk)).trans ?_
        rw [sum_comm, ← hθ']
        refine sum_le_sum fun k hk => ?_
        rw [← mul_sum, ← sum_div]
        exact mul_le_of_le_one_right (hθ k hk) (div_self_le_one _)
theorem sum_rpow_mul_rpow_le {f g : ι → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, f i ^ a * g i ^ b ≤ (∑ i ∈ s, f i) ^ a * (∑ i ∈ s, g i) ^ b := by
  simpa using sum_prod_rpow_le_prod_sum_rpow s univ (cond · a b) (cond · f g) (by simp [ha, hb])
    (by simpa using hab) fun k _ => by cases k; exacts [hg, hf]
theorem sum_mul_prod_pow_card_le (t : Finset κ) (w : ι → ℝ) (f : κ → ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ f k i) :
    (∑ i ∈ s, w i * ∏ k ∈ t, f k i) ^ #t ≤ ∏ k ∈ t, ∑ i ∈ s, w i * f k i ^ #t := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  have n0 : #t ≠ 0 := (card_pos.2 ht).ne'
  have nn (k) (hk : k ∈ t) (i) (hi : i ∈ s) : 0 ≤ w i * f k i ^ #t := mul_nonneg (hw i hi) (pow_nonneg (hf k hk i hi) _)
  have := sum_prod_rpow_le_prod_sum_rpow s t (fun _ => (#t : ℝ)⁻¹) _ (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 n0)]) nn
  rw [finsetProd_rpow t _ fun k hk => sum_nonneg (nn k hk)] at this
  refine (pow_le_pow_left₀ (sum_nonneg fun i hi => mul_nonneg (hw i hi) (prod_nonneg fun k hk => hf k hk i hi))
    ((sum_congr rfl fun i hi => ?_).trans_le this) _).trans_eq
    (rpow_inv_natCast_pow (prod_nonneg fun k hk => sum_nonneg (nn k hk)) n0)
  rw [finsetProd_rpow t _ fun k hk => nn k hk i hi, prod_mul_distrib, prod_const, prod_pow, ← mul_pow,
    pow_rpow_inv_natCast (mul_nonneg (hw i hi) (prod_nonneg fun k hk => hf k hk i hi)) n0]
theorem sum_mul_mul_le_Lp_mul_Lq {w f g : ι → ℝ} (h : p.HolderConjugate q) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, w i * (f i * g i) ≤ (∑ i ∈ s, w i * f i ^ p) ^ (1 / p) * (∑ i ∈ s, w i * g i ^ q) ^ (1 / q) := by
  rw [one_div, one_div]
  refine (sum_congr rfl fun i hi => ?_).trans_le (sum_rpow_mul_rpow_le s (inv_pos.2 h.pos).le
    (inv_pos.2 h.right_pos).le h.inv_add_inv_eq_one (fun i hi => mul_nonneg (hw i hi) (rpow_nonneg (hf i hi) p))
    fun i hi => mul_nonneg (hw i hi) (rpow_nonneg (hg i hi) q))
  rw [mul_rpow (hw i hi) (rpow_nonneg (hf i hi) p), mul_rpow (hw i hi) (rpow_nonneg (hg i hi) q),
    rpow_rpow_inv (hf i hi) h.pos.ne', rpow_rpow_inv (hg i hi) h.right_pos.ne', mul_mul_mul_comm,
    ← rpow_add' (hw i hi) (h.inv_add_inv_eq_one ▸ one_ne_zero), h.inv_add_inv_eq_one, rpow_one]
theorem Lp_add_le_weighted (w f g : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hp : 1 ≤ p) :
    (∑ i ∈ s, w i * |f i + g i| ^ p) ^ (1 / p) ≤
      (∑ i ∈ s, w i * |f i| ^ p) ^ (1 / p) + (∑ i ∈ s, w i * |g i| ^ p) ^ (1 / p) := by
  have p0 : 0 < p := by linarith
  have e (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) : ∑ i ∈ s, (w i ^ p⁻¹ * u i) ^ p = ∑ i ∈ s, w i * u i ^ p :=
    sum_congr rfl fun i hi => by rw [mul_rpow (rpow_nonneg (hw i hi) _) (hu i), rpow_inv_rpow (hw i hi) p0.ne']
  have := Lp_add_le_of_nonneg s hp (fun i hi => mul_nonneg (rpow_nonneg (hw i hi) p⁻¹) (abs_nonneg (f i)))
    fun i hi => mul_nonneg (rpow_nonneg (hw i hi) p⁻¹) (abs_nonneg (g i))
  simp only [← mul_add] at this
  rw [e _ fun i => abs_nonneg (f i), e _ fun i => abs_nonneg (g i),
    e _ fun i => add_nonneg (abs_nonneg (f i)) (abs_nonneg (g i))] at this
  exact (rpow_le_rpow (sum_nonneg fun i hi => mul_nonneg (hw i hi) (rpow_nonneg (abs_nonneg _) _))
    (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) p0.le) (hw i hi))
    (by positivity)).trans this
theorem rpow_mean_le_rpow_mean (w z : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, 0 ≤ z i) (hp : 0 < p) (hpq : p ≤ q) :
    (∑ i ∈ s, w i * z i ^ p) ^ (1 / p) ≤ (∑ i ∈ s, w i * z i ^ q) ^ (1 / q) := by
  have nn (r : ℝ) : 0 ≤ ∑ i ∈ s, w i * z i ^ r := sum_nonneg fun i hi => mul_nonneg (hw i hi) (rpow_nonneg (hz i hi) r)
  rw [one_div, one_div, le_rpow_inv_iff_of_pos (rpow_nonneg (nn p) _) (nn q) (hp.trans_le hpq), ← rpow_mul (nn p)]
  refine (rpow_arith_mean_le_arith_mean_rpow s w _ hw hw' (fun i hi => rpow_nonneg (hz i hi) p)
    (by rwa [inv_mul_eq_div, one_le_div hp])).trans_eq (sum_congr rfl fun i hi => ?_)
  rw [← rpow_mul (hz i hi), mul_inv_cancel_left₀ hp.ne']
theorem sum_rpow_le_const_mul_rpow_sum {f : ι → ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ p ≤ (#s : ℝ) ^ (1 - p) * (∑ i ∈ s, f i) ^ p := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact (sum_empty (f := fun i => f i ^ p)).trans_le
      (mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (rpow_nonneg (sum_nonneg hf) _))
  have n0 : (0 : ℝ) < #s := Nat.cast_pos.2 (card_pos.2 hs)
  have := (concaveOn_rpow h₀ h₁).le_map_sum_div_card hs hf
  rw [div_rpow (sum_nonneg hf) n0.le, div_le_iff₀ n0] at this
  rw [rpow_sub n0, rpow_one]
  exact this.trans_eq (by ring)
theorem rpow_add_le_mul_rpow_add_rpow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have := (convexOn_rpow hp).map_add_div_two_le ha hb
  rw [div_rpow (add_nonneg ha hb) zero_le_two, div_le_iff₀ (rpow_pos_of_pos two_pos p)] at this
  rw [rpow_sub_one two_ne_zero]
  exact this.trans_eq (by ring)
theorem sum_rpow_le_rpow_sum {f : ι → ℝ} (hp : 1 ≤ p) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rpow_nonneg le_rfl p
  | insert i s hi ih =>
    rw [forall_mem_insert] at hf
    rw [sum_insert hi, sum_insert hi]
    linarith [ih hf.2, add_rpow_le_rpow_add hf.1 (sum_nonneg hf.2) hp]
theorem rpow_sum_le_sum_rpow {f : ι → ℝ} (h₀ : 0 < p) (h₁ : p ≤ 1) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_rpow h₀.ne']
  | insert i s hi ih =>
    rw [forall_mem_insert] at hf
    rw [sum_insert hi, sum_insert hi]
    linarith [ih hf.2, rpow_add_le_add_rpow hf.1 (sum_nonneg hf.2) h₀.le h₁]
theorem Lq_le_Lp_of_nonneg {f : ι → ℝ} (hp : 0 < p) (hpq : p ≤ q) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i ^ q) ^ (1 / q) ≤ (∑ i ∈ s, f i ^ p) ^ (1 / p) := by
  have nn (r : ℝ) : 0 ≤ ∑ i ∈ s, f i ^ r := sum_nonneg fun i hi => rpow_nonneg (hf i hi) r
  rw [one_div, one_div, rpow_inv_le_iff_of_pos (nn q) (rpow_nonneg (nn p) _) (hp.trans_le hpq), ← rpow_mul (nn p)]
  refine (sum_congr rfl fun i hi => ?_).trans_le (sum_rpow_le_rpow_sum s
    (by rwa [inv_mul_eq_div, one_le_div hp]) fun i hi => rpow_nonneg (hf i hi) p)
  rw [← rpow_mul (hf i hi), mul_inv_cancel_left₀ hp.ne']
end Real
end

-- Shared/LinearAlgebra/Definitions/Growth.lean
section
open Filter
namespace Shared
def PolyBounded (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ n, f n ≤ n ^ c + c
def PolylogBounded (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ n, f n ≤ Nat.log 2 n ^ c + c
def QuasiPolyBounded (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ n, f n ≤ 2 ^ (Nat.log 2 n ^ c + c)
def Superpolynomial (f : ℕ → ℕ) : Prop := ∀ c : ℕ, ∀ᶠ n in atTop, n ^ c ≤ f n
def ExponentAtMost (f : ℕ → ℕ) (α : ℝ) : Prop := ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n : ℝ) ^ (α + δ)
def ExponentAtLeast (f : ℕ → ℕ) (α : ℝ) : Prop := ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (α - δ) ≤ (f n : ℝ)
end Shared
end

-- Shared/Probability/Concentration/Jensen.lean
section
open Real Finset
variable {α ι : Type*} {s : Set ℝ} {f : ℝ → ℝ} {X Y : α → ℝ} {p q : ℝ}
theorem ConvexOn.map_ex_le (hf : ConvexOn ℝ s f) (μ : Law α) (h : ∀ a ∈ μ.support, X a ∈ s) :
    f (μ.ex X) ≤ μ.ex fun a => f (X a) := by
  simpa only [Law.ex_eq_sum_support] using hf.map_sum_mul_le (fun a _ => μ.mass_nonneg a) μ.sum_support_mass h
theorem ConcaveOn.ex_le_map (hf : ConcaveOn ℝ s f) (μ : Law α) (h : ∀ a ∈ μ.support, X a ∈ s) :
    (μ.ex fun a => f (X a)) ≤ f (μ.ex X) := by
  simpa only [Law.ex_eq_sum_support] using hf.le_map_sum_mul (fun a _ => μ.mass_nonneg a) μ.sum_support_mass h
namespace Law
variable (μ : Law α)
theorem jensen_exp (X : α → ℝ) : exp (μ.ex X) ≤ μ.ex fun a => exp (X a) := convexOn_exp.map_ex_le μ fun _ _ => trivial
theorem jensen_const_rpow {b : ℝ} (hb : 0 < b) (X : α → ℝ) : b ^ μ.ex X ≤ μ.ex fun a => b ^ X a :=
  (convexOn_rpow_left hb).map_ex_le μ fun _ _ => trivial
theorem jensen_log (h : ∀ a ∈ μ.support, 0 < X a) : (μ.ex fun a => log (X a)) ≤ log (μ.ex X) :=
  concaveOn_log_Ioi.ex_le_map μ h
theorem jensen_logb (h : ∀ a ∈ μ.support, 0 < X a) : (μ.ex fun a => logb 2 (X a)) ≤ logb 2 (μ.ex X) :=
  (μ.ex_div_const _ _).trans_le (div_le_div_of_nonneg_right (μ.jensen_log h) (log_nonneg one_le_two))
theorem jensen_sqrt (h : ∀ a ∈ μ.support, 0 ≤ X a) : (μ.ex fun a => √(X a)) ≤ √(μ.ex X) := concaveOn_sqrt.ex_le_map μ h
theorem jensen_inv (h : ∀ a ∈ μ.support, 0 < X a) : (μ.ex X)⁻¹ ≤ μ.ex fun a => (X a)⁻¹ := convexOn_inv.map_ex_le μ h
theorem jensen_mul_log (h : ∀ a ∈ μ.support, 0 ≤ X a) : μ.ex X * log (μ.ex X) ≤ μ.ex fun a => X a * log (X a) :=
  convexOn_mul_log.map_ex_le μ h
theorem jensen_pow (h : ∀ a ∈ μ.support, 0 ≤ X a) (n : ℕ) : μ.ex X ^ n ≤ μ.ex fun a => X a ^ n :=
  (convexOn_pow n).map_ex_le μ h
theorem jensen_abs_pow (X : α → ℝ) (n : ℕ) : |μ.ex X| ^ n ≤ μ.ex fun a => |X a| ^ n :=
  (convexOn_abs_pow n).map_ex_le μ fun _ _ => trivial
theorem jensen_even_pow (X : α → ℝ) {n : ℕ} (hn : Even n) : μ.ex X ^ n ≤ μ.ex fun a => X a ^ n := by
  simpa only [hn.pow_abs] using μ.jensen_abs_pow X n
theorem jensen_rpow (h : ∀ a ∈ μ.support, 0 ≤ X a) (hp : 1 ≤ p) : μ.ex X ^ p ≤ μ.ex fun a => X a ^ p :=
  (convexOn_rpow hp).map_ex_le μ h
theorem jensen_abs_rpow (X : α → ℝ) (hp : 1 ≤ p) : |μ.ex X| ^ p ≤ μ.ex fun a => |X a| ^ p :=
  (convexOn_abs_rpow hp).map_ex_le μ fun _ _ => trivial
theorem jensen_rpow_of_le_one (h : ∀ a ∈ μ.support, 0 ≤ X a) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (μ.ex fun a => X a ^ p) ≤ μ.ex X ^ p := (concaveOn_rpow h0 h1).ex_le_map μ h
theorem jensen_rpow_of_nonpos (h : ∀ a ∈ μ.support, 0 < X a) (hp : p ≤ 0) : μ.ex X ^ p ≤ μ.ex fun a => X a ^ p :=
  (convexOn_rpow_of_nonpos hp).map_ex_le μ h
theorem abs_ex_mul_le_sqrt (X Y : α → ℝ) :
    |μ.ex fun a => X a * Y a| ≤ √(μ.ex fun a => X a ^ 2) * √(μ.ex fun a => Y a ^ 2) := by
  rw [← sqrt_mul (μ.ex_nonneg _ fun _ => sq_nonneg _)]
  exact abs_le_sqrt (μ.ex_mul_sq_le X Y)
theorem ex_abs_le_sqrt_ex_sq (X : α → ℝ) : (μ.ex fun a => |X a|) ≤ √(μ.ex fun a => X a ^ 2) :=
  (le_abs_self _).trans (abs_le_sqrt (by simpa only [sq_abs] using μ.ex_sq_le fun a => |X a|))
theorem moment_mono (h : ∀ a ∈ μ.support, 0 ≤ X a) (hp : 0 < p) (hpq : p ≤ q) :
    (μ.ex fun a => X a ^ p) ^ (1 / p) ≤ (μ.ex fun a => X a ^ q) ^ (1 / q) := by
  simpa only [ex_eq_sum_support] using
    rpow_mean_le_rpow_mean μ.support μ.mass X (fun a _ => μ.mass_nonneg a) μ.sum_support_mass h hp hpq
theorem holder (h : p.HolderConjugate q) (hX : ∀ a ∈ μ.support, 0 ≤ X a) (hY : ∀ a ∈ μ.support, 0 ≤ Y a) :
    (μ.ex fun a => X a * Y a) ≤ (μ.ex fun a => X a ^ p) ^ (1 / p) * (μ.ex fun a => Y a ^ q) ^ (1 / q) := by
  simpa only [ex_eq_sum_support] using sum_mul_mul_le_Lp_mul_Lq μ.support h (fun a _ => μ.mass_nonneg a) hX hY
theorem holder_abs (h : p.HolderConjugate q) (X Y : α → ℝ) :
    |μ.ex fun a => X a * Y a| ≤ (μ.ex fun a => |X a| ^ p) ^ (1 / p) * (μ.ex fun a => |Y a| ^ q) ^ (1 / q) :=
  ((μ.abs_ex_le _).trans_eq (μ.ex_congr fun _ => abs_mul _ _)).trans
    (μ.holder h (fun _ _ => abs_nonneg _) fun _ _ => abs_nonneg _)
theorem holder_prod (S : Finset ι) (X : ι → α → ℝ) (h : ∀ i ∈ S, ∀ a ∈ μ.support, 0 ≤ X i a) :
    (μ.ex fun a => ∏ i ∈ S, X i a) ^ #S ≤ ∏ i ∈ S, μ.ex fun a => X i a ^ #S := by
  simpa only [ex_eq_sum_support] using sum_mul_prod_pow_card_le μ.support S μ.mass X (fun a _ => μ.mass_nonneg a) h
theorem holder_rpow (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (hX : ∀ a ∈ μ.support, 0 ≤ X a)
    (hY : ∀ a ∈ μ.support, 0 ≤ Y a) : (μ.ex fun a => X a ^ p * Y a ^ q) ≤ μ.ex X ^ p * μ.ex Y ^ q := by
  simp only [ex_eq_sum_support]
  refine (Finset.sum_congr rfl fun a ha => ?_).trans_le (sum_rpow_mul_rpow_le μ.support hp hq hpq
    (fun a ha => mul_nonneg (μ.mass_nonneg a) (hX a ha)) fun a ha => mul_nonneg (μ.mass_nonneg a) (hY a ha))
  rw [mul_rpow (μ.mass_nonneg a) (hX a ha), mul_rpow (μ.mass_nonneg a) (hY a ha), mul_mul_mul_comm,
    ← rpow_add (mass_pos ha), hpq, rpow_one]
theorem minkowski (X Y : α → ℝ) (hp : 1 ≤ p) :
    (μ.ex fun a => |X a + Y a| ^ p) ^ (1 / p) ≤ (μ.ex fun a => |X a| ^ p) ^ (1 / p) + (μ.ex fun a => |Y a| ^ p) ^ (1 / p) := by
  simpa only [ex_eq_sum_support] using Lp_add_le_weighted μ.support μ.mass X Y (fun a _ => μ.mass_nonneg a) hp
theorem ex_sq_cube_le (X : α → ℝ) : (μ.ex fun a => X a ^ 2) ^ 3 ≤ (μ.ex fun a => |X a|) ^ 2 * μ.ex fun a => X a ^ 4 := by
  have first := μ.ex_mul_sq_le (fun a => √|X a|) fun a => √|X a| * |X a|
  have second := μ.ex_mul_sq_le (fun a => |X a|) fun a => X a ^ 2
  simp only [← mul_assoc, mul_self_sqrt (abs_nonneg _), mul_pow, sq_sqrt (abs_nonneg _), sq_abs] at first
  simp only [← sq, sq_abs] at first
  simp only [sq_abs, ← pow_mul] at second
  rcases (μ.ex_nonneg (fun a => X a ^ 2) fun _ => sq_nonneg _).eq_or_lt with h | h
  · rw [← h, zero_pow three_ne_zero]
    exact mul_nonneg (sq_nonneg _) (μ.ex_nonneg _ fun a => by positivity)
  refine le_of_mul_le_mul_left ?_ h
  linarith [pow_le_pow_left₀ (sq_nonneg _) first 2, mul_le_mul_of_nonneg_left second (sq_nonneg (μ.ex fun a => |X a|))]
end Law
end

-- MonotoneMatching/Removal/Decoys.lean
section
namespace MonotoneMatching
open Finset Law Real
namespace Removal
variable {J Λ : Type} [Fintype J] [DecidableEq J] [Fintype Λ] [Nonempty Λ]
theorem tableWith_eq_pi (y : J × Λ) : tableWith y = .pi fun j => if j = y.1 then .pure y.2 else unif Λ := by
  rw [← funext (Function.update_apply (fun _ => unif Λ) y.1 (.pure y.2)), pi_update, ← unif_pi]
  rfl
theorem mass_tableWith [DecidableEq Λ] (y : J × Λ) (x : J → Λ) :
    (tableWith y).mass x = (if x y.1 = y.2 then 1 else 0) * (1 / Fintype.card Λ : ℝ) ^ (Fintype.card J - 1) := by
  rw [tableWith_eq_pi, mass_pi, ← mul_prod_erase _ _ (mem_univ y.1), if_pos rfl, mass_pure,
    prod_congr rfl (g := fun _ => (1 / Fintype.card Λ : ℝ)) fun j hj => by rw [if_neg (ne_of_mem_erase hj), mass_unif],
    prod_const, card_erase_of_mem (mem_univ _), card_univ]
  simp only [eq_comm]
def reveal (x : J → Λ) (S : J → Bool) : J → Option Λ := fun j => if S j then some (x j) else none
def revealHalf (y : J × Λ) (x : J → Λ) : Law (J → Option Λ) := (tableWith (y.1, true)).map (reveal x)
omit [Fintype Λ] [Nonempty Λ] in
theorem mass_revealHalf [DecidableEq Λ] (y : J × Λ) (x : J → Λ) (z : J → Option Λ) :
    (revealHalf y x).mass z =
      if reveal x (fun j => (z j).isSome) = z then (tableWith (y.1, true)).mass fun j => (z j).isSome else 0 := by
  have positions : Function.LeftInverse (fun z j => (z j).isSome) (reveal x) := fun S => funext fun j => by
    cases h : S j <;> simp [reveal, h]
  split_ifs with consistent
  · rw [← mass_map_of_injective _ positions.injective, consistent, revealHalf]
  · exact (tableWith (y.1, true)).pr_eq_zero fun S (same : reveal x S = z) =>
      consistent (same ▸ congrArg (reveal x) (positions S))
variable [Nonempty J]
theorem isReverse_tableWith : IsReverse (unif (J × Λ)) tableWith fun x => law fun j => (j, x j) := by
  have tableFirst (φ : J × Λ → (J → Λ) → ℝ) : ((unif (J × Λ)).ex fun y => (tableWith y).ex (φ y)) =
      (unif (J → Λ)).ex fun x => (unif J).ex fun j => φ (j, x j) x := by
    rw [ex_unif_pair, ex_comm (unif (J → Λ))]
    refine ex_congr _ fun j => ?_
    rw [unif_pi, ex_pi_update _ j, ← unif_pi, ex_comm]
    simp only [Function.update_self, tableWith, ex_law]
  exact Law.ext' fun φ => by simp only [joint, ex_bind, ex_map, ex_law, tableFirst, ex_const, Prod.swap]
theorem ex_card_div_size_le (j : J) :
    ((tableWith (j, true)).ex fun S => Fintype.card J / ∑ i, if S i then (1 : ℝ) else 0) ≤ 2 := by
  let share (i : J) (S : J → Bool) : ℝ := (if S i then 1 else 0) / ∑ i, if S i then 1 else 0
  have symmetric (i : J) : ∑ S, share i S = ∑ S, share j S :=
    Fintype.sum_equiv ((Equiv.swap i j).arrowCongr (.refl Bool)) _ _ fun S => by
      show _ = (if S (Equiv.swap i j j) then 1 else 0) / ∑ k, if S (Equiv.swap i j k) then (1 : ℝ) else 0
      rw [Equiv.swap_apply_right, Equiv.sum_comp (Equiv.swap i j) fun k => if S k then (1 : ℝ) else 0]
  have total : Fintype.card J * ∑ S, share j S ≤ 2 ^ (Fintype.card J - 1 + 1) := calc
    _ = ∑ S, ∑ i, share i S := by rw [sum_comm, sum_congr rfl fun i _ => symmetric i]; simp
    _ ≤ ∑ _ : J → Bool, 1 := sum_le_sum fun S _ => (sum_div ..).symm.trans_le (div_self_le_one _)
    _ = _ := by simp [Nat.sub_add_cancel Fintype.card_pos]
  calc _ = (Fintype.card J * ∑ S, share j S) / 2 ^ (Fintype.card J - 1) := by
        rw [ex_eq_sum_mass, mul_sum, sum_div]
        refine sum_congr rfl fun S _ => ?_
        simp only [mass_tableWith, share, Fintype.card_bool, Nat.cast_ofNat, div_pow, one_pow]
        ring
    _ ≤ 2 := by rwa [div_le_iff₀ (by positivity), ← pow_succ']
theorem klAtMost_randomSet (j : J) : KLAtMost (tableWith (j, true)) ((unif J).bind fun i => tableWith (i, true)) (log 2) := by
  have sub := support_subset_support_bind (fun i => tableWith (i, true)) (mem_support_unif j)
  have ratio (S) (hS : S ∈ (tableWith (j, true)).support) :
      (tableWith (j, true)).mass S / ((unif J).bind fun i => tableWith (i, true)).mass S =
        Fintype.card J / ∑ i, if S i then (1 : ℝ) else 0 := by
    have contains : S j = true := by
      obtain ⟨_, rfl⟩ := mem_support_law.1 hS
      exact Function.update_self ..
    simp only [mass_bind, mass_tableWith, ex_mul_const, contains, ite_true]
    rw [mul_div_mul_right _ _ (by simp), ex_unif, one_div_div]
  have pos (S) (hS : S ∈ (tableWith (j, true)).support) := ratio_pos sub hS
  obtain ⟨S, hS, below⟩ := (tableWith (j, true)).exists_mem_le_ex fun S =>
    (tableWith (j, true)).mass S / ((unif J).bind fun i => tableWith (i, true)).mass S
  refine ⟨sub, (jensen_log _ pos).trans (log_le_log ((pos S hS).trans_le below) ?_)⟩
  exact (ex_congr_support _ ratio).trans_le (ex_card_div_size_le j)
theorem isHalfway_revealHalf : IsHalfway (unif (J × Λ)) tableWith revealHalf 0 (1 / 2) (log 2) where
  indep z := by
    classical
    refine ⟨fun y => (unif (J × Λ)).mass y * (if z y.1 = some y.2 then 1 else 0), fun x =>
      if reveal x (fun j => (z j).isSome) = z then (1 / Fintype.card Λ * (1 / 2) : ℝ) ^ (Fintype.card J - 1) else 0,
      fun y x => ?_⟩
    dsimp only
    rw [mass_revealHalf, mass_tableWith, mass_tableWith, mul_pow]
    by_cases consistent : reveal x (fun j => (z j).isSome) = z
    · have entry : (if (z y.1).isSome then some (x y.1) else none) = z y.1 := congrFun consistent y.1
      rw [if_pos consistent, if_pos consistent]
      cases revealed : z y.1 with
      | none => simp
      | some a =>
        obtain rfl : x y.1 = a := by simpa [revealed] using entry
        simp [mul_assoc]
    · simp only [if_neg consistent, mul_zero]
  given_x := by
    refine ⟨_, isReverse_tableWith, fun x Q _ => ?_⟩
    have bound := ((KLAtMost.refl Q).bind fun y _ => (klAtMost_randomSet y.1).map (reveal x)).2
    rw [bind_const, ex_const] at bound
    rwa [zero_mul]
  given_y y := by
    have entry (j : J) : Contracts (if j = y.1 then .pure y.2 else unif Λ)
        (fun a => (if j = y.1 then .pure true else unif Bool).map fun keep => if keep then some a else none) (1 / 2) 0 := by
      split_ifs
      · exact contracts_pure _ _ _
      · exact contracts_erase _ some none
    have all := Contracts.pi entry
    simp only [mul_zero, pi_map, ← tableWith_eq_pi y, ← tableWith_eq_pi (y.1, true)] at all
    exact all
end Removal
theorem hasRemoval_tableWith {V : Type} [Fintype V] (J Λ : V → Type) [∀ u, Fintype (J u)] [∀ u, DecidableEq (J u)]
    [∀ u, Nonempty (J u)] [∀ u, Fintype (Λ u)] [∀ u, Nonempty (Λ u)] :
    HasRemoval (.pi fun u => unif (J u × Λ u)) (fun y => .pi fun u => tableWith (y u)) (√2 ^ Fintype.card V) (1 / 4) := by
  have halfway := Removal.IsHalfway.pi fun u => Removal.isHalfway_revealHalf (J := J u) (Λ := Λ u)
  have factor : √2 ^ Fintype.card V = exp (Fintype.card V * log 2 / 2) := by
    rw [mul_div_assoc, exp_nat_mul, ← log_sqrt zero_le_two, exp_log (sqrt_pos.2 two_pos)]
  rw [factor, show (1 / 4 : ℝ) = (1 - (0 + 1 / 2)) / 2 by norm_num]
  exact halfway.hasRemoval le_rfl (by norm_num) (by norm_num)
end MonotoneMatching
end

-- MonotoneMatching/Graph/Conditions.lean
section
namespace MonotoneMatching.Design
open Finset Function Equiv
variable {A P : Type} [AddCommGroup A] (G : Design A P)
abbrev openPositions : P ⊕ P → ℕ
  | .inl _ => G.JH
  | .inr _ => 1
instance (u) : Nonempty (Fin (G.openPositions u)) := ⟨0, by cases u; exacts [G.JH_pos, Nat.one_pos]⟩
abbrev Index (u : P ⊕ P) := A × (A → Fin (G.openPositions u))
def index (ρ : G.Rho) : ∀ u, A → G.Index u
  | .inl p, a => (a, G.activeAt ρ (.inl p))
  | .inr _, a => (a, fun _ => 0)
def indexPerm (ρ : G.Rho) : ∀ u, G.Index u → Perm (G.Q u)
  | .inl _, i => shift i.2 i.1
  | .inr h, i => shift (G.activeAt ρ (.inr h)) i.1
theorem indexPerm_index (ρ : G.Rho) (u a) : G.indexPerm ρ u (G.index ρ u a) = shift (G.activeAt ρ u) a := by
  cases u <;> rfl
variable [DecidableEq P]
theorem indexPerm_update {u w : P ⊕ P} (h : u.isLeft.toNat ≤ w.isLeft.toNat) (ρ : G.Rho) (r) :
    G.indexPerm (update ρ u r) w = G.indexPerm ρ w := by
  obtain p | h' := w
  · rfl
  obtain p | h'' := u
  · simp at h
  have : G.activeAt (update ρ (.inr h'') r) (.inr h') = G.activeAt ρ (.inr h') := funext fun i => by simp [activeAt]
  exact funext fun i => congrArg (shift · i.1) this
variable [Fintype A] [Fintype P] {r k : ℕ}
omit [DecidableEq P] in
theorem law_trueEntry (a : P ⊕ P → A) : (law fun (ρ : G.Rho) u => G.trueEntry ρ u (a u)) = unif G.Rho := by
  refine law_bijective (Finite.injective_iff_bijective.1 fun ρ ρ' h => ?_)
  have positions (u) : (ρ u).1 = (ρ' u).1 := (Prod.mk.inj (congrFun h u)).1
  have active (u) : G.activeAt ρ u = G.activeAt ρ' u := funext fun i => by cases u <;> exact positions _
  refine funext fun u => Prod.ext (positions u) ?_
  have masked := (Prod.mk.inj (congrFun h u)).2
  rwa [active, mul_right_inj] at masked
theorem approximable_encodePos (hk : Fintype.card (P ⊕ P) ≤ r * (k + 1))
    (holes : 4 * Fintype.card A ^ 3 * tolerance (Fintype.card A) 1 4 r ^ 2 ≤ G.JH)
    (pigeons : 4 * (Fintype.card A * G.JH ^ Fintype.card A) ^ 3 * tolerance (Fintype.card A) 1 4 r ^ 2 ≤ G.JP) :
    Approximable (unif G.Rho) G.encodePos k := by
  classical
  have hT := tolerance_pos (Fintype.card_pos (α := A)) Nat.one_pos 4 r
  refine approximable_of_tolerance (y := fun ρ a u => G.trueEntry ρ u (a u)) (C := fun y => .pi fun u => tableWith (y u))
    (μ := .pi fun u => unif (Fin (G.J u) × Perm (G.Q u))) (K := 1) (N := 4) le_rfl four_ne_zero hk ?density ?removal
    (sqrt_two_pow_mem _) ?junta
  case density => exact fun a => by simpa using DensityAtMost.of_eq ((G.law_trueEntry a).trans (unif_pi _))
  case removal => simpa using hasRemoval_tableWith (fun u => Fin (G.J u)) fun u => Perm (G.Q u)
  case junta =>
    intro f hf
    let τ (ρ : G.Rho) (u) (i : G.Index u) := tableWith ((ρ u).1, G.indexPerm ρ u i * (ρ u).2)
    have order (u w) (ne : u ≠ w) (h : u.isLeft.toNat ≤ w.isLeft.toNat) (ρ r) : τ (update ρ u r) w = τ ρ w := by
      simp only [τ, G.indexPerm_update h, update_of_ne ne.symm]
    have hides (ρ u) : Hides (unif _) (fun r => τ (update ρ u r) u) (unif _) 1 (4 / Fintype.card (Fin (G.J u))) := by
      simp only [τ, G.indexPerm_update le_rfl, update_self]
      exact hides_tableWith zero_le_one fun i => .of_eq (law_bijective (prodCongr (.refl _) (.mulLeft _)).bijective)
    have long (u) : 4 * Fintype.card (G.Index u) ^ 3 * tolerance (Fintype.card A) 1 4 r ^ 2 ≤ Fintype.card (Fin (G.J u)) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      cases u
      exacts [pigeons, by simpa [openPositions] using holes]
    have near := averaging _ order hides le_rfl ⟨by positivity, Nat.cast_inv_le_one (tolerance (Fintype.card A) 1 4 r)⟩
      (fun u => by exact_mod_cast long_enough hT (long u)) hf k
    simpa only [τ, indexPerm_index, ← unif_pi, Nat.cast_one, trueEntry] using near.rename G.index
def _root_.MonotoneMatching.densityBound (d JP : ℕ) : ℕ := (4 * (d * JP) ^ 2) ^ JP
theorem approximable_encodeNeg (hk : Fintype.card (P ⊕ P) ≤ r * (k + 1))
    (long : 16 * Fintype.card A ^ 3 * tolerance (Fintype.card A) (densityBound (Fintype.card A) G.JP) 600 r ^ 2 ≤ G.L)
    (ρ : G.Rho) : Approximable (.pi fun _ => layoutLaw _ _ _) (G.encodeNeg ρ) k := by
  have base : 0 < 4 * (Fintype.card A * G.JP) ^ 2 :=
    Nat.mul_pos four_pos (Nat.pow_pos (Nat.mul_pos Fintype.card_pos (G.JH_pos.trans_le G.JH_le)))
  have hK : 0 < densityBound (Fintype.card A) G.JP := Nat.pow_pos base
  have hT := tolerance_pos (Fintype.card_pos (α := A)) hK 600 r
  have bound (u) : (4 * Fintype.card (G.Q u × G.Q u) : ℝ) ^ Fintype.card (Fin (G.J u)) ≤ densityBound (Fintype.card A) G.JP := by
    have pairs : Fintype.card (G.Q u × G.Q u) ≤ (Fintype.card A * G.JP) ^ 2 := by
      rw [Fintype.card_prod, ← pow_two, Fintype.card_prod, Fintype.card_fin]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (G.J'_le u)) 2
    rw [Fintype.card_fin]
    exact_mod_cast (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 pairs) _).trans (Nat.pow_le_pow_right base (G.J_le u))
  refine approximable_of_tolerance (y := fun (κ : G.Kappa) b u => (κ u).showing (ρ u).1 (.only (G.truePair ρ u (b u))))
    (C := fun y => .pi fun u => tableIn (y u)) (μ := .pi fun u => (allowedLaw (G.Q u × G.Q u)).iid (Fin G.L)) (N := 600) (c₁ := 1)
    hK (by norm_num) hk ?density ?removal ⟨zero_le_one, one_le_pow₀ one_le_two⟩ ?junta
  case density => exact fun b => .pi_map fun u => (density_layoutLaw (ρ u).1 (.only (G.truePair ρ u (b u)))).mono (bound u)
  case removal => simpa using hasRemoval_tableIn (Fin G.L) fun u => G.Q u × G.Q u
  case junta =>
    refine fun f hf => averaging (τ := fun (κ : G.Kappa) u b => tableIn ((κ u).showing (ρ u).1 (.only (G.truePair ρ u b))))
      (ν := fun u => ((allowedLaw _).iid _).bind tableIn) (fun _ => 0) (fun u w ne _ κ r => ?_) (fun κ u => ?_)
      (Nat.one_le_cast.2 hK) ⟨by positivity, Nat.cast_inv_le_one _⟩ (fun _ => long_enough hT long) hf k
    · simp only [update_of_ne ne.symm]
    · simpa using hides_tableIn (L := Fin G.L) (ρ u).1 (G.truePair ρ u) (bound u)
end MonotoneMatching.Design
end

-- Shared/Algebra/Graphs/Matchings.lean
section
open Finset
namespace Bipartite
variable {L R E : Type*}
theorem exists_injOn [DecidableEq R] [Nonempty R] (N : L → Finset R) (A : Finset L) (h : ∀ S ⊆ A, #S ≤ #(S.biUnion N)) :
    ∃ f : L → R, Set.InjOn f A ∧ ∀ i ∈ A, f i ∈ N i := by
  classical
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective fun i : A => N i).1 fun S => by
    have := h (S.image Subtype.val) (image_subset_iff.2 fun i _ => i.2)
    rwa [card_image_of_injective _ Subtype.val_injective, image_biUnion] at this
  refine ⟨fun i => if hi : i ∈ A then f ⟨i, hi⟩ else Classical.arbitrary R, fun i (hi : i ∈ A) j (hj : j ∈ A) e => ?_,
    fun i hi => by simpa [hi] using hf ⟨i, hi⟩⟩
  simpa [hi, hj, inj.eq_iff] using e
theorem exists_injOn_of_defect [DecidableEq R] [Nonempty R] (N : L → Finset R) (A : Finset L) (d : ℕ)
    (h : ∀ S ⊆ A, #S ≤ #(S.biUnion N) + d) : ∃ B ⊆ A, #A ≤ #B + d ∧ ∃ f : L → R, Set.InjOn f B ∧ ∀ i ∈ B, f i ∈ N i := by
  classical
  have : Nonempty (R ⊕ ℕ) := ⟨.inr 0⟩
  obtain ⟨f, inj, hf⟩ := exists_injOn (fun i => (N i).disjSum (range d)) A fun S hS => by
    obtain rfl | ⟨i, hi⟩ := S.eq_empty_or_nonempty
    · simp
    refine (h S hS).trans (le_trans (by simp) (card_le_card (s := (S.biUnion N).disjSum (range d)) ?_))
    rintro (j | j) <;> simp
    exact fun hj => ⟨⟨i, hi⟩, hj⟩
  have left (i) : ∃ j, (∃ j, f i = .inl j) → f i = .inl j := by
    by_cases h : ∃ j, f i = .inl j
    exacts [h.imp fun _ e _ => e, ⟨Classical.arbitrary R, fun e => (h e).elim⟩]
  choose g hg using left
  refine ⟨{i ∈ A | ∃ j, f i = .inl j}, filter_subset _ _, ?_, g, fun i hi j hj e => ?_, fun i hi => ?_⟩
  · rw [← card_filter_add_card_filter_not (s := A) fun i => ∃ j, f i = .inl j]
    refine Nat.add_le_add_left ((card_le_card_of_injOn (t := (range d).image .inr) f (fun i hi => ?_)
      (inj.mono fun i hi => (mem_filter.1 hi).1)).trans (card_image_le.trans_eq (card_range d))) _
    obtain ⟨hi, no⟩ := mem_filter.1 hi
    have := hf i hi
    cases e : f i <;> simp_all
  · obtain ⟨hi, ei⟩ := mem_filter.1 hi
    obtain ⟨hj, ej⟩ := mem_filter.1 hj
    exact inj hi hj (by rw [hg i ei, hg j ej, e])
  · obtain ⟨hi, ei⟩ := mem_filter.1 hi
    simpa [hg i ei] using hf i hi
theorem exists_matching_of_regular [Fintype L] [Fintype E] [DecidableEq L] [DecidableEq R] (left : E → L) (right : E → R)
    {d : ℕ} (hd : 0 < d) (hL : ∀ i, d ≤ #{e | left e = i}) (hR : ∀ j, #{e | right e = j} ≤ d) :
    ∃ m : L → E, (∀ i, left (m i) = i) ∧ Function.Injective fun i => right (m i) := by
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective fun i => image right {e | left e = i}).1 fun S =>
    Nat.le_of_mul_le_mul_right (c := d) (calc
      #S * d = ∑ _i ∈ S, d := by simp
      _ ≤ ∑ i ∈ S, #{e | left e = i} := sum_le_sum fun i _ => hL i
      _ ≤ ∑ j ∈ S.biUnion fun i => image right {e | left e = i}, #{e | right e = j} := by
        simp only [card_filter]
        rw [sum_comm, sum_comm (t := univ (α := E))]
        refine sum_le_sum fun e _ => ?_
        rw [sum_ite_eq, sum_ite_eq]
        split_ifs with h₁ h₂ <;> first | omega | exact (h₂ (mem_biUnion.2 ⟨_, h₁, mem_image_of_mem _ (by simp)⟩)).elim
      _ ≤ _ := (sum_le_sum fun j _ => hR j).trans (by simp)) hd
  choose m h₁ h₂ using fun i => mem_image.1 (hf i)
  exact ⟨m, fun i => (mem_filter.1 (h₁ i)).2, by simpa only [h₂]⟩
theorem mendelsohn_dulmage {A : Set L} {B : Set R} {f : L → R} {g : R → L} (hf : A.InjOn f) (hg : B.InjOn g) :
    ∃ M : L → R → Prop, (∀ a b, M a b → a ∈ A ∧ f a = b ∨ b ∈ B ∧ g b = a) ∧
      (∀ a b a' b', M a b → M a' b' → (a = a' ↔ b = b')) ∧ (∀ a ∈ A, ∃ b, M a b) ∧ ∀ b ∈ B, ∃ a, M a b := by
  let Φ (X : L → Prop) (a : L) : Prop := a ∈ A ∧ ∀ b ∈ B, g b = a → ∃ a', X a' ∧ f a' = b
  have mono {X Y : L → Prop} (h : ∀ a, X a → Y a) (a) (ha : Φ X a) : Φ Y a :=
    ⟨ha.1, fun b hb e => (ha.2 b hb e).imp fun _ => And.imp_left (h _)⟩
  obtain ⟨X, hX⟩ : ∃ X : L → Prop, ∀ a, X a ↔ a ∈ A ∧ ∀ b ∈ B, g b = a → ∃ a', X a' ∧ f a' = b := by
    let X (a : L) : Prop := ∃ Y : L → Prop, (∀ a, Y a → Φ Y a) ∧ Y a
    have up (a) : X a → Φ X a := fun ⟨Y, hY, ha⟩ => mono (fun _ h => ⟨Y, hY, h⟩) a (hY a ha)
    exact ⟨X, fun a => ⟨up a, fun h => ⟨Φ X, mono up, h⟩⟩⟩
  refine ⟨fun a b => X a ∧ f a = b ∨ (b ∈ B ∧ ¬∃ a', X a' ∧ f a' = b) ∧ g b = a,
    fun a b => Or.imp (And.imp_left fun h => ((hX a).1 h).1) (And.imp_left And.left), ?_, fun a ha => ?_, fun b hb => ?_⟩
  · rintro a b a' b' (⟨h, rfl⟩ | ⟨h, rfl⟩) (⟨h', rfl⟩ | ⟨h', rfl⟩)
    · exact ⟨congrArg f, hf ((hX _).1 h).1 ((hX _).1 h').1⟩
    · exact iff_of_false (fun e => h'.2 (((hX _).1 h).2 _ h'.1 e.symm)) fun e => h'.2 ⟨_, h, e⟩
    · exact iff_of_false (fun e => h.2 (((hX _).1 h').2 _ h.1 e)) fun e => h.2 ⟨_, h', e.symm⟩
    · exact ⟨hg h.1 h'.1, congrArg g⟩
  · by_contra no
    exact no ⟨f a, .inl ⟨(hX a).2 ⟨ha, fun b hb e => by_contra fun h => no ⟨b, .inr ⟨⟨hb, h⟩, e⟩⟩⟩, rfl⟩⟩
  · by_cases h : ∃ a', X a' ∧ f a' = b
    exacts [h.imp fun _ => .inl, ⟨g b, .inr ⟨⟨hb, h⟩, rfl⟩⟩]
end Bipartite
theorem Function.Involutive.exists_coloring {P : Type*} [Finite P] {φ ψ : P → P} (hφ : φ.Involutive) (hψ : ψ.Involutive)
    (nφ : ∀ p, φ p ≠ p) (nψ : ∀ p, ψ p ≠ p) : ∃ c : P → Bool, ∀ p, c (φ p) = (!c p) ∧ c (ψ p) = !c p := by
  let σ := φ ∘ ψ
  have inj : σ.Injective := hφ.injective.comp hψ.injective
  have far (k : ℕ) : (∀ p, σ^[k] p ≠ φ p) ∧ ∀ p, σ^[k + 1] p ≠ φ p := by
    induction k with
    | zero => exact ⟨fun p => (nφ p).symm, fun p => hφ.injective.ne (nψ p)⟩
    | succ k ih =>
      refine ⟨ih.2, fun p e => ih.1 (σ p) (inj ?_)⟩
      rw [iterate_succ_apply', iterate_succ_apply] at e
      rw [e]; simp only [σ, comp, hφ _, hψ _]
  let orbits : Setoid P := ⟨fun p q => ∃ a b, σ^[a] p = σ^[b] q, fun _ => ⟨0, 0, rfl⟩, fun ⟨a, b, e⟩ => ⟨b, a, e.symm⟩,
    fun ⟨a, b, e⟩ ⟨c, d, e'⟩ => ⟨c + a, b + d, by
      rw [iterate_add_apply, iterate_add_apply, e, ← e', ← iterate_add_apply, ← iterate_add_apply, add_comm]⟩⟩
  obtain ⟨n, ⟨number⟩⟩ := Finite.exists_equiv_fin (Quotient orbits)
  obtain ⟨o, ho⟩ : ∃ o : P → Fin n, ∀ p q, o p = o q ↔ ∃ a b, σ^[a] p = σ^[b] q :=
    ⟨fun p => number (Quotient.mk _ p), fun p q => number.injective.eq_iff.trans Quotient.eq⟩
  have step (p) : o (φ (ψ p)) = o p := (ho _ _).2 ⟨0, 1, rfl⟩
  refine ⟨fun p => o p < o (φ p), fun p => ?_⟩
  have ne : o p ≠ o (φ p) := fun e => by
    obtain ⟨a, b, e⟩ := (ho _ _).1 e
    obtain h | h := le_total a b <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h <;> rw [iterate_add_apply] at e
    · exact (far k).1 (φ p) (by rw [hφ]; exact (inj.iterate _ e).symm)
    · exact (far k).1 p (inj.iterate _ e)
  simp only [hφ p, step, ← step (ψ p), hψ p, and_self]
  grind
theorem Flow.exists_balanced_orientation {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (tail head : E → V)
    (h : ∀ v, Even (#{e | tail e = v} + #{e | head e = v})) : ∃ flip : E → Bool, ∀ v,
      #{e | (if flip e then head e else tail e) = v} = #{e | (if flip e then tail e else head e) = v} := by
  have half (v) : ∃ b : ℤ, netOut tail head (fun _ => 1) v = 2 * b := by
    obtain ⟨k, hk⟩ := h v
    exact ⟨k - #{e | head e = v}, by simp only [netOut, sum_const, nsmul_eq_mul, mul_one]; omega⟩
  choose b hb using half
  have sum (S) := sum_netOut tail head (fun _ => (1 : ℤ)) S
  simp only [hb, ← mul_sum, capacity, sum_const, nsmul_eq_mul, mul_one] at sum
  obtain ⟨f, hf, hn⟩ := exists_feasible tail head (l := fun _ => 0) (u := fun _ => 1) (b := b) (by simp)
    (by simpa using sum univ) fun S => by
      have := sum S
      simp only [capacity, sum_const, nsmul_eq_mul, mul_one, mul_zero]; omega
  refine ⟨fun e => f e = 1, fun v => Nat.cast_injective (R := ℤ) (sub_eq_zero.1 ?_)⟩
  rw [← sub_eq_zero.2 (hb v), ← hn v]
  simp only [netOut, card_filter, sum_filter, Nat.cast_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  obtain h | h : f e = 0 ∨ f e = 1 := by have := hf e; omega
  all_goals by_cases h₁ : tail e = v <;> by_cases h₂ : head e = v <;> simp [h, h₁, h₂]
end

-- MonotoneMatching/Graph/Hall.lean
section
namespace MonotoneMatching
open Finset Equiv
variable {A P : Type} {π : A → Perm P}
theorem nb_involutive (i : A) : Function.Involutive (nb π · i) := by
  rintro (p | h) <;> simp [nb]
theorem isLeft_nb (u : P ⊕ P) (i : A) : (nb π u i).isLeft = !u.isLeft := by
  cases u <;> rfl
structure IsMatching (π : A → Perm P) (M : P ⊕ P → A → Prop) : Prop where
  symm : ∀ {u i}, M u i → M (nb π u i) i
  unique : ∀ {u i j}, M u i → M u j → i = j
theorem IsMatching.union {M M' : P ⊕ P → A → Prop} (h : IsMatching π M) (h' : IsMatching π M')
    (disjoint : ∀ {u i j}, M u i → ¬M' u j) : IsMatching π fun u i => M u i ∨ M' u i where
  symm := Or.imp h.symm h'.symm
  unique := by
    rintro u i j (hi | hi) (hj | hj)
    exacts [h.unique hi hj, (disjoint hi hj).elim, (disjoint hj hi).elim, h'.unique hi hj]
def OnSide (side : Bool) (S : Finset (P ⊕ P)) : Prop := ∀ u ∈ S, u.isLeft = side
variable [Fintype A] [DecidableEq P] {S F : Finset (P ⊕ P)} {side : Bool}
def neighborhood (π : A → Perm P) (S : Finset (P ⊕ P)) : Finset (P ⊕ P) := S.biUnion fun u => univ.image (nb π u)
theorem mem_neighborhood {w : P ⊕ P} : w ∈ neighborhood π S ↔ ∃ u ∈ S, ∃ i, nb π u i = w := by
  simp only [neighborhood, mem_biUnion, mem_image, mem_univ, true_and]
theorem OnSide.neighborhood (h : OnSide side S) : OnSide (!side) (neighborhood π S) := fun w hw => by
  obtain ⟨u, hu, i, rfl⟩ := mem_neighborhood.1 hw
  rw [isLeft_nb, h u hu]
theorem Expands.le_card_neighborhood [Fintype P] (h : Expands π) (hS : OnSide side S) (small : 9 * #S ≤ Fintype.card P) :
    3 * #S ≤ #(neighborhood π S) := by
  cases side
  · obtain ⟨T, rfl⟩ : ∃ T : Finset P, S = T.map .inr :=
      ⟨S.toRight, by ext (p | p); exacts [by simpa using hS (.inl p), by simp]⟩
    rw [card_map] at small ⊢
    refine (h.holes T small).trans (card_le_card_of_injOn .inl (fun p hp => ?_) Sum.inl_injective.injOn)
    simpa [mem_neighborhood, nb] using hp
  · obtain ⟨T, rfl⟩ : ∃ T : Finset P, S = T.map .inl :=
      ⟨S.toLeft, by ext (p | p); exacts [by simp, by simpa using hS (.inr p)]⟩
    rw [card_map] at small ⊢
    refine (h.pigeons T small).trans (card_le_card_of_injOn .inr (fun p hp => ?_) Sum.inr_injective.injOn)
    simpa [mem_neighborhood, nb] using hp
theorem IsMatching.card_le [Nonempty A] {M : P ⊕ P → A → Prop} (hM : IsMatching π M)
    (matched : ∀ u ∈ S, ∃ i, M u i ∧ nb π u i ∈ F) : #S ≤ #(neighborhood π S ∩ F) := by
  choose! color inM inF using matched
  refine card_le_card_of_injOn (fun u => nb π u (color u)) (fun u hu => ?_) fun u hu u' hu' same => ?_
  · exact mem_inter.2 ⟨mem_neighborhood.2 ⟨u, hu, _, rfl⟩, inF u hu⟩
  · replace same : nb π u (color u) = nb π u' (color u') := same
    have : color u = color u' := hM.unique (same ▸ hM.symm (inM u hu)) (hM.symm (inM u' hu'))
    rw [this] at same
    exact (nb_involutive _).injective same
theorem exists_matching_of_hall [Nonempty A] [Nonempty P] (hSF : S ⊆ F)
    (hall : ∀ side, ∀ S' ⊆ S, OnSide side S' → #S' ≤ #(neighborhood π S' ∩ F)) :
    ∃ M, IsMatching π M ∧ (∀ {u i}, M u i → u ∈ F) ∧ ∀ u ∈ S, ∃ i, M u i := by
  have oneSide (side : Bool) :=
    Bipartite.exists_injOn (fun u => univ.image (nb π u) ∩ F) {u ∈ S | u.isLeft = side} fun S' hS' => by
      rw [← biUnion_inter]
      exact hall side S' (hS'.trans (filter_subset _ _)) fun u hu => (mem_filter.1 (hS' hu)).2
  choose partner injective adjacent using oneSide
  obtain ⟨R, origin, oneToOne, coversPigeons, coversHoles⟩ := Bipartite.mendelsohn_dulmage (injective true) (injective false)
  simp only [mem_coe, mem_filter, mem_inter, mem_image, mem_univ, true_and] at adjacent origin coversPigeons coversHoles
  have edge (a b) (hab : R a b) : ∃ i, nb π a i = b ∧ a.isLeft = true ∧ a ∈ F ∧ b ∈ F := by
    obtain ⟨ha, rfl⟩ | ⟨hb, rfl⟩ := origin a b hab
    · obtain ⟨⟨i, hi⟩, hF⟩ := adjacent true a ha
      exact ⟨i, hi, ha.2, hSF ha.1, hF⟩
    · obtain ⟨⟨i, hi⟩, hF⟩ := adjacent false b hb
      exact ⟨i, by rw [← hi]; exact nb_involutive i b, by rw [← hi, isLeft_nb, hb.2]; rfl, hF, hSF hb.1⟩
  choose! color joins pigeon inF inF' using edge
  have hole (a b) (hab : R a b) : b.isLeft ≠ true := by rw [← joins a b hab, isLeft_nb, pigeon a b hab]; decide
  refine ⟨fun u i => ∃ a b, R a b ∧ i = color a b ∧ (u = a ∨ u = b), ⟨?_, ?_⟩, ?_, fun u hu => ?_⟩
  · rintro u _ ⟨a, b, hab, rfl, ends⟩
    refine ⟨a, b, hab, rfl, ends.symm.imp ?_ ?_⟩ <;> rintro rfl
    exacts [(nb_involutive _).eq_iff.2 (joins a u hab).symm, joins u b hab]
  · rintro u _ _ ⟨a, b, hab, rfl, rfl | rfl⟩ ⟨a', b', hab', rfl, rfl | rfl⟩
    · rw [(oneToOne _ _ _ _ hab hab').1 rfl]
    · exact (hole _ _ hab' (pigeon _ _ hab)).elim
    · exact (hole _ _ hab (pigeon _ _ hab')).elim
    · rw [(oneToOne _ _ _ _ hab hab').2 rfl]
  · rintro u _ ⟨a, b, hab, rfl, rfl | rfl⟩
    exacts [inF _ _ hab, inF' _ _ hab]
  · cases side : u.isLeft
    · obtain ⟨a, hab⟩ := coversHoles u ⟨hu, side⟩
      exact ⟨_, a, u, hab, rfl, .inr rfl⟩
    · obtain ⟨b, hab⟩ := coversPigeons u ⟨hu, side⟩
      exact ⟨_, u, b, hab, rfl, .inl rfl⟩
end MonotoneMatching
end

-- MonotoneMatching/Graph/Strategy.lean
section
namespace MonotoneMatching
open Finset Equiv
variable {A P : Type} {π : A → Perm P} {h₀ : P} {S S' T T' : Finset (P ⊕ P)} {z z' : P ⊕ P → A} {M : P ⊕ P → A → Prop}
structure Explains (π : A → Perm P) (h₀ : P) (T : Finset (P ⊕ P)) (z : P ⊕ P → A) (S : Finset (P ⊕ P))
    (M : P ⊕ P → A → Prop) : Prop extends IsMatching π M where
  avoids : ∀ {u i}, M u i → u ≠ .inr h₀
  contains : ∀ u ∈ T, u ≠ .inr h₀ → M u (z u)
  covers : ∀ u ∈ S, u ≠ .inr h₀ → ∃ i, M u i
theorem Explains.mono (h : Explains π h₀ T z S M) (hT : T' ⊆ T) (hz : z' ∈ cube T' z) (hS : S' ⊆ S) :
    Explains π h₀ T' z' S' M :=
  { h with
    contains := fun u hu ne => hz u hu ▸ h.contains u (hT hu) ne
    covers := fun u hu => h.covers u (hS hu) }
theorem Explains.not_violates {p : P} {i : A} (h : Explains π h₀ T z S M) (hp : .inl p ∈ S) (hh : .inr (π i p) ∈ S) :
    ∃ z' ∈ cube T z, ¬Violates π h₀ z' (p, i) := by
  classical
  let z' (u : P ⊕ P) : A := if hu : ∃ j, M u j then hu.choose else z u
  have selects {u j} (hu : ∃ j, M u j) : z' u = j ↔ M u j := by
    rw [show z' u = hu.choose from dif_pos hu]
    exact ⟨fun eq => eq ▸ hu.choose_spec, h.unique hu.choose_spec⟩
  refine ⟨z', fun u hu => ?_, not_not.2 ?_⟩
  · by_cases matched : ∃ j, M u j
    · exact (selects matched).2 (h.contains u hu (h.avoids matched.choose_spec))
    · exact dif_neg matched
  · rw [selects (h.covers _ hp Sum.inl_ne_inr)]
    constructor
    · exact fun edge => ⟨fun eq => h.avoids (h.symm edge) (congrArg Sum.inr eq), (selects ⟨i, h.symm edge⟩).2 (h.symm edge)⟩
    · rintro ⟨ne, selected⟩
      simpa [nb] using h.symm ((selects (h.covers _ hh (Sum.inr_injective.ne ne))).1 selected)
variable [DecidableEq P]
def taken (π : A → Perm P) (h₀ : P) (T : Finset (P ⊕ P)) (z : P ⊕ P → A) : Finset (P ⊕ P) :=
  insert (.inr h₀) ((T.erase (.inr h₀)).biUnion fun u => {u, nb π u (z u)})
theorem mem_taken {w : P ⊕ P} :
    w ∈ taken π h₀ T z ↔ w = .inr h₀ ∨ ∃ u, (u ≠ .inr h₀ ∧ u ∈ T) ∧ (w = u ∨ w = nb π u (z u)) := by
  simp only [taken, mem_insert, mem_biUnion, mem_erase, mem_singleton]
theorem OnSide.card_inter_taken_le {side : Bool} (hS : OnSide side S) : #(S ∩ taken π h₀ T z) ≤ #T + 1 := by
  have : S ∩ taken π h₀ T z ⊆ insert (.inr h₀) (T.image fun u => if u.isLeft = side then u else nb π u (z u)) := by
    intro w hw
    obtain rfl := hS w (mem_inter.1 hw).1
    refine mem_insert.2 ((mem_taken.1 (mem_inter.1 hw).2).imp_right ?_)
    rintro ⟨u, ⟨-, hu⟩, ends⟩
    exact mem_image.2 ⟨u, hu, by obtain rfl | rfl := ends <;> simp only [isLeft_nb, Bool.eq_not_self, ite_true, ite_false]⟩
  exact (card_le_card this).trans ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))
theorem Explains.nb_mem_taken (h : Explains π h₀ T z S M) {w : P ⊕ P} {i : A} (edge : M w i) (hw : w ∈ taken π h₀ T z) :
    nb π w i ∈ taken π h₀ T z := by
  obtain ⟨u, hu, ends⟩ := (mem_taken.1 hw).resolve_left (h.avoids edge)
  have answer := h.contains u hu.2 hu.1
  refine mem_taken.2 (.inr ⟨u, hu, ends.symm.imp ?_ ?_⟩) <;> rintro rfl
  · rw [h.unique edge (h.symm answer)]
    exact nb_involutive _ u
  · rw [h.unique edge answer]
variable [Fintype A] [Nonempty A] [Fintype P]
def Plausible (π : A → Perm P) (h₀ : P) (T : Finset (P ⊕ P)) (z : P ⊕ P → A) : Prop :=
  ∀ S : Finset (P ⊕ P), 9 * #S ≤ Fintype.card P → ∃ M, Explains π h₀ T z S M
theorem Expands.plausible (h : Expands π) (tiny : ∀ S : Finset (P ⊕ P), 2 * #S ≤ #T → ∃ M, Explains π h₀ T z S M) :
    Plausible π h₀ T z := by
  intro S small
  have : Nonempty P := ⟨h₀⟩
  have hall (side S') (hS' : S' ⊆ S ∩ (taken π h₀ T z)ᶜ) (oneSide : OnSide side S') :
      #S' ≤ #(neighborhood π S' ∩ (taken π h₀ T z)ᶜ) := by
    by_cases size : 2 * #S' ≤ #T
    · obtain ⟨M, hM⟩ := tiny S' size
      refine hM.card_le fun u hu => ?_
      have free := mem_compl.1 (mem_inter.1 (hS' hu)).2
      obtain ⟨i, edge⟩ := hM.covers u hu fun closed => free (mem_taken.2 (.inl closed))
      refine ⟨i, edge, mem_compl.2 fun partner => free ?_⟩
      simpa only [nb_involutive i u] using hM.nb_mem_taken (hM.symm edge) partner
    · have := card_le_card (hS'.trans inter_subset_left)
      have expands := h.le_card_neighborhood oneSide (by omega)
      have few : #(neighborhood π S' ∩ taken π h₀ T z) ≤ #T + 1 := oneSide.neighborhood.card_inter_taken_le
      have split := card_inter_add_card_sdiff (neighborhood π S') (taken π h₀ T z)
      rw [sdiff_eq_inter_compl] at split
      omega
  obtain ⟨M₀, hM₀⟩ := tiny ∅ (Nat.zero_le _)
  obtain ⟨M₁, hM₁, free, covers⟩ := exists_matching_of_hall inter_subset_right hall
  have answers : IsMatching π fun u i => M₀ u i ∧ u ∈ taken π h₀ T z :=
    ⟨fun hu => ⟨hM₀.symm hu.1, hM₀.nb_mem_taken hu.1 hu.2⟩, fun hi hj => hM₀.unique hi.1 hj.1⟩
  refine ⟨_, answers.union hM₁ fun hi hj => mem_compl.1 (free hj) hi.2, ?avoids, ?contains, ?covers⟩
  case avoids =>
    rintro u i (edge | edge)
    exacts [hM₀.avoids edge.1, fun closed => mem_compl.1 (free edge) (mem_taken.2 (.inl closed))]
  case contains => exact fun u hu ne => .inl ⟨hM₀.contains u hu ne, mem_taken.2 (.inr ⟨u, ⟨ne, hu⟩, .inl rfl⟩)⟩
  case covers =>
    intro w hw ne
    by_cases isTaken : w ∈ taken π h₀ T z
    · obtain ⟨u, hu, rfl | rfl⟩ := (mem_taken.1 isTaken).resolve_left ne
      exacts [⟨_, .inl ⟨hM₀.contains _ hu.2 hu.1, isTaken⟩⟩, ⟨_, .inl ⟨hM₀.symm (hM₀.contains _ hu.2 hu.1), isTaken⟩⟩]
    · exact (covers w (mem_inter.2 ⟨hw, mem_compl.2 isTaken⟩)).imp fun _ => .inr
theorem Expands.answer_one (h : Expands π) {k : ℕ} (hk : 9 * (Fintype.card A * (2 * k + 1) + 1) ≤ Fintype.card P)
    (plausible : Plausible π h₀ T z) {u : P ⊕ P} (new : u ∉ T) (few : #(insert u T) ≤ 4 * k) :
    ∃ i, Plausible π h₀ (insert u T) (Function.update z u i) := by
  by_contra! stuck
  have (i : A) := mt h.plausible (stuck i)
  push Not at this
  choose obstacle tiny blocks using this
  have size : #(insert u (univ.biUnion obstacle)) ≤ Fintype.card A * (2 * k + 1) + 1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (card_biUnion_le_card_mul _ _ _ fun i _ => by have := tiny i; omega))
  obtain ⟨M, hM⟩ := plausible (insert u (univ.biUnion obstacle)) (by omega)
  obtain ⟨i, answer⟩ : ∃ i, u ≠ .inr h₀ → M u i := by
    by_cases closed : u = .inr h₀
    · exact ⟨Classical.arbitrary A, fun ne => (ne closed).elim⟩
    · exact (hM.covers u (mem_insert_self _ _) closed).imp fun _ edge _ => edge
  refine blocks i M ⟨hM.toIsMatching, hM.avoids, fun w hw => ?_, fun w hw => ?_⟩
  · obtain rfl | old := mem_insert.1 hw
    · rwa [Function.update_self]
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem old new)]
      exact hM.contains w old
  · exact hM.covers w (mem_insert_of_mem (mem_biUnion.2 ⟨i, mem_univ _, hw⟩))
theorem Expands.exists_liar (h : Expands π) (h₀ : P) {k : ℕ} (hk : 9 * (Fintype.card A * (2 * k + 1) + 1) ≤ Fintype.card P) :
    Nonempty (Liar (Violates π h₀) (4 * k)) := by
  refine ⟨Plausible π h₀, ?start, ?forget, ?answer, ?not_caught⟩
  case start =>
    refine fun z => h.plausible fun S hS => ⟨fun _ _ => False, ⟨id, False.elim⟩, False.elim, by simp, ?_⟩
    obtain rfl : S = ∅ := by simpa using hS
    simp
  case forget => exact fun plausible hT hz S small => (plausible S small).imp fun _ hM => hM.mono hT hz subset_rfl
  case answer =>
    intro T z T' plausible hT
    obtain ⟨E, disjoint, rfl⟩ : ∃ E, Disjoint E T ∧ T' = E ∪ T := ⟨T' \ T, sdiff_disjoint, (sdiff_union_of_subset hT).symm⟩
    clear hT
    induction E using Finset.induction with
    | empty => exact fun _ => ⟨z, self_mem_cube T z, by rwa [empty_union]⟩
    | insert u E new ih =>
      rw [disjoint_insert_left] at disjoint
      rw [insert_union]
      intro few
      obtain ⟨z', hz', plausible'⟩ := ih disjoint.2 ((card_le_card (subset_insert _ _)).trans few)
      obtain ⟨i, hi⟩ := h.answer_one hk plausible' (by simp [new, disjoint.1]) few
      exact ⟨_, fun w hw => (Function.update_of_ne (ne_of_mem_of_not_mem hw disjoint.1) _ _).trans (hz' w hw), hi⟩
  case not_caught =>
    rintro T z ⟨p, i⟩ plausible -
    have : 0 < Fintype.card A * (2 * k + 1) := Nat.mul_pos Fintype.card_pos (Nat.succ_pos _)
    obtain ⟨M, hM⟩ := plausible {.inl p, .inr (π i p)} (by rw [card_pair Sum.inl_ne_inr]; omega)
    exact hM.not_violates (by simp) (by simp)
end MonotoneMatching
end

-- MonotoneMatching/Lifting/Labeling.lean
section
namespace MonotoneMatching
open Finset
variable {V A R X : Type} [Fintype V] {k s : ℕ}
structure Tracks (k : ℕ) (encode : (V → A) → Law X) (S : Fin s → Set X) (D : Fin s → Set (V → A)) : Prop where
  dnf : ∀ g, IsDNF k (D g)
  sound : ∀ g, D g ⊆ possible encode (S g)
  full : ∀ g, (∀ x, x ∈ S g) → ∀ a, a ∈ D g
  cover : ∀ g (G : Set (Fin s)), (∀ g' ∈ G, g' < g) → (∀ x ∈ S g, ∃ g' ∈ G, x ∈ S g') → ∀ a ∈ D g, ∃ g' ∈ G, a ∈ D g'
omit [Fintype V] in
theorem Tracks.subset {encode : (V → A) → Law X} {S : Fin s → Set X} {D : Fin s → Set (V → A)} (h : Tracks k encode S D)
    {g g' : Fin s} (earlier : g' < g) (hS : S g ⊆ S g') : D g ⊆ D g' := fun a ha => by
  simpa using h.cover g {g'} (by simpa) (fun x hx => ⟨g', rfl, hS hx⟩) a ha
theorem Approximable.tracks {ρ : Law R} {encode : R → (V → A) → Law X} (h : Approximable ρ encode k) (hs : s ≤ 2 ^ Fintype.card V)
    (S : Fin s → Set X) : (ρ.pr fun r => ¬∃ D, Tracks k (encode r) S D) ≤ 3 / 2 ^ Fintype.card V := by
  obtain ⟨ν, δ, dnf, full⟩ := h
  choose remove few approximates using dnf
  replace hs : (s : ℝ) ≤ 2 ^ Fintype.card V := by exact_mod_cast hs
  obtain ⟨deleted, zero, succ⟩ : ∃ deleted : ℕ → Set X, deleted 0 = ∅ ∧
      ∀ g : Fin s, deleted (g + 1) = deleted g ∪ remove (S g \ deleted g) :=
    ⟨Nat.rec ∅ fun n Z => if h : n < s then Z ∪ remove (S ⟨n, h⟩ \ Z) else Z, rfl, fun g => dif_pos g.2⟩
  have grows {m n} (hmn : m ≤ n) (hn : n ≤ s) : deleted m ⊆ deleted n := by
    induction hmn with
    | refl => exact subset_rfl
    | @step n _ ih => exact (ih (by omega)).trans (succ ⟨n, hn⟩ ▸ Set.subset_union_left)
  have measure (n) (hn : n ≤ s) : ν.pr (· ∈ deleted n) ≤ n * (δ / 2 ^ Fintype.card V) := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      rw [succ ⟨n, hn⟩, Nat.cast_succ, add_one_mul]
      exact (ν.pr_or_le _ _).trans (add_le_add (ih (by omega)) (few _))
  have all_possible := full (deleted s) <| (measure s le_rfl).trans <|
    (mul_le_mul_of_nonneg_right hs ((ν.pr_nonneg _).trans (few ∅))).trans_eq (by field_simp)
  have all_dnfs := (ρ.pr_exists_le_card_mul_const fun g : Fin s => approximates (S g \ deleted g)).trans <|
    mul_le_mul_of_nonneg_right (b := (Fintype.card (Fin s) : ℝ)) (c := 2 ^ Fintype.card V) (by simpa using hs) (by positivity)
  refine (ρ.pr_le_add fun r fails => ?_).trans ((add_le_add all_possible all_dnfs).trans_eq ?_)
  · by_contra good
    simp only [not_or, not_exists_not] at good
    choose D narrow lower upper using good.2
    have kept {g : Fin s} {n : ℕ} {a x} (hg : g < n) (hn : n ≤ s) (hx : x ∈ (encode r a).support) (mem : x ∈ S g)
        (h : x ∉ deleted n) : a ∈ D g := by
      have h' := mt (@grows (g + 1) n hg hn x) h
      rw [succ, Set.mem_union, not_or] at h'
      exact lower g ⟨x, hx, ⟨mem, h'.1⟩, h'.2⟩
    refine fails ⟨D, narrow, fun g a ha => ?_, fun g all a => ?_, fun g G earlier covered a ha => ?_⟩
    · obtain ⟨x, hx, mem, -⟩ := upper g ha
      exact ⟨x, hx, mem⟩
    · obtain ⟨x, hx, h⟩ := good.1 a
      exact kept g.2 le_rfl hx (all x) h
    · obtain ⟨x, hx, mem, h⟩ := upper g ha
      obtain ⟨g', hg', mem'⟩ := covered x mem
      exact ⟨g', hg', kept (earlier g' hg') g.2.le hx mem' h⟩
  · rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    field_simp
    norm_num
variable [AddCommGroup A] {K Ξ ι Constraint : Type}
structure Hiding (Violates : (V → A) → Constraint → Prop) (k : ℕ) (positive : K → Ξ → Set ι) (negative : R → X → Set ι) where
  lawκ : Law K
  lawρ : Law R
  encodePos : R → (V → A) → Law Ξ
  encodeNeg : R → K → (V → A) → Law X
  approximablePos : Approximable lawρ encodePos k
  approximableNeg : ∀ ρ, Approximable lawκ (encodeNeg ρ) k
  conflict : ∀ κ ρ a, ∀ ξ ∈ (encodePos ρ a).support, ∀ i ∈ positive κ ξ,
    ∃ c, ∀ b, ∀ x ∈ (encodeNeg ρ κ b).support, i ∉ negative ρ x → Violates (a + b) c
theorem Hiding.size_gt {Violates : (V → A) → Constraint → Prop} {positive : K → Ξ → Set ι} {negative : R → X → Set ι}
    (G : Hiding Violates k positive negative) (liar : Liar Violates (4 * k)) (hv : 3 ≤ Fintype.card V) {C : MonotoneCircuit ι}
    (accepts : ∀ κ ξ, C.Accepts (positive κ ξ)) (rejects : ∀ ρ x, ¬C.Accepts (negative ρ x)) : 2 ^ Fintype.card V < C.size := by
  by_contra! small
  obtain ⟨⟨κ, ρ⟩, ⟨pos, hpos⟩, neg, hneg⟩ : ∃ p : K × R,
      (∃ D, Tracks k (G.encodePos p.2) (fun g => {ξ | C.Fires (positive p.1 ξ) g}) D) ∧
        ∃ D, Tracks k (G.encodeNeg p.2 p.1) (fun g => {x | ¬C.Fires (negative p.2 x) g}) D := by
    by_contra never
    have failsPos := G.lawκ.ex_le_const fun κ => G.approximablePos.tracks small fun g => {ξ | C.Fires (positive κ ξ) g}
    have failsNeg := G.lawρ.ex_le_const fun ρ => (G.approximableNeg ρ).tracks small fun g => {x | ¬C.Fires (negative ρ x) g}
    have always := (G.lawκ.prod G.lawρ).pr_le_add (E := fun _ => True) fun p _ => not_and_or.1 (not_exists.1 never p)
    rw [Law.pr_true, Law.pr_prod, Law.pr_prod'] at always
    have : (3 : ℝ) / 2 ^ Fintype.card V ≤ 3 / 2 ^ 3 := by gcongr; norm_num
    linarith
  refine liar.no_labeling (C := C)
    { pos, neg, pos_dnf := hpos.dnf, neg_dnf := hneg.dnf
      output := fun a => ⟨hpos.full _ (accepts κ) a, hneg.full _ (rejects ρ) a⟩
      or := fun g s h => ?_, and := fun g s h => ?_, input := fun g i h a ha => ?_ }
  · have earlier : ∀ g' ∈ s, g' < g := by simpa only [h, Gate.children] using C.acyclic g
    exact ⟨hpos.cover g s earlier fun _ => (C.fires_or h).1,
      fun g' child => hneg.subset (earlier g' child) fun _ => mt (.or h child)⟩
  · have earlier : ∀ g' ∈ s, g' < g := by simpa only [h, Gate.children] using C.acyclic g
    exact ⟨hneg.cover g s earlier fun x hx => by simpa [C.fires_and h] using hx,
      fun g' child => hpos.subset (earlier g' child) fun _ fires => (C.fires_and h).1 fires g' child⟩
  · obtain ⟨ξ, hξ, fires⟩ := hpos.sound g ha
    obtain ⟨c, violated⟩ := G.conflict κ ρ a ξ hξ i ((C.fires_input h).1 fires)
    refine ⟨c, fun b hb => ?_⟩
    obtain ⟨x, hx, silent⟩ := hneg.sound g hb
    exact violated b x hx (mt (.input h) silent)
end MonotoneMatching
end

-- MonotoneMatching/Graph/BlowUp.lean
section
namespace MonotoneMatching
open Finset Equiv
def holeLength (d : ℕ) : ℕ := max 1 (4 * d ^ 3 * tolerance d 1 4 (40 * d) ^ 2)
def pigeonLength (d : ℕ) : ℕ := max (holeLength d) (4 * (d * holeLength d ^ d) ^ 3 * tolerance d 1 4 (40 * d) ^ 2)
def blockCount (d : ℕ) : ℕ := max (pigeonLength d) (16 * d ^ 3 * tolerance d (densityBound d (pigeonLength d)) 600 (40 * d) ^ 2)
variable {A P : Type} [Fintype A] [Fintype P] [DecidableEq P]
def design (π : A → Perm P) (h₀ : P) : Design A P where
  π := π
  h₀ := h₀
  JH := holeLength (Fintype.card A)
  JP := pigeonLength (Fintype.card A)
  L := blockCount (Fintype.card A)
  JH_pos := le_max_left 1 _
  JH_le := le_max_left _ _
  JP_le := le_max_left _ _
def graphHiding [AddCommGroup A] [DecidableEq A] (π : A → Perm P) (h₀ : P) {k : ℕ}
    (hk : Fintype.card (P ⊕ P) ≤ 40 * Fintype.card A * (k + 1)) :
    Hiding (Violates π h₀) k (design π h₀).positive (design π h₀).negative where
  lawκ := .pi fun _ => layoutLaw _ _ _
  lawρ := unif _
  encodePos := (design π h₀).encodePos
  encodeNeg := (design π h₀).encodeNeg
  approximablePos := Design.approximable_encodePos _ hk (le_max_right _ _) (le_max_right _ _)
  approximableNeg := Design.approximable_encodeNeg _ hk (le_max_right _ _)
  conflict κ _ _ ξ hξ _ he := (Design.violates_of_leaves hξ he).imp fun _ violated b x hx absent =>
    violated b x hx fun stays => absent ⟨Design.positive_subset _ κ ξ he, stays⟩
theorem design_hard [AddCommGroup A] [DecidableEq A] {π : A → Perm P} (expands : Expands π) (h₀ : P)
    (large : 90 * (Fintype.card A + 1) ≤ Fintype.card P) {C : MonotoneCircuit _}
    (accepts : ∀ κ ξ, C.Accepts ((design π h₀).positive κ ξ)) (rejects : ∀ ρ x, ¬C.Accepts ((design π h₀).negative ρ x)) :
    2 ^ Fintype.card (P ⊕ P) < C.size := by
  have nodes := Fintype.card_sum (α := P) (β := P)
  obtain ⟨k, lower, upper⟩ : ∃ k, 40 * Fintype.card A * k ≤ Fintype.card (P ⊕ P) ∧
      Fintype.card (P ⊕ P) ≤ 40 * Fintype.card A * (k + 1) :=
    ⟨_, Nat.mul_div_le _ _, (Nat.lt_mul_div_succ _ (Nat.mul_pos (by omega) Fintype.card_pos)).le⟩
  obtain ⟨liar⟩ := expands.exists_liar h₀ (k := k) (by linarith)
  exact (graphHiding π h₀ upper).size_gt liar (by omega) accepts rejects
theorem hardToSeparate_design [AddCommGroup A] {π : A → Perm P} (expands : Expands π) (h₀ : P)
    (large : 90 * (Fintype.card A + 1) ≤ Fintype.card P) : HardToSeparate (design π h₀).graph (2 ^ Fintype.card (P ⊕ P)) := by
  classical
  exact fun C ⟨accepts, rejects⟩ => design_hard expands h₀ large
    (fun κ ξ => accepts _ (Design.positive_subset _ κ ξ) (Design.positive_isPerfectMatching _ κ ξ))
    fun ρ x => rejects _ (fun _ he => he.1) (Design.negative_hasSurplus _ ρ x)
theorem blowUp_hard (A : Type) [Fintype A] [Nonempty A] : ∃ t > 0, ∃ m₀ : ℕ, ∀ (P : Type) [Fintype P] [DecidableEq P]
    (π : A → Perm P), Expands π → m₀ ≤ Fintype.card P → HardToSeparate (blowUp π (Fin t)) (2 ^ (2 * Fintype.card P)) := by
  have : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  have : AddCommGroup A := (Fintype.equivOfCardEq (ZMod.card (Fintype.card A)).symm).addCommGroup
  refine ⟨blockCount (Fintype.card A) * (Fintype.card A * pigeonLength (Fintype.card A)) + 1, Nat.succ_pos _,
    90 * (Fintype.card A + 1), fun P _ _ π expands large => ?_⟩
  obtain ⟨h₀⟩ : Nonempty P := Fintype.card_pos_iff.1 (by omega)
  have hard := hardToSeparate_design expands h₀ large
  rw [Fintype.card_sum, ← two_mul] at hard
  have fits (u) : Fin (design π h₀).L × (design π h₀).Q u ↪
      Fin (blockCount (Fintype.card A) * (Fintype.card A * pigeonLength (Fintype.card A)) + 1) := by
    refine (Function.Embedding.nonempty_of_card_le ?_).some
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_succ_of_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((design π h₀).J'_le u)))
  refine hard.embed ⟨fun v => (v.1, fits v.1 v.2), ?_⟩ (fun _ he => he) fun _ _ => .inl rfl
  rintro ⟨u, x⟩ ⟨u', x'⟩ h
  obtain rfl : u = u' := congrArg Prod.fst h
  exact congrArg _ ((fits u).injective (congrArg Prod.snd h))
end MonotoneMatching
end

-- Shared/Algebra/Graphs/Defs.lean
section
open Finset
namespace SimpleGraph
variable {V : Type*} (G : SimpleGraph V)
open Classical in
noncomputable def cutSize [Fintype V] (S : Finset V) : ℕ := #(G.interedges S Sᶜ)
def IsMatching (M : Set (Sym2 V)) : Prop := ∃ H : G.Subgraph, H.IsMatching ∧ H.edgeSet = M
def IsPerfectMatching (M : Set (Sym2 V)) : Prop := ∃ H : G.Subgraph, H.IsPerfectMatching ∧ H.edgeSet = M
end SimpleGraph
end

-- Shared/Algebra/Graphs/MultigraphDefs.lean
section
open Finset Matrix Classical
structure Multigraph (V E : Type*) where
  tail : E → V
  head : E → V
namespace Multigraph
variable {V E : Type*} (G : Multigraph V E)
def ends (e : E) : Sym2 V := s(G.tail e, G.head e)
def IsLoopless : Prop := ∀ e, G.tail e ≠ G.head e
def IsSimple : Prop := G.IsLoopless ∧ G.ends.Injective
def toSimpleGraph : SimpleGraph V := .fromEdgeSet (Set.range G.ends)
instance : DecidableRel G.toSimpleGraph.Adj := Classical.decRel _
def restrict (F : Set E) : Multigraph V F := ⟨fun e => G.tail e, fun e => G.head e⟩
def HasCycleOfLength (k : ℕ) : Prop :=
  0 < k ∧ ∃ (v : ZMod k ↪ V) (e : ZMod k ↪ E), ∀ i, G.ends (e i) = s(v i, v (i + 1))
def IsAcyclic : Prop := ∀ k, ¬G.HasCycleOfLength k
variable [Fintype E]
def degree (v : V) : ℕ := #{e | G.tail e = v} + #{e | G.head e = v}
def IsRegularOfDegree (d : ℕ) : Prop := ∀ v, G.degree v = d
def cut (S : Finset V) : Finset E := {e | G.tail e ∈ S ↔ G.head e ∉ S}
def edgesWithin (S : Finset V) : Finset E := {e | G.tail e ∈ S ∧ G.head e ∈ S}
def adjMatrix (R : Type*) [NatCast R] : Matrix V V R :=
  Matrix.of fun v w => (#{e | G.tail e = v ∧ G.head e = w} + #{e | G.tail e = w ∧ G.head e = v} : ℕ)
variable [Fintype V]
def IsEdgeExpander (h : ℝ) : Prop := ∀ S : Finset V, 2 * #S ≤ Fintype.card V → h * #S ≤ #(G.cut S)
def HasSpectralGap (γ : ℝ) : Prop :=
  ∀ x : V → ℝ, ∑ v, x v = 0 → γ * (x ⬝ᵥ x) ≤ ∑ e, (x (G.tail e) - x (G.head e)) ^ 2
structure IsSpectralExpander (d : ℕ) (μ : ℝ) : Prop where
  regular : G.IsRegularOfDegree d
  bound : ∀ x : V → ℝ, ∑ v, x v = 0 → |x ⬝ᵥ G.adjMatrix ℝ *ᵥ x| ≤ μ * (x ⬝ᵥ x)
end Multigraph
namespace Bipartite
variable {L R : Type*} (N : L → Finset R)
def neighbors (S : Finset L) : Finset R := S.biUnion N
def uniqueNeighbors (S : Finset L) : Finset R := {v ∈ neighbors N S | ∃! i, i ∈ S ∧ v ∈ N i}
def IsExpander (r c : ℝ) : Prop := ∀ S : Finset L, #S ≤ r → c * #S ≤ #(neighbors N S)
def IsBoundaryExpander (r c : ℝ) : Prop := ∀ S : Finset L, #S ≤ r → c * #S ≤ #(uniqueNeighbors N S)
end Bipartite
end

-- Shared/Algebra/Graphs/Basic.lean
section
open Finset
namespace SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
theorem IsIndepSet.subset {s t : Set V} (h : t ⊆ s) (hs : G.IsIndepSet s) : G.IsIndepSet t := Set.Pairwise.mono h hs
theorem colorable_iff_exists_fun {n : ℕ} : G.Colorable n ↔ ∃ c : V → Fin n, ∀ ⦃v w⦄, G.Adj v w → c v ≠ c w :=
  ⟨fun ⟨c⟩ => ⟨c, fun _ _ h => c.valid h⟩, fun ⟨c, h⟩ => ⟨.mk c fun a => h a⟩⟩
theorem isMatching_iff {M : Set (Sym2 V)} :
    G.IsMatching M ↔ M ⊆ G.edgeSet ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ v ∈ e, v ∈ f → e = f := by
  constructor
  · rintro ⟨H, h, rfl⟩
    refine ⟨H.edgeSet_subset, fun e he f hf v hve hvf => ?_⟩
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 hve
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hvf
    rw [Subgraph.mem_edgeSet] at he hf
    rw [(h (H.edge_vert he)).unique he hf]
  · rintro ⟨sub, h⟩
    refine ⟨⟨{v | ∃ w, s(v, w) ∈ M}, fun v w => s(v, w) ∈ M, fun a => sub a, fun a => ⟨_, a⟩,
      ⟨fun _ _ a => Sym2.eq_swap ▸ a⟩⟩, ?_, Set.ext (Sym2.ind fun _ _ => Iff.rfl)⟩
    rintro v ⟨w, hw⟩
    exact ⟨w, hw, fun x hx => Sym2.congr_right.1 (h _ hx _ hw v (by simp) (by simp))⟩
theorem isPerfectMatching_iff {M : Set (Sym2 V)} : G.IsPerfectMatching M ↔ G.IsMatching M ∧ ∀ v, ∃ e ∈ M, v ∈ e := by
  constructor
  · rintro ⟨H, h, rfl⟩
    exact ⟨⟨H, h.1, rfl⟩, fun v => let ⟨w, hw, _⟩ := h.1 (h.2 v); ⟨s(v, w), hw, by simp⟩⟩
  · rintro ⟨⟨H, h, rfl⟩, covers⟩
    refine ⟨H, ⟨h, fun v => ?_⟩, rfl⟩
    obtain ⟨e, he, hv⟩ := covers v
    exact H.mem_verts_of_mem_edge he hv
variable (G)
theorem card_interedges [DecidableRel G.Adj] (S T : Finset V) :
    #(G.interedges S T) = ∑ v ∈ S, ∑ w ∈ T, if G.Adj v w then 1 else 0 := by
  rw [interedges_def, card_filter, sum_product]
theorem card_interedges_comm [DecidableRel G.Adj] (S T : Finset V) : #(G.interedges S T) = #(G.interedges T S) :=
  have := G.symm
  Rel.card_interedges_comm S T
variable [Fintype V]
theorem cutSize_eq_card_interedges [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    G.cutSize S = #(G.interedges S Sᶜ) := by
  unfold cutSize; congr!
theorem cutSize_eq_sum [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    G.cutSize S = ∑ v ∈ S, ∑ w ∈ Sᶜ, if G.Adj v w then 1 else 0 := by
  rw [cutSize_eq_card_interedges, card_interedges]
@[simp] theorem cutSize_compl [DecidableEq V] (S : Finset V) : G.cutSize Sᶜ = G.cutSize S := by
  classical
  rw [cutSize_eq_card_interedges, cutSize_eq_card_interedges, compl_compl, card_interedges_comm]
variable [G.LocallyFinite]
omit [Fintype V] in
theorem sum_edgeFinset_filter_mem [DecidableEq V] [Fintype G.edgeSet] {M : Type*} [AddCommMonoid M] (v : V)
    (f : Sym2 V → M) : ∑ e ∈ G.edgeFinset with v ∈ e, f e = ∑ w ∈ G.neighborFinset v, f s(v, w) := by
  refine (sum_bij (fun w _ => s(v, w)) (by simp) (fun _ _ _ _ => Sym2.congr_right.1) (fun e he => ?_) (by simp)).symm
  obtain ⟨he, w, rfl⟩ := mem_filter.1 he
  exact ⟨w, by simpa using he, rfl⟩
omit [Fintype V] in
theorem card_edgeFinset_filter_mem [DecidableEq V] [Fintype G.edgeSet] (v : V) :
    #{e ∈ G.edgeFinset | v ∈ e} = G.degree v := by
  rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]
theorem sum_sum_neighborFinset [Fintype G.edgeSet] {M : Type*} [AddCommMonoid M] (f : Sym2 V → M) :
    ∑ v, ∑ w ∈ G.neighborFinset v, f s(v, w) = 2 • ∑ e ∈ G.edgeFinset, f e := by
  classical
  simp only [← sum_edgeFinset_filter_mem, sum_filter]
  rw [sum_comm, smul_sum]
  refine sum_congr rfl (Sym2.ind fun v w he => ?_)
  rw [← sum_filter, sum_const, ← card_pair (G.ne_of_adj (mem_edgeFinset.1 he))]
  congr 2; ext; simp
theorem colorable_of_degenerate [DecidableEq V] {d : ℕ}
    (h : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, #(G.neighborFinset v ∩ S) ≤ d) : G.Colorable (d + 1) := by
  suffices ∀ S : Finset V, ∃ c : V → Fin (d + 1), ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → c v ≠ c w by
    obtain ⟨c, hc⟩ := this univ
    exact colorable_iff_exists_fun.2 ⟨c, fun v w => hc v (mem_univ _) w (mem_univ _)⟩
  intro S
  induction S using Finset.strongInduction with | H S ih => ?_
  obtain rfl | hS := S.eq_empty_or_nonempty
  · exact ⟨0, by simp⟩
  obtain ⟨u, hu, hd⟩ := h S hS
  obtain ⟨c, hc⟩ := ih _ (erase_ssubset hu)
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card (s := (G.neighborFinset u ∩ S).image c) (t := univ)
    (card_image_le.trans_lt (by simpa using hd))
  refine ⟨fun v => if v = u then a else c v, fun v hv w hw hvw => ?_⟩
  have := hvw.symm; have := hvw.ne
  simp only [mem_image, mem_inter, mem_neighborFinset, mem_erase] at ha hc
  grind
theorem colorable_of_degree_le {d : ℕ} (h : ∀ v, G.degree v ≤ d) : G.Colorable (d + 1) := by
  classical
  exact G.colorable_of_degenerate fun _ ⟨v, hv⟩ => ⟨v, hv, (card_le_card inter_subset_left).trans (h v)⟩
end SimpleGraph
end

-- Shared/Algebra/Graphs/Walks.lean
section
open Finset
namespace SimpleGraph
variable {V W : Type*} {G : SimpleGraph V} {u v : V}
theorem Walk.support_eq_map_getVert (p : G.Walk u v) : p.support = (List.range (p.length + 1)).map p.getVert :=
  List.ext_getElem (by simp) fun i h _ => by rw [p.support_getElem_eq_getVert h, List.getElem_map, List.getElem_range]
theorem Walk.exists_isPath (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.length ≤ p.length ∧ q.support ⊆ p.support := by
  classical
  exact ⟨p.bypass, p.bypass_isPath, p.length_bypass_le_length, p.support_bypass_subset_support⟩
theorem Walk.cons_isCycle_iff_two_le_length (p : G.Walk v u) (h : G.Adj u v) :
    (cons h p).IsCycle ↔ p.IsPath ∧ 2 ≤ p.length := by
  rw [isCycle_iff_isPath_tail_and_le_length]
  simp
theorem exists_walk_of_seq (f : ℕ → V) (n : ℕ) (h : ∀ i < n, G.Adj (f i) (f (i + 1))) :
    ∃ p : G.Walk (f 0) (f n), p.length = n ∧ p.support = (List.range (n + 1)).map f := by
  induction n generalizing f with
  | zero => exact ⟨.nil, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨p, hl, hs⟩ := ih (fun i => f (i + 1)) fun i hi => h _ (by omega)
    exact ⟨.cons (h 0 (by omega)) p, by simp [hl], by rw [List.range_succ_eq_map]; simp [hs]⟩
theorem Reachable.imp {P : V → Prop} (r : G.Reachable u v) (h : ∀ ⦃a b⦄, G.Adj a b → P a → P b) (hu : P u) : P v := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact hu
  | cons a _ ih => exact ih (h a hu)
theorem Reachable.apply_eq {f : V → W} (r : G.Reachable u v) (h : ∀ ⦃a b⦄, G.Adj a b → f a = f b) : f u = f v :=
  r.imp (P := (f u = f ·)) (fun _ _ a e => e.trans (h a)) rfl
theorem Reachable.exists_boundary_edge (r : G.Reachable u v) {S : Set V} (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  by_contra h
  exact hv (r.imp (P := (· ∈ S)) (fun a b e ha => by_contra fun hb => h ⟨a, ha, b, hb, e⟩) hu)
theorem preconnected_iff_forall_cut : G.Preconnected ↔ ∀ S : Set V, ∀ u ∈ S, ∀ v ∉ S, ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  refine ⟨fun h S u hu v hv => (h u v).exists_boundary_edge hu hv, fun h u v => by_contra fun hv => ?_⟩
  obtain ⟨a, ha, b, hb, e⟩ := h {w | G.Reachable u w} u .rfl v hv
  exact hb (Reachable.trans ha e.reachable)
theorem connectedComponentMk_surjective : Function.Surjective G.connectedComponentMk := Quot.ind fun v => ⟨v, rfl⟩
theorem connected_iff_card_connectedComponent : G.Connected ↔ Nat.card G.ConnectedComponent = 1 := by
  rw [Nat.card_eq_one_iff_exists, connected_iff_exists_forall_reachable]
  simp [connectedComponentMk_surjective.exists, connectedComponentMk_surjective.forall, reachable_comm]
def edgeConstantEquiv (G : SimpleGraph V) (W : Type*) :
    {f : V → W // ∀ ⦃a b⦄, G.Adj a b → f a = f b} ≃ (G.ConnectedComponent → W) where
  toFun f := Quot.lift f.1 fun _ _ r => r.apply_eq f.2
  invFun g := ⟨fun v => g (G.connectedComponentMk v), fun _ _ a => congrArg g (ConnectedComponent.eq.2 a.reachable)⟩
  left_inv _ := rfl
  right_inv _ := funext <| Quot.ind fun _ => rfl
theorem edist_le_iff {n : ℕ} : G.edist u v ≤ n ↔ ∃ p : G.Walk u v, p.length ≤ n := by
  refine ⟨fun h => ?_, fun ⟨p, h⟩ => (edist_le p).trans (by exact_mod_cast h)⟩
  obtain ⟨p, hp⟩ := (edist_ne_top_iff_reachable.1 (ne_top_of_le_ne_top (by simp) h)).exists_walk_length_eq_edist
  exact ⟨p, by exact_mod_cast hp.trans_le h⟩
theorem Adj.edist_le_one (h : G.Adj u v) : G.edist u v ≤ 1 := edist_le_one_iff_adj_or_eq.2 (.inl h)
end SimpleGraph
end

-- Shared/Algebra/Graphs/Multigraph.lean
section
open Finset Matrix
namespace Multigraph
variable {V E R : Type*} (G : Multigraph V E)
@[simp] theorem toSimpleGraph_adj {v w : V} : G.toSimpleGraph.Adj v w ↔ (∃ e, G.ends e = s(v, w)) ∧ v ≠ w := Iff.rfl
theorem ends_eq_iff {e : E} {v w : V} :
    G.ends e = s(v, w) ↔ G.tail e = v ∧ G.head e = w ∨ G.tail e = w ∧ G.head e = v := Sym2.eq_iff
@[simp] theorem mem_ends {e : E} {v : V} : v ∈ G.ends e ↔ v = G.tail e ∨ v = G.head e := Sym2.mem_iff
def toGraph : Graph V E where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e v w := G.ends e = s(v, w)
  isLink_symm _ _ := ⟨fun _ _ h => h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h k := (Sym2.eq_iff.1 (h.symm.trans k)).imp And.left And.left
  edge_mem_iff_exists_isLink _ := iff_of_true trivial ⟨_, _, rfl⟩
  left_mem_of_isLink _ _ _ _ := trivial
@[simp] theorem toGraph_isLink {e : E} {v w : V} : G.toGraph.IsLink e v w ↔ G.ends e = s(v, w) := Iff.rfl
theorem exists_toGraph_eq (H : Graph V E) (hV : H.vertexSet = Set.univ) (hE : H.edgeSet = Set.univ) :
    ∃ G : Multigraph V E, G.toGraph = H := by
  choose tail head h using fun e => (H.edge_mem_iff_exists_isLink e).1 (hE ▸ Set.mem_univ e)
  exact ⟨⟨tail, head⟩, Graph.ext hV.symm fun e _ _ => (h e).isLink_iff_sym2_eq.symm⟩
theorem toGraph_loopless_iff : G.toGraph.Loopless ↔ G.IsLoopless :=
  ⟨fun h e eq => h.1 e (G.head e) (G.ends_eq_iff.2 (.inl ⟨eq, rfl⟩)),
    fun h => ⟨fun e _ loop => h e ((G.ends_eq_iff.1 loop).elim (fun a => a.1.trans a.2.symm) fun a => a.1.trans a.2.symm)⟩⟩
theorem toGraph_simple_iff : G.toGraph.Simple ↔ G.IsSimple :=
  ⟨fun h => ⟨G.toGraph_loopless_iff.1 h.1, fun _ f eq => h.2 (x := G.tail f) (y := G.head f) eq rfl⟩,
    fun h => have := G.toGraph_loopless_iff.2 h.1; ⟨fun _ _ _ _ a b => h.2 (Eq.trans a (Eq.symm b))⟩⟩
theorem reachable_tail_head (e : E) : G.toSimpleGraph.Reachable (G.tail e) (G.head e) := by
  by_cases h : G.tail e = G.head e
  · rw [h]
  · exact SimpleGraph.Adj.reachable ⟨⟨e, rfl⟩, h⟩
theorem apply_eq_of_reachable {W : Type*} {f : V → W} (h : ∀ e, f (G.tail e) = f (G.head e)) {u v : V}
    (r : G.toSimpleGraph.Reachable u v) : f u = f v :=
  r.apply_eq fun a b ⟨⟨e, he⟩, _⟩ => by have := h e; rw [ends_eq_iff] at he; grind
variable [Fintype E]
@[simp] theorem mem_cut {S : Finset V} {e : E} : e ∈ G.cut S ↔ (G.tail e ∈ S ↔ G.head e ∉ S) := by simp [cut]
@[simp] theorem mem_edgesWithin {S : Finset V} {e : E} : e ∈ G.edgesWithin S ↔ G.tail e ∈ S ∧ G.head e ∈ S := by
  simp [edgesWithin]
@[simp] theorem cut_empty : G.cut ∅ = ∅ := by ext; simp
@[simp] theorem cut_univ [Fintype V] : G.cut univ = ∅ := by ext; simp
@[simp] theorem cut_compl [Fintype V] [DecidableEq V] (S : Finset V) : G.cut Sᶜ = G.cut S := by
  ext; simp only [mem_cut, mem_compl]; tauto
theorem card_cut [DecidableEq V] (S : Finset V) : #(G.cut S) = ∑ e, if G.tail e ∈ S ↔ G.head e ∉ S then 1 else 0 := by
  rw [← card_filter]; congr 1; ext; simp
theorem card_edgesWithin [DecidableEq V] (S : Finset V) :
    #(G.edgesWithin S) = ∑ e, if G.tail e ∈ S ∧ G.head e ∈ S then 1 else 0 := by
  rw [← card_filter]; congr 1; ext; simp
theorem card_cut_union_add_card_cut_inter_le [DecidableEq V] (S T : Finset V) :
    #(G.cut (S ∪ T)) + #(G.cut (S ∩ T)) ≤ #(G.cut S) + #(G.cut T) := by
  simp only [card_cut, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases G.tail e ∈ S <;> by_cases G.head e ∈ S <;> by_cases G.tail e ∈ T <;> by_cases G.head e ∈ T <;> simp [*]
theorem preconnected_iff_cut_nonempty [Fintype V] :
    G.toSimpleGraph.Preconnected ↔ ∀ S : Finset V, ∀ u ∈ S, ∀ v ∉ S, (G.cut S).Nonempty := by
  classical
  refine ⟨fun h S u hu v hv => by_contra fun n => ?_, fun h u v => by_contra fun hv => ?_⟩
  · refine hv ((G.apply_eq_of_reachable (f := (· ∈ S)) (fun e => ?_) (h u v)).mp hu)
    have : e ∉ G.cut S := fun he => n ⟨e, he⟩
    rw [mem_cut] at this
    exact propext (by tauto)
  · obtain ⟨e, he⟩ := h {w | G.toSimpleGraph.Reachable u w} u (by simp) v (by simpa)
    simp only [mem_cut, mem_filter, mem_univ, true_and] at he
    have : G.toSimpleGraph.Reachable u (G.tail e) ↔ G.toSimpleGraph.Reachable u (G.head e) :=
      ⟨(·.trans (G.reachable_tail_head e)), (·.trans (G.reachable_tail_head e).symm)⟩
    tauto
theorem degree_eq [DecidableEq V] (v : V) : G.degree v = #{e | G.tail e = v} + #{e | G.head e = v} := by
  unfold degree; congr 2 <;> ext <;> simp
theorem sum_degree_mul [Fintype V] [Semiring R] (f : V → R) :
    ∑ v, G.degree v * f v = ∑ e, (f (G.tail e) + f (G.head e)) := by
  classical
  simp only [degree_eq, card_filter, ← sum_add_distrib, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  simp [add_mul, sum_add_distrib]
theorem sum_degrees_eq_twice_card_edges [Fintype V] : ∑ v, G.degree v = 2 * Fintype.card E := by
  simpa [mul_comm] using G.sum_degree_mul fun _ => (1 : ℕ)
theorem sum_degree_eq [Fintype V] (S : Finset V) : ∑ v ∈ S, G.degree v = 2 * #(G.edgesWithin S) + #(G.cut S) := by
  classical
  have := G.sum_degree_mul fun v => if v ∈ S then (1 : ℕ) else 0
  simp only [Nat.cast_id, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter] at this
  rw [this, card_cut, card_edgesWithin, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by by_cases G.tail e ∈ S <;> by_cases G.head e ∈ S <;> simp [*]
theorem adjMatrix_apply [DecidableEq V] [Semiring R] (v w : V) : G.adjMatrix R v w =
    ∑ e, ((if G.tail e = v ∧ G.head e = w then 1 else 0) + if G.tail e = w ∧ G.head e = v then 1 else 0) := by
  simp only [adjMatrix, of_apply, card_filter, ← sum_add_distrib, Nat.cast_sum]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp [one_add_one_eq_two]
@[simp] theorem transpose_adjMatrix [NatCast R] : (G.adjMatrix R)ᵀ = G.adjMatrix R := by
  ext v w; simp only [adjMatrix, transpose_apply, of_apply, Nat.add_comm]
variable [Fintype V]
theorem adjMatrix_mulVec_apply [DecidableEq V] [Semiring R] (x : V → R) (v : V) : (G.adjMatrix R *ᵥ x) v =
    ∑ e, ((if G.tail e = v then x (G.head e) else 0) + if G.head e = v then x (G.tail e) else 0) := by
  simp only [mulVec, dotProduct, adjMatrix_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [add_mul, sum_add_distrib]
  congr 1 <;> split_ifs with h <;> simp [h]
theorem dotProduct_adjMatrix_mulVec [CommSemiring R] (x y : V → R) :
    x ⬝ᵥ G.adjMatrix R *ᵥ y = ∑ e, (x (G.tail e) * y (G.head e) + x (G.head e) * y (G.tail e)) := by
  classical
  simp only [dotProduct, adjMatrix_mulVec_apply, mul_sum]
  rw [sum_comm]
  simp [mul_add, sum_add_distrib]
theorem sum_adjMatrix [Semiring R] (v : V) : ∑ w, G.adjMatrix R v w = G.degree v := by
  classical
  simpa [mulVec, dotProduct, degree_eq, sum_add_distrib] using G.adjMatrix_mulVec_apply (fun _ => (1 : R)) v
theorem sum_sq_sub [CommRing R] (x : V → R) :
    ∑ e, (x (G.tail e) - x (G.head e)) ^ 2 = ∑ v, G.degree v * (x v * x v) - x ⬝ᵥ G.adjMatrix R *ᵥ x := by
  rw [sum_degree_mul, dotProduct_adjMatrix_mulVec, ← sum_sub_distrib]
  exact sum_congr rfl fun e _ => by ring
end Multigraph
namespace Bipartite
variable {L R : Type*} (N : L → Finset R) {S : Finset L} {v : R}
@[simp] theorem mem_neighbors : v ∈ neighbors N S ↔ ∃ i ∈ S, v ∈ N i := by simp [neighbors]
theorem neighbors_eq [DecidableEq R] (S : Finset L) : neighbors N S = S.biUnion N := by ext; simp
theorem neighbors_mono {T : Finset L} (h : S ⊆ T) : neighbors N S ⊆ neighbors N T := fun v => by
  simp only [mem_neighbors]; exact fun ⟨i, hi, hv⟩ => ⟨i, h hi, hv⟩
@[simp] theorem mem_uniqueNeighbors : v ∈ uniqueNeighbors N S ↔ ∃! i, i ∈ S ∧ v ∈ N i := by
  simp only [uniqueNeighbors, mem_filter, mem_neighbors]
  exact ⟨And.right, fun h => ⟨h.exists, h⟩⟩
theorem mem_uniqueNeighbors_iff_card [DecidableEq R] : v ∈ uniqueNeighbors N S ↔ #{i ∈ S | v ∈ N i} = 1 := by
  simp only [mem_uniqueNeighbors, card_eq_one, eq_singleton_iff_unique_mem, mem_filter, ExistsUnique]
theorem uniqueNeighbors_subset : uniqueNeighbors N S ⊆ neighbors N S := fun _ h =>
  (mem_neighbors N).2 ((mem_uniqueNeighbors N).1 h).exists
theorem two_mul_card_neighbors_le (S : Finset L) :
    2 * #(neighbors N S) ≤ ∑ i ∈ S, #(N i) + #(uniqueNeighbors N S) := by
  classical
  have count {T : Finset R} (h : T ⊆ neighbors N S) : #T = ∑ v ∈ neighbors N S, if v ∈ T then 1 else 0 := by
    rw [sum_ite_mem, inter_eq_right.2 h, card_eq_sum_ones]
  rw [sum_congr rfl fun i hi => count (T := N i) fun v hv => (mem_neighbors N).2 ⟨i, hi, hv⟩, sum_comm,
    count (uniqueNeighbors_subset N), ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨i, hi⟩ := (mem_neighbors N).1 hv
  have : 0 < #{i ∈ S | v ∈ N i} := card_pos.2 ⟨i, mem_filter.2 hi⟩
  simp only [← card_filter, mem_uniqueNeighbors_iff_card]
  split_ifs <;> omega
theorem IsExpander.isBoundaryExpander {N : L → Finset R} {r c : ℝ} {k : ℕ} (h : IsExpander N r c) (hk : ∀ i, #(N i) ≤ k) :
    IsBoundaryExpander N r (2 * c - k) := fun S hS => by
  have : ∑ i ∈ S, #(N i) ≤ #S * k := by simpa using sum_le_sum (s := S) fun i _ => hk i
  have : (2 * #(neighbors N S) : ℝ) ≤ #S * k + #(uniqueNeighbors N S) := by
    exact_mod_cast (two_mul_card_neighbors_le N S).trans (Nat.add_le_add_right this _)
  linarith [h S hS]
theorem IsBoundaryExpander.isExpander {N : L → Finset R} {r c : ℝ} (h : IsBoundaryExpander N r c) : IsExpander N r c :=
  fun S hS => (h S hS).trans (by exact_mod_cast card_le_card (uniqueNeighbors_subset N))
end Bipartite
end

-- Shared/Algebra/Graphs/Mixing.lean
section
open Finset
namespace Matrix
variable {V : Type*} [Fintype V] {A B : Matrix V V ℝ} {d d' μ μ' : ℝ}
structure IsExpander (A : Matrix V V ℝ) (d μ : ℝ) : Prop where
  sum_row : ∀ v, ∑ w, A v w = d
  sum_col : ∀ w, ∑ v, A v w = d
  bound : ∀ x : V → ℝ, ∑ v, x v = 0 → ∑ v, (A *ᵥ x) v ^ 2 ≤ μ ^ 2 * ∑ v, x v ^ 2
theorem _root_.Fintype.sum_sub_average (x : V → ℝ) : ∑ v, (x v - (∑ w, x w) / Fintype.card V) = 0 := by
  cases isEmpty_or_nonempty V
  · simp
  have : (Fintype.card V : ℝ) ≠ 0 := by simp
  simp [sum_sub_distrib, mul_div_cancel₀ _ this]
theorem _root_.Fintype.sum_sq_sub_const (x : V → ℝ) (m : ℝ) :
    ∑ v, (x v - m) ^ 2 = ∑ v, x v ^ 2 - 2 * (∑ v, x v) * m + Fintype.card V * m ^ 2 := by
  simp [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
theorem _root_.Fintype.sum_sq_sub_average (x : V → ℝ) :
    ∑ v, (x v - (∑ w, x w) / Fintype.card V) ^ 2 = ∑ v, x v ^ 2 - (∑ v, x v) ^ 2 / Fintype.card V := by
  cases isEmpty_or_nonempty V
  · simp
  have : (Fintype.card V : ℝ) ≠ 0 := by simp
  rw [Fintype.sum_sq_sub_const]; field_simp; ring
namespace IsExpander
theorem sum_mulVec (h : A.IsExpander d μ) (x : V → ℝ) : ∑ v, (A *ᵥ x) v = d * ∑ v, x v := by
  simp only [mulVec, dotProduct]
  rw [sum_comm, mul_sum]
  simp only [← sum_mul, h.sum_col]
theorem sum_sq_sub_le (h : A.IsExpander d μ) (x : V → ℝ) :
    ∑ v, ((A *ᵥ x) v - d * (∑ w, x w) / Fintype.card V) ^ 2 ≤ μ ^ 2 * (∑ v, x v ^ 2 - (∑ v, x v) ^ 2 / Fintype.card V) := by
  rw [← Fintype.sum_sq_sub_average]
  refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) (h.bound _ (Fintype.sum_sub_average x))
  simp only [mulVec, dotProduct, mul_sub, sum_sub_distrib, ← sum_mul, h.sum_row, mul_div_assoc]
theorem sum_sq_le (h : A.IsExpander d μ) (x : V → ℝ) :
    ∑ v, (A *ᵥ x) v ^ 2 ≤ μ ^ 2 * ∑ v, x v ^ 2 + (d ^ 2 - μ ^ 2) * (∑ v, x v) ^ 2 / Fintype.card V := by
  have := h.sum_sq_sub_le x
  rw [← h.sum_mulVec, Fintype.sum_sq_sub_average, h.sum_mulVec] at this
  simp only [div_eq_mul_inv] at this ⊢
  linarith
theorem sq_sub_le (h : A.IsExpander d μ) (x y : V → ℝ) :
    (x ⬝ᵥ A *ᵥ y - d * (∑ v, x v) * (∑ v, y v) / Fintype.card V) ^ 2 ≤ μ ^ 2 * ((∑ v, x v ^ 2) * ∑ v, y v ^ 2) := calc
  _ = (∑ v, x v * ((A *ᵥ y) v - d * (∑ w, y w) / Fintype.card V)) ^ 2 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, dotProduct]; ring
  _ ≤ (∑ v, x v ^ 2) * ∑ v, ((A *ᵥ y) v - d * (∑ w, y w) / Fintype.card V) ^ 2 := sum_mul_sq_le_sq_mul_sq ..
  _ ≤ (∑ v, x v ^ 2) * (μ ^ 2 * ∑ v, y v ^ 2) := mul_le_mul_of_nonneg_left ((h.sum_sq_sub_le y).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (sq_nonneg _))) (sum_nonneg fun _ _ => sq_nonneg _)
  _ = _ := by ring
theorem mixing (h : A.IsExpander d μ) (hμ : 0 ≤ μ) (S T : Finset V) :
    |∑ v ∈ S, ∑ w ∈ T, A v w - d * #S * #T / Fintype.card V| ≤ μ * √(#S * #T) := by
  classical
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.2
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simpa [mulVec, dotProduct] using h.sq_sub_le (fun v => if v ∈ S then 1 else 0) fun v => if v ∈ T then 1 else 0
theorem tanner (h : A.IsExpander d μ) {T N : Finset V} (hT : T.Nonempty) (hN : ∀ v ∉ N, ∀ w ∈ T, A v w = 0) :
    d ^ 2 * #T ≤ #N * (μ ^ 2 + (d ^ 2 - μ ^ 2) * #T / Fintype.card V) := by
  classical
  let x : V → ℝ := fun v => if v ∈ T then 1 else 0
  have h₁ : ∑ v, x v = #T := by simp [x]
  have h₂ : ∑ v, x v ^ 2 = #T := by simp [x]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun v => if v ∈ N then (1 : ℝ) else 0) (A *ᵥ x)
  rw [sum_congr rfl (g := A *ᵥ x) fun v _ => ?_, h.sum_mulVec, show ∑ v, (if v ∈ N then (1 : ℝ) else 0) ^ 2 = #N by simp] at cs
  · replace cs := cs.trans (mul_le_mul_of_nonneg_left (h.sum_sq_le x) (Nat.cast_nonneg _))
    rw [h₁, h₂] at cs
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < #T by exact_mod_cast hT.card_pos)
    simp only [div_eq_mul_inv] at cs ⊢
    linarith
  · by_cases hv : v ∈ N
    · simp [hv]
    · simp [hv, mulVec, dotProduct, x, sum_eq_zero (hN v hv)]
protected theorem mul (h : A.IsExpander d μ) (k : B.IsExpander d' μ') : (A * B).IsExpander (d * d') (μ * μ') where
  sum_row v := by simp only [mul_apply]; rw [sum_comm]; simp only [← mul_sum, k.sum_row, ← sum_mul, h.sum_row]
  sum_col w := by simp only [mul_apply]; rw [sum_comm]; simp only [← mul_sum, k.sum_col, ← sum_mul, h.sum_col]
  bound x hx := by
    rw [← mulVec_mulVec, mul_pow, mul_assoc]
    exact (h.bound _ (by simp [k.sum_mulVec, hx])).trans (mul_le_mul_of_nonneg_left (k.bound x hx) (sq_nonneg _))
protected theorem pow [DecidableEq V] (h : A.IsExpander d μ) : ∀ k : ℕ, (A ^ k).IsExpander (d ^ k) (μ ^ k)
  | 0 => ⟨by simp [one_apply], by simp [one_apply], by simp⟩
  | k + 1 => by simpa only [pow_succ] using (h.pow k).mul h
theorem of_symm (hs : Aᵀ = A) (hd : ∀ v, ∑ w, A v w = d)
    (h : ∀ x : V → ℝ, ∑ v, x v = 0 → |x ⬝ᵥ A *ᵥ x| ≤ μ * (x ⬝ᵥ x)) : A.IsExpander d μ := by
  have hc (w) : ∑ v, A v w = d := by rw [← hs]; exact hd w
  refine ⟨hd, hc, fun x hx => ?_⟩
  obtain ⟨y, e⟩ : ∃ y, A *ᵥ x = y := ⟨_, rfl⟩
  have hy : ∑ v, y v = 0 := by
    simp only [← e, mulVec, dotProduct]; rw [sum_comm]; simp [← sum_mul, hc, ← mul_sum, hx]
  have swap : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e]
  have polar (t : ℝ) : 2 * t * (y ⬝ᵥ y) ≤ μ * (t ^ 2 * (x ⬝ᵥ x) + y ⬝ᵥ y) := by
    have h₁ := (abs_le.1 (h (t • x + y) (by simp [sum_add_distrib, ← mul_sum, hx, hy]))).2
    have h₂ := (abs_le.1 (h (t • x - y) (by simp [sum_sub_distrib, ← mul_sum, hx, hy]))).1
    simp only [mulVec_add, mulVec_sub, mulVec_smul, e, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, swap, smul_eq_mul, dotProduct_comm y x] at h₁ h₂
    linarith
  have sq (z : V → ℝ) : ∑ v, z v ^ 2 = z ⬝ᵥ z := by simp only [dotProduct, pow_two]
  have nn (z : V → ℝ) : 0 ≤ z ⬝ᵥ z := sum_nonneg fun _ _ => mul_self_nonneg _
  rw [e, sq, sq]
  obtain hμ | hμ := le_or_gt μ 0
  · linarith [polar 1, mul_nonneg (sq_nonneg μ) (nn x), mul_nonneg (neg_nonneg.2 hμ) (add_nonneg (nn x) (nn y))]
  · exact le_of_mul_le_mul_left (by linarith [polar μ]) hμ
end IsExpander
end Matrix
namespace Multigraph
open Matrix
variable {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E} {d : ℕ} {μ γ : ℝ}
theorem IsSpectralExpander.isExpander (h : G.IsSpectralExpander d μ) : (G.adjMatrix ℝ).IsExpander d μ :=
  .of_symm G.transpose_adjMatrix (fun v => by rw [sum_adjMatrix, h.regular]) h.bound
theorem IsRegularOfDegree.hasSpectralGap_iff (h : G.IsRegularOfDegree d) :
    G.HasSpectralGap (d - μ) ↔ ∀ x : V → ℝ, ∑ v, x v = 0 → x ⬝ᵥ G.adjMatrix ℝ *ᵥ x ≤ μ * (x ⬝ᵥ x) := by
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  simp only [sum_sq_sub, h _, ← Finset.mul_sum, show ∑ v, x v * x v = x ⬝ᵥ x from rfl]
  constructor <;> intro <;> linarith
theorem IsSpectralExpander.hasSpectralGap (h : G.IsSpectralExpander d μ) : G.HasSpectralGap (d - μ) :=
  h.regular.hasSpectralGap_iff.2 fun x hx => (le_abs_self _).trans (h.bound x hx)
theorem HasSpectralGap.variance_le (h : G.HasSpectralGap γ) (x : V → ℝ) :
    γ * (∑ v, x v ^ 2 - (∑ v, x v) ^ 2 / Fintype.card V) ≤ ∑ e, (x (G.tail e) - x (G.head e)) ^ 2 := by
  simpa only [dotProduct, ← pow_two, Fintype.sum_sq_sub_average, sub_sub_sub_cancel_right] using h _ (Fintype.sum_sub_average x)
theorem HasSpectralGap.le_card_cut (h : G.HasSpectralGap γ) (S : Finset V) :
    γ * (#S - #S ^ 2 / Fintype.card V) ≤ #(G.cut S) := by
  classical
  refine le_trans (by simp) ((h.variance_le fun v => if v ∈ S then 1 else 0).trans ?_)
  rw [card_cut, Nat.cast_sum]
  exact sum_le_sum fun e _ => by by_cases G.tail e ∈ S <;> by_cases G.head e ∈ S <;> simp [*]
theorem HasSpectralGap.isEdgeExpander (h : G.HasSpectralGap γ) : G.IsEdgeExpander (γ / 2) := fun S hS => by
  have h₀ : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  obtain hγ | hγ := le_total γ 0
  · exact le_trans (by nlinarith) (Nat.cast_nonneg _)
  have hS : (2 * #S : ℝ) ≤ Fintype.card V := by exact_mod_cast hS
  have : (#S ^ 2 / Fintype.card V : ℝ) ≤ #S / 2 := div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith)
  nlinarith [h.le_card_cut S]
end Multigraph
end

-- Shared/Algebra/Graphs/Families.lean
section
open Finset Matrix Equiv
variable {ι κ V W : Type*} [Fintype ι] [Fintype κ] [Fintype V] [Fintype W] {π : ι → Perm V} {ε δ : ℝ}
def IsExpandingFamily (π : ι → Perm V) (ε : ℝ) : Prop :=
  ∀ x : V → ℝ, ∑ v, x v = 0 → ∑ v, (∑ i, x (π i v)) ^ 2 ≤ (ε * Fintype.card ι) ^ 2 * ∑ v, x v ^ 2
def Multigraph.ofPerms (π : ι → Perm V) : Multigraph V (ι × V) := ⟨fun e => e.2, fun e => π e.1 e.2⟩
def Multigraph.bipartiteOfPerms (π : ι → Perm V) : Multigraph (V ⊕ V) (ι × V) :=
  ⟨fun e => .inl e.2, fun e => .inr (π e.1 e.2)⟩
theorem Multigraph.ofPerms_regular (π : ι → Perm V) : (ofPerms π).IsRegularOfDegree (2 * Fintype.card ι) := fun v => by
  classical
  rw [degree_eq, card_filter, card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h₁ (i w) : (ofPerms π).tail (i, w) = v ↔ w = v := Iff.rfl
  have h₂ (i w) : (ofPerms π).head (i, w) = v ↔ w = (π i).symm v := (π i).eq_symm_apply.symm
  simp only [h₁, h₂]
  rw [sum_congr rfl fun _ _ => Fintype.sum_eq_single v fun _ h => if_neg h]
  simp [two_mul]
theorem Multigraph.bipartiteOfPerms_regular (π : ι → Perm V) :
    (bipartiteOfPerms π).IsRegularOfDegree (Fintype.card ι) := fun v => by
  classical
  rw [degree_eq, card_filter, card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  cases v <;> simp only [bipartiteOfPerms, Sum.inl.injEq, Sum.inr.injEq, ← Equiv.eq_symm_apply, sum_ite_eq'] <;> simp
def Matrix.ofPerms [DecidableEq V] (π : ι → Perm V) : Matrix V V ℝ := of fun v w => ∑ i, if π i v = w then 1 else 0
theorem Matrix.ofPerms_mulVec [DecidableEq V] (π : ι → Perm V) (x : V → ℝ) (v : V) :
    (ofPerms π *ᵥ x) v = ∑ i, x (π i v) := by
  simp only [mulVec, dotProduct, ofPerms, of_apply, Finset.sum_mul]
  rw [sum_comm]; simp
theorem Matrix.sum_ofPerms [DecidableEq V] (π : ι → Perm V) (v : V) : ∑ w, ofPerms π v w = Fintype.card ι := by
  simpa [mulVec, dotProduct] using ofPerms_mulVec π (fun _ => 1) v
omit [Fintype V] in
theorem Matrix.transpose_ofPerms [DecidableEq V] (π : ι → Perm V) : (ofPerms π)ᵀ = ofPerms fun i => (π i).symm := by
  ext v w; simp only [ofPerms, transpose_apply, of_apply, Equiv.symm_apply_eq, eq_comm (a := v)]
namespace IsExpandingFamily
theorem iff_isExpander [DecidableEq V] :
    IsExpandingFamily π ε ↔ (ofPerms π).IsExpander (Fintype.card ι) (ε * Fintype.card ι) := by
  refine ⟨fun h => ⟨sum_ofPerms π, fun w => ?_, fun x hx => by simpa only [ofPerms_mulVec] using h x hx⟩,
    fun h x hx => by simpa only [ofPerms_mulVec] using h.bound x hx⟩
  rw [← sum_ofPerms (fun i => (π i).symm) w, ← transpose_ofPerms]; rfl
theorem mono (h : IsExpandingFamily π ε) (h₀ : 0 ≤ ε) (hδ : ε ≤ δ) : IsExpandingFamily π δ := fun x hx =>
  (h x hx).trans (mul_le_mul_of_nonneg_right (by gcongr) (sum_nonneg fun _ _ => sq_nonneg _))
theorem congr (h : IsExpandingFamily π ε) (e : κ ≃ ι) (f : V ≃ W) :
    IsExpandingFamily (fun k => (f.symm.trans (π (e k))).trans f) ε := fun x hx => by
  rw [← f.sum_comp] at hx
  rw [← f.sum_comp, ← f.sum_comp, Fintype.card_congr e]
  refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) (h _ hx)
  rw [← e.sum_comp]; simp
theorem words (h : IsExpandingFamily π ε) :
    ∀ k : ℕ, IsExpandingFamily (fun w : Fin k → ι => (List.ofFn fun j => π (w j)).prod) (ε ^ k)
  | 0 => fun x _ => by simp
  | k + 1 => fun x hx => by
    have ih := h.words k (fun v => ∑ i, x (π i v)) (by rw [sum_comm]; simp [Equiv.sum_comp, hx])
    refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) (ih.trans
      ((mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg _)).trans_eq (by simp; ring)))
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ι).sum_comp, Fintype.sum_prod_type, sum_comm]
    simp [List.ofFn_succ, Fin.consEquiv]
theorem sq_sub_le (h : IsExpandingFamily π ε) (x y : V → ℝ) :
    (∑ i, ∑ v, x v * y (π i v) - Fintype.card ι * (∑ v, x v) * (∑ v, y v) / Fintype.card V) ^ 2 ≤
      (ε * Fintype.card ι) ^ 2 * ((∑ v, x v ^ 2) * ∑ v, y v ^ 2) := by
  classical
  rw [sum_comm]
  simpa only [dotProduct, ofPerms_mulVec, ← Finset.mul_sum] using (iff_isExpander.1 h).sq_sub_le x y
theorem abs_sub_le (h : IsExpandingFamily π ε) (h₀ : 0 ≤ ε) (x y : V → ℝ) :
    |∑ i, ∑ v, x v * y (π i v) - Fintype.card ι * (∑ v, x v) * (∑ v, y v) / Fintype.card V| ≤
      ε * Fintype.card ι * ((∑ v, x v ^ 2 + ∑ v, y v ^ 2) / 2) := by
  have : 0 ≤ ∑ v, x v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have : 0 ≤ ∑ v, y v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine abs_le.2 (abs_le_of_sq_le_sq' ((h.sq_sub_le x y).trans ?_) (by positivity))
  rw [mul_pow (ε * _)]
  exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (∑ v, x v ^ 2 - ∑ v, y v ^ 2)]) (sq_nonneg _)
theorem mixing [DecidableEq V] (h : IsExpandingFamily π ε) (h₀ : 0 ≤ ε) (S T : Finset V) :
    |∑ i, (#{v ∈ S | π i v ∈ T} : ℝ) - Fintype.card ι * #S * #T / Fintype.card V| ≤ ε * Fintype.card ι * √(#S * #T) := by
  have := (iff_isExpander.1 h).mixing (by positivity) S T
  rwa [sum_congr rfl (g := fun v => ∑ i, if π i v ∈ T then (1 : ℝ) else 0) fun v _ => by
    simp only [ofPerms, of_apply]; rw [sum_comm]; simp only [sum_ite_eq], sum_comm,
    sum_congr rfl fun i _ => sum_boole ..] at this
theorem exists_edge [Nonempty ι] (h : IsExpandingFamily π ε) {S T : Finset V} (hST : (ε * Fintype.card V) ^ 2 < #S * #T) :
    ∃ i, ∃ v ∈ S, π i v ∈ T := by
  classical
  by_contra! no
  have := h.sq_sub_le (fun v => if v ∈ S then 1 else 0) fun v => if v ∈ T then 1 else 0
  rw [sum_eq_zero (s := univ (α := ι)) fun i _ => sum_eq_zero fun v _ => by by_cases hv : v ∈ S <;> simp [hv, no i v]] at this
  replace this : (Fintype.card ι * #S * #T / Fintype.card V : ℝ) ^ 2 ≤ (ε * Fintype.card ι) ^ 2 * (#S * #T) := by simpa using this
  have pos : (0 : ℝ) < #S * #T := (sq_nonneg _).trans_lt hST
  have hV : (0 : ℝ) < Fintype.card V :=
    (pos_of_mul_pos_left pos (Nat.cast_nonneg _)).trans_le (by exact_mod_cast card_le_univ S)
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [div_pow, div_le_iff₀ (by positivity)] at this
  linarith [mul_lt_mul_of_pos_left hST (mul_pos pos (pow_pos hι 2))]
protected theorem symm (h : IsExpandingFamily π ε) : IsExpandingFamily (fun i => (π i).symm) ε := fun x hx => by
  have := h.sq_sub_le x fun v => ∑ i, x ((π i).symm v)
  rw [hx, sum_congr rfl fun i _ => ((π i).symm.sum_comp _).symm, sum_comm] at this
  simp only [apply_symm_apply, ← Finset.sum_mul, ← pow_two, mul_zero, zero_mul, zero_div, sub_zero] at this
  obtain le | lt := le_or_gt (∑ v, (∑ i, x ((π i).symm v)) ^ 2) 0
  · exact le.trans (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
  · exact le_of_mul_le_mul_right (by linarith) lt
theorem tanner [Nonempty ι] (h : IsExpandingFamily π ε) {T N : Finset V} (hN : ∀ i, ∀ v ∈ T, π i v ∈ N) :
    #T ≤ #N * (ε ^ 2 + (1 - ε ^ 2) * #T / Fintype.card V) := by
  classical
  obtain rfl | hT := T.eq_empty_or_nonempty
  · simp; positivity
  have := (iff_isExpander.1 h.symm).tanner (N := N) hT fun v hv w hw =>
    sum_eq_zero fun i _ => if_neg fun e => hv (by simpa [← e] using hN i w hw)
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  exact le_of_mul_le_mul_left (this.trans_eq (by ring)) (pow_pos hι 2)
theorem isSpectralExpander (h : IsExpandingFamily π ε) (h₀ : 0 ≤ ε) :
    (Multigraph.ofPerms π).IsSpectralExpander (2 * Fintype.card ι) (2 * ε * Fintype.card ι) := by
  refine ⟨Multigraph.ofPerms_regular π, fun x hx => ?_⟩
  have := abs_le.1 (h.abs_sub_le h₀ x x)
  rw [Multigraph.dotProduct_adjMatrix_mulVec, sum_congr rfl (g := fun e => 2 * (x e.2 * x (π e.1 e.2))) fun e _ => by
    simp only [Multigraph.ofPerms]; ring, ← Finset.mul_sum, Fintype.sum_prod_type, abs_le]
  simp only [hx, mul_zero, zero_div, pow_two, dotProduct] at this ⊢
  constructor <;> linarith [this.1, this.2]
theorem hasSpectralGap_bipartite (h : IsExpandingFamily π ε) (h₀ : 0 ≤ ε) :
    (Multigraph.bipartiteOfPerms π).HasSpectralGap (Fintype.card ι - ε * Fintype.card ι) := by
  refine (Multigraph.bipartiteOfPerms_regular π).hasSpectralGap_iff.2 fun x hx => ?_
  have := (abs_le.1 (h.abs_sub_le h₀ (fun v => x (.inl v)) fun v => x (.inr v))).2
  rw [Fintype.sum_sum_type, add_eq_zero_iff_eq_neg] at hx
  have neg : Fintype.card ι * (∑ v, x (.inl v)) * (∑ v, x (.inr v)) / Fintype.card V ≤ 0 := by
    rw [hx, mul_neg, neg_mul, neg_div, neg_nonpos, mul_assoc, ← pow_two]; positivity
  rw [Multigraph.dotProduct_adjMatrix_mulVec, sum_congr rfl (g := fun e => 2 * (x (.inl e.2) * x (.inr (π e.1 e.2))))
    fun e _ => by simp only [Multigraph.bipartiteOfPerms]; ring, ← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [pow_two, dotProduct, Fintype.sum_sum_type] at this ⊢
  linarith
theorem exists_sum_sq_sub_le (h : IsExpandingFamily π ε) (h₀ : 0 ≤ ε) (x : V → ℝ) :
    ∃ m, 2 * (1 - ε) * Fintype.card ι * ∑ v, (x v - m) ^ 2 ≤ ∑ i, ∑ v, (x v - x (π i v)) ^ 2 := by
  have := (h.isSpectralExpander h₀).hasSpectralGap.variance_le x
  rw [← Fintype.sum_sq_sub_average, Fintype.sum_prod_type] at this
  exact ⟨(∑ w, x w) / Fintype.card V, le_trans (le_of_eq (by congr 1; push_cast; ring)) this⟩
theorem of_quadratic (h : ∀ x : V → ℝ, ∑ v, x v = 0 → |∑ i, ∑ v, x v * x (π i v)| ≤ ε * Fintype.card ι * ∑ v, x v ^ 2) :
    IsExpandingFamily (Sum.elim π fun i => (π i).symm) ε := by
  classical
  refine iff_isExpander.2 (.of_symm ?_ (sum_ofPerms _) fun x hx => ?_)
  · rw [transpose_ofPerms]; ext v w
    simp only [ofPerms, of_apply, Fintype.sum_sum_type]
    exact add_comm _ _
  have back (i) : ∑ v, x v * x ((π i).symm v) = ∑ v, x v * x (π i v) := by
    rw [← Equiv.sum_comp (π i)]; simp only [symm_apply_apply, mul_comm]
  have := abs_le.1 (h x hx)
  rw [dotProduct, sum_congr rfl fun v _ => by rw [ofPerms_mulVec, Finset.mul_sum], sum_comm, abs_le]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, back, Fintype.card_sum, Nat.cast_add, dotProduct, pow_two] at this ⊢
  constructor <;> linarith [this.1, this.2]
theorem of_poincare {γ : ℝ} {i₀ : ι} (h₁ : ∀ v, π i₀ v = v) (hε : Fintype.card ι ^ 2 - γ / 2 ≤ (ε * Fintype.card ι) ^ 2)
    (h : ∀ x : V → ℝ, ∑ v, x v = 0 → γ * ∑ v, x v ^ 2 ≤ ∑ i, ∑ v, (x v - x (π i v)) ^ 2) : IsExpandingFamily π ε := by
  intro x hx
  have point (v) : ∑ i, (x v - x (π i v)) ^ 2 ≤ 2 * Fintype.card ι * ∑ i, x (π i v) ^ 2 - 2 * (∑ i, x (π i v)) ^ 2 := by
    have := single_le_sum (f := fun j => ∑ i, (x (π j v) - x (π i v)) ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (mem_univ i₀)
    simp only [h₁] at this
    refine this.trans_eq ?_
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_const, nsmul_eq_mul, card_univ]
    ring
  have total := sum_le_sum (s := univ) fun v _ => point v
  rw [sum_comm, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_comm (f := fun v i => x (π i v) ^ 2),
    sum_congr rfl fun i _ => Equiv.sum_comp (π i) (x · ^ 2), sum_const, nsmul_eq_mul, card_univ] at total
  linarith [h x hx, mul_le_mul_of_nonneg_right hε (sum_nonneg (s := univ) fun v _ => sq_nonneg (x v))]
end IsExpandingFamily
end

-- Shared/Algebra/Graphs/Margulis.lean
section
open Finset
namespace Margulis
variable {n : ℕ}
def shear (c : ZMod n) : Equiv.Perm (ZMod n × ZMod n) where
  toFun v := (v.1 + (2 * v.2 + c), v.2)
  invFun v := (v.1 - (2 * v.2 + c), v.2)
  left_inv v := by simp
  right_inv v := by simp
def shear' (c : ZMod n) : Equiv.Perm (ZMod n × ZMod n) where
  toFun v := (v.1, v.2 + (2 * v.1 + c))
  invFun v := (v.1, v.2 - (2 * v.1 + c))
  left_inv v := by simp
  right_inv v := by simp
@[simp] theorem shear_apply (c : ZMod n) (v) : shear c v = (v.1 + (2 * v.2 + c), v.2) := rfl
@[simp] theorem shear'_apply (c : ZMod n) (v) : shear' c v = (v.1, v.2 + (2 * v.1 + c)) := rfl
def generators (n : ℕ) : Fin 4 → Equiv.Perm (ZMod n × ZMod n) := ![shear 0, shear 1, shear' 0, shear' 1]
def family (n : ℕ) : Fin 4 ⊕ Fin 4 → Equiv.Perm (ZMod n × ZMod n) :=
  Sum.elim (generators n) fun i => (generators n i).symm
variable [NeZero n]
private def χ (a : ZMod n) : ℂ := ZMod.stdAddChar a
private theorem χ_eq_exp (a : ZMod n) : χ a = Complex.exp ((2 * Real.pi * a.valMinAbs / n : ℝ) * Complex.I) := by
  conv_lhs => rw [χ, ← a.coe_valMinAbs, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring
private theorem χ_add (a b : ZMod n) : χ (a + b) = χ a * χ b := AddChar.map_add_eq_mul ..
private theorem χ_zero : χ (0 : ZMod n) = 1 := AddChar.map_zero_eq_one _
private theorem χ_neg (a : ZMod n) : χ (-a) = starRingEnd ℂ (χ a) := AddChar.map_neg_eq_conj ..
private theorem sum_χ (u : ZMod n) : ∑ a, χ (a * u) = if u = 0 then (n : ℂ) else 0 := by
  simpa [χ] using AddChar.sum_mulShift u (ZMod.isPrimitive_stdAddChar n)
private theorem parseval_line (f g : ZMod n → ℂ) :
    ∑ a, (∑ u, f u * χ (-(a * u))) * starRingEnd ℂ (∑ u, g u * χ (-(a * u))) = n * ∑ u, f u * starRingEnd ℂ (g u) := by
  have (a u v : ZMod n) : f u * χ (-(a * u)) * starRingEnd ℂ (g v * χ (-(a * v))) =
      f u * starRingEnd ℂ (g v) * χ (a * (v - u)) := by
    rw [map_mul, ← χ_neg, mul_sub, sub_eq_add_neg, χ_add, neg_neg]; ring
  simp only [map_sum, sum_mul_sum, this]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_χ]
  simp [sub_eq_zero, mul_comm]
private def hat (x : ZMod n → ZMod n → ℝ) (a b : ZMod n) : ℂ := ∑ v, (∑ u, x u v * χ (-(a * u))) * χ (-(b * v))
private theorem parseval (x y : ZMod n → ZMod n → ℝ) :
    ∑ a, ∑ b, hat x a b * starRingEnd ℂ (hat y a b) = (n ^ 2 * ∑ u, ∑ v, x u v * y u v : ℝ) := by
  simp only [hat, parseval_line, ← mul_sum]
  rw [sum_comm]
  simp only [parseval_line, ← mul_sum, Complex.conj_ofReal]
  rw [sum_comm]; push_cast; ring
private theorem hat_swap (x : ZMod n → ZMod n → ℝ) (a b : ZMod n) : hat (fun u v => x v u) a b = hat x b a := by
  simp only [hat, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..
private theorem hat_shear (x : ZMod n → ZMod n → ℝ) (c a b : ZMod n) :
    hat (fun u v => x (u + (2 * v + c)) v) a b = χ (a * c) * hat x a (b - 2 * a) := by
  simp only [hat, sum_mul, mul_sum]
  refine sum_congr rfl fun v _ => Fintype.sum_equiv (Equiv.addRight (2 * v + c)) _ _ fun u => ?_
  simp only [Equiv.coe_addRight, mul_assoc, ← χ_add]
  rw [mul_left_comm, ← χ_add]
  congr 2; ring
private def size (a : ZMod n) : ℕ := a.valMinAbs.natAbs
private def weight (s t : ℕ) : ℕ := if t < s then 25 else if s < t then 16 else 20
private def load (a b : ZMod n) : ℕ := weight (size b) (size (b - 2 * a)) + weight (size b) (size (b + 2 * a))
private theorem two_mul_size_le (a : ZMod n) : 2 * size a ≤ n := by
  have := ZMod.natAbs_valMinAbs_le a
  unfold size; omega
private theorem size_intCast {k : ℤ} (hk : k.natAbs ≤ n) : size (k : ZMod n) = min k.natAbs (n - k.natAbs) := by
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k (k : ZMod n).valMinAbs n).1 (by simp)
  have := two_mul_size_le (k : ZMod n)
  have hn := NeZero.pos n
  unfold size at *
  have h₁ : j < 2 := lt_of_mul_lt_mul_left (a := (n : ℤ)) (by omega) (by omega)
  have h₂ : -2 < j := lt_of_mul_lt_mul_left (a := (n : ℤ)) (by omega) (by omega)
  obtain rfl | rfl | rfl : j = -1 ∨ j = 0 ∨ j = 1 := by omega
  all_goals omega
private theorem load_le_of_small {a b : ZMod n} (h : 2 * (size a + size b) < n) :
    load a b ≤ 41 ∧ (size b < size a → load a b ≤ 32) ∧ (0 < size a → size b = size a → load a b ≤ 36) := by
  have hp := size_intCast (n := n) (k := b.valMinAbs + 2 * a.valMinAbs) (by unfold size at h; omega)
  have hq := size_intCast (n := n) (k := b.valMinAbs - 2 * a.valMinAbs) (by unfold size at h; omega)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, ZMod.coe_valMinAbs, Int.cast_ofNat] at hp hq
  have w (t) : weight (size b) t ≤ 25 ∧ (size b ≤ t → weight (size b) t ≤ 20) ∧ (size b < t → weight (size b) t ≤ 16) := by
    unfold weight; split_ifs <;> omega
  have key (P Q : ℕ) (hP : P = size b + 2 * size a) (hQ : Q + size b = 2 * size a ∨ Q + 2 * size a = size b) (l : ℕ)
      (hl : l = weight (size b) (min P (n - P)) + weight (size b) (min Q (n - Q))) :
      l ≤ 41 ∧ (size b < size a → l ≤ 32) ∧ (0 < size a → size b = size a → l ≤ 36) := by
    have := w (min P (n - P)); have := w (min Q (n - Q))
    clear hp hq; omega
  rw [load, hp, hq]
  clear hp hq
  by_cases e : (b.valMinAbs + 2 * a.valMinAbs).natAbs = size b + 2 * size a
  · exact key _ _ e (by unfold size at e ⊢; omega) _ (add_comm ..)
  · exact key _ _ (by unfold size at e ⊢; omega) (by unfold size at e ⊢; omega) _ rfl
private theorem norm_one_add_χ_sq (a : ZMod n) : ‖1 + χ a‖ ^ 2 = 2 + 2 * Real.cos (2 * Real.pi * size a / n) := by
  have : Real.cos (2 * Real.pi * size a / n) = Real.cos (2 * Real.pi * a.valMinAbs / n) := by
    obtain h | h : a.valMinAbs = size a ∨ a.valMinAbs = -size a := Int.natAbs_eq _ <;> simp [h, neg_div]
  rw [this, Complex.sq_norm, Complex.normSq_apply, χ_eq_exp]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * a.valMinAbs / n)]
private theorem total_load_le {a b : ZMod n} (h : ¬(a = 0 ∧ b = 0)) :
    ‖1 + χ a‖ * load a b + ‖1 + χ b‖ * load b a ≤ 146 := by
  have ha := norm_nonneg (1 + χ a); have hb := norm_nonneg (1 + χ b)
  obtain small | large := lt_or_ge (2 * (size a + size b)) n
  · have h₁ := load_le_of_small small
    have h₂ := load_le_of_small (a := b) (b := a) (by omega)
    have : ¬(size a = 0 ∧ size b = 0) := by simpa [size] using h
    have : (load a b + load b a : ℝ) ≤ 73 := by exact_mod_cast (by omega : load a b + load b a ≤ 73)
    have two (c d : ZMod n) : ‖1 + χ c‖ * load c d ≤ 2 * load c d := mul_le_mul_of_nonneg_right
      (by linarith [norm_one_add_χ_sq c, Real.cos_le_one (2 * Real.pi * size c / n), sq_nonneg (‖1 + χ c‖ - 2)])
      (Nat.cast_nonneg _)
    linarith [two a b, two b a]
  · have fifty (c d : ZMod n) : ‖1 + χ c‖ * load c d ≤ ‖1 + χ c‖ * 50 := mul_le_mul_of_nonneg_left
      (by exact_mod_cast (by unfold load weight; split_ifs <;> omega : load c d ≤ 50)) (norm_nonneg _)
    have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
    have angle (c : ZMod n) : 2 * Real.pi * size c / n ≤ Real.pi := by
      have : (2 * size c : ℝ) ≤ n := by exact_mod_cast two_mul_size_le c
      rw [div_le_iff₀ hn]; linarith [mul_le_mul_of_nonneg_left this Real.pi_pos.le]
    have : Real.cos (2 * Real.pi * size a / n) ≤ Real.cos (Real.pi - 2 * Real.pi * size b / n) := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.2 (angle b)) (angle a) ?_
      have : (n : ℝ) ≤ 2 * (size a + size b) := by exact_mod_cast large
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]; linarith [mul_le_mul_of_nonneg_left this Real.pi_pos.le]
    rw [Real.cos_pi_sub] at this
    linarith [fifty a b, fifty b a, norm_one_add_χ_sq a, norm_one_add_χ_sq b, sq_nonneg (2 * ‖1 + χ a‖ - 3),
      sq_nonneg (2 * ‖1 + χ b‖ - 3)]
private theorem half_le (x : ZMod n → ZMod n → ℝ) :
    40 * |n ^ 2 * ∑ u, ∑ v, x u v * x (u + (2 * v + 0)) v + n ^ 2 * ∑ u, ∑ v, x u v * x (u + (2 * v + 1)) v| ≤
      ∑ a, ∑ b, ‖1 + χ a‖ * load a b * ‖hat x a b‖ ^ 2 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_add, ← parseval, ← parseval, ← sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  have amgm (s t : ℕ) (p q : ℝ) : 40 * (p * q) ≤ weight s t * p ^ 2 + weight t s * q ^ 2 := by
    unfold weight
    split_ifs <;> push_cast <;>
      first | omega | linarith [sq_nonneg (5 * p - 4 * q), sq_nonneg (4 * p - 5 * q), sq_nonneg (p - q)]
  rw [← sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ b, (‖1 + χ a‖ * weight (size b) (size (b - 2 * a)) * ‖hat x a b‖ ^ 2 +
          ‖1 + χ a‖ * weight (size (b - 2 * a)) (size b) * ‖hat x a (b - 2 * a)‖ ^ 2) := sum_le_sum fun b _ => by
      rw [hat_shear, hat_shear, ← mul_add, ← map_add, ← add_mul, mul_zero, mul_one, χ_zero, norm_mul, Complex.norm_conj, norm_mul]
      linarith [mul_le_mul_of_nonneg_left (amgm (size b) (size (b - 2 * a)) ‖hat x a b‖ ‖hat x a (b - 2 * a)‖)
        (norm_nonneg (1 + χ a))]
    _ = _ := by
      simp only [load, Nat.cast_add, mul_add, add_mul, sum_add_distrib]
      congr 1
      exact (Fintype.sum_equiv (Equiv.addRight (2 * a)) _ _ (by simp)).symm
private theorem quadratic_le (f : ZMod n × ZMod n → ℝ) (hf : ∑ v, f v = 0) :
    |∑ i, ∑ v, f v * f (generators n i v)| ≤ 73 / 80 * Fintype.card (Fin 4) * ∑ v, f v ^ 2 := by
  obtain ⟨x, rfl⟩ : ∃ x : ZMod n → ZMod n → ℝ, f = fun v => x v.1 v.2 := ⟨fun u v => f (u, v), rfl⟩
  have h₁ := half_le x
  have h₂ := half_le fun u v => x v u
  simp only [hat_swap x] at h₂
  rw [sum_comm, sum_comm (f := fun u v => x v u * x v (u + (2 * v + 1))),
    sum_comm (f := fun a b => ‖1 + χ a‖ * load a b * ‖hat x b a‖ ^ 2)] at h₂
  have zero : hat x 0 0 = 0 := by
    rw [Fintype.sum_prod_type, sum_comm] at hf
    simpa [hat, χ_zero] using congrArg Complex.ofReal hf
  have norm : ∑ a, ∑ b, ‖hat x a b‖ ^ 2 = n ^ 2 * ∑ u, ∑ v, x u v * x u v := Complex.ofReal_injective <| by
    rw [← parseval]; simp only [Complex.ofReal_sum, Complex.sq_norm, Complex.mul_conj]
  have total : ∑ a, ∑ b, (‖1 + χ a‖ * load a b + ‖1 + χ b‖ * load b a) * ‖hat x a b‖ ^ 2 ≤ ∑ a, ∑ b, 146 * ‖hat x a b‖ ^ 2 :=
    sum_le_sum fun a _ => sum_le_sum fun b _ => by
      by_cases h : a = 0 ∧ b = 0
      · simp [h.1, h.2, zero]
      · exact mul_le_mul_of_nonneg_right (total_load_le h) (sq_nonneg _)
  simp only [add_mul, sum_add_distrib, ← mul_sum, norm] at total
  have hn : (0 : ℝ) < n ^ 2 := by have := NeZero.pos n; positivity
  refine le_of_mul_le_mul_left ?_ hn
  rw [← mul_add, abs_mul, abs_of_pos hn] at h₁ h₂
  have split : ∑ i, ∑ v : ZMod n × ZMod n, x v.1 v.2 * x (generators n i v).1 (generators n i v).2 =
      (∑ u, ∑ v, x u v * x (u + (2 * v + 0)) v + ∑ u, ∑ v, x u v * x (u + (2 * v + 1)) v) +
      (∑ u, ∑ v, x u v * x u (v + (2 * u + 0)) + ∑ u, ∑ v, x u v * x u (v + (2 * u + 1))) := by
    rw [Fin.sum_univ_four, add_assoc]; simp only [Fintype.sum_prod_type]; rfl
  rw [split]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hn.le).trans ?_
  simp only [Fintype.sum_prod_type, pow_two (x _ _), Fintype.card_fin, Nat.cast_ofNat]
  linarith
def graph (n : ℕ) : Multigraph (ZMod n × ZMod n) (Fin 4 × ZMod n × ZMod n) := .ofPerms (generators n)
theorem graph_regular (n : ℕ) [NeZero n] : (graph n).IsRegularOfDegree 8 := Multigraph.ofPerms_regular (generators n)
theorem isSpectralExpander (n : ℕ) [NeZero n] : (graph n).IsSpectralExpander 8 (73 / 10) := by
  refine ⟨graph_regular n, fun x hx => ?_⟩
  have := abs_le.1 (quadratic_le x hx)
  rw [Multigraph.dotProduct_adjMatrix_mulVec, sum_congr rfl (g := fun e => 2 * (x e.2 * x (generators n e.1 e.2))) fun e _ => by
    simp only [graph, Multigraph.ofPerms]; ring, ← mul_sum, Fintype.sum_prod_type, abs_le]
  simp only [pow_two, dotProduct, Fintype.card_fin, Nat.cast_ofNat] at this ⊢
  constructor <;> linarith [this.1, this.2]
theorem isEdgeExpander (n : ℕ) [NeZero n] : (graph n).IsEdgeExpander (7 / 20) := by
  rw [show (7 / 20 : ℝ) = ((8 : ℕ) - 73 / 10) / 2 by norm_num]
  exact (isSpectralExpander n).hasSpectralGap.isEdgeExpander
theorem isExpandingFamily (n : ℕ) [NeZero n] : IsExpandingFamily (family n) (73 / 80) := .of_quadratic quadratic_le
end Margulis
end

-- MonotoneMatching/Graph/Expander.lean
section
namespace MonotoneMatching
open Finset Equiv
abbrev Torus (q : ℕ) := ZMod q × ZMod q
abbrev Generator := Fin 4 ⊕ Fin 4
def walk (q : ℕ) (word : List Generator) : Perm (Torus q) := (word.map (Margulis.family q)).prod
@[simp] theorem walk_nil (q : ℕ) : walk q [] = 1 := rfl
theorem walk_cons (q : ℕ) (g : Generator) (word : List Generator) : walk q (g :: word) = Margulis.family q g * walk q word :=
  List.prod_cons
def backwards (word : List Generator) : List Generator := (word.map Sum.swap).reverse
theorem walk_backwards (q : ℕ) (word : List Generator) : walk q (backwards word) = (walk q word)⁻¹ := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    have : Margulis.family q g.swap = (Margulis.family q g)⁻¹ := by cases g <;> rfl
    rw [walk_cons, mul_inv_rev, ← ih, ← this]
    simp [walk, backwards]
theorem expands_of_isExpandingFamily {A P : Type} [Fintype A] [Nonempty A] [Fintype P] [DecidableEq P] {π : A → Perm P}
    (h : IsExpandingFamily π (1 / 2)) : Expands π := by
  suffices ∀ π : A → Perm P, IsExpandingFamily π (1 / 2) → ∀ T : Finset P, 9 * #T ≤ Fintype.card P →
      3 * #T ≤ #(T.biUnion fun p => univ.image fun i => π i p) from ⟨this _ h, this _ h.symm⟩
  intro π h T small
  have tanner := h.tanner (T := T) (N := T.biUnion fun p => univ.image fun i => π i p) fun i p hp =>
    mem_biUnion.2 ⟨p, hp, mem_image_of_mem _ (mem_univ i)⟩
  generalize #(T.biUnion fun p => univ.image fun i => π i p) = N at tanner ⊢
  have density : (#T : ℝ) / Fintype.card P ≤ 1 / 9 := by
    have : (9 * #T : ℝ) ≤ Fintype.card P := by exact_mod_cast small
    exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) (by linarith)
  rw [mul_div_assoc] at tanner
  have : (3 * #T : ℝ) ≤ N := by linarith [mul_le_mul_of_nonneg_left density (Nat.cast_nonneg N)]
  exact_mod_cast this
theorem expands_walk (q : ℕ) [NeZero q] : Expands fun word : Fin 8 → Generator => walk q (List.ofFn word) := by
  simp only [walk, List.map_ofFn]
  exact expands_of_isExpandingFamily (((Margulis.isExpandingFamily q).words 8).mono (by norm_num) (by norm_num))
end MonotoneMatching
end

-- MonotoneMatching/Graph/DegreeThree.lean
section
namespace MonotoneMatching
open Finset Equiv
variable {V : Type} {Δ : ℕ} (σ : Fin (Δ + 1) → Perm V)
def unionOfPerms : BipartiteGraph V := {e | ∃ c, σ c e.1 = e.2}
abbrev PathVertex (Δ : ℕ) := Fin (Δ + 1) ⊕ Fin Δ
def split (X : BipartiteGraph V) : BipartiteGraph (V × PathVertex Δ) :=
  {e | match e with
    | ((u, .inl c), (w, .inl c')) => (c = c' ∧ σ c u = w) ∧ (u, w) ∈ X
    | ((u, .inl c), (w, .inr l)) | ((u, .inr l), (w, .inl c)) => u = w ∧ (c = l.castSucc ∨ c = l.succ)
    | ((_, .inr _), (_, .inr _)) => False}
private def edgeColor : PathVertex Δ → PathVertex Δ → Fin 3
  | .inl c, .inr l | .inr l, .inl c => if c = l.castSucc then 1 else 2
  | _, _ => 0
theorem degreeAtMost_split [Fintype V] (X : BipartiteGraph V) : DegreeAtMost (split σ X) 3 := by
  have colored {s : Set (V × PathVertex Δ)} (color : V × PathVertex Δ → Fin 3) (proper : s.InjOn color) : s.ncard ≤ 3 := by
    simpa [Set.ncard_univ] using Set.ncard_le_ncard_of_injOn (t := Set.univ) color (fun _ _ => trivial) proper
  have injective (c u w) : σ c u = σ c w → u = w := fun h => (σ c).injective h
  refine degreeAtMost_iff.2 ⟨fun a => colored (edgeColor a.2 ·.2) ?_, fun a => colored (edgeColor ·.2 a.2) ?_⟩ <;>
    rcases a with ⟨u, c | l⟩ <;> rintro ⟨w, c₁ | l₁⟩ h₁ ⟨w', c₂ | l₂⟩ h₂ <;>
    simp only [split, Set.mem_ofPred_eq, edgeColor] at h₁ h₂ ⊢ <;> grind
variable {σ} {X : BipartiteGraph V}
theorem HasPerfectMatching.split [Finite V] (h : HasPerfectMatching X) (hX : X ⊆ unionOfPerms σ) :
    HasPerfectMatching (split σ X) := by
  rw [hasPerfectMatching_iff] at h ⊢
  obtain ⟨τ, hτ⟩ := h
  choose used hused using fun u => hX (hτ u)
  let partner : V × PathVertex Δ → V × PathVertex Δ
    | (u, .inl c) => (used u).insertNth (α := fun _ => V × PathVertex Δ) (τ u, .inl (used u)) (fun l => (u, .inr l)) c
    | (w, .inr l) => (w, .inl ((used (τ.symm w)).succAbove l))
  have onto : Function.Surjective partner := by
    rintro ⟨w, c | l⟩
    · obtain rfl | ⟨l, rfl⟩ := (used (τ.symm w)).eq_self_or_eq_succAbove c
      exacts [⟨(τ.symm w, .inl (used (τ.symm w))), by simp [partner]⟩, ⟨(w, .inr l), rfl⟩]
    · exact ⟨(w, .inl ((used w).succAbove l)), by simp [partner]⟩
  have adjacent (c : Fin (Δ + 1)) (l : Fin Δ) : c.succAbove l = l.castSucc ∨ c.succAbove l = l.succ := by
    rw [Fin.succAbove]; split_ifs <;> simp
  refine ⟨.ofBijective partner (Finite.surjective_iff_bijective.1 onto), fun a => ?_⟩
  show (a, partner a) ∈ MonotoneMatching.split σ X
  rcases a with ⟨u, c | l⟩
  · obtain rfl | ⟨l, rfl⟩ := (used u).eq_self_or_eq_succAbove c
    · simp only [partner, Fin.insertNth_apply_same]
      exact ⟨⟨rfl, hused u⟩, hτ u⟩
    · simp only [partner, Fin.insertNth_apply_succAbove]
      exact ⟨rfl, adjacent _ l⟩
  · exact ⟨rfl, adjacent _ l⟩
theorem HasSurplus.split (h : HasSurplus X) : HasSurplus (split σ X) := by
  obtain ⟨L, R, closed, surplus⟩ := h
  let side (ports links : Finset V) : Finset (V × PathVertex Δ) :=
    ((ports ×ˢ univ).disjSum (links ×ˢ univ)).map (prodSumDistrib V (Fin (Δ + 1)) (Fin Δ)).symm.toEmbedding
  refine ⟨side L R, side R L, ?_, ?_⟩
  · rintro ⟨⟨u, c | l⟩, ⟨w, c' | l'⟩⟩ edge
    · simpa [side] using closed _ edge.2
    · simp [side, edge.1]
    · simp [side, edge.1]
    · exact edge.elim
  · simp only [side, card_map, card_disjSum, card_product, card_univ, Fintype.card_fin, surplus]
    ring
theorem HardToSeparate.split [Finite V] {s : ℕ} (h : HardToSeparate (unionOfPerms σ) s) :
    HardToSeparate (split σ Set.univ) s := by
  refine h.reduce (MonotoneMatching.split σ) ?projection ?subgraph (fun _ hX perfect => perfect.split hX) fun _ => .split
  case projection =>
    rintro ⟨⟨u, c | l⟩, ⟨w, c' | l'⟩⟩
    · by_cases edge : c = c' ∧ σ c u = w
      exacts [.inr ⟨(u, w), fun _ => and_iff_right edge⟩, .inl ⟨False, fun _ => iff_false_intro fun h => edge h.1⟩]
    · exact .inl ⟨u = w ∧ (c = l'.castSucc ∨ c = l'.succ), fun _ => .rfl⟩
    · exact .inl ⟨u = w ∧ (c' = l.castSucc ∨ c' = l.succ), fun _ => .rfl⟩
    · exact .inl ⟨False, fun _ => .rfl⟩
  case subgraph =>
    rintro X - ⟨⟨u, c | l⟩, ⟨w, c' | l'⟩⟩ edge
    exacts [⟨edge.1, trivial⟩, edge, edge, edge]
end MonotoneMatching
end

-- MonotoneMatching/Graph/Numbering.lean
section
namespace MonotoneMatching
variable {V : Type} {Γ : BipartiteGraph V} {N n : ℕ} {vertex : ℕ → V}
def NumberedAdj (Γ : BipartiteGraph V) (N : ℕ) (vertex : ℕ → V) (u w : ℕ) : Prop :=
  u < N ∧ w < N ∧ (vertex u, vertex w) ∈ Γ ∨ N ≤ u ∧ u = w
def numbered (Γ : BipartiteGraph V) (N : ℕ) (vertex : ℕ → V) (n : ℕ) : BipartiteGraph (Fin n) :=
  {e | NumberedAdj Γ N vertex e.1 e.2}
theorem DegreeAtMost.numbered [Fintype V] {Δ : ℕ} (h : DegreeAtMost Γ Δ) (hΔ : 1 ≤ Δ)
    (injective : ∀ u < N, ∀ w < N, vertex u = vertex w → u = w) : DegreeAtMost (numbered Γ N vertex n) Δ := by
  have left (Γ : BipartiteGraph V) (h : ∀ u, {w | (u, w) ∈ Γ}.ncard ≤ Δ) (u : Fin n) :
      {w : Fin n | NumberedAdj Γ N vertex u w}.ncard ≤ Δ := by
    by_cases hu : u < N
    · have old {w : Fin n} (edge : NumberedAdj Γ N vertex u w) := (edge.resolve_right (by omega)).2
      refine le_trans ?_ (h (vertex u))
      exact Set.ncard_le_ncard_of_injOn (fun w : Fin n => vertex w) (fun _ edge => (old edge).2)
        fun _ edge _ edge' same => Fin.ext (injective _ (old edge).1 _ (old edge').1 same)
    · refine le_trans ((Set.ncard_mono fun w edge => ?_).trans (Set.ncard_singleton u).le) hΔ
      exact Fin.ext (edge.resolve_left fun old => hu old.1).2.symm
  rw [degreeAtMost_iff] at h ⊢
  refine ⟨left Γ h.1, fun w => le_of_eq_of_le (congrArg _ (Set.ext fun u => ?_)) (left (Prod.swap ⁻¹' Γ) h.2 w)⟩
  exact or_congr and_left_comm (by dsimp only; omega)
theorem HardToSeparate.numbered [Fintype V] {s : ℕ} (h : HardToSeparate Γ s)
    (injective : ∀ u < N, ∀ w < N, vertex u = vertex w → u = w) (card : Fintype.card V = N) (fits : N ≤ n) :
    HardToSeparate (numbered Γ N vertex n) s := by
  let e : Fin N ≃ V := .ofBijective (vertex ·) <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun u w same => Fin.ext (injective _ u.2 _ w.2 same), by rw [card, Fintype.card_fin]⟩
  have inverse (a : V) : vertex (e.symm a) = a := e.apply_symm_apply a
  refine h.embed (e.symm.toEmbedding.trans (Fin.castLEEmb fits)) ?edges ?twins
  case edges => exact fun ⟨a, b⟩ edge => .inl ⟨(e.symm a).2, (e.symm b).2, by simpa [inverse] using edge⟩
  case twins => exact fun w new => .inr ⟨not_lt.1 fun old => new ⟨e ⟨w, old⟩, by simp⟩, rfl⟩
end MonotoneMatching
end

-- MonotoneMatching/Graph/Explicit.lean
section
namespace MonotoneMatching
open Equiv
structure Blueprint where
  T : Type
  [fintype : Fintype T]
  [nonempty : Nonempty T]
  Δ : ℕ
  word : Fin (Δ + 1) → List Generator
  shuffle : Fin (Δ + 1) → Perm T
instance (B : Blueprint) : Fintype B.T := B.fintype
instance (B : Blueprint) : Nonempty B.T := B.nonempty
def Blueprint.perms (B : Blueprint) (q : ℕ) (c : Fin (B.Δ + 1)) : Perm (Torus q × B.T) :=
  (walk q (B.word c)).prodCongr (B.shuffle c)
theorem exists_blueprint {A : Type} [Finite A] (word : A → List Generator) (T : Type) [Fintype T] [Nonempty T] :
    ∃ B : Blueprint, ∀ (q s : ℕ) [NeZero q],
      HardToSeparate (blowUp (fun i => walk q (word i)) T) s → HardToSeparate (unionOfPerms (B.perms q)) s := by
  classical
  let move (m : Option (A ⊕ A)) : List Generator := m.elim [] (Sum.elim word fun i => backwards (word i))
  obtain ⟨_ | Δ, ⟨e⟩⟩ := Finite.exists_equiv_fin (Option (A ⊕ A) × Perm (Bool × T))
  · exact (e (none, 1)).elim0
  let B : Blueprint := { T := Bool × T, Δ, word := fun c => move (e.symm c).1, shuffle := fun c => (e.symm c).2 }
  have edge {q} (m) (a b : Torus q × Bool × T) (h : walk q (move m) a.1 = b.1) : (a, b) ∈ unionOfPerms (B.perms q) :=
    ⟨e (m, swap a.2 b.2), show (walk q (move (e.symm (e _)).1) a.1, (e.symm (e _)).2 a.2) = b by simp [h]⟩
  refine ⟨B, fun q s _ hard => ?_⟩
  refine hard.embed (W := Torus q × Bool × T) ⟨fun a => (a.1.elim id id, a.1.isLeft, a.2), ?injective⟩ ?edges
    fun a _ => edge none a a rfl
  case injective => rintro ⟨p | p, t⟩ ⟨p' | p', t'⟩ <;> simp
  case edges =>
    rintro ⟨⟨u, t⟩, ⟨w, t'⟩⟩ ((rfl : u = w) | ⟨i, (rfl : nb _ u i = w)⟩)
    · exact edge none _ _ rfl
    · rcases u with p | h
      · exact edge (some (.inl i)) _ _ rfl
      · exact edge (some (.inr i)) _ _ (DFunLike.congr_fun (walk_backwards q (word i)) h)
namespace Blueprint
variable (B : Blueprint)
abbrev Kind := B.T × PathVertex B.Δ
def kinds : ℕ := Fintype.card B.Kind
theorem kinds_pos : 0 < B.kinds := Fintype.card_pos
def side (n : ℕ) : ℕ := max 1 (n / B.kinds).sqrt
instance (n : ℕ) : NeZero (B.side n) := ⟨by rw [side]; omega⟩
def kind (u : ℕ) : B.Kind := (Fintype.equivFin B.Kind).symm ⟨u % B.kinds, Nat.mod_lt _ B.kinds_pos⟩
def point (q u : ℕ) : Torus q := ((u / B.kinds : ℕ), (u / B.kinds / q : ℕ))
def vertex (q u : ℕ) : (Torus q × B.T) × PathVertex B.Δ := ((B.point q u, (B.kind u).1), (B.kind u).2)
def graph (n : ℕ) : BipartiteGraph (Fin n) :=
  numbered (split (B.perms (B.side n)) Set.univ) (B.kinds * B.side n * B.side n) (B.vertex (B.side n)) n
theorem vertex_injective (q : ℕ) : ∀ u < B.kinds * q * q, ∀ w < B.kinds * q * q, B.vertex q u = B.vertex q w → u = w := by
  intro u hu w hw same
  simp only [vertex, point, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff'] at same
  obtain ⟨⟨⟨middle, first⟩, kind₁⟩, kind₂⟩ := same
  have last : u % B.kinds = w % B.kinds := congrArg Fin.val ((Fintype.equivFin B.Kind).symm.injective (Prod.ext kind₁ kind₂))
  have small {u} (hu : u < B.kinds * q * q) : u / B.kinds / q % q = u / B.kinds / q :=
    Nat.mod_eq_of_lt (by rw [Nat.div_div_eq_div_mul]; exact Nat.div_lt_of_lt_mul hu)
  rw [small hu, small hw] at first
  exact Nat.ext_div_mod (Nat.ext_div_mod first middle) last
theorem degreeAtMost_graph (n : ℕ) : DegreeAtMost (B.graph n) 3 :=
  (degreeAtMost_split _ _).numbered (by norm_num) (B.vertex_injective _)
theorem side_spec {n : ℕ} (hn : B.kinds ≤ n) : B.kinds * B.side n ^ 2 ≤ n ∧ n ≤ 4 * B.kinds * B.side n ^ 2 := by
  have pos : 1 ≤ (n / B.kinds).sqrt := Nat.le_sqrt.2 (Nat.div_pos hn B.kinds_pos)
  rw [side, max_eq_right pos]
  refine ⟨(Nat.mul_le_mul_left _ (Nat.sqrt_le' _)).trans (Nat.mul_div_le _ _), ?_⟩
  calc n ≤ B.kinds * (n / B.kinds + 1) := (Nat.lt_mul_div_succ n B.kinds_pos).le
    _ ≤ B.kinds * ((n / B.kinds).sqrt + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.lt_succ_sqrt' _)
    _ ≤ B.kinds * (2 * (n / B.kinds).sqrt) ^ 2 := by gcongr; omega
    _ = _ := by ring
theorem hardToSeparate_graph {n s : ℕ} (hn : B.kinds ≤ n) (h : HardToSeparate (unionOfPerms (B.perms (B.side n))) s) :
    HardToSeparate (B.graph n) s := by
  refine h.split.numbered (B.vertex_injective _) ?_ (le_of_eq_of_le (by ring) (B.side_spec hn).1)
  simp only [kinds, Fintype.card_prod, ZMod.card]
  ring
end Blueprint
end MonotoneMatching
end

-- MonotoneMatching/LogSpace/Functions.lean
section
namespace MonotoneMatching
structure Env where
  input : List Bool
  var : ℕ → ℕ
def Env.bind (e : Env) (k i v : ℕ) : Env := ⟨e.input, fun j => if j = k then i else if j = k + 1 then v else e.var j⟩
structure Env.Below (e : Env) (k B : ℕ) : Prop where
  two_le : 2 ≤ B
  input : e.input.length ≤ B
  var : ∀ i < k, e.var i ≤ B
def Env.PolyBounded (k : ℕ) (f : Env → ℕ) : Prop := ∃ c, ∀ e B, e.Below k B → f e ≤ B ^ c
def loop (start : ℕ) (step : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => start
  | i + 1 => step i (loop start step i)
inductive LogFun : ℕ → (Env → ℕ) → Prop
  | zero {k} : LogFun k fun _ => 0
  | var (k) : LogFun (k + 1) fun e => e.var k
  | length {k} : LogFun k fun e => e.input.length
  | mono {k k' f} : LogFun k f → k ≤ k' → LogFun k' f
  | succ {k f} : LogFun k f → LogFun k fun e => f e + 1
  | bit {k f} : LogFun k f → LogFun k fun e => if e.input[f e]? = some true then 1 else 0
  | bounded_loop {k start step n b} : LogFun k start → LogFun (k + 2) step → LogFun k n → Env.PolyBounded k b →
      (∀ e, ∀ i ≤ n e, loop (start e) (fun i v => step (e.bind k i v)) i ≤ b e) →
      LogFun k fun e => loop (start e) (fun i v => step (e.bind k i v)) (n e)
variable {k : ℕ} {f g : Env → ℕ}
theorem Env.Below.pow_le_pow {e : Env} {B c c' : ℕ} (h : e.Below k B) (le : c ≤ c') : B ^ c ≤ B ^ c' :=
  Nat.pow_le_pow_right (by have := h.two_le; omega) le
theorem Env.PolyBounded.add (hf : Env.PolyBounded k f) (hg : Env.PolyBounded k g) : Env.PolyBounded k fun e => f e + g e := by
  obtain ⟨c, hf⟩ := hf
  obtain ⟨d, hg⟩ := hg
  refine ⟨c + d + 1, fun e B h => ?_⟩
  have := (hf e B h).trans (h.pow_le_pow (Nat.le_add_right c d))
  have := (hg e B h).trans (h.pow_le_pow (Nat.le_add_left d c))
  calc f e + g e ≤ B ^ (c + d) * 2 := by omega
    _ ≤ B ^ (c + d) * B := Nat.mul_le_mul_left _ h.two_le
theorem Env.PolyBounded.mul (hf : Env.PolyBounded k f) (hg : Env.PolyBounded k g) : Env.PolyBounded k fun e => f e * g e :=
  let ⟨c, hf⟩ := hf
  let ⟨d, hg⟩ := hg
  ⟨c + d, fun e B h => Nat.pow_add B c d ▸ Nat.mul_le_mul (hf e B h) (hg e B h)⟩
theorem LogFun.polyBounded (h : LogFun k f) : Env.PolyBounded k f := by
  induction h with
  | zero => exact ⟨0, fun _ _ _ => Nat.zero_le _⟩
  | var k => exact ⟨1, fun e B h => by simpa using h.var k k.lt_succ_self⟩
  | length => exact ⟨1, fun e B h => by simpa using h.input⟩
  | mono _ le ih => exact ih.imp fun c hc e B h => hc e B ⟨h.two_le, h.input, fun i hi => h.var i (hi.trans_le le)⟩
  | succ _ ih => exact ih.add ⟨0, fun _ _ _ => le_rfl⟩
  | bit => exact ⟨0, fun _ _ _ => by dsimp only; split <;> simp⟩
  | bounded_loop _ _ _ poly small => exact poly.imp fun c hc e B h => (small e _ le_rfl).trans (hc e B h)
theorem LogFun.eq_of_agree (h : LogFun k f) {e e' : Env} (input : e.input = e'.input) (var : ∀ i < k, e.var i = e'.var i) :
    f e = f e' := by
  induction h generalizing e e' with
  | zero => rfl
  | var k => exact var k k.lt_succ_self
  | length => exact congrArg _ input
  | mono _ le ih => exact ih input fun i hi => var i (hi.trans_le le)
  | succ _ ih => exact congrArg (· + 1) (ih input var)
  | bit _ ih => simp only [ih input var, input]
  | @bounded_loop k _ step _ _ _ _ _ _ _ start_eq step_eq n_eq =>
    have (i v : ℕ) : step (e.bind k i v) = step (e'.bind k i v) := step_eq input fun j _ => by grind [Env.bind]
    simp only [start_eq input var, n_eq input var, this]
end MonotoneMatching
end

-- MonotoneMatching/LogSpace/Calculus.lean
section
namespace MonotoneMatching
open Finset
open Classical in
structure LogPred (k : ℕ) (p : Env → Prop) : Prop where
  indicator : LogFun k fun e => if p e then 1 else 0
abbrev LogFun₂ (k : ℕ) (f : Env → ℕ → ℕ → ℕ) : Prop :=
  ∀ k' a b, k ≤ k' → LogFun k' a → LogFun k' b → LogFun k' fun e => f e (a e) (b e)
abbrev LogPred₁ (k : ℕ) (p : Env → ℕ → Prop) : Prop := ∀ k' a, k ≤ k' → LogFun k' a → LogPred k' fun e => p e (a e)
abbrev LogPred₂ (k : ℕ) (p : Env → ℕ → ℕ → Prop) : Prop :=
  ∀ k' a b, k ≤ k' → LogFun k' a → LogFun k' b → LogPred k' fun e => p e (a e) (b e)
variable {k : ℕ} {f g n b start : Env → ℕ} {p q : Env → Prop}
theorem LogPred.mono {k' : ℕ} (h : LogPred k p) (le : k ≤ k') : LogPred k' p := ⟨h.indicator.mono le⟩
theorem LogFun.congr (h : LogFun k f) (eq : ∀ e, g e = f e) : LogFun k g := funext eq ▸ h
theorem LogPred.congr (h : LogPred k p) (eq : ∀ e, q e ↔ p e) : LogPred k q := funext (fun e => propext (eq e)) ▸ h
theorem LogFun.loop_of_polyBounded {step : Env → ℕ → ℕ → ℕ} (hstart : LogFun k start) (hstep : LogFun₂ k step) (hn : LogFun k n)
    (hb : Env.PolyBounded k b) (small : ∀ e, ∀ i ≤ n e, loop (start e) (step e) i ≤ b e) :
    LogFun k fun e => loop (start e) (step e) (n e) := by
  have const (c : ℕ) : LogFun k fun _ => c := c.rec .zero fun _ ih => ih.succ
  have same (e : Env) : (fun i v => step (e.bind k i v) ((e.bind k i v).var k) ((e.bind k i v).var (k + 1))) = step e := by
    funext i v
    rw [show (e.bind k i v).var k = i by simp [Env.bind], show (e.bind k i v).var (k + 1) = v by simp [Env.bind]]
    exact (hstep k _ _ le_rfl (const i) (const v)).eq_of_agree rfl fun j _ => (if_neg (by omega)).trans (if_neg (by omega))
  have body := hstep (k + 2) _ _ (by omega) ((LogFun.var k).mono (by omega)) (.var (k + 1))
  exact (hstart.bounded_loop body hn hb fun e => by rw [same]; exact small e).congr fun e => by rw [same]
theorem LogFun.recurrence (σ : Env → ℕ → ℕ) (step : Env → ℕ → ℕ → ℕ) (hstart : LogFun k fun e => σ e 0) (hstep : LogFun₂ k step)
    (hn : LogFun k n) (hb : Env.PolyBounded k b) (next : ∀ e, ∀ i < n e, σ e (i + 1) = step e i (σ e i))
    (small : ∀ e, ∀ i ≤ n e, σ e i ≤ b e) : LogFun k fun e => σ e (n e) := by
  have eq (e i) (hi : i ≤ n e) : σ e i = loop (σ e 0) (step e) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [loop, ← ih (by omega), next e i hi]
  exact (hstart.loop_of_polyBounded hstep hn hb fun e i hi => eq e i hi ▸ small e i hi).congr fun e => eq e _ le_rfl
theorem LogFun.const (c : ℕ) : LogFun k fun _ => c := c.rec .zero fun _ ih => ih.succ
theorem LogFun.add (hf : LogFun k f) (hg : LogFun k g) : LogFun k fun e => f e + g e :=
  .recurrence (fun e i => f e + i) (fun _ _ v => v + 1) hf (fun _ _ _ _ _ hv => hv.succ) hg (hf.polyBounded.add hg.polyBounded)
    (fun _ _ _ => rfl) fun _ _ _ => by omega
theorem LogFun.mul (hf : LogFun k f) (hg : LogFun k g) : LogFun k fun e => f e * g e :=
  .recurrence (fun e i => f e * i) (fun e _ v => v + f e) .zero (fun _ _ _ le _ hv => hv.add (hf.mono le)) hg (hf.polyBounded.mul hg.polyBounded)
    (fun _ _ _ => rfl) fun _ _ hi => Nat.mul_le_mul_left _ hi
theorem LogFun.sub (hf : LogFun k f) (hg : LogFun k g) : LogFun k fun e => f e - g e :=
  have pred {k v} (hv : LogFun k v) : LogFun k fun e => v e - 1 :=
    .recurrence (fun _ i => i - 1) (fun _ i _ => i) .zero (fun _ _ _ _ hi _ => hi) hv hv.polyBounded (fun _ _ _ => rfl) fun _ _ _ => by omega
  .recurrence (fun e i => f e - i) (fun _ _ v => v - 1) hf (fun _ _ _ _ _ hv => pred hv) hg hf.polyBounded
    (fun _ _ _ => rfl) fun _ _ _ => Nat.sub_le _ _
theorem LogFun.pow_const (hf : LogFun k f) (c : ℕ) : LogFun k fun e => f e ^ c :=
  c.rec (.const 1) fun _ ih => ih.mul hf
theorem LogFun.min (hf : LogFun k f) (hg : LogFun k g) : LogFun k fun e => min (f e) (g e) :=
  (hf.sub (hf.sub hg)).congr fun _ => by omega
theorem LogPred.eq_zero (hf : LogFun k f) : LogPred k fun e => f e = 0 :=
  ⟨((LogFun.const 1).sub hf).congr fun _ => by split <;> omega⟩
theorem LogPred.const (p : Prop) : LogPred k fun _ => p := ⟨.const _⟩
theorem LogPred.bit (hf : LogFun k f) : LogPred k fun e => e.input[f e]? = some true :=
  ⟨hf.bit.congr fun _ => by split <;> rfl⟩
theorem LogPred.not (hp : LogPred k p) : LogPred k fun e => ¬p e := (eq_zero hp.indicator).congr fun _ => by simp
theorem LogPred.and (hp : LogPred k p) (hq : LogPred k q) : LogPred k fun e => p e ∧ q e :=
  (eq_zero (hp.indicator.mul hq.indicator)).not.congr fun _ => by simp [and_comm]
theorem LogPred.or (hp : LogPred k p) (hq : LogPred k q) : LogPred k fun e => p e ∨ q e :=
  (hp.not.and hq.not).not.congr fun _ => by tauto
theorem LogPred.le (hf : LogFun k f) (hg : LogFun k g) : LogPred k fun e => f e ≤ g e :=
  (eq_zero (hf.sub hg)).congr fun _ => by omega
theorem LogPred.lt (hf : LogFun k f) (hg : LogFun k g) : LogPred k fun e => f e < g e := le hf.succ hg
theorem LogPred.eq (hf : LogFun k f) (hg : LogFun k g) : LogPred k fun e => f e = g e :=
  ((le hf hg).and (le hg hf)).congr fun _ => by omega
theorem LogFun.ite {_ : ∀ e, Decidable (p e)} (hp : LogPred k p) (hf : LogFun k f) (hg : LogFun k g) :
    LogFun k fun e => if p e then f e else g e :=
  ((hp.indicator.mul hf).add (hp.not.indicator.mul hg)).congr fun e => by by_cases h : p e <;> simp [h]
theorem LogPred.exists_finite {ι : Type} [Finite ι] {p : Env → ι → Prop} (hp : ∀ i, LogPred k fun e => p e i) :
    LogPred k fun e => ∃ i, p e i := by
  have some (l : List ι) : LogPred k fun e => ∃ i ∈ l, p e i := by
    induction l with
    | nil => exact (const False).congr (by simp)
    | cons i l ih => exact ((hp i).or ih).congr (by simp)
  have := Fintype.ofFinite ι
  exact (some univ.toList).congr (by simp)
theorem LogFun.count {p : Env → ℕ → Prop} {_ : ∀ e, DecidablePred (p e)} (hn : LogFun k n) (hp : LogPred₁ k p) :
    LogFun k fun e => Nat.count (p e) (n e) :=
  .recurrence (fun e => Nat.count (p e)) (fun e i v => v + if p e i then 1 else 0) .zero (fun j i _ le hi hv => hv.add (LogFun.ite (hp j i le hi) (.const 1) .zero)) hn hn.polyBounded
    (fun _ _ _ => Nat.count_succ _ _) fun _ _ hi => (Nat.count_le _).trans hi
theorem LogPred.exists_lt {p : Env → ℕ → Prop} (hn : LogFun k n) (hp : LogPred₁ k p) :
    LogPred k fun e => ∃ i < n e, p e i := by
  classical
  exact congr (p := fun e => ¬Nat.count (p e) (n e) = 0) (LogPred.not (LogPred.eq (LogFun.count hn hp) .zero)) fun _ => Nat.count_ne_iff_exists.symm
theorem LogFun.of_lt_iff (p : Env → ℕ → Prop) (hp : LogPred₁ k p) (hb : LogFun k b) (le : ∀ e, f e ≤ b e)
    (lt_iff : ∀ e i, i < f e ↔ p e i) : LogFun k f := by
  classical
  refine congr (f := fun e => Nat.count (p e) (b e)) (LogFun.count hb hp) fun e => ?_
  obtain ⟨rest, eq⟩ := Nat.exists_eq_add_of_le (le e)
  rw [eq, Nat.count_add, Nat.count_of_forall fun i => (lt_iff e i).1, Nat.count_of_forall_not (by simp [← lt_iff]), add_zero]
theorem LogFun.div (hf : LogFun k f) (hg : LogFun k g) : LogFun k fun e => f e / g e := by
  refine of_lt_iff (fun e i => 0 < g e ∧ (i + 1) * g e ≤ f e) (fun _ _ le hi => (LogPred.lt .zero (hg.mono le)).and (LogPred.le (hi.succ.mul (hg.mono le)) (hf.mono le))) hf (fun _ => Nat.div_le_self _ _) fun e i => ?_
  obtain zero | pos := Nat.eq_zero_or_pos (g e)
  · simp [zero]
  · rw [← Nat.le_div_iff_mul_le pos]
    omega
theorem LogFun.mod (hf : LogFun k f) (hg : LogFun k g) : LogFun k fun e => f e % g e :=
  (hf.sub (hg.mul (hf.div hg))).congr fun _ => Nat.mod_def _ _
theorem LogFun.sqrt (hf : LogFun k f) : LogFun k fun e => (f e).sqrt :=
  of_lt_iff (fun e i => (i + 1) * (i + 1) ≤ f e) (fun _ _ le hi => LogPred.le (hi.succ.mul hi.succ) (hf.mono le)) hf (fun _ => Nat.sqrt_le_self _) fun _ _ => Nat.le_sqrt
end MonotoneMatching
end

-- MonotoneMatching/LogSpace/Torus.lean
section
namespace MonotoneMatching
variable {k : ℕ} {q : Env → ℕ}
def LogPoint (k : ℕ) (p : ∀ e, Torus (q e)) : Prop :=
  ∃ x y, LogFun k x ∧ LogFun k y ∧ ∀ e, p e = ((x e : ZMod (q e)), (y e : ZMod (q e)))
variable {p p' : ∀ e, Torus (q e)}
theorem LogPoint.eq (hq : LogFun k q) (hp : LogPoint k p) (hp' : LogPoint k p') : LogPred k fun e => p e = p' e := by
  obtain ⟨x, y, hx, hy, eq⟩ := hp
  obtain ⟨x', y', hx', hy', eq'⟩ := hp'
  exact .congr (p := fun e => x e % q e = x' e % q e ∧ y e % q e = y' e % q e) (LogPred.and (LogPred.eq (hx.mod hq) (hx'.mod hq)) (LogPred.eq (hy.mod hq) (hy'.mod hq))) fun e => by
    simp only [eq, eq', Prod.mk.injEq, ZMod.natCast_eq_natCast_iff']
variable [∀ e, NeZero (q e)]
theorem LogPoint.generator (hq : LogFun k q) (hp : LogPoint k p) (g : Generator) :
    LogPoint k fun e => Margulis.family (q e) g (p e) := by
  obtain ⟨x, y, hx, hy, eq⟩ := hp
  have minus (e : Env) : ((q e - 1 : ℕ) : ZMod (q e)) = -1 := by rw [Nat.cast_sub (NeZero.pos (q e))]; simp
  have shears (i : Fin 4) : ∃ c : ℕ,
      (∀ q, Margulis.generators q i = Margulis.shear c) ∨ ∀ q, Margulis.generators q i = Margulis.shear' c := by
    refine ⟨i % 2, ?_⟩
    fin_cases i <;> simp [Margulis.generators]
  rcases g with i | i <;> obtain ⟨c, h | h⟩ := shears i
  · exact ⟨fun e => x e + (2 * y e + c), y, hx.add (((LogFun.const 2).mul hy).add (.const c)), hy, by simp [Margulis.family, h, eq]⟩
  · exact ⟨x, fun e => y e + (2 * x e + c), hx, hy.add (((LogFun.const 2).mul hx).add (.const c)), by simp [Margulis.family, h, eq]⟩
  · refine ⟨fun e => x e + (q e - 1) * (2 * y e + c), y, hx.add ((hq.sub (.const 1)).mul (((LogFun.const 2).mul hy).add (.const c))), hy, ?_⟩
    simp [Margulis.family, Margulis.shear, h, eq, minus, sub_eq_add_neg]
  · refine ⟨x, fun e => y e + (q e - 1) * (2 * x e + c), hx, hy.add ((hq.sub (.const 1)).mul (((LogFun.const 2).mul hx).add (.const c))), ?_⟩
    simp [Margulis.family, Margulis.shear', h, eq, minus, sub_eq_add_neg]
theorem LogPoint.walk (hq : LogFun k q) (hp : LogPoint k p) : ∀ word, LogPoint k fun e => walk (q e) word (p e)
  | [] => hp
  | g :: word => by simpa only [walk_cons, Equiv.Perm.mul_apply] using (hp.walk hq word).generator hq g
end MonotoneMatching
end

-- MonotoneMatching/Graph/InLogSpace.lean
section
namespace MonotoneMatching
def LogAdjacency (Γ : ∀ n, BipartiteGraph (Fin n)) : Prop :=
  ∃ Adj : ℕ → ℕ → ℕ → Prop, (∀ n (u w : Fin n), (u, w) ∈ Γ n ↔ Adj n u w) ∧
    ∀ k n u w, LogFun k n → LogFun k u → LogFun k w → LogPred k fun e => Adj (n e) (u e) (w e)
namespace Blueprint
variable (B : Blueprint)
theorem exists_rule (a b : B.Kind) : ∃ (joined : Prop) (word : List Generator), ∀ q (p p' : Torus q),
    (((p, a.1), a.2), ((p', b.1), b.2)) ∈ split (B.perms q) Set.univ ↔ walk q word p = p' ∧ joined := by
  rcases a with ⟨t, c | l⟩ <;> rcases b with ⟨t', c' | l'⟩
  · exact ⟨c = c' ∧ B.shuffle c t = t', B.word c, fun q p p' => by simpa [split, perms] using and_left_comm⟩
  · exact ⟨t = t' ∧ (c = l'.castSucc ∨ c = l'.succ), [], fun q p p' => by simp [split, and_assoc]⟩
  · exact ⟨t = t' ∧ (c' = l.castSucc ∨ c' = l.succ), [], fun q p p' => by simp [split, and_assoc]⟩
  · exact ⟨False, [], fun q p p' => by simp [split]⟩
theorem logAdjacency_graph : LogAdjacency B.graph := by
  refine ⟨fun n => NumberedAdj (split (B.perms (B.side n)) Set.univ) (B.kinds * B.side n * B.side n) (B.vertex (B.side n)),
    fun _ _ _ => .rfl, fun k n u w hn hu hw => ?_⟩
  have side : LogFun k fun e => B.side (n e) :=
    .congr (f := fun e => (n e / B.kinds).sqrt - 1 + 1) ((((hn.div (.const B.kinds)).sqrt).sub (.const 1)).succ) fun e => by rw [side]; omega
  have point {u} (hu : LogFun k u) : LogPoint k fun e => B.point (B.side (n e)) (u e) :=
    ⟨fun e => u e / B.kinds, fun e => u e / B.kinds / B.side (n e), hu.div (.const B.kinds), (hu.div (.const B.kinds)).div side, fun _ => rfl⟩
  have kind {u} (hu : LogFun k u) (a : B.Kind) : LogPred k fun e => B.kind (u e) = a :=
    .congr (p := fun e => u e % B.kinds = Fintype.equivFin _ a) (LogPred.eq (hu.mod (.const B.kinds)) (.const _)) fun _ =>
      (Equiv.symm_apply_eq _).trans Fin.ext_iff
  have adjacent : LogPred k fun e =>
      (B.vertex (B.side (n e)) (u e), B.vertex (B.side (n e)) (w e)) ∈ split (B.perms (B.side (n e))) Set.univ := by
    choose joined word rule using B.exists_rule
    have byTable := LogPred.exists_finite fun a => (kind hu a).and <| .exists_finite fun b => (kind hw b).and <|
      (((point hu).walk side (word a b)).eq side (point hw)).and (.const (joined a b))
    exact byTable.congr fun e => by simp only [vertex, rule, exists_eq_left']
  unfold NumberedAdj
  have ht := ((LogFun.const B.kinds).mul side).mul side
  exact ((LogPred.lt hu ht).and ((LogPred.lt hw ht).and adjacent)).or ((LogPred.le ht hu).and (LogPred.eq hu hw))
end Blueprint
end MonotoneMatching
end

-- MonotoneMatching/LowerBound.lean
section
namespace MonotoneMatching
theorem NeedsExponentialSize.mono {ι : ℕ → Type} {Task Task' : ∀ n, MonotoneCircuit (ι n) → Prop} (h : NeedsExponentialSize Task)
    (imp : ∀ n C, Task' n C → Task n C) : NeedsExponentialSize Task' :=
  let ⟨c, hc, n₀, bound⟩ := h
  ⟨c, hc, n₀, fun n hn C hC => bound n hn C (imp n C hC)⟩
theorem Blueprint.needsExponentialSize (B : Blueprint) {m₀ : ℕ}
    (hard : ∀ q [NeZero q], m₀ ≤ q ^ 2 → HardToSeparate (unionOfPerms (B.perms q)) (2 ^ (2 * q ^ 2))) :
    NeedsExponentialSize fun n C => C.Separates (B.graph n) := by
  have pos : (0 : ℝ) < 2 * B.kinds := by have := B.kinds_pos; positivity
  refine ⟨(2 * B.kinds : ℝ)⁻¹, inv_pos.2 pos, B.kinds + 4 * B.kinds * m₀, fun n hn C separates => ?_⟩
  have linear := (B.side_spec (n := n) (by omega)).2
  have large : m₀ ≤ B.side n ^ 2 := Nat.le_of_mul_le_mul_left (c := 4 * B.kinds) (by omega) (by have := B.kinds_pos; omega)
  have size := B.hardToSeparate_graph (by omega) (hard _ large) C separates
  calc (2 : ℝ) ^ ((2 * B.kinds : ℝ)⁻¹ * n) ≤ 2 ^ ((2 * B.side n ^ 2 : ℕ) : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ((inv_mul_le_iff₀ pos).2 ?_)
        exact_mod_cast linear.trans_eq (by ring)
    _ ≤ C.size := by rw [Real.rpow_natCast]; exact_mod_cast size.le
theorem exists_hard_graph :
    ∃ Γ : ∀ n, BipartiteGraph (Fin n),
      (∀ n, DegreeAtMost (Γ n) 3) ∧ LogAdjacency Γ ∧ NeedsExponentialSize fun n C => C.Separates (Γ n) := by
  obtain ⟨t, pos, m₀, hard⟩ := blowUp_hard (Fin 8 → Generator)
  have : NeZero t := ⟨pos.ne'⟩
  obtain ⟨B, contains⟩ := exists_blueprint (fun word : Fin 8 → Generator => List.ofFn word) (Fin t)
  refine ⟨B.graph, B.degreeAtMost_graph, B.logAdjacency_graph, B.needsExponentialSize (m₀ := m₀) fun q _ => ?_⟩
  rw [show q ^ 2 = Fintype.card (Torus q) by simp [sq]]
  exact fun large => contains q _ (hard (Torus q) _ (expands_walk q) large)
end MonotoneMatching
end


-- 用有限控制和布尔栈实现有界循环。每个原子指令和循环测试各计一步。
namespace MonotoneMatching.Stack
open Function Turing TM2 OMA.S_monotone_circuit_truly_exponential
abbrev Mem := ℕ → List Bool
inductive Cmd
  | pop (i : ℕ)
  | put (i j : ℕ) (f : Option Bool → Option Bool)
  | seq (c d : Cmd)
  | rep (i : ℕ) (c : Cmd)
open Cmd
def putAt (s : Mem) (j : ℕ) (o : Option Bool) : Mem :=
  match o with
  | none => s
  | some b => update s j (b :: s j)
inductive Runs : Cmd → Mem → Mem → ℕ → Prop
  | pop (s i) : Runs (.pop i) s (update s i (s i).tail) 1
  | put (s i j f) : Runs (.put i j f) s (putAt s j (f (s i).head?)) 1
  | seq {c d s t u a b} : Runs c s t a → Runs d t u b → Runs (.seq c d) s u (a + b)
  | stop {s i c} : s i = [] → Runs (.rep i c) s s 1
  | more {s t u i c a b} : s i ≠ [] → Runs c s t a → Runs (.rep i c) t u b →
      Runs (.rep i c) s u (1 + a + b)
  | le {s t c a b} : Runs c s t a → a ≤ b → Runs c s t b

def places : Cmd → Type
  | .pop _ | .put .. => Unit
  | .seq c d => places c ⊕ places d
  | .rep _ c => Option (places c)
instance (c : Cmd) : Finite (places c) := by induction c <;> unfold places <;> infer_instance
def firstPC : (c : Cmd) → places c
  | .pop _ | .put .. => ()
  | .seq c _ => .inl (firstPC c)
  | .rep .. => none
def high : Cmd → ℕ
  | .pop i => i
  | .put i j _ => max i j
  | .seq c d => max (high c) (high d)
  | .rep i c => max i (high c)
abbrev Addr (n : ℕ) := Fin (n + 1)
def addr (n i : ℕ) : Addr n := ⟨min i n, by omega⟩
def clip (n : ℕ) (s : Mem) : Addr n → List Bool := fun i => s i.val
theorem read_clip {i n} (s : Mem) (h : i ≤ n) : clip n s (addr n i) = s i := by simp [clip, addr, h]
theorem write_clip {i n} (s : Mem) (h : i ≤ n) (l : List Bool) :
    update (clip n s) (addr n i) l = clip n (update s i l) := by
  funext j
  simp [clip, update_apply, Fin.ext_iff, addr, h]
variable {Q : Type} {n : ℕ}
abbrev Code (n : ℕ) (Q : Type) := Stmt (fun _ : Addr n => Bool) Q (Option Bool)
def jump (q : Option Q) : Code n Q :=
  .load (fun _ => none) (match q with | none => .halt | some l => .goto (fun _ => l))
def instr (n : ℕ) : (c : Cmd) → (places c → Q) → Option Q → places c → Code n Q
  | .pop i, _, out, _ => .pop (addr n i) (fun _ _ => none) (jump out)
  | .put i j f, _, out, _ => .peek (addr n i) (fun _ x => f x)
      (.branch Option.isSome (.push (addr n j) (fun x => x.getD false) (jump out)) (jump out))
  | .seq c d, lab, _, .inl l => instr n c (fun i => lab (.inl i)) (lab (.inr (firstPC d))) l
  | .seq _ d, lab, out, .inr l => instr n d (fun i => lab (.inr i)) out l
  | .rep i c, lab, out, none => .peek (addr n i) (fun _ x => x)
      (.branch Option.isSome (jump (some (lab (some (firstPC c))))) (jump out))
  | .rep _ c, lab, _, some l => instr n c (fun i => lab (some i)) (lab none) l
abbrev Conf (n : ℕ) (Q : Type) := Cfg (fun _ : Addr n => Bool) Q (Option Bool)
def cfg (n : ℕ) (l : Option Q) (s : Mem) : Conf n Q := ⟨l, none, clip n s⟩
theorem jump_eq (q : Option Q) (x : Option Bool) (s : Addr n → List Bool) :
    stepAux (jump q) x s = ⟨q, none, s⟩ := by cases q <;> rfl
def Goes (m : Q → Code n Q) (a b : Conf n Q) (t : ℕ) :=
  Nonempty (StateTransition.EvalsToInTime (step m) a (some b) t)
variable {m : Q → Code n Q} {a b d : Conf n Q} {u v : ℕ}
theorem Goes.one {q : Q} {s : Mem} (eq : stepAux (m q) none (clip n s) = b) :
    Goes m (cfg n (some q) s) b 1 :=
  ⟨⟨⟨1, congrArg some eq⟩, le_rfl⟩⟩
theorem Goes.trans (h : Goes m a b u) (h' : Goes m b d v) : Goes m a d (u + v) := by
  rw [add_comm]
  exact ⟨StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h.some h'.some⟩
theorem Goes.le (h : Goes m a b u) (hu : u ≤ v) : Goes m a b v :=
  ⟨⟨h.some.toEvalsTo, h.some.steps_le_m.trans hu⟩⟩

theorem Runs.exec {c s t k} (h : Runs c s t k) (bound : high c ≤ n) (lab : places c → Q) (out : Option Q)
    (part : ∀ l, m (lab l) = instr n c lab out l) :
    Goes m (cfg n (some (lab (firstPC c))) s) (cfg n out t) k := by
  induction h generalizing out with
  | pop s i =>
    change i ≤ n at bound
    apply Goes.one
    rw [part, instr, stepAux, jump_eq, read_clip s bound, write_clip s bound]
    rfl
  | put s i j f =>
    have hi : i ≤ n := (le_max_left i j).trans bound
    have hj : j ≤ n := (le_max_right i j).trans bound
    apply Goes.one
    rw [part, instr, stepAux, stepAux, read_clip s hi]
    cases f (s i).head? <;> simp [putAt, cfg, jump_eq, read_clip s hj, write_clip s hj]
  | seq _ _ hc hd =>
    rw [high, max_le_iff] at bound
    exact (hc bound.1 (fun l => lab (.inl l)) _ (fun l => part (.inl l))).trans
      (hd bound.2 (fun l => lab (.inr l)) out (fun l => part (.inr l)))
  | @stop s i c empty =>
    apply Goes.one
    rw [high, max_le_iff] at bound
    rw [part, firstPC, instr, stepAux, stepAux, read_clip s bound.1, empty]
    exact jump_eq out none _
  | @more s t z i c a b ne _ _ body rest =>
    rw [high, max_le_iff] at bound
    have start : Goes m (cfg n (some (lab none)) s) (cfg n (some (lab (some (firstPC c)))) s) 1 := by
      apply Goes.one
      erw [part (firstPC (.rep i c)), firstPC, instr, stepAux, stepAux, read_clip s bound.1]
      cases hs : s i with
      | nil => contradiction
      | cons x xs => simp [jump_eq, cfg]
    exact (start.trans (body bound.2 (fun l => lab (some l)) _ (fun l => part (some l)))).trans
      (rest (max_le bound.1 bound.2) lab out part)
  | le _ ht ih => exact (ih bound lab out part).le ht

def machine (c : Cmd) : FinTM2 where
  K := Addr (high c)
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := places c
  ΛFin := Fintype.ofFinite _
  main := firstPC c
  σ := Option Bool
  initialState := none
  m := instr (high c) c id none
def ioMem (x : List Bool) : Mem := update (fun _ => []) 0 x
theorem init_eq (c : Cmd) (x : List Bool) : initList (machine c) x = cfg (high c) (some (firstPC c)) (ioMem x) := by
  unfold initList cfg
  congr 1
  funext (j : Addr (high c))
  by_cases he : j = 0
  · subst j; simp [machine, clip, ioMem]; rfl
  · have h' : j.val ≠ 0 := fun eq => he (Fin.ext eq)
    simp [he, clip, ioMem, h', machine]
theorem halt_eq (c : Cmd) (x : List Bool) : haltList (machine c) x = cfg (high c) (none : Option (places c)) (ioMem x) := by
  have h := congrArg (fun z : (machine c).Cfg => z.stk) (init_eq c x)
  exact congrArg (fun s => (⟨none, none, s⟩ : Conf (high c) (places c))) h
theorem polyTime {c : Cmd} {p : Polynomial ℕ} {f : List Bool → Bool}
    (h : ∀ x, Runs c (ioMem x) (ioMem [f x]) (p.eval x.length)) : PolyTimeBool f := by
  refine ⟨{ tm := machine c, inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _, time := p,
            outputsFun := fun x => ?_ }, fun _ => (inferInstance : Finite Bool)⟩
  have run := (h x).exec (m := instr (high c) c id none) le_rfl id none (fun _ => rfl)
  change StateTransition.EvalsToInTime _ (initList (machine c) (List.map id x))
    (some (haltList (machine c) (List.map id [f x]))) _
  erw [List.map_id, init_eq c x, halt_eq c [f x]]
  exact run.some
end MonotoneMatching.Stack


namespace MonotoneMatching.Stack
open Function Cmd
def unary (i : ℕ) := List.replicate i true
@[simp] theorem unary_len (i) : (unary i).length = i := List.length_replicate
@[simp] theorem unary_zero : unary 0 = [] := rfl
@[simp] theorem unary_succ (i) : unary (i+1) = true :: unary i := List.replicate_succ
@[simp] theorem unary_rev (i) : (unary i).reverse = unary i := List.reverse_replicate
def inc (i : ℕ) : Cmd := .put i i (fun _ => some true)
def move (i j : ℕ) : Cmd := .seq (.put i j id) (.pop i)
def transfer (i j : ℕ) := rep i (move i j)
def clearS (i : ℕ) := rep i (.pop i)
def copyLen (i j t : ℕ) := seq (rep i (seq (move i t) (inc j))) (transfer t i)
def lookup (i j t : ℕ) :=
  seq (rep j (seq (.pop j) (move i t)))
    (seq (.put i j (fun o => if o = some true then some true else none)) (transfer t i))
variable {i j t : ℕ} {s : Mem} {x : List Bool} {b : Bool}
theorem runInc (s : Mem) (i : ℕ) : Runs (inc i) s (update s i (true :: s i)) 1 :=
  Runs.put s i i (fun _ => some true)
theorem runMove (ne : i ≠ j) (h : s i = b :: x) :
    Runs (move i j) s (update (update s j (b :: s j)) i x) 2 := by
  have r := (Runs.put s i j id).seq (Runs.pop _ i)
  simpa [move, putAt, h, ne] using r
theorem runEmpty (h : s i = []) (j : ℕ) : Runs (move i j) s s 2 := by
  have r := (Runs.put s i j id).seq (Runs.pop _ i)
  have : update s i [] = s := h ▸ update_eq_self i s
  simpa [move, h, putAt, this] using r
theorem runClear (s : Mem) (i : ℕ) :
    Runs (clearS i) s (update s i []) (2 * (s i).length + 1) := by
  generalize h : s i = l
  induction l generalizing s with
  | nil =>
    have he : update s i [] = s := h ▸ update_eq_self i s
    rw [he]; exact .stop h
  | cons a l ih =>
    have r := Runs.more (c := .pop i) (s := s) (i := i) (by simp [h])
      (.pop s i) (ih (s := update s i (s i).tail) (by simp [h]))
    simpa [clearS, two_mul, add_assoc, add_left_comm, add_comm] using r

theorem runTransfer (s : Mem) (ne : i ≠ j) :
    Runs (transfer i j) s (update (update s i []) j ((s i).reverse ++ s j)) (3 * (s i).length + 1) := by
  generalize h : s i = l
  induction l generalizing s with
  | nil =>
    have he : update s i [] = s := h ▸ update_eq_self i s
    simp only [he, List.reverse_nil, List.nil_append, update_eq_self]
    exact .stop h
  | cons a l ih =>
    have r := Runs.more (i := i) (by simp [h]) (runMove ne h) (ih _ (by simp))
    rw [update_idem, update_comm ne.symm] at r
    refine Runs.le ?_ (show 1 + 2 + (3 * l.length + 1) ≤ 3 * (a :: l).length + 1 by simp; omega)
    simpa [transfer, ne.symm] using r

theorem runCopyAux (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) (s : Mem) :
    Runs (rep i (seq (move i t) (inc j))) s
      (update (update (update s i []) t ((s i).reverse ++ s t)) j (unary (s i).length ++ s j))
      (4 * (s i).length + 1) := by
  generalize h : s i = l
  induction l generalizing s with
  | nil =>
    have he : update s i [] = s := h ▸ update_eq_self i s
    simp only [he, List.reverse_nil, List.nil_append, List.length_nil, unary_zero, update_eq_self]
    exact .stop h
  | cons a l ih =>
    have r := Runs.more (i := i) (by simp [h]) ((runMove hit h).seq (runInc _ j))
      (ih _ (by simp [hij]))
    rw [update_comm hij.symm, update_idem, update_comm hit.symm, update_comm hjt] at r
    refine Runs.le ?_ (show 1 + (2 + 1) + (4 * l.length + 1) ≤ 4 * (a :: l).length + 1 by simp; omega)
    have hu : unary (l.length + 1) = unary l.length ++ [true] := List.replicate_succ'
    simpa only [List.length_cons, List.reverse_cons, hu, List.append_assoc, List.singleton_append,
      update_of_ne hit.symm, update_of_ne hjt, update_of_ne hjt.symm, update_of_ne hij.symm, update_self, update_idem] using r

theorem runCopy (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) (hj : s j = []) (ht : s t = []) :
    Runs (copyLen i j t) s (update s j (unary (s i).length)) (7 * (s i).length + 2) := by
  have r := (runCopyAux hij hit hjt s).seq (runTransfer _ hit.symm)
  simp only [update_of_ne hjt.symm, update_of_ne hij, update_of_ne hit, update_self,
    hj, ht, List.append_nil, List.reverse_reverse, List.length_reverse] at r
  rw [update_comm hjt, update_idem, update_comm hij.symm, update_comm hit.symm,
    update_idem, update_eq_self, ← ht, update_eq_self] at r
  exact r.le (by omega)

theorem runTake (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) (m : ℕ) (h : s j = unary m) :
    Runs (rep j (seq (.pop j) (move i t))) s
      (update (update (update s j []) i ((s i).drop m)) t (((s i).take m).reverse ++ s t))
      (4 * m + 1) := by
  induction m generalizing s with
  | zero =>
    rw [unary_zero] at h
    rw [← h, update_eq_self, List.drop_zero, update_eq_self, List.take_zero, List.reverse_nil,
      List.nil_append, update_eq_self]
    exact .stop h
  | succ m ih =>
    rw [unary_succ] at h
    have r : Runs (.pop j) s (update s j (unary m)) 1 := by simpa [h] using Runs.pop s j
    cases hi : s i with
    | nil =>
      have x := r.seq (runEmpty (i := i) (by simp [hij, hi]) t)
      have y := Runs.more (i := j) (by simp [h]) x (ih (by simp))
      simp only [update_idem, update_of_ne hij, update_of_ne hjt.symm, hi, List.drop_nil,
        List.take_nil, List.reverse_nil, List.nil_append] at y ⊢
      exact y.le (by omega)
    | cons b l =>
      have x := r.seq (runMove hit (b := b) (x := l) (by simp [hij, hi]))
      have y := Runs.more (i := j) (by simp [h]) x (ih (by simp [hij.symm, hjt]))
      simp only [update_of_ne hjt.symm, update_of_ne hit.symm, update_self,
        List.drop_succ_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at y ⊢
      rw [update_comm hij, update_comm hjt.symm, update_idem, update_idem, update_comm hit.symm, update_idem] at y
      exact y.le (by omega)

theorem runLookup (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) (m : ℕ) (h : s j = unary m) (ht : s t = []) :
    Runs (lookup i j t) s (update s j (unary (if (s i)[m]? = some true then 1 else 0))) (7 * m + 3) := by
  let z := update (update (update s j []) i ((s i).drop m)) t (((s i).take m).reverse ++ s t)
  have start : Runs _ s z _ := runTake hij hit hjt m h
  let f := fun o : Option Bool => if o = some true then some true else none
  have mid : Runs (.put i j f) z (update z j (unary (if (s i)[m]? = some true then 1 else 0))) 1 := by
    have z0 : z j = [] := by simp [z, hjt, hij.symm]
    have zi : (z i).head? = (s i)[m]? := by simp [z, hit]
    have e := Runs.put z i j f
    rw [zi] at e
    split <;> rename_i hb
    · simpa [f, hb, putAt, z0] using e
    · rw [unary_zero, ← z0, update_eq_self]; simpa [f, hb, putAt] using e
  have r := start.seq (mid.seq (runTransfer _ hit.symm))
  simp only [z, update_of_ne hij, update_of_ne hit, update_of_ne hjt.symm, update_self, ht,
    List.append_nil, List.reverse_reverse, List.take_append_drop, List.length_reverse, List.length_take] at r
  rw [update_comm hjt, update_idem, update_comm hij.symm, update_comm hit.symm, update_idem,
    update_comm hij.symm, update_eq_self, update_comm hjt, ← ht, update_eq_self, update_idem] at r
  exact r.le (by omega)
end MonotoneMatching.Stack


namespace MonotoneMatching.Stack
open Function Cmd Polynomial OMA.S_monotone_circuit_truly_exponential

-- 栈 0 保存输入。ρ 指向环境中的变量，编号 r 及以上的栈可用作临时空间。
structure Fit (k : ℕ) (ρ : ℕ → ℕ) (r : ℕ) (e : Env) (s : Mem) : Prop where
  pos : 0 < r
  inp : s 0 = e.input
  var : ∀ i < k, ρ i < r ∧ s (ρ i) = unary (e.var i)
  free : ∀ j ≥ r, s j = []
def Implements (k : ℕ) (f : Env → ℕ) : Prop :=
  ∀ (ρ : ℕ → ℕ) (r : ℕ), ∃ (c : Cmd) (p : Polynomial ℕ), ∀ e s B, Fit k ρ r e s → e.Below k B →
    Runs c s (update s r (unary (f e))) (p.eval B)
variable {k r B : ℕ} {ρ : ℕ → ℕ} {e : Env} {s : Mem}
theorem Fit.push (h : Fit k ρ r e s) (l : List Bool) : Fit k ρ (r+1) e (update s r l) :=
  ⟨by omega, by rw [update_of_ne h.pos.ne, h.inp], fun i hi => by
    obtain ⟨lt, eq⟩ := h.var i hi
    exact ⟨by omega, by rw [update_of_ne lt.ne, eq]⟩,
    fun j hj => by rw [update_of_ne (by omega : j ≠ r), h.free j (by omega)]⟩
def extendEnv (ρ : ℕ → ℕ) (k r i : ℕ) := if i = k then r+2 else if i = k+1 then r+1 else ρ i
def frame (s : Mem) (r m v i : ℕ) := update (update (update s r (unary m)) (r+1) (unary v)) (r+2) (unary i)
theorem Fit.frame (h : Fit k ρ r e s) (m v i : ℕ) :
    Fit (k+2) (extendEnv ρ k r) (r+3) (e.bind k i v) (Stack.frame s r m v i) := by
  have hs := ((h.push (unary m)).push (unary v)).push (unary i)
  refine ⟨by omega, hs.inp, fun j hj => ?_, hs.free⟩
  rcases (by omega : j < k ∨ j = k ∨ j = k+1) with lt | rfl | rfl
  · simpa only [if_false, extendEnv, Env.bind, lt.ne, show j ≠ k+1 by omega, Stack.frame] using hs.var j lt
  · simp [extendEnv, Env.bind, Stack.frame]
  · simp [extendEnv, Env.bind, Stack.frame]
theorem belowBind {L i v : ℕ} (h : e.Below k B) (hL : B ≤ L) (hi : i ≤ L) (hv : v ≤ L) :
    (e.bind k i v).Below (k+2) L := by
  refine ⟨h.two_le.trans hL, h.input.trans hL, fun j hj => ?_⟩
  simp only [Env.bind]
  split_ifs
  exacts [hi, hv, (h.var j (by omega)).trans hL]

def roundCmd (r : ℕ) (c : Cmd) :=
  seq c (seq (clearS (r+1)) (seq (transfer (r+3) (r+1)) (seq (inc (r+2)) (.pop r))))
theorem runRound {c : Cmd} {m v i w T : ℕ}
    (step : Runs c (frame s r (m+1) v i) (update (frame s r (m+1) v i) (r+3) (unary w)) T)
    (free : s (r+3) = []) :
    Runs (roundCmd r c) (frame s r (m+1) v i) (frame s r m w (i+1)) (T + 2*v + 3*w + 4) := by
  have h := step.seq ((runClear _ (r+1)).seq ((runTransfer _ (show r+3 ≠ r+1 by omega)).seq
    ((runInc _ (r+2)).seq (Runs.pop _ r))))
  simp only [frame, update_of_ne (by omega : r+1 ≠ r+3), update_of_ne (by omega : r+1 ≠ r+2),
    update_of_ne (by omega : r+3 ≠ r+1), update_of_ne (by omega : r+2 ≠ r+1),
    update_of_ne (by omega : r+2 ≠ r+3), update_of_ne (by omega : r ≠ r+1),
    update_of_ne (by omega : r ≠ r+2), update_of_ne (by omega : r ≠ r+3), update_self,
    unary_len, unary_rev, List.append_nil, unary_succ, List.tail_cons] at h
  refine Runs.le ?_ (show T + (2*v+1 + (3*w+1 + (1+1))) ≤ _ by omega)
  refine Eq.mp (congrArg (fun z => Runs _ _ z _) ?_) h
  funext j
  by_cases h0 : j = r
  · subst j; simp [frame]
  by_cases h1 : j = r+1
  · subst j; simp [frame]
  by_cases h2 : j = r+2
  · subst j; simp [frame]
  by_cases h3 : j = r+3
  · subst j; simp [frame, free]
  simp [frame, h0,h1,h2,h3]
def finishLoop (r : ℕ) := seq (clearS (r+2)) (transfer (r+1) r)
theorem runFinish (h : Fit k ρ r e s) (v i : ℕ) :
    Runs (finishLoop r) (frame s r 0 v i) (update s r (unary v)) (2*i+3*v+2) := by
  have a := (runClear (frame s r 0 v i) (r+2)).seq (runTransfer _ (show r+1 ≠ r by omega))
  simp [frame] at a
  refine Runs.le ?_ (show 2*i+1 + (3*v+1) ≤ _ by omega)
  refine Eq.mp (congrArg (fun z => Runs _ _ z _) ?_) a
  funext j
  by_cases h0 : j = r
  · subst j; simp
  by_cases h1 : j = r+1
  · subst j; simp [h.free _ (by omega : r ≤ r+1)]
  by_cases h2 : j = r+2
  · subst j; simp [h.free _ (by omega : r ≤ r+2)]
  simp [h0,h1,h2]

theorem runRounds {c : Cmd} {n T : ℕ} {v : ℕ → ℕ}
    (one : ∀ i m, i + m + 1 = n →
      Runs c (frame s r (m+1) (v i) i) (frame s r m (v (i+1)) (i+1)) T)
    (i m : ℕ) (h : i+m = n) :
    Runs (rep r c) (frame s r m (v i) i) (frame s r 0 (v n) n) (m * (T+1) + 1) := by
  induction m generalizing i with
  | zero =>
    rw [Nat.add_zero] at h
    subst i
    simp only [zero_mul, zero_add]
    exact .stop (by simp [frame])
  | succ m ih =>
    refine (Runs.more (i := r) (by simp [frame]) (one i m (by omega)) (ih (i+1) (by omega))).le ?_
    rw [Nat.succ_mul]; omega

theorem implements_loop {start step n b : Env → ℕ}
    (a : Implements k start) (d : Implements (k+2) step) (l : Implements k n)
    (bound : Env.PolyBounded k b) (lengthB : Env.PolyBounded k n)
    (small : ∀ e, ∀ i ≤ n e, loop (start e) (fun i v => step (e.bind k i v)) i ≤ b e) :
    Implements k (fun e => loop (start e) (fun i v => step (e.bind k i v)) (n e)) := by
  intro ρ r
  obtain ⟨cN, pN, hN⟩ := l ρ r
  obtain ⟨cA, pA, hA⟩ := a ρ (r+1)
  obtain ⟨cD, pD, hD⟩ := d (extendEnv ρ k r) (r+3)
  obtain ⟨q, hq⟩ := bound
  obtain ⟨j, hj⟩ := lengthB
  let R : Polynomial ℕ := X + X^q + X^j
  let P := pD.comp R + C 5 * R + C 4
  refine ⟨seq cN (seq cA (seq (rep r (roundCmd r cD)) (finishLoop r))),
    pN + (pA + (X^j * (P+1) + 1 + (C 5 * R + C 2))), fun e s B fit below => ?_⟩
  let v := loop (start e) (fun i z => step (e.bind k i z))
  have nv := hj e B below
  have bv := hq e B below
  have big : B ≤ R.eval B ∧ n e ≤ R.eval B ∧ b e ≤ R.eval B := by
    simp only [R, eval_add, eval_pow, eval_X]; omega
  have hval (i) (hi : i ≤ n e) : v i ≤ R.eval B := (small e i hi).trans big.2.2
  have hr : Runs (rep r (roundCmd r cD)) (frame s r (n e) (v 0) 0) (frame s r 0 (v (n e)) (n e))
      (n e * (P.eval B + 1) + 1) := by
    refine runRounds (v := v) (fun i m hm => ?_) 0 _ (zero_add _)
    have hv := hval i (by omega)
    have hw := hval (i+1) (by omega)
    have exec := hD _ _ _ (fit.frame (m+1) (v i) i)
      (belowBind below big.1 (by omega) hv)
    refine (runRound (w := v (i+1)) exec (fit.free _ (by omega))).le ?_
    simp only [P, eval_add, eval_mul, eval_C, eval_comp]
    omega
  have ha := hA _ _ _ (fit.push (unary (n e))) below
  have hi : frame s r (n e) (v 0) 0 = update (update s r (unary (n e))) (r+1) (unary (start e)) := by
    unfold frame
    have z : (update (update s r (unary (n e))) (r+1) (unary (v 0))) (r+2) = [] := by simp [fit.free _ (by omega : r ≤ r+2)]
    rw [unary_zero, ← z, update_eq_self]
    rfl
  rw [hi] at hr
  refine ((hN _ _ _ fit below).seq (ha.seq (hr.seq (runFinish fit _ _)))).le ?_
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one]
  have := Nat.mul_le_mul_right (P.eval B + 1) nv
  have := hval (n e) le_rfl
  omega

theorem implements {f : Env → ℕ} (h : LogFun k f) : Implements k f := by
  induction h with
  | zero =>
    refine fun ρ r => ⟨.pop r, 1, fun e s B fit _ => ?_⟩
    rw [eval_one]
    simpa [fit.free r le_rfl] using Runs.pop s r
  | var k =>
    refine fun ρ r => ⟨copyLen (ρ k) r (r+1), C 7 * X + C 2, fun e s B fit bound => ?_⟩
    obtain ⟨lt, eq⟩ := fit.var k k.lt_succ_self
    have a := runCopy lt.ne (t := r+1) (by omega) (by omega) (fit.free _ le_rfl) (fit.free _ (by omega))
    rw [eq, unary_len] at a
    apply a.le
    simp only [eval_add, eval_mul, eval_X, eval_C]
    have := bound.var k k.lt_succ_self
    omega
  | length =>
    refine fun ρ r => ⟨copyLen 0 r (r+1), C 7 * X + C 2, fun e s B fit bound => ?_⟩
    have a := runCopy fit.pos.ne (t := r+1) (by omega) (by omega) (fit.free _ le_rfl) (fit.free _ (by omega))
    rw [fit.inp] at a
    apply a.le
    simp only [eval_add, eval_mul, eval_X, eval_C]
    have := bound.input
    omega
  | mono _ le ih =>
    intro ρ r
    obtain ⟨c,p,hc⟩ := ih ρ r
    exact ⟨c,p,fun e s B fit below => hc e s B
      ⟨fit.pos, fit.inp, fun i hi => fit.var i (hi.trans_le le), fit.free⟩
      ⟨below.two_le, below.input, fun i hi => below.var i (hi.trans_le le)⟩⟩
  | succ _ ih =>
    intro ρ r
    obtain ⟨c,p,hc⟩ := ih ρ r
    refine ⟨seq c (inc r), p+1, fun e s B fit below => ?_⟩
    simpa using (hc e s B fit below).seq (runInc _ r)
  | @bit k f hf ih =>
    intro ρ r
    obtain ⟨c,p,hc⟩ := ih ρ r
    obtain ⟨j,hj⟩ := hf.polyBounded
    refine ⟨seq c (lookup 0 r (r+1)), p + (C 7 * X^j + C 3), fun e s B fit below => ?_⟩
    have a := (hc e s B fit below).seq (runLookup fit.pos.ne (t := r+1) (by omega) (by omega) (f e)
      (by simp) (by simp [fit.free _ (by omega : r ≤ r+1)]))
    rw [update_of_ne fit.pos.ne, fit.inp, update_idem] at a
    apply a.le
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    have := hj e B below
    omega
  | bounded_loop _ _ hn hb small a d l => exact implements_loop a d l hb hn.polyBounded small

theorem Runs.finish {c : Cmd} {t u : Mem} {n : ℕ} (h : Runs c s t n) (e : t = u) : Runs c s u n := e ▸ h
def closeCmd : Cmd :=
  seq (clearS 0) (seq (.put 1 0 (fun o => some o.isSome)) (.pop 1))
theorem closeRun (x : List Bool) (b : Bool) :
    Runs closeCmd (update (ioMem x) 1 (unary (if b then 1 else 0))) (ioMem [b]) (2 * x.length + 3) := by
  have h := (runClear (update (ioMem x) 1 (unary (if b then 1 else 0))) 0).seq
    ((Runs.put _ 1 0 (fun o => some o.isSome)).seq (Runs.pop _ 1))
  cases b <;> simp [ioMem, putAt, add_assoc] at h ⊢ <;>
    refine h.finish ?_ <;> funext j <;> by_cases a : j = 0 <;> by_cases b : j = 1 <;> simp_all
open Classical in
theorem fromPredicate {P : List Bool → Prop} (h : LogPred 0 (fun e => P e.input)) :
    PolyTimeBool (fun x => decide (P x)) := by
  obtain ⟨c,p,hc⟩ := implements h.indicator (fun _ => 0) 1
  apply polyTime (c := seq c closeCmd) (p := p.comp (X + C 2) + (C 2 * X + C 3))
  intro x
  have fit : Fit 0 (fun _ => 0) 1 ⟨x, fun _ => 0⟩ (ioMem x) :=
    ⟨by decide, by simp [ioMem], by simp, fun j hj => by simp [ioMem, show j ≠ 0 by omega]⟩
  have e := hc _ _ (x.length+2) fit ⟨by omega, by simp, by simp⟩
  simp only [eval_add, eval_mul, eval_X, eval_C, eval_comp]
  exact e.seq (by simpa only [decide_eq_true_eq] using closeRun x (decide (P x)))
end MonotoneMatching.Stack

namespace MonotoneMatching
open Function OMA.S_monotone_circuit_truly_exponential
theorem ncard_fin_eq_count (n : ℕ) (p : ℕ → Prop) [DecidablePred p] : {u : Fin n | p u}.ncard = Nat.count p n := by
  rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Fin.val_injective]
  congr 1
  ext i
  simp [Fin.exists_iff, and_comm]
open Classical in
def edgeNumber (Adj : ℕ → ℕ → Prop) (u w : ℕ) : ℕ := 3 * u + Nat.count (Adj u) w

def subgraphOf (Adj : ℕ → ℕ → Prop) (n : ℕ) {N : ℕ} (X : Set (Fin N)) : BipartiteGraph (Fin n) :=
  {p | Adj p.1 p.2 ∧ ∃ i ∈ X, i.val = edgeNumber Adj p.1 p.2}

theorem exists_variables {Adj : ℕ → ℕ → Prop} {n N : ℕ} {Γ : BipartiteGraph (Fin n)} (same : ∀ u w : Fin n, (u, w) ∈ Γ ↔ Adj u w)
    (degree : DegreeAtMost Γ 3) (enough : 3 * n ≤ N) :
    ∃ var : Γ → Fin N, Injective var ∧ ∀ X p, p ∈ subgraphOf Adj n X ↔ ∃ h : p ∈ Γ, var ⟨p, h⟩ ∈ X := by
  classical
  have own_three {u w : Fin n} (edge : (u, w) ∈ Γ) : edgeNumber Adj u w / 3 = u := by
    have three := (degreeAtMost_iff.1 degree).1 u
    have before := Nat.count_strict_mono ((same u w).1 edge) w.isLt
    simp only [same, ncard_fin_eq_count] at three
    unfold edgeNumber
    omega
  have fits {u w : Fin n} (edge : (u, w) ∈ Γ) : edgeNumber Adj u w < N := by have := own_three edge; omega
  refine ⟨fun p => ⟨_, fits p.2⟩, ?_, fun X p => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨u, w⟩, edge⟩ ⟨⟨u', w'⟩, edge'⟩ eq
    replace eq : edgeNumber Adj u w = edgeNumber Adj u' w' := Fin.mk.inj eq
    obtain rfl : u = u' := Fin.ext (by rw [← own_three edge, ← own_three edge', eq])
    obtain rfl : w = w' := Fin.ext (Nat.count_injective ((same u w).1 edge) ((same u w').1 edge') (Nat.add_left_cancel eq))
    rfl
  · rintro ⟨adj, ⟨i, _⟩, present, rfl : i = _⟩
    exact ⟨(same _ _).2 adj, present⟩
  · exact fun ⟨edge, present⟩ => ⟨(same _ _).1 edge, _, present, rfl⟩

-- 从第一处为 false 的偶数位置读出输入长度。
open Classical in
def dataLen (z : List Bool) : ℕ :=
  Nat.count (fun i => ¬ ∃ j < i+1, ¬ z[2*j]? = some true) z.length
theorem logData {k} : LogFun k (fun e => dataLen e.input) := by
  classical
  unfold dataLen
  apply LogFun.count .length
  intro l i _ hi
  apply LogPred.not
  apply LogPred.exists_lt hi.succ
  intro m j _ hj
  exact (LogPred.bit ((LogFun.const 2).mul hj)).not

theorem pair_marker (x w : List Bool) (i : ℕ) (hi : i ≤ x.length) :
    (encodePair x w)[2*i]? = some true ↔ i < x.length := by
  induction x generalizing i with
  | nil => have : i = 0 := by simpa using hi
           subst i; simp [encodePair]
  | cons b x ih =>
    cases i with
    | zero => simp [encodePair]
    | succ i =>
      rw [Nat.mul_succ]
      simpa [encodePair] using ih i (by simpa using hi)
theorem pair_data (x w : List Bool) (i : ℕ) (hi : i < x.length) :
    (encodePair x w)[2*i+1]? = x[i]? := by
  induction x generalizing i with
  | nil => contradiction
  | cons b x ih =>
    cases i with
    | zero => simp [encodePair]
    | succ i =>
      rw [Nat.mul_succ]
      simpa [encodePair] using ih i (by simpa using hi)
theorem pair_witness (x w : List Bool) (i : ℕ) :
    (encodePair x w)[2*x.length+2+i]? = w[i]? := by
  induction x with
  | nil => simp [encodePair, Nat.add_comm 2 i]
  | cons b x ih =>
    rw [List.length_cons, show 2*(x.length+1)+2+i = (2*x.length+2+i)+2 by omega]
    simpa [encodePair] using ih
theorem pair_length (x w : List Bool) : dataLen (encodePair x w) = x.length := by
  classical
  have le : x.length ≤ (encodePair x w).length := by
    induction x with
    | nil => exact Nat.zero_le _
    | cons b x ih => simp [encodePair] at *; omega
  have spec (i : ℕ) : (¬ ∃ j < i+1, ¬ (encodePair x w)[2*j]? = some true) ↔ i < x.length := by
    constructor
    · intro h
      by_contra! hn
      exact h ⟨x.length, by omega, mt (pair_marker x w _ le_rfl).mp (lt_irrefl _)⟩
    · rintro h ⟨j,hj,bad⟩
      exact bad ((pair_marker x w j (by omega)).mpr (by omega))
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le le
  unfold dataLen
  rw [hm, Nat.count_add, Nat.count_of_forall (fun i => (spec i).mpr),
    Nat.count_of_forall_not (fun i _ => mt (spec _).mp (by omega)), add_zero]

abbrev Adjacency := ℕ → ℕ → ℕ → Prop
def Efficient (A : Adjacency) :=
  ∀ k n u w, LogFun k n → LogFun k u → LogFun k w → LogPred k fun e => A (n e) (u e) (w e)
def edgeOK (A : Adjacency) (z : List Bool) (N n u w : ℕ) : Prop :=
  A n u w ∧ edgeNumber (A n) u w < N ∧ z[2 * edgeNumber (A n) u w + 1]? = some true
def mark (z : List Bool) (N n u w : ℕ) : Prop :=
  z[2*N+2+(u*n+w)]? = some true
def verify (A : Adjacency) (z : List Bool) : Prop :=
  let N := dataLen z
  let n := N / 3
  ¬ ∃ u < n, ¬ ∃ w < n, edgeOK A z N n u w ∧ mark z N n u w ∧
    ¬ ∃ a < n, ¬ a = u ∧ mark z N n a w

variable {A : Adjacency}
theorem logEdge (ha : Efficient A) {k N n u w}
    (hN : LogFun k N) (hn : LogFun k n) (hu : LogFun k u) (hw : LogFun k w) :
    LogPred k (fun e => edgeOK A e.input (N e) (n e) (u e) (w e)) := by
  classical
  have he : LogFun k fun e => edgeNumber (A (n e)) (u e) (w e) := by
    unfold edgeNumber
    apply LogFun.add ((LogFun.const 3).mul hu)
    apply LogFun.count hw
    exact fun j i le hi => ha j _ _ _ (hn.mono le) (hu.mono le) hi
  exact (ha _ _ _ _ hn hu hw).and ((LogPred.lt he hN).and (.bit (((LogFun.const 2).mul he).succ)))
theorem logMark {k N n u w} (hN : LogFun k N) (hn : LogFun k n) (hu : LogFun k u) (hw : LogFun k w) :
    LogPred k (fun e => mark e.input (N e) (n e) (u e) (w e)) :=
  .bit ((((LogFun.const 2).mul hN).add (.const 2)).add ((hu.mul hn).add hw))
theorem logVerify (ha : Efficient A) : LogPred 0 (fun e => verify A e.input) := by
  have hn (k) : LogFun k (fun e => dataLen e.input / 3) := logData.div (.const 3)
  apply LogPred.not
  apply LogPred.exists_lt (hn 0)
  intro j u _ hu
  apply LogPred.not
  apply LogPred.exists_lt (hn j)
  intro k w hj hw
  apply LogPred.and (logEdge ha logData (hn k) (hu.mono hj) hw)
  apply LogPred.and (logMark logData (hn k) (hu.mono hj) hw)
  apply LogPred.not
  apply LogPred.exists_lt (hn k)
  intro l a hk ha'
  exact (LogPred.eq ha' (hu.mono (hj.trans hk))).not.and (logMark logData (hn l) ha' (hw.mono hk))

def chosen {N : ℕ} (x : Fin N → Bool) := {i | x i = true}
def matched (A : Adjacency) (N : ℕ) (X : Set (Fin N)) :=
  HasPerfectMatching (subgraphOf (A (N/3)) (N/3) X)
open Classical in
def family (A : Adjacency) (N : ℕ) (x : Fin N → Bool) : Bool := decide (matched A N (chosen x))
theorem edge_pair {N n} (x : Fin N → Bool) (w : List Bool) (u v : Fin n) :
    edgeOK A (encodePair (List.ofFn x) w) N n u v ↔ (u,v) ∈ subgraphOf (A n) n (chosen x) := by
  unfold edgeOK subgraphOf chosen
  simp only [Set.mem_ofPred_eq]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨hi,b⟩
    rw [pair_data _ _ _ (by simpa using hi), List.getElem?_eq_getElem (by simpa using hi), List.getElem_ofFn] at b
    exact ⟨⟨_,hi⟩, Option.some.inj b, rfl⟩
  · rintro ⟨i,hx,he⟩
    rw [← he]
    have hi : i.val < (List.ofFn x).length := by simp
    refine ⟨i.isLt, ?_⟩
    rw [pair_data _ _ _ hi, List.getElem?_eq_getElem hi, List.getElem_ofFn]
    exact congrArg some hx
def picked (w : List Bool) (n a b : ℕ) := w[a*n+b]? = some true
theorem verify_pair {N} (x : Fin N → Bool) (w : List Bool) :
    verify A (encodePair (List.ofFn x) w) ↔
    ∀ u : Fin (N/3), ∃ v : Fin (N/3), (u,v) ∈ subgraphOf (A (N/3)) (N/3) (chosen x) ∧ picked w (N/3) u v ∧
      ∀ a : Fin (N/3), picked w (N/3) a v → a = u := by
  have mk (u v : ℕ) : mark (encodePair (List.ofFn x) w) N (N/3) u v ↔ picked w (N/3) u v := by
    unfold mark picked
    rw [show 2*N+2 = 2*(List.ofFn x).length+2 by simp, pair_witness]
  simp only [verify, pair_length, List.length_ofFn, mk]
  constructor
  · intro h u
    obtain ⟨v,hv,edge,b,alone⟩ := not_not.mp (fun h' => h ⟨u,u.2,h'⟩)
    exact ⟨⟨v,hv⟩, (edge_pair x w u ⟨v,hv⟩).1 edge, b,
      fun a ha => Fin.ext (by by_contra ne; exact alone ⟨a,a.2,ne,ha⟩)⟩
  · rintro h ⟨u,hu,bad⟩
    obtain ⟨v,edge,b,alone⟩ := h ⟨u,hu⟩
    refine bad ⟨v,v.2,(edge_pair x w ⟨u,hu⟩ v).2 edge,b,?_⟩
    rintro ⟨a,ha,ne,hb⟩
    exact ne (congrArg Fin.val (alone ⟨a,ha⟩ hb))

open Classical in
theorem matrix {n} (σ : Equiv.Perm (Fin n)) :
    ∃ w : List Bool, w.length = n*n ∧ ∀ u v : Fin n, picked w n u v ↔ σ u = v := by
  let cell (j : ℕ) := decide (∃ i : Fin n, i.val = j / n ∧ (σ i).val = j % n)
  refine ⟨(List.range (n*n)).map cell, by simp, fun u v => ?_⟩
  have pos : 0 < n := Nat.zero_lt_of_lt u.isLt
  have hi : u.val*n + v.val < n*n := calc
    _ < u.val*n + n := Nat.add_lt_add_left v.isLt _
    _ = (u.val+1)*n := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ u.isLt
  unfold picked
  rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_map, List.getElem_range, Option.some.injEq]
  simp only [cell, decide_eq_true_eq, Nat.mul_comm u.val n, Nat.mul_add_div pos, Nat.div_eq_of_lt v.isLt, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt, ← Fin.ext_iff, exists_eq_left]

open Classical in
theorem np (ha : Efficient A) : FamilyInNP (family A) := by
  refine ⟨fun x => decide (verify A x), Polynomial.X * Polynomial.X, Stack.fromPredicate (logVerify ha),
    fun N x => ?_⟩
  simp only [family, decide_eq_true_eq, matched, hasPerfectMatching_iff, Polynomial.eval_mul, Polynomial.eval_X,
    verify_pair]
  constructor
  · rintro ⟨σ,hσ⟩
    obtain ⟨w,l,bits⟩ := matrix σ
    refine ⟨w,l.trans_le (Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _)), fun u =>
      ⟨σ u,hσ u,(bits _ _).2 rfl,fun a e => σ.injective ((bits _ _).1 e)⟩⟩
  · rintro ⟨w,_,h⟩
    choose f edge one alone using h
    have inj : Injective f := fun u v he => alone v u (he ▸ one u)
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),edge⟩

theorem mono_family (A : Adjacency) (N : ℕ) : Monotone (family A N) := by
  intro x y h
  simp only [family, Bool.le_iff_imp, decide_eq_true_eq]
  exact fun hx => HasPerfectMatching.mono hx fun _ ⟨adj,i,b,eq⟩ =>
    ⟨adj,i,Bool.le_iff_imp.1 (h i) b,eq⟩
end MonotoneMatching


-- 编号 0 的门恒为 false，处理空电路以及所有越界引用。
namespace MonotoneMatching
open OMA.S_monotone_circuit_truly_exponential MonotoneCircuit
variable {N m : ℕ}
def wire (i : Fin m) (a : ℕ) : Fin (m+1) :=
  if h : a < i.val then ⟨a+1, by omega⟩ else 0
theorem wire_lt (i : Fin m) (a : ℕ) : wire i a < i.succ := by
  unfold wire
  split <;> simp [Fin.lt_def]
  omega
def convertGate (i : Fin m) : MonGate N → Gate (Fin N) (Fin (m+1))
  | .const true => .and ∅
  | .const false => .or ∅
  | .input j => .input j
  | .and a b => .and {wire i a, wire i b}
  | .or a b => .or {wire i a, wire i b}
abbrev translate (C : MonCircuit N) : MonotoneCircuit (Fin N) where
  size := C.length+1
  gate := Fin.cases (.or ∅) (fun i => convertGate i (C.get i))
  output := Fin.last _
  acyclic := by
    intro i j
    cases i using Fin.cases with
    | zero => simp [Gate.children]
    | succ i =>
      rw [Fin.cases_succ]
      cases C.get i with
      | const b => cases b <;> simp [convertGate, Gate.children]
      | input a => simp [convertGate, Gate.children]
      | and a b | or a b =>
        simp only [convertGate, Gate.children, Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl) <;> exact wire_lt i _

variable (C : MonCircuit N) (X : Set (Fin N))
theorem zeroOff : ¬(translate C).Fires X (0 : Fin (C.length+1)) := by
  have h : (translate C).gate 0 = .or ∅ := rfl
  simp [fires_or h]
def Agrees (acc : List Bool) : Prop :=
  ∀ i : Fin C.length, i.val < acc.length → ((translate C).Fires X i.succ ↔ acc.getD i.val false = true)
theorem step_agree (x : Fin N → Bool) (hx : ∀ j, j ∈ X ↔ x j = true)
    (i : Fin C.length) (acc : List Bool) (len : acc.length = i.val) (ha : Agrees C X acc) :
    (translate C).Fires X i.succ ↔ evalGate x acc (C.get i) = true := by
  have link (a) : (translate C).Fires X (wire i a) ↔ acc.getD a false = true := by
    unfold wire
    split
    · exact ha ⟨a,by omega⟩ (by simp; omega)
    · simp [zeroOff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : acc.length ≤ a)]
  have eq : (translate C).gate i.succ = convertGate i (C.get i) := by simp [translate]
  cases e : C.get i with
  | const b =>
    cases b
    · rw [e, convertGate] at eq
      simp [fires_or eq, evalGate]
    · rw [e, convertGate] at eq
      simp [fires_and eq, evalGate]
  | input j =>
    rw [e, convertGate] at eq
    exact (fires_input eq).trans (hx j)
  | and a b =>
    rw [e, convertGate] at eq
    simp [fires_and eq, link, evalGate]
  | or a b =>
    rw [e, convertGate] at eq
    simp [fires_or eq, link, evalGate]

theorem translate_aux (x : Fin N → Bool) (hx : ∀ j, j ∈ X ↔ x j = true) (rest : MonCircuit N)
    (pre : MonCircuit N) (acc : List Bool) (eq : C = pre ++ rest) (len : pre.length = acc.length)
    (ha : Agrees C X acc) (last : ∀ h : acc.length < C.length+1,
      (translate C).Fires X (⟨acc.length,h⟩ : Fin (C.length+1)) ↔ acc.getLastD false = true) :
    (translate C).Accepts X ↔ (evalCircuitAux x rest acc).getLastD false = true := by
  induction rest generalizing pre acc with
  | nil =>
    have e : C.length = acc.length := by simp [eq, len]
    have out : (translate C).output = (⟨acc.length,by omega⟩ : Fin (C.length+1)) := Fin.ext e
    unfold Accepts
    rw [out]
    exact last _
  | cons g gs ih =>
    have lt : acc.length < C.length := by simp [eq,len]
    let i : Fin C.length := ⟨acc.length,lt⟩
    have here : C.get i = g := by
      have : C[acc.length]? = some g := by rw [eq, List.getElem?_append_right len.le, len, Nat.sub_self]; rfl
      rw [List.getElem?_eq_getElem lt] at this
      exact Option.some.inj this
    let b := evalGate x acc g
    have fire : (translate C).Fires X i.succ ↔ b = true := by
      simpa only [here, b] using step_agree C X x hx i acc rfl ha
    refine ih (pre ++ [g]) (acc ++ [b]) (by simp [eq]) (by simp [len]) ?_ ?_
    · intro j hj
      simp only [List.length_append, List.length_singleton] at hj
      by_cases he : j.val < acc.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left he, ← List.getD_eq_getElem?_getD]
        exact ha j he
      · have ji : j = i := Fin.ext (by dsimp [i]; omega)
        subst j
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl acc.length), Nat.sub_self]
        exact fire
    · intro h
      have el : (⟨(acc ++ [b]).length,h⟩ : Fin (C.length+1)) = i.succ := Fin.ext (by simp [i])
      rw [el]
      have e : (acc ++ [b]).getLastD false = b := by cases acc <;> simp [List.getLastD]
      rw [e]; exact fire

theorem translate_correct (x : Fin N → Bool) (hx : ∀ j, j ∈ X ↔ x j = true) :
    (translate C).Accepts X ↔ evalCircuit C x = true := by
  refine translate_aux C X x hx C [] [] rfl rfl (fun j h => by simp at h) (fun _ => ?_)
  exact iff_of_false (zeroOff C X) (by decide)
end MonotoneMatching


namespace MonotoneMatching
open OMA.S_monotone_circuit_truly_exponential
-- 每个左顶点分配三位，未使用的位可以忽略。
theorem matchedHard {Γ : ∀ n, BipartiteGraph (Fin n)} {A : Adjacency}
    (same : ∀ n (u w : Fin n), (u,w) ∈ Γ n ↔ A n u w) (degree : ∀ n, DegreeAtMost (Γ n) 3)
    (hard : NeedsExponentialSize fun n C => C.Separates (Γ n)) :
    NeedsExponentialSize fun N C => C.Decides (matched A N) := by
  obtain ⟨c, pos, n₀, bound⟩ := hard
  refine ⟨c / 5, by positivity, 3 * n₀ + 3, fun N large C decides => ?_⟩
  obtain ⟨var, distinct, present⟩ := exists_variables (same (N / 3)) (degree _) (Nat.mul_div_le N 3)
  obtain ⟨C', size, accepts⟩ := C.exists_projection (Φ := fun Y : BipartiteGraph _ => var '' {p | p.1 ∈ Y}) fun i => by
    by_cases used : ∃ p, var p = i
    · obtain ⟨p, rfl⟩ := used
      exact .inr ⟨p, fun Y => distinct.mem_set_image⟩
    · exact .inl ⟨False, fun Y => iff_false_intro fun ⟨p, _, eq⟩ => used ⟨p, eq⟩⟩
  have renamed : C'.DecidesWithin (Γ (N / 3)) HasPerfectMatching := fun Y inside => by
    have back : subgraphOf (A (N / 3)) (N / 3) (var '' {p | p.1 ∈ Y}) = Y := Set.ext fun p => by
      simp only [present, distinct.mem_set_image]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨inside h, h⟩⟩
    rw [accepts, decides, matched, back]
  have third : (N : ℝ) ≤ 5 * (N / 3 : ℕ) := by exact_mod_cast (by omega : N ≤ 5 * (N / 3))
  calc (2 : ℝ) ^ (c / 5 * N) ≤ 2 ^ (c * (N / 3 : ℕ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [mul_le_mul_of_nonneg_left third pos.le])
    _ ≤ C.size := size ▸ bound _ (by omega) C' renamed.separates

theorem conclude {Γ : ∀ n, BipartiteGraph (Fin n)} {A : Adjacency}
    (degree : ∀ n, DegreeAtMost (Γ n) 3)
    (same : ∀ n (u w : Fin n), (u,w) ∈ Γ n ↔ A n u w)
    (ha : Efficient A) (hard : NeedsExponentialSize fun n C => C.Separates (Γ n)) :
    type_of% @OMA.S_monotone_circuit_truly_exponential.main := by
  classical
  obtain ⟨c,hc,n₀,h⟩ := matchedHard same degree hard
  obtain ⟨k,hk⟩ := exists_nat_gt (2 / c)
  refine ⟨family A, np ha, mono_family A, c/2, by positivity, max k n₀, fun n hn C computes => ?_⟩
  have decides : (translate C).Decides (matched A n) := by
    intro X
    let x := fun i => decide (i ∈ X)
    have sameX : chosen x = X := by ext i; simp [chosen,x]
    rw [translate_correct C X x (by simp [x]), computes, family, decide_eq_true_eq, sameX]
  have lower := h n ((le_max_right k n₀).trans hn) _ decides
  change (2 : ℝ) ^ (c * n) ≤ ((C.length+1 : ℕ) : ℝ) at lower
  push_cast at lower
  have m : 1 ≤ c / 2 * (n : ℝ) := by
    have kn : (k : ℝ) ≤ n := by exact_mod_cast (le_max_left k n₀).trans hn
    linarith [(div_lt_iff₀ hc).mp (hk.trans_le kn)]
  have more : (2 : ℝ) ^ (c / 2 * n) * 2 ≤ 2 ^ (c * n) := by
    calc _ = (2 : ℝ) ^ (c/2*n + 1) := by rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have one := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (zero_le_one.trans m)
  linarith
end MonotoneMatching

end

theorem OMA.solution : type_of% @OMA.S_monotone_circuit_truly_exponential.main := by
  obtain ⟨Γ, degree, ⟨A, same, efficient⟩, hard⟩ := MonotoneMatching.exists_hard_graph
  exact MonotoneMatching.conclude degree same efficient hard
