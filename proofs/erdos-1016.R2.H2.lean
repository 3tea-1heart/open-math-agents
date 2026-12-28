import OMAReductions.R_erdos_1016_R2

section
noncomputable section
namespace Erdos1016
abbrev F₂ := ZMod 2
abbrev EdgeWord (E : Type*) := E → F₂
namespace Parity
variable {E V : Type*} [Fintype E] [Fintype V]
abbrev BoundaryMap := EdgeWord E →ₗ[F₂] (V → F₂)
def Fiber (boundary : BoundaryMap (E := E) (V := V)) (t : V → F₂) :=
  {x : EdgeWord E // boundary x = t}
instance fiberFinite (boundary : BoundaryMap (E := E) (V := V)) (t : V → F₂) :
    Finite (Fiber boundary t) := by
  unfold Fiber
  infer_instance
noncomputable instance fiberFintype
    (boundary : BoundaryMap (E := E) (V := V)) (t : V → F₂) :
    Fintype (Fiber boundary t) := Fintype.ofFinite _
def fiberEquivKernel (boundary : BoundaryMap (E := E) (V := V))
    {t : V → F₂} (x₀ : Fiber boundary t) : Fiber boundary t ≃ LinearMap.ker boundary where
  toFun x := ⟨x.1 - x₀.1, by
    change boundary (x.1 - x₀.1) = 0
    rw [map_sub, x.2, x₀.2, sub_self]⟩
  invFun z := ⟨(z.1 : EdgeWord E) + x₀.1, by
    have hz : boundary (z.1 : EdgeWord E) = 0 := z.2
    rw [map_add, hz, x₀.2, zero_add]⟩
  left_inv x := by
    apply Subtype.ext
    exact sub_add_cancel x.1 x₀.1
  right_inv z := by
    apply Subtype.ext
    exact add_sub_cancel_right (z.1 : EdgeWord E) x₀.1
theorem fiber_natCard (boundary : BoundaryMap (E := E) (V := V))
    {t : V → F₂} (x₀ : Fiber boundary t) :
    Nat.card (Fiber boundary t) = 2 ^ Module.finrank F₂ (LinearMap.ker boundary) := by
  rw [Nat.card_congr (fiberEquivKernel boundary x₀)]
  have h := Module.natCard_eq_pow_finrank
    (K := F₂) (V := LinearMap.ker boundary)
  simpa [F₂, Nat.card_eq_fintype_card] using h
end Parity
end Erdos1016
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016
structure PhysicalGraph where
  vertexCount : ℕ
  edgeCount : ℕ
  src : Fin edgeCount → Fin vertexCount
  dst : Fin edgeCount → Fin vertexCount
  noLoops : ∀ e, src e ≠ dst e
  simple : ∀ e f,
    ((src e = src f ∧ dst e = dst f) ∨
     (src e = dst f ∧ dst e = src f)) → e = f
namespace PhysicalGraph
abbrev Vertex (G : PhysicalGraph) := Fin G.vertexCount
abbrev Edge (G : PhysicalGraph) := Fin G.edgeCount
abbrev Word (G : PhysicalGraph) := EdgeWord G.Edge
abbrev Demand (G : PhysicalGraph) := G.Vertex → F₂
def incident (G : PhysicalGraph) (e : G.Edge) (v : G.Vertex) : Prop :=
  G.src e = v ∨ G.dst e = v
def boundary (G : PhysicalGraph) : G.Word →ₗ[F₂] G.Demand where
  toFun x v := ∑ e,
    ((if G.src e = v then x e else 0) +
     (if G.dst e = v then x e else 0))
  map_add' x y := by
    funext v
    change (∑ e, ((if G.src e = v then x e + y e else 0) +
      (if G.dst e = v then x e + y e else 0))) = _ + _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hs : G.src e = v <;> by_cases ht : G.dst e = v <;>
      simp [hs, ht] <;> ring
  map_smul' a x := by
    funext v
    change (∑ e, ((if G.src e = v then a * x e else 0) +
      (if G.dst e = v then a * x e else 0))) =
      a * ∑ e, ((if G.src e = v then x e else 0) +
      (if G.dst e = v then x e else 0))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hs : G.src e = v <;> by_cases ht : G.dst e = v <;>
      simp [hs, ht] <;> ring
abbrev CycleSpace (G : PhysicalGraph) := LinearMap.ker G.boundary
def cycleRank (G : PhysicalGraph) : ℕ :=
  Module.finrank F₂ G.CycleSpace
noncomputable instance cycleSpaceFintype (G : PhysicalGraph) :
    Fintype G.CycleSpace := Fintype.ofFinite _
abbrev TJoin (G : PhysicalGraph) (t : G.Demand) :=
  Parity.Fiber G.boundary t
def selectedGraph (G : PhysicalGraph) (x : G.Word) : SimpleGraph G.Vertex where
  Adj u v := ∃ e, x e ≠ 0 ∧
    ((G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u))
  symm := by
    constructor
    intro u v h
    rcases h with ⟨e, hx, h | h⟩
    · exact ⟨e, hx, Or.inr h⟩
    · exact ⟨e, hx, Or.inl h⟩
  loopless := by
    constructor
    intro v h
    rcases h with ⟨e, _, h | h⟩
    · exact G.noLoops e (h.1.trans h.2.symm)
    · exact G.noLoops e (h.1.trans h.2.symm)
def toSimpleGraph (G : PhysicalGraph) : SimpleGraph G.Vertex :=
  G.selectedGraph (fun _ => 1)
def IsConnected (G : PhysicalGraph) : Prop := G.toSimpleGraph.Connected
def IsForest (G : PhysicalGraph) (x : G.Word) : Prop :=
  (G.selectedGraph x).IsAcyclic
def edgeSupport (G : PhysicalGraph) (x : G.Word) : Finset G.Edge := by
  classical
  exact Finset.univ.filter fun e => x e ≠ 0
def wordLength (G : PhysicalGraph) (x : G.Word) : ℕ :=
  (G.edgeSupport x).card
def usedVertices (G : PhysicalGraph) (x : G.Word) : Finset G.Vertex := by
  classical
  exact Finset.univ.filter fun v => ∃ e, x e ≠ 0 ∧ G.incident e v
def selectedDegree (G : PhysicalGraph) (x : G.Word) (v : G.Vertex) : ℕ := by
  classical
  exact (Finset.univ.filter fun e => x e ≠ 0 ∧ G.incident e v).card
def degree (G : PhysicalGraph) (v : G.Vertex) : ℕ :=
  G.selectedDegree (fun _ => 1) v
def IsCycleWord (G : PhysicalGraph) (x : G.Word) : Prop :=
  x ≠ 0 ∧ G.boundary x = 0 ∧
  ((G.selectedGraph x).induce (↑(G.usedVertices x) : Set G.Vertex)).Connected ∧
  ∀ v ∈ G.usedVertices x, G.selectedDegree x v = 2
def CycleWord (G : PhysicalGraph) := {x : G.Word // G.IsCycleWord x}
noncomputable instance cycleWordFintype (G : PhysicalGraph) :
    Fintype G.CycleWord := by
  classical
  unfold CycleWord
  exact Fintype.ofFinite _
lemma cycleSpace_card (G : PhysicalGraph) :
    Fintype.card G.CycleSpace = 2 ^ G.cycleRank := by
  have h := Module.card_eq_pow_finrank (K := F₂) (V := G.CycleSpace)
  simpa [F₂, cycleRank] using h
@[simp] lemma wordLength_zero (G : PhysicalGraph) : G.wordLength 0 = 0 := by
  simp [wordLength, edgeSupport]
end PhysicalGraph
end Erdos1016
end
end
section
noncomputable section
namespace Erdos1016
namespace PhysicalGraph
def cycleLengths (G : PhysicalGraph) : Finset ℕ := by
  classical
  exact Finset.univ.image fun c : G.CycleWord => G.wordLength c.1
def InitialCoverage (G : PhysicalGraph) (L : ℕ) : Prop :=
  Finset.Icc 3 L ⊆ G.cycleLengths
def IsPancyclic (G : PhysicalGraph) : Prop := G.InitialCoverage G.vertexCount
private def cycleInjection (G : PhysicalGraph) :
    G.CycleWord → {z : G.CycleSpace // z ≠ 0} := fun c =>
  ⟨⟨c.1, c.2.2.1⟩, by
    intro hz
    apply c.2.1
    exact congrArg (fun z : G.CycleSpace => (z : G.Word)) hz⟩
private lemma cycleInjection_injective (G : PhysicalGraph) :
    Function.Injective (cycleInjection G) := by
  intro c d h
  apply Subtype.ext
  exact congrArg
    (fun z : {z : G.CycleSpace // z ≠ 0} => (z.1 : G.Word)) h
lemma cycleWord_card_le (G : PhysicalGraph) :
    Fintype.card G.CycleWord ≤ 2 ^ G.cycleRank - 1 := by
  classical
  have hinj := Fintype.card_le_of_injective
    (cycleInjection G) (cycleInjection_injective G)
  have hnz : Fintype.card {z : G.CycleSpace // z ≠ 0} =
      Fintype.card G.CycleSpace - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase 0)
      (by intro z; simp)]
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : G.CycleSpace)),
      Finset.card_univ]
  rw [hnz, G.cycleSpace_card] at hinj
  exact hinj
lemma cycleLengths_card_le (G : PhysicalGraph) :
    G.cycleLengths.card ≤ 2 ^ G.cycleRank - 1 := by
  classical
  unfold cycleLengths
  exact (Finset.card_image_le).trans (by simpa using G.cycleWord_card_le)
theorem coverage_bound (G : PhysicalGraph) {L : ℕ} (h : G.InitialCoverage L) :
    L ≤ 2 ^ G.cycleRank + 1 := by
  have hc := (Finset.card_le_card h).trans G.cycleLengths_card_le
  have hp : 0 < (2 : ℕ) ^ G.cycleRank := pow_pos (by norm_num) _
  simp only [Nat.card_Icc] at hc <;> norm_num <;> omega
end PhysicalGraph
end Erdos1016
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.Finite
variable {α : Type*} {β : Type*} [Fintype α] [Fintype β]
def count (P : α → Prop) : ℝ := by
  classical
  exact ∑ a, if P a then (1 : ℝ) else 0
def density (P : α → Prop) : ℝ := count P / Fintype.card α
lemma count_nonneg (P : α → Prop) : 0 ≤ count P := by
  classical
  unfold count
  exact Finset.sum_nonneg fun a _ => by split_ifs <;> norm_num
@[simp] lemma count_true : count (fun _ : α => True) = Fintype.card α := by
  classical
  simp [count]
@[simp] lemma count_false : count (fun _ : α => False) = 0 := by
  classical
  simp [count]
lemma count_mono {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    count P ≤ count Q := by
  classical
  unfold count
  apply Finset.sum_le_sum
  intro a _
  by_cases hp : P a
  · simp [hp, h a hp]
  · simp only [if_neg hp]
    split_ifs <;> norm_num
lemma count_le_card (P : α → Prop) : count P ≤ Fintype.card α := by
  simpa using (count_mono (P := P) (Q := fun _ => True) (fun _ _ => trivial))
lemma density_nonneg (P : α → Prop) : 0 ≤ density P := by
  exact div_nonneg (count_nonneg P) (Nat.cast_nonneg _)
lemma density_le_one (P : α → Prop) : density P ≤ 1 := by
  by_cases hz : Fintype.card α = 0
  · simp [density, hz]
  · have hc : (0 : ℝ) < Fintype.card α := by
      exact_mod_cast Nat.pos_of_ne_zero hz
    exact (div_le_iff₀ hc).2 (by simpa using count_le_card P)
lemma count_equiv (e : α ≃ β) {P : α → Prop} {Q : β → Prop}
    (h : ∀ a, P a ↔ Q (e a)) : count P = count Q := by
  classical
  unfold count
  apply Fintype.sum_equiv e
  intro a
  simp only [h a]
lemma density_equiv (e : α ≃ β) {P : α → Prop} {Q : β → Prop}
    (h : ∀ a, P a ↔ Q (e a)) : density P = density Q := by
  unfold density
  rw [count_equiv e h, Fintype.card_congr e]
end Erdos1016.Finite
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.BoundaryTrace
local instance (p : Prop) : Decidable p := Classical.propDecidable p
abbrev Bit := ZMod 2
@[simp] theorem bit_add_self (x : Bit) : x + x = 0 := by
  have h : (2 : Bit) = 0 := by decide
  calc
    x + x = (2 : Bit) * x := by ring
    _ = 0 := by rw [h, zero_mul]
@[simp] theorem word_add_self {ι : Type*} (x : ι → Bit) : x + x = 0 := by
  funext i
  exact bit_add_self (x i)
@[simp] theorem bit_neg (x : Bit) : -x = x := by
  calc
    -x = -x + (x + x) := by rw [bit_add_self, add_zero]
    _ = x := by abel
@[simp] theorem word_neg {ι : Type*} (x : ι → Bit) : -x = x := by
  funext i
  exact bit_neg (x i)
theorem count_eq_subtype_card {X : Type*} [Fintype X] (P : X → Prop) :
    Finite.count P = (Nat.card {x : X // P x} : ℝ) := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hcard : Fintype.card {x : X // P x} = (Finset.univ.filter P).card :=
    Fintype.card_of_subtype _ (by intro x; simp)
  rw [hcard]
  unfold Finite.count
  rw [← Finset.sum_filter]
  simp
theorem density_prod_left {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty Y] (P : X → Prop) :
    Finite.density (fun z : X × Y => P z.1) = Finite.density P := by
  classical
  have hy : (Fintype.card Y : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Y)
  have hcount : Finite.count (fun z : X × Y => P z.1) =
      (Fintype.card Y : ℝ) * Finite.count P := by
    unfold Finite.count
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : X, (∑ y : Y, if P x then (1 : ℝ) else 0) =
        (Fintype.card Y : ℝ) * (if P x then 1 else 0) := by
      intro x
      by_cases hx : P x <;> simp [hx]
    simp_rw [hinner]
    rw [← Finset.mul_sum]
  unfold Finite.density
  rw [hcount, Fintype.card_prod, Nat.cast_mul]
  by_cases hx : (Fintype.card X : ℝ) = 0
  · simp [hx]
  · field_simp [hx, hy] <;> ring
section Linear
variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]
  [Fintype M] [Fintype N]
def preimage (f : M →ₗ[K] N) (hf : Function.Surjective f) (y : N) : M :=
  Classical.choose (hf y)
@[simp] theorem preimage_spec (f : M →ₗ[K] N)
    (hf : Function.Surjective f) (y : N) :
    f (preimage f hf y) = y :=
  Classical.choose_spec (hf y)
def surjectiveEquivProdKer (f : M →ₗ[K] N) (hf : Function.Surjective f) :
    M ≃ N × LinearMap.ker f where
  toFun x := (f x, ⟨x - preimage f hf (f x), by simp⟩)
  invFun z := preimage f hf z.1 + z.2.1
  left_inv x := by dsimp; abel
  right_inv z := by
    rcases z with ⟨y, k⟩
    have hk : f k.1 = 0 := k.2
    apply Prod.ext
    · simp [hk]
    · apply Subtype.ext
      simp only [map_add, preimage_spec, hk, add_zero]
      abel
theorem density_surjective_linear (f : M →ₗ[K] N)
    (hf : Function.Surjective f) (P : N → Prop) :
    Finite.density (fun x : M => P (f x)) = Finite.density P := by
  classical
  letI : Fintype (LinearMap.ker f) := Fintype.ofFinite _
  rw [Finite.density_equiv (surjectiveEquivProdKer f hf)
    (P := fun x : M => P (f x))
    (Q := fun z : N × LinearMap.ker f => P z.1)
    (by intro x; rfl)]
  exact density_prod_left P
theorem card_eq_card_range_mul_card_ker (f : M →ₗ[K] N) :
    Fintype.card M = Nat.card (LinearMap.range f) * Nat.card (LinearMap.ker f) := by
  classical
  letI : Fintype (LinearMap.range f) := Fintype.ofFinite _
  letI : Fintype (LinearMap.ker f) := Fintype.ofFinite _
  let fr : M →ₗ[K] LinearMap.range f := f.rangeRestrict
  have hsurj : Function.Surjective fr := by
    rintro ⟨y, x, hx⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    exact hx
  have hker : LinearMap.ker fr = LinearMap.ker f := by
    ext x
    change (fr x = 0) ↔ f x = 0
    constructor
    · intro h; exact congrArg Subtype.val h
    · intro h; exact Subtype.ext h
  have he := Fintype.card_congr (surjectiveEquivProdKer fr hsurj)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, hker] using he
end Linear
end Erdos1016.BoundaryTrace
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.BoundaryTrace
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
def unitWord (a : A) : A → Bit := Pi.single a 1
@[simp] theorem unitWord_apply (a a' : A) :
    unitWord a a' = if a = a' then 1 else 0 := by
  classical
  simp [unitWord, Pi.single_apply, eq_comm]
def push (f : A → B) : (A → Bit) →ₗ[Bit] (B → Bit) where
  toFun x := ∑ a, x a • unitWord (f a)
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_assoc, Finset.smul_sum]
@[simp] theorem push_apply (f : A → B) (x : A → Bit) (b : B) :
    push f x b = ∑ a, if f a = b then x a else 0 := by
  classical
  change (∑ a, x a • unitWord (f a)) b = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitWord_apply]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp
@[simp] theorem push_unit (f : A → B) (a : A) :
    push f (unitWord a) = unitWord (f a) := by
  classical
  change (∑ a', unitWord a a' • unitWord (f a')) = _
  simp [unitWord_apply]
@[simp] theorem push_id (x : A → Bit) : push (id : A → A) x = x := by
  classical
  funext a
  simp [push_apply, eq_comm]
theorem push_comp (f : A → B) (g : B → C) (x : A → Bit) :
    push g (push f x) = push (g ∘ f) x := by
  change push g (∑ a, x a • unitWord (f a)) = _
  simp only [map_sum, map_smul, push_unit]
  rfl
def total : (A → Bit) →ₗ[Bit] Bit where
  toFun x := ∑ a, x a
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]
theorem total_apply (x : A → Bit) : total x = ∑ a, x a := rfl
@[simp] theorem total_unit (a : A) : total (unitWord a) = 1 := by
  classical
  simp [total, unitWord_apply]
@[simp] theorem total_push (f : A → B) (x : A → Bit) :
    total (push f x) = total x := by
  classical
  change total (∑ a, x a • unitWord (f a)) = total x
  rw [map_sum]
  calc
    (∑ a, total (x a • unitWord (f a))) = ∑ a, x a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [map_smul, total_unit]
      simp only [smul_eq_mul, mul_one]
    _ = total x := rfl
theorem push_injective (f : A → B) (hf : Function.Injective f) :
    Function.Injective (push f) := by
  intro x y hxy
  funext a
  have h := congrFun hxy (f a)
  have heq : ∀ a', f a' = f a ↔ a' = a := by
    intro a'
    exact ⟨fun h => hf h, fun h => congrArg f h⟩
  simpa [push_apply, heq] using h
end Erdos1016.BoundaryTrace
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.BoundaryTrace
local instance (p : Prop) : Decidable p := Classical.propDecidable p
structure Network (V E : Type*) where
  src : E → V
  dst : E → V
  noLoops : ∀ e, src e ≠ dst e
namespace Network
variable {V E : Type*} [Fintype V] [Fintype E]
abbrev Word (_N : Network V E) := E → Bit
abbrev Demand (_N : Network V E) := V → Bit
def graph (N : Network V E) : SimpleGraph V where
  Adj u v := ∃ e, (N.src e = u ∧ N.dst e = v) ∨
    (N.src e = v ∧ N.dst e = u)
  symm := by
    constructor
    rintro u v ⟨e, h | h⟩
    · exact ⟨e, Or.inr h⟩
    · exact ⟨e, Or.inl h⟩
  loopless := by
    constructor
    rintro v ⟨e, h | h⟩ <;> exact N.noLoops e (h.1.trans h.2.symm)
def selectedGraph (N : Network V E) (x : N.Word) : SimpleGraph V where
  Adj u v := ∃ e, x e ≠ 0 ∧
    ((N.src e = u ∧ N.dst e = v) ∨ (N.src e = v ∧ N.dst e = u))
  symm := by
    constructor
    rintro u v ⟨e, hx, h | h⟩
    · exact ⟨e, hx, Or.inr h⟩
    · exact ⟨e, hx, Or.inl h⟩
  loopless := by
    constructor
    rintro v ⟨e, _, h | h⟩ <;> exact N.noLoops e (h.1.trans h.2.symm)
def IsForest (N : Network V E) (x : N.Word) : Prop :=
  (N.selectedGraph x).IsAcyclic
def boundary (N : Network V E) : N.Word →ₗ[Bit] N.Demand :=
  push N.src + push N.dst
@[simp] theorem boundary_apply (N : Network V E) (x : N.Word) (v : V) :
    N.boundary x v =
      (∑ e, if N.src e = v then x e else 0) +
      (∑ e, if N.dst e = v then x e else 0) := by
  simp only [boundary, LinearMap.add_apply, Pi.add_apply, push_apply]
@[simp] theorem boundary_unit (N : Network V E) (e : E) :
    N.boundary (unitWord e) = unitWord (N.src e) + unitWord (N.dst e) := by
  simp [boundary]
@[simp] theorem total_boundary (N : Network V E) (x : N.Word) :
    total (N.boundary x) = 0 := by
  change total (push N.src x + push N.dst x) = 0
  rw [map_add, total_push, total_push, bit_add_self]
abbrev CycleSpace (N : Network V E) := LinearMap.ker N.boundary
noncomputable instance cycleSpaceFintype (N : Network V E) :
    Fintype N.CycleSpace := Fintype.ofFinite _
abbrev Component (N : Network V E) := N.graph.ConnectedComponent
noncomputable instance componentFintype (N : Network V E) :
    Fintype N.Component := Fintype.ofFinite _
def component (N : Network V E) (v : V) : N.Component :=
  N.graph.connectedComponentMk v
@[simp] theorem component_src_eq_dst (N : Network V E) (e : E) :
    N.component (N.src e) = N.component (N.dst e) := by
  apply SimpleGraph.ConnectedComponent.sound
  exact SimpleGraph.Adj.reachable (show N.graph.Adj (N.src e) (N.dst e) from
    ⟨e, Or.inl ⟨rfl, rfl⟩⟩)
def componentBoundary (N : Network V E) : N.Demand →ₗ[Bit] (N.Component → Bit) :=
  push N.component
@[simp] theorem componentBoundary_boundary (N : Network V E) (x : N.Word) :
    N.componentBoundary (N.boundary x) = 0 := by
  change push N.component (push N.src x + push N.dst x) = 0
  rw [map_add, push_comp, push_comp]
  have heq : N.component ∘ N.src = N.component ∘ N.dst := by
    funext e
    exact N.component_src_eq_dst e
  rw [heq, word_add_self]
theorem pair_mem_range_of_walk (N : Network V E) {u v : V}
    (p : N.graph.Walk u v) :
    unitWord u + unitWord v ∈ LinearMap.range N.boundary := by
  induction p with
  | nil =>
      simpa only [word_add_self] using (LinearMap.range N.boundary).zero_mem
  | @cons u v w huv p ih =>
      have hedge : unitWord u + unitWord v ∈ LinearMap.range N.boundary := by
        rcases huv with ⟨e, h | h⟩
        · refine ⟨unitWord e, ?_⟩
          simp only [boundary_unit, h.1, h.2]
        · refine ⟨unitWord e, ?_⟩
          simp only [boundary_unit, h.1, h.2, add_comm]
      have hsum := (LinearMap.range N.boundary).add_mem hedge ih
      have heq : (unitWord u + unitWord v) + (unitWord v + unitWord w) =
          unitWord u + unitWord w := by
        calc
          (unitWord u + unitWord v) + (unitWord v + unitWord w) =
              unitWord u + unitWord w + (unitWord v + unitWord v) := by abel
          _ = unitWord u + unitWord w := by rw [word_add_self, add_zero]
      rwa [heq] at hsum
def representative (N : Network V E) (c : N.Component) : V :=
  Classical.choose c.exists_rep
@[simp] theorem component_representative (N : Network V E) (c : N.Component) :
    N.component (N.representative c) = c :=
  Classical.choose_spec c.exists_rep
theorem pair_representative_mem_range (N : Network V E) (v : V) :
    unitWord v + unitWord (N.representative (N.component v)) ∈
      LinearMap.range N.boundary := by
  have hreach : N.graph.Reachable v (N.representative (N.component v)) := by
    apply SimpleGraph.ConnectedComponent.exact
    exact (N.component_representative (N.component v)).symm
  obtain ⟨p⟩ := hreach
  exact N.pair_mem_range_of_walk p
theorem mem_range_boundary_iff (N : Network V E) (t : N.Demand) :
    t ∈ LinearMap.range N.boundary ↔ N.componentBoundary t = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact N.componentBoundary_boundary x
  · intro ht
    have hsum : (∑ v, t v •
        (unitWord v + unitWord (N.representative (N.component v)))) ∈
        LinearMap.range N.boundary := by
      apply Submodule.sum_mem
      intro v _
      exact (LinearMap.range N.boundary).smul_mem (t v)
        (N.pair_representative_mem_range v)
    have hid : (∑ v, t v • unitWord v) = t := push_id t
    have hroot : (∑ v, t v • unitWord (N.representative (N.component v))) = 0 := by
      change push (N.representative ∘ N.component) t = 0
      rw [← push_comp]
      change push N.representative (N.componentBoundary t) = 0
      rw [ht, map_zero]
    simpa only [smul_add, Finset.sum_add_distrib, hid, hroot, add_zero] using hsum
end Network
end Erdos1016.BoundaryTrace
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.BoundaryDecay
open BoundaryTrace
local instance networkRankDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {V E : Type*} [Fintype V] [Fintype E]
abbrev networkRank (N : Network V E) : ℕ := Module.finrank Bit N.CycleSpace
@[simp] theorem cycleSpace_card_network (N : Network V E) :
    Fintype.card N.CycleSpace = 2 ^ networkRank N := by
  simpa [Bit] using Module.card_eq_pow_finrank (K := Bit) (V := N.CycleSpace)
theorem componentBoundary_surjective (N : Network V E) :
    Function.Surjective N.componentBoundary := by
  intro y
  refine ⟨push N.representative y, ?_⟩
  change push N.component (push N.representative y) = y
  rw [push_comp]
  have heq : N.component ∘ N.representative = id := by
    funext c
    exact N.component_representative c
  rw [heq, push_id]
theorem range_boundary_eq_ker_components (N : Network V E) :
    LinearMap.range N.boundary = LinearMap.ker N.componentBoundary := by
  ext t
  exact N.mem_range_boundary_iff t
theorem network_rank_euler (N : Network V E) :
    networkRank N + Fintype.card V = Fintype.card E + Fintype.card N.Component := by
  have h₁ := N.boundary.finrank_range_add_finrank_ker
  have h₂ := N.componentBoundary.finrank_range_add_finrank_ker
  have hrange : LinearMap.range N.componentBoundary = ⊤ :=
    LinearMap.range_eq_top.2 (componentBoundary_surjective N)
  rw [hrange] at h₂
  rw [range_boundary_eq_ker_components N] at h₁
  have hv : Module.finrank Bit (V → Bit) = Fintype.card V := by simp
  have he : Module.finrank Bit (E → Bit) = Fintype.card E := by simp
  have hc : Module.finrank Bit (N.Component → Bit) = Fintype.card N.Component := by simp
  simp only [finrank_top, hv, he, hc] at h₁ h₂
  change Module.finrank Bit (LinearMap.ker N.componentBoundary) + networkRank N =
    Fintype.card E at h₁
  omega
theorem network_rank_int (N : Network V E) :
    (networkRank N : ℤ) =
      (Fintype.card E : ℤ) - Fintype.card V + Fintype.card N.Component := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (network_rank_euler N)
  push_cast at h
  omega
theorem connected_component_card (N : Network V E) (hN : N.graph.Connected) :
    Fintype.card N.Component = 1 := by
  haveI : Nonempty V := hN.nonempty
  haveI : Nonempty N.Component := ⟨N.component (Classical.choice hN.nonempty)⟩
  haveI : Subsingleton N.Component := hN.preconnected.subsingleton_connectedComponent
  letI : Unique N.Component :=
    ⟨⟨Classical.choice (inferInstance : Nonempty N.Component)⟩, fun _ => Subsingleton.elim _ _⟩
  exact Fintype.card_unique
theorem connected_network_rank_int (N : Network V E) (hN : N.graph.Connected) :
    (networkRank N : ℤ) = (Fintype.card E : ℤ) - Fintype.card V + 1 := by
  rw [network_rank_int, connected_component_card N hN]
  norm_num
def dyadic (k : ℤ) : ℝ := (2 : ℝ) ^ k
@[simp] theorem dyadic_zero : dyadic 0 = 1 := by simp [dyadic]
@[simp] theorem dyadic_nat (k : ℕ) : dyadic (k : ℤ) = (2 : ℝ) ^ k := by
  simp [dyadic]
theorem dyadic_pos (k : ℤ) : 0 < dyadic k := by
  unfold dyadic
  positivity
theorem dyadic_add (k l : ℤ) : dyadic (k + l) = dyadic k * dyadic l := by
  exact zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) k l
theorem dyadic_sub (k l : ℤ) : dyadic (k - l) = dyadic k / dyadic l := by
  simp [dyadic, sub_eq_add_neg, zpow_add₀, zpow_neg, div_eq_mul_inv]
theorem dyadic_mono {k l : ℤ} (h : k ≤ l) : dyadic k ≤ dyadic l := by
  have hn : 0 ≤ l - k := sub_nonneg.2 h
  let n := Int.toNat (l - k)
  have hn' : (n : ℤ) = l - k := Int.toNat_of_nonneg hn
  have heq : l = k + (n : ℤ) := by omega
  rw [heq, dyadic_add, dyadic_nat]
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  nlinarith [dyadic_pos k]
@[simp] theorem dyadic_neg_nat (k : ℕ) : dyadic (-(k : ℤ)) = 1 / (2 : ℝ) ^ k := by
  simp [dyadic, zpow_neg, div_eq_mul_inv]
end Erdos1016.BoundaryDecay
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.BoundaryTrace
local instance reindexDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p
namespace Network
variable {V₁ E₁ V₂ E₂ : Type*}
  [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]
structure Reindex (N₁ : Network V₁ E₁) (N₂ : Network V₂ E₂) where
  vertices : V₁ ≃ V₂
  edges : E₁ ≃ E₂
  endpoints : ∀ e,
    (vertices (N₁.src e) = N₂.src (edges e) ∧
      vertices (N₁.dst e) = N₂.dst (edges e)) ∨
    (vertices (N₁.src e) = N₂.dst (edges e) ∧
      vertices (N₁.dst e) = N₂.src (edges e))
namespace Reindex
variable {N₁ : Network V₁ E₁} {N₂ : Network V₂ E₂}
def wordEquiv (r : Reindex N₁ N₂) : N₁.Word ≃ N₂.Word where
  toFun x e := x (r.edges.symm e)
  invFun x e := x (r.edges e)
  left_inv x := by funext e; simp
  right_inv x := by funext e; simp
@[simp] theorem wordEquiv_apply_edge (r : Reindex N₁ N₂)
    (x : N₁.Word) (e : E₁) : r.wordEquiv x (r.edges e) = x e := by
  simp [wordEquiv]
theorem wordEquiv_eq_push (r : Reindex N₁ N₂) (x : N₁.Word) :
    r.wordEquiv x = push r.edges x := by
  funext e
  have heq : ∀ e', r.edges e' = e ↔ e' = r.edges.symm e := by
    intro e'
    constructor
    · intro h
      simpa only [Equiv.symm_apply_apply] using congrArg r.edges.symm h
    · intro h
      rw [h, Equiv.apply_symm_apply]
  simp [wordEquiv, push_apply, heq]
theorem boundary_wordEquiv (r : Reindex N₁ N₂) (x : N₁.Word) :
    N₂.boundary (r.wordEquiv x) = push r.vertices (N₁.boundary x) := by
  rw [r.wordEquiv_eq_push]
  change push N₂.src (push r.edges x) + push N₂.dst (push r.edges x) =
    push r.vertices (push N₁.src x + push N₁.dst x)
  rw [push_comp, push_comp, map_add, push_comp, push_comp]
  change (∑ e, x e • unitWord (N₂.src (r.edges e))) +
      (∑ e, x e • unitWord (N₂.dst (r.edges e))) =
    (∑ e, x e • unitWord (r.vertices (N₁.src e))) +
      (∑ e, x e • unitWord (r.vertices (N₁.dst e)))
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rcases r.endpoints e with h | h
  · rw [h.1, h.2]
  · rw [h.1, h.2, add_comm]
theorem boundary_zero_iff (r : Reindex N₁ N₂) (x : N₁.Word) :
    N₂.boundary (r.wordEquiv x) = 0 ↔ N₁.boundary x = 0 := by
  rw [r.boundary_wordEquiv]
  constructor
  · intro h
    apply push_injective r.vertices r.vertices.injective
    simpa only [map_zero] using h
  · intro h
    rw [h, map_zero]
theorem graph_adj_iff (r : Reindex N₁ N₂) (u v : V₁) :
    N₂.graph.Adj (r.vertices u) (r.vertices v) ↔ N₁.graph.Adj u v := by
  constructor
  · rintro ⟨f, hf⟩
    let e := r.edges.symm f
    have he := r.endpoints e
    have hef : r.edges e = f := r.edges.apply_symm_apply f
    rw [hef] at he
    refine ⟨e, ?_⟩
    rcases he with he | he <;> rcases hf with hf | hf
    · exact Or.inl ⟨r.vertices.injective (he.1.trans hf.1),
        r.vertices.injective (he.2.trans hf.2)⟩
    · exact Or.inr ⟨r.vertices.injective (he.1.trans hf.1),
        r.vertices.injective (he.2.trans hf.2)⟩
    · exact Or.inr ⟨r.vertices.injective (he.1.trans hf.2),
        r.vertices.injective (he.2.trans hf.1)⟩
    · exact Or.inl ⟨r.vertices.injective (he.1.trans hf.2),
        r.vertices.injective (he.2.trans hf.1)⟩
  · rintro ⟨e, h⟩
    refine ⟨r.edges e, ?_⟩
    rcases r.endpoints e with he | he <;> rcases h with h | h
    · exact Or.inl ⟨he.1.symm.trans (congrArg r.vertices h.1),
        he.2.symm.trans (congrArg r.vertices h.2)⟩
    · exact Or.inr ⟨he.1.symm.trans (congrArg r.vertices h.1),
        he.2.symm.trans (congrArg r.vertices h.2)⟩
    · exact Or.inr ⟨he.2.symm.trans (congrArg r.vertices h.2),
        he.1.symm.trans (congrArg r.vertices h.1)⟩
    · exact Or.inl ⟨he.2.symm.trans (congrArg r.vertices h.2),
        he.1.symm.trans (congrArg r.vertices h.1)⟩
def graphHom (r : Reindex N₁ N₂) : N₁.graph →g N₂.graph where
  toFun := r.vertices
  map_rel' := fun {u v} h => (r.graph_adj_iff u v).2 h
def inverseGraphHom (r : Reindex N₁ N₂) : N₂.graph →g N₁.graph where
  toFun := r.vertices.symm
  map_rel' := by
    intro u v h
    apply (r.graph_adj_iff (r.vertices.symm u) (r.vertices.symm v)).1
    simpa only [Equiv.apply_symm_apply] using h
theorem connected_iff (r : Reindex N₁ N₂) :
    N₁.graph.Connected ↔ N₂.graph.Connected :=
  ⟨fun h => h.map r.graphHom r.vertices.surjective,
   fun h => h.map r.inverseGraphHom r.vertices.symm.surjective⟩
def cycleEquiv (r : Reindex N₁ N₂) : N₁.CycleSpace ≃ N₂.CycleSpace where
  toFun x := ⟨r.wordEquiv x.1, (r.boundary_zero_iff x.1).2 x.2⟩
  invFun x := ⟨r.wordEquiv.symm x.1, (r.boundary_zero_iff _).1 (by
    rw [Equiv.apply_symm_apply]
    exact x.2)⟩
  left_inv x := Subtype.ext (r.wordEquiv.symm_apply_apply x.1)
  right_inv x := Subtype.ext (r.wordEquiv.apply_symm_apply x.1)
end Reindex
end Network
end Erdos1016.BoundaryTrace
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.BoundaryTrace
def actualShoreDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance actualShoreDecidableInst (p : Prop) : Decidable p :=
  actualShoreDecidable p
namespace Network
namespace Shore
variable {V E : Type*} [Fintype V] [Fintype E]
abbrev InsideVertex (S : Finset V) := {v : V // v ∈ S}
abbrev OutsideVertex (S : Finset V) := {v : V // v ∉ S}
abbrev InsideEdge (N : Network V E) (S : Finset V) :=
  {e : E // N.src e ∈ S ∧ N.dst e ∈ S}
abbrev OutsideEdge (N : Network V E) (S : Finset V) :=
  {e : E // N.src e ∉ S ∧ N.dst e ∉ S}
abbrev CutEdge (N : Network V E) (S : Finset V) :=
  {e : E // (N.src e ∈ S ∧ N.dst e ∉ S) ∨
    (N.src e ∉ S ∧ N.dst e ∈ S)}
noncomputable def outsideVertexFintype (N : Network V E) (S : Finset V) :
    Fintype (OutsideVertex S) := by
  exact inferInstance
noncomputable def outsideEdgeFintype (N : Network V E) (S : Finset V) :
    Fintype (OutsideEdge N S) := by
  exact inferInstance
def inside (N : Network V E) (S : Finset V) :
    Network (InsideVertex S) (InsideEdge N S) where
  src e := ⟨N.src e.1, e.2.1⟩
  dst e := ⟨N.dst e.1, e.2.2⟩
  noLoops e h := N.noLoops e.1 (congrArg Subtype.val h)
def outside (N : Network V E) (S : Finset V) :
    Network (OutsideVertex S) (OutsideEdge N S) where
  src e := ⟨N.src e.1, e.2.1⟩
  dst e := ⟨N.dst e.1, e.2.2⟩
  noLoops e h := N.noLoops e.1 (congrArg Subtype.val h)
def verticesEquiv (S : Finset V) : InsideVertex S ⊕ OutsideVertex S ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v := if hv : v ∈ S then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, hv⟩
  left_inv v := by
    rcases v with v | v
    · simp [v.2]
    · simp [v.2]
  right_inv v := by by_cases hv : v ∈ S <;> simp [hv]
theorem inside_graph_eq_induce (N : Network V E) (S : Finset V) :
    (inside N S).graph = N.graph.induce (↑S : Set V) := by
  ext u v
  constructor
  · rintro ⟨e, h | h⟩
    · exact ⟨e.1, Or.inl ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩⟩
    · exact ⟨e.1, Or.inr ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩⟩
  · rintro ⟨e, h | h⟩
    · refine ⟨⟨e, h.1.symm ▸ u.2, h.2.symm ▸ v.2⟩, Or.inl ?_⟩
      exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩
    · refine ⟨⟨e, h.1.symm ▸ v.2, h.2.symm ▸ u.2⟩, Or.inr ?_⟩
      exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩
theorem outside_graph_eq_induce (N : Network V E) (S : Finset V) :
    (outside N S).graph = N.graph.induce {v | v ∉ S} := by
  ext u v
  constructor
  · rintro ⟨e, h | h⟩
    · exact ⟨e.1, Or.inl ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩⟩
    · exact ⟨e.1, Or.inr ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩⟩
  · rintro ⟨e, h | h⟩
    · refine ⟨⟨e, h.1.symm ▸ u.2, h.2.symm ▸ v.2⟩, Or.inl ?_⟩
      exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩
    · refine ⟨⟨e, h.1.symm ▸ v.2, h.2.symm ▸ u.2⟩, Or.inr ?_⟩
      exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩
def exteriorComponentCount (N : Network V E) (S : Finset V) : ℕ :=
  Fintype.card (outside N S).Component
end Shore
end Network
end Erdos1016.BoundaryTrace
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.BoundaryDecay
open BoundaryTrace Network
local instance forcedRegionDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {V E : Type*} [Fintype V] [Fintype E]
def ForcedRegion (N : Network V E) (S : Finset V)
    (z x : N.Word) : Prop :=
  ∀ e, N.src e ∈ S ∨ N.dst e ∈ S → x e = z e
namespace Exterior
variable (N : Network V E) (S : Finset V)
abbrev O := Network.Shore.outside N S
def extend : (O N S).Word →ₗ[Bit] N.Word :=
  push (Subtype.val : Network.Shore.OutsideEdge N S → E)
@[simp] theorem extend_apply_inside (x : (O N S).Word) (e : E)
    (he : N.src e ∈ S ∨ N.dst e ∈ S) : extend N S x e = 0 := by
  rw [extend, push_apply]
  apply Finset.sum_eq_zero
  intro f _
  have hne : f.1 ≠ e := by
    intro h
    subst e
    rcases he with hs | hd
    · exact f.2.1 hs
    · exact f.2.2 hd
  simp [hne]
@[simp] theorem extend_apply_outside (x : (O N S).Word)
    (e : Network.Shore.OutsideEdge N S) : extend N S x e.1 = x e := by
  rw [extend, push_apply]
  have heq (f : Network.Shore.OutsideEdge N S) : f.1 = e.1 ↔ f = e :=
    Subtype.val_injective.eq_iff
  simp only [heq]
  simp
theorem boundary_extend (x : (O N S).Word) :
    N.boundary (extend N S x) =
      push (Subtype.val : Network.Shore.OutsideVertex S → V)
        ((O N S).boundary x) := by
  change push N.src (push Subtype.val x) + push N.dst (push Subtype.val x) =
    push Subtype.val (push (O N S).src x + push (O N S).dst x)
  rw [map_add, push_comp, push_comp, push_comp, push_comp]
  rfl
def extendCycle : (O N S).CycleSpace →ₗ[Bit] N.CycleSpace where
  toFun y := ⟨extend N S y.1, by
    change N.boundary (extend N S y.1) = 0
    rw [boundary_extend, y.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext (map_smul _ _ _)
theorem extend_restrict_of_zero_incident (x : N.Word)
    (hx : ForcedRegion N S 0 x) :
    extend N S (fun e : Network.Shore.OutsideEdge N S => x e.1) = x := by
  funext e
  by_cases hs : N.src e ∈ S
  · rw [extend_apply_inside N S _ e (Or.inl hs)]
    exact (hx e (Or.inl hs)).symm
  · by_cases hd : N.dst e ∈ S
    · rw [extend_apply_inside N S _ e (Or.inr hd)]
      exact (hx e (Or.inr hd)).symm
    · exact extend_apply_outside N S _ ⟨e, hs, hd⟩
theorem restrict_even_of_zero_incident (x : N.CycleSpace)
    (hx : ForcedRegion N S 0 x.1) :
    (O N S).boundary (fun e : Network.Shore.OutsideEdge N S => x.1 e.1) = 0 := by
  have h := boundary_extend N S
    (fun e : Network.Shore.OutsideEdge N S => x.1 e.1)
  rw [extend_restrict_of_zero_incident N S x.1 hx, x.2] at h
  apply push_injective (Subtype.val : Network.Shore.OutsideVertex S → V)
    Subtype.val_injective
  simpa only [map_zero] using h.symm
def forcedEquivExterior (z : N.CycleSpace) :
    {x : N.CycleSpace // ForcedRegion N S z.1 x.1} ≃ (O N S).CycleSpace where
  toFun x := ⟨(fun e => x.1.1 e.1 - z.1 e.1), by
    let w : N.CycleSpace := x.1 - z
    have hw : ForcedRegion N S 0 w.1 := by
      intro e he
      change x.1.1 e - z.1 e = 0
      rw [x.2 e he, sub_self]
    exact restrict_even_of_zero_incident N S w hw⟩
  invFun y := ⟨z + extendCycle N S y, by
    intro e he
    change z.1 e + extend N S y.1 e = z.1 e
    rw [extend_apply_inside N S y.1 e he, add_zero]⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    let w : N.CycleSpace := x.1 - z
    have hw : ForcedRegion N S 0 w.1 := by
      intro e he
      change x.1.1 e - z.1 e = 0
      rw [x.2 e he, sub_self]
    have h := extend_restrict_of_zero_incident N S w.1 hw
    change z.1 + extend N S (fun e => w.1 e.1) = x.1.1
    rw [h]
    change z.1 + (x.1.1 - z.1) = x.1.1
    abel
  right_inv y := by
    apply Subtype.ext
    funext e
    change z.1 e.1 + extend N S y.1 e.1 - z.1 e.1 = y.1 e
    rw [extend_apply_outside]
    ring
end Exterior
theorem forced_region_probability (N : Network V E) (S : Finset V)
    (z : N.CycleSpace) :
    Finite.density (fun x : N.CycleSpace => ForcedRegion N S z.1 x.1) =
      (2 : ℝ) ^ networkRank (Network.Shore.outside N S) /
        (2 : ℝ) ^ networkRank N := by
  letI : Fintype (Network.Shore.OutsideVertex S) := Network.Shore.outsideVertexFintype N S
  letI : Fintype (Network.Shore.OutsideEdge N S) := Network.Shore.outsideEdgeFintype N S
  rw [Finite.density, count_eq_subtype_card]
  rw [Nat.card_congr (Exterior.forcedEquivExterior N S z)]
  rw [Nat.card_eq_fintype_card, cycleSpace_card_network, cycleSpace_card_network]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
theorem forced_region_probability_dyadic (N : Network V E) (S : Finset V)
    (z : N.CycleSpace) :
    Finite.density (fun x : N.CycleSpace => ForcedRegion N S z.1 x.1) =
      dyadic ((networkRank (Network.Shore.outside N S) : ℤ) - networkRank N) := by
  rw [forced_region_probability, dyadic_sub, dyadic_nat, dyadic_nat]
end Erdos1016.BoundaryDecay
end
end
section
noncomputable section
namespace Erdos1016.PhysicalGraph
open BoundaryTrace
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p
def traceNetwork (G : PhysicalGraph) : BoundaryTrace.Network G.Vertex G.Edge where
  src := G.src
  dst := G.dst
  noLoops := G.noLoops
@[simp] theorem traceNetwork_boundary (G : PhysicalGraph) :
    G.traceNetwork.boundary = G.boundary := by
  apply LinearMap.ext
  intro x
  funext v
  simp only [BoundaryTrace.Network.boundary_apply, PhysicalGraph.boundary,
    traceNetwork]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : G.src e = v <;> by_cases ht : G.dst e = v <;> simp [hs, ht]
@[simp] theorem traceNetwork_graph (G : PhysicalGraph) :
    G.traceNetwork.graph = G.toSimpleGraph := by
  ext u v
  constructor
  · rintro ⟨e, h⟩
    exact ⟨e, one_ne_zero, h⟩
  · rintro ⟨e, _, h⟩
    exact ⟨e, h⟩
def traceCycleEquiv (G : PhysicalGraph) : G.CycleSpace ≃ G.traceNetwork.CycleSpace where
  toFun x := ⟨x.1, by
    change G.traceNetwork.boundary x.1 = 0
    rw [G.traceNetwork_boundary]
    exact x.2⟩
  invFun x := ⟨x.1, by
    change G.boundary x.1 = 0
    rw [← G.traceNetwork_boundary]
    exact x.2⟩
  left_inv x := rfl
  right_inv x := rfl
end Erdos1016.PhysicalGraph
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.SafeCore
local instance instSafeCoreRegionsPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : PhysicalGraph)
def crossing (S T : Finset G.Vertex) : Finset G.Edge :=
  Finset.univ.filter fun e =>
    (G.src e ∈ S ∧ G.dst e ∈ T) ∨ (G.src e ∈ T ∧ G.dst e ∈ S)
def internalEdges (S : Finset G.Vertex) : Finset G.Edge :=
  Finset.univ.filter fun e => G.src e ∈ S ∧ G.dst e ∈ S
def ownerCut (S : Finset G.Vertex) : Finset G.Edge := crossing G S Sᶜ
def cutSize (S : Finset G.Vertex) : ℕ := (ownerCut G S).card
def crossSize (S T : Finset G.Vertex) : ℕ := (crossing G S T).card
@[simp] theorem mem_crossing (S T : Finset G.Vertex) (e : G.Edge) :
    e ∈ crossing G S T ↔
      (G.src e ∈ S ∧ G.dst e ∈ T) ∨ (G.src e ∈ T ∧ G.dst e ∈ S) := by
  simp [crossing]
@[simp] theorem mem_ownerCut (S : Finset G.Vertex) (e : G.Edge) :
    e ∈ ownerCut G S ↔
      (G.src e ∈ S ∧ G.dst e ∉ S) ∨ (G.src e ∉ S ∧ G.dst e ∈ S) := by
  simp [ownerCut]
theorem crossing_comm (S T : Finset G.Vertex) : crossing G S T = crossing G T S := by
  ext e
  simp only [mem_crossing]
  tauto
@[simp] theorem crossSize_comm (S T : Finset G.Vertex) :
    crossSize G S T = crossSize G T S := by
  simp only [crossSize, crossing_comm G S T]
@[simp] theorem ownerCut_compl (S : Finset G.Vertex) : ownerCut G Sᶜ = ownerCut G S := by
  simp only [ownerCut, compl_compl]
  exact crossing_comm G Sᶜ S
@[simp] theorem cutSize_compl (S : Finset G.Vertex) : cutSize G Sᶜ = cutSize G S := by
  simp only [cutSize, ownerCut_compl]
inductive InReach (G : PhysicalGraph) (S : Finset G.Vertex) : G.Vertex → G.Vertex → Prop
  | refl (u : G.Vertex) (hu : u ∈ S) : InReach G S u u
  | step {u v w : G.Vertex} (p : InReach G S u v) (hw : w ∈ S)
      (edge : G.toSimpleGraph.Adj v w) : InReach G S u w
namespace InReach
variable {G} {S T : Finset G.Vertex} {u v w : G.Vertex}
theorem source (p : InReach G S u v) : u ∈ S := by
  induction p with
  | refl hu => exact hu
  | step p hw edge ih => exact ih
theorem target (p : InReach G S u v) : v ∈ S := by
  cases p with
  | refl hu => exact hu
  | step p hw edge => exact hw
theorem edge (hu : u ∈ S) (hv : v ∈ S) (h : G.toSimpleGraph.Adj u v) :
    InReach G S u v := .step (.refl u hu) hv h
theorem trans (p : InReach G S u v) (q : InReach G S v w) : InReach G S u w := by
  induction q with
  | refl hu => exact p
  | step q hw edge ih => exact .step ih hw edge
theorem symm (p : InReach G S u v) : InReach G S v u := by
  induction p with
  | refl hu => exact .refl _ hu
  | step p hw edge ih =>
      exact (InReach.edge hw p.target edge.symm).trans ih
theorem mono (hST : S ⊆ T) (p : InReach G S u v) : InReach G T u v := by
  induction p with
  | refl hu => exact .refl _ (hST hu)
  | step p hw edge ih => exact .step ih (hST hw) edge
theorem restrict (p : InReach G S u v) (hu : u ∈ T)
    (hclosed : ∀ x ∈ T, ∀ y ∈ S, G.toSimpleGraph.Adj x y → y ∈ T) :
    InReach G T u v := by
  induction p with
  | refl hu' => exact .refl _ hu
  | step p hw edge ih => exact .step ih (hclosed _ ih.target _ hw edge) edge
end InReach
def ConnectedRegion (S : Finset G.Vertex) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, InReach G S u v
def ClosedIn (U S : Finset G.Vertex) : Prop :=
  ∀ u ∈ S, ∀ v ∈ U, G.toSimpleGraph.Adj u v → v ∈ S
def IsComponent (U C : Finset G.Vertex) : Prop :=
  C ⊆ U ∧ ConnectedRegion G C ∧ ClosedIn G U C
def components (U : Finset G.Vertex) : Finset (Finset G.Vertex) :=
  U.powerset.filter fun C => ConnectedRegion G C ∧ ClosedIn G U C
def componentCount (U : Finset G.Vertex) : ℕ := (components G U).card
@[simp] theorem mem_components (U C : Finset G.Vertex) :
    C ∈ components G U ↔ IsComponent G U C := by
  simp only [components, Finset.mem_filter, Finset.mem_powerset, IsComponent]
def reachSet (U : Finset G.Vertex) (u : G.Vertex) : Finset G.Vertex :=
  U.filter (InReach G U u)
@[simp] theorem mem_reachSet (U : Finset G.Vertex) (u v : G.Vertex) :
    v ∈ reachSet G U u ↔ v ∈ U ∧ InReach G U u v := by
  simp only [reachSet, Finset.mem_filter]
end Erdos1016.SafeCore
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.SafeCore
local instance instSafeCoreCutsPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : PhysicalGraph)
theorem degree_eq_endpoint_sum (v : G.Vertex) :
    G.degree v = ∑ e, ((if G.src e = v then 1 else 0) +
      (if G.dst e = v then 1 else 0)) := by
  have hp (e : G.Edge) :
      (if G.incident e v then 1 else 0) =
        (if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0) := by
    by_cases hs : G.src e = v <;> by_cases hd : G.dst e = v
    · exact False.elim (G.noLoops e (hs.trans hd.symm))
    · simp [PhysicalGraph.incident, hs, hd]
    · simp [PhysicalGraph.incident, hs, hd]
    · simp [PhysicalGraph.incident, hs, hd]
  simp only [PhysicalGraph.degree, PhysicalGraph.selectedDegree,
    one_ne_zero, true_and, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_congr rfl fun e _ => by simpa [one_ne_zero] using hp e
@[simp] theorem connectedRegion_singleton (v : G.Vertex) : ConnectedRegion G {v} := by
  refine ⟨⟨v, Finset.mem_singleton_self _⟩, ?_⟩
  intro u hu w hw
  have hu' : u = v := by simpa using hu
  have hw' : w = v := by simpa using hw
  subst u
  subst w
  exact .refl _ (Finset.mem_singleton_self _)
end Erdos1016.SafeCore
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.BoundaryDecay
open BoundaryTrace Network SafeCore
local instance originalRankLossDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : PhysicalGraph)
local instance physicalOutsideVertexFintype (S : Finset G.Vertex) :
    Fintype (Shore.OutsideVertex S) :=
  Shore.outsideVertexFintype G.traceNetwork S
local instance physicalOutsideEdgeFintype (S : Finset G.Vertex) :
    Fintype (Shore.OutsideEdge G.traceNetwork S) :=
  Shore.outsideEdgeFintype G.traceNetwork S
@[simp] theorem rank_traceNetwork : networkRank G.traceNetwork = G.cycleRank := by
  change Module.finrank Bit (LinearMap.ker G.traceNetwork.boundary) =
    Module.finrank Bit (LinearMap.ker G.boundary)
  rw [G.traceNetwork_boundary]
@[simp] theorem inside_vertex_card (S : Finset G.Vertex) :
    Fintype.card (Shore.InsideVertex S) = S.card := by simp
@[simp] theorem inside_edge_card (S : Finset G.Vertex) :
    Fintype.card (Shore.InsideEdge G.traceNetwork S) = (internalEdges G S).card := by
  apply Fintype.card_of_subtype
  intro e
  simp [internalEdges, PhysicalGraph.traceNetwork]
@[simp] theorem cut_edge_card (S : Finset G.Vertex) :
    Fintype.card (Shore.CutEdge G.traceNetwork S) = cutSize G S := by
  unfold cutSize
  apply Fintype.card_of_subtype
  intro e
  simp [PhysicalGraph.traceNetwork]
theorem outside_vertex_card_int (S : Finset G.Vertex)
    [Fintype (Shore.OutsideVertex S)] :
    (Fintype.card (Shore.OutsideVertex S) : ℤ) =
      (G.vertexCount : ℤ) - S.card := by
  have h := Fintype.card_congr (Shore.verticesEquiv S)
  simp only [Fintype.card_sum, inside_vertex_card, Fintype.card_fin] at h
  omega
end Erdos1016.BoundaryDecay
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.BoundaryDecay
open BoundaryTrace SafeCore
local instance cycleGeometryDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {G : PhysicalGraph}
@[simp] theorem mem_usedVertices (x : G.Word) (v : G.Vertex) :
    v ∈ G.usedVertices x ↔ ∃ e, x e ≠ 0 ∧ G.incident e v := by
  simp [PhysicalGraph.usedVertices]
theorem src_mem_used_of_ne_zero (x : G.Word) (e : G.Edge) (he : x e ≠ 0) :
    G.src e ∈ G.usedVertices x :=
  (mem_usedVertices x _).2 ⟨e, he, Or.inl rfl⟩
theorem dst_mem_used_of_ne_zero (x : G.Word) (e : G.Edge) (he : x e ≠ 0) :
    G.dst e ∈ G.usedVertices x :=
  (mem_usedVertices x _).2 ⟨e, he, Or.inr rfl⟩
theorem usedVertices_nonempty_of_ne_zero (x : G.Word) (hx : x ≠ 0) :
    (G.usedVertices x).Nonempty := by
  have he : ∃ e, x e ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (funext h)
  obtain ⟨e, he⟩ := he
  exact ⟨G.src e, src_mem_used_of_ne_zero x e he⟩
theorem selectedDegree_zero_of_not_used (x : G.Word) (v : G.Vertex)
    (hv : v ∉ G.usedVertices x) : G.selectedDegree x v = 0 := by
  unfold PhysicalGraph.selectedDegree
  apply Finset.card_eq_zero.2
  apply Finset.eq_empty_iff_forall_notMem.2
  intro e he
  obtain ⟨_, hne, hi⟩ := Finset.mem_filter.1 he
  exact hv ((mem_usedVertices x v).2 ⟨e, hne, hi⟩)
theorem sum_selectedDegree (x : G.Word) :
    (∑ v, G.selectedDegree x v) = 2 * G.wordLength x := by
  have hpoint (v : G.Vertex) (e : G.Edge) :
      (if x e ≠ 0 ∧ G.incident e v then (1 : ℕ) else 0) =
        (if x e ≠ 0 then
          (if G.src e = v then 1 else 0) +
          (if G.dst e = v then 1 else 0) else 0) := by
    by_cases hx : x e = 0 <;> by_cases hs : G.src e = v <;>
      by_cases hd : G.dst e = v
    all_goals try simp [hx, hs, hd, PhysicalGraph.incident]
    all_goals exact False.elim (G.noLoops e (hs.trans hd.symm))
  have hdegree (v : G.Vertex) :
      G.selectedDegree x v = ∑ e, if x e ≠ 0 then
        (if G.src e = v then 1 else 0) +
        (if G.dst e = v then 1 else 0) else 0 := by
    simp only [PhysicalGraph.selectedDegree, Finset.card_eq_sum_ones,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ => hpoint v e
  simp_rw [hdegree]
  rw [Finset.sum_comm]
  calc
    (∑ e, ∑ v, if x e ≠ 0 then
        (if G.src e = v then 1 else 0) +
        (if G.dst e = v then 1 else 0) else 0) =
        ∑ e, if x e ≠ 0 then 2 else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases hx : x e = 0
      · simp [hx]
      · simp [hx, Finset.sum_add_distrib, eq_comm]
    _ = 2 * G.wordLength x := by
      have hcount : (∑ e, if x e ≠ 0 then (1 : ℕ) else 0) =
          G.wordLength x := by
        unfold PhysicalGraph.wordLength PhysicalGraph.edgeSupport
        rw [Finset.card_filter]
      calc
        (∑ e, if x e ≠ 0 then 2 else 0) =
            ∑ e, 2 * (if x e ≠ 0 then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl
          intro e _
          split <;> simp
        _ = 2 * ∑ e, if x e ≠ 0 then (1 : ℕ) else 0 := by
          symm
          exact Finset.mul_sum Finset.univ (fun e : G.Edge =>
            if x e ≠ 0 then (1 : ℕ) else 0) 2
        _ = 2 * G.wordLength x := by rw [hcount]
namespace Cycle
abbrev vertices (C : G.CycleWord) := G.usedVertices C.1
abbrev edges (C : G.CycleWord) := G.edgeSupport C.1
abbrev length (C : G.CycleWord) := G.wordLength C.1
def seed (C : G.CycleWord) : G.CycleSpace := ⟨C.1, C.2.2.1⟩
theorem length_eq_vertices_card (C : G.CycleWord) : length C = (vertices C).card := by
  have hsum := sum_selectedDegree C.1
  have hdegree (v : G.Vertex) : G.selectedDegree C.1 v =
      if v ∈ vertices C then 2 else 0 := by
    by_cases hv : v ∈ vertices C
    · simp only [if_pos hv]
      exact C.2.2.2.2 v hv
    · simp only [if_neg hv]
      exact selectedDegree_zero_of_not_used C.1 v hv
  simp_rw [hdegree] at hsum
  have hcard : (∑ v : G.Vertex, if v ∈ vertices C then (2 : ℕ) else 0) =
      2 * (vertices C).card := by
    have hfilter : Finset.univ.filter (fun v : G.Vertex => v ∈ vertices C) =
        vertices C := by
      ext v
      simp
    calc
      (∑ v : G.Vertex, if v ∈ vertices C then (2 : ℕ) else 0) =
          ∑ v ∈ Finset.univ.filter (fun v : G.Vertex => v ∈ vertices C), (2 : ℕ) := by
        exact (Finset.sum_filter (s := Finset.univ)
          (p := fun v : G.Vertex => v ∈ vertices C) (f := fun _ => (2 : ℕ))).symm
      _ = 2 * (vertices C).card := by rw [hfilter]; simp [Nat.mul_comm]
  rw [hcard] at hsum
  change 2 * (vertices C).card = 2 * length C at hsum
  omega
end Cycle
end Erdos1016.BoundaryDecay
end
end
section
noncomputable section
namespace Erdos1016.CycleSupply
open BoundaryDecay
variable (G : PhysicalGraph)
def shortCycles (U : Finset G.Vertex) (D : ℕ) : Finset G.CycleWord :=
  by
    classical
    exact Finset.univ.filter fun C =>
      Cycle.vertices C ⊆ U ∧ BoundaryDecay.Cycle.length C ≤ D
@[simp] theorem mem_shortCycles (U : Finset G.Vertex) (D : ℕ) (C : G.CycleWord) :
    C ∈ shortCycles G U D ↔
      Cycle.vertices C ⊆ U ∧ BoundaryDecay.Cycle.length C ≤ D := by
  simp [shortCycles]
end Erdos1016.CycleSupply
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking.ShortWalks
local instance shortWalksDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {V : Type*} {G : SimpleGraph V}
def GirthGreater (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∀ (u : V) (p : G.Walk u u), p.IsCycle → D < p.length
def Reduced : {u v : V} → G.Walk u v → Prop
  | _, _, .nil => True
  | u, _, .cons _ p => Reduced p ∧ (¬p.Nil → p.getVert 1 ≠ u)
@[simp] theorem reduced_nil (u : V) : Reduced (G := G) (.nil : G.Walk u u) := trivial
@[simp] theorem reduced_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    Reduced (.cons h p) ↔ Reduced p ∧ (¬p.Nil → p.getVert 1 ≠ u) := Iff.rfl
@[simp] theorem reduced_copy {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : Reduced (p.copy hu hv) ↔ Reduced p := by
  subst u'
  subst v'
  rfl
@[simp] theorem snd_copy {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : (p.copy hu hv).snd = p.snd := by
  subst u'
  subst v'
  rfl
@[simp] theorem mapLe_nil_iff {H : SimpleGraph V} (h : G ≤ H)
    {u v : V} (p : G.Walk u v) : (p.mapLe h).Nil ↔ p.Nil := by
  cases p <;> simp [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map]
@[simp] theorem mapLe_snd_eq {H : SimpleGraph V} (h : G ≤ H)
    {u v : V} (p : G.Walk u v) : (p.mapLe h).snd = p.snd := by
  cases p <;> simp [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.snd]
@[simp] theorem mapLe_getVert {H : SimpleGraph V} (h : G ≤ H)
    {u v : V} (p : G.Walk u v) (n : ℕ) : (p.mapLe h).getVert n = p.getVert n := by
  induction p generalizing n with
  | nil => simp
  | @cons u v w huv p ih => cases n <;> simp [ih]
@[simp] theorem reduced_mapLe {H : SimpleGraph V} (h : G ≤ H)
    {u v : V} (p : G.Walk u v) : Reduced (p.mapLe h) ↔ Reduced p := by
  induction p with
  | nil => rfl
  | @cons u v w hab p ih =>
      change (Reduced (p.mapLe h) ∧ (¬(p.mapLe h).Nil → (p.mapLe h).getVert 1 ≠ u)) ↔
        (Reduced p ∧ (¬p.Nil → p.getVert 1 ≠ u))
      rw [ih, mapLe_nil_iff, mapLe_getVert]
theorem reduced_isPath_of_acyclic (hG : G.IsAcyclic)
    {u v : V} (p : G.Walk u v) (hp : Reduced p) : p.IsPath := by
  classical
  induction p with
  | nil => exact SimpleGraph.Walk.IsPath.nil
  | @cons u v w huv p ih =>
      obtain ⟨hp, hreturn⟩ := hp
      have hpPath := ih hp
      apply (SimpleGraph.Walk.cons_isPath_iff huv p).2
      refine ⟨hpPath, ?_⟩
      intro hu
      let q := p.takeUntil u hu
      have hq : q.IsPath := hpPath.takeUntil hu
      have he : (.cons huv.symm .nil : G.Walk v u).IsPath := by
        simp [SimpleGraph.Walk.cons_isPath_iff, huv.ne, Ne.symm huv.ne]
      have heq : q = (.cons huv.symm .nil : G.Walk v u) :=
        congrArg Subtype.val (hG.path_unique ⟨q, hq⟩ ⟨_, he⟩)
      have hlen : 1 ≤ p.length := by
        have h := p.length_takeUntil_le hu
        change q.length ≤ p.length at h
        rw [heq] at h
        simpa using h
      have hnot : ¬p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.2 (by omega)
      have hlenq : q.length = 1 := by rw [heq]; simp
      have hfirst : p.getVert 1 = u := by
        have ht := p.getVert_takeUntil hu (by omega : 1 ≤ q.length)
        change q.getVert 1 = p.getVert 1 at ht
        rw [heq] at ht
        simpa using ht.symm
      exact hreturn hnot hfirst
section EdgeSpan
variable [DecidableEq V]
def edgeSpan (G : SimpleGraph V) (S : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ∈ S
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩
  loopless := by constructor; intro v h; exact G.loopless.irrefl v h.1
@[simp] theorem edgeSpan_adj (S : Finset (Sym2 V)) (u v : V) :
    (edgeSpan G S).Adj u v ↔ G.Adj u v ∧ s(u, v) ∈ S := Iff.rfl
theorem edgeSpan_le (S : Finset (Sym2 V)) : edgeSpan G S ≤ G :=
  fun _ _ h => h.1
theorem walk_edges_mem_span (S : Finset (Sym2 V))
    {u v : V} (p : (edgeSpan G S).Walk u v) :
    ∀ e ∈ p.edges, e ∈ S := by
  induction p with
  | nil => simp
  | cons h p ih =>
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact h.2
      · exact ih e he
theorem edgeSpan_acyclic (D : ℕ) (hg : GirthGreater G D)
    (S : Finset (Sym2 V)) (hS : S.card ≤ D) :
    (edgeSpan G S).IsAcyclic := by
  intro u p hp
  let q := p.mapLe (edgeSpan_le (G := G) S)
  have hq : q.IsCycle := hp.mapLe _
  have hlen : p.length ≤ S.card := by
    have he : p.edges.toFinset ⊆ S := by
      intro e he
      exact walk_edges_mem_span S p e (List.mem_toFinset.1 he)
    have hc := Finset.card_le_card he
    rw [List.toFinset_card_of_nodup hp.1.1.edges_nodup,
      SimpleGraph.Walk.length_edges] at hc
    exact hc
  have hlong := hg u q hq
  have hlength : q.length = p.length := by simp [q]
  omega
def restrictWalk (S : Finset (Sym2 V)) :
    {u v : V} → (p : G.Walk u v) →
      (∀ e ∈ p.edges, e ∈ S) → (edgeSpan G S).Walk u v
  | _, _, .nil, _ => .nil
  | _, _, .cons h p, hs =>
      .cons ⟨h, hs _ (by simp)⟩
        (restrictWalk S p (fun e he => hs e (by simp [he])))
@[simp] theorem restrictWalk_mapLe (S : Finset (Sym2 V))
    {u v : V} (p : G.Walk u v) :
    ∀ (hs : ∀ e ∈ p.edges, e ∈ S),
      (restrictWalk S p hs).mapLe (edgeSpan_le S) = p := by
  induction p with
  | nil => intro hs; rfl
  | cons h p ih =>
      intro hs
      simp only [restrictWalk, SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map]
      congr 1
      exact ih _
theorem reduced_restrictWalk (S : Finset (Sym2 V))
    {u v : V} (p : G.Walk u v) (hs : ∀ e ∈ p.edges, e ∈ S)
    (hp : Reduced p) : Reduced (restrictWalk S p hs) := by
  apply (reduced_mapLe (edgeSpan_le S) _).1
  simpa only [restrictWalk_mapLe] using hp
theorem reduced_isPath_of_girth (D : ℕ) (hg : GirthGreater G D)
    {u v : V} (p : G.Walk u v) (hp : Reduced p) (hlen : p.length ≤ D) :
    p.IsPath := by
  let S := p.edges.toFinset
  have hs : ∀ e ∈ p.edges, e ∈ S := by intro e he; exact List.mem_toFinset.2 he
  have hS : S.card ≤ D :=
    (List.toFinset_card_le p.edges).trans (by simpa using hlen)
  have hforest := edgeSpan_acyclic D hg S hS
  have hpath := reduced_isPath_of_acyclic hforest (restrictWalk S p hs)
    (reduced_restrictWalk S p hs hp)
  have hmap := hpath.mapLe (edgeSpan_le S)
  simpa only [restrictWalk_mapLe] using hmap
theorem reduced_walk_unique_of_girth (D : ℕ) (hg : GirthGreater G D)
    {u v : V} (p q : G.Walk u v) (hp : Reduced p) (hq : Reduced q)
    (hlen : p.length + q.length ≤ D) : p = q := by
  let S := p.edges.toFinset ∪ q.edges.toFinset
  have hpS : ∀ e ∈ p.edges, e ∈ S := by
    intro e he
    exact Finset.mem_union_left _ (List.mem_toFinset.2 he)
  have hqS : ∀ e ∈ q.edges, e ∈ S := by
    intro e he
    exact Finset.mem_union_right _ (List.mem_toFinset.2 he)
  have hS : S.card ≤ D := by
    calc
      _ ≤ p.edges.toFinset.card + q.edges.toFinset.card := Finset.card_union_le _ _
      _ ≤ p.edges.length + q.edges.length :=
        Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
      _ ≤ D := by simpa using hlen
  have hforest := edgeSpan_acyclic D hg S hS
  let p' := restrictWalk S p hpS
  let q' := restrictWalk S q hqS
  have hp' : p'.IsPath := reduced_isPath_of_acyclic hforest p'
    (reduced_restrictWalk S p hpS hp)
  have hq' : q'.IsPath := reduced_isPath_of_acyclic hforest q'
    (reduced_restrictWalk S q hqS hq)
  have heq : p' = q' := congrArg Subtype.val (hforest.path_unique ⟨p', hp'⟩ ⟨q', hq'⟩)
  have hm := congrArg (fun w : (edgeSpan G S).Walk u v =>
    w.mapLe (edgeSpan_le S)) heq
  simpa only [p', q', restrictWalk_mapLe] using hm
end EdgeSpan
end Erdos1016.Nonbacktracking.ShortWalks
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
open scoped BigOperators
open BoundaryDecay
local instance cycleWalkAdapterDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : PhysicalGraph)
def physicalPair (e : G.Edge) : Sym2 G.Vertex := s(G.src e, G.dst e)
theorem physicalPair_injective : Function.Injective (physicalPair G) := by
  intro e f h
  exact G.simple e f (Sym2.eq_iff.1 h)
private theorem physicalPair_exists {a : Sym2 G.Vertex}
    (ha : a ∈ G.toSimpleGraph.edgeSet) : ∃ e : G.Edge, physicalPair G e = a := by
  revert ha
  refine Sym2.inductionOn a ?_
  intro u v huv
  rcases huv with ⟨e, _, h | h⟩
  · exact ⟨e, Sym2.eq_iff.2 (Or.inl h)⟩
  · exact ⟨e, Sym2.eq_iff.2 (Or.inr h)⟩
def walkWord {u v : G.Vertex} (p : G.toSimpleGraph.Walk u v) : G.Word :=
  fun e => if physicalPair G e ∈ p.edges then 1 else 0
@[simp] theorem walkWord_nonzero_iff {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) (e : G.Edge) :
    walkWord G p e ≠ 0 ↔ physicalPair G e ∈ p.edges := by
  simp [walkWord]
private theorem pair_mem_edges_iff {u v a b : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) : s(a, b) ∈ p.edges ↔ p.toSubgraph.Adj a b := by
  rw [← p.mem_edges_toSubgraph, SimpleGraph.Subgraph.mem_edgeSet]
theorem walkWord_adj_iff {u v a b : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) :
    (G.selectedGraph (walkWord G p)).Adj a b ↔ p.toSubgraph.Adj a b := by
  constructor
  · rintro ⟨e, he, h | h⟩
    · have hh := (walkWord_nonzero_iff G p e).1 he
      rw [physicalPair, h.1, h.2] at hh
      exact (pair_mem_edges_iff G p).1 hh
    · have hh := (walkWord_nonzero_iff G p e).1 he
      rw [physicalPair, h.1, h.2] at hh
      exact ((pair_mem_edges_iff G p).1 hh).symm
  · intro hab
    rcases p.toSubgraph.adj_sub hab with ⟨e, _, h | h⟩
    · refine ⟨e, (walkWord_nonzero_iff G p e).2 ?_, Or.inl h⟩
      rw [physicalPair, h.1, h.2]
      exact (pair_mem_edges_iff G p).2 hab
    · refine ⟨e, (walkWord_nonzero_iff G p e).2 ?_, Or.inr h⟩
      rw [physicalPair, h.1, h.2]
      exact (pair_mem_edges_iff G p).2 hab.symm
theorem selectedDegree_eq_neighbor_ncard (x : G.Word) (v : G.Vertex) :
    G.selectedDegree x v = ((G.selectedGraph x).neighborSet v).ncard := by
  let F : Finset G.Edge := Finset.univ.filter fun e => x e ≠ 0 ∧ G.incident e v
  let other : G.Edge → G.Vertex := fun e => if G.src e = v then G.dst e else G.src e
  have hends (e : G.Edge) (he : e ∈ F) :
      (G.src e = v ∧ G.dst e = other e) ∨
      (G.src e = other e ∧ G.dst e = v) := by
    have hi : G.incident e v := (Finset.mem_filter.1 he).2.2
    by_cases hs : G.src e = v
    · exact Or.inl ⟨hs, by simp [other, hs]⟩
    · rcases hi with hi | hi
      · exact False.elim (hs hi)
      · exact Or.inr ⟨by simp [other, hs], hi⟩
  let f : {e // e ∈ F} → (G.selectedGraph x).neighborSet v := fun e =>
    ⟨other e.1, e.1, (Finset.mem_filter.1 e.2).2.1, hends e.1 e.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro e d heq
      have ho : other e.1 = other d.1 := congrArg Subtype.val heq
      apply Subtype.ext
      apply G.simple
      rcases hends e.1 e.2 with he | he <;> rcases hends d.1 d.2 with hd | hd
      · exact Or.inl ⟨he.1.trans hd.1.symm, he.2.trans (ho.trans hd.2.symm)⟩
      · exact Or.inr ⟨he.1.trans hd.2.symm, he.2.trans (ho.trans hd.1.symm)⟩
      · exact Or.inr ⟨he.1.trans (ho.trans hd.2.symm), he.2.trans hd.1.symm⟩
      · exact Or.inl ⟨he.1.trans (ho.trans hd.1.symm), he.2.trans hd.2.symm⟩
    · rintro ⟨w, hw⟩
      rcases hw with ⟨e, hxe, he | he⟩
      · have hmem : e ∈ F := Finset.mem_filter.2
          ⟨Finset.mem_univ _, hxe, Or.inl he.1⟩
        refine ⟨⟨e, hmem⟩, Subtype.ext ?_⟩
        change other e = w
        simp [other, he.1, he.2]
      · have hmem : e ∈ F := Finset.mem_filter.2
          ⟨Finset.mem_univ _, hxe, Or.inr he.2⟩
        refine ⟨⟨e, hmem⟩, Subtype.ext ?_⟩
        have hs : G.src e ≠ v := fun h => G.noLoops e (h.trans he.2.symm)
        change other e = w
        simp only [other, hs]
        exact he.1
  have hcard := Nat.card_congr (Equiv.ofBijective f hf)
  change F.card = Nat.card ((G.selectedGraph x).neighborSet v)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hcard
theorem boundary_eq_selectedDegree_cast (x : G.Word) (v : G.Vertex) :
    G.boundary x v = (G.selectedDegree x v : F₂) := by
  have binary (a : F₂) : a = 0 ∨ a = 1 := by fin_cases a; exact Or.inl rfl; exact Or.inr rfl
  change (∑ e, ((if G.src e = v then x e else 0) +
    (if G.dst e = v then x e else 0))) = _
  unfold PhysicalGraph.selectedDegree
  rw [Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  rcases binary (x e) with hx | hx
  · simp [hx]
  · by_cases hs : G.src e = v <;> by_cases hd : G.dst e = v
    all_goals try simp [hx, hs, hd, PhysicalGraph.incident]
    all_goals exact False.elim (G.noLoops e (hs.trans hd.symm))
theorem used_walkWord_iff {u : G.Vertex} (p : G.toSimpleGraph.Walk u u)
    (hp : p.IsCycle) (v : G.Vertex) :
    v ∈ G.usedVertices (walkWord G p) ↔ v ∈ p.support := by
  constructor
  · intro hv
    obtain ⟨e, he, hi | hi⟩ := (mem_usedVertices _ _).1 hv
    · have hm := (walkWord_nonzero_iff G p e).1 he
      exact hi ▸ p.fst_mem_support_of_mem_edges hm
    · have hm := (walkWord_nonzero_iff G p e).1 he
      exact hi ▸ p.snd_mem_support_of_mem_edges hm
  · intro hv
    have hc := hp.ncard_neighborSet_toSubgraph_eq_two hv
    have hne : (p.toSubgraph.neighborSet v).Nonempty :=
      (Set.ncard_pos (by toFinite_tac)).1 (by rw [hc]; norm_num)
    obtain ⟨w, hw⟩ := hne
    have hs := (walkWord_adj_iff G p).2 hw
    rcases hs with ⟨e, he, hi | hi⟩
    · exact (mem_usedVertices _ _).2 ⟨e, he, Or.inl hi.1⟩
    · exact (mem_usedVertices _ _).2 ⟨e, he, Or.inr hi.2⟩
theorem walkWord_degree_two {u : G.Vertex} (p : G.toSimpleGraph.Walk u u)
    (hp : p.IsCycle) (v : G.Vertex) (hv : v ∈ p.support) :
    G.selectedDegree (walkWord G p) v = 2 := by
  rw [selectedDegree_eq_neighbor_ncard]
  have heq : (G.selectedGraph (walkWord G p)).neighborSet v =
      p.toSubgraph.neighborSet v := by
    ext w
    exact walkWord_adj_iff G p
  rw [heq]
  exact hp.ncard_neighborSet_toSubgraph_eq_two hv
theorem walkWord_isCycleWord {u : G.Vertex} (p : G.toSimpleGraph.Walk u u)
    (hp : p.IsCycle) : G.IsCycleWord (walkWord G p) := by
  have hused : u ∈ G.usedVertices (walkWord G p) :=
    (used_walkWord_iff G p hp u).2 p.start_mem_support
  have hne : walkWord G p ≠ 0 := by
    intro hz
    rw [hz] at hused
    simpa [PhysicalGraph.usedVertices] using hused
  have hboundary : G.boundary (walkWord G p) = 0 := by
    funext v
    rw [boundary_eq_selectedDegree_cast]
    by_cases hv : v ∈ p.support
    · rw [walkWord_degree_two G p hp v hv]
      have htwo : (2 : F₂) = 0 := by decide
      exact htwo
    · have hnot : v ∉ G.usedVertices (walkWord G p) :=
        fun h => hv ((used_walkWord_iff G p hp v).1 h)
      rw [selectedDegree_zero_of_not_used _ _ hnot]
      norm_num
  let f : p.toSubgraph.coe →g
      (G.selectedGraph (walkWord G p)).induce
        (↑(G.usedVertices (walkWord G p)) : Set G.Vertex) := {
    toFun := fun (v : {w : G.Vertex // w ∈ p.toSubgraph.verts}) =>
      (⟨v.1, (used_walkWord_iff G p hp v.1).2
        ((p.mem_verts_toSubgraph).1 v.2)⟩ :
        {w : G.Vertex // w ∈ G.usedVertices (walkWord G p)})
    map_rel' := fun {a b : p.toSubgraph.verts}
        (hab : p.toSubgraph.coe.Adj a b) => by
      change p.toSubgraph.Adj a.1 b.1 at hab
      change (G.selectedGraph (walkWord G p)).Adj a.1 b.1
      exact (walkWord_adj_iff G p).2 hab
  }
  have hsurj : Function.Surjective f := by
    intro v
    refine ⟨⟨v.1, (p.mem_verts_toSubgraph).2
      ((used_walkWord_iff G p hp v.1).1 v.2)⟩, ?_⟩
    apply Subtype.ext
    rfl
  refine ⟨hne, hboundary, (p.toSubgraph_connected.coe).map f hsurj, ?_⟩
  intro v hv
  exact walkWord_degree_two G p hp v ((used_walkWord_iff G p hp v).1 hv)
def cycleWordOfWalk {u : G.Vertex} (p : G.toSimpleGraph.Walk u u)
    (hp : p.IsCycle) : G.CycleWord := ⟨walkWord G p, walkWord_isCycleWord G p hp⟩
private theorem walkWord_edge_image {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) :
    (G.edgeSupport (walkWord G p)).image (physicalPair G) = p.edges.toFinset := by
  ext a
  constructor
  · intro ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
    apply List.mem_toFinset.2
    exact (walkWord_nonzero_iff G p e).1 (Finset.mem_filter.1 he).2
  · intro ha
    have hm : a ∈ p.edges := List.mem_toFinset.1 ha
    have hbase : a ∈ G.toSimpleGraph.edgeSet :=
      p.toSubgraph.edgeSet_subset ((p.mem_edges_toSubgraph).2 hm)
    obtain ⟨e, he⟩ := physicalPair_exists G hbase
    refine Finset.mem_image.2 ⟨e, ?_, he⟩
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_univ _, (walkWord_nonzero_iff G p e).2 ?_⟩
    rwa [he]
theorem cycleWordOfWalk_length {u : G.Vertex} (p : G.toSimpleGraph.Walk u u)
    (hp : p.IsCycle) : BoundaryDecay.Cycle.length (cycleWordOfWalk G p hp) = p.length := by
  have hc := congrArg Finset.card (walkWord_edge_image G p)
  rw [Finset.card_image_of_injective _ (physicalPair_injective G),
    List.toFinset_card_of_nodup hp.1.1.edges_nodup,
    SimpleGraph.Walk.length_edges] at hc
  change G.wordLength (walkWord G p) = p.length
  simpa [PhysicalGraph.wordLength] using hc
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016
structure FiniteMultiGraph where
  vertexCount : ℕ
  edgeCount : ℕ
  src : Fin edgeCount → Fin vertexCount
  dst : Fin edgeCount → Fin vertexCount
namespace FiniteMultiGraph
abbrev Vertex (G : FiniteMultiGraph) := Fin G.vertexCount
abbrev Edge (G : FiniteMultiGraph) := Fin G.edgeCount
abbrev EdgeWord (G : FiniteMultiGraph) := G.Edge → F₂
abbrev Demand (G : FiniteMultiGraph) := G.Vertex → F₂
def boundary (G : FiniteMultiGraph) : G.EdgeWord →ₗ[F₂] G.Demand where
  toFun x v := ∑ e,
    ((if G.src e = v then x e else 0) +
     (if G.dst e = v then x e else 0))
  map_add' x y := by
    funext v
    change (∑ e, ((if G.src e = v then x e + y e else 0) +
      (if G.dst e = v then x e + y e else 0))) = _ + _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hs : G.src e = v <;> by_cases ht : G.dst e = v <;>
      simp [hs, ht] <;> ring
  map_smul' a x := by
    funext v
    change (∑ e, ((if G.src e = v then a * x e else 0) +
      (if G.dst e = v then a * x e else 0))) =
      a * ∑ e, ((if G.src e = v then x e else 0) +
      (if G.dst e = v then x e else 0))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hs : G.src e = v <;> by_cases ht : G.dst e = v <;>
      simp [hs, ht] <;> ring
abbrev CycleSpace (G : FiniteMultiGraph) := LinearMap.ker G.boundary
def cycleRank (G : FiniteMultiGraph) : ℕ :=
  Module.finrank F₂ G.CycleSpace
def boundaryRank (G : FiniteMultiGraph) : ℕ :=
  Module.finrank F₂ (LinearMap.range G.boundary)
theorem cycleRank_add_boundaryRank (G : FiniteMultiGraph) :
    G.cycleRank + G.boundaryRank = G.edgeCount := by
  have h := G.boundary.finrank_range_add_finrank_ker
  have he : Module.finrank F₂ (G.Edge → F₂) = G.edgeCount := by simp
  simpa [cycleRank, boundaryRank, EdgeWord, he, add_comm] using h
noncomputable instance cycleSpaceFintype (G : FiniteMultiGraph) :
    Fintype G.CycleSpace := Fintype.ofFinite _
@[simp] theorem cycleSpace_card (G : FiniteMultiGraph) :
    Fintype.card G.CycleSpace = 2 ^ G.cycleRank := by
  have h := Module.card_eq_pow_finrank (K := F₂) (V := G.CycleSpace)
  simpa [F₂, cycleRank] using h
end FiniteMultiGraph
end Erdos1016
end
end
section
namespace Erdos1016
namespace FiniteMultiGraph
def toSimpleGraph (G : FiniteMultiGraph) : SimpleGraph G.Vertex where
  Adj u v := u ≠ v ∧ ∃ e : G.Edge,
    (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)
  symm := by
    constructor
    intro u v h
    rcases h with ⟨hne, e, h | h⟩
    · exact ⟨hne.symm, e, Or.inr h⟩
    · exact ⟨hne.symm, e, Or.inl h⟩
  loopless := by
    constructor
    intro v h
    exact h.1 rfl
abbrev ConnectedComponent (G : FiniteMultiGraph) := G.toSimpleGraph.ConnectedComponent
def componentOf (G : FiniteMultiGraph) (v : G.Vertex) : G.ConnectedComponent :=
  G.toSimpleGraph.connectedComponentMk v
theorem componentOf_src_eq_dst (G : FiniteMultiGraph) (e : G.Edge) :
    G.componentOf (G.src e) = G.componentOf (G.dst e) := by
  by_cases h : G.src e = G.dst e
  · simpa [h]
  apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
  exact ⟨h, e, Or.inl ⟨rfl, rfl⟩⟩
noncomputable instance connectedComponentFintype (G : FiniteMultiGraph) :
    Fintype G.ConnectedComponent := Fintype.ofFinite _
noncomputable def componentCount (G : FiniteMultiGraph) : ℕ :=
  Fintype.card G.ConnectedComponent
theorem euler_of_boundaryRank_add_componentCount
    (G : FiniteMultiGraph)
    (h : G.boundaryRank + G.componentCount = G.vertexCount) :
    G.cycleRank + G.vertexCount = G.edgeCount + G.componentCount := by
  have hnull := G.cycleRank_add_boundaryRank
  omega
end FiniteMultiGraph
end Erdos1016
end
section
namespace Erdos1016
namespace FiniteMultiGraph
noncomputable section
abbrev ComponentVertex (G : FiniteMultiGraph) (c : G.ConnectedComponent) :=
  {v : G.Vertex // G.componentOf v = c}
noncomputable instance componentVertexFintype (G : FiniteMultiGraph)
    (c : G.ConnectedComponent) : Fintype (G.ComponentVertex c) :=
  Fintype.ofFinite _
noncomputable def componentDemandSum (G : FiniteMultiGraph) (y : G.Demand)
    (c : G.ConnectedComponent) : F₂ := by
  classical
  exact ∑ v : G.ComponentVertex c, y v.1
def ComponentEven (G : FiniteMultiGraph) (y : G.Demand) : Prop :=
  ∀ c, G.componentDemandSum y c = 0
private theorem endpoint_component_sum (G : FiniteMultiGraph) (x : G.EdgeWord)
    (c : G.ConnectedComponent) (e : G.Edge) (source : Bool)
    [Decidable (G.componentOf (if source then G.src e else G.dst e) = c)] :
    (∑ v : G.ComponentVertex c,
      if (if source then G.src e else G.dst e) = v.1 then x e else 0) =
      (if G.componentOf (if source then G.src e else G.dst e) = c then x e else 0) := by
  classical
  by_cases h : G.componentOf (if source then G.src e else G.dst e) = c
  · let a : G.ComponentVertex c := ⟨(if source then G.src e else G.dst e), h⟩
    have hiff (v : G.ComponentVertex c) :
        ((if source then G.src e else G.dst e) = v.1) ↔ a = v := by
      constructor
      · intro hv
        apply Subtype.ext
        exact hv
      · intro hv
        exact congrArg Subtype.val hv
    simp_rw [hiff]
    simp [h]
  · simp [h]
    apply Finset.sum_eq_zero
    intro v hv
    have hne : (if source then G.src e else G.dst e) ≠ v.1 := by
      intro heq
      apply h
      rw [heq]
      exact v.2
    simp [hne]
theorem boundary_componentDemandSum (G : FiniteMultiGraph) (x : G.EdgeWord)
    (c : G.ConnectedComponent) :
    G.componentDemandSum (G.boundary x) c = 0 := by
  classical
  change (∑ v : G.ComponentVertex c,
    ∑ e : G.Edge, ((if G.src e = v.1 then x e else 0) +
      (if G.dst e = v.1 then x e else 0))) = 0
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib]
  have hs (e : G.Edge) :
      (∑ v : G.ComponentVertex c,
        if G.src e = v.1 then x e else 0) =
      (if G.componentOf (G.src e) = c then x e else 0) := by
    simpa using endpoint_component_sum G x c e true
  have ht (e : G.Edge) :
      (∑ v : G.ComponentVertex c,
        if G.dst e = v.1 then x e else 0) =
      (if G.componentOf (G.dst e) = c then x e else 0) := by
    simpa using endpoint_component_sum G x c e false
  simp_rw [hs, ht]
  have hcomp (e : G.Edge) : G.componentOf (G.dst e) = G.componentOf (G.src e) :=
    (G.componentOf_src_eq_dst e).symm
  simp_rw [hcomp]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro e he
  by_cases h : G.componentOf (G.src e) = c
  · simp [h]
  · simp [h]
def vertexUnit (G : FiniteMultiGraph) (v : G.Vertex) : G.Demand :=
  Pi.single v 1
noncomputable def edgeForAdj (G : FiniteMultiGraph) {u v : G.Vertex}
    (h : G.toSimpleGraph.Adj u v) : G.Edge := Classical.choose h.2
theorem edgeForAdj_endpoints (G : FiniteMultiGraph) {u v : G.Vertex}
    (h : G.toSimpleGraph.Adj u v) :
    (G.src (G.edgeForAdj h) = u ∧ G.dst (G.edgeForAdj h) = v) ∨
    (G.src (G.edgeForAdj h) = v ∧ G.dst (G.edgeForAdj h) = u) :=
  Classical.choose_spec h.2
theorem boundary_singleEdge (G : FiniteMultiGraph) (e : G.Edge) :
    G.boundary (Pi.single e 1) =
      G.vertexUnit (G.src e) + G.vertexUnit (G.dst e) := by
  classical
  ext v
  change (∑ f : G.Edge,
      ((if G.src f = v then (Pi.single e 1) f else 0) +
       (if G.dst f = v then (Pi.single e 1) f else 0))) = _
  simp only [Pi.single_apply]
  rw [Finset.sum_add_distrib]
  change (∑ f : G.Edge,
      if G.src f = v then if f = e then 1 else 0 else 0) +
    (∑ f : G.Edge, if G.dst f = v then if f = e then 1 else 0 else 0) = _
  rw [Finset.sum_eq_single e, Finset.sum_eq_single e]
  · simp [vertexUnit, Pi.single_apply, eq_comm]
  · intro f hf hfe
    simp [hfe]
  · simp
  · intro f hf hfe
    simp [hfe]
  · simp
theorem vertexUnit_add_self (G : FiniteMultiGraph) (v : G.Vertex) :
    G.vertexUnit v + G.vertexUnit v = 0 := by
  ext z
  by_cases h : z = v
  · subst z
    change G.vertexUnit v v + G.vertexUnit v v = (0 : F₂)
    simp only [vertexUnit, Pi.single_apply, if_true]
    have htwo : (1 : F₂) + 1 = 0 := by decide
    exact htwo
  · simp [vertexUnit, Pi.single_apply, h]
noncomputable def walkWord (G : FiniteMultiGraph) {u v : G.Vertex} :
    G.toSimpleGraph.Walk u v → G.EdgeWord
  | .nil => 0
  | .cons h p => Pi.single (G.edgeForAdj h) 1 + G.walkWord p
theorem boundary_walkWord (G : FiniteMultiGraph) {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) :
    G.boundary (G.walkWord p) = G.vertexUnit u + G.vertexUnit v := by
  induction p with
  | nil =>
      simp only [walkWord, LinearMap.map_zero]
      change 0 = G.vertexUnit _ + G.vertexUnit _
      exact (G.vertexUnit_add_self _).symm
  | @cons a b c h p ih =>
      rw [walkWord, G.boundary.map_add, G.boundary_singleEdge, ih]
      rcases G.edgeForAdj_endpoints h with hh | hh
      · rw [hh.1, hh.2]
        calc
          G.vertexUnit a + G.vertexUnit b + (G.vertexUnit b + G.vertexUnit c) =
              G.vertexUnit a + (G.vertexUnit b + G.vertexUnit b) + G.vertexUnit c := by abel
          _ = G.vertexUnit a + G.vertexUnit c := by rw [G.vertexUnit_add_self b]; simp
      · rw [hh.1, hh.2]
        calc
          G.vertexUnit b + G.vertexUnit a + (G.vertexUnit b + G.vertexUnit c) =
              G.vertexUnit a + (G.vertexUnit b + G.vertexUnit b) + G.vertexUnit c := by abel
          _ = G.vertexUnit a + G.vertexUnit c := by rw [G.vertexUnit_add_self b]; simp
theorem boundary_pair_mem_range_of_component_eq (G : FiniteMultiGraph)
    (u v : G.Vertex) (h : G.componentOf u = G.componentOf v) :
    G.vertexUnit u + G.vertexUnit v ∈ LinearMap.range G.boundary := by
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact h
  refine ⟨G.walkWord p, ?_⟩
  exact G.boundary_walkWord p
def componentRoot (G : FiniteMultiGraph) (c : G.ConnectedComponent) : G.Vertex := c.out
@[simp] theorem componentOf_root (G : FiniteMultiGraph) (c : G.ConnectedComponent) :
    G.componentOf (G.componentRoot c) = c := c.out_eq
noncomputable def componentPairDemand (G : FiniteMultiGraph) (y : G.Demand)
    (c : G.ConnectedComponent) : G.Demand := by
  classical
  exact ∑ v : G.ComponentVertex c,
    y v.1 • (G.vertexUnit (G.componentRoot c) + G.vertexUnit v.1)
theorem componentPairDemand_mem_range (G : FiniteMultiGraph) (y : G.Demand)
    (c : G.ConnectedComponent) :
    G.componentPairDemand y c ∈ LinearMap.range G.boundary := by
  classical
  unfold componentPairDemand
  apply Submodule.sum_mem
  intro v hv
  apply Submodule.smul_mem
  exact G.boundary_pair_mem_range_of_component_eq (G.componentRoot c) v.1
    ((G.componentOf_root c).trans v.2.symm)
private theorem componentVertex_single_sum (G : FiniteMultiGraph) (y : G.Demand)
    (c : G.ConnectedComponent) (z : G.Vertex)
    [Decidable (G.componentOf z = c)] :
    (∑ v : G.ComponentVertex c, y v.1 * (if v.1 = z then (1 : F₂) else 0)) =
      (if G.componentOf z = c then y z else 0) := by
  classical
  by_cases hz : G.componentOf z = c
  · let w : G.ComponentVertex c := ⟨z, hz⟩
    rw [Finset.sum_eq_single w]
    · rw [if_pos hz]
      simp [w]
    · intro v hv hne
      have hvz : v.1 ≠ z := by
        intro hEq
        apply hne
        apply Subtype.ext
        exact hEq
      simp [hvz]
    · simp [hz]
  · rw [if_neg hz]
    apply Finset.sum_eq_zero
    intro v hv
    have hvz : v.1 ≠ z := by
      intro hEq
      apply hz
      rw [← hEq]
      exact v.2
    simp [hvz]
theorem componentPairDemand_eq_restrict (G : FiniteMultiGraph) (y : G.Demand)
    (c : G.ConnectedComponent) (hEven : G.componentDemandSum y c = 0)
    [DecidableEq G.ConnectedComponent] :
    G.componentPairDemand y c = fun z =>
      if G.componentOf z = c then y z else 0 := by
  classical
  ext z
  unfold componentPairDemand
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  have hsum : (∑ v : G.ComponentVertex c, y v.1) = G.componentDemandSum y c := rfl
  rw [hsum, hEven]
  have hsingle := G.componentVertex_single_sum y c z
  have hsingle' :
      (∑ v : G.ComponentVertex c, y v.1 * G.vertexUnit v.1 z) =
        (if G.componentOf z = c then y z else 0) := by
    have hsingleFlip :
        (∑ v : G.ComponentVertex c, y v.1 *
          (if z = v.1 then (1 : F₂) else 0)) =
        (∑ v : G.ComponentVertex c, y v.1 *
          (if v.1 = z then (1 : F₂) else 0)) := by
      apply Finset.sum_congr rfl
      intro v hv
      by_cases h : z = v.1
      · simp [h]
      · have h' : v.1 ≠ z := fun hEq => h hEq.symm
        simp [h, h']
    calc
      _ = ∑ v : G.ComponentVertex c, y v.1 *
          (if z = v.1 then (1 : F₂) else 0) := by
        simp [vertexUnit, Pi.single_apply]
      _ = ∑ v : G.ComponentVertex c, y v.1 *
          (if v.1 = z then (1 : F₂) else 0) := hsingleFlip
      _ = _ := hsingle
  rw [hsingle']
  simp [vertexUnit]
noncomputable def totalComponentPairDemand (G : FiniteMultiGraph) (y : G.Demand) :
    G.Demand := by
  classical
  exact ∑ c : G.ConnectedComponent, G.componentPairDemand y c
theorem totalComponentPairDemand_mem_range (G : FiniteMultiGraph) (y : G.Demand) :
    G.totalComponentPairDemand y ∈ LinearMap.range G.boundary := by
  classical
  unfold totalComponentPairDemand
  apply Submodule.sum_mem
  intro c hc
  exact G.componentPairDemand_mem_range y c
theorem totalComponentPairDemand_eq_of_componentEven (G : FiniteMultiGraph)
    (y : G.Demand) (hy : G.ComponentEven y) :
    G.totalComponentPairDemand y = y := by
  classical
  ext z
  unfold totalComponentPairDemand
  simp only [Finset.sum_apply]
  simp_rw [G.componentPairDemand_eq_restrict y _ (hy _)]
  simp
theorem componentEven_mem_range (G : FiniteMultiGraph) (y : G.Demand)
    (hy : G.ComponentEven y) :
    y ∈ LinearMap.range G.boundary := by
  classical
  rw [← G.totalComponentPairDemand_eq_of_componentEven y hy]
  exact G.totalComponentPairDemand_mem_range y
private theorem componentDemandSum_rootUnit (G : FiniteMultiGraph)
    (c d : G.ConnectedComponent) [DecidableEq G.ConnectedComponent] :
    G.componentDemandSum (G.vertexUnit (G.componentRoot c)) d =
      if c = d then 1 else 0 := by
  classical
  unfold componentDemandSum
  simp only [vertexUnit, Pi.single_apply]
  by_cases hcd : c = d
  · subst d
    let w : G.ComponentVertex c := ⟨G.componentRoot c, G.componentOf_root c⟩
    rw [Finset.sum_eq_single w]
    · simp [w]
    · intro v hv hne
      have hvne : v.1 ≠ G.componentRoot c := by
        intro heq
        apply hne
        apply Subtype.ext
        exact heq
      simp [hvne]
    · simp
  · rw [if_neg hcd]
    apply Finset.sum_eq_zero
    intro v hv
    have hvne : v.1 ≠ G.componentRoot c := by
      intro heq
      apply hcd
      calc
        c = G.componentOf (G.componentRoot c) := (G.componentOf_root c).symm
        _ = G.componentOf v.1 := by rw [heq]
        _ = d := v.2
    simp [hvne]
def componentTotalMap (G : FiniteMultiGraph) :
    G.Demand →ₗ[F₂] (G.ConnectedComponent → F₂) where
  toFun y c := G.componentDemandSum y c
  map_add' y z := by
    funext c
    simp [componentDemandSum, Finset.sum_add_distrib]
  map_smul' a y := by
    funext c
    simp [componentDemandSum, Finset.mul_sum]
theorem componentTotalMap_vertexUnit_root (G : FiniteMultiGraph)
    (c : G.ConnectedComponent) [DecidableEq G.ConnectedComponent] :
    G.componentTotalMap (G.vertexUnit (G.componentRoot c)) = Pi.single c 1 := by
  classical
  ext d
  rw [Pi.single_apply]
  simp [componentTotalMap, componentDemandSum_rootUnit, Pi.single_apply, eq_comm]
theorem componentTotalMap_surjective (G : FiniteMultiGraph)
    : Function.Surjective G.componentTotalMap := by
  classical
  intro f
  let y : G.Demand := ∑ c : G.ConnectedComponent, f c • G.vertexUnit (G.componentRoot c)
  refine ⟨y, ?_⟩
  calc
    G.componentTotalMap y =
        ∑ c : G.ConnectedComponent,
          f c • G.componentTotalMap (G.vertexUnit (G.componentRoot c)) := by
            simp [y]
    _ = ∑ c : G.ConnectedComponent, f c • Pi.single c 1 := by
          simp [G.componentTotalMap_vertexUnit_root]
    _ = f := by
          ext c
          simp [Pi.single_apply]
theorem range_boundary_eq_ker_componentTotalMap (G : FiniteMultiGraph)
    :
    LinearMap.range G.boundary = LinearMap.ker G.componentTotalMap := by
  classical
  ext y
  constructor
  · intro hy
    rcases hy with ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    funext c
    exact G.boundary_componentDemandSum x c
  · intro hy
    rw [LinearMap.mem_ker] at hy
    apply G.componentEven_mem_range y
    intro c
    exact congrFun hy c
theorem boundaryRank_add_componentCount_eq_vertexCount (G : FiniteMultiGraph)
    :
    G.boundaryRank + G.componentCount = G.vertexCount := by
  classical
  have hnull := G.componentTotalMap.finrank_range_add_finrank_ker
  have hsurj := G.componentTotalMap_surjective
  have htop : LinearMap.range G.componentTotalMap = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrange : Module.finrank F₂ (LinearMap.range G.componentTotalMap) =
      G.componentCount := by
    rw [htop]
    simp [componentCount, Module.finrank_fintype_fun_eq_card]
  have hker : Module.finrank F₂ (LinearMap.ker G.componentTotalMap) =
      G.boundaryRank := by
    rw [← G.range_boundary_eq_ker_componentTotalMap]
    rfl
  have hdom : Module.finrank F₂ G.Demand = G.vertexCount := by
    simp [Demand]
  rw [hrange, hker, hdom] at hnull
  omega
theorem euler_formula (G : FiniteMultiGraph) :
    G.cycleRank + G.vertexCount = G.edgeCount + G.componentCount := by
  classical
  apply G.euler_of_boundaryRank_add_componentCount
  exact G.boundaryRank_add_componentCount_eq_vertexCount
end
end FiniteMultiGraph
end Erdos1016
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.FiniteMultiGraph
def selectedGraph (G : FiniteMultiGraph) (x : G.EdgeWord) : SimpleGraph G.Vertex where
  Adj u v := u ≠ v ∧ ∃ e, x e ≠ 0 ∧
    ((G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u))
  symm := by
    constructor
    rintro u v ⟨hne, e, he, h | h⟩
    · exact ⟨hne.symm, e, he, Or.inr h⟩
    · exact ⟨hne.symm, e, he, Or.inl h⟩
  loopless := by constructor; rintro v ⟨h, _⟩; exact h rfl
def selectedDegree (G : FiniteMultiGraph) (x : G.EdgeWord) (v : G.Vertex) : ℕ := by
  classical
  let S := Finset.univ.filter fun e : G.Edge => x e ≠ 0
  exact (S.filter fun e => G.src e = v).card + (S.filter fun e => G.dst e = v).card
def degree (G : FiniteMultiGraph) (v : G.Vertex) : ℕ :=
  selectedDegree G (fun _ => 1) v
def IsForestWord (G : FiniteMultiGraph) (x : G.EdgeWord) : Prop :=
  (∀ e, x e ≠ 0 → G.src e ≠ G.dst e) ∧
  (∀ e f, x e ≠ 0 → x f ≠ 0 →
    ((G.src e = G.src f ∧ G.dst e = G.dst f) ∨
     (G.src e = G.dst f ∧ G.dst e = G.src f)) → e = f) ∧
  (G.selectedGraph x).IsAcyclic
def IsLinearForestWord (G : FiniteMultiGraph) (x : G.EdgeWord) : Prop :=
  G.IsForestWord x ∧ ∀ v, G.selectedDegree x v ≤ 2
def internalEdges (G : FiniteMultiGraph) (U : Finset G.Vertex) : Finset G.Edge := by
  classical
  exact Finset.univ.filter fun e => G.src e ∈ U ∧ G.dst e ∈ U
def cutEdges (G : FiniteMultiGraph) (U : Finset G.Vertex) : Finset G.Edge := by
  classical
  exact Finset.univ.filter fun e =>
    (G.src e ∈ U ∧ G.dst e ∉ U) ∨ (G.src e ∉ U ∧ G.dst e ∈ U)
def restrictEdges (G : FiniteMultiGraph) (E : Finset G.Edge) (x : G.EdgeWord) :
    G.EdgeWord := fun e => if e ∈ E then x e else 0
def regionForestProbability (G : FiniteMultiGraph) (U : Finset G.Vertex) : ℝ := by
  classical
  exact ((Finset.univ.filter fun x : G.CycleSpace =>
    G.IsForestWord (G.restrictEdges (G.internalEdges U) x.1)).card : ℝ) /
      (2 : ℝ) ^ G.cycleRank
@[simp] theorem selectedGraph_zero (G : FiniteMultiGraph) :
    G.selectedGraph 0 = ⊥ := by
  ext u v
  simp [selectedGraph]
@[simp] theorem selectedDegree_zero (G : FiniteMultiGraph) (v : G.Vertex) :
    G.selectedDegree 0 v = 0 := by
  simp [selectedDegree]
theorem IsForestWord.mono {G : FiniteMultiGraph} {x y : G.EdgeWord}
    (hx : G.IsForestWord x) (hsub : ∀ e, y e ≠ 0 → x e ≠ 0) :
    G.IsForestWord y := by
  refine ⟨fun e he => hx.1 e (hsub e he), ?_, ?_⟩
  · intro e f he hf h
    exact hx.2.1 e f (hsub e he) (hsub f hf) h
  · let f : G.selectedGraph y →g G.selectedGraph x := {
      toFun := id
      map_rel' := by
        rintro u v ⟨huv, e, he, h⟩
        exact ⟨huv, e, hsub e he, h⟩ }
    intro v p hp
    exact hx.2.2 (p.map f)
      ((SimpleGraph.Walk.map_isCycle_iff_of_injective (by intro a b h; exact h)).2 hp)
theorem IsForestWord.restrictEdges {G : FiniteMultiGraph} {x : G.EdgeWord}
    (hx : G.IsForestWord x) (E : Finset G.Edge) :
    G.IsForestWord (G.restrictEdges E x) := by
  apply hx.mono
  intro e he
  by_cases hm : e ∈ E
  · simpa [FiniteMultiGraph.restrictEdges, hm] using he
  · simp [FiniteMultiGraph.restrictEdges, hm] at he
theorem sum_selectedDegree (G : FiniteMultiGraph) (x : G.EdgeWord) :
    (∑ v, G.selectedDegree x v) =
      2 * (Finset.univ.filter fun e : G.Edge => x e ≠ 0).card := by
  classical
  let S := Finset.univ.filter fun e : G.Edge => x e ≠ 0
  have hs : (∑ v : G.Vertex, (S.filter fun e => G.src e = v).card) = S.card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  have hd : (∑ v : G.Vertex, (S.filter fun e => G.dst e = v).card) = S.card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  change (∑ v, ((S.filter fun e => G.src e = v).card +
    (S.filter fun e => G.dst e = v).card)) = 2 * S.card
  rw [Finset.sum_add_distrib, hs, hd]
  omega
theorem sum_degree (G : FiniteMultiGraph) : (∑ v, G.degree v) = 2 * G.edgeCount := by
  simpa [degree] using G.sum_selectedDegree (fun _ => 1)
@[simp] theorem selectedGraph_one (G : FiniteMultiGraph) :
    G.selectedGraph (fun _ => 1) = G.toSimpleGraph := by
  ext u v
  simp [selectedGraph, toSimpleGraph]
end Erdos1016.FiniteMultiGraph
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.FiniteMultiGraph
local instance regionDegreeDecidable (p : Prop) : Decidable p := Classical.propDecidable p
theorem selectedDegree_eq_sum_endpoints (G : FiniteMultiGraph) (x : G.EdgeWord) (v : G.Vertex) :
    G.selectedDegree x v = ∑ e, if x e ≠ 0 then
      (if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0) else 0 := by
  unfold selectedDegree
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hx : x e = 0 <;> by_cases hs : G.src e = v <;> by_cases ht : G.dst e = v <;>
    simp [hx, hs, ht]
theorem sum_region_selectedDegree (G : FiniteMultiGraph) (x : G.EdgeWord) (U : Finset G.Vertex) :
    (∑ v ∈ U, G.selectedDegree x v) =
      2 * ((G.internalEdges U).filter fun e => x e ≠ 0).card +
        ((G.cutEdges U).filter fun e => x e ≠ 0).card := by
  classical
  simp_rw [G.selectedDegree_eq_sum_endpoints]
  rw [Finset.sum_comm]
  have hpoint (e : G.Edge) :
      (∑ v ∈ U, if x e ≠ 0 then
        (if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0) else 0) =
      (if e ∈ G.internalEdges U ∧ x e ≠ 0 then (2 : ℕ) else 0) +
        (if e ∈ G.cutEdges U ∧ x e ≠ 0 then 1 else 0) := by
    by_cases hx : x e = 0
    · simp [hx]
    · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.sum_const_zero]
      by_cases hs : G.src e ∈ U <;> by_cases ht : G.dst e ∈ U <;>
        simp [internalEdges, cutEdges, hs, ht, hx]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib]
  have hint : (∑ e : G.Edge, if e ∈ G.internalEdges U ∧ x e ≠ 0 then (2 : ℕ) else 0) =
      2 * ((G.internalEdges U).filter fun e => x e ≠ 0).card := by
    have hf : Finset.univ.filter (fun e : G.Edge => e ∈ G.internalEdges U ∧ x e ≠ 0) =
        (G.internalEdges U).filter fun e => x e ≠ 0 := by ext e; simp
    rw [← Finset.sum_filter, hf]
    simp [Nat.mul_comm]
  have hcut : (∑ e : G.Edge, if e ∈ G.cutEdges U ∧ x e ≠ 0 then (1 : ℕ) else 0) =
      ((G.cutEdges U).filter fun e => x e ≠ 0).card := by
    have hf : Finset.univ.filter (fun e : G.Edge => e ∈ G.cutEdges U ∧ x e ≠ 0) =
        (G.cutEdges U).filter fun e => x e ≠ 0 := by ext e; simp
    rw [← Finset.sum_filter, hf]
    simp
  rw [hint, hcut]
theorem sum_region_degree (G : FiniteMultiGraph) (U : Finset G.Vertex) :
    (∑ v ∈ U, G.degree v) = 2 * (G.internalEdges U).card + (G.cutEdges U).card := by
  simpa [degree] using
    G.sum_region_selectedDegree (fun _ => 1) U
theorem selected_internal_card_eq_of_two_regular (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (x : G.EdgeWord) (hx : ∀ v ∈ U, G.selectedDegree x v = 2)
    (hsupport : ∀ e, e ∉ G.internalEdges U → x e = 0) :
    ((G.internalEdges U).filter fun e => x e ≠ 0).card = U.card := by
  have hzero : ((G.cutEdges U).filter fun e => x e ≠ 0) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hcut := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    have hne := (Finset.mem_filter.mp he).2
    apply hne (hsupport e ?_)
    simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hsum := G.sum_region_selectedDegree x U
  rw [hzero, Finset.card_empty, add_zero] at hsum
  have hleft : (∑ v ∈ U, G.selectedDegree x v) = 2 * U.card := by
    rw [Finset.sum_congr rfl (fun v hv => hx v hv)]
    simp [Nat.mul_comm]
  rw [hleft] at hsum
  omega
theorem support_card_eq_of_two_regular (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (x : G.EdgeWord) (hx : ∀ v ∈ U, G.selectedDegree x v = 2)
    (hsupport : ∀ e, e ∉ G.internalEdges U → x e = 0) :
    (Finset.univ.filter fun e => x e ≠ 0).card = U.card := by
  have hset : (G.internalEdges U).filter (fun e => x e ≠ 0) =
      Finset.univ.filter (fun e => x e ≠ 0) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact And.right
    · intro he
      exact ⟨Classical.byContradiction (fun hn => he (hsupport e hn)), he⟩
  rw [← hset]
  exact G.selected_internal_card_eq_of_two_regular U x hx hsupport
theorem internalEdges_card_ge_of_two_regular (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (x : G.EdgeWord) (hx : ∀ v ∈ U, G.selectedDegree x v = 2)
    (hsupport : ∀ e, e ∉ G.internalEdges U → x e = 0) :
    U.card ≤ (G.internalEdges U).card := by
  rw [← G.selected_internal_card_eq_of_two_regular U x hx hsupport]
  exact Finset.card_filter_le _ _
theorem cutEdges_card_le_of_two_regular (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (x : G.EdgeWord) (hx : ∀ v ∈ U, G.selectedDegree x v = 2)
    (hsupport : ∀ e, e ∉ G.internalEdges U → x e = 0)
    (hdegree : ∀ v ∈ U, G.degree v ≤ 3) : (G.cutEdges U).card ≤ U.card := by
  have hin := G.internalEdges_card_ge_of_two_regular U x hx hsupport
  have hsum := G.sum_region_degree U
  have hbound : (∑ v ∈ U, G.degree v) ≤ 3 * U.card := by
    calc
      _ ≤ ∑ _v ∈ U, 3 := Finset.sum_le_sum hdegree
      _ = _ := by simp [Nat.mul_comm]
  omega
end Erdos1016.FiniteMultiGraph
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.FiniteMultiGraph
variable (G : FiniteMultiGraph)
def IsCycleWord (x : G.EdgeWord) : Prop :=
  x ≠ 0 ∧ (∀ v, G.selectedDegree x v = 0 ∨ G.selectedDegree x v = 2) ∧
  ∀ u v, 0 < G.selectedDegree x u → 0 < G.selectedDegree x v →
    (G.selectedGraph x).Reachable u v
def wordLength (x : G.EdgeWord) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : G.Edge => x e ≠ 0).card
variable {G}
theorem f2_eq_zero_or_one (a : F₂) : a = 0 ∨ a = 1 := by
  revert a
  decide
theorem boundary_apply_eq_selectedDegree (x : G.EdgeWord) (v : G.Vertex) :
    G.boundary x v = ((G.selectedDegree x v : ℕ) : F₂) := by
  classical
  rw [G.selectedDegree_eq_sum_endpoints x v, Nat.cast_sum]
  show (∑ e, ((if G.src e = v then x e else 0) + (if G.dst e = v then x e else 0))) = _
  apply Finset.sum_congr rfl
  intro e _
  rcases f2_eq_zero_or_one (x e) with hx | hx <;> by_cases hs : G.src e = v <;>
    by_cases ht : G.dst e = v <;> (simp [hx, hs, ht]; try rfl)
theorem selectedDegree_src_pos {x : G.EdgeWord} {f : G.Edge} (hf : x f ≠ 0) :
    0 < G.selectedDegree x (G.src f) := by
  classical
  rw [G.selectedDegree_eq_sum_endpoints]
  refine Nat.lt_of_lt_of_le ?_
    (Finset.single_le_sum (fun e _ => Nat.zero_le _) (Finset.mem_univ f))
  rw [if_pos hf, if_pos rfl]
  omega
theorem selectedDegree_dst_pos {x : G.EdgeWord} {f : G.Edge} (hf : x f ≠ 0) :
    0 < G.selectedDegree x (G.dst f) := by
  classical
  rw [G.selectedDegree_eq_sum_endpoints]
  refine Nat.lt_of_lt_of_le ?_
    (Finset.single_le_sum (fun e _ => Nat.zero_le _) (Finset.mem_univ f))
  rw [if_pos hf, if_pos rfl]
  omega
theorem IsCycleWord.boundary_eq_zero {x : G.EdgeWord} (hx : G.IsCycleWord x) :
    G.boundary x = 0 := by
  funext v
  rw [boundary_apply_eq_selectedDegree]
  rcases hx.2.1 v with h | h <;> rw [h] <;> rfl
instance : Finite {x : G.EdgeWord // G.IsCycleWord x} := Subtype.finite
end Erdos1016.FiniteMultiGraph
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.BoundaryDecay
open BoundaryTrace
local instance networkPhysicalDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {V E : Type*} [Fintype V] [Fintype E]
def SimpleNetwork (N : Network V E) : Prop :=
  ∀ e f, ((N.src e = N.src f ∧ N.dst e = N.dst f) ∨
    (N.src e = N.dst f ∧ N.dst e = N.src f)) → e = f
def physicalize (N : Network V E) (hs : SimpleNetwork N) : PhysicalGraph where
  vertexCount := Fintype.card V
  edgeCount := Fintype.card E
  src e := Fintype.equivFin V (N.src ((Fintype.equivFin E).symm e))
  dst e := Fintype.equivFin V (N.dst ((Fintype.equivFin E).symm e))
  noLoops e h := N.noLoops _ ((Fintype.equivFin V).injective h)
  simple e f h := by
    apply (Fintype.equivFin E).symm.injective
    apply hs
    rcases h with h | h
    · exact Or.inl ⟨(Fintype.equivFin V).injective h.1,
        (Fintype.equivFin V).injective h.2⟩
    · exact Or.inr ⟨(Fintype.equivFin V).injective h.1,
        (Fintype.equivFin V).injective h.2⟩
def physicalReindex (N : Network V E) (hs : SimpleNetwork N) :
    Network.Reindex N (physicalize N hs).traceNetwork where
  vertices := Fintype.equivFin V
  edges := Fintype.equivFin E
  endpoints := by
    intro e; left
    dsimp [physicalize, PhysicalGraph.traceNetwork]
    exact ⟨congrArg (Fintype.equivFin V) (congrArg N.src (Equiv.symm_apply_apply _ e).symm),
      congrArg (Fintype.equivFin V) (congrArg N.dst (Equiv.symm_apply_apply _ e).symm)⟩
def physicalCycleEquiv (N : Network V E) (hs : SimpleNetwork N) :
    N.CycleSpace ≃ (physicalize N hs).CycleSpace :=
  (physicalReindex N hs).cycleEquiv.trans (physicalize N hs).traceCycleEquiv.symm
theorem selected_reindex_adj {V' E' : Type*} [Fintype V'] [Fintype E']
    {N : Network V E} {N' : Network V' E'} (r : Network.Reindex N N')
    (x : N.Word) (u v : V) :
    (N'.selectedGraph (r.wordEquiv x)).Adj (r.vertices u) (r.vertices v) ↔
      (N.selectedGraph x).Adj u v := by
  constructor
  · rintro ⟨f, hxf, hends⟩
    let e := r.edges.symm f
    have hef : r.edges e = f := r.edges.apply_symm_apply f
    have hxe : x e ≠ 0 := by exact hxf
    have he := r.endpoints e
    rw [hef] at he
    refine ⟨e, hxe, ?_⟩
    rcases he with he | he <;> rcases hends with hends | hends
    · exact Or.inl ⟨r.vertices.injective (he.1.trans hends.1),
        r.vertices.injective (he.2.trans hends.2)⟩
    · exact Or.inr ⟨r.vertices.injective (he.1.trans hends.1),
        r.vertices.injective (he.2.trans hends.2)⟩
    · exact Or.inr ⟨r.vertices.injective (he.1.trans hends.2),
        r.vertices.injective (he.2.trans hends.1)⟩
    · exact Or.inl ⟨r.vertices.injective (he.1.trans hends.2),
        r.vertices.injective (he.2.trans hends.1)⟩
  · rintro ⟨e, hxe, hends⟩
    refine ⟨r.edges e, by simpa using hxe, ?_⟩
    rcases r.endpoints e with he | he <;> rcases hends with hends | hends
    · exact Or.inl ⟨he.1.symm.trans (congrArg r.vertices hends.1),
        he.2.symm.trans (congrArg r.vertices hends.2)⟩
    · exact Or.inr ⟨he.1.symm.trans (congrArg r.vertices hends.1),
        he.2.symm.trans (congrArg r.vertices hends.2)⟩
    · exact Or.inr ⟨he.2.symm.trans (congrArg r.vertices hends.2),
        he.1.symm.trans (congrArg r.vertices hends.1)⟩
    · exact Or.inl ⟨he.2.symm.trans (congrArg r.vertices hends.2),
        he.1.symm.trans (congrArg r.vertices hends.1)⟩
theorem acyclic_iff_of_iso {V' : Type*} {J : SimpleGraph V} {J' : SimpleGraph V'}
    (e : J ≃g J') : J.IsAcyclic ↔ J'.IsAcyclic := by
  constructor
  · intro h v p hp
    exact h (p.map e.symm.toHom)
      ((SimpleGraph.Walk.map_isCycle_iff_of_injective e.symm.injective).2 hp)
  · intro h v p hp
    exact h (p.map e.toHom)
      ((SimpleGraph.Walk.map_isCycle_iff_of_injective e.injective).2 hp)
end Erdos1016.BoundaryDecay
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
open scoped BigOperators
local instance operatorDecidable (p : Prop) : Decidable p := Classical.propDecidable p
abbrev Dart (G : PhysicalGraph) := G.Edge × Bool
def tail (G : PhysicalGraph) (d : Dart G) : G.Vertex :=
  if d.2 then G.src d.1 else G.dst d.1
def head (G : PhysicalGraph) (d : Dart G) : G.Vertex :=
  if d.2 then G.dst d.1 else G.src d.1
def reverse (G : PhysicalGraph) (d : Dart G) : Dart G := (d.1, !d.2)
@[simp] theorem reverse_reverse (G : PhysicalGraph) (d : Dart G) :
    reverse G (reverse G d) = d := by cases d with | mk e b => cases b <;> rfl
@[simp] theorem tail_reverse (G : PhysicalGraph) (d : Dart G) :
    tail G (reverse G d) = head G d := by cases d with | mk e b => cases b <;> rfl
@[simp] theorem head_reverse (G : PhysicalGraph) (d : Dart G) :
    head G (reverse G d) = tail G d := by cases d with | mk e b => cases b <;> rfl
def reverseEquiv (G : PhysicalGraph) : Dart G ≃ Dart G where
  toFun := reverse G
  invFun := reverse G
  left_inv := reverse_reverse G
  right_inv := reverse_reverse G
@[simp] theorem card_dart (G : PhysicalGraph) : Fintype.card (Dart G) = 2 * G.edgeCount := by
  simp [Dart, Nat.mul_comm]
def Next (G : PhysicalGraph) (d e : Dart G) : Prop :=
  head G d = tail G e ∧ e ≠ reverse G d
theorem next_reverse (G : PhysicalGraph) (d e : Dart G) :
    Next G d e ↔ Next G (reverse G e) (reverse G d) := by
  simp only [Next, head_reverse, tail_reverse, reverse_reverse]
  constructor
  · rintro ⟨h, hn⟩
    exact ⟨h.symm, Ne.symm hn⟩
  · rintro ⟨h, hn⟩
    exact ⟨h.symm, Ne.symm hn⟩
def matrix {K : Type*} [Semiring K] (G : PhysicalGraph) :
    Matrix (Dart G) (Dart G) K :=
  fun d e => if Next G d e then 1 else 0
section Algebra
variable {K : Type*} [CommRing K]
def outgoing (G : PhysicalGraph) (f : Dart G → K) (v : G.Vertex) : K :=
  ∑ d, if tail G d = v then f d else 0
def step (G : PhysicalGraph) (f : Dart G → K) (d : Dart G) : K :=
  outgoing G f (head G d) - f (reverse G d)
@[simp] theorem outgoing_zero (G : PhysicalGraph) (v : G.Vertex) :
    outgoing G (fun _ => (0 : K)) v = 0 := by simp [outgoing]
theorem outgoing_mul (G : PhysicalGraph) (a : K) (f : Dart G → K) (v : G.Vertex) :
    outgoing G (fun d => a * f d) v = a * outgoing G f v := by
  simp only [outgoing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs <;> simp
theorem outgoing_one (G : PhysicalGraph) (v : G.Vertex) :
    outgoing G (fun _ => (1 : K)) v = (G.degree v : K) := by
  have h := congrArg (fun n : ℕ => (n : K)) (SafeCore.degree_eq_endpoint_sum G v)
  push_cast at h
  rw [h]
  unfold outgoing
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  have hterm :
      (∑ b : Bool, if tail G (e, b) = v then (1 : K) else 0) =
        (if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0) := by
    rw [Fintype.sum_bool]
    simp [tail]
  exact hterm
theorem outgoing_const (G : PhysicalGraph) (a : K) (v : G.Vertex) :
    outgoing G (fun _ => a) v = (G.degree v : K) * a := by
  have h := outgoing_mul G a (fun _ => (1 : K)) v
  simpa only [mul_one, outgoing_one, mul_comm] using h
theorem outgoing_tail (G : PhysicalGraph) (s : G.Vertex → K) (v : G.Vertex) :
    outgoing G (fun d => s (tail G d)) v = (G.degree v : K) * s v := by
  calc
    _ = outgoing G (fun _ => s v) v := by
      unfold outgoing
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : tail G d = v <;> simp [h]
    _ = _ := outgoing_const G (s v) v
theorem step_eq_sum_next (G : PhysicalGraph) (f : Dart G → K) (d : Dart G) :
    step G f d = ∑ e, if Next G d e then f e else 0 := by
  have hsplit : outgoing G f (head G d) =
      (∑ e, if Next G d e then f e else 0) + f (reverse G d) := by
    have hterm (e : Dart G) :
        (if tail G e = head G d then f e else 0) =
        (if Next G d e then f e else 0) +
        (if e = reverse G d then f e else 0) := by
      by_cases he : e = reverse G d
      · subst e
        simp [Next]
      · by_cases ht : tail G e = head G d
        · rw [if_pos ht, if_pos ⟨ht.symm, he⟩, if_neg he]
          simp
        · rw [if_neg ht]
          have hnot : ¬ Next G d e := fun h => ht h.1.symm
          rw [if_neg hnot, if_neg he]
          simp
    unfold outgoing
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp
  unfold step
  rw [hsplit]
  abel
theorem sum_heads (G : PhysicalGraph) (f : G.Vertex → K) :
    (∑ d : Dart G, f (head G d)) = ∑ v, (G.degree v : K) * f v := by
  have hswap : (∑ v : G.Vertex, outgoing G (fun d => f (tail G d)) v) =
      ∑ d : Dart G, f (tail G d) := by
    unfold outgoing
    rw [Finset.sum_comm]
    simp
  simp_rw [outgoing_tail] at hswap
  rw [hswap]
  apply Fintype.sum_equiv (reverseEquiv G)
  intro d
  simp [reverseEquiv]
end Algebra
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Direct
section Packing
variable (J : FiniteMultiGraph)
def verts (C : Finset J.Edge) := C.image J.src ∪ C.image J.dst
def circuit (C : Finset J.Edge) : Prop :=
  C.Nonempty ∧ J.boundary (fun e => if e ∈ C then 1 else 0) = 0 ∧
  (J.selectedGraph (fun e => if e ∈ C then 1 else 0) |>.induce
    (↑(verts J C) : Set J.Vertex)).Connected
def Packing (P : Finset J.Vertex) (L : ℕ) (A : Finset (Finset J.Edge)) : Prop :=
  (∀ C ∈ A, circuit J C ∧ C.card ≤ L ∧ Disjoint (verts J C) P) ∧
  (A : Set (Finset J.Edge)).Pairwise (fun C D => Disjoint (verts J C) (verts J D))
def hit (A : Finset (Finset J.Edge)) (x : J.EdgeWord) : Prop :=
  ∃ C ∈ A, ∀ e ∈ C, x e ≠ 0
def active (U : Submodule F₂ J.EdgeWord) : Finset J.Edge := by
  classical
  exact Finset.univ.filter fun e => ∃ z ∈ U, z e ≠ 0
end Packing
section ShortCircuit
open Finset
theorem shortCircuit (J : FiniteMultiGraph) (x : J.EdgeWord)
    (hx : J.boundary x = 0) (hn : x ≠ 0) :
    ∃ C : Finset J.Edge, circuit J C ∧ C ⊆ univ.filter (fun e => x e ≠ 0) := by
  classical
  let S := univ.filter fun e => x e ≠ 0
  let f (C : Finset J.Edge) : J.EdgeWord := fun e => if e ∈ C then 1 else 0
  let P (C : Finset J.Edge) := C.Nonempty ∧ J.boundary (f C) = 0
  have hs : P S := by
    have he : f S = x := by
      funext e
      have hb : x e = 0 ∨ x e = 1 := by
        generalize x e = a
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hb with h | h <;> simp [f, S, h]
    obtain ⟨e, h⟩ := Function.ne_iff.mp hn
    exact ⟨⟨e, mem_filter.mpr ⟨mem_univ _, h⟩⟩, he.symm ▸ hx⟩
  obtain ⟨C, hC_mem, hC_card⟩ :=
    Finset.exists_min_image (Finset.univ.filter fun C : Finset J.Edge => C ⊆ S ∧ P C)
      Finset.card ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, hs⟩⟩
  obtain ⟨_, hsub, hC⟩ := Finset.mem_filter.mp hC_mem
  have hmin : Minimal P C := ⟨hC, fun D hD hDC => by
    by_contra hnot
    have hss : D ⊂ C := lt_of_le_of_ne hDC (fun h => hnot (h ▸ le_rfl))
    have hDmem : D ∈ Finset.univ.filter (fun E : Finset J.Edge => E ⊆ S ∧ P E) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDC.trans hsub, hD⟩
    exact not_lt_of_ge (hC_card D hDmem) (Finset.card_lt_card hss)⟩
  refine ⟨C, ⟨hC.1, hC.2, ?_⟩, hsub⟩
  obtain ⟨a, ha⟩ := hC.1
  let V : Set J.Vertex := ↑(verts J C)
  let H := (J.selectedGraph (f C)).induce V
  have src {e} (he : e ∈ C) : J.src e ∈ V := mem_union_left _ (mem_image_of_mem _ he)
  have dst {e} (he : e ∈ C) : J.dst e ∈ V := mem_union_right _ (mem_image_of_mem _ he)
  let u : V := ⟨J.src a, src ha⟩
  let R (v : J.Vertex) := ∃ hv : v ∈ V, H.Reachable u ⟨v, hv⟩
  have same (e) (he : e ∈ C) : R (J.src e) ↔ R (J.dst e) := by
    by_cases h : J.src e = J.dst e
    · rw [h]
    have adj : H.Adj ⟨J.src e, src he⟩ ⟨J.dst e, dst he⟩ :=
      ⟨h, e, by simp [f, he], Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨fun ⟨_, p⟩ => ⟨_, p.trans adj.reachable⟩,
      fun ⟨_, p⟩ => ⟨_, p.trans adj.symm.reachable⟩⟩
  let D := C.filter fun e => R (J.src e)
  have hD : P D := by
    refine ⟨⟨a, mem_filter.mpr ⟨ha, src ha, SimpleGraph.Reachable.refl u⟩⟩, ?_⟩
    funext v
    have h : J.boundary (f D) v = J.boundary (if R v then f C else 0) v := by
      change (∑ e, ((if J.src e = v then f D e else 0) +
        (if J.dst e = v then f D e else 0))) = ∑ e,
        ((if J.src e = v then (if R v then f C else 0) e else 0) +
        (if J.dst e = v then (if R v then f C else 0) e else 0))
      refine sum_congr rfl fun e _ => ?_
      by_cases he : e ∈ C
      · by_cases hs : J.src e = v
        · by_cases hv : R v <;> simp [f, D, he, hs, hv]
        by_cases hd : J.dst e = v
        · by_cases hv : R v <;> simp [f, D, he, hs, same e he, hd, hv]
        simp [hs, hd]
      by_cases hv : R v <;> simp [f, D, he, hv]
    split_ifs at h <;> simpa [hC.2] using h
  have all : C ⊆ D := hmin.2 hD (filter_subset _ _)
  have rs (e) (he : e ∈ C) : R (J.src e) := (mem_filter.mp (all he)).2
  refine (SimpleGraph.connected_iff_exists_forall_reachable H).mpr ⟨u, ?_⟩
  rintro ⟨v, hv⟩
  have hr : R v := by
    rcases mem_union.mp hv with h | h <;> obtain ⟨e, he, rfl⟩ := mem_image.mp h
    · exact rs _ he
    · exact (same e he).mp (rs _ he)
  exact hr.choose_spec
end ShortCircuit
section Many
end Many
section Active
open Finset
variable (J : FiniteMultiGraph) (U : Submodule F₂ J.EdgeWord)
end Active
end Erdos1016.Direct
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.PackingCover
variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]
local instance (p : Prop) : Decidable p := Classical.propDecidable p
theorem exists_maximal_disjoint_family (s : Finset ι) (U : ι → Finset V)
    (hne : ∀ i ∈ s, (U i).Nonempty) :
    ∃ F ⊆ s, (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (U i) (U j)) ∧
      ∀ i ∈ s, ((F.biUnion U) ∩ U i).Nonempty := by
  let families := s.powerset.filter fun F =>
    ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (U i) (U j)
  have he : ∅ ∈ families := by simp [families]
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image families Finset.card ⟨∅, he⟩
  have hF' : F ⊆ s ∧ (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (U i) (U j)) := by
    simpa only [families, Finset.mem_filter, Finset.mem_powerset] using hF
  have hsub : F ⊆ s := hF'.1
  have hdisj : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (U i) (U j) :=
    hF'.2
  refine ⟨F, hsub, hdisj, ?_⟩
  intro j hjs
  by_contra hhit
  have hjF : j ∉ F := by
    intro hjF
    obtain ⟨v, hv⟩ := hne j hjs
    exact hhit ⟨v, Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨j, hjF, hv⟩, hv⟩⟩
  have hd (i : ι) (hi : i ∈ F) : Disjoint (U j) (U i) := by
    apply Finset.disjoint_left.mpr
    intro v hvj hvi
    exact hhit ⟨v, Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨i, hi, hvi⟩, hvj⟩⟩
  have hnew : insert j F ∈ families := by
    simp only [families, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hjs hsub, ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with ha' | ha'
    · subst a
      rcases Finset.mem_insert.mp hb with hb' | hb'
      · exact (hab hb'.symm).elim
      · exact hd b hb'
    · rcases Finset.mem_insert.mp hb with hb' | hb'
      · subst b
        exact (hd a ha').symm
      · exact hdisj a ha' b hb' hab
  have hh := hmax (insert j F) hnew
  rw [Finset.card_insert_of_notMem hjF] at hh
  omega
theorem exists_hitting_set (s : Finset ι) (U : ι → Finset V) (d L : ℕ)
    (hne : ∀ i ∈ s, (U i).Nonempty)
    (hsize : ∀ i ∈ s, (U i).card ≤ L)
    (hpack : ∀ F ⊆ s, (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (U i) (U j)) →
      F.card ≤ d) :
    ∃ H : Finset V, H.card ≤ d * L ∧ ∀ i ∈ s, (H ∩ U i).Nonempty := by
  obtain ⟨F, hsub, hdisj, hhit⟩ := exists_maximal_disjoint_family s U hne
  refine ⟨F.biUnion U, ?_, hhit⟩
  calc
    (F.biUnion U).card ≤ ∑ i ∈ F, (U i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ F, L := Finset.sum_le_sum (fun i hi => hsize i (hsub hi))
    _ = F.card * L := by simp
    _ ≤ d * L := Nat.mul_le_mul_right L (hpack F hsub hdisj)
omit [DecidableEq ι] in
theorem mass_le_vertex_load (s : Finset ι) (U : ι → Finset V) (H : Finset V)
    (a : ι → ℝ) (b : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hhit : ∀ i ∈ s, (H ∩ U i).Nonempty)
    (hload : ∀ v ∈ H, (∑ i ∈ s, if v ∈ U i then a i else 0) ≤ b) :
    (∑ i ∈ s, a i) ≤ H.card * b := by
  classical
  have hterm (i : ι) (hi : i ∈ s) :
      a i ≤ ∑ v ∈ H, if v ∈ U i then a i else 0 := by
    obtain ⟨v, hv⟩ := hhit i hi
    have hvH := (Finset.mem_inter.mp hv).1
    have hvU := (Finset.mem_inter.mp hv).2
    have ht := Finset.single_le_sum (f := fun w => if w ∈ U i then a i else 0)
      (fun w _ => by split_ifs <;> simp [ha i hi]) hvH
    simpa only [if_pos hvU] using ht
  calc
    _ ≤ ∑ i ∈ s, ∑ v ∈ H, if v ∈ U i then a i else 0 := Finset.sum_le_sum hterm
    _ = ∑ v ∈ H, ∑ i ∈ s, if v ∈ U i then a i else 0 := Finset.sum_comm
    _ ≤ ∑ _v ∈ H, b := Finset.sum_le_sum hload
    _ = _ := by simp
theorem mass_le_of_packing (s : Finset ι) (U : ι → Finset V) (d L : ℕ)
    (hne : ∀ i ∈ s, (U i).Nonempty)
    (hsize : ∀ i ∈ s, (U i).card ≤ L)
    (hpack : ∀ F ⊆ s, (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (U i) (U j)) → F.card ≤ d)
    (a : ι → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hload : ∀ v, (∑ i ∈ s, if v ∈ U i then a i else 0) ≤ b) :
    (∑ i ∈ s, a i) ≤ (d : ℝ) * L * b := by
  obtain ⟨H, hH, hhit⟩ := exists_hitting_set s U d L hne hsize hpack
  have hcard : (H.card : ℝ) ≤ (d : ℝ) * L := by exact_mod_cast hH
  exact (mass_le_vertex_load s U H a b ha hhit (fun v _ => hload v)).trans
    (mul_le_mul_of_nonneg_right hcard hb)
end Erdos1016.PackingCover
end
end
section
noncomputable section
namespace Erdos1016.Direct
section Radius
variable (J : FiniteMultiGraph) (B : Finset J.Edge)
def weight (x : J.EdgeWord) := Finset.univ.filter fun e => x e ≠ 0
def offGraph := J.selectedGraph (fun e => if e ∈ B then 0 else 1)
def Near (r : ℕ) (u v : J.Vertex) : Prop :=
  ∃ p : (offGraph J B).Walk u v, p.length ≤ r
def cloud (r : ℕ) (u : J.Vertex) : Finset J.Vertex := by
  classical
  exact Finset.univ.filter (Near J B r u)
theorem Near.refl (u : J.Vertex) (r : ℕ) : Near J B r u u :=
  ⟨.nil, Nat.zero_le _⟩
theorem Near.edge {e : J.Edge} (he : e ∉ B) : Near J B 1 (J.src e) (J.dst e) := by
  by_cases h : J.src e = J.dst e
  · rw [h]; exact Near.refl _ _ _ _
  exact ⟨.cons ⟨h, e, by simp [he], Or.inl ⟨rfl, rfl⟩⟩ .nil, le_rfl⟩
theorem weight_add (x y : J.EdgeWord) : weight J (x+y) ⊆ weight J x ∪ weight J y := by
  intro e he
  simp [weight] at he ⊢
  by_cases h : x e = 0
  · right; simpa [h] using he
  exact Or.inl h
@[simp] theorem weight_single (e : J.Edge) : weight J (Pi.single e 1) = {e} := by
  ext f
  by_cases h : f = e <;> simp [weight, Pi.single_apply, h]
variable {J B} {r s : ℕ} {u v w : J.Vertex}
@[simp] theorem mem_cloud : v ∈ cloud J B r u ↔ Near J B r u v := by simp [cloud]
theorem Near.symm (h : Near J B r u v) : Near J B r v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩
theorem Near.trans (h : Near J B r u v) (h' : Near J B s v w) :
    Near J B (r+s) u w := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p.append q, by simpa using Nat.add_le_add hp hq⟩
theorem Near.mono (h : Near J B r u v) (hle : r ≤ s) : Near J B s u v :=
  h.imp fun _ hp => hp.trans hle
private theorem route_aux (p : (offGraph J B).Walk u v) :
    ∃ x : J.EdgeWord, J.boundary x = J.vertexUnit u + J.vertexUnit v ∧
      (∀ e ∈ B, x e = 0) ∧ (weight J x).card ≤ p.length ∧
      ∀ e ∈ weight J x, Near J B p.length u (J.src e) ∧ Near J B p.length u (J.dst e) := by
  induction p with
  | nil =>
    refine ⟨0, ?_, ?_, ?_, ?_⟩ <;> simp [weight, J.vertexUnit_add_self]
  | @cons a b c h p ih =>
    obtain ⟨x, hx, hxB, hlen, hs⟩ := ih
    have hab : Near J B 1 a b := ⟨.cons h .nil, le_rfl⟩
    obtain ⟨e, he, heq⟩ := h.2
    have heB : e ∉ B := by intro hm; exact he (if_pos hm)
    have hunit : J.boundary (Pi.single e 1) = J.vertexUnit a + J.vertexUnit b := by
      rw [J.boundary_singleEdge]
      rcases heq with hh | hh <;> rw [hh.1, hh.2]
      exact add_comm _ _
    have hsub := weight_add J (Pi.single e 1) x
    rw [weight_single, ← Finset.insert_eq] at hsub
    refine ⟨Pi.single e 1 + x, ?_, ?_, ?_, ?_⟩
    · rw [map_add, hunit, hx, add_assoc, ← add_assoc (J.vertexUnit b),
        J.vertexUnit_add_self, zero_add]
    · intro f hf
      have hfe : f ≠ e := by rintro rfl; exact heB hf
      simp [hxB f hf, Pi.single_apply, hfe]
    · simp only [SimpleGraph.Walk.length_cons]
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hlen))
    · intro f hf
      rcases Finset.mem_insert.mp (hsub hf) with rfl | hm
      · have h1 : Near J B p.length.succ a a := Near.refl _ _ _ _
        have h2 := hab.mono (Nat.succ_le_succ (Nat.zero_le p.length))
        rcases heq with h | h <;> rw [h.1, h.2] <;> exact ⟨by assumption, by assumption⟩
      · have link {v} (hv : Near J B p.length b v) : Near J B (p.length+1) a v :=
          (hab.trans hv).mono (by omega)
        exact ⟨link (hs f hm).1, link (hs f hm).2⟩
theorem Near.route (h : Near J B r u v) :
    ∃ x : J.EdgeWord, J.boundary x = J.vertexUnit u + J.vertexUnit v ∧
      (∀ e ∈ B, x e = 0) ∧ (weight J x).card ≤ r := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨x,hx,hB,hw,-⟩ := route_aux p
  exact ⟨x,hx,hB,hw.trans hp⟩
theorem cloud_path (J : FiniteMultiGraph) (B : Finset J.Edge) {u v : J.Vertex} {r : ℕ}
    (h : v ∈ cloud J B r u) :
    ∃ x : J.EdgeWord, J.boundary x = J.vertexUnit u + J.vertexUnit v ∧
      (weight J x).card ≤ r ∧ verts J (weight J x) ⊆ cloud J B r u := by
  obtain ⟨p,hp⟩ := mem_cloud.mp h
  obtain ⟨x,hx,-,hw,hs⟩ := route_aux p
  refine ⟨x,hx,hw.trans hp,?_⟩
  intro w hw
  apply mem_cloud.mpr
  rcases Finset.mem_union.mp hw with h | h <;> obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
  · exact (hs e he).1.mono hp
  · exact (hs e he).2.mono hp
end Radius
section BallGrowth
open Finset Submodule Module
variable (J : FiniteMultiGraph) (B : Finset J.Edge) (u : J.Vertex)
private theorem cloud_mono {s t : ℕ} (h : s ≤ t) :
    cloud J B s u ⊆ cloud J B t u :=
  fun _ hv => mem_cloud.mpr ((mem_cloud.mp hv).mono h)
private theorem internal_bound (R L : ℕ) (hRL : 2 * R + 1 ≤ L)
    (r : ℕ) (hr : r ≤ R)
    (hshort : ∀ x : J.EdgeWord, J.boundary x = 0 → (weight J x).card ≤ L →
      verts J (weight J x) ⊆ cloud J B R u → x = 0) :
    (J.internalEdges (cloud J B r u)).card ≤ (cloud J B r u).card := by
  classical
  let A := cloud J B r u
  choose p hp hs hv using fun v : ↥A => cloud_path J B v.property
  let E := J.internalEdges A
  let q : ↥E → J.EdgeWord := fun e => Pi.single e.val 1
  have hi : LinearIndependent F₂ q :=
    (Pi.linearIndependent_single_one J.Edge F₂).comp (fun e : ↥E => e.val) Subtype.val_injective
  have hle : span F₂ (Set.range q) ≤ span F₂ (Set.range p) := by
    apply span_le.mpr
    rintro _ ⟨e, rfl⟩
    have he : J.src e.val ∈ A ∧ J.dst e.val ∈ A := (mem_filter.mp e.property).2
    let v : ↥A := ⟨_, he.1⟩
    let w : ↥A := ⟨_, he.2⟩
    let z := p v + p w - q e
    have hz : weight J z ⊆ insert e.val (weight J (p v) ∪ weight J (p w)) := by
      intro f hf
      by_cases h : f = e.val
      · exact mem_insert.mpr (Or.inl h)
      have h0 : z f ≠ 0 := (mem_filter.mp hf).2
      have ha : (p v + p w) f ≠ 0 := by simpa [z, q, Pi.single_apply, h] using h0
      exact mem_insert.mpr (Or.inr (weight_add J _ _ (mem_filter.mpr ⟨mem_univ _, ha⟩)))
    have hsum : p v + p w = q e := by
      apply sub_eq_zero.mp
      apply hshort z
      · rw [show z = p v + p w - Pi.single e.val 1 from rfl,
          map_sub, map_add, hp v, hp w, J.boundary_singleEdge,
          add_add_add_comm, J.vertexUnit_add_self, zero_add]
        exact sub_self _
      · have h := (card_le_card hz).trans (card_insert_le _ _)
        have h' := card_union_le (weight J (p v)) (weight J (p w))
        have hsv := hs v
        have hsw := hs w
        omega
      · apply Finset.Subset.trans _ (cloud_mono J B u hr)
        apply Finset.Subset.trans (union_subset_union (image_subset_image (f := J.src) hz)
          (image_subset_image (f := J.dst) hz))
        have h1 := hv v
        have h2 := hv w
        simp only [verts, image_insert, image_union, union_subset_iff, insert_subset_iff] at h1 h2 ⊢
        exact ⟨⟨he.1, h1.1, h2.1⟩, he.2, h1.2, h2.2⟩
    rw [← hsum]
    exact add_mem (subset_span (Set.mem_range_self v)) (subset_span (Set.mem_range_self w))
  have hh := (Submodule.finrank_mono hle).trans (finrank_range_le_card p)
  simpa only [finrank_span_eq_card hi, Fintype.card_coe] using hh
theorem ball_edge_count (r : ℕ) (hb : Disjoint (cloud J B r u) (verts J B)) :
    (J.internalEdges (cloud J B r u)).card + (J.cutEdges (cloud J B r u)).card ≤
      (J.internalEdges (cloud J B (r+1) u)).card := by
  let A := cloud J B r u
  let A' := cloud J B (r+1) u
  have hm : A ⊆ A' := cloud_mono J B u (Nat.le_succ _)
  have sub : J.internalEdges A ∪ J.cutEdges A ⊆ J.internalEdges A' := by
    intro e he
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp he with hi | he'
    · obtain ⟨_, h1, h2⟩ := mem_filter.mp hi
      exact ⟨hm h1, hm h2⟩
    rcases (mem_filter.mp he').2 with ⟨h1,_⟩ | ⟨_,h2⟩
    · have h : e ∉ B := fun h => disjoint_left.mp hb h1
        (mem_union.mpr (Or.inl (mem_image_of_mem J.src h)))
      exact ⟨hm h1, mem_cloud.mpr ((mem_cloud.mp h1).trans (Near.edge J B h))⟩
    · have h : e ∉ B := fun h => disjoint_left.mp hb h2
        (mem_union.mpr (Or.inr (mem_image_of_mem J.dst h)))
      exact ⟨mem_cloud.mpr ((mem_cloud.mp h2).trans (Near.edge J B h).symm), hm h2⟩
  have hd : Disjoint (J.internalEdges A) (J.cutEdges A) := by
    apply disjoint_left.mpr
    intro e hi he
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp he).2
    tauto
  rw [← card_union_of_disjoint hd]
  exact card_le_card sub
theorem ballGrowth_of_girth (R L : ℕ) (hRL : 2 * R + 1 ≤ L)
    (r : ℕ) (hr : r < R)
    (hc : ∀ v ∈ cloud J B r u, J.degree v = 3)
    (hb : Disjoint (cloud J B R u) (verts J B))
    (hshort : ∀ x : J.EdgeWord, J.boundary x = 0 → (weight J x).card ≤ L →
      verts J (weight J x) ⊆ cloud J B R u → x = 0) :
    2 * (cloud J B r u).card ≤ (cloud J B (r+1) u).card := by
  have hh := (ball_edge_count J B u r (hb.mono_left (cloud_mono J B u hr.le))).trans
    (internal_bound J B u R L hRL (r+1) hr hshort)
  have sum := J.sum_region_degree (cloud J B r u)
  rw [sum_congr rfl hc, sum_const, smul_eq_mul] at sum
  have := internal_bound J B u R L hRL r hr.le hshort
  omega
theorem ballGrowth (r : ℕ) (hr : r < 16)
    (hc : ∀ v ∈ cloud J B r u, J.degree v = 3)
    (hb : Disjoint (cloud J B 16 u) (verts J B))
    (hshort : ∀ x : J.EdgeWord, J.boundary x = 0 → (weight J x).card ≤ 40 →
      verts J (weight J x) ⊆ cloud J B 16 u → x = 0) :
    2 * (cloud J B r u).card ≤ (cloud J B (r+1) u).card :=
  ballGrowth_of_girth J B u 16 40 (by decide) r hr hc hb hshort
end BallGrowth
section SpanRoute
open BoundaryTrace Finset
end SpanRoute
section Sparse
open Finset
variable (J : FiniteMultiGraph) (B : Finset J.Edge)
private theorem cover (R : Finset J.Vertex) (hB : verts J B ⊆ R)
    (hc : ∀ v, v ∉ R → J.degree v = 3)
    (hs : ∀ x : J.EdgeWord, J.boundary x = 0 → (weight J x).card ≤ 40 →
      Disjoint (verts J (weight J x)) R → x = 0) :
    ∃ F : Finset J.Vertex, 65536 * F.card ≤ J.vertexCount ∧
      ∀ u, ∃ v ∈ R ∪ F, Near J B 32 u v := by
  classical
  let S := univ.filter fun u => Disjoint (cloud J B 16 u) R
  have hn (u : J.Vertex) : u ∈ cloud J B 16 u := mem_cloud.mpr (Near.refl _ _ _ _)
  obtain ⟨F,hF,hd,hh⟩ := PackingCover.exists_maximal_disjoint_family S (cloud J B 16)
    (fun u _ => ⟨u,hn u⟩)
  refine ⟨F, ?_, fun u => ?_⟩
  · have growth (u) (hu : u ∈ F) (r : ℕ) (hr : r ≤ 16) :
        2 ^ r ≤ (cloud J B r u).card := by
      have hd := (mem_filter.mp (hF hu)).2
      induction r with
      | zero => exact card_pos.mpr ⟨_,mem_cloud.mpr (Near.refl _ _ _ _)⟩
      | succ r ih =>
        rw [pow_succ']
        refine (Nat.mul_le_mul_left _ (ih (by omega))).trans
          (ballGrowth J B u r hr ?_ (hd.mono_right hB) ?_)
        · intro v hv
          exact hc v (disjoint_left.mp hd
            (mem_cloud.mpr ((mem_cloud.mp hv).mono (by omega))))
        · exact fun x hx hw h => hs x hx hw (hd.mono_left h)
    have hdisj : (F : Set _).PairwiseDisjoint (cloud J B 16) :=
      fun {_} h {_} h' => hd _ h _ h'
    calc
      _ = ∑ _u ∈ F, 2 ^ (16 : ℕ) := by simp [mul_comm]
      _ ≤ ∑ u ∈ F, (cloud J B 16 u).card := sum_le_sum fun u hu => growth u hu 16 le_rfl
      _ = (F.biUnion (cloud J B 16)).card := (card_biUnion hdisj).symm
      _ ≤ J.vertexCount := by simpa using card_le_univ (F.biUnion (cloud J B 16))
  · by_cases h : Disjoint (cloud J B 16 u) R
    · obtain ⟨w,hw⟩ := hh u (mem_filter.mpr ⟨mem_univ _,h⟩)
      obtain ⟨h1,h2⟩ := mem_inter.mp hw
      obtain ⟨v,hv,hv'⟩ := mem_biUnion.mp h1
      exact ⟨v,mem_union_right _ hv,(mem_cloud.mp h2).trans (mem_cloud.mp hv').symm⟩
    obtain ⟨v,hv,hr⟩ := not_disjoint_iff.mp h
    exact ⟨v,mem_union_left _ hr,(mem_cloud.mp hv).mono (by decide)⟩
end Sparse
end Erdos1016.Direct
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.Proof.AffineCylinders
abbrev F₂ := ZMod 2
variable {W : Type*} [AddCommGroup W] [Module F₂ W] [FiniteDimensional F₂ W]
  [Fintype W] [Fintype F₂]
noncomputable instance dualFintype : Fintype (Module.Dual F₂ W) := by
  classical
  exact Fintype.ofEquiv W (Module.Basis.toDualEquiv (Module.Basis.ofVectorSpace F₂ W))
def fiberEquivKernel {U V : Type*} [AddCommGroup U] [Module F₂ U]
    [AddCommGroup V] [Module F₂ V] (f : U →ₗ[F₂] V) {b : V}
    (x₀ : {x : U // f x = b}) : {x : U // f x = b} ≃ LinearMap.ker f where
  toFun x := ⟨x.1 - x₀.1, by
    change f (x.1 - x₀.1) = 0
    rw [map_sub, x.2, x₀.2, sub_self]⟩
  invFun z := ⟨(z.1 : U) + x₀.1, by
    have hz : f (z.1 : U) = 0 := z.2
    rw [map_add, hz, x₀.2, zero_add]⟩
  left_inv x := by
    apply Subtype.ext
    exact sub_add_cancel x.1 x₀.1
  right_inv z := by
    apply Subtype.ext
    exact add_sub_cancel_right (z.1 : U) x₀.1
noncomputable instance fiberFintype {U V : Type*} [AddCommGroup U] [Module F₂ U]
    [AddCommGroup V] [Module F₂ V] [Fintype U] (f : U →ₗ[F₂] V) (b : V) :
    Fintype {x : U // f x = b} := by classical exact Fintype.ofFinite _
noncomputable instance kerFintype {U V : Type*} [AddCommGroup U] [Module F₂ U]
    [AddCommGroup V] [Module F₂ V] [FiniteDimensional F₂ U] [Fintype U]
    (f : U →ₗ[F₂] V) : Fintype (LinearMap.ker f) := by classical exact Fintype.ofFinite _
theorem fiber_natCard {U V : Type*} [AddCommGroup U] [Module F₂ U]
    [AddCommGroup V] [Module F₂ V] [FiniteDimensional F₂ U]
    [Fintype U] [Fintype V] (f : U →ₗ[F₂] V) {b : V}
    (x₀ : {x : U // f x = b}) :
    Nat.card {x : U // f x = b} =
      2 ^ Module.finrank F₂ (LinearMap.ker f) := by
  calc
    Nat.card {x : U // f x = b} = Nat.card (LinearMap.ker f) :=
      Nat.card_congr (fiberEquivKernel f x₀)
    _ = 2 ^ Module.finrank F₂ (LinearMap.ker f) :=
      by simpa [F₂, Nat.card_eq_fintype_card] using
        (Module.natCard_eq_pow_finrank (K := F₂) (V := LinearMap.ker f))
end Erdos1016.Proof.AffineCylinders
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.Proof.FinitePaleyZygmund
variable {Ω : Type*} [Fintype Ω]
def mean (f : Ω → ℝ) : ℝ := (∑ x, f x) / (Fintype.card Ω : ℝ)
end Erdos1016.Proof.FinitePaleyZygmund
end
end
section
noncomputable section
namespace Erdos1016.Proof.SelectedTripleCylinder
abbrev F₂ := ZMod 2
variable {U V : Type*}
  [AddCommGroup U] [Module F₂ U] [FiniteDimensional F₂ U] [Fintype U]
  [AddCommGroup V] [Module F₂ V] [FiniteDimensional F₂ V] [Fintype V]
  [Fintype F₂]
def fiberProbability (f : U →ₗ[F₂] V) (b : V) : ℝ :=
  (Nat.card {x : U // f x = b} : ℝ) / (Fintype.card U : ℝ)
theorem fiberProbability_eq (f : U →ₗ[F₂] V) (b : V)
    (x₀ : {x : U // f x = b}) :
    fiberProbability f b =
      1 / (2 : ℝ) ^ Module.finrank F₂ (LinearMap.range f) := by
  have hfiber := Erdos1016.Proof.AffineCylinders.fiber_natCard f x₀
  have hU : Nat.card U = 2 ^ Module.finrank F₂ U := by
    simpa [Nat.card_eq_fintype_card] using
      (Module.natCard_eq_pow_finrank (K := F₂) (V := U))
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  unfold fiberProbability
  rw [hfiber]
  have hpow : (2 : ℝ) ^ Module.finrank F₂ (LinearMap.ker f) *
      (2 : ℝ) ^ Module.finrank F₂ (LinearMap.range f) =
        (2 : ℝ) ^ Module.finrank F₂ U := by
    calc
      _ = (2 : ℝ) ^ (Module.finrank F₂ (LinearMap.ker f) +
          Module.finrank F₂ (LinearMap.range f)) := by rw [← pow_add]
      _ = (2 : ℝ) ^ (Module.finrank F₂ (LinearMap.range f) +
          Module.finrank F₂ (LinearMap.ker f)) := by rw [Nat.add_comm]
      _ = (2 : ℝ) ^ Module.finrank F₂ U := by rw [hrank]
  have hden : (Fintype.card U : ℝ) =
      (2 : ℝ) ^ Module.finrank F₂ U := by
    have hUcast : (Nat.card U : ℝ) =
        (2 : ℝ) ^ Module.finrank F₂ U := by exact_mod_cast hU
    simpa [Nat.card_eq_fintype_card] using hUcast
  rw [hden]
  have hsub : (2 : ℝ) ^ Module.finrank F₂ (LinearMap.range f) ≠ 0 := by
    positivity
  rw [div_eq_div_iff (by positivity) hsub, one_mul]
  exact_mod_cast hpow
end Erdos1016.Proof.SelectedTripleCylinder
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.BoundaryDecay
local instance finiteMomentsDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {Ω : Type*} [Fintype Ω]
def average (f : Ω → ℝ) : ℝ := (∑ x, f x) / Fintype.card Ω
def indicator (P : Ω → Prop) (x : Ω) : ℝ := if P x then 1 else 0
@[simp] theorem average_indicator (P : Ω → Prop) :
    average (indicator P) = Finite.density P := rfl
@[simp] theorem average_zero : average (fun _ : Ω => (0 : ℝ)) = 0 := by
  simp [average]
theorem average_mono {f g : Ω → ℝ} (hfg : ∀ x, f x ≤ g x) :
    average f ≤ average g :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun x _ => hfg x) (Nat.cast_nonneg _)
@[simp] theorem average_add (f g : Ω → ℝ) :
    average (fun x => f x + g x) = average f + average g := by
  simp [average, Finset.sum_add_distrib, add_div]
@[simp] theorem average_sub (f g : Ω → ℝ) :
    average (fun x => f x - g x) = average f - average g := by
  simp [average, Finset.sum_sub_distrib, sub_div]
@[simp] theorem average_mul_left (a : ℝ) (f : Ω → ℝ) :
    average (fun x => a * f x) = a * average f := by
  simp only [average, ← Finset.mul_sum]
  ring
@[simp] theorem average_mul_right (a : ℝ) (f : Ω → ℝ) :
    average (fun x => f x * a) = average f * a := by
  simp only [average, ← Finset.sum_mul]
  ring
@[simp] theorem average_const [Nonempty Ω] (a : ℝ) :
    average (fun _ : Ω => a) = a := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Ω)
  simp [average, hn]
@[simp] theorem average_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    average (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, average (f i) := by
  unfold average
  rw [Finset.sum_comm, Finset.sum_div]
@[simp] theorem indicator_sq (P : Ω → Prop) (x : Ω) :
    indicator P x ^ 2 = indicator P x := by
  by_cases h : P x <;> simp [indicator, h]
@[simp] theorem indicator_mul (P Q : Ω → Prop) (x : Ω) :
    indicator P x * indicator Q x = indicator (fun x => P x ∧ Q x) x := by
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [indicator, hp, hq]
variable {ι : Type*}
def eventCount (s : Finset ι) (P : ι → Ω → Prop) (x : Ω) : ℝ :=
  ∑ i ∈ s, indicator (P i) x
def eventMass (s : Finset ι) (P : ι → Ω → Prop) : ℝ :=
  ∑ i ∈ s, Finite.density (P i)
@[simp] theorem average_eventCount (s : Finset ι) (P : ι → Ω → Prop) :
    average (eventCount s P) = eventMass s P := by
  calc
    average (eventCount s P) =
        average (fun x => ∑ i ∈ s, indicator (P i) x) := rfl
    _ = ∑ i ∈ s, average (indicator (P i)) := average_sum s _
    _ = eventMass s P := by simp [eventMass]
end Erdos1016.BoundaryDecay
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.BoundaryDecay
local instance weightedMomentsDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p
variable {Ω : Type*} [Fintype Ω]
theorem mean_sq_le_second_mul_nonzero_density (Z : Ω → ℝ) :
    average Z ^ 2 ≤
      average (fun x => Z x ^ 2) * Finite.density (fun x => Z x ≠ 0) := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset Ω) Z (indicator (fun x => Z x ≠ 0))
  have hproduct : ∀ x, Z x * indicator (fun x => Z x ≠ 0) x = Z x := by
    intro x
    by_cases hx : Z x = 0 <;> simp [indicator, hx]
  simp only [hproduct, indicator_sq] at hcs
  have hden : 0 ≤ (Fintype.card Ω : ℝ) ^ 2 := sq_nonneg _
  have hdiv := div_le_div_of_nonneg_right hcs hden
  simpa only [average, Finite.density, Finite.count, indicator, div_pow,
    ← mul_div_mul_comm, pow_two] using hdiv
theorem second_moment_pos_of_mean_pos (Z : Ω → ℝ) (hmean : 0 < average Z) :
    0 < average (fun x => Z x ^ 2) := by
  have hcs := mean_sq_le_second_mul_nonzero_density Z
  have hnonneg : 0 ≤ average (fun x => Z x ^ 2) := by
    simpa only [average_zero] using
      (average_mono (f := fun _ : Ω => 0) (fun x => sq_nonneg (Z x)))
  have hdensity := Finite.density_le_one (fun x => Z x ≠ 0)
  have hle := mul_le_mul_of_nonneg_left hdensity hnonneg
  nlinarith [sq_pos_of_pos hmean]
theorem zero_density_le_one_sub_mean_sq_div_second [Nonempty Ω]
    (Z : Ω → ℝ) (hmean : 0 < average Z) :
    Finite.density (fun x => Z x = 0) ≤
      1 - average Z ^ 2 / average (fun x => Z x ^ 2) := by
  classical
  have hsecond := second_moment_pos_of_mean_pos Z hmean
  have hcs := mean_sq_le_second_mul_nonzero_density Z
  have hcomplement :
      Finite.density (fun x => Z x = 0) +
        Finite.density (fun x => Z x ≠ 0) = 1 := by
    rw [← average_indicator, ← average_indicator, ← average_add]
    convert average_const (Ω := Ω) (1 : ℝ) using 1
    congr 1
    funext x
    by_cases hx : Z x = 0 <;> simp [indicator, hx]
  have hquot : average Z ^ 2 / average (fun x => Z x ^ 2) ≤
      Finite.density (fun x => Z x ≠ 0) :=
    (div_le_iff₀ hsecond).2 (by simpa [mul_comm] using hcs)
  linarith
theorem zero_density_le_half_add_of_second_moment [Nonempty Ω]
    (Z : Ω → ℝ) (μ K : ℝ) (hμ : 0 < μ) (hK : 0 ≤ K)
    (hmean : average Z = μ)
    (hsecond : average (fun x => Z x ^ 2) ≤ 2 * μ ^ 2 + K * μ) :
    Finite.density (fun x => Z x = 0) ≤ 1 / 2 + K / (4 * μ + 2 * K) := by
  have hpos := second_moment_pos_of_mean_pos Z (hmean ▸ hμ)
  have hboundpos : 0 < 2 * μ ^ 2 + K * μ := by positivity
  have hquot : μ ^ 2 / (2 * μ ^ 2 + K * μ) ≤
      μ ^ 2 / average (fun x => Z x ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg μ) hpos hsecond
  have hzero := zero_density_le_one_sub_mean_sq_div_second Z (hmean ▸ hμ)
  rw [hmean] at hzero
  have hid : 1 - μ ^ 2 / (2 * μ ^ 2 + K * μ) =
      1 / 2 + K / (4 * μ + 2 * K) := by
    have hd : 0 < 4 * μ + 2 * K := by positivity
    field_simp
    ring
  linarith
def normalizedIndicator (P : Ω → Prop) (a : ℝ) (x : Ω) : ℝ :=
  (a / Finite.density P) * indicator P x
theorem normalizedIndicator_nonneg (P : Ω → Prop) (a : ℝ) (ha : 0 ≤ a)
    (x : Ω) : 0 ≤ normalizedIndicator P a x := by
  classical
  have hprob := Finite.density_nonneg P
  unfold normalizedIndicator indicator
  split_ifs <;> positivity
theorem normalizedIndicator_le_one (P : Ω → Prop) (a : ℝ)
    (ha : a ≤ Finite.density P) (hp : 0 < Finite.density P) (x : Ω) :
    normalizedIndicator P a x ≤ 1 := by
  classical
  by_cases hx : P x
  · simpa [normalizedIndicator, indicator, hx] using (div_le_one hp).2 ha
  · simp [normalizedIndicator, indicator, hx]
@[simp] theorem average_normalizedIndicator (P : Ω → Prop) (a : ℝ)
    (hp : Finite.density P ≠ 0) : average (normalizedIndicator P a) = a := by
  change average (fun x => (a / Finite.density P) * indicator P x) = a
  rw [average_mul_left, average_indicator]
  exact div_mul_cancel₀ a hp
theorem normalizedIndicator_eq_zero_iff (P : Ω → Prop) (a : ℝ)
    (ha : 0 < a) (hp : 0 < Finite.density P) (x : Ω) :
    normalizedIndicator P a x = 0 ↔ ¬ P x := by
  classical
  by_cases hx : P x
  · simp [normalizedIndicator, indicator, hx, ne_of_gt (div_pos ha hp)]
  · simp [normalizedIndicator, indicator, hx]
theorem normalizedIndicator_joint_of_ratio (P Q : Ω → Prop) (a b k : ℝ)
    (hp : Finite.density P ≠ 0) (hq : Finite.density Q ≠ 0)
    (hpair : Finite.density (fun x => P x ∧ Q x) =
      k * Finite.density P * Finite.density Q) :
    average (fun x => normalizedIndicator P a x * normalizedIndicator Q b x) =
      k * a * b := by
  have he : (fun x => normalizedIndicator P a x * normalizedIndicator Q b x) =
      (fun x => (a / Finite.density P * (b / Finite.density Q)) *
        indicator (fun x => P x ∧ Q x) x) := by
    funext x
    rw [← indicator_mul]
    unfold normalizedIndicator
    ring
  rw [he, average_mul_left, average_indicator, hpair]
  field_simp
theorem normalizedIndicator_joint_eq_zero (P Q : Ω → Prop) (a b : ℝ)
    (hdisj : ∀ x, ¬ (P x ∧ Q x)) :
    average (fun x => normalizedIndicator P a x * normalizedIndicator Q b x) = 0 := by
  have he : (fun x => normalizedIndicator P a x * normalizedIndicator Q b x) =
      fun _ => (0 : ℝ) := by
    funext x
    by_cases hp : P x
    · have hq : ¬ Q x := fun hq => hdisj x ⟨hp, hq⟩
      simp [normalizedIndicator, indicator, hq]
    · simp [normalizedIndicator, indicator, hp]
  rw [he, average_zero]
variable {ι : Type*}
theorem second_average_sum (s : Finset ι) (X : ι → Ω → ℝ) :
    average (fun x => (∑ i ∈ s, X i x) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, average (fun x => X i x * X j x) := by
  have heq : (fun x => (∑ i ∈ s, X i x) ^ 2) =
      (fun x => ∑ i ∈ s, ∑ j ∈ s, X i x * X j x) := by
    funext x
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [heq]
  simp only [average_sum]
theorem weighted_sum_second_moment_le
    (s : Finset ι) (X : ι → Ω → ℝ) (a : ι → ℝ)
    (exceptional : ι → ι → Prop) (η : ℝ)
    (hXnonneg : ∀ i ∈ s, ∀ x, 0 ≤ X i x)
    (hXle : ∀ i ∈ s, ∀ x, X i x ≤ 1)
    (hmean : ∀ i ∈ s, average (X i) = a i)
    (hordinary : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ exceptional i j →
      average (fun x => X i x * X j x) ≤ 2 * a i * a j)
    (hrow : ∀ i ∈ s,
      (∑ j ∈ s, if i ≠ j ∧ exceptional i j then
        average (fun x => X i x * X j x) else 0) ≤ η * a i) :
    average (fun x => (∑ i ∈ s, X i x) ^ 2) ≤
      2 * (∑ i ∈ s, a i) ^ 2 + (1 + η) * (∑ i ∈ s, a i) := by
  classical
  have ha (i : ι) (hi : i ∈ s) : 0 ≤ a i := by
    rw [← hmean i hi]
    simpa only [average_zero] using
      (average_mono (f := fun _ : Ω => 0) (hXnonneg i hi))
  have hdiag (i : ι) (hi : i ∈ s) :
      average (fun x => X i x * X i x) ≤ a i := by
    rw [← hmean i hi]
    apply average_mono
    intro x
    nlinarith [hXnonneg i hi x, hXle i hi x]
  have hterm (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      average (fun x => X i x * X j x) ≤
        2 * a i * a j +
          (if i ≠ j ∧ exceptional i j then
            average (fun x => X i x * X j x) else 0) +
          (if i = j then a i else 0) := by
    by_cases hij : i = j
    · subst j
      simp only [ne_eq, not_true_eq_false, false_and, if_false, if_true, add_zero]
      nlinarith [hdiag i hi, sq_nonneg (a i)]
    · by_cases he : exceptional i j
      · simp only [ne_eq, hij, not_false_eq_true, he, and_self, if_true, if_false,
          add_zero]
        nlinarith [mul_nonneg (ha i hi) (ha j hj)]
      · simpa [hij, he] using hordinary i hi j hj hij he
  have hsum := Finset.sum_le_sum fun i hi =>
    Finset.sum_le_sum fun j hj => hterm i hi j hj
  have hpair : (∑ i ∈ s, ∑ j ∈ s, 2 * a i * a j) =
      2 * (∑ i ∈ s, a i) ^ 2 := by
    simp [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm, sq]
  have hdiagsum : (∑ i ∈ s, ∑ j ∈ s, if i = j then a i else 0) =
      ∑ i ∈ s, a i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [hi, eq_comm]
  have hrows := Finset.sum_le_sum hrow
  simp only [← Finset.mul_sum] at hrows
  rw [second_average_sum]
  simp only [Finset.sum_add_distrib] at hsum
  rw [hpair, hdiagsum] at hsum
  nlinarith
end Erdos1016.BoundaryDecay
end
end
section
noncomputable section
namespace Erdos1016.FiniteMultiGraph
open BoundaryDecay
def observeEdges (G : FiniteMultiGraph) (E : Finset G.Edge) :
    G.CycleSpace →ₗ[F₂] (E → F₂) where
  toFun x e := x.1 e.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def MatchesSeed (G : FiniteMultiGraph) (E : Finset G.Edge)
    (seed x : G.CycleSpace) : Prop := G.observeEdges E x = G.observeEdges E seed
theorem matchesSeed_probability (G : FiniteMultiGraph) (E : Finset G.Edge)
    (seed : G.CycleSpace) :
    Finite.density (G.MatchesSeed E seed) =
      1 / (2 : ℝ) ^ Module.finrank F₂ (LinearMap.range (G.observeEdges E)) := by
  unfold MatchesSeed Finite.density
  rw [BoundaryTrace.count_eq_subtype_card]
  exact Proof.SelectedTripleCylinder.fiberProbability_eq (G.observeEdges E)
    (G.observeEdges E seed) ⟨seed, rfl⟩
theorem matchesSeed_probability_ge (G : FiniteMultiGraph) (E : Finset G.Edge)
    (seed : G.CycleSpace) :
    1 / (2 : ℝ) ^ E.card ≤ Finite.density (G.MatchesSeed E seed) := by
  rw [G.matchesSeed_probability]
  have hd : Module.finrank F₂ (LinearMap.range (G.observeEdges E)) ≤ E.card := by
    have h := Submodule.finrank_mono
      (show LinearMap.range (G.observeEdges E) ≤ (⊤ : Submodule F₂ (E → F₂)) from le_top)
    simpa using h
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hd)
theorem zeroCoordinates_probability_ge (G : FiniteMultiGraph) (E : Finset G.Edge) :
    1 / (2 : ℝ) ^ E.card ≤
      Finite.density (fun x : G.CycleSpace => ∀ e ∈ E, x.1 e = 0) := by
  have he : G.MatchesSeed E 0 = fun x : G.CycleSpace => ∀ e ∈ E, x.1 e = 0 := by
    funext x
    apply propext
    constructor
    · intro h e he
      exact congrFun h ⟨e, he⟩
    · intro h
      funext e
      exact h e.1 e.2
  simpa only [he] using G.matchesSeed_probability_ge E 0
def seedSupport (G : FiniteMultiGraph) (seed : G.CycleSpace) : Finset G.Edge := by
  classical
  exact Finset.univ.filter fun e => seed.1 e ≠ 0
def SelectedSeed (G : FiniteMultiGraph) (seed x : G.CycleSpace) : Prop :=
  ∀ e, seed.1 e ≠ 0 → x.1 e ≠ 0
theorem selectedSeed_iff_matches (G : FiniteMultiGraph) (seed x : G.CycleSpace) :
    G.SelectedSeed seed x ↔ G.MatchesSeed (G.seedSupport seed) seed x := by
  constructor
  · intro h
    funext e
    have he : seed.1 e.1 ≠ 0 := (Finset.mem_filter.mp e.2).2
    have hx := h e.1 he
    have hseed : seed.1 e.1 = 1 := by
      have htwo := ZMod.val_lt (seed.1 e.1)
      apply ZMod.val_injective
      have hn : (seed.1 e.1).val ≠ 0 := by simpa using he
      norm_num [F₂, ZMod.val_one_eq_one_mod] at htwo ⊢
      omega
    have hsel : x.1 e.1 = 1 := by
      have htwo := ZMod.val_lt (x.1 e.1)
      apply ZMod.val_injective
      have hn : (x.1 e.1).val ≠ 0 := by simpa using hx
      norm_num [F₂, ZMod.val_one_eq_one_mod] at htwo ⊢
      omega
    exact hsel.trans hseed.symm
  · intro h e he
    have hm : e ∈ G.seedSupport seed := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    have hh := congrFun h ⟨e, hm⟩
    change x.1 e = seed.1 e at hh
    rw [hh]
    exact he
theorem selectedSeed_probability_ge (G : FiniteMultiGraph) (seed : G.CycleSpace) :
    1 / (2 : ℝ) ^ (G.seedSupport seed).card ≤ Finite.density (G.SelectedSeed seed) := by
  have he : G.SelectedSeed seed = G.MatchesSeed (G.seedSupport seed) seed := by
    funext x
    exact propext (G.selectedSeed_iff_matches seed x)
  rw [he]
  exact G.matchesSeed_probability_ge _ seed
def normalizedSeedIndicator (G : FiniteMultiGraph) (seed : G.CycleSpace) :
    G.CycleSpace → ℝ :=
  normalizedIndicator (G.SelectedSeed seed) (1 / (2 : ℝ) ^ (G.seedSupport seed).card)
theorem normalizedSeedIndicator_bounds (G : FiniteMultiGraph) (seed x : G.CycleSpace) :
    0 ≤ G.normalizedSeedIndicator seed x ∧ G.normalizedSeedIndicator seed x ≤ 1 := by
  have h := G.selectedSeed_probability_ge seed
  exact ⟨normalizedIndicator_nonneg _ _ (by positivity) x,
    normalizedIndicator_le_one _ _ h (lt_of_lt_of_le (by positivity) h) x⟩
theorem average_normalizedSeedIndicator (G : FiniteMultiGraph) (seed : G.CycleSpace) :
    average (G.normalizedSeedIndicator seed) = 1 / (2 : ℝ) ^ (G.seedSupport seed).card := by
  apply average_normalizedIndicator
  exact (lt_of_lt_of_le (by positivity) (G.selectedSeed_probability_ge seed)).ne'
end Erdos1016.FiniteMultiGraph
end
end
section
private lemma connected_induce_supp_m59 {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) : (G.induce c.supp).Connected :=
  { preconnected := fun u v => by
      classical
      obtain ⟨p⟩ := c.reachable_of_mem_supp u.2 v.2
      exact ⟨p.induce c.supp fun w hw => by
        have : G.Reachable u.1 w := ⟨p.takeUntil w hw⟩
        have heq := SimpleGraph.ConnectedComponent.eq.2 this
        exact (c.mem_supp_iff w).mpr (heq.symm.trans ((c.mem_supp_iff u.1).mp u.2))⟩
    nonempty := by
      obtain ⟨v, hv⟩ := c.nonempty_supp
      exact ⟨⟨v, hv⟩⟩ }
noncomputable section
namespace Erdos1016.Proof.CycleSpaceForestZero
open Erdos1016 Erdos1016.Nonbacktracking Erdos1016.PhysicalGraph
local instance evenForestDecidable (p : Prop) : Decidable p := Classical.propDecidable p
theorem word_eq_zero_of_boundary_zero_of_forest
    (G : PhysicalGraph) (x : G.Word)
    (hboundary : G.boundary x = 0) (hforest : G.IsForest x) : x = 0 := by
  classical
  funext e
  by_cases he : x e = 0
  · exact he
  · let S := G.selectedGraph x
    let u := G.src e
    let v := G.dst e
    have huv : u ≠ v := G.noLoops e
    have hadj : S.Adj u v := ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
    let c := S.connectedComponentMk u
    have hu : u ∈ c.supp := by
      simp [c, SimpleGraph.ConnectedComponent.mem_supp_iff]
    have hv : v ∈ c.supp := by
      exact (c.mem_supp_congr_adj hadj).mp hu
    let H := S.induce c.supp
    have hconn : H.Connected := connected_induce_supp_m59 c
    have hacyc : H.IsAcyclic := by
      intro a p hp
      let inc : H →g S :=
        { toFun := fun z => z.1
          map_rel' := by intro z w hzw; exact hzw }
      have hmap : (p.map inc).IsCycle := by
        exact (SimpleGraph.Walk.map_isCycle_iff_of_injective Subtype.val_injective).2 hp
      exact hforest (p.map inc) hmap
    have htree : H.IsTree := ⟨hconn, hacyc⟩
    have htreecard : Finset.card H.edgeFinset + 1 = Fintype.card (↑c.supp) := by
      simpa using htree.card_edgeFinset
    have hneigh (w : ↑c.supp) : ∃ z : ↑c.supp, H.Adj w z := by
      by_cases hwu : w.1 = u
      · refine ⟨⟨v, hv⟩, ?_⟩
        change S.Adj w.1 v
        simpa [hwu] using hadj
      · obtain ⟨p⟩ := hconn w ⟨u, hu⟩
        cases p with
        | nil => exact (hwu rfl).elim
        | cons hfirst p => exact ⟨_, hfirst⟩
    have hdegree_eq (w : ↑c.supp) : H.degree w = G.selectedDegree x w.1 := by
      let f : H.neighborSet w ≃ S.neighborSet w.1 := {
        toFun := fun z => ⟨z.1.1, by
          change S.Adj w.1 z.1.1
          exact z.2⟩
        invFun := fun z => ⟨⟨z.1, (c.mem_supp_congr_adj z.2).mp w.2⟩, by
          change S.Adj w.1 z.1
          exact z.2⟩
        left_inv := by intro z; apply Subtype.ext; rfl
        right_inv := by intro z; apply Subtype.ext; rfl }
      calc
        H.degree w = Fintype.card (H.neighborSet w) := by
          symm
          rw [SimpleGraph.card_neighborSet_eq_degree]
        _ = Fintype.card (S.neighborSet w.1) := Fintype.card_congr f
        _ = (S.neighborSet w.1).ncard := by
          rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
        _ = G.selectedDegree x w.1 :=
          (selectedDegree_eq_neighbor_ncard G x w.1).symm
    have hdegree_even (w : ↑c.supp) : 2 ∣ H.degree w := by
      have hbit : (G.selectedDegree x w.1 : F₂) = 0 := by
        calc
          (G.selectedDegree x w.1 : F₂) = G.boundary x w.1 :=
            (boundary_eq_selectedDegree_cast G x w.1).symm
          _ = 0 := congrFun hboundary w.1
      have hdiv : 2 ∣ G.selectedDegree x w.1 :=
        (ZMod.natCast_eq_zero_iff _ 2).mp hbit
      rw [hdegree_eq w]
      exact hdiv
    have hdegree_ge_two (w : ↑c.supp) : 2 ≤ H.degree w := by
      have hpos : 0 < H.degree w := by
        rw [SimpleGraph.degree_pos_iff_exists_adj]
        exact hneigh w
      obtain ⟨k, hk⟩ := hdegree_even w
      omega
    have hsum_lower : 2 * Fintype.card (↑c.supp) ≤
        ∑ w : ↑c.supp, H.degree w := by
      calc
        2 * Fintype.card (↑c.supp) = ∑ _w : ↑c.supp, 2 := by
          simp
          omega
        _ ≤ ∑ w : ↑c.supp, H.degree w :=
          Finset.sum_le_sum fun w _ => hdegree_ge_two w
    have hsum := H.sum_degrees_eq_twice_card_edges
    rw [hsum] at hsum_lower
    omega
end Erdos1016.Proof.CycleSpaceForestZero
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.FiniteMultiGraph
open BoundaryTrace BoundaryDecay
local instance multigraphEvenForestDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p
theorem word_eq_zero_of_boundary_zero_of_forest
    (G : FiniteMultiGraph) (x : G.EdgeWord)
    (hb : G.boundary x = 0) (hf : G.IsForestWord x) : x = 0 := by
  classical
  let E := {e : G.Edge // x e ≠ 0}
  let N : Network G.Vertex E := {
    src := fun e => G.src e.1
    dst := fun e => G.dst e.1
    noLoops := fun e => hf.1 e.1 e.2 }
  have hs : SimpleNetwork N := by
    intro e f h
    exact Subtype.ext (hf.2.1 e.1 f.1 e.2 f.2 h)
  let y : N.Word := fun e => x e.1
  have hb' : N.boundary y = 0 := by
    rw [← hb]
    funext v
    let f : G.Edge → F₂ := fun e =>
      (if G.src e = v then x e else 0) + (if G.dst e = v then x e else 0)
    have hz : (∑ e : {e : G.Edge // ¬ x e ≠ 0}, f e.1) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      have hx : x e.1 = 0 := not_ne_iff.mp e.2
      simp [f, hx]
    have hsum := Fintype.sum_subtype_add_sum_subtype (fun e : G.Edge => x e ≠ 0) f
    rw [hz, add_zero] at hsum
    rw [Network.boundary_apply, ← Finset.sum_add_distrib]
    calc
      _ = ∑ e : E, f e.1 := by
        apply Finset.sum_congr rfl
        intro e he
        by_cases hsrc : G.src e.1 = v <;> by_cases hdst : G.dst e.1 = v <;>
          simp [N, y, f, hsrc, hdst]
      _ = ∑ e, f e := hsum
      _ = _ := rfl
  have hg : N.selectedGraph y = G.selectedGraph x := by
    ext u v
    constructor
    · rintro ⟨e, he, h | h⟩
      · exact ⟨by intro huv; exact N.noLoops e (h.1.trans (huv.trans h.2.symm)),
          e.1, e.2, Or.inl h⟩
      · exact ⟨by intro huv; exact N.noLoops e (h.1.trans (huv.symm.trans h.2.symm)),
          e.1, e.2, Or.inr h⟩
    · rintro ⟨_, e, he, h⟩
      exact ⟨⟨e, he⟩, he, h⟩
  let H := physicalize N hs
  let z : H.CycleSpace := physicalCycleEquiv N hs ⟨y, hb'⟩
  let iso : N.selectedGraph y ≃g H.selectedGraph z.1 := {
    toEquiv := (physicalReindex N hs).vertices
    map_rel_iff' := by
      intro u v
      exact selected_reindex_adj (physicalReindex N hs) y u v }
  have hforest : H.IsForest z.1 := by
    apply (acyclic_iff_of_iso iso).mp
    rw [hg]
    exact hf.2.2
  have hz : z.1 = 0 :=
    Proof.CycleSpaceForestZero.word_eq_zero_of_boundary_zero_of_forest H z.1 z.2 hforest
  funext e
  by_contra he
  have hye : y ⟨e, he⟩ = 0 := by
    have hz' := congrFun hz ((physicalReindex N hs).edges ⟨e, he⟩)
    simpa [z, physicalCycleEquiv, PhysicalGraph.traceCycleEquiv,
      Network.Reindex.cycleEquiv, Network.Reindex.wordEquiv] using hz'
  exact he hye
theorem not_isForestWord_of_even_support
    (G : FiniteMultiGraph) (seed : G.CycleSpace) (hseed : seed.1 ≠ 0)
    (x : G.EdgeWord) (hsub : ∀ e, seed.1 e ≠ 0 → x e ≠ 0) :
    ¬ G.IsForestWord x := by
  intro hx
  exact hseed (G.word_eq_zero_of_boundary_zero_of_forest seed.1 seed.2 (hx.mono hsub))
end Erdos1016.FiniteMultiGraph
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.Finite
local instance conditioningDecidable (p : Prop) : Decidable p := Classical.propDecidable p
theorem density_and_eq_density_subtype {X : Type*} [Fintype X]
    (P Q : X → Prop) [Nonempty {x // P x}] :
    density (fun x => P x ∧ Q x) = density P * density (fun x : {x // P x} => Q x.1) := by
  have hc : count (fun x => P x ∧ Q x) = count (fun x : {x // P x} => Q x.1) := by
    rw [BoundaryTrace.count_eq_subtype_card, BoundaryTrace.count_eq_subtype_card]
    congr 1
    exact Nat.card_congr {
      toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hp : count P = (Fintype.card {x // P x} : ℝ) := by
    rw [BoundaryTrace.count_eq_subtype_card, Nat.card_eq_fintype_card]
  have hn : (Fintype.card {x // P x} : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := {x // P x})
  letI : Nonempty X := ⟨(Classical.choice (inferInstance : Nonempty {x // P x})).1⟩
  have hx : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := X)
  simp only [density, hc, hp]
  field_simp [hn, hx]
theorem density_prod_and {X Y : Type*} [Fintype X] [Fintype Y]
    (P : X → Prop) (Q : Y → Prop) :
    density (fun z : X × Y => P z.1 ∧ Q z.2) = density P * density Q := by
  have hc : count (fun z : X × Y => P z.1 ∧ Q z.2) = count P * count Q := by
    simp only [count, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hp : P x <;> by_cases hq : Q y <;> simp [hp, hq]
  simp only [density, hc, Fintype.card_prod, Nat.cast_mul]
  ring
theorem density_ne_zero {X : Type*} [Fintype X] [Zero X] :
    density (fun x : X => x ≠ 0) = 1 - 1 / (Fintype.card X : ℝ) := by
  have hz : count (fun x : X => x = 0) = 1 := by simp [count]
  have hs : count (fun x : X => x ≠ 0) + count (fun x : X => x = 0) =
      Fintype.card X := by
    rw [count, count, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _x : X, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases h : x = 0 <;> simp [h]
      _ = _ := by simp
  have hn : (Fintype.card X : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := X)
  rw [hz] at hs
  unfold density
  rw [eq_sub_of_add_eq hs]
  field_simp
end Erdos1016.Finite
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.FiniteMultiGraph
open BoundaryTrace BoundaryDecay
local instance regionCycleDecidable (p : Prop) : Decidable p := Classical.propDecidable p
def internalCycleSpace (G : FiniteMultiGraph) (U : Finset G.Vertex) :
    Submodule F₂ G.CycleSpace where
  carrier := {x | ∀ e, e ∉ G.internalEdges U → x.1 e = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy e he; simp [hx e he, hy e he]
  smul_mem' := by intro a x hx e he; simp [hx e he]
def zeroCutSpace (G : FiniteMultiGraph) (U : Finset G.Vertex) :
    Submodule F₂ G.CycleSpace := LinearMap.ker (G.observeEdges (G.cutEdges U))
theorem mem_zeroCutSpace_iff (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (x : G.CycleSpace) : x ∈ G.zeroCutSpace U ↔ ∀ e ∈ G.cutEdges U, x.1 e = 0 := by
  constructor
  · intro h e he
    exact congrFun h ⟨e, he⟩
  · intro h
    funext e
    exact h e.1 e.2
theorem internal_le_zeroCut (G : FiniteMultiGraph) (U : Finset G.Vertex) :
    G.internalCycleSpace U ≤ G.zeroCutSpace U := by
  intro x hx
  rw [G.mem_zeroCutSpace_iff]
  intro e he
  apply hx e
  simp only [internalEdges, cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  tauto
theorem restrictInternal_boundary (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (x : G.CycleSpace) (hx : x ∈ G.zeroCutSpace U) :
    G.boundary (G.restrictEdges (G.internalEdges U) x.1) = 0 := by
  have hcut := (G.mem_zeroCutSpace_iff U x).mp hx
  funext v
  by_cases hv : v ∈ U
  · calc
      _ = G.boundary x.1 v := by
        change (∑ e : G.Edge, _) = ∑ e : G.Edge, _
        apply Finset.sum_congr rfl
        intro e he
        by_cases hs : G.src e ∈ U <;> by_cases hd : G.dst e ∈ U
        · simp [restrictEdges, internalEdges, hs, hd]
        · have hz := hcut e (by simp [cutEdges, hs, hd])
          simp [restrictEdges, internalEdges, hs, hd, hz]
        · have hz := hcut e (by simp [cutEdges, hs, hd])
          simp [restrictEdges, internalEdges, hs, hd, hz]
        · have hsv : G.src e ≠ v := by intro h; exact hs (h ▸ hv)
          have hdv : G.dst e ≠ v := by intro h; exact hd (h ▸ hv)
          simp [restrictEdges, internalEdges, hs, hd, hsv, hdv]
      _ = 0 := congrFun x.2 v
  · change (∑ e : G.Edge, _) = 0
    apply Finset.sum_eq_zero
    intro e he
    by_cases h : e ∈ G.internalEdges U
    · have hh := (Finset.mem_filter.mp h).2
      have hsv : G.src e ≠ v := by intro h; exact hv (h ▸ hh.1)
      have hdv : G.dst e ≠ v := by intro h; exact hv (h ▸ hh.2)
      simp [hsv, hdv]
    · simp [restrictEdges, h]
def restrictInternal (G : FiniteMultiGraph) (U : Finset G.Vertex) :
    G.zeroCutSpace U →ₗ[F₂] G.internalCycleSpace U where
  toFun x := ⟨⟨G.restrictEdges (G.internalEdges U) x.1.1,
      G.restrictInternal_boundary U x.1 x.2⟩, by
    intro e he
    simp [restrictEdges, he]⟩
  map_add' x y := by
    apply Subtype.ext; apply Subtype.ext; funext e
    change G.restrictEdges _ (x.1.1 + y.1.1) e =
      G.restrictEdges _ x.1.1 e + G.restrictEdges _ y.1.1 e
    simp only [restrictEdges, Pi.add_apply]
    split_ifs <;> simp
  map_smul' a x := by
    apply Subtype.ext; apply Subtype.ext; funext e
    change G.restrictEdges _ (a • x.1.1) e = a • G.restrictEdges _ x.1.1 e
    simp only [restrictEdges, Pi.smul_apply]
    split_ifs <;> simp
theorem restrictInternal_self (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (x : G.internalCycleSpace U) :
    G.restrictInternal U ⟨x.1, G.internal_le_zeroCut U x.2⟩ = x := by
  apply Subtype.ext; apply Subtype.ext; funext e
  change (if e ∈ G.internalEdges U then x.1.1 e else 0) = x.1.1 e
  split_ifs with he
  · rfl
  · exact (x.2 e he).symm
theorem restrictInternal_surjective (G : FiniteMultiGraph) (U : Finset G.Vertex) :
    Function.Surjective (G.restrictInternal U) :=
  fun x => ⟨⟨x.1, G.internal_le_zeroCut U x.2⟩, G.restrictInternal_self U x⟩
def RegionCycleEvent (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (x : G.CycleSpace) : Prop :=
  x ∈ G.zeroCutSpace U ∧ G.restrictEdges (G.internalEdges U) x.1 ≠ 0
theorem regionCycleEvent_not_forest (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (x : G.CycleSpace) (hx : G.RegionCycleEvent U x) :
    ¬ G.IsForestWord (G.restrictEdges (G.internalEdges U) x.1) := by
  intro hf
  exact hx.2 (G.word_eq_zero_of_boundary_zero_of_forest _
    (G.restrictInternal_boundary U x hx.1) hf)
theorem restrictInternal_ne_zero_iff (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (x : G.zeroCutSpace U) :
    G.restrictInternal U x ≠ 0 ↔ G.restrictEdges (G.internalEdges U) x.1.1 ≠ 0 := by
  apply not_congr
  constructor
  · exact fun h => congrArg (fun z : G.internalCycleSpace U => z.1.1) h
  · intro h
    apply Subtype.ext; apply Subtype.ext
    exact h
def internalCycleFactor (G : FiniteMultiGraph) (U : Finset G.Vertex) : ℝ :=
  1 - 1 / (Fintype.card (G.internalCycleSpace U) : ℝ)
theorem regionCycleEvent_density (G : FiniteMultiGraph) (U : Finset G.Vertex) :
    Finite.density (G.RegionCycleEvent U) = G.internalCycleFactor U *
      Finite.density (fun x : G.CycleSpace => x ∈ G.zeroCutSpace U) := by
  unfold RegionCycleEvent
  rw [Finite.density_and_eq_density_subtype]
  have he : (fun x : G.zeroCutSpace U =>
      G.restrictEdges (G.internalEdges U) x.1.1 ≠ 0) =
      fun x => G.restrictInternal U x ≠ 0 := by
    funext x
    exact propext (G.restrictInternal_ne_zero_iff U x).symm
  rw [he, density_surjective_linear (G.restrictInternal U)
    (G.restrictInternal_surjective U) (fun y => y ≠ 0), Finite.density_ne_zero]
  exact mul_comm _ _
theorem internal_vanish_on_disjoint (G : FiniteMultiGraph) (U V : Finset G.Vertex)
    (hUV : Disjoint U V) (x : G.internalCycleSpace U)
    (e : G.Edge) (he : e ∈ G.internalEdges V) : x.1.1 e = 0 := by
  apply x.2 e
  intro hu
  exact (Finset.disjoint_left.mp hUV) (Finset.mem_filter.mp hu).2.1
    (Finset.mem_filter.mp he).2.1
theorem internal_le_zeroCut_disjoint (G : FiniteMultiGraph) (U V : Finset G.Vertex)
    (hUV : Disjoint U V) : G.internalCycleSpace U ≤ G.zeroCutSpace V := by
  intro x hx
  rw [G.mem_zeroCutSpace_iff]
  intro e he
  apply hx e
  intro hu
  have hu' := (Finset.mem_filter.mp hu).2
  rcases (Finset.mem_filter.mp he).2 with h | h
  · exact (Finset.disjoint_left.mp hUV) hu'.1 h.1
  · exact (Finset.disjoint_left.mp hUV) hu'.2 h.2
def restrictInternalPair (G : FiniteMultiGraph) (U V : Finset G.Vertex) :
    ↥(G.zeroCutSpace U ⊓ G.zeroCutSpace V) →ₗ[F₂]
      (G.internalCycleSpace U × G.internalCycleSpace V) :=
  ((G.restrictInternal U).comp (Submodule.inclusion inf_le_left)).prod
    ((G.restrictInternal V).comp (Submodule.inclusion inf_le_right))
theorem restrictInternalPair_surjective (G : FiniteMultiGraph) (U V : Finset G.Vertex)
    (hUV : Disjoint U V) : Function.Surjective (G.restrictInternalPair U V) := by
  rintro ⟨a, b⟩
  have haU := G.internal_le_zeroCut U a.2
  have hbV := G.internal_le_zeroCut V b.2
  have haV := G.internal_le_zeroCut_disjoint U V hUV a.2
  have hbU := G.internal_le_zeroCut_disjoint V U hUV.symm b.2
  refine ⟨⟨a.1 + b.1, (G.zeroCutSpace U).add_mem haU hbU,
    (G.zeroCutSpace V).add_mem haV hbV⟩, ?_⟩
  apply Prod.ext
  · apply Subtype.ext; apply Subtype.ext; funext e
    change (if e ∈ G.internalEdges U then a.1.1 e + b.1.1 e else 0) = a.1.1 e
    by_cases he : e ∈ G.internalEdges U
    · simp [he, G.internal_vanish_on_disjoint V U hUV.symm b e he]
    · simp [he, a.2 e he]
  · apply Subtype.ext; apply Subtype.ext; funext e
    change (if e ∈ G.internalEdges V then a.1.1 e + b.1.1 e else 0) = b.1.1 e
    by_cases he : e ∈ G.internalEdges V
    · simp [he, G.internal_vanish_on_disjoint U V hUV a e he]
    · simp [he, b.2 e he]
theorem regionCycleEvent_pair_density (G : FiniteMultiGraph) (U V : Finset G.Vertex)
    (hUV : Disjoint U V) :
    Finite.density (fun x => G.RegionCycleEvent U x ∧ G.RegionCycleEvent V x) =
      G.internalCycleFactor U * G.internalCycleFactor V *
        Finite.density (fun x : G.CycleSpace =>
          x ∈ G.zeroCutSpace U ∧ x ∈ G.zeroCutSpace V) := by
  have he : (fun x => G.RegionCycleEvent U x ∧ G.RegionCycleEvent V x) =
      fun x : G.CycleSpace => x ∈ G.zeroCutSpace U ⊓ G.zeroCutSpace V ∧
        (G.restrictEdges (G.internalEdges U) x.1 ≠ 0 ∧
         G.restrictEdges (G.internalEdges V) x.1 ≠ 0) := by
    funext x
    apply propext
    simp only [RegionCycleEvent, Submodule.mem_inf]
    tauto
  rw [he, Finite.density_and_eq_density_subtype]
  have hrestr : (fun x : ↥(G.zeroCutSpace U ⊓ G.zeroCutSpace V) =>
      G.restrictEdges (G.internalEdges U) x.1.1 ≠ 0 ∧
      G.restrictEdges (G.internalEdges V) x.1.1 ≠ 0) =
      fun x => (G.restrictInternalPair U V x).1 ≠ 0 ∧
        (G.restrictInternalPair U V x).2 ≠ 0 := by
    funext x
    exact propext (and_congr (G.restrictInternal_ne_zero_iff U ⟨x.1, x.2.1⟩).symm
      (G.restrictInternal_ne_zero_iff V ⟨x.1, x.2.2⟩).symm)
  rw [hrestr, density_surjective_linear (G.restrictInternalPair U V)
    (G.restrictInternalPair_surjective U V hUV) (fun y => y.1 ≠ 0 ∧ y.2 ≠ 0),
    Finite.density_prod_and (fun a : G.internalCycleSpace U => a ≠ 0)
      (fun b : G.internalCycleSpace V => b ≠ 0),
    Finite.density_ne_zero, Finite.density_ne_zero]
  change _ = (1 - 1 / _) * (1 - 1 / _) * _
  have hpred : (Membership.mem (G.zeroCutSpace U ⊓ G.zeroCutSpace V) : G.CycleSpace → Prop) =
      fun x => x ∈ G.zeroCutSpace U ∧ x ∈ G.zeroCutSpace V := rfl
  rw [hpred]
  ring
theorem internalCycleFactor_nonneg (G : FiniteMultiGraph) (U : Finset G.Vertex) :
    0 ≤ G.internalCycleFactor U := by
  have h := Finite.density_nonneg (fun x : G.internalCycleSpace U => x ≠ 0)
  simpa only [Finite.density_ne_zero, internalCycleFactor] using h
theorem internalCycleFactor_ge_half (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (hcyc : ∃ x : G.internalCycleSpace U, x ≠ 0) :
    (1 / 2 : ℝ) ≤ G.internalCycleFactor U := by
  obtain ⟨x, hx⟩ := hcyc
  have hcard : 2 ≤ Fintype.card (G.internalCycleSpace U) := by
    have hsub : ({0, x} : Finset (G.internalCycleSpace U)).card ≤
        Fintype.card (G.internalCycleSpace U) := Finset.card_le_univ _
    simpa [hx, hx.symm] using hsub
  have hr : (2 : ℝ) ≤ Fintype.card (G.internalCycleSpace U) := by exact_mod_cast hcard
  have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hr
  unfold internalCycleFactor
  linarith
theorem regionCycleEvent_probability_ge (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (hcyc : ∃ x : G.internalCycleSpace U, x ≠ 0) (d : ℕ)
    (hcut : (G.cutEdges U).card ≤ d) :
    1 / (2 : ℝ) ^ (d + 1) ≤ Finite.density (G.RegionCycleEvent U) := by
  have hzero : 1 / (2 : ℝ) ^ d ≤
      Finite.density (fun x : G.CycleSpace => x ∈ G.zeroCutSpace U) := by
    have he : (fun x : G.CycleSpace => x ∈ G.zeroCutSpace U) =
        fun x => ∀ e ∈ G.cutEdges U, x.1 e = 0 := by
      funext x
      exact propext (G.mem_zeroCutSpace_iff U x)
    rw [he]
    exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hcut)).trans
        (G.zeroCoordinates_probability_ge (G.cutEdges U))
  rw [G.regionCycleEvent_density]
  have h := mul_le_mul (G.internalCycleFactor_ge_half U hcyc) hzero
    (by positivity) (G.internalCycleFactor_nonneg U)
  calc
    _ = (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ d) := by rw [pow_succ]; ring
    _ ≤ _ := h
theorem regionCycleEvent_pair_le (G : FiniteMultiGraph) (U V : Finset G.Vertex)
    (hUV : Disjoint U V) (a : ℝ)
    (hcut : Finite.density (fun x : G.CycleSpace =>
      x ∈ G.zeroCutSpace U ∧ x ∈ G.zeroCutSpace V) ≤
        a * Finite.density (fun x : G.CycleSpace => x ∈ G.zeroCutSpace U) *
          Finite.density (fun x : G.CycleSpace => x ∈ G.zeroCutSpace V)) :
    Finite.density (fun x => G.RegionCycleEvent U x ∧ G.RegionCycleEvent V x) ≤
      a * Finite.density (G.RegionCycleEvent U) * Finite.density (G.RegionCycleEvent V) := by
  rw [G.regionCycleEvent_pair_density U V hUV, G.regionCycleEvent_density U,
    G.regionCycleEvent_density V]
  have h := mul_le_mul_of_nonneg_left hcut
    (mul_nonneg (G.internalCycleFactor_nonneg U) (G.internalCycleFactor_nonneg V))
  nlinarith only [h]
end Erdos1016.FiniteMultiGraph
end
end
section
noncomputable section
namespace Erdos1016.FiniteMultiGraph
open BoundaryTrace BoundaryDecay
local instance seedRegionDecidable (p : Prop) : Decidable p := Classical.propDecidable p
def IncidentSeed (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (seed : G.internalCycleSpace U) (x : G.CycleSpace) : Prop :=
  ∀ e, G.src e ∈ U ∨ G.dst e ∈ U → x.1 e = seed.1.1 e
theorem incidentSeed_iff (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (seed : G.internalCycleSpace U) (x : G.CycleSpace) :
    G.IncidentSeed U seed x ↔ x ∈ G.zeroCutSpace U ∧
      G.restrictEdges (G.internalEdges U) x.1 = seed.1.1 := by
  constructor
  · intro hx
    constructor
    · rw [G.mem_zeroCutSpace_iff]
      intro e he
      have hcut := (Finset.mem_filter.mp he).2
      have hincident : G.src e ∈ U ∨ G.dst e ∈ U := by tauto
      rw [hx e hincident]
      apply seed.2 e
      simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · funext e
      by_cases he : e ∈ G.internalEdges U
      · simpa [restrictEdges, he] using hx e (Or.inl (Finset.mem_filter.mp he).2.1)
      · simp [restrictEdges, he, seed.2 e he]
  · rintro ⟨hzero, hword⟩ e he
    by_cases hin : e ∈ G.internalEdges U
    · have heq := congrFun hword e
      simpa [restrictEdges, hin] using heq
    · have hcut : e ∈ G.cutEdges U := by
        simp only [cutEdges, internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hin ⊢
        tauto
      rw [(G.mem_zeroCutSpace_iff U x).mp hzero e hcut, seed.2 e hin]
theorem restrictInternal_eq_iff (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (seed : G.internalCycleSpace U) (x : G.zeroCutSpace U) :
    G.restrictInternal U x = seed ↔ G.restrictEdges (G.internalEdges U) x.1.1 = seed.1.1 := by
  constructor
  · exact fun he => congrArg (fun z : G.internalCycleSpace U => z.1.1) he
  · intro he
    apply Subtype.ext; apply Subtype.ext
    exact he
theorem incidentSeed_density (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (seed : G.internalCycleSpace U) :
    Finite.density (G.IncidentSeed U seed) =
      (1 / (Fintype.card (G.internalCycleSpace U) : ℝ)) *
        Finite.density (fun x : G.CycleSpace => x ∈ G.zeroCutSpace U) := by
  have he : G.IncidentSeed U seed = fun x => x ∈ G.zeroCutSpace U ∧
      G.restrictEdges (G.internalEdges U) x.1 = seed.1.1 := by
    funext x
    exact propext (G.incidentSeed_iff U seed x)
  rw [he, Finite.density_and_eq_density_subtype]
  have hrestr : (fun x : G.zeroCutSpace U => G.restrictEdges (G.internalEdges U) x.1.1 = seed.1.1) =
      fun x => G.restrictInternal U x = seed := by
    funext x
    exact propext (G.restrictInternal_eq_iff U seed x).symm
  rw [hrestr, density_surjective_linear (G.restrictInternal U)
    (G.restrictInternal_surjective U) (fun y => y = seed)]
  have hpoint : Finite.density (fun y : G.internalCycleSpace U => y = seed) =
      1 / (Fintype.card (G.internalCycleSpace U) : ℝ) := by
    unfold Finite.density Finite.count
    rw [Finset.sum_eq_single seed]
    · simp
    · intro z hz hne
      simp [hne]
    · simp
  rw [hpoint, mul_comm]
theorem incidentSeed_pair_density (G : FiniteMultiGraph) (U V : Finset G.Vertex)
    (hUV : Disjoint U V) (seed : G.internalCycleSpace U) (seed' : G.internalCycleSpace V) :
    Finite.density (fun x => G.IncidentSeed U seed x ∧ G.IncidentSeed V seed' x) =
      (1 / (Fintype.card (G.internalCycleSpace U) : ℝ)) *
        (1 / (Fintype.card (G.internalCycleSpace V) : ℝ)) *
          Finite.density (fun x : G.CycleSpace =>
            x ∈ G.zeroCutSpace U ∧ x ∈ G.zeroCutSpace V) := by
  have he : (fun x => G.IncidentSeed U seed x ∧ G.IncidentSeed V seed' x) =
      fun x : G.CycleSpace => x ∈ G.zeroCutSpace U ⊓ G.zeroCutSpace V ∧
        (G.restrictEdges (G.internalEdges U) x.1 = seed.1.1 ∧
         G.restrictEdges (G.internalEdges V) x.1 = seed'.1.1) := by
    funext x
    apply propext
    simp only [G.incidentSeed_iff, Submodule.mem_inf]
    tauto
  rw [he, Finite.density_and_eq_density_subtype]
  have hrestr : (fun x : ↥(G.zeroCutSpace U ⊓ G.zeroCutSpace V) =>
      G.restrictEdges (G.internalEdges U) x.1.1 = seed.1.1 ∧
      G.restrictEdges (G.internalEdges V) x.1.1 = seed'.1.1) =
      fun x => (G.restrictInternalPair U V x).1 = seed ∧
        (G.restrictInternalPair U V x).2 = seed' := by
    funext x
    exact propext (and_congr (G.restrictInternal_eq_iff U seed ⟨x.1, x.2.1⟩).symm
      (G.restrictInternal_eq_iff V seed' ⟨x.1, x.2.2⟩).symm)
  rw [hrestr, density_surjective_linear (G.restrictInternalPair U V)
    (G.restrictInternalPair_surjective U V hUV) (fun y => y.1 = seed ∧ y.2 = seed'),
    Finite.density_prod_and (fun a : G.internalCycleSpace U => a = seed)
      (fun b : G.internalCycleSpace V => b = seed')]
  have hpointU : Finite.density (fun z : G.internalCycleSpace U => z = seed) =
      1 / (Fintype.card (G.internalCycleSpace U) : ℝ) := by
    unfold Finite.density Finite.count
    rw [Finset.sum_eq_single seed]
    · simp
    · intro z hz hne
      simp [hne]
    · simp
  have hpointV : Finite.density (fun z : G.internalCycleSpace V => z = seed') =
      1 / (Fintype.card (G.internalCycleSpace V) : ℝ) := by
    unfold Finite.density Finite.count
    rw [Finset.sum_eq_single seed']
    · simp
    · intro z hz hne
      simp [hne]
    · simp
  rw [hpointU, hpointV]
  change _ = _ * _ * _
  have hpred : (Membership.mem (G.zeroCutSpace U ⊓ G.zeroCutSpace V) : G.CycleSpace → Prop) =
      fun x => x ∈ G.zeroCutSpace U ∧ x ∈ G.zeroCutSpace V := rfl
  rw [hpred]
  ring
end Erdos1016.FiniteMultiGraph
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.FiniteMultiGraph
local instance subcubicSeedDecidable (p : Prop) : Decidable p := Classical.propDecidable p
theorem boundary_eq_selectedDegree_cast (G : FiniteMultiGraph) (x : G.EdgeWord) (v : G.Vertex) :
    G.boundary x v = (G.selectedDegree x v : F₂) := by
  have binary (a : F₂) : a = 0 ∨ a = 1 := by fin_cases a; exact Or.inl rfl; exact Or.inr rfl
  change (∑ e, ((if G.src e = v then x e else 0) +
    (if G.dst e = v then x e else 0))) = _
  unfold selectedDegree
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  rw [Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro e he
  all_goals rcases binary (x e) with h | h <;> simp [h]
theorem selectedDegree_mono (G : FiniteMultiGraph) {x y : G.EdgeWord}
    (hsub : ∀ e, x e ≠ 0 → y e ≠ 0) (v : G.Vertex) :
    G.selectedDegree x v ≤ G.selectedDegree y v := by
  unfold selectedDegree
  apply Nat.add_le_add <;> apply Finset.card_le_card <;> intro e he
  all_goals
    rcases Finset.mem_filter.mp he with ⟨hsel, hend⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hsub e (Finset.mem_filter.mp hsel).2⟩, hend⟩
theorem selectedDegree_le_degree (G : FiniteMultiGraph) (x : G.EdgeWord) (v : G.Vertex) :
    G.selectedDegree x v ≤ G.degree v :=
  G.selectedDegree_mono (fun _ _ => one_ne_zero) v
theorem incident_coordinate_eq_of_degree_eq (G : FiniteMultiGraph) {x y : G.EdgeWord}
    (hsub : ∀ e, x e ≠ 0 → y e ≠ 0) (v : G.Vertex)
    (hdegree : G.selectedDegree x v = G.selectedDegree y v)
    (e : G.Edge) (he : G.src e = v ∨ G.dst e = v) : x e = y e := by
  let A (z : G.EdgeWord) := (Finset.univ.filter fun e => z e ≠ 0).filter fun e => G.src e = v
  let B (z : G.EdgeWord) := (Finset.univ.filter fun e => z e ≠ 0).filter fun e => G.dst e = v
  have hA : A x ⊆ A y := by
    intro e he
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨hsub e he.1, he.2⟩
  have hB : B x ⊆ B y := by
    intro e he
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨hsub e he.1, he.2⟩
  have hcA := Finset.card_le_card hA
  have hcB := Finset.card_le_card hB
  change (A x).card + (B x).card = (A y).card + (B y).card at hdegree
  have heqA : A x = A y := Finset.eq_of_subset_of_card_le hA (by omega)
  have heqB : B x = B y := Finset.eq_of_subset_of_card_le hB (by omega)
  have hiff : x e ≠ 0 ↔ y e ≠ 0 := by
    constructor
    · exact hsub e
    · intro hy
      rcases he with he | he
      · have hm : e ∈ A y := by simp [A, hy, he]
        rw [← heqA] at hm
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
      · have hm : e ∈ B y := by simp [B, hy, he]
        rw [← heqB] at hm
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
  have binary (a : F₂) : a = 0 ∨ a = 1 := by fin_cases a; exact Or.inl rfl; exact Or.inr rfl
  rcases binary (x e) with hx | hx <;> rcases binary (y e) with hy | hy <;> simp_all
theorem selectedSeed_iff_incidentSeed (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (seed : G.internalCycleSpace U)
    (hseed : ∀ v ∈ U, G.selectedDegree seed.1.1 v = 2)
    (hdegree : ∀ v ∈ U, G.degree v ≤ 3) (x : G.CycleSpace) :
    G.SelectedSeed seed.1 x ↔ G.IncidentSeed U seed x := by
  constructor
  · intro hselected e he
    obtain ⟨v, hv, he⟩ : ∃ v ∈ U, G.src e = v ∨ G.dst e = v := by
      rcases he with he | he
      · exact ⟨G.src e, he, Or.inl rfl⟩
      · exact ⟨G.dst e, he, Or.inr rfl⟩
    have hlow : 2 ≤ G.selectedDegree x.1 v := by
      simpa only [hseed v hv] using G.selectedDegree_mono hselected v
    have hupp : G.selectedDegree x.1 v ≤ 3 := (G.selectedDegree_le_degree x.1 v).trans (hdegree v hv)
    have heven : 2 ∣ G.selectedDegree x.1 v := by
      apply (ZMod.natCast_eq_zero_iff _ 2).mp
      rw [← G.boundary_eq_selectedDegree_cast]
      exact congrFun x.2 v
    have hxdeg : G.selectedDegree x.1 v = 2 := by omega
    exact (G.incident_coordinate_eq_of_degree_eq hselected v ((hseed v hv).trans hxdeg.symm) e he).symm
  · intro hincident e he
    have hin : e ∈ G.internalEdges U := by
      exact Classical.byContradiction (fun hn => he (seed.2 e hn))
    rw [hincident e (Or.inl (Finset.mem_filter.mp hin).2.1)]
    exact he
theorem incidentSeed_selectedSeed (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (seed : G.internalCycleSpace U) (x : G.CycleSpace) (hx : G.IncidentSeed U seed x) :
    G.SelectedSeed seed.1 x := by
  intro e he
  have hin : e ∈ G.internalEdges U := Classical.byContradiction (fun hn => he (seed.2 e hn))
  rw [hx e (Or.inl (Finset.mem_filter.mp hin).2.1)]
  exact he
theorem incidentSeed_support_closed (G : FiniteMultiGraph) (U : Finset G.Vertex)
    (seed : G.internalCycleSpace U) (x : G.CycleSpace) (hx : G.IncidentSeed U seed x)
    {u v : G.Vertex} (hu : u ∈ U) (huv : (G.selectedGraph x.1).Adj u v) : v ∈ U := by
  rcases huv with ⟨hne, e, he, h | h⟩
  · have hs : seed.1.1 e ≠ 0 := by rwa [hx e (Or.inl (h.1.symm ▸ hu))] at he
    have hin : e ∈ G.internalEdges U := Classical.byContradiction (fun hn => hs (seed.2 e hn))
    exact h.2 ▸ (Finset.mem_filter.mp hin).2.2
  · have hs : seed.1.1 e ≠ 0 := by rwa [hx e (Or.inr (h.2.symm ▸ hu))] at he
    have hin : e ∈ G.internalEdges U := Classical.byContradiction (fun hn => hs (seed.2 e hn))
    exact h.1 ▸ (Finset.mem_filter.mp hin).2.1
theorem incidentSeed_subset_of_overlap (G : FiniteMultiGraph) (U V : Finset G.Vertex)
    (seed : G.internalCycleSpace U) (seed' : G.internalCycleSpace V)
    (hconn : ((G.selectedGraph seed.1.1).induce (↑U : Set G.Vertex)).Connected)
    (x : G.CycleSpace) (hx : G.IncidentSeed U seed x) (hx' : G.IncidentSeed V seed' x)
    (v₀ : G.Vertex) (hv₀ : v₀ ∈ U) (hv₀' : v₀ ∈ V) : U ⊆ V := by
  have hselected := G.incidentSeed_selectedSeed U seed x hx
  intro v hv
  obtain ⟨p⟩ := hconn.preconnected ⟨v₀, hv₀⟩ ⟨v, hv⟩
  have hwalk : ∀ {a b : (↑U : Set G.Vertex)},
      ((G.selectedGraph seed.1.1).induce (↑U : Set G.Vertex)).Walk a b → a.1 ∈ V → b.1 ∈ V := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a b c hab p ih =>
        intro ha
        apply ih
        apply G.incidentSeed_support_closed V seed' x hx' ha
        rcases hab with ⟨hne, e, he, hend⟩
        exact ⟨hne, e, hselected e he, hend⟩
  exact hwalk p hv₀'
theorem incidentSeed_eq_of_joint_overlap (G : FiniteMultiGraph) (U V : Finset G.Vertex)
    (seed : G.internalCycleSpace U) (seed' : G.internalCycleSpace V)
    (hU : ((G.selectedGraph seed.1.1).induce (↑U : Set G.Vertex)).Connected)
    (hV : ((G.selectedGraph seed'.1.1).induce (↑V : Set G.Vertex)).Connected)
    (x : G.CycleSpace) (hx : G.IncidentSeed U seed x) (hx' : G.IncidentSeed V seed' x)
    (v₀ : G.Vertex) (hv₀ : v₀ ∈ U) (hv₀' : v₀ ∈ V) : seed.1 = seed'.1 := by
  have hUV := G.incidentSeed_subset_of_overlap U V seed seed' hU x hx hx' v₀ hv₀ hv₀'
  have hVU := G.incidentSeed_subset_of_overlap V U seed' seed hV x hx' hx v₀ hv₀' hv₀
  apply Subtype.ext
  funext e
  by_cases hs : G.src e ∈ U
  · exact (hx e (Or.inl hs)).symm.trans (hx' e (Or.inl (hUV hs)))
  · have hu : e ∉ G.internalEdges U := by simp [internalEdges, hs]
    have hv : e ∉ G.internalEdges V := by
      simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => hs (hVU h.1)
    rw [seed.2 e hu, seed'.2 e hv]
theorem selectedSeed_overlap_incompatible (G : FiniteMultiGraph) (U V : Finset G.Vertex)
    (seed : G.internalCycleSpace U) (seed' : G.internalCycleSpace V)
    (hU : ((G.selectedGraph seed.1.1).induce (↑U : Set G.Vertex)).Connected)
    (hV : ((G.selectedGraph seed'.1.1).induce (↑V : Set G.Vertex)).Connected)
    (hdU : ∀ v ∈ U, G.selectedDegree seed.1.1 v = 2)
    (hdV : ∀ v ∈ V, G.selectedDegree seed'.1.1 v = 2)
    (hdegreeU : ∀ v ∈ U, G.degree v ≤ 3) (hdegreeV : ∀ v ∈ V, G.degree v ≤ 3)
    (hne : seed.1 ≠ seed'.1) (hoverlap : ¬ Disjoint U V) (x : G.CycleSpace) :
    ¬ (G.SelectedSeed seed.1 x ∧ G.SelectedSeed seed'.1 x) := by
  rintro ⟨hx, hx'⟩
  obtain ⟨v₀, hv₀, hv₀'⟩ := Finset.not_disjoint_iff.mp hoverlap
  apply hne
  exact G.incidentSeed_eq_of_joint_overlap U V seed seed' hU hV x
    ((G.selectedSeed_iff_incidentSeed U seed hdU hdegreeU x).mp hx)
    ((G.selectedSeed_iff_incidentSeed V seed' hdV hdegreeV x).mp hx') v₀ hv₀ hv₀'
end Erdos1016.FiniteMultiGraph
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.FiniteMultiGraph.ConnectedContraction
open BoundaryTrace
variable (G : FiniteMultiGraph) {Q : Type*} [Fintype Q] (fiber : G.Vertex → Q)
local instance contractionDecidable (p : Prop) : Decidable p := Classical.propDecidable p
abbrev CrossingEdge := {e : G.Edge // fiber (G.src e) ≠ fiber (G.dst e)}
def vertexEquiv : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
def edgeEquiv : CrossingEdge G fiber ≃ Fin (Fintype.card (CrossingEdge G fiber)) :=
  Fintype.equivFin _
def quotient : FiniteMultiGraph where
  vertexCount := Fintype.card Q
  edgeCount := Fintype.card (CrossingEdge G fiber)
  src e := vertexEquiv (fiber (G.src ((edgeEquiv G fiber).symm e).1))
  dst e := vertexEquiv (fiber (G.dst ((edgeEquiv G fiber).symm e).1))
def projectWord : G.EdgeWord →ₗ[F₂] (quotient G fiber).EdgeWord where
  toFun x e := x ((edgeEquiv G fiber).symm e).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def fiberSum (y : G.Demand) (q : Q) : F₂ :=
  ∑ v, if fiber v = q then y v else 0
omit [Fintype Q] in
private theorem endpoint_fiber_sum (a : G.Vertex) (z : F₂) (q : Q) :
    (∑ v, if fiber v = q then (if a = v then z else 0) else 0) =
      if fiber a = q then z else 0 := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    simp [Ne.symm hba]
  · simp
theorem fiberSum_boundary (x : G.EdgeWord) (q : Q) :
    fiberSum G fiber (G.boundary x) q =
      ∑ e, ((if fiber (G.src e) = q then x e else 0) +
        (if fiber (G.dst e) = q then x e else 0)) := by
  unfold fiberSum boundary
  dsimp
  have hpoint (v : G.Vertex) :
      (if fiber v = q then ∑ e, ((if G.src e = v then x e else 0) +
        (if G.dst e = v then x e else 0)) else 0) =
      ∑ e, ((if fiber v = q then (if G.src e = v then x e else 0) else 0) +
        (if fiber v = q then (if G.dst e = v then x e else 0) else 0)) := by
    by_cases h : fiber v = q <;> simp [h]
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib, endpoint_fiber_sum]
theorem boundary_projectWord (x : G.EdgeWord) (q : Q) :
    (quotient G fiber).boundary (projectWord G fiber x) (vertexEquiv q) =
      fiberSum G fiber (G.boundary x) q := by
  rw [fiberSum_boundary]
  let term : G.Edge → F₂ := fun e =>
    (if fiber (G.src e) = q then x e else 0) +
    (if fiber (G.dst e) = q then x e else 0)
  have hinternal : (∑ e : {e : G.Edge // ¬ fiber (G.src e) ≠ fiber (G.dst e)}, term e.1) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have hs : fiber (G.src e.1) = fiber (G.dst e.1) := not_not.mp e.2
    simp [term, hs, bit_add_self]
  have hsum := Fintype.sum_subtype_add_sum_subtype
    (fun e : G.Edge => fiber (G.src e) ≠ fiber (G.dst e)) term
  rw [hinternal, add_zero] at hsum
  calc
    _ = ∑ e : CrossingEdge G fiber, term e.1 := by
      change (∑ e : (quotient G fiber).Edge, _) = _
      apply Fintype.sum_equiv (edgeEquiv G fiber).symm
      intro e
      simp [quotient, projectWord, term]; rfl
    _ = _ := hsum
def project : G.CycleSpace →ₗ[F₂] (quotient G fiber).CycleSpace where
  toFun x := ⟨projectWord G fiber x.1, by
    rw [LinearMap.mem_ker]
    funext q
    obtain ⟨q, rfl⟩ := vertexEquiv.surjective q
    rw [boundary_projectWord]
    have hx : G.boundary x.1 = 0 := x.2
    simp [hx, fiberSum]; rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def ConnectedFibers : Prop :=
  ∀ q : Q, (G.toSimpleGraph.induce {v | fiber v = q}).Connected
def fiberRoot (h : ConnectedFibers G fiber) (q : Q) : {v : G.Vertex // fiber v = q} :=
  Classical.choice (h q).nonempty
def fiberRoute (h : ConnectedFibers G fiber) (v : G.Vertex) :
    (G.toSimpleGraph.induce {u | fiber u = fiber v}).Walk
      (fiberRoot G fiber h (fiber v)) ⟨v, rfl⟩ :=
  Classical.choice ((h (fiber v)).preconnected _ _)
def includeFiber (q : Q) : G.toSimpleGraph.induce {v | fiber v = q} →g G.toSimpleGraph :=
  (SimpleGraph.Embedding.induce (G := G.toSimpleGraph) {v | fiber v = q}).toHom
theorem walkWord_fiber_crossing (q : Q) {u v : {v : G.Vertex // fiber v = q}}
    (p : (G.toSimpleGraph.induce {v | fiber v = q}).Walk u v)
    (e : CrossingEdge G fiber) :
    G.walkWord (p.map (includeFiber G fiber q)) e.1 = 0 := by
  induction p with
  | nil => rfl
  | @cons a b c hab p ih =>
      let ha := (includeFiber G fiber q).map_adj hab
      have hc : fiber (G.src (G.edgeForAdj ha)) = fiber (G.dst (G.edgeForAdj ha)) := by
        rcases G.edgeForAdj_endpoints ha with ht | ht
        · rw [ht.1, ht.2]
          exact a.2.trans b.2.symm
        · rw [ht.1, ht.2]
          exact b.2.trans a.2.symm
      have he : e.1 ≠ G.edgeForAdj ha := fun he => e.2 (he ▸ hc)
      rw [SimpleGraph.Walk.map_cons, walkWord]
      change (Pi.single (G.edgeForAdj ha) (1 : F₂) : G.EdgeWord) e.1 + _ = (0 : F₂)
      simp [Pi.single_apply, he, ih]
def extendWord (y : (quotient G fiber).EdgeWord) : G.EdgeWord :=
  fun e => if h : fiber (G.src e) ≠ fiber (G.dst e) then y (edgeEquiv G fiber ⟨e, h⟩) else 0
@[simp] theorem projectWord_extendWord (y : (quotient G fiber).EdgeWord) :
    projectWord G fiber (extendWord G fiber y) = y := by
  funext e
  simp [projectWord, extendWord, ((edgeEquiv G fiber).symm e).2]
  exact congrArg y (Equiv.apply_symm_apply _ _)
def repairWord (h : ConnectedFibers G fiber) (b : G.Demand) : G.EdgeWord :=
  ∑ v, b v • G.walkWord ((fiberRoute G fiber h v).map (includeFiber G fiber (fiber v)))
theorem projectWord_repairWord (h : ConnectedFibers G fiber) (b : G.Demand) :
    projectWord G fiber (repairWord G fiber h b) = 0 := by
  funext e
  change (∑ v, b v • G.walkWord ((fiberRoute G fiber h v).map
    (includeFiber G fiber (fiber v)))) ((edgeEquiv G fiber).symm e).1 = 0
  simp only [Finset.sum_apply, Pi.smul_apply, walkWord_fiber_crossing, smul_zero,
    Finset.sum_const_zero]
theorem boundary_repairWord (h : ConnectedFibers G fiber) (b : G.Demand)
    (hb : ∀ q, fiberSum G fiber b q = 0) :
    G.boundary (repairWord G fiber h b) = b := by
  have hroot : (∑ v, b v • G.vertexUnit (fiberRoot G fiber h (fiber v)).1) =
      ∑ q, fiberSum G fiber b q • G.vertexUnit (fiberRoot G fiber h q).1 := by
    unfold fiberSum
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.sum_eq_single (fiber v)]
    · simp
    · intro q hq hqv
      simp [Ne.symm hqv]
    · simp
  have hunits : (∑ v, b v • G.vertexUnit v) = b := by
    funext u
    simp [vertexUnit, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  unfold repairWord
  rw [map_sum]
  simp_rw [map_smul, boundary_walkWord, smul_add]
  rw [Finset.sum_add_distrib]
  change (∑ v, b v • G.vertexUnit (fiberRoot G fiber h (fiber v)).1) +
    (∑ v, b v • G.vertexUnit v) = b
  rw [hroot, hunits]
  simp [hb]
theorem project_surjective (h : ConnectedFibers G fiber) :
    Function.Surjective (project G fiber) := by
  intro y
  let x := extendWord G fiber y.1
  let b := G.boundary x
  have hb : ∀ q, fiberSum G fiber b q = 0 := by
    intro q
    rw [← boundary_projectWord]
    change (quotient G fiber).boundary (projectWord G fiber (extendWord G fiber y.1)) _ = 0
    rw [projectWord_extendWord]
    exact congrFun y.2 _
  have heven : G.boundary (x + repairWord G fiber h b) = 0 := by
    rw [map_add, boundary_repairWord G fiber h b hb]
    exact word_add_self b
  refine ⟨⟨x + repairWord G fiber h b, heven⟩, ?_⟩
  apply Subtype.ext
  change projectWord G fiber (x + repairWord G fiber h b) = y.1
  rw [map_add, projectWord_repairWord, add_zero]
  exact projectWord_extendWord G fiber y.1
theorem density_project (h : ConnectedFibers G fiber)
    (P : (quotient G fiber).CycleSpace → Prop) :
    Finite.density (fun x : G.CycleSpace => P (project G fiber x)) = Finite.density P :=
  density_surjective_linear (project G fiber) (project_surjective G fiber h) P
theorem reachable_of_walk {u v : G.Vertex} (p : G.toSimpleGraph.Walk u v) :
    (quotient G fiber).toSimpleGraph.Reachable (vertexEquiv (fiber u))
      (vertexEquiv (fiber v)) := by
  induction p with
  | nil => exact .refl _
  | @cons a b c hab p ih =>
      have hstep : (quotient G fiber).toSimpleGraph.Reachable
          (vertexEquiv (fiber a)) (vertexEquiv (fiber b)) := by
        by_cases hsame : fiber a = fiber b
        · rw [hsame]; exact .refl _
        · obtain ⟨e, he⟩ := hab.2
          have hcross : fiber (G.src e) ≠ fiber (G.dst e) := by
            rcases he with h | h
            · simpa only [h.1, h.2] using hsame
            · simpa only [h.1, h.2] using Ne.symm hsame
          apply SimpleGraph.Adj.reachable
          refine ⟨fun heq => hsame (vertexEquiv.injective heq), edgeEquiv G fiber ⟨e, hcross⟩, ?_⟩
          rcases he with h | h
          · left
            simp [quotient, h.1, h.2]
          · right
            simp [quotient, h.1, h.2]
      exact hstep.trans ih
theorem quotient_connected (hG : G.toSimpleGraph.Connected)
    (h : ConnectedFibers G fiber) : (quotient G fiber).toSimpleGraph.Connected := by
  letI : Nonempty (quotient G fiber).Vertex := by
    obtain ⟨v⟩ := hG.nonempty
    exact ⟨vertexEquiv (fiber v)⟩
  refine ⟨?_⟩
  intro a b
  obtain ⟨qa, rfl⟩ := vertexEquiv.surjective a
  obtain ⟨qb, rfl⟩ := vertexEquiv.surjective b
  obtain ⟨p⟩ := hG.preconnected (fiberRoot G fiber h qa).1 (fiberRoot G fiber h qb).1
  have hp := reachable_of_walk G fiber p
  simpa only [(fiberRoot G fiber h qa).2, (fiberRoot G fiber h qb).2] using hp
end Erdos1016.FiniteMultiGraph.ConnectedContraction
end
end
section
private lemma connected_induce_supp_m66 {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) : (G.induce c.supp).Connected :=
  { preconnected := fun u v => by
      classical
      obtain ⟨p⟩ := c.reachable_of_mem_supp u.2 v.2
      exact ⟨p.induce c.supp fun w hw => by
        have : G.Reachable u.1 w := ⟨p.takeUntil w hw⟩
        have heq := SimpleGraph.ConnectedComponent.eq.2 this
        exact (c.mem_supp_iff w).mpr (heq.symm.trans ((c.mem_supp_iff u.1).mp u.2))⟩
    nonempty := by
      obtain ⟨v, hv⟩ := c.nonempty_supp
      exact ⟨⟨v, hv⟩⟩ }
noncomputable section
open scoped BigOperators
namespace Erdos1016.TerminalForest
variable {V : Type*} [Fintype V]
local instance terminalForestDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p
local instance componentFintype (G : SimpleGraph V) : Fintype G.ConnectedComponent :=
  Fintype.ofSurjective G.connectedComponentMk Quot.mk_surjective
theorem tree_branch_card_add_two_le_leaf_card
    (G : SimpleGraph V) (hG : G.IsTree) (hV : 2 ≤ Fintype.card V) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card + 2 ≤
      (Finset.univ.filter (fun v => G.degree v = 1)).card := by
  have hpos (v : V) : 1 ≤ G.degree v := by
    obtain ⟨w, hw⟩ : ∃ w : V, w ≠ v := by
      by_contra hn
      have hall : ∀ w : V, w = v := by simpa using hn
      have : Subsingleton V := ⟨fun a b => (hall a).trans (hall b).symm⟩
      have := (Fintype.card_le_one_iff_subsingleton (α := V)).2 this
      omega
    obtain ⟨p⟩ := hG.isConnected v w
    cases p with
    | nil => exact (hw rfl).elim
    | cons hadj p =>
      exact (G.degree_pos_iff_exists_adj v).2 ⟨_, hadj⟩
  have hpoint (v : V) :
      2 + (if 3 ≤ G.degree v then 1 else 0) ≤
        G.degree v + (if G.degree v = 1 then 1 else 0) := by
    have := hpos v
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hpoint v)
  have hdegree := G.sum_degrees_eq_twice_card_edges
  have hcard := hG.card_edgeFinset
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Finset.card_filter] at hsum
  omega
theorem tree_branch_card_le_leaf_card (G : SimpleGraph V) (hG : G.IsTree) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card ≤
      (Finset.univ.filter (fun v => G.degree v = 1)).card := by
  by_cases hV : 2 ≤ Fintype.card V
  · exact (Nat.le_add_right _ _).trans
      (tree_branch_card_add_two_le_leaf_card G hG hV)
  · have hempty : Finset.univ.filter (fun v => 3 ≤ G.degree v) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hdegree := G.degree_lt_card_verts v
      have hbranch := (Finset.mem_filter.mp hv).2
      omega
    simp [hempty]
theorem component_degree (G : SimpleGraph V) (c : G.ConnectedComponent)
    (v : c.supp) : (G.induce c.supp).degree v = G.degree v.1 := by
  apply G.degree_induce_of_neighborSet_subset
  intro w hw
  exact (c.mem_supp_congr_adj hw).mp v.2
theorem sum_component_filter_card (G : SimpleGraph V) (P : V → Prop)
    [DecidablePred P] :
    (∑ c : G.ConnectedComponent,
      (Finset.univ.filter (fun v : c.supp => P v.1)).card) =
        (Finset.univ.filter P).card := by
  let e : (Σ c : G.ConnectedComponent, {v : c.supp // P v.1}) ≃ {v : V // P v} :=
    { toFun := fun z => ⟨z.2.1.1, z.2.2⟩
      invFun := fun v => ⟨G.connectedComponentMk v.1,
        ⟨⟨v.1, by simp [SimpleGraph.ConnectedComponent.mem_supp_iff]⟩, v.2⟩⟩
      left_inv := by
        rintro ⟨c, ⟨⟨v, hv⟩, hp⟩⟩
        have hc : G.connectedComponentMk v = c :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff c v).1 hv
        subst c
        rfl
      right_inv := by intro v; rfl }
  simpa only [Fintype.card_sigma, Fintype.card_subtype] using Fintype.card_congr e
theorem branch_card_le_leaf_card (G : SimpleGraph V) (hG : G.IsAcyclic) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card ≤
      (Finset.univ.filter (fun v => G.degree v = 1)).card := by
  have hcomponent (c : G.ConnectedComponent) :
      (Finset.univ.filter (fun v : c.supp => 3 ≤ G.degree v.1)).card ≤
        (Finset.univ.filter (fun v : c.supp => G.degree v.1 = 1)).card := by
    have htree : (G.induce c.supp).IsTree := by
      refine ⟨connected_induce_supp_m66 c, ?_⟩
      intro v p hp
      let emb : G.induce c.supp ↪g G := SimpleGraph.Embedding.induce c.supp
      exact hG (p.map emb.toHom) (hp.map emb.injective)
    have h1 := tree_branch_card_le_leaf_card (G.induce c.supp) htree
    have hd : ∀ v : c.supp, (G.induce c.supp).degree v = G.degree v.1 := fun v => component_degree G c v
    convert h1 using 1
    · refine congrArg Finset.card (Finset.ext fun v => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hd v) ▸ Iff.rfl
    · refine congrArg Finset.card (Finset.ext fun v => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hd v) ▸ Iff.rfl
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hcomponent c)
  calc
    _ = ∑ c : G.ConnectedComponent,
        (Finset.univ.filter (fun v : c.supp => 3 ≤ G.degree v.1)).card :=
      (sum_component_filter_card G (fun v => 3 ≤ G.degree v)).symm
    _ ≤ ∑ c : G.ConnectedComponent,
        (Finset.univ.filter (fun v : c.supp => G.degree v.1 = 1)).card := hsum
    _ = _ := sum_component_filter_card G (fun v => G.degree v = 1)
theorem branch_card_le_terminal_card (G : SimpleGraph V) (hG : G.IsAcyclic)
    (terminals : Finset V) (hleaf : ∀ v, G.degree v = 1 → v ∈ terminals) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card ≤ terminals.card := by
  refine (branch_card_le_leaf_card G hG).trans (Finset.card_le_card ?_)
  intro v hv
  exact hleaf v (Finset.mem_filter.mp hv).2
def span (G : SimpleGraph V) (terminals : Finset V) : SimpleGraph V where
  Adj u v := ∃ a ∈ terminals, ∃ b ∈ terminals, ∃ p : G.Walk a b,
    p.IsPath ∧ p.toSubgraph.Adj u v
  symm := by
    constructor
    rintro u v ⟨a, ha, b, hb, p, hp, huv⟩
    exact ⟨a, ha, b, hb, p, hp, huv.symm⟩
  loopless := by
    constructor
    rintro u ⟨a, ha, b, hb, p, hp, huu⟩
    exact G.loopless.irrefl u huu.adj_sub
omit [Fintype V] in
theorem span_le (G : SimpleGraph V) (terminals : Finset V) :
    span G terminals ≤ G := by
  rintro u v ⟨a, ha, b, hb, p, hp, huv⟩
  exact huv.adj_sub
omit [Fintype V] in
theorem span_isAcyclic (G : SimpleGraph V) (hG : G.IsAcyclic)
    (terminals : Finset V) : (span G terminals).IsAcyclic := by
  intro u p hp
  let f : span G terminals →g G :=
    { toFun := id, map_rel' := by intro a b hab; exact span_le G terminals hab }
  exact hG (p.map f) (hp.map (by intro a b hab; exact hab))
theorem span_leaf_mem (G : SimpleGraph V) (terminals : Finset V) (u : V)
    (hdegree : (span G terminals).degree u = 1) : u ∈ terminals := by
  let H := span G terminals
  obtain ⟨v, hv⟩ := (H.degree_pos_iff_exists_adj u).1 (by
    change 0 < (span G terminals).degree u
    omega)
  obtain ⟨a, ha, b, hb, p, hp, huv⟩ := hv
  by_contra hu
  have hua : u ≠ a := by rintro rfl; exact hu ha
  have hub : u ≠ b := by rintro rfl; exact hu hb
  obtain ⟨i, hi, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
    (SimpleGraph.Walk.mem_support_of_adj_toSubgraph huv)
  have hi0 : i ≠ 0 := by
    intro hz
    simp only [hz, SimpleGraph.Walk.getVert_zero] at hi
    exact hua hi.symm
  have hilt : i < p.length := by
    by_contra hn
    have heq : i = p.length := by omega
    simp only [heq, SimpleGraph.Walk.getVert_length] at hi
    exact hub hi.symm
  have hprev : H.Adj u (p.getVert (i - 1)) := by
    refine ⟨a, ha, b, hb, p, hp, ?_⟩
    have h := (p.toSubgraph_adj_getVert (by omega : i - 1 < p.length)).symm
    have heq : i - 1 + 1 = i := by omega
    simpa only [heq, hi] using h
  have hnext : H.Adj u (p.getVert (i + 1)) := by
    refine ⟨a, ha, b, hb, p, hp, ?_⟩
    simpa only [hi] using p.toSubgraph_adj_getVert hilt
  have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
    intro heq
    have := hp.getVert_injOn (by simp only [Set.mem_setOf_eq]; omega)
      (by simp only [Set.mem_setOf_eq]; omega) heq
    omega
  have hpair : {p.getVert (i - 1), p.getVert (i + 1)} ⊆ H.neighborFinset u := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact (H.mem_neighborFinset _ _).mpr hprev
    · exact (H.mem_neighborFinset _ _).mpr hnext
  have htwo : 2 ≤ H.degree u := by
    have hcard := Finset.card_le_card hpair
    simpa [hne] using hcard
  change H.degree u = 1 at hdegree
  omega
theorem span_branch_card_le (G : SimpleGraph V) (hG : G.IsAcyclic)
    (terminals : Finset V) :
    (Finset.univ.filter (fun v => 3 ≤ (span G terminals).degree v)).card ≤
      terminals.card :=
  branch_card_le_terminal_card _ (span_isAcyclic G hG terminals) terminals
    (span_leaf_mem G terminals)
omit [Fintype V] in
theorem routes_intersect_only_at_start (G : SimpleGraph V) (hG : G.IsAcyclic)
    {w a b : V} (p : G.Walk w a) (q : G.Walk w b)
    (hp : p.IsPath) (hq : q.IsPath) (hfirst : p.snd ≠ q.snd)
    {x : V} (hxp : x ∈ p.support) (hxq : x ∈ q.support) : x = w := by
  by_contra hne
  have heq : p.takeUntil x hxp = q.takeUntil x hxq :=
    congrArg Subtype.val (hG.path_unique
      ⟨p.takeUntil x hxp, hp.takeUntil hxp⟩
      ⟨q.takeUntil x hxq, hq.takeUntil hxq⟩)
  have hsnd := congrArg SimpleGraph.Walk.snd heq
  rw [SimpleGraph.Walk.snd_takeUntil hne p hxp,
    SimpleGraph.Walk.snd_takeUntil hne q hxq] at hsnd
  exact hfirst hsnd
omit [Fintype V] in
theorem joined_routes_isPath (G : SimpleGraph V) (hG : G.IsAcyclic)
    {w a b : V} (p : G.Walk w a) (q : G.Walk w b)
    (hp : p.IsPath) (hq : q.IsPath) (hfirst : p.snd ≠ q.snd) :
    (p.reverse.append q).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [SimpleGraph.Walk.support_append, List.nodup_append]
  refine ⟨hp.reverse.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hxp y hxq hxy
  subst y
  have hx : x = w := routes_intersect_only_at_start G hG p q hp hq hfirst
    (by simpa using hxp) (List.mem_of_mem_tail hxq)
  have hn : w ∉ q.support.tail := by
    have hn := hq.support_nodup
    rw [q.support_eq_cons, List.nodup_cons] at hn
    exact hn.1
  exact hn (hx ▸ hxq)
omit [Fintype V] in
theorem span_adj_of_two_terminal_routes (G : SimpleGraph V) (hG : G.IsAcyclic)
    (terminals : Finset V) {w a b : V} (ha : a ∈ terminals) (hb : b ∈ terminals)
    (p : G.Walk w a) (q : G.Walk w b) (hp : p.IsPath) (hq : q.IsPath)
    (hpnontrivial : ¬ p.Nil) (hfirst : p.snd ≠ q.snd) :
    (span G terminals).Adj w p.snd := by
  refine ⟨a, ha, b, hb, p.reverse.append q,
    joined_routes_isPath G hG p q hp hq hfirst, ?_⟩
  rw [SimpleGraph.Walk.toSubgraph_append, SimpleGraph.Walk.toSubgraph_reverse]
  exact Or.inl (p.toSubgraph_adj_snd hpnontrivial)
theorem route_card_le_span_degree {ι : Type*} [Fintype ι] [Nontrivial ι]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (terminals : Finset V)
    (w : V) (terminal : ι → V) (hterminal : ∀ i, terminal i ∈ terminals)
    (route : ∀ i, G.Walk w (terminal i)) (hpath : ∀ i, (route i).IsPath)
    (hnontrivial : ∀ i, ¬ (route i).Nil)
    (hfirst : Function.Injective (fun i => (route i).snd)) :
    Fintype.card ι ≤ (span G terminals).degree w := by
  let f : ι → (span G terminals).neighborSet w := fun i => ⟨(route i).snd, by
    obtain ⟨j, hji⟩ := exists_ne i
    exact span_adj_of_two_terminal_routes G hG terminals
      (hterminal i) (hterminal j) (route i) (route j) (hpath i) (hpath j)
      (hnontrivial i) (fun heq => hji (hfirst heq).symm)⟩
  have hinj : Function.Injective f := by
    intro i j hij
    exact hfirst (congrArg Subtype.val hij)
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using
    Fintype.card_le_of_injective f hinj
omit [Fintype V] in
theorem reachable_of_adj_reachable (G H : SimpleGraph V)
    (h : ∀ u v, G.Adj u v → H.Reachable u v) {a b : V}
    (hab : G.Reachable a b) : H.Reachable a b := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons huv p ih => exact (h _ _ huv).trans ih
omit [Fintype V] in
theorem reachable_deleteEdge_of_not_bridge (G : SimpleGraph V) {x y : V}
    (hn : ¬ G.IsBridge s(x,y)) {a b : V} (hab : G.Reachable a b) :
    (G.deleteEdges {s(x,y)}).Reachable a b := by
  apply reachable_of_adj_reachable G _ ?_ hab
  intro u v huv
  by_cases he : s(u,v) = s(x,y)
  · have hxy : G.Adj x y := by
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
    have hreach : (G.deleteEdges {s(x,y)}).Reachable x y := by
      simpa only [SimpleGraph.isBridge_iff, hxy, true_and, not_not,
        SimpleGraph.deleteEdges] using hn
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hreach
    · exact hreach.symm
  · apply SimpleGraph.Adj.reachable
    simpa [SimpleGraph.deleteEdges, he] using huv
theorem exists_spanning_forest (G : SimpleGraph V) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.IsAcyclic ∧
      ∀ u v, G.Reachable u v → F.Reachable u v := by
  let P : SimpleGraph V → Prop := fun F =>
    ∀ u v, G.Reachable u v → F.Reachable u v
  have hPG : P G := fun _ _ h => h
  classical
  let cand : Finset (SimpleGraph V) :=
    Finset.univ.filter fun F : SimpleGraph V => F ≤ G ∧ P F
  obtain ⟨F, hF_mem, hF_card⟩ :=
    Finset.exists_min_image cand (fun H => H.edgeFinset.card)
      ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hPG⟩⟩
  obtain ⟨_, hFG, hPF⟩ := Finset.mem_filter.mp hF_mem
  have hmin : Minimal P F := ⟨hPF, fun H hPH hHF => by
    have hH_mem : H ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHF.trans hFG, hPH⟩
    have hle := hF_card H hH_mem
    have hsub : H.edgeFinset ⊆ F.edgeFinset := by
      intro e he
      exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hHF (SimpleGraph.mem_edgeFinset.mp he))
    have heq : H.edgeFinset = F.edgeFinset := Finset.eq_of_subset_of_card_le hsub hle
    have hEq : H = F := SimpleGraph.edgeSet_injective (by
      ext e
      simpa only [SimpleGraph.mem_edgeFinset] using Finset.ext_iff.mp heq e)
    exact hEq ▸ le_rfl⟩
  refine ⟨F, hFG, ?_, hPF⟩
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro x y hxy
  by_contra hn
  have hdel : P (F.deleteEdges {s(x,y)}) := by
    intro u v huv
    exact reachable_deleteEdge_of_not_bridge F hn (hmin.prop u v huv)
  apply hmin.not_prop_of_lt ?_ hdel
  simpa [SimpleGraph.deleteEdges, ← SimpleGraph.edgeSet_ssubset_edgeSet] using hxy
end Erdos1016.TerminalForest
end
end
section
noncomputable section
namespace Erdos1016.ExceptionalPartners
variable {V : Type*} [Fintype V]
local instance exceptionalDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance componentFintype (G : SimpleGraph V) : Fintype G.ConnectedComponent :=
  Fintype.ofSurjective G.connectedComponentMk Quot.mk_surjective
abbrev DeletedVertex (w : V) := {v : V // v ≠ w}
def deleted (G : SimpleGraph V) (w : V) : SimpleGraph (DeletedVertex w) :=
  G.induce {v | v ≠ w}
def TerminalBranch (G : SimpleGraph V) (terminals : Finset V) (w : V) :=
  {c : (deleted G w).ConnectedComponent //
    ∃ t : DeletedVertex w, t.1 ∈ terminals ∧
      (deleted G w).connectedComponentMk t = c ∧ G.Reachable w t.1}
instance terminalBranchFintype (G : SimpleGraph V) (terminals : Finset V) (w : V) :
    Fintype (TerminalBranch G terminals w) := inferInstanceAs
      (Fintype {c : (deleted G w).ConnectedComponent //
        ∃ t : DeletedVertex w, t.1 ∈ terminals ∧
          (deleted G w).connectedComponentMk t = c ∧ G.Reachable w t.1})
def restrictWalk (G : SimpleGraph V) (S : Set V) {u v : V}
    (p : G.Walk u v) (hu : u ∈ S) (hv : v ∈ S)
    (hsupport : ∀ z ∈ p.support, z ∈ S) :
    (G.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction p with
  | nil => exact .nil
  | @cons a b c hab tail ih =>
      have hb : b ∈ S := hsupport b (by simp)
      exact .cons (show (G.induce S).Adj ⟨a, hu⟩ ⟨b, hb⟩ from hab)
        (ih hb hv (fun z hz => hsupport z (by simp [hz])))
omit [Fintype V] in
theorem first_component_eq_terminal (G F : SimpleGraph V) (hFG : F ≤ G)
    {w t : V} (ht : t ≠ w) (p : F.Walk w t) (hp : p.IsPath) :
    ∃ hs : p.snd ≠ w,
      (deleted G w).connectedComponentMk ⟨p.snd, hs⟩ =
        (deleted G w).connectedComponentMk ⟨t, ht⟩ := by
  cases p with
  | nil => exact (ht rfl).elim
  | @cons w u t hwu p =>
      have hparts := (SimpleGraph.Walk.cons_isPath_iff hwu p).mp hp
      have hu : u ≠ w := hwu.ne.symm
      refine ⟨by simpa using hu, ?_⟩
      have hsupport : ∀ z ∈ (p.map (SimpleGraph.Hom.ofLE hFG)).support, z ≠ w := by
        intro z hz
        have hz' : z ∈ p.support := by simpa using hz
        intro heq
        exact hparts.2 (heq ▸ hz')
      let q := restrictWalk G {z | z ≠ w}
        (p.map (SimpleGraph.Hom.ofLE hFG)) hu ht hsupport
      have hq := SimpleGraph.ConnectedComponent.sound q.reachable
      have hsnd : (SimpleGraph.Walk.cons hwu p).snd = u := SimpleGraph.Walk.snd_cons p hwu
      have : (⟨(SimpleGraph.Walk.cons hwu p).snd, by simpa using hu⟩ : DeletedVertex w) = ⟨u, hu⟩ :=
        Subtype.ext hsnd
      rw [this]
      exact hq
omit [Fintype V] in
theorem terminalBranch_condition_iff (G : SimpleGraph V) (terminals : Finset V)
    (w : V) (c : (deleted G w).ConnectedComponent) :
    (∃ t : DeletedVertex w, t.1 ∈ terminals ∧
      (deleted G w).connectedComponentMk t = c ∧ G.Reachable w t.1) ↔
    (∃ t : DeletedVertex w, t.1 ∈ terminals ∧
      (deleted G w).connectedComponentMk t = c) ∧
    (∃ u : DeletedVertex w, G.Adj w u.1 ∧
      (deleted G w).connectedComponentMk u = c) := by
  constructor
  · rintro ⟨t, ht, hc, hr⟩
    obtain ⟨p, hp⟩ := hr.exists_isPath
    obtain ⟨hs, hcomp⟩ := first_component_eq_terminal G G le_rfl t.2 p hp
    have hn : ¬ p.Nil := fun h => t.2 h.eq.symm
    exact ⟨⟨t, ht, hc⟩, ⟨⟨p.snd, hs⟩,
      (p.toSubgraph_adj_snd hn).adj_sub, hcomp.trans hc⟩⟩
  · rintro ⟨⟨t, ht, hc⟩, ⟨u, hu, huc⟩⟩
    have hreach : (deleted G w).Reachable u t :=
      SimpleGraph.ConnectedComponent.exact (huc.trans hc.symm)
    let inc : deleted G w →g G := (SimpleGraph.Embedding.induce (G := G) {z | z ≠ w}).toHom
    exact ⟨t, ht, hc, hu.reachable.trans (hreach.map inc)⟩
theorem terminalBranch_card_le_span_degree
    (G F : SimpleGraph V) (hFG : F ≤ G) (hF : F.IsAcyclic)
    (hreach : ∀ u v, G.Reachable u v → F.Reachable u v)
    (terminals : Finset V) (w : V)
    (hthree : 3 ≤ Nat.card (TerminalBranch G terminals w)) :
    Nat.card (TerminalBranch G terminals w) ≤
      (TerminalForest.span F terminals).degree w := by
  let B := TerminalBranch G terminals w
  have hcard : 3 ≤ Fintype.card B := by simpa only [Nat.card_eq_fintype_card] using hthree
  letI : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  choose t ht hcomp hconnected using fun c : B => c.2
  choose p hp using fun c : B => (hreach w (t c).1 (hconnected c)).exists_isPath
  have hnontrivial (c : B) : ¬ (p c).Nil := by
    intro hn
    exact (t c).2 hn.eq.symm
  have hfirst : Function.Injective (fun c : B => (p c).snd) := by
    intro c d heq
    obtain ⟨hc, hpc⟩ := first_component_eq_terminal G F hFG (t c).2 (p c) (hp c)
    obtain ⟨hd, hpd⟩ := first_component_eq_terminal G F hFG (t d).2 (p d) (hp d)
    apply Subtype.ext
    calc
      c.1 = (deleted G w).connectedComponentMk (t c) := (hcomp c).symm
      _ = (deleted G w).connectedComponentMk ⟨(p c).snd, hc⟩ := hpc.symm
      _ = (deleted G w).connectedComponentMk ⟨(p d).snd, hd⟩ := by congr 1; exact Subtype.ext heq
      _ = (deleted G w).connectedComponentMk (t d) := hpd
      _ = d.1 := hcomp d
  simpa only [Nat.card_eq_fintype_card] using
    TerminalForest.route_card_le_span_degree F hF terminals w (fun c : B => (t c).1)
      ht p hp hnontrivial hfirst
theorem three_terminal_branches_card_le (G : SimpleGraph V) (terminals : Finset V) :
    (Finset.univ.filter (fun w =>
      3 ≤ Nat.card (TerminalBranch G terminals w))).card ≤ terminals.card := by
  obtain ⟨F, hFG, hF, hreach⟩ := TerminalForest.exists_spanning_forest G
  refine (Finset.card_le_card ?_).trans (TerminalForest.span_branch_card_le F hF terminals)
  intro w hw
  have hthree := (Finset.mem_filter.mp hw).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hthree.trans
    (terminalBranch_card_le_span_degree G F hFG hF hreach terminals w hthree)⟩
section Incidences
variable {ι : Type*} [Fintype ι]
def withLeaves (G : SimpleGraph V) (attach : ι → V) : SimpleGraph (V ⊕ ι) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr i => u = attach i
    | .inr i, .inl u => attach i = u
    | .inr _, .inr _ => False
  symm := by
    constructor
    intro a b hab
    cases a <;> cases b
    · exact G.symm.symm _ _ hab
    · exact hab.symm
    · exact hab.symm
    · exact hab
  loopless := by constructor; intro a; cases a; exact G.loopless.irrefl _; exact not_false
def leafTerminals : Finset (V ⊕ ι) :=
  Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
omit [Fintype V] in
@[simp] theorem leafTerminals_card : (leafTerminals (V := V) (ι := ι)).card =
    Fintype.card ι := by simp [leafTerminals]
omit [Fintype V] in
@[simp] theorem mem_leafTerminals (i : ι) :
    Sum.inr i ∈ leafTerminals (V := V) := by simp [leafTerminals]
def oldHom (G : SimpleGraph V) (attach : ι → V) : G →g withLeaves G attach where
  toFun := Sum.inl
  map_rel' := by intro a b hab; exact hab
def attachmentVertices (attach : ι → V) : Finset V := Finset.univ.image attach
def IncidenceLink (G : SimpleGraph V) (attach : ι → V) (w : V) :=
  {i : ι // attach i = w} ⊕ TerminalBranch G (attachmentVertices attach) w
instance incidenceLinkFintype (G : SimpleGraph V) (attach : ι → V) (w : V) :
    Fintype (IncidenceLink G attach w) := inferInstanceAs
      (Fintype ({i : ι // attach i = w} ⊕ TerminalBranch G (attachmentVertices attach) w))
def branchLabel (G : SimpleGraph V) (attach : ι → V) (w : V) :
    DeletedVertex (Sum.inl w : V ⊕ ι) → ι ⊕ (deleted G w).ConnectedComponent
  | ⟨.inl x, hx⟩ => .inr ((deleted G w).connectedComponentMk
      ⟨x, fun h => hx (congrArg Sum.inl h)⟩)
  | ⟨.inr i, _⟩ => if h : attach i = w then .inl i else
      .inr ((deleted G w).connectedComponentMk ⟨attach i, h⟩)
omit [Fintype V] [Fintype ι] in
theorem branchLabel_eq_of_adj (G : SimpleGraph V) (attach : ι → V) (w : V)
    (a b : DeletedVertex (Sum.inl w : V ⊕ ι))
    (hab : (deleted (withLeaves G attach) (Sum.inl w)).Adj a b) :
    branchLabel G attach w a = branchLabel G attach w b := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  cases a with
  | inl x =>
      cases b with
      | inl y =>
          apply congrArg Sum.inr
          exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hab
      | inr i =>
          have hxi : x = attach i := hab
          have hi : attach i ≠ w := by
            intro h
            exact ha (congrArg Sum.inl (hxi.trans h))
          simp only [branchLabel, dif_neg hi]
          congr 2
          exact Subtype.ext hxi
  | inr i =>
      cases b with
      | inl y =>
          have hiy : attach i = y := hab
          have hi : attach i ≠ w := by
            intro h
            exact hb (congrArg Sum.inl (hiy.symm.trans h))
          simp only [branchLabel, dif_neg hi]
          congr 2
          exact Subtype.ext hiy
      | inr j => exact False.elim hab
omit [Fintype V] [Fintype ι] in
theorem branchLabel_eq_of_reachable (G : SimpleGraph V) (attach : ι → V) (w : V)
    {a b : DeletedVertex (Sum.inl w : V ⊕ ι)}
    (hab : (deleted (withLeaves G attach) (Sum.inl w)).Reachable a b) :
    branchLabel G attach w a = branchLabel G attach w b := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => rfl
  | cons h p ih => exact (branchLabel_eq_of_adj G attach w _ _ h).trans ih
omit [Fintype V] in
theorem component_incidence (G : SimpleGraph V) (attach : ι → V) (w : V)
    (c : TerminalBranch G (attachmentVertices attach) w) :
    ∃ i : ι, ∃ hi : attach i ≠ w,
      (deleted G w).connectedComponentMk ⟨attach i, hi⟩ = c.1 ∧
        G.Reachable w (attach i) := by
  obtain ⟨t, ht, hc, hr⟩ := c.2
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht
  refine ⟨i, fun h => t.2 (hi.symm.trans h), ?_, ?_⟩
  · simpa only [hi] using hc
  · simpa only [hi] using hr
def linkTag (G : SimpleGraph V) (attach : ι → V) (w : V) :
    IncidenceLink G attach w → ι ⊕ (deleted G w).ConnectedComponent
  | .inl i => .inl i.1
  | .inr c => .inr c.1
omit [Fintype V] in
theorem linkTag_injective (G : SimpleGraph V) (attach : ι → V) (w : V) :
    Function.Injective (linkTag G attach w) := by
  intro a b hab
  cases a <;> cases b <;> simp only [linkTag, Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, Sum.inr_ne_inl] at hab
  · exact congrArg Sum.inl (Subtype.ext hab)
  · exact congrArg Sum.inr (Subtype.ext hab)
omit [Fintype V] in
theorem link_has_terminal (G : SimpleGraph V) (attach : ι → V) (w : V)
    (l : IncidenceLink G attach w) :
    ∃ i : ι,
      (withLeaves G attach).Reachable (Sum.inl w) (Sum.inr i) ∧
        branchLabel G attach w ⟨Sum.inr i, Sum.inr_ne_inl⟩ = linkTag G attach w l := by
  cases l with
  | inl i =>
      refine ⟨i.1, ?_, ?_⟩
      · exact SimpleGraph.Adj.reachable (show (withLeaves G attach).Adj
          (Sum.inl w) (Sum.inr i.1) from i.2.symm)
      · simp [branchLabel, linkTag, i.2]
  | inr c =>
      obtain ⟨i, hi, hc, hr⟩ := component_incidence G attach w c
      refine ⟨i, ?_, ?_⟩
      · exact (hr.map (oldHom G attach)).trans
          (SimpleGraph.Adj.reachable (show (withLeaves G attach).Adj
            (Sum.inl (attach i)) (Sum.inr i) from rfl))
      · simp [branchLabel, linkTag, hi, hc]
theorem incidenceLink_card_le_terminalBranch_card
    (G : SimpleGraph V) (attach : ι → V) (w : V) :
    Nat.card (IncidenceLink G attach w) ≤
      Nat.card (TerminalBranch (withLeaves G attach) leafTerminals (Sum.inl w)) := by
  choose i hreach hlabel using link_has_terminal G attach w
  let f : IncidenceLink G attach w →
      TerminalBranch (withLeaves G attach) leafTerminals (Sum.inl w) := fun l =>
    ⟨(deleted (withLeaves G attach) (Sum.inl w)).connectedComponentMk
      ⟨Sum.inr (i l), Sum.inr_ne_inl⟩,
      ⟨⟨Sum.inr (i l), Sum.inr_ne_inl⟩, mem_leafTerminals (i l), rfl, hreach l⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply linkTag_injective G attach w
    rw [← hlabel a, ← hlabel b]
    apply branchLabel_eq_of_reachable
    exact SimpleGraph.ConnectedComponent.exact (congrArg Subtype.val hab)
  exact Nat.card_le_card_of_injective f hf
theorem three_incidence_links_card_le (G : SimpleGraph V) (attach : ι → V) :
    (Finset.univ.filter (fun w => 3 ≤ Nat.card (IncidenceLink G attach w))).card ≤
      Fintype.card ι := by
  let S := Finset.univ.filter (fun w => 3 ≤ Nat.card (IncidenceLink G attach w))
  have hinj : Set.InjOn (Sum.inl : V → V ⊕ ι) ↑S :=
    Sum.inl_injective.injOn
  have hmap : ∀ w ∈ S, Sum.inl w ∈ Finset.univ.filter (fun z =>
      3 ≤ Nat.card (TerminalBranch (withLeaves G attach) leafTerminals z)) := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.trans
      (incidenceLink_card_le_terminalBranch_card G attach w)⟩
  exact (Finset.card_le_card_of_injOn Sum.inl hmap hinj).trans
    ((three_terminal_branches_card_le (withLeaves G attach) leafTerminals).trans_eq
      leafTerminals_card)
end Incidences
section Multigraph
def CutIncidence (M : FiniteMultiGraph) (v : M.Vertex) :=
  {e : M.Edge //
    (M.src e = v ∧ M.dst e ≠ v) ∨ (M.dst e = v ∧ M.src e ≠ v)}
instance cutIncidenceFintype (M : FiniteMultiGraph) (v : M.Vertex) :
    Fintype (CutIncidence M v) := inferInstanceAs
      (Fintype {e : M.Edge //
        (M.src e = v ∧ M.dst e ≠ v) ∨ (M.dst e = v ∧ M.src e ≠ v)})
def otherEndpoint (M : FiniteMultiGraph) (v : M.Vertex)
    (e : CutIncidence M v) : DeletedVertex v :=
  if hs : M.src e.1 = v then
    ⟨M.dst e.1, by rcases e.2 with h | h; exact h.2; exact (h.2 hs).elim⟩
  else ⟨M.src e.1, hs⟩
theorem otherEndpoint_eq_iff (M : FiniteMultiGraph) (v : M.Vertex)
    (e : CutIncidence M v) (w : DeletedVertex v) :
    (otherEndpoint M v e).1 = w.1 ↔
      (M.src e.1 = v ∧ M.dst e.1 = w.1) ∨
        (M.dst e.1 = v ∧ M.src e.1 = w.1) := by
  by_cases hs : M.src e.1 = v
  · have hdst : M.dst e.1 ≠ v := by
      rcases e.2 with h | h
      · exact h.2
      · exact (h.2 hs).elim
    simp [otherEndpoint, hs, hdst]
  · have hd : M.dst e.1 = v := by
      rcases e.2 with h | h
      · exact (hs h.1).elim
      · exact h.1
    simp [otherEndpoint, hs, hd]
def cutSizeAt (M : FiniteMultiGraph) (v : M.Vertex) : ℕ :=
  (Finset.univ.filter (fun e : M.Edge =>
    (M.src e = v ∧ M.dst e ≠ v) ∨ (M.dst e = v ∧ M.src e ≠ v))).card
theorem cutIncidence_card (M : FiniteMultiGraph) (v : M.Vertex) :
    Fintype.card (CutIncidence M v) = cutSizeAt M v := by
  unfold CutIncidence cutSizeAt
  convert Fintype.card_subtype (fun e : M.Edge =>
    (M.src e = v ∧ M.dst e ≠ v) ∨ (M.dst e = v ∧ M.src e ≠ v)) using 2
  exact Fintype.card_congr (Equiv.refl _)
def MultigraphLink (M : FiniteMultiGraph) (v : M.Vertex) (w : DeletedVertex v) :=
  IncidenceLink (deleted M.toSimpleGraph v) (otherEndpoint M v) w
theorem multigraph_three_links_card_le_cut (M : FiniteMultiGraph) (v : M.Vertex) :
    (Finset.univ.filter (fun w : DeletedVertex v =>
      3 ≤ Nat.card (MultigraphLink M v w))).card ≤ cutSizeAt M v := by
  exact (three_incidence_links_card_le (deleted M.toSimpleGraph v)
    (otherEndpoint M v)).trans_eq (cutIncidence_card M v)
theorem multigraph_family_card_le_cut {κ : Type*} (s : Finset κ)
    (M : FiniteMultiGraph) (v : M.Vertex) (vertex : κ → DeletedVertex v)
    (hinj : Set.InjOn vertex ↑s)
    (hlinks : ∀ i ∈ s, 3 ≤ Nat.card (MultigraphLink M v (vertex i))) :
    s.card ≤ cutSizeAt M v := by
  refine (Finset.card_le_card_of_injOn vertex ?_ hinj).trans
    (multigraph_three_links_card_le_cut M v)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlinks i hi⟩
end Multigraph
end Erdos1016.ExceptionalPartners
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.LinkCorrelation
open ExceptionalPartners
variable {V : Type*} [Fintype V]
local instance linkCorrelationDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p
local instance componentFintype (G : SimpleGraph V) : Fintype G.ConnectedComponent :=
  Fintype.ofSurjective G.connectedComponentMk Quot.mk_surjective
def deletionHom (G : SimpleGraph V) (w : V) : deleted G w →g G :=
  (SimpleGraph.Embedding.induce (G := G) {v | v ≠ w}).toHom
def Attached (G : SimpleGraph V) (w : V) (c : (deleted G w).ConnectedComponent) : Prop :=
  c.map (deletionHom G w) = G.connectedComponentMk w
omit [Fintype V] in
theorem attached_iff (G : SimpleGraph V) (w : V)
    (c : (deleted G w).ConnectedComponent) :
    Attached G w c ↔ ∃ u : DeletedVertex w,
      G.Adj w u.1 ∧ (deleted G w).connectedComponentMk u = c := by
  obtain ⟨t, ht⟩ := c.exists_rep
  have hmap : c.map (deletionHom G w) = G.connectedComponentMk t.1 := by
    rw [← ht]
    rfl
  constructor
  · intro hc
    have hr : G.Reachable w t.1 :=
      SimpleGraph.ConnectedComponent.exact ((hmap.symm.trans hc).symm)
    have hbranch : ∃ t' : DeletedVertex w, t'.1 ∈ ({t.1} : Finset V) ∧
        (deleted G w).connectedComponentMk t' = c ∧ G.Reachable w t'.1 :=
      ⟨t, by simp, ht, hr⟩
    exact ((terminalBranch_condition_iff G {t.1} w c).mp hbranch).2
  · rintro ⟨u, hu, huc⟩
    change c.map (deletionHom G w) = G.connectedComponentMk w
    rw [← huc]
    exact SimpleGraph.ConnectedComponent.sound hu.reachable.symm
def unaffectedComponentMap (G : SimpleGraph V) (w : V) :
    {c : (deleted G w).ConnectedComponent // ¬ Attached G w c} →
      {c : G.ConnectedComponent // c ≠ G.connectedComponentMk w} :=
  fun c => ⟨c.1.map (deletionHom G w), c.2⟩
omit [Fintype V] in
theorem unaffectedComponentMap_injective (G : SimpleGraph V) (w : V) :
    Function.Injective (unaffectedComponentMap G w) := by
  intro c d heq
  obtain ⟨u, hu⟩ := c.1.exists_rep
  obtain ⟨v, hv⟩ := d.1.exists_rep
  have hmapc : c.1.map (deletionHom G w) = G.connectedComponentMk u.1 := by
    rw [← hu]
    rfl
  have hmapd : d.1.map (deletionHom G w) = G.connectedComponentMk v.1 := by
    rw [← hv]
    rfl
  have heq' : G.connectedComponentMk u.1 = G.connectedComponentMk v.1 := by
    rw [← hmapc, ← hmapd]
    exact congrArg Subtype.val heq
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heq'
  have hsupport : ∀ x ∈ p.support, x ≠ w := by
    intro x hx heq
    subst x
    apply c.2
    change c.1.map (deletionHom G w) = G.connectedComponentMk w
    exact hmapc.trans (SimpleGraph.ConnectedComponent.sound (p.takeUntil w hx).reachable)
  let q := restrictWalk G {x | x ≠ w} p u.2 v.2 hsupport
  apply Subtype.ext
  exact hu.symm.trans ((SimpleGraph.ConnectedComponent.sound q.reachable).trans hv)
omit [Fintype V] in
theorem unaffectedComponentMap_surjective (G : SimpleGraph V) (w : V) :
    Function.Surjective (unaffectedComponentMap G w) := by
  intro c
  obtain ⟨v, hv⟩ := c.1.exists_rep
  have hvw : v ≠ w := by
    intro h
    exact c.2 (hv.symm.trans (congrArg G.connectedComponentMk h))
  let d := (deleted G w).connectedComponentMk ⟨v, hvw⟩
  have hd : d.map (deletionHom G w) = c.1 := hv
  refine ⟨⟨d, ?_⟩, ?_⟩
  · intro h
    exact c.2 (hd.symm.trans h)
  · exact Subtype.ext hd
def unaffectedComponentEquiv (G : SimpleGraph V) (w : V) :
    {c : (deleted G w).ConnectedComponent // ¬ Attached G w c} ≃
      {c : G.ConnectedComponent // c ≠ G.connectedComponentMk w} :=
  Equiv.ofBijective (unaffectedComponentMap G w)
    ⟨unaffectedComponentMap_injective G w, unaffectedComponentMap_surjective G w⟩
theorem component_card_eq_unattached_add_one (G : SimpleGraph V) (w : V) :
    Nat.card G.ConnectedComponent =
      Nat.card {c : (deleted G w).ConnectedComponent // ¬ Attached G w c} + 1 := by
  have he := Nat.card_congr (unaffectedComponentEquiv G w)
  rw [he]
  have hsplit := Fintype.card_subtype_compl (fun c : G.ConnectedComponent =>
    c = G.connectedComponentMk w)
  have hone := Fintype.card_subtype_eq (G.connectedComponentMk w)
  have hpos : 1 ≤ Fintype.card G.ConnectedComponent := by
    haveI : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk w⟩
    exact Fintype.card_pos
  simp only [← Nat.card_eq_fintype_card] at hsplit hone hpos
  change Nat.card {c : G.ConnectedComponent // c ≠ G.connectedComponentMk w} =
    Nat.card G.ConnectedComponent - Nat.card {c : G.ConnectedComponent //
      c = G.connectedComponentMk w} at hsplit
  rw [hone] at hsplit
  omega
def swapDeletions (G : SimpleGraph V) (v : V) (w : DeletedVertex v) :
    deleted (deleted G v) w ≃g
      deleted (deleted G w.1) (⟨v, w.2.symm⟩ : DeletedVertex w.1) where
  toFun x := ⟨⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩,
    fun h => x.1.2 (congrArg Subtype.val h)⟩
  invFun x := ⟨⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩,
    fun h => x.1.2 (congrArg Subtype.val h)⟩
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  map_rel_iff' := Iff.rfl
def AttachedFirst (G : SimpleGraph V) (v : V) (w : DeletedVertex v)
    (c : (deleted (deleted G v) w).ConnectedComponent) : Prop :=
  Attached (deleted G w.1) ⟨v, w.2.symm⟩ ((swapDeletions G v w).connectedComponentEquiv c)
def AttachedSecond (G : SimpleGraph V) (v : V) (w : DeletedVertex v)
    (c : (deleted (deleted G v) w).ConnectedComponent) : Prop :=
  Attached (deleted G v) w c
theorem attachedFirst_iff (G : SimpleGraph V) (v : V) (w : DeletedVertex v)
    (c : (deleted (deleted G v) w).ConnectedComponent) :
    AttachedFirst G v w c ↔ ∃ x : DeletedVertex w,
      G.Adj v x.1.1 ∧ (deleted (deleted G v) w).connectedComponentMk x = c := by
  let e := swapDeletions G v w
  change Attached (deleted G w.1) ⟨v, w.2.symm⟩ (e.connectedComponentEquiv c) ↔ _
  rw [attached_iff]
  constructor
  · rintro ⟨x, hx, hc⟩
    refine ⟨e.symm x, hx, ?_⟩
    apply e.connectedComponentEquiv.injective
    simpa [SimpleGraph.Iso.connectedComponentEquiv] using hc
  · rintro ⟨x, hx, hc⟩
    refine ⟨e x, hx, ?_⟩
    simpa [SimpleGraph.Iso.connectedComponentEquiv] using congrArg e.connectedComponentEquiv hc
theorem attachedSecond_iff (G : SimpleGraph V) (v : V) (w : DeletedVertex v)
    (c : (deleted (deleted G v) w).ConnectedComponent) :
    AttachedSecond G v w c ↔ ∃ x : DeletedVertex w,
      G.Adj w.1 x.1.1 ∧ (deleted (deleted G v) w).connectedComponentMk x = c :=
  attached_iff (deleted G v) w c
omit [Fintype V] in
private theorem walk_boundary_adjacency {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (S : Set V) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ G.Adj a b := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab p ih =>
      by_cases hb : b ∈ S
      · exact ih hb hv
      · exact ⟨a, b, hu, hb, hab⟩
theorem attachedFirst_or_second (G : SimpleGraph V) (hG : G.Connected)
    (v : V) (w : DeletedVertex v)
    (c : (deleted (deleted G v) w).ConnectedComponent) :
    AttachedFirst G v w c ∨ AttachedSecond G v w c := by
  obtain ⟨x, hx⟩ := c.exists_rep
  let S : Set V := {a | ∃ z : DeletedVertex w,
    z.1.1 = a ∧ (deleted (deleted G v) w).connectedComponentMk z = c}
  have hxin : x.1.1 ∈ S := ⟨x, rfl, hx⟩
  have hvout : v ∉ S := by
    rintro ⟨z, hz, _⟩
    exact z.1.2 hz
  obtain ⟨p⟩ := hG x.1.1 v
  obtain ⟨a, b, ha, hb, hab⟩ := walk_boundary_adjacency p S hxin hvout
  obtain ⟨z, hza, hzc⟩ := ha
  have hbends : b = v ∨ b = w.1 := by
    by_contra hn
    push_neg at hn
    let y : DeletedVertex w := ⟨⟨b, hn.1⟩, fun h => hn.2 (congrArg Subtype.val h)⟩
    have hzy : (deleted (deleted G v) w).Adj z y := by
      change G.Adj z.1.1 b
      simpa only [hza] using hab
    have hyc : (deleted (deleted G v) w).connectedComponentMk y = c :=
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hzy).symm.trans hzc
    exact hb ⟨y, rfl, hyc⟩
  rcases hbends with hbend | hbend
  · apply Or.inl
    apply (attachedFirst_iff G v w c).2
    exact ⟨z, by simpa only [hza, hbend] using hab.symm, hzc⟩
  · apply Or.inr
    apply (attachedSecond_iff G v w c).2
    exact ⟨z, by simpa only [hza, hbend] using hab.symm, hzc⟩
theorem double_deletion_component_ledger (G : SimpleGraph V) (hG : G.Connected)
    (v : V) (w : DeletedVertex v) :
    Nat.card (deleted G v).ConnectedComponent +
        Nat.card (deleted G w.1).ConnectedComponent +
        Nat.card {c : (deleted (deleted G v) w).ConnectedComponent //
          AttachedFirst G v w c ∧ AttachedSecond G v w c} =
      Nat.card (deleted (deleted G v) w).ConnectedComponent + 2 := by
  let D := (deleted (deleted G v) w).ConnectedComponent
  let A : D → Prop := AttachedFirst G v w
  let B : D → Prop := AttachedSecond G v w
  have hfirst := component_card_eq_unattached_add_one (deleted G v) w
  have hsecond := component_card_eq_unattached_add_one (deleted G w.1)
    (⟨v, w.2.symm⟩ : DeletedVertex w.1)
  let e := (swapDeletions G v w).connectedComponentEquiv
  let ea : {c : D // ¬ A c} ≃
      {c : (deleted (deleted G w.1) ⟨v, w.2.symm⟩).ConnectedComponent //
        ¬ Attached (deleted G w.1) ⟨v, w.2.symm⟩ c} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  have ha := Nat.card_congr ea
  have hpartition : Nat.card {c : D // ¬ A c} + Nat.card {c : D // ¬ B c} +
      Nat.card {c : D // A c ∧ B c} = Nat.card D := by
    have hpoint (c : D) :
        (if ¬ A c then 1 else 0) + (if ¬ B c then 1 else 0) +
          (if A c ∧ B c then 1 else 0) = (1 : ℕ) := by
      have h : A c ∨ B c := attachedFirst_or_second G hG v w c
      by_cases ha : A c <;> by_cases hb : B c <;> simp [ha, hb]
      exact (h.elim ha hb).elim
    have hsum := congrArg (fun f : D → ℕ => ∑ c, f c) (funext hpoint)
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one] using hsum
  change Nat.card (deleted G v).ConnectedComponent = Nat.card {c : D // ¬ B c} + 1 at hfirst
  rw [← ha] at hsecond
  change Nat.card (deleted G v).ConnectedComponent +
      Nat.card (deleted G w.1).ConnectedComponent + Nat.card {c : D // A c ∧ B c} =
    Nat.card D + 2
  omega
section Network
open BoundaryTrace BoundaryDecay
open Network
variable {E : Type*} [Fintype E]
local instance outsideVertexFintype (S : Finset V) : Fintype (Shore.OutsideVertex S) :=
  inferInstanceAs (Fintype {v : V // v ∉ S})
local instance outsideEdgeFintype (N : Network V E) (S : Finset V) :
    Fintype (Shore.OutsideEdge N S) :=
  inferInstanceAs (Fintype {e : E // N.src e ∉ S ∧ N.dst e ∉ S})
def DirectEdge (N : Network V E) (v w : V) :=
  {e : E // (N.src e = v ∧ N.dst e = w) ∨ (N.src e = w ∧ N.dst e = v)}
instance directEdgeFintype (N : Network V E) (v w : V) : Fintype (DirectEdge N v w) :=
  inferInstanceAs (Fintype {e : E //
    (N.src e = v ∧ N.dst e = w) ∨ (N.src e = w ∧ N.dst e = v)})
theorem outside_vertex_card_int (S : Finset V) :
    (Nat.card (Shore.OutsideVertex S) : ℤ) = (Nat.card V : ℤ) - S.card := by
  have h := Fintype.card_congr (Shore.verticesEquiv S)
  simp only [Fintype.card_sum, Fintype.card_coe] at h
  simp only [← Nat.card_eq_fintype_card] at h
  change S.card + Nat.card (Shore.OutsideVertex S) = Nat.card V at h
  omega
theorem outside_component_single (N : Network V E) (v : V) :
    Nat.card (Shore.outside N {v}).Component = Nat.card (deleted N.graph v).ConnectedComponent := by
  let e : (Shore.outside N {v}).graph ≃g deleted N.graph v := {
    toFun x := ⟨x.1, by simpa using x.2⟩
    invFun x := ⟨x.1, by simpa using x.2⟩
    left_inv := by intro x; rfl
    right_inv := by intro x; rfl
    map_rel_iff' := by
      intro x y
      change N.graph.Adj x.1 y.1 ↔ (Shore.outside N {v}).graph.Adj x y
      rw [Shore.outside_graph_eq_induce]
      rfl }
  exact Nat.card_congr e.connectedComponentEquiv
def outsidePairIso (N : Network V E) (v : V) (w : DeletedVertex v) :
    (Shore.outside N {v, w.1}).graph ≃g deleted (deleted N.graph v) w where
  toFun x := ⟨⟨x.1, by
      have h := x.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact h.1⟩, by
    intro h
    have hx : x.1 = w.1 := congrArg Subtype.val h
    exact x.2 (by simp [hx])⟩
  invFun x := ⟨x.1.1, by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨x.1.2, fun h => x.2 (Subtype.ext h)⟩⟩
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  map_rel_iff' := by
    intro x y
    change N.graph.Adj x.1 y.1 ↔ (Shore.outside N {v, w.1}).graph.Adj x y
    rw [Shore.outside_graph_eq_induce]
    rfl
theorem outside_component_pair (N : Network V E) (v : V) (w : DeletedVertex v) :
    Nat.card (Shore.outside N {v, w.1}).Component =
      Nat.card (deleted (deleted N.graph v) w).ConnectedComponent :=
  Nat.card_congr (outsidePairIso N v w).connectedComponentEquiv
omit [Fintype V] in
theorem outside_edge_pair_ledger (N : Network V E) (v : V) (w : DeletedVertex v) :
    Nat.card (Shore.OutsideEdge N {v}) + Nat.card (Shore.OutsideEdge N {w.1}) +
        Nat.card (DirectEdge N v w.1) =
      Nat.card E + Nat.card (Shore.OutsideEdge N {v, w.1}) := by
  have hpoint (e : E) :
      (if N.src e ∉ ({v} : Finset V) ∧ N.dst e ∉ ({v} : Finset V) then 1 else 0) +
      (if N.src e ∉ ({w.1} : Finset V) ∧ N.dst e ∉ ({w.1} : Finset V) then 1 else 0) +
      (if (N.src e = v ∧ N.dst e = w.1) ∨ (N.src e = w.1 ∧ N.dst e = v) then 1 else 0) =
      (1 : ℕ) + (if N.src e ∉ ({v, w.1} : Finset V) ∧
        N.dst e ∉ ({v, w.1} : Finset V) then 1 else 0) := by
    have hvw := w.2
    have hloop := N.noLoops e
    by_cases hsv : N.src e = v <;> by_cases hdv : N.dst e = v <;>
      by_cases hsw : N.src e = w.1 <;> by_cases hdw : N.dst e = w.1 <;>
      simp_all
  have hsum := congrArg (fun f : E → ℕ => ∑ e, f e) (funext hpoint)
  simpa only [Shore.OutsideEdge, DirectEdge, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.sum_add_distrib, ← Finset.card_filter,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using hsum
theorem outside_rank_pair_ledger (N : Network V E) (hN : N.graph.Connected)
    (v : V) (w : DeletedVertex v) :
    (networkRank N : ℤ) + networkRank (Shore.outside N {v, w.1}) -
        networkRank (Shore.outside N {v}) - networkRank (Shore.outside N {w.1}) =
      (Nat.card (DirectEdge N v w.1) : ℤ) +
        Nat.card {c : (deleted (deleted N.graph v) w).ConnectedComponent //
          AttachedFirst N.graph v w c ∧ AttachedSecond N.graph v w c} - 1 := by
  have hroot := connected_network_rank_int N hN
  have hleft := network_rank_int (Shore.outside N {v})
  have hright := network_rank_int (Shore.outside N {w.1})
  have hboth := network_rank_int (Shore.outside N {v, w.1})
  simp only [← Nat.card_eq_fintype_card] at hroot hleft hright hboth
  rw [outside_vertex_card_int {v}, outside_component_single N v] at hleft
  rw [outside_vertex_card_int {w.1}, outside_component_single N w.1] at hright
  rw [outside_vertex_card_int {v, w.1}, outside_component_pair N v w] at hboth
  have hvertices : ({v, w.1} : Finset V).card = 2 := by simp [w.2.symm]
  simp only [Finset.card_singleton, hvertices] at hleft hright hboth
  have hedges := outside_edge_pair_ledger N v w
  have hcomponents := double_deletion_component_ledger N.graph hN v w
  omega
def NetworkLink (N : Network V E) (v : V) (w : DeletedVertex v) :=
  DirectEdge N v w.1 ⊕
    {c : (deleted (deleted N.graph v) w).ConnectedComponent //
      AttachedFirst N.graph v w c ∧ AttachedSecond N.graph v w c}
def ZeroAt (N : Network V E) (v : V) (x : N.CycleSpace) : Prop :=
  ∀ e, N.src e = v ∨ N.dst e = v → x.1 e = 0
theorem network_zeroCut_pair (N : Network V E) (hN : N.graph.Connected)
    (v : V) (w : DeletedVertex v) :
    Finite.density (fun x : N.CycleSpace => ZeroAt N v x ∧ ZeroAt N w.1 x) =
      dyadic ((Nat.card (NetworkLink N v w) : ℤ) - 1) *
        Finite.density (ZeroAt N v) * Finite.density (ZeroAt N w.1) := by
  have hsingle (u : V) : (ZeroAt N u) =
      (fun x : N.CycleSpace => ForcedRegion N {u} (0 : N.CycleSpace).1 x.1) := by
    funext x
    simp only [ZeroAt, ForcedRegion, Finset.mem_singleton, ZeroMemClass.coe_zero,
      Pi.zero_apply]
  have hpair : (fun x : N.CycleSpace => ZeroAt N v x ∧ ZeroAt N w.1 x) =
      (fun x : N.CycleSpace => ForcedRegion N {v, w.1} (0 : N.CycleSpace).1 x.1) := by
    funext x
    simp only [ZeroAt, ForcedRegion, Finset.mem_insert, Finset.mem_singleton,
      ZeroMemClass.coe_zero, Pi.zero_apply]
    aesop
  rw [hpair, hsingle v, hsingle w.1]
  rw [forced_region_probability_dyadic, forced_region_probability_dyadic,
    forced_region_probability_dyadic, ← dyadic_add, ← dyadic_add]
  apply congrArg dyadic
  have hledger := outside_rank_pair_ledger N hN v w
  have hcard : Nat.card (NetworkLink N v w) = Nat.card (DirectEdge N v w.1) +
      Nat.card {c : (deleted (deleted N.graph v) w).ConnectedComponent //
        AttachedFirst N.graph v w c ∧ AttachedSecond N.graph v w c} := Nat.card_sum
  omega
end Network
end Erdos1016.LinkCorrelation
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.FiniteMultiGraph
open BoundaryTrace
abbrev LoopEdge (G : FiniteMultiGraph) := {e : G.Edge // G.src e = G.dst e}
abbrev NonloopEdge (G : FiniteMultiGraph) := {e : G.Edge // G.src e ≠ G.dst e}
def looplessNetwork (G : FiniteMultiGraph) : Network G.Vertex (NonloopEdge G) where
  src e := G.src e.1
  dst e := G.dst e.1
  noLoops e := e.2
def nonloopWord (G : FiniteMultiGraph) (x : G.EdgeWord) : (looplessNetwork G).Word :=
  fun e => x e.1
def joinLoopWord (G : FiniteMultiGraph) (l : LoopEdge G → F₂)
    (x : (looplessNetwork G).Word) : G.EdgeWord :=
  fun e => if h : G.src e = G.dst e then l ⟨e, h⟩ else x ⟨e, h⟩
theorem nonloopWord_boundary (G : FiniteMultiGraph) (x : G.EdgeWord) :
    (looplessNetwork G).boundary (nonloopWord G x) = G.boundary x := by
  classical
  funext v
  let f : G.Edge → F₂ := fun e =>
    (if G.src e = v then x e else 0) + (if G.dst e = v then x e else 0)
  have hloop : (∑ e : LoopEdge G, f e.1) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    simp [f, e.2, bit_add_self]
  have hsum := Fintype.sum_subtype_add_sum_subtype
    (fun e : G.Edge => G.src e = G.dst e) f
  rw [hloop, zero_add] at hsum
  rw [Network.boundary_apply, ← Finset.sum_add_distrib]
  calc
    _ = ∑ e : NonloopEdge G, f e.1 := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases hs : G.src e.1 = v <;> by_cases hd : G.dst e.1 = v <;>
        simp [looplessNetwork, nonloopWord, f, hs, hd]
    _ = ∑ e, f e := hsum
    _ = _ := rfl
@[simp] theorem nonloopWord_joinLoopWord (G : FiniteMultiGraph)
    (l : LoopEdge G → F₂) (x : (looplessNetwork G).Word) :
    nonloopWord G (joinLoopWord G l x) = x := by
  funext e
  simp [nonloopWord, joinLoopWord, e.2]
def loopCycleSpaceEquiv (G : FiniteMultiGraph) :
    G.CycleSpace ≃ₗ[F₂] (LoopEdge G → F₂) × (looplessNetwork G).CycleSpace where
  toFun x := (fun e => x.1 e.1, ⟨nonloopWord G x.1, by
    rw [LinearMap.mem_ker, nonloopWord_boundary]
    exact x.2⟩)
  invFun q := ⟨joinLoopWord G q.1 q.2.1, by
    rw [LinearMap.mem_ker, ← nonloopWord_boundary, nonloopWord_joinLoopWord]
    exact q.2.2⟩
  left_inv x := by
    apply Subtype.ext
    funext e
    simp only [joinLoopWord, nonloopWord]
    split <;> rfl
  right_inv q := by
    apply Prod.ext
    · funext e
      simp [joinLoopWord, e.2]
    · apply Subtype.ext
      exact nonloopWord_joinLoopWord G q.1 q.2.1
  map_add' x y := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      rfl
  map_smul' a x := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      rfl
@[simp] theorem loopCycleSpaceEquiv_nonloop (G : FiniteMultiGraph) (x : G.CycleSpace)
    (e : NonloopEdge G) : ((loopCycleSpaceEquiv G x).2).1 e = x.1 e.1 := rfl
@[simp] theorem loopCycleSpaceEquiv_loop (G : FiniteMultiGraph) (x : G.CycleSpace)
    (e : LoopEdge G) : (loopCycleSpaceEquiv G x).1 e = x.1 e.1 := rfl
theorem looplessNetwork_graph (G : FiniteMultiGraph) :
    (looplessNetwork G).graph = G.toSimpleGraph := by
  ext u v
  constructor
  · rintro ⟨e, h | h⟩
    · refine ⟨?_, e.1, Or.inl h⟩
      intro huv
      exact e.2 (h.1.trans (huv.trans h.2.symm))
    · refine ⟨?_, e.1, Or.inr h⟩
      intro huv
      exact e.2 (h.1.trans (huv.symm.trans h.2.symm))
  · rintro ⟨huv, e, h | h⟩
    · refine ⟨⟨e, ?_⟩, Or.inl h⟩
      intro he
      exact huv (h.1.symm.trans (he.trans h.2))
    · refine ⟨⟨e, ?_⟩, Or.inr h⟩
      intro he
      exact huv (h.2.symm.trans (he.symm.trans h.1))
theorem density_loopless_projection (G : FiniteMultiGraph)
    (P : (looplessNetwork G).CycleSpace → Prop) :
    Finite.density (fun x : G.CycleSpace => P ((loopCycleSpaceEquiv G x).2)) =
      Finite.density P := by
  let f : G.CycleSpace →ₗ[F₂] (looplessNetwork G).CycleSpace :=
    (LinearMap.snd F₂ (LoopEdge G → F₂) (looplessNetwork G).CycleSpace).comp
      (loopCycleSpaceEquiv G).toLinearMap
  have hf : Function.Surjective f := by
    intro x
    refine ⟨(loopCycleSpaceEquiv G).symm (0, x), ?_⟩
    change ((loopCycleSpaceEquiv G) ((loopCycleSpaceEquiv G).symm (0, x))).2 = x
    rw [LinearEquiv.apply_symm_apply]
  exact density_surjective_linear f hf P
end Erdos1016.FiniteMultiGraph
end
end
section
noncomputable section
namespace Erdos1016.LinkCorrelation
open ExceptionalPartners BoundaryTrace BoundaryDecay
open FiniteMultiGraph
local instance multigraphCorrelationDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p
theorem mem_attachmentVertices_iff (M : FiniteMultiGraph) (v : M.Vertex)
    (x : DeletedVertex v) :
    x ∈ attachmentVertices (otherEndpoint M v) ↔ M.toSimpleGraph.Adj v x.1 := by
  simp only [attachmentVertices, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he⟩
    have h := (otherEndpoint_eq_iff M v e x).mp (congrArg Subtype.val he)
    refine ⟨x.2.symm, e.1, ?_⟩
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.2, h.1⟩
  · rintro ⟨hvx, e, h | h⟩
    · let i : CutIncidence M v := ⟨e, Or.inl ⟨h.1, by simpa [h.2] using x.2⟩⟩
      refine ⟨i, Subtype.ext ?_⟩
      exact (otherEndpoint_eq_iff M v i x).mpr (Or.inl h)
    · let i : CutIncidence M v := ⟨e, Or.inr ⟨h.2, by simpa [h.1] using x.2⟩⟩
      refine ⟨i, Subtype.ext ?_⟩
      exact (otherEndpoint_eq_iff M v i x).mpr (Or.inr ⟨h.2, h.1⟩)
def terminalBranchEquiv (M : FiniteMultiGraph) (v : M.Vertex) (w : DeletedVertex v) :
    TerminalBranch (deleted M.toSimpleGraph v) (attachmentVertices (otherEndpoint M v)) w ≃
      {c : (deleted (deleted M.toSimpleGraph v) w).ConnectedComponent //
        AttachedFirst M.toSimpleGraph v w c ∧ AttachedSecond M.toSimpleGraph v w c} := by
  apply Equiv.subtypeEquivRight
  intro c
  rw [terminalBranch_condition_iff, attachedFirst_iff, attachedSecond_iff]
  simp only [mem_attachmentVertices_iff]
  rfl
def directIncidenceEquiv (M : FiniteMultiGraph) (v : M.Vertex) (w : DeletedVertex v) :
    {i : CutIncidence M v // otherEndpoint M v i = w} ≃
      DirectEdge (looplessNetwork M) v w.1 where
  toFun i := ⟨⟨i.1.1, by
      have h := (otherEndpoint_eq_iff M v i.1 w).mp (congrArg Subtype.val i.2)
      rcases h with h | h
      · exact fun he => w.2 (h.2.symm.trans (he.symm.trans h.1))
      · exact fun he => w.2 (h.2.symm.trans (he.trans h.1))⟩, by
    have h := (otherEndpoint_eq_iff M v i.1 w).mp (congrArg Subtype.val i.2)
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.2, h.1⟩⟩
  invFun e := ⟨⟨e.1.1, by
      rcases e.2 with h | h
      · exact Or.inl ⟨h.1, fun hd => w.2 (h.2.symm.trans hd)⟩
      · exact Or.inr ⟨h.2, fun hs => w.2 (h.1.symm.trans hs)⟩⟩, by
    apply Subtype.ext
    apply (otherEndpoint_eq_iff M v _ w).mpr
    rcases e.2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.2, h.1⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem multigraphLink_card (M : FiniteMultiGraph) (v : M.Vertex) (w : DeletedVertex v) :
    Nat.card (MultigraphLink M v w) = Nat.card (NetworkLink (looplessNetwork M) v w) := by
  change Nat.card ({i : CutIncidence M v // otherEndpoint M v i = w} ⊕
    TerminalBranch (deleted M.toSimpleGraph v) (attachmentVertices (otherEndpoint M v)) w) = _
  rw [Nat.card_sum]
  change _ = Nat.card (DirectEdge (looplessNetwork M) v w.1 ⊕ _)
  rw [Nat.card_sum, Nat.card_congr (directIncidenceEquiv M v w),
    Nat.card_congr (terminalBranchEquiv M v w), looplessNetwork_graph]
def ZeroCutAt (M : FiniteMultiGraph) (v : M.Vertex) (x : M.CycleSpace) : Prop :=
  ∀ e : CutIncidence M v, x.1 e.1 = 0
theorem zeroCutAt_iff_projection (M : FiniteMultiGraph) (v : M.Vertex) (x : M.CycleSpace) :
    ZeroCutAt M v x ↔ ZeroAt (looplessNetwork M) v ((loopCycleSpaceEquiv M x).2) := by
  constructor
  · intro h e he
    apply h ⟨e.1, ?_⟩
    rcases he with he | he
    · exact Or.inl ⟨he, fun hd => e.2 (he.trans hd.symm)⟩
    · exact Or.inr ⟨he, fun hs => e.2 (hs.trans he.symm)⟩
  · intro h e
    have hn : M.src e.1 ≠ M.dst e.1 := by
      rcases e.2 with he | he
      · exact fun heq => he.2 (heq.symm.trans he.1)
      · exact fun heq => he.2 (heq.trans he.1)
    apply h ⟨e.1, hn⟩
    rcases e.2 with he | he
    · exact Or.inl he.1
    · exact Or.inr he.1
theorem multigraph_zeroCut_pair (M : FiniteMultiGraph) (hM : M.toSimpleGraph.Connected)
    (v : M.Vertex) (w : DeletedVertex v) :
    Finite.density (fun x : M.CycleSpace => ZeroCutAt M v x ∧ ZeroCutAt M w.1 x) =
      dyadic ((Nat.card (MultigraphLink M v w) : ℤ) - 1) *
        Finite.density (ZeroCutAt M v) * Finite.density (ZeroCutAt M w.1) := by
  have hsingle (u : M.Vertex) : Finite.density (ZeroCutAt M u) =
      Finite.density (ZeroAt (looplessNetwork M) u) := by
    have he : ZeroCutAt M u = fun x =>
        ZeroAt (looplessNetwork M) u ((loopCycleSpaceEquiv M x).2) := by
      funext x
      exact propext (zeroCutAt_iff_projection M u x)
    rw [he, density_loopless_projection]
  have hpair : Finite.density (fun x : M.CycleSpace => ZeroCutAt M v x ∧ ZeroCutAt M w.1 x) =
      Finite.density (fun x : (looplessNetwork M).CycleSpace =>
        ZeroAt (looplessNetwork M) v x ∧ ZeroAt (looplessNetwork M) w.1 x) := by
    have he : (fun x : M.CycleSpace => ZeroCutAt M v x ∧ ZeroCutAt M w.1 x) =
        fun x => ZeroAt (looplessNetwork M) v ((loopCycleSpaceEquiv M x).2) ∧
          ZeroAt (looplessNetwork M) w.1 ((loopCycleSpaceEquiv M x).2) := by
      funext x
      exact propext (and_congr (zeroCutAt_iff_projection M v x)
        (zeroCutAt_iff_projection M w.1 x))
    rw [he]
    exact density_loopless_projection M (fun x =>
      ZeroAt (looplessNetwork M) v x ∧ ZeroAt (looplessNetwork M) w.1 x)
  rw [hpair, hsingle v, hsingle w.1, multigraphLink_card]
  exact network_zeroCut_pair (looplessNetwork M) (by simpa only [looplessNetwork_graph] using hM) v w
theorem multigraph_zeroCut_pair_le_two (M : FiniteMultiGraph)
    (hM : M.toSimpleGraph.Connected) (v : M.Vertex) (w : DeletedVertex v)
    (hlinks : Nat.card (MultigraphLink M v w) ≤ 2) :
    Finite.density (fun x : M.CycleSpace => ZeroCutAt M v x ∧ ZeroCutAt M w.1 x) ≤
      2 * Finite.density (ZeroCutAt M v) * Finite.density (ZeroCutAt M w.1) := by
  rw [multigraph_zeroCut_pair M hM v w]
  have hfactor : dyadic ((Nat.card (MultigraphLink M v w) : ℤ) - 1) ≤ 2 := by
    have h := dyadic_mono (show (Nat.card (MultigraphLink M v w) : ℤ) - 1 ≤ 1 by omega)
    simpa [dyadic] using h
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfactor (Finite.density_nonneg _)) (Finite.density_nonneg _)
end Erdos1016.LinkCorrelation
end
end
section
noncomputable section
namespace Erdos1016.FiniteMultiGraph.ConnectedContraction
open ExceptionalPartners LinkCorrelation
variable (G : FiniteMultiGraph) {Q : Type*} [Fintype Q] (fiber : G.Vertex → Q)
local instance regionCutDecidable (p : Prop) : Decidable p := Classical.propDecidable p
abbrev FiberCutIncidence (q : Q) :=
  {e : G.Edge // (fiber (G.src e) = q ∧ fiber (G.dst e) ≠ q) ∨
    (fiber (G.dst e) = q ∧ fiber (G.src e) ≠ q)}
def fiberCutSize (q : Q) : ℕ := Nat.card (FiberCutIncidence G fiber q)
def cutIncidenceEquiv (q : Q) :
    FiberCutIncidence G fiber q ≃ CutIncidence (quotient G fiber) (vertexEquiv q) where
  toFun e := ⟨edgeEquiv G fiber ⟨e.1, by
      rcases e.2 with h | h
      · exact fun he => h.2 (he.symm.trans h.1)
      · exact fun he => h.2 (he.trans h.1)⟩, by
    simpa [quotient] using e.2⟩
  invFun e := ⟨((edgeEquiv G fiber).symm e.1).1, by
    have he := e.2
    simpa only [quotient, ne_eq, Equiv.apply_eq_iff_eq] using he⟩
  left_inv e := by
    apply Subtype.ext
    simp
  right_inv e := by
    apply Subtype.ext
    exact (edgeEquiv G fiber).apply_symm_apply e.1
theorem cutSizeAt_quotient (q : Q) :
    cutSizeAt (quotient G fiber) (vertexEquiv q) = fiberCutSize G fiber q := by
  letI := cutIncidenceFintype (quotient G fiber) (vertexEquiv q)
  have h := cutIncidence_card (quotient G fiber) (vertexEquiv q)
  rw [← h, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (cutIncidenceEquiv G fiber q)).symm
def FiberZeroCut (q : Q) (x : G.CycleSpace) : Prop :=
  ∀ e : FiberCutIncidence G fiber q, x.1 e.1 = 0
theorem fiberZeroCut_iff (q : Q) (x : G.CycleSpace) :
    FiberZeroCut G fiber q x ↔
      ZeroCutAt (quotient G fiber) (vertexEquiv q) (project G fiber x) := by
  constructor
  · intro h e
    exact h ((cutIncidenceEquiv G fiber q).symm e)
  · intro h e
    have he := h (cutIncidenceEquiv G fiber q e)
    dsimp only [cutIncidenceEquiv, project, projectWord] at he
    have hc : fiber (G.src e.1) ≠ fiber (G.dst e.1) := by
      rcases e.2 with h | h
      · rw [h.1]; exact h.2.symm
      · rw [h.1]; exact h.2
    have hinv := congrArg (fun z : CrossingEdge G fiber => x.1 z.1)
      ((edgeEquiv G fiber).symm_apply_apply ⟨e.1, hc⟩)
    exact hinv.symm.trans he
theorem fiberZeroCut_joint_density (h : ConnectedFibers G fiber)
    (P : (Q → Prop) → Prop) :
    Finite.density (fun x : G.CycleSpace => P (fun q => FiberZeroCut G fiber q x)) =
      Finite.density (fun y : (quotient G fiber).CycleSpace =>
        P (fun q => ZeroCutAt (quotient G fiber) (vertexEquiv q) y)) := by
  have he : (fun x : G.CycleSpace => P (fun q => FiberZeroCut G fiber q x)) =
      fun x => P (fun q => ZeroCutAt (quotient G fiber) (vertexEquiv q) (project G fiber x)) := by
    funext x
    congr 1
    funext q
    exact propext (fiberZeroCut_iff G fiber q x)
  rw [he]
  exact density_project G fiber h (fun y =>
    P (fun q => ZeroCutAt (quotient G fiber) (vertexEquiv q) y))
theorem fiberZeroCut_density (h : ConnectedFibers G fiber) (q : Q) :
    Finite.density (FiberZeroCut G fiber q) =
      Finite.density (ZeroCutAt (quotient G fiber) (vertexEquiv q)) :=
  fiberZeroCut_joint_density G fiber h (fun P => P q)
theorem fiberZeroCut_pair_density (h : ConnectedFibers G fiber) (q r : Q) :
    Finite.density (fun x => FiberZeroCut G fiber q x ∧ FiberZeroCut G fiber r x) =
      Finite.density (fun x => ZeroCutAt (quotient G fiber) (vertexEquiv q) x ∧
        ZeroCutAt (quotient G fiber) (vertexEquiv r) x) :=
  fiberZeroCut_joint_density G fiber h (fun P => P q ∧ P r)
def ExceptionalCut (q r : Q) : Prop :=
  2 * Finite.density (FiberZeroCut G fiber q) * Finite.density (FiberZeroCut G fiber r) <
    Finite.density (fun x => FiberZeroCut G fiber q x ∧ FiberZeroCut G fiber r x)
theorem exceptionalCut_partner_card_le (hG : G.toSimpleGraph.Connected)
    (h : ConnectedFibers G fiber) (q : Q) (s : Finset Q) :
    (s.filter fun r => r ≠ q ∧ ExceptionalCut G fiber q r).card ≤ fiberCutSize G fiber q := by
  let S := s.filter fun r => r ≠ q ∧ ExceptionalCut G fiber q r
  let vertex : S → DeletedVertex (vertexEquiv q) := fun r =>
    ⟨vertexEquiv r.1, fun heq => (Finset.mem_filter.mp r.2).2.1 (vertexEquiv.injective heq)⟩
  have hinj : Function.Injective vertex := by
    intro r t heq
    apply Subtype.ext
    exact vertexEquiv.injective (congrArg Subtype.val heq)
  have hlinks (r : S) :
      3 ≤ Nat.card (MultigraphLink (quotient G fiber) (vertexEquiv q) (vertex r)) := by
    by_contra hn
    have hn' : Nat.card (MultigraphLink (quotient G fiber) (vertexEquiv q) (vertex r)) ≤ 2 := by omega
    have hpair := multigraph_zeroCut_pair_le_two (quotient G fiber)
      (quotient_connected G fiber hG h) (vertexEquiv q) (vertex r) hn'
    change Finite.density (fun x => ZeroCutAt (quotient G fiber) (vertexEquiv q) x ∧
      ZeroCutAt (quotient G fiber) (vertexEquiv r.1) x) ≤ _ at hpair
    rw [← fiberZeroCut_pair_density G fiber h q r.1,
      ← fiberZeroCut_density G fiber h q, ← fiberZeroCut_density G fiber h r.1] at hpair
    exact (not_lt_of_ge hpair) (Finset.mem_filter.mp r.2).2.2
  have hcount := multigraph_family_card_le_cut (Finset.univ : Finset S)
    (quotient G fiber) (vertexEquiv q) vertex (fun _ _ _ _ heq => hinj heq)
    (fun r _ => hlinks r)
  rw [cutSizeAt_quotient] at hcount
  simpa only [Finset.card_univ, Fintype.card_coe] using hcount
end Erdos1016.FiniteMultiGraph.ConnectedContraction
end
end
section
noncomputable section
namespace Erdos1016.FiniteMultiGraph.DisjointRegionCuts
open ConnectedContraction
variable (G : FiniteMultiGraph) {ι : Type*} [Fintype ι] (U : ι → Finset G.Vertex)
local instance disjointRegionDecidable (p : Prop) : Decidable p := Classical.propDecidable p
abbrev OutsideVertex := {v : G.Vertex // ∀ i, v ∉ U i}
abbrev Label := ι ⊕ OutsideVertex G U
def label : G.Vertex → Label G U := fun v =>
  if h : ∃ i, v ∈ U i then Sum.inl (Classical.choose h)
  else Sum.inr ⟨v, by simpa using h⟩
theorem label_eq_inl_iff (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (v : G.Vertex) (i : ι) : label G U v = Sum.inl i ↔ v ∈ U i := by
  unfold label
  split_ifs with h
  · simp only [Sum.inl.injEq]
    constructor
    · intro heq
      exact heq ▸ Classical.choose_spec h
    · intro hi
      by_contra hne
      exact (Finset.disjoint_left.mp (hdisj hne)) (Classical.choose_spec h) hi
  · simp only [Sum.inr.injEq, reduceCtorEq, false_iff]
    exact fun hi => h ⟨i, hi⟩
theorem label_eq_inr_iff (v : G.Vertex) (t : OutsideVertex G U) :
    label G U v = Sum.inr t ↔ v = t.1 := by
  unfold label
  split_ifs with h
  · simp only [reduceCtorEq, false_iff]
    intro heq
    exact t.2 (Classical.choose h) (heq ▸ Classical.choose_spec h)
  · simp only [Sum.inr.injEq]
    exact ⟨fun h => congrArg Subtype.val h, fun heq => Subtype.ext heq⟩
theorem connectedFibers (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hconn : ∀ i, (G.toSimpleGraph.induce (↑(U i) : Set G.Vertex)).Connected) :
    ConnectedFibers G (label G U) := by
  intro q
  cases q with
  | inl i =>
      have hset : {v | label G U v = Sum.inl i} = (↑(U i) : Set G.Vertex) := by
        ext v
        exact label_eq_inl_iff G U hdisj v i
      exact Eq.mpr (congrArg (fun S : Set G.Vertex => (G.toSimpleGraph.induce S).Connected) hset) (hconn i)
  | inr t =>
      have hset : {v | label G U v = Sum.inr t} = {v | v = t.1} := by
        ext v
        exact label_eq_inr_iff G U v t
      apply Eq.mpr (congrArg (fun S : Set G.Vertex => (G.toSimpleGraph.induce S).Connected) hset)
      letI : Nonempty ↑({v : G.Vertex | v = t.1} : Set G.Vertex) := ⟨⟨t.1, rfl⟩⟩
      refine ⟨?_⟩
      intro u v
      have heq : u = v := Subtype.ext (u.2.trans v.2.symm)
      subst v
      exact .refl _
def ZeroCut (S : Finset G.Vertex) (x : G.CycleSpace) : Prop :=
  ∀ e ∈ G.cutEdges S, x.1 e = 0
theorem fiberZeroCut_eq (hdisj : Pairwise (fun i j => Disjoint (U i) (U j))) (i : ι) :
    FiberZeroCut G (label G U) (Sum.inl i) = ZeroCut G (U i) := by
  funext x
  apply propext
  simp only [FiberZeroCut, FiberCutIncidence, Subtype.forall, ZeroCut, cutEdges,
    Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, label_eq_inl_iff G U hdisj]
  aesop
theorem fiberCutSize_eq (hdisj : Pairwise (fun i j => Disjoint (U i) (U j))) (i : ι) :
    fiberCutSize G (label G U) (Sum.inl i) = (G.cutEdges (U i)).card := by
  unfold fiberCutSize FiberCutIncidence
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold cutEdges
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, label_eq_inl_iff G U hdisj]
  tauto
def Exceptional (i j : ι) : Prop :=
  2 * Finite.density (ZeroCut G (U i)) * Finite.density (ZeroCut G (U j)) <
    Finite.density (fun x => ZeroCut G (U i) x ∧ ZeroCut G (U j) x)
theorem exceptional_partner_card_le (hG : G.toSimpleGraph.Connected)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hconn : ∀ i, (G.toSimpleGraph.induce (↑(U i) : Set G.Vertex)).Connected)
    (i : ι) (s : Finset ι) :
    (s.filter fun j => j ≠ i ∧ Exceptional G U i j).card ≤ (G.cutEdges (U i)).card := by
  let emb : ι ↪ Label G U := ⟨Sum.inl, Sum.inl_injective⟩
  have h := exceptionalCut_partner_card_le G (label G U) hG
    (connectedFibers G U hdisj hconn) (Sum.inl i) (s.map emb)
  rw [fiberCutSize_eq G U hdisj] at h
  have hexc (j : ι) : ExceptionalCut G (label G U) (Sum.inl i) (Sum.inl j) ↔
      Exceptional G U i j := by
    unfold ExceptionalCut Exceptional
    rw [fiberZeroCut_eq G U hdisj i, fiberZeroCut_eq G U hdisj j]
  simpa only [Finset.filter_map, Finset.card_map, emb, Function.Embedding.coeFn_mk,
    Function.comp_def, ne_eq, Sum.inl.injEq, hexc] using h
end Erdos1016.FiniteMultiGraph.DisjointRegionCuts
end
end
section
noncomputable section
namespace Erdos1016.FiniteMultiGraph.SeedPairCorrelation
open ConnectedContraction ExceptionalPartners LinkCorrelation BoundaryDecay
local instance seedPairDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : FiniteMultiGraph) (U V : Finset G.Vertex)
def regions : Bool → Finset G.Vertex := fun b => if b then V else U
abbrev PairLabel := DisjointRegionCuts.Label G (regions G U V)
abbrev pairLabel := DisjointRegionCuts.label G (regions G U V)
abbrev pairQuotient := quotient G (pairLabel G U V)
def firstVertex : (pairQuotient G U V).Vertex :=
  vertexEquiv (Sum.inl false : PairLabel G U V)
def secondVertex : DeletedVertex (firstVertex G U V) :=
  ⟨vertexEquiv (Sum.inl true : PairLabel G U V), by
    intro he
    have h := vertexEquiv.injective he
    exact Bool.noConfusion (Sum.inl.inj h)⟩
abbrev Links := MultigraphLink (pairQuotient G U V) (firstVertex G U V) (secondVertex G U V)
private theorem regions_disjoint (hUV : Disjoint U V) :
    Pairwise (fun i j => Disjoint (regions G U V i) (regions G U V j)) := by
  intro i j hij
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact hUV
  · exact hUV.symm
  · exact (hij rfl).elim
private theorem regions_connected
    (hU : (G.toSimpleGraph.induce (↑U : Set G.Vertex)).Connected)
    (hV : (G.toSimpleGraph.induce (↑V : Set G.Vertex)).Connected) :
    ∀ i, (G.toSimpleGraph.induce (↑(regions G U V i) : Set G.Vertex)).Connected := by
  intro i
  cases i
  · exact hU
  · exact hV
theorem zeroCut_pair_exact (hG : G.toSimpleGraph.Connected) (hUV : Disjoint U V)
    (hU : (G.toSimpleGraph.induce (↑U : Set G.Vertex)).Connected)
    (hV : (G.toSimpleGraph.induce (↑V : Set G.Vertex)).Connected) :
    Finite.density (fun x : G.CycleSpace => x ∈ G.zeroCutSpace U ∧ x ∈ G.zeroCutSpace V) =
      dyadic ((Nat.card (Links G U V) : ℤ) - 1) *
        Finite.density (fun x : G.CycleSpace => x ∈ G.zeroCutSpace U) *
        Finite.density (fun x : G.CycleSpace => x ∈ G.zeroCutSpace V) := by
  have hdisj := regions_disjoint G U V hUV
  have hfib := DisjointRegionCuts.connectedFibers G (regions G U V) hdisj
    (regions_connected G U V hU hV)
  have he (i : Bool) : FiberZeroCut G (pairLabel G U V) (Sum.inl i) =
      fun x : G.CycleSpace => x ∈ G.zeroCutSpace (regions G U V i) := by
    rw [DisjointRegionCuts.fiberZeroCut_eq G (regions G U V) hdisj]
    funext x
    exact propext (G.mem_zeroCutSpace_iff (regions G U V i) x).symm
  have hp := multigraph_zeroCut_pair (pairQuotient G U V)
    (quotient_connected G (pairLabel G U V) hG hfib)
    (firstVertex G U V) (secondVertex G U V)
  change Finite.density (fun x =>
    ZeroCutAt (pairQuotient G U V) (vertexEquiv (Sum.inl false : PairLabel G U V)) x ∧
    ZeroCutAt (pairQuotient G U V) (vertexEquiv (Sum.inl true : PairLabel G U V)) x) = _ at hp
  rw [← fiberZeroCut_pair_density G (pairLabel G U V) hfib (Sum.inl false) (Sum.inl true)] at hp
  change _ = dyadic ((Nat.card (Links G U V) : ℤ) - 1) *
    Finite.density (ZeroCutAt (pairQuotient G U V) (vertexEquiv (Sum.inl false : PairLabel G U V))) *
    Finite.density (ZeroCutAt (pairQuotient G U V) (vertexEquiv (Sum.inl true : PairLabel G U V))) at hp
  rw [← fiberZeroCut_density G (pairLabel G U V) hfib (Sum.inl false),
    ← fiberZeroCut_density G (pairLabel G U V) hfib (Sum.inl true), he false, he true] at hp
  exact hp
theorem incidentSeed_pair_exact (hG : G.toSimpleGraph.Connected) (hUV : Disjoint U V)
    (hU : (G.toSimpleGraph.induce (↑U : Set G.Vertex)).Connected)
    (hV : (G.toSimpleGraph.induce (↑V : Set G.Vertex)).Connected)
    (seed : G.internalCycleSpace U) (seed' : G.internalCycleSpace V) :
    Finite.density (fun x => G.IncidentSeed U seed x ∧ G.IncidentSeed V seed' x) =
      dyadic ((Nat.card (Links G U V) : ℤ) - 1) *
        Finite.density (G.IncidentSeed U seed) * Finite.density (G.IncidentSeed V seed') := by
  rw [G.incidentSeed_pair_density U V hUV seed seed',
    zeroCut_pair_exact G U V hG hUV hU hV,
    G.incidentSeed_density U seed, G.incidentSeed_density V seed']
  ring
theorem selectedSeed_pair_exact (hG : G.toSimpleGraph.Connected) (hUV : Disjoint U V)
    (hU : (G.toSimpleGraph.induce (↑U : Set G.Vertex)).Connected)
    (hV : (G.toSimpleGraph.induce (↑V : Set G.Vertex)).Connected)
    (seed : G.internalCycleSpace U) (seed' : G.internalCycleSpace V)
    (hdU : ∀ v ∈ U, G.selectedDegree seed.1.1 v = 2)
    (hdV : ∀ v ∈ V, G.selectedDegree seed'.1.1 v = 2)
    (hdegreeU : ∀ v ∈ U, G.degree v ≤ 3) (hdegreeV : ∀ v ∈ V, G.degree v ≤ 3) :
    Finite.density (fun x => G.SelectedSeed seed.1 x ∧ G.SelectedSeed seed'.1 x) =
      dyadic ((Nat.card (Links G U V) : ℤ) - 1) *
        Finite.density (G.SelectedSeed seed.1) * Finite.density (G.SelectedSeed seed'.1) := by
  have heU : G.SelectedSeed seed.1 = G.IncidentSeed U seed := by
    funext x
    exact propext (G.selectedSeed_iff_incidentSeed U seed hdU hdegreeU x)
  have heV : G.SelectedSeed seed'.1 = G.IncidentSeed V seed' := by
    funext x
    exact propext (G.selectedSeed_iff_incidentSeed V seed' hdV hdegreeV x)
  rw [heU, heV]
  exact incidentSeed_pair_exact G U V hG hUV hU hV seed seed'
theorem normalizedSelectedSeed_pair (hG : G.toSimpleGraph.Connected) (hUV : Disjoint U V)
    (hU : (G.toSimpleGraph.induce (↑U : Set G.Vertex)).Connected)
    (hV : (G.toSimpleGraph.induce (↑V : Set G.Vertex)).Connected)
    (seed : G.internalCycleSpace U) (seed' : G.internalCycleSpace V)
    (hdU : ∀ v ∈ U, G.selectedDegree seed.1.1 v = 2)
    (hdV : ∀ v ∈ V, G.selectedDegree seed'.1.1 v = 2)
    (hdegreeU : ∀ v ∈ U, G.degree v ≤ 3) (hdegreeV : ∀ v ∈ V, G.degree v ≤ 3) :
    average (fun x => G.normalizedSeedIndicator seed.1 x * G.normalizedSeedIndicator seed'.1 x) =
      dyadic ((Nat.card (Links G U V) : ℤ) - 1) *
        (1 / (2 : ℝ) ^ (G.seedSupport seed.1).card) *
          (1 / (2 : ℝ) ^ (G.seedSupport seed'.1).card) := by
  apply normalizedIndicator_joint_of_ratio
  · exact (lt_of_lt_of_le (by positivity) (G.selectedSeed_probability_ge seed.1)).ne'
  · exact (lt_of_lt_of_le (by positivity) (G.selectedSeed_probability_ge seed'.1)).ne'
  · exact selectedSeed_pair_exact G U V hG hUV hU hV seed seed' hdU hdV hdegreeU hdegreeV
end Erdos1016.FiniteMultiGraph.SeedPairCorrelation
end
end
section
private lemma connected_induce_supp_m74 {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) : (G.induce c.supp).Connected :=
  { preconnected := fun u v => by
      classical
      obtain ⟨p⟩ := c.reachable_of_mem_supp u.2 v.2
      exact ⟨p.induce c.supp fun w hw => by
        have : G.Reachable u.1 w := ⟨p.takeUntil w hw⟩
        have heq := SimpleGraph.ConnectedComponent.eq.2 this
        exact (c.mem_supp_iff w).mpr (heq.symm.trans ((c.mem_supp_iff u.1).mp u.2))⟩
    nonempty := by
      obtain ⟨v, hv⟩ := c.nonempty_supp
      exact ⟨⟨v, hv⟩⟩ }
noncomputable section
namespace Erdos1016.FiniteMultiGraph.ExteriorComponents
open SimpleGraph
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : FiniteMultiGraph) (U : Finset G.Vertex)
abbrev Inside := {v : G.Vertex // v ∈ U}
abbrev graph := G.toSimpleGraph.induce (↑U : Set G.Vertex)
abbrev Component := (graph G U).ConnectedComponent
noncomputable instance componentFintype : Fintype (Component G U) :=
  Fintype.ofSurjective (graph G U).connectedComponentMk Quot.mk_surjective
def vertices (c : Component G U) : Finset G.Vertex :=
  c.supp.toFinset.image Subtype.val
@[simp] theorem mem_vertices (c : Component G U) (v : G.Vertex) :
    v ∈ vertices G U c ↔ ∃ hv : v ∈ U, (graph G U).connectedComponentMk ⟨v, hv⟩ = c := by
  simp only [vertices, Finset.mem_image, Set.mem_toFinset,
    ConnectedComponent.mem_supp_iff]
  constructor
  · rintro ⟨⟨w, hw⟩, hc, rfl⟩
    exact ⟨hw, hc⟩
  · rintro ⟨hv, hc⟩
    exact ⟨⟨v, hv⟩, hc, rfl⟩
theorem vertices_subset (c : Component G U) : vertices G U c ⊆ U := by
  intro v hv
  exact ((mem_vertices G U c v).mp hv).choose
theorem vertices_disjoint : Pairwise (fun c d => Disjoint (vertices G U c) (vertices G U d)) := by
  intro c d hne
  apply Finset.disjoint_left.mpr
  intro v hvc hvd
  obtain ⟨hv, hc⟩ := (mem_vertices G U c v).mp hvc
  obtain ⟨hv', hd⟩ := (mem_vertices G U d v).mp hvd
  exact hne (hc.symm.trans hd)
theorem adjacent_stays (c : Component G U) {v w : G.Vertex}
    (hv : v ∈ vertices G U c) (hw : w ∈ U) (hvw : G.toSimpleGraph.Adj v w) :
    w ∈ vertices G U c := by
  obtain ⟨hvU, hc⟩ := (mem_vertices G U c v).mp hv
  apply (mem_vertices G U c w).mpr
  refine ⟨hw, ?_⟩
  exact (ConnectedComponent.connectedComponentMk_eq_of_adj
    (show (graph G U).Adj ⟨w, hw⟩ ⟨v, hvU⟩ from hvw.symm)).trans hc
theorem cut_subset (c : Component G U) : G.cutEdges (vertices G U c) ⊆ G.cutEdges U := by
  intro e he
  have he' : (G.src e ∈ vertices G U c ∧ G.dst e ∉ vertices G U c) ∨
      (G.src e ∉ vertices G U c ∧ G.dst e ∈ vertices G U c) := by
    simpa [cutEdges] using he
  have hout {v w : G.Vertex} (hv : v ∈ vertices G U c)
      (hw : w ∉ vertices G U c)
      (hedge : (G.src e = v ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = v)) : w ∉ U := by
    intro hwU
    apply hw
    apply adjacent_stays G U c hv hwU
    exact ⟨fun heq => hw (heq ▸ hv), e, hedge⟩
  rcases he' with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · have htU := hout hs ht (Or.inl ⟨rfl, rfl⟩)
    simp [cutEdges, vertices_subset G U c hs, htU]
  · have hsU := hout ht hs (Or.inr ⟨rfl, rfl⟩)
    simp [cutEdges, vertices_subset G U c ht, hsU]
theorem cuts_disjoint : Pairwise (fun c d =>
    Disjoint (G.cutEdges (vertices G U c)) (G.cutEdges (vertices G U d))) := by
  intro c d hne
  apply Finset.disjoint_left.mpr
  intro e hc hd
  have hc' : (G.src e ∈ vertices G U c ∧ G.dst e ∉ vertices G U c) ∨
      (G.src e ∉ vertices G U c ∧ G.dst e ∈ vertices G U c) := by simpa [cutEdges] using hc
  have hd' : (G.src e ∈ vertices G U d ∧ G.dst e ∉ vertices G U d) ∨
      (G.src e ∉ vertices G U d ∧ G.dst e ∈ vertices G U d) := by simpa [cutEdges] using hd
  have hU : (G.src e ∈ U ∧ G.dst e ∉ U) ∨ (G.src e ∉ U ∧ G.dst e ∈ U) := by
    simpa [cutEdges] using cut_subset G U c hc
  have hdis := Finset.disjoint_left.mp (vertices_disjoint G U hne)
  rcases hc' with hc' | hc' <;> rcases hd' with hd' | hd'
  · exact hdis hc'.1 hd'.1
  · rcases hU with hU | hU
    · exact hU.2 (vertices_subset G U d hd'.2)
    · exact hU.1 (vertices_subset G U c hc'.1)
  · rcases hU with hU | hU
    · exact hU.2 (vertices_subset G U c hc'.2)
    · exact hU.1 (vertices_subset G U d hd'.1)
  · exact hdis hc'.2 hd'.2
theorem sum_cut_card_le :
    (∑ c : Component G U, (G.cutEdges (vertices G U c)).card) ≤ (G.cutEdges U).card := by
  classical
  have hpair : (↑(Finset.univ : Finset (Component G U)) : Set (Component G U)).PairwiseDisjoint
      (fun c => G.cutEdges (vertices G U c)) := by
    intro c hc d hd hne
    exact cuts_disjoint G U hne
  rw [← Finset.card_biUnion hpair]
  apply Finset.card_le_card
  intro e he
  obtain ⟨c, hc, hec⟩ := Finset.mem_biUnion.mp he
  exact cut_subset G U c hec
theorem vertices_connected (c : Component G U) :
    (G.toSimpleGraph.induce (↑(vertices G U c) : Set G.Vertex)).Connected := by
  let H := (graph G U).induce c.supp
  let K := G.toSimpleGraph.induce (↑(vertices G U c) : Set G.Vertex)
  let f : H →g K := {
    toFun := fun v => ⟨v.1.1, (mem_vertices G U c v.1.1).mpr
      ⟨v.1.2, (ConnectedComponent.mem_supp_iff c v.1).mp v.2⟩⟩
    map_rel' := by intro a b h; exact h }
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨hv, hc⟩ := (mem_vertices G U c v.1).mp v.2
    exact ⟨⟨⟨v.1, hv⟩, (ConnectedComponent.mem_supp_iff c ⟨v.1, hv⟩).mpr hc⟩, Subtype.ext rfl⟩
  exact (connected_induce_supp_m74 c).map f hsurj
def Touches (P : Finset G.Vertex) (c : Component G U) : Prop :=
  ∃ v ∈ P, v ∈ vertices G U c
abbrev TouchedComponent (P : Finset G.Vertex) := {c : Component G U // Touches G U P c}
end Erdos1016.FiniteMultiGraph.ExteriorComponents
end
end
set_option maxHeartbeats 1500000 in
section
noncomputable section
namespace Erdos1016.FiniteMultiGraph.SeedPairCorrelation
open ConnectedContraction ExceptionalPartners
local instance pairGeometryDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : FiniteMultiGraph) (U V : Finset G.Vertex)
lemma pair_regions_disjoint (hUV : Disjoint U V) :
    Pairwise (fun i j => Disjoint (regions G U V i) (regions G U V j)) := by
  intro i j hij
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact hUV
  · exact hUV.symm
  · exact (hij rfl).elim
abbrev ExteriorVertex := {v : G.Vertex // v ∈ (U ∪ V)ᶜ}
abbrev DoubleDeletedVertex := DeletedVertex (secondVertex G U V)
abbrev doubleDeletedGraph := deleted (deleted (pairQuotient G U V).toSimpleGraph
  (firstVertex G U V)) (secondVertex G U V)
def outsideLabel (v : ExteriorVertex G U V) : DisjointRegionCuts.OutsideVertex G (regions G U V) :=
  ⟨v.1, by
    have hv : v.1 ∉ U ∧ v.1 ∉ V := by simpa using v.2
    intro i
    cases i
    · exact hv.1
    · exact hv.2⟩
def exteriorVertex (v : ExteriorVertex G U V) : DoubleDeletedVertex G U V :=
  ⟨⟨vertexEquiv (Sum.inr (outsideLabel G U V v) : PairLabel G U V), by
    intro h
    have h' := vertexEquiv.injective h
    cases h'⟩, by
      intro h
      have h' := vertexEquiv.injective (congrArg Subtype.val h)
      cases h'⟩
lemma exteriorVertex_injective : Function.Injective (exteriorVertex G U V) := by
  intro a b h
  have h' := vertexEquiv.injective (congrArg (fun v => v.1.1) h)
  have hv : outsideLabel G U V a = outsideLabel G U V b := Sum.inr.inj h'
  exact Subtype.ext (congrArg (fun z : DisjointRegionCuts.OutsideVertex G (regions G U V) => z.1) hv)
lemma exteriorVertex_surjective : Function.Surjective (exteriorVertex G U V) := by
  intro q
  let ve : PairLabel G U V ≃ (pairQuotient G U V).Vertex := vertexEquiv
  have hv := ve.apply_symm_apply q.1.1
  cases hl : ve.symm q.1.1 with
  | inl b =>
      rw [hl] at hv
      cases b
      · exact (q.1.2 hv.symm).elim
      · exact (q.2 (Subtype.ext hv.symm)).elim
  | inr v =>
      have hv' : v.1 ∈ (U ∪ V)ᶜ := by
        simp only [Finset.mem_compl, Finset.mem_union, not_or]
        exact ⟨v.2 false, v.2 true⟩
      refine ⟨⟨v.1, hv'⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      rw [hl] at hv
      exact hv
def exteriorVertexEquiv : ExteriorVertex G U V ≃ DoubleDeletedVertex G U V :=
  Equiv.ofBijective (exteriorVertex G U V)
    ⟨exteriorVertex_injective G U V, exteriorVertex_surjective G U V⟩
lemma quotient_adj_iff (a b : PairLabel G U V) :
    (pairQuotient G U V).toSimpleGraph.Adj (vertexEquiv a) (vertexEquiv b) ↔
      a ≠ b ∧ ∃ e : G.Edge,
        (pairLabel G U V (G.src e) = a ∧ pairLabel G U V (G.dst e) = b) ∨
        (pairLabel G U V (G.src e) = b ∧ pairLabel G U V (G.dst e) = a) := by
  constructor
  · rintro ⟨hab, e, he⟩
    refine ⟨fun h => hab (congrArg vertexEquiv h), ((edgeEquiv G (pairLabel G U V)).symm e).1, ?_⟩
    rcases he with h | h
    · exact Or.inl ⟨vertexEquiv.injective h.1, vertexEquiv.injective h.2⟩
    · exact Or.inr ⟨vertexEquiv.injective h.1, vertexEquiv.injective h.2⟩
  · rintro ⟨hab, e, he⟩
    have hc : pairLabel G U V (G.src e) ≠ pairLabel G U V (G.dst e) := by
      rcases he with h | h
      · exact h.1 ▸ h.2 ▸ hab
      · exact h.1 ▸ h.2 ▸ hab.symm
    refine ⟨fun h => hab (vertexEquiv.injective h), edgeEquiv G (pairLabel G U V) ⟨e, hc⟩, ?_⟩
    simpa only [pairQuotient, quotient, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq] using he
def exteriorGraphIso : ExteriorComponents.graph G (U ∪ V)ᶜ ≃g doubleDeletedGraph G U V where
  toEquiv := exteriorVertexEquiv G U V
  map_rel_iff' := by
    intro a b
    change (pairQuotient G U V).toSimpleGraph.Adj
      (vertexEquiv (Sum.inr (outsideLabel G U V a) : PairLabel G U V))
      (vertexEquiv (Sum.inr (outsideLabel G U V b) : PairLabel G U V)) ↔ G.toSimpleGraph.Adj a.1 b.1
    rw [quotient_adj_iff]
    simp only [ne_eq, Sum.inr.injEq, DisjointRegionCuts.label_eq_inr_iff]
    have hne : outsideLabel G U V a ≠ outsideLabel G U V b ↔ a.1 ≠ b.1 :=
      not_congr Subtype.ext_iff
    exact and_congr hne Iff.rfl
lemma adj_region_exterior_iff (hUV : Disjoint U V) (i : Bool) (v : ExteriorVertex G U V) :
    (pairQuotient G U V).toSimpleGraph.Adj
      (vertexEquiv (Sum.inl i : PairLabel G U V)) (exteriorVertex G U V v).1.1 ↔
      ∃ u ∈ regions G U V i, G.toSimpleGraph.Adj u v.1 := by
  change (pairQuotient G U V).toSimpleGraph.Adj
      (vertexEquiv (Sum.inl i : PairLabel G U V))
      (vertexEquiv (Sum.inr (outsideLabel G U V v) : PairLabel G U V)) ↔ _
  rw [quotient_adj_iff]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and,
    DisjointRegionCuts.label_eq_inl_iff G (regions G U V) (pair_regions_disjoint G U V hUV),
    DisjointRegionCuts.label_eq_inr_iff]
  constructor
  · rintro ⟨e, h | h⟩
    · refine ⟨G.src e, h.1, ?_, e, Or.inl ⟨rfl, h.2⟩⟩
      exact fun heq => (outsideLabel G U V v).2 i (heq ▸ h.1)
    · refine ⟨G.dst e, h.2, ?_, e, Or.inr ⟨h.1, rfl⟩⟩
      exact fun heq => (outsideLabel G U V v).2 i (heq ▸ h.2)
  · rintro ⟨u, hu, hne, e, h | h⟩
    · exact ⟨e, Or.inl ⟨h.1 ▸ hu, h.2⟩⟩
    · exact ⟨e, Or.inr ⟨h.1, h.2 ▸ hu⟩⟩
end Erdos1016.FiniteMultiGraph.SeedPairCorrelation
end
end
section
noncomputable section
namespace Erdos1016.FiniteMultiGraph
local instance directRegionEdgesDecidable (p : Prop) : Decidable p := Classical.propDecidable p
def directLabels (G : FiniteMultiGraph) (A B : Finset G.Vertex) : Finset G.Edge :=
  Finset.univ.filter (fun e => (G.src e ∈ A ∧ G.dst e ∈ B) ∨
    (G.src e ∈ B ∧ G.dst e ∈ A))
@[simp] theorem mem_directLabels (G : FiniteMultiGraph) (A B : Finset G.Vertex)
    (e : G.Edge) : e ∈ G.directLabels A B ↔
      (G.src e ∈ A ∧ G.dst e ∈ B) ∨ (G.src e ∈ B ∧ G.dst e ∈ A) := by
  simp [directLabels]
end Erdos1016.FiniteMultiGraph
end
end
set_option maxHeartbeats 1500000 in
section
noncomputable section
namespace Erdos1016.FiniteMultiGraph.SeedPairCorrelation
open ConnectedContraction ExceptionalPartners
local instance pairLinkCountDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : FiniteMultiGraph) (U V : Finset G.Vertex)
def BothAttached (c : ExteriorComponents.Component G (U ∪ V)ᶜ) : Prop :=
  (∃ u ∈ U, ∃ x ∈ ExteriorComponents.vertices G (U ∪ V)ᶜ c, G.toSimpleGraph.Adj u x) ∧
  (∃ v ∈ V, ∃ y ∈ ExteriorComponents.vertices G (U ∪ V)ᶜ c, G.toSimpleGraph.Adj v y)
def exteriorLinks : Finset (ExteriorComponents.Component G (U ∪ V)ᶜ) :=
  Finset.univ.filter (BothAttached G U V)
abbrev DirectLink := {e : CutIncidence (pairQuotient G U V) (firstVertex G U V) //
  otherEndpoint (pairQuotient G U V) (firstVertex G U V) e = secondVertex G U V}
abbrev ComponentLink := TerminalBranch (deleted (pairQuotient G U V).toSimpleGraph
  (firstVertex G U V))
  (attachmentVertices (otherEndpoint (pairQuotient G U V) (firstVertex G U V)))
  (secondVertex G U V)
def directLinkOriginal (hUV : Disjoint U V) (e : DirectLink G U V) :
    {f : G.Edge // f ∈ G.directLabels U V} := by
  let f := ((edgeEquiv G (pairLabel G U V)).symm e.1.1).1
  refine ⟨f, (G.mem_directLabels U V f).mpr ?_⟩
  have he := (otherEndpoint_eq_iff (pairQuotient G U V) (firstVertex G U V)
    e.1 (secondVertex G U V)).mp (congrArg Subtype.val e.2)
  have hlabel (b : Bool) (w : G.Vertex) :
      pairLabel G U V w = Sum.inl b ↔ w ∈ regions G U V b :=
    DisjointRegionCuts.label_eq_inl_iff G (regions G U V) (pair_regions_disjoint G U V hUV) w b
  rcases he with h | h
  · exact Or.inl ⟨(hlabel false _).mp (vertexEquiv.injective h.1),
      (hlabel true _).mp (vertexEquiv.injective h.2)⟩
  · exact Or.inr ⟨(hlabel true _).mp (vertexEquiv.injective h.2),
      (hlabel false _).mp (vertexEquiv.injective h.1)⟩
lemma directLinkOriginal_injective (hUV : Disjoint U V) :
    Function.Injective (directLinkOriginal G U V hUV) := by
  intro e f h
  apply Subtype.ext
  apply Subtype.ext
  apply (edgeEquiv G (pairLabel G U V)).symm.injective
  apply Subtype.ext
  exact congrArg (fun z : {f : G.Edge // f ∈ G.directLabels U V} => z.1) h
def componentOriginal (c : (doubleDeletedGraph G U V).ConnectedComponent) :
    ExteriorComponents.Component G (U ∪ V)ᶜ :=
  (exteriorGraphIso G U V).symm.connectedComponentEquiv c
lemma mem_componentOriginal (q : DoubleDeletedVertex G U V)
    (c : (doubleDeletedGraph G U V).ConnectedComponent)
    (hc : (doubleDeletedGraph G U V).connectedComponentMk q = c) :
    ((exteriorGraphIso G U V).symm q).1 ∈
      ExteriorComponents.vertices G (U ∪ V)ᶜ (componentOriginal G U V c) := by
  apply (ExteriorComponents.mem_vertices G (U ∪ V)ᶜ _ _).mpr
  refine ⟨((exteriorGraphIso G U V).symm q).2, ?_⟩
  exact congrArg (exteriorGraphIso G U V).symm.connectedComponentEquiv hc
lemma componentLink_bothAttached (hUV : Disjoint U V) (c : ComponentLink G U V) :
    BothAttached G U V (componentOriginal G U V c.1) := by
  have hcond := (terminalBranch_condition_iff
    (deleted (pairQuotient G U V).toSimpleGraph (firstVertex G U V))
    (attachmentVertices (otherEndpoint (pairQuotient G U V) (firstVertex G U V)))
    (secondVertex G U V) c.1).mp c.2
  obtain ⟨⟨t, ht, htc⟩, ⟨v, hv, hvc⟩⟩ := hcond
  have hout (q : DoubleDeletedVertex G U V) :
      exteriorVertex G U V ((exteriorGraphIso G U V).symm q) = q :=
    (exteriorGraphIso G U V).apply_symm_apply q
  have hta : (pairQuotient G U V).toSimpleGraph.Adj (firstVertex G U V) t.1.1 := by
    simp only [attachmentVertices, Finset.mem_image, Finset.mem_univ, true_and] at ht
    obtain ⟨e, he⟩ := ht
    have he' := (otherEndpoint_eq_iff (pairQuotient G U V) (firstVertex G U V)
      e t.1).mp (congrArg Subtype.val he)
    refine ⟨t.1.2.symm, e.1, ?_⟩
    exact he'.elim Or.inl (fun h => Or.inr ⟨h.2, h.1⟩)
  have hfirst : ∃ u ∈ U,
      G.toSimpleGraph.Adj u ((exteriorGraphIso G U V).symm t).1 := by
    apply (adj_region_exterior_iff G U V hUV false _).mp
    rw [hout]
    exact hta
  have hsecond : ∃ u ∈ V,
      G.toSimpleGraph.Adj u ((exteriorGraphIso G U V).symm v).1 := by
    apply (adj_region_exterior_iff G U V hUV true _).mp
    rw [hout]
    exact hv
  obtain ⟨u, hu, hut⟩ := hfirst
  obtain ⟨w, hw, hwv⟩ := hsecond
  exact ⟨⟨u, hu, _, mem_componentOriginal G U V t c.1 htc, hut⟩,
    ⟨w, hw, _, mem_componentOriginal G U V v c.1 hvc, hwv⟩⟩
def componentLinkOriginal (hUV : Disjoint U V) (c : ComponentLink G U V) :
    {d // d ∈ exteriorLinks G U V} :=
  ⟨componentOriginal G U V c.1,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, componentLink_bothAttached G U V hUV c⟩⟩
lemma componentLinkOriginal_injective (hUV : Disjoint U V) :
    Function.Injective (componentLinkOriginal G U V hUV) := by
  intro c d h
  apply Subtype.ext
  exact (exteriorGraphIso G U V).symm.connectedComponentEquiv.injective (congrArg Subtype.val h)
theorem links_card_le_direct_add_exterior (hUV : Disjoint U V) :
    Nat.card (Links G U V) ≤ (G.directLabels U V).card + (exteriorLinks G U V).card := by
  have h := Fintype.card_le_of_injective
    (Sum.map (directLinkOriginal G U V hUV) (componentLinkOriginal G U V hUV))
    ((directLinkOriginal_injective G U V hUV).sumMap
      (componentLinkOriginal_injective G U V hUV))
  change Nat.card (DirectLink G U V ⊕ ComponentLink G U V) ≤ _
  simpa only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe] using h
end Erdos1016.FiniteMultiGraph.SeedPairCorrelation
end
end
section
noncomputable section
namespace Erdos1016.FiniteMultiGraph.InducedSimpleRealization
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : FiniteMultiGraph) (R : Finset G.Vertex)
abbrev RetainedVertex := {v : G.Vertex // v ∈ R}
abbrev RetainedEdge := {e : G.Edge // e ∈ G.internalEdges R}
def vertexEquiv : RetainedVertex G R ≃ Fin (Fintype.card (RetainedVertex G R)) :=
  Fintype.equivFin _
def edgeEquiv : RetainedEdge G R ≃ Fin (Fintype.card (RetainedEdge G R)) :=
  Fintype.equivFin _
theorem source_mem (e : RetainedEdge G R) : G.src e.1 ∈ R :=
  (Finset.mem_filter.mp e.2).2.1
theorem target_mem (e : RetainedEdge G R) : G.dst e.1 ∈ R :=
  (Finset.mem_filter.mp e.2).2.2
variable
  (hloop : ∀ e ∈ G.internalEdges R, G.src e ≠ G.dst e)
  (hsimple : ∀ e ∈ G.internalEdges R, ∀ f ∈ G.internalEdges R,
    ((G.src e = G.src f ∧ G.dst e = G.dst f) ∨
      (G.src e = G.dst f ∧ G.dst e = G.src f)) → e = f)
def graph : PhysicalGraph where
  vertexCount := Fintype.card (RetainedVertex G R)
  edgeCount := Fintype.card (RetainedEdge G R)
  src e := vertexEquiv G R ⟨G.src ((edgeEquiv G R).symm e).1, source_mem G R _⟩
  dst e := vertexEquiv G R ⟨G.dst ((edgeEquiv G R).symm e).1, target_mem G R _⟩
  noLoops e heq := hloop _ ((edgeEquiv G R).symm e).2
    (congrArg Subtype.val ((vertexEquiv G R).injective heq))
  simple e f heq := by
    apply (edgeEquiv G R).symm.injective
    apply Subtype.ext
    apply hsimple _ ((edgeEquiv G R).symm e).2 _ ((edgeEquiv G R).symm f).2
    rcases heq with heq | heq
    · exact Or.inl ⟨congrArg Subtype.val ((vertexEquiv G R).injective heq.1),
        congrArg Subtype.val ((vertexEquiv G R).injective heq.2)⟩
    · exact Or.inr ⟨congrArg Subtype.val ((vertexEquiv G R).injective heq.1),
        congrArg Subtype.val ((vertexEquiv G R).injective heq.2)⟩
@[simp] theorem graph_vertexCount : (graph G R hloop hsimple).vertexCount = R.card := by
  simp [graph, RetainedVertex, Fintype.card_coe]
@[simp] theorem graph_edgeCount : (graph G R hloop hsimple).edgeCount = (G.internalEdges R).card := by
  simp [graph, RetainedEdge, Fintype.card_coe]
@[simp] theorem graph_src (e : RetainedEdge G R) :
    (graph G R hloop hsimple).src (edgeEquiv G R e) =
      vertexEquiv G R ⟨G.src e.1, source_mem G R e⟩ := by simp [graph]
@[simp] theorem graph_dst (e : RetainedEdge G R) :
    (graph G R hloop hsimple).dst (edgeEquiv G R e) =
      vertexEquiv G R ⟨G.dst e.1, target_mem G R e⟩ := by simp [graph]
def vertex (v : (graph G R hloop hsimple).Vertex) : G.Vertex :=
  ((vertexEquiv G R).symm v).1
def edge (e : (graph G R hloop hsimple).Edge) : G.Edge :=
  ((edgeEquiv G R).symm e).1
theorem vertex_injective : Function.Injective (vertex G R hloop hsimple) := by
  intro u v h
  exact (vertexEquiv G R).symm.injective (Subtype.ext h)
theorem edge_injective : Function.Injective (edge G R hloop hsimple) := by
  intro e f h
  exact (edgeEquiv G R).symm.injective (Subtype.ext h)
@[simp] theorem vertex_src (e : (graph G R hloop hsimple).Edge) :
    vertex G R hloop hsimple ((graph G R hloop hsimple).src e) =
      G.src (edge G R hloop hsimple e) := by simp [vertex, graph, edge]
@[simp] theorem vertex_dst (e : (graph G R hloop hsimple).Edge) :
    vertex G R hloop hsimple ((graph G R hloop hsimple).dst e) =
      G.dst (edge G R hloop hsimple e) := by simp [vertex, graph, edge]
theorem graph_adj_iff (u v : RetainedVertex G R) :
    (graph G R hloop hsimple).toSimpleGraph.Adj (vertexEquiv G R u) (vertexEquiv G R v) ↔
      G.toSimpleGraph.Adj u.1 v.1 := by
  constructor
  · rintro ⟨e, he, h | h⟩
    · have hs := congrArg (vertex G R hloop hsimple) h.1
      have ht := congrArg (vertex G R hloop hsimple) h.2
      simp only [vertex, graph, edge, Equiv.symm_apply_apply] at hs ht
      refine ⟨?_, edge G R hloop hsimple e, Or.inl ⟨hs, ht⟩⟩
      intro huv
      exact hloop _ ((edgeEquiv G R).symm e).2 (hs.trans (huv.trans ht.symm))
    · have hs := congrArg (vertex G R hloop hsimple) h.1
      have ht := congrArg (vertex G R hloop hsimple) h.2
      simp only [vertex, graph, edge, Equiv.symm_apply_apply] at hs ht
      refine ⟨?_, edge G R hloop hsimple e, Or.inr ⟨hs, ht⟩⟩
      intro huv
      exact hloop _ ((edgeEquiv G R).symm e).2 (hs.trans (huv.symm.trans ht.symm))
  · rintro ⟨hne, e, he⟩
    have hemem : e ∈ G.internalEdges R := by
      rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [internalEdges, hs, ht, u.2, v.2]
    refine ⟨edgeEquiv G R ⟨e, hemem⟩, one_ne_zero, ?_⟩
    rw [graph_src, graph_dst]
    rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact Or.inl ⟨congrArg (vertexEquiv G R) (Subtype.ext hs),
        congrArg (vertexEquiv G R) (Subtype.ext ht)⟩
    · exact Or.inr ⟨congrArg (vertexEquiv G R) (Subtype.ext hs),
        congrArg (vertexEquiv G R) (Subtype.ext ht)⟩
end Erdos1016.FiniteMultiGraph.InducedSimpleRealization
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.FiniteMultiGraph.InducedSimpleRealization
local instance inducedCycleSpaceDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : FiniteMultiGraph) (R : Finset G.Vertex)
  (hloop : ∀ e ∈ G.internalEdges R, G.src e ≠ G.dst e)
  (hsimple : ∀ e ∈ G.internalEdges R, ∀ f ∈ G.internalEdges R,
    ((G.src e = G.src f ∧ G.dst e = G.dst f) ∨
      (G.src e = G.dst f ∧ G.dst e = G.src f)) → e = f)
def liftWord : (graph G R hloop hsimple).Word →ₗ[F₂] G.EdgeWord where
  toFun x e := if he : e ∈ G.internalEdges R then x (edgeEquiv G R ⟨e, he⟩) else 0
  map_add' x y := by
    funext e
    by_cases he : e ∈ G.internalEdges R <;> simp [he]; rfl
  map_smul' a x := by
    funext e
    by_cases he : e ∈ G.internalEdges R <;> simp [he]; rfl
@[simp] theorem liftWord_edge (x : (graph G R hloop hsimple).Word)
    (e : (graph G R hloop hsimple).Edge) :
    liftWord G R hloop hsimple x (edge G R hloop hsimple e) = x e := by
  simp [liftWord, edge, ((edgeEquiv G R).symm e).2]
  exact congrArg x (Equiv.apply_symm_apply _ _)
theorem liftWord_zero_outside (x : (graph G R hloop hsimple).Word)
    (e : G.Edge) (he : e ∉ G.internalEdges R) : liftWord G R hloop hsimple x e = 0 := by
  simp [liftWord, he]
theorem liftWord_injective : Function.Injective (liftWord G R hloop hsimple) := by
  intro x y hxy
  funext e
  simpa only [liftWord_edge] using congrFun hxy (edge G R hloop hsimple e)
theorem sum_retained {A : Type*} [AddCommMonoid A] (f : G.Edge → A)
    (hf : ∀ e, e ∉ G.internalEdges R → f e = 0) :
    (∑ e : G.Edge, f e) = ∑ e : (graph G R hloop hsimple).Edge, f (edge G R hloop hsimple e) := by
  have hzero : (∑ e : {e : G.Edge // e ∉ G.internalEdges R}, f e.1) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    exact hf e.1 e.2
  have hsum := Fintype.sum_subtype_add_sum_subtype (fun e => e ∈ G.internalEdges R) f
  rw [hzero, add_zero] at hsum
  calc
    _ = ∑ e : RetainedEdge G R, f e.1 := by
      convert hsum.symm using 1 <;> congr
      exact Subsingleton.elim _ _
    _ = _ := Fintype.sum_equiv (edgeEquiv G R) _ _ (by intro e; simp [edge])
theorem boundary_liftWord (x : (graph G R hloop hsimple).Word)
    (v : (graph G R hloop hsimple).Vertex) :
    G.boundary (liftWord G R hloop hsimple x) (vertex G R hloop hsimple v) =
      (graph G R hloop hsimple).boundary x v := by
  change (∑ e : G.Edge, _) = _
  rw [sum_retained G R hloop hsimple (A := F₂) _ (by
    intro e he
    rw [liftWord_zero_outside G R hloop hsimple x e he]
    simp)]
  change _ = ∑ e : (graph G R hloop hsimple).Edge,
    ((if (graph G R hloop hsimple).src e = v then x e else 0) +
      (if (graph G R hloop hsimple).dst e = v then x e else 0))
  apply Finset.sum_congr rfl
  intro e he
  rw [liftWord_edge, ← vertex_src, ← vertex_dst]
  simp only [(vertex_injective G R hloop hsimple).eq_iff]
theorem boundary_liftWord_outside (x : (graph G R hloop hsimple).Word)
    (v : G.Vertex) (hv : v ∉ R) : G.boundary (liftWord G R hloop hsimple x) v = 0 := by
  change (∑ e : G.Edge, _) = 0
  apply Finset.sum_eq_zero
  intro e he
  by_cases hmem : e ∈ G.internalEdges R
  · have hs : G.src e ≠ v := fun h => hv (h ▸ (Finset.mem_filter.mp hmem).2.1)
    have ht : G.dst e ≠ v := fun h => hv (h ▸ (Finset.mem_filter.mp hmem).2.2)
    simp [hs, ht]
  · rw [liftWord_zero_outside G R hloop hsimple x e hmem]
    simp
def liftCycleSpace : (graph G R hloop hsimple).CycleSpace →ₗ[F₂] G.CycleSpace where
  toFun x := ⟨liftWord G R hloop hsimple x.1, by
    rw [LinearMap.mem_ker]
    funext v
    by_cases hv : v ∈ R
    · have h := boundary_liftWord G R hloop hsimple x.1 (vertexEquiv G R ⟨v, hv⟩)
      have hz := congrFun x.2 (vertexEquiv G R ⟨v, hv⟩)
      have h' := h.trans hz
      simp only [vertex, Equiv.symm_apply_apply] at h'
      exact h'
    · exact boundary_liftWord_outside G R hloop hsimple x.1 v hv⟩
  map_add' _ _ := by apply Subtype.ext; exact map_add _ _ _
  map_smul' _ _ := by apply Subtype.ext; exact map_smul _ _ _
theorem liftCycleSpace_injective : Function.Injective (liftCycleSpace G R hloop hsimple) := by
  intro x y hxy
  apply Subtype.ext
  exact liftWord_injective G R hloop hsimple (congrArg Subtype.val hxy)
private theorem physical_selectedDegree_endpoints (H : PhysicalGraph) (x : H.Word) (v : H.Vertex) :
    H.selectedDegree x v = ∑ e, if x e ≠ 0 then
      (if H.src e = v then 1 else 0) + (if H.dst e = v then 1 else 0) else 0 := by
  unfold PhysicalGraph.selectedDegree
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hx : x e = 0 <;> by_cases hs : H.src e = v <;> by_cases ht : H.dst e = v
  all_goals try simp [hx, hs, ht, PhysicalGraph.incident]
  exact (H.noLoops e (hs.trans ht.symm)).elim
theorem selectedDegree_liftWord (x : (graph G R hloop hsimple).Word)
    (v : (graph G R hloop hsimple).Vertex) :
    G.selectedDegree (liftWord G R hloop hsimple x) (vertex G R hloop hsimple v) =
      (graph G R hloop hsimple).selectedDegree x v := by
  rw [G.selectedDegree_eq_sum_endpoints, physical_selectedDegree_endpoints]
  rw [sum_retained G R hloop hsimple (A := ℕ) _ (by
    intro e he
    rw [liftWord_zero_outside G R hloop hsimple x e he]
    simp)]
  apply Finset.sum_congr rfl
  intro e he
  rw [liftWord_edge, ← vertex_src, ← vertex_dst]
  simp only [(vertex_injective G R hloop hsimple).eq_iff]
end Erdos1016.FiniteMultiGraph.InducedSimpleRealization
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.FiniteMultiGraph.InducedSimpleRealization
open BoundaryDecay
local instance inducedCycleSeedDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : FiniteMultiGraph) (R : Finset G.Vertex)
  (hloop : ∀ e ∈ G.internalEdges R, G.src e ≠ G.dst e)
  (hsimple : ∀ e ∈ G.internalEdges R, ∀ f ∈ G.internalEdges R,
    ((G.src e = G.src f ∧ G.dst e = G.dst f) ∨
      (G.src e = G.dst f ∧ G.dst e = G.src f)) → e = f)
def cycleRegion (C : (graph G R hloop hsimple).CycleWord) : Finset G.Vertex :=
  (Cycle.vertices C).image (vertex G R hloop hsimple)
theorem cycleRegion_subset (C : (graph G R hloop hsimple).CycleWord) :
    cycleRegion G R hloop hsimple C ⊆ R := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  exact ((vertexEquiv G R).symm u).2
@[simp] theorem mem_cycleRegion_vertex (C : (graph G R hloop hsimple).CycleWord)
    (v : (graph G R hloop hsimple).Vertex) :
    vertex G R hloop hsimple v ∈ cycleRegion G R hloop hsimple C ↔ v ∈ Cycle.vertices C := by
  constructor
  · intro hv
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hv
    exact (vertex_injective G R hloop hsimple huv) ▸ hu
  · intro hv
    exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
theorem cycleRegion_card (C : (graph G R hloop hsimple).CycleWord) :
    (cycleRegion G R hloop hsimple C).card = BoundaryDecay.Cycle.length C := by
  rw [cycleRegion, Finset.card_image_of_injective _ (vertex_injective G R hloop hsimple)]
  exact (Cycle.length_eq_vertices_card C).symm
theorem liftCycle_supported (C : (graph G R hloop hsimple).CycleWord) :
    ∀ e, e ∉ G.internalEdges (cycleRegion G R hloop hsimple C) →
      liftWord G R hloop hsimple C.1 e = 0 := by
  intro e he
  by_cases hmem : e ∈ G.internalEdges R
  · let f : (graph G R hloop hsimple).Edge := edgeEquiv G R ⟨e, hmem⟩
    have hef : edge G R hloop hsimple f = e := by simp [f, edge]
    rw [← hef, liftWord_edge]
    by_contra hn
    apply he
    have hs := src_mem_used_of_ne_zero C.1 f hn
    have ht := dst_mem_used_of_ne_zero C.1 f hn
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hsrc : vertex G R hloop hsimple ((graph G R hloop hsimple).src f) = G.src e := by
        rw [vertex_src, hef]
      exact Finset.mem_image.mpr ⟨_, hs, hsrc⟩
    · have hdst : vertex G R hloop hsimple ((graph G R hloop hsimple).dst f) = G.dst e := by
        rw [vertex_dst, hef]
      exact Finset.mem_image.mpr ⟨_, ht, hdst⟩
  · exact liftWord_zero_outside G R hloop hsimple C.1 e hmem
def cycleSeed (C : (graph G R hloop hsimple).CycleWord) :
    G.internalCycleSpace (cycleRegion G R hloop hsimple C) :=
  ⟨liftCycleSpace G R hloop hsimple (Cycle.seed C), liftCycle_supported G R hloop hsimple C⟩
theorem cycleSeed_nonzero (C : (graph G R hloop hsimple).CycleWord) :
    cycleSeed G R hloop hsimple C ≠ 0 := by
  intro h
  have hw : liftWord G R hloop hsimple C.1 = 0 :=
    congrArg (fun z : G.internalCycleSpace (cycleRegion G R hloop hsimple C) => z.1.1) h
  have hinj := liftWord_injective G R hloop hsimple
  exact C.2.1 (hinj (by simpa only [map_zero] using hw))
theorem cycleSeed_degree (C : (graph G R hloop hsimple).CycleWord) :
    ∀ v ∈ cycleRegion G R hloop hsimple C,
      G.selectedDegree (cycleSeed G R hloop hsimple C).1.1 v = 2 := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  change G.selectedDegree (liftWord G R hloop hsimple C.1) (vertex G R hloop hsimple u) = 2
  rw [selectedDegree_liftWord]
  exact C.2.2.2.2 u hu
theorem cycleSeed_connected (C : (graph G R hloop hsimple).CycleWord) :
    ((G.selectedGraph (cycleSeed G R hloop hsimple C).1.1).induce
      (↑(cycleRegion G R hloop hsimple C) : Set G.Vertex)).Connected := by
  let f : ((graph G R hloop hsimple).selectedGraph C.1).induce (↑(Cycle.vertices C) : Set _) →g
      (G.selectedGraph (cycleSeed G R hloop hsimple C).1.1).induce
        (↑(cycleRegion G R hloop hsimple C) : Set G.Vertex) := {
    toFun := fun v => ⟨vertex G R hloop hsimple v.1, Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩
    map_rel' := by
      intro u v huv
      rcases huv with ⟨e, he, hend⟩
      refine ⟨?_, edge G R hloop hsimple e, ?_, ?_⟩
      · intro hsame
        have huv' := vertex_injective G R hloop hsimple hsame
        rcases hend with h | h
        · exact (graph G R hloop hsimple).noLoops e (h.1.trans (huv'.trans h.2.symm))
        · exact (graph G R hloop hsimple).noLoops e (h.1.trans (huv'.symm.trans h.2.symm))
      · change liftWord G R hloop hsimple C.1 (edge G R hloop hsimple e) ≠ 0
        simpa only [liftWord_edge] using he
      · rcases hend with h | h
        · exact Or.inl ⟨(vertex_src G R hloop hsimple e).symm.trans (congrArg _ h.1),
            (vertex_dst G R hloop hsimple e).symm.trans (congrArg _ h.2)⟩
        · exact Or.inr ⟨(vertex_src G R hloop hsimple e).symm.trans (congrArg _ h.1),
            (vertex_dst G R hloop hsimple e).symm.trans (congrArg _ h.2)⟩ }
  apply SimpleGraph.Connected.map f _ C.2.2.2.1
  intro v
  obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp v.2
  exact ⟨⟨u, hu⟩, Subtype.ext huv⟩
theorem cycleRegion_connected (C : (graph G R hloop hsimple).CycleWord) :
    (G.toSimpleGraph.induce (↑(cycleRegion G R hloop hsimple C) : Set G.Vertex)).Connected := by
  apply SimpleGraph.Connected.mono _ (cycleSeed_connected G R hloop hsimple C)
  intro u v huv
  rcases huv with ⟨hne, e, he, hend⟩
  exact ⟨hne, e, hend⟩
theorem cycleSeed_support_card (C : (graph G R hloop hsimple).CycleWord) :
    (G.seedSupport (cycleSeed G R hloop hsimple C).1).card = BoundaryDecay.Cycle.length C := by
  rw [← cycleRegion_card G R hloop hsimple C]
  exact G.support_card_eq_of_two_regular _ _ (cycleSeed_degree G R hloop hsimple C)
    (cycleSeed G R hloop hsimple C).2
theorem cycleSeed_injective : Function.Injective
    (fun C : (graph G R hloop hsimple).CycleWord => (cycleSeed G R hloop hsimple C).1) := by
  intro C D hCD
  apply Subtype.ext
  have h := liftCycleSpace_injective G R hloop hsimple hCD
  exact congrArg (fun z : (graph G R hloop hsimple).CycleSpace => z.1) h
end Erdos1016.FiniteMultiGraph.InducedSimpleRealization
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.BoundaryDecay
local instance smallCutDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
theorem small_cut_event_bound (s : Finset ι) (hs : s.Nonempty)
    (P : ι → Ω → Prop) (forest : Ω → Prop) (exceptional : ι → ι → Prop) (d : ℕ)
    (hprob : ∀ i ∈ s, 1 / (2 : ℝ) ^ (d + 1) ≤ Finite.density (P i))
    (hexceptional : ∀ i ∈ s, (s.filter fun j => i ≠ j ∧ exceptional i j).card ≤ d)
    (hordinary : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ exceptional i j →
      Finite.density (fun x => P i x ∧ P j x) ≤
        2 * Finite.density (P i) * Finite.density (P j))
    (hforest : ∀ x, forest x → ∀ i ∈ s, ¬ P i x) :
    Finite.density forest ≤ (1 / 2 : ℝ) + ((d : ℝ) + 1) * (2 : ℝ) ^ d /
      (2 * (s.card : ℝ)) := by
  classical
  let μ : ℝ := ∑ i ∈ s, Finite.density (P i)
  have hcard : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hμlower : (s.card : ℝ) / (2 : ℝ) ^ (d + 1) ≤ μ := by
    have h := Finset.sum_le_sum hprob
    simpa [μ, div_eq_mul_inv] using h
  have hμ : 0 < μ := (div_pos hcard (by positivity)).trans_le hμlower
  have hrow (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s, if i ≠ j ∧ exceptional i j then
        average (fun x => indicator (P i) x * indicator (P j) x) else 0) ≤
          (d : ℝ) * Finite.density (P i) := by
    have hpair (j : ι) : average (fun x => indicator (P i) x * indicator (P j) x) ≤
        Finite.density (P i) := by
      rw [← average_indicator]
      apply average_mono
      intro x
      by_cases hpi : P i x <;> by_cases hpj : P j x <;> simp [indicator, hpi, hpj]
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ s) =>
      show (if i ≠ j ∧ exceptional i j then
        average (fun x => indicator (P i) x * indicator (P j) x) else 0) ≤
          (if i ≠ j ∧ exceptional i j then Finite.density (P i) else 0) from by
        split_ifs <;> simp only [le_refl, hpair])
    have hcount : (∑ j ∈ s, if i ≠ j ∧ exceptional i j then Finite.density (P i) else 0) =
        ((s.filter fun j => i ≠ j ∧ exceptional i j).card : ℝ) * Finite.density (P i) := by
      rw [← Finset.sum_filter]
      simp
    rw [hcount] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hexceptional i hi)
      (Finite.density_nonneg _))
  have hsecond := weighted_sum_second_moment_le s (fun i => indicator (P i))
    (fun i => Finite.density (P i)) exceptional (d : ℝ)
    (fun i _ x => by simp only [indicator]; split_ifs <;> norm_num)
    (fun i _ x => by simp only [indicator]; split_ifs <;> norm_num)
    (fun i _ => average_indicator (P i))
    (fun i hi j hj hij he => by
      simpa only [indicator_mul, average_indicator] using hordinary i hi j hj hij he) hrow
  have hzero := zero_density_le_half_add_of_second_moment
    (fun x => ∑ i ∈ s, indicator (P i) x) μ ((d : ℝ) + 1) hμ (by positivity)
    (by simp [μ]) (by simpa [μ, add_comm] using hsecond)
  have hforestzero : Finite.density forest ≤
      Finite.density (fun x => (∑ i ∈ s, indicator (P i) x) = 0) := by
    rw [← average_indicator, ← average_indicator]
    apply average_mono
    intro x
    by_cases hx : forest x
    · have hz : (∑ i ∈ s, indicator (P i) x) = 0 :=
        Finset.sum_eq_zero (fun i hi => by simp [indicator, hforest x hx i hi])
      change (if forest x then (1 : ℝ) else 0) ≤
        if (∑ i ∈ s, indicator (P i) x) = 0 then 1 else 0
      rw [if_pos hx, if_pos hz]
    · simp only [indicator, hx, ↓reduceIte]
      split_ifs <;> norm_num
      all_goals split_ifs <;> norm_num
  have hquot : ((d : ℝ) + 1) / (4 * μ + 2 * ((d : ℝ) + 1)) ≤
      ((d : ℝ) + 1) * (2 : ℝ) ^ d / (2 * (s.card : ℝ)) := by
    have hfirst : ((d : ℝ) + 1) / (4 * μ + 2 * ((d : ℝ) + 1)) ≤
        ((d : ℝ) + 1) / (4 * ((s.card : ℝ) / (2 : ℝ) ^ (d + 1))) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    have hid : ((d : ℝ) + 1) / (4 * ((s.card : ℝ) / (2 : ℝ) ^ (d + 1))) =
        ((d : ℝ) + 1) * (2 : ℝ) ^ d / (2 * (s.card : ℝ)) := by
      rw [pow_succ]
      field_simp
      ring
    exact hid ▸ hfirst
  linarith
end Erdos1016.BoundaryDecay
end
end
section
noncomputable section
namespace Erdos1016.FiniteMultiGraph
open BoundaryDecay
variable {ι : Type*} [Fintype ι]
local instance smallCutRegionDecidable (p : Prop) : Decidable p := Classical.propDecidable p
theorem smallCut_forest_bound (G : FiniteMultiGraph) (U : ι → Finset G.Vertex)
    (hG : G.toSimpleGraph.Connected)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hconn : ∀ i, (G.toSimpleGraph.induce (↑(U i) : Set G.Vertex)).Connected)
    (s : Finset ι) (hs : s.Nonempty) (d : ℕ)
    (hcut : ∀ i ∈ s, (G.cutEdges (U i)).card ≤ d)
    (hcyclic : ∀ i ∈ s, ∃ z : G.internalCycleSpace (U i), z ≠ 0)
    (E : Finset G.Edge) (hE : ∀ i ∈ s, G.internalEdges (U i) ⊆ E) :
    Finite.density (fun x : G.CycleSpace => G.IsForestWord (G.restrictEdges E x.1)) ≤
      (1 / 2 : ℝ) + ((d : ℝ) + 1) * (2 : ℝ) ^ d / (2 * (s.card : ℝ)) := by
  apply small_cut_event_bound s hs (fun i => G.RegionCycleEvent (U i))
    (fun x => G.IsForestWord (G.restrictEdges E x.1)) (DisjointRegionCuts.Exceptional G U) d
  · intro i hi
    exact G.regionCycleEvent_probability_ge (U i) (hcyclic i hi) d (hcut i hi)
  · intro i hi
    have h := DisjointRegionCuts.exceptional_partner_card_le G U hG hdisj hconn i s
    have heq : (s.filter fun j => i ≠ j ∧ DisjointRegionCuts.Exceptional G U i j) =
        s.filter fun j => j ≠ i ∧ DisjointRegionCuts.Exceptional G U i j := by
      ext j
      simp only [Finset.mem_filter, ne_comm]
    rw [heq]
    exact h.trans (hcut i hi)
  · intro i hi j hj hij hordinary
    apply G.regionCycleEvent_pair_le (U i) (U j) (hdisj hij) 2
    have hcutpair := le_of_not_gt hordinary
    have he (k : ι) : DisjointRegionCuts.ZeroCut G (U k) =
        fun x : G.CycleSpace => x ∈ G.zeroCutSpace (U k) := by
      funext x
      exact propext (G.mem_zeroCutSpace_iff (U k) x).symm
    simpa only [DisjointRegionCuts.Exceptional, he] using hcutpair
  · intro x hx i hi hcycle
    apply G.regionCycleEvent_not_forest (U i) x hcycle
    apply hx.mono
    intro e he
    by_cases hmem : e ∈ G.internalEdges (U i)
    · have hlarge := hE i hi hmem
      simpa only [restrictEdges, hmem, hlarge, ↓reduceIte] using he
    · simp [restrictEdges, hmem] at he
end Erdos1016.FiniteMultiGraph
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.FiniteMultiGraph
local instance shortRegionDecidable (p : Prop) : Decidable p := Classical.propDecidable p
structure ShortCyclicRegion (G : FiniteMultiGraph) (P : Finset G.Vertex) (D : ℕ)
    (U : Finset G.Vertex) : Prop where
  outside : U ⊆ Pᶜ
  size : U.card ≤ D
  connected : (G.toSimpleGraph.induce (↑U : Set G.Vertex)).Connected
  cyclic : ∃ z : G.internalCycleSpace U, z ≠ 0
  cut : (G.cutEdges U).card ≤ D
def shortCyclicRegions (G : FiniteMultiGraph) (P : Finset G.Vertex) (D : ℕ) :
    Finset (Finset G.Vertex) := Finset.univ.filter (G.ShortCyclicRegion P D)
theorem regionForestProbability_eq_density (G : FiniteMultiGraph) (U : Finset G.Vertex) :
    G.regionForestProbability U = Finite.density (fun x : G.CycleSpace =>
      G.IsForestWord (G.restrictEdges (G.internalEdges U) x.1)) := by
  unfold regionForestProbability Finite.density Finite.count
  have hc : (Fintype.card G.CycleSpace : ℝ) = (2 : ℝ) ^ G.cycleRank := by
    exact_mod_cast G.cycleSpace_card
  rw [hc]
  simp only [Finset.sum_boole]
theorem short_region_packing_card_lt (G : FiniteMultiGraph) (P : Finset G.Vertex)
    (D B : ℕ) (ε : ℝ) (hG : G.toSimpleGraph.Connected) (hB : 0 < B)
    (hthreshold : ((D : ℝ) + 1) * (2 : ℝ) ^ D / (2 * B) ≤ ε)
    (hforest : (1 / 2 : ℝ) + ε < G.regionForestProbability Pᶜ)
    (F : Finset (Finset G.Vertex)) (hF : F ⊆ G.shortCyclicRegions P D)
    (hdisj : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V) : F.card < B := by
  by_contra hn
  have hBF : B ≤ F.card := by omega
  have hFpos : 0 < F.card := lt_of_lt_of_le hB hBF
  have hspec (U : F) : G.ShortCyclicRegion P D U.1 := (Finset.mem_filter.mp (hF U.2)).2
  let U : F → Finset G.Vertex := Subtype.val
  have hconn : ∀ i, (G.toSimpleGraph.induce (↑(U i) : Set G.Vertex)).Connected :=
    fun i => (hspec i).connected
  have hd : Pairwise (fun i j : F => Disjoint (U i) (U j)) := by
    intro i j hij
    exact hdisj i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h))
  have hnonempty : (Finset.univ : Finset F).Nonempty := by
    obtain ⟨S, hS⟩ := Finset.card_pos.mp hFpos
    exact ⟨⟨S, hS⟩, Finset.mem_univ _⟩
  have hbound := G.smallCut_forest_bound U hG hd hconn Finset.univ hnonempty D
    (fun i _ => (hspec i).cut) (fun i _ => (hspec i).cyclic)
    (G.internalEdges Pᶜ) (by
      intro i hi e he
      have hh := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hspec i).outside hh.1, (hspec i).outside hh.2⟩)
  rw [← G.regionForestProbability_eq_density] at hbound
  simp only [Finset.card_univ, Fintype.card_coe] at hbound
  have hden : (0 : ℝ) < 2 * B := by positivity
  have hratio : ((D : ℝ) + 1) * (2 : ℝ) ^ D / (2 * F.card) ≤
      ((D : ℝ) + 1) * (2 : ℝ) ^ D / (2 * B) := by
    apply div_le_div_of_nonneg_left (by positivity) hden
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hBF) (by norm_num)
  linarith
theorem exists_short_region_packing (G : FiniteMultiGraph) (P : Finset G.Vertex)
    (D B : ℕ) (ε : ℝ) (hG : G.toSimpleGraph.Connected) (hB : 0 < B)
    (hthreshold : ((D : ℝ) + 1) * (2 : ℝ) ^ D / (2 * B) ≤ ε)
    (hforest : (1 / 2 : ℝ) + ε < G.regionForestProbability Pᶜ) :
    ∃ F : Finset (Finset G.Vertex),
      (∀ U ∈ F, G.ShortCyclicRegion P D U) ∧
      (∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V) ∧ F.card < B ∧
      (F.biUnion id).card ≤ B * D ∧ (F.biUnion id) ⊆ Pᶜ ∧
      ∀ U, G.ShortCyclicRegion P D U → ((F.biUnion id) ∩ U).Nonempty := by
  have hne : ∀ U ∈ G.shortCyclicRegions P D, (id U).Nonempty := by
    intro U hU
    have h := (Finset.mem_filter.mp hU).2
    obtain ⟨v⟩ := h.connected.nonempty
    exact ⟨v.1, v.2⟩
  obtain ⟨F, hF, hdisj, hhit⟩ := PackingCover.exists_maximal_disjoint_family
    (G.shortCyclicRegions P D) id hne
  have hspec (U) (hU : U ∈ F) : G.ShortCyclicRegion P D U :=
    (Finset.mem_filter.mp (hF hU)).2
  have hc := G.short_region_packing_card_lt P D B ε hG hB hthreshold hforest F hF hdisj
  refine ⟨F, hspec, hdisj, hc, ?_, ?_, ?_⟩
  · calc
      (F.biUnion id).card ≤ ∑ U ∈ F, U.card := Finset.card_biUnion_le
      _ ≤ ∑ _U ∈ F, D := Finset.sum_le_sum fun U hU => (hspec U hU).size
      _ = F.card * D := by simp
      _ ≤ B * D := Nat.mul_le_mul_right D hc.le
  · intro v hv
    obtain ⟨U, hU, hv⟩ := Finset.mem_biUnion.mp hv
    exact (hspec U hU).outside hv
  · intro U hU
    exact hhit U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)
end Erdos1016.FiniteMultiGraph
end
end
section
noncomputable section
namespace Erdos1016.FiniteMultiGraph
open InducedSimpleRealization
open BoundaryDecay
local instance retainedHighGirthDecidable (p : Prop) : Decidable p := Classical.propDecidable p
theorem retained_cycle_shortCyclicRegion (G : FiniteMultiGraph)
    (P S : Finset G.Vertex) (D : ℕ)
    (hloop : ∀ e ∈ G.internalEdges (P ∪ S)ᶜ, G.src e ≠ G.dst e)
    (hsimple : ∀ e ∈ G.internalEdges (P ∪ S)ᶜ, ∀ f ∈ G.internalEdges (P ∪ S)ᶜ,
      ((G.src e = G.src f ∧ G.dst e = G.dst f) ∨
        (G.src e = G.dst f ∧ G.dst e = G.src f)) → e = f)
    (hmax : ∀ v, G.degree v ≤ 3)
    (C : (graph G (P ∪ S)ᶜ hloop hsimple).CycleWord)
    (hlen : BoundaryDecay.Cycle.length C ≤ D) :
    G.ShortCyclicRegion P D (cycleRegion G (P ∪ S)ᶜ hloop hsimple C) := by
  refine ⟨?_, ?_, cycleRegion_connected G _ hloop hsimple C,
    ⟨cycleSeed G _ hloop hsimple C, cycleSeed_nonzero G _ hloop hsimple C⟩, ?_⟩
  · intro v hv
    have h := cycleRegion_subset G _ hloop hsimple C hv
    simp only [Finset.mem_compl, Finset.mem_union, not_or] at h
    exact Finset.mem_compl.mpr h.1
  · rwa [cycleRegion_card]
  · apply le_trans (G.cutEdges_card_le_of_two_regular _ _
      (cycleSeed_degree G _ hloop hsimple C) (cycleSeed G _ hloop hsimple C).2
      (fun v _ => hmax v))
    rwa [cycleRegion_card]
theorem retained_girth (G : FiniteMultiGraph)
    (P S : Finset G.Vertex) (D : ℕ)
    (hloop : ∀ e ∈ G.internalEdges (P ∪ S)ᶜ, G.src e ≠ G.dst e)
    (hsimple : ∀ e ∈ G.internalEdges (P ∪ S)ᶜ, ∀ f ∈ G.internalEdges (P ∪ S)ᶜ,
      ((G.src e = G.src f ∧ G.dst e = G.dst f) ∨
        (G.src e = G.dst f ∧ G.dst e = G.src f)) → e = f)
    (hmax : ∀ v, G.degree v ≤ 3)
    (hhit : ∀ U, G.ShortCyclicRegion P D U → (S ∩ U).Nonempty) :
    Erdos1016.Nonbacktracking.ShortWalks.GirthGreater
      (graph G (P ∪ S)ᶜ hloop hsimple).toSimpleGraph D := by
  intro u p hp
  by_contra hn
  have hlen : p.length ≤ D := by omega
  let C := Erdos1016.Nonbacktracking.cycleWordOfWalk _ p hp
  have hC : BoundaryDecay.Cycle.length C ≤ D := by
    simpa only [C, Erdos1016.Nonbacktracking.cycleWordOfWalk_length] using hlen
  obtain ⟨v, hv⟩ := hhit _ (G.retained_cycle_shortCyclicRegion P S D hloop hsimple hmax C hC)
  have h := Finset.mem_inter.mp hv
  have hr := cycleRegion_subset G _ hloop hsimple C h.2
  have hn : v ∉ P ∧ v ∉ S := by simpa only [Finset.mem_compl, Finset.mem_union, not_or] using hr
  have hs : v ∉ S := hn.2
  exact hs h.1
end Erdos1016.FiniteMultiGraph
end
end
section
noncomputable section
namespace Erdos1016
namespace PhysicalGraph
def cutEdges (G : PhysicalGraph) (U : Finset G.Vertex) : Finset G.Edge := by
  classical
  exact Finset.univ.filter fun e =>
    (G.src e ∈ U ∧ G.dst e ∉ U) ∨ (G.src e ∉ U ∧ G.dst e ∈ U)
def actualCut (G : PhysicalGraph) (U : Finset G.Vertex) : ℕ :=
  (G.cutEdges U).card
@[simp] lemma actualCut_empty (G : PhysicalGraph) : G.actualCut ∅ = 0 := by
  simp [actualCut, cutEdges]
@[simp] lemma actualCut_univ (G : PhysicalGraph) :
    G.actualCut Finset.univ = 0 := by
  simp [actualCut, cutEdges]
end PhysicalGraph
structure ActualSubgraph (H : PhysicalGraph) where
  graph : PhysicalGraph
  vertexMap : graph.Vertex ↪ H.Vertex
  edgeMap : graph.Edge ↪ H.Edge
  src_commutes : ∀ e, H.src (edgeMap e) = vertexMap (graph.src e)
  dst_commutes : ∀ e, H.dst (edgeMap e) = vertexMap (graph.dst e)
namespace ActualSubgraph
def restrict {H : PhysicalGraph} (D : ActualSubgraph H) (x : H.Word) : D.graph.Word :=
  fun e => x (D.edgeMap e)
@[simp] lemma restrict_zero {H : PhysicalGraph} (D : ActualSubgraph H) :
    D.restrict 0 = 0 := rfl
end ActualSubgraph
end Erdos1016
end
end
section
noncomputable section
namespace Erdos1016.FiniteMultiGraph.InducedSimpleRealization
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : FiniteMultiGraph) (R : Finset G.Vertex)
  (hloop : ∀ e ∈ G.internalEdges R, G.src e ≠ G.dst e)
  (hsimple : ∀ e ∈ G.internalEdges R, ∀ f ∈ G.internalEdges R,
    ((G.src e = G.src f ∧ G.dst e = G.dst f) ∨
      (G.src e = G.dst f ∧ G.dst e = G.src f)) → e = f)
def region (A : Finset G.Vertex) : Finset (graph G R hloop hsimple).Vertex :=
  Finset.univ.filter (fun v => vertex G R hloop hsimple v ∈ A)
@[simp] theorem mem_region (A : Finset G.Vertex) (v : (graph G R hloop hsimple).Vertex) :
    v ∈ region G R hloop hsimple A ↔ vertex G R hloop hsimple v ∈ A := by
  simp [region]
@[simp] theorem vertex_vertexEquiv (v : RetainedVertex G R) :
    vertex G R hloop hsimple (vertexEquiv G R v) = v.1 := by simp [vertex]
theorem mem_cut_iff (A : Finset G.Vertex) (e : (graph G R hloop hsimple).Edge) :
    e ∈ (graph G R hloop hsimple).cutEdges (region G R hloop hsimple A) ↔
      edge G R hloop hsimple e ∈ G.cutEdges A := by
  simp only [PhysicalGraph.cutEdges, FiniteMultiGraph.cutEdges, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_region, vertex_src, vertex_dst]
end Erdos1016.FiniteMultiGraph.InducedSimpleRealization
end
end
section
noncomputable section
namespace Erdos1016.FiniteMultiGraph.InducedSimpleRealization
local instance (p : Prop) : Decidable p := Classical.propDecidable p
private theorem physical_degree_eq_singleton_cut (H : PhysicalGraph) (v : H.Vertex) :
    H.degree v = (H.cutEdges {v}).card := by
  unfold PhysicalGraph.degree PhysicalGraph.selectedDegree PhysicalGraph.cutEdges
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, one_ne_zero, true_and,
    PhysicalGraph.incident, Finset.mem_singleton]
  by_cases hs : H.src e = v <;> by_cases ht : H.dst e = v <;> simp [hs, ht]
  exact (H.noLoops e (hs.trans ht.symm)).elim
variable (G : FiniteMultiGraph) (R : Finset G.Vertex)
  (hloop : ∀ e ∈ G.internalEdges R, G.src e ≠ G.dst e)
  (hsimple : ∀ e ∈ G.internalEdges R, ∀ f ∈ G.internalEdges R,
    ((G.src e = G.src f ∧ G.dst e = G.dst f) ∨
      (G.src e = G.dst f ∧ G.dst e = G.src f)) → e = f)
@[simp] theorem region_singleton (v : RetainedVertex G R) :
    region G R hloop hsimple {v.1} = {vertexEquiv G R v} := by
  ext w
  simp only [mem_region, Finset.mem_singleton]
  constructor
  · intro h
    refine Finset.mem_singleton.mpr (vertex_injective G R hloop hsimple ?_)
    simpa only [vertex_vertexEquiv] using h
  · intro h
    rw [Finset.mem_singleton.mp h]
    exact vertex_vertexEquiv G R hloop hsimple v
theorem degree_le (v : RetainedVertex G R) :
    (graph G R hloop hsimple).degree (vertexEquiv G R v) ≤ G.degree v.1 := by
  have hcut : ((graph G R hloop hsimple).cutEdges
      (region G R hloop hsimple {v.1})).card ≤ (G.cutEdges {v.1}).card := by
    let f : (graph G R hloop hsimple).cutEdges (region G R hloop hsimple {v.1}) →
        G.cutEdges {v.1} := fun e =>
      ⟨edge G R hloop hsimple e.1, (mem_cut_iff G R hloop hsimple {v.1} e.1).mp e.2⟩
    have hf : Function.Injective f := by
      intro e f' h
      have he : edge G R hloop hsimple e.1 = edge G R hloop hsimple f'.1 := congrArg (fun z : G.cutEdges {v.1} => z.1) h
      exact Subtype.ext (edge_injective G R hloop hsimple he)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  rw [region_singleton] at hcut
  have hpd := physical_degree_eq_singleton_cut (graph G R hloop hsimple) (vertexEquiv G R v)
  have hs := G.sum_region_degree {v.1}
  simp only [Finset.sum_singleton] at hs
  omega
end Erdos1016.FiniteMultiGraph.InducedSimpleRealization
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.FiniteMultiGraph
theorem componentCount_eq_one (G : FiniteMultiGraph) (hG : G.toSimpleGraph.Connected) :
    G.componentCount = 1 := by
  haveI : Nonempty G.Vertex := hG.nonempty
  haveI : Nonempty G.ConnectedComponent :=
    ⟨G.componentOf (Classical.choice hG.nonempty)⟩
  haveI : Subsingleton G.ConnectedComponent := hG.preconnected.subsingleton_connectedComponent
  letI : Unique G.ConnectedComponent :=
    ⟨⟨Classical.choice (inferInstance : Nonempty G.ConnectedComponent)⟩,
      fun _ => Subsingleton.elim _ _⟩
  exact Fintype.card_unique
theorem connected_euler (G : FiniteMultiGraph) (hG : G.toSimpleGraph.Connected) :
    G.cycleRank + G.vertexCount = G.edgeCount + 1 := by
  simpa only [G.componentCount_eq_one hG] using G.euler_formula
def cubicDeficit (G : FiniteMultiGraph) : ℕ := ∑ v, (3 - G.degree v)
theorem deficit_add_twice_edges (G : FiniteMultiGraph)
    (hdegree : ∀ v, G.degree v ≤ 3) :
    G.cubicDeficit + 2 * G.edgeCount = 3 * G.vertexCount := by
  have hsum : (∑ v, (3 - G.degree v + G.degree v)) = 3 * G.vertexCount := by
    simp only [Nat.sub_add_cancel (hdegree _)]
    simp [Nat.mul_comm]
  rw [Finset.sum_add_distrib, G.sum_degree] at hsum
  exact hsum
theorem order_add_two_eq_twice_rank_add_deficit (G : FiniteMultiGraph)
    (hG : G.toSimpleGraph.Connected) (hdegree : ∀ v, G.degree v ≤ 3) :
    G.vertexCount + 2 = 2 * G.cycleRank + G.cubicDeficit := by
  have heuler := G.connected_euler hG
  have hdegree := G.deficit_add_twice_edges hdegree
  omega
theorem cubicDeficit_eq_marked_sum (G : FiniteMultiGraph) (P : Finset G.Vertex)
    (hcubic : ∀ v, v ∉ P → G.degree v = 3) :
    G.cubicDeficit = ∑ v ∈ P, (3 - G.degree v) := by
  classical
  unfold cubicDeficit
  symm
  apply Finset.sum_subset (Finset.subset_univ P)
  intro v hv hnot
  rw [hcubic v hnot]
  simp
theorem cubicDeficit_le_three_mul_marked (G : FiniteMultiGraph)
    (P : Finset G.Vertex) (hcubic : ∀ v, v ∉ P → G.degree v = 3) :
    G.cubicDeficit ≤ 3 * P.card := by
  rw [G.cubicDeficit_eq_marked_sum P hcubic]
  calc
    _ ≤ ∑ _v ∈ P, 3 := Finset.sum_le_sum (fun v _ => Nat.sub_le _ _)
    _ = 3 * P.card := by simp [Nat.mul_comm]
theorem marked_order_bounds (G : FiniteMultiGraph) (P : Finset G.Vertex)
    (hG : G.toSimpleGraph.Connected) (hdegree : ∀ v, G.degree v ≤ 3)
    (hcubic : ∀ v, v ∉ P → G.degree v = 3) :
    2 * G.cycleRank ≤ G.vertexCount + 2 ∧
      G.vertexCount + 2 ≤ 2 * G.cycleRank + 3 * P.card := by
  have hid := G.order_add_two_eq_twice_rank_add_deficit hG hdegree
  have hbound := G.cubicDeficit_le_three_mul_marked P hcubic
  omega
end Erdos1016.FiniteMultiGraph
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
open scoped BigOperators
local instance nonrealSpectrumDecidable (p : Prop) : Decidable p := Classical.propDecidable p
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.Nonbacktracking
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
open scoped BigOperators
local instance deficitDecidable (p : Prop) : Decidable p := Classical.propDecidable p
def degreeDeficit (G : PhysicalGraph) : ℝ :=
  ∑ v, (3 - (G.degree v : ℝ))
theorem degreeDeficit_nonneg (G : PhysicalGraph)
    (hmax : ∀ v, G.degree v ≤ 3) : 0 ≤ degreeDeficit G := by
  apply Finset.sum_nonneg
  intro v _
  have h : (G.degree v : ℝ) ≤ 3 := by exact_mod_cast hmax v
  linarith
private theorem degree_square_sum (G : PhysicalGraph) (u : G.Vertex → ℝ) :
    (∑ v, (G.degree v : ℝ) * (u v) ^ 2) =
      ∑ e : G.Edge, ((u (G.src e)) ^ 2 + (u (G.dst e)) ^ 2) := by
  rw [← sum_heads G (fun v => (u v) ^ 2), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  simp [Fintype.sum_bool, head, add_comm]
theorem degreeDeficit_eq_counts (G : PhysicalGraph) :
    degreeDeficit G = 3 * (G.vertexCount : ℝ) - 2 * G.edgeCount := by
  have h := degree_square_sum G (fun _ => 1)
  simp only [one_pow, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, PhysicalGraph.Edge, Fintype.card_fin] at h
  norm_num at h
  unfold degreeDeficit
  rw [Finset.sum_sub_distrib, h]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    PhysicalGraph.Vertex, Fintype.card_fin]
  ring
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.FiniteMultiGraph
local instance deletionBoundDecidable (p : Prop) : Decidable p := Classical.propDecidable p
@[simp] theorem cutEdges_compl (G : FiniteMultiGraph) (R : Finset G.Vertex) :
    G.cutEdges Rᶜ = G.cutEdges R := by
  ext e
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_compl]
  tauto
theorem cut_card_le_three_mul_card (G : FiniteMultiGraph) (R : Finset G.Vertex)
    (hmax : ∀ v ∈ R, G.degree v ≤ 3) :
    (G.cutEdges R).card ≤ 3 * R.card := by
  have hledger := G.sum_region_degree R
  have hsum : (∑ v ∈ R, G.degree v) ≤ 3 * R.card := by
    calc
      _ ≤ ∑ _v ∈ R, 3 := Finset.sum_le_sum hmax
      _ = _ := by simp [Nat.mul_comm]
  omega
namespace InducedSimpleRealization
variable (G : FiniteMultiGraph) (R : Finset G.Vertex)
  (hloop : ∀ e ∈ G.internalEdges R, G.src e ≠ G.dst e)
  (hsimple : ∀ e ∈ G.internalEdges R, ∀ f ∈ G.internalEdges R,
    ((G.src e = G.src f ∧ G.dst e = G.dst f) ∨
      (G.src e = G.dst f ∧ G.dst e = G.src f)) → e = f)
theorem max_degree_three (hmax : ∀ v, G.degree v ≤ 3) :
    ∀ v, (graph G R hloop hsimple).degree v ≤ 3 := by
  intro v
  obtain ⟨w, rfl⟩ := (vertexEquiv G R).surjective v
  exact (degree_le G R hloop hsimple w).trans (hmax w.1)
theorem degreeDeficit_eq_cut (hcubic : ∀ v ∈ R, G.degree v = 3) :
    Nonbacktracking.degreeDeficit (graph G R hloop hsimple) =
      ((G.cutEdges R).card : ℝ) := by
  have hledger := G.sum_region_degree R
  have hsum : (∑ v ∈ R, G.degree v) = 3 * R.card := by
    rw [Finset.sum_congr rfl hcubic]
    simp [Nat.mul_comm]
  rw [hsum] at hledger
  have hreal : (3 : ℝ) * R.card =
      2 * (G.internalEdges R).card + (G.cutEdges R).card := by exact_mod_cast hledger
  rw [Nonbacktracking.degreeDeficit_eq_counts, graph_vertexCount, graph_edgeCount]
  linarith
theorem order_add_deleted :
    (graph G R hloop hsimple).vertexCount + Rᶜ.card = G.vertexCount := by
  rw [graph_vertexCount, Finset.card_add_card_compl]
  simp [FiniteMultiGraph.Vertex]
theorem marked_order_bounds (P : Finset G.Vertex)
    (hG : G.toSimpleGraph.Connected) (hmax : ∀ v, G.degree v ≤ 3)
    (hcubic : ∀ v, v ∉ P → G.degree v = 3) :
    2 * G.cycleRank ≤ (graph G R hloop hsimple).vertexCount + Rᶜ.card + 2 ∧
      (graph G R hloop hsimple).vertexCount ≤ 2 * G.cycleRank + 3 * P.card := by
  have ho := order_add_deleted G R hloop hsimple
  have hb := G.marked_order_bounds P hG hmax hcubic
  omega
end InducedSimpleRealization
end Erdos1016.FiniteMultiGraph
end
end
section
noncomputable section
namespace Erdos1016.Direct
section Valence
def valence (J : FiniteMultiGraph) (V : Finset J.Vertex) (v : J.Vertex) :=
  J.selectedDegree (fun e => if e ∈ J.internalEdges V then 1 else 0) v
end Valence
section Darts
variable (J : FiniteMultiGraph)
abbrev Dart := J.Edge × Bool
def tail (d : Dart J) := if d.2 then J.src d.1 else J.dst d.1
def headV (d : Dart J) := if d.2 then J.dst d.1 else J.src d.1
def flipD (d : Dart J) : Dart J := (d.1, !d.2)
def Route (L : ℕ) (p : ℕ → Dart J) : Prop :=
  ∀ t, t < L → headV J (p t) = tail J (p (t+1)) ∧ p (t+1) ≠ flipD J (p t)
def changeBit (U : Submodule F₂ J.EdgeWord) (d e : Dart J) : ℕ :=
  if decide (d.1 ∈ active J U) = decide (e.1 ∈ active J U) then 0 else 1
variable (V : Finset J.Vertex)
abbrev CoreDart := {d : Dart J // d.1 ∈ J.internalEdges V}
abbrev Leaving (v : J.Vertex) := {d : CoreDart J V // tail J d.val = v}
def flipCore : Equiv.Perm (CoreDart J V) where
  toFun d := ⟨flipD J d.val, d.property⟩
  invFun d := ⟨flipD J d.val, d.property⟩
  left_inv d := by simp [flipD]
  right_inv d := by simp [flipD]
def forced (f : Bool → Equiv.Perm (CoreDart J V)) (d : CoreDart J V) : ℕ :=
  if f true d = f false d then 1 else 0
def Turns (U : Submodule F₂ J.EdgeWord) (f : Bool → Equiv.Perm (CoreDart J V)) : Prop :=
  (∀ d b, headV J d.val = tail J (f b d).val ∧ (f b d).val ≠ flipD J d.val) ∧
  1000 * (∑ d, forced J V f d) ≤ 22 * Fintype.card (CoreDart J V) ∧
  1000 * (∑ d, ∑ b : Bool, changeBit J U d.val (f b d).val) ≤
    1350 * Fintype.card (CoreDart J V)
theorem leaving_card (v : J.Vertex) :
    Fintype.card (Leaving J V v) = valence J V v := by
  let A := (J.internalEdges V).filter fun e => J.src e = v
  let B := (J.internalEdges V).filter fun e => J.dst e = v
  let g : ↥A ⊕ ↥B → Leaving J V v :=
    Sum.elim (fun e => ⟨⟨(e.val, true), (Finset.mem_filter.mp e.property).1⟩,
      (Finset.mem_filter.mp e.property).2⟩)
      (fun e => ⟨⟨(e.val, false), (Finset.mem_filter.mp e.property).1⟩,
        (Finset.mem_filter.mp e.property).2⟩)
  have h : Function.Bijective g := by
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (Subtype.ext (by simpa [g] using congrArg (fun z => z.1.1.1) h))
      · cases congrArg (fun z => z.1.1.2) h
      · cases congrArg (fun z => z.1.1.2) h
      · exact congrArg Sum.inr (Subtype.ext (by simpa [g] using congrArg (fun z => z.1.1.1) h))
    · rintro ⟨⟨⟨e, _ | _⟩, he⟩, h⟩
      · exact ⟨.inr ⟨e, Finset.mem_filter.mpr ⟨he,h⟩⟩, rfl⟩
      · exact ⟨.inl ⟨e, Finset.mem_filter.mpr ⟨he,h⟩⟩, rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective g h), Fintype.card_sum,
    Fintype.card_coe, Fintype.card_coe]
  simp [valence, FiniteMultiGraph.selectedDegree, A, B]
end Darts
section WalkCore
open Finset
theorem valence_count (J : FiniteMultiGraph) (V : Finset J.Vertex) (v : J.Vertex) :
    valence J V v = ((J.internalEdges V).filter fun e => J.src e = v).card +
                    ((J.internalEdges V).filter fun e => J.dst e = v).card := by
  have h : (univ.filter fun e : J.Edge => (if e ∈ J.internalEdges V then (1 : F₂) else 0) ≠ 0)
      = J.internalEdges V := by ext e; simp
  unfold valence FiniteMultiGraph.selectedDegree
  rw [h]
theorem pruneSurplus (J : FiniteMultiGraph) (W : Finset J.Vertex) :
    ∃ V ⊆ W, (∀ v ∈ V, 2 ≤ valence J V v) ∧
      (J.internalEdges W).card + V.card ≤ (J.internalEdges V).card + W.card := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases good : ∀ v ∈ W, 2 ≤ valence J W v
    · exact ⟨W, Subset.rfl, good, le_rfl⟩
    push_neg at good
    obtain ⟨v,hv,hl⟩ := good
    have loss : (J.internalEdges W \ J.internalEdges (W.erase v)).card ≤ valence J W v := by
      rw [valence_count]
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro e he
      rcases mem_sdiff.mp he with ⟨h,h'⟩
      have hh := (mem_filter.mp h).2
      simp only [mem_union, mem_filter, h, true_and]
      by_contra! hn
      exact h' (mem_filter.mpr ⟨mem_univ _, mem_erase.mpr ⟨hn.1,hh.1⟩,
        mem_erase.mpr ⟨hn.2,hh.2⟩⟩)
    obtain ⟨V,hV,hmin,hcard⟩ := ih _ (erase_ssubset hv)
    refine ⟨V,hV.trans (erase_subset _ _),hmin,?_⟩
    rw [card_erase_of_mem hv] at hcard
    have hpos := card_pos.mpr (show W.Nonempty from ⟨v,hv⟩)
    have := card_le_card_sdiff_add_card (s := J.internalEdges W)
      (t := J.internalEdges (W.erase v))
    omega
theorem valence_ledger (J : FiniteMultiGraph) (V : Finset J.Vertex)
    (hc : ∀ v, J.degree v ≤ 3) (hmin : ∀ v ∈ V, 2 ≤ valence J V v) :
    (∀ v, valence J V v ≤ 3) ∧
    (∑ v ∈ V, valence J V v) = 2 * (J.internalEdges V).card ∧
    (∑ v ∈ V, valence J V v) + (V.filter fun v => valence J V v = 2).card =
      V.card * 3 := by
  have high (v : J.Vertex) : valence J V v ≤ 3 := by
    apply le_trans _ (hc v)
    rw [valence_count]
    have h : J.internalEdges V ⊆ univ.filter (fun _ => (1 : F₂) ≠ 0) :=
      fun e _ => mem_filter.mpr ⟨mem_univ e, one_ne_zero⟩
    exact Nat.add_le_add (card_le_card (filter_subset_filter _ h))
      (card_le_card (filter_subset_filter _ h))
  have hsum : (∑ v ∈ V, valence J V v) = 2 * (J.internalEdges V).card := by
    simp_rw [valence_count]
    rw [sum_add_distrib]
    have count (f : J.Edge → J.Vertex) (h : ∀ e ∈ J.internalEdges V, f e ∈ V) :
        (∑ v ∈ V, ((J.internalEdges V).filter fun e => f e = v).card) =
          (J.internalEdges V).card := by
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      exact sum_congr rfl (fun e he => by simp [h e he])
    rw [count J.src (fun e he => (mem_filter.mp he).2.1),
      count J.dst (fun e he => (mem_filter.mp he).2.2), two_mul]
  have ledger : (∑ v ∈ V, valence J V v) + (V.filter fun v => valence J V v = 2).card =
      V.card * 3 := by
    rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    have pt (v : J.Vertex) (hv : v ∈ V) :
        valence J V v + (if valence J V v = 2 then 1 else 0) = 3 := by
      have hlo := hmin v hv
      have hhi := high v
      split <;> omega
    rw [sum_congr rfl pt, sum_const, smul_eq_mul]
  exact ⟨high, hsum, ledger⟩
end WalkCore
section Turns
open Finset
private def rot (n : ℕ) [NeZero n] (b : Bool) : Equiv.Perm (Fin n) :=
  Equiv.addRight (if b then 1 else -1)
private def flips {A : Type} (c : A → Bool) (x y : A) : ℕ :=
  if c x = c y then 0 else 1
private lemma local_turns {A : Type} [Fintype A] (c : A → Bool)
    (h : Fintype.card A = 2 ∨ Fintype.card A = 3) :
    ∃ r : Bool → Equiv.Perm A, (∀ b x, r b x ≠ x) ∧
      (∀ x, r true x = r false x → Fintype.card A = 2) ∧
      ∀ b, ∑ x, flips c x (r b x) ≤ 2 := by
  have aux (n : ℕ) [NeZero n] (hn : Fintype.card A = n)
      (h1 : ∀ b x, rot n b x ≠ x)
      (h2 : ∀ x, rot n true x = rot n false x → n = 2)
      (h3 : ∀ (b : Bool) (d : Fin n → Bool), ∑ x, flips d x (rot n b x) ≤ 2) :
      ∃ r : Bool → Equiv.Perm A, (∀ b x, r b x ≠ x) ∧
        (∀ x, r true x = r false x → Fintype.card A = 2) ∧
        ∀ b, ∑ x, flips c x (r b x) ≤ 2 := by
    let e := Fintype.equivFinOfCardEq hn
    refine ⟨fun b => e.trans ((rot n b).trans e.symm), ?_, ?_, ?_⟩
    · intro b x he
      apply h1 b (e x)
      simpa using congrArg e he
    · intro x he
      apply hn.trans
      apply h2 (e x)
      simpa using congrArg e he
    · intro b
      rw [← Equiv.sum_comp e.symm]
      simpa only [Equiv.trans_apply, Equiv.apply_symm_apply, flips, Function.comp_apply] using h3 b (c ∘ e.symm)
  rcases h with h | h
  · exact aux 2 h (by decide) (by decide) (by decide)
  · exact aux 3 h (by decide) (by decide) (by decide)
variable (J : FiniteMultiGraph) (V : Finset J.Vertex)
private lemma departure (d : CoreDart J V) : tail J d.val ∈ V := by
  have h := (Finset.mem_filter.mp d.property).2
  unfold tail
  split
  · exact h.1
  · exact h.2
private lemma sum_departures (g : CoreDart J V → ℕ) :
    ∑ d, g d = ∑ v ∈ V, ∑ d : Leaving J V v, g d.val := by
  rw [← Fintype.sum_fiberwise (fun d : CoreDart J V => tail J d.val) g]
  refine (sum_subset (subset_univ V) ?_).symm
  intro v _ hv
  exact sum_eq_zero fun d _ => (hv (d.property ▸ departure J V d.val)).elim
theorem dart_count : Fintype.card (CoreDart J V) = ∑ v ∈ V, valence J V v := by
  simpa [leaving_card] using sum_departures J V (fun _ => 1)
theorem rawTurns (U : Submodule F₂ J.EdgeWord)
    (hd : ∀ v ∈ V, 2 ≤ valence J V v ∧ valence J V v ≤ 3) :
    ∃ f : Bool → Equiv.Perm (CoreDart J V),
      (∀ d b, headV J d.val = tail J (f b d).val ∧ (f b d).val ≠ flipD J d.val) ∧
      (∑ d, forced J V f d) ≤ 2 * (V.filter fun v => valence J V v = 2).card ∧
      (∑ d, ∑ b : Bool, changeBit J U d.val (f b d).val) ≤ V.card * 4 := by
  let c (d : CoreDart J V) := decide (d.val.1 ∈ active J U)
  have hr (v : J.Vertex) : ∃ r : Bool → Equiv.Perm (Leaving J V v),
      (∀ b x, r b x ≠ x) ∧
      (∀ x, r true x = r false x → valence J V v = 2) ∧
      ∀ b, ∑ x, flips (fun d : Leaving J V v => c d.val) x (r b x) ≤ 2 := by
    by_cases h : v ∈ V
    · rw [← leaving_card J V v]
      apply local_turns
      rw [leaving_card]
      have := hd v h
      omega
    · haveI : IsEmpty (Leaving J V v) :=
        ⟨fun d => h (d.property ▸ departure J V d.val)⟩
      exact ⟨fun _ => Equiv.refl _, fun _ x => isEmptyElim x,
        fun x => isEmptyElim x, fun _ => by simp⟩
  choose r hr1 hr2 hr3 using hr
  let rotD (b : Bool) : Equiv.Perm (CoreDart J V) :=
    Equiv.ofFiberEquiv (f := fun d : CoreDart J V => tail J d.val)
      (g := fun d : CoreDart J V => tail J d.val)
      (fun v => r v b)
  let f (b : Bool) := (flipCore J V).trans (rotD b)
  have inv (d : CoreDart J V) : flipCore J V (flipCore J V d) = d :=
    (flipCore J V).symm_apply_apply d
  have apply_rot (b : Bool) (v : J.Vertex) (d : Leaving J V v) :
      f b (flipCore J V d.val) = (r v b d).val := by
    change rotD b (flipCore J V (flipCore J V d.val)) = _
    rw [inv]
    rcases d with ⟨d, rfl⟩
    rfl
  refine ⟨f, ?_, ?_, ?_⟩
  · intro d b
    let x : Leaving J V (tail J (flipD J d.val)) := ⟨flipCore J V d, rfl⟩
    have hx : f b d = (r _ b x).val := by
      simpa only [x, inv] using apply_rot b _ x
    rw [hx]
    constructor
    · rw [(r _ b x).property]
      cases he : d.val.2 <;> simp [tail, headV, flipD, he]
    · exact fun he => hr1 _ b x (Subtype.ext (Subtype.ext he))
  · rw [← Equiv.sum_comp (flipCore J V), sum_departures J V, card_filter, mul_sum]
    apply sum_le_sum
    intro v _
    by_cases h : valence J V v = 2
    · calc
        _ ≤ ∑ _ : Leaving J V v, (1 : ℕ) := by
          apply sum_le_sum
          intro d _
          unfold forced
          split <;> decide
        _ = _ := by simp [leaving_card, h]
    · rw [if_neg h, mul_zero]
      refine le_of_eq (sum_eq_zero ?_)
      intro d _
      unfold forced
      rw [apply_rot, apply_rot, if_neg]
      exact fun he => h (hr2 v d (Subtype.ext he))
  · rw [← Equiv.sum_comp (flipCore J V), sum_departures J V]
    calc
      _ ≤ ∑ _v ∈ V, (4 : ℕ) := by
        apply sum_le_sum
        intro v _
        rw [sum_comm]
        calc
          _ ≤ ∑ _ : Bool, (2 : ℕ) := by
            apply sum_le_sum
            intro b _
            simp_rw [apply_rot]
            exact hr3 v b
          _ = 4 := by simp
      _ = _ := by simp
end Turns
open Finset
namespace Trials
variable {D : Type} [Fintype D] [DecidableEq D] (f : Bool → Equiv.Perm D) {L : ℕ}
abbrev Sample (D : Type) (L : ℕ) := (Fin L → Bool) × D
def bit (w : Fin L → Bool) (i : ℕ) := if h : i < L then w ⟨i,h⟩ else false
def steps (w : Fin L → Bool) : ℕ → Equiv.Perm D
  | 0 => Equiv.refl D
  | t+1 => (steps w t).trans (f (bit w t))
def atStep (s : Sample D L) (t : ℕ) := steps f s.1 t s.2
omit [Fintype D] [DecidableEq D] in
theorem next (s : Sample D L) (t : ℕ) :
    atStep f s (t+1) = f (bit s.1 t) (atStep f s t) := rfl
def fixed (d : D) := if f true d = f false d then 1 else 0
variable (c : D → D → ℕ)
theorem preimages {u : ℕ} (S : Finset (Sample D L))
    (h : ∀ s ∈ S, (∑ t ∈ range L, fixed f (atStep f s t)) ≤ u)
    (heq : ∀ s ∈ S, ∀ r ∈ S, ∀ t ≤ L, atStep f s t = atStep f r t) :
    S.card ≤ 2 ^ u := by
  by_cases hS : S.Nonempty
  · obtain ⟨r, hr⟩ := hS
    let T := univ.filter fun i : Fin L =>
      f true (atStep f r i.val) = f false (atStep f r i.val)
    have ht : T.card ≤ u := by
      have hfix := h r hr
      rw [← Fin.sum_univ_eq_sum_range] at hfix
      simpa [T, fixed, Finset.sum_boole] using hfix
    let key (s : ↥S) (i : ↥T) := s.val.1 i.val
    have hi : Function.Injective key := by
      intro x y hxy
      apply Subtype.ext
      apply Prod.ext
      · funext i
        by_cases hit : i ∈ T
        · exact congrFun hxy ⟨i,hit⟩
        have hne : f true (atStep f r i.val) ≠ f false (atStep f r i.val) :=
          fun h' => hit (mem_filter.mpr ⟨mem_univ _,h'⟩)
        have hx := heq _ x.property r hr i.val i.isLt.le
        have hy := heq _ y.property r hr i.val i.isLt.le
        have hu := heq _ x.property _ y.property (i.val+1) i.isLt
        rw [next, next, hx, hy] at hu
        simp only [bit, dif_pos i.isLt, Fin.eta] at hu
        cases h1 : x.val.1 i <;> cases h2 : y.val.1 i <;> simp [h1, h2, hne, Ne.symm hne] at hu ⊢
      · exact heq _ x.property _ y.property 0 (Nat.zero_le _)
    have hp := Fintype.card_le_of_injective key hi
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hp
    exact hp.trans (Nat.pow_le_pow_right (by decide) ht)
  · simp [not_nonempty_iff_eq_empty.mp hS]
private theorem large {k m n : ℕ} (hm : 10000 ≤ m) (hk : 1 ≤ k)
    (hhi : k < 2 ^ (100*(m+1))) (hn : n ≤ 2*k+2) :
    100 * (2 ^ (15*m) * (n * n)) < 2 ^ (116*m) * k := by
  have hn' : n ≤ 4*k := by omega
  have hn2 : n*n ≤ (4*k)*(4*k) := Nat.mul_le_mul hn' hn'
  have hh : 1600*k < 2 ^ (101*m) := calc
    1600*k < 2 ^ 11 * 2 ^ (100*(m+1)) := Nat.mul_lt_mul_of_lt_of_lt (by norm_num) hhi
    _ = 2 ^ (11 + 100*(m+1)) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 100 * (2 ^ (15*m) * ((4*k)*(4*k))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn2)
    _ = 2 ^ (15*m) * (1600*k) * k := by ring
    _ < 2 ^ (15*m) * 2 ^ (101*m) * k :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hh (by positivity)) hk
    _ = _ := by rw [← pow_add, show 15*m + 101*m = 116*m by omega]
end Trials
end Erdos1016.Direct
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.FiniteMultiGraph
open BoundaryTrace BoundaryDecay
local instance forestCriterionDecidable (p : Prop) : Decidable p := Classical.propDecidable p
theorem exists_even_support_of_not_forest (G : FiniteMultiGraph) (x : G.EdgeWord)
    (hf : ¬ G.IsForestWord x) :
    ∃ seed : G.CycleSpace, seed.1 ≠ 0 ∧ ∀ e, seed.1 e ≠ 0 → x e ≠ 0 := by
  classical
  by_cases hl : ∀ e, x e ≠ 0 → G.src e ≠ G.dst e
  · by_cases hp : ∀ e f, x e ≠ 0 → x f ≠ 0 →
        ((G.src e = G.src f ∧ G.dst e = G.dst f) ∨
          (G.src e = G.dst f ∧ G.dst e = G.src f)) → e = f
    · let E := {e : G.Edge // x e ≠ 0}
      let N : Network G.Vertex E := {
        src := fun e => G.src e.1
        dst := fun e => G.dst e.1
        noLoops := fun e => hl e.1 e.2 }
      have hs : SimpleNetwork N := by
        intro e f h
        exact Subtype.ext (hp e.1 f.1 e.2 f.2 h)
      have hg : N.graph = G.selectedGraph x := by
        ext u v
        constructor
        · rintro ⟨e, h | h⟩
          · exact ⟨by intro huv; exact N.noLoops e (h.1.trans (huv.trans h.2.symm)),
              e.1, e.2, Or.inl h⟩
          · exact ⟨by intro huv; exact N.noLoops e (h.1.trans (huv.symm.trans h.2.symm)),
              e.1, e.2, Or.inr h⟩
        · rintro ⟨_, e, he, h⟩
          exact ⟨⟨e, he⟩, h⟩
      let H := physicalize N hs
      let iso : N.graph ≃g H.toSimpleGraph := {
        toEquiv := (physicalReindex N hs).vertices
        map_rel_iff' := by
          intro u v
          simpa only [PhysicalGraph.traceNetwork_graph] using
            (physicalReindex N hs).graph_adj_iff u v }
      have hH : ¬ H.toSimpleGraph.IsAcyclic := by
        intro h
        apply hf
        refine ⟨hl, hp, ?_⟩
        rw [← hg]
        exact (acyclic_iff_of_iso iso).mpr h
      obtain ⟨v, p, hpc⟩ : ∃ v, ∃ p : H.toSimpleGraph.Walk v v, p.IsCycle := by
        by_contra h
        push_neg at h
        exact hH h
      let z := Nonbacktracking.walkWord H p
      have hz := Nonbacktracking.walkWord_isCycleWord H p hpc
      let y : N.CycleSpace := (physicalCycleEquiv N hs).symm ⟨z, hz.2.1⟩
      have hy : y.1 ≠ 0 := by
        intro hzero
        apply hz.1
        funext e
        have he := congrFun hzero ((physicalReindex N hs).edges.symm e)
        simpa [y, physicalCycleEquiv, PhysicalGraph.traceCycleEquiv,
          Network.Reindex.cycleEquiv, Network.Reindex.wordEquiv] using he
      let w : G.EdgeWord := fun e => if he : x e ≠ 0 then y.1 ⟨e, he⟩ else 0
      have hb : G.boundary w = 0 := by
        funext u
        let f : G.Edge → F₂ := fun e =>
          (if G.src e = u then w e else 0) + (if G.dst e = u then w e else 0)
        have hzero : (∑ e : {e : G.Edge // ¬ x e ≠ 0}, f e.1) = 0 := by
          apply Finset.sum_eq_zero
          intro e he
          have hxzero : x e.1 = 0 := not_ne_iff.mp e.2
          simp [f, w, hxzero]
        have hsum := Fintype.sum_subtype_add_sum_subtype (fun e : G.Edge => x e ≠ 0) f
        rw [hzero, add_zero] at hsum
        calc
          _ = ∑ e : E, f e.1 := hsum.symm
          _ = N.boundary y.1 u := by
            rw [Network.boundary_apply, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro e he
            by_cases hsrc : G.src e.1 = u <;> by_cases hdst : G.dst e.1 = u <;>
              simp [N, f, w, e.2, hsrc, hdst]
          _ = 0 := congrFun y.2 u
      refine ⟨⟨w, hb⟩, ?_, ?_⟩
      · intro hw
        apply hy
        funext e
        have he := congrFun hw e.1
        simpa [w, e.2] using he
      · intro e he
        by_contra hxe
        simpa [w, hxe] using he
    · push_neg at hp
      obtain ⟨e, f, he, hf', hends, hne⟩ := hp
      let w : G.EdgeWord := Pi.single e 1 + Pi.single f 1
      have hb : G.boundary w = 0 := by
        rw [map_add, G.boundary_singleEdge, G.boundary_singleEdge]
        rcases hends with h | h
        · rw [h.1, h.2]
          exact word_add_self _
        · rw [h.1, h.2]
          rw [add_comm (G.vertexUnit (G.dst f)) (G.vertexUnit (G.src f))]
          exact word_add_self _
      refine ⟨⟨w, hb⟩, ?_, ?_⟩
      · intro hw
        have hh := congrFun hw e
        simpa [w, Pi.single_apply, hne] using hh
      · intro q hq
        by_cases hqe : q = e
        · simpa [hqe] using he
        · by_cases hqf : q = f
          · simpa [hqf] using hf'
          · simp [w, Pi.single_apply, hqe, hqf] at hq
  · push_neg at hl
    obtain ⟨e, he, hloop⟩ := hl
    have hb : G.boundary (Pi.single e 1) = 0 := by
      rw [G.boundary_singleEdge, hloop, G.vertexUnit_add_self]
    refine ⟨⟨Pi.single e 1, hb⟩, ?_, ?_⟩
    · intro hw
      have hh := congrFun hw e
      simpa using hh
    · intro q hq
      by_cases hqe : q = e
      · simpa [hqe] using he
      · simp [Pi.single_apply, hqe] at hq
theorem isForestWord_iff_no_even_support (G : FiniteMultiGraph) (x : G.EdgeWord) :
    G.IsForestWord x ↔ ∀ seed : G.CycleSpace,
      (∀ e, seed.1 e ≠ 0 → x e ≠ 0) → seed.1 = 0 := by
  constructor
  · intro hf seed hsub
    exact G.word_eq_zero_of_boundary_zero_of_forest _ seed.2 (hf.mono hsub)
  · intro h
    by_contra hf
    obtain ⟨seed, hn, hs⟩ := G.exists_even_support_of_not_forest x hf
    exact hn (h seed hs)
end Erdos1016.FiniteMultiGraph
end
end
section
noncomputable section
namespace Erdos1016.Direct
section WalkExtract
open Nonbacktracking.ShortWalks
variable {J : FiniteMultiGraph} {x : J.EdgeWord}
private theorem dart_unique (hf : J.IsForestWord x) {d e : Dart J}
    (hd : x d.1 ≠ 0) (he : x e.1 ≠ 0)
    (ht : tail J d = tail J e) (hh : headV J d = headV J e) : d = e := by
  rcases d with ⟨a, u⟩
  rcases e with ⟨b, v⟩
  have hab : a = b := by
    apply hf.2.1 _ _ hd he
    cases u <;> cases v <;> simp [tail, headV] at ht hh <;> tauto
  subst b
  have hne := hf.1 a hd
  cases u <;> cases v <;> simp [tail, hne, Ne.symm hne] at ht ⊢
private theorem dart_walk (hf : J.IsForestWord x) (L : ℕ) (p : ℕ → Dart J)
    (hp : Route J L p) (hx : ∀ t ≤ L, x (p t).1 ≠ 0) :
    ∃ a : (J.selectedGraph x).Walk (tail J (p 0)) (headV J (p L)),
      Reduced a ∧ ∀ t ≤ L, a.getVert t = tail J (p t) ∧ a.getVert (t+1) = headV J (p t) := by
  have adj (d : Dart J) (h : x d.1 ≠ 0) :
      (J.selectedGraph x).Adj (tail J d) (headV J d) := by
    have hne := hf.1 _ h
    refine ⟨?_, _, h, ?_⟩ <;> cases h0 : d.2 <;> simp [tail, headV, h0, hne, Ne.symm hne]
  induction L generalizing p with
  | zero =>
      have ha := adj (p 0) (hx 0 le_rfl)
      exact ⟨.cons ha .nil, ⟨trivial, by simp⟩, fun t ht => by
        have : t = 0 := by omega
        subst t
        exact ⟨rfl, rfl⟩⟩
  | succ L ih =>
      have ha := adj (p 0) (hx 0 (Nat.zero_le _))
      obtain ⟨a, hr, ht⟩ := ih (fun i => p (i+1)) (fun t h => hp (t+1) (by omega))
        (fun t h => hx (t+1) (by omega))
      have h0 := hp 0 (by omega)
      let b := a.copy h0.1.symm rfl
      have hb (n) : b.getVert n = a.getVert n := by simp [b]
      refine ⟨.cons ha b, ⟨by simpa [b] using hr, ?_⟩, ?_⟩
      · intro _ h
        apply h0.2
        rw [hb, (ht 0 (Nat.zero_le _)).2] at h
        have ht' : tail J (flipD J (p 0)) = headV J (p 0) := by
          cases h' : (p 0).2 <;> simp [flipD, tail, headV, h']
        have hh' : headV J (flipD J (p 0)) = tail J (p 0) := by
          cases h' : (p 0).2 <;> simp [flipD, tail, headV, h']
        exact dart_unique hf (d := p 1) (e := flipD J (p 0))
          (hx 1 (by omega)) (hx 0 (by omega))
          (h0.1.symm.trans ht'.symm) (h.trans hh'.symm)
      · rintro (_ | t) h
        · exact ⟨rfl, b.getVert_zero⟩
        change b.getVert t = _ ∧ b.getVert (t + 1) = _
        rw [hb, hb]
        exact ht t (by omega)
theorem walkExtract (J : FiniteMultiGraph) (L : ℕ) (p q : ℕ → Dart J)
    (hp : Route J L p) (hq : Route J L q) (hs : tail J (p 0) = tail J (q 0))
    (he : headV J (p L) = headV J (q L)) (hneq : ∃ t ≤ L, p t ≠ q t) :
    ∃ C, circuit J C ∧ C ⊆ (Finset.range (L+1)).image (fun t => (p t).1) ∪
        (Finset.range (L+1)).image (fun t => (q t).1) := by
  let E := (Finset.range (L+1)).image (fun t => (p t).1) ∪
           (Finset.range (L+1)).image (fun t => (q t).1)
  let y : J.EdgeWord := fun e => if e ∈ E then 1 else 0
  by_cases hf : J.IsForestWord y
  · have hxp (t) (ht : t ≤ L) : y (p t).1 ≠ 0 := by
      have h : (p t).1 ∈ E := Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun i => (p i).1) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)))
      simp [y,h]
    have hxq (t) (ht : t ≤ L) : y (q t).1 ≠ 0 := by
      have h : (q t).1 ∈ E := Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun i => (q i).1) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)))
      simp [y,h]
    obtain ⟨a, ha, hta⟩ := dart_walk hf L p hp hxp
    obtain ⟨b, hb, htb⟩ := dart_walk hf L q hq hxq
    have h : a.copy hs he = b := congrArg Subtype.val (hf.2.2.path_unique
      ⟨a.copy hs he, reduced_isPath_of_acyclic hf.2.2 _ ((reduced_copy a hs he).mpr ha)⟩
      ⟨_, reduced_isPath_of_acyclic hf.2.2 b hb⟩)
    have eq (n) : a.getVert n = b.getVert n := by rw [← h]; simp
    obtain ⟨t, ht, hn⟩ := hneq
    exact (hn (dart_unique hf (hxp t ht) (hxq t ht)
      (((hta t ht).1.symm.trans (eq t)).trans (htb t ht).1)
      (((hta t ht).2.symm.trans (eq _)).trans (htb t ht).2))).elim
  obtain ⟨z, hn, hz⟩ := J.exists_even_support_of_not_forest y hf
  obtain ⟨C, hC, hsub⟩ := shortCircuit J z.val z.property hn
  refine ⟨C, hC, fun e h => ?_⟩
  change e ∈ E
  by_contra hne
  exact hz e (Finset.mem_filter.mp (hsub h)).2 (if_neg hne)
end WalkExtract
section WalkLabels
open Finset
variable (J : FiniteMultiGraph) (U : Submodule F₂ J.EdgeWord)
private def bit (e : J.Edge) : U → F₂ := fun z => z.val e
end WalkLabels
section Walk
open Finset Trials
end Walk
end Erdos1016.Direct
end
end
section
noncomputable section
namespace Erdos1016.Strong
section Basic
open Direct FiniteMultiGraph
variable (G : FiniteMultiGraph)
def Long (J : Finset G.Vertex) (s : ℕ) : Prop :=
  ∀ C ⊆ G.internalEdges J, circuit G C → 2 * s < C.card
def Branch (J : Finset G.Vertex) (s : ℕ) : Prop :=
  ∀ W ⊆ J, (s-1) * (2 * (G.internalEdges W).card - 2 * W.card) ≤ W.card * Nat.log 2 W.card
def NoSplit (H : Finset G.Vertex) (s : ℕ) : Prop :=
  ∀ B ⊆ H, (G.cutEdges B ∩ G.internalEdges H).card ≤ 2 * (384*s) →
    B.card < 16 * (384*s) ∨ (H \ B).card < 16 * (384*s)
def Deep (H K : Finset G.Vertex) (s : ℕ) : Prop :=
  ∀ x ∈ K, cloud G ∅ (2*(s/32)) x ⊆ H
def LocalLinks (K : Finset G.Vertex) (s : ℕ) : Prop :=
  ∀ C D : Finset G.Vertex, C ⊆ K → D ⊆ K → Disjoint C D →
    C.card ≤ 384*s → D.card ≤ 384*s →
    (G.cutEdges C).card ≤ C.card → (G.cutEdges D).card ≤ D.card →
    2 ≤ Nat.card (SeedPairCorrelation.Links G C D) →
    Nat.card (SeedPairCorrelation.Links G C D) ≤ s/2 + 1 ∧
    ∃ x ∈ C, ∃ y ∈ D, Near G ∅ (2*(s/32)) x y
def BallUpper (s : ℕ) : Prop :=
  ∀ x, (cloud G ∅ (2*(s/32)) x).card ≤ 3 * 2 ^ (2*(s/32))
def BallLower (H : Finset G.Vertex) (s : ℕ) : Prop :=
  ∀ x, cloud G ∅ (s/32-1) x ⊆ H →
    16 * (384*s) ≤ (cloud G ∅ (s/32-1) x).card
end Basic
section Packing
theorem packing (G : FiniteMultiGraph) (P : Finset G.Vertex) (s : ℕ)
    (hG : G.toSimpleGraph.Connected) (hc : ∀ v, G.degree v = 3)
    (hs : 26000 ≤ s) (hb : 7000*s ≤ 2^((s-1)/800))
    (hlo : 2^(5*(s/2)) ≤ G.cycleRank) (hp : P.card ≤ 2^(s/8 + 1))
    (hq : 1/2 + 1/(2:ℝ)^(s/8 + 1) < G.regionForestProbability Pᶜ) :
    ∃ S : Finset G.Vertex, (∀ U, G.ShortCyclicRegion P (2*s) U → (S ∩ U).Nonempty) ∧
      16*(384*s) ≤ ((P ∪ S)ᶜ).card ∧
      (G.cutEdges ((P ∪ S)ᶜ)).card * (2:ℝ)^(s/5) ≤ ((P ∪ S)ᶜ).card := by
  let B : ℕ := 2^(9*s/4)
  have hB : 0 < B := by unfold B; positivity
  have hth : (((2*s : ℕ) : ℝ) + 1) * (2:ℝ)^(2*s) / (2*B) ≤ 1/(2:ℝ)^(s/8 + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h : (2*s+1) * 2^(2*s) * 2^(s/8 + 1) ≤ B := by
      apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (show 2*s+1 ≤ 2^((s-1)/800) by omega)))
      unfold B
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast (show (2*s+1) * 2^(2*s) * 2^(s/8 + 1) ≤ 2*B by omega)
  obtain ⟨F, _, _, _, hS, _, hhit⟩ :=
    G.exists_short_region_packing P (2*s) B _ hG hB hth hq
  let A := P ∪ F.biUnion id
  have hA : A.card ≤ B * (2*s+1) := by
    apply (Finset.card_union_le _ _).trans
    have hpB : P.card ≤ B := hp.trans (Nat.pow_le_pow_right (by decide)
      (show s/8 + 1 ≤ 9*s/4 by omega))
    rw [mul_add, mul_one]
    omega
  have hcut : 3*A.card * 2^(s/5) ≤ G.cycleRank := by
    apply le_trans _ hlo
    have hD : 3*A.card ≤ B * 2^((s-1)/800) := calc
      _ ≤ 3 * (B * (2*s+1)) := Nat.mul_le_mul_left _ hA
      _ = B * (3*(2*s+1)) := mul_left_comm _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    apply le_trans (Nat.mul_le_mul_right _ hD)
    unfold B
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hr : 7000*s ≤ G.cycleRank :=
    hb.trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (s-1)/800 ≤ 5*(s/2) by omega)).trans hlo)
  have hlarge : G.cycleRank ≤ Aᶜ.card := by
    have ho := (G.marked_order_bounds P hG (fun v => (hc v).le) (fun v _ => hc v)).1
    have hv : A.card + Aᶜ.card = G.vertexCount := by
      rw [Finset.card_add_card_compl]; simp [FiniteMultiGraph.Vertex]
    have := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^(s/5))).trans hcut
    omega
  refine ⟨F.biUnion id, hhit, le_trans (by omega) hlarge, ?_⟩
  have hcA := G.cut_card_le_three_mul_card A (fun v _ => (hc v).le)
  rw [G.cutEdges_compl]
  exact_mod_cast (Nat.mul_le_mul_right _ hcA).trans (hcut.trans hlarge)
end Packing
section Long
open Direct Finset
theorem circuit_card_le (G : FiniteMultiGraph) {C : Finset G.Edge}
    (hC : circuit G C) : (verts G C).card ≤ C.card := by
  let x : G.EdgeWord := fun e => if e ∈ C then 1 else 0
  have hd (v) (hv : v ∈ verts G C) : 2 ≤ G.selectedDegree x v := by
    have hp : 0 < G.selectedDegree x v := by
      rcases mem_union.mp hv with h | h <;> obtain ⟨e, he, rfl⟩ := mem_image.mp h
      · exact G.selectedDegree_src_pos (by simp [x, he])
      · exact G.selectedDegree_dst_pos (by simp [x, he])
    have heven : 2 ∣ G.selectedDegree x v := by
      apply (ZMod.natCast_eq_zero_iff _ 2).mp
      rw [← G.boundary_apply_eq_selectedDegree]
      exact congrFun hC.2.1 v
    omega
  have h := (sum_le_sum hd).trans (sum_le_sum_of_subset (subset_univ (verts G C)))
  rw [G.sum_selectedDegree] at h
  have hcard : (verts G C).card * 2 ≤ 2 * C.card := by simpa [x] using h
  omega
theorem long_of_hit (G : FiniteMultiGraph) (P S : Finset G.Vertex) (s : ℕ)
    (hc : ∀ v, G.degree v = 3)
    (hhit : ∀ U, G.ShortCyclicRegion P (2*s) U → (S ∩ U).Nonempty) :
    Long G (P ∪ S)ᶜ s := by
  intro C hsub hC
  by_contra! hsmall
  let U := verts G C
  have ho (v) (hv : v ∈ U) : v ∉ P ∧ v ∉ S := by
    rcases mem_union.mp hv with h | h <;> obtain ⟨e, he, rfl⟩ := mem_image.mp h
    · simpa only [mem_compl, mem_union, not_or] using (mem_filter.mp (hsub he)).2.1
    · simpa only [mem_compl, mem_union, not_or] using (mem_filter.mp (hsub he)).2.2
  have hi : C ⊆ G.internalEdges U := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _, mem_union_left _ (mem_image_of_mem _ he),
      mem_union_right _ (mem_image_of_mem _ he)⟩
  have hv : U.card ≤ C.card := circuit_card_le G hC
  have hr : G.ShortCyclicRegion P (2*s) U := by
    refine ⟨fun v h => mem_compl.mpr (ho v h).1, hv.trans hsmall, ?_, ?_, ?_⟩
    · apply SimpleGraph.Connected.mono _ hC.2.2
      rintro v w ⟨hne, e, _, h⟩
      exact ⟨hne, e, h⟩
    · let x : G.EdgeWord := fun e => if e ∈ C then 1 else 0
      refine ⟨⟨⟨x, hC.2.1⟩, fun e h => if_neg (mt (@hi e) h)⟩, ?_⟩
      obtain ⟨e, he⟩ := hC.1
      intro hz
      have h : x e = 0 := congrArg (fun z : G.internalCycleSpace U => z.1.1 e) hz
      simp [x, he] at h
    · have h := G.sum_region_degree U
      simp only [hc, sum_const, smul_eq_mul] at h
      have := card_le_card hi
      omega
  obtain ⟨v, hv⟩ := hhit U hr
  exact (ho v (mem_inter.mp hv).2).2 (mem_inter.mp hv).1
end Long
section Branching
open Finset Direct Direct.Trials
private theorem branchKeys (J : FiniteMultiGraph) (V : Finset J.Vertex) (L : ℕ)
    (hg : ∀ C ⊆ J.internalEdges V, circuit J C → 2*(L+1) < C.card)
    (f : Bool → Equiv.Perm (CoreDart J V))
    (hr : ∀ d b, headV J d.val = tail J (f b d).val ∧ (f b d).val ≠ flipD J d.val) :
    ∃ key : Sample (CoreDart J V) L → ↥V × ↥V,
      ∀ x y, key x = key y → ∀ t ≤ L, atStep f x t = atStep f y t := by
  let p (s : Sample (CoreDart J V) L) (t : ℕ) := (atStep f s t).val
  have route (s) : Route J L (p s) := fun t _ => hr (atStep f s t) (Trials.bit s.1 t)
  have inside (s t) : tail J (p s t) ∈ V ∧ headV J (p s t) ∈ V := by
    have h := (mem_filter.mp (atStep f s t).property).2
    unfold p tail headV
    split
    · exact h
    exact h.symm
  refine ⟨fun s => (⟨_, (inside s 0).1⟩, ⟨_, (inside s L).2⟩), ?_⟩
  intro x y h t ht
  by_contra hn
  obtain ⟨C, hC, hs⟩ := walkExtract J L (p x) (p y) (route x) (route y)
    (congrArg (fun a : ↥V × ↥V => a.1.val) h)
    (congrArg (fun a : ↥V × ↥V => a.2.val) h) ⟨t, ht, fun e => hn (Subtype.ext e)⟩
  have hV (s) : (range (L+1)).image (fun t => (p s t).1) ⊆ J.internalEdges V := by
    intro e he
    obtain ⟨u, _, rfl⟩ := mem_image.mp he
    exact (atStep f s u).property
  have lo := hg C (hs.trans (union_subset (hV x) (hV y))) hC
  have hi := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [card_range] at hi
  omega
private theorem branchArithmetic (L v d g : ℕ) (hv : 2 * v ≤ d) (hd : d ≤ 3 * v)
    (hg : g ≤ 2 * (3*v-d))
    (ht : 2^(Nat.log 2 v) * ((L+1) * (2^L * d)) ≤ 2^L * (v * v) +
      2^(Nat.log 2 v) * (L * (2^L * g) + Nat.log 2 v * (2^L * d))) :
    L * (d - 2*v) ≤ v * Nat.log 2 v := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) v
  rw [pow_succ] at h
  have hsq : v * v ≤ 2 ^ Nat.log 2 v * d := by
    exact (Nat.mul_le_mul_right v h.le).trans
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hv)
  have hturn : L * d ≤ L * g + Nat.log 2 v * d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ Nat.log 2 v * 2 ^ L by positivity)
    linarith only [ht, Nat.mul_le_mul_left (2^L) hsq]
  have hbranch : 3 * (d - 2*v) + g ≤ d := by omega
  linarith only [hturn, Nat.mul_le_mul_left L hbranch, Nat.mul_le_mul_left (Nat.log 2 v) hd]
private theorem tangent (L u t : ℕ) :
    2^t * (L+1) ≤ 2^(L-u) + 2^t * (u+t) := by
  by_cases h : u+t ≤ L
  · have hb : L-(u+t)+1 ≤ 2^(L-(u+t)) := Nat.lt_two_pow_self
    rw [show L-u = t + (L-(u+t)) by omega, pow_add, ← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (Nat.mul_le_mul_left (2^t) (show L+1 ≤ u+t by omega)).trans (Nat.le_add_left _ _)
section Samples
variable {D : Type} [Fintype D] [DecidableEq D] (f : Bool → Equiv.Perm D) {L : ℕ}
private def forcedAt (x : Sample D L) :=
  ∑ i ∈ range L, fixed f (atStep f x i)
private theorem forcedTotal :
    (∑ x : Sample D L, forcedAt f x) = L * (2^L * ∑ d, fixed f d) := by
  unfold forcedAt
  rw [sum_comm]
  have h (i : ℕ) (w : Fin L → Bool) :
      (∑ d, fixed f (atStep f (w,d) i)) = ∑ d, fixed f d :=
    Equiv.sum_comp (steps f w i) (fixed f)
  simp only [Fintype.sum_prod_type, h, sum_const, card_univ, smul_eq_mul,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, card_range]
private theorem endpoint_weight {V : Type} [Fintype V] (key : Sample D L → V × V)
    (unique : ∀ x y, key x = key y → ∀ t ≤ L, atStep f x t = atStep f y t) :
    (∑ x : Sample D L, 2^(L - forcedAt f x)) ≤
      2^L * (Fintype.card V * Fintype.card V) := by
  classical
  rw [← Finset.sum_fiberwise univ key, ← Fintype.card_prod, mul_comm, ← card_univ,
    ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun z _ => ?_
  let S := univ.filter fun x => key x = z
  by_cases hS : S.Nonempty
  · obtain ⟨x,hx⟩ := hS
    have same : ∀ y ∈ S, ∀ w ∈ S, ∀ i ≤ L, atStep f y i = atStep f w i :=
      fun y hy w hw => unique y w ((mem_filter.mp hy).2.trans (mem_filter.mp hw).2.symm)
    have hf (y) (hy : y ∈ S) : forcedAt f y = forcedAt f x :=
      sum_congr rfl fun i hi => congrArg (fixed f) (same _ hy _ hx i (mem_range.mp hi).le)
    have hu : forcedAt f x ≤ L := by
      have h := sum_le_sum (s := range L)
        (fun i _ => show fixed f (atStep f x i) ≤ 1 by unfold fixed; split <;> decide)
      simpa [forcedAt] using h
    have hcard := preimages f S (fun y hy => (hf y hy).le) same
    calc
      _ = ∑ _y ∈ S, 2^(L - forcedAt f x) := sum_congr rfl fun y hy => by rw [hf y hy]
      _ = S.card * 2^(L - forcedAt f x) := by rw [sum_const, smul_eq_mul]
      _ ≤ 2^(forcedAt f x) * 2^(L - forcedAt f x) := Nat.mul_le_mul_right _ hcard
      _ = 2^L := by rw [← pow_add, Nat.add_sub_of_le hu]
  · rw [show univ.filter (fun x => key x = z) = ∅ from not_nonempty_iff_eq_empty.mp hS,
      sum_empty]
    exact Nat.zero_le _
private theorem branch_excess {V : Type} [Fintype V] (key : Sample D L → V × V)
    (unique : ∀ x y, key x = key y → ∀ t ≤ L, atStep f x t = atStep f y t)
    (hv : 2 * Fintype.card V ≤ Fintype.card D) (hd : Fintype.card D ≤ 3 * Fintype.card V)
    (hg : (∑ d, fixed f d) ≤ 2 * (3 * Fintype.card V - Fintype.card D)) :
    L * (Fintype.card D - 2 * Fintype.card V) ≤ Fintype.card V * Nat.log 2 (Fintype.card V) := by
  let t := Nat.log 2 (Fintype.card V)
  apply branchArithmetic L _ _ _ hv hd hg
  have h := sum_le_sum (s := (univ : Finset (Sample D L)))
    (fun x _ => tangent L (forcedAt f x) t)
  rw [sum_const, sum_add_distrib, ← mul_sum, sum_add_distrib, forcedTotal] at h
  have ht := h.trans (Nat.add_le_add_right (endpoint_weight f key unique) _)
  simp only [sum_const, card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool] at ht
  simpa only [t, mul_comm, mul_assoc, mul_left_comm] using ht
end Samples
theorem branching (J : FiniteMultiGraph) (W : Finset J.Vertex) (s : ℕ)
    (hc : ∀ v, J.degree v ≤ 3)
    (hg : ∀ C ⊆ J.internalEdges W, Direct.circuit J C → 2*s < C.card) :
    (s-1) * (2*(J.internalEdges W).card - 2*W.card) ≤ W.card * Nat.log 2 W.card := by
  cases s with
  | zero => simp
  | succ L =>
    obtain ⟨V,hV,hmin,hE⟩ := pruneSurplus J W
    obtain ⟨hmax, hsum, hledger⟩ := valence_ledger J V hc hmin
    have hsub : J.internalEdges V ⊆ J.internalEdges W := by
      intro e he
      obtain ⟨h,a,b⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨h,hV a,hV b⟩
    obtain ⟨f,hr,hf,-⟩ := rawTurns J V ⊥ fun v hv => ⟨hmin v hv, hmax v⟩
    obtain ⟨key,unique⟩ := branchKeys J V L (fun C hC => hg C (hC.trans hsub)) f hr
    have hlo : 2 * V.card ≤ ∑ v ∈ V, valence J V v := by
      simpa [mul_comm] using sum_le_sum hmin
    have hd := branch_excess f key unique
      (by rw [Fintype.card_coe, dart_count]; exact hlo)
      (by rw [Fintype.card_coe, dart_count]; omega)
      (by
        rw [Fintype.card_coe, dart_count]
        change (∑ d, forced J V f d) ≤ _
        omega)
    rw [Fintype.card_coe, dart_count, hsum] at hd
    exact (Nat.mul_le_mul_left L (by omega :
      2 * (J.internalEdges W).card - 2 * W.card ≤
        2 * (J.internalEdges V).card - 2 * V.card)).trans
          (hd.trans (Nat.mul_le_mul (card_le_card hV) (Nat.log_mono_right (card_le_card hV))))
end Branching
end Erdos1016.Strong
end
end
section
noncomputable section
namespace Erdos1016.Strong
section Balls
open Direct FiniteMultiGraph Finset
private theorem layer_card (G : FiniteMultiGraph) (x : G.Vertex) (r : ℕ) :
    (cloud G ∅ (r+1) x).card ≤ (cloud G ∅ r x).card + (G.cutEdges (cloud G ∅ r x)).card := by
  let A := cloud G ∅ r x
  let outer (e : G.Edge) := if G.src e ∈ A then G.dst e else G.src e
  suffices h : cloud G ∅ (r+1) x ⊆ A ∪ (G.cutEdges A).image outer from
    (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  intro y hy
  by_cases h : y ∈ A
  · exact mem_union_left _ h
  obtain ⟨p, hp⟩ := (mem_cloud.mp hy).symm
  cases p with
  | nil => exact (h (mem_cloud.mpr (Near.refl G ∅ _ r))).elim
  | @cons _ u _ hu q =>
    have hq : Near G ∅ r u x := ⟨q, Nat.le_of_succ_le_succ hp⟩
    have hm : u ∈ A := mem_cloud.mpr hq.symm
    obtain ⟨e, _, he⟩ := hu.2
    apply mem_union_right
    refine mem_image.mpr ⟨e, ?_, ?_⟩
    · rcases he with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [cutEdges, a, b, h, hm]
    · rcases he with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [outer, a, b, h, hm]
theorem ballsUpper (G : FiniteMultiGraph) (s : ℕ) (hc : ∀ v, G.degree v = 3) :
    BallUpper G s := by
  intro x
  have bound (r : ℕ) : (cloud G ∅ r x).card + 2 ≤ 3 * 2 ^ r ∧
      (cloud G ∅ r x).card ≤ (G.internalEdges (cloud G ∅ r x)).card + 1 := by
    induction r with
    | zero =>
      have h : cloud G ∅ 0 x = {x} := by
        ext y
        rw [mem_cloud, mem_singleton]
        simp only [Near, Nat.le_zero, SimpleGraph.Walk.exists_length_eq_zero_iff]
        exact eq_comm
      simp [h]
    | succ r ih =>
      have hcut := ball_edge_count G ∅ x r (by simp [verts])
      have hdeg := G.sum_region_degree (cloud G ∅ r x)
      simp only [hc, sum_const, smul_eq_mul] at hdeg
      have hg := layer_card G x r
      rw [pow_succ]
      omega
  exact le_trans (Nat.le_add_right _ 2) (bound _).1
theorem ballsLower (G : FiniteMultiGraph) (H : Finset G.Vertex) (s : ℕ)
    (hc : ∀ v, G.degree v = 3) (hs : 26000 ≤ s)
    (hb : 7000*s ≤ 2^((s-1)/800)) (hg : Long G H s) : BallLower G H s := by
  intro x hx
  have grow (r : ℕ) (hr : r ≤ s/32-1) : 2^r ≤ (cloud G ∅ r x).card := by
    induction r with
    | zero => exact card_pos.mpr ⟨x, mem_cloud.mpr (Near.refl _ _ _ _)⟩
    | succ r ih =>
      rw [pow_succ']
      refine (Nat.mul_le_mul_left _ (ih (by omega))).trans
        (ballGrowth_of_girth G ∅ x (s/32-1) (2*s) (by omega) r hr
          (fun v _ => hc v) (by simp [verts]) ?_)
      intro z hz hw hv
      by_contra hn
      obtain ⟨C, hC, hsub⟩ := shortCircuit G z hz hn
      refine (not_lt_of_ge ((card_le_card hsub).trans hw)) (hg C ?_ hC)
      intro e he
      have hem : e ∈ weight G z := hsub he
      exact mem_filter.mpr ⟨mem_univ _,
        hx (hv (mem_union_left _ (mem_image_of_mem G.src hem))),
        hx (hv (mem_union_right _ (mem_image_of_mem G.dst hem)))⟩
  exact (show 16 * (384*s) ≤ 2^((s-1)/800) by omega).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (s-1)/800 ≤ s/32-1)).trans
      (grow _ le_rfl))
theorem balls (G : FiniteMultiGraph) (H : Finset G.Vertex) (s : ℕ)
    (hc : ∀ v, G.degree v = 3) (hs : 26000 ≤ s)
    (hb : 7000*s ≤ 2^((s-1)/800)) (hg : Long G H s) :
    BallUpper G s ∧ BallLower G H s :=
  ⟨ballsUpper G s hc, ballsLower G H s hc hs hb hg⟩
end Balls
section Region
open Finset FiniteMultiGraph
private theorem splitCuts (G : FiniteMultiGraph) {H B : Finset G.Vertex} (hb : B ⊆ H) :
    (G.cutEdges B).card + (G.cutEdges (H \ B)).card ≤
    (G.cutEdges H).card + 2 * (G.cutEdges B ∩ G.internalEdges H).card := by
  have hu : G.cutEdges B ∪ G.cutEdges (H \ B) ⊆
      G.cutEdges H ∪ (G.cutEdges B ∩ G.internalEdges H) := by
    intro e he
    have hs : G.src e ∈ B → G.src e ∈ H := fun h => hb h
    have ht : G.dst e ∈ B → G.dst e ∈ H := fun h => hb h
    simp only [cutEdges, internalEdges, mem_filter, mem_univ, mem_inter, mem_union,
      mem_sdiff, true_and] at he ⊢
    tauto
  have hi : G.cutEdges B ∩ G.cutEdges (H \ B) ⊆ G.cutEdges B ∩ G.internalEdges H := by
    intro e he
    have hs : G.src e ∈ B → G.src e ∈ H := fun h => hb h
    have ht : G.dst e ∈ B → G.dst e ∈ H := fun h => hb h
    simp only [cutEdges, internalEdges, mem_filter, mem_univ, mem_inter, mem_sdiff,
      true_and] at he ⊢
    tauto
  rw [← card_union_add_card_inter, two_mul, ← Nat.add_assoc]
  exact Nat.add_le_add ((card_le_card hu).trans (card_union_le _ _)) (card_le_card hi)
private theorem regionLarge (s v d e : ℕ) (hs : 26000 ≤ s) (hb : 7000*s ≤ 2^((s-1)/800))
    (hv : 16*(384*s) ≤ v) (hd : d*2^(s/5) ≤ 4*(384*s)*2^(s/5) + v)
    (hdeg : 3*v = 2*e + d) (hbr : (s-1) * (2*e - 2*v) ≤ v * Nat.log 2 v) :
    50*(384*s) < v ∧ d*2^(s/5) ≤ 2*v := by
  have hp : 4 ≤ 2^(s/5) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ s/5)
  have hhalf : 2*d ≤ v := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(s/5) by positivity)
    nlinarith only [hd, Nat.mul_le_mul_right (2^(s/5)) hv, Nat.mul_le_mul_left v hp]
  have hlog : s-1 ≤ 2 * Nat.log 2 v := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < v by omega)
    have h : v ≤ 2 * (2*e - 2*v) := by omega
    nlinarith only [hbr, Nat.mul_le_mul_left (s-1) h]
  have h : 7000*s * 2^(s/5) ≤ v := by
    refine (Nat.mul_le_mul_right _ hb).trans ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
      (s-1)/800 + s/5 ≤ Nat.log 2 v)).trans (Nat.pow_log_le_self 2 (by omega))
  constructor
  · have := (Nat.mul_le_mul_left (7000*s) hp).trans h
    omega
  · have := (Nat.mul_le_mul_right (2^(s/5)) (show 4*(384*s) ≤ 7000*s by omega)).trans h
    omega
theorem region (G : FiniteMultiGraph) (J : Finset G.Vertex) (s : ℕ)
    (hc : ∀ v, G.degree v = 3) (hs : 26000 ≤ s)
    (hb : 7000*s ≤ 2^((s-1)/800)) (hbr : Branch G J s)
    (hj : 16*(384*s) ≤ J.card) (hd : (G.cutEdges J).card * (2:ℝ)^(s/5) ≤ J.card) :
    ∃ H ⊆ J, 50*(384*s) < H.card ∧ (G.cutEdges H).card * (2:ℝ)^(s/5) ≤
      2*H.card ∧ NoSplit G H s := by
  classical
  let q := 2^(s/5)
  let L := 384*s
  let good (A : Finset G.Vertex) := 16*L ≤ A.card ∧
    (G.cutEdges A).card * q ≤ 4*L*q + A.card
  have hJ : (G.cutEdges J).card * q ≤ J.card := by exact_mod_cast hd
  have hne : (J.powerset.filter good).Nonempty :=
    ⟨J, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hj, hJ.trans (Nat.le_add_left _ _)⟩⟩
  obtain ⟨H, hh, hmin⟩ := exists_min_image _ Finset.card hne
  obtain ⟨hh, hv, hdH⟩ := mem_filter.mp hh
  have hsub := mem_powerset.mp hh
  have hdeg := G.sum_region_degree H
  simp only [hc, sum_const, smul_eq_mul, Nat.mul_comm H.card] at hdeg
  obtain ⟨hne, hsmall⟩ := regionLarge s H.card _ _ hs hb hv hdH hdeg (hbr H hsub)
  refine ⟨H, hsub, hne, by exact_mod_cast hsmall, ?_⟩
  have bad (A : Finset G.Vertex) (hA : A ⊆ H) (ha : 16*L ≤ A.card) (hp : A.card < H.card) :
      4*L*q + A.card < (G.cutEdges A).card * q := by
    exact lt_of_not_ge fun h => not_le_of_gt hp
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (hA.trans hsub), ha, h⟩))
  intro B hB hcut
  apply or_iff_not_imp_left.mpr
  intro h1
  by_contra h2
  have he := card_sdiff_add_card_eq_card hB
  have hl : 0 < L := by unfold L; omega
  have hb1 := bad B hB (le_of_not_gt h1) (by omega)
  have hb2 := bad (H \ B) sdiff_subset (le_of_not_gt h2) (by omega)
  have hsum : (G.cutEdges B).card + (G.cutEdges (H \ B)).card ≤
      (G.cutEdges H).card + 4*L := by
    apply (splitCuts G hB).trans
    unfold L
    omega
  have hm := Nat.mul_le_mul_right q hsum
  rw [Nat.add_mul, Nat.add_mul] at hm
  omega
end Region
section Interior
open Finset Direct FiniteMultiGraph
private lemma meets_cut (G : FiniteMultiGraph) (H : Finset G.Vertex) {x y : G.Vertex}
    (p : (offGraph G ∅).Walk x y) (hx : x ∈ H) (hy : y ∉ H) :
    ∃ u ∈ verts G (G.cutEdges H), Near G ∅ p.length x u := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b c hab p ih =>
    by_cases hb : b ∈ H
    · obtain ⟨u, hu, hbu⟩ := ih hb hy
      have step : Near G ∅ 1 a b := ⟨.cons hab .nil, le_rfl⟩
      exact ⟨u, hu, (step.trans hbu).mono (by rw [SimpleGraph.Walk.length_cons]; omega)⟩
    refine ⟨a, ?_, Near.refl _ _ _ _⟩
    obtain ⟨e, _, he⟩ := hab.2
    have hcut : e ∈ G.cutEdges H := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rcases he with he | he <;> rw [he.1, he.2] <;> simp [hx, hb]
    rcases he with he | he
    · exact mem_union_left _ (mem_image.mpr ⟨e, hcut, he.1⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e, hcut, he.2⟩)
private lemma cut_after_deletion (G : FiniteMultiGraph) (H D : Finset G.Vertex)
    (hc : ∀ v, G.degree v = 3) :
    (G.cutEdges (H \ D)).card ≤ (G.cutEdges H).card + 3 * D.card := by
  have hsub : G.cutEdges (H \ D) ⊆ G.cutEdges H ∪ G.cutEdges D := by
    intro e he
    simp only [cutEdges, mem_union, mem_filter, mem_univ, true_and, mem_sdiff] at he ⊢
    tauto
  have hs := G.sum_region_degree D
  rw [sum_congr rfl (fun v _ => hc v), sum_const, smul_eq_mul] at hs
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (by omega) _))
private lemma interior_budget (s h k d c e : ℕ) (hs : 26000 ≤ s) (hh : 0 < h)
    (hc : c * 2^(s/5) ≤ 2*h) (hd : d ≤ 2*c * (3 * 2^(2*(s/32))))
    (hk : h ≤ k + d) (he : e ≤ c + 3*d) :
    0 < k ∧ e * 2^(s/10) ≤ k := by
  let p := 2^(2*(s/32))
  let t := 2^(s/10)
  have hp : 0 < p := Nat.pow_pos (by decide)
  have ht : 0 < t := Nat.pow_pos (by decide)
  have hpow : 64*p*t ≤ 2^(s/5) := by
    change 2^6 * 2^(2*(s/32)) * 2^(s/10) ≤ 2^(s/5)
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hbudget := (Nat.mul_le_mul_left c hpow).trans hc
  rw [show c * (64*p*t) = 64*(c*p*t) by ring] at hbudget
  have hd' : d ≤ 6*(c*p) := by
    refine hd.trans_eq ?_
    change 2*c*(3*p) = 6*(c*p)
    ring
  have hd'' := Nat.le_mul_of_pos_right (c*p) ht
  have hc' := Nat.le_mul_of_pos_right c hp
  have he' : e ≤ 19*(c*p) := by omega
  have he'' := Nat.mul_le_mul_right t he'
  rw [mul_assoc] at he''
  change 0 < k ∧ e*t ≤ k
  omega
theorem interior (G : FiniteMultiGraph) (H : Finset G.Vertex) (s : ℕ)
    (hc : ∀ v, G.degree v = 3) (hs : 26000 ≤ s) (hh : 50*(384*s) < H.card)
    (hd : (G.cutEdges H).card * (2:ℝ)^(s/5) ≤ 2*H.card) (hb : BallUpper G s) :
    ∃ K ⊆ H, 0 < K.card ∧ Deep G H K s ∧
      (G.cutEdges K).card * (2:ℝ)^(s/10) ≤ K.card := by
  let P := verts G (G.cutEdges H)
  let D := P.biUnion (cloud G ∅ (2*(s/32)))
  have hp : P.card ≤ 2 * (G.cutEdges H).card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hD := (card_biUnion_le_card_mul P (cloud G ∅ (2*(s/32)))
    (3 * 2^(2*(s/32))) (fun x _ => hb x)).trans (Nat.mul_le_mul_right _ hp)
  obtain ⟨hpos, hcut⟩ := interior_budget s H.card (H \ D).card D.card
    (G.cutEdges H).card (G.cutEdges (H \ D)).card hs (by omega) (by exact_mod_cast hd)
    hD card_le_card_sdiff_add_card (cut_after_deletion G H D hc)
  refine ⟨H \ D, sdiff_subset, hpos, ?_, by exact_mod_cast hcut⟩
  intro x hx y hy
  obtain ⟨hxH, hxD⟩ := mem_sdiff.mp hx
  by_contra hout
  obtain ⟨p, hp'⟩ := mem_cloud.mp hy
  obtain ⟨u, hu, hxu⟩ := meets_cut G H p hxH hout
  exact hxD (mem_biUnion.mpr ⟨u, hu, mem_cloud.mpr (hxu.symm.mono hp')⟩)
end Interior
end Erdos1016.Strong
end
end
section
noncomputable section
namespace Erdos1016.FiniteMultiGraph
local instance regionBoundaryDecidable (p : Prop) : Decidable p := Classical.propDecidable p
theorem cut_union_subset (G : FiniteMultiGraph) (A B : Finset G.Vertex) :
    G.cutEdges (A ∪ B) ⊆ G.cutEdges A ∪ G.cutEdges B := by
  intro e he
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union] at he ⊢
  tauto
theorem cut_union_card_le (G : FiniteMultiGraph) (A B : Finset G.Vertex) :
    (G.cutEdges (A ∪ B)).card ≤ (G.cutEdges A).card + (G.cutEdges B).card :=
  (Finset.card_le_card (G.cut_union_subset A B)).trans (Finset.card_union_le _ _)
end Erdos1016.FiniteMultiGraph
end
end
section
noncomputable section
namespace Erdos1016.Strong
section LargeComponent
open Finset FiniteMultiGraph FiniteMultiGraph.ExteriorComponents
theorem large_component (G : FiniteMultiGraph) (H A : Finset G.Vertex) (s : ℕ)
    (_hc : ∀ v, G.degree v = 3) (hs : 26000 ≤ s) (hh : 50*(384*s) < H.card)
    (hn : NoSplit G H s) (ha : A ⊆ H) (has : A.card ≤ 2*(384*s))
    (hcut : (G.cutEdges A).card ≤ A.card) :
    ∃ c : Component G Aᶜ, (H \ vertices G Aᶜ c).card < 16*(384*s) := by
  classical
  let B (S : Finset (Component G Aᶜ)) := H ∩ S.biUnion (vertices G Aᶜ)
  have sides (S) : (B S).card < 16*(384*s) ∨ (H \ B S).card < 16*(384*s) := by
    refine hn _ inter_subset_left ((card_le_card ?_).trans (hcut.trans has))
    intro e he
    obtain ⟨hb, hi⟩ := mem_inter.mp he
    obtain ⟨hsrc, hdst⟩ := (mem_filter.mp hi).2
    have cross {u v : G.Vertex} (hu : u ∈ B S) (hv : v ∉ B S) (hvH : v ∈ H)
        (h : G.toSimpleGraph.Adj u v) : u ∉ A ∧ v ∈ A := by
      obtain ⟨c, hc, hu'⟩ := mem_biUnion.mp (mem_inter.mp hu).2
      refine ⟨mem_compl.mp (vertices_subset G Aᶜ c hu'), ?_⟩
      by_contra hv'
      exact hv (mem_inter.mpr ⟨hvH, mem_biUnion.mpr
        ⟨c, hc, adjacent_stays G Aᶜ c hu' (mem_compl.mpr hv') h⟩⟩)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases (mem_filter.mp hb).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inr (cross hu hv hdst ⟨fun h => hv (h ▸ hu), e, Or.inl ⟨rfl, rfl⟩⟩)
    · exact Or.inl (cross hv hu hsrc ⟨fun h => hu (h ▸ hv), e, Or.inr ⟨rfl, rfl⟩⟩).symm
  by_contra h
  have small (S : Finset (Component G Aᶜ)) : (B S).card < 16*(384*s) := by
    induction S using Finset.induction_on with
    | empty => simp [B]; omega
    | @insert c S _ ih =>
      have hc := (sides {c}).resolve_right (fun h' => h ⟨c, by simpa [B] using h'⟩)
      apply (sides (insert c S)).resolve_right
      have hp : B (insert c S) = B {c} ∪ B S := by simp [B, inter_union_distrib_left]
      have hsum := (congrArg card hp).le.trans (card_union_le (B {c}) (B S))
      have := card_le_card_sdiff_add_card (s := H) (t := B (insert c S))
      omega
  have cover : H \ A ⊆ B univ := by
    intro v hv
    obtain ⟨hvH, hvA⟩ := mem_sdiff.mp hv
    exact mem_inter.mpr ⟨hvH, mem_biUnion.mpr ⟨_, mem_univ _,
      (mem_vertices G Aᶜ _ v).mpr ⟨mem_compl.mpr hvA, rfl⟩⟩⟩
  have := (card_le_card cover).trans_lt (small univ)
  have := card_sdiff_add_card_eq_card ha
  omega
end LargeComponent
section ComponentDistance
open Direct FiniteMultiGraph ExteriorComponents Finset
private theorem exit_near {G : FiniteMultiGraph} {A : Finset G.Vertex}
    (c : Component G Aᶜ) {u x : G.Vertex} (p : (offGraph G ∅).Walk u x)
    (hu : u ∈ vertices G Aᶜ c) (hx : x ∉ vertices G Aᶜ c) :
    ∃ y ∈ A, Near G ∅ p.length y x := by
  induction p with
  | nil => exact (hx hu).elim
  | @cons u v x h p ih =>
    by_cases hv : v ∈ vertices G Aᶜ c
    · obtain ⟨y, hy, hp⟩ := ih hv hx
      exact ⟨y, hy, hp.mono (by simp)⟩
    obtain ⟨e, -, he⟩ := h.2
    exact ⟨v, by
      by_contra hn
      exact hv (adjacent_stays G Aᶜ c hu (mem_compl.mpr hn) ⟨h.1, e, he⟩),
      p, by simp⟩
theorem small_close (G : FiniteMultiGraph) (H A : Finset G.Vertex) (s : ℕ)
    (hg : G.toSimpleGraph.Connected) (hs : 26000 ≤ s) (hdeep : Deep G H A s)
    (hb : BallLower G H s) (c : Component G Aᶜ)
    (hsize : (H \ vertices G Aᶜ c).card < 16 * (384*s)) :
    (vertices G Aᶜ c)ᶜ ⊆ H ∧
    ∀ x ∈ (vertices G Aᶜ c)ᶜ, ∃ y ∈ A, Near G ∅ (s/32-1) y x := by
  obtain ⟨⟨u, hu⟩⟩ := (vertices_connected G Aᶜ c).nonempty
  have hclose {x u} (p : G.toSimpleGraph.Walk x u)
      (hx : x ∉ vertices G Aᶜ c) (hu : u ∈ vertices G Aᶜ c) :
      ∃ y ∈ A, Near G ∅ (s/32-1) y x := by
    induction p with
    | nil => exact (hx hu).elim
    | @cons x v u h p ih =>
      by_cases hv : v ∈ vertices G Aᶜ c
      · exact ⟨x, by
          by_contra hn
          exact hx (adjacent_stays G Aᶜ c hv (mem_compl.mpr hn) h.symm),
          Near.refl _ _ _ _⟩
      obtain ⟨y, hy, hyv⟩ := ih hv hu
      have hvx : Near G ∅ 1 v x := by
        obtain ⟨e, he⟩ := h.symm.2
        exact ⟨.cons ⟨h.symm.1, e, by simp, he⟩ .nil, le_rfl⟩
      have hH : cloud G ∅ (s/32-1) x ⊆ H := by
        intro z hz
        exact hdeep y hy (mem_cloud.mpr
          (((hyv.trans hvx).trans (mem_cloud.mp hz)).mono (by omega)))
      by_contra hn
      apply not_le_of_gt hsize
      refine (hb x hH).trans (card_le_card ?_)
      intro z hz
      refine mem_sdiff.mpr ⟨hH hz, fun hc => hn ?_⟩
      obtain ⟨q, hq⟩ := (mem_cloud.mp hz).symm
      obtain ⟨w, hw, hwx⟩ := exit_near c q hc hx
      exact ⟨w, hw, hwx.mono hq⟩
  have hall (x) (hx : x ∈ (vertices G Aᶜ c)ᶜ) :=
    hclose (Classical.choice (hg.preconnected x u)) (mem_compl.mp hx) hu
  refine ⟨?_, hall⟩
  intro x hx
  obtain ⟨y, hy, h⟩ := hall x hx
  exact hdeep y hy (mem_cloud.mpr (h.mono (by omega)))
end ComponentDistance
section NearLink
open Direct FiniteMultiGraph FiniteMultiGraph.ExteriorComponents
open FiniteMultiGraph.SeedPairCorrelation
private theorem spread {V : Type} {H : SimpleGraph V} (hc : H.Connected)
    (P : V → Prop) (step : ∀ u v, H.Adj u v → P u → P v) (u v : V) : P u → P v := by
  obtain ⟨w⟩ := hc u v
  induction w with
  | nil => exact id
  | cons h _ ih => exact fun hu => ih (step _ _ h hu)
theorem near_link (G : FiniteMultiGraph) (C D : Finset G.Vertex) (s : ℕ) (hs : 26000 ≤ s)
    (hd : Disjoint C D) (c : Component G (C ∪ D)ᶜ)
    (hclose : ∀ x ∈ (vertices G (C ∪ D)ᶜ c)ᶜ, ∃ y ∈ C ∪ D, Near G ∅ (s/32-1) y x)
    (hl : 2 ≤ Nat.card (Links G C D)) :
    ∃ x ∈ C, ∃ y ∈ D, Near G ∅ (2*(s/32)) x y := by
  classical
  by_cases he : (G.directLabels C D).Nonempty
  · obtain ⟨e, he⟩ := he
    have h := Near.edge G ∅ (e := e) (by simp)
    rcases (G.mem_directLabels C D e).mp he with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨_, hx, _, hy, h.mono (by omega)⟩
    · exact ⟨_, hx, _, hy, h.symm.mono (by omega)⟩
  have count := hl.trans (links_card_le_direct_add_exterior G C D hd)
  rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, zero_add] at count
  obtain ⟨d, hlink, hdc⟩ := Finset.exists_mem_ne count c
  obtain ⟨⟨x, hx, u, hu, hxu⟩, ⟨y, hy, v, hv, hyv⟩⟩ := (Finset.mem_filter.mp hlink).2
  have edge {a b : G.Vertex} (h : G.toSimpleGraph.Adj a b) : Near G ∅ 1 a b := by
    obtain ⟨hne, e, he⟩ := h
    exact ⟨.cons ⟨hne, e, by simp, he⟩ .nil, le_rfl⟩
  by_contra far
  let P (t : ↥(vertices G (C ∪ D)ᶜ d)) := ∃ a ∈ C, Near G ∅ (s/32-1) a t.val
  have pv : P ⟨v, hv⟩ := by
    refine spread (vertices_connected G (C ∪ D)ᶜ d) P ?_ ⟨u, hu⟩ ⟨v, hv⟩
      ⟨x, hx, (edge hxu).mono (by omega)⟩
    rintro i j hij ⟨a, ha, hi⟩
    have hj := Finset.disjoint_left.mp (vertices_disjoint G (C ∪ D)ᶜ hdc) j.property
    obtain ⟨b, hb, hbj⟩ := hclose j.val (Finset.mem_compl.mpr hj)
    rcases Finset.mem_union.mp hb with h | h
    · exact ⟨b, h, hbj⟩
    · have step : Near G ∅ 1 i.val j.val := edge hij
      exact (far ⟨a, ha, b, h, ((hi.trans step).trans hbj.symm).mono (by omega)⟩).elim
  obtain ⟨a, ha, hav⟩ := pv
  exact far ⟨a, ha, y, hy, (hav.trans (edge hyv).symm).mono (by omega)⟩
end NearLink
section LinkCount
open FiniteMultiGraph ExteriorComponents SeedPairCorrelation Finset
private theorem cut_direct (G : FiniteMultiGraph) (C D : Finset G.Vertex) (hd : Disjoint C D) :
    (G.cutEdges (C ∪ D)ᶜ).card + 2 * (G.directLabels C D).card =
      (G.cutEdges C).card + (G.cutEdges D).card := by
  have hi : G.cutEdges C ∩ G.cutEdges D = G.directLabels C D := by
    ext e
    have hs : G.src e ∈ C → G.src e ∉ D := fun h => disjoint_left.mp hd h
    have ht : G.dst e ∈ C → G.dst e ∉ D := fun h => disjoint_left.mp hd h
    simp only [mem_inter, FiniteMultiGraph.cutEdges, mem_filter, mem_univ, true_and,
      FiniteMultiGraph.mem_directLabels]
    tauto
  have hu : G.cutEdges (C ∪ D)ᶜ = (G.cutEdges C ∪ G.cutEdges D) \ G.directLabels C D := by
    ext e
    have hs : G.src e ∈ C → G.src e ∉ D := fun h => disjoint_left.mp hd h
    have ht : G.dst e ∈ C → G.dst e ∉ D := fun h => disjoint_left.mp hd h
    simp only [mem_sdiff, FiniteMultiGraph.cutEdges, mem_filter, mem_univ, true_and,
      mem_compl, mem_union, FiniteMultiGraph.mem_directLabels]
    tauto
  rw [hu, ← hi, two_mul, ← add_assoc, card_sdiff_add_card_eq_card
    (inter_subset_left.trans subset_union_left), card_union_add_card_inter]
private theorem two_edges (G : FiniteMultiGraph) (C D : Finset G.Vertex) (hd : Disjoint C D)
    (c : Component G (C ∪ D)ᶜ) (hc : BothAttached G C D c) :
    2 ≤ (G.cutEdges (vertices G (C ∪ D)ᶜ c)).card := by
  let X := vertices G (C ∪ D)ᶜ c
  have edge {u x} (hu : u ∈ C ∪ D) (hx : x ∈ X) (h : G.toSimpleGraph.Adj u x) :
      ∃ e ∈ G.cutEdges X, (e ∈ G.cutEdges C ↔ u ∈ C) := by
    have hu' : u ∉ X := fun h => mem_compl.mp (vertices_subset G _ c h) hu
    have hx' : x ∉ C := fun h => mem_compl.mp (vertices_subset G _ c hx) (mem_union_left _ h)
    obtain ⟨_, e, he⟩ := h
    refine ⟨e, ?_⟩
    rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [cutEdges, hs, ht, hu', hx', hx]
  obtain ⟨⟨u, hu, x, hx, hux⟩, ⟨v, hv, y, hy, hvy⟩⟩ := hc
  obtain ⟨e, he, heC⟩ := edge (mem_union_left _ hu) hx hux
  obtain ⟨f, hf, hfC⟩ := edge (mem_union_right _ hv) hy hvy
  apply one_lt_card.mpr
  exact ⟨e, he, f, hf, fun h => disjoint_left.mp hd (hfC.mp (h ▸ heC.mpr hu)) hv⟩
private theorem link_charge (G : FiniteMultiGraph) (C D : Finset G.Vertex) (hd : Disjoint C D)
    (c : Component G (C ∪ D)ᶜ) :
    (G.cutEdges (vertices G (C ∪ D)ᶜ c)).card + 2 * Nat.card (Links G C D) ≤
      (G.cutEdges C).card + (G.cutEdges D).card + 2 := by
  classical
  let S := exteriorLinks G C D
  let f := fun d => (G.cutEdges (vertices G (C ∪ D)ᶜ d)).card
  have h : f c + 2 * (S.erase c).card ≤ (G.cutEdges (C ∪ D)ᶜ).card := calc
    _ = f c + ∑ _ ∈ S.erase c, 2 := by simp [Nat.mul_comm]
    _ ≤ f c + ∑ d ∈ S.erase c, f d := Nat.add_le_add_left (sum_le_sum fun d hd' =>
      two_edges G C D hd d (mem_filter.mp (mem_erase.mp hd').2).2) _
    _ ≤ f c + ∑ d ∈ univ.erase c, f d := Nat.add_le_add_left
      (sum_le_sum_of_subset (erase_subset_erase c (subset_univ S))) _
    _ = ∑ d, f d := add_sum_erase _ f (mem_univ c)
    _ ≤ _ := sum_cut_card_le G _
  have hS := pred_card_le_card_erase (s := S) (a := c)
  have hL := links_card_le_direct_add_exterior G C D hd
  have hCD := cut_direct G C D hd
  unfold S f at h
  unfold S at hS
  omega
private theorem few_branches (s n b : ℕ) (hs : 26000 ≤ s) (hb : 7000*s ≤ 2^((s-1)/800))
    (hn : n ≤ 7000*s) (h : (s-1)*b ≤ n * Nat.log 2 n) : 800*b ≤ n := by
  have hl := Nat.log_mono_right (b := 2) (hn.trans hb)
  rw [Nat.log_pow (by decide)] at hl
  apply Nat.le_of_mul_le_mul_left _ (show 0 < s-1 by omega)
  calc
    (s-1)*(800*b) = ((s-1)*b)*800 := by ac_rfl
    _ ≤ (n*((s-1)/800))*800 := Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_left _ hl))
    _ ≤ (s-1)*n := by
      rw [Nat.mul_assoc, Nat.mul_comm (s-1) n]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
theorem link_count (G : FiniteMultiGraph) (H C D : Finset G.Vertex) (s : ℕ)
    (hc : ∀ v, G.degree v = 3) (hs : 26000 ≤ s) (hb : 7000*s ≤ 2^((s-1)/800))
    (hbr : Branch G H s) (hA : C ∪ D ⊆ H) (hd : Disjoint C D)
    (hC : C.card ≤ 384*s) (hD : D.card ≤ 384*s)
    (hcc : (G.cutEdges C).card ≤ C.card) (hdc : (G.cutEdges D).card ≤ D.card)
    (c : Component G (C ∪ D)ᶜ) (hu : (vertices G (C ∪ D)ᶜ c)ᶜ ⊆ H)
    (hsize : (H \ vertices G (C ∪ D)ᶜ c).card < 16*(384*s)) :
    Nat.card (Links G C D) ≤ s/2+1 := by
  let X := vertices G (C ∪ D)ᶜ c
  have hY : H \ X = Xᶜ := by
    ext v
    rw [mem_sdiff, ← mem_compl]
    exact ⟨And.right, fun hv => ⟨hu hv, hv⟩⟩
  have hsub : C ∪ D ⊆ H \ X := fun _ hv => mem_sdiff.mpr
    ⟨hA hv, fun hx => mem_compl.mp (vertices_subset G _ c hx) hv⟩
  have hlo := card_le_card hsub
  rw [hY, card_union_of_disjoint hd] at hlo
  rw [hY] at hsize
  have hfew := few_branches s _ _ hs hb (show Xᶜ.card ≤ 7000*s by omega) (hbr _ hu)
  have hsum := G.sum_region_degree Xᶜ
  simp only [hc, sum_const, smul_eq_mul, G.cutEdges_compl] at hsum
  have hlinks := link_charge G C D hd c
  simp only [X] at hlo hfew hsum
  omega
end LinkCount
section Geometry
open Finset
private theorem restrict_long {G : FiniteMultiGraph} {W J : Finset G.Vertex} {s : ℕ}
    (hg : Long G J s) (hw : W ⊆ J) : Long G W s := by
  intro C hC
  apply hg C
  intro e he
  obtain ⟨h, h₁, h₂⟩ := mem_filter.mp (hC he)
  exact mem_filter.mpr ⟨h, hw h₁, hw h₂⟩
theorem geometry (G : FiniteMultiGraph) (J : Finset G.Vertex) (s : ℕ)
    (hG : G.toSimpleGraph.Connected) (hc : ∀ v, G.degree v = 3)
    (hs : 26000 ≤ s) (hb : 7000*s ≤ 2^((s-1)/800))
    (hg : Long G J s) (hj : 16*(384*s) ≤ J.card)
    (hd : (G.cutEdges J).card * (2:ℝ)^(s/5) ≤ J.card) :
    ∃ K ⊆ J, 0 < K.card ∧ (G.cutEdges K).card * (2:ℝ)^(s/10) ≤ K.card ∧
      BallUpper G s ∧ LocalLinks G K s := by
  have branch : Branch G J s :=
    fun W hw => branching G W s (fun v => (hc v).le) (restrict_long hg hw)
  obtain ⟨H, hH, hh, hdH, hsplit⟩ := region G J s hc hs hb branch hj hd
  obtain ⟨hu, hl⟩ := balls G H s hc hs hb (restrict_long hg hH)
  obtain ⟨K, hK, hk, hdeep, hdK⟩ := interior G H s hc hs hh hdH hu
  refine ⟨K, hK.trans hH, hk, hdK, hu, ?_⟩
  intro C D hC hD disj c d cc dc hlinks
  have hA := union_subset hC hD
  have size := card_union_of_disjoint disj
  have cut : (G.cutEdges (C ∪ D)).card ≤ (C ∪ D).card := by
    rw [size]
    exact (G.cut_union_card_le C D).trans (Nat.add_le_add cc dc)
  obtain ⟨u, small⟩ := large_component G H (C ∪ D) s hc hs hh hsplit
    (hA.trans hK) (by omega) cut
  obtain ⟨sub, near⟩ := small_close G H (C ∪ D) s hG hs
    (fun x hx => hdeep x (hA hx)) hl u small
  exact ⟨link_count G H C D s hc hs hb (fun W hw => branch W (hw.trans hH))
    (hA.trans hK) disj c d cc dc u sub small, near_link G C D s hs disj u near hlinks⟩
end Geometry
end Erdos1016.Strong
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
open scoped BigOperators
local instance walkTraceDecidable (p : Prop) : Decidable p := Classical.propDecidable p
def Flag (p : Prop) := {u : Unit // p}
instance flagFintype (p : Prop) : Fintype (Flag p) := by
  unfold Flag
  infer_instance
theorem card_flag (p : Prop) : Fintype.card (Flag p) = if p then 1 else 0 := by
  by_cases hp : p
  · letI : Unique (Flag p) :=
      { default := ⟨(), hp⟩
        uniq := fun x => Subtype.ext (Subsingleton.elim _ _) }
    rw [if_pos hp]
    exact Fintype.card_unique
  · letI : IsEmpty (Flag p) := ⟨fun x => hp x.2⟩
    rw [if_neg hp]
    exact Fintype.card_eq_zero
def Run (G : PhysicalGraph) : ℕ → Dart G → Dart G → Type
  | 0, d, e => Flag (d = e)
  | k + 1, d, e => Σ u : Dart G, Flag (Next G d u) × Run G k u e
instance runFinite (G : PhysicalGraph) (k : ℕ) (d e : Dart G) :
    Finite (Run G k d e) := by
  induction k generalizing d e with
  | zero =>
      change Finite (Flag (d = e))
      infer_instance
  | succ k ih =>
      change Finite (Σ u : Dart G, Flag (Next G d u) × Run G k u e)
      letI : ∀ u : Dart G, Finite (Run G k u e) := fun u => ih u e
      infer_instance
noncomputable instance runFintype (G : PhysicalGraph) (k : ℕ) (d e : Dart G) :
    Fintype (Run G k d e) := Fintype.ofFinite _
theorem card_run_cast {K : Type*} [Semiring K] (G : PhysicalGraph)
    (k : ℕ) (d e : Dart G) :
    (Fintype.card (Run G k d e) : K) = ((matrix G : Matrix _ _ K) ^ k) d e := by
  induction k generalizing d e with
  | zero =>
      have hc : Fintype.card (Run G 0 d e) = Fintype.card (Flag (d = e)) :=
        Fintype.card_congr (Equiv.refl _)
      rw [hc, card_flag, pow_zero]
      by_cases h : d = e <;> simp [h, Matrix.one_apply]
  | succ k ih =>
      have hc : Fintype.card (Run G (k + 1) d e) =
          ∑ u : Dart G, Fintype.card (Flag (Next G d u)) *
            Fintype.card (Run G k u e) := by
        calc
          _ = Fintype.card (Σ u : Dart G, Flag (Next G d u) × Run G k u e) :=
            @Fintype.card_congr (Run G (k + 1) d e)
              (Σ u : Dart G, Flag (Next G d u) × Run G k u e)
              (runFintype G (k + 1) d e) inferInstance (Equiv.refl _)
          _ = _ := by rw [Fintype.card_sigma]; simp only [Fintype.card_prod]
      rw [hc]
      push_cast
      rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro u _
      rw [card_flag, ih]
      by_cases h : Next G d u <;> simp [matrix, h]
theorem card_run (G : PhysicalGraph) (k : ℕ) (d e : Dart G) :
    Fintype.card (Run G k d e) = ((matrix G : Matrix _ _ ℕ) ^ k) d e := by
  simpa using (card_run_cast (K := ℕ) G k d e)
def closedRunCount (G : PhysicalGraph) (k : ℕ) : ℕ :=
  ∑ d : Dart G, Fintype.card (Run G k d d)
theorem trace_pow_eq_closedRunCount {K : Type*} [Semiring K]
    (G : PhysicalGraph) (k : ℕ) :
    Matrix.trace ((matrix G : Matrix _ _ K) ^ k) = (closedRunCount G k : K) := by
  unfold Matrix.trace closedRunCount
  push_cast
  apply Finset.sum_congr rfl
  intro d _
  exact (card_run_cast (K := K) G k d d).symm
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
open scoped BigOperators
local instance runCountDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : PhysicalGraph)
def successors (d : Dart G) : Finset (Dart G) :=
  Finset.univ.filter (fun e => Next G d e)
@[simp] theorem mem_successors (d e : Dart G) : e ∈ successors G d ↔ Next G d e := by
  simp [successors]
theorem successors_card (d : Dart G) :
    (successors G d).card = G.degree (head G d) - 1 := by
  have hr := step_eq_sum_next (K := ℤ) G (fun _ => 1) d
  have hc : (∑ e : Dart G, if Next G d e then (1 : ℤ) else 0) =
      ((successors G d).card : ℤ) := by
    simpa [successors] using
      (Finset.sum_boole (fun e : Dart G => Next G d e) Finset.univ :
        (∑ e ∈ Finset.univ, if Next G d e then (1 : ℤ) else 0) = _)
  rw [hc] at hr
  simp only [step, outgoing_one] at hr
  have hle : 1 ≤ G.degree (head G d) := by omega
  exact_mod_cast (show ((successors G d).card : ℤ) =
      ((G.degree (head G d) - 1 : ℕ) : ℤ) by
    rw [Nat.cast_sub hle]
    simpa using hr.symm)
abbrev AllRuns (k : ℕ) := Σ d : Dart G, Σ e : Dart G, Run G k d e
def endpoints (k : ℕ) (p : AllRuns G k) : G.Vertex × G.Vertex :=
  (tail G p.1, head G p.2.1)
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
local instance runGeometryDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : PhysicalGraph)
theorem dart_eq_of_endpoints {d e : Dart G}
    (ht : tail G d = tail G e) (hh : head G d = head G e) : d = e := by
  rcases d with ⟨i, b⟩
  rcases e with ⟨j, c⟩
  cases b <;> cases c
  · simp only [tail, head, Bool.false_eq_true, if_false] at ht hh
    have he : i = j := G.simple i j (Or.inl ⟨hh, ht⟩)
    subst j
    rfl
  · simp only [tail, head, Bool.false_eq_true, if_false, if_true] at ht hh
    have he : i = j := G.simple i j (Or.inr ⟨hh, ht⟩)
    subst j
    exact False.elim (G.noLoops i hh)
  · simp only [tail, head, Bool.false_eq_true, if_false, if_true] at ht hh
    have he : i = j := G.simple i j (Or.inr ⟨ht, hh⟩)
    subst j
    exact False.elim (G.noLoops i ht)
  · simp only [tail, head, if_true] at ht hh
    have he : i = j := G.simple i j (Or.inl ⟨ht, hh⟩)
    subst j
    rfl
theorem dart_adj (d : Dart G) : G.toSimpleGraph.Adj (tail G d) (head G d) := by
  rcases d with ⟨e, b⟩
  cases b
  · exact ⟨e, one_ne_zero, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨e, one_ne_zero, Or.inl ⟨rfl, rfl⟩⟩
theorem next_no_return {d e : Dart G} (h : Next G d e) : head G e ≠ tail G d := by
  intro he
  apply h.2
  apply dart_eq_of_endpoints G
  · simpa using h.1.symm
  · simpa using he
private theorem exists_dart_of_adj {u v : G.Vertex} (h : G.toSimpleGraph.Adj u v) :
    ∃ d : Dart G, tail G d = u ∧ head G d = v := by
  rcases h with ⟨e, _, h | h⟩
  · exact ⟨(e, true), h⟩
  · exact ⟨(e, false), h.2, h.1⟩
def dartOfAdj {u v : G.Vertex} (h : G.toSimpleGraph.Adj u v) : Dart G :=
  Classical.choose (exists_dart_of_adj G h)
@[simp] theorem tail_dartOfAdj {u v : G.Vertex} (h : G.toSimpleGraph.Adj u v) :
    tail G (dartOfAdj G h) = u := (Classical.choose_spec (exists_dart_of_adj G h)).1
@[simp] theorem head_dartOfAdj {u v : G.Vertex} (h : G.toSimpleGraph.Adj u v) :
    head G (dartOfAdj G h) = v := (Classical.choose_spec (exists_dart_of_adj G h)).2
@[simp] theorem dartOfAdj_dart_adj (d : Dart G) : dartOfAdj G (dart_adj G d) = d :=
  dart_eq_of_endpoints G (tail_dartOfAdj G _) (head_dartOfAdj G _)
def walkDarts : {u v : G.Vertex} → G.toSimpleGraph.Walk u v → List (Dart G)
  | _, _, .nil => []
  | _, _, .cons h p => dartOfAdj G h :: walkDarts p
@[simp] theorem walkDarts_copy {u v u' v' : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) (hu : u = u') (hv : v = v') :
    walkDarts G (p.copy hu hv) = walkDarts G p := by
  subst u'
  subst v'
  rfl
def runDarts : (k : ℕ) → {d e : Dart G} → Run G k d e → List (Dart G)
  | 0, d, _, _ => [d]
  | k + 1, d, _, r => d :: runDarts k r.2.2
def runWalk : (k : ℕ) → {d e : Dart G} → Run G k d e →
    G.toSimpleGraph.Walk (tail G d) (head G e)
  | 0, d, _, r =>
      (SimpleGraph.Walk.cons (dart_adj G d) SimpleGraph.Walk.nil).copy rfl
        (congrArg (head G) r.2)
  | k + 1, d, _, r =>
      .cons (dart_adj G d)
        ((runWalk k r.2.2).copy r.2.1.2.1.symm rfl)
@[simp] theorem runWalk_length (k : ℕ) {d e : Dart G} (r : Run G k d e) :
    (runWalk G k r).length = k + 1 := by
  induction k generalizing d e with
  | zero => simp [runWalk]
  | succ k ih => simp [runWalk, ih, Nat.add_assoc]
@[simp] theorem runWalk_snd (k : ℕ) {d e : Dart G} (r : Run G k d e) :
    (runWalk G k r).snd = head G d := by
  cases k with
  | zero =>
      have h : d = e := r.2
      subst e
      rfl
  | succ k =>
      rcases r with ⟨u, h, r⟩
      change (SimpleGraph.Walk.cons (dart_adj G d)
        ((runWalk G k r).copy h.2.1.symm rfl)).snd = head G d
      exact SimpleGraph.Walk.snd_cons _ _
theorem runWalk_reduced (k : ℕ) {d e : Dart G} (r : Run G k d e) :
    ShortWalks.Reduced (runWalk G k r) := by
  induction k generalizing d e with
  | zero =>
      have h : d = e := r.2
      subst e
      simp [runWalk, ShortWalks.Reduced]
  | succ k ih =>
      rcases r with ⟨u, h, r⟩
      change ShortWalks.Reduced (.cons (dart_adj G d)
        ((runWalk G k r).copy h.2.1.symm rfl))
      refine ⟨(ShortWalks.reduced_copy _ _ _).2 (ih r), ?_⟩
      intro _
      change ¬((runWalk G k r).copy h.2.1.symm rfl).snd = tail G d
      rw [ShortWalks.snd_copy, runWalk_snd]
      exact next_no_return G h.2
@[simp] theorem walkDarts_runWalk (k : ℕ) {d e : Dart G} (r : Run G k d e) :
    walkDarts G (runWalk G k r) = runDarts G k r := by
  induction k generalizing d e with
  | zero =>
      have h : d = e := r.2
      subst e
      simp [runWalk, walkDarts, runDarts]
  | succ k ih =>
      rcases r with ⟨u, h, r⟩
      change dartOfAdj G (dart_adj G d) ::
        walkDarts G ((runWalk G k r).copy h.2.1.symm rfl) =
        d :: runDarts G k r
      rw [dartOfAdj_dart_adj, walkDarts_copy, ih]
theorem allRuns_darts_injective (k : ℕ) :
    Function.Injective (fun p : AllRuns G k => runDarts G k p.2.2) := by
  induction k with
  | zero =>
      rintro ⟨d, e, r⟩ ⟨u, v, s⟩ heq
      have hre : d = e := r.2
      have hsv : u = v := s.2
      subst e
      subst v
      have hdu : d = u := by simpa [runDarts] using heq
      subst u
      have hrs : r = s := by
        apply Subtype.ext
        exact Subsingleton.elim _ _
      cases hrs
      rfl
  | succ k ih =>
      rintro ⟨d, e, ⟨u, h, r⟩⟩ ⟨d', e', ⟨u', h', r'⟩⟩ heq
      have hh := List.cons.inj heq
      have hd : d = d' := hh.1
      subst d'
      have hs : (⟨u, e, r⟩ : AllRuns G k) = ⟨u', e', r'⟩ := ih hh.2
      cases hs
      have hh : h = h' := by
        apply Subtype.ext
        exact Subsingleton.elim _ _
      cases hh
      rfl
theorem endpoints_injective_of_girth (D k : ℕ)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * (k + 1) ≤ D) :
    Function.Injective (endpoints G k) := by
  intro p q he
  have ht : tail G p.1 = tail G q.1 := congrArg Prod.fst he
  have hh : head G p.2.1 = head G q.2.1 := congrArg Prod.snd he
  let wp := runWalk G k p.2.2
  let wq := (runWalk G k q.2.2).copy ht.symm hh.symm
  have hp : ShortWalks.Reduced wp := runWalk_reduced G k p.2.2
  have hq : ShortWalks.Reduced wq :=
    (ShortWalks.reduced_copy _ _ _).2 (runWalk_reduced G k q.2.2)
  have hl : wp.length + wq.length ≤ D := by
    simpa [wp, wq, two_mul] using hshort
  have hw : wp = wq := ShortWalks.reduced_walk_unique_of_girth D hg wp wq hp hq hl
  have hd := congrArg (fun w => walkDarts G w) hw
  apply allRuns_darts_injective G k
  simpa only [wp, wq, walkDarts_copy, walkDarts_runWalk] using hd
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Proof.WalkPrefix
open Erdos1016.Nonbacktracking
variable (G : PhysicalGraph)
abbrev StartingRuns (k : ℕ) (v : G.Vertex) :=
  Σ d : {d : Dart G // tail G d = v}, Σ e : Dart G, Run G k d.1 e
abbrev EndpointRuns (k : ℕ) (u v : G.Vertex) :=
  {p : AllRuns G k // endpoints G k p = (u, v)}
def dropFirstRun : ∀ {s : ℕ}, 0 < s → {d e : Dart G} →
    Run G s d e → AllRuns G (s - 1)
  | _ + 1, _, _, e, ⟨u, _, rest⟩ => ⟨u, e, rest⟩
theorem dropFirstRun_eq_of_same_boundary_and_endpoint (s D : ℕ)
    (hs : 0 < s) (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * s ≤ D) {d e₁ e₂ : Dart G}
    (r₁ : Run G s d e₁) (r₂ : Run G s d e₂)
    (hend : head G e₁ = head G e₂) :
    dropFirstRun G hs r₁ = dropFirstRun G hs r₂ := by
  cases s with
  | zero => omega
  | succ k =>
      rcases r₁ with ⟨u₁, hu₁, r₁'⟩
      rcases r₂ with ⟨u₂, hu₂, r₂'⟩
      let p₁ : AllRuns G k := ⟨u₁, e₁, r₁'⟩
      let p₂ : AllRuns G k := ⟨u₂, e₂, r₂'⟩
      have he : endpoints G k p₁ = endpoints G k p₂ := by
        apply Prod.ext
        · exact hu₁.2.1.symm.trans hu₂.2.1
        · exact hend
      have hshort' : 2 * (k + 1) ≤ D := by simpa using hshort
      exact (endpoints_injective_of_girth G D k hg hshort') he
theorem eq_of_dropFirstRun_eq {s : ℕ} (hs : 0 < s) {d e₁ e₂ : Dart G}
    (r₁ : Run G s d e₁) (r₂ : Run G s d e₂)
    (h : dropFirstRun G hs r₁ = dropFirstRun G hs r₂) :
    ∃ he : e₁ = e₂, he ▸ r₁ = r₂ := by
  cases s with
  | zero => omega
  | succ k =>
      rcases r₁ with ⟨u₁, hu₁, r₁'⟩
      rcases r₂ with ⟨u₂, hu₂, r₂'⟩
      simp [dropFirstRun] at h
      rcases h with ⟨hu, htail⟩
      subst u₂
      cases htail
      have hflag : hu₁ = hu₂ := by
        apply Subtype.ext
        exact Subsingleton.elim _ _
      subst hu₂
      exact ⟨rfl, rfl⟩
def splitRun : ∀ {j k : ℕ}, j ≤ k → {d e : Dart G} → Run G k d e →
    Σ f : Dart G, Run G j d f × Run G (k - j) f e
  | 0, k, _, d, e, r => ⟨d, ⟨⟨(), rfl⟩, r⟩⟩
  | j + 1, 0, h, d, e, r => by
      omega
  | j + 1, k + 1, h, d, e, r => by
      rcases r with ⟨u, hu, rest⟩
      let pieces := splitRun (Nat.le_of_succ_le_succ h) rest
      refine ⟨pieces.1, ⟨⟨u, ⟨hu, pieces.2.1⟩⟩, ?_⟩⟩
      simpa using pieces.2.2
termination_by j _ _ _ _ _ => j
theorem card_starting_darts (v : G.Vertex) :
    Fintype.card {d : Dart G // tail G d = v} = G.degree v := by
  have hout := outgoing_one (K := ℤ) G v
  unfold outgoing at hout
  have hcard :
      (Fintype.card {d : Dart G // tail G d = v} : ℤ) =
        ∑ d : Dart G, if tail G d = v then 1 else 0 := by
    rw [Fintype.card_subtype]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    simp
  exact_mod_cast hcard.trans hout
theorem runCount_le_of_max_degree (hmax : ∀ v, G.degree v ≤ 3)
    (k : ℕ) (d : Dart G) :
    (∑ e : Dart G, Fintype.card (Run G k d e)) ≤ 2 ^ k := by
  induction k generalizing d with
  | zero =>
      simp_rw [card_run]
      simp [pow_zero, Matrix.one_apply]
  | succ k ih =>
      have hrec : (∑ e : Dart G, Fintype.card (Run G (k + 1) d e)) =
          ∑ j ∈ successors G d, ∑ e : Dart G, Fintype.card (Run G k j e) := by
        simp_rw [card_run, pow_succ', Matrix.mul_apply]
        rw [Finset.sum_comm]
        simp [matrix, successors, Finset.sum_filter, ite_mul]
      rw [hrec]
      calc
        _ ≤ ∑ _j ∈ successors G d, 2 ^ k := by
          apply Finset.sum_le_sum
          intro j hj
          exact ih j
        _ = (successors G d).card * 2 ^ k := by simp
        _ ≤ 2 * 2 ^ k := by
          apply Nat.mul_le_mul_right
          rw [successors_card]
          have h := hmax (head G d)
          omega
        _ = 2 ^ (k + 1) := by rw [pow_succ]; ring
theorem startingRuns_card_le_of_max_degree (hmax : ∀ v, G.degree v ≤ 3)
    (k : ℕ) (v : G.Vertex) :
    Fintype.card (StartingRuns G k v) ≤ 3 * 2 ^ k := by
  simp only [StartingRuns, Fintype.card_sigma]
  calc
    _ ≤ ∑ _d : {d : Dart G // tail G d = v}, 2 ^ k := by
      apply Finset.sum_le_sum
      intro d hd
      exact runCount_le_of_max_degree G hmax k d.1
    _ = Fintype.card {d : Dart G // tail G d = v} * 2 ^ k := by simp
    _ = G.degree v * 2 ^ k := by rw [card_starting_darts]
    _ ≤ 3 * 2 ^ k := Nat.mul_le_mul_right _ (hmax v)
def fixedEndpointPrefix {j k : ℕ} (hjk : j ≤ k) (u v : G.Vertex)
    (p : EndpointRuns G k u v) : StartingRuns G j u := by
  let z := splitRun G hjk p.1.2.2
  exact ⟨⟨p.1.1, by simpa [endpoints] using congrArg Prod.fst p.2⟩,
    ⟨z.1, z.2.1⟩⟩
end Erdos1016.Proof.WalkPrefix
end
end
section
noncomputable section
namespace Erdos1016.Proof.CollisionSliceInstantiation
open Erdos1016.Nonbacktracking
open Erdos1016.Proof.WalkPrefix
variable (G : PhysicalGraph)
private theorem runDarts_head {k : ℕ} {d e : Dart G}
    (r : Run G k d e) :
    runDarts G k r = d :: (runDarts G k r).tail := by
  cases k <;> simp [runDarts]
private theorem runDarts_cast {m n : ℕ} (hmn : m = n) {d e : Dart G}
    (r : Run G m d e) : runDarts G n (hmn ▸ r) = runDarts G m r := by
  cases hmn
  rfl
private theorem run_transport_eq {m n : ℕ} (hmn : n = m) {d e : Dart G}
    (r : Run G m d e) :
    Eq.mpr (congrArg (fun t => Run G t d e) hmn) r = hmn.symm ▸ r := by
  cases hmn
  rfl
theorem continuation_eq_of_boundary_and_endpoint (s D : ℕ)
    (hs : 0 < s)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hshort : 2 * s ≤ D)
    {d e₁ e₂ : Dart G}
    (r₁ : Run G s d e₁) (r₂ : Run G s d e₂)
    (hend : head G e₁ = head G e₂) :
    ∃ he : e₁ = e₂, he ▸ r₁ = r₂ := by
  apply eq_of_dropFirstRun_eq G hs r₁ r₂
  exact dropFirstRun_eq_of_same_boundary_and_endpoint G s D hs hg hshort r₁ r₂ hend
theorem runDarts_splitRun : ∀ {j k : ℕ} (hjk : j ≤ k) {d e : Dart G}
    (r : Run G k d e),
    let z := splitRun G hjk r
    runDarts G k r = runDarts G j z.2.1 ++ (runDarts G (k - j) z.2.2).tail := by
  intro j
  induction j with
  | zero =>
      intro k hjk d e r
      rw [splitRun.eq_1 G k d e r hjk]
      simp only [Nat.sub_zero, runDarts]
      rw [runDarts_head G r]
      simp
  | succ j ih =>
      intro k hjk d e r
      cases k with
      | zero => omega
      | succ k =>
          rcases r with ⟨u, hu, rest⟩
          rw [splitRun.eq_3 G d e j k hjk ⟨u, hu, rest⟩]
          let pieces := splitRun G (Nat.le_of_succ_le_succ hjk) rest
          have hp := ih (k := k) (Nat.le_of_succ_le_succ hjk) rest
          have hsub : k + 1 - (j + 1) = k - j :=
            Nat.succ_sub_succ_eq_sub k j
          simp only [runDarts]
          apply congrArg (fun xs => d :: xs)
          have hRun : Run G (k + 1 - (j + 1)) pieces.1 e =
              Run G (k - j) pieces.1 e :=
            congrArg (fun q => Run G q pieces.1 e) hsub
          have hproof := run_transport_eq G hsub pieces.2.2
          rw [hproof]
          have hcast := runDarts_cast G hsub.symm pieces.2.2
          convert hp using 1
          exact congrArg (fun xs => runDarts G j pieces.2.1 ++ xs.tail) hcast
end Erdos1016.Proof.CollisionSliceInstantiation
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
abbrev RootedSimpleCycle (G : PhysicalGraph) (ℓ : ℕ) :=
  {p : Σ a : G.Vertex, G.toSimpleGraph.Walk a a //
    p.2.IsCycle ∧ p.2.length = ℓ}
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
variable {G : PhysicalGraph} {u v : G.Vertex}
local instance finiteProofDecidable (p : Prop) : Decidable p := Classical.propDecidable p
def run_append_step : ∀ (k : ℕ) {d e f : Dart G},
    Run G k d e → Next G e f → Run G (k + 1) d f := by
  intro k
  induction k with
  | zero =>
      intro d e f r h
      have he : d = e := r.2
      subst e
      exact ⟨f, ⟨(), h⟩, ⟨(), rfl⟩⟩
  | succ k ih =>
      intro d e f r h
      rcases r with ⟨a, ha, r⟩
      exact ⟨a, ha, ih r h⟩
theorem run_append_step_darts : ∀ (k : ℕ) {d e f : Dart G}
    (r : Run G k d e) (h : Next G e f),
    runDarts G (k + 1) (run_append_step k r h) = runDarts G k r ++ [f] := by
  intro k
  induction k with
  | zero =>
      intro d e f r h
      have he : d = e := r.2
      subst e
      simp [run_append_step, runDarts]
  | succ k ih =>
      intro d e f r h
      rcases r with ⟨u, hu, r⟩
      have hs : run_append_step (k + 1) (⟨u, hu, r⟩ : Run G (k + 1) d e) h =
          ⟨u, hu, run_append_step k r h⟩ := rfl
      rw [hs]
      change d :: runDarts G (k + 1) (run_append_step k r h) =
        d :: (runDarts G k r ++ [f])
      rw [ih r h]
theorem runDarts_cast {m n : ℕ} (h : m = n) {d e : Dart G}
    (r : Run G m d e) : runDarts G n (h ▸ r) = runDarts G m r := by
  cases h
  rfl
theorem path_has_dart_run : ∀ {a b : G.Vertex} (p : G.toSimpleGraph.Walk a b),
      p.IsPath → 0 < p.length →
      ∃ d e : Dart G, tail G d = a ∧ head G d = p.snd ∧
        tail G e = p.penultimate ∧ head G e = b ∧
        ∃ r : Run G (p.length - 1) d e,
          runDarts G (p.length - 1) r = walkDarts G p := by
  intro a b p
  induction p with
  | nil =>
      intro hp hl
      simp at hl
  | @cons a b c hab q ih =>
      intro hp hl
      change (SimpleGraph.Walk.cons hab q).IsPath at hp
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons] at hp
      rcases List.nodup_cons.mp hp with ⟨haq, hqnodup⟩
      let d := dartOfAdj G hab
      have htail : tail G d = a := tail_dartOfAdj G hab
      have hhead : head G d = b := head_dartOfAdj G hab
      cases q with
      | nil =>
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hl ⊢
          refine ⟨d, d, htail, ?_, ?_, hhead, ?_⟩
          · simpa using hhead
          · exact htail
          · refine ⟨⟨(), rfl⟩, ?_⟩
            simp [runDarts, walkDarts, d]
      | @cons b c z hbc r =>
          have hqpath : (SimpleGraph.Walk.cons hbc r).IsPath :=
            SimpleGraph.Walk.IsPath.mk' hqnodup
          have hqpos : 0 < (SimpleGraph.Walk.cons hbc r).length := by simp
          obtain ⟨e, f, htailE, hheadE, htailF, hheadF, rr, hrr⟩ := ih hqpath hqpos
          have hnoreturn : head G e ≠ a := by
            intro h
            apply haq
            have hmem : s(b, c) ∈ (SimpleGraph.Walk.cons hbc r).edges := by
              simp [SimpleGraph.Walk.edges]
            have hcq := SimpleGraph.Walk.snd_mem_support_of_mem_edges
              (SimpleGraph.Walk.cons hbc r) hmem
            have hce : c = a := by
              simpa [SimpleGraph.Walk.snd] using hheadE.symm.trans h
            exact hce ▸ hcq
          have hnext : Next G d e := by
            refine ⟨?_, ?_⟩
            · rw [hhead, htailE]
            · intro hrev
              apply hnoreturn
              rw [hrev, head_reverse, htail]
          have hlen : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc r)).length - 1 =
              (SimpleGraph.Walk.cons hbc r).length := by simp
          have hqidx : (SimpleGraph.Walk.cons hbc r).length - 1 = r.length := by simp
          let rr' : Run G r.length e f := hqidx ▸ rr
          have hrr' : runDarts G r.length rr' = walkDarts G (SimpleGraph.Walk.cons hbc r) := by
            simpa [rr', hqidx] using hrr
          let rrnew : Run G (r.length + 1) d f := ⟨e, ⟨(), hnext⟩, rr'⟩
          have hlist : runDarts G (r.length + 1) rrnew =
              walkDarts G (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc r)) := by
            simp [rrnew, runDarts, walkDarts, d, hrr']
          refine ⟨d, f, htail, ?_, ?_, hheadF, ?_⟩
          · simpa using hhead
          · simpa [SimpleGraph.Walk.penultimate] using htailF
          rw [hlen]
          exact ⟨rrnew, hlist⟩
theorem cycle_has_closed_run {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) : ∃ d : Dart G, tail G d = a ∧ head G d = p.snd ∧
      ∃ r : Run G p.length d d, runDarts G p.length r = walkDarts G p ++ [d] := by
  cases p with
  | nil => exact False.elim (hp.not_nil (by simp))
  | @cons a b _ hab q =>
      let cyc : G.toSimpleGraph.Walk a a := SimpleGraph.Walk.cons hab q
      have hcycle := (SimpleGraph.Walk.cons_isCycle_iff q hab).1 hp
      rcases hcycle with ⟨hqpath, hnotedge⟩
      have hpos : 0 < q.length := by
        have := hp.three_le_length
        simp only [SimpleGraph.Walk.length_cons] at this
        omega
      obtain ⟨e, f, htailE, hheadE, htailF, hheadF, rr, hrr⟩ :=
        path_has_dart_run q hqpath hpos
      let d := dartOfAdj G hab
      have htailD : tail G d = a := tail_dartOfAdj G hab
      have hheadD : head G d = b := head_dartOfAdj G hab
      have hstep : Next G d e := by
        refine ⟨?_, ?_⟩
        · rw [hheadD, htailE]
        · intro hrev
          have hbad : q.snd = a := by
            calc
              q.snd = head G e := hheadE.symm
              _ = tail G d := by rw [hrev, head_reverse]
              _ = a := htailD
          apply hnotedge
          have hmem : s(b, q.snd) ∈ q.edges := by
            cases q with
            | nil => simp at hpos
            | cons h r => simp [SimpleGraph.Walk.edges]
          simpa [hbad, Sym2.eq_swap] using hmem
      let rlinear : Run G ((q.length - 1) + 1) d f := ⟨e, ⟨(), hstep⟩, rr⟩
      have hqidx : (q.length - 1) + 1 = q.length := Nat.sub_add_cancel (by omega)
      let rline : Run G q.length d f := hqidx ▸ rlinear
      have hline : runDarts G q.length rline = walkDarts G cyc := by
        have hlinear : runDarts G ((q.length - 1) + 1) rlinear =
            walkDarts G cyc := by
          simpa [cyc, rlinear, runDarts, walkDarts, d, hrr]
        calc
          runDarts G q.length rline = runDarts G ((q.length - 1) + 1) rlinear :=
            runDarts_cast hqidx rlinear
          _ = walkDarts G cyc := hlinear
      have htailF' : tail G f = cyc.penultimate := by
        have : cyc.penultimate = q.penultimate := by
          exact SimpleGraph.Walk.penultimate_cons_of_not_nil hab q (by
            intro hnil
            cases hnil
            simp at hpos)
        rw [this]
        exact htailF
      have hclose : Next G f d := by
        refine ⟨?_, ?_⟩
        · rw [hheadF, htailD]
        · intro hrev
          apply hp.snd_ne_penultimate
          calc
            cyc.snd = head G d := by simpa [cyc, SimpleGraph.Walk.snd] using hheadD.symm
            _ = head G (reverse G f) := by rw [hrev]
            _ = tail G f := head_reverse G f
            _ = cyc.penultimate := htailF'
      refine ⟨d, htailD, ?_, ?_⟩
      · simpa [cyc, SimpleGraph.Walk.snd] using hheadD
      have hcycidx : cyc.length - 1 = q.length := by simp [cyc]
      let rbase : Run G (cyc.length - 1) d f := hcycidx ▸ rline
      let rclosed := run_append_step (cyc.length - 1) rbase hclose
      have hcycpos : 1 ≤ cyc.length := by
        simpa [cyc] using Nat.succ_le_succ (Nat.zero_le q.length)
      have hclosedList : runDarts G ((cyc.length - 1) + 1) rclosed =
          walkDarts G cyc ++ [d] := by
        have hs := run_append_step_darts (cyc.length - 1) rbase hclose
        have hbaseList : runDarts G (cyc.length - 1) rbase = walkDarts G cyc := by
          calc
            runDarts G (cyc.length - 1) rbase = runDarts G q.length rline :=
              runDarts_cast hcycidx rline
            _ = walkDarts G cyc := hline
        rw [hbaseList] at hs
        exact hs
      refine ⟨?_, ?_⟩
      · exact Nat.sub_add_cancel hcycpos ▸ rclosed
      · simpa [Nat.sub_add_cancel hcycpos, cyc] using hclosedList
abbrev RootChoices {a : G.Vertex} (p : G.toSimpleGraph.Walk a a) :=
  {v : G.Vertex // v ∈ p.support.tail}
def rootedOrientedWalk {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (x : RootChoices p) (orientation : Bool) :
    G.toSimpleGraph.Walk x.1 x.1 :=
  let hroot : x.1 ∈ p.support := List.mem_of_mem_tail x.2
  let q := p.rotate x.1 hroot
  if orientation then q.reverse else q
theorem rootedOrientedWalk_cycle {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) (x : RootChoices p) (orientation : Bool) :
    (rootedOrientedWalk p x orientation).IsCycle := by
  dsimp [rootedOrientedWalk]
  split
  · exact (hp.rotate (List.mem_of_mem_tail x.2)).reverse
  · exact hp.rotate (List.mem_of_mem_tail x.2)
noncomputable def rootedCycleStartDart {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) (x : RootChoices p) (orientation : Bool) : Dart G :=
  Classical.choose (cycle_has_closed_run (rootedOrientedWalk p x orientation)
    (rootedOrientedWalk_cycle p hp x orientation))
theorem rootedCycleStartDart_tail {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) (x : RootChoices p) (orientation : Bool) :
    tail G (rootedCycleStartDart p hp x orientation) = x.1 :=
  (Classical.choose_spec (cycle_has_closed_run (rootedOrientedWalk p x orientation)
    (rootedOrientedWalk_cycle p hp x orientation))).1
theorem rootedCycleStartDart_head {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) (x : RootChoices p) (orientation : Bool) :
    head G (rootedCycleStartDart p hp x orientation) =
      (rootedOrientedWalk p x orientation).snd :=
  (Classical.choose_spec (cycle_has_closed_run (rootedOrientedWalk p x orientation)
    (rootedOrientedWalk_cycle p hp x orientation))).2.1
theorem rootedCycleStartDart_injective {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) :
    Function.Injective (fun z : RootChoices p × Bool =>
      rootedCycleStartDart p hp z.1 z.2) := by
  intro z w h
  obtain ⟨x, bx⟩ := z
  obtain ⟨y, b2⟩ := w
  have hv : x.1 = y.1 := by
    have ht := congrArg (tail G) h
    simpa only [rootedCycleStartDart_tail] using ht
  have hxy : x = y := Subtype.ext hv
  subst y
  cases bx <;> cases b2
  · rfl
  · have hh := congrArg (head G) h
    rw [rootedCycleStartDart_head, rootedCycleStartDart_head] at hh
    change (p.rotate x.1 (List.mem_of_mem_tail x.2)).snd =
      ((p.rotate x.1 (List.mem_of_mem_tail x.2)).reverse).snd at hh
    rw [SimpleGraph.Walk.snd_reverse] at hh
    exact False.elim ((hp.rotate (List.mem_of_mem_tail x.2)).snd_ne_penultimate hh)
  · have hh := congrArg (head G) h
    rw [rootedCycleStartDart_head, rootedCycleStartDart_head] at hh
    change ((p.rotate x.1 (List.mem_of_mem_tail x.2)).reverse).snd =
      (p.rotate x.1 (List.mem_of_mem_tail x.2)).snd at hh
    rw [SimpleGraph.Walk.snd_reverse] at hh
    exact False.elim ((hp.rotate (List.mem_of_mem_tail x.2)).snd_ne_penultimate hh.symm)
  · rfl
theorem length_rotate_walk {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (x : G.Vertex) (hx : x ∈ p.support) : (p.rotate x hx).length = p.length := by
  simp only [SimpleGraph.Walk.rotate, SimpleGraph.Walk.length_append]
  have hs := congrArg SimpleGraph.Walk.length (p.take_spec hx)
  rw [SimpleGraph.Walk.length_append] at hs
  omega
theorem rootedOrientedWalk_length {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (x : RootChoices p) (orientation : Bool) :
    (rootedOrientedWalk p x orientation).length = p.length := by
  cases orientation
  · exact length_rotate_walk p x.1 (List.mem_of_mem_tail x.2)
  · simp only [rootedOrientedWalk, Bool.false_eq_true, ↓reduceIte,
      SimpleGraph.Walk.length_reverse]
    exact length_rotate_walk p x.1 (List.mem_of_mem_tail x.2)
noncomputable def rootedCycleRun {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) (x : RootChoices p) (orientation : Bool) : AllRuns G p.length :=
  let q := rootedOrientedWalk p x orientation
  let hq := rootedOrientedWalk_cycle p hp x orientation
  let ex := cycle_has_closed_run q hq
  let d := Classical.choose ex
  let r : Run G q.length d d := Classical.choose (Classical.choose_spec ex).2.2
  let hlen : q.length = p.length := rootedOrientedWalk_length p x orientation
  ⟨d, d, hlen ▸ r⟩
theorem rootedCycleRun_darts {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) (x : RootChoices p) (orientation : Bool) :
    runDarts G p.length (rootedCycleRun p hp x orientation).2.2 =
      walkDarts G (rootedOrientedWalk p x orientation) ++
        [rootedCycleStartDart p hp x orientation] := by
  dsimp [rootedCycleRun]
  let q := rootedOrientedWalk p x orientation
  let hq := rootedOrientedWalk_cycle p hp x orientation
  let ex := cycle_has_closed_run q hq
  let d := Classical.choose ex
  let r : Run G q.length d d := Classical.choose (Classical.choose_spec ex).2.2
  have hrun := Classical.choose_spec (Classical.choose_spec ex).2.2
  have hlen : q.length = p.length := rootedOrientedWalk_length p x orientation
  change runDarts G p.length (hlen ▸ r) = walkDarts G q ++ [d]
  calc
    runDarts G p.length (hlen ▸ r) =
        runDarts G q.length r := runDarts_cast hlen _
    _ = walkDarts G q ++ [d] := hrun
theorem rotate_walkWord_eq (p : G.toSimpleGraph.Walk v v)
    (h : u ∈ p.support) : walkWord G (p.rotate u h) = walkWord G p := by
  funext e
  simp only [walkWord]
  have hp := (p.rotate_edges u h).perm
  simp [hp.mem_iff]
theorem physicalPair_dart (d : Dart G) :
    physicalPair G d.1 = s(tail G d, head G d) := by
  rcases d with ⟨e, b⟩
  cases b <;> simp [physicalPair, tail, head, Sym2.eq_swap]
theorem physicalPair_dartOfAdj {u v : G.Vertex}
    (h : G.toSimpleGraph.Adj u v) :
    physicalPair G (dartOfAdj G h).1 = s(u, v) := by
  rw [physicalPair_dart, tail_dartOfAdj, head_dartOfAdj]
theorem walkDarts_map_physicalPair {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) :
    (walkDarts G p).map (fun d => physicalPair G d.1) = p.edges := by
  induction p with
  | nil => rfl
  | @cons u v w h q ih =>
      simp [walkDarts, SimpleGraph.Walk.edges, physicalPair_dartOfAdj, ih]
theorem reverse_walkWord_eq (p : G.toSimpleGraph.Walk v v) :
    walkWord G p.reverse = walkWord G p := by
  funext e
  simp only [walkWord]
  have hp : p.reverse.edges.Perm p.edges := by
    rw [SimpleGraph.Walk.edges_reverse]
    exact List.reverse_perm p.edges
  simp [hp.mem_iff]
theorem rootedOrientedWalk_word_eq {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (x : RootChoices p) (orientation : Bool) :
    walkWord G (rootedOrientedWalk p x orientation) = walkWord G p := by
  cases orientation
  · exact rotate_walkWord_eq p (List.mem_of_mem_tail x.2)
  · change walkWord G ((p.rotate x.1 (List.mem_of_mem_tail x.2)).reverse) = walkWord G p
    rw [reverse_walkWord_eq]
    exact rotate_walkWord_eq p (List.mem_of_mem_tail x.2)
theorem card_rootChoices {a : G.Vertex} (p : G.toSimpleGraph.Walk a a)
    (hp : p.IsCycle) : Fintype.card (RootChoices p) = p.length := by
  let e : RootChoices p ≃ {v : G.Vertex // v ∈ p.support.tail.toFinset} := {
    toFun := fun x => ⟨x.1, List.mem_toFinset.2 x.2⟩
    invFun := fun x => ⟨x.1, List.mem_toFinset.1 x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  calc
    Fintype.card (RootChoices p) = Fintype.card {v : G.Vertex // v ∈ p.support.tail.toFinset} :=
      Fintype.card_congr e
    _ = p.support.tail.toFinset.card := by
      simpa only [Fintype.card_coe]
    _ = p.support.tail.length := List.toFinset_card_of_nodup hp.support_nodup
    _ = p.length := by simp [List.length_tail, SimpleGraph.Walk.length_support]
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Proof.RootedCyclePrefixes
open Erdos1016.Nonbacktracking
open Erdos1016.Proof.WalkPrefix
open Erdos1016.Proof.CollisionSliceInstantiation
variable (G : PhysicalGraph)
private theorem run_one_head_eq_tail {d e : Dart G} (r : Run G 1 d e) :
    head G d = tail G e := by
  rcases r with ⟨u, hu, rest⟩
  have he : u = e := rest.2
  subst e
  exact hu.2.1
private theorem runDarts_one_eq_pair {d e : Dart G} (r : Run G 1 d e) :
    runDarts G 1 r = [d, e] := by
  rcases r with ⟨u, hu, rest⟩
  have he : u = e := rest.2
  subst e
  simp [runDarts]
def rootedCycleEndpointPrefix {ell : ℕ} {v : G.Vertex}
    (c : RootedSimpleCycle G ell)
    (x : RootChoices c.1.2) (hx : x.1 = v) (orientation : Bool) :
    EndpointRuns G (ell - 1) v v := by
  let rr := rootedCycleRun c.1.2 c.2.1 x orientation
  let r : Run G ell rr.1 rr.1 :=
    Eq.ndrec (motive := fun k => Run G k rr.1 rr.1) rr.2.2 c.2.2
  let z := splitRun G (Nat.sub_le ell 1) r
  have hell : 1 ≤ ell := by
    have h := c.2.1.three_le_length
    omega
  have hsub : ell - (ell - 1) = 1 := by omega
  have htail : tail G rr.1 = v := by
    have heq : rr.1 = rootedCycleStartDart c.1.2 c.2.1 x orientation := by
      rfl
    calc
      tail G rr.1 = tail G (rootedCycleStartDart c.1.2 c.2.1 x orientation) :=
        congrArg (tail G) heq
      _ = x.1 := rootedCycleStartDart_tail c.1.2 c.2.1 x orientation
      _ = v := hx
  have hhead : head G z.1 = v := by
    have hlast : head G z.1 = tail G rr.1 := by
      apply run_one_head_eq_tail G
      simpa [hsub] using z.2.2
    exact hlast.trans htail
  refine ⟨⟨rr.1, z.1, z.2.1⟩, ?_⟩
  change (tail G rr.1, head G z.1) = (v, v)
  exact Prod.ext htail hhead
theorem rootedCycleEndpointPrefix_darts {ell : ℕ} {v : G.Vertex}
    (c : RootedSimpleCycle G ell)
    (x : RootChoices c.1.2) (hx : x.1 = v) (orientation : Bool) :
    runDarts G (ell - 1)
        (rootedCycleEndpointPrefix G c x hx orientation).1.2.2 =
      walkDarts G (rootedOrientedWalk c.1.2 x orientation) := by
  let rr := rootedCycleRun c.1.2 c.2.1 x orientation
  let r : Run G ell rr.1 rr.1 :=
    Eq.ndrec (motive := fun k => Run G k rr.1 rr.1) rr.2.2 c.2.2
  let z0 := splitRun G (Nat.sub_le ell 1) r
  have hell : 1 ≤ ell := by
    have h := c.2.1.three_le_length
    omega
  have hsub : ell - (ell - 1) = 1 := by omega
  let suffix : Run G 1 z0.1 rr.1 :=
    Eq.ndrec (motive := fun k => Run G k z0.1 rr.1) z0.2.2 hsub
  let z : (f : Dart G) × Run G (ell - 1) rr.1 f × Run G 1 f rr.1 :=
    ⟨z0.1, z0.2.1, suffix⟩
  have hsplit := runDarts_splitRun G (Nat.sub_le ell 1) r
  have htail : (runDarts G (ell - (ell - 1)) z0.2.2).tail = [rr.1] := by
    calc
      _ = (runDarts G 1 suffix).tail := by
        have hcast : runDarts G 1 suffix =
            runDarts G (ell - (ell - 1)) z0.2.2 := by
          simpa [suffix] using (runDarts_cast hsub z0.2.2)
        rw [← hcast]
      _ = [rr.1] := by
        rw [runDarts_one_eq_pair G suffix]
        simp
  have hclosed : runDarts G ell r =
      walkDarts G (rootedOrientedWalk c.1.2 x orientation) ++ [rr.1] := by
    have h0 := rootedCycleRun_darts c.1.2 c.2.1 x orientation
    have hd : rr.1 = rootedCycleStartDart c.1.2 c.2.1 x orientation := rfl
    calc
      runDarts G ell r =
          runDarts G c.1.2.length (rootedCycleRun c.1.2 c.2.1 x orientation).2.2 := by
            exact (runDarts_cast c.2.2 (rootedCycleRun c.1.2 c.2.1 x orientation).2.2)
      _ = walkDarts G (rootedOrientedWalk c.1.2 x orientation) ++ [rr.1] := by
        rw [h0, hd]
  have hprefix : runDarts G (ell - 1) z0.2.1 =
      walkDarts G (rootedOrientedWalk c.1.2 x orientation) := by
    have hsplit' : runDarts G ell r =
        runDarts G (ell - 1) z0.2.1 ++ [rr.1] := by
      simpa [z0, htail] using hsplit
    have happend := hsplit'.symm.trans hclosed
    exact List.append_cancel_right happend
  change runDarts G (ell - 1) z0.2.1 = _
  exact hprefix
end Erdos1016.Proof.RootedCyclePrefixes
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
open BoundaryDecay
variable (G : PhysicalGraph)
local instance cycleWordToWalkDecidable (p : Prop) : Decidable p := Classical.propDecidable p
theorem exists_cycle_walk_of_cycleWord (C : G.CycleWord) :
    ∃ u : G.Vertex, ∃ (p : G.toSimpleGraph.Walk u u) (hp : p.IsCycle),
      cycleWordOfWalk G p hp = C := by
  classical
  let U := G.usedVertices C.1
  let S := G.selectedGraph C.1
  let H := S.induce (↑U : Set G.Vertex)
  have hHconn : H.Connected := C.2.2.2.1
  have hneighbor_subset (v : U) : S.neighborSet v.1 ⊆ (↑U : Set G.Vertex) := by
    intro w hw
    rcases hw with ⟨e, he, h | h⟩
    · exact (mem_usedVertices C.1 w).2 ⟨e, he, Or.inr h.2⟩
    · exact (mem_usedVertices C.1 w).2 ⟨e, he, Or.inl h.1⟩
  have hneighbor_ncard (v : U) : (H.neighborSet v).ncard = 2 := by
    let e : H.neighborSet v ≃ S.neighborSet v.1 := {
      toFun := fun w => ⟨w.1.1, by
        change S.Adj v.1 w.1.1
        exact w.2⟩
      invFun := fun w => ⟨⟨w.1, hneighbor_subset v w.2⟩, by
        change S.Adj v.1 w.1
        exact w.2⟩
      left_inv := by intro w; apply Subtype.ext; rfl
      right_inv := by intro w; apply Subtype.ext; rfl }
    have hc : Fintype.card (H.neighborSet v) = Fintype.card (S.neighborSet v.1) :=
      Fintype.card_congr e
    calc
      (H.neighborSet v).ncard = Fintype.card (H.neighborSet v) := by
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      _ = Fintype.card (S.neighborSet v.1) := hc
      _ = (S.neighborSet v.1).ncard := by
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      _ = G.selectedDegree C.1 v.1 := (selectedDegree_eq_neighbor_ncard G C.1 v.1).symm
      _ = 2 := C.2.2.2.2 v.1 v.2
  have hcycles : H.IsCycles := by
    intro v hv
    exact hneighbor_ncard v
  obtain ⟨root, hreach⟩ := (SimpleGraph.connected_iff_exists_forall_reachable H).1 hHconn
  let c : H.ConnectedComponent := H.connectedComponentMk root
  have hcomp : root ∈ c.supp := by simp [c]
  have hall (w : U) : w ∈ c.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact SimpleGraph.ConnectedComponent.sound (hreach w).symm
  have hnonempty : (H.neighborSet root).Nonempty := by
    have hcard := hneighbor_ncard root
    exact (Set.ncard_pos (Set.toFinite _)).1 (by rw [hcard]; norm_num)
  obtain ⟨p, hp, hverts⟩ :=
    hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hcomp hnonempty
  let inc : H →g G.toSimpleGraph := {
    toFun := fun v => v.1
    map_rel' := by
      intro a b hab
      change S.Adj a.1 b.1 at hab
      rcases hab with ⟨e, he, h | h⟩
      · exact ⟨e, by simp, Or.inl h⟩
      · exact ⟨e, by simp, Or.inr h⟩ }
  let q := p.map inc
  have hq : q.IsCycle :=
    (SimpleGraph.Walk.map_isCycle_iff_of_injective Subtype.val_injective).2 hp
  have hpverts (x : U) : x ∈ p.toSubgraph.verts := by
    rw [hverts]
    exact hall x
  have hpAdj (x y : U) : p.toSubgraph.Adj x y ↔ H.Adj x y :=
    hp.adj_toSubgraph_iff_of_isCycles hcycles (hpverts x) y
  have hselected (e : G.Edge) :
      S.Adj (G.src e) (G.dst e) ↔ C.1 e ≠ 0 := by
    constructor
    · rintro ⟨f, hf, h | h⟩
      · have hef : f = e := G.simple f e (Or.inl ⟨h.1, h.2⟩)
        simpa [hef] using hf
      · have hef : f = e := G.simple f e (Or.inr h)
        simpa [hef] using hf
    · intro he
      exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
  have hword (e : G.Edge) :
      physicalPair G e ∈ q.edges ↔ C.1 e ≠ 0 := by
    constructor
    · intro hqedge
      have hqadj : q.toSubgraph.Adj (G.src e) (G.dst e) := by
        apply SimpleGraph.Subgraph.mem_edgeSet.1
        exact (q.mem_edges_toSubgraph).2 hqedge
      rw [SimpleGraph.Walk.toSubgraph_map] at hqadj
      rw [SimpleGraph.Subgraph.map_adj] at hqadj
      obtain ⟨x, y, hxy, hx, hy⟩ := hqadj
      have hxyS : S.Adj (G.src e) (G.dst e) := by
        have hxyH : H.Adj x y := (hpAdj x y).1 hxy
        change S.Adj x.1 y.1 at hxyH
        rw [← hx, ← hy]
        exact hxyH
      exact (hselected e).1 hxyS
    · intro he
      have hends : G.src e ∈ U ∧ G.dst e ∈ U := by
        constructor
        · exact (mem_usedVertices C.1 (G.src e)).2 ⟨e, he, Or.inl rfl⟩
        · exact (mem_usedVertices C.1 (G.dst e)).2 ⟨e, he, Or.inr rfl⟩
      have hH : H.Adj ⟨G.src e, hends.1⟩ ⟨G.dst e, hends.2⟩ :=
        (hselected e).2 he
      have hP := (hpAdj ⟨G.src e, hends.1⟩ ⟨G.dst e, hends.2⟩).2 hH
      have hmap : (p.toSubgraph.map inc).Adj (G.src e) (G.dst e) := by
        rw [SimpleGraph.Subgraph.map_adj]
        exact ⟨⟨G.src e, hends.1⟩, ⟨G.dst e, hends.2⟩, hP, rfl, rfl⟩
      have hqedge : physicalPair G e ∈ q.toSubgraph.edgeSet := by
        change s(G.src e, G.dst e) ∈ q.toSubgraph.edgeSet
        rw [SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Walk.toSubgraph_map]
        exact hmap
      exact (q.mem_edges_toSubgraph).mp hqedge
  have hword_eq : walkWord G q = C.1 := by
    funext e
    have hbin (x : F₂) : x = 0 ∨ x = 1 := by
      exact (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x
    by_cases he : C.1 e ≠ 0
    · have hqedge := (hword e).2 he
      have hv : C.1 e = 1 := by
        rcases hbin (C.1 e) with hz | hone
        · exact False.elim (he (by rw [hz]))
        · exact hone
      simp [walkWord, hqedge, hv]
    · have hqedge : physicalPair G e ∉ q.edges := fun hh =>
        he ((hword e).1 hh)
      have hv : C.1 e = 0 := by
        exact not_ne_iff.mp he
      simp [walkWord, hqedge, hv]
  have hcycleWord : cycleWordOfWalk G q hq = C := Subtype.ext hword_eq
  exact ⟨root.1, q, hq, hcycleWord⟩
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Nonbacktracking
open BoundaryDecay
local instance cycleWordRunLowerBoundDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p
abbrev CycleWordsAtLength (G : PhysicalGraph) (ℓ : ℕ) :=
  {C : G.CycleWord // BoundaryDecay.Cycle.length C = ℓ}
private theorem exists_cycleWord_representation {G : PhysicalGraph} {ℓ : ℕ}
    (C : CycleWordsAtLength G ℓ) :
    ∃ y : Σ a : G.Vertex, G.toSimpleGraph.Walk a a,
      ∃ hp : y.2.IsCycle, cycleWordOfWalk G y.2 hp = C.1 := by
  obtain ⟨u, p, hp, hword⟩ := exists_cycle_walk_of_cycleWord G C.1
  exact ⟨⟨u, p⟩, hp, hword⟩
private noncomputable def chosenCycleRepresentation {G : PhysicalGraph} {ℓ : ℕ}
    (C : CycleWordsAtLength G ℓ) :
    Σ a : G.Vertex, G.toSimpleGraph.Walk a a :=
  Classical.choose (exists_cycleWord_representation C)
private noncomputable def chosenCycleProof {G : PhysicalGraph} {ℓ : ℕ}
    (C : CycleWordsAtLength G ℓ) : (chosenCycleRepresentation C).2.IsCycle :=
  Classical.choose (Classical.choose_spec (exists_cycleWord_representation C))
private theorem chosenCycleWord_eq {G : PhysicalGraph} {ℓ : ℕ}
    (C : CycleWordsAtLength G ℓ) :
    cycleWordOfWalk G (chosenCycleRepresentation C).2 (chosenCycleProof C) = C.1 :=
  Classical.choose_spec (Classical.choose_spec (exists_cycleWord_representation C))
noncomputable def chosenRootedSimpleCycle {G : PhysicalGraph} {ℓ : ℕ}
    (C : CycleWordsAtLength G ℓ) : RootedSimpleCycle G ℓ := by
  let y := chosenCycleRepresentation C
  let hp := chosenCycleProof C
  have hword := chosenCycleWord_eq C
  have hlen : y.2.length = ℓ := by
    calc
      y.2.length = BoundaryDecay.Cycle.length (cycleWordOfWalk G y.2 hp) :=
        (cycleWordOfWalk_length G y.2 hp).symm
      _ = BoundaryDecay.Cycle.length C.1 := congrArg BoundaryDecay.Cycle.length hword
      _ = ℓ := C.2
  exact ⟨y, hp, hlen⟩
theorem chosenRootedSimpleCycle_word {G : PhysicalGraph} {ℓ : ℕ}
    (C : CycleWordsAtLength G ℓ) :
    cycleWordOfWalk G (chosenRootedSimpleCycle C).1.2
      (chosenRootedSimpleCycle C).2.1 = C.1 := by
  simpa [chosenRootedSimpleCycle, chosenCycleRepresentation, chosenCycleProof] using
    chosenCycleWord_eq C
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
namespace Erdos1016.Proof.CycleRootChoice
open Erdos1016.Nonbacktracking
variable (G : PhysicalGraph)
theorem supportTail_of_cycle {a : G.Vertex}
    (p : G.toSimpleGraph.Walk a a) (hp : p.IsCycle)
    (v : G.Vertex) (hv : v ∈ p.support) : v ∈ p.support.tail := by
  cases p with
  | nil => exact False.elim (hp.not_nil (by simp))
  | cons h t =>
      have hv' : v ∈ a :: t.support := by
        simpa [SimpleGraph.Walk.support_cons] using hv
      rcases List.mem_cons.mp hv' with heq | htail
      · subst v
        exact t.end_mem_support
      · exact htail
theorem exists_rootChoice_at_vertex {ell : ℕ} {v : G.Vertex}
    (C : CycleWordsAtLength G ell)
    (hC : v ∈ BoundaryDecay.Cycle.vertices C.1) :
    ∃ x : RootChoices (chosenRootedSimpleCycle C).1.2, x.1 = v := by
  let p := (chosenRootedSimpleCycle C).1.2
  let hp := (chosenRootedSimpleCycle C).2.1
  have hvword : v ∈ G.usedVertices (walkWord G p) := by
    have hword : walkWord G p = C.1.1 := by
      exact congrArg Subtype.val (chosenRootedSimpleCycle_word C)
    change v ∈ G.usedVertices C.1.1 at hC
    rw [hword]
    exact hC
  have hsupport : v ∈ p.support :=
    (used_walkWord_iff G p hp v).1 hvword
  exact ⟨⟨v, supportTail_of_cycle G p hp v hsupport⟩, rfl⟩
end Erdos1016.Proof.CycleRootChoice
end
end
set_option maxHeartbeats 600000 in
section
noncomputable section
namespace Erdos1016.Proof.FixedLengthVertexMass
open Erdos1016.Nonbacktracking
open Erdos1016.Proof.WalkPrefix
open Erdos1016.Proof.CycleRootChoice
open Erdos1016.Proof.RootedCyclePrefixes
variable (G : PhysicalGraph)
noncomputable def cyclesAtVertex (ell : ℕ) (v : G.Vertex) :
    Finset (CycleWordsAtLength G ell) := by
  classical
  exact Finset.univ.filter fun C =>
    v ∈ BoundaryDecay.Cycle.vertices C.1
noncomputable def selectRootAtVertex (ell : ℕ) (v : G.Vertex)
    (C : {C : CycleWordsAtLength G ell // C ∈ cyclesAtVertex G ell v}) :
    RootChoices (chosenRootedSimpleCycle C.1).1.2 :=
  Classical.choose (exists_rootChoice_at_vertex G C.1
    ((Finset.mem_filter.mp C.2).2))
theorem selectRootAtVertex_spec (ell : ℕ) (v : G.Vertex)
    (C : {C : CycleWordsAtLength G ell // C ∈ cyclesAtVertex G ell v}) :
    (selectRootAtVertex G ell v C).1 = v :=
  Classical.choose_spec (exists_rootChoice_at_vertex G C.1
    ((Finset.mem_filter.mp C.2).2))
noncomputable def encodeCyclePrefixAtVertex (ell : ℕ) (v : G.Vertex)
    (C : {C : CycleWordsAtLength G ell // C ∈ cyclesAtVertex G ell v})
    (orientation : Bool) : EndpointRuns G (ell - 1) v v :=
  rootedCycleEndpointPrefix G (chosenRootedSimpleCycle C.1)
    (selectRootAtVertex G ell v C) (selectRootAtVertex_spec G ell v C) orientation
theorem encodeCyclePrefixAtVertex_injective (ell : ℕ) (v : G.Vertex) :
    Function.Injective (fun z :
      {C : CycleWordsAtLength G ell // C ∈ cyclesAtVertex G ell v} × Bool =>
        encodeCyclePrefixAtVertex G ell v z.1 z.2) := by
  classical
  intro z w h
  rcases z with ⟨⟨C, hC⟩, orientationC⟩
  rcases w with ⟨⟨D, hD⟩, orientationD⟩
  let xC := selectRootAtVertex G ell v ⟨C, hC⟩
  let xD := selectRootAtVertex G ell v ⟨D, hD⟩
  have hxC : xC.1 = v := selectRootAtVertex_spec G ell v ⟨C, hC⟩
  have hxD : xD.1 = v := selectRootAtVertex_spec G ell v ⟨D, hD⟩
  let cC := chosenRootedSimpleCycle C
  let cD := chosenRootedSimpleCycle D
  let qC := rootedOrientedWalk cC.1.2 xC orientationC
  let qD := rootedOrientedWalk cD.1.2 xD orientationD
  have hprefix :
      rootedCycleEndpointPrefix G cC xC hxC orientationC =
        rootedCycleEndpointPrefix G cD xD hxD orientationD := by
    simpa [encodeCyclePrefixAtVertex, xC, xD, cC, cD] using h
  have hdarts : runDarts G (ell - 1)
      (rootedCycleEndpointPrefix G cC xC hxC orientationC).1.2.2 =
      runDarts G (ell - 1)
      (rootedCycleEndpointPrefix G cD xD hxD orientationD).1.2.2 :=
    congrArg (fun p : EndpointRuns G (ell - 1) v v =>
      runDarts G (ell - 1) p.1.2.2) hprefix
  have hwalkDarts : walkDarts G qC = walkDarts G qD := by
    simpa [qC, qD] using
      (rootedCycleEndpointPrefix_darts G cC xC hxC orientationC).symm.trans
        (hdarts.trans (rootedCycleEndpointPrefix_darts G cD xD hxD orientationD))
  have hedges : qC.edges = qD.edges := by
    have h := congrArg (fun ds : List (Dart G) =>
        ds.map (fun d => physicalPair G d.1)) hwalkDarts
    change List.map (fun d => physicalPair G d.1) (walkDarts G qC) =
      List.map (fun d => physicalPair G d.1) (walkDarts G qD) at h
    rw [walkDarts_map_physicalPair, walkDarts_map_physicalPair] at h
    exact h
  have hwordWalk : walkWord G qC = walkWord G qD := by
    funext e
    simp [walkWord, hedges]
  have hwordC : walkWord G qC = C.1.1 := by
    calc
      walkWord G qC = walkWord G cC.1.2 :=
        rootedOrientedWalk_word_eq cC.1.2 xC orientationC
      _ = (cycleWordOfWalk G cC.1.2 cC.2.1).1 := by rfl
      _ = C.1.1 := congrArg Subtype.val (chosenRootedSimpleCycle_word C)
  have hwordD : walkWord G qD = D.1.1 := by
    calc
      walkWord G qD = walkWord G cD.1.2 :=
        rootedOrientedWalk_word_eq cD.1.2 xD orientationD
      _ = (cycleWordOfWalk G cD.1.2 cD.2.1).1 := by rfl
      _ = D.1.1 := congrArg Subtype.val (chosenRootedSimpleCycle_word D)
  have hCDword : C.1.1 = D.1.1 := hwordC.symm.trans (hwordWalk.trans hwordD)
  have hCD : C = D := Subtype.ext (Subtype.ext hCDword)
  have hfirst :
      rootedCycleStartDart cC.1.2 cC.2.1 xC orientationC =
        rootedCycleStartDart cD.1.2 cD.2.1 xD orientationD := by
    have h := congrArg (fun p : EndpointRuns G (ell - 1) v v => p.1.1) hprefix
    dsimp only [rootedCycleEndpointPrefix, rootedCycleRun, cC, cD] at h
    exact h
  cases hCD
  have hfirst' :
      rootedCycleStartDart cC.1.2 cC.2.1 xC orientationC =
        rootedCycleStartDart cC.1.2 cC.2.1 xD orientationD := by
    simpa [cC, cD] using hfirst
  have horient : orientationC = orientationD := by
    have hpair : (xC, orientationC) = (xD, orientationD) := by
      apply rootedCycleStartDart_injective cC.1.2 cC.2.1
      exact hfirst'
    exact congrArg Prod.snd hpair
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · exact horient
end Erdos1016.Proof.FixedLengthVertexMass
end
end
section
noncomputable section
namespace Erdos1016.Proof.ExternalReturnFilter
open scoped BigOperators
theorem one_length_suffix_mass_le
    (a s : ℕ) (count : ℕ)
    (hsa : s < a)
    (hcount : count ≤ 3 * 2 ^ (a - s - 1)) :
    (count : ℝ) * (1 / 2 : ℝ) ^ a ≤
      (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ s := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have hcast : (count : ℝ) ≤ 3 * (2 : ℝ) ^ (a - s - 1) := by
    exact_mod_cast hcount
  have hexp : (a - s - 1) + (s + 1) = a := by omega
  have hpow : (2 : ℝ) ^ (a - s - 1) * (2 : ℝ) ^ (s + 1) =
      (2 : ℝ) ^ a := by
    rw [← pow_add]
    congr 1
  have hright : ((3 / 2 : ℝ) * (1 / 2 : ℝ) ^ s) *
      (2 : ℝ) ^ a = 3 * (2 : ℝ) ^ (a - s - 1) := by
    rw [← hpow, pow_succ]
    field_simp
    rw [show (1 / 2 : ℝ) ^ s * (2 : ℝ) ^ s = 1 by rw [← mul_pow]; norm_num]
  have hmass : (count : ℝ) / (2 : ℝ) ^ a ≤
      (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ s := by
    apply (div_le_iff₀ hp).2
    calc
      (count : ℝ) ≤ 3 * (2 : ℝ) ^ (a - s - 1) := hcast
      _ = ((3 / 2 : ℝ) * (1 / 2 : ℝ) ^ s) * (2 : ℝ) ^ a := hright.symm
  have hrecip : (1 / 2 : ℝ) ^ a = ((2 : ℝ) ^ a)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
  calc
    (count : ℝ) * (1 / 2 : ℝ) ^ a =
        (count : ℝ) * ((2 : ℝ) ^ a)⁻¹ := by rw [hrecip]
    _ = (count : ℝ) / (2 : ℝ) ^ a := (div_eq_mul_inv _ _).symm
    _ ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ s := hmass
end Erdos1016.Proof.ExternalReturnFilter
end
end
section
noncomputable section
namespace Erdos1016.Proof.ExternalReturnFilter
open Erdos1016.Nonbacktracking
open Erdos1016.Proof.WalkPrefix
open Erdos1016.Proof.CollisionSliceInstantiation
variable (G : PhysicalGraph)
private theorem runDarts_cast_len {m n : ℕ} (hmn : m = n) {d e : Dart G}
    (r : Run G m d e) : runDarts G n (hmn ▸ r) = runDarts G m r := by
  cases hmn
  rfl
private theorem runDarts_cast_end {s : ℕ} {d e₁ e₂ : Dart G}
    (he : e₁ = e₂) (r : Run G s d e₁) :
    runDarts G s (he ▸ r) =
      runDarts G s r := by
  cases he
  rfl
private theorem runDarts_cast_start {s : ℕ} {d₁ d₂ e : Dart G}
    (hd : d₁ = d₂) (r : Run G s d₁ e) :
    runDarts G s (hd ▸ r) = runDarts G s r := by
  cases hd
  rfl
theorem fixedEndpointPrefix_injective_of_girth
    (D a s : ℕ) (u v : G.Vertex)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hs : 0 < s) (hsa : s < a) (hshort : 2 * s ≤ D) :
    Function.Injective (fixedEndpointPrefix G
      (show a - s - 1 ≤ a - 1 by omega) u v) := by
  classical
  let j : ℕ := a - s - 1
  let k : ℕ := a - 1
  have hjk : j ≤ k := by dsimp [j, k]; omega
  have hks : k - j = s := by dsimp [j, k]; omega
  let takePrefix : EndpointRuns G k u v → StartingRuns G j u :=
    fixedEndpointPrefix G hjk u v
  change Function.Injective takePrefix
  intro p q hpq
  let pz := splitRun G hjk p.1.2.2
  let qz := splitRun G hjk q.1.2.2
  have hb : pz.1 = qz.1 := by
    have hh := congrArg (fun z : StartingRuns G j u => z.2.1) hpq
    simpa [takePrefix, pz, qz, fixedEndpointPrefix] using hh
  have hpref : runDarts G j pz.2.1 = runDarts G j qz.2.1 := by
    have hh := congrArg (fun z : StartingRuns G j u => runDarts G j z.2.2) hpq
    simpa [takePrefix, pz, qz, fixedEndpointPrefix] using hh
  have hterminalP : head G p.1.2.1 = v := by
    have hv := congrArg Prod.snd p.2
    exact hv
  have hterminalQ : head G q.1.2.1 = v := by
    have hv := congrArg Prod.snd q.2
    exact hv
  let rp : Run G s pz.1 p.1.2.1 := hks ▸ pz.2.2
  let rq0 : Run G (k - j) qz.1 q.1.2.1 := qz.2.2
  let rq : Run G s qz.1 q.1.2.1 := hks ▸ rq0
  let rq' : Run G s pz.1 q.1.2.1 := hb.symm ▸ rq
  have hlistSuffix : runDarts G s rp = runDarts G s rq := by
    have hterm := hterminalP.trans hterminalQ.symm
    obtain ⟨he, hsuf⟩ := continuation_eq_of_boundary_and_endpoint
      G s D hs hg hshort rp rq' hterm
    have hlistCast := congrArg (runDarts G s) hsuf
    have hleft := (runDarts_cast_end G he rp).symm
    have hright : runDarts G s rq' = runDarts G s rq := by
      change runDarts G s (hb.symm ▸ rq) = runDarts G s rq
      exact runDarts_cast_start G hb.symm rq
    exact hleft.trans (hlistCast.trans hright)
  have hfullDarts : runDarts G k p.1.2.2 = runDarts G k q.1.2.2 := by
    have hpSplit := runDarts_splitRun G hjk p.1.2.2
    have hqSplit := runDarts_splitRun G hjk q.1.2.2
    have hlistOrig : runDarts G (k - j) pz.2.2 =
        runDarts G (k - j) qz.2.2 := by
      have hleft := runDarts_cast_len G hks pz.2.2
      have hright := runDarts_cast_len G hks qz.2.2
      dsimp [rp, rq] at hlistSuffix
      exact hleft.symm.trans (hlistSuffix.trans hright)
    calc
      runDarts G k p.1.2.2 =
          runDarts G j pz.2.1 ++ (runDarts G (k - j) pz.2.2).tail := by
        simpa [pz] using hpSplit
      _ = runDarts G j qz.2.1 ++ (runDarts G (k - j) qz.2.2).tail := by
        rw [hpref, hlistOrig]
      _ = runDarts G k q.1.2.2 := by
        simpa [qz] using hqSplit.symm
  have hval : p.1 = q.1 := by
    apply allRuns_darts_injective G k
    exact hfullDarts
  exact Subtype.ext hval
theorem endpointRuns_card_le_suffix_budget_of_max_degree
    (hmax : ∀ v, G.degree v ≤ 3)
    (D a s : ℕ) (u v : G.Vertex)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hs : 0 < s) (hsa : s < a) (hshort : 2 * s ≤ D) :
    Fintype.card (EndpointRuns G (a - 1) u v) ≤
      3 * 2 ^ (a - s - 1) := by
  classical
  let j := a - s - 1
  have hinj := fixedEndpointPrefix_injective_of_girth G D a s u v hg hs hsa hshort
  calc
    Fintype.card (EndpointRuns G (a - 1) u v) ≤
        Fintype.card (StartingRuns G j u) := Fintype.card_le_of_injective _ hinj
    _ ≤ 3 * 2 ^ (a - s - 1) := by
      simpa [j] using startingRuns_card_le_of_max_degree G hmax (a - s - 1) u
end Erdos1016.Proof.ExternalReturnFilter
end
end
set_option maxHeartbeats 1000000 in
section
noncomputable section
namespace Erdos1016.Proof.LowDegreeVertexMass
open scoped BigOperators
open Erdos1016.Nonbacktracking
open Erdos1016.Proof.WalkPrefix
open Erdos1016.Proof.FixedLengthVertexMass
open Erdos1016.Proof.ExternalReturnFilter
theorem normalized_endpoint_mass_le (G : PhysicalGraph)
    (hmax : ∀ v, G.degree v ≤ 3) (D a s : ℕ) (u v : G.Vertex)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hs : 0 < s) (hsa : s < a) (hshort : 2 * s ≤ D) :
    (Fintype.card (EndpointRuns G (a - 1) u v) : ℝ) * (1 / 2 : ℝ) ^ a ≤
      (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ s := by
  exact one_length_suffix_mass_le a s _ hsa
    (endpointRuns_card_le_suffix_budget_of_max_degree G hmax D a s u v hg hs hsa hshort)
theorem cycle_length_gt_of_girth (G : PhysicalGraph) (D : ℕ)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D) (C : G.CycleWord) :
    D < BoundaryDecay.Cycle.length C := by
  obtain ⟨u, p, hp, rfl⟩ := exists_cycle_walk_of_cycleWord G C
  rw [cycleWordOfWalk_length]
  exact hg u p hp
theorem cycle_mass_at_vertex_le (G : PhysicalGraph)
    (hmax : ∀ v, G.degree v ≤ 3) (D ell s : ℕ) (v : G.Vertex)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hs : 0 < s) (hshort : 2 * s ≤ D) :
    ((cyclesAtVertex G ell v).card : ℝ) * (1 / 2 : ℝ) ^ ell ≤
      (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ s := by
  classical
  by_cases hsa : s < ell
  · let f : {C : CycleWordsAtLength G ell // C ∈ cyclesAtVertex G ell v} →
        EndpointRuns G (ell - 1) v v := fun C => encodeCyclePrefixAtVertex G ell v C false
    have hf : Function.Injective f := by
      intro C E h
      have hpair : (C, false) = (E, false) :=
        @encodeCyclePrefixAtVertex_injective G ell v (C, false) (E, false) h
      exact congrArg Prod.fst hpair
    have hcard : (cyclesAtVertex G ell v).card ≤
        Fintype.card (EndpointRuns G (ell - 1) v v) := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ell)).trans
      (normalized_endpoint_mass_le G hmax D ell s v v hg hs hsa hshort)
  · have hempty : cyclesAtVertex G ell v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro C hC
      have hlen := cycle_length_gt_of_girth G D hg C.1
      have hlen' : BoundaryDecay.Cycle.length C.1 = ell := C.2
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
theorem lengthIndexed_vertex_mass_le (G : PhysicalGraph)
    (hmax : ∀ v, G.degree v ≤ 3) (D L s : ℕ) (v : G.Vertex)
    (hg : ShortWalks.GirthGreater G.toSimpleGraph D)
    (hs : 0 < s) (hshort : 2 * s ≤ D) :
    (∑ ell ∈ Finset.Icc 1 L,
      ((cyclesAtVertex G ell v).card : ℝ) * (1 / 2 : ℝ) ^ ell) ≤
      (3 / 2 : ℝ) * L * (1 / 2 : ℝ) ^ s := by
  calc
    _ ≤ ∑ _ell ∈ Finset.Icc 1 L, (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ s := by
      exact Finset.sum_le_sum fun ell _ => cycle_mass_at_vertex_le G hmax D ell s v hg hs hshort
    _ = _ := by simp; ring
end Erdos1016.Proof.LowDegreeVertexMass
end
end
section
noncomputable section
namespace Erdos1016.Proof.SimpleRunWeight
open Erdos1016.BoundaryDecay
open Erdos1016.Nonbacktracking
open scoped BigOperators
variable (G : PhysicalGraph)
def cycleWordMassAtLength (ell : ℕ) : ℝ :=
  (Fintype.card (CycleWordsAtLength G ell) : ℝ) * (1 / 2 : ℝ) ^ ell
end Erdos1016.Proof.SimpleRunWeight
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.Proof.LengthIndexedFamily
open Nonbacktracking BoundaryDecay FixedLengthVertexMass SimpleRunWeight
variable (H : PhysicalGraph)
abbrev Index := Σ ell : ℕ, CycleWordsAtLength H ell
def cycle (i : Index H) : H.CycleWord := i.2.1
def family (L : ℕ) : Finset (Index H) := by
  classical
  exact (Finset.Icc 1 L).sigma (fun ell => Finset.univ)
theorem cycle_injective : Function.Injective (cycle H) := by
  rintro ⟨ell, C⟩ ⟨k, D⟩ h
  have he : ell = k := C.2.symm.trans ((congrArg BoundaryDecay.Cycle.length h).trans D.2)
  subst k
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))
@[simp] theorem cycle_length (i : Index H) : BoundaryDecay.Cycle.length (cycle H i) = i.1 := i.2.2
theorem mem_family_iff (L : ℕ) (i : Index H) :
    i ∈ family H L ↔ 1 ≤ i.1 ∧ i.1 ≤ L := by
  classical
  simp [family]
theorem total_weight (L : ℕ) :
    (∑ i ∈ family H L, (1 / (2 : ℝ) ^ BoundaryDecay.Cycle.length (cycle H i))) =
      ∑ ell ∈ Finset.Icc 1 L, cycleWordMassAtLength H ell := by
  classical
  rw [family, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro ell hell
  simp only [cycle_length, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    cycleWordMassAtLength, one_div, inv_pow]
theorem vertex_weight (L : ℕ) (v : H.Vertex) :
    (∑ i ∈ family H L, if v ∈ Cycle.vertices (cycle H i) then
      (1 / (2 : ℝ) ^ BoundaryDecay.Cycle.length (cycle H i)) else 0) =
      ∑ ell ∈ Finset.Icc 1 L,
        ((cyclesAtVertex H ell v).card : ℝ) * (1 / 2 : ℝ) ^ ell := by
  classical
  rw [family, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro ell hell
  rw [← Finset.sum_filter]
  simp only [cycle_length, Finset.sum_const, nsmul_eq_mul, one_div, inv_pow]
  rfl
theorem vertex_weight_le (hmax : ∀ v, H.degree v ≤ 3) (D L s : ℕ)
    (hg : ShortWalks.GirthGreater H.toSimpleGraph D)
    (hs : 0 < s) (hshort : 2 * s ≤ D) (v : H.Vertex) :
    (∑ i ∈ family H L, if v ∈ Cycle.vertices (cycle H i) then
      (1 / (2 : ℝ) ^ BoundaryDecay.Cycle.length (cycle H i)) else 0) ≤
      (3 / 2 : ℝ) * L * (1 / 2 : ℝ) ^ s := by
  rw [vertex_weight]
  exact LowDegreeVertexMass.lengthIndexed_vertex_mass_le H hmax D L s v hg hs hshort
end Erdos1016.Proof.LengthIndexedFamily
end
end
section
noncomputable section
namespace Erdos1016.FiniteMultiGraph
local instance exceptionalRegionPackingDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p
open DisjointRegionCuts
theorem exceptional_region_packing_card_le {ι : Type*} (G : FiniteMultiGraph)
    (U₀ : Finset G.Vertex) (U : ι → Finset G.Vertex) (s : Finset ι)
    (hG : G.toSimpleGraph.Connected)
    (hconn₀ : (G.toSimpleGraph.induce (↑U₀ : Set G.Vertex)).Connected)
    (hconn : ∀ i ∈ s, (G.toSimpleGraph.induce (↑(U i) : Set G.Vertex)).Connected)
    (hanchor : ∀ i ∈ s, Disjoint U₀ (U i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (U i) (U j))
    (hexceptional : ∀ i ∈ s,
      2 * Finite.density (ZeroCut G U₀) * Finite.density (ZeroCut G (U i)) <
        Finite.density (fun x => ZeroCut G U₀ x ∧ ZeroCut G (U i) x)) :
    s.card ≤ (G.cutEdges U₀).card := by
  classical
  let R : Option s → Finset G.Vertex := fun q => q.elim U₀ (fun i => U i.1)
  have hR : Pairwise (fun i j => Disjoint (R i) (R j)) := by
    intro i j hij
    cases i with
    | none =>
        cases j with
        | none => exact (hij rfl).elim
        | some j => exact hanchor j.1 j.2
    | some i =>
        cases j with
        | none => exact (hanchor i.1 i.2).symm
        | some j =>
            apply hdisj i.1 i.2 j.1 j.2
            exact fun heq => hij (congrArg Option.some (Subtype.ext heq))
  have hconnected : ∀ q, (G.toSimpleGraph.induce (↑(R q) : Set G.Vertex)).Connected := by
    intro q
    cases q with
    | none => exact hconn₀
    | some i => exact hconn i.1 i.2
  let emb : s ↪ Option s := ⟨Option.some, Option.some_injective _⟩
  let T : Finset (Option s) := Finset.univ.map emb
  have hall : ∀ q ∈ T, q ≠ none ∧ Exceptional G R none q := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hq
    exact ⟨Option.some_ne_none _, hexceptional i.1 i.2⟩
  have h := exceptional_partner_card_le G R hG hR hconnected none T
  rw [Finset.filter_congr_decidable] at h
  have h' : T.card ≤ (G.cutEdges (R none)).card :=
    (Finset.card_le_card (fun q hq => Finset.mem_filter.mpr ⟨hq, hall q hq⟩)).trans h
  calc
    s.card = T.card := by simp [T]
    _ ≤ (G.cutEdges (R none)).card := h'
    _ = (G.cutEdges U₀).card := rfl
theorem exceptional_cycle_packing_card_le {ι : Type*} (G : FiniteMultiGraph)
    (U₀ : Finset G.Vertex) (seed : G.EdgeWord)
    (htwo : ∀ v ∈ U₀, G.selectedDegree seed v = 2)
    (hsupport : ∀ e, e ∉ G.internalEdges U₀ → seed e = 0)
    (hdegree : ∀ v ∈ U₀, G.degree v ≤ 3)
    (U : ι → Finset G.Vertex) (s : Finset ι)
    (hG : G.toSimpleGraph.Connected)
    (hconn₀ : (G.toSimpleGraph.induce (↑U₀ : Set G.Vertex)).Connected)
    (hconn : ∀ i ∈ s, (G.toSimpleGraph.induce (↑(U i) : Set G.Vertex)).Connected)
    (hanchor : ∀ i ∈ s, Disjoint U₀ (U i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (U i) (U j))
    (hexceptional : ∀ i ∈ s,
      2 * Finite.density (ZeroCut G U₀) * Finite.density (ZeroCut G (U i)) <
        Finite.density (fun x => ZeroCut G U₀ x ∧ ZeroCut G (U i) x)) :
    s.card ≤ U₀.card :=
  (G.exceptional_region_packing_card_le U₀ U s hG hconn₀ hconn hanchor hdisj hexceptional).trans
    (G.cutEdges_card_le_of_two_regular U₀ seed htwo hsupport hdegree)
end Erdos1016.FiniteMultiGraph
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.BoundaryDecay
variable {Ω ι V : Type*} [Fintype Ω] [DecidableEq ι] [DecidableEq V]
theorem exceptional_row_le_of_packing (s : Finset ι) (U : ι → Finset V)
    (d L : ℕ) (a joint : ι → ℝ) (a₀ M b : ℝ)
    (ha₀ : 0 ≤ a₀) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hne : ∀ i ∈ s, (U i).Nonempty)
    (hsize : ∀ i ∈ s, (U i).card ≤ L)
    (hpack : ∀ F ⊆ s, (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (U i) (U j)) → F.card ≤ d)
    (hload : ∀ v, (∑ i ∈ s, if v ∈ U i then a i else 0) ≤ b)
    (hjoint : ∀ i ∈ s, joint i ≤ a₀ * M * a i) :
    (∑ i ∈ s, joint i) ≤ a₀ * (M * d * L * b) := by
  have hmass := PackingCover.mass_le_of_packing s U d L hne hsize hpack a b hb ha hload
  calc
    _ ≤ ∑ i ∈ s, a₀ * M * a i := Finset.sum_le_sum hjoint
    _ = a₀ * M * (∑ i ∈ s, a i) := (Finset.mul_sum _ _ _).symm
    _ ≤ a₀ * M * ((d : ℝ) * L * b) := mul_le_mul_of_nonneg_left hmass (mul_nonneg ha₀ hM)
    _ = _ := by ring
end Erdos1016.BoundaryDecay
end
end
set_option maxHeartbeats 1000000 in
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.FiniteMultiGraph.SeedFamilyAvoidance
open BoundaryDecay BoundaryTrace SeedPairCorrelation
variable {ι : Type*} [DecidableEq ι]
variable (G : FiniteMultiGraph) (U : ι → Finset G.Vertex)
  (seed : ∀ i, G.internalCycleSpace (U i))
def weight (i : ι) : ℝ := 1 / (2 : ℝ) ^ (G.seedSupport (seed i).1).card
def Exceptional (i j : ι) : Prop :=
  Disjoint (U i) (U j) ∧
    2 * Finite.density (fun x : G.CycleSpace => x ∈ G.zeroCutSpace (U i)) *
      Finite.density (fun x : G.CycleSpace => x ∈ G.zeroCutSpace (U j)) <
      Finite.density (fun x : G.CycleSpace =>
        x ∈ G.zeroCutSpace (U i) ∧ x ∈ G.zeroCutSpace (U j))
private theorem zeroCut_density_pos_m139 (A : Finset G.Vertex) :
    0 < Finite.density (fun x : G.CycleSpace => x ∈ G.zeroCutSpace A) := by
  have he : (fun x : G.CycleSpace => x ∈ G.zeroCutSpace A) =
      fun x : G.CycleSpace => ∀ e ∈ G.cutEdges A, x.1 e = 0 := by
    funext x
    exact propext (G.mem_zeroCutSpace_iff A x)
  rw [he]
  exact lt_of_lt_of_le (by positivity) (G.zeroCoordinates_probability_ge _)
omit [DecidableEq ι] in
private theorem ambient_connected_m139 (i : ι)
    (hc : ((G.selectedGraph (seed i).1.1).induce (↑(U i) : Set G.Vertex)).Connected) :
    (G.toSimpleGraph.induce (↑(U i) : Set G.Vertex)).Connected := by
  apply hc.mono
  intro u v huv
  rcases huv with ⟨hne, e, he, hend⟩
  exact ⟨hne, e, hend⟩
theorem second_moment_le (s : Finset ι) (L : ℕ) (M b : ℝ)
    (hG : G.toSimpleGraph.Connected)
    (hconn : ∀ i ∈ s,
      ((G.selectedGraph (seed i).1.1).induce (↑(U i) : Set G.Vertex)).Connected)
    (htwo : ∀ i ∈ s, ∀ v ∈ U i, G.selectedDegree (seed i).1.1 v = 2)
    (hdegree : ∀ i ∈ s, ∀ v ∈ U i, G.degree v ≤ 3)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, (seed i).1 = (seed j).1 → i = j)
    (hlen : ∀ i ∈ s, (U i).card ≤ L)
    (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hload : ∀ v, (∑ i ∈ s, if v ∈ U i then weight G U seed i else 0) ≤ b)
    (hlinks : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Exceptional G U i j →
      dyadic ((Nat.card (Links G (U i) (U j)) : ℤ) - 1) ≤ M) :
    average (fun x => (∑ i ∈ s, G.normalizedSeedIndicator (seed i).1 x) ^ 2) ≤
      2 * (∑ i ∈ s, weight G U seed i) ^ 2 +
        (1 + M * L * L * b) * (∑ i ∈ s, weight G U seed i) := by
  classical
  have hw (i : ι) : 0 ≤ weight G U seed i := by unfold weight; positivity
  have hpair (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s)
      (hd : Disjoint (U i) (U j)) :
      average (fun x => G.normalizedSeedIndicator (seed i).1 x *
        G.normalizedSeedIndicator (seed j).1 x) =
      dyadic ((Nat.card (Links G (U i) (U j)) : ℤ) - 1) *
        weight G U seed i * weight G U seed j :=
    normalizedSelectedSeed_pair G _ _ hG hd
      (ambient_connected_m139 G U seed i (hconn i hi))
      (ambient_connected_m139 G U seed j (hconn j hj))
      (seed i) (seed j) (htwo i hi) (htwo j hj) (hdegree i hi) (hdegree j hj)
  apply weighted_sum_second_moment_le s _ (weight G U seed) (Exceptional G U)
  · exact fun i hi x => (G.normalizedSeedIndicator_bounds (seed i).1 x).1
  · exact fun i hi x => (G.normalizedSeedIndicator_bounds (seed i).1 x).2
  · exact fun i hi => G.average_normalizedSeedIndicator (seed i).1
  · intro i hi j hj hij hex
    by_cases hd : Disjoint (U i) (U j)
    · have hnot : ¬ (2 * Finite.density (fun x : G.CycleSpace => x ∈ G.zeroCutSpace (U i)) *
          Finite.density (fun x : G.CycleSpace => x ∈ G.zeroCutSpace (U j)) <
          Finite.density (fun x : G.CycleSpace =>
            x ∈ G.zeroCutSpace (U i) ∧ x ∈ G.zeroCutSpace (U j))) := fun h => hex ⟨hd, h⟩
      have hcut := zeroCut_pair_exact G (U i) (U j) hG hd
        (ambient_connected_m139 G U seed i (hconn i hi))
        (ambient_connected_m139 G U seed j (hconn j hj))
      have hfactor : dyadic ((Nat.card (Links G (U i) (U j)) : ℤ) - 1) ≤ 2 := by
        have hle := le_of_not_gt hnot
        rw [hcut] at hle
        have hpos := mul_pos (zeroCut_density_pos_m139 G (U i)) (zeroCut_density_pos_m139 G (U j))
        nlinarith
      rw [hpair i hi j hj hd]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor (hw i)) (hw j)
    · have hz : average (fun x => G.normalizedSeedIndicator (seed i).1 x *
          G.normalizedSeedIndicator (seed j).1 x) = 0 :=
        normalizedIndicator_joint_eq_zero _ _ _ _
          (G.selectedSeed_overlap_incompatible (U i) (U j) (seed i) (seed j)
            (hconn i hi) (hconn j hj) (htwo i hi) (htwo j hj)
            (hdegree i hi) (hdegree j hj) (fun h => hij (hinj i hi j hj h)) hd)
      rw [hz]
      exact mul_nonneg (mul_nonneg (by norm_num) (hw i)) (hw j)
  · intro i hi
    let T := s.filter (fun j => i ≠ j ∧ Exceptional G U i j)
    have hT (j : ι) (hj : j ∈ T) : j ∈ s ∧ i ≠ j ∧ Exceptional G U i j :=
      Finset.mem_filter.mp hj
    have hpack : ∀ F ⊆ T, (∀ j ∈ F, ∀ k ∈ F, j ≠ k → Disjoint (U j) (U k)) →
        F.card ≤ L := by
      intro F hFT hdisj
      have hp := G.exceptional_cycle_packing_card_le (U i) (seed i).1.1
        (htwo i hi) (seed i).2 (hdegree i hi) U F hG
        (ambient_connected_m139 G U seed i (hconn i hi))
        (fun j hj => ambient_connected_m139 G U seed j (hconn j (hT j (hFT hj)).1))
        (fun j hj => (hT j (hFT hj)).2.2.1) hdisj
      apply (hp ?_).trans (hlen i hi)
      intro j hj
      have he (A : Finset G.Vertex) : DisjointRegionCuts.ZeroCut G A =
          fun x : G.CycleSpace => x ∈ G.zeroCutSpace A := by
        funext x
        exact propext (G.mem_zeroCutSpace_iff A x).symm
      simpa only [he] using (hT j (hFT hj)).2.2.2
    have hloadT (v : G.Vertex) :
        (∑ j ∈ T, if v ∈ U j then weight G U seed j else 0) ≤ b := by
      apply le_trans _ (hload v)
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro j hj hn
      split_ifs
      · exact hw j
      · exact le_refl 0
    have hrow := exceptional_row_le_of_packing T U L L (weight G U seed)
      (fun j => average (fun x => G.normalizedSeedIndicator (seed i).1 x *
        G.normalizedSeedIndicator (seed j).1 x)) (weight G U seed i) M b
      (hw i) hM hb (fun j hj => hw j)
      (fun j hj => by
        obtain ⟨v⟩ := (hconn j (hT j hj).1).nonempty
        exact ⟨v.1, v.2⟩)
      (fun j hj => hlen j (hT j hj).1) hpack hloadT
      (fun j hj => by
        rw [hpair i hi j (hT j hj).1 (hT j hj).2.2.1]
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hlinks i hi j (hT j hj).1
            (hT j hj).2.1 (hT j hj).2.2) (hw i)) (hw j)
        simpa [mul_comm, mul_left_comm, mul_assoc] using h)
    rw [mul_comm (weight G U seed i)] at hrow
    apply le_trans (le_of_eq ?_) hrow
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> rfl
end Erdos1016.FiniteMultiGraph.SeedFamilyAvoidance
end
end
set_option maxHeartbeats 1000000 in
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.FiniteMultiGraph.InducedCycleAvoidance
open BoundaryDecay BoundaryTrace Proof Nonbacktracking
open InducedSimpleRealization
variable (G : FiniteMultiGraph) (R : Finset G.Vertex)
  (hloop : ∀ e ∈ G.internalEdges R, G.src e ≠ G.dst e)
  (hsimple : ∀ e ∈ G.internalEdges R, ∀ f ∈ G.internalEdges R,
    ((G.src e = G.src f ∧ G.dst e = G.dst f) ∨
      (G.src e = G.dst f ∧ G.dst e = G.src f)) → e = f)
abbrev Index := LengthIndexedFamily.Index (graph G R hloop hsimple)
def region (i : Index G R hloop hsimple) : Finset G.Vertex :=
  cycleRegion G R hloop hsimple (LengthIndexedFamily.cycle (graph G R hloop hsimple) i)
def seed (i : Index G R hloop hsimple) : G.internalCycleSpace (region G R hloop hsimple i) :=
  cycleSeed G R hloop hsimple (LengthIndexedFamily.cycle (graph G R hloop hsimple) i)
@[simp] theorem weight_eq (i : Index G R hloop hsimple) :
    SeedFamilyAvoidance.weight G (region G R hloop hsimple) (seed G R hloop hsimple) i =
      1 / (2 : ℝ) ^ BoundaryDecay.Cycle.length (LengthIndexedFamily.cycle (graph G R hloop hsimple) i) := by
  unfold SeedFamilyAvoidance.weight seed
  rw [cycleSeed_support_card]
theorem vertex_load_le (hmax : ∀ v, ((graph G R hloop hsimple)).degree v ≤ 3) (D L s : ℕ)
    (hg : ShortWalks.GirthGreater ((graph G R hloop hsimple)).toSimpleGraph D)
    (hs : 0 < s) (hshort : 2 * s ≤ D) (v : G.Vertex) :
    (∑ i ∈ LengthIndexedFamily.family (graph G R hloop hsimple) L,
      if v ∈ region G R hloop hsimple i then
        SeedFamilyAvoidance.weight G (region G R hloop hsimple) (seed G R hloop hsimple) i
      else 0) ≤ (3 / 2 : ℝ) * L * (1 / 2 : ℝ) ^ s := by
  classical
  by_cases hv : v ∈ R
  · let u : ((graph G R hloop hsimple)).Vertex := vertexEquiv G R ⟨v, hv⟩
    have hvertex : vertex G R hloop hsimple u = v := by simp [u, vertex]
    have he (i : Index G R hloop hsimple) : v ∈ region G R hloop hsimple i ↔
        u ∈ Cycle.vertices (LengthIndexedFamily.cycle (graph G R hloop hsimple) i) := by
      rw [← hvertex]
      exact mem_cycleRegion_vertex G R hloop hsimple _ u
    simpa only [he, weight_eq] using
      LengthIndexedFamily.vertex_weight_le (graph G R hloop hsimple) hmax D L s hg hs hshort u
  · have hz : ∀ i : Index G R hloop hsimple, v ∉ region G R hloop hsimple i := by
      intro i hi
      exact hv (cycleRegion_subset G R hloop hsimple _ hi)
    simp only [hz, if_false, Finset.sum_const_zero]
    positivity
theorem forest_density_le_avoidance (L : ℕ) (E : Finset G.Edge)
    (hE : G.internalEdges R ⊆ E) :
    Finite.density (fun x : G.CycleSpace => G.IsForestWord (G.restrictEdges E x.1)) ≤
      Finite.density (fun x : G.CycleSpace =>
        ∀ i ∈ LengthIndexedFamily.family (graph G R hloop hsimple) L, ¬ G.SelectedSeed (seed G R hloop hsimple i).1 x) := by
  classical
  rw [← average_indicator, ← average_indicator]
  apply average_mono
  intro x
  by_cases hx : G.IsForestWord (G.restrictEdges E x.1)
  · have havoid : ∀ i ∈ LengthIndexedFamily.family (graph G R hloop hsimple) L,
        ¬ G.SelectedSeed (seed G R hloop hsimple i).1 x := by
      intro i hi hsel
      apply G.not_isForestWord_of_even_support (seed G R hloop hsimple i).1 _
        (G.restrictEdges E x.1) _ hx
      · intro hz
        apply cycleSeed_nonzero G R hloop hsimple (LengthIndexedFamily.cycle (graph G R hloop hsimple) i)
        exact Subtype.ext (Subtype.ext hz)
      · intro e he
        have hr : e ∈ G.internalEdges R := by
          by_contra hn
          exact he (liftWord_zero_outside G R hloop hsimple _ e hn)
        simpa only [restrictEdges, hE hr, ↓reduceIte] using hsel e he
    unfold indicator
    split_ifs <;> norm_num
  · simp only [indicator, hx, ↓reduceIte]
    split_ifs <;> norm_num
end Erdos1016.FiniteMultiGraph.InducedCycleAvoidance
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.PolynomialBound.Averaging
open BoundaryDecay
local instance averagingDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {Ω : Type*} [Fintype Ω] {ι : Type*}
theorem weighted_sum_second_moment_le_kernel
    (s : Finset ι) (X : ι → Ω → ℝ) (a : ι → ℝ)
    (exceptional : ι → ι → Prop) (k : ι → ι → ℝ) (η : ℝ)
    (hXnonneg : ∀ i ∈ s, ∀ x, 0 ≤ X i x)
    (hXle : ∀ i ∈ s, ∀ x, X i x ≤ 1)
    (hmean : ∀ i ∈ s, average (X i) = a i)
    (hk : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ k i j)
    (hordinary : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ exceptional i j →
      average (fun x => X i x * X j x) ≤ (1 + k i j) * (a i * a j))
    (hrow : ∀ i ∈ s,
      (∑ j ∈ s, if i ≠ j ∧ exceptional i j then
        average (fun x => X i x * X j x) else 0) ≤ η * a i) :
    average (fun x => (∑ i ∈ s, X i x) ^ 2) ≤
      (∑ i ∈ s, a i) ^ 2 + (∑ i ∈ s, ∑ j ∈ s, k i j * (a i * a j)) +
        (1 + η) * (∑ i ∈ s, a i) := by
  classical
  have ha (i : ι) (hi : i ∈ s) : 0 ≤ a i := by
    rw [← hmean i hi]
    simpa only [average_zero] using
      (average_mono (f := fun _ : Ω => 0) (hXnonneg i hi))
  have hdiag (i : ι) (hi : i ∈ s) :
      average (fun x => X i x * X i x) ≤ a i := by
    rw [← hmean i hi]
    apply average_mono
    intro x
    nlinarith [hXnonneg i hi x, hXle i hi x]
  have hterm (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      average (fun x => X i x * X j x) ≤
        a i * a j + k i j * (a i * a j) +
          (if i ≠ j ∧ exceptional i j then
            average (fun x => X i x * X j x) else 0) +
          (if i = j then a i else 0) := by
    have hprod : 0 ≤ a i * a j := mul_nonneg (ha i hi) (ha j hj)
    have hkprod : 0 ≤ k i j * (a i * a j) := mul_nonneg (hk i hi j hj) hprod
    by_cases hij : i = j
    · have h1 : (if i ≠ j ∧ exceptional i j then
          average (fun x => X i x * X j x) else 0) = 0 := if_neg fun h => h.1 hij
      rw [h1, if_pos hij]
      have hd := hdiag i hi
      subst hij
      linarith
    · rw [if_neg hij]
      by_cases he : exceptional i j
      · rw [if_pos ⟨hij, he⟩]
        linarith
      · have h1 : (if i ≠ j ∧ exceptional i j then
            average (fun x => X i x * X j x) else 0) = 0 := if_neg fun h => he h.2
        rw [h1]
        have h := hordinary i hi j hj hij he
        linarith
  have hsum := Finset.sum_le_sum fun i hi =>
    Finset.sum_le_sum fun j hj => hterm i hi j hj
  have hpair : (∑ i ∈ s, ∑ j ∈ s, a i * a j) = (∑ i ∈ s, a i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have hdiagsum : (∑ i ∈ s, ∑ j ∈ s, if i = j then a i else 0) =
      ∑ i ∈ s, a i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [hi]
  have hrows := Finset.sum_le_sum hrow
  simp only [← Finset.mul_sum] at hrows
  rw [second_average_sum]
  simp only [Finset.sum_add_distrib] at hsum
  rw [hpair, hdiagsum] at hsum
  linarith
theorem kernel_weight_ge [Nonempty Ω] (Z : Ω → ℝ) (μ W K : ℝ)
    (hmean : average Z = μ)
    (hsecond : average (fun x => Z x ^ 2) ≤ μ ^ 2 + W + K * μ)
    (hzero : 1 / 2 ≤ Finite.density (fun x => Z x = 0)) :
    μ ^ 2 - K * μ ≤ W := by
  classical
  have hcs := mean_sq_le_second_mul_nonzero_density Z
  have hcomplement :
      Finite.density (fun x => Z x = 0) + Finite.density (fun x => Z x ≠ 0) = 1 := by
    rw [← average_indicator, ← average_indicator, ← average_add]
    convert average_const (Ω := Ω) (1 : ℝ) using 1
    congr 1
    funext x
    by_cases hx : Z x = 0 <;> simp [indicator, hx]
  have hnonneg : 0 ≤ average (fun x => Z x ^ 2) := by
    simpa only [average_zero] using
      (average_mono (f := fun _ : Ω => 0) (fun x => sq_nonneg (Z x)))
  have hhalf : Finite.density (fun x => Z x ≠ 0) ≤ 1 / 2 := by linarith
  have hle := mul_le_mul_of_nonneg_left hhalf hnonneg
  rw [hmean] at hcs
  linarith
end Erdos1016.PolynomialBound.Averaging
end
end
set_option maxHeartbeats 1000000 in
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.PolynomialBound.TwoLinkMoment
open FiniteMultiGraph BoundaryDecay BoundaryTrace
open FiniteMultiGraph.SeedPairCorrelation FiniteMultiGraph.SeedFamilyAvoidance
open Erdos1016.PolynomialBound.Averaging
local instance twoLinkDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {ι : Type*} [DecidableEq ι]
variable (G : FiniteMultiGraph) (U : ι → Finset G.Vertex)
def twoLink (i j : ι) : ℝ :=
  if i ≠ j ∧ Disjoint (U i) (U j) ∧ Nat.card (Links G (U i) (U j)) = 2 then 1 else 0
theorem twoLink_nonneg (i j : ι) : 0 ≤ twoLink G U i j := by
  unfold twoLink
  split_ifs <;> norm_num
theorem twoLink_eq_one_iff (i j : ι) : twoLink G U i j = 1 ↔
    i ≠ j ∧ Disjoint (U i) (U j) ∧ Nat.card (Links G (U i) (U j)) = 2 := by
  unfold twoLink
  split_ifs with h
  · simp [h]
  · simp [h]
theorem twoLink_eq_zero_or_one (i j : ι) : twoLink G U i j = 0 ∨ twoLink G U i j = 1 := by
  unfold twoLink
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl
private theorem zeroCut_density_pos_m142 (A : Finset G.Vertex) :
    0 < Finite.density (fun x : G.CycleSpace => x ∈ G.zeroCutSpace A) := by
  have he : (fun x : G.CycleSpace => x ∈ G.zeroCutSpace A) =
      fun x : G.CycleSpace => ∀ e ∈ G.cutEdges A, x.1 e = 0 := by
    funext x
    exact propext (G.mem_zeroCutSpace_iff A x)
  rw [he]
  exact lt_of_lt_of_le (by positivity) (G.zeroCoordinates_probability_ge _)
variable (seed : ∀ i, G.internalCycleSpace (U i))
omit [DecidableEq ι] in
private theorem ambient_connected_m142 (i : ι)
    (hc : ((G.selectedGraph (seed i).1.1).induce (↑(U i) : Set G.Vertex)).Connected) :
    (G.toSimpleGraph.induce (↑(U i) : Set G.Vertex)).Connected := by
  apply hc.mono
  intro u v huv
  rcases huv with ⟨hne, e, he, hend⟩
  exact ⟨hne, e, hend⟩
private theorem card_le_two_of_dyadic {n : ℕ} (h : dyadic ((n : ℤ) - 1) ≤ 2) : n ≤ 2 := by
  by_contra hn
  have h3 : (2 : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hmono : dyadic 2 ≤ dyadic ((n : ℤ) - 1) := by
    unfold dyadic
    exact zpow_le_zpow_right₀ (by norm_num) h3
  have h4 : dyadic 2 = 4 := by
    unfold dyadic
    norm_num
  linarith
theorem second_moment_le (s : Finset ι) (L : ℕ) (M b : ℝ)
    (hG : G.toSimpleGraph.Connected)
    (hconn : ∀ i ∈ s,
      ((G.selectedGraph (seed i).1.1).induce (↑(U i) : Set G.Vertex)).Connected)
    (htwo : ∀ i ∈ s, ∀ v ∈ U i, G.selectedDegree (seed i).1.1 v = 2)
    (hdegree : ∀ i ∈ s, ∀ v ∈ U i, G.degree v ≤ 3)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, (seed i).1 = (seed j).1 → i = j)
    (hlen : ∀ i ∈ s, (U i).card ≤ L)
    (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hload : ∀ v, (∑ i ∈ s, if v ∈ U i then weight G U seed i else 0) ≤ b)
    (hlinks : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Exceptional G U i j →
      dyadic ((Nat.card (Links G (U i) (U j)) : ℤ) - 1) ≤ M) :
    average (fun x => (∑ i ∈ s, G.normalizedSeedIndicator (seed i).1 x) ^ 2) ≤
      (∑ i ∈ s, weight G U seed i) ^ 2 +
        (∑ i ∈ s, ∑ j ∈ s, twoLink G U i j *
          (weight G U seed i * weight G U seed j)) +
        (1 + M * L * L * b) * (∑ i ∈ s, weight G U seed i) := by
  classical
  have hw (i : ι) : 0 ≤ weight G U seed i := by unfold weight; positivity
  have hpair (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s)
      (hd : Disjoint (U i) (U j)) :
      average (fun x => G.normalizedSeedIndicator (seed i).1 x *
        G.normalizedSeedIndicator (seed j).1 x) =
      dyadic ((Nat.card (Links G (U i) (U j)) : ℤ) - 1) *
        weight G U seed i * weight G U seed j :=
    normalizedSelectedSeed_pair G _ _ hG hd
      (ambient_connected_m142 G U seed i (hconn i hi))
      (ambient_connected_m142 G U seed j (hconn j hj))
      (seed i) (seed j) (htwo i hi) (htwo j hj) (hdegree i hi) (hdegree j hj)
  apply weighted_sum_second_moment_le_kernel s _ (weight G U seed) (Exceptional G U)
    (twoLink G U)
  · exact fun i hi x => (G.normalizedSeedIndicator_bounds (seed i).1 x).1
  · exact fun i hi x => (G.normalizedSeedIndicator_bounds (seed i).1 x).2
  · exact fun i hi => G.average_normalizedSeedIndicator (seed i).1
  · exact fun i _ j _ => twoLink_nonneg G U i j
  · intro i hi j hj hij hex
    have hprod : 0 ≤ weight G U seed i * weight G U seed j := mul_nonneg (hw i) (hw j)
    by_cases hd : Disjoint (U i) (U j)
    · have hnot : ¬ (2 * Finite.density (fun x : G.CycleSpace => x ∈ G.zeroCutSpace (U i)) *
          Finite.density (fun x : G.CycleSpace => x ∈ G.zeroCutSpace (U j)) <
          Finite.density (fun x : G.CycleSpace =>
            x ∈ G.zeroCutSpace (U i) ∧ x ∈ G.zeroCutSpace (U j))) := fun h => hex ⟨hd, h⟩
      have hcut := zeroCut_pair_exact G (U i) (U j) hG hd
        (ambient_connected_m142 G U seed i (hconn i hi))
        (ambient_connected_m142 G U seed j (hconn j hj))
      have hfactor : dyadic ((Nat.card (Links G (U i) (U j)) : ℤ) - 1) ≤ 2 := by
        have hle := le_of_not_gt hnot
        rw [hcut] at hle
        have hpos := mul_pos (zeroCut_density_pos_m142 G (U i)) (zeroCut_density_pos_m142 G (U j))
        nlinarith
      have hcard := card_le_two_of_dyadic hfactor
      rw [hpair i hi j hj hd, mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hprod
      by_cases h2 : Nat.card (Links G (U i) (U j)) = 2
      · have hk : twoLink G U i j = 1 := (twoLink_eq_one_iff G U i j).mpr ⟨hij, hd, h2⟩
        rw [hk]
        linarith
      · have hk := twoLink_nonneg G U i j
        have hone : dyadic ((Nat.card (Links G (U i) (U j)) : ℤ) - 1) ≤ 1 := by
          unfold dyadic
          apply zpow_le_one_of_nonpos₀ (by norm_num)
          omega
        linarith
    · have hz : average (fun x => G.normalizedSeedIndicator (seed i).1 x *
          G.normalizedSeedIndicator (seed j).1 x) = 0 :=
        normalizedIndicator_joint_eq_zero _ _ _ _
          (G.selectedSeed_overlap_incompatible (U i) (U j) (seed i) (seed j)
            (hconn i hi) (hconn j hj) (htwo i hi) (htwo j hj)
            (hdegree i hi) (hdegree j hj) (fun h => hij (hinj i hi j hj h)) hd)
      rw [hz]
      exact mul_nonneg (by linarith [twoLink_nonneg G U i j]) hprod
  · intro i hi
    let T := s.filter (fun j => i ≠ j ∧ Exceptional G U i j)
    have hT (j : ι) (hj : j ∈ T) : j ∈ s ∧ i ≠ j ∧ Exceptional G U i j :=
      Finset.mem_filter.mp hj
    have hpack : ∀ F ⊆ T, (∀ j ∈ F, ∀ k ∈ F, j ≠ k → Disjoint (U j) (U k)) →
        F.card ≤ L := by
      intro F hFT hdisj
      have hp := G.exceptional_cycle_packing_card_le (U i) (seed i).1.1
        (htwo i hi) (seed i).2 (hdegree i hi) U F hG
        (ambient_connected_m142 G U seed i (hconn i hi))
        (fun j hj => ambient_connected_m142 G U seed j (hconn j (hT j (hFT hj)).1))
        (fun j hj => (hT j (hFT hj)).2.2.1) hdisj
      apply (hp ?_).trans (hlen i hi)
      intro j hj
      have he (A : Finset G.Vertex) : DisjointRegionCuts.ZeroCut G A =
          fun x : G.CycleSpace => x ∈ G.zeroCutSpace A := by
        funext x
        exact propext (G.mem_zeroCutSpace_iff A x).symm
      simpa only [he] using (hT j (hFT hj)).2.2.2
    have hloadT (v : G.Vertex) :
        (∑ j ∈ T, if v ∈ U j then weight G U seed j else 0) ≤ b := by
      apply le_trans _ (hload v)
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro j hj hn
      split_ifs
      · exact hw j
      · exact le_refl 0
    have hrow := exceptional_row_le_of_packing T U L L (weight G U seed)
      (fun j => average (fun x => G.normalizedSeedIndicator (seed i).1 x *
        G.normalizedSeedIndicator (seed j).1 x)) (weight G U seed i) M b
      (hw i) hM hb (fun j hj => hw j)
      (fun j hj => by
        obtain ⟨v⟩ := (hconn j (hT j hj).1).nonempty
        exact ⟨v.1, v.2⟩)
      (fun j hj => hlen j (hT j hj).1) hpack hloadT
      (fun j hj => by
        rw [hpair i hi j (hT j hj).1 (hT j hj).2.2.1]
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hlinks i hi j (hT j hj).1
            (hT j hj).2.1 (hT j hj).2.2) (hw i)) (hw j)
        simpa [mul_comm, mul_left_comm, mul_assoc] using h)
    rw [mul_comm (weight G U seed i)] at hrow
    apply le_trans (le_of_eq ?_) hrow
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> rfl
theorem twoLink_weight_ge (s : Finset ι) (L : ℕ) (M b : ℝ)
    (hG : G.toSimpleGraph.Connected)
    (hconn : ∀ i ∈ s,
      ((G.selectedGraph (seed i).1.1).induce (↑(U i) : Set G.Vertex)).Connected)
    (htwo : ∀ i ∈ s, ∀ v ∈ U i, G.selectedDegree (seed i).1.1 v = 2)
    (hdegree : ∀ i ∈ s, ∀ v ∈ U i, G.degree v ≤ 3)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, (seed i).1 = (seed j).1 → i = j)
    (hlen : ∀ i ∈ s, (U i).card ≤ L)
    (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hload : ∀ v, (∑ i ∈ s, if v ∈ U i then weight G U seed i else 0) ≤ b)
    (hlinks : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Exceptional G U i j →
      dyadic ((Nat.card (Links G (U i) (U j)) : ℤ) - 1) ≤ M)
    (hzero : 1 / 2 ≤ Finite.density (fun x : G.CycleSpace =>
      ∀ i ∈ s, ¬ G.SelectedSeed (seed i).1 x)) :
    (∑ i ∈ s, weight G U seed i) ^ 2 -
        (1 + M * L * L * b) * (∑ i ∈ s, weight G U seed i) ≤
      ∑ i ∈ s, ∑ j ∈ s, twoLink G U i j *
        (weight G U seed i * weight G U seed j) := by
  classical
  have hz : (fun x : G.CycleSpace => ∀ i ∈ s, ¬ G.SelectedSeed (seed i).1 x) =
      fun x => (∑ i ∈ s, G.normalizedSeedIndicator (seed i).1 x) = 0 := by
    funext x
    apply propext
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun i hi => (G.normalizedSeedIndicator_bounds (seed i).1 x).1)]
    apply forall₂_congr
    intro i hi
    exact (normalizedIndicator_eq_zero_iff _ _ (by positivity)
      (lt_of_lt_of_le (by positivity) (G.selectedSeed_probability_ge (seed i).1)) x).symm
  rw [hz] at hzero
  apply kernel_weight_ge (fun x => ∑ i ∈ s, G.normalizedSeedIndicator (seed i).1 x)
    _ _ _ ?_ ?_ hzero
  · simp only [average_sum, G.average_normalizedSeedIndicator, weight]
  · exact second_moment_le G U seed s L M b hG hconn htwo hdegree hinj hlen hM hb hload hlinks
end Erdos1016.PolynomialBound.TwoLinkMoment
end
end
section
noncomputable section
namespace Erdos1016.Strong
section MomentError
theorem moment_error (s : ℕ) (hs : 26000 ≤ s) (hb : 7000*s ≤ 2^((s-1)/800)) :
    (2:ℝ)^(s/2) * ↑(384*s) * ↑(384*s) * ((3 / 2 : ℝ) * ↑(384*s) * (1 / 2 : ℝ) ^ s) +
      ↑(384*s) * (3 * (2 : ℝ)^(2*(s/32))) * ((3 / 2 : ℝ) * ↑(384*s) * (1 / 2 : ℝ) ^ s) ≤
      1 / 1000 := by
  let m := (s-1)/800
  have hL : (↑(384*s) : ℝ) ≤ 2^m := by
    exact_mod_cast (show 384*s ≤ 2^m by unfold m; omega)
  have hT : (2 : ℝ)^(2*(s/32)) ≤ 2^(s/2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : 1 ≤ (2 : ℝ)^m := one_le_pow₀ (by norm_num)
  have h : (2 : ℝ)^(s/2) * (2^m)^3 * (1 / 2 : ℝ)^s ≤ 1 / 6000 := by
    rw [one_div_pow, ← pow_mul, ← pow_add, mul_one_div, div_le_div_iff₀ (by positivity)
      (by norm_num), one_mul]
    calc
      _ ≤ (2 : ℝ)^(s/2 + m*3) * 2^13 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by unfold m; omega)
  calc
    _ ≤ (2:ℝ)^(s/2) * 2^m * 2^m * (3/2 * 2^m * (1/2)^s) +
        2^m * (3 * 2^(s/2)) * (3/2 * 2^m * (1/2)^s) * 2^m := by
      apply add_le_add
      · gcongr
      · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h1)
        gcongr
    _ ≤ _ := by linarith only [h]
end MomentError
section MomentRows
open Direct FiniteMultiGraph PolynomialBound.TwoLinkMoment Finset
theorem moment_rows (G : FiniteMultiGraph) {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (U : ι → Finset G.Vertex) (w : ι → ℝ) (L s : ℕ) (b : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hb : 0 ≤ b) (hu : BallUpper G s)
    (hlen : ∀ i ∈ A, (U i).card ≤ L)
    (hload : ∀ v, (∑ i ∈ A, if v ∈ U i then w i else 0) ≤ b)
    (hnear : ∀ i ∈ A, ∀ j ∈ A, Disjoint (U i) (U j) →
      Nat.card (SeedPairCorrelation.Links G (U i) (U j)) = 2 →
      ∃ x ∈ U i, ∃ y ∈ U j, Near G ∅ (2*(s/32)) x y) :
    (∑ i ∈ A, ∑ j ∈ A, twoLink G U i j * (w i * w j)) ≤
      (L : ℝ) * (3 * (2:ℝ)^(2*(s/32))) * b * (∑ i ∈ A, w i) := by
  classical
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  let T := A.filter (fun j => twoLink G U i j = 1)
  let H := (U i).biUnion (cloud G ∅ (2*(s/32)))
  have hc : H.card ≤ L * (3 * 2^(2*(s/32))) := calc
    _ ≤ ∑ x ∈ U i, (cloud G ∅ (2*(s/32)) x).card := card_biUnion_le
    _ ≤ ∑ _ ∈ U i, 3 * 2^(2*(s/32)) := sum_le_sum fun x _ => hu x
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (3 * 2^(2*(s/32))) (hlen i hi)
  have hm : (∑ j ∈ T, w j) ≤ H.card * b := by
    apply PackingCover.mass_le_vertex_load T U H w b (fun j _ => hw j)
    · intro j hj
      obtain ⟨hj, h⟩ := mem_filter.mp hj
      obtain ⟨_, hd, hl⟩ := (twoLink_eq_one_iff G U i j).mp h
      obtain ⟨x, hx, y, hy, hxy⟩ := hnear i hi j hj hd hl
      exact ⟨y, mem_inter.mpr ⟨mem_biUnion.mpr ⟨x, hx, mem_cloud.mpr hxy⟩, hy⟩⟩
    · intro v _
      refine le_trans ?_ (hload v)
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro j _ _
      exact ite_nonneg (hw j) le_rfl
  calc
    _ = (∑ j ∈ T, w j) * w i := by
      unfold T
      rw [sum_mul, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      rcases twoLink_eq_zero_or_one G U i j with h | h <;> simp [h, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (hm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hb)) (hw i)
end MomentRows
section Moment
open BoundaryDecay Proof Nonbacktracking FiniteMultiGraph InducedSimpleRealization
open InducedCycleAvoidance SeedFamilyAvoidance SeedPairCorrelation PolynomialBound.TwoLinkMoment
private theorem moment_bound {μ p q R : ℝ} (h : μ ^ 2 - (1 + p) * μ ≤ R)
    (hR : R ≤ q * μ) (he : p + q ≤ 1 / 1000) : μ ≤ 1001 / 1000 := by
  by_contra! hμ
  have hp : 0 < μ := by linarith
  linarith only [h, hR, mul_le_mul_of_nonneg_right he hp.le, mul_pos (sub_pos.mpr hμ) hp]
theorem moment (G : FiniteMultiGraph) (P K : Finset G.Vertex) (s : ℕ)
    (hloop : ∀ e ∈ G.internalEdges K, G.src e ≠ G.dst e)
    (hsimple : ∀ e ∈ G.internalEdges K, ∀ f ∈ G.internalEdges K,
      ((G.src e = G.src f ∧ G.dst e = G.dst f) ∨
        (G.src e = G.dst f ∧ G.dst e = G.src f)) → e = f)
    (hG : G.toSimpleGraph.Connected) (hc : ∀ v, G.degree v = 3)
    (hs : 26000 ≤ s) (hb : 7000*s ≤ 2^((s-1)/800)) (hp : K ⊆ Pᶜ)
    (hmax : ∀ v, (graph G K hloop hsimple).degree v ≤ 3)
    (hg : ShortWalks.GirthGreater (graph G K hloop hsimple).toSimpleGraph (2*s))
    (hlinks : LocalLinks G K s) (hu : BallUpper G s)
    (hq : 1/2 < G.regionForestProbability Pᶜ) :
    (∑ ell ∈ Finset.Icc 1 (384*s),
      SimpleRunWeight.cycleWordMassAtLength (graph G K hloop hsimple) ell) ≤
      (1001/1000 : ℝ) := by
  classical
  let H := graph G K hloop hsimple
  let L := 384*s
  let A := LengthIndexedFamily.family H L
  let U := InducedCycleAvoidance.region G K hloop hsimple
  let z := seed G K hloop hsimple
  have hlen : ∀ i ∈ A, (U i).card ≤ L := by
    intro i hi
    change (cycleRegion G K hloop hsimple (LengthIndexedFamily.cycle H i)).card ≤ L
    rw [cycleRegion_card, LengthIndexedFamily.cycle_length]
    exact ((LengthIndexedFamily.mem_family_iff H L i).mp hi).2
  have hcut (i : LengthIndexedFamily.Index H) : (G.cutEdges (U i)).card ≤ (U i).card :=
    G.cutEdges_card_le_of_two_regular _ _ (cycleSeed_degree G K hloop hsimple _)
      (z i).2 (fun v _ => (hc v).le)
  have hlocal (i : LengthIndexedFamily.Index H) (hi : i ∈ A)
      (j : LengthIndexedFamily.Index H) (hj : j ∈ A) (hd : Disjoint (U i) (U j)) :=
    hlinks (U i) (U j) (cycleRegion_subset G K hloop hsimple _)
      (cycleRegion_subset G K hloop hsimple _) hd (hlen i hi) (hlen j hj) (hcut i) (hcut j)
  have hload := vertex_load_le G K hloop hsimple hmax (2*s) L s hg (by omega) le_rfl
  rw [regionForestProbability_eq_density] at hq
  have hE : G.internalEdges K ⊆ G.internalEdges Pᶜ := by
    intro e he
    simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨hp he.1, hp he.2⟩
  have hzero := hq.le.trans (forest_density_le_avoidance G K hloop hsimple L _ hE)
  have h := twoLink_weight_ge G U z A L ((2:ℝ)^(s/2)) _ hG
    (fun _ _ => cycleSeed_connected G K hloop hsimple _)
    (fun _ _ => cycleSeed_degree G K hloop hsimple _)
    (fun _ _ v _ => (hc v).le)
    (fun _ _ _ _ he => LengthIndexedFamily.cycle_injective H
      (cycleSeed_injective G K hloop hsimple he))
    hlen (by positivity) (by positivity) hload
    (fun i hi j hj _ he => by
      rw [← dyadic_nat]
      apply dyadic_mono
      by_cases h2 : 2 ≤ Nat.card (Links G (U i) (U j))
      · have := (hlocal i hi j hj he.1 h2).1
        omega
      · omega) hzero
  have hR := moment_rows G A U (weight G U z) L s _
    (fun _ => by unfold weight; positivity) (by positivity) hu hlen hload
    (fun i hi j hj hd h2 => (hlocal i hi j hj hd h2.ge).2)
  rw [← LengthIndexedFamily.total_weight]
  simpa only [A, H, L, U, z, weight_eq] using moment_bound h hR (moment_error s hs hb)
end Moment
end Erdos1016.Strong
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.FiniteMultiGraph
local instance (p : Prop) : Decidable p := Classical.propDecidable p
theorem internalCycleSpace_nontrivial_of_not_forest (G : FiniteMultiGraph)
    (U : Finset G.Vertex)
    (h : ¬ G.IsForestWord (G.restrictEdges (G.internalEdges U) (fun _ => 1))) :
    ∃ z : G.internalCycleSpace U, z ≠ 0 := by
  obtain ⟨z, hn, hs⟩ := G.exists_even_support_of_not_forest _ h
  have hz : z ∈ G.internalCycleSpace U := by
    intro e he
    by_contra hne
    have hh := hs e hne
    simp [restrictEdges, he] at hh
  refine ⟨⟨z, hz⟩, ?_⟩
  intro hzero
  exact hn (congrArg (fun w : G.internalCycleSpace U => w.1.1) hzero)
theorem shortCyclicRegion_of_internal_card (G : FiniteMultiGraph)
    (P U : Finset G.Vertex) (D : ℕ) (hout : U ⊆ Pᶜ) (hsize : U.card ≤ D)
    (hconn : (G.toSimpleGraph.induce (↑U : Set G.Vertex)).Connected)
    (hcyc : ¬ G.IsForestWord (G.restrictEdges (G.internalEdges U) (fun _ => 1)))
    (hedges : U.card ≤ (G.internalEdges U).card)
    (hmax : ∀ v ∈ U, G.degree v ≤ 3) : G.ShortCyclicRegion P D U := by
  refine ⟨hout, hsize, hconn, G.internalCycleSpace_nontrivial_of_not_forest U hcyc, ?_⟩
  have hsum := G.sum_region_degree U
  have hb : (∑ v ∈ U, G.degree v) ≤ 3 * U.card := by
    calc
      _ ≤ ∑ _v ∈ U, 3 := Finset.sum_le_sum hmax
      _ = _ := by simp [Nat.mul_comm]
  omega
theorem loop_shortCyclicRegion (G : FiniteMultiGraph) (P : Finset G.Vertex)
    (D : ℕ) (hD : 1 ≤ D) (e : G.Edge) (he : G.src e = G.dst e)
    (hout : G.src e ∉ P) (hmax : G.degree (G.src e) ≤ 3) :
    G.ShortCyclicRegion P D {G.src e} := by
  have hei : e ∈ G.internalEdges {G.src e} := by simp [internalEdges, ← he]
  apply G.shortCyclicRegion_of_internal_card P {G.src e} D
  · simpa using hout
  · simpa using hD
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨G.src e, by simp⟩, ?_⟩
    intro v
    have hv : v = ⟨G.src e, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp v.2)
    subst v
    rfl
  · intro hf
    exact hf.1 e (by simp [restrictEdges, hei]) he
  · simpa using Finset.card_pos.mpr ⟨e, hei⟩
  · intro v hv
    simpa only [Finset.mem_singleton.mp hv] using hmax
theorem parallel_shortCyclicRegion (G : FiniteMultiGraph) (P : Finset G.Vertex)
    (D : ℕ) (hD : 2 ≤ D) (e f : G.Edge) (hef : e ≠ f)
    (hloop : G.src e ≠ G.dst e)
    (hends : (G.src e = G.src f ∧ G.dst e = G.dst f) ∨
      (G.src e = G.dst f ∧ G.dst e = G.src f))
    (hout : G.src e ∉ P ∧ G.dst e ∉ P)
    (hmax : ∀ v ∈ ({G.src e, G.dst e} : Finset G.Vertex), G.degree v ≤ 3) :
    G.ShortCyclicRegion P D {G.src e, G.dst e} := by
  have hei : e ∈ G.internalEdges {G.src e, G.dst e} := by simp [internalEdges]
  have hfi : f ∈ G.internalEdges {G.src e, G.dst e} := by
    rcases hends with h | h <;> simp [internalEdges, ← h.1, ← h.2]
  have hcard : ({G.src e, G.dst e} : Finset G.Vertex).card = 2 := by simp [hloop]
  apply G.shortCyclicRegion_of_internal_card P {G.src e, G.dst e} D
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [hout]
  · omega
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨G.src e, by simp⟩, ?_⟩
    rintro ⟨v, hv⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · rfl
    · apply SimpleGraph.Adj.reachable
      exact ⟨hloop, e, Or.inl ⟨rfl, rfl⟩⟩
  · intro hf
    exact hef (hf.2.1 e f (by simp [restrictEdges, hei]) (by simp [restrictEdges, hfi]) hends)
  · have hsub : ({e, f} : Finset G.Edge) ⊆ G.internalEdges {G.src e, G.dst e} := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have h := Finset.card_le_card hsub
    simpa [hef, hcard] using h
  · exact hmax
theorem retained_no_loops (G : FiniteMultiGraph) (P S : Finset G.Vertex)
    (D : ℕ) (hD : 1 ≤ D) (hmax : ∀ v, G.degree v ≤ 3)
    (hhit : ∀ U, G.ShortCyclicRegion P D U → (S ∩ U).Nonempty) :
    ∀ e ∈ G.internalEdges (P ∪ S)ᶜ, G.src e ≠ G.dst e := by
  intro e he hl
  have hsrc := (Finset.mem_filter.mp he).2.1
  have hn : G.src e ∉ P ∧ G.src e ∉ S := by simpa using hsrc
  obtain ⟨v, hv⟩ := hhit _ (G.loop_shortCyclicRegion P D hD e hl hn.1 (hmax _))
  have h := Finset.mem_inter.mp hv
  exact hn.2 (Finset.mem_singleton.mp h.2 ▸ h.1)
theorem retained_simple (G : FiniteMultiGraph) (P S : Finset G.Vertex)
    (D : ℕ) (hD : 2 ≤ D) (hmax : ∀ v, G.degree v ≤ 3)
    (hhit : ∀ U, G.ShortCyclicRegion P D U → (S ∩ U).Nonempty) :
    ∀ e ∈ G.internalEdges (P ∪ S)ᶜ, ∀ f ∈ G.internalEdges (P ∪ S)ᶜ,
      ((G.src e = G.src f ∧ G.dst e = G.dst f) ∨
        (G.src e = G.dst f ∧ G.dst e = G.src f)) → e = f := by
  intro e he f hf hends
  by_contra hne
  have hs := (Finset.mem_filter.mp he).2.1
  have ht := (Finset.mem_filter.mp he).2.2
  have hsn : G.src e ∉ P ∧ G.src e ∉ S := by simpa using hs
  have htn : G.dst e ∉ P ∧ G.dst e ∉ S := by simpa using ht
  have hl := G.retained_no_loops P S D (by omega) hmax hhit e he
  obtain ⟨v, hv⟩ := hhit _ (G.parallel_shortCyclicRegion P D hD e f hne hl hends
    ⟨hsn.1, htn.1⟩ (fun v _ => hmax v))
  have h := Finset.mem_inter.mp hv
  rcases Finset.mem_insert.mp h.2 with hv | hv
  · exact hsn.2 (hv ▸ h.1)
  · exact htn.2 (Finset.mem_singleton.mp hv ▸ h.1)
end Erdos1016.FiniteMultiGraph
end
end
section
noncomputable section
namespace Erdos1016.Strong
section Forest
open FiniteMultiGraph InducedSimpleRealization Finset
theorem scale_bound (s : ℕ) (hs : 26000 ≤ s) : 7000*s ≤ 2^((s-1)/800) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s < 26800
    · exact le_trans (b := 2^28) (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    have ht := ih (s-800) (by omega) (by omega)
    rw [show (s-1)/800 = (s-800-1)/800 + 1 by omega, pow_succ]
    omega

def SupplyBound : Prop :=
  ∀ (G : PhysicalGraph) (s : ℕ), 26000 ≤ s →
    7000*s ≤ 2^((s-1)/800) → (∀ v, G.degree v ≤ 3) →
    Nonbacktracking.ShortWalks.GirthGreater G.toSimpleGraph (2*s) →
    0 < G.vertexCount → G.vertexCount ≤ 2^(5*(s/2)+6) →
    Nonbacktracking.degreeDeficit G * (2:ℝ)^(s/10) ≤ G.vertexCount →
    (1001/1000 : ℝ) < ∑ ell ∈ Finset.Icc 1 (384*s), Proof.SimpleRunWeight.cycleWordMassAtLength G ell

theorem marked (supply : SupplyBound) (G : FiniteMultiGraph) (P : Finset G.Vertex) (s : ℕ)
    (hG : G.toSimpleGraph.Connected) (hc : ∀ v, G.degree v = 3)
    (hs : 26000 ≤ s) (hlo : 2^(5*(s/2)) ≤ G.cycleRank)
    (hhi : G.cycleRank < 2^(5*(s/2)+5)) (hp : P.card ≤ 2^(s/8 + 1)) :
    G.regionForestProbability Pᶜ ≤ 1/2 + 1/(2:ℝ)^(s/8 + 1) := by
  classical
  by_contra! hq
  have hb := scale_bound s hs
  have hm (v) := (hc v).le
  obtain ⟨S, hit, hv, hd⟩ := packing G P s hG hc hs hb hlo hp hq
  obtain ⟨K, hk, hkpos, hdk, hu, hl⟩ := geometry G (P ∪ S)ᶜ s hG hc hs hb
    (long_of_hit G P S s hc hit) hv hd
  have hit' (U) (hU : G.ShortCyclicRegion P (2*s) U) : (Kᶜ ∩ U).Nonempty := by
    obtain ⟨v, hv⟩ := hit U hU
    obtain ⟨hvS, hvU⟩ := mem_inter.mp hv
    exact ⟨v, mem_inter.mpr ⟨mem_compl.mpr fun h =>
      mem_compl.mp (hk h) (mem_union_right _ hvS), hvU⟩⟩
  have hP : K ⊆ Pᶜ := fun _ h => mem_compl.mpr fun he =>
    mem_compl.mp (hk h) (mem_union_left _ he)
  let A := (P ∪ Kᶜ)ᶜ
  have eq : A = K := by
    ext v
    simp only [A, mem_compl, mem_union, not_or, not_not]
    exact ⟨And.right, fun h => ⟨mem_compl.mp (hP h), h⟩⟩
  have hloop := G.retained_no_loops P Kᶜ (2*s) (by omega) hm hit'
  have hsimple := G.retained_simple P Kᶜ (2*s) (by omega) hm hit'
  let J := graph G A hloop hsimple
  have maxJ := max_degree_three G A hloop hsimple hm
  have girth := G.retained_girth P Kᶜ (2*s) hloop hsimple hm hit'
  have hvJ : J.vertexCount = K.card := (graph_vertexCount G A hloop hsimple).trans
    (congrArg Finset.card eq)
  have size : J.vertexCount ≤ 2^(5*(s/2)+6) := by
    have o := (G.marked_order_bounds ∅ hG hm (fun v _ => hc v)).2
    rw [card_empty] at o
    have hK : K.card ≤ G.vertexCount := (card_le_univ K).trans_eq (by simp [FiniteMultiGraph.Vertex])
    rw [show 5*(s/2)+6 = 5*(s/2)+5+1 by omega, pow_succ]
    omega
  have deficit : Nonbacktracking.degreeDeficit J * (2:ℝ)^(s/10) ≤ J.vertexCount := by
    rw [degreeDeficit_eq_cut G A hloop hsimple (fun v _ => hc v), hvJ, eq]
    exact hdk
  have lower := supply J s hs hb maxJ girth (hvJ.symm ▸ hkpos) size deficit
  exact (not_le_of_gt lower) (moment G P A s hloop hsimple hG hc hs hb
    (eq.symm ▸ hP) maxJ girth (eq.symm ▸ hl) hu
    ((lt_add_of_pos_right _ (by positivity)).trans hq))
end Forest
end Erdos1016.Strong
end
end

open Erdos1016

open Erdos1016.Nonbacktracking Erdos1016.Proof

private theorem mass_formula (G : PhysicalGraph) (s : ℕ) :
    (∑ k ∈ Finset.Icc 1 (384*s),
      (Nat.card (CycleWordsAtLength G k) : ℝ) * (1/2)^k) =
    ∑ k ∈ Finset.Icc 1 (384*s), SimpleRunWeight.cycleWordMassAtLength G k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.card_eq_fintype_card]
  rfl
open scoped Classical

private noncomputable def endpointDegree (G : PhysicalGraph) (x : G.Word) (v : G.Vertex) : ℕ :=
  (Finset.univ.filter fun e => x e ≠ 0 ∧ (G.src e = v ∨ G.dst e = v)).card

private noncomputable def edgeEndpointSet (G : PhysicalGraph) (x : G.Word) : Finset G.Vertex :=
  Finset.univ.filter fun v => ∃ e, x e ≠ 0 ∧ (G.src e = v ∨ G.dst e = v)

private def edgeCycle (G : PhysicalGraph) (x : G.Word) : Prop :=
  x ≠ 0 ∧ G.boundary x = 0 ∧
    ((G.selectedGraph x).induce (edgeEndpointSet G x : Set G.Vertex)).Connected ∧
    ∀ v ∈ edgeEndpointSet G x, endpointDegree G x v = 2

private theorem sameFilter {α : Type} {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    {s : Finset α} (h : p = q) : s.filter p = s.filter q := by
  ext e
  rw [Finset.mem_filter, Finset.mem_filter, h]

private theorem endpointDegree_eq (G : PhysicalGraph) (x : G.Word) (v : G.Vertex) :
    endpointDegree G x v = G.selectedDegree x v := by
  unfold endpointDegree PhysicalGraph.selectedDegree
  apply congrArg Finset.card
  apply sameFilter
  rfl

private theorem edgeEndpointSet_eq (G : PhysicalGraph) (x : G.Word) :
    edgeEndpointSet G x = G.usedVertices x := by
  unfold edgeEndpointSet PhysicalGraph.usedVertices
  apply sameFilter
  rfl

private theorem edgeCycle_eq (G : PhysicalGraph) : edgeCycle G = G.IsCycleWord := by
  funext x
  unfold edgeCycle PhysicalGraph.IsCycleWord
  rw [edgeEndpointSet_eq]
  simp only [endpointDegree_eq]

private theorem supply_formula (G : PhysicalGraph) (s : ℕ) :
    ((∀ v, endpointDegree G 1 v ≤ 3) →
      (∑ v, (3 - (endpointDegree G 1 v : ℝ))) * 2^(s/10) ≤ G.vertexCount →
      (1001/1000 : ℝ) < ∑ k ∈ Finset.Icc 1 (384*s),
        (Nat.card {x : Subtype (edgeCycle G) // G.wordLength x.val = k} : ℝ) * (1/2)^k) ↔
    ((∀ v, G.degree v ≤ 3) →
      degreeDeficit G * 2^(s/10) ≤ G.vertexCount →
      (1001/1000 : ℝ) < ∑ k ∈ Finset.Icc 1 (384*s),
        SimpleRunWeight.cycleWordMassAtLength G k) := by
  rw [edgeCycle_eq]
  change ((∀ v, endpointDegree G 1 v ≤ 3) →
      (∑ v, (3 - (endpointDegree G 1 v : ℝ))) * 2^(s/10) ≤ G.vertexCount →
      (1001/1000 : ℝ) < ∑ k ∈ Finset.Icc 1 (384*s),
        (Nat.card (CycleWordsAtLength G k) : ℝ) * (1/2)^k) ↔ _
  rw [mass_formula]
  simp only [endpointDegree_eq, degreeDeficit, PhysicalGraph.degree]
  rfl

open Finset

private theorem cubic_degree (G : FiniteMultiGraph) (v : G.Vertex) :
    G.degree v = (univ.filter fun e => G.src e = v).card +
      (univ.filter fun e => G.dst e = v).card := by
  simp [FiniteMultiGraph.degree, FiniteMultiGraph.selectedDegree]

private theorem forest_count (G : FiniteMultiGraph) (P : Finset G.Vertex) :
    G.regionForestProbability Pᶜ =
    ((univ.filter fun x : G.CycleSpace => ∀ y : G.CycleSpace,
      (∀ e, y.val e ≠ 0 → G.src e ∉ P ∧ G.dst e ∉ P ∧ x.val e ≠ 0) → y.val = 0).card : ℝ) /
      2^G.cycleRank := by
  classical
  have edges (x : G.EdgeWord) (e : G.Edge) :
      G.restrictEdges (G.internalEdges Pᶜ) x e ≠ 0 ↔
        G.src e ∉ P ∧ G.dst e ∉ P ∧ x e ≠ 0 := by
    by_cases ha : G.src e ∈ P <;> by_cases hb : G.dst e ∈ P <;>
      simp [FiniteMultiGraph.restrictEdges, FiniteMultiGraph.internalEdges, ha, hb]
  unfold FiniteMultiGraph.regionForestProbability
  simp only [G.isForestWord_iff_no_even_support, edges]

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_erdos_1016_R2.H2 := by
  intro h
  have supply : Strong.SupplyBound := by
    intro G s hs hb hm hg hv hhi hd
    refine (supply_formula G s).mp ?_ hm hd
    exact fun hm' hd' => h G.vertexCount G.edgeCount G.src G.dst G.selectedGraph G.noLoops G.simple
      (fun _ _ _ => Iff.rfl) s hs hb hm' hg hv hhi hd'
  intro n m a b J ha hc hd K hk
  let G : FiniteMultiGraph := ⟨n, m, a, b⟩
  have eJ : J = G.toSimpleGraph := by
    ext u v
    exact ha u v
  subst J
  have eK : K = G.CycleSpace := by
    ext x
    exact hk x
  subst K
  refine fun s hs hlo hhi P hp => ?_
  have hdeg (v : G.Vertex) : G.degree v = 3 := (cubic_degree G v).trans (hd v)
  have hbound := Strong.marked supply G P s hc hdeg hs hlo hhi hp
  rw [forest_count] at hbound
  exact hbound
