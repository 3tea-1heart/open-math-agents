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
namespace Erdos1016.Nonbacktracking.FiniteTwoCore
local instance twoCoreDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V)
def degreeWithin (S : Finset V) (v : V) : ℕ :=
  (S.filter fun w => J.Adj v w).card
def cubicDeficit (S : Finset V) : ℤ :=
  3 * (S.card : ℤ) - ∑ v ∈ S, (degreeWithin J S v : ℤ)
theorem degreeWithin_le_degree (S : Finset V) (v : V) :
    degreeWithin J S v ≤ J.degree v := by
  unfold degreeWithin
  apply Finset.card_le_card
  intro w hw
  exact (SimpleGraph.mem_neighborFinset J v w).2 (Finset.mem_filter.1 hw).2
theorem induce_degree_eq_degreeWithin (S : Finset V) (v : V) (hv : v ∈ S) :
    (J.induce (↑S : Set V)).degree ⟨v, hv⟩ = degreeWithin J S v := by
  classical
  unfold degreeWithin SimpleGraph.degree
  simp only [SimpleGraph.neighborFinset_eq_filter, SimpleGraph.induce]
  apply Finset.card_bij (fun w _ => w.1)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_attach] at hw
    rcases hw with ⟨_, hadj⟩
    simp only [Finset.mem_filter]
    exact ⟨w.2, by simpa [SimpleGraph.induce] using hadj⟩
  · intro a ha b hb hab
    exact Subtype.ext hab
  · intro w hw
    rcases Finset.mem_filter.1 hw with ⟨hwS, hadj⟩
    refine ⟨⟨w, hwS⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_attach]
    exact ⟨Finset.mem_univ _, by simpa [SimpleGraph.induce] using hadj⟩
def MinTwo (S : Finset V) : Prop :=
  ∀ v ∈ S, 2 ≤ degreeWithin J S v
private theorem degreeWithin_mono_m32 {A B : Finset V} (hAB : A ⊆ B) (v : V) :
    degreeWithin J A v ≤ degreeWithin J B v := by
  unfold degreeWithin
  apply Finset.card_le_card
  intro w hw
  rcases Finset.mem_filter.1 hw with ⟨hwA, hadj⟩
  exact Finset.mem_filter.2 ⟨hAB hwA, hadj⟩
private theorem minTwo_union {A B : Finset V}
    (hA : MinTwo J A) (hB : MinTwo J B) : MinTwo J (A ∪ B) := by
  intro v hv
  rcases Finset.mem_union.1 hv with hvA | hvB
  · exact (hA v hvA).trans (degreeWithin_mono_m32 J (Finset.subset_union_left) v)
  · exact (hB v hvB).trans (degreeWithin_mono_m32 J (Finset.subset_union_right) v)
theorem exists_maximal (U : Finset V) :
    ∃ C ⊆ U, MinTwo J C ∧ ∀ A ⊆ U, MinTwo J A → A ⊆ C := by
  let candidates := U.powerset.filter (MinTwo J)
  have hne : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [candidates, MinTwo]
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image candidates Finset.card hne
  have hC' := Finset.mem_filter.1 hC
  have hCU : C ⊆ U := Finset.mem_powerset.1 hC'.1
  have hmin : MinTwo J C := hC'.2
  refine ⟨C, hCU, hmin, ?_⟩
  intro A hAU hA
  have hAcan : A ∈ candidates := Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 hAU, hA⟩
  have hUnionCan : A ∪ C ∈ candidates := Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 (Finset.union_subset hAU hCU), minTwo_union J hA hmin⟩
  have hsize : (A ∪ C).card ≤ C.card := hmax (A ∪ C) hUnionCan
  have hEq : C = A ∪ C :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_right hsize
  intro v hv
  have : v ∈ A ∪ C := Finset.mem_union_left C hv
  rw [hEq]
  exact this
def vertices (U : Finset V) : Finset V :=
  Classical.choose (exists_maximal J U)
theorem vertices_subset (U : Finset V) : vertices J U ⊆ U :=
  (Classical.choose_spec (exists_maximal J U)).1
theorem vertices_minTwo (U : Finset V) : MinTwo J (vertices J U) :=
  (Classical.choose_spec (exists_maximal J U)).2.1
theorem maximal (U A : Finset V) (hAU : A ⊆ U) (hA : MinTwo J A) :
    A ⊆ vertices J U :=
  (Classical.choose_spec (exists_maximal J U)).2.2 A hAU hA
inductive Peeling (C : Finset V) : Finset V → Prop
  | done : Peeling C C
  | remove {S : Finset V} {v : V}
      (hvc : v ∉ C) (hv : v ∈ S) (hdeg : degreeWithin J S v < 2)
      (tail : Peeling C (S.erase v)) : Peeling C S
end Erdos1016.Nonbacktracking.FiniteTwoCore
end
end
section
noncomputable section
namespace Erdos1016.Proof.CoreCycleSpace
open Nonbacktracking Nonbacktracking.FiniteTwoCore BoundaryDecay
local instance evenSupportDecidable (p : Prop) : Decidable p := Classical.propDecidable p
theorem usedVertices_minTwo (G : PhysicalGraph) (x : G.CycleSpace) :
    MinTwo G.toSimpleGraph (G.usedVertices x.1) := by
  intro v hv
  have hpos : 0 < G.selectedDegree x.1 v := by
    apply Finset.card_pos.mpr
    obtain ⟨e, he, hi⟩ := (mem_usedVertices x.1 _).mp hv
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hi⟩⟩
  have heven : 2 ∣ G.selectedDegree x.1 v := by
    apply (ZMod.natCast_eq_zero_iff _ 2).mp
    rw [← boundary_eq_selectedDegree_cast]
    exact congrFun x.2 v
  have htwo : 2 ≤ G.selectedDegree x.1 v := by
    obtain ⟨k, hk⟩ := heven
    omega
  have hsub : (G.selectedGraph x.1).neighborSet v ⊆
      (↑((G.usedVertices x.1).filter fun w => G.toSimpleGraph.Adj v w) : Set G.Vertex) := by
    intro w hw
    obtain ⟨e, he, hends⟩ := hw
    have hwused : w ∈ G.usedVertices x.1 := by
      apply (mem_usedVertices x.1 _).mpr
      refine ⟨e, he, ?_⟩
      rcases hends with h | h
      · exact Or.inr h.2
      · exact Or.inl h.1
    exact Finset.mem_filter.mpr ⟨hwused, ⟨e, one_ne_zero, hends⟩⟩
  have hcount := Set.ncard_le_ncard hsub
  rw [← selectedDegree_eq_neighbor_ncard, Set.ncard_coe_finset] at hcount
  exact htwo.trans hcount
theorem usedVertices_subset_core (G : PhysicalGraph) (x : G.CycleSpace) :
    G.usedVertices x.1 ⊆ vertices G.toSimpleGraph Finset.univ :=
  maximal G.toSimpleGraph Finset.univ _ (Finset.subset_univ _) (usedVertices_minTwo G x)
end Erdos1016.Proof.CoreCycleSpace
end
end
section
noncomputable section
namespace Erdos1016.Proof.TwoCorePathGeometry
open Erdos1016.Nonbacktracking.FiniteTwoCore
local instance corePathDecidable (p : Prop) : Decidable p := Classical.propDecidable p
private theorem degreeWithin_mono_m34 {V : Type*} [Fintype V] [DecidableEq V]
    (J : SimpleGraph V) {A B : Finset V} (hAB : A ⊆ B) (v : V) :
    degreeWithin J A v ≤ degreeWithin J B v := by
  exact Finset.card_le_card (Finset.filter_subset_filter _ hAB)
theorem path_support_subset_twoCore
    {V : Type*} [Fintype V] [DecidableEq V]
    (J : SimpleGraph V) (region : Finset V)
    {u v : V} (p : J.Walk u v) (hp : p.IsPath)
    (hu : u ∈ vertices J region) (hv : v ∈ vertices J region)
    (hsupport : ∀ z ∈ p.support, z ∈ region) :
    ∀ z ∈ p.support, z ∈ vertices J region := by
  let C := vertices J region
  let A := C ∪ p.support.toFinset
  have hAreg : A ⊆ region := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact vertices_subset J region hz
    · exact hsupport z (List.mem_toFinset.mp hz)
  have hmin : MinTwo J A := by
    intro z hz
    by_cases hzC : z ∈ C
    · exact (vertices_minTwo J region z hzC).trans
        (degreeWithin_mono_m34 J Finset.subset_union_left z)
    · have hzpath : z ∈ p.support := by
        exact List.mem_toFinset.mp ((Finset.mem_union.mp hz).resolve_left hzC)
      obtain ⟨i, hi, hib⟩ := (SimpleGraph.Walk.mem_support_iff_exists_getVert).mp hzpath
      have hi0 : i ≠ 0 := by
        intro h
        have huz : u = z := by simpa [h] using hi
        exact hzC (huz ▸ hu)
      have hil : i < p.length := by
        have hine : i ≠ p.length := by
          intro h
          have hvz : v = z := by simpa [h] using hi
          exact hzC (hvz ▸ hv)
        omega
      have htwo := hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hil
      rw [hi] at htwo
      have hsub : p.toSubgraph.neighborSet z ⊆
          (↑(A.filter (fun w => J.Adj z w)) : Set V) := by
        intro w hw
        apply Finset.mem_coe.mpr
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr
          ((p.mem_verts_toSubgraph).mp (p.toSubgraph.edge_vert hw.symm))),
          p.toSubgraph.adj_sub hw⟩
      have hcard := Set.ncard_le_ncard hsub
      rw [htwo] at hcard
      rw [Set.ncard_coe_finset] at hcard
      simpa only [degreeWithin, Finset.sum_boole] using hcard
  have hAC := maximal J region A hAreg hmin
  intro z hz
  exact hAC (Finset.mem_union_right _ (List.mem_toFinset.mpr hz))
end Erdos1016.Proof.TwoCorePathGeometry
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
def networkDegree (N : Network V E) (v : V) : ℕ :=
  (Finset.univ.filter fun e => N.src e = v ∨ N.dst e = v).card
theorem networkDegree_eq_graph_degree (N : Network V E) (hs : SimpleNetwork N)
    (v : V) : networkDegree N v = N.graph.degree v := by
  classical
  let incident := Finset.univ.filter fun e : E => N.src e = v ∨ N.dst e = v
  let neigh := N.graph.neighborFinset v
  have hcard : incident.card = neigh.card := by
    refine Finset.card_bij (fun e _ => if N.src e = v then N.dst e else N.src e) ?_ ?_ ?_
    · intro e he
      have he' := (Finset.mem_filter.1 he).2
      by_cases hsrc : N.src e = v
      · simp only [hsrc, if_pos]
        rcases he' with h | h
        · exact (SimpleGraph.mem_neighborFinset N.graph v _).2
            ⟨e, Or.inl ⟨hsrc, rfl⟩⟩
        · exact False.elim (N.noLoops e (hsrc.trans h.symm))
      · have hdst : N.dst e = v := he'.resolve_left hsrc
        rw [SimpleGraph.mem_neighborFinset]
        simp only [hsrc, if_neg]
        exact ⟨e, Or.inr ⟨rfl, hdst⟩⟩
    · intro e he f hf hef
      have he' := (Finset.mem_filter.1 he).2
      have hf' := (Finset.mem_filter.1 hf).2
      by_cases hsrc : N.src e = v <;> by_cases hsrcf : N.src f = v
      · simp [hsrc, hsrcf] at hef
        apply hs e f
        exact Or.inl ⟨hsrc.trans hsrcf.symm, hef⟩
      · have hdstf : N.dst f = v := hf'.resolve_left hsrcf
        simp [hsrc, hsrcf] at hef
        apply hs e f
        exact Or.inr ⟨hsrc.trans hdstf.symm, hef⟩
      · have hdst : N.dst e = v := he'.resolve_left hsrc
        simp [hsrc, hsrcf] at hef
        apply hs e f
        exact Or.inr ⟨hef, hdst.trans hsrcf.symm⟩
      · have hdst : N.dst e = v := he'.resolve_left hsrc
        have hdstf : N.dst f = v := hf'.resolve_left hsrcf
        simp [hsrc, hsrcf] at hef
        apply hs e f
        exact Or.inl ⟨hef, hdst.trans hdstf.symm⟩
    · intro w hw
      have hadj := (SimpleGraph.mem_neighborFinset N.graph v w).1 hw
      rcases hadj with ⟨e, h | h⟩
      · refine ⟨e, ?_, ?_⟩
        · simp [incident, h.1, h.2]
        · simp [h.1, h.2]
      · refine ⟨e, ?_, ?_⟩
        · simp [incident, h.1, h.2]
        · have hwv : w ≠ v := by
            intro heq
            apply N.noLoops e
            rw [h.1, heq, h.2]
          simpa [h.1, hwv]
  unfold networkDegree
  simpa [incident, neigh, SimpleGraph.card_neighborFinset_eq_degree] using hcard
theorem physical_degree_eq (N : Network V E) (hs : SimpleNetwork N) (v : V) :
    (physicalize N hs).degree (Fintype.equivFin V v) = networkDegree N v := by
  simp only [PhysicalGraph.degree, PhysicalGraph.selectedDegree, ne_eq, one_ne_zero,
    not_false_eq_true, true_and, PhysicalGraph.incident, physicalize, networkDegree,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Fintype.sum_equiv (Fintype.equivFin E).symm _ _ (fun e => by
    simp [(Fintype.equivFin V).injective.eq_iff])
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
namespace Erdos1016.Nonbacktracking
open scoped BigOperators
local instance stationarityDecidable (p : Prop) : Decidable p := Classical.propDecidable p
end Erdos1016.Nonbacktracking
end
end
section
noncomputable section
open Erdos1016.BoundaryTrace Erdos1016.BoundaryDecay
namespace Erdos1016.Nonbacktracking.FiniteTwoCore
local instance finiteTwoCorePhysicalDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p
variable {V E : Type*} [Fintype V] [Fintype E]
def insideSimple (N : Network V E) (S : Finset V)
    (hs : BoundaryDecay.SimpleNetwork N) :
    BoundaryDecay.SimpleNetwork (Network.Shore.inside N S) := by
  intro e f h
  rcases h with h | h
  · have hef := hs e.1 f.1
      (Or.inl ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩)
    exact Subtype.ext hef
  · have hef := hs e.1 f.1
      (Or.inr ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩)
    exact Subtype.ext hef
def inducedNetwork (G : PhysicalGraph) (S : Finset G.Vertex) :=
  Network.Shore.inside G.traceNetwork S
def inducedNetworkSimple (G : PhysicalGraph) (S : Finset G.Vertex) :
    BoundaryDecay.SimpleNetwork (inducedNetwork G S) :=
  insideSimple G.traceNetwork S (by
    intro e f h
    apply G.simple e f
    rcases h with h | h
    · exact Or.inl ⟨h.1, h.2⟩
    · exact Or.inr ⟨h.1, h.2⟩)
def inducedPhysical (G : PhysicalGraph) (S : Finset G.Vertex) : PhysicalGraph :=
  BoundaryDecay.physicalize (inducedNetwork G S) (inducedNetworkSimple G S)
theorem original_degree_eq_graph_degree (G : PhysicalGraph) (v : G.Vertex) :
    G.degree v = G.toSimpleGraph.degree v := by
  rw [← G.traceNetwork_graph]
  have hs : BoundaryDecay.SimpleNetwork G.traceNetwork :=
    fun e f h => G.simple e f h
  have hnet :
      BoundaryDecay.networkDegree G.traceNetwork v = G.traceNetwork.graph.degree v :=
    BoundaryDecay.networkDegree_eq_graph_degree G.traceNetwork hs v
  have hdeg : G.degree v = BoundaryDecay.networkDegree G.traceNetwork v := by
    unfold BoundaryDecay.networkDegree PhysicalGraph.degree PhysicalGraph.selectedDegree
    apply congrArg Finset.card
    congr 1
    ext e
    simp [PhysicalGraph.traceNetwork, PhysicalGraph.incident]
  exact hdeg.trans hnet
theorem inducedPhysical_degree_eq (G : PhysicalGraph) (S : Finset G.Vertex)
    (v : Network.Shore.InsideVertex S) :
    (inducedPhysical G S).degree
      (Fintype.equivFin (Network.Shore.InsideVertex S) v) =
        degreeWithin G.toSimpleGraph S v.1 := by
  let N := inducedNetwork G S
  let hs := inducedNetworkSimple G S
  have hphys := BoundaryDecay.physical_degree_eq N hs v
  have hnet := BoundaryDecay.networkDegree_eq_graph_degree N hs v
  have hgraph : N.graph = G.toSimpleGraph.induce (↑S : Set G.Vertex) := by
    rw [← G.traceNetwork_graph]
    exact Network.Shore.inside_graph_eq_induce G.traceNetwork S
  change (BoundaryDecay.physicalize N hs).degree _ = _
  rw [hphys, hnet, hgraph]
  exact induce_degree_eq_degreeWithin G.toSimpleGraph S v.1 v.2
def maximalPhysicalCore (G : PhysicalGraph) : Finset G.Vertex :=
  vertices G.toSimpleGraph Finset.univ
def inducedPhysicalGraphIso (G : PhysicalGraph) (S : Finset G.Vertex) :
    (inducedNetwork G S).graph ≃g (inducedPhysical G S).toSimpleGraph where
  toEquiv := (BoundaryDecay.physicalReindex (inducedNetwork G S)
    (inducedNetworkSimple G S)).vertices
  map_rel_iff' := by
    intro u v
    rw [← PhysicalGraph.traceNetwork_graph]
    exact (BoundaryDecay.physicalReindex (inducedNetwork G S)
      (inducedNetworkSimple G S)).graph_adj_iff u v
theorem maximalPhysicalCore_minDegree (G : PhysicalGraph) :
    ∀ v, 2 ≤ (inducedPhysical G (maximalPhysicalCore G)).degree v := by
  intro w
  let e := Fintype.equivFin (Network.Shore.InsideVertex (maximalPhysicalCore G))
  let v := e.symm w
  have hdeg := inducedPhysical_degree_eq G (maximalPhysicalCore G) v
  have hmin : 2 ≤ degreeWithin G.toSimpleGraph (maximalPhysicalCore G) v.1 := by
    simpa [maximalPhysicalCore] using
      vertices_minTwo G.toSimpleGraph Finset.univ v.1 v.2
  rw [← hdeg] at hmin
  exact (e.apply_symm_apply w) ▸ hmin
theorem maximalPhysicalCore_degree_le_three (G : PhysicalGraph)
    (hmax : ∀ v, G.degree v ≤ 3) :
    ∀ v, (inducedPhysical G (maximalPhysicalCore G)).degree v ≤ 3 := by
  intro w
  let e := Fintype.equivFin (Network.Shore.InsideVertex (maximalPhysicalCore G))
  let v := e.symm w
  have hdeg := inducedPhysical_degree_eq G (maximalPhysicalCore G) v
  have hcore := degreeWithin_le_degree G.toSimpleGraph (maximalPhysicalCore G) v.1
  have hbound : degreeWithin G.toSimpleGraph (maximalPhysicalCore G) v.1 ≤ 3 := by
    calc
      degreeWithin G.toSimpleGraph (maximalPhysicalCore G) v.1 ≤
          G.toSimpleGraph.degree v.1 := hcore
      _ = G.degree v.1 := (original_degree_eq_graph_degree G v.1).symm
      _ ≤ 3 := hmax v.1
  rw [← hdeg] at hbound
  exact (e.apply_symm_apply w) ▸ hbound
end Erdos1016.Nonbacktracking.FiniteTwoCore
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.ShortProof.CycleCore
open BoundaryTrace BoundaryDecay Nonbacktracking.FiniteTwoCore
local instance cycleCoreDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : PhysicalGraph)
abbrev core : Finset G.Vertex := maximalPhysicalCore G
abbrev coreNetwork := inducedNetwork G (core G)
abbrev corePhysical := inducedPhysical G (core G)
theorem nonzero_edge_in_core (x : G.CycleSpace) (e : G.Edge) (he : x.1 e ≠ 0) :
    G.src e ∈ core G ∧ G.dst e ∈ core G := by
  have h := Proof.CoreCycleSpace.usedVertices_subset_core G x
  exact ⟨h ((mem_usedVertices x.1 _).mpr ⟨e, he, Or.inl rfl⟩),
    h ((mem_usedVertices x.1 _).mpr ⟨e, he, Or.inr rfl⟩)⟩
def restrictCycle : G.CycleSpace →ₗ[F₂] (coreNetwork G).CycleSpace where
  toFun x := ⟨fun e => x.1 e.1, by
    rw [LinearMap.mem_ker]
    funext v
    let f : G.Edge → F₂ := fun e =>
      (if G.src e = v.1 then x.1 e else 0) + (if G.dst e = v.1 then x.1 e else 0)
    have hzero : (∑ e : {e : G.Edge // ¬ (G.src e ∈ core G ∧ G.dst e ∈ core G)}, f e.1) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      have hx : x.1 e.1 = 0 := by
        by_contra hx
        exact e.2 (nonzero_edge_in_core G x e.1 hx)
      simp [f, hx]
    have hsum := Fintype.sum_subtype_add_sum_subtype
      (fun e : G.Edge => G.src e ∈ core G ∧ G.dst e ∈ core G) f
    rw [hzero, add_zero] at hsum
    rw [Network.boundary_apply, ← Finset.sum_add_distrib]
    calc
      _ = ∑ e : Network.Shore.InsideEdge G.traceNetwork (core G), f e.1 := by
        apply Finset.sum_congr rfl
        intro e he
        simp [coreNetwork, inducedNetwork, Network.Shore.inside,
          PhysicalGraph.traceNetwork, Subtype.ext_iff, f]
      _ = G.boundary x.1 v.1 := hsum
      _ = 0 := congrFun x.2 v.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def extendWord (y : (coreNetwork G).Word) : G.Word := fun e =>
  if he : G.src e ∈ core G ∧ G.dst e ∈ core G then y ⟨e, he⟩ else 0
theorem extendWord_even (y : (coreNetwork G).CycleSpace) : G.boundary (extendWord G y.1) = 0 := by
  funext v
  let f : G.Edge → F₂ := fun e =>
    (if G.src e = v then extendWord G y.1 e else 0) +
    (if G.dst e = v then extendWord G y.1 e else 0)
  have hzero : (∑ e : {e : G.Edge // ¬ (G.src e ∈ core G ∧ G.dst e ∈ core G)}, f e.1) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    simp [f, extendWord, e.2]
  have hsum := Fintype.sum_subtype_add_sum_subtype
    (fun e : G.Edge => G.src e ∈ core G ∧ G.dst e ∈ core G) f
  rw [hzero, add_zero] at hsum
  change (∑ e, f e) = 0
  rw [← hsum]
  by_cases hv : v ∈ core G
  · calc
      _ = (coreNetwork G).boundary y.1 ⟨v, hv⟩ := by
        rw [Network.boundary_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e he
        simp [f, extendWord, e.2, coreNetwork, inducedNetwork,
          Network.Shore.inside, PhysicalGraph.traceNetwork, Subtype.ext_iff]
      _ = 0 := congrFun y.2 ⟨v, hv⟩
  · apply Finset.sum_eq_zero
    intro e he
    have hs : G.src e.1 ≠ v := by intro h; exact hv (h ▸ e.2.1)
    have hd : G.dst e.1 ≠ v := by intro h; exact hv (h ▸ e.2.2)
    simp [f, hs, hd]
def networkCycleEquiv : G.CycleSpace ≃ₗ[F₂] (coreNetwork G).CycleSpace where
  toFun := restrictCycle G
  invFun y := ⟨extendWord G y.1, extendWord_even G y⟩
  left_inv x := by
    apply Subtype.ext; funext e
    change (if he : G.src e ∈ core G ∧ G.dst e ∈ core G then x.1 e else 0) = x.1 e
    split_ifs with he
    · rfl
    · by_contra hn
      exact he (nonzero_edge_in_core G x e (Ne.symm hn))
  right_inv y := by
    apply Subtype.ext; funext e
    change (if he : G.src e.1 ∈ core G ∧ G.dst e.1 ∈ core G then y.1 ⟨e.1, he⟩ else 0) = y.1 e
    split_ifs with he
    · rfl
    · exact (he e.2).elim
  map_add' := (restrictCycle G).map_add
  map_smul' := (restrictCycle G).map_smul
def realizationCycleEquiv : (coreNetwork G).CycleSpace ≃ₗ[F₂] (corePhysical G).CycleSpace where
  toEquiv := physicalCycleEquiv (coreNetwork G) (inducedNetworkSimple G (core G))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def physicalCycleEquiv : G.CycleSpace ≃ₗ[F₂] (corePhysical G).CycleSpace :=
  (networkCycleEquiv G).trans (realizationCycleEquiv G)
theorem cycleRank_preserved : (corePhysical G).cycleRank = G.cycleRank :=
  (physicalCycleEquiv G).symm.finrank_eq
theorem core_connected (hG : G.IsConnected) (hne : (core G).Nonempty) :
    (G.toSimpleGraph.induce (↑(core G) : Set G.Vertex)).Connected := by
  refine { nonempty := ⟨⟨hne.choose, hne.choose_spec⟩⟩, preconnected := ?_ }
  intro u v
  obtain ⟨p, hp, _⟩ := hG.exists_path_of_dist u.1 v.1
  have hs := Proof.TwoCorePathGeometry.path_support_subset_twoCore
    G.toSimpleGraph Finset.univ p hp u.2 v.2 (fun _ _ => Finset.mem_univ _)
  let f : G.toSimpleGraph.induce {z | z ∈ p.support} →g
      G.toSimpleGraph.induce (↑(core G) : Set G.Vertex) := {
    toFun := fun z => ⟨z.1, hs z.1 z.2⟩
    map_rel' := fun h => h }
  exact (p.connected_induce_support.preconnected
    ⟨u.1, p.start_mem_support⟩ ⟨v.1, p.end_mem_support⟩).map f
theorem physical_connected (hG : G.IsConnected) (hne : (core G).Nonempty) :
    (corePhysical G).IsConnected := by
  have h := core_connected G hG hne
  have hn : (coreNetwork G).graph.Connected := by
    simpa only [coreNetwork, inducedNetwork, Network.Shore.inside_graph_eq_induce,
      PhysicalGraph.traceNetwork_graph] using h
  exact hn.map (inducedPhysicalGraphIso G (core G)).toHom
    (inducedPhysicalGraphIso G (core G)).surjective
end Erdos1016.ShortProof.CycleCore
end
end
set_option maxHeartbeats 1000000 in
section
noncomputable section
namespace Erdos1016.ShortProof.CycleCore
open BoundaryTrace BoundaryDecay Nonbacktracking.FiniteTwoCore
local instance markedCoreDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : PhysicalGraph)
def vertexLabels : Network.Shore.InsideVertex (core G) ≃ (corePhysical G).Vertex :=
  Fintype.equivFin _
def edgeLabels : Network.Shore.InsideEdge G.traceNetwork (core G) ≃ (corePhysical G).Edge :=
  Fintype.equivFin _
def vertexBack (v : (corePhysical G).Vertex) : G.Vertex := ((vertexLabels G).symm v).1
def edgeBack (e : (corePhysical G).Edge) : G.Edge := ((edgeLabels G).symm e).1
@[simp] lemma vertexBack_src (e : (corePhysical G).Edge) :
    vertexBack G ((corePhysical G).src e) = G.src (edgeBack G e) := by
  simp only [vertexBack, vertexLabels, edgeBack, edgeLabels, corePhysical,
    inducedPhysical, inducedNetwork, physicalize, Network.Shore.inside, PhysicalGraph.traceNetwork]
  exact congrArg Subtype.val ((Fintype.equivFin _).symm_apply_apply _)
@[simp] lemma vertexBack_dst (e : (corePhysical G).Edge) :
    vertexBack G ((corePhysical G).dst e) = G.dst (edgeBack G e) := by
  simp only [vertexBack, vertexLabels, edgeBack, edgeLabels, corePhysical,
    inducedPhysical, inducedNetwork, physicalize, Network.Shore.inside, PhysicalGraph.traceNetwork]
  exact congrArg Subtype.val ((Fintype.equivFin _).symm_apply_apply _)
@[simp] lemma physicalCycleEquiv_edge (x : G.CycleSpace) (e : (corePhysical G).Edge) :
    (physicalCycleEquiv G x).1 e = x.1 (edgeBack G e) := rfl
def marks (P : Finset G.Vertex) : Finset (corePhysical G).Vertex :=
  Finset.univ.filter fun v => vertexBack G v ∈ P
@[simp] lemma mem_marks (P : Finset G.Vertex) (v : (corePhysical G).Vertex) :
    v ∈ marks G P ↔ vertexBack G v ∈ P := by simp [marks]
def markedVertexEquiv (P : Finset G.Vertex) (hP : P ⊆ core G) :
    {v // v ∈ P} ≃ {v // v ∈ marks G P} where
  toFun v := ⟨vertexLabels G ⟨v.1, hP v.2⟩, by simp [vertexBack, v.2]⟩
  invFun v := ⟨vertexBack G v.1, (mem_marks G P v.1).mp v.2⟩
  left_inv v := by apply Subtype.ext; simp [vertexBack]
  right_inv v := by apply Subtype.ext; simp [vertexBack]
def asMultigraph (H : PhysicalGraph) : FiniteMultiGraph where
  vertexCount := H.vertexCount
  edgeCount := H.edgeCount
  src := H.src
  dst := H.dst
def physicalMultigraphEquiv (H : PhysicalGraph) : H.CycleSpace ≃ₗ[F₂] (asMultigraph H).CycleSpace where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def multigraphCycleEquiv : (asMultigraph G).CycleSpace ≃ₗ[F₂]
    (asMultigraph (corePhysical G)).CycleSpace :=
  (physicalMultigraphEquiv G).symm.trans
    ((physicalCycleEquiv G).trans (physicalMultigraphEquiv (corePhysical G)))
@[simp] lemma multigraphCycleEquiv_edge (x : (asMultigraph G).CycleSpace)
    (e : (corePhysical G).Edge) :
    (multigraphCycleEquiv G x).1 e = x.1 (edgeBack G e) := rfl
def regionWord (H : PhysicalGraph) (P : Finset H.Vertex) (x : (asMultigraph H).CycleSpace) :
    (asMultigraph H).EdgeWord :=
  (asMultigraph H).restrictEdges ((asMultigraph H).internalEdges Pᶜ) x.1
lemma regionForestProbability_eq_density (H : PhysicalGraph) (P : Finset H.Vertex) :
    (asMultigraph H).regionForestProbability Pᶜ =
      Finite.density (fun x : (asMultigraph H).CycleSpace =>
        (asMultigraph H).IsForestWord (regionWord H P x)) := by
  unfold FiniteMultiGraph.regionForestProbability Finite.density Finite.count regionWord
  have hc : (Fintype.card (asMultigraph H).CycleSpace : ℝ) =
      (2 : ℝ) ^ (asMultigraph H).cycleRank := by
    exact_mod_cast (asMultigraph H).cycleSpace_card
  rw [hc]
  simp only [Finset.sum_boole]
end Erdos1016.ShortProof.CycleCore
end
end
section
noncomputable section
namespace Erdos1016.ExactMaximumSupport.CubicReduction
open ShortProof.CycleCore
open BoundaryDecay
variable (G : PhysicalGraph)
theorem asMultigraph_selectedDegree (x : G.Word) (v : G.Vertex) :
    (asMultigraph G).selectedDegree x v = G.selectedDegree x v := by
  classical
  let S := Finset.univ.filter fun e : G.Edge => x e ≠ 0 ∧ G.src e = v
  let T := Finset.univ.filter fun e : G.Edge => x e ≠ 0 ∧ G.dst e = v
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro e hs ht
    exact G.noLoops e
      ((Finset.mem_filter.mp hs).2.2.trans (Finset.mem_filter.mp ht).2.2.symm)
  have hs : (asMultigraph G).selectedDegree x v = S.card + T.card := by
    simp only [FiniteMultiGraph.selectedDegree, asMultigraph]
    have h1 : (Finset.univ.filter (fun e : G.Edge => x e ≠ 0)).filter (fun e => G.src e = v) = S := by
      ext e; simp [S, Finset.mem_filter]
    have h2 : (Finset.univ.filter (fun e : G.Edge => x e ≠ 0)).filter (fun e => G.dst e = v) = T := by
      ext e; simp [T, Finset.mem_filter]
    exact congrArg₂ (· + ·) (congrArg Finset.card h1) (congrArg Finset.card h2)
  rw [hs, ← Finset.card_union_of_disjoint hd]
  unfold PhysicalGraph.selectedDegree
  congr 1
  ext e
  simp [S, T, PhysicalGraph.incident, and_or_left]
theorem asMultigraph_selectedGraph (x : G.Word) :
    (asMultigraph G).selectedGraph x = G.selectedGraph x := by
  ext u v
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    exact (G.selectedGraph x).ne_of_adj h
theorem usedVertices_iff_selectedDegree_pos (x : G.Word) (v : G.Vertex) :
    v ∈ G.usedVertices x ↔ 0 < G.selectedDegree x v := by
  classical
  simp [PhysicalGraph.usedVertices, PhysicalGraph.selectedDegree,
    Finset.card_pos, Finset.Nonempty]
private theorem reachable_used (x : G.Word) {u v : G.Vertex}
    (p : (G.selectedGraph x).Walk u v)
    (hu : u ∈ G.usedVertices x) (hv : v ∈ G.usedVertices x) :
    ((G.selectedGraph x).induce (↑(G.usedVertices x) : Set G.Vertex)).Reachable
      ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u w v huw p ih =>
    have hw : w ∈ G.usedVertices x := by
      obtain ⟨e, he, h | h⟩ := huw
      · exact (mem_usedVertices x w).2 ⟨e, he, Or.inr h.2⟩
      · exact (mem_usedVertices x w).2 ⟨e, he, Or.inl h.1⟩
    obtain ⟨q⟩ := ih hw hv
    have hadj : ((G.selectedGraph x).induce
        (↑(G.usedVertices x) : Set G.Vertex)).Adj ⟨u, hu⟩ ⟨w, hw⟩ := huw
    exact ⟨q.cons hadj⟩
theorem asMultigraph_isCycleWord_iff (x : G.Word) :
    (asMultigraph G).IsCycleWord x ↔ G.IsCycleWord x := by
  classical
  constructor
  · intro hx
    have hconn : ((G.selectedGraph x).induce
        (↑(G.usedVertices x) : Set G.Vertex)).Connected := by
      have hne := usedVertices_nonempty_of_ne_zero x hx.1
      refine { nonempty := ⟨⟨hne.choose, hne.choose_spec⟩⟩, preconnected := ?_ }
      intro u v
      have hu := (usedVertices_iff_selectedDegree_pos G x u.1).1 u.2
      have hv := (usedVertices_iff_selectedDegree_pos G x v.1).1 v.2
      rw [← asMultigraph_selectedDegree G] at hu hv
      have hp := hx.2.2 u.1 v.1 hu hv
      rw [asMultigraph_selectedGraph G] at hp
      obtain ⟨p⟩ := hp
      exact reachable_used G x p u.2 v.2
    refine ⟨hx.1, hx.boundary_eq_zero, hconn, ?_⟩
    intro v hv
    have hpos := (usedVertices_iff_selectedDegree_pos G x v).1 hv
    have hd := hx.2.1 v
    rw [asMultigraph_selectedDegree G] at hd
    omega
  · intro hx
    refine ⟨hx.1, ?_, ?_⟩
    · intro v
      rw [show (asMultigraph G).selectedDegree x v = G.selectedDegree x v from
        asMultigraph_selectedDegree G x v]
      by_cases hv : v ∈ G.usedVertices x
      · exact Or.inr (hx.2.2.2 v hv)
      · exact Or.inl (selectedDegree_zero_of_not_used x v hv)
    · intro u v hu hv
      rw [show (asMultigraph G).selectedDegree x u = G.selectedDegree x u from
        asMultigraph_selectedDegree G x u] at hu
      rw [show (asMultigraph G).selectedDegree x v = G.selectedDegree x v from
        asMultigraph_selectedDegree G x v] at hv
      have hu' := (usedVertices_iff_selectedDegree_pos G x u).2 hu
      have hv' := (usedVertices_iff_selectedDegree_pos G x v).2 hv
      have hp := hx.2.2.1.preconnected ⟨u, hu'⟩ ⟨v, hv'⟩
      let incl : (G.selectedGraph x).induce (↑(G.usedVertices x) : Set G.Vertex) →g
          G.selectedGraph x :=
        { toFun := Subtype.val, map_rel' := fun h => h }
      rw [asMultigraph_selectedGraph G]
      exact hp.map incl
def physicalCycleEquiv : G.CycleWord ≃
    {x : (asMultigraph G).EdgeWord // (asMultigraph G).IsCycleWord x} where
  toFun x := ⟨x.1, (asMultigraph_isCycleWord_iff G x.1).2 x.2⟩
  invFun x := ⟨x.1, (asMultigraph_isCycleWord_iff G x.1).1 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
end Erdos1016.ExactMaximumSupport.CubicReduction
end
end
section
noncomputable section
namespace Erdos1016.PhysicalGraph
def IsLinearForest (G : PhysicalGraph) (x : G.Word) : Prop :=
  G.IsForest x ∧ ∀ v, G.selectedDegree x v ≤ 2
def LinearForestWord (G : PhysicalGraph) (t : G.Demand) :=
  {x : G.Word // G.boundary x = t ∧ G.IsLinearForest x}
noncomputable instance linearForestWordFintype (G : PhysicalGraph) (t : G.Demand) :
    Fintype (G.LinearForestWord t) := by
  classical
  letI : Fintype G.Word := inferInstance
  haveI : Finite (G.LinearForestWord t) :=
    Finite.of_injective (fun x : G.LinearForestWord t => x.1) (by
      intro x y h
      exact Subtype.ext h)
  exact Fintype.ofFinite _
end Erdos1016.PhysicalGraph
end
end
section
noncomputable section
namespace Erdos1016.PhysicalGraph
abbrev RestrictedEdge (G : PhysicalGraph) (E : Finset G.Edge) := {e : G.Edge // e ∈ E}
abbrev RestrictedWord (G : PhysicalGraph) (E : Finset G.Edge) :=
  G.RestrictedEdge E → F₂
def restrictWord (G : PhysicalGraph) (E : Finset G.Edge) (x : G.Word) :
    G.RestrictedWord E := fun e => x e.1
def extendWord (G : PhysicalGraph) (E : Finset G.Edge) (x : G.RestrictedWord E) :
    G.Word := fun e => if h : e ∈ E then x ⟨e, h⟩ else 0
def extendWordLinear (G : PhysicalGraph) (E : Finset G.Edge) :
    G.RestrictedWord E →ₗ[F₂] G.Word where
  toFun := G.extendWord E
  map_add' x y := by
    funext e
    by_cases h : e ∈ E <;> simp [extendWord, h]
  map_smul' a x := by
    funext e
    by_cases h : e ∈ E <;> simp [extendWord, h]
def restrictedBoundary (G : PhysicalGraph) (E : Finset G.Edge) :
    G.RestrictedWord E →ₗ[F₂] G.Demand :=
  G.boundary.comp (G.extendWordLinear E)
abbrev RestrictedCycleSpace (G : PhysicalGraph) (E : Finset G.Edge) :=
  LinearMap.ker (G.restrictedBoundary E)
def restrictedCycleRank (G : PhysicalGraph) (E : Finset G.Edge) : ℕ :=
  Module.finrank F₂ (G.RestrictedCycleSpace E)
abbrev OutsideEdge (G : PhysicalGraph) (E : Finset G.Edge) :=
  {e : G.Edge // e ∉ E}
abbrev OutsideWord (G : PhysicalGraph) (E : Finset G.Edge) :=
  G.OutsideEdge E → F₂
def restrictOutsideWord (G : PhysicalGraph) (E : Finset G.Edge) (x : G.Word) :
    G.OutsideWord E := fun e => x e.1
def extendOutsideWord (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.OutsideWord E) : G.Word := fun e =>
  if h : e ∈ E then 0 else x ⟨e, h⟩
def extendOutsideLinear (G : PhysicalGraph) (E : Finset G.Edge) :
    G.OutsideWord E →ₗ[F₂] G.Word where
  toFun := G.extendOutsideWord E
  map_add' x y := by
    funext e
    by_cases h : e ∈ E <;> simp [extendOutsideWord, h]
  map_smul' a x := by
    funext e
    by_cases h : e ∈ E <;> simp [extendOutsideWord, h]
def outsideBoundary (G : PhysicalGraph) (E : Finset G.Edge) :
    G.OutsideWord E →ₗ[F₂] G.Demand :=
  G.boundary.comp (G.extendOutsideLinear E)
def restrictOutsideLinear (G : PhysicalGraph) (E : Finset G.Edge) :
    G.Word →ₗ[F₂] G.OutsideWord E where
  toFun := G.restrictOutsideWord E
  map_add' x y := by funext e; rfl
  map_smul' a x := by funext e; rfl
def outsideCycleProjection (G : PhysicalGraph) (E : Finset G.Edge) :
    G.CycleSpace →ₗ[F₂] G.OutsideWord E :=
  (G.restrictOutsideLinear E).comp G.CycleSpace.subtype
@[simp] theorem outsideCycleProjection_apply (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.CycleSpace) (e : G.OutsideEdge E) :
    G.outsideCycleProjection E x e = x.1 e.1 := rfl
def extendCycleLinear (G : PhysicalGraph) (E : Finset G.Edge) :
    G.RestrictedCycleSpace E →ₗ[F₂] G.CycleSpace :=
  LinearMap.codRestrict G.CycleSpace
    ((G.extendWordLinear E).comp (G.RestrictedCycleSpace E).subtype)
    (fun x => by
      change G.restrictedBoundary E x.1 = 0
      exact x.2)
theorem extend_restrict_of_outside_zero (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.Word) (hx : ∀ e, e ∉ E → x e = 0) :
    G.extendWord E (G.restrictWord E x) = x := by
  funext e
  by_cases he : e ∈ E
  · simp [extendWord, restrictWord, he]
  · simp [extendWord, he, hx e he]
theorem outsideCycleProjection_extendCycle (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.RestrictedCycleSpace E) : G.outsideCycleProjection E
      (G.extendCycleLinear E x) = 0 := by
  change G.restrictOutsideWord E (G.extendWord E x.1) = 0
  funext e
  simp [restrictOutsideWord, extendWord, e.2]
def restrictedCycleSpaceEquivOutsideKernel (G : PhysicalGraph) (E : Finset G.Edge) :
    G.RestrictedCycleSpace E ≃ₗ[F₂] LinearMap.ker (G.outsideCycleProjection E) where
  toFun x := ⟨G.extendCycleLinear E x, G.outsideCycleProjection_extendCycle E x⟩
  invFun y := ⟨G.restrictWord E y.1.1, by
    change G.boundary (G.extendWord E (G.restrictWord E y.1.1)) = 0
    have hout : ∀ e, e ∉ E → y.1.1 e = 0 := by
      intro e he
      have h := congrFun y.2 ⟨e, he⟩
      rw [G.outsideCycleProjection_apply] at h
      exact h
    rw [G.extend_restrict_of_outside_zero E y.1.1 hout]
    exact y.1.2⟩
  left_inv x := by
    apply Subtype.ext
    change G.restrictWord E (G.extendWord E x.1) = x.1
    funext e
    simp [restrictWord, extendWord]
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact G.extend_restrict_of_outside_zero E y.1.1 (by
      intro e he
      have h := congrFun y.2 ⟨e, he⟩
      rw [G.outsideCycleProjection_apply] at h
      exact h)
  map_add' x z := Subtype.ext (map_add (G.extendCycleLinear E) x z)
  map_smul' a x := Subtype.ext (map_smul (G.extendCycleLinear E) a x)
theorem outsideProjection_rank_add_restrictedCycleRank
    (G : PhysicalGraph) (E : Finset G.Edge) :
    Module.finrank F₂ (LinearMap.range (G.outsideCycleProjection E)) +
      G.restrictedCycleRank E = G.cycleRank := by
  have heq := (G.restrictedCycleSpaceEquivOutsideKernel E).finrank_eq
  unfold restrictedCycleRank PhysicalGraph.cycleRank
  rw [heq]
  exact LinearMap.finrank_range_add_finrank_ker (G.outsideCycleProjection E)
def restrictedSelectedGraph (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.RestrictedWord E) : SimpleGraph G.Vertex where
  Adj u v := ∃ e : G.RestrictedEdge E, x e ≠ 0 ∧
    ((G.src e.1 = u ∧ G.dst e.1 = v) ∨ (G.src e.1 = v ∧ G.dst e.1 = u))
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
    · exact G.noLoops e.1 (h.1.trans h.2.symm)
    · exact G.noLoops e.1 (h.1.trans h.2.symm)
def restrictedSelectedDegree (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.RestrictedWord E) (v : G.Vertex) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : G.RestrictedEdge E =>
    x e ≠ 0 ∧ G.incident e.1 v).card
def IsRestrictedLinearForest (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.RestrictedWord E) : Prop :=
  (G.restrictedSelectedGraph E x).IsAcyclic ∧
    ∀ v, G.restrictedSelectedDegree E x v ≤ 2
def RestrictedLinearForestWord (G : PhysicalGraph) (E : Finset G.Edge)
    (t : G.Demand) :=
  {x : G.RestrictedWord E // G.restrictedBoundary E x = t ∧
    G.IsRestrictedLinearForest E x}
noncomputable instance restrictedLinearForestWordFintype (G : PhysicalGraph)
    (E : Finset G.Edge) (t : G.Demand) : Fintype (G.RestrictedLinearForestWord E t) := by
  classical
  letI : Fintype (G.RestrictedWord E) := inferInstance
  haveI : Finite (G.RestrictedLinearForestWord E t) :=
    Finite.of_injective (fun x : G.RestrictedLinearForestWord E t => x.1) (by
      intro x y h
      exact Subtype.ext h)
  exact Fintype.ofFinite _
def restrictedWordLength (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.RestrictedWord E) : ℕ := by
  classical
  exact (Finset.univ.filter fun e => x e ≠ 0).card
def outsideWordLength (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.OutsideWord E) : ℕ := by
  classical
  exact (Finset.univ.filter fun e => x e ≠ 0).card
private theorem restrictedSupport_card_eq (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.Word) :
    (Finset.univ.filter fun e : G.RestrictedEdge E => x e.1 ≠ 0).card =
      ((G.edgeSupport x).filter (fun e => e ∈ E)).card := by
  classical
  let s : Finset (G.RestrictedEdge E) := Finset.univ.filter fun e => x e.1 ≠ 0
  let t : Finset G.Edge := (G.edgeSupport x).filter fun e => e ∈ E
  have himage : s.image Subtype.val = t := by
    ext e
    simp [s, t, PhysicalGraph.edgeSupport]
  calc
    s.card = (s.image Subtype.val).card := by
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext h)]
    _ = t.card := congrArg Finset.card himage
private theorem outsideSupport_card_eq (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.Word) :
    (Finset.univ.filter fun e : G.OutsideEdge E => x e.1 ≠ 0).card =
      ((G.edgeSupport x).filter (fun e => e ∉ E)).card := by
  classical
  let s : Finset (G.OutsideEdge E) := Finset.univ.filter fun e => x e.1 ≠ 0
  let t : Finset G.Edge := (G.edgeSupport x).filter fun e => e ∉ E
  have himage : s.image Subtype.val = t := by
    ext e
    simp [s, t, PhysicalGraph.edgeSupport]
  calc
    s.card = (s.image Subtype.val).card := by
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext h)]
    _ = t.card := congrArg Finset.card himage
theorem wordLength_partition (G : PhysicalGraph) (E : Finset G.Edge) (x : G.Word) :
    G.wordLength x = G.restrictedWordLength E (G.restrictWord E x) +
      G.outsideWordLength E (G.restrictOutsideWord E x) := by
  classical
  change (G.edgeSupport x).card =
    (Finset.univ.filter fun e : G.RestrictedEdge E => x e.1 ≠ 0).card +
      (Finset.univ.filter fun e : G.OutsideEdge E => x e.1 ≠ 0).card
  rw [restrictedSupport_card_eq G E x, outsideSupport_card_eq G E x]
  unfold PhysicalGraph.edgeSupport
  have hdisj : Disjoint
      ((Finset.univ.filter fun e : G.Edge => x e ≠ 0).filter fun e => e ∈ E)
      ((Finset.univ.filter fun e : G.Edge => x e ≠ 0).filter fun e => e ∉ E) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact he₂.2 he₁.2
  have hunion :
      ((Finset.univ.filter fun e : G.Edge => x e ≠ 0).filter fun e => e ∈ E) ∪
        ((Finset.univ.filter fun e : G.Edge => x e ≠ 0).filter fun e => e ∉ E) =
        Finset.univ.filter fun e : G.Edge => x e ≠ 0 := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hnotzero, _⟩ | ⟨hnotzero, _⟩) <;> exact hnotzero
    · intro hnotzero
      by_cases hE : e ∈ E
      · exact Or.inl ⟨hnotzero, hE⟩
      · exact Or.inr ⟨hnotzero, hE⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
theorem restrictedWordLength_le_edgeSetCard (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.RestrictedWord E) : G.restrictedWordLength E x ≤ E.card := by
  classical
  unfold restrictedWordLength
  simpa only [Fintype.card_coe] using
    (Finset.card_le_univ (Finset.univ.filter fun e : G.RestrictedEdge E => x e ≠ 0))
@[simp] theorem restrict_extendWord (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.RestrictedWord E) : G.restrictWord E (G.extendWord E x) = x := by
  funext e
  simp [restrictWord, extendWord]
theorem restrictedBoundary_eq_hostBoundary_extend
    (G : PhysicalGraph) (E : Finset G.Edge) (x : G.RestrictedWord E) :
    G.boundary (G.extendWord E x) = G.restrictedBoundary E x := by
  rfl
theorem extendWord_cycleSpace (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.RestrictedCycleSpace E) : G.extendWord E x.1 ∈ G.CycleSpace := by
  change G.boundary (G.extendWord E x.1) = 0
  rw [G.restrictedBoundary_eq_hostBoundary_extend]
  exact x.2
theorem restrictedSelectedGraph_le_host (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.Word) :
    G.restrictedSelectedGraph E (G.restrictWord E x) ≤ G.selectedGraph x := by
  intro u v h
  rcases h with ⟨e, he, h | h⟩
  · exact ⟨e.1, by simpa [restrictWord] using he, Or.inl h⟩
  · exact ⟨e.1, by simpa [restrictWord] using he, Or.inr h⟩
theorem restrictedCycleRank_le (G : PhysicalGraph) (E : Finset G.Edge) :
    G.restrictedCycleRank E ≤ G.cycleRank := by
  classical
  let f : ↥(G.RestrictedCycleSpace E) →ₗ[F₂] ↥G.CycleSpace :=
    LinearMap.codRestrict G.CycleSpace
      ((G.extendWordLinear E).comp (G.RestrictedCycleSpace E).subtype)
      (fun x => G.extendWord_cycleSpace E x)
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have h' : G.extendWord E x.1 = G.extendWord E y.1 :=
      congrArg Subtype.val h
    have := congrArg (G.restrictWord E) h'
    simpa using this
  exact LinearMap.finrank_le_finrank_of_injective hf
end Erdos1016.PhysicalGraph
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
namespace Erdos1016.Proof.PhysicalSimpleGraphDegreeBridge
open Erdos1016
open SimpleGraph
noncomputable def neighborFintype (G : PhysicalGraph) (v : G.Vertex) :
    Fintype (G.toSimpleGraph.neighborSet v) := by
  classical
  exact G.toSimpleGraph.neighborSetFintype v
def incidentEdges (G : PhysicalGraph) (v : G.Vertex) : Finset G.Edge := by
  classical
  exact Finset.univ.filter fun e => G.incident e v
private def other (G : PhysicalGraph) (v : G.Vertex) (e : G.Edge) : G.Vertex :=
  if G.src e = v then G.dst e else G.src e
private theorem other_adj (G : PhysicalGraph) (v : G.Vertex) (e : G.Edge)
    (he : G.incident e v) : G.toSimpleGraph.Adj v (other G v e) := by
  rcases he with hs | hd
  · refine ⟨e, by simp, Or.inl ⟨hs, ?_⟩⟩
    simp [other, hs]
  · have hne : G.src e ≠ v := by
      intro h
      exact G.noLoops e (h.trans hd.symm)
    refine ⟨e, by simp, Or.inr ⟨?_, hd⟩⟩
    simp [other, hne]
private theorem edge_eq_of_other_eq (G : PhysicalGraph) (v : G.Vertex)
    (e f : G.Edge) (he : G.incident e v) (hf : G.incident f v)
    (hout : other G v e = other G v f) : e = f := by
  rcases he with hs | hd
  · rcases hf with hs' | hd'
    · apply G.simple
      exact Or.inl ⟨hs.trans hs'.symm, by simpa [other, hs, hs'] using hout⟩
    · apply G.simple
      have hfne : G.src f ≠ v := by
        intro h
        exact G.noLoops f (h.trans hd'.symm)
      have h : G.dst e = G.src f := by simpa [other, hs, hfne] using hout
      exact Or.inr ⟨hs.trans hd'.symm, h⟩
  · rcases hf with hs' | hd'
    · apply G.simple
      have hne : G.src e ≠ v := by
        intro h
        exact G.noLoops e (h.trans hd.symm)
      have h : G.src e = G.dst f := by simpa [other, hne, hs'] using hout
      exact Or.inr ⟨h, hd.trans hs'.symm⟩
    · apply G.simple
      have hne : G.src e ≠ v := by
        intro h
        exact G.noLoops e (h.trans hd.symm)
      have hne' : G.src f ≠ v := by
        intro h
        exact G.noLoops f (h.trans hd'.symm)
      have h : G.src e = G.src f := by simpa [other, hne, hne'] using hout
      exact Or.inl ⟨h, hd.trans hd'.symm⟩
def incidentNeighborEquiv (G : PhysicalGraph) (v : G.Vertex)
    [Fintype (G.toSimpleGraph.neighborSet v)] :
    {e : G.Edge // e ∈ incidentEdges G v} ≃
      {w : G.Vertex // w ∈ G.toSimpleGraph.neighborFinset v} := by
  classical
  let f : {e : G.Edge // e ∈ incidentEdges G v} →
      {w : G.Vertex // w ∈ G.toSimpleGraph.neighborFinset v} := fun e =>
    ⟨other G v e.1, by
      have hi : G.incident e.1 v := (Finset.mem_filter.mp e.2).2
      exact (SimpleGraph.mem_neighborFinset _ _ _).2 (other_adj G v e.1 hi)⟩
  have hinj : Function.Injective f := by
    intro e f' h
    apply Subtype.ext
    apply edge_eq_of_other_eq G v e.1 f'.1
      ((Finset.mem_filter.mp e.2).2) ((Finset.mem_filter.mp f'.2).2)
    exact congrArg Subtype.val h
  have hsurj : Function.Surjective f := by
    intro w
    have hadj : G.toSimpleGraph.Adj v w.1 :=
      (SimpleGraph.mem_neighborFinset _ _ _).1 w.2
    rcases hadj with ⟨e, he, heq | heq⟩
    · refine ⟨⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl heq.1⟩⟩, ?_⟩
      apply Subtype.ext
      change other G v e = w.1
      simp [other, heq.1, heq.2]
    · refine ⟨⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr heq.2⟩⟩, ?_⟩
      apply Subtype.ext
      change other G v e = w.1
      have hne : G.src e ≠ v := by
        intro hh
        exact G.noLoops e (hh.trans heq.2.symm)
      change (if G.src e = v then G.dst e else G.src e) = w.1
      rw [if_neg hne]
      exact heq.1
  exact Equiv.ofBijective f ⟨hinj, hsurj⟩
theorem degree_eq_neighborFinset_card (G : PhysicalGraph) (v : G.Vertex)
    [Fintype (G.toSimpleGraph.neighborSet v)] :
    G.degree v = (G.toSimpleGraph.neighborFinset v).card := by
  classical
  have hcard := Fintype.card_congr (incidentNeighborEquiv G v)
  calc
    G.degree v = (incidentEdges G v).card := by
      unfold PhysicalGraph.degree PhysicalGraph.selectedDegree incidentEdges
      refine Finset.card_bij (fun e _ => e) ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [PhysicalGraph.incident] using he⟩
      · intro _ _ _ _ h
        exact h
      · intro e he
        have he' := (Finset.mem_filter.mp he).2
        exact ⟨e, by simpa [PhysicalGraph.incident] using he', rfl⟩
    _ = Fintype.card {e : G.Edge // e ∈ incidentEdges G v} :=
      (Fintype.card_coe (incidentEdges G v)).symm
    _ = Fintype.card {w : G.Vertex // w ∈ G.toSimpleGraph.neighborFinset v} := hcard
    _ = (G.toSimpleGraph.neighborFinset v).card := Fintype.card_coe _
end Erdos1016.Proof.PhysicalSimpleGraphDegreeBridge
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
namespace Erdos1016.PhysicalGraph
def restrictedEdgeEquiv (G : PhysicalGraph) (E : Finset G.Edge) :
    Fin E.card ≃ G.RestrictedEdge E := (Finset.equivFin E).symm
def restrictPhysical (G : PhysicalGraph) (E : Finset G.Edge) : PhysicalGraph where
  vertexCount := G.vertexCount
  edgeCount := E.card
  src i := G.src (G.restrictedEdgeEquiv E i).1
  dst i := G.dst (G.restrictedEdgeEquiv E i).1
  noLoops i := G.noLoops (G.restrictedEdgeEquiv E i).1
  simple i j h := by
    have he := G.simple (G.restrictedEdgeEquiv E i).1
      (G.restrictedEdgeEquiv E j).1
    have h' :
        ((G.src (G.restrictedEdgeEquiv E i).1 =
            G.src (G.restrictedEdgeEquiv E j).1 ∧
          G.dst (G.restrictedEdgeEquiv E i).1 =
            G.dst (G.restrictedEdgeEquiv E j).1) ∨
         (G.src (G.restrictedEdgeEquiv E i).1 =
            G.dst (G.restrictedEdgeEquiv E j).1 ∧
          G.dst (G.restrictedEdgeEquiv E i).1 =
            G.src (G.restrictedEdgeEquiv E j).1)) := by
      change ((G.src (G.restrictedEdgeEquiv E i).1 =
            G.src (G.restrictedEdgeEquiv E j).1 ∧
          G.dst (G.restrictedEdgeEquiv E i).1 =
            G.dst (G.restrictedEdgeEquiv E j).1) ∨
         (G.src (G.restrictedEdgeEquiv E i).1 =
            G.dst (G.restrictedEdgeEquiv E j).1 ∧
          G.dst (G.restrictedEdgeEquiv E i).1 =
            G.src (G.restrictedEdgeEquiv E j).1)) at h
      exact h
    have hij := he h'
    apply (G.restrictedEdgeEquiv E).injective
    apply Subtype.ext
    exact hij
def restrictPhysicalWordEquiv (G : PhysicalGraph) (E : Finset G.Edge) :
    (G.restrictPhysical E).Word ≃ₗ[F₂] G.RestrictedWord E where
  toFun x e := x ((G.restrictedEdgeEquiv E).symm e)
  invFun x i := x (G.restrictedEdgeEquiv E i)
  left_inv x := by
    funext i
    dsimp [restrictedEdgeEquiv]
    exact congrArg x (Equiv.apply_symm_apply _ _)
  right_inv x := by
    funext e
    simp [restrictedEdgeEquiv]
  map_add' x y := by
    funext e
    rfl
  map_smul' a x := by
    funext e
    rfl
private theorem sum_restrictPhysical_edges (G : PhysicalGraph) (E : Finset G.Edge)
    (f : G.RestrictedEdge E → F₂) :
    (∑ i : Fin E.card, f (G.restrictedEdgeEquiv E i)) =
      ∑ e : G.Edge, if h : e ∈ E then f ⟨e, h⟩ else 0 := by
  classical
  calc
    (∑ i : Fin E.card, f (G.restrictedEdgeEquiv E i)) =
        ∑ e : G.RestrictedEdge E, f e := by
      apply Fintype.sum_equiv (G.restrictedEdgeEquiv E)
      intro i
      rfl
    _ = ∑ e : G.Edge, if h : e ∈ E then f ⟨e, h⟩ else 0 := by
      calc
        (∑ e : G.RestrictedEdge E, f e) =
            ∑ e ∈ E.attach, f e := by simp
        _ = ∑ e : G.Edge, if h : e ∈ E then f ⟨e, h⟩ else 0 :=
          Finset.sum_attach_eq_sum_dite E f
theorem restrictPhysical_boundary (G : PhysicalGraph) (E : Finset G.Edge)
    (x : (G.restrictPhysical E).Word) :
    (G.restrictPhysical E).boundary x =
      G.restrictedBoundary E (G.restrictPhysicalWordEquiv E x) := by
  classical
  let y := G.restrictPhysicalWordEquiv E x
  funext v
  unfold PhysicalGraph.boundary restrictedBoundary
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
  have h1 :
      (∑ i : Fin E.card,
        ((if (G.restrictPhysical E).src i = v then x i else 0) +
         (if (G.restrictPhysical E).dst i = v then x i else 0))) =
      ∑ i : Fin E.card,
        ((if G.src (G.restrictedEdgeEquiv E i).1 = v then x i else 0) +
         (if G.dst (G.restrictedEdgeEquiv E i).1 = v then x i else 0)) := by
    apply Finset.sum_congr rfl; intro i _; congr 1 <;> (exact if_congr Iff.rfl rfl rfl)
  dsimp only [PhysicalGraph.boundary, extendWordLinear, LinearMap.coe_mk, AddHom.coe_mk]
  trans (∑ i : Fin E.card,
      ((if G.src (G.restrictedEdgeEquiv E i).1 = v then x i else 0) +
       (if G.dst (G.restrictedEdgeEquiv E i).1 = v then x i else 0)))
  · exact h1
  trans (∑ e : G.Edge,
      ((if G.src e = v then G.extendWord E y e else 0) +
       (if G.dst e = v then G.extendWord E y e else 0)))
  swap
  · apply Finset.sum_congr rfl; intro e _
    congr 1
    · by_cases h : G.src e = v <;> simp [h, y]
    · by_cases h : G.dst e = v <;> simp [h, y]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsrc :
      (∑ i : Fin E.card,
        if G.src (G.restrictedEdgeEquiv E i).1 = v then x i else 0) =
      ∑ e : G.Edge, if G.src e = v then G.extendWord E y e else 0 := by
    calc
      (∑ i : Fin E.card,
          if G.src (G.restrictedEdgeEquiv E i).1 = v then x i else 0) =
          ∑ i : Fin E.card,
            if G.src (G.restrictedEdgeEquiv E i).1 = v then
              x ((G.restrictedEdgeEquiv E).symm (G.restrictedEdgeEquiv E i)) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp
      _ = ∑ e : G.Edge, if h : e ∈ E then
            (if G.src e = v then x ((G.restrictedEdgeEquiv E).symm ⟨e, h⟩) else 0)
          else 0 := G.sum_restrictPhysical_edges E
            (fun a => if G.src a.1 = v then x ((G.restrictedEdgeEquiv E).symm a) else 0)
      _ = ∑ e : G.Edge, if G.src e = v then G.extendWord E y e else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e ∈ E <;> by_cases hs : G.src e = v <;>
          simp [extendWord, y, restrictPhysicalWordEquiv, restrictedEdgeEquiv, he, hs]
  have hdst :
      (∑ i : Fin E.card,
        if G.dst (G.restrictedEdgeEquiv E i).1 = v then x i else 0) =
      ∑ e : G.Edge, if G.dst e = v then G.extendWord E y e else 0 := by
    calc
      (∑ i : Fin E.card,
          if G.dst (G.restrictedEdgeEquiv E i).1 = v then x i else 0) =
          ∑ i : Fin E.card,
            if G.dst (G.restrictedEdgeEquiv E i).1 = v then
              x ((G.restrictedEdgeEquiv E).symm (G.restrictedEdgeEquiv E i)) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp
      _ = ∑ e : G.Edge, if h : e ∈ E then
            (if G.dst e = v then x ((G.restrictedEdgeEquiv E).symm ⟨e, h⟩) else 0)
          else 0 := G.sum_restrictPhysical_edges E
            (fun a => if G.dst a.1 = v then x ((G.restrictedEdgeEquiv E).symm a) else 0)
      _ = ∑ e : G.Edge, if G.dst e = v then G.extendWord E y e else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e ∈ E <;> by_cases hs : G.dst e = v <;>
          simp [extendWord, y, restrictPhysicalWordEquiv, restrictedEdgeEquiv, he, hs]
  rw [hsrc, hdst]
theorem restrictPhysical_wordLength (G : PhysicalGraph) (E : Finset G.Edge)
    (x : (G.restrictPhysical E).Word) :
    (G.restrictPhysical E).wordLength x =
      G.restrictedWordLength E (G.restrictPhysicalWordEquiv E x) := by
  classical
  unfold PhysicalGraph.wordLength PhysicalGraph.edgeSupport restrictedWordLength
  let e := G.restrictedEdgeEquiv E
  have himage :
      (Finset.univ.filter fun i : Fin E.card => x i ≠ 0).image e =
        Finset.univ.filter fun a : G.RestrictedEdge E =>
          (G.restrictPhysicalWordEquiv E x) a ≠ 0 := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simpa [e, restrictPhysicalWordEquiv, restrictedEdgeEquiv] using hi
    · intro ha
      refine ⟨e.symm a, ?_, e.apply_symm_apply a⟩
      simpa [e, restrictPhysicalWordEquiv, restrictedEdgeEquiv] using ha
  calc
    _ = ((Finset.univ.filter fun i : Fin E.card => x i ≠ 0).image e).card := by
      have hcard := (Finset.card_image_of_injective
        (Finset.univ.filter fun i : Fin E.card => x i ≠ 0) e.injective).symm
      convert hcard using 1
      apply congrArg Finset.card
      ext i
      have hl : i ∈ (G.restrictPhysical E).edgeSupport x ↔ x i ≠ 0 := by
        simp [PhysicalGraph.edgeSupport]
      have hr : i ∈ (Finset.univ.filter fun i : Fin E.card => x i ≠ 0) ↔ x i ≠ 0 := by
        exact (Finset.mem_filter (p := fun i : Fin E.card => x i ≠ 0)).trans
          ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
      exact hl.trans hr.symm
    _ = (Finset.univ.filter fun a : G.RestrictedEdge E =>
          (G.restrictPhysicalWordEquiv E x) a ≠ 0).card := congrArg Finset.card himage
def restrictPhysicalCycleEquiv (G : PhysicalGraph) (E : Finset G.Edge) :
    (G.restrictPhysical E).CycleSpace ≃ₗ[F₂] G.RestrictedCycleSpace E where
  toFun x := ⟨G.restrictPhysicalWordEquiv E x.1, by
    change G.restrictedBoundary E (G.restrictPhysicalWordEquiv E x.1) = 0
    rw [← G.restrictPhysical_boundary E x.1]
    exact x.2⟩
  invFun x := ⟨(G.restrictPhysicalWordEquiv E).symm x.1, by
    change (G.restrictPhysical E).boundary
      ((G.restrictPhysicalWordEquiv E).symm x.1) = 0
    rw [G.restrictPhysical_boundary E ((G.restrictPhysicalWordEquiv E).symm x.1)]
    rw [LinearEquiv.apply_symm_apply]
    exact x.2⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv x := by
    apply Subtype.ext
    simp
  map_add' x y := by
    apply Subtype.ext
    exact (G.restrictPhysicalWordEquiv E).map_add x.1 y.1
  map_smul' a x := by
    apply Subtype.ext
    exact (G.restrictPhysicalWordEquiv E).map_smul a x.1
theorem restrictPhysical_cycleRank (G : PhysicalGraph) (E : Finset G.Edge) :
    (G.restrictPhysical E).cycleRank = G.restrictedCycleRank E := by
  unfold PhysicalGraph.cycleRank restrictedCycleRank
  exact (G.restrictPhysicalCycleEquiv E).finrank_eq
end Erdos1016.PhysicalGraph
end
end
noncomputable section
namespace Erdos1016.Direct
def space (G : PhysicalGraph) (E : Finset G.Edge) : Submodule F₂ G.Word where
  carrier := {x | G.boundary x = 0 ∧ ∀ e, e ∉ E → x e = 0}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨by simp [hx, hy], fun e he => by simp [hx' e he, hy' e he]⟩
  zero_mem' := ⟨map_zero _, fun _ _ => rfl⟩
  smul_mem' := by
    rintro a x ⟨hx, hx'⟩
    exact ⟨by simp [hx], fun e he => by simp [hx' e he]⟩
def spaceEquiv (G : PhysicalGraph) (E : Finset G.Edge) :
    space G E ≃ₗ[F₂] G.RestrictedCycleSpace E where
  toFun x := ⟨G.restrictWord E x.1, by
    change G.boundary (G.extendWord E (G.restrictWord E x.1)) = 0
    rw [G.extend_restrict_of_outside_zero E x.1 x.2.2]
    exact x.2.1⟩
  invFun x := ⟨G.extendWord E x.1, ⟨x.2,
    fun e he => by simp [PhysicalGraph.extendWord, he]⟩⟩
  left_inv x := Subtype.ext (G.extend_restrict_of_outside_zero E x.1 x.2.2)
  right_inv x := Subtype.ext (G.restrict_extendWord E x.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem space_card (G : PhysicalGraph) (E : Finset G.Edge) :
    Nat.card (space G E) = 2 ^ G.restrictedCycleRank E := by
  classical
  rw [Nat.card_congr (spaceEquiv G E).toEquiv, Nat.card_eq_fintype_card]
  simpa [F₂, PhysicalGraph.restrictedCycleRank] using
    (Module.card_eq_pow_finrank (K := F₂) (V := G.RestrictedCycleSpace E))
theorem rank_le_card (G : PhysicalGraph) (E : Finset G.Edge) :
    G.restrictedCycleRank E ≤ E.card := by
  unfold PhysicalGraph.restrictedCycleRank
  simpa [PhysicalGraph.RestrictedWord, PhysicalGraph.RestrictedEdge] using
    (G.RestrictedCycleSpace E).finrank_le
end Erdos1016.Direct
end
section
namespace Erdos1016.PhysicalGraph
open Erdos1016.BoundaryDecay
theorem cycleRank_euler_components (G : PhysicalGraph) :
    G.cycleRank + G.vertexCount =
      G.edgeCount + Fintype.card G.traceNetwork.Component := by
  have h := network_rank_euler G.traceNetwork
  rw [rank_traceNetwork, Fintype.card_fin, Fintype.card_fin] at h
  exact h
end Erdos1016.PhysicalGraph
end
section
noncomputable section
namespace Erdos1016.PhysicalGraph
open Erdos1016.BoundaryTrace
open Erdos1016.BoundaryDecay
local instance hubDecidableProp (p : Prop) : Decidable p := Classical.propDecidable p
abbrev HubComponent (G : PhysicalGraph) := G.toSimpleGraph.ConnectedComponent
noncomputable instance hubComponentFintype (G : PhysicalGraph) :
    Fintype (HubComponent G) := Fintype.ofFinite _
def hubNetwork (G : PhysicalGraph) : Network (G.Vertex ⊕ Unit) (G.Edge ⊕ HubComponent G) where
  src
    | Sum.inl e => Sum.inl (G.src e)
    | Sum.inr c => Sum.inl (Quot.out c)
  dst
    | Sum.inl e => Sum.inl (G.dst e)
    | Sum.inr _ => Sum.inr ()
  noLoops := by
    intro e
    cases e with
    | inl e => exact fun h => G.noLoops e (Sum.inl.inj h)
    | inr c => intro h; exact Sum.inl_ne_inr h
theorem hubNetwork_simple (G : PhysicalGraph) :
    Erdos1016.BoundaryDecay.SimpleNetwork (hubNetwork G) := by
  intro e f h
  cases e with
  | inl e =>
    cases f with
    | inl f =>
      simp only [hubNetwork, Sum.inl.injEq, Sum.inr.injEq] at h ⊢
      exact G.simple e f h
    | inr c =>
      simp [hubNetwork] at h
  | inr c =>
    cases f with
    | inl f =>
      simp [hubNetwork] at h
    | inr d =>
      simp only [hubNetwork, Sum.inl.injEq, Sum.inr.injEq] at h ⊢
      have hr : Quot.out c = Quot.out d := by
        rcases h with h | h
        · exact h.1
        · simp at h
      have hc : c = d := by
        calc
          c = G.toSimpleGraph.connectedComponentMk (Quot.out c) :=
            (Quot.out_eq c).symm
          _ = G.toSimpleGraph.connectedComponentMk (Quot.out d) := by rw [hr]
          _ = d := Quot.out_eq d
      exact hc
noncomputable def connectByHub (G : PhysicalGraph) : PhysicalGraph :=
  Erdos1016.BoundaryDecay.physicalize (hubNetwork G) (hubNetwork_simple G)
private def hubNetwork_oldHom (G : PhysicalGraph) :
    G.toSimpleGraph →g (hubNetwork G).graph where
  toFun := Sum.inl
  map_rel' := by
    intro u v huv
    rcases huv with ⟨e, _, h⟩
    refine ⟨Sum.inl e, ?_⟩
    rcases h with h | h
    · exact Or.inl ⟨congrArg Sum.inl h.1, congrArg Sum.inl h.2⟩
    · exact Or.inr ⟨congrArg Sum.inl h.1, congrArg Sum.inl h.2⟩
private theorem hubNetwork_vertex_reachable_hub (G : PhysicalGraph)
    (v : G.Vertex) : (hubNetwork G).graph.Reachable (Sum.inl v) (Sum.inr ()) := by
  let c : HubComponent G := G.toSimpleGraph.connectedComponentMk v
  let root : G.Vertex := Quot.out c
  have hc : G.toSimpleGraph.connectedComponentMk root = c := Quot.out_eq c
  have hreach : G.toSimpleGraph.Reachable v root := by
    apply SimpleGraph.ConnectedComponent.exact
    simpa [c, root] using hc.symm
  have hmap : (hubNetwork G).graph.Reachable (Sum.inl v) (Sum.inl root) :=
    by simpa [hubNetwork_oldHom] using hreach.map (hubNetwork_oldHom G)
  have hadj : (hubNetwork G).graph.Adj (Sum.inl root) (Sum.inr ()) := by
    refine ⟨Sum.inr c, ?_⟩
    exact Or.inl ⟨rfl, rfl⟩
  exact hmap.trans ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
theorem hubNetwork_connected (G : PhysicalGraph) :
    (hubNetwork G).graph.Connected := by
  classical
  letI : Nonempty (G.Vertex ⊕ Unit) := ⟨Sum.inr ()⟩
  refine ⟨?_⟩
  intro x y
  cases x with
  | inr _ =>
    cases y with
    | inr _ => exact ⟨SimpleGraph.Walk.nil⟩
    | inl v => exact (hubNetwork_vertex_reachable_hub G v).symm
  | inl u =>
    cases y with
    | inr _ => exact hubNetwork_vertex_reachable_hub G u
    | inl v =>
      exact (hubNetwork_vertex_reachable_hub G u).trans
        (hubNetwork_vertex_reachable_hub G v).symm
theorem connectByHub_connected (G : PhysicalGraph) :
    (connectByHub G).IsConnected := by
  change (connectByHub G).toSimpleGraph.Connected
  have h := (Erdos1016.BoundaryDecay.physicalReindex (hubNetwork G) (hubNetwork_simple G)).connected_iff.mp
    (hubNetwork_connected G)
  simpa [connectByHub, PhysicalGraph.traceNetwork_graph] using h
@[simp] theorem connectByHub_vertexCount (G : PhysicalGraph) :
    (connectByHub G).vertexCount = G.vertexCount + 1 := by
  simp [connectByHub, Erdos1016.BoundaryDecay.physicalize, hubNetwork]
@[simp] theorem connectByHub_edgeCount (G : PhysicalGraph) :
    (connectByHub G).edgeCount = G.edgeCount + Fintype.card (HubComponent G) := by
  simp [connectByHub, Erdos1016.BoundaryDecay.physicalize, hubNetwork]
theorem cycleRank_connectByHub (G : PhysicalGraph) :
    (connectByHub G).cycleRank = G.cycleRank := by
  have hG := cycleRank_euler_components G
  have hH := cycleRank_euler_components (connectByHub G)
  have hconn := connectByHub_connected G
  have hconnTrace : (connectByHub G).traceNetwork.graph.Connected := by
    rw [PhysicalGraph.traceNetwork_graph]; exact hconn
  have hcomp : Fintype.card (connectByHub G).traceNetwork.Component = 1 :=
    Erdos1016.BoundaryDecay.connected_component_card (connectByHub G).traceNetwork hconnTrace
  have hH' : (connectByHub G).cycleRank + (G.vertexCount + 1) =
      (G.edgeCount + Fintype.card (HubComponent G)) + 1 := by
    simpa [connectByHub_vertexCount, connectByHub_edgeCount, hcomp] using hH
  have hC : Fintype.card (HubComponent G) =
      Fintype.card G.traceNetwork.Component := by
    let eTrace : G.traceNetwork.Component ≃ HubComponent G :=
      Equiv.cast (congrArg (fun Q : SimpleGraph G.Vertex => Q.ConnectedComponent)
        (PhysicalGraph.traceNetwork_graph G))
    exact (Fintype.card_congr eTrace).symm
  rw [hC] at hH'
  omega
private def hubVertexMap (G : PhysicalGraph) :
    G.Vertex → (connectByHub G).Vertex := fun v =>
  Fintype.equivFin (G.Vertex ⊕ Unit) (Sum.inl v)
def hubOldEdgeEmbedding (G : PhysicalGraph) :
    G.Edge → (connectByHub G).Edge := fun e =>
  Fintype.equivFin (G.Edge ⊕ HubComponent G) (Sum.inl e)
def liftHubWord (G : PhysicalGraph) (x : G.Word) :
    (connectByHub G).Word := by
  classical
  intro e
  match (Fintype.equivFin (G.Edge ⊕ HubComponent G)).symm e with
  | Sum.inl f => exact x f
  | Sum.inr _ => exact 0
def hubSpokeEmbedding (G : PhysicalGraph) :
    HubComponent G → (connectByHub G).Edge := fun c =>
  Fintype.equivFin (G.Edge ⊕ HubComponent G) (Sum.inr c)
@[simp] private theorem connectByHub_src_old (G : PhysicalGraph) (e : G.Edge) :
    (connectByHub G).src (hubOldEdgeEmbedding G e) = hubVertexMap G (G.src e) := by
  simp [connectByHub, hubOldEdgeEmbedding, hubVertexMap,
    Erdos1016.BoundaryDecay.physicalize, hubNetwork]
@[simp] private theorem connectByHub_dst_old (G : PhysicalGraph) (e : G.Edge) :
    (connectByHub G).dst (hubOldEdgeEmbedding G e) = hubVertexMap G (G.dst e) := by
  simp [connectByHub, hubOldEdgeEmbedding, hubVertexMap,
    Erdos1016.BoundaryDecay.physicalize, hubNetwork]
@[simp] theorem liftHubWord_edge (G : PhysicalGraph) (x : G.Word)
    (e : G.Edge) : liftHubWord G x (hubOldEdgeEmbedding G e) = x e := by
  simp [liftHubWord, hubOldEdgeEmbedding]
private theorem hubVertexMap_injective (G : PhysicalGraph) :
    Function.Injective (hubVertexMap G) := by
  intro u v h
  apply Sum.inl.inj
  exact (Fintype.equivFin (G.Vertex ⊕ Unit)).injective h
private theorem hubOldEdgeEmbedding_injective (G : PhysicalGraph) :
    Function.Injective (hubOldEdgeEmbedding G) := by
  intro e f h
  apply Sum.inl.inj
  exact (Fintype.equivFin (G.Edge ⊕ HubComponent G)).injective h
theorem liftHubWord_usedVertices (G : PhysicalGraph) (x : G.Word) :
    (connectByHub G).usedVertices (liftHubWord G x) =
      (G.usedVertices x).image (hubVertexMap G) := by
  classical
  ext w
  simp only [PhysicalGraph.usedVertices, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨e, he, hinc⟩
    cases hdec : (Fintype.equivFin (G.Edge ⊕ HubComponent G)).symm e with
    | inl f =>
      have hedge : e = hubOldEdgeEmbedding G f := by
        dsimp [hubOldEdgeEmbedding]
        rw [← hdec]
        exact (Fintype.equivFin (G.Edge ⊕ HubComponent G)).apply_symm_apply e |>.symm
      subst e
      change (connectByHub G).src (hubOldEdgeEmbedding G f) = w ∨
        (connectByHub G).dst (hubOldEdgeEmbedding G f) = w at hinc
      rw [connectByHub_src_old, connectByHub_dst_old] at hinc
      rcases hinc with hinc | hinc
      · refine ⟨G.src f, ⟨f, ?_, Or.inl rfl⟩, hinc⟩
        simpa using he
      · refine ⟨G.dst f, ⟨f, ?_, Or.inr rfl⟩, hinc⟩
        simpa using he
    | inr c =>
      have hz : liftHubWord G x e = 0 := by simp [liftHubWord, hdec]
      exact (he hz).elim
  · rintro ⟨v, ⟨e, he, hinc⟩, rfl⟩
    refine ⟨hubOldEdgeEmbedding G e, ?_, ?_⟩
    · simpa using he
    · rcases hinc with hinc | hinc
      · exact Or.inl ((connectByHub_src_old G e).trans (congrArg (hubVertexMap G) hinc))
      · exact Or.inr ((connectByHub_dst_old G e).trans (congrArg (hubVertexMap G) hinc))
private theorem selectedIncidenceFinset_eq (G : PhysicalGraph) (x : G.Word)
    (v : G.Vertex) :
    (Finset.univ.filter (fun e : (connectByHub G).Edge =>
      liftHubWord G x e ≠ 0 ∧ (connectByHub G).incident e (hubVertexMap G v))) =
      (Finset.univ.filter (fun e : G.Edge => x e ≠ 0 ∧ G.incident e v)).image
        (hubOldEdgeEmbedding G) := by
  classical
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨he, hinc⟩
    cases hdec : (Fintype.equivFin (G.Edge ⊕ HubComponent G)).symm e with
    | inl f =>
      have hedge : e = hubOldEdgeEmbedding G f := by
        dsimp [hubOldEdgeEmbedding]
        rw [← hdec]
        exact (Fintype.equivFin (G.Edge ⊕ HubComponent G)).apply_symm_apply e |>.symm
      subst e
      change (connectByHub G).src (hubOldEdgeEmbedding G f) = hubVertexMap G v ∨
        (connectByHub G).dst (hubOldEdgeEmbedding G f) = hubVertexMap G v at hinc
      rw [connectByHub_src_old, connectByHub_dst_old] at hinc
      rcases hinc with hinc | hinc
      · refine ⟨f, ⟨?_, Or.inl ?_⟩, rfl⟩
        · simpa using he
        · exact hubVertexMap_injective G hinc
      · refine ⟨f, ⟨?_, Or.inr ?_⟩, rfl⟩
        · simpa using he
        · exact hubVertexMap_injective G hinc
    | inr c =>
      have hz : liftHubWord G x e = 0 := by simp [liftHubWord, hdec]
      exact (he hz).elim
  · rintro ⟨f, ⟨he, hinc⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa using he
    · change (connectByHub G).src (hubOldEdgeEmbedding G f) = hubVertexMap G v ∨
        (connectByHub G).dst (hubOldEdgeEmbedding G f) = hubVertexMap G v
      rw [connectByHub_src_old, connectByHub_dst_old]
      rcases hinc with hinc | hinc
      · exact Or.inl (congrArg (hubVertexMap G) hinc)
      · exact Or.inr (congrArg (hubVertexMap G) hinc)
theorem selectedDegree_lift_eq (G : PhysicalGraph) (x : G.Word)
    (v : G.Vertex) :
    (connectByHub G).selectedDegree (liftHubWord G x) (hubVertexMap G v) =
      G.selectedDegree x v := by
  unfold PhysicalGraph.selectedDegree
  rw [selectedIncidenceFinset_eq]
  exact Finset.card_image_of_injective _ (hubOldEdgeEmbedding_injective G)
private def liftHubNetworkWord (G : PhysicalGraph) (x : G.Word) :
    (hubNetwork G).Word := fun e => match e with
      | Sum.inl f => x f
      | Sum.inr _ => 0
private theorem liftHubNetwork_boundary_old (G : PhysicalGraph) (x : G.Word)
    (v : G.Vertex) :
    (hubNetwork G).boundary (liftHubNetworkWord G x) (Sum.inl v) =
      G.traceNetwork.boundary x v := by
  classical
  rw [BoundaryTrace.Network.boundary_apply, G.traceNetwork_boundary,
    PhysicalGraph.boundary]
  simp_rw [Fintype.sum_sum_type]
  simp [hubNetwork, liftHubNetworkWord, Finset.sum_add_distrib, add_comm]
private theorem liftHubNetwork_boundary_hub (G : PhysicalGraph) (x : G.Word) :
    (hubNetwork G).boundary (liftHubNetworkWord G x) (Sum.inr ()) = 0 := by
  classical
  rw [BoundaryTrace.Network.boundary_apply]
  simp_rw [Fintype.sum_sum_type]
  simp [liftHubNetworkWord, hubNetwork]
private theorem liftHubNetwork_cycle (G : PhysicalGraph) (x : G.CycleSpace) :
    liftHubNetworkWord G x.1 ∈ (hubNetwork G).CycleSpace := by
  apply LinearMap.mem_ker.mpr
  funext w
  cases w with
  | inl v =>
    rw [liftHubNetwork_boundary_old, G.traceNetwork_boundary]
    exact congrFun (LinearMap.mem_ker.mp x.2) v
  | inr u => cases u; exact liftHubNetwork_boundary_hub G x.1
private theorem liftHubWord_cycleSpace (G : PhysicalGraph) (x : G.CycleSpace) :
    liftHubWord G x.1 ∈ (connectByHub G).CycleSpace := by
  let y : (hubNetwork G).CycleSpace :=
    ⟨liftHubNetworkWord G x.1, liftHubNetwork_cycle G x⟩
  let z := Erdos1016.BoundaryDecay.physicalCycleEquiv
    (hubNetwork G) (hubNetwork_simple G) y
  have hz : z.1 = liftHubWord G x.1 := by
    funext e
    change (liftHubNetworkWord G x.1)
        ((Fintype.equivFin (G.Edge ⊕ HubComponent G)).symm e) =
      liftHubWord G x.1 e
    simp [liftHubNetworkWord, liftHubWord]
  rw [← hz]
  exact z.2
noncomputable def liftHubCycleSpaceLinear (G : PhysicalGraph) :
    G.CycleSpace →ₗ[F₂] (connectByHub G).CycleSpace where
  toFun x := ⟨liftHubWord G x.1, liftHubWord_cycleSpace G x⟩
  map_add' x y := by
    apply Subtype.ext
    funext e
    cases hdec : (Fintype.equivFin (G.Edge ⊕ HubComponent G)).symm e <;>
      simp [liftHubWord, hdec]
  map_smul' a x := by
    apply Subtype.ext
    funext e
    cases hdec : (Fintype.equivFin (G.Edge ⊕ HubComponent G)).symm e <;>
      simp [liftHubWord, hdec]
theorem liftHubCycleSpaceLinear_injective (G : PhysicalGraph) :
    Function.Injective (liftHubCycleSpaceLinear G) := by
  intro x y h
  apply Subtype.ext
  funext e
  have he := congrFun (congrArg Subtype.val h) (hubOldEdgeEmbedding G e)
  simpa [liftHubCycleSpaceLinear, liftHubWord,
    hubOldEdgeEmbedding] using he
noncomputable def hubCycleSpaceEquiv (G : PhysicalGraph) :
    G.CycleSpace ≃ₗ[F₂] (connectByHub G).CycleSpace := by
  have hdim : Module.finrank F₂ G.CycleSpace =
      Module.finrank F₂ (connectByHub G).CycleSpace := by
    change G.cycleRank = (connectByHub G).cycleRank
    exact (cycleRank_connectByHub G).symm
  exact LinearEquiv.ofBijective (liftHubCycleSpaceLinear G)
    ⟨liftHubCycleSpaceLinear_injective G,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
        (liftHubCycleSpaceLinear_injective G)⟩
theorem selected_adj_lift_iff (G : PhysicalGraph) (x : G.Word)
    (u v : G.Vertex) :
    ((connectByHub G).selectedGraph (liftHubWord G x)).Adj
      (hubVertexMap G u) (hubVertexMap G v) ↔
    (G.selectedGraph x).Adj u v := by
  classical
  constructor
  · rintro ⟨e, he, hend⟩
    cases hdec : (Fintype.equivFin (G.Edge ⊕ HubComponent G)).symm e with
    | inl f =>
      have hedge : e = hubOldEdgeEmbedding G f := by
        dsimp [hubOldEdgeEmbedding]
        rw [← hdec]
        exact (Fintype.equivFin (G.Edge ⊕ HubComponent G)).apply_symm_apply e |>.symm
      subst e
      refine ⟨f, ?_, ?_⟩
      · simpa using he
      · rw [connectByHub_src_old, connectByHub_dst_old] at hend
        rcases hend with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨hubVertexMap_injective G h₁, hubVertexMap_injective G h₂⟩
        · exact Or.inr ⟨hubVertexMap_injective G h₁, hubVertexMap_injective G h₂⟩
    | inr c =>
      have hzero : liftHubWord G x e = 0 := by simp [liftHubWord, hdec]
      exact (he hzero).elim
  · rintro ⟨e, he, hend⟩
    refine ⟨hubOldEdgeEmbedding G e, ?_, ?_⟩
    · simpa using he
    · rw [connectByHub_src_old, connectByHub_dst_old]
      rcases hend with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨congrArg (hubVertexMap G) h₁, congrArg (hubVertexMap G) h₂⟩
      · exact Or.inr ⟨congrArg (hubVertexMap G) h₁, congrArg (hubVertexMap G) h₂⟩
noncomputable def usedVertexEquiv (G : PhysicalGraph) (x : G.Word) :
    {v // v ∈ G.usedVertices x} ≃
      {v // v ∈ (connectByHub G).usedVertices (liftHubWord G x)} where
  toFun v := ⟨hubVertexMap G v.1, by
    rw [liftHubWord_usedVertices]
    exact Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩
  invFun w := by
    have hm : w.1 ∈ (G.usedVertices x).image (hubVertexMap G) := by
      rw [← liftHubWord_usedVertices]
      exact w.2
    let v := Classical.choose (Finset.mem_image.mp hm)
    exact ⟨v, (Classical.choose_spec (Finset.mem_image.mp hm)).1⟩
  left_inv v := by
    apply Subtype.ext
    apply hubVertexMap_injective G
    have hm : hubVertexMap G v.1 ∈ (G.usedVertices x).image (hubVertexMap G) :=
      Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩
    exact (Classical.choose_spec (Finset.mem_image.mp hm)).2
  right_inv w := by
    apply Subtype.ext
    have hm : w.1 ∈ (G.usedVertices x).image (hubVertexMap G) := by
      rw [← liftHubWord_usedVertices]
      exact w.2
    exact (Classical.choose_spec (Finset.mem_image.mp hm)).2
theorem selected_induce_connected_lift (G : PhysicalGraph) (x : G.Word)
    (hconn : ((G.selectedGraph x).induce (↑(G.usedVertices x) : Set G.Vertex)).Connected) :
    (((connectByHub G).selectedGraph (liftHubWord G x)).induce
      (↑((connectByHub G).usedVertices (liftHubWord G x)) : Set (connectByHub G).Vertex)).Connected := by
  let e := usedVertexEquiv G x
  let f : (G.selectedGraph x).induce (↑(G.usedVertices x) : Set G.Vertex) →g
      ((connectByHub G).selectedGraph (liftHubWord G x)).induce
        (↑((connectByHub G).usedVertices (liftHubWord G x)) : Set (connectByHub G).Vertex) :=
    { toFun := e
      map_rel' := by
        intro a b hab
        change (G.selectedGraph x).Adj a b at hab
        change ((connectByHub G).selectedGraph (liftHubWord G x)).Adj (e a) (e b)
        exact (selected_adj_lift_iff G x a b).2 hab }
  exact hconn.map f e.surjective
def liftHubCycleWord (G : PhysicalGraph) (c : G.CycleWord) :
    (connectByHub G).CycleWord := by
  classical
  let x := c.1
  have hspace : liftHubWord G x ∈ (connectByHub G).CycleSpace :=
    liftHubWord_cycleSpace G ⟨x, by
      apply LinearMap.mem_ker.mpr
      funext v
      change G.boundary x v = 0
      exact congrFun c.2.2.1 v⟩
  refine ⟨liftHubWord G x, ?_⟩
  refine ⟨?_, ?_, selected_induce_connected_lift G x c.2.2.2.1, ?_⟩
  · intro hz
    apply c.2.1
    funext e
    have hz' := congrFun hz (hubOldEdgeEmbedding G e)
    simpa [liftHubWord, hubOldEdgeEmbedding] using hz'
  · change (connectByHub G).boundary (liftHubWord G x) = 0
    exact LinearMap.mem_ker.mp hspace
  · intro t ht
    let e := usedVertexEquiv G x
    let v := e.symm ⟨t, ht⟩
    have hvt : hubVertexMap G v.1 = t := by
      exact congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)
    rw [← hvt, selectedDegree_lift_eq]
    exact c.2.2.2.2 v.1 v.2
@[simp] theorem liftHubCycleWord_old_edge (G : PhysicalGraph)
    (c : G.CycleWord) (e : G.Edge) :
    (liftHubCycleWord G c).1 (hubOldEdgeEmbedding G e) = c.1 e := by
  simp [liftHubCycleWord, liftHubWord, hubOldEdgeEmbedding]
@[simp] theorem liftHubCycleWord_spoke (G : PhysicalGraph)
    (c : G.CycleWord) (e : HubComponent G) :
    (liftHubCycleWord G c).1 (hubSpokeEmbedding G e) = 0 := by
  simp [liftHubCycleWord, liftHubWord, hubSpokeEmbedding]
end Erdos1016.PhysicalGraph
end
end
section
noncomputable section
namespace Erdos1016.Proof.PhysicalPartition
open Erdos1016
variable {G : PhysicalGraph}
structure PhysicalCorridor (G : PhysicalGraph) where
  edges : List G.Edge
  vertices : List G.Vertex
  vertices_length : vertices.length = edges.length + 1
  edges_nodup : edges.Nodup
  step : ∀ (i : Fin edges.length),
    let e := edges.get ⟨i.val, i.isLt⟩
    let u := vertices.get ⟨i.val, by rw [vertices_length]; omega⟩
    let v := vertices.get ⟨i.val + 1, by rw [vertices_length]; omega⟩
    (G.src e = u ∧ G.dst e = v) ∨ (G.dst e = u ∧ G.src e = v)
namespace PhysicalCorridor
def support (C : PhysicalCorridor G) : Finset G.Edge := C.edges.toFinset
def length (C : PhysicalCorridor G) : ℕ := C.edges.length
end PhysicalCorridor
structure CorridorPartition (G : PhysicalGraph) (P₀ : Finset G.Vertex)
    (W : Finset G.Edge) where
  corridors : List (PhysicalCorridor G)
  edge_cover : ∀ e : G.Edge, ∃ C ∈ corridors, e ∈ C.support
  edge_disjoint : ∀ C ∈ corridors, ∀ D ∈ corridors,
    C ≠ D → Disjoint C.support D.support
  witness_singleton : ∀ e, e ∈ W → ∃ C ∈ corridors, C.support = {e}
  internal_unprotected_degree_two : ∀ C ∈ corridors,
    ∀ i : Fin (C.vertices.length - 2),
      let v := C.vertices.get ⟨i.val + 1, by
        have h := C.vertices_length
        omega⟩
      v ∉ P₀ ∧ G.degree v = 2
  maximal : ∀ C ∈ corridors,
    ∀ e : G.Edge, e ∉ C.support →
      (∃ v, v ∉ P₀ ∧ G.degree v = 2 ∧
        ((G.src e = v ∧ (∃ f ∈ C.support, G.dst f = v ∨ G.src f = v)) ∨
         (G.dst e = v ∧ (∃ f ∈ C.support, G.dst f = v ∨ G.src f = v)))) →
      False
namespace CorridorPartition
variable {P₀ : Finset G.Vertex} {W : Finset G.Edge}
end CorridorPartition
end Erdos1016.Proof.PhysicalPartition
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.Proof.CleanupSpecification
open Erdos1016
open Erdos1016.Proof.PhysicalPartition
def ActiveEdge (G : PhysicalGraph) (e : G.Edge) : Prop :=
  ∃ x : G.CycleSpace, x.1 e ≠ 0
def ambientDegree (Γ : FiniteMultiGraph) (v : Γ.Vertex) : ℕ :=
  (Finset.univ.filter (fun e : Γ.Edge => Γ.src e = v)).card +
    (Finset.univ.filter (fun e : Γ.Edge => Γ.dst e = v)).card
end Erdos1016.Proof.CleanupSpecification
end
end
section
noncomputable section
namespace Erdos1016
namespace FiniteMultiGraph
variable (A P : FiniteMultiGraph)
def edgeSetWord (S : Finset P.Edge) : P.EdgeWord := fun p =>
  if p ∈ S then 1 else 0
def endpointDemand (φ : A.Vertex → P.Vertex) (e : A.Edge) : P.Demand := fun v =>
  (if φ (A.src e) = v then 1 else 0) + (if φ (A.dst e) = v then 1 else 0)
def pushDemand (φ : A.Vertex → P.Vertex) : A.Demand →ₗ[F₂] P.Demand where
  toFun d p := ∑ v, if φ v = p then d v else 0
  map_add' d₁ d₂ := by
    classical
    ext p
    simp only [Finset.sum_apply, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    split_ifs <;> simp
  map_smul' c d := by
    classical
    ext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    split_ifs <;> simp [mul_comm]
theorem pushDemand_endpoint (φ : A.Vertex → P.Vertex) (e : A.Edge) :
    pushDemand A P φ (endpointDemand A A (fun v => v) e) =
      endpointDemand A P φ e := by
  classical
  ext p
  simp only [pushDemand, LinearMap.coe_mk, AddHom.coe_mk, endpointDemand]
  calc
    (∑ v, if φ v = p then
        (if A.src e = v then (1 : F₂) else 0) +
          (if A.dst e = v then (1 : F₂) else 0) else 0) =
      (∑ v, (if φ v = p then if A.src e = v then (1 : F₂) else 0 else 0)) +
        (∑ v, (if φ v = p then if A.dst e = v then (1 : F₂) else 0 else 0)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro v hv
          by_cases h : φ v = p <;> simp [h]
    _ = (if φ (A.src e) = p then 1 else 0) +
          (if φ (A.dst e) = p then 1 else 0) := by
          have hs : (∑ v, if φ v = p then
              if A.src e = v then (1 : F₂) else 0 else 0) =
              (if φ (A.src e) = p then 1 else 0) := by
            rw [Finset.sum_eq_single (A.src e)]
            · simp
            · intro v hv hne
              simp [ne_comm, hne]
            · intro hmem
              exact (hmem (Finset.mem_univ _)).elim
          have ht : (∑ v, if φ v = p then
              if A.dst e = v then (1 : F₂) else 0 else 0) =
              (if φ (A.dst e) = p then 1 else 0) := by
            rw [Finset.sum_eq_single (A.dst e)]
            · simp
            · intro v hv hne
              simp [ne_comm, hne]
            · intro hmem
              exact (hmem (Finset.mem_univ _)).elim
          rw [hs, ht]
theorem boundary_eq_endpoint_sum (x : A.EdgeWord) :
    A.boundary x = ∑ e, x e • endpointDemand A A (fun v => v) e := by
  classical
  ext v
  simp only [FiniteMultiGraph.boundary, LinearMap.coe_mk, AddHom.coe_mk,
    endpointDemand, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hs : A.src e = v <;> by_cases ht : A.dst e = v <;>
    simp [hs, ht] <;> ring
structure EdgeDisjointRouteSystem where
  vertexMap : A.Vertex → P.Vertex
  support : A.Edge → Finset P.Edge
  endpoint : ∀ e, P.boundary (edgeSetWord P (support e)) =
    endpointDemand A P vertexMap e
  disjoint : ∀ ⦃e f⦄, e ≠ f → Disjoint (support e) (support f)
  nonempty : ∀ e, (support e).Nonempty
theorem endpoint_sum_eq_pushDemand_boundary
    (R : EdgeDisjointRouteSystem A P) (x : A.EdgeWord) :
    (∑ e, x e • endpointDemand A P R.vertexMap e) =
      pushDemand A P R.vertexMap (A.boundary x) := by
  classical
  rw [boundary_eq_endpoint_sum A x, map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [map_smul, pushDemand_endpoint A P R.vertexMap e]
def expand (R : EdgeDisjointRouteSystem A P) : A.EdgeWord →ₗ[F₂] P.EdgeWord where
  toFun x := ∑ e, x e • edgeSetWord P (R.support e)
  map_add' x y := by
    classical
    ext p
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [edgeSetWord, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    split_ifs <;> simp
  map_smul' c x := by
    classical
    ext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    by_cases hp : p ∈ R.support e <;> simp [edgeSetWord, hp]
@[simp] theorem expand_apply (R : EdgeDisjointRouteSystem A P)
    (x : A.EdgeWord) (p : P.Edge) :
    expand A P R x p = ∑ e, if p ∈ R.support e then x e else 0 := by
  classical
  simp [expand, edgeSetWord, smul_eq_mul]
theorem expand_apply_of_mem_support (R : EdgeDisjointRouteSystem A P)
    (x : A.EdgeWord) (e : A.Edge) (p : P.Edge) (hp : p ∈ R.support e) :
    expand A P R x p = x e := by
  classical
  rw [expand_apply]
  rw [Finset.sum_eq_single e]
  · simp [hp]
  · intro f hf hfe
    have hdis := R.disjoint (Ne.symm hfe)
    have hnot : p ∉ R.support f := by
      intro hpf
      exact (Finset.disjoint_left.mp hdis) hp hpf
    simp [hnot]
  · intro he
    exact (he (Finset.mem_univ e)).elim
theorem expand_injective (R : EdgeDisjointRouteSystem A P) :
    Function.Injective (expand A P R) := by
  classical
  intro x y h
  funext e
  obtain ⟨p, hp⟩ := R.nonempty e
  have hxy := congrFun h p
  rw [expand_apply_of_mem_support A P R x e p hp,
    expand_apply_of_mem_support A P R y e p hp] at hxy
  exact hxy
theorem boundary_expand_eq_endpoint_sum (R : EdgeDisjointRouteSystem A P)
    (x : A.EdgeWord) :
    P.boundary (expand A P R x) =
      ∑ e, x e • endpointDemand A P R.vertexMap e := by
  classical
  change P.boundary (∑ e, x e • edgeSetWord P (R.support e)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [map_smul, R.endpoint]
theorem expand_cycle_of_boundary_zero (R : EdgeDisjointRouteSystem A P)
    (x : A.EdgeWord) (hx : A.boundary x = 0) :
    expand A P R x ∈ P.CycleSpace := by
  change P.boundary (expand A P R x) = 0
  rw [boundary_expand_eq_endpoint_sum, endpoint_sum_eq_pushDemand_boundary, hx]
  ext p
  simp [pushDemand]
end FiniteMultiGraph
end Erdos1016
end
end
section
noncomputable section
namespace Erdos1016
namespace FiniteMultiGraph
variable {A P : FiniteMultiGraph}
structure PathStep (P : FiniteMultiGraph) where
  startVertex : P.Vertex
  edge : P.Edge
  endVertex : P.Vertex
  endpoints :
    (P.src edge = startVertex ∧ P.dst edge = endVertex) ∨
    (P.dst edge = startVertex ∧ P.src edge = endVertex)
def PathStep.Link (s t : PathStep P) : Prop :=
  s.endVertex = t.startVertex ∧
    ∀ y : P.EdgeWord,
      P.boundary y s.endVertex = y s.edge + y t.edge
structure PathBearingRouteSystem (R : EdgeDisjointRouteSystem A P) where
  steps : A.Edge → List (PathStep P)
  nonempty : ∀ e, steps e ≠ []
  chain : ∀ e, List.Chain' PathStep.Link (steps e)
  support_eq : ∀ e, ((steps e).map PathStep.edge).toFinset = R.support e
  start : ∀ e, ∃ s, (steps e).head? = some s ∧
    s.startVertex = R.vertexMap (A.src e)
  finish : ∀ e, ∃ s, (steps e).getLast? = some s ∧
    s.endVertex = R.vertexMap (A.dst e)
namespace PathBearingRouteSystem
variable (R : EdgeDisjointRouteSystem A P)
theorem link_eq_of_cycle (s t : PathStep P)
    (hst : PathStep.Link s t) (y : P.EdgeWord) (hy : y ∈ P.CycleSpace) :
    y s.edge = y t.edge := by
  have hzero : P.boundary y s.endVertex = 0 := congrFun hy s.endVertex
  rw [hst.2 y] at hzero
  have hneg : -(y t.edge) = y t.edge := by
    have hz : ∀ z : F₂, -z = z := by
      intro z
      fin_cases z
      · rfl
      · rfl
    exact hz _
  have hab := eq_neg_of_add_eq_zero_left hzero
  rw [hneg] at hab
  exact hab
theorem chain_edges_eq (y : P.EdgeWord) (hy : y ∈ P.CycleSpace) :
    ∀ (l : List (PathStep P)), List.Chain' PathStep.Link l →
      ∀ s ∈ l, ∀ t ∈ l, y s.edge = y t.edge := by
  intro l
  induction l with
  | nil =>
      intro _ s hs
      simp at hs
  | cons a l ih =>
      intro hc s hs t ht
      rcases List.mem_cons.mp hs with hs | hs
      · subst s
        rcases List.mem_cons.mp ht with ht | ht
        · subst t
          rfl
        · cases l with
          | nil => simp at ht
          | cons b tail =>
              have hab := (List.isChain_cons_cons.mp hc).1
              have hcb := (List.isChain_cons_cons.mp hc).2
              calc
                y a.edge = y b.edge := link_eq_of_cycle a b hab y hy
                _ = y t.edge := ih hcb b (by simp) t ht
      · rcases List.mem_cons.mp ht with ht | ht
        · subst t
          cases l with
          | nil => simp at hs
          | cons b tail =>
              have hab := (List.isChain_cons_cons.mp hc).1
              have hcb := (List.isChain_cons_cons.mp hc).2
              calc
                y s.edge = y b.edge := ih hcb s hs b (by simp)
                _ = y a.edge := (link_eq_of_cycle a b hab y hy).symm
        · cases l with
          | nil => simp at hs
          | cons b tail =>
              exact ih (List.isChain_cons_cons.mp hc).2 s hs t ht
theorem cycle_word_constant_on_support
    (Q : PathBearingRouteSystem R)
    (y : P.EdgeWord) (hy : y ∈ P.CycleSpace) :
    ∀ e p q, p ∈ R.support e → q ∈ R.support e → y p = y q := by
  classical
  intro e p q hp hq
  have hp' : p ∈ (Q.steps e).map PathStep.edge := by
    have hfin : p ∈ ((Q.steps e).map PathStep.edge).toFinset := by
      rw [Q.support_eq e]
      exact hp
    exact List.mem_toFinset.mp hfin
  have hq' : q ∈ (Q.steps e).map PathStep.edge := by
    have hfin : q ∈ ((Q.steps e).map PathStep.edge).toFinset := by
      rw [Q.support_eq e]
      exact hq
    exact List.mem_toFinset.mp hfin
  rcases List.mem_map.mp hp' with ⟨s, hs, rfl⟩
  rcases List.mem_map.mp hq' with ⟨t, ht, rfl⟩
  exact chain_edges_eq y hy (Q.steps e) (Q.chain e) s hs t ht
end PathBearingRouteSystem
end FiniteMultiGraph
end Erdos1016
end
end
section
noncomputable section
namespace Erdos1016.Proof.SingleCorridorRoute
open Erdos1016
open Erdos1016.FiniteMultiGraph
open Erdos1016.Proof.PhysicalPartition
variable {G : PhysicalGraph}
def routeGraph (G : PhysicalGraph) : FiniteMultiGraph where
  vertexCount := G.vertexCount
  edgeCount := G.edgeCount
  src := G.src
  dst := G.dst
def oneEdgeGraph : FiniteMultiGraph where
  vertexCount := 2
  edgeCount := 1
  src := fun _ => 0
  dst := fun _ => 1
def corridorStart (C : PhysicalCorridor G) : G.Vertex :=
  C.vertices.head (List.length_pos_iff_ne_nil.mp (by rw [C.vertices_length]; omega))
def corridorFinish (C : PhysicalCorridor G) : G.Vertex :=
  C.vertices.getLast (List.length_pos_iff_ne_nil.mp (by rw [C.vertices_length]; omega))
theorem corridorStart_head? (C : PhysicalCorridor G) :
    C.vertices.head? = some (corridorStart C) := by
  exact (List.head_eq_iff_head?_eq_some
    (List.length_pos_iff_ne_nil.mp (by rw [C.vertices_length]; omega))).1 rfl
theorem corridorFinish_getLast? (C : PhysicalCorridor G) :
    C.vertices.getLast? = some (corridorFinish C) := by
  exact List.getLast?_eq_getLast_of_ne_nil
    (List.length_pos_iff_ne_nil.mp (by rw [C.vertices_length]; omega))
def corridorSteps (C : PhysicalCorridor G) :
    List (PathStep (routeGraph G)) :=
  List.ofFn fun i : Fin C.edges.length =>
    let e : G.Edge := C.edges.get i
    let u : G.Vertex := C.vertices.get ⟨i.val, by rw [C.vertices_length]; omega⟩
    let v : G.Vertex := C.vertices.get ⟨i.val + 1, by rw [C.vertices_length]; omega⟩
    { startVertex := u
      edge := e
      endVertex := v
      endpoints := C.step i }
@[simp] theorem corridorSteps_length (C : PhysicalCorridor G) :
    (corridorSteps C).length = C.edges.length := by
  simp [corridorSteps]
theorem corridorSteps_edges (C : PhysicalCorridor G) :
    (corridorSteps C).map PathStep.edge = C.edges := by
  rw [corridorSteps, List.map_ofFn]
  change List.ofFn (C.edges.get) = C.edges
  exact List.ofFn_get _
def CorridorEndpointBoundary (C : PhysicalCorridor G) (s t : G.Vertex) : Prop :=
  (routeGraph G).boundary (edgeSetWord (routeGraph G) C.support) =
    endpointDemand oneEdgeGraph (routeGraph G) (fun v : oneEdgeGraph.Vertex =>
      if v.val = 0 then s else t) ⟨0, by decide⟩
end Erdos1016.Proof.SingleCorridorRoute
end
end
section
noncomputable section
namespace Erdos1016.Proof.SingleSeriesRouteCompression
open Erdos1016
open Erdos1016.FiniteMultiGraph
def edgeIncidenceDegree (P : FiniteMultiGraph) (v : P.Vertex) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : P.Edge => P.src e = v ∨ P.dst e = v).card
abbrev RetainedEdge (P : FiniteMultiGraph) (S : Finset P.Edge) :=
  {e : P.Edge // e ∉ S}
abbrev CompressedEdge (P : FiniteMultiGraph) (S : Finset P.Edge) :=
  Sum (RetainedEdge P S) Unit
private theorem boundary_singleton (P : FiniteMultiGraph) (e : P.Edge) :
    P.boundary (edgeSetWord P {e}) = endpointDemand P P (fun w => w) e := by
  classical
  ext w
  simp only [FiniteMultiGraph.boundary, LinearMap.coe_mk, AddHom.coe_mk,
    edgeSetWord, endpointDemand]
  simp only [Finset.mem_singleton]
  change (∑ f : P.Edge,
      ((if P.src f = w then if f = e then (1 : F₂) else 0 else 0) +
       (if P.dst f = w then if f = e then (1 : F₂) else 0 else 0))) = _
  rw [Finset.sum_add_distrib]
  have hsrc : (∑ f : P.Edge,
      if P.src f = w then if f = e then (1 : F₂) else 0 else 0) =
      if P.src e = w then 1 else 0 := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro f _ hne
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ e)).elim
  have hdst : (∑ f : P.Edge,
      if P.dst f = w then if f = e then (1 : F₂) else 0 else 0) =
      if P.dst e = w then 1 else 0 := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro f _ hne
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ e)).elim
  rw [hsrc, hdst]
private theorem edgeSetWord_image_eq_sum_singletons (P : FiniteMultiGraph)
    {n : ℕ} (path : Fin n → P.Edge) (hinj : Function.Injective path) :
    edgeSetWord P (Finset.univ.image path) =
      ∑ i : Fin n, edgeSetWord P {path i} := by
  classical
  ext e
  simp only [edgeSetWord, Finset.sum_apply]
  by_cases he : e ∈ Finset.univ.image path
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp he
    subst e
    simp only [if_pos (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : path j ≠ path i := fun h => hji (hinj h)
      have hne' : path i ≠ path j := Ne.symm hne
      simp [hne']
    · intro h
      exact (h (Finset.mem_univ i)).elim
  · simp only [if_neg he]
    symm
    simp only [Finset.mem_singleton]
    change (∑ i ∈ Finset.univ,
      if e = path i then (1 : F₂) else 0) = 0
    apply Finset.sum_eq_zero
    intro i hi
    have hne : path i ≠ e := by
      intro h
      apply he
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩
    have hne' : e ≠ path i := Ne.symm hne
    simp [hne']
theorem boundary_image_path_eq_endpoint_sum (P : FiniteMultiGraph)
    {n : ℕ} (path : Fin n → P.Edge) (hinj : Function.Injective path) :
    P.boundary (edgeSetWord P (Finset.univ.image path)) =
      ∑ i : Fin n, endpointDemand P P (fun w => w) (path i) := by
  rw [edgeSetWord_image_eq_sum_singletons P path hinj, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [boundary_singleton P (path i)]
structure RecordedSeriesChain (A P : FiniteMultiGraph)
    (R : EdgeDisjointRouteSystem A P) where
  syntheticEdge : A.Edge
  internalCount : ℕ
  pathVertex : Fin (internalCount + 2) → P.Vertex
  pathEdge : Fin (internalCount + 1) → P.Edge
  vertices_injective : Function.Injective pathVertex
  edges_injective : Function.Injective pathEdge
  path_src : ∀ i : Fin (internalCount + 1),
    P.src (pathEdge i) = pathVertex ⟨i.val, by omega⟩
  path_dst : ∀ i : Fin (internalCount + 1),
    P.dst (pathEdge i) = pathVertex ⟨i.val + 1, by omega⟩
  interior_degree_two : ∀ i : Fin internalCount,
    edgeIncidenceDegree P (pathVertex ⟨i.val + 1, by omega⟩) = 2
  route_support : R.support syntheticEdge =
    Finset.univ.image pathEdge
  source_endpoint : R.vertexMap (A.src syntheticEdge) = pathVertex 0
  target_endpoint : R.vertexMap (A.dst syntheticEdge) =
    pathVertex ⟨internalCount + 1, by omega⟩
  protectedSet : Finset P.Vertex
  protected_nonempty : protectedSet.Nonempty
  source_protected : pathVertex 0 ∈ protectedSet
  target_protected : pathVertex ⟨internalCount + 1, by omega⟩ ∈ protectedSet
  internal_unprotected : ∀ i : Fin internalCount,
    pathVertex ⟨i.val + 1, by omega⟩ ∉ protectedSet
  other_routes_singleton : ∀ e : A.Edge, e ≠ syntheticEdge →
    ∃ p : P.Edge, R.support e = {p}
end Erdos1016.Proof.SingleSeriesRouteCompression
end
end
section
noncomputable section
namespace Erdos1016.Proof.PathBoundaryTelescoping
open Erdos1016
open Erdos1016.FiniteMultiGraph
def pairDemand (P : FiniteMultiGraph) (a b : P.Vertex) : P.Demand :=
  fun w => (if a = w then (1 : F₂) else 0) + (if b = w then 1 else 0)
private theorem f2_one_add_one : (1 : F₂) + 1 = 0 := by
  change (2 : ZMod 2) = 0
  exact ZMod.natCast_self 2
theorem path_pairDemand_sum (P : FiniteMultiGraph) : ∀ {n : ℕ}
    (v : Fin (n + 1) → P.Vertex),
    (∑ i : Fin n, pairDemand P (v i.castSucc) (v i.succ)) =
      pairDemand P (v 0) (v (Fin.last n)) := by
  intro n
  induction n with
  | zero =>
      intro v
      ext w
      by_cases h : v 0 = w <;>
        simp [pairDemand, h, f2_one_add_one]
  | succ n ih =>
      intro v
      let tail : Fin (n + 1) → P.Vertex := fun i => v i.succ
      have htail := ih tail
      rw [Fin.sum_univ_succ]
      have htail' :
          (∑ i : Fin n, pairDemand P
            (v (i.succ.castSucc)) (v (i.succ.succ))) =
            pairDemand P (v (Fin.succ (0 : Fin (n + 1))))
              (v (Fin.last (n + 1))) := by
        simpa only [tail, Fin.succ_castSucc, Fin.succ_last] using htail
      rw [htail']
      ext w
      by_cases h0 : v 0 = w <;>
        by_cases hmid : v 1 = w <;>
        by_cases hlast : v (Fin.last (n + 1)) = w
      all_goals
        simp [pairDemand, h0, hmid, hlast, f2_one_add_one]
end Erdos1016.Proof.PathBoundaryTelescoping
end
end
section
noncomputable section
namespace Erdos1016.Proof.EndpointBoundary
open Erdos1016
open Erdos1016.FiniteMultiGraph
open Erdos1016.Proof.SingleCorridorRoute
open Erdos1016.Proof.PhysicalPartition
open Erdos1016.Proof.SingleSeriesRouteCompression
variable {G : PhysicalGraph}
private def corridorEdgeAt (C : PhysicalCorridor G) :
    Fin C.edges.length → (routeGraph G).Edge := fun i => C.edges.get i
private def corridorVertexAt (C : PhysicalCorridor G) :
    Fin (C.edges.length + 1) → (routeGraph G).Vertex := fun i =>
  C.vertices.get ⟨i.val, by rw [C.vertices_length]; omega⟩
private theorem corridorEdgeAt_injective (C : PhysicalCorridor G) :
    Function.Injective (corridorEdgeAt C) := by
  intro i j hij
  change C.edges.get i = C.edges.get j at hij
  exact (List.nodup_iff_injective_get.mp C.edges_nodup) hij
private theorem corridorEdgeAt_image (C : PhysicalCorridor G) :
    Finset.univ.image (corridorEdgeAt C) = C.support := by
  classical
  ext e
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨i, -, hi⟩
    rw [← hi, PhysicalCorridor.support]
    exact List.mem_toFinset.mpr (List.get_mem C.edges i)
  · intro he
    have he' : e ∈ C.edges := List.mem_toFinset.mp he
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp he'
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
private theorem corridorEdgeAt_endpointDemand_eq_pairDemand (C : PhysicalCorridor G)
    (i : Fin C.edges.length) :
    endpointDemand (routeGraph G) (routeGraph G) (fun x => x)
        (corridorEdgeAt C i) =
      PathBoundaryTelescoping.pairDemand (routeGraph G)
        (corridorVertexAt C i.castSucc) (corridorVertexAt C i.succ) := by
  classical
  ext v
  have hi := C.step i
  dsimp [corridorEdgeAt, corridorVertexAt] at hi ⊢
  have hlt0 : i.1 < C.vertices.length := by rw [C.vertices_length]; omega
  have hlt1 : i.1 + 1 < C.vertices.length := by rw [C.vertices_length]; omega
  rcases hi with hi | hi
  · simp only [routeGraph, endpointDemand, PathBoundaryTelescoping.pairDemand,
      hi.1, hi.2, Fin.succ, Nat.add_comm]
    by_cases h1 : C.vertices[i.1]'hlt0 = v <;> by_cases h2 : C.vertices[i.1 + 1]'hlt1 = v <;> simp [h1, h2]
  · simp only [routeGraph, endpointDemand, PathBoundaryTelescoping.pairDemand,
      hi.1, hi.2, Fin.succ, Nat.add_comm]
    rw [add_comm]
    by_cases h1 : C.vertices[i.1]'hlt0 = v <;> by_cases h2 : C.vertices[i.1 + 1]'hlt1 = v <;> simp [h1, h2]
private theorem corridorEndpoints_are_start_finish (C : PhysicalCorridor G) :
    corridorVertexAt C 0 = corridorStart C ∧
    corridorVertexAt C (Fin.last C.edges.length) = corridorFinish C := by
  constructor
  · simp [corridorVertexAt, corridorStart, List.head_eq_getElem_zero,
      C.vertices_length]; rfl
  · simp [corridorVertexAt, corridorFinish, List.getLast_eq_getElem,
      C.vertices_length]; rfl
theorem corridorEndpointBoundary
    (C : PhysicalCorridor G) :
    CorridorEndpointBoundary C (corridorStart C) (corridorFinish C) := by
  classical
  let pathVertex := corridorVertexAt C
  let pathEdge := corridorEdgeAt C
  have hinj := corridorEdgeAt_injective C
  have himage := corridorEdgeAt_image C
  unfold CorridorEndpointBoundary
  rw [← himage]
  rw [SingleSeriesRouteCompression.boundary_image_path_eq_endpoint_sum
    (routeGraph G) pathEdge hinj]
  rw [show (∑ i : Fin C.edges.length,
      endpointDemand (routeGraph G) (routeGraph G) (fun x => x) (pathEdge i)) =
      ∑ i : Fin C.edges.length,
        PathBoundaryTelescoping.pairDemand (routeGraph G)
          (pathVertex i.castSucc) (pathVertex i.succ) by
        apply Finset.sum_congr rfl
        intro i hi
        exact corridorEdgeAt_endpointDemand_eq_pairDemand C i]
  rw [PathBoundaryTelescoping.path_pairDemand_sum
    (routeGraph G) pathVertex]
  obtain ⟨hstart, hfinish⟩ := corridorEndpoints_are_start_finish C
  ext v
  simp [CorridorEndpointBoundary, endpointDemand,
    PathBoundaryTelescoping.pairDemand, oneEdgeGraph,
    corridorStart, corridorFinish, pathVertex, hstart, hfinish]
end Erdos1016.Proof.EndpointBoundary
end
end
section
noncomputable section
namespace Erdos1016.Proof.PartitionRouteDecomposition
open Erdos1016
open Erdos1016.FiniteMultiGraph
open Erdos1016.Proof.PhysicalPartition
open Erdos1016.Proof.SingleCorridorRoute
open Erdos1016.Proof.EndpointBoundary
variable {G : PhysicalGraph} {P₀ : Finset G.Vertex} {W : Finset G.Edge}
noncomputable def corridorFamily (D : CorridorPartition G P₀ W) :
    List (PhysicalCorridor G) := by
  classical
  exact D.corridors.toFinset.toList
def corridorAt (D : CorridorPartition G P₀ W)
    (e : Fin (corridorFamily D).length) : PhysicalCorridor G :=
  (corridorFamily D).get e
theorem corridorAt_mem (D : CorridorPartition G P₀ W)
    (e : Fin (corridorFamily D).length) : corridorAt D e ∈ D.corridors := by
  classical
  have hmem := List.get_mem (corridorFamily D) e
  change (corridorAt D e) ∈ D.corridors.toFinset.toList at hmem
  have hfin : corridorAt D e ∈ D.corridors.toFinset :=
    Finset.mem_toList.mp hmem
  exact List.mem_toFinset.mp hfin
end Erdos1016.Proof.PartitionRouteDecomposition
end
end
section
noncomputable section
namespace Erdos1016.Proof.ActiveEdgeUniform
open Erdos1016
def ActiveEdge (G : PhysicalGraph) (e : G.Edge) : Prop :=
  ∃ x : G.CycleSpace, x.1 e = 1
end Erdos1016.Proof.ActiveEdgeUniform
end
end
section
noncomputable section
namespace Erdos1016.Proof.ActivePhysicalComponents
open Erdos1016
def activeEdges (G : PhysicalGraph) : Finset G.Edge := by
  classical
  exact Finset.univ.filter (ActiveEdgeUniform.ActiveEdge G)
def activeSubgraph (G : PhysicalGraph) : PhysicalGraph :=
  G.restrictPhysical (activeEdges G)
abbrev ActiveComponent (G : PhysicalGraph) :=
  (activeSubgraph G).toSimpleGraph.ConnectedComponent
noncomputable instance activeComponentFintype (G : PhysicalGraph) :
    Fintype (ActiveComponent G) := Fintype.ofFinite _
def componentOf (G : PhysicalGraph) (v : (activeSubgraph G).Vertex) :
    ActiveComponent G :=
  (activeSubgraph G).toSimpleGraph.connectedComponentMk v
def edgeComponent (G : PhysicalGraph) (e : (activeSubgraph G).Edge) :
    ActiveComponent G :=
  componentOf G ((activeSubgraph G).src e)
theorem edgeComponent_eq_dst (G : PhysicalGraph)
    (e : (activeSubgraph G).Edge) :
    edgeComponent G e = componentOf G ((activeSubgraph G).dst e) := by
  unfold edgeComponent componentOf
  apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
  exact ⟨e, one_ne_zero, Or.inl ⟨rfl, rfl⟩⟩
theorem componentOf_src_eq_dst (G : PhysicalGraph)
    (e : (activeSubgraph G).Edge) :
    componentOf G ((activeSubgraph G).src e) =
      componentOf G ((activeSubgraph G).dst e) :=
  edgeComponent_eq_dst G e
end Erdos1016.Proof.ActivePhysicalComponents
end
end
section
noncomputable section
namespace Erdos1016.Proof.ActivePhysicalComponents
open Erdos1016
end Erdos1016.Proof.ActivePhysicalComponents
end
end
section
noncomputable section
namespace Erdos1016
namespace FiniteMultiGraph
variable {A P : FiniteMultiGraph}
theorem pushDemand_apply_at_image (φ : A.Vertex → P.Vertex)
    (hφ : Function.Injective φ) (d : A.Demand) (v : A.Vertex) :
    pushDemand A P φ d (φ v) = d v := by
  classical
  simp only [pushDemand, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hwv
    have hne : φ w ≠ φ v := fun h => hwv (hφ h)
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ v)).elim
theorem pushDemand_injective_of_injective (φ : A.Vertex → P.Vertex)
    (hφ : Function.Injective φ) :
    Function.Injective (pushDemand A P φ) := by
  intro d₁ d₂ h
  funext v
  have hv := congrFun h (φ v)
  rw [pushDemand_apply_at_image φ hφ d₁ v,
    pushDemand_apply_at_image φ hφ d₂ v] at hv
  exact hv
def contractWord (R : EdgeDisjointRouteSystem A P) (y : P.EdgeWord) :
    A.EdgeWord := fun e => y (Classical.choose (R.nonempty e))
theorem expand_contractWord_eq (R : EdgeDisjointRouteSystem A P)
    (hcover : ∀ p, ∃ e, p ∈ R.support e)
    (hconstant : ∀ (y : P.EdgeWord), y ∈ P.CycleSpace →
      ∀ e p q, p ∈ R.support e → q ∈ R.support e → y p = y q)
    (y : P.EdgeWord) (hy : y ∈ P.CycleSpace) :
    expand A P R (contractWord R y) = y := by
  classical
  funext p
  obtain ⟨e, hp⟩ := hcover p
  have hrepr : Classical.choose (R.nonempty e) ∈ R.support e :=
    Classical.choose_spec (R.nonempty e)
  rw [expand_apply_of_mem_support A P R (contractWord R y) e p hp]
  exact (hconstant y hy e p (Classical.choose (R.nonempty e)) hp hrepr).symm
def cycleExpandMap (R : EdgeDisjointRouteSystem A P) :
    A.CycleSpace →ₗ[F₂] P.CycleSpace where
  toFun x := ⟨expand A P R x.1, expand_cycle_of_boundary_zero A P R x.1 x.2⟩
  map_add' x y := by
    apply Subtype.ext
    exact map_add (expand A P R) x.1 y.1
  map_smul' c x := by
    apply Subtype.ext
    exact map_smul (expand A P R) c x.1
end FiniteMultiGraph
end Erdos1016
end
end
section
noncomputable section
namespace Erdos1016.Proof.SelectedComponentRoutes
open Erdos1016
open Erdos1016.FiniteMultiGraph
open Erdos1016.Proof.ActivePhysicalComponents
theorem cycleExpandMap_bijective_of_injective
    {A P : FiniteMultiGraph} (R : EdgeDisjointRouteSystem A P)
    (hφ : Function.Injective R.vertexMap)
    (hcover : ∀ p : P.Edge, ∃ e : A.Edge, p ∈ R.support e)
    (hconstant : ∀ (y : P.EdgeWord), y ∈ P.CycleSpace →
      ∀ e p q, p ∈ R.support e → q ∈ R.support e → y p = y q) :
    Function.Bijective (cycleExpandMap R) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply expand_injective A P R
    exact congrArg Subtype.val h
  · intro y
    let x : A.EdgeWord := contractWord R y.1
    have hxy : expand A P R x = y.1 :=
      expand_contractWord_eq R hcover hconstant y.1 y.2
    have hboundary : P.boundary (expand A P R x) = 0 := by
      rw [hxy]
      exact y.2
    have hsum : (∑ e, x e • endpointDemand A P R.vertexMap e) = 0 := by
      rw [← boundary_expand_eq_endpoint_sum A P R x]
      exact hboundary
    have hpush : pushDemand A P R.vertexMap (A.boundary x) = 0 := by
      rw [← endpoint_sum_eq_pushDemand_boundary A P R x]
      exact hsum
    have hxzero : A.boundary x = 0 := by
      apply pushDemand_injective_of_injective R.vertexMap hφ
      simpa using hpush
    refine ⟨⟨x, hxzero⟩, ?_⟩
    apply Subtype.ext
    exact hxy
noncomputable def cycleExpandEquiv_of_injective
    {A P : FiniteMultiGraph} (R : EdgeDisjointRouteSystem A P)
    (hφ : Function.Injective R.vertexMap)
    (hcover : ∀ p : P.Edge, ∃ e : A.Edge, p ∈ R.support e)
    (hconstant : ∀ (y : P.EdgeWord), y ∈ P.CycleSpace →
      ∀ e p q, p ∈ R.support e → q ∈ R.support e → y p = y q) :
    A.CycleSpace ≃ₗ[(ZMod 2)] P.CycleSpace :=
  LinearEquiv.ofBijective (cycleExpandMap R)
    (cycleExpandMap_bijective_of_injective R hφ hcover hconstant)
end Erdos1016.Proof.SelectedComponentRoutes
end
end
section
namespace Erdos1016.Proof.PhysicalDegreeTwoCoreComponents
open Erdos1016
noncomputable def protectedOrBranch (G : PhysicalGraph) (P : Finset G.Vertex) : Finset G.Vertex :=
  P ∪ Finset.univ.filter (fun v => G.degree v = 3)
theorem protectedOrBranch_nonempty (G : PhysicalGraph) (P : Finset G.Vertex)
    (hP : P.Nonempty) : (protectedOrBranch G P).Nonempty := by
  exact Finset.Nonempty.mono Finset.subset_union_left hP
end Erdos1016.Proof.PhysicalDegreeTwoCoreComponents
end
section
namespace Erdos1016.Proof.DegreeTwoParity
open Erdos1016
theorem boundary_eq_two_of_degree_two
    (G : PhysicalGraph) (y : G.Word) (v : G.Vertex)
    (e₁ e₂ : G.Edge) (h₁ : G.incident e₁ v) (h₂ : G.incident e₂ v)
    (hne : e₁ ≠ e₂) (hdegree : G.degree v = 2) :
    G.boundary y v = y e₁ + y e₂ := by
  classical
  let star : Finset G.Edge := Finset.univ.filter fun e => G.incident e v
  have hstar_card : star.card = 2 := by
    simpa [star, PhysicalGraph.degree, PhysicalGraph.selectedDegree] using hdegree
  have hmem₁ : e₁ ∈ star := by simp [star, h₁]
  have hmem₂ : e₂ ∈ star := by simp [star, h₂]
  have hstar : star = {e₁, e₂} := by
    ext e
    constructor
    · intro he
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hn
      have hsub : insert e (insert e₁ ({e₂} : Finset G.Edge)) ⊆ star := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact he
        · exact hmem₁
        · exact hmem₂
      have hle := Finset.card_le_card hsub
      rw [hstar_card] at hle
      simp [hne, hn] at hle
    · intro he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hmem₁
      · exact hmem₂
  have hterm (e : G.Edge) :
      (if G.incident e v then y e else 0) =
        (if G.src e = v then y e else 0) +
          (if G.dst e = v then y e else 0) := by
    by_cases hs : G.src e = v
    · have ht : G.dst e ≠ v := by
        intro h
        exact G.noLoops e (hs.trans h.symm)
      simp [PhysicalGraph.incident, hs, ht]
    · by_cases ht : G.dst e = v
      · simp [PhysicalGraph.incident, hs, ht]
      · simp [PhysicalGraph.incident, hs, ht]
  have hsum : (∑ e : G.Edge, if e ∈ star then y e else 0) =
      G.boundary y v := by
    calc
      (∑ e : G.Edge, if e ∈ star then y e else 0) =
          ∑ e : G.Edge, if G.incident e v then y e else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        simp [star]
      _ = G.boundary y v := by
        simp only [PhysicalGraph.boundary]
        apply Finset.sum_congr rfl
        intro e _
        exact hterm e
  have hsum' : (∑ e ∈ star, y e) = G.boundary y v := by
    simpa only [← Finset.sum_filter, Finset.filter_univ_mem] using hsum
  calc
    G.boundary y v = ∑ e ∈ star, y e := hsum'.symm
    _ = ∑ e ∈ ({e₁, e₂} : Finset G.Edge), y e := by rw [hstar]
    _ = y e₁ + y e₂ := by simp [hne]
end Erdos1016.Proof.DegreeTwoParity
end
section
noncomputable section
namespace Erdos1016.Proof.DegreeTwoCorridorRoutes
open Erdos1016
open Erdos1016.FiniteMultiGraph
open Erdos1016.Proof.PhysicalPartition
open Erdos1016.Proof.SingleCorridorRoute
open Erdos1016.Proof.DegreeTwoParity
variable {G : PhysicalGraph}
def corridorStepAt (C : PhysicalCorridor G) (i : Fin C.edges.length) :
    PathStep (routeGraph G) :=
  let e : G.Edge := C.edges.get i
  let u : G.Vertex := C.vertices.get ⟨i.val, by rw [C.vertices_length]; omega⟩
  let v : G.Vertex := C.vertices.get ⟨i.val + 1, by rw [C.vertices_length]; omega⟩
  { startVertex := u
    edge := e
    endVertex := v
    endpoints := C.step i }
private theorem corridorSteps_eq_ofFn (C : PhysicalCorridor G) :
    corridorSteps C = List.ofFn (corridorStepAt C) := by
  rfl
def InternalVerticesDegreeTwo (C : PhysicalCorridor G) : Prop :=
  ∀ i : Fin (C.edges.length - 1),
    G.degree (C.vertices.get ⟨i.val + 1, by rw [C.vertices_length]; omega⟩) = 2
theorem corridorSteps_chain_of_internal_degree_two
    (C : PhysicalCorridor G) (hdegree : InternalVerticesDegreeTwo C) :
    List.Chain' PathStep.Link (corridorSteps C) := by
  change List.IsChain PathStep.Link (corridorSteps C)
  rw [corridorSteps_eq_ofFn, List.isChain_ofFn]
  intro i hi
  let i₀ : Fin C.edges.length := ⟨i, Nat.lt_of_succ_lt hi⟩
  let i₁ : Fin C.edges.length := ⟨i + 1, hi⟩
  let a := corridorStepAt C i₀
  let b := corridorStepAt C i₁
  let mid : G.Vertex := C.vertices.get ⟨i + 1, by rw [C.vertices_length]; omega⟩
  have hmeet : a.endVertex = b.startVertex := by
    rfl
  have h₁ : G.incident a.edge mid := by
    dsimp [a, corridorStepAt, mid]
    have hs := C.step i₀
    rcases hs with hs | hs
    · exact Or.inr hs.2
    · exact Or.inl hs.2
  have h₂ : G.incident b.edge mid := by
    dsimp [b, corridorStepAt, mid]
    have hs := C.step i₁
    rcases hs with hs | hs
    · exact Or.inl hs.1
    · exact Or.inr hs.1
  have hne : a.edge ≠ b.edge := by
    intro he
    have hij : i₀ = i₁ := (List.Nodup.get_inj_iff C.edges_nodup).mp he
    have hv := congrArg Fin.val hij
    simp [i₀, i₁] at hv
  have hdeg : G.degree mid = 2 := by
    dsimp [mid]
    exact hdegree ⟨i, by omega⟩
  refine ⟨hmeet, ?_⟩
  intro y
  change G.boundary y mid = y a.edge + y b.edge
  exact DegreeTwoParity.boundary_eq_two_of_degree_two
    G y mid a.edge b.edge h₁ h₂ hne hdeg
theorem corridorSteps_ne_nil (C : PhysicalCorridor G) (hC : C.edges ≠ []) :
    corridorSteps C ≠ [] := by
  intro hnil
  have := congrArg List.length hnil
  simp [corridorSteps] at this
  exact hC this
theorem corridorSteps_head_start (C : PhysicalCorridor G) (hC : C.edges ≠ []) :
    ((corridorSteps C).head (corridorSteps_ne_nil C hC)).startVertex =
      corridorStart C := by
  have hlen : 0 < C.edges.length := List.length_pos_iff.mpr hC
  have hneOf : List.ofFn (corridorStepAt C) ≠ [] := by
    simpa [corridorSteps_eq_ofFn] using corridorSteps_ne_nil C hC
  have hfirst' : (List.ofFn (corridorStepAt C)).head hneOf =
      corridorStepAt C ⟨0, hlen⟩ := by
    rw [List.head_eq_getElem_zero]
    simp [List.getElem_ofFn, hlen]
  have hfirst : (corridorSteps C).head (corridorSteps_ne_nil C hC) =
      corridorStepAt C ⟨0, hlen⟩ := by
    simpa only [corridorSteps_eq_ofFn] using hfirst'
  rw [hfirst]
  simp [corridorStepAt, corridorStart, List.head_eq_getElem_zero,
    SingleCorridorRoute.routeGraph]
theorem corridorSteps_last_end (C : PhysicalCorridor G) (hC : C.edges ≠ []) :
    ((corridorSteps C).getLast (corridorSteps_ne_nil C hC)).endVertex =
      corridorFinish C := by
  cases hn : C.edges.length with
  | zero => exact (hC (List.length_eq_zero_iff.mp hn)).elim
  | succ n =>
      have hneOf : List.ofFn (corridorStepAt C) ≠ [] := by
        simpa [corridorSteps_eq_ofFn] using corridorSteps_ne_nil C hC
      let iLast : Fin C.edges.length := ⟨n, by omega⟩
      have hlast' : (List.ofFn (corridorStepAt C)).getLast hneOf =
          corridorStepAt C iLast := by
        rw [List.getLast_eq_getElem]
        rw [List.getElem_ofFn]
        congr 1
        apply Fin.ext
        simp [iLast, hn]
      have hlast : (corridorSteps C).getLast (corridorSteps_ne_nil C hC) =
          corridorStepAt C iLast := by
        simpa only [corridorSteps_eq_ofFn] using hlast'
      rw [hlast]
      have hverts : C.vertices.length = C.edges.length + 1 := C.vertices_length
      have hiLast : (iLast : ℕ) = n := by simp [iLast]
      simp [corridorStepAt, corridorFinish, List.getLast_eq_getElem,
        SingleCorridorRoute.routeGraph, hverts, hn, iLast, hiLast]
end Erdos1016.Proof.DegreeTwoCorridorRoutes
end
end
section
noncomputable section
namespace Erdos1016.Proof.CompressedRouteDecomposition
open Erdos1016
open Erdos1016.FiniteMultiGraph
open Erdos1016.Proof.PhysicalPartition
open Erdos1016.Proof.SingleCorridorRoute
open Erdos1016.Proof.DegreeTwoCorridorRoutes
open Erdos1016.Proof.EndpointBoundary
open Erdos1016.Proof.PartitionRouteDecomposition
open Erdos1016.Proof.SelectedComponentRoutes
open Erdos1016.Proof.PhysicalDegreeTwoCoreComponents
variable {G : PhysicalGraph} {P₀ : Finset G.Vertex} {W : Finset G.Edge}
def retainedVertexEquiv :
    Fin (protectedOrBranch G P₀).card ≃
      {v : G.Vertex // v ∈ protectedOrBranch G P₀} :=
  (Finset.equivFin (protectedOrBranch G P₀)).symm
def compressedCorridorGraph (D : CorridorPartition G P₀ W)
    (hendpoints : ∀ C ∈ D.corridors,
      corridorStart C ∈ (protectedOrBranch G P₀) ∧ corridorFinish C ∈ (protectedOrBranch G P₀)) : FiniteMultiGraph where
  vertexCount := (protectedOrBranch G P₀).card
  edgeCount := (corridorFamily D).length
  src e := (Finset.equivFin (protectedOrBranch G P₀))
    ⟨corridorStart (corridorAt D e),
    hendpoints (corridorAt D e) (corridorAt_mem D e) |>.1⟩
  dst e := (Finset.equivFin (protectedOrBranch G P₀))
    ⟨corridorFinish (corridorAt D e),
    hendpoints (corridorAt D e) (corridorAt_mem D e) |>.2⟩
def compressedCorridorVertexMap (D : CorridorPartition G P₀ W)
    (hendpoints : ∀ C ∈ D.corridors,
      corridorStart C ∈ (protectedOrBranch G P₀) ∧ corridorFinish C ∈ (protectedOrBranch G P₀)) :
    (compressedCorridorGraph D hendpoints).Vertex → G.Vertex := fun v =>
  (retainedVertexEquiv (G := G) (P₀ := P₀)) v |>.1
theorem compressedCorridorVertexMap_injective (D : CorridorPartition G P₀ W)
    (hendpoints : ∀ C ∈ D.corridors,
      corridorStart C ∈ (protectedOrBranch G P₀) ∧ corridorFinish C ∈ (protectedOrBranch G P₀)) :
    Function.Injective (compressedCorridorVertexMap D hendpoints) := by
  intro v w hvw
  apply (retainedVertexEquiv (G := G) (P₀ := P₀)).injective
  exact Subtype.ext hvw
@[simp] theorem compressedCorridor_src_image (D : CorridorPartition G P₀ W)
    (hendpoints : ∀ C ∈ D.corridors,
      corridorStart C ∈ (protectedOrBranch G P₀) ∧ corridorFinish C ∈ (protectedOrBranch G P₀))
    (e : (compressedCorridorGraph D hendpoints).Edge) :
    compressedCorridorVertexMap D hendpoints
      ((compressedCorridorGraph D hendpoints).src e) =
        corridorStart (corridorAt D e) := by
  simp [compressedCorridorVertexMap, compressedCorridorGraph, retainedVertexEquiv]
@[simp] theorem compressedCorridor_dst_image (D : CorridorPartition G P₀ W)
    (hendpoints : ∀ C ∈ D.corridors,
      corridorStart C ∈ (protectedOrBranch G P₀) ∧ corridorFinish C ∈ (protectedOrBranch G P₀))
    (e : (compressedCorridorGraph D hendpoints).Edge) :
    compressedCorridorVertexMap D hendpoints
      ((compressedCorridorGraph D hendpoints).dst e) =
        corridorFinish (corridorAt D e) := by
  simp [compressedCorridorVertexMap, compressedCorridorGraph, retainedVertexEquiv]
def compressedCorridorRouteSystem (D : CorridorPartition G P₀ W)
    (hnonempty : ∀ C ∈ D.corridors, C.edges ≠ [])
    (hendpoints : ∀ C ∈ D.corridors,
      corridorStart C ∈ (protectedOrBranch G P₀) ∧ corridorFinish C ∈ (protectedOrBranch G P₀)) :
    EdgeDisjointRouteSystem (compressedCorridorGraph D hendpoints) (routeGraph G) := by
  classical
  refine {
    vertexMap := compressedCorridorVertexMap D hendpoints
    support := fun e => (corridorAt D e).support
    endpoint := ?_
    disjoint := ?_
    nonempty := ?_ }
  · intro e
    let C := corridorAt D e
    have hb := EndpointBoundary.corridorEndpointBoundary C
    have hdem :
        endpointDemand (compressedCorridorGraph D hendpoints) (routeGraph G)
          (compressedCorridorVertexMap D hendpoints) e =
        endpointDemand oneEdgeGraph (routeGraph G)
          (fun v => if v.val = 0 then corridorStart C else corridorFinish C)
          ⟨0, by decide⟩ := by
      ext v
      simp [FiniteMultiGraph.endpointDemand, oneEdgeGraph,
        compressedCorridorGraph, compressedCorridorVertexMap,
        retainedVertexEquiv, C]
    exact hb.trans hdem.symm
  · intro e f hef
    have hget : Function.Injective (corridorFamily D).get :=
      (List.nodup_iff_injective_get).mp (Finset.nodup_toList D.corridors.toFinset)
    have hCne : corridorAt D e ≠ corridorAt D f := by
      intro h
      exact hef (hget h)
    exact D.edge_disjoint (corridorAt D e) (corridorAt_mem D e)
      (corridorAt D f) (corridorAt_mem D f) hCne
  · intro e
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil (corridorAt D e).edges
      (hnonempty (corridorAt D e) (corridorAt_mem D e))
    exact ⟨p, by rw [PhysicalCorridor.support]; exact List.mem_toFinset.mpr hp⟩
private theorem corridorAt_internal_degree_two (D : CorridorPartition G P₀ W)
    (e : Fin (corridorFamily D).length) :
    InternalVerticesDegreeTwo (corridorAt D e) := by
  intro i
  have hC : corridorAt D e ∈ D.corridors := corridorAt_mem D e
  have hlen : (corridorAt D e).vertices.length - 2 =
      (corridorAt D e).edges.length - 1 := by
    have hverts := (corridorAt D e).vertices_length
    omega
  let j : Fin ((corridorAt D e).vertices.length - 2) := ⟨i.val, by
    rw [hlen]
    exact i.isLt⟩
  have hj := D.internal_unprotected_degree_two (corridorAt D e) hC j
  have hd : G.degree ((corridorAt D e).vertices.get ⟨j.val + 1, by
      have hh := (corridorAt D e).vertices_length
      omega⟩) = 2 := hj.2
  simpa [j] using hd
def compressedCorridorPaths (D : CorridorPartition G P₀ W)
    (hnonempty : ∀ C ∈ D.corridors, C.edges ≠ [])
    (hendpoints : ∀ C ∈ D.corridors,
      corridorStart C ∈ (protectedOrBranch G P₀) ∧ corridorFinish C ∈ (protectedOrBranch G P₀)) :
    PathBearingRouteSystem (compressedCorridorRouteSystem D hnonempty hendpoints) := by
  classical
  refine {
    steps := fun e => corridorSteps (corridorAt D e)
    nonempty := ?_
    chain := ?_
    support_eq := ?_
    start := ?_
    finish := ?_ }
  · intro e
    exact corridorSteps_ne_nil (corridorAt D e)
      (hnonempty (corridorAt D e) (corridorAt_mem D e))
  · intro e
    exact corridorSteps_chain_of_internal_degree_two (corridorAt D e)
      (corridorAt_internal_degree_two D e)
  · intro e
    rw [corridorSteps_edges]
    rfl
  · intro e
    let C := corridorAt D e
    have hne := corridorSteps_ne_nil C (hnonempty C (corridorAt_mem D e))
    refine ⟨(corridorSteps C).head hne, ?_, ?_⟩
    · exact (List.head_eq_iff_head?_eq_some hne).1 rfl
    · change ((corridorSteps C).head hne).startVertex =
        compressedCorridorVertexMap D hendpoints
          ((compressedCorridorGraph D hendpoints).src e)
      rw [compressedCorridor_src_image]
      rw [corridorSteps_head_start C (hnonempty C (corridorAt_mem D e))]
  · intro e
    let C := corridorAt D e
    have hne := corridorSteps_ne_nil C (hnonempty C (corridorAt_mem D e))
    refine ⟨(corridorSteps C).getLast hne, ?_, ?_⟩
    · exact List.getLast?_eq_getLast_of_ne_nil hne
    · change ((corridorSteps C).getLast hne).endVertex =
        compressedCorridorVertexMap D hendpoints
          ((compressedCorridorGraph D hendpoints).dst e)
      rw [compressedCorridor_dst_image]
      rw [corridorSteps_last_end C (hnonempty C (corridorAt_mem D e))]
structure CompressedCorridorDecomposition (D : CorridorPartition G P₀ W)
    (hnonempty : ∀ C ∈ D.corridors, C.edges ≠ [])
    (hendpoints : ∀ C ∈ D.corridors,
      corridorStart C ∈ (protectedOrBranch G P₀) ∧ corridorFinish C ∈ (protectedOrBranch G P₀)) where
  paths : PathBearingRouteSystem (compressedCorridorRouteSystem D hnonempty hendpoints)
  edgeLabels_nodup : ∀ e,
    ((paths.steps e).map PathStep.edge).Nodup
  vertexMap_injective : Function.Injective
    (compressedCorridorVertexMap D hendpoints)
  physical_edge_coverage : ∀ p : (routeGraph G).Edge,
    ∃ e, p ∈ (compressedCorridorRouteSystem D hnonempty hendpoints).support e
noncomputable def compressedCorridorDecomposition
    (D : CorridorPartition G P₀ W)
    (hnonempty : ∀ C ∈ D.corridors, C.edges ≠ [])
    (hendpoints : ∀ C ∈ D.corridors,
      corridorStart C ∈ (protectedOrBranch G P₀) ∧ corridorFinish C ∈ (protectedOrBranch G P₀)) :
    CompressedCorridorDecomposition D hnonempty hendpoints := by
  classical
  refine ⟨compressedCorridorPaths D hnonempty hendpoints, ?_,
    compressedCorridorVertexMap_injective D hendpoints, ?_⟩
  · intro e
    change ((corridorSteps (corridorAt D e)).map PathStep.edge).Nodup
    rw [corridorSteps_edges]
    exact (corridorAt D e).edges_nodup
  · intro p
    obtain ⟨C, hC, hp⟩ := D.edge_cover p
    have hCfin : C ∈ D.corridors.toFinset := List.mem_toFinset.mpr hC
    have hCList : C ∈ corridorFamily D := Finset.mem_toList.mpr hCfin
    obtain ⟨e, he⟩ := List.mem_iff_get.mp hCList
    refine ⟨e, ?_⟩
    change p ∈ ((corridorFamily D).get e).support
    rw [he]
    exact hp
noncomputable def compressedCorridor_cycleEquiv (D : CorridorPartition G P₀ W)
    (hnonempty : ∀ C ∈ D.corridors, C.edges ≠ [])
    (hendpoints : ∀ C ∈ D.corridors,
      corridorStart C ∈ (protectedOrBranch G P₀) ∧ corridorFinish C ∈ (protectedOrBranch G P₀)) :
    (compressedCorridorGraph D hendpoints).CycleSpace ≃ₗ[ZMod 2]
      (routeGraph G).CycleSpace := by
  let T := compressedCorridorDecomposition D hnonempty hendpoints
  exact cycleExpandEquiv_of_injective
    (compressedCorridorRouteSystem D hnonempty hendpoints)
    T.vertexMap_injective T.physical_edge_coverage
    (PathBearingRouteSystem.cycle_word_constant_on_support
      (compressedCorridorRouteSystem D hnonempty hendpoints) T.paths)
end Erdos1016.Proof.CompressedRouteDecomposition
end
end
section
noncomputable section
namespace Erdos1016.Proof.CorridorTerminalEdges
open Erdos1016
open Erdos1016.Proof.PhysicalPartition
variable {G : PhysicalGraph}
theorem corridor_first_edge_incident
    (C : PhysicalCorridor G) (hC : C.edges ≠ []) :
    G.incident (C.edges.head hC)
      (C.vertices.head (List.length_pos_iff_ne_nil.mp (by rw [C.vertices_length]; omega))) := by
  have hlen : 0 < C.edges.length := List.length_pos_iff_ne_nil.mpr hC
  have hstep := C.step ⟨0, hlen⟩
  have hedge : C.edges.head hC = C.edges.get ⟨0, hlen⟩ := by
    exact List.head_eq_getElem_zero hC
  have hvertex : C.vertices.head
      (List.length_pos_iff_ne_nil.mp (by rw [C.vertices_length]; omega)) =
        C.vertices.get ⟨0, by rw [C.vertices_length]; omega⟩ := by
    exact List.head_eq_getElem_zero _
  rw [hedge, hvertex]
  rcases hstep with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1
theorem corridor_last_edge_incident
    (C : PhysicalCorridor G) (hC : C.edges ≠ []) :
    G.incident (C.edges.getLast hC)
      (C.vertices.getLast (List.length_pos_iff_ne_nil.mp (by rw [C.vertices_length]; omega))) := by
  have hlen : 0 < C.edges.length := List.length_pos_iff_ne_nil.mpr hC
  let i : Fin C.edges.length := ⟨C.edges.length - 1, by omega⟩
  have hstep := C.step i
  have hedge : C.edges.getLast hC = C.edges.get i := by
    simpa [i] using (List.getLast_eq_getElem hC)
  have hvertex : C.vertices.getLast
      (List.length_pos_iff_ne_nil.mp (by rw [C.vertices_length]; omega)) =
        C.vertices.get ⟨C.edges.length, by rw [C.vertices_length]; omega⟩ := by
    let hV : C.vertices ≠ [] :=
      List.length_pos_iff_ne_nil.mp (by rw [C.vertices_length]; omega)
    have hlastIndex : C.vertices.length - 1 = C.edges.length := by
      rw [C.vertices_length]
      omega
    calc
      C.vertices.getLast hV = C.vertices.get ⟨C.vertices.length - 1, by omega⟩ := by
        exact List.getLast_eq_getElem hV
      _ = C.vertices.get ⟨C.edges.length, by rw [C.vertices_length]; omega⟩ := by
        congr 1
        apply Fin.ext
        exact hlastIndex
  have hi : i.val + 1 = C.edges.length := by
    dsimp [i]
    omega
  have hstepLast :
      G.incident (C.edges.get i)
        (C.vertices.get ⟨C.edges.length, by rw [C.vertices_length]; omega⟩) := by
    rcases hstep with h | h
    · exact Or.inr (by simpa [hi] using h.2)
    · exact Or.inl (by simpa [hi] using h.2)
  rw [hedge, hvertex]
  exact hstepLast
end Erdos1016.Proof.CorridorTerminalEdges
end
end
section
noncomputable section
namespace Erdos1016.Proof.EndpointIncidenceBijection
open Erdos1016
open Erdos1016.FiniteMultiGraph
open Erdos1016.Proof.CleanupSpecification
open Erdos1016.Proof.PhysicalSimpleGraphDegreeBridge
open Erdos1016.Proof.PhysicalPartition
open Erdos1016.Proof.SingleCorridorRoute
open Erdos1016.Proof.CompressedRouteDecomposition
open Erdos1016.Proof.PartitionRouteDecomposition
open Erdos1016.Proof.PhysicalDegreeTwoCoreComponents
open Erdos1016.Proof.CorridorTerminalEdges
def endpointIncidences (M : FiniteMultiGraph) (q : M.Vertex) :=
  Sum {e : M.Edge // M.src e = q} {e : M.Edge // M.dst e = q}
noncomputable instance endpointIncidencesFintype
    (M : FiniteMultiGraph) (q : M.Vertex) : Fintype (endpointIncidences M q) := by
  classical
  unfold endpointIncidences
  infer_instance
def physicalIncidences (G : PhysicalGraph) (v : G.Vertex) :=
  {e : G.Edge // G.incident e v}
noncomputable instance physicalIncidencesFintype
    (G : PhysicalGraph) (v : G.Vertex) : Fintype (physicalIncidences G v) := by
  classical
  unfold physicalIncidences
  infer_instance
theorem endpointIncidences_card
    (M : FiniteMultiGraph) (q : M.Vertex) :
    Fintype.card (endpointIncidences M q) = ambientDegree M q := by
  classical
  unfold ambientDegree
  change Fintype.card
      ({e : M.Edge // M.src e = q} ⊕ {e : M.Edge // M.dst e = q}) =
    (Finset.univ.filter fun e : M.Edge => M.src e = q).card +
      (Finset.univ.filter fun e : M.Edge => M.dst e = q).card
  calc
    Fintype.card
        ({e : M.Edge // M.src e = q} ⊕ {e : M.Edge // M.dst e = q}) =
        Fintype.card {e : M.Edge // M.src e = q} +
          Fintype.card {e : M.Edge // M.dst e = q} := Fintype.card_sum
    _ = (Finset.univ.filter fun e : M.Edge => M.src e = q).card +
          Fintype.card {e : M.Edge // M.dst e = q} := by
      rw [Fintype.card_of_subtype (Finset.univ.filter fun e : M.Edge => M.src e = q)
        (by intro e; simp)]
    _ = (Finset.univ.filter fun e : M.Edge => M.src e = q).card +
          (Finset.univ.filter fun e : M.Edge => M.dst e = q).card := by
      rw [Fintype.card_of_subtype (Finset.univ.filter fun e : M.Edge => M.dst e = q)
        (by intro e; simp)]
theorem physicalIncidences_card
    (G : PhysicalGraph) (v : G.Vertex) :
    Fintype.card (physicalIncidences G v) = G.degree v := by
  classical
  let e : physicalIncidences G v ≃ {p : G.Edge // p ∈ incidentEdges G v} := {
    toFun := fun p => ⟨p.1, by simp [incidentEdges, p.2]⟩
    invFun := fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
    left_inv := by intro p; apply Subtype.ext; rfl
    right_inv := by intro p; apply Subtype.ext; rfl }
  calc
    Fintype.card (physicalIncidences G v) =
        Fintype.card {p : G.Edge // p ∈ incidentEdges G v} := Fintype.card_congr e
    _ = (incidentEdges G v).card := Fintype.card_coe _
    _ = G.degree v := by
      unfold PhysicalGraph.degree PhysicalGraph.selectedDegree incidentEdges
      simp
theorem ambientDegree_eq_physical_degree_of_endpointIncidenceEquiv
    (M : FiniteMultiGraph) (G : PhysicalGraph)
    (vertexMap : M.Vertex → G.Vertex) (q : M.Vertex)
    (hinc : endpointIncidences M q ≃ physicalIncidences G (vertexMap q)) :
    ambientDegree M q = G.degree (vertexMap q) := by
  calc
    ambientDegree M q = Fintype.card (endpointIncidences M q) :=
      (endpointIncidences_card M q).symm
    _ = Fintype.card (physicalIncidences G (vertexMap q)) := Fintype.card_congr hinc
    _ = G.degree (vertexMap q) := physicalIncidences_card G (vertexMap q)
def corridorFirstEdge {G : PhysicalGraph} (C : PhysicalCorridor G)
    (hne : C.edges ≠ []) : G.Edge := C.edges.get ⟨0, by
  have hlen := C.vertices_length
  cases h : C.edges with
  | nil => exact (hne h).elim
  | cons e es => simp [h] at hlen ⊢
  ⟩
def corridorLastEdge {G : PhysicalGraph} (C : PhysicalCorridor G)
    (hne : C.edges ≠ []) : G.Edge := C.edges.get ⟨C.edges.length - 1, by
  have hlen := C.vertices_length
  have hpos : 0 < C.edges.length := List.length_pos_iff_ne_nil.mpr hne
  omega
  ⟩
private theorem corridorStart_eq_firstVertex {G : PhysicalGraph}
    (C : PhysicalCorridor G) :
    corridorStart C = C.vertices.get ⟨0, by
      have h := C.vertices_length
      omega⟩ := by
  simp [corridorStart, List.head_eq_getElem_zero]
private theorem corridorFinish_eq_lastVertex {G : PhysicalGraph}
    (C : PhysicalCorridor G) :
    corridorFinish C = C.vertices.get ⟨C.edges.length, by
      have h := C.vertices_length
      omega⟩ := by
  simp [corridorFinish, List.getLast_eq_getElem, C.vertices_length]
theorem incident_owned_corridor_edge_is_terminal
    {G : PhysicalGraph} {P₀ : Finset G.Vertex} {W : Finset G.Edge}
    (D : CorridorPartition G P₀ W) (Q : Finset G.Vertex)
    (hQ : ∀ v, v ∈ Q → v ∈ P₀ ∨ G.degree v = 3)
    {C : PhysicalCorridor G} (hC : C ∈ D.corridors)
    (hne : C.edges ≠ []) {p : G.Edge} (hp : p ∈ C.support)
    {q : G.Vertex} (hq : q ∈ Q) (hinc : G.incident p q) :
    (p = corridorFirstEdge C hne ∧ corridorStart C = q) ∨
      (p = corridorLastEdge C hne ∧ corridorFinish C = q) := by
  classical
  have hpList : p ∈ C.edges := List.mem_toFinset.mp hp
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hpList
  have hstep := C.step i
  have hpos : C.vertices.get ⟨i.val, by rw [C.vertices_length]; omega⟩ = q ∨
      C.vertices.get ⟨i.val + 1, by rw [C.vertices_length]; omega⟩ = q := by
    rcases hstep with ⟨hs, ht⟩ | ⟨ht, hs⟩
    · rcases hinc with hpq | hpq
      · left
        calc
          C.vertices.get ⟨i.val, by rw [C.vertices_length]; omega⟩ = G.src p := by
            rw [← hi]
            exact hs.symm
          _ = q := hpq
      · right
        calc
          C.vertices.get ⟨i.val + 1, by rw [C.vertices_length]; omega⟩ = G.dst p := by
            rw [← hi]
            exact ht.symm
          _ = q := hpq
    · rcases hinc with hpq | hpq
      · right
        calc
          C.vertices.get ⟨i.val + 1, by rw [C.vertices_length]; omega⟩ = G.src p := by
            rw [← hi]
            exact hs.symm
          _ = q := hpq
      · left
        calc
          C.vertices.get ⟨i.val, by rw [C.vertices_length]; omega⟩ = G.dst p := by
            rw [← hi]
            exact ht.symm
          _ = q := hpq
  have hlen := C.vertices_length
  have hi_lt : i.val < C.edges.length := i.isLt
  rcases hpos with hleft | hright
  · by_cases hi0 : i.val = 0
    · left
      have heq : p = corridorFirstEdge C hne := by
        calc
          p = C.edges.get i := hi.symm
          _ = C.edges.get ⟨0, by
              have hp0 : 0 < C.edges.length := List.length_pos_iff_ne_nil.mpr hne
              omega⟩ := by
            apply (List.Nodup.get_inj_iff C.edges_nodup).mpr
            exact Fin.ext hi0
          _ = corridorFirstEdge C hne := rfl
      refine ⟨heq, ?_⟩
      rw [corridorStart_eq_firstVertex]
      simpa [hi0] using hleft
    · have hiPos : 0 < i.val := by omega
      have hiEnd : i.val < C.edges.length := i.isLt
      have hidx : i.val - 1 < C.vertices.length - 2 := by omega
      have hinternal := D.internal_unprotected_degree_two C hC ⟨i.val - 1, hidx⟩
      have hvertex : C.vertices.get ⟨(i.val - 1) + 1, by
          rw [C.vertices_length]; omega⟩ = q := by
        simpa only [show i.val - 1 + 1 = i.val by omega] using hleft
      rcases hQ q hq with hqP | hq3
      · have hvP : C.vertices.get ⟨(i.val - 1) + 1, by
            rw [C.vertices_length]; omega⟩ ∈ P₀ := by
          rw [hvertex]
          exact hqP
        exact (hinternal.1 hvP).elim
      · have hq2 : G.degree q = 2 := by
          rw [← hvertex]
          exact hinternal.2
        omega
  · by_cases hiLast : i.val + 1 = C.edges.length
    · right
      have heq : p = corridorLastEdge C hne := by
        calc
          p = C.edges.get i := hi.symm
          _ = C.edges.get ⟨C.edges.length - 1, by
              have hp0 : 0 < C.edges.length := List.length_pos_iff_ne_nil.mpr hne
              omega⟩ := by
            apply (List.Nodup.get_inj_iff C.edges_nodup).mpr
            apply Fin.ext
            have hlast : i.val = C.edges.length - 1 := by omega
            exact hlast
          _ = corridorLastEdge C hne := rfl
      refine ⟨heq, ?_⟩
      rw [corridorFinish_eq_lastVertex]
      simpa [hiLast] using hright
    · have hiEnd : i.val + 1 < C.edges.length := by omega
      have hiPos : 0 < i.val + 1 := by omega
      have hidx : i.val < C.vertices.length - 2 := by omega
      have hinternal := D.internal_unprotected_degree_two C hC ⟨i.val, hidx⟩
      have hvertex : C.vertices.get ⟨i.val + 1, by
          rw [C.vertices_length]; omega⟩ = q := hright
      rcases hQ q hq with hqP | hq3
      · have hvP : C.vertices.get ⟨i.val + 1, by rw [C.vertices_length]; omega⟩ ∈ P₀ := by
          rw [hvertex]
          exact hqP
        exact (hinternal.1 hvP).elim
      · have hq2 : G.degree q = 2 := hvertex ▸ hinternal.2
        omega
theorem corridorFirstEdge_eq_head {G : PhysicalGraph}
    (C : PhysicalCorridor G) (hne : C.edges ≠ []) :
    corridorFirstEdge C hne = C.edges.head hne := by
  unfold corridorFirstEdge
  exact (List.head_eq_getElem_zero hne).symm
theorem corridorLastEdge_eq_getLast {G : PhysicalGraph}
    (C : PhysicalCorridor G) (hne : C.edges ≠ []) :
    corridorLastEdge C hne = C.edges.getLast hne := by
  unfold corridorLastEdge
  simpa using (List.getLast_eq_getElem hne).symm
theorem corridor_first_eq_last_length_one {G : PhysicalGraph}
    (C : PhysicalCorridor G) (hne : C.edges ≠ [])
    (heq : corridorFirstEdge C hne = corridorLastEdge C hne) :
    C.edges.length = 1 := by
  have hget : C.edges.get ⟨0, by
      have hp := List.length_pos_iff_ne_nil.mpr hne
      omega⟩ = C.edges.get ⟨C.edges.length - 1, by
      have hp := List.length_pos_iff_ne_nil.mpr hne
      omega⟩ := by
    calc
      C.edges.get ⟨0, by
          have hp := List.length_pos_iff_ne_nil.mpr hne
          omega⟩ = corridorFirstEdge C hne := rfl
      _ = corridorLastEdge C hne := heq
      _ = C.edges.get ⟨C.edges.length - 1, by
          have hp := List.length_pos_iff_ne_nil.mpr hne
          omega⟩ := rfl
  have hidx := (List.Nodup.get_inj_iff C.edges_nodup).mp hget
  have hval : 0 = C.edges.length - 1 := by
    simpa using congrArg Fin.val hidx
  have hpos : 0 < C.edges.length := List.length_pos_iff_ne_nil.mpr hne
  omega
theorem corridor_start_ne_finish_of_length_one {G : PhysicalGraph}
    (C : PhysicalCorridor G) (hlen : C.edges.length = 1) :
    corridorStart C ≠ corridorFinish C := by
  intro heq
  have hi : 0 < C.edges.length := by omega
  have hstep := C.step ⟨0, hi⟩
  have hstart := corridorStart_eq_firstVertex C
  have hfinish := corridorFinish_eq_lastVertex C
  rcases hstep with ⟨hs, ht⟩ | ⟨ht, hs⟩
  · apply G.noLoops (C.edges.get ⟨0, hi⟩)
    have hlast : C.vertices.get ⟨C.edges.length, by
        rw [C.vertices_length]; omega⟩ =
        C.vertices.get ⟨1, by rw [C.vertices_length, hlen]; omega⟩ := by
      apply congrArg C.vertices.get
      apply Fin.ext
      exact hlen
    have hdst : corridorFinish C = G.dst (C.edges.get ⟨0, hi⟩) := by
      calc
        corridorFinish C = C.vertices.get ⟨C.edges.length, by
            rw [C.vertices_length]; omega⟩ := corridorFinish_eq_lastVertex C
        _ = C.vertices.get ⟨1, by rw [C.vertices_length, hlen]; omega⟩ := hlast
        _ = G.dst (C.edges.get ⟨0, hi⟩) := by simpa using ht.symm
    calc
      G.src (C.edges.get ⟨0, hi⟩) = corridorStart C := hs.trans hstart.symm
      _ = corridorFinish C := heq
      _ = G.dst (C.edges.get ⟨0, hi⟩) := hdst
  · apply G.noLoops (C.edges.get ⟨0, hi⟩)
    have hlast : C.vertices.get ⟨1, by
        rw [C.vertices_length, hlen]; omega⟩ =
        C.vertices.get ⟨C.edges.length, by
          rw [C.vertices_length]; omega⟩ := by
      apply congrArg C.vertices.get
      apply Fin.ext
      exact hlen.symm
    have hsrc : G.src (C.edges.get ⟨0, hi⟩) = corridorFinish C := by
      calc
        G.src (C.edges.get ⟨0, hi⟩) = C.vertices.get ⟨1, by
            rw [C.vertices_length, hlen]; omega⟩ := hs
        _ = C.vertices.get ⟨C.edges.length, by
            rw [C.vertices_length]; omega⟩ := hlast
        _ = corridorFinish C := (corridorFinish_eq_lastVertex C).symm
    calc
      G.src (C.edges.get ⟨0, hi⟩) = corridorFinish C := hsrc
      _ = corridorStart C := heq.symm
      _ = G.dst (C.edges.get ⟨0, hi⟩) := hstart.trans ht.symm
def corridorEndpointSlotEdge
    {G : PhysicalGraph} {P₀ : Finset G.Vertex} {W : Finset G.Edge}
    (D : CorridorPartition G P₀ W)
    (hnonempty : ∀ C ∈ D.corridors, C.edges ≠ [])
    (hendpoints : ∀ C, C ∈ D.corridors →
      corridorStart C ∈ protectedOrBranch G P₀ ∧
        corridorFinish C ∈ protectedOrBranch G P₀)
    {q : (compressedCorridorGraph D hendpoints).Vertex}
    (i : endpointIncidences (compressedCorridorGraph D hendpoints) q) : G.Edge :=
  match i with
  | Sum.inl a =>
      let C := corridorAt D a.1
      corridorFirstEdge C (hnonempty C (corridorAt_mem D a.1))
  | Sum.inr a =>
      let C := corridorAt D a.1
      corridorLastEdge C (hnonempty C (corridorAt_mem D a.1))
def corridorEndpointSlotIndex
    {G : PhysicalGraph} {P₀ : Finset G.Vertex} {W : Finset G.Edge}
    (D : CorridorPartition G P₀ W)
    (hendpoints : ∀ C, C ∈ D.corridors →
      corridorStart C ∈ protectedOrBranch G P₀ ∧
        corridorFinish C ∈ protectedOrBranch G P₀)
    {q : (compressedCorridorGraph D hendpoints).Vertex}
    (i : endpointIncidences (compressedCorridorGraph D hendpoints) q) :
    Fin (corridorFamily D).length :=
  match i with
  | Sum.inl a => a.1
  | Sum.inr a => a.1
theorem corridorEndpointSlotEdge_mem_support
    {G : PhysicalGraph} {P₀ : Finset G.Vertex} {W : Finset G.Edge}
    (D : CorridorPartition G P₀ W)
    (hnonempty : ∀ C ∈ D.corridors, C.edges ≠ [])
    (hendpoints : ∀ C, C ∈ D.corridors →
      corridorStart C ∈ protectedOrBranch G P₀ ∧
        corridorFinish C ∈ protectedOrBranch G P₀)
    {q : (compressedCorridorGraph D hendpoints).Vertex}
    (i : endpointIncidences (compressedCorridorGraph D hendpoints) q) :
    corridorEndpointSlotEdge D hnonempty hendpoints i ∈
      (corridorAt D (corridorEndpointSlotIndex D hendpoints i)).support := by
  cases i with
  | inl a =>
      change corridorFirstEdge (corridorAt D a.1)
        (hnonempty _ (corridorAt_mem D a.1)) ∈ (corridorAt D a.1).support
      rw [PhysicalCorridor.support]
      apply List.mem_toFinset.mpr
      rw [corridorFirstEdge_eq_head]
      exact List.head_mem _
  | inr a =>
      change corridorLastEdge (corridorAt D a.1)
        (hnonempty _ (corridorAt_mem D a.1)) ∈ (corridorAt D a.1).support
      rw [PhysicalCorridor.support]
      apply List.mem_toFinset.mpr
      rw [corridorLastEdge_eq_getLast]
      exact List.getLast_mem _
private theorem corridorAt_injective {G : PhysicalGraph} {P₀ : Finset G.Vertex}
    {W : Finset G.Edge} (D : CorridorPartition G P₀ W) :
    Function.Injective (corridorAt D) := by
  classical
  intro e f hef
  have hget : Function.Injective (corridorFamily D).get :=
    (List.nodup_iff_injective_get).mp (Finset.nodup_toList D.corridors.toFinset)
  exact hget hef
private theorem corridorAt_eq_of_shared_edges
    {G : PhysicalGraph} {P₀ : Finset G.Vertex} {W : Finset G.Edge}
    (D : CorridorPartition G P₀ W)
    {e f : Fin (corridorFamily D).length} {p : G.Edge}
    (hp : p ∈ (corridorAt D e).support)
    (hf : p ∈ (corridorAt D f).support) :
    corridorAt D e = corridorAt D f := by
  classical
  by_contra hne
  have hdisj := D.edge_disjoint (corridorAt D e) (corridorAt_mem D e)
    (corridorAt D f) (corridorAt_mem D f) hne
  exact (Finset.disjoint_left.mp hdisj) hp hf
theorem corridorEndpointSlotEdge_injective
    {G : PhysicalGraph} {P₀ : Finset G.Vertex} {W : Finset G.Edge}
    (D : CorridorPartition G P₀ W)
    (hnonempty : ∀ C ∈ D.corridors, C.edges ≠ [])
    (hendpoints : ∀ C, C ∈ D.corridors →
      corridorStart C ∈ protectedOrBranch G P₀ ∧
        corridorFinish C ∈ protectedOrBranch G P₀)
    {q : (compressedCorridorGraph D hendpoints).Vertex} :
    Function.Injective (corridorEndpointSlotEdge D hnonempty hendpoints
      (q := q)) := by
  intro i j hij
  cases i with
  | inl a =>
    cases j with
    | inl b =>
        have ha : corridorEndpointSlotEdge D hnonempty hendpoints (Sum.inl a) ∈
            (corridorAt D a.1).support :=
          corridorEndpointSlotEdge_mem_support D hnonempty hendpoints (Sum.inl a)
        have hb : corridorEndpointSlotEdge D hnonempty hendpoints (Sum.inl b) ∈
            (corridorAt D b.1).support :=
          corridorEndpointSlotEdge_mem_support D hnonempty hendpoints (Sum.inl b)
        have hcorr := corridorAt_eq_of_shared_edges D ha (by rw [hij]; exact hb)
        have hab : a.1 = b.1 := corridorAt_injective D hcorr
        apply congrArg Sum.inl
        exact Subtype.ext hab
    | inr b =>
        have ha : corridorEndpointSlotEdge D hnonempty hendpoints (Sum.inl a) ∈
            (corridorAt D a.1).support :=
          corridorEndpointSlotEdge_mem_support D hnonempty hendpoints (Sum.inl a)
        have hb : corridorEndpointSlotEdge D hnonempty hendpoints (Sum.inr b) ∈
            (corridorAt D b.1).support :=
          corridorEndpointSlotEdge_mem_support D hnonempty hendpoints (Sum.inr b)
        have hcorr := corridorAt_eq_of_shared_edges D ha (by rw [hij]; exact hb)
        have hab : a.1 = b.1 := corridorAt_injective D hcorr
        have hfirstlast : corridorFirstEdge (corridorAt D a.1)
            (hnonempty _ (corridorAt_mem D a.1)) =
            corridorLastEdge (corridorAt D a.1)
              (hnonempty _ (corridorAt_mem D a.1)) := by
          change corridorFirstEdge (corridorAt D a.1)
              (hnonempty _ (corridorAt_mem D a.1)) =
            corridorLastEdge (corridorAt D b.1)
              (hnonempty _ (corridorAt_mem D b.1)) at hij
          rw [← hab] at hij
          exact hij
        have hstart : corridorStart (corridorAt D a.1) =
            compressedCorridorVertexMap D hendpoints q := by
          calc
            corridorStart (corridorAt D a.1) =
                compressedCorridorVertexMap D hendpoints
                  ((compressedCorridorGraph D hendpoints).src a.1) := by simp
            _ = compressedCorridorVertexMap D hendpoints q :=
              congrArg (compressedCorridorVertexMap D hendpoints) a.2
        have hfinish : corridorFinish (corridorAt D a.1) =
            compressedCorridorVertexMap D hendpoints q := by
          calc
            corridorFinish (corridorAt D a.1) =
                corridorFinish (corridorAt D b.1) := by rw [hab]
            _ = compressedCorridorVertexMap D hendpoints
                  ((compressedCorridorGraph D hendpoints).dst b.1) := by simp
            _ = compressedCorridorVertexMap D hendpoints q :=
              congrArg (compressedCorridorVertexMap D hendpoints) b.2
        have hclosed : corridorStart (corridorAt D a.1) =
            corridorFinish (corridorAt D a.1) := hstart.trans hfinish.symm
        have hlen := corridor_first_eq_last_length_one _
          (hnonempty _ (corridorAt_mem D a.1)) hfirstlast
        exact (corridor_start_ne_finish_of_length_one _ hlen hclosed).elim
  | inr a =>
    cases j with
    | inl b =>
        have hb : corridorEndpointSlotEdge D hnonempty hendpoints (Sum.inl b) ∈
            (corridorAt D b.1).support :=
          corridorEndpointSlotEdge_mem_support D hnonempty hendpoints (Sum.inl b)
        have ha : corridorEndpointSlotEdge D hnonempty hendpoints (Sum.inr a) ∈
            (corridorAt D a.1).support :=
          corridorEndpointSlotEdge_mem_support D hnonempty hendpoints (Sum.inr a)
        have hcorr := corridorAt_eq_of_shared_edges D hb (by rw [hij.symm]; exact ha)
        have hba : b.1 = a.1 := corridorAt_injective D hcorr
        have hfirstlast : corridorFirstEdge (corridorAt D b.1)
            (hnonempty _ (corridorAt_mem D b.1)) =
            corridorLastEdge (corridorAt D b.1)
              (hnonempty _ (corridorAt_mem D b.1)) := by
          have hij' := hij.symm
          change corridorFirstEdge (corridorAt D b.1)
              (hnonempty _ (corridorAt_mem D b.1)) =
            corridorLastEdge (corridorAt D a.1)
              (hnonempty _ (corridorAt_mem D a.1)) at hij'
          rw [← hba] at hij'
          exact hij'
        have hstart : corridorStart (corridorAt D b.1) =
            compressedCorridorVertexMap D hendpoints q := by
          calc
            corridorStart (corridorAt D b.1) =
                compressedCorridorVertexMap D hendpoints
                  ((compressedCorridorGraph D hendpoints).src b.1) := by simp
            _ = compressedCorridorVertexMap D hendpoints q :=
              congrArg (compressedCorridorVertexMap D hendpoints) b.2
        have hfinish : corridorFinish (corridorAt D b.1) =
            compressedCorridorVertexMap D hendpoints q := by
          calc
            corridorFinish (corridorAt D b.1) =
                corridorFinish (corridorAt D a.1) := by rw [hba]
            _ = compressedCorridorVertexMap D hendpoints
                  ((compressedCorridorGraph D hendpoints).dst a.1) := by simp
            _ = compressedCorridorVertexMap D hendpoints q :=
              congrArg (compressedCorridorVertexMap D hendpoints) a.2
        have hclosed : corridorStart (corridorAt D b.1) =
            corridorFinish (corridorAt D b.1) := hstart.trans hfinish.symm
        have hlen := corridor_first_eq_last_length_one _
          (hnonempty _ (corridorAt_mem D b.1)) hfirstlast
        exact (corridor_start_ne_finish_of_length_one _ hlen hclosed).elim
    | inr b =>
        have ha : corridorEndpointSlotEdge D hnonempty hendpoints (Sum.inr a) ∈
            (corridorAt D a.1).support :=
          corridorEndpointSlotEdge_mem_support D hnonempty hendpoints (Sum.inr a)
        have hb : corridorEndpointSlotEdge D hnonempty hendpoints (Sum.inr b) ∈
            (corridorAt D b.1).support :=
          corridorEndpointSlotEdge_mem_support D hnonempty hendpoints (Sum.inr b)
        have hcorr := corridorAt_eq_of_shared_edges D ha (by rw [hij]; exact hb)
        have hab : a.1 = b.1 := corridorAt_injective D hcorr
        apply congrArg Sum.inr
        exact Subtype.ext hab
theorem corridorEndpointSlotEdge_incident
    {G : PhysicalGraph} {P₀ : Finset G.Vertex} {W : Finset G.Edge}
    (D : CorridorPartition G P₀ W)
    (hnonempty : ∀ C ∈ D.corridors, C.edges ≠ [])
    (hendpoints : ∀ C, C ∈ D.corridors →
      corridorStart C ∈ protectedOrBranch G P₀ ∧
        corridorFinish C ∈ protectedOrBranch G P₀)
    {q : (compressedCorridorGraph D hendpoints).Vertex}
    (i : endpointIncidences (compressedCorridorGraph D hendpoints) q) :
    G.incident (corridorEndpointSlotEdge D hnonempty hendpoints i)
      (compressedCorridorVertexMap D hendpoints q) := by
  cases i with
  | inl a =>
      have hv : corridorStart (corridorAt D a.1) =
          compressedCorridorVertexMap D hendpoints q := by
        calc
          corridorStart (corridorAt D a.1) =
              compressedCorridorVertexMap D hendpoints
                ((compressedCorridorGraph D hendpoints).src a.1) := by simp
          _ = compressedCorridorVertexMap D hendpoints q :=
            congrArg (compressedCorridorVertexMap D hendpoints) a.2
      change G.incident (corridorFirstEdge (corridorAt D a.1)
        (hnonempty _ (corridorAt_mem D a.1)))
        (compressedCorridorVertexMap D hendpoints q)
      rw [corridorFirstEdge_eq_head, ← hv]
      exact corridor_first_edge_incident _ (hnonempty _ (corridorAt_mem D a.1))
  | inr a =>
      have hv : corridorFinish (corridorAt D a.1) =
          compressedCorridorVertexMap D hendpoints q := by
        calc
          corridorFinish (corridorAt D a.1) =
              compressedCorridorVertexMap D hendpoints
                ((compressedCorridorGraph D hendpoints).dst a.1) := by simp
          _ = compressedCorridorVertexMap D hendpoints q :=
            congrArg (compressedCorridorVertexMap D hendpoints) a.2
      change G.incident (corridorLastEdge (corridorAt D a.1)
        (hnonempty _ (corridorAt_mem D a.1)))
        (compressedCorridorVertexMap D hendpoints q)
      rw [corridorLastEdge_eq_getLast, ← hv]
      exact corridor_last_edge_incident _ (hnonempty _ (corridorAt_mem D a.1))
theorem incident_edge_has_endpoint_slot
    {G : PhysicalGraph} {P₀ : Finset G.Vertex} {W : Finset G.Edge}
    (D : CorridorPartition G P₀ W)
    (hnonempty : ∀ C ∈ D.corridors, C.edges ≠ [])
    (hendpoints : ∀ C, C ∈ D.corridors →
      corridorStart C ∈ protectedOrBranch G P₀ ∧
        corridorFinish C ∈ protectedOrBranch G P₀)
    {q : (compressedCorridorGraph D hendpoints).Vertex}
    {p : G.Edge}
    (hp : G.incident p (compressedCorridorVertexMap D hendpoints q)) :
    ∃ i : endpointIncidences (compressedCorridorGraph D hendpoints) q,
      corridorEndpointSlotEdge D hnonempty hendpoints i = p := by
  classical
  obtain ⟨C, hC, hpC⟩ := D.edge_cover p
  have hCne := hnonempty C hC
  have hterminal := incident_owned_corridor_edge_is_terminal D
    (protectedOrBranch G P₀)
    (by
      intro v hv
      simpa [protectedOrBranch] using hv)
    hC hCne hpC (retainedVertexEquiv (G := G) (P₀ := P₀) q).2 hp
  have hmemFamily : C ∈ corridorFamily D := by
    change C ∈ D.corridors.toFinset.toList
    exact Finset.mem_toList.mpr (List.mem_toFinset.mpr hC)
  obtain ⟨a, he⟩ := List.mem_iff_get.mp hmemFamily
  have hCa : corridorAt D a = C := he
  rcases hterminal with ⟨hfirst, hstart⟩ | ⟨hlast, hfinish⟩
  · let i : endpointIncidences (compressedCorridorGraph D hendpoints) q :=
      Sum.inl ⟨a, by
        apply (compressedCorridorVertexMap_injective D hendpoints)
        calc
          compressedCorridorVertexMap D hendpoints
              ((compressedCorridorGraph D hendpoints).src a) =
              corridorStart (corridorAt D a) := by
                exact compressedCorridor_src_image D hendpoints a
          _ = corridorStart C := by rw [hCa]
          _ = compressedCorridorVertexMap D hendpoints q := by
            rw [hstart]
            rfl⟩
    refine ⟨i, ?_⟩
    have hfirstAt : corridorFirstEdge (corridorAt D a)
        (hnonempty (corridorAt D a) (corridorAt_mem D a)) =
          corridorFirstEdge C hCne := by
      simp [hCa]
    exact hfirstAt.trans hfirst.symm
  · let i : endpointIncidences (compressedCorridorGraph D hendpoints) q :=
      Sum.inr ⟨a, by
        apply (compressedCorridorVertexMap_injective D hendpoints)
        calc
          compressedCorridorVertexMap D hendpoints
              ((compressedCorridorGraph D hendpoints).dst a) =
              corridorFinish (corridorAt D a) := by
                exact compressedCorridor_dst_image D hendpoints a
          _ = corridorFinish C := by rw [hCa]
          _ = compressedCorridorVertexMap D hendpoints q := by
            rw [hfinish]
            rfl⟩
    refine ⟨i, ?_⟩
    have hlastAt : corridorLastEdge (corridorAt D a)
        (hnonempty (corridorAt D a) (corridorAt_mem D a)) =
          corridorLastEdge C hCne := by
      simp [hCa]
    exact hlastAt.trans hlast.symm
def corridorEndpointIncidenceMap
    {G : PhysicalGraph} {P₀ : Finset G.Vertex} {W : Finset G.Edge}
    (D : CorridorPartition G P₀ W)
    (hnonempty : ∀ C ∈ D.corridors, C.edges ≠ [])
    (hendpoints : ∀ C, C ∈ D.corridors →
      corridorStart C ∈ protectedOrBranch G P₀ ∧
        corridorFinish C ∈ protectedOrBranch G P₀)
    (q : (compressedCorridorGraph D hendpoints).Vertex) :
    endpointIncidences (compressedCorridorGraph D hendpoints) q ≃
      physicalIncidences G (compressedCorridorVertexMap D hendpoints q) := by
  classical
  let f : endpointIncidences (compressedCorridorGraph D hendpoints) q →
      physicalIncidences G (compressedCorridorVertexMap D hendpoints q) := fun i =>
    ⟨corridorEndpointSlotEdge D hnonempty hendpoints i,
      corridorEndpointSlotEdge_incident D hnonempty hendpoints i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      apply corridorEndpointSlotEdge_injective D hnonempty hendpoints
      exact congrArg Subtype.val hij
    · intro p
      obtain ⟨i, hi⟩ := incident_edge_has_endpoint_slot D hnonempty hendpoints p.2
      refine ⟨i, ?_⟩
      apply Subtype.ext
      exact hi
  exact Equiv.ofBijective f hf
theorem compressedCorridor_ambientDegree_eq_physical_degree
    {G : PhysicalGraph} {P₀ : Finset G.Vertex} {W : Finset G.Edge}
    (D : CorridorPartition G P₀ W)
    (hnonempty : ∀ C ∈ D.corridors, C.edges ≠ [])
    (hendpoints : ∀ C, C ∈ D.corridors →
      corridorStart C ∈ protectedOrBranch G P₀ ∧
        corridorFinish C ∈ protectedOrBranch G P₀)
    (q : (compressedCorridorGraph D hendpoints).Vertex) :
    ambientDegree (compressedCorridorGraph D hendpoints) q =
      G.degree (compressedCorridorVertexMap D hendpoints q) :=
  ambientDegree_eq_physical_degree_of_endpointIncidenceEquiv
    (compressedCorridorGraph D hendpoints) G
    (compressedCorridorVertexMap D hendpoints) q
    (corridorEndpointIncidenceMap D hnonempty hendpoints q)
end Erdos1016.Proof.EndpointIncidenceBijection
end
end
section
namespace Erdos1016.Proof.EdgeSeedConstruction
open Erdos1016
open Erdos1016.Proof.PhysicalPartition
def singletonCorridor (G : PhysicalGraph) (e : G.Edge) : PhysicalCorridor G := by
  refine ⟨[e], [G.src e, G.dst e], by simp, by simp, ?_⟩
  intro i
  cases i with
  | mk i hi =>
      simp at hi
      subst i
      simp
theorem singletonCorridor_support (G : PhysicalGraph) (e : G.Edge) :
    (singletonCorridor G e).support = {e} := by
  simp [singletonCorridor, PhysicalCorridor.support]
end Erdos1016.Proof.EdgeSeedConstruction
end
section
noncomputable section
namespace Erdos1016.Proof.ComponentIncidenceSaturation
open Erdos1016
open SimpleGraph
open Erdos1016.Proof.PhysicalSimpleGraphDegreeBridge
open Erdos1016.Proof.PhysicalPartition
local instance {V : Type*} (H : SimpleGraph V) : DecidableRel H.Adj := Classical.decRel _
private theorem incidentEdges_card_eq_degree (G : PhysicalGraph) (v : G.Vertex) :
    (incidentEdges G v).card = G.degree v := by
  classical
  letI := neighborFintype G v
  calc
    (incidentEdges G v).card = Fintype.card {e : G.Edge // e ∈ incidentEdges G v} :=
      (Fintype.card_coe (incidentEdges G v)).symm
    _ = Fintype.card {w : G.Vertex // w ∈ G.toSimpleGraph.neighborFinset v} :=
      Fintype.card_congr (incidentNeighborEquiv G v)
    _ = (G.toSimpleGraph.neighborFinset v).card := Fintype.card_coe _
    _ = G.degree v :=
      (PhysicalSimpleGraphDegreeBridge.degree_eq_neighborFinset_card G v).symm
theorem incident_edge_at_internal_vertex_mem_support
    (G : PhysicalGraph) (C : PhysicalCorridor G)
    (i : Fin (C.vertices.length - 2))
    (e : G.Edge)
    (hdegree : G.degree (C.vertices.get ⟨i.val + 1, by
      have hlen := C.vertices_length
      omega⟩) = 2)
    (he : G.incident e (C.vertices.get ⟨i.val + 1, by
      have hlen := C.vertices_length
      omega⟩)) :
    e ∈ C.support := by
  classical
  let j₀ : Fin C.edges.length := ⟨i.val, by
    have hlen := C.vertices_length
    omega⟩
  let j₁ : Fin C.edges.length := ⟨i.val + 1, by
    have hlen := C.vertices_length
    omega⟩
  let e₀ := C.edges.get j₀
  let e₁ := C.edges.get j₁
  have hidx : j₀ ≠ j₁ := by
    intro hh
    have : i.val = i.val + 1 := congrArg Fin.val hh
    omega
  have hedges_ne : e₀ ≠ e₁ := by
    intro hh
    have hh' := C.edges_nodup.get_inj_iff.mp hh
    exact hidx hh'
  have hv0 : G.incident e₀
      (C.vertices.get ⟨i.val + 1, by
        have hlen := C.vertices_length
        omega⟩) := by
    have hs := C.step j₀
    dsimp [e₀, j₀] at hs
    rcases hs with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  have hv1 : G.incident e₁
      (C.vertices.get ⟨i.val + 1, by
        have hlen := C.vertices_length
        omega⟩) := by
    have hs := C.step j₁
    dsimp [e₁, j₁] at hs
    rcases hs with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have he₀ : e₀ ∈ incidentEdges G
      (C.vertices.get ⟨i.val + 1, by
        have hlen := C.vertices_length
        omega⟩) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩
  have he₁ : e₁ ∈ incidentEdges G
      (C.vertices.get ⟨i.val + 1, by
        have hlen := C.vertices_length
        omega⟩) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩
  have hsub : ({e₀, e₁} : Finset G.Edge) ⊆ incidentEdges G
      (C.vertices.get ⟨i.val + 1, by
        have hlen := C.vertices_length
        omega⟩) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact he₀
    · exact he₁
  have hcard : ({e₀, e₁} : Finset G.Edge).card = 2 := by
    simp [hedges_ne]
  have hinc_card : (incidentEdges G
      (C.vertices.get ⟨i.val + 1, by
        have hlen := C.vertices_length
        omega⟩)).card = 2 := by
    rw [incidentEdges_card_eq_degree, hdegree]
  have heq : ({e₀, e₁} : Finset G.Edge) = incidentEdges G
      (C.vertices.get ⟨i.val + 1, by
        have hlen := C.vertices_length
        omega⟩) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hinc_card, hcard]
  have he' : e ∈ incidentEdges G
      (C.vertices.get ⟨i.val + 1, by
        have hlen := C.vertices_length
        omega⟩) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  rw [← heq] at he'
  simp only [Finset.mem_insert, Finset.mem_singleton] at he'
  rcases he' with rfl | rfl
  · change C.edges.get j₀ ∈ C.edges.toFinset
    exact List.mem_toFinset.mpr (List.get_mem _ _)
  · change C.edges.get j₁ ∈ C.edges.toFinset
    exact List.mem_toFinset.mpr (List.get_mem _ _)
open scoped Classical in
theorem component_incident_edge_mem_support
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2)
    (c : (G.toSimpleGraph.induce {v | v ∉ P}).ConnectedComponent)
    (a b u w : G.Vertex) (p : G.toSimpleGraph.Walk a b)
    (Ccorr : PhysicalCorridor G)
    (hsupport : p.support.toFinset = (c.supp.toFinset).map
      (Function.Embedding.subtype fun v => v ∉ P))
    (hverts : Ccorr.vertices = u :: p.support ++ [w]) :
    ∀ e : G.Edge,
      (G.src e ∈ (c.supp.toFinset).map
          (Function.Embedding.subtype fun v => v ∉ P) ∨
       G.dst e ∈ (c.supp.toFinset).map
          (Function.Embedding.subtype fun v => v ∉ P)) →
      e ∈ Ccorr.support := by
  intro e he
  rcases he with hs | ht
  · have hspath : G.src e ∈ p.support := by
      have hmem : G.src e ∈ p.support.toFinset := hsupport ▸ hs
      simpa using hmem
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hspath
    have hlen : Ccorr.vertices.length - 2 = p.support.length := by
      rw [hverts]
      simp
    let i : Fin (Ccorr.vertices.length - 2) := ⟨j.val, by
      rw [hlen]
      exact j.isLt⟩
    have hvertexElem : Ccorr.vertices[j.val + 1] = G.src e := by
      simpa [hverts, List.get_eq_getElem, List.getElem_append_left j.isLt] using hj
    have hvertex : Ccorr.vertices.get ⟨i.val + 1, by
        have hvl := Ccorr.vertices_length
        omega⟩ = G.src e := by
      simpa [i, List.get_eq_getElem] using hvertexElem
    have hsrcP : G.src e ∉ P := by
      obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hs
      exact hz ▸ z.2
    exact incident_edge_at_internal_vertex_mem_support G Ccorr i e
      (by rw [hvertex]; exact hdegree (G.src e) hsrcP)
      (by rw [hvertex]; exact Or.inl rfl)
  · have hspath : G.dst e ∈ p.support := by
      have hmem : G.dst e ∈ p.support.toFinset := hsupport ▸ ht
      simpa using hmem
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hspath
    have hlen : Ccorr.vertices.length - 2 = p.support.length := by
      rw [hverts]
      simp
    let i : Fin (Ccorr.vertices.length - 2) := ⟨j.val, by
      rw [hlen]
      exact j.isLt⟩
    have hvertexElem : Ccorr.vertices[j.val + 1] = G.dst e := by
      simpa [hverts, List.get_eq_getElem, List.getElem_append_left j.isLt] using hj
    have hvertex : Ccorr.vertices.get ⟨i.val + 1, by
        have hvl := Ccorr.vertices_length
        omega⟩ = G.dst e := by
      simpa [i, List.get_eq_getElem] using hvertexElem
    have hdstP : G.dst e ∉ P := by
      obtain ⟨z, _, hz⟩ := Finset.mem_map.mp ht
      exact hz ▸ z.2
    exact incident_edge_at_internal_vertex_mem_support G Ccorr i e
      (by rw [hvertex]; exact hdegree (G.dst e) hdstP)
      (by rw [hvertex]; exact Or.inr rfl)
end Erdos1016.Proof.ComponentIncidenceSaturation
end
end
set_option maxHeartbeats 600000 in
section
noncomputable section
namespace Erdos1016.Proof.PhysicalDegreeTwoCoreBoundaryAccounting
open Erdos1016
open SimpleGraph
open Erdos1016.Proof.PhysicalDegreeTwoCoreComponents
local instance {V : Type*} (H : SimpleGraph V) : DecidableRel H.Adj := Classical.decRel _
local instance instFintypeSupp {V : Type*} [Fintype V] (H : SimpleGraph V)
    (c : H.ConnectedComponent) : Fintype c.supp := Fintype.ofFinite _
theorem degree_eq_two_outside_protectedOrBranch
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3)
    {v : G.Vertex} (hv : v ∉ protectedOrBranch G P) :
    G.degree v = 2 := by
  have hvP : v ∉ P := by
    intro h
    exact hv (Finset.mem_union.mpr (Or.inl h))
  rcases hdegree v hvP with htwo | hthree
  · exact htwo
  · have hvb : v ∈ Finset.univ.filter (fun w : G.Vertex => G.degree w = 3) := by
      simp [hthree]
    exact (hv (Finset.mem_union.mpr (Or.inr hvb))).elim
open scoped Classical in
noncomputable def componentVertices (G : PhysicalGraph) (P : Finset G.Vertex)
    (c : (G.toSimpleGraph.induce
      {v | v ∉ protectedOrBranch G P}).ConnectedComponent) : Finset G.Vertex :=
  Finset.univ.filter fun v => ∃ hv : v ∉ protectedOrBranch G P,
    (⟨v, hv⟩ : {w | w ∉ protectedOrBranch G P}) ∈ c.supp
private lemma mem_componentVertices_iff (G : PhysicalGraph) (P : Finset G.Vertex)
    (c : (G.toSimpleGraph.induce
      {v | v ∉ protectedOrBranch G P}).ConnectedComponent) (v : G.Vertex) :
    v ∈ componentVertices G P c ↔ ∃ hv : v ∉ protectedOrBranch G P,
      (⟨v, hv⟩ : {w | w ∉ protectedOrBranch G P}) ∈ c.supp := by
  simp [componentVertices]
theorem core_component_unique_for_vertex
    (G : PhysicalGraph) (P : Finset G.Vertex) {v : G.Vertex}
    (hv : v ∉ protectedOrBranch G P)
    (c d : (G.toSimpleGraph.induce
      {w | w ∉ protectedOrBranch G P}).ConnectedComponent)
    (hc : v ∈ componentVertices G P c)
    (hd : v ∈ componentVertices G P d) : c = d := by
  obtain ⟨_, hzC⟩ := (mem_componentVertices_iff G P c v).mp hc
  obtain ⟨_, hzD⟩ := (mem_componentVertices_iff G P d v).mp hd
  have hC := (c.mem_supp_iff ⟨v, hv⟩).mp hzC
  have hD := (d.mem_supp_iff ⟨v, hv⟩).mp hzD
  exact hC.symm.trans hD
theorem core_internal_edge_has_unique_component
    (G : PhysicalGraph) (P : Finset G.Vertex) (e : G.Edge)
    (hs : G.src e ∉ protectedOrBranch G P)
    (ht : G.dst e ∉ protectedOrBranch G P) :
    ∃! c : (G.toSimpleGraph.induce
        {v | v ∉ protectedOrBranch G P}).ConnectedComponent,
      G.src e ∈ componentVertices G P c ∧ G.dst e ∈ componentVertices G P c := by
  let U : Set G.Vertex := {v | v ∉ protectedOrBranch G P}
  let H : SimpleGraph U := G.toSimpleGraph.induce U
  let u : U := ⟨G.src e, hs⟩
  let v : U := ⟨G.dst e, ht⟩
  have hAdj : G.toSimpleGraph.Adj (G.src e) (G.dst e) := by
    exact ⟨e, by simp [PhysicalGraph.selectedGraph],
      Or.inl ⟨rfl, rfl⟩⟩
  have huv : H.Adj u v := hAdj
  let c := H.connectedComponentMk u
  have hu : u ∈ c.supp := (c.mem_supp_iff u).mpr rfl
  have hv : v ∈ c.supp := (c.mem_supp_congr_adj huv).mp hu
  have hsrc : G.src e ∈ componentVertices G P c :=
    (mem_componentVertices_iff G P c (G.src e)).mpr ⟨hs, hu⟩
  have hdst : G.dst e ∈ componentVertices G P c :=
    (mem_componentVertices_iff G P c (G.dst e)).mpr ⟨ht, hv⟩
  refine ⟨c, ⟨hsrc, hdst⟩, ?_⟩
  intro d hd
  exact (core_component_unique_for_vertex G P hs c d hsrc hd.1).symm
theorem componentVertices_mem_not_protected
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (c : (G.toSimpleGraph.induce
      {v | v ∉ protectedOrBranch G P}).ConnectedComponent)
    {v : G.Vertex} (hv : v ∈ componentVertices G P c) :
    v ∉ protectedOrBranch G P :=
  ((mem_componentVertices_iff G P c v).mp hv).1
theorem componentVertices_adj_closed
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (c : (G.toSimpleGraph.induce
      {v | v ∉ protectedOrBranch G P}).ConnectedComponent)
    {u v : G.Vertex} (hu : u ∈ componentVertices G P c)
    (hv : v ∉ protectedOrBranch G P)
    (hadj : G.toSimpleGraph.Adj u v) :
    v ∈ componentVertices G P c := by
  let U : Set G.Vertex := {x | x ∉ protectedOrBranch G P}
  obtain ⟨huP, huComp⟩ := (mem_componentVertices_iff G P c u).mp hu
  have hUadj : (G.toSimpleGraph.induce U).Adj ⟨u, huP⟩ ⟨v, hv⟩ := hadj
  have hvComp : (⟨v, hv⟩ : U) ∈ c.supp :=
    (c.mem_supp_congr_adj hUadj).mp huComp
  exact (mem_componentVertices_iff G P c v).mpr ⟨hv, hvComp⟩
theorem crossing_edge_has_core_component
    (G : PhysicalGraph) (P : Finset G.Vertex) (e : G.Edge)
    (hcross : (G.src e ∈ protectedOrBranch G P ∧ G.dst e ∉ protectedOrBranch G P) ∨
      (G.src e ∉ protectedOrBranch G P ∧ G.dst e ∈ protectedOrBranch G P)) :
    ∃ c : (G.toSimpleGraph.induce
        {v | v ∉ protectedOrBranch G P}).ConnectedComponent,
      (if G.src e ∈ protectedOrBranch G P then G.dst e else G.src e) ∈
        componentVertices G P c := by
  let x := if G.src e ∈ protectedOrBranch G P then G.dst e else G.src e
  have hx : x ∉ protectedOrBranch G P := by
    dsimp [x]
    by_cases hs : G.src e ∈ protectedOrBranch G P
    · simp only [hs, ↓reduceIte]
      rcases hcross with h | h
      · exact h.2
      · exact (h.1 hs).elim
    · simp only [hs, ↓reduceIte]
      exact not_false
  let z : {v : G.Vertex // v ∉ protectedOrBranch G P} := ⟨x, hx⟩
  let c := (G.toSimpleGraph.induce
    {v | v ∉ protectedOrBranch G P}).connectedComponentMk z
  exact ⟨c, (mem_componentVertices_iff G P c x).mpr ⟨hx, (c.mem_supp_iff z).mpr rfl⟩⟩
theorem crossing_edge_has_unique_core_component
    (G : PhysicalGraph) (P : Finset G.Vertex) (e : G.Edge)
    (hcross : (G.src e ∈ protectedOrBranch G P ∧ G.dst e ∉ protectedOrBranch G P) ∨
      (G.src e ∉ protectedOrBranch G P ∧ G.dst e ∈ protectedOrBranch G P)) :
    ∃! c : (G.toSimpleGraph.induce
        {v | v ∉ protectedOrBranch G P}).ConnectedComponent,
      (if G.src e ∈ protectedOrBranch G P then G.dst e else G.src e) ∈
        componentVertices G P c := by
  obtain ⟨c, hc⟩ := crossing_edge_has_core_component G P e hcross
  refine ⟨c, hc, ?_⟩
  intro d hd
  have hx : (if G.src e ∈ protectedOrBranch G P then G.dst e else G.src e) ∉
      protectedOrBranch G P := by
    rcases hcross with h | h
    · by_cases hs : G.src e ∈ protectedOrBranch G P
      · simp [hs, h.2]
      · exact (hs h.1).elim
    · by_cases hs : G.src e ∈ protectedOrBranch G P
      · exact (h.1 hs).elim
      · simp [hs, h.1]
  exact (core_component_unique_for_vertex G P hx c d hc hd).symm
theorem core_edge_has_unique_component
    (G : PhysicalGraph) (P : Finset G.Vertex) (e : G.Edge)
    (hcore : G.src e ∉ protectedOrBranch G P ∨
      G.dst e ∉ protectedOrBranch G P) :
    ∃! c : (G.toSimpleGraph.induce
        {v | v ∉ protectedOrBranch G P}).ConnectedComponent,
      G.src e ∈ componentVertices G P c ∨
        G.dst e ∈ componentVertices G P c := by
  classical
  by_cases hs : G.src e ∉ protectedOrBranch G P
  · by_cases ht : G.dst e ∉ protectedOrBranch G P
    · obtain ⟨c, hc, _⟩ := core_internal_edge_has_unique_component G P e hs ht
      refine ⟨c, Or.inl hc.1, ?_⟩
      intro d hd
      rcases hd with hsrc | hdst
      · exact (core_component_unique_for_vertex G P hs c d hc.1 hsrc).symm
      · exact (core_component_unique_for_vertex G P ht c d hc.2 hdst).symm
    · have hdstQ : G.dst e ∈ protectedOrBranch G P := by
        exact not_not.mp ht
      have hcross : (G.src e ∈ protectedOrBranch G P ∧
          G.dst e ∉ protectedOrBranch G P) ∨
          (G.src e ∉ protectedOrBranch G P ∧
            G.dst e ∈ protectedOrBranch G P) := Or.inr ⟨hs, hdstQ⟩
      obtain ⟨c, hc, _⟩ := crossing_edge_has_unique_core_component G P e hcross
      have hcsrc : G.src e ∈ componentVertices G P c := by
        simpa [hs] using hc
      refine ⟨c, Or.inl hcsrc, ?_⟩
      intro d hd
      rcases hd with hsrc | hdst
      · exact (core_component_unique_for_vertex G P hs c d hcsrc hsrc).symm
      · exact False.elim ((componentVertices_mem_not_protected G P d hdst) hdstQ)
  · have hsrcQ : G.src e ∈ protectedOrBranch G P := by
      exact not_not.mp hs
    have ht : G.dst e ∉ protectedOrBranch G P := by
      rcases hcore with h | h
      · exact (hs h).elim
      · exact h
    have hcross : (G.src e ∈ protectedOrBranch G P ∧
        G.dst e ∉ protectedOrBranch G P) ∨
        (G.src e ∉ protectedOrBranch G P ∧
          G.dst e ∈ protectedOrBranch G P) := Or.inl ⟨hsrcQ, ht⟩
    obtain ⟨c, hc, _⟩ := crossing_edge_has_unique_core_component G P e hcross
    have hcdst : G.dst e ∈ componentVertices G P c := by
      simpa [hsrcQ] using hc
    refine ⟨c, Or.inr hcdst, ?_⟩
    intro d hd
    rcases hd with hsrc | hdst
    · exact False.elim ((componentVertices_mem_not_protected G P d hsrc) hsrcQ)
    · exact (core_component_unique_for_vertex G P ht c d hcdst hdst).symm
end Erdos1016.Proof.PhysicalDegreeTwoCoreBoundaryAccounting
end
end
section
noncomputable section
local instance coreIncidenceCoverageAdjDecidable {V : Type*} (H : SimpleGraph V) : DecidableRel H.Adj :=
  Classical.decRel _
namespace Erdos1016.Proof.CoreIncidenceCoverage
open Erdos1016
open Erdos1016.Proof.PhysicalPartition
open Erdos1016.Proof.PhysicalDegreeTwoCoreComponents
open Erdos1016.Proof.PhysicalDegreeTwoCoreBoundaryAccounting
open Erdos1016.Proof.ComponentIncidenceSaturation
open scoped Classical in
theorem attached_core_corridor_incident_edge_mem_support
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3)
    (c : (G.toSimpleGraph.induce
      {v | v ∉ protectedOrBranch G P}).ConnectedComponent)
    (a b u w : G.Vertex) (p : G.toSimpleGraph.Walk a b)
    (Ccorr : PhysicalCorridor G)
    (hsupport : p.support.toFinset = componentVertices G P c)
    (hverts : Ccorr.vertices = u :: p.support ++ [w])
    (e : G.Edge)
    (he : G.src e ∈ componentVertices G P c ∨
      G.dst e ∈ componentVertices G P c) :
    e ∈ Ccorr.support := by
  have hdegreeQ : ∀ v, v ∉ protectedOrBranch G P → G.degree v = 2 := by
    intro v hv
    exact degree_eq_two_outside_protectedOrBranch G P hdegree hv
  have hmem_iff : ∀ v : G.Vertex,
      v ∈ Finset.map (Function.Embedding.subtype fun x => x ∉ protectedOrBranch G P)
        (c.supp.toFinset) ↔ v ∈ componentVertices G P c := by
    intro v
    simp only [componentVertices, Finset.mem_map, Set.mem_toFinset,
      Function.Embedding.coe_subtype, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, hx⟩, hxc, rfl⟩; exact ⟨hx, hxc⟩
    · rintro ⟨hv, hvc⟩; exact ⟨⟨v, hv⟩, hvc, rfl⟩
  have hsupport' : p.support.toFinset =
      Finset.map (Function.Embedding.subtype fun v => v ∉ protectedOrBranch G P)
        (c.supp.toFinset) := by
    ext v
    rw [hmem_iff, hsupport]
  have he' : G.src e ∈
        Finset.map (Function.Embedding.subtype fun v => v ∉ protectedOrBranch G P)
          (c.supp.toFinset) ∨
      G.dst e ∈
        Finset.map (Function.Embedding.subtype fun v => v ∉ protectedOrBranch G P)
          (c.supp.toFinset) := by
    simpa only [hmem_iff] using he
  convert component_incident_edge_mem_support G (protectedOrBranch G P)
    hdegreeQ c a b u w p Ccorr
    (by convert hsupport') hverts e (by convert he')
end Erdos1016.Proof.CoreIncidenceCoverage
end
end
section
namespace Erdos1016.Proof.DegreeTwoComponentCut
open Erdos1016
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
private theorem walk_has_boundary_adjacency
    (H : SimpleGraph V) (C : Finset V) {u v : V}
    (p : H.Walk u v) (hu : u ∈ C) (hv : v ∉ C) :
    ∃ a b, a ∈ C ∧ b ∉ C ∧ H.Adj a b := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab q ih =>
      by_cases hb : b ∈ C
      · exact ih hb hv
      · exact ⟨a, b, hu, hb, hab⟩
theorem exists_boundary_adjacency_of_connected
    (H : SimpleGraph V) (hconn : H.Connected)
    (C P : Finset V) (hC : C.Nonempty) (hP : P.Nonempty)
    (hdisjoint : Disjoint C P) :
    ∃ a b, a ∈ C ∧ b ∉ C ∧ H.Adj a b := by
  classical
  obtain ⟨a, ha⟩ := hC
  obtain ⟨b, hb⟩ := hP
  have hbC : b ∉ C := by
    intro hbc
    exact (Finset.disjoint_left.mp hdisjoint) hbc hb
  rcases hconn a b with ⟨p⟩
  exact walk_has_boundary_adjacency H C p ha hbC
noncomputable def boundaryCount (H : SimpleGraph V) [DecidableRel H.Adj]
    (C : Finset V) : ℕ :=
  ∑ v ∈ C, (H.neighborFinset v \ C).card
theorem degree_sum_eq_internal_plus_boundary
    (H : SimpleGraph V) [DecidableRel H.Adj] (C : Finset V) :
    (∑ v ∈ C, (H.neighborFinset v).card) =
      (∑ v ∈ C, (H.neighborFinset v ∩ C).card) + boundaryCount H C := by
  classical
  simp only [boundaryCount]
  calc
    _ = ∑ v ∈ C,
        ((H.neighborFinset v ∩ C).card + (H.neighborFinset v \ C).card) := by
          apply Finset.sum_congr rfl
          intro v hv
          exact (Finset.card_inter_add_card_sdiff (H.neighborFinset v) C).symm
    _ = _ := by rw [Finset.sum_add_distrib]
end Erdos1016.Proof.DegreeTwoComponentCut
end
section
namespace Erdos1016.Proof.UnprotectedDegreeTwoAcyclicity
open Erdos1016
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
private theorem cycles_neighborFinset_card_two (K : SimpleGraph V)
    [DecidableRel K.Adj] (hK : K.IsCycles) (v : V)
    (hne : (K.neighborSet v).Nonempty) : (K.neighborFinset v).card = 2 := by
  have hc := hK hne
  rw [Set.ncard_eq_toFinset_card] at hc
  simpa [SimpleGraph.neighborFinset] using hc
theorem induced_unprotected_isAcyclic
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdeg : ∀ v, v ∉ P → G.degree v = 2) :
    (G.toSimpleGraph.induce {v | v ∉ P}).IsAcyclic := by
  classical
  let U : Set G.Vertex := {v | v ∉ P}
  let D : SimpleGraph U := G.toSimpleGraph.induce U
  change D.IsAcyclic
  intro u p hp
  let f : D ↪g G.toSimpleGraph := @SimpleGraph.Embedding.induce G.Vertex G.toSimpleGraph U
  let c := p.map f.toHom
  have hc : c.IsCycle :=
    (SimpleGraph.Walk.map_isCycle_iff_of_injective f.injective).2 hp
  let C : Finset G.Vertex := c.support.toFinset
  have hC : C.Nonempty := ⟨f.toHom u, by
    exact List.mem_toFinset.mpr c.start_mem_support⟩
  have hCsub : ∀ v ∈ C, v ∉ P := by
    intro v hv
    have hv' : v ∈ c.support := List.mem_toFinset.mp hv
    rw [SimpleGraph.Walk.support_map] at hv'
    rcases List.mem_map.mp hv' with ⟨x, hx, rfl⟩
    exact x.2
  have hdisj : Disjoint C P := by
    apply Finset.disjoint_left.mpr
    intro v hvC hvP
    exact hCsub v hvC hvP
  let K : SimpleGraph G.Vertex := c.toSubgraph.spanningCoe
  have hKcycles : K.IsCycles := SimpleGraph.Walk.IsCycle.isCycles_spanningCoe_toSubgraph hc
  have hverts (v : G.Vertex) (hv : v ∈ C) : v ∈ c.toSubgraph.verts := by
    apply (SimpleGraph.Walk.mem_verts_toSubgraph c).2
    exact List.mem_toFinset.mp hv
  have hcycleCard (v : G.Vertex) (hv : v ∈ C) :
      (K.neighborFinset v).card = 2 := by
    apply cycles_neighborFinset_card_two K hKcycles v
    have hnc := hc.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hv)
    by_contra hn
    have he : c.toSubgraph.neighborSet v = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [he, Set.ncard_empty] at hnc
    omega
  have hAmbientCard (v : G.Vertex) (hv : v ∈ C) :
      (G.toSimpleGraph.neighborFinset v).card = 2 := by
    calc
      _ = G.degree v := (Erdos1016.Proof.PhysicalSimpleGraphDegreeBridge.degree_eq_neighborFinset_card G v).symm
      _ = 2 := hdeg v (hCsub v hv)
  have hneigh_subset (v : G.Vertex) (hv : v ∈ C) :
      K.neighborFinset v ⊆ G.toSimpleGraph.neighborFinset v := by
    intro w hw
    apply (SimpleGraph.mem_neighborFinset G.toSimpleGraph v _).mpr
    have hadjK : K.Adj v w := (SimpleGraph.mem_neighborFinset K v _).mp hw
    exact c.toSubgraph.adj_sub (by simpa [K, SimpleGraph.Subgraph.spanningCoe_adj] using hadjK)
  have hneigh_eq (v : G.Vertex) (hv : v ∈ C) :
      K.neighborFinset v = G.toSimpleGraph.neighborFinset v := by
    apply Finset.eq_of_subset_of_card_le (hneigh_subset v hv)
    rw [hcycleCard v hv, hAmbientCard v hv]
  obtain ⟨a, b, ha, hb, hab⟩ :=
    Erdos1016.Proof.DegreeTwoComponentCut.exists_boundary_adjacency_of_connected
      G.toSimpleGraph hconn C P hC hP hdisj
  have hba : b ∈ G.toSimpleGraph.neighborFinset a :=
    (SimpleGraph.mem_neighborFinset G.toSimpleGraph a b).mpr hab
  rw [← hneigh_eq a ha] at hba
  have hadjK : K.Adj a b := (SimpleGraph.mem_neighborFinset K a b).mp hba
  have hbC : b ∈ C := by
    have hraw : c.toSubgraph.Adj a b := by
      simpa [K, SimpleGraph.Subgraph.spanningCoe_adj] using hadjK
    have hvert := c.toSubgraph.edge_vert (v := b) (w := a) (c.toSubgraph.adj_symm hraw)
    exact List.mem_toFinset.mpr ((SimpleGraph.Walk.mem_verts_toSubgraph c).1 hvert)
  exact hb hbC
end Erdos1016.Proof.UnprotectedDegreeTwoAcyclicity
end
section
namespace Erdos1016.Proof.TreeIncidenceCount
open Erdos1016
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem internal_incidence_sum_eq_tree_value
    (H : SimpleGraph V) [DecidableRel H.Adj] (C : Finset V)
    (hconn : (H.induce (↑C : Set V)).Connected)
    (hacyc : (H.induce (↑C : Set V)).IsAcyclic) :
    (∑ v ∈ C, (H.neighborFinset v ∩ C).card) = 2 * (C.card - 1) := by
  classical
  letI : Fintype {v : V // v ∈ (↑C : Set V)} := FinsetCoe.fintype C
  let K := H.induce (↑C : Set V)
  have htree : K.IsTree := ⟨hconn, hacyc⟩
  have hcard := htree.card_edgeFinset
  have hsum := K.sum_degrees_eq_twice_card_edges
  have hdeg (v : ↑(↑C : Set V)) :
      K.degree v = (H.neighborFinset v.1 ∩ C).card := by
    calc
      K.degree v = (K.neighborFinset v).card :=
        (K.card_neighborFinset_eq_degree v).symm
      _ = ((K.neighborFinset v).map
          (Function.Embedding.subtype (↑C : Set V))).card := by
        rw [Finset.card_map]
      _ = (H.neighborFinset v.1 ∩ C).card := by
        have hm' : Finset.map (Function.Embedding.subtype (↑C : Set V))
            (K.neighborFinset v) = H.neighborFinset v.1 ∩ C := by
          ext w
          simp only [Finset.mem_map, Finset.mem_inter,
            SimpleGraph.mem_neighborFinset, K]
          constructor
          · rintro ⟨⟨x, hx⟩, hAdj, rfl⟩
            exact ⟨hAdj, hx⟩
          · rintro ⟨hAdj, hx⟩
            exact ⟨⟨w, hx⟩, hAdj, rfl⟩
        rw [hm']
  have hsum' :
      (∑ v ∈ C, (H.neighborFinset v ∩ C).card) =
        ∑ v : ↑(↑C : Set V), K.degree v := by
    rw [Finset.sum_subtype C (by intro v; rfl)]
    apply Finset.sum_congr rfl
    intro v hv
    exact (hdeg ⟨v, by simp [K]⟩).symm
  have hvertices : Fintype.card ↑(↑C : Set V) = C.card := by
    simp [Fintype.card_coe]
  calc
    _ = ∑ v : ↑(↑C : Set V), K.degree v := hsum'
    _ = 2 * K.edgeFinset.card := hsum
    _ = 2 * (C.card - 1) := by rw [hvertices] at hcard; omega
end Erdos1016.Proof.TreeIncidenceCount
end
section
private lemma connected_induce_supp_m189 {V : Type*} {G : SimpleGraph V}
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
local instance {V : Type*} (H : SimpleGraph V) : DecidableRel H.Adj := Classical.decRel _
local instance {V : Type*} [Finite V] (H : SimpleGraph V)
    (c : H.ConnectedComponent) : Fintype c.supp := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : DecidablePred (fun v : V => v ∈ c.supp) := fun v =>
    Classical.propDecidable _
  exact Subtype.fintype _
namespace Erdos1016.Proof.ComponentBoundaryCount
open Erdos1016
open SimpleGraph
theorem component_boundaryCount_eq_two
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdeg : ∀ v, v ∉ P → G.degree v = 2)
    (c : (G.toSimpleGraph.induce {v | v ∉ P}).ConnectedComponent) :
    DegreeTwoComponentCut.boundaryCount G.toSimpleGraph
      ((c.supp.toFinset).map (Function.Embedding.subtype {v | v ∉ P})) = 2 := by
  classical
  let U : Set G.Vertex := {v | v ∉ P}
  let H := G.toSimpleGraph
  let D : SimpleGraph U := H.induce U
  let S : Finset U := c.supp.toFinset
  have hSset : (↑S : Set U) = c.supp := by
    ext x
    simp [S]
  let emb : U ↪ G.Vertex := Function.Embedding.subtype U
  let C : Finset G.Vertex := S.map emb
  have hacycU : D.IsAcyclic := by
    exact Erdos1016.Proof.UnprotectedDegreeTwoAcyclicity.induced_unprotected_isAcyclic
      G P hconn hP hdeg
  have hacycC : (D.induce c.supp).IsAcyclic := by
    intro x p hp
    let f : D.induce c.supp ↪g D := @SimpleGraph.Embedding.induce U D c.supp
    have hc : (p.map f.toHom).IsCycle :=
      (SimpleGraph.Walk.map_isCycle_iff_of_injective f.injective).2 hp
    exact hacycU (p.map f.toHom) hc
  have hconnC : (D.induce (↑S : Set U)).Connected := by
    rw [hSset]
    exact connected_induce_supp_m189 c
  have hacycTree : (D.induce (↑S : Set U)).IsAcyclic := by
    rw [hSset]
    exact hacycC
  have htreeInternal :=
    Erdos1016.Proof.TreeIncidenceCount.internal_incidence_sum_eq_tree_value
      D S hconnC hacycTree
  have hSpos : 0 < S.card := by
    obtain ⟨x, hx⟩ := c.nonempty_supp
    exact Finset.card_pos.mpr ⟨x, Set.mem_toFinset.mpr hx⟩
  have hCcard : C.card = S.card := by simp [C]
  have hCdeg (v : G.Vertex) (hv : v ∈ C) : G.degree v = 2 := by
    obtain ⟨x, hx, heq⟩ := Finset.mem_map.mp hv
    subst v
    have : x.1 ∉ P := x.2
    exact hdeg x.1 this
  have hCinternal_sum :
      (∑ v ∈ C, (H.neighborFinset v ∩ C).card) = 2 * (C.card - 1) := by
    have hsumDegree :
        (∑ v ∈ C, (H.neighborFinset v ∩ C).card) =
          ∑ x ∈ S, D.degree x := by
      symm
      refine Finset.sum_bij'
        (i := fun x _ => emb x)
        (j := fun v hv => Classical.choose (Finset.mem_map.mp hv))
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
      · intro v hv
        exact (Classical.choose_spec (Finset.mem_map.mp hv)).1
      · intro x hx
        have hm := Classical.choose_spec
          (Finset.mem_map.mp (show emb x ∈ C from Finset.mem_map.mpr ⟨x, hx, rfl⟩))
        apply emb.injective
        exact hm.2
      · intro v hv
        exact (Classical.choose_spec (Finset.mem_map.mp hv)).2
      · intro x hx
        have hdegMap : D.degree x = (H.neighborFinset x.1 ∩ C).card := by
          have hmap := SimpleGraph.map_neighborFinset_induce (G := H) x
          have hset : H.neighborFinset x.1 ∩ U.toFinset =
              H.neighborFinset x.1 ∩ C := by
            ext w
            simp only [Finset.mem_inter]
            constructor
            · rintro ⟨hw, hwu⟩
              refine ⟨hw, ?_⟩
              let y : U := ⟨w, Set.mem_toFinset.mp hwu⟩
              have hadj : D.Adj x y := by
                change H.Adj x.1 w
                exact (SimpleGraph.mem_neighborFinset H x.1 w).1 hw
              have hcomp := (c.mem_supp_congr_adj hadj).mp
                (Set.mem_toFinset.mp hx)
              exact Finset.mem_map.mpr ⟨y, Set.mem_toFinset.mpr hcomp, rfl⟩
            · rintro ⟨hw, hwC⟩
              obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hwC
              exact ⟨hw, Set.mem_toFinset.mpr y.2⟩
          calc
            D.degree x = (D.neighborFinset x).card := D.card_neighborFinset_eq_degree x
            _ = (Finset.map emb (D.neighborFinset x)).card :=
              (Finset.card_map (f := emb) (s := D.neighborFinset x)).symm
            _ = (H.neighborFinset x.1 ∩ U.toFinset).card := congrArg Finset.card hmap
            _ = (H.neighborFinset x.1 ∩ C).card := by
              rw [hset]
        exact hdegMap
    calc
      _ = ∑ x ∈ S, D.degree x := hsumDegree
      _ = ∑ x ∈ S, (D.neighborFinset x ∩ S).card := by
        apply Finset.sum_congr rfl
        intro x hx
        have hneigh : D.neighborFinset x ⊆ S := by
          intro y hy
          have hadj : D.Adj x y := (SimpleGraph.mem_neighborFinset D x y).mp hy
          have hmem := (c.mem_supp_congr_adj hadj).mp (Set.mem_toFinset.mp hx)
          exact Set.mem_toFinset.mpr hmem
        have hinter : D.neighborFinset x ∩ S = D.neighborFinset x :=
          Finset.inter_eq_left.mpr hneigh
        rw [hinter]
        symm
        exact D.card_neighborFinset_eq_degree x
      _ = 2 * (S.card - 1) := htreeInternal
      _ = 2 * (C.card - 1) := by rw [hCcard]
  have hDegreeSum : (∑ v ∈ C, (H.neighborFinset v).card) = 2 * C.card := by
    calc
      _ = ∑ v ∈ C, G.degree v := by
        apply Finset.sum_congr rfl
        intro v hv
        exact (Erdos1016.Proof.PhysicalSimpleGraphDegreeBridge.degree_eq_neighborFinset_card G v).symm
      _ = ∑ v ∈ C, 2 := by
        apply Finset.sum_congr rfl
        intro v hv
        exact hCdeg v hv
      _ = _ := by simp [Nat.mul_comm]
  have hboundary :=
    DegreeTwoComponentCut.degree_sum_eq_internal_plus_boundary H C
  have hpos : 0 < C.card := by rw [hCcard]; exact hSpos
  have hEq : 2 * C.card = 2 * (C.card - 1) +
      DegreeTwoComponentCut.boundaryCount H C := by
    rw [← hDegreeSum, ← hCinternal_sum]
    exact hboundary
  unfold DegreeTwoComponentCut.boundaryCount at hEq
  change DegreeTwoComponentCut.boundaryCount H C = 2
  omega
end Erdos1016.Proof.ComponentBoundaryCount
end
end
section
namespace Erdos1016.Proof.ConnectedRegionBoundary
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {S : Set V}
theorem Walk.exists_adj_boundary
    {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ G.Adj a b := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab tail ih =>
      by_cases hb : b ∈ S
      · exact ih hb hv
      · exact ⟨a, b, hu, hb, hab⟩
theorem Connected.exists_adj_boundary
    (hconn : G.Connected) (hS : S.Nonempty) (hproper : S ≠ Set.univ) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ G.Adj a b := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by
    by_contra h
    push_neg at h
    apply hproper
    ext x
    simp only [Set.mem_univ, iff_true]
    exact h x
  obtain ⟨p, _hp⟩ := hconn.exists_isPath a b
  exact Erdos1016.Proof.ConnectedRegionBoundary.Walk.exists_adj_boundary
    p ha hb
end Erdos1016.Proof.ConnectedRegionBoundary
end
section
namespace Erdos1016.Proof.FiniteAcyclicPathExtraction
open SimpleGraph
variable {V : Type*}
theorem existsUnique_path_of_connected_acyclic
    (H : SimpleGraph V) (hconn : H.Connected) (hacyc : H.IsAcyclic)
    (a b : V) : ∃! p : H.Walk a b, p.IsPath := by
  have htree : H.IsTree := ⟨hconn, hacyc⟩
  exact htree.existsUnique_path a b
theorem exists_path_of_connected_acyclic
    (H : SimpleGraph V) (hconn : H.Connected) (hacyc : H.IsAcyclic)
    (a b : V) : ∃ p : H.Walk a b, p.IsPath := by
  obtain ⟨p, hp, _⟩ := existsUnique_path_of_connected_acyclic H hconn hacyc a b
  exact ⟨p, hp⟩
end Erdos1016.Proof.FiniteAcyclicPathExtraction
end
section
namespace Erdos1016.Proof.FiniteTreeDegreeTwoPath
open SimpleGraph
variable {V : Type*}
theorem exists_two_path_neighbors_of_mem_support_of_ne_endpoints
    {H : SimpleGraph V} {a b : V} {p : H.Walk a b}
    (hp : p.IsPath) :
    ∀ ⦃v⦄, v ∈ p.support → v ≠ a → v ≠ b →
      ∃ x y, x ≠ y ∧ H.Adj v x ∧ H.Adj v y ∧
        x ∈ p.support ∧ y ∈ p.support := by
  induction p with
  | nil =>
      intro v hv hva hvb
      exact (hva (by simpa using hv)).elim
  | @cons a c b hac q ih =>
      intro v hv hva hvb
      simp only [Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact (hva rfl).elim
      · by_cases hvc : v = c
        · subst v
          have hqpath : q.IsPath := Walk.IsPath.of_cons hp
          cases q with
          | nil => exact (hvb rfl).elim
          | @cons c d b hcd r =>
              have hac_not_d : a ≠ d := by
                intro had
                subst d
                have ha_mem : a ∈ (Walk.cons hcd r).support := by
                  exact List.mem_cons_of_mem _ (Walk.start_mem_support r)
                have hnot := (Walk.cons_isPath_iff hac (Walk.cons hcd r)).mp hp |>.2
                exact hnot ha_mem
              refine ⟨a, d, hac_not_d, hac.symm, hcd, ?_, ?_⟩
              · simp
              · simp [Walk.support_cons]
        · obtain ⟨x, y, hxy, hvx, hvy, hxq, hyq⟩ :=
            ih (Walk.IsPath.of_cons hp) hv hvc hvb
          exact ⟨x, y, hxy, hvx, hvy,
            List.mem_cons_of_mem _ hxq, List.mem_cons_of_mem _ hyq⟩
theorem exists_spanning_path
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    (hconn : H.Connected) (hacyc : H.IsAcyclic)
    (hdegree : ∀ v, (H.neighborFinset v).card ≤ 2) :
    ∃ a b, ∃ p : H.Walk a b, p.IsPath ∧ ∀ v, v ∈ p.support := by
  classical
  let path : ∀ a b : V, H.Walk a b := fun a b =>
    Classical.choose (FiniteAcyclicPathExtraction.exists_path_of_connected_acyclic
      H hconn hacyc a b)
  have hpath : ∀ a b, (path a b).IsPath := by
    intro a b
    exact Classical.choose_spec
      (FiniteAcyclicPathExtraction.exists_path_of_connected_acyclic
        H hconn hacyc a b)
  let base : V := Classical.choice hconn.nonempty
  obtain ⟨ab, hab, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (V × V)) (fun ab => (path ab.1 ab.2).length)
    ⟨(base, base), by simp⟩
  let a := ab.1
  let b := ab.2
  let p := path a b
  have hp : p.IsPath := hpath a b
  refine ⟨a, b, p, hp, ?_⟩
  intro v
  by_contra hvnot
  let S : Set V := {x | x ∉ p.support}
  have hS : S.Nonempty := ⟨v, hvnot⟩
  have hSproper : S ≠ Set.univ := by
    intro heq
    have : a ∈ S := by rw [heq]; simp
    exact this (Walk.start_mem_support p)
  obtain ⟨x, y, hx, hy, hxy⟩ :=
    Erdos1016.Proof.ConnectedRegionBoundary.Connected.exists_adj_boundary
      hconn hS hSproper
  have hxout : x ∉ p.support := by simpa [S] using hx
  have hyin : y ∈ p.support := by simpa [S] using hy
  by_cases hya : y = a
  · subst y
    have hq : (Walk.cons hxy p).IsPath :=
      (Walk.cons_isPath_iff hxy p).2 ⟨hp, hxout⟩
    have huniq := FiniteAcyclicPathExtraction.existsUnique_path_of_connected_acyclic
      H hconn hacyc x b
    have heq : path x b = Walk.cons hxy p := huniq.unique (hpath x b) hq
    have hle := hmax (x, b) (by simp)
    rw [heq] at hle
    have hlen : p.length + 1 ≤ p.length := by
      simpa [Walk.length_cons, p, a, b] using hle
    omega
  · by_cases hyb : y = b
    · subst y
      have hq : (Walk.cons hxy p.reverse).IsPath :=
        (Walk.cons_isPath_iff hxy p.reverse).2
          ⟨hp.reverse, by simpa using hxout⟩
      have huniq := FiniteAcyclicPathExtraction.existsUnique_path_of_connected_acyclic
        H hconn hacyc x a
      have heq : path x a = Walk.cons hxy p.reverse :=
        huniq.unique (hpath x a) hq
      have hle := hmax (x, a) (by simp)
      rw [heq] at hle
      have hlen : p.length + 1 ≤ p.length := by
        simpa [Walk.length_cons, Walk.length_reverse, p, a, b] using hle
      omega
    · obtain ⟨u, w, huw, hyu, hyw, huin, hwin⟩ :=
        exists_two_path_neighbors_of_mem_support_of_ne_endpoints hp hyin hya hyb
      have hxmem : x ∈ H.neighborFinset y := by
        simpa [SimpleGraph.mem_neighborFinset] using hxy.symm
      have humem : u ∈ H.neighborFinset y := by
        simpa [SimpleGraph.mem_neighborFinset] using hyu
      have hwmem : w ∈ H.neighborFinset y := by
        simpa [SimpleGraph.mem_neighborFinset] using hyw
      have hxu : x ≠ u := by
        intro h
        subst u
        exact hxout huin
      have hxw : x ≠ w := by
        intro h
        subst w
        exact hxout hwin
      have htriple : ({x, u, w} : Finset V).card = 3 := by
        simp [huw, hxu, hxw]
      have hsub : ({x, u, w} : Finset V) ⊆ H.neighborFinset y := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hxmem
        · exact humem
        · exact hwmem
      have hthree : 3 ≤ (H.neighborFinset y).card := by
        rw [← htriple]
        exact Finset.card_le_card hsub
      have hdeg := hdegree y
      omega
end Erdos1016.Proof.FiniteTreeDegreeTwoPath
end
section
private lemma connected_induce_supp_m193 {V : Type*} {G : SimpleGraph V}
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
namespace Erdos1016.Proof.DegreeTwoSpanningPath
open Erdos1016
open SimpleGraph
theorem exists_component_spanning_path
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2)
    (c : (G.toSimpleGraph.induce {v | v ∉ P}).ConnectedComponent) :
    ∃ a b, ∃ p :
        ((G.toSimpleGraph.induce {v | v ∉ P}).induce c.supp).Walk a b,
      p.IsPath ∧ ∀ v, v ∈ p.support := by
  classical
  let U : Set G.Vertex := {v | v ∉ P}
  let H : SimpleGraph U := G.toSimpleGraph.induce U
  let K : SimpleGraph c.supp := H.induce c.supp
  have hHacyc : H.IsAcyclic := by
    simpa [H, U] using
      UnprotectedDegreeTwoAcyclicity.induced_unprotected_isAcyclic
        G P hconn hP hdegree
  have htree : K.IsTree := by
    refine ⟨connected_induce_supp_m193 c, ?_⟩
    intro a p hp
    let emb : K ↪g H := @SimpleGraph.Embedding.induce U H c.supp
    exact hHacyc (p.map emb.toHom) (hp.map emb.injective)
  have hdegreeK : ∀ v : c.supp, (K.neighborFinset v).card ≤ 2 := by
    intro v
    have hKcard : (K.neighborFinset v).card =
        (H.neighborFinset v.1 ∩ c.supp.toFinset).card := by
      rw [← Finset.card_map (Function.Embedding.subtype fun x => x ∈ c.supp)]
      exact congrArg Finset.card (SimpleGraph.map_neighborFinset_induce ..)
    have hHcard : (H.neighborFinset v.1).card =
        (G.toSimpleGraph.neighborFinset v.1.1 ∩ U.toFinset).card := by
      rw [← Finset.card_map (Function.Embedding.subtype fun x => x ∈ U)]
      exact congrArg Finset.card (SimpleGraph.map_neighborFinset_induce ..)
    calc
      (K.neighborFinset v).card =
          (H.neighborFinset v.1 ∩ c.supp.toFinset).card := hKcard
      _ ≤ (H.neighborFinset v.1).card :=
          Finset.card_le_card Finset.inter_subset_left
      _ = (G.toSimpleGraph.neighborFinset v.1.1 ∩ U.toFinset).card := hHcard
      _ ≤ (G.toSimpleGraph.neighborFinset v.1.1).card :=
          Finset.card_le_card Finset.inter_subset_left
      _ = G.degree v.1.1 :=
          (PhysicalSimpleGraphDegreeBridge.degree_eq_neighborFinset_card G v.1.1).symm
      _ = 2 := hdegree v.1.1 v.1.2
  exact FiniteTreeDegreeTwoPath.exists_spanning_path K htree.isConnected
    htree.IsAcyclic hdegreeK
end Erdos1016.Proof.DegreeTwoSpanningPath
end
set_option maxHeartbeats 400000 in
section
noncomputable section
local instance {V : Type*} (H : SimpleGraph V) : DecidableRel H.Adj := Classical.decRel _
namespace Erdos1016.Proof.ComponentBoundaryEndpoints
open Erdos1016
open SimpleGraph
theorem boundary_vertex_is_endpoint
    (G : PhysicalGraph) (C : Finset G.Vertex) {a b : G.Vertex}
    (p : G.toSimpleGraph.Walk a b) (hp : p.IsPath)
    (hcover : ∀ v, v ∈ C → v ∈ p.support)
    (hsubset : ∀ v, v ∈ p.support → v ∈ C)
    (hdegree : ∀ v ∈ C, (G.toSimpleGraph.neighborFinset v).card = 2)
    {x u : G.Vertex} (hx : x ∈ C) (hxu : G.toSimpleGraph.Adj x u)
    (hu : u ∉ C) : x = a ∨ x = b := by
  classical
  by_contra hend
  have hxa : x ≠ a := by
    intro h
    exact hend (Or.inl h)
  have hxb : x ≠ b := by
    intro h
    exact hend (Or.inr h)
  obtain ⟨v, w, hvw, hxv, hxw, hvpath, hwpath⟩ :=
    Erdos1016.Proof.FiniteTreeDegreeTwoPath.exists_two_path_neighbors_of_mem_support_of_ne_endpoints
      hp (hcover x hx) hxa hxb
  have huv : u ∈ G.toSimpleGraph.neighborFinset x :=
    (SimpleGraph.mem_neighborFinset _ _ _).2 hxu
  have hxv' : v ∈ G.toSimpleGraph.neighborFinset x :=
    (SimpleGraph.mem_neighborFinset _ _ _).2 hxv
  have hxw' : w ∈ G.toSimpleGraph.neighborFinset x :=
    (SimpleGraph.mem_neighborFinset _ _ _).2 hxw
  have hvC : v ∈ C := hsubset v hvpath
  have hwC : w ∈ C := hsubset w hwpath
  have hvu : v ≠ u := by
    intro h
    subst u
    exact hu hvC
  have hwu : w ≠ u := by
    intro h
    subst u
    exact hu hwC
  have hvw' : v ≠ w := hvw
  have hthree : ({v, w, u} : Finset G.Vertex).card = 3 := by
    simp [hvw', hvu, hwu]
  have hsub' : ({v, w, u} : Finset G.Vertex) ⊆
      G.toSimpleGraph.neighborFinset x := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hxv'
    · exact hxw'
    · exact huv
  have hle := Finset.card_le_card hsub'
  rw [hdegree x hx] at hle
  omega
theorem exists_spanning_path_with_boundary_at_endpoints
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2)
    (c : (G.toSimpleGraph.induce {v | v ∉ P}).ConnectedComponent) :
    ∃ a b, ∃ p : ((G.toSimpleGraph.induce {v | v ∉ P}).induce c.supp).Walk a b,
      p.IsPath ∧ (∀ v, v ∈ p.support) ∧
      (∀ x y, x ∈ ((c.supp.toFinset).map
          (Function.Embedding.subtype {v | v ∉ P})) →
        y ∉ ((c.supp.toFinset).map
          (Function.Embedding.subtype {v | v ∉ P})) →
        G.toSimpleGraph.Adj x y → x = a.1.1 ∨ x = b.1.1) ∧
      DegreeTwoComponentCut.boundaryCount G.toSimpleGraph
        ((c.supp.toFinset).map
          (Function.Embedding.subtype {v | v ∉ P})) = 2 := by
  classical
  let U : Set G.Vertex := {v | v ∉ P}
  let H : SimpleGraph U := G.toSimpleGraph.induce U
  let K : SimpleGraph c.supp := H.induce c.supp
  obtain ⟨a, b, p, hp, hspan⟩ :=
    Erdos1016.Proof.DegreeTwoSpanningPath.exists_component_spanning_path
      G P hconn hP hdegree c
  refine ⟨a, b, p, hp, hspan, ?_, ?_⟩
  · intro x y hxC hyout hxy
    by_contra hend
    have hxa : x ≠ a.1.1 := by
      intro h
      exact hend (Or.inl h)
    have hxb : x ≠ b.1.1 := by
      intro h
      exact hend (Or.inr h)
    have hxU : x ∈ U := by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hxC
      exact z.2
    let vx : c.supp := ⟨⟨x, hxU⟩, by
        rcases Finset.mem_map.mp hxC with ⟨z, hz, heq⟩
        have hzx : z.1 = x := congrArg (fun w : G.Vertex => w) heq
        subst x
        exact Set.mem_toFinset.mp hz⟩
    have hxSupp : vx ∈ p.support := hspan vx
    have hxa' : vx ≠ a := by
      intro h
      apply hxa
      exact congrArg (fun z : c.supp => z.1.1) h
    have hxb' : vx ≠ b := by
      intro h
      apply hxb
      exact congrArg (fun z : c.supp => z.1.1) h
    obtain ⟨u, w, huw, hvu, hvw, huPath, hwPath⟩ :=
      Erdos1016.Proof.FiniteTreeDegreeTwoPath.exists_two_path_neighbors_of_mem_support_of_ne_endpoints
        hp hxSupp hxa' hxb'
    have hux : K.Adj vx u := hvu
    have hwx : K.Adj vx w := hvw
    have huxH : H.Adj vx.1 u.1 := hux
    have hwxH : H.Adj vx.1 w.1 := hwx
    have huxG : G.toSimpleGraph.Adj x u.1.1 := huxH
    have hwxG : G.toSimpleGraph.Adj x w.1.1 := hwxH
    have huNeY : u.1.1 ≠ y := by
      intro h
      apply hyout
      have huC : u.1.1 ∈ ((c.supp.toFinset).map
          (Function.Embedding.subtype {v | v ∉ P})) := by
        exact Finset.mem_map.mpr ⟨u.1, by simp [u.2], rfl⟩
      simpa [h] using huC
    have hwNeY : w.1.1 ≠ y := by
      intro h
      apply hyout
      have hwC : w.1.1 ∈ ((c.supp.toFinset).map
          (Function.Embedding.subtype {v | v ∉ P})) := by
        exact Finset.mem_map.mpr ⟨w.1, by simp [w.2], rfl⟩
      simpa [h] using hwC
    have huxNeW : u.1.1 ≠ w.1.1 := by
      intro h
      apply huw
      exact Subtype.ext (Subtype.ext h)
    have hxyFin : y ∈ G.toSimpleGraph.neighborFinset x :=
      (SimpleGraph.mem_neighborFinset _ _ _).2 hxy
    have huxFin : u.1.1 ∈ G.toSimpleGraph.neighborFinset x :=
      (SimpleGraph.mem_neighborFinset _ _ _).2 huxG
    have hwxFin : w.1.1 ∈ G.toSimpleGraph.neighborFinset x :=
      (SimpleGraph.mem_neighborFinset _ _ _).2 hwxG
    have hthree : ({u.1.1, w.1.1, y} : Finset G.Vertex).card = 3 := by
      simp [huxNeW, huNeY, hwNeY]
    have hsub : ({u.1.1, w.1.1, y} : Finset G.Vertex) ⊆
        G.toSimpleGraph.neighborFinset x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact huxFin
      · exact hwxFin
      · exact hxyFin
    have hdeg := hdegree x (by
      intro hxP
      have hxCinU : x ∈ ((c.supp.toFinset).map
          (Function.Embedding.subtype {v | v ∉ P})) := hxC
      obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp hxCinU
      have hzx : z.1 = x := congrArg (fun w : G.Vertex => w) heq
      subst x
      exact z.2 hxP)
    have hcard := PhysicalSimpleGraphDegreeBridge.degree_eq_neighborFinset_card G x
    rw [hdeg] at hcard
    have hle := Finset.card_le_card hsub
    have hthree_le : 3 ≤ (G.toSimpleGraph.neighborFinset x).card := by
      rw [← hthree]
      exact hle
    omega
  · convert ComponentBoundaryCount.component_boundaryCount_eq_two
      G P hconn hP hdegree c
theorem component_ambient_spanning_path
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2)
    (c : (G.toSimpleGraph.induce {v | v ∉ P}).ConnectedComponent) :
    ∃ a b : G.Vertex, ∃ p : G.toSimpleGraph.Walk a b, p.IsPath ∧
      (∀ v, v ∈ p.support → v ∈
        ((c.supp.toFinset).map
          (Function.Embedding.subtype {v | v ∉ P}))) ∧
      (∀ v, v ∈ ((c.supp.toFinset).map
          (Function.Embedding.subtype {v | v ∉ P})) → v ∈ p.support) := by
  classical
  let U : Set G.Vertex := {v | v ∉ P}
  let H : SimpleGraph U := G.toSimpleGraph.induce U
  let K : SimpleGraph c.supp := H.induce c.supp
  obtain ⟨a, b, p, hp, hspan, hboundary, hcount⟩ :=
    exists_spanning_path_with_boundary_at_endpoints G P hconn hP hdegree c
  let eU : H ↪g G.toSimpleGraph := @SimpleGraph.Embedding.induce G.Vertex G.toSimpleGraph U
  let eC : K ↪g H := @SimpleGraph.Embedding.induce U H c.supp
  let f : K ↪g G.toSimpleGraph := eC.trans eU
  let q : G.toSimpleGraph.Walk a.1.1 b.1.1 := p.map f.toHom
  have hq : q.IsPath := Walk.map_isPath_of_injective f.injective hp
  have hqSupport : q.support = List.map (fun z : c.supp => z.1.1) p.support := by
    change (p.map f.toHom).support = _
    rw [Walk.support_map]
    congr 1
  refine ⟨a.1.1, b.1.1, q, hq, ?_, ?_⟩
  · intro v hv
    rw [hqSupport] at hv
    have hv' : v ∈ List.map (fun z : c.supp => z.1.1) p.support := by
      exact hv
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv'
    have hzC : z.1.1 ∈ ((c.supp.toFinset).map
        (Function.Embedding.subtype U)) :=
      Finset.mem_map.mpr ⟨z.1, by simp [z.2], rfl⟩
    exact hzC
  · intro v hv
    obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp hv
    let z' : c.supp := ⟨z, Set.mem_toFinset.mp hz⟩
    have hz' : z' ∈ p.support := hspan z'
    have hmap : z'.1.1 ∈ List.map (fun w : c.supp => w.1.1) p.support :=
      List.mem_map.mpr ⟨z', hz', rfl⟩
    have hzv : z.1 = v := by
      change z.1 = v at heq
      exact heq
    have hv' : v ∈ List.map (fun w : c.supp => w.1.1) p.support := by
      rw [← hzv]
      simpa [z'] using hmap
    rw [hqSupport]
    exact hv'
end Erdos1016.Proof.ComponentBoundaryEndpoints
end
end
section
namespace Erdos1016.Proof.TreeBoundaryAttachments
open Erdos1016
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem exists_distinct_boundary_vertices_of_two_incidences
    (H : SimpleGraph V) [DecidableRel H.Adj] (C : Finset V)
    (hdeg : ∀ v ∈ C, (H.neighborFinset v).card = 2)
    (hinternal : ∀ v ∈ C, 0 < (H.neighborFinset v ∩ C).card)
    (hboundary : Erdos1016.Proof.DegreeTwoComponentCut.boundaryCount H C = 2) :
    ∃ v w, v ∈ C ∧ w ∈ C ∧ v ≠ w ∧
      (H.neighborFinset v \ C).Nonempty ∧ (H.neighborFinset w \ C).Nonempty := by
  classical
  let B : Finset V := C.filter fun v => 0 < (H.neighborFinset v \ C).card
  have hout_le_one (v : V) (hv : v ∈ C) :
      (H.neighborFinset v \ C).card ≤ 1 := by
    have hsum := Finset.card_inter_add_card_sdiff (H.neighborFinset v) C
    rw [hdeg v hv] at hsum
    have hpos := hinternal v hv
    omega
  have hsum_card :
      Erdos1016.Proof.DegreeTwoComponentCut.boundaryCount H C = B.card := by
    rw [Erdos1016.Proof.DegreeTwoComponentCut.boundaryCount]
    calc
      (∑ v ∈ C, (H.neighborFinset v \ C).card) =
          ∑ v ∈ C, if v ∈ B then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro v hv
        by_cases hb : v ∈ B
        · have hp : 0 < (H.neighborFinset v \ C).card := by
            exact (Finset.mem_filter.mp hb).2
          have hle := hout_le_one v hv
          have heq : (H.neighborFinset v \ C).card = 1 := by omega
          simp [hb, heq]
        · have hz : (H.neighborFinset v \ C).card = 0 := by
            by_contra hne
            have hp : 0 < (H.neighborFinset v \ C).card := by omega
            exact hb (Finset.mem_filter.mpr ⟨hv, hp⟩)
          simp [hb, hz]
      _ = B.card := by
        rw [Finset.sum_boole]
        apply congrArg Finset.card
        ext v
        simp [B]
  have hB : B.card = 2 := by
    rw [← hsum_card]
    exact hboundary
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  have hvC : v ∈ C := (Finset.mem_filter.mp hv).1
  have hwC : w ∈ C := (Finset.mem_filter.mp hw).1
  have hvout : (H.neighborFinset v \ C).Nonempty := by
    have hp := (Finset.mem_filter.mp hv).2
    exact Finset.card_pos.mp (by simpa using hp)
  have hwout : (H.neighborFinset w \ C).Nonempty := by
    have hp := (Finset.mem_filter.mp hw).2
    exact Finset.card_pos.mp (by simpa using hp)
  exact ⟨v, w, hvC, hwC, hvw, hvout, hwout⟩
end Erdos1016.Proof.TreeBoundaryAttachments
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.Proof.GraphicalCommonInformation
open Erdos1016
local instance graphPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
abbrev VertexStarEdges (G : PhysicalGraph) (v : G.Vertex) :=
  {e : G.Edge // G.incident e v}
end Erdos1016.Proof.GraphicalCommonInformation
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.Proof.GraphicalLinkMap
open Erdos1016
open Erdos1016.Proof.GraphicalCommonInformation
local instance graphPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
abbrev DeletedVertex (G : PhysicalGraph) (u v : G.Vertex) :=
  {z : G.Vertex // z ≠ u ∧ z ≠ v}
def deletedGraph (G : PhysicalGraph) (u v : G.Vertex) :
    SimpleGraph (DeletedVertex G u v) where
  Adj x y := G.toSimpleGraph.Adj x.1 y.1
  symm := ⟨fun _ _ h => G.toSimpleGraph.symm.symm _ _ h⟩
  loopless := ⟨fun x h => G.toSimpleGraph.loopless.irrefl x.1 h⟩
def DirectLink (G : PhysicalGraph) (u v : G.Vertex) :=
  {e : G.Edge // (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)}
private def attached (G : PhysicalGraph) (u v : G.Vertex)
    (marked : G.Vertex) (c : (deletedGraph G u v).ConnectedComponent) : Prop :=
  ∃ e : G.Edge, ∃ x : DeletedVertex G u v,
    (G.src e = marked ∧ G.dst e = x.1 ∨ G.dst e = marked ∧ G.src e = x.1) ∧
      (deletedGraph G u v).connectedComponentMk x = c
def ComponentLink (G : PhysicalGraph) (u v : G.Vertex) :=
  {c : (deletedGraph G u v).ConnectedComponent //
    attached G u v u c ∧ attached G u v v c}
def LinkIndex (G : PhysicalGraph) (u v : G.Vertex) :=
  Sum (DirectLink G u v) (ComponentLink G u v)
noncomputable instance (G : PhysicalGraph) (u v : G.Vertex) :
    Fintype ((deletedGraph G u v).ConnectedComponent) := by
  classical
  exact Fintype.ofFinite _
noncomputable instance (G : PhysicalGraph) (u v : G.Vertex) :
    Fintype (ComponentLink G u v) := by
  classical
  exact Fintype.subtype
    (Finset.univ.filter fun c => attached G u v u c ∧ attached G u v v c)
    (by intro c; simp)
noncomputable instance (G : PhysicalGraph) (u v : G.Vertex) :
    Fintype (DirectLink G u v) := by
  classical
  exact Fintype.subtype
    (Finset.univ.filter fun e =>
      (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u))
    (by intro e; simp)
noncomputable instance (G : PhysicalGraph) (u v : G.Vertex) :
    Fintype (LinkIndex G u v) := by
  change Fintype (DirectLink G u v ⊕ ComponentLink G u v)
  exact instFintypeSum _ _
def componentVertices (G : PhysicalGraph) (u v : G.Vertex)
    (c : (deletedGraph G u v).ConnectedComponent) : Finset G.Vertex := by
  classical
  exact Finset.univ.filter fun z =>
    ∃ hz : z ≠ u ∧ z ≠ v,
      (deletedGraph G u v).connectedComponentMk ⟨z, hz⟩ = c
private def componentCutAt (G : PhysicalGraph) (u v : G.Vertex)
    (c : (deletedGraph G u v).ConnectedComponent) (a : G.Vertex) (e : G.Edge) : Prop :=
  (G.src e = a ∧ G.dst e ∈ componentVertices G u v c) ∨
  (G.dst e = a ∧ G.src e ∈ componentVertices G u v c)
def componentCutCondition (G : PhysicalGraph) (u v : G.Vertex)
    (c : (deletedGraph G u v).ConnectedComponent) (e : G.Edge) : Prop :=
  componentCutAt G u v c u e
def linkCoordinate (G : PhysicalGraph) (u v : G.Vertex) (x : G.CycleSpace)
    (i : LinkIndex G u v) : F₂ := by
  classical
  cases i with
  | inl e => exact x.1 e.1
  | inr c => exact ∑ e : G.Edge,
      if componentCutCondition G u v c.1 e then x.1 e else 0
def linkMap (G : PhysicalGraph) (u v : G.Vertex) :
    G.CycleSpace →ₗ[F₂] (LinkIndex G u v → F₂) where
  toFun x i := linkCoordinate G u v x i
  map_add' x y := by
    classical
    funext i
    cases i with
    | inl e => rfl
    | inr c =>
        change linkCoordinate G u v (x + y) (Sum.inr c) =
          linkCoordinate G u v x (Sum.inr c) + linkCoordinate G u v y (Sum.inr c)
        simp only [linkCoordinate]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e he
        by_cases h : componentCutCondition G u v c.1 e <;> simp [h]
  map_smul' a x := by
    classical
    funext i
    cases i with
    | inl e => rfl
    | inr c =>
        change (∑ e : G.Edge,
            if componentCutCondition G u v c.1 e then a * x.1 e else 0) =
          a * (∑ e : G.Edge,
            if componentCutCondition G u v c.1 e then x.1 e else 0)
        calc
          (∑ e : G.Edge,
              if componentCutCondition G u v c.1 e then a * x.1 e else 0) =
              ∑ e : G.Edge, a * (if componentCutCondition G u v c.1 e then x.1 e else 0) := by
                apply Finset.sum_congr rfl
                intro e he
                by_cases h : componentCutCondition G u v c.1 e <;> simp [h]
          _ = _ := by rw [Finset.mul_sum]
@[simp] theorem linkMap_apply (G : PhysicalGraph) (u v : G.Vertex)
    (x : G.CycleSpace) (i : LinkIndex G u v) :
    linkMap G u v x i = linkCoordinate G u v x i := rfl
end Erdos1016.Proof.GraphicalLinkMap
end
end
section
namespace Erdos1016.Proof.GraphicalLinkCycleLemmas
open Erdos1016
end Erdos1016.Proof.GraphicalLinkCycleLemmas
end
section
noncomputable section
namespace Erdos1016.Proof.GraphicalLinkPairWitnesses
open Erdos1016
open Erdos1016.Proof.GraphicalLinkMap
open Erdos1016.Proof.GraphicalCommonInformation
local instance graphPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
private def vertexUnit (G : PhysicalGraph) (v : G.Vertex) : G.Demand :=
  fun w => if w = v then 1 else 0
private def edgeUnit (G : PhysicalGraph) (e : G.Edge) : G.Word :=
  fun f => if f = e then 1 else 0
noncomputable def physicalEdgeOfAdj (G : PhysicalGraph) {u v : G.Vertex}
    (h : G.toSimpleGraph.Adj u v) : G.Edge :=
  Classical.choose (by
    simpa [PhysicalGraph.toSimpleGraph, PhysicalGraph.selectedGraph] using h)
theorem physicalEdgeOfAdj_spec (G : PhysicalGraph) {u v : G.Vertex}
    (h : G.toSimpleGraph.Adj u v) :
    (G.src (physicalEdgeOfAdj G h) = u ∧ G.dst (physicalEdgeOfAdj G h) = v) ∨
      (G.src (physicalEdgeOfAdj G h) = v ∧ G.dst (physicalEdgeOfAdj G h) = u) := by
  have hspec := Classical.choose_spec (by
    simpa [PhysicalGraph.toSimpleGraph, PhysicalGraph.selectedGraph] using h)
  simpa [physicalEdgeOfAdj] using hspec
def rawLinkCoordinate (G : PhysicalGraph) (u v : G.Vertex) :
    G.Word →ₗ[F₂] (LinkIndex G u v → F₂) where
  toFun x i := by
    classical
    cases i with
    | inl e => exact x e.1
    | inr c => exact ∑ e : G.Edge,
        if componentCutCondition G u v c.1 e then x e else 0
  map_add' x y := by
    classical
    ext i
    cases i with
    | inl e => rfl
    | inr c =>
        change (∑ e : G.Edge,
            if componentCutCondition G u v c.1 e then (x e + y e) else 0) =
          (∑ e : G.Edge,
            if componentCutCondition G u v c.1 e then x e else 0) +
          (∑ e : G.Edge,
            if componentCutCondition G u v c.1 e then y e else 0)
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e he
        by_cases h : componentCutCondition G u v c.1 e <;> simp [h]
  map_smul' a x := by
    classical
    funext i
    cases i with
    | inl e => rfl
    | inr c =>
        change (∑ e : G.Edge,
            if componentCutCondition G u v c.1 e then a * x e else 0) =
          a * (∑ e : G.Edge,
            if componentCutCondition G u v c.1 e then x e else 0)
        calc
          (∑ e : G.Edge,
              if componentCutCondition G u v c.1 e then a * x e else 0) =
              ∑ e : G.Edge, a * (if componentCutCondition G u v c.1 e then x e else 0) := by
                apply Finset.sum_congr rfl
                intro e he
                by_cases h : componentCutCondition G u v c.1 e <;> simp [h]
          _ = _ := by rw [Finset.mul_sum]
@[simp] theorem rawLinkCoordinate_edgeUnit (G : PhysicalGraph) (u v : G.Vertex)
    (e : G.Edge) (i : LinkIndex G u v) :
    rawLinkCoordinate G u v (edgeUnit G e) i =
      match i with
      | .inl d => if d.1 = e then 1 else 0
      | .inr c => if componentCutCondition G u v c.1 e then 1 else 0 := by
  classical
  cases i with
  | inl d => simp [rawLinkCoordinate, edgeUnit]
  | inr c =>
      change (∑ f : G.Edge,
        if componentCutCondition G u v c.1 f then (if f = e then (1 : F₂) else 0) else 0) =
        if componentCutCondition G u v c.1 e then (1 : F₂) else 0
      calc
        (∑ f : G.Edge,
          if componentCutCondition G u v c.1 f then (if f = e then 1 else 0) else 0) =
            ∑ f : G.Edge, if f = e then
              (if componentCutCondition G u v c.1 f then (1 : F₂) else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro f hf
          by_cases h : f = e <;> simp [h]
        _ = if componentCutCondition G u v c.1 e then 1 else 0 := by simp
@[simp] theorem rawLinkCoordinate_add (G : PhysicalGraph) (u v : G.Vertex)
    (x y : G.Word) :
    rawLinkCoordinate G u v (x + y) =
      rawLinkCoordinate G u v x + rawLinkCoordinate G u v y :=
  map_add (rawLinkCoordinate G u v) x y
end Erdos1016.Proof.GraphicalLinkPairWitnesses
end
end
section
noncomputable section
namespace Erdos1016.Proof.WalkEdgeLift
open Erdos1016
open Erdos1016.Proof.GraphicalLinkPairWitnesses
def liftedEdges (G : PhysicalGraph) {u v : G.Vertex} :
    G.toSimpleGraph.Walk u v → List G.Edge
  | .nil => []
  | .cons h p => physicalEdgeOfAdj G h :: liftedEdges G p
theorem liftedEdges_length (G : PhysicalGraph) {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) : (liftedEdges G p).length = p.length := by
  induction p with
  | nil => rfl
  | @cons a b c h p ih => simp [liftedEdges, ih]
theorem liftedEdges_head_spec (G : PhysicalGraph) {u v w : G.Vertex}
    (h : G.toSimpleGraph.Adj u v) (p : G.toSimpleGraph.Walk v w) :
    (G.src (physicalEdgeOfAdj G h) = u ∧ G.dst (physicalEdgeOfAdj G h) = v) ∨
    (G.dst (physicalEdgeOfAdj G h) = u ∧ G.src (physicalEdgeOfAdj G h) = v) := by
  rcases physicalEdgeOfAdj_spec G h with hspec | hspec
  · exact Or.inl hspec
  · exact Or.inr ⟨hspec.2, hspec.1⟩
theorem map_liftedEdges_eq_walk_edges (G : PhysicalGraph) {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) :
    List.map (fun e : G.Edge => s(G.src e, G.dst e)) (liftedEdges G p) =
      p.edges := by
  induction p with
  | nil => rfl
  | @cons a b c h p ih =>
      simp only [liftedEdges, List.map_cons, SimpleGraph.Walk.edges_cons, ih]
      have hspec := physicalEdgeOfAdj_spec G h
      rcases hspec with hspec | hspec
      · simp [hspec]
      · simp [hspec, Sym2.eq_swap]
theorem liftedEdges_nodup_of_isPath (G : PhysicalGraph) {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) (hp : p.IsPath) :
    (liftedEdges G p).Nodup := by
  classical
  let pair : G.Edge → Sym2 G.Vertex := fun e => s(G.src e, G.dst e)
  have hpair : Function.Injective pair := by
    intro e f hef
    have hends := (Sym2.eq_iff.mp hef)
    apply G.simple e f
    rcases hends with hends | hends
    · exact Or.inl hends
    · exact Or.inr hends
  have hmap : List.map pair (liftedEdges G p) = p.edges := by
    simpa [pair] using map_liftedEdges_eq_walk_edges G p
  rw [← List.nodup_map_iff hpair, hmap]
  exact hp.isTrail.edges_nodup
end Erdos1016.Proof.WalkEdgeLift
end
end
section
noncomputable section
namespace Erdos1016.Proof.AttachedPathConstruction
open Erdos1016
open Erdos1016.Proof.PhysicalPartition
open Erdos1016.Proof.WalkEdgeLift
open SimpleGraph
theorem lifted_walk_step (G : PhysicalGraph) : ∀ {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u v) (i : Fin p.length),
      let e := (liftedEdges G p).get ⟨i.val, by
        rw [liftedEdges_length]
        exact i.isLt⟩
      let a := p.support.get ⟨i.val, by rw [Walk.length_support]; omega⟩
      let b := p.support.get ⟨i.val + 1, by rw [Walk.length_support]; omega⟩
      (G.src e = a ∧ G.dst e = b) ∨ (G.dst e = a ∧ G.src e = b) := by
  intro u v p
  induction p with
  | nil => intro i; exact Fin.elim0 i
  | @cons a b c h p ih =>
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [liftedEdges, Walk.support_cons]
        have hhead : p.support[0]'(by simp) = b := by
          cases p <;> rfl
        simpa [Walk.support_cons, hhead] using liftedEdges_head_spec G h p
      · have hj := ih j
        simpa [liftedEdges, Walk.support_cons, List.getElem_cons_succ] using hj
def corridorOfWalk (G : PhysicalGraph) {u v : G.Vertex}
    (p : G.toSimpleGraph.Walk u v)
    (hnodup : (liftedEdges G p).Nodup) : PhysicalCorridor G := by
  refine ⟨liftedEdges G p, p.support, ?_, hnodup, ?_⟩
  · rw [liftedEdges_length, Walk.length_support]
  · intro i
    have hi : i.val < p.length := by
      simpa only [liftedEdges_length] using i.isLt
    let j : Fin p.length := ⟨i.val, hi⟩
    exact lifted_walk_step G p j
private theorem liftedEdges_append_adj (G : PhysicalGraph) {a b c : G.Vertex}
    (p : G.toSimpleGraph.Walk a b) (h : G.toSimpleGraph.Adj b c) :
    liftedEdges G (p.append (.cons h .nil)) =
      liftedEdges G p ++ [Erdos1016.Proof.GraphicalLinkPairWitnesses.physicalEdgeOfAdj G h] := by
  induction p with
  | nil => rfl
  | @cons a b d hab p ih => simp [liftedEdges, ih]
theorem corridor_from_path_and_two_attachments
    (G : PhysicalGraph) {x a b y : G.Vertex}
    (p : G.toSimpleGraph.Walk a b) (hp : p.IsPath)
    (hleft : G.toSimpleGraph.Adj x a) (hright : G.toSimpleGraph.Adj b y)
    (hleft_not :
      Erdos1016.Proof.GraphicalLinkPairWitnesses.physicalEdgeOfAdj G hleft ∉ liftedEdges G p)
    (hright_not :
      Erdos1016.Proof.GraphicalLinkPairWitnesses.physicalEdgeOfAdj G hright ∉ liftedEdges G p)
    (hattach_ne :
      Erdos1016.Proof.GraphicalLinkPairWitnesses.physicalEdgeOfAdj G hleft ≠
      Erdos1016.Proof.GraphicalLinkPairWitnesses.physicalEdgeOfAdj G hright) :
    ∃ C : PhysicalCorridor G,
      C.edges = Erdos1016.Proof.GraphicalLinkPairWitnesses.physicalEdgeOfAdj G hleft ::
        (liftedEdges G p ++
          [Erdos1016.Proof.GraphicalLinkPairWitnesses.physicalEdgeOfAdj G hright]) ∧
      C.vertices = x :: p.support ++ [y] ∧
      Erdos1016.Proof.GraphicalLinkPairWitnesses.physicalEdgeOfAdj G hleft ∈ C.support ∧
      Erdos1016.Proof.GraphicalLinkPairWitnesses.physicalEdgeOfAdj G hright ∈ C.support ∧
      (∀ e ∈ liftedEdges G p, e ∈ C.support) := by
  classical
  let e₀ := Erdos1016.Proof.GraphicalLinkPairWitnesses.physicalEdgeOfAdj G hleft
  let e₁ := Erdos1016.Proof.GraphicalLinkPairWitnesses.physicalEdgeOfAdj G hright
  let r : G.toSimpleGraph.Walk x y := .cons hleft (p.append (.cons hright .nil))
  have hlift : liftedEdges G r = e₀ :: (liftedEdges G p ++ [e₁]) := by
    change Erdos1016.Proof.GraphicalLinkPairWitnesses.physicalEdgeOfAdj G hleft ::
      liftedEdges G (p.append (.cons hright .nil)) = _
    rw [liftedEdges_append_adj]
  have hbody : (liftedEdges G p ++ [e₁]).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨liftedEdges_nodup_of_isPath G p hp, by simp, ?_⟩
    intro e heP f he1 heq
    simp only [List.mem_singleton] at he1
    subst f
    subst e
    exact hright_not heP
  have hnodup : (liftedEdges G r).Nodup := by
    rw [hlift]
    apply List.nodup_cons.mpr
    refine ⟨?_, hbody⟩
    intro he
    rcases List.mem_append.mp he with hmem | hmem
    · exact hleft_not hmem
    · simp only [List.mem_singleton] at hmem
      exact hattach_ne (by simpa [e₀, e₁] using hmem)
  let C := corridorOfWalk G r hnodup
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · change liftedEdges G r = _
    exact hlift
  · change r.support = x :: p.support ++ [y]
    simp [r, Walk.support_cons, Walk.support_append]
  · change e₀ ∈ (liftedEdges G r).toFinset
    rw [hlift]
    simp
  · change e₁ ∈ (liftedEdges G r).toFinset
    rw [hlift]
    simp
  · intro e he
    change e ∈ (liftedEdges G r).toFinset
    rw [hlift]
    simp [he]
end Erdos1016.Proof.AttachedPathConstruction
end
end
set_option maxHeartbeats 600000 in
section
private lemma connected_induce_supp_m202 {V : Type*} {G : SimpleGraph V}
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
open scoped Classical
noncomputable section
local instance {V : Type*} (H : SimpleGraph V) : DecidableRel H.Adj := Classical.decRel _
local instance {V : Type*} [Finite V] (H : SimpleGraph V)
    (c : H.ConnectedComponent) : Fintype c.supp := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : DecidablePred (fun v : V => v ∈ c.supp) := fun v =>
    Classical.propDecidable _
  exact Subtype.fintype _
namespace Erdos1016.Proof.ComponentCorridorConstruction
open Erdos1016
open SimpleGraph
open Erdos1016.Proof.GraphicalLinkPairWitnesses
open Erdos1016.Proof.WalkEdgeLift
open Erdos1016.Proof.PhysicalPartition
theorem lifted_edge_endpoints_mem_support (G : PhysicalGraph) :
    ∀ {u v : G.Vertex} (p : G.toSimpleGraph.Walk u v) {e : G.Edge},
      e ∈ liftedEdges G p → G.src e ∈ p.support ∧ G.dst e ∈ p.support := by
  intro u v p
  induction p with
  | nil => intro e he; simp [liftedEdges] at he
  | @cons a b c h p ih =>
      intro e he
      simp only [liftedEdges, List.mem_cons] at he
      rcases he with rfl | he
      · rcases physicalEdgeOfAdj_spec G h with hspec | hspec
        · exact ⟨by simp [hspec.1, Walk.support_cons],
            by simp [hspec.2, Walk.support_cons]⟩
        · exact ⟨by simpa [hspec.1, Walk.support_cons] using (Walk.start_mem_support p),
            by simp [hspec.2, Walk.support_cons]⟩
      · obtain ⟨hs, ht⟩ := ih he
        exact ⟨List.mem_cons.mpr (Or.inr hs), List.mem_cons.mpr (Or.inr ht)⟩
theorem exists_physical_corridor_for_nontrivial_component
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2)
    (c : (G.toSimpleGraph.induce {v | v ∉ P}).ConnectedComponent)
    (hcard : 1 < ((c.supp.toFinset).map
      (Function.Embedding.subtype {v | v ∉ P})).card) :
    ∃ (a b u w : G.Vertex) (p : G.toSimpleGraph.Walk a b)
      (hleft : G.toSimpleGraph.Adj u a) (hright : G.toSimpleGraph.Adj b w)
      (Ccorr : PhysicalCorridor G),
      p.IsPath ∧
      p.support.toFinset = (c.supp.toFinset).map
        (Function.Embedding.subtype {v | v ∉ P}) ∧
      u ∉ (c.supp.toFinset).map (Function.Embedding.subtype {v | v ∉ P}) ∧
      u ∈ P ∧
      w ∉ (c.supp.toFinset).map (Function.Embedding.subtype {v | v ∉ P}) ∧
      w ∈ P ∧
      Ccorr.vertices = u :: p.support ++ [w] ∧
      Ccorr.edges = physicalEdgeOfAdj G hleft ::
        (liftedEdges G p ++ [physicalEdgeOfAdj G hright]) := by
  classical
  let U : Set G.Vertex := {v | v ∉ P}
  let C : Finset G.Vertex := c.supp.toFinset.map (Function.Embedding.subtype U)
  have hCcard : 1 < C.card := by simpa [C, U] using hcard
  have hdegreeC : ∀ v ∈ C,
      (G.toSimpleGraph.neighborFinset v).card = 2 := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hv
    change (G.toSimpleGraph.neighborFinset z.1).card = 2
    rw [← PhysicalSimpleGraphDegreeBridge.degree_eq_neighborFinset_card G z.1]
    exact hdegree z.1 z.2
  have hinternal : ∀ v ∈ C,
      0 < (G.toSimpleGraph.neighborFinset v ∩ C).card := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hv
    have hScard : 1 < c.supp.toFinset.card := by simpa [C] using hCcard
    obtain ⟨z₂, hz₂, hne⟩ := Finset.exists_mem_ne hScard z
    let v₁ : c.supp := ⟨z, Set.mem_toFinset.mp hz⟩
    let v₂ : c.supp := ⟨z₂, Set.mem_toFinset.mp hz₂⟩
    have hv₁v₂ : v₁ ≠ v₂ := by
      intro heq
      exact hne (congrArg Subtype.val heq).symm
    let H : SimpleGraph U := G.toSimpleGraph.induce U
    let K : SimpleGraph c.supp := H.induce c.supp
    have hproper : ({v₁} : Set c.supp) ≠ Set.univ := by
      intro heq
      have hv₂ : v₂ ∈ ({v₁} : Set c.supp) := by
        simpa [heq] using (Set.mem_univ v₂)
      have hv₂' : v₂ = v₁ := by simpa using hv₂
      exact hv₁v₂ hv₂'.symm
    obtain ⟨s, t, hs, ht, hadj⟩ :=
      ConnectedRegionBoundary.Connected.exists_adj_boundary
        (connected_induce_supp_m202 c) ⟨v₁, by simp⟩ hproper
    have hs' : s = v₁ := by simpa using hs
    have hAdj : G.toSimpleGraph.Adj v₁.1.1 t.1.1 := by
      change G.toSimpleGraph.Adj s.1.1 t.1.1 at hadj
      simpa [hs'] using hadj
    have htC : t.1.1 ∈ C := by
      exact Finset.mem_map.mpr
        ⟨t.1, by convert Set.mem_toFinset.mpr t.2, rfl⟩
    refine Finset.card_pos.mpr ⟨t.1.1, ?_⟩
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G.toSimpleGraph v₁.1.1 t.1.1).2 hAdj,
        htC⟩
  have hboundary :=
    ComponentBoundaryCount.component_boundaryCount_eq_two
      G P hconn hP hdegree c
  obtain ⟨x, y, hxC, hyC, hxy, hxout, hyout⟩ :=
    TreeBoundaryAttachments.exists_distinct_boundary_vertices_of_two_incidences
      G.toSimpleGraph C hdegreeC hinternal (by simpa [C, U] using hboundary)
  obtain ⟨u, hu⟩ := hxout
  obtain ⟨w, hw⟩ := hyout
  have hu' := Finset.mem_sdiff.mp hu
  have hw' := Finset.mem_sdiff.mp hw
  have hxu : G.toSimpleGraph.Adj x u :=
    (SimpleGraph.mem_neighborFinset G.toSimpleGraph x u).1 hu'.1
  have hyw : G.toSimpleGraph.Adj y w :=
    (SimpleGraph.mem_neighborFinset G.toSimpleGraph y w).1 hw'.1
  have huP : u ∈ P := by
    by_contra hup
    let H : SimpleGraph U := G.toSimpleGraph.induce U
    let uu : U := ⟨u, hup⟩
    obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp hxC
    have hxz : z.1 = x := by exact heq
    let adj : H.Adj z uu := by
      change G.toSimpleGraph.Adj z.1 u
      simpa [hxz] using hxu
    have huComp : uu ∈ c.supp :=
      (c.mem_supp_congr_adj adj).mp (Set.mem_toFinset.mp hz)
    have huC : u ∈ C := by
      exact Finset.mem_map.mpr ⟨uu, by convert Set.mem_toFinset.mpr huComp, rfl⟩
    exact hu'.2 huC
  have hwP : w ∈ P := by
    by_contra hwp
    let H : SimpleGraph U := G.toSimpleGraph.induce U
    let ww : U := ⟨w, hwp⟩
    obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp hyC
    have hyz : z.1 = y := by exact heq
    let adj : H.Adj z ww := by
      change G.toSimpleGraph.Adj z.1 w
      simpa [hyz] using hyw
    have hwComp : ww ∈ c.supp :=
      (c.mem_supp_congr_adj adj).mp (Set.mem_toFinset.mp hz)
    have hwC : w ∈ C := by
      exact Finset.mem_map.mpr ⟨ww, by convert Set.mem_toFinset.mpr hwComp, rfl⟩
    exact hw'.2 hwC
  have hPth := ComponentBoundaryEndpoints.component_ambient_spanning_path
    G P hconn hP hdegree c
  obtain ⟨a₀, b₀, p₀, hp₀, hsubset₀, hcover₀⟩ := hPth
  have hsubset : ∀ v, v ∈ p₀.support → v ∈ C := by
    simpa [C, U] using hsubset₀
  have hcover : ∀ v, v ∈ C → v ∈ p₀.support := by
    simpa [C, U] using hcover₀
  have hxend := ComponentBoundaryEndpoints.boundary_vertex_is_endpoint
    G C p₀ hp₀ hcover hsubset
    hdegreeC hxC hxu (by simpa [C, U] using hu'.2)
  have hyend := ComponentBoundaryEndpoints.boundary_vertex_is_endpoint
    G C p₀ hp₀ hcover hsubset
    hdegreeC hyC hyw (by simpa [C, U] using hw'.2)
  have hOrient : (x = a₀ ∧ y = b₀) ∨ (x = b₀ ∧ y = a₀) := by
    rcases hxend with hxa | hxb
    · rcases hyend with hya | hyb
      · exact (hxy (hxa.trans hya.symm)).elim
      · exact Or.inl ⟨hxa, hyb⟩
    · rcases hyend with hya | hyb
      · exact Or.inr ⟨hxb, hya⟩
      · exact (hxy (hxb.trans hyb.symm)).elim
  have hsupport₀ : p₀.support.toFinset = C := by
    ext v
    simp only [List.mem_toFinset]
    exact ⟨hsubset v, hcover v⟩
  have hPathChoice : ∃ q : G.toSimpleGraph.Walk x y,
      q.IsPath ∧ q.support.toFinset = C := by
    rcases hOrient with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · subst x
      subst y
      exact ⟨p₀, hp₀, hsupport₀⟩
    · subst x
      subst y
      refine ⟨p₀.reverse, hp₀.reverse, ?_⟩
      simpa using hsupport₀
  let p : G.toSimpleGraph.Walk x y := Classical.choose hPathChoice
  have hp : p.IsPath := (Classical.choose_spec hPathChoice).1
  have hpsupport : p.support.toFinset = C :=
    (Classical.choose_spec hPathChoice).2
  let hleft : G.toSimpleGraph.Adj u x := hxu.symm
  let hright : G.toSimpleGraph.Adj y w := hyw
  let eleft := physicalEdgeOfAdj G hleft
  let eright := physicalEdgeOfAdj G hright
  have hleft_not : eleft ∉ liftedEdges G p := by
    intro he
    obtain ⟨hs, ht⟩ := lifted_edge_endpoints_mem_support G p he
    have hsC : G.src eleft ∈ C := by
      exact hpsupport ▸ (List.mem_toFinset.mpr hs)
    have htC : G.dst eleft ∈ C := by
      exact hpsupport ▸ (List.mem_toFinset.mpr ht)
    rcases physicalEdgeOfAdj_spec G hleft with hspec | hspec
    · exact hu'.2 (by simpa [eleft, hspec.1] using hsC)
    · exact hu'.2 (by simpa [eleft, hspec.2] using htC)
  have hright_not : eright ∉ liftedEdges G p := by
    intro he
    obtain ⟨hs, ht⟩ := lifted_edge_endpoints_mem_support G p he
    have hsC : G.src eright ∈ C := by
      exact hpsupport ▸ (List.mem_toFinset.mpr hs)
    have htC : G.dst eright ∈ C := by
      exact hpsupport ▸ (List.mem_toFinset.mpr ht)
    rcases physicalEdgeOfAdj_spec G hright with hspec | hspec
    · exact hw'.2 (by simpa [eright, hspec.2] using htC)
    · exact hw'.2 (by simpa [eright, hspec.1] using hsC)
  have hattach_ne : eleft ≠ eright := by
    intro heq
    have hsrc := congrArg G.src heq
    have hdst := congrArg G.dst heq
    rcases physicalEdgeOfAdj_spec G hleft with hL | hL <;>
      rcases physicalEdgeOfAdj_spec G hright with hR | hR
    · have : u = y := by simpa [eleft, eright, hL.1, hR.1] using hsrc
      exact hu'.2 (by simpa [this] using hyC)
    · have : x = y := by simpa [eleft, eright, hL.2, hR.2] using hdst
      exact hxy this
    · have : x = y := by simpa [eleft, eright, hL.1, hR.1] using hsrc
      exact hxy this
    · have : x = w := by simpa [eleft, eright, hL.1, hR.1] using hsrc
      exact hw'.2 (by simpa [this] using hxC)
  obtain ⟨Ccorr, hedge, hverts, _, _, _⟩ :=
    AttachedPathConstruction.corridor_from_path_and_two_attachments
      G p hp hleft hright hleft_not hright_not hattach_ne
  refine ⟨x, y, u, w, p, hleft, hright, Ccorr, hp,
    ?_, ?_, huP, ?_, hwP, hverts, hedge⟩
  · simpa [hpsupport, C, U]
  · simpa [C, U] using hu'.2
  · simpa [C, U] using hw'.2
theorem exists_physical_corridor_for_singleton_component
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2)
    (c : (G.toSimpleGraph.induce {v | v ∉ P}).ConnectedComponent)
    (hcard : ((c.supp.toFinset).map
      (Function.Embedding.subtype {v | v ∉ P})).card = 1) :
    ∃ (x u w : G.Vertex) (hleft : G.toSimpleGraph.Adj u x)
      (hright : G.toSimpleGraph.Adj x w) (Ccorr : PhysicalCorridor G),
      (c.supp.toFinset).map (Function.Embedding.subtype {v | v ∉ P}) = {x} ∧
      u ∈ P ∧ w ∈ P ∧ u ≠ w ∧
      Ccorr.vertices = [u, x, w] ∧
      Ccorr.edges = [physicalEdgeOfAdj G hleft, physicalEdgeOfAdj G hright] := by
  classical
  let U : Set G.Vertex := {v | v ∉ P}
  let C : Finset G.Vertex := c.supp.toFinset.map (Function.Embedding.subtype U)
  have hCcard : C.card = 1 := by simpa [C, U] using hcard
  obtain ⟨x, hCeq⟩ := Finset.card_eq_one.mp hCcard
  have hxC : x ∈ C := by rw [hCeq]; simp
  have hxP : x ∉ P := by
    obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp hxC
    have hxz : z.1 = x := by exact heq
    rw [← hxz]
    exact z.2
  have hboundary :=
    ComponentBoundaryCount.component_boundaryCount_eq_two
      G P hconn hP hdegree c
  have hboundaryC :
      DegreeTwoComponentCut.boundaryCount G.toSimpleGraph C = 2 := by
    simpa [C, U] using hboundary
  have hboundarySingleton :
      DegreeTwoComponentCut.boundaryCount G.toSimpleGraph {x} = 2 := by
    rw [← hCeq]
    exact hboundaryC
  have houter : (G.toSimpleGraph.neighborFinset x \ {x}).card = 2 := by
    simpa [DegreeTwoComponentCut.boundaryCount] using hboundarySingleton
  obtain ⟨u, w, huw, hEq⟩ := Finset.card_eq_two.mp houter
  have huOut : u ∈ G.toSimpleGraph.neighborFinset x \ {x} := by
    rw [hEq]
    simp [huw]
  have hwOut : w ∈ G.toSimpleGraph.neighborFinset x \ {x} := by
    rw [hEq]
    simp [huw]
  have hux : G.toSimpleGraph.Adj x u :=
    (SimpleGraph.mem_neighborFinset G.toSimpleGraph x u).1 (Finset.mem_sdiff.mp huOut).1
  have hxw : G.toSimpleGraph.Adj x w :=
    (SimpleGraph.mem_neighborFinset G.toSimpleGraph x w).1 (Finset.mem_sdiff.mp hwOut).1
  have hxu : G.toSimpleGraph.Adj u x := hux.symm
  have hu_ne_x : u ≠ x := by
    intro heq
    exact (Finset.mem_sdiff.mp huOut).2 (by simp [heq])
  have hw_ne_x : w ≠ x := by
    intro heq
    exact (Finset.mem_sdiff.mp hwOut).2 (by simp [heq])
  have huP : u ∈ P := by
    by_cases hup : u ∈ P
    · exact hup
    · exfalso
      let z : U := ⟨x, hxP⟩
      let v : U := ⟨u, hup⟩
      have hzC : z ∈ c.supp := by
        obtain ⟨z', hz', heq⟩ := Finset.mem_map.mp hxC
        have hz'eq : z' = z := Subtype.ext heq
        simpa [hz'eq] using ((by convert Set.mem_toFinset.mp hz' : z' ∈ c.supp))
      let H : SimpleGraph U := G.toSimpleGraph.induce U
      have hadj : H.Adj z v := by
        change G.toSimpleGraph.Adj x u
        exact hux
      have hvC : v ∈ c.supp := (c.mem_supp_congr_adj hadj).mp hzC
      have huC : u ∈ C := by
        exact Finset.mem_map.mpr ⟨v, by convert Set.mem_toFinset.mpr hvC, rfl⟩
      have huxeq : u = x := by simpa [hCeq] using huC
      exact hu_ne_x huxeq
  have hwP : w ∈ P := by
    by_cases hwp : w ∈ P
    · exact hwp
    · exfalso
      let z : U := ⟨x, hxP⟩
      let v : U := ⟨w, hwp⟩
      have hzC : z ∈ c.supp := by
        obtain ⟨z', hz', heq⟩ := Finset.mem_map.mp hxC
        have hz'eq : z' = z := Subtype.ext heq
        simpa [hz'eq] using ((by convert Set.mem_toFinset.mp hz' : z' ∈ c.supp))
      let H : SimpleGraph U := G.toSimpleGraph.induce U
      have hadj : H.Adj z v := by
        change G.toSimpleGraph.Adj x w
        exact hxw
      have hvC : v ∈ c.supp := (c.mem_supp_congr_adj hadj).mp hzC
      have hwC : w ∈ C := by
        exact Finset.mem_map.mpr ⟨v, by convert Set.mem_toFinset.mpr hvC, rfl⟩
      have hwxeq : w = x := by simpa [hCeq] using hwC
      exact hw_ne_x hwxeq
  have hleft_ne_right :
      physicalEdgeOfAdj G hxu ≠ physicalEdgeOfAdj G hxw := by
    intro heq
    have hsrc := congrArg G.src heq
    have hdst := congrArg G.dst heq
    rcases physicalEdgeOfAdj_spec G hxu with hL | hL <;>
      rcases physicalEdgeOfAdj_spec G hxw with hR | hR
    · have : u = x := by simpa [hL.1, hR.1] using hsrc
      exact hu_ne_x this
    · have : u = w := by simpa [hL.1, hR.1] using hsrc
      exact huw this
    · have : u = w := by simpa [hL.2, hR.2] using hdst
      exact huw this
    · have : u = x := by simpa [hL.2, hR.2] using hdst
      exact hu_ne_x this
  obtain ⟨Ccorr, hEdges, hVerts, _, _, _⟩ :=
    AttachedPathConstruction.corridor_from_path_and_two_attachments
      G (Walk.nil : G.toSimpleGraph.Walk x x) (by simp) hxu hxw
      (by simp [liftedEdges]) (by simp [liftedEdges]) hleft_ne_right
  refine ⟨x, u, w, hxu, hxw, Ccorr, ?_, huP, hwP, huw, ?_, ?_⟩
  · simpa [C, U] using hCeq
  · simpa using hVerts
  · simpa [liftedEdges] using hEdges
theorem exists_physical_corridor_for_component
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2)
    (c : (G.toSimpleGraph.induce {v | v ∉ P}).ConnectedComponent) :
    ∃ (a b u w : G.Vertex) (p : G.toSimpleGraph.Walk a b)
      (hleft : G.toSimpleGraph.Adj u a) (hright : G.toSimpleGraph.Adj b w)
      (Ccorr : PhysicalCorridor G),
      p.IsPath ∧
      p.support.toFinset = (c.supp.toFinset).map
        (Function.Embedding.subtype {v | v ∉ P}) ∧
      u ∉ (c.supp.toFinset).map (Function.Embedding.subtype {v | v ∉ P}) ∧
      u ∈ P ∧
      w ∉ (c.supp.toFinset).map (Function.Embedding.subtype {v | v ∉ P}) ∧
      w ∈ P ∧
      Ccorr.vertices = u :: p.support ++ [w] ∧
      Ccorr.edges = physicalEdgeOfAdj G hleft ::
        (liftedEdges G p ++ [physicalEdgeOfAdj G hright]) := by
  classical
  let U : Set G.Vertex := {v | v ∉ P}
  let C : Finset G.Vertex := c.supp.toFinset.map
    (Function.Embedding.subtype U)
  have hCne : C.Nonempty := by
    obtain ⟨z, hz⟩ := c.nonempty_supp
    exact ⟨z.1, Finset.mem_map.mpr ⟨z, by convert Set.mem_toFinset.mpr hz, rfl⟩⟩
  have hCsubset : ∀ v ∈ C, v ∉ P := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hv
    exact z.2
  by_cases hsingleton : C.card = 1
  · obtain ⟨x, u, w, hleft, hright, Ccorr, hset, huP, hwP,
      huw, hverts, hedges⟩ :=
        exists_physical_corridor_for_singleton_component
          G P hconn hP hdegree c (by simpa [C, U] using hsingleton)
    let p : G.toSimpleGraph.Walk x x := Walk.nil
    have hp : p.IsPath := by simp [p]
    have hsupport : p.support.toFinset = C := by
      simpa [p, C, U] using hset.symm
    have huC : u ∉ C := fun hu => (hCsubset u hu) huP
    have hwC : w ∉ C := fun hw => (hCsubset w hw) hwP
    refine ⟨x, x, u, w, p, hleft, hright, Ccorr, hp, hsupport,
      huC, huP, hwC, hwP, ?_, ?_⟩
    · simpa [p] using hverts
    · simpa [p, liftedEdges] using hedges
  · have hlarge : 1 < C.card := by
      have : 0 < C.card := Finset.card_pos.mpr hCne
      omega
    obtain ⟨a, b, u, w, p, hleft, hright, Ccorr, hp, hsupport,
      huC, huP, hwC, hwP, hverts, hedges⟩ :=
        exists_physical_corridor_for_nontrivial_component
          G P hconn hP hdegree c (by simpa [C, U] using hlarge)
    exact ⟨a, b, u, w, p, hleft, hright, Ccorr, hp, hsupport,
      huC, huP, hwC, hwP, hverts, hedges⟩
end Erdos1016.Proof.ComponentCorridorConstruction
end
end
section
noncomputable section
local instance {V : Type*} [Finite V] (H : SimpleGraph V)
    (c : H.ConnectedComponent) : Fintype c.supp := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : DecidablePred (fun v : V => v ∈ c.supp) := fun v =>
    Classical.propDecidable _
  exact Subtype.fintype _
namespace Erdos1016.Proof.CoreComponentAssembly
open Erdos1016
open Erdos1016.Proof.PhysicalPartition
open Erdos1016.Proof.EdgeSeedConstruction
open Erdos1016.Proof.PhysicalDegreeTwoCoreComponents
open Erdos1016.Proof.ComponentCorridorConstruction
open Erdos1016.Proof.PhysicalDegreeTwoCoreBoundaryAccounting
open Erdos1016.Proof.GraphicalLinkPairWitnesses
open Erdos1016.Proof.WalkEdgeLift
open Erdos1016.Proof.CoreIncidenceCoverage
open Erdos1016.Proof.SingleCorridorRoute
open Erdos1016.Proof.SingleCorridorRoute
structure CoreCorridorSystem (G : PhysicalGraph) (P₀ : Finset G.Vertex) where
  corridors : List (PhysicalCorridor G)
  core_edge_cover : ∀ e : G.Edge,
    (G.src e ∉ protectedOrBranch G P₀ ∨ G.dst e ∉ protectedOrBranch G P₀) →
      ∃ C ∈ corridors, e ∈ C.support
  edge_disjoint : ∀ C ∈ corridors, ∀ D ∈ corridors,
    C ≠ D → Disjoint C.support D.support
  edges_touch_core : ∀ C ∈ corridors, ∀ e ∈ C.support,
    G.src e ∉ protectedOrBranch G P₀ ∨ G.dst e ∉ protectedOrBranch G P₀
  internal_unprotected_degree_two : ∀ C ∈ corridors,
    ∀ i : Fin (C.vertices.length - 2),
      let v := C.vertices.get ⟨i.val + 1, by
        have h := C.vertices_length
        omega⟩
      v ∉ P₀ ∧ G.degree v = 2
  maximal : ∀ C ∈ corridors,
    ∀ e : G.Edge, e ∉ C.support →
      (∃ v, v ∉ P₀ ∧ G.degree v = 2 ∧
        ((G.src e = v ∧ (∃ f ∈ C.support, G.dst f = v ∨ G.src f = v)) ∨
         (G.dst e = v ∧ (∃ f ∈ C.support, G.dst f = v ∨ G.src f = v)))) →
      False
abbrev CoreComponent (G : PhysicalGraph) (P : Finset G.Vertex) :=
  (G.toSimpleGraph.induce
    {v | v ∉ protectedOrBranch G P}).ConnectedComponent
structure CoreCorridorChoices (G : PhysicalGraph) (P : Finset G.Vertex) where
  corridor : CoreComponent G P → PhysicalCorridor G
  corridor_edges_nonempty : ∀ c, (corridor c).edges ≠ []
  edge_owned : ∀ c e, e ∈ (corridor c).support →
    G.src e ∈ componentVertices G P c ∨ G.dst e ∈ componentVertices G P c
  incident_edge_cover : ∀ c e,
    (G.src e ∈ componentVertices G P c ∨ G.dst e ∈ componentVertices G P c) →
      e ∈ (corridor c).support
  internal_unprotected_degree_two : ∀ c,
    ∀ i : Fin ((corridor c).vertices.length - 2),
      let v := (corridor c).vertices.get ⟨i.val + 1, by
        have h := (corridor c).vertices_length
        omega⟩
      v ∉ P ∧ G.degree v = 2
  endpoints_protected : ∀ c, ∃ u w,
    (corridor c).vertices.head? = some u ∧
    (corridor c).vertices.getLast? = some w ∧
    u ∈ protectedOrBranch G P ∧ w ∈ protectedOrBranch G P
  protected_support_endpoints : ∀ c e, e ∈ (corridor c).support →
    (G.src e ∈ protectedOrBranch G P →
      G.src e = corridorStart (corridor c) ∨
        G.src e = corridorFinish (corridor c)) ∧
    (G.dst e ∈ protectedOrBranch G P →
      G.dst e = corridorStart (corridor c) ∨
        G.dst e = corridorFinish (corridor c))
private theorem selectedPhysicalEdge_adjacency (G : PhysicalGraph) (e : G.Edge) :
    G.toSimpleGraph.Adj (G.src e) (G.dst e) := by
  exact ⟨e, by simp [PhysicalGraph.toSimpleGraph, PhysicalGraph.selectedGraph],
    Or.inl ⟨rfl, rfl⟩⟩
private theorem endpoint_in_component_of_owned_edge
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (S : CoreCorridorChoices G P) (c : CoreComponent G P)
    (f : G.Edge) (hf : f ∈ (S.corridor c).support)
    (v : G.Vertex) (hv : v ∉ protectedOrBranch G P)
    (hfv : G.src f = v ∨ G.dst f = v) :
    v ∈ componentVertices G P c := by
  rcases S.edge_owned c f hf with hs | ht
  · rcases hfv with hsrc | hdst
    · simpa [hsrc] using hs
    · exact componentVertices_adj_closed G P c hs hv
        (by
          have hadj := selectedPhysicalEdge_adjacency G f
          simpa [hdst] using hadj)
  · rcases hfv with hsrc | hdst
    · exact componentVertices_adj_closed G P c ht hv
        (by
          have hadj := selectedPhysicalEdge_adjacency G f
          simpa [hsrc] using hadj.symm)
    · simpa [hdst] using ht
noncomputable def CoreCorridorChoices.toSystem
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (S : CoreCorridorChoices G P) : CoreCorridorSystem G P := by
  classical
  let comps : Finset (CoreComponent G P) := Finset.univ
  let cs := comps.toList.map S.corridor
  refine ⟨cs, ?_, ?_, ?_, ?_, ?_⟩
  · intro e hcore
    obtain ⟨c, hcOwner, _⟩ := core_edge_has_unique_component G P e hcore
    refine ⟨S.corridor c, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), rfl⟩
    · exact S.incident_edge_cover c e hcOwner
  · intro C hC D hD hne
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hD
    apply Finset.disjoint_left.mpr
    intro e hec hed
    have hce := S.edge_owned c e hec
    have hde := S.edge_owned d e hed
    have hcore : G.src e ∉ protectedOrBranch G P ∨
        G.dst e ∉ protectedOrBranch G P := by
      rcases hce with h | h
      · exact Or.inl (componentVertices_mem_not_protected G P c h)
      · exact Or.inr (componentVertices_mem_not_protected G P c h)
    obtain ⟨owner, _, huniq⟩ := core_edge_has_unique_component G P e hcore
    have hco : c = owner := huniq c hce
    have hdo : d = owner := huniq d hde
    have hcd : c = d := hco.trans hdo.symm
    subst d
    exact hne (congrArg S.corridor hco)
  · intro C hC e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
    rcases S.edge_owned c e he with hsrc | hdst
    · exact Or.inl (componentVertices_mem_not_protected G P c hsrc)
    · exact Or.inr (componentVertices_mem_not_protected G P c hdst)
  · intro C hC i
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
    exact S.internal_unprotected_degree_two c i
  · intro C hC e heC hattach
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
    rcases hattach with ⟨v, hvP, hvdeg, hinc⟩
    have hvQ : v ∉ protectedOrBranch G P := by
      intro hv
      rcases Finset.mem_union.mp hv with hv₀ | hv₃
      · exact hvP hv₀
      · have hdegree3 := Finset.mem_filter.mp hv₃ |>.2
        omega
    rcases hinc with hsrc | hdst
    · rcases hsrc with ⟨hsrcv, f, hf, hfv⟩
      have hfv' : G.src f = v ∨ G.dst f = v := by
        rcases hfv with hdstv | hsrcv'
        · exact Or.inr hdstv
        · exact Or.inl hsrcv'
      have hvComp := endpoint_in_component_of_owned_edge G P S c f hf v hvQ hfv'
      exact heC (S.incident_edge_cover c e (Or.inl (hsrcv ▸ hvComp)))
    · rcases hdst with ⟨hdstv, f, hf, hfv⟩
      have hfv' : G.src f = v ∨ G.dst f = v := by
        rcases hfv with hdstv' | hsrcv'
        · exact Or.inr hdstv'
        · exact Or.inl hsrcv'
      have hvComp := endpoint_in_component_of_owned_edge G P S c f hf v hvQ hfv'
      exact heC (S.incident_edge_cover c e (Or.inr (hdstv ▸ hvComp)))
theorem exists_core_component_attached_corridor
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3)
    (c : (G.toSimpleGraph.induce
      {v | v ∉ protectedOrBranch G P}).ConnectedComponent) :
    ∃ (a b u w : G.Vertex) (p : G.toSimpleGraph.Walk a b)
      (hleft : G.toSimpleGraph.Adj u a) (hright : G.toSimpleGraph.Adj b w)
      (Ccorr : PhysicalCorridor G),
      p.IsPath ∧
      p.support.toFinset = componentVertices G P c ∧
      u ∉ componentVertices G P c ∧ u ∈ protectedOrBranch G P ∧
      w ∉ componentVertices G P c ∧ w ∈ protectedOrBranch G P ∧
      Ccorr.vertices = u :: p.support ++ [w] ∧
      Ccorr.edges = physicalEdgeOfAdj G hleft ::
        (liftedEdges G p ++ [physicalEdgeOfAdj G hright]) ∧
      ∀ v, v ∈ p.support →
        v ∉ protectedOrBranch G P ∧ G.degree v = 2 := by
  classical
  let Q := protectedOrBranch G P
  have hQ : Q.Nonempty := protectedOrBranch_nonempty G P hP
  have hdegreeQ : ∀ v, v ∉ Q → G.degree v = 2 := by
    intro v hv
    have hvP : v ∉ P := by
      intro h
      exact hv (Finset.mem_union.mpr (Or.inl h))
    rcases hdegree v hvP with htwo | hthree
    · exact htwo
    · have hvbranch : v ∈ Finset.univ.filter (fun x => G.degree x = 3) := by
        simp [hthree]
      exact (hv (Finset.mem_union.mpr (Or.inr hvbranch))).elim
  obtain ⟨a, b, u, w, p, hleft, hright, Ccorr, hp, hps,
      huC, huQ, hwC, hwQ, hverts, hedges⟩ :=
    exists_physical_corridor_for_component G Q hconn hQ hdegreeQ c
  have hdegpath : ∀ v, v ∈ p.support → v ∉ Q ∧ G.degree v = 2 := by
    intro v hv
    have hvFin : v ∈ p.support.toFinset := List.mem_toFinset.mpr hv
    rw [hps] at hvFin
    obtain ⟨z, hz, hvz⟩ := Finset.mem_map.mp hvFin
    have hvz' : z.1 = v := hvz
    subst v
    exact ⟨z.2, hdegreeQ z.1 z.2⟩
  have hps' : p.support.toFinset = componentVertices G P c := by
    rw [hps]
    ext v
    simp only [componentVertices, Q, Finset.mem_map, Set.mem_toFinset,
      Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.ConnectedComponent.mem_supp_iff,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.2, ha⟩
    · rintro ⟨hv, ha⟩
      exact ⟨⟨v, hv⟩, ha, rfl⟩
  have huC' : u ∉ componentVertices G P c := by
    rw [← hps', hps]
    exact huC
  have hwC' : w ∉ componentVertices G P c := by
    rw [← hps', hps]
    exact hwC
  exact ⟨a, b, u, w, p, hleft, hright, Ccorr, hp, hps',
    huC', huQ, hwC', hwQ, hverts, hedges, hdegpath⟩
theorem exists_core_component_corridor_facts
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3)
    (c : CoreComponent G P) :
    ∃ C : PhysicalCorridor G,
      (∀ e ∈ C.support,
        G.src e ∈ componentVertices G P c ∨ G.dst e ∈ componentVertices G P c) ∧
      (∀ e, (G.src e ∈ componentVertices G P c ∨
        G.dst e ∈ componentVertices G P c) → e ∈ C.support) ∧
      (∀ i : Fin (C.vertices.length - 2),
        let v := C.vertices.get ⟨i.val + 1, by
          have h := C.vertices_length
          omega⟩
        v ∉ P ∧ G.degree v = 2) ∧ C.edges ≠ [] ∧
      (∃ u w, C.vertices.head? = some u ∧ C.vertices.getLast? = some w ∧
        u ∈ protectedOrBranch G P ∧ w ∈ protectedOrBranch G P) ∧
      (∀ e, e ∈ C.support →
        (G.src e ∈ protectedOrBranch G P →
          G.src e = corridorStart C ∨ G.src e = corridorFinish C) ∧
        (G.dst e ∈ protectedOrBranch G P →
          G.dst e = corridorStart C ∨ G.dst e = corridorFinish C)) := by
  classical
  obtain ⟨a, b, u, w, p, hleft, hright, C, hp, hps,
      huC, huQ, hwC, hwQ, hverts, hedges, hdegreePath⟩ :=
    exists_core_component_attached_corridor G P hconn hP hdegree c
  have hpathComp : ∀ v, v ∈ p.support → v ∈ componentVertices G P c := by
    intro v hv
    have hv' : v ∈ p.support.toFinset := List.mem_toFinset.mpr hv
    rw [hps] at hv'
    exact hv'
  have hstart : a ∈ componentVertices G P c :=
    hpathComp a p.start_mem_support
  have hend : b ∈ componentVertices G P c :=
    hpathComp b p.end_mem_support
  have howned : ∀ e, e ∈ C.support →
      G.src e ∈ componentVertices G P c ∨ G.dst e ∈ componentVertices G P c := by
    intro e he
    have helist : e ∈ C.edges := List.mem_toFinset.mp he
    rw [hedges] at helist
    simp only [List.mem_cons] at helist
    rcases helist with heleft | hetail
    · subst e
      rcases physicalEdgeOfAdj_spec G hleft with hs | hs
      · right
        rw [hs.2]
        exact hstart
      · left
        rw [hs.1]
        exact hstart
    · rcases List.mem_append.mp hetail with hepath | heright
      · obtain ⟨hs, ht⟩ := lifted_edge_endpoints_mem_support G p hepath
        exact Or.inl (hpathComp _ hs)
      · simp only [List.mem_singleton] at heright
        subst e
        rcases physicalEdgeOfAdj_spec G hright with hs | hs
        · left
          rw [hs.1]
          exact hend
        · right
          rw [hs.2]
          exact hend
  have hcover : ∀ e, (G.src e ∈ componentVertices G P c ∨
      G.dst e ∈ componentVertices G P c) → e ∈ C.support := by
    intro e he
    exact attached_core_corridor_incident_edge_mem_support G P hdegree c
      a b u w p C hps hverts e he
  have hinternal : ∀ i : Fin (C.vertices.length - 2),
      let v := C.vertices.get ⟨i.val + 1, by
        have h := C.vertices_length
        omega⟩
      v ∉ P ∧ G.degree v = 2 := by
    intro i
    dsimp
    have hlen : C.vertices.length - 2 = p.support.length := by
      rw [hverts]
      simp
    have hi : i.val < p.support.length := by
      rw [← hlen]
      exact i.isLt
    let j : Fin p.support.length := ⟨i.val, hi⟩
    have hidx : C.vertices.get ⟨i.val + 1, by
        have h := C.vertices_length
        omega⟩ = p.support.get j := by
      change C.vertices[i.val + 1] = p.support[j.val]
      simp [hverts, j, List.getElem_append_left hi]
    have hv := hdegreePath (p.support.get j) (List.get_mem p.support j)
    constructor
    · intro hvP
      apply hv.1
      have hPpath : p.support.get j ∈ P := by
        rw [← hidx]
        exact hvP
      exact Finset.mem_union.mpr (Or.inl hPpath)
    · have hvDegree : G.degree (p.support.get j) = 2 := hv.2
      rw [← hidx] at hvDegree
      exact hvDegree
  have hnonempty : C.edges ≠ [] := by
    intro he
    rw [hedges] at he
    cases he
  have hendpoints :
      ∃ x y, C.vertices.head? = some x ∧ C.vertices.getLast? = some y ∧
        x ∈ protectedOrBranch G P ∧ y ∈ protectedOrBranch G P := by
    refine ⟨u, w, ?_, ?_, huQ, hwQ⟩
    · rw [hverts, List.head?_append_of_ne_nil _ (by simp)]
      simp
    · rw [hverts, List.getLast?_append_of_ne_nil _ (by simp)]
      simp
  have hhead : C.vertices.head? = some u := by
    rw [hverts, List.head?_append_of_ne_nil _ (by simp)]
    simp
  have hlast : C.vertices.getLast? = some w := by
    rw [hverts, List.getLast?_append_of_ne_nil _ (by simp)]
    simp
  have huStart : u = corridorStart C :=
    Option.some.inj (hhead.symm.trans (corridorStart_head? C))
  have hwFinish : w = corridorFinish C :=
    Option.some.inj (hlast.symm.trans (corridorFinish_getLast? C))
  have haQ : a ∉ protectedOrBranch G P :=
    componentVertices_mem_not_protected G P c hstart
  have hbQ : b ∉ protectedOrBranch G P :=
    componentVertices_mem_not_protected G P c hend
  have hsrcEndpoint : ∀ e, e ∈ C.support →
      G.src e ∈ protectedOrBranch G P → G.src e = u ∨ G.src e = w := by
    intro e he hq
    have helist : e ∈ C.edges := List.mem_toFinset.mp he
    rw [hedges] at helist
    simp only [List.mem_cons] at helist
    rcases helist with hleftEdge | htail
    · subst e
      rcases physicalEdgeOfAdj_spec G hleft with hs | hs
      · exact Or.inl hs.1
      · exact False.elim (haQ (hs.1 ▸ hq))
    · rcases List.mem_append.mp htail with hpath | hrightEdge
      · obtain ⟨hs, _⟩ := lifted_edge_endpoints_mem_support G p hpath
        exact False.elim ((hdegreePath _ hs).1 hq)
      · simp only [List.mem_singleton] at hrightEdge
        subst e
        rcases physicalEdgeOfAdj_spec G hright with hs | hs
        · exact False.elim (hbQ (hs.1 ▸ hq))
        · exact Or.inr hs.1
  have hdstEndpoint : ∀ e, e ∈ C.support →
      G.dst e ∈ protectedOrBranch G P → G.dst e = u ∨ G.dst e = w := by
    intro e he hq
    have helist : e ∈ C.edges := List.mem_toFinset.mp he
    rw [hedges] at helist
    simp only [List.mem_cons] at helist
    rcases helist with hleftEdge | htail
    · subst e
      rcases physicalEdgeOfAdj_spec G hleft with hs | hs
      · exact False.elim (haQ (hs.2 ▸ hq))
      · exact Or.inl hs.2
    · rcases List.mem_append.mp htail with hpath | hrightEdge
      · obtain ⟨_, ht⟩ := lifted_edge_endpoints_mem_support G p hpath
        exact False.elim ((hdegreePath _ ht).1 hq)
      · simp only [List.mem_singleton] at hrightEdge
        subst e
        rcases physicalEdgeOfAdj_spec G hright with hs | hs
        · exact Or.inr hs.2
        · exact False.elim (hbQ (hs.2 ▸ hq))
  have hprotectedSupport : ∀ e, e ∈ C.support →
      (G.src e ∈ protectedOrBranch G P →
        G.src e = corridorStart C ∨ G.src e = corridorFinish C) ∧
      (G.dst e ∈ protectedOrBranch G P →
        G.dst e = corridorStart C ∨ G.dst e = corridorFinish C) := by
    intro e he
    constructor
    · intro hq
      rcases hsrcEndpoint e he hq with hu | hw
      · exact Or.inl (hu.trans huStart)
      · exact Or.inr (hw.trans hwFinish)
    · intro hq
      rcases hdstEndpoint e he hq with hu | hw
      · exact Or.inl (hu.trans huStart)
      · exact Or.inr (hw.trans hwFinish)
  exact ⟨C, howned, hcover, hinternal, hnonempty, hendpoints, hprotectedSupport⟩
noncomputable def canonicalCoreCorridorChoices
    (G : PhysicalGraph) (P : Finset G.Vertex)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3) :
    CoreCorridorChoices G P := by
  classical
  let localFacts : ∀ c : CoreComponent G P,
      ∃ C : PhysicalCorridor G,
        (∀ e ∈ C.support,
          G.src e ∈ componentVertices G P c ∨
            G.dst e ∈ componentVertices G P c) ∧
        (∀ e, (G.src e ∈ componentVertices G P c ∨
          G.dst e ∈ componentVertices G P c) → e ∈ C.support) ∧
        (∀ i : Fin (C.vertices.length - 2),
          let v := C.vertices.get ⟨i.val + 1, by
            have h := C.vertices_length
            omega⟩
        v ∉ P ∧ G.degree v = 2) ∧ C.edges ≠ [] ∧
        (∃ u w, C.vertices.head? = some u ∧ C.vertices.getLast? = some w ∧
          u ∈ protectedOrBranch G P ∧ w ∈ protectedOrBranch G P) ∧
        (∀ e, e ∈ C.support →
          (G.src e ∈ protectedOrBranch G P →
            G.src e = corridorStart C ∨ G.src e = corridorFinish C) ∧
          (G.dst e ∈ protectedOrBranch G P →
            G.dst e = corridorStart C ∨ G.dst e = corridorFinish C)) :=
    fun c => exists_core_component_corridor_facts G P hconn hP hdegree c
  let chosen : CoreComponent G P → PhysicalCorridor G := fun c =>
    Classical.choose (localFacts c)
  refine ⟨chosen, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    exact (Classical.choose_spec (localFacts c)).2.2.2.1
  · intro c e he
    exact (Classical.choose_spec (localFacts c)).1 e he
  · intro c e he
    exact (Classical.choose_spec (localFacts c)).2.1 e he
  · intro c i
    exact (Classical.choose_spec (localFacts c)).2.2.1 i
  · intro c
    exact (Classical.choose_spec (localFacts c)).2.2.2.2.1
  · intro c e he
    exact (Classical.choose_spec (localFacts c)).2.2.2.2.2 e he
def protectedProtectedEdges (G : PhysicalGraph) (P₀ : Finset G.Vertex) :
    Finset G.Edge := by
  classical
  exact Finset.univ.filter fun e =>
    G.src e ∈ protectedOrBranch G P₀ ∧ G.dst e ∈ protectedOrBranch G P₀
theorem protectedProtectedEdges_mem
    (G : PhysicalGraph) (P₀ : Finset G.Vertex) (e : G.Edge) :
    e ∈ protectedProtectedEdges G P₀ ↔
      G.src e ∈ protectedOrBranch G P₀ ∧ G.dst e ∈ protectedOrBranch G P₀ := by
  classical
  simp [protectedProtectedEdges]
private theorem singletonCore_disjoint
    (G : PhysicalGraph) (P₀ : Finset G.Vertex)
    (S : CoreCorridorSystem G P₀)
    (e : G.Edge) (he : e ∈ protectedProtectedEdges G P₀)
    (C : PhysicalCorridor G) (hC : C ∈ S.corridors) :
    Disjoint C.support (singletonCorridor G e).support := by
  have heCore : G.src e ∈ protectedOrBranch G P₀ ∧
      G.dst e ∈ protectedOrBranch G P₀ :=
    (protectedProtectedEdges_mem G P₀ e).mp he
  have heNot : e ∉ C.support := by
    intro hm
    have htouch := S.edges_touch_core C hC e hm
    rcases htouch with hs | hd
    · exact hs heCore.1
    · exact hd heCore.2
  rw [singletonCorridor_support]
  exact Finset.disjoint_singleton_right.mpr heNot
def assembleCorridorPartition
    (G : PhysicalGraph) (P : Finset G.Vertex) (W : Finset G.Edge)
    (hW : ∀ e ∈ W, G.src e ∈ P ∧ G.dst e ∈ P)
    (S : CoreCorridorSystem G P) :
    CorridorPartition G P W := by
  classical
  let Qedges := protectedProtectedEdges G P
  let cs := S.corridors ++ (Qedges.toList.map (singletonCorridor G))
  refine ⟨cs, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    by_cases hQ : e ∈ Qedges
    · refine ⟨singletonCorridor G e, ?_, ?_⟩
      · apply List.mem_append.mpr
        exact Or.inr (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr hQ, rfl⟩)
      · rw [singletonCorridor_support]
        simp
    · have hnot : G.src e ∉ protectedOrBranch G P ∨
          G.dst e ∉ protectedOrBranch G P := by
        by_contra h
        push_neg at h
        exact hQ ((protectedProtectedEdges_mem G P e).mpr h)
      obtain ⟨C, hC, heC⟩ := S.core_edge_cover e hnot
      exact ⟨C, List.mem_append.mpr (Or.inl hC), heC⟩
  · intro C hC D hD hne
    have hCMem := List.mem_append.mp hC
    have hDMem := List.mem_append.mp hD
    rcases hCMem with hCcore | hCsingle
    · rcases hDMem with hDcore | hDsingle
      · exact S.edge_disjoint C hCcore D hDcore hne
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hDsingle
        have heQ : e ∈ Qedges := Finset.mem_toList.mp he
        exact singletonCore_disjoint G P S e heQ C hCcore
    · rcases hDMem with hDcore | hDsingle
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hCsingle
        have heQ : e ∈ Qedges := Finset.mem_toList.mp he
        exact (singletonCore_disjoint G P S e heQ D hDcore).symm
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hCsingle
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hDsingle
        have hef : e ≠ f := by
          intro heq
          apply hne
          subst f
          rfl
        rw [singletonCorridor_support, singletonCorridor_support]
        exact Finset.disjoint_singleton.mpr hef
  · intro e heW
    have heP : G.src e ∈ P ∧ G.dst e ∈ P := hW e heW
    have heQ : e ∈ Qedges := by
      apply (protectedProtectedEdges_mem G P e).mpr
      exact ⟨Finset.mem_union.mpr (Or.inl heP.1),
        Finset.mem_union.mpr (Or.inl heP.2)⟩
    refine ⟨singletonCorridor G e, ?_, ?_⟩
    · apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heQ, rfl⟩)
    · exact singletonCorridor_support G e
  · intro C hC i
    rcases List.mem_append.mp hC with hcore | hsingle
    · exact S.internal_unprotected_degree_two C hcore i
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hsingle
      have hi : i.val < 0 := by
        simpa [singletonCorridor] using i.isLt
      omega
  · intro C hC e heC hattach
    rcases List.mem_append.mp hC with hcore | hsingle
    · exact S.maximal C hcore e heC hattach
    · obtain ⟨f, hf, hCf⟩ := List.mem_map.mp hsingle
      subst C
      have hfQ := (protectedProtectedEdges_mem G P f).mp (Finset.mem_toList.mp hf)
      have hsupp : (singletonCorridor G f).support = {f} :=
        singletonCorridor_support G f
      rw [hsupp] at heC
      have hfe : f ≠ e := by
        intro hEq
        exact heC (hEq ▸ Finset.mem_singleton_self f)
      rcases hattach with ⟨v, hv₀, hvdeg, hinc⟩
      have hvQ : v ∉ protectedOrBranch G P := by
        intro hvQ
        rcases Finset.mem_union.mp hvQ with hvP | hvBranch
        · exact hv₀ hvP
        · have hdegree3 := Finset.mem_filter.mp hvBranch |>.2
          omega
      rcases hinc with hsrc | hdst
      · rcases hsrc with ⟨hsrcEq, g, hg, hgf⟩
        have hgEq : g = f := by
          rw [hsupp] at hg
          exact Finset.mem_singleton.mp hg
        subst g
        rcases hgf with hdstF | hsrcF
        · exact hvQ (hdstF ▸ hfQ.2)
        · exact hvQ (hsrcF ▸ hfQ.1)
      · rcases hdst with ⟨hdstEq, g, hg, hgf⟩
        have hgEq : g = f := by
          rw [hsupp] at hg
          exact Finset.mem_singleton.mp hg
        subst g
        rcases hgf with hdstF | hsrcF
        · exact hvQ (hdstF ▸ hfQ.2)
        · exact hvQ (hsrcF ▸ hfQ.1)
noncomputable def exists_corridor_partition_of_degree_two_three
    (G : PhysicalGraph) (P : Finset G.Vertex) (W : Finset G.Edge)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3)
    (hW : ∀ e ∈ W, G.src e ∈ P ∧ G.dst e ∈ P) :
    CorridorPartition G P W := by
  exact assembleCorridorPartition G P W hW
    ((canonicalCoreCorridorChoices G P hconn hP hdegree).toSystem G P)
theorem corridor_partition_edges_nonempty_of_degree_two_three
    (G : PhysicalGraph) (P : Finset G.Vertex) (W : Finset G.Edge)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3)
    (hW : ∀ e ∈ W, G.src e ∈ P ∧ G.dst e ∈ P) :
    ∀ C, C ∈ (exists_corridor_partition_of_degree_two_three
      G P W hconn hP hdegree hW).corridors → C.edges ≠ [] := by
  classical
  let S := canonicalCoreCorridorChoices G P hconn hP hdegree
  let D := assembleCorridorPartition G P W hW (S.toSystem G P)
  change ∀ C, C ∈ D.corridors → C.edges ≠ []
  intro C hC
  change C ∈ (S.toSystem G P).corridors ++
    (protectedProtectedEdges G P).toList.map (singletonCorridor G) at hC
  rcases List.mem_append.mp hC with hcore | hprotected
  · change C ∈ Finset.univ.toList.map S.corridor at hcore
    obtain ⟨c, _, hCeq⟩ := List.mem_map.mp hcore
    rw [← hCeq]
    exact S.corridor_edges_nonempty c
  · obtain ⟨e, _, hCeq⟩ := List.mem_map.mp hprotected
    rw [← hCeq]
    simp [singletonCorridor]
theorem canonical_assembled_partition_endpoints_retained
    (G : PhysicalGraph) (P : Finset G.Vertex) (W : Finset G.Edge)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3)
    (hW : ∀ e ∈ W, G.src e ∈ P ∧ G.dst e ∈ P) :
    ∀ C, C ∈ (assembleCorridorPartition G P W hW
      ((canonicalCoreCorridorChoices G P hconn hP hdegree).toSystem G P)).corridors →
      SingleCorridorRoute.corridorStart C ∈ protectedOrBranch G P ∧
        SingleCorridorRoute.corridorFinish C ∈ protectedOrBranch G P := by
  classical
  let choices := canonicalCoreCorridorChoices G P hconn hP hdegree
  let S := choices.toSystem G P
  intro C hC
  have hC' : C ∈ S.corridors ++
      (protectedProtectedEdges G P).toList.map (singletonCorridor G) := by
    simpa [assembleCorridorPartition, S, protectedProtectedEdges] using hC
  rcases List.mem_append.mp hC' with hcore | hsingle
  · change C ∈ Finset.univ.toList.map choices.corridor at hcore
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hcore
    obtain ⟨u, w, huHead, hwLast, huQ, hwQ⟩ := choices.endpoints_protected c
    have hstart : SingleCorridorRoute.corridorStart
        (choices.corridor c) = u := by
      have h := (SingleCorridorRoute.corridorStart_head?
        (choices.corridor c)).symm.trans huHead
      exact Option.some.inj h
    have hfinish : SingleCorridorRoute.corridorFinish
        (choices.corridor c) = w := by
      have h := (SingleCorridorRoute.corridorFinish_getLast?
        (choices.corridor c)).symm.trans hwLast
      exact Option.some.inj h
    exact ⟨hstart ▸ huQ, hfinish ▸ hwQ⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hsingle
    have heQ := (protectedProtectedEdges_mem G P e).mp (Finset.mem_toList.mp he)
    constructor
    · simpa [SingleCorridorRoute.corridorStart,
        singletonCorridor] using heQ.1
    · simpa [SingleCorridorRoute.corridorFinish,
        singletonCorridor] using heQ.2
end Erdos1016.Proof.CoreComponentAssembly
end
end
section
noncomputable section
local instance {V : Type*} (H : SimpleGraph V) : DecidableRel H.Adj :=
  Classical.decRel _
local instance {V : Type*} [Finite V] (H : SimpleGraph V)
    (c : H.ConnectedComponent) : Fintype c.supp := Fintype.ofFinite _
namespace Erdos1016.Proof.AssembledCorridorCompression
open Erdos1016
open Erdos1016.FiniteMultiGraph
open Erdos1016.Proof.PhysicalPartition
open Erdos1016.Proof.SingleCorridorRoute
open Erdos1016.Proof.EdgeSeedConstruction
open Erdos1016.Proof.PhysicalDegreeTwoCoreComponents
open Erdos1016.Proof.PhysicalDegreeTwoCoreBoundaryAccounting
open Erdos1016.Proof.CoreComponentAssembly
variable {G : PhysicalGraph} {P : Finset G.Vertex} {W : Finset G.Edge}
def assembledPartition (G : PhysicalGraph) (P : Finset G.Vertex)
    (W : Finset G.Edge) (hW : ∀ e ∈ W, G.src e ∈ P ∧ G.dst e ∈ P)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3) :
    CorridorPartition G P W :=
  exists_corridor_partition_of_degree_two_three G P W hconn hP hdegree hW
def retainedVertices (G : PhysicalGraph) (P : Finset G.Vertex) : Finset G.Vertex :=
  protectedOrBranch G P
def assembledCorridorFamily (D : CorridorPartition G P W) : List (PhysicalCorridor G) := by
  classical
  exact D.corridors.toFinset.toList
def assembledCorridorAt (D : CorridorPartition G P W)
    (e : Fin (assembledCorridorFamily D).length) : PhysicalCorridor G :=
  (assembledCorridorFamily D).get e
theorem assembledCorridorAt_mem (D : CorridorPartition G P W)
    (e : Fin (assembledCorridorFamily D).length) :
    assembledCorridorAt D e ∈ D.corridors := by
  classical
  have hmem := List.get_mem (assembledCorridorFamily D) e
  change assembledCorridorAt D e ∈ D.corridors.toFinset.toList at hmem
  exact List.mem_toFinset.mp (Finset.mem_toList.mp hmem)
def retainedIndex (Q : Finset G.Vertex) {v : G.Vertex} (hv : v ∈ Q) : Fin Q.card :=
  Finset.equivFin Q ⟨v, hv⟩
def compressedCorridorGraph (D : CorridorPartition G P W)
    (Q : Finset G.Vertex)
    (hendpoint : ∀ C, C ∈ D.corridors →
      corridorStart C ∈ Q ∧ corridorFinish C ∈ Q) : FiniteMultiGraph := by
  classical
  exact {
    vertexCount := Q.card
    edgeCount := (assembledCorridorFamily D).length
    src := fun e => retainedIndex Q
      (hendpoint (assembledCorridorAt D e) (assembledCorridorAt_mem D e)).1
    dst := fun e => retainedIndex Q
      (hendpoint (assembledCorridorAt D e) (assembledCorridorAt_mem D e)).2 }
def canonicalCompressedCorridorGraph
    (G : PhysicalGraph) (P : Finset G.Vertex) (W : Finset G.Edge)
    (hW : ∀ e ∈ W, G.src e ∈ P ∧ G.dst e ∈ P)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3) : FiniteMultiGraph := by
  let D := assembledPartition G P W hW hconn hP hdegree
  exact compressedCorridorGraph D (retainedVertices G P)
    (by
      intro C hC
      exact canonical_assembled_partition_endpoints_retained
        G P W hconn hP hdegree hW C hC)
theorem chosenCorridor_start_retained (S : CoreCorridorChoices G P)
    (c : CoreComponent G P) :
    corridorStart (S.corridor c) ∈ retainedVertices G P := by
  obtain ⟨u, w, hu, hw, huQ, hwQ⟩ := S.endpoints_protected c
  have h : corridorStart (S.corridor c) = u := by
    exact Option.some.inj ((corridorStart_head? (S.corridor c)).symm.trans hu)
  rw [h]
  exact huQ
theorem chosenCorridor_finish_retained (S : CoreCorridorChoices G P)
    (c : CoreComponent G P) :
    corridorFinish (S.corridor c) ∈ retainedVertices G P := by
  obtain ⟨u, w, hu, hw, huQ, hwQ⟩ := S.endpoints_protected c
  have h : corridorFinish (S.corridor c) = w := by
    exact Option.some.inj ((corridorFinish_getLast? (S.corridor c)).symm.trans hw)
  rw [h]
  exact hwQ
def coreComponentOf (G : PhysicalGraph) (P : Finset G.Vertex)
    (v : G.Vertex) (hv : v ∉ retainedVertices G P) : CoreComponent G P :=
  (G.toSimpleGraph.induce {x | x ∉ protectedOrBranch G P}).connectedComponentMk
    ⟨v, by simpa [retainedVertices] using hv⟩
theorem mem_coreComponentOf (v : G.Vertex)
    (hv : v ∉ retainedVertices G P) :
    v ∈ componentVertices G P (coreComponentOf G P v hv) := by
  classical
  let x : {x : G.Vertex // x ∉ protectedOrBranch G P} :=
    ⟨v, by simpa [retainedVertices] using hv⟩
  have hx : x ∈ (coreComponentOf G P v hv).supp := by
    exact ((coreComponentOf G P v hv).mem_supp_iff x).mpr rfl
  simp only [componentVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hv, hx⟩
theorem coreComponentOf_eq_of_adj {u v : G.Vertex}
    (hu : u ∉ retainedVertices G P) (hv : v ∉ retainedVertices G P)
    (hadj : G.toSimpleGraph.Adj u v) :
    coreComponentOf G P u hu = coreComponentOf G P v hv := by
  let H := G.toSimpleGraph.induce {x | x ∉ protectedOrBranch G P}
  let x : {x : G.Vertex // x ∉ protectedOrBranch G P} :=
    ⟨u, by simpa [retainedVertices] using hu⟩
  let y : {x : G.Vertex // x ∉ protectedOrBranch G P} :=
    ⟨v, by simpa [retainedVertices] using hv⟩
  have hadjH : H.Adj x y := by
    show (G.toSimpleGraph.induce
      {x | x ∉ protectedOrBranch G P}).Adj x y
    exact hadj
  have hreach : H.Reachable x y := hadjH.reachable
  exact SimpleGraph.ConnectedComponent.eq.mpr hreach
def canonicalCorridorFiber
    (G : PhysicalGraph) (P : Finset G.Vertex) (W : Finset G.Edge)
    (hW : ∀ e ∈ W, G.src e ∈ P ∧ G.dst e ∈ P)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3) :
    G.Vertex → (canonicalCompressedCorridorGraph G P W hW hconn hP hdegree).Vertex := by
  classical
  let S := canonicalCoreCorridorChoices G P hconn hP hdegree
  let Q := retainedVertices G P
  intro v
  by_cases hv : v ∈ Q
  · exact retainedIndex Q hv
  · let c : CoreComponent G P := coreComponentOf G P v hv
    exact retainedIndex Q (chosenCorridor_start_retained S c)
theorem canonicalCorridorFiber_surjective
    (G : PhysicalGraph) (P : Finset G.Vertex) (W : Finset G.Edge)
    (hW : ∀ e ∈ W, G.src e ∈ P ∧ G.dst e ∈ P)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3) :
    Function.Surjective (canonicalCorridorFiber G P W hW hconn hP hdegree) := by
  classical
  let Q := retainedVertices G P
  intro x
  let q := (Finset.equivFin Q).symm x
  refine ⟨q.1, ?_⟩
  simp [canonicalCorridorFiber, Q, q, retainedIndex]
  exact (retainedVertices G P).equivFin.apply_symm_apply x
theorem retainedIndex_eq_iff {Q : Finset G.Vertex}
    {u v : G.Vertex} (hu : u ∈ Q) (hv : v ∈ Q) :
    retainedIndex Q hu = retainedIndex Q hv ↔ u = v := by
  constructor
  · intro h
    have hsub : (⟨u, hu⟩ : {x // x ∈ Q}) = ⟨v, hv⟩ :=
      (Finset.equivFin Q).injective h
    exact congrArg Subtype.val hsub
  · rintro rfl
    rfl
theorem canonicalCorridorFiber_eq_of_adj_outside
    (G : PhysicalGraph) (P : Finset G.Vertex) (W : Finset G.Edge)
    (hW : ∀ e ∈ W, G.src e ∈ P ∧ G.dst e ∈ P)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3)
    {u v : G.Vertex} (hu : u ∉ retainedVertices G P)
    (hv : v ∉ retainedVertices G P) (hadj : G.toSimpleGraph.Adj u v) :
    canonicalCorridorFiber G P W hW hconn hP hdegree u =
      canonicalCorridorFiber G P W hW hconn hP hdegree v := by
  have hc := coreComponentOf_eq_of_adj (G := G) (P := P) hu hv hadj
  simp [canonicalCorridorFiber, hu, hv, hc]
  rfl
private theorem physical_adj_has_edge (G : PhysicalGraph) {u v : G.Vertex}
    (h : G.toSimpleGraph.Adj u v) :
    ∃ e : G.Edge,
      (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u) := by
  simpa [PhysicalGraph.toSimpleGraph, PhysicalGraph.selectedGraph] using h
private theorem corridor_family_has_index (D : CorridorPartition G P W)
    {C : PhysicalCorridor G} (hC : C ∈ D.corridors) :
    ∃ i : Fin (assembledCorridorFamily D).length,
      assembledCorridorAt D i = C := by
  classical
  have hfin : C ∈ D.corridors.toFinset := List.mem_toFinset.mpr hC
  have hlist : C ∈ assembledCorridorFamily D := by
    exact Finset.mem_toList.mpr hfin
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hlist
  exact ⟨i, by simpa [assembledCorridorAt, assembledCorridorFamily] using hi⟩
def finiteMultiUnderlyingGraph (H : FiniteMultiGraph) : SimpleGraph H.Vertex where
  Adj u v := u ≠ v ∧ ∃ e,
    (H.src e = u ∧ H.dst e = v) ∨ (H.src e = v ∧ H.dst e = u)
  symm := by
    constructor
    intro u v h
    rcases h with ⟨hne, e, hsrc | hdst⟩
    · exact ⟨hne.symm, e, Or.inr hsrc⟩
    · exact ⟨hne.symm, e, Or.inl hdst⟩
  loopless := by
    constructor
    intro u h
    exact h.1 rfl
private theorem compressed_edge_adj
    (D : CorridorPartition G P W) (Q : Finset G.Vertex)
    (hendpoint : ∀ C, C ∈ D.corridors →
      corridorStart C ∈ Q ∧ corridorFinish C ∈ Q)
    (i : Fin (assembledCorridorFamily D).length)
    (hne : (compressedCorridorGraph D Q hendpoint).src i ≠
      (compressedCorridorGraph D Q hendpoint).dst i) :
    (finiteMultiUnderlyingGraph
      (compressedCorridorGraph D Q hendpoint)).Adj
      ((compressedCorridorGraph D Q hendpoint).src i)
      ((compressedCorridorGraph D Q hendpoint).dst i) := by
  exact ⟨hne, i, Or.inl ⟨rfl, rfl⟩⟩
private theorem compressed_edge_endpoints_at
    (D : CorridorPartition G P W) (Q : Finset G.Vertex)
    (hendpoint : ∀ C, C ∈ D.corridors →
      corridorStart C ∈ Q ∧ corridorFinish C ∈ Q)
    {C : PhysicalCorridor G} (hC : C ∈ D.corridors)
    (i : Fin (assembledCorridorFamily D).length)
    (hi : assembledCorridorAt D i = C) :
    (compressedCorridorGraph D Q hendpoint).src i =
        retainedIndex Q (hendpoint C hC).1 ∧
      (compressedCorridorGraph D Q hendpoint).dst i =
        retainedIndex Q (hendpoint C hC).2 := by
  constructor <;> simp [compressedCorridorGraph, hi]
private theorem singleton_corridor_mem_assembled
    (G : PhysicalGraph) (P : Finset G.Vertex) (W : Finset G.Edge)
    (hW : ∀ e ∈ W, G.src e ∈ P ∧ G.dst e ∈ P)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3)
    {e : G.Edge} (hs : G.src e ∈ retainedVertices G P)
    (ht : G.dst e ∈ retainedVertices G P) :
    singletonCorridor G e ∈
      (assembledPartition G P W hW hconn hP hdegree).corridors := by
  classical
  have he : e ∈ protectedProtectedEdges G P := by
    exact (protectedProtectedEdges_mem G P e).2 ⟨hs, ht⟩
  change singletonCorridor G e ∈
    (assembleCorridorPartition G P W hW
      ((canonicalCoreCorridorChoices G P hconn hP hdegree).toSystem G P)).corridors
  exact List.mem_append.mpr <| Or.inr <| List.mem_map.mpr
    ⟨e, Finset.mem_toList.mpr he, rfl⟩
private theorem compressed_adj_of_singleton_edge
    (D : CorridorPartition G P W) (Q : Finset G.Vertex)
    (hendpoint : ∀ C, C ∈ D.corridors →
      corridorStart C ∈ Q ∧ corridorFinish C ∈ Q)
    {e : G.Edge} {u v : G.Vertex}
    (hu : u ∈ Q) (hv : v ∈ Q)
    (hlabels : (G.src e = u ∧ G.dst e = v) ∨
      (G.src e = v ∧ G.dst e = u))
    (hC : singletonCorridor G e ∈ D.corridors) :
    (finiteMultiUnderlyingGraph (compressedCorridorGraph D Q hendpoint)).Adj
      (retainedIndex Q hu) (retainedIndex Q hv) := by
  classical
  have hidx := corridor_family_has_index D hC
  obtain ⟨i, hi⟩ := hidx
  have hends := compressed_edge_endpoints_at D Q hendpoint hC i hi
  have hsC : corridorStart (singletonCorridor G e) = G.src e := by
    simp [corridorStart, singletonCorridor]
  have htC : corridorFinish (singletonCorridor G e) = G.dst e := by
    simp [corridorFinish, singletonCorridor]
  rcases hlabels with ⟨hs, ht⟩ | ⟨ht, hs⟩
  · have hsidx : (compressedCorridorGraph D Q hendpoint).src i =
        retainedIndex Q hu := by
      rw [hends.1]
      exact (retainedIndex_eq_iff _ _).2 (hsC.trans hs)
    have htidx : (compressedCorridorGraph D Q hendpoint).dst i =
        retainedIndex Q hv := by
      rw [hends.2]
      exact (retainedIndex_eq_iff _ _).2 (htC.trans ht)
    have hneq : (compressedCorridorGraph D Q hendpoint).src i ≠
        (compressedCorridorGraph D Q hendpoint).dst i := by
      intro h
      have huv : u = v := (retainedIndex_eq_iff hu hv).mp (by
        rw [← hsidx, ← htidx]
        exact h)
      exact G.noLoops e (by rw [hs, ht, huv])
    have hadj := compressed_edge_adj D Q hendpoint i hneq
    simpa [hsidx, htidx] using hadj
  · have hsidx : (compressedCorridorGraph D Q hendpoint).src i =
        retainedIndex Q hv := by
      rw [hends.1]
      exact (retainedIndex_eq_iff _ _).2 (hsC.trans ht)
    have htidx : (compressedCorridorGraph D Q hendpoint).dst i =
        retainedIndex Q hu := by
      rw [hends.2]
      exact (retainedIndex_eq_iff _ _).2 (htC.trans hs)
    have hneq : (compressedCorridorGraph D Q hendpoint).src i ≠
        (compressedCorridorGraph D Q hendpoint).dst i := by
      intro h
      have hvu : v = u := (retainedIndex_eq_iff hv hu).mp (by
        rw [← hsidx, ← htidx]
        exact h)
      exact G.noLoops e (by rw [hs, ht, hvu.symm])
    have hadj := compressed_edge_adj D Q hendpoint i hneq
    simpa [hsidx, htidx] using hadj.symm
private theorem canonical_fiber_step_retained_core
    (G : PhysicalGraph) (P : Finset G.Vertex) (W : Finset G.Edge)
    (hW : ∀ e ∈ W, G.src e ∈ P ∧ G.dst e ∈ P)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3)
    {u q : G.Vertex} (hu : u ∉ retainedVertices G P)
    (hq : q ∈ retainedVertices G P)
    {e : G.Edge} (hlabels : (G.src e = u ∧ G.dst e = q) ∨
      (G.src e = q ∧ G.dst e = u)) :
    canonicalCorridorFiber G P W hW hconn hP hdegree u =
        canonicalCorridorFiber G P W hW hconn hP hdegree q ∨
      (finiteMultiUnderlyingGraph
        (canonicalCompressedCorridorGraph G P W hW hconn hP hdegree)).Adj
        (canonicalCorridorFiber G P W hW hconn hP hdegree u)
        (canonicalCorridorFiber G P W hW hconn hP hdegree q) := by
  classical
  let Q := retainedVertices G P
  let S := canonicalCoreCorridorChoices G P hconn hP hdegree
  let D := assembledPartition G P W hW hconn hP hdegree
  let endpoint : ∀ C, C ∈ D.corridors →
      corridorStart C ∈ Q ∧ corridorFinish C ∈ Q := by
    intro C hC
    exact canonical_assembled_partition_endpoints_retained
      G P W hconn hP hdegree hW C hC
  let c := coreComponentOf G P u hu
  let C := S.corridor c
  have huC : u ∈ componentVertices G P c := mem_coreComponentOf u hu
  have heC : e ∈ C.support := by
    rcases hlabels with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact S.incident_edge_cover c e (Or.inl (hs ▸ huC))
    · exact S.incident_edge_cover c e (Or.inr (ht ▸ huC))
  have hC : C ∈ D.corridors := by
    change C ∈ (S.toSystem G P).corridors ++
      (protectedProtectedEdges G P).toList.map (singletonCorridor G)
    apply List.mem_append.mpr
    left
    change S.corridor c ∈ Finset.univ.toList.map S.corridor
    exact List.mem_map.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), rfl⟩
  obtain ⟨i, hi⟩ := corridor_family_has_index D hC
  have hends := compressed_edge_endpoints_at D Q endpoint hC i hi
  have hstartQ : corridorStart C ∈ Q := chosenCorridor_start_retained S c
  have hfinishQ : corridorFinish C ∈ Q := chosenCorridor_finish_retained S c
  have hstartFiber : canonicalCorridorFiber G P W hW hconn hP hdegree u =
      retainedIndex Q hstartQ := by
    simp [canonicalCorridorFiber, hu, coreComponentOf, C, S, Q]
    rfl
  have hqFiber : canonicalCorridorFiber G P W hW hconn hP hdegree q =
      retainedIndex Q hq := by
    simp [canonicalCorridorFiber, hq, Q]
    rfl
  have hsrcFiber : (canonicalCompressedCorridorGraph G P W hW hconn hP hdegree).src i =
      retainedIndex Q hstartQ := by
    change (compressedCorridorGraph D Q endpoint).src i = _
    rw [hends.1]
  have hdstFiber : (canonicalCompressedCorridorGraph G P W hW hconn hP hdegree).dst i =
      retainedIndex Q hfinishQ := by
    change (compressedCorridorGraph D Q endpoint).dst i = _
    rw [hends.2]
  have hqEndpoint : q = corridorStart C ∨ q = corridorFinish C := by
    rcases hlabels with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · have h := (S.protected_support_endpoints c e heC).2 (ht ▸ hq)
      rcases h with h | h
      · exact Or.inl (ht.symm.trans h)
      · exact Or.inr (ht.symm.trans h)
    · have h := (S.protected_support_endpoints c e heC).1 (hs ▸ hq)
      rcases h with h | h
      · exact Or.inl (hs.symm.trans h)
      · exact Or.inr (hs.symm.trans h)
  rcases hqEndpoint with hqStart | hqFinish
  · left
    rw [hstartFiber, hqFiber]
    exact (retainedIndex_eq_iff hstartQ hq).2 hqStart.symm
  · by_cases hloop : corridorStart C = corridorFinish C
    · left
      rw [hstartFiber, hqFiber]
      exact (retainedIndex_eq_iff hstartQ hq).2 (hloop.trans hqFinish.symm)
    · right
      have hneq : (canonicalCompressedCorridorGraph G P W hW hconn hP hdegree).src i ≠
          (canonicalCompressedCorridorGraph G P W hW hconn hP hdegree).dst i := by
        rw [hsrcFiber, hdstFiber]
        intro h
        exact hloop ((retainedIndex_eq_iff hstartQ hfinishQ).mp h)
      have hadj := compressed_edge_adj D Q endpoint i hneq
      change (finiteMultiUnderlyingGraph
        (canonicalCompressedCorridorGraph G P W hW hconn hP hdegree)).Adj
        _ _ at hadj
      have hadjCore : (finiteMultiUnderlyingGraph
          (canonicalCompressedCorridorGraph G P W hW hconn hP hdegree)).Adj
          (retainedIndex Q hstartQ) (retainedIndex Q hfinishQ) := by
        rw [← hsrcFiber, ← hdstFiber]
        exact hadj
      have hfinishEq : retainedIndex Q hfinishQ = retainedIndex Q hq :=
        (retainedIndex_eq_iff hfinishQ hq).2 hqFinish.symm
      rw [hstartFiber, hqFiber]
      simpa [hfinishEq] using hadjCore
theorem canonicalCorridorFiber_respects_adjacency
    (G : PhysicalGraph) (P : Finset G.Vertex) (W : Finset G.Edge)
    (hW : ∀ e ∈ W, G.src e ∈ P ∧ G.dst e ∈ P)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3)
    {u v : G.Vertex} (hadj : G.toSimpleGraph.Adj u v) :
    canonicalCorridorFiber G P W hW hconn hP hdegree u =
      canonicalCorridorFiber G P W hW hconn hP hdegree v ∨
    (finiteMultiUnderlyingGraph
      (canonicalCompressedCorridorGraph G P W hW hconn hP hdegree)).Adj
      (canonicalCorridorFiber G P W hW hconn hP hdegree u)
      (canonicalCorridorFiber G P W hW hconn hP hdegree v) := by
  classical
  let Q := retainedVertices G P
  let D := assembledPartition G P W hW hconn hP hdegree
  let endpoint : ∀ C, C ∈ D.corridors →
      corridorStart C ∈ Q ∧ corridorFinish C ∈ Q := by
    intro C hC
    exact canonical_assembled_partition_endpoints_retained
      G P W hconn hP hdegree hW C hC
  by_cases hu : u ∈ Q <;> by_cases hv : v ∈ Q
  · obtain ⟨e, hlabels⟩ := physical_adj_has_edge G hadj
    have hC : singletonCorridor G e ∈
        (assembledPartition G P W hW hconn hP hdegree).corridors := by
      rcases hlabels with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · exact singleton_corridor_mem_assembled G P W hW hconn hP hdegree
          (e := e) (hs ▸ hu) (ht ▸ hv)
      · exact singleton_corridor_mem_assembled G P W hW hconn hP hdegree
          (e := e) (hs ▸ hv) (ht ▸ hu)
    have hC' : singletonCorridor G e ∈ D.corridors := by
      simpa [D, assembledPartition] using hC
    have hresult := compressed_adj_of_singleton_edge D Q endpoint hu hv hlabels hC'
    change (finiteMultiUnderlyingGraph
      (canonicalCompressedCorridorGraph G P W hW hconn hP hdegree)).Adj _ _ at hresult
    right
    simpa [canonicalCorridorFiber, hu, hv, D, Q] using hresult
  · obtain ⟨e, hlabels⟩ := physical_adj_has_edge G hadj
    have hlabels' : (G.src e = v ∧ G.dst e = u) ∨
        (G.src e = u ∧ G.dst e = v) := by
      rcases hlabels with ⟨hsu, htv⟩ | ⟨hsv, htu⟩
      · exact Or.inr ⟨hsu, htv⟩
      · exact Or.inl ⟨hsv, htu⟩
    have hresult := canonical_fiber_step_retained_core G P W hW hconn hP hdegree
      hv hu hlabels'
    rcases hresult with heq | hadj'
    · exact Or.inl heq.symm
    · exact Or.inr hadj'.symm
  · obtain ⟨e, hlabels⟩ := physical_adj_has_edge G hadj
    exact canonical_fiber_step_retained_core G P W hW hconn hP hdegree hu hv hlabels
  · exact Or.inl (canonicalCorridorFiber_eq_of_adj_outside
      G P W hW hconn hP hdegree hu hv hadj)
theorem SimpleGraph.connected_of_surjective_step
    {α β : Type*} (J : SimpleGraph α) (K : SimpleGraph β)
    (f : α → β) (hsurj : Function.Surjective f)
    (hstep : ∀ ⦃u v⦄, J.Adj u v → f u = f v ∨ K.Adj (f u) (f v))
    (hconn : J.Connected) : K.Connected := by
  classical
  letI : Nonempty β := ⟨f (Classical.choice hconn.nonempty)⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨u, rfl⟩ := hsurj x
  obtain ⟨v, rfl⟩ := hsurj y
  obtain ⟨p⟩ := hconn.preconnected u v
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab tail ih =>
      have hhead : K.Reachable (f a) (f b) := by
        rcases hstep hab with heq | hadj
        · rw [heq]
        · exact hadj.reachable
      exact hhead.trans ih
theorem canonicalCompressedCorridorGraph_connected
    (G : PhysicalGraph) (P : Finset G.Vertex) (W : Finset G.Edge)
    (hW : ∀ e ∈ W, G.src e ∈ P ∧ G.dst e ∈ P)
    (hconn : G.toSimpleGraph.Connected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3) :
    (finiteMultiUnderlyingGraph
      (canonicalCompressedCorridorGraph G P W hW hconn hP hdegree)).Connected := by
  classical
  let f := canonicalCorridorFiber G P W hW hconn hP hdegree
  have hsurj : Function.Surjective f := by
    exact canonicalCorridorFiber_surjective G P W hW hconn hP hdegree
  have hstep : ∀ ⦃u v⦄, G.toSimpleGraph.Adj u v →
      f u = f v ∨
        (finiteMultiUnderlyingGraph
          (canonicalCompressedCorridorGraph G P W hW hconn hP hdegree)).Adj
          (f u) (f v) := by
    intro u v hadj
    exact canonicalCorridorFiber_respects_adjacency
      G P W hW hconn hP hdegree hadj
  exact SimpleGraph.connected_of_surjective_step G.toSimpleGraph
    (finiteMultiUnderlyingGraph
      (canonicalCompressedCorridorGraph G P W hW hconn hP hdegree)) f
    hsurj hstep hconn
end Erdos1016.Proof.AssembledCorridorCompression
end
end
set_option maxHeartbeats 1500000 in
section
noncomputable section
namespace Erdos1016.ShortProof.MarkedCorridors
open Proof.PhysicalPartition Proof.SingleCorridorRoute Proof.CoreComponentAssembly
open Proof.PhysicalDegreeTwoCoreComponents Proof.PartitionRouteDecomposition
open Proof.CompressedRouteDecomposition
open Proof.EdgeSeedConstruction
local instance markedCorridorDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : PhysicalGraph) (P : Finset G.Vertex)
    (hconn : G.IsConnected) (hP : P.Nonempty)
    (hdegree : ∀ v, v ∉ P → G.degree v = 2 ∨ G.degree v = 3)
private def emptyWitnessEndpoints :
    ∀ e ∈ (∅ : Finset G.Edge), G.src e ∈ P ∧ G.dst e ∈ P := by simp
def partition : CorridorPartition G P ∅ :=
  exists_corridor_partition_of_degree_two_three G P ∅ hconn hP hdegree (emptyWitnessEndpoints G P)
lemma partition_nonempty :
    ∀ C ∈ (partition G P hconn hP hdegree).corridors, C.edges ≠ [] :=
  corridor_partition_edges_nonempty_of_degree_two_three G P ∅ hconn hP hdegree
    (emptyWitnessEndpoints G P)
lemma partition_endpoints : ∀ C ∈ (partition G P hconn hP hdegree).corridors,
    corridorStart C ∈ protectedOrBranch G P ∧ corridorFinish C ∈ protectedOrBranch G P :=
  canonical_assembled_partition_endpoints_retained G P ∅ hconn hP hdegree (emptyWitnessEndpoints G P)
def graph : FiniteMultiGraph :=
  compressedCorridorGraph (partition G P hconn hP hdegree) (partition_endpoints G P hconn hP hdegree)
def vertexMap : (graph G P hconn hP hdegree).Vertex → G.Vertex :=
  compressedCorridorVertexMap (partition G P hconn hP hdegree) (partition_endpoints G P hconn hP hdegree)
lemma vertexMap_injective : Function.Injective (vertexMap G P hconn hP hdegree) :=
  compressedCorridorVertexMap_injective _ _
lemma vertexMap_retained (v : (graph G P hconn hP hdegree).Vertex) :
    vertexMap G P hconn hP hdegree v ∈ protectedOrBranch G P :=
  ((Finset.equivFin (protectedOrBranch G P)).symm v).2
def marks : Finset (graph G P hconn hP hdegree).Vertex :=
  Finset.univ.filter fun v => vertexMap G P hconn hP hdegree v ∈ P
@[simp] lemma mem_marks (v : (graph G P hconn hP hdegree).Vertex) :
    v ∈ marks G P hconn hP hdegree ↔ vertexMap G P hconn hP hdegree v ∈ P := by simp [marks]
def markedVertexEquiv : {v // v ∈ P} ≃ {v // v ∈ marks G P hconn hP hdegree} where
  toFun v := ⟨Finset.equivFin (protectedOrBranch G P)
    ⟨v.1, Finset.mem_union.mpr (Or.inl v.2)⟩, by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change ((protectedOrBranch G P).equivFin.symm ((protectedOrBranch G P).equivFin ⟨v.1, _⟩)).1 ∈ P
        rw [Equiv.symm_apply_apply]
        exact v.2⟩⟩
  invFun v := ⟨vertexMap G P hconn hP hdegree v.1, (mem_marks G P hconn hP hdegree v.1).mp v.2⟩
  left_inv v := by
    apply Subtype.ext
    simp [vertexMap, compressedCorridorVertexMap, retainedVertexEquiv]
  right_inv v := by
    apply Subtype.ext
    simp only [vertexMap, compressedCorridorVertexMap, retainedVertexEquiv]
    exact (protectedOrBranch G P).equivFin.apply_symm_apply v.1
@[simp] lemma markedVertexEquiv_vertexMap (v : {v // v ∈ P}) :
    vertexMap G P hconn hP hdegree (markedVertexEquiv G P hconn hP hdegree v).1 = v.1 := by
  simp only [markedVertexEquiv, Equiv.coe_fn_mk, vertexMap, compressedCorridorVertexMap,
    retainedVertexEquiv, Equiv.symm_apply_apply]
theorem connected : (graph G P hconn hP hdegree).toSimpleGraph.Connected :=
  Proof.AssembledCorridorCompression.canonicalCompressedCorridorGraph_connected
    G P ∅ (emptyWitnessEndpoints G P) hconn hP hdegree
lemma degree_eq_ambientDegree (M : FiniteMultiGraph) (v : M.Vertex) :
    M.degree v = Proof.CleanupSpecification.ambientDegree M v := by
  unfold FiniteMultiGraph.degree FiniteMultiGraph.selectedDegree
  have hfull : (Finset.univ.filter fun _e : M.Edge => (1 : F₂) ≠ 0) = Finset.univ := by
    ext e; simp
  rw [hfull]
  rfl
theorem degree_preserved (v : (graph G P hconn hP hdegree).Vertex) :
    (graph G P hconn hP hdegree).degree v = G.degree (vertexMap G P hconn hP hdegree v) := by
  rw [degree_eq_ambientDegree]
  exact Proof.EndpointIncidenceBijection.compressedCorridor_ambientDegree_eq_physical_degree
    (partition G P hconn hP hdegree) (partition_nonempty G P hconn hP hdegree)
    (partition_endpoints G P hconn hP hdegree) v
theorem degree_le_three (hmax : ∀ v, G.degree v ≤ 3)
    (v : (graph G P hconn hP hdegree).Vertex) : (graph G P hconn hP hdegree).degree v ≤ 3 := by
  rw [degree_preserved]
  exact hmax _
def cycleSpaceEquiv : (graph G P hconn hP hdegree).CycleSpace ≃ₗ[F₂] (CycleCore.asMultigraph G).CycleSpace :=
  compressedCorridor_cycleEquiv (partition G P hconn hP hdegree)
    (partition_nonempty G P hconn hP hdegree) (partition_endpoints G P hconn hP hdegree)
theorem cycleRank_preserved : (graph G P hconn hP hdegree).cycleRank = G.cycleRank :=
  ((cycleSpaceEquiv G P hconn hP hdegree).trans (CycleCore.physicalMultigraphEquiv G).symm).finrank_eq
def routes : FiniteMultiGraph.EdgeDisjointRouteSystem
    (graph G P hconn hP hdegree) (CycleCore.asMultigraph G) :=
  compressedCorridorRouteSystem (partition G P hconn hP hdegree)
    (partition_nonempty G P hconn hP hdegree) (partition_endpoints G P hconn hP hdegree)
@[simp] theorem cycleSpaceEquiv_apply (x : (graph G P hconn hP hdegree).CycleSpace) (e : G.Edge) :
    (cycleSpaceEquiv G P hconn hP hdegree x).1 e =
      FiniteMultiGraph.expand _ _ (routes G P hconn hP hdegree) x.1 e := rfl
theorem cycleSpaceEquiv_apply_of_mem
    (x : (graph G P hconn hP hdegree).CycleSpace)
    (e : (graph G P hconn hP hdegree).Edge) (p : G.Edge)
    (hp : p ∈ (routes G P hconn hP hdegree).support e) :
    (cycleSpaceEquiv G P hconn hP hdegree x).1 p = x.1 e := by
  rw [cycleSpaceEquiv_apply]
  exact FiniteMultiGraph.expand_apply_of_mem_support _ _ (routes G P hconn hP hdegree) x.1 e p hp
end Erdos1016.ShortProof.MarkedCorridors
end
end
section
noncomputable section
namespace Erdos1016.ExactMaximumSupport.CubicReduction
open ShortProof.CycleCore
variable (G : PhysicalGraph)
theorem asMultigraph_toSimpleGraph : (asMultigraph G).toSimpleGraph = G.toSimpleGraph := by
  ext u v
  constructor
  · rintro ⟨_, e, h⟩
    exact ⟨e, one_ne_zero, h⟩
  · rintro ⟨e, he, h⟩
    refine ⟨?_, e, h⟩
    exact G.toSimpleGraph.ne_of_adj ⟨e, he, h⟩
theorem asMultigraph_cycleRank : (asMultigraph G).cycleRank = G.cycleRank :=
  (physicalMultigraphEquiv G).symm.finrank_eq
def cubicVertices : Finset G.Vertex := by
  classical
  exact Finset.univ.filter fun v => G.degree v = 3
theorem cubicVertices_nonempty (hconn : G.IsConnected)
    (hmin : ∀ v, 2 ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ 3)
    (hr : 2 ≤ G.cycleRank) : (cubicVertices G).Nonempty := by
  classical
  by_contra hn
  have htwo (v : G.Vertex) : G.degree v = 2 := by
    have hnot : G.degree v ≠ 3 := by
      intro hv
      apply hn
      exact ⟨v, by simp [cubicVertices, hv]⟩
    have hlo := hmin v
    have hhi := hmax v
    omega
  have hdegree (v : (asMultigraph G).Vertex) : (asMultigraph G).degree v = 2 := by
    change (asMultigraph G).selectedDegree (fun _ => 1) v = 2
    exact (asMultigraph_selectedDegree G (fun _ => 1) v).trans (htwo v)
  have hsum : 2 * G.vertexCount = 2 * G.edgeCount := by
    calc
      _ = ∑ _v : (asMultigraph G).Vertex, (2 : ℕ) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
          show Fintype.card (asMultigraph G).Vertex = G.vertexCount from Fintype.card_fin G.vertexCount,
          mul_comm]
      _ = ∑ v : (asMultigraph G).Vertex, (asMultigraph G).degree v := by simp [hdegree]
      _ = _ := (asMultigraph G).sum_degree
  have hc : (asMultigraph G).toSimpleGraph.Connected := by
    rw [asMultigraph_toSimpleGraph]
    exact hconn
  have heuler := (asMultigraph G).connected_euler hc
  rw [asMultigraph_cycleRank] at heuler
  change G.cycleRank + G.vertexCount = G.edgeCount + 1 at heuler
  omega
end Erdos1016.ExactMaximumSupport.CubicReduction
end
end
set_option maxHeartbeats 1000000 in
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.ShortProof.IncidencePaths
local instance decidableProposition (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : PhysicalGraph) (W : Finset G.Edge)
abbrev Incidence (v : G.Vertex) := {e : G.Edge // G.incident e v}
abbrev WitnessIncidence (v : G.Vertex) := {e : Incidence G v // e.1 ∈ W}
abbrev OtherIncidence (v : G.Vertex) := {e : Incidence G v // e.1 ∉ W}
def witnessCount (v : G.Vertex) : ℕ := Fintype.card (WitnessIncidence G W v)
def otherCount (v : G.Vertex) : ℕ := Fintype.card (OtherIncidence G W v)
def incidenceIndex (v : G.Vertex) :
    Incidence G v ≃ Fin (witnessCount G W v + otherCount G W v) := by
  exact (Equiv.sumCompl (fun e : Incidence G v => e.1 ∈ W)).symm |>.trans
    ((Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _)).trans finSumFinEquiv)
def pathSize (v : G.Vertex) : ℕ :=
  max 1 (witnessCount G W v + otherCount G W v)
abbrev Vertex := (v : G.Vertex) × Fin (pathSize G W v)
def contract (a : Vertex G W) : G.Vertex := a.1
def incidenceVertex (v : G.Vertex) (e : Incidence G v) : Vertex G W :=
  ⟨v, (incidenceIndex G W v e).castLE (Nat.le_max_right _ _)⟩
def source (e : G.Edge) : Vertex G W :=
  incidenceVertex G W (G.src e) ⟨e, Or.inl rfl⟩
def target (e : G.Edge) : Vertex G W :=
  incidenceVertex G W (G.dst e) ⟨e, Or.inr rfl⟩
@[simp] lemma contract_source (e : G.Edge) : contract G W (source G W e) = G.src e := rfl
@[simp] lemma contract_target (e : G.Edge) : contract G W (target G W e) = G.dst e := rfl
lemma vertex_ext {a b : Vertex G W} (hv : a.1 = b.1) (hi : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨v, i⟩
  rcases b with ⟨w, j⟩
  dsimp at hv hi
  subst w
  exact congrArg (Sigma.mk v) (Fin.ext hi)
lemma incidenceVertex_edge_injective {v w : G.Vertex}
    {e : Incidence G v} {f : Incidence G w}
    (h : incidenceVertex G W v e = incidenceVertex G W w f) : e.1 = f.1 := by
  have hv := congrArg Sigma.fst h
  change v = w at hv
  subst w
  have hi := congrArg (fun a : Vertex G W => a.2.val) h
  exact congrArg Subtype.val ((incidenceIndex G W v).injective (Fin.ext hi))
lemma source_ne_target (e : G.Edge) : source G W e ≠ target G W e := by
  intro h
  exact G.noLoops e (congrArg (contract G W) h)
def PathAdj (a b : Vertex G W) : Prop :=
  a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)
def EdgeAdj (a b : Vertex G W) : Prop :=
  ∃ e : G.Edge, (a = source G W e ∧ b = target G W e) ∨
    (a = target G W e ∧ b = source G W e)
def graph : SimpleGraph (Vertex G W) where
  Adj a b := PathAdj G W a b ∨ EdgeAdj G W a b
  symm := by
    constructor
    intro a b h
    rcases h with ⟨hv, hi | hi⟩ | ⟨e, h | h⟩
    · exact Or.inl ⟨hv.symm, Or.inr hi⟩
    · exact Or.inl ⟨hv.symm, Or.inl hi⟩
    · exact Or.inr ⟨e, Or.inr ⟨h.2, h.1⟩⟩
    · exact Or.inr ⟨e, Or.inl ⟨h.2, h.1⟩⟩
  loopless := by
    constructor
    intro a h
    rcases h with ⟨_, h | h⟩ | ⟨e, h | h⟩
    · omega
    · omega
    · exact source_ne_target G W e (h.1.symm.trans h.2)
    · exact source_ne_target G W e (h.2.symm.trans h.1)
lemma source_adj_target (e : G.Edge) : (graph G W).Adj (source G W e) (target G W e) :=
  Or.inr ⟨e, Or.inl ⟨rfl, rfl⟩⟩
lemma edgeAdj_contract_ne {a b : Vertex G W} (h : EdgeAdj G W a b) : a.1 ≠ b.1 := by
  obtain ⟨e, h | h⟩ := h
  · rcases h with ⟨rfl, rfl⟩
    exact G.noLoops e
  · rcases h with ⟨rfl, rfl⟩
    exact (G.noLoops e).symm
lemma edgeAdj_unique {a b c : Vertex G W}
    (hb : EdgeAdj G W a b) (hc : EdgeAdj G W a c) : b = c := by
  obtain ⟨e, hb | hb⟩ := hb <;> obtain ⟨f, hc | hc⟩ := hc
  · have hef : e = f := incidenceVertex_edge_injective G W (hb.1.symm.trans hc.1)
    subst f
    exact hb.2.trans hc.2.symm
  · have hef : e = f := incidenceVertex_edge_injective G W (hb.1.symm.trans hc.1)
    subst f
    exact False.elim (source_ne_target G W e (hb.1.symm.trans hc.1))
  · have hef : e = f := incidenceVertex_edge_injective G W (hb.1.symm.trans hc.1)
    subst f
    exact False.elim (source_ne_target G W e (hc.1.symm.trans hb.1))
  · have hef : e = f := incidenceVertex_edge_injective G W (hb.1.symm.trans hc.1)
    subst f
    exact hb.2.trans hc.2.symm
theorem degree_le_three (a : Vertex G W) : (graph G W).degree a ≤ 3 := by
  let code : (graph G W).neighborSet a → Fin 3 := fun b =>
    if a.1 = b.1.1 then (if b.1.2.val < a.2.val then 0 else 1) else 2
  have hc : Function.Injective code := by
    intro b c heq
    have hb := b.2
    have hc := c.2
    change PathAdj G W a b.1 ∨ EdgeAdj G W a b.1 at hb
    change PathAdj G W a c.1 ∨ EdgeAdj G W a c.1 at hc
    apply Subtype.ext
    by_cases hba : a.1 = b.1.1 <;> by_cases hca : a.1 = c.1.1
    · have hb' : PathAdj G W a b.1 := hb.resolve_right (fun h => edgeAdj_contract_ne G W h hba)
      have hc' : PathAdj G W a c.1 := hc.resolve_right (fun h => edgeAdj_contract_ne G W h hca)
      apply vertex_ext G W (hba.symm.trans hca)
      simp only [code, if_pos hba, if_pos hca] at heq
      have hs : (b.1.2.val < a.2.val ↔ c.1.2.val < a.2.val) := by
        by_cases hb : b.1.2.val < a.2.val <;> by_cases hc : c.1.2.val < a.2.val
        all_goals simp only [hb, hc, ↓reduceIte] at heq ⊢
        all_goals norm_num at heq
      rcases hb'.2 with hb' | hb' <;> rcases hc'.2 with hc' | hc' <;> omega
    · simp only [code, if_pos hba, if_neg hca] at heq
      split_ifs at heq <;> have := congrArg Fin.val heq <;> norm_num at this
    · simp only [code, if_neg hba, if_pos hca] at heq
      split_ifs at heq <;> have := congrArg Fin.val heq <;> norm_num at this
    · exact edgeAdj_unique G W (hb.resolve_left (fun h => hba h.1))
        (hc.resolve_left (fun h => hca h.1))
  have := Fintype.card_le_of_injective code hc
  simpa only [SimpleGraph.card_neighborSet_eq_degree, Fintype.card_fin] using this
def Marked (a : Vertex G W) : Prop := a.2.val < witnessCount G W a.1
abbrev MarkedVertex := {a : Vertex G W // Marked G W a}
def representative (v : G.Vertex) : Vertex G W :=
  ⟨v, ⟨0, lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩⟩
def rowHom (v : G.Vertex) : SimpleGraph.pathGraph (pathSize G W v) →g graph G W where
  toFun i := ⟨v, i⟩
  map_rel' h := Or.inl ⟨rfl, SimpleGraph.pathGraph_adj.mp h⟩
theorem row_reachable {a b : Vertex G W} (h : a.1 = b.1) : (graph G W).Reachable a b := by
  rcases a with ⟨v, i⟩
  rcases b with ⟨w, j⟩
  dsimp at h
  subst w
  exact (SimpleGraph.pathGraph_preconnected _ i j).map (rowHom G W v)
lemma adj_representatives {u v : G.Vertex} (h : G.toSimpleGraph.Adj u v) :
    (graph G W).Reachable (representative G W u) (representative G W v) := by
  obtain ⟨e, _, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩ := h
  · exact (row_reachable G W hs.symm).trans
      ((source_adj_target G W e).reachable.trans (row_reachable G W ht))
  · exact (row_reachable G W ht.symm).trans
      ((source_adj_target G W e).symm.reachable.trans (row_reachable G W hs))
lemma reachable_representatives {u v : G.Vertex} (h : G.toSimpleGraph.Reachable u v) :
    (graph G W).Reachable (representative G W u) (representative G W v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons h _ ih => exact (adj_representatives G W h).trans ih
theorem reachable_of_contract {a b : Vertex G W}
    (h : G.toSimpleGraph.Reachable (contract G W a) (contract G W b)) :
    (graph G W).Reachable a b :=
  (row_reachable G W (a := a) (b := representative G W a.1) rfl).trans
    ((reachable_representatives G W h).trans
      (row_reachable G W (a := representative G W b.1) (b := b) rfl))
theorem connected (h : G.IsConnected) : (graph G W).Connected where
  preconnected a b := reachable_of_contract G W (h.preconnected a.1 b.1)
  nonempty := h.nonempty.map (representative G W)
end Erdos1016.ShortProof.IncidencePaths
end
end
set_option maxHeartbeats 1000000 in
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.ShortProof.IncidencePaths
open BoundaryTrace
local instance incidenceNetworkDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : PhysicalGraph) (W : Finset G.Edge)
abbrev PathEdge := (v : G.Vertex) × Fin (pathSize G W v - 1)
abbrev Edge := PathEdge G W ⊕ G.Edge
def pathSource (e : PathEdge G W) : Vertex G W :=
  ⟨e.1, e.2.castLE (Nat.sub_le _ _)⟩
def pathTarget (e : PathEdge G W) : Vertex G W :=
  ⟨e.1, ⟨e.2.val + 1, by have h := e.2.isLt; omega⟩⟩
lemma pathSource_ne_target (e : PathEdge G W) : pathSource G W e ≠ pathTarget G W e := by
  intro h
  have := congrArg (fun a : Vertex G W => a.2.val) h
  change e.2.val = e.2.val + 1 at this
  omega
def network : Network (Vertex G W) (Edge G W) where
  src := Sum.elim (pathSource G W) (source G W)
  dst := Sum.elim (pathTarget G W) (target G W)
  noLoops := by
    intro e
    cases e with
    | inl e => exact pathSource_ne_target G W e
    | inr e => exact source_ne_target G W e
lemma pathSource_injective : Function.Injective (pathSource G W) := by
  rintro ⟨v, i⟩ ⟨w, j⟩ h
  have hv := congrArg Sigma.fst h
  change v = w at hv
  subst w
  have hi := congrArg (fun a : Vertex G W => a.2.val) h
  exact congrArg (Sigma.mk v) (Fin.ext hi)
lemma path_endpoints_not_reversed (e f : PathEdge G W) :
    ¬ (pathSource G W e = pathTarget G W f ∧ pathTarget G W e = pathSource G W f) := by
  rintro ⟨hs, ht⟩
  have hs' := congrArg (fun a : Vertex G W => a.2.val) hs
  have ht' := congrArg (fun a : Vertex G W => a.2.val) ht
  change e.2.val = f.2.val + 1 at hs'
  change e.2.val + 1 = f.2.val at ht'
  omega
theorem network_simple (e f : Edge G W)
    (h : (((network G W).src e = (network G W).src f ∧
      (network G W).dst e = (network G W).dst f) ∨
      ((network G W).src e = (network G W).dst f ∧
      (network G W).dst e = (network G W).src f))) : e = f := by
  cases e with
  | inl e =>
    cases f with
    | inl f =>
      rcases h with h | h
      · exact congrArg Sum.inl (pathSource_injective G W h.1)
      · exact False.elim (path_endpoints_not_reversed G W e f h)
    | inr f =>
      rcases h with h | h
      · have hs := congrArg Sigma.fst h.1
        have ht := congrArg Sigma.fst h.2
        exact False.elim (G.noLoops f (hs.symm.trans ht))
      · have hs := congrArg Sigma.fst h.1
        have ht := congrArg Sigma.fst h.2
        exact False.elim (G.noLoops f (ht.symm.trans hs))
  | inr e =>
    cases f with
    | inl f =>
      rcases h with h | h
      · have hs := congrArg Sigma.fst h.1
        have ht := congrArg Sigma.fst h.2
        exact False.elim (G.noLoops e (hs.trans ht.symm))
      · have hs := congrArg Sigma.fst h.1
        have ht := congrArg Sigma.fst h.2
        exact False.elim (G.noLoops e (hs.trans ht.symm))
    | inr f =>
      rcases h with h | h
      · exact congrArg Sum.inr (incidenceVertex_edge_injective G W h.1)
      · exact congrArg Sum.inr (incidenceVertex_edge_injective G W h.1)
theorem network_graph : (network G W).graph = graph G W := by
  ext a b
  constructor
  · rintro ⟨e, h | h⟩
    · cases e with
      | inl e =>
        rcases h with ⟨rfl, rfl⟩
        exact Or.inl ⟨rfl, Or.inl rfl⟩
      | inr e => exact Or.inr ⟨e, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
    · cases e with
      | inl e =>
        rcases h with ⟨rfl, rfl⟩
        exact Or.inl ⟨rfl, Or.inr rfl⟩
      | inr e => exact Or.inr ⟨e, Or.inr ⟨h.2.symm, h.1.symm⟩⟩
  · rintro (⟨hv, hi⟩ | ⟨e, h | h⟩)
    · rcases a with ⟨v, i⟩
      rcases b with ⟨w, j⟩
      dsimp at hv hi
      subst w
      rcases hi with hi | hi
      · have he : i.val < pathSize G W v - 1 := by have hj := j.isLt; omega
        refine ⟨Sum.inl ⟨v, ⟨i.val, he⟩⟩, Or.inl ⟨rfl, ?_⟩⟩
        exact vertex_ext G W rfl hi
      · have he : j.val < pathSize G W v - 1 := by have hi' := i.isLt; omega
        refine ⟨Sum.inl ⟨v, ⟨j.val, he⟩⟩, Or.inr ⟨rfl, ?_⟩⟩
        exact vertex_ext G W rfl hi
    · exact ⟨Sum.inr e, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
    · exact ⟨Sum.inr e, Or.inr ⟨h.2.symm, h.1.symm⟩⟩
def vertexLabels : Vertex G W ≃ Fin (Fintype.card (Vertex G W)) := Fintype.equivFin _
def edgeLabels : Edge G W ≃ Fin (Fintype.card (Edge G W)) := Fintype.equivFin _
def physical : PhysicalGraph where
  vertexCount := Fintype.card (Vertex G W)
  edgeCount := Fintype.card (Edge G W)
  src e := vertexLabels G W ((network G W).src ((edgeLabels G W).symm e))
  dst e := vertexLabels G W ((network G W).dst ((edgeLabels G W).symm e))
  noLoops e h := (network G W).noLoops _ ((vertexLabels G W).injective h)
  simple e f h := by
    apply (edgeLabels G W).symm.injective
    apply network_simple G W
    rcases h with h | h
    · exact Or.inl ⟨(vertexLabels G W).injective h.1, (vertexLabels G W).injective h.2⟩
    · exact Or.inr ⟨(vertexLabels G W).injective h.1, (vertexLabels G W).injective h.2⟩
def multigraph : FiniteMultiGraph where
  vertexCount := (physical G W).vertexCount
  edgeCount := (physical G W).edgeCount
  src := (physical G W).src
  dst := (physical G W).dst
end Erdos1016.ShortProof.IncidencePaths
end
end
set_option maxHeartbeats 1000000 in
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.ShortProof.IncidencePaths
open BoundaryTrace
local instance incidenceCycleDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : PhysicalGraph) (W : Finset G.Edge)
def pathNetwork : Network (Vertex G W) (PathEdge G W) where
  src := pathSource G W
  dst := pathTarget G W
  noLoops := pathSource_ne_target G W
def externalNetwork : Network (Vertex G W) G.Edge where
  src := source G W
  dst := target G W
  noLoops := source_ne_target G W
theorem boundary_parts (x : (network G W).Word) :
    (network G W).boundary x =
      (pathNetwork G W).boundary (fun e => x (Sum.inl e)) +
      (externalNetwork G W).boundary (fun e => x (Sum.inr e)) := by
  funext v
  simp only [Network.boundary_apply, network, pathNetwork, externalNetwork,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
  simp only [add_left_comm, add_comm, add_assoc]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> rfl
lemma original_boundary_push (x : G.Word) :
    G.boundary x = push G.src x + push G.dst x := by
  funext v
  simp only [PhysicalGraph.boundary, LinearMap.coe_mk, AddHom.coe_mk,
    push_apply, Pi.add_apply, Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro e _
  · by_cases h : G.src e = v <;> simp [h]
  · by_cases h : G.dst e = v <;> simp [h]
lemma push_contract_path_boundary (x : (pathNetwork G W).Word) :
    push (contract G W) ((pathNetwork G W).boundary x) = 0 := by
  rw [Network.boundary, LinearMap.add_apply, map_add, push_comp, push_comp]
  change push (fun e : PathEdge G W => e.1) x + push (fun e : PathEdge G W => e.1) x = 0
  exact word_add_self _
lemma push_contract_external_boundary (x : G.Word) :
    push (contract G W) ((externalNetwork G W).boundary x) = G.boundary x := by
  rw [Network.boundary, LinearMap.add_apply, map_add, push_comp, push_comp,
    original_boundary_push]
  rfl
theorem boundary_original_projection (x : (network G W).Word) :
    G.boundary (fun e => x (Sum.inr e)) = push (contract G W) ((network G W).boundary x) := by
  rw [boundary_parts, map_add, push_contract_path_boundary,
    push_contract_external_boundary, zero_add]
def projectCycles : (network G W).CycleSpace →ₗ[F₂] G.CycleSpace where
  toFun x := ⟨fun e => x.1 (Sum.inr e), by
    rw [LinearMap.mem_ker, boundary_original_projection]
    have hx : (network G W).boundary x.1 = 0 := x.2
    rw [hx, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def internalRowHom (v : G.Vertex) :
    SimpleGraph.pathGraph (pathSize G W v) →g (pathNetwork G W).graph where
  toFun i := ⟨v, i⟩
  map_rel' := by
    intro i j hij
    rcases SimpleGraph.pathGraph_adj.mp hij with h | h
    · have hi : i.val < pathSize G W v - 1 := by have hj := j.isLt; omega
      exact ⟨⟨v, ⟨i.val, hi⟩⟩, Or.inl ⟨rfl, vertex_ext G W rfl h⟩⟩
    · have hj : j.val < pathSize G W v - 1 := by have hi := i.isLt; omega
      exact ⟨⟨v, ⟨j.val, hj⟩⟩, Or.inr ⟨rfl, vertex_ext G W rfl h⟩⟩
lemma internal_row_reachable {a b : Vertex G W} (h : a.1 = b.1) :
    (pathNetwork G W).graph.Reachable a b := by
  rcases a with ⟨v, i⟩
  rcases b with ⟨w, j⟩
  dsimp at h
  subst w
  exact (SimpleGraph.pathGraph_preconnected _ i j).map (internalRowHom G W v)
lemma path_component_representative (a : Vertex G W) :
    (pathNetwork G W).component a =
      (pathNetwork G W).component (representative G W a.1) :=
  SimpleGraph.ConnectedComponent.sound (internal_row_reachable G W rfl)
lemma external_boundary_mem_range (x : G.CycleSpace) :
    (externalNetwork G W).boundary x.1 ∈ LinearMap.range (pathNetwork G W).boundary := by
  apply ((pathNetwork G W).mem_range_boundary_iff _).mpr
  let f : G.Vertex → (pathNetwork G W).Component :=
    fun v => (pathNetwork G W).component (representative G W v)
  have hs : (pathNetwork G W).component ∘ (externalNetwork G W).src = f ∘ G.src := by
    funext e
    exact path_component_representative G W (source G W e)
  have ht : (pathNetwork G W).component ∘ (externalNetwork G W).dst = f ∘ G.dst := by
    funext e
    exact path_component_representative G W (target G W e)
  change push (pathNetwork G W).component ((externalNetwork G W).boundary x.1) = 0
  rw [Network.boundary, LinearMap.add_apply, map_add, push_comp, push_comp, hs, ht,
    ← push_comp, ← push_comp, ← map_add, ← original_boundary_push]
  have hx : G.boundary x.1 = 0 := x.2
  rw [hx, map_zero]
theorem projectCycles_surjective : Function.Surjective (projectCycles G W) := by
  intro x
  obtain ⟨y, hy⟩ := external_boundary_mem_range G W x
  let z : (network G W).Word := Sum.elim y x.1
  have hz : (network G W).boundary z = 0 := by
    rw [boundary_parts]
    change (pathNetwork G W).boundary y + (externalNetwork G W).boundary x.1 = 0
    rw [hy, word_add_self]
  exact ⟨⟨z, hz⟩, rfl⟩
lemma path_prefix_boundary (x : (pathNetwork G W).Word) (e : PathEdge G W) :
    push (fun a : Vertex G W => decide (a.1 = e.1 ∧ a.2.val ≤ e.2.val))
      ((pathNetwork G W).boundary x) true = x e := by
  let f : Vertex G W → Bool := fun a => decide (a.1 = e.1 ∧ a.2.val ≤ e.2.val)
  change push f ((pathNetwork G W).boundary x) true = x e
  rw [Network.boundary, LinearMap.add_apply, map_add, push_comp, push_comp]
  simp only [Pi.add_apply, push_apply]
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single e]
  · simp [f, pathNetwork, pathSource, pathTarget]
  · intro k hk hke
    by_cases hv : k.1 = e.1
    · have hi : k.2.val ≠ e.2.val := by
        intro h
        apply hke
        rcases k with ⟨v, i⟩
        rcases e with ⟨w, j⟩
        dsimp at hv h
        subst w
        exact congrArg (Sigma.mk v) (Fin.ext h)
      by_cases hle : k.2.val ≤ e.2.val
      · have hle' : k.2.val + 1 ≤ e.2.val := by omega
        simp [f, pathNetwork, pathSource, pathTarget, hv, hle, hle', bit_add_self]
      · have hle' : ¬ k.2.val + 1 ≤ e.2.val := by omega
        simp [f, pathNetwork, pathSource, pathTarget, hv, hle, hle']
    · simp [f, pathNetwork, pathSource, pathTarget, hv]
  · simp
theorem internal_boundary_injective : Function.Injective (pathNetwork G W).boundary := by
  intro x y h
  funext e
  rw [← path_prefix_boundary G W x e, ← path_prefix_boundary G W y e, h]
theorem projectCycles_injective : Function.Injective (projectCycles G W) := by
  intro x y h
  have hext : (fun e => x.1 (Sum.inr e)) = (fun e => y.1 (Sum.inr e)) :=
    congrArg Subtype.val h
  have hx : (network G W).boundary x.1 = 0 := x.2
  have hy : (network G W).boundary y.1 = 0 := y.2
  rw [boundary_parts] at hx hy
  rw [hext] at hx
  have hint : (fun e => x.1 (Sum.inl e)) = (fun e => y.1 (Sum.inl e)) := by
    apply internal_boundary_injective G W
    exact add_right_cancel (hx.trans hy.symm)
  apply Subtype.ext
  funext e
  cases e with
  | inl e => exact congrFun hint e
  | inr e => exact congrFun hext e
def cycleSpaceEquiv : (network G W).CycleSpace ≃ₗ[F₂] G.CycleSpace :=
  LinearEquiv.ofBijective (projectCycles G W)
    ⟨projectCycles_injective G W, projectCycles_surjective G W⟩
@[simp] theorem cycleSpaceEquiv_original_edge (x : (network G W).CycleSpace) (e : G.Edge) :
    (cycleSpaceEquiv G W x).1 e = x.1 (Sum.inr e) := rfl
end Erdos1016.ShortProof.IncidencePaths
end
end
set_option maxHeartbeats 1000000 in
section
noncomputable section
namespace Erdos1016.ShortProof.IncidencePaths
open BoundaryTrace BoundaryDecay
local instance incidenceRealizationDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable (G : PhysicalGraph) (W : Finset G.Edge)
def realizationCycleEquiv : (network G W).CycleSpace ≃ₗ[F₂] (physical G W).CycleSpace where
  toEquiv := BoundaryDecay.physicalCycleEquiv (network G W) (network_simple G W)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] theorem realizationCycleEquiv_edge (x : (network G W).CycleSpace) (e : Edge G W) :
    (realizationCycleEquiv G W x).1 (edgeLabels G W e) = x.1 e := by
  change x.1 ((edgeLabels G W).symm (edgeLabels G W e)) = x.1 e
  rw [Equiv.symm_apply_apply]
@[simp] theorem realizationCycleEquiv_symm_edge (x : (physical G W).CycleSpace) (e : Edge G W) :
    ((realizationCycleEquiv G W).symm x).1 e = x.1 (edgeLabels G W e) := rfl
def physicalCycleSpaceEquiv : (physical G W).CycleSpace ≃ₗ[F₂] G.CycleSpace :=
  (realizationCycleEquiv G W).symm.trans (cycleSpaceEquiv G W)
@[simp] theorem physicalCycleSpaceEquiv_original_edge (x : (physical G W).CycleSpace) (e : G.Edge) :
    (physicalCycleSpaceEquiv G W x).1 e = x.1 (edgeLabels G W (Sum.inr e)) := rfl
def physicalMultigraphCycleEquiv : (physical G W).CycleSpace ≃ₗ[F₂] (multigraph G W).CycleSpace where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def multigraphCycleSpaceEquiv : (multigraph G W).CycleSpace ≃ₗ[F₂] G.CycleSpace :=
  (physicalMultigraphCycleEquiv G W).symm.trans (physicalCycleSpaceEquiv G W)
@[simp] theorem multigraphCycleSpaceEquiv_original_edge (x : (multigraph G W).CycleSpace) (e : G.Edge) :
    (multigraphCycleSpaceEquiv G W x).1 e = x.1 (edgeLabels G W (Sum.inr e)) := rfl
theorem physical_cycleRank : (physical G W).cycleRank = G.cycleRank :=
  (physicalCycleSpaceEquiv G W).finrank_eq
theorem physical_degree_le_three (v : (physical G W).Vertex) : (physical G W).degree v ≤ 3 := by
  obtain ⟨a, rfl⟩ := (vertexLabels G W).surjective v
  change (physicalize (network G W) (network_simple G W)).degree ((Fintype.equivFin (Vertex G W)) a) ≤ 3
  have hdeg := physical_degree_eq (network G W) (network_simple G W) a
  have hnet := networkDegree_eq_graph_degree (network G W) (network_simple G W) a
  rw [hdeg, hnet, network_graph]
  exact degree_le_three G W a
theorem physical_connected (h : G.IsConnected) : (physical G W).IsConnected := by
  have hn : (network G W).graph.Connected := by
    rw [network_graph]
    exact connected G W h
  have hp := ((physicalReindex (network G W) (network_simple G W)).connected_iff).mp hn
  rw [PhysicalGraph.traceNetwork_graph] at hp
  exact hp
def markedVertices : Finset (physical G W).Vertex :=
  Finset.univ.filter fun v => Marked G W ((vertexLabels G W).symm v)
@[simp] theorem vertexLabels_mem_marked (a : Vertex G W) :
    vertexLabels G W a ∈ markedVertices G W ↔ Marked G W a := by
  change vertexLabels G W a ∈ Finset.univ.filter (fun v => Marked G W ((vertexLabels G W).symm v)) ↔ Marked G W a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
end Erdos1016.ShortProof.IncidencePaths
end
end
section
noncomputable section
namespace Erdos1016.Direct
section Hub
theorem hub (G : PhysicalGraph) (E : Finset G.Edge) :
    ∃ (J : PhysicalGraph) (φ : J.CycleSpace ≃ₗ[F₂] space G E),
      J.IsConnected ∧ ∀ e ∈ E, ∃ q : J.Edge, ∀ z : J.CycleSpace, (φ z).val e = z.val q := by
  let H := G.restrictPhysical E
  refine ⟨H.connectByHub, H.hubCycleSpaceEquiv.symm.trans
    ((G.restrictPhysicalCycleEquiv E).trans (spaceEquiv G E).symm),
    H.connectByHub_connected, ?_⟩
  intro e he
  let f : H.Edge := (G.restrictedEdgeEquiv E).symm ⟨e, he⟩
  refine ⟨H.hubOldEdgeEmbedding f, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := H.hubCycleSpaceEquiv.surjective z
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  change G.extendWord E (G.restrictPhysicalWordEquiv E x.val) e =
    (H.liftHubCycleSpaceLinear x).val (H.hubOldEdgeEmbedding f)
  simp [PhysicalGraph.extendWord, he, PhysicalGraph.liftHubCycleSpaceLinear,
    PhysicalGraph.restrictPhysicalWordEquiv, f]
  exact (H.liftHubWord_edge x.val f).symm
end Hub
section Suppress
open ExactMaximumSupport.CubicReduction ShortProof.CycleCore ShortProof.MarkedCorridors
open Proof.CompressedRouteDecomposition
theorem suppress (G : PhysicalGraph) (hc : G.IsConnected) (hk : 2 ≤ G.cycleRank)
    (hd : ∀ v, 2 ≤ G.degree v ∧ G.degree v ≤ 3) :
    ∃ (J : FiniteMultiGraph) (φ : J.CycleSpace ≃ₗ[F₂] G.CycleSpace) (p : G.Edge → J.Edge),
      J.toSimpleGraph.Connected ∧ (∀ v, J.degree v = 3) ∧
      ∀ (z : J.CycleSpace) (e : G.Edge), (φ z).val e = z.val (p e) := by
  classical
  let P := cubicVertices G
  have hP : P.Nonempty := cubicVertices_nonempty G hc (fun v => (hd v).1) (fun v => (hd v).2) hk
  have hD (v : G.Vertex) (_ : v ∉ P) : G.degree v = 2 ∨ G.degree v = 3 := by
    have := hd v
    omega
  let J := graph G P hc hP hD
  have cover (e : G.Edge) : ∃ q : J.Edge, e ∈ (routes G P hc hP hD).support q :=
    (compressedCorridorDecomposition _ (partition_nonempty G P hc hP hD)
      (partition_endpoints G P hc hP hD)).physical_edge_coverage e
  choose p hp using cover
  refine ⟨J, (cycleSpaceEquiv G P hc hP hD).trans (physicalMultigraphEquiv G).symm,
    p, connected G P hc hP hD, ?_, fun z e => cycleSpaceEquiv_apply_of_mem G P hc hP hD z _ e (hp e)⟩
  intro v
  rw [degree_preserved]
  simpa only [Proof.PhysicalDegreeTwoCoreComponents.protectedOrBranch, P, cubicVertices,
    Finset.union_self, Finset.mem_filter, Finset.mem_univ, true_and] using
    vertexMap_retained G P hc hP hD v
end Suppress
section Reduce
open ShortProof ShortProof.CycleCore Nonbacktracking.FiniteTwoCore
private theorem prune (G : PhysicalGraph) (hc : G.IsConnected) (hk : 2 ≤ G.cycleRank)
    (hd : ∀ v, G.degree v ≤ 3) :
    ∃ (J : FiniteMultiGraph) (φ : J.CycleSpace ≃ₗ[F₂] G.CycleSpace) (p : G.Edge → J.Edge),
      J.toSimpleGraph.Connected ∧ (∀ v, J.degree v = 3) ∧
      ∀ e, (∀ z : J.CycleSpace, (φ z).val e = z.val (p e)) ∨
           (∀ z : J.CycleSpace, (φ z).val e = 0) := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : G.CycleSpace, x ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < G.cycleRank by omega)
  obtain ⟨a, ha⟩ := Function.ne_iff.mp (show x.val ≠ 0 from fun h => hx (Subtype.ext h))
  have hs := nonzero_edge_in_core G x a ha
  have hK := physical_connected G hc ⟨G.src a, hs.1⟩
  obtain ⟨J, f, q, hj, h3, hq⟩ := suppress (corePhysical G) hK
    (by rw [cycleRank_preserved]; exact hk)
    (fun v => ⟨maximalPhysicalCore_minDegree G v, maximalPhysicalCore_degree_le_three G hd v⟩)
  let p (e : G.Edge) := if he : G.src e ∈ core G ∧ G.dst e ∈ core G then
      q (edgeLabels G ⟨e, he⟩) else q (edgeLabels G ⟨a, hs⟩)
  refine ⟨J, f.trans (physicalCycleEquiv G).symm, p, hj, h3, fun e => ?_⟩
  by_cases he : G.src e ∈ core G ∧ G.dst e ∈ core G
  · left
    intro z
    have h := physicalCycleEquiv_edge G ((physicalCycleEquiv G).symm (f z))
      (edgeLabels G ⟨e, he⟩)
    rw [LinearEquiv.apply_symm_apply, hq] at h
    simpa only [p, dif_pos he, edgeBack, Equiv.symm_apply_apply, LinearEquiv.trans_apply] using h.symm
  · right
    intro z
    by_contra h
    exact he (nonzero_edge_in_core G _ e h)
theorem reduce (G : PhysicalGraph) (E : Finset G.Edge) (hk : 2 ≤ G.restrictedCycleRank E) :
    ∃ (J : FiniteMultiGraph) (φ : J.CycleSpace ≃ₗ[F₂] space G E) (p : G.Edge → J.Edge),
      J.toSimpleGraph.Connected ∧ (∀ v, J.degree v = 3) ∧
      ∀ e ∈ E, (∀ z : J.CycleSpace, (φ z).val e = z.val (p e)) ∨
                (∀ z : J.CycleSpace, (φ z).val e = 0) := by
  classical
  obtain ⟨H, f, hc, hf⟩ := hub G E
  have hr : H.cycleRank = G.restrictedCycleRank E := (f.trans (spaceEquiv G E)).finrank_eq
  obtain ⟨J, g, p, hj, h3, hp⟩ := prune (IncidencePaths.physical H ∅)
    (IncidencePaths.physical_connected H ∅ hc)
    (by rw [IncidencePaths.physical_cycleRank, hr]; exact hk)
    (IncidencePaths.physical_degree_le_three H ∅)
  haveI : Nonempty H.Edge := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < E.card by have := rank_le_card G E; omega)
    exact ⟨(hf e he).choose⟩
  choose! q hq using hf
  refine ⟨J, (g.trans (IncidencePaths.physicalCycleSpaceEquiv H ∅)).trans f,
    fun e => p (IncidencePaths.edgeLabels H ∅ (Sum.inr (q e))), hj, h3, fun e he => ?_⟩
  simp only [LinearEquiv.trans_apply, hq e he, IncidencePaths.physicalCycleSpaceEquiv_original_edge]
  exact hp _
end Reduce
end Erdos1016.Direct
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.ShortProof
open PhysicalGraph
def IsOutsideForest (G : PhysicalGraph) (E : Finset G.Edge)
    (q : G.OutsideWord E) : Prop :=
  (G.selectedGraph (G.extendOutsideWord E q)).IsAcyclic
def outsideForestProbability (G : PhysicalGraph) (E : Finset G.Edge) : ℝ := by
  classical
  exact ((Finset.univ.filter fun x : G.CycleSpace =>
    IsOutsideForest G E (G.outsideCycleProjection E x)).card : ℝ) /
      (2 : ℝ) ^ G.cycleRank
end Erdos1016.ShortProof
end
end
section
noncomputable section
namespace Erdos1016.Strong
section Transport
open Finset Direct ShortProof
private lemma project_forest {G : PhysicalGraph} {J : FiniteMultiGraph}
    (φ : J.CycleSpace ≃ₗ[F₂] G.CycleSpace) (p : G.Edge → J.Edge)
    (coord : ∀ e, (∀ z : J.CycleSpace, (φ z).val e = z.val (p e)) ∨
      (∀ z : J.CycleSpace, (φ z).val e = 0)) (W : Finset G.Edge) :
    outsideForestProbability G W ≤ J.regionForestProbability ((W.image p).image J.src)ᶜ := by
  classical
  have hr : J.cycleRank = G.cycleRank := φ.finrank_eq
  unfold outsideForestProbability FiniteMultiGraph.regionForestProbability
  rw [hr]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn φ.symm ?_ φ.symm.injective.injOn
  intro x hx
  obtain ⟨z, rfl⟩ := φ.surjective x
  have hf := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [LinearEquiv.symm_apply_apply, J.isForestWord_iff_no_even_support]
  intro seed hsub
  have zero : (φ seed).val = 0 := by
    apply Proof.CycleSpaceForestZero.word_eq_zero_of_boundary_zero_of_forest G _ (φ seed).property
    let target := G.extendOutsideWord W (G.outsideCycleProjection W (φ z))
    have sub (e : G.Edge) (he : (φ seed).val e ≠ 0) : target e ≠ 0 := by
      rcases coord e with h | h
      · rw [h] at he
        have hbit := hsub (p e) he
        have hi : p e ∈ J.internalEdges ((W.image p).image J.src)ᶜ := by
          by_contra hn
          exact hbit (if_neg hn)
        have hn : e ∉ W := fun hw => (mem_compl.mp (mem_filter.mp hi).2.1)
          (mem_image_of_mem _ (mem_image_of_mem _ hw))
        simpa only [target, PhysicalGraph.extendOutsideWord, dif_neg hn,
          PhysicalGraph.outsideCycleProjection_apply, h, FiniteMultiGraph.restrictEdges,
          if_pos hi] using hbit
      · exact (he (h _)).elim
    let inclusion : G.selectedGraph (φ seed).val →g G.selectedGraph target :=
      { toFun := id
        map_rel' := by
          rintro _ _ ⟨e, he, h⟩
          exact ⟨e, sub e he, h⟩ }
    intro v q hq
    exact hf (q.map inclusion)
      ((SimpleGraph.Walk.map_isCycle_iff_of_injective (fun _ _ h => h)).mpr hq)
  exact congrArg Subtype.val (φ.injective ((Subtype.ext zero : φ seed = 0).trans (map_zero φ).symm))

def MarkedBound : Prop :=
  ∀ (G : FiniteMultiGraph) (P : Finset G.Vertex) (s : ℕ),
    G.toSimpleGraph.Connected → (∀ v, G.degree v = 3) →
    26000 ≤ s → 2^(5*(s/2)) ≤ G.cycleRank →
    G.cycleRank < 2^(5*(s/2)+5) → P.card ≤ 2^(s/8 + 1) →
    G.regionForestProbability Pᶜ ≤ 1/2 + 1/(2:ℝ)^(s/8 + 1)

theorem forest (marked : MarkedBound)
    (G : PhysicalGraph) (W : Finset G.Edge) (s : ℕ) (hs : 26000 ≤ s)
    (hlo : 2^(5*(s/2)) ≤ G.cycleRank) (hhi : G.cycleRank < 2^(5*(s/2)+5))
    (hw : W.card ≤ 2^(s/8 + 1)) :
    outsideForestProbability G W ≤ 1/2+1/(2:ℝ)^(s/8 + 1) := by
  have eq : space G univ = G.CycleSpace := by
    ext x
    change G.boundary x = 0 ∧ (∀ e, e ∉ univ → x e = 0) ↔ G.boundary x = 0
    simp
  let f := LinearEquiv.ofEq _ _ eq
  have hr : G.restrictedCycleRank univ = G.cycleRank :=
    ((spaceEquiv G univ).symm.trans f).finrank_eq
  have hk : 2 ≤ G.restrictedCycleRank univ := by
    rw [hr]
    exact (Nat.lt_two_pow_self.trans_le hlo).le.trans' (by omega)
  obtain ⟨J, φ, p, hc, hd, hcoord⟩ := reduce G univ hk
  have hr' : J.cycleRank = G.cycleRank := (φ.trans f).finrank_eq
  apply (project_forest (φ.trans f) p (fun e => hcoord e (mem_univ _)) W).trans
  exact marked J _ s hc hd hs (hr' ▸ hlo) (hr' ▸ hhi) (card_image_le.trans (card_image_le.trans hw))
end Transport
end Erdos1016.Strong
end
end

open Erdos1016

open scoped Classical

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
theorem OMA.solution : OMA.R_erdos_1016_R2.H3 := by
  intro h
  have marked : Strong.MarkedBound := by
    intro G P s hc hd hs hlo hhi hp
    rw [forest_count]
    exact h G.vertexCount G.edgeCount G.src G.dst G.toSimpleGraph (fun _ _ => Iff.rfl)
      hc (fun v => (cubic_degree G v).symm.trans (hd v)) G.CycleSpace
      (fun _ => Iff.rfl) s hs hlo hhi P hp
  intro n m a b A hl he ha K hk
  let G : PhysicalGraph := ⟨n, m, a, b, hl, he⟩
  have eA : A = G.selectedGraph := by
    funext x
    ext u v
    exact ha x u v
  subst A
  have eK : K = G.CycleSpace := by
    ext x
    exact hk x
  subst K
  exact fun s hs hlo hhi W hw => Strong.forest marked G W s hs hlo hhi hw
