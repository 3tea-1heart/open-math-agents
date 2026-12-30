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
namespace Erdos1016.Extremal
open BoundaryDecay
open Filter
open scoped Topology
local instance elementaryDecidable (p : Prop) : Decidable p := Classical.propDecidable p
def IsPancyclic (G : PhysicalGraph) : Prop :=
  G.IsConnected ∧ 3 ≤ G.vertexCount ∧ G.IsPancyclic
theorem connected_rank_euler (G : PhysicalGraph) (hG : G.IsConnected) :
    G.cycleRank + G.vertexCount = G.edgeCount + 1 := by
  have hc : G.traceNetwork.graph.Connected := by
    rw [G.traceNetwork_graph]; exact hG
  have h := network_rank_euler G.traceNetwork
  rw [rank_traceNetwork, Fintype.card_fin, Fintype.card_fin,
    connected_component_card G.traceNetwork hc] at h
  exact h
end Erdos1016.Extremal
end
end
section
namespace Erdos1016.Extremal
def expTower : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 ^ expTower j
lemma succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  exact Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
lemma le_expTower (n : ℕ) : n ≤ expTower n := by
  induction n with
  | zero => simp [expTower]
  | succ n ih =>
      rw [expTower]
      have htpos : 0 < expTower n := by
        cases n with
        | zero => simp [expTower]
        | succ n => simp [expTower]
      calc
        n + 1 ≤ expTower n + 1 := Nat.succ_le_succ ih
        _ ≤ 2 ^ expTower n := succ_le_two_pow (expTower n)
lemma expTower_lt_succ (j : ℕ) : expTower j < expTower (j + 1) := by
  rw [expTower]
  exact Nat.lt_two_pow_self (n := expTower j)
theorem expTower_strictMono : StrictMono expTower :=
  strictMono_nat_of_lt_succ expTower_lt_succ
theorem exists_expTower_ge (n : ℕ) : ∃ j, n ≤ expTower j :=
  ⟨n, le_expTower n⟩
noncomputable def logStar (n : ℕ) : ℕ :=
  Nat.find (exists_expTower_ge n)
@[simp] theorem le_expTower_logStar (n : ℕ) : n ≤ expTower (logStar n) :=
  Nat.find_spec (exists_expTower_ge n)
theorem logStar_min_le {n j : ℕ} (h : n ≤ expTower j) : logStar n ≤ j :=
  Nat.find_min' (exists_expTower_ge n) h
@[simp] theorem logStar_one : logStar 1 = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hpos
  have hmin := logStar_min_le (n := 1) (j := 0) (by simp [expTower])
  omega
@[simp] theorem logStar_expTower (j : ℕ) : logStar (expTower j) = j := by
  apply le_antisymm
  · exact logStar_min_le (n := expTower j) (j := j) le_rfl
  · by_contra hlt
    have hlt' : logStar (expTower j) < j := by omega
    have hstrict := expTower_strictMono hlt'
    have hspec := le_expTower_logStar (expTower j)
    exact (not_lt_of_ge hspec) hstrict
end Erdos1016.Extremal
end
section
namespace Erdos1016.Problem1016
def HasCycleLength {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = ℓ
def IsPancyclic {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ ℓ : ℕ, 3 ≤ ℓ → ℓ ≤ Fintype.card V → HasCycleLength G ℓ
noncomputable def excess (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ := by
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  exact Fintype.card G.edgeSet - n
def candidateExcesses (n : ℕ) : Set ℕ :=
  {z | ∃ G : SimpleGraph (Fin n), IsPancyclic G ∧ excess n G = z}
noncomputable def h (n : ℕ) : ℕ := sInf (candidateExcesses n)
end Erdos1016.Problem1016
end
section
noncomputable section
namespace Erdos1016.Problem1016
open Erdos1016
local instance simpleGraphEdgeFintype {n : ℕ} (G : SimpleGraph (Fin n)) :
    Fintype G.edgeSet := Fintype.ofFinite _
private def edgeIndexEquiv {n : ℕ} (G : SimpleGraph (Fin n)) :
    Fin (Fintype.card G.edgeSet) ≃ G.edgeSet :=
  (Fintype.equivFin G.edgeSet).symm
def physicalOfSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) : PhysicalGraph where
  vertexCount := n
  edgeCount := Fintype.card G.edgeSet
  src e := (edgeIndexEquiv G e).val.out.1
  dst e := (edgeIndexEquiv G e).val.out.2
  noLoops e := by
    intro h
    have hd : Sym2.IsDiag ((edgeIndexEquiv G e).val) := by
      have hm : Sym2.IsDiag s((edgeIndexEquiv G e).val.out.1, (edgeIndexEquiv G e).val.out.2) :=
        Sym2.isDiag_iff_proj_eq.2 h
      exact (edgeIndexEquiv G e).val.out_eq ▸ hm
    exact G.not_isDiag_of_mem_edgeSet (edgeIndexEquiv G e).property hd
  simple e f h := by
    apply (edgeIndexEquiv G).injective
    apply Subtype.ext
    rw [← (edgeIndexEquiv G e).val.out_eq,
        ← (edgeIndexEquiv G f).val.out_eq]
    rcases h with h | h
    · exact Sym2.eq_iff.mpr (Or.inl ⟨h.1, h.2⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨h.1, h.2⟩)
@[simp] theorem physicalOfSimpleGraph_vertexCount {n : ℕ}
    (G : SimpleGraph (Fin n)) : (physicalOfSimpleGraph G).vertexCount = n := rfl
@[simp] theorem physicalOfSimpleGraph_edgeCount {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    (physicalOfSimpleGraph G).edgeCount = Fintype.card G.edgeSet := rfl
theorem physicalOfSimpleGraph_toSimpleGraph {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    (physicalOfSimpleGraph G).toSimpleGraph = G := by
  classical
  ext u v
  constructor
  · rintro ⟨e, _, h | h⟩
    · let a := edgeIndexEquiv G e
      have hadj : G.Adj a.val.out.1 a.val.out.2 := by
        have he : s(a.val.out.1, a.val.out.2) ∈ G.edgeSet := by
          simpa only [a.val.out_eq] using a.property
        exact G.mem_edgeSet.mp he
      change (edgeIndexEquiv G e).val.out.1 = u ∧
        (edgeIndexEquiv G e).val.out.2 = v at h
      rw [h.1, h.2] at hadj
      exact hadj
    · let a := edgeIndexEquiv G e
      have hadj : G.Adj a.val.out.1 a.val.out.2 := by
        have he : s(a.val.out.1, a.val.out.2) ∈ G.edgeSet := by
          simpa only [a.val.out_eq] using a.property
        exact G.mem_edgeSet.mp he
      change (edgeIndexEquiv G e).val.out.1 = v ∧
        (edgeIndexEquiv G e).val.out.2 = u at h
      rw [h.1, h.2] at hadj
      exact G.symm.symm _ _ hadj
  · intro huv
    let a : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
    let e := (edgeIndexEquiv G).symm a
    have hout : a.val.out.1 = u ∧ a.val.out.2 = v ∨
        a.val.out.1 = v ∧ a.val.out.2 = u := by
      have houtEq : s(a.val.out.1, a.val.out.2) = s(u, v) := a.val.out_eq
      exact Sym2.eq_iff.mp houtEq
    refine ⟨e, one_ne_zero, ?_⟩
    change ((edgeIndexEquiv G e).val.out.1 = u ∧
      (edgeIndexEquiv G e).val.out.2 = v) ∨
      ((edgeIndexEquiv G e).val.out.1 = v ∧
      (edgeIndexEquiv G e).val.out.2 = u)
    have he : edgeIndexEquiv G e = a := by simp [e]
    rw [he]
    rcases hout with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hv, hu⟩
theorem physicalOfSimpleGraph_connected {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) : (physicalOfSimpleGraph G).IsConnected := by
  change (physicalOfSimpleGraph G).toSimpleGraph.Connected
  rw [physicalOfSimpleGraph_toSimpleGraph]
  exact hG
theorem physicalOfSimpleGraph_rank_eq_excess_add_one {n : ℕ}
    (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hn : 3 ≤ n) (hPan : IsPancyclic G) :
    (physicalOfSimpleGraph G).cycleRank = excess n G + 1 := by
  have hEuler := Extremal.connected_rank_euler (physicalOfSimpleGraph G)
    (physicalOfSimpleGraph_connected G hG)
  have hcycle : HasCycleLength G n := by
    apply hPan n
    · exact hn
    · simp
  obtain ⟨v, p, hp, hlen⟩ := hcycle
  have hnEdges : n ≤ Fintype.card G.edgeSet := by
    have h := hp.isTrail.length_le_card_edgeFinset
    simpa [hlen, SimpleGraph.edgeFinset_card] using h
  have hEuler' : (physicalOfSimpleGraph G).cycleRank + n =
      Fintype.card G.edgeSet + 1 := by
    simpa [physicalOfSimpleGraph] using hEuler
  unfold excess
  change (physicalOfSimpleGraph G).cycleRank = Fintype.card G.edgeSet - n + 1
  omega
end Erdos1016.Problem1016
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
namespace Erdos1016.Problem1016
open Erdos1016
private def communityGraphToPhysicalGraphHom {n : ℕ}
    (G : SimpleGraph (Fin n)) : G →g (physicalOfSimpleGraph G).toSimpleGraph where
  toFun := id
  map_rel' := by
    intro u v huv
    rw [physicalOfSimpleGraph_toSimpleGraph]
    exact huv
private theorem communityGraphToPhysicalGraphHom_injective {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    Function.Injective (communityGraphToPhysicalGraphHom G) := by
  intro u v h
  exact h
private theorem physicalGraph_connected_of_community_pancyclic
    {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 3 ≤ n)
    (hpan : IsPancyclic G) : (physicalOfSimpleGraph G).IsConnected := by
  let H := physicalOfSimpleGraph G
  obtain ⟨v, p, hp, hlen⟩ := hpan n hn (by simp)
  let pH : H.toSimpleGraph.Walk v v := p.map (communityGraphToPhysicalGraphHom G)
  have hpH : pH.IsCycle := by
    apply (SimpleGraph.Walk.map_isCycle_iff_of_injective
      (communityGraphToPhysicalGraphHom_injective G)).2
    exact hp
  have hlenH : pH.length = n := by
    change (p.map (communityGraphToPhysicalGraphHom G)).length = n
    rw [SimpleGraph.Walk.length_map]
    exact hlen
  let C : H.CycleWord := Nonbacktracking.cycleWordOfWalk H pH hpH
  have hlenC : BoundaryDecay.Cycle.length C = n :=
    (Nonbacktracking.cycleWordOfWalk_length H pH hpH).trans hlenH
  have hcard : (H.usedVertices C.1).card = Fintype.card H.Vertex := by
    calc
      (H.usedVertices C.1).card = BoundaryDecay.Cycle.length C := by
        symm
        exact BoundaryDecay.Cycle.length_eq_vertices_card C
      _ = Fintype.card H.Vertex := by
        simpa [H, physicalOfSimpleGraph] using hlenC
  have hfull : H.usedVertices C.1 = Finset.univ :=
    (Finset.card_eq_iff_eq_univ _).mp hcard
  rcases C.2 with ⟨_, _, hselInd, _⟩
  have hsel : (H.selectedGraph C.1).Connected := by
    rw [hfull] at hselInd
    rw [Finset.coe_univ] at hselInd
    exact (SimpleGraph.induceUnivIso _).connected_iff.mp hselInd
  have hsub : H.selectedGraph C.1 ≤ H.toSimpleGraph := by
    intro a b hab
    obtain ⟨e, he, hab⟩ := hab
    refine ⟨e, one_ne_zero, hab⟩
  change H.toSimpleGraph.Connected
  exact SimpleGraph.Connected.mono hsub hsel
theorem final_isPancyclic_of_isPancyclic
    {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 3 ≤ n)
    (hpan : IsPancyclic G) : Extremal.IsPancyclic (physicalOfSimpleGraph G) := by
  let H := physicalOfSimpleGraph G
  have hcoverage : H.IsPancyclic := by
    change H.InitialCoverage H.vertexCount
    rw [physicalOfSimpleGraph_vertexCount]
    intro ℓ hℓ
    rcases Finset.mem_Icc.mp hℓ with ⟨hℓ3, hℓn⟩
    obtain ⟨v, p, hp, hlen⟩ := hpan ℓ hℓ3 (by simpa using hℓn)
    let pH : H.toSimpleGraph.Walk v v := p.map (communityGraphToPhysicalGraphHom G)
    have hpH : pH.IsCycle := by
      apply (SimpleGraph.Walk.map_isCycle_iff_of_injective
        (communityGraphToPhysicalGraphHom_injective G)).2
      exact hp
    have hlenH : pH.length = ℓ := by
      change (p.map (communityGraphToPhysicalGraphHom G)).length = ℓ
      rw [SimpleGraph.Walk.length_map]
      exact hlen
    let C : H.CycleWord := Nonbacktracking.cycleWordOfWalk H pH hpH
    have hlenC : BoundaryDecay.Cycle.length C = ℓ :=
      (Nonbacktracking.cycleWordOfWalk_length H pH hpH).trans hlenH
    change ℓ ∈ H.cycleLengths
    unfold PhysicalGraph.cycleLengths
    apply Finset.mem_image.mpr
    refine ⟨C, Finset.mem_univ C, ?_⟩
    simpa [BoundaryDecay.Cycle.length] using hlenC
  refine ⟨physicalGraph_connected_of_community_pancyclic G hn hpan, hn, ?_⟩
  simpa [H] using hcoverage
end Erdos1016.Problem1016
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
noncomputable section
namespace Erdos1016.PhysicalGraph
abbrev OutsideCycleSpace (G : PhysicalGraph) (E : Finset G.Edge) :=
  LinearMap.ker (G.outsideBoundary E)
def commonBoundaryMap (G : PhysicalGraph) (E : Finset G.Edge) :
    G.CycleSpace →ₗ[F₂] G.Demand :=
  (G.outsideBoundary E).comp (G.outsideCycleProjection E)
@[simp] theorem commonBoundaryMap_apply (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.CycleSpace) :
    G.commonBoundaryMap E x =
      G.outsideBoundary E (G.restrictOutsideWord E x.1) := rfl
abbrev RestrictedBoundaryFiber (G : PhysicalGraph) (E : Finset G.Edge)
    (t : G.Demand) :=
  {x : G.RestrictedWord E // G.restrictedBoundary E x = t}
abbrev OutsideBoundaryFiber (G : PhysicalGraph) (E : Finset G.Edge)
    (t : G.Demand) :=
  {x : G.OutsideWord E // G.outsideBoundary E x = t}
abbrev CommonBoundaryFiber (G : PhysicalGraph) (E : Finset G.Edge)
    (t : G.Demand) :=
  {x : G.CycleSpace // G.commonBoundaryMap E x = t}
end Erdos1016.PhysicalGraph
end
end
section
noncomputable section
namespace Erdos1016.Extremal
local instance (p : Prop) : Decidable p := Classical.propDecidable p
theorem selected_neighbor_ncard_le (G : PhysicalGraph) (x : G.Word) (v : G.Vertex) :
    ((G.selectedGraph x).neighborSet v).ncard ≤ G.selectedDegree x v := by
  let F : Finset G.Edge := Finset.univ.filter (fun e => x e ≠ 0 ∧ G.incident e v)
  have hex : ∀ w : (G.selectedGraph x).neighborSet v,
      ∃ e : G.Edge, x e ≠ 0 ∧
        ((G.src e = v ∧ G.dst e = w.1) ∨
         (G.src e = w.1 ∧ G.dst e = v)) := by
    intro w
    exact w.2
  choose edge hsel hends using hex
  have hmem (w : (G.selectedGraph x).neighborSet v) : edge w ∈ F := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hsel w, ?_⟩
    rcases hends w with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  let f : (G.selectedGraph x).neighborSet v → {e // e ∈ F} :=
    fun w => ⟨edge w, hmem w⟩
  have hf : Function.Injective f := by
    intro u w heq
    have he : edge u = edge w := congrArg Subtype.val heq
    have hu := hends u
    have hw := hends w
    rw [← he] at hw
    apply Subtype.ext
    rcases hu with hu | hu <;> rcases hw with hw | hw
    · exact hu.2.symm.trans hw.2
    · exact False.elim (G.noLoops (edge u) (hu.1.trans hw.2.symm))
    · exact False.elim (G.noLoops (edge u) (hw.1.trans hu.2.symm))
    · exact hu.1.symm.trans hw.1
  have hcard := Fintype.card_le_of_injective f hf
  change Nat.card ((G.selectedGraph x).neighborSet v) ≤ _
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, F,
    PhysicalGraph.selectedDegree] using hcard
theorem cycle_subgraph_closed {V : Type*} [Fintype V] (J : SimpleGraph V)
    (hdeg : ∀ v, (J.neighborSet v).ncard ≤ 2)
    {u : V} (p : J.Walk u u) (hp : p.IsCycle) :
    ∀ v ∈ p.toSubgraph.verts, ∀ w, J.Adj v w → p.toSubgraph.Adj v w := by
  intro v hv w hvw
  have hsupport : v ∈ p.support := (p.mem_verts_toSubgraph).1 hv
  have hcard := hp.ncard_neighborSet_toSubgraph_eq_two hsupport
  have hsub : p.toSubgraph.neighborSet v ⊆ J.neighborSet v := by
    intro a ha
    exact p.toSubgraph.adj_sub ha
  have heq : p.toSubgraph.neighborSet v = J.neighborSet v :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hcard]; exact hdeg v)
  change w ∈ p.toSubgraph.neighborSet v
  rw [heq]
  exact hvw
end Erdos1016.Extremal
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.Capacity
end Erdos1016.Capacity
end
end
section
noncomputable section
namespace Erdos1016.PhysicalGraph
open Erdos1016.Extremal
open Erdos1016.BoundaryDecay
private theorem boundaryZero_subword_eq_cycle (G : PhysicalGraph)
    (C : G.CycleWord) (y : G.Word)
    (hsub : ∀ e, y e ≠ 0 → C.1 e ≠ 0)
    (hzero : G.boundary y = 0) (hne : y ≠ 0) : y = C.1 := by
  classical
  let S := G.selectedGraph C.1
  let Y := G.selectedGraph y
  have husedSub : ∀ v, v ∈ G.usedVertices y → v ∈ G.usedVertices C.1 := by
    intro v hv
    rcases (mem_usedVertices y v).1 hv with ⟨e, he, hi⟩
    exact (mem_usedVertices C.1 v).2 ⟨e, hsub e he, hi⟩
  have hdegree_two : ∀ v, v ∈ G.usedVertices y → G.selectedDegree y v = 2 := by
    intro v hv
    have hpos : 0 < G.selectedDegree y v := by
      rcases (mem_usedVertices y v).1 hv with ⟨e, he, hi⟩
      unfold PhysicalGraph.selectedDegree
      apply Finset.card_pos.mpr
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hi⟩⟩
    have hle : G.selectedDegree y v ≤ G.selectedDegree C.1 v := by
      unfold PhysicalGraph.selectedDegree
      apply Finset.card_le_card
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨hsub e he.1, he.2⟩
    have hvC := husedSub v hv
    rw [C.2.2.2.2 v hvC] at hle
    have hzv := congrFun hzero v
    have hcast : (G.selectedDegree y v : F₂) = 0 := by
      rw [← Nonbacktracking.boundary_eq_selectedDegree_cast]
      exact hzv
    have hdiv : 2 ∣ G.selectedDegree y v :=
      (ZMod.natCast_eq_zero_iff (G.selectedDegree y v) 2).mp hcast
    omega
  have hneighbors : ∀ v, v ∈ G.usedVertices y →
      Y.neighborSet v = S.neighborSet v := by
    intro v hv
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (by toFinite_tac)
    · intro w hw
      rcases hw with ⟨e, he, h | h⟩
      · exact ⟨e, hsub e he, Or.inl h⟩
      · exact ⟨e, hsub e he, Or.inr h⟩
    · rw [← Nonbacktracking.selectedDegree_eq_neighbor_ncard G y v,
        hdegree_two v hv,
        ← Nonbacktracking.selectedDegree_eq_neighbor_ncard G C.1 v,
        C.2.2.2.2 v (husedSub v hv)]
  let K : S.Subgraph := (⊤ : S.Subgraph).induce (↑(G.usedVertices y) : Set G.Vertex)
  have hclosed : ∀ a ∈ K.verts, ∀ b, S.Adj a b → K.Adj a b := by
    intro a ha b hab
    have ha' : a ∈ G.usedVertices y := by simpa [K] using ha
    have hbS : b ∈ S.neighborSet a := hab
    have hbY : b ∈ Y.neighborSet a := by rw [hneighbors a ha']; exact hbS
    have habY : Y.Adj a b := hbY
    rcases habY with ⟨e, he, h | h⟩
    · have hb' := (mem_usedVertices y b).2 ⟨e, he, Or.inr h.2⟩
      change a ∈ G.usedVertices y ∧ b ∈ G.usedVertices y ∧ S.Adj a b
      exact ⟨ha', hb', hab⟩
    · have hb' := (mem_usedVertices y b).2 ⟨e, he, Or.inl h.1⟩
      change a ∈ G.usedVertices y ∧ b ∈ G.usedVertices y ∧ S.Adj a b
      exact ⟨ha', hb', hab⟩
  obtain ⟨u, hu⟩ := usedVertices_nonempty_of_ne_zero y hne
  let hincl : S.induce (↑(G.usedVertices C.1) : Set G.Vertex) →g S := {
    toFun := Subtype.val
    map_rel' := by intro a b hab; exact hab
  }
  have hall : ∀ v, v ∈ G.usedVertices C.1 → v ∈ G.usedVertices y := by
    intro v hv
    let uC : {w : G.Vertex // w ∈ (↑(G.usedVertices C.1) : Set G.Vertex)} :=
      ⟨u, husedSub u hu⟩
    let vC : {w : G.Vertex // w ∈ (↑(G.usedVertices C.1) : Set G.Vertex)} :=
      ⟨v, hv⟩
    have huincl : hincl uC = u := by change uC.1 = u; rfl
    have hvincl : hincl vC = v := by change vC.1 = v; rfl
    have hr0 := (C.2.2.2.1 uC vC).map hincl
    rw [huincl, hvincl] at hr0
    have hr : S.Reachable u v := hr0
    have huK : u ∈ K.verts := by simpa [K] using hu
    have hv' := hr.mem_subgraphVerts hclosed huK
    simpa [K] using hv'
  have hword : ∀ e, C.1 e ≠ 0 → y e ≠ 0 := by
    intro e he
    have hsrc : G.src e ∈ G.usedVertices y :=
      hall _ (src_mem_used_of_ne_zero C.1 e he)
    have hadj : S.Adj (G.src e) (G.dst e) := ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
    have hneigh : G.dst e ∈ Y.neighborSet (G.src e) := by
      rw [hneighbors (G.src e) hsrc]
      exact hadj
    rcases hneigh with ⟨f, hf, hend | hend⟩
    · have hfe := G.simple f e (Or.inl ⟨hend.1, hend.2⟩)
      simpa [hfe] using hf
    · have hfe := G.simple f e (Or.inr ⟨hend.1, hend.2⟩)
      simpa [hfe] using hf
  funext e
  by_cases hc : C.1 e = 0
  · have hy : y e = 0 := by
      by_cases hy0 : y e = 0
      · exact hy0
      · exact False.elim ((hsub e hy0) hc)
    rw [hy, hc]
  · have hy := hword e hc
    have hy1 : y e = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) (y e) hy
    have hc1 : C.1 e = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) (C.1 e) hc
    rw [hy1, hc1]
def outsideEdgeEquiv (G : PhysicalGraph) (E : Finset G.Edge) :
    G.OutsideEdge E ≃ G.RestrictedEdge Eᶜ where
  toFun e := ⟨e.1, Finset.mem_compl.mpr e.2⟩
  invFun e := ⟨e.1, Finset.mem_compl.mp e.2⟩
  left_inv e := by apply Subtype.ext; rfl
  right_inv e := by apply Subtype.ext; rfl
theorem restrictedCycle_isAcyclic (G : PhysicalGraph) (C : G.CycleWord)
    (E : Finset G.Edge)
    (hout : ∃ e, e ∉ E ∧ C.1 e ≠ 0) :
    (G.restrictedSelectedGraph E (G.restrictWord E C.1)).IsAcyclic := by
  classical
  let S := G.selectedGraph C.1
  let H := G.restrictedSelectedGraph E (G.restrictWord E C.1)
  have hdeg : ∀ v, (S.neighborSet v).ncard ≤ 2 := by
    intro v
    apply (selected_neighbor_ncard_le G C.1 v).trans
    by_cases hv : v ∈ G.usedVertices C.1
    · rw [C.2.2.2.2 v hv]
    · rw [selectedDegree_zero_of_not_used C.1 v hv]
      omega
  intro u p hp
  let hom : H →g S := {
    toFun := id
    map_rel' := by
      intro a b hab
      exact G.restrictedSelectedGraph_le_host E C.1 hab
  }
  let q : S.Walk u u := by simpa [hom] using p.map hom
  have hq : q.IsCycle :=
    (SimpleGraph.Walk.map_isCycle_iff_of_injective (by intro a b h; exact h)).2 hp
  have hclosed := cycle_subgraph_closed S hdeg q hq
  have hstart : u ∈ G.usedVertices C.1 := by
    have hpos : 0 < (q.toSubgraph.neighborSet u).ncard := by
      rw [hq.ncard_neighborSet_toSubgraph_eq_two q.start_mem_support]
      norm_num
    obtain ⟨v, hv⟩ := (Set.ncard_pos).1 hpos
    have huv : S.Adj u v := q.toSubgraph.adj_sub hv
    rcases huv with ⟨f, hf, h | h⟩
    · exact (mem_usedVertices C.1 u).2 ⟨f, hf, Or.inl h.1⟩
    · exact (mem_usedVertices C.1 u).2 ⟨f, hf, Or.inr h.2⟩
  have hall : ∀ v, v ∈ G.usedVertices C.1 → v ∈ q.toSubgraph.verts := by
    intro v hv
    let incl : S.induce (↑(G.usedVertices C.1) : Set G.Vertex) →g S := {
      toFun := Subtype.val
      map_rel' := by intro a b hab; exact hab
    }
    have hr : S.Reachable u v :=
      (C.2.2.2.1 ⟨u, hstart⟩ ⟨v, hv⟩).map incl
    exact hr.mem_subgraphVerts hclosed q.start_mem_verts_toSubgraph
  obtain ⟨e, heout, hex⟩ := hout
  have husrc : G.src e ∈ G.usedVertices C.1 :=
    src_mem_used_of_ne_zero C.1 e hex
  have hudst : G.dst e ∈ G.usedVertices C.1 :=
    dst_mem_used_of_ne_zero C.1 e hex
  have hsrc : G.src e ∈ q.toSubgraph.verts := hall _ husrc
  have houtAdj : S.Adj (G.src e) (G.dst e) := ⟨e, hex, Or.inl ⟨rfl, rfl⟩⟩
  have hqAdj : q.toSubgraph.Adj (G.src e) (G.dst e) :=
    hclosed (G.src e) hsrc (G.dst e) houtAdj
  have hmem : s(G.src e, G.dst e) ∈ q.edges :=
    (q.mem_edges_toSubgraph).1
      ((SimpleGraph.Subgraph.mem_edgeSet).2 hqAdj)
  have hedges : q.edges = p.edges := by
    change (p.map hom).edges = p.edges
    rw [SimpleGraph.Walk.edges_map]
    change List.map (Sym2.map id) p.edges = p.edges
    rw [Sym2.map_id]
    exact List.map_id _
  have hmem' : s(G.src e, G.dst e) ∈ p.edges := by rw [hedges] at hmem; exact hmem
  have hpAdj : p.toSubgraph.Adj (G.src e) (G.dst e) := by
    exact (SimpleGraph.Subgraph.mem_edgeSet).1
      ((p.mem_edges_toSubgraph).2 hmem')
  have hHAdj : H.Adj (G.src e) (G.dst e) := p.toSubgraph.adj_sub hpAdj
  rcases hHAdj with ⟨f, hf, hend | hend⟩
  · have hfe : f.1 = e := G.simple f.1 e (Or.inl ⟨hend.1, hend.2⟩)
    exact heout (hfe ▸ f.2)
  · have hfe : f.1 = e := G.simple f.1 e (Or.inr ⟨hend.1, hend.2⟩)
    exact heout (hfe ▸ f.2)
theorem restrictCycle_boundary_ne_zero (G : PhysicalGraph) (C : G.CycleWord)
    (E : Finset G.Edge)
    (hin : ∃ e, e ∈ E ∧ C.1 e ≠ 0)
    (hout : ∃ e, e ∉ E ∧ C.1 e ≠ 0) :
    G.restrictedBoundary E (G.restrictWord E C.1) ≠ 0 := by
  intro hzero
  let y := G.extendWord E (G.restrictWord E C.1)
  have hboundary : G.boundary y = 0 := by
    change G.boundary (G.extendWord E (G.restrictWord E C.1)) = 0
    rw [G.restrictedBoundary_eq_hostBoundary_extend]
    exact hzero
  have hsub : ∀ e, y e ≠ 0 → C.1 e ≠ 0 := by
    intro e hy
    by_cases he : e ∈ E
    · simpa [y, extendWord, restrictWord, he] using hy
    · simp [y, extendWord, he] at hy
  have hyne : y ≠ 0 := by
    intro hz
    obtain ⟨e, he, hx⟩ := hin
    have h := congrFun hz e
    exact hx (by simpa [y, extendWord, restrictWord, he] using h)
  have hyC := boundaryZero_subword_eq_cycle G C y hsub hboundary hyne
  obtain ⟨e, heout, hex⟩ := hout
  have hyzero : y e = 0 := by simp [y, extendWord, heout]
  have heq := congrFun hyC e
  rw [hyzero] at heq
  exact hex heq.symm
end Erdos1016.PhysicalGraph
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.ExactMaximumSupport.CubicReduction
theorem physical_even_subword_eq (G : PhysicalGraph) (C : G.CycleWord)
    (y : G.CycleSpace) (hy : y.1 ≠ 0)
    (hsub : ∀ e, y.1 e ≠ 0 → C.1 e ≠ 0) : y.1 = C.1 := by
  classical
  let E := G.edgeSupport y.1
  have hword : G.extendWord E (G.restrictWord E C.1) = y.1 := by
    funext e
    by_cases he : y.1 e = 0
    · simp [PhysicalGraph.extendWord, PhysicalGraph.restrictWord, E,
        PhysicalGraph.edgeSupport, he]
    · have hc := hsub e he
      have hy1 : y.1 e = 1 := (FiniteMultiGraph.f2_eq_zero_or_one (y.1 e)).resolve_left he
      have hc1 : C.1 e = 1 := (FiniteMultiGraph.f2_eq_zero_or_one (C.1 e)).resolve_left hc
      simp [PhysicalGraph.extendWord, PhysicalGraph.restrictWord, E,
        PhysicalGraph.edgeSupport, he, hy1, hc1]
  have hin : ∃ e, e ∈ E ∧ C.1 e ≠ 0 := by
    have he : ∃ e, y.1 e ≠ 0 := Function.ne_iff.mp hy
    obtain ⟨e, he⟩ := he
    exact ⟨e, by simp [E, PhysicalGraph.edgeSupport, he], hsub e he⟩
  have hall : ∀ e, C.1 e ≠ 0 → e ∈ E := by
    intro e he
    by_contra hout
    apply G.restrictCycle_boundary_ne_zero C E hin ⟨e, hout, he⟩
    rw [← G.restrictedBoundary_eq_hostBoundary_extend, hword]
    exact y.2
  funext e
  by_cases he : C.1 e = 0
  · have hy0 : y.1 e = 0 := by
      by_contra hy0
      exact hsub e hy0 he
    exact hy0.trans he.symm
  · have hy0 : y.1 e ≠ 0 := by
      simpa [E, PhysicalGraph.edgeSupport] using hall e he
    rw [(FiniteMultiGraph.f2_eq_zero_or_one (y.1 e)).resolve_left hy0,
      (FiniteMultiGraph.f2_eq_zero_or_one (C.1 e)).resolve_left he]
end Erdos1016.ExactMaximumSupport.CubicReduction
end
end
section
noncomputable section
namespace Erdos1016.Strong
section SquareBase
theorem cycle_eq (G : PhysicalGraph) {x y : G.CycleSpace} (hx : G.IsCycleWord x.1)
    (hy : y ≠ 0) (h : G.edgeSupport y.1 ⊆ G.edgeSupport x.1) : x = y := by
  apply Subtype.ext
  exact (ExactMaximumSupport.CubicReduction.physical_even_subword_eq G ⟨x.1, hx⟩ y
    (fun he => hy (Subtype.ext he)) fun e he => (Finset.mem_filter.mp
      (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))).2).symm
end SquareBase
section SquarePair
open Finset PhysicalGraph
private theorem square_odd (G : PhysicalGraph) (F x y : G.CycleSpace)
    (hF : F ≠ 0) (hf : G.wordLength F.1 = 4)
    (hx : G.IsCycleWord x.1) (hy : G.IsCycleWord y.1)
    (he : y + F = x) (hl : G.wordLength x.1 ≠ G.wordLength y.1) :
    ∑ e ∈ G.edgeSupport F.1, x.1 e = 1 := by
  let S := G.edgeSupport F.1
  have four : S.card = 4 := hf
  have hFF : F + F = 0 := Subtype.ext (BoundaryTrace.word_add_self F.1)
  have small (z : G.CycleSpace) (hz : G.IsCycleWord z.1) (hn : z ≠ F) :
      (S ∩ G.edgeSupport z.1).card < 4 := by
    rw [← four]
    apply card_lt_card
    exact ⟨inter_subset_left, fun h => hn (cycle_eq G hz hF (h.trans inter_subset_right))⟩
  have a := small x hx fun h => hy.1 (congrArg Subtype.val
    (add_right_cancel (show y + F = 0 + F by rw [he, h, zero_add])))
  have b := small y hy fun h => hx.1 (congrArg Subtype.val
    (show x = 0 by rw [← he, h, hFF]))
  have outside : G.edgeSupport x.1 \ S = G.edgeSupport y.1 \ S := by
    ext e
    by_cases h : e ∈ S
    · simp [h]
    have h0 : F.1 e = 0 := by simpa [S, edgeSupport] using h
    simp [← he, edgeSupport, h0]
  have inside : S \ G.edgeSupport x.1 = S ∩ G.edgeSupport y.1 := by
    ext e
    by_cases h : e ∈ S
    · have h1 := (FiniteMultiGraph.f2_eq_zero_or_one (F.1 e)).resolve_left (mem_filter.mp h).2
      rcases FiniteMultiGraph.f2_eq_zero_or_one (y.1 e) with h' | h' <;>
        simp [h, ← he, edgeSupport, h1, h', BoundaryTrace.bit_add_self]
    · simp [h]
  have hc := card_sdiff_add_card_inter S (G.edgeSupport x.1)
  rw [inside, four] at hc
  unfold wordLength at hl
  have hd := card_sdiff_add_card_inter (G.edgeSupport x.1) S
  rw [outside, inter_comm] at hd
  have hd' := card_sdiff_add_card_inter (G.edgeSupport y.1) S
  rw [inter_comm] at hd'
  change ∑ e ∈ S, x.1 e = 1
  have hsum : ∑ e ∈ S, x.1 e = ((S ∩ G.edgeSupport x.1).card : F₂) := by
    rw [← filter_mem_eq_inter, card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    rcases FiniteMultiGraph.f2_eq_zero_or_one (x.1 e) with h | h <;> simp [h, edgeSupport]
  rw [hsum]
  have : (S ∩ G.edgeSupport x.1).card = 1 ∨ (S ∩ G.edgeSupport x.1).card = 3 := by omega
  rcases this with h | h <;> rw [h] <;> decide
theorem squarePair (G : PhysicalGraph) (F : G.CycleSpace) (hF : G.IsCycleWord F.1)
    (hf : G.wordLength F.1 = 4) (X : Finset G.CycleSpace) (hX : ∀ x ∈ X, G.IsCycleWord x.1)
    (hi : Set.InjOn (fun x : G.CycleSpace => G.wordLength x.1) ↑X) :
    2 * (X ∩ X.image (fun x => x + F)).card ≤ 2 ^ G.cycleRank := by
  classical
  let Y := X ∩ X.image (fun x => x + F)
  have h0 : F ≠ 0 := fun h => hF.1 (congrArg Subtype.val h)
  have odd (x : G.CycleSpace) (hx : x ∈ Y) : ∑ e ∈ G.edgeSupport F.1, x.1 e = 1 := by
    obtain ⟨hx, hy⟩ := mem_inter.mp hx
    obtain ⟨y, hy, he⟩ := mem_image.mp hy
    exact square_odd G F x y h0 hf (hX x hx) (hX y hy) he fun h =>
      h0 (add_left_cancel (show y + F = y + 0 by rw [he, hi hx hy h, add_zero]))
  obtain h | ⟨z, hz⟩ := Y.eq_empty_or_nonempty
  · change 2 * Y.card ≤ _
    simp [h]
  have dis : Disjoint Y (Y.image fun x => x - z) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨y, hY, rfl⟩ := mem_image.mp hy
    have h := odd _ hx
    change ∑ e ∈ G.edgeSupport F.1, (y.1 e - z.1 e) = 1 at h
    rw [sum_sub_distrib, odd y hY, odd z hz, sub_self] at h
    exact zero_ne_one h
  have hc := card_le_univ (Y ∪ Y.image fun x => x - z)
  rw [card_union_of_disjoint dis, card_image_of_injective _ (fun _ _ h =>
    sub_left_inj.mp h), G.cycleSpace_card, ← two_mul] at hc
  exact hc
end SquarePair
section Square
open Finset PhysicalGraph
private theorem discarded (G : PhysicalGraph) (A F : G.CycleSpace)
    (hA : G.IsCycleWord A.1) (hF : G.IsCycleWord F.1)
    (ha : G.wordLength A.1 = 3) (hf : G.wordLength F.1 = 4) :
    ∃ D : Finset G.CycleSpace, 2 ^ G.cycleRank ≤ 64 * D.card + 128 ∧
      ∀ x ∈ D, ¬ G.IsCycleWord x.1 ∧ ¬ G.IsCycleWord (x + F).1 := by
  classical
  let E := G.edgeSupport A.1 ∪ G.edgeSupport F.1
  let f : G.CycleSpace →ₗ[F₂] G.RestrictedWord E :=
    ⟨⟨fun x => G.restrictWord E x.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let B := (univ : Finset (LinearMap.ker f)).erase 0
  let S := B.image (fun z => z.1 + A)
  have h0 (z : LinearMap.ker f) : f z.val = 0 := LinearMap.mem_ker.mp z.property
  have ho (e) (he : e ∉ E) : A.1 e = 0 ∧ F.1 e = 0 := by
    simpa [E, edgeSupport, not_or] using he
  have hFF : F + F = 0 := Subtype.ext (BoundaryTrace.word_add_self _)
  have hbad (z : LinearMap.ker f) (hz : z ∈ B) (v : G.CycleSpace)
      (hv : v ≠ 0) (hvo : ∀ e, e ∉ E → v.1 e = 0) : ¬ G.IsCycleWord (z.1 + v).1 := by
    intro hc
    have he : z.1 + v = z.1 := by
      apply cycle_eq G hc (fun h => (mem_erase.mp hz).1 (Subtype.ext h))
      intro e he
      have hn := (mem_filter.mp he).2
      have he' : e ∉ E := fun h => hn (congrFun (h0 z) ⟨e, h⟩)
      exact mem_filter.mpr ⟨mem_univ _, by change z.1.1 e + v.1 e ≠ 0; rwa [hvo _ he', add_zero]⟩
    exact hv (add_left_cancel (he.trans (add_zero z.1).symm))
  have hn : A + F ≠ 0 := by
    intro h
    have h' := add_right_cancel (h.trans hFF.symm)
    rw [h', hf] at ha
    contradiction
  have hs (x) (hx : x ∈ S) : ¬ G.IsCycleWord x.1 ∧ ¬ G.IsCycleWord (x + F).1 := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    rw [add_assoc]
    exact ⟨hbad z hz A (fun h => hA.1 (congrArg Subtype.val h)) (fun e he => (ho e he).1),
      hbad z hz (A + F) hn fun e he => by
        change A.1 e + F.1 e = 0
        rw [(ho e he).1, (ho e he).2, add_zero]⟩
  refine ⟨S ∪ S.image (fun x => x + F), ?_, ?_⟩
  · have hd : Disjoint S (S.image fun x => x + F) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨z, _, rfl⟩ := mem_image.mp hx
      obtain ⟨y, hy, h⟩ := mem_image.mp hy
      obtain ⟨z', _, rfl⟩ := mem_image.mp hy
      have he := congrArg f h
      simp only [map_add, h0, zero_add] at he
      have hzero := add_left_cancel (he.trans (add_zero (f A)).symm)
      have hext : G.extendWordLinear E (f F) = F.1 :=
        G.extend_restrict_of_outside_zero E F.1 (fun e he => (ho e he).2)
      rw [hzero, map_zero] at hext
      exact hF.1 hext.symm
    have hr := Fintype.card_le_of_injective (fun x : LinearMap.range f => x.1) Subtype.val_injective
    have hE : E.card ≤ 7 := by
      unfold wordLength at ha hf
      exact (card_union_le _ _).trans (by omega)
    have hcard : Fintype.card (G.RestrictedWord E) ≤ 128 := by
      simpa [RestrictedWord, RestrictedEdge, Fintype.card_fun, F₂] using
        (Nat.pow_le_pow_right (by decide : 0 < 2) hE)
    have hN : 2 ^ G.cycleRank ≤ 128 * Fintype.card (LinearMap.ker f) := by
      rw [← G.cycleSpace_card, BoundaryTrace.card_eq_card_range_mul_card_ker f,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Nat.mul_le_mul_right _ (hr.trans hcard)
    have hS : S.card = B.card :=
      card_image_of_injective _ (fun _ _ h => Subtype.ext (add_right_cancel h))
    have hB : B.card + 1 = Fintype.card (LinearMap.ker f) :=
      (card_erase_add_one (mem_univ _)).trans card_univ
    rw [card_union_of_disjoint hd, card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
    omega
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact hs x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [add_assoc, hFF, add_zero]
    exact (hs y hy).symm
theorem square (G : PhysicalGraph) (L : ℕ) (hc : G.InitialCoverage L) :
    128 * L ≤ 95 * 2 ^ G.cycleRank + 512 := by
  classical
  by_cases hL : 4 ≤ L
  · have hex : ∀ l ∈ Icc 3 L, ∃ x : G.CycleSpace, G.IsCycleWord x.1 ∧ G.wordLength x.1 = l := by
      intro l hl
      obtain ⟨c, _, h⟩ := mem_image.mp (hc hl)
      exact ⟨⟨c.1, c.2.2.1⟩, c.2, h⟩
    choose! c hcycle hlen using hex
    let X := (Icc 3 L).image c
    have hX (x) (hx : x ∈ X) : G.IsCycleWord x.1 := by
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
      exact hcycle l hl
    have hinj : Set.InjOn (fun x : G.CycleSpace => G.wordLength x.1) ↑X := by
      intro x hx y hy h
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hy
      exact congrArg c ((hlen l hl).symm.trans (h.trans (hlen m hm)))
    have hXcard : X.card = (Icc 3 L).card := by
      apply card_image_of_injOn
      intro l hl m hm h
      rw [← hlen l hl, h, hlen m hm]
    have h3 : 3 ∈ Icc 3 L := mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h4 : 4 ∈ Icc 3 L := mem_Icc.mpr ⟨by decide, hL⟩
    let F := c 4
    have hh := squarePair G F (hcycle 4 h4) (hlen 4 h4) X hX hinj
    obtain ⟨D, hd, hD⟩ := discarded G (c 3) F (hcycle 3 h3) (hcycle 4 h4) (hlen 3 h3) (hlen 4 h4)
    have hsub : X ∪ X.image (fun x => x + F) ⊆ Dᶜ := by
      intro x hx
      apply mem_compl.mpr
      intro h
      rcases mem_union.mp hx with hx | hx
      · exact (hD x h).1 (hX x hx)
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      apply (hD _ h).2
      rw [add_assoc, show F + F = 0 from Subtype.ext (BoundaryTrace.word_add_self _), add_zero]
      exact hX y hy
    have hcard := card_le_card hsub
    have ht := card_union_add_card_inter X (X.image fun x => x + F)
    rw [card_image_of_injective _ (fun _ _ h => add_right_cancel h)] at ht
    have hs := card_add_card_compl D
    rw [G.cycleSpace_card] at hs
    rw [Nat.card_Icc] at hXcard
    omega
  · omega
end Square
end Erdos1016.Strong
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
section
noncomputable section
namespace Erdos1016.ShortProof.RestrictedCycles
open Erdos1016.PhysicalGraph
private def extendRestrictedWordLinear (G : PhysicalGraph)
    (E F : Finset G.Edge) (hEF : E ⊆ F) :
    G.RestrictedWord E →ₗ[F₂] G.RestrictedWord F where
  toFun x e := if he : e.1 ∈ E then x ⟨e.1, he⟩ else 0
  map_add' x y := by
    funext e
    by_cases he : e.1 ∈ E <;> simp [he]
  map_smul' a x := by
    funext e
    by_cases he : e.1 ∈ E <;> simp [he]
theorem restrictedCycleRank_lt_of_new_cycle
    (G : PhysicalGraph) (E F : Finset G.Edge) (C : G.CycleWord)
    (hEF : E ⊆ F)
    (hcycle : G.edgeSupport C.1 ⊆ F)
    (hnew : ¬ G.edgeSupport C.1 ⊆ E) :
    G.restrictedCycleRank E < G.restrictedCycleRank F := by
  classical
  obtain ⟨e, heC, heE⟩ := Finset.not_subset.mp hnew
  have heF : e ∈ F := hcycle heC
  let f : G.RestrictedCycleSpace E →ₗ[F₂] G.RestrictedCycleSpace F :=
    LinearMap.codRestrict (G.RestrictedCycleSpace F)
      ((extendRestrictedWordLinear G E F hEF).comp
        (G.RestrictedCycleSpace E).subtype) (by
          intro x
          change G.restrictedBoundary F
              (extendRestrictedWordLinear G E F hEF x.1) = 0
          change G.boundary (G.extendWord F
              (extendRestrictedWordLinear G E F hEF x.1)) = 0
          have hword : G.extendWord F
                (extendRestrictedWordLinear G E F hEF x.1) =
              G.extendWord E x.1 := by
            funext q
            by_cases hq : q ∈ E
            · have hqF := hEF hq
              simp [extendWord, extendRestrictedWordLinear, hq, hqF]
            · by_cases hqF : q ∈ F
              · simp [extendWord, extendRestrictedWordLinear, hq, hqF]
              · simp [extendWord, extendRestrictedWordLinear, hq, hqF]
          rw [hword]
          change G.restrictedBoundary E x.1 = 0
          exact x.2)
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext q
    have hv : (f x).1 = (f y).1 :=
      congrArg (fun z : G.RestrictedCycleSpace F => (z.1 : G.RestrictedWord F)) hxy
    have heq := congrFun hv ⟨q.1, hEF q.2⟩
    simpa [f, extendRestrictedWordLinear] using heq
  let y : G.RestrictedCycleSpace F := by
    refine ⟨G.restrictWord F C.1, ?_⟩
    change G.boundary (G.extendWord F (G.restrictWord F C.1)) = 0
    have hzero : ∀ q, q ∉ F → C.1 q = 0 := by
      intro q hq
      by_contra hnot
      have hmem : q ∈ G.edgeSupport C.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      exact hq (hcycle hmem)
    rw [G.extend_restrict_of_outside_zero F C.1 hzero]
    exact C.2.2.1
  have hy : y ∉ Set.range f := by
    rintro ⟨x, hx⟩
    have hv := congrArg Subtype.val hx
    have heq := congrFun hv ⟨e, heF⟩
    simp [y, f, extendRestrictedWordLinear, restrictWord, heE] at heq
    have hnonzero : C.1 e ≠ 0 := by
      simpa [PhysicalGraph.edgeSupport] using heC
    exact hnonzero heq.symm
  have hcard := Fintype.card_lt_of_injective_of_notMem f hf hy
  have hcardE : Fintype.card (G.RestrictedCycleSpace E) =
      2 ^ G.restrictedCycleRank E := by
    simpa [F₂, restrictedCycleRank] using
      (Module.card_eq_pow_finrank (K := F₂) (V := G.RestrictedCycleSpace E))
  have hcardF : Fintype.card (G.RestrictedCycleSpace F) =
      2 ^ G.restrictedCycleRank F := by
    simpa [F₂, restrictedCycleRank] using
      (Module.card_eq_pow_finrank (K := F₂) (V := G.RestrictedCycleSpace F))
  rw [hcardE, hcardF] at hcard
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hcard
noncomputable def restrictCycleWord (G : PhysicalGraph) (E : Finset G.Edge)
    (C : G.CycleWord) : (G.restrictPhysical E).Word :=
  (G.restrictPhysicalWordEquiv E).symm (G.restrictWord E C.1)
private theorem restrictPhysical_src_symm (G : PhysicalGraph) (E : Finset G.Edge)
    (e : G.RestrictedEdge E) :
    (G.restrictPhysical E).src ((G.restrictedEdgeEquiv E).symm e) = G.src e.1 := by
  simp [restrictPhysical, restrictedEdgeEquiv]
private theorem restrictPhysical_dst_symm (G : PhysicalGraph) (E : Finset G.Edge)
    (e : G.RestrictedEdge E) :
    (G.restrictPhysical E).dst ((G.restrictedEdgeEquiv E).symm e) = G.dst e.1 := by
  simp [restrictPhysical, restrictedEdgeEquiv]
private theorem restrictedSelectedGraph_eq_of_cycle_support (G : PhysicalGraph)
    (E : Finset G.Edge) (C : G.CycleWord)
    (hE : G.edgeSupport C.1 ⊆ E) :
    G.restrictedSelectedGraph E (G.restrictWord E C.1) = G.selectedGraph C.1 := by
  ext u v
  constructor
  · rintro ⟨e, he, h | h⟩
    · exact ⟨e.1, by simpa [restrictWord] using he, Or.inl h⟩
    · exact ⟨e.1, by simpa [restrictWord] using he, Or.inr h⟩
  · rintro ⟨e, he, h | h⟩
    · have heE : e ∈ E := hE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      exact ⟨⟨e, heE⟩, by simpa [restrictWord] using he, Or.inl h⟩
    · have heE : e ∈ E := hE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      exact ⟨⟨e, heE⟩, by simpa [restrictWord] using he, Or.inr h⟩
private theorem restrictedSelectedDegree_eq_of_cycle_support (G : PhysicalGraph)
    (E : Finset G.Edge) (C : G.CycleWord)
    (hE : G.edgeSupport C.1 ⊆ E) (v : G.Vertex) :
    G.restrictedSelectedDegree E (G.restrictWord E C.1) v =
      G.selectedDegree C.1 v := by
  classical
  let A := {e : G.RestrictedEdge E //
    G.restrictWord E C.1 e ≠ 0 ∧ G.incident e.1 v}
  let B := {e : G.Edge // C.1 e ≠ 0 ∧ G.incident e v}
  let f : A ≃ B := {
    toFun := fun e => ⟨e.1.1, by
      constructor
      · simpa [restrictWord] using e.2.1
      · exact e.2.2⟩
    invFun := fun e => by
      have heE : e.1 ∈ E := hE
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.1⟩)
      exact ⟨⟨e.1, heE⟩, by
        constructor
        · simpa [restrictWord] using e.2.1
        · exact e.2.2⟩
    left_inv := by intro e; apply Subtype.ext; rfl
    right_inv := by intro e; apply Subtype.ext; rfl }
  have hcard := Fintype.card_congr f
  simpa [A, B, restrictedSelectedDegree, PhysicalGraph.selectedDegree,
    Fintype.card_coe, Fintype.card_subtype] using hcard
private theorem restrictCycle_selectedGraph_eq (G : PhysicalGraph)
    (E : Finset G.Edge) (C : G.CycleWord) :
    (G.restrictPhysical E).selectedGraph (restrictCycleWord G E C) =
      G.restrictedSelectedGraph E (G.restrictWord E C.1) := by
  ext u v
  constructor
  · rintro ⟨i, hi, h | h⟩
    · refine ⟨G.restrictedEdgeEquiv E i, ?_, ?_⟩
      · simpa [restrictCycleWord, restrictPhysicalWordEquiv,
          restrictedEdgeEquiv, restrictWord] using hi
      · exact Or.inl ⟨by simpa [restrictPhysical] using h.1,
          by simpa [restrictPhysical] using h.2⟩
    · refine ⟨G.restrictedEdgeEquiv E i, ?_, ?_⟩
      · simpa [restrictCycleWord, restrictPhysicalWordEquiv,
          restrictedEdgeEquiv, restrictWord] using hi
      · exact Or.inr ⟨by simpa [restrictPhysical] using h.1,
          by simpa [restrictPhysical] using h.2⟩
  · rintro ⟨e, he, h | h⟩
    · let i := (G.restrictedEdgeEquiv E).symm e
      refine ⟨i, ?_, ?_⟩
      · simpa [restrictCycleWord, restrictPhysicalWordEquiv,
          restrictedEdgeEquiv, restrictWord, i] using he
      · exact Or.inl ⟨by simpa [restrictPhysical, i] using h.1,
          by simpa [restrictPhysical, i] using h.2⟩
    · let i := (G.restrictedEdgeEquiv E).symm e
      refine ⟨i, ?_, ?_⟩
      · simpa [restrictCycleWord, restrictPhysicalWordEquiv,
          restrictedEdgeEquiv, restrictWord, i] using he
      · exact Or.inr ⟨by simpa [restrictPhysical, i] using h.1,
          by simpa [restrictPhysical, i] using h.2⟩
private theorem restrictCycle_selectedDegree_eq (G : PhysicalGraph)
    (E : Finset G.Edge) (C : G.CycleWord) (v : G.Vertex) :
    (G.restrictPhysical E).selectedDegree (restrictCycleWord G E C) v =
      G.restrictedSelectedDegree E (G.restrictWord E C.1) v := by
  classical
  let H := G.restrictPhysical E
  let x := restrictCycleWord G E C
  let A := {i : H.Edge // x i ≠ 0 ∧ H.incident i v}
  let B := {e : G.RestrictedEdge E // G.restrictWord E C.1 e ≠ 0 ∧ G.incident e.1 v}
  let f : A ≃ B := {
    toFun := fun i => ⟨G.restrictedEdgeEquiv E i.1, by
      constructor
      · simpa [x, restrictCycleWord, restrictPhysicalWordEquiv,
          restrictedEdgeEquiv, restrictWord] using i.2.1
      · rcases i.2.2 with h | h
        · exact Or.inl h
        · exact Or.inr h⟩
    invFun := fun e => ⟨(G.restrictedEdgeEquiv E).symm e.1, by
      constructor
      · simpa [x, restrictCycleWord, restrictPhysicalWordEquiv,
          restrictedEdgeEquiv, restrictWord] using e.2.1
      · rcases e.2.2 with h | h
        · exact Or.inl ((restrictPhysical_src_symm G E e.1).trans h)
        · exact Or.inr ((restrictPhysical_dst_symm G E e.1).trans h)⟩
    left_inv := by
      intro i
      apply Subtype.ext
      exact Equiv.symm_apply_apply (G.restrictedEdgeEquiv E) i.1
    right_inv := by
      intro e
      apply Subtype.ext
      exact Equiv.apply_symm_apply (G.restrictedEdgeEquiv E) e.1 }
  have hcard := Fintype.card_congr f
  have hA : (G.restrictPhysical E).selectedDegree (restrictCycleWord G E C) v = Fintype.card A := by
    change (Finset.univ.filter fun i : H.Edge => x i ≠ 0 ∧ H.incident i v).card = Fintype.card A
    rw [Fintype.card_subtype]
  have hB : G.restrictedSelectedDegree E (G.restrictWord E C.1) v = Fintype.card B := by
    change (Finset.univ.filter fun e : G.RestrictedEdge E => G.restrictWord E C.1 e ≠ 0 ∧ G.incident e.1 v).card = Fintype.card B
    rw [Fintype.card_subtype]
  exact hA.trans (hcard.trans hB.symm)
theorem restrictCycleWord_isCycle
    (G : PhysicalGraph) (E : Finset G.Edge) (C : G.CycleWord)
    (hE : G.edgeSupport C.1 ⊆ E) :
    ∃ D : (G.restrictPhysical E).CycleWord,
      D.1 = restrictCycleWord G E C := by
  classical
  let H := G.restrictPhysical E
  let x := restrictCycleWord G E C
  have hout : ∀ e, e ∉ E → C.1 e = 0 := by
    intro e he
    by_contra hn
    have hs : e ∈ G.edgeSupport C.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    exact he (hE hs)
  have hext := G.extend_restrict_of_outside_zero E C.1 hout
  have hxne : x ≠ 0 := by
    intro hx
    have hrestrict : G.restrictWord E C.1 = 0 := by
      have h := congrArg (G.restrictPhysicalWordEquiv E) hx
      simpa [x, restrictCycleWord] using h
    have hCzero : C.1 = 0 := by
      rw [← hext, hrestrict]
      funext e
      simp [extendWord]
    exact C.2.1 hCzero
  refine ⟨⟨x, ?_⟩, rfl⟩
  refine ⟨hxne, ?_, ?_, ?_⟩
  · change H.boundary x = 0
    rw [G.restrictPhysical_boundary E x]
    have hxrestrict : G.restrictPhysicalWordEquiv E x =
        G.restrictWord E C.1 := by
      simp [x, restrictCycleWord]
    rw [hxrestrict]
    change G.boundary (G.extendWord E (G.restrictWord E C.1)) = 0
    rw [hext]
    exact C.2.2.1
  · rw [restrictCycle_selectedGraph_eq]
    rw [restrictedSelectedGraph_eq_of_cycle_support G E C hE]
    have hused : H.usedVertices x = G.usedVertices C.1 := by
      ext v
      have hmem (K : PhysicalGraph) (w : K.Word) (u : K.Vertex) :
          u ∈ K.usedVertices w ↔ ∃ e, w e ≠ 0 ∧ (K.src e = u ∨ K.dst e = u) := by
        unfold PhysicalGraph.usedVertices PhysicalGraph.incident
        convert Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
      refine (hmem H x v).trans (Iff.trans ?_ (hmem G C.1 v).symm)
      constructor
      · rintro ⟨e, he, h | h⟩
        · refine ⟨(G.restrictedEdgeEquiv E e).1, ?_, Or.inl ?_⟩
          · simpa [x, restrictCycleWord, restrictPhysicalWordEquiv,
              restrictedEdgeEquiv, restrictWord] using he
          · exact h
        · refine ⟨(G.restrictedEdgeEquiv E e).1, ?_, Or.inr ?_⟩
          · simpa [x, restrictCycleWord, restrictPhysicalWordEquiv,
              restrictedEdgeEquiv, restrictWord] using he
          · exact h
      · rintro ⟨e, he, h | h⟩
        · have heE : e ∈ E := hE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
          refine ⟨(G.restrictedEdgeEquiv E).symm ⟨e, heE⟩, ?_, Or.inl ?_⟩
          · simpa [x, restrictCycleWord, restrictPhysicalWordEquiv,
              restrictedEdgeEquiv, restrictWord]
          · exact (restrictPhysical_src_symm G E ⟨e, heE⟩).trans h
        · have heE : e ∈ E := hE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
          refine ⟨(G.restrictedEdgeEquiv E).symm ⟨e, heE⟩, ?_, Or.inr ?_⟩
          · simpa [x, restrictCycleWord, restrictPhysicalWordEquiv,
              restrictedEdgeEquiv, restrictWord]
          · exact (restrictPhysical_dst_symm G E ⟨e, heE⟩).trans h
    rw [hused]
    exact C.2.2.2.1
  · intro v hv
    have hused : H.usedVertices x = G.usedVertices C.1 := by
      ext u
      have hmem (K : PhysicalGraph) (w : K.Word) (z : K.Vertex) :
          z ∈ K.usedVertices w ↔ ∃ e, w e ≠ 0 ∧ (K.src e = z ∨ K.dst e = z) := by
        unfold PhysicalGraph.usedVertices PhysicalGraph.incident
        convert Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
      refine (hmem H x u).trans (Iff.trans ?_ (hmem G C.1 u).symm)
      constructor
      · rintro ⟨e, he, h | h⟩
        · refine ⟨(G.restrictedEdgeEquiv E e).1, ?_, Or.inl ?_⟩
          · simpa [x, restrictCycleWord, restrictPhysicalWordEquiv,
              restrictedEdgeEquiv, restrictWord] using he
          · exact h
        · refine ⟨(G.restrictedEdgeEquiv E e).1, ?_, Or.inr ?_⟩
          · simpa [x, restrictCycleWord, restrictPhysicalWordEquiv,
              restrictedEdgeEquiv, restrictWord] using he
          · exact h
      · rintro ⟨e, he, h | h⟩
        · have heE : e ∈ E := hE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
          refine ⟨(G.restrictedEdgeEquiv E).symm ⟨e, heE⟩, ?_, Or.inl ?_⟩
          · simpa [x, restrictCycleWord, restrictPhysicalWordEquiv,
              restrictedEdgeEquiv, restrictWord]
          · exact (restrictPhysical_src_symm G E ⟨e, heE⟩).trans h
        · have heE : e ∈ E := hE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
          refine ⟨(G.restrictedEdgeEquiv E).symm ⟨e, heE⟩, ?_, Or.inr ?_⟩
          · simpa [x, restrictCycleWord, restrictPhysicalWordEquiv,
              restrictedEdgeEquiv, restrictWord]
          · exact (restrictPhysical_dst_symm G E ⟨e, heE⟩).trans h
    have hv' : v ∈ G.usedVertices C.1 := by
      rw [← hused]
      exact hv
    exact (restrictCycle_selectedDegree_eq G E C v).trans
      ((restrictedSelectedDegree_eq_of_cycle_support G E C hE v).trans (C.2.2.2.2 v hv'))
theorem restrictCycleWord_length
    (G : PhysicalGraph) (E : Finset G.Edge) (C : G.CycleWord)
    (hE : G.edgeSupport C.1 ⊆ E) :
    (G.restrictPhysical E).wordLength (restrictCycleWord G E C) = G.wordLength C.1 := by
  have h := G.restrictPhysical_wordLength E (restrictCycleWord G E C)
  rw [h]
  have hpart := G.wordLength_partition E C.1
  have hout : G.outsideWordLength E (G.restrictOutsideWord E C.1) = 0 := by
    unfold outsideWordLength
    apply Finset.card_eq_zero.mpr
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hn
      have hs : e.1 ∈ G.edgeSupport C.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [restrictOutsideWord] using hn⟩
      exact False.elim (e.2 (hE hs))
    · intro hn
      simpa using hn
  have hrestricted : G.restrictedWordLength E (G.restrictWord E C.1) = G.wordLength C.1 := by
    rw [hpart, hout, Nat.add_zero]
  simpa [restrictCycleWord] using hrestricted
end Erdos1016.ShortProof.RestrictedCycles
end
end
section
noncomputable section
open scoped BigOperators
namespace Erdos1016.ShortProof
open PhysicalGraph RestrictedCycles
def SupportedPrefix (G : PhysicalGraph) (E : Finset G.Edge) (k : ℕ) : Prop :=
  ∀ ℓ, 3 ≤ ℓ → ℓ ≤ k →
    ∃ C : G.CycleWord, G.wordLength C.1 = ℓ ∧ G.edgeSupport C.1 ⊆ E
lemma initialCoverage_of_prefix (G : PhysicalGraph) (E : Finset G.Edge) (k : ℕ)
    (h : SupportedPrefix G E k) : (G.restrictPhysical E).InitialCoverage k := by
  intro ℓ hℓ
  obtain ⟨C, hlen, hsupp⟩ := h ℓ (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2
  obtain ⟨D, hD⟩ := restrictCycleWord_isCycle G E C hsupp
  apply Finset.mem_image.mpr
  refine ⟨D, Finset.mem_univ _, ?_⟩
  change (G.restrictPhysical E).wordLength D.1 = ℓ
  rw [hD, restrictCycleWord_length G E C hsupp, hlen]
lemma empty_restricted_rank (G : PhysicalGraph) : G.restrictedCycleRank ∅ = 0 := by
  haveI : Subsingleton (G.RestrictedWord ∅) := inferInstance
  haveI : Subsingleton (G.RestrictedCycleSpace ∅) := inferInstance
  exact Module.finrank_zero_of_subsingleton
end Erdos1016.ShortProof
end
end
section
namespace Erdos1016.Problem1016
open SimpleGraph
end Erdos1016.Problem1016
end
section
noncomputable section
namespace Erdos1016.Direct
section Trace
open ShortProof Extremal
structure Trace (G : PhysicalGraph) (n : ℕ) where
  f : ℕ
  H : ℕ → Finset G.Edge
  start : H 0 = ∅
  mono : Monotone H
  step : ∀ t, t < f →
    (t < G.restrictedCycleRank (H t) ∧ H (t + 1) = H t) ∨
    (G.restrictedCycleRank (H t) = t ∧ ∃ C : G.CycleWord,
      H (t + 1) = H t ∪ G.edgeSupport C.1 ∧
      SupportedPrefix G (H t) (G.wordLength C.1 - 1))
  final : n ≤ (H f).card
  bound : f ≤ G.cycleRank
variable {G : PhysicalGraph} {n : ℕ}
def Trace.M (T : Trace G n) (t : ℕ) := (T.H t).card + 1
def Trace.q (T : Trace G n) (t : ℕ) : ℝ := T.M t / (2 : ℝ) ^ t
def threshold (j : ℕ) := expTower j / 8
def eps (j : ℕ) : ℝ := 1 / 2 ^ (j + 3)
end Trace
section Triangle
open Finset PhysicalGraph
theorem triangle (G : PhysicalGraph) (L : ℕ) (hc : G.InitialCoverage L) :
    8 * L ≤ 7 * 2 ^ G.cycleRank + 16 := by
  classical
  by_cases hL : 3 ≤ L
  · obtain ⟨C, _, hC⟩ := mem_image.mp (hc (mem_Icc.mpr ⟨le_rfl, hL⟩))
    let E := G.edgeSupport C.1
    have hE : E.card = 3 := hC
    let T : G.CycleSpace := ⟨C.1, C.2.2.1⟩
    let f : G.CycleSpace →ₗ[F₂] G.RestrictedWord E :=
      ⟨⟨fun x => G.restrictWord E x.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let S := univ.image fun z : LinearMap.ker f => T + z.1
    have large : 2 ^ G.cycleRank ≤ 8 * S.card := by
      have hr := Fintype.card_le_of_injective
        (fun x : LinearMap.range f => x.1) Subtype.val_injective
      have hcard : Fintype.card (G.RestrictedWord E) = 8 := by
        simp [RestrictedWord, RestrictedEdge, Fintype.card_fun, F₂, hE]
      dsimp [S]
      rw [← G.cycleSpace_card, BoundaryTrace.card_eq_card_range_mul_card_ker f,
        card_image_of_injective _ (fun _ _ h => Subtype.ext (add_left_cancel h)),
        card_univ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Nat.mul_le_mul_right _ (hr.trans_eq hcard)
    have fixed (x : G.CycleSpace) (hx : x ∈ S) : G.extendWord E (f x) = C.1 := by
      obtain ⟨z, _, rfl⟩ := mem_image.mp hx
      rw [map_add, LinearMap.mem_ker.mp z.2, add_zero]
      exact G.extend_restrict_of_outside_zero E C.1 (by simp [E, edgeSupport])
    have sub : insert 0 (Icc 4 L) ⊆ Sᶜ.image (fun x => G.wordLength x.1) := by
      intro ℓ hℓ
      rcases mem_insert.mp hℓ with rfl | hℓ
      · refine mem_image.mpr ⟨0, mem_compl.mpr (fun h => C.2.1 ?_), ?_⟩
        · rw [← fixed 0 h, map_zero]
          exact map_zero (G.extendWordLinear E)
        · simp [wordLength, edgeSupport]
      obtain ⟨hl, hu⟩ := mem_Icc.mp hℓ
      obtain ⟨D, _, hD⟩ := mem_image.mp (hc (mem_Icc.mpr ⟨by omega, hu⟩))
      refine mem_image.mpr ⟨⟨D.1, D.2.2.1⟩, mem_compl.mpr (fun h => ?_), hD⟩
      have he : G.extendWord E (G.restrictWord E D.1) = C.1 := fixed _ h
      obtain ⟨e, hem⟩ := card_pos.mp (show 0 < E.card by omega)
      have hn : D.1 e ≠ 0 := by
        have ht : C.1 e ≠ 0 := (mem_filter.mp hem).2
        rw [← he] at ht
        simpa [extendWord, restrictWord, hem] using ht
      have hd : ¬G.edgeSupport D.1 ⊆ E := by
        intro hs
        have : ℓ ≤ 3 := hD ▸ hE ▸ card_le_card hs
        omega
      obtain ⟨d, hd, hde⟩ := not_subset.mp hd
      apply G.restrictCycle_boundary_ne_zero D E ⟨e, hem, hn⟩ ⟨d, hde, (mem_filter.mp hd).2⟩
      rw [← G.restrictedBoundary_eq_hostBoundary_extend, he, C.2.2.1]
    have h := (card_le_card sub).trans card_image_le
    rw [card_insert_of_notMem (by simp), Nat.card_Icc] at h
    have hs := card_add_card_compl S
    rw [G.cycleSpace_card] at hs
    omega
  · omega
end Triangle
section Greedy
open ShortProof
theorem greedy (G : PhysicalGraph) (n : ℕ) (hn : 3 ≤ n) (h : G.InitialCoverage n) :
    Nonempty (Trace G n) := by
  classical
  have advance (t : ℕ) (E : Finset G.Edge) :
      ∃ F, E ⊆ F ∧ (¬ SupportedPrefix G E n → t ≤ G.restrictedCycleRank E →
        t + 1 ≤ G.restrictedCycleRank F ∧
        ((t < G.restrictedCycleRank E ∧ F = E) ∨
          (G.restrictedCycleRank E = t ∧ ∃ C : G.CycleWord,
            F = E ∪ G.edgeSupport C.1 ∧ SupportedPrefix G E (G.wordLength C.1 - 1)))) := by
    by_cases hs : ¬ SupportedPrefix G E n ∧ G.restrictedCycleRank E = t
    · let miss (k : ℕ) := 3 ≤ k ∧ k ≤ n ∧
        ¬ ∃ C : G.CycleWord, G.wordLength C.1 = k ∧ G.edgeSupport C.1 ⊆ E
      have hex : ∃ k, miss k := by
        by_contra hall
        apply hs.1
        intro k h3 hle
        by_contra hno
        exact hall ⟨k, h3, hle, hno⟩
      have hk : miss (Nat.find hex) := Nat.find_spec hex
      obtain ⟨C, _, hl⟩ := Finset.mem_image.mp (h (Finset.mem_Icc.mpr ⟨hk.1, hk.2.1⟩))
      have hr := RestrictedCycles.restrictedCycleRank_lt_of_new_cycle G E
        (E ∪ G.edgeSupport C.1) C Finset.subset_union_left Finset.subset_union_right
        (fun hsub => hk.2.2 ⟨C, hl, hsub⟩)
      rw [hs.2] at hr
      refine ⟨_, Finset.subset_union_left, fun _ _ => ⟨hr, Or.inr ⟨hs.2, C, rfl, ?_⟩⟩⟩
      change G.wordLength C.1 = Nat.find hex at hl
      intro k h3 hlt
      have hk' : k < Nat.find hex := by omega
      by_contra habs
      exact Nat.find_min hex hk' ⟨h3, hk'.le.trans hk.2.1, habs⟩
    · refine ⟨E, Finset.Subset.refl E, fun hE ht => ?_⟩
      have hlt := lt_of_le_of_ne ht (fun he => hs ⟨hE, he.symm⟩)
      exact ⟨hlt, Or.inl ⟨hlt, rfl⟩⟩
  choose advanceAt hnext using advance
  let H : ℕ → Finset G.Edge := Nat.rec ∅ advanceAt
  have stop : ∃ t, SupportedPrefix G (H t) n ∨ G.restrictedCycleRank (H t) < t :=
    ⟨G.cycleRank + 1, Or.inr (Nat.lt_succ_of_le (G.restrictedCycleRank_le _))⟩
  have step (t) (ht : t < Nat.find stop) :=
    (hnext t (H t)).2 (fun h => Nat.find_min stop ht (.inl h))
      (le_of_not_gt (fun h => Nat.find_min stop ht (.inr h)))
  have hf : Nat.find stop ≤ G.restrictedCycleRank (H (Nat.find stop)) := by
    cases he : Nat.find stop with
    | zero => exact Nat.zero_le _
    | succ t => exact (step t (by omega)).1
  have hp := (Nat.find_spec stop).resolve_right (not_lt_of_ge hf)
  obtain ⟨C, hlen, hsub⟩ := hp n hn le_rfl
  have hcard : G.wordLength C.1 ≤ (H (Nat.find stop)).card := Finset.card_le_card hsub
  rw [hlen] at hcard
  exact ⟨⟨Nat.find stop, H, rfl, monotone_nat_of_le_succ (fun t => (hnext t (H t)).1),
    fun t ht => (step t ht).2, hcard,
    hf.trans (G.restrictedCycleRank_le _)⟩⟩
end Greedy
section Density
open ShortProof
variable {G : PhysicalGraph} {n : ℕ}
private theorem Trace.two_le (T : Trace G n) {t : ℕ} (h : 1 ≤ t) (ht : t ≤ T.f) :
    2 ≤ (T.H t).card := by
  classical
  rcases T.step 0 (h.trans ht) with ⟨hr, _⟩ | ⟨_, C, hC, _⟩
  · simp [T.start, empty_restricted_rank] at hr
  obtain ⟨e, he⟩ := Function.ne_iff.mp C.2.1
  have hv : G.src e ∈ G.usedVertices C.1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inl rfl⟩
  apply le_trans _ (Finset.card_le_card (T.mono h))
  rw [hC, ← C.2.2.2.2 _ hv]
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)
theorem Trace.double (T : Trace G n) {t : ℕ} (h : 1 ≤ t) (ht : t < T.f) :
    T.M (t + 1) ≤ 2 * T.M t := by
  unfold M
  rcases T.step t ht with ⟨_, he⟩ | ⟨_, C, he, hp⟩
  · rw [he]; omega
  have hl : G.wordLength C.1 ≤ (T.H t).card + 1 := by
    by_cases h3 : 3 ≤ G.wordLength C.1 - 1
    · obtain ⟨D, hD, hsub⟩ := hp _ h3 le_rfl
      have hd : G.wordLength D.1 ≤ (T.H t).card := Finset.card_le_card hsub
      omega
    · have := T.two_le h ht.le
      omega
  rw [he]
  unfold PhysicalGraph.wordLength at hl
  have := Finset.card_union_le (T.H t) (G.edgeSupport C.1)
  omega
theorem Trace.M_bound (T : Trace G n) {s : ℕ} (hf : s ≤ T.f) :
    8 * T.M s ≤ 7 * 2 ^ s + 24 * s + 1 := by
  unfold M
  induction s with
  | zero => simp [T.start]
  | succ s ih =>
    specialize ih (by omega)
    rw [pow_succ]
    rcases T.step s hf with ⟨_, he⟩ | ⟨hr, C, he, hp⟩
    · rw [he]; omega
    have hb := triangle _ _ (initialCoverage_of_prefix G _ _ hp)
    rw [G.restrictPhysical_cycleRank, hr] at hb
    rw [he]
    unfold PhysicalGraph.wordLength at hb
    have := Finset.card_union_le (T.H s) (G.edgeSupport C.1)
    omega
end Density
end Erdos1016.Direct
end
end
section
noncomputable section
namespace Erdos1016.ShortProof
def coverageDensity (G : PhysicalGraph) (L : ℕ) : ℝ :=
  ((L : ℝ) - 2) / (2 : ℝ) ^ G.cycleRank
end Erdos1016.ShortProof
end
end
section
noncomputable section
namespace Erdos1016.ShortProof.CycleRestrictionForest
open Erdos1016.PhysicalGraph
private theorem mem_usedVertices (G : PhysicalGraph) (x : G.Word) (v : G.Vertex) :
    v ∈ G.usedVertices x ↔ ∃ e, x e ≠ 0 ∧ G.incident e v := by
  simp [PhysicalGraph.usedVertices]
private theorem src_mem_used_of_ne_zero (G : PhysicalGraph) (x : G.Word)
    (e : G.Edge) (he : x e ≠ 0) : G.src e ∈ G.usedVertices x :=
  (mem_usedVertices G x _).2 ⟨e, he, Or.inl rfl⟩
private theorem dst_mem_used_of_ne_zero (G : PhysicalGraph) (x : G.Word)
    (e : G.Edge) (he : x e ≠ 0) : G.dst e ∈ G.usedVertices x :=
  (mem_usedVertices G x _).2 ⟨e, he, Or.inr rfl⟩
private theorem selectedDegree_zero_of_not_used (G : PhysicalGraph) (x : G.Word)
    (v : G.Vertex) (hv : v ∉ G.usedVertices x) : G.selectedDegree x v = 0 := by
  classical
  unfold PhysicalGraph.selectedDegree
  apply Finset.card_eq_zero.2
  apply Finset.eq_empty_iff_forall_notMem.2
  intro e he
  obtain ⟨_, hne, hi⟩ := Finset.mem_filter.1 he
  exact hv ((mem_usedVertices G x v).2 ⟨e, hne, hi⟩)
private theorem selected_neighbor_ncard_le (G : PhysicalGraph) (x : G.Word) (v : G.Vertex) :
    ((G.selectedGraph x).neighborSet v).ncard ≤ G.selectedDegree x v := by
  classical
  let F : Finset G.Edge := Finset.univ.filter (fun e => x e ≠ 0 ∧ G.incident e v)
  have hex : ∀ w : (G.selectedGraph x).neighborSet v,
      ∃ e : G.Edge, x e ≠ 0 ∧
        ((G.src e = v ∧ G.dst e = w.1) ∨
         (G.src e = w.1 ∧ G.dst e = v)) := by
    intro w
    exact w.2
  choose edge hsel hends using hex
  have hmem (w : (G.selectedGraph x).neighborSet v) : edge w ∈ F := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hsel w, ?_⟩
    rcases hends w with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  let f : (G.selectedGraph x).neighborSet v → {e // e ∈ F} :=
    fun w => ⟨edge w, hmem w⟩
  have hf : Function.Injective f := by
    intro u w heq
    have he : edge u = edge w := congrArg Subtype.val heq
    have hu := hends u
    have hw := hends w
    rw [← he] at hw
    apply Subtype.ext
    rcases hu with hu | hu <;> rcases hw with hw | hw
    · exact hu.2.symm.trans hw.2
    · exact False.elim (G.noLoops (edge u) (hu.1.trans hw.2.symm))
    · exact False.elim (G.noLoops (edge u) (hw.1.trans hu.2.symm))
    · exact hu.1.symm.trans hw.1
  have hcard := Fintype.card_le_of_injective f hf
  change Nat.card ((G.selectedGraph x).neighborSet v) ≤ _
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, F,
    PhysicalGraph.selectedDegree] using hcard
private theorem cycle_subgraph_closed {V : Type*} [Fintype V] (J : SimpleGraph V)
    (hdeg : ∀ v, (J.neighborSet v).ncard ≤ 2)
    {u : V} (p : J.Walk u u) (hp : p.IsCycle) :
    ∀ v ∈ p.toSubgraph.verts, ∀ w, J.Adj v w → p.toSubgraph.Adj v w := by
  intro v hv w hvw
  have hsupport : v ∈ p.support := (p.mem_verts_toSubgraph).1 hv
  have hcard := hp.ncard_neighborSet_toSubgraph_eq_two hsupport
  have hsub : p.toSubgraph.neighborSet v ⊆ J.neighborSet v := by
    intro a ha
    exact p.toSubgraph.adj_sub ha
  have heq : p.toSubgraph.neighborSet v = J.neighborSet v :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hcard]; exact hdeg v)
  change w ∈ p.toSubgraph.neighborSet v
  rw [heq]
  exact hvw
theorem restrictedCycle_isAcyclic (G : PhysicalGraph) (C : G.CycleWord)
    (E : Finset G.Edge)
    (hout : ∃ e, e ∉ E ∧ C.1 e ≠ 0) :
    (G.restrictedSelectedGraph E (G.restrictWord E C.1)).IsAcyclic := by
  classical
  let S := G.selectedGraph C.1
  let H := G.restrictedSelectedGraph E (G.restrictWord E C.1)
  have hdeg : ∀ v, (S.neighborSet v).ncard ≤ 2 := by
    intro v
    apply (selected_neighbor_ncard_le G C.1 v).trans
    by_cases hv : v ∈ G.usedVertices C.1
    · rw [C.2.2.2.2 v hv]
    · rw [selectedDegree_zero_of_not_used G C.1 v hv]
      omega
  intro u p hp
  let hom : H →g S := {
    toFun := id
    map_rel' := by
      intro a b hab
      exact G.restrictedSelectedGraph_le_host E C.1 hab
  }
  let q : S.Walk u u := by simpa [hom] using p.map hom
  have hq : q.IsCycle :=
    (SimpleGraph.Walk.map_isCycle_iff_of_injective (by intro a b h; exact h)).2 hp
  have hclosed := cycle_subgraph_closed S hdeg q hq
  have hstart : u ∈ G.usedVertices C.1 := by
    have hpos : 0 < (q.toSubgraph.neighborSet u).ncard := by
      rw [hq.ncard_neighborSet_toSubgraph_eq_two q.start_mem_support]
      norm_num
    obtain ⟨v, hv⟩ := (Set.ncard_pos).1 hpos
    have huv : S.Adj u v := q.toSubgraph.adj_sub hv
    rcases huv with ⟨f, hf, h | h⟩
    · exact (mem_usedVertices G C.1 u).2 ⟨f, hf, Or.inl h.1⟩
    · exact (mem_usedVertices G C.1 u).2 ⟨f, hf, Or.inr h.2⟩
  have hall : ∀ v, v ∈ G.usedVertices C.1 → v ∈ q.toSubgraph.verts := by
    intro v hv
    let incl : S.induce (↑(G.usedVertices C.1) : Set G.Vertex) →g S := {
      toFun := Subtype.val
      map_rel' := by intro a b hab; exact hab
    }
    have hr : S.Reachable u v :=
      (C.2.2.2.1 ⟨u, hstart⟩ ⟨v, hv⟩).map incl
    exact hr.mem_subgraphVerts hclosed q.start_mem_verts_toSubgraph
  obtain ⟨e, heout, hex⟩ := hout
  have husrc : G.src e ∈ G.usedVertices C.1 :=
    src_mem_used_of_ne_zero G C.1 e hex
  have hudst : G.dst e ∈ G.usedVertices C.1 :=
    dst_mem_used_of_ne_zero G C.1 e hex
  have hsrc : G.src e ∈ q.toSubgraph.verts := hall _ husrc
  have houtAdj : S.Adj (G.src e) (G.dst e) := ⟨e, hex, Or.inl ⟨rfl, rfl⟩⟩
  have hqAdj : q.toSubgraph.Adj (G.src e) (G.dst e) :=
    hclosed (G.src e) hsrc (G.dst e) houtAdj
  have hmem : s(G.src e, G.dst e) ∈ q.edges :=
    (q.mem_edges_toSubgraph).1
      ((SimpleGraph.Subgraph.mem_edgeSet).2 hqAdj)
  have hedges : q.edges = p.edges := by
    change (p.map hom).edges = p.edges
    rw [SimpleGraph.Walk.edges_map]
    change List.map (Sym2.map id) p.edges = p.edges
    rw [Sym2.map_id]
    exact List.map_id _
  have hmem' : s(G.src e, G.dst e) ∈ p.edges := by rw [hedges] at hmem; exact hmem
  have hpAdj : p.toSubgraph.Adj (G.src e) (G.dst e) := by
    exact (SimpleGraph.Subgraph.mem_edgeSet).1
      ((p.mem_edges_toSubgraph).2 hmem')
  have hHAdj : H.Adj (G.src e) (G.dst e) := p.toSubgraph.adj_sub hpAdj
  rcases hHAdj with ⟨f, hf, hend | hend⟩
  · have hfe : f.1 = e := G.simple f.1 e (Or.inl ⟨hend.1, hend.2⟩)
    exact heout (hfe ▸ f.2)
  · have hfe : f.1 = e := G.simple f.1 e (Or.inr ⟨hend.1, hend.2⟩)
    exact heout (hfe ▸ f.2)
end Erdos1016.ShortProof.CycleRestrictionForest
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
theorem outsideForestProbability_bounds (G : PhysicalGraph) (E : Finset G.Edge) :
    0 ≤ outsideForestProbability G E ∧ outsideForestProbability G E ≤ 1 := by
  classical
  constructor
  · unfold outsideForestProbability
    positivity
  · unfold outsideForestProbability
    apply (div_le_one (by positivity : 0 < (2 : ℝ) ^ G.cycleRank)).2
    have h := Finset.card_le_univ (Finset.univ.filter fun x : G.CycleSpace =>
      IsOutsideForest G E (G.outsideCycleProjection E x))
    rw [G.cycleSpace_card] at h
    exact_mod_cast h
abbrev OutsideImage (G : PhysicalGraph) (E : Finset G.Edge) :=
  LinearMap.range (G.outsideCycleProjection E)
noncomputable instance outsideImageFintype (G : PhysicalGraph) (E : Finset G.Edge) :
    Fintype (OutsideImage G E) := Fintype.ofFinite _
private def outsideImageMap (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.CycleSpace) : OutsideImage G E :=
  ⟨G.outsideCycleProjection E x, ⟨x, rfl⟩⟩
private def outsideRepresentative (G : PhysicalGraph) (E : Finset G.Edge)
    (q : OutsideImage G E) : G.CycleSpace := q.2.choose
private theorem outsideRepresentative_spec (G : PhysicalGraph) (E : Finset G.Edge)
    (q : OutsideImage G E) :
    G.outsideCycleProjection E (outsideRepresentative G E q) = q.1 := q.2.choose_spec
private def outsideDecomposition (G : PhysicalGraph) (E : Finset G.Edge) :
    G.CycleSpace ≃ OutsideImage G E × LinearMap.ker (G.outsideCycleProjection E) where
  toFun x := (outsideImageMap G E x,
    ⟨x - outsideRepresentative G E (outsideImageMap G E x), by
      change G.outsideCycleProjection E (x - outsideRepresentative G E _) = 0
      rw [map_sub, outsideRepresentative_spec]
      exact sub_self _⟩)
  invFun q := q.2.1 + outsideRepresentative G E q.1
  left_inv x := sub_add_cancel _ _
  right_inv q := by
    have hq : outsideImageMap G E (q.2.1 + outsideRepresentative G E q.1) = q.1 := by
      apply Subtype.ext
      change G.outsideCycleProjection E (q.2.1 + outsideRepresentative G E q.1) = q.1.1
      rw [map_add, outsideRepresentative_spec, q.2.2, zero_add]
    apply Prod.ext
    · exact hq
    · apply Subtype.ext
      change q.2.1 + outsideRepresentative G E q.1 -
        outsideRepresentative G E (outsideImageMap G E _) = q.2.1
      rw [hq, add_sub_cancel_right]
private theorem outside_kernel_card (G : PhysicalGraph) (E : Finset G.Edge) :
    Nat.card (LinearMap.ker (G.outsideCycleProjection E)) =
      2 ^ G.restrictedCycleRank E := by
  rw [← Nat.card_congr (G.restrictedCycleSpaceEquivOutsideKernel E).toEquiv]
  simpa [F₂, restrictedCycleRank] using
    (Module.natCard_eq_pow_finrank (K := F₂) (V := G.RestrictedCycleSpace E))
theorem outsideImage_card (G : PhysicalGraph) (E : Finset G.Edge) :
    Fintype.card (OutsideImage G E) = 2 ^ (G.cycleRank - G.restrictedCycleRank E) := by
  have hdim := G.outsideProjection_rank_add_restrictedCycleRank E
  have hdim' : Module.finrank F₂ (OutsideImage G E) =
      G.cycleRank - G.restrictedCycleRank E := by
    change Module.finrank F₂ (LinearMap.range (G.outsideCycleProjection E)) = _
    omega
  simpa [F₂, hdim'] using
    (Module.card_eq_pow_finrank (K := F₂) (V := OutsideImage G E))
def forestOutsideImages (G : PhysicalGraph) (E : Finset G.Edge) :
    Finset (OutsideImage G E) := by
  classical
  exact Finset.univ.filter fun q => IsOutsideForest G E q.1
private def outsideForestDecomposition (G : PhysicalGraph) (E : Finset G.Edge) :
    {x : G.CycleSpace // IsOutsideForest G E (G.outsideCycleProjection E x)} ≃
      {q : OutsideImage G E // IsOutsideForest G E q.1} ×
        LinearMap.ker (G.outsideCycleProjection E) where
  toFun x := (⟨(outsideDecomposition G E x.1).1, x.2⟩,
    (outsideDecomposition G E x.1).2)
  invFun q := ⟨(outsideDecomposition G E).symm (q.1.1, q.2), by
    have h := congrArg Prod.fst ((outsideDecomposition G E).apply_symm_apply (q.1.1, q.2))
    have hval := congrArg Subtype.val h
    change G.outsideCycleProjection E ((outsideDecomposition G E).symm (q.1.1, q.2)) =
      q.1.1.1 at hval
    rw [hval]
    exact q.1.2⟩
  left_inv x := by
    apply Subtype.ext
    exact (outsideDecomposition G E).symm_apply_apply x.1
  right_inv q := by
    have h := (outsideDecomposition G E).apply_symm_apply (q.1.1, q.2)
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst h
    · change ((outsideDecomposition G E)
        ((outsideDecomposition G E).symm (q.1.1, q.2))).2 = q.2
      exact congrArg Prod.snd h
theorem forestOutsideImages_card_mul (G : PhysicalGraph) (E : Finset G.Edge) :
    ((forestOutsideImages G E).card : ℝ) * (2 : ℝ) ^ G.restrictedCycleRank E =
      outsideForestProbability G E * (2 : ℝ) ^ G.cycleRank := by
  classical
  have h := Nat.card_congr (outsideForestDecomposition G E)
  rw [Nat.card_prod, outside_kernel_card] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hr : (((Finset.univ.filter fun x : G.CycleSpace =>
      IsOutsideForest G E (G.outsideCycleProjection E x)).card : ℕ) : ℝ) =
      ((forestOutsideImages G E).card : ℝ) * (2 : ℝ) ^ G.restrictedCycleRank E := by
    exact_mod_cast h
  rw [← hr]
  unfold outsideForestProbability
  exact (div_mul_cancel₀ _ (by positivity)).symm
private theorem outside_selectedGraph_eq (G : PhysicalGraph) (E : Finset G.Edge)
    (x : G.Word) :
    G.selectedGraph (G.extendOutsideWord E (G.restrictOutsideWord E x)) =
      G.restrictedSelectedGraph Eᶜ (G.restrictWord Eᶜ x) := by
  classical
  ext u v
  constructor
  · rintro ⟨e, he, h⟩
    have hout : e ∉ E := by
      intro hm
      simp [extendOutsideWord, hm] at he
    exact ⟨⟨e, Finset.mem_compl.mpr hout⟩,
      by simpa [restrictWord, extendOutsideWord, restrictOutsideWord, hout] using he, h⟩
  · rintro ⟨e, he, h⟩
    have hout : e.1 ∉ E := Finset.mem_compl.mp e.2
    exact ⟨e.1,
      by simpa [restrictWord, extendOutsideWord, restrictOutsideWord, hout] using he, h⟩
theorem cycle_outside_isForest (G : PhysicalGraph) (E : Finset G.Edge)
    (C : G.CycleWord) (hin : ∃ e, e ∈ E ∧ C.1 e ≠ 0) :
    IsOutsideForest G E (G.restrictOutsideWord E C.1) := by
  unfold IsOutsideForest
  rw [outside_selectedGraph_eq]
  obtain ⟨e, he, hx⟩ := hin
  exact CycleRestrictionForest.restrictedCycle_isAcyclic G C Eᶜ
    ⟨e, by simpa using he, hx⟩
private def mixedLengthCandidates (G : PhysicalGraph) (E : Finset G.Edge) :
    Finset ℕ := by
  classical
  exact (forestOutsideImages G E).biUnion fun q =>
    (Finset.range (E.card + 1)).image fun a => a + G.outsideWordLength E q.1
private theorem cycle_length_mem_candidates (G : PhysicalGraph) (E : Finset G.Edge)
    (C : G.CycleWord) :
    G.wordLength C.1 ∈ Finset.Icc 1 E.card ∪
      ((Finset.univ.image fun q : OutsideImage G E => G.outsideWordLength E q.1) ∪
        mixedLengthCandidates G E) := by
  classical
  let q : OutsideImage G E := outsideImageMap G E ⟨C.1, C.2.2.1⟩
  have hpart := G.wordLength_partition E C.1
  by_cases hout : ∃ e, e ∉ E ∧ C.1 e ≠ 0
  · by_cases hin : ∃ e, e ∈ E ∧ C.1 e ≠ 0
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_biUnion.mpr
      refine ⟨q, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cycle_outside_isForest G E C hin⟩
      · apply Finset.mem_image.mpr
        refine ⟨G.restrictedWordLength E (G.restrictWord E C.1), ?_, hpart.symm⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le
          (G.restrictedWordLength_le_edgeSetCard E _))
    · have hz : G.restrictWord E C.1 = 0 := by
        funext e
        by_contra h
        exact hin ⟨e.1, e.2, h⟩
      have hzero : G.restrictedWordLength E (G.restrictWord E C.1) = 0 := by
        rw [hz]
        simp [restrictedWordLength]
      rw [hzero, zero_add] at hpart
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inl (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hpart.symm⟩))))
  · have hz : G.restrictOutsideWord E C.1 = 0 := by
      funext e
      by_contra h
      exact hout ⟨e.1, e.2, h⟩
    have hzero : G.outsideWordLength E (G.restrictOutsideWord E C.1) = 0 := by
      rw [hz]
      simp [outsideWordLength]
    rw [hzero, add_zero] at hpart
    have hpos : 0 < G.wordLength C.1 := by
      apply Finset.card_pos.mpr
      have he : ∃ e, C.1 e ≠ 0 := by
        by_contra h
        push_neg at h
        exact C.2.1 (funext h)
      obtain ⟨e, he⟩ := he
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr
      ⟨hpos, hpart.trans_le (G.restrictedWordLength_le_edgeSetCard E _)⟩))
theorem cycleLengths_card_le_outside (G : PhysicalGraph) (E : Finset G.Edge) :
    G.cycleLengths.card ≤ (E.card + 1) * (forestOutsideImages G E).card +
      2 ^ (G.cycleRank - G.restrictedCycleRank E) + E.card := by
  classical
  have hsub : G.cycleLengths ⊆ Finset.Icc 1 E.card ∪
      ((Finset.univ.image fun q : OutsideImage G E => G.outsideWordLength E q.1) ∪
        mixedLengthCandidates G E) := by
    intro l hl
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hl
    exact cycle_length_mem_candidates G E C
  have hmix : (mixedLengthCandidates G E).card ≤
      (forestOutsideImages G E).card * (E.card + 1) := by
    unfold mixedLengthCandidates
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _q ∈ forestOutsideImages G E, (E.card + 1) := by
        apply Finset.sum_le_sum
        intro q hq
        exact (Finset.card_image_le).trans (by rw [Finset.card_range])
      _ = _ := by simp
  have hpure : (Finset.univ.image fun q : OutsideImage G E =>
      G.outsideWordLength E q.1).card ≤ 2 ^ (G.cycleRank - G.restrictedCycleRank E) := by
    exact Finset.card_image_le.trans (by rw [Finset.card_univ, outsideImage_card])
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h' := Finset.card_union_le
    (Finset.univ.image fun q : OutsideImage G E => G.outsideWordLength E q.1)
    (mixedLengthCandidates G E)
  have hicc : (Finset.Icc 1 E.card).card = E.card := by simp
  rw [hicc] at h
  rw [Nat.mul_comm] at hmix
  omega
theorem normalized_cycleLengths_card_le_outside (G : PhysicalGraph) (E : Finset G.Edge) :
    (G.cycleLengths.card : ℝ) / (2 : ℝ) ^ G.cycleRank ≤
      ((E.card : ℝ) + 1) / (2 : ℝ) ^ G.restrictedCycleRank E *
          outsideForestProbability G E +
        1 / (2 : ℝ) ^ G.restrictedCycleRank E +
        (E.card : ℝ) / (2 : ℝ) ^ G.cycleRank := by
  have hcount : (G.cycleLengths.card : ℝ) ≤
      ((E.card : ℝ) + 1) * (forestOutsideImages G E).card +
      (2 : ℝ) ^ (G.cycleRank - G.restrictedCycleRank E) + E.card := by
    exact_mod_cast cycleLengths_card_le_outside G E
  have hpowG : (0 : ℝ) < 2 ^ G.cycleRank := by positivity
  have hpowE : (0 : ℝ) < 2 ^ G.restrictedCycleRank E := by positivity
  have hsplit : (2 : ℝ) ^ (G.cycleRank - G.restrictedCycleRank E) *
      (2 : ℝ) ^ G.restrictedCycleRank E = (2 : ℝ) ^ G.cycleRank := by
    rw [← pow_add, Nat.sub_add_cancel (G.restrictedCycleRank_le E)]
  have hforest := forestOutsideImages_card_mul G E
  have hid :
      (((E.card : ℝ) + 1) / (2 : ℝ) ^ G.restrictedCycleRank E *
        outsideForestProbability G E + 1 / (2 : ℝ) ^ G.restrictedCycleRank E +
        (E.card : ℝ) / (2 : ℝ) ^ G.cycleRank) * (2 : ℝ) ^ G.cycleRank =
      ((E.card : ℝ) + 1) * (forestOutsideImages G E).card +
        (2 : ℝ) ^ (G.cycleRank - G.restrictedCycleRank E) + E.card := by
    have hf : outsideForestProbability G E * (2 : ℝ) ^ G.cycleRank /
        (2 : ℝ) ^ G.restrictedCycleRank E = (forestOutsideImages G E).card :=
      (div_eq_iff hpowE.ne').2 hforest.symm
    have hd : (2 : ℝ) ^ G.cycleRank / (2 : ℝ) ^ G.restrictedCycleRank E =
        (2 : ℝ) ^ (G.cycleRank - G.restrictedCycleRank E) :=
      (div_eq_iff hpowE.ne').2 hsplit.symm
    calc
      _ = ((E.card : ℝ) + 1) *
          (outsideForestProbability G E * (2 : ℝ) ^ G.cycleRank /
            (2 : ℝ) ^ G.restrictedCycleRank E) +
          (2 : ℝ) ^ G.cycleRank / (2 : ℝ) ^ G.restrictedCycleRank E + E.card := by
        field_simp
      _ = _ := by rw [hf, hd]
  exact (div_le_iff₀ hpowG).2 (by rw [hid]; exact hcount)
theorem coverageDensity_le_outsideForest (G : PhysicalGraph) (E : Finset G.Edge)
    {L : ℕ} (hL : G.InitialCoverage L) :
    coverageDensity G L ≤
      ((E.card : ℝ) + 1) / (2 : ℝ) ^ G.restrictedCycleRank E *
          outsideForestProbability G E +
        1 / (2 : ℝ) ^ G.restrictedCycleRank E +
        (E.card : ℝ) / (2 : ℝ) ^ G.cycleRank := by
  have hcard := Finset.card_le_card hL
  have hnat : L ≤ G.cycleLengths.card + 2 := by
    simp only [Nat.card_Icc] at hcard
    omega
  have hreal : (L : ℝ) - 2 ≤ G.cycleLengths.card := by
    have hcast : (L : ℝ) ≤ (G.cycleLengths.card : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  exact (div_le_div_of_nonneg_right hreal (by positivity)).trans
    (normalized_cycleLengths_card_le_outside G E)
end Erdos1016.ShortProof
end
end
section
noncomputable section
namespace Erdos1016.Strong
section Grow
theorem grow (G : PhysicalGraph) (L R : ℕ) (c : ℝ) (hR : 512 ≤ R) (hc : 0 ≤ c)
    (hL : G.InitialCoverage L) (hbig : 2^(3*R) < L) (hcr : 1 ≤ c * 2^(R/2))
    (ih : ∀ (H : PhysicalGraph) (l : ℕ), H.InitialCoverage l → R ≤ H.cycleRank →
      (l : ℝ) + 1 + 2^(H.cycleRank / 2) ≤ c * 2 ^ H.cycleRank) :
    ∃ W : Finset G.Edge, 3*R ≤ G.restrictedCycleRank W ∧ (W.card : ℝ) + 16 ≤ c * 2^(3*R) := by
  have h3 := Nat.lt_two_pow_self (n := 3 * R)
  obtain ⟨T⟩ := Direct.greedy G L (by omega) hL
  have small (s t : ℕ) (hs : 16 ≤ s) (ht : t ≤ s) (hf : t ≤ T.f) :
      (T.H t).card ≤ 2 ^ s := by
    have aux : 24 * s + 1 ≤ 2 ^ s := by
      clear ht
      induction s, hs using Nat.le_induction with
      | base => decide
      | succ i hi hi' => rw [pow_succ]; omega
    have h := T.M_bound hf
    unfold Direct.Trace.M at h
    have : 2 ^ t ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) ht
    omega
  have hf : 3 * R < T.f := lt_of_not_ge fun h =>
    not_le_of_gt hbig (T.final.trans (small _ _ (by omega) h le_rfl))
  refine ⟨T.H (3 * R), ?_, ?_⟩
  · rcases T.step _ hf with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have pay (s : ℕ) (hs : R ≤ s) : (2 : ℝ) ^ (s / 2) ≤ c * 2 ^ s := by
    calc
      _ ≤ c * 2 ^ (R / 2) * 2 ^ (s / 2) := le_mul_of_one_le_left (by positivity) hcr
      _ ≤ c * 2 ^ s := by
        rw [mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hc
  have budget (s : ℕ) (hs : R ≤ s) (ht : s ≤ 3 * R) :
      ((T.H s).card : ℝ) + 2 ^ ((s - 1) / 2) ≤ 2 ^ R + c * 2 ^ s := by
    induction s, hs using Nat.le_induction with
    | base =>
      apply add_le_add
      · exact_mod_cast small R R (by omega) le_rfl (by omega)
      · exact le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) (pay R le_rfl)
    | succ i hi prev =>
      specialize prev (by omega)
      have h0 : (0 : ℝ) ≤ 2 ^ ((i - 1) / 2) := by positivity
      rw [Nat.add_sub_cancel, pow_succ]
      rcases T.step i (by omega) with ⟨_, he⟩ | ⟨hr, C, he, hp⟩
      · rw [he]
        linarith [pay i hi]
      have hcov := ShortProof.initialCoverage_of_prefix G _ _ hp
      have hl := ih _ _ hcov (by rw [G.restrictPhysical_cycleRank, hr]; exact hi)
      rw [G.restrictPhysical_cycleRank, hr] at hl
      have hlen : (G.wordLength C.1 : ℝ) ≤ ((G.wordLength C.1 - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show G.wordLength C.1 ≤ G.wordLength C.1 - 1 + 1 by omega)
      have he' : ((T.H (i + 1)).card : ℝ) ≤ (T.H i).card + (G.wordLength C.1 : ℝ) := by
        rw [he]
        exact_mod_cast (Finset.card_union_le (T.H i) (G.edgeSupport C.1))
      linarith
  have h16 : (16 : ℝ) ≤ 2 ^ R :=
    (show (16 : ℝ) ≤ 2 ^ (4 : ℕ) by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hsave : (2 : ℝ) ^ (R + 1) ≤ 2 ^ ((3 * R - 1) / 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at hsave
  linarith [budget (3 * R) (by omega) le_rfl]
end Grow
section RecursionScale
open Extremal
theorem threshold_scale (j : ℕ) (hj : 4 ≤ j) :
    512 ≤ expTower j / 128 ∧ 2 * j ≤ expTower j / 128 := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [expTower]
  | succ j _ ih =>
    have h := Nat.mul_le_mul_left 2 (succ_le_two_pow (expTower j - 1))
    rw [← pow_succ', Nat.sub_add_cancel (by omega)] at h
    rw [expTower]
    omega
theorem recursion_scale {j r : ℕ} (hj : 4 ≤ j) (hr : expTower (j+1) / 128 ≤ r) :
    ∃ s : ℕ, 26000 ≤ s ∧ 2 ^ (5 * (s / 2)) ≤ r ∧ r < 2 ^ (5 * (s / 2) + 5) ∧
      3 * (expTower j / 128) ≤ s / 8 ∧ 6 * (expTower j / 128) + 4 ≤ r := by
  have ht := (threshold_scale j hj).1
  have h : 2 ^ (expTower j - 7) ≤ r := by
    apply le_trans _ hr
    rw [expTower, Nat.le_div_iff_mul_le (by decide), show 128 = (2:ℕ)^7 by decide,
      ← pow_add, Nat.sub_add_cancel (by omega)]
  have hl := Nat.le_log_of_pow_le (by decide) h
  have hr' := Nat.log_le_self 2 r
  refine ⟨2 * (Nat.log 2 r / 5), by omega, ?_, ?_, by omega, by omega⟩
  · exact (Nat.pow_le_pow_right (by decide) (by omega)).trans
      (Nat.pow_log_le_self 2 (by omega))
  · exact Nat.lt_pow_of_log_lt (by decide) (by omega)
end RecursionScale
section RecursionCount
open ShortProof
theorem recursion_count (G : PhysicalGraph) (L : ℕ) (W : Finset G.Edge) (c : ℝ) (u v : ℕ)
    (hl : G.InitialCoverage L) (hsize : 2 * u + 4 ≤ G.cycleRank)
    (ht : u ≤ G.restrictedCycleRank W) (hu : u ≤ v) (hc : c ≤ 1)
    (hm : (W.card : ℝ) + 16 ≤ c * 2^u)
    (hp : outsideForestProbability G W ≤ 1/2 + 1/(2:ℝ)^v) :
    (L : ℝ) + 1 + 2^(G.cycleRank/2) ≤ (c/2) * 2^G.cycleRank := by
  have hw := hm.trans (mul_le_of_le_one_left (by positivity) hc)
  have he : ((W.card : ℝ) + 1) * (1 / (2:ℝ)^v) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
    exact le_trans (by linarith only [hw] : (W.card : ℝ) + 1 ≤ 2^u)
      (pow_le_pow_right₀ (by norm_num) hu)
  have hgap : ((W.card : ℝ) + 1) * outsideForestProbability G W + 1 ≤ c/2 * 2^u - 2 := by
    linarith only [he, hm, mul_le_mul_of_nonneg_left hp (show 0 ≤ (W.card : ℝ) + 1 by positivity)]
  have ht' : ((W.card : ℝ) + 3 + 2^(G.cycleRank/2)) * 2^u ≤ 2 * 2^G.cycleRank := by
    have hpow : (2:ℝ)^u ≤ 2^(G.cycleRank/2) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ ≤ (2 * (2:ℝ)^(G.cycleRank/2)) * 2^u :=
        mul_le_mul_of_nonneg_right (by linarith only [hw, hpow]) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
  have h := coverageDensity_le_outsideForest G W hl
  rw [coverageDensity, div_mul_eq_mul_div, ← add_div, ← sub_le_iff_le_add, ← sub_div] at h
  have hf := (outsideForestProbability_bounds G W).1
  have h' := h.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht))
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h'
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^u by positivity)
  linarith only [h', ht', mul_le_mul_of_nonneg_right hgap
    (show (0:ℝ) ≤ 2^G.cycleRank by positivity)]
end RecursionCount
section Recursion
open Extremal ShortProof

def ForestBound : Prop :=
  ∀ (G : PhysicalGraph) (W : Finset G.Edge) (s : ℕ), 26000 ≤ s →
    2^(5*(s/2)) ≤ G.cycleRank → G.cycleRank < 2^(5*(s/2)+5) →
    W.card ≤ 2^(s/8 + 1) →
    outsideForestProbability G W ≤ 1/2+1/(2:ℝ)^(s/8 + 1)

theorem recursion (forest : ForestBound)
    (j : ℕ) (hj : 4 ≤ j) (G : PhysicalGraph) (L : ℕ) (hl : G.InitialCoverage L)
    (hr : expTower j / 128 ≤ G.cycleRank) :
    (L : ℝ) + 1 + 2^(G.cycleRank/2) ≤ (12 / 2 ^ j : ℝ) * 2 ^ G.cycleRank := by
  induction j, hj using Nat.le_induction generalizing G L with
  | base =>
    have h₀ := (threshold_scale 4 le_rfl).1.trans hr
    have hs : 128 * (L : ℝ) ≤ 95 * 2 ^ G.cycleRank + 512 := by exact_mod_cast square G L hl
    have ha : (2 : ℝ) ^ (G.cycleRank / 2 + 8) ≤ 2 ^ G.cycleRank :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hb : (2 : ℝ) ^ (3 : ℕ) ≤ 2 ^ (G.cycleRank / 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at ha
    linarith only [ha, hb, hs]
  | succ j hj ih =>
    let R := expTower j / 128
    obtain ⟨hR, hjR⟩ := threshold_scale j hj
    obtain ⟨s, hs, hlo, hhi, hu, hsize⟩ := recursion_scale hj hr
    rw [pow_succ, div_mul_eq_div_div]
    by_cases hbig : 2^(3*R) < L
    · have hc : 12 / (2 : ℝ) ^ j ≤ 1 := by
        rw [div_le_iff₀ (by positivity), one_mul]
        exact le_trans (by norm_num : (12:ℝ) ≤ 2 ^ (4 : ℕ)) (pow_le_pow_right₀ (by norm_num) hj)
      have hcr : 1 ≤ 12 / (2 : ℝ)^j * 2^(R/2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
        exact le_trans (pow_le_pow_right₀ (by norm_num) (by omega : j ≤ R/2))
          (le_mul_of_one_le_left (by positivity) (by norm_num))
      obtain ⟨W, ht, hm⟩ := grow G L R _ hR (by positivity) hl hbig hcr ih
      have hu' : 3 * R ≤ s/8 + 1 := by omega
      have hw : W.card ≤ 2 ^ (s/8 + 1) := by
        have hW : (W.card : ℝ) ≤ 2^(3*R) := by
          linarith only [hm, mul_le_mul_of_nonneg_right hc (show 0 ≤ (2:ℝ)^(3*R) by positivity)]
        exact_mod_cast hW.trans (pow_le_pow_right₀ (by norm_num) hu')
      exact recursion_count G L W _ _ _ hl (by omega) ht hu' hc hm (forest G W s hs hlo hhi hw)
    · have hL : (L : ℝ) ≤ 2^(G.cycleRank/2) := by
        exact_mod_cast (le_of_not_gt hbig).trans (Nat.pow_le_pow_right (by decide)
          (by omega : 3*R ≤ G.cycleRank/2))
      have hpow : (2 : ℝ)^(G.cycleRank/2) ≤ 2^G.cycleRank / 2^j := by
        rw [le_div_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      rw [show 12 / (2 : ℝ)^j / 2 * 2^G.cycleRank = 6 * (2^G.cycleRank / 2^j) by ring]
      linarith only [hL, hpow, show (1 : ℝ) ≤ 2^(G.cycleRank/2) by exact one_le_pow₀ (by norm_num)]
end Recursion
theorem lower_bound_of_isPancyclic (forest : ForestBound) (n : ℕ) (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (hG : Erdos1016.Problem1016.IsPancyclic G) :
    ⌈Real.logb 2 ((n : ℝ) / 96)⌉ + (Erdos1016.Extremal.logStar n : ℤ) ≤
      (Erdos1016.Problem1016.excess n G : ℤ) := by
  let H := Erdos1016.Problem1016.physicalOfSimpleGraph G
  have hp := Erdos1016.Problem1016.final_isPancyclic_of_isPancyclic G hn hG
  have hc : G.Connected := by
    rw [← Erdos1016.Problem1016.physicalOfSimpleGraph_toSimpleGraph G]
    exact hp.1
  have hr : H.cycleRank = Erdos1016.Problem1016.excess n G + 1 :=
    Erdos1016.Problem1016.physicalOfSimpleGraph_rank_eq_excess_add_one G hc hn hG
  have hcap : n ≤ 2 ^ H.cycleRank + 1 := H.coverage_bound hp.2.2
  rw [← le_sub_iff_add_le, Int.ceil_le]
  push_cast
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_sub (by norm_num),
    Real.rpow_natCast, Real.rpow_natCast, div_le_div_iff₀ (by norm_num) (by positivity)]
  by_cases hu : Erdos1016.Extremal.logStar n ≤ 5
  · rw [hr, pow_succ] at hcap
    have h₃ : n ≤ 3 * 2 ^ Erdos1016.Problem1016.excess n G := by
      have := Nat.one_le_pow (Erdos1016.Problem1016.excess n G) 2 (by decide); omega
    calc
      (n : ℝ) * 2 ^ Erdos1016.Extremal.logStar n
          ≤ (3 * 2 ^ Erdos1016.Problem1016.excess n G : ℝ) * 2 ^ 5 := by
            gcongr
            · exact_mod_cast h₃
            · norm_num
      _ = 2 ^ Erdos1016.Problem1016.excess n G * 96 := by ring
  let j := Erdos1016.Extremal.logStar n - 2
  have ht : Erdos1016.Extremal.expTower (j + 1) < n := lt_of_not_ge fun h => by
    have := Erdos1016.Extremal.logStar_min_le h
    omega
  rw [Erdos1016.Extremal.expTower] at ht
  have hj : Erdos1016.Extremal.expTower j ≤ H.cycleRank :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hrec := recursion forest j (by omega) H n hp.2.2 ((Nat.div_le_self _ _).trans hj)
  have hL : (n : ℝ) ≤ (12 / 2 ^ j : ℝ) * 2 ^ H.cycleRank := by
    linarith only [hrec, show (0 : ℝ) ≤ 2 ^ (H.cycleRank / 2) by positivity]
  rw [hr, pow_succ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hL
  rw [show Erdos1016.Extremal.logStar n = j + 2 by omega, pow_add]
  linarith only [hL]
end Erdos1016.Strong
end
end
private lemma _oma_logStar_le_extremal (n : ℕ) :
    OMA.S_erdos_1016.logStar n ≤ Erdos1016.Extremal.logStar n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold OMA.S_erdos_1016.logStar
    split_ifs with hn
    · exact Nat.zero_le _
    · have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
      have hih := ih (Nat.log 2 n) hlt
      have hj : n ≤ Erdos1016.Extremal.expTower (Erdos1016.Extremal.logStar n) :=
        Nat.find_spec (Erdos1016.Extremal.exists_expTower_ge n)
      cases hk : Erdos1016.Extremal.logStar n with
      | zero =>
        rw [hk, Erdos1016.Extremal.expTower] at hj
        omega
      | succ k =>
        rw [hk, Erdos1016.Extremal.expTower] at hj
        have hlog : Nat.log 2 n ≤ Erdos1016.Extremal.expTower k := by
          have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
          have h2 : 2 ^ Nat.log 2 n ≤ 2 ^ Erdos1016.Extremal.expTower k := h1.trans hj
          exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
        have hmin : Erdos1016.Extremal.logStar (Nat.log 2 n) ≤ k :=
          Nat.find_min' (Erdos1016.Extremal.exists_expTower_ge (Nat.log 2 n)) hlog
        omega


open Erdos1016

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_erdos_1016_R2.H4 := by
  intro h
  have forest : Strong.ForestBound := by
    intro G W s hs hlo hhi hw
    exact h G.vertexCount G.edgeCount G.src G.dst G.selectedGraph G.noLoops G.simple
      (fun _ _ _ => Iff.rfl) G.CycleSpace (fun _ => Iff.rfl) s hs hlo hhi W hw
  intro n hn G hG
  have hG' : Erdos1016.Problem1016.IsPancyclic G := by
    intro ℓ h3 hℓ
    rw [Fintype.card_fin] at hℓ
    exact hG ℓ h3 hℓ
  have hlb := Erdos1016.Strong.lower_bound_of_isPancyclic forest n hn G hG'
  have hls : (OMA.S_erdos_1016.logStar n : ℝ) ≤ (Erdos1016.Extremal.logStar n : ℝ) := by
    exact_mod_cast _oma_logStar_le_extremal n
  have hlbR : Real.logb 2 ((n : ℝ) / 96) + (Erdos1016.Extremal.logStar n : ℝ) ≤
      (Erdos1016.Problem1016.excess n G : ℝ) := by
    have hceil : Real.logb 2 ((n : ℝ) / 96) ≤ (⌈Real.logb 2 ((n : ℝ) / 96)⌉ : ℝ) := Int.le_ceil _
    have hlb' : (⌈Real.logb 2 ((n : ℝ) / 96)⌉ : ℝ) + (Erdos1016.Extremal.logStar n : ℝ) ≤
        (Erdos1016.Problem1016.excess n G : ℝ) := by exact_mod_cast hlb
    linarith
  have hdiv : Real.logb 2 ((n : ℝ) / 96) = Real.logb 2 (n : ℝ) - Real.logb 2 96 :=
    Real.logb_div (by positivity) (by norm_num)
  have h96 : Real.logb 2 (96 : ℝ) ≤ 7 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    norm_num
  have hcard : (Erdos1016.Problem1016.excess n G : ℝ) ≤ (G.edgeSet.ncard : ℝ) - (n : ℝ) := by
    classical
    let _ : Fintype G.edgeSet := Fintype.ofFinite _
    have hfin : G.edgeSet.ncard = Fintype.card G.edgeSet := by
      rw [Set.ncard_eq_toFinset_card' G.edgeSet, Set.toFinset_card]
    have hexc : Erdos1016.Problem1016.excess n G = G.edgeSet.ncard - n := by
      unfold Erdos1016.Problem1016.excess
      rw [hfin]
    rw [hexc]
    by_cases hle : n ≤ G.edgeSet.ncard
    · exact le_of_eq (Nat.cast_sub hle)
    · exfalso
      obtain ⟨v, c, hc, hlen⟩ := hG n hn le_rfl
      have hsub : (c.edges.toFinset : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
        intro e he
        exact c.edges_subset_edgeSet (List.mem_toFinset.mp he)
      have hge : n ≤ G.edgeSet.ncard := by
        have hnodup : c.edges.Nodup := hc.edges_nodup
        calc n = c.length := hlen.symm
          _ = c.edges.length := (SimpleGraph.Walk.length_edges c).symm
          _ = c.edges.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
          _ = (c.edges.toFinset : Set (Sym2 (Fin n))).ncard := (Set.ncard_coe_finset _).symm
          _ ≤ G.edgeSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
  linarith
