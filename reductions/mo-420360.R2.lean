import OMAStatements.S_mo_420360

-- Credit: @qadmium, open-math-agents, mo-420360.R1 (#345211) (Apache-2.0).
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/f69eacf417e77c42f18472fdb33070a247ef58db
-- 重新分解为局部商空间模型与带维数界的胞腔化。

namespace OMA.R_mo_420360_R2
open Set Metric Topology Filter OMA.S_mo_420360

/-- 平面分离准则和三维作用的局部模型。闭集 S 在每一点附近是有限条弧的并，允许孤立点。 -/
def H1 : Prop :=
  (let D := Fin 2 → ℝ
  let F := ZMod 2
  let A := fun (p q:D) (K:Set D) ↦ ∃ f:ℝ → D,∃ a b,a<b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧ f a=p ∧ f b=q ∧ f '' Icc a b=K
  let C := fun (K:Set D) a b ↦ b∈connectedComponentIn Kᶜ a
  ∀ r:ℝ,0<r → ∃ (t:D → D → D → F) (s:ℝ) (w:D),r<s ∧ w∉ball 0 s ∧ t w=0 ∧
    ∀ K⊆ball 0 r,IsCompact K →
    (∀ z,z∉ball 0 s → C K z w) ∧
    (∀ a,a∉K → ∃ e > 0,∀ x∈K,∀ y∈K,∀ z∈K,dist x y<e → dist y z<e → dist x z<e → t a x y+t a y z+t a x z=0) ∧
    (∀ a b,a∉K → b∉K → (C K a b ↔ ∃ u:D → F,∃ e > 0,∀ x∈K,∀ y∈K,dist x y<e → t a x y+t b x y=u x+u y)) ∧
    (∀ p q I J,A p q I → A p q J → I∩J={p,q} → K=I∪J → ∃ a b,a∉K ∧ b∉K ∧ ¬ C K a b)) ∧
  ∀ (Γ M:Type) [Group Γ] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (Fin 3 → ℝ) M] [MulAction Γ M] [ContinuousConstSMul Γ M]
      [ProperlyDiscontinuousSMul Γ M],
  let D := Fin 2 → ℝ
  let X := ↥(singularLocus Γ M)
  let T := fun {Y:Type} [TopologicalSpace Y] (S:Set Y) (x:Y) ↦
    ∃ L:Set (Set Y),L.Finite ∧ (∀ A∈L,∃ f:ℝ → Y,∃ a b,a<b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧ f a=x ∧ f '' Icc a b=A) ∧
    (∀ A∈L,∀ B∈L,A≠B → A∩B⊆{x}) ∧ ∀ᶠ y in 𝓝 x,y∈S ↔ y=x ∨ y∈⋃₀ L
  ∃ S:Set X,IsClosed S ∧ (∀ x∈S,T S x) ∧ ∀ x:X,
  let B := insert x S
  let Q := fun (q:D → X) ↦
    ∃ U,IsOpen U ∧ 0∈U ∧ ContinuousOn q U ∧ q 0=x ∧ (∀ z∈U,q z=x → z=0) ∧
    (∀ y,(U∩q ⁻¹' {y}).Finite) ∧ T (q ⁻¹' B) 0 ∧
    (∀ V⊆U \ q ⁻¹' B,IsOpen V → IsOpen (q '' V)) ∧
    ∃ G:Set (D → D),G.Finite ∧
      (∀ g∈G,ContinuousOn g U ∧ MapsTo g U U ∧ EqOn (q ∘ g) q U ∧ ∃ n:ℕ,0<n ∧ EqOn g^[n] id U ∧ ∀ z∈U,q z∉B → g z≠z) ∧
      ∀ y∈U,∀ z∈U,y≠z → q y∉B → q y=q z → ∃ g∈G,g y=z
  ∃ L:Set (D → X),L.Finite ∧ (∀ q∈L,Q q) ∧
    ∀ V∈𝓝 (0:D),B∪(⋃ q∈L,q '' V)∈𝓝 x

/-- 平面分离准则下，对满足局部模型的任意第二可数度量空间构造至多二维的 CW 结构。 -/
def H2 : Prop :=
  (let D := Fin 2 → ℝ
  let F := ZMod 2
  let A := fun (p q:D) (K:Set D) ↦ ∃ f:ℝ → D,∃ a b,a<b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧ f a=p ∧ f b=q ∧ f '' Icc a b=K
  let C := fun (K:Set D) a b ↦ b∈connectedComponentIn Kᶜ a
  ∀ r:ℝ,0<r → ∃ (t:D → D → D → F) (s:ℝ) (w:D),r<s ∧ w∉ball 0 s ∧ t w=0 ∧
    ∀ K⊆ball 0 r,IsCompact K →
    (∀ z,z∉ball 0 s → C K z w) ∧
    (∀ a,a∉K → ∃ e > 0,∀ x∈K,∀ y∈K,∀ z∈K,dist x y<e → dist y z<e → dist x z<e → t a x y+t a y z+t a x z=0) ∧
    (∀ a b,a∉K → b∉K → (C K a b ↔ ∃ u:D → F,∃ e > 0,∀ x∈K,∀ y∈K,dist x y<e → t a x y+t b x y=u x+u y)) ∧
    (∀ p q I J,A p q I → A p q J → I∩J={p,q} → K=I∪J → ∃ a b,a∉K ∧ b∉K ∧ ¬ C K a b)) →
  ∀ (X : Type) [MetricSpace X] [SecondCountableTopology X],
  let D := Fin 2 → ℝ
  let T := fun {Y:Type} [TopologicalSpace Y] (S:Set Y) (x:Y) ↦
    ∃ L:Set (Set Y),L.Finite ∧ (∀ A∈L,∃ f:ℝ → Y,∃ a b,a<b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧ f a=x ∧ f '' Icc a b=A) ∧
    (∀ A∈L,∀ B∈L,A≠B → A∩B⊆{x}) ∧ ∀ᶠ y in 𝓝 x,y∈S ↔ y=x ∨ y∈⋃₀ L
  (∃ S:Set X,IsClosed S ∧ (∀ x∈S,T S x) ∧ ∀ x:X,
  let B := insert x S
  let Q := fun (q:D → X) ↦
    ∃ U,IsOpen U ∧ 0∈U ∧ ContinuousOn q U ∧ q 0=x ∧ (∀ z∈U,q z=x → z=0) ∧
    (∀ y,(U∩q ⁻¹' {y}).Finite) ∧ T (q ⁻¹' B) 0 ∧
    (∀ V⊆U \ q ⁻¹' B,IsOpen V → IsOpen (q '' V)) ∧
    ∃ G:Set (D → D),G.Finite ∧
      (∀ g∈G,ContinuousOn g U ∧ MapsTo g U U ∧ EqOn (q ∘ g) q U ∧ ∃ n:ℕ,0<n ∧ EqOn g^[n] id U ∧ ∀ z∈U,q z∉B → g z≠z) ∧
      ∀ y∈U,∀ z∈U,y≠z → q y∉B → q y=q z → ∃ g∈G,g y=z
  ∃ L:Set (D → X),L.Finite ∧ (∀ q∈L,Q q) ∧
    ∀ V∈𝓝 (0:D),B∪(⋃ q∈L,q '' V)∈𝓝 x) →
  ∃ c : CWComplex (univ : Set X), ∀ n, 2 < n → IsEmpty (@CWComplex.cell X _ univ c n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_420360.main := by
  classical
  intro localData cellulate Γ M _ _ _ _ _ _ _ _
  let X := ↥(singularLocus Γ M)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin 3 → ℝ) M
  have hπ : IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel Γ M)) :=
    MulAction.isOpenQuotientMap_quotientMk
  have : LocallyCompactSpace (Quotient (MulAction.orbitRel Γ M)) := hπ.locallyCompactSpace
  have : SecondCountableTopology (Quotient (MulAction.orbitRel Γ M)) :=
    ContinuousConstSMul.secondCountableTopology
  have : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨c, _⟩ := cellulate localData.1 X (localData.2 Γ M)
  exact ⟨c⟩

end OMA.R_mo_420360_R2
