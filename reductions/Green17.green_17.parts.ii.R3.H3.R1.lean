import OMAReductions.R_Green17_green_17_parts_ii_R3
import Mathlib
-- Adapted from Asad Shahab, Apache-2.0, https://github.com/Asad-Shahab/math-results/tree/6c50b9b112f7836a7ce1d2883a181dec80e10609

namespace OMA.R_Green17_green_17_parts_ii_R3_H3_R1
open Filter MeasureTheory ProbabilityTheory WithLp Polynomial
open scoped Topology InnerProductSpace Matrix
noncomputable section

-- 本原张量由它与每个正次数对称张量积的内积趋于零刻画。
set_option maxHeartbeats 3000000 in
lemma primitiveTensors {I : Type} (E : I → Type) [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (U : Ultrafilter I) (d : ℕ) :
    ∃! C₀ : Set (let V (d : ℕ) (i : I) := {v : EuclideanSpace ℝ (Fin d → E i) //
  ∀ (u : Fin d → E i) (σ : Equiv.Perm (Fin d)), v.ofLp (u ∘ σ) = v.ofLp u}
let A (d : ℕ) := {v : ∀ i, V d i // ∃ R : ℝ, ∀ i, ‖(v i).val‖ ≤ R}
A d), ∀ v, v ∈ C₀ ↔
      (let V (d : ℕ) (i : I) := {v : EuclideanSpace ℝ (Fin d → E i) //
         ∀ (u : Fin d → E i) (σ : Equiv.Perm (Fin d)), v.ofLp (u ∘ σ) = v.ofLp u}
       let A (d : ℕ) := {v : ∀ i, V d i // ∃ R : ℝ, ∀ i, ‖(v i).val‖ ≤ R}
       ∀ (p q : ℕ) (e : p+q=d), 0<p → 0<q → ∀ (a : A p) (b : A q),
         let f (i : I) (w : Fin (p+q) → E i) :=
           (a.val i).val.ofLp (fun j => w (finSumFinEquiv (Sum.inl j))) *
           (b.val i).val.ofLp (fun j => w (finSumFinEquiv (Sum.inr j)))
         let t (i : I) := toLp 2 (fun u : Fin (p+q) → E i =>
           ((p+q).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (p+q)), f i (u ∘ σ))
         Tendsto (fun i => inner ℝ (t i) (((e.symm ▸ v : A (p+q)).val i).val))
           (U : Filter I) (𝓝 0)) := by
  exact ⟨_,fun _ => Iff.rfl,fun T h => Set.ext h⟩

-- Wick 递推多项式在 L² 中由拼接张量的 Hermite 展开逼近。
set_option maxHeartbeats 3000000 in
lemma wickFilters {I : Type} (E : I → Type) [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (J : Type) :
    ∃! C₀ : Set (Ultrafilter I), ∀ U, U ∈ C₀ ↔
      (let V (d : ℕ) (i : I) := {v : EuclideanSpace ℝ (Fin d → E i) //
         ∀ (u : Fin d → E i) (σ : Equiv.Perm (Fin d)), v.ofLp (u ∘ σ) = v.ofLp u}
       let A (d : ℕ) := {v : ∀ i, V d i // ∃ R : ℝ, ∀ i, ‖(v i).val‖ ≤ R}
       let γ (X : Type) [Fintype X] := Measure.pi (fun _ : X => gaussianReal 0 1)
       let W (X : Type) [Fintype X] [DecidableEq X] {d : ℕ}
           (a : (Fin d → X) → ℝ) (x : X → ℝ) : ℝ :=
         ∑ u, a u * ∏ i, (aeval (x i) (hermite (Fintype.card {r // u r = i})) : ℝ)
       ∀ (D : J → ℕ), (∀ j, 0<D j) →
       ∀ (B : ∀ j, A (D j)), (∀ j, B j ∈ (primitiveTensors E U (D j)).exists.choose) →
       ∀ K : J → J → ℝ, (∀ a b, Tendsto (fun i =>
         ∫ x, W (E i) ((B a).val i).val.ofLp x * W (E i) ((B b).val i).val.ofLp x ∂γ (E i))
           (U : Filter I) (𝓝 (K a b))) →
       ∀ P : (J → ℝ) → List J → ℝ, (∀ x, P x [] = 1) →
       (∀ x a L, P x (a::L) = x a * P x L -
         ∑ j : Fin L.length, K a (L.get j) * P x (L.eraseIdx j.val)) →
       ∀ M : ∀ (i : I) {d : ℕ} (a : (Fin d → E i) → ℝ), MemLp (W (E i) a) 2 (γ (E i)),
       ∀ L : List J,
         let T := Σ j : Fin L.length, Fin (D (L.get j))
         let e := Fintype.equivFin T
         let tensor (i : I) (z : Fin (Fintype.card T) → E i) :=
           ∏ j : Fin L.length, ((B (L.get j)).val i).val.ofLp (fun k => z (e ⟨j,k⟩))
         ∃ F : ∀ i : I, (E i → ℝ) →₂[γ (E i)] ℝ,
           (∃ m : ℕ, ∃ a : (i : I) → (k : Fin m) → (Fin k.val → E i) → ℝ,
             (∀ i k u (σ : Equiv.Perm (Fin k.val)), a i k (u ∘ σ) = a i k u) ∧
             ∀ i, (∑ k, (M i (a i k)).toLp (W (E i) (a i k))) = F i) ∧
           (∀ i, (F i : (E i → ℝ) → ℝ) =ᵐ[γ (E i)] fun x =>
             P (fun j => W (E i) ((B j).val i).val.ofLp x) L) ∧
           Tendsto (fun i => ‖F i - (M i (tensor i)).toLp (W (E i) (tensor i))‖)
             (U : Filter I) (𝓝 0)) := by
  exact ⟨_,fun _ => Iff.rfl,fun T h => Set.ext h⟩

-- 固定前 m 个坐标后，低影响尾部的高斯替换误差趋于零。
set_option maxHeartbeats 3000000 in
lemma replacementFilters  :
    ∃! C₀ : Set (Ultrafilter ℕ), ∀ U, U ∈ C₀ ↔
      (let T := {x : Fin 3 → Fin 3 // (x 1=x 0 ∧ x 2=x 0) ∨ (x 1=x 0+1 ∧ x 2=x 0+2)}
       let atom (a : Fin 3 × Bool) : T := ⟨fun j => a.1 + if a.2 then j else 0, by
         rcases a with ⟨x,b⟩
         cases b <;> simp⟩
       let μ : Measure T := ∑ a, ENNReal.ofReal (1/6) • Measure.dirac (atom a)
       letI : IsProbabilityMeasure μ := by
         constructor
         simp only [μ,Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,
           Set.indicator_univ, Pi.one_apply,smul_eq_mul,mul_one]
         rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by norm_num)]
         rw [Fintype.sum_prod_type]
         norm_num [Fin.sum_univ_three,Fintype.sum_bool]
       let a := Real.sqrt (3/2)
       let b := Real.sqrt (1/2)
       let s (k x : Fin 3) := if k=0 then (1:ℝ) else if k=1 then
         (if x=0 then a else if x=1 then -a else 0) else (if x=2 then -2*b else b)
       let phase (t x : ℝ) := Complex.exp ((t:ℂ)*(x:ℂ)*Complex.I)
       let M (j : Fin 3) : Matrix T (Fin 2) ℝ := fun x k =>
         Real.sqrt (μ.real {x}) * s k.succ (x.val j)
       let X : Bool → Type := fun b => match b with
         | false => T
         | true => EuclideanSpace ℝ T
       let Y : Bool → Type := fun b => match b with
         | false => Fin 3
         | true => ℝ × ℝ
       letI mX : (b : Bool) → MeasurableSpace (X b) := fun b => match b with
         | false => inferInstanceAs (MeasurableSpace T)
         | true => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ T))
       let law (b : Bool) : Measure (X b) := match b with
         | false => μ
         | true => stdGaussian (EuclideanSpace ℝ T)
       let read (b : Bool) (j : Fin 3) : X b → Y b := match b with
         | false => fun x => x.val j
         | true => fun x => MeasurableEquiv.finTwoArrow (((Matrix.toEuclideanLin (M j)ᵀ).toContinuousLinearMap x).ofLp)
       let mode (b : Bool) (k : Fin 3) : Y b → ℝ := match b with
         | true => fun x => (if k = 1 then x.1 else 1) * (if k = 2 then x.2 else 1)
         | false => s k
       let test (n : ℕ) (b : Fin n → Bool) {J : Type} [Fintype J]
           (c : J → (Fin n → Fin 3) → ℝ) (r : J → Fin 3) (β : J → ℝ) (t : ℝ) :=
         ∫ x, phase t (∑ j, β j * ∑ k, c j k * ∏ i, mode (b i) (k i) (read (b i) (r j) (x i)))
           ∂Measure.pi (fun i => law (b i))
       ∀ (N : ℕ → ℕ) (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ)
         (d : ℕ → ℕ) (R W : ℕ → ℝ), (U : Filter ℕ) ≤ atTop →
         (∀ r i w, d r < Fintype.card {l // w l ≠ 0} → c r i w = 0) →
         (∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) → (∀ r, 0 ≤ W r) →
         (∀ r i m (l : Fin (N i)), r < i → m ≤ l.val →
           (∑ k, if k l = 0 then 0 else (c r i k)^2) ≤ W r/(m+1 : ℝ)) →
         ∀ (z : Finset (ℕ × Fin 3)) (β : z → ℝ) (t : ℝ),
           ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ m, ∀ᶠ i in (U : Filter ℕ),
             dist (test (N i) (fun _ => false) (fun j : z => c j.val.1 i) (fun j => j.val.2) β t)
               (test (N i) (fun l => if l.val < m then false else true)
                 (fun j : z => c j.val.1 i) (fun j => j.val.2) β t) ≤ ε m) := by
  exact ⟨_,fun _ => Iff.rfl,fun T h => Set.ext h⟩

-- 三种角色的高斯联合分布由本原张量的极限协方差刻画。
set_option maxHeartbeats 3000000 in
lemma catalogueLaws  :
    ∃! C₀ : Set (ProbabilityMeasure (ℕ → ℝ)), ∀ ν, ν ∈ C₀ ↔
      (let T := {x : Fin 3 → Fin 3 // (x 1=x 0 ∧ x 2=x 0) ∨ (x 1=x 0+1 ∧ x 2=x 0+2)}
       let atom (a : Fin 3 × Bool) : T := ⟨fun j => a.1 + if a.2 then j else 0, by
         rcases a with ⟨x,b⟩
         cases b <;> simp⟩
       let μ : Measure T := ∑ a, ENNReal.ofReal (1/6) • Measure.dirac (atom a)
       letI : IsProbabilityMeasure μ := by
         constructor
         simp only [μ,Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,
           Set.indicator_univ, Pi.one_apply,smul_eq_mul,mul_one]
         rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by norm_num)]
         rw [Fintype.sum_prod_type]
         norm_num [Fin.sum_univ_three,Fintype.sum_bool]
       let a := Real.sqrt (3/2)
       let b := Real.sqrt (1/2)
       let s (k x : Fin 3) := if k=0 then (1:ℝ) else if k=1 then
         (if x=0 then a else if x=1 then -a else 0) else (if x=2 then -2*b else b)
       let phase (t x : ℝ) := Complex.exp ((t:ℂ)*(x:ℂ)*Complex.I)
       let M (j : Fin 3) : Matrix T (Fin 2) ℝ := fun x k =>
         Real.sqrt (μ.real {x}) * s k.succ (x.val j)
       let L := (ℕ × ℕ) ⊕ Unit
       let K := (ℕ × Fin 2) ⊕ (L ⊕ L)
       let γ (X : Type) [Fintype X] := Measure.pi (fun _ : X => gaussianReal 0 1)
       let W (X : Type) [Fintype X] [DecidableEq X] {d : ℕ}
           (a : (Fin d → X) → ℝ) (x : X → ℝ) : ℝ :=
         ∑ u, a u * ∏ i, (aeval (x i) (hermite (Fintype.card {r // u r = i})) : ℝ)
       ∃ (N : ℕ → ℕ) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
       let E (i : ℕ) := Fin (N i) × Fin 2
       let Z (i : ℕ) := Fin (N i) × T
       let V (d : ℕ) (i : ℕ) := {v : EuclideanSpace ℝ (Fin d → E i) //
         ∀ (u : Fin d → E i) (σ : Equiv.Perm (Fin d)), v.ofLp (u ∘ σ) = v.ofLp u}
       let A (d : ℕ) := {v : ∀ i, V d i // ∃ R : ℝ, ∀ i, ‖(v i).val‖ ≤ R}
       ∃ (D : K → ℕ) (B : ∀ k, A (D k)), (∀ k, 0 < D k) ∧
         (∀ k, B k ∈ (primitiveTensors E U (D k)).exists.choose) ∧
         (∃ k, D k = 1 ∧ ∀ i, ((B k).val i).val = 0) ∧
         let lift (i : ℕ) (j : Fin 3) (d : ℕ) : Matrix (Fin d → Z i) (Fin d → E i) ℝ :=
           fun u v => ∏ r, if (u r).1 = (v r).1 then M j (u r).2 (v r).2 else 0
         let F (n i : ℕ) (x : Z i → ℝ) :=
           (Function.partialInv (Encodable.encode : K × Fin 3 → ℕ) n).elim
             (W (Z i) (fun _ : Fin 1 → Z i => 0) x)
             (fun p => W (Z i) ((lift i p.2 (D p.1)) *ᵥ ((B p.1).val i).val.ofLp) x)
         ∃ C : ℕ → ℕ → ℝ,
           (∀ a b, Tendsto (fun i => ∫ x, F a i x * F b i x ∂γ (Z i)) (U : Filter ℕ) (𝓝 (C a b))) ∧
           ∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → ℕ),
             ((ν : Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
               multivariateGaussian 0 (Matrix.of (fun a b => C (f a) (f b)))) := by
  exact ⟨_,fun _ => Iff.rfl,fun T h => Set.ext h⟩

-- 有界次数、能量一致有界的可数族在每个有限投影上收敛到终端读出。
set_option maxHeartbeats 3000000 in
lemma terminalFilters (S : Set (ProbabilityMeasure (ℕ → ℝ))) :
    ∃! C₀ : Set (Ultrafilter ℕ), ∀ U, U ∈ C₀ ↔
      (let T := {x : Fin 3 → Fin 3 // (x 1=x 0 ∧ x 2=x 0) ∨ (x 1=x 0+1 ∧ x 2=x 0+2)}
       let atom (a : Fin 3 × Bool) : T := ⟨fun j => a.1 + if a.2 then j else 0, by
         rcases a with ⟨x,b⟩
         cases b <;> simp⟩
       let μ : Measure T := ∑ a, ENNReal.ofReal (1/6) • Measure.dirac (atom a)
       letI : IsProbabilityMeasure μ := by
         constructor
         simp only [μ,Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,
           Set.indicator_univ, Pi.one_apply,smul_eq_mul,mul_one]
         rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by norm_num)]
         rw [Fintype.sum_prod_type]
         norm_num [Fin.sum_univ_three,Fintype.sum_bool]
       let a := Real.sqrt (3/2)
       let b := Real.sqrt (1/2)
       let s (k x : Fin 3) := if k=0 then (1:ℝ) else if k=1 then
         (if x=0 then a else if x=1 then -a else 0) else (if x=2 then -2*b else b)
       let phase (t x : ℝ) := Complex.exp ((t:ℂ)*(x:ℂ)*Complex.I)
       let L := (ℕ × ℕ) ⊕ Unit
       let K := (ℕ × Fin 2) ⊕ (L ⊕ L)
       let idx (n : ℕ) (j : Fin 3) := Encodable.encode
         ((Sum.inr (Sum.inr ((Encodable.decode (α := L) n).getD (.inr ()))) : K),j)
       let ζ := Measure.infinitePi (fun _ : ℕ => μ)
       let read (j : Fin 3) (x : (ℕ → ℝ) × (ℕ → T)) :=
         ((fun n => x.1 (idx n j)), fun n => (x.2 n).val j)
       ∀ (N : ℕ → ℕ), (∀ i, 0 < N i) → (U : Filter ℕ) ≤ atTop → Tendsto N (U : Filter ℕ) atTop →
       ∀ (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ),
         (∀ r i w, d r < Fintype.card {l // w l ≠ 0} → c r i w = 0) →
         ∀ R : ℕ → ℝ, (∀ r, 0 ≤ R r) → (∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) →
         ∃ (ν : ProbabilityMeasure (ℕ → ℝ)) (Z : ℕ → ((ℕ → ℝ) × (ℕ → Fin 3)) → ℝ),
           ν ∈ S ∧ (∀ r, Measurable (Z r)) ∧
           ∀ (z : Finset (ℕ × Fin 3)) (β : z → ℝ) (t : ℝ),
             Tendsto (fun i => ∫ x : Fin (N i) → T,
               phase t (∑ j : z, β j * ∑ w, c j.val.1 i w * ∏ l, s (w l) ((x l).val j.val.2))
                 ∂Measure.pi (fun _ : Fin (N i) => μ)) (U : Filter ℕ)
               (𝓝 (∫ x, phase t (∑ j : z, β j * Z j.val.1 (read j.val.2 x))
                 ∂((ν : Measure (ℕ → ℝ)).prod ζ)))) := by
  exact ⟨_,fun _ => Iff.rfl,fun T h => Set.ext h⟩

-- 与共振子群的 Haar 分布和三元字分布取积后，正测集能被三种角色同时命中。
set_option maxHeartbeats 3000000 in
lemma hittingLaws  :
    ∃! C₀ : Set (ProbabilityMeasure (ℕ → ℝ)), ∀ ν, ν ∈ C₀ ↔
      (let T := {x : Fin 3 → Fin 3 // (x 1=x 0 ∧ x 2=x 0) ∨ (x 1=x 0+1 ∧ x 2=x 0+2)}
       let atom (a : Fin 3 × Bool) : T := ⟨fun j => a.1 + if a.2 then j else 0, by
         rcases a with ⟨x,b⟩
         cases b <;> simp⟩
       let μ : Measure T := ∑ a, ENNReal.ofReal (1/6) • Measure.dirac (atom a)
       letI : IsProbabilityMeasure μ := by
         constructor
         simp only [μ,Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,
           Set.indicator_univ, Pi.one_apply,smul_eq_mul,mul_one]
         rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by norm_num)]
         rw [Fintype.sum_prod_type]
         norm_num [Fin.sum_univ_three,Fintype.sum_bool]
       let L := (ℕ × ℕ) ⊕ Unit
       let K := (ℕ × Fin 2) ⊕ (L ⊕ L)
       let idx (n : ℕ) (j : Fin 3) := Encodable.encode
         ((Sum.inr (Sum.inr ((Encodable.decode (α := L) n).getD (.inr ()))) : K),j)
       let ζ := Measure.infinitePi (fun _ : ℕ => μ)
       let read (j : Fin 3) (x : (ℕ → ℝ) × (ℕ → T)) :=
         ((fun n => x.1 (idx n j)), fun n => (x.2 n).val j)
       let dual {A : Type} [AddCommGroup A] (R : AddSubgroup A) : AddSubgroup (A → UnitAddCircle) :=
         { carrier := {p | (∀ a b, p (a+b) = p a + p b) ∧ (∀ r ∈ R, p r = 0)}
           zero_mem' := by simp
           add_mem' := by
             rintro p q ⟨hp,hpR⟩ ⟨hq,hqR⟩
             exact ⟨fun a b => by simp [Pi.add_apply,hp,hq,add_add_add_comm],
               fun r hr => by simp [Pi.add_apply,hpR r hr,hqR r hr]⟩
           neg_mem' := by
             rintro p ⟨hp,hpR⟩
             exact ⟨fun a b => by simp [Pi.neg_apply,hp,add_comm],fun r hr => by simp [Pi.neg_apply,hpR r hr]⟩ }
       ∀ {G B : Type} [AddCommGroup G] [Countable G] [AddCommGroup B]
         (F : G →+ (Fin 3 → B)), Function.Injective F →
         let R : AddSubgroup (Fin 3 → G) := (show (Fin 3 → G) →+ (T → B) from
           { toFun := fun a x => ∑ j, F (a j) (x.val j)
             map_zero' := by ext x; simp
             map_add' := by intro a b; ext x; simp [Finset.sum_add_distrib] }).ker
         let D := dual R
         let V := dual (⊥ : AddSubgroup G)
         letI : MeasurableSpace D := borel D
         letI : MeasurableSpace V := borel V
         letI : BorelSpace D := ⟨rfl⟩
         ∀ [CompactSpace D],
         let H := Measure.addHaarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts D)
         let η := (H.prod (ν : Measure (ℕ → ℝ))).prod ζ
         let role (j : Fin 3) (x : (D × (ℕ → ℝ)) × (ℕ → T)) : V × ((ℕ → ℝ) × (ℕ → Fin 3)) :=
           (⟨fun g => x.1.1.val (fun k => if j=k then g else 0), by
             refine ⟨fun a b => ?_,fun g hg => ?_⟩
             · rw [← x.1.1.property.1]
               apply congrArg x.1.1.val
               funext k
               by_cases h : j=k <;> simp [h]
             · have h : g=0 := hg
               subst g
               simp only [ite_self]
               exact x.1.1.property.2 0 R.zero_mem⟩, read j (x.1.2,x.2))
         ∀ {Y : Type} [MeasurableSpace Y] (f : V × ((ℕ → ℝ) × (ℕ → Fin 3)) → Y),
           Measurable f → ∀ Q : Set Y, MeasurableSet Q →
           0 < (η.map (f ∘ role 0)) Q → 0 < η {x | ∀ j, f (role j x) ∈ Q}) := by
  exact ⟨_,fun _ => Iff.rfl,fun T h => Set.ext h⟩

def H1 : Prop :=
  (∀ (I J : Type) (E : I → Type) [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (U : Ultrafilter I), U ∈ (wickFilters E J).exists.choose) ∧ (∀ U, U ∈ replacementFilters.exists.choose)
def H2 : Prop :=
  (∀ (I J : Type) (E : I → Type) [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (U : Ultrafilter I), U ∈ (wickFilters E J).exists.choose) → (∀ U, U ∈ replacementFilters.exists.choose) → ∀ U, U ∈ (terminalFilters catalogueLaws.exists.choose).exists.choose
def H3 : Prop :=
  (∀ (I J : Type) (E : I → Type) [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (U : Ultrafilter I), U ∈ (wickFilters E J).exists.choose) → catalogueLaws.exists.choose ⊆ hittingLaws.exists.choose
def H4 : Prop :=
  (∀ U, U ∈ (terminalFilters catalogueLaws.exists.choose).exists.choose) → (catalogueLaws.exists.choose ⊆ hittingLaws.exists.choose) →
  (let a := Real.sqrt (3/2)
  let b := Real.sqrt (1/2)
  let s (k x : Fin 3) := if k=0 then (1:ℝ) else if k=1 then
    (if x=0 then a else if x=1 then -a else 0) else (if x=2 then -2*b else b)
  ∀ ε : ℝ, 0<ε → ∃ D : ℕ, ∃ δ : ℝ, 0<δ ∧
  ∀ (n : ℕ) (f g h : (Fin n → Fin 3) → ℂ),
  (∀ x, ‖f x‖≤1) → (∀ x, ‖g x‖≤1) → (∀ x, ‖h x‖≤1) →
  ε ≤ ‖∑ x, ∑ z, ∑ y, ((∏ i, if (y i=x i ∧ z i=x i) ∨ (y i=x i+1 ∧ z i=x i+2)
    then 1/6 else 0 : ℝ) : ℂ) * (g y * f x * h z)‖ →
  let w := (∏ _i : Fin n, 1/3 : ℝ)
  ∃ P : {p : Fin n → Fin 3 → ℂ // ∀ i x, ‖p i x‖=1}, ∃ L : (Fin n → Fin 3) → ℂ,
    (∀ i, P.val i 0=1) ∧
    (∀ k : Fin n → Fin 3, D < (Finset.univ.filter fun i => k i ≠ 0).card →
       ∑ x, (w:ℂ) * (L x * star ((∏ i, s (k i) (x i) : ℝ) : ℂ)) = 0) ∧
    (∑ x, w * ‖L x‖^2) ≤ 1 ∧
    δ ≤ ‖∑ x, (w:ℂ) * (f x * star (L x * ∏ i, P.val i (x i)))‖) →
  ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
  ∀ A : Finset (Fin n → ZMod 3), α * 3 ^ n ≤ (A.card : ℝ) →
    c * 6 ^ n ≤ ((Green17.numRestrictedAPs A + A.card : ℕ) : ℝ)
theorem main : H1 → H2 → H3 → H4 → OMA.R_Green17_green_17_parts_ii_R3.H3 :=
  fun h k m f => f (k h.1 h.2) (m h.1)
end
end OMA.R_Green17_green_17_parts_ii_R3_H3_R1
