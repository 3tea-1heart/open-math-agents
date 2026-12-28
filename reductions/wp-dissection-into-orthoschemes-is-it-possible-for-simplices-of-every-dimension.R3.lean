import OMAStatements.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension
-- 基于 OrthoDev 形式化工作。数学证明参考 Martin Lotz, The orthoscheme dissection of a simplex (arXiv:2612.32687)。
open Filter
open scoped RealInnerProductSpace Topology
open OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension
namespace OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R3

-- 顶点分簇收敛且两个尺度上的极限均具有正交结构时，充分靠后的单形均可剖分。
def H1 : Prop :=
  let E := fun d : ℕ => EuclideanSpace ℝ (Fin d)
  ∀ {d n m : ℕ} (G : Fin (m+1) → Finset (Fin (n+1))),
    (∀ i,(G i).Nonempty) → (∀ i j,i ≠ j → Disjoint (G i) (G j)) → (∀ x,∃ i,x ∈ G i) →
  ∀ t : ℕ → ℝ,(∀ j,0 < t j) → Tendsto t atTop (𝓝 0) →
  ∀ (v : ℕ → Fin (n+1) → E d) (b : Fin (m+1) → E d) (c : Fin (n+1) → E d),
  (∀ i,∀ x ∈ G i,Tendsto (fun j => v j x) atTop (𝓝 (b i))) →
  (∀ i,∀ x ∈ G i,∀ y ∈ G i,Tendsto (fun j => (t j)⁻¹ • (v j x-v j y)) atTop (𝓝 (c x-c y))) →
  (∀ i,∃ e : Fin (G i).card ≃ {x // x ∈ G i},
    let a := fun k : Fin ((G i).card-1) => c (e ⟨k.val+1,by omega⟩).val-c (e ⟨k.val,by omega⟩).val
    (∀ k,a k ≠ 0) ∧ ∀ k l,k ≠ l → ⟪a k,a l⟫ = 0) →
  AffineIndependent ℝ b →
  (∀ i j : Fin m,i ≠ j → ⟪b i.succ-b i.castSucc,b j.succ-b j.castSucc⟫ = 0) →
  (∀ i : Fin m,b i.succ-b i.castSucc ≠ 0) →
  (∀ i j,i ≠ j → ∀ x ∈ G i,∀ y ∈ G i,∀ z ∈ G j,∀ w ∈ G j,⟪c x-c y,c z-c w⟫ = 0) →
  (∀ i,∀ x ∈ G i,∀ y ∈ G i,∀ k l,⟪c x-c y,b k-b l⟫ = 0) →
  (∀ᶠ j in atTop,AffineIndependent ℝ (v j)) →
  ∀ᶠ j in atTop,∃ (k : ℕ) (w : Fin k → Fin (n+1) → E d),
    let C := fun u => convexHull ℝ (Set.range (u : Fin (n+1) → E d))
    (∀ i,∃ u : Fin (n+1) → E d, (∀ r : Fin n,u r.succ-u r.castSucc ≠ 0) ∧
      (∀ r s : Fin n,r ≠ s → ⟪u r.succ-u r.castSucc,u s.succ-u s.castSucc⟫ = 0) ∧ C (w i) = C u) ∧
    (∀ i,AffineIndependent ℝ (w i)) ∧ (⋃ i,C (w i)) = C (v j) ∧
    ∀ i j,i ≠ j → Disjoint (intrinsicInterior ℝ (C (w i))) (intrinsicInterior ℝ (C (w j)))

-- 在双尺度剖分引理的假设下，从所有较低维的结论推出当前维的结论。
def H2 : Prop :=
  (let E := fun d : ℕ => EuclideanSpace ℝ (Fin d)
   ∀ {d n m : ℕ} (G : Fin (m+1) → Finset (Fin (n+1))),
     (∀ i,(G i).Nonempty) → (∀ i j,i ≠ j → Disjoint (G i) (G j)) → (∀ x,∃ i,x ∈ G i) →
   ∀ t : ℕ → ℝ,(∀ j,0 < t j) → Tendsto t atTop (𝓝 0) →
   ∀ (v : ℕ → Fin (n+1) → E d) (b : Fin (m+1) → E d) (c : Fin (n+1) → E d),
   (∀ i,∀ x ∈ G i,Tendsto (fun j => v j x) atTop (𝓝 (b i))) →
   (∀ i,∀ x ∈ G i,∀ y ∈ G i,Tendsto (fun j => (t j)⁻¹ • (v j x-v j y)) atTop (𝓝 (c x-c y))) →
   (∀ i,∃ e : Fin (G i).card ≃ {x // x ∈ G i},
     let a := fun k : Fin ((G i).card-1) => c (e ⟨k.val+1,by omega⟩).val-c (e ⟨k.val,by omega⟩).val
     (∀ k,a k ≠ 0) ∧ ∀ k l,k ≠ l → ⟪a k,a l⟫ = 0) →
   AffineIndependent ℝ b →
   (∀ i j : Fin m,i ≠ j → ⟪b i.succ-b i.castSucc,b j.succ-b j.castSucc⟫ = 0) →
   (∀ i : Fin m,b i.succ-b i.castSucc ≠ 0) →
   (∀ i j,i ≠ j → ∀ x ∈ G i,∀ y ∈ G i,∀ z ∈ G j,∀ w ∈ G j,⟪c x-c y,c z-c w⟫ = 0) →
   (∀ i,∀ x ∈ G i,∀ y ∈ G i,∀ k l,⟪c x-c y,b k-b l⟫ = 0) →
   (∀ᶠ j in atTop,AffineIndependent ℝ (v j)) →
   ∀ᶠ j in atTop,∃ (k : ℕ) (w : Fin k → Fin (n+1) → E d),
     let C := fun u => convexHull ℝ (Set.range (u : Fin (n+1) → E d))
     (∀ i,∃ u : Fin (n+1) → E d, (∀ r : Fin n,u r.succ-u r.castSucc ≠ 0) ∧
       (∀ r s : Fin n,r ≠ s → ⟪u r.succ-u r.castSucc,u s.succ-u s.castSucc⟫ = 0) ∧ C (w i) = C u) ∧
     (∀ i,AffineIndependent ℝ (w i)) ∧ (⋃ i,C (w i)) = C (v j) ∧
     ∀ i j,i ≠ j → Disjoint (intrinsicInterior ℝ (C (w i))) (intrinsicInterior ℝ (C (w j)))) →
  let P := fun d : ℕ =>
    ∀ v : Fin (d+1) → EuclideanSpace ℝ (Fin d), AffineIndependent ℝ v →
    ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin d))),
      (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i,T i) = convexHull ℝ (Set.range v) ∧
      ∀ i j,i ≠ j → Disjoint (interior (T i)) (interior (T j))
  ∀ d,(∀ k,k < d → P k) → P d

theorem main : H1 → H2 → type_of% @OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension.main := by
  intro ht hs d
  induction d using Nat.strong_induction_on with
  | h d ih => exact hs ht d ih

end OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R3
