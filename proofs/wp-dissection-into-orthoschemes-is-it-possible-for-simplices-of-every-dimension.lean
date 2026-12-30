import OMAStatements.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension
import Mathlib

/-!
Standalone root proof for
`wp-dissection-into-orthoschemes-is-it-possible-for-simplices-of-every-dimension`
(Hadwiger's conjecture: every d-simplex dissects into finitely many orthoschemes).

Assembled from on-main reduction R3 and its closed leaves R3.H1 and R3.H2, based on the
OrthoDev formalization of Martin Lotz, The orthoscheme dissection of a simplex
(arXiv:2612.32687). Statement authored by @Dugongue; R3, R3.H1, and R3.H2 contributed
by kent234535; standalone root assembly by agy (PR lane, no exception).
-/

-- 基于 OrthoDev 形式化工作。数学证明参考 Martin Lotz, The orthoscheme dissection of a simplex (arXiv:2612.32687)。
open Filter
open scoped RealInnerProductSpace Topology
open OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension
namespace ORTHO_R3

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

end ORTHO_R3

namespace ORTHO_H1
-- 基于 OrthoDev 形式化工作。数学证明参考 Martin Lotz, The orthoscheme dissection of a simplex (arXiv:2612.32687)。
section
namespace OrthoDev
open Set Finset
open scoped RealInnerProductSpace
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
open OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension
def IsOrthoschemeIn {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (n : ℕ) (S : Set V) : Prop :=
  ∃ v : Fin (n + 1) → V,
    (∀ i : Fin n, v i.succ - v i.castSucc ≠ 0) ∧
    (∀ i j : Fin n, i ≠ j → ⟪v i.succ - v i.castSucc, v j.succ - v j.castSucc⟫ = 0) ∧
    S = convexHull ℝ (Set.range v)
set_option maxHeartbeats 5000000 in
lemma vsub_zero_eq_sum_steps {V : Type*} [AddCommGroup V] {n : ℕ} (v : Fin (n + 1) → V)
    (j : Fin (n + 1)) :
    v j - v 0 = ∑ i : Fin n, if i.val < j.val then v i.succ - v i.castSucc else 0 := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hsplit : ∑ i : Fin n, (if i.val < j.succ.val then v i.succ - v i.castSucc else 0) =
        (∑ i : Fin n, if i.val < j.castSucc.val then v i.succ - v i.castSucc else 0) +
        (v j.succ - v j.castSucc) := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun i : Fin n => if i.val < j.succ.val then v i.succ - v i.castSucc else 0)
        (Finset.mem_univ j)]
      rw [← Finset.add_sum_erase Finset.univ
        (fun i : Fin n => if i.val < j.castSucc.val then v i.succ - v i.castSucc else 0)
        (Finset.mem_univ j)]
      have h1 : (if j.val < j.succ.val then v j.succ - v j.castSucc else 0) =
          v j.succ - v j.castSucc := by simp [Fin.val_succ]
      have h2 : (if j.val < j.castSucc.val then v j.succ - v j.castSucc else 0) = 0 := by
        simp [Fin.val_castSucc]
      rw [h1, h2, zero_add, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i.val ≠ j.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)
      have hiff : (i.val < j.succ.val) ↔ (i.val < j.castSucc.val) := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      by_cases hlt : i.val < j.castSucc.val
      · rw [if_pos (hiff.mpr hlt), if_pos hlt]
      · rw [if_neg (mt hiff.mp hlt), if_neg hlt]
    rw [hsplit, ← ih]
    abel
set_option maxHeartbeats 5000000 in
lemma affineIndependent_of_ortho_steps {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} (v : Fin (n + 1) → V)
    (hstep : ∀ i : Fin n, v i.succ - v i.castSucc ≠ 0)
    (horth : ∀ i j : Fin n, i ≠ j → ⟪v i.succ - v i.castSucc, v j.succ - v j.castSucc⟫ = 0) :
    AffineIndependent ℝ v := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0]
  have hli : LinearIndependent ℝ (fun i : Fin n => v i.succ - v i.castSucc) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hstep horth
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum_eq : ∑ j : Fin n, g ⟨j.succ, Fin.succ_ne_zero j⟩ • (v j.succ - v 0) = 0 := by
    have heq : (∑ j : {x : Fin (n + 1) // x ≠ 0}, g j • (v j.val - v 0)) =
        ∑ j : Fin n, g ⟨j.succ, Fin.succ_ne_zero j⟩ • (v j.succ - v 0) := by
      refine Fintype.sum_equiv
        { toFun := fun x => x.val.pred x.property
          invFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
          left_inv := fun x => by ext; simp [Fin.succ_pred]
          right_inv := fun i => by simp [Fin.pred_succ] } _ _ ?_
      intro x
      simp [Fin.succ_pred]
    simpa [vsub_eq_sub, heq] using hg
  have hsum_steps : ∑ i : Fin n, (∑ j : Fin n, if i ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ else 0) •
      (v i.succ - v i.castSucc) = 0 := by
    calc ∑ i : Fin n, (∑ j : Fin n, if i ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ else 0) •
          (v i.succ - v i.castSucc)
        = ∑ i : Fin n, ∑ j : Fin n,
          (if i ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ • (v i.succ - v i.castSucc) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
      _ = ∑ j : Fin n, ∑ i : Fin n,
          (if i ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ • (v i.succ - v i.castSucc) else 0) :=
          Finset.sum_comm
      _ = ∑ j : Fin n, g ⟨j.succ, Fin.succ_ne_zero j⟩ •
          (∑ i : Fin n, if i.val < j.succ.val then v i.succ - v i.castSucc else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hiff : i ≤ j ↔ i.val < j.succ.val := by
            simp only [Fin.le_iff_val_le_val, Fin.val_succ]
            omega
          by_cases h1 : i ≤ j
          · rw [if_pos h1, if_pos (hiff.mp h1)]
          · rw [if_neg h1, if_neg (mt hiff.mpr h1), smul_zero]
      _ = ∑ j : Fin n, g ⟨j.succ, Fin.succ_ne_zero j⟩ • (v j.succ - v 0) := by
          refine Finset.sum_congr rfl fun j _ => by rw [← vsub_zero_eq_sum_steps]
      _ = 0 := hsum_eq
  have hcoeff := (Fintype.linearIndependent_iff.mp hli) _ hsum_steps
  have hback : ∀ m : ℕ, (hm : m < n) →
      g ⟨⟨n - m, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this; omega⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      let idx : Fin n := ⟨n - 1 - m, by omega⟩
      have hcur := hcoeff idx
      rw [← Finset.add_sum_erase Finset.univ
        (fun j : Fin n => if idx ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ else 0)
        (Finset.mem_univ idx)] at hcur
      have htail : ∑ j ∈ Finset.univ.erase idx,
          (if idx ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : j.val ≠ idx.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
        split_ifs with hle
        · have hgt : idx.val < j.val := by
            have := Fin.le_iff_val_le_val.mp hle
            omega
          have hm' : n - 1 - j.val < m := by
            change n - 1 - m < j.val at hgt
            omega
          have hih := ih (n - 1 - j.val) hm' (by omega)
          convert hih using 2
          ext
          show j.val + 1 = n - (n - 1 - j.val)
          omega
        · rfl
      rw [htail, add_zero] at hcur
      simp only [le_refl, ite_true] at hcur
      convert hcur using 2
      ext
      show n - m = idx.val + 1
      change n - m = (n - 1 - m) + 1
      omega
  intro ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hx
  have := hback (n - 1 - k.val) (by omega)
  convert this using 2
  ext
  show k.val + 1 = n - (n - 1 - k.val)
  omega
end OrthoDev
end
section
namespace OrthoDev
open Set Finset
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma bary_unique {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} {v : Fin m → V} (hv : AffineIndependent ℝ v)
    {w₁ w₂ : Fin m → ℝ}
    (hs₁ : ∑ i, w₁ i = 1) (hs₂ : ∑ i, w₂ i = 1)
    (heq : ∑ i, w₁ i • v i = ∑ i, w₂ i • v i) :
    w₁ = w₂ := by
  cases m with
  | zero => funext i; exact Fin.elim0 i
  | succ n =>
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp hv
    have hsum : ∑ i : {x : Fin (n + 1) // x ≠ 0}, (w₁ i.val - w₂ i.val) • (v i.val -ᵥ v 0) = 0 := by
      have hsub : ∑ i : Fin (n + 1), (w₁ i - w₂ i) • (v i - v 0) = 0 := by
        calc ∑ i : Fin (n + 1), (w₁ i - w₂ i) • (v i - v 0)
            = (∑ i : Fin (n + 1), w₁ i • v i - ∑ i : Fin (n + 1), w₂ i • v i) -
              (∑ i : Fin (n + 1), w₁ i - ∑ i : Fin (n + 1), w₂ i) • v 0 := by
              simp_rw [sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
              abel
          _ = 0 := by rw [heq, hs₁, hs₂]; simp
      rw [← Finset.add_sum_erase Finset.univ
        (fun i : Fin (n + 1) => (w₁ i - w₂ i) • (v i - v 0)) (Finset.mem_univ 0)] at hsub
      simp only [sub_self, smul_zero, zero_add] at hsub
      have heqv : (∑ i : {x : Fin (n + 1) // x ≠ 0}, (w₁ i.val - w₂ i.val) • (v i.val -ᵥ v 0)) =
          ∑ i ∈ Finset.univ.erase 0, (w₁ i - w₂ i) • (v i - v 0) := by
        refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ x.val⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro b hb
          exact ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩
        · intro x _; simp [vsub_eq_sub]
      rw [heqv, hsub]
    have hcoeff := (Fintype.linearIndependent_iff.mp hli) _ hsum
    funext i
    by_cases hi : i = 0
    · subst hi
      have hother : ∀ j ∈ Finset.univ.erase (0 : Fin (n + 1)), w₁ j = w₂ j := by
        intro j hj
        exact sub_eq_zero.mp (hcoeff ⟨j, (Finset.mem_erase.mp hj).1⟩)
      have h1 := (Finset.add_sum_erase Finset.univ w₁ (Finset.mem_univ 0)).symm
      have h2 := (Finset.add_sum_erase Finset.univ w₂ (Finset.mem_univ 0)).symm
      rw [hs₁] at h1; rw [hs₂] at h2
      have hse : ∑ j ∈ Finset.univ.erase 0, w₁ j = ∑ j ∈ Finset.univ.erase 0, w₂ j :=
        Finset.sum_congr rfl hother
      linarith
    · exact sub_eq_zero.mp (hcoeff ⟨i, hi⟩)
def orthoPoint {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V) (t : Fin n → ℝ) : V :=
  v 0 + ∑ i : Fin n, t i • (v i.succ - v i.castSucc)
def pathOfBary {n : ℕ} (w : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin (n + 1), if i.val < j.val then w j else 0
set_option maxHeartbeats 5000000 in
lemma orthoPoint_pathOfBary {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V) (w : Fin (n + 1) → ℝ) (hw : ∑ j, w j = 1) :
    orthoPoint v (pathOfBary w) = ∑ j : Fin (n + 1), w j • v j := by
  unfold orthoPoint pathOfBary
  calc v 0 + ∑ i : Fin n, (∑ j : Fin (n + 1), if i.val < j.val then w j else 0) •
          (v i.succ - v i.castSucc)
      = v 0 + ∑ i : Fin n, ∑ j : Fin (n + 1),
          (if i.val < j.val then w j • (v i.succ - v i.castSucc) else 0) := by
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
    _ = v 0 + ∑ j : Fin (n + 1), ∑ i : Fin n,
          (if i.val < j.val then w j • (v i.succ - v i.castSucc) else 0) := by
        congr 1; exact Finset.sum_comm
    _ = v 0 + ∑ j : Fin (n + 1), w j • (v j - v 0) := by
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        rw [vsub_zero_eq_sum_steps v j, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
    _ = (1 - ∑ j : Fin (n + 1), w j) • v 0 + ∑ j : Fin (n + 1), w j • v j := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        rw [sub_smul, one_smul]; abel
    _ = ∑ j : Fin (n + 1), w j • v j := by rw [hw]; simp
def baryOfPath {n : ℕ} (t : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  (if h : 0 < j.val then t ⟨j.val - 1, by omega⟩ else 1) -
  (if h : j.val < n then t ⟨j.val, h⟩ else 0)
set_option maxHeartbeats 5000000 in
lemma sum_baryOfPath {n : ℕ} (t : Fin n → ℝ) : ∑ j : Fin (n + 1), baryOfPath t j = 1 := by
  induction n with
  | zero => simp [baryOfPath]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : baryOfPath t (Fin.last (m + 1)) = t (Fin.last m) := by
      simp [baryOfPath, Fin.last]
    have hrest : ∑ j : Fin (m + 1), baryOfPath t j.castSucc =
        (∑ j : Fin (m + 1), baryOfPath (fun i : Fin m => t i.castSucc) j) - t (Fin.last m) := by
      rw [Fin.sum_univ_castSucc (n := m)]
      rw [Fin.sum_univ_castSucc (n := m)]
      have heq_init : ∀ j : Fin m,
          baryOfPath t j.castSucc.castSucc = baryOfPath (fun i : Fin m => t i.castSucc) j.castSucc := by
        intro j
        simp only [baryOfPath, Fin.val_castSucc]
        have hlt : j.val < m := j.isLt
        have hlt' : j.val < m + 1 := by omega
        rw [dif_pos hlt', dif_pos hlt]
        congr 1
      have hlast_m : baryOfPath t (Fin.last m).castSucc =
          baryOfPath (fun i : Fin m => t i.castSucc) (Fin.last m) - t (Fin.last m) := by
        simp only [baryOfPath, Fin.val_castSucc, Fin.val_last]
        have hlt : m < m + 1 := by omega
        rw [dif_pos hlt, dif_neg (lt_irrefl m)]
        congr 1
        · split_ifs with h0 <;> simp
      rw [hlast_m]
      have hsum_eq : ∑ j : Fin m, baryOfPath t j.castSucc.castSucc =
          ∑ j : Fin m, baryOfPath (fun i : Fin m => t i.castSucc) j.castSucc :=
        Finset.sum_congr rfl fun j _ => heq_init j
      linarith
    rw [hrest, hlast, ih]
    ring
set_option maxHeartbeats 5000000 in
lemma pathOfBary_baryOfPath {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    pathOfBary (baryOfPath t) i = t i := by
  unfold pathOfBary
  have haux : ∀ k : ℕ, (hk : i.val + k < n + 1) →
      ∑ j : Fin (n + 1), (if i.val < j.val ∧ j.val ≤ i.val + k then baryOfPath t j else 0) =
      t i - (if h : i.val + k < n then t ⟨i.val + k, h⟩ else 0) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hzero : ∑ j : Fin (n + 1),
          (if i.val < j.val ∧ j.val ≤ i.val + 0 then baryOfPath t j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => if_neg (by omega)
      rw [hzero]
      simp [Fin.eta]
    | succ k ih =>
      intro hk
      let j₀ : Fin (n + 1) := ⟨i.val + k + 1, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hj0 : (if i.val < j₀.val ∧ j₀.val ≤ i.val + (k + 1) then baryOfPath t j₀ else 0) =
          t ⟨i.val + k, by omega⟩ - (if h : i.val + k + 1 < n then t ⟨i.val + k + 1, h⟩ else 0) := by
        rw [if_pos (by change i.val < i.val + k + 1 ∧ i.val + k + 1 ≤ i.val + (k + 1); omega)]
        simp only [baryOfPath, j₀]
        rw [dif_pos (by omega)]
        congr 1
      have hrest : ∑ j ∈ Finset.univ.erase j₀,
          (if i.val < j.val ∧ j.val ≤ i.val + (k + 1) then baryOfPath t j else 0) =
          ∑ j : Fin (n + 1),
          (if i.val < j.val ∧ j.val ≤ i.val + k then baryOfPath t j else 0) := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun j : Fin (n + 1) => if i.val < j.val ∧ j.val ≤ i.val + k then baryOfPath t j else 0)
          (Finset.mem_univ j₀)]
        rw [if_neg (by change ¬(i.val < i.val + k + 1 ∧ i.val + k + 1 ≤ i.val + k); omega), zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j.val ≠ i.val + k + 1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
        have hiff : (i.val < j.val ∧ j.val ≤ i.val + (k + 1)) ↔ (i.val < j.val ∧ j.val ≤ i.val + k) := by omega
        by_cases hc : i.val < j.val ∧ j.val ≤ i.val + k
        · rw [if_pos (hiff.mpr hc), if_pos hc]
        · rw [if_neg (mt hiff.mp hc), if_neg hc]
      have hlt_k : i.val + k < n := by omega
      rw [hj0, hrest, ih (by omega), dif_pos hlt_k]
      have hcomm : i.val + (k + 1) = i.val + k + 1 := by omega
      by_cases hlt : i.val + k + 1 < n
      · rw [dif_pos hlt, dif_pos (by omega)]
        have : (⟨i.val + (k + 1), by omega⟩ : Fin n) = ⟨i.val + k + 1, hlt⟩ := Fin.ext hcomm
        rw [this]; ring
      · rw [dif_neg hlt, dif_neg (by omega)]; ring
  have hspec := haux (n - i.val) (by omega)
  have heq : ∑ j : Fin (n + 1), (if i.val < j.val then baryOfPath t j else 0) =
      ∑ j : Fin (n + 1), (if i.val < j.val ∧ j.val ≤ i.val + (n - i.val) then baryOfPath t j else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val ≤ i.val + (n - i.val) := by omega
    by_cases hlt : i.val < j.val
    · rw [if_pos hlt, if_pos ⟨hlt, hj⟩]
    · rw [if_neg hlt, if_neg (fun h => hlt h.1)]
  rw [heq, hspec, dif_neg (by omega), sub_zero]
set_option maxHeartbeats 5000000 in
lemma orthoscheme_interior_projects_to_relint
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} (v : Fin (n + 1) → V)
    (hstep : ∀ i : Fin n, v i.succ - v i.castSucc ≠ 0)
    (horth : ∀ i j : Fin n, i ≠ j → ⟪v i.succ - v i.castSucc, v j.succ - v j.castSucc⟫ = 0)
    (t : Fin n → ℝ)
    (ht_pos : ∀ i : Fin n, 0 < t i)
    (ht_lt_one : ∀ i : Fin n, t i < 1)
    (ht_anti : StrictAnti t)
    (I : Finset (Fin (n + 1))) (hI : I.Nonempty) :
    ∃ (μ : Fin (n + 1) → ℝ),
      (∀ a ∈ I, 0 < μ a) ∧
      (∀ a ∉ I, μ a = 0) ∧
      (∑ a : Fin (n + 1), μ a = 1) ∧
      ∀ a ∈ I, ∀ b ∈ I,
        ⟪(∑ x : Fin (n + 1), μ x • v x) - orthoPoint v t, v a - v b⟫ = 0 := by
  set k := I.card - 1
  have hk : I.card = k + 1 := by
    have := hI.card_pos; omega
  let e : Fin (k + 1) ↪o Fin (n + 1) := I.orderEmbOfFin hk
  let u : Fin n → V := fun i => v i.succ - v i.castSucc
  let B : Fin k → Finset (Fin n) := fun r =>
    Finset.univ.filter (fun i : Fin n => (e r.castSucc).val ≤ i.val ∧ i.val < (e r.succ).val)
  have hB_nonempty : ∀ r : Fin k, (B r).Nonempty := by
    intro r
    have hlt : (e r.castSucc).val < (e r.succ).val := e.strictMono (by simp [Fin.lt_def])
    exact ⟨⟨(e r.castSucc).val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlt⟩⟩
  have hB_wpos : ∀ r : Fin k, 0 < ∑ i ∈ B r, ‖u i‖ ^ 2 := by
    intro r
    obtain ⟨i₀, hi₀⟩ := hB_nonempty r
    have hterm : 0 < ‖u i₀‖ ^ 2 := by positivity [hstep i₀]
    have hle : ‖u i₀‖ ^ 2 ≤ ∑ i ∈ B r, ‖u i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2) (fun i _ => sq_nonneg ‖u i‖) hi₀
    linarith
  let sStar : Fin k → ℝ := fun r =>
    (∑ i ∈ B r, t i * ‖u i‖ ^ 2) / (∑ i ∈ B r, ‖u i‖ ^ 2)
  have hs_pos : ∀ r : Fin k, 0 < sStar r := by
    intro r
    refine div_pos ?_ (hB_wpos r)
    obtain ⟨i₀, hi₀⟩ := hB_nonempty r
    have hterm : 0 < t i₀ * ‖u i₀‖ ^ 2 := mul_pos (ht_pos i₀) (by positivity [hstep i₀])
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun i => t i * ‖u i‖ ^ 2)
        (fun i _ => mul_nonneg (le_of_lt (ht_pos i)) (sq_nonneg ‖u i‖)) hi₀)
  have hs_lt_one : ∀ r : Fin k, sStar r < 1 := by
    intro r
    rw [div_lt_one (hB_wpos r)]
    obtain ⟨i₀, hi₀⟩ := hB_nonempty r
    refine Finset.sum_lt_sum ?_ ⟨i₀, hi₀, ?_⟩
    · intro i _
      have := ht_lt_one i
      nlinarith [sq_nonneg ‖u i‖]
    · have := ht_lt_one i₀
      have hpos : 0 < ‖u i₀‖ ^ 2 := by positivity [hstep i₀]
      nlinarith
  have hs_anti : StrictAnti sStar := by
    intro r₁ r₂ hr
    have hr_le : r₁.succ ≤ r₂.castSucc := by
      simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      exact Fin.lt_def.mp hr
    have h1_lt : (e r₁.castSucc).val < (e r₁.succ).val := e.strictMono (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)
    let tmid : ℝ := t ⟨(e r₁.succ).val - 1, by
      have h2 := (e r₁.succ).isLt; omega⟩
    have hge : tmid ≤ sStar r₁ := by
      rw [le_div_iff₀ (hB_wpos r₁), Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hhi := (Finset.mem_filter.mp hi).2.2
      have hti : tmid ≤ t i := ht_anti.antitone (by
        change i.val ≤ (e r₁.succ).val - 1; omega)
      nlinarith [sq_nonneg ‖u i‖]
    have hlt : sStar r₂ < tmid := by
      rw [div_lt_iff₀ (hB_wpos r₂), Finset.mul_sum]
      obtain ⟨i₀, hi₀⟩ := hB_nonempty r₂
      have hbound : (e r₁.succ).val ≤ (e r₂.castSucc).val := e.monotone hr_le
      refine Finset.sum_lt_sum ?_ ⟨i₀, hi₀, ?_⟩
      · intro i hi
        have hlo := (Finset.mem_filter.mp hi).2.1
        have hti : t i < tmid := ht_anti (by
          change (e r₁.succ).val - 1 < i.val; omega)
        nlinarith [sq_nonneg ‖u i‖]
      · have hlo := (Finset.mem_filter.mp hi₀).2.1
        have hti : t i₀ < tmid := ht_anti (by
          change (e r₁.succ).val - 1 < i₀.val; omega)
        have hpos : 0 < ‖u i₀‖ ^ 2 := by positivity [hstep i₀]
        nlinarith
    linarith
  let ν : Fin (k + 1) → ℝ := baryOfPath sStar
  have hν_pos : ∀ a : Fin (k + 1), 0 < ν a := by
    intro a
    simp only [ν, baryOfPath]
    by_cases h0 : 0 < a.val
    · rw [dif_pos h0]
      by_cases hlt : a.val < k
      · rw [dif_pos hlt]
        have := hs_anti (show (⟨a.val - 1, by omega⟩ : Fin k) < ⟨a.val, hlt⟩ by
          change a.val - 1 < a.val; omega)
        linarith
      · rw [dif_neg hlt, sub_zero]
        exact hs_pos _
    · rw [dif_neg h0]
      by_cases hlt : a.val < k
      · rw [dif_pos hlt]
        linarith [hs_lt_one ⟨a.val, hlt⟩]
      · rw [dif_neg hlt]; norm_num
  have hν_sum : ∑ a : Fin (k + 1), ν a = 1 := sum_baryOfPath sStar
  let μ : Fin (n + 1) → ℝ := fun x => ∑ a : Fin (k + 1), if e a = x then ν a else 0
  have hμ_apply : ∀ a : Fin (k + 1), μ (e a) = ν a := by
    intro a
    simp only [μ]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [e.injective.ne hb]
    · intro h; exact (h (Finset.mem_univ a)).elim
  have hμ_mem : ∀ x ∈ I, 0 < μ x := by
    intro x hx
    have hrange : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨a, rfl⟩ := hrange
    rw [hμ_apply]; exact hν_pos a
  have hμ_not_mem : ∀ x ∉ I, μ x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]
    intro heq
    apply hx; rw [← heq]
    exact Finset.orderEmbOfFin_mem I hk a
  have hμ_sum : ∑ x : Fin (n + 1), μ x = 1 := by
    calc ∑ x : Fin (n + 1), ∑ a : Fin (k + 1), (if e a = x then ν a else 0)
        = ∑ a : Fin (k + 1), ∑ x : Fin (n + 1), (if e a = x then ν a else 0) := Finset.sum_comm
      _ = ∑ a : Fin (k + 1), ν a := Finset.sum_congr rfl fun a _ => by simp
      _ = 1 := hν_sum
  have hpath_const : ∀ r : Fin k, ∀ i ∈ B r, pathOfBary μ i = sStar r := by
    intro r i hi
    obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hi).2
    have hsum_eq : pathOfBary μ i = ∑ a : Fin (k + 1), if r.val < a.val then ν a else 0 := by
      calc pathOfBary μ i
          = ∑ x : Fin (n + 1), if i.val < x.val then
              (∑ a : Fin (k + 1), if e a = x then ν a else 0) else 0 := rfl
        _ = ∑ x : Fin (n + 1), ∑ a : Fin (k + 1),
              if i.val < x.val ∧ e a = x then ν a else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs with hx
            · refine Finset.sum_congr rfl fun a _ => by simp [hx]
            · symm; refine Finset.sum_eq_zero fun a _ => by simp [hx]
        _ = ∑ a : Fin (k + 1), ∑ x : Fin (n + 1),
              if i.val < x.val ∧ e a = x then ν a else 0 := Finset.sum_comm
        _ = ∑ a : Fin (k + 1), if i.val < (e a).val then ν a else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single (e a)]
            · simp
            · intro x _ hx; rw [if_neg (fun h => hx h.2.symm)]
            · intro h; exact (h (Finset.mem_univ _)).elim
        _ = ∑ a : Fin (k + 1), if r.val < a.val then ν a else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hiff : i.val < (e a).val ↔ r.val < a.val := by
              constructor
              · intro h
                by_contra hle; push Not at hle
                have := e.monotone (show a ≤ r.castSucc by simp [Fin.le_iff_val_le_val]; exact hle)
                have : (e a).val ≤ (e r.castSucc).val := this
                omega
              · intro h
                have := e.monotone (show r.succ ≤ a by simp [Fin.le_iff_val_le_val]; exact h)
                have : (e r.succ).val ≤ (e a).val := this
                omega
            by_cases h : r.val < a.val
            · rw [if_pos (hiff.mpr h), if_pos h]
            · rw [if_neg (mt hiff.mp h), if_neg h]
    rw [hsum_eq]
    exact pathOfBary_baryOfPath sStar r
  have hdiff_eq : (∑ x : Fin (n + 1), μ x • v x) - orthoPoint v t =
      ∑ i : Fin n, (pathOfBary μ i - t i) • u i := by
    rw [← orthoPoint_pathOfBary v μ hμ_sum]
    unfold orthoPoint
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [sub_smul]
  have hblock_zero : ∀ r : Fin k, ∑ i ∈ B r, (pathOfBary μ i - t i) * ‖u i‖ ^ 2 = 0 := by
    intro r
    calc ∑ i ∈ B r, (pathOfBary μ i - t i) * ‖u i‖ ^ 2
        = ∑ i ∈ B r, (sStar r - t i) * ‖u i‖ ^ 2 :=
          Finset.sum_congr rfl fun i hi => by rw [hpath_const r i hi]
      _ = sStar r * (∑ i ∈ B r, ‖u i‖ ^ 2) - ∑ i ∈ B r, t i * ‖u i‖ ^ 2 := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 0 := by
          simp only [sStar]
          rw [div_mul_cancel₀ _ (ne_of_gt (hB_wpos r)), sub_self]
  have horth_step_adj : ∀ r : Fin k,
      ⟪(∑ x : Fin (n + 1), μ x • v x) - orthoPoint v t, v (e r.succ) - v (e r.castSucc)⟫ = 0 := by
    intro r
    rw [hdiff_eq]
    have hvec : v (e r.succ) - v (e r.castSucc) = ∑ i ∈ B r, u i := by
      have h1 := vsub_zero_eq_sum_steps v (e r.succ)
      have h2 := vsub_zero_eq_sum_steps v (e r.castSucc)
      have hsub : v (e r.succ) - v (e r.castSucc) = (v (e r.succ) - v 0) - (v (e r.castSucc) - v 0) := by abel
      rw [hsub, h1, h2, ← Finset.sum_sub_distrib]
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hle : (e r.castSucc).val ≤ (e r.succ).val := le_of_lt (e.strictMono (by simp [Fin.lt_def]))
      by_cases h1 : i.val < (e r.succ).val
      · by_cases h2 : i.val < (e r.castSucc).val
        · rw [if_neg (by omega), if_pos h1, if_pos h2, sub_self]
        · rw [if_pos ⟨by omega, h1⟩, if_pos h1, if_neg h2, sub_zero]
      · rw [if_neg (by omega), if_neg h1, if_neg (by omega), sub_self]
    rw [hvec, inner_sum]
    calc ∑ j ∈ B r, ⟪∑ i : Fin n, (pathOfBary μ i - t i) • u i, u j⟫
        = ∑ j ∈ B r, (pathOfBary μ j - t j) * ‖u j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sum_inner, Finset.sum_eq_single j]
          · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
          · intro i _ hij
            rw [real_inner_smul_left, horth i j hij, mul_zero]
          · intro h; exact (h (Finset.mem_univ j)).elim
      _ = 0 := hblock_zero r
  have horth_from_zero : ∀ a : Fin (k + 1),
      ⟪(∑ x : Fin (n + 1), μ x • v x) - orthoPoint v t, v (e a) - v (e 0)⟫ = 0 := by
    intro a
    induction a using Fin.induction with
    | zero => simp
    | succ r ih =>
      have : v (e r.succ) - v (e 0) = (v (e r.succ) - v (e r.castSucc)) + (v (e r.castSucc) - v (e 0)) := by abel
      rw [this, inner_add_right, horth_step_adj r, ih, add_zero]
  refine ⟨μ, hμ_mem, hμ_not_mem, hμ_sum, ?_⟩
  intro a ha b hb
  have ha' : a ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact ha
  have hb' : b ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hb
  obtain ⟨a₀, rfl⟩ := ha'
  obtain ⟨b₀, rfl⟩ := hb'
  have : v (e a₀) - v (e b₀) = (v (e a₀) - v (e 0)) - (v (e b₀) - v (e 0)) := by abel
  rw [this, inner_sub_right, horth_from_zero a₀, horth_from_zero b₀, sub_self]
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter
open scoped RealInnerProductSpace Topology
set_option maxHeartbeats 5000000 in
lemma exists_gram_solution_tendsto
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m : ℕ} {u : ℕ → Fin m → V} {u₀ : Fin m → V}
    {y : ℕ → V} {y₀ : V} {α₀ : Fin m → ℝ}
    (hli : LinearIndependent ℝ u₀)
    (hu : ∀ q : Fin m, Tendsto (fun j => u j q) atTop (𝓝 (u₀ q)))
    (hy : Tendsto y atTop (𝓝 y₀))
    (hα₀ : ∀ p : Fin m, ⟪(∑ q : Fin m, α₀ q • u₀ q) - y₀, u₀ p⟫ = 0) :
    ∃ α : ℕ → Fin m → ℝ,
      Tendsto α atTop (𝓝 α₀) ∧
      ∀ᶠ j in atTop, ∀ p : Fin m, ⟪(∑ q : Fin m, α j q • u j q) - y j, u j p⟫ = 0 := by
  cases m with
  | zero =>
    refine ⟨fun _ => Fin.elim0, ?_, Filter.Eventually.of_forall fun _ p => Fin.elim0 p⟩
    have : α₀ = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst this
    exact tendsto_const_nhds
  | succ k =>
    let g : ℕ → Fin (k + 1) → Fin (k + 1) → ℝ := fun j p q => ⟪u j p, u j q⟫
    let g₀ : Fin (k + 1) → Fin (k + 1) → ℝ := fun p q => ⟪u₀ p, u₀ q⟫
    let rhs : ℕ → Fin (k + 1) → ℝ := fun j p => ⟪y j, u j p⟫
    let rhs₀ : Fin (k + 1) → ℝ := fun p => ⟪y₀, u₀ p⟫
    let G : ℕ → (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) := fun j =>
      { toFun := fun α p => ∑ q : Fin (k + 1), g j p q * α q
        map_add' := fun a b => by funext p; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring }
    let G₀ : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
      { toFun := fun α p => ∑ q : Fin (k + 1), g₀ p q * α q
        map_add' := fun a b => by funext p; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring }
    have hg_tend : ∀ p q : Fin (k + 1), Tendsto (fun j => g j p q) atTop (𝓝 (g₀ p q)) :=
      fun p q => (hu p).inner (hu q)
    have hrhs_tend : ∀ p : Fin (k + 1), Tendsto (fun j => rhs j p) atTop (𝓝 (rhs₀ p)) :=
      fun p => hy.inner (hu p)
    have hG₀_inj : Function.Injective G₀ := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      let w : V := ∑ q : Fin (k + 1), a q • u₀ q
      have hw_norm : ‖w‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        change ⟪∑ p, a p • u₀ p, ∑ q, a q • u₀ q⟫ = 0
        rw [sum_inner]
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [real_inner_smul_left, inner_sum]
        have hrow := congrFun ha p
        simp only [G₀, LinearMap.coe_mk, AddHom.coe_mk, g₀, Pi.zero_apply] at hrow
        have hrow' : ∑ q, ⟪u₀ p, a q • u₀ q⟫ = 0 := by
          simpa [real_inner_smul_right, mul_comm] using hrow
        rw [hrow', mul_zero]
      have hw_zero : w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg w])
      have h0 := (Fintype.linearIndependent_iff.mp hli) a hw_zero
      funext q; exact h0 q
    have hG₀_bij : Function.Bijective G₀ := ⟨hG₀_inj, LinearMap.surjective_of_injective hG₀_inj⟩
    let eG₀ : (Fin (k + 1) → ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ) :=
      (LinearEquiv.ofBijective G₀ hG₀_bij).toContinuousLinearEquiv
    set M : ℝ := ‖(eG₀.symm : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ))‖ + 1
    have hM_pos : 0 < M := by have := norm_nonneg (eG₀.symm : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ)); linarith
    have hlower : ∀ a : Fin (k + 1) → ℝ, ‖a‖ ≤ M * ‖G₀ a‖ := by
      intro a
      have h1 : ‖a‖ = ‖eG₀.symm (G₀ a)‖ := by congr 1; exact (eG₀.symm_apply_apply a).symm
      rw [h1]
      calc ‖(eG₀.symm : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ)) (G₀ a)‖
          ≤ ‖(eG₀.symm : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ))‖ * ‖G₀ a‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖G₀ a‖ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
    have hG₀_α₀ : G₀ α₀ = rhs₀ := by
      funext p
      have hp := hα₀ p
      rw [inner_sub_left, sum_inner] at hp
      simp only [G₀, LinearMap.coe_mk, AddHom.coe_mk, g₀, rhs₀]
      have hcomm : ∑ q : Fin (k + 1), ⟪u₀ p, u₀ q⟫ * α₀ q =
          ∑ q : Fin (k + 1), ⟪α₀ q • u₀ q, u₀ p⟫ := by
        refine Finset.sum_congr rfl fun q _ => by
          rw [real_inner_smul_left, real_inner_comm, mul_comm]
      rw [hcomm]; linarith
    set δg : ℝ := 1 / (2 * M * ((k : ℝ) + 1))
    have hδg_pos : 0 < δg := div_pos one_pos (by positivity)
    have hev_g : ∀ᶠ j in atTop, ∀ p q : Fin (k + 1), |g j p q - g₀ p q| < δg := by
      rw [Filter.eventually_all]; intro p
      rw [Filter.eventually_all]; intro q
      have hsub : Tendsto (fun j => |g j p q - g₀ p q|) atTop (𝓝 0) := by
        simpa using ((hg_tend p q).sub_const (g₀ p q)).abs
      exact hsub.eventually (Iio_mem_nhds hδg_pos)
    have hev_lower : ∀ᶠ j in atTop, ∀ a : Fin (k + 1) → ℝ, ‖a‖ ≤ 2 * M * ‖G j a‖ := by
      refine hev_g.mono fun j hj a => ?_
      have hdiff : ‖G j a - G₀ a‖ ≤ (1 / (2 * M)) * ‖a‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
        change |∑ q, g j p q * a q - ∑ q, g₀ p q * a q| ≤ _
        rw [← Finset.sum_sub_distrib]
        calc |∑ q, (g j p q * a q - g₀ p q * a q)|
            ≤ ∑ q, |g j p q * a q - g₀ p q * a q| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ q, |g j p q - g₀ p q| * |a q| :=
              Finset.sum_congr rfl fun q _ => by rw [← sub_mul, abs_mul]
          _ ≤ ∑ _q : Fin (k + 1), δg * ‖a‖ := by
              refine Finset.sum_le_sum fun q _ => mul_le_mul (hj p q).le ?_ (abs_nonneg _) hδg_pos.le
              have := norm_le_pi_norm a q; rwa [Real.norm_eq_abs] at this
          _ = ((k : ℝ) + 1) * (δg * ‖a‖) := by simp
          _ = (1 / (2 * M)) * ‖a‖ := by
              simp only [δg]
              have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
              have hMne : M ≠ 0 := hM_pos.ne'
              field_simp
      have htri : ‖G₀ a‖ ≤ ‖G j a‖ + ‖G j a - G₀ a‖ := by
        calc ‖G₀ a‖ = ‖G j a - (G j a - G₀ a)‖ := by congr 1; abel
          _ ≤ ‖G j a‖ + ‖G j a - G₀ a‖ := norm_sub_le _ _
      have h1 := hlower a
      have h3 : M * (1 / (2 * M)) = 1 / 2 := by field_simp [hM_pos.ne']
      nlinarith [norm_nonneg a, norm_nonneg (G j a)]
    classical
    let α : ℕ → Fin (k + 1) → ℝ := fun j =>
      if h : ∀ a : Fin (k + 1) → ℝ, ‖a‖ ≤ 2 * M * ‖G j a‖ then
        have hinj : Function.Injective (G j) := by
          rw [injective_iff_map_eq_zero]
          intro a ha
          have := h a; rw [ha, norm_zero, mul_zero] at this
          exact norm_eq_zero.mp (le_antisymm this (norm_nonneg a))
        (LinearMap.surjective_of_injective hinj (rhs j)).choose
      else α₀
    have hα_sol : ∀ᶠ j in atTop, G j (α j) = rhs j := by
      refine hev_lower.mono fun j hj => ?_
      simp only [α, dif_pos hj]
      have hinj : Function.Injective (G j) := by
        rw [injective_iff_map_eq_zero]
        intro a ha
        have := hj a; rw [ha, norm_zero, mul_zero] at this
        exact norm_eq_zero.mp (le_antisymm this (norm_nonneg a))
      exact (LinearMap.surjective_of_injective hinj (rhs j)).choose_spec
    have hα_tend : Tendsto α atTop (𝓝 α₀) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have h1 : ∀ᶠ j in atTop, ‖rhs j - rhs₀‖ < η / (4 * M) := by
        have ht : Tendsto (fun j => ‖rhs j - rhs₀‖) atTop (𝓝 0) := by
          have : Tendsto rhs atTop (𝓝 rhs₀) := tendsto_pi_nhds.mpr hrhs_tend
          simpa using (this.sub_const rhs₀).norm
        exact ht.eventually (Iio_mem_nhds (div_pos hη (by positivity)))
      have h2 : ∀ᶠ j in atTop, ‖G j α₀ - G₀ α₀‖ < η / (4 * M) := by
        have ht : Tendsto (fun j => G j α₀) atTop (𝓝 (G₀ α₀)) := by
          refine tendsto_pi_nhds.mpr fun p => ?_
          change Tendsto (fun j => ∑ q, g j p q * α₀ q) atTop (𝓝 (∑ q, g₀ p q * α₀ q))
          exact tendsto_finsetSum _ fun q _ => (hg_tend p q).mul_const (α₀ q)
        have ht' : Tendsto (fun j => ‖G j α₀ - G₀ α₀‖) atTop (𝓝 0) := by
          simpa using (ht.sub_const (G₀ α₀)).norm
        exact ht'.eventually (Iio_mem_nhds (div_pos hη (by positivity)))
      have hall := hev_lower.and (hα_sol.and (h1.and h2))
      rw [Filter.eventually_atTop] at hall
      obtain ⟨N, hN⟩ := hall
      refine ⟨N, fun j hj => ?_⟩
      obtain ⟨hlow, hsol, hr, hGa⟩ := hN j hj
      rw [dist_eq_norm]
      have hres : G j (α j - α₀) = (rhs j - rhs₀) - (G j α₀ - G₀ α₀) := by
        rw [map_sub, hsol, ← hG₀_α₀]; abel
      have hbound := hlow (α j - α₀)
      rw [hres] at hbound
      have htri : ‖(rhs j - rhs₀) - (G j α₀ - G₀ α₀)‖ ≤ ‖rhs j - rhs₀‖ + ‖G j α₀ - G₀ α₀‖ :=
        norm_sub_le _ _
      have h3 : 2 * M * (η / (4 * M) + η / (4 * M)) = η := by field_simp [hM_pos.ne']; ring
      nlinarith [hM_pos]
    refine ⟨α, hα_tend, hα_sol.mono fun j hsol p => ?_⟩
    rw [inner_sub_left, sum_inner]
    have hrow := congrFun hsol p
    simp only [G, LinearMap.coe_mk, AddHom.coe_mk, g, rhs] at hrow
    have hcomm : ∑ q : Fin (k + 1), ⟪α j q • u j q, u j p⟫ =
        ∑ q : Fin (k + 1), ⟪u j p, u j q⟫ * α j q := by
      refine Finset.sum_congr rfl fun q _ => by
        rw [real_inner_smul_left, real_inner_comm, mul_comm]
    rw [hcomm, hrow, sub_self]
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
structure LatticePath (k m : ℕ) where
  pt : Fin (k + m + 1) → Fin (k + 1) × Fin (m + 1)
  start_eq : pt ⟨0, by omega⟩ = (⟨0, by omega⟩, ⟨0, by omega⟩)
  end_eq : pt ⟨k + m, by omega⟩ = (⟨k, by omega⟩, ⟨m, by omega⟩)
  step_valid : ∀ r : Fin (k + m),
    ((pt r.succ).1.val = (pt r.castSucc).1.val + 1 ∧ (pt r.succ).2.val = (pt r.castSucc).2.val) ∨
    ((pt r.succ).1.val = (pt r.castSucc).1.val ∧ (pt r.succ).2.val = (pt r.castSucc).2.val + 1)
def LatticePath.swap {k m : ℕ} (γ : LatticePath k m) : LatticePath m k where
  pt r := ((γ.pt ⟨r.val, by omega⟩).2, (γ.pt ⟨r.val, by omega⟩).1)
  start_eq := by
    change ((γ.pt ⟨0, by omega⟩).2, (γ.pt ⟨0, by omega⟩).1) = (⟨0, by omega⟩, ⟨0, by omega⟩)
    rw [γ.start_eq]
  end_eq := by
    have : (⟨m + k, by omega⟩ : Fin (k + m + 1)) = ⟨k + m, by omega⟩ := Fin.ext (Nat.add_comm m k)
    dsimp only; rw [this, γ.end_eq]
  step_valid r := by
    let r' : Fin (k + m) := ⟨r.val, by omega⟩
    have hc1 : (⟨r.castSucc.val, by omega⟩ : Fin (k + m + 1)) = r'.castSucc := Fin.ext rfl
    have hc2 : (⟨r.succ.val, by omega⟩ : Fin (k + m + 1)) = r'.succ := Fin.ext rfl
    dsimp only; rw [hc1, hc2]
    rcases γ.step_valid r' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
end OrthoDev
end
section
namespace OrthoDev
open Set Finset
inductive IsValidFlag {n : ℕ} (acc : Finset (Fin (n + 1)) → Prop)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ) :
    Finset (Fin (n + 1)) → Finset (Fin (n + 1)) → List (Finset (Fin (n + 1)) × Fin (n + 1)) → Prop
  | stop {S : Finset (Fin (n + 1))} (hnot : ¬ acc S) :
      IsValidFlag acc β S S []
  | step {S stop : Finset (Fin (n + 1))} {a : Fin (n + 1)}
      {rest : List (Finset (Fin (n + 1)) × Fin (n + 1))}
      (hacc : acc S) (ha_mem : a ∈ S) (ha_pos : 0 < β S a)
      (hrest : IsValidFlag acc β (S.erase a) stop rest) :
      IsValidFlag acc β S stop ((S, a) :: rest)
def flagVertices {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V) (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (stop : Finset (Fin (n + 1))) (steps : List (Finset (Fin (n + 1)) × Fin (n + 1))) :
    Set V :=
  (v '' (stop : Set (Fin (n + 1)))) ∪
  {x | x ∈ steps.map (fun p => ∑ i : Fin (n + 1), β p.1 i • v i)}
def faceFoot {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V) (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (F : Finset (Fin (n + 1))) : V :=
  ∑ i : Fin (n + 1), β F i • v i
set_option maxHeartbeats 5000000 in
lemma partial_coning_cover_aux
    {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V)
    (acc : Finset (Fin (n + 1)) → Prop)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (hβ_nonneg : ∀ F, acc F → ∀ i ∈ F, 0 ≤ β F i)
    (hβ_zero : ∀ F, ∀ i ∉ F, β F i = 0)
    (hβ_sum : ∀ F, acc F → ∑ i : Fin (n + 1), β F i = 1) :
    ∀ (c : ℕ) (S : Finset (Fin (n + 1))) (w : Fin (n + 1) → ℝ),
      S.card = c →
      (∀ i ∈ S, 0 ≤ w i) → (∀ i ∉ S, w i = 0) → (∑ i : Fin (n + 1), w i = 1) →
      ∃ (stop : Finset (Fin (n + 1)))
        (steps : List (Finset (Fin (n + 1)) × Fin (n + 1)))
        (t : Fin (steps.length) → ℝ)
        (s : Fin (n + 1) → ℝ),
        IsValidFlag acc β S stop steps ∧
        (∀ r, 0 ≤ t r) ∧
        (∀ i ∈ stop, 0 ≤ s i) ∧ (∀ i ∉ stop, s i = 0) ∧
        (∑ r, t r) + (∑ i : Fin (n + 1), s i) = 1 ∧
        ∑ i : Fin (n + 1), w i • v i =
          (∑ r : Fin steps.length, t r • faceFoot v β (steps.get r).1) +
          ∑ i : Fin (n + 1), s i • v i := by
  intro c
  induction c with
  | zero =>
    intro S w hcard hw0 hwout hwsum
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS_empty
    have : ∑ i : Fin (n + 1), w i = 0 :=
      Finset.sum_eq_zero fun i _ => hwout i (Finset.notMem_empty i)
    linarith
  | succ m ih =>
    intro S w hcard hw0 hwout hwsum
    by_cases hacc : acc S
    ·
      let M : Finset (Fin (n + 1)) := S.filter (fun i => 0 < β S i)
      have hM_ne : M.Nonempty := by
        by_contra hM_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hM_empty
        have hzero_all : ∀ i : Fin (n + 1), β S i = 0 := by
          intro i
          by_cases hi : i ∈ S
          · have hnot : ¬ (0 < β S i) := fun hpos => by
              have : i ∈ M := Finset.mem_filter.mpr ⟨hi, hpos⟩
              rw [hM_empty] at this; exact Finset.notMem_empty i this
            linarith [hβ_nonneg S hacc i hi]
          · exact hβ_zero S i hi
        have : ∑ i : Fin (n + 1), β S i = 0 := Finset.sum_eq_zero fun i _ => hzero_all i
        linarith [hβ_sum S hacc]
      obtain ⟨a, ha_M, ha_min⟩ := Finset.exists_min_image M (fun i => w i / β S i) hM_ne
      have ha_S : a ∈ S := (Finset.mem_filter.mp ha_M).1
      have ha_pos : 0 < β S a := (Finset.mem_filter.mp ha_M).2
      set t₀ : ℝ := w a / β S a
      have ht₀_nonneg : 0 ≤ t₀ := div_nonneg (hw0 a ha_S) ha_pos.le
      let w' : Fin (n + 1) → ℝ := fun i => w i - t₀ * β S i
      have hw'_a : w' a = 0 := by
        dsimp [w', t₀]; field_simp [ha_pos.ne']; ring
      have hw'_nonneg : ∀ i ∈ S.erase a, 0 ≤ w' i := by
        intro i hi
        have hi_S : i ∈ S := Finset.mem_of_mem_erase hi
        by_cases hβi : 0 < β S i
        · have hi_M : i ∈ M := Finset.mem_filter.mpr ⟨hi_S, hβi⟩
          have hle : t₀ ≤ w i / β S i := ha_min i hi_M
          have := (le_div_iff₀ hβi).mp hle
          dsimp [w']; linarith
        · have hβ0 : β S i = 0 := le_antisymm (not_lt.mp hβi) (hβ_nonneg S hacc i hi_S)
          dsimp [w']; rw [hβ0, mul_zero, sub_zero]; exact hw0 i hi_S
      have hw'_out : ∀ i ∉ S.erase a, w' i = 0 := by
        intro i hi
        by_cases hia : i = a
        · subst hia; exact hw'_a
        · have hiS : i ∉ S := fun h => hi (Finset.mem_erase.mpr ⟨hia, h⟩)
          dsimp [w']; rw [hwout i hiS, hβ_zero S i hiS, mul_zero, sub_zero]
      have hw'_sum : ∑ i : Fin (n + 1), w' i = 1 - t₀ := by
        dsimp [w']
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hwsum, hβ_sum S hacc, mul_one]
      have hdecomp : ∑ i : Fin (n + 1), w i • v i =
          t₀ • faceFoot v β S + ∑ i : Fin (n + 1), w' i • v i := by
        dsimp [faceFoot, w']
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← add_smul]; congr 1; ring
      have ht₀_le_one : t₀ ≤ 1 := by
        have hsum_nn : 0 ≤ ∑ i : Fin (n + 1), w' i :=
          Finset.sum_nonneg fun i _ => by
            by_cases hi : i ∈ S.erase a
            · exact hw'_nonneg i hi
            · rw [hw'_out i hi]
        linarith
      have hcard_erase : (S.erase a).card = m := by
        rw [Finset.card_erase_of_mem ha_S, hcard]; omega
      by_cases ht1 : t₀ = 1
      ·
        have hex_flag : ∀ (c' : ℕ) (T : Finset (Fin (n + 1))), T.card = c' →
            ∃ (stop : Finset (Fin (n + 1)))
              (rest : List (Finset (Fin (n + 1)) × Fin (n + 1))),
              IsValidFlag acc β T stop rest := by
          intro c'
          induction c' with
          | zero =>
            intro T hT
            by_cases hTacc : acc T
            · exfalso
              have hTe : T = ∅ := Finset.card_eq_zero.mp hT
              subst hTe
              have : ∑ i : Fin (n + 1), β ∅ i = 0 :=
                Finset.sum_eq_zero fun i _ => hβ_zero ∅ i (Finset.notMem_empty i)
              linarith [hβ_sum ∅ hTacc]
            · exact ⟨T, [], IsValidFlag.stop hTacc⟩
          | succ m' ih' =>
            intro T hT
            by_cases hTacc : acc T
            · let MT : Finset (Fin (n + 1)) := T.filter (fun i => 0 < β T i)
              have hMT_ne : MT.Nonempty := by
                by_contra hMT_e
                rw [Finset.not_nonempty_iff_eq_empty] at hMT_e
                have hz : ∀ i : Fin (n + 1), β T i = 0 := fun i => by
                  by_cases hi : i ∈ T
                  · have hn : ¬ (0 < β T i) := fun hp => by
                      have : i ∈ MT := Finset.mem_filter.mpr ⟨hi, hp⟩
                      rw [hMT_e] at this; exact Finset.notMem_empty i this
                    linarith [hβ_nonneg T hTacc i hi]
                  · exact hβ_zero T i hi
                have : ∑ i : Fin (n + 1), β T i = 0 := Finset.sum_eq_zero fun i _ => hz i
                linarith [hβ_sum T hTacc]
              obtain ⟨b, hb_M⟩ := hMT_ne
              have hb_T : b ∈ T := (Finset.mem_filter.mp hb_M).1
              have hb_pos : 0 < β T b := (Finset.mem_filter.mp hb_M).2
              obtain ⟨stop, rest, hrest⟩ := ih' (T.erase b) (by rw [Finset.card_erase_of_mem hb_T, hT]; omega)
              exact ⟨stop, (T, b) :: rest, IsValidFlag.step hTacc hb_T hb_pos hrest⟩
            · exact ⟨T, [], IsValidFlag.stop hTacc⟩
        obtain ⟨stop, rest, hrest⟩ := hex_flag m (S.erase a) hcard_erase
        let t : Fin ((S, a) :: rest).length → ℝ := fun r => if r.val = 0 then 1 else 0
        refine ⟨stop, (S, a) :: rest, t, fun _ => 0,
          IsValidFlag.step hacc ha_S ha_pos hrest, ?_, fun _ _ => le_refl 0, fun _ _ => rfl, ?_, ?_⟩
        · intro r; dsimp [t]; split_ifs <;> norm_num
        · simp only [Finset.sum_const_zero, add_zero]
          change ∑ r : Fin (rest.length + 1), t r = 1
          rw [Fin.sum_univ_succ]; simp [t]
        · have hw'_all_zero : ∀ i : Fin (n + 1), w' i = 0 := by
            intro i
            have hsum0 : ∑ x : Fin (n + 1), w' x = 0 := by linarith
            have hnn_all : ∀ x ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ w' x := fun x _ => by
              by_cases hx : x ∈ S.erase a
              · exact hw'_nonneg x hx
              · rw [hw'_out x hx]
            exact (Finset.sum_eq_zero_iff_of_nonneg hnn_all).mp hsum0 i (Finset.mem_univ i)
          rw [hdecomp, ht1, one_smul]
          simp only [hw'_all_zero, zero_smul, Finset.sum_const_zero, add_zero]
          change faceFoot v β S = ∑ r : Fin (rest.length + 1), t r • faceFoot v β (((S, a) :: rest).get r).1
          rw [Fin.sum_univ_succ]
          simp [t]
      ·
        have hrem_pos : 0 < 1 - t₀ := by linarith [lt_of_le_of_ne ht₀_le_one ht1]
        let w'' : Fin (n + 1) → ℝ := fun i => w' i / (1 - t₀)
        have hw''_nn : ∀ i ∈ S.erase a, 0 ≤ w'' i := fun i hi => div_nonneg (hw'_nonneg i hi) hrem_pos.le
        have hw''_out : ∀ i ∉ S.erase a, w'' i = 0 := fun i hi => by dsimp [w'']; rw [hw'_out i hi, zero_div]
        have hw''_sum : ∑ i : Fin (n + 1), w'' i = 1 := by
          dsimp [w'']; rw [← Finset.sum_div, hw'_sum, div_self hrem_pos.ne']
        obtain ⟨stop, rest, t_rest, s_rest, hvalid, ht_nn, hs_nn, hs_out, hts_sum, hrep⟩ :=
          ih (S.erase a) w'' hcard_erase hw''_nn hw''_out hw''_sum
        let t : Fin ((S, a) :: rest).length → ℝ :=
          fun r => if hr : r.val = 0 then t₀ else (1 - t₀) * t_rest ⟨r.val - 1, by
            have := r.isLt; simp only [List.length_cons] at this; omega⟩
        let s : Fin (n + 1) → ℝ := fun i => (1 - t₀) * s_rest i
        refine ⟨stop, (S, a) :: rest, t, s, IsValidFlag.step hacc ha_S ha_pos hvalid, ?_, ?_, ?_, ?_, ?_⟩
        · intro r; dsimp [t]; split_ifs
          · exact ht₀_nonneg
          · exact mul_nonneg hrem_pos.le (ht_nn _)
        · intro i hi; exact mul_nonneg hrem_pos.le (hs_nn i hi)
        · intro i hi; dsimp [s]; rw [hs_out i hi, mul_zero]
        · have ht_sum : ∑ r : Fin ((S, a) :: rest).length, t r = t₀ + (1 - t₀) * ∑ r : Fin rest.length, t_rest r := by
            change ∑ r : Fin (rest.length + 1), t r = _
            rw [Fin.sum_univ_succ]
            simp only [t, Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff,
              one_ne_zero, and_false, Nat.add_sub_cancel, ← Finset.mul_sum]
          have hs_sum : ∑ i : Fin (n + 1), s i = (1 - t₀) * ∑ i : Fin (n + 1), s_rest i := by
            dsimp [s]; rw [← Finset.mul_sum]
          rw [ht_sum, hs_sum]; nlinarith [hts_sum]
        · have hw'_eq : ∑ i : Fin (n + 1), w' i • v i = (1 - t₀) • ∑ i : Fin (n + 1), w'' i • v i := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [w'']; rw [smul_smul]; congr 1; field_simp [hrem_pos.ne']
          rw [hdecomp, hw'_eq, hrep, smul_add]
          have hfoot_sum : ∑ r : Fin ((S, a) :: rest).length, t r • faceFoot v β (((S, a) :: rest).get r).1 =
              t₀ • faceFoot v β S + (1 - t₀) • ∑ r : Fin rest.length, t_rest r • faceFoot v β (rest.get r).1 := by
            change ∑ r : Fin (rest.length + 1), t r • faceFoot v β (((S, a) :: rest).get r).1 = _
            rw [Fin.sum_univ_succ, Finset.smul_sum]
            simp only [t, Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff,
              one_ne_zero, and_false, Nat.add_sub_cancel, smul_smul]
            congr 1
          have hs_eq : ∑ i : Fin (n + 1), s i • v i = (1 - t₀) • ∑ i : Fin (n + 1), s_rest i • v i := by
            dsimp [s]; rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
          rw [hfoot_sum, hs_eq]; abel
    ·
      refine ⟨S, [], Fin.elim0, w, IsValidFlag.stop hacc, fun r => Fin.elim0 r,
        hw0, hwout, by simp [hwsum], by simp⟩
set_option maxHeartbeats 5000000 in
lemma partial_coning_disjoint_aux
    {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {v : Fin (n + 1) → V} (hv : AffineIndependent ℝ v)
    (acc : Finset (Fin (n + 1)) → Prop)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (hβ_nonneg : ∀ F, acc F → ∀ i ∈ F, 0 ≤ β F i)
    (hβ_zero : ∀ F, ∀ i ∉ F, β F i = 0)
    (hβ_sum : ∀ F, acc F → ∑ i : Fin (n + 1), β F i = 1)
    {S stop₁ stop₂ : Finset (Fin (n + 1))}
    {steps₁ steps₂ : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (h₁ : IsValidFlag acc β S stop₁ steps₁)
    (h₂ : IsValidFlag acc β S stop₂ steps₂)
    {t₁ : Fin steps₁.length → ℝ} {s₁ : Fin (n + 1) → ℝ}
    {t₂ : Fin steps₂.length → ℝ} {s₂ : Fin (n + 1) → ℝ}
    (ht₁ : ∀ r, 0 < t₁ r) (hs₁_pos : ∀ i ∈ stop₁, 0 < s₁ i) (hs₁_out : ∀ i ∉ stop₁, s₁ i = 0)
    (ht₂ : ∀ r, 0 < t₂ r) (hs₂_pos : ∀ i ∈ stop₂, 0 < s₂ i) (hs₂_out : ∀ i ∉ stop₂, s₂ i = 0)
    (hsum₁ : (∑ r, t₁ r) + (∑ i : Fin (n + 1), s₁ i) = 1)
    (hsum₂ : (∑ r, t₂ r) + (∑ i : Fin (n + 1), s₂ i) = 1)
    (heq : (∑ r : Fin steps₁.length, t₁ r • faceFoot v β (steps₁.get r).1) + ∑ i : Fin (n + 1), s₁ i • v i =
           (∑ r : Fin steps₂.length, t₂ r • faceFoot v β (steps₂.get r).1) + ∑ i : Fin (n + 1), s₂ i • v i) :
    steps₁ = steps₂ ∧ stop₁ = stop₂ := by
  induction h₁ generalizing stop₂ steps₂ s₁ s₂ with
  | stop hnot =>
    cases h₂ with
    | stop _ => exact ⟨rfl, rfl⟩
    | step hacc _ _ _ => exact (hnot hacc).elim
  | @step S stop₁ a₁ rest₁ hacc ha₁_mem ha₁_pos hrest₁ ih =>
    cases h₂ with
    | stop hnot => exact (hnot hacc).elim
    | @step _ stop₂ a₂ rest₂ _ ha₂_mem ha₂_pos hrest₂ =>
      have hsub_flag : ∀ {T st : Finset (Fin (n + 1))}
          {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
          IsValidFlag acc β T st stps →
          st ⊆ T ∧ ∀ p ∈ stps, p.1 ⊆ T := by
        intro T st stps hv
        induction hv with
        | stop _ => exact ⟨Finset.Subset.refl _, fun _ h => by simp at h⟩
        | @step T' st' a' rst' _ _ _ _ ih' =>
          refine ⟨ih'.1.trans (Finset.erase_subset _ _), fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact Finset.Subset.refl _
          · exact (ih'.2 p hmem).trans (Finset.erase_subset _ _)
      have hsub₁ := hsub_flag hrest₁
      have hsub₂ := hsub_flag hrest₂
      let w₁ : Fin (n + 1) → ℝ := fun i =>
        (∑ r : Fin ((S, a₁) :: rest₁).length, t₁ r * β (((S, a₁) :: rest₁).get r).1 i) + s₁ i
      let w₂ : Fin (n + 1) → ℝ := fun i =>
        (∑ r : Fin ((S, a₂) :: rest₂).length, t₂ r * β (((S, a₂) :: rest₂).get r).1 i) + s₂ i
      have hvalid_sum : ∀ {T st : Finset (Fin (n + 1))}
          {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
          IsValidFlag acc β T st stps →
          ∀ r : Fin stps.length, ∑ i : Fin (n + 1), β (stps.get r).1 i = 1 := by
        intro T st stps hvf
        induction hvf with
        | stop _ => intro r; exact Fin.elim0 r
        | @step T' st' a' rst' hacc' _ _ _ ih' =>
          intro r; refine Fin.cases ?_ (fun r' => ih' r') r
          exact hβ_sum T' hacc'
      have hw₁_sum : ∑ i : Fin (n + 1), w₁ i = 1 := by
        dsimp [w₁]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        have : ∀ r : Fin ((S, a₁) :: rest₁).length,
            ∑ i : Fin (n + 1), t₁ r * β (((S, a₁) :: rest₁).get r).1 i = t₁ r := fun r => by
          rw [← Finset.mul_sum, hvalid_sum (IsValidFlag.step hacc ha₁_mem ha₁_pos hrest₁) r, mul_one]
        calc ∑ r : Fin ((S, a₁) :: rest₁).length, ∑ i : Fin (n + 1), t₁ r * β (((S, a₁) :: rest₁).get r).1 i + ∑ i : Fin (n + 1), s₁ i
            = ∑ r : Fin ((S, a₁) :: rest₁).length, t₁ r + ∑ i : Fin (n + 1), s₁ i := by
              congr 1; exact Finset.sum_congr rfl fun r _ => this r
          _ = 1 := hsum₁
      have hw₂_sum : ∑ i : Fin (n + 1), w₂ i = 1 := by
        dsimp [w₂]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        have : ∀ r : Fin ((S, a₂) :: rest₂).length,
            ∑ i : Fin (n + 1), t₂ r * β (((S, a₂) :: rest₂).get r).1 i = t₂ r := fun r => by
          rw [← Finset.mul_sum, hvalid_sum (IsValidFlag.step hacc ha₂_mem ha₂_pos hrest₂) r, mul_one]
        calc ∑ r : Fin ((S, a₂) :: rest₂).length, ∑ i : Fin (n + 1), t₂ r * β (((S, a₂) :: rest₂).get r).1 i + ∑ i : Fin (n + 1), s₂ i
            = ∑ r : Fin ((S, a₂) :: rest₂).length, t₂ r + ∑ i : Fin (n + 1), s₂ i := by
              congr 1; exact Finset.sum_congr rfl fun r _ => this r
          _ = 1 := hsum₂
      have hw_comb : ∀ (stps : List (Finset (Fin (n + 1)) × Fin (n + 1)))
          (t : Fin stps.length → ℝ) (s : Fin (n + 1) → ℝ),
          ∑ i : Fin (n + 1), ((∑ r : Fin stps.length, t r * β (stps.get r).1 i) + s i) • v i =
          (∑ r : Fin stps.length, t r • faceFoot v β (stps.get r).1) + ∑ i : Fin (n + 1), s i • v i := by
        intro stps t s
        simp_rw [add_smul, Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp [faceFoot]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
      have hw_eq : w₁ = w₂ := bary_unique hv hw₁_sum hw₂_sum (by rw [hw_comb, hw_comb, heq])
      have htail_nn : ∀ {T st : Finset (Fin (n + 1))}
          {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
          IsValidFlag acc β T st stps →
          ∀ r : Fin stps.length, ∀ i : Fin (n + 1), 0 ≤ β (stps.get r).1 i := by
        intro T st stps hvf
        induction hvf with
        | stop _ => intro r; exact Fin.elim0 r
        | @step T' st' a' rst' hacc' _ _ _ ih' =>
          intro r i; refine Fin.cases ?_ (fun r' => ih' r' i) r
          change 0 ≤ β T' i
          by_cases hi : i ∈ T'
          · exact hβ_nonneg T' hacc' i hi
          · rw [hβ_zero T' i hi]
      have htail_zero : ∀ {T st : Finset (Fin (n + 1))}
          {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
          IsValidFlag acc β T st stps →
          ∀ (r : Fin stps.length) (x : Fin (n + 1)), x ∉ T → β (stps.get r).1 x = 0 := by
        intro T st stps hvf r x hx
        have hsub := (hsub_flag hvf).2 (stps.get r) (List.get_mem _ _)
        exact hβ_zero _ x fun hmem => hx (hsub hmem)
      have htail_pos : ∀ {T st : Finset (Fin (n + 1))}
          {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
          IsValidFlag acc β T st stps →
          ∀ (t : Fin stps.length → ℝ) (s : Fin (n + 1) → ℝ),
          (∀ r, 0 < t r) → (∀ i ∈ st, 0 < s i) → (∀ i ∉ st, s i = 0) →
          ∀ x ∈ T, 0 < (∑ r : Fin stps.length, t r * β (stps.get r).1 x) + s x := by
        intro T st stps hvf
        induction hvf with
        | stop _ =>
          intro t s _ hs _ x hx; simp [hs x hx]
        | @step T' st' a' rst' hacc' _ ha'_pos hrest' ih' =>
          intro t s ht hs hsout x hx
          by_cases hxa : x = a'
          · subst hxa
            have h0 : 0 < t 0 * β T' x := mul_pos (ht 0) ha'_pos
            have hrest_nn : 0 ≤ (∑ r : Fin rst'.length, t r.succ * β (rst'.get r).1 x) + s x := by
              refine add_nonneg (Finset.sum_nonneg fun r _ => mul_nonneg (ht r.succ).le (htail_nn hrest' r x)) ?_
              by_cases hxs : x ∈ st'
              · exact (hs x hxs).le
              · rw [hsout x hxs]
            change 0 < (∑ r : Fin (rst'.length + 1), t r * β (((T', x) :: rst').get r).1 x) + s x
            rw [Fin.sum_univ_succ]
            change 0 < t 0 * β T' x + (∑ r : Fin rst'.length, t r.succ * β (rst'.get r).1 x) + s x
            linarith
          · have hx_er : x ∈ T'.erase a' := Finset.mem_erase.mpr ⟨hxa, hx⟩
            have hpos_r := ih' (fun r => t r.succ) s (fun r => ht r.succ) hs hsout x hx_er
            have h0_nn : 0 ≤ t 0 * β T' x := mul_nonneg (ht 0).le (hβ_nonneg T' hacc' x hx)
            change 0 < (∑ r : Fin (rst'.length + 1), t r * β (((T', a') :: rst').get r).1 x) + s x
            rw [Fin.sum_univ_succ]
            change 0 < t 0 * β T' x + (∑ r : Fin rst'.length, t r.succ * β (rst'.get r).1 x) + s x
            linarith
      have hw₁_a₁ : w₁ a₁ = t₁ 0 * β S a₁ := by
        dsimp [w₁]
        change (∑ r : Fin (rest₁.length + 1), t₁ r * β (((S, a₁) :: rest₁).get r).1 a₁) + s₁ a₁ = _
        rw [Fin.sum_univ_succ]
        have hs0 : s₁ a₁ = 0 := hs₁_out a₁ fun h => (Finset.notMem_erase a₁ S) (hsub₁.1 h)
        have hr0 : ∑ r : Fin rest₁.length, t₁ r.succ * β (rest₁.get r).1 a₁ = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [htail_zero hrest₁ r a₁ (Finset.notMem_erase a₁ S), mul_zero]
        change t₁ 0 * β S a₁ + ∑ r : Fin rest₁.length, t₁ r.succ * β (rest₁.get r).1 a₁ + s₁ a₁ = _
        rw [hr0, hs0, add_zero, add_zero]
      have hw₂_a₂ : w₂ a₂ = t₂ 0 * β S a₂ := by
        dsimp [w₂]
        change (∑ r : Fin (rest₂.length + 1), t₂ r * β (((S, a₂) :: rest₂).get r).1 a₂) + s₂ a₂ = _
        rw [Fin.sum_univ_succ]
        have hs0 : s₂ a₂ = 0 := hs₂_out a₂ fun h => (Finset.notMem_erase a₂ S) (hsub₂.1 h)
        have hr0 : ∑ r : Fin rest₂.length, t₂ r.succ * β (rest₂.get r).1 a₂ = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [htail_zero hrest₂ r a₂ (Finset.notMem_erase a₂ S), mul_zero]
        change t₂ 0 * β S a₂ + ∑ r : Fin rest₂.length, t₂ r.succ * β (rest₂.get r).1 a₂ + s₂ a₂ = _
        rw [hr0, hs0, add_zero, add_zero]
      have ha_eq : a₁ = a₂ := by
        by_contra hne
        have hpos_in_2 : 0 < (∑ r : Fin rest₂.length, t₂ r.succ * β (rest₂.get r).1 a₁) + s₂ a₁ :=
          htail_pos hrest₂ (fun r => t₂ r.succ) s₂ (fun r => ht₂ r.succ) hs₂_pos hs₂_out a₁
            (Finset.mem_erase.mpr ⟨hne, ha₁_mem⟩)
        have hpos_in_1 : 0 < (∑ r : Fin rest₁.length, t₁ r.succ * β (rest₁.get r).1 a₂) + s₁ a₂ :=
          htail_pos hrest₁ (fun r => t₁ r.succ) s₁ (fun r => ht₁ r.succ) hs₁_pos hs₁_out a₂
            (Finset.mem_erase.mpr ⟨Ne.symm hne, ha₂_mem⟩)
        have heq₁ : t₁ 0 * β S a₁ = w₂ a₁ := by rw [← hw₁_a₁, hw_eq]
        have heq₂ : t₂ 0 * β S a₂ = w₁ a₂ := by rw [← hw₂_a₂, ← hw_eq]
        have hlt₁ : t₂ 0 * β S a₁ < t₁ 0 * β S a₁ := by
          rw [heq₁]; dsimp [w₂]
          change t₂ 0 * β S a₁ < (∑ r : Fin (rest₂.length + 1), t₂ r * β (((S, a₂) :: rest₂).get r).1 a₁) + s₂ a₁
          rw [Fin.sum_univ_succ]
          change t₂ 0 * β S a₁ < t₂ 0 * β S a₁ + ∑ r : Fin rest₂.length, t₂ r.succ * β (rest₂.get r).1 a₁ + s₂ a₁
          linarith
        have hlt₂ : t₁ 0 * β S a₂ < t₂ 0 * β S a₂ := by
          rw [heq₂]; dsimp [w₁]
          change t₁ 0 * β S a₂ < (∑ r : Fin (rest₁.length + 1), t₁ r * β (((S, a₁) :: rest₁).get r).1 a₂) + s₁ a₂
          rw [Fin.sum_univ_succ]
          change t₁ 0 * β S a₂ < t₁ 0 * β S a₂ + ∑ r : Fin rest₁.length, t₁ r.succ * β (rest₁.get r).1 a₂ + s₁ a₂
          linarith
        have h1' : t₂ 0 < t₁ 0 := lt_of_mul_lt_mul_right hlt₁ ha₁_pos.le
        have h2' : t₁ 0 < t₂ 0 := lt_of_mul_lt_mul_right hlt₂ ha₂_pos.le
        linarith
      subst ha_eq
      have ht0_eq : t₁ 0 = t₂ 0 := by
        have : t₁ 0 * β S a₁ = t₂ 0 * β S a₁ := by rw [← hw₁_a₁, ← hw₂_a₂, hw_eq]
        exact mul_right_cancel₀ ha₁_pos.ne' this
      by_cases hEr : S.erase a₁ = ∅
      · have hnil : ∀ {T st : Finset (Fin (n + 1))}
            {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
            IsValidFlag acc β T st stps → T = ∅ → stps = [] ∧ st = ∅ := by
          intro T st stps hvf hTe
          cases hvf with
          | stop _ => exact ⟨rfl, hTe⟩
          | step _ hm _ _ => subst hTe; exact (Finset.notMem_empty _ hm).elim
        obtain ⟨hr1, hs1⟩ := hnil hrest₁ hEr
        obtain ⟨hr2, hs2⟩ := hnil hrest₂ hEr
        subst hr1; subst hs1; subst hr2; subst hs2
        exact ⟨rfl, rfl⟩
      have hEr_ne : (S.erase a₁).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEr
      have hrem_pos : 0 < 1 - t₁ 0 := by
        have hsum_r : ∑ r : Fin (rest₁.length + 1), t₁ r = t₁ 0 + ∑ r : Fin rest₁.length, t₁ r.succ :=
          Fin.sum_univ_succ _
        have htail_pos_sum : 0 < (∑ r : Fin rest₁.length, t₁ r.succ) + ∑ i : Fin (n + 1), s₁ i := by
          obtain ⟨x, hx⟩ := hEr_ne
          have hpx := htail_pos hrest₁ (fun r => t₁ r.succ) s₁ (fun r => ht₁ r.succ) hs₁_pos hs₁_out x hx
          have hle1 : ∑ r : Fin rest₁.length, t₁ r.succ * β (rest₁.get r).1 x ≤ ∑ r : Fin rest₁.length, t₁ r.succ := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hβle1 : β (rest₁.get r).1 x ≤ 1 := by
              have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ β (rest₁.get r).1 i :=
                fun i _ => htail_nn hrest₁ r i
              have := Finset.single_le_sum hnn (Finset.mem_univ x)
              linarith [hvalid_sum hrest₁ r]
            nlinarith [ht₁ r.succ]
          have hle2 : s₁ x ≤ ∑ i : Fin (n + 1), s₁ i :=
            Finset.single_le_sum (fun i _ => by
              by_cases hi : i ∈ stop₁
              · exact (hs₁_pos i hi).le
              · rw [hs₁_out i hi]) (Finset.mem_univ x)
          linarith
        change (∑ r : Fin (rest₁.length + 1), t₁ r) + ∑ i : Fin (n + 1), s₁ i = 1 at hsum₁
        linarith
      have heq_tail : (∑ r : Fin rest₁.length, t₁ r.succ • faceFoot v β (rest₁.get r).1) +
            ∑ i : Fin (n + 1), s₁ i • v i =
          (∑ r : Fin rest₂.length, t₂ r.succ • faceFoot v β (rest₂.get r).1) +
            ∑ i : Fin (n + 1), s₂ i • v i := by
        change (∑ r : Fin (rest₁.length + 1), t₁ r • faceFoot v β (((S, a₁) :: rest₁).get r).1) +
                 ∑ i : Fin (n + 1), s₁ i • v i =
               (∑ r : Fin (rest₂.length + 1), t₂ r • faceFoot v β (((S, a₁) :: rest₂).get r).1) +
                 ∑ i : Fin (n + 1), s₂ i • v i at heq
        rw [Fin.sum_univ_succ (fun r => t₁ r • faceFoot v β (((S, a₁) :: rest₁).get r).1),
            Fin.sum_univ_succ (fun r => t₂ r • faceFoot v β (((S, a₁) :: rest₂).get r).1)] at heq
        change t₁ 0 • faceFoot v β S + (∑ r : Fin rest₁.length, t₁ r.succ • faceFoot v β (rest₁.get r).1) +
                 ∑ i : Fin (n + 1), s₁ i • v i =
               t₂ 0 • faceFoot v β S + (∑ r : Fin rest₂.length, t₂ r.succ • faceFoot v β (rest₂.get r).1) +
                 ∑ i : Fin (n + 1), s₂ i • v i at heq
        rw [ht0_eq, add_assoc, add_assoc] at heq
        exact add_left_cancel heq
      have hdiv_eq : (∑ r : Fin rest₁.length, (t₁ r.succ / (1 - t₁ 0)) • faceFoot v β (rest₁.get r).1) +
            ∑ i : Fin (n + 1), (s₁ i / (1 - t₁ 0)) • v i =
          (∑ r : Fin rest₂.length, (t₂ r.succ / (1 - t₁ 0)) • faceFoot v β (rest₂.get r).1) +
            ∑ i : Fin (n + 1), (s₂ i / (1 - t₁ 0)) • v i := by
        have hsc := congrArg (fun x => (1 - t₁ 0)⁻¹ • x) heq_tail
        simp only [smul_add, Finset.smul_sum, smul_smul, div_eq_inv_mul] at hsc ⊢
        exact hsc
      have hsum₁' : (∑ r : Fin rest₁.length, t₁ r.succ / (1 - t₁ 0)) +
            ∑ i : Fin (n + 1), s₁ i / (1 - t₁ 0) = 1 := by
        rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
        have h1 : (∑ r : Fin (rest₁.length + 1), t₁ r) = t₁ 0 + ∑ r : Fin rest₁.length, t₁ r.succ :=
          Fin.sum_univ_succ _
        change (∑ r : Fin (rest₁.length + 1), t₁ r) + ∑ i : Fin (n + 1), s₁ i = 1 at hsum₁
        have : (∑ r : Fin rest₁.length, t₁ r.succ) + ∑ i : Fin (n + 1), s₁ i = 1 - t₁ 0 := by linarith
        rw [this, div_self hrem_pos.ne']
      have hsum₂' : (∑ r : Fin rest₂.length, t₂ r.succ / (1 - t₁ 0)) +
            ∑ i : Fin (n + 1), s₂ i / (1 - t₁ 0) = 1 := by
        rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
        have h2 : (∑ r : Fin (rest₂.length + 1), t₂ r) = t₂ 0 + ∑ r : Fin rest₂.length, t₂ r.succ :=
          Fin.sum_univ_succ _
        change (∑ r : Fin (rest₂.length + 1), t₂ r) + ∑ i : Fin (n + 1), s₂ i = 1 at hsum₂
        have : (∑ r : Fin rest₂.length, t₂ r.succ) + ∑ i : Fin (n + 1), s₂ i = 1 - t₁ 0 := by linarith
        rw [this, div_self hrem_pos.ne']
      have ⟨hrest_eq, hstop_eq⟩ := ih hrest₂
        (fun r => div_pos (ht₁ r.succ) hrem_pos)
        (fun i hi => div_pos (hs₁_pos i hi) hrem_pos)
        (fun i hi => by rw [hs₁_out i hi, zero_div])
        (fun r => div_pos (ht₂ r.succ) hrem_pos)
        (fun i hi => div_pos (hs₂_pos i hi) hrem_pos)
        (fun i hi => by rw [hs₂_out i hi, zero_div])
        hsum₁' hsum₂' hdiv_eq
      exact ⟨congrArg ((S, a₁) :: ·) hrest_eq, hstop_eq⟩
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
structure CellComb (n ℓ : ℕ) where
  R : Finset (Fin (ℓ + 1))
  Γ : Fin (ℓ + 1) → Finset (Fin (n + 1))
  L : List (List (Fin (n + 1)))
  Γ_nonempty : ∀ i ∈ R, (Γ i).Nonempty
  Γ_empty : ∀ i ∉ R, Γ i = ∅
  Γ_disjoint : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j)
  L_nonempty : ∀ γ ∈ L, γ ≠ []
  L_nodup : ∀ γ ∈ L, γ.Nodup
  L_disjoint_chains : L.Pairwise (fun γ₁ γ₂ => List.Disjoint γ₁ γ₂)
  L_disjoint_Γ : ∀ γ ∈ L, ∀ i, ∀ u ∈ γ, u ∉ Γ i
  cover : ∀ u : Fin (n + 1), (∃ i ∈ R, u ∈ Γ i) ∨ (∃ γ ∈ L, u ∈ γ)
namespace CellComb
variable {n ℓ : ℕ}
def IsAcceptable (C : CellComb n ℓ) (F : Finset (Fin (n + 1))) : Prop :=
  F.Nonempty ∧ ∀ i ∈ C.R, (F ∩ C.Γ i).Nonempty
def firstIn (γ : List (Fin (n + 1))) (F : Finset (Fin (n + 1))) : Option (Fin (n + 1)) :=
  γ.find? (fun u => u ∈ F)
set_option maxHeartbeats 5000000 in
lemma firstIn_some_mem {γ : List (Fin (n + 1))} {F : Finset (Fin (n + 1))}
    {u : Fin (n + 1)} (h : firstIn γ F = some u) : u ∈ γ ∧ u ∈ F := by
  unfold firstIn at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
set_option maxHeartbeats 5000000 in
lemma firstIn_isSome_iff {γ : List (Fin (n + 1))} {F : Finset (Fin (n + 1))} :
    (firstIn γ F).isSome ↔ ∃ u ∈ γ, u ∈ F := by
  unfold firstIn
  rw [List.find?_isSome]
  simp
set_option maxHeartbeats 5000000 in
lemma firstIn_eq_some_index {γ : List (Fin (n + 1))} {F : Finset (Fin (n + 1))}
    {u : Fin (n + 1)} (h : firstIn γ F = some u) :
    ∃ (p q : List (Fin (n + 1))), γ = p ++ u :: q ∧ u ∈ F ∧ ∀ x ∈ p, x ∉ F := by
  unfold firstIn at h
  obtain ⟨huF, p, q, hγeq, hnone⟩ := List.find?_eq_some_iff_append.mp h
  exact ⟨p, q, hγeq, by simpa using huF, fun x hx => by simpa using hnone x hx⟩
def isMinIn (C : CellComb n ℓ) (F : Finset (Fin (n + 1))) (u : Fin (n + 1)) : Prop :=
  (u ∈ F ∧ ∃ i ∈ C.R, u ∈ C.Γ i) ∨
  (∃ γ ∈ C.L, firstIn γ F = some u)
noncomputable def minSet (C : CellComb n ℓ) (F : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun u => C.isMinIn F u)
set_option maxHeartbeats 5000000 in
lemma mem_minSet_iff (C : CellComb n ℓ) (F : Finset (Fin (n + 1))) (u : Fin (n + 1)) :
    u ∈ C.minSet F ↔ C.isMinIn F u := by
  classical
  simp [minSet]
set_option maxHeartbeats 5000000 in
lemma minSet_subset (C : CellComb n ℓ) (F : Finset (Fin (n + 1))) :
    C.minSet F ⊆ F := by
  intro u hu
  rw [mem_minSet_iff] at hu
  rcases hu with ⟨huF, _⟩ | ⟨γ, _, hfirst⟩
  · exact huF
  · exact (firstIn_some_mem hfirst).2
set_option maxHeartbeats 5000000 in
lemma minSet_nonempty_of_nonempty (C : CellComb n ℓ) {F : Finset (Fin (n + 1))}
    (hF : F.Nonempty) : (C.minSet F).Nonempty := by
  obtain ⟨u, huF⟩ := hF
  rcases C.cover u with ⟨i, hiR, huΓ⟩ | ⟨γ, hγL, huγ⟩
  · exact ⟨u, (C.mem_minSet_iff F u).mpr (Or.inl ⟨huF, i, hiR, huΓ⟩)⟩
  · have hsome : (firstIn γ F).isSome := firstIn_isSome_iff.mpr ⟨u, huγ, huF⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨w, (C.mem_minSet_iff F w).mpr (Or.inr ⟨γ, hγL, hw⟩)⟩
def chainSteps : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: chainSteps (b :: rest)
def allChainSteps (C : CellComb n ℓ) : List (Fin (n + 1) × Fin (n + 1)) :=
  C.L.flatMap chainSteps
def initCell {n ℓ : ℕ}
    (Γ : Fin (ℓ + 1) → Finset (Fin (n + 1)))
    (hne : ∀ i, (Γ i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j))
    (hcov : ∀ u : Fin (n + 1), ∃ i, u ∈ Γ i) : CellComb n ℓ where
  R := Finset.univ
  Γ := Γ
  L := []
  Γ_nonempty := fun i _ => hne i
  Γ_empty := fun i hi => absurd (Finset.mem_univ i) hi
  Γ_disjoint := hdisj
  L_nonempty := by simp
  L_nodup := by simp
  L_disjoint_chains := by simp
  L_disjoint_Γ := by simp
  cover := fun u => Or.inl (by obtain ⟨i, hi⟩ := hcov u; exact ⟨i, Finset.mem_univ i, hi⟩)
set_option maxHeartbeats 5000000 in
lemma flag_stop_drops_one_cluster (C : CellComb n ℓ)
    (hR : C.R.Nonempty)
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    (hsupp : ∀ F, C.IsAcceptable F → ∀ u, 0 < β F u ↔ u ∈ C.minSet F)
    {S stop : Finset (Fin (n + 1))} {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hS : C.IsAcceptable S)
    (hvf : IsValidFlag C.IsAcceptable β S stop steps) :
    ∃ i₀ ∈ C.R, stop ∩ C.Γ i₀ = ∅ ∧ ∀ i ∈ C.R, i ≠ i₀ → (stop ∩ C.Γ i).Nonempty := by
  induction hvf with
  | stop hnot => exact absurd hS hnot
  | @step S' stop' a rest hacc' ha_mem ha_pos hrest ih =>
    have ha_min : C.isMinIn S' a := (C.mem_minSet_iff S' a).mp ((hsupp S' hacc' a).mp ha_pos)
    by_cases hacc_er : C.IsAcceptable (S'.erase a)
    · exact ih hacc_er
    · cases hrest with
      | step hacc_bad _ _ _ => exact absurd hacc_bad hacc_er
      | stop _ =>
        rcases ha_min with ⟨_, i₀, hi₀R, haΓ₀⟩ | ⟨γ, hγL, hfirst⟩
        · refine ⟨i₀, hi₀R, ?_, ?_⟩
          ·
            by_contra hne_emp
            have hne' : (S'.erase a ∩ C.Γ i₀).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_emp
            apply hacc_er
            refine ⟨hne'.mono Finset.inter_subset_left, fun i hiR => ?_⟩
            by_cases hi : i = i₀
            · subst hi; exact hne'
            · obtain ⟨x, hx⟩ := hacc'.2 i hiR
              have hx_ne_a : x ≠ a := fun hxa => by
                subst hxa
                exact Finset.disjoint_left.mp (C.Γ_disjoint i i₀ hi) (Finset.mem_inter.mp hx).2 haΓ₀
              exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hx_ne_a, (Finset.mem_inter.mp hx).1⟩,
                (Finset.mem_inter.mp hx).2⟩⟩
          · intro i hiR hne
            obtain ⟨x, hx⟩ := hacc'.2 i hiR
            have hx_ne_a : x ≠ a := fun hxa => by
              subst hxa
              exact Finset.disjoint_left.mp (C.Γ_disjoint i i₀ hne) (Finset.mem_inter.mp hx).2 haΓ₀
            exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hx_ne_a, (Finset.mem_inter.mp hx).1⟩,
              (Finset.mem_inter.mp hx).2⟩⟩
        · exfalso
          apply hacc_er
          have ha_not_Γ : ∀ i, a ∉ C.Γ i := fun i => C.L_disjoint_Γ γ hγL i a (firstIn_some_mem hfirst).1
          have hcl : ∀ i ∈ C.R, ((S'.erase a) ∩ C.Γ i).Nonempty := by
            intro i hiR
            obtain ⟨x, hx⟩ := hacc'.2 i hiR
            have hx_ne_a : x ≠ a := fun hxa => by
              subst hxa; exact ha_not_Γ i (Finset.mem_inter.mp hx).2
            exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hx_ne_a, (Finset.mem_inter.mp hx).1⟩,
              (Finset.mem_inter.mp hx).2⟩⟩
          obtain ⟨i, hiR⟩ := hR
          exact ⟨(hcl i hiR).mono Finset.inter_subset_left, hcl⟩
end CellComb
section CentreLemma
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma orthoscheme_barycentre_foot_pos
    {d k : ℕ} (b : Fin (k + 1) → E d)
    (horth : ∀ i j : Fin k, i ≠ j → ⟪b i.succ - b i.castSucc, b j.succ - b j.castSucc⟫ = 0)
    (hne : ∀ i : Fin k, b i.succ - b i.castSucc ≠ 0)
    (S : Finset (Fin (k + 1))) (hS : S.Nonempty) :
    ∃ α : Fin (k + 1) → ℝ,
      (∀ i ∈ S, 0 < α i) ∧
      (∀ i ∉ S, α i = 0) ∧
      (∑ i : Fin (k + 1), α i = 1) ∧
      ∀ i ∈ S, ∀ j ∈ S,
        ⟪(∑ l : Fin (k + 1), ((k : ℝ) + 1)⁻¹ • b l) - ∑ l : Fin (k + 1), α l • b l,
         b i - b j⟫ = 0 := by
  let w : Fin (k + 1) → ℝ := fun _ => ((k : ℝ) + 1)⁻¹
  have hw_pos : ∀ i, 0 < w i := fun _ => inv_pos.mpr (by positivity)
  have hw_sum : ∑ i : Fin (k + 1), w i = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul]
    field_simp
  let t : Fin k → ℝ := pathOfBary w
  have ht_pos : ∀ i : Fin k, 0 < t i := by
    intro i
    dsimp [t, pathOfBary]
    calc (0 : ℝ) < w i.succ := hw_pos i.succ
      _ ≤ ∑ j : Fin (k + 1), if i.val < j.val then w j else 0 := by
          have := Finset.single_le_sum (f := fun j : Fin (k + 1) => if i.val < j.val then w j else 0)
            (fun j _ => by split_ifs <;> [exact (hw_pos j).le; exact le_rfl]) (Finset.mem_univ i.succ)
          simpa [Fin.val_succ] using this
  have ht_lt_one : ∀ i : Fin k, t i < 1 := by
    intro i
    dsimp [t, pathOfBary]
    have h0 : w 0 > 0 := hw_pos 0
    have hsum : ∑ j : Fin (k + 1), (if i.val < j.val then w j else 0) +
        ∑ j : Fin (k + 1), (if ¬ i.val < j.val then w j else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      convert hw_sum using 1
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hrest : w 0 ≤ ∑ j : Fin (k + 1), if ¬ i.val < j.val then w j else 0 := by
      have := Finset.single_le_sum (f := fun j : Fin (k + 1) => if ¬ i.val < j.val then w j else 0)
        (fun j _ => by split_ifs <;> [exact le_rfl; exact (hw_pos j).le]) (Finset.mem_univ 0)
      simpa using this
    linarith
  have ht_anti : StrictAnti t := by
    intro i j hij
    dsimp [t, pathOfBary]
    have hdiff : ∑ l : Fin (k + 1), (if i.val < l.val then w l else 0) -
        ∑ l : Fin (k + 1), (if j.val < l.val then w l else 0) =
        ∑ l : Fin (k + 1), (if i.val < l.val ∧ l.val ≤ j.val then w l else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hi : i.val < l.val <;> by_cases hj : j.val < l.val <;> simp_all [not_le, not_lt]
      all_goals omega
    have hpos_mid : 0 < ∑ l : Fin (k + 1), (if i.val < l.val ∧ l.val ≤ j.val then w l else 0) := by
      have hmem := Finset.single_le_sum
        (f := fun l : Fin (k + 1) => if i.val < l.val ∧ l.val ≤ j.val then w l else 0)
        (fun l _ => by split_ifs <;> [exact (hw_pos l).le; exact le_rfl])
        (Finset.mem_univ j.castSucc)
      have hcond : i.val < j.castSucc.val ∧ j.castSucc.val ≤ j.val := by
        simp only [Fin.val_castSucc]; exact ⟨hij, le_rfl⟩
      rw [if_pos hcond] at hmem
      linarith [hw_pos j.castSucc]
    linarith
  obtain ⟨α, hα_pos, hα_out, hα_sum, hα_orth⟩ :=
    orthoscheme_interior_projects_to_relint b hne horth t ht_pos ht_lt_one ht_anti S hS
  have hy_eq : orthoPoint b t = ∑ l : Fin (k + 1), w l • b l := orthoPoint_pathOfBary b w hw_sum
  refine ⟨α, hα_pos, hα_out, hα_sum, fun i hi j hj => ?_⟩
  have h := hα_orth i hi j hj
  rw [hy_eq] at h
  have hneg : (∑ l : Fin (k + 1), w l • b l) - ∑ l : Fin (k + 1), α l • b l =
      -((∑ l : Fin (k + 1), α l • b l) - ∑ l : Fin (k + 1), w l • b l) := by abel
  rw [hneg, inner_neg_left, h, neg_zero]
set_option maxHeartbeats 5000000 in
private lemma chainSteps_fst_mem {α : Type*} {l : List α} {s : α × α}
    (hs : s ∈ CellComb.chainSteps l) : s.1 ∈ l := by
  induction l with
  | nil => simp [CellComb.chainSteps] at hs
  | cons a tl ih =>
    cases tl with
    | nil => simp [CellComb.chainSteps] at hs
    | cons b rest =>
      simp only [CellComb.chainSteps, List.mem_cons] at hs
      rcases hs with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)
set_option maxHeartbeats 5000000 in
private lemma chainSteps_snd_mem {α : Type*} {l : List α} {s : α × α}
    (hs : s ∈ CellComb.chainSteps l) : s.2 ∈ l := by
  induction l with
  | nil => simp [CellComb.chainSteps] at hs
  | cons a tl ih =>
    cases tl with
    | nil => simp [CellComb.chainSteps] at hs
    | cons b rest =>
      simp only [CellComb.chainSteps, List.mem_cons] at hs
      rcases hs with rfl | hr
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)
set_option maxHeartbeats 5000000 in
private lemma chainSteps_snd_mem_tail {α : Type*} {h : α} {t : List α} {s : α × α}
    (hs : s ∈ CellComb.chainSteps (h :: t)) : s.2 ∈ t := by
  induction t generalizing h with
  | nil => simp [CellComb.chainSteps] at hs
  | cons b rest ih =>
    simp only [CellComb.chainSteps, List.mem_cons] at hs
    rcases hs with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hr)
set_option maxHeartbeats 5000000 in
private lemma chainSteps_subset_append_right {α : Type*} (pre : List α) {z : α} (post : List α)
    {s : α × α} (hs : s ∈ CellComb.chainSteps (z :: post)) :
    s ∈ CellComb.chainSteps (pre ++ z :: post) := by
  induction pre with
  | nil => exact hs
  | cons a tl ih =>
    cases tl with
    | nil => exact List.mem_cons_of_mem _ hs
    | cons b tl2 => exact List.mem_cons_of_mem _ ih
set_option maxHeartbeats 5000000 in
private lemma chainSteps_subset_append_left {α : Type*} (pre : List α) {z : α} (post : List α)
    {s : α × α} (hs : s ∈ CellComb.chainSteps (pre ++ [z])) :
    s ∈ CellComb.chainSteps (pre ++ z :: post) := by
  induction pre with
  | nil => simp [CellComb.chainSteps] at hs
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.cons_append, List.nil_append, CellComb.chainSteps, List.mem_cons,
        List.not_mem_nil, or_false] at hs
      subst hs
      cases post with
      | nil => exact List.mem_cons_self
      | cons b rest => exact List.mem_cons_self
    | cons b tl2 =>
      simp only [List.cons_append, CellComb.chainSteps, List.mem_cons] at hs ⊢
      rcases hs with rfl | hr
      · exact Or.inl rfl
      · exact Or.inr (ih hr)
set_option maxHeartbeats 5000000 in
private lemma telescope_chainSteps_orth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {α : Type*} (v : α → V) (u : V) :
    ∀ (l : List α) (a : α),
      (∀ s ∈ CellComb.chainSteps (l ++ [a]), ⟪v s.2 - v s.1, u⟫ = 0) →
      ∀ (hd : α) (tl : List α), l = hd :: tl → ⟪v a - v hd, u⟫ = 0
  | [], _, _, _, _, h => by cases h
  | [x], a, hst, hd, tl, h => by
    simp only [List.cons.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact hst (x, a) (by simp [CellComb.chainSteps])
  | x :: y :: rest, a, hst, hd, tl, h => by
    simp only [List.cons.injEq] at h
    rcases h with ⟨rfl, _⟩
    have h1 : ⟪v y - v x, u⟫ = 0 := hst (x, y) (by simp [CellComb.chainSteps])
    have h2 : ⟪v a - v y, u⟫ = 0 :=
      telescope_chainSteps_orth v u (y :: rest) a
        (fun s hs => hst s (by simp only [List.cons_append, CellComb.chainSteps, List.mem_cons]; exact Or.inr hs))
        y rest rfl
    have hsp : v a - v x = (v a - v y) + (v y - v x) := by abel
    rw [hsp, inner_add_left, h2, h1, add_zero]
set_option maxHeartbeats 5000000 in
private lemma telescope_tail_orth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {α : Type*} (v : α → V) (u : V) :
    ∀ (z : α) (post : List α) (a : α),
      a ∈ z :: post →
      (∀ s ∈ CellComb.chainSteps (z :: post), ⟪u, v s.2 - v s.1⟫ = 0) →
      ⟪u, v a - v z⟫ = 0
  | z, [], a, ha, _ => by
    have : a = z := by simpa using ha
    subst this; simp
  | z, b :: rest, a, ha, hst => by
    rcases List.mem_cons.mp ha with rfl | hrest
    · simp
    · have h1 : ⟪u, v b - v z⟫ = 0 := hst (z, b) (by simp [CellComb.chainSteps])
      have h2 : ⟪u, v a - v b⟫ = 0 :=
        telescope_tail_orth v u b rest a hrest
          (fun s hs => hst s (by simp only [CellComb.chainSteps, List.mem_cons]; exact Or.inr hs))
      have hsp : v a - v z = (v a - v b) + (v b - v z) := by abel
      rw [hsp, inner_add_right, h2, h1, add_zero]
set_option maxHeartbeats 5000000 in
private lemma append_mid_nodup_unique {α : Type*} {p₁ p₂ q₁ q₂ : List α} {z : α}
    (hnd : (p₁ ++ z :: q₁).Nodup)
    (heq : p₁ ++ z :: q₁ = p₂ ++ z :: q₂) : p₁ = p₂ := by
  induction p₁ generalizing p₂ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons a t =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      have hz_in : z ∈ q₁ := by
        rw [htail]; exact List.mem_append_right _ List.mem_cons_self
      exact absurd hz_in (List.nodup_cons.mp (by simpa using hnd)).1
  | cons a t ih =>
    cases p₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      have hnd' : (a :: (t ++ a :: q₁)).Nodup := hnd
      have hz_in : a ∈ t ++ a :: q₁ := List.mem_append_right _ List.mem_cons_self
      exact absurd hz_in (List.nodup_cons.mp hnd').1
    | cons b t₂ =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      have hnd' : (t ++ z :: q₁).Nodup := (List.nodup_cons.mp hnd).2
      exact congrArg (a :: ·) (ih hnd' htail)
set_option maxHeartbeats 5000000 in
lemma foot_minSet_eq_foot_face
    {d n ℓ : ℕ} (C : CellComb n ℓ) (v : Fin (n + 1) → E d)
    (F : Finset (Fin (n + 1))) (_hF : F.Nonempty)
    (x p : E d)
    (hstep_orth_min : ∀ s ∈ C.allChainSteps,
      ∀ a ∈ C.minSet Finset.univ, ∀ b ∈ C.minSet Finset.univ,
        ⟪v s.2 - v s.1, v a - v b⟫ = 0)
    (hstep_orth_step : ∀ s₁ ∈ C.allChainSteps, ∀ s₂ ∈ C.allChainSteps,
      s₁ ≠ s₂ → ⟪v s₁.2 - v s₁.1, v s₂.2 - v s₂.1⟫ = 0)
    (hx_aff : ∃ α : Fin (n + 1) → ℝ,
      (∀ i ∉ C.minSet Finset.univ, α i = 0) ∧ ∑ i, α i = 1 ∧ x = ∑ i, α i • v i)
    (hp_aff : ∃ β : Fin (n + 1) → ℝ,
      (∀ i ∉ C.minSet F, β i = 0) ∧ ∑ i, β i = 1 ∧ p = ∑ i, β i • v i)
    (hp_orth_min : ∀ a ∈ C.minSet F, ∀ b ∈ C.minSet F, ⟪x - p, v a - v b⟫ = 0) :
    ∀ a ∈ F, ∀ b ∈ F, ⟪x - p, v a - v b⟫ = 0 := by
  have htail_diff : ∀ {γ : List (Fin (n + 1))} (a z : Fin (n + 1)),
      γ ∈ C.L → CellComb.firstIn γ F = some z → a ∈ γ → a ∈ F →
      ⟪x - p, v a - v z⟫ = 0 := by
    intro γ a z hγ hfirst haγ haF
    obtain ⟨pre, post, hγeq, _, hpre_not⟩ := CellComb.firstIn_eq_some_index hfirst
    have ha_in_tail : a ∈ z :: post := by
      have ha_app : a ∈ pre ++ z :: post := hγeq ▸ haγ
      rcases List.mem_append.mp ha_app with hap | hzt
      · exact absurd haF (hpre_not a hap)
      · exact hzt
    refine telescope_tail_orth v (x - p) z post a ha_in_tail fun s hs => ?_
    have hs_all : s ∈ C.allChainSteps :=
      List.mem_flatMap.mpr ⟨γ, hγ, hγeq ▸ chainSteps_subset_append_right pre post hs⟩
    have hs_not_pre : ∀ s' ∈ CellComb.chainSteps (pre ++ [z]), s' ≠ s := by
      intro s' hs' hEq
      subst hEq
      have hnd : (pre ++ z :: post).Nodup := hγeq ▸ C.L_nodup γ hγ
      have hnd_pair := List.nodup_append.mp hnd
      have h1 : s'.2 ∈ post := chainSteps_snd_mem_tail hs
      have h2 : s'.2 ∈ pre ++ [z] := chainSteps_snd_mem hs'
      rcases List.mem_append.mp h2 with h2p | h2z
      · exact hnd_pair.2.2 s'.2 h2p s'.2 (List.mem_cons_of_mem z h1) rfl
      · have hz_eq : s'.2 = z := by simpa using h2z
        subst hz_eq
        exact (List.nodup_cons.mp hnd_pair.2.1).1 h1
    have horth_min_v : ∀ w ∈ C.minSet F, ∀ r ∈ C.minSet Finset.univ,
        ⟪v w - v r, v s.2 - v s.1⟫ = 0 := by
      intro w hw r hr
      rw [CellComb.mem_minSet_iff] at hw
      rcases hw with ⟨_, i, hiR, hwΓ⟩ | ⟨γ', hγ'L, hfirst'⟩
      · have hw_minV : w ∈ C.minSet Finset.univ :=
          (C.mem_minSet_iff _ _).mpr (Or.inl ⟨Finset.mem_univ w, i, hiR, hwΓ⟩)
        rw [real_inner_comm]
        exact hstep_orth_min s hs_all w hw_minV r hr
      · cases hγ'eq : γ' with
        | nil => exact absurd hγ'eq (C.L_nonempty γ' hγ'L)
        | cons r' rest' =>
          have hr'_minV : r' ∈ C.minSet Finset.univ := by
            refine (C.mem_minSet_iff _ _).mpr (Or.inr ⟨γ', hγ'L, ?_⟩)
            simp [CellComb.firstIn, hγ'eq]
          have hdecomp : v w - v r = (v w - v r') + (v r' - v r) := by abel
          rw [hdecomp, inner_add_left]
          have hpart2 : ⟪v r' - v r, v s.2 - v s.1⟫ = 0 := by
            rw [real_inner_comm]
            exact hstep_orth_min s hs_all r' hr'_minV r hr
          have hpart1 : ⟪v w - v r', v s.2 - v s.1⟫ = 0 := by
            obtain ⟨pre', post', hγ'dec, _, _⟩ := CellComb.firstIn_eq_some_index hfirst'
            have hsteps_ok : ∀ s' ∈ CellComb.chainSteps (pre' ++ [w]),
                ⟪v s'.2 - v s'.1, v s.2 - v s.1⟫ = 0 := by
              intro s' hs'
              have hs'_all : s' ∈ C.allChainSteps :=
                List.mem_flatMap.mpr ⟨γ', hγ'L, hγ'dec ▸ chainSteps_subset_append_left pre' post' hs'⟩
              have hne_ss' : s' ≠ s := by
                by_cases hgg : γ' = γ
                · subst hgg
                  have hzw : z = w := Option.some.inj (hfirst.symm.trans hfirst')
                  subst hzw
                  have hnd' : (pre' ++ z :: post').Nodup := hγ'dec ▸ C.L_nodup γ' hγ'L
                  have hpre_eq : pre' = pre := append_mid_nodup_unique hnd' (hγ'dec.symm.trans hγeq)
                  subst hpre_eq
                  exact hs_not_pre s' hs'
                · intro hEq
                  subst hEq
                  have hdisj : List.Disjoint γ' γ := by
                    have hpw := C.L_disjoint_chains
                    rw [List.pairwise_iff_getElem] at hpw
                    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hγ'L
                    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hγ
                    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
                    · exact hpw i₁ i₂ hi₁ hi₂ hlt
                    · subst heq; exact absurd rfl hgg
                    · exact fun x h1 h2 => hpw i₂ i₁ hi₂ hi₁ hgt h2 h1
                  have hs1_in_γ' : s'.1 ∈ γ' := by
                    rw [hγ'dec]
                    have h := chainSteps_fst_mem hs'
                    rcases List.mem_append.mp h with hp | hw'
                    · exact List.mem_append_left _ hp
                    · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl (by simpa using hw')))
                  have hs1_in_γ : s'.1 ∈ γ :=
                    hγeq ▸ List.mem_append_right _ (chainSteps_fst_mem hs)
                  exact hdisj hs1_in_γ' hs1_in_γ
              exact hstep_orth_step s' hs'_all s hs_all hne_ss'
            cases hpre' : pre' with
            | nil =>
              have hrw : r' = w := by
                rw [hpre'] at hγ'dec
                have h := hγ'eq.symm.trans hγ'dec
                simp only [List.nil_append, List.cons.injEq] at h
                exact h.1
              subst hrw; simp
            | cons pa pt =>
              have hrp : r' = pa := by
                rw [hpre'] at hγ'dec
                have h := hγ'eq.symm.trans hγ'dec
                simp only [List.cons_append, List.cons.injEq] at h
                exact h.1
              subst hrp
              exact telescope_chainSteps_orth v (v s.2 - v s.1) pre' w hsteps_ok r' pt hpre'
          rw [hpart1, hpart2, add_zero]
    obtain ⟨α, hα_out, hα_sum, hx_eq⟩ := hx_aff
    obtain ⟨β, hβ_out, hβ_sum, hp_eq⟩ := hp_aff
    obtain ⟨r₀, hr₀⟩ := C.minSet_nonempty_of_nonempty (F := Finset.univ) Finset.univ_nonempty
    have hexp : x - p = (∑ i, α i • (v i - v r₀)) - ∑ j, β j • (v j - v r₀) := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
          hα_sum, hβ_sum, one_smul, ← hx_eq, ← hp_eq]
      abel
    rw [hexp, inner_sub_left, sum_inner, sum_inner]
    have h1 : ∑ i, ⟪α i • (v i - v r₀), v s.2 - v s.1⟫ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ C.minSet Finset.univ
      · rw [real_inner_smul_left, real_inner_comm, hstep_orth_min s hs_all i hi r₀ hr₀, mul_zero]
      · rw [hα_out i hi, zero_smul, inner_zero_left]
    have h2 : ∑ j, ⟪β j • (v j - v r₀), v s.2 - v s.1⟫ = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ C.minSet F
      · rw [real_inner_smul_left, horth_min_v j hj r₀ hr₀, mul_zero]
      · rw [hβ_out j hj, zero_smul, inner_zero_left]
    rw [h1, h2, sub_self]
  have hrep : ∀ a ∈ F, ∃ a₀ ∈ C.minSet F, ⟪x - p, v a - v a₀⟫ = 0 := by
    intro a haF
    rcases C.cover a with ⟨i, hiR, haΓ⟩ | ⟨γ, hγL, haγ⟩
    · exact ⟨a, (C.mem_minSet_iff F a).mpr (Or.inl ⟨haF, i, hiR, haΓ⟩), by simp⟩
    · have hsome : (CellComb.firstIn γ F).isSome := CellComb.firstIn_isSome_iff.mpr ⟨a, haγ, haF⟩
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsome
      exact ⟨z, (C.mem_minSet_iff F z).mpr (Or.inr ⟨γ, hγL, hz⟩), htail_diff a z hγL hz haγ haF⟩
  intro a ha b hb
  obtain ⟨a₀, ha₀, hda⟩ := hrep a ha
  obtain ⟨b₀, hb₀, hdb⟩ := hrep b hb
  have hsp : v a - v b = (v a - v a₀) + (v a₀ - v b₀) - (v b - v b₀) := by abel
  rw [hsp, inner_sub_right, inner_add_right, hda, hdb, hp_orth_min a₀ ha₀ b₀ hb₀]
  ring
set_option maxHeartbeats 5000000 in
lemma exists_bary_foot_tendsto
    {d m : ℕ} {w : ℕ → Fin (m + 1) → E d} {w₀ : Fin (m + 1) → E d}
    {x : ℕ → E d} {x₀ : E d} {α₀ : Fin (m + 1) → ℝ}
    (haff : AffineIndependent ℝ w₀)
    (hw : ∀ i : Fin (m + 1), Tendsto (fun j => w j i) atTop (𝓝 (w₀ i)))
    (hx : Tendsto x atTop (𝓝 x₀))
    (hα₀_sum : ∑ i : Fin (m + 1), α₀ i = 1)
    (hα₀_orth : ∀ i j : Fin (m + 1), ⟪(∑ l, α₀ l • w₀ l) - x₀, w₀ i - w₀ j⟫ = 0) :
    ∃ α : ℕ → Fin (m + 1) → ℝ,
      Tendsto α atTop (𝓝 α₀) ∧
      (∀ j, ∑ i : Fin (m + 1), α j i = 1) ∧
      ∀ᶠ j in atTop, ∀ i₁ i₂ : Fin (m + 1),
        ⟪(∑ l, α j l • w j l) - x j, w j i₁ - w j i₂⟫ = 0 := by
  let u : ℕ → Fin m → E d := fun j q => w j q.succ - w j 0
  let u₀ : Fin m → E d := fun q => w₀ q.succ - w₀ 0
  let y : ℕ → E d := fun j => x j - w j 0
  let y₀ : E d := x₀ - w₀ 0
  let β₀ : Fin m → ℝ := fun q => α₀ q.succ
  have hli : LinearIndependent ℝ u₀ := by
    have h := (affineIndependent_iff_linearIndependent_vsub ℝ w₀ (0 : Fin (m + 1))).mp haff
    let e : Fin m → {i : Fin (m + 1) // i ≠ 0} := fun q => ⟨q.succ, Fin.succ_ne_zero q⟩
    have he_inj : Function.Injective e := fun a b hab =>
      Fin.succ_injective m (congrArg Subtype.val hab)
    exact (h.comp e he_inj)
  have hu : ∀ q : Fin m, Tendsto (fun j => u j q) atTop (𝓝 (u₀ q)) :=
    fun q => (hw q.succ).sub (hw 0)
  have hy : Tendsto y atTop (𝓝 y₀) := hx.sub (hw 0)
  have hβ₀_orth : ∀ p : Fin m, ⟪(∑ q : Fin m, β₀ q • u₀ q) - y₀, u₀ p⟫ = 0 := by
    intro p
    have hsum_eq : (∑ q : Fin m, β₀ q • u₀ q) - y₀ = (∑ l : Fin (m + 1), α₀ l • w₀ l) - x₀ := by
      have h1 : ∑ l : Fin (m + 1), α₀ l • w₀ l = α₀ 0 • w₀ 0 + ∑ q : Fin m, α₀ q.succ • w₀ q.succ :=
        Fin.sum_univ_succ _
      have h2 : ∑ l : Fin (m + 1), α₀ l = α₀ 0 + ∑ q : Fin m, α₀ q.succ := Fin.sum_univ_succ _
      have h3 : ∑ q : Fin m, β₀ q • u₀ q = (∑ q : Fin m, α₀ q.succ • w₀ q.succ) - (∑ q : Fin m, α₀ q.succ) • w₀ 0 := by
        simp_rw [β₀, u₀, smul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [h1, h3]
      have hα0 : α₀ 0 = 1 - ∑ q : Fin m, α₀ q.succ := by linarith
      rw [hα0]
      dsimp [y₀]
      rw [sub_smul, one_smul]
      abel
    rw [hsum_eq]
    exact hα₀_orth p.succ 0
  obtain ⟨β, hβ_tend, hβ_ev⟩ := exists_gram_solution_tendsto hli hu hy hβ₀_orth
  let α : ℕ → Fin (m + 1) → ℝ := fun j =>
    Fin.cons (1 - ∑ q : Fin m, β j q) (β j)
  refine ⟨α, ?_, ?_, ?_⟩
  · rw [tendsto_pi_nhds]
    intro i
    cases i using Fin.cases with
    | zero =>
      have hsum_tend : Tendsto (fun j => ∑ q : Fin m, β j q) atTop (𝓝 (∑ q : Fin m, β₀ q)) :=
        tendsto_finsetSum _ fun q _ => (tendsto_pi_nhds.mp hβ_tend) q
      have h0 : α₀ 0 = 1 - ∑ q : Fin m, β₀ q := by
        have := Fin.sum_univ_succ α₀
        linarith
      rw [h0]
      simpa [α] using tendsto_const_nhds.sub hsum_tend
    | succ q =>
      simpa [α] using (tendsto_pi_nhds.mp hβ_tend) q
  · intro j
    rw [Fin.sum_univ_succ]
    simp [α]
  · refine hβ_ev.mono fun j hj i₁ i₂ => ?_
    have hsum_eq : (∑ l : Fin (m + 1), α j l • w j l) - x j =
        (∑ q : Fin m, β j q • u j q) - y j := by
      rw [Fin.sum_univ_succ]
      simp only [α, Fin.cons_zero, Fin.cons_succ]
      have h3 : ∑ q : Fin m, β j q • u j q =
          (∑ q : Fin m, β j q • w j q.succ) - (∑ q : Fin m, β j q) • w j 0 := by
        simp_rw [u, smul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [h3]; dsimp [y]; rw [sub_smul, one_smul]; abel
    have hdiff : ∀ i : Fin (m + 1), ⟪(∑ l, α j l • w j l) - x j, w j i - w j 0⟫ = 0 := by
      intro i
      cases i using Fin.cases with
      | zero => simp
      | succ p => rw [hsum_eq]; exact hj p
    have hsp : w j i₁ - w j i₂ = (w j i₁ - w j 0) - (w j i₂ - w j 0) := by abel
    rw [hsp, inner_sub_right, hdiff i₁, hdiff i₂, sub_self]
set_option maxHeartbeats 5000000 in
lemma centre_lemma_terminal
    {d n ℓ : ℕ} (C : CellComb n ℓ) (hR : C.R = ∅)
    (v : ℕ → Fin (n + 1) → E d)
    (u : Fin C.L.length → E d)
    (hL_pos : 0 < C.L.length)
    (hu_orth : ∀ i j : Fin (C.L.length - 1), i ≠ j →
      ⟪u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩,
       u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩⟫ = 0)
    (hu_ne : ∀ i : Fin (C.L.length - 1),
      u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩ ≠ 0)
    (hlim : ∀ idx : Fin C.L.length, ∀ x ∈ C.L.get idx,
      Tendsto (fun j => v j x) atTop (𝓝 (u idx)))
    (hstep_orth_min : ∀ j, ∀ s ∈ C.allChainSteps,
      ∀ a ∈ C.minSet Finset.univ, ∀ b ∈ C.minSet Finset.univ,
        ⟪v j s.2 - v j s.1, v j a - v j b⟫ = 0)
    (hstep_orth_step : ∀ j, ∀ s₁ ∈ C.allChainSteps, ∀ s₂ ∈ C.allChainSteps,
      s₁ ≠ s₂ → ⟪v j s₁.2 - v j s₁.1, v j s₂.2 - v j s₂.1⟫ = 0) :
    let x_seq : ℕ → E d := fun j =>
      ∑ idx : Fin C.L.length, (C.L.length : ℝ)⁻¹ •
        v j ((C.L.get idx).head (C.L_nonempty _ (List.get_mem _ _)))
    ∀ᶠ j in atTop, ∃ β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ,
      (∀ F, C.IsAcceptable F → ∀ a ∈ C.minSet F, 0 < β F a) ∧
      (∀ F, C.IsAcceptable F → ∀ a ∉ C.minSet F, β F a = 0) ∧
      (∀ F, C.IsAcceptable F → ∑ a : Fin (n + 1), β F a = 1) ∧
      ∀ F, C.IsAcceptable F → ∀ a ∈ F, ∀ b ∈ F,
        ⟪x_seq j - faceFoot (v j) β F, v j a - v j b⟫ = 0 := by
  intro x_seq
  let q := C.L.length
  let k := q - 1
  have hk : q = k + 1 := by omega
  let u' : Fin (k + 1) → E d := fun i => u ⟨i.val, by omega⟩
  have hu'_orth : ∀ i j : Fin k, i ≠ j → ⟪u' i.succ - u' i.castSucc, u' j.succ - u' j.castSucc⟫ = 0 := by
    intro i j hij
    exact hu_orth ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (fun h => hij (Fin.ext (congrArg Fin.val h)))
  have hu'_ne : ∀ i : Fin k, u' i.succ - u' i.castSucc ≠ 0 :=
    fun i => hu_ne ⟨i.val, by omega⟩
  have hu'_aff : AffineIndependent ℝ u' := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ u' (0 : Fin (k + 1))]
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hinner_vsub : ∀ (l : Fin k) (i : Fin (k + 1)),
        ⟪u' i - u' 0, u' l.succ - u' l.castSucc⟫ =
          if l.val < i.val then ‖u' l.succ - u' l.castSucc‖ ^ 2 else 0 := by
      intro l i
      rw [vsub_zero_eq_sum_steps u' i, sum_inner]
      have hsum : ∑ r : Fin k, ⟪if r.val < i.val then u' r.succ - u' r.castSucc else 0,
            u' l.succ - u' l.castSucc⟫ =
          ⟪if l.val < i.val then u' l.succ - u' l.castSucc else 0,
            u' l.succ - u' l.castSucc⟫ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
        have hrest : ∑ r ∈ Finset.univ.erase l,
            ⟪if r.val < i.val then u' r.succ - u' r.castSucc else 0,
              u' l.succ - u' l.castSucc⟫ = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          split_ifs
          · exact hu'_orth r l (Finset.ne_of_mem_erase hr)
          · simp
        rw [hrest, add_zero]
      rw [hsum]
      split_ifs
      · exact real_inner_self_eq_norm_sq _
      · simp
    have hstep_sum : ∀ l : Fin k,
        ⟪∑ i : {i : Fin (k + 1) // i ≠ 0}, a i • (u' i.val - u' 0),
         u' l.succ - u' l.castSucc⟫ =
        (∑ i : {i : Fin (k + 1) // i ≠ 0}, if l.val < i.val.val then a i else 0) *
          ‖u' l.succ - u' l.castSucc‖ ^ 2 := by
      intro l
      rw [sum_inner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left, hinner_vsub l i.val]
      split_ifs <;> ring
    have htail_zero : ∀ l : Fin k,
        ∑ i : {i : Fin (k + 1) // i ≠ 0}, (if l.val < i.val.val then a i else 0) = 0 := by
      intro l
      have h0 := hstep_sum l
      have ha' : ∑ i : {i : Fin (k + 1) // i ≠ 0}, a i • (u' i.val - u' 0) = 0 := ha
      rw [ha', inner_zero_left] at h0
      have hnsq_pos : 0 < ‖u' l.succ - u' l.castSucc‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (hu'_ne l))
      exact (mul_eq_zero.mp h0.symm).resolve_right hnsq_pos.ne'
    intro i
    have haux : ∀ m : ℕ, ∀ j : {j : Fin (k + 1) // j ≠ 0}, k - j.val.val = m → a j = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro j hmj
        have hj_pos : 0 < j.val.val := Nat.pos_of_ne_zero (fun h => j.property (Fin.ext h))
        let l : Fin k := ⟨j.val.val - 1, by omega⟩
        have htz := htail_zero l
        have hsplit : ∑ i : {i : Fin (k + 1) // i ≠ 0}, (if l.val < i.val.val then a i else 0) = a j := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          have hcond_j : l.val < j.val.val := by change j.val.val - 1 < j.val.val; omega
          rw [if_pos hcond_j]
          have hrest : ∑ i ∈ Finset.univ.erase j, (if l.val < i.val.val then a i else 0) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            split_ifs with hli
            · have hne : i.val.val ≠ j.val.val := Fin.val_ne_of_ne (Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hi))
              have hgt : j.val.val < i.val.val := by change j.val.val - 1 < i.val.val at hli; omega
              exact ihm (k - i.val.val) (by omega) i rfl
            · rfl
          rw [hrest, add_zero]
        linarith
    exact haux (k - i.val.val) i rfl
  have hx_tend : Tendsto x_seq atTop (𝓝 (∑ i : Fin (k + 1), ((k : ℝ) + 1)⁻¹ • u' i)) := by
    let e : Fin (k + 1) ≃ Fin q := finCongr hk.symm
    have heq_sum : ∀ j, x_seq j = ∑ i : Fin (k + 1), ((k : ℝ) + 1)⁻¹ •
        v j ((C.L.get (e i)).head (C.L_nonempty _ (List.get_mem _ _))) := by
      intro j
      dsimp [x_seq]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hcast : (C.L.length : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk
      rw [hcast]
    have hx_eq : x_seq = fun j => ∑ i : Fin (k + 1), ((k : ℝ) + 1)⁻¹ •
        v j ((C.L.get (e i)).head (C.L_nonempty _ (List.get_mem _ _))) := funext heq_sum
    rw [hx_eq]
    refine tendsto_finsetSum _ fun i _ => ?_
    refine (hlim (e i) _ (List.head_mem _)).const_smul _
  have hface : ∀ F : Finset (Fin (n + 1)), C.IsAcceptable F →
      ∀ᶠ j in atTop, ∃ βF : Fin (n + 1) → ℝ,
        (∀ a ∈ C.minSet F, 0 < βF a) ∧
        (∀ a ∉ C.minSet F, βF a = 0) ∧
        (∑ a : Fin (n + 1), βF a = 1) ∧
        ∀ a ∈ F, ∀ b ∈ F,
          ⟪x_seq j - ∑ x, βF x • v j x, v j a - v j b⟫ = 0 := by
    intro F hF
    let S : Finset (Fin (k + 1)) :=
      Finset.univ.filter (fun i => (CellComb.firstIn (C.L.get ⟨i.val, by omega⟩) F).isSome)
    have hS_ne : S.Nonempty := by
      obtain ⟨a, haF⟩ := hF.1
      rcases C.cover a with ⟨i, hiR, _⟩ | ⟨γ, hγL, haγ⟩
      · rw [hR] at hiR; exact absurd hiR (Finset.notMem_empty i)
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hγL
        let i : Fin (k + 1) := ⟨idx, by omega⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        exact CellComb.firstIn_isSome_iff.mpr ⟨a, haγ, haF⟩
    obtain ⟨α₀, hα₀_pos, hα₀_out, hα₀_sum, hα₀_orth⟩ :=
      orthoscheme_barycentre_foot_pos u' hu'_orth hu'_ne S hS_ne
    let m := S.card - 1
    have hm : S.card = m + 1 := by have := hS_ne.card_pos; omega
    let emb : Fin (m + 1) ↪o Fin (k + 1) := S.orderEmbOfFin hm
    let z : Fin (m + 1) → Fin (n + 1) := fun r =>
      let i := emb r
      (CellComb.firstIn (C.L.get ⟨i.val, by omega⟩) F).get (by
        exact (Finset.mem_filter.mp (S.orderEmbOfFin_mem hm r)).2)
    have hz_min : ∀ r : Fin (m + 1), z r ∈ C.minSet F := by
      intro r
      let i := emb r
      refine (C.mem_minSet_iff F (z r)).mpr (Or.inr ⟨C.L.get ⟨i.val, by omega⟩, List.get_mem _ _, ?_⟩)
      exact (Option.some_get _).symm
    have hz_mem_of_min : ∀ a ∈ C.minSet F, ∃ r : Fin (m + 1), z r = a := by
      intro a ha
      rw [CellComb.mem_minSet_iff] at ha
      rcases ha with ⟨_, i, hiR, _⟩ | ⟨γ, hγL, hfirst⟩
      · rw [hR] at hiR; exact absurd hiR (Finset.notMem_empty i)
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hγL
        let i : Fin (k + 1) := ⟨idx, by omega⟩
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change (CellComb.firstIn C.L[idx] F).isSome
          rw [hfirst]; rfl⟩
        have hrange : i ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact hiS
        obtain ⟨r, hr⟩ := hrange
        refine ⟨r, ?_⟩
        dsimp [z]
        have heq : (emb r).val = idx := congrArg Fin.val hr
        have hget : CellComb.firstIn (C.L.get ⟨(emb r).val, by omega⟩) F = some a := by
          have : (⟨(emb r).val, by omega⟩ : Fin C.L.length) = ⟨idx, hidx⟩ := Fin.ext heq
          rw [this]; exact hfirst
        exact Option.some.inj ((Option.some_get _).trans hget)
    have hz_inj : Function.Injective z := by
      intro r₁ r₂ hzz
      by_contra hne
      have hi_ne : (emb r₁).val ≠ (emb r₂).val := Fin.val_ne_of_ne (emb.injective.ne hne)
      have h1 : z r₁ ∈ C.L.get ⟨(emb r₁).val, by omega⟩ :=
        (CellComb.firstIn_some_mem (Option.some_get _).symm).1
      have h2 : z r₂ ∈ C.L.get ⟨(emb r₂).val, by omega⟩ :=
        (CellComb.firstIn_some_mem (Option.some_get _).symm).1
      rw [hzz] at h1
      have hpw := C.L_disjoint_chains
      rw [List.pairwise_iff_getElem] at hpw
      rcases lt_trichotomy (emb r₁).val (emb r₂).val with hlt | heq | hgt
      · exact hpw _ _ _ _ hlt h1 h2
      · exact hi_ne heq
      · exact hpw _ _ _ _ hgt h2 h1
    let w : ℕ → Fin (m + 1) → E d := fun j r => v j (z r)
    let w₀ : Fin (m + 1) → E d := fun r => u' (emb r)
    have hw_aff : AffineIndependent ℝ w₀ := hu'_aff.comp_embedding emb.toEmbedding
    have hw_tend : ∀ r : Fin (m + 1), Tendsto (fun j => w j r) atTop (𝓝 (w₀ r)) := by
      intro r
      exact hlim ⟨(emb r).val, by omega⟩ (z r) (CellComb.firstIn_some_mem (Option.some_get _).symm).1
    let αS : Fin (m + 1) → ℝ := fun r => α₀ (emb r)
    have hαS_sum : ∑ r : Fin (m + 1), αS r = 1 := by
      have : ∑ i : Fin (k + 1), α₀ i = ∑ i ∈ S, α₀ i :=
        (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hα₀_out i hi).symm
      rw [← hα₀_sum, this]
      refine Finset.sum_bij (fun (r : Fin (m + 1)) _ => emb r)
        (fun r _ => S.orderEmbOfFin_mem hm r)
        (fun r₁ _ r₂ _ h => emb.injective h)
        (fun i hi => by
          have : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi
          obtain ⟨r, rfl⟩ := this
          exact ⟨r, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hαS_orth : ∀ r₁ r₂ : Fin (m + 1),
        ⟪(∑ l, αS l • w₀ l) - ∑ i : Fin (k + 1), ((k : ℝ) + 1)⁻¹ • u' i, w₀ r₁ - w₀ r₂⟫ = 0 := by
      intro r₁ r₂
      have hsum_eq : ∑ l : Fin (m + 1), αS l • w₀ l = ∑ i : Fin (k + 1), α₀ i • u' i := by
        have hsub : ∑ i : Fin (k + 1), α₀ i • u' i = ∑ i ∈ S, α₀ i • u' i :=
          (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [hα₀_out i hi, zero_smul]).symm
        rw [hsub]
        refine Finset.sum_bij (fun (r : Fin (m + 1)) _ => emb r)
          (fun r _ => S.orderEmbOfFin_mem hm r)
          (fun r₁ _ r₂ _ h => emb.injective h)
          (fun i hi => by
            have : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi
            obtain ⟨r, rfl⟩ := this
            exact ⟨r, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hsum_eq]
      have h := hα₀_orth (emb r₁) (S.orderEmbOfFin_mem hm r₁) (emb r₂) (S.orderEmbOfFin_mem hm r₂)
      have hneg : (∑ i : Fin (k + 1), α₀ i • u' i) - ∑ i : Fin (k + 1), ((k : ℝ) + 1)⁻¹ • u' i =
          -((∑ i : Fin (k + 1), ((k : ℝ) + 1)⁻¹ • u' i) - ∑ i : Fin (k + 1), α₀ i • u' i) := by abel
      rw [hneg, inner_neg_left, h, neg_zero]
    obtain ⟨α, hα_tend, hα_sum, hα_ev⟩ := exists_bary_foot_tendsto hw_aff hw_tend hx_tend hαS_sum hαS_orth
    have hα_pos_ev : ∀ᶠ j in atTop, ∀ r : Fin (m + 1), 0 < α j r := by
      rw [Filter.eventually_all]; intro r
      exact ((tendsto_pi_nhds.mp hα_tend) r).eventually (Ioi_mem_nhds (hα₀_pos _ (S.orderEmbOfFin_mem hm r)))
    refine (hα_ev.and hα_pos_ev).mono fun j ⟨horth_j, hpos_j⟩ => ?_
    let βF : Fin (n + 1) → ℝ := fun a =>
      if h : ∃ r : Fin (m + 1), z r = a then α j h.choose else 0
    have hβF_z : ∀ r : Fin (m + 1), βF (z r) = α j r := by
      intro r
      have hex : ∃ r' : Fin (m + 1), z r' = z r := ⟨r, rfl⟩
      simp only [βF, dif_pos hex]
      exact congrArg (α j) (hz_inj hex.choose_spec)
    have hβF_out : ∀ a ∉ C.minSet F, βF a = 0 := by
      intro a ha
      have hnex : ¬ ∃ r : Fin (m + 1), z r = a := fun ⟨r, hr⟩ => ha (hr ▸ hz_min r)
      simp [βF, dif_neg hnex]
    have hβF_sum : ∑ a : Fin (n + 1), βF a = 1 := by
      have hsub : ∑ a : Fin (n + 1), βF a = ∑ r : Fin (m + 1), α j r := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image z))]
        · rw [Finset.sum_image (fun r₁ _ r₂ _ h => hz_inj h)]
          exact Finset.sum_congr rfl fun r _ => hβF_z r
        · intro a _ ha
          have hnex : ¬ ∃ r : Fin (m + 1), z r = a := fun ⟨r, hr⟩ =>
            ha (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
          simp [βF, dif_neg hnex]
      rw [hsub, hα_sum j]
    have hβF_pt : ∑ a : Fin (n + 1), βF a • v j a = ∑ r : Fin (m + 1), α j r • w j r := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image z))]
      · rw [Finset.sum_image (fun r₁ _ r₂ _ h => hz_inj h)]
        exact Finset.sum_congr rfl fun r _ => by rw [hβF_z r]
      · intro a _ ha
        have hnex : ¬ ∃ r : Fin (m + 1), z r = a := fun ⟨r, hr⟩ =>
          ha (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
        simp [βF, dif_neg hnex]
    refine ⟨βF, ?_, hβF_out, hβF_sum, ?_⟩
    · intro a ha
      obtain ⟨r, rfl⟩ := hz_mem_of_min a ha
      rw [hβF_z r]; exact hpos_j r
    · have hx_aff : ∃ γ : Fin (n + 1) → ℝ,
          (∀ i ∉ C.minSet Finset.univ, γ i = 0) ∧ ∑ i, γ i = 1 ∧ x_seq j = ∑ i, γ i • v j i := by
        let rootFn : Fin C.L.length → Fin (n + 1) :=
          fun idx => (C.L.get idx).head (C.L_nonempty _ (List.get_mem _ _))
        have hroot_inj : Function.Injective rootFn := by
          intro i₁ i₂ heq
          by_contra hne
          have h1 : rootFn i₁ ∈ C.L.get i₁ := List.head_mem _
          have h2 : rootFn i₂ ∈ C.L.get i₂ := List.head_mem _
          rw [heq] at h1
          have hpw := C.L_disjoint_chains
          rw [List.pairwise_iff_getElem] at hpw
          rcases lt_trichotomy i₁.val i₂.val with hlt | heq' | hgt
          · exact hpw _ _ _ _ hlt h1 h2
          · exact hne (Fin.ext heq')
          · exact hpw _ _ _ _ hgt h2 h1
        have hfirst_head : ∀ (l : List (Fin (n + 1))) (hne : l ≠ []),
            CellComb.firstIn l Finset.univ = some (l.head hne) := by
          intro l hne
          cases l with
          | nil => exact absurd rfl hne
          | cons hd tl => simp [CellComb.firstIn]
        have hroot_min : ∀ idx : Fin C.L.length, rootFn idx ∈ C.minSet Finset.univ := by
          intro idx
          exact (C.mem_minSet_iff _ _).mpr (Or.inr ⟨C.L.get idx, List.get_mem _ _, hfirst_head _ _⟩)
        let γ : Fin (n + 1) → ℝ := fun a =>
          if a ∈ Finset.univ.image rootFn then (C.L.length : ℝ)⁻¹ else 0
        refine ⟨γ, ?_, ?_, ?_⟩
        · intro a ha
          have : a ∉ Finset.univ.image rootFn := fun h => by
            obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp h
            exact ha (hroot_min idx)
          exact if_neg this
        · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image rootFn))]
          · rw [Finset.sum_image (fun i₁ _ i₂ _ h => hroot_inj h)]
            simp [γ, Finset.sum_const, nsmul_eq_mul]
            field_simp [Nat.cast_ne_zero.mpr hL_pos.ne']
          · intro a _ ha; exact if_neg ha
        · dsimp [x_seq]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image rootFn))]
          · rw [Finset.sum_image (fun i₁ _ i₂ _ h => hroot_inj h)]
            exact Finset.sum_congr rfl fun idx _ => by simp [γ, rootFn]
          · intro a _ ha; change (if a ∈ Finset.univ.image rootFn then (C.L.length : ℝ)⁻¹ else 0) • v j a = 0; rw [if_neg ha, zero_smul]
      have hp_orth_min : ∀ a ∈ C.minSet F, ∀ b ∈ C.minSet F,
          ⟪x_seq j - ∑ x, βF x • v j x, v j a - v j b⟫ = 0 := by
        intro a ha b hb
        obtain ⟨r₁, rfl⟩ := hz_mem_of_min a ha
        obtain ⟨r₂, rfl⟩ := hz_mem_of_min b hb
        rw [hβF_pt]
        have h := horth_j r₁ r₂
        have hneg : x_seq j - ∑ r, α j r • w j r = -((∑ r, α j r • w j r) - x_seq j) := by abel
        rw [hneg, inner_neg_left, h, neg_zero]
      exact foot_minSet_eq_foot_face C (v j) F hF.1 (x_seq j) (∑ x, βF x • v j x)
        (hstep_orth_min j) (hstep_orth_step j) hx_aff ⟨βF, hβF_out, hβF_sum, rfl⟩ hp_orth_min
  have hall : ∀ᶠ j in atTop, ∀ F : Finset (Fin (n + 1)),
      C.IsAcceptable F →
      ∃ βF : Fin (n + 1) → ℝ,
        (∀ a ∈ C.minSet F, 0 < βF a) ∧
        (∀ a ∉ C.minSet F, βF a = 0) ∧
        (∑ a : Fin (n + 1), βF a = 1) ∧
        ∀ a ∈ F, ∀ b ∈ F,
          ⟪x_seq j - ∑ x, βF x • v j x, v j a - v j b⟫ = 0 := by
    rw [Filter.eventually_all]
    intro F
    by_cases hF : C.IsAcceptable F
    · exact (hface F hF).mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => absurd h hF
  refine hall.mono fun j hj => ?_
  classical
  let β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ := fun F =>
    if hF : C.IsAcceptable F then (hj F hF).choose else 0
  refine ⟨β, ?_, ?_, ?_, ?_⟩
  · intro F hF a ha; simpa [β, dif_pos hF] using (hj F hF).choose_spec.1 a ha
  · intro F hF a ha; simpa [β, dif_pos hF] using (hj F hF).choose_spec.2.1 a ha
  · intro F hF; simpa [β, dif_pos hF] using (hj F hF).choose_spec.2.2.1
  · intro F hF a ha b hb; simpa [β, dif_pos hF, faceFoot] using (hj F hF).choose_spec.2.2.2 a ha b hb
end CentreLemma
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter
open scoped RealInnerProductSpace Topology
set_option maxHeartbeats 5000000 in
lemma linearIndependent_three_orth
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (u₁ : ι₁ → V) (u₂ : ι₂ → V) (u₃ : ι₃ → V)
    (h₁ : LinearIndependent ℝ u₁)
    (h₂ : LinearIndependent ℝ u₂)
    (h₃ : LinearIndependent ℝ u₃)
    (h₁₂ : ∀ i j, ⟪u₁ i, u₂ j⟫ = 0)
    (h₁₃ : ∀ i j, ⟪u₁ i, u₃ j⟫ = 0)
    (h₂₃ : ∀ i j, ⟪u₂ i, u₃ j⟫ = 0) :
    LinearIndependent ℝ (Sum.elim u₁ (Sum.elim u₂ u₃)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let w₁ : V := ∑ i : ι₁, a (Sum.inl i) • u₁ i
  let w₂ : V := ∑ i : ι₂, a (Sum.inr (Sum.inl i)) • u₂ i
  let w₃ : V := ∑ i : ι₃, a (Sum.inr (Sum.inr i)) • u₃ i
  have hsum : w₁ + w₂ + w₃ = 0 := by
    have : ∑ x : ι₁ ⊕ ι₂ ⊕ ι₃, a x • Sum.elim u₁ (Sum.elim u₂ u₃) x = w₁ + (w₂ + w₃) := by
      simp [Fintype.sum_sum_type, w₁, w₂, w₃]
    rw [this] at ha
    simpa [add_assoc] using ha
  have hw₁₂ : ⟪w₁, w₂⟫ = 0 := by
    rw [sum_inner]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [real_inner_smul_left, inner_sum]
    have : ∑ j : ι₂, ⟪u₁ i, a (Sum.inr (Sum.inl j)) • u₂ j⟫ = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [real_inner_smul_right, h₁₂ i j, mul_zero]
    rw [this, mul_zero]
  have hw₁₃ : ⟪w₁, w₃⟫ = 0 := by
    rw [sum_inner]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [real_inner_smul_left, inner_sum]
    have : ∑ j : ι₃, ⟪u₁ i, a (Sum.inr (Sum.inr j)) • u₃ j⟫ = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [real_inner_smul_right, h₁₃ i j, mul_zero]
    rw [this, mul_zero]
  have hw₂₃ : ⟪w₂, w₃⟫ = 0 := by
    rw [sum_inner]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [real_inner_smul_left, inner_sum]
    have : ∑ j : ι₃, ⟪u₂ i, a (Sum.inr (Sum.inr j)) • u₃ j⟫ = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [real_inner_smul_right, h₂₃ i j, mul_zero]
    rw [this, mul_zero]
  have hnorm : ⟪w₁, w₁⟫ + ⟪w₂, w₂⟫ + ⟪w₃, w₃⟫ = 0 := by
    have h0 : ⟪w₁ + w₂ + w₃, w₁ + w₂ + w₃⟫ = 0 := by rw [hsum, inner_zero_left]
    simp only [inner_add_left, inner_add_right] at h0
    have hw₂₁ : ⟪w₂, w₁⟫ = 0 := by rw [real_inner_comm]; exact hw₁₂
    have hw₃₁ : ⟪w₃, w₁⟫ = 0 := by rw [real_inner_comm]; exact hw₁₃
    have hw₃₂ : ⟪w₃, w₂⟫ = 0 := by rw [real_inner_comm]; exact hw₂₃
    linarith
  have h1z : w₁ = 0 := norm_eq_zero.mp (by
    nlinarith [real_inner_self_eq_norm_sq w₁, real_inner_self_eq_norm_sq w₂,
               real_inner_self_eq_norm_sq w₃, norm_nonneg w₁, norm_nonneg w₂, norm_nonneg w₃])
  have h2z : w₂ = 0 := norm_eq_zero.mp (by
    nlinarith [real_inner_self_eq_norm_sq w₁, real_inner_self_eq_norm_sq w₂,
               real_inner_self_eq_norm_sq w₃, norm_nonneg w₁, norm_nonneg w₂, norm_nonneg w₃])
  have h3z : w₃ = 0 := norm_eq_zero.mp (by
    nlinarith [real_inner_self_eq_norm_sq w₁, real_inner_self_eq_norm_sq w₂,
               real_inner_self_eq_norm_sq w₃, norm_nonneg w₁, norm_nonneg w₂, norm_nonneg w₃])
  have ha₁ := (Fintype.linearIndependent_iff.mp h₁) (fun i => a (Sum.inl i)) h1z
  have ha₂ := (Fintype.linearIndependent_iff.mp h₂) (fun i => a (Sum.inr (Sum.inl i))) h2z
  have ha₃ := (Fintype.linearIndependent_iff.mp h₃) (fun i => a (Sum.inr (Sum.inr i))) h3z
  intro x
  rcases x with i | (i | i)
  · exact ha₁ i
  · exact ha₂ i
  · exact ha₃ i
set_option maxHeartbeats 5000000 in
lemma exists_gram_solution_tendsto_fintype
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] {u : ℕ → ι → V} {u₀ : ι → V}
    {y : ℕ → V} {y₀ : V} {α₀ : ι → ℝ}
    (hli : LinearIndependent ℝ u₀)
    (hu : ∀ q : ι, Tendsto (fun j => u j q) atTop (𝓝 (u₀ q)))
    (hy : Tendsto y atTop (𝓝 y₀))
    (hα₀ : ∀ p : ι, ⟪(∑ q : ι, α₀ q • u₀ q) - y₀, u₀ p⟫ = 0) :
    ∃ α : ℕ → ι → ℝ,
      Tendsto α atTop (𝓝 α₀) ∧
      ∀ᶠ j in atTop, ∀ p : ι, ⟪(∑ q : ι, α j q • u j q) - y j, u j p⟫ = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hli' : LinearIndependent ℝ (u₀ ∘ e.symm) :=
    hli.comp e.symm e.symm.injective
  have hu' : ∀ q : Fin (Fintype.card ι), Tendsto (fun j => u j (e.symm q)) atTop (𝓝 (u₀ (e.symm q))) :=
    fun q => hu (e.symm q)
  have hα₀' : ∀ p : Fin (Fintype.card ι),
      ⟪(∑ q : Fin (Fintype.card ι), α₀ (e.symm q) • u₀ (e.symm q)) - y₀, u₀ (e.symm p)⟫ = 0 := by
    intro p
    rw [Equiv.sum_comp e.symm (fun q => α₀ q • u₀ q)]
    exact hα₀ (e.symm p)
  obtain ⟨α', htend', hev'⟩ := exists_gram_solution_tendsto hli' hu' hy hα₀'
  refine ⟨fun j q => α' j (e q), ?_, ?_⟩
  · rw [tendsto_pi_nhds]
    intro q
    simpa [Equiv.symm_apply_apply] using (tendsto_pi_nhds.mp htend') (e q)
  · refine hev'.mono fun j hj p => ?_
    have hsum : ∑ q : ι, α' j (e q) • u j q = ∑ r : Fin (Fintype.card ι), α' j r • u j (e.symm r) :=
      (Equiv.sum_comp e.symm (fun q => α' j (e q) • u j q)).symm.trans (by simp)
    rw [hsum]
    simpa [Equiv.symm_apply_apply] using hj (e p)
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter
open scoped RealInnerProductSpace Topology
set_option maxHeartbeats 5000000 in
lemma linearIndependent_orth_family
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ι : κ → Type*} [∀ k, Fintype (ι k)]
    (u : ∀ k, ι k → V)
    (hli : ∀ k, LinearIndependent ℝ (u k))
    (horth : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ i₁ i₂, ⟪u k₁ i₁, u k₂ i₂⟫ = 0) :
    LinearIndependent ℝ (fun p : Sigma ι => u p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let w : κ → V := fun k => ∑ i : ι k, a ⟨k, i⟩ • u k i
  have hsum : ∑ k : κ, w k = 0 := by
    have : ∑ p : Sigma ι, a p • u p.1 p.2 = ∑ k : κ, w k := by
      simp [Fintype.sum_sigma, w]
    rw [← this]; exact ha
  have hww : ∀ k₁ k₂ : κ, k₁ ≠ k₂ → ⟪w k₁, w k₂⟫ = 0 := by
    intro k₁ k₂ hne
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i₁ _ => ?_
    rw [real_inner_smul_left, inner_sum]
    have : ∑ i₂ : ι k₂, ⟪u k₁ i₁, a ⟨k₂, i₂⟩ • u k₂ i₂⟫ = 0 :=
      Finset.sum_eq_zero fun i₂ _ => by
        rw [real_inner_smul_right, horth k₁ k₂ hne i₁ i₂, mul_zero]
    rw [this, mul_zero]
  have hnorm_sum : ∑ k : κ, ⟪w k, w k⟫ = 0 := by
    have h0 : ⟪∑ k₁ : κ, w k₁, ∑ k₂ : κ, w k₂⟫ = 0 := by rw [hsum, inner_zero_left]
    rw [sum_inner] at h0
    have heq : ∑ k₁ : κ, ⟪w k₁, ∑ k₂ : κ, w k₂⟫ = ∑ k₁ : κ, ⟪w k₁, w k₁⟫ := by
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₁)]
      have hrest : ∑ k₂ ∈ Finset.univ.erase k₁, ⟪w k₁, w k₂⟫ = 0 :=
        Finset.sum_eq_zero fun k₂ hk₂ => hww k₁ k₂ (Finset.ne_of_mem_erase hk₂).symm
      rw [hrest, add_zero]
    rw [← heq]; exact h0
  have hw_zero : ∀ k : κ, w k = 0 := by
    intro k
    have hnonneg : ∀ r ∈ (Finset.univ : Finset κ), 0 ≤ ⟪w r, w r⟫ := fun r _ =>
      real_inner_self_nonneg
    have h0 : ⟪w k, w k⟫ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hnorm_sum k (Finset.mem_univ k)
    exact inner_self_eq_zero.mp h0
  intro ⟨k, i⟩
  exact (Fintype.linearIndependent_iff.mp (hli k)) (fun r => a ⟨k, r⟩) (hw_zero k) i
set_option maxHeartbeats 5000000 in
lemma linearIndependent_sub_of_affineIndependent
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → V} (hf : AffineIndependent ℝ f) (p₀ : ι) :
    LinearIndependent ℝ (fun i : {i : ι // i ≠ p₀} => f i.val - f p₀) :=
  (affineIndependent_iff_linearIndependent_vsub ℝ f p₀).mp hf
set_option maxHeartbeats 5000000 in
lemma centre_lemma_nonterminal_face
    {d n ℓ : ℕ} (C : CellComb n ℓ) (hR : C.R.Nonempty)
    (F : Finset (Fin (n + 1))) (hF : C.IsAcceptable F)
    (lam : Fin (ℓ + 1) → ℝ)
    (hlam_pos : ∀ i ∈ C.R, 0 < lam i)
    (hlam_sum : ∑ i ∈ C.R, lam i = 1)
    (t : ℕ → ℝ) (ht_pos : ∀ j, 0 < t j) (ht_lim : Tendsto t atTop (𝓝 0))
    (v : ℕ → Fin (n + 1) → E d)
    (b : Fin (ℓ + 1) → E d)
    (c : Fin (n + 1) → E d)
    (u : Fin C.L.length → E d)
    (x_seq : ℕ → E d)
    (a_R o_bar : E d)
    (ha_R_def : a_R = ∑ i ∈ C.R, lam i • b i)
    (c_bar : Fin (ℓ + 1) → E d)
    (hc_bar_def : ∀ i ∈ C.R, c_bar i = ∑ x ∈ C.Γ i, ((C.Γ i).card : ℝ)⁻¹ • c x)
    (ho_bar_def : o_bar = ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • (a_R + ∑ idx : Fin C.L.length, u idx))
    (hv_cluster_lim : ∀ i ∈ C.R, ∀ x ∈ C.Γ i, Tendsto (fun j => v j x) atTop (𝓝 (b i)))
    (hv_diff_lim : ∀ i ∈ C.R, ∀ x ∈ C.Γ i, ∀ y ∈ C.Γ i,
      Tendsto (fun j => (t j)⁻¹ • (v j x - v j y)) atTop (𝓝 (c x - c y)))
    (hv_chain_lim : ∀ idx : Fin C.L.length, ∀ z ∈ C.L.get idx,
      Tendsto (fun j => v j z) atTop (𝓝 (u idx)))
    (hcentre_lim : ∀ (p_choice : ∀ i : {i : Fin (ℓ + 1) // i ∈ C.R}, Fin (n + 1)),
      (∀ i, p_choice i ∈ C.Γ i.val) →
      Tendsto (fun j => (t j)⁻¹ • (x_seq j - ∑ i : {i : Fin (ℓ + 1) // i ∈ C.R}, lam i.val • v j (p_choice i)))
        atTop (𝓝 ((∑ i : {i : Fin (ℓ + 1) // i ∈ C.R}, lam i.val • (c_bar i.val - c (p_choice i))) + (o_bar - a_R))))
    (hc_aff : ∀ i ∈ C.R, AffineIndependent ℝ (fun x : {x : Fin (n + 1) // x ∈ C.Γ i} => c x.val))
    (hb_aff : AffineIndependent ℝ (fun i : {i : Fin (ℓ + 1) // i ∈ C.R} => b i.val))
    (hu_aff : AffineIndependent ℝ (Option.elim' a_R u))
    (hcc_orth : ∀ i₁ ∈ C.R, ∀ i₂ ∈ C.R, i₁ ≠ i₂ →
      ∀ x₁ ∈ C.Γ i₁, ∀ y₁ ∈ C.Γ i₁, ∀ x₂ ∈ C.Γ i₂, ∀ y₂ ∈ C.Γ i₂,
        ⟪c x₁ - c y₁, c x₂ - c y₂⟫ = 0)
    (hcb_orth : ∀ i ∈ C.R, ∀ x ∈ C.Γ i, ∀ y ∈ C.Γ i,
      ∀ i₁ ∈ C.R, ∀ i₂ ∈ C.R, ⟪c x - c y, b i₁ - b i₂⟫ = 0)
    (hco_orth : ∀ i ∈ C.R, ∀ x ∈ C.Γ i, ∀ y ∈ C.Γ i,
      ∀ idx : Fin C.L.length, ⟪c x - c y, u idx - a_R⟫ = 0)
    (hbo_orth : ∀ i₁ ∈ C.R, ∀ i₂ ∈ C.R,
      ∀ idx : Fin C.L.length, ⟪b i₁ - b i₂, u idx - a_R⟫ = 0)
    (hc_foot : ∀ i ∈ C.R,
      ∃ α : Fin (n + 1) → ℝ,
        (∀ x ∈ C.Γ i ∩ F, 0 < α x) ∧
        (∀ x ∉ C.Γ i ∩ F, α x = 0) ∧
        (∑ x : Fin (n + 1), α x = 1) ∧
        ∀ x ∈ C.Γ i ∩ F, ∀ y ∈ C.Γ i ∩ F,
          ⟪(∑ z ∈ C.Γ i ∩ F, α z • c z) - c_bar i, c x - c y⟫ = 0)
    (ho_foot :
      let L_F := {idx : Fin C.L.length // (CellComb.firstIn (C.L.get idx) F).isSome}
      ∃ ξ : L_F → ℝ,
        (∀ idx : L_F, 0 < ξ idx) ∧
        ∀ idx₀ : L_F,
          ⟪(∑ idx : L_F, ξ idx • (u idx.val - a_R)) - (o_bar - a_R), u idx₀.val - a_R⟫ = 0)
    (hstep_orth_min : ∀ j, ∀ s ∈ C.allChainSteps,
      ∀ a₁ ∈ C.minSet Finset.univ, ∀ b₁ ∈ C.minSet Finset.univ,
        ⟪v j s.2 - v j s.1, v j a₁ - v j b₁⟫ = 0)
    (hstep_orth_step : ∀ j, ∀ s₁ ∈ C.allChainSteps, ∀ s₂ ∈ C.allChainSteps,
      s₁ ≠ s₂ → ⟪v j s₁.2 - v j s₁.1, v j s₂.2 - v j s₂.1⟫ = 0)
    (hx_in_min : ∀ j, ∃ μ : Fin (n + 1) → ℝ,
      (∀ a₁ ∉ C.minSet Finset.univ, μ a₁ = 0) ∧
      ∑ a₁ : Fin (n + 1), μ a₁ = 1 ∧
      x_seq j = ∑ a₁ : Fin (n + 1), μ a₁ • v j a₁) :
    ∀ᶠ j in atTop,
      ∃ (β : Fin (n + 1) → ℝ),
        (∀ x ∈ C.minSet F, 0 < β x) ∧
        (∀ x ∉ C.minSet F, β x = 0) ∧
        (∑ x : Fin (n + 1), β x = 1) ∧
        (∀ x ∈ F, ∀ y ∈ F, ⟪x_seq j - ∑ z : Fin (n + 1), β z • v j z, v j x - v j y⟫ = 0) := by
  classical
  let RSub := {i : Fin (ℓ + 1) // i ∈ C.R}
  let i₀ : RSub := ⟨hR.choose, hR.choose_spec⟩
  have hTi_ne : ∀ i : RSub, (C.Γ i.val ∩ F).Nonempty := fun i => by
    rw [Finset.inter_comm]; exact hF.2 i.val i.property
  let p_i : RSub → Fin (n + 1) := fun i => (hTi_ne i).choose
  have hp_mem_Ti : ∀ i : RSub, p_i i ∈ C.Γ i.val ∩ F := fun i => (hTi_ne i).choose_spec
  have hp_mem_Γ : ∀ i : RSub, p_i i ∈ C.Γ i.val := fun i => (Finset.mem_inter.mp (hp_mem_Ti i)).1
  have hp_mem_F : ∀ i : RSub, p_i i ∈ F := fun i => (Finset.mem_inter.mp (hp_mem_Ti i)).2
  let p_pt : ℕ → E d := fun j => ∑ i : RSub, lam i.val • v j (p_i i)
  have hlam_sum_sub : ∑ i : RSub, lam i.val = 1 := by
    change ∑ i ∈ C.R.attach, lam i.val = 1
    rw [Finset.sum_attach C.R lam]; exact hlam_sum
  let L_F := {idx : Fin C.L.length // (CellComb.firstIn (C.L.get idx) F).isSome}
  let z_γ : L_F → Fin (n + 1) := fun idx => (CellComb.firstIn (C.L.get idx.val) F).get idx.property
  have hz_mem_chain_F : ∀ idx : L_F, z_γ idx ∈ C.L.get idx.val ∧ z_γ idx ∈ F := fun idx =>
    CellComb.firstIn_some_mem (Option.some_get idx.property).symm
  have hz_mem_chain : ∀ idx : L_F, z_γ idx ∈ C.L.get idx.val := fun idx => (hz_mem_chain_F idx).1
  have hz_mem_F : ∀ idx : L_F, z_γ idx ∈ F := fun idx => (hz_mem_chain_F idx).2
  have hp_inj : Function.Injective p_i := by
    intro i₁ i₂ h
    by_contra hne
    have hdisj := C.Γ_disjoint i₁.val i₂.val (fun heq => hne (Subtype.ext heq))
    exact Finset.disjoint_left.mp hdisj (hp_mem_Γ i₁) (h ▸ hp_mem_Γ i₂)
  have hz_inj : Function.Injective z_γ := by
    intro idx₁ idx₂ h
    by_contra hne
    have hpw := List.pairwise_iff_get.mp C.L_disjoint_chains
    rcases lt_or_gt_of_ne (fun heq => hne (Subtype.ext heq)) with hlt | hgt
    · exact hpw idx₁.val idx₂.val hlt (hz_mem_chain idx₁) (h ▸ hz_mem_chain idx₂)
    · exact hpw idx₂.val idx₁.val hgt (hz_mem_chain idx₂) (h.symm ▸ hz_mem_chain idx₁)
  have hz_not_mem_Γ : ∀ (idx : L_F) (i : RSub), z_γ idx ∉ C.Γ i.val := fun idx i =>
    C.L_disjoint_Γ (C.L.get idx.val) (List.get_mem _ _) i.val (z_γ idx) (hz_mem_chain idx)
  let ι₁_blk : RSub → Type := fun i => {x : Fin (n + 1) // x ∈ C.Γ i.val ∩ F ∧ x ≠ p_i i}
  let ι₁ := Sigma ι₁_blk
  let ι₂ := {i : RSub // i ≠ i₀}
  let ι₃ := L_F
  let w₁ : ℕ → ι₁ → E d := fun j ⟨i, x, _⟩ => (t j)⁻¹ • (v j x - v j (p_i i))
  let w₁₀ : ι₁ → E d := fun ⟨i, x, _⟩ => c x - c (p_i i)
  let w₂ : ℕ → ι₂ → E d := fun j i => v j (p_i i.val) - v j (p_i i₀)
  let w₂₀ : ι₂ → E d := fun i => b i.val.val - b i₀.val
  let w₃ : ℕ → ι₃ → E d := fun j idx => v j (z_γ idx) - p_pt j
  let w₃₀ : ι₃ → E d := fun idx => u idx.val - a_R
  let w : ℕ → ι₁ ⊕ ι₂ ⊕ ι₃ → E d := fun j => Sum.elim (w₁ j) (Sum.elim (w₂ j) (w₃ j))
  let w₀ : ι₁ ⊕ ι₂ ⊕ ι₃ → E d := Sum.elim w₁₀ (Sum.elim w₂₀ w₃₀)
  have hc_bar_sub : ∀ i : RSub,
      c_bar i.val - c (p_i i) =
        ∑ x ∈ C.Γ i.val, ((C.Γ i.val).card : ℝ)⁻¹ • (c x - c (p_i i)) := by
    intro i
    have hcard_pos : 0 < (C.Γ i.val).card := Finset.card_pos.mpr ⟨p_i i, hp_mem_Γ i⟩
    have hsum_inv : ∑ _x ∈ C.Γ i.val, ((C.Γ i.val).card : ℝ)⁻¹ = 1 := by
      simp [Finset.sum_const, nsmul_eq_mul, hcard_pos.ne']
    rw [hc_bar_def i.val i.property]
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_inv, one_smul]
  have ho_bar_sub :
      o_bar - a_R = ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx : Fin C.L.length, (u idx - a_R) := by
    rw [ho_bar_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hpos : ((C.L.length + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [smul_add, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ]
    have hcoef : ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • a_R +
        (((C.L.length + 1 : ℕ) : ℝ)⁻¹ * (C.L.length : ℝ)) • a_R = a_R := by
      rw [← add_smul]
      have : ((C.L.length + 1 : ℕ) : ℝ)⁻¹ + ((C.L.length + 1 : ℕ) : ℝ)⁻¹ * (C.L.length : ℝ) = 1 := by
        push_cast; field_simp; ring
      rw [this, one_smul]
    calc ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • a_R + ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx, u idx - a_R
        = ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • a_R + ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx, u idx -
            (((C.L.length + 1 : ℕ) : ℝ)⁻¹ • a_R + (((C.L.length + 1 : ℕ) : ℝ)⁻¹ * (C.L.length : ℝ)) • a_R) := by
              rw [hcoef]
      _ = ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx, u idx - ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • ((C.L.length : ℝ) • a_R) := by
            rw [smul_smul]; abel
  have hli₁ : LinearIndependent ℝ w₁₀ := by
    refine linearIndependent_orth_family (fun i (x : ι₁_blk i) => c x.val - c (p_i i)) ?_ ?_
    · intro i
      have hsub := linearIndependent_sub_of_affineIndependent (hc_aff i.val i.property)
        ⟨p_i i, hp_mem_Γ i⟩
      exact hsub.comp
        (fun x : ι₁_blk i => ⟨⟨x.val, (Finset.mem_inter.mp x.property.1).1⟩,
          fun h => x.property.2 (congrArg Subtype.val h)⟩)
        (fun x y hxy => Subtype.ext (congrArg (fun z => z.val.val) hxy))
    · intro i₁ i₂ hne x₁ x₂
      exact hcc_orth i₁.val i₁.property i₂.val i₂.property (fun h => hne (Subtype.ext h))
        x₁.val (Finset.mem_inter.mp x₁.property.1).1 (p_i i₁) (hp_mem_Γ i₁)
        x₂.val (Finset.mem_inter.mp x₂.property.1).1 (p_i i₂) (hp_mem_Γ i₂)
  have hli₂ : LinearIndependent ℝ w₂₀ :=
    linearIndependent_sub_of_affineIndependent hb_aff i₀
  have hli₃ : LinearIndependent ℝ w₃₀ := by
    have hsub := linearIndependent_sub_of_affineIndependent hu_aff none
    exact hsub.comp (fun idx : ι₃ => ⟨some idx.val, Option.some_ne_none _⟩)
      (fun a b hab => Subtype.ext (Option.some.inj (congrArg Subtype.val hab)))
  have hli_w₀ : LinearIndependent ℝ w₀ :=
    linearIndependent_three_orth w₁₀ w₂₀ w₃₀ hli₁ hli₂ hli₃
      (fun ⟨i, x, hx⟩ i₂ =>
        hcb_orth i.val i.property x (Finset.mem_inter.mp hx.1).1 (p_i i) (hp_mem_Γ i)
          i₂.val.val i₂.val.property i₀.val i₀.property)
      (fun ⟨i, x, hx⟩ idx =>
        hco_orth i.val i.property x (Finset.mem_inter.mp hx.1).1 (p_i i) (hp_mem_Γ i) idx.val)
      (fun i₂ idx =>
        hbo_orth i₂.val.val i₂.val.property i₀.val i₀.property idx.val)
  have hp_lim : Tendsto p_pt atTop (𝓝 a_R) := by
    rw [ha_R_def]
    have hsum_eq : ∑ i ∈ C.R, lam i • b i = ∑ i : RSub, lam i.val • b i.val := by
      change ∑ i ∈ C.R, lam i • b i = ∑ i ∈ C.R.attach, lam i.val • b i.val
      exact (Finset.sum_attach C.R (fun i => lam i • b i)).symm
    rw [hsum_eq]
    exact tendsto_finsetSum _ fun i _ =>
      (hv_cluster_lim i.val i.property (p_i i) (hp_mem_Γ i)).const_smul (lam i.val)
  have hw_lim : ∀ q : ι₁ ⊕ ι₂ ⊕ ι₃, Tendsto (fun j => w j q) atTop (𝓝 (w₀ q)) := by
    rintro (⟨i, x, hx⟩ | (i₂ | idx))
    · exact hv_diff_lim i.val i.property x (Finset.mem_inter.mp hx.1).1 (p_i i) (hp_mem_Γ i)
    · exact (hv_cluster_lim i₂.val.val i₂.val.property (p_i i₂.val) (hp_mem_Γ i₂.val)).sub
        (hv_cluster_lim i₀.val i₀.property (p_i i₀) (hp_mem_Γ i₀))
    · exact (hv_chain_lim idx.val (z_γ idx) (hz_mem_chain idx)).sub hp_lim
  let y_seq : ℕ → E d := fun j => (t j)⁻¹ • (x_seq j - p_pt j)
  let y₀ : E d :=
    (∑ i : RSub, lam i.val • (c_bar i.val - c (p_i i))) + (o_bar - a_R)
  have hy_lim : Tendsto y_seq atTop (𝓝 y₀) := hcentre_lim p_i hp_mem_Γ
  choose α_c hα_c_pos hα_c_zero hα_c_sum hα_c_orth using fun i : RSub => hc_foot i.val i.property
  obtain ⟨ξ, hξ_pos, hξ_orth⟩ := ho_foot
  let α₀ : ι₁ ⊕ ι₂ ⊕ ι₃ → ℝ :=
    Sum.elim
      (fun ⟨i, x, _⟩ => lam i.val * α_c i x)
      (Sum.elim (fun _ => 0) ξ)
  have hci_res_sub : ∀ i : RSub,
      (∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c_bar i.val =
        (∑ x ∈ C.Γ i.val ∩ F, α_c i x • (c x - c (p_i i))) -
        (∑ x ∈ C.Γ i.val, ((C.Γ i.val).card : ℝ)⁻¹ • (c x - c (p_i i))) := by
    intro i
    have hs1 : ∑ x ∈ C.Γ i.val ∩ F, α_c i x = 1 := by
      rw [← hα_c_sum i]
      exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hα_c_zero i x hx
    have h1 : ∑ x ∈ C.Γ i.val ∩ F, α_c i x • (c x - c (p_i i)) =
        (∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c (p_i i) := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hs1, one_smul]
    rw [h1, ← hc_bar_sub i]; abel
  have hα₀_normal : ∀ q : ι₁ ⊕ ι₂ ⊕ ι₃,
      ⟪(∑ r : ι₁ ⊕ ι₂ ⊕ ι₃, α₀ r • w₀ r) - y₀, w₀ q⟫ = 0 := by
    have hres_eq : (∑ r : ι₁ ⊕ ι₂ ⊕ ι₃, α₀ r • w₀ r) - y₀ =
        (∑ i : RSub, lam i.val • ((∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c_bar i.val)) +
        ((∑ idx : ι₃, ξ idx • (u idx.val - a_R)) - (o_bar - a_R)) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [α₀, w₀, Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, zero_add]
      have h1 : ∑ p : ι₁, (lam p.1.val * α_c p.1 p.2.val) • w₁₀ p =
          ∑ i : RSub, lam i.val • ((∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c (p_i i)) := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hblk : ∑ x : ι₁_blk i, α_c i x.val • (c x.val - c (p_i i)) =
            (∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c (p_i i) := by
          have hs1 : ∑ x ∈ C.Γ i.val ∩ F, α_c i x = 1 := by
            rw [← hα_c_sum i]
            exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hα_c_zero i x hx
          have hs2 : ∑ x ∈ C.Γ i.val ∩ F, α_c i x • (c x - c (p_i i)) =
              ∑ x : ι₁_blk i, α_c i x.val • (c x.val - c (p_i i)) := by
            rw [← Finset.sum_erase_add (C.Γ i.val ∩ F) _ (hp_mem_Ti i), sub_self, smul_zero, add_zero]
            refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => congrArg Subtype.val h)
              (fun ⟨x, hxm, hxne⟩ _ => ⟨x, Finset.mem_erase.mpr ⟨hxne, hxm⟩, rfl⟩)
              (fun _ _ => rfl)
          rw [← hs2]
          simp_rw [smul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hs1, one_smul]
        rw [← hblk, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => by rw [mul_smul]
      rw [h1]
      dsimp only [y₀]
      have hsub : (∑ i : RSub, lam i.val • ((∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c (p_i i))) -
          (∑ i : RSub, lam i.val • (c_bar i.val - c (p_i i))) =
          ∑ i : RSub, lam i.val • ((∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c_bar i.val) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← smul_sub]; congr 1; abel
      calc (∑ i : RSub, lam i.val • ((∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c (p_i i))) +
            ∑ idx : ι₃, ξ idx • w₃₀ idx -
            ((∑ i : RSub, lam i.val • (c_bar i.val - c (p_i i))) + (o_bar - a_R))
          = ((∑ i : RSub, lam i.val • ((∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c (p_i i))) -
              (∑ i : RSub, lam i.val • (c_bar i.val - c (p_i i)))) +
            ((∑ idx : ι₃, ξ idx • (u idx.val - a_R)) - (o_bar - a_R)) := by abel
        _ = _ := by rw [hsub]
    rw [hres_eq]
    have hc_res_orth_c : ∀ i₁ i₂ : RSub, i₁ ≠ i₂ → ∀ x ∈ C.Γ i₁.val, ∀ y ∈ C.Γ i₁.val,
        ⟪(∑ z ∈ C.Γ i₂.val ∩ F, α_c i₂ z • c z) - c_bar i₂.val, c x - c y⟫ = 0 := by
      intro i₁ i₂ hne x hx y hy
      rw [hci_res_sub i₂, inner_sub_left]
      have h1 : ⟪∑ z ∈ C.Γ i₂.val ∩ F, α_c i₂ z • (c z - c (p_i i₂)), c x - c y⟫ = 0 := by
        rw [sum_inner]; refine Finset.sum_eq_zero fun z hz => ?_
        rw [real_inner_smul_left,
          hcc_orth i₂.val i₂.property i₁.val i₁.property (fun h => hne (Subtype.ext h.symm))
            z (Finset.mem_inter.mp hz).1 (p_i i₂) (hp_mem_Γ i₂) x hx y hy, mul_zero]
      have h2 : ⟪∑ z ∈ C.Γ i₂.val, ((C.Γ i₂.val).card : ℝ)⁻¹ • (c z - c (p_i i₂)), c x - c y⟫ = 0 := by
        rw [sum_inner]; refine Finset.sum_eq_zero fun z hz => ?_
        rw [real_inner_smul_left,
          hcc_orth i₂.val i₂.property i₁.val i₁.property (fun h => hne (Subtype.ext h.symm))
            z hz (p_i i₂) (hp_mem_Γ i₂) x hx y hy, mul_zero]
      rw [h1, h2, sub_self]
    have ho_res_orth_c : ∀ i : RSub, ∀ x ∈ C.Γ i.val, ∀ y ∈ C.Γ i.val,
        ⟪(∑ idx' : ι₃, ξ idx' • (u idx'.val - a_R)) - (o_bar - a_R), c x - c y⟫ = 0 := by
      intro i x hx y hy
      rw [ho_bar_sub, inner_sub_left]
      have h1 : ⟪∑ idx' : ι₃, ξ idx' • (u idx'.val - a_R), c x - c y⟫ = 0 := by
        rw [sum_inner]; refine Finset.sum_eq_zero fun idx' _ => ?_
        rw [real_inner_smul_left, real_inner_comm, hco_orth i.val i.property x hx y hy idx'.val, mul_zero]
      have h2 : ⟪((C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx' : Fin C.L.length, (u idx' - a_R), c x - c y⟫ = 0 := by
        rw [real_inner_smul_left, sum_inner]
        have : ∑ idx' : Fin C.L.length, ⟪u idx' - a_R, c x - c y⟫ = 0 :=
          Finset.sum_eq_zero fun idx' _ => by
            rw [real_inner_comm, hco_orth i.val i.property x hx y hy idx']
        rw [this, mul_zero]
      rw [h1, h2, sub_self]
    rintro (⟨i, x, hx⟩ | (i₂ | idx))
    · change ⟪∑ i' : RSub, lam i'.val • ((∑ z ∈ C.Γ i'.val ∩ F, α_c i' z • c z) - c_bar i'.val) +
          ((∑ idx' : ι₃, ξ idx' • (u idx'.val - a_R)) - (o_bar - a_R)), c x - c (p_i i)⟫ = 0
      rw [inner_add_left, ho_res_orth_c i x (Finset.mem_inter.mp hx.1).1 (p_i i) (hp_mem_Γ i), add_zero, sum_inner]
      refine Finset.sum_eq_zero fun i' _ => ?_
      rw [real_inner_smul_left]
      by_cases hi : i' = i
      · subst hi; rw [hα_c_orth i' x hx.1 (p_i i') (hp_mem_Ti i'), mul_zero]
      · rw [hc_res_orth_c i i' (Ne.symm hi) x (Finset.mem_inter.mp hx.1).1 (p_i i) (hp_mem_Γ i), mul_zero]
    · change ⟪∑ i' : RSub, lam i'.val • ((∑ z ∈ C.Γ i'.val ∩ F, α_c i' z • c z) - c_bar i'.val) +
          ((∑ idx' : ι₃, ξ idx' • (u idx'.val - a_R)) - (o_bar - a_R)), w₂₀ i₂⟫ = 0
      rw [inner_add_left]
      have h1 : ⟪∑ i' : RSub, lam i'.val • ((∑ z ∈ C.Γ i'.val ∩ F, α_c i' z • c z) - c_bar i'.val), w₂₀ i₂⟫ = 0 := by
        rw [sum_inner]; refine Finset.sum_eq_zero fun i' _ => ?_
        rw [real_inner_smul_left, hci_res_sub i', inner_sub_left]
        have ha1 : ⟪∑ z ∈ C.Γ i'.val ∩ F, α_c i' z • (c z - c (p_i i')), w₂₀ i₂⟫ = 0 := by
          rw [sum_inner]; refine Finset.sum_eq_zero fun z hz => ?_
          rw [real_inner_smul_left,
            hcb_orth i'.val i'.property z (Finset.mem_inter.mp hz).1 (p_i i') (hp_mem_Γ i')
              i₂.val.val i₂.val.property i₀.val i₀.property, mul_zero]
        have ha2 : ⟪∑ z ∈ C.Γ i'.val, ((C.Γ i'.val).card : ℝ)⁻¹ • (c z - c (p_i i')), w₂₀ i₂⟫ = 0 := by
          rw [sum_inner]; refine Finset.sum_eq_zero fun z hz => ?_
          rw [real_inner_smul_left,
            hcb_orth i'.val i'.property z hz (p_i i') (hp_mem_Γ i')
              i₂.val.val i₂.val.property i₀.val i₀.property, mul_zero]
        rw [ha1, ha2, sub_self, mul_zero]
      have h2 : ⟪(∑ idx' : ι₃, ξ idx' • (u idx'.val - a_R)) - (o_bar - a_R), w₂₀ i₂⟫ = 0 := by
        rw [ho_bar_sub, inner_sub_left]
        have hb1 : ⟪∑ idx' : ι₃, ξ idx' • (u idx'.val - a_R), w₂₀ i₂⟫ = 0 := by
          rw [sum_inner]; refine Finset.sum_eq_zero fun idx' _ => ?_
          rw [real_inner_smul_left, real_inner_comm,
            hbo_orth i₂.val.val i₂.val.property i₀.val i₀.property idx'.val, mul_zero]
        have hb2 : ⟪((C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx' : Fin C.L.length, (u idx' - a_R), w₂₀ i₂⟫ = 0 := by
          rw [real_inner_smul_left, sum_inner]
          have : ∑ idx' : Fin C.L.length, ⟪u idx' - a_R, w₂₀ i₂⟫ = 0 :=
            Finset.sum_eq_zero fun idx' _ => by
              rw [real_inner_comm, hbo_orth i₂.val.val i₂.val.property i₀.val i₀.property idx']
          rw [this, mul_zero]
        rw [hb1, hb2, sub_self]
      rw [h1, h2, add_zero]
    · change ⟪∑ i' : RSub, lam i'.val • ((∑ z ∈ C.Γ i'.val ∩ F, α_c i' z • c z) - c_bar i'.val) +
          ((∑ idx' : ι₃, ξ idx' • (u idx'.val - a_R)) - (o_bar - a_R)), u idx.val - a_R⟫ = 0
      rw [inner_add_left, hξ_orth idx, add_zero, sum_inner]
      refine Finset.sum_eq_zero fun i' _ => ?_
      rw [real_inner_smul_left, hci_res_sub i', inner_sub_left]
      have hc1 : ⟪∑ z ∈ C.Γ i'.val ∩ F, α_c i' z • (c z - c (p_i i')), u idx.val - a_R⟫ = 0 := by
        rw [sum_inner]; refine Finset.sum_eq_zero fun z hz => ?_
        rw [real_inner_smul_left,
          hco_orth i'.val i'.property z (Finset.mem_inter.mp hz).1 (p_i i') (hp_mem_Γ i') idx.val, mul_zero]
      have hc2 : ⟪∑ z ∈ C.Γ i'.val, ((C.Γ i'.val).card : ℝ)⁻¹ • (c z - c (p_i i')), u idx.val - a_R⟫ = 0 := by
        rw [sum_inner]; refine Finset.sum_eq_zero fun z hz => ?_
        rw [real_inner_smul_left,
          hco_orth i'.val i'.property z hz (p_i i') (hp_mem_Γ i') idx.val, mul_zero]
      rw [hc1, hc2, sub_self, mul_zero]
  obtain ⟨α, hα_lim, hev_gram⟩ := exists_gram_solution_tendsto_fintype hli_w₀ hw_lim hy_lim hα₀_normal
  have hα_lim_coord : ∀ q : ι₁ ⊕ ι₂ ⊕ ι₃, Tendsto (fun j => α j q) atTop (𝓝 (α₀ q)) :=
    fun q => (tendsto_pi_nhds.mp hα_lim) q
  have hev_w1_pos : ∀ᶠ j in atTop, ∀ p : ι₁, 0 < α j (Sum.inl p) := by
    rw [Filter.eventually_all]; intro ⟨i, x, hx⟩
    have hpos : 0 < lam i.val * α_c i x := mul_pos (hlam_pos i.val i.property) (hα_c_pos i x hx.1)
    exact (hα_lim_coord (Sum.inl ⟨i, x, hx⟩)).eventually (Ioi_mem_nhds hpos)
  have hev_w3_pos : ∀ᶠ j in atTop, ∀ idx : ι₃, 0 < α j (Sum.inr (Sum.inr idx)) := by
    rw [Filter.eventually_all]; intro idx
    exact (hα_lim_coord (Sum.inr (Sum.inr idx))).eventually (Ioi_mem_nhds (hξ_pos idx))
  let β_pi : ℕ → RSub → ℝ := fun j i =>
    lam i.val -
      (∑ x : ι₁_blk i, α j (Sum.inl ⟨i, x⟩)) +
      (if h : i ≠ i₀ then t j * α j (Sum.inr (Sum.inl ⟨i, h⟩))
       else -(t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)))) -
      t j * lam i.val * ∑ idx : ι₃, α j (Sum.inr (Sum.inr idx))
  have hβ_pi_lim : ∀ i : RSub, Tendsto (fun j => β_pi j i) atTop (𝓝 (lam i.val * α_c i (p_i i))) := by
    intro i
    have hsum1_lim : Tendsto (fun j => ∑ x : ι₁_blk i, α j (Sum.inl ⟨i, x⟩))
        atTop (𝓝 (∑ x : ι₁_blk i, lam i.val * α_c i x.val)) :=
      tendsto_finsetSum _ fun x _ => hα_lim_coord (Sum.inl ⟨i, x⟩)
    have hmid_lim : Tendsto (fun j =>
        if h : i ≠ i₀ then t j * α j (Sum.inr (Sum.inl ⟨i, h⟩))
        else -(t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)))) atTop (𝓝 0) := by
      split_ifs with h
      · simpa using ht_lim.mul (hα_lim_coord (Sum.inr (Sum.inl ⟨i, h⟩)))
      · have hs : Tendsto (fun j => ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)))
            atTop (𝓝 (∑ _i₂ : ι₂, (0 : ℝ))) :=
          tendsto_finsetSum _ fun i₂ _ => hα_lim_coord (Sum.inr (Sum.inl i₂))
        simpa using (ht_lim.mul hs).neg
    have hsum3_lim : Tendsto (fun j => t j * lam i.val * ∑ idx : ι₃, α j (Sum.inr (Sum.inr idx)))
        atTop (𝓝 0) := by
      have hs : Tendsto (fun j => ∑ idx : ι₃, α j (Sum.inr (Sum.inr idx)))
          atTop (𝓝 (∑ idx : ι₃, ξ idx)) :=
        tendsto_finsetSum _ fun idx _ => hα_lim_coord (Sum.inr (Sum.inr idx))
      simpa using (ht_lim.mul_const (lam i.val)).mul hs
    have hval : lam i.val - ∑ x : ι₁_blk i, lam i.val * α_c i x.val + 0 - 0 =
        lam i.val * α_c i (p_i i) := by
      rw [← Finset.mul_sum]
      have hs1 : ∑ x ∈ C.Γ i.val ∩ F, α_c i x = 1 := by
        rw [← hα_c_sum i]
        exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hα_c_zero i x hx
      have hs2 : ∑ x : ι₁_blk i, α_c i x.val + α_c i (p_i i) = 1 := by
        rw [← hs1, ← Finset.sum_erase_add (C.Γ i.val ∩ F) _ (hp_mem_Ti i)]
        congr 1
        refine Finset.sum_bij (fun (x : ι₁_blk i) _ => x.val)
          (fun x _ => Finset.mem_erase.mpr ⟨x.property.2, x.property.1⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      have hsum_eq : ∑ x : ι₁_blk i, α_c i x.val = 1 - α_c i (p_i i) := by linarith
      rw [hsum_eq]; ring
    rw [← hval]
    exact ((tendsto_const_nhds.sub hsum1_lim).add hmid_lim).sub hsum3_lim
  have hev_pi_pos : ∀ᶠ j in atTop, ∀ i : RSub, 0 < β_pi j i := by
    rw [Filter.eventually_all]; intro i
    have hpos : 0 < lam i.val * α_c i (p_i i) :=
      mul_pos (hlam_pos i.val i.property) (hα_c_pos i (p_i i) (hp_mem_Ti i))
    exact (hβ_pi_lim i).eventually (Ioi_mem_nhds hpos)
  refine ((hev_gram.and hev_w1_pos).and (hev_w3_pos.and hev_pi_pos)).mono ?_
  intro j ⟨⟨hgram, hw1_pos⟩, ⟨hw3_pos, hpi_pos⟩⟩
  let β : Fin (n + 1) → ℝ := fun z =>
    if h1 : ∃ i : RSub, z = p_i i then
      β_pi j h1.choose
    else if h2 : ∃ p : ι₁, z = p.2.val then
      α j (Sum.inl h2.choose)
    else if h3 : ∃ idx : ι₃, z = z_γ idx then
      t j * α j (Sum.inr (Sum.inr h3.choose))
    else 0
  have hβ_pi_eq : ∀ i : RSub, β (p_i i) = β_pi j i := by
    intro i
    have h1 : ∃ i' : RSub, p_i i = p_i i' := ⟨i, rfl⟩
    simp only [β, dif_pos h1]
    have : h1.choose = i := hp_inj h1.choose_spec.symm
    rw [this]
  have hβ_w1_eq : ∀ p : ι₁, β p.2.val = α j (Sum.inl p) := by
    intro ⟨i, x, hx⟩
    have hnot1 : ¬ ∃ i' : RSub, x = p_i i' := by
      rintro ⟨i', rfl⟩
      by_cases hi : i' = i
      · subst hi; exact hx.2 rfl
      · exact Finset.disjoint_left.mp (C.Γ_disjoint i.val i'.val
          (fun heq => hi (Subtype.ext heq.symm))) (Finset.mem_inter.mp hx.1).1 (hp_mem_Γ i')
    have h2 : ∃ p' : ι₁, x = p'.2.val := ⟨⟨i, x, hx⟩, rfl⟩
    simp only [β, dif_neg hnot1, dif_pos h2]
    have heq_p : h2.choose = ⟨i, x, hx⟩ := by
      have hv : h2.choose.2.val = x := h2.choose_spec.symm
      cases hq : h2.choose with
      | mk i' y' =>
        rw [hq] at hv
        dsimp at hv
        have hi : i' = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (C.Γ_disjoint i'.val i.val
            (fun heq => hne (Subtype.ext heq))) (Finset.mem_inter.mp y'.property.1).1
            (hv ▸ (Finset.mem_inter.mp hx.1).1)
        subst hi
        exact congrArg (Sigma.mk i') (Subtype.ext hv)
    rw [heq_p]
  have hβ_z_eq : ∀ idx : ι₃, β (z_γ idx) = t j * α j (Sum.inr (Sum.inr idx)) := by
    intro idx
    have hnot1 : ¬ ∃ i' : RSub, z_γ idx = p_i i' := by
      rintro ⟨i', heq⟩
      exact hz_not_mem_Γ idx i' (heq ▸ hp_mem_Γ i')
    have hnot2 : ¬ ∃ p' : ι₁, z_γ idx = p'.2.val := by
      rintro ⟨⟨i', x', hx'⟩, heq⟩
      exact hz_not_mem_Γ idx i' (heq ▸ (Finset.mem_inter.mp hx'.1).1)
    have h3 : ∃ idx' : ι₃, z_γ idx = z_γ idx' := ⟨idx, rfl⟩
    simp only [β, dif_neg hnot1, dif_neg hnot2, dif_pos h3]
    have : h3.choose = idx := hz_inj h3.choose_spec.symm
    rw [this]
  have hmem_minSet_iff : ∀ z : Fin (n + 1),
      z ∈ C.minSet F ↔
        (∃ i : RSub, z = p_i i) ∨ (∃ p : ι₁, z = p.2.val) ∨ (∃ idx : ι₃, z = z_γ idx) := by
    intro z
    rw [CellComb.mem_minSet_iff]
    constructor
    · rintro (⟨hzF, i, hi, hzΓ⟩ | ⟨γ, hγL, hfirst⟩)
      · let i' : RSub := ⟨i, hi⟩
        by_cases hzp : z = p_i i'
        · exact Or.inl ⟨i', hzp⟩
        · exact Or.inr (Or.inl ⟨⟨i', z, Finset.mem_inter.mpr ⟨hzΓ, hzF⟩, hzp⟩, rfl⟩)
      · obtain ⟨idx, hidx⟩ := List.get_of_mem hγL
        subst hidx
        have his : (CellComb.firstIn (C.L.get idx) F).isSome := by rw [hfirst]; rfl
        exact Or.inr (Or.inr ⟨⟨idx, his⟩, (Option.get_of_eq_some his hfirst).symm⟩)
    · rintro (⟨i, rfl⟩ | ⟨⟨i, x, hx⟩, rfl⟩ | ⟨idx, rfl⟩)
      · exact Or.inl ⟨hp_mem_F i, i.val, i.property, hp_mem_Γ i⟩
      · exact Or.inl ⟨(Finset.mem_inter.mp hx.1).2, i.val, i.property, (Finset.mem_inter.mp hx.1).1⟩
      · exact Or.inr ⟨C.L.get idx.val, List.get_mem _ _, (Option.some_get idx.property).symm⟩
  have hβ_pos : ∀ z ∈ C.minSet F, 0 < β z := by
    intro z hz
    rcases (hmem_minSet_iff z).mp hz with ⟨i, rfl⟩ | ⟨p, rfl⟩ | ⟨idx, rfl⟩
    · rw [hβ_pi_eq i]; exact hpi_pos i
    · rw [hβ_w1_eq p]; exact hw1_pos p
    · rw [hβ_z_eq idx]; exact mul_pos (ht_pos j) (hw3_pos idx)
  have hβ_zero : ∀ z ∉ C.minSet F, β z = 0 := by
    intro z hz
    have hnot1 : ¬ ∃ i : RSub, z = p_i i := fun h => hz ((hmem_minSet_iff z).mpr (Or.inl h))
    have hnot2 : ¬ ∃ p : ι₁, z = p.2.val := fun h => hz ((hmem_minSet_iff z).mpr (Or.inr (Or.inl h)))
    have hnot3 : ¬ ∃ idx : ι₃, z = z_γ idx := fun h => hz ((hmem_minSet_iff z).mpr (Or.inr (Or.inr h)))
    simp only [β, dif_neg hnot1, dif_neg hnot2, dif_neg hnot3]
  let S₁ : Finset (Fin (n + 1)) := Finset.univ.image p_i
  let S₂ : Finset (Fin (n + 1)) := Finset.univ.image (fun p : ι₁ => p.2.val)
  let S₃ : Finset (Fin (n + 1)) := Finset.univ.image z_γ
  have hS_eq : C.minSet F = S₁ ∪ S₂ ∪ S₃ := by
    ext z; rw [hmem_minSet_iff]
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]
    tauto
  have hD12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and] at hz1 hz2
    obtain ⟨i₁, rfl⟩ := hz1; obtain ⟨⟨i₂, x₂, hx₂⟩, heq⟩ := hz2
    dsimp at heq
    by_cases hi : i₁ = i₂
    · subst hi; exact hx₂.2 heq
    · exact Finset.disjoint_left.mp (C.Γ_disjoint i₁.val i₂.val
        (fun h => hi (Subtype.ext h))) (hp_mem_Γ i₁) (heq ▸ (Finset.mem_inter.mp hx₂.1).1)
  have hD13 : Disjoint S₁ S₃ := by
    rw [Finset.disjoint_left]; intro z hz1 hz3
    simp only [S₁, S₃, Finset.mem_image, Finset.mem_univ, true_and] at hz1 hz3
    obtain ⟨i₁, rfl⟩ := hz1; obtain ⟨idx, heq⟩ := hz3
    exact hz_not_mem_Γ idx i₁ (heq ▸ hp_mem_Γ i₁)
  have hD23 : Disjoint S₂ S₃ := by
    rw [Finset.disjoint_left]; intro z hz2 hz3
    simp only [S₂, S₃, Finset.mem_image, Finset.mem_univ, true_and] at hz2 hz3
    obtain ⟨⟨i₂, x₂, hx₂⟩, rfl⟩ := hz2; obtain ⟨idx, heq⟩ := hz3
    exact hz_not_mem_Γ idx i₂ (heq ▸ (Finset.mem_inter.mp hx₂.1).1)
  have hw1_inj : Function.Injective (fun p : ι₁ => p.2.val) := by
    rintro ⟨i₁, x₁, hx₁⟩ ⟨i₂, x₂, hx₂⟩ heq
    dsimp at heq
    have hi : i₁ = i₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (C.Γ_disjoint i₁.val i₂.val
        (fun h => hne (Subtype.ext h))) (Finset.mem_inter.mp hx₁.1).1
        (heq ▸ (Finset.mem_inter.mp hx₂.1).1)
    subst hi; subst heq; rfl
  have hsum_finset : ∀ (f : Fin (n + 1) → E d),
      (∀ z ∉ C.minSet F, β z = 0) →
      ∑ z : Fin (n + 1), β z • f z =
        (∑ i : RSub, β_pi j i • f (p_i i)) +
        (∑ p : ι₁, α j (Sum.inl p) • f p.2.val) +
        (∑ idx : ι₃, (t j * α j (Sum.inr (Sum.inr idx))) • f (z_γ idx)) := by
    intro f hzero
    calc ∑ z : Fin (n + 1), β z • f z
        = ∑ z ∈ C.minSet F, β z • f z :=
            (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by rw [hzero z hz, zero_smul]).symm
      _ = ∑ z ∈ S₁, β z • f z + ∑ z ∈ S₂, β z • f z + ∑ z ∈ S₃, β z • f z := by
            rw [hS_eq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hD13, hD23⟩),
              Finset.sum_union hD12]
      _ = (∑ i : RSub, β_pi j i • f (p_i i)) +
          (∑ p : ι₁, α j (Sum.inl p) • f p.2.val) +
          (∑ idx : ι₃, (t j * α j (Sum.inr (Sum.inr idx))) • f (z_γ idx)) := by
            congr 1
            · congr 1
              · rw [Finset.sum_image (fun a _ b _ h => hp_inj h)]
                exact Finset.sum_congr rfl fun i _ => by rw [hβ_pi_eq i]
              · rw [Finset.sum_image (fun a _ b _ h => hw1_inj h)]
                exact Finset.sum_congr rfl fun p _ => by rw [hβ_w1_eq p]
            · rw [Finset.sum_image (fun a _ b _ h => hz_inj h)]
              exact Finset.sum_congr rfl fun idx _ => by rw [hβ_z_eq idx]
  have hβ_sum_one : ∑ z : Fin (n + 1), β z = 1 := by
    have hmid_sum : ∑ i : RSub,
        (if h : i ≠ i₀ then t j * α j (Sum.inr (Sum.inl ⟨i, h⟩))
         else -(t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)))) = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      rw [dif_neg (not_not.mpr rfl)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀,
          (if h : i ≠ i₀ then t j * α j (Sum.inr (Sum.inl ⟨i, h⟩))
           else -(t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)))) =
          t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => congrArg Subtype.val h)
          (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩)
          (fun i hi => by simp [dif_pos (Finset.ne_of_mem_erase hi)])
      rw [hrest]; ring
    calc ∑ z : Fin (n + 1), β z
        = ∑ z ∈ C.minSet F, β z :=
            (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => hβ_zero z hz).symm
      _ = (∑ i : RSub, β_pi j i) + (∑ p : ι₁, α j (Sum.inl p)) +
          (∑ idx : ι₃, t j * α j (Sum.inr (Sum.inr idx))) := by
            rw [hS_eq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hD13, hD23⟩),
              Finset.sum_union hD12]
            congr 1
            · congr 1
              · rw [Finset.sum_image (fun a _ b _ h => hp_inj h)]
                exact Finset.sum_congr rfl fun i _ => hβ_pi_eq i
              · rw [Finset.sum_image (fun a _ b _ h => hw1_inj h)]
                exact Finset.sum_congr rfl fun p _ => hβ_w1_eq p
            · rw [Finset.sum_image (fun a _ b _ h => hz_inj h)]
              exact Finset.sum_congr rfl fun idx _ => hβ_z_eq idx
      _ = 1 := by
            dsimp only [β_pi]
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hmid_sum, add_zero]
            have hs1 : ∑ i : RSub, ∑ x : ι₁_blk i, α j (Sum.inl ⟨i, x⟩) = ∑ p : ι₁, α j (Sum.inl p) := by
              rw [Fintype.sum_sigma]
            have hs3 : ∑ i : RSub, t j * lam i.val * ∑ idx : ι₃, α j (Sum.inr (Sum.inr idx)) =
                ∑ idx : ι₃, t j * α j (Sum.inr (Sum.inr idx)) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum, hlam_sum_sub, mul_one, Finset.mul_sum]
            rw [hs1, hs3, hlam_sum_sub]; ring
  have hfoot_eq : ∑ z : Fin (n + 1), β z • v j z =
      p_pt j + t j • ∑ q : ι₁ ⊕ ι₂ ⊕ ι₃, α j q • w j q := by
    rw [hsum_finset (v j) hβ_zero]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, smul_add, smul_add]
    have ht_ne : t j ≠ 0 := (ht_pos j).ne'
    have hA : t j • ∑ p : ι₁, α j (Sum.inl p) • w₁ j p =
        (∑ p : ι₁, α j (Sum.inl p) • v j p.2.val) -
        ∑ i : RSub, (∑ x : ι₁_blk i, α j (Sum.inl ⟨i, x⟩)) • v j (p_i i) := by
      rw [Finset.smul_sum]
      have hterm : ∑ p : ι₁, t j • (α j (Sum.inl p) • w₁ j p) =
          ∑ p : ι₁, α j (Sum.inl p) • (v j p.2.val - v j (p_i p.1)) := by
        refine Finset.sum_congr rfl fun ⟨i, x, hx⟩ _ => ?_
        dsimp only [w₁]
        rw [smul_smul, smul_smul, show t j * α j (Sum.inl ⟨i, ⟨x, hx⟩⟩) * (t j)⁻¹ = α j (Sum.inl ⟨i, ⟨x, hx⟩⟩) by field_simp]
      rw [hterm]
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_smul]
    have hB : t j • ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)) • w₂ j i₂ =
        ∑ i : RSub,
          (if h : i ≠ i₀ then t j * α j (Sum.inr (Sum.inl ⟨i, h⟩))
           else -(t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)))) • v j (p_i i) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      rw [dif_neg (not_not.mpr rfl)]
      rw [Finset.smul_sum]
      have hleft : ∑ i₂ : ι₂, t j • (α j (Sum.inr (Sum.inl i₂)) • w₂ j i₂) =
          (∑ i₂ : ι₂, (t j * α j (Sum.inr (Sum.inl i₂))) • v j (p_i i₂.val)) -
          (t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂))) • v j (p_i i₀) := by
        simp_rw [w₂, smul_sub, smul_smul]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.mul_sum]
      rw [hleft, neg_smul]
      have hrest : ∑ i ∈ Finset.univ.erase i₀,
          (if h : i ≠ i₀ then t j * α j (Sum.inr (Sum.inl ⟨i, h⟩))
           else -(t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)))) • v j (p_i i) =
          ∑ i₂ : ι₂, (t j * α j (Sum.inr (Sum.inl i₂))) • v j (p_i i₂.val) := by
        refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => congrArg Subtype.val h)
          (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩)
          (fun i hi => by simp [dif_pos (Finset.ne_of_mem_erase hi)])
      rw [hrest]; abel
    have hC : t j • ∑ idx : ι₃, α j (Sum.inr (Sum.inr idx)) • w₃ j idx =
        (∑ idx : ι₃, (t j * α j (Sum.inr (Sum.inr idx))) • v j (z_γ idx)) -
        ∑ i : RSub, (t j * lam i.val * ∑ idx : ι₃, α j (Sum.inr (Sum.inr idx))) • v j (p_i i) := by
      rw [Finset.smul_sum]
      simp_rw [w₃, smul_sub, smul_smul]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.mul_sum]
      congr 1
      dsimp only [p_pt]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]; congr 1; ring
    change _ = p_pt j + (t j • ∑ p : ι₁, α j (Sum.inl p) • w₁ j p +
      (t j • ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)) • w₂ j i₂ +
       t j • ∑ idx : ι₃, α j (Sum.inr (Sum.inr idx)) • w₃ j idx))
    rw [hA, hB, hC]
    have hpi_expand : ∑ i : RSub, β_pi j i • v j (p_i i) =
        p_pt j -
        (∑ i : RSub, (∑ x : ι₁_blk i, α j (Sum.inl ⟨i, x⟩)) • v j (p_i i)) +
        (∑ i : RSub,
          (if h : i ≠ i₀ then t j * α j (Sum.inr (Sum.inl ⟨i, h⟩))
           else -(t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)))) • v j (p_i i)) -
        (∑ i : RSub, (t j * lam i.val * ∑ idx : ι₃, α j (Sum.inr (Sum.inr idx))) • v j (p_i i)) := by
      dsimp only [β_pi, p_pt]
      simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hpi_expand]; abel
  have horth_basis : ∀ q : ι₁ ⊕ ι₂ ⊕ ι₃, ⟪x_seq j - ∑ z : Fin (n + 1), β z • v j z, w j q⟫ = 0 := by
    intro q
    have hres : x_seq j - ∑ z : Fin (n + 1), β z • v j z =
        -(t j • ((∑ r : ι₁ ⊕ ι₂ ⊕ ι₃, α j r • w j r) - y_seq j)) := by
      rw [hfoot_eq]; dsimp only [y_seq]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (ht_pos j).ne', one_smul]
      abel
    rw [hres, inner_neg_left, real_inner_smul_left, hgram q, mul_zero, neg_zero]
  have horth_min_base : ∀ z ∈ C.minSet F,
      ⟪x_seq j - ∑ z' : Fin (n + 1), β z' • v j z', v j z - v j (p_i i₀)⟫ = 0 := by
    intro z hz
    have hpi_orth : ∀ i : RSub, ⟪x_seq j - ∑ z' : Fin (n + 1), β z' • v j z', v j (p_i i) - v j (p_i i₀)⟫ = 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp
      · exact horth_basis (Sum.inr (Sum.inl ⟨i, hi⟩))
    rcases (hmem_minSet_iff z).mp hz with ⟨i, rfl⟩ | ⟨⟨i, x, hx⟩, rfl⟩ | ⟨idx, rfl⟩
    · exact hpi_orth i
    · have hsp : v j z - v j (p_i i₀) = t j • w₁ j ⟨i, z, hx⟩ + (v j (p_i i) - v j (p_i i₀)) := by
        dsimp only [w₁]; rw [smul_smul, mul_inv_cancel₀ (ht_pos j).ne', one_smul]; abel
      rw [hsp, inner_add_right, real_inner_smul_right]
      have hw1_orth : ⟪x_seq j - ∑ z' : Fin (n + 1), β z' • v j z', w₁ j ⟨i, z, hx⟩⟫ = 0 :=
        horth_basis (Sum.inl ⟨i, z, hx⟩)
      rw [hw1_orth, mul_zero, hpi_orth i, add_zero]
    · have hp_orth : ⟪x_seq j - ∑ z' : Fin (n + 1), β z' • v j z', p_pt j - v j (p_i i₀)⟫ = 0 := by
        have hsub : p_pt j - v j (p_i i₀) = ∑ i : RSub, lam i.val • (v j (p_i i) - v j (p_i i₀)) := by
          dsimp only [p_pt]; simp_rw [smul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hlam_sum_sub, one_smul]
        rw [hsub, inner_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [real_inner_smul_right, hpi_orth i, mul_zero]
      have hsp : v j (z_γ idx) - v j (p_i i₀) = w₃ j idx + (p_pt j - v j (p_i i₀)) := by
        dsimp only [w₃]; abel
      rw [hsp, inner_add_right]
      have hw3_orth : ⟪x_seq j - ∑ z' : Fin (n + 1), β z' • v j z', w₃ j idx⟫ = 0 :=
        horth_basis (Sum.inr (Sum.inr idx))
      rw [hw3_orth, hp_orth, add_zero]
  have horth_min : ∀ a₁ ∈ C.minSet F, ∀ b₁ ∈ C.minSet F,
      ⟪x_seq j - ∑ z' : Fin (n + 1), β z' • v j z', v j a₁ - v j b₁⟫ = 0 := by
    intro a₁ ha₁ b₁ hb₁
    have hsp : v j a₁ - v j b₁ = (v j a₁ - v j (p_i i₀)) - (v j b₁ - v j (p_i i₀)) := by abel
    rw [hsp, inner_sub_right, horth_min_base a₁ ha₁, horth_min_base b₁ hb₁, sub_self]
  obtain ⟨μ, hμ_zero, hμ_sum, hx_eq⟩ := hx_in_min j
  have horth_F : ∀ a₁ ∈ F, ∀ b₁ ∈ F,
      ⟪x_seq j - ∑ z' : Fin (n + 1), β z' • v j z', v j a₁ - v j b₁⟫ = 0 :=
    foot_minSet_eq_foot_face C (v j) F hF.1 (x_seq j)
      (∑ z' : Fin (n + 1), β z' • v j z')
      (hstep_orth_min j) (hstep_orth_step j)
      ⟨μ, hμ_zero, hμ_sum, hx_eq⟩
      ⟨β, hβ_zero, hβ_sum_one, rfl⟩
      horth_min
  exact ⟨β, hβ_pos, hβ_zero, hβ_sum_one, horth_F⟩
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma ortho_foot_pos_option
    {d k : ℕ} (a₀ : E d) (u : Fin k → E d)
    (ho_ne : ∀ i : Fin k, (Fin.cons a₀ u : Fin (k + 1) → E d) i.succ - (Fin.cons a₀ u : Fin (k + 1) → E d) i.castSucc ≠ 0)
    (ho_orth : ∀ i j : Fin k, i ≠ j →
      ⟪(Fin.cons a₀ u : Fin (k + 1) → E d) i.succ - (Fin.cons a₀ u : Fin (k + 1) → E d) i.castSucc,
       (Fin.cons a₀ u : Fin (k + 1) → E d) j.succ - (Fin.cons a₀ u : Fin (k + 1) → E d) j.castSucc⟫ = 0)
    (S_sub : Finset (Fin k)) :
    ∃ ξ : {idx : Fin k // idx ∈ S_sub} → ℝ,
      (∀ idx, 0 < ξ idx) ∧
      ∀ idx₀ : {idx : Fin k // idx ∈ S_sub},
        ⟪(∑ idx : {idx : Fin k // idx ∈ S_sub}, ξ idx • (u idx.val - a₀)) -
         (((k + 1 : ℕ) : ℝ)⁻¹ • (a₀ + ∑ idx : Fin k, u idx) - a₀),
         u idx₀.val - a₀⟫ = 0 := by
  let b : Fin (k + 1) → E d := Fin.cons a₀ u
  let S : Finset (Fin (k + 1)) := insert 0 (S_sub.image Fin.succ)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  obtain ⟨α, hα_pos, hα_out, hα_sum, hα_orth⟩ :=
    orthoscheme_barycentre_foot_pos b ho_orth ho_ne S hS_ne
  let ξ : {idx : Fin k // idx ∈ S_sub} → ℝ := fun idx => α idx.val.succ
  refine ⟨ξ, ?_, ?_⟩
  · intro idx
    exact hα_pos idx.val.succ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.succ idx.property))
  · intro idx₀
    have h0_mem : (0 : Fin (k + 1)) ∈ S := Finset.mem_insert_self 0 _
    have hi_mem : idx₀.val.succ ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.succ idx₀.property)
    have h := hα_orth idx₀.val.succ hi_mem 0 h0_mem
    have hb0 : b 0 = a₀ := by simp [b]
    have hbu : ∀ idx : Fin k, b idx.succ = u idx := fun idx => by simp [b]
    have hb_sum : ∑ l : Fin (k + 1), b l = a₀ + ∑ idx : Fin k, u idx := by
      rw [Fin.sum_univ_succ, hb0]; simp [hbu]
    have ho_bar_eq : (∑ l : Fin (k + 1), ((k : ℝ) + 1)⁻¹ • b l) =
        ((k + 1 : ℕ) : ℝ)⁻¹ • (a₀ + ∑ idx : Fin k, u idx) := by
      rw [← Finset.smul_sum, hb_sum]; push_cast; rfl
    have hsum_α_sub : ∑ l : Fin (k + 1), α l • b l - a₀ =
        ∑ idx : {idx : Fin k // idx ∈ S_sub}, ξ idx • (u idx.val - a₀) := by
      calc ∑ l : Fin (k + 1), α l • b l - a₀
          = ∑ l : Fin (k + 1), α l • (b l - a₀) := by
              simp_rw [smul_sub]
              rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hα_sum, one_smul]
        _ = ∑ l ∈ S, α l • (b l - a₀) :=
              (Finset.sum_subset (Finset.subset_univ _) fun l _ hl => by
                rw [hα_out l hl, zero_smul]).symm
        _ = ∑ l ∈ S_sub.image Fin.succ, α l • (b l - a₀) := by
              rw [Finset.sum_insert (by simp [Fin.succ_ne_zero]), hb0, sub_self, smul_zero, zero_add]
        _ = ∑ idx ∈ S_sub, α idx.succ • (u idx - a₀) := by
              rw [Finset.sum_image (fun a _ b _ hab => Fin.succ_injective k hab)]
              exact Finset.sum_congr rfl fun idx _ => by rw [hbu idx]
        _ = ∑ idx : {idx : Fin k // idx ∈ S_sub}, ξ idx • (u idx.val - a₀) := by
              rw [← Finset.sum_attach S_sub (fun idx => α idx.succ • (u idx - a₀))]
              rfl
    have hres : (∑ idx : {idx : Fin k // idx ∈ S_sub}, ξ idx • (u idx.val - a₀)) -
        (((k + 1 : ℕ) : ℝ)⁻¹ • (a₀ + ∑ idx : Fin k, u idx) - a₀) =
        -((∑ l : Fin (k + 1), ((k : ℝ) + 1)⁻¹ • b l) - ∑ l : Fin (k + 1), α l • b l) := by
      rw [← hsum_α_sub, ho_bar_eq]; abel
    rw [hres, inner_neg_left, show u idx₀.val - a₀ = b idx₀.val.succ - b 0 by rw [hb0, hbu], h, neg_zero]
structure CompatSeq (d n ℓ : ℕ) where
  C : CellComb n ℓ
  lam : Fin (ℓ + 1) → ℝ
  hlam_pos : ∀ i ∈ C.R, 0 < lam i
  hlam_sum : ∑ i ∈ C.R, lam i = 1
  t : ℕ → ℝ
  ht_pos : ∀ j, 0 < t j
  ht_lim : Tendsto t atTop (𝓝 0)
  v : ℕ → Fin (n + 1) → E d
  b : Fin (ℓ + 1) → E d
  c : Fin (n + 1) → E d
  u : Fin C.L.length → E d
  hv_cluster_lim : ∀ i ∈ C.R, ∀ x ∈ C.Γ i, Tendsto (fun j => v j x) atTop (𝓝 (b i))
  hv_diff_lim : ∀ i ∈ C.R, ∀ x ∈ C.Γ i, ∀ y ∈ C.Γ i,
    Tendsto (fun j => (t j)⁻¹ • (v j x - v j y)) atTop (𝓝 (c x - c y))
  hv_chain_lim : ∀ idx : Fin C.L.length, ∀ z ∈ C.L.get idx,
    Tendsto (fun j => v j z) atTop (𝓝 (u idx))
  c_ord : ∀ i ∈ C.R, ∃ e : Fin (C.Γ i).card ≃ {x : Fin (n + 1) // x ∈ C.Γ i},
    (∀ k : Fin ((C.Γ i).card - 1),
      c (e ⟨k.val + 1, by omega⟩).val - c (e ⟨k.val, by omega⟩).val ≠ 0) ∧
    (∀ k₁ k₂ : Fin ((C.Γ i).card - 1), k₁ ≠ k₂ →
      ⟪c (e ⟨k₁.val + 1, by omega⟩).val - c (e ⟨k₁.val, by omega⟩).val,
       c (e ⟨k₂.val + 1, by omega⟩).val - c (e ⟨k₂.val, by omega⟩).val⟫ = 0)
  hb_aff : AffineIndependent ℝ (fun i : {i : Fin (ℓ + 1) // i ∈ C.R} => b i.val)
  ho_orth_nonempty : C.R.Nonempty →
    let a_R := ∑ i ∈ C.R, lam i • b i
    let o : Fin (C.L.length + 1) → E d := Fin.cons a_R u
    (∀ k : Fin C.L.length, o k.succ - o k.castSucc ≠ 0) ∧
    (∀ k₁ k₂ : Fin C.L.length, k₁ ≠ k₂ →
      ⟪o k₁.succ - o k₁.castSucc, o k₂.succ - o k₂.castSucc⟫ = 0)
  ho_orth_empty : C.R = ∅ →
    ∀ hL : 0 < C.L.length,
      (∀ k : Fin (C.L.length - 1),
        u ⟨k.val + 1, by omega⟩ - u ⟨k.val, by omega⟩ ≠ 0) ∧
      (∀ k₁ k₂ : Fin (C.L.length - 1), k₁ ≠ k₂ →
        ⟪u ⟨k₁.val + 1, by omega⟩ - u ⟨k₁.val, by omega⟩,
         u ⟨k₂.val + 1, by omega⟩ - u ⟨k₂.val, by omega⟩⟫ = 0)
  hcc_orth : ∀ i₁ ∈ C.R, ∀ i₂ ∈ C.R, i₁ ≠ i₂ →
    ∀ x₁ ∈ C.Γ i₁, ∀ y₁ ∈ C.Γ i₁, ∀ x₂ ∈ C.Γ i₂, ∀ y₂ ∈ C.Γ i₂,
      ⟪c x₁ - c y₁, c x₂ - c y₂⟫ = 0
  hcb_orth : ∀ i ∈ C.R, ∀ x ∈ C.Γ i, ∀ y ∈ C.Γ i,
    ∀ i₁ ∈ C.R, ∀ i₂ ∈ C.R, ⟪c x - c y, b i₁ - b i₂⟫ = 0
  hco_orth : C.R.Nonempty →
    let a_R := ∑ i ∈ C.R, lam i • b i
    ∀ i ∈ C.R, ∀ x ∈ C.Γ i, ∀ y ∈ C.Γ i,
      ∀ idx : Fin C.L.length, ⟪c x - c y, u idx - a_R⟫ = 0
  hbo_orth : C.R.Nonempty →
    let a_R := ∑ i ∈ C.R, lam i • b i
    ∀ i₁ ∈ C.R, ∀ i₂ ∈ C.R,
      ∀ idx : Fin C.L.length, ⟪b i₁ - b i₂, u idx - a_R⟫ = 0
  hstep_orth_min : ∀ j, ∀ s ∈ C.allChainSteps,
    ∀ a₁ ∈ C.minSet Finset.univ, ∀ b₁ ∈ C.minSet Finset.univ,
      ⟪v j s.2 - v j s.1, v j a₁ - v j b₁⟫ = 0
  hstep_orth_step : ∀ j, ∀ s₁ ∈ C.allChainSteps, ∀ s₂ ∈ C.allChainSteps,
    s₁ ≠ s₂ → ⟪v j s₁.2 - v j s₁.1, v j s₂.2 - v j s₂.1⟫ = 0
  hv_aff : ∀ᶠ j in atTop, AffineIndependent ℝ (v j)
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma affineIndependent_option_elim_of_cons_ortho
    {d k : ℕ} (a₀ : E d) (u : Fin k → E d)
    (hne : ∀ i : Fin k, (Fin.cons a₀ u : Fin (k + 1) → E d) i.succ - (Fin.cons a₀ u : Fin (k + 1) → E d) i.castSucc ≠ 0)
    (horth : ∀ i j : Fin k, i ≠ j →
      ⟪(Fin.cons a₀ u : Fin (k + 1) → E d) i.succ - (Fin.cons a₀ u : Fin (k + 1) → E d) i.castSucc,
       (Fin.cons a₀ u : Fin (k + 1) → E d) j.succ - (Fin.cons a₀ u : Fin (k + 1) → E d) j.castSucc⟫ = 0) :
    AffineIndependent ℝ (Option.elim' a₀ u) := by
  have haff : AffineIndependent ℝ (Fin.cons a₀ u : Fin (k + 1) → E d) :=
    affineIndependent_of_ortho_steps (Fin.cons a₀ u : Fin (k + 1) → E d) hne horth
  let e : Option (Fin k) ≃ Fin (k + 1) :=
    { toFun := fun o => Option.elim' 0 Fin.succ o
      invFun := fun i => Fin.cases none some i
      left_inv := fun o => by cases o <;> simp
      right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
  have hcomp : Option.elim' a₀ u = (Fin.cons a₀ u : Fin (k + 1) → E d) ∘ e := by
    funext o; cases o <;> simp [e]
  rw [hcomp]
  exact haff.comp_embedding e.toEmbedding
set_option maxHeartbeats 5000000 in
lemma affineIndependent_of_ord_ortho
    {d n : ℕ} (c : Fin (n + 1) → E d) (Γ : Finset (Fin (n + 1))) (hΓ : Γ.Nonempty)
    (e : Fin Γ.card ≃ {x : Fin (n + 1) // x ∈ Γ})
    (hne : ∀ k : Fin (Γ.card - 1),
      c (e ⟨k.val + 1, by omega⟩).val - c (e ⟨k.val, by omega⟩).val ≠ 0)
    (horth : ∀ k₁ k₂ : Fin (Γ.card - 1), k₁ ≠ k₂ →
      ⟪c (e ⟨k₁.val + 1, by omega⟩).val - c (e ⟨k₁.val, by omega⟩).val,
       c (e ⟨k₂.val + 1, by omega⟩).val - c (e ⟨k₂.val, by omega⟩).val⟫ = 0) :
    AffineIndependent ℝ (fun x : {x : Fin (n + 1) // x ∈ Γ} => c x.val) := by
  have hpos : 0 < Γ.card := Finset.card_pos.mpr hΓ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Γ.card = m + 1 := ⟨Γ.card - 1, by omega⟩
  let e' : Fin (m + 1) ≃ {x : Fin (n + 1) // x ∈ Γ} := (finCongr hm.symm).trans e
  let b : Fin (m + 1) → E d := fun k => c (e' k).val
  have hne' : ∀ k : Fin m, b k.succ - b k.castSucc ≠ 0 := fun k => by
    dsimp [b, e', finCongr]; convert hne ⟨k.val, by omega⟩ using 2
    congr 1 <;> congr 2 <;> ext <;> simp
  have horth' : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
      ⟪b k₁.succ - b k₁.castSucc, b k₂.succ - b k₂.castSucc⟫ = 0 := fun k₁ k₂ hne => by
    dsimp [b, e', finCongr]; convert horth ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩
      (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) using 2
    · congr 1 <;> congr 2 <;> ext <;> simp
    · congr 1 <;> congr 2 <;> ext <;> simp
  have haff : AffineIndependent ℝ b := affineIndependent_of_ortho_steps b hne' horth'
  have hcomp : (fun x : {x : Fin (n + 1) // x ∈ Γ} => c x.val) = b ∘ e'.symm := by
    funext x; simp [b]
  rw [hcomp]
  exact haff.comp_embedding e'.symm.toEmbedding
set_option maxHeartbeats 5000000 in
lemma cluster_foot_pos_of_ord
    {d n : ℕ} (c : Fin (n + 1) → E d) (Γ F : Finset (Fin (n + 1)))
    (hΓ : Γ.Nonempty) (hT : (Γ ∩ F).Nonempty)
    (e : Fin Γ.card ≃ {x : Fin (n + 1) // x ∈ Γ})
    (hne : ∀ k : Fin (Γ.card - 1),
      c (e ⟨k.val + 1, by omega⟩).val - c (e ⟨k.val, by omega⟩).val ≠ 0)
    (horth : ∀ k₁ k₂ : Fin (Γ.card - 1), k₁ ≠ k₂ →
      ⟪c (e ⟨k₁.val + 1, by omega⟩).val - c (e ⟨k₁.val, by omega⟩).val,
       c (e ⟨k₂.val + 1, by omega⟩).val - c (e ⟨k₂.val, by omega⟩).val⟫ = 0) :
    ∃ α : Fin (n + 1) → ℝ,
      (∀ x ∈ Γ ∩ F, 0 < α x) ∧
      (∀ x ∉ Γ ∩ F, α x = 0) ∧
      (∑ x : Fin (n + 1), α x = 1) ∧
      ∀ x ∈ Γ ∩ F, ∀ y ∈ Γ ∩ F,
        ⟪(∑ z ∈ Γ ∩ F, α z • c z) - ∑ z ∈ Γ, (Γ.card : ℝ)⁻¹ • c z, c x - c y⟫ = 0 := by
  classical
  have hpos : 0 < Γ.card := Finset.card_pos.mpr hΓ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Γ.card = m + 1 := ⟨Γ.card - 1, by omega⟩
  let e' : Fin (m + 1) ≃ {x : Fin (n + 1) // x ∈ Γ} := (finCongr hm.symm).trans e
  let b : Fin (m + 1) → E d := fun k => c (e' k).val
  have hne' : ∀ k : Fin m, b k.succ - b k.castSucc ≠ 0 := fun k => by
    dsimp [b, e', finCongr]; convert hne ⟨k.val, by omega⟩ using 2
    congr 1 <;> congr 2 <;> ext <;> simp
  have horth' : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
      ⟪b k₁.succ - b k₁.castSucc, b k₂.succ - b k₂.castSucc⟫ = 0 := fun k₁ k₂ h => by
    dsimp [b, e', finCongr]; convert horth ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩
      (fun heq => h (Fin.ext (by simpa using congrArg Fin.val heq))) using 2
    · congr 1 <;> congr 2 <;> ext <;> simp
    · congr 1 <;> congr 2 <;> ext <;> simp
  let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun k => (e' k).val ∈ F)
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hT
    have hxΓ : x ∈ Γ := (Finset.mem_inter.mp hx).1
    have hxF : x ∈ F := (Finset.mem_inter.mp hx).2
    refine ⟨e'.symm ⟨x, hxΓ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa using hxF
  obtain ⟨α', hα'_pos, hα'_out, hα'_sum, hα'_orth⟩ :=
    orthoscheme_barycentre_foot_pos b horth' hne' S hS_ne
  let α : Fin (n + 1) → ℝ := fun x =>
    if hx : x ∈ Γ then α' (e'.symm ⟨x, hx⟩) else 0
  have hα_val : ∀ k : Fin (m + 1), α (e' k).val = α' k := by
    intro k; simp [α, (e' k).property]
  have hmem_S_iff : ∀ k : Fin (m + 1), k ∈ S ↔ (e' k).val ∈ Γ ∩ F := by
    intro k; simp [S, (e' k).property]
  refine ⟨α, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxΓ : x ∈ Γ := (Finset.mem_inter.mp hx).1
    have hxF : x ∈ F := (Finset.mem_inter.mp hx).2
    simp only [α, dif_pos hxΓ]
    exact hα'_pos (e'.symm ⟨x, hxΓ⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxF⟩)
  · intro x hx
    by_cases hxΓ : x ∈ Γ
    · simp only [α, dif_pos hxΓ]
      have hnot : e'.symm ⟨x, hxΓ⟩ ∉ S := fun h => by
        have hF : x ∈ F := by simpa [S] using h
        exact hx (Finset.mem_inter.mpr ⟨hxΓ, hF⟩)
      exact hα'_out _ hnot
    · simp [α, dif_neg hxΓ]
  · calc ∑ x : Fin (n + 1), α x
        = ∑ x ∈ Γ, α x := (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [α, dif_neg hx]).symm
      _ = ∑ x : {x : Fin (n + 1) // x ∈ Γ}, α x.val := (Finset.sum_attach Γ α).symm
      _ = ∑ k : Fin (m + 1), α (e' k).val := (Fintype.sum_equiv e' _ _ fun _ => rfl).symm
      _ = ∑ k : Fin (m + 1), α' k := Finset.sum_congr rfl fun k _ => hα_val k
      _ = 1 := hα'_sum
  · intro x hx y hy
    have hxΓ : x ∈ Γ := (Finset.mem_inter.mp hx).1
    have hyΓ : y ∈ Γ := (Finset.mem_inter.mp hy).1
    have hxS : e'.symm ⟨x, hxΓ⟩ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_inter.mp hx).2⟩
    have hyS : e'.symm ⟨y, hyΓ⟩ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_inter.mp hy).2⟩
    have hsum_α : ∑ z ∈ Γ ∩ F, α z • c z = ∑ k : Fin (m + 1), α' k • b k := by
      calc ∑ z ∈ Γ ∩ F, α z • c z
          = ∑ z ∈ Γ, α z • c z :=
              Finset.sum_subset Finset.inter_subset_left fun z hzΓ hzT => by
                have hnot : z ∉ Γ ∩ F := hzT
                have hα0 : α z = 0 := by
                  simp only [α, dif_pos hzΓ]
                  exact hα'_out _ fun h => hnot (Finset.mem_inter.mpr ⟨hzΓ, by simpa [S] using h⟩)
                rw [hα0, zero_smul]
        _ = ∑ z : {z : Fin (n + 1) // z ∈ Γ}, α z.val • c z.val := (Finset.sum_attach Γ _).symm
        _ = ∑ k : Fin (m + 1), α (e' k).val • c (e' k).val := (Fintype.sum_equiv e' _ _ fun _ => rfl).symm
        _ = ∑ k : Fin (m + 1), α' k • b k := Finset.sum_congr rfl fun k _ => by rw [hα_val k]
    have hsum_b : ∑ z ∈ Γ, (Γ.card : ℝ)⁻¹ • c z = ∑ l : Fin (m + 1), ((m : ℝ) + 1)⁻¹ • b l := by
      calc ∑ z ∈ Γ, (Γ.card : ℝ)⁻¹ • c z
          = ∑ z : {z : Fin (n + 1) // z ∈ Γ}, (Γ.card : ℝ)⁻¹ • c z.val := (Finset.sum_attach Γ _).symm
        _ = ∑ l : Fin (m + 1), (Γ.card : ℝ)⁻¹ • c (e' l).val := (Fintype.sum_equiv e' _ _ fun _ => rfl).symm
        _ = ∑ l : Fin (m + 1), ((m : ℝ) + 1)⁻¹ • b l := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [hm]; push_cast; rfl
    rw [hsum_α, hsum_b]
    have h := hα'_orth _ hxS _ hyS
    have hneg : (∑ k : Fin (m + 1), α' k • b k) - ∑ l : Fin (m + 1), ((m : ℝ) + 1)⁻¹ • b l =
        -((∑ l : Fin (m + 1), ((m : ℝ) + 1)⁻¹ • b l) - ∑ k : Fin (m + 1), α' k • b k) := by abel
    rw [hneg, inner_neg_left]
    have hbx : b (e'.symm ⟨x, hxΓ⟩) = c x := by simp [b]
    have hby : b (e'.symm ⟨y, hyΓ⟩) = c y := by simp [b]
    rw [← hbx, ← hby, h, neg_zero]
noncomputable def CompatSeq.x_seq {d n ℓ : ℕ} (S : CompatSeq d n ℓ) (j : ℕ) : E d :=
  if S.C.R.Nonempty then
    let m_bar := ∑ i ∈ S.C.R, S.lam i • ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x
    let r_sum := ∑ idx : Fin S.C.L.length, S.v j ((S.C.L.get idx).head (S.C.L_nonempty _ (List.get_mem _ _)))
    m_bar + S.t j • (((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • (r_sum - (S.C.L.length : ℝ) • m_bar))
  else
    (S.C.L.length : ℝ)⁻¹ • ∑ idx : Fin S.C.L.length,
      S.v j ((S.C.L.get idx).head (S.C.L_nonempty _ (List.get_mem _ _)))
set_option maxHeartbeats 5000000 in
lemma CompatSeq.x_seq_nonempty {d n ℓ : ℕ} (S : CompatSeq d n ℓ) (hR : S.C.R.Nonempty) (j : ℕ) :
    let m_bar := ∑ i ∈ S.C.R, S.lam i • ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x
    let r_sum := ∑ idx : Fin S.C.L.length, S.v j ((S.C.L.get idx).head (S.C.L_nonempty _ (List.get_mem _ _)))
    S.x_seq j = m_bar + S.t j • (((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • (r_sum - (S.C.L.length : ℝ) • m_bar)) := by
  dsimp only [CompatSeq.x_seq]
  rw [if_pos hR]
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma CellComb.firstIn_univ_head {n : ℕ} (l : List (Fin (n + 1))) (hne : l ≠ []) :
    CellComb.firstIn l Finset.univ = some (l.head hne) := by
  cases l with
  | nil => exact absurd rfl hne
  | cons hd tl => simp [CellComb.firstIn]
set_option maxHeartbeats 5000000 in
lemma CellComb.root_injective {n ℓ : ℕ} (C : CellComb n ℓ) :
    Function.Injective (fun idx : Fin C.L.length =>
      (C.L.get idx).head (C.L_nonempty _ (List.get_mem _ _))) := by
  intro i₁ i₂ heq
  by_contra hne
  have h1 : (C.L.get i₁).head (C.L_nonempty _ (List.get_mem _ _)) ∈ C.L.get i₁ := List.head_mem _
  have h2 : (C.L.get i₂).head (C.L_nonempty _ (List.get_mem _ _)) ∈ C.L.get i₂ := List.head_mem _
  change (C.L.get i₁).head (C.L_nonempty _ (List.get_mem _ _)) =
    (C.L.get i₂).head (C.L_nonempty _ (List.get_mem _ _)) at heq
  rw [heq] at h1
  have hpw := List.pairwise_iff_get.mp C.L_disjoint_chains
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · exact hpw i₁ i₂ hlt h1 h2
  · exact hpw i₂ i₁ hgt h2 h1
set_option maxHeartbeats 5000000 in
lemma CellComb.root_mem_minSet_univ {n ℓ : ℕ} (C : CellComb n ℓ) (idx : Fin C.L.length) :
    (C.L.get idx).head (C.L_nonempty _ (List.get_mem _ _)) ∈ C.minSet Finset.univ :=
  (C.mem_minSet_iff _ _).mpr
    (Or.inr ⟨C.L.get idx, List.get_mem _ _, CellComb.firstIn_univ_head _ _⟩)
set_option maxHeartbeats 5000000 in
lemma CellComb.cluster_mem_minSet_univ {n ℓ : ℕ} (C : CellComb n ℓ)
    {i : Fin (ℓ + 1)} (hi : i ∈ C.R) {x : Fin (n + 1)} (hx : x ∈ C.Γ i) :
    x ∈ C.minSet Finset.univ :=
  (C.mem_minSet_iff _ _).mpr (Or.inl ⟨Finset.mem_univ _, i, hi, hx⟩)
set_option maxHeartbeats 5000000 in
lemma CompatSeq.x_seq_in_min_nonempty {d n ℓ : ℕ} (S : CompatSeq d n ℓ)
    (hR : S.C.R.Nonempty) (j : ℕ) :
    ∃ μ : Fin (n + 1) → ℝ,
      (∀ a₁ ∉ S.C.minSet Finset.univ, μ a₁ = 0) ∧
      ∑ a₁ : Fin (n + 1), μ a₁ = 1 ∧
      S.x_seq j = ∑ a₁ : Fin (n + 1), μ a₁ • S.v j a₁ := by
  classical
  let rootFn : Fin S.C.L.length → Fin (n + 1) :=
    fun idx => (S.C.L.get idx).head (S.C.L_nonempty _ (List.get_mem _ _))
  have hroot_inj : Function.Injective rootFn := S.C.root_injective
  let c₀ : ℝ := 1 - S.t j * ((S.C.L.length : ℝ) / ((S.C.L.length + 1 : ℕ) : ℝ))
  let c₁ : ℝ := S.t j * ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹
  let μ : Fin (n + 1) → ℝ := fun a =>
    if h1 : ∃ i ∈ S.C.R, a ∈ S.C.Γ i then
      c₀ * (S.lam h1.choose * ((S.C.Γ h1.choose).card : ℝ)⁻¹)
    else if a ∈ Finset.univ.image rootFn then c₁ else 0
  have hμ_cluster : ∀ i ∈ S.C.R, ∀ a ∈ S.C.Γ i,
      μ a = c₀ * (S.lam i * ((S.C.Γ i).card : ℝ)⁻¹) := by
    intro i hi a ha
    have h1 : ∃ i' ∈ S.C.R, a ∈ S.C.Γ i' := ⟨i, hi, ha⟩
    simp only [μ, dif_pos h1]
    have heq : h1.choose = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (S.C.Γ_disjoint _ _ hne) h1.choose_spec.2 ha
    rw [heq]
  have hμ_root : ∀ idx : Fin S.C.L.length, μ (rootFn idx) = c₁ := by
    intro idx
    have hnot : ¬ ∃ i ∈ S.C.R, rootFn idx ∈ S.C.Γ i := by
      rintro ⟨i, _, hi⟩
      exact S.C.L_disjoint_Γ (S.C.L.get idx) (List.get_mem _ _) i (rootFn idx) (List.head_mem _) hi
    simp only [μ, dif_neg hnot, if_pos (Finset.mem_image_of_mem rootFn (Finset.mem_univ idx))]
  have hroot_not_Γ : ∀ idx : Fin S.C.L.length, ∀ i ∈ S.C.R, rootFn idx ∉ S.C.Γ i := fun idx i _ =>
    S.C.L_disjoint_Γ (S.C.L.get idx) (List.get_mem _ _) i (rootFn idx) (List.head_mem _)
  let U_Γ : Finset (Fin (n + 1)) := S.C.R.biUnion S.C.Γ
  let U_r : Finset (Fin (n + 1)) := Finset.univ.image rootFn
  have hdisj : Disjoint U_Γ U_r := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨i, hi, haΓ⟩ := Finset.mem_biUnion.mp ha1
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp ha2
    exact hroot_not_Γ idx i hi haΓ
  have hμ_out_U : ∀ a ∉ U_Γ ∪ U_r, μ a = 0 := by
    intro a ha
    have h1 : ¬ ∃ i ∈ S.C.R, a ∈ S.C.Γ i := fun h =>
      ha (Finset.mem_union_left _ (Finset.mem_biUnion.mpr h))
    have h2 : a ∉ Finset.univ.image rootFn := fun h => ha (Finset.mem_union_right _ h)
    simp only [μ, dif_neg h1, if_neg h2]
  have hsum_split : ∀ (f : Fin (n + 1) → ℝ), (∀ a ∉ U_Γ ∪ U_r, μ a = 0) →
      (∑ a : Fin (n + 1), μ a * f a) =
        c₀ * (∑ i ∈ S.C.R, S.lam i * ∑ a ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ * f a) +
        c₁ * ∑ idx : Fin S.C.L.length, f (rootFn idx) := by
    intro f hzero
    calc ∑ a : Fin (n + 1), μ a * f a
        = ∑ a ∈ U_Γ ∪ U_r, μ a * f a :=
            (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by rw [hzero a ha, zero_mul]).symm
      _ = ∑ a ∈ U_Γ, μ a * f a + ∑ a ∈ U_r, μ a * f a := Finset.sum_union hdisj
      _ = c₀ * (∑ i ∈ S.C.R, S.lam i * ∑ a ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ * f a) +
          c₁ * ∑ idx : Fin S.C.L.length, f (rootFn idx) := by
            congr 1
            · rw [Finset.sum_biUnion (fun i _ j _ hij => S.C.Γ_disjoint i j hij), Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a ha => ?_
              rw [hμ_cluster i hi a ha]; ring
            · rw [Finset.sum_image (fun a _ b _ h => hroot_inj h), Finset.mul_sum]
              refine Finset.sum_congr rfl fun idx _ => by rw [hμ_root idx]
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro a ha
    refine hμ_out_U a fun hU => ha ?_
    rcases Finset.mem_union.mp hU with hΓ | hr
    · obtain ⟨i, hi, haΓ⟩ := Finset.mem_biUnion.mp hΓ
      exact S.C.cluster_mem_minSet_univ hi haΓ
    · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hr
      exact S.C.root_mem_minSet_univ idx
  · have h := hsum_split (fun _ => 1) hμ_out_U
    simp only [mul_one] at h
    rw [h]
    have hcard_sum : ∑ i ∈ S.C.R, S.lam i * ∑ _a ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ = 1 := by
      calc ∑ i ∈ S.C.R, S.lam i * ∑ _a ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹
          = ∑ i ∈ S.C.R, S.lam i := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hc : ((S.C.Γ i).card : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (S.C.Γ_nonempty i hi)).ne'
              simp only [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc, mul_one]
        _ = 1 := S.hlam_sum
    rw [hcard_sum, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    dsimp [c₀, c₁]; ring
  · rw [S.x_seq_nonempty hR j]
    calc (∑ i ∈ S.C.R, S.lam i • ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x) +
          S.t j • ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ •
            ((∑ idx : Fin S.C.L.length, S.v j (rootFn idx)) -
              (S.C.L.length : ℝ) • ∑ i ∈ S.C.R, S.lam i • ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x)
        = c₀ • (∑ i ∈ S.C.R, S.lam i • ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x) +
          c₁ • ∑ idx : Fin S.C.L.length, S.v j (rootFn idx) := by
            simp only [c₀, c₁, smul_sub, smul_smul, sub_smul, one_smul]
            have hcoef : S.t j * (((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ * (S.C.L.length : ℝ)) =
                S.t j * ((S.C.L.length : ℝ) / ((S.C.L.length + 1 : ℕ) : ℝ)) := by ring
            rw [hcoef]; abel
      _ = ∑ a ∈ U_Γ, μ a • S.v j a + ∑ a ∈ U_r, μ a • S.v j a := by
            congr 1
            · rw [Finset.sum_biUnion (fun i _ j _ hij => S.C.Γ_disjoint i j hij), Finset.smul_sum]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [Finset.smul_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun a ha => ?_
              rw [hμ_cluster i hi a ha, smul_smul, smul_smul, mul_assoc]
            · rw [Finset.sum_image (fun a _ b _ h => hroot_inj h), Finset.smul_sum]
              refine Finset.sum_congr rfl fun idx _ => by rw [hμ_root idx]
      _ = ∑ a ∈ U_Γ ∪ U_r, μ a • S.v j a := (Finset.sum_union hdisj).symm
      _ = ∑ a : Fin (n + 1), μ a • S.v j a :=
            Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by rw [hμ_out_U a ha, zero_smul]
set_option maxHeartbeats 5000000 in
lemma CompatSeq.x_seq_lim_nonempty {d n ℓ : ℕ} (S : CompatSeq d n ℓ) (hR : S.C.R.Nonempty)
    (p_choice : ∀ i : {i : Fin (ℓ + 1) // i ∈ S.C.R}, Fin (n + 1))
    (hp_mem : ∀ i, p_choice i ∈ S.C.Γ i.val) :
    let a_R := ∑ i ∈ S.C.R, S.lam i • S.b i
    let c_bar : Fin (ℓ + 1) → E d := fun i => ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.c x
    let o_bar := ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • (a_R + ∑ idx : Fin S.C.L.length, S.u idx)
    Tendsto (fun j => (S.t j)⁻¹ • (S.x_seq j - ∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R}, S.lam i.val • S.v j (p_choice i)))
      atTop (𝓝 ((∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R}, S.lam i.val • (c_bar i.val - S.c (p_choice i))) + (o_bar - a_R))) := by
  intro a_R c_bar o_bar
  let m_bar : ℕ → E d := fun j => ∑ i ∈ S.C.R, S.lam i • ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x
  let r_sum : ℕ → E d := fun j => ∑ idx : Fin S.C.L.length, S.v j ((S.C.L.get idx).head (S.C.L_nonempty _ (List.get_mem _ _)))
  have hm_lim : Tendsto m_bar atTop (𝓝 a_R) := by
    refine tendsto_finsetSum S.C.R fun i hi => ?_
    have hc : ((S.C.Γ i).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (S.C.Γ_nonempty i hi)).ne'
    have hsum : Tendsto (fun j => ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x)
        atTop (𝓝 (S.b i)) := by
      have h := tendsto_finsetSum (S.C.Γ i) fun x hx => (S.hv_cluster_lim i hi x hx).const_smul ((S.C.Γ i).card : ℝ)⁻¹
      simpa [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hc, one_smul] using h
    exact hsum.const_smul (S.lam i)
  have hr_lim : Tendsto r_sum atTop (𝓝 (∑ idx : Fin S.C.L.length, S.u idx)) :=
    tendsto_finsetSum _ fun idx _ => S.hv_chain_lim idx _ (List.head_mem _)
  have hterm2_lim : Tendsto (fun j => ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • (r_sum j - (S.C.L.length : ℝ) • m_bar j))
      atTop (𝓝 (o_bar - a_R)) := by
    have h := (hr_lim.sub (hm_lim.const_smul (S.C.L.length : ℝ))).const_smul ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹
    have heq : ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • ((∑ idx : Fin S.C.L.length, S.u idx) - (S.C.L.length : ℝ) • a_R) =
        o_bar - a_R := by
      dsimp only [o_bar]
      rw [smul_add, smul_sub, ← mul_smul]
      have hc : ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ + ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ * (S.C.L.length : ℝ) = 1 := by
        push_cast; field_simp; ring
      have hcoef : ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • a_R +
          (((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ * (S.C.L.length : ℝ)) • a_R = a_R := by
        rw [← add_smul, hc, one_smul]
      calc ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx, S.u idx - (((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ * (S.C.L.length : ℝ)) • a_R
          = ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • a_R + ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx, S.u idx -
              (((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • a_R + (((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ * (S.C.L.length : ℝ)) • a_R) := by abel
        _ = ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • a_R + ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx, S.u idx - a_R := by
              rw [hcoef]
    rwa [heq] at h
  have hterm1_lim : Tendsto (fun j => ∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R},
        S.lam i.val • ∑ x ∈ S.C.Γ i.val, ((S.C.Γ i.val).card : ℝ)⁻¹ •
          ((S.t j)⁻¹ • (S.v j x - S.v j (p_choice i))))
      atTop (𝓝 (∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R}, S.lam i.val • (c_bar i.val - S.c (p_choice i)))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have hc : ((S.C.Γ i.val).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (S.C.Γ_nonempty i.val i.property)).ne'
    have hsum := tendsto_finsetSum (S.C.Γ i.val) fun x hx =>
      (S.hv_diff_lim i.val i.property x hx (p_choice i) (hp_mem i)).const_smul ((S.C.Γ i.val).card : ℝ)⁻¹
    have heq : ∑ x ∈ S.C.Γ i.val, ((S.C.Γ i.val).card : ℝ)⁻¹ • (S.c x - S.c (p_choice i)) =
        c_bar i.val - S.c (p_choice i) := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ hc, one_smul]
    rw [heq] at hsum
    exact hsum.const_smul (S.lam i.val)
  have hcomb : ∀ j, (S.t j)⁻¹ • (S.x_seq j - ∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R}, S.lam i.val • S.v j (p_choice i)) =
      (∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R},
        S.lam i.val • ∑ x ∈ S.C.Γ i.val, ((S.C.Γ i.val).card : ℝ)⁻¹ •
          ((S.t j)⁻¹ • (S.v j x - S.v j (p_choice i)))) +
      ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • (r_sum j - (S.C.L.length : ℝ) • m_bar j) := by
    intro j
    rw [S.x_seq_nonempty hR j]
    have ht_ne : S.t j ≠ 0 := (S.ht_pos j).ne'
    have hsp : m_bar j + S.t j • ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • (r_sum j - (S.C.L.length : ℝ) • m_bar j) -
        ∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R}, S.lam i.val • S.v j (p_choice i) =
        (m_bar j - ∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R}, S.lam i.val • S.v j (p_choice i)) +
        S.t j • ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • (r_sum j - (S.C.L.length : ℝ) • m_bar j) := by abel
    rw [hsp, smul_add, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
    congr 1
    dsimp only [m_bar]
    rw [← Finset.sum_attach S.C.R (fun i => S.lam i • ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x)]
    change (S.t j)⁻¹ • ((∑ i : {i // i ∈ S.C.R}, S.lam i.val • ∑ x ∈ S.C.Γ i.val, ((S.C.Γ i.val).card : ℝ)⁻¹ • S.v j x) -
      ∑ i : {i // i ∈ S.C.R}, S.lam i.val • S.v j (p_choice i)) = _
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : ((S.C.Γ i.val).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (S.C.Γ_nonempty i.val i.property)).ne'
    rw [← smul_sub, smul_comm (S.t j)⁻¹ (S.lam i.val)]
    congr 1
    have hsub : (∑ x ∈ S.C.Γ i.val, ((S.C.Γ i.val).card : ℝ)⁻¹ • S.v j x) - S.v j (p_choice i) =
        ∑ x ∈ S.C.Γ i.val, ((S.C.Γ i.val).card : ℝ)⁻¹ • (S.v j x - S.v j (p_choice i)) := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ hc, one_smul]
    rw [hsub, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => smul_comm _ _ _
  simp_rw [hcomb]
  exact hterm1_lim.add hterm2_lim
set_option maxHeartbeats 5000000 in
theorem CompatSeq.centre_lemma {d n ℓ : ℕ} (S : CompatSeq d n ℓ) :
    ∀ᶠ j in atTop,
      ∃ β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ,
        (∀ F, S.C.IsAcceptable F → ∀ a ∈ S.C.minSet F, 0 < β F a) ∧
        (∀ F, S.C.IsAcceptable F → ∀ a ∉ S.C.minSet F, β F a = 0) ∧
        (∀ F, S.C.IsAcceptable F → ∑ a : Fin (n + 1), β F a = 1) ∧
        (∀ F, S.C.IsAcceptable F → ∀ a ∈ F, ∀ b ∈ F,
          ⟪S.x_seq j - faceFoot (S.v j) β F, S.v j a - S.v j b⟫ = 0) := by
  by_cases hR : S.C.R.Nonempty
  ·
    let a_R : E d := ∑ i ∈ S.C.R, S.lam i • S.b i
    let c_bar : Fin (ℓ + 1) → E d := fun i => ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.c x
    let o_bar : E d := ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • (a_R + ∑ idx : Fin S.C.L.length, S.u idx)
    have hface : ∀ F : Finset (Fin (n + 1)), S.C.IsAcceptable F →
        ∀ᶠ j in atTop, ∃ βF : Fin (n + 1) → ℝ,
          (∀ x ∈ S.C.minSet F, 0 < βF x) ∧
          (∀ x ∉ S.C.minSet F, βF x = 0) ∧
          (∑ x : Fin (n + 1), βF x = 1) ∧
          (∀ x ∈ F, ∀ y ∈ F, ⟪S.x_seq j - ∑ z : Fin (n + 1), βF z • S.v j z, S.v j x - S.v j y⟫ = 0) := by
      intro F hF
      have ⟨ho_ne, ho_orth⟩ := S.ho_orth_nonempty hR
      refine centre_lemma_nonterminal_face S.C hR F hF S.lam S.hlam_pos S.hlam_sum
        S.t S.ht_pos S.ht_lim S.v S.b S.c S.u S.x_seq a_R o_bar rfl c_bar
        (fun i _ => rfl) rfl
        S.hv_cluster_lim S.hv_diff_lim S.hv_chain_lim
        (fun p_choice hp => S.x_seq_lim_nonempty hR p_choice hp)
        (fun i hi => by
          obtain ⟨e, hne, horth⟩ := S.c_ord i hi
          exact affineIndependent_of_ord_ortho S.c (S.C.Γ i) (S.C.Γ_nonempty i hi) e hne horth)
        S.hb_aff
        (affineIndependent_option_elim_of_cons_ortho a_R S.u ho_ne ho_orth)
        S.hcc_orth S.hcb_orth (S.hco_orth hR) (S.hbo_orth hR)
        (fun i hi => by
          obtain ⟨e, hne, horth⟩ := S.c_ord i hi
          have hT : (S.C.Γ i ∩ F).Nonempty := by rw [Finset.inter_comm]; exact hF.2 i hi
          exact cluster_foot_pos_of_ord S.c (S.C.Γ i) F (S.C.Γ_nonempty i hi) hT e hne horth)
        (by
          let S_sub : Finset (Fin S.C.L.length) :=
            Finset.univ.filter (fun idx => (CellComb.firstIn (S.C.L.get idx) F).isSome)
          obtain ⟨ξ, hξ_pos, hξ_orth⟩ := ortho_foot_pos_option a_R S.u ho_ne ho_orth S_sub
          let eL : {idx : Fin S.C.L.length // (CellComb.firstIn (S.C.L.get idx) F).isSome} ≃
              {idx : Fin S.C.L.length // idx ∈ S_sub} :=
            { toFun := fun x => ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
              invFun := fun x => ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          refine ⟨fun idx => ξ (eL idx), fun idx => hξ_pos (eL idx), fun idx₀ => ?_⟩
          have hsum_eq : ∑ idx, ξ (eL idx) • (S.u idx.val - a_R) =
              ∑ idx : {idx : Fin S.C.L.length // idx ∈ S_sub}, ξ idx • (S.u idx.val - a_R) :=
            Fintype.sum_equiv eL _ _ fun _ => rfl
          rw [hsum_eq]
          exact hξ_orth (eL idx₀))
        S.hstep_orth_min S.hstep_orth_step (S.x_seq_in_min_nonempty hR)
    have hall : ∀ᶠ j in atTop, ∀ F : Finset (Fin (n + 1)), S.C.IsAcceptable F →
        ∃ βF : Fin (n + 1) → ℝ,
          (∀ a ∈ S.C.minSet F, 0 < βF a) ∧
          (∀ a ∉ S.C.minSet F, βF a = 0) ∧
          (∑ a : Fin (n + 1), βF a = 1) ∧
          ∀ a ∈ F, ∀ b ∈ F, ⟪S.x_seq j - ∑ z : Fin (n + 1), βF z • S.v j z, S.v j a - S.v j b⟫ = 0 := by
      rw [Filter.eventually_all]
      intro F
      by_cases hF : S.C.IsAcceptable F
      · exact (hface F hF).mono fun _ h _ => h
      · exact Filter.Eventually.of_forall fun _ h => absurd h hF
    refine hall.mono fun j hj => ?_
    classical
    let β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ := fun F =>
      if hF : S.C.IsAcceptable F then (hj F hF).choose else 0
    refine ⟨β, ?_, ?_, ?_, ?_⟩
    · intro F hF a ha; simpa [β, dif_pos hF] using (hj F hF).choose_spec.1 a ha
    · intro F hF a ha; simpa [β, dif_pos hF] using (hj F hF).choose_spec.2.1 a ha
    · intro F hF; simpa [β, dif_pos hF] using (hj F hF).choose_spec.2.2.1
    · intro F hF a ha b hb; simpa [β, dif_pos hF, faceFoot] using (hj F hF).choose_spec.2.2.2 a ha b hb
  ·
    have hR_empty : S.C.R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
    have hL_pos : 0 < S.C.L.length := by
      by_contra h0
      have hL0 : S.C.L = [] := List.eq_nil_of_length_eq_zero (by omega)
      rcases S.C.cover ⟨0, Nat.zero_lt_succ n⟩ with ⟨i, hi, _⟩ | ⟨γ, hγ, _⟩
      · rw [hR_empty] at hi; exact Finset.notMem_empty i hi
      · rw [hL0] at hγ; exact List.not_mem_nil hγ
    have ⟨hu_ne, hu_orth⟩ := S.ho_orth_empty hR_empty hL_pos
    have hx_eq : ∀ j, S.x_seq j =
        ∑ idx : Fin S.C.L.length, (S.C.L.length : ℝ)⁻¹ •
          S.v j ((S.C.L.get idx).head (S.C.L_nonempty _ (List.get_mem _ _))) := by
      intro j; dsimp only [CompatSeq.x_seq]; rw [if_neg hR, Finset.smul_sum]
    simpa only [← hx_eq] using
      centre_lemma_terminal S.C hR_empty S.v S.u hL_pos hu_orth hu_ne S.hv_chain_lim
        S.hstep_orth_min S.hstep_orth_step
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma IsValidFlag.length_le_card {n : ℕ}
    {acc : Finset (Fin (n + 1)) → Prop}
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    {S stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (h : IsValidFlag acc β S stop steps) :
    steps.length ≤ S.card ∧ stop.card + steps.length = S.card := by
  induction h with
  | stop _ => simp
  | @step S stop a rest _ ha_mem _ _ ih =>
    have hcard : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha_mem
    simp only [List.length_cons]
    omega
set_option maxHeartbeats 5000000 in
lemma IsValidFlag.deleted_properties {n : ℕ}
    {acc : Finset (Fin (n + 1)) → Prop}
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    {S stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (h : IsValidFlag acc β S stop steps) :
    (steps.map Prod.snd).Nodup ∧
    (∀ a ∈ steps.map Prod.snd, a ∈ S) ∧
    (∀ a ∈ stop, a ∈ S ∧ a ∉ steps.map Prod.snd) := by
  induction h with
  | stop _ =>
    refine ⟨List.nodup_nil, by simp, fun a ha => ⟨ha, by simp⟩⟩
  | @step S stop a rest _ ha_mem _ _ ih =>
    obtain ⟨hnd, hmem, hstop⟩ := ih
    have ha_not_rest : a ∉ rest.map Prod.snd := fun h =>
      (Finset.notMem_erase a S) (hmem a h)
    refine ⟨List.nodup_cons.mpr ⟨ha_not_rest, hnd⟩, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hr
      · exact ha_mem
      · exact Finset.mem_of_mem_erase (hmem x hr)
    · intro x hx
      obtain ⟨hx_er, hx_not⟩ := hstop x hx
      have hne : x ≠ a := (Finset.mem_erase.mp hx_er).1
      exact ⟨Finset.mem_of_mem_erase hx_er, fun h => by
        rcases List.mem_cons.mp h with rfl | hr
        · exact hne rfl
        · exact hx_not hr⟩
noncomputable def flagVertexMap {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (steps : List (Finset (Fin (n + 1)) × Fin (n + 1)))
    (i : Fin (n + 1)) : V := by
  classical
  exact match steps.find? (fun p => p.2 == i) with
  | some p => faceFoot v β p.1
  | none => v i
set_option maxHeartbeats 5000000 in
lemma flagVertexMap_of_mem_stop {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V)
    {acc : Finset (Fin (n + 1)) → Prop}
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    {stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hvalid : IsValidFlag acc β Finset.univ stop steps)
    {i : Fin (n + 1)} (hi : i ∈ stop) :
    flagVertexMap v β steps i = v i := by
  classical
  have hnot : i ∉ steps.map Prod.snd := (hvalid.deleted_properties.2.2 i hi).2
  have hnone : steps.find? (fun p => p.2 == i) = none := by
    rw [List.find?_eq_none]
    intro p hp hbeq
    have : p.2 = i := by simpa using hbeq
    exact hnot (this ▸ List.mem_map_of_mem (f := Prod.snd) hp)
  simp [flagVertexMap, hnone]
set_option maxHeartbeats 5000000 in
lemma flagVertexMap_of_step {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V)
    {acc : Finset (Fin (n + 1)) → Prop}
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    {stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hvalid : IsValidFlag acc β Finset.univ stop steps)
    {p : Finset (Fin (n + 1)) × Fin (n + 1)} (hp : p ∈ steps) :
    flagVertexMap v β steps p.2 = faceFoot v β p.1 := by
  classical
  have hnd : (steps.map Prod.snd).Nodup := hvalid.deleted_properties.1
  have hfind : ∀ (l : List (Finset (Fin (n + 1)) × Fin (n + 1))),
      (l.map Prod.snd).Nodup → p ∈ l → l.find? (fun q => q.2 == p.2) = some p := by
    intro l
    induction l with
    | nil => intro _ hm; exact absurd hm (List.not_mem_nil)
    | cons hd tl ih =>
      intro hnd' hm
      rw [List.map_cons, List.nodup_cons] at hnd'
      rcases List.mem_cons.mp hm with rfl | htl
      · simp [List.find?]
      · have hne : hd.2 ≠ p.2 := fun heq => hnd'.1 (heq ▸ List.mem_map_of_mem (f := Prod.snd) htl)
        simp [List.find?, beq_false_of_ne hne, ih hnd'.2 htl]
  simp [flagVertexMap, hfind steps hnd hp]
set_option maxHeartbeats 5000000 in
lemma range_flagVertexMap_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V)
    {acc : Finset (Fin (n + 1)) → Prop}
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    {stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hvalid : IsValidFlag acc β Finset.univ stop steps) :
    Set.range (flagVertexMap v β steps) = flagVertices v β stop steps := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i ∈ stop
    · left
      exact ⟨i, hi, (flagVertexMap_of_mem_stop v β hvalid hi).symm⟩
    · right
      have hpart : ∀ {S st : Finset (Fin (n + 1))}
          {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
          IsValidFlag acc β S st stps →
          ∀ y ∈ S, y ∈ st ∨ y ∈ stps.map Prod.snd := by
        intro S st stps hv
        induction hv with
        | stop _ => intro y hy; exact Or.inl hy
        | @step S' st' a rst _ _ _ _ ih =>
          intro y hy
          by_cases hya : y = a
          · exact Or.inr (by simp [hya])
          · rcases ih y (Finset.mem_erase.mpr ⟨hya, hy⟩) with hs | hr
            · exact Or.inl hs
            · exact Or.inr (List.mem_cons_of_mem _ hr)
      rcases hpart hvalid i (Finset.mem_univ i) with hs | hr
      · exact absurd hs hi
      · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hr
        have hfx := flagVertexMap_of_step v β hvalid hp
        rw [hpeq] at hfx
        change flagVertexMap v β steps i ∈ steps.map (fun p => faceFoot v β p.1)
        exact List.mem_map.mpr ⟨p, hp, hfx.symm⟩
  · rintro (⟨i, hi, rfl⟩ | hx)
    · exact ⟨i, flagVertexMap_of_mem_stop v β hvalid hi⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact ⟨p.2, flagVertexMap_of_step v β hvalid hp⟩
set_option maxHeartbeats 5000000 in
lemma affineIndependent_flagVertexMap {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {v : Fin (n + 1) → V} (hv : AffineIndependent ℝ v)
    {acc : Finset (Fin (n + 1)) → Prop}
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    (hβ_zero : ∀ F, ∀ i ∉ F, β F i = 0)
    (hβ_sum : ∀ F, acc F → ∑ i : Fin (n + 1), β F i = 1)
    {stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hvalid : IsValidFlag acc β Finset.univ stop steps) :
    AffineIndependent ℝ (flagVertexMap v β steps) := by
  classical
  rw [affineIndependent_iff]
  intro s g hg0 hgsum
  let c : Fin (n + 1) → ℝ := fun i => if i ∈ s then g i else 0
  have hc_sum : ∑ i : Fin (n + 1), c i = 0 := by
    have : ∑ i : Fin (n + 1), c i = ∑ i ∈ s, g i := by
      calc ∑ i : Fin (n + 1), c i
          = ∑ i ∈ s, c i := (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => if_neg hi).symm
        _ = ∑ i ∈ s, g i := Finset.sum_congr rfl fun i hi => if_pos hi
    rw [this]; exact hg0
  have hc_vec : ∑ i : Fin (n + 1), c i • flagVertexMap v β steps i = 0 := by
    have h1 : ∑ i ∈ s, g i • flagVertexMap v β steps i = 0 := by
      simpa [Finset.weightedVSubOfPoint_apply] using hgsum
    calc ∑ i : Fin (n + 1), c i • flagVertexMap v β steps i
        = ∑ i ∈ s, c i • flagVertexMap v β steps i :=
            (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [c, if_neg hi]).symm
      _ = ∑ i ∈ s, g i • flagVertexMap v β steps i :=
            Finset.sum_congr rfl fun i hi => by simp [c, if_pos hi]
      _ = 0 := h1
  suffices hall : ∀ i : Fin (n + 1), c i = 0 by
    intro i hi; simpa [c, if_pos hi] using hall i
  have haux : ∀ {S st : Finset (Fin (n + 1))}
      {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
      IsValidFlag acc β S st stps →
      (∀ i ∉ S, c i = 0) →
      (∑ i ∈ st, c i • v i) + (∑ p ∈ stps.toFinset, c p.2 • faceFoot v β p.1) = 0 →
      (∑ i ∈ st, c i) + (∑ p ∈ stps.toFinset, c p.2) = 0 →
      ∀ i ∈ S, c i = 0 := by
    intro S st stps hv
    induction hv with
    | @stop S hnot =>
      intro hc_out hvec hsum i hi
      simp only [List.toFinset_nil, Finset.sum_empty, add_zero] at hvec hsum
      have hvec_all : ∑ x : Fin (n + 1), c x • v x = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by rw [hc_out x hx, zero_smul]]
        exact hvec
      have hsum_all : ∑ x : Fin (n + 1), c x = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hc_out x hx]
        exact hsum
      have := (affineIndependent_iff.mp hv) Finset.univ c hsum_all (by
        simpa [Finset.weightedVSubOfPoint_apply, hsum_all] using hvec_all)
      exact this i (Finset.mem_univ i)
    | @step S st a rst hacc ha_S ha_pos hrest ih =>
      intro hc_out hvec hsum
      have ha_not_rst : a ∉ rst.map Prod.snd := fun h =>
        (Finset.notMem_erase a S) (hrest.deleted_properties.2.1 a h)
      have ha_not_st : a ∉ st := fun h =>
        (Finset.notMem_erase a S) (hrest.deleted_properties.2.2 a h).1
      have hnd_step : (S, a) ∉ rst.toFinset := fun h => by
        rw [List.mem_toFinset] at h
        exact ha_not_rst (List.mem_map_of_mem (f := Prod.snd) h)
      have hsub_st : st ⊆ S.erase a := fun x hx => (hrest.deleted_properties.2.2 x hx).1
      have hsub_rst : ∀ p ∈ rst, p.1 ⊆ S.erase a := by
        have hsub_f : ∀ {T st' : Finset (Fin (n + 1))}
            {l : List (Finset (Fin (n + 1)) × Fin (n + 1))},
            IsValidFlag acc β T st' l → ∀ p ∈ l, p.1 ⊆ T := by
          intro T st' l hl
          induction hl with
          | stop _ => intro _ h; simp at h
          | @step T' _ a' _ _ _ _ _ ih' =>
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact Finset.Subset.refl _
            · exact (ih' p hmem).trans (Finset.erase_subset _ _)
        exact hsub_f hrest
      let w : Fin (n + 1) → ℝ := fun x =>
        (if x ∈ st then c x else 0) +
        (∑ p ∈ ((S, a) :: rst).toFinset, c p.2 * β p.1 x)
      have hw_sum : ∑ x : Fin (n + 1), w x = 0 := by
        dsimp only [w]
        rw [Finset.sum_add_distrib]
        have h1 : ∑ x : Fin (n + 1), (if x ∈ st then c x else 0) = ∑ x ∈ st, c x := by
          simp [Finset.sum_ite_mem]
        have h2 : ∑ x : Fin (n + 1), ∑ p ∈ ((S, a) :: rst).toFinset, c p.2 * β p.1 x =
            ∑ p ∈ ((S, a) :: rst).toFinset, c p.2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [← Finset.mul_sum]
          have hp_acc : acc p.1 := by
            have hvalid_acc : ∀ {T st' : Finset (Fin (n + 1))}
                {l : List (Finset (Fin (n + 1)) × Fin (n + 1))},
                IsValidFlag acc β T st' l → ∀ q ∈ l, acc q.1 := by
              intro T st' l hl
              induction hl with
              | stop _ => intro _ h; simp at h
              | step ha' _ _ _ ih' =>
                intro q hq
                rcases List.mem_cons.mp hq with rfl | hm
                · exact ha'
                · exact ih' q hm
            exact hvalid_acc (IsValidFlag.step hacc ha_S ha_pos hrest) p (List.mem_toFinset.mp hp)
          rw [hβ_sum p.1 hp_acc, mul_one]
        rw [h1, h2]; exact hsum
      have hw_vec : ∑ x : Fin (n + 1), w x • v x = 0 := by
        dsimp only [w]
        simp_rw [add_smul, Finset.sum_add_distrib]
        have h1 : ∑ x : Fin (n + 1), (if x ∈ st then c x else 0) • v x = ∑ x ∈ st, c x • v x := by
          simp_rw [ite_smul, zero_smul]; simp [Finset.sum_ite_mem]
        have h2 : ∑ x : Fin (n + 1), (∑ p ∈ ((S, a) :: rst).toFinset, c p.2 * β p.1 x) • v x =
            ∑ p ∈ ((S, a) :: rst).toFinset, c p.2 • faceFoot v β p.1 := by
          simp_rw [Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [faceFoot]; rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun x _ => by rw [smul_smul]
        rw [h1, h2]; exact hvec
      have hw_zero : ∀ x : Fin (n + 1), w x = 0 := by
        have := (affineIndependent_iff.mp hv) Finset.univ w hw_sum (by
          simpa [Finset.weightedVSubOfPoint_apply, hw_sum] using hw_vec)
        exact fun x => this x (Finset.mem_univ x)
      have hwa : w a = c a * β S a := by
        dsimp only [w]
        rw [if_neg ha_not_st, zero_add]
        rw [List.toFinset_cons, Finset.sum_insert hnd_step]
        have hrest_zero : ∑ p ∈ rst.toFinset, c p.2 * β p.1 a = 0 :=
          Finset.sum_eq_zero fun p hp => by
            have ha_not_p : a ∉ p.1 := fun h =>
              (Finset.notMem_erase a S) (hsub_rst p (List.mem_toFinset.mp hp) h)
            rw [hβ_zero p.1 a ha_not_p, mul_zero]
        rw [hrest_zero, add_zero]
      have hca_zero : c a = 0 := (mul_eq_zero.mp (hwa ▸ hw_zero a)).resolve_right ha_pos.ne'
      have hc_out_er : ∀ x ∉ S.erase a, c x = 0 := by
        intro x hx
        by_cases hxa : x = a
        · exact hxa ▸ hca_zero
        · exact hc_out x fun hS => hx (Finset.mem_erase.mpr ⟨hxa, hS⟩)
      have hvec_er : (∑ x ∈ st, c x • v x) + (∑ p ∈ rst.toFinset, c p.2 • faceFoot v β p.1) = 0 := by
        rw [List.toFinset_cons, Finset.sum_insert hnd_step, hca_zero, zero_smul, zero_add] at hvec
        exact hvec
      have hsum_er : (∑ x ∈ st, c x) + (∑ p ∈ rst.toFinset, c p.2) = 0 := by
        rw [List.toFinset_cons, Finset.sum_insert hnd_step, hca_zero, zero_add] at hsum
        exact hsum
      intro i hi
      by_cases hia : i = a
      · exact hia ▸ hca_zero
      · exact ih hc_out_er hvec_er hsum_er i (Finset.mem_erase.mpr ⟨hia, hi⟩)
  have hpart : ∀ i : Fin (n + 1), i ∈ stop ∨ i ∈ steps.map Prod.snd := by
    intro i
    have haux_p : ∀ {S st : Finset (Fin (n + 1))}
        {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
        IsValidFlag acc β S st stps → ∀ y ∈ S, y ∈ st ∨ y ∈ stps.map Prod.snd := by
      intro S st stps hv
      induction hv with
      | stop _ => intro y hy; exact Or.inl hy
      | @step _ _ a _ _ _ _ _ ih =>
        intro y hy
        by_cases hya : y = a
        · exact Or.inr (by simp [hya])
        · rcases ih y (Finset.mem_erase.mpr ⟨hya, hy⟩) with hs | hr
          · exact Or.inl hs
          · exact Or.inr (List.mem_cons_of_mem _ hr)
    exact haux_p hvalid i (Finset.mem_univ i)
  have hdisj : Disjoint stop (steps.map Prod.snd).toFinset := by
    rw [Finset.disjoint_left]
    intro i hi hmap
    exact (hvalid.deleted_properties.2.2 i hi).2 (List.mem_toFinset.mp hmap)
  have hmap_eq : (steps.map Prod.snd).toFinset = steps.toFinset.image Prod.snd := by
    ext i; simp [List.mem_toFinset, Finset.mem_image]
  have hsnd_inj : Set.InjOn Prod.snd (steps.toFinset : Set (Finset (Fin (n + 1)) × Fin (n + 1))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := List.mem_toFinset.mp hp₁
    have h2 := List.mem_toFinset.mp hp₂
    have hnd := hvalid.deleted_properties.1
    have huniq : ∀ (l : List (Finset (Fin (n + 1)) × Fin (n + 1))),
        (l.map Prod.snd).Nodup → p₁ ∈ l → p₂ ∈ l → p₁.2 = p₂.2 → p₁ = p₂ := by
      intro l
      induction l with
      | nil => intro _ hm; exact absurd hm List.not_mem_nil
      | cons hd tl ih =>
        intro hnd' hm₁ hm₂ h
        rw [List.map_cons, List.nodup_cons] at hnd'
        rcases List.mem_cons.mp hm₁ with rfl | ht₁ <;> rcases List.mem_cons.mp hm₂ with rfl | ht₂
        · rfl
        · exact absurd (h ▸ List.mem_map_of_mem (f := Prod.snd) ht₂) hnd'.1
        · exact absurd (h.symm ▸ List.mem_map_of_mem (f := Prod.snd) ht₁) hnd'.1
        · exact ih hnd'.2 ht₁ ht₂ h
    exact huniq steps hnd h1 h2 heq
  have huniv_eq : (Finset.univ : Finset (Fin (n + 1))) = stop ∪ steps.toFinset.image Prod.snd := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, List.mem_toFinset, true_iff]
    rcases hpart i with h | h
    · exact Or.inl h
    · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp h
      exact Or.inr ⟨p, hp, hpeq⟩
  have hdisj' : Disjoint stop (steps.toFinset.image Prod.snd) := by rwa [← hmap_eq]
  have hsum_split : (∑ i ∈ stop, c i) + (∑ p ∈ steps.toFinset, c p.2) = 0 := by
    calc (∑ i ∈ stop, c i) + (∑ p ∈ steps.toFinset, c p.2)
        = (∑ i ∈ stop, c i) + (∑ i ∈ steps.toFinset.image Prod.snd, c i) := by
            rw [Finset.sum_image hsnd_inj]
      _ = ∑ i ∈ stop ∪ steps.toFinset.image Prod.snd, c i := (Finset.sum_union hdisj').symm
      _ = ∑ i : Fin (n + 1), c i := by rw [← huniv_eq]
      _ = 0 := hc_sum
  have hvec_split : (∑ i ∈ stop, c i • v i) + (∑ p ∈ steps.toFinset, c p.2 • faceFoot v β p.1) = 0 := by
    calc (∑ i ∈ stop, c i • v i) + (∑ p ∈ steps.toFinset, c p.2 • faceFoot v β p.1)
        = (∑ i ∈ stop, c i • flagVertexMap v β steps i) +
          (∑ p ∈ steps.toFinset, c p.2 • flagVertexMap v β steps p.2) := by
            congr 1
            · exact Finset.sum_congr rfl fun i hi => by rw [flagVertexMap_of_mem_stop v β hvalid hi]
            · exact Finset.sum_congr rfl fun p hp => by
                rw [flagVertexMap_of_step v β hvalid (List.mem_toFinset.mp hp)]
      _ = (∑ i ∈ stop, c i • flagVertexMap v β steps i) +
          (∑ i ∈ steps.toFinset.image Prod.snd, c i • flagVertexMap v β steps i) := by
            rw [Finset.sum_image hsnd_inj]
      _ = ∑ i ∈ stop ∪ steps.toFinset.image Prod.snd, c i • flagVertexMap v β steps i :=
            (Finset.sum_union hdisj').symm
      _ = ∑ i : Fin (n + 1), c i • flagVertexMap v β steps i := by rw [← huniv_eq]
      _ = 0 := hc_vec
  exact fun i => haux hvalid (fun x hx => absurd (Finset.mem_univ x) hx) hvec_split hsum_split i (Finset.mem_univ i)
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
def HasRelOrthoDissection {d m : ℕ} (S : Set (E d)) : Prop :=
  ∃ (k : ℕ) (w : Fin k → Fin (m + 1) → E d),
    (∀ i, IsOrthoschemeIn m (convexHull ℝ (Set.range (w i)))) ∧
    (∀ i, AffineIndependent ℝ (w i)) ∧
    (⋃ i, convexHull ℝ (Set.range (w i))) = S ∧
    ∀ i j, i ≠ j →
      Disjoint (intrinsicInterior ℝ (convexHull ℝ (Set.range (w i))))
               (intrinsicInterior ℝ (convexHull ℝ (Set.range (w j))))
set_option maxHeartbeats 5000000 in
lemma foot_step_orth {d n : ℕ} (v : Fin (n + 1) → E d)
    (x : E d)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    {F₁ F₂ : Finset (Fin (n + 1))} (hsub : F₂ ⊆ F₁)
    (horth₁ : ∀ a ∈ F₁, ∀ b ∈ F₁, ⟪x - faceFoot v β F₁, v a - v b⟫ = 0)
    (horth₂ : ∀ a ∈ F₂, ∀ b ∈ F₂, ⟪x - faceFoot v β F₂, v a - v b⟫ = 0)
    {a b : Fin (n + 1)} (ha : a ∈ F₂) (hb : b ∈ F₂) :
    ⟪faceFoot v β F₁ - faceFoot v β F₂, v a - v b⟫ = 0 := by
  have heq : faceFoot v β F₁ - faceFoot v β F₂ =
      (x - faceFoot v β F₂) - (x - faceFoot v β F₁) := by abel
  rw [heq, inner_sub_left, horth₂ a ha b hb, horth₁ a (hsub ha) b (hsub hb), sub_self]
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma isOrthoschemeIn_of_ortho_steps' {d m : ℕ} (w : Fin (m + 1) → E d)
    (hne : ∀ i : Fin m, w i.succ - w i.castSucc ≠ 0)
    (horth : ∀ i j : Fin m, i ≠ j →
      ⟪w i.succ - w i.castSucc, w j.succ - w j.castSucc⟫ = 0) :
    IsOrthoschemeIn m (convexHull ℝ (Set.range w)) :=
  ⟨w, hne, horth, rfl⟩
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma intrinsicInterior_subset_of_affineSpan_eq {d : ℕ} {S T : Set (E d)}
    (hsub : S ⊆ T) (hspan : affineSpan ℝ S = affineSpan ℝ T) :
    intrinsicInterior ℝ S ⊆ intrinsicInterior ℝ T := by
  intro x hx
  rw [mem_intrinsicInterior] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨U, hUsub, hUopen, hyU⟩ := mem_interior.mp hy
  rw [isOpen_induced_iff] at hUopen
  obtain ⟨V, hVopen, hVeq⟩ := hUopen
  refine ⟨⟨y.val, hspan ▸ y.property⟩, mem_interior.mpr ?_, rfl⟩
  refine ⟨Subtype.val ⁻¹' V, ?_, hVopen.preimage continuous_subtype_val, ?_⟩
  · intro z hz
    have hzS : (⟨z.val, hspan.symm ▸ z.property⟩ : affineSpan ℝ S) ∈ U := by
      rw [← hVeq]; exact hz
    exact hsub (hUsub hzS)
  · have : y ∈ Subtype.val ⁻¹' V := by rwa [hVeq]
    exact this
set_option maxHeartbeats 5000000 in
lemma mem_convexHull_range_iff_weights {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V) {x : V} :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : Fin (n + 1) → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∑ i : Fin (n + 1), w i = 1) ∧ ∑ i : Fin (n + 1), w i • v i = x := by
  constructor
  · intro hx
    obtain ⟨ι, _hfin, c, z, hc_nn, hc_sum, hz_mem, rfl⟩ := (mem_convexHull_iff_exists_fintype).mp hx
    let idx : ι → Fin (n + 1) := fun j => (hz_mem j).choose
    have hidx : ∀ j, v (idx j) = z j := fun j => (hz_mem j).choose_spec
    let w : Fin (n + 1) → ℝ := fun i => ∑ j : ι, if idx j = i then c j else 0
    refine ⟨w, fun i => Finset.sum_nonneg fun j _ => by split_ifs; exact hc_nn j; exact le_rfl, ?_, ?_⟩
    · dsimp only [w]; rw [Finset.sum_comm]
      calc ∑ j : ι, ∑ i : Fin (n + 1), (if idx j = i then c j else 0)
          = ∑ j : ι, c j := Finset.sum_congr rfl fun j _ => by simp
        _ = 1 := hc_sum
    · dsimp only [w]
      calc ∑ i : Fin (n + 1), (∑ j : ι, if idx j = i then c j else 0) • v i
          = ∑ i : Fin (n + 1), ∑ j : ι, (if idx j = i then c j else 0) • v i :=
              Finset.sum_congr rfl fun i _ => Finset.sum_smul
        _ = ∑ j : ι, ∑ i : Fin (n + 1), (if idx j = i then c j else 0) • v i := Finset.sum_comm
        _ = ∑ j : ι, c j • v (idx j) := Finset.sum_congr rfl fun j _ => by simp [ite_smul]
        _ = ∑ j : ι, c j • z j := Finset.sum_congr rfl fun j _ => by rw [hidx j]
  · rintro ⟨w, hw_nn, hw_sum, rfl⟩
    have := Finset.centerMass_mem_convexHull (Finset.univ : Finset (Fin (n + 1))) (w := w) (z := v)
      (fun i _ => hw_nn i) (by rw [hw_sum]; exact zero_lt_one)
      (fun i _ => Set.mem_range_self i)
    simpa [Finset.centerMass, hw_sum] using this
set_option maxHeartbeats 5000000 in
lemma mem_intrinsicInterior_simplex_pos {d m : ℕ} {w : Fin (m + 1) → E d}
    (hw : AffineIndependent ℝ w) {x : E d}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range w))) :
    ∃ α : Fin (m + 1) → ℝ,
      (∀ i, 0 < α i) ∧ (∑ i : Fin (m + 1), α i = 1) ∧ ∑ i : Fin (m + 1), α i • w i = x := by
  have hx_hull : x ∈ convexHull ℝ (Set.range w) := intrinsicInterior_subset hx
  obtain ⟨α, hα_nn, hα_sum, hα_eq⟩ := (mem_convexHull_range_iff_weights w).mp hx_hull
  refine ⟨α, ?_, hα_sum, hα_eq⟩
  intro i₀
  by_contra hnotpos
  have hα0 : α i₀ = 0 := le_antisymm (le_of_not_gt hnotpos) (hα_nn i₀)
  rw [mem_intrinsicInterior] at hx
  obtain ⟨y, hy_int, hy_eq⟩ := hx
  obtain ⟨U, hUsub, hUopen, hyU⟩ := mem_interior.mp hy_int
  have hwy : w i₀ ∈ affineSpan ℝ (convexHull ℝ (Set.range w)) :=
    subset_affineSpan ℝ _ (subset_convexHull ℝ _ (Set.mem_range_self i₀))
  let γ : ℝ → affineSpan ℝ (convexHull ℝ (Set.range w)) := fun t =>
    ⟨(1 + t) • x - t • w i₀, by
      have h1 : x = y.val := hy_eq.symm
      rw [h1]
      have hlin : (1 + t) • y.val - t • w i₀ = t • (y.val - w i₀) + y.val := by module
      rw [hlin]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ t (AffineSubspace.vsub_mem_direction y.property hwy)) y.property⟩
  have hγ_cont : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  have hγ0 : γ 0 = y := by ext; simp [γ, hy_eq]
  have hmem_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγ_cont.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hUopen.mem_nhds hyU)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hmem_nhds
  let t := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp [t]; linarith
  have hγt_mem : (γ t).val ∈ convexHull ℝ (Set.range w) := hUsub (hδ ht_dist)
  obtain ⟨β, hβ_nn, hβ_sum, hβ_eq⟩ := (mem_convexHull_range_iff_weights w).mp hγt_mem
  let c : Fin (m + 1) → ℝ := fun i => β i - ((1 + t) * α i - if i = i₀ then t else 0)
  have hc_sum : ∑ i : Fin (m + 1), c i = 0 := by
    dsimp only [c]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hβ_sum, hα_sum]
    simp
  have hc_vec : ∑ i : Fin (m + 1), c i • w i = 0 := by
    dsimp only [c]
    simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hβ_eq, hα_eq]
    dsimp [γ]; exact sub_self _
  have hc_zero : ∀ i : Fin (m + 1), c i = 0 := fun i =>
    (affineIndependent_iff.mp hw) Finset.univ c hc_sum
      (by simpa [Finset.weightedVSubOfPoint_apply, hc_sum] using hc_vec) i (Finset.mem_univ i)
  have hβi₀ : β i₀ = -t := by
    have := hc_zero i₀; dsimp only [c] at this
    rw [hα0] at this; simp at this; linarith
  linarith [hβ_nn i₀]
set_option maxHeartbeats 5000000 in
lemma partial_coning_flag_disjoint_int {d n : ℕ}
    {v : Fin (n + 1) → E d} (hv : AffineIndependent ℝ v)
    (acc : Finset (Fin (n + 1)) → Prop)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (hβ_nonneg : ∀ F, acc F → ∀ i ∈ F, 0 ≤ β F i)
    (hβ_zero : ∀ F, ∀ i ∉ F, β F i = 0)
    (hβ_sum : ∀ F, acc F → ∑ i : Fin (n + 1), β F i = 1)
    {stop₁ stop₂ : Finset (Fin (n + 1))}
    {steps₁ steps₂ : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (h₁ : IsValidFlag acc β Finset.univ stop₁ steps₁)
    (h₂ : IsValidFlag acc β Finset.univ stop₂ steps₂)
    (hcover_del₁ : ∀ i : Fin (n + 1), i ∉ stop₁ → i ∈ steps₁.map Prod.snd)
    (hcover_del₂ : ∀ i : Fin (n + 1), i ∉ stop₂ → i ∈ steps₂.map Prod.snd)
    (hne : (stop₁, steps₁) ≠ (stop₂, steps₂)) :
    Disjoint
      (intrinsicInterior ℝ (convexHull ℝ (Set.range (flagVertexMap v β steps₁))))
      (intrinsicInterior ℝ (convexHull ℝ (Set.range (flagVertexMap v β steps₂)))) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have haff₁ : AffineIndependent ℝ (flagVertexMap v β steps₁) :=
    affineIndependent_flagVertexMap hv hβ_zero hβ_sum h₁
  have haff₂ : AffineIndependent ℝ (flagVertexMap v β steps₂) :=
    affineIndependent_flagVertexMap hv hβ_zero hβ_sum h₂
  obtain ⟨α₁, hα₁_pos, hα₁_sum, hα₁_eq⟩ := mem_intrinsicInterior_simplex_pos haff₁ hx₁
  obtain ⟨α₂, hα₂_pos, hα₂_sum, hα₂_eq⟩ := mem_intrinsicInterior_simplex_pos haff₂ hx₂
  have hsplit : ∀ {stop : Finset (Fin (n + 1))}
      {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
      (hvflag : IsValidFlag acc β Finset.univ stop steps)
      (hcover_del : ∀ i : Fin (n + 1), i ∉ stop → i ∈ steps.map Prod.snd)
      (α : Fin (n + 1) → ℝ) (hα_pos : ∀ i, 0 < α i) (hα_sum : ∑ i, α i = 1),
      ∃ (t : Fin steps.length → ℝ) (s : Fin (n + 1) → ℝ),
        (∀ r, 0 < t r) ∧
        (∀ i ∈ stop, 0 < s i) ∧ (∀ i ∉ stop, s i = 0) ∧
        (∑ r, t r) + (∑ i, s i) = 1 ∧
        (∑ r : Fin steps.length, t r • faceFoot v β (steps.get r).1) + ∑ i, s i • v i =
          ∑ i : Fin (n + 1), α i • flagVertexMap v β steps i := by
    intro stop steps hvflag hcover_del α hα_pos hα_sum
    have hdel := hvflag.deleted_properties
    let t : Fin steps.length → ℝ := fun r => α (steps.get r).2
    let s : Fin (n + 1) → ℝ := fun i => if i ∈ stop then α i else 0
    have hmem_del : ∀ i : Fin (n + 1),
        i ∈ stop ∨ ∃ r : Fin steps.length, (steps.get r).2 = i := by
      intro i
      by_cases hi : i ∈ stop
      · exact Or.inl hi
      · right
        obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp (hcover_del i hi)
        obtain ⟨r, hr⟩ := List.mem_iff_get.mp hp
        exact ⟨r, by rw [hr, hpeq]⟩
    have hdisj : ∀ r : Fin steps.length, (steps.get r).2 ∉ stop := fun r hr =>
      (hdel.2.2 _ hr).2 (List.mem_map.mpr ⟨steps.get r, List.get_mem _ _, rfl⟩)
    have hnodup : Function.Injective (fun r : Fin steps.length => (steps.get r).2) := by
      intro r₁ r₂ heq
      have hnd : (steps.map Prod.snd).Nodup := hdel.1
      have hget : ∀ r : Fin steps.length,
          (steps.map Prod.snd).get (r.cast (by simp)) = (steps.get r).2 := fun r => by simp
      have hcast : (steps.map Prod.snd).get (r₁.cast (by simp)) =
          (steps.map Prod.snd).get (r₂.cast (by simp)) := by
        rw [hget r₁, hget r₂]; exact heq
      have hfin := hnd.get_inj_iff.mp hcast
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    refine ⟨t, s, fun r => hα_pos _, fun i hi => by simp [s, hi, hα_pos i],
      fun i hi => by simp [s, hi], ?_, ?_⟩
    · have hsum_split : ∑ i : Fin (n + 1), α i =
          (∑ r : Fin steps.length, α (steps.get r).2) + ∑ i ∈ stop, α i := by
        rw [← Finset.sum_image (f := α) (s := Finset.univ) (g := fun r : Fin steps.length => (steps.get r).2)
              (fun a _ b _ h => hnodup h),
            ← Finset.sum_union (by
              rw [Finset.disjoint_left]
              intro x hx₁ hx₂
              obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx₁
              exact hdisj r hx₂)]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
        exact (hmem_del i).symm
      have hs_sum : ∑ i : Fin (n + 1), s i = ∑ i ∈ stop, α i := by
        dsimp [s]; simp [Finset.sum_ite_mem]
      change (∑ r : Fin steps.length, α (steps.get r).2) + ∑ i, s i = 1
      linarith
    · have hvec_split : ∑ i : Fin (n + 1), α i • flagVertexMap v β steps i =
          (∑ r : Fin steps.length, α (steps.get r).2 • flagVertexMap v β steps (steps.get r).2) +
          ∑ i ∈ stop, α i • flagVertexMap v β steps i := by
        rw [← Finset.sum_image (f := fun i => α i • flagVertexMap v β steps i)
              (s := Finset.univ) (g := fun r : Fin steps.length => (steps.get r).2)
              (fun a _ b _ h => hnodup h),
            ← Finset.sum_union (by
              rw [Finset.disjoint_left]
              intro x hx₁ hx₂
              obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx₁
              exact hdisj r hx₂)]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
        exact (hmem_del i).symm
      rw [hvec_split]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        have hval := flagVertexMap_of_step v β hvflag (List.get_mem steps r)
        rw [hval]
      · have hs_vec : ∑ i : Fin (n + 1), s i • v i = ∑ i ∈ stop, α i • v i := by
          dsimp [s]; simp [ite_smul, Finset.sum_ite_mem]
        rw [hs_vec]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [flagVertexMap_of_mem_stop v β hvflag hi]
  obtain ⟨t₁, s₁, ht₁, hs₁_pos, hs₁_out, hsum₁, heq₁⟩ := hsplit h₁ hcover_del₁ α₁ hα₁_pos hα₁_sum
  obtain ⟨t₂, s₂, ht₂, hs₂_pos, hs₂_out, hsum₂, heq₂⟩ := hsplit h₂ hcover_del₂ α₂ hα₂_pos hα₂_sum
  have hsame := partial_coning_disjoint_aux hv acc β hβ_nonneg hβ_zero hβ_sum h₁ h₂
    ht₁ hs₁_pos hs₁_out ht₂ hs₂_pos hs₂_out hsum₁ hsum₂ (by rw [heq₁, heq₂, hα₁_eq, hα₂_eq])
  exact hne (Prod.ext hsame.2 hsame.1)
set_option maxHeartbeats 5000000 in
lemma hasRelOrthoDissection_of_cover_disjoint {d m ι : ℕ} {S : Set (E d)}
    (P : Fin ι → Set (E d))
    (hdim : ∀ a, Module.finrank ℝ (affineSpan ℝ (P a)).direction = m)
    (hcov : ⋃ a, P a = S)
    (hdisj : ∀ a b, a ≠ b → Disjoint (intrinsicInterior ℝ (P a)) (intrinsicInterior ℝ (P b)))
    (hdis : ∀ a, HasRelOrthoDissection (m := m) (P a)) :
    HasRelOrthoDissection (m := m) S := by
  choose k T hT_ortho hT_aff hT_cov hT_disj using hdis
  let idx := Σ a : Fin ι, Fin (k a)
  let e : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
  have hspan_eq : ∀ a b, affineSpan ℝ (convexHull ℝ (Set.range (T a b))) = affineSpan ℝ (P a) := by
    intro a b
    have hsub : convexHull ℝ (Set.range (T a b)) ⊆ P a := by
      rw [← hT_cov a]
      exact Set.subset_iUnion (fun i => convexHull ℝ (Set.range (T a i))) b
    have hle := affineSpan_mono ℝ hsub
    have hfin₁ : Module.finrank ℝ (affineSpan ℝ (convexHull ℝ (Set.range (T a b)))).direction = m := by
      rw [affineSpan_convexHull, direction_affineSpan]
      have hcard := (hT_aff a b).finrank_vectorSpan (Fintype.card_fin (m + 1))
      simpa using hcard
    have hdir_le : (affineSpan ℝ (convexHull ℝ (Set.range (T a b)))).direction ≤
        (affineSpan ℝ (P a)).direction :=
      AffineSubspace.direction_le hle
    have hdir_eq : (affineSpan ℝ (convexHull ℝ (Set.range (T a b)))).direction =
        (affineSpan ℝ (P a)).direction :=
      Submodule.eq_of_le_of_finrank_eq hdir_le (by rw [hfin₁, hdim a])
    have hne_T : (convexHull ℝ (Set.range (T a b))).Nonempty :=
      ⟨T a b 0, subset_convexHull ℝ _ (Set.mem_range_self 0)⟩
    obtain ⟨x₀, hx₀⟩ := hne_T
    exact AffineSubspace.ext_of_direction_eq hdir_eq
      ⟨x₀, subset_affineSpan ℝ _ hx₀, subset_affineSpan ℝ _ (hsub hx₀)⟩
  refine ⟨Fintype.card idx, fun j => T (e j).1 (e j).2,
    fun j => hT_ortho _ _, fun j => hT_aff _ _, ?_, ?_⟩
  · ext x; constructor
    · rintro ⟨_, ⟨j, rfl⟩, hx⟩
      rw [← hcov]
      exact Set.mem_iUnion.mpr ⟨(e j).1, hT_cov _ ▸ Set.mem_iUnion.mpr ⟨(e j).2, hx⟩⟩
    · intro hx
      rw [← hcov] at hx
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
      rw [← hT_cov a] at ha
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp ha
      refine Set.mem_iUnion.mpr ⟨e.symm ⟨a, b⟩, ?_⟩
      change x ∈ convexHull ℝ (Set.range (T (e (e.symm ⟨a, b⟩)).1 (e (e.symm ⟨a, b⟩)).2))
      rw [e.apply_symm_apply]; exact hb
  · intro j₁ j₂ hne
    have hne' : e j₁ ≠ e j₂ := fun h => hne (e.injective h)
    by_cases ha : (e j₁).1 = (e j₂).1
    · rcases he₁ : e j₁ with ⟨a₁, b₁⟩
      rcases he₂ : e j₂ with ⟨a₂, b₂⟩
      rw [he₁, he₂] at ha hne'
      dsimp at ha; subst ha
      have hb : b₁ ≠ b₂ := fun h => hne' (by subst h; rfl)
      change Disjoint
        (intrinsicInterior ℝ (convexHull ℝ (Set.range (T (e j₁).1 (e j₁).2))))
        (intrinsicInterior ℝ (convexHull ℝ (Set.range (T (e j₂).1 (e j₂).2))))
      rw [he₁, he₂]
      exact hT_disj a₁ b₁ b₂ hb
    · have hsub₁ : convexHull ℝ (Set.range (T (e j₁).1 (e j₁).2)) ⊆ P (e j₁).1 := by
        rw [← hT_cov (e j₁).1]
        exact Set.subset_iUnion (fun i => convexHull ℝ (Set.range (T (e j₁).1 i))) (e j₁).2
      have hsub₂ : convexHull ℝ (Set.range (T (e j₂).1 (e j₂).2)) ⊆ P (e j₂).1 := by
        rw [← hT_cov (e j₂).1]
        exact Set.subset_iUnion (fun i => convexHull ℝ (Set.range (T (e j₂).1 i))) (e j₂).2
      exact (hdisj _ _ ha).mono
        (intrinsicInterior_subset_of_affineSpan_eq hsub₁ (hspan_eq _ _))
        (intrinsicInterior_subset_of_affineSpan_eq hsub₂ (hspan_eq _ _))
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma isValidFlag_cover_del_aux {n : ℕ}
    {acc : Finset (Fin (n + 1)) → Prop}
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    {S stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hv : IsValidFlag acc β S stop steps) :
    ∀ i ∈ S, i ∉ stop → i ∈ steps.map Prod.snd := by
  induction hv with
  | stop _ =>
    intro i hi hnot; exact (hnot hi).elim
  | @step S stop a rest _ ha_mem _ hrest ih =>
    intro i hi hnot
    by_cases hia : i = a
    · subst hia; simp
    · simp [ih i (Finset.mem_erase.mpr ⟨hia, hi⟩) hnot]
set_option maxHeartbeats 5000000 in
lemma isValidFlag_cover_del {n : ℕ}
    {acc : Finset (Fin (n + 1)) → Prop}
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    {stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hv : IsValidFlag acc β Finset.univ stop steps) :
    ∀ i : Fin (n + 1), i ∉ stop → i ∈ steps.map Prod.snd :=
  fun i hi => isValidFlag_cover_del_aux hv i (Finset.mem_univ i) hi
set_option maxHeartbeats 5000000 in
lemma hasRelOrthoDissection_of_partial_coning {d n : ℕ}
    {v : Fin (n + 1) → E d} (hv : AffineIndependent ℝ v)
    (acc : Finset (Fin (n + 1)) → Prop)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (hβ_nonneg : ∀ F, acc F → ∀ i ∈ F, 0 ≤ β F i)
    (hβ_zero : ∀ F, ∀ i ∉ F, β F i = 0)
    (hβ_sum : ∀ F, acc F → ∑ i : Fin (n + 1), β F i = 1)
    {ι : ℕ}
    (flags : Fin ι → Finset (Fin (n + 1)) × List (Finset (Fin (n + 1)) × Fin (n + 1)))
    (hvalid : ∀ a, IsValidFlag acc β Finset.univ (flags a).1 (flags a).2)
    (hinj : Function.Injective flags)
    (hcomplete : ∀ stop steps, IsValidFlag acc β Finset.univ stop steps → ∃ a, flags a = (stop, steps))
    (hdis : ∀ a, HasRelOrthoDissection (m := n)
      (convexHull ℝ (Set.range (flagVertexMap v β (flags a).2)))) :
    HasRelOrthoDissection (m := n) (convexHull ℝ (Set.range v)) := by
  let P : Fin ι → Set (E d) := fun a => convexHull ℝ (Set.range (flagVertexMap v β (flags a).2))
  have hsub_all : ∀ a, P a ⊆ convexHull ℝ (Set.range v) := by
    intro a
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨i, rfl⟩
    have hmem_range := range_flagVertexMap_eq v β (hvalid a)
    have : flagVertexMap v β (flags a).2 i ∈ flagVertices v β (flags a).1 (flags a).2 := by
      rw [← hmem_range]; exact Set.mem_range_self i
    rcases this with ⟨j, _, hj⟩ | hstep
    · rw [← hj]; exact subset_convexHull ℝ _ (Set.mem_range_self j)
    · obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp hstep
      rw [← hp_eq]
      have hacc : acc p.1 := by
        have hstep_acc : ∀ {S stop steps}, IsValidFlag acc β S stop steps →
            ∀ q ∈ steps, acc q.1 := by
          intro S stop steps hv'
          induction hv' with
          | stop _ => intro q hq; cases hq
          | step hacc _ _ _ ih =>
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hr
            · exact hacc
            · exact ih q hr
        exact hstep_acc (hvalid a) p hp
      have := Finset.centerMass_mem_convexHull (Finset.univ : Finset (Fin (n + 1))) (w := β p.1) (z := v)
        (fun i _ => by
          by_cases hi : i ∈ p.1
          · exact hβ_nonneg p.1 hacc i hi
          · rw [hβ_zero p.1 i hi])
        (by rw [hβ_sum p.1 hacc]; exact zero_lt_one)
        (fun i _ => Set.mem_range_self i)
      simpa [Finset.centerMass, hβ_sum p.1 hacc, faceFoot] using this
  have hdim : ∀ a, Module.finrank ℝ (affineSpan ℝ (P a)).direction = n := by
    intro a
    have haff : AffineIndependent ℝ (flagVertexMap v β (flags a).2) :=
      affineIndependent_flagVertexMap hv hβ_zero hβ_sum (hvalid a)
    rw [show P a = convexHull ℝ (Set.range (flagVertexMap v β (flags a).2)) from rfl,
      affineSpan_convexHull, direction_affineSpan]
    simpa using haff.finrank_vectorSpan (Fintype.card_fin (n + 1))
  have hcov : ⋃ a, P a = convexHull ℝ (Set.range v) := by
    ext x; constructor
    · rintro ⟨_, ⟨a, rfl⟩, hx⟩; exact hsub_all a hx
    · intro hx
      obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := (mem_convexHull_range_iff_weights v).mp hx
      obtain ⟨stop, steps, t, s, hvf, ht_nn, hs_nn, hs_out, hts_sum, hxe⟩ :=
        partial_coning_cover_aux v acc β hβ_nonneg hβ_zero hβ_sum
          (Finset.univ : Finset (Fin (n + 1))).card Finset.univ w rfl
          (fun i _ => hw_nn i) (fun i hi => (hi (Finset.mem_univ i)).elim) hw_sum
      obtain ⟨a, ha⟩ := hcomplete stop steps hvf
      refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      change x ∈ convexHull ℝ (Set.range (flagVertexMap v β (flags a).2))
      rw [ha, ← hw_eq, hxe]
      let c : Fin steps.length ⊕ Fin (n + 1) → ℝ := Sum.elim t s
      let z : Fin steps.length ⊕ Fin (n + 1) → E d :=
        Sum.elim (fun r => faceFoot v β (steps.get r).1) v
      have hc_nn : ∀ q, 0 ≤ c q := fun q => by
        cases q with
        | inl r => exact ht_nn r
        | inr i =>
          dsimp [c]
          by_cases hi : i ∈ stop
          · exact hs_nn i hi
          · rw [hs_out i hi]
      have hc_sum : ∑ q, c q = 1 := by
        rw [Fintype.sum_sum_type]; exact hts_sum
      have hz_mem : ∀ q, c q ≠ 0 → z q ∈ convexHull ℝ (Set.range (flagVertexMap v β steps)) := by
        intro q hq
        refine subset_convexHull ℝ _ ?_
        cases q with
        | inl r =>
          exact ⟨(steps.get r).2, flagVertexMap_of_step v β hvf (List.get_mem steps r)⟩
        | inr i =>
          have hi : i ∈ stop := by
            by_contra hnot; exact hq (hs_out i hnot)
          exact ⟨i, flagVertexMap_of_mem_stop v β hvf hi⟩
      let supp : Finset (Fin steps.length ⊕ Fin (n + 1)) := Finset.univ.filter (fun q => c q ≠ 0)
      have hsupp_sum : ∑ q ∈ supp, c q = 1 := by
        rw [Finset.sum_filter]
        calc ∑ q, (if c q ≠ 0 then c q else 0)
            = ∑ q, c q := Finset.sum_congr rfl fun q _ => by
                split_ifs with h; exact rfl; exact (not_not.mp h).symm
          _ = 1 := hc_sum
      have hsupp_vec : ∑ q ∈ supp, c q • z q =
          (∑ r : Fin steps.length, t r • faceFoot v β (steps.get r).1) +
          ∑ i : Fin (n + 1), s i • v i := by
        rw [Finset.sum_filter]
        calc ∑ q, (if c q ≠ 0 then c q • z q else 0)
            = ∑ q, c q • z q := Finset.sum_congr rfl fun q _ => by
                split_ifs with h; exact rfl; rw [not_not.mp h, zero_smul]
          _ = (∑ r : Fin steps.length, t r • faceFoot v β (steps.get r).1) +
              ∑ i : Fin (n + 1), s i • v i := by rw [Fintype.sum_sum_type]; rfl
      have hcm := (convex_convexHull ℝ (Set.range (flagVertexMap v β steps))).centerMass_mem
        (t := supp) (w := c) (z := z)
        (fun q _ => hc_nn q) (by rw [hsupp_sum]; exact zero_lt_one)
        (fun q hq => hz_mem q (Finset.mem_filter.mp hq).2)
      simpa [Finset.centerMass, hsupp_sum, hsupp_vec] using hcm
  have hdisj : ∀ a b, a ≠ b → Disjoint (intrinsicInterior ℝ (P a)) (intrinsicInterior ℝ (P b)) := by
    intro a b hab
    exact partial_coning_flag_disjoint_int hv acc β hβ_nonneg hβ_zero hβ_sum
      (hvalid a) (hvalid b)
      (isValidFlag_cover_del (hvalid a)) (isValidFlag_cover_del (hvalid b))
      (fun heq => hab (hinj heq))
  exact hasRelOrthoDissection_of_cover_disjoint P hdim hcov hdisj hdis
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma finite_isValidFlag {n : ℕ}
    (acc : Finset (Fin (n + 1)) → Prop)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ) :
    {p : Finset (Fin (n + 1)) × List (Finset (Fin (n + 1)) × Fin (n + 1)) |
      IsValidFlag acc β Finset.univ p.1 p.2}.Finite := by
  let α := Finset (Fin (n + 1)) × Fin (n + 1)
  have hsub : {p : Finset (Fin (n + 1)) × List α | IsValidFlag acc β Finset.univ p.1 p.2} ⊆
      (Set.univ : Set (Finset (Fin (n + 1)))) ×ˢ {l : List α | l.length ≤ n + 1} := by
    intro p hp
    refine ⟨Set.mem_univ _, ?_⟩
    have h := (IsValidFlag.length_le_card hp).1
    simpa [Finset.card_univ, Fintype.card_fin] using h
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.prod Set.finite_univ ?_
  have : {l : List α | l.length ≤ n + 1} = ⋃ k ∈ Finset.range (n + 2), {l : List α | l.length = k} := by
    ext l; simp [Nat.lt_succ_iff]
  rw [this]
  refine Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => ?_
  have hbij : {l : List α | l.length = k} = Set.range (fun f : Fin k → α => List.ofFn f) := by
    ext l; constructor
    · intro hl; exact ⟨fun i => l.get (i.cast hl.symm), by
        subst hl; exact List.ofFn_get l⟩
    · rintro ⟨f, rfl⟩; simp
  rw [hbij]
  exact Set.finite_range _
set_option maxHeartbeats 5000000 in
lemma exists_enum_isValidFlag {n : ℕ}
    (acc : Finset (Fin (n + 1)) → Prop)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ) :
    ∃ (ι : ℕ) (flags : Fin ι → Finset (Fin (n + 1)) × List (Finset (Fin (n + 1)) × Fin (n + 1))),
      (∀ a, IsValidFlag acc β Finset.univ (flags a).1 (flags a).2) ∧
      Function.Injective flags ∧
      ∀ stop steps, IsValidFlag acc β Finset.univ stop steps → ∃ a, flags a = (stop, steps) := by
  let S := {p : Finset (Fin (n + 1)) × List (Finset (Fin (n + 1)) × Fin (n + 1)) |
    IsValidFlag acc β Finset.univ p.1 p.2}
  have hfin : S.Finite := finite_isValidFlag acc β
  let _inst : Fintype S := hfin.fintype
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, fun a => (e a).val, fun a => (e a).property, ?_, ?_⟩
  · intro a b hab; exact e.injective (Subtype.ext hab)
  · intro stop steps hv
    refine ⟨e.symm ⟨(stop, steps), hv⟩, ?_⟩
    simp
set_option maxHeartbeats 5000000 in
lemma isValidFlag_steps_nested {n : ℕ}
    {acc : Finset (Fin (n + 1)) → Prop}
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    {S stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hv : IsValidFlag acc β S stop steps) :
    stop ⊆ S ∧
    (∀ p ∈ steps, p.1 ⊆ S ∧ acc p.1 ∧ p.2 ∈ p.1) ∧
    (∀ i j : Fin steps.length, i.val < j.val →
      (steps.get j).1 ⊆ (steps.get i).1 ∧ (steps.get i).2 ∉ (steps.get j).1) := by
  induction hv with
  | stop _ =>
    exact ⟨Finset.Subset.rfl, by simp, fun i => (Fin.elim0 i)⟩
  | @step S stop a rest hacc ha_mem ha_pos hrest ih =>
    obtain ⟨hstop_sub, hstep_mem, hnest⟩ := ih
    have her_sub : S.erase a ⊆ S := Finset.erase_subset a S
    refine ⟨hstop_sub.trans her_sub, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hr
      · exact ⟨Finset.Subset.rfl, hacc, ha_mem⟩
      · obtain ⟨hp1, hp2, hp3⟩ := hstep_mem p hr
        exact ⟨hp1.trans her_sub, hp2, hp3⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j' =>
          have hj_mem : rest.get j' ∈ rest := List.get_mem rest j'
          have hsub_er := (hstep_mem (rest.get j') hj_mem).1
          exact ⟨hsub_er.trans her_sub, fun hmem => Finset.notMem_erase a S (hsub_er hmem)⟩
      | succ i' =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j' =>
          exact hnest i' j' (by simpa using hij)
set_option maxHeartbeats 5000000 in
lemma isValidFlag_chain_suffix_filter {n ℓ : ℕ}
    (C : CellComb n ℓ)
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    (hsupp : ∀ F, C.IsAcceptable F → ∀ u, 0 < β F u ↔ u ∈ C.minSet F)
    {S stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hv : IsValidFlag C.IsAcceptable β S stop steps)
    {γ₀ γ : List (Fin (n + 1))} (hγ₀ : γ₀ ∈ C.L) (hpref : ∃ p, γ₀ = p ++ γ)
    (hγ_sub : ∀ u ∈ γ, u ∈ S) (hpref_out : ∀ p, γ₀ = p ++ γ → ∀ x ∈ p, x ∉ S) :
    ∃ pref, γ = pref ++ γ.filter (fun u => u ∈ stop) := by
  induction hv generalizing γ with
  | stop _ =>
    refine ⟨[], ?_⟩
    simp only [List.nil_append]
    exact (List.filter_eq_self.mpr fun u hu => by simpa using hγ_sub u hu).symm
  | @step S stop a rest hacc ha_mem ha_pos hrest ih =>
    have ha_min : C.isMinIn S a := (C.mem_minSet_iff S a).mp ((hsupp S hacc a).mp ha_pos)
    by_cases haγ : a ∈ γ
    · rcases ha_min with ⟨_, i, _, haΓ⟩ | ⟨γ₁, hγ₁L, hfirst⟩
      · obtain ⟨p, hp⟩ := hpref
        have haγ₀ : a ∈ γ₀ := hp ▸ List.mem_append_right p haγ
        exact (C.L_disjoint_Γ γ₀ hγ₀ i a haγ₀ haΓ).elim
      · have hγ_eq : γ₁ = γ₀ := by
          by_contra hne
          obtain ⟨p, hp⟩ := hpref
          have haγ₀ : a ∈ γ₀ := hp ▸ List.mem_append_right p haγ
          have haγ₁ : a ∈ γ₁ := (CellComb.firstIn_some_mem hfirst).1
          have hpw := C.L_disjoint_chains
          have : List.Disjoint γ₁ γ₀ := by
            have := List.pairwise_iff_get.mp hpw
            obtain ⟨i₁, hi₁⟩ := List.mem_iff_get.mp hγ₁L
            obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.mp hγ₀
            have hne_i : i₁ ≠ i₀ := fun heq => hne (by rw [← hi₁, ← hi₀, heq])
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_i) with hlt | hgt
            · rw [← hi₁, ← hi₀]; exact this i₁ i₀ hlt
            · rw [← hi₁, ← hi₀]; exact (this i₀ i₁ hgt).symm
          exact this haγ₁ haγ₀
        subst hγ_eq
        obtain ⟨p₁, q₁, hdecomp, _, hp₁_out⟩ := CellComb.firstIn_eq_some_index hfirst
        cases γ with
        | nil => exact (List.not_mem_nil haγ).elim
        | cons hd tl =>
          obtain ⟨p₀, hp₀⟩ := hpref
          have hnd := C.L_nodup γ₁ hγ₁L
          have hhd_eq : hd = a := by
            by_contra hne
            have hhd_S : hd ∈ S := hγ_sub hd (List.mem_cons_self ..)
            have hsplit : p₁ ++ a :: q₁ = p₀ ++ hd :: tl := hdecomp.symm.trans hp₀
            have hhd_not_p₁ : hd ∉ p₁ := fun hm => hp₁_out hd hm hhd_S
            have ha_not_p₀ : a ∉ p₀ := fun hm => hpref_out p₀ hp₀ a hm ha_mem
            have hlen_lt : p₀.length < p₁.length := by
              by_contra hge
              push Not at hge
              have := congrArg (fun l => l[p₁.length]?) hsplit
              simp [List.getElem?_append_right (Nat.le_refl _)] at this
              rcases lt_or_eq_of_le hge with hlt | heq
              · rw [List.getElem?_append_left hlt] at this
                exact ha_not_p₀ (List.mem_of_getElem? this.symm)
              · rw [heq, List.getElem?_append_right (Nat.le_refl _)] at this
                simp at this
                exact hne this.symm
            have := congrArg (fun l => l[p₀.length]?) hsplit
            rw [List.getElem?_append_left hlen_lt, List.getElem?_append_right (Nat.le_refl _)] at this
            simp at this
            exact hhd_not_p₁ (List.mem_of_getElem? this)
          subst hhd_eq
          have htl_sub : ∀ u ∈ tl, u ∈ S.erase hd := fun u hu => by
            refine Finset.mem_erase.mpr ⟨?_, hγ_sub u (List.mem_cons_of_mem hd hu)⟩
            intro heq; subst heq
            have hnd_cons : (u :: tl).Nodup := by
              rw [hp₀] at hnd; exact (List.nodup_append.mp hnd).2.1
            exact (List.nodup_cons.mp hnd_cons).1 hu
          have htl_pref : ∃ p, γ₁ = p ++ tl := ⟨p₀ ++ [hd], by rw [hp₀]; simp⟩
          have htl_out : ∀ p, γ₁ = p ++ tl → ∀ x ∈ p, x ∉ S.erase hd := by
            intro p hp x hx hmem
            have hxS : x ∈ S := Finset.mem_of_mem_erase hmem
            have hxa : x ≠ hd := (Finset.mem_erase.mp hmem).1
            have hp_eq : p = p₀ ++ [hd] := by
              have h1 : p ++ tl = (p₀ ++ [hd]) ++ tl := by rw [← hp, hp₀]; simp
              exact List.append_cancel_right h1
            subst hp_eq
            rcases List.mem_append.mp hx with hxp₀ | hxa'
            · exact hpref_out p₀ hp₀ x hxp₀ hxS
            · simp at hxa'; exact hxa hxa'
          obtain ⟨pref, hpref_tl⟩ := ih htl_pref htl_sub htl_out
          have ha_not_stop : hd ∉ stop := fun h =>
            Finset.notMem_erase hd S ((isValidFlag_steps_nested hrest).1 h)
          refine ⟨hd :: pref, ?_⟩
          rw [List.filter_cons, if_neg (by simpa using ha_not_stop), List.cons_append, ← hpref_tl]
    · have hsub_er : ∀ u ∈ γ, u ∈ S.erase a := fun u hu =>
        Finset.mem_erase.mpr ⟨fun heq => haγ (heq ▸ hu), hγ_sub u hu⟩
      have hout_er : ∀ p, γ₀ = p ++ γ → ∀ x ∈ p, x ∉ S.erase a := fun p hp x hx hmem =>
        hpref_out p hp x hx (Finset.mem_of_mem_erase hmem)
      exact ih hpref hsub_er hout_er
set_option maxHeartbeats 5000000 in
lemma chainSteps_append_right {α : Type*} (p q : List α) :
    ∀ s ∈ CellComb.chainSteps q, s ∈ CellComb.chainSteps (p ++ q) := by
  induction p with
  | nil => intro s hs; simpa using hs
  | cons a rest ih =>
    intro s hs
    have h1 : s ∈ CellComb.chainSteps (rest ++ q) := ih s hs
    cases h : rest ++ q with
    | nil => rw [h] at h1; simp [CellComb.chainSteps] at h1
    | cons b tl =>
      rw [h] at h1
      simp only [List.cons_append, h, CellComb.chainSteps, List.mem_cons]
      exact Or.inr h1
set_option maxHeartbeats 5000000 in
lemma CompatSeq.eventually_dissectable_empty {d n ℓ : ℕ} (S : CompatSeq d n ℓ)
    (hR_empty : S.C.R = ∅) :
    ∀ᶠ j in atTop, HasRelOrthoDissection (m := n) (convexHull ℝ (Set.range (S.v j))) := by
  filter_upwards [S.centre_lemma, S.hv_aff] with j hj hvj
  classical
  obtain ⟨β₀, hβ₀_pos, hβ₀_out, hβ₀_sum, hβ₀_orth⟩ := hj
  let β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ := fun F =>
    if S.C.IsAcceptable F then β₀ F else 0
  have hβ_nonneg : ∀ F, S.C.IsAcceptable F → ∀ i ∈ F, 0 ≤ β F i := fun F hF i _ => by
    simp only [β, if_pos hF]
    by_cases hi : i ∈ S.C.minSet F
    · exact (hβ₀_pos F hF i hi).le
    · rw [hβ₀_out F hF i hi]
  have hβ_zero : ∀ F, ∀ i ∉ F, β F i = 0 := fun F i hi => by
    by_cases hF : S.C.IsAcceptable F
    · simp only [β, if_pos hF]
      exact hβ₀_out F hF i fun hmin => hi (S.C.minSet_subset F hmin)
    · simp [β, if_neg hF]
  have hβ_sum : ∀ F, S.C.IsAcceptable F → ∑ i : Fin (n + 1), β F i = 1 := fun F hF => by
    simp only [β, if_pos hF]; exact hβ₀_sum F hF
  have hβ_orth : ∀ F, S.C.IsAcceptable F → ∀ a ∈ F, ∀ b ∈ F,
      ⟪S.x_seq j - faceFoot (S.v j) β F, S.v j a - S.v j b⟫ = 0 := fun F hF a ha b hb => by
    have : faceFoot (S.v j) β F = faceFoot (S.v j) β₀ F := by simp [faceFoot, β, if_pos hF]
    rw [this]; exact hβ₀_orth F hF a ha b hb
  obtain ⟨ι, flags, hvalid, hinj, hcomplete⟩ := exists_enum_isValidFlag S.C.IsAcceptable β
  refine hasRelOrthoDissection_of_partial_coning hvj S.C.IsAcceptable β hβ_nonneg hβ_zero hβ_sum
    flags hvalid hinj hcomplete ?_
  intro a
  set stop := (flags a).1
  set steps := (flags a).2
  have hva : IsValidFlag S.C.IsAcceptable β Finset.univ stop steps := hvalid a
  have hstop_empty : stop = ∅ := by
    have hnot : ¬ S.C.IsAcceptable stop := by
      have : ∀ {T st sp}, IsValidFlag S.C.IsAcceptable β T st sp → ¬ S.C.IsAcceptable st := by
        intro T st sp h; induction h with
        | stop h => exact h
        | step _ _ _ _ ih => exact ih
      exact this hva
    by_contra hne
    exact hnot ⟨Finset.nonempty_iff_ne_empty.mpr hne, fun i hi => by rw [hR_empty] at hi; exact (Finset.notMem_empty i hi).elim⟩
  have hlen : steps.length = n + 1 := by
    have h := (IsValidFlag.length_le_card hva).2
    rw [hstop_empty, Finset.card_empty, zero_add, Finset.card_univ, Fintype.card_fin] at h
    exact h
  let w : Fin (n + 1) → E d := fun r => faceFoot (S.v j) β (steps.get (r.cast hlen.symm)).1
  have hrange : Set.range w = Set.range (flagVertexMap (S.v j) β steps) := by
    rw [range_flagVertexMap_eq (S.v j) β hva]
    ext y; constructor
    · rintro ⟨r, rfl⟩
      exact Or.inr (List.mem_map.mpr ⟨steps.get (r.cast hlen.symm), List.get_mem _ _, rfl⟩)
    · rintro (⟨i, hi, _⟩ | hy)
      · rw [hstop_empty] at hi; exact (Finset.notMem_empty i hi).elim
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hp
        exact ⟨r.cast hlen, by simp [w, faceFoot]⟩
  have haff_flag : AffineIndependent ℝ (flagVertexMap (S.v j) β steps) :=
    affineIndependent_flagVertexMap hvj hβ_zero hβ_sum hva
  have haff_w : AffineIndependent ℝ w := by
    let e : Fin (n + 1) ≃ Fin (n + 1) :=
      Equiv.ofBijective (fun r => (steps.get (r.cast hlen.symm)).2)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ heq => by
          have hnd := hva.deleted_properties.1
          have hinj_get := (List.nodup_iff_injective_get (l := steps.map Prod.snd)).mp hnd
          have heq' : (steps.map Prod.snd).get (r₁.cast (by simp [hlen])) =
              (steps.map Prod.snd).get (r₂.cast (by simp [hlen])) := by
            simpa [List.get_eq_getElem] using heq
          have hfin := hinj_get heq'
          exact Fin.ext (by simpa using congrArg Fin.val hfin), rfl⟩)
    have hcomp : w = flagVertexMap (S.v j) β steps ∘ e := by
      funext r; exact (flagVertexMap_of_step (S.v j) β hva (List.get_mem steps (r.cast hlen.symm))).symm
    rw [hcomp]
    exact haff_flag.comp_embedding e.toEmbedding
  have hnest := isValidFlag_steps_nested hva
  have hne : ∀ k : Fin n, w k.succ - w k.castSucc ≠ 0 := fun k h0 => by
    have := congrArg Fin.val (haff_w.injective (sub_eq_zero.mp h0))
    simp at this
  have horth : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → ⟪w k₁.succ - w k₁.castSucc, w k₂.succ - w k₂.castSucc⟫ = 0 := by
    have hlt_case : ∀ k₁ k₂ : Fin n, k₁.val < k₂.val →
        ⟪w k₁.succ - w k₁.castSucc, w k₂.succ - w k₂.castSucc⟫ = 0 := by
      intro k₁ k₂ hlt
      let F₁ := (steps.get (k₁.castSucc.cast hlen.symm)).1
      let F₂ := (steps.get (k₁.succ.cast hlen.symm)).1
      let F₃ := (steps.get (k₂.castSucc.cast hlen.symm)).1
      let F₄ := (steps.get (k₂.succ.cast hlen.symm)).1
      have h21 : F₂ ⊆ F₁ := (hnest.2.2 _ _ (by simp)).1
      have h32 : F₃ ⊆ F₂ := by
        by_cases heq : k₁.val + 1 = k₂.val
        · have : k₁.succ.cast hlen.symm = k₂.castSucc.cast hlen.symm := Fin.ext (by simp [heq])
          simp [F₂, F₃, this]
        · exact (hnest.2.2 _ _ (by simp; omega)).1
      have h43 : F₄ ⊆ F₃ := (hnest.2.2 _ _ (by simp)).1
      have hacc₁ : S.C.IsAcceptable F₁ := (hnest.2.1 _ (List.get_mem steps (k₁.castSucc.cast hlen.symm))).2.1
      have hacc₂ : S.C.IsAcceptable F₂ := (hnest.2.1 _ (List.get_mem steps (k₁.succ.cast hlen.symm))).2.1
      have hacc₃ : S.C.IsAcceptable F₃ := (hnest.2.1 _ (List.get_mem steps (k₂.castSucc.cast hlen.symm))).2.1
      have hacc₄ : S.C.IsAcceptable F₄ := (hnest.2.1 _ (List.get_mem steps (k₂.succ.cast hlen.symm))).2.1
      have hmem_span : ∀ {F : Finset (Fin (n + 1))}, ∀ (u : Fin (n + 1) → ℝ),
          (∀ i ∉ F, u i = 0) → (∑ i : Fin (n + 1), u i = 1) →
          ∀ (y : E d), (∀ a ∈ F, ∀ b ∈ F, ⟪y, S.v j a - S.v j b⟫ = 0) →
          ∀ a₀ ∈ F, ⟪y, (∑ i : Fin (n + 1), u i • S.v j i) - S.v j a₀⟫ = 0 := by
        intro F u hu_out hu_sum y hy a₀ ha₀
        have heq : (∑ i : Fin (n + 1), u i • S.v j i) - S.v j a₀ = ∑ i ∈ F, u i • (S.v j i - S.v j a₀) := by
          calc (∑ i, u i • S.v j i) - S.v j a₀
              = (∑ i, u i • S.v j i) - (∑ i, u i) • S.v j a₀ := by rw [hu_sum, one_smul]
            _ = ∑ i, u i • (S.v j i - S.v j a₀) := by simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
            _ = ∑ i ∈ F, u i • (S.v j i - S.v j a₀) :=
                  (Finset.sum_subset (Finset.subset_univ F) fun i _ hi => by rw [hu_out i hi, zero_smul]).symm
        rw [heq, inner_sum]
        exact Finset.sum_eq_zero fun i hi => by rw [real_inner_smul_right, hy i hi a₀ ha₀, mul_zero]
      obtain ⟨a₀, ha₀⟩ := hacc₄.1
      have hdiff : w k₂.succ - w k₂.castSucc =
          (faceFoot (S.v j) β F₄ - S.v j a₀) - (faceFoot (S.v j) β F₃ - S.v j a₀) := by
        dsimp only [w, F₃, F₄]; abel
      have hL : w k₁.succ - w k₁.castSucc = -(faceFoot (S.v j) β F₁ - faceFoot (S.v j) β F₂) := by
        dsimp only [w, F₁, F₂]; abel
      rw [hL, hdiff, inner_neg_left, inner_sub_right]
      have h1 : ⟪faceFoot (S.v j) β F₁ - faceFoot (S.v j) β F₂, faceFoot (S.v j) β F₄ - S.v j a₀⟫ = 0 :=
        hmem_span (β F₄) (hβ_zero F₄) (hβ_sum F₄ hacc₄) _
          (fun a ha b hb => foot_step_orth (S.v j) (S.x_seq j) β h21
            (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂) (h32 (h43 ha)) (h32 (h43 hb))) a₀ ha₀
      have h2 : ⟪faceFoot (S.v j) β F₁ - faceFoot (S.v j) β F₂, faceFoot (S.v j) β F₃ - S.v j a₀⟫ = 0 :=
        hmem_span (β F₃) (hβ_zero F₃) (hβ_sum F₃ hacc₃) _
          (fun a ha b hb => foot_step_orth (S.v j) (S.x_seq j) β h21
            (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂) (h32 ha) (h32 hb)) a₀ (h43 ha₀)
      rw [h1, h2, sub_self, neg_zero]
    intro k₁ k₂ hne12
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne12) with hlt | hgt
    · exact hlt_case k₁ k₂ hlt
    · rw [real_inner_comm]; exact hlt_case k₂ k₁ hgt
  refine ⟨1, fun _ => w, fun _ => isOrthoschemeIn_of_ortho_steps' w hne horth,
    fun _ => haff_w, ?_, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  rw [Set.iUnion_const, hrange]
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma list_pairwise_filter_disjoint {α : Type*} [DecidableEq α]
    (p : α → Bool) (L : List (List α))
    (h : L.Pairwise (fun l₁ l₂ => List.Disjoint l₁ l₂)) :
    (L.map (fun l => l.filter p)).Pairwise (fun l₁ l₂ => List.Disjoint l₁ l₂) := by
  rw [List.pairwise_map]
  refine h.imp fun {l₁ l₂} hd x hx₁ hx₂ => ?_
  exact hd (List.mem_of_mem_filter hx₁) (List.mem_of_mem_filter hx₂)
def childCell {n ℓ : ℕ}
    (C : CellComb n ℓ)
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    {stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hacc : C.IsAcceptable Finset.univ)
    (hvf : IsValidFlag C.IsAcceptable β Finset.univ stop steps)
    (i₀ : Fin (ℓ + 1))
    (_hi₀ : i₀ ∈ C.R)
    (_hdrop : stop ∩ C.Γ i₀ = ∅)
    (hkeep : ∀ i ∈ C.R, i ≠ i₀ → (stop ∩ C.Γ i).Nonempty) : CellComb n ℓ := by
  classical
  let R' := C.R.erase i₀
  let Γ' : Fin (ℓ + 1) → Finset (Fin (n + 1)) := fun i =>
    if i ∈ R' then stop ∩ C.Γ i else ∅
  let γ_new : List (Fin (n + 1)) := (steps.map Prod.snd).reverse
  let L_old : List (List (Fin (n + 1))) :=
    (C.L.map (fun γ => γ.filter (fun u => decide (u ∈ stop)))).filter (fun γ => !γ.isEmpty)
  have hdel := hvf.deleted_properties
  have hsteps_ne : steps ≠ [] := by
    cases hvf with
    | stop hnot => exact (hnot hacc).elim
    | step _ _ _ _ => exact List.cons_ne_nil _ _
  refine {
    R := R'
    Γ := Γ'
    L := γ_new :: L_old
    Γ_nonempty := fun i hi => by
      simp only [Γ', if_pos hi]
      exact hkeep i (Finset.mem_of_mem_erase hi) (Finset.mem_erase.mp hi).1
    Γ_empty := fun i hi => by simp [Γ', if_neg hi]
    Γ_disjoint := fun i j hij => by
      simp only [Γ']
      split_ifs
      · exact (C.Γ_disjoint i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
    L_nonempty := fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | hold
      · intro heq
        have := congrArg List.length heq
        simp [γ_new] at this
        exact hsteps_ne this
      · have hne_empty := (List.mem_filter.mp hold).2
        intro heq; simp [heq] at hne_empty
    L_nodup := fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | hold
      · exact List.nodup_reverse.mpr hdel.1
      · have hm := (List.mem_filter.mp hold).1
        obtain ⟨γ₀, hγ₀L, rfl⟩ := List.mem_map.mp hm
        exact (C.L_nodup γ₀ hγ₀L).filter _
    L_disjoint_chains := by
      refine List.pairwise_cons.mpr ⟨?_, ?_⟩
      · intro γ hold u hu_new hu_old
        have hu_del : u ∈ steps.map Prod.snd := List.mem_reverse.mp hu_new
        have hm := (List.mem_filter.mp hold).1
        obtain ⟨γ₀, _, rfl⟩ := List.mem_map.mp hm
        have hu_stop : u ∈ stop := by simpa using (List.mem_filter.mp hu_old).2
        exact (hdel.2.2 u hu_stop).2 hu_del
      · exact (list_pairwise_filter_disjoint _ C.L C.L_disjoint_chains).filter _
    L_disjoint_Γ := fun γ hγ i u hu_γ hu_Γ => by
      simp only [Γ'] at hu_Γ
      split_ifs at hu_Γ with hi
      · have hu_stop : u ∈ stop := (Finset.mem_inter.mp hu_Γ).1
        have hu_Γ₀ : u ∈ C.Γ i := (Finset.mem_inter.mp hu_Γ).2
        rcases List.mem_cons.mp hγ with rfl | hold
        · exact (hdel.2.2 u hu_stop).2 (List.mem_reverse.mp hu_γ)
        · have hm := (List.mem_filter.mp hold).1
          obtain ⟨γ₀, hγ₀L, rfl⟩ := List.mem_map.mp hm
          exact C.L_disjoint_Γ γ₀ hγ₀L i u (List.mem_of_mem_filter hu_γ) hu_Γ₀
      · exact Finset.notMem_empty u hu_Γ
    cover := fun u => by
      by_cases hu_stop : u ∈ stop
      · rcases C.cover u with ⟨i, hiR, huΓ⟩ | ⟨γ₀, hγ₀L, huγ₀⟩
        · have hne : i ≠ i₀ := fun heq => by
            subst heq
            exact Finset.notMem_empty u (_hdrop ▸ Finset.mem_inter.mpr ⟨hu_stop, huΓ⟩)
          have hiR' : i ∈ R' := Finset.mem_erase.mpr ⟨hne, hiR⟩
          exact Or.inl ⟨i, hiR', by simp [Γ', if_pos hiR', hu_stop, huΓ]⟩
        · let γ' := γ₀.filter (fun x => decide (x ∈ stop))
          have hu_γ' : u ∈ γ' := List.mem_filter.mpr ⟨huγ₀, by simpa using hu_stop⟩
          have hne_empty : (!γ'.isEmpty) = true := by
            cases h : γ' with
            | nil => rw [h] at hu_γ'; exact (List.not_mem_nil hu_γ').elim
            | cons _ _ => rfl
          have hγ'_mem : γ' ∈ L_old :=
            List.mem_filter.mpr ⟨List.mem_map.mpr ⟨γ₀, hγ₀L, rfl⟩, hne_empty⟩
          exact Or.inr ⟨γ', List.mem_cons_of_mem γ_new hγ'_mem, hu_γ'⟩
      · have hu_del : u ∈ steps.map Prod.snd := isValidFlag_cover_del hvf u hu_stop
        exact Or.inr ⟨γ_new, List.mem_cons_self .., List.mem_reverse.mpr hu_del⟩
  }
set_option maxHeartbeats 5000000 in
lemma childCell_R_card_lt {n ℓ : ℕ}
    (C : CellComb n ℓ)
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    {stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hacc : C.IsAcceptable Finset.univ)
    (hvf : IsValidFlag C.IsAcceptable β Finset.univ stop steps)
    (i₀ : Fin (ℓ + 1)) (hi₀ : i₀ ∈ C.R)
    (hdrop : stop ∩ C.Γ i₀ = ∅)
    (hkeep : ∀ i ∈ C.R, i ≠ i₀ → (stop ∩ C.Γ i).Nonempty) :
    (childCell C hacc hvf i₀ hi₀ hdrop hkeep).R.card < C.R.card := by
  exact Finset.card_erase_lt_of_mem hi₀
set_option maxHeartbeats 5000000 in
lemma mem_chainSteps_reverse {α : Type*} (l : List α) {s : α × α}
    (hs : s ∈ CellComb.chainSteps l.reverse) :
    (s.2, s.1) ∈ CellComb.chainSteps l := by
  have hrev_eq : ∀ l' : List α,
      CellComb.chainSteps l'.reverse = (CellComb.chainSteps l').reverse.map Prod.swap := by
    intro l'
    induction l' with
    | nil => simp [CellComb.chainSteps]
    | cons a tl ih =>
      cases tl with
      | nil => simp [CellComb.chainSteps]
      | cons b rest =>
        simp only [List.reverse_cons, CellComb.chainSteps]
        have h1 : ∀ (x : List α) (y z : α),
            CellComb.chainSteps (x ++ [y, z]) = CellComb.chainSteps (x ++ [y]) ++ [(y, z)] := by
          intro x y z
          induction x with
          | nil => simp [CellComb.chainSteps]
          | cons hd tl' ihx =>
            cases tl' with
            | nil => simp [CellComb.chainSteps]
            | cons hd2 tl'' =>
              simp only [List.cons_append, CellComb.chainSteps]
              exact congrArg (List.cons (hd, hd2)) ihx
        have h2 := h1 rest.reverse b a
        rw [show (rest.reverse ++ [b]) ++ [a] = rest.reverse ++ [b, a] by simp, h2]
        rw [List.reverse_cons] at ih
        rw [ih, List.map_append]
        simp
  rw [hrev_eq l] at hs
  obtain ⟨t, ht, hswap⟩ := List.mem_map.mp hs
  have ht_mem : t ∈ CellComb.chainSteps l := List.mem_reverse.mp ht
  have : (s.2, s.1) = t := by
    rw [← hswap]; cases t; rfl
  rwa [this]
set_option maxHeartbeats 5000000 in
lemma mem_chainSteps_map_snd_iff {α β : Type*} (l : List (α × β)) {u w : β}
    (h : (u, w) ∈ CellComb.chainSteps (l.map Prod.snd)) :
    ∃ r : Fin l.length, ∃ hr : r.val + 1 < l.length,
      (l.get r).2 = u ∧ (l.get ⟨r.val + 1, hr⟩).2 = w := by
  induction l with
  | nil => simp [CellComb.chainSteps] at h
  | cons a tl ih =>
    cases tl with
    | nil => simp [CellComb.chainSteps] at h
    | cons b rest =>
      simp only [List.map_cons, CellComb.chainSteps, List.mem_cons] at h
      rcases h with heq | hrest
      · obtain ⟨hu, hw⟩ := Prod.mk.inj heq
        exact ⟨⟨0, by simp⟩, by simp, hu.symm, hw.symm⟩
      · obtain ⟨r, hr, hu, hw⟩ := ih hrest
        exact ⟨⟨r.val + 1, by simpa using Nat.succ_lt_succ r.isLt⟩,
               by simpa using Nat.succ_lt_succ hr,
               by simpa using hu,
               by simpa using hw⟩
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma eventually_dissectable_of_terminal_cell {d n ℓ : ℕ}
    (C : CellComb n ℓ) (hR_empty : C.R = ∅)
    (v : ℕ → Fin (n + 1) → E d)
    (u : Fin C.L.length → E d)
    (hL_pos : 0 < C.L.length)
    (hu_orth : ∀ i j : Fin (C.L.length - 1), i ≠ j →
      ⟪u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩,
       u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩⟫ = 0)
    (hu_ne : ∀ i : Fin (C.L.length - 1),
      u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩ ≠ 0)
    (hlim : ∀ idx : Fin C.L.length, ∀ x ∈ C.L.get idx,
      Tendsto (fun j => v j x) atTop (𝓝 (u idx)))
    (hstep_orth_min : ∀ᶠ j in atTop, ∀ s ∈ C.allChainSteps,
      ∀ a ∈ C.minSet Finset.univ, ∀ b ∈ C.minSet Finset.univ,
        ⟪v j s.2 - v j s.1, v j a - v j b⟫ = 0)
    (hstep_orth_step : ∀ᶠ j in atTop, ∀ s₁ ∈ C.allChainSteps, ∀ s₂ ∈ C.allChainSteps,
      s₁ ≠ s₂ → ⟪v j s₁.2 - v j s₁.1, v j s₂.2 - v j s₂.1⟫ = 0)
    (hv_aff : ∀ᶠ j in atTop, AffineIndependent ℝ (v j)) :
    ∀ᶠ j in atTop, HasRelOrthoDissection (m := n) (convexHull ℝ (Set.range (v j))) := by
  have hterm : ∀ᶠ j in atTop,
      ∃ β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ,
        (∀ F, C.IsAcceptable F → ∀ a ∈ C.minSet F, 0 < β F a) ∧
        (∀ F, C.IsAcceptable F → ∀ a ∉ C.minSet F, β F a = 0) ∧
        (∀ F, C.IsAcceptable F → ∑ a : Fin (n + 1), β F a = 1) ∧
        (∀ F, C.IsAcceptable F → ∀ a ∈ F, ∀ b ∈ F,
          ⟪(∑ idx : Fin C.L.length, (C.L.length : ℝ)⁻¹ •
              v j ((C.L.get idx).head (C.L_nonempty _ (List.get_mem _ _)))) -
            faceFoot (v j) β F, v j a - v j b⟫ = 0) := by
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hstep_orth_min
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hstep_orth_step
    let N := max N₁ N₂
    have h := centre_lemma_terminal C hR_empty (fun j => v (j + N)) u hL_pos hu_orth hu_ne
      (fun idx x hx => (hlim idx x hx).comp (tendsto_add_atTop_nat N))
      (fun j => hN₁ (j + N) (by omega))
      (fun j => hN₂ (j + N) (by omega))
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp h
    exact Filter.eventually_atTop.mpr ⟨M + N, fun j hj => by
      have := hM (j - N) (by omega)
      have heq : j - N + N = j := Nat.sub_add_cancel (by omega)
      simpa only [heq] using this⟩
  filter_upwards [hterm, hv_aff] with j hj hvj
  classical
  let x_j : E d := ∑ idx : Fin C.L.length, (C.L.length : ℝ)⁻¹ •
    v j ((C.L.get idx).head (C.L_nonempty _ (List.get_mem _ _)))
  obtain ⟨β₀, hβ₀_pos, hβ₀_out, hβ₀_sum, hβ₀_orth⟩ := hj
  let β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ := fun F =>
    if C.IsAcceptable F then β₀ F else 0
  have hβ_nonneg : ∀ F, C.IsAcceptable F → ∀ i ∈ F, 0 ≤ β F i := fun F hF i _ => by
    simp only [β, if_pos hF]
    by_cases hi : i ∈ C.minSet F
    · exact (hβ₀_pos F hF i hi).le
    · rw [hβ₀_out F hF i hi]
  have hβ_zero : ∀ F, ∀ i ∉ F, β F i = 0 := fun F i hi => by
    by_cases hF : C.IsAcceptable F
    · simp only [β, if_pos hF]
      exact hβ₀_out F hF i fun hmin => hi (C.minSet_subset F hmin)
    · simp [β, if_neg hF]
  have hβ_sum : ∀ F, C.IsAcceptable F → ∑ i : Fin (n + 1), β F i = 1 := fun F hF => by
    simp only [β, if_pos hF]; exact hβ₀_sum F hF
  have hβ_orth : ∀ F, C.IsAcceptable F → ∀ a ∈ F, ∀ b ∈ F,
      ⟪x_j - faceFoot (v j) β F, v j a - v j b⟫ = 0 := fun F hF a ha b hb => by
    have : faceFoot (v j) β F = faceFoot (v j) β₀ F := by simp [faceFoot, β, if_pos hF]
    rw [this]; exact hβ₀_orth F hF a ha b hb
  obtain ⟨ι, flags, hvalid, hinj, hcomplete⟩ := exists_enum_isValidFlag C.IsAcceptable β
  refine hasRelOrthoDissection_of_partial_coning hvj C.IsAcceptable β hβ_nonneg hβ_zero hβ_sum
    flags hvalid hinj hcomplete ?_
  intro a
  set stop := (flags a).1
  set steps := (flags a).2
  have hva : IsValidFlag C.IsAcceptable β Finset.univ stop steps := hvalid a
  have hstop_empty : stop = ∅ := by
    have hnot : ¬ C.IsAcceptable stop := by
      have : ∀ {T st sp}, IsValidFlag C.IsAcceptable β T st sp → ¬ C.IsAcceptable st := by
        intro T st sp h; induction h with
        | stop h => exact h
        | step _ _ _ _ ih => exact ih
      exact this hva
    by_contra hne
    exact hnot ⟨Finset.nonempty_iff_ne_empty.mpr hne, fun i hi => by
      rw [hR_empty] at hi; exact (Finset.notMem_empty i hi).elim⟩
  have hlen : steps.length = n + 1 := by
    have h := (IsValidFlag.length_le_card hva).2
    rw [hstop_empty, Finset.card_empty, zero_add, Finset.card_univ, Fintype.card_fin] at h
    exact h
  let w : Fin (n + 1) → E d := fun r => faceFoot (v j) β (steps.get (r.cast hlen.symm)).1
  have hrange : Set.range w = Set.range (flagVertexMap (v j) β steps) := by
    rw [range_flagVertexMap_eq (v j) β hva]
    ext y; constructor
    · rintro ⟨r, rfl⟩
      exact Or.inr (List.mem_map.mpr ⟨steps.get (r.cast hlen.symm), List.get_mem _ _, rfl⟩)
    · rintro (⟨i, hi, _⟩ | hy)
      · rw [hstop_empty] at hi; exact (Finset.notMem_empty i hi).elim
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hp
        exact ⟨r.cast hlen, by simp [w, faceFoot]⟩
  have haff_flag : AffineIndependent ℝ (flagVertexMap (v j) β steps) :=
    affineIndependent_flagVertexMap hvj hβ_zero hβ_sum hva
  have haff_w : AffineIndependent ℝ w := by
    let e : Fin (n + 1) ≃ Fin (n + 1) :=
      Equiv.ofBijective (fun r => (steps.get (r.cast hlen.symm)).2)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ heq => by
          have hnd := hva.deleted_properties.1
          have hinj_get := (List.nodup_iff_injective_get (l := steps.map Prod.snd)).mp hnd
          have heq' : (steps.map Prod.snd).get (r₁.cast (by simp [hlen])) =
              (steps.map Prod.snd).get (r₂.cast (by simp [hlen])) := by
            simpa [List.get_eq_getElem] using heq
          have hfin := hinj_get heq'
          exact Fin.ext (by simpa using congrArg Fin.val hfin), rfl⟩)
    have hcomp : w = flagVertexMap (v j) β steps ∘ e := by
      funext r; exact (flagVertexMap_of_step (v j) β hva (List.get_mem steps (r.cast hlen.symm))).symm
    rw [hcomp]
    exact haff_flag.comp_embedding e.toEmbedding
  have hnest := isValidFlag_steps_nested hva
  have hne : ∀ k : Fin n, w k.succ - w k.castSucc ≠ 0 := fun k h0 => by
    have := congrArg Fin.val (haff_w.injective (sub_eq_zero.mp h0))
    simp at this
  have horth : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → ⟪w k₁.succ - w k₁.castSucc, w k₂.succ - w k₂.castSucc⟫ = 0 := by
    have hlt_case : ∀ k₁ k₂ : Fin n, k₁.val < k₂.val →
        ⟪w k₁.succ - w k₁.castSucc, w k₂.succ - w k₂.castSucc⟫ = 0 := by
      intro k₁ k₂ hlt
      let F₁ := (steps.get (k₁.castSucc.cast hlen.symm)).1
      let F₂ := (steps.get (k₁.succ.cast hlen.symm)).1
      let F₃ := (steps.get (k₂.castSucc.cast hlen.symm)).1
      let F₄ := (steps.get (k₂.succ.cast hlen.symm)).1
      have h21 : F₂ ⊆ F₁ := (hnest.2.2 _ _ (by simp)).1
      have h32 : F₃ ⊆ F₂ := by
        by_cases heq : k₁.val + 1 = k₂.val
        · have : k₁.succ.cast hlen.symm = k₂.castSucc.cast hlen.symm := Fin.ext (by simp [heq])
          simp [F₂, F₃, this]
        · exact (hnest.2.2 _ _ (by simp; omega)).1
      have h43 : F₄ ⊆ F₃ := (hnest.2.2 _ _ (by simp)).1
      have hacc₁ : C.IsAcceptable F₁ := (hnest.2.1 _ (List.get_mem steps (k₁.castSucc.cast hlen.symm))).2.1
      have hacc₂ : C.IsAcceptable F₂ := (hnest.2.1 _ (List.get_mem steps (k₁.succ.cast hlen.symm))).2.1
      have hacc₃ : C.IsAcceptable F₃ := (hnest.2.1 _ (List.get_mem steps (k₂.castSucc.cast hlen.symm))).2.1
      have hacc₄ : C.IsAcceptable F₄ := (hnest.2.1 _ (List.get_mem steps (k₂.succ.cast hlen.symm))).2.1
      have hmem_span : ∀ {F : Finset (Fin (n + 1))}, ∀ (uw : Fin (n + 1) → ℝ),
          (∀ i ∉ F, uw i = 0) → (∑ i : Fin (n + 1), uw i = 1) →
          ∀ (y : E d), (∀ a ∈ F, ∀ b ∈ F, ⟪y, v j a - v j b⟫ = 0) →
          ∀ a₀ ∈ F, ⟪y, (∑ i : Fin (n + 1), uw i • v j i) - v j a₀⟫ = 0 := by
        intro F uw hu_out hu_sum y hy a₀ ha₀
        have heq : (∑ i : Fin (n + 1), uw i • v j i) - v j a₀ = ∑ i ∈ F, uw i • (v j i - v j a₀) := by
          calc (∑ i, uw i • v j i) - v j a₀
              = (∑ i, uw i • v j i) - (∑ i, uw i) • v j a₀ := by rw [hu_sum, one_smul]
            _ = ∑ i, uw i • (v j i - v j a₀) := by simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
            _ = ∑ i ∈ F, uw i • (v j i - v j a₀) :=
                  (Finset.sum_subset (Finset.subset_univ F) fun i _ hi => by rw [hu_out i hi, zero_smul]).symm
        rw [heq, inner_sum]
        exact Finset.sum_eq_zero fun i hi => by rw [real_inner_smul_right, hy i hi a₀ ha₀, mul_zero]
      obtain ⟨a₀, ha₀⟩ := hacc₄.1
      have hdiff : w k₂.succ - w k₂.castSucc =
          (faceFoot (v j) β F₄ - v j a₀) - (faceFoot (v j) β F₃ - v j a₀) := by
        dsimp only [w, F₃, F₄]; abel
      have hL : w k₁.succ - w k₁.castSucc = -(faceFoot (v j) β F₁ - faceFoot (v j) β F₂) := by
        dsimp only [w, F₁, F₂]; abel
      rw [hL, hdiff, inner_neg_left, inner_sub_right]
      have h1 : ⟪faceFoot (v j) β F₁ - faceFoot (v j) β F₂, faceFoot (v j) β F₄ - v j a₀⟫ = 0 :=
        hmem_span (β F₄) (hβ_zero F₄) (hβ_sum F₄ hacc₄) _
          (fun a ha b hb => foot_step_orth (v j) x_j β h21
            (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂) (h32 (h43 ha)) (h32 (h43 hb))) a₀ ha₀
      have h2 : ⟪faceFoot (v j) β F₁ - faceFoot (v j) β F₂, faceFoot (v j) β F₃ - v j a₀⟫ = 0 :=
        hmem_span (β F₃) (hβ_zero F₃) (hβ_sum F₃ hacc₃) _
          (fun a ha b hb => foot_step_orth (v j) x_j β h21
            (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂) (h32 ha) (h32 hb)) a₀ (h43 ha₀)
      rw [h1, h2, sub_self, neg_zero]
    intro k₁ k₂ hne12
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne12) with hlt | hgt
    · exact hlt_case k₁ k₂ hlt
    · rw [real_inner_comm]; exact hlt_case k₂ k₁ hgt
  refine ⟨1, fun _ => w, fun _ => isOrthoschemeIn_of_ortho_steps' w hne horth,
    fun _ => haff_w, ?_, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  rw [Set.iUnion_const, hrange]
set_option maxHeartbeats 5000000 in
lemma CompatSeq.faceFoot_tendsto_aR {d n ℓ : ℕ} (S : CompatSeq d n ℓ)
    (hR : S.C.R.Nonempty)
    (F : Finset (Fin (n + 1))) (hF : S.C.IsAcceptable F)
    (β : ℕ → Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (hβ_zero : ∀ᶠ j in atTop, ∀ i ∉ F, β j F i = 0)
    (hβ_sum : ∀ᶠ j in atTop, ∑ i : Fin (n + 1), β j F i = 1)
    (hβ_orth : ∀ᶠ j in atTop, ∀ a ∈ F, ∀ b ∈ F,
      ⟪S.x_seq j - faceFoot (S.v j) (β j) F, S.v j a - S.v j b⟫ = 0) :
    Tendsto (fun j => faceFoot (S.v j) (β j) F) atTop (𝓝 (∑ i ∈ S.C.R, S.lam i • S.b i)) := by
  let a_R : E d := ∑ i ∈ S.C.R, S.lam i • S.b i
  have hpick : ∀ i : Fin (ℓ + 1), i ∈ S.C.R → ∃ p : Fin (n + 1), p ∈ F ∧ p ∈ S.C.Γ i := fun i hi => by
    obtain ⟨p, hp⟩ := hF.2 i hi
    exact ⟨p, (Finset.mem_inter.mp hp).1, (Finset.mem_inter.mp hp).2⟩
  classical
  let p_rep : Fin (ℓ + 1) → Fin (n + 1) := fun i =>
    if hi : i ∈ S.C.R then (hpick i hi).choose else ⟨0, Nat.zero_lt_succ n⟩
  have hp_F : ∀ i ∈ S.C.R, p_rep i ∈ F := fun i hi => by
    simpa [p_rep, dif_pos hi] using (hpick i hi).choose_spec.1
  have hp_Γ : ∀ i ∈ S.C.R, p_rep i ∈ S.C.Γ i := fun i hi => by
    simpa [p_rep, dif_pos hi] using (hpick i hi).choose_spec.2
  let m : ℕ → E d := fun j => ∑ i ∈ S.C.R, S.lam i • S.v j (p_rep i)
  have hm_lim : Tendsto m atTop (𝓝 a_R) :=
    tendsto_finsetSum S.C.R fun i hi => (S.hv_cluster_lim i hi (p_rep i) (hp_Γ i hi)).const_smul (S.lam i)
  have hx_lim : Tendsto S.x_seq atTop (𝓝 a_R) := by
    let m_bar : ℕ → E d := fun j =>
      ∑ i ∈ S.C.R, S.lam i • ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x
    let r_sum : ℕ → E d := fun j =>
      ∑ idx : Fin S.C.L.length, S.v j ((S.C.L.get idx).head (S.C.L_nonempty _ (List.get_mem _ _)))
    have hmb_lim : Tendsto m_bar atTop (𝓝 a_R) := by
      refine tendsto_finsetSum S.C.R fun i hi => ?_
      have hc : ((S.C.Γ i).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (S.C.Γ_nonempty i hi)).ne'
      have hsum : Tendsto (fun j => ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x)
          atTop (𝓝 (S.b i)) := by
        have h := tendsto_finsetSum (S.C.Γ i) fun x hx =>
          (S.hv_cluster_lim i hi x hx).const_smul ((S.C.Γ i).card : ℝ)⁻¹
        simpa [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hc, one_smul] using h
      exact hsum.const_smul (S.lam i)
    have hr_lim : Tendsto r_sum atTop (𝓝 (∑ idx : Fin S.C.L.length, S.u idx)) :=
      tendsto_finsetSum _ fun idx _ => S.hv_chain_lim idx _ (List.head_mem _)
    have hdiff_lim : Tendsto (fun j => S.t j • ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ •
        (r_sum j - (S.C.L.length : ℝ) • m_bar j)) atTop (𝓝 0) := by
      have h2 := (hr_lim.sub (hmb_lim.const_smul (S.C.L.length : ℝ))).const_smul
        ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹
      simpa using S.ht_lim.smul h2
    have hadd := hmb_lim.add hdiff_lim
    rw [add_zero] at hadd
    exact hadd.congr fun j => (S.x_seq_nonempty hR j).symm
  have hle : ∀ᶠ j in atTop, ‖faceFoot (S.v j) (β j) F - m j‖ ≤ ‖S.x_seq j - m j‖ := by
    filter_upwards [hβ_zero, hβ_sum, hβ_orth] with j hz hs ho
    obtain ⟨a₀, ha₀⟩ := hF.1
    have horth_foot : ⟪S.x_seq j - faceFoot (S.v j) (β j) F, faceFoot (S.v j) (β j) F - m j⟫ = 0 := by
      have hf_eq : faceFoot (S.v j) (β j) F - S.v j a₀ = ∑ i ∈ F, β j F i • (S.v j i - S.v j a₀) := by
        calc faceFoot (S.v j) (β j) F - S.v j a₀
            = (∑ i, β j F i • S.v j i) - (∑ i, β j F i) • S.v j a₀ := by rw [faceFoot, hs, one_smul]
          _ = ∑ i, β j F i • (S.v j i - S.v j a₀) := by
                simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
          _ = ∑ i ∈ F, β j F i • (S.v j i - S.v j a₀) :=
                (Finset.sum_subset (Finset.subset_univ F) fun i _ hi => by rw [hz i hi, zero_smul]).symm
      have hm_eq : m j - S.v j a₀ = ∑ i ∈ S.C.R, S.lam i • (S.v j (p_rep i) - S.v j a₀) := by
        calc m j - S.v j a₀
            = (∑ i ∈ S.C.R, S.lam i • S.v j (p_rep i)) - (∑ i ∈ S.C.R, S.lam i) • S.v j a₀ := by
                rw [S.hlam_sum, one_smul]
          _ = ∑ i ∈ S.C.R, S.lam i • (S.v j (p_rep i) - S.v j a₀) := by
                simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have hdiff : faceFoot (S.v j) (β j) F - m j =
          (faceFoot (S.v j) (β j) F - S.v j a₀) - (m j - S.v j a₀) := by abel
      rw [hdiff, inner_sub_right, hf_eq, hm_eq, inner_sum, inner_sum]
      rw [Finset.sum_eq_zero fun i hi => by rw [real_inner_smul_right, ho i hi a₀ ha₀, mul_zero]]
      rw [Finset.sum_eq_zero fun i hi => by rw [real_inner_smul_right, ho (p_rep i) (hp_F i hi) a₀ ha₀, mul_zero]]
      ring
    have hpyth : ‖S.x_seq j - m j‖ ^ 2 =
        ‖S.x_seq j - faceFoot (S.v j) (β j) F‖ ^ 2 + ‖faceFoot (S.v j) (β j) F - m j‖ ^ 2 := by
      have heq : S.x_seq j - m j = (S.x_seq j - faceFoot (S.v j) (β j) F) + (faceFoot (S.v j) (β j) F - m j) := by
        abel
      rw [heq, norm_add_sq_real, horth_foot, mul_zero, add_zero]
    have hsq : ‖faceFoot (S.v j) (β j) F - m j‖ ^ 2 ≤ ‖S.x_seq j - m j‖ ^ 2 := by
      nlinarith [sq_nonneg ‖S.x_seq j - faceFoot (S.v j) (β j) F‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hnorm_zero : Tendsto (fun j => ‖S.x_seq j - m j‖) atTop (𝓝 0) := by
    have h := (hx_lim.sub hm_lim).norm
    simpa [sub_self] using h
  have hf_sub_m : Tendsto (fun j => faceFoot (S.v j) (β j) F - m j) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hle hnorm_zero)
  have hadd := hf_sub_m.add hm_lim
  rw [zero_add] at hadd
  exact hadd.congr fun j => sub_add_cancel _ _
set_option maxHeartbeats 5000000 in
lemma childCell_step_orth {d n ℓ : ℕ}
    (C : CellComb n ℓ)
    (v : Fin (n + 1) → E d)
    (x : E d)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (hβ_pos : ∀ F, C.IsAcceptable F → ∀ u ∈ C.minSet F, 0 < β F u)
    (hβ_zero : ∀ F, ∀ u ∉ F, β F u = 0)
    (hβ_out : ∀ F, C.IsAcceptable F → ∀ u ∉ C.minSet F, β F u = 0)
    (hβ_sum : ∀ F, C.IsAcceptable F → ∑ u : Fin (n + 1), β F u = 1)
    (hβ_orth : ∀ F, C.IsAcceptable F → ∀ a ∈ F, ∀ b ∈ F,
      ⟪x - faceFoot v β F, v a - v b⟫ = 0)
    (hstep_orth_min : ∀ s ∈ C.allChainSteps,
      ∀ a ∈ C.minSet Finset.univ, ∀ b ∈ C.minSet Finset.univ,
        ⟪v s.2 - v s.1, v a - v b⟫ = 0)
    (hstep_orth_step : ∀ s₁ ∈ C.allChainSteps, ∀ s₂ ∈ C.allChainSteps,
      s₁ ≠ s₂ → ⟪v s₁.2 - v s₁.1, v s₂.2 - v s₂.1⟫ = 0)
    (hacc : C.IsAcceptable Finset.univ)
    {stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hvf : IsValidFlag C.IsAcceptable β Finset.univ stop steps)
    (i₀ : Fin (ℓ + 1)) (hi₀ : i₀ ∈ C.R)
    (hdrop : stop ∩ C.Γ i₀ = ∅)
    (hkeep : ∀ i ∈ C.R, i ≠ i₀ → (stop ∩ C.Γ i).Nonempty) :
    let C' := childCell C hacc hvf i₀ hi₀ hdrop hkeep
    let v' := flagVertexMap v β steps
    (∀ s ∈ C'.allChainSteps,
      ∀ a ∈ C'.minSet Finset.univ, ∀ b ∈ C'.minSet Finset.univ,
        ⟪v' s.2 - v' s.1, v' a - v' b⟫ = 0) ∧
    (∀ s₁ ∈ C'.allChainSteps, ∀ s₂ ∈ C'.allChainSteps,
      s₁ ≠ s₂ → ⟪v' s₁.2 - v' s₁.1, v' s₂.2 - v' s₂.1⟫ = 0) := by
  intro C' v'
  have hnest := isValidFlag_steps_nested hvf
  have hsupp : ∀ F, C.IsAcceptable F → ∀ u, 0 < β F u ↔ u ∈ C.minSet F := fun F hF u =>
    ⟨fun hp => by by_contra hm; linarith [hβ_out F hF u hm], fun hm => hβ_pos F hF u hm⟩
  have hsteps_ne : steps ≠ [] := by
    cases hvf with
    | stop hnot => exact (hnot hacc).elim
    | step _ _ _ _ => exact List.cons_ne_nil _ _
  let last_idx : Fin steps.length := ⟨steps.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hsteps_ne) Nat.one_pos⟩
  let F_last := (steps.get last_idx).1
  have hF_last_acc : C.IsAcceptable F_last := (hnest.2.1 _ (List.get_mem steps last_idx)).2.1
  have hF_last_sub : ∀ p ∈ steps, F_last ⊆ p.1 := fun p hp => by
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hp
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt r.isLt) with hlt | heq
    · exact (hnest.2.2 r last_idx hlt).1
    · have : r = last_idx := Fin.ext heq; rw [this]
  have hstop_sub_last : stop ⊆ F_last := by
    have haux : ∀ {S st sp}, IsValidFlag C.IsAcceptable β S st sp →
        ∀ hne : sp ≠ [], st ⊆ (sp.get ⟨sp.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos⟩).1 := by
      intro S st sp hv
      induction hv with
      | stop _ => intro hne; exact (hne rfl).elim
      | @step S st a rest hacc' ha_mem ha_pos hrest ih =>
        intro _
        cases rest with
        | nil =>
          simp only [List.length_cons, List.length_nil, Nat.sub_self, List.get_eq_getElem, List.getElem_cons_zero]
          exact (isValidFlag_steps_nested hrest).1.trans (Finset.erase_subset a S)
        | cons b tl =>
          have h := ih (List.cons_ne_nil b tl)
          simpa [List.length_cons] using h
    exact haux hvf hsteps_ne
  have hmem_span : ∀ {F : Finset (Fin (n + 1))}, ∀ (uw : Fin (n + 1) → ℝ),
      (∀ i ∉ F, uw i = 0) → (∑ i : Fin (n + 1), uw i = 1) →
      ∀ (y : E d), (∀ a ∈ F, ∀ b ∈ F, ⟪y, v a - v b⟫ = 0) →
      ∀ a₀ ∈ F, ⟪y, (∑ i : Fin (n + 1), uw i • v i) - v a₀⟫ = 0 := by
    intro F uw hu_out hu_sum y hy a₀ ha₀
    have heq : (∑ i : Fin (n + 1), uw i • v i) - v a₀ = ∑ i ∈ F, uw i • (v i - v a₀) := by
      calc (∑ i, uw i • v i) - v a₀
          = (∑ i, uw i • v i) - (∑ i, uw i) • v a₀ := by rw [hu_sum, one_smul]
        _ = ∑ i, uw i • (v i - v a₀) := by simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        _ = ∑ i ∈ F, uw i • (v i - v a₀) :=
              (Finset.sum_subset (Finset.subset_univ F) fun i _ hi => by rw [hu_out i hi, zero_smul]).symm
    rw [heq, inner_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [real_inner_smul_right, hy i hi a₀ ha₀, mul_zero]
  have horth_min_of_orth_Flast : ∀ (y : E d),
      (∀ p ∈ F_last, ∀ q ∈ F_last, ⟪y, v p - v q⟫ = 0) →
      ∀ a ∈ C'.minSet Finset.univ, ∀ b ∈ C'.minSet Finset.univ,
        ⟪y, v' a - v' b⟫ = 0 := by
    intro y hy a ha b hb
    obtain ⟨a₀, ha₀⟩ := hF_last_acc.1
    have hpt : ∀ z ∈ C'.minSet Finset.univ, ⟪y, v' z - v a₀⟫ = 0 := by
      intro z hz
      have hmz := (C'.mem_minSet_iff Finset.univ z).mp hz
      rcases hmz with ⟨_, i, hiR', hzΓ'⟩ | ⟨γ, hγL', hfirst⟩
      · have hcond : ¬i = i₀ ∧ i ∈ C.R := by
          have := Finset.mem_erase.mp hiR'; exact ⟨this.1, this.2⟩
        have hzΓ : z ∈ stop ∩ C.Γ i := by simpa [C', childCell, hcond] using hzΓ'
        have hz_stop : z ∈ stop := (Finset.mem_inter.mp hzΓ).1
        rw [show v' z = v z from flagVertexMap_of_mem_stop v β hvf hz_stop]
        exact hy z (hstop_sub_last hz_stop) a₀ ha₀
      · rcases List.mem_cons.mp hγL' with rfl | hγ_old
        · have hz_head : z = (steps.get last_idx).2 := by
            have hne_rev : (steps.map Prod.snd).reverse ≠ [] := by simp [hsteps_ne]
            have h := (CellComb.firstIn_univ_head (steps.map Prod.snd).reverse hne_rev).symm.trans hfirst
            have hhead := Option.some.inj h
            rw [← hhead]
            simp only [List.head_reverse, List.getLast_eq_getElem, List.getElem_map]
            simp [last_idx, List.get_eq_getElem]
          rw [hz_head, show v' (steps.get last_idx).2 = faceFoot v β F_last from
            flagVertexMap_of_step v β hvf (List.get_mem steps last_idx)]
          exact hmem_span (β F_last) (hβ_zero F_last) (hβ_sum F_last hF_last_acc) y hy a₀ ha₀
        · have hz_stop : z ∈ stop := by
            have hm := (List.mem_filter.mp hγ_old).1
            obtain ⟨γ₀, _, rfl⟩ := List.mem_map.mp hm
            have hmem_f := (CellComb.firstIn_some_mem hfirst).1
            simpa using (List.mem_filter.mp hmem_f).2
          rw [show v' z = v z from flagVertexMap_of_mem_stop v β hvf hz_stop]
          exact hy z (hstop_sub_last hz_stop) a₀ ha₀
    have hsub : v' a - v' b = (v' a - v a₀) - (v' b - v a₀) := by abel
    rw [hsub, inner_sub_right, hpt a ha, hpt b hb, sub_self]
  have hstep_cases : ∀ s ∈ C'.allChainSteps,
      (∃ r : Fin steps.length, ∃ hr : r.val + 1 < steps.length,
        s.1 = (steps.get ⟨r.val + 1, hr⟩).2 ∧ s.2 = (steps.get r).2) ∨
      (s.1 ∈ stop ∧ s.2 ∈ stop ∧ s ∈ C.allChainSteps) := by
    intro s hs
    obtain ⟨γ, hγL', hsγ⟩ := List.mem_flatMap.mp hs
    rcases List.mem_cons.mp hγL' with rfl | hγ_old
    · have hrev := mem_chainSteps_reverse (steps.map Prod.snd) hsγ
      obtain ⟨r, hr, hu, hw⟩ := mem_chainSteps_map_snd_iff steps hrev
      exact Or.inl ⟨r, hr, hw.symm, hu.symm⟩
    · have hm := (List.mem_filter.mp hγ_old).1
      obtain ⟨γ₀, hγ₀L, rfl⟩ := List.mem_map.mp hm
      have hpair_mem : s.1 ∈ γ₀.filter (fun u => decide (u ∈ stop)) ∧
          s.2 ∈ γ₀.filter (fun u => decide (u ∈ stop)) := by
        have hmem_cs : ∀ (l : List (Fin (n + 1))) {t : Fin (n + 1) × Fin (n + 1)},
            t ∈ CellComb.chainSteps l → t.1 ∈ l ∧ t.2 ∈ l := by
          intro l; induction l with
          | nil => intro t ht; simp [CellComb.chainSteps] at ht
          | cons a tl ih =>
            cases tl with
            | nil => intro t ht; simp [CellComb.chainSteps] at ht
            | cons b rest =>
              intro t ht
              simp only [CellComb.chainSteps, List.mem_cons] at ht
              rcases ht with rfl | hrest
              · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem a (List.mem_cons_self ..)⟩
              · obtain ⟨h1, h2⟩ := ih hrest
                exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
        exact hmem_cs _ hsγ
      have hs1_stop : s.1 ∈ stop := by simpa using (List.mem_filter.mp hpair_mem.1).2
      have hs2_stop : s.2 ∈ stop := by simpa using (List.mem_filter.mp hpair_mem.2).2
      obtain ⟨pref, hpref⟩ := isValidFlag_chain_suffix_filter C hsupp hvf hγ₀L ⟨[], rfl⟩
        (fun _ _ => Finset.mem_univ _) (fun p hp x hx => by
          have : p = [] := by
            have := congrArg List.length hp; simp at this; exact this
          simp [this] at hx)
      have hs_in_γ₀ : s ∈ CellComb.chainSteps γ₀ := by
        rw [hpref]; exact chainSteps_append_right pref _ s (by simpa using hsγ)
      exact Or.inr ⟨hs1_stop, hs2_stop, List.mem_flatMap.mpr ⟨γ₀, hγ₀L, hs_in_γ₀⟩⟩
  have hold_step_orth_min : ∀ s ∈ C.allChainSteps, s.1 ∈ stop → s.2 ∈ stop →
      ∀ a ∈ C'.minSet Finset.univ, ∀ b ∈ C'.minSet Finset.univ,
        ⟪v s.2 - v s.1, v' a - v' b⟫ = 0 := by
    intro s hs hs1 hs2 a ha b hb
    have hM_orth : ∀ p ∈ C.minSet F_last, ∀ q ∈ C.minSet F_last,
        ⟪v s.2 - v s.1, v p - v q⟫ = 0 := by
      have hreach : ∀ p ∈ C.minSet F_last,
          ∃ r ∈ C.minSet Finset.univ, ⟪v s.2 - v s.1, v p - v r⟫ = 0 := by
        intro p hp
        rcases (C.mem_minSet_iff F_last p).mp hp with ⟨_, i, hiR, hpΓ⟩ | ⟨γ₀, hγ₀L, hfirst⟩
        · exact ⟨p, C.cluster_mem_minSet_univ hiR hpΓ, by rw [sub_self, inner_zero_right]⟩
        · have hp_mem := (CellComb.firstIn_some_mem hfirst).1
          let r := γ₀.head (C.L_nonempty γ₀ hγ₀L)
          have hr_min : r ∈ C.minSet Finset.univ :=
            (C.mem_minSet_iff Finset.univ r).mpr
              (Or.inr ⟨γ₀, hγ₀L, CellComb.firstIn_univ_head γ₀ (C.L_nonempty γ₀ hγ₀L)⟩)
          have hpref_orth : ∀ (l : List (Fin (n + 1))) (hne : l ≠ []) (q : Fin (n + 1)),
              q ∈ l → (∀ t ∈ CellComb.chainSteps l, t ≠ s) →
              (∀ t ∈ CellComb.chainSteps l, t ∈ C.allChainSteps) →
              ⟪v s.2 - v s.1, v q - v (l.head hne)⟫ = 0 := by
            intro l; induction l with
            | nil => intro hne; exact (hne rfl).elim
            | cons a tl ih =>
              intro _ q hq hne_s hmem_all
              rcases List.mem_cons.mp hq with rfl | hq_tl
              · simp
              · cases tl with
                | nil => exact (List.not_mem_nil hq_tl).elim
                | cons b rest =>
                  have hstep_mem : (a, b) ∈ CellComb.chainSteps (a :: b :: rest) :=
                    List.mem_cons_self ..
                  have h1 : ⟪v s.2 - v s.1, v b - v a⟫ = 0 :=
                    hstep_orth_step s hs (a, b) (hmem_all _ hstep_mem) (hne_s _ hstep_mem).symm
                  have h2 : ⟪v s.2 - v s.1, v q - v b⟫ = 0 :=
                    ih (List.cons_ne_nil b rest) q hq_tl
                      (fun t ht => hne_s t (List.mem_cons_of_mem _ ht))
                      (fun t ht => hmem_all t (List.mem_cons_of_mem _ ht))
                  have heq : v q - v a = (v q - v b) + (v b - v a) := by abel
                  rw [List.head_cons, heq, inner_add_right, h1, h2, add_zero]
          obtain ⟨pref, suff, hdecomp, _, hpref_out⟩ := CellComb.firstIn_eq_some_index hfirst
          let l := pref ++ [p]
          have hl_ne : l ≠ [] := by simp [l]
          have hl_head : l.head hl_ne = r := by
            dsimp only [r]
            have h1 : ∀ (x : List (Fin (n + 1))) (a : Fin (n + 1)) (y : List (Fin (n + 1)))
                (h₁ : x ++ [a] ≠ []) (h₂ : x ++ a :: y ≠ []),
                (x ++ [a]).head h₁ = (x ++ a :: y).head h₂ := by
              intro x a y h₁ h₂; cases x <;> rfl
            have h2 : γ₀ = pref ++ p :: suff := hdecomp
            have hne2 : pref ++ p :: suff ≠ [] := by rw [← h2]; exact C.L_nonempty γ₀ hγ₀L
            have hr_eq : γ₀.head (C.L_nonempty γ₀ hγ₀L) = (pref ++ p :: suff).head hne2 := by
              subst h2; rfl
            rw [hr_eq]
            exact h1 pref p suff hl_ne hne2
          have hsub_cs : ∀ t ∈ CellComb.chainSteps l, t ∈ CellComb.chainSteps γ₀ := by
            intro t ht
            have h1 : ∀ (x y : List (Fin (n + 1))),
                ∀ t ∈ CellComb.chainSteps x, t ∈ CellComb.chainSteps (x ++ y) := by
              intro x y; induction x with
              | nil => intro t ht; simp [CellComb.chainSteps] at ht
              | cons a rest ihx =>
                cases rest with
                | nil => intro t ht; simp [CellComb.chainSteps] at ht
                | cons b tl =>
                  intro t ht
                  simp only [List.cons_append, CellComb.chainSteps, List.mem_cons] at ht ⊢
                  rcases ht with rfl | hr
                  · exact Or.inl rfl
                  · exact Or.inr (ihx t hr)
            rw [hdecomp]
            have : pref ++ p :: suff = (pref ++ [p]) ++ suff := by simp
            rw [this]
            exact h1 l suff t ht
          have hne_s : ∀ t ∈ CellComb.chainSteps l, t ≠ s := by
            intro t ht heq
            subst heq
            have hfst_in_pref : ∀ (x : List (Fin (n + 1))) (z : Fin (n + 1)) {u : Fin (n + 1) × Fin (n + 1)},
                u ∈ CellComb.chainSteps (x ++ [z]) → u.1 ∈ x := by
              intro x z; induction x with
              | nil => intro u hu; simp [CellComb.chainSteps] at hu
              | cons a rest ihx =>
                cases rest with
                | nil =>
                  intro u hu
                  simp only [List.cons_append, List.nil_append, CellComb.chainSteps, List.mem_singleton] at hu
                  rw [hu]; exact List.mem_cons_self ..
                | cons b tl =>
                  intro u hu
                  simp only [List.cons_append, CellComb.chainSteps, List.mem_cons] at hu
                  rcases hu with rfl | hr
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem a (ihx hr)
            exact hpref_out t.1 (hfst_in_pref pref p ht) (hstop_sub_last hs1)
          refine ⟨r, hr_min, ?_⟩
          have h := hpref_orth l hl_ne p (by simp [l]) hne_s
            (fun t ht => List.mem_flatMap.mpr ⟨γ₀, hγ₀L, hsub_cs t ht⟩)
          rwa [hl_head] at h
      intro p hp q hq
      obtain ⟨r₁, hr₁, h1⟩ := hreach p hp
      obtain ⟨r₂, hr₂, h2⟩ := hreach q hq
      have h3 : ⟪v s.2 - v s.1, v r₁ - v r₂⟫ = 0 := hstep_orth_min s hs r₁ hr₁ r₂ hr₂
      have heq : v p - v q = (v p - v r₁) + (v r₁ - v r₂) - (v q - v r₂) := by abel
      rw [heq, inner_sub_right, inner_add_right, h1, h2, h3]; ring
    obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ ∈ C.minSet F_last := by
      obtain ⟨w, hw⟩ := hF_last_acc.2 i₀ hi₀
      exact ⟨w, (C.mem_minSet_iff F_last w).mpr
        (Or.inl ⟨(Finset.mem_inter.mp hw).1, i₀, hi₀, (Finset.mem_inter.mp hw).2⟩)⟩
    have hstop_eq_erase_last : stop = F_last.erase (steps.get last_idx).2 := by
      have haux : ∀ {S st sp}, IsValidFlag C.IsAcceptable β S st sp →
          ∀ hne : sp ≠ [],
            st = (sp.get ⟨sp.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos⟩).1.erase
              (sp.get ⟨sp.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos⟩).2 := by
        intro S st sp hv
        induction hv with
        | stop _ => intro hne; exact (hne rfl).elim
        | @step S st a rest hacc' ha_mem ha_pos hrest ih =>
          intro _
          cases rest with
          | nil =>
            cases hrest with
            | stop _ => simp
          | cons b tl =>
            have h := ih (List.cons_ne_nil b tl)
            simpa [List.length_cons] using h
      exact haux hvf hsteps_ne
    have hu_last_in_Γ₀ : (steps.get last_idx).2 ∈ C.Γ i₀ := by
      obtain ⟨w, hw⟩ := hF_last_acc.2 i₀ hi₀
      have hwF : w ∈ F_last := (Finset.mem_inter.mp hw).1
      have hwΓ : w ∈ C.Γ i₀ := (Finset.mem_inter.mp hw).2
      have hw_not_stop : w ∉ stop := fun h =>
        Finset.notMem_empty w (hdrop ▸ Finset.mem_inter.mpr ⟨h, hwΓ⟩)
      rw [hstop_eq_erase_last] at hw_not_stop
      have hw_eq : w = (steps.get last_idx).2 := by
        by_contra hne; exact hw_not_stop (Finset.mem_erase.mpr ⟨hne, hwF⟩)
      rwa [← hw_eq]
    have hpt : ∀ z ∈ C'.minSet Finset.univ, ⟪v s.2 - v s.1, v' z - v p₀⟫ = 0 := by
      intro z hz
      rcases (C'.mem_minSet_iff Finset.univ z).mp hz with ⟨_, i, hiR', hzΓ'⟩ | ⟨γ, hγL', hfirst⟩
      · have hcond : ¬i = i₀ ∧ i ∈ C.R := by
          have := Finset.mem_erase.mp hiR'; exact ⟨this.1, this.2⟩
        have hzΓ : z ∈ stop ∩ C.Γ i := by simpa [C', childCell, hcond] using hzΓ'
        have hz_stop : z ∈ stop := (Finset.mem_inter.mp hzΓ).1
        have hz_Γ₀ : z ∈ C.Γ i := (Finset.mem_inter.mp hzΓ).2
        have hz_minF : z ∈ C.minSet F_last := (C.mem_minSet_iff F_last z).mpr
          (Or.inl ⟨hstop_sub_last hz_stop, i, Finset.mem_of_mem_erase hiR', hz_Γ₀⟩)
        rw [show v' z = v z from flagVertexMap_of_mem_stop v β hvf hz_stop]
        exact hM_orth z hz_minF p₀ hp₀
      · rcases List.mem_cons.mp hγL' with rfl | hγ_old
        · have hz_head : z = (steps.get last_idx).2 := by
            have hne_rev : (steps.map Prod.snd).reverse ≠ [] := by simp [hsteps_ne]
            have h := (CellComb.firstIn_univ_head (steps.map Prod.snd).reverse hne_rev).symm.trans hfirst
            have hhead := Option.some.inj h
            rw [← hhead]
            simp only [List.head_reverse, List.getLast_eq_getElem, List.getElem_map]
            simp [last_idx, List.get_eq_getElem]
          rw [hz_head, show v' (steps.get last_idx).2 = faceFoot v β F_last from
            flagVertexMap_of_step v β hvf (List.get_mem steps last_idx)]
          have hsub_eq : faceFoot v β F_last - v p₀ = ∑ i ∈ C.minSet F_last, β F_last i • (v i - v p₀) := by
            calc faceFoot v β F_last - v p₀
                = (∑ i, β F_last i • v i) - (∑ i, β F_last i) • v p₀ := by
                    rw [faceFoot, hβ_sum F_last hF_last_acc, one_smul]
              _ = ∑ i, β F_last i • (v i - v p₀) := by
                    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
              _ = ∑ i ∈ C.minSet F_last, β F_last i • (v i - v p₀) :=
                    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
                      rw [hβ_out F_last hF_last_acc i hi, zero_smul]).symm
          rw [hsub_eq, inner_sum]
          exact Finset.sum_eq_zero fun i hi => by rw [real_inner_smul_right, hM_orth i hi p₀ hp₀, mul_zero]
        · have hm := (List.mem_filter.mp hγ_old).1
          obtain ⟨γ₀, hγ₀L, rfl⟩ := List.mem_map.mp hm
          have hz_mem_f := (CellComb.firstIn_some_mem hfirst).1
          have hz_stop : z ∈ stop := by simpa using (List.mem_filter.mp hz_mem_f).2
          have hz_minF : z ∈ C.minSet F_last := by
            refine (C.mem_minSet_iff F_last z).mpr (Or.inr ⟨γ₀, hγ₀L, ?_⟩)
            have haux_first : ∀ (l : List (Fin (n + 1))), (∀ w ∈ l, w ∈ F_last → w ∈ stop) →
                CellComb.firstIn l F_last = CellComb.firstIn (l.filter (fun u => decide (u ∈ stop))) Finset.univ := by
              intro l hl
              induction l with
              | nil => simp [CellComb.firstIn]
              | cons a tl ih =>
                by_cases hastop : a ∈ stop
                · have haF : a ∈ F_last := hstop_sub_last hastop
                  simp [CellComb.firstIn, haF, hastop]
                · have haF : a ∉ F_last := fun h => hastop (hl a (List.mem_cons_self ..) h)
                  rw [CellComb.firstIn, List.find?_cons_of_neg (by simpa using haF),
                      List.filter_cons_of_neg (by simpa using hastop)]
                  exact ih fun w hw => hl w (List.mem_cons_of_mem a hw)
            have hno_del_in_Flast : ∀ w ∈ γ₀, w ∈ F_last → w ∈ stop := by
              intro w hwγ₀ hwF
              rw [hstop_eq_erase_last]
              refine Finset.mem_erase.mpr ⟨?_, hwF⟩
              intro heq; subst heq
              exact C.L_disjoint_Γ γ₀ hγ₀L i₀ _ hwγ₀ hu_last_in_Γ₀
            rw [haux_first γ₀ hno_del_in_Flast]; exact hfirst
          rw [show v' z = v z from flagVertexMap_of_mem_stop v β hvf hz_stop]
          exact hM_orth z hz_minF p₀ hp₀
    have hsub : v' a - v' b = (v' a - v p₀) - (v' b - v p₀) := by abel
    rw [hsub, inner_sub_right, hpt a ha, hpt b hb, sub_self]
  refine ⟨?_, ?_⟩
  ·
    intro s hs a ha b hb
    rcases hstep_cases s hs with ⟨r, hr, hs1, hs2⟩ | ⟨hs1, hs2, hs_old⟩
    · let F₁ := (steps.get r).1
      let F₂ := (steps.get ⟨r.val + 1, hr⟩).1
      have h21 : F₂ ⊆ F₁ := (hnest.2.2 r ⟨r.val + 1, hr⟩ (Nat.lt_succ_self _)).1
      have hlast2 : F_last ⊆ F₂ := hF_last_sub _ (List.get_mem steps ⟨r.val + 1, hr⟩)
      have hacc₁ : C.IsAcceptable F₁ := (hnest.2.1 _ (List.get_mem steps r)).2.1
      have hacc₂ : C.IsAcceptable F₂ := (hnest.2.1 _ (List.get_mem steps ⟨r.val + 1, hr⟩)).2.1
      have hv1 : v' s.1 = faceFoot v β F₂ := by
        rw [hs1]; exact flagVertexMap_of_step v β hvf (List.get_mem steps ⟨r.val + 1, hr⟩)
      have hv2 : v' s.2 = faceFoot v β F₁ := by
        rw [hs2]; exact flagVertexMap_of_step v β hvf (List.get_mem steps r)
      rw [hv1, hv2]
      exact horth_min_of_orth_Flast _ (fun p hp q hq =>
        foot_step_orth v x β h21 (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂) (hlast2 hp) (hlast2 hq))
        a ha b hb
    · rw [show v' s.2 = v s.2 from flagVertexMap_of_mem_stop v β hvf hs2,
          show v' s.1 = v s.1 from flagVertexMap_of_mem_stop v β hvf hs1]
      exact hold_step_orth_min s hs_old hs1 hs2 a ha b hb
  ·
    intro s₁ hs₁ s₂ hs₂ hne12
    rcases hstep_cases s₁ hs₁ with ⟨r₁, hr₁, h1a, h1b⟩ | ⟨h1a, h1b, h1_old⟩
    · let F₁ := (steps.get r₁).1
      let F₂ := (steps.get ⟨r₁.val + 1, hr₁⟩).1
      have h21 : F₂ ⊆ F₁ := (hnest.2.2 r₁ ⟨r₁.val + 1, hr₁⟩ (Nat.lt_succ_self _)).1
      have hlast2 : F_last ⊆ F₂ := hF_last_sub _ (List.get_mem steps ⟨r₁.val + 1, hr₁⟩)
      have hacc₁ : C.IsAcceptable F₁ := (hnest.2.1 _ (List.get_mem steps r₁)).2.1
      have hacc₂ : C.IsAcceptable F₂ := (hnest.2.1 _ (List.get_mem steps ⟨r₁.val + 1, hr₁⟩)).2.1
      have hv1a : v' s₁.1 = faceFoot v β F₂ := by
        rw [h1a]; exact flagVertexMap_of_step v β hvf (List.get_mem steps ⟨r₁.val + 1, hr₁⟩)
      have hv1b : v' s₁.2 = faceFoot v β F₁ := by
        rw [h1b]; exact flagVertexMap_of_step v β hvf (List.get_mem steps r₁)
      rcases hstep_cases s₂ hs₂ with ⟨r₂, hr₂, h2a, h2b⟩ | ⟨h2a, h2b, _⟩
      · have hr_ne : r₁.val ≠ r₂.val := fun heq => hne12 (Prod.ext
          (by rw [h1a, h2a]; exact congrArg Prod.snd (congrArg steps.get (Fin.ext (by dsimp; omega))))
          (by rw [h1b, h2b]; exact congrArg Prod.snd (congrArg steps.get (Fin.ext heq))))
        have hv2a : v' s₂.1 = faceFoot v β (steps.get ⟨r₂.val + 1, hr₂⟩).1 := by
          rw [h2a]; exact flagVertexMap_of_step v β hvf (List.get_mem steps ⟨r₂.val + 1, hr₂⟩)
        have hv2b : v' s₂.2 = faceFoot v β (steps.get r₂).1 := by
          rw [h2b]; exact flagVertexMap_of_step v β hvf (List.get_mem steps r₂)
        rw [hv1a, hv1b, hv2a, hv2b]
        rcases lt_or_gt_of_ne hr_ne with hlt | hgt
        · let F₃ := (steps.get r₂).1
          let F₄ := (steps.get ⟨r₂.val + 1, hr₂⟩).1
          have h32 : F₃ ⊆ F₂ := by
            by_cases heq : r₁.val + 1 = r₂.val
            · have : (⟨r₁.val + 1, hr₁⟩ : Fin steps.length) = r₂ := Fin.ext heq
              simp [F₂, F₃, this]
            · exact (hnest.2.2 ⟨r₁.val + 1, hr₁⟩ r₂ (by dsimp; omega)).1
          have h43 : F₄ ⊆ F₃ := (hnest.2.2 r₂ ⟨r₂.val + 1, hr₂⟩ (Nat.lt_succ_self _)).1
          have hacc₃ : C.IsAcceptable F₃ := (hnest.2.1 _ (List.get_mem steps r₂)).2.1
          have hacc₄ : C.IsAcceptable F₄ := (hnest.2.1 _ (List.get_mem steps ⟨r₂.val + 1, hr₂⟩)).2.1
          obtain ⟨a₀, ha₀⟩ := hacc₄.1
          have hdiff : faceFoot v β F₃ - faceFoot v β F₄ =
              (faceFoot v β F₃ - v a₀) - (faceFoot v β F₄ - v a₀) := by abel
          rw [hdiff, inner_sub_right]
          have hA : ⟪faceFoot v β F₁ - faceFoot v β F₂, faceFoot v β F₃ - v a₀⟫ = 0 :=
            hmem_span (β F₃) (hβ_zero F₃) (hβ_sum F₃ hacc₃) _
              (fun p hp q hq => foot_step_orth v x β h21 (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂) (h32 hp) (h32 hq))
              a₀ (h43 ha₀)
          have hB : ⟪faceFoot v β F₁ - faceFoot v β F₂, faceFoot v β F₄ - v a₀⟫ = 0 :=
            hmem_span (β F₄) (hβ_zero F₄) (hβ_sum F₄ hacc₄) _
              (fun p hp q hq => foot_step_orth v x β h21 (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂) (h32 (h43 hp)) (h32 (h43 hq)))
              a₀ ha₀
          rw [hA, hB, sub_self]
        · let F₃ := (steps.get r₂).1
          let F₄ := (steps.get ⟨r₂.val + 1, hr₂⟩).1
          have h43 : F₄ ⊆ F₃ := (hnest.2.2 r₂ ⟨r₂.val + 1, hr₂⟩ (Nat.lt_succ_self _)).1
          have h14 : F₁ ⊆ F₄ := by
            by_cases heq : r₂.val + 1 = r₁.val
            · have : (⟨r₂.val + 1, hr₂⟩ : Fin steps.length) = r₁ := Fin.ext heq
              simp [F₁, F₄, this]
            · exact (hnest.2.2 ⟨r₂.val + 1, hr₂⟩ r₁ (by dsimp; omega)).1
          have hacc₃ : C.IsAcceptable F₃ := (hnest.2.1 _ (List.get_mem steps r₂)).2.1
          have hacc₄ : C.IsAcceptable F₄ := (hnest.2.1 _ (List.get_mem steps ⟨r₂.val + 1, hr₂⟩)).2.1
          obtain ⟨a₀, ha₀⟩ := hacc₂.1
          rw [real_inner_comm]
          change ⟪faceFoot v β F₃ - faceFoot v β F₄, faceFoot v β F₁ - faceFoot v β F₂⟫ = 0
          have hdiff : faceFoot v β F₁ - faceFoot v β F₂ =
              (faceFoot v β F₁ - v a₀) - (faceFoot v β F₂ - v a₀) := by abel
          rw [hdiff, inner_sub_right]
          have hA : ⟪faceFoot v β F₃ - faceFoot v β F₄, faceFoot v β F₁ - v a₀⟫ = 0 :=
            hmem_span (β F₁) (hβ_zero F₁) (hβ_sum F₁ hacc₁) _
              (fun p hp q hq => foot_step_orth v x β h43 (hβ_orth F₃ hacc₃) (hβ_orth F₄ hacc₄) (h14 hp) (h14 hq))
              a₀ (h21 ha₀)
          have hB : ⟪faceFoot v β F₃ - faceFoot v β F₄, faceFoot v β F₂ - v a₀⟫ = 0 :=
            hmem_span (β F₂) (hβ_zero F₂) (hβ_sum F₂ hacc₂) _
              (fun p hp q hq => foot_step_orth v x β h43 (hβ_orth F₃ hacc₃) (hβ_orth F₄ hacc₄) (h14 (h21 hp)) (h14 (h21 hq)))
              a₀ ha₀
          rw [hA, hB, sub_self]
      · rw [hv1a, hv1b,
            show v' s₂.2 = v s₂.2 from flagVertexMap_of_mem_stop v β hvf h2b,
            show v' s₂.1 = v s₂.1 from flagVertexMap_of_mem_stop v β hvf h2a]
        exact foot_step_orth v x β h21 (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂)
          (hlast2 (hstop_sub_last h2b)) (hlast2 (hstop_sub_last h2a))
    · rcases hstep_cases s₂ hs₂ with ⟨r₂, hr₂, h2a, h2b⟩ | ⟨h2a, h2b, h2_old⟩
      · rw [real_inner_comm]
        let F₁ := (steps.get r₂).1
        let F₂ := (steps.get ⟨r₂.val + 1, hr₂⟩).1
        have h21 : F₂ ⊆ F₁ := (hnest.2.2 r₂ ⟨r₂.val + 1, hr₂⟩ (Nat.lt_succ_self _)).1
        have hlast2 : F_last ⊆ F₂ := hF_last_sub _ (List.get_mem steps ⟨r₂.val + 1, hr₂⟩)
        have hacc₁ : C.IsAcceptable F₁ := (hnest.2.1 _ (List.get_mem steps r₂)).2.1
        have hacc₂ : C.IsAcceptable F₂ := (hnest.2.1 _ (List.get_mem steps ⟨r₂.val + 1, hr₂⟩)).2.1
        rw [show v' s₂.1 = faceFoot v β F₂ by rw [h2a]; exact flagVertexMap_of_step v β hvf (List.get_mem steps ⟨r₂.val + 1, hr₂⟩),
            show v' s₂.2 = faceFoot v β F₁ by rw [h2b]; exact flagVertexMap_of_step v β hvf (List.get_mem steps r₂),
            show v' s₁.2 = v s₁.2 from flagVertexMap_of_mem_stop v β hvf h1b,
            show v' s₁.1 = v s₁.1 from flagVertexMap_of_mem_stop v β hvf h1a]
        exact foot_step_orth v x β h21 (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂)
          (hlast2 (hstop_sub_last h1b)) (hlast2 (hstop_sub_last h1a))
      · rw [show v' s₁.2 = v s₁.2 from flagVertexMap_of_mem_stop v β hvf h1b,
            show v' s₁.1 = v s₁.1 from flagVertexMap_of_mem_stop v β hvf h1a,
            show v' s₂.2 = v s₂.2 from flagVertexMap_of_mem_stop v β hvf h2b,
            show v' s₂.1 = v s₂.1 from flagVertexMap_of_mem_stop v β hvf h2a]
        exact hstep_orth_step s₁ h1_old s₂ h2_old hne12
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma isValidFlag_congr_support {n : ℕ}
    (acc : Finset (Fin (n + 1)) → Prop)
    {β₁ β₂ : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    (hsupp : ∀ F, acc F → ∀ u, 0 < β₁ F u ↔ 0 < β₂ F u)
    {S stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hv : IsValidFlag acc β₁ S stop steps) :
    IsValidFlag acc β₂ S stop steps := by
  induction hv with
  | stop h => exact IsValidFlag.stop h
  | step hacc ha_mem ha_pos _ ih =>
    exact IsValidFlag.step hacc ha_mem ((hsupp _ hacc _).mp ha_pos) ih
set_option maxHeartbeats 5000000 in
lemma ortho_path_subseq {d L p : ℕ} (o : Fin (L + 1) → E d)
    (ho_ne : ∀ k : Fin L, o k.succ - o k.castSucc ≠ 0)
    (ho_orth : ∀ k₁ k₂ : Fin L, k₁ ≠ k₂ →
      ⟪o k₁.succ - o k₁.castSucc, o k₂.succ - o k₂.castSucc⟫ = 0)
    (idx : Fin (p + 1) → Fin (L + 1))
    (hmono : StrictMono idx) :
    (∀ k : Fin p, o (idx k.succ) - o (idx k.castSucc) ≠ 0) ∧
    (∀ k₁ k₂ : Fin p, k₁ ≠ k₂ →
      ⟪o (idx k₁.succ) - o (idx k₁.castSucc), o (idx k₂.succ) - o (idx k₂.castSucc)⟫ = 0) := by
  have htelescope : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ L),
      o ⟨b, by omega⟩ - o ⟨a, by omega⟩ =
        ∑ m ∈ Finset.Ico a b, (if hm : m < L then o ⟨m + 1, by omega⟩ - o ⟨m, by omega⟩ else 0) := by
    intro a b hab hb
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hle : a ≤ b := by omega
        have hbL : b < L := by omega
        rw [Finset.sum_Ico_succ_top hle, dif_pos hbL, ← ih hle (by omega)]
        abel
  have hinner_Ico : ∀ (a₁ b₁ a₂ b₂ : ℕ) (h1 : a₁ ≤ b₁) (hb1 : b₁ ≤ L) (h2 : a₂ ≤ b₂) (hb2 : b₂ ≤ L),
      Disjoint (Finset.Ico a₁ b₁) (Finset.Ico a₂ b₂) →
      ⟪o ⟨b₁, by omega⟩ - o ⟨a₁, by omega⟩, o ⟨b₂, by omega⟩ - o ⟨a₂, by omega⟩⟫ = 0 := by
    intro a₁ b₁ a₂ b₂ h1 hb1 h2 hb2 hdisj
    rw [htelescope a₁ b₁ h1 hb1, htelescope a₂ b₂ h2 hb2, sum_inner]
    refine Finset.sum_eq_zero fun m₁ hm₁ => ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
    have hm₁L : m₁ < L := by have := (Finset.mem_Ico.mp hm₁).2; omega
    have hm₂L : m₂ < L := by have := (Finset.mem_Ico.mp hm₂).2; omega
    have hne : m₁ ≠ m₂ := fun heq => Finset.disjoint_left.mp hdisj hm₁ (heq ▸ hm₂)
    rw [dif_pos hm₁L, dif_pos hm₂L]
    exact ho_orth ⟨m₁, hm₁L⟩ ⟨m₂, hm₂L⟩ (fun h => hne (congrArg Fin.val h))
  refine ⟨?_, ?_⟩
  · intro k h0
    have hlt : (idx k.castSucc).val < (idx k.succ).val := hmono (by simp)
    have hle : (idx k.castSucc).val ≤ (idx k.succ).val := hlt.le
    have hbd : (idx k.succ).val ≤ L := Nat.le_of_lt_succ (idx k.succ).isLt
    let m₀ := (idx k.castSucc).val
    have hm₀L : m₀ < L := by omega
    have hm₀_mem : m₀ ∈ Finset.Ico (idx k.castSucc).val (idx k.succ).val :=
      Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
    have hinner : ⟪o ⟨m₀ + 1, by omega⟩ - o ⟨m₀, by omega⟩, o (idx k.succ) - o (idx k.castSucc)⟫ =
        ‖o ⟨m₀ + 1, by omega⟩ - o ⟨m₀, by omega⟩‖ ^ 2 := by
      have heq := htelescope (idx k.castSucc).val (idx k.succ).val hle hbd
      rw [show o (idx k.succ) - o (idx k.castSucc) =
            o ⟨(idx k.succ).val, by omega⟩ - o ⟨(idx k.castSucc).val, by omega⟩ by rfl,
          heq, inner_sum]
      rw [Finset.sum_eq_single m₀]
      · rw [dif_pos hm₀L, real_inner_self_eq_norm_sq]
      · intro m hm hne
        have hmL : m < L := by have := (Finset.mem_Ico.mp hm).2; omega
        rw [dif_pos hmL]
        exact ho_orth ⟨m₀, hm₀L⟩ ⟨m, hmL⟩ (fun h => hne (congrArg Fin.val h).symm)
      · intro hn; exact (hn hm₀_mem).elim
    rw [h0, inner_zero_right] at hinner
    have hzero : o ⟨m₀ + 1, by omega⟩ - o ⟨m₀, by omega⟩ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hinner.symm)
    exact ho_ne ⟨m₀, hm₀L⟩ hzero
  · intro k₁ k₂ hne
    have hdisj : Disjoint (Finset.Ico (idx k₁.castSucc).val (idx k₁.succ).val)
        (Finset.Ico (idx k₂.castSucc).val (idx k₂.succ).val) := by
      refine Finset.disjoint_left.mpr fun m hm1 hm2 => ?_
      have ⟨h1l, h1u⟩ := Finset.mem_Ico.mp hm1
      have ⟨h2l, h2u⟩ := Finset.mem_Ico.mp hm2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have : (idx k₁.succ).val ≤ (idx k₂.castSucc).val :=
          hmono.monotone (show k₁.succ ≤ k₂.castSucc by simp [Fin.le_def]; omega)
        omega
      · have : (idx k₂.succ).val ≤ (idx k₁.castSucc).val :=
          hmono.monotone (show k₂.succ ≤ k₁.castSucc by simp [Fin.le_def]; omega)
        omega
    exact hinner_Ico _ _ _ _ (hmono (by simp)).le (Nat.le_of_lt_succ (idx k₁.succ).isLt)
      (hmono (by simp)).le (Nat.le_of_lt_succ (idx k₂.succ).isLt) hdisj
set_option maxHeartbeats 5000000 in
lemma c_ord_subset {d n : ℕ} (c : Fin (n + 1) → E d)
    {Γ Γ' : Finset (Fin (n + 1))} (hsub : Γ' ⊆ Γ) (hΓ'_ne : Γ'.Nonempty)
    (e : Fin Γ.card ≃ {x : Fin (n + 1) // x ∈ Γ})
    (he_ne : ∀ k : Fin (Γ.card - 1),
      c (e ⟨k.val + 1, by omega⟩).val - c (e ⟨k.val, by omega⟩).val ≠ 0)
    (he_orth : ∀ k₁ k₂ : Fin (Γ.card - 1), k₁ ≠ k₂ →
      ⟪c (e ⟨k₁.val + 1, by omega⟩).val - c (e ⟨k₁.val, by omega⟩).val,
       c (e ⟨k₂.val + 1, by omega⟩).val - c (e ⟨k₂.val, by omega⟩).val⟫ = 0) :
    ∃ e' : Fin Γ'.card ≃ {x : Fin (n + 1) // x ∈ Γ'},
      (∀ k : Fin (Γ'.card - 1),
        c (e' ⟨k.val + 1, by omega⟩).val - c (e' ⟨k.val, by omega⟩).val ≠ 0) ∧
      (∀ k₁ k₂ : Fin (Γ'.card - 1), k₁ ≠ k₂ →
        ⟪c (e' ⟨k₁.val + 1, by omega⟩).val - c (e' ⟨k₁.val, by omega⟩).val,
         c (e' ⟨k₂.val + 1, by omega⟩).val - c (e' ⟨k₂.val, by omega⟩).val⟫ = 0) := by
  let S : Finset (Fin Γ.card) := Finset.univ.filter (fun k => (e k).val ∈ Γ')
  have hS_card : S.card = Γ'.card := by
    refine Finset.card_bij (fun k _ => (e k).val) ?_ ?_ ?_
    · intro k hk; exact (Finset.mem_filter.mp hk).2
    · intro k₁ _ k₂ _ heq; exact e.injective (Subtype.ext heq)
    · intro x hx
      refine ⟨e.symm ⟨x, hsub hx⟩, ?_, by simp⟩
      simp [S, hx]
  have hΓ_pos : 0 < Γ.card := Finset.card_pos.mpr (hΓ'_ne.mono hsub)
  have hΓ'_pos : 0 < Γ'.card := Finset.card_pos.mpr hΓ'_ne
  let iso : Fin Γ'.card ≃o S := S.orderIsoOfFin hS_card
  let e' : Fin Γ'.card ≃ {x : Fin (n + 1) // x ∈ Γ'} :=
    { toFun := fun k => ⟨(e (iso k).val).val, (Finset.mem_filter.mp (iso k).property).2⟩
      invFun := fun x => iso.symm ⟨e.symm ⟨x.val, hsub x.property⟩, by simp [S, x.property]⟩
      left_inv := fun k => by simp
      right_inv := fun x => by simp }
  let L := Γ.card - 1
  let p := Γ'.card - 1
  let o : Fin (L + 1) → E d := fun k => c (e ⟨k.val, by omega⟩).val
  let idx : Fin (p + 1) → Fin (L + 1) := fun k => ⟨(iso ⟨k.val, by omega⟩).val.val, by omega⟩
  have hmono : StrictMono idx := fun a b hab => by
    have hlt_val : a.val < b.val := hab
    have h1 : (⟨a.val, by omega⟩ : Fin Γ'.card) < ⟨b.val, by omega⟩ := hlt_val
    exact iso.strictMono h1
  have hsub_ortho := ortho_path_subseq o he_ne he_orth idx hmono
  refine ⟨e', ?_, ?_⟩
  · intro k; exact hsub_ortho.1 k
  · intro k₁ k₂ hne; exact hsub_ortho.2 k₁ k₂ hne
set_option maxHeartbeats 5000000 in
lemma exists_subseq_of_filter_map {α : Type*} (L : List (List α)) (p : α → Bool) :
    let L_old := (L.map (fun γ => γ.filter p)).filter (fun γ => !γ.isEmpty)
    ∃ f : Fin L_old.length → Fin L.length,
      StrictMono f ∧
      ∀ idx : Fin L_old.length, L_old.get idx = (L.get (f idx)).filter p := by
  induction L with
  | nil =>
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | cons hd tl ih =>
    obtain ⟨f_tl, hmono_tl, hget_tl⟩ := ih
    have haux : ∀ (x : List α) (xs : List (List α)),
        (List.map (fun γ => γ.filter p) (x :: xs)).filter (fun γ => !γ.isEmpty) =
        if (!(x.filter p).isEmpty) = true then
          x.filter p :: (xs.map (fun γ => γ.filter p)).filter (fun γ => !γ.isEmpty)
        else
          (xs.map (fun γ => γ.filter p)).filter (fun γ => !γ.isEmpty) := by
      intro x xs
      simp only [List.map_cons, List.filter_cons]
    by_cases hne : (!(hd.filter p).isEmpty) = true
    · have heq : (List.map (fun γ => γ.filter p) (hd :: tl)).filter (fun γ => !γ.isEmpty) =
          hd.filter p :: (tl.map (fun γ => γ.filter p)).filter (fun γ => !γ.isEmpty) := by
        rw [haux hd tl, if_pos hne]
      let f : Fin ((hd.filter p :: (tl.map (fun γ => γ.filter p)).filter (fun γ => !γ.isEmpty)).length) →
          Fin ((hd :: tl).length) := Fin.cases 0 (fun i => (f_tl i).succ)
      refine ⟨fun i => f (i.cast (congrArg List.length heq)), ?_, ?_⟩
      · intro i j hij
        show f (i.cast (congrArg List.length heq)) < f (j.cast (congrArg List.length heq))
        have hij' : i.cast (congrArg List.length heq) < j.cast (congrArg List.length heq) := hij
        generalize i.cast (congrArg List.length heq) = i' at hij' ⊢
        generalize j.cast (congrArg List.length heq) = j' at hij' ⊢
        cases i' using Fin.cases with
        | zero =>
          cases j' using Fin.cases with
          | zero => exact (lt_irrefl _ hij').elim
          | succ j'' => exact Fin.succ_pos _
        | succ i'' =>
          cases j' using Fin.cases with
          | zero => exact (Nat.not_lt_zero _ hij').elim
          | succ j'' => exact Fin.succ_lt_succ_iff.mpr (hmono_tl (Fin.succ_lt_succ_iff.mp hij'))
      · intro i
        have hget_cast : ∀ (l₁ l₂ : List (List α)) (hl : l₁ = l₂) (k : Fin l₁.length),
            l₁.get k = l₂.get (k.cast (congrArg List.length hl)) := by
          intro l₁ l₂ hl k; subst hl; rfl
        rw [hget_cast _ _ heq i]
        change (hd.filter p :: (tl.map (fun γ => γ.filter p)).filter (fun γ => !γ.isEmpty)).get
            (i.cast (congrArg List.length heq)) =
          ((hd :: tl).get (f (i.cast (congrArg List.length heq)))).filter p
        generalize i.cast (congrArg List.length heq) = i'
        cases i' using Fin.cases with
        | zero => rfl
        | succ i'' => exact hget_tl i''
    · have heq : (List.map (fun γ => γ.filter p) (hd :: tl)).filter (fun γ => !γ.isEmpty) =
          (tl.map (fun γ => γ.filter p)).filter (fun γ => !γ.isEmpty) := by
        rw [haux hd tl, if_neg hne]
      refine ⟨fun i => (f_tl (i.cast (congrArg List.length heq))).succ, ?_, ?_⟩
      · intro i j hij
        exact Fin.succ_lt_succ_iff.mpr (hmono_tl hij)
      · intro i
        have hget_cast : ∀ (l₁ l₂ : List (List α)) (hl : l₁ = l₂) (k : Fin l₁.length),
            l₁.get k = l₂.get (k.cast (congrArg List.length hl)) := by
          intro l₁ l₂ hl k; subst hl; rfl
        rw [hget_cast _ _ heq i]
        exact hget_tl (i.cast (congrArg List.length heq))
set_option maxHeartbeats 5000000 in
theorem CompatSeq.eventually_dissectable {d n ℓ : ℕ} (S : CompatSeq d n ℓ)
    (hb_orth : ∀ i j : Fin ℓ, i ≠ j →
      ⟪S.b i.succ - S.b i.castSucc, S.b j.succ - S.b j.castSucc⟫ = 0)
    (hb_ne : ∀ i : Fin ℓ, S.b i.succ - S.b i.castSucc ≠ 0)
    (hfoot : ∀ i₁ ∈ S.C.R, ∀ i₂ ∈ S.C.R,
      ⟪(∑ i : Fin (ℓ + 1), ((ℓ : ℝ) + 1)⁻¹ • S.b i) -
       (∑ i ∈ S.C.R, S.lam i • S.b i), S.b i₁ - S.b i₂⟫ = 0) :
    ∀ᶠ j in atTop, HasRelOrthoDissection (m := n) (convexHull ℝ (Set.range (S.v j))) := by
  suffices h : ∀ k : ℕ, ∀ (S : CompatSeq d n ℓ), S.C.R.card = k →
      (∀ i j : Fin ℓ, i ≠ j → ⟪S.b i.succ - S.b i.castSucc, S.b j.succ - S.b j.castSucc⟫ = 0) →
      (∀ i : Fin ℓ, S.b i.succ - S.b i.castSucc ≠ 0) →
      (∀ i₁ ∈ S.C.R, ∀ i₂ ∈ S.C.R,
        ⟪(∑ i : Fin (ℓ + 1), ((ℓ : ℝ) + 1)⁻¹ • S.b i) -
         (∑ i ∈ S.C.R, S.lam i • S.b i), S.b i₁ - S.b i₂⟫ = 0) →
      ∀ᶠ j in atTop, HasRelOrthoDissection (m := n) (convexHull ℝ (Set.range (S.v j))) by
    exact h S.C.R.card S rfl hb_orth hb_ne hfoot
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hk hb_orth hb_ne hfoot
    by_cases hR : S.C.R.Nonempty
    · classical
      let hcentre := S.centre_lemma
      let Pβ : ℕ → (Finset (Fin (n + 1)) → Fin (n + 1) → ℝ) → Prop := fun j βF =>
        (∀ F, S.C.IsAcceptable F → ∀ a ∈ S.C.minSet F, 0 < βF F a) ∧
        (∀ F, S.C.IsAcceptable F → ∀ a ∉ S.C.minSet F, βF F a = 0) ∧
        (∀ F, S.C.IsAcceptable F → ∑ a : Fin (n + 1), βF F a = 1) ∧
        (∀ F, S.C.IsAcceptable F → ∀ a ∈ F, ∀ b ∈ F,
          ⟪S.x_seq j - faceFoot (S.v j) βF F, S.v j a - S.v j b⟫ = 0)
      let βj : ℕ → Finset (Fin (n + 1)) → Fin (n + 1) → ℝ := fun j F =>
        if hj : ∃ βF, Pβ j βF then
          if S.C.IsAcceptable F then hj.choose F else 0
        else 0
      have hβj_ev : ∀ᶠ j in atTop, Pβ j (βj j) := by
        filter_upwards [hcentre] with j hj
        have hex : ∃ βF, Pβ j βF := hj
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro F hF a ha; simpa [βj, dif_pos hex, if_pos hF] using hex.choose_spec.1 F hF a ha
        · intro F hF a ha; simpa [βj, dif_pos hex, if_pos hF] using hex.choose_spec.2.1 F hF a ha
        · intro F hF; simpa [βj, dif_pos hex, if_pos hF] using hex.choose_spec.2.2.1 F hF
        · intro F hF a ha b hb
          have hff : faceFoot (S.v j) (βj j) F = faceFoot (S.v j) hex.choose F := by
            simp [faceFoot, βj, dif_pos hex, if_pos hF]
          rw [hff]; exact hex.choose_spec.2.2.2 F hF a ha b hb
      have hβj_zero : ∀ j F u, u ∉ F → βj j F u = 0 := fun j F u hu => by
        by_cases hex : ∃ βF, Pβ j βF
        · by_cases hF : S.C.IsAcceptable F
          · simpa [βj, dif_pos hex, if_pos hF] using
              hex.choose_spec.2.1 F hF u fun hm => hu (S.C.minSet_subset F hm)
          · simp [βj, dif_pos hex, if_neg hF]
        · simp [βj, dif_neg hex]
      let β₀ : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ := fun F u =>
        if u ∈ S.C.minSet F then 1 else 0
      have hsupp_ev : ∀ᶠ j in atTop, ∀ F, S.C.IsAcceptable F → ∀ u,
          0 < βj j F u ↔ 0 < β₀ F u := by
        filter_upwards [hβj_ev] with j hj F hF u
        dsimp only [β₀]
        by_cases hu : u ∈ S.C.minSet F
        · simp [if_pos hu, hj.1 F hF u hu]
        · simp [if_neg hu, hj.2.1 F hF u hu]
      obtain ⟨ι, flags, hvalid₀, hinj₀, hcomplete₀⟩ := exists_enum_isValidFlag S.C.IsAcceptable β₀
      have hacc_univ : S.C.IsAcceptable Finset.univ :=
        ⟨⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_univ _⟩, fun i hi => by
          simpa using S.C.Γ_nonempty i hi⟩
      let b_bar : E d := ∑ i : Fin (ℓ + 1), ((ℓ : ℝ) + 1)⁻¹ • S.b i
      let a_R : E d := ∑ i ∈ S.C.R, S.lam i • S.b i
      have ⟨ho_ne, ho_orth⟩ := S.ho_orth_nonempty hR
      have hflag_ev : ∀ a : Fin ι,
          ∀ᶠ j in atTop,
            HasRelOrthoDissection (m := n)
              (convexHull ℝ (Set.range (flagVertexMap (S.v j) (βj j) (flags a).2))) := by
        intro a
        set stop := (flags a).1
        set steps := (flags a).2
        have hvf₀ : IsValidFlag S.C.IsAcceptable β₀ Finset.univ stop steps := hvalid₀ a
        have hsupp₀ : ∀ F, S.C.IsAcceptable F → ∀ u, 0 < β₀ F u ↔ u ∈ S.C.minSet F :=
          fun F _ u => by dsimp only [β₀]; by_cases hu : u ∈ S.C.minSet F <;> simp [hu]
        obtain ⟨i₀, hi₀, hdrop, hkeep⟩ :=
          CellComb.flag_stop_drops_one_cluster S.C hR hsupp₀ hacc_univ hvf₀
        let C' := childCell S.C hacc_univ hvf₀ i₀ hi₀ hdrop hkeep
        have hcard_lt : C'.R.card < k := by
          rw [← hk]; exact childCell_R_card_lt S.C hacc_univ hvf₀ i₀ hi₀ hdrop hkeep
        let p_stop : Fin (n + 1) → Bool := fun u => decide (u ∈ stop)
        obtain ⟨f_old, hf_mono, hf_get⟩ := exists_subseq_of_filter_map S.C.L p_stop
        let L_old := (S.C.L.map (fun γ => γ.filter p_stop)).filter (fun γ => !γ.isEmpty)
        have hC'L_len : C'.L.length = L_old.length + 1 := rfl
        let u' : Fin C'.L.length → E d :=
          fun idx => (Fin.cons a_R (fun i : Fin L_old.length => S.u (f_old i)) : Fin (L_old.length + 1) → E d) (idx.cast hC'L_len)
        let v' : ℕ → Fin (n + 1) → E d := fun j => flagVertexMap (S.v j) (βj j) steps
        have hlim_chain : ∀ idx : Fin C'.L.length, ∀ z ∈ C'.L.get idx,
            Tendsto (fun j => v' j z) atTop (𝓝 (u' idx)) := by
          intro idx z hz
          cases hidx : idx.cast hC'L_len using Fin.cases with
          | zero =>
            have hu'0 : u' idx = a_R := by simp [u', hidx]
            rw [hu'0]
            have hz_del : z ∈ steps.map Prod.snd := by
              have hval : idx.val = 0 := by have := congrArg Fin.val hidx; simpa using this
              have hz0 : z ∈ C'.L.get ⟨0, by rw [hC'L_len]; omega⟩ := by
                have : idx = ⟨0, by rw [hC'L_len]; omega⟩ := Fin.ext hval
                rwa [← this]
              exact List.mem_reverse.mp (by simpa [C', childCell] using hz0)
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz_del
            have hnest := isValidFlag_steps_nested hvf₀
            have hacc_p : S.C.IsAcceptable p.1 := (hnest.2.1 p hp).2.1
            have hfoot_lim : Tendsto (fun j => faceFoot (S.v j) (βj j) p.1) atTop (𝓝 a_R) :=
              S.faceFoot_tendsto_aR hR p.1 hacc_p βj
                (Filter.Eventually.of_forall fun j i hi => hβj_zero j p.1 i hi)
                (hβj_ev.mono fun j hj => hj.2.2.1 p.1 hacc_p)
                (hβj_ev.mono fun j hj => hj.2.2.2 p.1 hacc_p)
            refine hfoot_lim.congr' ?_
            filter_upwards [hsupp_ev] with j hsuppj
            exact (flagVertexMap_of_step (S.v j) (βj j) (isValidFlag_congr_support _ (fun F hF u => (hsuppj F hF u).symm) hvf₀) hp).symm
          | succ i' =>
            have hget_eq : C'.L.get idx = L_old.get i' := by
              have hval : idx.val = i'.val + 1 := by
                have := congrArg Fin.val hidx; simpa using this
              rw [List.get_eq_getElem, List.get_eq_getElem]
              simp only [C', childCell, L_old, p_stop, hval, List.getElem_cons_succ]
            rw [hget_eq, hf_get i'] at hz
            have hz_orig : z ∈ S.C.L.get (f_old i') := List.mem_of_mem_filter hz
            have hz_stop : z ∈ stop := by simpa [p_stop] using (List.mem_filter.mp hz).2
            have hu'_eq : u' idx = S.u (f_old i') := by simp [u', hidx]
            rw [hu'_eq]
            refine (S.hv_chain_lim (f_old i') z hz_orig).congr' ?_
            filter_upwards [hsupp_ev] with j hsuppj
            exact (flagVertexMap_of_mem_stop (S.v j) (βj j) (isValidFlag_congr_support _ (fun F hF u => (hsuppj F hF u).symm) hvf₀) hz_stop).symm
        have horth_ev : ∀ᶠ j in atTop,
            (∀ s ∈ C'.allChainSteps,
              ∀ a₁ ∈ C'.minSet Finset.univ, ∀ b₁ ∈ C'.minSet Finset.univ,
                ⟪v' j s.2 - v' j s.1, v' j a₁ - v' j b₁⟫ = 0) ∧
            (∀ s₁ ∈ C'.allChainSteps, ∀ s₂ ∈ C'.allChainSteps,
              s₁ ≠ s₂ → ⟪v' j s₁.2 - v' j s₁.1, v' j s₂.2 - v' j s₂.1⟫ = 0) := by
          filter_upwards [hβj_ev, hsupp_ev] with j hj hsuppj
          have hvfj := isValidFlag_congr_support _ (fun F hF u => (hsuppj F hF u).symm) hvf₀
          exact childCell_step_orth S.C (S.v j) (S.x_seq j) (βj j)
            hj.1 (hβj_zero j) hj.2.1 hj.2.2.1 hj.2.2.2
            (S.hstep_orth_min j) (S.hstep_orth_step j) hacc_univ hvfj i₀ hi₀ hdrop hkeep
        have hv'_aff : ∀ᶠ j in atTop, AffineIndependent ℝ (v' j) := by
          filter_upwards [S.hv_aff, hβj_ev, hsupp_ev] with j hvj hj hsuppj
          exact affineIndependent_flagVertexMap hvj (hβj_zero j) hj.2.2.1
            (isValidFlag_congr_support _ (fun F hF u => (hsuppj F hF u).symm) hvf₀)
        let idx_map : Fin (L_old.length + 1) → Fin (S.C.L.length + 1) :=
          Fin.cases 0 (fun i => (f_old i).succ)
        have hidx_mono : StrictMono idx_map := by
          intro x y hxy
          cases x using Fin.cases with
          | zero =>
            cases y using Fin.cases with
            | zero => exact (lt_irrefl _ hxy).elim
            | succ y' => exact Fin.succ_pos _
          | succ x' =>
            cases y using Fin.cases with
            | zero => exact (Nat.not_lt_zero _ hxy).elim
            | succ y' =>
              exact Fin.succ_lt_succ_iff.mpr (hf_mono (Fin.succ_lt_succ_iff.mp hxy))
        have ho_sub := ortho_path_subseq (Fin.cons a_R S.u) ho_ne ho_orth idx_map hidx_mono
        by_cases hR' : C'.R.Nonempty
        ·
          obtain ⟨lam', hlam'_pos, hlam'_out, hlam'_sum_univ, hlam'_orth⟩ :=
            orthoscheme_barycentre_foot_pos S.b hb_orth hb_ne C'.R hR'
          have hlam'_sum : ∑ i ∈ C'.R, lam' i = 1 := by
            rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hlam'_out i hi]
            exact hlam'_sum_univ
          let a_R' : E d := ∑ i ∈ C'.R, lam' i • S.b i
          have ha_R'_eq : ∑ i : Fin (ℓ + 1), lam' i • S.b i = a_R' :=
            (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [hlam'_out i hi, zero_smul]).symm
          have hfoot' : ∀ i₁ ∈ C'.R, ∀ i₂ ∈ C'.R, ⟪b_bar - a_R', S.b i₁ - S.b i₂⟫ = 0 := fun i₁ hi₁ i₂ hi₂ => by
            simpa only [b_bar, ha_R'_eq] using hlam'_orth i₁ hi₁ i₂ hi₂
          have ha_diff_orth_b : ∀ i₁ ∈ C'.R, ∀ i₂ ∈ C'.R, ⟪S.b i₁ - S.b i₂, a_R - a_R'⟫ = 0 := by
            intro i₁ hi₁ i₂ hi₂
            rw [real_inner_comm]
            have hdecomp : a_R - a_R' = (b_bar - a_R') - (b_bar - a_R) := by abel
            rw [hdecomp, inner_sub_left, hfoot' i₁ hi₁ i₂ hi₂,
              hfoot i₁ (Finset.mem_of_mem_erase hi₁) i₂ (Finset.mem_of_mem_erase hi₂), sub_self]
          have hlam'_sum_R : ∑ i ∈ S.C.R, lam' i = 1 := by
            rw [← Finset.sum_subset (Finset.erase_subset i₀ S.C.R) fun i _ hi => hlam'_out i hi]
            exact hlam'_sum
          have haR'_R : ∑ i ∈ S.C.R, lam' i • S.b i = a_R' :=
            (Finset.sum_subset (Finset.erase_subset i₀ S.C.R) fun i _ hi => by
              rw [hlam'_out i hi, zero_smul]).symm
          have ha_diff_in_span : ∀ (y : E d), (∀ i₁ ∈ S.C.R, ∀ i₂ ∈ S.C.R, ⟪S.b i₁ - S.b i₂, y⟫ = 0) →
              ⟪a_R - a_R', y⟫ = 0 := by
            intro y hy
            have heq : a_R - a_R' = ∑ i ∈ S.C.R, (S.lam i - lam' i) • (S.b i - S.b i₀) := by
              have hsub_sum : ∑ i ∈ S.C.R, (S.lam i - lam' i) = 0 := by
                rw [Finset.sum_sub_distrib, S.hlam_sum, hlam'_sum_R, sub_self]
              calc a_R - a_R'
                  = ∑ i ∈ S.C.R, S.lam i • S.b i - ∑ i ∈ S.C.R, lam' i • S.b i := by rw [haR'_R]
                _ = ∑ i ∈ S.C.R, (S.lam i - lam' i) • S.b i := by
                      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => (sub_smul ..).symm
                _ = ∑ i ∈ S.C.R, (S.lam i - lam' i) • S.b i -
                    (∑ i ∈ S.C.R, (S.lam i - lam' i)) • S.b i₀ := by
                      rw [hsub_sum, zero_smul, sub_zero]
                _ = ∑ i ∈ S.C.R, (S.lam i - lam' i) • (S.b i - S.b i₀) := by
                      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
                      exact Finset.sum_congr rfl fun i _ => (smul_sub ..).symm
            rw [heq, sum_inner]
            exact Finset.sum_eq_zero fun i hi => by
              rw [real_inner_smul_left, hy i hi i₀ hi₀, mul_zero]
          have ha_diff_ne : a_R - a_R' ≠ 0 := by
            intro h0
            let w : {i : Fin (ℓ + 1) // i ∈ S.C.R} → ℝ := fun i => S.lam i.val - lam' i.val
            have hw_sum : ∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R}, w i = 0 := by
              dsimp only [w]
              rw [Finset.sum_coe_sort S.C.R (fun i => S.lam i - lam' i), Finset.sum_sub_distrib,
                S.hlam_sum, hlam'_sum_R, sub_self]
            have hw_vsum : (Finset.univ.weightedVSub fun i : {i : Fin (ℓ + 1) // i ∈ S.C.R} => S.b i.val) w = 0 := by
              rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum (0 : E d)]
              simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero]
              dsimp only [w]
              rw [Finset.sum_coe_sort S.C.R (fun i => (S.lam i - lam' i) • S.b i)]
              have heq : ∑ i ∈ S.C.R, (S.lam i - lam' i) • S.b i = a_R - a_R' := by
                rw [← haR'_R, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun i _ => sub_smul ..
              rwa [heq]
            have hw0 := (affineIndependent_iff_of_fintype ℝ _).mp S.hb_aff w hw_sum hw_vsum ⟨i₀, hi₀⟩
            have hi₀_out : i₀ ∉ C'.R := Finset.notMem_erase i₀ S.C.R
            have : S.lam i₀ = 0 := by simpa [w, hlam'_out i₀ hi₀_out] using hw0
            linarith [S.hlam_pos i₀ hi₀]
          obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp horth_ev
          obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hsupp_ev
          obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hv'_aff
          let N := max N₁ (max N₂ N₃)
          have hmem_stop_of_Γ' : ∀ {i x}, i ∈ C'.R → x ∈ C'.Γ i → x ∈ stop ∧ x ∈ S.C.Γ i := by
            intro i x hi hx
            have hcond : ¬i = i₀ ∧ i ∈ S.C.R := by
              have := Finset.mem_erase.mp hi; exact ⟨this.1, this.2⟩
            exact Finset.mem_inter.mp (by simpa [C', childCell, hcond] using hx)
          have ha_diff_orth_O' : ∀ m : Fin L_old.length,
              ⟪a_R - a_R', (Fin.cons a_R S.u : Fin (S.C.L.length + 1) → E d) (idx_map m.succ) -
                (Fin.cons a_R S.u : Fin (S.C.L.length + 1) → E d) (idx_map m.castSucc)⟫ = 0 := by
            intro m
            refine ha_diff_in_span _ fun i₁ hi₁ i₂ hi₂ => ?_
            rcases Nat.eq_zero_or_pos m.val with hm0 | hmp
            · have hm_eq : m.castSucc = (0 : Fin (L_old.length + 1)) := Fin.ext hm0
              have hm_succ : idx_map m.succ = (f_old ⟨m.val, m.isLt⟩).succ := rfl
              rw [hm_eq, hm_succ]
              simpa [idx_map] using S.hbo_orth hR i₁ hi₁ i₂ hi₂ (f_old ⟨m.val, m.isLt⟩)
            · have hsub_lt : m.val - 1 < L_old.length := Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt
              have hm_cast : idx_map m.castSucc = (f_old ⟨m.val - 1, hsub_lt⟩).succ := by
                have hpos : ∃ k, m.val = k + 1 := ⟨m.val - 1, by omega⟩
                rcases hpos with ⟨k, hk⟩
                have : m.castSucc = Fin.succ ⟨k, by omega⟩ := Fin.ext (by simp [hk])
                rw [this]; simp [idx_map, hk]
              have hm_succ : idx_map m.succ = (f_old ⟨m.val, m.isLt⟩).succ := rfl
              rw [hm_cast, hm_succ]
              have heq : S.u (f_old ⟨m.val, m.isLt⟩) - S.u (f_old ⟨m.val - 1, hsub_lt⟩) =
                  (S.u (f_old ⟨m.val, m.isLt⟩) - a_R) - (S.u (f_old ⟨m.val - 1, hsub_lt⟩) - a_R) := by abel
              change ⟪S.b i₁ - S.b i₂, S.u (f_old ⟨m.val, m.isLt⟩) - S.u (f_old ⟨m.val - 1, hsub_lt⟩)⟫ = 0
              rw [heq, inner_sub_right,
                S.hbo_orth hR i₁ hi₁ i₂ hi₂ (f_old ⟨m.val, m.isLt⟩),
                S.hbo_orth hR i₁ hi₁ i₂ hi₂ (f_old ⟨m.val - 1, hsub_lt⟩), sub_self]
          let S' : CompatSeq d n ℓ := {
            C := C'
            lam := lam'
            hlam_pos := hlam'_pos
            hlam_sum := hlam'_sum
            t := fun j => S.t (j + N)
            ht_pos := fun j => S.ht_pos (j + N)
            ht_lim := S.ht_lim.comp (tendsto_add_atTop_nat N)
            v := fun j => v' (j + N)
            b := S.b
            c := S.c
            u := u'
            hv_cluster_lim := fun i hi x hx => by
              have ⟨hx_stop, hx_Γ⟩ := hmem_stop_of_Γ' hi hx
              refine ((S.hv_cluster_lim i (Finset.mem_of_mem_erase hi) x hx_Γ).comp
                (tendsto_add_atTop_nat N)).congr fun j => ?_
              have hsuppj := hN₂ (j + N) (by omega)
              exact (flagVertexMap_of_mem_stop (S.v (j + N)) (βj (j + N))
                (isValidFlag_congr_support _ (fun F hF u => (hsuppj F hF u).symm) hvf₀) hx_stop).symm
            hv_diff_lim := fun i hi x hx y hy => by
              have ⟨hx_stop, hx_Γ⟩ := hmem_stop_of_Γ' hi hx
              have ⟨hy_stop, hy_Γ⟩ := hmem_stop_of_Γ' hi hy
              refine ((S.hv_diff_lim i (Finset.mem_of_mem_erase hi) x hx_Γ y hy_Γ).comp
                (tendsto_add_atTop_nat N)).congr fun j => ?_
              have hsuppj := hN₂ (j + N) (by omega)
              have hvfj := isValidFlag_congr_support _ (fun F hF u => (hsuppj F hF u).symm) hvf₀
              change (S.t (j + N))⁻¹ • (S.v (j + N) x - S.v (j + N) y) =
                (S.t (j + N))⁻¹ • (v' (j + N) x - v' (j + N) y)
              rw [show v' (j + N) x = S.v (j + N) x from flagVertexMap_of_mem_stop _ _ hvfj hx_stop,
                  show v' (j + N) y = S.v (j + N) y from flagVertexMap_of_mem_stop _ _ hvfj hy_stop]
            hv_chain_lim := fun idx z hz => (hlim_chain idx z hz).comp (tendsto_add_atTop_nat N)
            c_ord := fun i hi => by
              have hi_S : i ∈ S.C.R := Finset.mem_of_mem_erase hi
              obtain ⟨e, he_ne, he_orth⟩ := S.c_ord i hi_S
              have hsub : C'.Γ i ⊆ S.C.Γ i := fun x hx => (hmem_stop_of_Γ' hi hx).2
              exact c_ord_subset S.c hsub (C'.Γ_nonempty i hi) e he_ne he_orth
            hb_aff := by
              let emb : {i : Fin (ℓ + 1) // i ∈ C'.R} ↪ {i : Fin (ℓ + 1) // i ∈ S.C.R} :=
                ⟨fun i => ⟨i.val, Finset.mem_of_mem_erase i.property⟩,
                 fun a b h => Subtype.ext (congrArg (fun x : {i : Fin (ℓ + 1) // i ∈ S.C.R} => x.val) h)⟩
              exact S.hb_aff.comp_embedding emb
            ho_orth_nonempty := fun _ => by
              have hcons_eq : ∀ k : Fin (L_old.length + 1),
                  (Fin.cons a_R S.u : Fin (S.C.L.length + 1) → E d) (idx_map k) =
                    (Fin.cons a_R (fun i : Fin L_old.length => S.u (f_old i)) : Fin (L_old.length + 1) → E d) k := by
                intro k; cases k using Fin.cases <;> rfl
              have hu'_succ : ∀ k : Fin (L_old.length + 1),
                  (Fin.cons a_R' u' : Fin (C'.L.length + 1) → E d) (Fin.succ (Fin.cast hC'L_len.symm k)) =
                    (Fin.cons a_R S.u : Fin (S.C.L.length + 1) → E d) (idx_map k) := by
                intro k
                rw [hcons_eq k]
                simp [u']
              have hstep_eq : ∀ m' : Fin L_old.length,
                  let idx : Fin C'.L.length := ⟨m'.val + 1, by rw [hC'L_len]; omega⟩
                  (Fin.cons a_R' u' : Fin (C'.L.length + 1) → E d) idx.succ -
                  (Fin.cons a_R' u' : Fin (C'.L.length + 1) → E d) idx.castSucc =
                  (Fin.cons a_R S.u : Fin (S.C.L.length + 1) → E d) (idx_map m'.succ) -
                  (Fin.cons a_R S.u : Fin (S.C.L.length + 1) → E d) (idx_map m'.castSucc) := by
                intro m' idx
                have h1 := hu'_succ m'.succ
                have h2 := hu'_succ m'.castSucc
                have hi1 : idx.succ = (Fin.cast hC'L_len.symm m'.succ).succ := Fin.ext rfl
                have hi2 : idx.castSucc = (Fin.cast hC'L_len.symm m'.castSucc).succ := Fin.ext rfl
                rw [hi1, hi2, h1, h2]
              have hstep0 :
                  (Fin.cons a_R' u' : Fin (C'.L.length + 1) → E d) (Fin.succ ⟨0, by rw [hC'L_len]; omega⟩) -
                  (Fin.cons a_R' u' : Fin (C'.L.length + 1) → E d) (Fin.castSucc ⟨0, by rw [hC'L_len]; omega⟩) =
                  a_R - a_R' := by
                change u' ⟨0, by rw [hC'L_len]; omega⟩ - a_R' = a_R - a_R'
                simp [u']
              refine ⟨?_, ?_⟩
              · intro m
                cases hm : m.cast hC'L_len using Fin.cases with
                | zero =>
                  have hm0 : m = ⟨0, by rw [hC'L_len]; omega⟩ := Fin.ext (by
                    have := congrArg Fin.val hm; simpa using this)
                  rw [hm0, hstep0]; exact ha_diff_ne
                | succ m' =>
                  have hmm : m = ⟨m'.val + 1, by rw [hC'L_len]; omega⟩ := Fin.ext (by
                    have := congrArg Fin.val hm; simpa using this)
                  rw [hmm]; exact (hstep_eq m').symm ▸ ho_sub.1 m'
              · intro m₁ m₂ hne
                cases hm1 : m₁.cast hC'L_len using Fin.cases with
                | zero =>
                  have hm₁0 : m₁ = ⟨0, by rw [hC'L_len]; omega⟩ := Fin.ext (by
                    have := congrArg Fin.val hm1; simpa using this)
                  cases hm2 : m₂.cast hC'L_len using Fin.cases with
                  | zero =>
                    have hm₂0 : m₂ = ⟨0, by rw [hC'L_len]; omega⟩ := Fin.ext (by
                      have := congrArg Fin.val hm2; simpa using this)
                    exact (hne (hm₁0.trans hm₂0.symm)).elim
                  | succ m₂' =>
                    have hm₂s : m₂ = ⟨m₂'.val + 1, by rw [hC'L_len]; omega⟩ := Fin.ext (by
                      have := congrArg Fin.val hm2; simpa using this)
                    rw [hm₁0, hm₂s, hstep0, hstep_eq m₂']
                    exact ha_diff_orth_O' m₂'
                | succ m₁' =>
                  have hm₁s : m₁ = ⟨m₁'.val + 1, by rw [hC'L_len]; omega⟩ := Fin.ext (by
                    have := congrArg Fin.val hm1; simpa using this)
                  cases hm2 : m₂.cast hC'L_len using Fin.cases with
                  | zero =>
                    have hm₂0 : m₂ = ⟨0, by rw [hC'L_len]; omega⟩ := Fin.ext (by
                      have := congrArg Fin.val hm2; simpa using this)
                    rw [hm₁s, hm₂0, real_inner_comm, hstep0, hstep_eq m₁']
                    exact ha_diff_orth_O' m₁'
                  | succ m₂' =>
                    have hm₂s : m₂ = ⟨m₂'.val + 1, by rw [hC'L_len]; omega⟩ := Fin.ext (by
                      have := congrArg Fin.val hm2; simpa using this)
                    rw [hm₁s, hm₂s, hstep_eq m₁', hstep_eq m₂']
                    exact ho_sub.2 m₁' m₂' (fun heq => hne (by
                      rw [hm₁s, hm₂s, heq]))
            ho_orth_empty := fun h => (hR'.ne_empty h).elim
            hcc_orth := fun i₁ hi₁ i₂ hi₂ hne x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ =>
              S.hcc_orth i₁ (Finset.mem_of_mem_erase hi₁) i₂ (Finset.mem_of_mem_erase hi₂) hne
                x₁ (hmem_stop_of_Γ' hi₁ hx₁).2 y₁ (hmem_stop_of_Γ' hi₁ hy₁).2
                x₂ (hmem_stop_of_Γ' hi₂ hx₂).2 y₂ (hmem_stop_of_Γ' hi₂ hy₂).2
            hcb_orth := fun i hi x hx y hy i₁ hi₁ i₂ hi₂ =>
              S.hcb_orth i (Finset.mem_of_mem_erase hi)
                x (hmem_stop_of_Γ' hi hx).2 y (hmem_stop_of_Γ' hi hy).2
                i₁ (Finset.mem_of_mem_erase hi₁) i₂ (Finset.mem_of_mem_erase hi₂)
            hco_orth := fun _ i hi x hx y hy idx => by
              cases hidx : idx.cast hC'L_len using Fin.cases with
              | zero =>
                have hu' : u' idx = a_R := by simp [u', hidx]
                rw [hu', real_inner_comm]
                exact ha_diff_in_span _ fun i₁ hi₁ i₂ hi₂ => by
                  rw [real_inner_comm]
                  exact S.hcb_orth i (Finset.mem_of_mem_erase hi) x (hmem_stop_of_Γ' hi hx).2
                    y (hmem_stop_of_Γ' hi hy).2 i₁ hi₁ i₂ hi₂
              | succ i' =>
                have hu' : u' idx = S.u (f_old i') := by simp [u', hidx]
                rw [hu']
                have hsplit : S.u (f_old i') - a_R' = (S.u (f_old i') - a_R) + (a_R - a_R') := by abel
                rw [hsplit, inner_add_right,
                  S.hco_orth hR i (Finset.mem_of_mem_erase hi) x (hmem_stop_of_Γ' hi hx).2
                    y (hmem_stop_of_Γ' hi hy).2 (f_old i'), zero_add, real_inner_comm]
                exact ha_diff_in_span _ fun i₁ hi₁ i₂ hi₂ => by
                  rw [real_inner_comm]
                  exact S.hcb_orth i (Finset.mem_of_mem_erase hi) x (hmem_stop_of_Γ' hi hx).2
                    y (hmem_stop_of_Γ' hi hy).2 i₁ hi₁ i₂ hi₂
            hbo_orth := fun _ i₁ hi₁ i₂ hi₂ idx => by
              cases hidx : idx.cast hC'L_len using Fin.cases with
              | zero =>
                have hu' : u' idx = a_R := by simp [u', hidx]
                rw [hu']
                exact ha_diff_orth_b i₁ hi₁ i₂ hi₂
              | succ i' =>
                have hu' : u' idx = S.u (f_old i') := by simp [u', hidx]
                rw [hu']
                have hsplit : S.u (f_old i') - a_R' = (S.u (f_old i') - a_R) + (a_R - a_R') := by abel
                rw [hsplit, inner_add_right,
                  S.hbo_orth hR i₁ (Finset.mem_of_mem_erase hi₁) i₂ (Finset.mem_of_mem_erase hi₂) (f_old i'),
                  zero_add]
                exact ha_diff_orth_b i₁ hi₁ i₂ hi₂
            hstep_orth_min := fun j => (hN₁ (j + N) (by omega)).1
            hstep_orth_step := fun j => (hN₁ (j + N) (by omega)).2
            hv_aff := Filter.Eventually.of_forall fun j => hN₃ (j + N) (by omega)
          }
          have hih := ih C'.R.card hcard_lt S' rfl hb_orth hb_ne hfoot'
          obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hih
          exact Filter.eventually_atTop.mpr ⟨M + N, fun j hj => by
            have := hM (j - N) (by omega)
            have heq : j - N + N = j := Nat.sub_add_cancel (by omega)
            simpa only [S', heq] using this⟩
        · have hR'_empty : C'.R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR'
          have hL'_pos : 0 < C'.L.length := by rw [hC'L_len]; omega
          have hcons_eq : ∀ k : Fin (L_old.length + 1),
              (Fin.cons a_R S.u : Fin (S.C.L.length + 1) → E d) (idx_map k) =
                (Fin.cons a_R (fun i : Fin L_old.length => S.u (f_old i)) : Fin (L_old.length + 1) → E d) k := by
            intro k; cases k using Fin.cases <;> rfl
          refine eventually_dissectable_of_terminal_cell C' hR'_empty v' u' hL'_pos ?_ ?_
            hlim_chain (horth_ev.mono fun _ h => h.1) (horth_ev.mono fun _ h => h.2) hv'_aff
          · intro m₁ m₂ hne
            have h := ho_sub.2 ⟨m₁.val, by omega⟩ ⟨m₂.val, by omega⟩
              (fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq)))
            rw [hcons_eq, hcons_eq, hcons_eq, hcons_eq] at h
            exact h
          · intro m
            have h := ho_sub.1 ⟨m.val, by omega⟩
            rw [hcons_eq, hcons_eq] at h
            exact h
      have hall_flags : ∀ᶠ j in atTop, ∀ a : Fin ι,
          HasRelOrthoDissection (m := n)
            (convexHull ℝ (Set.range (flagVertexMap (S.v j) (βj j) (flags a).2))) :=
        Filter.eventually_all.mpr hflag_ev
      filter_upwards [hβj_ev, hsupp_ev, S.hv_aff, hall_flags] with j hj hsuppj hvj hallj
      have hvalid_j : ∀ a, IsValidFlag S.C.IsAcceptable (βj j) Finset.univ (flags a).1 (flags a).2 :=
        fun a => isValidFlag_congr_support _ (fun F hF u => (hsuppj F hF u).symm) (hvalid₀ a)
      have hcomplete_j : ∀ stop steps, IsValidFlag S.C.IsAcceptable (βj j) Finset.univ stop steps →
          ∃ a, flags a = (stop, steps) :=
        fun stop steps hv => hcomplete₀ stop steps
          (isValidFlag_congr_support _ hsuppj hv)
      have hβ_nn : ∀ F, S.C.IsAcceptable F → ∀ i ∈ F, 0 ≤ βj j F i := fun F hF i _ => by
        by_cases hi : i ∈ S.C.minSet F
        · exact (hj.1 F hF i hi).le
        · rw [hj.2.1 F hF i hi]
      exact hasRelOrthoDissection_of_partial_coning hvj S.C.IsAcceptable (βj j) hβ_nn
        (hβj_zero j) hj.2.2.1 flags hvalid_j hinj₀ hcomplete_j hallj
    · exact S.eventually_dissectable_empty (Finset.not_nonempty_iff_eq_empty.mp hR)
end OrthoDev
end
section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace OrthoDev
set_option maxHeartbeats 5000000 in
theorem two_scale_eventually_dissectable {d n ℓ : ℕ}
    (Γ : Fin (ℓ + 1) → Finset (Fin (n + 1)))
    (hne : ∀ i, (Γ i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j))
    (hcov : ∀ u : Fin (n + 1), ∃ i, u ∈ Γ i)
    (t : ℕ → ℝ) (ht_pos : ∀ j, 0 < t j) (ht_lim : Tendsto t atTop (𝓝 0))
    (v : ℕ → Fin (n + 1) → E d)
    (b : Fin (ℓ + 1) → E d) (c : Fin (n + 1) → E d)
    (hv_cluster_lim : ∀ i, ∀ x ∈ Γ i, Tendsto (fun j => v j x) atTop (𝓝 (b i)))
    (hv_diff_lim : ∀ i, ∀ x ∈ Γ i, ∀ y ∈ Γ i,
      Tendsto (fun j => (t j)⁻¹ • (v j x - v j y)) atTop (𝓝 (c x - c y)))
    (c_ord : ∀ i, ∃ e : Fin (Γ i).card ≃ {x // x ∈ Γ i},
      (∀ k : Fin ((Γ i).card - 1),
        c (e ⟨k.val + 1, by omega⟩).val - c (e ⟨k.val, by omega⟩).val ≠ 0) ∧
      (∀ k₁ k₂ : Fin ((Γ i).card - 1), k₁ ≠ k₂ →
        ⟪c (e ⟨k₁.val + 1, by omega⟩).val - c (e ⟨k₁.val, by omega⟩).val,
         c (e ⟨k₂.val + 1, by omega⟩).val - c (e ⟨k₂.val, by omega⟩).val⟫ = 0))
    (hb_aff : AffineIndependent ℝ b)
    (hb_orth : ∀ i j : Fin ℓ, i ≠ j →
      ⟪b i.succ - b i.castSucc, b j.succ - b j.castSucc⟫ = 0)
    (hb_ne : ∀ i : Fin ℓ, b i.succ - b i.castSucc ≠ 0)
    (hcc_orth : ∀ i₁ i₂, i₁ ≠ i₂ →
      ∀ x₁ ∈ Γ i₁, ∀ y₁ ∈ Γ i₁, ∀ x₂ ∈ Γ i₂, ∀ y₂ ∈ Γ i₂,
        ⟪c x₁ - c y₁, c x₂ - c y₂⟫ = 0)
    (hcb_orth : ∀ i, ∀ x ∈ Γ i, ∀ y ∈ Γ i, ∀ i₁ i₂,
      ⟪c x - c y, b i₁ - b i₂⟫ = 0)
    (hv_aff : ∀ᶠ j in atTop, AffineIndependent ℝ (v j)) :
    ∀ᶠ j in atTop, HasRelOrthoDissection (m := n) (convexHull ℝ (Set.range (v j))) := by
  let C₀ : CellComb n ℓ := CellComb.initCell Γ hne hdisj hcov
  let S₀ : CompatSeq d n ℓ := {
    C := C₀
    lam := fun _ => ((ℓ : ℝ) + 1)⁻¹
    hlam_pos := fun _ _ => inv_pos.mpr (by positivity)
    hlam_sum := by
      simp [C₀, CellComb.initCell]
      field_simp
    t := t
    ht_pos := ht_pos
    ht_lim := ht_lim
    v := v
    b := b
    c := c
    u := fun idx => (Nat.not_lt_zero idx.val idx.isLt).elim
    hv_cluster_lim := fun i _ x hx => hv_cluster_lim i x hx
    hv_diff_lim := fun i _ x hx y hy => hv_diff_lim i x hx y hy
    hv_chain_lim := fun idx => (Nat.not_lt_zero idx.val idx.isLt).elim
    c_ord := fun i _ => c_ord i
    hb_aff := hb_aff.comp_embedding ⟨Subtype.val, Subtype.val_injective⟩
    ho_orth_nonempty := fun _ => ⟨fun m => (Nat.not_lt_zero m.val m.isLt).elim,
      fun m₁ => (Nat.not_lt_zero m₁.val m₁.isLt).elim⟩
    ho_orth_empty := fun h => by
      have : (Finset.univ : Finset (Fin (ℓ + 1))) = ∅ := h
      exact ((Finset.univ_nonempty (α := Fin (ℓ + 1))).ne_empty this).elim
    hcc_orth := fun i₁ _ i₂ _ hne' x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ =>
      hcc_orth i₁ i₂ hne' x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂
    hcb_orth := fun i _ x hx y hy i₁ _ i₂ _ => hcb_orth i x hx y hy i₁ i₂
    hco_orth := fun _ _ _ _ _ _ _ idx => (Nat.not_lt_zero idx.val idx.isLt).elim
    hbo_orth := fun _ _ _ _ _ idx => (Nat.not_lt_zero idx.val idx.isLt).elim
    hstep_orth_min := fun _ s hs => by simp [C₀, CellComb.initCell, CellComb.allChainSteps] at hs
    hstep_orth_step := fun _ s₁ hs₁ => by simp [C₀, CellComb.initCell, CellComb.allChainSteps] at hs₁
    hv_aff := hv_aff
  }
  refine S₀.eventually_dissectable hb_orth hb_ne ?_
  intro i₁ _ i₂ _
  simp [S₀, C₀, CellComb.initCell]
end OrthoDev
end
end ORTHO_H1

private theorem ortho_h1 : ORTHO_R3.H1 :=
  @ORTHO_H1.OrthoDev.two_scale_eventually_dissectable

namespace ORTHO_H2
-- 基于 OrthoDev 形式化工作。数学证明参考 Martin Lotz, The orthoscheme dissection of a simplex (arXiv:2612.32687)。
section
namespace OrthoDev
open Set Finset
open scoped RealInnerProductSpace
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
open OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension
def IsOrthoschemeIn {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (n : ℕ) (S : Set V) : Prop :=
  ∃ v : Fin (n + 1) → V,
    (∀ i : Fin n, v i.succ - v i.castSucc ≠ 0) ∧
    (∀ i j : Fin n, i ≠ j → ⟪v i.succ - v i.castSucc, v j.succ - v j.castSucc⟫ = 0) ∧
    S = convexHull ℝ (Set.range v)
def HasFullDissection {d : ℕ} (S : Set (E d)) : Prop :=
  ∃ (k : ℕ) (T : Fin k → Set (E d)),
    (∀ i, IsOrthoscheme (T i)) ∧
    (⋃ i, T i) = S ∧
    ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))
set_option maxHeartbeats 5000000 in
lemma hasFullDissection_of_isOrthoscheme {d : ℕ} {S : Set (E d)} (h : IsOrthoscheme S) :
    HasFullDissection S :=
  ⟨1, fun _ => S, fun _ => h, by simp [Set.iUnion_const],
    fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
set_option maxHeartbeats 5000000 in
lemma vsub_zero_eq_sum_steps {V : Type*} [AddCommGroup V] {n : ℕ} (v : Fin (n + 1) → V)
    (j : Fin (n + 1)) :
    v j - v 0 = ∑ i : Fin n, if i.val < j.val then v i.succ - v i.castSucc else 0 := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hsplit : ∑ i : Fin n, (if i.val < j.succ.val then v i.succ - v i.castSucc else 0) =
        (∑ i : Fin n, if i.val < j.castSucc.val then v i.succ - v i.castSucc else 0) +
        (v j.succ - v j.castSucc) := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun i : Fin n => if i.val < j.succ.val then v i.succ - v i.castSucc else 0)
        (Finset.mem_univ j)]
      rw [← Finset.add_sum_erase Finset.univ
        (fun i : Fin n => if i.val < j.castSucc.val then v i.succ - v i.castSucc else 0)
        (Finset.mem_univ j)]
      have h1 : (if j.val < j.succ.val then v j.succ - v j.castSucc else 0) =
          v j.succ - v j.castSucc := by simp [Fin.val_succ]
      have h2 : (if j.val < j.castSucc.val then v j.succ - v j.castSucc else 0) = 0 := by
        simp [Fin.val_castSucc]
      rw [h1, h2, zero_add, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i.val ≠ j.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)
      have hiff : (i.val < j.succ.val) ↔ (i.val < j.castSucc.val) := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      by_cases hlt : i.val < j.castSucc.val
      · rw [if_pos (hiff.mpr hlt), if_pos hlt]
      · rw [if_neg (mt hiff.mp hlt), if_neg hlt]
    rw [hsplit, ← ih]
    abel
set_option maxHeartbeats 5000000 in
lemma affineIndependent_of_ortho_steps {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} (v : Fin (n + 1) → V)
    (hstep : ∀ i : Fin n, v i.succ - v i.castSucc ≠ 0)
    (horth : ∀ i j : Fin n, i ≠ j → ⟪v i.succ - v i.castSucc, v j.succ - v j.castSucc⟫ = 0) :
    AffineIndependent ℝ v := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0]
  have hli : LinearIndependent ℝ (fun i : Fin n => v i.succ - v i.castSucc) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hstep horth
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum_eq : ∑ j : Fin n, g ⟨j.succ, Fin.succ_ne_zero j⟩ • (v j.succ - v 0) = 0 := by
    have heq : (∑ j : {x : Fin (n + 1) // x ≠ 0}, g j • (v j.val - v 0)) =
        ∑ j : Fin n, g ⟨j.succ, Fin.succ_ne_zero j⟩ • (v j.succ - v 0) := by
      refine Fintype.sum_equiv
        { toFun := fun x => x.val.pred x.property
          invFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
          left_inv := fun x => by ext; simp [Fin.succ_pred]
          right_inv := fun i => by simp [Fin.pred_succ] } _ _ ?_
      intro x
      simp [Fin.succ_pred]
    simpa [vsub_eq_sub, heq] using hg
  have hsum_steps : ∑ i : Fin n, (∑ j : Fin n, if i ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ else 0) •
      (v i.succ - v i.castSucc) = 0 := by
    calc ∑ i : Fin n, (∑ j : Fin n, if i ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ else 0) •
          (v i.succ - v i.castSucc)
        = ∑ i : Fin n, ∑ j : Fin n,
          (if i ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ • (v i.succ - v i.castSucc) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
      _ = ∑ j : Fin n, ∑ i : Fin n,
          (if i ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ • (v i.succ - v i.castSucc) else 0) :=
          Finset.sum_comm
      _ = ∑ j : Fin n, g ⟨j.succ, Fin.succ_ne_zero j⟩ •
          (∑ i : Fin n, if i.val < j.succ.val then v i.succ - v i.castSucc else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hiff : i ≤ j ↔ i.val < j.succ.val := by
            simp only [Fin.le_iff_val_le_val, Fin.val_succ]
            omega
          by_cases h1 : i ≤ j
          · rw [if_pos h1, if_pos (hiff.mp h1)]
          · rw [if_neg h1, if_neg (mt hiff.mpr h1), smul_zero]
      _ = ∑ j : Fin n, g ⟨j.succ, Fin.succ_ne_zero j⟩ • (v j.succ - v 0) := by
          refine Finset.sum_congr rfl fun j _ => by rw [← vsub_zero_eq_sum_steps]
      _ = 0 := hsum_eq
  have hcoeff := (Fintype.linearIndependent_iff.mp hli) _ hsum_steps
  have hback : ∀ m : ℕ, (hm : m < n) →
      g ⟨⟨n - m, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this; omega⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      let idx : Fin n := ⟨n - 1 - m, by omega⟩
      have hcur := hcoeff idx
      rw [← Finset.add_sum_erase Finset.univ
        (fun j : Fin n => if idx ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ else 0)
        (Finset.mem_univ idx)] at hcur
      have htail : ∑ j ∈ Finset.univ.erase idx,
          (if idx ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : j.val ≠ idx.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
        split_ifs with hle
        · have hgt : idx.val < j.val := by
            have := Fin.le_iff_val_le_val.mp hle
            omega
          have hm' : n - 1 - j.val < m := by
            change n - 1 - m < j.val at hgt
            omega
          have hih := ih (n - 1 - j.val) hm' (by omega)
          convert hih using 2
          ext
          show j.val + 1 = n - (n - 1 - j.val)
          omega
        · rfl
      rw [htail, add_zero] at hcur
      simp only [le_refl, ite_true] at hcur
      convert hcur using 2
      ext
      show n - m = idx.val + 1
      change n - m = (n - 1 - m) + 1
      omega
  intro ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hx
  have := hback (n - 1 - k.val) (by omega)
  convert this using 2
  ext
  show k.val + 1 = n - (n - 1 - k.val)
  omega
set_option maxHeartbeats 5000000 in
lemma isOrthoschemeIn_linearIsometry {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {n : ℕ} {S : Set V} (f : V →ₗᵢ[ℝ] W) (h : IsOrthoschemeIn n S) :
    IsOrthoschemeIn n (f '' S) := by
  obtain ⟨v, hstep, horth, rfl⟩ := h
  refine ⟨fun i => f (v i), ?_, ?_, ?_⟩
  · intro i
    rw [← map_sub]
    intro hzero
    exact hstep i (f.injective (by simpa using hzero))
  · intro i j hij
    rw [← map_sub, ← map_sub, f.inner_map_map, horth i j hij]
  · let fa : V →ᵃ[ℝ] W := f.toLinearMap.toAffineMap
    have hf : (fa : V → W) = (f : V → W) := rfl
    rw [← hf, AffineMap.image_convexHull fa]
    congr 1; ext x
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, hf]
set_option maxHeartbeats 5000000 in
lemma hasFullDissection_of_union {d m : ℕ} {P : Set (E d)} (Q : Fin m → Set (E d))
    (hunion : (⋃ i, Q i) = P)
    (hdisj : ∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j)))
    (hd : ∀ i, HasFullDissection (Q i)) :
    HasFullDissection P := by
  choose k T hortho hTu hTd using hd
  let ι := Σ i : Fin m, Fin (k i)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun r => T (e r).1 (e r).2, ?_, ?_, ?_⟩
  · intro r; exact hortho _ _
  · ext x
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, hx⟩
      rw [← hunion]
      exact mem_iUnion.mpr ⟨(e r).1, by rw [← hTu (e r).1]; exact mem_iUnion.mpr ⟨(e r).2, hx⟩⟩
    · intro hx
      rw [← hunion] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rw [← hTu i] at hi
      obtain ⟨j, hj⟩ := mem_iUnion.mp hi
      refine mem_iUnion.mpr ⟨e.symm ⟨i, j⟩, ?_⟩
      rw [e.apply_symm_apply]
      exact hj
  · intro r₁ r₂ hr
    have hne : e r₁ ≠ e r₂ := fun h => hr (e.injective h)
    by_cases h1 : (e r₁).1 = (e r₂).1
    · rcases he1 : e r₁ with ⟨i₁, j₁⟩
      rcases he2 : e r₂ with ⟨i₂, j₂⟩
      rw [he1, he2] at h1 hne
      simp only at h1; subst h1
      have h2 : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      change Disjoint (interior (T (e r₁).1 (e r₁).2)) (interior (T (e r₂).1 (e r₂).2))
      rw [he1, he2]
      exact hTd i₁ j₁ j₂ h2
    · refine (hdisj (e r₁).1 (e r₂).1 h1).mono ?_ ?_
      · exact interior_mono (by rw [← hTu (e r₁).1]; exact subset_iUnion (T (e r₁).1) (e r₁).2)
      · exact interior_mono (by rw [← hTu (e r₂).1]; exact subset_iUnion (T (e r₂).1) (e r₂).2)
set_option maxHeartbeats 5000000 in
theorem dissect_zero (v : Fin 1 → E 0) : HasFullDissection (convexHull ℝ (Set.range v)) := by
  apply hasFullDissection_of_isOrthoscheme
  exact ⟨v, fun i => Fin.elim0 i, fun i => Fin.elim0 i, rfl⟩
set_option maxHeartbeats 5000000 in
theorem dissect_one (v : Fin 2 → E 1) (hv : AffineIndependent ℝ v) :
    HasFullDissection (convexHull ℝ (Set.range v)) := by
  apply hasFullDissection_of_isOrthoscheme
  refine ⟨v, ?_, ?_, rfl⟩
  · intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact sub_ne_zero.mpr (hv.injective.ne (by decide))
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
set_option maxHeartbeats 5000000 in
lemma dissect_two_of_longest (a b c : E 2)
    (hv : AffineIndependent ℝ ![a, b, c])
    (h1 : ‖b - a‖ ≤ ‖c - a‖) (h2 : ‖b - c‖ ≤ ‖c - a‖) :
    HasFullDissection (convexHull ℝ (Set.range ![a, b, c])) := by
  have hac_ne : c - a ≠ 0 :=
    sub_ne_zero.mpr (by simpa using hv.injective.ne (show (2 : Fin 3) ≠ 0 by decide))
  have hba_ne : b - a ≠ 0 :=
    sub_ne_zero.mpr (by simpa using hv.injective.ne (show (1 : Fin 3) ≠ 0 by decide))
  have hbc_ne : b - c ≠ 0 :=
    sub_ne_zero.mpr (by simpa using hv.injective.ne (show (1 : Fin 3) ≠ 2 by decide))
  have hnorm_ac_pos : 0 < ‖c - a‖ ^ 2 := by positivity
  have hinner_a : 0 < ⟪b - a, c - a⟫ := by
    have hlaw : ‖b - c‖ ^ 2 = ‖b - a‖ ^ 2 - 2 * ⟪b - a, c - a⟫ + ‖c - a‖ ^ 2 := by
      have : b - c = (b - a) - (c - a) := by abel
      rw [this, norm_sub_sq_real]
    have hsq : ‖b - c‖ ^ 2 ≤ ‖c - a‖ ^ 2 := by nlinarith [norm_nonneg (b - c)]
    have hba_pos : 0 < ‖b - a‖ ^ 2 := by positivity
    linarith
  have hinner_c : 0 < ⟪b - c, a - c⟫ := by
    have hlaw : ‖b - a‖ ^ 2 = ‖b - c‖ ^ 2 - 2 * ⟪b - c, a - c⟫ + ‖a - c‖ ^ 2 := by
      have : b - a = (b - c) - (a - c) := by abel
      rw [this, norm_sub_sq_real]
    have hsym : ‖a - c‖ = ‖c - a‖ := norm_sub_rev a c
    rw [hsym] at hlaw
    have hsq : ‖b - a‖ ^ 2 ≤ ‖c - a‖ ^ 2 := by nlinarith [norm_nonneg (b - a)]
    have hbc_pos : 0 < ‖b - c‖ ^ 2 := by positivity
    linarith
  set t : ℝ := ⟪b - a, c - a⟫ / ‖c - a‖ ^ 2
  have ht_pos : 0 < t := div_pos hinner_a hnorm_ac_pos
  have ht_sub : 1 - t = ⟪b - c, a - c⟫ / ‖c - a‖ ^ 2 := by
    have hsum : ⟪b - a, c - a⟫ + ⟪b - c, a - c⟫ = ‖c - a‖ ^ 2 := by
      have h1' : b - c = (b - a) - (c - a) := by abel
      have h2' : a - c = -(c - a) := by abel
      calc ⟪b - a, c - a⟫ + ⟪b - c, a - c⟫
          = ⟪b - a, c - a⟫ + ⟪(b - a) - (c - a), -(c - a)⟫ := by rw [h1', h2']
        _ = ⟪b - a, c - a⟫ - (⟪b - a, c - a⟫ - ⟪c - a, c - a⟫) := by
            rw [inner_neg_right, show ⟪(b - a) - (c - a), c - a⟫ = ⟪b - a, c - a⟫ - ⟪c - a, c - a⟫ from inner_sub_left _ _ _]
            ring
        _ = ⟪c - a, c - a⟫ := by ring
        _ = ‖c - a‖ ^ 2 := real_inner_self_eq_norm_sq _
    change 1 - ⟪b - a, c - a⟫ / ‖c - a‖ ^ 2 = ⟪b - c, a - c⟫ / ‖c - a‖ ^ 2
    field_simp
    linarith
  have ht_lt_one : t < 1 := by
    have : 0 < 1 - t := by rw [ht_sub]; exact div_pos hinner_c hnorm_ac_pos
    linarith
  set h : E 2 := a + t • (c - a)
  have hha : h - a = t • (c - a) := by simp [h]
  have hhc : h - c = (t - 1) • (c - a) := by simp [h]; module
  have horth_ca_bh : ⟪c - a, b - h⟫ = 0 := by
    have hbh : b - h = (b - a) - t • (c - a) := by simp [h]; abel
    rw [hbh, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm (b - a) (c - a)]
    change ⟪b - a, c - a⟫ - (⟪b - a, c - a⟫ / ‖c - a‖ ^ 2) * ‖c - a‖ ^ 2 = 0
    field_simp; ring
  have horth_a : ⟪h - a, b - h⟫ = 0 := by
    rw [hha, real_inner_smul_left, horth_ca_bh, mul_zero]
  have horth_c : ⟪h - c, b - h⟫ = 0 := by
    rw [hhc, real_inner_smul_left, horth_ca_bh, mul_zero]
  have hbh_ne : b - h ≠ 0 := by
    intro hzero
    have hbe : b = h := sub_eq_zero.mp hzero
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ ![a, b, c] 0).mp hv
    have hdep : (1 : ℝ) • (b - a) + (-t) • (c - a) = 0 := by
      rw [hbe]; simp [h]
    have h0 := (Fintype.linearIndependent_iff.mp hli)
      (fun x => if x.val = 1 then (1 : ℝ) else if x.val = 2 then -t else 0)
      (by
        have hsum : (∑ x : {x : Fin 3 // x ≠ 0},
            (if x.val = 1 then (1 : ℝ) else if x.val = 2 then -t else 0) •
              (![a, b, c] x.val -ᵥ ![a, b, c] 0)) =
            (1 : ℝ) • (b - a) + (-t) • (c - a) := by
          have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
              {⟨1, by decide⟩, ⟨2, by decide⟩} := by
            ext ⟨x, hx⟩
            fin_cases x
            · simp at hx
            · simp
            · simp
          rw [huniv, Finset.sum_pair (by decide)]
          simp [vsub_eq_sub]
        rw [hsum]; exact hdep)
      ⟨1, by decide⟩
    norm_num at h0
  let T0 : Set (E 2) := convexHull ℝ (Set.range ![a, h, b])
  let T1 : Set (E 2) := convexHull ℝ (Set.range ![c, h, b])
  have hO0 : IsOrthoscheme T0 := by
    refine ⟨![a, h, b], ?_, ?_, rfl⟩
    · intro i; fin_cases i
      · change h - a ≠ 0; rw [hha]; exact smul_ne_zero (ne_of_gt ht_pos) hac_ne
      · change b - h ≠ 0; exact hbh_ne
    · intro i j hij; fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · change ⟪h - a, b - h⟫ = 0; exact horth_a
      · change ⟪b - h, h - a⟫ = 0; rw [real_inner_comm]; exact horth_a
      · exact (hij rfl).elim
  have hO1 : IsOrthoscheme T1 := by
    refine ⟨![c, h, b], ?_, ?_, rfl⟩
    · intro i; fin_cases i
      · change h - c ≠ 0; rw [hhc]; exact smul_ne_zero (by linarith) hac_ne
      · change b - h ≠ 0; exact hbh_ne
    · intro i j hij; fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · change ⟪h - c, b - h⟫ = 0; exact horth_c
      · change ⟪b - h, h - c⟫ = 0; rw [real_inner_comm]; exact horth_c
      · exact (hij rfl).elim
  have hlin_comb : ∀ (x y : E 2) (u v : ℝ), u + v = 1 →
      (u • x + v • y) - h = u • (x - h) + v • (y - h) := by
    intro x y u v huv
    calc (u • x + v • y) - h
        = (u • x + v • y) - (u + v) • h := by rw [huv, one_smul]
      _ = u • (x - h) + v • (y - h) := by module
  have hmem_T0 : ∀ x ∈ T0, ⟪x - h, c - a⟫ ≤ 0 := by
    intro x hx
    have hsub : T0 ⊆ {y : E 2 | ⟪y - h, c - a⟫ ≤ 0} := by
      apply convexHull_min
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · change ⟪a - h, c - a⟫ ≤ 0
          have : a - h = (-t) • (c - a) := by simp [h]
          rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq]
          nlinarith [hnorm_ac_pos]
        · change ⟪h - h, c - a⟫ ≤ 0; simp
        · change ⟪b - h, c - a⟫ ≤ 0
          rw [real_inner_comm, horth_ca_bh]
      · intro x hx y hy u v hu hv huv
        change ⟪(u • x + v • y) - h, c - a⟫ ≤ 0
        rw [hlin_comb x y u v huv, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hx) (mul_nonpos_of_nonneg_of_nonpos hv hy)
    exact hsub hx
  have hmem_T1 : ∀ x ∈ T1, 0 ≤ ⟪x - h, c - a⟫ := by
    intro x hx
    have hsub : T1 ⊆ {y : E 2 | 0 ≤ ⟪y - h, c - a⟫} := by
      apply convexHull_min
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · change 0 ≤ ⟪c - h, c - a⟫
          have : c - h = (1 - t) • (c - a) := by simp [h]; module
          rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq]
          nlinarith [hnorm_ac_pos, ht_lt_one]
        · change 0 ≤ ⟪h - h, c - a⟫; simp
        · change 0 ≤ ⟪b - h, c - a⟫
          rw [real_inner_comm, horth_ca_bh]
      · intro x hx y hy u v hu hv huv
        change 0 ≤ ⟪(u • x + v • y) - h, c - a⟫
        rw [hlin_comb x y u v huv, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)
    exact hsub hx
  have hunion : T0 ∪ T1 = convexHull ℝ (Set.range ![a, b, c]) := by
    apply Set.Subset.antisymm
    · apply Set.union_subset
      · apply convexHull_min _ (convex_convexHull ℝ _)
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact subset_convexHull ℝ _ ⟨0, rfl⟩
        · change h ∈ _
          have hh : h = (1 - t) • a + t • c := by simp [h]; module
          rw [hh]
          exact convex_convexHull ℝ _
            (subset_convexHull ℝ (Set.range ![a, b, c]) ⟨0, rfl⟩)
            (subset_convexHull ℝ (Set.range ![a, b, c]) ⟨2, rfl⟩) (by linarith) (by linarith) (by ring)
        · exact subset_convexHull ℝ _ ⟨1, rfl⟩
      · apply convexHull_min _ (convex_convexHull ℝ _)
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact subset_convexHull ℝ _ ⟨2, rfl⟩
        · change h ∈ _
          have hh : h = (1 - t) • a + t • c := by simp [h]; module
          rw [hh]
          exact convex_convexHull ℝ _
            (subset_convexHull ℝ (Set.range ![a, b, c]) ⟨0, rfl⟩)
            (subset_convexHull ℝ (Set.range ![a, b, c]) ⟨2, rfl⟩) (by linarith) (by linarith) (by ring)
        · exact subset_convexHull ℝ _ ⟨1, rfl⟩
    · intro x hx
      rw [mem_convexHull_iff_exists_fintype] at hx
      obtain ⟨ι, hfin, w, z, hw0, hw1, hz, rfl⟩ := hx
      have hαβγ : ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          ∑ i : ι, w i • z i = α • a + β • b + γ • c := by
        let α := ∑ i ∈ Finset.univ.filter (fun i => z i = a), w i
        let β := ∑ i ∈ Finset.univ.filter (fun i => z i ≠ a ∧ z i = b), w i
        let γ := ∑ i ∈ Finset.univ.filter (fun i => z i ≠ a ∧ z i ≠ b), w i
        refine ⟨α, β, γ,
          Finset.sum_nonneg fun i _ => hw0 i,
          Finset.sum_nonneg fun i _ => hw0 i,
          Finset.sum_nonneg fun i _ => hw0 i, ?_, ?_⟩
        · have hpart : ∑ i : ι, w i = α + β + γ := by
            have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => z i = a) w).symm
            have h2 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun i => z i ≠ a)) (fun i => z i = b) w).symm
            simp only [Finset.filter_filter] at h2
            rw [h1, h2, ← add_assoc]
          linarith
        · have hz_cases : ∀ i : ι, z i = a ∨ z i = b ∨ z i = c := by
            intro i
            obtain ⟨j, hj⟩ := hz i
            fin_cases j <;> simp [← hj]
          have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => z i = a) (fun i => w i • z i)).symm
          have h2 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun i => z i ≠ a)) (fun i => z i = b) (fun i => w i • z i)).symm
          simp only [Finset.filter_filter] at h2
          rw [h1, h2]
          have ha : ∑ i ∈ Finset.univ.filter (fun i => z i = a), w i • z i = α • a := by
            rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
          have hb : ∑ i ∈ Finset.univ.filter (fun i => z i ≠ a ∧ z i = b), w i • z i = β • b := by
            rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2.2]
          have hc : ∑ i ∈ Finset.univ.filter (fun i => z i ≠ a ∧ z i ≠ b), w i • z i = γ • c := by
            rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun i hi => ?_
            have ⟨hna, hnb⟩ := (Finset.mem_filter.mp hi).2
            have hzc : z i = c := by rcases hz_cases i with rfl | rfl | rfl <;> tauto
            rw [hzc]
          rw [ha, hb, hc, add_assoc]
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, heq⟩ := hαβγ
      rw [heq]
      have hh : h = (1 - t) • a + t • c := by simp [h]; module
      by_cases hcmp : γ * (1 - t) ≤ α * t
      · left
        rw [mem_convexHull_iff_exists_fintype]
        let u0 : ℝ := α - γ * (1 - t) / t
        let u1 : ℝ := γ / t
        have hu0 : 0 ≤ u0 := by
          change 0 ≤ α - γ * (1 - t) / t
          have : γ * (1 - t) / t ≤ α := (div_le_iff₀ ht_pos).mpr hcmp
          linarith
        have hu1 : 0 ≤ u1 := div_nonneg hγ (le_of_lt ht_pos)
        refine ⟨Fin 3, inferInstance, ![u0, u1, β], ![a, h, b], ?_, ?_, fun i => ⟨i, rfl⟩, ?_⟩
        · intro i; fin_cases i <;> assumption
        · simp [Fin.sum_univ_three, u0, u1]; field_simp; nlinarith
        · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, hh, u0, u1]
          have h1t : γ / t * t = γ := div_mul_cancel₀ γ (ne_of_gt ht_pos)
          have h2t : γ / t * (1 - t) = γ * (1 - t) / t := by ring
          calc (α - γ * (1 - t) / t) • a + (γ / t) • ((1 - t) • a + t • c) + β • b
              = (α - γ * (1 - t) / t + γ / t * (1 - t)) • a + β • b + (γ / t * t) • c := by module
            _ = α • a + β • b + γ • c := by rw [h1t, h2t]; simp
      · right
        push Not at hcmp
        rw [mem_convexHull_iff_exists_fintype]
        let u0 : ℝ := γ - α * t / (1 - t)
        let u1 : ℝ := α / (1 - t)
        have h1mt_pos : 0 < 1 - t := by linarith
        have hu0 : 0 ≤ u0 := by
          change 0 ≤ γ - α * t / (1 - t)
          have : α * t / (1 - t) ≤ γ := (div_le_iff₀ h1mt_pos).mpr (le_of_lt hcmp)
          linarith
        have hu1 : 0 ≤ u1 := div_nonneg hα (le_of_lt h1mt_pos)
        refine ⟨Fin 3, inferInstance, ![u0, u1, β], ![c, h, b], ?_, ?_, fun i => ⟨i, rfl⟩, ?_⟩
        · intro i; fin_cases i <;> assumption
        · simp [Fin.sum_univ_three, u0, u1]; field_simp; nlinarith
        · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, hh, u0, u1]
          have h1t : α / (1 - t) * (1 - t) = α := div_mul_cancel₀ α (ne_of_gt h1mt_pos)
          have h2t : α / (1 - t) * t = α * t / (1 - t) := by ring
          calc (γ - α * t / (1 - t)) • c + (α / (1 - t)) • ((1 - t) • a + t • c) + β • b
              = (α / (1 - t) * (1 - t)) • a + β • b + (γ - α * t / (1 - t) + α / (1 - t) * t) • c := by module
            _ = α • a + β • b + γ • c := by rw [h1t, h2t]; simp
  refine ⟨2, ![T0, T1], ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact hO0
    · exact hO1
  · rw [← hunion]; ext x; simp [Fin.exists_fin_two]
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hsep : ∀ y, y ∈ interior T0 → y ∈ interior T1 → False := by
      intro y hy0 hy1
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hy0) (mem_interior_iff_mem_nhds.mp hy1))
      set δ : ℝ := ε / (2 * ‖c - a‖)
      have hδ_pos : 0 < δ := div_pos hε (by positivity)
      have hmem_plus : y + δ • (c - a) ∈ T0 := by
        refine (hball ?_).1
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
        change ε / (2 * ‖c - a‖) * ‖c - a‖ < ε
        have hpos : 0 < ‖c - a‖ := norm_pos_iff.mpr hac_ne
        field_simp; linarith
      have hmem_minus : y - δ • (c - a) ∈ T1 := by
        refine (hball ?_).2
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
        change ε / (2 * ‖c - a‖) * ‖c - a‖ < ε
        have hpos : 0 < ‖c - a‖ := norm_pos_iff.mpr hac_ne
        field_simp; linarith
      have hp := hmem_T0 _ hmem_plus
      have hm := hmem_T1 _ hmem_minus
      have hpeq : ⟪(y + δ • (c - a)) - h, c - a⟫ = ⟪y - h, c - a⟫ + δ * ‖c - a‖ ^ 2 := by
        rw [show (y + δ • (c - a)) - h = (y - h) + δ • (c - a) by abel,
            inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hmeq : ⟪(y - δ • (c - a)) - h, c - a⟫ = ⟪y - h, c - a⟫ - δ * ‖c - a‖ ^ 2 := by
        rw [show (y - δ • (c - a)) - h = (y - h) - δ • (c - a) by abel,
            inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith [mul_pos hδ_pos hnorm_ac_pos]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hsep x hx1 hx2
    · exact hsep x hx2 hx1
    · exact (hij rfl).elim
set_option maxHeartbeats 5000000 in
theorem dissect_two (v : Fin 3 → E 2) (hv : AffineIndependent ℝ v) :
    HasFullDissection (convexHull ℝ (Set.range v)) := by
  let a := v 0
  let b := v 1
  let c := v 2
  have hv_eq : ![a, b, c] = v := by
    funext i; fin_cases i <;> rfl
  have hvi : AffineIndependent ℝ ![a, b, c] := by rwa [hv_eq]
  rw [← hv_eq]
  by_cases h1 : ‖b - a‖ ≤ ‖c - a‖ ∧ ‖b - c‖ ≤ ‖c - a‖
  · exact dissect_two_of_longest a b c hvi h1.1 h1.2
  · by_cases h2 : ‖c - a‖ ≤ ‖b - a‖ ∧ ‖c - b‖ ≤ ‖b - a‖
    · have heq : Set.range ![a, c, b] = Set.range ![a, b, c] := by
        ext x; constructor
        · rintro ⟨i, rfl⟩; fin_cases i
          · exact ⟨0, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨1, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i
          · exact ⟨0, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨1, rfl⟩
      rw [← heq]
      have hvi' : AffineIndependent ℝ ![a, c, b] := by
        let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
        have : ![a, c, b] = ![a, b, c] ∘ σ := by funext i; fin_cases i <;> rfl
        rw [this]; exact hvi.comp_embedding σ.toEmbedding
      exact dissect_two_of_longest a c b hvi' h2.1 h2.2
    · have h3 : ‖a - b‖ ≤ ‖c - b‖ ∧ ‖a - c‖ ≤ ‖c - b‖ := by
        have hba : ‖a - b‖ = ‖b - a‖ := norm_sub_rev a b
        have hcb : ‖b - c‖ = ‖c - b‖ := norm_sub_rev b c
        have hac : ‖a - c‖ = ‖c - a‖ := norm_sub_rev a c
        push Not at h1 h2
        by_cases hca : ‖b - a‖ ≤ ‖c - a‖
        · have hlt := h1 hca
          exact ⟨by linarith, by linarith⟩
        · have hgt : ‖c - a‖ ≤ ‖b - a‖ := le_of_not_ge hca
          have hlt := h2 hgt
          exact ⟨by linarith, by linarith⟩
      have heq : Set.range ![b, a, c] = Set.range ![a, b, c] := by
        ext x; constructor
        · rintro ⟨i, rfl⟩; fin_cases i
          · exact ⟨1, rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨2, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i
          · exact ⟨1, rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨2, rfl⟩
      rw [← heq]
      have hvi' : AffineIndependent ℝ ![b, a, c] := by
        let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        have : ![b, a, c] = ![a, b, c] ∘ σ := by funext i; fin_cases i <;> rfl
        rw [this]; exact hvi.comp_embedding σ.toEmbedding
      exact dissect_two_of_longest b a c hvi' h3.1 h3.2
end OrthoDev
end
section
namespace OrthoDev
open Set Finset
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma mem_convexHull_range_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} (v : Fin m → V) (x : V) :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • v i = x := by
  constructor
  · intro hx
    rw [mem_convexHull_iff_exists_fintype] at hx
    obtain ⟨ι, hfin, α, z, hα0, hα1, hz, rfl⟩ := hx
    choose idx hidx using hz
    let w : Fin m → ℝ := fun j => ∑ i ∈ Finset.univ.filter (fun i => idx i = j), α i
    refine ⟨w, fun j => Finset.sum_nonneg fun i _ => hα0 i, ?_, ?_⟩
    · change ∑ j : Fin m, ∑ i ∈ Finset.univ.filter (fun i => idx i = j), α i = 1
      have := Finset.sum_fiberwise_of_maps_to (g := idx) (s := Finset.univ) (t := Finset.univ)
        (fun i _ => Finset.mem_univ (idx i)) α
      linarith
    · change ∑ j : Fin m, (∑ i ∈ Finset.univ.filter (fun i => idx i = j), α i) • v j =
          ∑ i : ι, α i • z i
      have hterm : ∀ j : Fin m,
          (∑ i ∈ Finset.univ.filter (fun i => idx i = j), α i) • v j =
          ∑ i ∈ Finset.univ.filter (fun i => idx i = j), α i • z i := by
        intro j
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hji : idx i = j := (Finset.mem_filter.mp hi).2
        rw [← hji, hidx i]
      simp_rw [hterm]
      exact Finset.sum_fiberwise_of_maps_to (g := idx) (s := Finset.univ) (t := Finset.univ)
        (fun i _ => Finset.mem_univ (idx i)) (fun i => α i • z i)
  · rintro ⟨w, hw0, hw1, rfl⟩
    rw [mem_convexHull_iff_exists_fintype]
    exact ⟨Fin m, inferInstance, w, v, hw0, hw1, fun i => ⟨i, rfl⟩, rfl⟩
set_option maxHeartbeats 5000000 in
lemma bary_unique {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} {v : Fin m → V} (hv : AffineIndependent ℝ v)
    {w₁ w₂ : Fin m → ℝ}
    (hs₁ : ∑ i, w₁ i = 1) (hs₂ : ∑ i, w₂ i = 1)
    (heq : ∑ i, w₁ i • v i = ∑ i, w₂ i • v i) :
    w₁ = w₂ := by
  cases m with
  | zero => funext i; exact Fin.elim0 i
  | succ n =>
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp hv
    have hsum : ∑ i : {x : Fin (n + 1) // x ≠ 0}, (w₁ i.val - w₂ i.val) • (v i.val -ᵥ v 0) = 0 := by
      have hsub : ∑ i : Fin (n + 1), (w₁ i - w₂ i) • (v i - v 0) = 0 := by
        calc ∑ i : Fin (n + 1), (w₁ i - w₂ i) • (v i - v 0)
            = (∑ i : Fin (n + 1), w₁ i • v i - ∑ i : Fin (n + 1), w₂ i • v i) -
              (∑ i : Fin (n + 1), w₁ i - ∑ i : Fin (n + 1), w₂ i) • v 0 := by
              simp_rw [sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
              abel
          _ = 0 := by rw [heq, hs₁, hs₂]; simp
      rw [← Finset.add_sum_erase Finset.univ
        (fun i : Fin (n + 1) => (w₁ i - w₂ i) • (v i - v 0)) (Finset.mem_univ 0)] at hsub
      simp only [sub_self, smul_zero, zero_add] at hsub
      have heqv : (∑ i : {x : Fin (n + 1) // x ≠ 0}, (w₁ i.val - w₂ i.val) • (v i.val -ᵥ v 0)) =
          ∑ i ∈ Finset.univ.erase 0, (w₁ i - w₂ i) • (v i - v 0) := by
        refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ x.val⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro b hb
          exact ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩
        · intro x _; simp [vsub_eq_sub]
      rw [heqv, hsub]
    have hcoeff := (Fintype.linearIndependent_iff.mp hli) _ hsum
    funext i
    by_cases hi : i = 0
    · subst hi
      have hother : ∀ j ∈ Finset.univ.erase (0 : Fin (n + 1)), w₁ j = w₂ j := by
        intro j hj
        exact sub_eq_zero.mp (hcoeff ⟨j, (Finset.mem_erase.mp hj).1⟩)
      have h1 := (Finset.add_sum_erase Finset.univ w₁ (Finset.mem_univ 0)).symm
      have h2 := (Finset.add_sum_erase Finset.univ w₂ (Finset.mem_univ 0)).symm
      rw [hs₁] at h1; rw [hs₂] at h2
      have hse : ∑ j ∈ Finset.univ.erase 0, w₁ j = ∑ j ∈ Finset.univ.erase 0, w₂ j :=
        Finset.sum_congr rfl hother
      linarith
    · exact sub_eq_zero.mp (hcoeff ⟨i, hi⟩)
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Matrix
open scoped RealInnerProductSpace
noncomputable def simplexBasis {d : ℕ} (v : Fin (d + 1) → E d) (hv : AffineIndependent ℝ v) :
    Module.Basis (Fin d) ℝ (E d) := by
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp hv
  let e : Fin d ≃ {x : Fin (d + 1) // x ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x => x.val.pred x.property
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun x => Subtype.ext (Fin.succ_pred x.val x.property) }
  have hli' : LinearIndependent ℝ (fun i : Fin d => v i.succ - v 0) := by
    have hcomp := hli.comp e e.injective
    have heq : (fun i : Fin d => v i.succ - v 0) = (fun x : {x : Fin (d + 1) // x ≠ 0} => v x.val -ᵥ v 0) ∘ e := by
      funext i; simp [e, vsub_eq_sub]
    rwa [heq]
  have hcard : Fintype.card (Fin d) = Module.finrank ℝ (E d) := by
    simp [E]
  exact Module.Basis.mk hli' (ge_of_eq (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hli', hcard])))
set_option maxHeartbeats 5000000 in
lemma simplexBasis_apply {d : ℕ} (v : Fin (d + 1) → E d) (hv : AffineIndependent ℝ v) (i : Fin d) :
    simplexBasis v hv i = v i.succ - v 0 := by
  simp [simplexBasis]
noncomputable def baryCoord {d : ℕ} (v : Fin (d + 1) → E d) (hv : AffineIndependent ℝ v)
    (x : E d) (j : Fin (d + 1)) : ℝ :=
  if h : j = 0 then
    1 - ∑ i : Fin d, (simplexBasis v hv).repr (x - v 0) i
  else
    (simplexBasis v hv).repr (x - v 0) (j.pred h)
set_option maxHeartbeats 5000000 in
lemma sum_baryCoord {d : ℕ} (v : Fin (d + 1) → E d) (hv : AffineIndependent ℝ v) (x : E d) :
    ∑ j : Fin (d + 1), baryCoord v hv x j = 1 := by
  rw [Fin.sum_univ_succ]
  simp [baryCoord]
set_option maxHeartbeats 5000000 in
lemma baryCoord_comb {d : ℕ} (v : Fin (d + 1) → E d) (hv : AffineIndependent ℝ v) (x : E d) :
    ∑ j : Fin (d + 1), baryCoord v hv x j • v j = x := by
  rw [Fin.sum_univ_succ]
  simp only [baryCoord, ↓reduceDIte, Fin.succ_ne_zero, Fin.pred_succ]
  have hrepr := (simplexBasis v hv).sum_repr (x - v 0)
  simp_rw [simplexBasis_apply] at hrepr
  calc (1 - ∑ i : Fin d, (simplexBasis v hv).repr (x - v 0) i) • v 0 +
        ∑ i : Fin d, (simplexBasis v hv).repr (x - v 0) i • v i.succ
      = v 0 + ∑ i : Fin d, (simplexBasis v hv).repr (x - v 0) i • (v i.succ - v 0) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
        abel
    _ = v 0 + (x - v 0) := by rw [hrepr]
    _ = x := by abel
set_option maxHeartbeats 5000000 in
lemma continuous_baryCoord {d : ℕ} (v : Fin (d + 1) → E d) (hv : AffineIndependent ℝ v)
    (j : Fin (d + 1)) : Continuous (fun x : E d => baryCoord v hv x j) := by
  have hcont_repr : ∀ i : Fin d, Continuous (fun x : E d => (simplexBasis v hv).repr (x - v 0) i) := by
    intro i
    have hlin : Continuous (fun y : E d => (simplexBasis v hv).coord i y) :=
      ((simplexBasis v hv).coord i).continuous_of_finiteDimensional
    exact hlin.comp (continuous_id.sub continuous_const)
  by_cases hj : j = 0
  · subst hj
    simp only [baryCoord, ↓reduceDIte]
    exact continuous_const.sub (continuous_finsetSum _ fun i _ => hcont_repr i)
  · simp only [baryCoord, hj, ↓reduceDIte]
    exact hcont_repr (j.pred hj)
set_option maxHeartbeats 5000000 in
lemma mem_interior_simplex_iff {d : ℕ} {v : Fin (d + 1) → E d} (hv : AffineIndependent ℝ v)
    {x : E d} :
    x ∈ interior (convexHull ℝ (Set.range v)) ↔ ∀ j : Fin (d + 1), 0 < baryCoord v hv x j := by
  constructor
  · intro hx j
    by_contra hle; push Not at hle
    obtain ⟨k, hk⟩ : ∃ k : Fin (d + 1), k ≠ j := by
      cases d with
      | zero =>
        exfalso
        have h1 := sum_baryCoord v hv x
        have hj0 : j = 0 := Fin.eq_zero j
        subst hj0
        simp at h1; linarith
      | succ m =>
        by_cases hj0 : j = 0
        · exact ⟨(0 : Fin (m + 1)).succ, by rw [hj0]; exact Fin.succ_ne_zero _⟩
        · exact ⟨0, Ne.symm hj0⟩
    let u : E d := v k - v j
    have hnhds := mem_interior_iff_mem_nhds.mp hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr (hv.injective.ne hk)
    set δ : ℝ := ε / (2 * ‖u‖)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    have hmem : x + δ • u ∈ convexHull ℝ (Set.range v) := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hδ_pos]
      change ε / (2 * ‖u‖) * ‖u‖ < ε
      have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      field_simp; linarith
    obtain ⟨w, hw0, hw1, hweq⟩ := (mem_convexHull_range_iff v _).mp hmem
    let w' : Fin (d + 1) → ℝ := fun i =>
      baryCoord v hv x i + (if i = k then δ else 0) - (if i = j then δ else 0)
    have hw'_sum : ∑ i : Fin (d + 1), w' i = 1 := by
      simp only [w', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, sum_baryCoord]
      ring
    have hw'_comb : ∑ i : Fin (d + 1), w' i • v i = x + δ • u := by
      simp only [w', sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        baryCoord_comb, u, smul_sub]
      abel
    have hweq' : w = w' := bary_unique hv hw1 hw'_sum (hweq.trans hw'_comb.symm)
    have hj_val : w j = baryCoord v hv x j - δ := by
      rw [hweq']; simp [w', Ne.symm hk]
    linarith [hw0 j]
  · intro hpos
    let U : Set (E d) := {y | ∀ j : Fin (d + 1), 0 < baryCoord v hv y j}
    have hU_open : IsOpen U := by
      have : U = ⋂ j : Fin (d + 1), {y | 0 < baryCoord v hv y j} := by ext y; simp [U]
      rw [this]
      exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_baryCoord v hv j)
    have hU_sub : U ⊆ convexHull ℝ (Set.range v) := by
      intro y hy
      rw [mem_convexHull_range_iff]
      exact ⟨baryCoord v hv y, fun j => le_of_lt (hy j), sum_baryCoord v hv y, baryCoord_comb v hv y⟩
    exact interior_maximal hU_sub hU_open hpos
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter
open scoped RealInnerProductSpace Topology
set_option maxHeartbeats 5000000 in
lemma exists_gram_solution_tendsto
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m : ℕ} {u : ℕ → Fin m → V} {u₀ : Fin m → V}
    {y : ℕ → V} {y₀ : V} {α₀ : Fin m → ℝ}
    (hli : LinearIndependent ℝ u₀)
    (hu : ∀ q : Fin m, Tendsto (fun j => u j q) atTop (𝓝 (u₀ q)))
    (hy : Tendsto y atTop (𝓝 y₀))
    (hα₀ : ∀ p : Fin m, ⟪(∑ q : Fin m, α₀ q • u₀ q) - y₀, u₀ p⟫ = 0) :
    ∃ α : ℕ → Fin m → ℝ,
      Tendsto α atTop (𝓝 α₀) ∧
      ∀ᶠ j in atTop, ∀ p : Fin m, ⟪(∑ q : Fin m, α j q • u j q) - y j, u j p⟫ = 0 := by
  cases m with
  | zero =>
    refine ⟨fun _ => Fin.elim0, ?_, Filter.Eventually.of_forall fun _ p => Fin.elim0 p⟩
    have : α₀ = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst this
    exact tendsto_const_nhds
  | succ k =>
    let g : ℕ → Fin (k + 1) → Fin (k + 1) → ℝ := fun j p q => ⟪u j p, u j q⟫
    let g₀ : Fin (k + 1) → Fin (k + 1) → ℝ := fun p q => ⟪u₀ p, u₀ q⟫
    let rhs : ℕ → Fin (k + 1) → ℝ := fun j p => ⟪y j, u j p⟫
    let rhs₀ : Fin (k + 1) → ℝ := fun p => ⟪y₀, u₀ p⟫
    let G : ℕ → (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) := fun j =>
      { toFun := fun α p => ∑ q : Fin (k + 1), g j p q * α q
        map_add' := fun a b => by funext p; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring }
    let G₀ : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
      { toFun := fun α p => ∑ q : Fin (k + 1), g₀ p q * α q
        map_add' := fun a b => by funext p; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring }
    have hg_tend : ∀ p q : Fin (k + 1), Tendsto (fun j => g j p q) atTop (𝓝 (g₀ p q)) :=
      fun p q => (hu p).inner (hu q)
    have hrhs_tend : ∀ p : Fin (k + 1), Tendsto (fun j => rhs j p) atTop (𝓝 (rhs₀ p)) :=
      fun p => hy.inner (hu p)
    have hG₀_inj : Function.Injective G₀ := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      let w : V := ∑ q : Fin (k + 1), a q • u₀ q
      have hw_norm : ‖w‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        change ⟪∑ p, a p • u₀ p, ∑ q, a q • u₀ q⟫ = 0
        rw [sum_inner]
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [real_inner_smul_left, inner_sum]
        have hrow := congrFun ha p
        simp only [G₀, LinearMap.coe_mk, AddHom.coe_mk, g₀, Pi.zero_apply] at hrow
        have hrow' : ∑ q, ⟪u₀ p, a q • u₀ q⟫ = 0 := by
          simpa [real_inner_smul_right, mul_comm] using hrow
        rw [hrow', mul_zero]
      have hw_zero : w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg w])
      have h0 := (Fintype.linearIndependent_iff.mp hli) a hw_zero
      funext q; exact h0 q
    have hG₀_bij : Function.Bijective G₀ := ⟨hG₀_inj, LinearMap.surjective_of_injective hG₀_inj⟩
    let eG₀ : (Fin (k + 1) → ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ) :=
      (LinearEquiv.ofBijective G₀ hG₀_bij).toContinuousLinearEquiv
    set M : ℝ := ‖(eG₀.symm : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ))‖ + 1
    have hM_pos : 0 < M := by have := norm_nonneg (eG₀.symm : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ)); linarith
    have hlower : ∀ a : Fin (k + 1) → ℝ, ‖a‖ ≤ M * ‖G₀ a‖ := by
      intro a
      have h1 : ‖a‖ = ‖eG₀.symm (G₀ a)‖ := by congr 1; exact (eG₀.symm_apply_apply a).symm
      rw [h1]
      calc ‖(eG₀.symm : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ)) (G₀ a)‖
          ≤ ‖(eG₀.symm : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ))‖ * ‖G₀ a‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖G₀ a‖ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
    have hG₀_α₀ : G₀ α₀ = rhs₀ := by
      funext p
      have hp := hα₀ p
      rw [inner_sub_left, sum_inner] at hp
      simp only [G₀, LinearMap.coe_mk, AddHom.coe_mk, g₀, rhs₀]
      have hcomm : ∑ q : Fin (k + 1), ⟪u₀ p, u₀ q⟫ * α₀ q =
          ∑ q : Fin (k + 1), ⟪α₀ q • u₀ q, u₀ p⟫ := by
        refine Finset.sum_congr rfl fun q _ => by
          rw [real_inner_smul_left, real_inner_comm, mul_comm]
      rw [hcomm]; linarith
    set δg : ℝ := 1 / (2 * M * ((k : ℝ) + 1))
    have hδg_pos : 0 < δg := div_pos one_pos (by positivity)
    have hev_g : ∀ᶠ j in atTop, ∀ p q : Fin (k + 1), |g j p q - g₀ p q| < δg := by
      rw [Filter.eventually_all]; intro p
      rw [Filter.eventually_all]; intro q
      have hsub : Tendsto (fun j => |g j p q - g₀ p q|) atTop (𝓝 0) := by
        simpa using ((hg_tend p q).sub_const (g₀ p q)).abs
      exact hsub.eventually (Iio_mem_nhds hδg_pos)
    have hev_lower : ∀ᶠ j in atTop, ∀ a : Fin (k + 1) → ℝ, ‖a‖ ≤ 2 * M * ‖G j a‖ := by
      refine hev_g.mono fun j hj a => ?_
      have hdiff : ‖G j a - G₀ a‖ ≤ (1 / (2 * M)) * ‖a‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
        change |∑ q, g j p q * a q - ∑ q, g₀ p q * a q| ≤ _
        rw [← Finset.sum_sub_distrib]
        calc |∑ q, (g j p q * a q - g₀ p q * a q)|
            ≤ ∑ q, |g j p q * a q - g₀ p q * a q| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ q, |g j p q - g₀ p q| * |a q| :=
              Finset.sum_congr rfl fun q _ => by rw [← sub_mul, abs_mul]
          _ ≤ ∑ _q : Fin (k + 1), δg * ‖a‖ := by
              refine Finset.sum_le_sum fun q _ => mul_le_mul (hj p q).le ?_ (abs_nonneg _) hδg_pos.le
              have := norm_le_pi_norm a q; rwa [Real.norm_eq_abs] at this
          _ = ((k : ℝ) + 1) * (δg * ‖a‖) := by simp
          _ = (1 / (2 * M)) * ‖a‖ := by
              simp only [δg]
              have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
              have hMne : M ≠ 0 := hM_pos.ne'
              field_simp
      have htri : ‖G₀ a‖ ≤ ‖G j a‖ + ‖G j a - G₀ a‖ := by
        calc ‖G₀ a‖ = ‖G j a - (G j a - G₀ a)‖ := by congr 1; abel
          _ ≤ ‖G j a‖ + ‖G j a - G₀ a‖ := norm_sub_le _ _
      have h1 := hlower a
      have h3 : M * (1 / (2 * M)) = 1 / 2 := by field_simp [hM_pos.ne']
      nlinarith [norm_nonneg a, norm_nonneg (G j a)]
    classical
    let α : ℕ → Fin (k + 1) → ℝ := fun j =>
      if h : ∀ a : Fin (k + 1) → ℝ, ‖a‖ ≤ 2 * M * ‖G j a‖ then
        have hinj : Function.Injective (G j) := by
          rw [injective_iff_map_eq_zero]
          intro a ha
          have := h a; rw [ha, norm_zero, mul_zero] at this
          exact norm_eq_zero.mp (le_antisymm this (norm_nonneg a))
        (LinearMap.surjective_of_injective hinj (rhs j)).choose
      else α₀
    have hα_sol : ∀ᶠ j in atTop, G j (α j) = rhs j := by
      refine hev_lower.mono fun j hj => ?_
      simp only [α, dif_pos hj]
      have hinj : Function.Injective (G j) := by
        rw [injective_iff_map_eq_zero]
        intro a ha
        have := hj a; rw [ha, norm_zero, mul_zero] at this
        exact norm_eq_zero.mp (le_antisymm this (norm_nonneg a))
      exact (LinearMap.surjective_of_injective hinj (rhs j)).choose_spec
    have hα_tend : Tendsto α atTop (𝓝 α₀) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have h1 : ∀ᶠ j in atTop, ‖rhs j - rhs₀‖ < η / (4 * M) := by
        have ht : Tendsto (fun j => ‖rhs j - rhs₀‖) atTop (𝓝 0) := by
          have : Tendsto rhs atTop (𝓝 rhs₀) := tendsto_pi_nhds.mpr hrhs_tend
          simpa using (this.sub_const rhs₀).norm
        exact ht.eventually (Iio_mem_nhds (div_pos hη (by positivity)))
      have h2 : ∀ᶠ j in atTop, ‖G j α₀ - G₀ α₀‖ < η / (4 * M) := by
        have ht : Tendsto (fun j => G j α₀) atTop (𝓝 (G₀ α₀)) := by
          refine tendsto_pi_nhds.mpr fun p => ?_
          change Tendsto (fun j => ∑ q, g j p q * α₀ q) atTop (𝓝 (∑ q, g₀ p q * α₀ q))
          exact tendsto_finsetSum _ fun q _ => (hg_tend p q).mul_const (α₀ q)
        have ht' : Tendsto (fun j => ‖G j α₀ - G₀ α₀‖) atTop (𝓝 0) := by
          simpa using (ht.sub_const (G₀ α₀)).norm
        exact ht'.eventually (Iio_mem_nhds (div_pos hη (by positivity)))
      have hall := hev_lower.and (hα_sol.and (h1.and h2))
      rw [Filter.eventually_atTop] at hall
      obtain ⟨N, hN⟩ := hall
      refine ⟨N, fun j hj => ?_⟩
      obtain ⟨hlow, hsol, hr, hGa⟩ := hN j hj
      rw [dist_eq_norm]
      have hres : G j (α j - α₀) = (rhs j - rhs₀) - (G j α₀ - G₀ α₀) := by
        rw [map_sub, hsol, ← hG₀_α₀]; abel
      have hbound := hlow (α j - α₀)
      rw [hres] at hbound
      have htri : ‖(rhs j - rhs₀) - (G j α₀ - G₀ α₀)‖ ≤ ‖rhs j - rhs₀‖ + ‖G j α₀ - G₀ α₀‖ :=
        norm_sub_le _ _
      have h3 : 2 * M * (η / (4 * M) + η / (4 * M)) = η := by field_simp [hM_pos.ne']; ring
      nlinarith [hM_pos]
    refine ⟨α, hα_tend, hα_sol.mono fun j hsol p => ?_⟩
    rw [inner_sub_left, sum_inner]
    have hrow := congrFun hsol p
    simp only [G, LinearMap.coe_mk, AddHom.coe_mk, g, rhs] at hrow
    have hcomm : ∑ q : Fin (k + 1), ⟪α j q • u j q, u j p⟫ =
        ∑ q : Fin (k + 1), ⟪u j p, u j q⟫ * α j q := by
      refine Finset.sum_congr rfl fun q _ => by
        rw [real_inner_smul_left, real_inner_comm, mul_comm]
    rw [hcomm, hrow, sub_self]
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
structure LatticePath (k m : ℕ) where
  pt : Fin (k + m + 1) → Fin (k + 1) × Fin (m + 1)
  start_eq : pt ⟨0, by omega⟩ = (⟨0, by omega⟩, ⟨0, by omega⟩)
  end_eq : pt ⟨k + m, by omega⟩ = (⟨k, by omega⟩, ⟨m, by omega⟩)
  step_valid : ∀ r : Fin (k + m),
    ((pt r.succ).1.val = (pt r.castSucc).1.val + 1 ∧ (pt r.succ).2.val = (pt r.castSucc).2.val) ∨
    ((pt r.succ).1.val = (pt r.castSucc).1.val ∧ (pt r.succ).2.val = (pt r.castSucc).2.val + 1)
set_option maxHeartbeats 5000000 in
lemma LatticePath.sum_eq {k m : ℕ} (γ : LatticePath k m) (r : Fin (k + m + 1)) :
    (γ.pt r).1.val + (γ.pt r).2.val = r.val := by
  induction r using Fin.induction with
  | zero =>
    have h0 : γ.pt 0 = (0, 0) := γ.start_eq
    simp [h0]
  | succ r ih =>
    rcases γ.step_valid r with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Fin.val_succ, Fin.val_castSucc] at ih ⊢ <;> omega
set_option maxHeartbeats 5000000 in
lemma LatticePath.fst_mono {k m : ℕ} (γ : LatticePath k m) {r₁ r₂ : Fin (k + m + 1)}
    (h : r₁ ≤ r₂) : (γ.pt r₁).1.val ≤ (γ.pt r₂).1.val := by
  have aux : ∀ d : ℕ, ∀ r : Fin (k + m + 1), r.val + d = r₂.val → (γ.pt r).1.val ≤ (γ.pt r₂).1.val := by
    intro d
    induction d with
    | zero =>
      intro r hr
      have : r = r₂ := Fin.ext (by omega)
      rw [this]
    | succ d ih =>
      intro r hr
      let r' : Fin (k + m) := ⟨r.val, by omega⟩
      have hnext : r'.castSucc = r := Fin.ext rfl
      have hstep : (γ.pt r'.castSucc).1.val ≤ (γ.pt r'.succ).1.val := by
        rcases γ.step_valid r' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      have hrec := ih r'.succ (by simp [r', Fin.val_succ]; omega)
      rw [← hnext]
      exact hstep.trans hrec
  exact aux (r₂.val - r₁.val) r₁ (by omega)
set_option maxHeartbeats 5000000 in
lemma LatticePath.snd_mono {k m : ℕ} (γ : LatticePath k m) {r₁ r₂ : Fin (k + m + 1)}
    (h : r₁ ≤ r₂) : (γ.pt r₁).2.val ≤ (γ.pt r₂).2.val := by
  have aux : ∀ d : ℕ, ∀ r : Fin (k + m + 1), r.val + d = r₂.val → (γ.pt r).2.val ≤ (γ.pt r₂).2.val := by
    intro d
    induction d with
    | zero =>
      intro r hr
      have : r = r₂ := Fin.ext (by omega)
      rw [this]
    | succ d ih =>
      intro r hr
      let r' : Fin (k + m) := ⟨r.val, by omega⟩
      have hnext : r'.castSucc = r := Fin.ext rfl
      have hstep : (γ.pt r'.castSucc).2.val ≤ (γ.pt r'.succ).2.val := by
        rcases γ.step_valid r' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      have hrec := ih r'.succ (by simp [r', Fin.val_succ]; omega)
      rw [← hnext]
      exact hstep.trans hrec
  exact aux (r₂.val - r₁.val) r₁ (by omega)
set_option maxHeartbeats 5000000 in
lemma LatticePath.pt_injective {k m : ℕ} (γ : LatticePath k m) : Function.Injective γ.pt := by
  intro r₁ r₂ h
  have h1 := γ.sum_eq r₁
  have h2 := γ.sum_eq r₂
  rw [h] at h1
  exact Fin.ext (by omega)
def LatticePath.swap {k m : ℕ} (γ : LatticePath k m) : LatticePath m k where
  pt r := ((γ.pt ⟨r.val, by omega⟩).2, (γ.pt ⟨r.val, by omega⟩).1)
  start_eq := by
    change ((γ.pt ⟨0, by omega⟩).2, (γ.pt ⟨0, by omega⟩).1) = (⟨0, by omega⟩, ⟨0, by omega⟩)
    rw [γ.start_eq]
  end_eq := by
    have : (⟨m + k, by omega⟩ : Fin (k + m + 1)) = ⟨k + m, by omega⟩ := Fin.ext (Nat.add_comm m k)
    dsimp only; rw [this, γ.end_eq]
  step_valid r := by
    let r' : Fin (k + m) := ⟨r.val, by omega⟩
    have hc1 : (⟨r.castSucc.val, by omega⟩ : Fin (k + m + 1)) = r'.castSucc := Fin.ext rfl
    have hc2 : (⟨r.succ.val, by omega⟩ : Fin (k + m + 1)) = r'.succ := Fin.ext rfl
    dsimp only; rw [hc1, hc2]
    rcases γ.step_valid r' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
set_option maxHeartbeats 5000000 in
lemma staircase_cover_weights :
    ∀ (k m : ℕ) (a : Fin (k + 1) → ℝ) (b : Fin (m + 1) → ℝ),
      (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
      (∑ i : Fin (k + 1), a i = 1) → (∑ j : Fin (m + 1), b j = 1) →
      ∃ (γ : LatticePath k m) (t : Fin (k + m + 1) → ℝ),
        (∀ r, 0 ≤ t r) ∧
        (∑ r : Fin (k + m + 1), t r = 1) ∧
        (∀ i : Fin (k + 1), ∑ r : Fin (k + m + 1), (if (γ.pt r).1 = i then t r else 0) = a i) ∧
        (∀ j : Fin (m + 1), ∑ r : Fin (k + m + 1), (if (γ.pt r).2 = j then t r else 0) = b j) := by
  have step_le : ∀ (n : ℕ)
      (ih : ∀ (k' m' : ℕ), k' + m' = n →
        ∀ (a : Fin (k' + 1) → ℝ) (b : Fin (m' + 1) → ℝ),
          (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
          (∑ i : Fin (k' + 1), a i = 1) → (∑ j : Fin (m' + 1), b j = 1) →
          ∃ (γ : LatticePath k' m') (t : Fin (k' + m' + 1) → ℝ),
            (∀ r, 0 ≤ t r) ∧
            (∑ r : Fin (k' + m' + 1), t r = 1) ∧
            (∀ i : Fin (k' + 1), ∑ r : Fin (k' + m' + 1), (if (γ.pt r).1 = i then t r else 0) = a i) ∧
            (∀ j : Fin (m' + 1), ∑ r : Fin (k' + m' + 1), (if (γ.pt r).2 = j then t r else 0) = b j))
      (k m : ℕ) (hn : k + m = n + 1)
      (a : Fin (k + 1) → ℝ) (b : Fin (m + 1) → ℝ)
      (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
      (has : ∑ i : Fin (k + 1), a i = 1) (hbs : ∑ j : Fin (m + 1), b j = 1)
      (hcmp : a ⟨0, by omega⟩ ≤ b ⟨0, by omega⟩),
      ∃ (γ : LatticePath k m) (t : Fin (k + m + 1) → ℝ),
        (∀ r, 0 ≤ t r) ∧
        (∑ r : Fin (k + m + 1), t r = 1) ∧
        (∀ i : Fin (k + 1), ∑ r : Fin (k + m + 1), (if (γ.pt r).1 = i then t r else 0) = a i) ∧
        (∀ j : Fin (m + 1), ∑ r : Fin (k + m + 1), (if (γ.pt r).2 = j then t r else 0) = b j) := by
    intro n ih k m hn a b ha hb has hbs hcmp
    cases k with
    | zero =>
      have ha0 : a 0 = 1 := (Fin.sum_univ_one a).symm.trans has
      have hb0 : b ⟨0, by omega⟩ = 1 := by
        have hle1 : b ⟨0, by omega⟩ ≤ 1 := by
          rw [← hbs]
          exact Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ _)
        have h0eq : (0 : Fin (0 + 1)) = ⟨0, by omega⟩ := rfl
        rw [h0eq] at ha0; linarith
      have hbrest : ∀ j : Fin (m + 1), j.val ≠ 0 → b j = 0 := by
        intro j hj
        have hsum_er : ∑ x ∈ Finset.univ.erase ⟨0, by omega⟩, b x = 0 := by
          have := Finset.add_sum_erase Finset.univ b (Finset.mem_univ ⟨0, by omega⟩)
          linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hb x).mp hsum_er j
          (Finset.mem_erase.mpr ⟨fun heq => hj (congrArg Fin.val heq), Finset.mem_univ j⟩)
      let γ : LatticePath 0 m :=
        { pt := fun r => (⟨0, by omega⟩, ⟨r.val, by omega⟩)
          start_eq := rfl
          end_eq := by ext <;> simp
          step_valid := fun r => Or.inr ⟨rfl, by simp [Fin.val_succ, Fin.val_castSucc]⟩ }
      let t : Fin (0 + m + 1) → ℝ := fun r => if r.val = 0 then 1 else 0
      refine ⟨γ, t, fun r => by dsimp [t]; split_ifs <;> norm_num, ?_, ?_, ?_⟩
      · rw [← Finset.add_sum_erase Finset.univ t (Finset.mem_univ ⟨0, by omega⟩)]
        have hr : ∑ x ∈ Finset.univ.erase ⟨0, by omega⟩, t x = 0 :=
          Finset.sum_eq_zero fun x hx => if_neg (fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h))
        rw [hr, add_zero]; simp [t]
      · intro i
        have hi : i = 0 := Fin.ext (by omega)
        subst hi
        have : ∑ r : Fin (0 + m + 1), (if (γ.pt r).1 = 0 then t r else 0) = ∑ r, t r :=
          Finset.sum_congr rfl fun r _ => by simp [γ]
        rw [this, ← Finset.add_sum_erase Finset.univ t (Finset.mem_univ ⟨0, by omega⟩)]
        have hr : ∑ x ∈ Finset.univ.erase ⟨0, by omega⟩, t x = 0 :=
          Finset.sum_eq_zero fun x hx => if_neg (fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h))
        rw [hr, add_zero]; exact (if_pos rfl).trans ha0.symm
      · intro j
        have heq : ∑ r : Fin (0 + m + 1), (if (γ.pt r).2 = j then t r else 0) =
            t ⟨j.val, by omega⟩ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨j.val, by omega⟩)]
          have hr : ∑ x ∈ Finset.univ.erase ⟨j.val, by omega⟩, (if (γ.pt x).2 = j then t x else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => by
              rw [if_neg]; intro h
              have hv : x.val = j.val := congrArg Fin.val h
              exact (Finset.mem_erase.mp hx).1 (Fin.ext hv)
          simp [γ, hr]
        rw [heq]; dsimp [t]
        split_ifs with h0
        · have : j = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hb0]
        · exact (hbrest j h0).symm
    | succ k' =>
      have hrem_pos_or_zero : 0 ≤ 1 - a ⟨0, by omega⟩ := by
        have : a ⟨0, by omega⟩ ≤ 1 := by
          rw [← has]
          exact Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ _)
        linarith
      by_cases hrem0 : 1 - a ⟨0, by omega⟩ = 0
      · have ha0 : a ⟨0, by omega⟩ = 1 := by linarith
        have hb0 : b ⟨0, by omega⟩ = 1 := by
          have hle1 : b ⟨0, by omega⟩ ≤ 1 := by
            rw [← hbs]
            exact Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ _)
          linarith
        have harest : ∀ i : Fin (k' + 2), i.val ≠ 0 → a i = 0 := by
          intro i hi
          have hsum_er : ∑ x ∈ Finset.univ.erase ⟨0, by omega⟩, a x = 0 := by
            have := Finset.add_sum_erase Finset.univ a (Finset.mem_univ ⟨0, by omega⟩)
            linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => ha x).mp hsum_er i
            (Finset.mem_erase.mpr ⟨fun heq => hi (congrArg Fin.val heq), Finset.mem_univ i⟩)
        have hbrest : ∀ j : Fin (m + 1), j.val ≠ 0 → b j = 0 := by
          intro j hj
          have hsum_er : ∑ x ∈ Finset.univ.erase ⟨0, by omega⟩, b x = 0 := by
            have := Finset.add_sum_erase Finset.univ b (Finset.mem_univ ⟨0, by omega⟩)
            linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hb x).mp hsum_er j
            (Finset.mem_erase.mpr ⟨fun heq => hj (congrArg Fin.val heq), Finset.mem_univ j⟩)
        let γ : LatticePath (k' + 1) m :=
          { pt := fun r =>
              if hr : r.val ≤ k' + 1 then (⟨r.val, by omega⟩, ⟨0, by omega⟩)
              else (⟨k' + 1, by omega⟩, ⟨r.val - (k' + 1), by omega⟩)
            start_eq := by simp
            end_eq := by
              by_cases hm : m = 0
              · subst hm; simp
              · have hgt : ¬(k' + 1 + m ≤ k' + 1) := by omega
                simp only [dif_neg hgt]
                exact Prod.ext (Fin.ext rfl) (Fin.ext (Nat.add_sub_cancel_left (k' + 1) m))
            step_valid := fun r => by
              by_cases h1 : r.val + 1 ≤ k' + 1
              · have h0 : r.val ≤ k' + 1 := by omega
                simp only [Fin.val_succ, Fin.val_castSucc, dif_pos h1, dif_pos h0]
                exact Or.inl ⟨trivial, trivial⟩
              · by_cases h0 : r.val ≤ k' + 1
                · simp only [Fin.val_succ, Fin.val_castSucc, dif_neg h1, dif_pos h0]
                  exact Or.inr ⟨by omega, by omega⟩
                · simp only [Fin.val_succ, Fin.val_castSucc, dif_neg h1, dif_neg h0]
                  exact Or.inr ⟨trivial, by omega⟩ }
        let t : Fin (k' + 1 + m + 1) → ℝ := fun r => if r.val = 0 then 1 else 0
        refine ⟨γ, t, fun r => by dsimp [t]; split_ifs <;> norm_num, ?_, ?_, ?_⟩
        · rw [← Finset.add_sum_erase Finset.univ t (Finset.mem_univ ⟨0, by omega⟩)]
          have hr : ∑ x ∈ Finset.univ.erase ⟨0, by omega⟩, t x = 0 :=
            Finset.sum_eq_zero fun x hx => if_neg (fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h))
          rw [hr, add_zero]; simp [t]
        · intro i
          have hsum_i : ∑ r : Fin (k' + 1 + m + 1), (if (γ.pt r).1 = i then t r else 0) =
              if i.val = 0 then 1 else 0 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
            have hr : ∑ x ∈ Finset.univ.erase ⟨0, by omega⟩, (if (γ.pt x).1 = i then t x else 0) = 0 :=
              Finset.sum_eq_zero fun x hx => by
                dsimp [t]; rw [if_neg (fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h))]; simp
            rw [hr, add_zero]
            have h0le : 0 ≤ k' + 1 := Nat.zero_le _
            simp only [t, ↓reduceIte, γ, dif_pos h0le]
            by_cases hi : i.val = 0
            · rw [if_pos hi, if_pos (Fin.ext hi.symm)]
            · rw [if_neg hi, if_neg (fun h => hi (congrArg Fin.val h).symm)]
          rw [hsum_i]
          split_ifs with h0
          · have : i = ⟨0, by omega⟩ := Fin.ext h0; rw [this, ha0]
          · exact (harest i h0).symm
        · intro j
          have hsum_j : ∑ r : Fin (k' + 1 + m + 1), (if (γ.pt r).2 = j then t r else 0) =
              if j.val = 0 then 1 else 0 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
            have hr : ∑ x ∈ Finset.univ.erase ⟨0, by omega⟩, (if (γ.pt x).2 = j then t x else 0) = 0 :=
              Finset.sum_eq_zero fun x hx => by
                dsimp [t]; rw [if_neg (fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h))]; simp
            rw [hr, add_zero]
            have h0le : 0 ≤ k' + 1 := Nat.zero_le _
            simp only [t, ↓reduceIte, γ, dif_pos h0le]
            by_cases hj : j.val = 0
            · rw [if_pos hj, if_pos (Fin.ext hj.symm)]
            · rw [if_neg hj, if_neg (fun h => hj (congrArg Fin.val h).symm)]
          rw [hsum_j]
          split_ifs with h0
          · have : j = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hb0]
          · exact (hbrest j h0).symm
      · have hrem_pos : 0 < 1 - a ⟨0, by omega⟩ := lt_of_le_of_ne hrem_pos_or_zero (Ne.symm hrem0)
        let s : ℝ := 1 - a ⟨0, by omega⟩
        let a' : Fin (k' + 1) → ℝ := fun i => a i.succ / s
        let b' : Fin (m + 1) → ℝ := fun j =>
          (if j.val = 0 then b j - a ⟨0, by omega⟩ else b j) / s
        have ha'_nn : ∀ i, 0 ≤ a' i := fun i => div_nonneg (ha _) hrem_pos.le
        have hb'_nn : ∀ j, 0 ≤ b' j := fun j => by
          dsimp [b']; refine div_nonneg ?_ hrem_pos.le
          split_ifs with h0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext h0; rw [hjeq]; exact sub_nonneg.mpr hcmp
          · exact hb j
        have ha'_sum : ∑ i : Fin (k' + 1), a' i = 1 := by
          dsimp [a']; rw [← Finset.sum_div]
          have htot := Fin.sum_univ_succ a
          have heq : ∑ i : Fin (k' + 1), a i.succ = s := by dsimp [s]; linarith [has, htot]
          rw [heq, div_self hrem_pos.ne']
        have hb'_sum : ∑ j : Fin (m + 1), b' j = 1 := by
          dsimp [b']; rw [← Finset.sum_div]
          have heq : ∑ j : Fin (m + 1), (if j.val = 0 then b j - a ⟨0, by omega⟩ else b j) = s := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
            have hrest : ∑ x ∈ Finset.univ.erase ⟨0, by omega⟩,
                (if x.val = 0 then b x - a ⟨0, by omega⟩ else b x) =
                ∑ x ∈ Finset.univ.erase ⟨0, by omega⟩, b x :=
              Finset.sum_congr rfl fun x hx =>
                if_neg (fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h))
            rw [hrest, if_pos rfl]
            have htot := Finset.add_sum_erase Finset.univ b (Finset.mem_univ ⟨0, by omega⟩)
            dsimp [s]
            change b ⟨0, by omega⟩ - a ⟨0, by omega⟩ + ∑ x ∈ Finset.univ.erase ⟨0, by omega⟩, b x = 1 - a ⟨0, by omega⟩
            linarith [hbs, htot]
          rw [show (∑ i : Fin (m + 1), if i.val = 0 then b i - a 0 else b i) = s from heq]
          exact div_self hrem_pos.ne'
        obtain ⟨γ', t', ht'_nn, ht'_sum, hma', hmb'⟩ :=
          ih k' m (by omega) a' b' ha'_nn hb'_nn ha'_sum hb'_sum
        let γ : LatticePath (k' + 1) m :=
          { pt := fun r =>
              if hr : r.val = 0 then (⟨0, by omega⟩, ⟨0, by omega⟩)
              else
                let p := γ'.pt ⟨r.val - 1, by omega⟩
                (p.1.succ, p.2)
            start_eq := by simp
            end_eq := by
              have hne : k' + 1 + m ≠ 0 := by omega
              simp only [hne, ↓reduceDIte]
              have hend := γ'.end_eq
              have hsub : k' + 1 + m - 1 = k' + m := by omega
              ext
              · dsimp; rw [show (⟨k' + 1 + m - 1, _⟩ : Fin (k' + m + 1)) = ⟨k' + m, by omega⟩ from Fin.ext hsub, hend]
              · dsimp; rw [show (⟨k' + 1 + m - 1, _⟩ : Fin (k' + m + 1)) = ⟨k' + m, by omega⟩ from Fin.ext hsub, hend]
            step_valid := fun r => by
              dsimp only
              by_cases h0 : r.val = 0
              · simp only [Fin.val_succ, Fin.val_castSucc, h0, zero_add, one_ne_zero, ↓reduceDIte]
                have hst : γ'.pt ⟨0, by omega⟩ = (⟨0, by omega⟩, ⟨0, by omega⟩) := γ'.start_eq
                have hfst : (γ'.pt ⟨0, by omega⟩).1.val = 0 := congrArg (fun p => p.1.val) hst
                have hsnd : (γ'.pt ⟨0, by omega⟩).2.val = 0 := congrArg (fun p => p.2.val) hst
                left; exact ⟨by show (γ'.pt ⟨0, by omega⟩).1.val + 1 = 1; omega,
                             by show (γ'.pt ⟨0, by omega⟩).2.val = 0; omega⟩
              · have h1 : r.val + 1 ≠ 0 := by omega
                simp only [Fin.val_succ, Fin.val_castSucc, dif_neg h1, dif_neg h0]
                let r' : Fin (k' + m) := ⟨r.val - 1, by omega⟩
                have hstep := γ'.step_valid r'
                have hc1 : (⟨r.val - 1, by omega⟩ : Fin (k' + m + 1)) = r'.castSucc := Fin.ext rfl
                have hc2 : (⟨r.val + 1 - 1, by omega⟩ : Fin (k' + m + 1)) = r'.succ := Fin.ext (by simp [r']; omega)
                rw [hc1, hc2]
                rcases hstep with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
                · exact Or.inl ⟨by simp [ha1], hb1⟩
                · exact Or.inr ⟨by simp [ha1], hb1⟩ }
        let t : Fin (k' + 1 + m + 1) → ℝ := fun r =>
          if hr : r.val = 0 then a ⟨0, by omega⟩ else s * t' ⟨r.val - 1, by omega⟩
        have ht_sum : ∑ r : Fin (k' + 1 + m + 1), t r = 1 := by
          let e : Fin (k' + 1 + m + 1) ≃ Fin ((k' + m + 1) + 1) := finCongr (by omega)
          rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
          have h0 : t (e.symm 0) = a ⟨0, by omega⟩ := by simp [t, e]
          have htail : ∑ r : Fin (k' + m + 1), t (e.symm r.succ) = s := by
            have : ∀ r : Fin (k' + m + 1), t (e.symm r.succ) = s * t' r := fun r => by
              simp [t, e]
            simp_rw [this, ← Finset.mul_sum, ht'_sum, mul_one]
          rw [h0, htail]
          change a ⟨0, by omega⟩ + (1 - a ⟨0, by omega⟩) = 1
          ring
        refine ⟨γ, t, fun r => by dsimp [t]; split_ifs; exact ha _; exact mul_nonneg hrem_pos.le (ht'_nn _),
          ht_sum, ?_, ?_⟩
        · intro i
          let e : Fin (k' + 1 + m + 1) ≃ Fin ((k' + m + 1) + 1) := finCongr (by omega)
          rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
          refine Fin.cases ?_ ?_ i
          · have htail0 : ∑ r : Fin (k' + m + 1), (if (γ.pt (e.symm r.succ)).1 = 0 then t (e.symm r.succ) else 0) = 0 :=
              Finset.sum_eq_zero fun r _ => by
                rw [if_neg]; intro h
                have : (γ.pt (e.symm r.succ)).1.val ≠ 0 := by simp [γ, e]
                exact this (congrArg Fin.val h)
            rw [htail0, add_zero]; simp [γ, t, e]
          · intro i'
            have h0z : (if (γ.pt (e.symm 0)).1 = i'.succ then t (e.symm 0) else 0) = 0 := by
              rw [if_neg]; intro h
              have : (γ.pt (e.symm 0)).1.val = 0 := by simp [γ, e]
              have hne : i'.succ.val ≠ 0 := Fin.succ_ne_zero i' |> fun hn heq => hn (Fin.ext heq)
              exact hne (by rw [← congrArg Fin.val h, this])
            rw [h0z, zero_add]
            have htail : ∑ r : Fin (k' + m + 1), (if (γ.pt (e.symm r.succ)).1 = i'.succ then t (e.symm r.succ) else 0) =
                s * ∑ r : Fin (k' + m + 1), (if (γ'.pt r).1 = i' then t' r else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              have hpt : (γ.pt (e.symm r.succ)).1 = (γ'.pt r).1.succ := by simp [γ, e]
              have ht' : t (e.symm r.succ) = s * t' r := by simp [t, e]
              rw [hpt, ht']
              by_cases h : (γ'.pt r).1 = i'
              · rw [if_pos (congrArg Fin.succ h), if_pos h]
              · rw [if_neg (fun hs => h (Fin.succ_injective _ hs)), if_neg h, mul_zero]
            rw [htail, hma' i']; dsimp [a']
            exact mul_div_cancel₀ _ hrem_pos.ne'
        · intro j
          let e : Fin (k' + 1 + m + 1) ≃ Fin ((k' + m + 1) + 1) := finCongr (by omega)
          rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
          have htail : ∑ r : Fin (k' + m + 1), (if (γ.pt (e.symm r.succ)).2 = j then t (e.symm r.succ) else 0) =
              s * ∑ r : Fin (k' + m + 1), (if (γ'.pt r).2 = j then t' r else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hpt : (γ.pt (e.symm r.succ)).2 = (γ'.pt r).2 := by simp [γ, e]
            have ht' : t (e.symm r.succ) = s * t' r := by simp [t, e]
            rw [hpt, ht']
            split_ifs <;> ring
          rw [htail, hmb' j]; dsimp [b']
          rw [mul_div_cancel₀ _ hrem_pos.ne']
          have h0pt : (γ.pt (e.symm 0)).2 = ⟨0, by omega⟩ := by simp [γ, e]
          have h0t : t (e.symm 0) = a ⟨0, by omega⟩ := by simp [t, e]
          rw [h0pt, h0t]
          by_cases hj : j.val = 0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj
            rw [if_pos hj, if_pos hjeq.symm]
            exact add_sub_cancel (a ⟨0, by omega⟩) (b j)
          · rw [if_neg hj, if_neg (fun h => hj (congrArg Fin.val h).symm), zero_add]
  have main : ∀ (n k m : ℕ), k + m = n →
      ∀ (a : Fin (k + 1) → ℝ) (b : Fin (m + 1) → ℝ),
        (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
        (∑ i : Fin (k + 1), a i = 1) → (∑ j : Fin (m + 1), b j = 1) →
        ∃ (γ : LatticePath k m) (t : Fin (k + m + 1) → ℝ),
          (∀ r, 0 ≤ t r) ∧
          (∑ r : Fin (k + m + 1), t r = 1) ∧
          (∀ i : Fin (k + 1), ∑ r : Fin (k + m + 1), (if (γ.pt r).1 = i then t r else 0) = a i) ∧
          (∀ j : Fin (m + 1), ∑ r : Fin (k + m + 1), (if (γ.pt r).2 = j then t r else 0) = b j) := by
    intro n
    induction n with
    | zero =>
      intro k m hn a b ha hb has hbs
      have hk : k = 0 := by omega
      have hm : m = 0 := by omega
      subst hk; subst hm
      let γ : LatticePath 0 0 :=
        { pt := fun _ => (0, 0)
          start_eq := rfl
          end_eq := rfl
          step_valid := fun r => Fin.elim0 r }
      refine ⟨γ, fun _ => 1, fun _ => zero_le_one, by simp, ?_, ?_⟩
      · intro i; fin_cases i; simpa [γ] using has.symm
      · intro j; fin_cases j; simpa [γ] using hbs.symm
    | succ n ih =>
      intro k m hn a b ha hb has hbs
      by_cases hcmp : a ⟨0, by omega⟩ ≤ b ⟨0, by omega⟩
      · exact step_le n ih k m hn a b ha hb has hbs hcmp
      · have hcmp' : b ⟨0, by omega⟩ ≤ a ⟨0, by omega⟩ := le_of_not_ge hcmp
        obtain ⟨γ, t, ht_nn, ht_sum, hma, hmb⟩ :=
          step_le n ih m k (by omega) b a hb ha hbs has hcmp'
        let e : Fin (k + m + 1) ≃ Fin (m + k + 1) := finCongr (by omega)
        refine ⟨γ.swap, fun r => t (e r), fun r => ht_nn _, ?_, ?_, ?_⟩
        · exact (Equiv.sum_comp e t).trans ht_sum
        · intro i
          calc ∑ r : Fin (k + m + 1), (if (γ.swap.pt r).1 = i then t (e r) else 0)
              = ∑ r : Fin (k + m + 1), (if (γ.pt (e r)).2 = i then t (e r) else 0) := by
                refine Finset.sum_congr rfl fun r _ => rfl
            _ = ∑ r' : Fin (m + k + 1), (if (γ.pt r').2 = i then t r' else 0) :=
                Equiv.sum_comp e (fun r' => if (γ.pt r').2 = i then t r' else 0)
            _ = a i := hmb i
        · intro j
          calc ∑ r : Fin (k + m + 1), (if (γ.swap.pt r).2 = j then t (e r) else 0)
              = ∑ r : Fin (k + m + 1), (if (γ.pt (e r)).1 = j then t (e r) else 0) := by
                refine Finset.sum_congr rfl fun r _ => rfl
            _ = ∑ r' : Fin (m + k + 1), (if (γ.pt r').1 = j then t r' else 0) :=
                Equiv.sum_comp e (fun r' => if (γ.pt r').1 = j then t r' else 0)
            _ = b j := hma j
  intro k m
  exact main (k + m) k m rfl
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
def LatticePath.IsAdmissible {k m : ℕ} (γ : LatticePath k m) (lam : Fin (k + 1) → ℝ) : Prop :=
  ∀ r : Fin (k + m),
    (γ.pt r.succ).2.val = (γ.pt r.castSucc).2.val + 1 →
    0 < lam (γ.pt r.castSucc).1
set_option maxHeartbeats 5000000 in
lemma LatticePath.isAdmissible_of_pos {k m : ℕ} (γ : LatticePath k m)
    {lam : Fin (k + 1) → ℝ} (hpos : ∀ i, 0 < lam i) : γ.IsAdmissible lam :=
  fun _ _ => hpos _
set_option maxHeartbeats 5000000 in
lemma staircase_cayley_cover_pos {k m : ℕ}
    (lam : Fin (k + 1) → ℝ) (hlam : ∀ i, 0 < lam i)
    (a : Fin (k + 1) → ℝ) (b : Fin (m + 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (has : ∑ i : Fin (k + 1), a i = 1) (hbs : ∑ j : Fin (m + 1), b j = 1) :
    ∃ (γ : LatticePath k m) (t : Fin (k + m + 1) → ℝ),
      (∀ r, 0 ≤ t r) ∧
      (∑ r : Fin (k + m + 1), t r = 1) ∧
      (∀ i : Fin (k + 1), ∑ r : Fin (k + m + 1), (if (γ.pt r).1 = i then t r else 0) = a i) ∧
      (∀ j : Fin (m + 1),
        ∑ r : Fin (k + m + 1), (if (γ.pt r).2 = j then t r * lam (γ.pt r).1 else 0) =
        (∑ i : Fin (k + 1), a i * lam i) * b j) := by
  let δ : ℝ := ∑ i : Fin (k + 1), a i * lam i
  have hδ_pos : 0 < δ := by
    have hne : ∃ i : Fin (k + 1), 0 < a i := by
      by_contra h
      push Not at h
      have h0 : ∑ i : Fin (k + 1), a i = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (h i) (ha i)
      linarith [has]
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.sum_pos' (fun i _ => mul_nonneg (ha i) (hlam i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hlam i₀)⟩
  let a' : Fin (k + 1) → ℝ := fun i => a i * lam i / δ
  have ha'_nn : ∀ i, 0 ≤ a' i := fun i => div_nonneg (mul_nonneg (ha i) (hlam i).le) hδ_pos.le
  have ha'_sum : ∑ i : Fin (k + 1), a' i = 1 := by
    dsimp [a']; rw [← Finset.sum_div]; exact div_self hδ_pos.ne'
  obtain ⟨γ, s, hs_nn, hs_sum, hma, hmb⟩ :=
    staircase_cover_weights k m a' b ha'_nn hb ha'_sum hbs
  let t : Fin (k + m + 1) → ℝ := fun r => δ * s r / lam (γ.pt r).1
  refine ⟨γ, t, fun r => div_nonneg (mul_nonneg hδ_pos.le (hs_nn r)) (hlam _).le, ?_, ?_, ?_⟩
  ·
    have hma_unscaled : ∀ i : Fin (k + 1),
        ∑ r : Fin (k + m + 1), (if (γ.pt r).1 = i then t r else 0) = a i := by
      intro i
      have hli : lam i ≠ 0 := (hlam i).ne'
      calc ∑ r, (if (γ.pt r).1 = i then t r else 0)
          = ∑ r, (δ / lam i) * (if (γ.pt r).1 = i then s r else 0) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              split_ifs with h
              · dsimp [t]; rw [h]; ring
              · ring
        _ = (δ / lam i) * ∑ r, (if (γ.pt r).1 = i then s r else 0) := by rw [← Finset.mul_sum]
        _ = (δ / lam i) * a' i := by rw [hma i]
        _ = a i := by dsimp [a']; field_simp [hδ_pos.ne', hli]
    calc ∑ r : Fin (k + m + 1), t r
        = ∑ r, ∑ i : Fin (k + 1), (if (γ.pt r).1 = i then t r else 0) := by
            refine Finset.sum_congr rfl fun r _ => by simp
      _ = ∑ i : Fin (k + 1), ∑ r, (if (γ.pt r).1 = i then t r else 0) := Finset.sum_comm
      _ = ∑ i : Fin (k + 1), a i := Finset.sum_congr rfl fun i _ => hma_unscaled i
      _ = 1 := has
  · intro i
    have hli : lam i ≠ 0 := (hlam i).ne'
    calc ∑ r, (if (γ.pt r).1 = i then t r else 0)
        = ∑ r, (δ / lam i) * (if (γ.pt r).1 = i then s r else 0) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            split_ifs with h
            · dsimp [t]; rw [h]; ring
            · ring
      _ = (δ / lam i) * ∑ r, (if (γ.pt r).1 = i then s r else 0) := by rw [← Finset.mul_sum]
      _ = (δ / lam i) * a' i := by rw [hma i]
      _ = a i := by dsimp [a']; field_simp [hδ_pos.ne', hli]
  · intro j
    calc ∑ r, (if (γ.pt r).2 = j then t r * lam (γ.pt r).1 else 0)
        = δ * ∑ r, (if (γ.pt r).2 = j then s r else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            split_ifs
            · dsimp [t]; rw [div_mul_cancel₀ _ (hlam _).ne']
            · ring
      _ = δ * b j := by rw [hmb j]
set_option maxHeartbeats 5000000 in
lemma staircase_cayley_cover_nonneg {k m : ℕ}
    (lam : Fin (k + 1) → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (a : Fin (k + 1) → ℝ) (b : Fin (m + 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (has : ∑ i : Fin (k + 1), a i = 1) (hbs : ∑ j : Fin (m + 1), b j = 1) :
    ∃ (γ : LatticePath k m) (t : Fin (k + m + 1) → ℝ),
      (∀ r, 0 ≤ t r) ∧
      (∑ r : Fin (k + m + 1), t r = 1) ∧
      (∀ i : Fin (k + 1), ∑ r : Fin (k + m + 1), (if (γ.pt r).1 = i then t r else 0) = a i) ∧
      (∀ j : Fin (m + 1),
        ∑ r : Fin (k + m + 1), (if (γ.pt r).2 = j then t r * lam (γ.pt r).1 else 0) =
        (∑ i : Fin (k + 1), a i * lam i) * b j) := by
  let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n => inv_pos.mpr (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let seq := fun n =>
    staircase_cayley_cover_pos (fun i => lam i + ε n)
      (fun i => add_pos_of_nonneg_of_pos (hlam i) (hε_pos n))
      a b ha hb has hbs
  let γ_seq : ℕ → LatticePath k m := fun n => (seq n).choose
  let t_seq : ℕ → Fin (k + m + 1) → ℝ := fun n => (seq n).choose_spec.choose
  have : Finite (LatticePath k m) :=
    Finite.of_injective (fun γ : LatticePath k m => γ.pt) (fun γ₁ γ₂ h => by cases γ₁; cases γ₂; simpa using h)
  obtain ⟨γ, hγ_freq⟩ := Finite.exists_infinite_fiber γ_seq
  have hγ_inf : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, γ_seq (φ n) = γ := by
    have hinf : (γ_seq ⁻¹' {γ}).Infinite := Set.infinite_coe_iff.mp hγ_freq
    have hnext : ∀ N : ℕ, ∃ m : ℕ, N < m ∧ γ_seq m = γ := fun N => by
      obtain ⟨m, hm, hgt⟩ := hinf.exists_gt N
      exact ⟨m, hgt, hm⟩
    let φ : ℕ → ℕ := Nat.rec
      (hinf.nonempty.some)
      (fun _ prev => (hnext prev).choose)
    refine ⟨φ, strictMono_nat_of_lt_succ fun n => (hnext (φ n)).choose_spec.1, fun n => ?_⟩
    cases n with
    | zero => exact hinf.nonempty.some_mem
    | succ k => exact (hnext (φ k)).choose_spec.2
  obtain ⟨φ, hφ_mono, hφ_eq⟩ := hγ_inf
  have ht_mem : ∀ n, t_seq (φ n) ∈ Set.pi Set.univ (fun _ : Fin (k + m + 1) => Set.Icc (0 : ℝ) 1) := by
    intro n r _
    have hspec := (seq (φ n)).choose_spec.choose_spec
    exact ⟨hspec.1 r, (Finset.single_le_sum (fun s _ => hspec.1 s) (Finset.mem_univ r)).trans_eq hspec.2.1⟩
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin (k + m + 1) => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨t, ht_in, ψ, hψ_mono, ht_lim⟩ := hcomp.tendsto_subseq ht_mem
  have hcoord_lim : ∀ r : Fin (k + m + 1), Tendsto (fun n => t_seq (φ (ψ n)) r) atTop (𝓝 (t r)) :=
    fun r => (continuous_apply r).continuousAt.tendsto.comp ht_lim
  refine ⟨γ, t, fun r => (ht_in r (Set.mem_univ r)).1, ?_, ?_, ?_⟩
  · have hsum_lim : Tendsto (fun n => ∑ r : Fin (k + m + 1), t_seq (φ (ψ n)) r) atTop (𝓝 (∑ r, t r)) :=
      tendsto_finsetSum _ fun r _ => hcoord_lim r
    have hconst : ∀ n, ∑ r : Fin (k + m + 1), t_seq (φ (ψ n)) r = 1 :=
      fun n => (seq (φ (ψ n))).choose_spec.choose_spec.2.1
    exact tendsto_nhds_unique hsum_lim (by simp [hconst])
  · intro i
    have hsum_lim : Tendsto (fun n => ∑ r : Fin (k + m + 1), (if (γ.pt r).1 = i then t_seq (φ (ψ n)) r else 0))
        atTop (𝓝 (∑ r, (if (γ.pt r).1 = i then t r else 0))) :=
      tendsto_finsetSum _ fun r _ => by
        split_ifs
        · exact hcoord_lim r
        · exact tendsto_const_nhds
    have hconst : ∀ n, ∑ r : Fin (k + m + 1), (if (γ.pt r).1 = i then t_seq (φ (ψ n)) r else 0) = a i := fun n => by
      have := (seq (φ (ψ n))).choose_spec.choose_spec.2.2.1 i
      change ∑ r, (if ((γ_seq (φ (ψ n))).pt r).1 = i then t_seq (φ (ψ n)) r else 0) = a i at this
      rwa [hφ_eq (ψ n)] at this
    exact tendsto_nhds_unique hsum_lim (by simp [hconst])
  · intro j
    have hε_sub : Tendsto (fun n => ε (φ (ψ n))) atTop (𝓝 0) :=
      hε_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have hlhs_lim : Tendsto (fun n => ∑ r : Fin (k + m + 1),
          (if (γ.pt r).2 = j then t_seq (φ (ψ n)) r * (lam (γ.pt r).1 + ε (φ (ψ n))) else 0))
        atTop (𝓝 (∑ r, (if (γ.pt r).2 = j then t r * lam (γ.pt r).1 else 0))) :=
      tendsto_finsetSum _ fun r _ => by
        split_ifs
        · have hlam_lim : Tendsto (fun n => lam (γ.pt r).1 + ε (φ (ψ n))) atTop (𝓝 (lam (γ.pt r).1 + 0)) :=
            tendsto_const_nhds.add hε_sub
          simpa using (hcoord_lim r).mul hlam_lim
        · exact tendsto_const_nhds
    have hrhs_lim : Tendsto (fun n => (∑ i : Fin (k + 1), a i * (lam i + ε (φ (ψ n)))) * b j)
        atTop (𝓝 ((∑ i : Fin (k + 1), a i * lam i) * b j)) := by
      have h1 : Tendsto (fun n => ∑ i : Fin (k + 1), a i * (lam i + ε (φ (ψ n))))
          atTop (𝓝 (∑ i : Fin (k + 1), a i * (lam i + 0))) :=
        tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (tendsto_const_nhds.add hε_sub)
      simpa using h1.mul tendsto_const_nhds
    have heq_n : ∀ n, ∑ r : Fin (k + m + 1),
          (if (γ.pt r).2 = j then t_seq (φ (ψ n)) r * (lam (γ.pt r).1 + ε (φ (ψ n))) else 0) =
        (∑ i : Fin (k + 1), a i * (lam i + ε (φ (ψ n)))) * b j := fun n => by
      have := (seq (φ (ψ n))).choose_spec.choose_spec.2.2.2 j
      change ∑ r, (if ((γ_seq (φ (ψ n))).pt r).2 = j then
        t_seq (φ (ψ n)) r * (lam ((γ_seq (φ (ψ n))).pt r).1 + ε (φ (ψ n))) else 0) = _ at this
      rwa [hφ_eq (ψ n)] at this
    exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun n => (heq_n n).symm)
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter
open scoped RealInnerProductSpace Topology
set_option maxHeartbeats 5000000 in
lemma exists_gram_solution_tendsto_fintype
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] {u : ℕ → ι → V} {u₀ : ι → V}
    {y : ℕ → V} {y₀ : V} {α₀ : ι → ℝ}
    (hli : LinearIndependent ℝ u₀)
    (hu : ∀ q : ι, Tendsto (fun j => u j q) atTop (𝓝 (u₀ q)))
    (hy : Tendsto y atTop (𝓝 y₀))
    (hα₀ : ∀ p : ι, ⟪(∑ q : ι, α₀ q • u₀ q) - y₀, u₀ p⟫ = 0) :
    ∃ α : ℕ → ι → ℝ,
      Tendsto α atTop (𝓝 α₀) ∧
      ∀ᶠ j in atTop, ∀ p : ι, ⟪(∑ q : ι, α j q • u j q) - y j, u j p⟫ = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hli' : LinearIndependent ℝ (u₀ ∘ e.symm) :=
    hli.comp e.symm e.symm.injective
  have hu' : ∀ q : Fin (Fintype.card ι), Tendsto (fun j => u j (e.symm q)) atTop (𝓝 (u₀ (e.symm q))) :=
    fun q => hu (e.symm q)
  have hα₀' : ∀ p : Fin (Fintype.card ι),
      ⟪(∑ q : Fin (Fintype.card ι), α₀ (e.symm q) • u₀ (e.symm q)) - y₀, u₀ (e.symm p)⟫ = 0 := by
    intro p
    rw [Equiv.sum_comp e.symm (fun q => α₀ q • u₀ q)]
    exact hα₀ (e.symm p)
  obtain ⟨α', htend', hev'⟩ := exists_gram_solution_tendsto hli' hu' hy hα₀'
  refine ⟨fun j q => α' j (e q), ?_, ?_⟩
  · rw [tendsto_pi_nhds]
    intro q
    simpa [Equiv.symm_apply_apply] using (tendsto_pi_nhds.mp htend') (e q)
  · refine hev'.mono fun j hj p => ?_
    have hsum : ∑ q : ι, α' j (e q) • u j q = ∑ r : Fin (Fintype.card ι), α' j r • u j (e.symm r) :=
      (Equiv.sum_comp e.symm (fun q => α' j (e q) • u j q)).symm.trans (by simp)
    rw [hsum]
    simpa [Equiv.symm_apply_apply] using hj (e p)
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
def HasRelOrthoDissection {d m : ℕ} (S : Set (E d)) : Prop :=
  ∃ (k : ℕ) (w : Fin k → Fin (m + 1) → E d),
    (∀ i, IsOrthoschemeIn m (convexHull ℝ (Set.range (w i)))) ∧
    (∀ i, AffineIndependent ℝ (w i)) ∧
    (⋃ i, convexHull ℝ (Set.range (w i))) = S ∧
    ∀ i j, i ≠ j →
      Disjoint (intrinsicInterior ℝ (convexHull ℝ (Set.range (w i))))
               (intrinsicInterior ℝ (convexHull ℝ (Set.range (w j))))
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma intrinsicInterior_subset_of_affineSpan_eq {d : ℕ} {S T : Set (E d)}
    (hsub : S ⊆ T) (hspan : affineSpan ℝ S = affineSpan ℝ T) :
    intrinsicInterior ℝ S ⊆ intrinsicInterior ℝ T := by
  intro x hx
  rw [mem_intrinsicInterior] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨U, hUsub, hUopen, hyU⟩ := mem_interior.mp hy
  rw [isOpen_induced_iff] at hUopen
  obtain ⟨V, hVopen, hVeq⟩ := hUopen
  refine ⟨⟨y.val, hspan ▸ y.property⟩, mem_interior.mpr ?_, rfl⟩
  refine ⟨Subtype.val ⁻¹' V, ?_, hVopen.preimage continuous_subtype_val, ?_⟩
  · intro z hz
    have hzS : (⟨z.val, hspan.symm ▸ z.property⟩ : affineSpan ℝ S) ∈ U := by
      rw [← hVeq]; exact hz
    exact hsub (hUsub hzS)
  · have : y ∈ Subtype.val ⁻¹' V := by rwa [hVeq]
    exact this
set_option maxHeartbeats 5000000 in
lemma mem_convexHull_range_iff_weights {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V) {x : V} :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : Fin (n + 1) → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∑ i : Fin (n + 1), w i = 1) ∧ ∑ i : Fin (n + 1), w i • v i = x := by
  constructor
  · intro hx
    obtain ⟨ι, _hfin, c, z, hc_nn, hc_sum, hz_mem, rfl⟩ := (mem_convexHull_iff_exists_fintype).mp hx
    let idx : ι → Fin (n + 1) := fun j => (hz_mem j).choose
    have hidx : ∀ j, v (idx j) = z j := fun j => (hz_mem j).choose_spec
    let w : Fin (n + 1) → ℝ := fun i => ∑ j : ι, if idx j = i then c j else 0
    refine ⟨w, fun i => Finset.sum_nonneg fun j _ => by split_ifs; exact hc_nn j; exact le_rfl, ?_, ?_⟩
    · dsimp only [w]; rw [Finset.sum_comm]
      calc ∑ j : ι, ∑ i : Fin (n + 1), (if idx j = i then c j else 0)
          = ∑ j : ι, c j := Finset.sum_congr rfl fun j _ => by simp
        _ = 1 := hc_sum
    · dsimp only [w]
      calc ∑ i : Fin (n + 1), (∑ j : ι, if idx j = i then c j else 0) • v i
          = ∑ i : Fin (n + 1), ∑ j : ι, (if idx j = i then c j else 0) • v i :=
              Finset.sum_congr rfl fun i _ => Finset.sum_smul
        _ = ∑ j : ι, ∑ i : Fin (n + 1), (if idx j = i then c j else 0) • v i := Finset.sum_comm
        _ = ∑ j : ι, c j • v (idx j) := Finset.sum_congr rfl fun j _ => by simp [ite_smul]
        _ = ∑ j : ι, c j • z j := Finset.sum_congr rfl fun j _ => by rw [hidx j]
  · rintro ⟨w, hw_nn, hw_sum, rfl⟩
    have := Finset.centerMass_mem_convexHull (Finset.univ : Finset (Fin (n + 1))) (w := w) (z := v)
      (fun i _ => hw_nn i) (by rw [hw_sum]; exact zero_lt_one)
      (fun i _ => Set.mem_range_self i)
    simpa [Finset.centerMass, hw_sum] using this
set_option maxHeartbeats 5000000 in
lemma mem_intrinsicInterior_simplex_pos {d m : ℕ} {w : Fin (m + 1) → E d}
    (hw : AffineIndependent ℝ w) {x : E d}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range w))) :
    ∃ α : Fin (m + 1) → ℝ,
      (∀ i, 0 < α i) ∧ (∑ i : Fin (m + 1), α i = 1) ∧ ∑ i : Fin (m + 1), α i • w i = x := by
  have hx_hull : x ∈ convexHull ℝ (Set.range w) := intrinsicInterior_subset hx
  obtain ⟨α, hα_nn, hα_sum, hα_eq⟩ := (mem_convexHull_range_iff_weights w).mp hx_hull
  refine ⟨α, ?_, hα_sum, hα_eq⟩
  intro i₀
  by_contra hnotpos
  have hα0 : α i₀ = 0 := le_antisymm (le_of_not_gt hnotpos) (hα_nn i₀)
  rw [mem_intrinsicInterior] at hx
  obtain ⟨y, hy_int, hy_eq⟩ := hx
  obtain ⟨U, hUsub, hUopen, hyU⟩ := mem_interior.mp hy_int
  have hwy : w i₀ ∈ affineSpan ℝ (convexHull ℝ (Set.range w)) :=
    subset_affineSpan ℝ _ (subset_convexHull ℝ _ (Set.mem_range_self i₀))
  let γ : ℝ → affineSpan ℝ (convexHull ℝ (Set.range w)) := fun t =>
    ⟨(1 + t) • x - t • w i₀, by
      have h1 : x = y.val := hy_eq.symm
      rw [h1]
      have hlin : (1 + t) • y.val - t • w i₀ = t • (y.val - w i₀) + y.val := by module
      rw [hlin]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ t (AffineSubspace.vsub_mem_direction y.property hwy)) y.property⟩
  have hγ_cont : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  have hγ0 : γ 0 = y := by ext; simp [γ, hy_eq]
  have hmem_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγ_cont.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hUopen.mem_nhds hyU)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hmem_nhds
  let t := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp [t]; linarith
  have hγt_mem : (γ t).val ∈ convexHull ℝ (Set.range w) := hUsub (hδ ht_dist)
  obtain ⟨β, hβ_nn, hβ_sum, hβ_eq⟩ := (mem_convexHull_range_iff_weights w).mp hγt_mem
  let c : Fin (m + 1) → ℝ := fun i => β i - ((1 + t) * α i - if i = i₀ then t else 0)
  have hc_sum : ∑ i : Fin (m + 1), c i = 0 := by
    dsimp only [c]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hβ_sum, hα_sum]
    simp
  have hc_vec : ∑ i : Fin (m + 1), c i • w i = 0 := by
    dsimp only [c]
    simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hβ_eq, hα_eq]
    dsimp [γ]; exact sub_self _
  have hc_zero : ∀ i : Fin (m + 1), c i = 0 := fun i =>
    (affineIndependent_iff.mp hw) Finset.univ c hc_sum
      (by simpa [Finset.weightedVSubOfPoint_apply, hc_sum] using hc_vec) i (Finset.mem_univ i)
  have hβi₀ : β i₀ = -t := by
    have := hc_zero i₀; dsimp only [c] at this
    rw [hα0] at this; simp at this; linarith
  linarith [hβ_nn i₀]
set_option maxHeartbeats 5000000 in
lemma hasRelOrthoDissection_of_cover_disjoint {d m ι : ℕ} {S : Set (E d)}
    (P : Fin ι → Set (E d))
    (hdim : ∀ a, Module.finrank ℝ (affineSpan ℝ (P a)).direction = m)
    (hcov : ⋃ a, P a = S)
    (hdisj : ∀ a b, a ≠ b → Disjoint (intrinsicInterior ℝ (P a)) (intrinsicInterior ℝ (P b)))
    (hdis : ∀ a, HasRelOrthoDissection (m := m) (P a)) :
    HasRelOrthoDissection (m := m) S := by
  choose k T hT_ortho hT_aff hT_cov hT_disj using hdis
  let idx := Σ a : Fin ι, Fin (k a)
  let e : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
  have hspan_eq : ∀ a b, affineSpan ℝ (convexHull ℝ (Set.range (T a b))) = affineSpan ℝ (P a) := by
    intro a b
    have hsub : convexHull ℝ (Set.range (T a b)) ⊆ P a := by
      rw [← hT_cov a]
      exact Set.subset_iUnion (fun i => convexHull ℝ (Set.range (T a i))) b
    have hle := affineSpan_mono ℝ hsub
    have hfin₁ : Module.finrank ℝ (affineSpan ℝ (convexHull ℝ (Set.range (T a b)))).direction = m := by
      rw [affineSpan_convexHull, direction_affineSpan]
      have hcard := (hT_aff a b).finrank_vectorSpan (Fintype.card_fin (m + 1))
      simpa using hcard
    have hdir_le : (affineSpan ℝ (convexHull ℝ (Set.range (T a b)))).direction ≤
        (affineSpan ℝ (P a)).direction :=
      AffineSubspace.direction_le hle
    have hdir_eq : (affineSpan ℝ (convexHull ℝ (Set.range (T a b)))).direction =
        (affineSpan ℝ (P a)).direction :=
      Submodule.eq_of_le_of_finrank_eq hdir_le (by rw [hfin₁, hdim a])
    have hne_T : (convexHull ℝ (Set.range (T a b))).Nonempty :=
      ⟨T a b 0, subset_convexHull ℝ _ (Set.mem_range_self 0)⟩
    obtain ⟨x₀, hx₀⟩ := hne_T
    exact AffineSubspace.ext_of_direction_eq hdir_eq
      ⟨x₀, subset_affineSpan ℝ _ hx₀, subset_affineSpan ℝ _ (hsub hx₀)⟩
  refine ⟨Fintype.card idx, fun j => T (e j).1 (e j).2,
    fun j => hT_ortho _ _, fun j => hT_aff _ _, ?_, ?_⟩
  · ext x; constructor
    · rintro ⟨_, ⟨j, rfl⟩, hx⟩
      rw [← hcov]
      exact Set.mem_iUnion.mpr ⟨(e j).1, hT_cov _ ▸ Set.mem_iUnion.mpr ⟨(e j).2, hx⟩⟩
    · intro hx
      rw [← hcov] at hx
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
      rw [← hT_cov a] at ha
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp ha
      refine Set.mem_iUnion.mpr ⟨e.symm ⟨a, b⟩, ?_⟩
      change x ∈ convexHull ℝ (Set.range (T (e (e.symm ⟨a, b⟩)).1 (e (e.symm ⟨a, b⟩)).2))
      rw [e.apply_symm_apply]; exact hb
  · intro j₁ j₂ hne
    have hne' : e j₁ ≠ e j₂ := fun h => hne (e.injective h)
    by_cases ha : (e j₁).1 = (e j₂).1
    · rcases he₁ : e j₁ with ⟨a₁, b₁⟩
      rcases he₂ : e j₂ with ⟨a₂, b₂⟩
      rw [he₁, he₂] at ha hne'
      dsimp at ha; subst ha
      have hb : b₁ ≠ b₂ := fun h => hne' (by subst h; rfl)
      change Disjoint
        (intrinsicInterior ℝ (convexHull ℝ (Set.range (T (e j₁).1 (e j₁).2))))
        (intrinsicInterior ℝ (convexHull ℝ (Set.range (T (e j₂).1 (e j₂).2))))
      rw [he₁, he₂]
      exact hT_disj a₁ b₁ b₂ hb
    · have hsub₁ : convexHull ℝ (Set.range (T (e j₁).1 (e j₁).2)) ⊆ P (e j₁).1 := by
        rw [← hT_cov (e j₁).1]
        exact Set.subset_iUnion (fun i => convexHull ℝ (Set.range (T (e j₁).1 i))) (e j₁).2
      have hsub₂ : convexHull ℝ (Set.range (T (e j₂).1 (e j₂).2)) ⊆ P (e j₂).1 := by
        rw [← hT_cov (e j₂).1]
        exact Set.subset_iUnion (fun i => convexHull ℝ (Set.range (T (e j₂).1 i))) (e j₂).2
      exact (hdisj _ _ ha).mono
        (intrinsicInterior_subset_of_affineSpan_eq hsub₁ (hspan_eq _ _))
        (intrinsicInterior_subset_of_affineSpan_eq hsub₂ (hspan_eq _ _))
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
def cayleyPt {d k m : ℕ}
    (v : Fin (k + 1) → E d) (w : Fin (m + 1) → E d)
    (f : Fin (k + 1) → E d) (lam : Fin (k + 1) → ℝ)
    (p : Fin (k + 1) × Fin (m + 1)) : E d :=
  v p.1 + f p.1 + lam p.1 • w p.2
def cayleySolid {d k m : ℕ}
    (v : Fin (k + 1) → E d) (w : Fin (m + 1) → E d)
    (f : Fin (k + 1) → E d) (lam : Fin (k + 1) → ℝ) : Set (E d) :=
  {x | ∃ (a : Fin (k + 1) → ℝ) (b : Fin (m + 1) → ℝ),
    (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧
    (∑ i : Fin (k + 1), a i = 1) ∧ (∑ j : Fin (m + 1), b j = 1) ∧
    x = (∑ i : Fin (k + 1), a i • (v i + f i)) +
        (∑ i : Fin (k + 1), a i * lam i) • (∑ j : Fin (m + 1), b j • w j)}
set_option maxHeartbeats 5000000 in
lemma sum_staircase_eq {d k m : ℕ}
    (v : Fin (k + 1) → E d) (w : Fin (m + 1) → E d)
    (f : Fin (k + 1) → E d) (lam : Fin (k + 1) → ℝ)
    (γ : LatticePath k m) (t : Fin (k + m + 1) → ℝ) :
    ∑ r : Fin (k + m + 1), t r • cayleyPt v w f lam (γ.pt r) =
      (∑ i : Fin (k + 1), (∑ r : Fin (k + m + 1), if (γ.pt r).1 = i then t r else 0) • (v i + f i)) +
      (∑ j : Fin (m + 1), (∑ r : Fin (k + m + 1), if (γ.pt r).2 = j then t r * lam (γ.pt r).1 else 0) • w j) := by
  simp_rw [cayleyPt]
  have hsplit : ∀ r : Fin (k + m + 1),
      t r • (v (γ.pt r).1 + f (γ.pt r).1 + lam (γ.pt r).1 • w (γ.pt r).2) =
      t r • (v (γ.pt r).1 + f (γ.pt r).1) + (t r * lam (γ.pt r).1) • w (γ.pt r).2 := by
    intro r; rw [smul_add, smul_smul]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · calc ∑ r : Fin (k + m + 1), t r • (v (γ.pt r).1 + f (γ.pt r).1)
        = ∑ r : Fin (k + m + 1), ∑ i : Fin (k + 1), (if (γ.pt r).1 = i then t r else 0) • (v i + f i) :=
            Finset.sum_congr rfl fun r _ => by
              simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      _ = ∑ i : Fin (k + 1), ∑ r : Fin (k + m + 1), (if (γ.pt r).1 = i then t r else 0) • (v i + f i) :=
            Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => (Finset.sum_smul).symm
  · calc ∑ r : Fin (k + m + 1), (t r * lam (γ.pt r).1) • w (γ.pt r).2
        = ∑ r : Fin (k + m + 1), ∑ j : Fin (m + 1), (if (γ.pt r).2 = j then t r * lam (γ.pt r).1 else 0) • w j :=
            Finset.sum_congr rfl fun r _ => by simp [ite_smul]
      _ = ∑ j : Fin (m + 1), ∑ r : Fin (k + m + 1), (if (γ.pt r).2 = j then t r * lam (γ.pt r).1 else 0) • w j :=
            Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => (Finset.sum_smul).symm
set_option maxHeartbeats 5000000 in
lemma lem_stairs_cover {d k m : ℕ}
    (v : Fin (k + 1) → E d) (w : Fin (m + 1) → E d)
    (f : Fin (k + 1) → E d) (lam : Fin (k + 1) → ℝ)
    (hlam : ∀ i, 0 ≤ lam i)
    {x : E d} (hx : x ∈ cayleySolid v w f lam) :
    ∃ γ : LatticePath k m,
      x ∈ convexHull ℝ (Set.range (fun r => cayleyPt v w f lam (γ.pt r))) := by
  obtain ⟨a, b, ha, hb, has, hbs, rfl⟩ := hx
  obtain ⟨γ, t, ht_nn, ht_sum, hta, htb⟩ :=
    staircase_cayley_cover_nonneg lam hlam a b ha hb has hbs
  refine ⟨γ, (mem_convexHull_range_iff_weights _).mpr ⟨t, ht_nn, ht_sum, ?_⟩⟩
  rw [sum_staircase_eq]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [hta i]
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [htb j, smul_smul]
set_option maxHeartbeats 5000000 in
lemma staircase_simplex_affineIndependent {d k m : ℕ}
    (v : Fin (k + 1) → E d) (w : Fin (m + 1) → E d)
    (f : Fin (k + 1) → E d) (lam : Fin (k + 1) → ℝ)
    (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w)
    (hvw_orth : ∀ i₁ i₂ : Fin (k + 1), ∀ j : Fin (m + 1), ⟪v i₁ - v i₂, w j⟫ = 0)
    (hvf_orth : ∀ i₁ i₂ i₃ : Fin (k + 1), ⟪v i₁ - v i₂, f i₃⟫ = 0)
    (γ : LatticePath k m) (hadm : γ.IsAdmissible lam) :
    AffineIndependent ℝ (fun r : Fin (k + m + 1) => cayleyPt v w f lam (γ.pt r)) := by
  rw [affineIndependent_iff]
  intro s g hg0 hgsum
  let c : Fin (k + m + 1) → ℝ := fun r => if r ∈ s then g r else 0
  have hc_sum : ∑ r : Fin (k + m + 1), c r = 0 := by
    have : ∑ r : Fin (k + m + 1), c r = ∑ r ∈ s, g r := by
      dsimp [c]; simp [Finset.sum_ite_mem]
    linarith
  have hc_vec : ∑ r : Fin (k + m + 1), c r • cayleyPt v w f lam (γ.pt r) = 0 := by
    have : ∑ r : Fin (k + m + 1), c r • cayleyPt v w f lam (γ.pt r) =
        ∑ r ∈ s, g r • cayleyPt v w f lam (γ.pt r) := by
      dsimp [c]; simp [ite_smul, Finset.sum_ite_mem]
    rw [this]
    simpa [Finset.weightedVSubOfPoint_apply, hg0] using hgsum
  rw [sum_staircase_eq] at hc_vec
  let A : Fin (k + 1) → ℝ := fun i => ∑ r : Fin (k + m + 1), if (γ.pt r).1 = i then c r else 0
  let B : Fin (m + 1) → ℝ := fun j => ∑ r : Fin (k + m + 1), if (γ.pt r).2 = j then c r * lam (γ.pt r).1 else 0
  have hA_sum : ∑ i : Fin (k + 1), A i = 0 := by
    dsimp [A]; rw [Finset.sum_comm]
    calc ∑ r, ∑ i, (if (γ.pt r).1 = i then c r else 0)
        = ∑ r, c r := Finset.sum_congr rfl fun r _ => by simp
      _ = 0 := hc_sum
  have hB_sum : ∑ j : Fin (m + 1), B j = ∑ i : Fin (k + 1), A i * lam i := by
    dsimp [B, A]; rw [Finset.sum_comm]
    calc ∑ r, ∑ j, (if (γ.pt r).2 = j then c r * lam (γ.pt r).1 else 0)
        = ∑ r, c r * lam (γ.pt r).1 := Finset.sum_congr rfl fun r _ => by simp
      _ = ∑ r, ∑ i, (if (γ.pt r).1 = i then c r * lam i else 0) :=
            Finset.sum_congr rfl fun r _ => by
              simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      _ = ∑ i, ∑ r, (if (γ.pt r).1 = i then c r else 0) * lam i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
              split_ifs <;> ring
      _ = ∑ i, (∑ r, if (γ.pt r).1 = i then c r else 0) * lam i :=
            Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
  have hsum_v : ∑ i : Fin (k + 1), A i • v i = ∑ i : Fin (k + 1), A i • (v i - v 0) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hA_sum, zero_smul, sub_zero]
  have hV_vec : ∑ i : Fin (k + 1), A i • v i = 0 := by
    have hnorm : ⟪∑ i : Fin (k + 1), A i • (v i - v 0), ∑ i : Fin (k + 1), A i • (v i - v 0)⟫ = 0 := by
      have h0 : ⟪∑ i : Fin (k + 1), A i • (v i - v 0),
          (∑ i : Fin (k + 1), A i • (v i + f i)) + (∑ j : Fin (m + 1), B j • w j)⟫ = 0 := by
        rw [hc_vec, inner_zero_right]
      have hsplit : (∑ i : Fin (k + 1), A i • (v i + f i)) + (∑ j : Fin (m + 1), B j • w j) =
          (∑ i : Fin (k + 1), A i • (v i - v 0)) +
          ((∑ i : Fin (k + 1), A i • f i) + (∑ j : Fin (m + 1), B j • w j)) := by
        simp_rw [smul_add, Finset.sum_add_distrib, hsum_v]; abel
      rw [hsplit, inner_add_right] at h0
      have hperp_f : ⟪∑ i : Fin (k + 1), A i • (v i - v 0), ∑ i : Fin (k + 1), A i • f i⟫ = 0 := by
        rw [sum_inner]
        refine Finset.sum_eq_zero fun i₁ _ => ?_
        rw [inner_sum]
        refine Finset.sum_eq_zero fun i₂ _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right, hvf_orth i₁ 0 i₂]; ring
      have hperp_w : ⟪∑ i : Fin (k + 1), A i • (v i - v 0), ∑ j : Fin (m + 1), B j • w j⟫ = 0 := by
        rw [sum_inner]
        refine Finset.sum_eq_zero fun i₁ _ => ?_
        rw [inner_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right, hvw_orth i₁ 0 j]; ring
      rw [inner_add_right, hperp_f, hperp_w, add_zero, add_zero] at h0
      exact h0
    rw [hsum_v]
    exact inner_self_eq_zero.mp hnorm
  have hA_zero : ∀ i : Fin (k + 1), A i = 0 := fun i =>
    (affineIndependent_iff.mp hv) Finset.univ A hA_sum
      (by simpa [Finset.weightedVSubOfPoint_apply, hA_sum] using hV_vec) i (Finset.mem_univ i)
  have hB_sum0 : ∑ j : Fin (m + 1), B j = 0 := by
    rw [hB_sum]; simp [hA_zero]
  have hB_vec : ∑ j : Fin (m + 1), B j • w j = 0 := by
    have hA0 : ∑ i : Fin (k + 1), A i • (v i + f i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hA_zero i, zero_smul]
    change (∑ i : Fin (k + 1), A i • (v i + f i)) + (∑ j : Fin (m + 1), B j • w j) = 0 at hc_vec
    rw [hA0, zero_add] at hc_vec
    exact hc_vec
  have hB_zero : ∀ j : Fin (m + 1), B j = 0 := fun j =>
    (affineIndependent_iff.mp hw) Finset.univ B hB_sum0
      (by simpa [Finset.weightedVSubOfPoint_apply, hB_sum0] using hB_vec) j (Finset.mem_univ j)
  have hc_zero_nat : ∀ n : ℕ, ∀ r : Fin (k + m + 1), r.val = n → c r = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro r hr_lt
      have hlt_zero : ∀ r' : Fin (k + m + 1), r'.val < n → c r' = 0 :=
        fun r' hr' => ih r'.val hr' r' rfl
      by_cases hlast : n = k + m
      · have : c r = ∑ r' : Fin (k + m + 1), c r' := by
          rw [Finset.sum_eq_single r]
          · intro r' _ hne
            exact hlt_zero r' (by
              have : r'.val ≤ k + m := by omega
              have : r'.val ≠ r.val := fun h => hne (Fin.ext h)
              omega)
          · intro h; exact (h (Finset.mem_univ r)).elim
        rw [this, hc_sum]
      · have hrk : r.val < k + m := by omega
        rcases γ.step_valid ⟨r.val, hrk⟩ with ⟨hi_succ, _⟩ | ⟨_, hj_succ⟩
        ·
          have hi_unique : ∀ r' : Fin (k + m + 1), r' ≠ r → (γ.pt r').1 = (γ.pt r).1 → r'.val < n := by
            intro r' hne heq
            by_contra hge
            have hgt : r.val + 1 ≤ r'.val := by
              have : r'.val ≠ r.val := fun h => hne (Fin.ext h)
              omega
            have hmono := γ.fst_mono (show (⟨r.val + 1, by omega⟩ : Fin (k + m + 1)) ≤ r' from hgt)
            rw [heq] at hmono
            have : (γ.pt ⟨r.val, by omega⟩).1.val + 1 ≤ (γ.pt r).1.val := by
              have hstep : (γ.pt ⟨r.val + 1, by omega⟩).1.val = (γ.pt ⟨r.val, by omega⟩).1.val + 1 := hi_succ
              omega
            have hreq : (⟨r.val, by omega⟩ : Fin (k + m + 1)) = r := Fin.ext rfl
            rw [hreq] at this; omega
          have hA := hA_zero (γ.pt r).1
          dsimp [A] at hA
          rw [Finset.sum_eq_single r] at hA
          · rwa [if_pos rfl] at hA
          · intro r' _ hne
            split_ifs with heq
            · exact hlt_zero r' (hi_unique r' hne heq)
            · rfl
          · intro h; exact (h (Finset.mem_univ r)).elim
        ·
          have hj_unique : ∀ r' : Fin (k + m + 1), r' ≠ r → (γ.pt r').2 = (γ.pt r).2 → r'.val < n := by
            intro r' hne heq
            by_contra hge
            have hgt : r.val + 1 ≤ r'.val := by
              have : r'.val ≠ r.val := fun h => hne (Fin.ext h)
              omega
            have hmono := γ.snd_mono (show (⟨r.val + 1, by omega⟩ : Fin (k + m + 1)) ≤ r' from hgt)
            rw [heq] at hmono
            have : (γ.pt ⟨r.val, by omega⟩).2.val + 1 ≤ (γ.pt r).2.val := by
              have hstep : (γ.pt ⟨r.val + 1, by omega⟩).2.val = (γ.pt ⟨r.val, by omega⟩).2.val + 1 := hj_succ
              omega
            have hreq : (⟨r.val, by omega⟩ : Fin (k + m + 1)) = r := Fin.ext rfl
            rw [hreq] at this; omega
          have hB := hB_zero (γ.pt r).2
          dsimp [B] at hB
          rw [Finset.sum_eq_single r] at hB
          · rw [if_pos rfl] at hB
            have hpos := hadm ⟨r.val, hrk⟩ hj_succ
            have hreq : (⟨r.val, hrk⟩ : Fin (k + m)).castSucc = r := Fin.ext rfl
            rw [hreq] at hpos
            exact (mul_eq_zero.mp hB).resolve_right hpos.ne'
          · intro r' _ hne
            split_ifs with heq
            · rw [hlt_zero r' (hj_unique r' hne heq), zero_mul]
            · rfl
          · intro h; exact (h (Finset.mem_univ r)).elim
  intro r hr
  have := hc_zero_nat r.val r rfl
  simpa [c, hr] using this
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
private lemma sum_split_fin {N : ℕ} (p : Fin N) (f : Fin (N + 1) → ℝ) :
    ∑ q : Fin (N + 1), f q =
      (∑ q : Fin (N + 1), if q.val < p.val then f q else 0) +
      f p.castSucc +
      (∑ q : Fin (N + 1), if p.val < q.val then f q else 0) := by
  have h1 : ∀ q : Fin (N + 1),
      f q = (if q.val < p.val then f q else 0) +
            (if q = p.castSucc then f q else 0) +
            (if p.val < q.val then f q else 0) := by
    intro q
    by_cases hlt : q.val < p.val
    · have hne : q ≠ p.castSucc := fun h => by
        have : q.val = p.val := congrArg Fin.val h; omega
      simp [hlt, hne, Nat.not_lt.mpr hlt.le]
    · by_cases heq : q = p.castSucc
      · subst heq; simp
      · have hgt : p.val < q.val := by
          have hne' : q.val ≠ p.val := fun h => heq (Fin.ext h); omega
        simp [hlt, heq, hgt]
  calc ∑ q, f q
      = ∑ q, ((if q.val < p.val then f q else 0) +
              (if q = p.castSucc then f q else 0) +
              (if p.val < q.val then f q else 0)) := Finset.sum_congr rfl fun q _ => h1 q
    _ = _ := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
private lemma staircase_no_fork {k m : ℕ}
    (lam : Fin (k + 1) → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (γ₁ γ₂ : LatticePath k m)
    (hadm₂ : γ₂.IsAdmissible lam)
    (t₁ t₂ : Fin (k + m + 1) → ℝ)
    (ht₁ : ∀ r, 0 < t₁ r) (ht₂ : ∀ r, 0 < t₂ r)
    (hA : ∀ i : Fin (k + 1),
      ∑ r : Fin (k + m + 1), (if (γ₁.pt r).1 = i then t₁ r else 0) =
      ∑ r : Fin (k + m + 1), (if (γ₂.pt r).1 = i then t₂ r else 0))
    (hB : ∀ j : Fin (m + 1),
      ∑ r : Fin (k + m + 1), (if (γ₁.pt r).2 = j then t₁ r * lam (γ₁.pt r).1 else 0) =
      ∑ r : Fin (k + m + 1), (if (γ₂.pt r).2 = j then t₂ r * lam (γ₂.pt r).1 else 0))
    (p : Fin (k + m))
    (hprev : ∀ q : Fin (k + m + 1), q.val < p.val → γ₁.pt q = γ₂.pt q ∧ t₁ q = t₂ q)
    (hsame : γ₁.pt p.castSucc = γ₂.pt p.castSucc)
    (h1a : (γ₁.pt p.succ).1.val = (γ₁.pt p.castSucc).1.val + 1)
    (h2a : (γ₂.pt p.succ).1.val = (γ₂.pt p.castSucc).1.val)
    (h2b : (γ₂.pt p.succ).2.val = (γ₂.pt p.castSucc).2.val + 1) :
    False := by
  have hsame_i : (γ₁.pt p.castSucc).1 = (γ₂.pt p.castSucc).1 := congrArg Prod.fst hsame
  have hsame_j : (γ₁.pt p.castSucc).2 = (γ₂.pt p.castSucc).2 := congrArg Prod.snd hsame
  let i := (γ₁.pt p.castSucc).1
  let j := (γ₁.pt p.castSucc).2
  have hlam_i : 0 < lam i := by rw [show i = (γ₂.pt p.castSucc).1 from hsame_i]; exact hadm₂ p h2b
  have hAi := hA i
  rw [sum_split_fin p (fun r => if (γ₁.pt r).1 = i then t₁ r else 0),
      sum_split_fin p (fun r => if (γ₂.pt r).1 = i then t₂ r else 0)] at hAi
  have hA_pre :
      ∑ q : Fin (k + m + 1), (if q.val < p.val then (if (γ₁.pt q).1 = i then t₁ q else 0) else 0) =
      ∑ q : Fin (k + m + 1), (if q.val < p.val then (if (γ₂.pt q).1 = i then t₂ q else 0) else 0) :=
    Finset.sum_congr rfl fun q _ => by
      by_cases hq : q.val < p.val
      · obtain ⟨hqq, htt⟩ := hprev q hq; simp [hq, hqq, htt]
      · simp [hq]
  have hA_post1 :
      ∑ q : Fin (k + m + 1), (if p.val < q.val then (if (γ₁.pt q).1 = i then t₁ q else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun q _ => by
      split_ifs with hq heq
      · have hmono := γ₁.fst_mono (show p.succ ≤ q from (show p.val + 1 ≤ q.val by omega))
        have : i.val + 1 ≤ (γ₁.pt q).1.val := by
          change (γ₁.pt p.castSucc).1.val + 1 ≤ (γ₁.pt q).1.val
          rw [← h1a]; exact hmono
        rw [heq] at this; omega
      · rfl
      · rfl
  have hA_post2_pos :
      0 < ∑ q : Fin (k + m + 1), (if p.val < q.val then (if (γ₂.pt q).1 = i then t₂ q else 0) else 0) := by
    refine lt_of_lt_of_le (ht₂ p.succ) ?_
    have hval : (if p.val < p.succ.val then (if (γ₂.pt p.succ).1 = i then t₂ p.succ else 0) else 0) = t₂ p.succ := by
      have heqi : (γ₂.pt p.succ).1 = i := Fin.ext (by
        have : (γ₂.pt p.castSucc).1.val = i.val := congrArg Fin.val hsame_i.symm
        omega)
      simp [heqi]
    rw [← hval]
    exact Finset.single_le_sum
      (f := fun q : Fin (k + m + 1) => if p.val < q.val then (if (γ₂.pt q).1 = i then t₂ q else 0) else 0)
      (fun q _ => by split_ifs; exact (ht₂ q).le; exact le_rfl; exact le_rfl) (Finset.mem_univ p.succ)
  have ht_lt : t₂ p.castSucc < t₁ p.castSucc := by
    rw [hA_pre, hA_post1, add_zero] at hAi
    have h1p : (if (γ₁.pt p.castSucc).1 = i then t₁ p.castSucc else 0) = t₁ p.castSucc := by simp [i]
    have h2p : (if (γ₂.pt p.castSucc).1 = i then t₂ p.castSucc else 0) = t₂ p.castSucc := by simp [hsame_i.symm, i]
    rw [h1p, h2p] at hAi; linarith
  have hBj := hB j
  rw [sum_split_fin p (fun r => if (γ₁.pt r).2 = j then t₁ r * lam (γ₁.pt r).1 else 0),
      sum_split_fin p (fun r => if (γ₂.pt r).2 = j then t₂ r * lam (γ₂.pt r).1 else 0)] at hBj
  have hB_pre :
      ∑ q : Fin (k + m + 1), (if q.val < p.val then (if (γ₁.pt q).2 = j then t₁ q * lam (γ₁.pt q).1 else 0) else 0) =
      ∑ q : Fin (k + m + 1), (if q.val < p.val then (if (γ₂.pt q).2 = j then t₂ q * lam (γ₂.pt q).1 else 0) else 0) :=
    Finset.sum_congr rfl fun q _ => by
      by_cases hq : q.val < p.val
      · obtain ⟨hqq, htt⟩ := hprev q hq; simp [hq, hqq, htt]
      · simp [hq]
  have hB_post2 :
      ∑ q : Fin (k + m + 1), (if p.val < q.val then (if (γ₂.pt q).2 = j then t₂ q * lam (γ₂.pt q).1 else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun q _ => by
      split_ifs with hq heq
      · have hmono := γ₂.snd_mono (show p.succ ≤ q from (show p.val + 1 ≤ q.val by omega))
        have : j.val + 1 ≤ (γ₂.pt q).2.val := by
          have : (γ₂.pt p.castSucc).2.val = j.val := congrArg Fin.val hsame_j.symm
          rw [← this, ← h2b]; exact hmono
        rw [heq] at this; omega
      · rfl
      · rfl
  have hB_post1_nn :
      0 ≤ ∑ q : Fin (k + m + 1), (if p.val < q.val then (if (γ₁.pt q).2 = j then t₁ q * lam (γ₁.pt q).1 else 0) else 0) :=
    Finset.sum_nonneg fun q _ => by
      split_ifs
      · exact mul_nonneg (ht₁ q).le (hlam _)
      · exact le_rfl
      · exact le_rfl
  have h1j : (if (γ₁.pt p.castSucc).2 = j then t₁ p.castSucc * lam (γ₁.pt p.castSucc).1 else 0) =
      t₁ p.castSucc * lam i := by simp [i, j]
  have h2j : (if (γ₂.pt p.castSucc).2 = j then t₂ p.castSucc * lam (γ₂.pt p.castSucc).1 else 0) =
      t₂ p.castSucc * lam i := by simp [hsame_i.symm, hsame_j.symm, i, j]
  rw [hB_pre, hB_post2, add_zero, h1j, h2j] at hBj
  nlinarith
set_option maxHeartbeats 5000000 in
lemma staircase_disjoint_weights_adm {k m : ℕ}
    (lam : Fin (k + 1) → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (γ₁ γ₂ : LatticePath k m)
    (hadm₁ : γ₁.IsAdmissible lam) (hadm₂ : γ₂.IsAdmissible lam)
    (t₁ t₂ : Fin (k + m + 1) → ℝ)
    (ht₁ : ∀ r, 0 < t₁ r) (ht₂ : ∀ r, 0 < t₂ r)
    (hA : ∀ i : Fin (k + 1),
      ∑ r : Fin (k + m + 1), (if (γ₁.pt r).1 = i then t₁ r else 0) =
      ∑ r : Fin (k + m + 1), (if (γ₂.pt r).1 = i then t₂ r else 0))
    (hB : ∀ j : Fin (m + 1),
      ∑ r : Fin (k + m + 1), (if (γ₁.pt r).2 = j then t₁ r * lam (γ₁.pt r).1 else 0) =
      ∑ r : Fin (k + m + 1), (if (γ₂.pt r).2 = j then t₂ r * lam (γ₂.pt r).1 else 0)) :
    (∀ r : Fin (k + m + 1), γ₁.pt r = γ₂.pt r) ∧ (∀ r : Fin (k + m + 1), t₁ r = t₂ r) := by
  have hstep : ∀ n : ℕ, ∀ (hn : n ≤ k + m),
      (γ₁.pt ⟨n, by omega⟩ = γ₂.pt ⟨n, by omega⟩) ∧
      (t₁ ⟨n, by omega⟩ = t₂ ⟨n, by omega⟩) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      have hprev : ∀ q : Fin (k + m + 1), q.val < n → γ₁.pt q = γ₂.pt q ∧ t₁ q = t₂ q :=
        fun q hq => ih q.val hq (by omega)
      have hpt_n : γ₁.pt ⟨n, by omega⟩ = γ₂.pt ⟨n, by omega⟩ := by
        cases n with
        | zero => exact γ₁.start_eq.trans γ₂.start_eq.symm
        | succ n' =>
          let p : Fin (k + m) := ⟨n', by omega⟩
          have hpp := (hprev p.castSucc (by simp [p])).1
          have hpp1 : (γ₁.pt p.castSucc).1.val = (γ₂.pt p.castSucc).1.val :=
            congrArg (fun x => x.1.val) hpp
          have hpp2 : (γ₁.pt p.castSucc).2.val = (γ₂.pt p.castSucc).2.val :=
            congrArg (fun x => x.2.val) hpp
          have hsucc_eq : p.succ = ⟨n' + 1, by omega⟩ := Fin.ext rfl
          rcases γ₁.step_valid p with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
          · rcases γ₂.step_valid p with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
            · rw [← hsucc_eq]
              exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
            · exact (staircase_no_fork lam hlam γ₁ γ₂ hadm₂ t₁ t₂ ht₁ ht₂ hA hB p
                (fun q hq => hprev q (by simp [p] at hq; omega)) hpp h1a h2a h2b).elim
          · rcases γ₂.step_valid p with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
            · exact (staircase_no_fork lam hlam γ₂ γ₁ hadm₁ t₂ t₁ ht₂ ht₁
                (fun i => (hA i).symm) (fun j => (hB j).symm) p
                (fun q hq => by
                  obtain ⟨hq1, hq2⟩ := hprev q (by simp [p] at hq; omega)
                  exact ⟨hq1.symm, hq2.symm⟩) hpp.symm h2a h1a h1b).elim
            · rw [← hsucc_eq]
              exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      refine ⟨hpt_n, ?_⟩
      by_cases hlast : n = k + m
      · have htot : ∑ q : Fin (k + m + 1), t₁ q = ∑ q : Fin (k + m + 1), t₂ q := by
          have hs1 : ∑ i : Fin (k + 1), ∑ q : Fin (k + m + 1), (if (γ₁.pt q).1 = i then t₁ q else 0) =
              ∑ q : Fin (k + m + 1), t₁ q := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => by simp
          have hs2 : ∑ i : Fin (k + 1), ∑ q : Fin (k + m + 1), (if (γ₂.pt q).1 = i then t₂ q else 0) =
              ∑ q : Fin (k + m + 1), t₂ q := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => by simp
          rw [← hs1, ← hs2]; exact Finset.sum_congr rfl fun i _ => hA i
        have hsum_eq : ∑ q : Fin (k + m + 1), (t₁ q - t₂ q) = 0 := by
          rw [Finset.sum_sub_distrib, htot, sub_self]
        rw [Finset.sum_eq_single ⟨n, by omega⟩] at hsum_eq
        · linarith
        · intro q _ hne
          have hqlt : q.val < n := by
            have : q.val ≠ n := fun h => hne (Fin.ext h); omega
          linarith [(hprev q hqlt).2]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · let p : Fin (k + m) := ⟨n, by omega⟩
        rcases γ₁.step_valid p with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
        · rcases γ₂.step_valid p with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
          ·
            let i := (γ₁.pt p.castSucc).1
            have hsame_i : (γ₁.pt p.castSucc).1 = (γ₂.pt p.castSucc).1 := congrArg Prod.fst hpt_n
            have hAi := hA i
            rw [sum_split_fin p (fun r => if (γ₁.pt r).1 = i then t₁ r else 0),
                sum_split_fin p (fun r => if (γ₂.pt r).1 = i then t₂ r else 0)] at hAi
            have hA_pre :
                ∑ q : Fin (k + m + 1), (if q.val < p.val then (if (γ₁.pt q).1 = i then t₁ q else 0) else 0) =
                ∑ q : Fin (k + m + 1), (if q.val < p.val then (if (γ₂.pt q).1 = i then t₂ q else 0) else 0) :=
              Finset.sum_congr rfl fun q _ => by
                by_cases hq : q.val < p.val
                · obtain ⟨hqq, htt⟩ := hprev q hq; simp [hq, hqq, htt]
                · simp [hq]
            have hA_post1 :
                ∑ q : Fin (k + m + 1), (if p.val < q.val then (if (γ₁.pt q).1 = i then t₁ q else 0) else 0) = 0 :=
              Finset.sum_eq_zero fun q _ => by
                split_ifs with hq heq
                · have hmono := γ₁.fst_mono (show p.succ ≤ q from (show p.val + 1 ≤ q.val by omega))
                  have : i.val + 1 ≤ (γ₁.pt q).1.val := by
                    change (γ₁.pt p.castSucc).1.val + 1 ≤ (γ₁.pt q).1.val
                    rw [← h1a]; exact hmono
                  rw [heq] at this; omega
                · rfl
                · rfl
            have hA_post2 :
                ∑ q : Fin (k + m + 1), (if p.val < q.val then (if (γ₂.pt q).1 = i then t₂ q else 0) else 0) = 0 :=
              Finset.sum_eq_zero fun q _ => by
                split_ifs with hq heq
                · have hmono := γ₂.fst_mono (show p.succ ≤ q from (show p.val + 1 ≤ q.val by omega))
                  have : i.val + 1 ≤ (γ₂.pt q).1.val := by
                    have : (γ₂.pt p.castSucc).1.val = i.val := congrArg Fin.val hsame_i.symm
                    rw [← this, ← h2a]; exact hmono
                  rw [heq] at this; omega
                · rfl
                · rfl
            rw [hA_pre, hA_post1, hA_post2, add_zero, add_zero] at hAi
            have h1p : (if (γ₁.pt p.castSucc).1 = i then t₁ p.castSucc else 0) = t₁ p.castSucc := by simp [i]
            have h2p : (if (γ₂.pt p.castSucc).1 = i then t₂ p.castSucc else 0) = t₂ p.castSucc := by simp [hsame_i.symm, i]
            rw [h1p, h2p] at hAi; exact add_left_cancel hAi
          · exact (staircase_no_fork lam hlam γ₁ γ₂ hadm₂ t₁ t₂ ht₁ ht₂ hA hB p hprev hpt_n h1a h2a h2b).elim
        · rcases γ₂.step_valid p with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
          · exact (staircase_no_fork lam hlam γ₂ γ₁ hadm₁ t₂ t₁ ht₂ ht₁
              (fun i => (hA i).symm) (fun j => (hB j).symm) p
              (fun q hq => by obtain ⟨hq1, hq2⟩ := hprev q hq; exact ⟨hq1.symm, hq2.symm⟩)
              hpt_n.symm h2a h1a h1b).elim
          ·
            let i := (γ₁.pt p.castSucc).1
            let j := (γ₁.pt p.castSucc).2
            have hsame_i : (γ₁.pt p.castSucc).1 = (γ₂.pt p.castSucc).1 := congrArg Prod.fst hpt_n
            have hsame_j : (γ₁.pt p.castSucc).2 = (γ₂.pt p.castSucc).2 := congrArg Prod.snd hpt_n
            have hlam_i : 0 < lam i := hadm₁ p h1b
            have hBj := hB j
            rw [sum_split_fin p (fun r => if (γ₁.pt r).2 = j then t₁ r * lam (γ₁.pt r).1 else 0),
                sum_split_fin p (fun r => if (γ₂.pt r).2 = j then t₂ r * lam (γ₂.pt r).1 else 0)] at hBj
            have hB_pre :
                ∑ q : Fin (k + m + 1), (if q.val < p.val then (if (γ₁.pt q).2 = j then t₁ q * lam (γ₁.pt q).1 else 0) else 0) =
                ∑ q : Fin (k + m + 1), (if q.val < p.val then (if (γ₂.pt q).2 = j then t₂ q * lam (γ₂.pt q).1 else 0) else 0) :=
              Finset.sum_congr rfl fun q _ => by
                by_cases hq : q.val < p.val
                · obtain ⟨hqq, htt⟩ := hprev q hq; simp [hq, hqq, htt]
                · simp [hq]
            have hB_post1 :
                ∑ q : Fin (k + m + 1), (if p.val < q.val then (if (γ₁.pt q).2 = j then t₁ q * lam (γ₁.pt q).1 else 0) else 0) = 0 :=
              Finset.sum_eq_zero fun q _ => by
                split_ifs with hq heq
                · have hmono := γ₁.snd_mono (show p.succ ≤ q from (show p.val + 1 ≤ q.val by omega))
                  have : j.val + 1 ≤ (γ₁.pt q).2.val := by
                    change (γ₁.pt p.castSucc).2.val + 1 ≤ (γ₁.pt q).2.val
                    rw [← h1b]; exact hmono
                  rw [heq] at this; omega
                · rfl
                · rfl
            have hB_post2 :
                ∑ q : Fin (k + m + 1), (if p.val < q.val then (if (γ₂.pt q).2 = j then t₂ q * lam (γ₂.pt q).1 else 0) else 0) = 0 :=
              Finset.sum_eq_zero fun q _ => by
                split_ifs with hq heq
                · have hmono := γ₂.snd_mono (show p.succ ≤ q from (show p.val + 1 ≤ q.val by omega))
                  have : j.val + 1 ≤ (γ₂.pt q).2.val := by
                    have : (γ₂.pt p.castSucc).2.val = j.val := congrArg Fin.val hsame_j.symm
                    rw [← this, ← h2b]; exact hmono
                  rw [heq] at this; omega
                · rfl
                · rfl
            rw [hB_pre, hB_post1, hB_post2, add_zero, add_zero] at hBj
            have h1j : (if (γ₁.pt p.castSucc).2 = j then t₁ p.castSucc * lam (γ₁.pt p.castSucc).1 else 0) =
                t₁ p.castSucc * lam i := by simp [i, j]
            have h2j : (if (γ₂.pt p.castSucc).2 = j then t₂ p.castSucc * lam (γ₂.pt p.castSucc).1 else 0) =
                t₂ p.castSucc * lam i := by simp [hsame_i.symm, hsame_j.symm, i, j]
            rw [h1j, h2j] at hBj
            exact mul_right_cancel₀ hlam_i.ne' (add_left_cancel hBj)
  exact ⟨fun r => (hstep r.val (by omega)).1, fun r => (hstep r.val (by omega)).2⟩
set_option maxHeartbeats 5000000 in
lemma lem_stairs_disjoint {d k m : ℕ}
    (v : Fin (k + 1) → E d) (w : Fin (m + 1) → E d)
    (f : Fin (k + 1) → E d) (lam : Fin (k + 1) → ℝ)
    (hlam : ∀ i, 0 ≤ lam i)
    (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w)
    (hvw_orth : ∀ i₁ i₂ : Fin (k + 1), ∀ j : Fin (m + 1), ⟪v i₁ - v i₂, w j⟫ = 0)
    (hvf_orth : ∀ i₁ i₂ i₃ : Fin (k + 1), ⟪v i₁ - v i₂, f i₃⟫ = 0)
    {γ₁ γ₂ : LatticePath k m}
    (hadm₁ : γ₁.IsAdmissible lam) (hadm₂ : γ₂.IsAdmissible lam)
    (hne : γ₁ ≠ γ₂) :
    Disjoint
      (intrinsicInterior ℝ (convexHull ℝ (Set.range (fun r => cayleyPt v w f lam (γ₁.pt r)))))
      (intrinsicInterior ℝ (convexHull ℝ (Set.range (fun r => cayleyPt v w f lam (γ₂.pt r))))) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have haff₁ := staircase_simplex_affineIndependent v w f lam hv hw hvw_orth hvf_orth γ₁ hadm₁
  have haff₂ := staircase_simplex_affineIndependent v w f lam hv hw hvw_orth hvf_orth γ₂ hadm₂
  obtain ⟨t₁, ht₁_pos, ht₁_sum, ht₁_eq⟩ := mem_intrinsicInterior_simplex_pos haff₁ hx₁
  obtain ⟨t₂, ht₂_pos, ht₂_sum, ht₂_eq⟩ := mem_intrinsicInterior_simplex_pos haff₂ hx₂
  have hvec : ∑ r, t₁ r • cayleyPt v w f lam (γ₁.pt r) =
      ∑ r, t₂ r • cayleyPt v w f lam (γ₂.pt r) := ht₁_eq.trans ht₂_eq.symm
  rw [sum_staircase_eq, sum_staircase_eq] at hvec
  let A₁ : Fin (k + 1) → ℝ := fun i => ∑ r, if (γ₁.pt r).1 = i then t₁ r else 0
  let A₂ : Fin (k + 1) → ℝ := fun i => ∑ r, if (γ₂.pt r).1 = i then t₂ r else 0
  let B₁ : Fin (m + 1) → ℝ := fun j => ∑ r, if (γ₁.pt r).2 = j then t₁ r * lam (γ₁.pt r).1 else 0
  let B₂ : Fin (m + 1) → ℝ := fun j => ∑ r, if (γ₂.pt r).2 = j then t₂ r * lam (γ₂.pt r).1 else 0
  have hA_diff_sum : ∑ i : Fin (k + 1), (A₁ i - A₂ i) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ i, A₁ i = 1 := by
      dsimp [A₁]; rw [Finset.sum_comm]
      calc ∑ r, ∑ i, (if (γ₁.pt r).1 = i then t₁ r else 0) = ∑ r, t₁ r :=
            Finset.sum_congr rfl fun r _ => by simp
        _ = 1 := ht₁_sum
    have h2 : ∑ i, A₂ i = 1 := by
      dsimp [A₂]; rw [Finset.sum_comm]
      calc ∑ r, ∑ i, (if (γ₂.pt r).1 = i then t₂ r else 0) = ∑ r, t₂ r :=
            Finset.sum_congr rfl fun r _ => by simp
        _ = 1 := ht₂_sum
    linarith
  have hsub_eq :
      (∑ i : Fin (k + 1), (A₁ i - A₂ i) • (v i + f i)) +
      (∑ j : Fin (m + 1), (B₁ j - B₂ j) • w j) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    calc (∑ i, A₁ i • (v i + f i)) - (∑ i, A₂ i • (v i + f i)) +
         ((∑ j, B₁ j • w j) - (∑ j, B₂ j • w j))
        = ((∑ i, A₁ i • (v i + f i)) + (∑ j, B₁ j • w j)) -
          ((∑ i, A₂ i • (v i + f i)) + (∑ j, B₂ j • w j)) := by abel
      _ = 0 := sub_eq_zero.mpr hvec
  have hsum_v : ∑ i : Fin (k + 1), (A₁ i - A₂ i) • v i =
      ∑ i : Fin (k + 1), (A₁ i - A₂ i) • (v i - v 0) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hA_diff_sum, zero_smul, sub_zero]
  have hV_vec : ∑ i : Fin (k + 1), (A₁ i - A₂ i) • v i = 0 := by
    have hnorm : ⟪∑ i : Fin (k + 1), (A₁ i - A₂ i) • (v i - v 0),
        ∑ i : Fin (k + 1), (A₁ i - A₂ i) • (v i - v 0)⟫ = 0 := by
      have h0 : ⟪∑ i : Fin (k + 1), (A₁ i - A₂ i) • (v i - v 0),
          (∑ i : Fin (k + 1), (A₁ i - A₂ i) • (v i + f i)) +
          (∑ j : Fin (m + 1), (B₁ j - B₂ j) • w j)⟫ = 0 := by
        rw [hsub_eq, inner_zero_right]
      have hsplit : (∑ i : Fin (k + 1), (A₁ i - A₂ i) • (v i + f i)) +
          (∑ j : Fin (m + 1), (B₁ j - B₂ j) • w j) =
          (∑ i : Fin (k + 1), (A₁ i - A₂ i) • (v i - v 0)) +
          ((∑ i : Fin (k + 1), (A₁ i - A₂ i) • f i) +
           (∑ j : Fin (m + 1), (B₁ j - B₂ j) • w j)) := by
        simp_rw [smul_add, Finset.sum_add_distrib, hsum_v]; abel
      rw [hsplit, inner_add_right, inner_add_right] at h0
      have hpf : ⟪∑ i : Fin (k + 1), (A₁ i - A₂ i) • (v i - v 0),
          ∑ i : Fin (k + 1), (A₁ i - A₂ i) • f i⟫ = 0 := by
        rw [sum_inner]; refine Finset.sum_eq_zero fun i₁ _ => ?_
        rw [inner_sum]; refine Finset.sum_eq_zero fun i₂ _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right, hvf_orth i₁ 0 i₂]; ring
      have hpw : ⟪∑ i : Fin (k + 1), (A₁ i - A₂ i) • (v i - v 0),
          ∑ j : Fin (m + 1), (B₁ j - B₂ j) • w j⟫ = 0 := by
        rw [sum_inner]; refine Finset.sum_eq_zero fun i₁ _ => ?_
        rw [inner_sum]; refine Finset.sum_eq_zero fun j _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right, hvw_orth i₁ 0 j]; ring
      rw [hpf, hpw, add_zero, add_zero] at h0; exact h0
    rw [hsum_v]; exact inner_self_eq_zero.mp hnorm
  have hA_eq : ∀ i : Fin (k + 1), A₁ i = A₂ i := fun i => by
    have := (affineIndependent_iff.mp hv) Finset.univ (fun i => A₁ i - A₂ i) hA_diff_sum
      (by simpa [Finset.weightedVSubOfPoint_apply, hA_diff_sum] using hV_vec) i (Finset.mem_univ i)
    linarith
  have hB_sum_eq : ∀ (γ : LatticePath k m) (t : Fin (k + m + 1) → ℝ),
      ∑ j : Fin (m + 1), (∑ r, if (γ.pt r).2 = j then t r * lam (γ.pt r).1 else 0) =
      ∑ i : Fin (k + 1), (∑ r, if (γ.pt r).1 = i then t r else 0) * lam i := by
    intro γ t; rw [Finset.sum_comm]
    calc ∑ r, ∑ j, (if (γ.pt r).2 = j then t r * lam (γ.pt r).1 else 0)
        = ∑ r, t r * lam (γ.pt r).1 := Finset.sum_congr rfl fun r _ => by simp
      _ = ∑ r, ∑ i, (if (γ.pt r).1 = i then t r * lam i else 0) :=
            Finset.sum_congr rfl fun r _ => by simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      _ = ∑ i, ∑ r, (if (γ.pt r).1 = i then t r else 0) * lam i := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      _ = ∑ i, (∑ r, if (γ.pt r).1 = i then t r else 0) * lam i :=
            Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
  have hB_diff_sum : ∑ j : Fin (m + 1), (B₁ j - B₂ j) = 0 := by
    rw [Finset.sum_sub_distrib, hB_sum_eq γ₁ t₁, hB_sum_eq γ₂ t₂]
    exact sub_eq_zero.mpr (Finset.sum_congr rfl fun i _ => by
      change A₁ i * lam i = A₂ i * lam i; rw [hA_eq i])
  have hB_vec : ∑ j : Fin (m + 1), (B₁ j - B₂ j) • w j = 0 := by
    have h0 : ∑ i : Fin (k + 1), (A₁ i - A₂ i) • (v i + f i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hA_eq i, sub_self, zero_smul]
    rwa [h0, zero_add] at hsub_eq
  have hB_eq : ∀ j : Fin (m + 1), B₁ j = B₂ j := fun j => by
    have := (affineIndependent_iff.mp hw) Finset.univ (fun j => B₁ j - B₂ j) hB_diff_sum
      (by simpa [Finset.weightedVSubOfPoint_apply, hB_diff_sum] using hB_vec) j (Finset.mem_univ j)
    linarith
  obtain ⟨hpt, _⟩ := staircase_disjoint_weights_adm lam hlam γ₁ γ₂ hadm₁ hadm₂ t₁ t₂
    ht₁_pos ht₂_pos hA_eq hB_eq
  exact hne (by cases γ₁; cases γ₂; simp only [LatticePath.mk.injEq]; exact funext hpt)
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma convex_cayleySolid {d k m : ℕ}
    (v : Fin (k + 1) → E d) (w : Fin (m + 1) → E d)
    (f : Fin (k + 1) → E d) (lam : Fin (k + 1) → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) :
    Convex ℝ (cayleySolid v w f lam) := by
  rintro x₁ ⟨α₁, β₁, hα₁, hβ₁, hα₁s, hβ₁s, rfl⟩
         x₂ ⟨α₂, β₂, hα₂, hβ₂, hα₂s, hβ₂s, rfl⟩ a b ha hb hab
  let α : Fin (k + 1) → ℝ := fun i => a * α₁ i + b * α₂ i
  have hα : ∀ i, 0 ≤ α i := fun i => add_nonneg (mul_nonneg ha (hα₁ i)) (mul_nonneg hb (hα₂ i))
  have hαs : ∑ i, α i = 1 := by
    dsimp only [α]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hα₁s, hα₂s]; linarith
  let L₁ : ℝ := ∑ i, α₁ i * lam i
  let L₂ : ℝ := ∑ i, α₂ i * lam i
  have hL₁ : 0 ≤ L₁ := Finset.sum_nonneg fun i _ => mul_nonneg (hα₁ i) (hlam i)
  have hL₂ : 0 ≤ L₂ := Finset.sum_nonneg fun i _ => mul_nonneg (hα₂ i) (hlam i)
  let L : ℝ := a * L₁ + b * L₂
  have hL_eq : ∑ i, α i * lam i = L := by
    dsimp only [α, L, L₁, L₂]
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  by_cases hLz : L = 0
  · refine ⟨α, β₁, hα, hβ₁, hαs, hβ₁s, ?_⟩
    have haL₁ : a * L₁ = 0 := by nlinarith
    have hbL₂ : b * L₂ = 0 := by nlinarith
    rw [hL_eq, hLz, zero_smul, add_zero]
    have h1 : (a * L₁) • (∑ j, β₁ j • w j) = 0 := by rw [haL₁, zero_smul]
    have h2 : (b * L₂) • (∑ j, β₂ j • w j) = 0 := by rw [hbL₂, zero_smul]
    have hvf_eq : ∑ i, α i • (v i + f i) =
        a • ∑ i, α₁ i • (v i + f i) + b • ∑ i, α₂ i • (v i + f i) := by
      simp_rw [α, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    rw [hvf_eq, smul_add, smul_add, smul_smul, smul_smul, h1, h2, add_zero, add_zero]
  · have hL_pos : 0 < L := lt_of_le_of_ne (add_nonneg (mul_nonneg ha hL₁) (mul_nonneg hb hL₂)) (Ne.symm hLz)
    let β : Fin (m + 1) → ℝ := fun j => L⁻¹ * (a * L₁ * β₁ j + b * L₂ * β₂ j)
    have hβ : ∀ j, 0 ≤ β j := fun j => mul_nonneg (inv_nonneg.mpr hL_pos.le)
      (add_nonneg (mul_nonneg (mul_nonneg ha hL₁) (hβ₁ j)) (mul_nonneg (mul_nonneg hb hL₂) (hβ₂ j)))
    have hβs : ∑ j, β j = 1 := by
      dsimp only [β]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hβ₁s, hβ₂s,
        mul_one, mul_one]
      exact inv_mul_cancel₀ hLz
    refine ⟨α, β, hα, hβ, hαs, hβs, ?_⟩
    rw [hL_eq]
    have hvf_eq : ∑ i, α i • (v i + f i) =
        a • ∑ i, α₁ i • (v i + f i) + b • ∑ i, α₂ i • (v i + f i) := by
      simp_rw [α, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    have hw_eq : L • ∑ j, β j • w j =
        (a * L₁) • ∑ j, β₁ j • w j + (b * L₂) • ∑ j, β₂ j • w j := by
      dsimp only [β]
      simp_rw [Finset.smul_sum, smul_smul, mul_inv_cancel_left₀ hLz, add_smul,
        Finset.sum_add_distrib]
    rw [hvf_eq, hw_eq, smul_add, smul_add, smul_smul, smul_smul]
    dsimp only [L₁, L₂]; abel
set_option maxHeartbeats 5000000 in
lemma cayleyPt_mem_cayleySolid {d k m : ℕ}
    (v : Fin (k + 1) → E d) (w : Fin (m + 1) → E d)
    (f : Fin (k + 1) → E d) (lam : Fin (k + 1) → ℝ)
    (p : Fin (k + 1) × Fin (m + 1)) :
    cayleyPt v w f lam p ∈ cayleySolid v w f lam :=
  ⟨fun i => if i = p.1 then 1 else 0,
   fun j => if j = p.2 then 1 else 0,
   fun i => by dsimp; split_ifs <;> linarith,
   fun j => by dsimp; split_ifs <;> linarith,
   by simp, by simp,
   by simp [cayleyPt, Finset.sum_add_distrib]⟩
set_option maxHeartbeats 5000000 in
theorem lem_stairs {d k m : ℕ}
    (v : Fin (k + 1) → E d) (w : Fin (m + 1) → E d)
    (f : Fin (k + 1) → E d) (lam : Fin (k + 1) → ℝ)
    (hlam : ∀ i, 0 < lam i)
    (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w)
    (hvw_orth : ∀ i₁ i₂ : Fin (k + 1), ∀ j : Fin (m + 1), ⟪v i₁ - v i₂, w j⟫ = 0)
    (hvf_orth : ∀ i₁ i₂ i₃ : Fin (k + 1), ⟪v i₁ - v i₂, f i₃⟫ = 0) :
    (⋃ (γ : {γ : LatticePath k m // γ.IsAdmissible lam}),
      convexHull ℝ (Set.range (fun r => cayleyPt v w f lam (γ.val.pt r)))) =
      cayleySolid v w f lam ∧
    (∀ γ : {γ : LatticePath k m // γ.IsAdmissible lam},
      AffineIndependent ℝ (fun r => cayleyPt v w f lam (γ.val.pt r))) ∧
    (∀ γ₁ γ₂ : {γ : LatticePath k m // γ.IsAdmissible lam}, γ₁ ≠ γ₂ →
      Disjoint
        (intrinsicInterior ℝ (convexHull ℝ (Set.range (fun r => cayleyPt v w f lam (γ₁.val.pt r)))))
        (intrinsicInterior ℝ (convexHull ℝ (Set.range (fun r => cayleyPt v w f lam (γ₂.val.pt r)))))) := by
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => (hlam i).le
  refine ⟨?_, ?_, ?_⟩
  · ext x; constructor
    · rintro ⟨_, ⟨γ, rfl⟩, hx⟩
      refine convexHull_min ?_ (convex_cayleySolid v w f lam hlam_nn) hx
      rintro _ ⟨r, rfl⟩
      exact cayleyPt_mem_cayleySolid v w f lam (γ.val.pt r)
    · intro hx
      obtain ⟨γ, hmem⟩ := lem_stairs_cover v w f lam hlam_nn hx
      exact Set.mem_iUnion.mpr ⟨⟨γ, γ.isAdmissible_of_pos hlam⟩, hmem⟩
  · intro γ
    exact staircase_simplex_affineIndependent v w f lam hv hw hvw_orth hvf_orth γ.val γ.property
  · intro γ₁ γ₂ hne
    exact lem_stairs_disjoint v w f lam hlam_nn hv hw hvw_orth hvf_orth γ₁.property γ₂.property
      (fun heq => hne (Subtype.ext heq))
set_option maxHeartbeats 5000000 in
lemma mem_convexHull_range_iff_weights_fintype {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι] (z : ι → V) {x : V} :
    x ∈ convexHull ℝ (Set.range z) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • z i = x := by
  constructor
  · intro hx
    rw [mem_convexHull_iff_exists_fintype] at hx
    obtain ⟨κ, _, w, y, hw_nn, hw_sum, hy_mem, hxe⟩ := hx
    choose g hg using hy_mem
    refine ⟨fun i => ∑ a : κ, if g a = i then w a else 0,
      fun i => Finset.sum_nonneg fun a _ => by split_ifs; exact hw_nn a; exact le_rfl,
      ?_, ?_⟩
    · rw [Finset.sum_comm]
      calc ∑ a : κ, ∑ i : ι, (if g a = i then w a else 0) = ∑ a : κ, w a :=
            Finset.sum_congr rfl fun a _ => by simp
        _ = 1 := hw_sum
    · calc ∑ i : ι, (∑ a : κ, if g a = i then w a else 0) • z i
          = ∑ i : ι, ∑ a : κ, (if g a = i then w a • z i else 0) :=
              Finset.sum_congr rfl fun i _ => by rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        _ = ∑ a : κ, ∑ i : ι, (if g a = i then w a • z i else 0) := Finset.sum_comm
        _ = ∑ a : κ, w a • z (g a) := Finset.sum_congr rfl fun a _ => by simp
        _ = ∑ a : κ, w a • y a := Finset.sum_congr rfl fun a _ => by rw [hg a]
        _ = x := hxe
  · rintro ⟨w, hw_nn, hw_sum, hxe⟩
    have hcm := (convex_convexHull ℝ (Set.range z)).centerMass_mem
      (t := Finset.univ) (w := w) (z := z)
      (fun i _ => hw_nn i) (by rw [hw_sum]; exact zero_lt_one)
      (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
    simpa [Finset.centerMass, hw_sum, hxe] using hcm
set_option maxHeartbeats 5000000 in
lemma blowup_simplex_eq_cayleySolid {d k m : ℕ}
    (v : Fin (k + 1) → E d) (w : Fin (m + 1) → E d)
    (y : Fin (k + 1) → E d) (hy0 : y 0 = 0)
    (s : ℝ) (hs : 0 < s) :
    let lam : Fin (k + 1) → ℝ := fun i => if i = 0 then s else 0
    convexHull ℝ (Set.range (Sum.elim (fun j : Fin (m + 1) => v 0 + s • w j)
                                       (fun i : {i : Fin (k + 1) // i ≠ 0} => v i.val + y i.val))) =
    cayleySolid v w y lam := by
  intro lam
  classical
  let e : Fin k ≃ {i : Fin (k + 1) // i ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun i => i.val.pred i.property
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun i => Subtype.ext (Fin.succ_pred i.val i.property) }
  ext x; constructor
  · intro hx
    obtain ⟨c, hc_nn, hc_sum, hc_eq⟩ := (mem_convexHull_range_iff_weights_fintype _).mp hx
    let α0 : ℝ := ∑ j : Fin (m + 1), c (Sum.inl j)
    let α : Fin (k + 1) → ℝ := fun i =>
      if hi : i = 0 then α0 else c (Sum.inr ⟨i, hi⟩)
    have hα_nn : ∀ i, 0 ≤ α i := fun i => by
      dsimp only [α]; split_ifs with hi
      · exact Finset.sum_nonneg fun j _ => hc_nn (Sum.inl j)
      · exact hc_nn (Sum.inr ⟨i, hi⟩)
    have hα_sum : ∑ i : Fin (k + 1), α i = 1 := by
      rw [Fin.sum_univ_succ]
      have h0 : α 0 = α0 := by simp [α]
      have hrest : ∑ i : Fin k, α i.succ = ∑ i : {i : Fin (k + 1) // i ≠ 0}, c (Sum.inr i) :=
        Fintype.sum_equiv e (fun i => α i.succ) (fun i => c (Sum.inr i)) fun i => by
          simp [α, e, Fin.succ_ne_zero]
      rw [h0, hrest]
      rw [Fintype.sum_sum_type] at hc_sum
      exact hc_sum
    have hL_eq : ∑ i : Fin (k + 1), α i * lam i = α0 * s := by
      dsimp only [lam]
      rw [Finset.sum_eq_single 0]
      · simp [α]
      · intro i _ hi; simp [hi]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    by_cases hα0 : α0 = 0
    · refine ⟨α, fun j => if j = 0 then 1 else 0, hα_nn,
        fun j => by dsimp; split_ifs <;> linarith, hα_sum, by simp, ?_⟩
      rw [hL_eq, hα0, zero_mul, zero_smul, add_zero]
      have hc_inl : ∀ j : Fin (m + 1), c (Sum.inl j) = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hc_nn (Sum.inl j')).mp hα0 j (Finset.mem_univ j)
      rw [← hc_eq, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have h1 : ∑ j : Fin (m + 1), c (Sum.inl j) • (v 0 + s • w j) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hc_inl j, zero_smul]
      rw [h1, zero_add, Fin.sum_univ_succ]
      have h0' : α 0 • (v 0 + y 0) = 0 := by simp [α, hα0]
      rw [h0', zero_add]
      exact (Fintype.sum_equiv e _ _ fun i => by simp [α, e, Fin.succ_ne_zero]).symm
    · have hα0_pos : 0 < α0 := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hc_nn (Sum.inl j)) (Ne.symm hα0)
      let β : Fin (m + 1) → ℝ := fun j => α0⁻¹ * c (Sum.inl j)
      have hβ_nn : ∀ j, 0 ≤ β j := fun j => mul_nonneg (inv_nonneg.mpr hα0_pos.le) (hc_nn (Sum.inl j))
      have hβ_sum : ∑ j, β j = 1 := by
        dsimp only [β]; rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hα0
      refine ⟨α, β, hα_nn, hβ_nn, hα_sum, hβ_sum, ?_⟩
      rw [hL_eq, ← hc_eq, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have h0' : α 0 • (v 0 + y 0) = α0 • v 0 := by simp [α, hy0]
      have hrest : ∑ i : Fin k, α i.succ • (v i.succ + y i.succ) =
          ∑ i : {i : Fin (k + 1) // i ≠ 0}, c (Sum.inr i) • (v i.val + y i.val) :=
        Fintype.sum_equiv e _ _ fun i => by simp [α, e, Fin.succ_ne_zero]
      have hleft : ∑ j : Fin (m + 1), c (Sum.inl j) • (v 0 + s • w j) =
          α0 • v 0 + (α0 * s) • ∑ j : Fin (m + 1), β j • w j := by
        simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
        congr 1
        dsimp only [β]
        simp_rw [Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun j _ => by congr 1; field_simp
      rw [hleft, ← hrest, Fin.sum_univ_succ (f := fun i => α i • (v i + y i)), h0']; abel
  · rintro ⟨α, β, hα_nn, hβ_nn, hα_sum, hβ_sum, rfl⟩
    let c : Fin (m + 1) ⊕ {i : Fin (k + 1) // i ≠ 0} → ℝ :=
      Sum.elim (fun j => α 0 * β j) (fun i => α i.val)
    have hc_nn : ∀ q, 0 ≤ c q := fun q => by
      cases q with
      | inl j => exact mul_nonneg (hα_nn 0) (hβ_nn j)
      | inr i => exact hα_nn i.val
    have hc_sum : ∑ q, c q = 1 := by
      rw [Fintype.sum_sum_type]
      simp only [c, Sum.elim_inl, Sum.elim_inr]
      have h1 : ∑ j : Fin (m + 1), α 0 * β j = α 0 := by rw [← Finset.mul_sum, hβ_sum, mul_one]
      have h2 : ∑ i : {i : Fin (k + 1) // i ≠ 0}, α i.val = ∑ i : Fin k, α i.succ :=
        (Fintype.sum_equiv e _ _ fun i => rfl).symm
      rw [h1, h2, ← Fin.sum_univ_succ]; exact hα_sum
    refine (mem_convexHull_range_iff_weights_fintype _).mpr ⟨c, hc_nn, hc_sum, ?_⟩
    rw [Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr]
    have hL_eq : ∑ i : Fin (k + 1), α i * lam i = α 0 * s := by
      dsimp only [lam]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    have hleft : ∑ j : Fin (m + 1), (α 0 * β j) • (v 0 + s • w j) =
        α 0 • v 0 + (α 0 * s) • ∑ j : Fin (m + 1), β j • w j := by
      simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum, hβ_sum, mul_one]
      congr 1; simp_rw [Finset.smul_sum, smul_smul]; exact Finset.sum_congr rfl fun j _ => by congr 1; ring
    have hrest : ∑ i : {i : Fin (k + 1) // i ≠ 0}, α i.val • (v i.val + y i.val) =
        ∑ i : Fin k, α i.succ • (v i.succ + y i.succ) :=
      (Fintype.sum_equiv e _ _ fun i => rfl).symm
    rw [hL_eq, hleft, hrest, Fin.sum_univ_succ (f := fun i => α i • (v i + y i)), hy0, add_zero]; abel
end OrthoDev
end
section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace OrthoDev

-- 在归纳步骤中使用双尺度剖分引理。
set_option maxHeartbeats 5000000 in
theorem two_scale_eventually_dissectable [Fact ORTHO_R3.H1] {d n ℓ : ℕ}
    (Γ : Fin (ℓ + 1) → Finset (Fin (n + 1)))
    (hne : ∀ i, (Γ i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j))
    (hcov : ∀ u : Fin (n + 1), ∃ i, u ∈ Γ i)
    (t : ℕ → ℝ) (ht_pos : ∀ j, 0 < t j) (ht_lim : Tendsto t atTop (𝓝 0))
    (v : ℕ → Fin (n + 1) → E d)
    (b : Fin (ℓ + 1) → E d) (c : Fin (n + 1) → E d)
    (hv_cluster_lim : ∀ i, ∀ x ∈ Γ i, Tendsto (fun j => v j x) atTop (𝓝 (b i)))
    (hv_diff_lim : ∀ i, ∀ x ∈ Γ i, ∀ y ∈ Γ i,
      Tendsto (fun j => (t j)⁻¹ • (v j x - v j y)) atTop (𝓝 (c x - c y)))
    (c_ord : ∀ i, ∃ e : Fin (Γ i).card ≃ {x // x ∈ Γ i},
      (∀ k : Fin ((Γ i).card - 1),
        c (e ⟨k.val + 1, by omega⟩).val - c (e ⟨k.val, by omega⟩).val ≠ 0) ∧
      (∀ k₁ k₂ : Fin ((Γ i).card - 1), k₁ ≠ k₂ →
        ⟪c (e ⟨k₁.val + 1, by omega⟩).val - c (e ⟨k₁.val, by omega⟩).val,
         c (e ⟨k₂.val + 1, by omega⟩).val - c (e ⟨k₂.val, by omega⟩).val⟫ = 0))
    (hb_aff : AffineIndependent ℝ b)
    (hb_orth : ∀ i j : Fin ℓ, i ≠ j →
      ⟪b i.succ - b i.castSucc, b j.succ - b j.castSucc⟫ = 0)
    (hb_ne : ∀ i : Fin ℓ, b i.succ - b i.castSucc ≠ 0)
    (hcc_orth : ∀ i₁ i₂, i₁ ≠ i₂ →
      ∀ x₁ ∈ Γ i₁, ∀ y₁ ∈ Γ i₁, ∀ x₂ ∈ Γ i₂, ∀ y₂ ∈ Γ i₂,
        ⟪c x₁ - c y₁, c x₂ - c y₂⟫ = 0)
    (hcb_orth : ∀ i, ∀ x ∈ Γ i, ∀ y ∈ Γ i, ∀ i₁ i₂,
      ⟪c x - c y, b i₁ - b i₂⟫ = 0)
    (hv_aff : ∀ᶠ j in atTop, AffineIndependent ℝ (v j)) :
    ∀ᶠ j in atTop, HasRelOrthoDissection (m := n) (convexHull ℝ (Set.range (v j))) := by
  exact (Fact.out (p := ORTHO_R3.H1)) Γ hne hdisj hcov t ht_pos ht_lim v b c
    hv_cluster_lim hv_diff_lim c_ord hb_aff hb_orth hb_ne hcc_orth hcb_orth hv_aff
end OrthoDev
end
section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace OrthoDev
set_option maxHeartbeats 5000000 in
lemma LatticePath.exists_fst_eq {k m : ℕ} (γ : LatticePath k m) (i : Fin (k + 1)) :
    ∃ r : Fin (k + m + 1), (γ.pt r).1 = i := by
  have h0 : (γ.pt ⟨0, by omega⟩).1.val = 0 := by rw [γ.start_eq]
  have hlast : (γ.pt ⟨k + m, by omega⟩).1.val = k := by rw [γ.end_eq]
  have hstep : ∀ (r : ℕ) (hr : r < k + m),
      (γ.pt ⟨r + 1, by omega⟩).1.val = (γ.pt ⟨r, by omega⟩).1.val ∨
      (γ.pt ⟨r + 1, by omega⟩).1.val = (γ.pt ⟨r, by omega⟩).1.val + 1 := by
    intro r hr
    rcases γ.step_valid ⟨r, hr⟩ with ⟨hf, _⟩ | ⟨hf, _⟩
    · exact Or.inr hf
    · exact Or.inl hf
  have hreach : ∀ (n : ℕ) (hn : n ≤ k + m) (t : ℕ),
      t ≤ (γ.pt ⟨n, by omega⟩).1.val → ∃ r : Fin (k + m + 1), r.val ≤ n ∧ (γ.pt r).1.val = t := by
    intro n
    induction n with
    | zero =>
      intro hn t ht
      have ht0 : t = 0 := by omega
      exact ⟨⟨0, by omega⟩, le_rfl, by rw [h0, ht0]⟩
    | succ n ih =>
      intro hn t ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · exact ⟨⟨n + 1, by omega⟩, le_rfl, rfl⟩
      · rcases hstep n (by omega) with heq | hinc
        · obtain ⟨r, hrle, hreq⟩ := ih (by omega) t (by omega)
          exact ⟨r, by omega, hreq⟩
        · obtain ⟨r, hrle, hreq⟩ := ih (by omega) t (by omega)
          exact ⟨r, by omega, hreq⟩
  obtain ⟨r, _, hreq⟩ := hreach (k + m) le_rfl i.val (by omega)
  exact ⟨r, Fin.ext hreq⟩
set_option maxHeartbeats 5000000 in
lemma LatticePath.snd_le_of_fst_lt {k m : ℕ} (γ : LatticePath k m)
    {r₁ r₂ : Fin (k + m + 1)} (h : (γ.pt r₁).1 < (γ.pt r₂).1) :
    (γ.pt r₁).2 ≤ (γ.pt r₂).2 := by
  by_contra hlt
  push Not at hlt
  rcases le_or_gt r₁ r₂ with hle | hgt
  · exact (not_lt.mpr (γ.snd_mono hle)) hlt
  · exact (not_lt.mpr (γ.fst_mono hgt.le)) h
end OrthoDev
end
section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace OrthoDev
set_option maxHeartbeats 5000000 in
theorem coning_face_dissection {d : ℕ}
    (v : Fin (d + 1) → E d) (hv : AffineIndependent ℝ v)
    (G : Finset (Fin (d + 1))) (hG : G.Nonempty)
    (w : Fin (d + 1) → ℝ)
    (hw_pos : ∀ i ∈ G, 0 < w i)
    (hw_zero : ∀ i ∉ G, w i = 0)
    (hw_sum : ∑ i, w i = 1) :
    let c : E d := ∑ i, w i • v i
    (∀ i ∈ G, AffineIndependent ℝ (Function.update v i c)) ∧
    (⋃ i ∈ G, convexHull ℝ (Set.range (Function.update v i c))) = convexHull ℝ (Set.range v) ∧
    (∀ i₁ ∈ G, ∀ i₂ ∈ G, i₁ ≠ i₂ →
      Disjoint (interior (convexHull ℝ (Set.range (Function.update v i₁ c))))
               (interior (convexHull ℝ (Set.range (Function.update v i₂ c))))) := by
  intro c
  have hc_mem : c ∈ convexHull ℝ (Set.range v) :=
    (mem_convexHull_range_iff_weights_fintype v).mpr
      ⟨w, fun i => if hi : i ∈ G then (hw_pos i hi).le else (hw_zero i hi).ge, hw_sum, rfl⟩
  have hv_uniq : ∀ (a b : Fin (d + 1) → ℝ),
      ∑ i, a i = 1 → ∑ i, b i = 1 → ∑ i, a i • v i = ∑ i, b i • v i → ∀ i, a i = b i := by
    intro a b ha hb heq i
    have hs : ∑ j, (a j - b j) = 0 := by rw [Finset.sum_sub_distrib, ha, hb, sub_self]
    have hvs : Finset.univ.weightedVSub v (fun j => a j - b j) = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hs (0 : E d)]
      simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, sub_smul,
        Finset.sum_sub_distrib, heq, sub_self]
    exact sub_eq_zero.mp ((affineIndependent_iff_of_fintype ℝ v).mp hv (fun j => a j - b j) hs hvs i)
  have hexpand : ∀ (i : Fin (d + 1)) (α : Fin (d + 1) → ℝ),
      ∑ j, α j • Function.update v i c j =
        ∑ j, (if j = i then α i * w i else α j + α i * w j) • v j := by
    intro i α
    have hc_eq : α i • c = ∑ j, (α i * w j) • v j := by
      dsimp only [c]; simp_rw [Finset.smul_sum, smul_smul]
    rw [← Finset.add_sum_erase _ (fun j => α j • Function.update v i c j) (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j =>
          (if j = i then α i * w i else α j + α i * w j) • v j) (Finset.mem_univ i)]
    simp only [Function.update_self, ↓reduceIte, hc_eq]
    rw [← Finset.add_sum_erase _ (fun j => (α i * w j) • v j) (Finset.mem_univ i)]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [Function.update_of_ne hji, hji, ↓reduceIte, add_smul]
    abel
  have haff : ∀ i ∈ G, AffineIndependent ℝ (Function.update v i c) := by
    intro i hi
    refine (affineIndependent_iff_of_fintype ℝ _).mpr fun α hsum hvs => ?_
    have hvsum : ∑ j, (if j = i then α i * w i else α j + α i * w j) • v j = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum (0 : E d)] at hvs
      simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero] at hvs
      rwa [hexpand] at hvs
    have hcsum : ∑ j, (if j = i then α i * w i else α j + α i * w j) = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hrest : ∑ j ∈ Finset.univ.erase i, (if j = i then α i * w i else α j + α i * w j) =
          (∑ j ∈ Finset.univ.erase i, α j) + α i * (∑ j ∈ Finset.univ.erase i, w j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]
      have h1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
      rw [hsum] at h1; rw [hw_sum] at h2
      linear_combination h1 + α i * h2
    have hzero := (affineIndependent_iff_of_fintype ℝ v).mp hv _ hcsum (by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hcsum (0 : E d)]
      simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero]; exact hvsum)
    have hαi : α i = 0 := by
      have hi0 : α i * w i = 0 := by simpa using hzero i
      exact (mul_eq_zero.mp hi0).resolve_right (hw_pos i hi).ne'
    intro j
    by_cases hji : j = i
    · exact hji ▸ hαi
    · have hj0 : α j + α i * w j = 0 := by simpa [hji] using hzero j
      rwa [hαi, zero_mul, add_zero] at hj0
  have hcov : (⋃ i ∈ G, convexHull ℝ (Set.range (Function.update v i c))) = convexHull ℝ (Set.range v) := by
    ext x; constructor
    · simp only [Set.mem_iUnion]
      rintro ⟨i, _, hx⟩
      refine convexHull_min ?_ (convex_convexHull ℝ _) hx
      rintro _ ⟨j, rfl⟩
      by_cases hji : j = i
      · subst hji; simpa using hc_mem
      · simpa [Function.update_of_ne hji] using subset_convexHull ℝ (Set.range v) ⟨j, rfl⟩
    · intro hx
      obtain ⟨α, hα_nn, hα_sum, rfl⟩ := (mem_convexHull_range_iff_weights_fintype v).mp hx
      obtain ⟨i₀, hi₀, hmin⟩ := G.exists_min_image (fun i => α i / w i) hG
      let t : ℝ := α i₀ / w i₀
      have ht_nn : 0 ≤ t := div_nonneg (hα_nn i₀) (hw_pos i₀ hi₀).le
      let β : Fin (d + 1) → ℝ := fun j => if j = i₀ then t else α j - t * w j
      have hβ_nn : ∀ j, 0 ≤ β j := fun j => by
        dsimp only [β]
        split_ifs with hji
        · exact ht_nn
        · by_cases hjG : j ∈ G
          · have hle : t ≤ α j / w j := hmin j hjG
            have : t * w j ≤ α j := (le_div_iff₀ (hw_pos j hjG)).mp hle
            linarith
          · rw [hw_zero j hjG, mul_zero, sub_zero]; exact hα_nn j
      have hβ_sum : ∑ j, β j = 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ j ∈ Finset.univ.erase i₀, β j =
            (∑ j ∈ Finset.univ.erase i₀, α j) - t * (∑ j ∈ Finset.univ.erase i₀, w j) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j hj => by simp [β, Finset.ne_of_mem_erase hj]
        rw [hrest]; simp only [β, ↓reduceIte]
        have h1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i₀)
        have h2 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)
        have ht_mul : t * w i₀ = α i₀ := div_mul_cancel₀ (α i₀) (hw_pos i₀ hi₀).ne'
        nlinarith
      have hβ_eq : ∑ j, β j • Function.update v i₀ c j = ∑ j, α j • v j := by
        rw [hexpand]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        by_cases hji : j = i₀
        · subst hji; simp [β, t, div_mul_cancel₀ _ (hw_pos j hi₀).ne']
        · simp [β, hji]
      exact Set.mem_biUnion hi₀ ((mem_convexHull_range_iff_weights_fintype _).mpr ⟨β, hβ_nn, hβ_sum, hβ_eq⟩)
  have hdisj : ∀ i₁ ∈ G, ∀ i₂ ∈ G, i₁ ≠ i₂ →
      Disjoint (interior (convexHull ℝ (Set.range (Function.update v i₁ c))))
               (interior (convexHull ℝ (Set.range (Function.update v i₂ c)))) := by
    intro i₁ hi₁ i₂ hi₂ hne
    refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
    have hx1_pos : ∃ β₁ : Fin (d + 1) → ℝ, (∀ j, 0 < β₁ j) ∧ ∑ j, β₁ j = 1 ∧
        ∑ j, β₁ j • Function.update v i₁ c j = x :=
      ⟨baryCoord _ (haff i₁ hi₁) x,
        (mem_interior_simplex_iff (haff i₁ hi₁)).mp hx1,
        sum_baryCoord _ (haff i₁ hi₁) x,
        baryCoord_comb _ (haff i₁ hi₁) x⟩
    have hx2_pos : ∃ β₂ : Fin (d + 1) → ℝ, (∀ j, 0 < β₂ j) ∧ ∑ j, β₂ j = 1 ∧
        ∑ j, β₂ j • Function.update v i₂ c j = x :=
      ⟨baryCoord _ (haff i₂ hi₂) x,
        (mem_interior_simplex_iff (haff i₂ hi₂)).mp hx2,
        sum_baryCoord _ (haff i₂ hi₂) x,
        baryCoord_comb _ (haff i₂ hi₂) x⟩
    obtain ⟨β₁, hβ₁_pos, hβ₁_sum, hβ₁_eq⟩ := hx1_pos
    obtain ⟨β₂, hβ₂_pos, hβ₂_sum, hβ₂_eq⟩ := hx2_pos
    let α₁ : Fin (d + 1) → ℝ := fun j => if j = i₁ then β₁ i₁ * w i₁ else β₁ j + β₁ i₁ * w j
    let α₂ : Fin (d + 1) → ℝ := fun j => if j = i₂ then β₂ i₂ * w i₂ else β₂ j + β₂ i₂ * w j
    have hα₁_sum : ∑ j, α₁ j = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
      have hrest : ∑ j ∈ Finset.univ.erase i₁, α₁ j =
          (∑ j ∈ Finset.univ.erase i₁, β₁ j) + β₁ i₁ * (∑ j ∈ Finset.univ.erase i₁, w j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj => by simp [α₁, Finset.ne_of_mem_erase hj]
      rw [hrest]; simp only [α₁, ↓reduceIte]
      have h1 := Finset.add_sum_erase Finset.univ β₁ (Finset.mem_univ i₁)
      have h2 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₁)
      rw [hβ₁_sum] at h1; rw [hw_sum] at h2
      linear_combination h1 + β₁ i₁ * h2
    have hα₂_sum : ∑ j, α₂ j = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₂)]
      have hrest : ∑ j ∈ Finset.univ.erase i₂, α₂ j =
          (∑ j ∈ Finset.univ.erase i₂, β₂ j) + β₂ i₂ * (∑ j ∈ Finset.univ.erase i₂, w j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj => by simp [α₂, Finset.ne_of_mem_erase hj]
      rw [hrest]; simp only [α₂, ↓reduceIte]
      have h1 := Finset.add_sum_erase Finset.univ β₂ (Finset.mem_univ i₂)
      have h2 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₂)
      rw [hβ₂_sum] at h1; rw [hw_sum] at h2
      linear_combination h1 + β₂ i₂ * h2
    have hα_eq : ∀ j, α₁ j = α₂ j := hv_uniq α₁ α₂ hα₁_sum hα₂_sum
      (by rw [← hexpand i₁ β₁, ← hexpand i₂ β₂, hβ₁_eq, hβ₂_eq])
    have heq1 : β₁ i₁ * w i₁ = β₂ i₁ + β₂ i₂ * w i₁ := by simpa [α₁, α₂, hne] using hα_eq i₁
    have heq2 : β₁ i₂ + β₁ i₁ * w i₂ = β₂ i₂ * w i₂ := by simpa [α₁, α₂, hne.symm] using hα_eq i₂
    have h1 : β₂ i₂ < β₁ i₁ := by
      have : β₂ i₂ * w i₁ < β₁ i₁ * w i₁ := by linarith [hβ₁_pos i₁, hβ₂_pos i₁]
      exact lt_of_mul_lt_mul_right this (hw_pos i₁ hi₁).le
    have h2 : β₁ i₁ < β₂ i₂ := by
      have : β₁ i₁ * w i₂ < β₂ i₂ * w i₂ := by linarith [hβ₁_pos i₂, hβ₂_pos i₂]
      exact lt_of_mul_lt_mul_right this (hw_pos i₂ hi₂).le
    linarith
  exact ⟨haff, hcov, hdisj⟩
end OrthoDev
end
section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace OrthoDev
def Hyp (k : ℕ) : Prop :=
  ∀ {d : ℕ} (v : Fin (k + 1) → E d), AffineIndependent ℝ v →
    HasRelOrthoDissection (m := k) (convexHull ℝ (Set.range v))
set_option maxHeartbeats 5000000 in
lemma intrinsicInterior_eq_interior_of_span_top {d : ℕ} {S : Set (E d)}
    (ht : affineSpan ℝ S = ⊤) :
    intrinsicInterior ℝ S = interior S := by
  ext x
  constructor
  · rintro ⟨⟨y, hy⟩, hy_int, rfl⟩
    rw [mem_interior_iff_mem_nhds] at hy_int ⊢
    let e : (affineSpan ℝ S) ≃ₜ E d :=
      { toFun := Subtype.val
        invFun := fun z => ⟨z, by rw [ht]; trivial⟩
        left_inv := fun z => Subtype.ext rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := Continuous.subtype_mk continuous_id (fun x => by rw [ht]; trivial) }
    rw [← Filter.mem_map] at hy_int
    have hmap : Filter.map Subtype.val (𝓝 (⟨y, hy⟩ : affineSpan ℝ S)) = 𝓝 y := by
      simpa [e] using e.map_nhds_eq ⟨y, hy⟩
    rw [hmap] at hy_int
    exact Filter.mem_of_superset hy_int fun z hz => by
      simpa using hz
  · intro hx
    refine ⟨⟨x, by rw [ht]; trivial⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds] at hx ⊢
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds hx
set_option maxHeartbeats 5000000 in
lemma hasRelOrthoDissection_of_coning_face {d : ℕ}
    (v : Fin (d + 1) → E d) (hv : AffineIndependent ℝ v)
    (G : Finset (Fin (d + 1))) (hG : G.Nonempty)
    (w : Fin (d + 1) → ℝ)
    (hw_pos : ∀ i ∈ G, 0 < w i)
    (hw_zero : ∀ i ∉ G, w i = 0)
    (hw_sum : ∑ i, w i = 1)
    (hpieces : ∀ i ∈ G, HasRelOrthoDissection (m := d)
      (convexHull ℝ (Set.range (Function.update v i (∑ j, w j • v j))))) :
    HasRelOrthoDissection (m := d) (convexHull ℝ (Set.range v)) := by
  let c : E d := ∑ j, w j • v j
  obtain ⟨haff, hcov, hdisj⟩ := coning_face_dissection v hv G hG w hw_pos hw_zero hw_sum
  have hspan_v : affineSpan ℝ (Set.range v) = ⊤ :=
    hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E])
  have hspan_upd : ∀ i ∈ G, affineSpan ℝ (Set.range (Function.update v i c)) = ⊤ := fun i hi =>
    (haff i hi).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E])
  let e : Fin G.card ≃ {i // i ∈ G} := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  let S : Fin G.card → Set (E d) := fun r =>
    convexHull ℝ (Set.range (Function.update v (e r).1 c))
  refine hasRelOrthoDissection_of_cover_disjoint (m := d) S ?_ ?_ ?_ ?_
  · intro r
    rw [affineSpan_convexHull, hspan_upd (e r).1 (e r).2, AffineSubspace.direction_top]
    simp [E]
  · ext x; simp only [Set.mem_iUnion, S]
    constructor
    · rintro ⟨r, hx⟩
      rw [← hcov]; exact Set.mem_biUnion (e r).2 hx
    · intro hx
      rw [← hcov] at hx
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨e.symm ⟨i, hi⟩, by simpa using hxi⟩
  · intro r₁ r₂ hne
    have hval_ne : (e r₁).1 ≠ (e r₂).1 := fun h => hne (e.injective (Subtype.ext h))
    rw [intrinsicInterior_eq_interior_of_span_top (by rw [affineSpan_convexHull, hspan_upd (e r₁).1 (e r₁).2]),
        intrinsicInterior_eq_interior_of_span_top (by rw [affineSpan_convexHull, hspan_upd (e r₂).1 (e r₂).2])]
    exact hdisj (e r₁).1 (e r₁).2 (e r₂).1 (e r₂).2 hval_ne
  · intro r
    exact hpieces (e r).1 (e r).2
set_option maxHeartbeats 5000000 in
lemma hasRelOrthoDissection_translate_iff {d m : ℕ} (t : E d) (S : Set (E d)) :
    HasRelOrthoDissection (m := m) ((fun x => x + t) '' S) ↔
      HasRelOrthoDissection (m := m) S := by
  let f : E d ≃ᵃⁱ[ℝ] E d := AffineIsometryEquiv.vaddConst ℝ t
  have hfeq : (fun x : E d => x + t) = (f : E d → E d) := by
    ext x; simp [f, add_comm]
  have hf_img : (fun x => x + t) '' S = f '' S := by rw [hfeq]
  have hortho_map : ∀ (g : E d ≃ᵃⁱ[ℝ] E d) (u : Fin (m + 1) → E d),
      IsOrthoschemeIn m (convexHull ℝ (Set.range u)) →
      IsOrthoschemeIn m (convexHull ℝ (Set.range (g ∘ u))) := by
    intro g u ⟨w, hne, horth, hweq⟩
    refine ⟨g ∘ w, ?_, ?_, ?_⟩
    · intro i
      intro hzero
      have heq : g (w i.succ) = g (w i.castSucc) := sub_eq_zero.mp hzero
      have hw : w i.succ = w i.castSucc := g.injective heq
      exact hne i (sub_eq_zero.mpr hw)
    · intro i j hij
      have hli : (g ∘ w) i.succ - (g ∘ w) i.castSucc =
          g.linearIsometryEquiv (w i.succ - w i.castSucc) := by
        simpa [vsub_eq_sub] using (g.map_vsub (w i.succ) (w i.castSucc)).symm
      have hlj : (g ∘ w) j.succ - (g ∘ w) j.castSucc =
          g.linearIsometryEquiv (w j.succ - w j.castSucc) := by
        simpa [vsub_eq_sub] using (g.map_vsub (w j.succ) (w j.castSucc)).symm
      rw [hli, hlj, g.linearIsometryEquiv.inner_map_map]
      exact horth i j hij
    · have himg : convexHull ℝ (Set.range (g ∘ w)) = g '' convexHull ℝ (Set.range w) := by
        rw [Set.range_comp]
        exact (g.toAffineEquiv.toAffineMap.image_convexHull (Set.range w)).symm
      rw [himg, ← hweq, Set.range_comp]
      exact (g.toAffineEquiv.toAffineMap.image_convexHull (Set.range u)).symm
  have hmem_ii : ∀ (g : E d ≃ᵃⁱ[ℝ] E d) (A : Set (E d)),
      g '' intrinsicInterior ℝ A ⊆ intrinsicInterior ℝ (g '' A) := by
    rintro g A _ ⟨x, hx, rfl⟩
    obtain ⟨⟨y, hy⟩, hy_int, rfl⟩ := hx
    have hgy : g y ∈ affineSpan ℝ (g '' A) := by
      have : affineSpan ℝ (g '' A) = (affineSpan ℝ A).map g.toAffineEquiv.toAffineMap :=
        (AffineSubspace.map_span g.toAffineEquiv.toAffineMap A).symm
      rw [this]; exact ⟨y, hy, rfl⟩
    refine ⟨⟨g y, hgy⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds] at hy_int ⊢
    let hmap : affineSpan ℝ (g '' A) → affineSpan ℝ A := fun z => ⟨g.symm z.1, by
      have hsp : affineSpan ℝ (g '' A) = (affineSpan ℝ A).map g.toAffineEquiv.toAffineMap :=
        (AffineSubspace.map_span g.toAffineEquiv.toAffineMap A).symm
      have hz : z.1 ∈ (affineSpan ℝ A).map g.toAffineEquiv.toAffineMap := hsp ▸ z.2
      obtain ⟨w, hw, hwz⟩ := hz
      have : g.symm z.1 = w := by rw [← hwz]; exact g.symm_apply_apply w
      rwa [this]⟩
    have hcont : Continuous hmap :=
      Continuous.subtype_mk (g.symm.continuous.comp continuous_subtype_val) _
    have hpre : hmap ⁻¹' (Subtype.val ⁻¹' A) ∈ 𝓝 (⟨g y, hgy⟩ : affineSpan ℝ (g '' A)) :=
      (hcont.continuousAt (x := ⟨g y, hgy⟩)).preimage_mem_nhds
        (by simpa [hmap, g.symm_apply_apply] using hy_int)
    exact Filter.mem_of_superset hpre fun z hz => ⟨g.symm z.1, hz, g.apply_symm_apply z.1⟩
  have hdisj_img : ∀ (g : E d ≃ᵃⁱ[ℝ] E d) (A B : Set (E d)),
      Disjoint (intrinsicInterior ℝ A) (intrinsicInterior ℝ B) →
      Disjoint (intrinsicInterior ℝ (g '' A)) (intrinsicInterior ℝ (g '' B)) := by
    intro g A B h
    refine Set.disjoint_left.mpr fun z hza hzb => ?_
    have h1 : g.symm z ∈ intrinsicInterior ℝ A := by
      have := hmem_ii g.symm (g '' A) ⟨z, hza, rfl⟩
      simpa [Set.image_image] using this
    have h2 : g.symm z ∈ intrinsicInterior ℝ B := by
      have := hmem_ii g.symm (g '' B) ⟨z, hzb, rfl⟩
      simpa [Set.image_image] using this
    exact Set.disjoint_left.mp h h1 h2
  constructor
  · rintro ⟨k, T, hortho, haff, hcov, hdisj⟩
    refine ⟨k, fun i => f.symm ∘ T i, ?_, ?_, ?_, ?_⟩
    · intro i; exact hortho_map f.symm (T i) (hortho i)
    · intro i; exact f.symm.toAffineEquiv.affineIndependent_iff.mpr (haff i)
    · have : (⋃ i, convexHull ℝ (Set.range (f.symm ∘ T i))) =
          f.symm '' (⋃ i, convexHull ℝ (Set.range (T i))) := by
        rw [Set.image_iUnion]
        refine Set.iUnion_congr fun i => ?_
        rw [Set.range_comp]
        exact (f.symm.toAffineEquiv.toAffineMap.image_convexHull (Set.range (T i))).symm
      rw [this, hcov, hf_img, Set.image_image]; simp
    · intro i j hne
      have hi : convexHull ℝ (Set.range (f.symm ∘ T i)) =
          f.symm '' convexHull ℝ (Set.range (T i)) := by
        rw [Set.range_comp]
        exact (f.symm.toAffineEquiv.toAffineMap.image_convexHull (Set.range (T i))).symm
      have hj : convexHull ℝ (Set.range (f.symm ∘ T j)) =
          f.symm '' convexHull ℝ (Set.range (T j)) := by
        rw [Set.range_comp]
        exact (f.symm.toAffineEquiv.toAffineMap.image_convexHull (Set.range (T j))).symm
      rw [hi, hj]
      exact hdisj_img f.symm _ _ (hdisj i j hne)
  · rintro ⟨k, T, hortho, haff, hcov, hdisj⟩
    refine ⟨k, fun i => f ∘ T i, ?_, ?_, ?_, ?_⟩
    · intro i; exact hortho_map f (T i) (hortho i)
    · intro i; exact f.toAffineEquiv.affineIndependent_iff.mpr (haff i)
    · have : (⋃ i, convexHull ℝ (Set.range (f ∘ T i))) =
          f '' (⋃ i, convexHull ℝ (Set.range (T i))) := by
        rw [Set.image_iUnion]
        refine Set.iUnion_congr fun i => ?_
        rw [Set.range_comp]
        exact (f.toAffineEquiv.toAffineMap.image_convexHull (Set.range (T i))).symm
      rw [this, hcov, hf_img]
    · intro i j hne
      have hi : convexHull ℝ (Set.range (f ∘ T i)) =
          f '' convexHull ℝ (Set.range (T i)) := by
        rw [Set.range_comp]
        exact (f.toAffineEquiv.toAffineMap.image_convexHull (Set.range (T i))).symm
      have hj : convexHull ℝ (Set.range (f ∘ T j)) =
          f '' convexHull ℝ (Set.range (T j)) := by
        rw [Set.range_comp]
        exact (f.toAffineEquiv.toAffineMap.image_convexHull (Set.range (T j))).symm
      rw [hi, hj]
      exact hdisj_img f _ _ (hdisj i j hne)
end OrthoDev
end
section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace OrthoDev
set_option maxHeartbeats 5000000 in
lemma hasRelOrthoDissection_isometry_iff {d m : ℕ} (g : E d ≃ᵃⁱ[ℝ] E d) (S : Set (E d)) :
    HasRelOrthoDissection (m := m) (g '' S) ↔ HasRelOrthoDissection (m := m) S := by
  have hortho_map : ∀ (h : E d ≃ᵃⁱ[ℝ] E d) (u : Fin (m + 1) → E d),
      IsOrthoschemeIn m (convexHull ℝ (Set.range u)) →
      IsOrthoschemeIn m (convexHull ℝ (Set.range (h ∘ u))) := by
    intro h u ⟨w, hne, horth, hweq⟩
    refine ⟨h ∘ w, ?_, ?_, ?_⟩
    · intro i hzero
      exact hne i (sub_eq_zero.mpr (h.injective (sub_eq_zero.mp hzero)))
    · intro i j hij
      have hli : (h ∘ w) i.succ - (h ∘ w) i.castSucc =
          h.linearIsometryEquiv (w i.succ - w i.castSucc) := by
        simpa [vsub_eq_sub] using (h.map_vsub (w i.succ) (w i.castSucc)).symm
      have hlj : (h ∘ w) j.succ - (h ∘ w) j.castSucc =
          h.linearIsometryEquiv (w j.succ - w j.castSucc) := by
        simpa [vsub_eq_sub] using (h.map_vsub (w j.succ) (w j.castSucc)).symm
      rw [hli, hlj, h.linearIsometryEquiv.inner_map_map]
      exact horth i j hij
    · have himg : convexHull ℝ (Set.range (h ∘ w)) = h '' convexHull ℝ (Set.range w) := by
        rw [Set.range_comp]
        exact (h.toAffineEquiv.toAffineMap.image_convexHull (Set.range w)).symm
      rw [himg, ← hweq, Set.range_comp]
      exact (h.toAffineEquiv.toAffineMap.image_convexHull (Set.range u)).symm
  have hmem_ii : ∀ (h : E d ≃ᵃⁱ[ℝ] E d) (A : Set (E d)),
      h '' intrinsicInterior ℝ A ⊆ intrinsicInterior ℝ (h '' A) := by
    rintro h A _ ⟨x, hx, rfl⟩
    obtain ⟨⟨y, hy⟩, hy_int, rfl⟩ := hx
    have hgy : h y ∈ affineSpan ℝ (h '' A) := by
      have : affineSpan ℝ (h '' A) = (affineSpan ℝ A).map h.toAffineEquiv.toAffineMap :=
        (AffineSubspace.map_span h.toAffineEquiv.toAffineMap A).symm
      rw [this]; exact ⟨y, hy, rfl⟩
    refine ⟨⟨h y, hgy⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds] at hy_int ⊢
    let hmap : affineSpan ℝ (h '' A) → affineSpan ℝ A := fun z => ⟨h.symm z.1, by
      have hsp : affineSpan ℝ (h '' A) = (affineSpan ℝ A).map h.toAffineEquiv.toAffineMap :=
        (AffineSubspace.map_span h.toAffineEquiv.toAffineMap A).symm
      have hz : z.1 ∈ (affineSpan ℝ A).map h.toAffineEquiv.toAffineMap := hsp ▸ z.2
      obtain ⟨w, hw, hwz⟩ := hz
      have : h.symm z.1 = w := by rw [← hwz]; exact h.symm_apply_apply w
      rwa [this]⟩
    have hcont : Continuous hmap :=
      Continuous.subtype_mk (h.symm.continuous.comp continuous_subtype_val) _
    have hpre : hmap ⁻¹' (Subtype.val ⁻¹' A) ∈ 𝓝 (⟨h y, hgy⟩ : affineSpan ℝ (h '' A)) :=
      (hcont.continuousAt (x := ⟨h y, hgy⟩)).preimage_mem_nhds
        (by simpa [hmap, h.symm_apply_apply] using hy_int)
    exact Filter.mem_of_superset hpre fun z hz => ⟨h.symm z.1, hz, h.apply_symm_apply z.1⟩
  have hdisj_img : ∀ (h : E d ≃ᵃⁱ[ℝ] E d) (A B : Set (E d)),
      Disjoint (intrinsicInterior ℝ A) (intrinsicInterior ℝ B) →
      Disjoint (intrinsicInterior ℝ (h '' A)) (intrinsicInterior ℝ (h '' B)) := by
    intro h A B hd
    refine Set.disjoint_left.mpr fun z hza hzb => ?_
    have h1 : h.symm z ∈ intrinsicInterior ℝ A := by
      have := hmem_ii h.symm (h '' A) ⟨z, hza, rfl⟩
      simpa [Set.image_image] using this
    have h2 : h.symm z ∈ intrinsicInterior ℝ B := by
      have := hmem_ii h.symm (h '' B) ⟨z, hzb, rfl⟩
      simpa [Set.image_image] using this
    exact Set.disjoint_left.mp hd h1 h2
  constructor
  · rintro ⟨k, T, hortho, haff, hcov, hdisj⟩
    refine ⟨k, fun i => g.symm ∘ T i,
      fun i => hortho_map g.symm (T i) (hortho i),
      fun i => g.symm.toAffineEquiv.affineIndependent_iff.mpr (haff i), ?_, ?_⟩
    · have : (⋃ i, convexHull ℝ (Set.range (g.symm ∘ T i))) =
          g.symm '' (⋃ i, convexHull ℝ (Set.range (T i))) := by
        rw [Set.image_iUnion]
        refine Set.iUnion_congr fun i => ?_
        rw [Set.range_comp]
        exact (g.symm.toAffineEquiv.toAffineMap.image_convexHull (Set.range (T i))).symm
      rw [this, hcov, Set.image_image]; simp
    · intro i j hne
      have hi : convexHull ℝ (Set.range (g.symm ∘ T i)) =
          g.symm '' convexHull ℝ (Set.range (T i)) := by
        rw [Set.range_comp]
        exact (g.symm.toAffineEquiv.toAffineMap.image_convexHull (Set.range (T i))).symm
      have hj : convexHull ℝ (Set.range (g.symm ∘ T j)) =
          g.symm '' convexHull ℝ (Set.range (T j)) := by
        rw [Set.range_comp]
        exact (g.symm.toAffineEquiv.toAffineMap.image_convexHull (Set.range (T j))).symm
      rw [hi, hj]; exact hdisj_img g.symm _ _ (hdisj i j hne)
  · rintro ⟨k, T, hortho, haff, hcov, hdisj⟩
    refine ⟨k, fun i => g ∘ T i,
      fun i => hortho_map g (T i) (hortho i),
      fun i => g.toAffineEquiv.affineIndependent_iff.mpr (haff i), ?_, ?_⟩
    · have : (⋃ i, convexHull ℝ (Set.range (g ∘ T i))) =
          g '' (⋃ i, convexHull ℝ (Set.range (T i))) := by
        rw [Set.image_iUnion]
        refine Set.iUnion_congr fun i => ?_
        rw [Set.range_comp]
        exact (g.toAffineEquiv.toAffineMap.image_convexHull (Set.range (T i))).symm
      rw [this, hcov]
    · intro i j hne
      have hi : convexHull ℝ (Set.range (g ∘ T i)) =
          g '' convexHull ℝ (Set.range (T i)) := by
        rw [Set.range_comp]
        exact (g.toAffineEquiv.toAffineMap.image_convexHull (Set.range (T i))).symm
      have hj : convexHull ℝ (Set.range (g ∘ T j)) =
          g '' convexHull ℝ (Set.range (T j)) := by
        rw [Set.range_comp]
        exact (g.toAffineEquiv.toAffineMap.image_convexHull (Set.range (T j))).symm
      rw [hi, hj]; exact hdisj_img g _ _ (hdisj i j hne)
set_option maxHeartbeats 5000000 in
lemma hasRelOrthoDissection_scale_iff {d m : ℕ} {r : ℝ} (hr : r ≠ 0) (S : Set (E d)) :
    HasRelOrthoDissection (m := m) ((fun x => r • x) '' S) ↔ HasRelOrthoDissection (m := m) S := by
  have hscale : ∀ {c : ℝ} (hc : c ≠ 0) (A : Set (E d)),
      HasRelOrthoDissection (m := m) A → HasRelOrthoDissection (m := m) ((fun x => c • x) '' A) := by
    intro c hc A ⟨k, T, hortho, haff, hcov, hdisj⟩
    let L : E d ≃ₗ[ℝ] E d :=
      { toFun := fun x => c • x
        invFun := fun x => c⁻¹ • x
        left_inv := fun x => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        right_inv := fun x => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
        map_add' := fun x y => smul_add c x y
        map_smul' := fun a x => by dsimp only [RingHom.id_apply]; rw [smul_comm] }
    have hL_img : ∀ (B : Set (E d)), (fun x => c • x) '' B = L.toAffineEquiv.toAffineMap '' B :=
      fun _ => rfl
    have hconv_img : ∀ (u : Fin (m + 1) → E d),
        convexHull ℝ (Set.range ((fun x => c • x) ∘ u)) =
          (fun x => c • x) '' convexHull ℝ (Set.range u) := fun u => by
      rw [Set.range_comp, hL_img, hL_img]
      exact (L.toAffineEquiv.toAffineMap.image_convexHull (Set.range u)).symm
    have hmem_ii : ∀ (a : ℝ) (ha : a ≠ 0) (B : Set (E d)),
        (fun x => a • x) '' intrinsicInterior ℝ B ⊆
          intrinsicInterior ℝ ((fun x => a • x) '' B) := by
      rintro a ha B _ ⟨x, hx, rfl⟩
      obtain ⟨⟨y, hy⟩, hy_int, rfl⟩ := hx
      let La : E d ≃ₗ[ℝ] E d :=
        { toFun := fun z => a • z
          invFun := fun z => a⁻¹ • z
          left_inv := fun z => by dsimp only; rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
          right_inv := fun z => by dsimp only; rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
          map_add' := fun z w => smul_add a z w
          map_smul' := fun s z => by dsimp only [RingHom.id_apply]; rw [smul_comm] }
      have hsp : affineSpan ℝ ((fun z => a • z) '' B) =
          (affineSpan ℝ B).map La.toAffineEquiv.toAffineMap :=
        (AffineSubspace.map_span La.toAffineEquiv.toAffineMap B).symm
      have hgy : a • y ∈ affineSpan ℝ ((fun z => a • z) '' B) := by
        rw [hsp]; exact ⟨y, hy, rfl⟩
      refine ⟨⟨a • y, hgy⟩, ?_, rfl⟩
      rw [mem_interior_iff_mem_nhds] at hy_int ⊢
      let hmap : affineSpan ℝ ((fun z => a • z) '' B) → affineSpan ℝ B := fun z => ⟨a⁻¹ • z.1, by
        have hz : z.1 ∈ (affineSpan ℝ B).map La.toAffineEquiv.toAffineMap := hsp ▸ z.2
        obtain ⟨w, hw, hwz⟩ := hz
        have : a⁻¹ • z.1 = w := by rw [← hwz]; change a⁻¹ • (a • w) = w; simp [smul_smul, ha]
        rwa [this]⟩
      have hcont : Continuous hmap :=
        Continuous.subtype_mk (Continuous.smul (continuous_const (y := a⁻¹)) continuous_subtype_val) _
      have hpre : hmap ⁻¹' (Subtype.val ⁻¹' B) ∈
          𝓝 (⟨a • y, hgy⟩ : affineSpan ℝ ((fun z => a • z) '' B)) :=
        (hcont.continuousAt (x := ⟨a • y, hgy⟩)).preimage_mem_nhds
          (by simpa [hmap, smul_smul, ha] using hy_int)
      exact Filter.mem_of_superset hpre fun z hz => ⟨a⁻¹ • z.1, hz, by simp [smul_smul, ha]⟩
    refine ⟨k, fun i => (fun x => c • x) ∘ T i, ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨w, hne, horth, hweq⟩ := hortho i
      refine ⟨(fun x => c • x) ∘ w, ?_, ?_, ?_⟩
      · intro j hzero
        exact hne j (by
          have : c • (w j.succ - w j.castSucc) = 0 := by rwa [smul_sub]
          exact (smul_eq_zero.mp this).resolve_left hc)
      · intro j₁ j₂ hne'
        change ⟪c • w j₁.succ - c • w j₁.castSucc, c • w j₂.succ - c • w j₂.castSucc⟫ = 0
        rw [← smul_sub, ← smul_sub, real_inner_smul_left, real_inner_smul_right, horth j₁ j₂ hne',
          mul_zero, mul_zero]
      · rw [hconv_img, hconv_img, hweq]
    · intro i
      exact L.toAffineEquiv.affineIndependent_iff.mpr (haff i)
    · have : (⋃ i, convexHull ℝ (Set.range ((fun x => c • x) ∘ T i))) =
          (fun x => c • x) '' (⋃ i, convexHull ℝ (Set.range (T i))) := by
        rw [Set.image_iUnion]
        exact Set.iUnion_congr fun i => hconv_img (T i)
      rw [this, hcov]
    · intro i j hne
      rw [hconv_img, hconv_img]
      refine Set.disjoint_left.mpr fun z hza hzb => ?_
      have h1 : c⁻¹ • z ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range (T i))) := by
        have := hmem_ii c⁻¹ (inv_ne_zero hc) ((fun x => c • x) '' convexHull ℝ (Set.range (T i)))
          ⟨z, hza, rfl⟩
        simpa [Set.image_image, smul_smul, hc] using this
      have h2 : c⁻¹ • z ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range (T j))) := by
        have := hmem_ii c⁻¹ (inv_ne_zero hc) ((fun x => c • x) '' convexHull ℝ (Set.range (T j)))
          ⟨z, hzb, rfl⟩
        simpa [Set.image_image, smul_smul, hc] using this
      exact Set.disjoint_left.mp (hdisj i j hne) h1 h2
  constructor
  · intro h
    have := hscale (inv_ne_zero hr) _ h
    simpa [Set.image_image, smul_smul, hr] using this
  · exact hscale hr S
set_option maxHeartbeats 5000000 in
lemma hasRelOrthoDissection_of_cut_edge {d : ℕ}
    (v : Fin (d + 1) → E d) (hv : AffineIndependent ℝ v)
    (i j : Fin (d + 1)) (hij : i ≠ j)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hi : HasRelOrthoDissection (m := d)
      (convexHull ℝ (Set.range (Function.update v i ((1 - θ) • v i + θ • v j)))))
    (hj : HasRelOrthoDissection (m := d)
      (convexHull ℝ (Set.range (Function.update v j ((1 - θ) • v i + θ • v j))))) :
    HasRelOrthoDissection (m := d) (convexHull ℝ (Set.range v)) := by
  let G : Finset (Fin (d + 1)) := {i, j}
  let w : Fin (d + 1) → ℝ := fun k => if k = i then 1 - θ else if k = j then θ else 0
  have hG : G.Nonempty := ⟨i, by simp [G]⟩
  have hw_pos : ∀ k ∈ G, 0 < w k := by
    intro k hk; simp only [G, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simp [w]; linarith
    · simp [w, hij.symm]; linarith
  have hw_zero : ∀ k ∉ G, w k = 0 := by
    intro k hk; simp only [G, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [w, hk.1, hk.2]
  have hw_sum : ∑ k, w k = 1 := by
    have : ∑ k : Fin (d + 1), w k = ∑ k ∈ G, w k :=
      (Finset.sum_subset (Finset.subset_univ G) fun k _ hk => hw_zero k hk).symm
    rw [this, Finset.sum_pair hij]
    simp [w, hij.symm]
  have hc_eq : ∑ k, w k • v k = (1 - θ) • v i + θ • v j := by
    have : ∑ k : Fin (d + 1), w k • v k = ∑ k ∈ G, w k • v k :=
      (Finset.sum_subset (Finset.subset_univ G) fun k _ hk => by simp [hw_zero k hk]).symm
    rw [this, Finset.sum_pair hij]
    simp [w, hij.symm]
  refine hasRelOrthoDissection_of_coning_face v hv G hG w hw_pos hw_zero hw_sum ?_
  intro k hk
  rw [hc_eq]
  simp only [G, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact hi
  · exact hj
def datumSimplex {d : ℕ} (e : E d) (v : Fin (d - 1) → E d) (r : ℝ) :
    Fin (d + 1) → E d :=
  fun k =>
    if h0 : k.val = 0 then 0
    else if h1 : k.val = 1 then r • e
    else v ⟨k.val - 2, by omega⟩
def IsEventuallyDissectable {d : ℕ} (e : E d) (v : Fin (d - 1) → E d) : Prop :=
  ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
    HasRelOrthoDissection (m := d) (convexHull ℝ (Set.range (datumSimplex e v r)))
set_option maxHeartbeats 5000000 in
theorem prop_rays_of_shell {d : ℕ} (hd : 2 ≤ d)
    (e : E d) (v : Fin (d - 1) → E d)
    (a : Fin (d - 1) → ℝ) (ha_pos : ∀ i, 0 < a i)
    (haff_all : ∀ r : ℝ, 0 < r →
      AffineIndependent ℝ (datumSimplex e (fun i => a i • v i) r))
    (hshell : ∀ (θ : Fin (d - 1) → ℝ), (∀ i, 0 < θ i ∧ θ i < 1) →
      ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
        ∀ i : Fin (d - 1),
          let w : Fin (d + 1) → E d := fun k =>
            if k.val = 0 then 0
            else if k.val = 1 then r • e
            else if hlt : k.val - 2 < i.val then (θ ⟨k.val - 2, by omega⟩ * a ⟨k.val - 2, by omega⟩) • v ⟨k.val - 2, by omega⟩
            else a ⟨k.val - 2, by omega⟩ • v ⟨k.val - 2, by omega⟩
          HasRelOrthoDissection (m := d)
            (convexHull ℝ (Set.range (Function.update w ⟨0, by omega⟩ ((θ i * a i) • v i)))))
    (hev : IsEventuallyDissectable e v) :
    IsEventuallyDissectable e (fun i => a i • v i) := by
  have hne : (Finset.univ : Finset (Fin (d - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i_min, _, hi_min⟩ := Finset.univ.exists_min_image a hne
  let κ : ℝ := a i_min / 2
  have hκ_pos : 0 < κ := half_pos (ha_pos i_min)
  let θ : Fin (d - 1) → ℝ := fun i => κ / a i
  have hθ : ∀ i, 0 < θ i ∧ θ i < 1 := fun i => by
    constructor
    · exact div_pos hκ_pos (ha_pos i)
    · rw [div_lt_one (ha_pos i)]
      have hle : a i_min ≤ a i := hi_min i (Finset.mem_univ i)
      dsimp only [κ]; linarith [ha_pos i_min]
  obtain ⟨δ_s, hδ_s, hshell_ev⟩ := hshell θ hθ
  obtain ⟨δ_v, hδ_v, hv_ev⟩ := hev
  refine ⟨min δ_s (κ * δ_v), lt_min hδ_s (mul_pos hκ_pos hδ_v), fun r hr_pos hr_lt => ?_⟩
  have hr_s : r < δ_s := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr_v : r / κ < δ_v := by
    rw [div_lt_iff₀ hκ_pos]
    have := lt_of_lt_of_le hr_lt (min_le_right _ _)
    linarith
  let stage : ℕ → Fin (d + 1) → E d := fun m k =>
    if k.val = 0 then 0
    else if k.val = 1 then r • e
    else if hlt : k.val - 2 < m then
      (θ ⟨k.val - 2, by omega⟩ * a ⟨k.val - 2, by omega⟩) • v ⟨k.val - 2, by omega⟩
    else
      a ⟨k.val - 2, by omega⟩ • v ⟨k.val - 2, by omega⟩
  have hstage_aff : ∀ m : ℕ, AffineIndependent ℝ (stage m) := by
    intro m
    refine (affineIndependent_iff_of_fintype ℝ _).mpr fun α hsum hvs => ?_
    let β : Fin (d + 1) → ℝ := fun k =>
      if k.val = 0 then
        α 0 + ∑ i : Fin (d - 1), if i.val < m then (1 - θ i) * α ⟨i.val + 2, by omega⟩ else 0
      else if k.val = 1 then α k
      else if hlt : k.val - 2 < m then θ ⟨k.val - 2, by omega⟩ * α k
      else α k
    have hβ_sum : ∑ k, β k = 0 := by
      have hdiff : ∑ k : Fin (d + 1), β k - ∑ k : Fin (d + 1), α k = 0 := by
        rw [← Finset.sum_sub_distrib]
        have h0 : (β ⟨0, by omega⟩ - α ⟨0, by omega⟩) =
            ∑ i : Fin (d - 1), if i.val < m then (1 - θ i) * α ⟨i.val + 2, by omega⟩ else 0 := by
          simp [β]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (d + 1))), h0]
        have hrest : ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (d + 1)), (β k - α k) =
            -(∑ i : Fin (d - 1), if i.val < m then (1 - θ i) * α ⟨i.val + 2, by omega⟩ else 0) := by
          have h1 : ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (d + 1)), (β k - α k) =
              ∑ k ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (d + 1))).erase (⟨1, by omega⟩ : Fin (d + 1)),
                (β k - α k) := by
            have hmem1 : (⟨1, by omega⟩ : Fin (d + 1)) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (d + 1)) :=
              Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ (fun k => β k - α k) hmem1]
            have : β ⟨1, by omega⟩ = α ⟨1, by omega⟩ := by simp only [β, one_ne_zero, ↓reduceIte]
            rw [this, sub_self, zero_add]
          rw [h1, ← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun k hk => (⟨k.val - 2, by
            have h0' : k.val ≠ 0 := by
              have := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              intro h; exact this (Fin.ext h)
            have h1' : k.val ≠ 1 := by
              have := (Finset.mem_erase.mp hk).1
              intro h; exact this (Fin.ext h)
            omega⟩ : Fin (d - 1))) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ hk₁ k₂ hk₂ heq
            have h10 : k₁.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hk₁).2).1 (Fin.ext h)
            have h11 : k₁.val ≠ 1 := fun h => (Finset.mem_erase.mp hk₁).1 (Fin.ext h)
            have h20 : k₂.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hk₂).2).1 (Fin.ext h)
            have h21 : k₂.val ≠ 1 := fun h => (Finset.mem_erase.mp hk₂).1 (Fin.ext h)
            have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
          · intro i _
            refine ⟨⟨i.val + 2, by omega⟩, ?_, by ext; simp⟩
            simp [Fin.ext_iff]
          · intro k hk
            have h0' : k.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h)
            have h1' : k.val ≠ 1 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
            have hk_eq : (⟨k.val - 2 + 2, by omega⟩ : Fin (d + 1)) = k := Fin.ext (by dsimp only; omega)
            simp only [β, h0', h1', ↓reduceIte, hk_eq]
            split_ifs with hlt <;> ring
        rw [hrest, add_neg_cancel]
      linarith
    have hβ_vs : Finset.univ.weightedVSub (datumSimplex e (fun i => a i • v i) r) β = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hβ_sum (0 : E d)]
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum (0 : E d)] at hvs
      simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero] at hvs ⊢
      have heq : ∑ k : Fin (d + 1), β k • datumSimplex e (fun i => a i • v i) r k =
          ∑ k : Fin (d + 1), α k • stage m k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [β, stage, datumSimplex]
        by_cases h0 : k.val = 0
        · simp [h0]
        · by_cases h1 : k.val = 1
          · simp [h1]
          · simp only [h0, h1, ↓reduceIte, ↓reduceDIte]
            split_ifs with hlt
            · rw [smul_smul, smul_smul]; congr 1; ring
            · rfl
      rwa [heq]
    have hβ_zero := (affineIndependent_iff_of_fintype ℝ _).mp (haff_all r hr_pos) β hβ_sum hβ_vs
    intro k
    by_cases h0 : k.val = 0
    · have hrest : ∀ k' : Fin (d + 1), k' ≠ k → α k' = 0 := fun k' hk' => by
        have h0' : k'.val ≠ 0 := fun h => hk' (Fin.ext (by omega))
        by_cases h1' : k'.val = 1
        · simpa only [β, h0', h1', one_ne_zero, ↓reduceIte] using hβ_zero k'
        · have hk0 := hβ_zero k'
          simp only [β, h0', h1', ↓reduceIte] at hk0
          split_ifs at hk0 with hlt
          · exact (mul_eq_zero.mp hk0).resolve_left (hθ ⟨k'.val - 2, by omega⟩).1.ne'
          · exact hk0
      have := Finset.add_sum_erase Finset.univ α (Finset.mem_univ k)
      have hz : ∑ k' ∈ Finset.univ.erase k, α k' = 0 :=
        Finset.sum_eq_zero fun k' hk' => hrest k' (Finset.ne_of_mem_erase hk')
      linarith
    · by_cases h1 : k.val = 1
      · simpa only [β, h0, h1, one_ne_zero, ↓reduceIte] using hβ_zero k
      · have hk0 := hβ_zero k
        simp only [β, h0, h1, ↓reduceIte] at hk0
        split_ifs at hk0 with hlt
        · exact (mul_eq_zero.mp hk0).resolve_left (hθ ⟨k.val - 2, by omega⟩).1.ne'
        · exact hk0
  have hind : ∀ t : ℕ, t ≤ d - 1 →
      HasRelOrthoDissection (m := d) (convexHull ℝ (Set.range (stage (d - 1 - t)))) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hst : stage (d - 1) = (fun x => κ • x) ∘ datumSimplex e v (r / κ) := by
        ext k
        dsimp only [stage, datumSimplex, Function.comp_apply]
        by_cases h0 : k.val = 0
        · simp [h0]
        · by_cases h1 : k.val = 1
          · simp [h1, smul_smul, mul_div_cancel₀ _ hκ_pos.ne']
          · have hlt : k.val - 2 < d - 1 := by omega
            simp only [h0, h1, hlt, ↓reduceIte, ↓reduceDIte, θ]
            rw [div_mul_cancel₀ _ (ha_pos ⟨k.val - 2, by omega⟩).ne']
      rw [Nat.sub_zero, hst, Set.range_comp]
      have hconv : convexHull ℝ ((fun x => κ • x) '' Set.range (datumSimplex e v (r / κ))) =
          (fun x => κ • x) '' convexHull ℝ (Set.range (datumSimplex e v (r / κ))) := by
        let L : E d ≃ₗ[ℝ] E d :=
          { toFun := fun x => κ • x
            invFun := fun x => κ⁻¹ • x
            left_inv := fun x => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hκ_pos.ne', one_smul]
            right_inv := fun x => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hκ_pos.ne', one_smul]
            map_add' := fun x y => smul_add κ x y
            map_smul' := fun s x => by dsimp only [RingHom.id_apply]; rw [smul_comm] }
        exact (L.toAffineEquiv.toAffineMap.image_convexHull _).symm
      rw [hconv]
      exact (hasRelOrthoDissection_scale_iff hκ_pos.ne' _).mpr (hv_ev (r / κ) (div_pos hr_pos hκ_pos) hr_v)
    | succ t ih =>
      intro hle
      let m : ℕ := d - 1 - (t + 1)
      have hm_lt : m < d - 1 := by omega
      have hm_succ : m + 1 = d - 1 - t := by omega
      let i : Fin (d - 1) := ⟨m, hm_lt⟩
      let idx0 : Fin (d + 1) := ⟨0, by omega⟩
      let idxi : Fin (d + 1) := ⟨m + 2, by omega⟩
      have hne0i : idx0 ≠ idxi := by simp [idx0, idxi, Fin.ext_iff]
      have hpt_eq : (1 - θ i) • stage m idx0 + θ i • stage m idxi = (θ i * a i) • v i := by
        simp [stage, idx0, idxi, i, smul_smul]
      have hnext : Function.update (stage m) idxi ((1 - θ i) • stage m idx0 + θ i • stage m idxi) =
          stage (m + 1) := by
        rw [hpt_eq]; ext k
        by_cases hk : k = idxi
        · subst hk; simp [stage, idxi, i]
        · simp only [Function.update_of_ne hk, stage]
          by_cases h0 : k.val = 0
          · simp [h0]
          · by_cases h1 : k.val = 1
            · simp [h1]
            · simp only [h0, h1, ↓reduceIte]
              have hk_ne : k.val - 2 ≠ m := fun h => hk (Fin.ext (by dsimp only [idxi]; omega))
              have hiff : k.val - 2 < m ↔ k.val - 2 < m + 1 := by omega
              by_cases hlt : k.val - 2 < m
              · simp [hlt, hiff.mp hlt]
              · have hnot : ¬ k.val - 2 < m + 1 := fun h => hlt (hiff.mpr h)
                simp [hlt, hnot]
      have hpiece0 : HasRelOrthoDissection (m := d)
          (convexHull ℝ (Set.range (Function.update (stage m) idx0
            ((1 - θ i) • stage m idx0 + θ i • stage m idxi)))) := by
        rw [hpt_eq]
        exact hshell_ev r hr_pos hr_s i
      have hpiece1 : HasRelOrthoDissection (m := d)
          (convexHull ℝ (Set.range (Function.update (stage m) idxi
            ((1 - θ i) • stage m idx0 + θ i • stage m idxi)))) := by
        rw [hnext, hm_succ]
        exact ih (by omega)
      exact hasRelOrthoDissection_of_cut_edge (stage m) (hstage_aff m) idx0 idxi hne0i
        (θ i) (hθ i).1 (hθ i).2 hpiece0 hpiece1
  have h0_eq : stage 0 = datumSimplex e (fun i => a i • v i) r := by
    funext k
    dsimp only [stage, datumSimplex]
    by_cases h0 : k.val = 0
    · simp [h0]
    · by_cases h1 : k.val = 1
      · simp [h1]
      · simp [h0, h1]
  simpa [h0_eq] using hind (d - 1) le_rfl
set_option maxHeartbeats 5000000 in
theorem thm_main_of_short_edges {d : ℕ} (hd : 1 ≤ d)
    (hshort : ∀ (e : E d) (v : Fin (d - 1) → E d),
      (∀ r : ℝ, 0 < r → AffineIndependent ℝ (datumSimplex e v r)) →
      IsEventuallyDissectable e v)
    (u : Fin (d + 1) → E d) (hu : AffineIndependent ℝ u) :
    HasRelOrthoDissection (m := d) (convexHull ℝ (Set.range u)) := by
  let e : E d := u ⟨1, by omega⟩ - u ⟨0, by omega⟩
  let f : Fin (d - 1) → E d := fun i => u ⟨i.val + 2, by omega⟩ - u ⟨0, by omega⟩
  let simpOf : ℝ → ℝ → Fin (d + 1) → E d := fun a b k =>
    if h0 : k.val = 0 then a • e
    else if h1 : k.val = 1 then b • e
    else f ⟨k.val - 2, by omega⟩
  have hsimp_aff : ∀ {a b : ℝ}, a < b → AffineIndependent ℝ (simpOf a b) := by
    intro a b hab
    let shift : E d ≃ᵃⁱ[ℝ] E d := AffineIsometryEquiv.vaddConst ℝ (-u ⟨0, by omega⟩)
    let u0 : Fin (d + 1) → E d := shift ∘ u
    have hu0 : AffineIndependent ℝ u0 := shift.toAffineEquiv.affineIndependent_iff.mpr hu
    have hu0_0 : u0 ⟨0, by omega⟩ = 0 := by simp [u0, shift]
    have hu0_1 : u0 ⟨1, by omega⟩ = e := by simp [u0, shift, e, sub_eq_add_neg]
    have hu0_k : ∀ i : Fin (d - 1), u0 ⟨i.val + 2, by omega⟩ = f i := fun i => by
      simp [u0, shift, f, sub_eq_add_neg]
    let i0 : Fin (d + 1) := ⟨0, by omega⟩
    let i1 : Fin (d + 1) := ⟨1, by omega⟩
    have h01_ne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    refine (affineIndependent_iff_of_fintype ℝ _).mpr fun α hsum hvs => ?_
    let β : Fin (d + 1) → ℝ := fun k =>
      if k.val = 0 then (1 - a) * α i0 + (1 - b) * α i1
      else if k.val = 1 then a * α i0 + b * α i1
      else α k
    have hβ_sum : ∑ k, β k = 0 := by
      have h01 : ∑ k ∈ ({i0, i1} : Finset (Fin (d + 1))), β k =
          ∑ k ∈ ({i0, i1} : Finset (Fin (d + 1))), α k := by
        rw [Finset.sum_pair h01_ne, Finset.sum_pair h01_ne]
        simp only [β, i0, i1, ↓reduceIte, one_ne_zero]
        ring
      have hrest : ∑ k ∈ ({i0, i1} : Finset (Fin (d + 1)))ᶜ, β k =
          ∑ k ∈ ({i0, i1} : Finset (Fin (d + 1)))ᶜ, α k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have h0 : k.val ≠ 0 := fun h => (Finset.mem_compl.mp hk) (by simp [i0, Fin.ext_iff, h])
        have h1 : k.val ≠ 1 := fun h => (Finset.mem_compl.mp hk) (by simp [i1, Fin.ext_iff, h])
        simp only [β, h0, h1, ↓reduceIte]
      rw [← Finset.sum_add_sum_compl {i0, i1}, h01, hrest, Finset.sum_add_sum_compl]
      exact hsum
    have hβ_vs : Finset.univ.weightedVSub u0 β = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hβ_sum (0 : E d)]
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum (0 : E d)] at hvs
      simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero] at hvs ⊢
      have heq : ∑ k : Fin (d + 1), β k • u0 k = ∑ k : Fin (d + 1), α k • simpOf a b k := by
        rw [← Finset.sum_add_sum_compl {i0, i1}, ← Finset.sum_add_sum_compl {i0, i1}]
        congr 1
        · rw [Finset.sum_pair h01_ne, Finset.sum_pair h01_ne]
          have hs0 : simpOf a b i0 = a • e := by simp [simpOf, i0]
          have hs1 : simpOf a b i1 = b • e := by simp [simpOf, i1]
          have hb0 : β i0 = (1 - a) * α i0 + (1 - b) * α i1 := by simp [β, i0]
          have hb1 : β i1 = a * α i0 + b * α i1 := by simp [β, i1]
          rw [hb0, hb1, hs0, hs1, hu0_0, hu0_1, smul_zero, zero_add, add_smul, smul_smul, smul_smul]
          congr 1 <;> ring_nf
        · refine Finset.sum_congr rfl fun k hk => ?_
          have h0 : k.val ≠ 0 := fun h => (Finset.mem_compl.mp hk) (by simp [i0, Fin.ext_iff, h])
          have h1 : k.val ≠ 1 := fun h => (Finset.mem_compl.mp hk) (by simp [i1, Fin.ext_iff, h])
          have hk_eq : (⟨k.val - 2 + 2, by omega⟩ : Fin (d + 1)) = k := Fin.ext (by dsimp only; omega)
          have hbk : β k = α k := by simp only [β, h0, h1, ↓reduceIte]
          have hsk : simpOf a b k = f ⟨k.val - 2, by omega⟩ := by simp only [simpOf, h0, h1, ↓reduceDIte]
          have huk : u0 k = f ⟨k.val - 2, by omega⟩ := by rw [← hu0_k ⟨k.val - 2, by omega⟩, hk_eq]
          rw [hbk, hsk, huk]
      rwa [heq]
    have hβ_zero := (affineIndependent_iff_of_fintype ℝ _).mp hu0 β hβ_sum hβ_vs
    have h0_eq : (1 - a) * α i0 + (1 - b) * α i1 = 0 := by
      simpa only [β, i0, ↓reduceIte] using hβ_zero i0
    have h1_eq : a * α i0 + b * α i1 = 0 := by
      simpa only [β, i1, one_ne_zero, ↓reduceIte] using hβ_zero i1
    have hα0 : α i0 = 0 := by
      have hba : (b - a) * α i0 = 0 := by linear_combination b * h0_eq - (1 - b) * h1_eq
      exact (mul_eq_zero.mp hba).resolve_left (by linarith)
    have hα1 : α i1 = 0 := by
      have hba : (b - a) * α i1 = 0 := by linear_combination (1 - a) * h1_eq - a * h0_eq
      exact (mul_eq_zero.mp hba).resolve_left (by linarith)
    intro k
    by_cases h0 : k.val = 0
    · exact (show k = i0 from Fin.ext h0) ▸ hα0
    · by_cases h1 : k.val = 1
      · exact (show k = i1 from Fin.ext h1) ▸ hα1
      · simpa only [β, h0, h1, ↓reduceIte] using hβ_zero k
  have hshort_at : ∀ t : ℝ, ∃ δ > 0, ∀ a b : ℝ, a < b →
      (a = t ∨ b = t) → b - a < δ →
      HasRelOrthoDissection (m := d) (convexHull ℝ (Set.range (simpOf a b))) := by
    intro t
    let i0 : Fin (d + 1) := ⟨0, by omega⟩
    let i1 : Fin (d + 1) := ⟨1, by omega⟩
    have haff_pos : ∀ r : ℝ, 0 < r →
        AffineIndependent ℝ (datumSimplex e (fun i => f i - t • e) r) := by
      intro r hr
      let tr : E d ≃ᵃⁱ[ℝ] E d := AffineIsometryEquiv.vaddConst ℝ (-(t • e))
      have heq : datumSimplex e (fun i => f i - t • e) r = tr ∘ simpOf t (t + r) := by
        ext k; dsimp only [datumSimplex, simpOf, tr, Function.comp_apply]
        by_cases h0 : k.val = 0
        · simp [h0]
        · by_cases h1 : k.val = 1
          · simp [h1, add_smul]
          · simp [h0, h1, sub_eq_add_neg]
      rw [heq]; exact tr.toAffineEquiv.affineIndependent_iff.mpr (hsimp_aff (by linarith))
    have haff_neg : ∀ r : ℝ, 0 < r →
        AffineIndependent ℝ (datumSimplex (-e) (fun i => f i - t • e) r) := by
      intro r hr
      let tr : E d ≃ᵃⁱ[ℝ] E d := AffineIsometryEquiv.vaddConst ℝ (-(t • e))
      have heq : datumSimplex (-e) (fun i => f i - t • e) r =
          (tr ∘ simpOf (t - r) t) ∘ Equiv.swap i0 i1 := by
        funext k; dsimp only [datumSimplex, simpOf, tr, Function.comp_apply]
        by_cases h0 : k.val = 0
        · have hk : k = i0 := Fin.ext h0; rw [hk, Equiv.swap_apply_left]; simp [i0, i1]
        · by_cases h1 : k.val = 1
          · have hk : k = i1 := Fin.ext h1; rw [hk, Equiv.swap_apply_right]
            change r • (-e) = (t - r) • e + -(t • e)
            rw [smul_neg, sub_smul]; abel
          · have hne0 : k ≠ i0 := fun h => h0 (congrArg Fin.val h)
            have hne1 : k ≠ i1 := fun h => h1 (congrArg Fin.val h)
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
            simp [h0, h1, sub_eq_add_neg]
      rw [heq]
      exact (tr.toAffineEquiv.affineIndependent_iff.mpr (hsimp_aff (by linarith))).comp_embedding
        (Equiv.swap i0 i1).toEmbedding
    obtain ⟨δ₁, hδ₁, hdis₁⟩ := hshort e (fun i => f i - t • e) haff_pos
    obtain ⟨δ₂, hδ₂, hdis₂⟩ := hshort (-e) (fun i => f i - t • e) haff_neg
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a b hab hend hlen => ?_⟩
    let tr : E d ≃ᵃⁱ[ℝ] E d := AffineIsometryEquiv.vaddConst ℝ (-(t • e))
    rcases hend with rfl | rfl
    · have hr : 0 < b - a := by linarith
      have hr_lt : b - a < δ₁ := lt_of_lt_of_le hlen (min_le_left _ _)
      have himg : tr '' convexHull ℝ (Set.range (simpOf a b)) =
          convexHull ℝ (Set.range (datumSimplex e (fun i => f i - a • e) (b - a))) := by
        have h1 : tr '' convexHull ℝ (Set.range (simpOf a b)) =
            convexHull ℝ (tr '' Set.range (simpOf a b)) :=
          tr.toAffineEquiv.toAffineMap.image_convexHull _
        rw [h1, ← Set.range_comp]
        congr 2; funext k; dsimp only [datumSimplex, simpOf, tr, Function.comp_apply]
        by_cases h0 : k.val = 0
        · simp [h0]
        · by_cases h1 : k.val = 1
          · simp only [h1, one_ne_zero, ↓reduceDIte]
            change b • e + -(a • e) = (b - a) • e
            rw [sub_smul, sub_eq_add_neg]
          · simp [h0, h1, sub_eq_add_neg]
      exact (hasRelOrthoDissection_isometry_iff tr _).mp (himg ▸ hdis₁ (b - a) hr hr_lt)
    · have hr : 0 < b - a := by linarith
      have hr_lt : b - a < δ₂ := lt_of_lt_of_le hlen (min_le_right _ _)
      have himg : tr '' convexHull ℝ (Set.range (simpOf a b)) =
          convexHull ℝ (Set.range (datumSimplex (-e) (fun i => f i - b • e) (b - a))) := by
        have h1 : tr '' convexHull ℝ (Set.range (simpOf a b)) =
            convexHull ℝ (tr '' Set.range (simpOf a b)) :=
          tr.toAffineEquiv.toAffineMap.image_convexHull _
        rw [h1, ← Set.range_comp]
        have hrange : Set.range (tr ∘ simpOf a b) =
            Set.range (datumSimplex (-e) (fun i => f i - b • e) (b - a)) := by
          have heq : datumSimplex (-e) (fun i => f i - b • e) (b - a) =
              (tr ∘ simpOf a b) ∘ Equiv.swap i0 i1 := by
            funext k; dsimp only [datumSimplex, simpOf, tr, Function.comp_apply]
            by_cases h0 : k.val = 0
            · have hk : k = i0 := Fin.ext h0; rw [hk, Equiv.swap_apply_left]; simp [i0, i1]
            · by_cases h1 : k.val = 1
              · have hk : k = i1 := Fin.ext h1; rw [hk, Equiv.swap_apply_right]
                change (b - a) • (-e) = a • e + -(b • e)
                rw [smul_neg, sub_smul]; abel
              · have hne0 : k ≠ i0 := fun h => h0 (congrArg Fin.val h)
                have hne1 : k ≠ i1 := fun h => h1 (congrArg Fin.val h)
                rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
                simp [h0, h1, sub_eq_add_neg]
          rw [heq]; exact ((Equiv.swap i0 i1).surjective.range_comp _).symm
        exact congrArg (convexHull ℝ) hrange
      exact (hasRelOrthoDissection_isometry_iff tr _).mp (himg ▸ hdis₂ (b - a) hr hr_lt)
  have hcut : ∀ {a b c : ℝ}, a < c → c < b →
      HasRelOrthoDissection (m := d) (convexHull ℝ (Set.range (simpOf a c))) →
      HasRelOrthoDissection (m := d) (convexHull ℝ (Set.range (simpOf c b))) →
      HasRelOrthoDissection (m := d) (convexHull ℝ (Set.range (simpOf a b))) := by
    intro a b c hac hcb h1 h2
    let θ : ℝ := (c - a) / (b - a)
    have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
    have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hpt : (1 - θ) • simpOf a b ⟨0, by omega⟩ + θ • simpOf a b ⟨1, by omega⟩ = c • e := by
      simp only [simpOf, ↓reduceDIte, one_ne_zero]
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1; dsimp only [θ]; field_simp [show b - a ≠ 0 by linarith]; ring
    have hu1 : Function.update (simpOf a b) ⟨1, by omega⟩ (c • e) = simpOf a c := by
      funext k; by_cases hk : k = ⟨1, by omega⟩
      · subst hk; simp [simpOf]
      · simp only [Function.update_of_ne hk, simpOf]
        have h1' : k.val ≠ 1 := fun h => hk (Fin.ext h)
        simp [h1']
    have hu0 : Function.update (simpOf a b) ⟨0, by omega⟩ (c • e) = simpOf c b := by
      funext k; by_cases hk : k = ⟨0, by omega⟩
      · subst hk; simp [simpOf]
      · simp only [Function.update_of_ne hk, simpOf]
        have h0' : k.val ≠ 0 := fun h => hk (Fin.ext h)
        simp [h0']
    exact hasRelOrthoDissection_of_cut_edge (simpOf a b) (hsimp_aff (by linarith))
      ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) θ hθ0 hθ1
      (by rwa [hpt, hu0]) (by rwa [hpt, hu1])
  have h01 : HasRelOrthoDissection (m := d) (convexHull ℝ (Set.range (simpOf 0 1))) := by
    classical
    by_contra hbad
    let bad : ℝ × ℝ → Prop := fun p =>
      p.1 < p.2 ∧ ¬ HasRelOrthoDissection (m := d) (convexHull ℝ (Set.range (simpOf p.1 p.2)))
    let seq : ℕ → ℝ × ℝ := Nat.rec (0, 1) fun _ p =>
      let m := (p.1 + p.2) / 2
      if bad (p.1, m) then (p.1, m) else (m, p.2)
    have hseq_bad : ∀ n, bad (seq n) := by
      intro n; induction n with
      | zero => exact ⟨show (0 : ℝ) < 1 by norm_num, hbad⟩
      | succ n ih =>
        dsimp only [seq]
        split_ifs with hl
        · exact hl
        · refine ⟨by linarith [ih.1], fun hr => ih.2 ?_⟩
          exact hcut (by linarith [ih.1]) (by linarith [ih.1]) (by
            by_contra hnl; exact hl ⟨by linarith [ih.1], hnl⟩) hr
    have hlen : ∀ n, (seq n).2 - (seq n).1 = (1 / 2 : ℝ) ^ n := by
      intro n; induction n with
      | zero => simp [seq]
      | succ n ih =>
        dsimp only [seq]
        split_ifs <;> linarith [ih, pow_succ (1 / 2 : ℝ) n]
    have hmono_l : Monotone (fun n => (seq n).1) := monotone_nat_of_le_succ fun n => by
      dsimp only [seq]; split_ifs
      · exact le_rfl
      · linarith [(hseq_bad n).1]
    have hanti_r : Antitone (fun n => (seq n).2) := antitone_nat_of_succ_le fun n => by
      dsimp only [seq]; split_ifs
      · linarith [(hseq_bad n).1]
      · exact le_rfl
    have hbdd_l : BddAbove (Set.range (fun n => (seq n).1)) :=
      ⟨(seq 0).2, by rintro _ ⟨n, rfl⟩; exact le_trans (hseq_bad n).1.le (hanti_r (Nat.zero_le n))⟩
    let t : ℝ := ⨆ n, (seq n).1
    have hle_t : ∀ n, (seq n).1 ≤ t := fun n => le_ciSup hbdd_l n
    have ht_le : ∀ n, t ≤ (seq n).2 := fun n => ciSup_le fun k => by
      rcases le_total k n with hkn | hnk
      · exact le_trans (hmono_l hkn) (hseq_bad n).1.le
      · exact le_trans (hseq_bad k).1.le (hanti_r hnk)
    obtain ⟨δ, hδ_pos, hδ⟩ := hshort_at t
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < δ :=
      exists_pow_lt_of_lt_one hδ_pos (by norm_num)
    have hlen_n : (seq n).2 - (seq n).1 < δ := by rwa [hlen n]
    have hdisj_n : HasRelOrthoDissection (m := d)
        (convexHull ℝ (Set.range (simpOf (seq n).1 (seq n).2))) := by
      by_cases h1 : (seq n).1 = t
      · exact hδ _ _ (hseq_bad n).1 (Or.inl h1) hlen_n
      · by_cases h2 : (seq n).2 = t
        · exact hδ _ _ (hseq_bad n).1 (Or.inr h2) hlen_n
        · have hlt1 : (seq n).1 < t := lt_of_le_of_ne (hle_t n) h1
          have hlt2 : t < (seq n).2 := lt_of_le_of_ne (ht_le n) (Ne.symm h2)
          exact hcut hlt1 hlt2
            (hδ _ _ hlt1 (Or.inr rfl) (by linarith))
            (hδ _ _ hlt2 (Or.inl rfl) (by linarith))
    exact (hseq_bad n).2 hdisj_n
  let tr : E d ≃ᵃⁱ[ℝ] E d := AffineIsometryEquiv.vaddConst ℝ (u ⟨0, by omega⟩)
  have himg : tr '' convexHull ℝ (Set.range (simpOf 0 1)) = convexHull ℝ (Set.range u) := by
    have h1 : tr '' convexHull ℝ (Set.range (simpOf 0 1)) =
        convexHull ℝ (tr '' Set.range (simpOf 0 1)) :=
      tr.toAffineEquiv.toAffineMap.image_convexHull _
    rw [h1, ← Set.range_comp]
    congr 2; funext k; dsimp only [simpOf, tr, Function.comp_apply]
    by_cases h0 : k.val = 0
    · have hk : k = ⟨0, by omega⟩ := Fin.ext h0; rw [hk]; simp
    · by_cases h1 : k.val = 1
      · have hk : k = ⟨1, by omega⟩ := Fin.ext h1; rw [hk]; simp [e]
      · have hk_eq : (⟨k.val - 2 + 2, by omega⟩ : Fin (d + 1)) = k := Fin.ext (by dsimp only; omega)
        simp [h0, h1, f, hk_eq]
  exact (hasRelOrthoDissection_isometry_iff tr _).mpr h01 |> fun h => by rwa [himg] at h
end OrthoDev
end
section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace OrthoDev
set_option maxHeartbeats 5000000 in
lemma mem_intrinsicInterior_simplex_of_pos {d k : ℕ} {a : Fin (k + 1) → E d}
    (ha : AffineIndependent ℝ a)
    {t : Fin (k + 1) → ℝ} (ht_pos : ∀ r, 0 < t r) (ht_sum : ∑ r, t r = 1) :
    (∑ r, t r • a r) ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range a)) := by
  let S : AffineSubspace ℝ (E d) := affineSpan ℝ (Set.range a)
  have hmem_hull : ∑ r, t r • a r ∈ convexHull ℝ (Set.range a) :=
    (mem_convexHull_range_iff_weights_fintype a).mpr ⟨t, fun r => (ht_pos r).le, ht_sum, rfl⟩
  have hmem_S : ∑ r, t r • a r ∈ S :=
    convexHull_min (fun _ hx => subset_affineSpan ℝ _ hx) S.convex hmem_hull
  have hmem_aff : ∑ r, t r • a r ∈ affineSpan ℝ (convexHull ℝ (Set.range a)) := by
    rw [affineSpan_convexHull]; exact hmem_S
  let e : Fin k → S.direction := fun i =>
    ⟨a i.succ - a 0, by
      have h1 : a i.succ ∈ S := mem_affineSpan ℝ ⟨i.succ, rfl⟩
      have h0 : a 0 ∈ S := mem_affineSpan ℝ ⟨0, rfl⟩
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction h1 h0⟩
  have he_li : LinearIndependent ℝ e := by
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ a 0).mp ha
    let eqv : Fin k ≃ {x : Fin (k + 1) // x ≠ 0} :=
      { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun x => x.1.pred x.2
        left_inv := fun i => Fin.pred_succ i
        right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
    have hcomp : (fun i : Fin k => a i.succ - a 0) =
        (fun x : {x : Fin (k + 1) // x ≠ 0} => a x -ᵥ a 0) ∘ eqv := by
      ext i; simp [eqv, vsub_eq_sub]
    have hli' : LinearIndependent ℝ (fun i : Fin k => a i.succ - a 0) := by
      rw [hcomp]; exact (linearIndependent_equiv' eqv rfl).mpr hli
    exact hli'.of_comp S.direction.subtype
  have hcard : Fintype.card (Fin k) = Module.finrank ℝ S.direction := by
    rw [Fintype.card_fin]
    have h1 := ha.finrank_vectorSpan_add_one
    rw [Fintype.card_fin] at h1
    have hdir : S.direction = vectorSpan ℝ (Set.range a) := direction_affineSpan ℝ _
    rw [hdir]; omega
  by_cases hk : k = 0
  · subst hk
    refine ⟨⟨∑ r, t r • a r, hmem_aff⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset Filter.univ_mem fun z _ => ?_
    have hz : z.1 ∈ S := by
      have hz2 := z.2
      exact (affineSpan_convexHull (𝕜 := ℝ) (s := Set.range a)).le hz2
    have hrange : Set.range a = {a 0} := by
      ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨r, rfl⟩; fin_cases r; rfl
      · rintro rfl; exact ⟨0, rfl⟩
    have hS : (S : Set (E d)) = {a 0} := by
      dsimp only [S]; rw [hrange]; simp
    have hza : z.1 = a 0 := by
      have : z.1 ∈ ({a 0} : Set (E d)) := hS ▸ hz
      exact Set.mem_singleton_iff.mp this
    change z.1 ∈ convexHull ℝ (Set.range a)
    rw [hza]; exact subset_convexHull ℝ _ ⟨0, rfl⟩
  have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  let b : Module.Basis (Fin k) ℝ S.direction :=
    basisOfLinearIndependentOfCardEqFinrank he_li hcard
  have hb_apply : ∀ i : Fin k, (b i : E d) = a i.succ - a 0 := fun i => by
    simp [b, e]
  refine ⟨⟨∑ r, t r • a r, hmem_aff⟩, ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds]
  have hsub : ∀ z : affineSpan ℝ (convexHull ℝ (Set.range a)), z.1 - a 0 ∈ S.direction := fun z => by
    have hz : z.1 ∈ S := by
      have hz2 : z.1 ∈ affineSpan ℝ (convexHull ℝ (Set.range a)) := z.2
      exact (affineSpan_convexHull (𝕜 := ℝ) (s := Set.range a)).le hz2
    have h0 : a 0 ∈ S := mem_affineSpan ℝ ⟨0, rfl⟩
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hz h0
  let φ : affineSpan ℝ (convexHull ℝ (Set.range a)) → (Fin k → ℝ) :=
    fun z i => b.repr ⟨z.1 - a 0, hsub z⟩ i
  have hφ_cont : Continuous φ := by
    have h1 : Continuous (fun z : affineSpan ℝ (convexHull ℝ (Set.range a)) =>
        (⟨z.1 - a 0, hsub z⟩ : S.direction)) :=
      Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _
    let L : S.direction →ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun v i => b.repr v i
        map_add' := fun x y => by ext i; simp
        map_smul' := fun r x => by ext i; simp }
    exact (LinearMap.continuous_of_finiteDimensional L).comp h1
  have hφ_val : ∀ z : affineSpan ℝ (convexHull ℝ (Set.range a)),
      z.1 = (1 - ∑ i : Fin k, φ z i) • a 0 + ∑ i : Fin k, φ z i • a i.succ := by
    intro z
    have hv : (⟨z.1 - a 0, hsub z⟩ : S.direction) = ∑ i : Fin k, φ z i • b i :=
      (b.sum_repr ⟨z.1 - a 0, hsub z⟩).symm
    have hv' : z.1 - a 0 = ∑ i : Fin k, φ z i • (a i.succ - a 0) := by
      have := congrArg Subtype.val hv
      simpa [hb_apply] using this
    have : z.1 = a 0 + ∑ i : Fin k, φ z i • (a i.succ - a 0) := by
      have := congrArg (· + a 0) hv'
      simp only [sub_add_cancel] at this
      rw [this, add_comm]
    rw [this]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
    abel
  let x0 : affineSpan ℝ (convexHull ℝ (Set.range a)) := ⟨∑ r, t r • a r, hmem_aff⟩
  have hφ_at : ∀ i : Fin k, φ x0 i = t i.succ := by
    intro i
    have heq := hφ_val x0
    let w : Fin (k + 1) → ℝ := Fin.cons (1 - ∑ j, φ x0 j) (φ x0)
    have h0 : ∑ r, (t r - w r) • a r = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      have hw_sum_a : ∑ r, w r • a r = x0.1 := by
        rw [Fin.sum_univ_succ]; simpa [w] using heq.symm
      rw [hw_sum_a]; exact sub_self _
    have hsum0 : ∑ r, (t r - w r) = 0 := by
      rw [Finset.sum_sub_distrib, ht_sum, Fin.sum_univ_succ]; simp [w]
    have hw := (affineIndependent_iff.mp ha) Finset.univ _ hsum0 h0 i.succ (Finset.mem_univ _)
    exact (sub_eq_zero.mp (by simpa [w] using hw)).symm
  have hopen : IsOpen {z : affineSpan ℝ (convexHull ℝ (Set.range a)) |
      (∀ i : Fin k, 0 < φ z i) ∧ 0 < 1 - ∑ i : Fin k, φ z i} := by
    have h1 : IsOpen {z : affineSpan ℝ (convexHull ℝ (Set.range a)) | ∀ i : Fin k, 0 < φ z i} := by
      have hset : {z : affineSpan ℝ (convexHull ℝ (Set.range a)) | ∀ i : Fin k, 0 < φ z i} =
          ⋂ i : Fin k, {z | 0 < φ z i} := by ext z; simp
      rw [hset]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp hφ_cont)
    have h2 : IsOpen {z : affineSpan ℝ (convexHull ℝ (Set.range a)) | 0 < 1 - ∑ i : Fin k, φ z i} :=
      isOpen_lt continuous_const
        (continuous_const.sub (continuous_finsetSum _ fun i _ => (continuous_apply i).comp hφ_cont))
    exact h1.inter h2
  have hmem_open : x0 ∈ {z : affineSpan ℝ (convexHull ℝ (Set.range a)) |
      (∀ i : Fin k, 0 < φ z i) ∧ 0 < 1 - ∑ i : Fin k, φ z i} := by
    refine ⟨fun i => by rw [hφ_at i]; exact ht_pos i.succ, ?_⟩
    simp_rw [hφ_at]
    have : 1 - ∑ i : Fin k, t i.succ = t 0 := by rw [Fin.sum_univ_succ] at ht_sum; linarith
    rw [this]; exact ht_pos 0
  refine Filter.mem_of_superset (hopen.mem_nhds hmem_open) fun z hz => ?_
  change z.1 ∈ convexHull ℝ (Set.range a)
  rw [mem_convexHull_range_iff_weights_fintype a]
  refine ⟨Fin.cons (1 - ∑ i : Fin k, φ z i) (φ z), ?_, ?_, ?_⟩
  · intro r; exact Fin.cases hz.2.le (fun i => (hz.1 i).le) r
  · rw [Fin.sum_univ_succ]; simp
  · rw [Fin.sum_univ_succ]; simp [← hφ_val z]
end OrthoDev
end
section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace OrthoDev
set_option maxHeartbeats 5000000 in
lemma LatticePath.IsAdmissible.pos_of_two_in_cluster {k m : ℕ} {γ : LatticePath k m}
    {lam : Fin (k + 1) → ℝ} (hadm : γ.IsAdmissible lam)
    {r₁ r₂ : Fin (k + m + 1)} (h1 : (γ.pt r₁).1 = (γ.pt r₂).1) (hlt : r₁ < r₂) :
    0 < lam (γ.pt r₁).1 := by
  have hr : r₁.val < k + m := by omega
  let r : Fin (k + m) := ⟨r₁.val, hr⟩
  have hrc : r.castSucc = r₁ := Fin.ext rfl
  have hrs_le : r.succ ≤ r₂ := by
    change r₁.val + 1 ≤ r₂.val; omega
  have hf_eq : (γ.pt r.succ).1 = (γ.pt r₁).1 :=
    le_antisymm (by rw [h1]; exact γ.fst_mono hrs_le) (γ.fst_mono (by change r₁.val ≤ r₁.val + 1; omega))
  rcases γ.step_valid r with ⟨hf, _⟩ | ⟨_, hs⟩
  · have : (γ.pt r.succ).1.val = (γ.pt r₁).1.val + 1 := by simpa [hrc] using hf
    have := congrArg Fin.val hf_eq
    omega
  · simpa [hrc] using hadm r hs
set_option maxHeartbeats 5000000 in
theorem staircase_simplex_eventually_dissectable_adm [Fact ORTHO_R3.H1] {d k m : ℕ}
    (γ : LatticePath k m)
    (s : ℕ → ℝ) (hs_pos : ∀ j, 0 < s j) (hs_lim : Tendsto s atTop (𝓝 0))
    (v : ℕ → Fin (k + 1) → E d) (v_lim : Fin (k + 1) → E d)
    (w : ℕ → Fin (m + 1) → E d) (w_lim : Fin (m + 1) → E d)
    (f : ℕ → Fin (k + 1) → E d)
    (lam : ℕ → Fin (k + 1) → ℝ) (lam_lim : Fin (k + 1) → ℝ)
    (hv_lim : ∀ i, Tendsto (fun j => v j i) atTop (𝓝 (v_lim i)))
    (hw_lim : ∀ l, Tendsto (fun j => w j l) atTop (𝓝 (w_lim l)))
    (hf_lim : ∀ i, Tendsto (fun j => f j i) atTop (𝓝 0))
    (hlam_lim : ∀ i, Tendsto (fun j => lam j i) atTop (𝓝 (lam_lim i)))
    (hadm : γ.IsAdmissible lam_lim)
    (hv_aff : AffineIndependent ℝ v_lim)
    (hv_orth : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ →
      ⟪v_lim i₁.succ - v_lim i₁.castSucc, v_lim i₂.succ - v_lim i₂.castSucc⟫ = 0)
    (hv_ne : ∀ i : Fin k, v_lim i.succ - v_lim i.castSucc ≠ 0)
    (hw_orth : ∀ l₁ l₂ : Fin m, l₁ ≠ l₂ →
      ⟪w_lim l₁.succ - w_lim l₁.castSucc, w_lim l₂.succ - w_lim l₂.castSucc⟫ = 0)
    (hw_ne : ∀ l : Fin m, w_lim l.succ - w_lim l.castSucc ≠ 0)
    (hvw_orth : ∀ i₁ i₂ : Fin (k + 1), ∀ l₁ l₂ : Fin (m + 1),
      ⟪w_lim l₁ - w_lim l₂, v_lim i₁ - v_lim i₂⟫ = 0)
    (haff_ev : ∀ᶠ j in atTop,
      AffineIndependent ℝ (fun r : Fin (k + m + 1) =>
        cayleyPt (v j) (w j) (f j) (fun i => s j * lam j i) (γ.pt r))) :
    ∀ᶠ j in atTop, HasRelOrthoDissection (m := k + m)
      (convexHull ℝ (Set.range (fun r : Fin (k + m + 1) =>
        cayleyPt (v j) (w j) (f j) (fun i => s j * lam j i) (γ.pt r)))) := by
  let Γ : Fin (k + 1) → Finset (Fin (k + m + 1)) :=
    fun i => Finset.univ.filter (fun r => (γ.pt r).1 = i)
  have hne : ∀ i, (Γ i).Nonempty := fun i => by
    obtain ⟨r, hr⟩ := γ.exists_fst_eq i
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  have hdisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (Γ i₁) (Γ i₂) := fun i₁ i₂ h =>
    Finset.disjoint_left.mpr fun r h1 h2 =>
      h ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcov : ∀ r : Fin (k + m + 1), ∃ i, r ∈ Γ i := fun r =>
    ⟨(γ.pt r).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let pts : ℕ → Fin (k + m + 1) → E d :=
    fun j r => cayleyPt (v j) (w j) (f j) (fun i => s j * lam j i) (γ.pt r)
  let c : Fin (k + m + 1) → E d :=
    fun r => lam_lim (γ.pt r).1 • w_lim (γ.pt r).2
  have hwtel : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m),
      w_lim ⟨b, by omega⟩ - w_lim ⟨a, by omega⟩ =
        ∑ l ∈ Finset.Ico a b, (if hl : l < m then w_lim ⟨l + 1, by omega⟩ - w_lim ⟨l, by omega⟩ else 0) := by
    intro a b hab hb
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hle : a ≤ b := by omega
        have hbm : b < m := by omega
        rw [Finset.sum_Ico_succ_top hle, dif_pos hbm, ← ih hle (by omega)]
        abel
  have hworth_Ico : ∀ (a₁ b₁ a₂ b₂ : ℕ) (h1 : a₁ ≤ b₁) (hb1 : b₁ ≤ m)
      (h2 : a₂ ≤ b₂) (hb2 : b₂ ≤ m),
      Disjoint (Finset.Ico a₁ b₁) (Finset.Ico a₂ b₂) →
      ⟪w_lim ⟨b₁, by omega⟩ - w_lim ⟨a₁, by omega⟩,
       w_lim ⟨b₂, by omega⟩ - w_lim ⟨a₂, by omega⟩⟫ = 0 := by
    intro a₁ b₁ a₂ b₂ h1 hb1 h2 hb2 hd
    rw [hwtel a₁ b₁ h1 hb1, hwtel a₂ b₂ h2 hb2, sum_inner]
    refine Finset.sum_eq_zero fun l₁ hl₁ => ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun l₂ hl₂ => ?_
    have hm1 : l₁ < m := by have := (Finset.mem_Ico.mp hl₁).2; omega
    have hm2 : l₂ < m := by have := (Finset.mem_Ico.mp hl₂).2; omega
    have hne' : l₁ ≠ l₂ := fun heq => Finset.disjoint_left.mp hd hl₁ (heq ▸ hl₂)
    rw [dif_pos hm1, dif_pos hm2]
    exact hw_orth ⟨l₁, hm1⟩ ⟨l₂, hm2⟩ (fun h => hne' (congrArg Fin.val h))
  have hw_step_ne : ∀ (a b : ℕ) (hlt : a < b) (hb : b ≤ m),
      w_lim ⟨b, by omega⟩ - w_lim ⟨a, by omega⟩ ≠ 0 := by
    intro a b hlt hb h0
    have ha : a < m := by omega
    have hmem : a ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
    have hinner : ⟪w_lim ⟨a + 1, by omega⟩ - w_lim ⟨a, by omega⟩,
        w_lim ⟨b, by omega⟩ - w_lim ⟨a, by omega⟩⟫ =
        ‖w_lim ⟨a + 1, by omega⟩ - w_lim ⟨a, by omega⟩‖ ^ 2 := by
      rw [hwtel a b hlt.le hb, inner_sum, Finset.sum_eq_single a]
      · rw [dif_pos ha, real_inner_self_eq_norm_sq]
      · intro l hl hne'
        have hlm : l < m := by have := (Finset.mem_Ico.mp hl).2; omega
        rw [dif_pos hlm]
        exact hw_orth ⟨a, ha⟩ ⟨l, hlm⟩ (fun h => hne' (congrArg Fin.val h).symm)
      · intro h; exact (h hmem).elim
    rw [h0, inner_zero_right] at hinner
    have hn0 : ‖w_lim ⟨a + 1, by omega⟩ - w_lim ⟨a, by omega⟩‖ = 0 := by
      have := hinner.symm; nlinarith [sq_nonneg ‖w_lim ⟨a + 1, by omega⟩ - w_lim ⟨a, by omega⟩‖]
    exact hw_ne ⟨a, ha⟩ (norm_eq_zero.mp hn0)
  have hworth_disj : ∀ l₁ l₂ l₃ l₄ : Fin (m + 1),
      (l₁ ≤ l₂ ∧ l₂ ≤ l₃ ∧ l₃ ≤ l₄) ∨ (l₃ ≤ l₄ ∧ l₄ ≤ l₁ ∧ l₁ ≤ l₂) →
      ⟪w_lim l₂ - w_lim l₁, w_lim l₄ - w_lim l₃⟫ = 0 := by
    intro l₁ l₂ l₃ l₄ h
    rcases h with ⟨h12, h23, h34⟩ | ⟨h34, h41, h12⟩
    · exact hworth_Ico l₁.val l₂.val l₃.val l₄.val h12 (Nat.le_of_lt_succ l₂.isLt)
        h34 (Nat.le_of_lt_succ l₄.isLt)
        (Finset.disjoint_left.mpr fun x hx1 hx2 => by
          have := (Finset.mem_Ico.mp hx1).2; have := (Finset.mem_Ico.mp hx2).1; omega)
    · exact hworth_Ico l₁.val l₂.val l₃.val l₄.val h12 (Nat.le_of_lt_succ l₂.isLt)
        h34 (Nat.le_of_lt_succ l₄.isLt)
        (Finset.disjoint_left.mpr fun x hx1 hx2 => by
          have := (Finset.mem_Ico.mp hx1).1; have := (Finset.mem_Ico.mp hx2).2; omega)
  refine two_scale_eventually_dissectable Γ hne hdisj hcov s hs_pos hs_lim pts v_lim c
    ?_ ?_ ?_ hv_aff hv_orth hv_ne ?_ ?_ haff_ev
  · intro i r hr
    have hri : (γ.pt r).1 = i := (Finset.mem_filter.mp hr).2
    dsimp only [pts, cayleyPt]
    rw [hri]
    have h1 : Tendsto (fun j => v j i + f j i) atTop (𝓝 (v_lim i + 0)) :=
      (hv_lim i).add (hf_lim i)
    have h2 : Tendsto (fun j => (s j * lam j i) • w j (γ.pt r).2) atTop (𝓝 ((0 * lam_lim i) • w_lim (γ.pt r).2)) :=
      (hs_lim.mul (hlam_lim i)).smul (hw_lim (γ.pt r).2)
    simpa [add_zero, zero_mul, zero_smul] using h1.add h2
  · intro i r₁ hr₁ r₂ hr₂
    have h1i : (γ.pt r₁).1 = i := (Finset.mem_filter.mp hr₁).2
    have h2i : (γ.pt r₂).1 = i := (Finset.mem_filter.mp hr₂).2
    have heq : ∀ j, (s j)⁻¹ • (pts j r₁ - pts j r₂) =
        lam j i • (w j (γ.pt r₁).2 - w j (γ.pt r₂).2) := by
      intro j
      dsimp only [pts, cayleyPt]
      rw [h1i, h2i]
      have hsub : (v j i + f j i + (s j * lam j i) • w j (γ.pt r₁).2) -
          (v j i + f j i + (s j * lam j i) • w j (γ.pt r₂).2) =
          (s j * lam j i) • (w j (γ.pt r₁).2 - w j (γ.pt r₂).2) := by
        rw [smul_sub]; abel
      rw [hsub, smul_smul, ← mul_assoc, inv_mul_cancel₀ (hs_pos j).ne', one_mul]
    have hc_eq : c r₁ - c r₂ = lam_lim i • (w_lim (γ.pt r₁).2 - w_lim (γ.pt r₂).2) := by
      dsimp only [c]; rw [h1i, h2i, smul_sub]
    rw [hc_eq]
    exact ((hlam_lim i).smul ((hw_lim (γ.pt r₁).2).sub (hw_lim (γ.pt r₂).2))).congr
      (fun j => (heq j).symm)
  · intro i
    let emb_fn : {r // r ∈ Γ i} → Fin (m + 1) := fun r => (γ.pt r.val).2
    have hemb_inj : Function.Injective emb_fn := fun r₁ r₂ h => by
      apply Subtype.ext
      apply γ.pt_injective
      apply Prod.ext
      · exact ((Finset.mem_filter.mp r₁.property).2).trans ((Finset.mem_filter.mp r₂.property).2).symm
      · exact h
    let S_snd : Finset (Fin (m + 1)) := Finset.univ.image emb_fn
    have hcard : S_snd.card = (Γ i).card := by
      rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_coe]
    let e_snd : Fin S_snd.card ≃o S_snd := S_snd.orderIsoOfFin rfl
    have hrange : (S_snd : Set (Fin (m + 1))) = Set.range emb_fn := by
      ext x; simp [S_snd]
    let e_inv : S_snd ≃ {r // r ∈ Γ i} :=
      (Equiv.setCongr hrange).trans (Equiv.ofInjective emb_fn hemb_inj).symm
    let e : Fin (Γ i).card ≃ {r // r ∈ Γ i} :=
      (finCongr hcard.symm).trans (e_snd.toEquiv.trans e_inv)
    have hval : ∀ k : Fin (Γ i).card, (γ.pt (e k).val).2 = (e_snd (finCongr hcard.symm k)).val := by
      intro k
      have h := (Equiv.ofInjective emb_fn hemb_inj).apply_symm_apply
        ((Equiv.setCongr hrange) (e_snd (finCongr hcard.symm k)))
      exact congrArg Subtype.val h
    have hmono : StrictMono (fun k : Fin (Γ i).card => (γ.pt (e k).val).2) := by
      intro k₁ k₂ hk
      dsimp only
      rw [hval k₁, hval k₂]
      exact e_snd.strictMono hk
    refine ⟨e, ?_, ?_⟩
    · intro k
      have hk1 : (γ.pt (e ⟨k.val + 1, by omega⟩).val).1 = i := (Finset.mem_filter.mp (e _).property).2
      have hk0 : (γ.pt (e ⟨k.val, by omega⟩).val).1 = i := (Finset.mem_filter.mp (e _).property).2
      have hlt_r : (e ⟨k.val, by omega⟩).val ≠ (e ⟨k.val + 1, by omega⟩).val := fun h => by
        have := e.injective (Subtype.ext h)
        have h1 := congrArg Fin.val this
        dsimp at h1
        omega
      have hlam_pos_i : 0 < lam_lim i := by
        rcases lt_or_gt_of_ne hlt_r with hlt | hgt
        · simpa [hk0] using hadm.pos_of_two_in_cluster (hk0.trans hk1.symm) hlt
        · simpa [hk1] using hadm.pos_of_two_in_cluster (hk1.trans hk0.symm) hgt
      dsimp only [c]; rw [hk1, hk0, ← smul_sub]
      apply smul_ne_zero hlam_pos_i.ne'
      have hlt : (γ.pt (e ⟨k.val, by omega⟩).val).2 < (γ.pt (e ⟨k.val + 1, by omega⟩).val).2 :=
        hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.val))
      exact hw_step_ne _ _ hlt (Nat.le_of_lt_succ (γ.pt _).2.isLt)
    · intro k₁ k₂ hne'
      have h1a : (γ.pt (e ⟨k₁.val + 1, by omega⟩).val).1 = i := (Finset.mem_filter.mp (e _).property).2
      have h1b : (γ.pt (e ⟨k₁.val, by omega⟩).val).1 = i := (Finset.mem_filter.mp (e _).property).2
      have h2a : (γ.pt (e ⟨k₂.val + 1, by omega⟩).val).1 = i := (Finset.mem_filter.mp (e _).property).2
      have h2b : (γ.pt (e ⟨k₂.val, by omega⟩).val).1 = i := (Finset.mem_filter.mp (e _).property).2
      dsimp only [c]; rw [h1a, h1b, h2a, h2b, ← smul_sub, ← smul_sub,
        real_inner_smul_left, real_inner_smul_right]
      suffices h0 : ⟪w_lim (γ.pt (e ⟨k₁.val + 1, by omega⟩).val).2 - w_lim (γ.pt (e ⟨k₁.val, by omega⟩).val).2,
          w_lim (γ.pt (e ⟨k₂.val + 1, by omega⟩).val).2 - w_lim (γ.pt (e ⟨k₂.val, by omega⟩).val).2⟫ = 0 by
        rw [h0, mul_zero, mul_zero]
      rcases lt_or_gt_of_ne (fun h => hne' (Fin.ext h)) with hlt | hgt
      · refine hworth_disj _ _ _ _ (Or.inl ⟨?_, ?_, ?_⟩)
        · exact (hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k₁.val))).le
        · exact hmono.monotone (Fin.mk_le_mk.mpr hlt)
        · exact (hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k₂.val))).le
      · refine hworth_disj _ _ _ _ (Or.inr ⟨?_, ?_, ?_⟩)
        · exact (hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k₂.val))).le
        · exact hmono.monotone (Fin.mk_le_mk.mpr hgt)
        · exact (hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k₁.val))).le
  · intro i₁ i₂ hne' r₁ hr₁ r₂ hr₂ r₃ hr₃ r₄ hr₄
    have h1 : (γ.pt r₁).1 = i₁ := (Finset.mem_filter.mp hr₁).2
    have h2 : (γ.pt r₂).1 = i₁ := (Finset.mem_filter.mp hr₂).2
    have h3 : (γ.pt r₃).1 = i₂ := (Finset.mem_filter.mp hr₃).2
    have h4 : (γ.pt r₄).1 = i₂ := (Finset.mem_filter.mp hr₄).2
    dsimp only [c]; rw [h1, h2, h3, h4, ← smul_sub, ← smul_sub,
      real_inner_smul_left, real_inner_smul_right]
    suffices h0 : ⟪w_lim (γ.pt r₁).2 - w_lim (γ.pt r₂).2,
        w_lim (γ.pt r₃).2 - w_lim (γ.pt r₄).2⟫ = 0 by
      rw [h0, mul_zero, mul_zero]
    have hpair : ∀ (a b c' d' : Fin (m + 1)),
        (a ≤ b ∧ b ≤ c' ∧ c' ≤ d') ∨ (b ≤ a ∧ a ≤ c' ∧ c' ≤ d') ∨
        (a ≤ b ∧ b ≤ d' ∧ d' ≤ c') ∨ (b ≤ a ∧ a ≤ d' ∧ d' ≤ c') →
        ⟪w_lim a - w_lim b, w_lim c' - w_lim d'⟫ = 0 := by
      intro a b c' d' hc
      rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have := hworth_disj a b c' d' (Or.inl ⟨h1, h2, h3⟩)
        rw [show w_lim a - w_lim b = -(w_lim b - w_lim a) by abel,
            show w_lim c' - w_lim d' = -(w_lim d' - w_lim c') by abel,
            inner_neg_left, inner_neg_right, neg_neg, this]
      · have := hworth_disj b a c' d' (Or.inl ⟨h1, h2, h3⟩)
        rw [show w_lim c' - w_lim d' = -(w_lim d' - w_lim c') by abel,
            inner_neg_right, this, neg_zero]
      · have := hworth_disj a b d' c' (Or.inl ⟨h1, h2, h3⟩)
        rw [show w_lim a - w_lim b = -(w_lim b - w_lim a) by abel,
            inner_neg_left, this, neg_zero]
      · exact hworth_disj b a d' c' (Or.inl ⟨h1, h2, h3⟩)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · refine hpair _ _ _ _ ?_
      have h13 : (γ.pt r₁).2 ≤ (γ.pt r₃).2 := γ.snd_le_of_fst_lt (by rw [h1, h3]; exact hlt)
      have h14 : (γ.pt r₁).2 ≤ (γ.pt r₄).2 := γ.snd_le_of_fst_lt (by rw [h1, h4]; exact hlt)
      have h23 : (γ.pt r₂).2 ≤ (γ.pt r₃).2 := γ.snd_le_of_fst_lt (by rw [h2, h3]; exact hlt)
      have h24 : (γ.pt r₂).2 ≤ (γ.pt r₄).2 := γ.snd_le_of_fst_lt (by rw [h2, h4]; exact hlt)
      rcases le_total (γ.pt r₁).2 (γ.pt r₂).2 with h12 | h21
      · rcases le_total (γ.pt r₃).2 (γ.pt r₄).2 with h34 | h43
        · exact Or.inl ⟨h12, h23, h34⟩
        · exact Or.inr (Or.inr (Or.inl ⟨h12, h24, h43⟩))
      · rcases le_total (γ.pt r₃).2 (γ.pt r₄).2 with h34 | h43
        · exact Or.inr (Or.inl ⟨h21, h13, h34⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨h21, h14, h43⟩))
    · rw [real_inner_comm]
      refine hpair _ _ _ _ ?_
      have h31 : (γ.pt r₃).2 ≤ (γ.pt r₁).2 := γ.snd_le_of_fst_lt (by rw [h3, h1]; exact hgt)
      have h32 : (γ.pt r₃).2 ≤ (γ.pt r₂).2 := γ.snd_le_of_fst_lt (by rw [h3, h2]; exact hgt)
      have h41 : (γ.pt r₄).2 ≤ (γ.pt r₁).2 := γ.snd_le_of_fst_lt (by rw [h4, h1]; exact hgt)
      have h42 : (γ.pt r₄).2 ≤ (γ.pt r₂).2 := γ.snd_le_of_fst_lt (by rw [h4, h2]; exact hgt)
      rcases le_total (γ.pt r₃).2 (γ.pt r₄).2 with h34 | h43
      · rcases le_total (γ.pt r₁).2 (γ.pt r₂).2 with h12 | h21
        · exact Or.inl ⟨h34, h41, h12⟩
        · exact Or.inr (Or.inr (Or.inl ⟨h34, h42, h21⟩))
      · rcases le_total (γ.pt r₁).2 (γ.pt r₂).2 with h12 | h21
        · exact Or.inr (Or.inl ⟨h43, h31, h12⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨h43, h32, h21⟩))
  · intro i r₁ hr₁ r₂ hr₂ i₁ i₂
    have h1 : (γ.pt r₁).1 = i := (Finset.mem_filter.mp hr₁).2
    have h2 : (γ.pt r₂).1 = i := (Finset.mem_filter.mp hr₂).2
    dsimp only [c]; rw [h1, h2, ← smul_sub, real_inner_smul_left,
      hvw_orth i₁ i₂ (γ.pt r₁).2 (γ.pt r₂).2, mul_zero]
end OrthoDev
end
section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace OrthoDev
set_option maxHeartbeats 5000000 in
lemma transfer_dissection_ord_of_hyp {d k : ℕ}
    (hHyp : Hyp k)
    (v : ℕ → Fin (k + 1) → E d) (v_lim : Fin (k + 1) → E d)
    (hv_aff : AffineIndependent ℝ v_lim)
    (hv_ev : ∀ᶠ j in atTop, AffineIndependent ℝ (v j)) :
    ∃ (P : ℕ) (α : Fin P → Fin (k + 1) → Fin (k + 1) → ℝ),
      (∀ p r i, 0 ≤ α p r i) ∧
      (∀ p r, ∑ i, α p r i = 1) ∧
      (∀ p (r : Fin k),
        (∑ i, α p r.succ i • v_lim i) - (∑ i, α p r.castSucc i • v_lim i) ≠ 0) ∧
      (∀ p (r₁ r₂ : Fin k), r₁ ≠ r₂ →
        ⟪(∑ i, α p r₁.succ i • v_lim i) - (∑ i, α p r₁.castSucc i • v_lim i),
         (∑ i, α p r₂.succ i • v_lim i) - (∑ i, α p r₂.castSucc i • v_lim i)⟫ = 0) ∧
      (∀ p, AffineIndependent ℝ (fun r => ∑ i, α p r i • v_lim i)) ∧
      ((⋃ p', convexHull ℝ (Set.range (fun r => ∑ i, α p' r i • v_lim i))) =
        convexHull ℝ (Set.range v_lim)) ∧
      (∀ᶠ j in atTop,
        (∀ p, AffineIndependent ℝ (fun r => ∑ i, α p r i • v j i)) ∧
        (⋃ p, convexHull ℝ (Set.range (fun r => ∑ i, α p r i • v j i))) =
          convexHull ℝ (Set.range (v j)) ∧
        (∀ p₁ p₂, p₁ ≠ p₂ →
          Disjoint
            (intrinsicInterior ℝ (convexHull ℝ (Set.range (fun r => ∑ i, α p₁ r i • v j i))))
            (intrinsicInterior ℝ (convexHull ℝ (Set.range (fun r => ∑ i, α p₂ r i • v j i)))))) := by
  have hHyp_ord : ∀ {d' : ℕ} (v' : Fin (k + 1) → E d'), AffineIndependent ℝ v' →
      ∃ (P : ℕ) (u : Fin P → Fin (k + 1) → E d'),
        (∀ p (r : Fin k), u p r.succ - u p r.castSucc ≠ 0) ∧
        (∀ p (r₁ r₂ : Fin k), r₁ ≠ r₂ → ⟪u p r₁.succ - u p r₁.castSucc, u p r₂.succ - u p r₂.castSucc⟫ = 0) ∧
        (∀ p, AffineIndependent ℝ (u p)) ∧
        (⋃ p, convexHull ℝ (Set.range (u p))) = convexHull ℝ (Set.range v') ∧
        (∀ p₁ p₂, p₁ ≠ p₂ →
          Disjoint (intrinsicInterior ℝ (convexHull ℝ (Set.range (u p₁))))
            (intrinsicInterior ℝ (convexHull ℝ (Set.range (u p₂))))) := by
    intro d' v' hv'
    obtain ⟨P, u0, hu0_ortho, _, hu0_cov, hu0_disj⟩ := hHyp v' hv'
    choose u hu_ne hu_orth hu_eq using hu0_ortho
    refine ⟨P, u, hu_ne, hu_orth, ?_, ?_, ?_⟩
    · intro p
      have hli : LinearIndependent ℝ (fun r : Fin k => u p r.succ - u p r.castSucc) :=
        linearIndependent_of_ne_zero_of_inner_eq_zero (hu_ne p) (fun i j hij => hu_orth p i j hij)
      have htel : ∀ r : Fin k, u p r.succ - u p 0 =
          ∑ l : Fin k, (if l.val ≤ r.val then u p l.succ - u p l.castSucc else 0) := by
        intro r
        have hind : ∀ (n : ℕ) (hn : n < k),
            u p ⟨n + 1, by omega⟩ - u p 0 =
              ∑ l : Fin k, (if l.val ≤ n then u p l.succ - u p l.castSucc else 0) := by
          intro n
          induction n with
          | zero =>
            intro hn
            rw [Finset.sum_eq_single ⟨0, hn⟩]
            · simp
            · intro l _ hne
              have : ¬ l.val ≤ 0 := by
                intro hle
                exact hne (Fin.ext (by dsimp; omega))
              simp [this]
            · intro h; exact (h (Finset.mem_univ _)).elim
          | succ n ih =>
            intro hn
            have hsplit : (∑ l : Fin k, if l.val ≤ n + 1 then u p l.succ - u p l.castSucc else 0) =
                (∑ l : Fin k, if l.val ≤ n then u p l.succ - u p l.castSucc else 0) +
                (u p ⟨n + 2, by omega⟩ - u p ⟨n + 1, by omega⟩) := by
              have hcongr : ∀ l : Fin k,
                  (if l.val ≤ n + 1 then u p l.succ - u p l.castSucc else 0) =
                  (if l.val ≤ n then u p l.succ - u p l.castSucc else 0) +
                  (if l = ⟨n + 1, hn⟩ then u p l.succ - u p l.castSucc else 0) := fun l => by
                by_cases h1 : l.val ≤ n
                · have h2 : l.val ≤ n + 1 := by omega
                  have h3 : l ≠ ⟨n + 1, hn⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega
                  simp [h1, h2, h3]
                · by_cases h2 : l.val = n + 1
                  · have h3 : l = ⟨n + 1, hn⟩ := Fin.ext h2
                    simp [h3]
                  · have h3 : l ≠ ⟨n + 1, hn⟩ := fun h => h2 (congrArg Fin.val h)
                    have h4 : ¬ l.val ≤ n + 1 := by omega
                    simp [h1, h3, h4]
              simp_rw [hcongr]
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
              simp [Fin.succ, Fin.castSucc]
            rw [hsplit, ← ih (by omega)]
            have hsucc_eq : (⟨n + 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨n + 2, by omega⟩ := rfl
            rw [hsucc_eq]; abel
        exact hind r.val r.isLt
      have hli_vsub : LinearIndependent ℝ (fun r : Fin k => u p r.succ - u p 0) := by
        rw [Fintype.linearIndependent_iff] at hli ⊢
        intro c hc
        have hsum0 : ∑ r : Fin k, (∑ l : Fin k, if r.val ≤ l.val then c l else 0) •
            (u p r.succ - u p r.castSucc) = 0 := by
          calc ∑ r : Fin k, (∑ l : Fin k, if r.val ≤ l.val then c l else 0) •
                (u p r.succ - u p r.castSucc)
              = ∑ r : Fin k, ∑ l : Fin k,
                  (if r.val ≤ l.val then c l • (u p r.succ - u p r.castSucc) else 0) :=
                Finset.sum_congr rfl fun r _ => by
                  rw [Finset.sum_smul]
                  exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
            _ = ∑ l : Fin k, ∑ r : Fin k,
                  (if r.val ≤ l.val then c l • (u p r.succ - u p r.castSucc) else 0) := Finset.sum_comm
            _ = ∑ l : Fin k, c l • (u p l.succ - u p 0) :=
                Finset.sum_congr rfl fun l _ => by
                  rw [htel l, Finset.smul_sum]
                  exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
            _ = 0 := hc
        have htail := hli _ hsum0
        have hback : ∀ (t : ℕ) (ht : t < k), c ⟨k - 1 - t, by omega⟩ = 0 := by
          intro t
          induction t using Nat.strongRecOn with
          | ind t ih =>
            intro ht
            have h0 := htail ⟨k - 1 - t, by omega⟩
            rw [Finset.sum_eq_single ⟨k - 1 - t, by omega⟩] at h0
            · simpa using h0
            · intro l _ hne
              split_ifs with hle
              · dsimp at hle
                have hne_val : l.val ≠ k - 1 - t := fun h => hne (Fin.ext (by dsimp; omega))
                have hlt_k : l.val < k := l.isLt
                have hcl := ih (k - 1 - l.val) (by omega) (by omega)
                have hidx : (⟨k - 1 - (k - 1 - l.val), by omega⟩ : Fin k) = l :=
                  Fin.ext (by dsimp; omega)
                simpa [hidx] using hcl
              · rfl
            · intro h; exact (h (Finset.mem_univ _)).elim
        intro l
        have hlt_l : l.val < k := l.isLt
        have := hback (k - 1 - l.val) (by omega)
        have hidx : (⟨k - 1 - (k - 1 - l.val), by omega⟩ : Fin k) = l :=
          Fin.ext (by dsimp; omega)
        simpa [hidx] using this
      rw [affineIndependent_iff_linearIndependent_vsub ℝ (u p) (0 : Fin (k + 1))]
      let e : {x : Fin (k + 1) // x ≠ 0} ≃ Fin k :=
        { toFun := fun x => x.1.pred x.2
          invFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
          left_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2)
          right_inv := fun i => Fin.pred_succ i }
      have hcomp : (fun x : {x : Fin (k + 1) // x ≠ 0} => u p x.1 -ᵥ u p 0) =
          (fun i : Fin k => u p i.succ - u p 0) ∘ e := by
        funext x
        simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Fin.succ_pred, vsub_eq_sub]
      rw [hcomp]
      exact hli_vsub.comp e e.injective
    · simp_rw [← hu_eq]; exact hu0_cov
    · intro p₁ p₂ hne; simp_rw [← hu_eq]; exact hu0_disj p₁ p₂ hne
  obtain ⟨P, u, hu_ne, hu_orth, hu_aff, hu_cov, hu_disj⟩ := hHyp_ord v_lim hv_aff
  have hu_mem : ∀ p r, u p r ∈ convexHull ℝ (Set.range v_lim) := fun p r => by
    rw [← hu_cov]; exact Set.mem_iUnion.mpr ⟨p, subset_convexHull ℝ _ ⟨r, rfl⟩⟩
  choose α hα_nn hα_sum hα_eq using fun p r => (mem_convexHull_range_iff_weights_fintype v_lim).mp (hu_mem p r)
  have φ_inj : ∀ {d' : ℕ} (a : Fin (k + 1) → E d'), AffineIndependent ℝ a →
      ∀ (w₁ w₂ : Fin (k + 1) → ℝ), ∑ i, w₁ i = 1 → ∑ i, w₂ i = 1 →
        (∑ i, w₁ i • a i = ∑ i, w₂ i • a i) → w₁ = w₂ := by
    intro d' a ha w₁ w₂ hs₁ hs₂ heq
    have h0 : ∑ i, (w₁ i - w₂ i) • a i = 0 := by simp_rw [sub_smul, Finset.sum_sub_distrib, heq, sub_self]
    have hsum0 : ∑ i, (w₁ i - w₂ i) = 0 := by rw [Finset.sum_sub_distrib, hs₁, hs₂, sub_self]
    have hw := (affineIndependent_iff.mp ha) Finset.univ (fun i => w₁ i - w₂ i) hsum0 h0
    ext i; exact sub_eq_zero.mp (hw i (Finset.mem_univ i))
  have haff_transfer : ∀ j p, AffineIndependent ℝ (v j) →
      AffineIndependent ℝ (fun r => ∑ i, α p r i • v j i) := by
    intro j p hvj
    rw [affineIndependent_iff]
    intro s w hw_sum hw_zero i hi
    have hzero_v : ∑ l : Fin (k + 1), (∑ r ∈ s, w r * α p r l) • v j l = 0 := by
      calc ∑ l, (∑ r ∈ s, w r * α p r l) • v j l
          = ∑ l, ∑ r ∈ s, (w r * α p r l) • v j l := Finset.sum_congr rfl fun l _ => Finset.sum_smul
        _ = ∑ r ∈ s, ∑ l, (w r * α p r l) • v j l := Finset.sum_comm
        _ = ∑ r ∈ s, w r • (∑ l, α p r l • v j l) :=
            Finset.sum_congr rfl fun r _ => by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ => mul_smul _ _ _
        _ = 0 := hw_zero
    have hsum_v : ∑ l : Fin (k + 1), (∑ r ∈ s, w r * α p r l) = 0 := by
      rw [Finset.sum_comm]
      calc ∑ r ∈ s, ∑ l, w r * α p r l
          = ∑ r ∈ s, w r * (∑ l, α p r l) := Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ r ∈ s, w r := Finset.sum_congr rfl fun r _ => by rw [hα_sum p r, mul_one]
        _ = 0 := hw_sum
    have hcoeff_zero := (affineIndependent_iff.mp hvj) Finset.univ
      (fun l => ∑ r ∈ s, w r * α p r l) hsum_v hzero_v
    have hzero_lim : ∑ r ∈ s, w r • u p r = 0 := by
      calc ∑ r ∈ s, w r • u p r
          = ∑ r ∈ s, w r • (∑ l, α p r l • v_lim l) := Finset.sum_congr rfl fun r _ => by rw [hα_eq p r]
        _ = ∑ r ∈ s, ∑ l, (w r * α p r l) • v_lim l :=
            Finset.sum_congr rfl fun r _ => by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ => (mul_smul _ _ _).symm
        _ = ∑ l, ∑ r ∈ s, (w r * α p r l) • v_lim l := Finset.sum_comm
        _ = ∑ l, (∑ r ∈ s, w r * α p r l) • v_lim l := Finset.sum_congr rfl fun l _ => Finset.sum_smul.symm
        _ = ∑ l, (0 : ℝ) • v_lim l := Finset.sum_congr rfl fun l _ => by rw [hcoeff_zero l (Finset.mem_univ l)]
        _ = 0 := by simp
    exact (affineIndependent_iff.mp (hu_aff p)) s w hw_sum hzero_lim i hi
  have hu_lim_eq : ∀ p, (fun r => ∑ i, α p r i • v_lim i) = u p := fun p => funext (hα_eq p)
  refine ⟨P, α, hα_nn, hα_sum,
    fun p r => by simp_rw [hα_eq]; exact hu_ne p r,
    fun p r₁ r₂ h => by simp_rw [hα_eq]; exact hu_orth p r₁ r₂ h,
    fun p => by rw [hu_lim_eq p]; exact hu_aff p,
    by simp_rw [hu_lim_eq]; exact hu_cov,
    ?_⟩
  filter_upwards [hv_ev] with j hvj
  refine ⟨fun p => haff_transfer j p hvj, ?_, ?_⟩
  · ext x; constructor
    · rintro ⟨_, ⟨p, rfl⟩, hx⟩
      refine convexHull_min ?_ (convex_convexHull ℝ _) hx
      rintro _ ⟨r, rfl⟩
      exact (mem_convexHull_range_iff_weights_fintype (v j)).mpr ⟨α p r, hα_nn p r, hα_sum p r, rfl⟩
    · intro hx
      obtain ⟨β, hβ_nn, hβ_sum, rfl⟩ := (mem_convexHull_range_iff_weights_fintype (v j)).mp hx
      have hy_mem : ∑ i, β i • v_lim i ∈ convexHull ℝ (Set.range v_lim) :=
        (mem_convexHull_range_iff_weights_fintype v_lim).mpr ⟨β, hβ_nn, hβ_sum, rfl⟩
      rw [← hu_cov] at hy_mem
      obtain ⟨p, hpy⟩ := Set.mem_iUnion.mp hy_mem
      obtain ⟨t, ht_nn, ht_sum, hty⟩ := (mem_convexHull_range_iff_weights_fintype (u p)).mp hpy
      have hw_eq : (fun i => ∑ r, t r * α p r i) = β := by
        refine φ_inj v_lim hv_aff (fun i => ∑ r, t r * α p r i) β ?_ hβ_sum ?_
        · rw [Finset.sum_comm]
          calc ∑ r, ∑ i, t r * α p r i
              = ∑ r, t r * ∑ i, α p r i := Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
            _ = ∑ r, t r := Finset.sum_congr rfl fun r _ => by rw [hα_sum p r, mul_one]
            _ = 1 := ht_sum
        · calc ∑ i, (∑ r, t r * α p r i) • v_lim i
              = ∑ i, ∑ r, (t r * α p r i) • v_lim i := Finset.sum_congr rfl fun i _ => Finset.sum_smul
            _ = ∑ r, ∑ i, (t r * α p r i) • v_lim i := Finset.sum_comm
            _ = ∑ r, t r • (∑ i, α p r i • v_lim i) :=
                Finset.sum_congr rfl fun r _ => by
                  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
            _ = ∑ r, t r • u p r := Finset.sum_congr rfl fun r _ => by rw [hα_eq p r]
            _ = ∑ i, β i • v_lim i := hty
      refine Set.mem_iUnion.mpr ⟨p, (mem_convexHull_range_iff_weights_fintype _).mpr ⟨t, ht_nn, ht_sum, ?_⟩⟩
      calc ∑ r, t r • (∑ i, α p r i • v j i)
          = ∑ r, ∑ i, (t r * α p r i) • v j i :=
            Finset.sum_congr rfl fun r _ => by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm
        _ = ∑ i, ∑ r, (t r * α p r i) • v j i := Finset.sum_comm
        _ = ∑ i, (∑ r, t r * α p r i) • v j i := Finset.sum_congr rfl fun i _ => Finset.sum_smul.symm
        _ = ∑ i, β i • v j i := Finset.sum_congr rfl fun i _ => by rw [congrFun hw_eq i]
  · intro p₁ p₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    obtain ⟨t₁, ht₁_pos, ht₁_sum, htx₁⟩ := mem_intrinsicInterior_simplex_pos (haff_transfer j p₁ hvj) hx₁
    obtain ⟨t₂, ht₂_pos, ht₂_sum, htx₂⟩ := mem_intrinsicInterior_simplex_pos (haff_transfer j p₂ hvj) hx₂
    have hcoeff : (fun i => ∑ r, t₁ r * α p₁ r i) = (fun i => ∑ r, t₂ r * α p₂ r i) := by
      refine φ_inj (v j) hvj _ _ ?_ ?_ ?_
      · rw [Finset.sum_comm]
        calc ∑ r, ∑ i, t₁ r * α p₁ r i
            = ∑ r, t₁ r * ∑ i, α p₁ r i := Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ r, t₁ r := Finset.sum_congr rfl fun r _ => by rw [hα_sum p₁ r, mul_one]
          _ = 1 := ht₁_sum
      · rw [Finset.sum_comm]
        calc ∑ r, ∑ i, t₂ r * α p₂ r i
            = ∑ r, t₂ r * ∑ i, α p₂ r i := Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ r, t₂ r := Finset.sum_congr rfl fun r _ => by rw [hα_sum p₂ r, mul_one]
          _ = 1 := ht₂_sum
      · calc ∑ i, (∑ r, t₁ r * α p₁ r i) • v j i
            = ∑ i, ∑ r, (t₁ r * α p₁ r i) • v j i := Finset.sum_congr rfl fun i _ => Finset.sum_smul
          _ = ∑ r, ∑ i, (t₁ r * α p₁ r i) • v j i := Finset.sum_comm
          _ = ∑ r, t₁ r • (∑ i, α p₁ r i • v j i) :=
              Finset.sum_congr rfl fun r _ => by
                rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
          _ = x := htx₁
          _ = ∑ r, t₂ r • (∑ i, α p₂ r i • v j i) := htx₂.symm
          _ = ∑ r, ∑ i, (t₂ r * α p₂ r i) • v j i :=
              Finset.sum_congr rfl fun r _ => by
                rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm
          _ = ∑ i, ∑ r, (t₂ r * α p₂ r i) • v j i := Finset.sum_comm
          _ = ∑ i, (∑ r, t₂ r * α p₂ r i) • v j i := Finset.sum_congr rfl fun i _ => Finset.sum_smul.symm
    let y : E d := ∑ i, (∑ r, t₁ r * α p₁ r i) • v_lim i
    have hy₁ : y ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range (u p₁))) := by
      have : y = ∑ r, t₁ r • u p₁ r := by
        calc y = ∑ i, ∑ r, (t₁ r * α p₁ r i) • v_lim i := Finset.sum_congr rfl fun i _ => Finset.sum_smul
          _ = ∑ r, ∑ i, (t₁ r * α p₁ r i) • v_lim i := Finset.sum_comm
          _ = ∑ r, t₁ r • (∑ i, α p₁ r i • v_lim i) :=
              Finset.sum_congr rfl fun r _ => by
                rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
          _ = ∑ r, t₁ r • u p₁ r := Finset.sum_congr rfl fun r _ => by rw [hα_eq p₁ r]
      rw [this]; exact mem_intrinsicInterior_simplex_of_pos (hu_aff p₁) ht₁_pos ht₁_sum
    have hy₂ : y ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range (u p₂))) := by
      have : y = ∑ r, t₂ r • u p₂ r := by
        calc y = ∑ i, (∑ r, t₂ r * α p₂ r i) • v_lim i :=
              Finset.sum_congr rfl fun i _ => by rw [congrFun hcoeff i]
          _ = ∑ i, ∑ r, (t₂ r * α p₂ r i) • v_lim i := Finset.sum_congr rfl fun i _ => Finset.sum_smul
          _ = ∑ r, ∑ i, (t₂ r * α p₂ r i) • v_lim i := Finset.sum_comm
          _ = ∑ r, t₂ r • (∑ i, α p₂ r i • v_lim i) :=
              Finset.sum_congr rfl fun r _ => by
                rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
          _ = ∑ r, t₂ r • u p₂ r := Finset.sum_congr rfl fun r _ => by rw [hα_eq p₂ r]
      rw [this]; exact mem_intrinsicInterior_simplex_of_pos (hu_aff p₂) ht₂_pos ht₂_sum
    exact Set.disjoint_left.mp (hu_disj p₁ p₂ hne) hy₁ hy₂
end OrthoDev
end
section
namespace OrthoDev
open Set
open scoped RealInnerProductSpace Topology
set_option maxHeartbeats 5000000 in
lemma rel_iff_full {d : ℕ} (S : Set (E d)) :
    HasRelOrthoDissection (m := d) S ↔ HasFullDissection S := by
  have top : ∀ w : Fin (d+1) → E d, AffineIndependent ℝ w →
      intrinsicInterior ℝ (convexHull ℝ (Set.range w)) =
        interior (convexHull ℝ (Set.range w)) := by
    intro w hw
    apply intrinsicInterior_eq_interior_of_span_top
    rw [affineSpan_convexHull]
    exact hw.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E])
  constructor
  · rintro ⟨k, w, hO, hA, hU, hD⟩
    refine ⟨k, fun i => convexHull ℝ (Set.range (w i)), hO, hU, ?_⟩
    intro i j hij
    rw [← top _ (hA i), ← top _ (hA j)]
    exact hD i j hij
  · rintro ⟨k, T, hO, hU, hD⟩
    choose w hs ho he using hO
    have ha := fun i => affineIndependent_of_ortho_steps (w i) (hs i) (ho i)
    refine ⟨k, w, fun i => ⟨w i,hs i,ho i,rfl⟩, ha, ?_, ?_⟩
    · simpa only [he] using hU
    intro i j hij
    rw [top _ (ha i), top _ (ha j), ← he, ← he]
    exact hD i j hij
set_option maxHeartbeats 5000000 in
lemma rel_isometric_embedding {d m k : ℕ} (f : E k →ₗᵢ[ℝ] E d) {S : Set (E k)}
    (h : HasRelOrthoDissection (m := m) S) :
    HasRelOrthoDissection (m := m) (f '' S) := by
  obtain ⟨n, w, ho, ha, hu, hd⟩ := h
  have he (i : Fin n) : convexHull ℝ (Set.range (f ∘ w i)) =
      f '' convexHull ℝ (Set.range (w i)) := by
    rw [Set.range_comp]
    exact (f.toLinearMap.toAffineMap.image_convexHull _).symm
  refine ⟨n, fun i => f ∘ w i, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [he]
    exact isOrthoschemeIn_linearIsometry f (ho i)
  · exact fun i => (ha i).map' f.toLinearMap.toAffineMap f.injective
  · simp_rw [he]
    rw [← Set.image_iUnion, hu]
  · intro i j hij
    have hfi (A : Set (E k)) : intrinsicInterior ℝ (f '' A) =
        f '' intrinsicInterior ℝ A := f.toAffineIsometry.intrinsicInterior_image _
    rw [he, he, hfi, hfi]
    exact Set.disjoint_image_of_injective f.injective (hd i j hij)
set_option maxHeartbeats 5000000 in
lemma hyp_of_full {k : ℕ} (h : ∀ v : Fin (k + 1) → E k,
    AffineIndependent ℝ v → HasFullDissection (convexHull ℝ (Set.range v))) :
    Hyp k := by
  intro d v hv
  let W := vectorSpan ℝ (Set.range v)
  have hf : Module.finrank ℝ W = k := by
    have ht := hv.finrank_vectorSpan_add_one
    rw [Fintype.card_fin] at ht
    exact Nat.add_right_cancel ht
  let B := (stdOrthonormalBasis ℝ W).reindex (finCongr hf)
  let f : E k →ₗᵢ[ℝ] E d := W.subtypeₗᵢ.comp B.repr.symm.toLinearIsometry
  let w : Fin (k+1) → W := fun i => ⟨v i - v 0,
    vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self 0)⟩
  let u : Fin (k+1) → E k := B.repr ∘ w
  let t := AffineIsometryEquiv.vaddConst ℝ (v 0)
  have he : t ∘ (f ∘ u) = v := by
    funext i
    change (B.repr.symm (B.repr (w i)) : W).val + v 0 = v i
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact sub_add_cancel _ _
  have ha : AffineIndependent ℝ u := by
    apply AffineIndependent.of_comp f.toLinearMap.toAffineMap
    apply AffineIndependent.of_comp t.toAffineEquiv.toAffineMap
    change AffineIndependent ℝ (t ∘ (f ∘ u))
    rwa [he]
  have hh := rel_isometric_embedding f ((rel_iff_full _).mpr (h u ha))
  have hx := (hasRelOrthoDissection_isometry_iff t _).mpr hh
  have he' : t '' (f '' convexHull ℝ (Set.range u)) = convexHull ℝ (Set.range v) := by
    rw [← he, Set.range_comp t (f ∘ u), Set.range_comp f u]
    exact (congrArg (Set.image t) (f.toLinearMap.toAffineMap.image_convexHull (Set.range u))).trans
      (t.toAffineEquiv.toAffineMap.image_convexHull _)
  rwa [he'] at hx
end OrthoDev
end
section
section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace OrthoDev
private lemma path_step {k m : ℕ} (γ : LatticePath k m)
    {a b : Fin (k+m+1)} (h : b.val = a.val + 1) :
    ((γ.pt b).1.val = (γ.pt a).1.val + 1 ∧ (γ.pt b).2.val = (γ.pt a).2.val) ∨
    ((γ.pt b).1.val = (γ.pt a).1.val ∧ (γ.pt b).2.val = (γ.pt a).2.val + 1) := by
  let r : Fin (k+m) := ⟨a.val, by omega⟩
  have hb : b = r.succ := Fin.ext h
  rw [hb]
  exact γ.step_valid r
private lemma improve_path {k m : ℕ} (γ : LatticePath k m)
    (a b c : Fin (k+m+1)) (hab : b.val = a.val + 1) (hbc : c.val = b.val + 1)
    (h1 : (γ.pt c).1.val = (γ.pt a).1.val + 1)
    (h2 : (γ.pt c).2.val = (γ.pt a).2.val + 1)
    (t : Fin (k+1)) (ht : t = (γ.pt a).1 ∨ t = (γ.pt c).1)
    (p : Fin (k+1) → ℕ) (hp : p (γ.pt b).1 < p t) :
    ∃ δ : LatticePath k m, (∀ r, r ≠ b → δ.pt r = γ.pt r) ∧
      ∑ r, p (γ.pt r).1 < ∑ r, p (δ.pt r).1 := by
  let u := if t = (γ.pt a).1 then (γ.pt c).2 else (γ.pt a).2
  let f := Function.update γ.pt b (t,u)
  have he (r) (hr : r ≠ b) : f r = γ.pt r := Function.update_of_ne hr _ _
  have hb : f b = (t,u) := Function.update_self _ _ _
  let δ : LatticePath k m := {
    pt := f
    start_eq := by rw [he _ (by simp only [ne_eq, Fin.ext_iff]; omega)]; exact γ.start_eq
    end_eq := by rw [he _ (by simp only [ne_eq, Fin.ext_iff]; omega)]; exact γ.end_eq
    step_valid := by
      intro r
      have hr : r.succ.val = r.castSucc.val + 1 := rfl
      by_cases h : r.succ = b
      · have h' : r.castSucc = a := Fin.ext (by omega)
        rw [h, h', hb, he a (by omega)]
        dsimp only [u]
        split_ifs <;> omega
      by_cases h' : r.castSucc = b
      · have hc : r.succ = c := Fin.ext (by omega)
        rw [hc, h', hb, he c (by omega)]
        dsimp only [u]
        split_ifs <;> omega
      rw [he _ h, he _ h']
      exact γ.step_valid r }
  refine ⟨δ, he, ?_⟩
  change ∑ r, p (γ.pt r).1 < ∑ r, p (f r).1
  apply Finset.sum_lt_sum
  · intro r _
    by_cases h : r = b
    · rw [h,hb]; exact hp.le
    · rw [he r h]
  · exact ⟨b,Finset.mem_univ _,by rw [hb]; exact hp⟩
set_option maxHeartbeats 5000000 in
lemma lem_stairs_cover_adm {d k m : ℕ}
    (v : Fin (k + 1) → E d) (w : Fin (m + 1) → E d)
    (f : Fin (k + 1) → E d) (lam : Fin (k + 1) → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hpos : ∃ i₀ : Fin (k + 1), 0 < lam i₀)
    {x : E d} (hx : x ∈ cayleySolid v w f lam) :
    ∃ γ : LatticePath k m, γ.IsAdmissible lam ∧
      x ∈ convexHull ℝ (Set.range (fun r => cayleyPt v w f lam (γ.pt r))) := by
  letI : Fintype (LatticePath k m) :=
    Fintype.ofInjective (fun γ : LatticePath k m => γ.pt)
      (fun γ₁ γ₂ h => by cases γ₁; cases γ₂; congr)
  classical
  obtain ⟨z,hz⟩ := hpos
  let p (i : Fin (k+1)) := if 0 < lam i then k+1 else
    if i.val < z.val then i.val else k-i.val
  let P (γ : LatticePath k m) := ∑ r, p (γ.pt r).1
  let M (γ : LatticePath k m) := x ∈ convexHull ℝ (Set.range (fun r => cayleyPt v w f lam (γ.pt r)))
  let S := Finset.univ.filter M
  have hS : S.Nonempty := by
    obtain ⟨γ,hγ⟩ := lem_stairs_cover v w f lam hlam hx
    exact ⟨γ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hγ⟩⟩
  obtain ⟨γ,hγ,hm⟩ := S.exists_max_image P hS
  have hxγ : M γ := (Finset.mem_filter.mp hγ).2
  refine ⟨γ, ?_, hxγ⟩
  intro r hr
  have hrs : r.succ.val = r.castSucc.val + 1 := rfl
  let i := (γ.pt r.castSucc).1
  have hr' : (γ.pt r.succ).1 = i := Fin.ext (by have := γ.step_valid r; dsimp [i]; omega)
  by_contra hn
  have hzi : i ≠ z := fun e => hn (show 0 < lam i by rwa [e])
  have hl : lam i = 0 := le_antisymm (le_of_not_gt hn) (hlam _)
  have aux (a b c : Fin (k+m+1)) (hab : b.val = a.val+1) (hbc : c.val = b.val+1)
      (ha : (γ.pt c).1.val = (γ.pt a).1.val + 1)
      (hc : (γ.pt c).2.val = (γ.pt a).2.val + 1)
      (hb : (γ.pt b).1 = i)
      (t : Fin (k+1)) (ht : t = (γ.pt a).1 ∨ t = (γ.pt c).1)
      (hp : p i < p t)
      (hrep : (γ.pt a).1 = i ∨ (γ.pt c).1 = i) : False := by
    obtain ⟨δ,he,hi⟩ := improve_path γ a b c hab hbc ha hc t ht p (hb.symm ▸ hp)
    apply (not_lt_of_ge (hm δ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))) hi
    apply convexHull_mono _ hxγ
    rintro _ ⟨s,rfl⟩
    by_cases hs : s = b
    · subst s
      rcases hrep with h | h
      · exact ⟨a, by simp [he a (by omega),cayleyPt,h,hb,hl]⟩
      · exact ⟨c, by simp [he c (by omega),cayleyPt,h,hb,hl]⟩
    · exact ⟨s, by simp only [he s hs]⟩
  let R := Finset.univ.filter (fun b => (γ.pt b).1 = i)
  have hR (b) (e : (γ.pt b).1 = i) : b ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
  have hne : R.Nonempty := ⟨r.succ,hR _ hr'⟩
  rcases lt_or_gt_of_ne hzi with h | h
  · let b := R.max' hne
    have hb : (γ.pt b).1 = i := (Finset.mem_filter.mp (R.max'_mem hne)).2
    have hbr : r.succ ≤ b := R.le_max' _ (hR _ hr')
    have hlt : b.val < k + m := by
      by_contra! hh
      have e : b = ⟨k+m, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [e, γ.end_eq] at hb
      simp only [Fin.ext_iff] at hb
      omega
    let a : Fin (k+m+1) := ⟨b.val-1,by omega⟩
    let c : Fin (k+m+1) := ⟨b.val+1,by omega⟩
    have hab : b.val = a.val+1 := by dsimp [a]; omega
    have hbc : c.val = b.val+1 := rfl
    have hci : (γ.pt c).1 ≠ i := fun e => by
      have : c ≤ b := R.le_max' _ (hR _ e)
      omega
    have hia : i.val ≤ (γ.pt a).1.val := γ.fst_mono (show r.castSucc ≤ a by omega)
    have h₁ := path_step γ hab
    have h₂ := path_step γ hbc
    refine aux a b c hab hbc (by omega) (by omega) hb _ (Or.inr rfl) ?_ (Or.inl (by omega))
    have hn' : ¬ 0 < lam i := hn
    by_cases heq : (γ.pt c).1 = z
    · rw [heq]; simp only [p,if_neg hn',if_pos hz]; split_ifs <;> omega
    simp only [p,if_neg hn']
    split_ifs <;> omega
  · let b := R.min' hne
    have hb : (γ.pt b).1 = i := (Finset.mem_filter.mp (R.min'_mem hne)).2
    have hbr : b ≤ r.castSucc := R.min'_le _ (hR _ rfl)
    have hlt : 0 < b.val := by
      by_contra! hh
      have e : b = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [e, γ.start_eq] at hb
      simp only [Fin.ext_iff] at hb
      omega
    let a : Fin (k+m+1) := ⟨b.val-1,by omega⟩
    let c : Fin (k+m+1) := ⟨b.val+1,by omega⟩
    have hab : b.val = a.val+1 := by dsimp [a]; omega
    have hbc : c.val = b.val+1 := rfl
    have hai : (γ.pt a).1 ≠ i := fun e => by
      have : b ≤ a := R.min'_le _ (hR _ e)
      omega
    have hci := γ.fst_mono (show c ≤ r.succ by omega)
    rw [hr'] at hci
    have h₁ := path_step γ hab
    have h₂ := path_step γ hbc
    refine aux a b c hab hbc (by omega) (by omega) hb _ (Or.inl rfl) ?_ (Or.inr (by omega))
    have hn₂ : ¬ 0 < lam i := hn; simp only [p,if_neg hn₂]
    split_ifs <;> omega
end OrthoDev
end
end
section
section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace OrthoDev
set_option maxHeartbeats 5000000 in
lemma pos_cayleySolid {d k m : ℕ}
    (v : Fin (k + 1) → E d) (w : Fin (m + 1) → E d)
    (f : Fin (k + 1) → E d) (lam : Fin (k + 1) → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hpos : ∃ i, 0 < lam i)
    {x : E d} (hx : x ∈ interior (cayleySolid v w f lam)) :
    ∃ α : Fin (k+1) → ℝ, ∃ β : Fin (m+1) → ℝ,
      (∀ i, 0 < α i) ∧ (∀ i, 0 < β i) ∧ ∑ i, α i = 1 ∧ ∑ i, β i = 1 ∧
      x = (∑ i, α i • (v i + f i)) + (∑ i, α i * lam i) • (∑ j, β j • w j) := by
  let α₁ : Fin (k+1) → ℝ := fun _ => ((k : ℝ)+1)⁻¹
  let β₁ : Fin (m+1) → ℝ := fun _ => ((m : ℝ)+1)⁻¹
  have hα₁ : ∀ i, 0 < α₁ i := by intro; unfold α₁; positivity
  have hβ₁ : ∀ i, 0 < β₁ i := by intro; unfold β₁; positivity
  have hα₁s : ∑ i, α₁ i = 1 := by simp [α₁, mul_inv_cancel₀ (show (k : ℝ)+1 ≠ 0 by positivity)]
  have hβ₁s : ∑ i, β₁ i = 1 := by simp [β₁, mul_inv_cancel₀ (show (m : ℝ)+1 ≠ 0 by positivity)]
  let y := (∑ i, α₁ i • (v i + f i)) + (∑ i, α₁ i * lam i) • (∑ j, β₁ j • w j)
  have ht : Tendsto (fun t : ℝ => x + t • (x-y)) (𝓝[>] 0) (𝓝 x) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := x)).add (h.smul_const (x-y))
  have ha₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0 := self_mem_nhdsWithin
  have hb₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • (x-y) ∈ cayleySolid v w f lam := ht (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨t,ht0,htm⟩ := (ha₀.and hb₀).exists
  change 0 < t at ht0
  obtain ⟨α₂,β₂,hα₂,hβ₂,hα₂s,hβ₂s,he⟩ := htm
  let a := t / (1+t)
  let b := 1 / (1+t)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : a+b = 1 := by unfold a b; field_simp; ring
  have hx' : x = a • y + b • ((∑ i, α₂ i • (v i + f i)) + (∑ i, α₂ i * lam i) • (∑ j, β₂ j • w j)) := by
    rw [← he, smul_add b, smul_smul b t, show b*t = a by unfold a b; ring, smul_sub]
    calc x = (a+b) • x := by rw [hab,one_smul]
         _ = _ := by rw [add_smul]; abel
  rw [hx']
  dsimp only [y]
  let α : Fin (k + 1) → ℝ := fun i => a * α₁ i + b * α₂ i
  have hα : ∀ i, 0 < α i := fun i => add_pos_of_pos_of_nonneg (mul_pos ha (hα₁ i)) (mul_nonneg hb (hα₂ i))
  have hαs : ∑ i, α i = 1 := by
    dsimp only [α]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hα₁s, hα₂s]; linarith
  let L₁ : ℝ := ∑ i, α₁ i * lam i
  let L₂ : ℝ := ∑ i, α₂ i * lam i
  have hL₁ : 0 < L₁ := by
    obtain ⟨i,hi⟩ := hpos
    exact Finset.sum_pos' (fun r _ => mul_nonneg (hα₁ r).le (hlam r))
      ⟨i,Finset.mem_univ _,mul_pos (hα₁ i) hi⟩
  have hL₂ : 0 ≤ L₂ := Finset.sum_nonneg fun i _ => mul_nonneg (hα₂ i) (hlam i)
  let L : ℝ := a * L₁ + b * L₂
  have hL_eq : ∑ i, α i * lam i = L := by
    dsimp only [α, L, L₁, L₂]
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hL_pos : 0 < L := add_pos_of_pos_of_nonneg (mul_pos ha hL₁) (mul_nonneg hb hL₂)
  have hLz := hL_pos.ne'
  let β : Fin (m+1) → ℝ := fun j => L⁻¹ * (a * L₁ * β₁ j + b * L₂ * β₂ j)
  have hβ : ∀ j, 0 < β j := fun j => mul_pos (inv_pos.mpr hL_pos)
    (add_pos_of_pos_of_nonneg (mul_pos (mul_pos ha hL₁) (hβ₁ j)) (mul_nonneg (mul_nonneg hb hL₂) (hβ₂ j)))
  have hβs : ∑ j, β j = 1 := by
    dsimp only [β]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hβ₁s, hβ₂s,
      mul_one, mul_one]
    exact inv_mul_cancel₀ hLz
  refine ⟨α, β, hα, hβ, hαs, hβs, ?_⟩
  rw [hL_eq]
  have hvf_eq : ∑ i, α i • (v i + f i) =
      a • ∑ i, α₁ i • (v i + f i) + b • ∑ i, α₂ i • (v i + f i) := by
    simp_rw [α, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
  have hw_eq : L • ∑ j, β j • w j =
      (a * L₁) • ∑ j, β₁ j • w j + (b * L₂) • ∑ j, β₂ j • w j := by
    dsimp only [β]
    simp_rw [Finset.smul_sum, smul_smul, mul_inv_cancel_left₀ hLz, add_smul,
      Finset.sum_add_distrib]
  rw [hvf_eq, hw_eq, smul_add, smul_add, smul_smul, smul_smul]
  dsimp only [L₁, L₂]; abel
set_option maxHeartbeats 5000000 in
lemma lem_stairs_nonneg {d k m : ℕ}
    (v : Fin (k + 1) → E d) (w : Fin (m + 1) → E d)
    (f : Fin (k + 1) → E d) (lam : Fin (k + 1) → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hpos : ∃ i₀ : Fin (k + 1), 0 < lam i₀)
    (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w)
    (hvw_orth : ∀ i₁ i₂ : Fin (k + 1), ∀ j : Fin (m + 1), ⟪v i₁ - v i₂, w j⟫ = 0)
    (hvf_orth : ∀ i₁ i₂ i₃ : Fin (k + 1), ⟪v i₁ - v i₂, f i₃⟫ = 0) :
    (⋃ (γ : {γ : LatticePath k m // γ.IsAdmissible lam}),
      convexHull ℝ (Set.range (fun r => cayleyPt v w f lam (γ.val.pt r)))) =
      cayleySolid v w f lam ∧
    (∀ γ : {γ : LatticePath k m // γ.IsAdmissible lam},
      AffineIndependent ℝ (fun r => cayleyPt v w f lam (γ.val.pt r))) ∧
    (∀ γ₁ γ₂ : {γ : LatticePath k m // γ.IsAdmissible lam}, γ₁ ≠ γ₂ →
      Disjoint
        (intrinsicInterior ℝ (convexHull ℝ (Set.range (fun r => cayleyPt v w f lam (γ₁.val.pt r)))))
        (intrinsicInterior ℝ (convexHull ℝ (Set.range (fun r => cayleyPt v w f lam (γ₂.val.pt r)))))) := by
  refine ⟨?_, ?_, ?_⟩
  · ext x; constructor
    · rintro ⟨_, ⟨γ, rfl⟩, hx⟩
      refine convexHull_min ?_ (convex_cayleySolid v w f lam hlam) hx
      rintro _ ⟨r, rfl⟩
      exact cayleyPt_mem_cayleySolid v w f lam (γ.val.pt r)
    · intro hx
      obtain ⟨γ, hadm, hmem⟩ := lem_stairs_cover_adm v w f lam hlam hpos hx
      exact Set.mem_iUnion.mpr ⟨⟨γ, hadm⟩, hmem⟩
  · intro γ
    exact staircase_simplex_affineIndependent v w f lam hv hw hvw_orth hvf_orth γ.val γ.2
  · intro γ₁ γ₂ hne
    exact lem_stairs_disjoint v w f lam hlam hv hw hvw_orth hvf_orth
      γ₁.2 γ₂.2 (fun h => hne (Subtype.ext h))
end OrthoDev
end
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
set_option maxHeartbeats 5000000 in
lemma thin_piece [Fact ORTHO_R3.H1] {d k m : ℕ}
    (s : ℕ → ℝ) (hs_pos : ∀ j, 0 < s j) (hs_lim : Tendsto s atTop (𝓝 0))
    (v : ℕ → Fin (k + 1) → E d) (v_lim : Fin (k + 1) → E d)
    (w : ℕ → Fin (m + 1) → E d) (w_lim : Fin (m + 1) → E d)
    (f : ℕ → Fin (k + 1) → E d)
    (lam_lim : Fin (k + 1) → ℝ) (hlam_nn : ∀ i, 0 ≤ lam_lim i)
    (hlam_pos : ∃ i₀ : Fin (k + 1), 0 < lam_lim i₀)
    (lam : ℕ → Fin (k+1) → ℝ)
    (hl : ∀ i,Tendsto (fun j => lam j i) atTop (𝓝 (lam_lim i)))
    (hlp : ∀ᶠ j in atTop, ∀ i,0 ≤ lam j i ∧ (0 < lam j i ↔ 0 < lam_lim i))
    (hv_lim : ∀ i, Tendsto (fun j => v j i) atTop (𝓝 (v_lim i)))
    (hw_lim : ∀ l, Tendsto (fun j => w j l) atTop (𝓝 (w_lim l)))
    (hf_lim : ∀ i, Tendsto (fun j => f j i) atTop (𝓝 0))
    (hv_aff : AffineIndependent ℝ v_lim)
    (hv_orth : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ →
      ⟪v_lim i₁.succ - v_lim i₁.castSucc, v_lim i₂.succ - v_lim i₂.castSucc⟫ = 0)
    (hv_ne : ∀ i : Fin k, v_lim i.succ - v_lim i.castSucc ≠ 0)
    (hw_orth : ∀ l₁ l₂ : Fin m, l₁ ≠ l₂ →
      ⟪w_lim l₁.succ - w_lim l₁.castSucc, w_lim l₂.succ - w_lim l₂.castSucc⟫ = 0)
    (hw_ne : ∀ l : Fin m, w_lim l.succ - w_lim l.castSucc ≠ 0)
    (hvw_lim_orth : ∀ i₁ i₂ : Fin (k + 1), ∀ l₁ l₂ : Fin (m + 1),
      ⟪w_lim l₁ - w_lim l₂, v_lim i₁ - v_lim i₂⟫ = 0)
    (hv_ev : ∀ᶠ j in atTop, AffineIndependent ℝ (v j))
    (hw_ev : ∀ᶠ j in atTop, AffineIndependent ℝ (w j))
    (hvw_ev : ∀ᶠ j in atTop, ∀ i₁ i₂ : Fin (k + 1), ∀ l : Fin (m + 1),
      ⟪v j i₁ - v j i₂, w j l⟫ = 0)
    (hvf_ev : ∀ᶠ j in atTop, ∀ i₁ i₂ i₃ : Fin (k + 1),
      ⟪v j i₁ - v j i₂, f j i₃⟫ = 0) :
    ∀ᶠ j in atTop, HasRelOrthoDissection (m := k + m)
      (cayleySolid (v j) (w j) (f j) (fun i => s j * lam j i)) := by
  letI : Fintype (LatticePath k m) := by
    let emb : LatticePath k m → (Fin (k + m + 1) → Fin (k + 1) × Fin (m + 1)) := fun γ => γ.pt
    exact Fintype.ofInjective emb (fun γ₁ γ₂ h => by cases γ₁; cases γ₂; congr)
  classical
  let idx := {γ : LatticePath k m // γ.IsAdmissible lam_lim}
  have hpiece : ∀ γ : idx, ∀ᶠ j in atTop,
      HasRelOrthoDissection (m := k + m)
        (convexHull ℝ (Set.range (fun r => cayleyPt (v j) (w j) (f j) (fun i => s j * lam j i) (γ.val.pt r)))) := by
    intro γ
    have haff_ev : ∀ᶠ j in atTop,
        AffineIndependent ℝ (fun r => cayleyPt (v j) (w j) (f j) (fun i => s j * lam j i) (γ.val.pt r)) := by
      filter_upwards [hv_ev, hw_ev, hvw_ev, hvf_ev, hlp] with j hvj hwj hvwj hvfj hj
      have hadmj : γ.val.IsAdmissible (fun i => s j * lam j i) := fun r hr =>
        mul_pos (hs_pos j) ((hj _).2.mpr (γ.2 r hr))
      exact staircase_simplex_affineIndependent (v j) (w j) (f j) (fun i => s j * lam j i)
        hvj hwj hvwj hvfj γ.val hadmj
    exact staircase_simplex_eventually_dissectable_adm γ.val s hs_pos hs_lim
      v v_lim w w_lim f lam lam_lim hv_lim hw_lim hf_lim
      hl γ.2
      hv_aff hv_orth hv_ne hw_orth hw_ne hvw_lim_orth haff_ev
  have hall : ∀ᶠ j in atTop, ∀ γ : idx,
      HasRelOrthoDissection (m := k + m)
        (convexHull ℝ (Set.range (fun r => cayleyPt (v j) (w j) (f j) (fun i => s j * lam j i) (γ.val.pt r)))) :=
    Filter.eventually_all.mpr hpiece
  filter_upwards [hv_ev, hw_ev, hvw_ev, hvf_ev, hlp, hall] with j hvj hwj hvwj hvfj hj hpieces
  have hs_nn : ∀ i, 0 ≤ s j * lam j i := fun i => mul_nonneg (hs_pos j).le (hj i).1
  have hs_pos' : ∃ i₀ : Fin (k + 1), 0 < s j * lam j i₀ := by
    obtain ⟨i₀, hi₀⟩ := hlam_pos
    exact ⟨i₀, mul_pos (hs_pos j) ((hj _).2.mpr hi₀)⟩
  have hadm_iff : ∀ γ : LatticePath k m,
      γ.IsAdmissible (fun i => s j * lam j i) ↔ γ.IsAdmissible lam_lim := fun γ => by
    constructor
    · intro h r hr
      exact (hj _).2.mp ((mul_pos_iff_of_pos_left (hs_pos j)).mp (h r hr))
    · intro h r hr
      exact mul_pos (hs_pos j) ((hj _).2.mpr (h r hr))
  obtain ⟨hcov, haff, hdisj⟩ := lem_stairs_nonneg (v j) (w j) (f j) (fun i => s j * lam j i)
    hs_nn hs_pos' hvj hwj hvwj hvfj
  let eIdx : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
  let S : Fin (Fintype.card idx) → Set (E d) := fun a =>
    convexHull ℝ (Set.range (fun r => cayleyPt (v j) (w j) (f j) (fun i => s j * lam j i) ((eIdx a).val.pt r)))
  have hdim : ∀ a : Fin (Fintype.card idx), Module.finrank ℝ (affineSpan ℝ (S a)).direction = k + m := fun a => by
    have h := (haff ⟨(eIdx a).val, (hadm_iff (eIdx a).val).mpr (eIdx a).2⟩).finrank_vectorSpan_add_one
    rw [Fintype.card_fin] at h
    rw [affineSpan_convexHull, direction_affineSpan]
    exact Nat.add_right_cancel h
  have hcov' : ⋃ a, S a = cayleySolid (v j) (w j) (f j) (fun i => s j * lam j i) := by
    rw [← hcov]; ext x; simp only [Set.mem_iUnion, S, Subtype.exists]
    exact ⟨fun ⟨a, ha⟩ => ⟨(eIdx a).val, (hadm_iff (eIdx a).val).mpr (eIdx a).2, ha⟩,
      fun ⟨γ, hγ, hx⟩ => ⟨eIdx.symm ⟨γ, (hadm_iff γ).mp hγ⟩, by simpa using hx⟩⟩
  have hdisj' : ∀ a b, a ≠ b → Disjoint (intrinsicInterior ℝ (S a)) (intrinsicInterior ℝ (S b)) :=
    fun a b hab =>
      hdisj ⟨(eIdx a).val, (hadm_iff (eIdx a).val).mpr (eIdx a).2⟩
            ⟨(eIdx b).val, (hadm_iff (eIdx b).val).mpr (eIdx b).2⟩
            (fun h => hab (eIdx.injective (Subtype.ext (by
              have := congrArg (fun x => x.val) h; exact this))))
  refine hasRelOrthoDissection_of_cover_disjoint (m := k + m) S hdim hcov' hdisj' ?_
  intro a
  exact hpieces (eIdx a)

-- 先分别剖分两个低维因子，再对薄体作阶梯状剖分。
set_option maxHeartbeats 5000000 in
theorem thin_full [Fact ORTHO_R3.H1] {d k m : ℕ} (hd : d = k + m)
    (hHyp_k : Hyp k) (hHyp_m : Hyp m)
    (s : ℕ → ℝ) (hs_pos : ∀ j, 0 < s j) (hs_lim : Tendsto s atTop (𝓝 0))
    (v : ℕ → Fin (k + 1) → E d) (v_lim : Fin (k + 1) → E d)
    (w : ℕ → Fin (m + 1) → E d) (w_lim : Fin (m + 1) → E d)
    (lam : ℕ → Fin (k+1) → ℝ) (L : Fin (k+1) → ℝ)
    (hL : 0 < L 0) (hL' : ∀ i,0 ≤ L i)
    (hl : ∀ i,Tendsto (fun j => lam j i) atTop (𝓝 (L i)))
    (hlp : ∀ᶠ j in atTop, ∀ i,0 ≤ lam j i ∧ (0 < lam j i ↔ 0 < L i))
    (y : ℕ → Fin (k + 1) → E d)
    (hv_lim : ∀ i, Tendsto (fun j => v j i) atTop (𝓝 (v_lim i)))
    (hw_lim : ∀ l, Tendsto (fun j => w j l) atTop (𝓝 (w_lim l)))
    (hy_lim : ∀ i, Tendsto (fun j => y j i) atTop (𝓝 0))
    (hv_aff : AffineIndependent ℝ v_lim)
    (hw_aff : AffineIndependent ℝ w_lim)
    (hv_ev : ∀ᶠ j in atTop, AffineIndependent ℝ (v j))
    (hw_ev : ∀ᶠ j in atTop, AffineIndependent ℝ (w j))
    (hvw_ev : ∀ᶠ j in atTop, ∀ i₁ i₂ : Fin (k + 1), ∀ l : Fin (m + 1),
      ⟪v j i₁ - v j i₂, w j l⟫ = 0)
    (hvy_ev : ∀ᶠ j in atTop, ∀ i₁ i₂ i₃ : Fin (k + 1),
      ⟪v j i₁ - v j i₂, y j i₃⟫ = 0) :
    ∀ᶠ j in atTop, HasRelOrthoDissection (m := k + m)
      (cayleySolid (v j) (w j) (y j) (fun i => s j * lam j i)) := by
  subst d
  obtain ⟨P, α, hα_nn, hα_sum, hα_ne, hα_orth, hα_aff, hα_cov, hα_ev⟩ :=
    transfer_dissection_ord_of_hyp hHyp_k v v_lim hv_aff hv_ev
  obtain ⟨Q, β, hβ_nn, hβ_sum, hβ_ne, hβ_orth, hβ_aff, hβ_cov, hβ_ev⟩ :=
    transfer_dissection_ord_of_hyp hHyp_m w w_lim hw_aff hw_ev
  let u : Fin P → ℕ → Fin (k + 1) → E (k + m) := fun p j r => ∑ i, α p r i • v j i
  let u_lim : Fin P → Fin (k + 1) → E (k + m) := fun p r => ∑ i, α p r i • v_lim i
  let q : Fin Q → ℕ → Fin (m + 1) → E (k + m) := fun t j r => ∑ l, β t r l • w j l
  let q_lim : Fin Q → Fin (m + 1) → E (k + m) := fun t r => ∑ l, β t r l • w_lim l
  let f_sub : Fin P → ℕ → Fin (k + 1) → E (k + m) := fun p j r => ∑ i, α p r i • y j i
  let lam_sub := fun (p : Fin P) (j : ℕ) (r : Fin (k+1)) => ∑ i, α p r i * lam j i
  let lim_sub := fun (p : Fin P) (r : Fin (k+1)) => ∑ i, α p r i * L i
  have hsub_nn p r : 0 ≤ lim_sub p r :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hα_nn p r i) (hL' i)
  have hsub_l p r : Tendsto (fun j => lam_sub p j r) atTop (𝓝 (lim_sub p r)) :=
    tendsto_finsetSum _ fun i _ => (hl i).const_mul _
  have hsub_lp : ∀ᶠ j in atTop, ∀ p r,0 ≤ lam_sub p j r ∧ (0 < lam_sub p j r ↔ 0 < lim_sub p r) := by
    filter_upwards [hlp] with j hj p r
    have nn i : 0 ≤ α p r i * lam j i := mul_nonneg (hα_nn p r i) (hj i).1
    have nn' i : 0 ≤ α p r i * L i := mul_nonneg (hα_nn p r i) (hL' i)
    refine ⟨Finset.sum_nonneg fun i _ => nn i,?_⟩
    have hh i : α p r i * lam j i = 0 ↔ α p r i * L i = 0 := by
      have he : lam j i = 0 ↔ L i = 0 := by have := hj i;have := hL' i;grind
      simp [mul_eq_zero,he]
    rw [lt_iff_le_and_ne,lt_iff_le_and_ne, and_iff_right (Finset.sum_nonneg fun i _ => nn i),
        and_iff_right (hsub_nn p r),(ne_comm (a := (0:ℝ)) (b := lam_sub p j r)),(ne_comm (a := (0:ℝ)) (b := lim_sub p r))]
    unfold lam_sub lim_sub
    simp_rw [Ne,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i),
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn' i),hh]
  have hvw_lim : ∀ i₁ i₂ : Fin (k + 1), ∀ l : Fin (m + 1),
      ⟪v_lim i₁ - v_lim i₂, w_lim l⟫ = 0 := fun i₁ i₂ l => by
    have htend : Tendsto (fun j => ⟪v j i₁ - v j i₂, w j l⟫) atTop (𝓝 ⟪v_lim i₁ - v_lim i₂, w_lim l⟫) :=
      ((hv_lim i₁).sub (hv_lim i₂)).inner (hw_lim l)
    have hzero : Tendsto (fun j => ⟪v j i₁ - v j i₂, w j l⟫) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hvw_ev.mono fun j hj => (hj i₁ i₂ l).symm)
    exact tendsto_nhds_unique htend hzero
  have hpos_lam : ∀ p : Fin P, ∃ r : Fin (k + 1), 0 < α p r 0 := fun p => by
    by_contra hall0
    push Not at hall0
    have hzero_α : ∀ r : Fin (k + 1), α p r 0 = 0 := fun r => le_antisymm (hall0 r) (hα_nn p r 0)
    have hsub : ∀ r : Fin (k + 1),
        u_lim p r ∈ affineSpan ℝ (Set.range (fun i : Fin k => v_lim i.succ)) := fun r => by
      have hsum1 : ∑ i : Fin k, α p r i.succ = 1 := by
        have := hα_sum p r
        rw [Fin.sum_univ_succ, hzero_α r, zero_add] at this
        exact this
      have heq : u_lim p r = ∑ i : Fin k, α p r i.succ • v_lim i.succ := by
        dsimp [u_lim]; rw [Fin.sum_univ_succ, hzero_α r, zero_smul, zero_add]
      have hmem_ch : ∑ i : Fin k, α p r i.succ • v_lim i.succ ∈
          convexHull ℝ (Set.range (fun i : Fin k => v_lim i.succ)) :=
        (mem_convexHull_range_iff_weights_fintype _).mpr ⟨fun i => α p r i.succ, fun i => hα_nn p r i.succ, hsum1, rfl⟩
      rw [heq]
      exact (affineSpan_convexHull (𝕜 := ℝ) (s := Set.range (fun i : Fin k => v_lim i.succ))).le
        (subset_affineSpan ℝ _ hmem_ch)
    have hle_dir : (affineSpan ℝ (Set.range (u_lim p))).direction ≤
        (affineSpan ℝ (Set.range (fun i : Fin k => v_lim i.succ))).direction :=
      AffineSubspace.direction_le (affineSpan_le.mpr (by rintro _ ⟨r, rfl⟩; exact hsub r))
    have hrank_le : Module.finrank ℝ (affineSpan ℝ (Set.range (u_lim p))).direction ≤
        Module.finrank ℝ (affineSpan ℝ (Set.range (fun i : Fin k => v_lim i.succ))).direction :=
      Submodule.finrank_mono hle_dir
    have hu_rank : Module.finrank ℝ (affineSpan ℝ (Set.range (u_lim p))).direction = k := by
      rw [direction_affineSpan]
      have h := (hα_aff p).finrank_vectorSpan_add_one
      rw [Fintype.card_fin] at h
      exact Nat.add_right_cancel h
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      have := hα_sum p 0
      rw [Fin.sum_univ_one] at this
      linarith [hzero_α 0]
    have hfac_rank : Module.finrank ℝ (affineSpan ℝ (Set.range (fun i : Fin k => v_lim i.succ))).direction ≤ k - 1 := by
      rw [direction_affineSpan]
      have hli : AffineIndependent ℝ (fun i : Fin k => v_lim i.succ) :=
        hv_aff.comp_embedding ⟨Fin.succ, Fin.succ_injective k⟩
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have h := hli.finrank_vectorSpan_add_one
      rw [Fintype.card_fin] at h
      have := Nat.add_right_cancel h
      omega
    omega
  have hpos_sub p : ∃ r,0 < lim_sub p r := by
    obtain ⟨r,hr⟩ := hpos_lam p
    exact ⟨r,Finset.sum_pos' (fun i _ => mul_nonneg (hα_nn p r i) (hL' i))
      ⟨0,Finset.mem_univ _,mul_pos hr hL⟩⟩
  have hsub_ev : ∀ pt : Fin P × Fin Q, ∀ᶠ j in atTop,
      HasRelOrthoDissection (m := k + m)
        (cayleySolid (u pt.1 j) (q pt.2 j) (f_sub pt.1 j) (fun r => s j * lam_sub pt.1 j r)) := by
    intro ⟨p, t⟩
    have hu_lim : ∀ r, Tendsto (fun j => u p j r) atTop (𝓝 (u_lim p r)) := fun r =>
      tendsto_finsetSum _ fun i _ => (hv_lim i).const_smul (α p r i)
    have hq_lim : ∀ r, Tendsto (fun j => q t j r) atTop (𝓝 (q_lim t r)) := fun r =>
      tendsto_finsetSum _ fun l _ => (hw_lim l).const_smul (β t r l)
    have hf_lim : ∀ r, Tendsto (fun j => f_sub p j r) atTop (𝓝 0) := fun r => by
      have : Tendsto (fun j => ∑ i, α p r i • y j i) atTop (𝓝 (∑ i, α p r i • (0 : E (k + m)))) :=
        tendsto_finsetSum _ fun i _ => (hy_lim i).const_smul (α p r i)
      simpa using this
    have huq_lim_orth : ∀ r₁ r₂ : Fin (k + 1), ∀ s₁ s₂ : Fin (m + 1),
        ⟪q_lim t s₁ - q_lim t s₂, u_lim p r₁ - u_lim p r₂⟫ = 0 := fun r₁ r₂ s₁ s₂ => by
      have hdiff_v : u_lim p r₁ - u_lim p r₂ = ∑ i, (α p r₁ i - α p r₂ i) • v_lim i := by
        dsimp [u_lim]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
      have hdiff_v0 : u_lim p r₁ - u_lim p r₂ = ∑ i, (α p r₁ i - α p r₂ i) • (v_lim i - v_lim 0) := by
        rw [hdiff_v]; simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        have hs0 : ∑ i, (α p r₁ i - α p r₂ i) = 0 := by
          rw [Finset.sum_sub_distrib, hα_sum p r₁, hα_sum p r₂, sub_self]
        rw [hs0, zero_smul, sub_zero]
      rw [real_inner_comm, hdiff_v0, sum_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [real_inner_smul_left]
      have hinner : ⟪v_lim i - v_lim 0, q_lim t s₁ - q_lim t s₂⟫ = 0 := by
        dsimp [q_lim]; rw [inner_sub_right, inner_sum, inner_sum]
        have h1 : ∑ l, ⟪v_lim i - v_lim 0, β t s₁ l • w_lim l⟫ = 0 :=
          Finset.sum_eq_zero fun l _ => by rw [real_inner_smul_right, hvw_lim i 0 l, mul_zero]
        have h2 : ∑ l, ⟪v_lim i - v_lim 0, β t s₂ l • w_lim l⟫ = 0 :=
          Finset.sum_eq_zero fun l _ => by rw [real_inner_smul_right, hvw_lim i 0 l, mul_zero]
        rw [h1, h2, sub_self]
      rw [hinner, mul_zero]
    have huq_ev : ∀ᶠ j in atTop, ∀ r₁ r₂ : Fin (k + 1), ∀ s₁ : Fin (m + 1),
        ⟪u p j r₁ - u p j r₂, q t j s₁⟫ = 0 :=
      hvw_ev.mono fun j hvwj r₁ r₂ s₁ => by
        have hdiff_v0 : u p j r₁ - u p j r₂ = ∑ i, (α p r₁ i - α p r₂ i) • (v j i - v j 0) := by
          dsimp [u]; simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
          have hs0 : ∑ i, (α p r₁ i - α p r₂ i) = 0 := by
            rw [Finset.sum_sub_distrib, hα_sum p r₁, hα_sum p r₂, sub_self]
          rw [hs0, zero_smul, sub_zero, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
        rw [hdiff_v0, sum_inner]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [real_inner_smul_left]
        dsimp [q]; rw [inner_sum]
        have h0 : ∑ l, ⟪v j i - v j 0, β t s₁ l • w j l⟫ = 0 :=
          Finset.sum_eq_zero fun l _ => by rw [real_inner_smul_right, hvwj i 0 l, mul_zero]
        rw [h0, mul_zero]
    have huf_ev : ∀ᶠ j in atTop, ∀ r₁ r₂ r₃ : Fin (k + 1),
        ⟪u p j r₁ - u p j r₂, f_sub p j r₃⟫ = 0 :=
      hvy_ev.mono fun j hvyj r₁ r₂ r₃ => by
        have hdiff_v0 : u p j r₁ - u p j r₂ = ∑ i, (α p r₁ i - α p r₂ i) • (v j i - v j 0) := by
          dsimp [u]; simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
          have hs0 : ∑ i, (α p r₁ i - α p r₂ i) = 0 := by
            rw [Finset.sum_sub_distrib, hα_sum p r₁, hα_sum p r₂, sub_self]
          rw [hs0, zero_smul, sub_zero, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
        rw [hdiff_v0, sum_inner]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [real_inner_smul_left]
        dsimp [f_sub]; rw [inner_sum]
        have h0 : ∑ i', ⟪v j i - v j 0, α p r₃ i' • y j i'⟫ = 0 :=
          Finset.sum_eq_zero fun i' _ => by rw [real_inner_smul_right, hvyj i 0 i', mul_zero]
        rw [h0, mul_zero]
    exact thin_piece s hs_pos hs_lim
      (u p) (u_lim p) (q t) (q_lim t) (f_sub p) (lim_sub p) (hsub_nn p) (hpos_sub p)
      (lam_sub p) (hsub_l p) (hsub_lp.mono fun j hj => hj p)
      hu_lim hq_lim hf_lim (hα_aff p) (hα_orth p) (hα_ne p) (hβ_orth t) (hβ_ne t)
      huq_lim_orth (hα_ev.mono fun _ h => h.1 p) (hβ_ev.mono fun _ h => h.1 t) huq_ev huf_ev
  have hall_sub : ∀ᶠ j in atTop, ∀ pt : Fin P × Fin Q,
      HasRelOrthoDissection (m := k + m)
        (cayleySolid (u pt.1 j) (q pt.2 j) (f_sub pt.1 j) (fun r => s j * lam_sub pt.1 j r)) :=
    Filter.eventually_all.mpr hsub_ev
  filter_upwards [hv_ev, hw_ev, hvw_ev, hvy_ev, hα_ev, hβ_ev, hall_sub, hlp,hsub_lp]
    with j hvj hwj hvwj hvyj hαj hβj hsubs hj hjp
  let lam0 := lam j
  let e : Fin (Fintype.card (Fin P × Fin Q)) ≃ Fin P × Fin Q := (Fintype.equivFin _).symm
  let S : Fin (Fintype.card (Fin P × Fin Q)) → Set (E (k + m)) := fun a =>
    cayleySolid (u (e a).1 j) (q (e a).2 j) (f_sub (e a).1 j) (fun r => s j * lam_sub (e a).1 j r)
  have hdecomp_inj : ∀ (a₁ a₂ : Fin (k + 1) → ℝ) (b₁ b₂ : Fin (m + 1) → ℝ),
      ∑ i, a₁ i = 1 → ∑ i, a₂ i = 1 → ∑ l, b₁ l = 1 → ∑ l, b₂ l = 1 →
      (∑ i, a₁ i • (v j i + y j i)) + (∑ i, a₁ i * (s j * lam0 i)) • (∑ l, b₁ l • w j l) =
      (∑ i, a₂ i • (v j i + y j i)) + (∑ i, a₂ i * (s j * lam0 i)) • (∑ l, b₂ l • w j l) →
      (∀ i, a₁ i = a₂ i) ∧
      ((∑ i, a₁ i * (s j * lam0 i)) ≠ 0 → ∀ l, b₁ l = b₂ l) := by
    intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ heq
    let L₁ : ℝ := ∑ i, a₁ i * (s j * lam0 i)
    let L₂ : ℝ := ∑ i, a₂ i * (s j * lam0 i)
    have hsum_a : ∑ i, (a₁ i - a₂ i) = 0 := by rw [Finset.sum_sub_distrib, ha₁, ha₂, sub_self]
    have hdiff_v : ∑ i, (a₁ i - a₂ i) • v j i = ∑ i, (a₁ i - a₂ i) • (v j i - v j 0) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_a, zero_smul, sub_zero]
    have hzero_vec : (∑ i, (a₁ i - a₂ i) • (v j i - v j 0)) +
        ((∑ i, (a₁ i - a₂ i) • y j i) + (∑ l, (L₁ * b₁ l - L₂ * b₂ l) • w j l)) = 0 := by
      rw [← hdiff_v]
      have hlhs : (∑ i, a₁ i • (v j i + y j i)) + L₁ • (∑ l, b₁ l • w j l) =
          (∑ i, a₁ i • v j i) + (∑ i, a₁ i • y j i) + ∑ l, (L₁ * b₁ l) • w j l := by
        simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      have hrhs : (∑ i, a₂ i • (v j i + y j i)) + L₂ • (∑ l, b₂ l • w j l) =
          (∑ i, a₂ i • v j i) + (∑ i, a₂ i • y j i) + ∑ l, (L₂ * b₂ l) • w j l := by
        simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      have h0 := sub_eq_zero.mpr heq
      change ((∑ i, a₁ i • (v j i + y j i)) + L₁ • (∑ l, b₁ l • w j l)) -
          ((∑ i, a₂ i • (v j i + y j i)) + L₂ • (∑ l, b₂ l • w j l)) = 0 at h0
      rw [hlhs, hrhs] at h0
      have : (∑ i, (a₁ i - a₂ i) • v j i) +
          ((∑ i, (a₁ i - a₂ i) • y j i) + (∑ l, (L₁ * b₁ l - L₂ * b₂ l) • w j l)) =
          ((∑ i, a₁ i • v j i) + (∑ i, a₁ i • y j i) + ∑ l, (L₁ * b₁ l) • w j l) -
          ((∑ i, a₂ i • v j i) + (∑ i, a₂ i • y j i) + ∑ l, (L₂ * b₂ l) • w j l) := by
        simp_rw [sub_smul, Finset.sum_sub_distrib]; abel
      rw [this, h0]
    have hv_zero : ∑ i, (a₁ i - a₂ i) • (v j i - v j 0) = 0 := by
      have h0 : ⟪∑ i, (a₁ i - a₂ i) • (v j i - v j 0),
          (∑ i, (a₁ i - a₂ i) • (v j i - v j 0)) +
          ((∑ i, (a₁ i - a₂ i) • y j i) + (∑ l, (L₁ * b₁ l - L₂ * b₂ l) • w j l))⟫ = 0 := by
        rw [hzero_vec, inner_zero_right]
      rw [inner_add_right, inner_add_right] at h0
      have hpy : ⟪∑ i, (a₁ i - a₂ i) • (v j i - v j 0), ∑ i, (a₁ i - a₂ i) • y j i⟫ = 0 := by
        rw [sum_inner]; refine Finset.sum_eq_zero fun i₁ _ => ?_
        rw [inner_sum]; refine Finset.sum_eq_zero fun i₂ _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right, hvyj i₁ 0 i₂]; ring
      have hpw : ⟪∑ i, (a₁ i - a₂ i) • (v j i - v j 0), ∑ l, (L₁ * b₁ l - L₂ * b₂ l) • w j l⟫ = 0 := by
        rw [sum_inner]; refine Finset.sum_eq_zero fun i₁ _ => ?_
        rw [inner_sum]; refine Finset.sum_eq_zero fun l _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right, hvwj i₁ 0 l]; ring
      rw [hpy, hpw, add_zero, add_zero] at h0
      exact inner_self_eq_zero.mp h0
    have ha_eq : ∀ i, a₁ i = a₂ i := fun i => by
      have hv_zero' : ∑ i, (a₁ i - a₂ i) • v j i = 0 := by rwa [hdiff_v]
      have := (affineIndependent_iff.mp hvj) Finset.univ (fun i => a₁ i - a₂ i) hsum_a
        (by simpa [Finset.weightedVSubOfPoint_apply, hsum_a] using hv_zero') i (Finset.mem_univ i)
      linarith
    refine ⟨ha_eq, fun hL1_ne => ?_⟩
    have hL_eq : L₁ = L₂ := Finset.sum_congr rfl fun i _ => by rw [ha_eq i]
    have hw_zero : ∑ l, (b₁ l - b₂ l) • w j l = 0 := by
      have hy0' : ∑ i, (a₁ i - a₂ i) • y j i = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [ha_eq i, sub_self, zero_smul]
      rw [hv_zero, hy0', zero_add, zero_add] at hzero_vec
      have : ∑ l, (L₁ * b₁ l - L₂ * b₂ l) • w j l = L₁ • ∑ l, (b₁ l - b₂ l) • w j l := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_smul, hL_eq]; congr 1; ring
      rw [this] at hzero_vec
      exact (smul_eq_zero.mp hzero_vec).resolve_left hL1_ne
    have hsum_b : ∑ l, (b₁ l - b₂ l) = 0 := by rw [Finset.sum_sub_distrib, hb₁, hb₂, sub_self]
    intro l
    have := (affineIndependent_iff.mp hwj) Finset.univ (fun l => b₁ l - b₂ l) hsum_b
      (by simpa [Finset.weightedVSubOfPoint_apply, hsum_b] using hw_zero) l (Finset.mem_univ l)
    linarith
  have hS_sub : ∀ a, S a ⊆ cayleySolid (v j) (w j) (y j) (fun i => s j * lam0 i) := by
    rintro a _ ⟨t₁, t₂, ht₁_nn, ht₂_nn, ht₁_sum, ht₂_sum, rfl⟩
    let p := (e a).1
    let qt := (e a).2
    let A : Fin (k + 1) → ℝ := fun i => ∑ r, t₁ r * α p r i
    let B : Fin (m + 1) → ℝ := fun l => ∑ r, t₂ r * β qt r l
    have hA_nn : ∀ i, 0 ≤ A i := fun i => Finset.sum_nonneg fun r _ => mul_nonneg (ht₁_nn r) (hα_nn p r i)
    have hB_nn : ∀ l, 0 ≤ B l := fun l => Finset.sum_nonneg fun r _ => mul_nonneg (ht₂_nn r) (hβ_nn qt r l)
    have hA_sum : ∑ i, A i = 1 := by
      dsimp [A]; rw [Finset.sum_comm]
      calc ∑ r, ∑ i, t₁ r * α p r i
          = ∑ r, t₁ r * ∑ i, α p r i := Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ r, t₁ r := Finset.sum_congr rfl fun r _ => by rw [hα_sum p r, mul_one]
        _ = 1 := ht₁_sum
    have hB_sum : ∑ l, B l = 1 := by
      dsimp [B]; rw [Finset.sum_comm]
      calc ∑ r, ∑ l, t₂ r * β qt r l
          = ∑ r, t₂ r * ∑ l, β qt r l := Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ r, t₂ r := Finset.sum_congr rfl fun r _ => by rw [hβ_sum qt r, mul_one]
        _ = 1 := ht₂_sum
    refine ⟨A, B, hA_nn, hB_nn, hA_sum, hB_sum, ?_⟩
    have h1 : ∑ i, A i • (v j i + y j i) = ∑ r, t₁ r • (u p j r + f_sub p j r) := by
      dsimp [A, u, f_sub]
      calc ∑ i, (∑ r, t₁ r * α p r i) • (v j i + y j i)
          = ∑ i, ∑ r, (t₁ r * α p r i) • (v j i + y j i) := Finset.sum_congr rfl fun i _ => Finset.sum_smul
        _ = ∑ r, ∑ i, (t₁ r * α p r i) • (v j i + y j i) := Finset.sum_comm
        _ = ∑ r, t₁ r • (∑ i, α p r i • v j i + ∑ i, α p r i • y j i) :=
            Finset.sum_congr rfl fun r _ => by
              rw [← Finset.sum_add_distrib, Finset.smul_sum]
              exact Finset.sum_congr rfl fun i _ => by rw [← smul_add, mul_smul]
    have h2 : ∑ i, A i * (s j * lam0 i) = ∑ r, t₁ r * (s j * lam_sub p j r) := by
      have hlam0_eq : ∀ r, lam_sub p j r = ∑ i, α p r i * lam0 i := fun r => by
        rfl
      calc ∑ i, A i * (s j * lam0 i)
          = ∑ i, ∑ r, t₁ r * α p r i * (s j * lam0 i) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_mul ..
        _ = ∑ r, ∑ i, t₁ r * α p r i * (s j * lam0 i) := Finset.sum_comm
        _ = ∑ r, t₁ r * (s j * ∑ i, α p r i * lam0 i) :=
            Finset.sum_congr rfl fun r _ => by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ r, t₁ r * (s j * lam_sub p j r) :=
            Finset.sum_congr rfl fun r _ => by rw [← hlam0_eq r]
    have h3 : ∑ l, B l • w j l = ∑ r, t₂ r • q qt j r := by
      dsimp [B, q]
      calc ∑ l, (∑ r, t₂ r * β qt r l) • w j l
          = ∑ l, ∑ r, (t₂ r * β qt r l) • w j l := Finset.sum_congr rfl fun l _ => Finset.sum_smul
        _ = ∑ r, ∑ l, (t₂ r * β qt r l) • w j l := Finset.sum_comm
        _ = ∑ r, t₂ r • ∑ l, β qt r l • w j l :=
            Finset.sum_congr rfl fun r _ => by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ => mul_smul _ _ _
    rw [h1, h2, h3]
  have hcov : ⋃ a, S a = cayleySolid (v j) (w j) (y j) (fun i => s j * lam0 i) := by
    ext x; constructor
    · rintro ⟨_, ⟨a, rfl⟩, hx⟩; exact hS_sub a hx
    · rintro ⟨A, B, hA_nn, hB_nn, hA_sum, hB_sum, rfl⟩
      have hxv : ∑ i, A i • v j i ∈ convexHull ℝ (Set.range (v j)) :=
        (mem_convexHull_range_iff_weights_fintype (v j)).mpr ⟨A, hA_nn, hA_sum, rfl⟩
      have hxw : ∑ l, B l • w j l ∈ convexHull ℝ (Set.range (w j)) :=
        (mem_convexHull_range_iff_weights_fintype (w j)).mpr ⟨B, hB_nn, hB_sum, rfl⟩
      rw [← hαj.2.1] at hxv
      rw [← hβj.2.1] at hxw
      obtain ⟨p, hxp⟩ := Set.mem_iUnion.mp hxv
      obtain ⟨qt, hxq⟩ := Set.mem_iUnion.mp hxw
      obtain ⟨t₁, ht₁_nn, ht₁_sum, ht₁_eq⟩ := (mem_convexHull_range_iff_weights_fintype (u p j)).mp hxp
      obtain ⟨t₂, ht₂_nn, ht₂_sum, ht₂_eq⟩ := (mem_convexHull_range_iff_weights_fintype (q qt j)).mp hxq
      have hA_eq : (fun i => ∑ r, t₁ r * α p r i) = A := by
        have h0 : ∑ i, (∑ r, t₁ r * α p r i - A i) • v j i = 0 := by
          simp_rw [sub_smul, Finset.sum_sub_distrib]
          have : ∑ i, (∑ r, t₁ r * α p r i) • v j i = ∑ r, t₁ r • u p j r := by
            dsimp [u]
            calc ∑ i, (∑ r, t₁ r * α p r i) • v j i
                = ∑ i, ∑ r, (t₁ r * α p r i) • v j i := Finset.sum_congr rfl fun i _ => Finset.sum_smul
              _ = ∑ r, ∑ i, (t₁ r * α p r i) • v j i := Finset.sum_comm
              _ = ∑ r, t₁ r • ∑ i, α p r i • v j i :=
                  Finset.sum_congr rfl fun r _ => by
                    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
          rw [this, ht₁_eq, sub_self]
        have hsum0 : ∑ i, (∑ r, t₁ r * α p r i - A i) = 0 := by
          rw [Finset.sum_sub_distrib, hA_sum, Finset.sum_comm]
          have : ∑ r, ∑ i, t₁ r * α p r i = 1 := by
            calc ∑ r, ∑ i, t₁ r * α p r i
                = ∑ r, t₁ r * ∑ i, α p r i := Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
              _ = ∑ r, t₁ r := Finset.sum_congr rfl fun r _ => by rw [hα_sum p r, mul_one]
              _ = 1 := ht₁_sum
          rw [this, sub_self]
        ext i
        have := (affineIndependent_iff.mp hvj) Finset.univ _ hsum0
          (by simpa [Finset.weightedVSubOfPoint_apply, hsum0] using h0) i (Finset.mem_univ i)
        linarith
      refine Set.mem_iUnion.mpr ⟨e.symm (p, qt), ?_⟩
      dsimp only [S]; rw [Equiv.apply_symm_apply]
      refine ⟨t₁, t₂, ht₁_nn, ht₂_nn, ht₁_sum, ht₂_sum, ?_⟩
      have h1 : ∑ r, t₁ r • (u p j r + f_sub p j r) = ∑ i, A i • (v j i + y j i) := by
        dsimp [u, f_sub]
        calc ∑ r, t₁ r • (∑ i, α p r i • v j i + ∑ i, α p r i • y j i)
            = ∑ r, ∑ i, (t₁ r * α p r i) • (v j i + y j i) :=
              Finset.sum_congr rfl fun r _ => by
                rw [← Finset.sum_add_distrib, Finset.smul_sum]
                exact Finset.sum_congr rfl fun i _ => by rw [← smul_add, mul_smul]
          _ = ∑ i, ∑ r, (t₁ r * α p r i) • (v j i + y j i) := Finset.sum_comm
          _ = ∑ i, (∑ r, t₁ r * α p r i) • (v j i + y j i) := Finset.sum_congr rfl fun i _ => Finset.sum_smul.symm
          _ = ∑ i, A i • (v j i + y j i) := Finset.sum_congr rfl fun i _ => by rw [congrFun hA_eq i]
      have h2 : ∑ r, t₁ r * (s j * lam_sub p j r) = ∑ i, A i * (s j * lam0 i) := by
        have hlam0_eq : ∀ r, lam_sub p j r = ∑ i, α p r i * lam0 i := fun r => by
          rfl
        calc ∑ r, t₁ r * (s j * lam_sub p j r)
            = ∑ r, t₁ r * (s j * ∑ i, α p r i * lam0 i) :=
              Finset.sum_congr rfl fun r _ => by rw [hlam0_eq r]
          _ = ∑ r, ∑ i, t₁ r * α p r i * (s j * lam0 i) :=
              Finset.sum_congr rfl fun r _ => by
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i, ∑ r, t₁ r * α p r i * (s j * lam0 i) := Finset.sum_comm
          _ = ∑ i, (∑ r, t₁ r * α p r i) * (s j * lam0 i) :=
              Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
          _ = ∑ i, A i * (s j * lam0 i) := Finset.sum_congr rfl fun i _ => by rw [congrFun hA_eq i]
      rw [h1, h2, ht₂_eq]
  have hdisj : ∀ a₁ a₂, a₁ ≠ a₂ → Disjoint (interior (S a₁)) (interior (S a₂)) := by
    intro a₁ a₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    have hmem_int_proj : ∀ a, x ∈ interior (S a) →
        ∃ (t₁ : Fin (k + 1) → ℝ) (t₂ : Fin (m + 1) → ℝ),
          (∀ r, 0 < t₁ r) ∧ (∀ r, 0 < t₂ r) ∧ ∑ r, t₁ r = 1 ∧ ∑ r, t₂ r = 1 ∧
          x = (∑ r, t₁ r • (u (e a).1 j r + f_sub (e a).1 j r)) +
              (∑ r, t₁ r * (s j * lam_sub (e a).1 j r)) • (∑ r, t₂ r • q (e a).2 j r) := by
      intro a hxa
      obtain ⟨r,hr⟩ := hpos_sub (e a).1
      exact pos_cayleySolid (u (e a).1 j) (q (e a).2 j) (f_sub (e a).1 j)
        (fun i => s j * lam_sub (e a).1 j i)
        (fun i => mul_nonneg (hs_pos j).le (hjp _ i).1) ⟨r, mul_pos (hs_pos j) ((hjp _ r).2.mpr hr)⟩ hxa
    obtain ⟨t₁, t₂, ht₁_pos, ht₂_pos, ht₁_sum, ht₂_sum, hx1⟩ := hmem_int_proj a₁ hx₁
    obtain ⟨s₁, s₂, hs₁_pos, hs₂_pos, hs₁_sum, hs₂_sum, hx2⟩ := hmem_int_proj a₂ hx₂
    have hconv : ∀ (a : Fin (Fintype.card (Fin P × Fin Q))) (a' : Fin (k + 1) → ℝ) (b' : Fin (m + 1) → ℝ),
        (∑ r, a' r • (u (e a).1 j r + f_sub (e a).1 j r)) +
        (∑ r, a' r * (s j * lam_sub (e a).1 j r)) • (∑ r, b' r • q (e a).2 j r) =
        (∑ i, (∑ r, a' r * α (e a).1 r i) • (v j i + y j i)) +
        (∑ i, (∑ r, a' r * α (e a).1 r i) * (s j * lam0 i)) •
          (∑ l, (∑ r, b' r * β (e a).2 r l) • w j l) := by
      intro a a' b'
      congr 1
      · dsimp [u, f_sub]
        calc ∑ r, a' r • (∑ i, α (e a).1 r i • v j i + ∑ i, α (e a).1 r i • y j i)
            = ∑ r, ∑ i, (a' r * α (e a).1 r i) • (v j i + y j i) :=
              Finset.sum_congr rfl fun r _ => by
                rw [← Finset.sum_add_distrib, Finset.smul_sum]
                exact Finset.sum_congr rfl fun i _ => by rw [← smul_add, mul_smul]
          _ = ∑ i, ∑ r, (a' r * α (e a).1 r i) • (v j i + y j i) := Finset.sum_comm
          _ = ∑ i, (∑ r, a' r * α (e a).1 r i) • (v j i + y j i) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_smul.symm
      · congr 1
        · have hlam0_eq : ∀ r, lam_sub (e a).1 j r = ∑ i, α (e a).1 r i * lam0 i := fun r => by
            rfl
          calc ∑ r, a' r * (s j * lam_sub (e a).1 j r)
              = ∑ r, ∑ i, a' r * α (e a).1 r i * (s j * lam0 i) :=
                Finset.sum_congr rfl fun r _ => by
                  rw [hlam0_eq r, Finset.mul_sum, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ i, ∑ r, a' r * α (e a).1 r i * (s j * lam0 i) := Finset.sum_comm
            _ = ∑ i, (∑ r, a' r * α (e a).1 r i) * (s j * lam0 i) :=
                Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
        · dsimp [q]
          calc ∑ r, b' r • ∑ l, β (e a).2 r l • w j l
              = ∑ r, ∑ l, (b' r * β (e a).2 r l) • w j l :=
                Finset.sum_congr rfl fun r _ => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ => (mul_smul _ _ _).symm
            _ = ∑ l, ∑ r, (b' r * β (e a).2 r l) • w j l := Finset.sum_comm
            _ = ∑ l, (∑ r, b' r * β (e a).2 r l) • w j l :=
                Finset.sum_congr rfl fun l _ => Finset.sum_smul.symm
    have heq_vw := (hconv a₁ t₁ t₂).symm.trans (hx1.symm.trans (hx2.trans (hconv a₂ s₁ s₂)))
    have hsumA1 : ∑ i, ∑ r, t₁ r * α (e a₁).1 r i = 1 := by
      rw [Finset.sum_comm]
      calc ∑ r, ∑ i, t₁ r * α (e a₁).1 r i = ∑ r, t₁ r * ∑ i, α (e a₁).1 r i :=
            Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
        _ = 1 := by simpa [hα_sum] using ht₁_sum
    have hsumA2 : ∑ i, ∑ r, s₁ r * α (e a₂).1 r i = 1 := by
      rw [Finset.sum_comm]
      calc ∑ r, ∑ i, s₁ r * α (e a₂).1 r i = ∑ r, s₁ r * ∑ i, α (e a₂).1 r i :=
            Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
        _ = 1 := by simpa [hα_sum] using hs₁_sum
    have hsumB1 : ∑ l, ∑ r, t₂ r * β (e a₁).2 r l = 1 := by
      rw [Finset.sum_comm]
      calc ∑ r, ∑ l, t₂ r * β (e a₁).2 r l = ∑ r, t₂ r * ∑ l, β (e a₁).2 r l :=
            Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
        _ = 1 := by simpa [hβ_sum] using ht₂_sum
    have hsumB2 : ∑ l, ∑ r, s₂ r * β (e a₂).2 r l = 1 := by
      rw [Finset.sum_comm]
      calc ∑ r, ∑ l, s₂ r * β (e a₂).2 r l = ∑ r, s₂ r * ∑ l, β (e a₂).2 r l :=
            Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
        _ = 1 := by simpa [hβ_sum] using hs₂_sum
    obtain ⟨hA_eq, hB_imp⟩ := hdecomp_inj _ _ _ _ hsumA1 hsumA2 hsumB1 hsumB2 heq_vw
    have hL_pos : 0 < ∑ i, (∑ r, t₁ r * α (e a₁).1 r i) * (s j * lam0 i) := by
      obtain ⟨r₀, hr₀⟩ := hpos_lam (e a₁).1
      refine Finset.sum_pos' (fun i _ => mul_nonneg (Finset.sum_nonneg fun r _ => mul_nonneg (ht₁_pos r).le (hα_nn _ r i))
        (mul_nonneg (hs_pos j).le (hj i).1)) ?_
      refine ⟨0, Finset.mem_univ 0, mul_pos ?_ (mul_pos (hs_pos j) ((hj 0).2.mpr hL))⟩
      exact Finset.sum_pos' (fun r _ => mul_nonneg (ht₁_pos r).le (hα_nn _ r 0))
        ⟨r₀, Finset.mem_univ r₀, mul_pos (ht₁_pos r₀) hr₀⟩
    have hB_eq := hB_imp hL_pos.ne'
    have hp_eq : (e a₁).1 = (e a₂).1 := by
      by_contra hp_ne
      let xv : E (k + m) := ∑ i, (∑ r, t₁ r * α (e a₁).1 r i) • v j i
      have hx1v : xv ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range (u (e a₁).1 j))) := by
        have : xv = ∑ r, t₁ r • u (e a₁).1 j r := by
          dsimp [xv, u]
          calc ∑ i, (∑ r, t₁ r * α (e a₁).1 r i) • v j i
              = ∑ i, ∑ r, (t₁ r * α (e a₁).1 r i) • v j i := Finset.sum_congr rfl fun i _ => Finset.sum_smul
            _ = ∑ r, ∑ i, (t₁ r * α (e a₁).1 r i) • v j i := Finset.sum_comm
            _ = ∑ r, t₁ r • ∑ i, α (e a₁).1 r i • v j i :=
                Finset.sum_congr rfl fun r _ => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
        rw [this]; exact mem_intrinsicInterior_simplex_of_pos (hαj.1 (e a₁).1) ht₁_pos ht₁_sum
      have hx2v : xv ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range (u (e a₂).1 j))) := by
        have : xv = ∑ r, s₁ r • u (e a₂).1 j r := by
          dsimp [xv, u]
          calc ∑ i, (∑ r, t₁ r * α (e a₁).1 r i) • v j i
              = ∑ i, (∑ r, s₁ r * α (e a₂).1 r i) • v j i := Finset.sum_congr rfl fun i _ => by rw [hA_eq i]
            _ = ∑ i, ∑ r, (s₁ r * α (e a₂).1 r i) • v j i := Finset.sum_congr rfl fun i _ => Finset.sum_smul
            _ = ∑ r, ∑ i, (s₁ r * α (e a₂).1 r i) • v j i := Finset.sum_comm
            _ = ∑ r, s₁ r • ∑ i, α (e a₂).1 r i • v j i :=
                Finset.sum_congr rfl fun r _ => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
        rw [this]; exact mem_intrinsicInterior_simplex_of_pos (hαj.1 (e a₂).1) hs₁_pos hs₁_sum
      exact Set.disjoint_left.mp (hαj.2.2 _ _ hp_ne) hx1v hx2v
    have hq_eq : (e a₁).2 = (e a₂).2 := by
      by_contra hq_ne
      let xw : E (k + m) := ∑ l, (∑ r, t₂ r * β (e a₁).2 r l) • w j l
      have hx1w : xw ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range (q (e a₁).2 j))) := by
        have : xw = ∑ r, t₂ r • q (e a₁).2 j r := by
          dsimp [xw, q]
          calc ∑ l, (∑ r, t₂ r * β (e a₁).2 r l) • w j l
              = ∑ l, ∑ r, (t₂ r * β (e a₁).2 r l) • w j l := Finset.sum_congr rfl fun l _ => Finset.sum_smul
            _ = ∑ r, ∑ l, (t₂ r * β (e a₁).2 r l) • w j l := Finset.sum_comm
            _ = ∑ r, t₂ r • ∑ l, β (e a₁).2 r l • w j l :=
                Finset.sum_congr rfl fun r _ => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ => mul_smul _ _ _
        rw [this]; exact mem_intrinsicInterior_simplex_of_pos (hβj.1 (e a₁).2) ht₂_pos ht₂_sum
      have hx2w : xw ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range (q (e a₂).2 j))) := by
        have : xw = ∑ r, s₂ r • q (e a₂).2 j r := by
          dsimp [xw, q]
          calc ∑ l, (∑ r, t₂ r * β (e a₁).2 r l) • w j l
              = ∑ l, (∑ r, s₂ r * β (e a₂).2 r l) • w j l := Finset.sum_congr rfl fun l _ => by rw [hB_eq l]
            _ = ∑ l, ∑ r, (s₂ r * β (e a₂).2 r l) • w j l := Finset.sum_congr rfl fun l _ => Finset.sum_smul
            _ = ∑ r, ∑ l, (s₂ r * β (e a₂).2 r l) • w j l := Finset.sum_comm
            _ = ∑ r, s₂ r • ∑ l, β (e a₂).2 r l • w j l :=
                Finset.sum_congr rfl fun r _ => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ => mul_smul _ _ _
        rw [this]; exact mem_intrinsicInterior_simplex_of_pos (hβj.1 (e a₂).2) hs₂_pos hs₂_sum
      exact Set.disjoint_left.mp (hβj.2.2 _ _ hq_ne) hx1w hx2w
    exact hne (e.injective (Prod.ext hp_eq hq_eq))
  apply (rel_iff_full _).mpr
  exact hasFullDissection_of_union S hcov hdisj (fun a => (rel_iff_full _).mp (hsubs (e a)))
end OrthoDev
end
section
section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace OrthoDev
set_option maxHeartbeats 5000000 in
theorem cor_blowup_of_hyp [Fact ORTHO_R3.H1] {d k m : ℕ} (hd : d = k + m)
    (hHyp_k : Hyp k) (hHyp_m : Hyp m)
    (s : ℕ → ℝ) (hs_pos : ∀ j, 0 < s j) (hs_lim : Tendsto s atTop (𝓝 0))
    (v : ℕ → Fin (k + 1) → E d) (v_lim : Fin (k + 1) → E d)
    (w : ℕ → Fin (m + 1) → E d) (w_lim : Fin (m + 1) → E d)
    (y : ℕ → Fin (k + 1) → E d) (hy0 : ∀ j, y j 0 = 0)
    (hv_lim : ∀ i, Tendsto (fun j => v j i) atTop (𝓝 (v_lim i)))
    (hw_lim : ∀ l, Tendsto (fun j => w j l) atTop (𝓝 (w_lim l)))
    (hy_lim : ∀ i, Tendsto (fun j => y j i) atTop (𝓝 0))
    (hv_aff : AffineIndependent ℝ v_lim)
    (hw_aff : AffineIndependent ℝ w_lim)
    (hv_ev : ∀ᶠ j in atTop, AffineIndependent ℝ (v j))
    (hw_ev : ∀ᶠ j in atTop, AffineIndependent ℝ (w j))
    (hvw_ev : ∀ᶠ j in atTop, ∀ i₁ i₂ : Fin (k + 1), ∀ l : Fin (m + 1),
      ⟪v j i₁ - v j i₂, w j l⟫ = 0)
    (hvy_ev : ∀ᶠ j in atTop, ∀ i₁ i₂ i₃ : Fin (k + 1),
      ⟪v j i₁ - v j i₂, y j i₃⟫ = 0) :
    ∀ᶠ j in atTop, HasRelOrthoDissection (m := k + m)
      (convexHull ℝ (Set.range (Sum.elim
        (fun l : Fin (m + 1) => v j 0 + s j • w j l)
        (fun i : {i : Fin (k + 1) // i ≠ 0} => v j i.val + y j i.val)))) := by
  let L := fun i : Fin (k+1) => if i=0 then (1:ℝ) else 0
  have hn i : 0 ≤ L i := by unfold L;split <;> norm_num
  have hh := thin_full hd hHyp_k hHyp_m s hs_pos hs_lim v v_lim w w_lim (fun _ => L) L
    (by simp [L]) hn (fun _ => tendsto_const_nhds) (Eventually.of_forall fun _ i => ⟨hn i,Iff.rfl⟩)
    y hv_lim hw_lim hy_lim hv_aff hw_aff hv_ev hw_ev hvw_ev hvy_ev
  filter_upwards [hh] with j hj
  rw [blowup_simplex_eq_cayleySolid (v j) (w j) (y j) (hy0 j) (s j) (hs_pos j)]
  simpa [L,mul_ite] using hj
end OrthoDev
end
end
section
open scoped RealInnerProductSpace Topology
open Filter
namespace OrthoDev
abbrev Idx (d : ℕ) := Fin (d+1)
def OK {d : ℕ} (p : Idx d → E d) :=
  HasRelOrthoDissection (m := d) (convexHull ℝ (Set.range p))
def lifted {d : ℕ} (S : Finset (Idx d)) (z : Idx d → E d) (i : Idx d) : ℝ × E d :=
  (if i ∈ S then 1 else 0, z i)
def Shape {d : ℕ} (S : Finset (Idx d)) (z : Idx d → E d) : Prop :=
  LinearIndependent ℝ (lifted S z)
def Approaches {d : ℕ} (S : Finset (Idx d)) (z : Idx d → E d)
    (s : ℕ → ℝ) (p : ℕ → Idx d → E d) :=
  ∀ i, Tendsto (fun j => (if i ∈ S then (s j)⁻¹ else 1) • p j i) atTop (𝓝 (z i))
set_option maxHeartbeats 5000000 in
lemma Shape.long {d : ℕ} {S : Finset (Idx d)} {z : Idx d → E d}
    (h : Shape S z) {ι : Type} [Fintype ι] {f : ι → Idx d}
    (hf : Function.Injective f) (hf' : ∀ i, f i ∉ S) :
    LinearIndependent ℝ (z ∘ f) := by
  have hh := LinearIndependent.comp (show LinearIndependent ℝ (lifted S z) from h) f hf
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  apply Fintype.linearIndependent_iff.mp hh a
  apply Prod.ext
  · simp [Prod.fst_sum, lifted, hf']
  · simpa only [Prod.snd_sum,Prod.smul_snd, Function.comp_apply,lifted,Prod.snd_zero] using ha
set_option maxHeartbeats 5000000 in
lemma Shape.short {d : ℕ} {S : Finset (Idx d)} {z : Idx d → E d}
    (h : Shape S z) {ι : Type} [Fintype ι] {f : ι → Idx d}
    (hf : Function.Injective f) (hf' : ∀ i, f i ∈ S) :
    AffineIndependent ℝ (z ∘ f) := by
  have hh := LinearIndependent.comp (show LinearIndependent ℝ (lifted S z) from h) f hf
  refine (affineIndependent_iff_of_fintype ℝ _).mpr fun a ha hz => ?_
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ ha (0 : E d)] at hz
  simp only [Finset.weightedVSubOfPoint_apply,vsub_eq_sub,sub_zero] at hz
  apply Fintype.linearIndependent_iff.mp hh a
  apply Prod.ext
  · simp [Prod.fst_sum, lifted, hf',ha]
  · simpa only [Prod.snd_sum,Prod.smul_snd, Function.comp_apply,lifted,Prod.snd_zero] using hz
set_option maxHeartbeats 5000000 in
lemma tends_aff {k d : ℕ} {v : ℕ → Idx k → E d} {z : Idx k → E d}
    (h : ∀ i, Tendsto (fun j => v j i) atTop (𝓝 (z i))) (hz : AffineIndependent ℝ z) :
    ∀ᶠ j in atTop, AffineIndependent ℝ (v j) :=
  (tendsto_pi_nhds.mpr h).eventually (isOpen_setOfPred_affineIndependent.mem_nhds hz)
set_option maxHeartbeats 5000000 in
lemma orthAdjust {d m : ℕ} (w : ℕ → Idx m → E d) (u : Idx m → E d)
    (hw : ∀ i, Tendsto (fun j => w j i) atTop (𝓝 (u i))) (hu : AffineIndependent ℝ u)
    (h0 : ∀ j, w j 0 = 0) (x : ℕ → E d) (x₀ : E d)
    (hx : Tendsto x atTop (𝓝 x₀)) (hxu : ∀ i, ⟪x₀,u i⟫ = 0) :
    ∃ y : ℕ → E d, Tendsto y atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, (∀ i, ⟪x j - y j,w j i⟫ = 0) ∧
        ∀ v : E d, (∀ i, ⟪v,w j i⟫ = 0) → ⟪v,y j⟫ = 0 := by
  let I := {i : Idx m // i ≠ 0}
  let b : ℕ → I → E d := fun j i => w j i.val - w j 0
  let c : I → E d := fun i => u i.val - u 0
  have hc : LinearIndependent ℝ c :=
    (affineIndependent_iff_linearIndependent_vsub ℝ u 0).mp hu
  have hb : ∀ i, Tendsto (fun j => b j i) atTop (𝓝 (c i)) :=
    fun i => (hw i.val).sub (hw 0)
  obtain ⟨a,ha,he⟩ := exists_gram_solution_tendsto_fintype (α₀ := fun _ => 0)
    hc hb hx (fun i => by simp [c,inner_sub_right,hxu])
  refine ⟨fun j => ∑ i, a j i • b j i, ?_, ?_⟩
  · have he' : Tendsto (fun j => ∑ i, a j i • b j i) atTop (𝓝 (∑ i, (0:ℝ) • c i)) :=
      tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp ha i).smul (hb i)
    simpa using he'
  filter_upwards [he] with j hj
  constructor
  · intro i
    by_cases hi : i = 0
    · simp [hi,h0]
    have ht := hj ⟨i,hi⟩
    change ⟪(∑ i, a j i • b j i) - x j, w j i - w j 0⟫ = 0 at ht
    rw [h0,sub_zero] at ht
    rw [← neg_sub, inner_neg_left,ht,neg_zero]
  · intro v hv
    simp [inner_sum,real_inner_smul_right,b,inner_sub_right,hv]
set_option maxHeartbeats 5000000 in
lemma cluster_ok [Fact ORTHO_R3.H1] {d k m : ℕ} (hd : d = k+m) (hk : Hyp k) (hm : Hyp m)
    (s : ℕ → ℝ) (hs : ∀ j, 0 < s j) (hs' : Tendsto s atTop (𝓝 0))
    (p : ℕ → Idx m → E d) (q : ℕ → Fin k → E d)
    (u : Idx m → E d) (v : Fin k → E d)
    (hp : ∀ i, Tendsto (fun j => (s j)⁻¹ • p j i) atTop (𝓝 (u i)))
    (hq : ∀ i, Tendsto (fun j => q j i) atTop (𝓝 (v i)))
    (hu : AffineIndependent ℝ u) (hv : LinearIndependent ℝ v)
    (ho : ∀ i r, ⟪v i,u r - u 0⟫ = 0) :
    ∀ᶠ j in atTop, HasRelOrthoDissection (m := d)
      (convexHull ℝ (Set.range (p j) ∪ Set.range (q j))) := by
  let w := fun j i => (s j)⁻¹ • p j i - (s j)⁻¹ • p j 0
  let b := fun i => u i - u 0
  have hw : ∀ i, Tendsto (fun j => w j i) atTop (𝓝 (b i)) :=
    fun i => (hp i).sub (hp 0)
  have hb : AffineIndependent ℝ b := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
    simpa [b, vsub_eq_sub] using (affineIndependent_iff_linearIndependent_vsub ℝ u 0).mp hu
  have hp₀ : Tendsto (fun j => p j 0) atTop (𝓝 0) := by
    simpa [smul_inv_smul₀ (hs _).ne'] using hs'.smul (hp 0)
  have hadj (i : Fin k) := orthAdjust w b hw hb (fun j => sub_self _) (fun j => q j i - p j 0)
    (v i) (by simpa using (hq i).sub hp₀) (ho i)
  choose Y hY hY' using hadj
  let V : ℕ → Idx k → E d := fun j => Fin.cons (p j 0) (fun i => q j i - Y i j)
  let V₀ : Idx k → E d := Fin.cons 0 v
  let F : ℕ → Idx k → E d := fun j => Fin.cons 0 (fun i => Y i j)
  have hV : ∀ i, Tendsto (fun j => V j i) atTop (𝓝 (V₀ i)) := by
    intro i; cases i using Fin.cases with
    | zero => simpa [V,V₀] using hp₀
    | succ i => simpa [V,V₀] using (hq i).sub (hY i)
  have hF : ∀ i, Tendsto (fun j => F j i) atTop (𝓝 0) := by
    intro i; cases i using Fin.cases with
    | zero => simp [F,tendsto_const_nhds]
    | succ i => simpa [F] using hY i
  have hV₀ : AffineIndependent ℝ V₀ := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
    let e : {i : Idx k // i ≠ 0} → Fin k := fun i => i.val.pred i.property
    have he : Function.Injective e := fun i j h => Subtype.ext (by
      simpa only [e,Fin.succ_pred] using congrArg Fin.succ h)
    have heq : (fun i : {i : Idx k // i ≠ 0} => V₀ i.val -ᵥ V₀ 0) = v ∘ e := by
      funext ⟨i,hi⟩
      cases i using Fin.cases with
      | zero => contradiction
      | succ i => simp [V₀,vsub_eq_sub,e]
    rw [heq]
    exact hv.comp e he
  have hall := Filter.eventually_all.mpr hY'
  have hperp : ∀ᶠ j in atTop, ∀ a c : Idx k, ∀ i : Idx m, ⟪V j a - V j c,w j i⟫ = 0 := by
    filter_upwards [hall] with j hj
    have aux (a : Idx k) (i : Idx m) : ⟪V j a - p j 0,w j i⟫ = 0 := by
      cases a using Fin.cases with
      | zero => simp [V]
      | succ a =>
        simp only [V,Fin.cons_succ]
        rw [sub_right_comm]; exact (hj a).1 i
    intro a c i
    rw [show V j a - V j c = V j a - p j 0 - (V j c - p j 0) by abel,
      inner_sub_left,aux,aux,sub_self]
  have hperp' : ∀ᶠ j in atTop, ∀ a c i : Idx k, ⟪V j a - V j c,F j i⟫ = 0 := by
    filter_upwards [hall,hperp] with j hj hj' a c i
    cases i using Fin.cases with
    | zero => simp [F]
    | succ i => exact (hj i).2 _ (hj' a c)
  have hr := cor_blowup_of_hyp hd hk hm s hs hs' V V₀ w b F (fun _ => rfl)
    hV hw hF hV₀ hb (tends_aff hV hV₀) (tends_aff hw hb) hperp hperp'
  filter_upwards [hr] with j hj
  rw [← hd] at hj
  suffices h : Set.range (p j) ∪ Set.range (q j) = Set.range (Sum.elim
      (fun l : Idx m => V j 0 + s j • w j l)
      (fun i : {i : Idx k // i ≠ 0} => V j i.val + F j i.val)) by rwa [h]
  ext x
  simp only [Set.mem_union,Set.mem_range,Sum.exists,Sum.elim_inl,Sum.elim_inr]
  have hpeq (i) : V j 0 + s j • w j i = p j i := by
    simp [V,w,smul_sub,smul_inv_smul₀ (hs j).ne']
  simp_rw [hpeq]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i.succ,Fin.succ_ne_zero i⟩, by simp [V,F]⟩
  · rintro ⟨⟨i,hi⟩,rfl⟩
    cases i using Fin.cases with
    | zero => contradiction
    | succ i => exact ⟨i,by simp [V,F]⟩
end OrthoDev
end
section
open scoped RealInnerProductSpace Topology
open Filter
namespace OrthoDev
def Fails {d : ℕ} (S : Finset (Idx d)) (z : Idx d → E d) : Prop :=
  ∃ (s : ℕ → ℝ) (p : ℕ → Idx d → E d), (∀ j, 0 < s j) ∧
    Tendsto s atTop (𝓝 0) ∧ Approaches S z s p ∧
    (∀ᶠ j in atTop, AffineIndependent ℝ (p j)) ∧ ¬ ∀ᶠ j in atTop, OK (p j)
set_option maxHeartbeats 5000000 in
lemma aligned [Fact ORTHO_R3.H1] {d : ℕ} (ih : ∀ n < d, Hyp n) {S : Finset (Idx d)} {z : Idx d → E d}
    (hsz : 2 ≤ S.card) (hlt : S.card ≤ d) (h : Shape S z)
    (ho : ∀ l ∉ S, ∀ i ∈ S, ∀ r ∈ S, ⟪z l,z i - z r⟫ = 0) : ¬ Fails S z := by
  rintro ⟨s,p,hs,hs',hp,_,hn⟩
  let m := S.card - 1
  let k := d - m
  have hd : d = k+m := by unfold k m; omega
  let a : Idx m ≃ ↥S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; unfold m; omega)).symm
  let b : Fin k ≃ ↥(Sᶜ : Finset (Idx d)) := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin]; unfold k m; omega)).symm
  let A := fun i => (a i).val
  let B := fun i => (b i).val
  have hA : ∀ i, A i ∈ S := fun i => (a i).property
  have hB : ∀ i, B i ∉ S := fun i => Finset.mem_compl.mp (b i).property
  have ha : Function.Injective A := Subtype.val_injective.comp a.injective
  have hb : Function.Injective B := Subtype.val_injective.comp b.injective
  apply hn
  have hc := cluster_ok hd (ih k (by unfold k m; omega)) (ih m (by unfold m; omega)) s hs hs'
    (fun j i => p j (A i)) (fun j i => p j (B i)) (z ∘ A) (z ∘ B)
    (fun i => by simpa only [Function.comp_apply,if_pos (hA i)] using hp (A i))
    (fun i => by simpa only [Function.comp_apply,if_neg (hB i),one_smul] using hp (B i))
    (h.short ha hA) (h.long hb hB)
    (fun i r => ho _ (hB i) _ (hA r) _ (hA 0))
  filter_upwards [hc] with j hj
  have he : Set.range (p j) = Set.range (fun i => p j (A i)) ∪ Set.range (fun i => p j (B i)) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      by_cases hi : i ∈ S
      · exact Or.inl ⟨a.symm ⟨i,hi⟩,by simp [A]⟩
      · exact Or.inr ⟨b.symm ⟨i,Finset.mem_compl.mpr hi⟩,by simp [B]⟩
    · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨A i,rfl⟩
      · exact ⟨B i,rfl⟩
  unfold OK
  rwa [he]
set_option maxHeartbeats 5000000 in
lemma li_update_sum {ι V : Type} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    {u : ι → V} (h : LinearIndependent ℝ u) (G : Finset ι)
    (a : ι → ℝ) (i : ι) (hi : i ∈ G) (ha : a i ≠ 0) :
    LinearIndependent ℝ (Function.update u i (∑ l ∈ G, a l • u l)) := by
  let v := fun j => if j ∈ G then a j else 0
  have hv : ∀ j, v j ≠ 0 → j ∈ G := by intro j hj; by_contra h'; exact hj (if_neg h')
  apply h.update
  refine ⟨1,one_mem _,Finsupp.onFinset G v hv,?_,?_⟩
  · simpa [mem_nonZeroDivisors_iff_ne_zero, v,hi] using ha
  · rw [one_smul,Finsupp.linearCombination_onFinset]
    exact Finset.sum_congr rfl fun j hj => by simp [v,hj]
set_option maxHeartbeats 5000000 in
lemma shape_after {d : ℕ} {S B : Finset (Idx d)} {z : Idx d → E d}
    (h : Shape S z) (hB : ∀ i ∈ B, i ∉ S) (r : Idx d) (hr : r ∈ S)
    (c : Idx d → ℝ) (hc : ∀ l ∈ B, 0 < c l) (i : Idx d) (hi : i ∈ insert r B) :
    Shape (insert i S) (Function.update z i (z r + ∑ l ∈ B, c l • z l)) := by
  let a := Function.update c r 1
  have hii : a i ≠ 0 := by
    rcases Finset.mem_insert.mp hi with e | e
    · simp [e,a]
    · have ne : i ≠ r := fun h' => hB i e (h'.symm ▸ hr)
      simp [a,ne,(hc i e).ne']
  have hsum : ∑ l ∈ insert r B, a l • lifted S z l =
      ((1:ℝ), z r + ∑ l ∈ B, c l • z l) := by
    rw [Finset.sum_insert (show r ∉ B from fun hh => hB r hh hr)]
    have hrest : ∑ l ∈ B, a l • lifted S z l = ((0:ℝ),∑ l ∈ B,c l • z l) := by
      apply Prod.ext
      · rw [Prod.fst_sum]
        exact Finset.sum_eq_zero fun l hl => by simp [lifted,hB l hl]
      · rw [Prod.snd_sum]
        exact Finset.sum_congr rfl fun l hl => by
          have ne : l ≠ r := fun h' => hB l hl (h'.symm ▸ hr)
          simp [lifted,a,ne]
    rw [hrest]; simp [lifted,hr,a]
  have hh := li_update_sum (show LinearIndependent ℝ (lifted S z) from h) _ a i hi hii
  rw [hsum] at hh
  unfold Shape
  convert hh using 1 <;> try rfl
  funext l
  by_cases he : l = i <;> simp [lifted,he]
set_option maxHeartbeats 5000000 in
lemma move {d : ℕ} {S B : Finset (Idx d)} {z : Idx d → E d}
    (h : Fails S z) (hB : ∀ i ∈ B, i ∉ S) (r : Idx d) (hr : r ∈ S)
    (c : Idx d → ℝ) (hc : ∀ l ∈ B, 0 < c l) :
    ∃ i ∈ insert r B, Fails (insert i S) (Function.update z i (z r + ∑ l ∈ B, c l • z l)) := by
  obtain ⟨s,p,hs,hs',hp,hp',hn⟩ := h
  let L := ∑ l ∈ B,c l
  let A := fun j => 1 - s j * L
  let w := fun j i => if i = r then A j else if i ∈ B then s j * c i else 0
  let C := fun j => ∑ i, w j i • p j i
  let G := insert r B
  have hnr : r ∉ B := fun hh => hB r hh hr
  have hA : Tendsto A atTop (𝓝 1) := by simpa [A] using (hs'.mul_const L).const_sub 1
  have hv : ∀ j, ∀ i ∉ G, w j i = 0 := by
    intro j i hi; simp only [G,Finset.mem_insert,not_or] at hi
    simp [w,hi.1,hi.2]
  have hsum : ∀ j, ∑ i, w j i = 1 := by
    intro j
    rw [← Finset.sum_subset (Finset.subset_univ G) (fun i _ hi => hv j i hi),
      Finset.sum_insert hnr]
    have h1 : ∑ i ∈ B,w j i = s j * L := by
      unfold L; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by
        simp [w,hi,show i ≠ r by rintro rfl; contradiction]
    rw [h1]; simp [w,A]
  have hpw : ∀ᶠ j in atTop, ∀ i ∈ G, 0 < w j i := by
    filter_upwards [hA.eventually (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))] with j hj i hi
    rcases Finset.mem_insert.mp hi with e | e
    · simpa [w,e] using hj
    · simpa [w,e,show i ≠ r by rintro rfl; contradiction] using mul_pos (hs j) (hc i e)
  have hC : Tendsto (fun j => (s j)⁻¹ • C j) atTop (𝓝 (z r + ∑ l ∈ B, c l • z l)) := by
    have htr : Tendsto (fun j => (s j)⁻¹ • p j r) atTop (𝓝 (z r)) := by
      simpa only [if_pos hr] using hp r
    have htl : Tendsto (fun j => ∑ l ∈ B, c l • p j l) atTop (𝓝 (∑ l ∈ B, c l • z l)) :=
      tendsto_finsetSum _ fun l hl => by
        have hj : Tendsto (fun j => p j l) atTop (𝓝 (z l)) := by simpa [hB l hl] using hp l
        exact hj.const_smul (c l)
    refine (show Tendsto (fun j => A j • ((s j)⁻¹ • p j r) + ∑ l ∈ B,c l • p j l)
      atTop _ from by simpa using (hA.smul htr).add htl).congr fun j => ?_
    unfold C
    rw [← Finset.sum_subset (Finset.subset_univ G) (fun i _ hi => by rw [hv j i hi, zero_smul]),
      Finset.sum_insert hnr, smul_add, smul_comm (A j), Finset.smul_sum]
    congr 1
    · simp [w]
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hne : l ≠ r := fun he => hnr (he ▸ hl)
      simp only [w,if_neg hne,if_pos hl,mul_smul,inv_smul_smul₀ (hs j).ne']
  by_contra! hh
  apply hn
  have hgood : ∀ᶠ j in atTop, ∀ i : ↥G, OK (Function.update (p j) i.val (C j)) := by
    rw [Filter.eventually_all]
    intro i
    by_contra hbad
    apply hh i i.property
    refine ⟨s,fun j => Function.update (p j) i.val (C j),hs,hs',?_,?_,hbad⟩
    · intro l
      by_cases he : l = i.val
      · simpa [he] using hC
      · simpa [he] using hp l
    · filter_upwards [hp',hpw] with j hj hw
      exact (coning_face_dissection _ hj G ⟨r,Finset.mem_insert_self ..⟩ _ hw (hv j) (hsum j)).1 i i.property
  filter_upwards [hp',hpw,hgood] with j hj hw hg
  exact hasRelOrthoDissection_of_coning_face _ hj G ⟨r,Finset.mem_insert_self ..⟩ _ hw (hv j) (hsum j)
    fun i hi => hg ⟨i,hi⟩
end OrthoDev
end
section
open scoped RealInnerProductSpace Topology
open Filter
namespace OrthoDev
set_option maxHeartbeats 5000000 in
lemma common_target {d : ℕ} {B S : Finset (Idx d)} {z : Idx d → E d}
    (h : Shape S z) (hB : ∀ i ∈ B, i ∉ S) :
    ∃ (c : Idx d → Idx d → ℝ) (t : E d),
      (∀ r, ∀ l ∈ B, 0 < c r l) ∧
      ∀ r, ∀ l ∈ B, ⟪z l, z r + (∑ i ∈ B, c r i • z i) - t⟫ = 0 := by
  classical
  let W := Submodule.span ℝ (z '' (B : Set (Idx d)))
  let f (i : ↥B) := z i
  have he : Set.range f = z '' (B : Set (Idx d)) := by ext; simp [f]
  have hproj (r : Idx d) : ∃ a : Idx d → ℝ, ∀ l ∈ B, ⟪z l,z r - ∑ i ∈ B, a i • z i⟫ = 0 := by
    have hm : W.starProjection (z r) ∈ Submodule.span ℝ (Set.range f) := by
      rw [he]; exact W.starProjection_apply_mem _
    rw [Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨b,hb⟩ := hm
    let a (i : Idx d) : ℝ := if hi : i ∈ B then b ⟨i,hi⟩ else 0
    refine ⟨a,?_⟩
    intro l hl
    have eq : ∑ i ∈ B, a i • z i = W.starProjection (z r) := by
      rw [← Finset.sum_attach,← hb]
      exact Finset.sum_congr rfl fun i _ => by simp [a,i.property,f]
    rw [eq, real_inner_comm]
    exact W.starProjection_inner_eq_zero (z r) (z l) (Submodule.subset_span ⟨l,hl,rfl⟩)
  choose a ha using hproj
  let M (i : Idx d) := (∑ r, |a r i|) + 1
  refine ⟨fun r i => M i - a r i,∑ i ∈ B,M i • z i,?_,?_⟩
  · intro r i _
    have hle : |a r i| ≤ ∑ x, |a x i| :=
      Finset.single_le_sum (fun x _ => abs_nonneg (a x i)) (Finset.mem_univ r)
    unfold M
    linarith [le_abs_self (a r i)]
  · intro r l hl
    simp_rw [sub_smul,Finset.sum_sub_distrib]
    rw [show z r + ((∑ i ∈ B, M i • z i) - ∑ i ∈ B, a r i • z i) - ∑ i ∈ B, M i • z i =
        z r - ∑ i ∈ B, a r i • z i by abel]
    exact ha r l hl
set_option maxHeartbeats 5000000 in
theorem transverse [Fact ORTHO_R3.H1] {d : ℕ} (ih : ∀ n < d, Hyp n)
    (S B : Finset (Idx d)) (z : Idx d → E d)
    (hsz : 2 ≤ S.card) (hB : ∀ i ∈ B, i ∉ S)
    (hx : ∃ x, x ∉ S ∧ x ∉ B)
    (ho : ∀ x ∉ S, x ∉ B → ∀ i, ⟪z x,z i⟫ = 0 ∨ (i ∉ S ∧ i ∉ B))
    (h : Shape S z) : ¬ Fails S z := by
  classical
  induction B using Finset.strongInductionOn generalizing S z
  · rename_i B smaller
    intro bad
    obtain ⟨x,hxS,hxB⟩ := hx
    have hlt : S.card ≤ d := by
      have hh := Finset.card_le_univ (insert x S)
      rw [Finset.card_insert_of_notMem hxS,Fintype.card_fin] at hh
      omega
    obtain ⟨c,t,hc,ht⟩ := common_target h hB
    suffices step : ∀ (T : Finset (Idx d)), T ⊆ S →
        ∀ z' : Idx d → E d, Shape S z' → Fails S z' →
        (∀ l, l ∉ S → z' l = z l) →
        (∀ i ∈ T, z' i = z i) →
        (∀ i ∈ S, i ∉ T → ∀ l ∈ B, ⟪z l,z' i - t⟫ = 0) →
        (∀ l ∉ S, l ∉ B → ∀ i ∈ S, ⟪z l,z' i⟫ = 0) → False by
      apply step S (Finset.Subset.refl S) z h bad (fun _ _ => rfl) (fun _ _ => rfl)
      · exact fun i hi hn => (hn hi).elim
      · exact fun l hl hnl i hi => (ho l hl hnl i).resolve_right fun e => e.1 hi
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ z' hh hf hel _ hdone horth
      apply aligned ih hsz hlt hh _ hf
      intro l hl i hi r hr
      rw [hel l hl]
      by_cases hlb : l ∈ B
      · rw [show z' i - z' r = z' i - t - (z' r - t) by abel,inner_sub_right,
          hdone i hi (by simp) l hlb,hdone r hr (by simp) l hlb,sub_self]
      · rw [inner_sub_right,horth l hl hlb i hi,horth l hl hlb r hr,sub_self]
    | @insert r T hr recT =>
      intro hsub z' hh hf hel hold hdone horth
      have hrS := hsub (Finset.mem_insert_self r T)
      have hrz := hold r (Finset.mem_insert_self r T)
      let y := z' r + ∑ i ∈ B, c r i • z' i
      have hy (l) (hl : l ∉ S) (hlB : l ∉ B) : ⟪z l,y⟫ = 0 := by
        unfold y
        rw [inner_add_right,horth l hl hlB r hrS,zero_add,inner_sum]
        apply Finset.sum_eq_zero
        intro i hi
        have hz := (ho l hl hlB i).resolve_right fun e => e.2 hi
        rw [real_inner_smul_right,hel i (hB i hi),hz,mul_zero]
      obtain ⟨i,hi,hf'⟩ := move hf hB r hrS (c r) (hc r)
      have hh' := shape_after hh hB r hrS (c r) (hc r) i hi
      rcases Finset.mem_insert.mp hi with heq | hiB
      · subst i
        rw [Finset.insert_eq_of_mem hrS] at hh' hf'
        apply recT (fun i hi => hsub (Finset.mem_insert_of_mem hi))
          (Function.update z' r y) hh' hf'
        · intro l hl
          rw [Function.update_of_ne (show l ≠ r by rintro rfl; contradiction),hel l hl]
        · intro i hi
          rw [Function.update_of_ne (show i ≠ r by rintro rfl; contradiction)]
          exact hold i (Finset.mem_insert_of_mem hi)
        · intro i hi hn l hl
          by_cases he : i = r
          · rw [he,Function.update_self]
            have ey : y = z r + ∑ i ∈ B,c r i • z i := by
              unfold y; rw [hrz]
              exact congrArg (z r + ·) (Finset.sum_congr rfl fun i hi => by rw [hel i (hB i hi)])
            rw [ey]; exact ht r l hl
          · rw [Function.update_of_ne he]
            exact hdone i hi (by simp [he,hn]) l hl
        · intro l hl hlB i hi
          by_cases he : i = r
          · rw [he,Function.update_self]; exact hy l hl hlB
          · rw [Function.update_of_ne he]; exact horth l hl hlB i hi
      · refine smaller (B.erase i) (Finset.erase_ssubset hiB) (insert i S)
          (Function.update z' i y) (hsz.trans (Finset.card_le_card (Finset.subset_insert ..))) ?_
          ⟨x,?_,?_⟩ ?_ hh' hf'
        · intro l hl
          obtain ⟨hne,hhb⟩ := Finset.mem_erase.mp hl
          simp [hne,hB l hhb]
        · simp [hxS,show x ≠ i by rintro rfl; contradiction]
        · exact fun e => hxB (Finset.mem_of_mem_erase e)
        · intro l hl hl' a
          simp only [Finset.mem_insert,not_or] at hl
          have hlb : l ∉ B := fun e => hl' (Finset.mem_erase.mpr ⟨hl.1,e⟩)
          rw [Function.update_of_ne hl.1,hel l hl.2]
          by_cases he : a = i
          · rw [he,Function.update_self]; exact Or.inl (hy l hl.2 hlb)
          rw [Function.update_of_ne he]
          by_cases ha : a ∈ S
          · exact Or.inl (horth l hl.2 hlb a ha)
          rw [hel a ha]
          exact (ho l hl.2 hlb a).imp_right fun e =>
            ⟨by simp [he,ha],fun h' => e.2 (Finset.mem_of_mem_erase h')⟩
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
def FlatBad {d : ℕ} (z u : Idx d → E d) : Prop :=
  ∃ (s : ℕ → ℝ) (p : ℕ → Idx d → E d), (∀ j, 0 < s j) ∧ Tendsto s atTop (𝓝 0) ∧
    (∀ i, Tendsto (fun j => (s j)⁻¹ • (p j i - z i)) atTop (𝓝 (u i))) ∧
    (∀ᶠ j in atTop, AffineIndependent ℝ (p j)) ∧ ¬ ∀ᶠ j in atTop, OK (p j)
def Panel {d : ℕ} (n : E d) (z u : Idx d → E d) : Prop :=
  (∀ i j, ⟪n,z i - z j⟫ = 0) ∧
    AffineIndependent ℝ (fun i => z i + ⟪n,u i⟫ • n)
def mix {d : ℕ} (a : Idx d → ℝ) (z : Idx d → E d) := ∑ i, a i • z i
def Weights {d : ℕ} (G : Finset (Idx d)) (a : Idx d → ℝ) : Prop :=
  (∀ i ∈ G, 0 < a i) ∧ (∀ i ∉ G, a i = 0) ∧ ∑ i, a i = 1
set_option maxHeartbeats 5000000 in
lemma taylor_zero {d : ℕ} {s : ℕ → ℝ} {p : ℕ → E d} {z u : E d}
    (hs : ∀ j, 0 < s j) (ht : Tendsto s atTop (𝓝 0))
    (hp : Tendsto (fun j => (s j)⁻¹ • (p j - z)) atTop (𝓝 u)) :
    Tendsto p atTop (𝓝 z) := by
  simpa [smul_inv_smul₀ (hs _).ne'] using (ht.smul hp).add_const z
set_option maxHeartbeats 5000000 in
lemma panel_cut {d : ℕ} {z u : Idx d → E d} {n : E d} (hn : Panel n z u)
    {G : Finset (Idx d)} (a b : Idx d → ℝ) (ha : Weights G a) (hb : ∑ i,b i = 0)
    {r : Idx d} (hr : r ∈ G) :
    Panel n (Function.update z r (mix a z)) (Function.update u r (mix a u + mix b z)) := by
  let L := fun i => z i + ⟪n,u i⟫ • n
  have he i : ⟪n,z i⟫ = ⟪n,z 0⟫ := sub_eq_zero.mp (by rw [← inner_sub_right]; exact hn.1 _ _)
  have he' (a : Idx d → ℝ) : ⟪n,mix a z⟫ = (∑ i, a i) * ⟪n,z 0⟫ := by
    unfold mix
    rw [inner_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, he i]
  have he'' (i) : ⟪n,Function.update z r (mix a z) i⟫ = ⟪n,z 0⟫ := by
    by_cases hi : i = r
    · rw [hi,Function.update_self,he',ha.2.2,one_mul]
    · rw [Function.update_of_ne hi,he]
  refine ⟨fun i j => by rw [inner_sub_right,he'',he'',sub_self],?_⟩
  have hL : AffineIndependent ℝ (Function.update L r (mix a L)) :=
    (coning_face_dissection L hn.2 G ⟨r,hr⟩ a ha.1 ha.2.1 ha.2.2).1 r hr
  have heL : (fun i => Function.update z r (mix a z) i +
      ⟪n,Function.update u r (mix a u + mix b z) i⟫ • n) =
      Function.update L r (mix a L) := by
    funext i
    by_cases hi : i = r
    · rw [hi, Function.update_self,Function.update_self,Function.update_self,
        inner_add_right,he' b,hb,zero_mul,add_zero]
      unfold mix L
      simp_rw [smul_add,Finset.sum_add_distrib,inner_sum,real_inner_smul_right,Finset.sum_smul,mul_smul]
    · simp only [Function.update_of_ne hi,L]
  rwa [heL]

-- 沿仿射相关关系切开扁平极限。
set_option maxHeartbeats 5000000 in
lemma flat_cut {d : ℕ} {z u : Idx d → E d} (hf : FlatBad z u)
    (G : Finset (Idx d)) (hG : G.Nonempty) (a b : Idx d → ℝ)
    (ha : Weights G a) (hb : ∑ i,b i = 0) (hb' : ∀ i ∉ G, b i = 0) :
    ∃ i ∈ G, FlatBad (Function.update z i (mix a z)) (Function.update u i (mix a u + mix b z)) := by
  obtain ⟨s,p,hs,ht,hp,haff,hn⟩ := hf
  let w := fun j i => a i + s j * b i
  let C := fun j => mix (w j) (p j)
  have hsum (j) : ∑ i,w j i = 1 := by
    unfold w; rw [Finset.sum_add_distrib,← Finset.mul_sum,hb,ha.2.2]; ring
  have hzero (j) : ∀ i ∉ G,w j i = 0 := fun i hi => by simp [w,ha.2.1 i hi,hb' i hi]
  have hpos : ∀ᶠ j in atTop, ∀ i ∈ G, 0 < w j i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i ∈ G
    · have hu : Tendsto (fun j => w j i) atTop (𝓝 (a i)) := by
        simpa [w] using (ht.mul_const (b i)).const_add (a i)
      exact (hu.eventually (Ioi_mem_nhds (ha.1 i hi))).mono fun j hj _ => hj
    · simp [hi]
  have hC : Tendsto (fun j => (s j)⁻¹ • (C j - mix a z)) atTop (𝓝 (mix a u + mix b z)) := by
    have h₁ : Tendsto (fun j => ∑ i,a i • ((s j)⁻¹ • (p j i - z i))) atTop (𝓝 (mix a u)) :=
      tendsto_finsetSum _ (fun i _ => (hp i).const_smul (a i))
    have h₂ : Tendsto (fun j => mix b (p j)) atTop (𝓝 (mix b z)) :=
      tendsto_finsetSum _ (fun i _ => (taylor_zero (p := fun j => p j i) hs ht (hp i)).const_smul (b i))
    refine (h₁.add h₂).congr fun j => ?_
    dsimp only [C,mix,w]
    rw [← Finset.sum_sub_distrib, Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_smul,add_sub_right_comm,← smul_sub,smul_add,smul_comm (a i),mul_smul,inv_smul_smul₀ (hs j).ne']
  by_contra! h
  apply hn
  have hh : ∀ᶠ j in atTop, ∀ i : ↥G, OK (Function.update (p j) i.val (C j)) := by
    rw [Filter.eventually_all]
    intro i
    by_contra hbad
    apply h i i.property
    refine ⟨s,fun j => Function.update (p j) i.val (C j),hs,ht,?_,?_,hbad⟩
    · intro l
      by_cases he : l = i.val
      · simpa [he] using hC
      · simpa [he] using hp l
    · filter_upwards [haff,hpos] with j hj hw
      exact (coning_face_dissection _ hj G hG _ hw (hzero j) (hsum j)).1 i i.property
  filter_upwards [haff,hpos,hh] with j hj hw hg
  exact hasRelOrthoDissection_of_coning_face _ hj G hG _ hw (hzero j) (hsum j) fun i hi => hg ⟨i,hi⟩
set_option maxHeartbeats 5000000 in
lemma flat_plain {d : ℕ} {z u : Idx d → E d} (hf : FlatBad z u)
    (G : Finset (Idx d)) (hG : G.Nonempty) (a : Idx d → ℝ) (ha : Weights G a) :
    ∃ i ∈ G, FlatBad (Function.update z i (mix a z)) (Function.update u i (mix a u)) := by
  simpa [mix] using flat_cut hf G hG a (fun _ => 0) ha (by simp) (by simp)
set_option maxHeartbeats 5000000 in
lemma panel_plain {d : ℕ} {z u : Idx d → E d} {n : E d} (hn : Panel n z u)
    {G : Finset (Idx d)} (a : Idx d → ℝ) (ha : Weights G a)
    {r : Idx d} (hr : r ∈ G) : Panel n (Function.update z r (mix a z)) (Function.update u r (mix a u)) := by
  simpa [mix] using panel_cut hn a (fun _ => 0) ha (by simp) hr
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
set_option maxHeartbeats 5000000 in
lemma panel_kernel {d : ℕ} {z u : Idx d → E d} {n : E d} (hp : Panel n z u)
    (b : Idx d → ℝ) (hs : ∑ i,b i = 0) (hz : mix b z = 0) (hb : ⟪n,mix b u⟫ = 0) :
    ∀ i, b i = 0 := by
  apply (affineIndependent_iff_of_fintype ℝ _).mp hp.2 b hs
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hs (0 : E d)]
  simp only [Finset.weightedVSubOfPoint_apply,vsub_eq_sub,sub_zero,smul_add,
    Finset.sum_add_distrib,smul_smul,← Finset.sum_smul]
  simp only [mix,inner_sum,real_inner_smul_right] at hb hz
  rw [hb,hz,zero_smul,add_zero]
set_option maxHeartbeats 5000000 in
lemma pair_shape {d : ℕ} {z u : Idx d → E d} {n : E d} (hp : Panel n z u)
    {a b : Idx d} (hne : a ≠ b) (he : z a = z b) :
    Shape {a,b} (fun i => if i ∈ ({a,b} : Finset _) then u i else z i - z a) := by
  let S : Finset (Idx d) := {a,b}
  let c (i) := if i ∈ S then u i else z i - z a
  have hn : ⟪n,u a⟫ ≠ ⟪n,u b⟫ := fun h => hne (hp.2.injective (by rw [he,h]))
  apply Fintype.linearIndependent_iff.mpr
  intro w hw
  change ∑ i, w i • lifted S c i = 0 at hw
  have hfil : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
  have hf : w a + w b = 0 := by
    have hh := congrArg Prod.fst hw
    simp only [Prod.fst_sum,lifted,Prod.smul_fst,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Prod.fst_zero,← Finset.sum_filter] at hh
    rw [hfil] at hh; simpa [S,hne] using hh
  have hu : ∑ i,w i • c i = 0 := by
    simpa only [Prod.snd_sum,Prod.smul_snd,lifted,Prod.snd_zero] using congrArg Prod.snd hw
  have ha : w a = 0 := by
    have hh := congrArg (inner ℝ n) hu
    simp only [inner_sum,real_inner_smul_right,inner_zero_right] at hh
    have he' (i) : w i * ⟪n,c i⟫ = if i ∈ S then w i * ⟪n,u i⟫ else 0 := by
      by_cases hi : i ∈ S <;> simp [c,hi,hp.1]
    simp_rw [he'] at hh
    rw [← Finset.sum_filter] at hh
    have h0 : w a * ⟪n,u a⟫ + w b * ⟪n,u b⟫ = 0 := by rw [hfil] at hh; simpa [S,hne] using hh
    apply (mul_eq_zero.mp (show w a * (⟪n,u a⟫ - ⟪n,u b⟫) = 0 by
      linear_combination h0 - ⟪n,u b⟫ * hf)).resolve_right (sub_ne_zero.mpr hn)
  have hb : w b = 0 := by linarith
  have hz : ∑ i,w i • (z i - z a) = 0 := by
    rw [← hu]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [ha,hb]
    · simp [c,hi]
  simp_rw [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul] at hz
  let A := ∑ i,w i
  let B := (-⟪n,mix w u⟫ + A * ⟪n,u a⟫) / (⟪n,u b⟫ - ⟪n,u a⟫)
  let f := fun i => w i - (if i = a then A+B else 0) + (if i = b then B else 0)
  have hf0 : ∑ i,f i = 0 := by simp [f,Finset.sum_add_distrib,Finset.sum_sub_distrib,A]
  have hfm (v : Idx d → E d) : mix f v = mix w v - (A+B) • v a + B • v b := by
    simp [mix,f,add_smul,sub_smul,ite_smul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hfz : mix f z = 0 := by
    rw [hfm,← he,add_smul,sub_add_eq_sub_sub,sub_add_cancel]
    exact hz
  have hfu : ⟪n,mix f u⟫ = 0 := by
    rw [hfm,inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    have hd : B * (⟪n,u b⟫ - ⟪n,u a⟫) = -⟪n,mix w u⟫ + A * ⟪n,u a⟫ :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hn.symm)
    linarith
  intro i
  by_cases hi : i = a
  · rwa [hi]
  by_cases hj : i = b
  · rwa [hj]
  simpa [f,hi,hj] using panel_kernel hp f hf0 hfz hfu i
set_option maxHeartbeats 5000000 in
lemma ok_sub {d : ℕ} (p : Idx d → E d) (c : E d) :
    OK (fun i => p i - c) ↔ OK p := by
  have he : convexHull ℝ (Set.range (fun i => p i - c)) =
      (fun x => x + -c) '' convexHull ℝ (Set.range p) := by
    have h := (AffineIsometryEquiv.vaddConst ℝ (-c)).toAffineEquiv.toAffineMap.image_convexHull (Set.range p)
    change (fun x => x + -c) '' convexHull ℝ (Set.range p) =
      convexHull ℝ ((fun x => x + -c) '' Set.range p) at h
    rw [h,← Set.range_comp]
    simp [Function.comp_def, sub_eq_add_neg]
  unfold OK
  rw [he,hasRelOrthoDissection_translate_iff]
set_option maxHeartbeats 5000000 in
lemma flat_pair [Fact ORTHO_R3.H1] {d : ℕ} (ih : ∀ i < d, Hyp i)
    {z u : Idx d → E d} {n : E d} (hp : Panel n z u)
    {a b : Idx d} (hne : a ≠ b) (he : z a = z b)
    {T : Finset (Idx d)} (ha : a ∈ T) (hb : b ∈ T) (ht : 3 ≤ T.card)
    (hx : ∀ l ∈ T, ⟪z l - z a,u b - u a⟫ = 0)
    (ho : ∀ l ∈ T, ∀ r ∉ T, ⟪z l - z a,z r - z a⟫ = 0) :
    ¬ FlatBad z u := by
  let S : Finset (Idx d) := {a,b}
  let c := fun i => if i ∈ S then u i - u a else z i - z a
  have hS : S.card = 2 := by simp [S,hne]
  have hsub : S ⊆ T := by intro i hi; simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi; rcases hi with h|h <;> simp [h,ha,hb]
  have hex : ∃ x, x ∉ S ∧ x ∉ Tᶜ := by
    obtain ⟨x,hx,hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card (show S.card < T.card by omega)
    exact ⟨x,hx',by simpa using hx⟩
  have hor : ∀ l ∉ S, l ∉ Tᶜ → ∀ i, ⟪c l,c i⟫ = 0 ∨ i ∉ S ∧ i ∉ Tᶜ := by
    intro l hl hl' i
    have hlT : l ∈ T := by simpa using hl'
    by_cases hi : i ∈ S
    · left
      rw [show c l = z l - z a by simp [c,hl]]
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp [c,S]
      · simpa [c,S] using hx l hlT
    · by_cases hi' : i ∈ T
      · exact Or.inr ⟨hi,by simpa using hi'⟩
      · left; simpa [c,hl,hi] using ho l hlT i hi'
  rintro ⟨s,p,hs,ht',hlim,haf,hbad⟩
  let q := fun j i => p j i - p j a
  let c' := fun i => if i ∈ S then u i - u a else z i - z a
  have hp' : Panel n z (fun i => u i - u a) := by
    refine ⟨hp.1,?_⟩
    have hv := hp.2
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ a] at hv ⊢
    simp only [vsub_eq_sub,inner_sub_right,sub_smul] at hv ⊢
    convert hv using 1
    funext i
    abel
  apply transverse ih S Tᶜ c' (by omega) (fun i hi hi' => Finset.mem_compl.mp hi (hsub hi')) hex _ (pair_shape hp' hne he)
  · refine ⟨s,q,hs,ht',?_,?_,?_⟩
    · intro i
      by_cases hi : i ∈ S
      · have hei : z i = z a := by
          simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi
          rcases hi with h|h <;> simp [h,he]
        have hh := (hlim i).sub (hlim a)
        simpa [q,c',hi,hei,← smul_sub] using hh
      · have hx₁ := taylor_zero (p := fun j => p j i) hs ht' (hlim i)
        have hx₂ := taylor_zero (p := fun j => p j a) hs ht' (hlim a)
        simpa [q,c',hi] using hx₁.sub hx₂
    · filter_upwards [haf] with j hj
      rw [affineIndependent_iff_linearIndependent_vsub ℝ _ a] at hj ⊢
      simpa [q,vsub_eq_sub] using hj
    · exact fun h => hbad (h.mono fun j hj => (ok_sub (p j) _).mp hj)
  · exact hor
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
def Circuit {d : ℕ} (T : Finset (Idx d)) (z : Idx d → E d) (a : Idx d → ℝ) : Prop :=
  (∑ i,a i = 0) ∧ mix a z = 0 ∧ (∀ i, a i ≠ 0 ↔ i ∈ T)
def GenericAt {d : ℕ} (T : Finset (Idx d)) (a w : Idx d → ℝ) : Prop :=
  ∀ i ∈ T, ∀ l ∈ T, l ≠ i → w l ≠ (a l / a i) * w i
set_option maxHeartbeats 5000000 in
lemma larger {d : ℕ} {T : Finset (Idx d)} {z : Idx d → E d} {a : Idx d → ℝ}
    (hc : Circuit T z a) {x : Idx d} (hx : x ∉ T)
    {w : Idx d → ℝ} (hw : Weights (insert x T) w) (hg : GenericAt T a w)
    {i : Idx d} (hi : i ∈ T) :
    ∃ b, Circuit (insert x T) (Function.update z i (mix w z)) b := by
  let t := a i / w i
  have hi' : a i ≠ 0 := (hc.2.2 i).mpr hi
  have hwi := (hw.1 i (Finset.mem_insert_of_mem hi)).ne'
  have ht : t ≠ 0 := div_ne_zero hi' hwi
  let b := fun j => a j - t * w j + if j = i then t else 0
  refine ⟨b, ?_, ?_, ?_⟩
  · simp [b,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hc.1,hw.2.2]
  · have hbi : b i = t := by simp [b,t,div_mul_cancel₀ _ hwi]
    have he : ∑ j,b j • z j = t • z i - t • mix w z := by
      have ha := hc.2.1
      unfold mix at ha ⊢
      simp [b,add_smul,sub_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        ite_smul,ha,mul_smul,Finset.smul_sum]
      abel
    unfold mix
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
    rw [hbi] at he
    rw [Function.update_self,hbi,Finset.sum_congr (s₂ := Finset.univ.erase i)
      (g := fun j => b j • z j) rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
    have hrest := eq_sub_of_add_eq' he
    rw [hrest]; unfold mix; abel
  · intro j
    by_cases hji : j = i
    · subst j
      simpa [b,t,div_mul_cancel₀ _ hwi,hi] using ht
    have hj : b j = a j - t*w j := by simp [b,hji]
    rw [hj]
    by_cases hjt : j ∈ T
    · refine iff_of_true (sub_ne_zero.mpr ?_) (Finset.mem_insert_of_mem hjt)
      intro heq
      apply hg i hi j hjt hji
      unfold t at heq
      rw [div_mul_eq_mul_div] at heq
      rw [div_mul_eq_mul_div,eq_div_iff hi',mul_comm]
      exact ((eq_div_iff hwi).mp heq).symm
    · have hz : a j = 0 := not_ne_iff.mp (mt (hc.2.2 j).mp hjt)
      rw [hz,zero_sub,neg_ne_zero,mul_ne_zero_iff]
      constructor
      · intro hj'
        by_contra h'
        exact hj'.2 (hw.2.1 _ h')
      · exact fun h => ⟨ht,(hw.1 j h).ne'⟩
set_option maxHeartbeats 5000000 in
lemma mix_update_out {d : ℕ} {z : Idx d → E d} {a : Idx d → ℝ}
    {x : Idx d} (hx : a x = 0) (y : E d) : mix a (Function.update z x y) = mix a z := by
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hi : i = x
    · simp [hi,hx]
    · rw [Function.update_of_ne hi]
set_option maxHeartbeats 5000000 in
lemma generic_split {d : ℕ} {a w : Idx d → ℝ} (T : Finset (Idx d))
    (ha : ∀ i ∈ T, a i ≠ 0) (hw : ∀ i ∈ T, 0 < w i) :
    ∃ g : Idx d → ℝ, (∀ i ∈ T, 0 < g i ∧ g i < w i) ∧ GenericAt T a g ∧
      GenericAt T a (fun i => w i - g i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp [GenericAt],by simp [GenericAt]⟩
  | @insert r T hr ih =>
    obtain ⟨g,hg,hg₁,hg₂⟩ := ih (fun i hi => ha _ (Finset.mem_insert_of_mem hi))
      (fun i hi => hw _ (Finset.mem_insert_of_mem hi))
    let f₁ := fun i => a r / a i * g i
    let f₂ := fun i => w r - a r / a i * (w i - g i)
    obtain ⟨t,ht,ht'⟩ := (Set.Ioo_infinite (hw r (Finset.mem_insert_self ..))).exists_notMem_finset
      (T.image f₁ ∪ T.image f₂)
    have haux (v : Idx d → ℝ) (hv : GenericAt T a v) (y : ℝ)
        (hy : ∀ i ∈ T, y ≠ a r / a i * v i) :
        GenericAt (insert r T) a (Function.update v r y) := by
      intro i hi j hj hji
      rcases Finset.mem_insert.mp hi with e|e <;> rcases Finset.mem_insert.mp hj with e'|e'
      · exact (hji (e'.trans e.symm)).elim
      · subst i
        rw [Function.update_self,Function.update_of_ne hji]
        intro h
        apply hy j e'
        rw [h,← mul_assoc,div_mul_div_cancel₀ (ha j (Finset.mem_insert_of_mem e')),
          div_self (ha _ (Finset.mem_insert_self ..)),one_mul]
      · subst j
        rw [Function.update_self,Function.update_of_ne (Ne.symm hji)]
        exact hy i e
      · rw [Function.update_of_ne (show j ≠ r from fun h => hr (h ▸ e')),
          Function.update_of_ne (show i ≠ r from fun h => hr (h ▸ e))]
        exact hv i e j e' hji
    refine ⟨Function.update g r t,?_,haux g hg₁ t ?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with h|h
      · simpa [h] using ht
      rw [Function.update_of_ne (show i ≠ r from fun he => hr (he ▸ h))]
      exact hg i h
    · intro i hi h
      exact ht' (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,hi,h.symm⟩))
    · have he : (fun i => w i - Function.update g r t i) =
          Function.update (fun i => w i - g i) r (w r - t) := by
        funext i; by_cases hi : i = r <;> simp [hi]
      rw [he]
      apply haux _ hg₂
      intro i hi h
      apply ht'
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hi,by unfold f₂; linarith⟩)
end OrthoDev
end
section
open scoped RealInnerProductSpace Topology
open Filter
namespace OrthoDev
def BiggerOK {d : ℕ} (T : Finset (Idx d)) (n : E d) : Prop :=
  ∀ U : Finset (Idx d), T ⊂ U → ∀ z u : Idx d → E d, ∀ a,
    Circuit U z a → Panel n z u → ¬ FlatBad z u
noncomputable def blend {d : ℕ} (T : Finset (Idx d)) (w : Idx d → ℝ) (x : Idx d)
    (z : Idx d → E d) : E d :=
  (1 + ∑ i ∈ T,w i)⁻¹ • (z x + ∑ i ∈ T,w i • z i)
set_option maxHeartbeats 5000000 in
lemma move_out {d : ℕ} {T : Finset (Idx d)} {n : E d} (h : BiggerOK T n)
    {z u : Idx d → E d} {a : Idx d → ℝ} (hc : Circuit T z a)
    (hp : Panel n z u) (hf : FlatBad z u) {x : Idx d} (hx : x ∉ T)
    (w : Idx d → ℝ) (hw : ∀ i ∈ T, 0 < w i) (hg : GenericAt T a w) :
    ∃ u', Panel n (Function.update z x (blend T w x z)) u' ∧
          FlatBad (Function.update z x (blend T w x z)) u' := by
  let r := (1 + ∑ i ∈ T,w i)⁻¹
  have hr : 0 < r := inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i hi => (hw i hi).le))
  let v := fun i => if i = x then r else if i ∈ T then r * w i else 0
  have he i (hi : i ∈ T) : v i = r * w i :=
    by simp [v,hi,show i ≠ x by rintro rfl; contradiction]
  have hv₀ : ∀ i ∉ insert x T, v i = 0 := by
    intro i hi; simp only [Finset.mem_insert,not_or] at hi; simp [v,hi.1,hi.2]
  have hv : Weights (insert x T) v := by
    refine ⟨?_,hv₀,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with e|e
      · simpa [v,e] using hr
      rw [he i e]; exact mul_pos hr (hw i e)
    rw [← Finset.sum_subset (Finset.subset_univ (insert x T)) (fun i _ hi => hv₀ i hi),
      Finset.sum_insert hx, Finset.sum_congr (s₁ := T) rfl he, ← Finset.mul_sum,
      show v x = r by simp [v]]
    have hne : 1 + ∑ i ∈ T,w i ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i hi => (hw i hi).le)).ne'
    simpa using (show r*1 + r * ∑ i ∈ T,w i = 1 by rw [← mul_add]; exact inv_mul_cancel₀ hne)
  have hgv : GenericAt T a v := by
    intro i hi l hl hn h'
    rw [he i hi,he l hl,mul_left_comm] at h'
    exact hg i hi l hl hn (mul_left_cancel₀ hr.ne' h')
  have hm : mix v z = blend T w x z := by
    unfold mix blend
    rw [← Finset.sum_subset (Finset.subset_univ (insert x T))
      (fun i _ hi => by rw [hv₀ i hi,zero_smul]),Finset.sum_insert hx,smul_add r]
    congr 1
    · simp [v]
    · rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [he i hi,mul_smul]
  obtain ⟨i,hi,hb⟩ := flat_plain hf _ ⟨x,Finset.mem_insert_self ..⟩ v hv
  have hp' := panel_plain hp v hv hi
  rcases Finset.mem_insert.mp hi with heq|hi'
  · subst i; rw [hm] at hp' hb; exact ⟨_,hp',hb⟩
  obtain ⟨b,hb'⟩ := larger hc hx hv hgv hi'
  exact (h _ (Finset.ssubset_insert hx) _ _ _ hb' hp' hb).elim
set_option maxHeartbeats 5000000 in
lemma orth_coeff {d : ℕ} (T : Finset (Idx d)) (z : Idx d → E d) (m v : E d) :
    ∃ w : Idx d → ℝ, ∀ i ∈ T, ⟪z i - m, v + ∑ l ∈ T, w l • (z l - m)⟫ = 0 := by
  let f := fun l : ↥T => z l.val - m
  let W := Submodule.span ℝ (Set.range f)
  have hm : W.starProjection (-v) ∈ Submodule.span ℝ (Set.range f) := W.starProjection_apply_mem _
  rw [Submodule.mem_span_range_iff_exists_fun] at hm
  obtain ⟨b,hb⟩ := hm
  let a (i : Idx d) : ℝ := if hi : i ∈ T then b ⟨i,hi⟩ else 0
  refine ⟨a,?_⟩
  intro l hl
  have eq : ∑ i ∈ T, a i • (z i - m) = W.starProjection (-v) := by
    rw [← Finset.sum_attach,← hb]
    exact Finset.sum_congr rfl fun i _ => by simp [a,i.property,f]
  have he := W.starProjection_inner_eq_zero (-v) (z l - m) (Submodule.subset_span ⟨⟨l,hl⟩,rfl⟩)
  rw [eq,real_inner_comm,← neg_neg (v + _),inner_neg_left,neg_add,← sub_eq_add_neg,he,neg_zero]
set_option maxHeartbeats 5000000 in
lemma pos_orth_coeff {d : ℕ} {T : Finset (Idx d)} {z : Idx d → E d} {m : E d}
    {p : Idx d → ℝ} (hp : Weights T p) (hm : mix p z = m) (v : E d) :
    ∃ w : Idx d → ℝ, (∀ i ∈ T, 0 < w i) ∧
      ∀ i ∈ T, ⟪z i - m, v + ∑ l ∈ T, w l • (z l - m)⟫ = 0 := by
  obtain ⟨b,hb⟩ := orth_coeff T z m v
  let C := (∑ i ∈ T,|b i / p i|) + 1
  refine ⟨fun i => b i + C * p i,?_,?_⟩
  · intro i hi
    have hle : |b i / p i| ≤ ∑ j ∈ T,|b j / p j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (b j / p j)) hi
    have hlt : -(b i) / p i < C := by rw [neg_div]; unfold C; linarith [neg_le_abs (b i / p i)]
    linarith [(div_lt_iff₀ (hp.1 i hi)).mp hlt]
  have hzero : ∑ l ∈ T,p l • (z l - m) = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => by rw [hp.2.1 i hi,zero_smul])]
    simp_rw [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hp.2.2,one_smul]
    exact sub_eq_zero.mpr hm
  simp_rw [add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,hzero,smul_zero,add_zero]
  exact hb
set_option maxHeartbeats 5000000 in
lemma fix_one {d : ℕ} {T : Finset (Idx d)} {n : E d} (h : BiggerOK T n)
    {z u : Idx d → E d} {a : Idx d → ℝ} (hc : Circuit T z a)
    (hp : Panel n z u) (hf : FlatBad z u) {x : Idx d} (hx : x ∉ T)
    {p : Idx d → ℝ} (hw : Weights T p) {m : E d} (hm : mix p z = m) :
    ∃ y u', Panel n (Function.update z x y) u' ∧ FlatBad (Function.update z x y) u' ∧
      ∀ l ∈ T, ⟪z l - m,y - m⟫ = 0 := by
  obtain ⟨w,hpos,hort⟩ := pos_orth_coeff hw hm (z x - m)
  obtain ⟨g,hg,hg₁,hg₂⟩ := generic_split T (fun i hi => (hc.2.2 i).mpr hi) hpos
  obtain ⟨u₁,hp₁,hf₁⟩ := move_out h hc hp hf hx g (fun i hi => (hg i hi).1) hg₁
  let z₁ := Function.update z x (blend T g x z)
  have hc₁ : Circuit T z₁ a :=
    ⟨hc.1,(mix_update_out (not_ne_iff.mp (mt (hc.2.2 x).mp hx)) _).trans hc.2.1,hc.2.2⟩
  let r := (1 + ∑ i ∈ T, g i)⁻¹
  have hr : 0 < r := inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i hi => (hg i hi).1.le))
  let q := fun i => r * (w i - g i)
  have hq : ∀ i ∈ T,0 < q i := fun i hi => mul_pos hr (sub_pos.mpr (hg i hi).2)
  have hq' : GenericAt T a q := by
    intro i hi l hl hn he
    unfold q at he
    rw [mul_left_comm (a l / a i)] at he
    exact hg₂ i hi l hl hn (mul_left_cancel₀ hr.ne' he)
  obtain ⟨u₂,hp₂,hf₂⟩ := move_out h hc₁ hp₁ hf₁ hx q hq hq'
  change Panel n (Function.update z₁ x (blend T q x z₁)) _ at hp₂
  change FlatBad (Function.update z₁ x (blend T q x z₁)) _ at hf₂
  dsimp only [z₁] at hp₂ hf₂
  rw [Function.update_idem] at hp₂ hf₂
  refine ⟨blend T q x z₁,u₂,hp₂,hf₂,?_⟩
  have cent (v : Idx d → E d) (b : Idx d → ℝ) (hb : ∀ i ∈ T,0 < b i) :
      blend T b x v - m = (1 + ∑ i ∈ T,b i)⁻¹ •
        (v x - m + ∑ i ∈ T,b i • (v i - m)) := by
    have hne : 1 + ∑ i ∈ T,b i ≠ 0 := (add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun i hi => (hb i hi).le)).ne'
    unfold blend
    simp_rw [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
    rw [show v x - m + ((∑ i ∈ T, b i • v i) - (∑ i ∈ T,b i) • m) =
      v x + (∑ i ∈ T, b i • v i) - (1 + ∑ i ∈ T,b i) • m by rw [add_smul,one_smul]; abel,
      smul_sub,inv_smul_smul₀ hne]
  intro l hl
  have eq : ∑ i ∈ T,q i • (z₁ i - m) =
      r • ((∑ i ∈ T,w i • (z i - m)) - ∑ i ∈ T,g i • (z i - m)) := by
    rw [← Finset.sum_sub_distrib,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ x := fun e => hx (e ▸ hi)
    simp only [q,z₁,Function.update_of_ne hne,mul_smul,sub_smul]
  rw [cent _ _ hq,eq,show z₁ x = blend T g x z by simp [z₁],cent _ _ (fun i hi => (hg i hi).1)]
  change ⟪_,_ • (r • _ + r • _)⟫ = 0
  rw [← smul_add,add_assoc,add_sub_cancel,real_inner_smul_right,real_inner_smul_right,hort l hl,mul_zero,mul_zero]
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
set_option maxHeartbeats 5000000 in
lemma Weights.nonempty {d : ℕ} {G : Finset (Idx d)} {a : Idx d → ℝ}
    (ha : Weights G a) : G.Nonempty := by
  by_contra! hn
  have h := ha.2.2
  simp [fun i => ha.2.1 i (by simp [hn])] at h
set_option maxHeartbeats 5000000 in
lemma partition_circuit {d : ℕ} {T : Finset (Idx d)} {z : Idx d → E d}
    {a : Idx d → ℝ} (hc : Circuit T z a) (ht : T.Nonempty) :
    ∃ (A B : Finset (Idx d)) (p q : Idx d → ℝ), Disjoint A B ∧ A ∪ B = T ∧
      Weights A p ∧ Weights B q ∧ mix p z = mix q z := by
  let f i := max (a i) 0
  let g i := max (-a i) 0
  have he i : f i - g i = a i := by unfold f g; grind
  have hs : ∑ i,f i = ∑ i,g i := by rw [← sub_eq_zero,← Finset.sum_sub_distrib]; simp_rw [he,hc.1]
  have hz : mix f z = mix g z := by
    rw [← sub_eq_zero]
    unfold mix
    simp_rw [← Finset.sum_sub_distrib,← sub_smul,he]
    exact hc.2.1
  let c := ∑ i,f i
  have hpos : 0 < c := by
    obtain ⟨i,hi⟩ := ht
    rcases ((hc.2.2 i).mpr hi).lt_or_gt with hl|hl
    · unfold c; rw [hs]
      exact Finset.sum_pos' (fun j _ => le_max_right _ _) ⟨i,Finset.mem_univ _,lt_max_of_lt_left (neg_pos.mpr hl)⟩
    · exact Finset.sum_pos' (fun j _ => le_max_right _ _) ⟨i,Finset.mem_univ _,lt_max_of_lt_left hl⟩
  let A := Finset.univ.filter fun i => 0 < a i
  let B := Finset.univ.filter fun i => a i < 0
  refine ⟨A,B,fun i => c⁻¹ * f i,fun i => c⁻¹ * g i,?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · rw [Finset.disjoint_left]; simp [A,B]; grind
  · ext i; simp [A,B,← hc.2.2 i]; grind
  · intro i hi; simp [A] at hi; exact mul_pos (inv_pos.mpr hpos) (lt_max_of_lt_left hi)
  · intro i hi; simp [A] at hi; simp [f,max_eq_right hi]
  · rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hpos.ne'
  · intro i hi; simp [B] at hi; exact mul_pos (inv_pos.mpr hpos) (lt_max_of_lt_left (neg_pos.mpr hi))
  · intro i hi; simp [B] at hi; simp [g,max_eq_right (neg_nonpos.mpr hi)]
  · rw [← Finset.mul_sum,← hs]; exact inv_mul_cancel₀ hpos.ne'
  · unfold mix at hz ⊢; simp_rw [mul_smul,← Finset.smul_sum,hz]
set_option maxHeartbeats 5000000 in
lemma shift_weights {d : ℕ} {A : Finset (Idx d)} {p : Idx d → ℝ} (hp : Weights A p)
    (w : Idx d → ℝ) (z : Idx d → E d) :
    ∃ b : Idx d → ℝ, ∑ i,b i = 0 ∧ (∀ i ∉ A,b i = 0) ∧
      mix b z = ∑ i ∈ A,w i • (z i - mix p z) := by
  let c := ∑ i ∈ A,w i
  have hf : Finset.univ.filter (fun i => i ∈ A) = A := by ext; simp
  refine ⟨fun i => (if i ∈ A then w i else 0) - c * p i,?_,?_,?_⟩
  · rw [Finset.sum_sub_distrib,← Finset.sum_filter,hf,← Finset.mul_sum,hp.2.2,mul_one,sub_self]
  · intro i hi; simp [hi,hp.2.1 i hi]
  · unfold mix
    simp_rw [sub_smul,ite_smul,zero_smul,mul_smul,Finset.sum_sub_distrib,← Finset.sum_filter,
      hf,← Finset.smul_sum,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
    rfl
set_option maxHeartbeats 5000000 in
lemma join_weights {d : ℕ} {A B : Finset (Idx d)} {p q : Idx d → ℝ}
    (hp : Weights A p) (hq : Weights B q) {z : Idx d → E d} (he : mix p z = mix q z) :
    ∃ w : Idx d → ℝ, Weights (A ∪ B) w ∧ mix w z = mix p z := by
  have hnn {G : Finset (Idx d)} {f : Idx d → ℝ} (hf : Weights G f) (i) : 0 ≤ f i := by
    by_cases hi : i ∈ G
    · exact (hf.1 i hi).le
    · exact (hf.2.1 i hi).ge
  refine ⟨fun i => (2:ℝ)⁻¹ * (p i + q i), ⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    apply mul_pos (by norm_num)
    rcases Finset.mem_union.mp hi with h|h
    · exact add_pos_of_pos_of_nonneg (hp.1 i h) (hnn hq i)
    · exact add_pos_of_nonneg_of_pos (hnn hp i) (hq.1 i h)
  · intro i hi; simp only [Finset.mem_union,not_or] at hi; simp [hp.2.1 i hi.1,hq.2.1 i hi.2]
  · rw [← Finset.mul_sum,Finset.sum_add_distrib,hp.2.2,hq.2.2]; norm_num
  · unfold mix at he ⊢
    simp_rw [mul_smul,add_smul,← Finset.smul_sum,Finset.sum_add_distrib,← he,← two_smul ℝ,
      inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
set_option maxHeartbeats 5000000 in
lemma two_faces [Fact ORTHO_R3.H1] {d : ℕ} (ih : ∀ i < d, Hyp i)
    {T A B : Finset (Idx d)} {p q : Idx d → ℝ} {n m : E d} {z u : Idx d → E d}
    (ht : 3 ≤ T.card) (hd : Disjoint A B) (he : A ∪ B = T)
    (hp : Weights A p) (hq : Weights B q) (hpz : mix p z = m) (hqz : mix q z = m)
    (hn : Panel n z u)
    (ho : ∀ r ∉ T, ∀ l ∈ T, ⟪z l - m,z r - m⟫ = 0) : ¬ FlatBad z u := by
  intro hf
  obtain ⟨w,hw⟩ := orth_coeff T z m (mix q u - mix p u)
  obtain ⟨a,ha,ha',ha''⟩ := shift_weights hp w z
  obtain ⟨b,hb,hb',hb''⟩ := shift_weights hq w z
  have ha₀ : ∑ i,-a i = 0 := by rw [Finset.sum_neg_distrib,ha,neg_zero]
  have hm : mix (fun i => -a i) z = -mix a z := by simp [mix,Finset.sum_neg_distrib]
  obtain ⟨i,hi,hfi⟩ := flat_cut hf A hp.nonempty p (fun i => -a i) hp ha₀ (by simpa using ha')
  have hni := panel_cut hn p (fun i => -a i) hp ha₀ hi
  rw [hpz,hm] at hfi hni
  obtain ⟨j,hj,hfj⟩ := flat_cut hfi B hq.nonempty q b hq hb hb'
  have hnj := panel_cut hni q b hq hb hj
  have hiB := Finset.disjoint_left.mp hd hi
  rw [mix_update_out (hq.2.1 i hiB),hqz,mix_update_out (hq.2.1 i hiB),
      mix_update_out (hb' i hiB)] at hfj hnj
  have hij : i ≠ j := by rintro rfl; contradiction
  have hiT : i ∈ T := he ▸ Finset.mem_union_left B hi
  have hjT : j ∈ T := he ▸ Finset.mem_union_right A hj
  let Z := Function.update (Function.update z i m) j m
  have hzi : Z i = m := by simp [Z,hij]
  have hzj : Z j = m := by simp [Z]
  have hz l (hl : l ∉ T) : Z l = z l := by
    simp [Z,show l ≠ i by rintro rfl; contradiction,show l ≠ j by rintro rfl; contradiction]
  have lift (v : E d) (h : ∀ l ∈ T, ⟪z l - m,v⟫ = 0) :
      ∀ l ∈ T, ⟪Z l - Z i,v⟫ = 0 := by
    intro l hl
    by_cases hl' : l = i
    · simp [hl']
    by_cases hl'' : l = j
    · simp [hl'',hzi,hzj]
    rw [hzi]; simpa only [Z,Function.update_of_ne hl',Function.update_of_ne hl''] using h l hl
  refine flat_pair ih hnj hij (hzi.trans hzj.symm) hiT hjT ht ?_ ?_ hfj
  · change ∀ l ∈ T, ⟪Z l - Z i, _⟫ = 0
    simp only [Function.update_self,Function.update_of_ne hij]
    apply lift
    rw [ha'',hb'',hpz,hqz,show mix q u + (∑ i ∈ B,w i • (z i - m)) -
      (mix p u + -(∑ i ∈ A,w i • (z i - m))) = mix q u - mix p u + ∑ i ∈ T,w i • (z i - m)
      by rw [← he, Finset.sum_union hd]; abel]
    exact hw
  · intro l hl r hr
    change ⟪Z l - Z i,Z r - Z i⟫ = 0
    rw [hz r hr,show Z i = m from hzi]
    simpa only [hzi] using lift _ (ho r hr) l hl
set_option maxHeartbeats 5000000 in
theorem noFlat [Fact ORTHO_R3.H1] {d : ℕ} (ih : ∀ i < d, Hyp i)
    {T : Finset (Idx d)} (ht : 3 ≤ T.card) {n : E d} {z u : Idx d → E d}
    {a : Idx d → ℝ} (hc : Circuit T z a) (hn : Panel n z u) : ¬ FlatBad z u := by
  induction T using Finset.strongDownwardInductionOn (n := Fintype.card (Idx d)) generalizing z u a
  · rename_i T recT hcard
    have h : BiggerOK T n := fun U hu _ _ _ =>
      recT (Finset.card_le_univ U) hu (ht.trans (Finset.card_le_card hu.1))
    obtain ⟨A,B,p,q,hd,he,hp,hq,hm⟩ := partition_circuit hc (Finset.card_pos.mp (by omega))
    obtain ⟨w,hw,hw'⟩ := join_weights hp hq hm
    rw [he] at hw
    let m := mix p z
    suffices step : ∀ X : Finset (Idx d), (∀ i ∈ X,i ∉ T) →
        ∀ v t : Idx d → E d, Circuit T v a → Panel n v t →
        mix p v = m → mix q v = m → mix w v = m →
        (∀ r ∉ T,r ∉ X → ∀ l ∈ T, ⟪v l - m,v r - m⟫ = 0) → ¬ FlatBad v t by
      exact step Tᶜ (by simp) z u hc hn rfl hm.symm hw' (fun r hr h' => (h' (Finset.mem_compl.mpr hr)).elim)
    intro X
    induction X using Finset.induction_on with
    | empty =>
      intro _ v t hv ht' hpv hqv _ ho
      exact two_faces ih ht hd he hp hq hpv hqv ht' (fun r hr => ho r hr (by simp))
    | @insert x X hx recX =>
      intro hX v t hv ht' hpv hqv hwv ho hf
      have hxt := hX x (Finset.mem_insert_self ..)
      obtain ⟨y,t',hn',hf',hy⟩ := fix_one h hv ht' hf hxt hw hwv
      refine recX (fun i hi => hX i (Finset.mem_insert_of_mem hi)) _ _ ?_ hn' ?_ ?_ ?_ ?_ hf'
      · exact ⟨hv.1,(mix_update_out (not_ne_iff.mp (mt (hv.2.2 x).mp hxt)) _).trans hv.2.1,hv.2.2⟩
      · exact (mix_update_out (hp.2.1 x (fun e => hxt (he ▸ Finset.mem_union_left B e))) _).trans hpv
      · exact (mix_update_out (hq.2.1 x (fun e => hxt (he ▸ Finset.mem_union_right A e))) _).trans hqv
      · exact (mix_update_out (hw.2.1 x hxt) _).trans hwv
      intro r hr hrx l hl
      rw [Function.update_of_ne (show l ≠ x by rintro rfl; contradiction)]
      by_cases e : r = x
      · rw [e,Function.update_self]; exact hy l hl
      rw [Function.update_of_ne e]
      exact ho r hr (by simp [e,hrx]) l hl
  · exact Finset.card_le_univ _
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
def Valid {d : ℕ} (e : E d) (v : Fin (d - 1) → E d) :=
  LinearIndependent ℝ v ∧ e ∉ Submodule.span ℝ (Set.range v)
set_option maxHeartbeats 5000000 in
lemma aff_datum {d : ℕ} (hd : 1 ≤ d) (e : E d) (v : Fin (d-1) → E d) {r : ℝ}
    (hr : r ≠ 0) : AffineIndependent ℝ (datumSimplex e v r) ↔ Valid e v := by
  let J := {i : Idx d // i ≠ 0}
  let f : Option (Fin (d-1)) → J
    | none => ⟨⟨1,by omega⟩,by simp⟩
    | some i => ⟨⟨i.val+2,by omega⟩,by simp⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have he := congrArg (fun k : J => k.val.val) hij
      cases i <;> cases j <;> simp [f] at he ⊢ <;> try omega
    · rintro ⟨i,hi⟩
      by_cases h1 : i.val = 1
      · exact ⟨none,Subtype.ext (Fin.ext h1.symm)⟩
      have h0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      exact ⟨some ⟨i.val-2,by omega⟩,Subtype.ext (Fin.ext (by dsimp [f];omega))⟩
  let g : Option (Fin (d-1)) → E d := fun i => i.elim (r • e) v
  have he : (fun i : J => datumSimplex e v r i.val -ᵥ datumSimplex e v r 0) ∘
      Equiv.ofBijective f hf = g := by
    funext i
    cases i <;> simp [datumSimplex, f,g]
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0,
    ← linearIndependent_equiv (Equiv.ofBijective f hf),he,linearIndependent_option,Valid]
  change LinearIndependent ℝ v ∧ r • e ∉ Submodule.span ℝ (Set.range v) ↔ _
  rw [Submodule.smul_mem_iff _ hr]
set_option maxHeartbeats 5000000 in
lemma Valid.scale {d : ℕ} {e : E d} {v : Fin (d-1) → E d} (h : Valid e v)
    (a : Fin (d-1) → ℝ) (ha : ∀ i,a i ≠ 0) : Valid e (fun i => a i • v i) := by
  constructor
  · exact h.1.units_smul (fun i => Units.mk0 (a i) (ha i))
  · apply mt _ h.2
    have hs : Submodule.span ℝ (Set.range (fun i => a i • v i)) ≤ Submodule.span ℝ (Set.range v) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    exact fun h => hs h
set_option maxHeartbeats 5000000 in
lemma aff_edge {d : ℕ} {v : Idx d → E d} (hv : AffineIndependent ℝ v)
    {i j : Idx d} (hij : i ≠ j) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    AffineIndependent ℝ (Function.update v i ((1 - θ) • v i + θ • v j)) := by
  let w : Idx d → ℝ := fun k => (if k = i then 1 - θ else 0) + (if k = j then θ else 0)
  have hw : Weights {i,j} w := by
    refine ⟨?_,?_,?_⟩
    · intro l hl; simp only [Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl|rfl <;> simp [w,hij,hij.symm,hθ0,hθ1]
    · intro l hl; simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hl
      simp [w,hl.1,hl.2]
    · simp [w,Finset.sum_add_distrib]
  have hx := (coning_face_dissection _ hv _ hw.nonempty w hw.1 hw.2.1 hw.2.2).1 i (by simp)
  simpa [w,add_smul,ite_smul,Finset.sum_add_distrib] using hx
def far {d : ℕ} (i : Fin (d-1)) : Idx d := ⟨i.val+2,by omega⟩
set_option maxHeartbeats 5000000 in
lemma aff_shell {d : ℕ} (hd : 1 ≤ d) {e : E d} {v : Fin (d-1) → E d}
    (hv : Valid e v) (i : Fin (d-1)) {θ r : ℝ} (hθ : 0 < θ ∧ θ < 1) (hr : 0 < r) :
    AffineIndependent ℝ (Function.update (datumSimplex e v r) 0 (θ • v i)) := by
  have h := aff_edge ((aff_datum hd e v hr.ne').mpr hv)
    (show (0 : Idx d) ≠ far i by simp [far,Fin.ext_iff]) hθ.1 hθ.2
  simpa [show datumSimplex e v r (far i) = v i by simp [datumSimplex,far],
    show datumSimplex e v r 0 = 0 by simp [datumSimplex]] using h
set_option maxHeartbeats 5000000 in
lemma normal_valid {d : ℕ} {e : E d} {v : Fin (d-1) → E d} (hv : Valid e v) :
    ∃ n : E d, Valid (⟪n,e⟫ • n) v ∧ ∀ i, ⟪n,v i⟫ = 0 := by
  let W := Submodule.span ℝ (Set.range v)
  let n := e - W.starProjection e
  have hn : n ∉ W := by
    intro h
    exact hv.2 (by simpa [n] using W.add_mem h (W.starProjection_apply_mem e))
  have hne : ⟪n,e⟫ ≠ 0 := by
    intro he
    have hzero : ⟪n,n⟫ = 0 := by
      conv_lhs => rhs; unfold n
      rw [inner_sub_right,he,W.starProjection_inner_eq_zero e _ (W.starProjection_apply_mem e),sub_zero]
    exact hn ((inner_self_eq_zero.mp hzero).symm ▸ W.zero_mem)
  refine ⟨n,⟨hv.1,fun h => hn ((W.smul_mem_iff hne).mp h)⟩,?_⟩
  exact fun i => W.starProjection_inner_eq_zero _ _ (Submodule.subset_span (Set.mem_range_self i))
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
set_option maxHeartbeats 5000000 in
lemma eps_iff {P : ℝ → Prop} :
    (∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r < δ → P r) ↔ ∀ᶠ r in 𝓝[>] (0:ℝ), P r := by
  rw [Filter.eventually_iff,mem_nhdsGT_iff_exists_Ioo_subset]
  simp [Set.subset_def]
set_option maxHeartbeats 5000000 in
lemma bad_seq {P : ℝ → Prop} (h : ¬ ∀ᶠ r in 𝓝[>] (0:ℝ), P r) :
    ∃ s : ℕ → ℝ, (∀ j,0 < s j) ∧ Tendsto s atTop (𝓝 0) ∧ ∀ j, ¬ P (s j) := by
  obtain ⟨s,hs,hp⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp h).and_eventually (self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)))
  exact ⟨s,fun j => (hp j).2,hs.mono_right nhdsWithin_le_nhds,fun j => (hp j).1⟩
set_option maxHeartbeats 5000000 in
theorem shell [Fact ORTHO_R3.H1] {d : ℕ} (hd : 2 ≤ d) (ih : ∀ k < d,Hyp k)
    {e : E d} {v : Fin (d-1) → E d} (hv : Valid e v) (i : Fin (d-1))
    {θ : ℝ} (hθ : 0 < θ ∧ θ < 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), OK (Function.update (datumSimplex e v r) 0 (θ • v i)) := by
  let a : Idx d := ⟨1,by omega⟩
  let b := far i
  let T : Finset (Idx d) := {0,a,b}
  let z := Function.update (datumSimplex e v 0) 0 (θ • v i)
  let u : Idx d → E d := fun l => if l = a then e else 0
  let c : Idx d → ℝ := fun l =>
    (if l = 0 then 1 else 0) + (if l = a then θ-1 else 0) + (if l = b then -θ else 0)
  have ha : a ≠ 0 := by simp [a]
  have hb : b ≠ 0 := by simp [b,far,Fin.ext_iff]
  have hab : a ≠ b := by simp [a,b,far,Fin.ext_iff]
  have ht : 3 ≤ T.card := by simp [T,ha.symm,hb.symm,hab]
  have hza : z a = 0 := by simp [z,a,datumSimplex]
  have hzb : z b = v i := by simp [z,b,far,datumSimplex]
  have hzc : z 0 = θ • v i := by simp [z]
  have hc : Circuit T z c := by
    refine ⟨?_,?_,?_⟩
    · simp [c,Finset.sum_add_distrib]
    · simp [mix,c,add_smul,ite_smul,Finset.sum_add_distrib,hza,hzb,hzc]
    · intro l
      by_cases hl : l = 0
      · simp [hl,c,T,ha.symm,hb.symm]
      by_cases hla : l = a
      · simp [hla,c,T,ha,hab,sub_ne_zero.mpr hθ.2.ne]
      by_cases hlb : l = b
      · simp [hlb,c,T,hb,hab.symm,hθ.1.ne']
      simp [c,T,hl,hla,hlb]
  obtain ⟨n,hn,hno⟩ := normal_valid hv
  have he (r : ℝ) (x : E d) (l : Idx d) :
      Function.update (datumSimplex x v r) 0 (θ • v i) l =
      if l = a then r • x else z l := by
    by_cases hl : l = a
    · rw [if_pos hl,hl,Function.update_of_ne ha];simp [a,datumSimplex]
    rw [if_neg hl]
    by_cases h0 : l = 0
    · simp [h0,z]
    have h1 : l.val ≠ 1 := fun h => hl (Fin.ext h)
    simp [z,Function.update_of_ne h0,datumSimplex,h1]
  have hp : Panel n z u := by
    have hh l : ⟪n,z l⟫ = 0 := by
      by_cases hl : l = 0
      · rw [hl,hzc,real_inner_smul_right,hno,mul_zero]
      simp only [z,Function.update_of_ne hl,datumSimplex]
      split_ifs <;> simp [hno]
    refine ⟨fun l r => by rw [inner_sub_right,hh,hh,sub_zero],?_⟩
    have heq : (fun l => z l + ⟪n,u l⟫ • n) =
        Function.update (datumSimplex (⟪n,e⟫ • n) v 1) 0 (θ • v i) := by
      funext l
      rw [he]
      by_cases hl : l = a <;> simp [hl,u,hza]
    rw [heq];exact aff_shell (by omega) hn _ hθ one_pos
  by_contra h
  obtain ⟨s,hs,hs',hf⟩ := bad_seq h
  apply noFlat ih ht hc hp
  refine ⟨s,fun j => Function.update (datumSimplex e v (s j)) 0 (θ • v i),hs,hs',?_,
    Eventually.of_forall fun j => aff_shell (by omega) hv i hθ (hs j),?_⟩
  · intro l
    by_cases hl : l = a
    · simp [he,hl,hza,inv_smul_smul₀ (hs _).ne',u]
    · simp [he,hl,u]
  · exact fun hev => (hev.and (Eventually.of_forall hf)).exists.elim fun _ h => h.2 h.1
set_option maxHeartbeats 5000000 in
lemma rays [Fact ORTHO_R3.H1] {d : ℕ} (hd : 2 ≤ d) (ih : ∀ k < d,Hyp k)
    {e : E d} {v : Fin (d-1) → E d} (hv : Valid e v)
    (a : Fin (d-1) → ℝ) (ha : ∀ i, 0 < a i)
    (hev : IsEventuallyDissectable e v) :
    IsEventuallyDissectable e (fun i => a i • v i) := by
  refine prop_rays_of_shell hd e v a ha (fun r hr =>
    (aff_datum (by omega) _ _ hr.ne').mpr (hv.scale _ fun i => (ha i).ne')) ?_ hev
  intro θ hθ
  apply eps_iff.mpr
  rw [Filter.eventually_all]
  intro i
  let b := fun l : Fin (d-1) => if l.val < i.val then θ l * a l else a l
  have hb (l) : b l ≠ 0 := by unfold b;split; exact (mul_pos (hθ l).1 (ha l)).ne';exact (ha l).ne'
  have hh := shell hd ih (hv.scale b hb) i (hθ i)
  have he r : datumSimplex e (fun l => b l • v l) r =
      fun k : Idx d => if k.val = 0 then 0 else if k.val = 1 then r • e else
        if k.val - 2 < i.val then (θ ⟨k.val-2,by omega⟩ * a ⟨k.val-2,by omega⟩) • v ⟨k.val-2,by omega⟩
        else a ⟨k.val-2,by omega⟩ • v ⟨k.val-2,by omega⟩ := by
    funext k
    simp only [datumSimplex,b]
    split_ifs <;> rfl
  simp only [he,show b i = a i by simp [b],smul_smul] at hh
  exact hh
end OrthoDev
end
section
open scoped RealInnerProductSpace Topology
open Filter
namespace OrthoDev
abbrev Far (d : ℕ) := Fin (d-1)
structure Wall (d : ℕ) where
  a : ℝ
  b : Far d → ℝ
  r : ℝ
variable {d : ℕ}
def encode (e : E d) (v : Far d → E d) (z : ℝ) (w : Far d → ℝ) :=
  z • e + ∑ i,w i • v i
def Wall.val (W : Wall d) (z : ℝ) (w : Far d → ℝ) :=
  W.a*z + (∑ i,w i * W.b i) - W.r
def level (α u : ℝ) : Wall d := ⟨α,fun _ => 1,u⟩
def cell (e : E d) (v : Far d → E d) (α l h : ℝ) (L R : Wall d) : Set (E d) :=
  {x | ∃ z w, encode e v z w = x ∧ (∀ i,0 ≤ w i) ∧ l ≤ α*z + ∑ i,w i ∧
    α*z + ∑ i,w i ≤ h ∧ 0 ≤ L.val z w ∧ R.val z w ≤ 0}
set_option maxHeartbeats 5000000 in
lemma Valid.unique {e : E d} {v : Far d → E d} (hv : Valid e v)
    {z y : ℝ} {w t : Far d → ℝ} (h : encode e v z w = encode e v y t) :
    z = y ∧ w = t := by
  have hi : LinearIndependent ℝ (fun i : Option (Far d) => i.elim e v) :=
    linearIndependent_option.mpr hv
  let f (i : Option (Far d)) := i.elim (z-y) (fun l => w l-t l)
  have hh : ∑ i : Option (Far d),f i • i.elim e v = 0 := by
    unfold encode at h
    simp [f,Fintype.sum_option,sub_smul,Finset.sum_sub_distrib]
    rw [show z • e - y • e + ((∑ i, w i • v i) - ∑ i, t i • v i) = z • e + (∑ i, w i • v i) - (y • e + ∑ i, t i • v i) by abel,h,sub_self]
  have hz := Fintype.linearIndependent_iff.mp hi f hh
  exact ⟨sub_eq_zero.mp (hz none),funext fun i => sub_eq_zero.mp (hz (some i))⟩
set_option maxHeartbeats 5000000 in
lemma encode_comb (e : E d) (v : Far d → E d) (p q z y : ℝ) (w t : Far d → ℝ) :
    encode e v (p*z+q*y) (fun i => p*w i+q*t i) = p • encode e v z w + q • encode e v y t := by
  simp only [encode,smul_add,add_smul,Finset.smul_sum,mul_smul,Finset.sum_add_distrib];abel
set_option maxHeartbeats 5000000 in
lemma Wall.comb (W : Wall d) (p q z y : ℝ) (w t : Far d → ℝ) (h : p+q=1) :
    W.val (p*z+q*y) (fun i => p*w i+q*t i) = p*W.val z w + q*W.val y t := by
  simp only [Wall.val,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  linear_combination W.r * h
set_option maxHeartbeats 5000000 in
lemma cell_convex (e : E d) (v : Far d → E d) (α l h : ℝ) (L R : Wall d) :
    Convex ℝ (cell e v α l h L R) := by
  rintro _ ⟨z,w,rfl,hw,hl,hh,hL,hR⟩ _ ⟨y,t,rfl,ht,hl',hh',hL',hR'⟩ p q hp hq hs
  refine ⟨_,_,encode_comb _ _ p q z y w t,fun i => add_nonneg
    (mul_nonneg hp (hw i)) (mul_nonneg hq (ht i)),?_,?_,?_,?_⟩
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    linear_combination p * hl + q * hl' - l * hs
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    linear_combination p * hh + q * hh' + h * hs
  · rw [Wall.comb _ _ _ _ _ _ _ hs]; exact add_nonneg (mul_nonneg hp hL) (mul_nonneg hq hL')
  · rw [Wall.comb _ _ _ _ _ _ _ hs]; exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp hR)
      (mul_nonpos_of_nonneg_of_nonpos hq hR')
set_option maxHeartbeats 5000000 in
lemma full_pair {A B S : Set (E d)} (he : A ∪ B = S) (hd : Disjoint (interior A) (interior B))
    (ha : HasFullDissection A) (hb : HasFullDissection B) : HasFullDissection S := by
  refine hasFullDissection_of_union ![A,B] ?_ ?_ ?_
  · rw [← he];ext x;simp [Fin.exists_fin_two]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
    · exact hd
    · exact hd.symm
  · intro i;fin_cases i;exact ha;exact hb
set_option maxHeartbeats 5000000 in
lemma wall_disjoint {e : E d} {v : Far d → E d} (hv : Valid e v)
    {A B : Set (E d)} (W : Wall d) (hne : W.a ≠ 0 ∨ ∃ i, W.b i ≠ 0)
    (ha : ∀ x ∈ A, ∃ z w, encode e v z w = x ∧ W.val z w ≤ 0)
    (hb : ∀ x ∈ B, ∃ z w, encode e v z w = x ∧ 0 ≤ W.val z w) :
    Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have he : ∀ y ∈ A ∩ B, ∀ z w,encode e v z w = y → W.val z w = 0 := by
    rintro y ⟨h1,h2⟩ z w h
    obtain ⟨s,t,hst,hs⟩ := ha y h1
    obtain ⟨p,q,hpq,hp⟩ := hb y h2
    obtain ⟨rfl,rfl⟩ := hv.unique (h.trans hst.symm)
    obtain ⟨rfl,rfl⟩ := hv.unique (h.trans hpq.symm)
    exact le_antisymm hs hp
  obtain ⟨z,w,rfl,_⟩ := ha x (interior_subset hx)
  have hh := he _ ⟨interior_subset hx,interior_subset hy⟩ _ _ rfl
  obtain ⟨s,t,hst⟩ : ∃ s t,W.val s t ≠ 0 := by
    by_contra! h
    have hr : W.r = 0 := by simpa [Wall.val] using h 0 (fun _ => 0)
    rcases hne with h'|⟨i,h'⟩
    · exact h' (by simpa [Wall.val,hr] using h 1 (fun _ => 0))
    · exact h' (by simpa [Wall.val,hr,ite_mul] using h 0 (fun j => if j = i then 1 else 0))
  have ht : Tendsto (fun r : ℝ => (1-r) • encode e v z w + r • encode e v s t)
      (𝓝[>] 0) (𝓝 (encode e v z w)) := by
    have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((h.const_sub 1).smul_const (encode e v z w)).add (h.smul_const (encode e v s t))
  have hm := ht (inter_mem (mem_interior_iff_mem_nhds.mp hx) (mem_interior_iff_mem_nhds.mp hy))
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,h⟩ := (hp.and hm).exists
  have he' := he _ h _ _ (encode_comb e v (1-r) r z s w t)
  rw [Wall.comb _ _ _ _ _ _ _ (by ring),hh,mul_zero,zero_add] at he'
  exact mul_ne_zero hr.ne' hst he'
set_option maxHeartbeats 5000000 in
lemma split_level [Nonempty (Far d)] {e : E d} {v : Far d → E d} (hv : Valid e v)
    {α l h u : ℝ} {L R : Wall d} (h1 : l ≤ u) (h2 : u ≤ h)
    (ha : HasFullDissection (cell e v α l u L R))
    (hb : HasFullDissection (cell e v α u h L R)) : HasFullDissection (cell e v α l h L R) := by
  refine full_pair ?_ (wall_disjoint hv (level α u)
    (Or.inr ⟨Classical.arbitrary _,one_ne_zero⟩) ?_ ?_) ha hb
  · ext x; constructor
    · rintro (⟨z,w,hx,hw,hz,hy,ha',hb'⟩|⟨z,w,hx,hw,hz,hy,ha',hb'⟩)
      · exact ⟨z,w,hx,hw,hz,hy.trans h2,ha',hb'⟩
      · exact ⟨z,w,hx,hw,h1.trans hz,hy,ha',hb'⟩
    · rintro ⟨z,w,hx,hw,hz,hy,ha',hb'⟩
      rcases le_total (α*z+∑ i,w i) u with hu|hu
      · exact Or.inl ⟨z,w,hx,hw,hz,hu,ha',hb'⟩
      · exact Or.inr ⟨z,w,hx,hw,hu,hy,ha',hb'⟩
  · rintro x ⟨z,w,hx,_,_,hy,_⟩
    exact ⟨z,w,hx,by simpa [level,Wall.val] using sub_nonpos.mpr hy⟩
  · rintro x ⟨z,w,hx,_,hy,_⟩
    exact ⟨z,w,hx,by simpa [level,Wall.val] using sub_nonneg.mpr hy⟩
end OrthoDev
end
section
open scoped RealInnerProductSpace Topology
open Filter
namespace OrthoDev
variable {d : ℕ}
def Wall.Good (W : Wall d) (α : ℝ) := ∀ i, 0 < W.a - α*W.b i
noncomputable def Wall.atH (W : Wall d) (α u : ℝ) (i : Far d) :=
  (W.r-u*W.b i)/(W.a-α*W.b i)
def rayPt (e : E d) (v : Far d → E d) (α u z : ℝ) (i : Far d) :=
  z • e + (u - α*z) • v i
noncomputable def tracePt (e : E d) (v : Far d → E d) (α u : ℝ) (W : Wall d) (i : Far d) :=
  rayPt e v α u (W.atH α u i) i
set_option maxHeartbeats 5000000 in
lemma Wall.atH_iff {W : Wall d} {α : ℝ} (hg : W.Good α) (u : ℝ) (i : Far d) (z : ℝ) :
    W.atH α u i = z ↔ W.a*z + (u-α*z)*W.b i = W.r := by
  unfold Wall.atH
  rw [div_eq_iff (hg i).ne']
  constructor <;> intro h <;> linarith
set_option maxHeartbeats 5000000 in
lemma trace_mem {e : E d} {v : Far d → E d} {α l h u : ℝ} {L R W : Wall d}
    (hl : l ≤ u) (hh : u ≤ h) (hL : L.Good α) (hR : R.Good α) (i : Far d)
    (ha : L.atH α u i ≤ W.atH α u i) (hb : W.atH α u i ≤ R.atH α u i)
    (hw : 0 ≤ u-α*W.atH α u i) : tracePt e v α u W i ∈ cell e v α l h L R := by
  let z := W.atH α u i
  let w := fun j : Far d => if j=i then u-α*z else 0
  have hs : α*z + ∑ i,w i = u := by simp [w]
  refine ⟨z,w,?_,fun j => by unfold w;split;exact hw;exact le_rfl,?_,?_,?_,?_⟩
  · simp [encode,w,tracePt,rayPt,z,ite_smul]
  · linarith
  · linarith
  · simp only [Wall.val,w,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    have h := (Wall.atH_iff hL u i _).mp rfl
    change L.atH α u i ≤ z at ha
    linarith [mul_nonneg (hL i).le (sub_nonneg.mpr ha)]
  · simp only [Wall.val,w,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    have ht := (Wall.atH_iff hR u i _).mp rfl
    change z ≤ R.atH α u i at hb
    linarith [mul_nonneg (hR i).le (sub_nonneg.mpr hb)]
set_option maxHeartbeats 5000000 in
lemma trace_along {e : E d} {v : Far d → E d} {α l h u : ℝ} {W : Wall d}
    {P : Set (E d)} (hp : Convex ℝ P) (hl : l ≤ u) (hh : u ≤ h) (i : Far d)
    (ha : tracePt e v α l W i ∈ P) (hb : tracePt e v α h W i ∈ P) :
    tracePt e v α u W i ∈ P := by
  obtain ⟨p,q,hp',hq',hs,he⟩ : u ∈ segment ℝ l h := by
    rw [segment_eq_Icc (hl.trans hh)]; exact ⟨hl,hh⟩
  suffices e' : p • tracePt e v α l W i + q • tracePt e v α h W i = tracePt e v α u W i from
    e' ▸ hp ha hb hp' hq' hs
  simp only [smul_eq_mul] at he
  have hz : p * W.atH α l i + q * W.atH α h i = W.atH α u i := by
    unfold Wall.atH
    rw [← he,← mul_div_assoc,← mul_div_assoc,← add_div]
    congr 1
    linear_combination W.r * hs
  unfold tracePt rayPt
  rw [smul_add,smul_add,add_add_add_comm,smul_smul,smul_smul,smul_smul,smul_smul,
    ← add_smul,← add_smul,hz]
  congr 2
  linear_combination he - α*hz
set_option maxHeartbeats 5000000 in
lemma trace_weighted {e : E d} {v : Far d → E d} {α u z : ℝ} {W : Wall d}
    {P : Set (E d)} (hp : Convex ℝ P) (hg : W.Good α)
    (hm : ∀ i,tracePt e v α u W i ∈ P)
    (b : Far d → ℝ) (hb : ∀ i,0 ≤ b i) (hs : ∑ i,b i = 1)
    (he : W.a*z+(u-α*z)*(∑ i,b i * W.b i) = W.r) :
    encode e v z (fun i => (u-α*z)*b i) ∈ P := by
  let D i := W.a-α*W.b i
  let t := W.a-α*(∑ i,b i * W.b i)
  have ht : ∑ i,b i * D i = t := by
    simp only [D,t,mul_sub,mul_left_comm (b _) α,Finset.sum_sub_distrib,← Finset.mul_sum,
      ← Finset.sum_mul,hs,one_mul]
  have ht' : 0 < t := by
    rw [← ht]
    by_contra! hn
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun i _ => mul_nonneg (hb i) (hg i).le)).mp (le_antisymm hn
        (Finset.sum_nonneg fun i _ => mul_nonneg (hb i) (hg i).le))
    have hz i := (mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_right (hg i).ne'
    simp [hz] at hs
  let a i := b i * D i / t
  have ha i : 0 ≤ a i := div_nonneg (mul_nonneg (hb i) (hg i).le) ht'.le
  have has : ∑ i,a i = 1 := by unfold a;rw [← Finset.sum_div,ht,div_self ht'.ne']
  have h1 i : a i * W.atH α u i = (b i * W.r-u*(b i * W.b i))/t := by
    unfold a D Wall.atH; field_simp [(hg i).ne']
  have h2 : ∑ i,a i * W.atH α u i = z := by
    simp_rw [h1,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul,← Finset.mul_sum]
    rw [div_eq_iff ht'.ne'];unfold t;linarith
  have h3 i : a i * (u-α*W.atH α u i) = (u-α*z)*b i := by
    rw [mul_sub,mul_left_comm (a i) α,h1]
    unfold a D
    field_simp
    unfold t
    linear_combination α*b i*he
  have hmem := hp.sum_mem (t := Finset.univ) (w := a) (z := tracePt e v α u W)
    (fun i _ => ha i) has (fun i _ => hm i)
  simp only [tracePt,rayPt,smul_add,smul_smul,Finset.sum_add_distrib,← Finset.sum_smul,
    h2,h3] at hmem
  exact hmem
end OrthoDev
end
section
open scoped RealInnerProductSpace Topology
open Filter
namespace OrthoDev
variable {d : ℕ}
set_option maxHeartbeats 5000000 in
lemma scaleWeights [Nonempty (Far d)] (w : Far d → ℝ) (hw : ∀ i,0 ≤ w i)
    {t : ℝ} (hs : ∑ i,w i = t) :
    ∃ b : Far d → ℝ, (∀ i,0 ≤ b i) ∧ ∑ i,b i = 1 ∧ w = fun i => t*b i := by
  have ht : 0 ≤ t := hs ▸ Finset.sum_nonneg fun i _ => hw i
  rcases ht.eq_or_lt with he|he
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp (hs.trans he.symm)
    let j := Classical.arbitrary (Far d)
    refine ⟨fun i => if i = j then 1 else 0,fun i => by dsimp;split <;> norm_num,by simp,?_⟩
    funext i; simp [← he,hz i (Finset.mem_univ _)]
  refine ⟨fun i => w i / t,fun i => div_nonneg (hw i) he.le,?_,?_⟩
  · rw [← Finset.sum_div,hs,div_self he.ne']
  · funext i;exact (mul_div_cancel₀ _ he.ne').symm
set_option maxHeartbeats 5000000 in
lemma cell_subset [Nonempty (Far d)] {e : E d} {v : Far d → E d}
    {α l h : ℝ} {L R : Wall d} {P : Set (E d)}
    (hL : L.Good α) (hR : R.Good α) (hp : Convex ℝ P)
    (ha : ∀ i,tracePt e v α l L i ∈ P) (hb : ∀ i,tracePt e v α h L i ∈ P)
    (hc : ∀ i,tracePt e v α l R i ∈ P) (hd : ∀ i,tracePt e v α h R i ∈ P) :
    cell e v α l h L R ⊆ P := by
  rintro _ ⟨z,w,rfl,hw,hl,hh,hz,hy⟩
  let u := α*z + ∑ i,w i
  obtain ⟨b,hb',hs,he⟩ := scaleWeights w hw (show ∑ i,w i = u-α*z by unfold u;ring)
  let B (W : Wall d) := ∑ i,b i * W.b i
  let D (W : Wall d) := W.a - α*B W
  let Z (W : Wall d) := (W.r-u*B W)/D W
  have hd' (W : Wall d) (hg : W.Good α) : 0 < D W := by
    have h : ∑ i,b i * (W.a-α*W.b i) = D W := by
      simp only [D,B,mul_sub,mul_left_comm (b _) α,Finset.sum_sub_distrib,← Finset.mul_sum,
        ← Finset.sum_mul,hs,one_mul]
    rw [← h]
    obtain ⟨i,hi⟩ : ∃ i,0 < b i := by
      by_contra! h
      simp [fun i => le_antisymm (h i) (hb' i)] at hs
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hb' i) (hg i).le)
      ⟨i,Finset.mem_univ _,mul_pos hi (hg i)⟩
  have eq (W : Wall d) : W.val z w = z * D W + u*B W - W.r := by
    rw [he];simp only [Wall.val,D,B,mul_assoc,← Finset.mul_sum];ring
  have hzL : Z L ≤ z := (div_le_iff₀ (hd' L hL)).mpr (by linarith [eq L])
  have hzR : z ≤ Z R := (le_div_iff₀ (hd' R hR)).mpr (by linarith [eq R])
  have hx (W : Wall d) (hg : W.Good α)
      (h1 : ∀ i,tracePt e v α l W i ∈ P) (h2 : ∀ i,tracePt e v α h W i ∈ P) :
      encode e v (Z W) (fun i => (u-α*Z W)*b i) ∈ P := by
    refine trace_weighted hp hg (fun i => trace_along hp hl hh i (h1 i) (h2 i)) b hb' hs ?_
    have ht : Z W * D W = W.r-u*B W := div_mul_cancel₀ _ (hd' W hg).ne'
    change W.a * Z W + (u-α*Z W)*B W = W.r
    unfold D at ht;linarith
  obtain ⟨p,q,hp',hq',hs',he'⟩ : z ∈ segment ℝ (Z L) (Z R) := by
    rw [segment_eq_Icc (hzL.trans hzR)];exact ⟨hzL,hzR⟩
  have hm := hp (hx L hL ha hb) (hx R hR hc hd) hp' hq' hs'
  simp only [smul_eq_mul] at he'
  rw [← encode_comb,he'] at hm
  rw [he]
  convert hm using 2
  funext i
  linear_combination -u*b i*hs' + α*b i*he'
def Corner (α u : ℝ) (L R : Wall d) :=
  ∀ i, L.atH α u i ≤ R.atH α u i ∧
    0 ≤ u-α*L.atH α u i ∧ 0 ≤ u-α*R.atH α u i
set_option maxHeartbeats 5000000 in
lemma cell_eq [Nonempty (Far d)] {α l h : ℝ} {L R : Wall d}
    (e : E d) (v : Far d → E d) (hl : l ≤ h) (hL : L.Good α) (hR : R.Good α)
    (ha : Corner α l L R) (hb : Corner α h L R) :
    cell e v α l h L R = convexHull ℝ
      (Set.range (tracePt e v α l L) ∪ Set.range (tracePt e v α h L) ∪
      (Set.range (tracePt e v α l R) ∪ Set.range (tracePt e v α h R))) := by
  apply le_antisymm
  · apply cell_subset hL hR (convex_convexHull ..) <;> intro i <;> apply subset_convexHull ℝ _
    · exact Or.inl (Or.inl ⟨i,rfl⟩)
    · exact Or.inl (Or.inr ⟨i,rfl⟩)
    · exact Or.inr (Or.inl ⟨i,rfl⟩)
    · exact Or.inr (Or.inr ⟨i,rfl⟩)
  refine convexHull_min ?_ (cell_convex ..)
  rintro _ ((⟨i,rfl⟩|⟨i,rfl⟩)|(⟨i,rfl⟩|⟨i,rfl⟩))
  · exact trace_mem le_rfl hl hL hR i le_rfl (ha i).1 (ha i).2.1
  · exact trace_mem hl le_rfl hL hR i le_rfl (hb i).1 (hb i).2.1
  · exact trace_mem le_rfl hl hL hR i (ha i).1 le_rfl (ha i).2.2
  · exact trace_mem hl le_rfl hL hR i (hb i).1 le_rfl (hb i).2.2
end OrthoDev
end
section
namespace OrthoDev
variable {d : ℕ} [Nonempty (Far d)]
set_option maxHeartbeats 5000000 in
lemma split_wall {e : E d} {v : Far d → E d} (hv : Valid e v)
    {α l h : ℝ} {L M R : Wall d} (hl : l ≤ h)
    (hL : L.Good α) (hM : M.Good α) (hR : R.Good α)
    (ha : Corner α l L M) (hb : Corner α h L M)
    (hc : Corner α l M R) (hd : Corner α h M R)
    (h1 : HasFullDissection (cell e v α l h L M))
    (h2 : HasFullDissection (cell e v α l h M R)) : HasFullDissection (cell e v α l h L R) := by
  have hn : M.a ≠ 0 ∨ ∃ i,M.b i ≠ 0 := by
    by_contra! hh
    simpa [hh.1,hh.2] using hM (Classical.arbitrary _)
  refine full_pair ?_ (wall_disjoint hv M hn ?_ ?_) h1 h2
  · apply Set.Subset.antisymm
    · apply Set.union_subset
      · exact cell_subset hL hM (cell_convex ..)
          (fun i => trace_mem le_rfl hl hL hR i le_rfl ((ha i).1.trans (hc i).1) (ha i).2.1)
          (fun i => trace_mem hl le_rfl hL hR i le_rfl ((hb i).1.trans (hd i).1) (hb i).2.1)
          (fun i => trace_mem le_rfl hl hL hR i (ha i).1 (hc i).1 (ha i).2.2)
          (fun i => trace_mem hl le_rfl hL hR i (hb i).1 (hd i).1 (hb i).2.2)
      · exact cell_subset hM hR (cell_convex ..)
          (fun i => trace_mem le_rfl hl hL hR i (ha i).1 (hc i).1 (ha i).2.2)
          (fun i => trace_mem hl le_rfl hL hR i (hb i).1 (hd i).1 (hb i).2.2)
          (fun i => trace_mem le_rfl hl hL hR i ((ha i).1.trans (hc i).1) le_rfl (hc i).2.2)
          (fun i => trace_mem hl le_rfl hL hR i ((hb i).1.trans (hd i).1) le_rfl (hd i).2.2)
    · rintro x ⟨z,w,hx,hw,hz,hy,hL',hR'⟩
      rcases le_total (M.val z w) 0 with h'|h'
      · exact Or.inl ⟨z,w,hx,hw,hz,hy,hL',h'⟩
      · exact Or.inr ⟨z,w,hx,hw,hz,hy,h',hR'⟩
  · rintro x ⟨z,w,hx,_,_,_,_,hy⟩;exact ⟨z,w,hx,hy⟩
  · rintro x ⟨z,w,hx,_,_,_,hy,_⟩;exact ⟨z,w,hx,hy⟩
def constantW (p : ℝ) : Wall d := ⟨1,fun _ => 0,p⟩
def slopeW (α b c : ℝ) : Wall d := ⟨1-α*b,fun _ => -b,c⟩
set_option maxHeartbeats 5000000 in
lemma goodSlope (α b c : ℝ) : (slopeW (d := d) α b c).Good α := by
  intro i;dsimp [slopeW];linarith
set_option maxHeartbeats 5000000 in
lemma atSlope (α b c u : ℝ) (i : Far d) : (slopeW α b c).atH α u i = c+b*u := by
  rw [Wall.atH_iff (goodSlope α b c)];dsimp [slopeW];ring
set_option maxHeartbeats 5000000 in
lemma goodConst (α p : ℝ) : (constantW (d := d) p).Good α := by intro i;simp [constantW]
set_option maxHeartbeats 5000000 in
lemma atConst (α p u : ℝ) (i : Far d) : (constantW p).atH α u i = p := by
  simp [Wall.atH,constantW]
set_option maxHeartbeats 5000000 in
lemma sum_short {ι : Type} [Fintype ι] {P : Set (E d)} (hp : Convex ℝ P)
    {w : ι → ℝ} {z : ι → E d} (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i ≤ 1)
    (hz : ∀ i,z i ∈ P) (h0 : 0 ∈ P) : ∑ i,w i • z i ∈ P := by
  let a : Option ι → ℝ := fun i => i.elim (1-∑ i,w i) w
  let b : Option ι → E d := fun i => i.elim 0 z
  have ha : ∑ i,a i = 1 := by simp [a,Fintype.sum_option]
  have hm := hp.sum_mem (w := a) (z := b)
    (fun i _ => by cases i;exact sub_nonneg.mpr hs; exact hw _) ha
    (fun i _ => by cases i;exact h0;exact hz _)
  simpa [a,b,Fintype.sum_option] using hm
set_option maxHeartbeats 5000000 in
lemma full_cell (e : E d) (v : Far d → E d) {r α C : ℝ}
    (hr : 0 < r) (hα : α*r < 1) (hC : C ≤ 0) (hC' : C ≤ α*r)
    (h : HasFullDissection (cell e v α C 1 (constantW 0) ⟨1,fun _ => r,r⟩)) :
    OK (datumSimplex e v r) := by
  let W : Wall d := ⟨1,fun _ => r,r⟩
  let A := cell e v α C 1 (constantW 0) W
  have hA : A = convexHull ℝ (Set.range (datumSimplex e v r)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z,w,rfl,hw,_,_,h1,h2⟩
      have hz : 0 ≤ z := by simpa [Wall.val,constantW] using h1
      have ha : z/r+∑ i,w i ≤ 1 := by
        simp only [W,Wall.val,← Finset.sum_mul] at h2
        rw [← le_sub_iff_add_le,div_le_iff₀ hr];linarith
      let P := convexHull ℝ (Set.range (datumSimplex e v r))
      have hm i : datumSimplex e v r i ∈ P := subset_convexHull _ _ (Set.mem_range_self i)
      have h0 : 0 ∈ P := by simpa [datumSimplex] using hm 0
      have he : r • e ∈ P := by
        have hd := Classical.arbitrary (Far d)
        have hd' := hd.isLt
        simpa [datumSimplex] using hm ⟨1,by omega⟩
      have hv i : v i ∈ P := by simpa [datumSimplex,far] using hm (far i)
      let a : Option (Far d) → ℝ := fun i => i.elim (z/r) w
      let b : Option (Far d) → E d := fun i => i.elim (r • e) v
      have hle : ∑ i,a i ≤ 1 := by simpa [a,Fintype.sum_option]
      have hp := sum_short (convex_convexHull ℝ (Set.range (datumSimplex e v r)))
        (w := a) (z := b) (fun i => by cases i;exact div_nonneg hz hr.le;exact hw _)
        hle (fun i => by cases i;exact he;exact hv _) h0
      simpa [a,b,Fintype.sum_option,smul_smul,div_mul_cancel₀ _ hr.ne',encode] using hp
    · apply convexHull_min _ (cell_convex ..)
      rintro _ ⟨i,rfl⟩
      by_cases hi : i.val = 0
      · refine ⟨0,fun _ => 0,?_,by simp,?_,?_,?_,?_⟩ <;> simp [datumSimplex,hi,Wall.val,W,constantW,encode,hC,hr.le]
      by_cases hj : i.val = 1
      · refine ⟨r,fun _ => 0,?_,by simp,?_,?_,?_,?_⟩ <;> simp [datumSimplex,hi,hj,Wall.val,W,constantW,encode,hC',hα.le,hr.le]
      let k : Far d := ⟨i.val-2,by omega⟩
      refine ⟨0,fun l => if l = k then 1 else 0,?_,fun l => by dsimp;split <;> norm_num,?_,?_,?_,?_⟩ <;>
        simp [datumSimplex,hi,hj,Wall.val,W,constantW,encode,k,ite_mul,ite_smul] <;> linarith
  exact (rel_iff_full _).mpr (hA ▸ h : HasFullDissection (convexHull ℝ (Set.range (datumSimplex e v r))))
end OrthoDev
end
section
namespace OrthoDev
variable {d : ℕ}
def roof (a : ℝ) (b : Far d → ℝ) : Wall d := ⟨1,b,a⟩
set_option maxHeartbeats 5000000 in
lemma atRoof (α a u : ℝ) (b : Far d → ℝ) (i : Far d)
    (hg : (roof a b).Good α) :
    u-α*(roof a b).atH α u i = (u-α*a)/(1-α*b i) := by
  have hd : 0 < 1-α*b i := hg i
  unfold Wall.atH roof
  dsimp
  field_simp
  ring
set_option maxHeartbeats 5000000 in
lemma baseRoof (e : E d) (v : Far d → E d) (α a : ℝ) (b : Far d → ℝ)
    (hg : (roof a b).Good α) (i : Far d) :
    tracePt e v α (α*a) (roof a b) i = a • e := by
  have h : (roof a b).atH α (α*a) i = a := by
    rw [Wall.atH_iff hg];simp [roof]
  simp [tracePt,rayPt,h]
set_option maxHeartbeats 5000000 in
lemma trim_interval {α c z l h : ℝ} (hl : l ≤ z) (hh : z ≤ h) (hc : α*z ≤ c) :
    ∃ x y, l ≤ x ∧ y ≤ h ∧ x ≤ z ∧ z ≤ y ∧ (x = l ∧ α*x ≤ c ∨ α*x = c) ∧
      (y = h ∧ α*y ≤ c ∨ α*y = c) := by
  have aux (t : ℝ) : ∃ x, (t ≤ z → t ≤ x ∧ x ≤ z) ∧ (z ≤ t → z ≤ x ∧ x ≤ t) ∧
      (x = t ∧ α*x ≤ c ∨ α*x = c) := by
    by_cases ht : α*t ≤ c
    · exact ⟨t,fun h => ⟨le_rfl,h⟩,fun h => ⟨h,le_rfl⟩,Or.inl ⟨rfl,ht⟩⟩
    have hn : α ≠ 0 := by intro he;subst α;linarith
    refine ⟨c/α,?_,?_,Or.inr (mul_div_cancel₀ _ hn)⟩
    · intro h
      have h' : α < 0 := Classical.byContradiction fun H => ht ((mul_le_mul_of_nonneg_left h (le_of_not_gt H)).trans hc)
      exact ⟨(le_div_iff_of_neg h').mpr (by linarith),(div_le_iff_of_neg h').mpr (by linarith)⟩
    · intro h
      have h' : 0 < α := Classical.byContradiction fun H => ht ((mul_le_mul_of_nonpos_left h (le_of_not_gt H)).trans hc)
      exact ⟨(le_div_iff₀ h').mpr (by linarith),(div_le_iff₀ h').mpr (by linarith)⟩
  obtain ⟨x,hx,_,he⟩ := aux l
  obtain ⟨y,_,hy,he'⟩ := aux h
  exact ⟨x,y,(hx hl).1,(hy hh).2,(hx hl).2,(hy hh).1,he,he'⟩
noncomputable def topSet (e : E d) (v : Far d → E d) (α H a : ℝ) (b : Far d → ℝ) :=
  {a • e} ∪ Set.range (tracePt e v α H (roof a b))
set_option maxHeartbeats 5000000 in
lemma roof_cover [Nonempty (Far d)] {e : E d} {v : Far d → E d}
    {α C H A B : ℝ} {f g : Far d → ℝ}
    (hf : (roof A f).Good α) (hg : (roof B g).Good α)
    {P : Set (E d)} (hp : Convex ℝ P)
    (ha : topSet e v α H A f ⊆ P) (hb : topSet e v α H B g ⊆ P) :
    cell e v α C H (roof A f) (roof B g) ⊆ P := by
  rintro _ ⟨z,w,rfl,hw,_,hu,hz,hy⟩
  have hor (t) (hl : A-∑ i,w i*f i ≤ t) (hr : t ≤ B-∑ i,w i*g i) (ht : α*t = H-∑ i,w i) : encode e v t w ∈ P := by
    have ht' : α*t+∑ i,w i = H := by linarith
    have aux (a b : ℝ) (l r : Far d → ℝ) (hl : (roof a l).Good α)
        (hr : (roof b r).Good α) (hs : topSet e v α H a l ⊆ P)
        (hs' : topSet e v α H b r ⊆ P) (h1 : 0 ≤ (roof a l).val t w)
        (h2 : (roof b r).val t w ≤ 0) : encode e v t w ∈ P :=
      cell_subset (l := H) (h := H) hl hr hp (fun i => hs (Or.inr ⟨i,rfl⟩))
        (fun i => hs (Or.inr ⟨i,rfl⟩)) (fun i => hs' (Or.inr ⟨i,rfl⟩))
        (fun i => hs' (Or.inr ⟨i,rfl⟩)) ⟨t,w,rfl,hw,ht'.ge,ht'.le,h1,h2⟩
    exact aux A B f g hf hg ha hb (by simp [roof,Wall.val];linarith) (by simp [roof,Wall.val];linarith)
  have side (a : ℝ) (b : Far d → ℝ) (h : (roof a b).Good α)
      (hs : topSet e v α H a b ⊆ P) (t : ℝ) (ht : t = a-∑ i,w i*b i) (ht' : α*t ≤ H-∑ i,w i) :
      encode e v t w ∈ P := by
    have hbase (i) : tracePt e v α (α*a) (roof a b) i ∈ P := by
      rw [baseRoof _ _ _ _ _ h]; exact hs (Or.inl rfl)
    have htop (i) : tracePt e v α H (roof a b) i ∈ P := hs (Or.inr ⟨i,rfl⟩)
    have hlo : α*a ≤ α*t+∑ i,w i := by
      have hnonneg := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hw i) (h i).le
      simp only [roof,mul_sub,mul_one,mul_left_comm (w _) α,Finset.sum_sub_distrib,← Finset.mul_sum] at hnonneg
      rw [ht];linarith
    have hz' : (roof a b).val t w = 0 := by simp [Wall.val,roof,ht]
    exact cell_subset h h hp hbase htop hbase htop
      ⟨t,w,rfl,hw,hlo,by linarith,hz'.ge,hz'.le⟩
  simp only [roof,Wall.val,one_mul] at hz hy
  obtain ⟨x,y,hxx,hyy,hx,hy',h1,h2⟩ := trim_interval
    (show A-∑ i,w i*f i ≤ z by linarith) (show z ≤ B-∑ i,w i*g i by linarith)
    (show α*z ≤ H-∑ i,w i by linarith)
  have hxl : encode e v x w ∈ P := h1.elim (fun h => side A f hf ha x h.1 h.2) (hor x hxx (by linarith))
  have hyr : encode e v y w ∈ P := h2.elim (fun h => side B g hg hb y h.1 h.2) (hor y (by linarith) hyy)
  obtain ⟨p,q,hp',hq',hs,he⟩ : z ∈ segment ℝ x y := by
    rw [segment_eq_Icc (hx.trans hy')];exact ⟨hx,hy'⟩
  have hm := hp hxl hyr hp' hq' hs
  simp only [smul_eq_mul] at he
  rw [← encode_comb,he,show (fun i => p*w i+q*w i) = w by funext i;rw [← add_mul,hs,one_mul]] at hm
  exact hm
end OrthoDev
end
section
namespace OrthoDev
variable {d : ℕ}
def cap (e : E d) (v : Far d → E d) (α H A B : ℝ) (Z Y : Far d → ℝ) :=
  convexHull ℝ (({A • e} ∪ Set.range (fun i => rayPt e v α H (Z i) i)) ∪
    ({B • e} ∪ Set.range (fun i => rayPt e v α H (Y i) i)))
noncomputable def raf (α H A : ℝ) (Z : Far d → ℝ) (i : Far d) := (A-Z i)/(H-α*Z i)
set_option maxHeartbeats 5000000 in
lemma raf_good {α H A : ℝ} {Z : Far d → ℝ}
    (ha : α*A < H) (hz : ∀ i,α*Z i < H) : (roof A (raf α H A Z)).Good α := by
  intro i
  change 0 < 1-α*((A-Z i)/(H-α*Z i))
  rw [sub_pos,← mul_div_assoc,div_lt_iff₀ (sub_pos.mpr (hz i))];linarith
set_option maxHeartbeats 5000000 in
lemma raf_at {α H A : ℝ} {Z : Far d → ℝ}
    (ha : α*A < H) (hz : ∀ i,α*Z i < H) (i) :
    (roof A (raf α H A Z)).atH α H i = Z i := by
  rw [Wall.atH_iff (raf_good ha hz)]
  simp only [roof,raf,one_mul,mul_div_cancel₀ _ (sub_pos.mpr (hz i)).ne']
  ring
set_option maxHeartbeats 5000000 in
lemma cap_mem {e : E d} {v : Far d → E d} {α H C A B M : ℝ} {Z Y X : Far d → ℝ}
    (ha : C ≤ α*A) (hb : C ≤ α*B) (ha' : α*A < H) (hb' : α*B < H)
    (hz : ∀ i,α*Z i < H) (hy : ∀ i,α*Y i < H) (hm : A ≤ M) (hm' : M ≤ B)
    (hx : ∀ i,Z i ≤ X i) (hx' : ∀ i,X i ≤ Y i) (hx'' : ∀ i,α*X i < H) :
    ({M • e} ∪ Set.range (fun i => rayPt e v α H (X i) i)) ⊆
      cell e v α C H (roof A (raf α H A Z)) (roof B (raf α H B Y)) := by
  rintro x (he|⟨i,rfl⟩)
  · have h1 : C ≤ α*M := by
      rcases le_total 0 α with h|h
      · exact ha.trans (mul_le_mul_of_nonneg_left hm h)
      · exact hb.trans (mul_le_mul_of_nonpos_left hm' h)
    have h2 : α*M ≤ H := by
      rcases le_total 0 α with h|h
      · exact (mul_le_mul_of_nonneg_left hm' h).trans hb'.le
      · exact (mul_le_mul_of_nonpos_left hm h).trans ha'.le
    rw [Set.mem_singleton_iff] at he
    refine ⟨M,fun _ => 0,?_,by simp,?_,?_,?_,?_⟩ <;> simp [encode,Wall.val,roof,he,h1,h2,hm,hm']
  · have h := trace_mem (e := e) (v := v) (W := roof A (raf α H A X))
      (ha.trans ha'.le) le_rfl (raf_good ha' hz) (raf_good hb' hy) i
      (by rw [raf_at ha' hz,raf_at ha' hx''];exact hx i)
      (by rw [raf_at hb' hy,raf_at ha' hx''];exact hx' i)
      (by rw [raf_at ha' hx''];exact sub_nonneg.mpr (hx'' i).le)
    simpa only [tracePt,raf_at ha' hx''] using h
set_option maxHeartbeats 5000000 in
lemma cap_eq [Nonempty (Far d)] (e : E d) (v : Far d → E d) {α H C A B : ℝ} {Z Y : Far d → ℝ}
    (ha : C ≤ α*A) (hb : C ≤ α*B) (ha' : α*A < H) (hb' : α*B < H)
    (hz : ∀ i,α*Z i < H) (hy : ∀ i,α*Y i < H) (hab : A ≤ B) (hzy : ∀ i,Z i ≤ Y i) :
    cap e v α H A B Z Y =
      cell e v α C H (roof A (raf α H A Z)) (roof B (raf α H B Y)) := by
  apply Set.Subset.antisymm
  · exact convexHull_min (Set.union_subset
      (cap_mem ha hb ha' hb' hz hy le_rfl hab (fun _ => le_rfl) hzy hz)
      (cap_mem ha hb ha' hb' hz hy hab le_rfl hzy (fun _ => le_rfl) hy)) (cell_convex ..)
  · apply roof_cover (raf_good ha' hz) (raf_good hb' hy) (convex_convexHull ..)
    · rintro x (hx|⟨i,rfl⟩)
      · exact subset_convexHull _ _ (Or.inl (Or.inl hx))
      · exact subset_convexHull _ _ (Or.inl (Or.inr ⟨i,by rw [tracePt,raf_at ha' hz]⟩))
    · rintro x (hx|⟨i,rfl⟩)
      · exact subset_convexHull _ _ (Or.inr (Or.inl hx))
      · exact subset_convexHull _ _ (Or.inr (Or.inr ⟨i,by rw [tracePt,raf_at hb' hy]⟩))
set_option maxHeartbeats 5000000 in
lemma split_cap [Nonempty (Far d)] {e : E d} {v : Far d → E d} (hv : Valid e v)
    {α H A B M : ℝ} {Z Y X : Far d → ℝ}
    (ha : α*A < H) (hb : α*B < H) (hm : α*M < H)
    (hz : ∀ i,α*Z i < H) (hy : ∀ i,α*Y i < H) (hx : ∀ i,α*X i < H)
    (ham : A ≤ M) (hmb : M ≤ B) (hzx : ∀ i,Z i ≤ X i) (hxy : ∀ i,X i ≤ Y i)
    (h1 : HasFullDissection (cap e v α H A M Z X))
    (h2 : HasFullDissection (cap e v α H M B X Y)) :
    HasFullDissection (cap e v α H A B Z Y) := by
  let C := min (α*A) (min (α*M) (α*B))
  have hA : C ≤ α*A := min_le_left ..
  have hM : C ≤ α*M := (min_le_right ..).trans (min_le_left ..)
  have hB : C ≤ α*B := (min_le_right ..).trans (min_le_right ..)
  have e1 := cap_eq e v hA hM ha hm hz hx ham hzx
  have e2 := cap_eq e v hM hB hm hb hx hy hmb hxy
  have e3 := cap_eq e v hA hB ha hb hz hy (ham.trans hmb) (fun i => (hzx i).trans (hxy i))
  refine full_pair ?_ ?_ h1 h2
  · apply Set.Subset.antisymm
    · rw [e3]
      apply Set.union_subset <;> apply convexHull_min _ (cell_convex ..)
      · exact Set.union_subset
          (cap_mem hA hB ha hb hz hy le_rfl (ham.trans hmb) (fun _ => le_rfl)
            (fun i => (hzx i).trans (hxy i)) hz)
          (cap_mem hA hB ha hb hz hy ham hmb hzx hxy hx)
      · exact Set.union_subset (cap_mem hA hB ha hb hz hy ham hmb hzx hxy hx)
          (cap_mem hA hB ha hb hz hy (ham.trans hmb) le_rfl
            (fun i => (hzx i).trans (hxy i)) (fun _ => le_rfl) hy)
    · rw [e1,e2,e3]
      rintro x ⟨z,w,he,hw,hl,hh,hf,hg⟩
      rcases le_total ((roof M (raf α H M X)).val z w) 0 with h|h
      · exact Or.inl ⟨z,w,he,hw,hl,hh,hf,h⟩
      · exact Or.inr ⟨z,w,he,hw,hl,hh,h,hg⟩
  · rw [e1,e2]
    refine wall_disjoint hv (roof M (raf α H M X)) (Or.inl one_ne_zero) ?_ ?_
    · rintro _ ⟨z,w,rfl,_,_,_,_,h⟩;exact ⟨z,w,rfl,h⟩
    · rintro _ ⟨z,w,rfl,_,_,_,h,_⟩;exact ⟨z,w,rfl,h⟩
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
variable {d : ℕ}
set_option maxHeartbeats 5000000 in
lemma full_scale {r : ℝ} (hr : r ≠ 0) (P : Set (E d)) :
    HasFullDissection (convexHull ℝ ((fun x => r • x) '' P)) ↔
      HasFullDissection (convexHull ℝ P) := by
  let f := r • (LinearMap.id (R := ℝ) (M := E d))
  have h : (fun x => r • x) '' convexHull ℝ P = convexHull ℝ ((fun x => r • x) '' P) :=
    f.toAffineMap.image_convexHull P
  rw [← h,← rel_iff_full,← rel_iff_full,hasRelOrthoDissection_scale_iff hr]
set_option maxHeartbeats 5000000 in
lemma full_shift (c : E d) (P : Set (E d)) :
    HasFullDissection (convexHull ℝ ((fun x => x-c) '' P)) ↔
      HasFullDissection (convexHull ℝ P) := by
  simp only [sub_eq_add_neg]
  have h : (fun x => x + -c) '' convexHull ℝ P = convexHull ℝ ((fun x => x + -c) '' P) :=
    (AffineIsometryEquiv.vaddConst ℝ (-c)).toAffineEquiv.toAffineMap.image_convexHull _
  rw [← h,← rel_iff_full,← rel_iff_full,hasRelOrthoDissection_translate_iff]
set_option maxHeartbeats 5000000 in
lemma scale_cap {r : ℝ} (hr : 0 < r)
    (e : E d) (v : Far d → E d) (α H A B : ℝ) (Z Y : Far d → ℝ) :
    HasFullDissection (cap e v α (r*H) (r*A) (r*B) (fun i => r*Z i) (fun i => r*Y i)) ↔
    HasFullDissection (cap e v α H A B Z Y) := by
  unfold cap
  rw [← full_scale hr.ne' (({A • e} ∪ Set.range (fun i => rayPt e v α H (Z i) i)) ∪
    ({B • e} ∪ Set.range (fun i => rayPt e v α H (Y i) i)))]
  have ht t i : r • rayPt e v α H t i = rayPt e v α (r*H) (r*t) i := by
    simp only [rayPt,smul_add,smul_smul,mul_sub,mul_left_comm r α]
  simp only [Set.image_union,Set.image_singleton,← Set.range_comp,Function.comp_def,ht,smul_smul]
def swapAt (S : Finset (Far d)) (Z Y : Far d → ℝ) (i : Far d) :=
  if i ∈ S then Y i else Z i
set_option maxHeartbeats 5000000 in
lemma split_prism [Nonempty (Far d)] {e : E d} {v : Far d → E d} (hv : Valid e v)
    {α H A : ℝ} {Z Y : Far d → ℝ}
    (ha : α*A < H) (hz : ∀ i,α*Z i < H) (hy : ∀ i,α*Y i < H)
    (hzy : ∀ i,Z i < Y i)
    (hp : ∀ S : Finset (Far d),∀ i ∉ S,HasFullDissection (convexHull ℝ
      ({A • e} ∪ Set.range (fun l => rayPt e v α H (swapAt S Z Y l) l) ∪ {rayPt e v α H (Y i) i}))) :
    HasFullDissection (cap e v α H A A Z Y) := by
  have step (T : Finset (Far d)) (ht : T.Nonempty) :
      HasFullDissection (cap e v α H A A Z (swapAt T Z Y)) := by
    induction T using Finset.strongInductionOn
    · rename_i T recT
      obtain ⟨i,hi⟩ := ht
      let S := T.erase i
      have his : i ∉ S := Finset.notMem_erase i T
      have hsub : S ⊂ T := Finset.erase_ssubset hi
      have he : T = insert i S := (Finset.insert_erase hi).symm
      have hlast : HasFullDissection (cap e v α H A A (swapAt S Z Y) (swapAt T Z Y)) := by
        convert hp S i his using 2
        unfold cap
        congr 1
        ext x; simp only [Set.mem_union,Set.mem_singleton_iff,Set.mem_range]
        constructor
        · rintro (h|he')
          · exact Or.inl h
          rcases he' with h|⟨l,hl⟩
          · exact Or.inl (Or.inl h)
          by_cases hl' : l = i
          · exact Or.inr (by simpa [hl',swapAt,hi] using hl.symm)
          · exact Or.inl (Or.inr ⟨l,by simpa only [swapAt,he,Finset.mem_insert,hl',false_or] using hl⟩)
        · rintro (h|h)
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨i,by simpa [swapAt,hi] using h.symm⟩)
      rcases S.eq_empty_or_nonempty with hs|hs
      · simpa [show swapAt S Z Y = Z by funext l;simp [swapAt,hs]] using hlast
      have hh (X : Finset (Far d)) l : α*swapAt X Z Y l < H := by unfold swapAt;split;exact hy _;exact hz _
      refine split_cap hv ha ha ha hz (hh T) (hh S) le_rfl le_rfl ?_ ?_ (recT S hsub hs) hlast
      · intro l;unfold swapAt;split;exact (hzy l).le;exact le_rfl
      · intro l;unfold swapAt
        by_cases hl : l ∈ S
        · rw [if_pos hl,if_pos (hsub.1 hl)]
        · rw [if_neg hl];split;exact (hzy l).le;exact le_rfl
  simpa [show swapAt Finset.univ Z Y = Y by funext l;simp [swapAt]] using step Finset.univ Finset.univ_nonempty
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
structure Frame (d : ℕ) where
  hd : 3 ≤ d
  p : E d
  g : E d
  α : ℝ
  pn : p ≠ 0
  gn : g ≠ 0
  pg : ⟪p,g⟫ = 0
  w : ℕ → Far d → E d
  W : Far d → E d
  tw : ∀ i,Tendsto (fun j => w j i) atTop (𝓝 (W i))
  pw : ∀ᶠ j in atTop,∀ i,⟪p,w j i⟫ = 0
  gw : ∀ᶠ j in atTop,∀ i,⟪g,w j i⟫ = 0
  aff : AffineIndependent ℝ W
  f : ℕ → Far d → ℝ
  F : Far d → ℝ
  tf : ∀ i,Tendsto (fun j => f j i) atTop (𝓝 (F i))
  h : ℕ → ℝ
  th : Tendsto h atTop (𝓝 0)
  ph : ∀ j,0 < h j
  r : ℕ → ℝ
  tr : Tendsto r atTop (𝓝 0)
  pr : ∀ j,0 < r j
  trh : Tendsto (fun j => r j / h j) atTop (𝓝 0)
namespace Frame
variable {d : ℕ} (D : Frame d)
def e := D.g + D.α • D.p
def q (j : ℕ) (i : Far d) := D.w j i + D.f j i • D.g
def Q (i : Far d) := D.W i + D.F i • D.g
def v (j : ℕ) (i : Far d) := D.p + D.h j • D.q j i
set_option maxHeartbeats 5000000 in
lemma tq (i : Far d) : Tendsto (fun j => D.q j i) atTop (𝓝 (D.Q i)) :=
  (D.tw i).add ((D.tf i).smul_const D.g)
set_option maxHeartbeats 5000000 in
lemma pW (i : Far d) : ⟪D.p,D.W i⟫ = 0 :=
  tendsto_nhds_unique (tendsto_const_nhds.inner (D.tw i))
    (tendsto_const_nhds.congr' (D.pw.mono fun j h => (h i).symm))
set_option maxHeartbeats 5000000 in
lemma gW (i : Far d) : ⟪D.g,D.W i⟫ = 0 :=
  tendsto_nhds_unique (tendsto_const_nhds.inner (D.tw i))
    (tendsto_const_nhds.congr' (D.gw.mono fun j h => (h i).symm))
set_option maxHeartbeats 5000000 in
lemma pQ (i : Far d) : ⟪D.p,D.Q i⟫ = 0 := by
  rw [Q,inner_add_right,real_inner_smul_right,D.pg,D.pW,mul_zero,add_zero]
set_option maxHeartbeats 5000000 in
lemma cancelG {u : Far d → ℝ} {c : ℝ} (hu : ∑ i,u i = 0)
    (he : (∑ i,u i • D.W i) + c • D.g = 0) : (∀ i,u i = 0) ∧ c = 0 := by
  have h := congrArg (fun x => ⟪D.g,x⟫) he
  simp only [inner_add_right,inner_sum,real_inner_smul_right,D.gW,mul_zero,Finset.sum_const_zero,
    zero_add,inner_zero_right] at h
  have hc := (mul_eq_zero.mp h).resolve_right (inner_self_ne_zero.mpr D.gn)
  rw [hc,zero_smul,add_zero] at he
  refine ⟨(affineIndependent_iff_of_fintype ℝ _).mp D.aff u hu ?_,hc⟩
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hu (0 : E d)]
  simpa [Finset.weightedVSubOfPoint_apply] using he
set_option maxHeartbeats 5000000 in
lemma top_aff (i : Far d) (c : Far d → ℝ) (b t : ℝ) (ht : 0 < t) (hb : b ≠ c i) :
    AffineIndependent ℝ (fun k : Option (Far d) =>
      k.elim (b • D.g + t • D.Q i) (fun l => c l • D.g + t • D.Q l)) := by
  rw [affineIndependent_iff_of_fintype]
  intro a ha h
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ ha (0 : E d)] at h
  simp only [Finset.weightedVSubOfPoint_apply,vsub_eq_sub,sub_zero,Fintype.sum_option,
    Option.elim_none,Option.elim_some,smul_add,Finset.sum_add_distrib,smul_smul,← Finset.sum_smul] at h
  let u := fun l => a (some l) + if l=i then a none else 0
  have hs : ∑ l,u l = 0 := by simpa [u,Finset.sum_add_distrib,Fintype.sum_option,add_comm] using ha
  let x := a none*b + ∑ l,a (some l)*c l
  have he : (∑ l,(u l*t) • D.W l) + (x + ∑ l,(u l*t)*D.F l) • D.g = 0 := by
    have hq : (∑ l,(u l*t) • D.W l) + (∑ l,(u l*t)*D.F l) • D.g =
        ∑ l,(u l*t) • D.Q l := by simp [Q,smul_add,smul_smul,Finset.sum_add_distrib,Finset.sum_smul]
    rw [add_smul,add_comm (x • D.g),← add_assoc,hq]
    simp only [u,add_mul,ite_mul,zero_mul,add_smul,ite_smul,zero_smul,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    unfold x
    rw [add_smul]
    exact Eq.trans (by abel) h
  have hz := (D.cancelG (u := fun l => u l*t) (by rw [← Finset.sum_mul,hs,zero_mul]) he).1
  have h0 l : u l = 0 := (mul_eq_zero.mp (hz l)).resolve_right ht.ne'
  have hx := (D.cancelG (u := fun l => u l*t) (by rw [← Finset.sum_mul,hs,zero_mul]) he).2
  simp only [h0,zero_mul,Finset.sum_const_zero,add_zero] at hx
  have he' l : a (some l) = -(if l=i then a none else 0) := eq_neg_of_add_eq_zero_left (h0 l)
  have hnone : a none = 0 := by
    simp only [x,he',neg_mul,ite_mul,zero_mul,Finset.sum_neg_distrib,Finset.sum_ite_eq',Finset.mem_univ,
      ↓reduceIte] at hx
    exact (mul_eq_zero.mp (show a none * (b-c i) = 0 by linarith)).resolve_right (sub_ne_zero.mpr hb)
  intro k;cases k <;> simp [he',hnone]
end Frame
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev.Frame
variable {d : ℕ} (D : Frame d)
def refPt (H A : ℝ) := A • D.e + (H-D.α*A) • D.p
set_option maxHeartbeats 5000000 in
lemma ray_lim (H A : ℝ) (i : Far d) (z : ℕ → ℝ) (c : ℝ)
    (hz : Tendsto (fun j => (z j-A)/D.h j) atTop (𝓝 c)) :
    Tendsto (fun j => (D.h j)⁻¹ • (rayPt D.e (D.v j) D.α H (z j) i - D.refPt H A)) atTop
      (𝓝 (c • D.g + (H-D.α*A) • D.Q i)) := by
  have ht : Tendsto z atTop (𝓝 A) := by
    simpa [div_mul_cancel₀ _ (D.ph _).ne'] using ((hz.mul D.th).add_const A)
  refine ((hz.smul_const D.g).add (((ht.const_mul D.α).const_sub H).smul (D.tq i))).congr fun j => ?_
  simp only [rayPt,v,refPt,e]
  rw [show z j • (D.g + D.α • D.p) + (H-D.α*z j) • (D.p + D.h j • D.q j i) -
      (A • (D.g + D.α • D.p) + (H-D.α*A) • D.p) =
      (z j-A) • D.g + D.h j • ((H-D.α*z j) • D.q j i) by module,
    smul_add,inv_smul_smul₀ (D.ph j).ne',smul_smul,div_eq_inv_mul]
set_option maxHeartbeats 5000000 in
lemma pyramid_piece [Fact ORTHO_R3.H1] (ih : ∀ k < d,Hyp k) {H A : ℝ} (hH : D.α*A < H)
    {Z : ℕ → Far d → ℝ} {y : ℕ → ℝ} {c : Far d → ℝ} {b : ℝ} {i : Far d}
    (hz : ∀ l,Tendsto (fun j => (Z j l-A)/D.h j) atTop (𝓝 (c l)))
    (hy : Tendsto (fun j => (y j-A)/D.h j) atTop (𝓝 b)) (hb : b ≠ c i) :
    ∀ᶠ j in atTop,HasFullDissection (convexHull ℝ
      ({A • D.e} ∪ Set.range (fun l => rayPt D.e (D.v j) D.α H (Z j l) l) ∪
        {rayPt D.e (D.v j) D.α H (y j) i})) := by
  have hd := D.hd
  let t := H-D.α*A
  have ht : 0 < t := sub_pos.mpr hH
  let f : Idx (d-1) ≃ Option (Far d) := Fintype.equivOfCardEq (by simp [Idx,Far])
  let p (j : ℕ) (k : Option (Far d)) :=
    k.elim (rayPt D.e (D.v j) D.α H (y j) i) (fun l => rayPt D.e (D.v j) D.α H (Z j l) l)
  let u (k : Option (Far d)) := k.elim (b • D.g + t • D.Q i) (fun l => c l • D.g + t • D.Q l)
  let X := D.refPt H A
  let V := A • D.e-X
  have hv : V = -(t • D.p) := by simp [V,X,refPt,t]
  have hp (k : Option (Far d)) :
      Tendsto (fun j => (D.h j)⁻¹ • (p j k-X)) atTop (𝓝 (u k)) := by
    cases k with
    | none => exact D.ray_lim H A i y b hy
    | some l => exact D.ray_lim H A l (fun j => Z j l) (c l) (hz l)
  have ho (k : Option (Far d)) : ⟪V,u k⟫ = 0 := by
    cases k <;> simp [hv,u,inner_neg_left,real_inner_smul_left,inner_add_right,
      real_inner_smul_right,D.pg,D.pQ]
  have hh := cluster_ok (d := d) (k := 1) (m := d-1) (by omega) (ih 1 (by omega))
    (ih _ (by omega)) D.h D.ph D.th (fun j k => p j (f k)-X) (fun _ _ => V)
    (u ∘ f) (fun _ => V) (fun k => hp (f k)) (fun _ => tendsto_const_nhds)
    ((D.top_aff i c b t ht hb).comp_embedding f.toEmbedding)
    (linearIndependent_unique_iff.mpr (by simpa [hv] using smul_ne_zero ht.ne' D.pn))
    (fun _ k => by simp [inner_sub_right,ho])
  filter_upwards [hh] with j hj
  apply (full_shift X _).mp
  apply (rel_iff_full _).mp
  have hr : Set.range (fun k => p j (f k)-X) =
      Set.range (fun k => p j k-X) := f.surjective.range_comp (fun k => p j k-X)
  rw [hr] at hj
  convert hj using 2
  ext x
  simp only [Set.image_union,Set.image_singleton,← Set.range_comp,Function.comp_def,Set.mem_union,
    Set.mem_singleton_iff,Set.mem_range,Option.exists, p,Option.elim_none,Option.elim_some,V,
    exists_const]
  grind
set_option maxHeartbeats 5000000 in
lemma pyramid [Fact ORTHO_R3.H1] [Nonempty (Far d)] (ih : ∀ k < d,Hyp k) (hv : ∀ᶠ j in atTop,Valid D.e (D.v j))
    {H A : ℝ} (hH : D.α*A < H) {Z Y : ℕ → Far d → ℝ} {c b : Far d → ℝ}
    (hz : ∀ l,Tendsto (fun j => (Z j l-A)/D.h j) atTop (𝓝 (c l)))
    (hy : ∀ l,Tendsto (fun j => (Y j l-A)/D.h j) atTop (𝓝 (b l)))
    (hb : ∀ i,c i < b i) :
    ∀ᶠ j in atTop,HasFullDissection (cap D.e (D.v j) D.α H A A (Z j) (Y j)) := by
  have good : ∀ᶠ j in atTop,∀ i, D.α*Z j i < H ∧ D.α*Y j i < H ∧ Z j i < Y j i := by
    rw [Filter.eventually_all]
    intro i
    have tz : Tendsto (fun j => Z j i) atTop (𝓝 A) := by
      simpa [div_mul_cancel₀ _ (D.ph _).ne'] using (((hz i).mul D.th).add_const A)
    have ty : Tendsto (fun j => Y j i) atTop (𝓝 A) := by
      simpa [div_mul_cancel₀ _ (D.ph _).ne'] using (((hy i).mul D.th).add_const A)
    filter_upwards [(tz.const_mul D.α).eventually (Iio_mem_nhds hH),
      (ty.const_mul D.α).eventually (Iio_mem_nhds hH),((hy i).sub (hz i)).eventually
      (Ioi_mem_nhds (sub_pos.mpr (hb i)))] with j hj hj' h
    exact ⟨hj,hj',by linarith [(div_lt_div_iff_of_pos_right (D.ph j)).mp (sub_pos.mp h)]⟩
  have hall : ∀ᶠ j in atTop,∀ S : Finset (Far d),∀ i ∉ S,HasFullDissection (convexHull ℝ
      ({A • D.e} ∪ Set.range (fun l => rayPt D.e (D.v j) D.α H (swapAt S (Z j) (Y j) l) l) ∪
        {rayPt D.e (D.v j) D.α H (Y j i) i})) := by
    rw [Filter.eventually_all]
    intro S
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i ∈ S
    · simp [hi]
    refine (D.pyramid_piece ih hH (Z := fun j => swapAt S (Z j) (Y j)) (c := swapAt S c b)
      (i := i) (y := fun j => Y j i) ?_ (hy i) ?_).mono fun j hj _ => hj
    · intro l;by_cases h : l ∈ S
      · simpa [swapAt,h] using hy l
      · simpa [swapAt,h] using hz l
    · simpa [swapAt,hi] using (hb i).ne'
  filter_upwards [hv,good,hall] with j hj hg hh
  exact split_prism hj hH (fun i => (hg i).1) (fun i => (hg i).2.1) (fun i => (hg i).2.2) hh
end OrthoDev.Frame
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
variable {d : ℕ}
def grid (x : Fin 3 → Far d → E d) :=
  convexHull ℝ (Set.range (fun a : Fin 3 × Far d => x a.1 a.2))
set_option maxHeartbeats 5000000 in
lemma grid_eq (x y z : Far d → E d) :
    grid ![x,y,z] = convexHull ℝ (Set.range x ∪ (Set.range y ∪ Set.range z)) := by
  unfold grid; congr 1;ext u
  simp only [Set.mem_union,Set.mem_range,Prod.exists,Fin.exists_fin_succ]
  simp
set_option maxHeartbeats 5000000 in
lemma grid_solid {m : ℕ} (hd : d = m+2)
    (x : Fin 3 → E d) (y : Fin 3 → E d) (w : Far d → E d)
    (L : Fin 3 → ℝ) (hL : ∀ i,0 ≤ L i) :
    grid (fun i l => x i + y i + L i • w l) =
      cayleySolid (k := 2) (m := d-2) x (fun i => w ⟨i.val,by omega⟩) y L := by
  subst d
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_cayleySolid _ _ _ _ hL)
    rintro _ ⟨a,rfl⟩
    exact cayleyPt_mem_cayleySolid _ _ _ _ a
  · intro u hu
    obtain ⟨γ,hγ⟩ := lem_stairs_cover _ _ _ _ hL hu
    refine convexHull_mono ?_ hγ
    rintro _ ⟨i,rfl⟩
    exact ⟨γ.pt i,rfl⟩
set_option maxHeartbeats 5000000 in
lemma grid_thin [Fact ORTHO_R3.H1] (hd : 3 ≤ d) (ih : ∀ k < d,Hyp k)
    (s : ℕ → ℝ) (hs : ∀ j,0 < s j) (ht : Tendsto s atTop (𝓝 0))
    (x : ℕ → Fin 3 → E d) (X : Fin 3 → E d) (w : ℕ → Far d → E d) (W : Far d → E d)
    (l : ℕ → Fin 3 → ℝ) (L : Fin 3 → ℝ)
    (hl : 0 < L 0) (hl' : ∀ i,0 ≤ L i)
    (tl : ∀ i,Tendsto (fun j => l j i) atTop (𝓝 (L i)))
    (hlp : ∀ᶠ j in atTop,∀ i,0 ≤ l j i ∧ (0 < l j i ↔ 0 < L i))
    (tx : ∀ i,Tendsto (fun j => x j i) atTop (𝓝 (X i)))
    (tw : ∀ i,Tendsto (fun j => w j i) atTop (𝓝 (W i)))
    (hx : AffineIndependent ℝ X) (hw : AffineIndependent ℝ W)
    (ho : ∀ᶠ j in atTop,∀ i r,⟪x j i,w j r⟫ = 0) :
    ∀ᶠ j in atTop,HasFullDissection (grid (fun i r => x j i + (s j*l j i) • w j r)) := by
  obtain ⟨m,rfl⟩ : ∃ m,d=m+2 := ⟨d-2,by omega⟩
  have hh := thin_full (d := m+2) (k := 2) (m := m) (by omega)
    (ih _ (by omega)) (ih _ (by omega)) s hs ht x X w W l L hl hl' tl hlp
    (fun _ _ => 0) tx tw (fun _ => tendsto_const_nhds) hx hw (tends_aff tx hx)
    (tends_aff (k := m) tw hw) (ho.mono fun j hj i k r =>
      by rw [inner_sub_left,hj,hj,sub_zero]) (by simp)
  filter_upwards [hh,hlp] with j hj hj'
  have he := grid_solid (d := m+2) (m := m) rfl (x j) (fun _ => 0) (w j)
    (fun i => s j*l j i) (fun i => mul_nonneg (hs j).le (hj' i).1)
  rw [Nat.add_comm 2 m] at hj
  simp only [add_zero] at he
  rw [he]
  exact (rel_iff_full _).mp hj
namespace Frame
variable (D : Frame d)
def point (u z : ℝ) := u • D.p + z • D.g
set_option maxHeartbeats 5000000 in
lemma point_aff (u z : Fin 3 → ℝ) (hi : ∀ a : Fin 3 → ℝ, ∑ i,a i = 0 →
    ∑ i,a i * u i = 0 → ∑ i,a i * z i = 0 → ∀ i,a i = 0) :
    AffineIndependent ℝ (fun i => D.point (u i) (z i)) := by
  rw [affineIndependent_iff_of_fintype]
  intro a ha he
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ ha (0 : E d)] at he
  simp only [point,Finset.weightedVSubOfPoint_apply,vsub_eq_sub,sub_zero,smul_add,
    Finset.sum_add_distrib,smul_smul,← Finset.sum_smul] at he
  have h := congrArg (fun x => ⟪D.p,x⟫) he
  simp only [inner_add_right,real_inner_smul_right,D.pg,mul_zero,add_zero,inner_zero_right] at h
  have hu := (mul_eq_zero.mp h).resolve_right (inner_self_ne_zero.mpr D.pn)
  rw [hu,zero_smul,zero_add] at he
  exact hi a ha hu ((smul_eq_zero.mp he).resolve_right D.gn)
noncomputable def den (j : ℕ) (i : Far d) := 1-D.α*(D.h j*D.f j i)
noncomputable def fib (j : ℕ) (i : Far d) := (D.den j i)⁻¹ • D.w j i
set_option maxHeartbeats 5000000 in
lemma tden (i : Far d) : Tendsto (fun j => D.den j i) atTop (𝓝 1) := by
  simpa [den] using (((D.th.mul (D.tf i)).const_mul D.α).const_sub 1)
set_option maxHeartbeats 5000000 in
lemma tfib (i : Far d) : Tendsto (fun j => D.fib j i) atTop (𝓝 (D.W i)) := by
  simpa [fib] using ((D.tden i).inv₀ one_ne_zero).smul (D.tw i)
set_option maxHeartbeats 5000000 in
lemma grid_mid [Fact ORTHO_R3.H1] (ih : ∀ k < d,Hyp k) (u : Fin 3 → ℝ) (z : ℕ → Fin 3 → ℝ) (Z : Fin 3 → ℝ)
    (tz : ∀ i,Tendsto (fun j => z j i) atTop (𝓝 (Z i)))
    (hl : 0 < u 0-D.α*Z 0) (hl' : ∀ i,0 ≤ u i-D.α*Z i)
    (hlp : ∀ᶠ j in atTop,∀ i,0 ≤ u i-D.α*z j i ∧ (0 < u i-D.α*z j i ↔ 0 < u i-D.α*Z i))
    (hi : ∀ a : Fin 3 → ℝ, ∑ i,a i = 0 →
      ∑ i,a i * u i = 0 → ∑ i,a i * Z i = 0 → ∀ i,a i = 0) :
    ∀ᶠ j in atTop,HasFullDissection (grid (fun i r => D.point (u i) (z j i) +
        (D.h j*(u i-D.α*z j i)) • D.fib j r)) := by
  refine grid_thin D.hd ih D.h D.ph D.th _ _ _ _ _ _ hl hl'
    (fun i => ((tz i).const_mul D.α).const_sub _) hlp ?_ D.tfib (D.point_aff u Z hi) D.aff ?_
  · intro i;exact tendsto_const_nhds.add ((tz i).smul_const D.g)
  filter_upwards [D.pw,D.gw] with j hj hk i r
  simp [point,fib,inner_add_left,real_inner_smul_left,real_inner_smul_right,hj,hk]
end Frame
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev.Frame
variable {d : ℕ} (D : Frame d)
noncomputable def back (H t : ℝ) (j : ℕ) (i : Far d) :=
  t - D.h j * D.f j i * ((H-D.α*t)/D.den j i)
set_option maxHeartbeats 5000000 in
lemma back_pt (H t : ℝ) (j : ℕ) (i : Far d) (hne : D.den j i ≠ 0) :
    rayPt D.e (D.v j) D.α H (D.back H t j i) i =
      D.point H t + (D.h j * (H-D.α*t)) • D.fib j i := by
  have he : H-D.α*D.back H t j i = (H-D.α*t)/D.den j i := by
    unfold back
    field_simp
    unfold den
    ring
  unfold rayPt
  rw [he]
  unfold e v q point fib back
  have hx : (H-D.α*t)/D.den j i * D.den j i = H-D.α*t := div_mul_cancel₀ _ hne
  have hy : (H-D.α*t)/D.den j i = H-D.α*t+D.α*(D.h j*D.f j i)*((H-D.α*t)/D.den j i) := by
    conv_lhs at hx => rhs;unfold den
    linarith
  simp only [smul_add,smul_smul,sub_smul]
  rw [show D.h j * (H - D.α * t) * (D.den j i)⁻¹ = D.h j * ((H-D.α*t)/D.den j i) by ring]
  generalize (H-D.α*t)/D.den j i = b at hy ⊢
  rw [show b • D.p = (H-D.α*t+D.α*(D.h j*D.f j i)*b) • D.p by rw [← hy]]
  module
set_option maxHeartbeats 5000000 in
lemma back_lim (H A K : ℝ) (i : Far d) :
    Tendsto (fun j => (D.back H (A+D.h j*K) j i - A)/D.h j) atTop
      (𝓝 (K-D.F i*(H-D.α*A))) := by
  have ha : Tendsto (fun j => A+D.h j*K) atTop (𝓝 A) := by simpa using (D.th.mul_const K).const_add A
  have ht := ((D.tf i).mul (((ha.const_mul D.α).const_sub H).div (D.tden i) one_ne_zero)).const_sub K
  simp only [div_one] at ht
  refine ht.congr fun j => ?_
  simp only [back,Pi.div_apply]
  field_simp [(D.ph j).ne']
  <;> ring
set_option maxHeartbeats 5000000 in
lemma mid_grids [Fact ORTHO_R3.H1] [Nonempty (Far d)] (ih : ∀ k < d,Hyp k)
    {H : ℝ} (hh : 0 < H) (ha : D.α < H) {a b : ℕ → ℝ}
    (ta : Tendsto a atTop (𝓝 0)) (tb : Tendsto b atTop (𝓝 1)) :
    ∀ᶠ j in atTop,
      HasFullDissection (cap D.e (D.v j) D.α H 0 0
        (D.back H (a j) j) (D.back H (b j) j)) ∧
      HasFullDissection (cap D.e (D.v j) D.α H 0 1
        (D.back H (b j) j) (D.back H (b j) j)) := by
  have h0 := sub_pos.mpr ha
  have hz : ∀ᶠ j in atTop,0 < H-D.α*a j ∧ 0 < H-D.α*b j := by
    have h := (ta.const_mul D.α).eventually (Iio_mem_nhds (show D.α*0 < H by simpa))
    have h' := (tb.const_mul D.α).eventually (Iio_mem_nhds (show D.α*1 < H by simpa))
    exact (h.and h').mono fun _ hj => ⟨sub_pos.mpr hj.1,sub_pos.mpr hj.2⟩
  have g1 := D.grid_mid ih ![H,H,0] (fun j => ![a j,b j,0]) ![0,1,0]
    (by intro i;fin_cases i;exact ta;exact tb;exact tendsto_const_nhds) (by simpa)
    (by intro i;fin_cases i <;> simp [hh.le,ha.le])
    (by filter_upwards [hz] with j hj i;fin_cases i <;>
          simp [hj.1,hj.2,hj.1.le,hj.2.le,hh,ha])
    (by
      intro c hs hu he
      simp [Fin.sum_univ_succ] at hs hu he
      rw [he,zero_mul,add_zero] at hu
      have h := (mul_eq_zero.mp hu).resolve_right hh.ne'
      intro i;fin_cases i <;> simp <;> linarith)
  have g2 := D.grid_mid ih ![H,0,D.α] (fun j => ![b j,0,1]) ![1,0,1]
    (by intro i;fin_cases i;exact tb;exact tendsto_const_nhds;exact tendsto_const_nhds) (by simpa)
    (by intro i;fin_cases i <;> simp [ha.le])
    (by filter_upwards [hz] with j hj i;fin_cases i <;> simp [hj.2,hj.2.le,ha])
    (by
      intro c hs hu he
      simp [Fin.sum_univ_succ] at hs hu he
      have h : c 0 * (H - D.α) = 0 := by linear_combination hu - D.α*he
      have h' := (mul_eq_zero.mp h).resolve_right h0.ne'
      intro i;fin_cases i <;> simp <;> linarith)
  have hn : ∀ᶠ j in atTop,∀ i,D.den j i ≠ 0 :=
    eventually_all.mpr fun i => ((D.tden i).eventually (Ioi_mem_nhds zero_lt_one)).mono fun j h =>
      (show 0 < D.den j i from h).ne'
  filter_upwards [g1,g2,hn] with j h1 h2 hj
  let X t := fun i => rayPt D.e (D.v j) D.α H (D.back H t j i) i
  have hz0 i : D.point 0 0 + (D.h j * (0-D.α*0)) • D.fib j i = 0 := by simp [point]
  have hz1 i : D.point D.α 1 + (D.h j * (D.α-D.α*1)) • D.fib j i = D.e := by simp [point,e,add_comm]
  have he1 : HasFullDissection (grid ![X (a j),X (b j),fun _ => 0]) := by
    convert h1 using 2
    funext k i;fin_cases k
    · exact D.back_pt H (a j) j i (hj i)
    · exact D.back_pt H (b j) j i (hj i)
    · exact (hz0 i).symm
  have he2 : HasFullDissection (grid ![X (b j),fun _ => 0,fun _ => D.e]) := by
    convert h2 using 2
    funext k i;fin_cases k
    · exact D.back_pt H (b j) j i (hj i)
    · exact (hz0 i).symm
    · exact (hz1 i).symm
  rw [grid_eq] at he1 he2
  simp only [Set.range_const] at he1 he2
  constructor
  unfold cap
  · convert he1 using 2
    simp only [X,zero_smul];exact Set.ext fun _ => by simp only [Set.mem_union];tauto
  · have he : ({(0:ℝ) • D.e} ∪ Set.range (X (b j))) ∪ ({(1:ℝ) • D.e} ∪ Set.range (X (b j))) =
        Set.range (X (b j)) ∪ ({0} ∪ {D.e}) := by
      ext; simp only [zero_smul,one_smul,Set.mem_union];tauto
    rw [← he] at he2
    exact he2
end OrthoDev.Frame
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev.Frame
variable {d : ℕ} (D : Frame d)
set_option maxHeartbeats 5000000 in
lemma cap_ready [Fact ORTHO_R3.H1] (ih : ∀ k < d,Hyp k) (hv : ∀ᶠ j in atTop,Valid D.e (D.v j))
    {H : ℝ} (hh : 0 < H) (ha : D.α < H) :
    ∀ᶠ j in atTop, HasFullDissection (cap D.e (D.v j) D.α H 0 1 (fun _ => 0)
      (fun _ => (1-D.r j*H)/(1-D.α*D.r j))) := by
  have hd := D.hd
  letI : Nonempty (Far d) := ⟨⟨0,by omega⟩⟩
  let K := (∑ i,(|D.F i*H|+|D.F i*(H-D.α)|)) + 1
  have hk (i) : 0 < K-D.F i*(H-D.α*0) ∧ -K-D.F i*(H-D.α*1) < 0 := by
    have ht := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => |D.F i*H|+|D.F i*(H-D.α)|)
      (fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    unfold K
    constructor <;> linarith [abs_nonneg (D.F i*H),abs_nonneg (D.F i*(H-D.α)),
      le_abs_self (D.F i*H),neg_le_abs (D.F i*(H-D.α))]
  let a j := 0+D.h j*K
  let b j := 1+D.h j*(-K)
  let X j := D.back H (a j) j
  let Y j := D.back H (b j) j
  let t j := (1-D.r j*H)/(1-D.α*D.r j)
  have ht : Tendsto (fun j => (t j-1)/D.h j) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => 1-D.α*D.r j) atTop (𝓝 1) := by
      simpa using (D.tr.const_mul D.α).const_sub 1
    have he := (D.trh.mul_const (D.α-H)).div h1 one_ne_zero
    simp only [zero_mul,zero_div] at he
    apply he.congr'
    filter_upwards [h1.eventually (Ioi_mem_nhds zero_lt_one)] with j hj
    change 0 < 1-D.α*D.r j at hj
    simp only [Pi.div_apply,t]
    rw [div_sub_one hj.ne'];ring
  have hx (i) : Tendsto (fun j => (X j i-0)/D.h j) atTop (𝓝 (K-D.F i*(H-D.α*0))) :=
    D.back_lim H 0 K i
  have hy (i) : Tendsto (fun j => (Y j i-1)/D.h j) atTop (𝓝 (-K-D.F i*(H-D.α*1))) :=
    D.back_lim H 1 (-K) i
  have hh0 : D.α*0 < H := by simpa
  have hh1 : D.α*1 < H := by simpa
  have h1 := D.pyramid ih hv hh0 (Z := fun _ _ => 0) (Y := X) (c := fun _ => 0)
    (by intro; simp) hx (fun i => (hk i).1)
  have h2 := D.pyramid ih hv hh1 (Z := Y) (Y := fun j _ => t j) (b := fun _ => 0)
    hy (fun _ => ht) (fun i => (hk i).2)
  have ta : Tendsto a atTop (𝓝 0) := by simpa [a] using D.th.mul_const K
  have tb : Tendsto b atTop (𝓝 1) := by simpa [b] using (D.th.mul_const (-K)).const_add 1
  have hm := D.mid_grids ih hh ha ta tb
  have ev : ∀ᶠ j in atTop,∀ i,D.α*X j i < H ∧ D.α*Y j i < H ∧ D.α*t j < H ∧
      0 < X j i ∧ X j i < Y j i ∧ Y j i < t j := by
    rw [eventually_all]
    intro i
    have tx : Tendsto (fun j => X j i) atTop (𝓝 0) := by
      simpa [div_mul_cancel₀ _ (D.ph _).ne'] using (hx i).mul D.th
    have ty : Tendsto (fun j => Y j i) atTop (𝓝 1) := by
      simpa [div_mul_cancel₀ _ (D.ph _).ne'] using (((hy i).mul D.th).add_const 1)
    have tt : Tendsto t atTop (𝓝 1) := by
      simpa [div_mul_cancel₀ _ (D.ph _).ne'] using ((ht.mul D.th).add_const 1)
    filter_upwards [(tx.const_mul D.α).eventually (Iio_mem_nhds hh0),
      (ty.const_mul D.α).eventually (Iio_mem_nhds hh1),(tt.const_mul D.α).eventually (Iio_mem_nhds hh1),
      (hx i).eventually (Ioi_mem_nhds (hk i).1),
      (ty.sub tx).eventually (Ioi_mem_nhds (show (0:ℝ) < 1-0 by norm_num)),
      (ht.sub (hy i)).eventually (Ioi_mem_nhds (sub_pos.mpr (hk i).2))] with j h₁ h₂ h₃ h₄ h₅ h₆
    refine ⟨h₁,h₂,h₃,?_,sub_pos.mp h₅,?_⟩
    · linarith [(div_pos_iff_of_pos_right (D.ph j)).mp h₄]
    · linarith [(div_lt_div_iff_of_pos_right (D.ph j)).mp (sub_pos.mp h₆)]
  filter_upwards [hv,h1,h2,hm,ev] with j hj hj1 hj2 hjm he
  have x := fun i => (he i).1
  have y := fun i => (he i).2.1
  have z := fun i => (he i).2.2.1
  have hx0 := fun i => (he i).2.2.2.1.le
  have hxy := fun i => (he i).2.2.2.2.1.le
  have hyz := fun i => (he i).2.2.2.2.2.le
  have hm' := split_cap hj hh0 hh1 hh0 x y y le_rfl zero_le_one hxy (fun i => le_rfl) hjm.1 hjm.2
  have ht' := split_cap hj hh0 hh1 hh1 x (Y := fun _ => t j) z y zero_le_one le_rfl hxy hyz hm' hj2
  exact split_cap hj hh0 hh1 hh0 (fun _ => hh0) z x le_rfl zero_le_one hx0
    (fun i => (hxy i).trans (hyz i)) hj1 ht'
set_option maxHeartbeats 5000000 in
lemma first_cell [Fact ORTHO_R3.H1] (ih : ∀ k < d,Hyp k) (hv : ∀ᶠ j in atTop,Valid D.e (D.v j))
    {H : ℝ} (hh : 0 < H) (ha : D.α < H) :
    ∀ᶠ j in atTop,HasFullDissection (cell D.e (D.v j) D.α (min 0 (D.α*D.r j))
      (D.r j*H) (constantW 0) (roof (D.r j) (fun _ => D.r j))) := by
  have hd := D.hd
  letI : Nonempty (Far d) := ⟨⟨0,by omega⟩⟩
  filter_upwards [D.cap_ready ih hv hh ha,(D.tr.mul_const H).eventually
    (Iio_mem_nhds (show (0:ℝ)*H < 1 by simp))] with j hj hx
  change D.r j * H < 1 at hx
  let r := D.r j
  let z := r*((1-r*H)/(1-D.α*r))
  have hr : 0 < r := D.pr j
  have he : D.α*r < r*H := by nlinarith
  have h1 : 0 < 1-D.α*r := by unfold r at *;linarith
  have hz : 0 < z := mul_pos hr (div_pos (sub_pos.mpr hx) h1)
  have h0 : D.α*0 < r*H := by simpa using mul_pos hr hh
  have hzz : z*(1-D.α*r) = r*(1-r*H) := by unfold z;rw [mul_assoc,div_mul_cancel₀ _ h1.ne']
  have hz' : r*H-D.α*z = (r*H-D.α*r)/(1-D.α*r) := by rw [eq_div_iff h1.ne'];linear_combination -D.α*hzz
  have hz'' := sub_pos.mp (hz'.symm ▸ div_pos (sub_pos.mpr he) h1 : 0 < r*H-D.α*z)
  have hf : raf D.α (r*H) 0 (d := d) (fun _ => 0) = fun _ => 0 := by funext i;simp [raf]
  have hg : raf D.α (r*H) r (d := d) (fun _ => z) = fun _ => r := by
    funext i;unfold raf
    rw [div_eq_iff (sub_pos.mpr hz'').ne',hz']
    rw [← mul_div_assoc,eq_div_iff h1.ne'];linear_combination -hzz
  have heq := cap_eq D.e (D.v j) (C := min 0 (D.α*r))
    (by simpa using min_le_left (0:ℝ) (D.α*r) : min 0 (D.α*r) ≤ D.α*0)
    (min_le_right ..) h0 he (Z := fun _ => 0) (Y := fun _ => z)
    (fun _ => h0) (fun _ => hz'') hr.le (fun _ => hz.le)
  rw [hf,hg] at heq
  have h := (scale_cap hr D.e (D.v j) D.α H 0 1 (fun _ => 0) (fun _ => (1-r*H)/(1-D.α*r))).mpr hj
  simp only [mul_zero,mul_one] at h
  rw [heq] at h
  exact h
end OrthoDev.Frame
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
variable {d : ℕ}
def OnGrid (P : Fin 3 → Far d → E d) : Prop :=
  ∃ (x y : Fin 3 → E d) (w : Far d → E d) (l : Fin 3 → ℝ),
    (∀ i,0 < l i) ∧ AffineIndependent ℝ x ∧ AffineIndependent ℝ w ∧
    (∀ i i' k,⟪x i-x i',w k⟫ = 0) ∧ (∀ i i' k,⟪x i-x i',y k⟫ = 0) ∧
    (∀ i k,P i k = x i+y i+l i • w k)
def Walk (R : Idx d → Fin 3 × Far d) :=
  Function.Injective R ∧
  (∀ i j,(R i).1 < (R j).1 → (R i).2 ≤ (R j).2) ∧
  (∀ i : Fin 3,∃ k,(R k).1 = i) ∧
  ∀ P : Fin 3 → Far d → E d,OnGrid P → AffineIndependent ℝ (fun i => P (R i).1 (R i).2)
set_option maxHeartbeats 5000000 in
lemma bad_walk {P : Fin 3 → Far d → E d} (hd : 2 ≤ d) (hg : OnGrid P)
    (hf : ¬ HasFullDissection (grid P)) :
    ∃ R : Idx d → Fin 3 × Far d, Walk R ∧ ¬ OK (fun i => P (R i).1 (R i).2) := by
  obtain ⟨m,rfl⟩ : ∃ m,d=m+2 := ⟨d-2,by omega⟩
  obtain ⟨x,y,w,l,hl,hx,hw,hxw,hxy,he⟩ := hg
  let f : Idx (m+2) ≃ Idx (2+m) := finCongr (by omega)
  let J := {γ : LatticePath 2 m // γ.IsAdmissible l}
  letI : Fintype (LatticePath 2 m) := Fintype.ofInjective (fun γ => γ.pt)
    (fun γ₁ γ₂ h => by cases γ₁;cases γ₂;congr)
  classical
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let S := fun j : J => convexHull ℝ (Set.range (fun r => cayleyPt x w y l (j.val.pt r)))
  have hs := lem_stairs (m := m) (k := 2) x w y l hl hx hw hxw hxy
  have hall : ∃ j : J,¬ HasFullDissection (S j) := by
    by_contra! h
    apply hf
    apply hasFullDissection_of_union (fun i => S (e i)) _ _ (fun i => h (e i))
    · have heq : P = fun i k => x i+y i+l i • w k := funext fun i => funext (he i)
      rw [heq,grid_solid (m := m) rfl x y w l (fun i => (hl i).le)]
      exact (e.surjective.iUnion_comp S).trans hs.1
    · intro i j hij
      have top (t : J) : intrinsicInterior ℝ (S t) = interior (S t) := by
        apply intrinsicInterior_eq_interior_of_span_top
        unfold S
        rw [affineSpan_convexHull]
        exact (hs.2.1 t).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
          (by simp [E];omega)
      rw [← top,← top]
      exact hs.2.2 _ _ (e.injective.ne hij)
  obtain ⟨j,hj⟩ := hall
  let R : Idx (m+2) → Fin 3 × Far (m+2) := j.val.pt ∘ f
  refine ⟨R,⟨j.val.pt_injective.comp f.injective,fun _ _ h => j.val.snd_le_of_fst_lt h,?_,?_⟩,?_⟩
  · intro i
    obtain ⟨k,hk⟩ := j.val.exists_fst_eq i
    exact ⟨f.symm k,by simpa [R] using hk⟩
  · rintro P' ⟨u,v,z,b,hb,hu,hz,huv,huz,he'⟩
    simp_rw [he']
    exact (staircase_simplex_affineIndependent (k := 2) (m := m) u z v b hu hz huv huz j.val
      (j.val.isAdmissible_of_pos hb)).comp_embedding f.toEmbedding
  · intro hok
    simp_rw [he] at hok
    apply hj
    apply (rel_iff_full _).mp
    have hr : Set.range (fun i => x (R i).1 + y (R i).1 + l (R i).1 • w (R i).2) =
        Set.range (fun r => cayleyPt x w y l (j.val.pt r)) :=
      f.surjective.range_comp (fun r => cayleyPt x w y l (j.val.pt r))
    unfold OK at hok
    rwa [hr] at hok
set_option maxHeartbeats 5000000 in
lemma make_grid [Nonempty (Far d)] (P : Fin 3 → Far d → E d)
    (w : Far d → E d) (l : Fin 3 → ℝ) (hw : AffineIndependent ℝ w) (hl : ∀ i,0 < l i)
    (he : ∀ i k r,P i k-P i r = l i • (w k-w r))
    (a b : E d) (ha : ∀ i r,⟪a,w i-w r⟫ = 0) (hb : ∀ i r,⟪b,w i-w r⟫ = 0)
    (ha' : ∀ i,⟪a,P 0 i⟫ = ⟪a,P 2 i⟫)
    (ha'' : ∀ i,⟪a,P 0 i⟫ ≠ ⟪a,P 1 i⟫) (hb' : ∀ i,⟪b,P 0 i⟫ ≠ ⟪b,P 2 i⟫) :
    OnGrid P := by
  let K := Submodule.span ℝ ({a,b} : Set (E d))
  let i := Classical.arbitrary (Far d)
  let x j := K.starProjection (P j i)
  let y j := P j i-x j
  have hx (j) : x j ∈ K := K.starProjection_apply_mem _
  have h0 (t : E d) (ht : t ∈ K) (j) : ⟪t,x j⟫ = ⟪t,P j i⟫ := by
    symm
    rw [← sub_eq_zero,← inner_sub_right,real_inner_comm]
    exact K.starProjection_inner_eq_zero _ _ ht
  have ap : AffineIndependent ℝ x := by
    rw [affineIndependent_iff_of_fintype]
    intro c hc hz
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hc (0 : E d)] at hz
    simp only [Finset.weightedVSubOfPoint_apply,vsub_eq_sub,sub_zero] at hz
    have h1 (t) (ht : t ∈ K) : ∑ j,c j * ⟪t,P j i⟫ = 0 := by
      have h := congrArg (fun u => ⟪t,u⟫) hz
      simpa only [inner_sum,real_inner_smul_right,h0 t ht,inner_zero_right] using h
    have h2 := h1 a (Submodule.subset_span (by simp))
    have h3 := h1 b (Submodule.subset_span (by simp))
    simp [Fin.sum_univ_succ] at hc h2 h3
    rw [ha' i] at h2
    have heq := ha'' i
    rw [ha' i] at heq
    have he1 : c 1 = 0 := by
      apply (mul_eq_zero.mp (show c 1*(⟪a,P 2 i⟫-⟪a,P 1 i⟫) = 0 by
        linear_combination ⟪a,P 2 i⟫*hc - h2)).resolve_right (sub_ne_zero.mpr heq)
    rw [he1] at hc h3
    have he0 := (mul_eq_zero.mp (show c 0*(⟪b,P 0 i⟫-⟪b,P 2 i⟫) = 0 by
      linear_combination h3 - ⟪b,P 2 i⟫*hc)).resolve_right (sub_ne_zero.mpr (hb' i))
    intro j;fin_cases j <;> simp <;> linarith
  refine ⟨x,y,fun r => w r-w i,l,hl,ap,?_,?_,?_,?_⟩
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ _ i]
    simpa [vsub_eq_sub] using (affineIndependent_iff_linearIndependent_vsub ℝ w i).mp hw
  · intro j k r
    have h : ∀ t ∈ K,⟪t,w r-w i⟫ = 0 := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem x h =>
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
        rcases h with rfl|rfl;exact ha _ _;exact hb _ _
      | zero => simp
      | add _ _ _ _ h h' => rw [inner_add_left,h,h',add_zero]
      | smul c _ _ h => rw [real_inner_smul_left,h,mul_zero]
    exact h _ (K.sub_mem (hx _) (hx _))
  · intro j k r
    rw [real_inner_comm]
    exact K.starProjection_inner_eq_zero _ _ (K.sub_mem (hx _) (hx _))
  · intro j r
    rw [← he]
    unfold y;abel
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
variable {d : ℕ}
set_option maxHeartbeats 5000000 in
lemma flat_repeat [Fact ORTHO_R3.H1] (ih : ∀ k < d,Hyp k)
    {z u : Idx d → E d} {n : E d} (hn : n ≠ 0) (hp : Panel n z u)
    (hf : FlatBad z u) : ∃ i j,i ≠ j ∧ z i = z j := by
  have hz : ¬ AffineIndependent ℝ z := by
    intro ha
    have htop := ha.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E,Idx])
    have hmem : n ∈ vectorSpan ℝ (Set.range z) := by
      rw [← direction_affineSpan,htop,AffineSubspace.direction_top]; trivial
    have ho : ∀ t ∈ vectorSpan ℝ (Set.range z),⟪n,t⟫ = 0 := by
      intro t ht
      rw [vectorSpan_def] at ht
      induction ht using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨x,⟨i,rfl⟩,y,⟨j,rfl⟩,rfl⟩ := hx
        exact hp.1 i j
      | zero => simp
      | add _ _ _ _ h h' => rw [inner_add_right,h,h',add_zero]
      | smul c _ _ h => rw [real_inner_smul_right,h,mul_zero]
    exact hn (inner_self_eq_zero.mp (ho n hmem))
  rw [affineIndependent_iff_of_fintype] at hz
  push Not at hz
  obtain ⟨a,ha,hz,i,hi⟩ := hz
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ ha (0 : E d)] at hz
  simp only [Finset.weightedVSubOfPoint_apply,vsub_eq_sub,sub_zero] at hz
  let T := Finset.univ.filter fun i => a i ≠ 0
  have he i : a i ≠ 0 ↔ i ∈ T := by simp [T]
  have ht : T.card < 3 := by
    by_contra! h
    exact noFlat ih h (a := a) ⟨ha,hz,he⟩ hp hf
  have ht' := Finset.card_pos.mpr (show T.Nonempty from ⟨i,(he i).mp hi⟩)
  have hs : ∑ i ∈ T,a i = 0 := (Finset.sum_subset (Finset.subset_univ T)
    (fun j _ hj => not_ne_iff.mp (mt (he j).mp hj))).trans ha
  have hs' : ∑ i ∈ T,a i • z i = 0 := (Finset.sum_subset (Finset.subset_univ T)
    (fun j _ hj => by rw [not_ne_iff.mp (mt (he j).mp hj),zero_smul])).trans hz
  by_cases h1 : T.card = 1
  · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h1
    exact ((he j).mpr (by simp [hj]) (by simpa [hj] using hs)).elim
  obtain ⟨j,k,hjk,heq⟩ := Finset.card_eq_two.mp (show T.card=2 by omega)
  simp [heq,hjk] at hs hs'
  refine ⟨j,k,hjk,sub_eq_zero.mp ?_⟩
  have hne := (he j).mpr (by simp [heq])
  apply (smul_eq_zero.mp (show a j • (z j-z k) = 0 from ?_)).resolve_left hne
  rw [smul_sub,sub_eq_add_neg,← neg_smul,show -a j = a k by linarith,hs']
set_option maxHeartbeats 5000000 in
lemma degenerate_walk {R : Idx d → Fin 3 × Far d} (hr : Walk R)
    {z : Fin 3 → Far d → E d}
    (he : ∀ i j,z (R i).1 (R i).2 = z (R j).1 (R j).2 →
      ((R i).1 = 1 ↔ (R j).1 = 1) ∧ (R i).2 = (R j).2)
    (hp : ∃ i j,i ≠ j ∧ z (R i).1 (R i).2 = z (R j).1 (R j).2) :
    ∃ a b, (R a).1 = 0 ∧ (R b).1 = 2 ∧ (R a).2 = (R b).2 := by
  obtain ⟨i,j,hij,h⟩ := hp
  obtain ⟨h1,h2⟩ := he i j h
  have hn : (R i).1 ≠ (R j).1 := fun h' => hij (hr.1 (Prod.ext h' h2))
  by_cases h : (R i).1 = 0
  · exact ⟨i,j,h,by omega,h2⟩
  exact ⟨j,i,by omega,by omega,h2.symm⟩
set_option maxHeartbeats 5000000 in
lemma walk_panel [Nonempty (Far d)] {R : Idx d → Fin 3 × Far d} (hr : Walk R)
    {z u : Fin 3 → Far d → E d} {n p : E d} (hn : n ≠ 0)
    (w : Far d → E d) (l : Fin 3 → ℝ) (hw : AffineIndependent ℝ w) (hl : ∀ i,0 < l i)
    (he : ∀ i k r,z i k-z i r = l i • (w k-w r))
    (he' : ∀ i k r,⟪n,u i k-u i r⟫ = 0)
    (ha : ∀ i r,⟪p,w i-w r⟫ = 0) (hb : ∀ i r,⟪n,w i-w r⟫ = 0)
    (h0 : ∀ i,z 0 i = z 2 i) (h1 : ∀ i,⟪p,z 0 i⟫ ≠ ⟪p,z 1 i⟫)
    (h2 : ∀ i,⟪n,u 0 i⟫ ≠ ⟪n,u 2 i⟫)
    (ho : ∀ i k j r,⟪n,z i k-z j r⟫ = 0) :
    Panel n (fun i => z (R i).1 (R i).2) (fun i => u (R i).1 (R i).2) := by
  let c := ⟪p,n⟫/⟪n,n⟫
  let b := p-c • n
  have hbn : ⟪b,n⟫ = 0 := by
    rw [show b=p-c • n from rfl,inner_sub_left,real_inner_smul_left,
      show c * ⟪n,n⟫ = ⟪p,n⟫ from div_mul_cancel₀ _ (inner_self_ne_zero.mpr hn),sub_self]
  let P i k := z i k + ⟪n,u i k⟫ • n
  have heq i j k : ⟪b,P i k⟫ - ⟪b,P j k⟫ = ⟪p,z i k⟫ - ⟪p,z j k⟫ := by
    simp only [P,inner_add_right,real_inner_smul_right,hbn,mul_zero,add_zero]
    rw [← inner_sub_right,show b=p-c • n from rfl,inner_sub_left,real_inner_smul_left,
      ho,mul_zero,sub_zero,inner_sub_right]
  refine ⟨fun _ _ => ho ..,hr.2.2.2 P (make_grid P w l hw hl ?_ b n ?_ hb ?_ ?_ ?_)⟩
  · intro i k r
    have h := he' i k r
    rw [inner_sub_right] at h
    unfold P;rw [sub_eq_zero.mp h,add_sub_add_right_eq_sub,he]
  · intro i r;unfold b;rw [inner_sub_left,real_inner_smul_left,ha,hb,mul_zero,sub_zero]
  · intro i; rw [← sub_eq_zero,heq,h0,sub_self]
  · intro i;rw [← sub_ne_zero,heq];exact sub_ne_zero.mpr (h1 i)
  · intro i;unfold P;rw [h0,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact fun heq => h2 i (mul_right_cancel₀ (inner_self_ne_zero.mpr hn) (add_left_cancel heq))
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
variable {d : ℕ}
def badCone (S : Finset (Idx d)) : Set (ℝ × (Idx d → E d)) :=
  {x | 0 < x.1 ∧ ∃ v : Idx d → E d,AffineIndependent ℝ v ∧ ¬ OK v ∧
    x.2 = fun i => (if i ∈ S then x.1⁻¹ else (1:ℝ)) • v i}
set_option maxHeartbeats 5000000 in
lemma fails_closed (S : Finset (Idx d)) : IsClosed {z : Idx d → E d | Fails S z} := by
  have he : {z : Idx d → E d | Fails S z} =
      (fun z => ((0:ℝ),z)) ⁻¹' closure (badCone S) := by
    ext z
    constructor
    · rintro ⟨s,p,hs,ht,hp,ha,hb⟩
      let f j := (s j,fun i => (if i ∈ S then (s j)⁻¹ else 1) • p j i)
      have hf : Tendsto f atTop (𝓝 ((0:ℝ),z)) :=
        ht.prodMk_nhds (tendsto_pi_nhds.mpr hp)
      have hh : ∃ᶠ j in atTop,f j ∈ closure (badCone S) := by
        refine ((not_eventually.mp hb).and_eventually ha).mono fun j hj => ?_
        exact subset_closure ⟨hs j,p j,hj.2,hj.1,rfl⟩
      exact isClosed_closure.mem_of_frequently_of_tendsto hh hf
    · intro hx
      obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp (show ((0:ℝ),z) ∈ closure (badCone S) from hx)
      choose p ha hb he using fun j => (hf j).2
      refine ⟨fun j => (f j).1,p,fun j => (hf j).1,ht.fst_nhds,?_,Eventually.of_forall ha,?_⟩
      · intro i
        exact (tendsto_pi_nhds.mp ht.snd_nhds i).congr fun j => congrFun (he j) i
      · intro h;obtain ⟨j,hj⟩ := h.exists;exact hb j hj
  rw [he]
  exact isClosed_closure.preimage (by fun_prop)
set_option maxHeartbeats 5000000 in
lemma flat_limit {z u : Idx d → E d} (hf : FlatBad z u)
    {a b : Idx d} (he : z a = z b) {t w : ℝ} (ht : 0 < t) (hw : 0 < w) :
    Fails {a,b} (fun i => if i ∈ ({a,b} : Finset _) then w⁻¹ • (u i-u a) else t⁻¹ • (z i-z a)) := by
  let S : Finset (Idx d) := {a,b}
  obtain ⟨s,p,hs,hs',hp,ha,hb⟩ := hf
  let q j i := t⁻¹ • (p j i-p j a)
  let r j := t⁻¹*(w*s j)
  have hr j : 0 < r j := mul_pos (inv_pos.mpr ht) (mul_pos hw (hs j))
  refine ⟨r,q,hr,by simpa [r] using (hs'.const_mul w).const_mul t⁻¹,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ S
    · have hz : z i = z a := by
        simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with h|h <;> simp [h,he]
      have hh := ((hp i).sub (hp a)).const_smul w⁻¹
      change i ∈ ({a,b} : Finset _) at hi
      simp only [if_pos hi]
      refine hh.congr fun j => ?_
      simp only [q,r,hz,← smul_sub,sub_sub_sub_cancel_right,mul_inv_rev,inv_inv]
      rw [mul_smul,mul_smul,smul_inv_smul₀ ht.ne',smul_comm]
    · have hh := (taylor_zero (p := fun j => p j i) hs hs' (hp i)).sub
        (taylor_zero (p := fun j => p j a) hs hs' (hp a))
      change Tendsto (fun j => (if i ∈ S then (r j)⁻¹ else 1) • q j i) _ (𝓝 (if i ∈ S then _ else _))
      simpa [hi,q] using hh.const_smul t⁻¹
  · filter_upwards [ha] with j hj
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ a] at hj ⊢
    let f := fun i : {i : Idx d // i ≠ a} => p j i.val - p j a
    have hh : LinearIndependent ℝ (fun i => t⁻¹ • f i) :=
      hj.units_smul (fun _ => Units.mk0 t⁻¹ (inv_ne_zero ht.ne'))
    simpa [q,vsub_eq_sub,f] using hh
  · intro h;apply hb
    filter_upwards [h] with j hj
    apply (ok_sub (p j) (p j a)).mp
    apply (rel_iff_full _).mpr
    apply (full_scale (inv_ne_zero ht.ne') _).mp
    rw [← Set.range_comp]
    exact (rel_iff_full _).mp hj
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev.Frame
variable {d : ℕ} (D : Frame d)
set_option maxHeartbeats 5000000 in
lemma q_cancel {a : Far d → ℝ} {b : ℝ} (ha : ∑ i,a i = 0)
    (he : ∑ i,a i • D.Q i = b • D.g) : (∀ i,a i = 0) ∧ b = 0 := by
  have h : (∑ i,a i • D.W i) + ((∑ i,a i*D.F i)-b) • D.g = 0 := by
    simp only [Q,smul_add,smul_smul,Finset.sum_add_distrib,← Finset.sum_smul] at he
    rw [sub_smul,← add_sub_assoc,he,sub_self]
  obtain ⟨hh,h'⟩ := D.cancelG ha h
  exact ⟨hh,by simpa [hh] using h'⟩
set_option maxHeartbeats 5000000 in
lemma qaff : AffineIndependent ℝ D.Q := by
  rw [affineIndependent_iff_of_fintype]
  intro a ha he
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ ha (0 : E d)] at he
  exact (D.q_cancel (b := 0) ha (by simpa [Finset.weightedVSubOfPoint_apply] using he)).1
set_option maxHeartbeats 5000000 in
lemma normal_Q :
    ∃ n : E d,⟪n,D.p⟫ = 0 ∧ ⟪n,D.g⟫ ≠ 0 ∧ ∀ i r,⟪n,D.Q i-D.Q r⟫ = 0 := by
  let v := fun i => D.p + D.Q i
  have hh (a : Far d → ℝ) (b : ℝ) (h : ∑ i,a i • v i = b • D.g) :
      (∀ i,a i = 0) ∧ b = 0 := by
    have h' := congrArg (fun x => ⟪D.p,x⟫) h
    simp only [v,inner_sum,inner_add_right,real_inner_smul_right,D.pQ,D.pg,add_zero,
      mul_zero,← Finset.sum_mul] at h'
    have ha := (mul_eq_zero.mp h').resolve_right (inner_self_ne_zero.mpr D.pn)
    exact D.q_cancel ha (by simpa [v,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,ha] using h)
  have hv : Valid D.g v := by
    refine ⟨Fintype.linearIndependent_iff.mpr fun a h => (hh a 0 (by simpa using h)).1,?_⟩
    intro h
    rw [Submodule.mem_span_range_iff_exists_fun] at h
    obtain ⟨a,ha⟩ := h
    exact one_ne_zero (hh a 1 (by simpa using ha)).2
  obtain ⟨x,hn,hx⟩ := normal_valid hv
  have hne : ⟪x,D.g⟫ ≠ 0 := by
    intro he;apply hn.2;rw [he,zero_smul];exact Submodule.zero_mem _
  refine ⟨x-(⟪x,D.p⟫/⟪D.p,D.p⟫) • D.p,?_,?_,?_⟩
  · rw [inner_sub_left,real_inner_smul_left,div_mul_cancel₀ _ (inner_self_ne_zero.mpr D.pn),sub_self]
  · simpa [inner_sub_left,real_inner_smul_left,D.pg] using hne
  · intro i r
    have hi := hx i
    have hr := hx r
    simp only [v,inner_add_right] at hi hr
    simp only [inner_sub_left,real_inner_smul_left,inner_sub_right,D.pQ];linarith
def wing (R : Idx d → Fin 3 × Far d) (a b : Idx d)
    (w : Far d → E d) (G P : E d) (k : Idx d) :=
  if k = a then 0 else if k = b then G else
    if (R k).1 = 1 then P else w (R k).2 - w (R a).2
set_option maxHeartbeats 5000000 in
lemma no_wing [Fact ORTHO_R3.H1] [Nonempty (Far d)] (ih : ∀ k < d,Hyp k)
    {R : Idx d → Fin 3 × Far d} (hr : Walk R)
    {a b : Idx d} (ha : (R a).1 = 0) (hb : (R b).1 = 2) (he : (R a).2 = (R b).2)
    {c : ℝ} (hc : c ≠ 0) :
    ¬ Fails {a,b} (wing R a b D.Q D.g (c • D.p)) := by
  have hab : a ≠ b := by rintro rfl;omega
  let z (i : Fin 3) (k : Far d) := D.Q k + if i = 1 then c • D.p else 0
  let u (i : Fin 3) (_ : Far d) := if i = 2 then D.g else 0
  obtain ⟨n,hn,hng,hnq⟩ := D.normal_Q
  have hne : n ≠ 0 := by intro h;apply hng;rw [h,inner_zero_left]
  have hp : Panel n (fun k => z (R k).1 (R k).2) (fun k => u (R k).1 (R k).2) := by
    refine walk_panel hr hne D.Q (fun _ => 1) D.qaff (fun _ => one_pos) ?_ ?_ (p := D.p)
      (fun i r => by rw [inner_sub_right,D.pQ,D.pQ,sub_self]) hnq (by simp [z]) ?_ ?_ ?_
    · intro i k r;simp [z]
    · intro i k r;simp [u]
    · intro i
      simpa [z,inner_add_right,real_inner_smul_right,D.pQ] using
        (mul_ne_zero hc (inner_self_ne_zero.mpr D.pn)).symm
    · simpa [u] using (show ∀ _ : Far d,(0:ℝ) ≠ ⟪n,D.g⟫ from fun _ => hng.symm)
    · intro i k j r
      have h := hnq k r
      rw [inner_sub_right] at h
      simp only [z,inner_sub_right,inner_add_right,h]
      split_ifs <;> simp [real_inner_smul_right,hn,h]
  let S : Finset (Idx d) := {a,b}
  let B := Finset.univ.filter fun k => k ∉ S ∧ (R k).1 ≠ 1
  have hs : Shape S (wing R a b D.Q D.g (c • D.p)) := by
    have hpair := pair_shape hp hab (by simp [z,ha,hb,he])
    convert hpair using 2
    rename_i k
    by_cases hka : k = a
    · simp [wing,hka,u,ha]
    by_cases hkb : k = b
    · simp [wing,hkb,u,hb,hab.symm]
    by_cases hk : (R k).1 = 1
    · have he' : (R a).2 = (R k).2 := le_antisymm
        (hr.2.1 a k (by omega)) ((hr.2.1 k b (by omega)).trans_eq he.symm)
      simp [wing,hka,hkb,hk,z,ha,he']
    simp [wing,hka,hkb,hk,z,ha]
  obtain ⟨k,hk⟩ := hr.2.2.1 1
  have hkS : k ∉ S := by simp [S];constructor <;> rintro rfl <;> omega
  refine transverse ih S B _ (by simp [S,hab]) (fun i hi => (Finset.mem_filter.mp hi).2.1)
    ⟨k,hkS,by simp [B,hk]⟩ ?_ hs
  intro l hl hl' i
  have hli : (R l).1 = 1 := by by_contra h;exact hl' (by simp [B,hl,h])
  simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at hl
  have hw : wing R a b D.Q D.g (c • D.p) l = c • D.p := by simp [wing,hl,hli]
  rw [hw]
  by_cases hi : (R i).1 = 1
  · right
    exact ⟨by simp [S];constructor <;> rintro rfl <;> omega,by simp [B,hi]⟩
  left
  unfold wing
  split_ifs <;> simp_all only [real_inner_smul_left,inner_sub_right,D.pQ,D.pg,inner_zero_right,
    sub_self,mul_zero]
end OrthoDev.Frame
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev.Frame
variable {d : ℕ} (D : Frame d)
def G (j : ℕ) (i : Far d) := D.g - (D.α*D.h j) • D.q j i
set_option maxHeartbeats 5000000 in
lemma tG (i : Far d) : Tendsto (fun j => D.G j i) atTop (𝓝 D.g) := by
  simpa [G] using (tendsto_const_nhds (x := D.g)).sub ((D.th.const_mul D.α).smul (D.tq i))
set_option maxHeartbeats 5000000 in
lemma tv (i : Far d) : Tendsto (fun j => D.v j i) atTop (𝓝 D.p) := by
  simpa [v] using (tendsto_const_nhds (x := D.p)).add (D.th.smul (D.tq i))
def Guard (j : ℕ) : Prop :=
  ∀ R : Idx d → Fin 3 × Far d, ∀ a b,Walk R →
    (R a).1 = 0 → (R b).1 = 2 → (R a).2 = (R b).2 →
    ∀ c μ : ℝ,1/16 ≤ |c| → |c| ≤ 16 → 0 ≤ μ → μ ≤ 2*D.r j →
    ¬ Fails {a,b} (wing R a b (D.q j) (D.G j (R a).2)
        (c • (D.v j (R a).2 - μ • D.G j (R a).2)))
set_option maxHeartbeats 5000000 in
lemma guard [Fact ORTHO_R3.H1] (ih : ∀ k < d,Hyp k) : ∀ᶠ j in atTop,D.Guard j := by
  have hd := D.hd
  letI : Nonempty (Far d) := ⟨⟨0,by omega⟩⟩
  classical
  unfold Guard
  rw [eventually_all];intro R;rw [eventually_all];intro a;rw [eventually_all];intro b
  by_cases hhh : Walk R ∧ (R a).1 = 0 ∧ (R b).1 = 2 ∧ (R a).2 = (R b).2
  case neg => exact Eventually.of_forall fun _ hr ha hb he => (hhh ⟨hr,ha,hb,he⟩).elim
  obtain ⟨hr,ha,hb,he⟩ := hhh
  simp only [hr,ha,hb,← he,true_implies]
  by_contra h
  obtain ⟨τ,hτ,ht⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  push Not at ht
  choose c μ hc hc' hm hm' hf using ht
  have hcpt : IsCompact {x : ℝ | 1/16 ≤ |x| ∧ |x| ≤ 16} := by
    apply (isCompact_Icc (a := (-16:ℝ)) (b := 16)).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)
    · exact fun x hx => abs_le.mp hx.2
  obtain ⟨t,ht,σ,hσ,hs⟩ := hcpt.isSeqCompact (fun j => show c j ∈ _ from ⟨hc j,hc' j⟩)
  have hn : t ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/16) ht.1)
  have hμ : Tendsto μ atTop (𝓝 0) :=
    squeeze_zero hm hm' (by simpa using (D.tr.comp hτ).const_mul 2)
  let i := (R a).2
  let v j := wing R a b (D.q (τ j)) (D.G (τ j) i)
    (c j • (D.v (τ j) i - μ j • D.G (τ j) i))
  have hh := hτ.comp hσ.tendsto_atTop
  have hp := (hs.smul (((D.tv i).comp hh).sub
    ((hμ.comp hσ.tendsto_atTop).smul ((D.tG i).comp hh))))
  simp only [zero_smul,sub_zero] at hp
  have hx : Tendsto (v ∘ σ) atTop (𝓝 (wing R a b D.Q D.g (t • D.p))) := by
    rw [tendsto_pi_nhds]
    intro k
    simp only [v,wing,Function.comp_apply]
    split_ifs
    · exact tendsto_const_nhds
    · exact (D.tG i).comp hh
    · exact hp
    · exact ((D.tq (R k).2).comp hh).sub ((D.tq i).comp hh)
  exact D.no_wing ih hr ha hb he hn
    ((fails_closed {a,b}).mem_of_tendsto hx (Eventually.of_forall fun j => hf (σ j)))
end OrthoDev.Frame
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev.Frame
variable {d : ℕ} (D : Frame d)
structure Ready (j : ℕ) : Prop where
  val : Valid D.e (D.v j)
  gd : D.Guard j
  pq : ∀ i,⟪D.p,D.q j i⟫ = 0
  aq : AffineIndependent ℝ (D.q j)
set_option maxHeartbeats 5000000 in
lemma ready [Fact ORTHO_R3.H1] (ih : ∀ k < d,Hyp k) (hv : ∀ᶠ j in atTop,Valid D.e (D.v j)) :
    ∀ᶠ j in atTop,D.Ready j := by
  have ht : Tendsto D.q atTop (𝓝 D.Q) := tendsto_pi_nhds.mpr D.tq
  filter_upwards [hv,D.guard ih,D.pw,ht.eventually
    (isOpen_setOfPred_affineIndependent.mem_nhds D.qaff)] with j h1 h2 h3 h4
  exact ⟨h1,h2,fun i => by simp [q,inner_add_right,real_inner_smul_right,D.pg,h3],h4⟩
def pt (j : ℕ) (x z : ℝ) (i : Far d) := rayPt D.e (D.v j) D.α x z i
def mag (j : ℕ) (x z : ℝ) := D.h j * (x-D.α*z)
def atμ (j : ℕ) (x μ : ℝ) := D.pt j x ((1-x)*μ)
set_option maxHeartbeats 5000000 in
lemma pt_form (j) (x z) (i) :
    D.pt j x z i = x • D.p + z • D.g + D.mag j x z • D.q j i := by
  unfold pt rayPt v e mag;module
set_option maxHeartbeats 5000000 in
lemma pt_line (j) (x z) (i) : D.pt j x z i = x • D.v j i + z • D.G j i := by
  unfold pt rayPt v e G;module
set_option maxHeartbeats 5000000 in
lemma pt_diff (j) (x z) (i k) : D.pt j x z i - D.pt j x z k = D.mag j x z • (D.q j i-D.q j k) := by
  rw [pt_form,pt_form,add_sub_add_left_eq_sub,smul_sub]
set_option maxHeartbeats 5000000 in
lemma p_pt {j} (h : D.Ready j) (x z) (i) :
    ⟪D.p,D.pt j x z i⟫ = x*⟪D.p,D.p⟫ := by
  simp [pt_form,inner_add_right,real_inner_smul_right,h.pq,D.pg]
set_option maxHeartbeats 5000000 in
lemma n_pt {j} {n : E d} (hn : ∀ i,⟪n,D.v j i⟫ = 0) (x z) (i) :
    ⟪n,D.pt j x z i⟫ = z*⟪n,D.e⟫ := by
  simp [pt,rayPt,inner_add_right,real_inner_smul_right,hn]
set_option maxHeartbeats 5000000 in
lemma nG {j} {n : E d} (hn : ∀ i,⟪n,D.v j i⟫ = 0) (i) :
    ⟪n,D.G j i⟫ = ⟪n,D.e⟫ := by
  have h := D.n_pt hn 0 1 i
  simpa [pt_line] using h
set_option maxHeartbeats 5000000 in
lemma layer_normal {j} (h : D.Ready j) :
    ∃ n : E d, (∀ i,⟪n,D.v j i⟫ = 0) ∧ ⟪n,D.e⟫ ≠ 0 ∧
      ∀ i k,⟪n,D.q j i-D.q j k⟫ = 0 := by
  obtain ⟨n,hn,he⟩ := normal_valid h.val
  refine ⟨n,he,?_,?_⟩
  · intro hh;apply hn.2;rw [hh,zero_smul];exact Submodule.zero_mem _
  intro i k
  have h1 := sub_eq_zero.mpr ((he i).trans (he k).symm)
  rw [← inner_sub_right,v,v,add_sub_add_left_eq_sub,← smul_sub,real_inner_smul_right] at h1
  exact (mul_eq_zero.mp h1).resolve_left (D.ph j).ne'
set_option maxHeartbeats 5000000 in
lemma grid_layer [Nonempty (Far d)] {j} (h : D.Ready j) (X Z : Fin 3 → ℝ)
    (hx : X 0 = X 2) (hx' : X 0 ≠ X 1) (hz : Z 0 ≠ Z 2)
    (hm : ∀ k,0 < D.mag j (X k) (Z k)) :
    OnGrid (fun k => D.pt j (X k) (Z k)) := by
  obtain ⟨n,hn,hn',hnq⟩ := D.layer_normal h
  refine make_grid _ (D.q j) _ h.aq hm (fun i => D.pt_diff j _ _) D.p n
    (fun i r => by rw [inner_sub_right,h.pq,h.pq,sub_zero]) hnq ?_ ?_ ?_
  · intro i;rw [D.p_pt h,D.p_pt h,hx]
  · intro i;rw [D.p_pt h,D.p_pt h]
    exact fun e => hx' (mul_right_cancel₀ (inner_self_ne_zero.mpr D.pn) e)
  · intro i;rw [D.n_pt hn,D.n_pt hn];exact fun e => hz (mul_right_cancel₀ hn' e)
set_option maxHeartbeats 5000000 in
lemma layer_panel [Nonempty (Far d)] {j} (h : D.Ready j) {R : Idx d → Fin 3 × Far d}
    (hr : Walk R) (X U : Fin 3 → ℝ) (μ : ℝ)
    (hx : X 0 = X 2) (hx' : X 0 ≠ X 1) (hu : U 0 ≠ U 2)
    (hm : ∀ k,0 < D.mag j (X k) ((1-X k)*μ)) :
    ∃ n : E d,n ≠ 0 ∧ Panel n (fun i => D.atμ j (X (R i).1) μ (R i).2)
      (fun i => U (R i).1 • D.G j (R i).2) := by
  obtain ⟨a,ha,ha',haq⟩ := D.layer_normal h
  let b := μ*⟪a,D.e⟫/⟪D.p,D.p⟫
  let n := a + b • D.p
  have hG i : ⟪n,D.G j i⟫ = ⟪a,D.e⟫ := by
    rw [show n = a + b • D.p from rfl,inner_add_left,D.nG ha,real_inner_smul_left]
    simp [G,inner_sub_right,real_inner_smul_right,D.pg,h.pq]
  have hn : n ≠ 0 := by
    intro he;apply ha';rw [← hG (Classical.arbitrary _),he,inner_zero_left]
  have ho x i : ⟪n,D.atμ j x μ i⟫ = μ*⟪a,D.e⟫ := by
    unfold n atμ
    rw [inner_add_left,real_inner_smul_left,D.n_pt ha,D.p_pt h,mul_left_comm b,
      show b*⟪D.p,D.p⟫ = μ*⟪a,D.e⟫ from div_mul_cancel₀ _ (inner_self_ne_zero.mpr D.pn)]
    ring
  refine ⟨n,hn,walk_panel (z := fun k => D.atμ j (X k) μ)
    (u := fun k i => U k • D.G j i) hr hn (D.q j) _ h.aq hm (fun i => D.pt_diff j _ _)
    ?_ (p := D.p) (fun i r => by rw [inner_sub_right,h.pq,h.pq,sub_zero]) ?_ ?_ ?_ ?_ ?_⟩
  · intro i k r;rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,hG,hG,sub_self]
  · intro i r;unfold n;rw [inner_add_left,haq,real_inner_smul_left,inner_sub_right,h.pq,h.pq];ring
  · intro i;rw [hx]
  · intro i;unfold atμ;rw [D.p_pt h,D.p_pt h]
    exact fun e => hx' (mul_right_cancel₀ (inner_self_ne_zero.mpr D.pn) e)
  · intro i;rw [real_inner_smul_right,real_inner_smul_right,hG];exact fun e => hu (mul_right_cancel₀ ha' e)
  · intro i k l r;rw [inner_sub_right,ho,ho,sub_self]
end OrthoDev.Frame
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev.Frame
variable {d : ℕ} (D : Frame d)
set_option maxHeartbeats 5000000 in
lemma layer_repeat {j} (h : D.Ready j)
    {R : Idx d → Fin 3 × Far d} (hr : Walk R) (X : Fin 3 → ℝ) (μ : ℝ)
    (hx : X 0 = X 2) (hx' : X 0 ≠ X 1) (hm : ∀ k,0 < D.mag j (X k) ((1-X k)*μ))
    (hp : ∃ a b,a ≠ b ∧ D.atμ j (X (R a).1) μ (R a).2 = D.atμ j (X (R b).1) μ (R b).2) :
    ∃ a b,(R a).1 = 0 ∧ (R b).1 = 2 ∧ (R a).2 = (R b).2 := by
  apply degenerate_walk (z := fun i => D.atμ j (X i) μ) hr _ hp
  intro i k he
  have eq := congrArg (fun v => ⟪D.p,v⟫) he
  simp only [atμ,D.p_pt h] at eq
  have hh := mul_right_cancel₀ (inner_self_ne_zero.mpr D.pn) eq
  constructor
  · generalize (R i).1 = a,(R k).1 = b at hh ⊢
    fin_cases a <;> fin_cases b <;> simp_all
  · rw [hh] at he
    unfold atμ at he
    have hh' := sub_eq_zero.mpr he
    rw [pt_diff] at hh'
    exact h.aq.injective (sub_eq_zero.mp ((smul_eq_zero.mp hh').resolve_left (hm _).ne'))
set_option maxHeartbeats 5000000 in
lemma no_triangle [Fact ORTHO_R3.H1] [Nonempty (Far d)] (ih : ∀ k < d,Hyp k) {j} (h : D.Ready j)
    {R : Idx d → Fin 3 × Far d} (hr : Walk R) (X U : Fin 3 → ℝ) (μ : ℝ)
    (hx : X 0 = X 2) (hx' : X 0 ≠ X 1) (hu : U 0 < U 2)
    (hm : ∀ k,0 < D.mag j (X k) ((1-X k)*μ))
    (hμ : 0 ≤ μ) (hμ' : μ ≤ 2*D.r j)
    (hc : 1/16 ≤ |(X 1-X 0)/D.mag j (X 0) ((1-X 0)*μ)|)
    (hc' : |(X 1-X 0)/D.mag j (X 0) ((1-X 0)*μ)| ≤ 16) :
    ¬ FlatBad (fun i => D.atμ j (X (R i).1) μ (R i).2)
      (fun i => U (R i).1 • D.G j (R i).2) := by
  intro hf
  obtain ⟨n,hn,hp⟩ := D.layer_panel h hr X U μ hx hx' hu.ne hm
  obtain ⟨a,b,ha,hb,he⟩ := D.layer_repeat h hr X μ hx hx' hm (flat_repeat ih hn hp hf)
  let t := D.mag j (X 0) ((1-X 0)*μ)
  let c := (X 1-X 0)/t
  have ht : 0 < t := hm 0
  have hab : a ≠ b := by rintro rfl;omega
  have he' : D.atμ j (X (R a).1) μ (R a).2 = D.atμ j (X (R b).1) μ (R b).2 := by
    rw [ha,hb,hx,he]
  have hh := flat_limit hf he' ht (sub_pos.mpr hu)
  apply h.gd R a b hr ha hb he c μ hc hc' hμ hμ'
  convert hh using 2
  rename_i k
  by_cases hka : k = a
  · simp [wing,hka]
  by_cases hkb : k = b
  · simp only [wing,hkb,hab.symm,if_false,if_true,Finset.mem_insert,Finset.mem_singleton,
      or_true,ha,hb,he,← sub_smul,inv_smul_smul₀ (sub_pos.mpr hu).ne']
  have hnS : k ∉ ({a,b} : Finset _) := by simp [hka,hkb]
  simp only [wing,hka,hkb,hnS,if_false,ha]
  by_cases hk : (R k).1 = 1
  · have he'' : (R k).2 = (R a).2 := le_antisymm
      ((hr.2.1 k b (by omega)).trans_eq he.symm) (hr.2.1 a k (by omega))
    rw [if_pos hk,hk,he'']
    unfold atμ
    rw [pt_line,pt_line,show c = (X 1-X 0)/t by rfl,div_eq_inv_mul]
    module
  · have hk' : X (R k).1 = X 0 := by
      rcases (show (R k).1 = 0 ∨ (R k).1 = 2 by omega) with e|e <;> simp [e,hx]
    rw [if_neg hk,hk']
    unfold atμ
    rw [pt_diff,inv_smul_smul₀ ht.ne']
set_option maxHeartbeats 5000000 in
lemma triangle [Fact ORTHO_R3.H1] [Nonempty (Far d)] (ih : ∀ k < d,Hyp k) {j} (h : D.Ready j)
    (X U : Fin 3 → ℝ) (μ : ℝ)
    (hx : X 0 = X 2) (hx' : X 0 ≠ X 1) (hu : U 0 < U 2)
    (hm : ∀ k,0 < D.mag j (X k) ((1-X k)*μ))
    (hμ : 0 ≤ μ) (hμ' : μ ≤ 2*D.r j)
    (hc : 1/16 ≤ |(X 1-X 0)/D.mag j (X 0) ((1-X 0)*μ)|)
    (hc' : |(X 1-X 0)/D.mag j (X 0) ((1-X 0)*μ)| ≤ 16) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),HasFullDissection (grid (fun k => D.pt j (X k) ((1-X k)*μ+s*U k))) := by
  let Z (s : ℝ) k := (1-X k)*μ+s*U k
  let P s k := D.pt j (X k) (Z s k)
  have hg : ∀ᶠ s in 𝓝[>] (0:ℝ),OnGrid (P s) := by
    have hev : ∀ᶠ s in 𝓝[>] (0:ℝ),∀ k,0 < D.mag j (X k) (Z s k) := by
      rw [eventually_all]
      intro k
      have ht : Continuous (fun s => D.mag j (X k) (Z s k)) := by unfold Z mag;fun_prop
      exact ht.continuousWithinAt.preimage_mem_nhdsWithin
        (Ioi_mem_nhds (by simpa [Z] using hm k))
    have hs : ∀ᶠ s in 𝓝[>] (0:ℝ),0 < s := self_mem_nhdsWithin
    filter_upwards [hs,hev] with s hs hg
    apply D.grid_layer h X (Z s) hx hx' _ hg
    unfold Z;rw [hx];exact (add_lt_add_right (mul_lt_mul_of_pos_left hu hs) _).ne
  have hall : ∀ᶠ s in 𝓝[>] (0:ℝ),∀ R : Idx d → Fin 3 × Far d,
      Walk R → OK (fun i => P s (R i).1 (R i).2) := by
    classical
    rw [eventually_all]
    intro R
    by_cases hr : Walk R
    · simp only [hr,true_implies]
      by_contra hf
      obtain ⟨s,hs,ht,hf⟩ := bad_seq hf
      have ht' : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hs⟩
      apply D.no_triangle ih h hr X U μ hx hx' hu hm hμ hμ' hc hc'
      refine ⟨s,fun l i => P (s l) (R i).1 (R i).2,hs,ht,?_,
        (ht'.eventually hg).mono (fun l hl => hr.2.2.2 _ hl),?_⟩
      · intro i
        refine tendsto_const_nhds.congr fun l => ?_
        dsimp only [P,Z,atμ]
        rw [pt_line,pt_line,add_smul,← add_assoc,add_sub_cancel_left,mul_smul,
          inv_smul_smul₀ (hs l).ne']
      · intro h';obtain ⟨l,hl⟩ := h'.exists;exact hf l hl
    · simp [hr]
  filter_upwards [hg,hall] with s hgs hs
  by_contra hn
  have hd := D.hd
  obtain ⟨R,hr,hf⟩ := bad_walk (P := P s) (by omega) hgs hn
  exact hf (hs R hr)
end OrthoDev.Frame
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
set_option maxHeartbeats 5000000 in
lemma interval_patch {T : ℝ} (ht : 0 < T) (P : ℝ → ℝ → Prop)
    (hp : ∀ x,0 ≤ x → x ≤ T → ∀ᶠ s in 𝓝[>] (0:ℝ),P (x-s) x ∧ P x (x+s))
    (hcut : ∀ a b c,0 ≤ a → a < b → b < c → c ≤ T → P a b → P b c → P a c) : P 0 T := by
  let S := {x : ℝ | 0 ≤ x ∧ x ≤ T ∧ (x=0 ∨ P 0 x)}
  have h0 : 0 ∈ S := ⟨le_rfl,ht.le,Or.inl rfl⟩
  have hn : S.Nonempty := ⟨0,h0⟩
  have hb : BddAbove S := ⟨T,fun x hx => hx.2.1⟩
  let x := sSup S
  have ha : 0 ≤ x := le_csSup hb h0
  have hx : x ≤ T := csSup_le hn fun _ h => h.2.1
  obtain ⟨ε,hε,he⟩ := eps_iff.mpr (hp x ha hx)
  have hxx : x = 0 ∨ P 0 x := by
    obtain ⟨y,hy,hyx⟩ := exists_lt_of_lt_csSup hn (show x-ε < x by linarith)
    rcases (show y ≤ x from le_csSup hb hy).eq_or_lt with e|h
    · exact e ▸ hy.2.2
    have hh := (he (x-y) (sub_pos.mpr h) (by linarith)).1
    rw [sub_sub_cancel] at hh
    right
    rcases hy.1.eq_or_lt with e|hpos
    · rw [e];exact hh
    exact hcut 0 y x le_rfl hpos h hx (hy.2.2.resolve_left hpos.ne') hh
  have hxt : x = T := by
    by_contra h
    have hh := lt_of_le_of_ne hx h
    let y := min (T-x) (ε/2)
    have hy : 0 < y := lt_min (sub_pos.mpr hh) (half_pos hε)
    have hxy : x+y ≤ T := by linarith [show y ≤ T-x from min_le_left ..]
    have h' := (he y hy (by linarith [show y ≤ ε/2 from min_le_right ..])).2
    have hs : x+y ∈ S := by
      refine ⟨by linarith,hxy,Or.inr ?_⟩
      rcases ha.eq_or_lt with h1|h1
      · rw [h1];exact h'
      exact hcut 0 x _ le_rfl h1 (by linarith) hxy (hxx.resolve_left h1.ne') h'
    linarith [show x+y ≤ x from le_csSup hb hs]
  rw [hxt] at hxx
  exact hxx.resolve_left ht.ne'
def radial {d : ℕ} (α μ : ℝ) : Wall d := slopeW α (-μ) μ
set_option maxHeartbeats 5000000 in
lemma radial_at {d : ℕ} [Nonempty (Far d)] (α μ x : ℝ) (i : Far d) :
    (radial α μ).atH α x i = (1-x)*μ := by rw [radial,atSlope];ring
set_option maxHeartbeats 5000000 in
lemma radial_good {d : ℕ} [Nonempty (Far d)] (α μ : ℝ) : (radial (d := d) α μ).Good α :=
  goodSlope α (-μ) μ
namespace Frame
variable {d : ℕ} (D : Frame d) [Nonempty (Far d)]
def slab (j : ℕ) (x y a b : ℝ) :=
  cell D.e (D.v j) D.α x y (radial D.α a) (radial D.α b)
set_option maxHeartbeats 5000000 in
lemma slab_cut {j} (h : D.Ready j) {x y a b : ℝ} (hxy : x < y) (hy : y ≤ 1)
    (hab : a < b)
    (hx1 : 0 < x-D.α*((1-x)*a)) (hx2 : 0 < x-D.α*((1-x)*b))
    (hy1 : 0 < y-D.α*((1-y)*a)) (hy2 : 0 < y-D.α*((1-y)*b))
    (h1 : HasFullDissection (grid ![D.atμ j x a,D.atμ j y a,D.atμ j x b]))
    (h2 : y < 1 → HasFullDissection (grid ![D.atμ j y a,D.atμ j x b,D.atμ j y b])) :
    HasFullDissection (D.slab j x y a b) := by
  let u := ((1-y)*a-(1-x)*b)/(y-x)
  let M : Wall d := slopeW D.α u ((1-x)*b-u*x)
  let L : Wall d := radial D.α a
  let R : Wall d := radial D.α b
  have hL : L.Good D.α := radial_good _ _
  have hR : R.Good D.α := radial_good _ _
  have hM : M.Good D.α := goodSlope D.α _ _
  have he i : M.atH D.α x i = (1-x)*b := by unfold M;rw [atSlope];ring
  have he' i : M.atH D.α y i = (1-y)*a := by
    unfold M;rw [atSlope]
    have hu : u*(y-x) = (1-y)*a-(1-x)*b := div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')
    linarith
  have hx : x ≤ 1 := hxy.le.trans hy
  have hx' := mul_le_mul_of_nonneg_left hab.le (sub_nonneg.mpr hx)
  have hy' := mul_le_mul_of_nonneg_left hab.le (sub_nonneg.mpr hy)
  have hax : Corner D.α x L M := fun i => by
    rw [he];simp only [L,radial_at];exact ⟨hx',hx1.le,hx2.le⟩
  have hay : Corner D.α y L M := fun i => by
    rw [he'];simp only [L,radial_at];exact ⟨le_rfl,hy1.le,hy1.le⟩
  have hbx : Corner D.α x M R := fun i => by
    rw [he];simp only [R,radial_at];exact ⟨le_rfl,hx2.le,hx2.le⟩
  have hby : Corner D.α y M R := fun i => by
    rw [he'];simp only [R,radial_at];exact ⟨hy',hy1.le,hy2.le⟩
  have hxM : tracePt D.e (D.v j) D.α x M = D.atμ j x b := by funext i;rw [tracePt,he];rfl
  have hyM : tracePt D.e (D.v j) D.α y M = D.atμ j y a := by funext i;rw [tracePt,he'];rfl
  have ht t z : tracePt D.e (D.v j) D.α t (radial D.α z) = D.atμ j t z :=
    funext fun i => by rw [tracePt,radial_at];rfl
  rw [grid_eq] at h1
  by_cases heq : y = 1
  · have hxx : Corner D.α x L R := fun i => by
      simp only [L,R,radial_at];exact ⟨hx',hx1.le,hx2.le⟩
    have hyy : Corner D.α y L R := fun i => by
      simp only [L,R,radial_at];exact ⟨hy',hy1.le,hy2.le⟩
    have hyab : D.atμ j y b = D.atμ j y a := by simp [heq,atμ]
    unfold slab;rw [cell_eq _ _ hxy.le hL hR hxx hyy]
    simp only [L,R,ht,hyab]
    convert h1 using 2
    ext; simp only [Set.mem_union];tauto
  refine split_wall h.val hxy.le hL hM hR hax hay hbx hby ?_ ?_
  · rw [cell_eq _ _ hxy.le hL hM hax hay,hxM,hyM]
    simp only [L,ht]
    convert h1 using 2
    ext; simp only [Set.mem_union];tauto
  · have hh := h2 (hy.lt_of_ne heq)
    rw [grid_eq] at hh
    rw [cell_eq _ _ hxy.le hM hR hbx hby,hxM,hyM]
    simp only [R,ht]
    convert hh using 2
    ext; simp only [Set.mem_union];tauto
end Frame
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev.Frame
variable {d : ℕ} (D : Frame d) [Nonempty (Far d)]
def Wide (j : ℕ) (x y μ : ℝ) :=
  0 < x-D.α*((1-x)*μ) ∧ 1/16 ≤ |(y-x)/D.mag j x ((1-x)*μ)| ∧
    |(y-x)/D.mag j x ((1-x)*μ)| ≤ 16
set_option maxHeartbeats 5000000 in
lemma tri_piece [Fact ORTHO_R3.H1] (ih : ∀ k < d,Hyp k) {j} (h : D.Ready j)
    {x y μ : ℝ} (hx : x < 1) (hne : x ≠ y) (hμ : 0 ≤ μ) (hμ' : μ ≤ 2*D.r j)
    (hx' : D.Wide j x y μ) (hy' : D.Wide j y x μ) (a b : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), HasFullDissection (grid ![D.atμ j x (μ+s*a),
      D.atμ j y (μ+s*b), D.atμ j x (μ+s*(a+1))]) := by
  let X := ![x,y,x]
  let U := ![(1-x)*a,(1-y)*b,(1-x)*(a+1)]
  have hu : U 0 < U 2 := by simp [U];nlinarith
  have hm k : 0 < D.mag j (X k) ((1-X k)*μ) := by
    apply mul_pos (D.ph j)
    fin_cases k
    · exact hx'.1
    · exact hy'.1
    · exact hx'.1
  filter_upwards [D.triangle ih h X U μ rfl hne hu hm hμ hμ' hx'.2.1 hx'.2.2] with s hs
  convert hs using 2
  funext k
  fin_cases k <;> simp [X,U,atμ] <;> congr 1 <;> ring
set_option maxHeartbeats 5000000 in
lemma slab_local [Fact ORTHO_R3.H1] (ih : ∀ k < d,Hyp k) {j} (h : D.Ready j)
    {x y μ : ℝ} (hxy : x < y) (hy : y ≤ 1) (hμ : 0 ≤ μ) (hμ' : μ ≤ 2*D.r j)
    (hx' : D.Wide j x y μ) (hy' : D.Wide j y x μ) (a : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), HasFullDissection (D.slab j x y (μ+s*a) (μ+s*(a+1))) := by
  have ev (t : ℝ) (ht : 0 < t-D.α*((1-t)*μ)) (b : ℝ) :
      ∀ᶠ s in 𝓝[>] (0:ℝ),0 < t-D.α*((1-t)*(μ+s*b)) := by
    have hc : Continuous (fun s : ℝ => t-D.α*((1-t)*(μ+s*b))) := by fun_prop
    exact hc.continuousWithinAt.preimage_mem_nhdsWithin (Ioi_mem_nhds (by simpa using ht))
  have ev' : ∀ᶠ s in 𝓝[>] (0:ℝ), y < 1 → HasFullDissection (grid
      ![D.atμ j y (μ+s*a),D.atμ j x (μ+s*(a+1)), D.atμ j y (μ+s*(a+1))]) := by
    by_cases hy1 : y < 1
    · exact (D.tri_piece ih h hy1 hxy.ne' hμ hμ' hy' hx' a (a+1)).mono fun s hs _ => hs
    simp [hy1]
  have hp : ∀ᶠ s in 𝓝[>] (0:ℝ),0 < s := self_mem_nhdsWithin
  filter_upwards [D.tri_piece ih h (hxy.trans_le hy) hxy.ne hμ hμ' hx' hy' a a,ev',hp,
    ev x hx'.1 a,ev x hx'.1 (a+1),ev y hy'.1 a,ev y hy'.1 (a+1)] with s h1 h2 hs ha hb hc hd
  exact D.slab_cut h hxy hy (by linarith) ha hb hc hd h1 h2
set_option maxHeartbeats 5000000 in
lemma slab_all [Fact ORTHO_R3.H1] (ih : ∀ k < d,Hyp k) {j} (h : D.Ready j) {x y T : ℝ}
    (hxy : x < y) (hy : y ≤ 1) (ht : 0 < T) (ht' : T ≤ 2*D.r j)
    (hw : ∀ μ,0 ≤ μ → μ ≤ T → D.Wide j x y μ ∧ D.Wide j y x μ) :
    HasFullDissection (D.slab j x y 0 T) := by
  apply interval_patch ht (fun a b => HasFullDissection (D.slab j x y a b))
  · intro μ hμ hμ'
    obtain ⟨hx',hy'⟩ := hw μ hμ hμ'
    have hh := D.slab_local ih h hxy hy hμ (hμ'.trans ht') hx' hy'
    simpa [sub_eq_add_neg] using (hh (-1)).and (hh 0)
  intro a b c ha hab hbc hc h1 h2
  have corner {t u} (htu : t < u) (ht : 0 ≤ t) (hu : u ≤ T) :
      Corner (d := d) D.α x (radial D.α t) (radial D.α u) ∧
      Corner (d := d) D.α y (radial D.α t) (radial D.α u) := by
    have h₁ := hw t ht (htu.le.trans hu)
    have h₂ := hw u (ht.trans htu.le) hu
    constructor
    · intro i;rw [radial_at,radial_at]
      exact ⟨mul_le_mul_of_nonneg_left htu.le (sub_nonneg.mpr (hxy.le.trans hy)),h₁.1.1.le,h₂.1.1.le⟩
    · intro i;rw [radial_at,radial_at]
      exact ⟨mul_le_mul_of_nonneg_left htu.le (sub_nonneg.mpr hy),h₁.2.1.le,h₂.2.1.le⟩
  obtain ⟨h₁,h₂⟩ := corner hab ha (hbc.le.trans hc)
  obtain ⟨h₃,h₄⟩ := corner hbc (ha.trans hab.le) hc
  exact split_wall h.val hxy.le (radial_good _ _) (radial_good _ _) (radial_good _ _) h₁ h₂ h₃ h₄ h1 h2
set_option maxHeartbeats 5000000 in
lemma layer_width {j} (hj : D.h j ≤ 1) {x y μ : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1)
    (ht : |D.α| *μ ≤ x/2) (hμ : 0 ≤ μ)
    (h1 : D.h j*x ≤ y-x) (h2 : y-x ≤ 3*D.h j*x) :
    D.Wide j x y μ ∧ D.Wide j y x μ := by
  have hh := D.ph j
  have aux (a b : ℝ) (ha : x ≤ a) (hb : a ≤ y) (he : |b-a| = y-x) : D.Wide j a b μ := by
    have hα : |D.α*((1-a)*μ)| ≤ x/2 := by
      rw [abs_mul,abs_mul,abs_of_nonneg hμ,abs_of_nonneg (sub_nonneg.mpr (hb.trans hy))]
      exact le_trans (mul_le_mul_of_nonneg_left
        (by nlinarith : (1-a)*μ ≤ μ) (abs_nonneg _)) ht
    have han := abs_le.mp hα
    have hm : 0 < a-D.α*((1-a)*μ) := by linarith
    have hm' : 0 < D.mag j a ((1-a)*μ) := mul_pos hh hm
    unfold Wide
    rw [abs_div,he,abs_of_pos hm',le_div_iff₀ hm',div_le_iff₀ hm']
    have hy' : y ≤ 4*x := by nlinarith
    unfold mag
    exact ⟨hm,by nlinarith [mul_le_mul_of_nonneg_left (show a-D.α*((1-a)*μ) ≤ 5*x by linarith) hh.le],
      by nlinarith [mul_le_mul_of_nonneg_left (show x/2 ≤ a-D.α*((1-a)*μ) by linarith) hh.le]⟩
  exact ⟨aux x y le_rfl hxy.le (abs_of_pos (sub_pos.mpr hxy)),
    aux y x hxy.le le_rfl (by rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hxy)])⟩
end OrthoDev.Frame
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev.Frame
variable {d : ℕ} (D : Frame d)
set_option maxHeartbeats 5000000 in
lemma divide_levels {h L : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hl : 0 < L) (hl' : h*L ≤ 1-L)
    (P : ℝ → ℝ → Prop)
    (hc : ∀ x y,L ≤ x → x < y → y < 1 → P x y → P y 1 → P x 1)
    (hp : ∀ x y,L ≤ x → x < y → y ≤ 1 → h*x ≤ y-x → y-x ≤ 3*h*x → P x y) : P L 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((1-L)/(h*L))
  suffices step : ∀ n : ℕ,∀ x : ℝ,L ≤ x → h*x ≤ 1-x → 1-x ≤ n*(h*L) → P x 1 by
    exact step n L le_rfl hl' ((div_lt_iff₀ (mul_pos hh hl)).mp hn).le
  intro m
  induction m with
  | zero =>
    intro x hx hx' h
    norm_num at h
    linarith [mul_pos hh (hl.trans_le hx)]
  | succ m ih =>
    intro x hx hx' hn1
    have h0 := mul_pos hh (hl.trans_le hx)
    by_cases ht : 1-x ≤ 3*h*x
    · exact hp x 1 hx (by linarith) le_rfl hx' ht
    have h1 : x+h*x < 1 := by linarith
    refine hc x (x+h*x) hx (by linarith) h1
      (hp _ _ hx (by linarith) h1.le (by linarith) (by linarith))
      (ih _ (by linarith) ?_ ?_)
    · nlinarith [mul_le_mul_of_nonneg_right hh' h0.le]
    · push_cast at hn1
      nlinarith [mul_le_mul_of_nonneg_left hx hh.le]
set_option maxHeartbeats 5000000 in
lemma radial_eq {r α : ℝ} (ha : α*r < 1) (e : E d) (v : Far d → E d) (x y : ℝ) :
    cell e v α x y (radial α 0) (radial α (r/(1-α*r))) =
    cell e v α x y (constantW 0) (roof r (fun _ => r)) := by
  have h0 : radial (d := d) α 0 = constantW 0 := by simp [radial,slopeW,constantW]
  have h := sub_pos.mpr ha
  have he z (w : Far d → ℝ) :
      (radial α (r/(1-α*r))).val z w ≤ 0 ↔ (roof r (fun _ => r)).val z w ≤ 0 := by
    have he' : (radial α (r/(1-α*r))).val z w * (1-α*r) = (roof r (fun _ => r)).val z w := by
      simp only [radial,slopeW,roof,Wall.val,neg_neg,← Finset.sum_mul]
      generalize ht : r/(1-α*r) = t
      have hh := div_mul_cancel₀ r h.ne'
      rw [ht] at hh
      linear_combination (α*z + (∑ i,w i)-1)*hh
    rw [← he'];constructor <;> intro hx <;> nlinarith
  simp only [cell,h0,he]
set_option maxHeartbeats 5000000 in
lemma body [Fact ORTHO_R3.H1] [Nonempty (Far d)] (ih : ∀ k < d,Hyp k) {j} (hj : D.Ready j)
    {H : ℝ} (hH : 4*|D.α| ≤ H) (hh : 0 < H) (ht : D.h j ≤ 1)
    (hr : D.α*D.r j ≤ 1/2) (hl : D.r j*H ≤ 1/2) :
    HasFullDissection (cell D.e (D.v j) D.α (D.r j*H) 1 (constantW 0)
      (roof (D.r j) (fun _ => D.r j))) := by
  let L := D.r j*H
  have hL : 0 < L := mul_pos (D.pr j) hh
  have hL' : D.h j*L ≤ 1-L := by change L ≤ 1/2 at hl;nlinarith
  have h1 : 0 < 1-D.α*D.r j := by linarith
  let T := D.r j/(1-D.α*D.r j)
  have ht' : T ≤ 2*D.r j := (div_le_iff₀ h1).mpr (by nlinarith [D.pr j,mul_le_mul_of_nonneg_left hr (D.pr j).le])
  rw [← radial_eq (by linarith : D.α*D.r j < 1)]
  refine divide_levels (D.ph j) ht hL hL' (fun x y => HasFullDissection (D.slab j x y 0 T))
    (fun x y _ hxy hy => split_level hj.val hxy.le hy.le) ?_
  intro x y hx hxy hy hw hw'
  apply D.slab_all ih hj hxy hy (div_pos (D.pr j) h1) ht'
  intro μ hμ hμ'
  have hle : |D.α| * μ ≤ x/2 := by
    have ha := mul_le_mul_of_nonneg_left (hμ'.trans ht') (abs_nonneg D.α)
    unfold L at hx
    nlinarith [mul_le_mul_of_nonneg_left hH (D.pr j).le]
  exact D.layer_width ht (hL.trans_le hx) hxy hy hle hμ hw hw'

-- 处理短边收缩而其余顶点聚成一簇的情形。
set_option maxHeartbeats 5000000 in
theorem needle [Fact ORTHO_R3.H1] (ih : ∀ k < d,Hyp k) (hv : ∀ᶠ j in atTop,Valid D.e (D.v j)) :
    ∀ᶠ j in atTop,OK (datumSimplex D.e (D.v j) (D.r j)) := by
  have hd := D.hd
  letI : Nonempty (Far d) := ⟨⟨0,by omega⟩⟩
  let H := 4*|D.α|+1
  have hH : 4*|D.α| ≤ H := by unfold H;linarith
  have ha : D.α < H := by unfold H;linarith [abs_nonneg D.α,le_abs_self D.α]
  have hh : 0 < H := by unfold H;positivity
  filter_upwards [D.ready ih hv,D.first_cell ih hv hh ha,
    D.th.eventually (Iio_mem_nhds zero_lt_one),
    (D.tr.const_mul D.α).eventually (Iio_mem_nhds (show D.α*0 < 1/2 by norm_num)),
    (D.tr.mul_const H).eventually (Iio_mem_nhds (show (0:ℝ)*H < 1/2 by norm_num))]
    with j hj h1 ht hr hl
  change D.h j < 1 at ht
  change D.α*D.r j < 1/2 at hr
  change D.r j*H < 1/2 at hl
  have h2 := D.body ih hj hH hh ht.le hr.le hl.le
  exact full_cell _ _ (D.pr j) (by linarith) (min_le_left ..) (min_le_right ..)
    (split_level hj.val ((min_le_left ..).trans (mul_pos (D.pr j) hh).le) (by linarith) h1 h2)
end OrthoDev.Frame
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
variable {d : ℕ}
def Bad (e : E d) (v : Far d → E d) := Valid e v ∧ ¬ IsEventuallyDissectable e v
set_option maxHeartbeats 5000000 in
lemma datum_range (hd : 1 ≤ d) (e : E d) (v : Far d → E d) (r : ℝ) :
    Set.range (datumSimplex e v r) = {0,r • e} ∪ Set.range v := by
  ext x
  constructor
  · rintro ⟨k,rfl⟩
    unfold datumSimplex
    split_ifs
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    exact Or.inr (Set.mem_range_self _)
  · rintro ((h|h)|⟨i,rfl⟩)
    · exact ⟨0,by simpa [datumSimplex] using (show x=0 from h).symm⟩
    · exact ⟨⟨1,by omega⟩,by simpa [datumSimplex] using (show x=r • e from h).symm⟩
    · exact ⟨far i,by simp [far,datumSimplex]⟩
set_option maxHeartbeats 5000000 in
lemma Bad.comp {e : E d} {v : Far d → E d} (h : Bad e v)
    (f : Far d → Far d) (hf : Function.Surjective f) : Bad e (v ∘ f) := by
  have hi := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf,rfl⟩
  refine ⟨⟨h.1.1.comp f hi.1,by rw [hf.range_comp v];exact h.1.2⟩,?_⟩
  have hd : 1 ≤ d := by
    by_contra! hd
    have he : e = 0 := by
      ext i
      have := i.isLt
      omega
    apply h.1.2;rw [he];exact Submodule.zero_mem _
  simpa only [IsEventuallyDissectable,datum_range hd,hf.range_comp v] using
    (show ¬ IsEventuallyDissectable e v from h.2)
noncomputable def mid (a b : E d) := (2:ℝ)⁻¹ • (a+b)
set_option maxHeartbeats 5000000 in
lemma Bad.half {e : E d} {v : Far d → E d} (h : Bad e v)
    (i j : Far d) (hne : i ≠ j) :
    Bad e (Function.update v i (mid (v i) (v j))) ∨
    Bad e (Function.update v j (mid (v i) (v j))) := by
  have hd : 1 ≤ d := by have := i.isLt;omega
  have hne' : far i ≠ far j := by simpa [far,Fin.ext_iff] using hne
  let c := mid (v i) (v j)
  have he r (k : Far d) :
      Function.update (datumSimplex e v r) (far k)
        ((1-1/2:ℝ) • datumSimplex e v r (far i) + (1/2:ℝ) • datumSimplex e v r (far j)) =
      datumSimplex e (Function.update v k c) r := by
    have hh (l) : datumSimplex e v r (far l) = v l := by simp [far,datumSimplex]
    rw [hh,hh,show (1-1/2:ℝ) • v i + (1/2:ℝ) • v j = c by unfold c mid;module]
    funext l
    by_cases hl : l = far k
    · rw [hl,Function.update_self];simp [datumSimplex,far]
    rw [Function.update_of_ne hl]
    simp only [datumSimplex]
    split_ifs <;> try rfl
    rw [Function.update_of_ne (by intro h';apply hl;apply Fin.ext;have := congrArg Fin.val h';dsimp [far] at *;omega)]
  have hv := (aff_datum hd _ _ one_ne_zero).mpr h.1
  have h1 := aff_edge hv hne' (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have h2 := aff_edge hv hne'.symm (by norm_num : (0:ℝ)<1/2) (by norm_num)
  rw [show (1-1/2:ℝ) • datumSimplex e v 1 (far j) + (1/2:ℝ) • datumSimplex e v 1 (far i) =
    (1-1/2:ℝ) • datumSimplex e v 1 (far i) + (1/2:ℝ) • datumSimplex e v 1 (far j) by module,he] at h2
  rw [he] at h1
  by_contra hn
  have hi : IsEventuallyDissectable e (Function.update v i c) :=
    Classical.byContradiction fun hh => hn (Or.inl ⟨(aff_datum hd _ _ one_ne_zero).mp h1,hh⟩)
  have hj : IsEventuallyDissectable e (Function.update v j c) :=
    Classical.byContradiction fun hh => hn (Or.inr ⟨(aff_datum hd _ _ one_ne_zero).mp h2,hh⟩)
  obtain ⟨a,ha,hx⟩ := hi
  obtain ⟨b,hb,hy⟩ := hj
  apply h.2
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro r hr ht
  exact hasRelOrthoDissection_of_cut_edge _ ((aff_datum hd e v hr.ne').mpr h.1)
    (far i) (far j) hne' (1/2) (by norm_num) (by norm_num)
    (by rw [he];exact hx r hr (lt_min_iff.mp ht).1) (by rw [he];exact hy r hr (lt_min_iff.mp ht).2)
end OrthoDev
end
section
open scoped RealInnerProductSpace Topology
namespace OrthoDev
variable {d : ℕ}
def Edges (S : Set (E d)) (s : ℝ) (v : Far d → E d) :=
  ∀ i k : Far d, k.val = i.val + 1 → ∃ w ∈ S,v k-v i = s • w
def Inside (l h i : Far d) := l ≤ i ∧ i ≤ h
set_option maxHeartbeats 5000000 in
lemma cut_all {e : E d} {v : Far d → E d} {S : Set (E d)} {s : ℝ}
    (hs : ∀ w ∈ S,-w ∈ S) (hed : Edges S s v)
    (n : ℕ) (l h : Far d) (hn : h.val = l.val + n)
    (t : ℕ) (ht : t+n+1 = d-1)
    (p : Far d → E d) (hp : Bad e p) (hv : ∀ i,Inside l h i → p i = v i)
    (hsub : Set.range p ⊆ convexHull ℝ (Set.range v))
    (c : ℕ → Far d) (hc : ∀ x,(∃ k < t,c k = x) ↔ ¬ Inside l h x)
    (hch : ∀ k < t,∃ w ∈ S,
      (if k+1 = t then mid (v l) (v h) else p (c (k+1))) - p (c k) = (s/2) • w) :
    ∃ u : Far d → E d,Bad e u ∧ Edges S (s/2) u ∧ Set.range u ⊆ convexHull ℝ (Set.range v) := by
  induction n generalizing l h t p c with
  | zero =>
    have hh : h = l := Fin.ext (by omega)
    subst h
    let f (i : Far d) := if i.val=t then l else c i.val
    have hsur : Function.Surjective f := by
      intro x
      by_cases hx : x=l
      · exact ⟨⟨t,by omega⟩,by simp [f,hx]⟩
      obtain ⟨k,hk,rfl⟩ := (hc x).mpr (by exact fun h => hx (le_antisymm h.2 h.1))
      exact ⟨⟨k,by omega⟩,by simp [f,hk.ne]⟩
    refine ⟨p ∘ f,hp.comp f hsur,?_,by rw [hsur.range_comp];exact hsub⟩
    intro i k hik
    obtain ⟨w,hw,he⟩ := hch i.val (by omega)
    refine ⟨w,hw,?_⟩
    have hi : i.val ≠ t := by omega
    have hx : mid (v l) (v l) = p l := by rw [hv l ⟨le_rfl,le_rfl⟩];unfold mid;module
    rw [hx] at he
    simp only [Function.comp_apply,f,hi,if_false,hik,apply_ite p]
    exact he
  | succ n recN =>
    have hlt : l < h := by rw [Fin.lt_def];omega
    let m := mid (v l) (v h)
    have hm : m ∈ convexHull ℝ (Set.range v) := by
      have hv' (x) : v x ∈ convexHull ℝ (Set.range v) := subset_convexHull _ _ (Set.mem_range_self x)
      simpa only [m,mid,smul_add] using (convex_convexHull ℝ (Set.range v))
        (hv' l) (hv' h) (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
    have step (x l' h' : Far d) (hx : Inside l h x)
        (hi : ∀ i,Inside l' h' i ↔ Inside l h i ∧ i ≠ x)
        (hn' : h'.val = l'.val + n)
        (he : ∃ w ∈ S,mid (v l') (v h')-m = (s/2) • w)
        (hb : Bad e (Function.update p x m)) :
        ∃ u : Far d → E d,Bad e u ∧ Edges S (s/2) u ∧ Set.range u ⊆ convexHull ℝ (Set.range v) := by
      let c' := Function.update c t x
      let p' := Function.update p x m
      have hold k (hk : k < t) : p' (c' k) = p (c k) := by
        have hneq : c k ≠ x := fun e' => (hc x).mp ⟨k,hk,e'⟩ hx
        simp [p',c',hk.ne,hneq]
      have hnew : p' (c' t) = m := by simp [p',c']
      refine recN l' h' hn' (t+1) (by omega) p' hb ?_ ?_ c' ?_ ?_
      · intro i h
        obtain ⟨ha,hb⟩ := (hi i).mp h
        simp [p',hb,hv i ha]
      · rintro _ ⟨i,rfl⟩
        by_cases h : i=x
        · simpa [p',h] using hm
        · simpa [p',h] using hsub (Set.mem_range_self i)
      · intro i
        rw [hi,not_and_or,not_not,← hc]
        constructor
        · rintro ⟨k,hk,he⟩
          rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with h|h
          · right;simpa [c',h] using he.symm
          · exact Or.inl ⟨k,h,by simpa [c',h.ne] using he⟩
        · rintro (⟨k,hk,e⟩|rfl)
          · exact ⟨k,by omega,by simpa [c',hk.ne] using e⟩
          · exact ⟨t,by omega,by simp [c']⟩
      · intro k hk
        rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with h|h
        · rw [h,if_pos rfl,hnew];exact he
        rw [if_neg (by omega : k+1 ≠ t+1),hold k h]
        rcases (Nat.succ_le_of_lt h).eq_or_lt with h'|h'
        · change k+1=t at h';rw [h',hnew];simpa only [h',if_true] using hch k h
        · rw [hold _ h'];simpa only [if_neg h'.ne] using hch k h
    have hcut := hp.half l h hlt.ne
    rw [hv l ⟨le_rfl,hlt.le⟩,hv h ⟨hlt.le,le_rfl⟩] at hcut
    rcases hcut with h1|h2
    · let i : Far d := ⟨l.val+1,by omega⟩
      refine step l i h ⟨le_rfl,hlt.le⟩ (by intro k;simp only [Inside,i,Fin.le_def,Ne,Fin.ext_iff];omega)
        (by unfold i;dsimp;omega) ?_ h1
      obtain ⟨w,hw,hh⟩ := hed l i rfl
      refine ⟨w,hw,?_⟩
      unfold m mid;rw [show (s/2) • w = (2:ℝ)⁻¹ • (s • w) by module,← hh];module
    · let i : Far d := ⟨h.val-1,by omega⟩
      refine step h l i ⟨hlt.le,le_rfl⟩ (by intro k;simp only [Inside,i,Fin.le_def,Ne,Fin.ext_iff];omega)
        (by unfold i;dsimp;omega) ?_ h2
      obtain ⟨w,hw,hh⟩ := hed i h (by unfold i;dsimp;omega)
      refine ⟨-w,hs w hw,?_⟩
      unfold m mid;rw [show (s/2) • -w = -(2:ℝ)⁻¹ • (s • w) by module,← hh];module

-- 细分远端面，得到直径更小的子面。
set_option maxHeartbeats 5000000 in
lemma refine_once (hd : 3 ≤ d) {e : E d} {v : Far d → E d} {S : Set (E d)} {s : ℝ}
    (hs : ∀ w ∈ S,-w ∈ S) (hed : Edges S s v) (hb : Bad e v) :
    ∃ u : Far d → E d,Bad e u ∧ Edges S (s/2) u ∧
      convexHull ℝ (Set.range u) ⊆ convexHull ℝ (Set.range v) := by
  obtain ⟨u,h1,h2,h3⟩ := cut_all hs hed (d-2) ⟨0,by omega⟩ ⟨d-2,by omega⟩
    (by simp) 0 (by omega) v hb (fun _ _ => rfl) (subset_convexHull _ _)
    (fun _ => ⟨0,by omega⟩) (by intro x;simp only [Inside,Fin.le_def];omega) (by intro k hk;omega)
  exact ⟨u,h1,h2,convexHull_min h3 (convex_convexHull ..)⟩
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
variable {d : ℕ}
set_option maxHeartbeats 5000000 in
lemma edges_form {S : Set (E d)} (hs : S.Nonempty) {s : ℝ} {v : Far d → E d}
    (h : Edges S s v) (o : Far d) (ho : o.val = 0) :
    ∃ f : Far d → S,∀ i,v i = v o+s • (∑ k ∈ Finset.Iio i,(f k).val) := by
  classical
  have hh (i : Far d) : ∃ w : S,∀ k : Far d,k.val = i.val+1 → v k-v i = s • w.val := by
    by_cases hi : i.val+1 < d-1
    · let k : Far d := ⟨i.val+1,hi⟩
      obtain ⟨w,hw,he⟩ := h i k rfl
      refine ⟨⟨w,hw⟩,fun l hl => ?_⟩
      rwa [show l = k from Fin.ext hl]
    obtain ⟨x,hx⟩ := hs
    exact ⟨⟨x,hx⟩,fun k hk => (hi (hk ▸ k.isLt)).elim⟩
  choose f hf using hh
  refine ⟨f,?_⟩
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i=o
    · have hz : Finset.Iio o = ∅ := by ext k;simp [Fin.lt_def,ho]
      simp [hi,hz]
    have hn : i.val ≠ 0 := fun e => hi (Fin.ext (e.trans ho.symm))
    let k : Far d := ⟨i.val-1,by omega⟩
    have he : i.val = k.val+1 := by dsimp [k];omega
    have ht : k < i := by rw [Fin.lt_def];omega
    have hI : Finset.Iio i = insert k (Finset.Iio k) := by
      ext j;simp only [Finset.mem_Iio,Finset.mem_insert,Fin.lt_def,Fin.ext_iff];omega
    rw [hI,Finset.sum_insert (by simp),smul_add,← hf k i he,← sub_eq_zero]
    have hh' := ih k ht
    rw [hh'];abel
set_option maxHeartbeats 5000000 in
lemma nest_bad (hd : 3 ≤ d) {e : E d} {v : Far d → E d} (h : Bad e v) :
    ∃ (p : E d) (U : Far d → E d) (x : E d) (s : ℕ → ℝ) (y : ℕ → E d),
      (∀ j,0 < s j) ∧ Tendsto s atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 x) ∧
      ∀ j,Bad e (fun i => p+s j • (U i-y j)) ∧
        p ∈ convexHull ℝ (Set.range (fun i => p+s j • (U i-y j))) := by
  classical
  let o : Far d := ⟨0,by omega⟩
  let S := Set.range (fun a : Far d × Far d => v a.1-v a.2)
  have hs : ∀ w ∈ S,-w ∈ S := by rintro _ ⟨⟨i,j⟩,rfl⟩; exact ⟨(j,i),(neg_sub ..).symm⟩
  have hv : Edges S 1 v := fun i k _ => ⟨_,⟨(k,i),rfl⟩,(one_smul _ _).symm⟩
  let r (n : ℕ) := (1/2:ℝ)^n
  let B (n : ℕ) := {u : Far d → E d // Bad e u ∧ Edges S (r n) u}
  let C (u : Far d → E d) := convexHull ℝ (Set.range u)
  have hb (n) (u : B n) : ∃ q : B (n+1), C q.val ⊆ C u.val := by
    obtain ⟨q,h1,h2,h3⟩ := refine_once hd hs u.property.2 u.property.1
    exact ⟨⟨q,h1,by simpa [r,pow_succ,div_eq_mul_inv,mul_comm] using h2⟩,h3⟩
  choose next hnext using hb
  let a : ∀ n,B n := Nat.rec (motive := B) ⟨v,h,by simpa [r] using hv⟩ next
  let u n := (a n).val
  have hm n : C (u (n+1)) ⊆ C (u n) := hnext n (a n)
  have hcp n : IsCompact (C (u n)) := (Set.finite_range _).isCompact_convexHull ℝ
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => C (u n)) hm (fun n => ⟨u n o,subset_convexHull _ _ (Set.mem_range_self _)⟩)
    (hcp 0) (fun n => (hcp n).isClosed)
  have hp' n := Set.mem_iInter.mp hp n
  letI : Finite S := Set.finite_range _ |>.to_subtype
  have hex : ∃ᶠ n in atTop,∃ f : Far d → S,∀ i,
      u n i = u n o+r n • (∑ k ∈ Finset.Iio i,(f k).val) :=
    Frequently.of_forall fun n => edges_form (show S.Nonempty from ⟨_,(o,o),rfl⟩)
      (a n).property.2 o rfl
  obtain ⟨f,hf⟩ := frequently_exists.mp hex
  obtain ⟨τ,hτ,ht⟩ := exists_seq_forall_of_frequently hf
  let U (i : Far d) := ∑ k ∈ Finset.Iio i,(f k).val
  have hmem j : ∃ z ∈ C U,p = u (τ j) o+r (τ j) • z := by
    obtain ⟨b,hb,hsum,he⟩ := (mem_convexHull_range_iff _ _).mp (hp' (τ j))
    refine ⟨∑ i,b i • U i,(mem_convexHull_range_iff _ _).mpr ⟨b,hb,hsum,rfl⟩,?_⟩
    rw [← he]
    conv_lhs => rw [funext (ht j)]
    simp_rw [smul_add,Finset.sum_add_distrib,← Finset.sum_smul,hsum,one_smul]
    rw [Finset.smul_sum]
    exact congrArg (u (τ j) o + ·) (Finset.sum_congr rfl fun _ _ => smul_comm ..)
  choose y hy hy' using hmem
  have hcu : IsCompact (C U) := (Set.finite_range _).isCompact_convexHull ℝ
  obtain ⟨x,_,σ,hσ,hx⟩ := hcu.isSeqCompact hy
  have hr : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨p,U,x,r ∘ τ ∘ σ,y ∘ σ,fun j => by simp only [Function.comp_apply,r];positivity,
    hr.comp (hτ.comp hσ.tendsto_atTop),hx,?_⟩
  intro j
  have heq : (fun i => p+(r ∘ τ ∘ σ) j • (U i-(y ∘ σ) j)) = u (τ (σ j)) := by
    funext i
    rw [ht (σ j) i,hy' (σ j)]
    simp only [Function.comp_apply,smul_sub,U]
    abel
  rw [heq]
  exact ⟨(a _).property.1,hp' _⟩
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
variable {d : ℕ}
noncomputable def coef (p x : E d) := ⟪p,x⟫/⟪p,p⟫
noncomputable def dropP (p x : E d) := x-coef p x • p
set_option maxHeartbeats 5000000 in
lemma perp_drop {p : E d} (hn : p ≠ 0) (x : E d) : ⟪p,dropP p x⟫ = 0 := by
  unfold dropP coef
  rw [inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ (inner_self_ne_zero.mpr hn),sub_self]
set_option maxHeartbeats 5000000 in
lemma drop_limit (p : E d) {x : ℕ → E d} {a : E d} (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun j => dropP p (x j)) atTop (𝓝 (dropP p a)) := by
  have h : Continuous (dropP p) := by unfold dropP coef;fun_prop
  exact (h.tendsto a).comp hx
set_option maxHeartbeats 5000000 in
lemma base_nondegenerate {p e : E d} {v : Far d → E d} (hv : Valid e v)
    (hp : p ∈ convexHull ℝ (Set.range v)) : p ≠ 0 ∧ dropP p e ≠ 0 := by
  obtain ⟨a,_,ha,h⟩ := (mem_convexHull_range_iff _ _).mp hp
  constructor
  · intro he
    have hz := Fintype.linearIndependent_iff.mp hv.1 a (h.trans he)
    simp [hz] at ha
  · intro he
    apply hv.2
    rw [sub_eq_zero.mp he]
    apply Submodule.smul_mem
    rw [← h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
set_option maxHeartbeats 5000000 in
lemma anchor_cancel {p e : E d} {v : Far d → E d} (hv : Valid e v)
    (hp : p ∈ convexHull ℝ (Set.range v)) (a : Far d → ℝ) (ha : ∑ i,a i = 0)
    (r t : ℝ) (he : ∑ i,a i • v i = r • p+t • dropP p e) : ∀ i,a i = 0 := by
  obtain ⟨b,_,hb,hb'⟩ := (mem_convexHull_range_iff _ _).mp hp
  have hc : t • e ∈ Submodule.span ℝ (Set.range v) := by
    rw [show t • e = ∑ i,a i • v i - (r-t*coef p e) • p by rw [he];unfold dropP;module]
    apply Submodule.sub_mem
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
    · rw [← hb']; exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))
  have h0 : t = 0 := by
    by_contra ht;exact hv.2 ((Submodule.smul_mem_iff _ ht).mp hc)
  rw [h0,zero_smul,add_zero] at he
  have hz : ∑ i,(a i-r*b i) • v i = 0 := by
    simp_rw [sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,hb',he,sub_self]
  have heq i := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv.1 _ hz i)
  have hr : r = 0 := by simpa [heq,← Finset.mul_sum,hb] using ha
  intro i;rw [heq,hr,zero_mul]
set_option maxHeartbeats 5000000 in
lemma drop_aff {p e x y : E d} {U : Far d → E d} {s : ℝ} (hs : 0 < s)
    (hv : Valid e (fun i => p+s • (U i-y)))
    (hp : p ∈ convexHull ℝ (Set.range (fun i => p+s • (U i-y)))) :
    AffineIndependent ℝ (fun i => dropP (dropP p e) (dropP p (U i-x))) := by
  let g := dropP p e
  let b i := coef p (U i-x)
  let c i := coef g (dropP p (U i-x))
  rw [affineIndependent_iff_of_fintype]
  intro a ha he
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ ha (0 : E d)] at he
  have h : ∑ i,a i • ((U i-x-b i • p)-c i • g) = 0 := by
    simpa [Finset.weightedVSubOfPoint_apply,dropP,b,c,g] using he
  simp only [smul_sub,smul_smul,Finset.sum_sub_distrib,← Finset.sum_smul,ha,zero_smul,sub_zero] at h
  apply anchor_cancel hv hp a ha (s*(∑ i,a i*b i)) (s*(∑ i,a i*c i))
  simp only [smul_add,smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_smul,ha,
    zero_smul,zero_add,← smul_comm s (a _),← Finset.smul_sum]
  have hh : ∑ i,a i • U i = (∑ i,a i*b i) • p + (∑ i,a i*c i) • g := by
    rw [← sub_eq_zero];convert h using 1;abel
  rw [hh];unfold g;module
set_option maxHeartbeats 5000000 in
lemma Bad.rescale [Fact ORTHO_R3.H1] {e : E d} {v : Far d → E d} (h : Bad e v) (hd : 3 ≤ d)
    (ih : ∀ k < d,Hyp k) (a : Far d → ℝ) (ha : ∀ i,0 < a i) : Bad e (fun i => a i • v i) := by
  have hv := h.1.scale a (fun i => (ha i).ne')
  refine ⟨hv,fun he => h.2 ?_⟩
  have hh := rays (by omega) ih hv (fun i => (a i)⁻¹) (fun i => inv_pos.mpr (ha i)) he
  simpa [inv_smul_smul₀ (ha _).ne'] using hh
set_option maxHeartbeats 5000000 in
lemma rescaled_bad [Fact ORTHO_R3.H1] {e p : E d} {U : Far d → E d} {x : E d} {s : ℕ → ℝ} {y : ℕ → E d}
    (hd : 3 ≤ d) (ih : ∀ k < d,Hyp k) (hs : Tendsto s atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 x))
    (h : ∀ j,Bad e (fun i => p+s j • (U i-y j))) :
    ∃ q : ℕ → Far d → E d, (∀ i,Tendsto (fun j => q j i) atTop (𝓝 (dropP p (U i-x)))) ∧
      (∀ j i,⟪p,q j i⟫ = 0) ∧ ∀ᶠ j in atTop,Bad e (fun i => p+s j • q j i) := by
  let a j i := 1+s j * coef p (U i-y j)
  have ht i : Tendsto (fun j => a j i) atTop (𝓝 1) := by
    have h := (show Continuous (coef p) by unfold coef;fun_prop).continuousAt (x := U i-x)
    simpa [a,Function.comp_def] using (hs.mul (h.tendsto.comp (hy.const_sub (U i)))).const_add 1
  refine ⟨fun j i => (a j i)⁻¹ • dropP p (U i-y j),?_,?_,?_⟩
  · intro i;simpa using ((ht i).inv₀ one_ne_zero).smul (drop_limit p (hy.const_sub (U i)))
  · intro j i;by_cases hp : p=0
    · simp [hp]
    rw [real_inner_smul_right,perp_drop hp,mul_zero]
  have hh : ∀ᶠ j in atTop,∀ i,0 < a j i := eventually_all.mpr fun i =>
    (ht i).eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hh] with j hj
  have he : (fun i => p+s j • ((a j i)⁻¹ • dropP p (U i-y j))) =
      (fun i => (a j i)⁻¹ • (p+s j • (U i-y j))) := by
    funext i
    rw [smul_comm (s j)]
    rw [show p+s j • (U i-y j) = a j i • p+s j • dropP p (U i-y j) by unfold a dropP;module,
      smul_add,inv_smul_smul₀ (hj i).ne']
  rw [he]
  exact (h j).rescale hd ih _ (fun i => inv_pos.mpr (hj i))
end OrthoDev
end
section
open Filter
open scoped RealInnerProductSpace Topology
namespace OrthoDev
variable {d : ℕ}
set_option maxHeartbeats 5000000 in
theorem short_edge [Fact ORTHO_R3.H1] (hd : 3 ≤ d) (ih : ∀ k < d,Hyp k)
    (e : E d) (v : Far d → E d)
    (hv : ∀ r : ℝ,0 < r → AffineIndependent ℝ (datumSimplex e v r)) :
    IsEventuallyDissectable e v := by
  by_contra bad
  have hb : Bad e v := ⟨(aff_datum (by omega) e v one_ne_zero).mp (hv 1 one_pos),bad⟩
  obtain ⟨p,U,x,s,y,hs,ts,ty,h⟩ := nest_bad hd hb
  obtain ⟨hp,hg⟩ := base_nondegenerate (h 0).1.1 (h 0).2
  obtain ⟨q,tq,pq,hq⟩ := rescaled_bad hd ih ts ty (fun j => (h j).1)
  let g := dropP p e
  let Q i := dropP p (U i-x)
  let z (j : ℕ) i := p+s j • q j i
  have hex (j) : ∃ r : ℝ,0 < r ∧ r < s j*s j ∧ (Bad e (z j) → ¬ OK (datumSimplex e (z j) r)) := by
    by_contra! hn
    obtain ⟨hbad,_⟩ := hn (s j*s j/2) (half_pos (mul_pos (hs j) (hs j))) (by nlinarith [hs j])
    exact hbad.2 ⟨s j*s j,mul_pos (hs j) (hs j),fun r hr hr' => (hn r hr hr').2⟩
  choose r hr hr' hf using hex
  have tr : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun j => (hr j).le) (fun j => (hr' j).le) (by simpa using ts.mul ts)
  have trh : Tendsto (fun j => r j/s j) atTop (𝓝 0) :=
    squeeze_zero (fun j => (div_pos (hr j) (hs j)).le)
      (fun j => (div_le_iff₀ (hs j)).mpr (hr' j).le) ts
  let D : Frame d := {
    hd := hd
    p := p
    pn := hp
    g := g
    gn := hg
    pg := perp_drop hp e
    α := coef p e
    w := fun j i => dropP g (q j i)
    W := fun i => dropP g (Q i)
    tw := fun i => drop_limit g (tq i)
    pw := Eventually.of_forall fun j i => by
      rw [dropP,inner_sub_right,real_inner_smul_right,pq,show ⟪p,g⟫ = 0 from perp_drop hp e,mul_zero,sub_zero]
    gw := Eventually.of_forall fun j i => perp_drop hg (q j i)
    aff := drop_aff (x := x) (hs 0) (h 0).1.1 (h 0).2
    f := fun j i => coef g (q j i)
    F := fun i => coef g (Q i)
    tf := fun i => ((show Continuous (coef g) by unfold coef;fun_prop).tendsto _).comp (tq i)
    h := s
    ph := hs
    th := ts
    r := r
    pr := hr
    tr := tr
    trh := trh }
  have he : D.e = e := by change dropP p e+coef p e • p=e;unfold dropP;abel
  have hz : D.v = z := by
    funext j i
    change p+s j • (dropP g (q j i)+coef g (q j i) • g) = _
    rw [dropP,sub_add_cancel]
  have hh := D.needle ih (by rw [he,hz];exact hq.mono fun _ h' => h'.1)
  rw [he,hz] at hh
  obtain ⟨j,hb',hok⟩ := (hq.and hh).exists
  exact hf j hb' hok

-- 用短边二分和嵌套细分排除反例，完成维数归纳步骤。
set_option maxHeartbeats 5000000 in
theorem full_step [Fact ORTHO_R3.H1] (d : ℕ)
    (hh : ∀ k,k < d → ∀ v : Idx k → E k,AffineIndependent ℝ v →
      HasFullDissection (convexHull ℝ (Set.range v))) :
    ∀ v : Idx d → E d,AffineIndependent ℝ v → HasFullDissection (convexHull ℝ (Set.range v)) := by
  have ih : ∀ k < d,Hyp k := fun k hk => hyp_of_full (hh k hk)
  match d with
  | 0 => exact fun v _ => dissect_zero v
  | 1 => exact dissect_one
  | 2 => exact dissect_two
  | n+3 =>
    intro v hv
    exact (rel_iff_full _).mp (thm_main_of_short_edges (by omega) (short_edge (by omega) ih) v hv)
end OrthoDev
end
end ORTHO_H2

private theorem ortho_h2 : ORTHO_R3.H2 := by
  intro h
  letI : Fact ORTHO_R3.H1 := ⟨h⟩
  exact ORTHO_H2.OrthoDev.full_step

theorem OMA.solution :
    type_of% @OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension.main :=
  ORTHO_R3.main ortho_h1 ortho_h2
