import OMAReductions.R_e_misr_ptas_R1
namespace OMA.R_e_misr_ptas_R1_H1_R1
open scoped Classical

-- 线段保留率达到 1 - 1/(64q) 的尺度集。分割树用归纳原理刻画。
theorem segmentScales : ∃ D : Set ℕ, ∀ q, q ∈ D ↔
    let A := ℝ × ℝ
    let reg := fun (P : Set A) => ∃ (k : ℕ) (a b c d : Fin k → ℝ),
      (∀ i, a i < b i ∧ c i < d i) ∧ P = ⋃ i, Set.Icc (a i) (b i) ×ˢ Set.Icc (c i) (d i)
    let tag := fun (P : Set A) (p : A) (r u : Bool) =>
      ∃ d : ℝ, 0 < d ∧ ∀ s ∈ Set.Ioo 0 d, ∀ t ∈ Set.Ioo 0 d,
        ((if r then p.1+s else p.1-s),(if u then p.2+t else p.2-t)) ∈ P
    let c := fun P => Set.ncard {z : A × Bool | let h := tag P z.1; let a := h true true ↔ h false false; let b := h false true ↔ h true false; (z.2 = false ∧ ¬(a ↔ b)) ∨ (a ∧ b ∧ ¬(h true true ↔ h false true))}
    let m := 16*(64*q)
    let s := m^2
    let Z := m*s*(20*s^3)^m
    let U := (Z^32)^4
    let W := (2^Nat.clog 2 (U^4*(U^8*Z)^8))^17
    ∀ (ι : Type) (x y a b : ℝ), x < y → a < b →
      ∀ (v : ι → Bool) (l r t : ι → ℝ), (∀ i, l i < r i) →
      let S := fun i => if v i then {t i} ×ˢ Set.Icc (l i) (r i) else Set.Icc (l i) (r i) ×ˢ {t i}
      let Y := fun i => if v i then {l i, r i} else ({t i} : Set ℝ)
      let X := fun i => if !(v i) then {l i, r i} else ({t i} : Set ℝ)
      ∀ V : Finset ι, (∀ i ∈ V, S i ⊆ Set.Ioo x y ×ˢ Set.Ioo a b) →
      (V : Set ι).PairwiseDisjoint S → (V : Set ι).PairwiseDisjoint Y → (V : Set ι).PairwiseDisjoint X →
      ∃ T ⊆ V, (1-1/(64*(q:ℚ)))*(V.card:ℚ) ≤ (T.card:ℚ) ∧
      ∃ (E : Set (Set A)) (f : ι → Set A), Set.InjOn f (T : Set ι) ∧
        (∀ i ∈ T, f i ∈ E ∧ S i ⊆ interior (f i)) ∧
        ∀ D : Set A → Set (Set A) → Prop,
          (∀ P, reg P → c P ≤ W → D P {P}) →
          (∀ P (J : Finset (Set A)) (G : Set A → Set (Set A)), reg P →
            J.Nonempty → (⋃ Q ∈ J, Q) = P → (J : Set (Set A)).PairwiseDisjoint interior →
            c P + (∑ Q ∈ J, c Q) ≤ W → (∀ Q ∈ J, D Q (G Q)) → D P (⋃ Q ∈ J, G Q)) →
          D (Set.Icc x y ×ˢ Set.Icc a b) E := by
  exact ⟨_,fun _ => Iff.rfl⟩

-- 允许沿简单正交折线作分割且各面仍为圆盘的区域。
theorem cutDomains : ∃ D : Set (Set (ℝ × ℝ)), ∀ P, P ∈ D ↔
    let A := ℝ × ℝ
    let reg := fun (P : Set A) => ∃ (k : ℕ) (a b c d : Fin k → ℝ),
      (∀ i, a i < b i ∧ c i < d i) ∧ P = ⋃ i, Set.Icc (a i) (b i) ×ˢ Set.Icc (c i) (d i)
    let disk := fun (B : Set A) => reg B ∧ ∃ γ : ℝ → A, ContinuousOn γ (Set.Icc 0 1) ∧
      γ 0 = γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧ γ '' Set.Icc 0 1 = frontier B
    disk P → ∀ p ∈ frontier P, ∀ q ∈ frontier P, p ≠ q →
    ∀ (n : ℕ) (x : ℕ → A),
      (∀ i < n, ((x i).1 = (x (i+1)).1 ∨ (x i).2 = (x (i+1)).2) ∧ Set.uIcc (x i) (x (i+1)) ⊆ Set.univ) →
      ((∀ i < n, x i ≠ x (i+1)) ∧ ∀ i j, i < j → j < n → ∀ z ∈ Set.uIcc (x i) (x (i+1)),
        z ∈ Set.uIcc (x j) (x (j+1)) → j = i+1 ∧ z = x j) →
      x 0 = p → x n = q →
      let K := insert p {z | ∃ i < n, z ∈ Set.uIcc (x i) (x (i+1))}
      K ⊆ P →
      ∃ J : Finset (Set A), J.Nonempty ∧ (∀ C ∈ J, C ⊆ P) ∧
        (∀ z ∈ P, ∃ C ∈ J, z ∈ C) ∧ (J : Set (Set A)).PairwiseDisjoint interior ∧
        (∀ C ∈ J, disk C) ∧ (∀ C ∈ J, IsPreconnected (interior C)) ∧
        (∀ C ∈ J, frontier C ⊆ frontier P ∪ K) ∧ (∀ C ∈ J, Disjoint K (interior C)) ∧
        ∀ U V : Set A, IsClosed U → IsClosed V → U ∪ V = frontier P →
          U ∩ V = {p,q} → IsPreconnected U → IsPreconnected V →
          ∀ C ∈ J, frontier C ⊆ U ∪ K ∨ frontier C ⊆ V ∪ K := by
  exact ⟨_,fun _ => Iff.rfl⟩

def H1 : Prop := Set.Ici 1 ⊆ segmentScales.choose

def H2 : Prop := cutDomains.choose = Set.univ

-- 用线段分割和圆盘分割得到有界宽度的矩形分割。
def H3 : Prop := ∀ q : ℕ, 1 ≤ q → q ∈ segmentScales.choose →
  (∀ P, P ∈ cutDomains.choose) → ∃ W : ℕ, 2 ≤ W ∧
  ∀ (n : ℕ) (x y : Fin n → ℕ × ℕ),
  let F := Set.Icc (-1:ℝ) (2*n) ×ˢ Set.Icc (-1:ℝ) (2*n)
  let B := fun i => Set.Icc ((x i).1:ℝ) (x i).2 ×ˢ Set.Icc ((y i).1:ℝ) (y i).2
  (∀ i, (x i).1 < (x i).2 ∧ (y i).1 < (y i).2) → (∀ i, B i ⊆ interior F) →
  ∀ J : Finset (Fin n), (J : Set (Fin n)).PairwiseDisjoint B →
  ∃ S : Finset (Fin n), (q-1)*J.card ≤ q*S.card ∧
  let A := ℝ × ℝ
  let tag := fun (P : Set A) (p : A) (r u : Bool) =>
    ∃ d : ℝ, 0 < d ∧ ∀ s ∈ Set.Ioo 0 d, ∀ t ∈ Set.Ioo 0 d,
      ((if r then p.1+s else p.1-s),(if u then p.2+t else p.2-t)) ∈ P
  let c := fun P => Set.ncard {z : A × Bool | let h := tag P z.1; let a := h true true ↔ h false false; let b := h false true ↔ h true false; (z.2 = false ∧ ¬(a ↔ b)) ∨ (a ∧ b ∧ ¬(h true true ↔ h false true))}
  let reg := fun (P : Set A) => (∃ (k : ℕ) (a b : Fin k → A),
    (∀ i, (a i).1 < (b i).1 ∧ (a i).2 < (b i).2) ∧ P = ⋃ i, Set.Icc (a i) (b i)) ∧
    ∃ γ : ℝ → A, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧ γ '' Set.Icc 0 1 = frontier P
  ∀ D : Set A → Finset (Fin n) → Prop,
    (∀ P (T : Finset (Fin n)), reg P → c P ≤ W → T.card ≤ 1 → (∀ i ∈ T, B i ⊆ interior P) → D P T) →
    (∀ P (L : Finset (Set A)) (T : Set A → Finset (Fin n)), reg P →
      L.Nonempty → (∀ Q ∈ L, Q ⊆ P) → (∀ p ∈ P, ∃ Q ∈ L, p ∈ Q) → (L : Set (Set A)).PairwiseDisjoint interior →
      c P + (∑ Q ∈ L, c Q) ≤ W → (∀ Q ∈ L, D Q (T Q)) → D P (L.biUnion T)) → D F S

theorem main : H1 → H2 → H3 → OMA.R_e_misr_ptas_R1.H1 := by
  intro s d lift q hq
  exact lift q hq (s hq) (fun P => Set.eq_univ_iff_forall.mp d P)

end OMA.R_e_misr_ptas_R1_H1_R1
