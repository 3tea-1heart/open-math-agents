import OMAStatements.S_e_misr_ptas

namespace OMA.R_e_misr_ptas_R1

open OMA.S_e_misr_ptas
open scoped Classical

-- 网格上存在宽度与实例大小无关的分割。用归纳原理表述分割树。
def H1 : Prop := ∀ q : ℕ, 1 ≤ q → ∃ W : ℕ, 2 ≤ W ∧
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

-- 给定分割保证，构造满足指定编码和时间界的机器。
def H2 : Prop := ∀ q W : ℕ, 1 ≤ q → 2 ≤ W →
  (∀ (n : ℕ) (x y : Fin n → ℕ × ℕ),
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
      c P + (∑ Q ∈ L, c Q) ≤ W → (∀ Q ∈ L, D Q (T Q)) → D P (L.biUnion T)) → D F S) →
  ∃ g, PolyTimeFun g ∧ ∀ R : List Rect, (∀ r ∈ R, r.Valid) →
    ∃ I, g (encodeRects R) = encodeIndices I ∧ IsIndependent R I ∧
    ∀ J, IsIndependent R J → (q-1)*J.card ≤ q*I.card

theorem main : H1 → H2 → type_of% @OMA.S_e_misr_ptas.main := by
  intro geom alg q hq
  obtain ⟨W,hw,h⟩ := geom q hq
  exact alg q W hq hw h

end OMA.R_e_misr_ptas_R1
