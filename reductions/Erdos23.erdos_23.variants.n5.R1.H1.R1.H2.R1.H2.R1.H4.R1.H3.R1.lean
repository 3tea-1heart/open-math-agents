import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H1.R1.H2.R1.H2.R1.H4.R1.H3.R1 of step Erdos23.erdos_23.variants.n5.R1.H1.R1.H2.R1.H2.R1.H4.R1.H3
-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382720
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381822

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1

/- Choose a pair of vertices of degree nine at maximum distance k,
   measured by the number of exclusive neighbors on either side.
   Subject to this, minimize the number of edges between the sides.

   An inequality for cuts with prescribed sides rules out distances above six, using
   its equality case on the last five vertices. The four remaining
   distances 3, 4, 5 and 6 have 9, 8, 7 and 6 unassigned vertices Z.
   The parameter p counts missing pairs between the two exclusive
   sides X and Y. The induced graph on Z has b edges.
   In the statements N and d denote the neighbor set and degree,
   t counts neighbors in a set, and D and L give the exclusive
   neighbors and the number of links between the exclusive sides.
   Each orientation gives a budget g or h for gains on independent
   subsets of Z. Adding the corresponding degree deficits gives
   a common budget K. We also optimize a cut over the common
   neighbors and bound simultaneous gains on two parts. -/
def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H C X Y Z : Finset (Fin 23)) (u v : Fin 23) (b p K g h : ℕ),
  let k : ℕ := 3
  let N x := F.neighborFinset x
  let d x := F.degree x
  let m := F.edgeFinset.card
  let ind (A : Finset (Fin 23)) := ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y
  let t x (A : Finset (Fin 23)) := #(N x ∩ A)
  let D i j := N i \ N j
  let L i j := ∑ x ∈ D i j, t x (D j i)
  let η := 2*k - 9
  let side w (P Q : Finset (Fin 23)) (r : ℕ) :=
    (∑ x ∈ N w, d x) + 20 + (r+η) = m ∧
    b + (∑ i ∈ Z, t i P) + k = 20 + (r+η) ∧
    K = r+η + (∑ x ∈ P, (8-d x)) ∧
    (∀ x ∈ P, d x ≤ 8 ∧ 1 ≤ t x Q ∧ t x Z + t x Q + 1 = d x) ∧
    2*(∑ x ∈ P, (4-t x Q)) ≤ K ∧
    (∀ z ∈ Z, d z = 9 → t z Z + t z P ≤ k) ∧
    (∀ T ⊆ Z, ind T → (∑ i ∈ T, (d i - 2*t i (N w))) ≤ r) ∧
    (∀ z, 2*(t z P * (4+t z Q-k)) +
      (∑ i ∈ N z ∩ Z, (d i - 2*t i (N w))) ≤ K) ∧
    (∀ T ⊆ Z, (∑ i ∈ T, d i) + (∑ x ∈ C, (2*t x T-t x Z)) + 2*k ≤
      r+η + 9 + 2*(∑ i ∈ T, t i (N w)) + (∑ i ∈ T, t i T))
  F.CliqueFree 3 → 88 ≤ m →
  (∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) →
  (∀ x, 3 ≤ d x ∧ d x ≤ 9) →
  (∀ S : Finset (Fin 23), (∑ x ∈ S, t x Sᶜ) + 20 ≤ m) →
  (∀ I, ind I → #I ≤ 9) →
  (∀ x, x ∈ H ↔ d x = 9) → ind H → 9 * #H + 20 ≤ m → #H ≤ 4 →
  u ∈ H → v ∈ H → u ≠ v →
  (∀ i ∈ H, ∀ j ∈ H, #(D i j) ≤ k) →
  (∀ i ∈ H, ∀ j ∈ H, #(D i j) = k → L u v ≤ L i j) →
  (∀ i ∈ H, ∀ j ∈ H, 8 * #(D i j) + m ≤ 92 + #H + 2*L i j) →
  C = N u ∩ N v → X = D u v → Y = D v u →
  Z = (insert u (insert v (N u ∪ N v)))ᶜ →
  #C+k = 9 → #X = k → #Y = k → #Z+k = 12 →
  (∀ T ⊆ Z, ind T → #T ≤ 6) →
  (∀ i ∈ Z, t i Z + t i C + t i X + t i Y = d i ∧ t i X + t i Y ≤ k) →
  (∀ x ∈ C, t x Z + 2 = d x ∧
    ∀ i ∈ Z, ¬ F.Adj i x → ∃ j ∈ Z, F.Adj i j ∧ F.Adj x j) →
  (∑ i ∈ Z, t i Z) = 2*b →
  m + b = 18 + L u v + (∑ i ∈ Z, d i) →
  L u v + p = k*k → p ≤ 1 →
  K + m + (∑ i ∈ Z, (8-d i)) = 94 + #(Z ∩ H) →
  K + 20 + L u v = b + 8*k → K + 40 ≤ 2*b + 8*k →
  h ≤ g → side v X Y g → side u Y X h → False

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H C X Y Z : Finset (Fin 23)) (u v : Fin 23) (b p K g h : ℕ),
  let k : ℕ := 4
  let N x := F.neighborFinset x
  let d x := F.degree x
  let m := F.edgeFinset.card
  let ind (A : Finset (Fin 23)) := ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y
  let t x (A : Finset (Fin 23)) := #(N x ∩ A)
  let D i j := N i \ N j
  let L i j := ∑ x ∈ D i j, t x (D j i)
  let η := 2*k - 9
  let side w (P Q : Finset (Fin 23)) (r : ℕ) :=
    (∑ x ∈ N w, d x) + 20 + (r+η) = m ∧
    b + (∑ i ∈ Z, t i P) + k = 20 + (r+η) ∧
    K = r+η + (∑ x ∈ P, (8-d x)) ∧
    (∀ x ∈ P, d x ≤ 8 ∧ 1 ≤ t x Q ∧ t x Z + t x Q + 1 = d x) ∧
    2*(∑ x ∈ P, (4-t x Q)) ≤ K ∧
    (∀ z ∈ Z, d z = 9 → t z Z + t z P ≤ k) ∧
    (∀ T ⊆ Z, ind T → (∑ i ∈ T, (d i - 2*t i (N w))) ≤ r) ∧
    (∀ z, 2*(t z P * (4+t z Q-k)) +
      (∑ i ∈ N z ∩ Z, (d i - 2*t i (N w))) ≤ K) ∧
    (∀ T ⊆ Z, (∑ i ∈ T, d i) + (∑ x ∈ C, (2*t x T-t x Z)) + 2*k ≤
      r+η + 9 + 2*(∑ i ∈ T, t i (N w)) + (∑ i ∈ T, t i T))
  F.CliqueFree 3 → 88 ≤ m →
  (∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) →
  (∀ x, 3 ≤ d x ∧ d x ≤ 9) →
  (∀ S : Finset (Fin 23), (∑ x ∈ S, t x Sᶜ) + 20 ≤ m) →
  (∀ I, ind I → #I ≤ 9) →
  (∀ x, x ∈ H ↔ d x = 9) → ind H → 9 * #H + 20 ≤ m → #H ≤ 8 →
  u ∈ H → v ∈ H → u ≠ v →
  (∀ i ∈ H, ∀ j ∈ H, #(D i j) ≤ k) →
  (∀ i ∈ H, ∀ j ∈ H, #(D i j) = k → L u v ≤ L i j) →
  (∀ i ∈ H, ∀ j ∈ H, 8 * #(D i j) + m ≤ 92 + #H + 2*L i j) →
  C = N u ∩ N v → X = D u v → Y = D v u →
  Z = (insert u (insert v (N u ∪ N v)))ᶜ →
  #C+k = 9 → #X = k → #Y = k → #Z+k = 12 →
  (∀ T ⊆ Z, ind T → #T ≤ 6) →
  (∀ i ∈ Z, t i Z + t i C + t i X + t i Y = d i ∧ t i X + t i Y ≤ k) →
  (∀ x ∈ C, t x Z + 2 = d x ∧
    ∀ i ∈ Z, ¬ F.Adj i x → ∃ j ∈ Z, F.Adj i j ∧ F.Adj x j) →
  (∑ i ∈ Z, t i Z) = 2*b →
  m + b = 18 + L u v + (∑ i ∈ Z, d i) →
  L u v + p = k*k → p ≤ 5 →
  K + m + (∑ i ∈ Z, (8-d i)) = 94 + #(Z ∩ H) →
  K + 20 + L u v = b + 8*k → K + 40 ≤ 2*b + 8*k →
  h ≤ g → side v X Y g → side u Y X h → False

def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H C X Y Z : Finset (Fin 23)) (u v : Fin 23) (b p K g h : ℕ),
  let k : ℕ := 5
  let N x := F.neighborFinset x
  let d x := F.degree x
  let m := F.edgeFinset.card
  let ind (A : Finset (Fin 23)) := ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y
  let t x (A : Finset (Fin 23)) := #(N x ∩ A)
  let D i j := N i \ N j
  let L i j := ∑ x ∈ D i j, t x (D j i)
  let η := 2*k - 9
  let side w (P Q : Finset (Fin 23)) (r : ℕ) :=
    (∑ x ∈ N w, d x) + 20 + (r+η) = m ∧
    b + (∑ i ∈ Z, t i P) + k = 20 + (r+η) ∧
    K = r+η + (∑ x ∈ P, (8-d x)) ∧
    (∀ x ∈ P, d x ≤ 8 ∧ 1 ≤ t x Q ∧ t x Z + t x Q + 1 = d x) ∧
    2*(∑ x ∈ P, (4-t x Q)) ≤ K ∧
    (∀ z ∈ Z, d z = 9 → t z Z + t z P ≤ k) ∧
    (∀ T ⊆ Z, ind T → (∑ i ∈ T, (d i - 2*t i (N w))) ≤ r) ∧
    (∀ z, 2*(t z P * (4+t z Q-k)) +
      (∑ i ∈ N z ∩ Z, (d i - 2*t i (N w))) ≤ K) ∧
    (∀ T ⊆ Z, (∑ i ∈ T, d i) + (∑ x ∈ C, (2*t x T-t x Z)) + 2*k ≤
      r+η + 9 + 2*(∑ i ∈ T, t i (N w)) + (∑ i ∈ T, t i T))
  F.CliqueFree 3 → 88 ≤ m →
  (∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) →
  (∀ x, 3 ≤ d x ∧ d x ≤ 9) →
  (∀ S : Finset (Fin 23), (∑ x ∈ S, t x Sᶜ) + 20 ≤ m) →
  (∀ I, ind I → #I ≤ 9) →
  (∀ x, x ∈ H ↔ d x = 9) → ind H → 9 * #H + 20 ≤ m → #H ≤ 8 →
  u ∈ H → v ∈ H → u ≠ v →
  (∀ i ∈ H, ∀ j ∈ H, #(D i j) ≤ k) →
  (∀ i ∈ H, ∀ j ∈ H, #(D i j) = k → L u v ≤ L i j) →
  (∀ i ∈ H, ∀ j ∈ H, 8 * #(D i j) + m ≤ 92 + #H + 2*L i j) →
  C = N u ∩ N v → X = D u v → Y = D v u →
  Z = (insert u (insert v (N u ∪ N v)))ᶜ →
  #C+k = 9 → #X = k → #Y = k → #Z+k = 12 →
  (∀ T ⊆ Z, ind T → #T ≤ 6) →
  (∀ i ∈ Z, t i Z + t i C + t i X + t i Y = d i ∧ t i X + t i Y ≤ k) →
  (∀ x ∈ C, t x Z + 2 = d x ∧
    ∀ i ∈ Z, ¬ F.Adj i x → ∃ j ∈ Z, F.Adj i j ∧ F.Adj x j) →
  (∑ i ∈ Z, t i Z) = 2*b →
  m + b = 18 + L u v + (∑ i ∈ Z, d i) →
  L u v + p = k*k → p ≤ 10 →
  K + m + (∑ i ∈ Z, (8-d i)) = 94 + #(Z ∩ H) →
  K + 20 + L u v = b + 8*k → K + 40 ≤ 2*b + 8*k →
  h ≤ g → side v X Y g → side u Y X h → False

def H4 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H C X Y Z : Finset (Fin 23)) (u v : Fin 23) (b p K g h : ℕ),
  let k : ℕ := 6
  let N x := F.neighborFinset x
  let d x := F.degree x
  let m := F.edgeFinset.card
  let ind (A : Finset (Fin 23)) := ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y
  let t x (A : Finset (Fin 23)) := #(N x ∩ A)
  let D i j := N i \ N j
  let L i j := ∑ x ∈ D i j, t x (D j i)
  let η := 2*k - 9
  let side w (P Q : Finset (Fin 23)) (r : ℕ) :=
    (∑ x ∈ N w, d x) + 20 + (r+η) = m ∧
    b + (∑ i ∈ Z, t i P) + k = 20 + (r+η) ∧
    K = r+η + (∑ x ∈ P, (8-d x)) ∧
    (∀ x ∈ P, d x ≤ 8 ∧ 1 ≤ t x Q ∧ t x Z + t x Q + 1 = d x) ∧
    2*(∑ x ∈ P, (4-t x Q)) ≤ K ∧
    (∀ z ∈ Z, d z = 9 → t z Z + t z P ≤ k) ∧
    (∀ T ⊆ Z, ind T → (∑ i ∈ T, (d i - 2*t i (N w))) ≤ r) ∧
    (∀ z, 2*(t z P * (4+t z Q-k)) +
      (∑ i ∈ N z ∩ Z, (d i - 2*t i (N w))) ≤ K) ∧
    (∀ T ⊆ Z, (∑ i ∈ T, d i) + (∑ x ∈ C, (2*t x T-t x Z)) + 2*k ≤
      r+η + 9 + 2*(∑ i ∈ T, t i (N w)) + (∑ i ∈ T, t i T))
  F.CliqueFree 3 → 88 ≤ m →
  (∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) →
  (∀ x, 3 ≤ d x ∧ d x ≤ 9) →
  (∀ S : Finset (Fin 23), (∑ x ∈ S, t x Sᶜ) + 20 ≤ m) →
  (∀ I, ind I → #I ≤ 9) →
  (∀ x, x ∈ H ↔ d x = 9) → ind H → 9 * #H + 20 ≤ m → #H ≤ 8 →
  u ∈ H → v ∈ H → u ≠ v →
  (∀ i ∈ H, ∀ j ∈ H, #(D i j) ≤ k) →
  (∀ i ∈ H, ∀ j ∈ H, #(D i j) = k → L u v ≤ L i j) →
  (∀ i ∈ H, ∀ j ∈ H, 8 * #(D i j) + m ≤ 92 + #H + 2*L i j) →
  C = N u ∩ N v → X = D u v → Y = D v u →
  Z = (insert u (insert v (N u ∪ N v)))ᶜ →
  #C+k = 9 → #X = k → #Y = k → #Z+k = 12 →
  (∀ T ⊆ Z, ind T → #T ≤ 6) →
  (∀ i ∈ Z, t i Z + t i C + t i X + t i Y = d i ∧ t i X + t i Y ≤ k) →
  (∀ x ∈ C, t x Z + 2 = d x ∧
    ∀ i ∈ Z, ¬ F.Adj i x → ∃ j ∈ Z, F.Adj i j ∧ F.Adj x j) →
  (∑ i ∈ Z, t i Z) = 2*b →
  m + b = 18 + L u v + (∑ i ∈ Z, d i) →
  L u v + p = k*k → p ≤ 17 →
  K + m + (∑ i ∈ Z, (8-d i)) = 94 + #(Z ∩ H) →
  K + 20 + L u v = b + 8*k → K + 40 ≤ 2*b + 8*k →
  h ≤ g → side v X Y g → side u Y X h → False

variable {F : SimpleGraph (Fin 23)} [DecidableRel F.Adj]
  {A B C H I J R S T U V X Y Z P Q W : Finset (Fin 23)}
  {g h k n b p q e m a : ℕ} {u v x y z i j t r s w : Fin 23}

lemma single_independent (F : SimpleGraph (Fin 23)) (z : Fin 23) :
    ∀ x ∈ ({z} : Finset (Fin 23)), ∀ y ∈ ({z} : Finset (Fin 23)), ¬ F.Adj x y := by
  intro x hx y hy
  rw [mem_singleton.mp hx,mem_singleton.mp hy]
  exact F.loopless.irrefl z

/- In the next inequality for cuts with prescribed sides the two internal sums count
   each edge twice. Equality forces all unassigned vertices to form an
   independent set, provided adjacent vertices cannot both have degree nine. -/
lemma pinned_cost (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (top : ∀ x, F.degree x ≤ 9) (d : Disjoint X Y) :
    40 ≤ (∑ x ∈ X, (F.neighborFinset x ∩ X).card) +
      (∑ y ∈ Y, (F.neighborFinset y ∩ Y).card) + 8*((X ∪ Y)ᶜ).card := by
  have b : (∑ x ∈ (X ∪ Y)ᶜ, F.degree x / 2) ≤ ∑ _x ∈ (X ∪ Y)ᶜ, 4 :=
    sum_le_sum fun x _ => by have := top x; omega
  rw [sum_const,smul_eq_mul] at b
  have := pinned F bad X Y d
  omega

lemma extend_cost (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (top : ∀ x, F.degree x ≤ 9) (d : Disjoint X Y)
    (out : T ⊆ (X ∪ Y)ᶜ) (ind : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) :
    40 + 8*T.card ≤ (∑ x ∈ X, (F.neighborFinset x ∩ X).card) +
      (∑ y ∈ Y, (F.neighborFinset y ∩ Y).card) + 8*((X ∪ Y)ᶜ).card +
      2 * ∑ z ∈ T, (F.neighborFinset z ∩ X).card := by
  have dx : Disjoint T X :=
    disjoint_left.mpr fun _ h h' => mem_compl.mp (out h) (mem_union.mpr (Or.inl h'))
  have dy : Disjoint T Y :=
    disjoint_left.mpr fun _ h h' => mem_compl.mp (out h) (mem_union.mpr (Or.inr h'))
  have cover : (T ∪ X ∪ Y)ᶜ = (X ∪ Y)ᶜ \ T := by
    ext z
    simp only [mem_compl,mem_union,mem_sdiff]
    tauto
  have b := pinned_cost bad top (disjoint_union_left.mpr ⟨dy,d⟩)
  rw [inside_join F T X dx,inside_zero F T ind,cover,card_sdiff_of_subset out] at b
  have := card_le_card out
  omega

lemma tight_cost (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (top : ∀ x, F.degree x ≤ 9)
    (hi : ∀ x y, F.degree x = 9 → F.degree y = 9 → ¬ F.Adj x y)
    (d : Disjoint X Y)
    (fee : (∑ x ∈ X, (F.neighborFinset x ∩ X).card) +
      (∑ y ∈ Y, (F.neighborFinset y ∩ Y).card) + 8*((X ∪ Y)ᶜ).card ≤ 40) :
    ∀ x ∈ (X ∪ Y)ᶜ, ∀ y ∈ (X ∪ Y)ᶜ, ¬ F.Adj x y := by
  let Q := (X ∪ Y)ᶜ
  have full (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) (e : F.Adj x y) : F.degree x = 9 := by
    have single := single_independent F x
    have a := extend_cost bad top d (singleton_subset_iff.mpr hx) single
    have b := extend_cost bad top d.symm
      (singleton_subset_iff.mpr (show x ∈ (Y ∪ X)ᶜ by rw [union_comm]; exact hx)) single
    rw [union_comm Y X] at b
    rw [card_singleton,sum_singleton] at a b
    have c := three_count F X Y (X ∪ Y)ᶜ d rfl x
    have p : 0 < (F.neighborFinset x ∩ (X ∪ Y)ᶜ).card :=
      card_pos.mpr ⟨y,mem_inter.mpr ⟨(F.mem_neighborFinset x y).mpr e,hy⟩⟩
    have := top x
    omega
  intro x hx y hy e
  exact hi x y (full x hx y hy e) (full y hy x hx e.symm) e

lemma high_part (tf : F.CliqueFree 3) (side : X = F.neighborFinset u \ F.neighborFinset v) :
    ∀ x ∈ {v} ∪ X, ∀ y ∈ {v} ∪ X, ¬ F.Adj x y := by
  have miss (x) (hx : x ∈ X) : ¬ F.Adj v x := by
    rw [side] at hx
    exact fun e => (mem_sdiff.mp hx).2 ((F.mem_neighborFinset _ _).mpr e)
  intro x hx y hy
  rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
  · exact single_independent F v x a y b
  · rw [mem_singleton.mp a]
    exact miss y b
  · rw [mem_singleton.mp b]
    exact fun e => miss x a e.symm
  rw [side] at a b
  exact independent_neighbors F tf u x (mem_sdiff.mp a).1 y (mem_sdiff.mp b).1

lemma pair_populations (du : F.degree u = 9) (dv : F.degree v = 9)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u) :
    (F.neighborFinset u ∩ F.neighborFinset v).card + X.card = 9 ∧ Y.card = X.card := by
  have a := card_inter_add_card_sdiff (F.neighborFinset u) (F.neighborFinset v)
  have b := card_inter_add_card_sdiff (F.neighborFinset v) (F.neighborFinset u)
  rw [← side,card_neighborFinset_eq_degree,du] at a
  rw [← rev,card_neighborFinset_eq_degree,dv,inter_comm] at b
  exact ⟨a,by omega⟩

lemma pair_divide (uv : u ≠ v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ) :
    Disjoint ({v} ∪ X) ({u} ∪ F.neighborFinset v) ∧
    Z = ({v} ∪ X ∪ ({u} ∪ F.neighborFinset v))ᶜ ∧
    (∀ z ∈ Z, ¬ F.Adj z v) := by
  subst X
  subst Z
  refine ⟨disjoint_left.mpr ?_,?_,?_⟩
  · intro z hz h
    rcases mem_union.mp hz with a|a <;> rcases mem_union.mp h with b|b
    · exact uv ((mem_singleton.mp b).symm.trans (mem_singleton.mp a))
    · rw [mem_singleton.mp a] at b
      exact F.notMem_neighborFinset_self _ b
    · rw [mem_singleton.mp b] at a
      exact F.notMem_neighborFinset_self _ (mem_sdiff.mp a).1
    exact (mem_sdiff.mp a).2 b
  · ext z
    simp only [mem_compl,mem_insert,mem_sdiff,mem_union,mem_singleton]
    tauto
  intro z hz e
  exact mem_compl.mp hz (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
    (mem_union.mpr (Or.inr ((F.mem_neighborFinset v z).mpr e.symm)))))))

lemma pair_size (du : F.degree u = 9) (dv : F.degree v = 9) (uv : u ≠ v) (far : ¬ F.Adj u v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ) :
    Z.card + X.card = 12 := by
  obtain ⟨dis,parts,_⟩ := pair_divide uv side out
  have vn : v ∉ X := by
    rw [side]
    exact fun h => far ((F.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1)
  have un : u ∉ F.neighborFinset v := fun h =>
    far ((F.mem_neighborFinset _ _).mp h).symm
  rw [parts,card_compl,Fintype.card_fin,card_union_of_disjoint dis,
    card_union_of_disjoint (disjoint_singleton_left.mpr vn),
    card_union_of_disjoint (disjoint_singleton_left.mpr un),
    card_singleton,card_singleton,card_neighborFinset_eq_degree,dv]
  have h := (pair_populations (Y := F.neighborFinset v \ F.neighborFinset u) du dv side rfl).1
  omega

lemma exclusive_pin (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (top : ∀ x, F.degree x ≤ 9)
    (hi : ∀ x y, F.degree x = 9 → F.degree y = 9 → ¬ F.Adj x y)
    (du : F.degree u = 9) (dv : F.degree v = 9) (uv : u ≠ v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (sub : T ⊆ Z) (ind : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y)
    (light : ∀ x ∈ T, (F.neighborFinset x ∩ X).card ≤ 3) :
    5*X.card + T.card ≤ 37 ∧
      (5*X.card + T.card = 37 → ∀ i ∈ Z \ T, ∀ j ∈ Z \ T, ¬ F.Adj i j) := by
  let A := {v} ∪ X
  let B := {u} ∪ F.neighborFinset v
  have far := hi u v du dv
  have n := pair_size du dv uv far side out
  have hx := (pair_populations (Y := F.neighborFinset v \ F.neighborFinset u) du dv side rfl).1
  obtain ⟨dis,parts,miss⟩ := pair_divide uv side out
  have outside : T ⊆ (A ∪ B)ᶜ := by
    have r : Z = (A ∪ B)ᶜ := parts
    rwa [← r]
  have dx : Disjoint T A :=
    disjoint_left.mpr fun _ h h' => mem_compl.mp (outside h) (mem_union.mpr (Or.inl h'))
  have dy : Disjoint T B :=
    disjoint_left.mpr fun _ h h' => mem_compl.mp (outside h) (mem_union.mpr (Or.inr h'))
  have d : Disjoint (T ∪ A) B := disjoint_union_left.mpr ⟨dy,dis⟩
  have remaining : (T ∪ A ∪ B)ᶜ = Z \ T := by
    have r : Z = (A ∪ B)ᶜ := parts
    rw [r]
    ext i
    simp only [mem_compl,mem_sdiff,mem_union]
    tauto
  have fee : (∑ i ∈ T ∪ A, (F.neighborFinset i ∩ (T ∪ A)).card) ≤ 6*T.card := by
    have a : (∑ i ∈ T, (F.neighborFinset i ∩ A).card) ≤ ∑ _i ∈ T, 3 := by
      refine sum_le_sum fun i h => ?_
      have e : F.neighborFinset i ∩ A = F.neighborFinset i ∩ X := by
        ext j
        simp only [A,mem_inter,mem_union,mem_singleton]
        have ne : j = v → j ∉ F.neighborFinset i := by
          intro h' q
          rw [h'] at q
          exact miss i (sub h) ((F.mem_neighborFinset _ _).mp q)
        tauto
      rw [e]
      exact light i h
    rw [sum_const,smul_eq_mul] at a
    rw [inside_join F T A dx,inside_zero F T ind,inside_zero F A (high_part tf side)]
    omega
  have cost : (∑ i ∈ B, (F.neighborFinset i ∩ B).card) + 2*X.card = 18 := by
    have dr : Disjoint {u} (F.neighborFinset v) :=
      disjoint_singleton_left.mpr fun h => far ((F.mem_neighborFinset _ _).mp h).symm
    dsimp only [B]
    rw [inside_join F _ _ dr,inside_zero F _ (single_independent F u),
      inside_zero F _ (independent_neighbors F tf v),sum_singleton]
    omega
  have num : ((T ∪ A ∪ B)ᶜ).card + T.card = Z.card := by
    rw [remaining,card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]
  have w := pinned_cost bad top d
  refine ⟨by omega,fun t => ?_⟩
  rw [← remaining]
  exact tight_cost bad top hi d (by omega)

omit [DecidableRel F.Adj] in
lemma one_if_cover (size : Z.card = 5)
    (small : ∀ T ⊆ Z \ U, (∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) →
      T.card ≤ 2 ∧ (T.card = 2 → ∀ x ∈ Z \ T, ∀ y ∈ Z \ T, ¬ F.Adj x y))
    (other : ∀ T ⊆ Z \ V, (∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) →
      T.card ≤ 2 ∧ (T.card = 2 → ∀ x ∈ Z \ T, ∀ y ∈ Z \ T, ¬ F.Adj x y))
    (sub : T ⊆ Z \ U) (ind : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y)
    (cover : V ⊆ T) : T.card ≤ 1 := by
  obtain ⟨le,tight⟩ := small T sub ind
  by_contra! h
  have two := tight (by omega)
  have cut : Z \ T ⊆ Z \ V := fun _ hz =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun v => (mem_sdiff.mp hz).2 (cover v)⟩
  have t : T ⊆ Z := fun _ ht => (mem_sdiff.mp (sub ht)).1
  have a := (other _ cut two).1
  rw [card_sdiff_of_subset t] at a
  omega

lemma five_points (tf : F.CliqueFree 3) (size : Z.card = 5)
    (us : U ⊆ Z) (vs : V ⊆ Z) (sep : Disjoint U V)
    (iu : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y) (iv : ∀ x ∈ V, ∀ y ∈ V, ¬ F.Adj x y)
    (small : ∀ T ⊆ Z \ U, (∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) →
      T.card ≤ 2 ∧ (T.card = 2 → ∀ x ∈ Z \ T, ∀ y ∈ Z \ T, ¬ F.Adj x y))
    (other : ∀ T ⊆ Z \ V, (∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) →
      T.card ≤ 2 ∧ (T.card = 2 → ∀ x ∈ Z \ T, ∀ y ∈ Z \ T, ¬ F.Adj x y)) : False := by
  have zu : U ⊆ Z \ V := fun _ h => mem_sdiff.mpr ⟨us h,disjoint_left.mp sep h⟩
  have zv : V ⊆ Z \ U := fun _ h => mem_sdiff.mpr ⟨vs h,disjoint_left.mp sep.symm h⟩
  have cu := one_if_cover size other small zu iu (Subset.refl _)
  have cv := one_if_cover size small other zv iv (Subset.refl _)
  have many : 4 ≤ (Z \ U).card := by rw [card_sdiff_of_subset us]; omega
  have one : ∃ t ∈ Z \ U, V ⊆ {t} := by
    by_cases h : V.Nonempty
    · obtain ⟨t,eq⟩ := card_eq_one.mp (Nat.le_antisymm cv (card_pos.mpr h))
      exact ⟨t,zv (by rw [eq]; exact mem_singleton_self _),eq.subset⟩
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (Z \ U).card by omega)
    exact ⟨t,ht,fun x hx => False.elim (h ⟨x,hx⟩)⟩
  obtain ⟨t,ht,cover⟩ := one
  let R := (Z \ U).erase t
  have adj : R ⊆ F.neighborFinset t := by
    intro x hx
    obtain ⟨ne,hx'⟩ := mem_erase.mp hx
    refine (F.mem_neighborFinset t x).mpr ?_
    by_contra no
    have ind : ∀ i ∈ ({x,t} : Finset (Fin 23)), ∀ j ∈ ({x,t} : Finset (Fin 23)), ¬ F.Adj i j := by
      intro i hi j hj
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact F.loopless.irrefl _
      · exact fun e => no e.symm
      · exact no
      exact F.loopless.irrefl _
    have a := one_if_cover size small other
      (insert_subset hx' (singleton_subset_iff.mpr ht)) ind
      (fun z hz => mem_insert.mpr (Or.inr (cover hz)))
    rw [card_insert_of_notMem (by simpa using ne : x ∉ ({t} : Finset (Fin 23))),
      card_singleton] at a
    omega
  have a := (small R (erase_subset _ _) (fun x hx y hy =>
    independent_neighbors F tf t x (adj hx) y (adj hy))).1
  dsimp only [R] at a
  rw [card_erase_of_mem ht] at a
  omega

lemma exclusive_count (tf : F.CliqueFree 3)
    (hall : ∀ T ⊆ X, T.card ≤ (Y ∩ T.biUnion (fun x => F.neighborFinset x)).card)
    (z : Fin 23) :
    (F.neighborFinset z ∩ X).card + (F.neighborFinset z ∩ Y).card ≤ Y.card := by
  let T := F.neighborFinset z ∩ X
  let R := Y ∩ T.biUnion (fun x => F.neighborFinset x)
  have no : Disjoint R (F.neighborFinset z ∩ Y) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨x,hx,e⟩ := mem_biUnion.mp (mem_inter.mp hy).2
    exact independent_neighbors F tf z x (mem_inter.mp hx).1 y
      (mem_inter.mp hy').1 ((F.mem_neighborFinset x y).mp e)
  refine (Nat.add_le_add_right (hall T inter_subset_right) _).trans ?_
  rw [← card_union_of_disjoint no]
  exact card_le_card (union_subset inter_subset_left inter_subset_right)

lemma four_hits_separate (tf : F.CliqueFree 3) (side : X.card = 7) :
    ∀ x ∈ Z.filter (fun z => 4 ≤ (F.neighborFinset z ∩ X).card),
      ∀ y ∈ Z.filter (fun z => 4 ≤ (F.neighborFinset z ∩ X).card), ¬ F.Adj x y := by
  intro x hx y hy e
  have a := (mem_filter.mp hx).2
  have b := (mem_filter.mp hy).2
  have := meet_bound F tf X e
  omega

lemma left_over (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (top : ∀ x, F.degree x ≤ 9)
    (hi : ∀ x y, F.degree x = 9 → F.degree y = 9 → ¬ F.Adj x y)
    (du : F.degree u = 9) (dv : F.degree v = 9) (uv : u ≠ v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (seven : X.card = 7) :
    ∀ T ⊆ Z \ Z.filter (fun z => 4 ≤ (F.neighborFinset z ∩ X).card),
      (∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) →
        T.card ≤ 2 ∧ (T.card = 2 → ∀ i ∈ Z \ T, ∀ j ∈ Z \ T, ¬ F.Adj i j) := by
  intro T sub ind
  have small : T ⊆ Z := fun _ h => (mem_sdiff.mp (sub h)).1
  have light (i) (h : i ∈ T) : (F.neighborFinset i ∩ X).card ≤ 3 :=
    Nat.le_of_not_gt fun f => (mem_sdiff.mp (sub h)).2 (mem_filter.mpr ⟨small h,f⟩)
  obtain ⟨a,b⟩ := exclusive_pin tf bad top hi du dv uv side out small ind light
  exact ⟨by omega,fun _ => b (by omega)⟩

lemma separation_six (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (top : ∀ x, F.degree x ≤ 9)
    (hi : ∀ x y, F.degree x = 9 → F.degree y = 9 → ¬ F.Adj x y)
    (du : F.degree u = 9) (dv : F.degree v = 9) (uv : u ≠ v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (hall : ∀ T ⊆ X, T.card ≤ (Y ∩ T.biUnion (fun x => F.neighborFinset x)).card) : X.card ≤ 6 := by
  let Z := (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ
  have flip : Z = (insert v (insert u (F.neighborFinset v ∪ F.neighborFinset u)))ᶜ := by
    rw [union_comm,insert_comm]
  have cut := exclusive_pin tf bad top hi du dv uv side (show Z = _ from rfl)
    (empty_subset _) (by simp) (by simp)
  have t := cut.1
  by_contra! contra
  have a : X.card = 7 := by omega
  have b : Y.card = 7 := (pair_populations du dv side rev).2.trans a
  have size := pair_size du dv uv (hi u v du dv) side (show Z = _ from rfl)
  let U := Z.filter fun z => 4 ≤ (F.neighborFinset z ∩ X).card
  let V := Z.filter fun z => 4 ≤ (F.neighborFinset z ∩ Y).card
  have d : Disjoint U V := by
    refine disjoint_left.mpr fun z h h' => ?_
    have l := (mem_filter.mp h).2
    have r := (mem_filter.mp h').2
    have := exclusive_count tf hall z
    omega
  exact five_points tf (show Z.card = 5 by omega) (filter_subset _ _) (filter_subset _ _) d
    (four_hits_separate tf a) (four_hits_separate tf b)
    (left_over tf bad top hi du dv uv side rfl a)
    (left_over tf bad top hi dv du uv.symm rev flip b)

lemma share_split (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v) :
    Disjoint C X ∧ F.neighborFinset u = C ∪ X := by
  rw [shared,side]
  refine ⟨disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2,?_⟩
  ext i
  simp only [mem_union,mem_inter,mem_sdiff]
  tauto

lemma reverse_zone (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ) :
    Z = (insert v (insert u (F.neighborFinset v ∪ F.neighborFinset u)))ᶜ := by
  rw [out,insert_comm,union_comm]

lemma sum_zones (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (f : Fin 23 → ℕ) :
    (∑ i ∈ Z, f i) + (∑ i ∈ C, f i) + (∑ i ∈ X, f i) + (∑ i ∈ Y, f i) +
      f u + f v = ∑ i, f i := by
  obtain ⟨d,r,_⟩ := pair_divide uv side out
  have vn : v ∉ X := by
    rw [side]
    exact fun h => far ((F.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1)
  have un : u ∉ F.neighborFinset v := fun h =>
    far ((F.mem_neighborFinset _ _).mp h).symm
  obtain ⟨cy,split⟩ := share_split (shared.trans (inter_comm _ _)) rev
  have total := sum_add_sum_compl ({v} ∪ X ∪ ({u} ∪ F.neighborFinset v)) f
  rw [← r,sum_union d,sum_union (disjoint_singleton_left.mpr vn),
    sum_union (disjoint_singleton_left.mpr un),sum_singleton,sum_singleton,split,sum_union cy]
    at total
  omega

lemma vertex_zones (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (z : Fin 23) :
    (F.neighborFinset z ∩ Z).card + (F.neighborFinset z ∩ C).card +
      (F.neighborFinset z ∩ X).card + (F.neighborFinset z ∩ Y).card +
      (if F.Adj z u then 1 else 0) + (if F.Adj z v then 1 else 0) = F.degree z := by
  let f (i : Fin 23) := if F.Adj z i then 1 else 0
  have w (T : Finset (Fin 23)) : (∑ i ∈ T, f i) = (F.neighborFinset z ∩ T).card := by
    have e : T.filter (F.Adj z) = F.neighborFinset z ∩ T := by
      ext i
      simp [and_comm]
    simp only [f,← sum_filter,sum_const,e,smul_eq_mul,mul_one]
  have h := sum_zones uv far shared side rev out f
  rw [w Z,w C,w X,w Y,w univ,inter_univ,card_neighborFinset_eq_degree] at h
  exact h

lemma hit_split (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (z : Fin 23) :
    (F.neighborFinset z ∩ F.neighborFinset u).card =
      (F.neighborFinset z ∩ C).card + (F.neighborFinset z ∩ X).card := by
  obtain ⟨d,r⟩ := share_split shared side
  rw [r,inter_union_distrib_left,card_union_of_disjoint
    (d.mono inter_subset_right inter_subset_right)]

lemma outside_zones (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (i : Fin 23) (hz : i ∈ Z) :
    (F.neighborFinset i ∩ Z).card + (F.neighborFinset i ∩ C).card +
      (F.neighborFinset i ∩ X).card + (F.neighborFinset i ∩ Y).card = F.degree i := by
  have nv := (pair_divide uv side out).2.2 i hz
  have nu := (pair_divide uv.symm rev (reverse_zone out)).2.2 i hz
  have h := vertex_zones uv far shared side rev out i
  rw [if_neg nu,if_neg nv] at h
  exact h

lemma column_exclusive (tf : F.CliqueFree 3)
    (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (x : Fin 23) (hx : x ∈ X) :
    (F.neighborFinset x ∩ Z).card + (F.neighborFinset x ∩ Y).card + 1 = F.degree x ∧
      (F.neighborFinset x ∩ F.neighborFinset v).card =
        (F.neighborFinset x ∩ Y).card := by
  have a : F.Adj x u :=
    ((F.mem_neighborFinset u x).mp (mem_sdiff.mp (side ▸ hx)).1).symm
  have n : ¬ F.Adj x v :=
    fun e => (mem_sdiff.mp (side ▸ hx)).2 ((F.mem_neighborFinset v x).mpr e.symm)
  have w := vertex_zones uv far shared side rev out x
  rw [if_pos a,if_neg n] at w
  have zero := hit_split shared side x
  rw [disjoint_iff_inter_eq_empty.mp (disj_edge F tf a),card_empty] at zero
  have y := hit_split (shared.trans (inter_comm _ _)) rev x
  omega

lemma column_shared (tf : F.CliqueFree 3)
    (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (x : Fin 23) (hx : x ∈ C) :
    (F.neighborFinset x ∩ Z).card + 2 = F.degree x ∧
      F.neighborFinset x ⊆ insert u (insert v Z) := by
  have a : F.Adj x u :=
    ((F.mem_neighborFinset u x).mp (mem_inter.mp (shared ▸ hx)).1).symm
  have b : F.Adj x v :=
    ((F.mem_neighborFinset v x).mp (mem_inter.mp (shared ▸ hx)).2).symm
  have w := vertex_zones uv far shared side rev out x
  rw [if_pos a,if_pos b] at w
  have zero := hit_split shared side x
  have zero' := hit_split (shared.trans (inter_comm _ _)) rev x
  rw [disjoint_iff_inter_eq_empty.mp (disj_edge F tf a),card_empty] at zero
  rw [disjoint_iff_inter_eq_empty.mp (disj_edge F tf b),card_empty] at zero'
  refine ⟨by omega,?_⟩
  intro i hi
  by_cases iu : i = u
  · exact mem_insert.mpr (Or.inl iu)
  by_cases iv : i = v
  · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl iv)))
  refine mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr ?_)))
  rw [out]
  refine mem_compl.mpr fun h => ?_
  have e := (mem_insert.mp ((mem_insert.mp h).resolve_left iu)).resolve_left iv
  exact (mem_union.mp e).elim (disjoint_left.mp (disj_edge F tf a) hi)
    (disjoint_left.mp (disj_edge F tf b) hi)

lemma support_shared (tf : F.CliqueFree 3)
    (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (sat : ∀ i j, i ≠ j → ¬ F.Adj i j → ∃ z, F.Adj i z ∧ F.Adj j z)
    (x : Fin 23) (hx : x ∈ C) (i : Fin 23) (hi : i ∈ Z) (miss : ¬ F.Adj i x) :
    ∃ j ∈ Z, F.Adj i j ∧ F.Adj x j := by
  have a := (pair_divide uv side out).2.2 i hi
  have b := (pair_divide uv.symm rev (reverse_zone out)).2.2 i hi
  have ix : i ≠ x := by
    intro eq
    rw [eq] at a
    exact a ((F.mem_neighborFinset v x).mp (mem_inter.mp (shared ▸ hx)).2).symm
  obtain ⟨j,e,r⟩ := sat i x ix miss
  have s := (column_shared tf uv far shared side rev out x hx).2
    ((F.mem_neighborFinset x j).mpr r)
  refine ⟨j,?_,e,r⟩
  rcases mem_insert.mp s with h|p
  · exact False.elim (b (h ▸ e))
  exact (mem_insert.mp p).resolve_left fun h => a (h ▸ e)

omit [DecidableRel F.Adj] in
lemma add_isolated (i : Fin 23) (T : Finset (Fin 23))
    (ind : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y)
    (miss : ∀ x ∈ T, ¬ F.Adj x i) :
    ∀ x ∈ insert i T, ∀ y ∈ insert i T, ¬ F.Adj x y := by
  intro x hx y hy
  rcases mem_insert.mp hx with rfl|a <;> rcases mem_insert.mp hy with rfl|b
  · exact F.loopless.irrefl _
  · exact fun e => miss _ b e.symm
  · exact miss _ a
  exact ind _ a _ b

lemma zone_six (uv : u ≠ v) (far : ¬ F.Adj u v)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (wide : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 9)
    (avoid : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card = 9 → u ∉ I)
    (inside : T ⊆ Z) (ind : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) : T.card ≤ 6 := by
  have nv := (pair_divide uv (X := F.neighborFinset u \ F.neighborFinset v) rfl out).2.2
  have nu := (pair_divide uv.symm (X := F.neighborFinset v \ F.neighborFinset u)
    rfl (reverse_zone out)).2.2
  have ti := add_isolated v T ind (fun x hx => nv x (inside hx))
  have si := add_isolated u (insert v T) ti (by
    intro x h
    rcases mem_insert.mp h with rfl|p
    · exact fun e => far e.symm
    exact nu x (inside p))
  have uu : u ∉ insert v T := by
    intro h
    have := inside ((mem_insert.mp h).resolve_left uv)
    rw [out] at this
    exact mem_compl.mp this (mem_insert_self _ _)
  have vv : v ∉ T := by
    intro h
    have := inside h
    rw [out] at this
    exact mem_compl.mp this (mem_insert_of_mem (mem_insert_self _ _))
  have k := wide _ si
  have n : (insert u (insert v T)).card ≠ 9 := fun h =>
    avoid _ si h (mem_insert_self _ _)
  rw [card_insert_of_notMem uu,card_insert_of_notMem vv] at k n
  omega

lemma high_side (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (hz : z ∈ Z) (wide : (F.neighborFinset z \ F.neighborFinset v).card ≤ k) :
    (F.neighborFinset z ∩ Z).card + (F.neighborFinset z ∩ X).card ≤ k := by
  have a := outside_zones uv far shared side rev out z hz
  have b := hit_split (shared.trans (inter_comm _ _)) rev z
  have c := card_inter_add_card_sdiff (F.neighborFinset z) (F.neighborFinset v)
  rw [card_neighborFinset_eq_degree] at c
  omega

lemma choose_exclusive (high : ∀ x, x ∈ H ↔ F.degree x = 9)
    (hu : u ∈ H) (hv : v ∈ H) (size : (F.neighborFinset u \ F.neighborFinset v).card = k)
    (pos : 0 < k) :
    let diff (i j : Fin 23) := F.neighborFinset i \ F.neighborFinset j
    let links (i j : Fin 23) := ∑ x ∈ diff i j, (F.neighborFinset x ∩ diff j i).card
    ∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧ (diff a b).card = k ∧
      (∀ i ∈ H, ∀ j ∈ H, (diff i j).card = k → links a b ≤ links i j) ∧
      (∑ x ∈ diff b a, F.degree x) ≤ ∑ x ∈ diff a b, F.degree x := by
  intro diff links
  let P := (H ×ˢ H).filter fun z => (diff z.1 z.2).card = k
  have ne : P.Nonempty := ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,size⟩⟩
  obtain ⟨⟨a,b⟩,mem,tight⟩ := exists_min_image P (fun z => links z.1 z.2) ne
  obtain ⟨q,h⟩ := mem_filter.mp mem
  obtain ⟨ha,hb⟩ := mem_product.mp q
  change (diff a b).card = k at h
  have ab : a ≠ b := by
    rintro rfl
    simp [diff] at h
    omega
  have best (i) (hi : i ∈ H) (j) (hj : j ∈ H) (d : (diff i j).card = k) :
      links a b ≤ links i j :=
    tight (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,d⟩)
  rcases le_total (∑ x ∈ diff b a, F.degree x) (∑ x ∈ diff a b, F.degree x) with l|l
  · exact ⟨a,ha,b,hb,ab,h,best,l⟩
  have r := pair_populations (X := diff a b) (Y := diff b a)
    ((high a).mp ha) ((high b).mp hb) rfl rfl
  exact ⟨b,hb,a,ha,ab.symm,r.2.trans h,fun i hi j hj d =>
    (sum_flip F (diff b a) (diff a b)).trans_le (best i hi j hj d),l⟩

lemma gain_by_side (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (ind : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (gap : (∑ x ∈ A, F.degree x) + 20 + g = F.edgeFinset.card)
    (d : Disjoint T A) (ti : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) :
    (∑ x ∈ T, (F.degree x - 2 * (F.neighborFinset x ∩ A).card)) ≤ g := by
  have sub : T ⊆ Aᶜ := fun _ h => mem_compl.mpr (disjoint_left.mp d h)
  have f := gain_set F bad A Aᶜ ind (Subset.refl _) g gap T sub ti
  refine le_trans (sum_le_sum ?_) f
  intro i _
  have := card_inter_add_card_sdiff (F.neighborFinset i) A
  rw [sdiff_eq_inter_compl,card_neighborFinset_eq_degree] at this
  omega

lemma residual_gain (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (uv : u ≠ v) (far : ¬ F.Adj u v) (du : F.degree u = 9)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (gap : (∑ x ∈ F.neighborFinset v, F.degree x) + 20 + a = F.edgeFinset.card)
    (sub : T ⊆ Z) (ti : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) :
    (∑ x ∈ T, (F.degree x - 2 * (F.neighborFinset x ∩ F.neighborFinset v).card)) +
      (2*X.card-9) ≤ a := by
  have miss (x) (hx : x ∈ T) := (pair_divide uv.symm rev (reverse_zone out)).2.2 x (sub hx)
  have dis : Disjoint (insert u T) (F.neighborFinset v) := by
    refine disjoint_left.mpr fun x h hx => ?_
    have e := ((F.mem_neighborFinset v x).mp hx).symm
    rcases mem_insert.mp h with rfl|ht
    · exact far e
    exact (pair_divide uv side out).2.2 x (sub ht) e
  have ind : ∀ x ∈ insert u T, ∀ y ∈ insert u T, ¬ F.Adj x y := by
    intro x hx y hy
    rcases mem_insert.mp hx with rfl|a' <;> rcases mem_insert.mp hy with rfl|b'
    · exact F.loopless.irrefl _
    · exact fun e => miss _ b' e.symm
    · exact miss _ a'
    exact ti _ a' _ b'
  have r := gain_by_side bad (independent_neighbors F tf v) gap dis ind
  have cut : u ∉ T := by
    intro h
    have hu := sub h
    rw [out] at hu
    exact mem_compl.mp hu (mem_insert_self _ _)
  rw [sum_insert cut,du] at r
  have w := card_inter_add_card_sdiff (F.neighborFinset u) (F.neighborFinset v)
  rw [← side,card_neighborFinset_eq_degree,du] at w
  omega

lemma excess_sum (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (low : ∀ x ∈ X, F.degree x ≤ 8)
    (gap : (∑ x ∈ F.neighborFinset v, F.degree x) + 20 + a = F.edgeFinset.card) :
    2 * (∑ x ∈ X, (4 - (F.neighborFinset x ∩ F.neighborFinset v).card)) ≤
      a + ∑ x ∈ X, (8 - F.degree x) := by
  have dis : Disjoint X (F.neighborFinset v) := by
    rw [side]
    exact disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have ind : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y := by
    rw [side]
    exact fun x hx y hy =>
      independent_neighbors F tf u x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  have r := gain_by_side bad (independent_neighbors F tf v) gap dis ind
  refine le_trans ?_ (Nat.add_le_add_right r _)
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x hx => by have := low x hx; omega

lemma shared_sum (tf : F.CliqueFree 3)
    (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ) :
    (∑ x ∈ C, F.degree x) = (∑ i ∈ Z, (F.neighborFinset i ∩ C).card) + 2*C.card := by
  rw [sum_flip F Z C,mul_comm 2,← smul_eq_mul,← sum_const,← sum_add_distrib]
  exact sum_congr rfl fun x hx => (column_shared tf uv far shared side rev out x hx).1.symm

lemma exclusive_sum (tf : F.CliqueFree 3)
    (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ) :
    (∑ x ∈ X, F.degree x) = (∑ i ∈ Z, (F.neighborFinset i ∩ X).card) +
      (∑ x ∈ X, (F.neighborFinset x ∩ Y).card) + X.card := by
  have eq := sum_congr rfl fun x hx =>
    (column_exclusive tf uv far shared side rev out x hx).1
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_flip F X Z] at eq
  exact eq.symm

lemma counts_together (tf : F.CliqueFree 3)
    (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (du : F.degree u = 9) (dv : F.degree v = 9) :
    ∃ b : ℕ, (∑ i ∈ Z, (F.neighborFinset i ∩ Z).card) = 2*b ∧
      F.edgeFinset.card + b =
        18 + (∑ x ∈ X, (F.neighborFinset x ∩ Y).card) + (∑ i ∈ Z, F.degree i) := by
  have w := sum_zones uv far shared side rev out (fun i => F.degree i)
  rw [F.sum_degrees_eq_twice_card_edges,du,dv] at w
  have d := sum_congr rfl fun i hi => outside_zones uv far shared side rev out i hi
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib] at d
  have ca := shared_sum tf uv far shared side rev out
  have xa := exclusive_sum tf uv far shared side rev out
  have ya := exclusive_sum tf uv.symm (fun e => far e.symm)
    (shared.trans (inter_comm _ _)) rev side (reverse_zone out)
  rw [sum_flip F Y X] at ya
  obtain ⟨c,r⟩ := pair_populations du dv side rev
  rw [← shared] at c
  exact ⟨18 + (∑ x ∈ X, (F.neighborFinset x ∩ Y).card) + (∑ i ∈ Z, F.degree i) -
    F.edgeFinset.card,by omega,by omega⟩

lemma exact_deficit (low : ∀ i ∈ T, F.degree i ≤ 8) :
    (∑ i ∈ T, F.degree i) + (∑ i ∈ T, (8 - F.degree i)) = 8 * T.card := by
  rw [← sum_add_distrib,mul_comm 8,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun i hi => Nat.add_sub_of_le (low i hi)

lemma total_deficit_z (high : ∀ x, x ∈ H ↔ F.degree x = 9) (top : ∀ x, F.degree x ≤ 9) :
    (∑ i ∈ Z, F.degree i) + (∑ i ∈ Z, (8 - F.degree i)) = 8 * Z.card + (Z ∩ H).card := by
  have h : (∑ i ∈ Z ∩ H, F.degree i) = ∑ _i ∈ Z ∩ H, 9 :=
    sum_congr rfl fun i hi => (high i).mp (mem_inter.mp hi).2
  have p : (∑ i ∈ Z ∩ H, (8 - F.degree i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [(high i).mp (mem_inter.mp hi).2]
    decide
  have z := exact_deficit (F := F) (T := Z \ H) (by
    intro x hx
    have := mt (high x).mpr (mem_sdiff.mp hx).2
    have := top x
    omega)
  rw [← sum_inter_add_sum_sdiff Z H (fun i => F.degree i),← sum_inter_add_sum_sdiff Z H
    (fun i => 8 - F.degree i),h,p,sum_const,smul_eq_mul]
  have := card_inter_add_card_sdiff Z H
  omega

lemma neighborhood_gap (tf : F.CliqueFree 3)
    (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (du : F.degree u = 9) (dv : F.degree v = 9)
    (link : F.edgeFinset.card + b =
      18 + (∑ x ∈ X, (F.neighborFinset x ∩ Y).card) + (∑ i ∈ Z, F.degree i))
    (gap : (∑ x ∈ F.neighborFinset v, F.degree x) + 20 + a = F.edgeFinset.card) :
    b + (∑ i ∈ Z, (F.neighborFinset i ∩ X).card) + X.card = 20 + a := by
  obtain ⟨cy,r⟩ := share_split (shared.trans (inter_comm _ _)) rev
  rw [r,sum_union cy] at gap
  have t := sum_zones uv far shared side rev out (fun i => F.degree i)
  rw [F.sum_degrees_eq_twice_card_edges,du,dv] at t
  have w := exclusive_sum tf uv far shared side rev out
  omega

lemma bound_excess (tf : F.CliqueFree 3)
    (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (du : F.degree u = 9) (dv : F.degree v = 9)
    (low : ∀ i ∈ X, F.degree i ≤ 8)
    (link : F.edgeFinset.card + b =
      18 + (∑ x ∈ X, (F.neighborFinset x ∩ Y).card) + (∑ i ∈ Z, F.degree i))
    (gap : (∑ x ∈ F.neighborFinset v, F.degree x) + 20 + a = F.edgeFinset.card)
    (total : n = a + (∑ x ∈ X, (8 - F.degree x))) :
    n + 20 + (∑ x ∈ X, (F.neighborFinset x ∩ Y).card) = b + 8*X.card ∧
    2 * (∑ x ∈ X, (4 - (F.neighborFinset x ∩ Y).card)) ≤ n ∧
    n + 40 ≤ 2*b + 8*X.card := by
  have w := neighborhood_gap tf uv far shared side rev out du dv link gap
  have e := exclusive_sum tf uv far shared side rev out
  have z := exact_deficit low
  have cost : 2 * (∑ x ∈ X, (4 - (F.neighborFinset x ∩ Y).card)) ≤ n := by
    rw [total]
    refine le_trans (le_of_eq (congrArg (fun t : ℕ => 2*t) ?_)) (excess_sum tf bad side low gap)
    refine sum_congr rfl fun x hx => ?_
    rw [(column_exclusive tf uv far shared side rev out x hx).2]
  have s : 4*X.card ≤ (∑ x ∈ X, (F.neighborFinset x ∩ Y).card) +
      (∑ x ∈ X, (4 - (F.neighborFinset x ∩ Y).card)) := by
    rw [← sum_add_distrib,mul_comm 4,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun x _ => by omega
  exact ⟨by omega,cost,by omega⟩

lemma cap_excess (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (du : F.degree u = 9) (dv : F.degree v = 9)
    (high : ∀ x, x ∈ H ↔ F.degree x = 9) (top : ∀ x, F.degree x ≤ 9)
    (low : ∀ i ∈ X, F.degree i ≤ 8)
    (gap : (∑ x ∈ F.neighborFinset v, F.degree x) + 20 + a = F.edgeFinset.card)
    (total : n = a + (∑ x ∈ X, (8 - F.degree x))) :
    n + F.edgeFinset.card + (∑ i ∈ Z, (8 - F.degree i)) = 94 + (Z ∩ H).card := by
  obtain ⟨cy,r⟩ := share_split (shared.trans (inter_comm _ _)) rev
  rw [r,sum_union cy] at gap
  have t := sum_zones uv far shared side rev out (fun i => F.degree i)
  rw [F.sum_degrees_eq_twice_card_edges,du,dv] at t
  have w := total_deficit_z (Z := Z) high top
  have d := exact_deficit low
  have r := pair_size du dv uv far side out
  omega

lemma simultaneous_gain (tf : F.CliqueFree 3)
    (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (low : ∀ i ∈ X, F.degree i ≤ 8)
    (gap : (∑ x ∈ F.neighborFinset v, F.degree x) + 20 + a = F.edgeFinset.card)
    (total : n = a + (∑ x ∈ X, (8 - F.degree x)))
    (sw : W ⊆ X) (st : T ⊆ Z) (ind : ∀ i ∈ W ∪ T, ∀ j ∈ W ∪ T, ¬ F.Adj i j) :
    2 * (∑ x ∈ W, (4 - (F.neighborFinset x ∩ Y).card)) +
      (∑ i ∈ T, (F.degree i - 2 * (F.neighborFinset i ∩ F.neighborFinset v).card)) ≤ n := by
  have dis : Disjoint (W ∪ T) (F.neighborFinset v) := by
    refine disjoint_left.mpr fun i h e => ?_
    rcases mem_union.mp h with l|r
    · have h := sw l
      rw [side] at h
      exact (mem_sdiff.mp h).2 e
    exact (pair_divide uv side out).2.2 i (st r) ((F.mem_neighborFinset _ _).mp e).symm
  have h := gain_by_side bad (independent_neighbors F tf v) gap dis ind
  have d : Disjoint W T := by
    refine disjoint_left.mpr fun x l r => ?_
    have t := st r
    rw [out] at t
    have e := sw l
    rw [side] at e
    exact mem_compl.mp t (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
      (mem_union.mpr (Or.inl (mem_sdiff.mp e).1))))))
  rw [sum_union d] at h
  have b : 2 * (∑ x ∈ W, (4 - (F.neighborFinset x ∩ Y).card)) ≤
      (∑ x ∈ W, (F.degree x - 2 * (F.neighborFinset x ∩ F.neighborFinset v).card)) +
      (∑ x ∈ W, (8 - F.degree x)) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    rw [(column_exclusive tf uv far shared side rev out x (sw hx)).2]
    have := low x (sw hx)
    omega
  have q : (∑ x ∈ W, (8 - F.degree x)) ≤ ∑ x ∈ X, (8 - F.degree x) :=
    sum_le_sum_of_subset sw
  omega

lemma gain_at_vertex (tf : F.CliqueFree 3)
    (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (low : ∀ i ∈ X, F.degree i ≤ 8)
    (gap : (∑ x ∈ F.neighborFinset v, F.degree x) + 20 + a = F.edgeFinset.card)
    (total : n = a + (∑ x ∈ X, (8 - F.degree x))) (z : Fin 23) :
    2 * ((F.neighborFinset z ∩ X).card * (4 + (F.neighborFinset z ∩ Y).card - Y.card)) +
      (∑ i ∈ F.neighborFinset z ∩ Z,
        (F.degree i - 2 * (F.neighborFinset i ∩ F.neighborFinset v).card)) ≤ n := by
  have sub : F.neighborFinset z ∩ X ∪ (F.neighborFinset z ∩ Z) ⊆ F.neighborFinset z :=
    union_subset inter_subset_left inter_subset_left
  have h := simultaneous_gain tf uv far shared side rev out bad low gap total
    (W := F.neighborFinset z ∩ X) (T := F.neighborFinset z ∩ Z)
    inter_subset_right inter_subset_right (fun i hi j hj =>
      independent_neighbors F tf z i (sub hi) j (sub hj))
  refine le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ?_) _) h
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  have e := (F.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
  have := meet_bound F tf Y e
  omega

lemma move_shared (tf : F.CliqueFree 3)
    (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (du : F.degree u = 9)
    (gap : (∑ x ∈ F.neighborFinset v, F.degree x) + 20 + a = F.edgeFinset.card)
    (st : T ⊆ Z) (su : U ⊆ C) :
    (∑ i ∈ T, F.degree i) + 2 * (∑ x ∈ U, (F.neighborFinset x ∩ T).card) +
        2*X.card ≤
      a + 9 + (∑ x ∈ U, (F.neighborFinset x ∩ Z).card) +
        2 * (∑ i ∈ T, (F.neighborFinset i ∩ F.neighborFinset v).card) +
        (∑ i ∈ T, (F.neighborFinset i ∩ T).card) := by
  have vu : U ⊆ F.neighborFinset v := by
    rw [shared] at su
    exact su.trans inter_subset_right
  have uu : U ⊆ F.neighborFinset u := by
    rw [shared] at su
    exact su.trans inter_subset_left
  have ur : u ∉ T := by
    intro h
    have := st h
    rw [out] at this
    exact mem_compl.mp this (mem_insert_self _ _)
  have no : F.neighborFinset u ∩ T = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    have e := (F.mem_neighborFinset u i).mp (mem_inter.mp hi).1
    exact (pair_divide uv.symm rev (reverse_zone out)).2.2 i (st (mem_inter.mp hi).2) e.symm
  have d : Disjoint (F.neighborFinset v) ({u} ∪ T) := by
    refine disjoint_left.mpr fun i hi h => ?_
    have e := ((F.mem_neighborFinset v i).mp hi).symm
    rcases mem_union.mp h with l|r
    · rw [mem_singleton.mp l] at e
      exact far e
    exact (pair_divide uv side out).2.2 i (st r) e
  have dt : Disjoint {u} T := disjoint_singleton_left.mpr ur
  have h := move_bound F _ (independent_neighbors F tf v) bad U _ vu d
  simp only [sum_add_distrib,← mul_sum] at h
  rw [inside_join F _ _ dt,inside_zero F _ (single_independent F u)] at h
  simp only [sum_union dt,sum_singleton,du,no,card_empty,inter_eq_right.mpr uu] at h
  rw [sum_flip F T U] at h
  have w := card_inter_add_card_sdiff (F.neighborFinset u) (F.neighborFinset v)
  rw [← side,card_neighborFinset_eq_degree,du] at w
  have dc : (∑ x ∈ U, F.degree x) = (∑ x ∈ U, (F.neighborFinset x ∩ Z).card) +
      2*U.card := by
    rw [mul_comm 2,← smul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_congr rfl fun x hx => (column_shared tf uv far shared side rev out x (su hx)).1.symm
  omega

lemma best_shared (tf : F.CliqueFree 3)
    (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (du : F.degree u = 9)
    (gap : (∑ x ∈ F.neighborFinset v, F.degree x) + 20 + a = F.edgeFinset.card)
    (st : T ⊆ Z) :
    (∑ i ∈ T, F.degree i) +
      (∑ x ∈ C, (2 * (F.neighborFinset x ∩ T).card - (F.neighborFinset x ∩ Z).card)) +
      2*X.card ≤ a + 9 +
        2 * (∑ i ∈ T, (F.neighborFinset i ∩ F.neighborFinset v).card) +
        (∑ i ∈ T, (F.neighborFinset i ∩ T).card) := by
  let U := C.filter fun x => (F.neighborFinset x ∩ Z).card ≤ 2*(F.neighborFinset x ∩ T).card
  have sub : U ⊆ C := filter_subset _ _
  have bound := move_shared tf uv far shared side rev out bad du gap st sub
  have p : (∑ x ∈ U, (2 * (F.neighborFinset x ∩ T).card - (F.neighborFinset x ∩ Z).card)) =
      (∑ x ∈ C, (2 * (F.neighborFinset x ∩ T).card - (F.neighborFinset x ∩ Z).card)) := by
    refine sum_subset sub fun x hx h => ?_
    have : ¬ (F.neighborFinset x ∩ Z).card ≤ 2*(F.neighborFinset x ∩ T).card :=
      fun q => h (mem_filter.mpr ⟨hx,q⟩)
    omega
  have eq : (∑ x ∈ U, (2 * (F.neighborFinset x ∩ T).card - (F.neighborFinset x ∩ Z).card)) +
      (∑ x ∈ U, (F.neighborFinset x ∩ Z).card) =
      2 * (∑ x ∈ U, (F.neighborFinset x ∩ T).card) := by
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2
  omega

lemma define_residual (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (uv : u ≠ v) (far : ¬ F.Adj u v) (du : F.degree u = 9)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (size : X.card = k) :
    ∃ g, (∑ x ∈ F.neighborFinset v, F.degree x) + 20 + (g + (2*k-9)) =
      F.edgeFinset.card := by
  let a := F.edgeFinset.card - ((∑ x ∈ F.neighborFinset v, F.degree x) + 20)
  have pay := independent_cap F bad _ (independent_neighbors F tf v)
  have gap : (∑ x ∈ F.neighborFinset v, F.degree x) + 20 + a = F.edgeFinset.card := by
    dsimp only [a]
    omega
  have t := residual_gain tf bad uv far du side rev out gap (empty_subset _) (by simp)
  exact ⟨a - (2*k-9),by omega⟩

lemma hall_one (hall : ∀ T ⊆ X, T.card ≤ (Y ∩ T.biUnion (fun x => F.neighborFinset x)).card)
    (x : Fin 23) (hx : x ∈ X) :
    1 ≤ (F.neighborFinset x ∩ Y).card := by
  have h := hall {x} (singleton_subset_iff.mpr hx)
  simpa [inter_comm] using h

lemma both_fees (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (sx : X.card = k) (sy : Y.card = k)
    (lowX : ∀ i ∈ X, F.degree i ≤ 8) (lowY : ∀ i ∈ Y, F.degree i ≤ 8)
    (order : (∑ x ∈ Y, F.degree x) ≤ ∑ x ∈ X, F.degree x)
    (ga : (∑ x ∈ F.neighborFinset v, F.degree x) + 20 + (g + (2*k-9)) = F.edgeFinset.card)
    (hb : (∑ x ∈ F.neighborFinset u, F.degree x) + 20 + (h + (2*k-9)) = F.edgeFinset.card) :
    h ≤ g ∧ g + (2*k-9) + (∑ x ∈ X, (8 - F.degree x)) =
      h + (2*k-9) + (∑ x ∈ Y, (8 - F.degree x)) := by
  obtain ⟨dx,cx⟩ := share_split shared side
  obtain ⟨dy,cy⟩ := share_split (shared.trans (inter_comm _ _)) rev
  rw [cy,sum_union dy] at ga
  rw [cx,sum_union dx] at hb
  have a := exact_deficit lowX
  have b := exact_deficit lowY
  omega

lemma product_count (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y : Finset (Fin 23)) :
    (∑ x ∈ X, (F.neighborFinset x ∩ Y).card) ≤ X.card*Y.card := by
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => card_le_card inter_subset_right

lemma prove_profile (tf : F.CliqueFree 3)
    (uv : u ≠ v) (far : ¬ F.Adj u v)
    (shared : C = F.neighborFinset u ∩ F.neighborFinset v)
    (side : X = F.neighborFinset u \ F.neighborFinset v)
    (rev : Y = F.neighborFinset v \ F.neighborFinset u)
    (out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (du : F.degree u = 9) (dv : F.degree v = 9)
    (sx : X.card = k) (sy : Y.card = k)
    (low : ∀ i ∈ X, F.degree i ≤ 8)
    (width : ∀ z, F.degree z = 9 → (F.neighborFinset z \ F.neighborFinset v).card ≤ k)
    (hall : ∀ T ⊆ X, T.card ≤ (Y ∩ T.biUnion (fun x => F.neighborFinset x)).card)
    (link : F.edgeFinset.card + b =
      18 + (∑ x ∈ X, (F.neighborFinset x ∩ Y).card) + (∑ i ∈ Z, F.degree i))
    (gap : (∑ x ∈ F.neighborFinset v, F.degree x) + 20 + (g + (2*k-9)) =
      F.edgeFinset.card)
    (K : ℕ) (total : K = g + (2*k-9) + (∑ x ∈ X, (8 - F.degree x))) :
    let ind (A : Finset (Fin 23)) := ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y
    let hit (x : Fin 23) (A : Finset (Fin 23)) := (F.neighborFinset x ∩ A).card
    let η := 2*k - 9
    let profile (w : Fin 23) (P Q : Finset (Fin 23)) (r : ℕ) :=
      (∑ x ∈ F.neighborFinset w, F.degree x) + 20 + (r+η) = F.edgeFinset.card ∧
      b + (∑ i ∈ Z, hit i P) + k = 20 + (r+η) ∧
      K = r+η + (∑ x ∈ P, (8 - F.degree x)) ∧
      (∀ x ∈ P, F.degree x ≤ 8 ∧ 1 ≤ hit x Q ∧
        hit x Z + hit x Q + 1 = F.degree x) ∧
      2 * (∑ x ∈ P, (4 - hit x Q)) ≤ K ∧
      (∀ z ∈ Z, F.degree z = 9 → hit z Z + hit z P ≤ k) ∧
      (∀ T ⊆ Z, ind T → (∑ i ∈ T, (F.degree i - 2*hit i (F.neighborFinset w))) ≤ r) ∧
      (∀ z, 2 * (hit z P * (4 + hit z Q - k)) +
        (∑ i ∈ F.neighborFinset z ∩ Z, (F.degree i - 2*hit i (F.neighborFinset w))) ≤ K) ∧
      (∀ T ⊆ Z, (∑ i ∈ T, F.degree i) +
        (∑ x ∈ C, (2 * hit x T - hit x Z)) + 2*k ≤
        r+η + 9 + 2 * (∑ i ∈ T, hit i (F.neighborFinset w)) + (∑ i ∈ T, hit i T))
    profile v X Y g := by
  intro ind hit η profile
  have eq := neighborhood_gap tf uv far shared side rev out du dv link gap
  rw [sx] at eq
  have a := bound_excess tf uv far shared side rev out bad du dv low link gap total
  refine ⟨gap,eq,total,fun x hx =>
    ⟨low x hx,hall_one hall x hx,(column_exclusive tf uv far shared side rev out x hx).1⟩,
    a.2.1,fun i hi di => high_side uv far shared side rev out hi (width i di),?_,?_,?_⟩
  · intro T ht ti
    have r := residual_gain tf bad uv far du side rev out gap ht ti
    rw [sx] at r
    exact Nat.le_of_add_le_add_right r
  · intro z
    have r := gain_at_vertex tf uv far shared side rev out bad low gap total z
    rw [sy] at r
    exact r
  intro T ht
  have r := best_shared tf uv far shared side rev out bad du gap ht
  rw [sx] at r
  exact r

set_option maxHeartbeats 2100000 in
lemma dispatch (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
      (H C X Y Z : Finset (Fin 23)) (u v : Fin 23) (b p K g h k : ℕ),
    3 ≤ k → k ≤ 6 →
    let ind (A : Finset (Fin 23)) := ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y
    let hit (x : Fin 23) (A : Finset (Fin 23)) := (F.neighborFinset x ∩ A).card
    let diff (i j : Fin 23) := F.neighborFinset i \ F.neighborFinset j
    let links (i j : Fin 23) := ∑ x ∈ diff i j, hit x (diff j i)
    let η := 2*k - 9
    let profile (w : Fin 23) (P Q : Finset (Fin 23)) (r : ℕ) :=
      (∑ x ∈ F.neighborFinset w, F.degree x) + 20 + (r+η) = F.edgeFinset.card ∧
      b + (∑ i ∈ Z, hit i P) + k = 20 + (r+η) ∧
      K = r+η + (∑ x ∈ P, (8 - F.degree x)) ∧
      (∀ x ∈ P, F.degree x ≤ 8 ∧ 1 ≤ hit x Q ∧
        hit x Z + hit x Q + 1 = F.degree x) ∧
      2 * (∑ x ∈ P, (4 - hit x Q)) ≤ K ∧
      (∀ z ∈ Z, F.degree z = 9 → hit z Z + hit z P ≤ k) ∧
      (∀ T ⊆ Z, ind T → (∑ i ∈ T, (F.degree i - 2*hit i (F.neighborFinset w))) ≤ r) ∧
      (∀ z, 2 * (hit z P * (4 + hit z Q - k)) +
        (∑ i ∈ F.neighborFinset z ∩ Z, (F.degree i - 2*hit i (F.neighborFinset w))) ≤ K) ∧
      (∀ T ⊆ Z, (∑ i ∈ T, F.degree i) +
        (∑ x ∈ C, (2 * hit x T - hit x Z)) + 2*k ≤
        r+η + 9 + 2 * (∑ i ∈ T, hit i (F.neighborFinset w)) + (∑ i ∈ T, hit i T))
    F.CliqueFree 3 → 88 ≤ F.edgeFinset.card →
    (∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) →
    (∀ x, 3 ≤ F.degree x ∧ F.degree x ≤ 9) →
    (∀ S : Finset (Fin 23), (∑ x ∈ S, hit x Sᶜ) + 20 ≤ F.edgeFinset.card) →
    (∀ I, ind I → I.card ≤ 9) →
    (∀ x, x ∈ H ↔ F.degree x = 9) → ind H →
    9 * H.card + 20 ≤ F.edgeFinset.card → H.card ≤ 8 → (k = 3 → H.card ≤ 4) →
    u ∈ H → v ∈ H → u ≠ v →
    (∀ i ∈ H, ∀ j ∈ H, (diff i j).card ≤ k) →
    (∀ i ∈ H, ∀ j ∈ H, (diff i j).card = k → links u v ≤ links i j) →
    (∀ i ∈ H, ∀ j ∈ H, 8 * (diff i j).card + F.edgeFinset.card ≤
      92 + H.card + 2 * links i j) →
    C = F.neighborFinset u ∩ F.neighborFinset v → X = diff u v → Y = diff v u →
    Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ →
    C.card + k = 9 → X.card = k → Y.card = k → Z.card + k = 12 →
    (∀ T ⊆ Z, ind T → T.card ≤ 6) →
    (∀ i ∈ Z, hit i Z + hit i C + hit i X + hit i Y = F.degree i ∧
      hit i X + hit i Y ≤ k) →
    (∀ x ∈ C, hit x Z + 2 = F.degree x ∧
      ∀ i ∈ Z, ¬ F.Adj i x → ∃ j ∈ Z, F.Adj i j ∧ F.Adj x j) →
    (∑ i ∈ Z, hit i Z) = 2*b →
    F.edgeFinset.card + b = 18 + links u v + (∑ i ∈ Z, F.degree i) →
    links u v + p = k*k → 
    K + F.edgeFinset.card + (∑ i ∈ Z, (8 - F.degree i)) = 94 + (Z ∩ H).card →
    K + 20 + links u v = b + 8*k → K + 40 ≤ 2*b + 8*k →
    h ≤ g → profile v X Y g → profile u Y X h → False := by
  intro F df H C X Y Z u v b p K g h k klo kup ind hit diff links η profile
    tf lo sat deg bad wide high hi cost cap three hu hv uv width best fee common one two
    out sc sx sy sz small count cols rows link eq total tab le order prX prY
  have up := fee u hu v hv
  have dx : (diff u v).card = k := by rw [← one]; exact sx
  rw [dx] at up
  have t : 8*k + F.edgeFinset.card ≤ 92 + H.card + 2 * links u v := up
  have all : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases all with rfl|rfl|rfl|rfl
  · have lim := three rfl
    exact h1 F H C X Y Z u v b p K g h tf lo sat deg bad wide high hi cost
      lim hu hv uv width best fee common one two out sc sx sy sz
      small count cols rows link eq (by omega) total tab le order prX prY
  · exact h2 F H C X Y Z u v b p K g h tf lo sat deg bad wide high hi cost
      cap hu hv uv width best fee common one two out sc sx sy sz
      small count cols rows link eq (by omega) total tab le order prX prY
  · exact h3 F H C X Y Z u v b p K g h tf lo sat deg bad wide high hi cost
      cap hu hv uv width best fee common one two out sc sx sy sz
      small count cols rows link eq (by omega) total tab le order prX prY
  · exact h4 F H C X Y Z u v b p K g h tf lo sat deg bad wide high hi cost
      cap hu hv uv width best fee common one two out sc sx sy sz
      small count cols rows link eq (by omega) total tab le order prX prY

set_option maxHeartbeats 2600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 F df H a b ind diff k tf lo _ satfloor mindeg bad wide _ high
    hi low cost _ noHigh _ _ _ hc ha hb _ best _ fee hall less _ narrow
  have top (x) : F.degree x ≤ 9 := by
    by_cases h : x ∈ H
    · exact le_of_eq ((high x).mp h)
    exact (low x (mem_compl.mpr h)).trans (by decide)
  have no (x y) (hx : F.degree x = 9) (hy : F.degree y = 9) :=
    hi x ((high x).mpr hx) y ((high y).mpr hy)
  obtain ⟨u,hu,v,hv,uv,sz,bestLinks,order⟩ :=
    choose_exclusive high ha hb (k := k) rfl (by omega)
  let C := F.neighborFinset u ∩ F.neighborFinset v
  let X := F.neighborFinset u \ F.neighborFinset v
  let Y := F.neighborFinset v \ F.neighborFinset u
  let Z := (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ
  have du := (high u).mp hu
  have dv := (high v).mp hv
  have far := hi u hu v hv
  have common : C = F.neighborFinset u ∩ F.neighborFinset v := rfl
  have side : X = F.neighborFinset u \ F.neighborFinset v := rfl
  have rev : Y = F.neighborFinset v \ F.neighborFinset u := rfl
  have out : Z = (insert u (insert v (F.neighborFinset u ∪ F.neighborFinset v)))ᶜ := rfl
  have common' := common.trans (inter_comm _ _)
  have out' := reverse_zone out
  have far' : ¬ F.Adj v u := fun e => far e.symm
  have cut := separation_six tf bad top no du dv uv side rev (hall u hu v hv)
  have sx : X.card = k := sz
  have sk := pair_populations du dv side rev
  have sy := sk.2.trans sx
  have sc : C.card + k = 9 := by rw [← sx]; exact sk.1
  have size := pair_size du dv uv far side out
  have lx (x) (hx : x ∈ X) : F.degree x ≤ 8 :=
    low x (mem_compl.mpr fun h => hi u hu x h
      ((F.mem_neighborFinset u x).mp (mem_sdiff.mp hx).1))
  have ly (y) (hy : y ∈ Y) : F.degree y ≤ 8 :=
    low y (mem_compl.mpr fun h => hi v hv y h
      ((F.mem_neighborFinset v y).mp (mem_sdiff.mp hy).1))
  obtain ⟨r,rows,link⟩ := counts_together tf uv far common side rev out du dv
  have link' := link
  rw [sum_flip F X Y] at link'
  obtain ⟨g,gap⟩ := define_residual tf bad uv far du side rev out sx
  obtain ⟨h,gap'⟩ := define_residual tf bad uv.symm far' dv rev side out' sy
  obtain ⟨gh,charges⟩ := both_fees common side rev sx sy lx ly order gap gap'
  let K := g + (2*k-9) + (∑ x ∈ X, (8 - F.degree x))
  have pay : K = g + (2*k-9) + (∑ x ∈ X, (8 - F.degree x)) := rfl
  have cap := cap_excess uv far common side rev out du dv high top lx gap pay
  obtain ⟨balance,_,bound⟩ := bound_excess tf uv far common side rev out
    bad du dv lx link gap pay
  rw [sx] at balance bound size cut
  have left := prove_profile tf uv far common side rev out bad du dv sx sy lx
    (fun z hz => best z ((high z).mpr hz) v hv) (hall u hu v hv) link gap K pay
  have right := prove_profile tf uv.symm far' common' rev side out' bad dv du sy sx ly
    (fun z hz => best z ((high z).mpr hz) u hu) (hall v hv u hu) link' gap' K charges
  let p := k*k - (∑ x ∈ X, (F.neighborFinset x ∩ Y).card)
  have limit := product_count F X Y
  rw [sx,sy] at limit
  refine dispatch h1 h2 h3 h4 F H C X Y Z u v r p K g h k less cut
    tf lo satfloor (fun z => ⟨(mindeg z).1,top z⟩) bad wide high hi cost hc
    (fun w => (narrow w).1) hu hv uv best bestLinks fee common side rev out
    sc sx sy size ?_ ?_ ?_ rows link (Nat.add_sub_of_le limit) cap balance bound gh left right
  · intro T ht ti
    exact zone_six uv far out wide (fun I ii n hI => mem_compl.mp (noHigh I ii n hI) hu) ht ti
  · intro i hz
    refine ⟨outside_zones uv far common side rev out i hz,?_⟩
    exact (exclusive_count tf (hall u hu v hv) i).trans_eq sy
  intro x hx
  exact ⟨(column_shared tf uv far common side rev out x hx).1,
    support_shared tf uv far common side rev out satfloor x hx⟩

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
