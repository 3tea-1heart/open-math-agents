import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Algebra.Order.Chebyshev

/-!
Count vertices, edges, and degree squares by palette, color, adjacency to
the chosen vertex, and degree at most one quarter of the order. The cut
weights depend on the first three coordinates. Split by whether the chosen
vertex lies in one of the two palette classes of anchor neighbors.
-/

open scoped BigOperators
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

private lemma sum_fibers_gen {V K M : Type} [Fintype V] [Fintype K] [DecidableEq K]
    [AddCommMonoid M] (q : V → K) (f : V → M) :
    ∑ x : V, f x = ∑ i : K, ∑ x ∈ univ.filter (q · = i), f x :=
  (Finset.sum_fiberwise_of_maps_to (g := q) (t := (Finset.univ : Finset K))
    (fun _ _ => Finset.mem_univ _) f).symm

private lemma sum_filter_fiber {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (S : Finset V) (g : V → K) (f : V → ℕ) :
    (∑ i : K, ∑ x ∈ S.filter (g · = i), f x) = ∑ x ∈ S, f x :=
  Finset.sum_fiberwise_of_maps_to (g := g) (s := S) (t := (Finset.univ : Finset K))
    (fun _ _ => Finset.mem_univ _) f

private lemma card_filter_fiber {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (S : Finset V) (g : V → K) :
    (∑ i : K, #(S.filter (g · = i))) = #S := by
  simpa using sum_filter_fiber S g (fun _ => 1)

private lemma part_card_sum {V K : Type} [Fintype V] [Fintype K] [DecidableEq K] (q : V → K) :
    ∑ i : K, #(univ.filter (q · = i)) = Fintype.card V := by
  simpa using card_filter_fiber (Finset.univ : Finset V) q

private lemma part_row_eq {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : V → K) (i : K) :
    (∑ j : K, ∑ x ∈ univ.filter (q · = i), #((univ.filter (q · = j)).filter (G.Adj x))) =
      ∑ x ∈ univ.filter (q · = i), (G.neighborSet x).ncard := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ncard_neighborSet_eq_card_filter, Finset.card_filter]
  have hpart := (sum_fibers_gen q (fun y => if G.Adj x y then (1 : ℕ) else 0)).symm
  refine (Finset.sum_congr rfl fun j _ => ?_).trans hpart
  rw [Finset.card_filter]

private lemma part_edge_eq_sum_ite {V K : Type} [Fintype V] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : V → K) (i j : K) :
    (∑ x ∈ univ.filter (q · = i), #((univ.filter (q · = j)).filter (G.Adj x))) =
      ∑ x ∈ univ.filter (q · = i), ∑ y ∈ univ.filter (q · = j), if G.Adj x y then 1 else 0 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_filter]

private lemma part_edge_symm {V K : Type} [Fintype V] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : V → K) (i j : K) :
    (∑ x ∈ univ.filter (q · = i), #((univ.filter (q · = j)).filter (G.Adj x))) =
      ∑ x ∈ univ.filter (q · = j), #((univ.filter (q · = i)).filter (G.Adj x)) := by
  rw [part_edge_eq_sum_ite, part_edge_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : G.Adj x y
  · simp [h, h.symm]
  · simp [h, show ¬ G.Adj y x from fun h' => h h'.symm]

private lemma part_edge_bound {V K : Type} [Fintype V] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : V → K) (i j : K) :
    (∑ x ∈ univ.filter (q · = i), #((univ.filter (q · = j)).filter (G.Adj x))) ≤
      #(univ.filter (q · = i)) * #(univ.filter (q · = j)) := by
  simpa using Finset.sum_le_sum (s := univ.filter (q · = i))
    (fun x _ => Finset.card_filter_le (univ.filter (q · = j)) (G.Adj x))

private lemma part_total_row_sum {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : V → K) :
    (∑ i : K, ∑ j : K, ∑ x ∈ univ.filter (q · = i), #((univ.filter (q · = j)).filter (G.Adj x))) =
      2 * G.edgeSet.ncard := by
  simp_rw [part_row_eq]
  rw [← sum_fibers_gen q (fun x => (G.neighborSet x).ncard), ← two_mul_edgeSet_ncard G]

private lemma part_weight_mass {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (q : V → K) (w : K → ℚ) :
    (∑ x : V, w (q x)) = ∑ i : K, (#(univ.filter (q · = i)) : ℚ) * w i := by
  rw [sum_fibers_gen q (fun x => w (q x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2 ▸ rfl

private lemma part_weight_quad {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : V → K) (w : K → ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then w (q x) * w (q y) else 0) =
      ∑ i : K, ∑ j : K,
        (↑(∑ x ∈ univ.filter (q · = i), #((univ.filter (q · = j)).filter (G.Adj x))) : ℚ) *
          w i * w j := by
  rw [sum_fibers_gen q (fun x => ∑ y, if G.Adj x y then w (q x) * w (q y) else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [sum_fibers_gen q (fun y => if G.Adj _ y then w (q _) * w (q y) else 0)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxi : q x = i := (Finset.mem_filter.mp hx).2
  have hyj (y : V) (hy : y ∈ univ.filter (q · = j)) : q y = j := (Finset.mem_filter.mp hy).2
  rw [← Finset.sum_filter]
  calc
    (∑ y ∈ (univ.filter (q · = j)).filter (G.Adj x), w (q x) * w (q y)) =
        ∑ _y ∈ (univ.filter (q · = j)).filter (G.Adj x), w i * w j :=
      Finset.sum_congr rfl fun y hy => by rw [hxi, hyj y (Finset.mem_filter.mp hy).1]
    _ = _ := by simp [mul_assoc]

private lemma part_moment_witness {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : V → K) :
    ∃ f : K → ℕ, (∑ i, f i) = (∑ x : V, (G.neighborSet x).ncard ^ 2) ∧
      ∀ i, (∑ j : K, ∑ x ∈ univ.filter (q · = i), #((univ.filter (q · = j)).filter (G.Adj x))) ^ 2 ≤
        #(univ.filter (q · = i)) * f i := by
  refine ⟨fun i => ∑ x ∈ univ.filter (q · = i), (G.neighborSet x).ncard ^ 2,
    (sum_fibers_gen q _).symm, fun i => ?_⟩
  rw [part_row_eq]
  exact sq_sum_le_card_mul_sum_sq

def H1 : Prop :=
 let Q := ((Fin 2 ⊕ Fin 3) × Fin 4) × Bool
 let K := Q × Bool
 ∀ (z : Fin 2 ⊕ Fin 3) (v f : K → ℕ) (E : K → K → ℕ) (e : ℕ),
 let P (i : K) := i.1.1.1
 let C (i : K) := i.1.1.2
 let B (i : K) := i.1.2 = true
 let n := ∑ i, v i
 let M (p : K → Prop) [DecidablePred p] := ∑ i, if p i then v i else 0
 let W (p : K → Prop) (q : K → Prop) [DecidablePred p] [DecidablePred q] :=
   ∑ i, ∑ j, if p i ∧ q j then E i j else 0
 let a k := M (fun i => C i = k)
 let d := M B; let A := fun i => C i = 0
 let u := M (fun i => P i = .inl 0); let t := M (fun i => P i = .inl 1)
 let R := fun i => (P i).isRight = true
 let m := W A B; let s : ℚ := ((n : ℚ)/2-d)/(n-(a 0 : ℚ)-d)
 let F := ∑ i, f i; let D i := ∑ j, E i j
 z.isLeft = true → 12 ≤ n → 29*n^2 < 250*e → 8*e ≤ n^2 →
 (∑ i, D i) = 2*e → 2*F ≤ n*e → 11240*F+931*n^3 < 14163*n*e →
 (∀ i j, E i j = E j i ∧ E i j ≤ v i*v j ∧
   (P i = P j ∨ C i = C j ∨ (B i ∧ B j) ∨ (i.2 = false ∧ j.2 = false) → E i j = 0)) →
 (∀ i, B i → C i = 0 ∨ P i = z → v i = 0) →
 (∀ i, (D i)^2 ≤ v i*f i ∧ 1000*D i ≤ 312*n*v i ∧
   (B i → D i ≤ (u+t-d)*v i) ∧
   (if i.2 then 4*D i ≤ n*v i else n*v i ≤ 4*D i)) →
 0 < M (fun i => i.2 = true) → 8*M (fun i => i.2 = false) < 3*n → d ≤ a 0 → 1000*d < 312*n →
 u ≤ t → 41*n < 250*u → 4*e ≤ n*(u+t) →
 u+t+M R = n → n ≤ 2*M R → 125*M R < 67*n →
 n^2 < 25*W R R → 1000*W R R < 94*n^2 →
 a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 2*(a 1+a 2) ≤ n → 4*a 2 ≤ n →
 50*(a 0)^2+4*n^2 < 29*a 0*n → 1000*a 0 < 355*n → 29*n < 200*a 3 →
 (∀ j ≠ 0, n^2*a j < 25*(n-2*a 0)*W A (fun i => C i = j)) →
 n ≤ 2*(a 0+d) → n^2*d < 25*(n-2*a 0)*m → n^2*a 0 < 25*(n-2*d)*m →
 (n : ℚ)^2 < 50*(s^2*(e-(n : ℚ)^2*(n-(a 0 : ℚ))/(25*(n-2*(a 0 : ℚ)))) +
   s*(1-s)*(d*(u+(t : ℚ)-d)-m)) →
 (∀ w : Q → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ i, v i*w i.1 →
   (n : ℚ)^2 < 25 * ∑ i, ∑ j, E i j*w i.1*w j.1) → False

def H2 : Prop :=
 let Q := ((Fin 2 ⊕ Fin 3) × Fin 4) × Bool
 let K := Q × Bool
 ∀ (z : Fin 2 ⊕ Fin 3) (v f : K → ℕ) (E : K → K → ℕ) (e : ℕ),
 let P (i : K) := i.1.1.1
 let C (i : K) := i.1.1.2
 let B (i : K) := i.1.2 = true
 let n := ∑ i, v i
 let M (p : K → Prop) [DecidablePred p] := ∑ i, if p i then v i else 0
 let W (p : K → Prop) (q : K → Prop) [DecidablePred p] [DecidablePred q] :=
   ∑ i, ∑ j, if p i ∧ q j then E i j else 0
 let a k := M (fun i => C i = k)
 let d := M B; let A := fun i => C i = 0
 let u := M (fun i => P i = .inl 0); let t := M (fun i => P i = .inl 1)
 let R := fun i => (P i).isRight = true
 let m := W A B; let s : ℚ := ((n : ℚ)/2-d)/(n-(a 0 : ℚ)-d)
 let F := ∑ i, f i; let D i := ∑ j, E i j
 z.isLeft = false → 12 ≤ n → 29*n^2 < 250*e → 8*e ≤ n^2 →
 (∑ i, D i) = 2*e → 2*F ≤ n*e → 11240*F+931*n^3 < 14163*n*e →
 (∀ i j, E i j = E j i ∧ E i j ≤ v i*v j ∧
   (P i = P j ∨ C i = C j ∨ (B i ∧ B j) ∨ (i.2 = false ∧ j.2 = false) → E i j = 0)) →
 (∀ i, B i → C i = 0 ∨ P i = z → v i = 0) →
 (∀ i, (D i)^2 ≤ v i*f i ∧ 1000*D i ≤ 312*n*v i ∧
   (B i → D i ≤ (u+t-d)*v i) ∧
   (if i.2 then 4*D i ≤ n*v i else n*v i ≤ 4*D i)) →
 0 < M (fun i => i.2 = true) → 8*M (fun i => i.2 = false) < 3*n → d ≤ a 0 → 1000*d < 312*n →
 u ≤ t → 41*n < 250*u → 4*e ≤ n*(u+t) →
 u+t+M R = n → n ≤ 2*M R → 125*M R < 67*n →
 n^2 < 25*W R R → 1000*W R R < 94*n^2 →
 a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 2*(a 1+a 2) ≤ n → 4*a 2 ≤ n →
 50*(a 0)^2+4*n^2 < 29*a 0*n → 1000*a 0 < 355*n → 29*n < 200*a 3 →
 (∀ j ≠ 0, n^2*a j < 25*(n-2*a 0)*W A (fun i => C i = j)) →
 n ≤ 2*(a 0+d) → n^2*d < 25*(n-2*a 0)*m → n^2*a 0 < 25*(n-2*d)*m →
 (n : ℚ)^2 < 50*(s^2*(e-(n : ℚ)^2*(n-(a 0 : ℚ))/(25*(n-2*(a 0 : ℚ)))) +
   s*(1-s)*(d*(u+(t : ℚ)-d)-m)) →
 (∀ w : Q → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ i, v i*w i.1 →
   (n : ℚ)^2 < 25 * ∑ i, ∑ j, E i j*w i.1*w j.1) → False

set_option maxHeartbeats 900000 in
set_option maxRecDepth 1024 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ V _ _ G _ u v z p c n e N d R r C a b q s m
    hTF hn _ he29 he8 hD hmom hI hdeg hmin hmax _ hduv h41 h4e hsumR hR2 hR67
    hER50 hER47 _ hpal hp _ hfloor h32 h21 h10 hmid h2 hquad ha355 ha3 hpair
    hz hzhalf hbz hba hpoly hd
  let Q := ((Fin 2 ⊕ Fin 3) × Fin 4) × Bool
  let K := Q × Bool
  let key (x : V) : K := (q x, decide (4*d x ≤ n))
  let T (i : K) := univ.filter (key · = i)
  let v₀ (i : K) := #(T i)
  let E (i j : K) := ∑ x ∈ T i, #((T j).filter (G.Adj x))
  let M (p : K → Prop) [DecidablePred p] := ∑ i, if p i then v₀ i else 0
  let W (p q : K → Prop) [DecidablePred p] [DecidablePred q] :=
    ∑ i, ∑ j, if p i ∧ q j then E i j else 0
  let P (i : K) := i.1.1.1
  let J (i : K) := i.1.1.2
  let B (i : K) := i.1.2 = true
  let L (i : K) := (P i).isRight = true
  have ht {i : K} {x : V} (hx : x ∈ T i) : key x = i := (mem_filter.mp hx).2
  have hpk {i : K} {x : V} (hx : x ∈ T i) : p x = P i := congrArg P (ht hx)
  have hck {i : K} {x : V} (hx : x ∈ T i) : c x = J i := congrArg J (ht hx)
  have hbk (x : V) : B (key x) ↔ G.Adj z x := by
    change decide (G.Adj z x) = true ↔ _
    simp
  have hlk (x : V) : L (key x) ↔ x ∈ R := by
    change (p x).isRight = true ↔ _
    have h0 := (hpal x).1
    have h1 := (hpal x).2
    rcases hpx : p x with j | j
    · have hj : j = 0 ∨ j = 1 := by omega
      rcases hj with rfl | rfl
      · simp [R, N, ← h0, hpx]
      · simp [R, N, ← h1, hpx]
    · simp [R, N, ← h0, ← h1, hpx]
  have hM (S : K → Prop) [DecidablePred S] :
      M S = #(univ.filter (fun x => S (key x))) := by
    rw [card_eq_sum_ones, sum_filter, sum_fibers_gen key]
    apply sum_congr rfl
    intro i _
    have hS : (∑ x ∈ T i, if S (key x) then 1 else 0) =
        ∑ _x ∈ T i, if S i then 1 else 0 :=
      sum_congr rfl fun _ hx => by rw [ht hx]
    change (if S i then v₀ i else 0) = ∑ x ∈ T i, if S (key x) then 1 else 0
    rw [hS]
    by_cases h : S i <;> simp [v₀, h]
  have hW (S U : K → Prop) [DecidablePred S] [DecidablePred U] :
      W S U = ∑ x ∈ univ.filter (fun x => S (key x)),
        #((univ.filter (fun y => U (key y))).filter (G.Adj x)) := by
    simp only [card_eq_sum_ones, sum_filter, filter_filter]
    rw [sum_fibers_gen key]
    apply sum_congr rfl
    intro i _
    change (∑ j, if S i ∧ U j then E i j else 0) =
      ∑ x ∈ T i, if S (key x) then (∑ y, if U (key y) ∧ G.Adj x y then 1 else 0) else 0
    by_cases hi : S i
    · rw [show (∑ x ∈ T i, if S (key x) then (∑ y, if U (key y) ∧ G.Adj x y then 1 else 0) else 0) =
          ∑ x ∈ T i, ∑ y, if U (key y) ∧ G.Adj x y then 1 else 0 from
        sum_congr rfl fun x hx => if_pos (by rwa [ht hx])]
      simp_rw [sum_fibers_gen key (fun y => if U (key y) ∧ G.Adj _ y then (1 : ℕ) else 0)]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      by_cases hj : U j
      · simp only [hi, hj, and_self, if_true]
        unfold E
        apply sum_congr rfl
        intro x _
        rw [card_eq_sum_ones, sum_filter]
        exact sum_congr rfl fun y hy => by simp [ht hy, hj]
      · simp only [hj, and_false, if_false]
        apply (sum_eq_zero ?_).symm
        intro x _
        exact sum_eq_zero fun y hy => by simp [ht hy, hj]
    · simp only [hi, false_and, if_false, sum_const_zero]
      exact (sum_eq_zero fun x hx => if_neg (by rwa [ht hx])).symm
  have ha (j : Fin 4) : M (fun i => J i = j) = a j := hM _
  have hd' : M B = d z := by
    rw [hM]
    change _ = (G.neighborSet z).ncard
    rw [ncard_neighborSet_eq_card_filter]
    apply congrArg Finset.card
    ext x
    simp [hbk]
  have hu : M (fun i => P i = .inl 0) = d u := by
    rw [hM]
    change _ = (G.neighborSet u).ncard
    rw [ncard_neighborSet_eq_card_filter]
    apply congrArg Finset.card
    ext x
    simp [P, key, q, (hpal x).1]
  have hv : M (fun i => P i = .inl 1) = d v := by
    rw [hM]
    change _ = (G.neighborSet v).ncard
    rw [ncard_neighborSet_eq_card_filter]
    apply congrArg Finset.card
    ext x
    simp [P, key, q, (hpal x).2]
  let S : Finset V := univ.filter (fun x => L (key x))
  have hS : (S : Set V) = R := by
    ext x
    simp [S, hlk]
  have hRL : M L = R.ncard := by
    rw [hM, ← hS, Set.ncard_coe_finset]
  have hLR : W L L = 2*r := by
    rw [hW]
    change (∑ x ∈ S, #(S.filter (G.Adj x))) = _
    rw [← two_mul_induce_edgeSet_ncard G S, hS]
  have hb' (j : Fin 4) : W (fun i => J i = 0) (fun i => J i = j) = b 0 j := hW _ _
  have hm' : W (fun i => J i = 0) B = m := by
    rw [hW]
    apply sum_congr rfl
    intro x _
    apply congrArg Finset.card
    ext y
    simp [hbk, and_comm]
  have hzcolor : c z = 0 := (mem_filter.mp hz).2
  have hlarge {i : K} {x : V} (hx : x ∈ T i) (hi : i.2 = false) : n < 4*d x := by
    have h := congrArg Prod.snd (ht hx)
    change decide (4*d x ≤ n) = i.2 at h
    rw [hi, decide_eq_false_iff_not] at h
    exact Nat.lt_of_not_ge h
  have hlargeInd : G.IsIndepSet {x | n < 4*d x} := by
    intro x hx y hy _ hxy
    have hxy' := hmax x y hxy
    change n < 4*d x at hx
    change n < 4*d y at hy
    omega
  have hlargeCard : 8*M (fun i => i.2 = false) < 3*n := by
    have h := hI {x | n < 4*d x} hlargeInd
    rw [hM]
    rw [Set.ncard_eq_toFinset_card'] at h
    have heq : ({x | n < 4*d x} : Set V).toFinset =
        univ.filter (fun x => (key x).2 = false) := by
      ext x
      simp [key]
    rwa [← heq]
  have hecell (i j : K) : E i j = E j i ∧ E i j ≤ v₀ i*v₀ j ∧
      (P i = P j ∨ J i = J j ∨ (B i ∧ B j) ∨ (i.2 = false ∧ j.2 = false) → E i j = 0) := by
    refine ⟨part_edge_symm G key i j, part_edge_bound G key i j, ?_⟩
    intro h
    apply sum_eq_zero
    intro x hx
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y hy hxy
    rcases h with h | h | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact hp x y hxy ((hpk hx).trans (h.trans (hpk hy).symm))
    · exact c.valid hxy ((hck hx).trans (h.trans (hck hy).symm))
    · exact not_adj_of_cliqueFree_three hTF ((hbk x).mp (by rwa [ht hx])) hxy
        ((hbk y).mp (by rwa [ht hy]))
    · exact hlargeInd (hlarge hx hi) (hlarge hy hj) hxy.ne hxy
  have hzero (i : K) (hi : B i) (hz' : J i = 0 ∨ P i = p z) : v₀ i = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro x _ hx
    have hxt : x ∈ T i := mem_filter.mpr ⟨mem_univ _, hx⟩
    have hzx := (hbk x).mp (by rwa [hx])
    rcases hz' with hc | hp'
    · exact c.valid hzx (hzcolor.trans (hc.symm.trans (hck hxt).symm))
    · exact hp z x hzx (hp'.symm.trans (hpk hxt).symm)
  obtain ⟨f, hf, hsq⟩ := part_moment_witness G key
  have hrow (i : K) : (∑ j, E i j) = ∑ x ∈ T i, d x := part_row_eq G key i
  have hrows (i : K) : (∑ j, E i j)^2 ≤ v₀ i*f i ∧
      1000*(∑ j, E i j) ≤ 312*n*v₀ i ∧
      (B i → (∑ j, E i j) ≤ (d u+d v-d z)*v₀ i) ∧
      (if i.2 then 4*(∑ j, E i j) ≤ n*v₀ i else n*v₀ i ≤ 4*(∑ j, E i j)) := by
    refine ⟨hsq i, ?_, ?_, ?_⟩
    · rw [hrow, mul_sum]
      simpa [v₀, mul_comm] using
        (sum_le_sum (s := T i) fun x _ => (hdeg x).le)
    · intro hi
      rw [hrow]
      have hh (x : V) (hx : x ∈ T i) : d x ≤ d u+d v-d z := by
        have := hmax z x ((hbk x).mp (by rwa [ht hx]))
        omega
      simpa [v₀, mul_comm] using (sum_le_sum (s := T i) hh)
    · rw [hrow, mul_sum]
      cases hi : i.2
      · simp only [Bool.false_eq_true, if_false]
        have hh (x : V) (hx : x ∈ T i) : n ≤ 4*d x := by
          have h := congrArg Prod.snd (ht hx)
          change decide (4*d x ≤ n) = i.2 at h
          rw [hi, decide_eq_false_iff_not] at h
          omega
        simpa [v₀, mul_comm] using (sum_le_sum (s := T i) hh)
      · simp only [if_true]
        have hh (x : V) (hx : x ∈ T i) : 4*d x ≤ n := by
          have h := congrArg Prod.snd (ht hx)
          change decide (4*d x ≤ n) = i.2 at h
          simpa [hi] using h
        simpa [v₀, mul_comm] using (sum_le_sum (s := T i) hh)
  have hlow : 0 < M (fun i => i.2 = true) := by
    obtain ⟨x, hx⟩ := hmin
    rw [hM]
    exact card_pos.mpr ⟨x, by simp [key, hx]⟩
  have hcut (w : Q → ℚ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
      (hmass : ((n/2 : ℕ) : ℚ) ≤ ∑ i, v₀ i*w i.1) :
      (n : ℚ)^2 < 25 * ∑ i, ∑ j, E i j*w i.1*w j.1 := by
    let w' : K → ℚ := fun i => w i.1
    have hmass' : ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (q x) := by
      rw [show (fun x => w (q x)) = (fun x => w' (key x)) from rfl, part_weight_mass]
      exact hmass
    have hq := hfloor w hw hmass'
    change (n : ℚ)^2 < 25* ∑ x, ∑ y, if G.Adj x y then w' (key x)*w' (key y) else 0 at hq
    rw [part_weight_quad] at hq
    exact hq
  have hnd : ∑ i, v₀ i = n := part_card_sum key
  have hrlo : n^2 < 25*(2*r) := by linarith only [hER50]
  have hrhi : 1000*(2*r) < 94*n^2 := by linarith only [hER47]
  let n₀ := ∑ i, v₀ i
  let aa (j : Fin 4) := M (fun i => J i = j)
  let uu := M (fun i => P i = .inl 0)
  let vv := M (fun i => P i = .inl 1)
  let zz := M B
  let mm := W (fun i => J i = 0) B
  have hn₀ : n₀ = n := hnd
  have haa (j : Fin 4) : aa j = a j := ha j
  have huu : uu = d u := hu
  have hvv : vv = d v := hv
  have hzz : zz = d z := hd'
  have hmm : mm = m := hm'
  have hcases := if h : (p z).isLeft = true then h₁ (p z) v₀ f E e h
    else h₂ (p z) v₀ f E e (Bool.eq_false_iff.mpr h)
  exact hcases
    (show 12 ≤ n₀ by rw [hn₀]; exact hn)
    (show 29*n₀^2 < 250*e by rw [hn₀]; exact he29)
    (show 8*e ≤ n₀^2 by rw [hn₀]; exact he8)
    (part_total_row_sum G key)
    (show 2*(∑ i, f i) ≤ n₀*e by rw [hf, hn₀]; exact hD)
    (show 11240*(∑ i, f i)+931*n₀^3 < 14163*n₀*e by rw [hf, hn₀]; exact hmom)
    hecell hzero
    (show ∀ i, (∑ j, E i j)^2 ≤ v₀ i*f i ∧
        1000*(∑ j, E i j) ≤ 312*n₀*v₀ i ∧
        (B i → (∑ j, E i j) ≤ (uu+vv-zz)*v₀ i) ∧
        (if i.2 then 4*(∑ j, E i j) ≤ n₀*v₀ i else n₀*v₀ i ≤ 4*(∑ j, E i j)) by
      rw [hn₀, huu, hvv, hzz]; exact hrows)
    hlow
    (show 8*M (fun i => i.2 = false) < 3*n₀ by rw [hn₀]; exact hlargeCard)
    (show zz ≤ aa 0 by rw [hzz, haa]; exact hd)
    (show 1000*zz < 312*n₀ by rw [hzz, hn₀]; exact hdeg z)
    (show uu ≤ vv by rw [huu, hvv]; exact hduv)
    (show 41*n₀ < 250*uu by rw [hn₀, huu]; exact h41)
    (show 4*e ≤ n₀*(uu+vv) by rw [hn₀, huu, hvv]; exact h4e)
    (show uu+vv+M L = n₀ by rw [huu, hvv, hRL, hn₀]; exact hsumR)
    (show n₀ ≤ 2*M L by rw [hn₀, hRL]; exact hR2)
    (show 125*M L < 67*n₀ by rw [hRL, hn₀]; exact hR67)
    (show n₀^2 < 25*W L L by rw [hn₀, hLR]; exact hrlo)
    (show 1000*W L L < 94*n₀^2 by rw [hLR, hn₀]; exact hrhi)
    (show aa 3 ≤ aa 2 by rw [haa, haa]; exact h32)
    (show aa 2 ≤ aa 1 by rw [haa, haa]; exact h21)
    (show aa 1 ≤ aa 0 by rw [haa, haa]; exact h10)
    (show 2*(aa 1+aa 2) ≤ n₀ by rw [haa, haa, hn₀]; exact hmid)
    (show 4*aa 2 ≤ n₀ by rw [haa, hn₀]; exact h2)
    (show 50*(aa 0)^2+4*n₀^2 < 29*aa 0*n₀ by rw [haa, hn₀]; exact hquad)
    (show 1000*aa 0 < 355*n₀ by rw [haa, hn₀]; exact ha355)
    (show 29*n₀ < 200*aa 3 by rw [haa, hn₀]; exact ha3)
    (show ∀ j ≠ 0, n₀^2*aa j < 25*(n₀-2*aa 0)*W (fun i => J i = 0) (fun i => J i = j) by
      intro j hj
      rw [hn₀, haa, haa, hb']
      exact hpair j hj)
    (show n₀ ≤ 2*(aa 0+zz) by rw [hn₀, haa, hzz]; exact hzhalf)
    (show n₀^2*zz < 25*(n₀-2*aa 0)*mm by rw [hn₀, haa, hzz, hmm]; exact hbz)
    (show n₀^2*aa 0 < 25*(n₀-2*zz)*mm by rw [hn₀, haa, hzz, hmm]; exact hba)
    (show let s₀ : ℚ := ((n₀ : ℚ)/2-zz)/(n₀-(aa 0 : ℚ)-zz)
      (n₀ : ℚ)^2 < 50*(s₀^2*(e-(n₀ : ℚ)^2*(n₀-(aa 0 : ℚ))/(25*(n₀-2*(aa 0 : ℚ)))) +
        s₀*(1-s₀)*(zz*(uu+(vv : ℚ)-zz)-mm)) by
      dsimp only
      rw [hn₀, haa, hzz, huu, hvv, hmm]
      exact hpoly)
    (show ∀ w : Q → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) → (↑(n₀/2) : ℚ) ≤ ∑ i, v₀ i*w i.1 →
      (n₀ : ℚ)^2 < 25 * ∑ i, ∑ j, E i j*w i.1*w j.1 by rw [hn₀]; exact hcut)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

