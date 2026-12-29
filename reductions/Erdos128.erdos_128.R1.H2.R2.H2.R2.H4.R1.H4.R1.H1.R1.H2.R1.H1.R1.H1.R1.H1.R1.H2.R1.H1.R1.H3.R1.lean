import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
Project the two root neighborhoods and the seven residual classes onto a
symmetric matrix of ordered edge counts. Keep the exact residual cycle,
degree bounds, and all half cuts constant on each of these nine cells.
The even and odd orders give separate arithmetic claims for the exact
integer half.
-/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1

private lemma sum_fibers_gen {V K M : Type} [Fintype V] [Fintype K] [DecidableEq K]
    [AddCommMonoid M] (g : V → K) (f : V → M) :
    ∑ x : V, f x = ∑ i : K, ∑ x ∈ univ.filter (g · = i), f x :=
  (Finset.sum_fiberwise_of_maps_to (g := g) (t := (Finset.univ : Finset K))
    (fun _ _ => Finset.mem_univ _) f).symm

private lemma part_row_eq {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → K) (i : K) :
    (∑ j : K, ∑ x ∈ univ.filter (g · = i), #((univ.filter (g · = j)).filter (G.Adj x))) =
      ∑ x ∈ univ.filter (g · = i), (G.neighborSet x).ncard := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ncard_neighborSet_eq_card_filter, Finset.card_filter]
  have hpart := (sum_fibers_gen g (fun y => if G.Adj x y then (1 : ℕ) else 0)).symm
  refine (Finset.sum_congr rfl fun j _ => ?_).trans hpart
  simp only [Finset.card_filter]

private lemma part_weight_mass {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (g : V → K) (w : K → ℚ) :
    ∑ x : V, w (g x) = ∑ i : K, (#(univ.filter (g · = i)) : ℚ) * w i := by
  rw [sum_fibers_gen g (fun x => w (g x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcon : ∑ x ∈ univ.filter (g · = i), w (g x) =
      ∑ _x ∈ univ.filter (g · = i), w i :=
    Finset.sum_congr rfl fun x hx => congrArg w (Finset.mem_filter.mp hx).2
  rw [hcon, Finset.sum_const, nsmul_eq_mul]

private lemma part_weight_quad {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → K) (w : K → ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then w (g x) * w (g y) else 0) =
      ∑ i : K, ∑ j : K,
        (((∑ x ∈ univ.filter (g · = i), #((univ.filter (g · = j)).filter (G.Adj x))) : ℕ) : ℚ) *
          w i * w j := by
  rw [sum_fibers_gen g (fun x => ∑ y : V, if G.Adj x y then w (g x) * w (g y) else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx1 : (∑ x ∈ univ.filter (g · = i), ∑ y : V, if G.Adj x y then w (g x) * w (g y) else 0) =
      ∑ x ∈ univ.filter (g · = i), ∑ j : K,
        ∑ y ∈ univ.filter (g · = j), if G.Adj x y then w i * w j else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [sum_fibers_gen g (fun y => if G.Adj x y then w (g x) * w (g y) else 0)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
  rw [hx1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma triple_count {V : Type} [Fintype V] (R : Set V) (c : R → Fin 7) (i : Fin 7) :
    {x : V | ∃ h : x∈R, c ⟨x,h⟩=i∨c ⟨x,h⟩=i+2∨c ⟨x,h⟩=i+4}.ncard =
      Nat.card {z : R // c z=i} + Nat.card {z : R // c z=i+2} +
        Nat.card {z : R // c z=i+4} := by
  let C (j : Fin 7) : Set R := {x | c x=j}
  have himage : Subtype.val '' (C i ∪ C (i+2) ∪ C (i+4)) =
      {x : V | ∃ h : x∈R, c ⟨x,h⟩=i∨c ⟨x,h⟩=i+2∨c ⟨x,h⟩=i+4} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases hz with (ha|hb)|hc
      · exact ⟨z.property, Or.inl ha⟩
      · exact ⟨z.property, Or.inr (Or.inl hb)⟩
      · exact ⟨z.property, Or.inr (Or.inr hc)⟩
    · rintro ⟨hx, ha|hb|hc⟩
      · exact ⟨⟨x,hx⟩, Or.inl (Or.inl ha), rfl⟩
      · exact ⟨⟨x,hx⟩, Or.inl (Or.inr hb), rfl⟩
      · exact ⟨⟨x,hx⟩, Or.inr hc, rfl⟩
  have h₁ : Disjoint (C i) (C (i+2)) := by
    refine Set.disjoint_left.mpr fun _ hx hy => ?_
    exact (by decide : ∀ j : Fin 7, j ≠ j+2) i (hx.symm.trans hy)
  have h₂ : Disjoint (C i ∪ C (i+2)) (C (i+4)) := by
    refine Set.disjoint_left.mpr fun _ hx hy => ?_
    rcases hx with hx | hx
    · exact (by decide : ∀ j : Fin 7, j ≠ j+4) i (hx.symm.trans hy)
    · exact (by decide : ∀ j : Fin 7, j+2 ≠ j+4) i (hx.symm.trans hy)
  rw [← himage, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_union_eq h₂, Set.ncard_union_eq h₁]
  rfl

def H1 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ)
    (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ) (i : Fin 7),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j+s (j+2)+s (j+4); let k := f i
  let r := ∑ j,s j*s (j+1)
  let q j := s (j+1)+s (j-1)
  12 ≤ n → 2*(n/2)=n → 197*n^2 < 2000*e → 9*e ≤ n^2 →
  (∑ j,m j)=n → (∀ j,0 < s j) → 93*n < 500*a → a ≤ b →
  n < 2*(a+b) → 8*(a+b) < 5*n → 200*b < 69*n →
  3*n^2 < 500*r → 250*r < 11*n^2 →
  n/2 ≤ a+k → b < k → 8*k < 3*n → (∀ j,f j ≤ k) →
  (∀ x y,B x y=B y x ∧ B x y ≤ m x*m y) →
  (∀ x : Fin 2,B (.inl x) (.inl x)=0) →
  (∀ j l,B (.inr j) (.inr l)=if j+1=l∨l+1=j then s j*s l else 0) →
  (∑ x,∑ y,B x y)=2*e →
  (∀ x,200*(∑ y,B x y) ≤ 69*n*m x) →
  (∑ y,B (.inl 0) y) ≤ a*b → (∑ y,B (.inl 1) y) ≤ a*b →
  (∀ j,2*B (.inr j) (.inl 0) ≤ s j*(n-2*(b+q j)) ∧
       2*B (.inr j) (.inl 1) ≤ s j*(n-2*(a+q j))) →
  (∀ j,2*(∑ x : Fin 2,B (.inr (j+1)) (.inl x)) ≤ s (j+1)*(n-2*f j) ∧
       2*(∑ x : Fin 2,B (.inr (j+3)) (.inl x)) ≤ s (j+3)*(n-2*f j)) →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x∧w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ)*w x →
    (n : ℚ)^2 < 25*∑ x,∑ y,(B x y : ℚ)*w x*w y) →
  False

def H2 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ)
    (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ) (i : Fin 7),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j+s (j+2)+s (j+4); let k := f i
  let r := ∑ j,s j*s (j+1)
  let q j := s (j+1)+s (j-1)
  12 ≤ n → 2*(n/2)+1=n → 197*n^2 < 2000*e → 9*e ≤ n^2 →
  (∑ j,m j)=n → (∀ j,0 < s j) → 93*n < 500*a → a ≤ b →
  n < 2*(a+b) → 8*(a+b) < 5*n → 200*b < 69*n →
  3*n^2 < 500*r → 250*r < 11*n^2 →
  n/2 ≤ a+k → b < k → 8*k < 3*n → (∀ j,f j ≤ k) →
  (∀ x y,B x y=B y x ∧ B x y ≤ m x*m y) →
  (∀ x : Fin 2,B (.inl x) (.inl x)=0) →
  (∀ j l,B (.inr j) (.inr l)=if j+1=l∨l+1=j then s j*s l else 0) →
  (∑ x,∑ y,B x y)=2*e →
  (∀ x,200*(∑ y,B x y) ≤ 69*n*m x) →
  (∑ y,B (.inl 0) y) ≤ a*b → (∑ y,B (.inl 1) y) ≤ a*b →
  (∀ j,2*B (.inr j) (.inl 0) ≤ s j*(n-2*(b+q j)) ∧
       2*B (.inr j) (.inl 1) ≤ s j*(n-2*(a+q j))) →
  (∀ j,2*(∑ x : Fin 2,B (.inr (j+1)) (.inl x)) ≤ s (j+1)*(n-2*f j) ∧
       2*(∑ x : Fin 2,B (.inr (j+3)) (.inl x)) ≤ s (j+3)*(n-2*f j)) →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x∧w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ)*w x →
    (n : ℚ)^2 < 25*∑ x,∑ y,(B x y : ℚ)*w x*w y) →
  False

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro even odd V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
    c surj hc obs he hrdeg hsize hprofile pair_cap root_cap cut i hmaxT hcov hvT floorU floorV
  classical
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  let d (x : V) := (N x).ncard
  let n := Fintype.card V
  let K := Fin 2 ⊕ Fin 7
  let A (r : Fin 2) : V := if r=0 then u else v
  let g (x : V) : K :=
    if hx : x∈R then .inr (c ⟨x,hx⟩)
    else if x∈N u then .inl 0 else .inl 1
  let C (j : K) := univ.filter (g · = j)
  let m (j : K) := #(C j)
  let B (j l : K) := ∑ x ∈ C j, #((C l).filter (G.Adj x))
  have hdis : Disjoint (N u) (N v) :=
    Set.disjoint_left.mpr fun _ hx hy => not_adj_of_cliqueFree_three htf huv hy hx
  have hCr (j : Fin 7) (x : V) :
      x∈C (.inr j) ↔ ∃ hx : x∈R, c ⟨x,hx⟩=j := by
    by_cases hx : x∈R
    · simp [C, g, hx]
      exact ⟨Sum.inr.inj, congrArg Sum.inr⟩
    · by_cases hu : x∈N u <;> simp [C, g, hx, hu]
  have hCl (r : Fin 2) (x : V) :
      x∈C (.inl r) ↔ G.Adj (A r) x := by
    fin_cases r
    · change x∈C (.inl 0) ↔ x∈N u
      by_cases hx : x∈R
      · exact iff_of_false (by simp [C,g,hx]) (fun h => hx.2 (Or.inl h))
      · by_cases hu : x∈N u <;> simp [C,g,hx,hu]
        decide
    · change x∈C (.inl 1) ↔ x∈N v
      by_cases hx : x∈R
      · exact iff_of_false (by simp [C,g,hx]) (fun h => hx.2 (Or.inr h))
      · by_cases hu : x∈N u
        · exact iff_of_false (by simp [C,g,hx,hu]; decide) (Set.disjoint_left.mp hdis hu)
        · have hv : x∈N v := by
            by_contra hv
            exact hx ⟨Set.mem_univ _, fun hx' => hx'.elim hu hv⟩
          simp [C,g,hx,hu,hv]
  have hl (r : Fin 2) : m (.inl r)=d (A r) := by
    change #(C (.inl r)) = _
    rw [show C (.inl r) = univ.filter (G.Adj (A r)) by ext x; simp [hCl]]
    exact (ncard_neighborSet_eq_card_filter G _).symm
  have hs (j : Fin 7) : m (.inr j)=Nat.card {x : R // c x=j} := by
    change #(C (.inr j)) = _
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact {
      toFun := fun x => ⟨⟨x.1, ((hCr j x.1).mp x.2).choose⟩, ((hCr j x.1).mp x.2).choose_spec⟩
      invFun := fun x => ⟨x.1.1, (hCr j x.1.1).mpr ⟨x.1.2,x.2⟩⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext (Subtype.ext rfl) }
  have hk : m (.inr i)+m (.inr (i+2))+m (.inr (i+4)) =
      {x : V | ∃ hx : x∈R, c ⟨x,hx⟩=i∨c ⟨x,hx⟩=i+2∨c ⟨x,hx⟩=i+4}.ncard := by
    simpa only [hs] using (triple_count R c i).symm
  have hspos (j : Fin 7) : 0 < m (.inr j) := by
    obtain ⟨x,hx⟩ := surj j
    exact Finset.card_pos.mpr ⟨x.1, (hCr j x.1).mpr ⟨x.2,hx⟩⟩
  have hm : (∑ j,m j)=n := by
    simpa [m,C,n] using (sum_fibers_gen g (fun _ => (1 : ℕ))).symm
  have hb (j l : K) : B j l=B l j ∧ B j l ≤ m j*m l := by
    constructor
    · simp only [B, Finset.card_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
        if_congr (G.adj_comm x y) rfl rfl
    · calc
        B j l ≤ ∑ _x ∈ C j, m l :=
          Finset.sum_le_sum fun x _ => Finset.card_filter_le _ _
        _ = m j*m l := by simp [m]
  have hdiag (r : Fin 2) : B (.inl r) (.inl r)=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro y hy hadj
    exact (G.isIndepSet_neighborSet_of_triangleFree htf (A r))
      ((hCl r x).mp hx) ((hCl r y).mp hy) hadj.ne hadj
  have hcycle (j l : Fin 7) :
      B (.inr j) (.inr l)=if j+1=l∨l+1=j then m (.inr j)*m (.inr l) else 0 := by
    have hlink (x : V) (hx : x∈C (.inr j)) (y : V) (hy : y∈C (.inr l)) :
        G.Adj x y ↔ j+1=l∨l+1=j := by
      obtain ⟨hx', ex⟩ := (hCr j x).mp hx
      obtain ⟨hy', ey⟩ := (hCr l y).mp hy
      simpa only [ex,ey] using hc ⟨x,hx'⟩ ⟨y,hy'⟩
    split_ifs with h
    · calc
        B (.inr j) (.inr l) = ∑ _x ∈ C (.inr j), m (.inr l) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.filter_true_of_mem fun y hy => (hlink x hx y hy).mpr h]
        _ = m (.inr j)*m (.inr l) := by simp [m]
    · apply Finset.sum_eq_zero
      intro x hx
      exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun y hy e => h ((hlink x hx y hy).mp e))
  have hrow (j : K) : (∑ l, B j l) = ∑ x∈C j, d x :=
    part_row_eq G g j
  have hedgeSum : (∑ j,∑ l,B j l)=2*G.edgeSet.ncard := by
    rw [show (∑ j,∑ l,B j l)=∑ x : V,d x by
      simp_rw [hrow]; exact (sum_fibers_gen g d).symm]
    exact (two_mul_edgeSet_ncard G).symm
  have hdegSum (j : K) : 200*(∑ l,B j l) ≤ 69*n*m j := by
    rw [hrow,Finset.mul_sum]
    calc
      _ ≤ ∑ _x∈C j, 69*n := Finset.sum_le_sum fun x _ => (hdeg x).le
      _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul]; exact mul_comm _ _
  have hrootSum (r : Fin 2) : (∑ l,B (.inl r) l) ≤ d u*d v := by
    rw [hrow]
    have bound (x : V) (hx : x∈C (.inl r)) : d x ≤ d (A (1-r)) := by
      have h := hmax _ _ ((hCl r x).mp hx)
      change d (A r)+d x ≤ d u+d v at h
      fin_cases r
      · change d u+d x ≤ d u+d v at h
        change d x ≤ d v
        omega
      · change d v+d x ≤ d u+d v at h
        change d x ≤ d u
        omega
    calc
      _ ≤ ∑ _x∈C (.inl r), d (A (1-r)) := Finset.sum_le_sum fun x hx => bound x hx
      _ = m (.inl r)*d (A (1-r)) := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ = _ := by fin_cases r <;> simp [hl, A, mul_comm]
  have hleft (r : Fin 2) (x : V) :
      #((C (.inl r)).filter (G.Adj x)) ≤ ((N x \ R) \ N (A (1-r))).ncard := by
    rw [Set.ncard_eq_toFinset_card']
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hy, hxy⟩ := Finset.mem_filter.mp hy
    rw [Set.mem_toFinset]
    have hym := (hCl r y).mp hy
    fin_cases r
    · change y∈N u at hym
      exact ⟨⟨hxy, fun h => h.2 (Or.inl hym)⟩, Set.disjoint_left.mp hdis hym⟩
    · change y∈N v at hym
      exact ⟨⟨hxy, fun h => h.2 (Or.inr hym)⟩, Set.disjoint_right.mp hdis hym⟩
  have hrootCap (j : Fin 7) (r : Fin 2) :
      2*B (.inr j) (.inl r) ≤ m (.inr j)*
        (n-2*(d (A (1-r))+m (.inr (j+1))+m (.inr (j-1)))) := by
    dsimp only [B]
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _x∈C (.inr j), (n-2*(d (A (1-r))+m (.inr (j+1))+m (.inr (j-1)))) := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨hx', eq⟩ := (hCr j x).mp hx
        have h := root_cap ⟨x,hx'⟩ (A (1-r)) (by fin_cases r <;> simp [A])
        rw [eq, ← hs, ← hs] at h
        change 2*(d (A (1-r))+((N x \ R) \ N (A (1-r))).ncard +
          m (.inr (j+1))+m (.inr (j-1))) < n at h
        have hle := hleft r x
        omega
      _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
  have hout (x : V) :
      (∑ r : Fin 2, #((C (.inl r)).filter (G.Adj x))) ≤ (N x \ R).ncard := by
    rw [Fin.sum_univ_two, Set.ncard_eq_toFinset_card', ← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      intro y hy
      rw [Finset.mem_union] at hy
      rw [Set.mem_toFinset]
      rcases hy with hy | hy
      · obtain ⟨hy, hxy⟩ := Finset.mem_filter.mp hy
        exact ⟨hxy, fun h => h.2 (Or.inl ((hCl 0 y).mp hy))⟩
      · obtain ⟨hy, hxy⟩ := Finset.mem_filter.mp hy
        exact ⟨hxy, fun h => h.2 (Or.inr ((hCl 1 y).mp hy))⟩
    · exact Finset.disjoint_left.mpr fun y hy hz =>
        Set.disjoint_left.mp hdis ((hCl 0 y).mp (Finset.mem_filter.mp hy).1)
          ((hCl 1 y).mp (Finset.mem_filter.mp hz).1)
  have hpairCap (j l : Fin 7) (hl' : l=j+1∨l=j+3) :
      2*(∑ r : Fin 2,B (.inr l) (.inl r)) ≤ m (.inr l)*
        (n-2*(m (.inr j)+m (.inr (j+2))+m (.inr (j+4)))) := by
    dsimp only [B]
    rw [Finset.sum_comm, Finset.mul_sum]
    calc
      _ ≤ ∑ _x∈C (.inr l), (n-2*(m (.inr j)+m (.inr (j+2))+m (.inr (j+4)))) := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨hx', eq⟩ := (hCr l x).mp hx
        have hd : (N x \ R).ncard+m (.inr j)+m (.inr (j+2))+m (.inr (j+4)) <
            n - ((N x \ R).ncard+m (.inr j)+m (.inr (j+2))+m (.inr (j+4))) := by
          rcases hl' with rfl | rfl
          · obtain ⟨y,hy⟩ := surj (j+3)
            have h := pair_cap j ⟨x,hx'⟩ y eq hy
            change 2*(((N x ∪ N y.1) \ R).ncard +
              Nat.card {z : R // c z=j}+Nat.card {z : R // c z=j+2}+
              Nat.card {z : R // c z=j+4}) < n at h
            rw [← hs j, ← hs (j+2), ← hs (j+4)] at h
            have hsub : (N x \ R).ncard ≤ ((N x ∪ N y.1) \ R).ncard :=
              Set.ncard_le_ncard fun _ hz => ⟨Or.inl hz.1,hz.2⟩
            omega
          · obtain ⟨y,hy⟩ := surj (j+1)
            have h := pair_cap j y ⟨x,hx'⟩ hy eq
            change 2*(((N y.1 ∪ N x) \ R).ncard +
              Nat.card {z : R // c z=j}+Nat.card {z : R // c z=j+2}+
              Nat.card {z : R // c z=j+4}) < n at h
            rw [← hs j, ← hs (j+2), ← hs (j+4)] at h
            have hsub : (N x \ R).ncard ≤ ((N y.1 ∪ N x) \ R).ncard :=
              Set.ncard_le_ncard fun _ hz => ⟨Or.inr hz.1,hz.2⟩
            omega
        have h := hout x
        omega
      _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
  have hTind :
      G.IsIndepSet {x : V | ∃ hx : x∈R, c ⟨x,hx⟩=i∨c ⟨x,hx⟩=i+2∨c ⟨x,hx⟩=i+4} := by
    rintro x ⟨hx,hxC⟩ y ⟨hy,hyC⟩ _ hxy
    exact (by decide : ∀ i a b : Fin 7, (a=i∨a=i+2∨a=i+4) →
      (b=i∨b=i+2∨b=i+4) → ¬(a+1=b∨b+1=a))
      i _ _ hxC hyC ((hc ⟨x,hx⟩ ⟨y,hy⟩).mp hxy)
  have hcut (w : K → ℚ) (hw : ∀ j,0 ≤ w j∧w j ≤ 1)
      (hmass : (↑(n/2) : ℚ) ≤ ∑ j,(m j : ℚ)*w j) :
      (n : ℚ)^2 < 25*∑ j,∑ l,(B j l : ℚ)*w j*w l := by
    have h := cut (w ∘ g) (fun x => hw (g x)) (by simpa only [Function.comp_apply, part_weight_mass g w] using hmass)
    simpa only [Function.comp_apply, part_weight_quad G g w] using h
  have ha : m (.inl 0)=d u := hl 0
  have hb' : m (.inl 1)=d v := hl 1
  have hrcLo : 3*n^2 < 500*(∑ j,m (.inr j)*m (.inr (j+1))) := by
    simp only [hs]
    rw [← he]
    exact hrlo
  have hrcHi : 250*(∑ j,m (.inr j)*m (.inr (j+1))) < 11*n^2 := by
    simp only [hs]
    rw [← he]
    exact hrhi
  exfalso
  by_cases parity : 2*(n/2)=n
  <;> first
  | refine even n _ m B i hn parity ?_ ?_ hm hspos ?_ ?_ ?_ ?_ ?_ hrcLo hrcHi
      ?_ ?_ ?_ ?_ hb hdiag hcycle hedgeSum hdegSum ?_ ?_ ?_ ?_ hcut
  | have parity' : 2*(n/2)+1=n := by omega
    refine odd n _ m B i hn parity' ?_ ?_ hm hspos ?_ ?_ ?_ ?_ ?_ hrcLo hrcHi
      ?_ ?_ ?_ ?_ hb hdiag hcycle hedgeSum hdegSum ?_ ?_ ?_ ?_ hcut
  all_goals
    try dsimp only
    first
    | exact helo
    | exact hehi
    | rw [ha]; exact hdu
    | rw [ha,hb']; exact hord
    | rw [ha,hb']; exact hheavy
    | rw [ha,hb']; exact hsum
    | rw [hb']; exact hdeg v
    | rw [ha,hk]; exact hcov
    | rw [hb',hk]; exact hvT
    | rw [hk]; exact hind _ hTind
    | intro j; rw [hk]; simpa only [hs] using hmaxT j
    | rw [ha,hb']; exact hrootSum 0
    | rw [ha,hb']; exact hrootSum 1
    | intro j
      constructor
      · simpa only [A, show (1 : Fin 2)-0=1 by decide, show ¬(1 : Fin 2)=0 by decide,
          if_false, hb', add_assoc] using hrootCap j 0
      · simpa only [A, show (1 : Fin 2)-1=0 by decide, if_pos rfl, ha, add_assoc]
          using hrootCap j 1
    | intro j; exact ⟨hpairCap j _ (Or.inl rfl),hpairCap j _ (Or.inr rfl)⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
