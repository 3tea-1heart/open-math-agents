import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Aggregate ordered edge counts on the two root neighborhoods and the seven
cycle classes. For orders at most eighteen, use the smaller root neighborhood
and a covering independent triple. For larger orders retain the full
nine-cell cut condition and the integer bounds on each row.
-/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R2

def H1 : Prop :=
  ∀ (n a b k : ℕ), 12 ≤ n → n ≤ 18 → a ≤ b → 200*b < 69*n →
    n < 2*(a+b) → a+b+7 ≤ n → a+b+k+4 ≤ n → n/2 ≤ a+k →
    n^2 < 50*k*((n-1)/2-b-2) → False

def H2 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ)
    (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j+s (j+2)+s (j+4)
  let r := ∑ j,s j*s (j+1)
  let q j := s (j+1)+s (j-1)
  18 < n → 197*n^2 < 2000*e → 9*e ≤ n^2 →
  (∑ j,m j)=n → (∀ j,0 < s j) → 93*n < 500*a → a ≤ b →
  n < 2*(a+b) → 8*(a+b) < 5*n → 200*b < 69*n →
  3*n^2 < 500*r → 250*r < 11*n^2 →
  (∃ j,n/2 ≤ a+f j) →
  (∀ x y,B x y=B y x ∧ B x y ≤ m x*m y) →
  (∀ x : Fin 2,B (.inl x) (.inl x)=0) →
  (∀ j l,B (.inr j) (.inr l)=if j+1=l∨l+1=j then s j*s l else 0) →
  (∑ x,∑ y,B x y)=2*e →
  (∀ x,200*(∑ y,B x y) ≤ 69*n*m x) →
  (∑ y,B (.inl 0) y) ≤ a*b → (∑ y,B (.inl 1) y) ≤ a*b →
  (∀ j,B (.inr j) (.inl 0) ≤ s j*((n-1)/2-b-q j) ∧
       B (.inr j) (.inl 1) ≤ s j*((n-1)/2-a-q j)) →
  (∀ j,(∑ x : Fin 2,B (.inr (j+1)) (.inl x)) ≤ s (j+1)*((n-1)/2-f j) ∧
       (∑ x : Fin 2,B (.inr (j+3)) (.inl x)) ≤ s (j+3)*((n-1)/2-f j)) →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x∧w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ)*w x →
    (n : ℚ)^2 < 25*∑ x,∑ y,(B x y : ℚ)*w x*w y) →
  False

section Projection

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

private lemma small_order
    (small : H1) (n : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ)
    (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ) (i : Fin 7)
    (hn : 12 ≤ n) (hn18 : n ≤ 18) (hm : (∑ x,m x)=n)
    (hp : ∀ j : Fin 7,0 < m (.inr j))
    (hab : m (.inl 0) ≤ m (.inl 1)) (hb : 200*m (.inl 1) < 69*n)
    (hheavy : n < 2*(m (.inl 0)+m (.inl 1)))
    (hcov : n/2 ≤ m (.inl 0)+m (.inr i)+m (.inr (i+2))+m (.inr (i+4)))
    (hsym : ∀ x y,B x y=B y x ∧ B x y ≤ m x*m y)
    (hd : ∀ x : Fin 2,B (.inl x) (.inl x)=0)
    (hc : ∀ j l : Fin 7,B (.inr j) (.inr l)=
      if j+1=l∨l+1=j then m (.inr j)*m (.inr l) else 0)
    (hcap : ∀ j : Fin 7,B (.inr j) (.inl 0) ≤
      m (.inr j)*((n-1)/2-m (.inl 1)-m (.inr (j+1))-m (.inr (j-1))))
    (hcut : ∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x∧w x ≤ 1) →
      (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ)*w x →
      (n : ℚ)^2 < 25*∑ x,∑ y,(B x y : ℚ)*w x*w y) : False := by
  let g : Fin 7 → Fin 2 ⊕ Fin 7 := Sum.inr
  let L : Fin 2 ⊕ Fin 7 := .inl 0
  let a := m L
  let b := m (.inl 1)
  let s := m ∘ g
  let T : Finset (Fin 7) := {i,i+2,i+4}
  let k := ∑ j ∈ T,s j
  let P := ∑ j ∈ T,B (g j) L
  have hT : T.card=3 := (by decide : ∀ j : Fin 7, ({j,j+2,j+4} : Finset (Fin 7)).card=3) i
  have hne2 := (by decide : ∀ j : Fin 7,j ≠ j+2) i
  have hne4 := (by decide : ∀ j : Fin 7,j ≠ j+4) i
  have hne24 := (by decide : ∀ j : Fin 7,j+2 ≠ j+4) i
  have hk : k=s i+s (i+2)+s (i+4) := by
    simp [k,T,hne2,hne4,hne24,add_assoc]
  have hsum : a+b+(∑ j,s j)=n := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hm
    exact hm
  have h7 : 7 ≤ ∑ j,s j := by
    calc
      7 = ∑ _j : Fin 7, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => hp j
  have h4 : 4 ≤ ∑ j ∈ (univ \ T),s j := by
    have hcard : ((univ \ T)).card=4 := by rw [Finset.card_sdiff_of_subset (subset_univ T), hT]; decide
    calc
      4 = ∑ _j ∈ (univ \ T),(1 : ℕ) := by simp [hcard]
      _ ≤ _ := Finset.sum_le_sum fun j _ => hp j
  have hpart : (∑ j ∈ (univ \ T),s j)+k=∑ j,s j :=
    Finset.sum_sdiff (subset_univ T)
  have hup : P ≤ k*((n-1)/2-b-2) := by
    calc
      P ≤ ∑ j∈T,s j*((n-1)/2-b-2) := by
        refine Finset.sum_le_sum fun j _ => (hcap j).trans ?_
        exact Nat.mul_le_mul_left _ (by have h₁ := hp (j+1); have h₂ := hp (j-1); omega)
      _ = _ := (Finset.sum_mul ..).symm
  let U := T.image g
  let S := insert L U
  have hLU : L ∉ U := by simp [U,L,g]
  have hmass : ∑ x∈S,m x = a+k := by
    rw [Finset.sum_insert hLU, Finset.sum_image (fun j _ l _ e => Sum.inr.inj e)]
    rfl
  have hzero (x y : Fin 2 ⊕ Fin 7) (hx : x∈U) (hy : y∈U) : B x y=0 := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hy
    have hno := (by decide : ∀ i j l : Fin 7, j ∈ ({i,i+2,i+4} : Finset (Fin 7)) →
      l ∈ ({i,i+2,i+4} : Finset (Fin 7)) → ¬(j+1=l∨l+1=j)) i j l hj hl
    exact (hc j l).trans (if_neg hno)
  have hcross : (∑ y∈U,B y L)=P := by
    rw [Finset.sum_image (fun j _ l _ e => Sum.inr.inj e)]
  have hquad : ∑ x∈S,∑ y∈S,B x y=2*P := by
    change (∑ x∈insert L U,∑ y∈insert L U,B x y)=2*P
    simp_rw [Finset.sum_insert hLU]
    have hh (x : Fin 2 ⊕ Fin 7) (hx : x∈U) : (∑ y∈U,B x y)=0 :=
      Finset.sum_eq_zero fun y hy => hzero x y hx hy
    have h₁ : (∑ y∈U,B L y)=P := by
      exact (Finset.sum_congr rfl fun y _ => (hsym L y).1).trans hcross
    have h₂ : (∑ x∈U,(B x L+∑ y∈U,B x y))=P := by
      rw [← hcross]
      exact Finset.sum_congr rfl fun x hx => by rw [hh x hx, add_zero]
    rw [show B L L=0 from hd 0, h₁, h₂]
    omega
  let w (x : Fin 2 ⊕ Fin 7) : ℚ := if x∈S then 1 else 0
  have hw (x : Fin 2 ⊕ Fin 7) : 0 ≤ w x ∧ w x ≤ 1 := by
    simp only [w]; split <;> norm_num
  have hcov' : n/2 ≤ a+k := by rw [hk]; exact hcov.trans_eq (by ac_rfl)
  have hwMass : (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ)*w x := by
    simp only [w,mul_ite,mul_one,mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Nat.cast_sum, hmass]
    exact_mod_cast hcov'
  have hwQuad : (∑ x,∑ y,(B x y : ℚ)*w x*w y)=(2*P : ℕ) := by
    calc
      _ = ∑ x,if x∈S then ∑ y∈S,(B x y : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x∈S
        · simp only [w,hx,if_true,mul_one,mul_ite,mul_zero,← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
        · simp [w,hx]
      _ = _ := by
        simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Nat.cast_sum, hquad]
  have hpFloor := hcut w hw hwMass
  rw [hwQuad] at hpFloor
  have hnFloor : n^2 < 50*P := by exact_mod_cast (show (n : ℚ)^2 < 50*(P : ℚ) by
    push_cast at hpFloor; linarith)
  apply small n a b k hn hn18 hab hb hheavy (by omega) (by omega) hcov'
  calc
    n^2 < 50*P := hnFloor
    _ ≤ 50*k*((n-1)/2-b-2) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hup


set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro small large V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
    c surj hc obs he hrdeg hsize hprofile hv hu pair_cap root_cap cut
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
      B (.inr j) (.inl r) ≤ m (.inr j)*
        ((n-1)/2-d (A (1-r))-m (.inr (j+1))-m (.inr (j-1))) := by
    dsimp only [B]
    calc
      _ ≤ ∑ _x∈C (.inr j), ((n-1)/2-d (A (1-r))-m (.inr (j+1))-m (.inr (j-1))) := by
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
      (∑ r : Fin 2,B (.inr l) (.inl r)) ≤ m (.inr l)*
        ((n-1)/2-(m (.inr j)+m (.inr (j+2))+m (.inr (j+4)))) := by
    dsimp only [B]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _x∈C (.inr l), ((n-1)/2-(m (.inr j)+m (.inr (j+2))+m (.inr (j+4)))) := by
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
  obtain ⟨i, hi⟩ := hu
  have hcov : n/2 ≤ m (.inl 0)+m (.inr i)+m (.inr (i+2))+m (.inr (i+4)) := by
    rw [ha, hs, hs, hs]
    change Fintype.card V ≤ 2*(d u + Nat.card {x : R // c x=i}+
      Nat.card {x : R // c x=i+2}+Nat.card {x : R // c x=i+4})+1 at hi
    omega
  exfalso
  by_cases hn18 : n ≤ 18
  · exact small_order small n m B i hn hn18 hm hspos (by simpa only [ha,hb'] using hord)
      (by simpa only [hb'] using hdeg v) (by simpa only [ha,hb'] using hheavy)
      hcov hb hdiag hcycle (fun j => by simpa only [A, (show (1 : Fin 2)-0=1 by decide),
        (show (1 : Fin 2) ≠ 0 by decide), if_false, hb', Nat.sub_sub, add_assoc] using hrootCap j 0) hcut
  · refine large n _ m B (by omega) helo hehi hm hspos ?_ ?_ ?_ ?_ ?_
      hrcLo hrcHi ⟨i, by simpa only [add_assoc] using hcov⟩ hb hdiag hcycle hedgeSum hdegSum ?_ ?_ ?_ ?_ hcut
    · simpa only [ha] using hdu
    · simpa only [ha,hb'] using hord
    · simpa only [ha,hb'] using hheavy
    · simpa only [ha,hb'] using hsum
    · simpa only [hb'] using hdeg v
    · rw [ha,hb']; exact hrootSum 0
    · rw [ha,hb']; exact hrootSum 1
    · intro j
      constructor
      · simpa only [A, (show (1 : Fin 2)-0=1 by decide), (show (1 : Fin 2) ≠ 0 by decide),
          if_false, hb', Nat.sub_sub, add_assoc] using hrootCap j 0
      · simpa only [A, (show (1 : Fin 2)-1=0 by decide), if_pos rfl, ha, Nat.sub_sub, add_assoc] using hrootCap j 1
    · intro j; exact ⟨hpairCap j _ (Or.inl rfl),hpairCap j _ (Or.inr rfl)⟩

end Projection

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R2
