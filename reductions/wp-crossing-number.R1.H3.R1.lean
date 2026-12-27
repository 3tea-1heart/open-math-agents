import OMAReductions.R_wp_crossing_number_R1

/-!
For a directed pair let k be half the absolute side imbalance, rounded
down, and let e be the parity of the number of other points. The loss
from the largest possible side product is k(k+e). Charge 1+e for each
unbalanced pair. Only pairs with k at least two contribute to the
remaining cost. This separates the halving count from the far tail.

The first problem asks for integral representatives of finite profiles.
The second concerns only a record on the integral grid. A candidate
beaten at a smaller or equal halving count needs no further comparison.
-/

namespace OMA.R_wp_crossing_number_R1_H3_R1

open Finset OMA.S_wp_crossing_number
open scoped Classical
noncomputable section

private def leftCount (A : Finset P) (p q : P) : ℕ :=
  (A.filter fun r => 0 < side p q r).card

private def rightCount (A : Finset P) (p q : P) : ℕ :=
  (A.filter fun r => side p q r < 0).card

private def depth (A : Finset P) (z : P × P) : ℕ :=
  ((leftCount A z.1 z.2 : ℤ) - rightCount A z.1 z.2).natAbs / 2

private def profile (A : Finset P) (f : ℕ → ℕ) : ℕ :=
  ∑ z ∈ A.offDiag, f (depth A z)

private def central (A : Finset P) : ℕ := profile A (fun k => if k = 0 then 1 else 0)

private def tailCost (A : Finset P) : ℕ :=
  profile A (fun k => (k - 1) * (k + 1 + (A.card - 2) % 2))

private def price (n : ℕ) : ℕ := 1 + (n - 2) % 2

private def grid (A : Finset P) : Prop :=
  ∀ p ∈ A, ∀ i : Fin 2, ∃ z : ℤ, p i = z

private lemma reverse_depth (A : Finset P) (p q : P) :
    depth A (q,p) = depth A (p,q) := by
  have swap (x y : P) : leftCount A x y = rightCount A y x := by
    unfold leftCount rightCount
    congr 1
    apply filter_congr
    intro r _
    have h : side y x r = -side x y r := by unfold side; ring
    rw [h, neg_lt_zero]
  unfold depth
  simp only [swap]
  omega

private lemma central_eq (A : Finset P) : central A = 2 * halvingLines A := by
  let edge (z : P × P) : Finset P := {z.1,z.2}
  have maps : ∀ z ∈ A.offDiag, edge z ∈ A.powersetCard 2 := by
    intro z hz
    obtain ⟨hp,hq,hne⟩ := mem_offDiag.mp hz
    exact mem_powersetCard.mpr ⟨insert_subset hp (singleton_subset_iff.mpr hq), card_pair hne⟩
  unfold central profile halvingLines
  rw [← sum_fiberwise_of_maps_to maps, card_filter, mul_sum]
  apply sum_congr rfl
  intro T hT
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hT
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
  have hp := hs (show p ∈ ({p,q} : Finset P) by simp)
  have hq := hs (show q ∈ ({p,q} : Finset P) by simp)
  have orient (x y : P) (hx : x ∈ ({p,q} : Finset P))
      (hy : y ∈ ({p,q} : Finset P)) (hxy : x ≠ y) :
      (x,y) = (p,q) ∨ (x,y) = (q,p) := by
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  have fiber : (A.offDiag.filter fun z => edge z = {p,q}) = {(p,q),(q,p)} := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨hz,he⟩ := mem_filter.mp h
      simp only [mem_insert,mem_singleton]
      apply orient x y _ _ (mem_offDiag.mp hz).2.2
      · rw [← he]; simp [edge]
      · rw [← he]; simp [edge]
    · simp only [mem_insert,mem_singleton, Prod.mk.injEq]
      rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
        simp [mem_offDiag,edge,hp,hq,hpq,hpq.symm,pair_comm]
  have test : (∃ x ∈ ({p,q} : Finset P), ∃ y ∈ ({p,q} : Finset P), x ≠ y ∧
      ((leftCount A x y : ℤ) - rightCount A x y).natAbs ≤ 1) ↔ depth A (p,q) = 0 := by
    constructor
    · rintro ⟨x,hx,y,hy,hxy,h⟩
      have hz : depth A (x,y) = 0 := by unfold depth; dsimp; omega
      rcases orient x y hx hy hxy with he | he
      · rwa [he] at hz
      · rwa [he, reverse_depth] at hz
    · intro h
      refine ⟨p, by simp, q, by simp, hpq, ?_⟩
      unfold depth at h
      dsimp at h
      omega
  unfold leftCount rightCount at test
  rw [fiber, sum_pair (by simp [hpq] : (p,q) ≠ (q,p)), reverse_depth A p q,
    if_congr test rfl rfl, two_mul]

private lemma loss (x y m : ℕ) (hs : x + y = m) :
    let k := ((x : ℤ) - y).natAbs / 2
    x*y + (k-1)*(k+1+m%2) + (1+m%2) =
      (m/2)*((m+1)/2) + (1+m%2)*(if k = 0 then 1 else 0) := by
  intro k
  have split : x*y + k*(k+m%2) = (m/2)*((m+1)/2) := by
    have h : (m/2 = x+k ∧ (m+1)/2 = x+k+m%2 ∧ y = x+2*k+m%2) ∨
        (m/2 = y+k ∧ (m+1)/2 = y+k+m%2 ∧ x = y+2*k+m%2) := by
      dsimp [k]
      omega
    rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> rw [a,b,c] <;> ring
  by_cases hz : k = 0
  · simp [hz] at split ⊢
    exact split
  · rw [if_neg hz, mul_zero, add_zero, ← split]
    have hk : k - 1 + 1 = k := by omega
    nlinarith [congrArg (fun t => t * (k+1+m%2)) hk]

private lemma no_zero {A : Finset P} (hA : GeneralPosition A)
    {p q r : P} (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
    (hne : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) : side p q r ≠ 0 := by
  intro hz
  have hi : ∃ i : Fin 2, q i - p i ≠ 0 := by
    by_contra! h
    exact hne (by ext i; exact (sub_eq_zero.mp (h i)).symm)
  obtain ⟨i,hi⟩ := hi
  have proportional (j : Fin 2) :
      (q i - p i) * (r j - p j) = (q j - p j) * (r i - p i) := by
    unfold side at hz
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  apply hA {r,p,q} (insert_subset hr (insert_subset hp (singleton_subset_iff.mpr hq)))
    (by rw [card_insert_of_notMem (by simp [hrp,hrq]), card_pair hne])
  rw [collinear_iff_of_mem (p₀ := p) (by simp)]
  refine ⟨q - p, ?_⟩
  intro x hx
  simp only [mem_coe, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · refine ⟨(x i - p i) / (q i - p i), ?_⟩
    ext j
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    linarith [proportional j]
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

private lemma split_sides {A : Finset P} (hA : GeneralPosition A)
    {p q : P} (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) :
    leftCount A p q + rightCount A p q = A.card - 2 := by
  have hd : Disjoint (A.filter fun r => 0 < side p q r)
      (A.filter fun r => side p q r < 0) := by
    exact disjoint_left.mpr fun _ hx hy => (mem_filter.mp hx).2.asymm (mem_filter.mp hy).2
  have hu : (A.filter fun r => 0 < side p q r) ∪ (A.filter fun r => side p q r < 0)
      = A \ {p,q} := by
    ext r
    by_cases hrp : r = p
    · subst r
      simp [show side p q p = 0 by unfold side; ring]
    by_cases hrq : r = q
    · subst r
      simp [show side p q q = 0 by unfold side; ring]
    by_cases hr : r ∈ A
    · have h := (no_zero hA hp hq hr hne hrp hrq).symm
      simp [hr, hrp, hrq, h]
    · simp [hr]
  unfold leftCount rightCount
  rw [← card_union_of_disjoint hd, hu,
    card_sdiff_of_subset (insert_subset hp (singleton_subset_iff.mpr hq)), card_pair hne]

private def score (A : Finset P) : ℕ :=
  ∑ p ∈ A, ∑ q ∈ A, leftCount A p q * rightCount A p q

private lemma balance {A : Finset P} (hA : GeneralPosition A) :
    score A + tailCost A + (A.card * A.card - A.card) * price A.card =
    (A.card * A.card - A.card) * ((A.card - 2) / 2 * ((A.card - 2 + 1) / 2)) +
      price A.card * central A := by
  have hs : score A = ∑ z ∈ A.offDiag, leftCount A z.1 z.2 * rightCount A z.1 z.2 := by
    let F (z : P × P) := leftCount A z.1 z.2 * rightCount A z.1 z.2
    change (∑ p ∈ A, ∑ q ∈ A, F (p,q)) = ∑ z ∈ A.offDiag, F z
    rw [← sum_product A A F]
    symm
    apply sum_subset
    · intro z hz
      exact mem_product.mpr ⟨(mem_offDiag.mp hz).1,(mem_offDiag.mp hz).2.1⟩
    · rintro ⟨p,q⟩ hz hout
      obtain ⟨hp,hq⟩ := mem_product.mp hz
      have he : p = q := by
        by_contra h
        exact hout (mem_offDiag.mpr ⟨hp,hq,h⟩)
      subst q
      have hz' (r : P) : side p p r = 0 := by unfold side; ring
      simp [F,leftCount,hz']
  have h := sum_congr (s₁ := A.offDiag) rfl (fun z hz =>
    loss (leftCount A z.1 z.2) (rightCount A z.1 z.2) (A.card - 2)
      (split_sides hA (mem_offDiag.mp hz).1 (mem_offDiag.mp hz).2.1 (mem_offDiag.mp hz).2.2))
  rw [hs]
  simp only [sum_add_distrib, sum_const, smul_eq_mul, offDiag_card, ← mul_sum, ← Nat.mul_add] at h
  exact h

/-- Realize the depth distribution on an integer grid, keeping a triangular
hull when the original configuration has one. -/
def H1 : Prop :=
  let leftCount (A : Finset P) (p q : P) : ℕ :=
    (A.filter fun r => 0 < side p q r).card
  let rightCount (A : Finset P) (p q : P) : ℕ :=
    (A.filter fun r => side p q r < 0).card
  let depth (A : Finset P) (z : P × P) : ℕ :=
    ((leftCount A z.1 z.2 : ℤ) - rightCount A z.1 z.2).natAbs / 2
  let profile (A : Finset P) (f : ℕ → ℕ) : ℕ :=
    ∑ z ∈ A.offDiag, f (depth A z)
  let grid (A : Finset P) : Prop :=
    ∀ p ∈ A, ∀ i : Fin 2, ∃ z : ℤ, p i = z
  let triangular (A : Finset P) : Prop :=
    ∃ T ⊆ A, T.card ≤ 3 ∧ (A : Set P) ⊆ convexHull ℝ (T : Set P)
  ∀ A : Finset P, GeneralPosition A →
    ∃ D : Finset P, GeneralPosition D ∧ grid D ∧ D.card = A.card ∧
      (triangular A → triangular D) ∧ ∀ f : ℕ → ℕ, profile D f = profile A f

/-- At a record among all lower or equal central counts, there must be
a higher count whose extra tail cost is strictly below the price of
the gain. It suffices to treat records where every higher count costs
strictly more in the tail. -/
def H2 : Prop :=
  let leftCount (A : Finset P) (p q : P) : ℕ :=
    (A.filter fun r => 0 < side p q r).card
  let rightCount (A : Finset P) (p q : P) : ℕ :=
    (A.filter fun r => side p q r < 0).card
  let depth (A : Finset P) (z : P × P) : ℕ :=
    ((leftCount A z.1 z.2 : ℤ) - rightCount A z.1 z.2).natAbs / 2
  let profile (A : Finset P) (f : ℕ → ℕ) : ℕ :=
    ∑ z ∈ A.offDiag, f (depth A z)
  let central (A : Finset P) : ℕ := profile A (fun k => if k = 0 then 1 else 0)
  let tailCost (A : Finset P) : ℕ :=
    profile A (fun k => (k - 1) * (k + 1 + (A.card - 2) % 2))
  let price (n : ℕ) : ℕ := 1 + (n - 2) % 2
  let grid (A : Finset P) : Prop :=
    ∀ p ∈ A, ∀ i : Fin 2, ∃ z : ℤ, p i = z
  let triangular (A : Finset P) : Prop :=
    ∃ T ⊆ A, T.card ≤ 3 ∧ (A : Set P) ⊆ convexHull ℝ (T : Set P)
  ∀ A : Finset P, GeneralPosition A → grid A → triangular A →
    (∃ B : Finset P, GeneralPosition B ∧ grid B ∧ B.card = A.card ∧ central A < central B) →
    (∀ D : Finset P, GeneralPosition D → grid D → D.card = A.card →
      central D ≤ central A →
      tailCost A ≤ tailCost D + price A.card * (central A - central D)) →
    (∀ D : Finset P, GeneralPosition D → grid D → D.card = A.card →
      central A < central D → tailCost A < tailCost D) →
    ∃ C : Finset P, GeneralPosition C ∧ grid C ∧ C.card = A.card ∧
      central A < central C ∧
      tailCost C - tailCost A < price A.card * (central C - central A)

theorem main : H1 → H2 → OMA.R_wp_crossing_number_R1.H3 := by
  intro realize improve A B hA hB hBA ht hlt
  change ∃ C : Finset P, GeneralPosition C ∧ C.card = A.card ∧ score A < score C
  obtain ⟨X,hX,gX,nX,tX,pX⟩ := realize A hA
  obtain ⟨Y,hY,gY,nY,_,pY⟩ := realize B hB
  change ∀ f, profile X f = profile A f at pX
  change ∀ f, profile Y f = profile B f at pY
  have cx : central X = central A := pX _
  have cy : central Y = central B := pY _
  have tx : tailCost X = tailCost A := by
    unfold tailCost
    rw [nX, pX]
  have gain : central X < central Y := by
    rw [cx,cy,central_eq,central_eq]
    omega
  by_contra! hmax
  have bound (D : Finset P) (hD : GeneralPosition D) (nD : D.card = X.card) :
      tailCost X + price X.card * central D ≤ tailCost D + price X.card * central X := by
    have bD := balance hD
    have bA := balance hA
    have hle := hmax D hD (nD.trans nX)
    rw [nD, nX] at bD
    rw [tx, nX, cx]
    omega
  have record : ∀ D : Finset P, GeneralPosition D → grid D → D.card = X.card →
      central D ≤ central X →
      tailCost X ≤ tailCost D + price X.card * (central X - central D) := by
    intro D hD _ nD hle
    have h := bound D hD nD
    have hm := Nat.mul_le_mul_left (price X.card) hle
    rw [Nat.mul_sub]
    omega
  have costly : ∀ D : Finset P, GeneralPosition D → grid D → D.card = X.card →
      central X < central D → tailCost X < tailCost D := by
    intro D hD _ nD hgt
    have h := bound D hD nD
    have hm := Nat.mul_lt_mul_of_pos_left hgt (show 0 < price X.card by unfold price; omega)
    omega
  obtain ⟨C,hC,_,nC,_,hcheap⟩ := improve X hX gX (tX ht)
    ⟨Y,hY,gY,by rw [nY,hBA,nX],gain⟩ record costly
  have h := bound C hC nC
  change tailCost C - tailCost X < price X.card * (central C - central X) at hcheap
  rw [Nat.mul_sub] at hcheap
  omega

end
end OMA.R_wp_crossing_number_R1_H3_R1
