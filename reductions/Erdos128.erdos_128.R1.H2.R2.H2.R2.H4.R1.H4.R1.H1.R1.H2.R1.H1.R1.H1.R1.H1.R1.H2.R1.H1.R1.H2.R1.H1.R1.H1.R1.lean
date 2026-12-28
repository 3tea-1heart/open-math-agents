import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
Count edges between the two root neighborhoods and the seven cycle classes.
Keep the integer half-cut bound and the degree-sum bounds from the maximum root edge.
Split the larger root degree at three tenths and eight twenty-fifths of the order.
-/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ) (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ) (i : Fin 7),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j + s (j + 2) + s (j + 4); let k := f i
  let r := ∑ j,s j * s (j + 1)
  let q j := s (j + 1) + s (j-1)
  let A (x : Fin 2) := m (.inl x)
  let P x j := B (.inl x) (.inr j)+B (.inl x) (.inr (j+2))+B (.inl x) (.inr (j+4))
  let J := s i * q i + s (i + 2) * q (i + 2) + s (i + 4) * q (i + 4)
  (n=21∨23≤n∧n≠26) → a+b+k+4≤n → 10*b≤3*n →
  197 * n^2 < 2000 * e → 9 * e ≤ n^2 → (∑ j,m j) = n → (∀ j,0 < s j) →
  93 * n < 500 * a → 4 * a ≤ n → n < 2 * (a + b) → 8 * (a + b) < 5 * n → 200 * b < 69 * n →
  3 * n^2 < 500 * r → 250 * r < 11 * n^2 → n/2 ≤ a + k → a < k ∧ k ≤ b → (∀ j,f j ≤ k) →
  (∀ x y,B x y = B y x ∧ B x y ≤ m x * m y) →
  (∀ x : Fin 2,B (.inl x) (.inl x) = 0) →
  (∀ j l,B (.inr j) (.inr l) = if j + 1 = l ∨ l + 1 = j then s j * s l else 0) →
  (∑ x,∑ y,B x y) = 2 * e → (∀ x,200 * (∑ y,B x y) ≤ 69 * n * m x) →
  (∀ x : Fin 2,(∑ y,B (.inl x) y) ≤ a * b) →
  (∀ j, let l := j+1; s l*(∑ y,B (.inr j) y)+s j*(∑ y,B (.inr l) y) ≤ s j*s l*(a+b)) →
  (∀ j,2 * B (.inr j) (.inl 0) ≤ s j * (n-2 * (b + q j)) ∧ 2 * B (.inr j) (.inl 1) ≤ s j * (n-2 * (a + q j))) →
  (∀ j l,l = j + 1 ∨ l = j + 3 → 2 * (∑ x : Fin 2,B (.inr l) (.inl x)) ≤ s l * (n-2 * f j)) →
  (∀ x j,s (j + 1) * B (.inl x) (.inr j) + s j * B (.inl x) (.inr (j + 1)) ≤ m (.inl x) * s j * s (j + 1)) →
  n^2*a<50*P 0 i*(n/2-k) → n^2*k<50*P 1 i*(n/2-b) → P 0 i≤P 1 i →
  P 0 i + J ≤ k * ((n-1)/2-b) → P 1 i + J ≤ k * ((n-1)/2-a) → 2 * k ≤ J →
  (∀ x : Fin 2,(n:ℚ)^2*A x<50*((↑(n/2):ℚ)-A (1-x))*B (.inl x) (.inl (1-x))) →
  (∀ x j,n/2≤A x+f j → (n:ℚ)^2*A x<50*((↑(n/2):ℚ)-f j)*P x j) →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ) * w x →
    (n : ℚ)^2 < 25 * ∑ x,∑ y,(B x y : ℚ) * w x * w y) →
  False

def H2 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ) (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ) (i : Fin 7),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j + s (j + 2) + s (j + 4); let k := f i
  let r := ∑ j,s j * s (j + 1)
  let q j := s (j + 1) + s (j-1)
  let A (x : Fin 2) := m (.inl x)
  let P x j := B (.inl x) (.inr j)+B (.inl x) (.inr (j+2))+B (.inl x) (.inr (j+4))
  let J := s i * q i + s (i + 2) * q (i + 2) + s (i + 4) * q (i + 4)
  (n=21∨23≤n∧n≠26) → a+b+k+4≤n → (3*n<10*b∧25*b≤8*n) →
  197 * n^2 < 2000 * e → 9 * e ≤ n^2 → (∑ j,m j) = n → (∀ j,0 < s j) →
  93 * n < 500 * a → 4 * a ≤ n → n < 2 * (a + b) → 8 * (a + b) < 5 * n → 200 * b < 69 * n →
  3 * n^2 < 500 * r → 250 * r < 11 * n^2 → n/2 ≤ a + k → a < k ∧ k ≤ b → (∀ j,f j ≤ k) →
  (∀ x y,B x y = B y x ∧ B x y ≤ m x * m y) →
  (∀ x : Fin 2,B (.inl x) (.inl x) = 0) →
  (∀ j l,B (.inr j) (.inr l) = if j + 1 = l ∨ l + 1 = j then s j * s l else 0) →
  (∑ x,∑ y,B x y) = 2 * e → (∀ x,200 * (∑ y,B x y) ≤ 69 * n * m x) →
  (∀ x : Fin 2,(∑ y,B (.inl x) y) ≤ a * b) →
  (∀ j, let l := j+1; s l*(∑ y,B (.inr j) y)+s j*(∑ y,B (.inr l) y) ≤ s j*s l*(a+b)) →
  (∀ j,2 * B (.inr j) (.inl 0) ≤ s j * (n-2 * (b + q j)) ∧ 2 * B (.inr j) (.inl 1) ≤ s j * (n-2 * (a + q j))) →
  (∀ j l,l = j + 1 ∨ l = j + 3 → 2 * (∑ x : Fin 2,B (.inr l) (.inl x)) ≤ s l * (n-2 * f j)) →
  (∀ x j,s (j + 1) * B (.inl x) (.inr j) + s j * B (.inl x) (.inr (j + 1)) ≤ m (.inl x) * s j * s (j + 1)) →
  n^2*a<50*P 0 i*(n/2-k) → n^2*k<50*P 1 i*(n/2-b) → P 0 i≤P 1 i →
  P 0 i + J ≤ k * ((n-1)/2-b) → P 1 i + J ≤ k * ((n-1)/2-a) → 2 * k ≤ J →
  (∀ x : Fin 2,(n:ℚ)^2*A x<50*((↑(n/2):ℚ)-A (1-x))*B (.inl x) (.inl (1-x))) →
  (∀ x j,n/2≤A x+f j → (n:ℚ)^2*A x<50*((↑(n/2):ℚ)-f j)*P x j) →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ) * w x →
    (n : ℚ)^2 < 25 * ∑ x,∑ y,(B x y : ℚ) * w x * w y) →
  False

def H3 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ) (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ) (i : Fin 7),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j + s (j + 2) + s (j + 4); let k := f i
  let r := ∑ j,s j * s (j + 1)
  let q j := s (j + 1) + s (j-1)
  let A (x : Fin 2) := m (.inl x)
  let P x j := B (.inl x) (.inr j)+B (.inl x) (.inr (j+2))+B (.inl x) (.inr (j+4))
  let J := s i * q i + s (i + 2) * q (i + 2) + s (i + 4) * q (i + 4)
  (n=21∨23≤n∧n≠26) → a+b+k+4≤n → 8*n<25*b →
  197 * n^2 < 2000 * e → 9 * e ≤ n^2 → (∑ j,m j) = n → (∀ j,0 < s j) →
  93 * n < 500 * a → 4 * a ≤ n → n < 2 * (a + b) → 8 * (a + b) < 5 * n → 200 * b < 69 * n →
  3 * n^2 < 500 * r → 250 * r < 11 * n^2 → n/2 ≤ a + k → a < k ∧ k ≤ b → (∀ j,f j ≤ k) →
  (∀ x y,B x y = B y x ∧ B x y ≤ m x * m y) →
  (∀ x : Fin 2,B (.inl x) (.inl x) = 0) →
  (∀ j l,B (.inr j) (.inr l) = if j + 1 = l ∨ l + 1 = j then s j * s l else 0) →
  (∑ x,∑ y,B x y) = 2 * e → (∀ x,200 * (∑ y,B x y) ≤ 69 * n * m x) →
  (∀ x : Fin 2,(∑ y,B (.inl x) y) ≤ a * b) →
  (∀ j, let l := j+1; s l*(∑ y,B (.inr j) y)+s j*(∑ y,B (.inr l) y) ≤ s j*s l*(a+b)) →
  (∀ j,2 * B (.inr j) (.inl 0) ≤ s j * (n-2 * (b + q j)) ∧ 2 * B (.inr j) (.inl 1) ≤ s j * (n-2 * (a + q j))) →
  (∀ j l,l = j + 1 ∨ l = j + 3 → 2 * (∑ x : Fin 2,B (.inr l) (.inl x)) ≤ s l * (n-2 * f j)) →
  (∀ x j,s (j + 1) * B (.inl x) (.inr j) + s j * B (.inl x) (.inr (j + 1)) ≤ m (.inl x) * s j * s (j + 1)) →
  n^2*a<50*P 0 i*(n/2-k) → n^2*k<50*P 1 i*(n/2-b) → P 0 i≤P 1 i →
  P 0 i + J ≤ k * ((n-1)/2-b) → P 1 i + J ≤ k * ((n-1)/2-a) → 2 * k ≤ J →
  (∀ x : Fin 2,(n:ℚ)^2*A x<50*((↑(n/2):ℚ)-A (1-x))*B (.inl x) (.inl (1-x))) →
  (∀ x j,n/2≤A x+f j → (n:ℚ)^2*A x<50*((↑(n/2):ℚ)-f j)*P x j) →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ) * w x →
    (n : ℚ)^2 < 25 * ∑ x,∑ y,(B x y : ℚ) * w x * w y) →
  False

section

private lemma cutSingleton {C : Type} [Fintype C] [DecidableEq C]
    (n : ℕ) (m : C → ℕ) (B : C → C → ℕ) (x : C) (T : Finset C)
    (hx : x ∉ T) (hdiag : B x x = 0)
    (hind : ∀ y ∈ T, ∀ z ∈ T, B y z = 0)
    (hsym : ∀ y, B y x = B x y)
    (hm : 0 < m x) (hT : (∑ y ∈ T, m y) ≤ n/2)
    (hhalf : n/2 ≤ m x + ∑ y ∈ T, m y)
    (hcut : ∀ w : C → ℚ, (∀ y, 0 ≤ w y ∧ w y ≤ 1) →
      (↑(n/2) : ℚ) ≤ ∑ y, (m y : ℚ)*w y →
      (n : ℚ)^2 < 25*∑ y, ∑ z, (B y z : ℚ)*w y*w z) :
    (n : ℚ)^2 * m x <
      50 * ((↑(n/2) : ℚ) - ∑ y ∈ T, (m y : ℚ)) * (∑ y ∈ T, (B x y : ℚ)) := by
  let d : ℚ := (↑(n/2) : ℚ) - ∑ y ∈ T, (m y : ℚ)
  let t : ℚ := d / m x
  have hm' : 0 < (m x : ℚ) := by exact_mod_cast hm
  have hT' : (∑ y ∈ T, (m y : ℚ)) ≤ (↑(n/2) : ℚ) := by exact_mod_cast hT
  have hh' : (↑(n/2) : ℚ) ≤ (m x : ℚ) + ∑ y ∈ T, (m y : ℚ) := by exact_mod_cast hhalf
  have ht : t * m x = d := div_mul_cancel₀ _ hm'.ne'
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hT') hm'.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hm').2 (by dsimp [d]; linarith)
  let w (y : C) : ℚ := (if y = x then t else 0) + if y ∈ T then 1 else 0
  have hw (y : C) : 0 ≤ w y ∧ w y ≤ 1 := by
    by_cases h : y = x
    · subst y
      simpa [w, hx] using And.intro ht0 ht1
    · by_cases h' : y ∈ T <;> simp [w, h, h']
  have wsum (g : C → ℚ) : ∑ y, g y * w y = g x * t + ∑ y ∈ T, g y := by
    simp [w, mul_add, Finset.sum_add_distrib, mul_ite]
  have hmass : (↑(n/2) : ℚ) ≤ ∑ y, (m y : ℚ) * w y := by
    rw [wsum (fun y => (m y : ℚ)), mul_comm (m x : ℚ), ht]
    dsimp [d]
    linarith
  have hxsum : (∑ z, (B x z : ℚ) * w z) = ∑ z ∈ T, (B x z : ℚ) := by
    rw [wsum (fun z => (B x z : ℚ)), hdiag]
    simp
  have hysum (y : C) (hy : y ∈ T) : (∑ z, (B y z : ℚ) * w z) = (B x y : ℚ) * t := by
    rw [wsum (fun z => (B y z : ℚ)), hsym y, Finset.sum_eq_zero (fun z hz => by simp [hind y hy z hz])]
    simp
  have hE : (∑ y, ∑ z, (B y z : ℚ) * w y * w z) = 2 * (∑ y ∈ T, (B x y : ℚ)) * t := by
    calc
      _ = ∑ y, (∑ z, (B y z : ℚ) * w z) * w y := by
        simp only [Finset.sum_mul, mul_right_comm]
      _ = (∑ y ∈ T, (B x y : ℚ)) * t + ∑ y ∈ T, (B x y : ℚ) * t := by
        rw [wsum, hxsum]
        congr 1
        exact Finset.sum_congr rfl hysum
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hh := mul_lt_mul_of_pos_right (hcut w hw hmass) hm'
  rw [hE] at hh
  change (n : ℚ)^2 * m x < 50 * d * (∑ y ∈ T, (B x y : ℚ))
  calc
    _ < (25 * (2 * (∑ y ∈ T, (B x y : ℚ)) * t)) * m x := hh
    _ = _ := by rw [mul_assoc, mul_assoc, ht]; ring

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

private lemma crossEdges_eq_sum_ite {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    (∑ x ∈ A, #(B.filter (G.Adj x))) = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
  simp only [Finset.card_filter]

private lemma crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : (∑ x ∈ A, #(B.filter (G.Adj x))) = (∑ x ∈ B, #(A.filter (G.Adj x))) := by
  rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_self_eq_two_mul_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (∑ x ∈ S, #(S.filter (G.Adj x))) = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
  (two_mul_induce_edgeSet_ncard G S).symm

private lemma crossEdges_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hAB : Disjoint A B) :
    (∑ x ∈ (A ∪ B), #(C.filter (G.Adj x))) = (∑ x ∈ A, #(C.filter (G.Adj x))) + (∑ x ∈ B, #(C.filter (G.Adj x))) := by
  exact Finset.sum_union hAB

private lemma crossEdges_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hBC : Disjoint B C) :
    (∑ x ∈ A, #((B ∪ C).filter (G.Adj x))) = (∑ x ∈ A, #(B.filter (G.Adj x))) + (∑ x ∈ A, #(C.filter (G.Adj x))) := by
  rw [crossEdges_comm, crossEdges_union_left G hBC, crossEdges_comm, crossEdges_comm G C A]

private lemma crossEdges_indep_self {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    (∑ x ∈ S, #(S.filter (G.Adj x))) = 0 := by
  rw [crossEdges_eq_sum_ite]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  simp [hS x hx y hy]

private lemma crossEdges_bipartite_eq_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : Disjoint A B)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    (∑ x ∈ A, #(B.filter (G.Adj x))) = (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard := by
  have h1 := crossEdges_self_eq_two_mul_induce G (A ∪ B)
  rw [crossEdges_union_left G hAB, crossEdges_union_right G hAB, crossEdges_union_right G hAB,
      crossEdges_indep_self G hA, crossEdges_indep_self G hB, crossEdges_comm G B A] at h1
  omega


end

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro low mid high V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hheavy hdu hmax hsum hrlo hrhi hedge
    c surj hc obs he hrdeg hsize hprofile pair_cap root_cap cut i hmaxT hcov horder hsmall fu fv cu cv horderP hsizeT hkExact hJExact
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
  let T : Set V := {x | ∃ hx : x∈R, c ⟨x,hx⟩=i∨c ⟨x,hx⟩=i+2∨c ⟨x,hx⟩=i+4}
  let D := C (.inr i) ∪ C (.inr (i+2)) ∪ C (.inr (i+4))
  have hD : D = T.toFinset := by
    ext x
    simp only [D, Finset.mem_union, hCr, Set.mem_toFinset, T, Set.mem_ofPred_eq]
    constructor
    · rintro ((⟨h,hc⟩|⟨h,hc⟩)|⟨h,hc⟩)
      · exact ⟨h,Or.inl hc⟩
      · exact ⟨h,Or.inr (Or.inl hc)⟩
      · exact ⟨h,Or.inr (Or.inr hc)⟩
    · rintro ⟨h,hc|hc|hc⟩
      · exact Or.inl (Or.inl ⟨h,hc⟩)
      · exact Or.inl (Or.inr ⟨h,hc⟩)
      · exact Or.inr ⟨h,hc⟩
  have hdisCell (j l : K) (hne : j≠l) : Disjoint (C j) (C l) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      hne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  have d02 : Disjoint (C (.inr i)) (C (.inr (i+2))) :=
    hdisCell _ _ (fun h => (by decide : ∀ j : Fin 7, j≠j+2) i (Sum.inr.inj h))
  have d024 : Disjoint (C (.inr i) ∪ C (.inr (i+2))) (C (.inr (i+4))) := by
    refine Finset.disjoint_union_left.mpr ⟨hdisCell _ _ ?_, hdisCell _ _ ?_⟩
    · exact fun h => (by decide : ∀ j : Fin 7, j≠j+4) i (Sum.inr.inj h)
    · exact fun h => (by decide : ∀ j : Fin 7, j+2≠j+4) i (Sum.inr.inj h)
  have P_eq (r : Fin 2) :
      B (.inl r) (.inr i)+B (.inl r) (.inr (i+2))+B (.inl r) (.inr (i+4)) =
        (G.induce (N (A r) ∪ T)).edgeSet.ncard := by
    have hd : Disjoint (C (.inl r)) D :=
      Finset.disjoint_left.mpr fun x hx hy =>
        ((Set.mem_toFinset.mp (hD ▸ hy)).choose).2
          (by fin_cases r
              · exact Or.inl ((hCl 0 x).mp hx)
              · exact Or.inr ((hCl 1 x).mp hx))
    have hA (x : V) (hx : x∈C (.inl r)) (y : V) (hy : y∈C (.inl r)) :
        ¬G.Adj x y := fun ha =>
      (G.isIndepSet_neighborSet_of_triangleFree htf (A r))
        ((hCl r x).mp hx) ((hCl r y).mp hy) ha.ne ha
    have hB (x : V) (hx : x∈D) (y : V) (hy : y∈D) :
        ¬G.Adj x y := fun ha =>
      hTind (Set.mem_toFinset.mp (hD ▸ hx)) (Set.mem_toFinset.mp (hD ▸ hy)) ha.ne ha
    have eqSet : (↑(C (.inl r) ∪ D) : Set V) = N (A r) ∪ T := by
      ext x
      simp [hD, hCl, N, SimpleGraph.mem_neighborSet]
    have h := crossEdges_bipartite_eq_induce G hd hA hB
    rw [eqSet] at h
    dsimp only [D] at h
    rw [crossEdges_union_right G d024, crossEdges_union_right G d02] at h
    exact h
  have hres (x : R) : (N x.1 ∩ R).ncard = ((G.induce R).neighborSet x).ncard := by
    have hi : Subtype.val '' (G.induce R).neighborSet x = N x.1 ∩ R := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, z.property⟩
      · rintro ⟨hy, hz⟩
        exact ⟨⟨y, hz⟩, hy, rfl⟩
    rw [← hi, Set.ncard_image_of_injective _ Subtype.val_injective]
  have sum_deg (j : Fin 7) :
      (∑ x∈C (.inr j),(N x∩R).ncard) =
        m (.inr j)*(m (.inr (j+1))+m (.inr (j-1))) := by
    calc
      _ = ∑ _x∈C (.inr j), (m (.inr (j+1))+m (.inr (j-1))) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨hxR, hxj⟩ := (hCr j x).mp hx
        rw [hres ⟨x,hxR⟩, hrdeg ⟨x,hxR⟩, hxj, hs, hs]
      _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
  have J_eq := congrArg (fun S : Finset V => ∑ x∈S,(N x∩R).ncard) hD
  change (∑ x∈D,(N x∩R).ncard) = _ at J_eq
  dsimp only [D] at J_eq
  rw [Finset.sum_union d024, Finset.sum_union d02, sum_deg, sum_deg, sum_deg] at J_eq
  have P_eq0 := P_eq 0
  have P_eq1 := P_eq 1
  change _ = (G.induce (N u ∪ T)).edgeSet.ncard at P_eq0
  change _ = (G.induce (N v ∪ T)).edgeSet.ncard at P_eq1
  have hadjacent (r : Fin 2) (j : Fin 7) :
      m (.inr (j+1))*B (.inl r) (.inr j)+m (.inr j)*B (.inl r) (.inr (j+1)) ≤
        m (.inl r)*m (.inr j)*m (.inr (j+1)) := by
    dsimp only [B]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _x∈C (.inl r), m (.inr j)*m (.inr (j+1)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        let U := (C (.inr j)).filter (G.Adj x)
        let W := (C (.inr (j+1))).filter (G.Adj x)
        change m (.inr (j+1))*#U + m (.inr j)*#W ≤ _
        by_cases hu : U.Nonempty
        · obtain ⟨y,hy⟩ := hu
          obtain ⟨hyc,hxy⟩ := Finset.mem_filter.mp hy
          have hw : W = ∅ := by
            apply Finset.filter_eq_empty_iff.mpr
            intro z hzc hxz
            obtain ⟨hyR,ey⟩ := (hCr j y).mp hyc
            obtain ⟨hzR,ez⟩ := (hCr (j+1) z).mp hzc
            have hyz : G.Adj y z := (hc ⟨y,hyR⟩ ⟨z,hzR⟩).2 (Or.inl (by rw [ey,ez]))
            exact not_adj_of_cliqueFree_three htf hyz hxz.symm hxy.symm
          rw [hw, Finset.card_empty, mul_zero, add_zero, mul_comm (m (.inr j))]
          exact Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hu, Finset.card_empty, mul_zero, zero_add]
          exact Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
      _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul, ← mul_assoc]
  have hcycleRows (j : Fin 7) :
      m (.inr (j+1))*(∑ y,B (.inr j) y) + m (.inr j)*(∑ y,B (.inr (j+1)) y)
        ≤ m (.inr j)*m (.inr (j+1))*(d u+d v) := by
    rw [hrow, hrow]
    let X := C (.inr j)
    let Y := C (.inr (j+1))
    change #Y*(∑ x ∈ X,d x)+#X*(∑ y ∈ Y,d y) ≤ #X*#Y*(d u+d v)
    calc
      _ = ∑ x∈X,∑ y∈Y,(d x+d y) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ ∑ x∈X,∑ y∈Y,(d u+d v) := by
        refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
        obtain ⟨hxR,hxj⟩ := (hCr j x).mp hx
        obtain ⟨hyR,hyj⟩ := (hCr (j+1) y).mp hy
        apply hmax
        exact (hc ⟨x,hxR⟩ ⟨y,hyR⟩).2 (Or.inl (by rw [hxj,hyj]))
      _ = _ := by simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_assoc]
  have htSize : m (.inl 0)+m (.inl 1)+(m (.inr i)+m (.inr (i+2))+m (.inr (i+4)))+4≤n := by
    rw [ha,hb',hk]
    exact hsizeT
  have hJLower : 2 * (m (.inr i)+m (.inr (i+2))+m (.inr (i+4))) ≤
      ∑ x∈T.toFinset,(N x∩R).ncard := by
    rw [hk]
    change 2*T.ncard ≤ _
    calc
      _ = ∑ _x ∈ T.toFinset, 2 := by
        rw [Set.ncard_eq_toFinset_card']
        simp [mul_comm]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨hxR,_⟩ := Set.mem_toFinset.mp hx
        rw [hres ⟨x,hxR⟩, hrdeg ⟨x,hxR⟩, ← hs, ← hs]
        have h1 := hspos (c ⟨x,hxR⟩+1)
        have h2 := hspos (c ⟨x,hxR⟩-1)
        omega
  let mass (x : Fin 2) := m (.inl x)
  let f (j : Fin 7) := m (.inr j)+m (.inr (j+2))+m (.inr (j+4))
  let p (x : Fin 2) (j : Fin 7) :=
    (B (.inl x) (.inr j) : ℚ)+B (.inl x) (.inr (j+2))+B (.inl x) (.inr (j+4))
  let triple (j : Fin 7) : Finset (Fin 2 ⊕ Fin 7) := {.inr j, .inr (j+2), .inr (j+4)}
  have hsmaller : m (.inl 0) ≤ m (.inl 1) := by
    rw [ha,hb']
    exact le_trans horder.1.le horder.2
  have hposA : 0 < m (.inl 0) := by
    rw [ha]
    have h : 93*n < 500*d u := hdu
    omega
  have hcapB : 200*m (.inl 1) < 69*n := by
    rw [hb']; exact hdeg v
  have hheavy' : n < 2*(m (.inl 0)+m (.inl 1)) := by
    rw [ha,hb']; exact hheavy
  have hapos (x : Fin 2) : 0 < mass x := by
    fin_cases x <;> dsimp [mass] <;> omega
  have hrootRoom (x : Fin 2) : mass x ≤ n/2 := by
    fin_cases x <;> dsimp [mass] <;> omega
  have hrootMass (x : Fin 2) : n/2 ≤ mass x + mass (1-x) := by
    fin_cases x
    · change n/2 ≤ m (.inl 0)+m (.inl 1)
      omega
    · change n/2 ≤ m (.inl 1)+m (.inl 0)
      omega
  have hrootNe : ∀ x : Fin 2, x ≠ 1-x := by decide
  have hrootCuts (x : Fin 2) :
      (n : ℚ)^2 * mass x <
      50 * ((↑(n/2) : ℚ) - mass (1-x)) * B (.inl x) (.inl (1-x)) := by
    simpa using cutSingleton n m B (.inl x) {Sum.inl (1-x)}
      (by exact fun z => hrootNe x (Sum.inl.inj (Finset.mem_singleton.mp z))) (hdiag x)
      (by intro y hy z hz; simp only [Finset.mem_singleton] at hy hz; subst y; subst z; exact hdiag _)
      (fun y => (hb y (.inl x)).1) (hapos x)
      (by simpa [mass] using hrootRoom (1-x)) (by simpa [mass] using hrootMass x) hcut
  have h02 : ∀ j : Fin 7, j ≠ j+2 := by decide
  have h04 : ∀ j : Fin 7, j ≠ j+4 := by decide
  have h24 : ∀ j : Fin 7, j+2 ≠ j+4 := by decide
  have sumT {A : Type} [AddCommMonoid A] (g : Fin 2 ⊕ Fin 7 → A) (j : Fin 7) :
      ∑ y ∈ triple j, g y = g (.inr j)+g (.inr (j+2))+g (.inr (j+4)) := by
    simp [triple, Finset.sum_insert, h02, h04, h24, add_assoc]
  have htripleInd : ∀ j i l : Fin 7, (Sum.inr i : Fin 2 ⊕ Fin 7) ∈ triple j →
      (Sum.inr l : Fin 2 ⊕ Fin 7) ∈ triple j → ¬ (i+1=l ∨ l+1=i) := by decide
  have hindCells (j : Fin 7) : ∀ y ∈ triple j, ∀ z ∈ triple j, B y z = 0 := by
    intro y hy z hz
    cases y with
    | inl i => simp [triple] at hy
    | inr i =>
      cases z with
      | inl l => simp [triple] at hz
      | inr l => rw [hcycle, if_neg (htripleInd j i l hy hz)]
  have tripleRoom (j : Fin 7) : f j ≤ n/2 := by
    have hf (l : Fin 7) : f l = Nat.card {x : R // c x=l} +
        Nat.card {x : R // c x=l+2} + Nat.card {x : R // c x=l+4} := by
      simp only [f,hs]
    have heq : f i = T.ncard := hk
    have hle : f j ≤ f i := by rw [hf j,heq]; exact hmaxT j
    have hki : f i ≤ m (.inl 1) := by
      change m (.inr i)+m (.inr (i+2))+m (.inr (i+4)) ≤ m (.inl 1)
      rw [hk,hb']; exact horder.2
    omega
  have htripleCuts (x : Fin 2) (j : Fin 7) (h : n/2 ≤ mass x + f j) :
      (n : ℚ)^2 * mass x < 50 * ((↑(n/2) : ℚ) - f j) * p x j := by
    have hh := cutSingleton n m B (.inl x) (triple j) (by simp [triple]) (hdiag x) (hindCells j)
      (fun y => (hb y (.inl x)).1) (hapos x)
      (by rw [sumT]; exact tripleRoom j) (by rw [sumT]; exact h) hcut
    rw [sumT (fun y => (m y : ℚ)), sumT (fun y => (B (.inl x) y : ℚ))] at hh
    simpa only [f,p,Nat.cast_add] using hh

  exfalso
  have solve :=
    if hlo : 10*m (.inl 1) ≤ 3*n then low n G.edgeSet.ncard m B i hn htSize hlo
    else if hmid : 25*m (.inl 1) ≤ 8*n then
      mid n G.edgeSet.ncard m B i hn htSize ⟨lt_of_not_ge hlo,hmid⟩
    else high n G.edgeSet.ncard m B i hn htSize (lt_of_not_ge hmid)
  refine solve ?_ ?_ hm hspos ?_ ?_ ?_ ?_ ?_ hrcLo hrcHi ?_ ?_ ?_
    hb hdiag hcycle hedgeSum hdegSum ?_ ?_ ?_ hpairCap hadjacent ?_ ?_ ?_ ?_ ?_ ?_ hrootCuts ?_ hcut
  all_goals try dsimp only
  · exact helo
  · exact hehi
  · rw [ha]; exact hdu
  · rw [ha]; exact hsmall
  · rw [ha,hb']; exact hheavy
  · rw [ha,hb']; exact hsum
  · rw [hb']; exact hdeg v
  · rw [ha,hk]; exact hcov
  · rw [ha,hb',hk]; exact horder
  · intro j
    rw [hk]
    simpa only [hs] using hmaxT j
  · intro r
    rw [ha,hb']
    exact hrootSum r
  · intro j
    rw [ha,hb']
    exact hcycleRows j
  · intro j
    constructor
    · simpa only [A, show (1 : Fin 2)-0=1 by decide, show ¬(1 : Fin 2)=0 by decide,
        if_false, hb', add_assoc] using hrootCap j 0
    · simpa only [A, show (1 : Fin 2)-1=0 by decide, if_pos rfl, ha, add_assoc]
        using hrootCap j 1
  · rw [hk,P_eq0,ha]; exact fu
  · rw [hk,P_eq1,hb']; exact fv
  · rw [P_eq0,P_eq1]; exact horderP
  · rw [P_eq0,J_eq,hk,hb']; exact cu
  · rw [P_eq1,J_eq,hk,ha]; exact cv
  · rw [J_eq]; exact hJLower
  · intro x j h
    push_cast
    simpa only [mass,f,p,Nat.cast_add] using htripleCuts x j h

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
