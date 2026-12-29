import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-!
Give weight one to the neighbors of the chosen vertex, zero to its color
class, and a common fractional weight to the remaining vertices. Its cost
is bounded by the edge count, the three color pair floors, and the degree
sum bound on the neighbors. Keep this bound and the full joint cut floor
in the two cases indexed by the stronger of the two codegree floors.
-/

open scoped BigOperators
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

private lemma complement_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hAB : Disjoint A B) (ha : 2 * #A ≤ Fintype.card V) (hb : 2 * #B ≤ Fintype.card V)
    (hpos : #A + #B < Fintype.card V)
    (hfloor : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) :
    let n : ℚ := Fintype.card V
    let q := (n / 2 - #B) / (n - #A - #B)
    n^2 < 50 * (q^2 * ((G.edgeSet.ncard : ℚ) - ∑ x ∈ A, ((G.neighborSet x).ncard : ℚ)) +
      q * (1-q) * ((∑ x ∈ B, ((G.neighborSet x).ncard : ℚ)) -
        ∑ x ∈ A, (#(B.filter (G.Adj x)) : ℚ))) := by
  intro n q
  have hna : (2 : ℚ) * #A ≤ n := by dsimp [n]; exact_mod_cast ha
  have hnb : (2 : ℚ) * #B ≤ n := by dsimp [n]; exact_mod_cast hb
  have hnp : (↑(#A) : ℚ) + ↑(#B) < n := by dsimp [n]; exact_mod_cast hpos
  have hden : 0 < n - #A - #B := by linarith
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hden.le
  have hq1 : q ≤ 1 := (div_le_one hden).2 (by linarith)
  have hqmass : q * (n - #A - #B) = n / 2 - #B := div_mul_cancel₀ _ hden.ne'
  let f (S : Finset V) (x : V) : ℚ := if x ∈ S then 1 else 0
  let w (x : V) : ℚ := q - q * f A x + (1-q) * f B x
  have hw (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    by_cases hx : x ∈ A
    · have hx' : x ∉ B := fun hb => Finset.disjoint_left.mp hAB hx hb
      simp [w, f, hx, hx']
    · by_cases hx' : x ∈ B
      · simp [w, f, hx, hx']
      · simpa [w, f, hx, hx'] using And.intro hq0 hq1
  have hf (S : Finset V) : ∑ x, f S x = #S := by
    simp [f]
  have hm : ∑ x, w x = n / 2 := by
    simp only [w, sum_add_distrib, sum_sub_distrib, ← mul_sum, hf, sum_const,
      card_univ, nsmul_eq_mul]
    change n*q - q*#A + (1-q)*#B = n/2
    linarith only [show n*q - q*#A + (1-q)*#B = q*(n-#A-#B)+#B by ring, hqmass]
  have hfloorMass : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x := by
    rw [hm]
    have hn2 : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ n := by
      dsimp [n]
      exact_mod_cast (show 2 * (Fintype.card V / 2) ≤ Fintype.card V by omega)
    linarith
  let E (F : V → V → ℚ) : ℚ := ∑ x, ∑ y ∈ univ.filter (G.Adj x), F x y
  have Eadd (F H : V → V → ℚ) : E (fun x y => F x y + H x y) = E F + E H := by
    simp [E, sum_add_distrib]
  have Esub (F H : V → V → ℚ) : E (fun x y => F x y - H x y) = E F - E H := by
    simp [E, sum_sub_distrib]
  have Emul (t : ℚ) (F : V → V → ℚ) : E (fun x y => t * F x y) = t * E F := by
    simp [E, mul_sum]
  have Esymm (F : V → V → ℚ) : E (fun x y => F y x) = E F := by
    simp only [E, sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [G.adj_comm y x]
  have Ed (S : Finset V) : E (fun x _ => f S x) =
      ∑ x ∈ S, ((G.neighborSet x).ncard : ℚ) := by
    simp only [E, sum_const, nsmul_eq_mul, ← ncard_neighborSet_eq_card_filter G, f,
      mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have Eall : E (fun _ _ => 1) = 2 * (G.edgeSet.ncard : ℚ) := by
    simpa [f, Nat.cast_sum, Nat.cast_mul] using
      (Ed univ).trans (by exact_mod_cast (two_mul_edgeSet_ncard G).symm)
  have Eab : E (fun x y => f A x * f B y) = ∑ x ∈ A, (#(B.filter (G.Adj x)) : ℚ) := by
    have hy (x : V) : (∑ y ∈ univ.filter (G.Adj x), f B y) =
        (#(B.filter (G.Adj x)) : ℚ) := by
      simp only [f, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have heq : (univ.filter (G.Adj x)).filter (· ∈ B) = B.filter (G.Adj x) := by
        ext y
        simp [and_comm]
      rw [heq]
    dsimp only [E]
    simp_rw [← mul_sum, hy]
    simp only [f, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hwprod (x y : V) (hxy : G.Adj x y) :
      w x * w y =
        q^2 * (1 - f A x - f A y) +
        q*(1-q) * (f B x + f B y - f A x*f B y - f A y*f B x) := by
    have hAA : f A x * f A y = 0 := by
      by_cases hx : x ∈ A
      · have hy : y ∉ A := fun hy => hA x hx y hy hxy
        simp [f, hy]
      · simp [f, hx]
    have hBB : f B x * f B y = 0 := by
      by_cases hx : x ∈ B
      · have hy : y ∉ B := fun hy => hB x hx y hy hxy
        simp [f, hy]
      · simp [f, hx]
    dsimp only [w]
    linear_combination q^2 * hAA + (1-q)^2 * hBB
  have hquad : E (fun x y => w x * w y) =
      E (fun x y => q^2 * (1 - f A x - f A y) +
        q*(1-q) * (f B x + f B y - f A x*f B y - f A y*f B x)) := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y hy => ?_
    exact hwprod x y (mem_filter.mp hy).2
  rw [Eadd, Emul, Emul, Esub, Esub, Esub, Esub, Eadd, Esymm (fun x _ => f A x),
    Esymm (fun x _ => f B x), Esymm (fun x y => f A x*f B y), Eall, Ed, Ed, Eab] at hquad
  have hh := hfloor w hw hfloorMass
  change n^2 < _ at hh
  have heq : (∑ x, ∑ y, if G.Adj x y then w x * w y else 0) =
      E (fun x y => w x * w y) := by simp only [E, sum_filter]
  rw [heq, hquad] at hh
  nlinarith only [hh]

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v z : V) (p : V → Fin 2 ⊕ Fin 3) (c : G.Coloring (Fin 4)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun x => (N x).ncard; let R := Set.univ \ (N u ∪ N v)
  let r := (G.induce R).edgeSet.ncard
  let C := fun i => univ.filter (c · = i); let a := fun i => #(C i)
  let b := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
  let q x := ((p x, c x), decide (G.Adj z x))
  let s : ℚ := ((n : ℚ)/2-d z)/(n-(a 0 : ℚ)-d z)
  let m := ∑ x ∈ C 0, #(univ.filter fun y => G.Adj x y ∧ G.Adj z y)
  G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 → 29 * n^2 < 250 * e → 8 * e ≤ n^2 →
  2 * (∑ x, d x^2) ≤ n * e → 11240 * (∑ x, d x^2) + 931 * n^3 < 14163 * n * e →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 125 * R.ncard < 67 * n →
  n^2 < 50 * r → 1000 * r < 47 * n^2 → ¬ (G.induce R).Colorable 2 →
  (∀ x, (p x = .inl 0 ↔ G.Adj u x) ∧ (p x = .inl 1 ↔ G.Adj v x)) →
  (∀ x y, G.Adj x y → p x ≠ p y) →
  (∀ i j, i ≠ j → ∃ x y, p x = i ∧ p y = j ∧ G.Adj x y) →
  (∀ w : ((Fin 2 ⊕ Fin 3) × Fin 4) × Bool → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (q x) →
    (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (q x)*w (q y) else 0) →
  a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 2 * (a 1 + a 2) ≤ n → 4 * a 2 ≤ n →
  50 * a 0^2 + 4 * n^2 < 29 * a 0 * n → 1000 * a 0 < 355 * n → 29 * n < 200 * a 3 →
  (∀ j, j ≠ 0 → n^2 * a j < 25 * (n - 2 * a 0) * b 0 j) →
  z ∈ C 0 → n ≤ 2*(a 0+d z) → n^2*d z < 25*(n-2*a 0)*m → n^2*a 0 < 25*(n-2*d z)*m →
  (n : ℚ)^2 < 50*(s^2*((e : ℚ)-(n : ℚ)^2*(n-(a 0 : ℚ))/(25*(n-2*(a 0 : ℚ)))) +
    s*(1-s)*((d z : ℚ)*(d u+(d v : ℚ)-d z)-m)) →
  d z ≤ a 0 → False

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v z : V) (p : V → Fin 2 ⊕ Fin 3) (c : G.Coloring (Fin 4)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun x => (N x).ncard; let R := Set.univ \ (N u ∪ N v)
  let r := (G.induce R).edgeSet.ncard
  let C := fun i => univ.filter (c · = i); let a := fun i => #(C i)
  let b := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
  let q x := ((p x, c x), decide (G.Adj z x))
  let s : ℚ := ((n : ℚ)/2-d z)/(n-(a 0 : ℚ)-d z)
  let m := ∑ x ∈ C 0, #(univ.filter fun y => G.Adj x y ∧ G.Adj z y)
  G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 → 29 * n^2 < 250 * e → 8 * e ≤ n^2 →
  2 * (∑ x, d x^2) ≤ n * e → 11240 * (∑ x, d x^2) + 931 * n^3 < 14163 * n * e →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 125 * R.ncard < 67 * n →
  n^2 < 50 * r → 1000 * r < 47 * n^2 → ¬ (G.induce R).Colorable 2 →
  (∀ x, (p x = .inl 0 ↔ G.Adj u x) ∧ (p x = .inl 1 ↔ G.Adj v x)) →
  (∀ x y, G.Adj x y → p x ≠ p y) →
  (∀ i j, i ≠ j → ∃ x y, p x = i ∧ p y = j ∧ G.Adj x y) →
  (∀ w : ((Fin 2 ⊕ Fin 3) × Fin 4) × Bool → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (q x) →
    (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (q x)*w (q y) else 0) →
  a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 2 * (a 1 + a 2) ≤ n → 4 * a 2 ≤ n →
  50 * a 0^2 + 4 * n^2 < 29 * a 0 * n → 1000 * a 0 < 355 * n → 29 * n < 200 * a 3 →
  (∀ j, j ≠ 0 → n^2 * a j < 25 * (n - 2 * a 0) * b 0 j) →
  z ∈ C 0 → n ≤ 2*(a 0+d z) → n^2*d z < 25*(n-2*a 0)*m → n^2*a 0 < 25*(n-2*d z)*m →
  (n : ℚ)^2 < 50*(s^2*((e : ℚ)-(n : ℚ)^2*(n-(a 0 : ℚ))/(25*(n-2*(a 0 : ℚ)))) +
    s*(1-s)*((d z : ℚ)*(d u+(d v : ℚ)-d z)-m)) →
  a 0 < d z → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro hlo hhi V _ _ G _ u v p c n e N d R r C a b hTF hn hnot3 he29 he8 hD hmom hI
    hdeg hmin hmax huv hduv h41 h4e hsumR hR2 hR67 hER50 hER47 hRnb hpal hp hfull
    hfloor h32 h21 h10 hmid h2 hquad ha355 ha3 hpair hex hboth
  obtain ⟨z, hz, hzhalf⟩ := hex
  obtain ⟨hbz, hba⟩ := hboth z hz hzhalf
  let B : Finset V := univ.filter (G.Adj z)
  let m := ∑ x ∈ C 0, #(B.filter (G.Adj x))
  let s : ℚ := ((n : ℚ)/2-d z)/(n-(a 0 : ℚ)-d z)
  have hmz : #B = d z := (ncard_neighborSet_eq_card_filter G z).symm
  have hm (x : V) : B.filter (G.Adj x) =
      univ.filter (fun y => G.Adj x y ∧ G.Adj z y) := by
    ext y
    simp [B, and_comm]
  have hbz' : n^2*d z < 25*(n-2*a 0)*m := by
    simpa only [m, hm] using hbz
  have hba' : n^2*a 0 < 25*(n-2*d z)*m := by
    simpa only [m, hm] using hba
  have hAsmall : 2*a 0 < n := by omega
  have hBsmall : 2*d z < n := by have := hdeg z; omega
  have hsz : a 0 + d z < n := by omega
  have hA (x) (hx : x ∈ C 0) (y) (hy : y ∈ C 0) (hxy : G.Adj x y) : False :=
    c.valid hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hB (x) (hx : x ∈ B) (y) (hy : y ∈ B) (hxy : G.Adj x y) : False :=
    not_adj_of_cliqueFree_three hTF (mem_filter.mp hx).2 hxy (mem_filter.mp hy).2
  have hAB : Disjoint (C 0) B := Finset.disjoint_left.mpr fun x ha hb =>
    hA z hz x ha (mem_filter.mp hb).2
  have hcard : a 0 + a 1 + a 2 + a 3 = n := by
    have hf := sum_fiberwise_of_maps_to (s := (univ : Finset V)) (g := fun x => c x)
      (fun _ _ => mem_univ _) (fun _ : V => (1 : ℕ))
    simpa [C, a, n, Fin.sum_univ_four] using hf
  have hsumd : (∑ x ∈ C 0, d x) = b 0 1 + b 0 2 + b 0 3 := by
    have hf (x : V) : d x = ∑ j : Fin 4, #((C j).filter (G.Adj x)) := by
      dsimp only [d, N]
      rw [ncard_neighborSet_eq_card_filter G x]
      have h := sum_fiberwise_of_maps_to (s := univ.filter (G.Adj x))
        (g := fun y => c y) (fun _ _ => mem_univ _) (fun _ : V => (1 : ℕ))
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at h
      rw [← h]
      refine sum_congr rfl fun _ _ => ?_
      congr 1
      ext y
      simp [C, and_comm]
    have hzero : b 0 0 = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [filter_eq_empty_iff.mpr (hA x hx), card_empty]
    simp_rw [hf]
    rw [sum_comm]
    change (∑ j : Fin 4, b 0 j) = _
    rw [Fin.sum_univ_four, hzero, zero_add]
  have hsum : n^2*(n-a 0) < 25*(n-2*a 0)*(∑ x ∈ C 0, d x) := by
    have h1 := hpair 1 (by decide)
    have h2 := hpair 2 (by decide)
    have h3 := hpair 3 (by decide)
    have ha : n-a 0 = a 1+a 2+a 3 := by omega
    rw [ha, hsumd]
    linarith only [h1, h2, h3, show n^2*(a 1+a 2+a 3) = n^2*a 1+n^2*a 2+n^2*a 3 by ring,
      show 25*(n-2*a 0)*(b 0 1+b 0 2+b 0 3) =
        25*(n-2*a 0)*b 0 1+25*(n-2*a 0)*b 0 2+25*(n-2*a 0)*b 0 3 by ring]
  have hLA : (n : ℚ)^2 * (n-(a 0 : ℚ)) / (25*(n-2*(a 0 : ℚ))) <
      ∑ x ∈ C 0, (d x : ℚ) := by
    have hden : 0 < (25 : ℚ) * (n-2*(a 0 : ℚ)) := by
      have hq : (2 : ℚ)*a 0 < n := by exact_mod_cast hAsmall
      linarith
    apply (div_lt_iff₀ hden).2
    rw [mul_comm (∑ x ∈ C 0, (d x : ℚ))]
    have h1 : a 0 ≤ n := by omega
    have h2 : 2*a 0 ≤ n := hAsmall.le
    rw [show (n : ℚ) - (a 0 : ℚ) = ((n-a 0 : ℕ) : ℚ) by exact (Nat.cast_sub h1).symm,
      show (n : ℚ) - 2*(a 0 : ℚ) = ((n-2*a 0 : ℕ) : ℚ) by
        rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat]]
    exact_mod_cast hsum
  have hDB : (∑ x ∈ B, (d x : ℚ)) ≤ (d z : ℚ)*(d u + (d v : ℚ)-d z) := by
    have hsum_le (x) (hx : x ∈ B) : (d x : ℚ) ≤ d u + (d v : ℚ) - d z := by
      have hh : (d z : ℚ) + d x ≤ d u + (d v : ℚ) := by
        exact_mod_cast hmax z x (mem_filter.mp hx).2
      linarith
    calc
      _ ≤ ∑ _x ∈ B, ((d u : ℚ) + d v - d z) := sum_le_sum hsum_le
      _ = _ := by simp [hmz, nsmul_eq_mul] <;> ring
  have hC := complement_cut G (C 0) B hA hB hAB hAsmall.le
    (by rw [hmz]; exact hBsmall.le) (by rw [hmz]; exact hsz) hfloor
  dsimp only at hC
  have hmcast : (∑ x ∈ C 0, (#(B.filter (G.Adj x)) : ℚ)) = (m : ℚ) := by
    simp only [m, Nat.cast_sum]
  rw [hmz, hmcast] at hC
  change (n : ℚ)^2 < 50 * (s^2 * ((e : ℚ) - ∑ x ∈ C 0, (d x : ℚ)) +
    s*(1-s)*((∑ x ∈ B, (d x : ℚ)) - m)) at hC
  have hs : 0 ≤ s ∧ s ≤ 1 := by
    have hnA : (2 : ℚ)*a 0 < n := by exact_mod_cast hAsmall
    have hnB : (2 : ℚ)*d z < n := by exact_mod_cast hBsmall
    have hpos : 0 < (n : ℚ) - a 0 - d z := by linarith
    exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩
  have hcut : (n : ℚ)^2 < 50 * (s^2 * ((e : ℚ) -
        (n : ℚ)^2*(n-(a 0 : ℚ))/(25*(n-2*(a 0 : ℚ)))) +
      s*(1-s)*((d z : ℚ)*(d u + (d v : ℚ)-d z)-m)) := by
    refine hC.trans_le (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_left hLA.le _) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_right hDB _) (mul_nonneg hs.1 (sub_nonneg.mpr hs.2))
  simp only [m, hm] at hbz' hba' hcut
  by_cases hzmin : d z ≤ a 0
  · exact hlo V G u v z p c hTF hn hnot3 he29 he8 hD hmom hI hdeg hmin hmax huv hduv h41 h4e
      hsumR hR2 hR67 hER50 hER47 hRnb hpal hp hfull (fun w hw hwm => hfloor _ (fun x => hw _) hwm)
      h32 h21 h10 hmid h2 hquad ha355 ha3 hpair hz hzhalf hbz' hba' hcut hzmin
  · exact hhi V G u v z p c hTF hn hnot3 he29 he8 hD hmom hI hdeg hmin hmax huv hduv h41 h4e
      hsumR hR2 hR67 hER50 hER47 hRnb hpal hp hfull (fun w hw hwm => hfloor _ (fun x => hw _) hwm)
      h32 h21 h10 hmid h2 hquad ha355 ha3 hpair hz hzhalf hbz' hba' hcut (lt_of_not_ge hzmin)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
