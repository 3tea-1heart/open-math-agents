import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
Sum the individual degree caps over the four color classes. Fractional
half-cuts supported on two of the largest classes bound their crossing
edges. Compare the endpoint colors of the maximum degree-sum edge.
-/

open scoped BigOperators
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

private lemma weighted_rectangle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (s t : ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
        (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
      (∑ x ∈ A, (#(B.filter (G.Adj x)) : ℚ)) * (s * t) := by
  have h (x : V) : (∑ y : V, if G.Adj x y then
      (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
      if x ∈ A then (#(B.filter (G.Adj x)) : ℚ) * (s * t) else 0 := by
    by_cases hx : x ∈ A
    · simp only [hx, if_true]
      have hs : (∑ y : V, if y ∈ B then (if G.Adj x y then s * t else 0) else 0) =
          ∑ y ∈ B, if G.Adj x y then s * t else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_filter]
      simp only [Nat.cast_one, one_mul]
      rw [← hs]
      refine sum_congr rfl fun y _ => ?_
      by_cases hB : y ∈ B <;> by_cases hxy : G.Adj x y <;> simp [hB, hxy]
    · simp [hx]
  simp_rw [h, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_mul]

private lemma pair_floor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hAB : Disjoint A B) (hb : 0 < #B)
    (hsmall : 2 * #A ≤ Fintype.card V) (hcover : Fintype.card V ≤ 2 * (#A + #B))
    (hfloor : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) :
    (Fintype.card V : ℚ)^2 * #B < 25 * ((Fintype.card V : ℚ) - 2 * #A) *
      ∑ x ∈ A, (#(B.filter (G.Adj x)) : ℚ) := by
  let n : ℚ := Fintype.card V
  let t : ℚ := (n / 2 - #A) / #B
  have hbq : (0 : ℚ) < #B := by exact_mod_cast hb
  have ha := (show 2 * (#A : ℚ) ≤ n by dsimp [n]; exact_mod_cast hsmall)
  have hc := (show n ≤ 2 * ((#A : ℚ) + #B) by dsimp [n]; exact_mod_cast hcover)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hbq.le
  have ht1 : t ≤ 1 := (div_le_one hbq).mpr (by linarith)
  have ht : t * #B = n / 2 - #A := div_mul_cancel₀ _ hbq.ne'
  let f : V → ℚ := fun x => if x ∈ A then 1 else 0
  let g : V → ℚ := fun x => if x ∈ B then t else 0
  let w : V → ℚ := fun x => f x + g x
  have hw (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    by_cases hx : x ∈ A
    · have hx' : x ∉ B := fun hy => disjoint_left.mp hAB hx hy
      simp [w, f, g, hx, hx']
    · by_cases hx' : x ∈ B <;> simp [w, f, g, hx, hx', ht0, ht1]
  have hm : ∑ x, w x = n / 2 := by
    dsimp only [w, f, g]
    rw [sum_add_distrib, ← sum_filter, ← sum_filter]
    simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hk : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x := by
    have hkq : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ n := by
      dsimp [n]
      exact_mod_cast (show 2 * (Fintype.card V / 2) ≤ Fintype.card V by omega)
    linarith
  have hq := hfloor w hw hk
  have hexpand (x y : V) : (if G.Adj x y then w x * w y else 0) =
      (if G.Adj x y then f x * f y else 0) + (if G.Adj x y then f x * g y else 0) +
      (if G.Adj x y then g x * f y else 0) + (if G.Adj x y then g x * g y else 0) := by
    by_cases h : G.Adj x y <;> simp [h, w]; ring
  have hzero (S : Finset V) (hs : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
      (∑ x ∈ S, (#(S.filter (G.Adj x)) : ℚ)) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have hf : S.filter (G.Adj x) = ∅ := filter_eq_empty_iff.mpr (hs x hx)
    simp [hf]
  have hsym : (∑ x ∈ B, (#(A.filter (G.Adj x)) : ℚ)) =
      ∑ x ∈ A, (#(B.filter (G.Adj x)) : ℚ) := by
    simp only [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [G.adj_comm y x]
  simp_rw [hexpand, sum_add_distrib] at hq
  dsimp only [f, g] at hq
  rw [weighted_rectangle, weighted_rectangle, weighted_rectangle, weighted_rectangle,
    hzero A hA, hzero B hB, hsym] at hq
  have hq' := mul_lt_mul_of_pos_right hq hbq
  change n ^ 2 * #B < _
  nlinarith only [hq', congrArg (fun q : ℚ => q * ∑ x ∈ A, (#(B.filter (G.Adj x)) : ℚ)) ht]


/-- Both endpoints use the three largest colors. -/
def H1 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
 (u v : V) (c : G.Coloring (Fin 4)),
 let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
 let d x := (N x).ncard; let R := Set.univ \ (N u ∪ N v); let r := (G.induce R).edgeSet.ncard
 let C i := univ.filter (c · = i); let a i := #(C i)
 let b i j := ∑ x ∈ C i, #((C j).filter (G.Adj x))
 G.CliqueFree 3 → 40 ≤ n → ¬ G.Colorable 3 → 11196*n^2 < 100000*e → 8*e ≤ n^2 →
 2*(∑ x, d x^2) ≤ n*e → 11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
 (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
 (∀ x, 1000*d x < 312*n ∧ d x + a (c x) + 1 ≤ n/2) → (∃ x, 4*d x ≤ n) →
 (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
 G.Adj u v → d u ≤ d v → 41*n < 250*d u → 4*e ≤ n*(d u+d v) →
 d u+d v+R.ncard = n → n ≤ 2*R.ncard → 6250*R.ncard < 3451*n →
 n^2 < 50*r → 1000*r < 47*n^2 → (G.induce R).Colorable 3 → ¬ (G.induce R).Colorable 2 →
 (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
   (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →
 a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 0 < a 3 →
 4*a 3 < n → n < 4*a 1 → n < 8*a 2 → n < 2*(a 1+a 2) →
 3*n^3*(n-a 3) < 25*(n-2*a 3)*(n+2*a 3)*e →
 40*a 0 < 13*n → 2*e+n+(∑ i, a i^2) ≤ n*(n/2) →
 (∑ x, (d x^2 + d x*(a (c x)+1))) ≤ 2*e*(n/2) → (∑ x, d x^2) ≤ e*(d u+d v) →
 (∀ i j, i ≠ j → i ≠ 3 → j ≠ 3 →
   (n : ℚ)^2*a j < 25*((n : ℚ)-2*a i)*b i j) →
 a (c u)+a (c v)+2 ≤ R.ncard →
 c u ≠ 3 → c v ≠ 3 → a 1+a 2+2 ≤ R.ncard → False

/-- One endpoint uses the smallest color. -/
def H2 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
 (u v : V) (c : G.Coloring (Fin 4)),
 let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
 let d x := (N x).ncard; let R := Set.univ \ (N u ∪ N v); let r := (G.induce R).edgeSet.ncard
 let C i := univ.filter (c · = i); let a i := #(C i)
 let b i j := ∑ x ∈ C i, #((C j).filter (G.Adj x))
 G.CliqueFree 3 → 40 ≤ n → ¬ G.Colorable 3 → 11196*n^2 < 100000*e → 8*e ≤ n^2 →
 2*(∑ x, d x^2) ≤ n*e → 11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
 (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
 (∀ x, 1000*d x < 312*n ∧ d x + a (c x) + 1 ≤ n/2) → (∃ x, 4*d x ≤ n) →
 (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
 G.Adj u v → d u ≤ d v → 41*n < 250*d u → 4*e ≤ n*(d u+d v) →
 d u+d v+R.ncard = n → n ≤ 2*R.ncard → 6250*R.ncard < 3451*n →
 n^2 < 50*r → 1000*r < 47*n^2 → (G.induce R).Colorable 3 → ¬ (G.induce R).Colorable 2 →
 (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
   (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →
 a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 0 < a 3 →
 4*a 3 < n → n < 4*a 1 → n < 8*a 2 → n < 2*(a 1+a 2) →
 3*n^3*(n-a 3) < 25*(n-2*a 3)*(n+2*a 3)*e →
 40*a 0 < 13*n → 2*e+n+(∑ i, a i^2) ≤ n*(n/2) →
 (∑ x, (d x^2 + d x*(a (c x)+1))) ≤ 2*e*(n/2) → (∑ x, d x^2) ≤ e*(d u+d v) →
 (∀ i j, i ≠ j → i ≠ 3 → j ≠ 3 →
   (n : ℚ)^2*a j < 25*((n : ℚ)-2*a i)*b i j) →
 a (c u)+a (c v)+2 ≤ R.ncard →
 (c u = 3 ∨ c v = 3) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro htop hsmall V _ _ G _ u v c c4 n e N d E R K p C a q
    hTF hn hnot3 he he8 hD hmom hI hdeg hmin hmax huv hduv h41 h4e
    hsumR hR2 hRmax hER hERmax hRnb _hrows _hfull _hfine
    h32 h21 h10 h3 h34 h14 h28 h12 hcubic hshort
  by_contra hno
  have hfloor (w : V → ℚ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      (hm : ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x) :
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0 := by
    exact lt_of_not_ge fun hle => hno (fractional_sparse_half G w hw hm hle)
  let b (i j : Fin 4) := ∑ x ∈ C i, #((C j).filter (G.Adj x))
  have hcolor (i : Fin 4) : ∀ x ∈ C i, ∀ y ∈ C i, ¬ G.Adj x y :=
    fun _ hx _ hy hxy => c4.valid hxy
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hCdis (i j : Fin 4) (hij : i ≠ j) : Disjoint (C i) (C j) :=
    disjoint_left.mpr fun _ hx hy => hij ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have hfiber (f : V → ℕ) :
      (∑ x : V, f x) = ∑ i : Fin 4, ∑ x ∈ C i, f x :=
    (sum_fiberwise_of_maps_to (g := fun x => c4 x) (fun _ _ => mem_univ _) f).symm
  have hcard : a 0 + a 1 + a 2 + a 3 = n := by
    have h := hfiber (fun _ => 1)
    simpa [Fin.sum_univ_four, a, C, n] using h.symm
  have hfin (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    fin_cases i <;> decide
  have ha_le (i : Fin 4) : a i ≤ a 0 := by
    fin_cases i
    · exact le_rfl
    · exact h10
    · exact h21.trans h10
    · exact h32.trans (h21.trans h10)
  have ha_pos (i : Fin 4) : 0 < a i := by
    rcases hfin i with rfl | rfl | rfl | rfl
    all_goals omega
  have hsize0 : 2 * a 0 ≤ n := by omega
  have hpair (i j : Fin 4) (hij : i ≠ j) (hi : i ≠ 3) (hj : j ≠ 3) :
      (n : ℚ)^2 * a j < 25 * ((n : ℚ) - 2 * a i) * b i j := by
    have hcover : n ≤ 2 * (a i + a j) := by
      rcases hfin i with rfl | rfl | rfl | rfl <;>
        rcases hfin j with rfl | rfl | rfl | rfl <;> first | contradiction | omega
    have hai := ha_le i
    have h := pair_floor G (C i) (C j) (hcolor i) (hcolor j) (hCdis i j hij)
      (ha_pos j) (show 2 * a i ≤ n by omega) hcover hfloor
    simpa only [b, Nat.cast_sum] using h
  have hdegcap (x : V) : 1000 * d x < 312 * n ∧ d x + a (c4 x) + 1 ≤ n/2 :=
    ⟨hdeg x, by have := hshort x; omega⟩
  have hclass (i : Fin 4) :
      (∑ x ∈ C i, d x) + a i * (a i + 1) ≤ a i * (n/2) := by
    calc
      _ = ∑ x ∈ C i, (d x + (a i + 1)) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        rfl
      _ ≤ ∑ _x ∈ C i, n/2 := by
        apply sum_le_sum
        intro x hx
        have h := (hdegcap x).2
        rw [(mem_filter.mp hx).2] at h
        omega
      _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        rfl
  have hcap : 2*e+n+(∑ i, a i^2) ≤ n*(n/2) := by
    have h := sum_le_sum (s := (univ : Finset (Fin 4))) fun i _ => hclass i
    simp only [sum_add_distrib, mul_add, mul_one, ← pow_two, ← sum_mul] at h
    have ha : ∑ i, a i = n := by rwa [Fin.sum_univ_four]
    have hd : (∑ i, ∑ x ∈ C i, d x) = 2*e := by
      rw [← hfiber d]; exact (two_mul_edgeSet_ncard G).symm
    rw [ha, hd] at h
    omega
  have hmomentCap : (∑ x, (d x^2 + d x*(a (c4 x)+1))) ≤ 2*e*(n/2) := by
    calc
      _ = ∑ x, d x * (d x + a (c4 x) + 1) := by
        apply sum_congr rfl
        intro x _
        ring
      _ ≤ ∑ x, d x * (n/2) :=
        sum_le_sum fun x _ => Nat.mul_le_mul_left _ (hdegcap x).2
      _ = _ := by rw [← sum_mul, ← two_mul_edgeSet_ncard G]
  have hconstant (f : V → ℕ) :
      (∑ x, ∑ y, if G.Adj x y then f x else 0) = ∑ x, d x * f x := by
    apply sum_congr rfl
    intro x _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [show d x = #((univ : Finset V).filter (G.Adj x)) from
      ncard_neighborSet_eq_card_filter G x]
    rfl
  have hswap : (∑ x, ∑ y, if G.Adj x y then d y else 0) =
      ∑ x, ∑ y, if G.Adj x y then d x else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    simp only [G.adj_comm y x]
  have hweighted : (∑ x, d x^2) ≤ e * (d u+d v) := by
    have hle : (∑ x, ∑ y, if G.Adj x y then d x+d y else 0) ≤
        ∑ x, ∑ y, if G.Adj x y then d u+d v else 0 := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      by_cases hxy : G.Adj x y
      · simpa only [if_pos hxy] using (hmax x y hxy).2
      · simp only [if_neg hxy, le_refl]
    have hsplit (x y : V) : (if G.Adj x y then d x+d y else 0) =
        (if G.Adj x y then d x else 0) + (if G.Adj x y then d y else 0) := by
      by_cases h : G.Adj x y <;> simp [h]
    simp_rw [hsplit, sum_add_distrib] at hle
    rw [hswap, hconstant, hconstant, ← sum_mul, ← two_mul_edgeSet_ncard G] at hle
    have hh : 2 * (∑ x, d x^2) ≤ 2 * (e * (d u+d v)) := by
      simpa only [← two_mul, ← pow_two, mul_assoc] using hle
    omega
  have hsq : n^2 ≤ 4 * ∑ i, a i^2 := by
    have ha : (∑ i, a i) = n := by rwa [Fin.sum_univ_four]
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (a i : ℚ))
    have hnq : (∑ i, (a i : ℚ)) = (n : ℚ) := by exact_mod_cast ha
    rw [hnq] at h
    norm_num at h
    exact_mod_cast h
  have hn40 : 40 ≤ n := by
    by_contra! h
    have h39 : 39 ≤ n := by
      by_contra! h38
      have hm := Nat.mul_le_mul_left n (show n ≤ 38 by omega)
      have hk := Nat.mul_le_mul_left n (show 2*(n/2) ≤ n by omega)
      nlinarith only [hm, hk, hsq, hcap, he, hn]
    have hn39 : n = 39 := by omega
    rw [hn39] at he hsq hcap
    norm_num at he hsq hcap
    omega
  have hcross :
      b 0 1 + b 0 2 ≤ ∑ x ∈ C 0, d x := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [show d x = #(univ.filter (G.Adj x)) from ncard_neighborSet_eq_card_filter G x]
    rw [← card_union_of_disjoint]
    · apply card_le_card
      intro y hy
      rcases mem_union.mp hy with hy | hy
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
    · exact (hCdis 1 2 (by decide)).mono (filter_subset ..) (filter_subset ..)
  have ha0 : 40 * a 0 < 13 * n := by
    let A : ℚ := a 0
    let M : ℚ := n
    let B : ℚ := b 0 1 + b 0 2
    have hm : 0 < M := by dsimp [M]; exact_mod_cast (show 0 < n by omega)
    have hA : 0 ≤ A := Nat.cast_nonneg _
    have hs : 0 ≤ M - 2*A := by dsimp [M,A]; exact sub_nonneg.mpr (by exact_mod_cast hsize0)
    have h12q : M / 2 < (a 1 : ℚ) + a 2 := by
      dsimp [M]
      have hq : (n : ℚ) < 2 * ((a 1 : ℚ) + a 2) := by exact_mod_cast h12
      linarith
    have hbp := hpair 0 1 (by decide) (by decide) (by decide)
    have hbq := hpair 0 2 (by decide) (by decide) (by decide)
    have hlow : M^3 / 2 < 25 * (M-2*A) * B := by
      dsimp [M,A,B] at *
      nlinarith only [hbp, hbq, mul_lt_mul_of_pos_left h12q (sq_pos_of_pos hm)]
    have hrow : B ≤ A * (M/2-A) := by
      have hc : b 0 1 + b 0 2 + a 0 * (a 0+1) ≤ a 0 * (n/2) := by
        have h0 := hclass 0
        have hb := hcross
        omega
      have hq : B + A*(A+1) ≤ A*((n/2 : ℕ) : ℚ) := by
        dsimp [A,B]
        exact_mod_cast hc
      have hk : (2 : ℚ) * ((n/2 : ℕ) : ℚ) ≤ M := by
        dsimp [M]
        exact_mod_cast (show 2*(n/2) ≤ n by omega)
      nlinarith only [hq, mul_nonneg hA (sub_nonneg.mpr hk), hA]
    by_contra! h
    have hh : (13/40 : ℚ)*M ≤ A := by
      have hq : (13 : ℚ)*M ≤ 40*A := by dsimp [M,A]; exact_mod_cast h
      linarith
    have hfirst : A*(M-2*A) ≤ (91/800 : ℚ)*M^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hh)
        (show 0 ≤ 2*A - (7/20 : ℚ)*M by linarith)]
    have hsecond : M-2*A ≤ (7/20 : ℚ)*M := by linarith
    have hu1 := mul_le_mul_of_nonneg_left hrow hs
    have hu2 := mul_le_mul_of_nonneg_right hfirst hs
    have hu3 := mul_le_mul_of_nonneg_left hsecond
      (show 0 ≤ (91/800 : ℚ)*M^2 by positivity)
    nlinarith only [hlow, hu1, hu2, hu3, pow_pos hm 3]
  have hends : a (c4 u) + a (c4 v) + 2 ≤ R.ncard := by
    have hu := (hdegcap u).2
    have hv := (hdegcap v).2
    omega
  by_cases hc : c4 u = 3 ∨ c4 v = 3
  · exact hsmall V G u v c4 hTF hn40 hnot3 he he8 hD hmom hI hdegcap hmin
      (fun x y hxy => (hmax x y hxy).2) huv hduv h41 h4e hsumR hR2 hRmax hER hERmax
      ⟨c⟩ hRnb hfloor h32 h21 h10 h3 h34 h14 h28 h12 hcubic ha0 hcap hmomentCap hweighted hpair hends hc
  · have hu : c4 u ≠ 3 := fun h => hc (Or.inl h)
    have hv : c4 v ≠ 3 := fun h => hc (Or.inr h)
    have hne : c4 u ≠ c4 v := c4.valid huv
    have htwo : a 1 + a 2 ≤ a (c4 u) + a (c4 v) := by
      rcases hfin (c4 u) with hcu | hcu | hcu | hcu
      all_goals rcases hfin (c4 v) with hcv | hcv | hcv | hcv
      all_goals rw [hcu] at hu
      all_goals rw [hcv] at hv
      all_goals rw [hcu, hcv] at hne ⊢
      all_goals first | contradiction | omega
    exact htop V G u v c4 hTF hn40 hnot3 he he8 hD hmom hI hdegcap hmin
      (fun x y hxy => (hmax x y hxy).2) huv hduv h41 h4e hsumR hR2 hRmax hER hERmax
      ⟨c⟩ hRnb hfloor h32 h21 h10 h3 h34 h14 h28 h12 hcubic ha0 hcap hmomentCap hweighted hpair hends
      hu hv ((Nat.add_le_add_right htwo 2).trans hends)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
