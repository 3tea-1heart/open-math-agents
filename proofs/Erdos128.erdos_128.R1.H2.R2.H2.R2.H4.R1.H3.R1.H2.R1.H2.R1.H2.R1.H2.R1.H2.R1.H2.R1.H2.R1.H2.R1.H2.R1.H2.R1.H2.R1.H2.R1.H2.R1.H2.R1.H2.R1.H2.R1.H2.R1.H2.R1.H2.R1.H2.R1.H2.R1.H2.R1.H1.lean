import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the neighborhood bounds and the quadratic bounds on each edge degree sum. -/

open scoped BigOperators Finset
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ M
  dsimp only
  intro htf hcomp hedge
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let k := n/2
  let d (x : V) := (G.neighborSet x).ncard
  let D := ∑ x, d x^2
  let J := ∑ x, d x^3
  let T (f : V → V → ℕ) := ∑ x, ∑ y ∈ G.neighborFinset x, f x y
  have hHand : (∑ x, d x) = 2*e := (two_mul_edgeSet_ncard G).symm
  have hcard (x : V) : #(G.neighborFinset x) = d x := by
    change _ = (G.neighborSet x).ncard
    rw [ncard_neighborSet_eq_card_filter G x]
    simp [G.neighborFinset_eq_filter]
  have hpartition (x : V) :
      e = (G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard + ∑ y ∈ G.neighborFinset x, d y := by
    let I := G.neighborFinset x
    let S := univ \ I
    let E := (G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard
    have hcoe : (↑S : Set V) = Set.univ \ G.neighborSet x := by
      ext y
      simp [S, I]
    have hdisj : Disjoint I S := disjoint_sdiff
    have hunion : I ∪ S = univ := union_sdiff_of_subset (subset_univ I)
    have hI : ∀ y ∈ I, ∀ z ∈ I, ¬ G.Adj y z := by
      intro y hy z hz hyz
      exact G.isIndepSet_neighborSet_of_triangleFree htf x
        ((G.mem_neighborFinset x y).mp hy) ((G.mem_neighborFinset x z).mp hz)
        (G.ne_of_adj hyz) hyz
    have hcross : (∑ y ∈ S, #(I.filter (G.Adj y))) = ∑ y ∈ I, #(S.filter (G.Adj y)) := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by simp only [G.adj_comm z y]
    have hfilter (y : V) : #(univ.filter (G.Adj y)) =
        #(I.filter (G.Adj y)) + #(S.filter (G.Adj y)) := by
      rw [← hunion, filter_union, card_union_of_disjoint
        (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
    have hzero (y : V) (hy : y ∈ I) : #(I.filter (G.Adj y)) = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun z hz => hI y hy z hz
    have hfull : (∑ y : V, #(univ.filter (G.Adj y))) = 2*e := by
      rw [← hHand]
      exact sum_congr rfl fun y _ => (ncard_neighborSet_eq_card_filter G y).symm
    have hsplit : 2*e = 2*(∑ y ∈ I, #(S.filter (G.Adj y)))+2*E := by
      rw [← hfull]
      simp_rw [hfilter]
      have hz : (∑ y ∈ I, #(I.filter (G.Adj y))) = 0 := sum_eq_zero hzero
      rw [← hunion, sum_union hdisj, sum_add_distrib, sum_add_distrib, hz, zero_add,
        hcross, ← two_mul_induce_edgeSet_ncard, hcoe]
      change _ = _ + 2*(G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard
      omega
    have hneigh : (∑ y ∈ I, d y) = ∑ y ∈ I, #(S.filter (G.Adj y)) := by
      apply sum_congr rfl
      intro y hy
      rw [show d y = #(univ.filter (G.Adj y)) from ncard_neighborSet_eq_card_filter G y,
        hfilter, hzero y hy, zero_add]
    change e = E + ∑ y ∈ I, d y
    omega
  have hadd (f g : V → V → ℕ) : T (fun x y => f x y + g x y) = T f + T g := by
    simp only [T, sum_add_distrib]
  have hmul (a : ℕ) (f : V → V → ℕ) : T (fun x y => a*f x y) = a*T f := by
    simp only [T, mul_sum]
  have hleft (f : V → ℕ) : T (fun x _ => f x) = ∑ x, d x*f x := by
    simp only [T, sum_const, smul_eq_mul, hcard]
  have hsymm (f : V → V → ℕ) : T (fun x y => f y x) = T f := by
    simp only [T, G.neighborFinset_eq_filter, sum_filter]
    rw [sum_comm]
    simp only [G.adj_comm]
  let s (x y : V) := d x + d y
  have hs : T s = 2*D := by
    change T (fun x y => d x + d y) = _
    rw [hadd, hsymm (fun x _ => d x), hleft]
    simp only [D, d, pow_two, two_mul]
  have hsq : T (fun x y => s x y^2) = 2*J + 2*T (fun x y => d x*d y) := by
    simp_rw [show ∀ x y, s x y^2 = d x^2+d y^2+2*(d x*d y) from fun x y => by dsimp [s]; ring]
    rw [hadd, hadd, hmul, hsymm (fun x _ => d x^2), hleft]
    simp only [J, two_mul,
      show ∀ x : V, d x*d x^2 = d x^3 from fun x => by ring]
  have hTle (f g : V → V → ℕ)
      (h : ∀ x y, G.Adj x y → f x y ≤ g x y) : T f ≤ T g := by
    exact sum_le_sum fun x _ => sum_le_sum fun y hy => h x y ((G.mem_neighborFinset x y).mp hy)
  have hconst (a : ℕ) : T (fun _ _ => a) = a*(2*e) := by
    rw [hleft]
    simp_rw [mul_comm (_ : ℕ) a, ← mul_sum, hHand]
  have hCap := hTle s (fun _ _ => M) (fun x y hxy => (hedge x y hxy).2)
  rw [hs, hconst] at hCap
  have hDeficit : D ≤ M*e := by
    rw [show M*(2*e) = 2*(M*e) by ring] at hCap
    omega
  have hSecant := hTle (fun x y => s x y^2+M*k) (fun x y => (M+k)*s x y) (by
    intro x y hxy
    obtain ⟨hlo, hhi⟩ := hedge x y hxy
    change k ≤ s x y at hlo
    change s x y ≤ M at hhi
    have h := mul_nonneg (sub_nonneg.mpr (show (s x y : ℤ) ≤ M by exact_mod_cast hhi))
      (sub_nonneg.mpr (show (k : ℤ) ≤ s x y by exact_mod_cast hlo))
    zify
    linarith only [h])
  rw [hadd, hsq, hconst, hmul, hs] at hSecant
  have hLocal (x : V) :
      (4*e+1+3*n*d x+n)*d x ≤
        (n^2+2*d x+2*d x^2+4*(∑ y ∈ G.neighborFinset x, d y))*d x := by
    let b := (n-1-d x)*(n-2*d x)
    have hc := hcomp x
    change 4*(G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard < b at hc
    have hpos : 0 < n-2*d x := by
      by_contra! h
      have hz : n-2*d x = 0 := by omega
      simp [b, hz] at hc
    have hn : 1≤n := by omega
    have hd : 2*d x≤n := by omega
    have hx : d x≤n-1 := by omega
    have hclear : 4*e+1 ≤ 4*(∑ y ∈ G.neighborFinset x, d y)+b := by
      rw [hpartition x]
      omega
    apply Nat.mul_le_mul_right
    dsimp only [b] at hclear
    zify [hn, hx, hd] at hclear ⊢
    linarith only [hclear]
  have hMoment :
      8*e^2+3*n*D+2*(n+1)*e ≤ 2*n^2*e+2*D+2*J+4*T (fun x y => d x*d y) := by
    calc
      _ = ∑ x : V, ((4*e+1+3*n*d x+n)*d x) := by
        simp_rw [show ∀ x : V, (4*e+1+3*n*d x+n)*d x =
            (4*e+1+n)*d x+3*n*d x^2 from fun x => by ring,
          sum_add_distrib, ← mul_sum, hHand, D]
        ring
      _ ≤ ∑ x : V, ((n^2+2*d x+2*d x^2+4*(∑ y ∈ G.neighborFinset x, d y))*d x) :=
        sum_le_sum fun x _ => hLocal x
      _ = _ := by
        simp_rw [show ∀ x : V, (n^2+2*d x+2*d x^2+4*(∑ y ∈ G.neighborFinset x, d y))*d x =
            n^2*d x+2*d x^2+2*d x^3+4*(d x*(∑ y ∈ G.neighborFinset x, d y)) from fun x => by ring,
          sum_add_distrib, ← mul_sum, hHand, D, J]
        simp only [T, mul_sum]
        ring
  change 8*e^2+3*n*D+2*J+2*(n+1)*e+4*k*(M*e-D)≤2*n^2*e+(4*M+2)*D
  zify [hDeficit] at hSecant hMoment ⊢
  linarith only [hSecant, hMoment]
