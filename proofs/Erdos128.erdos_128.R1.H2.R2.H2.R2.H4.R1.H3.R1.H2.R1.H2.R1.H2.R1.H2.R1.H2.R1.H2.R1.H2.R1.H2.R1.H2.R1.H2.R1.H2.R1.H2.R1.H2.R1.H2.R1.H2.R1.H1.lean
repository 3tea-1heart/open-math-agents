import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Partition ordered adjacent pairs, then use both orientations of each cut. -/

open scoped BigOperators Finset
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ c tag
  dsimp only
  intro hcut
  classical
  let B := Fin 3 × Fin 3
  let C (i : Fin 3) := ({x | c x = i} : Set V).ncard
  let T (i : Fin 3) := univ.filter fun x : V => c x = i
  let S (i : B) := univ.filter fun x : V => c x = i.1 ∧ tag x = i.2
  let b (j : Fin 3) := univ.filter fun i : B => i.1 = j
  let f (x y : V) : ℕ := if G.Adj x y then 1 else 0
  let p (i j : B) := ∑ z ∈ S j, #((S i).filter fun x => G.Adj x z)
  let w (i j : Fin 3) := ∑ l ∈ b j, ∑ k ∈ b i, (p k l + p l k)
  let Q (i j : Fin 3) := ∑ y ∈ T j, ∑ x ∈ T i, f x y
  have hSym (x y : V) : f x y = f y x := by
    simp only [f, G.adj_comm x y]
  have hP (i j : B) : p i j = ∑ y ∈ S j, ∑ x ∈ S i, f x y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hPSym (i j : B) : p i j = p j i := by
    rw [hP, hP, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hSym x y
  have hSplit (i : Fin 3) (g : V → ℕ) :
      (∑ x ∈ T i, g x) = ∑ k ∈ b i, ∑ x ∈ S k, g x := by
    let m (x : V) : B := (c x, tag x)
    have hm : ∀ x ∈ T i, m x ∈ b i := by simp [T, b, m]
    rw [← Finset.sum_fiberwise_of_maps_to hm g]
    refine Finset.sum_congr rfl fun k hk => ?_
    congr 1
    have hi : k.1 = i := by simpa [b] using hk
    ext x
    simp [T, S, m, hi]
    intro hc
    exact ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext (hc.trans hi.symm) h⟩
  have hw (i j : Fin 3) : w i j = 2 * Q i j := by
    have hDouble (k l : B) : p k l + p l k = 2 * p k l := by
      rw [hPSym l k, two_mul]
    simp only [w, hDouble, ← Finset.mul_sum]
    congr 1
    dsimp only [Q]
    rw [hSplit j (fun y => ∑ x ∈ T i, f x y)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hP]
    rw [Finset.sum_comm (s := b i) (t := S l)]
    exact Finset.sum_congr rfl fun y _ => (hSplit i (fun x => f x y)).symm
  have hQSym (i j : Fin 3) : Q i j = Q j i := by
    unfold Q
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hSym x y
  have hQDiag (i : Fin 3) : Q i i = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    apply Finset.sum_eq_zero
    intro x hx
    have hx' : c x = i := by simpa [T] using hx
    have hy' : c y = i := by simpa [T] using hy
    exact if_neg fun hadj => c.valid hadj (hx'.trans hy'.symm)
  have hColorSplit (g : V → ℕ) :
      (∑ x, g x) = ∑ i, ∑ x ∈ T i, g x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := univ)
      (fun _ _ => Finset.mem_univ _) g]
  have hAll : (∑ i, ∑ j, Q i j) = 2 * G.edgeSet.ncard := by
    have hExpand : (∑ y, ∑ x, f x y) = ∑ i, ∑ j, Q i j := by
      rw [hColorSplit (fun y => ∑ x, f x y),
        Finset.sum_comm (s := univ) (t := univ) (f := Q)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Q]
      rw [Finset.sum_comm (s := univ) (t := T j)]
      exact Finset.sum_congr rfl fun y _ => hColorSplit (fun x => f x y)
    rw [← hExpand]
    have hDegree (y : V) : (∑ x, f x y) = G.degree y := by
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter,
        Finset.card_eq_sum_ones, Finset.sum_filter]
      simp only [f, G.adj_comm]
    simp only [hDegree]
    rw [G.sum_degrees_eq_twice_card_edges, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  simp only [Fin.sum_univ_three, hQDiag, zero_add, add_zero,
    hQSym 1 0, hQSym 2 0, hQSym 2 1] at hAll
  change w 0 1/2 + w 0 2/2 + w 1 2/2 = G.edgeSet.ncard ∧
    (∀ i j, i ≠ j → C j * (Fintype.card V)^2 /
      (50 * (Fintype.card V / 2 - C i)) < w i j/2)
  refine ⟨?_, ?_⟩
  · simp only [hw, Nat.mul_comm 2, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    omega
  · intro i j hij
    have h := hcut i j hij
    change C j * (Fintype.card V)^2 < 25 * ((Fintype.card V/2 - C i) * w i j) at h
    rw [hw i j] at h
    have h' : C j * (Fintype.card V)^2 <
        50 * (Fintype.card V/2 - C i) * Q i j := by
      calc
        _ < _ := h
        _ = _ := by ring
    rw [hw, Nat.mul_comm 2, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact Nat.div_lt_of_lt_mul h'
