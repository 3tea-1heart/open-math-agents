import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1

/-! Keep one neighborhood and the isolates, then fill to half from the other neighborhood without its universal vertex. -/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
  classical
  intro V _ G
  dsimp only
  intro hTF hEdge hIsolates hPosDegree hFail u v huv
  let A := G.neighborSet u
  let B := G.neighborSet v \ ({u} : Set V)
  let Z : Set V := {x | (G.neighborSet x).ncard = 0}
  let k := Fintype.card V / 2
  let m := k - Z.ncard - A.ncard
  have hEdgeUV := hEdge u v huv
  change Fintype.card V ≤ 2 * (A.ncard + (G.neighborSet v).ncard) at hEdgeUV
  have hZpos : 0 < Z.ncard := (Set.ncard_pos (s := Z)).mpr hIsolates
  have hBsize : B.ncard + 1 = (G.neighborSet v).ncard := by
    have h := Set.ncard_sdiff_add_ncard_of_subset
      (Set.singleton_subset_iff.mpr (show u ∈ G.neighborSet v from huv.symm))
    simpa only [Set.ncard_singleton] using h
  have hm : m ≤ B.ncard := by
    dsimp only [m, k]
    omega
  have hBpos : 0 < B.ncard := by
    have h := hPosDegree u v huv
    omega
  have hBq : (0 : ℚ) < B.ncard := by exact_mod_cast hBpos
  let t : ℚ := (m : ℚ) / (B.ncard : ℚ)
  have ht0 : 0 ≤ t := div_nonneg (by positivity) hBq.le
  have ht1 : t ≤ 1 := (div_le_one hBq).mpr (by exact_mod_cast hm)
  have htMass : t * (B.ncard : ℚ) = (m : ℚ) := div_mul_cancel₀ _ hBq.ne'
  have hDisj : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb =>
    not_adj_of_cliqueFree_three hTF ha (show G.Adj v _ from hb.1).symm huv
  have hIso (x y : V) (hxy : G.Adj x y) : x ∉ Z := by
    have hp : 0 < (G.neighborSet x).ncard := (Set.ncard_pos (s := G.neighborSet x)).mpr ⟨y, hxy⟩
    exact Nat.ne_of_gt hp
  let weight (S : Set V) (q : ℚ) (x : V) := if x ∈ S then q else 0
  let f (x : V) := weight A 1 x + weight B t x + weight Z 1 x
  have hBox (x : V) : 0 ≤ f x ∧ f x ≤ 1 := by
    by_cases hA : x ∈ A
    · have hB : x ∉ B := fun hb => Set.disjoint_left.mp hDisj hA hb
      have hZ := hIso x u (show G.Adj u x from hA).symm
      simp [f, weight, hA, hB, hZ]
    · by_cases hB : x ∈ B
      · have hZ := hIso x v (show G.Adj v x from hB.1).symm
        simpa [f, weight, hA, hB, hZ] using And.intro ht0 ht1
      · by_cases hZ : x ∈ Z <;> simp [f, weight, hA, hB, hZ]
  have sumIndicator (S : Set V) (q : ℚ) :
      (∑ x : V, weight S q x) = q * (S.ncard : ℚ) := by
    let hs : S.Finite := Set.toFinite _
    have hFilter : Finset.univ.filter (fun x : V => x ∈ S) = hs.toFinset := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
    calc
      (∑ x : V, weight S q x) =
          ∑ x : V, q * (if x ∈ S then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ S <;> simp [weight, hx]
      _ = q * (S.ncard : ℚ) := by
        rw [← Finset.mul_sum, Finset.sum_boole, hFilter, Set.ncard_eq_toFinset_card S hs]
  have hMass : (k : ℚ) ≤ ∑ x, f x := by
    simp only [f, Finset.sum_add_distrib, sumIndicator, one_mul, htMass]
    exact_mod_cast (show k ≤ A.ncard + m + Z.ncard by dsimp only [m]; omega)
  let P (x y : V) := x ∈ A ∧ y ∈ B ∧ G.Adj x y
  let C (x y : V) : ℚ := if P x y then 1 else 0
  have hPair (x y : V) :
      (if G.Adj x y then f x * f y else 0) = t * (C x y + C y x) := by
    by_cases hxy : G.Adj x y
    · have hxZ := hIso x y hxy
      have hyZ := hIso y x hxy.symm
      have hAA (hxA : x ∈ A) : y ∉ A := fun hyA =>
        not_adj_of_cliqueFree_three hTF (show G.Adj u x from hxA) hxy hyA
      have hBB (hxB : x ∈ B) : y ∉ B := fun hyB =>
        not_adj_of_cliqueFree_three hTF (show G.Adj v x from hxB.1) hxy hyB.1
      by_cases hxA : x ∈ A
      · have hxB : x ∉ B := fun h => Set.disjoint_left.mp hDisj hxA h
        by_cases hyB : y ∈ B <;> simp [f, weight, C, P, hxy, hxZ, hyZ, hxA, hxB, hAA hxA, hyB]
      · by_cases hxB : x ∈ B
        · by_cases hyA : y ∈ A <;>
            simp [f, weight, C, P, hxy, hxy.symm, hxZ, hyZ, hxA, hxB, hBB hxB, hyA]
        · simp [f, weight, C, P, hxy, hxZ, hxA, hxB]
    · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
      simp [C, P, hxy, hyx]
  let cross : ℕ := ∑ x, ∑ y, if P x y then 1 else 0
  have hCount : (∑ x : V, ∑ y : V, C x y) = (cross : ℚ) := by
    simp only [cross, C, Nat.cast_sum]
    congr 1
    ext x
    congr 1
    ext y
    split_ifs <;> norm_num
  have hDouble :
      (∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0) =
        2 * t * (cross : ℚ) := by
    simp only [hPair, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hSwap : (∑ x : V, ∑ y : V, C y x) = ∑ x : V, ∑ y : V, C x y := Finset.sum_comm
    rw [hSwap, hCount]
    ring
  have hStrict : (Fintype.card V : ℚ) ^ 2 <
      25 * (∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0) := by
    by_contra! hCheap
    obtain ⟨S, hSize, hCost⟩ := fractional_sparse_half G f hBox hMass hCheap
    exact (not_lt_of_ge hCost) (hFail S hSize)
  rw [hDouble] at hStrict
  have hClear := mul_lt_mul_of_pos_right hStrict hBq
  have hProduct : 25 * (2 * t * (cross : ℚ)) * (B.ncard : ℚ) =
      50 * (m : ℚ) * (cross : ℚ) := by
    calc
      _ = 50 * (t * (B.ncard : ℚ)) * (cross : ℚ) := by ring
      _ = _ := by rw [htMass]
  rw [hProduct] at hClear
  have hNat : Fintype.card V ^ 2 * B.ncard < 50 * m * cross := by
    exact_mod_cast hClear
  have hDiff : (G.neighborSet v).ncard - 1 = B.ncard := by omega
  rw [hDiff]
  exact hNat
