import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! A minimum integer half-set has no improving one-vertex swap. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _
  dsimp only
  intro hcut
  let n := Fintype.card V
  let a (x y : V) : ℕ := if G.Adj x y then 1 else 0
  let b (T : Finset V) (x : V) := ∑ y ∈ T, a x y
  let cost (T : Finset V) := ∑ x ∈ T, b T x
  let sets := (univ : Finset V).powersetCard (n/2)
  have hsets : sets.Nonempty := powersetCard_nonempty.mpr (by
    simpa [n] using Nat.div_le_self n 2)
  obtain ⟨S, hS, hmin⟩ := sets.exists_min_image cost hsets
  have hcard : S.card = n/2 := (mem_powersetCard.mp hS).2
  refine ⟨S, hcard, ?_, ?_⟩
  · change n^2 < 25 * cost S
    let w (x : V) : ℚ := if x ∈ S then 1 else 0
    have hw (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
      by_cases hx : x ∈ S <;> simp [w, hx]
    have hmass : (∑ x, w x) = (S.card : ℚ) := by
      rw [← sum_subset (subset_univ S) (f := w)]
      · simp [w, sum_congr rfl (fun x hx => if_pos hx)]
      · intro x _ hx
        simp [w, hx]
    let f (x y : V) : ℚ := if G.Adj x y then w x * w y else 0
    have hrow (x : V) (hx : x ∈ S) : (∑ y, f x y) = (b S x : ℚ) := by
      rw [← sum_subset (subset_univ S) (f := f x)]
      · dsimp only [b]
        push_cast
        apply sum_congr rfl
        intro y hy
        by_cases hxy : G.Adj x y <;> simp [f, w, a, hx, hy, hxy]
      · intro y _ hy
        simp [f, w, hy]
    have hcost : (∑ x, ∑ y, f x y) = (cost S : ℚ) := by
      rw [← sum_subset (subset_univ S) (f := fun x => ∑ y, f x y)]
      · dsimp only [cost]
        push_cast
        exact sum_congr rfl hrow
      · intro x _ hx
        simp [f, w, hx]
    have h := hcut w hw (by rw [hmass, hcard])
    change (n : ℚ)^2 < 25 * (∑ x, ∑ y, f x y) at h
    rw [hcost] at h
    exact_mod_cast h
  · intro x hx y hy
    change b S x + a x y ≤ b S y
    let T := S.erase x
    have hxT : x ∉ T := notMem_erase x S
    have hyT : y ∉ T := fun h => hy (mem_of_mem_erase h)
    have hxS : insert x T = S := insert_erase hx
    have hyS : (insert y T).card = n/2 := by
      rw [card_insert_of_notMem hyT, ← card_insert_of_notMem hxT, hxS, hcard]
    have hswap := hmin (insert y T) (mem_powersetCard.mpr ⟨subset_univ _, hyS⟩)
    have hsymmetric (z t : V) : a z t = a t z := by
      simp only [a, G.adj_comm z t]
    have hinsert (z : V) (hz : z ∉ T) : cost (insert z T) = cost T + 2 * b T z := by
      have hb (t : V) : b (insert z T) t = a t z + b T t := sum_insert hz
      have hself : a z z = 0 := by simp [a]
      unfold cost
      rw [sum_insert hz, hb, hself, zero_add]
      simp_rw [hb, sum_add_distrib, hsymmetric _ z]
      change b T z + (b T z + cost T) = cost T + 2 * b T z
      omega
    rw [← hxS, hinsert x hxT, hinsert y hyT] at hswap
    have hxx : b S x = b T x := by
      rw [← hxS]
      unfold b
      rw [sum_insert hxT]
      simp [a]
    have hyx : b S y = a y x + b T y := by
      rw [← hxS]
      exact sum_insert hxT
    rw [hxx, hyx, hsymmetric x y]
    omega
