import OMAReductions.R_oeis_a186265_R2_H1_R1_H2_R1

-- Source: https://oeis.org/A186265 (Benoit Cloitre).
-- The bounded proofs for x ≤ 300 by @xmx-114514 and @remuonageru
-- use the next known zero as a cutoff. Here we determine both endpoints.
open OMA.S_oeis_a186265

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2600000 in
private lemma zero_table :
    (Finset.Ioc 300 617).filter (fun i => u i = 0) = {311, 617} := by
  decide +kernel

/-- No size bound on the second zero, or restriction on the gcd drops, is needed. -/
private lemma consecutive {x y : ℕ} (hlo : 300 < x) (hhi : x ≤ 600) (hxy : x < y)
    (hx : u x = 0) (hy : u y = 0) (gap : ∀ j, x < j → j < y → u j ≠ 0) :
    x = 311 ∧ y = 617 := by
  have mem (i : ℕ) : i ∈ ({311, 617} : Finset ℕ) ↔ (300 < i ∧ i ≤ 617) ∧ u i = 0 := by
    rw [← zero_table, Finset.mem_filter, Finset.mem_Ioc]
  have h617 : u 617 = 0 := ((mem 617).mp (by simp)).2
  have stop : y ≤ 617 := le_of_not_gt fun h => gap 617 (by omega) h h617
  have mx := (mem x).mpr ⟨⟨hlo, by omega⟩, hx⟩
  have my := (mem y).mpr ⟨⟨by omega, stop⟩, hy⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at mx my
  omega

theorem OMA.solution : OMA.R_oeis_a186265_R2_H1_R1_H2_R1.H1 := by
  intro x y hlo hhi _ _ hxy hx hy gap _ _
  rw [(consecutive hlo hhi hxy hx hy gap).2]
  norm_num
