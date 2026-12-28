import OMAReductions.R_oeis_a385409_R1_H2_R1_H2_R1

-- Credit: @ErwinTxp
-- Source: https://oeis.org/A385409 (see also Z. Yang's table of first occurrences).

open OMA.S_oeis_a385409

namespace FourCubes

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def total (q : Quad) : ℕ :=
  q.1^3 + q.2.1^3 + q.2.2.1^3 + q.2.2.2^3

/-- Store the residues of the 301 squares as a bit set. -/
def mask (m : ℕ) : ℕ :=
  (List.range 301).foldr (fun k b => b ||| (1 <<< (k^2 % m))) 0

/-- The moduli are only a speed-up. The table below verifies that all
relevant squares pass these filters. An exact equality test follows. -/
def keep (s : ℕ) : Bool :=
  s ≤ 90000 && (mask 1260).testBit (s % 1260) &&
  (mask 2431).testBit (s % 2431) && (mask 1729).testBit (s % 1729)

def below (n : ℕ) := List.range' 1 (n - 1)

/-- Enumerating in decreasing order of the variables enforces all strict
inequalities without generating a four-dimensional box. -/
def candidates : List Quad :=
  (below 45).flatMap fun w =>
  (below w).flatMap fun z =>
  (below z).flatMap fun y =>
  (below y).filterMap fun x =>
    if keep (x^3 + y^3 + z^3 + w^3) then some (x,y,z,w) else none

def hits (k : ℕ) := candidates.filter fun q => total q == k^2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
lemma table : (List.range 301).all
    (fun k => keep (k^2) && decide ((hits k).length ≤ 7)) = true := by
  decide +kernel

lemma below_mem {x n : ℕ} (hx : 1 ≤ x) (hn : x < n) : x ∈ below n :=
  List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩

lemma covered {x y z w k : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (h : x^3 + y^3 + z^3 + w^3 = k^2) (hk : k ≤ 300) (hkeep : keep (k^2) = true) :
    (x, y, z, w) ∈ hits k := by
  have hw : w < 45 := by
    by_contra! hw
    have h₁ : 91125 ≤ w^3 := Nat.pow_le_pow_left hw 3
    have h₂ : k^2 ≤ 90000 := Nat.pow_le_pow_left hk 2
    omega
  refine List.mem_filter.mpr ⟨?_, beq_iff_eq.mpr h⟩
  refine List.mem_flatMap.mpr ⟨w, below_mem (by omega) hw, ?_⟩
  refine List.mem_flatMap.mpr ⟨z, below_mem (by omega) hzw, ?_⟩
  refine List.mem_flatMap.mpr ⟨y, below_mem (by omega) hyz, ?_⟩
  refine List.mem_filterMap.mpr ⟨x, below_mem hx hxy, ?_⟩
  simp only [h, hkeep, if_true]

/-- Counting the list gives an upper bound without a deduplication assumption. -/
lemma bound {k : ℕ} (hk : k ≤ 300) : solCount k ≤ 7 := by
  have h := List.all_eq_true.mp table k (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold solCount
  refine le_trans (Finset.card_le_card ?_) ((List.toFinset_card_le (hits k)).trans h.2)
  rintro ⟨x,y,z,w⟩ hp
  obtain ⟨hr, hxy, hyz, hzw, hsum⟩ := Finset.mem_filter.mp hp
  have hx := (Finset.mem_Icc.mp (Finset.mem_product.mp hr).1).1
  exact List.mem_toFinset.mpr (covered hx hxy hyz hzw hsum hk h.1)

end FourCubes

theorem OMA.solution : OMA.R_oeis_a385409_R1_H2_R1_H2_R1.H1 := by
  intro k i t hk _ _ _ hi hik _ _
  have hle := FourCubes.bound hk
  omega
