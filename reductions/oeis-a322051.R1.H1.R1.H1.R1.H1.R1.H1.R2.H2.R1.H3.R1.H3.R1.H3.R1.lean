import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3
-- Credit: @czm111111

-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383769
-- The update rule step_agree and the oblique-wall geometry are due to @nnkostov.

/-!
Put s = 2^m. Instead of comparing the full wedge at times 3s and 7s,
record one integer for each boundary cell, its number of occupied instants
since 2s or 6s. Only two entrance columns and five exterior diagonals
are needed. Reflection lets us record only the upper half. The diagonal
traces stop one step sooner since they are used only as inputs.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1

open Finset OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1 (gen_mono gen_ny mem_nbrs')
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2 (speed)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1 (step_agree)

/-- Occupation counts on the five exterior lines above the wedge. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ x y : ℤ, 5 * (2:ℤ)^m ≤ x → 0 ≤ y →
    8 * (2:ℤ)^m < x + 2*y → x + 2*y ≤ 8 * (2:ℤ)^m + 5 →
    ((range (2^m)).filter (fun j => (x,y) ∈ gen (2 * 2^m + j))).card =
      ((range (2^m)).filter (fun j => (x + 8 * (2:ℤ)^m,y) ∈ gen (6 * 2^m + j))).card

/-- Occupation counts on the two entrance columns, including the last instant. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ x y : ℤ, 5 * (2:ℤ)^m ≤ x → x ≤ 5 * (2:ℤ)^m + 1 →
    0 ≤ y → x + 2*y ≤ 8 * (2:ℤ)^m →
    ((range (2^m+1)).filter (fun j => (x,y) ∈ gen (2 * 2^m + j))).card =
      ((range (2^m+1)).filter (fun j => (x + 8 * (2:ℤ)^m,y) ∈ gen (6 * 2^m + j))).card

/-- The exterior counts already follow from the single-tip comparison in the
parent reduction. Adapt its ray_bridge_pos to the preceding time interval. -/
lemma wall_of_sector (copy : OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1.H1) : H1 := by
  intro m hm x y hx hy hlo hhi
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro u hu
  rw [mem_range] at hu
  have hm1 : 5 ≤ m + 1 := by omega
  have hm2 : 5 ≤ m + 2 := by omega
  have hpow : 16 ≤ (2:ℤ)^m :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hm
  have hp1 : (2:ℤ)^(m+1) = 2 * (2:ℤ)^m := by rw [pow_succ]; ring
  have hp2 : (2:ℤ)^(m+2) = 4 * (2:ℤ)^m := by rw [pow_succ, pow_succ]; ring
  have hn1 : 2^(m+1) = 2 * 2^m := by rw [pow_succ]; ring
  have hn2 : 2^(m+2) = 4 * 2^m := by rw [pow_succ, pow_succ]; ring
  have a1 := copy (m+1) u hm1 (by omega) (x - 4 * (2:ℤ)^m) (y - 2 * (2:ℤ)^m)
    (by omega) (by omega) (Or.inl (by omega))
  have a2 := gen_ny u (x - 4 * (2:ℤ)^m) (2 * (2:ℤ)^m - y)
  have a3 := copy (m+1) u hm1 (by omega) (x - 4 * (2:ℤ)^m) (2 * (2:ℤ)^m - y)
    (by omega) (by omega) (Or.inl (by omega))
  have a4 := gen_ny (2 * 2^m + u) x (4 * (2:ℤ)^m - y)
  have a5 := copy (m+2) (2 * 2^m + u) hm2 (by omega) x (y - 4 * (2:ℤ)^m)
    (by omega) (by omega) (Or.inl (by omega))
  rw [show (x - 4 * (2:ℤ)^m + 2 * (2:ℤ)^(m+1), y - 2 * (2:ℤ)^m + (2:ℤ)^(m+1)) = (x, y) by
        apply Prod.ext <;> simp only [hp1] <;> ring,
      show 2^(m+1) + u = 2 * 2^m + u by omega] at a1
  rw [show -(2 * (2:ℤ)^m - y) = y - 2 * (2:ℤ)^m by ring] at a2
  rw [show (x - 4 * (2:ℤ)^m + 2 * (2:ℤ)^(m+1), 2 * (2:ℤ)^m - y + (2:ℤ)^(m+1)) =
        (x, 4 * (2:ℤ)^m - y) by apply Prod.ext <;> simp only [hp1] <;> ring,
      show 2^(m+1) + u = 2 * 2^m + u by omega] at a3
  rw [show -(4 * (2:ℤ)^m - y) = y - 4 * (2:ℤ)^m by ring] at a4
  rw [show (x + 2 * (2:ℤ)^(m+2), y - 4 * (2:ℤ)^m + (2:ℤ)^(m+2)) =
        (x + 8 * (2:ℤ)^m, y) by apply Prod.ext <;> simp only [hp2] <;> ring,
      show 2^(m+2) + (2 * 2^m + u) = 6 * 2^m + u by omega] at a5
  exact a1.symm.trans (a2.trans (a3.trans (a4.symm.trans a5)))

/-- A cell, once alive, remains alive. -/
private lemma persists {a b : ℕ} (h : a ≤ b) : gen a ⊆ gen b := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans ih (gen_mono _)

/-- The occupied indices form a final segment. If a witness were missing from
the second trace, that trace would be a proper subset of the first one. -/
private lemma trace_imp {n a b i : ℕ} {p q : ℤ × ℤ}
    (same : ((range n).filter (fun j => p ∈ gen (a+j))).card =
      ((range n).filter (fun j => q ∈ gen (b+j))).card)
    (hi : i < n) (hp : p ∈ gen (a+i)) : q ∈ gen (b+i) := by
  by_contra miss
  have sub : (range n).filter (fun j => q ∈ gen (b+j)) ⊆
      (range n).filter (fun j => p ∈ gen (a+j)) := by
    intro j hj
    obtain ⟨hj, hq⟩ := mem_filter.mp hj
    have lt : i < j := lt_of_not_ge fun h => miss (persists (Nat.add_le_add_left h b) hq)
    exact mem_filter.mpr ⟨hj, persists (Nat.add_le_add_left lt.le a) hp⟩
  have eq := eq_of_subset_of_card_le sub same.le
  have mem : i ∈ (range n).filter (fun j => p ∈ gen (a+j)) :=
    mem_filter.mpr ⟨mem_range.mpr hi, hp⟩
  rw [← eq] at mem
  exact miss (mem_filter.mp mem).2

private lemma read_trace {n a b i : ℕ} {p q : ℤ × ℤ}
    (same : ((range n).filter (fun j => p ∈ gen (a+j))).card =
      ((range n).filter (fun j => q ∈ gen (b+j))).card)
    (hi : i < n) : p ∈ gen (a+i) ↔ q ∈ gen (b+i) :=
  ⟨trace_imp same hi, trace_imp same.symm hi⟩

private lemma upper_iff (t : ℕ) (x y : ℤ) :
    (x,y) ∈ gen t ↔ (x,|y|) ∈ gen t := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_nonpos hy, gen_ny]

private lemma propagate (wall : H1) (entrance : H2) (m u : ℕ) (hm : 4 ≤ m)
    (hu : u ≤ 2^m) (x y : ℤ) (hx : 5 * (2:ℤ)^m ≤ x)
    (hxy : x + 2 * |y| ≤ 8 * (2:ℤ)^m) :
    (x,y) ∈ gen (2 * 2^m + u) ↔ (x + 8 * (2:ℤ)^m,y) ∈ gen (6 * 2^m + u) := by
  induction u generalizing x y with
  | zero =>
    have hs : 0 < (2:ℤ)^m := by positivity
    constructor <;> intro h
    · have ht := (speed _ _ h).1
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_zero] at ht
      omega
    · have ht := (speed _ _ h).1
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_zero] at ht
      omega
  | succ u ih =>
    by_cases entry : x ≤ 5 * (2:ℤ)^m + 1
    · rw [upper_iff _ x y, upper_iff _ (x + 8 * (2:ℤ)^m) y]
      exact read_trace (entrance m hm x |y| hx entry (abs_nonneg y) hxy) (Nat.lt_succ_of_le hu)
    have advance := step_agree (a := 2 * 2^m + u) (b := 6 * 2^m + u)
      (v := (8 * (2:ℤ)^m, 0)) (p := (x,y))
      (by simpa [Prod.mk_add_mk] using ih (by omega) x y hx hxy)
      (by
        rintro ⟨qx,qy⟩ hq
        have hd : qx - x + 2 * |qy| ≤ 2 * |y| + 5 ∧ x - qx ≤ 2 := by
          have h1 : |qy| - |y| ≤ |qy - y| := abs_sub_abs_le_abs_sub qy y
          rw [mem_nbrs'] at hq
          dsimp only at hq
          rcases hq with h | h | h | h | h | h | h | h <;>
            (rw [h.2] at h1; norm_num at h1; omega)
        have lower : 5 * (2:ℤ)^m ≤ qx := by omega
        simp only [Prod.mk_add_mk, add_zero]
        by_cases inside : qx + 2 * |qy| ≤ 8 * (2:ℤ)^m
        · exact ih (by omega) qx qy lower inside
        · rw [upper_iff _ qx qy, upper_iff _ (qx + 8 * (2:ℤ)^m) qy]
          exact read_trace (wall m hm qx |qy| lower (abs_nonneg qy)
            (by omega) (by omega)) (show u < 2^m by omega))
    simpa [Prod.mk_add_mk, Nat.add_assoc] using advance

theorem main : H1 → H2 → OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1.H3 := by
  intro wall entrance m hm x y hx hxy
  have hit := propagate wall entrance m (2^m) hm le_rfl x y hx hxy
  rw [show 2 * 2^m + 2^m = 3 * 2^m by omega, show 6 * 2^m + 2^m = 7 * 2^m by omega] at hit
  exact hit

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1
