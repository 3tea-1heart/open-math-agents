import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3
-- Credit: @czm111111

-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383836
-- The local update and the sector bridge are adapted from @nnkostov.
-- The final-segment argument is adapted from my horizontal calculation in #386346.

/-!
Let s = 2^m. A knight can change x+y by at most three, so the first
three sum levels suffice as inputs, together with one exterior strip
and its reflection. Retain only those indices at which the speed and
parity constraints permit a birth. The occupied indices in that sample
form a final segment, recoverable from one integer per boundary site.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1

open Finset OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1 (gen_sw gen_mono off_lines mem_nbrs')
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1 (speed birth_parity)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1 (step_agree)

/-- A single outer strip. These sites only supply inputs up to the penultimate step. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ x y : ℤ, 7 * (2:ℤ)^m ≤ x + y →
    x + y ≤ 9 * (2:ℤ)^m - 3 → 6 * (2:ℤ)^m + 10 < 2*x - y → 2*x - y ≤ 6 * (2:ℤ)^m + 15 →
    let I := (range (2^m)).filter (fun j : ℕ => x+y ≤ 6*(2:ℤ)^m + 3*(j:ℤ) ∧ (x+y-(j:ℤ)) % 2 = 0)
    (I.filter (fun j => (x,y) ∈ gen (2 * 2^m + j))).card =
      (I.filter (fun j => (x + 6 * (2:ℤ)^m,y + 6 * (2:ℤ)^m) ∈ gen (6 * 2^m + j))).card

/-- Sampled occupation counts on the right half of the three entrance levels. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ x y : ℤ, 7 * (2:ℤ)^m ≤ x + y →
    x + y ≤ 7 * (2:ℤ)^m + 2 → y < x → 2*x - y ≤ 6 * (2:ℤ)^m + 10 →
    let I := (range (2^m+1)).filter (fun j : ℕ => x+y ≤ 6*(2:ℤ)^m + 3*(j:ℤ) ∧ (x+y-(j:ℤ)) % 2 = 0)
    (I.filter (fun j => (x,y) ∈ gen (2 * 2^m + j))).card =
      (I.filter (fun j => (x + 6 * (2:ℤ)^m,y + 6 * (2:ℤ)^m) ∈ gen (6 * 2^m + j))).card

/-- The exterior counts already follow from the single-tip comparison in the
parent reduction. Adapt its diag_bridge_right to the preceding time interval. -/
lemma wall_of_sector (copy : OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1) : H1 := by
  intro m hm x y hsum _ hlo hhi
  dsimp only
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro u hu
  have hu := mem_range.mp (mem_filter.mp hu).1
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
  have a2 := gen_sw u (x - 4 * (2:ℤ)^m) (y - 2 * (2:ℤ)^m)
  have a3 := copy (m+1) u hm1 (by omega) (y - 2 * (2:ℤ)^m) (x - 4 * (2:ℤ)^m)
    (by omega) (by omega) (Or.inl (by omega))
  have a4 := gen_sw (2 * 2^m + u) (y + 2 * (2:ℤ)^m) (x - 2 * (2:ℤ)^m)
  have a5 := copy (m+2) (2 * 2^m + u) hm2 (by omega) (x - 2 * (2:ℤ)^m) (y + 2 * (2:ℤ)^m)
    (by omega) (by omega) (Or.inl (by omega))
  rw [show (x - 4 * (2:ℤ)^m + 2 * (2:ℤ)^(m+1), y - 2 * (2:ℤ)^m + (2:ℤ)^(m+1)) = (x, y) by
        apply Prod.ext <;> simp only [hp1] <;> ring,
      show 2^(m+1) + u = 2 * 2^m + u by omega] at a1
  rw [show (y - 2 * (2:ℤ)^m + 2 * (2:ℤ)^(m+1), x - 4 * (2:ℤ)^m + (2:ℤ)^(m+1)) =
        (y + 2 * (2:ℤ)^m, x - 2 * (2:ℤ)^m) by apply Prod.ext <;> simp only [hp1] <;> ring,
      show 2^(m+1) + u = 2 * 2^m + u by omega] at a3
  rw [show (x - 2 * (2:ℤ)^m + 2 * (2:ℤ)^(m+2), y + 2 * (2:ℤ)^m + (2:ℤ)^(m+2)) =
        (x + 6 * (2:ℤ)^m, y + 6 * (2:ℤ)^m) by apply Prod.ext <;> simp only [hp2] <;> ring,
      show 2^(m+2) + (2 * 2^m + u) = 6 * 2^m + u by omega] at a5
  exact a1.symm.trans (a2.symm.trans (a3.trans (a4.symm.trans a5)))

/-- A cell, once alive, remains alive. -/
private lemma persists {a b : ℕ} (h : a ≤ b) : gen a ⊆ gen b := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans ih (gen_mono _)

/-- The occupied indices form a final segment. If a witness were missing from
the second trace, that trace would be a proper subset of the first one. -/
private lemma trace_imp {I : Finset ℕ} {a b i : ℕ} {p q : ℤ × ℤ}
    (same : (I.filter (fun j => p ∈ gen (a+j))).card =
      (I.filter (fun j => q ∈ gen (b+j))).card)
    (hi : i ∈ I) (hp : p ∈ gen (a+i)) : q ∈ gen (b+i) := by
  by_contra miss
  have sub : I.filter (fun j => q ∈ gen (b+j)) ⊆
      I.filter (fun j => p ∈ gen (a+j)) := by
    intro j hj
    obtain ⟨hj, hq⟩ := mem_filter.mp hj
    have lt : i < j := lt_of_not_ge fun h => miss (persists (Nat.add_le_add_left h b) hq)
    exact mem_filter.mpr ⟨hj, persists (Nat.add_le_add_left lt.le a) hp⟩
  have eq := eq_of_subset_of_card_le sub same.le
  have mem : i ∈ I.filter (fun j => p ∈ gen (a+j)) :=
    mem_filter.mpr ⟨hi, hp⟩
  rw [← eq] at mem
  exact miss (mem_filter.mp mem).2

private lemma read_trace {I : Finset ℕ} {a b i : ℕ} {p q : ℤ × ℤ}
    (same : (I.filter (fun j => p ∈ gen (a+j))).card =
      (I.filter (fun j => q ∈ gen (b+j))).card)
    (hi : i ∈ I) : p ∈ gen (a+i) ↔ q ∈ gen (b+i) :=
  ⟨trace_imp same hi, trace_imp same.symm hi⟩

private lemma no_change (t : ℕ) (p : ℤ × ℤ)
    (h : ¬ (p.1 + p.2 ≤ 3 * ((t:ℤ)+1) ∧ (p.1 + p.2 - ((t:ℤ)+1)) % 2 = 0)) :
    p ∈ gen (t+1) ↔ p ∈ gen t := by
  refine ⟨fun hp => ?_, fun hp => gen_mono t hp⟩
  by_contra old
  apply h
  refine ⟨?_, birth_parity t p (mem_sdiff.mpr ⟨hp, old⟩)⟩
  simpa using (speed _ _ hp).2.1

private lemma initially_dark {s : ℕ} {x y : ℤ} (hs : 0 < s) (hxy : 7*(s:ℤ) ≤ x+y) :
    (x,y) ∈ gen (2*s) ↔ (x + 6*(s:ℤ), y + 6*(s:ℤ)) ∈ gen (6*s) := by
  constructor <;> intro hp <;> have h := (speed _ _ hp).2.1 <;>
    dsimp only at h <;> push_cast at h <;> omega

/-- Indices omitted from the sample cannot be the first occupied index
in either configuration. -/
private lemma recover {s n u : ℕ} {x y : ℤ} (hs : 0 < s)
    (hxy : 7*(s:ℤ) ≤ x+y) (hu : u < n)
    (same : let I := (range n).filter (fun j : ℕ => x+y ≤ 6*(s:ℤ) + 3*(j:ℤ) ∧ (x+y-(j:ℤ)) % 2 = 0)
            (I.filter (fun j => (x,y) ∈ gen (2*s + j))).card =
              (I.filter (fun j => (x + 6*(s:ℤ),y + 6*(s:ℤ)) ∈ gen (6*s + j))).card) :
    (x,y) ∈ gen (2*s + u) ↔ (x + 6*(s:ℤ), y + 6*(s:ℤ)) ∈ gen (6*s + u) := by
  induction u with
  | zero => exact initially_dark hs hxy
  | succ u ih =>
    by_cases ok : x+y ≤ 6*(s:ℤ) + 3*((u+1:ℕ):ℤ) ∧ (x+y-((u+1:ℕ):ℤ)) % 2 = 0
    · exact read_trace same (mem_filter.mpr ⟨mem_range.mpr hu, ok⟩)
    · rw [← Nat.add_assoc, ← Nat.add_assoc (6*s)]
      rw [no_change (2*s+u) (x,y) (by dsimp only; push_cast at *; omega),
          no_change (6*s+u) (x + 6*(s:ℤ), y + 6*(s:ℤ))
            (by dsimp only; push_cast at *; omega)]
      exact ih (by omega)

private lemma diagonal_dark (t : ℕ) (x : ℤ) (hx : 0 < x) : (x,x) ∉ gen t := by
  induction t with
  | zero => simp [gen, hx.ne']
  | succ t ih =>
    intro h
    exact (off_lines (mem_sdiff.mpr ⟨h, ih⟩)).2.2 rfl

private lemma exterior (wall : H1) (m u : ℕ) (hm : 4 ≤ m) (hu : u < 2^m)
    (x y : ℤ) (hsum : 7 * (2:ℤ)^m ≤ x + y)
    (hlo : 6 * (2:ℤ)^m + 10 < 2*x - y) (hhi : 2*x - y ≤ 6 * (2:ℤ)^m + 15) :
    (x, y) ∈ gen (2 * 2^m + u) ↔ (x + 6 * (2:ℤ)^m, y + 6 * (2:ℤ)^m) ∈ gen (6 * 2^m + u) := by
  by_cases active : x + y ≤ 9 * (2:ℤ)^m - 3
  · have h := @recover (2^m) (2^m) u x y (by positivity)
    push_cast at h
    exact h hsum hu (wall m hm x y hsum active hlo hhi)
  · have hu' : (u:ℤ) < (2:ℤ)^m := by exact_mod_cast hu
    constructor <;> intro hp <;> have h := (speed _ _ hp).2.1 <;>
      dsimp only at h <;> push_cast at h <;> omega

private lemma right_entry (entry : H2) (m u : ℕ) (hm : 4 ≤ m) (hu : u ≤ 2^m)
    (x y : ℤ) (hsum : 7 * (2:ℤ)^m ≤ x + y) (high : x+y ≤ 7 * (2:ℤ)^m + 2)
    (right : y < x) (hw : 2*x - y ≤ 6 * (2:ℤ)^m + 10) :
    (x, y) ∈ gen (2 * 2^m + u) ↔ (x + 6 * (2:ℤ)^m, y + 6 * (2:ℤ)^m) ∈ gen (6 * 2^m + u) := by
  have h := @recover (2^m) (2^m+1) u x y (by positivity)
  push_cast at h
  exact h hsum (Nat.lt_succ_of_le hu) (entry m hm x y hsum high right hw)

private lemma propagate (wall : H1) (entry : H2) (m u : ℕ) (hm : 4 ≤ m) (hu : u ≤ 2^m)
    (x y : ℤ) (hsum : 7 * (2:ℤ)^m ≤ x + y)
    (hw1 : 2*x - y ≤ 6 * (2:ℤ)^m + 10) (hw2 : 2*y - x ≤ 6 * (2:ℤ)^m + 10) :
    (x, y) ∈ gen (2 * 2^m + u) ↔ (x + 6 * (2:ℤ)^m, y + 6 * (2:ℤ)^m) ∈ gen (6 * 2^m + u) := by
  induction u generalizing x y with
  | zero =>
    have h := @initially_dark (2^m) x y (by positivity)
    push_cast at h
    exact h hsum
  | succ u ih =>
    by_cases start : x+y ≤ 7 * (2:ℤ)^m + 2
    · rcases lt_trichotomy y x with right | eq | left
      · exact right_entry entry m (u+1) hm hu x y hsum start right hw1
      · subst y
        have pos : 0 < (2:ℤ)^m := by positivity
        exact iff_of_false (diagonal_dark _ _ (by omega)) (diagonal_dark _ _ (by omega))
      · have h := right_entry entry m (u+1) hm hu y x (by omega) (by omega) left hw2
        rw [gen_sw _ x y, gen_sw _ (x + 6*(2:ℤ)^m) (y + 6*(2:ℤ)^m)] at h
        exact h
    have hstep := step_agree (a := 2 * 2^m + u) (b := 6 * 2^m + u)
      (v := (6 * (2:ℤ)^m, 6 * (2:ℤ)^m)) (p := (x, y))
      (by simpa [Prod.mk_add_mk] using ih (by omega) x y (by omega) hw1 hw2)
      (by
        rintro ⟨qx, qy⟩ hq
        have hd : x + y - 3 ≤ qx + qy ∧ 2*qx - qy ≤ 2*x - y + 5 ∧ 2*qy - qx ≤ 2*y - x + 5 := by
          rw [mem_nbrs'] at hq
          dsimp only at hq
          rcases hq with h | h | h | h | h | h | h | h <;> omega
        by_cases h1 : 6 * (2:ℤ)^m + 10 < 2*qx - qy
        · simpa [Prod.mk_add_mk] using exterior wall m u hm (by omega) qx qy
            (by omega) (by omega) (by omega)
        · by_cases h2 : 6 * (2:ℤ)^m + 10 < 2*qy - qx
          · have hsw := exterior wall m u hm (by omega) qy qx
              (by omega) (by omega) (by omega)
            rw [gen_sw (2 * 2^m + u) qx qy,
                gen_sw (6 * 2^m + u) (qx + 6 * (2:ℤ)^m) (qy + 6 * (2:ℤ)^m)] at hsw
            simpa [Prod.mk_add_mk] using hsw
          · simpa [Prod.mk_add_mk] using ih (by omega) qx qy (by omega) (by omega) (by omega))
    simpa [Prod.mk_add_mk, Nat.add_assoc] using hstep

theorem main : H1 → H2 → OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro wall entry m hm x y hsum hw1 hw2
  have hit := propagate wall entry m (2^m) hm le_rfl x y hsum hw1 hw2
  rw [show 2 * 2^m + 2^m = 3 * 2^m by omega, show 6 * 2^m + 2^m = 7 * 2^m by omega] at hit
  exact hit

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
