import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1

-- Step g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1
-- Credit: @damred

namespace OMA.GridWidth

-- Enumerate unordered positive factor pairs, then allow either common sign.
def sums (d : ℤ) : List ℤ :=
  let pos := ((List.range 26).filter fun a =>
    0 < a && d.toNat % a == 0 && a ≤ d.toNat / a && d.toNat / a ≤ 25).map
      fun a => ((a + d.toNat / a : ℕ) : ℤ)
  pos ++ pos.map (fun x => -x)

def window (d m : ℤ) : List ℤ :=
  (sums d).filter fun n => m ≤ n && n ≤ m + 25

def test (i j : ℕ) : Bool :=
  let x : ℤ := i - (25 : ℤ)
  let y : ℤ := j - (25 : ℤ)
  let d := x * y
  d ≤ 0 || ((sums d).contains (x+y) && (window d (x+y)).length ≤ 5)

set_option maxHeartbeats 8000000 in
theorem checked : (List.range 51).all (fun i => (List.range 51).all (test i)) = true := by
  decide +kernel

theorem bounds (x y : ℤ) (hx : -25 ≤ x ∧ x ≤ 25) (hy : -25 ≤ y ∧ y ≤ 25)
    (hp : 0 < x*y) :
    x+y ∈ sums (x*y) ∧ (window (x*y) (x+y)).length ≤ 5 := by
  have hi := List.all_eq_true.mp checked (x+25).toNat (List.mem_range.mpr (by omega))
  have hj := List.all_eq_true.mp hi (y+25).toNat (List.mem_range.mpr (by omega))
  unfold test at hj
  have ex : ((x+25).toNat : ℤ) - 25 = x := by omega
  have ey : ((y+25).toNat : ℤ) - 25 = y := by omega
  simp only [ex, ey, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hj
  exact hj.resolve_left (by omega)

-- Eliminate L. The factors are i-k and i-j, so each lies in [-25,25].
theorem project (L D : ℚ) (hp : 0 < D) (i j k : Fin 26)
    (hs : (j.val-L)+(k.val-L)=(i.val:ℚ)-L) (hd : (j.val-L)*(k.val-L)=D) :
    ∃ s : ℤ, (s : ℚ) = i.val-L ∧ s ∈ sums D.num ∧ (window D.num s).length ≤ 5 := by
  let x : ℤ := (i.val:ℤ) - k.val
  let y : ℤ := (i.val:ℤ) - j.val
  have hx : (x:ℚ) = j.val-L := by
    unfold x
    rw [Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_natCast,
      ← sub_sub_sub_cancel_right (i.val:ℚ) k.val L, ← hs, add_sub_cancel_right]
  have hy : (y:ℚ) = k.val-L := by
    unfold y
    rw [Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_natCast,
      ← sub_sub_sub_cancel_right (i.val:ℚ) j.val L, ← hs, add_sub_cancel_left]
  have he : ((x*y:ℤ):ℚ) = D := by rw [Rat.intCast_mul, hx, hy, hd]
  have hpos : 0 < x*y := Rat.intCast_lt_intCast.mp (by rw [Rat.intCast_zero, he]; exact hp)
  refine ⟨x+y, by rw [Rat.intCast_add, hx, hy, hs], ?_⟩
  rw [← he, Rat.num_intCast]
  exact bounds x y (by unfold x; omega) (by unfold y; omega) hpos

end OMA.GridWidth

open OMA.GridWidth in
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro C hc L D hp h
  have hn : C.Nonempty := Finset.card_pos.mp (by omega)
  let t₀ := C.min' hn
  have ht₀ : t₀ ∈ C := C.min'_mem hn
  obtain ⟨i₀, j₀, k₀, he₀, hs₀, hd₀⟩ := h t₀ ht₀
  rw [he₀] at hs₀
  obtain ⟨m, hm, _, hlen⟩ := project L D hp i₀ j₀ k₀ hs₀ hd₀
  -- Every projection is in the width-25 window starting at the least one.
  have sub : C ⊆ (window D.num m).toFinset.image (fun z : ℤ => (z:ℚ) + L) := by
    intro t ht
    have hle : t₀ ≤ t := Finset.min'_le C t ht
    obtain ⟨i, j, k, rfl, hs, hd⟩ := h t ht
    obtain ⟨s, he, hmem, _⟩ := project L D hp i j k hs hd
    refine Finset.mem_image.mpr ⟨s, List.mem_toFinset.mpr ?_, by rw [he, sub_add_cancel]⟩
    rw [he₀] at hle
    have hi := Rat.natCast_le_natCast.mp hle
    have diff : s - m = (i.val:ℤ) - i₀.val := by
      apply Rat.intCast_inj.mp
      rw [Rat.intCast_sub, he, hm, sub_sub_sub_cancel_right, Rat.intCast_sub,
        Rat.intCast_natCast, Rat.intCast_natCast]
    refine List.mem_filter.mpr ⟨hmem, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hsmall : C.card ≤ 5 :=
    (Finset.card_le_card sub).trans
      (Finset.card_image_le.trans ((List.toFinset_card_le _).trans hlen))
  omega
