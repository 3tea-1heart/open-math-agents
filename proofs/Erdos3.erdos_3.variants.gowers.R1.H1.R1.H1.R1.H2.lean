import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Erdos3.erdos_3.variants.gowers.R1.H1.R1.H1.R1.H2 (abstract L^2 energy increment).

`condExp S f key` averages `f` over the fibres of `key` in `S`. It is orthogonal to every
key-measurable function, which gives mass conservation on level sets and, for a refinement of the
key, the Pythagorean energy increment. If no conditional expectation were good, the energy would
exceed `n * η ^ 2 * |S|` for every `n`, contradicting the bound `|S|`.
-/

section

open Finset
open scoped Classical

private noncomputable def condExp {α : Type} (S : Finset ℕ) (f : ℕ → ℝ) (key : ℕ → α) (x : ℕ) : ℝ :=
  if x ∈ S then expect {y ∈ S | key y = key x} f else 0

private lemma sum_condExp_mul {α : Type} (S : Finset ℕ) (f h : ℕ → ℝ) (key : ℕ → α)
    (hh : ∀ x ∈ S, ∀ y ∈ S, key x = key y → h x = h y) :
    ∑ x ∈ S, condExp S f key x * h x = ∑ x ∈ S, f x * h x := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  refine sum_cancels_of_partition_cancels (Setoid.ker key) fun x hx => ?_
  have : ∀ y ∈ {y ∈ S | key y = key x}, condExp S f key y * h y - f y * h y =
      (expect {y ∈ S | key y = key x} f - f y) * h x := fun y hy => by
    obtain ⟨hy, e⟩ := mem_filter.1 hy
    simp [condExp, hy, e, hh y hy x hx e, sub_mul]
  show ∑ y ∈ {y ∈ S | key y = key x}, (condExp S f key y * h y - f y * h y) = 0
  rw [sum_congr rfl this, ← sum_mul, sum_sub_distrib, sum_const, card_smul_expect, sub_self, zero_mul]

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1.H2 :=
  by
  intro S f part val η Good hS hf hη hval_bd hval_const hstep
  have hSpos : (0 : ℝ) < #S := mod_cast hS.card_pos
  have bd : ∀ {α : Type} (key : ℕ → α) x, 0 ≤ condExp S f key x ∧ condExp S f key x ≤ 1 := by
    intro α key x
    unfold condExp
    split_ifs with hx
    · exact ⟨expect_nonneg fun y hy => (hf y (mem_filter.1 hy).1).1,
        expect_le ⟨x, by simpa⟩ fun y hy => (hf y (mem_filter.1 hy).1).2⟩
    · simp
  have en : ∀ {α : Type} (key : ℕ → α), ∑ x ∈ S, condExp S f key x ^ 2 ≤ #S := fun key => by
    simpa using sum_le_card_nsmul S _ 1 fun x _ => pow_le_one₀ (n := 2) (bd key x).1 (bd key x).2
  by_contra hno
  have inc : ∀ n : ℕ, ∃ es : Fin n → ℕ,
      n * η ^ 2 * #S ≤ ∑ x ∈ S, condExp S f (fun x j => part (es j) x) x ^ 2 := fun n => by
    induction n with
    | zero => exact ⟨Fin.elim0, by simp [sum_nonneg, sq_nonneg]⟩
    | succ n ih =>
      obtain ⟨es, hE⟩ := ih
      set key := fun x j => part (es j) x
      set g := condExp S f key with hg
      have hm : ∀ x ∈ S, ∀ y ∈ S, key x = key y → g x = g y := fun x hx y hy e => by
        rw [hg]; unfold condExp; rw [if_pos hx, if_pos hy, e]
      have h0 : ∀ x ∉ S, g x = 0 := fun x hx => if_neg hx
      have mass : ∀ V : Set ℝ, ∑ x ∈ S.filter (fun x => g x ∈ V), f x =
          ∑ x ∈ S.filter (fun x => g x ∈ V), g x := fun V => by
        simpa [sum_filter] using (sum_condExp_mul S f (fun x => if g x ∈ V then 1 else 0) key
          fun x hx y hy e => by simp only [hm x hx y hy e]).symm
      obtain hgood | ⟨e, hcorr⟩ := hstep g (bd key) h0 mass
      · exact (hno ⟨n, es, g, le_of_mul_le_mul_right (by simpa using hE.trans (en key)) hSpos,
          bd key, h0, mass, fun x hx y hy h => hm x hx y hy (funext h), hgood⟩).elim
      · refine ⟨Fin.cons e es, ?_⟩
        set key' := fun x j => part ((Fin.cons e es : Fin (n + 1) → ℕ) j) x with hk
        have h1 := sum_condExp_mul S f (val e) key' fun x hx y hy h =>
          hval_const e x hx y hy (by simpa [hk] using congrFun h 0)
        have h2 := sum_condExp_mul S f g key' fun x hx y hy h =>
          hm x hx y hy (funext fun j => by simpa [hk] using congrFun h j.succ)
        have h3 : ∑ x ∈ S, g x ^ 2 = ∑ x ∈ S, f x * g x := by
          simpa only [sq] using sum_condExp_mul S f g key hm
        have h4 : ∑ x ∈ S, (condExp S f key' x - g x) ^ 2 =
            ∑ x ∈ S, condExp S f key' x ^ 2 - ∑ x ∈ S, g x ^ 2 := by
          simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, h2, ← h3]
          ring
        have h5 : ∑ x ∈ S, val e x ^ 2 ≤ #S := by
          simpa using sum_le_card_nsmul S _ 1 fun x hx =>
            (sq_le_one_iff_abs_le_one _).2 (hval_bd e x hx)
        have h6 := sum_mul_sq_le_sq_mul_sq S (fun x => condExp S f key' x - g x) (val e)
        simp only [sub_mul, sum_sub_distrib] at h6 hcorr
        rw [h1, h4] at h6
        have h7 := pow_le_pow_left₀ (by positivity) hcorr 2
        rw [sq_abs] at h7
        have := (h7.trans h6).trans (mul_le_mul_of_nonneg_left h5
          (h4 ▸ sum_nonneg fun _ _ => sq_nonneg _))
        have : η ^ 2 * #S ≤ ∑ x ∈ S, condExp S f key' x ^ 2 - ∑ x ∈ S, g x ^ 2 :=
          le_of_mul_le_mul_right (by linear_combination this) hSpos
        push_cast
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / η ^ 2)
  obtain ⟨es, hE⟩ := inc n
  rw [div_lt_iff₀ (by positivity)] at hn
  exact (lt_mul_of_one_lt_left hSpos hn).not_ge (hE.trans (en _))

end
