import OMAStatements.S_oeis_a360070
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.GCDMonoid.Nat
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
open OMA.S_oeis_a360070 Multiset

-- Clearing denominators forces both the number of parts and the
-- number of distinct sizes to be n. Erasing one part shows it is 1.
theorem OMA.solution : type_of% @OMA.S_oeis_a360070.main := by
  rintro n hn ⟨p,h⟩ sq
  have le (s : Multiset ℕ) (hs : s ≤ p.parts) : s.card ≤ s.sum := by
    simpa using card_nsmul_le_sum (s:=s) (a:=1) (fun _ hx => p.parts_pos (mem_of_le hs hx))
  have hk : 0 < p.parts.card := card_pos.mpr fun e => by
    have := p.parts_sum
    rw [e,sum_zero] at this
    omega
  obtain ⟨x,hx⟩ := card_pos_iff_exists_mem.mp hk
  have hd := Finset.card_pos.mpr (show p.parts.toFinset.Nonempty from ⟨x,mem_toFinset.mpr hx⟩)
  rw [SameMeans,toFinset_sum_count_eq,p.parts_sum,
    div_eq_div_iff (Nat.cast_ne_zero.mpr hk.ne') (Nat.cast_ne_zero.mpr hd.ne')] at h
  have e : n*p.parts.toFinset.card=p.parts.card*p.parts.card := by exact_mod_cast h
  have d := (sq.dvd_pow_iff_dvd two_ne_zero).mp (show n ∣ p.parts.card^2 from ⟨_,(pow_two _).trans e.symm⟩)
  have k := le_antisymm ((le _ le_rfl).trans_eq p.parts_sum) (Nat.le_of_dvd hk d)
  rw [k] at e
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0<n) e
  have one (a : ℕ) (ha : a ∈ p.parts.toFinset) : a=1 := by
    have u := mem_toFinset.mp ha
    have v := le (p.parts.erase a) (erase_le _ _)
    have y := congrArg Multiset.sum (cons_erase u)
    rw [sum_cons,p.parts_sum] at y
    rw [card_erase_of_mem u,Nat.pred_eq_sub_one,k] at v
    have := p.parts_pos u
    omega
  have : p.parts.toFinset.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => (one a ha).trans (one b hb).symm
  omega
