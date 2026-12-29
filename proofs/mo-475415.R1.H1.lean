import OMAReductions.R_mo_475415_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The squared difference of the polynomial coefficients has constant
sign on a tail. Unboundedness forces growth. To rule out a tail of
primes, shift an index n by |b(n)| and compare the two recurrences
modulo b(n). -/

open Polynomial

private lemma sign_tail (p : ℤ[X]) :
    ∃ N : ℕ, (∀ n : ℕ, N ≤ n → 0 < p.eval (n : ℤ)) ∨
      (∀ n : ℕ, N ≤ n → p.eval (n : ℤ) ≤ 0) := by
  let q := p.map (Int.castRingHom ℝ)
  have ev (n : ℕ) : q.eval (n : ℝ) = ((p.eval (n : ℤ) : ℤ) : ℝ) := by
    simpa only [Int.coe_castRingHom, Int.cast_natCast, q] using eval_map_apply (p := p) (Int.castRingHom ℝ) (n : ℤ)
  by_cases zero : q = 0
  · refine ⟨0, Or.inr fun n _ => ?_⟩
    have h := ev n
    rw [zero, eval_zero] at h
    exact_mod_cast h.ge
  obtain ⟨r,hr⟩ := (finite_setOfPred_isRoot zero).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt r
  have after (n : ℕ) (hn : N ≤ n) (x : ℝ) (hx : q.IsRoot x) : x < (n : ℝ) :=
    lt_of_le_of_lt (hr hx) (hN.trans_le (by exact_mod_cast hn))
  refine ⟨N, ?_⟩
  rcases le_total 0 q.leadingCoeff with hp|hp
  · left
    intro n hn
    have h := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (after n hn) hp
    rw [ev n] at h
    exact_mod_cast h
  · right
    intro n hn
    have h : 0 < (-q).eval (n : ℝ) := by
      apply zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      · intro x hx
        exact after n hn x (by simpa [IsRoot] using hx)
      · simpa using hp
    rw [eval_neg, ev n] at h
    exact_mod_cast (neg_pos.mp h).le

private lemma eval_mod (p : ℤ[X]) (x y d : ℤ) (h : d ∣ y-x) :
    d ∣ p.eval y - p.eval x := by
  have e := map_dvd (evalRingHom y) (X_sub_C_dvd_sub_C_eval (p := p) (a := x))
  exact h.trans (by simpa using e)

theorem OMA.solution : OMA.R_mo_475415_R1.H1 := by
  intro f a b hb recfn unbounded
  let F (n : ℕ) := (f n).natAbs
  let A (n : ℕ) := (a.eval (n : ℤ)).natAbs
  let B (n : ℕ) := (b.eval (n : ℤ)).natAbs
  have balance (n : ℕ) : A n * F n = B n * F (n+1) := by
    have eq := eq_neg_of_add_eq_zero_left (recfn n)
    simpa only [Int.natAbs_mul, Int.natAbs_neg] using congrArg Int.natAbs eq
  have large (r t : ℕ) : ∃ n ≥ r, t < F n := by
    obtain ⟨u,hu⟩ := ((Set.finite_Iic r).image F).bddAbove
    obtain ⟨n,hn⟩ := unbounded (max u t)
    refine ⟨n, ?_, lt_of_le_of_lt (le_max_right _ _) hn⟩
    by_contra! bad
    have := hu (show F n ∈ F '' Set.Iic r from ⟨n,bad.le,rfl⟩)
    exact hn.not_ge (this.trans (le_max_left _ _))
  obtain ⟨r,hr⟩ := (finite_setOfPred_isRoot hb).bddAbove
  have bpos (n : ℕ) (hn : r.natAbs < n) : 0 < B n := by
    apply Int.natAbs_pos.mpr
    intro h
    have : (n : ℤ) ≤ r := hr (show b.IsRoot (n : ℤ) from h)
    omega
  obtain ⟨N,hN⟩ := sign_tail (a^2 - b^2)
  have grow : ∀ n ≥ N, B n < A n := by
    rcases hN with h|h
    · intro n hn
      apply Int.natAbs_lt_iff_sq_lt.mpr
      simpa only [eval_sub, eval_pow, sub_pos] using h n hn
    · let t := max N (r.natAbs+1)
      have down : AntitoneOn F {n | t ≤ n} := by
        apply antitoneOn_nat_Ici_of_succ_le
        intro n hn
        have ba : A n ≤ B n := by
          by_contra! bad
          have := Int.natAbs_lt_iff_sq_lt.mp bad
          have hle := h n ((le_max_left _ _).trans hn)
          rw [eval_sub, eval_pow, eval_pow] at hle
          exact this.not_ge (sub_nonpos.mp hle)
        apply le_of_mul_le_mul_left _ (bpos n ((le_max_right _ _).trans hn))
        rw [← balance]
        exact Nat.mul_le_mul_right _ ba
      obtain ⟨n,hn,hgt⟩ := large t (F t)
      exact (hgt.not_ge (down (le_refl t) hn hn)).elim
  intro finite
  obtain ⟨T,hT⟩ := Set.Finite.bddAbove finite
  obtain ⟨n,hn,fn⟩ := large (N+T+r.natAbs+1) 1
  have inc (i : ℕ) (hi : n ≤ i) (hfi : 1 < F i) : F i < F (i+1) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (B i))
    rw [← balance]
    exact Nat.mul_lt_mul_of_pos_right (grow i (by omega)) (by omega)
  have pr (i : ℕ) (hi : n ≤ i) (hfi : 1 < F i) : (F i).Prime := by
    by_contra h
    have : i ≤ T := hT (show 1 < (f i).natAbs ∧ ¬(f i).natAbs.Prime from ⟨hfi,h⟩)
    omega
  let m := n + B n
  have bn := bpos n (by omega)
  have mn : n+1 ≤ m := by unfold m; omega
  have next := inc n le_rfl fn
  have fm : F n < F m := by
    exact Nat.le_induction (P := fun i _ => F n < F i) next
      (fun i hi ih => ih.trans (inc i (by omega) (fn.trans ih))) m mn
  have div : B n ∣ A n * F m := by
    have shift : b.eval (n : ℤ) ∣ (m : ℤ) - n := by
      simp [m,B]
    have ha := eval_mod a _ _ _ shift
    have hb' := eval_mod b _ _ _ shift
    have db : b.eval (n : ℤ) ∣ b.eval (m : ℤ) := by
      simpa using dvd_add hb' (dvd_refl (b.eval (n : ℤ)))
    have da : b.eval (n : ℤ) ∣ a.eval (m : ℤ) * f m := by
      rw [eq_neg_of_add_eq_zero_left (recfn m)]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left db _)
    have d := dvd_sub da (dvd_mul_of_dvd_left ha (f m))
    rw [sub_mul, sub_sub_cancel] at d
    simpa only [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr d
  have factor : F n ∣ F m * F (n+1) := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < A n from bn.trans (grow n (by omega)))
    rw [balance, ← mul_assoc]
    exact mul_dvd_mul_right div _
  have pn := pr n le_rfl fn
  rcases pn.dvd_mul.mp factor with d|d
  · exact fm.ne ((Nat.prime_dvd_prime_iff_eq pn (pr m (by omega) (fn.trans fm))).mp d)
  · exact next.ne ((Nat.prime_dvd_prime_iff_eq pn (pr _ (by omega) (fn.trans next))).mp d)
