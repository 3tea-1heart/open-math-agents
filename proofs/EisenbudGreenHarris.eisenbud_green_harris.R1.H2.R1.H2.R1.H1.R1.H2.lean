import OMAReductions.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1_H2_R1_H1_R1

-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/393705
/-
Swap the first place where v wins the lexicographic comparison with
the pure power's place. Fresh variables are strictly to the right
of that first place. In particular, the swap has only one exceptional
case, where freshness also rules out support beyond the pure power.
-/

namespace FreshSwap
open Finsupp
variable {n : ℕ}

private theorem degree_lt {x y : Fin n →₀ ℕ} {s : Fin n}
    (hall : ∀ i, x i ≤ y i) (h : x s < y s) : x.degree < y.degree := by
  rw [degree_eq_sum, degree_eq_sum]
  exact Finset.sum_lt_sum (fun i _ => hall i) ⟨s, Finset.mem_univ _, h⟩

private theorem lex_pivot {v u : Fin n →₀ ℕ} (h : toLex v < toLex u) :
    ∃ i, (∀ j, j < i → v j = u j) ∧ v i < u i := h

private theorem slide {i j : Fin n} (v : Fin n →₀ ℕ) (h : i < j) (p : 0 < v j) :
    ∃ u : Fin n →₀ ℕ, toLex v < toLex u ∧ v + single i 1 = u + single j 1 := by
  refine ⟨v + single i 1 - single j 1, ?_, ?_⟩
  · change ∃ k, (∀ m, m < k → v m = (v + single i 1 - single j 1 : Fin n →₀ ℕ) m) ∧
       v k < (v + single i 1 - single j 1 : Fin n →₀ ℕ) k
    refine ⟨i, fun m hm => ?_, ?_⟩
    · rw [tsub_apply, Finsupp.add_apply, single_eq_of_ne hm.ne, single_eq_of_ne (hm.trans h).ne]
      simp
    · rw [tsub_apply, Finsupp.add_apply, single_eq_same, single_eq_of_ne h.ne]
      simp
  · symm
    apply tsub_add_cancel_of_le
    exact single_le_iff.mpr (by rw [Finsupp.add_apply]; exact (show 1 ≤ v j from p).trans (Nat.le_add_right _ _))

private theorem noEarlier {s t i j : Fin n} {e : ℕ} {v u : Fin n →₀ ℕ}
    (hv : v.degree = e) (st : s < t) (vs : 0 < v s)
    (is : s ≤ i) (hit : s = i → ∀ r, t < r → v r = 0)
    (lex : toLex v < toLex u) (eq : single t e + single i 1 = u + single j 1) : False := by
  have upper (k : Fin n) (hk : k ≠ t) : u k ≤ if i = k then 1 else 0 := by
    have w := DFunLike.congr_fun eq k
    rw [Finsupp.add_apply, single_eq_of_ne hk, zero_add, Finsupp.add_apply, single_apply] at w
    rw [w]; exact Nat.le_add_right _ _
  obtain ⟨k, same, lt⟩ := lex_pivot lex
  have kt : k = t := by
    by_contra h
    have le := upper k h
    by_cases ei : i = k
    · subst k
      rw [if_pos rfl] at le
      rcases is.eq_or_lt with e' | small
      · subst i; omega
      · have z := upper s st.ne
        rw [if_neg small.ne'] at z
        exact (not_lt.mpr z) ((same s small) ▸ vs)
    · rw [if_neg ei] at le
      exact (not_lt.mpr (le.trans (Nat.zero_le _))) lt
  subst k
  have si : s = i := by
    by_contra ne
    have z := upper s st.ne
    rw [if_neg (Ne.symm ne)] at z
    exact (not_lt.mpr z) ((same s st) ▸ vs)
  have hu := congrArg (fun x : Fin n →₀ ℕ => x.degree) eq
  simp only [map_add, degree_single] at hu
  have dl : v.degree < u.degree := by
    apply degree_lt _ lt
    intro r
    rcases lt_trichotomy r t with x|x|x
    · exact (same r x).le
    · subst r; exact lt.le
    · rw [hit si r x]; exact Nat.zero_le _
  omega

end FreshSwap

open FreshSwap Finsupp

theorem OMA.solution : OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n c hc d _ dmin e _ t dt small v hv win cut base fresh
  let T : Fin n := Fin.castLE hc t
  change toLex (single T e) < toLex v at win
  obtain ⟨s, start, pos⟩ := lex_pivot win
  have st : s < T := by
    by_contra ns
    have le : ∀ j, single T e j ≤ v j := by
      intro j
      by_cases eq : j = T
      · subst j
        rcases lt_or_eq_of_le (le_of_not_gt ns) with h|h
        · exact (start T h).le
        · subst s; exact pos.le
      · rw [single_eq_of_ne eq]; exact Nat.zero_le _
    have deg := degree_lt le pos
    rw [degree_single, hv] at deg
    exact lt_irrefl _ deg
  rw [single_eq_of_ne st.ne] at pos
  have vs : v s < e := by
    let p : Fin c := ⟨s.val, lt_trans (show s.val < t.val from st) t.isLt⟩
    exact lt_of_lt_of_le (cut p) (small p (show p.val < t.val from st))
  refine Set.ncard_le_ncard_of_injOn (Equiv.swap s T) ?_ (Equiv.swap s T).injective.injOn
  intro i hi
  have cap (j : Fin n) (h : i < j) : v j = 0 := by
    by_contra ne
    apply hi
    obtain ⟨u, lex, eq⟩ := slide v h (Nat.pos_of_ne_zero ne)
    exact ⟨by rw [map_add, hv, degree_single], Or.inr ⟨u, j, lex, eq⟩⟩
  have si : s < i := by
    by_contra nsi
    have eq : v = single s (v s) := by
      ext j
      rcases lt_trichotomy j s with lt|eq|gt
      · rw [← start j lt, single_eq_of_ne (lt.trans st).ne, single_eq_of_ne lt.ne]
      · subst j; rw [single_eq_same]
      · rw [single_eq_of_ne gt.ne']; exact cap j (lt_of_le_of_lt (le_of_not_gt nsi) gt)
    have q := congrArg (fun l : Fin n →₀ ℕ => l.degree) eq
    rw [degree_single, hv] at q
    exact vs.ne q.symm
  let I := Equiv.swap s T i
  have props : I ≠ T ∧ s ≤ I ∧ (s = I → ∀ r, T < r → v r = 0) := by
    by_cases h : i = T
    · subst i
      simp only [I, Equiv.swap_apply_right]
      exact ⟨st.ne, le_rfl, fun _ => cap⟩
    · have hiI : I = i := Equiv.swap_apply_of_ne_of_ne si.ne' h
      rw [hiI]
      exact ⟨h, si.le, fun z => (si.ne z).elim⟩
  change single T e + single I 1 ∉ base
  rintro ⟨_, (⟨j, hj⟩ | ⟨u, j, u0, u1⟩)⟩
  · change d j ≤ (single T e + single I 1 : Fin n →₀ ℕ) (Fin.castLE hc j) at hj
    rw [Finsupp.add_apply] at hj
    by_cases jt : j = t
    · subst j
      change d t ≤ (single T e) T + (single I (1 : ℕ)) T at hj
      rw [dt, single_eq_same, single_eq_of_ne props.1.symm] at hj
      omega
    · have jne : Fin.castLE hc j ≠ T := fun h => jt (Fin.ext (congrArg (fun z : Fin n => z.val) h))
      rw [single_eq_of_ne jne, single_apply] at hj
      have q := dmin j
      split at hj <;> omega
  · exact noEarlier hv st pos props.2.1 props.2.2 u0 u1
