import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

open Real renaming eulerMascheroniConstant → γ
open _root_.Nat renaming Prime → Pr
open _root_.Nat renaming Coprime → O
open _root_.Nat renaming primeCounting → pc
open _root_.Nat renaming totient → φ
open Filter Finset Real
open scoped Classical BigOperators Topology Interval

private theorem factor_lower :
    (1:ℝ)/2≤∏' p:ℕ,if Pr p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1 := by
  classical
  let f(p:ℕ):ℝ:=if Pr p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1
  let F(s:Finset ℕ):ℝ:=∏p∈s,f p
  have hb(p:ℕ):0≤f p ∧ f p≤1 := by
    dsimp only [f]
    split_ifs with h
    · have hh:(2:ℝ)<p := by exact_mod_cast h.2
      have hd:0<(p:ℝ)-1 := by linarith
      have hone : 1≤((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
      exact ⟨sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hd)).mpr hone),
        sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))⟩
    · norm_num
  have hm:Antitone F := fun _ _ h=>prod_le_prod_of_subset_of_le_one h
    (fun p _=>(hb p).1) (fun p _ _=>(hb p).2)
  have hbd:BddBelow (Set.range F) := by
    refine ⟨0,?_⟩
    rintro _ ⟨s,rfl⟩
    exact prod_nonneg fun p _ => (hb p).1
  have hprod:HasProd f (⨅ s,F s) := tendsto_atTop_ciInf hm hbd
  change (1:ℝ)/2≤∏' p,f p
  rw [hprod.tprod_eq]
  have hN(n:ℕ) : ((n:ℝ)+2)/(2*((n:ℝ)+1))≤F (range (n+3)) := by
    induction n with
    | zero => norm_num [F,f,prod_range_succ]
    | succ n ih =>
      have hn:(0:ℝ)≤n := Nat.cast_nonneg _
      have hpos:0<(n:ℝ)+2 := by linarith
      have hfac : 1-1/((n:ℝ)+2)^2≤f (n+3) := by
        dsimp only [f]
        split_ifs
        · push_cast
          rw [show (n:ℝ)+3-1=n+2 by ring]
        · exact sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))
      have hnon : 0≤1-1/((n:ℝ)+2)^2 := sub_nonneg.mpr
        ((div_le_one (sq_pos_of_pos hpos)).mpr (by nlinarith [sq_nonneg (n:ℝ)]))
      have hF:0≤F (range (n+3)):=prod_nonneg fun p _=>(hb p).1
      change _≤∏ p∈range ((n+3)+1),f p
      rw [prod_range_succ]
      refine (le_of_eq ?_).trans (mul_le_mul ih hfac hnon hF)
      push_cast
      field_simp [show (n:ℝ)+1≠0 by positivity,show (n:ℝ)+2≠0 by positivity] <;> ring
  apply le_ciInf
  intro s
  let n:=s.sup id
  have hsub:s⊆range (n+3) := by
    intro k hk
    have hk' : k≤n := Finset.le_sup (f:=id) hk
    exact mem_range.mpr (by omega)
  refine (le_trans ?_ (hN n)).trans (hm hsub)
  apply (le_div_iff₀ (by positivity : 0<(2:ℝ)*((n:ℝ)+1))).mpr
  linarith

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
  unfold OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1.H3
  linarith only [factor_lower]
