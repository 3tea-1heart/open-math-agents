import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Divergence of prime ideal reciprocals

The linear asymptotic for the number of ideals implies that the sum of
all reciprocal norms is unbounded. For an upper bound, remove one prime
at a time. The ideals divisible by that prime inject after division into
the previous set, with weights scaled by the reciprocal prime norm. This
bounds the full sum by the exponential of twice the prime sum.
-/

namespace OctPrimeMass

open NumberField Filter
open scoped Classical Topology

variable {D : Type} [Field D] [NumberField D]

private noncomputable def w (I : Ideal (𝓞 D)) : ℝ := (I.absNorm : ℝ)⁻¹

private theorem wpos (I : Ideal (𝓞 D)) : 0 ≤ w I := by
  unfold w
  positivity

private theorem whalf (P : Ideal (𝓞 D)) (hp : Prime P) : w P ≤ 1 / 2 := by
  have hn : P.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
  have ht : P.absNorm ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hp).ne_top
  have h : (2 : ℝ) ≤ P.absNorm := by exact_mod_cast (show 2 ≤ P.absNorm by omega)
  simpa only [w, one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h

private noncomputable def box (D : Type) [Field D] [NumberField D]
    (n : ℕ) : Finset (Ideal (𝓞 D)) :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset

private theorem mem_box (n : ℕ) (I : Ideal (𝓞 D)) :
    I ∈ box D n ↔ I.absNorm ≤ n := by simp [box]

private noncomputable def avoid (n : ℕ) (F : Finset (Ideal (𝓞 D))) :=
  (box D n).filter (fun I => ∀ P ∈ F, ¬ P ∣ I)

private noncomputable def mass (n : ℕ) (F : Finset (Ideal (𝓞 D))) :=
  ∑ I ∈ avoid n F, w I

private theorem step (n : ℕ) (F : Finset (Ideal (𝓞 D))) (P : Ideal (𝓞 D))
    (hp : Prime P) : mass n F ≤ Real.exp (2 * w P) * mass n (insert P F) := by
  let S := avoid n F
  let U := avoid n (insert P F)
  let V := S.image (fun I => P * I)
  have hsub : S ⊆ U ∪ V := by
    intro I hI
    obtain ⟨hi, hF⟩ := Finset.mem_filter.mp hI
    by_cases hd : P ∣ I
    · obtain ⟨J, rfl⟩ := hd
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨J, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · have hpos := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero)
        apply (mem_box _ _).mpr
        have h := (mem_box _ _).mp hi
        rw [map_mul] at h
        exact (Nat.le_mul_of_pos_left _ hpos).trans h
      · exact fun Q hQ h => hF Q hQ (dvd_mul_of_dvd_right h _)
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hi, ?_⟩
      intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | h
      · exact hd
      · exact hF Q h
  have hv : (∑ I ∈ V, w I) = w P * mass n F := by
    have inj : Set.InjOn (fun I : Ideal (𝓞 D) => P * I) ↑S :=
      fun _ _ _ _ h => mul_left_cancel₀ hp.ne_zero h
    unfold V
    rw [Finset.sum_image inj, mass, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro J _
    simp only [w, map_mul, Nat.cast_mul, mul_inv]
  have hsum : mass n F ≤ mass n (insert P F) + w P * mass n F := by
    rw [← hv]
    change (∑ I ∈ S, w I) ≤ (∑ I ∈ U, w I) + ∑ I ∈ V, w I
    rw [← Finset.sum_union_inter]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => wpos I)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg (fun I _ => wpos I)))
  have hU : 0 ≤ mass n (insert P F) := Finset.sum_nonneg fun I _ => wpos I
  have hhalf := whalf P hp
  have hw := wpos P
  have hone : 1 ≤ (1 - w P) * (2 * w P + 1) := by
    nlinarith [mul_nonneg hw (sub_nonneg.mpr hhalf)]
  calc
    _ ≤ (2 * w P + 1) * mass n (insert P F) := by
      apply (mul_le_mul_iff_right₀ (show 0 < 1 - w P by linarith)).mp
      rw [← mul_assoc]
      exact (show (1 - w P) * mass n F ≤ mass n (insert P F) by linarith).trans
        (le_mul_of_one_le_left hU hone)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hU

private theorem iterateBound (n : ℕ) (F : Finset (Ideal (𝓞 D))) (hf : ∀ P ∈ F, Prime P) :
    ∀ T : Finset (Ideal (𝓞 D)),
      mass n T ≤ Real.exp (2 * ∑ P ∈ F, w P) * mass n (F ∪ T) := by
  induction F using Finset.induction_on with
  | empty => intro T; simp
  | @insert P F hP ih =>
    intro T
    have h := step n T P (hf P (Finset.mem_insert_self _ _))
    have h' := ih (fun Q hQ => hf Q (Finset.mem_insert_of_mem hQ)) (insert P T)
    rw [Finset.sum_insert hP, mul_add, Real.exp_add, mul_assoc, Finset.insert_union]
    rw [Finset.union_insert] at h'
    exact h.trans (mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le)

private theorem upper (D : Type) [Field D] [NumberField D] (n : ℕ) :
    (∑ I ∈ box D n, w I) ≤ Real.exp (2 * ∑ P ∈ (box D n).filter Prime, w P) := by
  let F := (box D n).filter Prime
  have he : avoid n F ⊆ ({⊤, ⊥} : Finset (Ideal (𝓞 D))) := by
    intro I hi
    obtain ⟨hb, ha⟩ := Finset.mem_filter.mp hi
    by_cases h0 : I = ⊥
    · simp [h0]
    by_cases h1 : I = ⊤
    · simp [h1]
    obtain ⟨P, hp, hpi⟩ := WfDvdMonoid.exists_irreducible_factor
      (Ideal.isUnit_iff.not.mpr h1) (show I ≠ 0 from h0)
    have hpos := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h0)
    have hle := Nat.le_of_dvd hpos (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hpi))
    have hP : P ∈ F := Finset.mem_filter.mpr
      ⟨(mem_box _ _).mpr (hle.trans ((mem_box _ _).mp hb)), irreducible_iff_prime.mp hp⟩
    exact (ha P hP hpi).elim
  have hm : mass n F ≤ 1 := by
    calc
      _ ≤ ∑ I ∈ ({⊤, ⊥} : Finset (Ideal (𝓞 D))), w I :=
        Finset.sum_le_sum_of_subset_of_nonneg he (fun I _ _ => wpos I)
      _ = _ := by simp [w]
  have h := iterateBound n F (fun _ h => (Finset.mem_filter.mp h).2) ∅
  rw [Finset.union_empty] at h
  have heq : mass n (∅ : Finset (Ideal (𝓞 D))) = ∑ I ∈ box D n, w I := by
    simp [mass, avoid]
  rw [← heq]
  exact h.trans ((mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans_eq (mul_one _))

private theorem card_limit (D : Type) [Field D] [NumberField D] :
    Tendsto (fun n : ℕ => ((box D n).card : ℝ) / n) atTop
      (𝓝 (dedekindZeta_residue D)) := by
  have h := (NumberField.Ideal.tendsto_norm_le_div_atTop D).comp tendsto_natCast_atTop_atTop
  refine h.congr ?_
  intro n
  have hc : Nat.card {I : Ideal (𝓞 D) // I.absNorm ≤ n} = (box D n).card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun I => (mem_box n I).symm)
  simp only [Function.comp_apply, Nat.cast_le, hc]

private theorem gap (D : Type) [Field D] [NumberField D] (m : ℕ) :
    ∃ n : ℕ, (∑ I ∈ box D m, w I) + dedekindZeta_residue D / 2 <
      ∑ I ∈ box D n, w I := by
  have h := (card_limit D).sub (tendsto_const_div_atTop_nhds_zero_nat ((box D m).card : ℝ))
  rw [sub_zero] at h
  have he := h.eventually (lt_mem_nhds (half_lt_self (dedekindZeta_residue_pos D)))
  obtain ⟨n, hmn, hlarge⟩ := ((eventually_gt_atTop m).and he).exists
  change dedekindZeta_residue D / 2 <
    ((box D n).card : ℝ) / n - ((box D m).card : ℝ) / n at hlarge
  have hsub : box D m ⊆ box D n := fun I hi =>
    (mem_box n I).mpr (((mem_box m I).mp hi).trans hmn.le)
  have hc : (∑ _ ∈ box D n \ box D m, (n : ℝ)⁻¹) =
      ((box D n).card : ℝ) / n - ((box D m).card : ℝ) / n := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub,
      Nat.cast_sub (Finset.card_le_card hsub), ← sub_div, div_eq_mul_inv]
  rw [← hc] at hlarge
  have hw : (∑ _ ∈ box D n \ box D m, (n : ℝ)⁻¹) ≤
      ∑ I ∈ box D n \ box D m, w I := by
    refine Finset.sum_le_sum ?_
    intro I hi
    obtain ⟨hi, hj⟩ := Finset.mem_sdiff.mp hi
    have hpos : 0 < I.absNorm :=
      lt_of_le_of_lt m.zero_le (lt_of_not_ge (fun hh => hj ((mem_box m I).mpr hh)))
    exact inv_anti₀ (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr ((mem_box n I).mp hi))
  refine ⟨n, ?_⟩
  rw [← Finset.sum_sdiff hsub, add_comm]
  exact add_lt_add_left (hlarge.trans_le hw) _

theorem divergent (D : Type) [Field D] [NumberField D] (C : ℝ) :
    ∃ n : ℕ, C < ∑ P ∈ (box D n).filter Prime, w P := by
  by_contra! h
  let S := Set.range (fun n : ℕ => ∑ I ∈ box D n, w I)
  have hb : BddAbove S := by
    refine ⟨Real.exp (2 * C), ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (upper D n).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h n) (by norm_num)))
  have hpos := dedekindZeta_residue_pos D
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_lt_of_lt_csSup (show S.Nonempty from Set.range_nonempty _)
    (show sSup S - dedekindZeta_residue D / 2 < sSup S by linarith)
  obtain ⟨n, hn⟩ := gap D m
  have hmax := le_csSup hb (show (∑ I ∈ box D n, w I) ∈ S from ⟨n, rfl⟩)
  linarith

end OctPrimeMass

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  exact OctPrimeMass.divergent
