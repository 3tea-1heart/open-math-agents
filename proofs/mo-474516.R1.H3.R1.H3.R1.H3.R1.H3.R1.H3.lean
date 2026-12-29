import OMAReductions.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro G _ H I L hlt hsup hsat
  have : I.IsTwoSided := ⟨fun {r} t hr => by
    induction t using MonoidAlgebra.induction_on with
    | of g => simpa [mul_sub] using add_mem (I.mul_mem_left r (Ideal.subset_span ⟨g, rfl⟩)) hr
    | add f g hf hg => rw [mul_add]; exact add_mem hf hg
    | smul c f hf => rw [mul_smul_comm]; exact I.smul_of_tower_mem c hf⟩
  have hH : Monotone H := monotone_nat_of_le_succ fun n => (hlt n).le
  have hL : Monotone fun n => L (H n) := fun a b hab =>
    Ideal.span_mono fun z ⟨h, hh, e⟩ => ⟨h, hH hab hh, e⟩
  have hex : ∀ x ∈ I, ∃ n, x ∈ L (H n) := fun x hx => by
    refine (Submodule.mem_iSup_of_directed _ hL.directed_le).1 (Ideal.span_le.2 ?_ hx)
    rintro z ⟨g, rfl⟩
    obtain ⟨n, hn⟩ := (Subgroup.mem_iSup_of_directed hH.directed_le).1 (hsup ▸ Subgroup.mem_top g)
    exact Submodule.mem_iSup_of_mem n (Ideal.subset_span ⟨g, hn, rfl⟩)
  by_contra hnot
  push Not at hnot
  choose a ha hbad using hnot
  choose f hf using fun n => hex (a n) (ha n)
  obtain ⟨k, -, hk⟩ := exists_seq_of_forall_finset_exists (fun _ : ℕ => True) (fun m n => a m ∈ L (H n))
    fun s _ => ⟨s.sup f, trivial, fun x hx => hL (Finset.le_sup hx) (hf x)⟩
  let U := partialSups fun i => Ideal.span {a (k i)}
  let S (V : Ideal (MonoidAlgebra ℤ G)) : Ideal (MonoidAlgebra ℤ G) :=
    { carrier := {z | ∃ m : ℕ, m ≠ 0 ∧ m • z ∈ V}
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      add_mem' := fun ⟨m, hm, h⟩ ⟨n, hn, h'⟩ => ⟨n * m, mul_ne_zero hn hm, by
        rw [smul_add, mul_smul, mul_comm, mul_smul]
        exact add_mem (nsmul_mem h n) (nsmul_mem h' m)⟩
      smul_mem' := fun r z ⟨m, hm, h⟩ => ⟨m, hm, by rw [smul_comm]; exact V.smul_mem r h⟩ }
  obtain ⟨N, hN⟩ := hsat (fun n => S (U n)) (fun n _ ⟨m, hm, h⟩ => ⟨m, hm, U.monotone n.le_succ h⟩)
    fun _ m hm x ⟨d, hd, h⟩ => ⟨d * m, mul_ne_zero hd hm, by rwa [mul_smul, ← natCast_zsmul x]⟩
  have hb : a (k (N+1)) ∈ U (N+1) :=
    le_partialSups (fun i => Ideal.span {a (k i)}) _ (Ideal.mem_span_singleton_self _)
  obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 (hN N le_rfl
    (show a (k (N+1)) ∈ S (U (N+1)) from ⟨1, one_ne_zero, by rwa [one_smul]⟩))
  have hIS : I * S (U (N+1)) ≤ S (I * U (N+1)) := Ideal.mul_le.2 fun r hr y ⟨m, hm, h⟩ =>
    ⟨m, hm, by rw [← mul_smul_comm]; exact Ideal.mul_mem_mul hr h⟩
  obtain ⟨m, hm, h⟩ := hIS hv
  have hmul : I * U (N+1) ≤ U N ⊔ I * Ideal.span {a (k (N+1))} := by
    rw [show U (N+1) = U N ⊔ Ideal.span {a (k (N+1))} from partialSups_succ _ _, Ideal.mul_sup]
    exact sup_le_sup_right Ideal.mul_le_right _
  obtain ⟨u', hu', w, hw, e'⟩ := Submodule.mem_sup.1 (hmul h)
  obtain ⟨r, hr, rfl⟩ := Ideal.mem_mul_span_singleton.1 hw
  obtain ⟨n, hn, h'⟩ : (m - r) * a (k (N+1)) ∈ S (U N) := by
    rw [show (m - r) * a (k (N+1)) = m • u + u' by
      rw [sub_mul, ← nsmul_eq_mul, sub_eq_iff_eq_add, add_assoc, e', ← smul_add, e]]
    exact add_mem (nsmul_mem hu m) ⟨1, one_ne_zero, by rwa [one_smul]⟩
  refine hbad (k (N+1)) (n * m) (n • (m - r)) (mul_ne_zero hn hm)
    (by simpa [smul_sub, mul_smul] using nsmul_mem hr n) ?_
  rw [smul_mul_assoc]
  exact partialSups_le _ _ _ (fun i hi =>
    (Ideal.span_singleton_le_iff_mem _).2 (hk i _ (Nat.lt_succ_of_le hi))) h'
