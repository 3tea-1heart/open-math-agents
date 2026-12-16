import OMAStatements.S_mo_303312
import Mathlib

open Set Filter Topology

namespace OMA

lemma frob_approx {A : Type} [NormedCommRing A] [CompleteSpace A]
    (f : A →+* A) (hf : Function.Surjective f) :
    ∃ R δ : ℝ, 0 ≤ R ∧ 0 < δ ∧
      ∀ y : A, ‖y‖ < δ → ∀ ε : ℝ, 0 < ε →
        ∃ x : A, ‖x‖ ≤ R ∧ ‖y - f x‖ < ε := by
  let S (n : ℕ) : Set A := f '' {x | ‖x‖ ≤ (n : ℝ)}
  have hcover : (⋃ n, closure (S n)) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    exact mem_iUnion.mpr ⟨n, subset_closure ⟨x, hn, rfl⟩⟩
  obtain ⟨n, c, hc⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => isClosed_closure (s := S n)) hcover
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  refine ⟨2 * (n : ℝ), δ, by positivity, hδ, ?_⟩
  intro y hy ε hε
  have hcy : c + y ∈ closure (S n) := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simpa using hy
  obtain ⟨u, ⟨x, hx, rfl⟩, hu⟩ := Metric.mem_closure_iff.mp hcy (ε / 2) (by positivity)
  obtain ⟨v, ⟨z, hz, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp
    (interior_subset hc) (ε / 2) (by positivity)
  change ‖x‖ ≤ (n : ℝ) at hx
  change ‖z‖ ≤ (n : ℝ) at hz
  refine ⟨x - z, (norm_sub_le x z).trans (by linarith), ?_⟩
  rw [dist_eq_norm] at hu hv
  rw [map_sub, show y - (f x - f z) = (c + y - f x) - (c - f z) by abel]
  exact (norm_sub_le _ _).trans_lt (by linarith)

lemma frob_smul_pow {K A : Type} [NontriviallyNormedField K] [NormedCommRing A]
    [NormedAlgebra K A] (c : K) (x : A) (n : ℕ) : (c • x) ^ n = c ^ n • x ^ n := by
  simp only [Algebra.smul_def, mul_pow, map_pow]

lemma frob_local_bound (p : ℕ) [Fact p.Prime] (K A : Type)
    [NontriviallyNormedField K] [NormedCommRing A] [NormedAlgebra K A]
    [IsUltrametricDist A] [CompleteSpace A] [CharP A p] [PerfectRing A p] :
    ∃ R δ : ℝ, 0 ≤ R ∧ 0 < δ ∧ ∀ x : A, ‖x ^ p‖ < δ → ‖x‖ ≤ R := by
  classical
  let f := frobenius A p
  have hf : ∀ x : A, f x = x ^ p := fun x => rfl
  have hfi : Function.Injective f := (frobeniusEquiv A p).injective
  have hfs : Function.Surjective f := (frobeniusEquiv A p).surjective
  obtain ⟨R, δ, hR, hδ, happ⟩ := frob_approx f hfs
  obtain ⟨t, ht0, ht1⟩ := NormedField.exists_norm_lt K zero_lt_one
  have ht : t ≠ 0 := norm_pos_iff.mp ht0
  let q := ‖t‖ ^ p
  have hq0 : 0 < q := pow_pos ht0 _
  have hq1 : q < 1 := pow_lt_one₀ (norm_nonneg _) ht1 (Fact.out : p.Prime).ne_zero
  have step (n : ℕ) (y : A) (hy : ‖y‖ < δ * q ^ n) :
      ∃ z : A, ‖z‖ ≤ R * ‖t‖ ^ n ∧ ‖y - f z‖ < δ * q ^ (n + 1) := by
    let b := (t ^ n) ^ p
    have hb0 : b ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ht)
    have hb : ‖b‖ = q ^ n := by
      simp only [b, q, norm_pow, ← pow_mul]
      rw [Nat.mul_comm n p]
    have hyn : ‖b⁻¹ • y‖ < δ := by
      rw [norm_smul, norm_inv, hb, ← div_eq_inv_mul]
      exact (div_lt_iff₀ (pow_pos hq0 _)).2 (by simpa [mul_comm] using hy)
    obtain ⟨z, hz, hzy⟩ := happ _ hyn (δ * q) (mul_pos hδ hq0)
    refine ⟨t ^ n • z, ?_, ?_⟩
    · rw [norm_smul, norm_pow, mul_comm R]
      gcongr
    · have hid : y - f (t ^ n • z) = b • (b⁻¹ • y - f z) := by
        simp only [hf, frob_smul_pow, smul_sub, smul_smul, mul_inv_cancel₀ hb0, one_smul, b]
      rw [hid, norm_smul, hb, pow_succ]
      calc
        q ^ n * ‖b⁻¹ • y - f z‖ < q ^ n * (δ * q) := mul_lt_mul_of_pos_left hzy (pow_pos hq0 _)
        _ = δ * (q ^ n * q) := by ring
  refine ⟨R, δ, hR, hδ, ?_⟩
  intro a ha
  let y := f a
  have hy : ‖y‖ < δ := ha
  let lift (n : ℕ) (v : A) := if h : ‖v‖ < δ * q ^ n then (step n v h).choose else 0
  have hlift (n : ℕ) (v : A) (h : ‖v‖ < δ * q ^ n) :
      ‖lift n v‖ ≤ R * ‖t‖ ^ n ∧ ‖v - f (lift n v)‖ < δ * q ^ (n + 1) := by
    simpa only [lift, dif_pos h] using (step n v h).choose_spec
  let s : ℕ → A := Nat.rec 0 (fun n z => z + lift n (y - f z))
  have hs_succ (n : ℕ) : s (n+1) = s n + lift n (y - f (s n)) := rfl
  have herr (n : ℕ) : ‖y - f (s n)‖ < δ * q ^ n := by
    induction n with
    | zero => simpa [s] using hy
    | succ n hn =>
      simpa only [hs_succ, map_add, ← sub_sub] using (hlift n _ hn).2
  have hinc (n : ℕ) : ‖s n - s (n+1)‖ ≤ R * ‖t‖ ^ n := by
    simpa [hs_succ] using (hlift n _ (herr n)).1
  have hsb (n : ℕ) : ‖s n‖ ≤ R := by
    induction n with
    | zero => simpa [s] using hR
    | succ n hn =>
      rw [hs_succ]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      exact max_le hn ((hlift n _ (herr n)).1.trans
        (mul_le_of_le_one_right hR (pow_le_one₀ (norm_nonneg _) ht1.le)))
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (SeminormedAddCommGroup.cauchySeq_of_le_geometric ht1 hinc)
  have hbnd : ‖x‖ ≤ R := le_of_tendsto hx.norm (Eventually.of_forall hsb)
  have hzero : Tendsto (fun n : ℕ => δ * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := δ)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
  have hlim : Tendsto (fun n => ‖y - f (s n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => (herr n).le) hzero
  have hcont : Continuous f := by
    change Continuous (fun x : A => x ^ p)
    exact (continuous_id : Continuous (fun x : A => x)).pow p
  have hfx : ‖y - f x‖ = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.sub (hcont.continuousAt.tendsto.comp hx)).norm hlim
  have hax : a = x := hfi (sub_eq_zero.mp (norm_eq_zero.mp hfx))
  simpa [hax] using hbnd

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_303312.main := by
  intro p hp K A iK iA iAlg iUltra iComp iChar iPerfect
  obtain ⟨R, δ, hR, hδ, hbound⟩ := OMA.frob_local_bound p K A
  have hRp : 0 < R + 1 := by linarith
  obtain ⟨c, hc0, hc⟩ := NormedField.exists_norm_lt K (lt_min zero_lt_one (div_pos hδ hRp))
  have hc1 := (lt_min_iff.mp hc).1
  have hsmall : ‖c‖ * (R + 1) < δ := (lt_div_iff₀ hRp).1 (lt_min_iff.mp hc).2
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨(R + 1) / ‖c‖ ^ 2, ?_⟩
  intro a ha
  obtain ⟨M, hM⟩ := ha
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let b (n : ℕ) := c • (c • a) ^ (p ^ n)
  have hnext (n : ℕ) : (b n) ^ p = c ^ (p - 1) • b (n+1) := by
    have hp' : p - 1 + 1 = p := by omega
    change (c • (c • a) ^ (p ^ n)) ^ p = c ^ (p - 1) • (c • (c • a) ^ (p ^ (n+1)))
    rw [OMA.frob_smul_pow c ((c • a) ^ (p ^ n)) p, smul_smul, ← pow_succ c, hp',
      ← pow_mul, pow_succ p n]
  have hstep (n : ℕ) (hn : ‖b (n+1)‖ ≤ R + 1) : ‖b n‖ ≤ R + 1 := by
    apply (hbound (b n) ?_).trans (by linarith)
    rw [hnext, norm_smul, norm_pow]
    exact ((mul_le_mul (by
      simpa using pow_le_pow_of_le_one (norm_nonneg c) hc1.le (show 1 ≤ p - 1 by omega))
      hn (norm_nonneg _) hc0.le)).trans_lt hsmall
  by_contra! hlarge
  have hbig (n : ℕ) : R + 1 < ‖b n‖ := by
    induction n with
    | zero =>
      have h := (div_lt_iff₀ (pow_pos hc0 2)).1 hlarge
      simpa [b, norm_smul, pow_two, mul_assoc, mul_comm, mul_left_comm] using h
    | succ n hn => exact lt_of_not_ge fun hn' => (not_le_of_gt hn) (hstep n hn')
  have hnp (n : ℕ) : n ≤ p ^ n := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [pow_succ]
      have hpos : 0 < p ^ n := by positivity
      exact (show n + 1 ≤ p ^ n * 2 by omega).trans (Nat.mul_le_mul_left _ hp2)
  have hupper (n : ℕ) : ‖b n‖ ≤ ‖c‖ * (M * ‖c‖ ^ n) := by
    simp only [b, OMA.frob_smul_pow, norm_smul, norm_pow]
    apply mul_le_mul_of_nonneg_left _ hc0.le
    rw [mul_comm M]
    exact mul_le_mul (pow_le_pow_of_le_one hc0.le hc1.le (hnp n)) (hM _) (norm_nonneg _) (by positivity)
  have hlim : Tendsto (fun n : ℕ => ‖c‖ * (M * ‖c‖ ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ‖c‖)).mul
      ((tendsto_const_nhds (x := M)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1))
  have hcontra : R + 1 ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall fun n => (hbig n).le.trans (hupper n))
  linarith
