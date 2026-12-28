import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1

-- Reduction DirichletCharacter.simple_prop_one_hundred.R2.H2.R1.H3.R2 of step DirichletCharacter.simple_prop_one_hundred.R2.H2.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H3_R2

open Filter Finset ZetaZeros
open scoped Topology ComplexConjugate

/-!
### A discrete Fourier criterion for simple critical zeros

Use A frequency blocks, each of length L = ceil(T log T)+1. Block r
consists of (2rL+i)/T for 0 ≤ i < L. A bound by any fixed constant
times the diagonal scale suffices within one block. Between distinct
blocks it suffices to have the sharp upper bound with arbitrary fixed
relative slack, for each finite collection of blocks separately.

The key is to expand the squared norms twice. On the zero side the
kernel is a squared norm, so all pairs can be discarded except those
of equal ordinate. The functional equation supplies a second zero at
the same ordinate for every zero off the line. Repeated zeros on the
line already have at least two copies. Consequently the zero side
dominates (2N - Ns) times the squared number of frequencies.

On the frequency side the within-block contribution costs only O(A),
against the A² scale. We choose A after the tolerance, before T.
No hypothesis about real parts or orders beyond the original
multiplicity weights occurs in the two exponential sum estimates.
-/

private lemma conjugate {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (hχ : χ ≠ 1) (hd : Differentiable ℂ χ.LFunction) (z : ℂ) :
    (χ⁻¹).LFunction (conj z) = conj (χ.LFunction z) := by
  have hr : Differentiable ℂ (conj ∘ χ.LFunction ∘ conj) := by
    intro s
    simpa only [starRingEnd_self_apply] using (hd (conj s)).conj_conj
  have hl := DirichletCharacter.differentiable_LFunction (inv_ne_one.mpr hχ)
  have h : (χ⁻¹).LFunction = conj ∘ χ.LFunction ∘ conj := by
    have h₁ : AnalyticOnNhd ℂ (χ⁻¹).LFunction Set.univ := fun s _ => hl.analyticAt s
    have h₂ : AnalyticOnNhd ℂ (conj ∘ χ.LFunction ∘ conj) Set.univ := fun s _ => hr.analyticAt s
    refine h₁.eq_of_eventuallyEq h₂ (z₀ := 2) ?_
    filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) Complex.continuous_re).mem_nhds
      (show 1 < (2:ℂ).re by norm_num)] with s hs
    change 1 < s.re at hs
    simp only [Function.comp_apply]
    rw [DirichletCharacter.LFunction_eq_LSeries _ hs,
      DirichletCharacter.LFunction_eq_LSeries _ (by simpa using hs : 1 < (conj s).re)]
    unfold LSeries
    rw [Complex.conj_tsum]
    apply tsum_congr
    intro n
    unfold LSeries.term
    split_ifs
    · simp
    have hh : (χ⁻¹) (n : ZMod M) = conj (χ n) := by
      rw [← MulChar.star_eq_inv]
      rfl
    have hn : (n:ℂ).arg ≠ Real.pi := by rw [Complex.natCast_arg]; exact Real.pi_pos.ne
    rw [map_div₀, ← Complex.conj_cpow _ _ hn, map_natCast]
    exact congrArg (fun w => w / (n:ℂ)^s) hh
  simp [h]

private lemma reflect_zero {M : ℕ} [NeZero M] (hM : 3 ≤ M) (χ : DirichletCharacter ℂ M)
    (hp : χ.IsPrimitive) (hχ : χ ≠ 1) (hd : Differentiable ℂ χ.LFunction)
    (z : ℂ) (hz : χ.LFunction z = 0) (hr : 0 < z.re) :
    χ.LFunction (1 - conj z) = 0 := by
  have hM' : M ≠ 1 := by omega
  have h := conjugate χ hχ hd z
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (.inr hM'), hz, map_zero] at h
  have hγ : (χ⁻¹).gammaFactor (conj z) ≠ 0 := by
    unfold DirichletCharacter.gammaFactor
    split <;> apply Complex.Gammaℝ_ne_zero_of_re_pos <;> simp <;> linarith
  have hc := (div_eq_zero_iff.mp h).resolve_right hγ
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (.inr hM'),
    hp.completedLFunction_one_sub, hc, mul_zero,zero_div]

private lemma zero_data (f : ℂ → ℂ) (hd : Differentiable ℂ f)
    (h1 : f 1 ≠ 0) (T : ℝ) (hT : 0 < T) :
    (nontrivialZeros f T (2*T)).Finite ∧
    ∀ z ∈ nontrivialZeros f T (2*T), 1 ≤ analyticOrderNatAt f z ∧
      (analyticOrderNatAt f z = 1 → analyticOrderAt f z = 1) := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun s _ => hd.analyticAt s
  constructor
  · let K := Metric.closedBall (0:ℂ) (1+2*T)
    have hne : ∀ᶠ z in codiscreteWithin Set.univ, f z ≠ 0 :=
      (han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
        (fun e => h1 (e (Set.mem_univ 1)))
    have hmem : {z | f z ≠ 0} ∈ codiscreteWithin K :=
      codiscreteWithin_mono (Set.subset_univ K) hne
    apply ((isCompact_closedBall _ _).finite_sdiff_of_mem_codiscreteWithin hmem).subset
    rintro z ⟨hz,hr,hr',hi,hi'⟩
    refine ⟨?_,fun hn => hn hz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (Complex.norm_le_abs_re_add_abs_im z).trans
    rw [abs_of_pos hr, abs_of_pos (hT.trans hi)]
    linarith
  · intro z hz
    have hne : analyticOrderAt f z ≠ ⊤ :=
      han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
        (Set.mem_univ 1) (Set.mem_univ z) (by rw [(hd.analyticAt 1).analyticOrderAt_eq_zero.mpr h1];simp)
    have he := Nat.cast_analyticOrderNatAt hne
    constructor
    · by_contra! h
      have h0 : analyticOrderNatAt f z = 0 := by omega
      rw [h0, Nat.cast_zero] at he
      exact ((hd.analyticAt z).analyticOrderAt_eq_zero.mp he.symm) hz.1
    · intro h
      rw [← he,h,Nat.cast_one]

-- For every zero, at least two copies contribute at its ordinate,
-- except for a simple zero on the line.
private lemma diagonal (f : ℂ → ℂ) (Z : Finset ℂ) (m : ℂ → ℕ)
    (positive : ∀ z ∈ Z, 1 ≤ m z)
    (order : ∀ z ∈ Z, m z = 1 → analyticOrderAt f z = 1)
    (flip : ∀ z ∈ Z, 1 - conj z ∈ Z)
    (K : ℂ → ℂ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hK : ∀ z w, 0 ≤ K z w) (heq : ∀ z w : ℂ, z.im = w.im → K z w = B) :
    (2 * (∑ z ∈ Z, (m z:ℝ)) -
      ((Z.filter fun z => z.re = 1/2 ∧ analyticOrderAt f z = 1).card:ℝ)) * B ≤
        ∑ z ∈ Z, ∑ w ∈ Z, (m z:ℝ)*m w*K z w := by
  classical
  let good := fun z : ℂ => z.re = 1/2 ∧ analyticOrderAt f z = 1
  have count : ((Z.filter good).card:ℝ) = ∑ z ∈ Z, if good z then (1:ℝ) else 0 := by
    rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one]
  rw [count, Finset.mul_sum, ← sum_sub_distrib, Finset.sum_mul]
  apply sum_le_sum
  intro z hz
  let A := fun w : ℂ => (m z:ℝ)*m w*K z w
  have hA : ∀ w ∈ Z, 0 ≤ A w := by
    intro w _
    dsimp [A]
    exact mul_nonneg (by positivity) (hK z w)
  have h1 : (1:ℝ) ≤ m z := by exact_mod_cast positive z hz
  have hzz : A z = (m z:ℝ)*m z*B := by dsimp [A];rw [heq z z rfl]
  have hx := single_le_sum hA hz
  rw [hzz] at hx
  by_cases g : good z
  · rw [if_pos g]
    exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((m z:ℝ)-1)] :
      2*(m z:ℝ)-1 ≤ (m z:ℝ)*m z) hB) hx
  rw [if_neg g, sub_zero]
  by_cases h : m z = 1
  · let w := 1 - conj z
    have hw : w ∈ Z := flip z hz
    have hne : w ≠ z := by
      intro e
      have hh := congrArg Complex.re e
      simp [w] at hh
      exact g ⟨by linarith, order z hz h⟩
    have hw1 : (1:ℝ) ≤ m w := by exact_mod_cast positive w hw
    have pair : ({w,z} : Finset ℂ) ⊆ Z := Finset.insert_subset hw (Finset.singleton_subset_iff.mpr hz)
    have hh := sum_le_sum_of_subset_of_nonneg pair (fun u hu _ => hA u hu)
    rw [sum_pair hne, hzz] at hh
    have hzw : A w = (m z:ℝ)*m w*B := by
      dsimp [A];rw [heq z w (by simp [w])]
    rw [hzw,← add_mul] at hh
    exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith :
      2*(m z:ℝ) ≤ (m z:ℝ)*m w+(m z:ℝ)*m z) hB) hh
  · have h2 : (2:ℝ) ≤ m z := by exact_mod_cast (show 2 ≤ m z by have := positive z hz;omega)
    exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith :
      2*(m z:ℝ) ≤ (m z:ℝ)*m z) hB) hx

private lemma square_sum {α : Type} (I : Finset α) (f : α → ℂ) :
    (‖∑ i ∈ I, f i‖^2 : ℝ) = ∑ i ∈ I, ∑ j ∈ I, (f i * conj (f j)).re := by
  have h := Complex.mul_conj (∑ i ∈ I, f i)
  rw [map_sum,Finset.sum_mul] at h
  simp_rw [Finset.mul_sum] at h
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
    ← h,Complex.re_sum]
  simp_rw [Complex.re_sum]

-- Two expansions of the same fourth-degree expression, first
-- indexed by zeros and then by frequencies.
private lemma gram {α : Type} (I : Finset α) (Z : Finset ℂ)
    (m : ℂ → ℕ) (X : ℂ → α → ℂ) :
    (∑ z ∈ Z, ∑ w ∈ Z, (m z:ℝ)*m w * ‖∑ u ∈ I, X z u * conj (X w u)‖^2) =
      ∑ u ∈ I, ∑ v ∈ I, ‖∑ z ∈ Z, (m z:ℂ) * X z u * conj (X z v)‖^2 := by
  have aux (z w : ℂ) (u v : α) :
      (m z:ℝ)*m w * ((X z u * conj (X w u)) * conj (X z v * conj (X w v))).re =
      ((m z:ℂ) * X z u * conj (X z v) * conj ((m w:ℂ) * X w u * conj (X w v))).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    push_cast
    simp only [map_mul,map_natCast,starRingEnd_self_apply]
    ring
  simp_rw [square_sum, Finset.mul_sum, aux]
  conv_lhs =>
    arg 2; ext z
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  conv_lhs =>
    arg 2; ext z
    rw [sum_comm]
  rw [sum_comm]

private lemma blocks (A L C D : ℕ) (P : ℝ) (hP : 0 ≤ P)
    (ha : D*C < A) (U : ℕ → ℕ → ℝ)
    (low : ∀ r ∈ range A, U r r ≤ C*(L:ℝ)^2*P)
    (high : ∀ r ∈ range A, ∀ s ∈ range A, r ≠ s →
      D * U r s ≤ ((D:ℝ)+1)*(L:ℝ)^2*P) :
    D * (∑ r ∈ range A, ∑ s ∈ range A, U r s) ≤
      ((D:ℝ)+2)*((A:ℝ)*L)^2*P := by
  let B := ((D:ℝ)+1)*(L:ℝ)^2*P
  let E := (D:ℝ)*C*(L:ℝ)^2*P
  have hb : 0 ≤ B := by dsimp [B];positivity
  have h (r : ℕ) (hr : r ∈ range A) :
      (D:ℝ) * (∑ s ∈ range A, U r s) ≤ (A:ℝ)*B+E := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ s ∈ range A, (B + if s = r then E else 0) := by
        apply sum_le_sum
        intro s hs
        by_cases e : s = r
        · subst s
          rw [if_pos rfl]
          refine le_trans (mul_le_mul_of_nonneg_left (low r hr) (Nat.cast_nonneg D)) ?_
          dsimp only [E]
          linarith
        · rw [if_neg e,add_zero]
          exact high r hr s hs (Ne.symm e)
      _ = _ := by simp [sum_add_distrib,hr]
  rw [Finset.mul_sum]
  refine le_trans (sum_le_sum h) ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have hx : (D:ℝ)*C ≤ A := by exact_mod_cast ha.le
  have h' := mul_le_mul_of_nonneg_right hx (show 0 ≤ (A:ℝ)*L^2*P by positivity)
  dsimp only [B,E]
  linarith only [h']

private lemma pack {α : Type} (m n k : ℕ) (Z : Finset ℂ) (w : ℂ → ℕ)
    (I : Finset α) (X : ℂ → α → ℂ) (hI : 0 < I.card)
    (hx : ∀ z u, ‖X z u‖ = 1) (hy : ∀ z w : ℂ, z.im = w.im → ∀ u, X z u = X w u)
    (lower : ∀ (K : ℂ → ℂ → ℝ) (B : ℝ), 0 ≤ B →
      (∀ z w, 0 ≤ K z w) → (∀ z w : ℂ, z.im = w.im → K z w = B) →
      (2*(m:ℝ)-n)*B ≤ ∑ z ∈ Z, ∑ w' ∈ Z, (w z:ℝ)*w w'*K z w')
    (upper : (2*((k:ℝ)+2)) *
      (∑ u ∈ I, ∑ v ∈ I, ‖∑ z ∈ Z, (w z:ℂ)*X z u*conj (X z v)‖^2) ≤
      (2*((k:ℝ)+2)+2)*(I.card:ℝ)^2*m) :
    (k+1)*m ≤ (k+2)*n := by
  let K := fun z w => ‖∑ u ∈ I, X z u * conj (X w u)‖^2
  have he (z v : ℂ) (h : z.im = v.im) : K z v = (I.card:ℝ)^2 := by
    have h1 (u : α) : X z u * conj (X v u) = 1 := by
      rw [hy z v h u, Complex.mul_conj, Complex.normSq_eq_norm_sq,hx]
      simp
    simp [K,h1]
  have hb := lower K ((I.card:ℝ)^2) (by positivity) (fun z w => sq_nonneg _) he
  dsimp only [K] at hb
  rw [gram] at hb
  have ht := (mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*((k:ℝ)+2) by positivity)).trans upper
  have h : ((k:ℝ)+1)*m ≤ ((k:ℝ)+2)*n := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (I.card:ℝ)^2 by positivity)
    linarith only [ht]
  exact_mod_cast h

private lemma zero_bound (f : ℂ → ℂ) (T : ℝ)
    (Z : Finset ℂ) (hZ : (Z : Set ℂ) = nontrivialZeros f T (2*T))
    (h : ∀ z ∈ nontrivialZeros f T (2*T), 1 ≤ analyticOrderNatAt f z ∧
      (analyticOrderNatAt f z = 1 → analyticOrderAt f z = 1))
    (flip : ∀ z ∈ Z, 1 - conj z ∈ Z)
    (K : ℂ → ℂ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hK : ∀ z w, 0 ≤ K z w) (heq : ∀ z w : ℂ, z.im = w.im → K z w = B) :
    (2*(N f T (2*T):ℝ)-Ns f T (2*T))*B ≤
      ∑ z ∈ Z, ∑ w ∈ Z, (analyticOrderNatAt f z:ℝ)*analyticOrderNatAt f w*K z w := by
  classical
  have hn : N f T (2*T) = ∑ z ∈ Z, analyticOrderNatAt f z := by
    rw [N,Complex.zeroCountOn,← hZ,finsum_mem_coe_finset]
  have hs : Ns f T (2*T) =
      (Z.filter fun z => z.re = 1/2 ∧ analyticOrderAt f z = 1).card := by
    rw [Ns,← hZ,← Set.ncard_coe_finset]
    congr 1
    ext z
    simp
  rw [hn,hs,Nat.cast_sum]
  rw [← hZ] at h
  exact diagonal f Z (analyticOrderNatAt f) (fun z hz => (h z hz).1)
    (fun z hz => (h z hz).2) flip K B hB hK heq

private lemma diagonal_phase (T : ℝ) (L r i j : ℕ) (z : ℂ) :
    let X := fun (s v : ℕ) =>
      Complex.exp (Complex.ofReal ((2*(s:ℝ)*L+v)*z.im/T)*Complex.I)
    X r i * conj (X r j) = X 0 i * conj (X 0 j) := by
  dsimp only
  rw [← Complex.exp_conj,← Complex.exp_conj,← Complex.exp_add,← Complex.exp_add]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

/-- A coarse mean square on differences within the first block. -/
def H1 : Prop := ∀ (M : ℕ) [NeZero M], 3 ≤ M → ∀ χ : DirichletCharacter ℂ M,
    χ.IsPrimitive → χ ≠ 1 → ∃ C n : ℕ, ∀ T : ℝ, (n:ℝ) ≤ T →
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros χ.LFunction T (2*T) →
      let L : ℕ := ⌈T * Real.log T⌉₊ + 1
      let X := fun (z : ℂ) (r i : ℕ) =>
        Complex.exp (Complex.ofReal ((2*(r:ℝ)*L+i)*z.im/T)*Complex.I)
      (∑ i ∈ range L, ∑ j ∈ range L, ‖∑ z ∈ Z,
        (analyticOrderNatAt χ.LFunction z:ℂ) * X z 0 i * conj (X z 0 j)‖^2)
        ≤ C*(L:ℝ)^2*N χ.LFunction T (2*T)

/-- The mean square between two separated blocks, with relative slack 1/D.
The threshold may depend on D and the number of blocks A. -/
def H2 : Prop := ∀ (M : ℕ) [NeZero M], 3 ≤ M → ∀ χ : DirichletCharacter ℂ M,
    χ.IsPrimitive → χ ≠ 1 → ∀ D A : ℕ, 0 < D → ∃ n : ℕ, ∀ T : ℝ, (n:ℝ) ≤ T →
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros χ.LFunction T (2*T) →
      let L : ℕ := ⌈T * Real.log T⌉₊ + 1
      let X := fun (z : ℂ) (r i : ℕ) =>
        Complex.exp (Complex.ofReal ((2*(r:ℝ)*L+i)*z.im/T)*Complex.I)
      ∀ r ∈ range A, ∀ s ∈ range A, r ≠ s →
        D * (∑ i ∈ range L, ∑ j ∈ range L, ‖∑ z ∈ Z,
          (analyticOrderNatAt χ.LFunction z:ℂ) * X z r i * conj (X z s j)‖^2)
          ≤ ((D:ℝ)+1)*(L:ℝ)^2*N χ.LFunction T (2*T)

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1.H3 := by
  classical
  intro low high M _ hM χ hp hχ hd k
  obtain ⟨C,n,hlo⟩ := low M hM χ hp hχ
  let D : ℕ := 2*(k+2)
  let A : ℕ := D*C+1
  obtain ⟨m,hhi⟩ := high M hM χ hp hχ D A (by dsimp [D]; positivity)
  refine ⟨n+m+1, by omega, ?_⟩
  intro T hT
  push_cast at hT
  have hn : (n:ℝ) ≤ T := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hm : (m:ℝ) ≤ T := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have ht : 0 < T := by linarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) n]
  have h1 : χ.LFunction 1 ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (by simp)
  obtain ⟨hfin,hord⟩ := zero_data _ hd h1 T ht
  let Z := hfin.toFinset
  have hZ : (Z : Set ℂ) = nontrivialZeros χ.LFunction T (2*T) := Set.Finite.coe_toFinset _
  have flip : ∀ z ∈ Z, 1 - conj z ∈ Z := by
    intro z hz
    have he : z ∈ nontrivialZeros χ.LFunction T (2*T) := hZ ▸ (show z ∈ (Z:Set ℂ) from hz)
    obtain ⟨e,hr,hr',hi,hi'⟩ := he
    change 1 - conj z ∈ (Z:Set ℂ)
    rw [hZ]
    refine ⟨reflect_zero hM χ hp hχ hd z e hr,?_,?_,?_,?_⟩ <;> simp <;> linarith
  let L : ℕ := ⌈T * Real.log T⌉₊ + 1
  let I := range A ×ˢ range L
  let X := fun (z : ℂ) (u : ℕ × ℕ) =>
    Complex.exp (Complex.ofReal ((2*(u.1:ℝ)*L+u.2)*z.im/T)*Complex.I)
  let w := analyticOrderNatAt χ.LFunction
  let F := fun (u v : ℕ × ℕ) => ‖∑ z ∈ Z, (w z:ℂ)*X z u*conj (X z v)‖^2
  let U := fun r s => ∑ i ∈ range L, ∑ j ∈ range L, F (r,i) (s,j)
  have hdiag (r : ℕ) (_hr : r ∈ range A) :
      U r r ≤ C*(L:ℝ)^2*N χ.LFunction T (2*T) := by
    have he : U r r = U 0 0 := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      dsimp only [F]
      congr 2
      apply sum_congr rfl
      intro z _
      rw [mul_assoc,mul_assoc]
      exact congrArg (fun x => (w z:ℂ)*x) (diagonal_phase T L r i j z)
    rw [he]
    exact hlo T hn Z hZ
  have hu := blocks A L C D (N χ.LFunction T (2*T)) (Nat.cast_nonneg _)
    (Nat.lt_succ_self _) U hdiag (hhi T hm Z hZ)
  have hc : I.card = A*L := by simp [I]
  have hpos : 0 < I.card := by rw [hc];dsimp [A,L];positivity
  have hx : ∀ z u, ‖X z u‖ = 1 := fun z u => Complex.norm_exp_ofReal_mul_I _
  have hy : ∀ z v : ℂ, z.im = v.im → ∀ u, X z u = X v u := by
    intro z v h u
    dsimp [X]; rw [h]
  refine pack _ _ k Z w I X hpos hx hy (zero_bound _ T Z hZ hord flip) ?_
  have he : (∑ u ∈ I, ∑ v ∈ I, F u v) = ∑ r ∈ range A, ∑ s ∈ range A, U r s := by
    simp only [I,Finset.sum_product]
    apply sum_congr rfl
    intro r _
    rw [sum_comm]
  change (2*((k:ℝ)+2)) * (∑ u ∈ I, ∑ v ∈ I, F u v) ≤ _
  rw [he, hc, Nat.cast_mul]
  simpa only [D,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using hu

end OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H3_R2
