import OMAStatements.S_mo_460013

/-!
# Reduction via the average logarithm of interval probabilities

Credit: @PythonProgrammer77
The normalization is equation (1) of MathOverflow 460013, as in the declaration.
The matrices for L consecutive physical spins use the L-1 intervening bonds.
The limiting interval matrix has no trigonometric entries except for pi.
See also M. A. Rajabpour, arXiv:2609.27909, for the parity representation.
-/

open OMA.S_mo_460013 Filter Finset
open scoped Topology Classical
namespace OMA.R_mo_460013_R2

/-- The even bond law and the change in normalization on deleting its last coordinate. -/
def H1 : Prop := validLogs ∧ ∀ m : ℕ,
  let L := side m
  meanFreeEnergy (side m) = -(∑ s : Fin (L-1) → Bool, Real.log (Matrix.of fun i j : Fin (L-1) =>
      (if i = j then (1:ℝ) else 0) + spin (s i) /
        ((side m : ℝ) * Real.sin (Real.pi / side m * (((i.val : ℝ) - j.val + 1/2)))) :
        Matrix (Fin (L-1)) (Fin (L-1)) ℝ).det) / (4 * 2^(L-1)) - Real.log 2 / 4

/-- A finite-volume bound at one cut, uniform in the size of the second arc. -/
def H2 : Prop := ∀ m : ℕ,
  let B := fun L : ℕ => -(∑ s : Fin (L-1) → Bool, Real.log (Matrix.of fun i j : Fin (L-1) =>
      (if i = j then (1:ℝ) else 0) + spin (s i) /
        ((side m : ℝ) * Real.sin (Real.pi / side m * (((i.val : ℝ) - j.val + 1/2)))) :
        Matrix (Fin (L-1)) (Fin (L-1)) ℝ).det) / (4 * 2^(L-1))
  ∀ L j : ℕ, 0 < L → L + j ≤ side m →
    |B (L+j) - B L - B j| ≤ Real.log (4 * (L:ℝ))

/-- A single finite interval per precision, without a limit in the algorithmic task. -/
def H3 : Prop :=
  ∃ a : ℕ → ℤ, Nonempty (Turing.TM2ComputableInPolyTime unaryPrecision signedBinary a) ∧
    ∀ p : ℕ, let L : ℕ := 2^(2*p+6); let C := -(∑ s : Fin (L-1) → Bool, Real.log (Matrix.of fun i j : Fin (L-1) =>
      (if i = j then (1:ℝ) else 0) + spin (s i) /
        (Real.pi * (((i.val : ℝ) - j.val + 1/2))) :
        Matrix (Fin (L-1)) (Fin (L-1)) ℝ).det) / (4 * 2^(L-1));
      |(a p : ℝ)/2^p - C/L| ≤ (3/4 : ℝ) / 2^p

section
private theorem side_top : Tendsto (fun m => (side m : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  exact tendsto_atTop_mono (f:=fun m : ℕ => m) (fun m => by unfold side;omega) tendsto_id

private theorem kernel_limit (x : ℝ) :
    Tendsto (fun m => (side m : ℝ) * Real.sin (Real.pi / side m * x))
      atTop (𝓝 (Real.pi * x)) := by
  have ht : Tendsto (fun m => Real.pi / (side m:ℝ) * x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (a := Real.pi) side_top).mul_const x
  have hh := (Real.continuous_sinc.continuousAt.tendsto.comp ht).const_mul (Real.pi * x)
  rw [Real.sinc_zero, mul_one] at hh
  apply hh.congr'
  filter_upwards with m
  have hm : (side m : ℝ) ≠ 0 := by unfold side; positivity
  dsimp
  rw [Real.sinc_apply]
  split_ifs with hz
  · rw [hz, Real.sin_zero]
    rw [div_mul_eq_mul_div] at hz
    have := (div_eq_zero_iff.mp hz).resolve_right hm
    rw [this]; ring
  · rw [div_mul_eq_mul_div] at hz ⊢
    have h := (not_or.mp (div_eq_zero_iff.not.mp hz)).1
    rw [div_div_eq_mul_div]
    exact (mul_div_cancel₀ _ h).trans (by ring)

/-- Unrolling the cut inequality at unit length bounds each fixed length
uniformly as the circumference tends to infinity. -/
private theorem block_upper (B : ℕ → ℕ → ℝ)
    (one : ∀ m, B m 1 = 0) (zero : ∀ m, B m 0 = 0)
    (cut : ∀ m L j, 0 < L → L+j ≤ side m →
      |B m (L+j) - B m L - B m j| ≤ Real.log (4*(L:ℝ)))
    (L : ℕ) : ∀ᶠ m in atTop, B m L ≤ L * Real.log 4 := by
  filter_upwards [eventually_ge_atTop L] with m hm
  induction L with
  | zero => simp [zero]
  | succ L ih =>
    have h := cut m 1 L (by omega) (by unfold side; omega)
    rw [Nat.add_comm 1 L, one, Nat.cast_one, mul_one] at h
    rw [Nat.cast_succ]
    linarith [(abs_le.mp h).2,ih (by omega)]

/-- Logarithms of bounded sequences are bounded above. The cut bound then controls
each summand from below. This also handles the value Lean assigns to log zero. -/
private theorem log_sum_limit {ι : Type} [Fintype ι] (X : ℕ → ι → ℝ) (Y : ι → ℝ)
    (D K : ℝ) (hd : 0 < D)
    (hb : ∀ᶠ m in atTop, -(∑ i, Real.log (X m i)) / D ≤ K)
    (ht : ∀ i, Tendsto (fun m => X m i) atTop (𝓝 (Y i))) :
    Tendsto (fun m => -(∑ i, Real.log (X m i))/D) atTop (𝓝 (-(∑ i, Real.log (Y i))/D)) := by
  classical
  have bound (i : ι) : ∃ b, ∀ m, Real.log (X m i) ≤ b := by
    obtain ⟨b,h⟩ := (ht i).abs.bddAbove_range
    refine ⟨b,fun m => ?_⟩
    rw [← Real.log_abs]
    exact (Real.log_le_self (abs_nonneg _)).trans (h (Set.mem_range_self m))
  choose b h using bound
  apply Tendsto.div_const
  apply Tendsto.neg
  apply tendsto_finsetSum
  intro i hi
  by_cases h0 : Y i = 0
  · let T := -(K * D) - ∑ j ∈ univ.erase i, b j
    have hu := (ht i).abs
    rw [h0,abs_zero] at hu
    apply tendsto_const_nhds.congr'
    filter_upwards [hb, hu.eventually_lt_const (Real.exp_pos T)] with m hm he
    rw [h0]
    have : X m i = 0 := by
      by_contra hn
      have hz : Real.log (X m i) < T := by
        rw [← Real.log_abs, ← Real.exp_lt_exp, Real.exp_log (abs_pos.mpr hn)]
        exact he
      have hs := sum_le_sum (s:=univ.erase i) (fun j _ => h j m)
      rw [div_le_iff₀ hd, ← sum_erase_add _ _ hi] at hm
      unfold T at hz
      linarith
    rw [this]
  · exact (Real.continuousAt_log h0).tendsto.comp (ht i)

private theorem local_limits (h : H2) (L : ℕ) :
    Tendsto (fun m => -(∑ s : Fin (L-1) → Bool, Real.log (Matrix.of fun i j : Fin (L-1) =>
      (if i = j then (1:ℝ) else 0) + spin (s i) /
        ((side m : ℝ) * Real.sin (Real.pi / side m * (((i.val : ℝ) - j.val + 1/2)))) :
        Matrix (Fin (L-1)) (Fin (L-1)) ℝ).det) / (4 * 2^(L-1))) atTop (𝓝 (-(∑ s : Fin (L-1) → Bool, Real.log (Matrix.of fun i j : Fin (L-1) =>
      (if i = j then (1:ℝ) else 0) + spin (s i) /
        (Real.pi * (((i.val : ℝ) - j.val + 1/2))) :
        Matrix (Fin (L-1)) (Fin (L-1)) ℝ).det) / (4 * 2^(L-1)))) := by
  let A := fun (m : ℕ) (s : Fin (L-1) → Bool) => (Matrix.of fun i j : Fin (L-1) =>
      (if i = j then (1:ℝ) else 0) + spin (s i) /
        ((side m : ℝ) * Real.sin (Real.pi / side m * (((i.val : ℝ) - j.val + 1/2)))) :
        Matrix (Fin (L-1)) (Fin (L-1)) ℝ)
  let Z := fun (s : Fin (L-1) → Bool) => (Matrix.of fun i j : Fin (L-1) =>
      (if i = j then (1:ℝ) else 0) + spin (s i) /
        (Real.pi * (((i.val : ℝ) - j.val + 1/2))) :
        Matrix (Fin (L-1)) (Fin (L-1)) ℝ)
  change Tendsto (fun m => -(∑ s, Real.log (A m s).det) / _) _ (𝓝 (-(∑ s, Real.log (Z s).det) / _))
  let B := fun (m L : ℕ) => -(∑ s : Fin (L-1) → Bool, Real.log (Matrix.of fun i j : Fin (L-1) =>
      (if i = j then (1:ℝ) else 0) + spin (s i) /
        ((side m : ℝ) * Real.sin (Real.pi / side m * (((i.val : ℝ) - j.val + 1/2)))) :
        Matrix (Fin (L-1)) (Fin (L-1)) ℝ).det) / (4 * 2^(L-1))
  have one (m : ℕ) : B m 1 = 0 := by simp [B]
  have zero (m : ℕ) : B m 0 = 0 := by simp [B]
  apply log_sum_limit (fun m s => (A m s).det) (fun s => (Z s).det)
    (4 * 2^(L-1)) _ (by positivity) (block_upper B one zero h L)
  intro s
  have det : Continuous (fun X : Matrix (Fin (L-1)) (Fin (L-1)) ℝ => X.det) :=
    continuous_id.matrix_det
  apply (det.tendsto (Z s)).comp (f:=fun m => A m s)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_const_nhds.add
  apply tendsto_const_nhds.div
  · exact kernel_limit _
  · have ht : (i.val:ℝ) - j.val + 1/2 ≠ 0 := by
      rcases lt_or_ge i.val j.val with hlt|hge
      · have : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
        linarith
      · linarith [show (j.val:ℝ) ≤ i.val by exact_mod_cast hge]
    exact mul_ne_zero Real.pi_ne_zero ht

private theorem tiles (b : ℕ → ℝ) (N L : ℕ) (D : ℝ)
    (hcut : ∀ j, L+j ≤ N → |b (L+j) - b L - b j| ≤ D) (q r : ℕ)
    (h : r + L*q ≤ N) :
    |b (r + L*q) - q*b L - b r| ≤ q * D := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ] at h ⊢
    have hi := ih (by omega)
    rw [show r + (L*q+L) = L + (r+L*q) by omega, Nat.cast_succ]
    have hc := hcut (r+L*q) (by omega)
    rw [abs_le] at hi hc ⊢
    constructor <;> linarith

private theorem approx (B : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (he : ∀ m, meanFreeEnergy (side m) = B m (side m) - Real.log 2 / 4)
    (hc : ∀ m L j, 0 < L → L+j ≤ side m →
      |B m (L+j) - B m L - B m j| ≤ Real.log (4*(L:ℝ)))
    (ht : ∀ L, Tendsto (fun m => B m L) atTop (𝓝 (C L))) (L : ℕ) (hL : 0 < L) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 (Real.log (4*(L:ℝ))/L)) ∧
      ∀ m, |density m - C L/L| ≤ f m := by
  let t := C L / L
  let d := Real.log (4*(L:ℝ))
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hd : 0 ≤ d := by
    apply Real.log_nonneg
    have h : (1:ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hu (r : Fin L) : ∃ K : ℝ, ∀ m, |B m r - Real.log 2 / 4 - (r.val:ℝ)*t| ≤ K := by
    obtain ⟨K,hK⟩ := (((ht r).sub_const (Real.log 2/4)).sub_const ((r.val:ℝ)*t)).abs.bddAbove_range
    exact ⟨K,fun m => hK (Set.mem_range_self m)⟩
  choose K hK using hu
  obtain ⟨D,hD⟩ := Finite.exists_le K
  refine ⟨fun m => (d + |B m L - C L|)/L + D / side m, ?_, ?_⟩
  · have lim := ((tendsto_const_nhds (x:=d)).add ((ht L).sub_const (C L)).abs).div_const (L:ℝ)
    simpa [d] using lim.add ((tendsto_const_nhds (x:=D)).div_atTop side_top)
  intro m
  let N := side m
  let r := N % L
  let q := N / L
  have hn : (0:ℝ) < N := by unfold N side; positivity
  have eq : r + L*q = N := Nat.mod_add_div N L
  have eq' : (r:ℝ) + (L:ℝ)*q = N := by exact_mod_cast eq
  have htiles := tiles (B m) N L d (fun j h => hc m L j hL h) q r eq.le
  rw [eq] at htiles
  let u : Fin L := ⟨r,Nat.mod_lt N hL⟩
  have hrem : |B m r - Real.log 2 / 4 - (r:ℝ)*t| ≤ D := (hK u m).trans (hD u)
  have hratio : (q:ℝ) ≤ (N:ℝ)/L := (le_div_iff₀ hl).mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) r])
  have hq : |(q:ℝ) * (B m L - C L)| ≤ (q:ℝ) * |B m L - C L| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
  have et : (N:ℝ)*t = (r:ℝ)*t + q*C L := by
    rw [← eq', add_mul, mul_comm (L:ℝ), mul_assoc]
    unfold t
    rw [mul_div_cancel₀ _ hl.ne']
  unfold density
  rw [he]
  change |(B m N - Real.log 2/4)/(N:ℝ) - t| ≤ (d + |B m L - C L|)/L + D/N
  rw [div_sub' hn.ne',abs_div,abs_of_pos hn]
  apply (div_le_iff₀ hn).mpr
  rw [add_mul, div_mul_cancel₀ _ hn.ne']
  rw [show (d + |B m L - C L|) / L * N = ((N:ℝ)/L) * (d + |B m L - C L|) by ring]
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_right hratio
    (add_nonneg hd (abs_nonneg (B m L - C L)))) D)
  rw [abs_le] at htiles hrem hq ⊢
  constructor <;> linarith

private theorem dyadic_cost (p : ℕ) :
    Real.log (4 * (↑(2^(2*p+6) : ℕ) : ℝ)) / ↑(2^(2*p+6) : ℕ) ≤ (1/4:ℝ)/2^p := by
  push_cast
  rw [show (4:ℝ) * 2^(2*p+6) = 2^(2*p+8) by rw [show 2*p+8 = 2*p+6+2 by omega,pow_add];ring,
    Real.log_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [show (2:ℝ)^(2*p+6) = (2:ℝ)^p * 2^p * 64 by rw [pow_add,two_mul,pow_add];norm_num]
  rw [show (1/4:ℝ)*(2^p*2^p*64) = (16*2^p)*2^p by ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hp : (p:ℝ)+1 ≤ 2^p := by exact_mod_cast Nat.lt_two_pow_self (n:=p)
  push_cast
  nlinarith [Real.log_two_lt_d9]

private theorem convergence (B : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (he : ∀ m, meanFreeEnergy (side m) = B m (side m) - Real.log 2 / 4)
    (hc : ∀ m L j, 0 < L → L+j ≤ side m →
      |B m (L+j) - B m L - B m j| ≤ Real.log (4*(L:ℝ)))
    (ht : ∀ L, Tendsto (fun m => B m L) atTop (𝓝 (C L))) :
    ∃ v, Tendsto density atTop (𝓝 v) ∧ ∀ p : ℕ,
      |v - C (2^(2*p+6)) / (↑(2^(2*p+6) : ℕ) : ℝ)| ≤ (1/4 : ℝ) / 2^p := by
  have h : CauchySeq density := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have small : Tendsto (fun p : ℕ => (1/4:ℝ)/2^p) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨p,hp⟩ := (small.eventually (gt_mem_nhds (half_pos hε))).exists
    obtain ⟨f,hf,hb⟩ := approx B C he hc ht (2^(2*p+6)) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.eventually
      (gt_mem_nhds (lt_of_le_of_lt (dyadic_cost p) hp)))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    apply lt_of_le_of_lt (abs_sub_le _ (C (2^(2*p+6)) / (↑(2^(2*p+6) : ℕ) : ℝ)) _)
    rw [abs_sub_comm _ (density n)]
    exact (add_lt_add ((hb m).trans_lt (hN m hm)) ((hb n).trans_lt (hN n hn))).trans_eq
      (add_halves ε)
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete h
  refine ⟨v,hv,fun p => ?_⟩
  obtain ⟨f,hf,hb⟩ := approx B C he hc ht (2^(2*p+6)) (by positivity)
  exact (le_of_tendsto_of_tendsto (hv.sub_const _).abs hf (Eventually.of_forall hb)).trans
    (dyadic_cost p)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_460013.main := by
  rintro ⟨hpos,he⟩ hcut ⟨a,ha,happrox⟩
  let B := fun (m L : ℕ) => -(∑ s : Fin (L-1) → Bool, Real.log (Matrix.of fun i j : Fin (L-1) =>
      (if i = j then (1:ℝ) else 0) + spin (s i) /
        ((side m : ℝ) * Real.sin (Real.pi / side m * (((i.val : ℝ) - j.val + 1/2)))) :
        Matrix (Fin (L-1)) (Fin (L-1)) ℝ).det) / (4 * 2^(L-1))
  let C := fun (L : ℕ) => -(∑ s : Fin (L-1) → Bool, Real.log (Matrix.of fun i j : Fin (L-1) =>
      (if i = j then (1:ℝ) else 0) + spin (s i) /
        (Real.pi * (((i.val : ℝ) - j.val + 1/2))) :
        Matrix (Fin (L-1)) (Fin (L-1)) ℝ).det) / (4 * 2^(L-1))
  obtain ⟨v,hv,herr⟩ := convergence B C he hcut (local_limits hcut)
  refine ⟨hpos, v, ⟨a,ha,fun p => ?_⟩,hv⟩
  have hp : |(a p : ℝ)/2^p - C (2^(2*p+6)) / (↑(2^(2*p+6) : ℕ) : ℝ)| ≤ (3/4 : ℝ) / 2^p :=
    happrox p
  apply le_trans (abs_sub_le _ _ _)
  have := (add_le_add hp ((abs_sub_comm _ _).le.trans (herr p)))
  exact this.trans (by rw [← add_div]; norm_num)

end
end OMA.R_mo_460013_R2
