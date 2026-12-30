import OMAReductions.R_mo_483679_R1_H1_R1
import Mathlib

/-!
# Hamilton's compactness theorem for the Ricci flow

Proof of step H3. The plan:
* Shi's derivative estimates on orthonormal frames (namespace `ShiEstimate`),
  copied from `proofs/mo-483679.R1.H1.R1.H2.lean`;
* normal charts of one fixed radius, built by a frame flow, with uniform bounds for all derivatives
  of the metrics in space and time (`H3.charts`);
* the midpoint condition makes the charts injective, the diameter bound gives a finite atlas whose
  size does not depend on the manifold (`H3.ua_ex`);
* chart codes of a subsequence are interpolated by one smooth family (`H3.lm_ex`), and the implicit
  function theorem gives the diffeomorphisms (`H3.Lm.mdl`);
* the limit metrics solve the flow equation (`H3.Lim.flow`), and all derivatives converge
  (`H3.Lim.conv`).
-/

noncomputable section

namespace ShiEstimate

open Set

universe u
variable {ι : Type} [Fintype ι] {A : Type u} [CommRing A] [Algebra ℝ A]

abbrev Four (ι : Type) := ι × ι × ι × ι

def words (ι : Type) : ℕ → Type
  | 0 => Four ι
  | n + 1 => ι × words ι n

instance wordsFinite (ι : Type) [Fintype ι] : (n : ℕ) → Fintype (words ι n)
  | 0 => inferInstanceAs (Fintype (Four ι))
  | n + 1 => @instFintypeProd ι (words ι n) _ (wordsFinite ι n)

def asTuple (r : ι → ι → ι → ι → A) (w : Four ι) : A := r w.1 w.2.1 w.2.2.1 w.2.2.2

structure Frame (ι : Type) [Fintype ι] (A : Type u) [CommRing A] [Algebra ℝ A] where
  X : ι → Derivation ℝ A A
  T : Derivation ℝ A A
  V : ι → ι → Derivation ℝ A A
  τ : A
  r : ι → ι → ι → ι → A
  s : ι → ι → A
  p : ι → ι → ι → A
  Xτ : ∀ i, X i τ = 0
  Tτ : T τ = 1
  XX : ∀ i j f, X i (X j f) - X j (X i f) = ∑ u, ∑ v, r i j u v * V u v f
  TX : ∀ i f, T (X i f) - X i (T f) =
    (∑ j, s i j * X j f) + ∑ u, ∑ v, p i u v * V u v f
  VX : ∀ u v i f, V u v (X i f) - X i (V u v f) ∈
    Submodule.span ℝ (range fun j ↦ X j f)
  Vr : ∀ a b i j u v, V a b (r i j u v) ∈ Submodule.span ℝ (range (asTuple r))
  trace_eq : ∀ i j, s i j = ∑ k, r k i k j
  pair_symm : ∀ i j u v, r i j u v = r u v i j
  p_skew : ∀ i j k, p i j k = -p i k j
  bianchi : ∀ k i j u v, X k (r i j u v) = X i (r k j u v) - X j (r k i u v)
  mixed : ∀ i j k, p i j k - p j i k = X j (s i k) - X i (s j k)
  evolution : ∀ i j u v, T (r i j u v) =
    (∑ k, (s i k * r k j u v + s j k * r i k u v)) + (X i (p j u v) - X j (p i u v))

namespace Frame

variable (D : Frame ι A)

theorem s_symm (i j : ι) : D.s i j = D.s j i := by
  rw [D.trace_eq i, D.trace_eq j]
  exact Finset.sum_congr rfl fun k _ ↦ D.pair_symm k i k j

theorem p_formula (i u v : ι) :
    D.p i u v = D.X u (D.s i v) - D.X v (D.s i u) := by
  have h₁ := D.mixed i u v
  have h₂ := D.mixed u v i
  have h₃ := D.mixed v i u
  rw [D.s_symm v i, D.s_symm u i] at h₂
  rw [D.s_symm v u] at h₃
  have h : (2 : ℝ) • (D.p i u v - (D.X u (D.s i v) - D.X v (D.s i u))) = 0 := by
    rw [two_smul]
    linear_combination h₁ - h₂ + h₃ + D.p_skew i u v + D.p_skew u i v - D.p_skew v i u
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (by norm_num))

theorem divergence (i u v : ι) : D.p i u v = ∑ k, D.X k (D.r k i u v) := by
  rw [D.p_formula, D.s_symm i v, D.s_symm i u, D.trace_eq, D.trace_eq, map_sum, map_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [D.pair_symm k i u v, D.bianchi k u v k i]

def jet : (m : ℕ) → words ι m → A
  | 0 => asTuple D.r
  | m + 1 => fun w ↦ D.X w.1 (jet m w.2)

def W (m : ℕ) : Submodule ℝ A := Submodule.span ℝ (range (D.jet m))

def Q (m : ℕ) : Submodule ℝ A :=
  Submodule.span ℝ {h | ∃ i j, i + j = m ∧ ∃ f ∈ D.W i, ∃ g ∈ D.W j, h = f * g}

def L (f : A) : A := D.T f - ∑ i, D.X i (D.X i f)
theorem jet_mem (m : ℕ) (w : words ι m) : D.jet m w ∈ D.W m :=
  Submodule.subset_span ⟨w, rfl⟩

theorem r_mem (i j u v : ι) : D.r i j u v ∈ D.W 0 :=
  D.jet_mem 0 (i, j, u, v)

theorem s_mem (i j : ι) : D.s i j ∈ D.W 0 := by
  rw [D.trace_eq]
  exact (D.W 0).sum_mem fun k _ ↦ D.r_mem k i k j

theorem X_mem (i : ι) {m : ℕ} {f : A} (hf : f ∈ D.W m) :
    D.X i f ∈ D.W (m + 1) := by
  unfold W at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w, rfl⟩ := hf
    exact D.jet_mem (m + 1) (i, w)
  | zero => simp
  | add _ _ _ _ x y => rw [map_add]; exact Submodule.add_mem _ x y
  | smul c _ _ x => rw [Derivation.map_smul]; exact Submodule.smul_mem _ c x

theorem p_mem (i u v : ι) : D.p i u v ∈ D.W 1 := by
  rw [D.divergence]
  exact (D.W 1).sum_mem fun k _ ↦ D.X_mem k (D.r_mem k i u v)

theorem V_jet_mem (a b : ι) (m : ℕ) (w : words ι m) : D.V a b (D.jet m w) ∈ D.W m := by
  induction m with
  | zero =>
    obtain ⟨i, j, u, v⟩ := w
    exact D.Vr a b i j u v
  | succ m ih =>
    obtain ⟨i, w⟩ := w
    have he : Submodule.span ℝ (range fun j ↦ D.X j (D.jet m w)) ≤ D.W (m + 1) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact D.X_mem j (D.jet_mem m w)
    have hv := (D.W (m + 1)).add_mem (he (D.VX a b i (D.jet m w))) (D.X_mem i (ih w))
    rw [sub_add_cancel] at hv
    exact hv

theorem V_mem (a b : ι) {m : ℕ} {f : A} (hf : f ∈ D.W m) : D.V a b f ∈ D.W m := by
  unfold W at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w, rfl⟩ := hf
    exact D.V_jet_mem a b m w
  | zero => simp
  | add _ _ _ _ x y => rw [map_add]; exact Submodule.add_mem _ x y
  | smul c _ _ x => rw [Derivation.map_smul]; exact Submodule.smul_mem _ c x

theorem mul_mem {i j m : ℕ} (h : i + j = m) {f g : A} (hf : f ∈ D.W i) (hg : g ∈ D.W j) :
    f * g ∈ D.Q m :=
  Submodule.subset_span ⟨i, j, h, f, hf, g, hg, rfl⟩

theorem X_quad (a : ι) {m : ℕ} {h : A} (hh : h ∈ D.Q m) : D.X a h ∈ D.Q (m + 1) := by
  unfold Q at hh
  induction hh using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨i, j, rfl, f, hf, g, hg, rfl⟩ := hh
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Submodule.add_mem _ (D.mul_mem (by omega) hf (D.X_mem a hg))
      (D.mul_mem (by omega) hg (D.X_mem a hf))
  | zero => simp
  | add _ _ _ _ x y => rw [map_add]; exact Submodule.add_mem _ x y
  | smul c _ _ x => rw [Derivation.map_smul]; exact Submodule.smul_mem _ c x
theorem XX_mem (i j : ι) {m : ℕ} {f : A} (hf : f ∈ D.W m) :
    D.X i (D.X j f) - D.X j (D.X i f) ∈ D.Q m := by
  rw [D.XX]
  exact Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun v _ ↦
    D.mul_mem (zero_add m) (D.r_mem i j u v) (D.V_mem u v hf)

theorem TX_mem (i : ι) {m : ℕ} {f : A} (hf : f ∈ D.W m) :
    D.T (D.X i f) - D.X i (D.T f) ∈ D.Q (m + 1) := by
  rw [D.TX]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ ↦ ?_)
    (Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun v _ ↦ ?_)
  · exact D.mul_mem (zero_add _) (D.s_mem i j) (D.X_mem j hf)
  · exact D.mul_mem (add_comm _ _) (D.p_mem i u v) (D.V_mem u v hf)

theorem heat_r (i j u v : ι) :
    D.L (D.r i j u v) =
    (∑ k, (D.s i k * D.r k j u v + D.s j k * D.r i k u v)) +
      ∑ k, ((D.X i (D.X k (D.r k j u v)) - D.X k (D.X i (D.r k j u v))) -
        (D.X j (D.X k (D.r k i u v)) - D.X k (D.X j (D.r k i u v)))) := by
  rw [L, D.evolution, D.divergence, D.divergence, map_sum, map_sum, add_sub_assoc,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [D.bianchi k i j u v, map_sub]
  abel

theorem heat_r_mem (i j u v : ι) : D.L (D.r i j u v) ∈ D.Q 0 := by
  rw [D.heat_r]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun k _ ↦ ?_)
    (Submodule.sum_mem _ fun k _ ↦ ?_)
  · exact Submodule.add_mem _ (D.mul_mem (i := 0) (j := 0) rfl (D.s_mem i k) (D.r_mem k j u v))
      (D.mul_mem (i := 0) (j := 0) rfl (D.s_mem j k) (D.r_mem i k u v))
  · exact Submodule.sub_mem _ (D.XX_mem i k (D.r_mem k j u v))
      (D.XX_mem j k (D.r_mem k i u v))

theorem heat_X (i : ι) (f : A) :
    D.L (D.X i f) =
      D.X i (D.L f) + (D.T (D.X i f) - D.X i (D.T f)) +
        ∑ k, (D.X k (D.X i (D.X k f) - D.X k (D.X i f)) +
          (D.X i (D.X k (D.X k f)) - D.X k (D.X i (D.X k f)))) := by
  have h : ∀ k, D.X k (D.X i (D.X k f) - D.X k (D.X i f)) +
      (D.X i (D.X k (D.X k f)) - D.X k (D.X i (D.X k f))) =
      D.X i (D.X k (D.X k f)) - D.X k (D.X k (D.X i f)) := by
    intro k
    rw [map_sub]
    abel
  rw [L, L, map_sub, map_sum]
  simp only [h, Finset.sum_sub_distrib]
  abel

theorem heat_jet_mem (m : ℕ) (w : words ι m) : D.L (D.jet m w) ∈ D.Q m := by
  induction m with
  | zero =>
    obtain ⟨i, j, u, v⟩ := w
    exact D.heat_r_mem i j u v
  | succ m ih =>
    obtain ⟨i, w⟩ := w
    rw [jet, D.heat_X]
    refine Submodule.add_mem _ (Submodule.add_mem _ (D.X_quad i (ih w))
      (D.TX_mem i (D.jet_mem m w))) (Submodule.sum_mem _ fun k _ ↦ ?_)
    exact Submodule.add_mem _ (D.X_quad k (D.XX_mem i k (D.jet_mem m w)))
      (D.XX_mem i k (D.X_mem k (D.jet_mem m w)))
theorem L_add (f g : A) : D.L (f + g) = D.L f + D.L g := by
  simp only [L, map_add, Finset.sum_add_distrib]
  abel

theorem L_sub (f g : A) : D.L (f - g) = D.L f - D.L g := by
  simp only [L, map_sub, Finset.sum_sub_distrib]
  abel

theorem L_smul (c : ℝ) (f : A) : D.L (c • f) = c • D.L f := by
  simp only [L, Derivation.map_smul, smul_sub, Finset.smul_sum]

theorem L_τ : D.L D.τ = 1 := by simp [L, D.Tτ, D.Xτ]

theorem L_pow_mul (m : ℕ) (f : A) :
    D.L (D.τ ^ (m + 1) * f) = D.τ ^ (m + 1) * D.L f + (m + 1 : A) * D.τ ^ m * f := by
  have h (i : ι) : D.X i (D.τ ^ (m + 1)) = 0 := by
    simp [Derivation.leibniz_pow, D.Xτ]
  have h' (i : ι) (g : A) : D.X i (D.τ ^ (m + 1) * g) = D.τ ^ (m + 1) * D.X i g := by
    rw [Derivation.leibniz, h, smul_zero, add_zero, smul_eq_mul]
  simp only [L, h', Derivation.leibniz, Derivation.leibniz_pow, D.Tτ, smul_eq_mul,
    mul_one, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_sub,
    Finset.mul_sum]
  ring

theorem heat_mem (m : ℕ) {f : A} (hf : f ∈ D.W m) : D.L f ∈ D.Q m := by
  unfold W at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w, rfl⟩ := hf
    exact D.heat_jet_mem m w
  | zero => simp [L]
  | add _ _ _ _ x y => rw [D.L_add]; exact Submodule.add_mem _ x y
  | smul c _ _ x => rw [D.L_smul]; exact Submodule.smul_mem _ c x

theorem L_sum {α : Type} [Fintype α] (f : α → A) :
    D.L (∑ i, f i) = ∑ i, D.L (f i) := by
  simp only [L, map_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

theorem L_sq (f : A) : D.L (f ^ 2) = 2 * f * D.L f - 2 * ∑ i, (D.X i f) ^ 2 := by
  have h (Y : Derivation ℝ A A) : Y (f ^ 2) = 2 * f * Y f := by
    rw [pow_two, Derivation.leibniz, smul_eq_mul]
    ring
  have h' (i : ι) : D.X i (D.X i (f ^ 2)) =
      2 * f * D.X i (D.X i f) + 2 * (D.X i f) ^ 2 := by
    rw [h, mul_assoc, two_mul, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  simp only [L, h', h D.T, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

def energy (m : ℕ) : A := ∑ w, (D.jet m w) ^ 2

theorem energy_succ (m : ℕ) :
    D.energy (m + 1) = ∑ w, ∑ i, (D.X i (D.jet m w)) ^ 2 := by
  change (∑ w : ι × words ι m, (D.X w.1 (D.jet m w.2)) ^ 2) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem L_energy (m : ℕ) :
    D.L (D.energy m) =
      (∑ w, 2 * D.jet m w * D.L (D.jet m w)) - 2 * D.energy (m + 1) := by
  rw [D.energy_succ, energy, D.L_sum]
  simp only [D.L_sq, Finset.sum_sub_distrib, ← Finset.mul_sum]

abbrev Val (A : Type u) [CommRing A] [Algebra ℝ A] := A →ₐ[ℝ] ℝ

theorem energy_nonneg (m : ℕ) (z : Val A) : 0 ≤ z (D.energy m) := by
  simp only [energy, map_sum, map_pow]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem jet_sq_le (m : ℕ) (w : words ι m) (z : Val A) :
    z (D.jet m w) ^ 2 ≤ z (D.energy m) := by
  simp only [energy, map_sum, map_pow]
  exact Finset.single_le_sum (f := fun i ↦ z (D.jet m i) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w)

def controlled (P : ℝ → Val A → Prop) (u v : ℝ → Val A → ℝ) (f : A) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K z, P K z → u K z * z f ^ 2 ≤ C * v K z

theorem span_control {P : ℝ → Val A → Prop} {u v : ℝ → Val A → ℝ}
    (hu : ∀ K z, P K z → 0 ≤ u K z) {S : Set A} (h : ∀ f ∈ S, controlled P u v f)
    {f : A} (hf : f ∈ Submodule.span ℝ S) : controlled P u v f := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact h f hf
  | zero => exact ⟨0, le_rfl, by simp⟩
  | add f g _ _ x y =>
    obtain ⟨C, hC, hf⟩ := x
    obtain ⟨B, hB, hg⟩ := y
    refine ⟨2 * (C + B), by positivity, fun K z hz ↦ ?_⟩
    rw [map_add]
    have hsum : (z f + z g) ^ 2 ≤ 2 * (z f ^ 2 + z g ^ 2) := by
      nlinarith [sq_nonneg (z f - z g)]
    linarith only [mul_le_mul_of_nonneg_left hsum (hu K z hz), hf K z hz, hg K z hz]
  | smul c f _ x =>
    obtain ⟨C, hC, hf⟩ := x
    refine ⟨c ^ 2 * C, by positivity, fun K z hz ↦ ?_⟩
    rw [map_smul, smul_eq_mul, mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (hf K z hz) (sq_nonneg c)]

structure Bounds (K a b : ℝ) (σ : Set (Val A)) : Prop where
  K0 : 0 ≤ K
  τ0 : ∀ z ∈ σ, 0 ≤ z D.τ
  time : ∀ z ∈ σ, K * z D.τ ≤ a
  base : ∀ z ∈ σ, z (D.energy 0) ≤ b * K ^ 2
  mp : ∀ f : A, ∀ z ∈ σ, ∃ y ∈ σ, z f ≤ y f ∧ (y D.τ = 0 ∨ 0 ≤ y (D.L f))

def point (a b K : ℝ) (z : Val A) : Prop := ∃ σ, D.Bounds K a b σ ∧ z ∈ σ

def Y (m : ℕ) (z : Val A) := z D.τ ^ m * z (D.energy m)

variable {a b K : ℝ} {z : Val A}

theorem point.nonneg (h : D.point a b K z) : 0 ≤ K ∧ 0 ≤ z D.τ := by
  obtain ⟨_, H, hz⟩ := h
  exact ⟨H.K0, H.τ0 z hz⟩

theorem Y_nonneg (m : ℕ) (hz : 0 ≤ z D.τ) : 0 ≤ D.Y m z :=
  mul_nonneg (pow_nonneg hz _) (D.energy_nonneg _ _)

def bounded (a b : ℝ) (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K z, D.point a b K z → D.Y m z ≤ C * K ^ 2

theorem bounded_zero (hb : 0 ≤ b) : D.bounded a b 0 := by
  refine ⟨b, hb, ?_⟩
  rintro K z ⟨σ, h, hz⟩
  simpa [Y] using h.base z hz

theorem w_control (m : ℕ) {v : ℝ → Val A → ℝ}
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ K z, D.point a b K z → D.Y m z ≤ C * v K z)
    {f : A} (hf : f ∈ D.W m) :
    controlled (D.point a b) (fun _ z ↦ z D.τ ^ m) v f := by
  obtain ⟨C, hC, h⟩ := h
  refine span_control (fun K z hz ↦ pow_nonneg (point.nonneg D hz).2 _) ?_ hf
  rintro _ ⟨w, rfl⟩
  refine ⟨C, hC, fun K z hz ↦ le_trans ?_ (h K z hz)⟩
  exact mul_le_mul_of_nonneg_left (D.jet_sq_le m w z) (pow_nonneg (point.nonneg D hz).2 _)
def Qmajor (m : ℕ) (K : ℝ) (z : Val A) := K ^ 2 * (K ^ 2 + D.Y m z)

theorem prod_control {i j m : ℕ} (hi : D.bounded a b i)
    (hj : j = m ∨ D.bounded a b j) (he : i + j = m) {f g : A}
    (hf : f ∈ D.W i) (hg : g ∈ D.W j) :
    controlled (D.point a b) (fun _ z ↦ z D.τ ^ m) (D.Qmajor m) (f * g) := by
  obtain ⟨C, hC, hC'⟩ := D.w_control (v := fun K _ ↦ K ^ 2) i hi hf
  have h : ∃ B : ℝ, 0 ≤ B ∧ ∀ K z, D.point a b K z → D.Y j z ≤ B * (K ^ 2 + D.Y m z) := by
    rcases hj with rfl | ⟨B, hB, hB'⟩
    · exact ⟨1, zero_le_one, fun K z _ ↦ by linarith [sq_nonneg K]⟩
    · refine ⟨B, hB, fun K z hz ↦ le_trans (hB' K z hz) ?_⟩
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (D.Y_nonneg m (point.nonneg D hz).2)) hB
  obtain ⟨B, hB, hB'⟩ :=
    D.w_control (v := fun K z ↦ K ^ 2 + D.Y m z) j h hg
  refine ⟨C * B, by positivity, fun K z hz ↦ ?_⟩
  have ht := (point.nonneg D hz).2
  dsimp only
  rw [map_mul, mul_pow, ← he, pow_add, Qmajor, he]
  convert mul_le_mul (hC' K z hz) (hB' K z hz)
      (mul_nonneg (pow_nonneg ht j) (sq_nonneg (z g))) (mul_nonneg hC (sq_nonneg K)) using 1 <;> first | rfl | ring

theorem quad_control {m : ℕ} (hb : 0 ≤ b) (H : ∀ i < m, D.bounded a b i)
    {q : A} (hq : q ∈ D.Q m) :
    controlled (D.point a b) (fun _ z ↦ z D.τ ^ m) (D.Qmajor m) q := by
  refine span_control (fun K z hz ↦ pow_nonneg (point.nonneg D hz).2 _) ?_ hq
  rintro _ ⟨i, j, he, f, hf, g, hg, rfl⟩
  by_cases hi : i < m
  · exact D.prod_control (H i hi) (or_iff_not_imp_left.mpr fun h ↦ H j (by omega)) he hf hg
  · have hj : j = 0 := by omega
    rw [mul_comm]
    exact D.prod_control (hj.symm ▸ D.bounded_zero hb) (Or.inl (by omega))
      (by omega) hg hf

theorem young_scaled {x y t v c k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) (hv : t * x ^ 2 ≤ v)
    (h : t * y ^ 2 ≤ c * (k ^ 2 * v)) :
    t * (2 * x * y) ≤ (c + 1) * k * v := by
  rcases hk.eq_or_lt with rfl | hk
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero] at h ⊢
    rcases (mul_eq_zero.mp (le_antisymm h (mul_nonneg ht (sq_nonneg y)))) with rfl | hy
    · simp
    · simp [sq_eq_zero_iff.mp hy]
  apply le_of_mul_le_mul_left _ hk
  linarith only [h, mul_le_mul_of_nonneg_left hv (sq_nonneg k),
    mul_nonneg ht (sq_nonneg (k * x - y))]

theorem reaction_bound {m : ℕ} (hb : 0 ≤ b) (H : ∀ i < m, D.bounded a b i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K z, D.point a b K z →
      z D.τ ^ m * z (D.L (D.energy m)) ≤
        C * K * (K ^ 2 + D.Y m z) - 2 * z D.τ ^ m * z (D.energy (m + 1)) := by
  have h (w : words ι m) := D.quad_control hb H (D.heat_jet_mem m w)
  unfold controlled at h
  choose c hc h' using h
  refine ⟨∑ w, (c w + 1), Finset.sum_nonneg fun i _ ↦ add_nonneg (hc i) zero_le_one, ?_⟩
  intro K z hz
  obtain ⟨hK, ht⟩ := point.nonneg D hz
  rw [D.L_energy, map_sub, map_sum, map_mul, map_ofNat, mul_sub, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_mul, ← mul_assoc _ (2 : ℝ), mul_comm _ (2 : ℝ)]
  refine sub_le_sub ?_ le_rfl
  refine Finset.sum_le_sum fun w _ ↦ ?_
  simp only [map_mul, map_ofNat]
  exact young_scaled (pow_nonneg ht m) hK
    ((mul_le_mul_of_nonneg_left (D.jet_sq_le m w z) (pow_nonneg ht _)).trans
      (le_add_of_nonneg_left (sq_nonneg K))) (h' w K z hz)
theorem comparison {σ : Set (Val A)} (hσ : D.Bounds K a b σ) (f : A) (B C : ℝ)
    (hB : ∀ z ∈ σ, z D.τ = 0 → z f ≤ B)
    (hC : ∀ z ∈ σ, z (D.L f) ≤ C) (hz : z ∈ σ) :
    z f ≤ B + C * z D.τ := by
  by_contra! h
  have ht : 0 < z D.τ := (hσ.τ0 z hz).lt_of_ne fun e ↦ by
    have := hB z hz e.symm
    rw [← e] at h
    linarith
  let ε := (z f - (B + C * z D.τ)) / (2 * z D.τ)
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨y, hy, hl, hp⟩ := hσ.mp (f - (C + ε) • D.τ) z hz
  rw [map_sub, map_smul, smul_eq_mul, map_sub, map_smul, smul_eq_mul] at hl
  rcases hp with h0 | hg
  · have e : ε * (2 * z D.τ) = z f - (B + C * z D.τ) :=
      div_mul_cancel₀ _ (by positivity)
    rw [h0] at hl
    linarith only [hl, e, h, hB y hy h0]
  · rw [D.L_sub, D.L_smul, D.L_τ, map_sub, map_smul, map_one, smul_eq_mul] at hg
    linarith only [hg, hC y hy, he]

def potential (a b : ℝ) (m : ℕ) : Prop :=
  ∃ (f : A) (B C : ℝ), 0 ≤ B ∧ 0 ≤ C ∧ ∀ K z, D.point a b K z →
    D.Y m z ≤ z f ∧ z f ≤ B * K ^ 2 ∧
    z (D.L f) ≤ C * K ^ 3 - z D.τ ^ m * z (D.energy (m + 1))

theorem potential.bounded {m : ℕ} (h : D.potential a b m) : D.bounded a b m := by
  obtain ⟨f, B, C, hB, _, h⟩ := h
  exact ⟨B, hB, fun K z hz ↦ (h K z hz).1.trans (h K z hz).2.1⟩

theorem potential_zero (hb : 0 ≤ b) : D.potential a b 0 := by
  obtain ⟨C, hC, h⟩ := D.reaction_bound (m := 0) (a := a) hb (by simp)
  refine ⟨D.energy 0, b, C * (1 + b), hb, by positivity, fun K z hz ↦ ?_⟩
  obtain ⟨σ, hσ, hσz⟩ := hz
  have hK := hσ.K0
  have h0 := hσ.base z hσz
  have h₁ := h K z ⟨σ, hσ, hσz⟩
  simp only [Y, pow_zero, mul_one, one_mul] at h₁ ⊢
  refine ⟨le_rfl, h0, ?_⟩
  linarith only [h₁, mul_le_mul_of_nonneg_left h0 (mul_nonneg hC hK), D.energy_nonneg 1 z]

def step (m : ℕ) (α : ℝ) (f : A) := D.τ ^ (m + 1) * D.energy (m + 1) + α • f

theorem step_apply (m : ℕ) (α : ℝ) (f : A) (z : Val A) :
    z (D.step m α f) = D.Y (m + 1) z + α * z f := by
  simp [step, Y, smul_eq_mul]

theorem L_step (m : ℕ) (α : ℝ) (f : A) (z : Val A) :
    z (D.L (D.step m α f)) =
      z D.τ ^ (m + 1) * z (D.L (D.energy (m + 1))) +
      (m + 1 : ℝ) * z D.τ ^ m * z (D.energy (m + 1)) + α * z (D.L f) := by
  simp [step, L_add, L_smul, L_pow_mul, smul_eq_mul]

theorem step_ineq {m : ℕ} {f : A} {C c : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (ht : 0 ≤ z D.τ) (hT : K * z D.τ ≤ a)
    (h : z (D.L f) ≤ C * K ^ 3 - z D.τ ^ m * z (D.energy (m + 1)))
    (h' : z D.τ ^ (m + 1) * z (D.L (D.energy (m + 1))) ≤
      c * K * (K ^ 2 + D.Y (m + 1) z) - 2 * z D.τ ^ (m + 1) * z (D.energy (m + 2))) :
    let α := (m + 1 : ℝ) + c * a
    z (D.L (D.step m α f)) ≤
      (c + α * C) * K ^ 3 - z D.τ ^ (m + 1) * z (D.energy (m + 2)) := by
  intro α
  rw [D.L_step]
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ α by unfold α; positivity)
  have h₃ := mul_le_mul_of_nonneg_right hT (mul_nonneg hc
    (mul_nonneg (pow_nonneg ht m) (D.energy_nonneg (m + 1) z)))
  have h₄ := mul_nonneg (pow_nonneg ht (m + 1)) (D.energy_nonneg (m + 2) z)
  unfold α at h₁ ⊢
  unfold Y at h'
  rw [pow_succ] at h' h₄ ⊢
  linarith only [h₁, h₃, h₄, h']
theorem potential_all (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) : D.potential a b m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => exact D.potential_zero hb
    | succ m =>
      obtain ⟨f, B, C, hB, hC, h⟩ := ih m (Nat.lt_succ_self m)
      obtain ⟨c, hc, h'⟩ := D.reaction_bound (a := a) (m := m + 1) hb
        (fun i hi ↦ potential.bounded D (ih i hi))
      let α := (m + 1 : ℝ) + c * a
      let d := c + α * C
      have hα : 0 ≤ α := by unfold α; positivity
      have hd : 0 ≤ d := by unfold d; positivity
      refine ⟨D.step m α f, α * B + d * a, d, by positivity, hd, ?_⟩
      rintro K z ⟨σ, hs, hz⟩
      have ht (y : Val A) (hy : y ∈ σ) :=
        D.step_ineq hc ha (hs.τ0 y hy) (hs.time y hy)
          (h K y ⟨σ, hs, hy⟩).2.2 (h' K y ⟨σ, hs, hy⟩)
      refine ⟨?_, ?_, ht z hz⟩
      · rw [D.step_apply]
        exact le_add_of_nonneg_right (mul_nonneg hα
          ((D.Y_nonneg m (hs.τ0 z hz)).trans (h K z ⟨σ, hs, hz⟩).1))
      · have h0 (y : Val A) (hy : y ∈ σ) (he : y D.τ = 0) :
            y (D.step m α f) ≤ α * (B * K ^ 2) := by
          rw [D.step_apply, Y, he, zero_pow (Nat.succ_ne_zero m), zero_mul, zero_add]
          exact mul_le_mul_of_nonneg_left (h K y ⟨σ, hs, hy⟩).2.1 hα
        have hD (y : Val A) (hy : y ∈ σ) : y (D.L (D.step m α f)) ≤ d * K ^ 3 :=
          (ht y hy).trans (sub_le_self _ (mul_nonneg (pow_nonneg (hs.τ0 y hy) _)
            (D.energy_nonneg (m + 2) y)))
        apply le_trans (D.comparison hs _ _ _ h0 hD hz)
        linarith only [mul_le_mul_of_nonneg_left (hs.time z hz) (mul_nonneg hd (sq_nonneg K))]

theorem shi (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℝ, ∀ σ : Set (Val A), D.Bounds K a b σ →
      ∀ z ∈ σ, z D.τ ^ m * z (D.energy m) ≤ C * K ^ 2 := by
  obtain ⟨C, hC, h⟩ := potential.bounded D (D.potential_all ha hb m)
  exact ⟨C, hC, fun K σ hs z hz ↦ h K z ⟨σ, hs, hz⟩⟩

end Frame

end ShiEstimate

namespace ShiEstimate
open Set Filter Topology Manifold
open scoped ContDiff Laplacian
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/mo-461957.lean#L191-L212 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/statements/mo-461957.lean

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Bilinear (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

noncomputable def koszul (B : E → Bilinear E) (x u v w : E) : ℝ :=
  fderiv ℝ B x u v w + fderiv ℝ B x v u w - fderiv ℝ B x w u v

set_option synthInstance.maxHeartbeats 100000 in
theorem derivative_pullback_metric {B Q : E → Bilinear E} {F : E → E} {x : E}
    (hB : DifferentiableAt ℝ B x) (hQ : DifferentiableAt ℝ Q (F x))
    (hF : ContDiffAt ℝ ∞ F x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v w, Q (F y) (fderiv ℝ F y v) (fderiv ℝ F y w) = B y v w)
    (u v w : E) :
    fderiv ℝ B x u v w =
      fderiv ℝ Q (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) (fderiv ℝ F x w) +
      Q (F x) (fderiv ℝ (fderiv ℝ F) x u v) (fderiv ℝ F x w) +
      Q (F x) (fderiv ℝ F x v) (fderiv ℝ (fderiv ℝ F) x u w) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hD' (a : E) : HasFDerivAt (fun y ↦ fderiv ℝ F y a)
      ((ContinuousLinearMap.apply ℝ E a).comp (fderiv ℝ (fderiv ℝ F) x)) x :=
    (ContinuousLinearMap.apply ℝ E a).hasFDerivAt.comp x hD.hasFDerivAt
  have hF' := (hF.differentiableAt (by simp)).hasFDerivAt
  have hQ' : HasFDerivAt (fun y ↦ Q (F y))
      ((fderiv ℝ Q (F x)).comp (fderiv ℝ F x)) x :=
    HasFDerivAt.comp (g := Q) x hQ.hasFDerivAt hF'
  have hleft := ((HasFDerivAt.clm_apply (G := E) (H := E →L[ℝ] ℝ) hQ' (hD' v)).clm_apply
    (hD' w))
  have hright := (HasFDerivAt.clm_apply (G := E) (H := E →L[ℝ] ℝ)
    hB.hasFDerivAt (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have heq : (fun y ↦ Q (F y) (fderiv ℝ F y v) (fderiv ℝ F y w)) =ᶠ[𝓝 x]
      (fun y ↦ B y v w) := h.mono fun y hy ↦ hy v w
  have H := congrArg (fun L : E →L[ℝ] ℝ ↦ L u)
    ((hleft.congr_of_eventuallyEq heq.symm).unique hright)
  simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply, Function.comp_apply,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.zero_apply, zero_add, add_comm, add_left_comm] using H.symm

theorem koszul_pullback {B Q : E → Bilinear E} {F : E → E} {x : E}
    (hB : DifferentiableAt ℝ B x) (hQ : DifferentiableAt ℝ Q (F x))
    (hF : ContDiffAt ℝ ∞ F x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v w, Q (F y) (fderiv ℝ F y v) (fderiv ℝ F y w) = B y v w)
    (hs : ∀ v w, Q (F x) v w = Q (F x) w v)
    (u v w : E) :
    2 * Q (F x) (fderiv ℝ (fderiv ℝ F) x u v) (fderiv ℝ F x w) =
      koszul B x u v w -
        koszul Q (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  let L := fderiv ℝ F x
  let H := fderiv ℝ (fderiv ℝ F) x
  have h₁ := derivative_pullback_metric hB hQ hF h u v w
  have h₂ := derivative_pullback_metric hB hQ hF h v u w
  have h₃ := derivative_pullback_metric hB hQ hF h w u v
  have hsnd := hF.isSymmSndFDerivAt (by
    simp only [minSmoothness, if_pos (inferInstance : IsRCLikeNormedField ℝ)]
    exact WithTop.coe_le_coe.mpr le_top)
  change fderiv ℝ B x u v w =
    fderiv ℝ Q (F x) (L u) (L v) (L w) + Q (F x) (H u v) (L w) +
      Q (F x) (L v) (H u w) at h₁
  change fderiv ℝ B x v u w =
    fderiv ℝ Q (F x) (L v) (L u) (L w) + Q (F x) (H v u) (L w) +
      Q (F x) (L u) (H v w) at h₂
  change fderiv ℝ B x w u v =
    fderiv ℝ Q (F x) (L w) (L u) (L v) + Q (F x) (H w u) (L v) +
      Q (F x) (L u) (H w v) at h₃
  rw [show H v u = H u v from hsnd.eq v u] at h₂
  rw [show H w u = H u w from hsnd.eq w u, show H w v = H v w from hsnd.eq w v,
    hs (H u w) (L v)] at h₃
  unfold koszul
  change 2 * Q (F x) (H u v) (L w) =
    (fderiv ℝ B x u v w + fderiv ℝ B x v u w - fderiv ℝ B x w u v) -
    (fderiv ℝ Q (F x) (L u) (L v) (L w) + fderiv ℝ Q (F x) (L v) (L u) (L w) -
      fderiv ℝ Q (F x) (L w) (L u) (L v))
  rw [h₁, h₂, h₃]
  ring

noncomputable def koszulCovector (B : E → Bilinear E) (x u v : E) :
    E →L[ℝ] ℝ :=
  fderiv ℝ B x u v + fderiv ℝ B x v u -
    ((ContinuousLinearMap.apply ℝ ℝ v).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)).comp (fderiv ℝ B x)

noncomputable def christoffel (B : E → Bilinear E) (x u v : E) : E :=
  (B x).inverse ((1 / 2 : ℝ) • koszulCovector B x u v)

theorem injective_positive (S : Bilinear E)
    (hS : ∀ v ≠ 0, 0 < S v v) : Function.Injective S := by
  intro v w h
  by_contra hvw
  have hz : S (v - w) = 0 := by rw [map_sub, h, sub_self]
  have hp := hS (v - w) (sub_ne_zero.mpr hvw)
  rw [hz, ContinuousLinearMap.zero_apply] at hp
  exact (lt_irrefl _ hp)

variable [FiniteDimensional ℝ E]

theorem invertible_positive (S : Bilinear E)
    (hS : ∀ v ≠ 0, 0 < S v v) : S.IsInvertible := by
  have hinj : Function.Injective S.toLinearMap := injective_positive S hS
  have hrank : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective S (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩

theorem christoffel_spec {B : E → Bilinear E} {x : E}
    (hB : ∀ v ≠ 0, 0 < B x v v) (u v w : E) :
    B x (christoffel B x u v) w = (1 / 2 : ℝ) * koszul B x u v w := by
  rw [christoffel, (invertible_positive (B x) hB).self_apply_inverse]
  rfl

theorem fderiv_fderiv_metric {B Q : E → Bilinear E} {F : E → E} {x : E}
    (hB : DifferentiableAt ℝ B x) (hQ : DifferentiableAt ℝ Q (F x))
    (hF : ContDiffAt ℝ ∞ F x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v w, Q (F y) (fderiv ℝ F y v) (fderiv ℝ F y w) = B y v w)
    (hs : ∀ v w, Q (F x) v w = Q (F x) w v)
    (hBp : ∀ v ≠ 0, 0 < B x v v) (hQp : ∀ v ≠ 0, 0 < Q (F x) v v)
    (u v : E) :
    fderiv ℝ (fderiv ℝ F) x u v =
      fderiv ℝ F x (christoffel B x u v) -
        christoffel Q (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) := by
  let L := fderiv ℝ F x
  have hp := h.self_of_nhds
  have hinj : Function.Injective L := by
    intro a b hab
    by_contra hn
    have hz : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have heq := hp (a - b) (a - b)
    change Q (F x) (L (a - b)) (L (a - b)) = _ at heq
    rw [hz, map_zero] at heq
    exact (ne_of_gt (hBp _ (sub_ne_zero.mpr hn))) heq.symm
  have hsurj : Function.Surjective L := L.toLinearMap.surjective_of_injective hinj
  apply injective_positive (Q (F x)) hQp
  ext z
  obtain ⟨w, rfl⟩ := hsurj z
  change Q (F x) (fderiv ℝ (fderiv ℝ F) x u v) (L w) =
    Q (F x) (L (christoffel B x u v) - christoffel Q (F x) (L u) (L v)) (L w)
  rw [map_sub, ContinuousLinearMap.sub_apply, hp, christoffel_spec hBp,
    christoffel_spec hQp]
  have hk := koszul_pullback hB hQ hF h hs u v w
  linarith only [hk]

set_option synthInstance.maxHeartbeats 120000 in
noncomputable def christoffelMap (B : E → Bilinear E) (x : E) :
    E →L[ℝ] E →L[ℝ] E := by
  letI : NormedAddCommGroup (Bilinear E) := inferInstance
  letI : NormedSpace ℝ (Bilinear E) := inferInstance
  letI : NormedAddCommGroup (E →L[ℝ] Bilinear E) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := Bilinear E)
  letI : NormedSpace ℝ (E →L[ℝ] Bilinear E) := ContinuousLinearMap.toNormedSpace
  let D := fderiv ℝ B x
  let flip : Bilinear E →L[ℝ] Bilinear E :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  exact (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (B x).inverse).comp
    ((1 / 2 : ℝ) • (D + D.flip - flip.comp D.flip))

theorem christoffelMap_apply (B : E → Bilinear E) (x u v : E) :
    christoffelMap B x u v = christoffel B x u v := by
  unfold christoffelMap christoffel
  apply congrArg (B x).inverse
  ext w
  rfl

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 700000 in
theorem contDiffAt_christoffelMap {B : E → Bilinear E} {x : E}
    (hB : ContDiffAt ℝ ∞ B x) (hp : ∀ u ≠ 0, 0 < B x u u) :
    ContDiffAt ℝ ∞ (christoffelMap B) x := by
  letI : NormedAddCommGroup (Bilinear E) := inferInstance
  letI : NormedSpace ℝ (Bilinear E) := inferInstance
  letI : NormedAddCommGroup (E →L[ℝ] Bilinear E) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := Bilinear E)
  letI : NormedSpace ℝ (E →L[ℝ] Bilinear E) := ContinuousLinearMap.toNormedSpace
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ B) x := hB.fderiv_right (by simp)
  have hI : ContDiffAt ℝ ∞ (fun y ↦ (B y).inverse) x :=
    (invertible_positive (B x) hp).contDiffAt_map_inverse.comp x hB
  let flipOuter : (E →L[ℝ] Bilinear E) →L[ℝ] E →L[ℝ] Bilinear E :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hflip : ContDiffAt ℝ ∞ (fun y ↦ (fderiv ℝ B y).flip) x :=
    flipOuter.contDiff.contDiffAt.comp x hD
  let flipInner : Bilinear E →L[ℝ] Bilinear E :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hK := (hD.add hflip).sub ((contDiffAt_const (c := flipInner)).clm_comp hflip)
  have hC := (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E).contDiff.contDiffAt.comp x hI
  exact hC.clm_comp ((contDiffAt_const (c := (1 / 2 : ℝ))).smul hK)

end Calculus

section Calculus

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E}

theorem da {f : E → F →L[ℝ] G} {g : E → F} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (u : E) :
    fderiv ℝ (fun y ↦ f y (g y)) x u = f x (fderiv ℝ g x u) + fderiv ℝ f x u (g x) := by
  rw [fderiv_clm_apply hf hg]
  rfl

theorem dac {f : E → F →L[ℝ] G} (hf : DifferentiableAt ℝ f x) (v : F) (u : E) :
    fderiv ℝ (fun y ↦ f y v) x u = fderiv ℝ f x u v := by
  simpa using da hf (differentiableAt_const v) u

theorem dai {f : E → E →L[ℝ] G} (hf : DifferentiableAt ℝ f x) (u : E) :
    fderiv ℝ (fun y ↦ f y y) x u = f x u + fderiv ℝ f x u x := by
  simpa using da hf (differentiableAt_id (𝕜 := ℝ) (x := x)) u

theorem dcomp {f : E → F} {g : F → G} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) (u : E) :
    fderiv ℝ (fun y ↦ g (f y)) x u = fderiv ℝ g (f x) (fderiv ℝ f x u) := by
  exact congrArg (fun L : E →L[ℝ] G ↦ L u) (fderiv_comp x hg hf)

theorem df {f : E → F} (hf : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ f x :=
  hf.differentiableAt (by simp)

theorem smoothD {f : E → F} (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  hf.fderiv_right (by simp)

def dd (f : E → F) (x u v : E) : F := fderiv ℝ (fderiv ℝ f) x u v

theorem dsymm {f : E → F} (hf : ContDiffAt ℝ ∞ f x) (v w : E) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
  (hf.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq v w

end Calculus

abbrev Bil (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

abbrev Lin (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

section MetricCalc
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure Riem (B : E → Bil E) (x : E) : Prop where
  smooth : ContDiffAt ℝ ∞ B x
  symm : ∀ᶠ y in 𝓝 x, ∀ u v, B y u v = B y v u
  pos : ∀ v ≠ 0, 0 < B x v v

variable {B : E → Bil E} {x : E}

theorem Riem.sy (h : Riem B x) (u v : E) : B x u v = B x v u :=
  h.symm.self_of_nhds u v

theorem Riem.dsy (h : Riem B x) (u v w : E) :
    fderiv ℝ B x u v w = fderiv ℝ B x u w v := by
  have he : (fun y ↦ B y v w) =ᶠ[𝓝 x] (fun y ↦ B y w v) :=
    h.symm.mono fun _ hy ↦ hy v w
  have e := congrArg (fun L : E →L[ℝ] ℝ ↦ L u) (he.fderiv_eq (𝕜 := ℝ))
  have hd := df h.smooth
  change fderiv ℝ (fun y ↦ B y v w) x u = fderiv ℝ (fun y ↦ B y w v) x u at e
  rwa [dac (hd.clm_apply (differentiableAt_const v)), dac hd,
    dac (hd.clm_apply (differentiableAt_const w)), dac hd] at e

theorem Riem.ext (h : Riem B x) {u v : E} (e : ∀ w, B x u w = B x v w) : u = v :=
  injective_positive _ h.pos (ContinuousLinearMap.ext e)

theorem Riem.spec (h : Riem B x) (u v w : E) :
    B x (christoffelMap B x u v) w = (1 / 2 : ℝ) *
      (fderiv ℝ B x u v w + fderiv ℝ B x v u w - fderiv ℝ B x w u v) := by
  rw [christoffelMap_apply]
  exact christoffel_spec h.pos u v w

theorem Riem.conn_sy (h : Riem B x) (u v : E) :
    christoffelMap B x u v = christoffelMap B x v u := by
  apply h.ext
  intro w
  rw [h.spec, h.spec, h.dsy w u v]
  ring

theorem Riem.compat (h : Riem B x) (u v w : E) :
    fderiv ℝ B x u v w = B x (christoffelMap B x u v) w + B x v (christoffelMap B x u w) := by
  rw [h.sy v, h.spec, h.spec, h.dsy u w v]
  ring
def Radial (B : E → Bil E) : Prop := ∀ᶠ x in 𝓝 0, ∀ v, B x x v = inner ℝ x v

theorem Radial.val (hr : Radial B) (hc : ContDiffAt ℝ ∞ B 0) :
    B 0 = innerSL ℝ := by
  have he : (fun x ↦ B x x) =ᶠ[𝓝 0] (innerSL ℝ : Bil E) :=
    hr.mono fun x hx ↦ ContinuousLinearMap.ext hx
  ext u v
  have ht := he.fderiv_eq (𝕜 := ℝ)
  rw [(innerSL ℝ (E := E)).fderiv] at ht
  have e := dai (df hc) u
  rw [ht, map_zero, add_zero] at e
  rw [e]

structure Normal (B : E → Bil E) : Prop where
  reg : ∀ᶠ x in 𝓝 0, Riem B x
  radial : Radial B

theorem Normal.center (h : Normal B) : Riem B 0 := h.reg.self_of_nhds

theorem Normal.val (h : Normal B) : B 0 = innerSL ℝ := h.radial.val h.center.smooth

theorem Normal.first (h : Normal B) : ∀ᶠ x in 𝓝 0, ∀ u,
    B x u + fderiv ℝ B x u x = innerSL ℝ u := by
  have he : (fun x ↦ B x x) =ᶠ[𝓝 0] (innerSL ℝ : Bil E) :=
    h.radial.mono fun _ hx ↦ ContinuousLinearMap.ext hx
  filter_upwards [he.eventuallyEq_nhds, h.reg] with x hx hm u
  rw [← dai (df hm.smooth), hx.fderiv_eq, (innerSL ℝ (E := E)).fderiv]

theorem Normal.second (h : Normal B) : ∀ᶠ x in 𝓝 0, ∀ u v,
    fderiv ℝ B x v u + (fderiv ℝ B x u v + dd B x v u x) = 0 := by
  filter_upwards [h.first.eventually_nhds, h.reg] with x hx hm u v
  have he : (fun y ↦ B y u + fderiv ℝ B y u y) =ᶠ[𝓝 x] (fun _ ↦ innerSL ℝ u) :=
    hx.mono fun _ hy ↦ hy u
  have hd := df hm.smooth
  have hD := df (smoothD hm.smooth)
  have hDu := hD.clm_apply (differentiableAt_const u)
  have ht := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_add (hd.clm_apply (differentiableAt_const u)) (hDu.clm_apply (show DifferentiableAt ℝ (fun y : E ↦ y) x from differentiableAt_id)),
    fderiv_fun_const] at ht
  have hv := DFunLike.congr_fun ht v
  simpa only [dd, ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, dac hd, dai hDu,
    dac hD, Pi.zero_apply] using hv

theorem Normal.d_zero (h : Normal B) : fderiv ℝ B 0 = 0 := by
  have e (u v w : E) : fderiv ℝ B 0 v u w + fderiv ℝ B 0 u v w = 0 := by
    simpa using DFunLike.congr_fun (h.second.self_of_nhds u v) w
  ext u v w
  have h₁ := e u v w
  have h₂ := e v w u
  have h₃ := e w u v
  rw [h.center.dsy v u w] at h₁
  rw [h.center.dsy w v u] at h₂
  rw [h.center.dsy u w v] at h₃
  simp only [ContinuousLinearMap.zero_apply]
  linarith only [h₁, h₂, h₃]

theorem Normal.gamma_zero (h : Normal B) (u v : E) : christoffelMap B 0 u v = 0 := by
  apply h.center.ext
  intro w
  simp [h.center.spec, h.d_zero]
abbrev H (B : E → Bil E) (u v w z : E) := dd B 0 u v w z

theorem Normal.hsy (h : Normal B) (u v w z : E) : H B u v w z = H B v u w z := by
  unfold H dd
  rw [dsymm h.center.smooth u v]

theorem Normal.hlast (h : Normal B) (u v w z : E) : H B u v w z = H B u v z w := by
  have he : (fun y ↦ fderiv ℝ B y v w z) =ᶠ[𝓝 0] (fun y ↦ fderiv ℝ B y v z w) :=
    h.reg.mono fun _ hy ↦ hy.dsy v w z
  have e := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) u
  have hd := df (smoothD h.center.smooth)
  have h₁ := hd.clm_apply (differentiableAt_const v)
  simpa only [dac (h₁.clm_apply (differentiableAt_const w)),
    dac (h₁.clm_apply (differentiableAt_const z)), dac h₁, dac hd, H, dd] using e

theorem Normal.cyclic (h : Normal B) (u v w z : E) :
    H B u v w z + (H B u w v z + H B v w u z) = 0 := by
  have he : (fun y ↦ fderiv ℝ B y v w + (fderiv ℝ B y w v + dd B y v w y)) =ᶠ[𝓝 0]
      (fun _ ↦ 0) := h.second.mono fun _ hy ↦ hy w v
  have hd := smoothD h.center.smooth
  have hv := (df hd).clm_apply (differentiableAt_const v)
  have hw := (df hd).clm_apply (differentiableAt_const w)
  have hd₂ : DifferentiableAt ℝ (fun y ↦ dd B y v w) 0 :=
    ((df (smoothD hd)).clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const w)
  have hj := hd₂.clm_apply (show DifferentiableAt ℝ (fun y : E ↦ y) 0 from differentiableAt_id)
  have e := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_add (hv.clm_apply (differentiableAt_const w))
    (show DifferentiableAt ℝ (fun y ↦ fderiv ℝ B y w v + dd B y v w y) 0 from
      (hw.clm_apply (differentiableAt_const v)).add hj), fderiv_fun_add
    (hw.clm_apply (differentiableAt_const v)) hj, fderiv_fun_const] at e
  have e' := DFunLike.congr_fun e u
  simp only [ContinuousLinearMap.add_apply, dac hv, dac hw, dac (df hd), dai hd₂,
    map_zero, add_zero, Pi.zero_apply, ContinuousLinearMap.zero_apply] at e'
  exact DFunLike.congr_fun e' z

theorem Normal.pair (h : Normal B) (u v w z : E) : H B u v w z = H B w z u v := by
  have h₁ := h.cyclic u v w z
  have h₂ := h.cyclic u v z w
  have h₃ := h.cyclic u w z v
  have h₄ := h.cyclic v w z u
  rw [h.hlast u v z w] at h₂
  rw [h.hlast u w z v, h.hlast u z w v] at h₃
  rw [h.hlast v w z u, h.hlast v z w u, h.hlast w z v u] at h₄
  linarith only [h₁,h₂,h₃,h₄]
theorem Normal.dgamma (h : Normal B) (u v w z : E) :
    B 0 (fderiv ℝ (christoffelMap B) 0 u v w) z =
      (1 / 2 : ℝ) * (H B u v w z + H B u w v z - H B u z v w) := by
  have he : (fun x ↦ B x (christoffelMap B x v w) z) =ᶠ[𝓝 0]
      (fun x ↦ (1 / 2 : ℝ) * (fderiv ℝ B x v w z + fderiv ℝ B x w v z -
        fderiv ℝ B x z v w)) := h.reg.mono fun _ hy ↦ hy.spec v w z
  have hg := df (contDiffAt_christoffelMap h.center.smooth h.center.pos)
  have hd := df h.center.smooth
  have h₁ := hg.clm_apply (differentiableAt_const v)
  have h₂ := h₁.clm_apply (differentiableAt_const w)
  have hL := (hd.clm_apply h₂)
  have hD := df (smoothD h.center.smooth)
  have ht (a b c : E) : HasFDerivAt (fun x ↦ fderiv ℝ B x a b c)
      (fderiv ℝ (fun x ↦ fderiv ℝ B x a b c) 0) 0 :=
    (((hD.clm_apply (differentiableAt_const a)).clm_apply
      (differentiableAt_const b)).clm_apply (differentiableAt_const c)).hasFDerivAt
  have hm (a b c : E) :
      fderiv ℝ (fun x ↦ fderiv ℝ B x a b c) 0 u = H B u a b c := by
    have hh := hD.clm_apply (differentiableAt_const a)
    rw [dac (hh.clm_apply (differentiableAt_const b)), dac hh, dac hD]
    rfl
  have hR := (((ht v w z).add (ht w v z)).sub (ht z v w)).const_mul (1 / 2 : ℝ)
  have e := DFunLike.congr_fun (hR.congr_of_eventuallyEq he).fderiv u
  simpa only [dac hL, da hd h₂, dac h₁, dac hg, h.d_zero, ContinuousLinearMap.zero_apply,
    add_zero, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, smul_eq_mul, hm] using e

def rZero (B : E → Bil E) (u v w z : E) : ℝ :=
  B 0 (fderiv ℝ (christoffelMap B) 0 v u w - fderiv ℝ (christoffelMap B) 0 u v w) z

theorem Normal.r_formula (h : Normal B) (u v w z : E) :
    2 * rZero B u v w z =
    H B v w u z - H B v z u w - H B u w v z + H B u z v w := by
  rw [rZero, map_sub, ContinuousLinearMap.sub_apply, h.dgamma, h.dgamma, h.hsy v u w z]
  ring

theorem Normal.r_pair (h : Normal B) (u v w z : E) :
    rZero B u v w z = rZero B w z u v := by
  have e := h.r_formula w z u v
  rw [h.hsy z u w v, h.hsy z v w u, h.hsy w u z v, h.hsy w v z u,
    h.hlast u z w v, h.hlast v z w u, h.hlast u w z v, h.hlast v w z u] at e
  linarith only [e, h.r_formula u v w z]

theorem Normal.r_diag (h : Normal B) (u v z : E) :
    rZero B u v u z = -(3 / 2 : ℝ) * H B u u v z := by
  have h₁ := h.cyclic u u v z
  have h₂ := h.cyclic u u z v
  have he := h.r_formula u v u z
  rw [h.hsy v u u z, h.pair v z u u, h.hlast u z v u] at he
  rw [h.hlast u u z v] at h₂
  linarith only [he, h₁, h₂]
theorem Normal.trace_eq {ι : Type} [Fintype ι] (h : Normal B)
    (e : OrthonormalBasis ι ℝ E) (u v : E) :
    -(1 / 2 : ℝ) * (((3 : ℝ) • Δ B 0) u v) = ∑ i, rZero B (e i) u (e i) v := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis B e]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.sum_apply,
    h.r_diag, H, dd, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem Normal.r_bound (h : Normal B) {K : ℝ} (hK : ‖iteratedFDeriv ℝ 2 B 0‖ ≤ K)
    {u v w z : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    |rZero B u v w z| ≤ 2 * K := by
  have hh (i j k l : E) (hi : ‖i‖ = 1) (hj : ‖j‖ = 1) (hk : ‖k‖ = 1) (hl : ‖l‖ = 1) :
      -K ≤ H B i j k l ∧ H B i j k l ≤ K := by
    let A := iteratedFDeriv ℝ 2 B 0
    have he : ‖A ![i, j]‖ ≤ K := by
      simpa [Fin.prod_univ_two, hi, hj] using (A.le_opNorm ![i, j]).trans
        (mul_le_mul_of_nonneg_right hK (by positivity))
    have ht := (A ![i,j]).le_of_opNorm₂_le_of_le he hk.le hl.le
    apply abs_le.mp
    simpa [A, iteratedFDeriv_two_apply, H, dd, Real.norm_eq_abs] using ht
  have h₁ := hh v w u z hv hw hu hz
  have h₂ := hh v z u w hv hz hu hw
  have h₃ := hh u w v z hu hw hv hz
  have h₄ := hh u z v w hu hz hv hw
  rw [abs_le]
  constructor <;> linarith only [h.r_formula u v w z, h₁.1, h₁.2, h₂.1, h₂.2,
    h₃.1, h₃.2, h₄.1, h₄.2]

end MetricCalc


section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/mo-301200.lean#L255-L420 (via LTS Wiki)

open scoped BigOperators ContDiff Matrix Topology

open Set Filter ContinuousLinearMap

namespace OMA.Mo301200

variable {K E G : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private def postcomp (F : E → G) (hF : Continuous F) (u : C(K, E)) : C(K, G) :=
  (⟨F, hF⟩ : C(E, G)).comp u

private noncomputable def pointwiseApp :
    C(K, E →L[ℝ] G) →L[ℝ] C(K, E) →L[ℝ] C(K, G) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (a : C(K, E →L[ℝ] G)) (u : C(K, E)) =>
      (⟨fun k => a k (u k), a.continuous.clm_apply u.continuous⟩ : C(K, G)))
      (by intros; ext; simp [add_apply])
      (by intros; ext; simp)
      (by intros; ext; simp)
      (by intros; ext; simp))
    1 (by
      intro a u
      rw [one_mul]
      change ‖(⟨fun k => a k (u k), _⟩ : C(K, G))‖ ≤ ‖a‖ * ‖u‖
      refine (ContinuousMap.norm_le (⟨fun k => a k (u k),
        a.continuous.clm_apply u.continuous⟩ : C(K, G))
        (mul_nonneg (norm_nonneg a) (norm_nonneg u))).2 fun k => ?_
      exact ((a k).le_opNorm (u k)).trans
        (mul_le_mul (a.norm_coe_le_norm k) (u.norm_coe_le_norm k)
          (norm_nonneg _) (norm_nonneg _)))

private theorem postcomp_hasFDerivAt {F : E → G}
    (hF : ContDiff ℝ ∞ F) (u : C(K, E)) :
    HasFDerivAt (postcomp F hF.continuous)
      (pointwiseApp (postcomp (fderiv ℝ F) (hF.continuous_fderiv (by simp)) u)) u := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont := hF.continuous_fderiv (by simp)
  have hcompact : IsCompact (Metric.closedBall (0 : E) (‖u‖ + 1)) :=
    isCompact_closedBall _ _
  obtain ⟨δ, hδ, hδbound⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hcont.continuousOn) c hc
  refine Filter.mem_of_superset (Metric.ball_mem_nhds u (lt_min hδ zero_lt_one)) ?_
  intro v hv
  have hv' : ‖v - u‖ < min δ 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
  apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2
  intro k
  have hk : ‖v k - u k‖ ≤ ‖v - u‖ := (v - u).norm_coe_le_norm k
  have hu : u k ∈ Metric.closedBall (0 : E) (‖u‖ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [u.norm_coe_le_norm k]
  have hmem : ∀ z ∈ Metric.closedBall (u k) ‖v - u‖,
      z ∈ Metric.closedBall (0 : E) (‖u‖ + 1) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    exact (dist_triangle z (u k) 0).trans (by
      linarith [show dist (u k) 0 ≤ ‖u‖ by simpa using u.norm_coe_le_norm k,
        hv'.trans_le (min_le_right δ 1)])
  have hdiff : ∀ z : E, HasFDerivAt (fun y => F y - fderiv ℝ F (u k) y)
      (fderiv ℝ F z - fderiv ℝ F (u k)) z := fun z =>
    ((hF.differentiable (by simp) z).hasFDerivAt).sub (ContinuousLinearMap.hasFDerivAt _)
  have hbound : ∀ z ∈ Metric.closedBall (u k) ‖v - u‖,
      ‖fderiv ℝ F z - fderiv ℝ F (u k)‖ ≤ c := by
    intro z hz
    rw [← dist_eq_norm]
    exact (hδbound z (hmem z hz) (u k) hu
      ((Metric.mem_closedBall.mp hz).trans_lt (hv'.trans_le (min_le_left δ 1)))).le
  have hm := (convex_closedBall (u k) ‖v - u‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hdiff z).hasFDerivWithinAt) hbound
    (Metric.mem_closedBall_self (norm_nonneg (v - u)))
    (show v k ∈ Metric.closedBall (u k) ‖v - u‖ by simpa [Metric.mem_closedBall, dist_eq_norm] using hk)
  change ‖F (v k) - F (u k) - fderiv ℝ F (u k) (v k - u k)‖ ≤ c * ‖v - u‖
  rw [map_sub]
  calc
    _ = ‖(F (v k) - fderiv ℝ F (u k) (v k)) -
          (F (u k) - fderiv ℝ F (u k) (u k))‖ := congrArg norm (by abel)
    _ ≤ c * ‖v k - u k‖ := hm
    _ ≤ c * ‖v - u‖ := mul_le_mul_of_nonneg_left hk hc.le

private theorem postcomp_contDiff_nat (n : ℕ) {F : E → G} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ n (postcomp (K := K) F hF.continuous) := by
  induction n generalizing G with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun u =>
      (postcomp_hasFDerivAt hF u).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have hd := fun u : C(K, E) => postcomp_hasFDerivAt hF u
    refine ⟨fun u => (hd u).differentiableAt, by simp, ?_⟩
    have he : fderiv ℝ (postcomp F hF.continuous) =
        fun u : C(K, E) => pointwiseApp
          (postcomp (fderiv ℝ F) (hF.continuous_fderiv (by simp)) u) :=
      funext fun u => (hd u).fderiv
    rw [he]
    exact (pointwiseApp (K := K) (E := E) (G := G)).contDiff.comp
      (ih ((contDiff_infty_iff_fderiv.mp hF).2))

private theorem postcomp_contDiff {F : E → G} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (postcomp (K := K) F hF.continuous) :=
  contDiff_infty.mpr fun n => postcomp_contDiff_nat n hF

open MeasureTheory intervalIntegral

private abbrev FlowInterval := Icc (-1 : ℝ) 1

private theorem zero_mem_flowInterval : (0 : ℝ) ∈ FlowInterval := by norm_num [FlowInterval]

private def flowOne : FlowInterval := ⟨1, right_mem_Icc.mpr (by norm_num)⟩

private noncomputable def clampTime : ℝ → FlowInterval := projIcc (-1) 1 (by norm_num)

private theorem clampTime_continuous : Continuous clampTime := continuous_projIcc

private theorem clampTime_apply (s : FlowInterval) : clampTime s = s :=
  projIcc_of_mem (by norm_num) s.property

private theorem uIcc_subset_flowInterval (s : FlowInterval) : uIcc (0 : ℝ) (s : ℝ) ⊆ FlowInterval := by
  apply uIcc_subset_Icc zero_mem_flowInterval s.property

variable [CompleteSpace E]

private noncomputable def pathIntegral :
    C(FlowInterval, E) →L[ℝ] C(FlowInterval, E) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun s => ∫ r in 0..(s : ℝ), u (clampTime r),
        (differentiable_integral_of_continuous
          (u.continuous.comp clampTime_continuous)).continuous.comp continuous_subtype_val⟩
      map_add' := by
        intro u v
        ext s
        exact integral_add ((u.continuous.comp clampTime_continuous).intervalIntegrable _ _)
          ((v.continuous.comp clampTime_continuous).intervalIntegrable _ _)
      map_smul' := by
        intro a u
        ext s
        exact intervalIntegral.integral_smul a (fun r => u (clampTime r)) }
    1 (by
      intro u
      change ‖(⟨fun s => ∫ r in 0..(s : ℝ), u (clampTime r), _⟩ : C(FlowInterval, E))‖ ≤ 1 * ‖u‖
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s => ?_
      change ‖∫ r in 0..(s : ℝ), u (clampTime r)‖ ≤ ‖u‖
      refine (norm_integral_le_of_norm_le_const fun r _ => u.norm_coe_le_norm (clampTime r)).trans ?_
      simp only [sub_zero]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr s.property))

private noncomputable def constPath : E →L[ℝ] C(FlowInterval, E) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const _
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
    1 (by
      intro x
      change ‖ContinuousMap.const FlowInterval x‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl)

private theorem smoothInverseOn {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : A → B} {a : A} {L : A ≃L[ℝ] B}
    (_hf : ContDiffAt ℝ ∞ f a) (hL : HasFDerivAt f (L : A →L[ℝ] B) a)
    (W : Set A) (hW : IsOpen W) (haW : a ∈ W)
    (hsm : ContDiffOn ℝ ∞ f W)
    (e : OpenPartialHomeomorph A B) (he : (e : A → B) = f) (ha : a ∈ e.source) :
    ∃ T : Set B, IsOpen T ∧ f a ∈ T ∧ T ⊆ e.target ∧ ContDiffOn ℝ ∞ e.symm T := by
  let R : Set (A →L[ℝ] B) := Set.range ((↑) : (A ≃L[ℝ] B) → A →L[ℝ] B)
  let S := W ∩ (fderiv ℝ f) ⁻¹' R
  have hS : IsOpen S := (hsm.continuousOn_fderiv_of_isOpen hW (by simp)).isOpen_inter_preimage
    hW ContinuousLinearEquiv.isOpen
  have haS : a ∈ S := ⟨haW, ⟨L, hL.fderiv.symm⟩⟩
  let T := e.target ∩ e.symm ⁻¹' S
  have hT : IsOpen T := e.continuousOn_symm.isOpen_inter_preimage e.open_target hS
  have haT : f a ∈ T := by
    rw [← he]
    exact ⟨e.map_source ha, by simpa only [mem_preimage, e.left_inv ha] using haS⟩
  refine ⟨T, hT, haT, inter_subset_left, fun y hy => ?_⟩
  have hyW : e.symm y ∈ W := hy.2.1
  obtain ⟨M, hM⟩ := hy.2.2
  have hyS := hsm.contDiffAt (hW.mem_nhds hyW)
  have hyM := (hyS.differentiableAt (by simp)).hasFDerivAt
  rw [← hM] at hyM
  rw [← he] at hyM hyS
  exact (e.contDiffAt_symm hy.1 hyM hyS).contDiffWithinAt

private noncomputable def rescaledPath (u : C(FlowInterval, E)) (r : ℝ) : C(FlowInterval, E) :=
  ⟨fun s => u (clampTime (r * s)), u.continuous.comp
    (clampTime_continuous.comp (continuous_const.mul continuous_subtype_val))⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] in private theorem norm_rescaledPath_sub_const_le (u : C(FlowInterval, E)) (r : ℝ) (p : E) :
    ‖rescaledPath u r - constPath p‖ ≤ ‖u - constPath p‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s =>
    (u - constPath p).norm_coe_le_norm (clampTime (r * s))

private theorem scaledTime_mem {r : ℝ} (hr : |r| ≤ 1) (s : FlowInterval) :
    r * (s : ℝ) ∈ FlowInterval := by
  apply abs_le.mp
  rw [abs_mul]
  exact (mul_le_mul hr (abs_le.mpr s.property) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

omit [FiniteDimensional ℝ E] in private theorem rescaledPath_eq {F : E → E} (hF : Continuous F) {q : E} {T r : ℝ}
    (u : C(FlowInterval, E)) (hr : |r| ≤ 1)
    (hu : u = constPath q + T • pathIntegral (postcomp F hF u)) :
    rescaledPath u r =
      constPath q + (T * r) • pathIntegral (postcomp F hF (rescaledPath u r)) := by
  ext s
  let s' : FlowInterval := ⟨r * (s : ℝ), scaledTime_mem hr s⟩
  have hcl : clampTime (r * (s : ℝ)) = s' := clampTime_apply s'
  have hEq := congrArg (fun f : C(FlowInterval, E) => f s') hu
  change u s' = q + T • ∫ z in 0..(s' : ℝ), F (u (clampTime z)) at hEq
  change u (clampTime (r * (s : ℝ))) =
    q + (T * r) • ∫ z in 0..(s : ℝ), F (u (clampTime (r * (clampTime z : ℝ))))
  rw [hcl, hEq, mul_smul]
  congr 2
  change (∫ z in 0..r * (s : ℝ), F (u (clampTime z))) =
    r • ∫ z in 0..(s : ℝ), F (u (clampTime (r * (clampTime z : ℝ))))
  have hsub :
      (∫ z in 0..(s : ℝ), F (u (clampTime (r * (clampTime z : ℝ))))) =
      ∫ z in 0..(s : ℝ), F (u (clampTime (r * z))) := by
    apply intervalIntegral.integral_congr
    intro z hz
    have hz' := uIcc_subset_flowInterval s hz
    change F (u (clampTime (r * (clampTime z : ℝ)))) = F (u (clampTime (r * z)))
    rw [show clampTime z = ⟨z, hz'⟩ from projIcc_of_mem (by norm_num) hz']
  rw [hsub]
  symm
  simpa only [mul_zero] using
    (smul_integral_comp_mul_left (fun z => F (u (clampTime z))) (a := 0) (b := s) r)

private theorem smoothFlowGlobal (F : E → E) (hF : ContDiff ℝ ∞ F) (p : E) :
    ∃ (P : Set E) (ε : ℝ) (Φ : E × ℝ → E),
      IsOpen P ∧ p ∈ P ∧ 0 < ε ∧ ContDiffOn ℝ ∞ Φ (P ×ˢ Ioo (-ε) ε) ∧
      ∀ q ∈ P, Φ (q, 0) = q ∧ ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt (fun t' => Φ (q, t')) (F (Φ (q,t))) t := by
  let B := C(FlowInterval, E)
  let J : B → B := fun u => pathIntegral (postcomp F hF.continuous u)
  have hJ : ContDiff ℝ ∞ J := (pathIntegral (E := E)).contDiff.comp (postcomp_contDiff hF)
  let f : (E × ℝ) × B → (E × ℝ) × B := fun z =>
    (z.1, z.2 - constPath z.1.1 - z.1.2 • J z.2)
  let b : (E × ℝ) × B := ((p, 0), constPath p)
  let D : E × ℝ →L[ℝ] B := -(constPath.comp (fst ℝ E ℝ) +
    (snd ℝ E ℝ).smulRight (J (constPath p)))
  let L : ((E × ℝ) × B) ≃L[ℝ] ((E × ℝ) × B) :=
    (ContinuousLinearEquiv.refl ℝ _).skewProd (ContinuousLinearEquiv.refl ℝ _) D
  have hf : ContDiff ℝ ∞ f := by
    unfold f
    fun_prop
  have hL : HasFDerivAt f (L : ((E × ℝ) × B) →L[ℝ] ((E × ℝ) × B)) b := by
    have h₁ := (fst ℝ (E × ℝ) B).hasFDerivAt (x := b)
    have h₂ := (snd ℝ (E × ℝ) B).hasFDerivAt (x := b)
    have hq := (constPath.comp ((fst ℝ E ℝ).comp (fst ℝ (E × ℝ) B))).hasFDerivAt (x := b)
    have ht := ((snd ℝ E ℝ).comp (fst ℝ (E × ℝ) B)).hasFDerivAt (x := b)
    have hJu := ((hJ.differentiable (by simp) (constPath p)).hasFDerivAt).comp b h₂
    have h := h₁.prodMk ((h₂.sub hq).sub (ht.smul hJu))
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro y
    apply Prod.ext
    · rfl
    · symm
      change y.2 + D y.1 =
        y.2 - constPath y.1.1 -
          ((0 : ℝ) • (fderiv ℝ J (constPath p) y.2) + y.1.2 • J (constPath p))
      simp only [D, neg_apply, add_apply, comp_apply, smulRight_apply,
        zero_smul, zero_add]
      abel
  have hfb : f b = ((p, 0), 0) := by simp [f, b]
  let e := hf.contDiffAt.toOpenPartialHomeomorph f hL (by simp)
  have he : (e : (E × ℝ) × B → (E × ℝ) × B) = f := rfl
  have hb : b ∈ e.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hL (by simp)
  obtain ⟨T, hT, hfbT, hTt, heSmooth⟩ :=
    smoothInverseOn hf.contDiffAt hL univ isOpen_univ (mem_univ _) hf.contDiffOn e he hb
  let S := (fun z : E × ℝ => (z, (0 : B))) ⁻¹' T
  let Y : E × ℝ → B := fun z => (e.symm (z, 0)).2
  have hS : IsOpen S := hT.preimage (continuous_id.prodMk continuous_const)
  have hbase : (p, (0 : ℝ)) ∈ S := by simpa only [S, mem_preimage, ← hfb] using hfbT
  have hY : ContDiffOn ℝ ∞ Y S := (contDiff_snd.contDiffOn.comp
    (heSmooth.comp (by fun_prop) fun _ hz => hz) (mapsTo_univ _ _))
  have hYbase : Y (p, 0) = constPath p := by
    change (e.symm ((p, 0), 0)).2 = _
    rw [← hfb, ← he, e.left_inv hb]
  have hgraph : ∀ z ∈ S, (z, Y z) ∈ e.source ∧ f (z, Y z) = (z, (0 : B)) := by
    intro z hz
    have hzT := hTt hz
    have h := e.right_inv hzT
    have hfst : (e.symm (z, 0)).1 = z := congrArg Prod.fst h
    have heq : (z, Y z) = e.symm (z, 0) := Prod.ext hfst.symm rfl
    rw [heq]
    exact ⟨e.map_target hzT, h⟩
  have heqn : ∀ z ∈ S, Y z = constPath z.1 + z.2 • J (Y z) := by
    intro z hz
    have hz' : Y z - constPath z.1 - z.2 • J (Y z) = 0 := congrArg Prod.snd (hgraph z hz).2
    exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub, hz'])
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hb)
  have hclose : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), z ∈ S ∧ dist (Y z) (constPath p) < δ := by
    have hcy := hY.continuousOn.continuousAt (hS.mem_nhds hbase)
    have ht := hcy (Metric.ball_mem_nhds (Y (p, 0)) hδ)
    rw [hYbase] at ht
    filter_upwards [hS.mem_nhds hbase, ht] with z hz1 hz2 using ⟨hz1, hz2⟩
  obtain ⟨ρ, hρ, hρb⟩ := Metric.mem_nhds_iff.mp hclose
  let R := min ρ δ
  let ε := R / 2
  let P := Metric.ball p R
  have hR : 0 < R := lt_min hρ hδ
  have hε : 0 < ε := half_pos hR
  have hεR : ε < R := half_lt_self hR
  have hparams : ∀ q ∈ P, ∀ t ∈ Metric.ball (0 : ℝ) R,
      (q,t) ∈ S ∧ ‖Y (q,t) - constPath p‖ < δ := by
    intro q hq t ht
    have hball : (q,t) ∈ Metric.ball (p, (0 : ℝ)) R := by
      rw [← ball_prod_same]
      exact ⟨hq, ht⟩
    have hh := hρb (Metric.ball_subset_ball (min_le_left ρ δ) hball)
    exact ⟨hh.1, (dist_eq_norm (Y (q,t)) (constPath p)) ▸ hh.2⟩
  have hts : ∀ t ∈ Ioo (-ε) ε, t ∈ Metric.ball (0 : ℝ) R := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.mpr ht).trans hεR
  have hεball : ε ∈ Metric.ball (0 : ℝ) R := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε] using hεR
  let Φ : E × ℝ → E := fun z => Y z flowOne
  refine ⟨P, ε, Φ, Metric.isOpen_ball, Metric.mem_ball_self hR, hε, ?_, ?_⟩
  · exact ((ContinuousMap.evalCLM ℝ flowOne (M := E)).contDiff.comp_contDiffOn hY).mono
      (fun z hz => (hparams z.1 hz.1 z.2 (hts z.2 hz.2)).1)
  intro q hq
  have hq0 := heqn (q, 0) (hparams q hq 0 (Metric.mem_ball_self hR)).1
  have hzero : Φ (q, 0) = q := by
    change Y (q, 0) flowOne = q
    have hh : Y (q, 0) = constPath q := hq0.trans (by rw [zero_smul, add_zero])
    exact congrArg (fun v : B => v flowOne) hh
  refine ⟨hzero, fun t ht => ?_⟩
  let u := Y (q, ε)
  have hu := heqn (q, ε) (hparams q hq ε hεball).1
  
  have heval : ∀ t' ∈ Ioo (-ε) ε, Φ (q,t') = u (clampTime (t' / ε)) := by
    intro t' ht'
    let r := t' / ε
    have hr : |r| ≤ 1 := by
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε, one_mul]
      exact (abs_lt.mpr ht').le
    have hrε : ε * r = t' := by
      dsimp [r]
      field_simp
    have hres := rescaledPath_eq hF.continuous u hr hu
    rw [hrε] at hres
    have hz : (q,t') ∈ S := (hparams q hq t' (hts t' ht')).1
    have hsrc : ((q,t'), rescaledPath u r) ∈ e.source := by
      apply hδb
      change ((q,t'), rescaledPath u r) ∈ Metric.ball ((p, (0 : ℝ)), constPath p) δ
      rw [← ball_prod_same]
      refine ⟨?_, ?_⟩
      · apply Metric.ball_subset_ball (min_le_right ρ δ)
        rw [← ball_prod_same]
        exact ⟨hq, hts t' ht'⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        exact (norm_rescaledPath_sub_const_le u r p).trans_lt (hparams q hq ε hεball).2
    have hy : f ((q,t'), rescaledPath u r) = ((q,t'), 0) := by
      change ((q,t'), rescaledPath u r - constPath q - t' • J (rescaledPath u r)) = _
      rw [← sub_add_eq_sub_sub, sub_eq_zero.mpr hres]
    have hsame := e.injOn (hgraph (q,t') hz).1 hsrc
      ((hgraph (q,t') hz).2.trans hy.symm)
    change Y (q,t') flowOne = _
    have hss : Y (q,t') = rescaledPath u r := congrArg Prod.snd hsame
    rw [hss]
    change u (clampTime (r * 1)) = u (clampTime r)
    rw [mul_one]
  have hre : ∀ t' ∈ Ioo (-ε) ε,
      Φ (q,t') = q + ε • ∫ z in 0..(t' / ε), F (u (clampTime z)) := by
    intro t' ht'
    rw [heval t' ht']
    have hr : t' / ε ∈ FlowInterval := by
      apply abs_le.mp
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε, one_mul]
      exact (abs_lt.mpr ht').le
    have hv := congrArg (fun U : B => U (clampTime (t' / ε))) hu
    change u (clampTime (t' / ε)) =
      q + ε • ∫ z in 0..(clampTime (t' / ε) : ℝ), F (u (clampTime z)) at hv
    have hcoe : ((clampTime (t' / ε) : FlowInterval) : ℝ) = t' / ε :=
      congrArg Subtype.val (projIcc_of_mem (by norm_num) hr)
    simpa only [hcoe] using hv
  have hc : Continuous (fun z => F (u (clampTime z))) :=
    hF.continuous.comp (u.continuous.comp clampTime_continuous)
  have hder := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 (t / ε))
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have htdiv : HasDerivAt (fun z : ℝ => z / ε) (1 / ε) t := (hasDerivAt_id t).div_const ε
  have hd : HasDerivAt (fun t' => q + ε • ∫ z in 0..(t' / ε), F (u (clampTime z)))
      (ε • ((1 / ε) • F (u (clampTime (t / ε))))) t := by
    exact ((hder.scomp t htdiv).const_smul ε).const_add q
  rw [← heval t ht] at hd
  have hcoef : ε • ((1 / ε) • F (Φ (q,t))) = F (Φ (q,t)) := by
    rw [smul_smul, mul_one_div_cancel hε.ne', one_smul]
  rw [hcoef] at hd
  exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Ioo (-ε) ε, isOpen_Ioo.mem_nhds ht, fun z hz => hre z hz⟩)

end OMA.Mo301200
end

section Flows

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem squeeze_nbhd {p : E} {s : Set E} (hs : s ∈ 𝓝 p) :
    ∃ ρ : E → E, ContDiff ℝ ∞ ρ ∧ ρ =ᶠ[𝓝 p] id ∧ ∀ x, ρ x ∈ s := by
  obtain ⟨ε, he, hε⟩ := Metric.mem_nhds_iff.mp hs
  let b : ContDiffBump p := ⟨ε / 2, ε, half_pos he, half_lt_self he⟩
  refine ⟨fun x ↦ p + b x • (x - p), ?_, ?_, ?_⟩
  · exact contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
  · filter_upwards [b.eventuallyEq_one] with x hx
    simp [show b x = 1 from hx]
  · intro x
    apply hε
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg b.nonneg]
    by_cases hx : dist x p < ε
    · rw [dist_eq_norm] at hx
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt hx
    · rw [b.zero_of_le_dist (le_of_not_gt hx), zero_mul]
      exact he

theorem localFlow {F : E → E} {p : E} (hf : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ F x) :
    ∃ Φ : E × ℝ → E, (∀ᶠ q in 𝓝 p, Φ (q, 0) = q) ∧
      ∀ᶠ z in 𝓝 (p, (0 : ℝ)), ContDiffAt ℝ ∞ Φ z ∧
        HasDerivAt (fun t ↦ Φ (z.1, t)) (F (Φ z)) z.2 := by
  obtain ⟨ρ, hr, hr0, hrF⟩ := squeeze_nbhd (s := {x | ContDiffAt ℝ ∞ F x}) hf
  have hg : ContDiff ℝ ∞ (F ∘ ρ) := contDiff_iff_contDiffAt.mpr fun x ↦
    (show ContDiffAt ℝ ∞ F (ρ x) from hrF x).comp x hr.contDiffAt
  obtain ⟨P, ε, Φ, ho, hp, he, hΦ, h⟩ := OMA.Mo301200.smoothFlowGlobal _ hg p
  have hu := ho.prod (isOpen_Ioo (a := -ε) (b := ε))
  have hw := hu.mem_nhds (show (p, (0 : ℝ)) ∈ P ×ˢ Ioo (-ε) ε from ⟨hp, neg_lt_zero.mpr he, he⟩)
  have ht : Tendsto Φ (𝓝 (p, (0 : ℝ))) (𝓝 p) := by
    have hc := (hΦ.contDiffAt hw).continuousAt
    simpa only [ContinuousAt, (h p hp).1] using hc
  refine ⟨Φ, (eventually_mem_set.mpr (ho.mem_nhds hp)).mono fun q hq ↦ (h q hq).1, ?_⟩
  filter_upwards [hw, ht.eventually hr0] with z hz hz'
  refine ⟨hΦ.contDiffAt (hu.mem_nhds hz), ?_⟩
  simpa only [Function.comp_apply, Prod.mk.eta, show ρ (Φ z) = Φ z from hz'] using
    (h _ hz.1).2 _ hz.2

theorem uniqueCurve {F : E → E} {f g : ℝ → E} {s : Set ℝ} {a b : ℝ}
    (ho : IsOpen s) (hs : IsPreconnected s)
    (hf : ∀ t ∈ s, HasDerivAt f (F (f t)) t ∧ ContDiffAt ℝ ∞ F (f t))
    (hg : ∀ t ∈ s, HasDerivAt g (F (g t)) t)
    (ha : a ∈ s) (hb : b ∈ s) (he : f a = g a) : f b = g b := by
  apply (hs.induction₂ (fun x y ↦ f x = g x ↔ f y = g y) ?_
    (fun _ _ _ _ _ _ ↦ Iff.trans) (fun _ _ _ _ ↦ Iff.symm) ha hb).mp he
  intro x hx
  by_cases heq : f x = g x
  · obtain ⟨K, U, hu, hl⟩ := ((hf x hx).2.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
      ).exists_lipschitzOnWith
    have e : f =ᶠ[𝓝 x] g := by
      apply ODE_solution_unique_of_eventually (v := fun _ ↦ F) (s := fun _ ↦ U)
        (Eventually.of_forall fun _ ↦ hl) _ _ heq
      · filter_upwards [ho.mem_nhds hx, (hf x hx).1.continuousAt hu] with y hy hy'
        exact ⟨(hf y hy).1, hy'⟩
      · rw [heq] at hu
        filter_upwards [ho.mem_nhds hx, (hg x hx).continuousAt hu] with y hy hy'
        exact ⟨hg y hy, hy'⟩
    exact e.filter_mono nhdsWithin_le_nhds |>.mono fun y hy ↦ iff_of_true heq hy
  · exact ((((hf x hx).1.continuousAt.sub (hg x hx).continuousAt).eventually_ne (sub_ne_zero.mpr heq)
      ).filter_mono nhdsWithin_le_nhds).mono fun y hy ↦ iff_of_false heq (sub_ne_zero.mp hy)

end Flows
section Geodesic


variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem smallBox {P : E × ℝ → Prop} (hp : ∀ᶠ z in 𝓝 (0 : E × ℝ), P z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ v in 𝓝 (0 : E), ∀ t ∈ Ioo (-ε) ε, P (v, t) := by
  change ∀ᶠ z in 𝓝 ((0 : E), (0 : ℝ)), P z at hp
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hp
  obtain ⟨p, hp, q, hq, h⟩ := hp
  obtain ⟨ε, he, hε⟩ := Metric.mem_nhds_iff.mp (show {x | q x} ∈ 𝓝 0 from hq)
  refine ⟨ε, he, hp.mono fun v hv t ht ↦ h hv (hε ?_)⟩
  simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht

theorem integrateTime {J : Type} {f : J → E × ℝ → G}
    (h : ∀ᶠ z in 𝓝 (0 : E × ℝ), ∀ i, HasDerivAt (fun t ↦ f i (z.1, t)) 0 z.2) :
    ∀ᶠ z in 𝓝 (0 : E × ℝ), ∀ i, f i z = f i (z.1, 0) := by
  obtain ⟨ε, he, hs⟩ := smallBox h
  have ht : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Ioo (-ε) ε := Ioo_mem_nhds (neg_lt_zero.mpr he) he
  filter_upwards [continuousAt_fst.eventually hs, continuousAt_snd.eventually ht] with z hz hz' i
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun t ↦ f i (z.1, t)) isPreconnected_Ioo
    (fun t h ↦ (hz t h i).differentiableAt.differentiableWithinAt)
    (fun t h ↦ (hz t h i).deriv) hz' ht.self_of_nhds

variable {B : E → Bil E} {p : E} {q w : E × ℝ → E}

def spray (B : E → Bil E) (z : E × E) : E × E :=
  (z.2, -christoffelMap B z.1 z.2 z.2)

theorem Riem.smoothΓ (h : Riem B p) : ContDiffAt ℝ ∞ (christoffelMap B) p :=
  contDiffAt_christoffelMap h.smooth h.pos

theorem smoothSpray {x : E × E} (hb : Riem B x.1) : ContDiffAt ℝ ∞ (spray B) x :=
  contDiffAt_snd.prodMk (((hb.smoothΓ.comp x contDiffAt_fst).clm_apply
    contDiffAt_snd).clm_apply contDiffAt_snd).neg

structure GeoAt (B : E → Bil E) (q w : E × ℝ → E) (z : E × ℝ) : Prop where
  g : Riem B (q z)
  pos : ContDiffAt ℝ ∞ q z
  vel : ContDiffAt ℝ ∞ w z
  qt : HasDerivAt (fun t ↦ q (z.1, t)) (w z) z.2
  wt : HasDerivAt (fun t ↦ w (z.1, t)) (-christoffelMap B (q z) (w z) (w z)) z.2

structure Geo (B : E → Bil E) (p : E) (q w : E × ℝ → E) : Prop where
  init : ∀ᶠ v in 𝓝 (0 : E), q (v, 0) = p ∧ w (v, 0) = v
  ev : ∀ᶠ z in 𝓝 (0 : E × ℝ), GeoAt B q w z

theorem geo_ex (h : ∀ᶠ x in 𝓝 p, Riem B x) : ∃ q w, Geo B p q w := by
  obtain ⟨Φ, h0, hh⟩ := localFlow (F := spray B) (p := (p, 0))
    ((continuousAt_fst.eventually h).mono fun _ hx ↦ smoothSpray hx)
  let l : E × ℝ → (E × E) × ℝ := fun z ↦ ((p, z.1), z.2)
  have hl : ContDiff ℝ ∞ l := by unfold l; fun_prop
  have ht : Tendsto (fun z ↦ (Φ (l z)).1) (𝓝 0) (𝓝 p) := by
    have h' : ContinuousAt (fun z ↦ (Φ (l z)).1) 0 :=
      (hh.self_of_nhds.1.continuousAt.comp (f := l) (x := 0) hl.continuous.continuousAt).fst
    simpa only [ContinuousAt, l, Prod.fst_zero, Prod.snd_zero, h0.self_of_nhds] using h'
  refine ⟨fun z ↦ (Φ (l z)).1, fun z ↦ (Φ (l z)).2, ?_, ?_⟩
  · have hi : Tendsto (fun v : E ↦ (p, v)) (𝓝 0) (𝓝 (p, 0)) :=
      continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [hi.eventually h0] with v hv
    simp [l, hv]
  · have hs : Tendsto l (𝓝 0) (𝓝 ((p, 0), 0)) := hl.continuous.continuousAt
    filter_upwards [hs.eventually hh, ht.eventually h] with z hz hg
    have hc := hz.1.comp z hl.contDiffAt
    exact ⟨hg, hc.fst, hc.snd,
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt _ hz.2,
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt _ hz.2⟩

theorem GeoAt.deriv {z : E × ℝ} (h : GeoAt B q w z) :
    HasDerivAt (fun t ↦ (q (z.1, t), w (z.1, t))) (spray B (q z, w z)) z.2 :=
  h.qt.prodMk h.wt

theorem Geo.zero_pos (h : Geo B p q w) : ∀ᶠ t in 𝓝 (0 : ℝ), q (0, t) = p := by
  obtain ⟨ε, he, hs⟩ := smallBox h.ev
  have hh := hs.self_of_nhds
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr he) he] with t ht
  apply congrArg Prod.fst (show (q (0, t), w (0, t)) = (p, (0 : E)) from ?_)
  apply uniqueCurve (F := spray B) (f := fun s ↦ (q (0,s), w (0,s))) (g := fun _ ↦ (p,0))
    isOpen_Ioo isPreconnected_Ioo _ _ ⟨neg_lt_zero.mpr he, he⟩ ht
  · exact Prod.ext h.init.self_of_nhds.1 h.init.self_of_nhds.2
  · exact fun s h ↦ ⟨(hh s h).deriv, smoothSpray (hh s h).g⟩
  · intro s _
    simpa [spray, show (0 : E × E) = (0,0) from rfl] using hasDerivAt_const s (p, (0 : E))
theorem Geo.scale (h : Geo B p q w) :
    ∀ᶠ z in 𝓝 (0 : E × ℝ), fderiv ℝ q z (z.1, 0) = z.2 • w z := by
  obtain ⟨ε, he, hs⟩ := smallBox h.ev
  have htv : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Ioo (-(ε/2)) (ε/2) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [continuousAt_fst.eventually (hs.and h.init).eventually_nhds,
    continuousAt_snd.eventually htv, h.ev] with z hz ht hg
  have heq : (fun c : ℝ ↦ q (c • z.1, z.2)) =ᶠ[𝓝 1] (fun c ↦ q (z.1, c * z.2)) := by
    have hlim : Tendsto (fun c : ℝ ↦ c • z.1) (𝓝 1) (𝓝 z.1) := by
      simpa using! ((continuous_id.smul (continuous_const (y := z.1)) :
        Continuous (fun c : ℝ ↦ c • z.1)).tendsto 1)
    filter_upwards [hlim.eventually hz, Ioo_mem_nhds zero_lt_one one_lt_two] with c hc hc'
    apply congrArg Prod.fst (show (q (c • z.1, z.2), w (c • z.1, z.2)) =
      (q (z.1, c*z.2), c • w (z.1, c*z.2)) from ?_)
    apply uniqueCurve (F := spray B) (f := fun t ↦ (q (c • z.1, t), w (c • z.1, t)))
      (g := fun t ↦ (q (z.1, c*t), c • w (z.1, c*t)))
      isOpen_Ioo isPreconnected_Ioo _ _ (a := 0) ⟨by linarith, by linarith⟩ ht
    · simp [hc.2.1, hc.2.2, hz.self_of_nhds.2.1, hz.self_of_nhds.2.2]
    · intro t ht'
      have hv := hc.1 t (show t ∈ Ioo (-ε) ε from
        ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
      exact ⟨hv.deriv, smoothSpray hv.g⟩
    · intro t ht'
      have hm : c*t ∈ Ioo (-ε) ε := by
        rcases ht' with ⟨hl, hr⟩
        rcases hc' with ⟨hlc, hrc⟩
        constructor <;> nlinarith
      have hv := hz.self_of_nhds.1 _ hm
      have hd : HasDerivAt (fun t : ℝ ↦ c*t) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      simpa [spray, Function.comp_def, map_smul] using!
        (hv.qt.scomp t hd).prodMk ((hv.wt.scomp t hd).const_smul c)
  have hd : HasDerivAt (fun c : ℝ ↦ (c • z.1, z.2)) (z.1, (0 : ℝ)) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const z.1).prodMk (hasDerivAt_const 1 z.2)
  have hd' : HasDerivAt (fun c : ℝ ↦ c * z.2) z.2 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const z.2
  have hq : DifferentiableAt ℝ q ((1 : ℝ) • z.1, z.2) := by simpa using df hg.pos
  have hq' : HasDerivAt (fun t ↦ q (z.1, t)) (w z) (1 * z.2) := by simpa using hg.qt
  simpa using (hq.hasFDerivAt.comp_hasDerivAt (f := fun c : ℝ ↦ (c • z.1, z.2)) 1 hd).unique
    ((hq'.scomp (h := fun c : ℝ ↦ c*z.2) 1 hd').congr_of_eventuallyEq heq)
theorem dbil {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {x : H}
    {a b c : H → E} (hg : Riem B (a x)) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (hc : DifferentiableAt ℝ c x) (v : H) :
    fderiv ℝ (fun z ↦ B (a z) (b z) (c z)) x v =
      B (a x) (fderiv ℝ b x v + christoffelMap B (a x) (fderiv ℝ a x v) (b x)) (c x) +
      B (a x) (b x) (fderiv ℝ c x v + christoffelMap B (a x) (fderiv ℝ a x v) (c x)) := by
  have d : DifferentiableAt ℝ (fun z ↦ B (a z)) x := (df hg.smooth).comp x ha
  rw [da (d.clm_apply hb) hc, da d hb, dcomp (df hg.smooth) ha, ContinuousLinearMap.add_apply, hg.compat]
  simp only [map_add, ContinuousLinearMap.add_apply]
  ring

theorem dt {f : E × ℝ → G} {z : E × ℝ} (h : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t ↦ f (z.1,t)) (fderiv ℝ f z (0, 1)) z.2 :=
  h.hasFDerivAt.comp_hasDerivAt (f := fun t ↦ (z.1,t)) z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))

theorem Geo.energy (h : Geo B p q w) :
    ∀ᶠ z in 𝓝 (0 : E × ℝ), B (q z) (w z) (w z) = B p z.1 z.1 := by
  have hd : ∀ᶠ z in 𝓝 (0 : E × ℝ),
      HasDerivAt (fun t ↦ B (q (z.1,t)) (w (z.1,t)) (w (z.1,t))) 0 z.2 := by
    filter_upwards [h.ev] with z hz
    have hp := df hz.pos
    have hv := df hz.vel
    have d := dt ((((df hz.g.smooth).comp z hp).clm_apply hv).clm_apply hv)
    rw [show B ∘ q = fun y ↦ B (q y) from rfl, dbil hz.g hp hv hv, (dt hp).unique hz.qt,
      (dt hv).unique hz.wt] at d
    simpa using d
  have ht := integrateTime (f := fun _ : Unit ↦ fun z ↦ B (q z) (w z) (w z))
    (hd.mono fun _ hx _ ↦ hx)
  filter_upwards [ht, continuousAt_fst.eventually h.init] with z hz hz'
  simpa only [hz'.1, hz'.2] using hz ()

theorem Geo.variation (h : Geo B p q w) :
    ∀ᶠ z in 𝓝 (0 : E × ℝ), ∀ u : E,
      B (q z) (w z) (fderiv ℝ q z (u, 0)) = z.2 * B p z.1 u := by
  let f (u : E) (z : E × ℝ) := B (q z) (w z) (fderiv ℝ q z (u, 0)) - z.2 * B p z.1 u
  have hgp : Riem B p := by
    have he := h.ev.self_of_nhds.g
    rwa [show (0 : E × ℝ) = (0, 0) from rfl, h.init.self_of_nhds.1] at he
  have hd : ∀ᶠ z in 𝓝 (0 : E × ℝ), ∀ u, HasDerivAt (fun t ↦ f u (z.1,t)) 0 z.2 := by
    filter_upwards [h.ev.eventually_nhds, h.energy.eventually_nhds] with z hge he u
    have hg := hge.self_of_nhds
    have hp := df hg.pos
    have hv := df hg.vel
    have he' : (fun y ↦ B (q y) (w y) (w y)) =ᶠ[𝓝 z] (fun y ↦ B p y.1 y.1) := he
    have e := congrArg (fun L : E × ℝ →L[ℝ] ℝ ↦ L (u,0)) (he'.fderiv_eq (𝕜 := ℝ))
    have hl : DifferentiableAt ℝ (fun y : E × ℝ ↦ B p y.1) z :=
      (B p).differentiableAt.comp z differentiableAt_fst
    change fderiv ℝ (fun y ↦ B (q y) (w y) (w y)) z (u,0) =
      fderiv ℝ (fun y : E × ℝ ↦ B p y.1 y.1) z (u,0) at e
    rw [dbil hg.g hp hv hv, da hl differentiableAt_fst, dcomp (B p).differentiableAt
      differentiableAt_fst, (B p).fderiv, fderiv_fst, show (ContinuousLinearMap.fst ℝ E ℝ) (u,0) = u from rfl,
      hgp.sy u, hg.g.sy (_ + _)] at e
    have hmix : (fun y ↦ fderiv ℝ q y (0,1)) =ᶠ[𝓝 z] w :=
      hge.mono fun y hy ↦ (dt (df hy.pos)).unique hy.qt
    have hc := df (smoothD hg.pos)
    have hu := hc.clm_apply (differentiableAt_const (u, (0 : ℝ)))
    have d := dt ((((df hg.g.smooth).comp z hp).clm_apply hv).clm_apply hu)
    rw [show B ∘ q = fun y ↦ B (q y) from rfl, dbil hg.g hp hv hu, (dt hp).unique hg.qt,
      (dt hv).unique hg.wt, dac hc, dsymm hg.pos, ← dac hc, hmix.fderiv_eq,
      hg.g.conn_sy (w z) (fderiv ℝ q z (u, 0)), neg_add_cancel, map_zero,
      ContinuousLinearMap.zero_apply, zero_add] at d
    have aux : B (q z) (w z) (fderiv ℝ w z (u,0) +
        christoffelMap B (q z) (fderiv ℝ q z (u,0)) (w z)) = B p z.1 u := by linarith
    rw [aux] at d
    simpa [f] using! d.sub ((hasDerivAt_id z.2).mul_const (B p z.1 u))
  filter_upwards [integrateTime hd, continuousAt_fst.eventually h.init.eventually_nhds,
    continuousAt_fst.eventually (show ∀ᶠ v in 𝓝 (0 : E), GeoAt B q w (v, 0) from
      (show Tendsto (fun v : E ↦ (v, (0 : ℝ))) (𝓝 0) (𝓝 0) from
        continuousAt_id.prodMk_nhds continuousAt_const).eventually h.ev)] with z hz he hg u
  have heq : (fun v ↦ q (v, 0)) =ᶠ[𝓝 z.1] (fun _ ↦ p) := he.mono fun _ hv ↦ hv.1
  have e := dcomp (df hg.pos) (f := fun v ↦ (v, (0 : ℝ)))
    (differentiableAt_id.prodMk (differentiableAt_const 0)) u
  rw [heq.fderiv_eq] at e
  simp only [fderiv_fun_const, ContinuousLinearMap.zero_apply] at e
  have e' : fderiv ℝ q (z.1,0) (u,0) = 0 := by
    have hd : HasFDerivAt (fun v : E ↦ (v, (0 : ℝ)))
        ((ContinuousLinearMap.id ℝ E).prod 0) z.1 :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    rw [hd.fderiv] at e
    exact e.symm
  simpa [f, e', sub_eq_zero] using hz u
theorem localExp (h : ∀ᶠ x in 𝓝 p, Riem B x) (U : Lin E)
    (hu : ∀ u v, B p (U u) (U v) = inner ℝ u v) :
    ∃ e : E → E, e 0 = p ∧ (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ e x) ∧
      ∀ᶠ x in 𝓝 0, ∀ v, B (e x) (fderiv ℝ e x x) (fderiv ℝ e x v) = inner ℝ x v := by
  obtain ⟨q, w, hg⟩ := geo_ex h
  obtain ⟨ε, he, hs⟩ := smallBox (hg.ev.and (hg.scale.and hg.variation))
  obtain ⟨t, ht, ht0, htq⟩ : ∃ t ∈ Ioo (-ε) ε, t ≠ 0 ∧ q (0, t) = p := by
    exact ((eventually_mem_set.mpr (Ioo_mem_nhds (neg_lt_zero.mpr he) he)
      |>.and hg.zero_pos).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
      |>.and self_mem_nhdsWithin).exists.imp fun t h ↦ ⟨h.1.1, h.2, h.1.2⟩
  let L : Lin E := t⁻¹ • U
  let c : E → E × ℝ := fun x ↦ (L x, t)
  have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  have hc : ContDiff ℝ ∞ c := L.contDiff.prodMk contDiff_const
  refine ⟨q ∘ c, by simpa [c] using htq, ?_, ?_⟩
  · filter_upwards [hl.eventually hs] with x hx
    exact (hx t ht).1.pos.comp x hc.contDiffAt
  · filter_upwards [hl.eventually hs] with x hx v
    obtain ⟨h0, h1, h2⟩ := hx t ht
    have hd : HasFDerivAt c (L.prod 0) x := L.hasFDerivAt.prodMk (hasFDerivAt_const _ _)
    rw [fderiv_comp x (show DifferentiableAt ℝ q (c x) from df h0.pos)
      hd.differentiableAt, hd.fderiv]
    change B (q (L x, t)) (fderiv ℝ q (L x, t) (L x, 0))
      (fderiv ℝ q (L x, t) (L v, 0)) = _
    rw [h1, map_smul, ContinuousLinearMap.smul_apply, h2]
    simp only [L, ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul, hu]
    field_simp

end Geodesic

section Forms

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem core_equiv {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (he : Module.finrank ℝ E = Module.finrank ℝ F) (c : InnerProductSpace.Core ℝ F) :
    ∃ U : E ≃ₗ[ℝ] F, ∀ u v, @inner ℝ F c.toInner (U u) (U v) = inner ℝ u v := by
  letI : InnerProductSpace.Core ℝ F := c
  letI : NormedAddCommGroup F := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ F := InnerProductSpace.ofCore c.toCore
  let e := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ F) (finCongr he)
  exact ⟨e.toLinearEquiv, e.inner_map_map⟩

def ON (B : Bil E) (U : Lin E) : Prop := ∀ u v, B (U u) (U v) = inner ℝ u v

theorem exists_on {B : Bil E} (hs : ∀ u v, B u v = B v u) (hp : ∀ u ≠ 0, 0 < B u u) :
    ∃ U, ON B U := by
  let c : InnerProductSpace.Core ℝ E :=
    { inner := fun u v ↦ B u v
      conj_inner_symm := fun x y ↦ by simpa using hs y x
      re_inner_nonneg := fun x ↦ by
        by_cases h : x = 0
        · simp [h]
        · exact (hp x h).le
      add_left := fun x y z ↦ by simp
      smul_left := fun x y r ↦ by simp
      definite := fun x h ↦ by
        by_contra hn
        exact (hp x hn).ne' h }
  obtain ⟨u, hu⟩ := core_equiv (E := E) rfl c
  exact ⟨u.toContinuousLinearEquiv.toContinuousLinearMap, hu⟩

theorem lin_inv {L : Lin E} (h : Function.Injective L) : L.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp h)), rfl⟩

theorem ON.inv {B : Bil E} {U : Lin E} (h : ON B U) : U.IsInvertible := by
  apply lin_inv
  intro u v huv
  have e := h (u - v) (u - v)
  rw [map_sub, huv, sub_self, map_zero] at e
  exact sub_eq_zero.mp (inner_self_eq_zero.mp e.symm)

theorem pull_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : F} {B : F → Bil E} {L : F → Lin E} (hb : ContDiffAt ℝ ∞ B x)
    (hl : ContDiffAt ℝ ∞ L x) :
    ContDiffAt ℝ ∞ (fun y ↦ (B y).bilinearComp (L y) (L y)) x := by
  letI : NormedAddCommGroup (Bil E) := inferInstance
  letI : NormedSpace ℝ (Bil E) := inferInstance
  let Fp : Bil E →L[ℝ] Bil E := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hf : ContDiff ℝ ∞ Fp := Fp.contDiff
  exact hf.contDiffAt.comp x
    ((hf.contDiffAt.comp x (hb.clm_comp hl)).clm_comp hl)
theorem near_on :
    ∃ F : Bil E → Lin E, F (innerSL ℝ) = ContinuousLinearMap.id ℝ E ∧
      DifferentiableAt ℝ F (innerSL ℝ) ∧ ∀ᶠ B in 𝓝 (innerSL ℝ : Bil E),
        (∀ u v, B u v = B v u) → (∀ u ≠ 0, 0 < B u u) → ON B (F B) := by
  letI : NormedAddCommGroup (Bil E) := inferInstance
  letI : NormedSpace ℝ (Bil E) := inferInstance
  letI : NormedAddCommGroup (Lin E) := inferInstance
  letI : NormedSpace ℝ (Lin E) := inferInstance
  let I : Bil E := innerSL ℝ
  let L : Bil E → Lin E := fun H ↦ (1/2 : ℝ) • I.inverse.comp H
  let f : Bil E → Bil E := fun H ↦ I + H + I.bilinearComp (L H) (L H)
  have hL : ContDiff ℝ ∞ L :=
    (contDiff_const (c := (1/2 : ℝ))).smul ((contDiff_const (c := I.inverse)).clm_comp (contDiff_id (E := Bil E)))
  have hL0 : L 0 = 0 := by ext u; simp [L]
  have hf0 : f 0 = I := by ext u v; simp [f, hL0]
  have hc : ContDiffAt ℝ ∞ f 0 :=
    (contDiffAt_const.add contDiffAt_id).add (pull_smooth contDiffAt_const hL.contDiffAt)
  have hd : HasStrictFDerivAt f (ContinuousLinearEquiv.refl ℝ (Bil E) :
      Bil E ≃L[ℝ] Bil E).toContinuousLinearMap 0 := by
    have he : fderiv ℝ f 0 = (ContinuousLinearEquiv.refl ℝ (Bil E)).toContinuousLinearMap := by
      ext H u v
      have h₁ := df hc
      rw [← dac h₁ u, ← dac (h₁.clm_apply (differentiableAt_const u)) v]
      let a : Bil E → E := fun y ↦ L y u
      let b : Bil E → E := fun y ↦ L y v
      have hu := (df (hL.contDiffAt (x := 0))).clm_apply (differentiableAt_const u)
      have hv := (df (hL.contDiffAt (x := 0))).clm_apply (differentiableAt_const v)
      have h : DifferentiableAt ℝ (fun y : Bil E ↦ y u v) 0 :=
        (differentiableAt_id.clm_apply (differentiableAt_const u)).clm_apply
          (differentiableAt_const v)
      change fderiv ℝ (fun y ↦ (I u v + y u v) + I (L y u) (L y v)) 0 H = H u v
      have hi : DifferentiableAt ℝ (fun y ↦ I (L y u)) 0 := I.differentiableAt.comp _ hu
      rw [fderiv_fun_add (h.const_add _) (hi.clm_apply hv), ContinuousLinearMap.add_apply,
        da hi hv, fderiv_fun_add (differentiableAt_const _) h,
        fderiv_fun_const, Pi.zero_apply, zero_add]
      have hd : DifferentiableAt ℝ (fun y : Bil E ↦ y u) 0 :=
        differentiableAt_id.clm_apply (differentiableAt_const u)
      rw [dac hd, show (fun y : Bil E ↦ y u) = (fun y : Bil E ↦ id y u) from rfl,
        dac differentiableAt_id]
      simp [hL0]
    rw [← he]
    exact hc.hasStrictFDerivAt (by simp)
  let κ := hd.localInverse f _ 0
  let A (B : Bil E) := ContinuousLinearMap.id ℝ E + L (κ B)
  have hk : κ I = 0 := hf0 ▸ hd.eventually_left_inverse.self_of_nhds
  have hA : A I = ContinuousLinearMap.id ℝ E := by simp [A, hk, hL0]
  have hA' : DifferentiableAt ℝ A I := by
    have ht : DifferentiableAt ℝ κ I := hf0 ▸ hd.to_localInverse.hasFDerivAt.differentiableAt
    exact (df (hL.contDiffAt (x := κ I))).comp I ht |>.const_add _
  have hi : I.IsInvertible :=
    invertible_positive _ fun x hx ↦ real_inner_self_pos.mpr hx
  have ha : (A I).IsInvertible := hA.symm ▸ lin_inv (L := ContinuousLinearMap.id ℝ E)
    Function.injective_id
  refine ⟨fun B ↦ (A B).inverse, ?_, ?_, ?_⟩
  · change (A I).inverse = _
    rw [hA]
    exact ContinuousLinearMap.inverse_id
  · exact (df (ha.contDiffAt_map_inverse (n := ∞))).comp I hA'
  · have hev : ∀ᶠ B in 𝓝 I, f (κ B) = B := hf0 ▸ hd.eventually_right_inverse
    filter_upwards [hev] with B hB hs hp
    have e (u v : E) : B u v = inner ℝ u v + κ B u v +
        inner ℝ (L (κ B) u) (L (κ B) v) :=
      congrArg (fun C : Bil E ↦ C u v) hB.symm
    have hlin (u v : E) : inner ℝ (L (κ B) u) v = 1/2 * κ B u v := by
      change I (L (κ B) u) v = _
      simp only [L, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        map_smul, hi.self_apply_inverse, smul_eq_mul]
    have hrep (u v : E) : B u v = inner ℝ (A B u) (A B v) := by
      have he := hs u v
      rw [e, e, real_inner_comm v u, real_inner_comm (L (κ B) v)] at he
      rw [e]
      simp only [A, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
        inner_add_left, inner_add_right]
      linarith [hlin u v, hlin v u, real_inner_comm (L (κ B) v) u]
    have hb : (A B).IsInvertible := by
      apply lin_inv
      intro u v he
      by_contra hn
      have hd' := hp (u-v) (sub_ne_zero.mpr hn)
      rw [hrep, map_sub, he, sub_self, inner_zero_left] at hd'
      exact lt_irrefl _ hd'
    intro x y
    rw [hrep, hb.self_apply_inverse, hb.self_apply_inverse]

end Forms

section ManifoldCalc

open Bundle (ContMDiffRiemannianMetric RiemannianBundle)

abbrev Met (E M : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def dm (φ : E → M) (x : E) : Lin E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x

def PB (a : Met E M) (φ : E → M) (x : E) : Bil E :=
  (show Bil E from a.inner (φ x)).bilinearComp (dm φ x) (dm φ x)

def NChart (a : Met E M) (φ : E → M) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ ∧ Radial (PB a φ)

open scoped Bundle in
theorem smooth_pb (a : Met E M) {φ : E → M} (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ) :
    ContDiff ℝ ∞ (PB a φ) := by
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x) :=
    ⟨a.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E
      (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x) := ⟨⟨a.inner, a.contMDiff, fun _ _ _ ↦ rfl⟩⟩
  have ht (u : E) : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun x ↦ (⟨φ x, (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) φ x) u⟩ : TangentBundle 𝓘(ℝ,E) M)) := by
    have hu : ContMDiff (M' := ModelProd E E) 𝓘(ℝ,E) 𝓘(ℝ,E).tangent ∞ (fun x : E ↦ ((x, u) : ModelProd E E)) := by
      intro y
      apply contMDiffAt_iff_target.mpr
      exact ⟨continuousAt_id.prodMk continuousAt_const,
        contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.prodMk contDiffAt_const)⟩
    exact (h.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hu)
  refine contDiff_clm_apply_iff.mpr fun u ↦ contDiff_clm_apply_iff.mpr fun v ↦ ?_
  have h' := ContMDiff.inner_bundle (E := fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)
    (b := φ) (v := fun x ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) φ x u)
    (w := fun x ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) φ x v) (ht u) (ht v)
  exact contMDiff_iff_contDiff.mp h'

set_option maxHeartbeats 1600000 in
theorem pb_symm (a : Met E M) (φ : E → M) (x u v : E) :
    PB a φ x u v = PB a φ x v u :=
  a.symm (φ x) (dm φ x u) (dm φ x v)

theorem pb_comp (a : Met E M) {φ ψ : E → M} {f : E → E} {x : E}
    (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ)
    (hf : ContDiffAt ℝ ∞ f x) (he : ψ =ᶠ[𝓝 x] (φ ∘ f)) (u v : E) :
    PB a ψ x u v = PB a φ (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  have e : dm ψ x = (dm φ (f x)).comp (fderiv ℝ f x) := by
    unfold dm
    rw [he.mfderiv_eq, mfderiv_comp _ ((hφ _).mdifferentiableAt (by simp))
      ((contMDiffAt_iff_contDiffAt.mpr hf).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  unfold PB
  rw [e, he.self_of_nhds]
  rfl
theorem ev_inv {U : Lin E} (h : U.IsInvertible) :
    ∀ᶠ V in 𝓝 U, V.IsInvertible := by
  have hu : IsUnit U := ⟨⟨U, U.inverse, h.self_comp_inverse, h.inverse_comp_self⟩, rfl⟩
  filter_upwards [Units.isOpen.mem_nhds hu] with V hv
  obtain ⟨v, rfl⟩ := (show IsUnit V from hv)
  apply lin_inv
  have hl : Function.LeftInverse (↑v⁻¹ : Lin E) (v : Lin E) := by
    intro x
    exact congrArg (fun L : Lin E ↦ L x) (v.inv_val)
  exact hl.injective

theorem inv_local {f : E → E} {x : E} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hi : (fderiv ℝ f x).IsInvertible) :
    ∃ g : E → E, (∀ᶠ y in 𝓝 x, g (f y) = y) ∧
      ∀ᶠ y in 𝓝 (f x), ContDiffAt ℝ ∞ g y ∧ f (g y) = y := by
  have hc := h.self_of_nhds
  have hinv := (smoothD hc).continuousAt.eventually (ev_inv hi)
  obtain ⟨e, he⟩ := hi
  have hd : HasFDerivAt f (e : E →L[ℝ] E) x := he.symm ▸ (df hc).hasFDerivAt
  let F := hc.toOpenPartialHomeomorph f hd (by simp)
  have hx : x ∈ F.source := hc.mem_toOpenPartialHomeomorph_source hd (by simp)
  refine ⟨F.symm, F.eventually_left_inverse hx, ?_⟩
  have ht : Tendsto F.symm (𝓝 (f x)) (𝓝 x) := by
    simpa only [F.left_inv hx] using! (F.continuousAt_symm (F.map_source hx)).tendsto
  filter_upwards [ht.eventually (h.and hinv), F.open_target.mem_nhds (F.map_source hx)]
    with y hy hym
  obtain ⟨e', he'⟩ := hy.2
  have hd' : HasFDerivAt f (e' : E →L[ℝ] E) (F.symm y) := he'.symm ▸ (df hy.1).hasFDerivAt
  exact ⟨F.contDiffAt_symm hym hd' hy.1, F.right_inv hym⟩

structure Reg (φ : E → M) (x : E) : Prop where
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ
  inv : ∃ ψ : M → E, (∀ᶠ y in 𝓝 x, ψ (φ y) = y) ∧
    ∀ᶠ y in 𝓝 (φ x), ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ψ y ∧ φ (ψ y) = y

variable {φ ψ : E → M} {x : E}

theorem Reg.ev (h : Reg φ x) : ∀ᶠ y in 𝓝 x, Reg φ y := by
  obtain ⟨χ, h1, h2⟩ := h.inv
  filter_upwards [h1.eventually_nhds, (h.smooth x).continuousAt.eventually h2.eventually_nhds]
    with y hy hy'
  exact ⟨h.smooth, χ, hy, hy'⟩

theorem Reg.invertible (h : Reg φ x) : (dm φ x).IsInvertible := by
  obtain ⟨χ, h1, h2⟩ := h.inv
  have e : (χ ∘ φ) =ᶠ[𝓝 x] id := h1
  have ex := e.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
  rw [mfderiv_comp _ (h2.self_of_nhds.1.mdifferentiableAt (by simp))
    ((h.smooth x).mdifferentiableAt (by simp)), mfderiv_id] at ex
  apply lin_inv
  have hl : Function.LeftInverse (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) χ (φ x)) (dm φ x) :=
    fun v ↦ congrArg (fun L : Lin E ↦ L v) ex
  exact hl.injective

theorem Reg.riem (h : Reg φ x) (a : Met E M) : Riem (PB a φ) x := by
  refine ⟨(smooth_pb a h.smooth).contDiffAt, Eventually.of_forall (pb_symm a φ), ?_⟩
  exact fun v hv ↦ a.pos (φ x) (dm φ x v) (fun e ↦
    hv (h.invertible.injective (e.trans (map_zero _).symm)))

theorem reg_of_dm (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ) (hi : (dm φ x).IsInvertible) :
    Reg φ x := by
  let c := chartAt E (φ x)
  have hx : φ x ∈ c.source := mem_chart_source _ _
  have hc : ∀ᶠ y in 𝓝 (φ x), ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c y :=
    (eventually_mem_set.mpr (c.open_source.mem_nhds hx)).mono fun _ hy ↦
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
  let f := c ∘ φ
  have hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y :=
    ((h x).continuousAt.eventually hc).mono fun y hy ↦
      contMDiffAt_iff_contDiffAt.mp (hy.comp y (h y))
  have hd : fderiv ℝ f x = dm φ x := by
    have he : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c (φ x) = ContinuousLinearMap.id ℝ E :=
      mfderiv_extChartAt_self (I := 𝓘(ℝ,E)) (x := φ x)
    unfold f
    rw [← mfderiv_eq_fderiv, mfderiv_comp _ (hc.self_of_nhds.mdifferentiableAt (by simp))
      ((h _).mdifferentiableAt (by simp)), he]
    rfl
  obtain ⟨g, h1, h2⟩ := inv_local hs (hd.symm ▸ hi)
  refine ⟨h, g ∘ c, h1, ?_⟩
  have ht : Tendsto (g ∘ c) (𝓝 (φ x)) (𝓝 x) := by
    have h' : ContinuousAt (g ∘ c) (φ x) :=
      h2.self_of_nhds.1.continuousAt.comp (f := c) hc.self_of_nhds.continuousAt
    have he : (g ∘ c) (φ x) = x := h1.self_of_nhds
    simpa only [ContinuousAt, he] using h'
  filter_upwards [hc, hc.self_of_nhds.continuousAt.eventually h2,
    c.open_source.mem_nhds hx, ht.eventually ((h x).continuousAt.eventually
      (eventually_mem_set.mpr (c.open_source.mem_nhds hx)))] with y hy hy' hym hyp
  exact ⟨(contMDiffAt_iff_contDiffAt.mpr hy'.1).comp _ hy, c.injOn hyp hym hy'.2⟩
theorem exists_reg (y : M) : ∃ (φ : E → M) (x : E), φ x = y ∧ Reg φ x := by
  let c := chartAt E y
  have hy : y ∈ c.source := mem_chart_source _ _
  obtain ⟨ρ, hr, he, hm⟩ := squeeze_nbhd (c.open_target.mem_nhds (c.map_source hy))
  have h₁ : ∀ᶠ z in 𝓝 (c y), (c.symm ∘ ρ) z = c.symm z :=
    he.mono fun _ hz ↦ congrArg c.symm hz
  have h₂ : (c.symm ∘ ρ) (c y) = y := h₁.self_of_nhds.trans (c.left_inv hy)
  refine ⟨c.symm ∘ ρ, c y, h₂, ?_, c, ?_, ?_⟩
  · intro z
    exact (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (hm z))).comp z
      (contMDiffAt_iff_contDiffAt.mpr hr.contDiffAt)
  · filter_upwards [h₁, c.eventually_right_inverse (c.map_source hy)] with z hz hz'
    rwa [hz]
  · rw [h₂]
    filter_upwards [c.open_source.mem_nhds hy, (c.continuousAt hy).eventually h₁] with z hz hz'
    exact ⟨contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hz), hz'.trans (c.left_inv hz)⟩

theorem exists_normal (a : Met E M) (y : M) :
    ∃ φ : E → M, φ 0 = y ∧ NChart a φ := by
  obtain ⟨φ, x, hx, hr⟩ := exists_reg (E := E) y
  obtain ⟨U, hu⟩ := exists_on (hr.riem a).sy (hr.riem a).pos
  obtain ⟨e, he, hc, he'⟩ := localExp (hr.ev.mono fun _ h ↦ h.riem a) U hu
  obtain ⟨ρ, hρ, hρ', hm⟩ :=
    squeeze_nbhd (s := {z | ContDiffAt ℝ ∞ e z}) hc
  have hs : ContDiff ℝ ∞ (e ∘ ρ) := contDiff_iff_contDiffAt.mpr fun z ↦
    (show ContDiffAt ℝ ∞ e (ρ z) from hm z).comp z hρ.contDiffAt
  have ht : (φ ∘ e ∘ ρ) =ᶠ[𝓝 0] (φ ∘ e) := hρ'.mono fun _ hz ↦ congrArg (φ ∘ e) hz
  refine ⟨φ ∘ e ∘ ρ, ht.self_of_nhds.trans ((congrArg φ he).trans hx),
    hr.smooth.comp (contMDiff_iff_contDiff.mpr hs), ?_⟩
  filter_upwards [hc, he', ht.eventually_nhds] with z hz hz' hzz u
  exact (pb_comp a hr.smooth hz hzz _ _).trans (hz' _)

theorem NChart.reg {a : Met E M} (h : NChart a φ) : Reg φ 0 := by
  apply reg_of_dm h.1
  apply lin_inv
  intro u v he
  have hv := h.2.val (smooth_pb a h.1).contDiffAt
  have he' : inner ℝ (u-v) (u-v) = 0 := by
    change (innerSL ℝ : Bil E) (u-v) (u-v) = 0
    rw [← hv]
    change (show Bil E from a.inner (φ 0)) (dm φ 0 (u-v)) (dm φ 0 (u-v)) = 0
    simp [he]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp he')

theorem NChart.normal {a : Met E M} (h : NChart a φ) : Normal (PB a φ) :=
  ⟨h.reg.ev.mono fun _ hr ↦ hr.riem a, h.2⟩

theorem Reg.transition {y : E} (h : Reg φ x) (h' : Reg ψ y) (he : φ x = ψ y) :
    ∃ f : E → E, f x = y ∧ (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z ∧ φ z = ψ (f z)) ∧
      dm φ x = (dm ψ y).comp (fderiv ℝ f x) := by
  obtain ⟨χ, h1, h2⟩ := h'.inv
  rw [← he] at h2
  have hx : (χ ∘ φ) x = y := (congrArg χ he).trans h1.self_of_nhds
  have hz : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (χ ∘ φ) z ∧ φ z = ψ ((χ ∘ φ) z) :=
    ((h.smooth x).continuousAt.eventually h2).mono fun z hu ↦
      ⟨contMDiffAt_iff_contDiffAt.mp (hu.1.comp z (h.smooth z)), hu.2.symm⟩
  refine ⟨χ ∘ φ, hx, hz, ?_⟩
  have hh : φ =ᶠ[𝓝 x] ψ ∘ (χ ∘ φ) := hz.mono fun _ hu ↦ hu.2
  unfold dm
  rw [hh.mfderiv_eq, mfderiv_comp _ ((h'.smooth _).mdifferentiableAt (by simp))
    ((contMDiffAt_iff_contDiffAt.mpr hz.self_of_nhds.1).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, hx]
  rfl

end ManifoldCalc

section Bracket
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {z : E} {X Y W : E → E} {f : E → F}

def Br (X Y : E → E) (z : E) : E := fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z)

theorem smoothBr (hx : ContDiffAt ℝ ∞ X z) (hy : ContDiffAt ℝ ∞ Y z) :
    ContDiffAt ℝ ∞ (Br X Y) z :=
  ((smoothD hy).clm_apply hx).sub ((smoothD hx).clm_apply hy)

theorem actBr (hf : ContDiffAt ℝ ∞ f z) (hx : ContDiffAt ℝ ∞ X z)
    (hy : ContDiffAt ℝ ∞ Y z) :
    fderiv ℝ (fun q ↦ fderiv ℝ f q (Y q)) z (X z) -
      fderiv ℝ (fun q ↦ fderiv ℝ f q (X q)) z (Y z) = fderiv ℝ f z (Br X Y z) := by
  rw [da (df (smoothD hf)) (df hy), da (df (smoothD hf)) (df hx), dsymm hf]
  unfold Br
  rw [map_sub]
  abel

theorem jacobi (hx : ContDiffAt ℝ ∞ X z) (hy : ContDiffAt ℝ ∞ Y z)
    (hw : ContDiffAt ℝ ∞ W z) :
    Br X (Br Y W) z = Br Y (Br X W) z - Br W (Br X Y) z := by
  have e₁ := actBr hw hx hy
  have e₂ := actBr hx hy hw
  have e₃ := actBr hy hx hw
  unfold Br at *
  rw [fderiv_fun_sub ((df (smoothD hw)).clm_apply (df hy)) ((df (smoothD hy)).clm_apply (df hw)),
    fderiv_fun_sub ((df (smoothD hw)).clm_apply (df hx)) ((df (smoothD hx)).clm_apply (df hw)),
    fderiv_fun_sub ((df (smoothD hy)).clm_apply (df hx)) ((df (smoothD hx)).clm_apply (df hy))]
  simp only [ContinuousLinearMap.sub_apply, ← e₁, ← e₂, ← e₃]
  abel

theorem pushBr {X' Y' : F → F} (hf : ContDiffAt ℝ ∞ f z) (hx : ContDiffAt ℝ ∞ X z)
    (hy : ContDiffAt ℝ ∞ Y z) (hx' : ContDiffAt ℝ ∞ X' (f z))
    (hy' : ContDiffAt ℝ ∞ Y' (f z))
    (ex : ∀ᶠ q in 𝓝 z, fderiv ℝ f q (X q) = X' (f q))
    (ey : ∀ᶠ q in 𝓝 z, fderiv ℝ f q (Y q) = Y' (f q)) :
    fderiv ℝ f z (Br X Y z) = Br X' Y' (f z) := by
  have dx : (fun q ↦ fderiv ℝ f q (X q)) =ᶠ[𝓝 z] (fun q ↦ X' (f q)) := ex
  have dy : (fun q ↦ fderiv ℝ f q (Y q)) =ᶠ[𝓝 z] (fun q ↦ Y' (f q)) := ey
  rw [← actBr hf hx hy, dx.fderiv_eq, dy.fderiv_eq, dcomp (df hy') (df hf),
    dcomp (df hx') (df hf), ex.self_of_nhds, ey.self_of_nhds]
  rfl

theorem dprod {g : E → H} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (v : E) : fderiv ℝ (fun q ↦ (f q, g q)) z v =
      (fderiv ℝ f z v, fderiv ℝ g z v) := by
  rw [hf.fderiv_prodMk hg]
  rfl

theorem dclm {g : E → H →L[ℝ] F} {h : E → F →L[ℝ] F}
    (hh : DifferentiableAt ℝ h z) (hg : DifferentiableAt ℝ g z) (v : E) :
    fderiv ℝ (fun q ↦ (h q).comp (g q)) z v =
      (h z).comp (fderiv ℝ g z v) + (fderiv ℝ h z v).comp (g z) := by
  rw [fderiv_clm_comp hh hg]
  rfl

theorem cprod {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F →L[ℝ] G} {g : E → F →L[ℝ] H}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun q ↦ (f q).prod (g q)) z :=
  (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := F) (F := G) (G := H) ℝ).contDiff.contDiffAt.comp
    z (hf.prodMk hg)

end Bracket

abbrev Z (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := (ℝ × E) × Lin E
abbrev Conn (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] Lin E

structure Fields (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  C : ℝ × E → Conn E
  J : ℝ × E → Lin E

namespace Fields


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Fields E)

def X (u : E) (z : Z E) : Z E := ((0, z.2 u), -((D.C z.1 (z.2 u)).comp z.2))

def T (z : Z E) : Z E := ((1, 0), (D.J z.1).comp z.2)

def V (A : Lin E) (z : Z E) : Z E := (0, z.2.comp A)

def xL (z : Z E) : E →L[ℝ] Z E :=
  ((0 : E →L[ℝ] ℝ).prod z.2).prod
    (-(((ContinuousLinearMap.compL ℝ E E E).flip z.2).comp ((D.C z.1).comp z.2)))

def vL (z : Z E) : Lin E →L[ℝ] Z E :=
  (0 : Lin E →L[ℝ] ℝ × E).prod ((ContinuousLinearMap.compL ℝ E E E) z.2)

theorem xL_apply (z : Z E) (v : E) : D.xL z v = D.X v z := rfl
theorem vL_apply (z : Z E) (A : Lin E) : vL z A = V A z := rfl

structure Good (z : Z E) : Prop where
  c : ContDiffAt ℝ ∞ D.C z.1
  j : ContDiffAt ℝ ∞ D.J z.1
  sy : ∀ u v, D.C z.1 u v = D.C z.1 v u
  inv : z.2.IsInvertible

variable {D} {z : Z E}

theorem Good.xL_smooth (h : D.Good z) : ContDiffAt ℝ ∞ D.xL z := by
  have hd : ContDiffAt ℝ ∞ (fun y : Z E ↦ D.C y.1) z := h.c.comp z contDiffAt_fst
  have hc := (ContinuousLinearMap.compL ℝ E E E).flip.contDiff.contDiffAt.comp (n := ∞) z
    contDiffAt_snd
  exact cprod (cprod contDiffAt_const contDiffAt_snd)
    (hc.clm_comp (hd.clm_comp contDiffAt_snd)).neg

theorem vL_smooth : ContDiffAt ℝ ∞ vL z :=
  cprod contDiffAt_const ((ContinuousLinearMap.compL ℝ E E E).contDiff.contDiffAt.comp
    z contDiffAt_snd)

theorem Good.x (h : D.Good z) (v : E) : ContDiffAt ℝ ∞ (D.X v) z :=
  h.xL_smooth.clm_apply (contDiffAt_const (c := v))

theorem Good.t (h : D.Good z) : ContDiffAt ℝ ∞ D.T z :=
  contDiffAt_const.prodMk ((h.j.comp z contDiffAt_fst).clm_comp contDiffAt_snd)

theorem smoothV (A : Lin E) : ContDiffAt ℝ ∞ (V A) z :=
  (vL_smooth (z := z)).clm_apply (contDiffAt_const (c := A))

theorem Good.dX (h : D.Good z) (u : E) (w : Z E) :
    fderiv ℝ (D.X u) z w = ((0, w.2 u),
      -((D.C z.1 (z.2 u)).comp w.2 +
        (D.C z.1 (w.2 u) + fderiv ℝ D.C z.1 w.1 (z.2 u)).comp z.2)) := by
  have a : DifferentiableAt ℝ (fun y : Z E ↦ y.2 u) z :=
    differentiableAt_snd.clm_apply (differentiableAt_const u)
  have b : DifferentiableAt ℝ (fun y : Z E ↦ D.C y.1) z := (df h.c).comp z (differentiableAt_fst (𝕜 := ℝ))
  have c := b.clm_apply a
  unfold X
  rw [dprod ((differentiableAt_const (0 : ℝ)).prodMk a) (c.clm_comp differentiableAt_snd).fun_neg,
    dprod (differentiableAt_const (0 : ℝ)) a, fderiv_fun_neg, ContinuousLinearMap.neg_apply,
    dclm c differentiableAt_snd, da b a]
  simp only [Function.comp_def, dac (f := fun y : Z E ↦ y.2) (x := z) differentiableAt_snd, dcomp (df h.c) differentiableAt_fst,
    fderiv_fst, fderiv_snd, fderiv_fun_const, ContinuousLinearMap.zero_apply]
  rfl

theorem Good.dT (h : D.Good z) (w : Z E) :
    fderiv ℝ D.T z w = (0, (D.J z.1).comp w.2 + (fderiv ℝ D.J z.1 w.1).comp z.2) := by
  have a : DifferentiableAt ℝ (fun y : Z E ↦ D.J y.1) z := (df h.j).comp z (differentiableAt_fst (𝕜 := ℝ))
  unfold T
  rw [dprod (differentiableAt_const ((1 : ℝ), (0 : E))) (a.clm_comp differentiableAt_snd), dclm a differentiableAt_snd]
  simp only [Function.comp_def, dcomp (df h.j) differentiableAt_fst, fderiv_fst, fderiv_snd,
    fderiv_fun_const, ContinuousLinearMap.zero_apply]
  rfl

theorem dV (A : Lin E) (w : Z E) : fderiv ℝ (V A) z w = V A w := by
  unfold V
  rw [dprod (differentiableAt_const _) (differentiableAt_snd.clm_comp (differentiableAt_const A)),
    dclm differentiableAt_snd (differentiableAt_const A)]
  simp [fderiv_snd]

theorem Good.vx (h : D.Good z) (A : Lin E) (u : E) :
    Br (V A) (D.X u) z = D.X (A u) z := by
  rw [Br, h.dX, dV]
  ext <;> simp [X, V]

theorem Good.vt (h : D.Good z) (A : Lin E) : Br (V A) D.T z = 0 := by
  rw [Br, h.dT, dV]
  ext <;> simp [V, T]

theorem vv (A B : Lin E) :
    Br (V A) (V B) z = V (A.comp B - B.comp A) z := by
  rw [Br, dV, dV]
  ext <;> simp [V]

variable (D)

def R (u v : E) (z : Z E) : Lin E := z.2.inverse.comp (Br (D.X u) (D.X v) z).2

def s (u : E) (z : Z E) : E := z.2.inverse (D.J z.1 (z.2 u))

def P (u : E) (z : Z E) : Lin E :=
  z.2.inverse.comp ((Br D.T (D.X u) z).2 - (D.X (D.s u z) z).2)

variable {D}

theorem Good.xx (h : D.Good z) (u v : E) :
    Br (D.X u) (D.X v) z = V (D.R u v z) z := by
  apply Prod.ext
  · rw [Br, h.dX, h.dX]
    simp [X, V, h.sy (z.2 u)]
  · ext w
    exact (h.inv.self_apply_inverse _).symm

theorem Good.tx (h : D.Good z) (u : E) :
    Br D.T (D.X u) z = D.X (D.s u z) z + V (D.P u z) z := by
  apply Prod.ext
  · rw [Br, h.dX, h.dT]
    simp [X, V, T, s, h.inv.self_apply_inverse]
  · ext w
    change _ = (D.X (D.s u z) z).2 w +
      z.2 (z.2.inverse (((Br D.T (D.X u) z).2 - (D.X (D.s u z) z).2) w))
    rw [h.inv.self_apply_inverse, ContinuousLinearMap.sub_apply]
    abel

theorem Good.split (h : D.Good z) {u v : E} {A B : Lin E}
    (he : D.X u z + V A z = D.X v z + V B z) : u = v ∧ A = B := by
  have hu : u = v := h.inv.injective (by
    simpa [X, V] using congrArg (fun y : Z E ↦ y.1.2) he)
  subst v
  exact ⟨rfl, ContinuousLinearMap.ext fun w ↦ h.inv.injective
    (congrArg (fun y : Z E ↦ y.2 w) (add_left_cancel he))⟩

variable [FiniteDimensional ℝ E]

theorem Good.smoothInv (h : D.Good z) :
    ContDiffAt ℝ ∞ (fun q : Z E ↦ q.2.inverse) z :=
  h.inv.contDiffAt_map_inverse.comp _ contDiffAt_snd

theorem Good.smR (h : D.Good z) (u v : E) : ContDiffAt ℝ ∞ (D.R u v) z :=
  h.smoothInv.clm_comp (smoothBr (h.x u) (h.x v)).snd

theorem Good.sms (h : D.Good z) (u : E) : ContDiffAt ℝ ∞ (D.s u) z :=
  h.smoothInv.clm_apply ((h.j.comp z contDiffAt_fst).clm_apply
    (contDiffAt_snd.clm_apply (contDiffAt_const (c := u))))

theorem Good.smP (h : D.Good z) (u : E) : ContDiffAt ℝ ∞ (D.P u) z :=
  h.smoothInv.clm_comp ((smoothBr h.t (h.x u)).snd.sub
    (h.xL_smooth.clm_apply (h.sms u)).snd)

theorem R_flip (u v : E) : D.R u v z = -D.R v u z := by
  ext w
  simp [R, Br, map_sub, neg_sub]
theorem Good.R_apply (h : D.Good z) (u v w : E) :
    z.2 (D.R u v z w) =
      fderiv ℝ D.C z.1 (0, z.2 v) (z.2 u) (z.2 w) -
      fderiv ℝ D.C z.1 (0, z.2 u) (z.2 v) (z.2 w) +
      D.C z.1 (z.2 v) (D.C z.1 (z.2 u) (z.2 w)) -
      D.C z.1 (z.2 u) (D.C z.1 (z.2 v) (z.2 w)) := by
  change z.2 (z.2.inverse ((Br (D.X u) (D.X v) z).2 w)) = _
  rw [h.inv.self_apply_inverse, Br, h.dX, h.dX]
  simp [X, h.sy (z.2 u) (z.2 v)]
  abel

theorem Good.rL (h : D.Good z) (v : E) :
    ∃ L : E →ₗ[ℝ] Lin E, ∀ u, L u = D.R u v z := by
  refine ⟨⟨⟨fun u ↦ D.R u v z, ?_⟩, ?_⟩, fun _ ↦ rfl⟩
  · intro u u'
    ext w
    apply h.inv.injective
    rw [ContinuousLinearMap.add_apply, map_add, h.R_apply, h.R_apply, h.R_apply]
    simp only [map_add, show (0, z.2 u + z.2 u') = ((0 : ℝ), z.2 u) + (0, z.2 u') by simp,
      ContinuousLinearMap.add_apply]
    abel
  · intro c u
    change D.R (c • u) v z = c • D.R u v z
    ext w
    apply h.inv.injective
    rw [ContinuousLinearMap.smul_apply, map_smul, h.R_apply, h.R_apply]
    simp only [map_smul, show (0, c • z.2 u) = c • ((0 : ℝ), z.2 u) by simp,
      ContinuousLinearMap.smul_apply, smul_sub, smul_add]

theorem brVar {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : Z E → F →L[ℝ] Z E} {g : Z E → F} (hL : ContDiffAt ℝ ∞ L z)
    (hg : ContDiffAt ℝ ∞ g z) (W : Z E → Z E) :
    Br W (fun y ↦ L y (g y)) z =
      Br W (fun y ↦ L y (g z)) z + L z (fderiv ℝ g z (W z)) := by
  rw [Br, Br, da (df hL) (df hg), dac (df hL)]
  abel

theorem brCongr {W Y Y' : Z E → Z E} (he : Y =ᶠ[𝓝 z] Y') : Br W Y z = Br W Y' z := by
  rw [Br, Br, he.fderiv_eq, he.self_of_nhds]

theorem brFlip (W Y : Z E → Z E) : Br W Y z = -Br Y W z := by
  rw [Br, Br, neg_sub]

theorem brXX (h : ∀ᶠ y in 𝓝 z, D.Good y) (W : Z E → Z E) (u v : E) :
    Br W (Br (D.X u) (D.X v)) z =
      Br W (V (D.R u v z)) z + V (fderiv ℝ (D.R u v) z (W z)) z := by
  have e : Br (D.X u) (D.X v) =ᶠ[𝓝 z] fun y ↦ vL y (D.R u v y) :=
    h.mono fun _ hy ↦ hy.xx u v
  exact (brCongr e).trans (brVar vL_smooth (h.self_of_nhds.smR u v) W)

theorem brTX (h : ∀ᶠ y in 𝓝 z, D.Good y) (w u : E) :
    Br (D.X w) (Br D.T (D.X u)) z =
      V (D.R w (D.s u z) z) z + D.X (fderiv ℝ (D.s u) z (D.X w z)) z +
      (-D.X (D.P u z w) z + V (fderiv ℝ (D.P u) z (D.X w z)) z) := by
  have d := h.self_of_nhds
  have e : Br D.T (D.X u) =ᶠ[𝓝 z] fun y ↦ D.xL y (D.s u y) + vL y (D.P u y) :=
    h.mono fun _ hy ↦ hy.tx u
  rw [brCongr e]
  have ha {f g : Z E → Z E} (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
      Br (D.X w) (fun y ↦ f y + g y) z = Br (D.X w) f z + Br (D.X w) g z := by
    rw [Br, Br, Br, fderiv_fun_add (df hf) (df hg), ContinuousLinearMap.add_apply, map_add]
    abel
  rw [ha (d.xL_smooth.clm_apply (d.sms u)) (vL_smooth.clm_apply (d.smP u)),
    brVar d.xL_smooth (d.sms u), brVar vL_smooth (d.smP u)]
  change Br _ (D.X _) _ + _ + (Br _ (V _) _ + _) = _
  rw [d.xx, brFlip (D.X w) (V _), d.vx]
  rfl

theorem bianchi (h : ∀ᶠ y in 𝓝 z, D.Good y) (k i j : E) :
    fderiv ℝ (D.R i j) z (D.X k z) =
      fderiv ℝ (D.R k j) z (D.X i z) - fderiv ℝ (D.R k i) z (D.X j z) := by
  have d := h.self_of_nhds
  have a := jacobi (d.x k) (d.x i) (d.x j)
  rw [brXX h, brXX h, brXX h, brFlip _ (V _), brFlip (D.X i) (V _),
    brFlip (D.X j) (V _), d.vx, d.vx, d.vx] at a
  refine (d.split (u := -(D.R i j z k)) (v := -(D.R k j z i) + D.R k i z j) ?_).2
  simp only [← xL_apply, ← vL_apply, map_neg, map_add, map_sub] at *
  rw [a]
  abel

theorem mixed (h : ∀ᶠ y in 𝓝 z, D.Good y) (i j : E) :
    D.P i z j - D.P j z i =
      fderiv ℝ (D.s i) z (D.X j z) - fderiv ℝ (D.s j) z (D.X i z) ∧
    fderiv ℝ (D.R i j) z (D.T z) =
      D.R (D.s i z) j z + D.R i (D.s j z) z +
        (fderiv ℝ (D.P j) z (D.X i z) - fderiv ℝ (D.P i) z (D.X j z)) := by
  have d := h.self_of_nhds
  have a := jacobi d.t (d.x i) (d.x j)
  rw [brXX h, brFlip D.T, d.vt, neg_zero, zero_add, brTX h, brTX h, R_flip j (D.s i z)] at a
  rw [eq_comm (a := D.P i z j - D.P j z i)]
  refine d.split ?_
  simp only [← xL_apply, ← vL_apply, map_neg, map_add, map_sub] at *
  rw [a]
  abel

theorem vertical (h : ∀ᶠ y in 𝓝 z, D.Good y) (A : Lin E) (i j : E) :
    fderiv ℝ (D.R i j) z (V A z) =
      D.R (A i) j z + D.R i (A j) z + ((D.R i j z).comp A - A.comp (D.R i j z)) := by
  have d := h.self_of_nhds
  have e (u : E) : Br (V A) (D.X u) =ᶠ[𝓝 z] D.X (A u) := h.mono fun _ hy ↦ hy.vx A u
  have a := jacobi (smoothV A) (d.x i) (d.x j)
  rw [brXX h, vv, brCongr (e i), brCongr (e j), d.xx, d.xx, R_flip j (A i)] at a
  refine (d.split (u := 0) (v := 0) ?_).2
  apply congrArg (fun x ↦ D.X 0 z + x)
  simp only [← vL_apply, map_sub, map_neg, map_add] at a ⊢
  rw [eq_sub_iff_add_eq'.mpr a]
  abel

structure Rel (D D' : Fields E) (f : Z E → Z E) (z : Z E) : Prop where
  sm : ContDiffAt ℝ ∞ f z
  x : ∀ u, fderiv ℝ f z (D.X u z) = D'.X u (f z)
  t : fderiv ℝ f z (D.T z) = D'.T (f z)
  v : ∀ A, fderiv ℝ f z (V A z) = V A (f z)

theorem rel_coeff {D' : Fields E} {f : Z E → Z E} (h : D.Good z) (h' : D'.Good (f z))
    (hf : ∀ᶠ y in 𝓝 z, Rel D D' f y) (u v : E) :
    D.R u v z = D'.R u v (f z) ∧ D.s u z = D'.s u (f z) ∧ D.P u z = D'.P u (f z) := by
  have a := hf.self_of_nhds
  have b := pushBr a.sm (h.x u) (h.x v) (h'.x u) (h'.x v)
    (hf.mono fun _ p ↦ p.x u) (hf.mono fun _ p ↦ p.x v)
  rw [h.xx, h'.xx, a.v] at b
  have c := pushBr a.sm h.t (h.x u) h'.t (h'.x u)
    (hf.mono fun _ p ↦ p.t) (hf.mono fun _ p ↦ p.x u)
  rw [h.tx, h'.tx, map_add, a.x, a.v] at c
  exact ⟨(h'.split (u := 0) (v := 0) (congrArg (fun x ↦ D'.X 0 (f z) + x) b)).2, h'.split c⟩
end Fields

section Natural


open Fields

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Ix (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Fin (Module.finrank ℝ E)

def e (i : Ix E) : E := stdOrthonormalBasis ℝ E i

def Skew (A : Lin E) : Prop := ∀ u v, inner ℝ (A u) v = -inner ℝ (A v) u

def Tang (P : Set (Z E)) (z w : Z E) : Prop :=
  ∃ γ : ℝ → Z E, γ 0 = z ∧ HasDerivAt γ w 0 ∧ ∀ᶠ t in 𝓝 0, γ t ∈ P

theorem Tang.der {P : Set (Z E)} {z w : Z E} (h : Tang P z w)
    {f g : Z E → ℝ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (he : ∀ᶠ y in 𝓝 z, y ∈ P → f y = g y) : fderiv ℝ f z w = fderiv ℝ g z w := by
  obtain ⟨γ, rfl, hd, hγ⟩ := h
  have heq : f ∘ γ =ᶠ[𝓝 0] g ∘ γ :=
    (hd.continuousAt.eventually he).mp (hγ.mono fun _ hp hm ↦ hm hp)
  exact (hf.hasFDerivAt.comp_hasDerivAt 0 hd).unique
    ((hg.hasFDerivAt.comp_hasDerivAt 0 hd).congr_of_eventuallyEq heq)

structure Patch (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  D : Fields E
  a : ℝ
  P : Set (Z E)
  near : ∀ z ∈ P, ∀ᶠ y in 𝓝 z, D.Good y
  tx : ∀ z ∈ P, ∀ u, Tang P z (D.X u z)
  tt : ∀ z ∈ P, Tang P z (D.T z)
  tv : ∀ z ∈ P, ∀ A, Skew A → Tang P z (V A z)
  pair : ∀ z ∈ P, ∀ i j u v, inner ℝ (D.R i j z u) v = inner ℝ (D.R u v z i) j
  trace : ∀ z ∈ P, ∀ u v, inner ℝ (D.s u z) v = ∑ k : Ix E, inner ℝ (D.R (e k) u z (e k)) v
  ps : ∀ z ∈ P, ∀ i, Skew (D.P i z)

namespace Patch

variable {p q : Patch E} {z : Z E}

theorem good (p : Patch E) (hz : z ∈ p.P) : p.D.Good z := (p.near _ hz).self_of_nhds

def Link (p q : Patch E) (l : Z E → Z E) (z : Z E) : Prop :=
  ∀ᶠ y in 𝓝 z, Rel p.D q.D l y ∧ y.1.1 - p.a = (l y).1.1 - q.a ∧ (y ∈ p.P → l y ∈ q.P)

theorem Link.near {l : Z E → Z E} (h : p.Link q l z) : ∀ᶠ y in 𝓝 z, p.Link q l y :=
  Eventually.eventually_nhds h

structure Point (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  p : Patch E
  z : Z E
  hz : z ∈ p.P

structure Ext (p : Patch E) (f : Point E → ℝ) (g : Z E → ℝ) : Prop where
  smooth : ∀ z ∈ p.P, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ g y
  val : ∀ z, ∀ h : z ∈ p.P, g z = f ⟨p, z, h⟩

structure Nice (f : Point E → ℝ) : Prop where
  ext : ∀ p : Patch E, ∃ g, p.Ext f g
  agree : ∀ (p q : Patch E) (l : Z E → Z E) (z : Z E) (hz : z ∈ p.P) (hz' : l z ∈ q.P),
    p.Link q l z → f ⟨p, z, hz⟩ = f ⟨q, l z, hz'⟩

theorem niceConst (c : ℝ) : Nice (fun _ : Point E ↦ c) :=
  ⟨fun _ ↦ ⟨fun _ ↦ c, fun _ _ ↦ Eventually.of_forall fun _ ↦ contDiffAt_const,
    fun _ _ ↦ rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩

def scalars (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Subalgebra ℝ (Point E → ℝ) where
  carrier := {f | Nice f}
  zero_mem' := niceConst 0
  one_mem' := niceConst 1
  algebraMap_mem' := niceConst
  add_mem' := by
    intro f g hf hg
    change Nice f at hf
    change Nice g at hg
    refine ⟨fun p ↦ ?_, fun p q l z h h' hl ↦
      congrArg₂ (· + ·) (hf.agree p q l z h h' hl) (hg.agree p q l z h h' hl)⟩
    obtain ⟨u, hu⟩ := hf.ext p
    obtain ⟨v, hv⟩ := hg.ext p
    exact ⟨fun y ↦ u y + v y, fun z h ↦ ((hu.smooth z h).and (hv.smooth z h)).mono
      fun _ k ↦ k.1.add k.2, fun z h ↦ congrArg₂ (· + ·) (hu.val z h) (hv.val z h)⟩
  mul_mem' := by
    intro f g hf hg
    change Nice f at hf
    change Nice g at hg
    refine ⟨fun p ↦ ?_, fun p q l z h h' hl ↦
      congrArg₂ (· * ·) (hf.agree p q l z h h' hl) (hg.agree p q l z h h' hl)⟩
    obtain ⟨u, hu⟩ := hf.ext p
    obtain ⟨v, hv⟩ := hg.ext p
    exact ⟨fun y ↦ u y * v y, fun z h ↦ ((hu.smooth z h).and (hv.smooth z h)).mono
      fun _ k ↦ k.1.mul k.2, fun z h ↦ congrArg₂ (· * ·) (hu.val z h) (hv.val z h)⟩

abbrev A (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :=
  ↥(scalars E)

def ev (p : Patch E) (z : Z E) (hz : z ∈ p.P) : A E →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : Point E ↦ ℝ) ⟨p, z, hz⟩).comp (scalars E).val

theorem ext {f g : A E} (h : ∀ (p : Patch E) z (hz : z ∈ p.P), p.ev z hz f = p.ev z hz g) :
    f = g := Subtype.ext (funext fun x ↦ h x.p x.z x.hz)

theorem nice (f : A E) : Nice f.val := f.property

def rep (p : Patch E) (f : A E) : Z E → ℝ := ((nice f).ext p).choose

theorem rep_ext (p : Patch E) (f : A E) : p.Ext f.val (p.rep f) := ((nice f).ext p).choose_spec

theorem rep_eq (f : A E) (hz : z ∈ p.P) : p.rep f z = p.ev z hz f := (p.rep_ext f).val z hz

theorem rep_sm (f : A E) (hz : z ∈ p.P) : ContDiffAt ℝ ∞ (p.rep f) z :=
  ((p.rep_ext f).smooth z hz).self_of_nhds

structure VF (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] where
  v : Patch E → Z E → Z E
  sm : ∀ (p : Patch E) z, z ∈ p.P → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (v p) y
  tan : ∀ (p : Patch E) z, z ∈ p.P → Tang p.P z (v p z)
  rel : ∀ (p q : Patch E) l z, p.Link q l z → fderiv ℝ l z (v p z) = v q (l z)

def hor (u : E) : VF E where
  v p := p.D.X u
  sm p z hz := (p.near z hz).mono fun _ hy ↦ hy.x u
  tan p z hz := p.tx z hz u
  rel _ _ _ _ h := (Eventually.self_of_nhds h).1.x u

def time (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    VF E where
  v p := p.D.T
  sm p z hz := (p.near z hz).mono fun _ hy ↦ hy.t
  tan p z hz := p.tt z hz
  rel _ _ _ _ h := (Eventually.self_of_nhds h).1.t

def rot (L : Lin E) (h : Skew L) : VF E where
  v _ := V L
  sm _ _ _ := Eventually.of_forall fun _ ↦ smoothV L
  tan p z hz := p.tv z hz L h
  rel _ _ _ _ h := (Eventually.self_of_nhds h).1.v L

namespace VF
variable (Y W : VF E)

def act (f : A E) : A E := by
  refine ⟨fun x ↦ fderiv ℝ (x.p.rep f) x.z (Y.v x.p x.z), ?_⟩
  refine ⟨fun p ↦ ⟨fun z ↦ fderiv ℝ (p.rep f) z (Y.v p z), fun z hz ↦ ?_,
    fun _ _ ↦ rfl⟩, fun p q l z hz hq hl ↦ ?_⟩
  · exact (((p.rep_ext f).smooth z hz).and (Y.sm p z hz)).mono fun _ h ↦
      (smoothD h.1).clm_apply h.2
  · have hd := df (Eventually.self_of_nhds hl).1.sm
    change fderiv ℝ (p.rep f) z (Y.v p z) = fderiv ℝ (q.rep f) (l z) (Y.v q (l z))
    rw [← Y.rel p q l z hl, ← dcomp (df (rep_sm f hq)) hd]
    apply (Y.tan p z hz).der (df (rep_sm f hz)) ((df (rep_sm f hq)).comp z hd)
    filter_upwards [hl, hl.near] with y h hy h'
    exact ((p.rep_ext f).val y h').trans (((nice f).agree p q l y h' (h.2.2 h') hy).trans
      ((q.rep_ext f).val (l y) (h.2.2 h')).symm)

theorem val (hz : z ∈ p.P) (f : A E) :
    p.ev z hz (Y.act f) = fderiv ℝ (p.rep f) z (Y.v p z) := rfl

theorem val' (hz : z ∈ p.P) (f : A E) {g : Z E → ℝ} (hg : DifferentiableAt ℝ g z)
    (he : ∀ y, ∀ h : y ∈ p.P, p.ev y h f = g y) :
    p.ev z hz (Y.act f) = fderiv ℝ g z (Y.v p z) :=
  (Y.tan p z hz).der (df (rep_sm f hz)) hg
    (Eventually.of_forall fun y h ↦ (rep_eq f h).trans (he y h))

def op : Derivation ℝ (A E) (A E) := by
  refine Derivation.mk' ⟨⟨Y.act, ?_⟩, ?_⟩ ?_
  · intro f g
    apply Patch.ext
    intro p z hz
    change p.ev z hz (Y.act (f + g)) = p.ev z hz (Y.act f + Y.act g)
    have a := df (rep_sm f hz)
    have b := df (rep_sm g hz)
    rw [Y.val' hz _ (a.fun_add b) (by intro y h; rw [map_add, rep_eq f h, rep_eq g h]),
      fderiv_fun_add a b, map_add, Y.val, Y.val]
    rfl
  · intro c f
    apply Patch.ext
    intro p z hz
    change p.ev z hz (Y.act (c • f)) = p.ev z hz (c • Y.act f)
    have a := df (rep_sm f hz)
    rw [Y.val' hz _ (g := fun y ↦ c • p.rep f y) (a.const_smul c) (by intro y h; rw [map_smul, rep_eq f h]),
      fderiv_fun_const_smul a c, map_smul, Y.val]
    rfl
  · intro f g
    apply Patch.ext
    intro p z hz
    change p.ev z hz (Y.act (f * g)) = p.ev z hz (f * Y.act g + g * Y.act f)
    have a := df (rep_sm f hz)
    have b := df (rep_sm g hz)
    rw [Y.val' hz _ (a.fun_mul b) (by intro y h; rw [map_mul, rep_eq f h, rep_eq g h]),
      fderiv_fun_mul a b, map_add, map_mul, map_mul, Y.val, Y.val, rep_eq f hz, rep_eq g hz]
    rfl

theorem eval (hz : z ∈ p.P) (f : A E) :
    p.ev z hz (Y.op f) = fderiv ℝ (p.rep f) z (Y.v p z) := rfl

theorem eval' (hz : z ∈ p.P) (f : A E) {g : Z E → ℝ} (hg : DifferentiableAt ℝ g z)
    (he : ∀ y, ∀ h : y ∈ p.P, p.ev y h f = g y) :
    p.ev z hz (Y.op f) = fderiv ℝ g z (Y.v p z) := Y.val' hz f hg he

theorem eval₂ (hz : z ∈ p.P) (f : A E) : p.ev z hz (Y.op (W.op f)) =
    fderiv ℝ (fun y ↦ fderiv ℝ (p.rep f) y (W.v p y)) z (Y.v p z) :=
  Y.eval' hz _ ((df (smoothD (rep_sm f hz))).clm_apply (df (W.sm p z hz).self_of_nhds))
    fun _ h ↦ W.eval h f

theorem comm (hz : z ∈ p.P) (f : A E) :
    p.ev z hz (Y.op (W.op f) - W.op (Y.op f)) = fderiv ℝ (p.rep f) z (Br (Y.v p) (W.v p) z) := by
  rw [map_sub, Y.eval₂, W.eval₂]
  exact actBr (rep_sm f hz) (Y.sm p z hz).self_of_nhds (W.sm p z hz).self_of_nhds

end VF

def make (g : Patch E → Z E → ℝ)
    (sm : ∀ p : Patch E, ∀ z ∈ p.P, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (g p) y)
    (rel : ∀ (p q : Patch E) l z, z ∈ p.P → l z ∈ q.P → p.Link q l z → g p z = g q (l z)) :
    A E :=
  ⟨fun x ↦ g x.p x.z, show Nice _ from
    ⟨fun p ↦ ⟨g p, sm p, fun _ _ ↦ rfl⟩, fun p q l z h h' ↦ rel p q l z h h'⟩⟩

def τ : A E := make (fun p z ↦ z.1.1 - p.a)
  (fun _ _ _ ↦ Eventually.of_forall fun _ ↦ contDiffAt_fst.fst.sub contDiffAt_const)
  (fun _ _ _ _ _ _ h ↦ (Eventually.self_of_nhds h).2.1)

def co (v : E) : E →L[ℝ] ℝ := (innerSL ℝ : Bil E).flip v

theorem co_eq (u v : E) : co v u = inner ℝ u v := rfl

theorem coeff {l : Z E → Z E} (h : z ∈ p.P) (h' : l z ∈ q.P) (hl : p.Link q l z)
    (i j : E) :
    p.D.R i j z = q.D.R i j (l z) ∧ p.D.s i z = q.D.s i (l z) ∧ p.D.P i z = q.D.P i (l z) :=
  rel_coeff (p.good h) (q.good h') (Eventually.mono hl fun _ a ↦ a.1) i j

def r (i j u v : E) : A E := make (fun p z ↦ co v (p.D.R i j z u))
  (fun p z hz ↦ (p.near z hz).mono fun y hy ↦ (co v).contDiff.contDiffAt.comp y
    ((hy.smR i j).clm_apply contDiffAt_const))
  (fun _ _ _ _ h h' hl ↦ by rw [(coeff h h' hl i j).1])

def S (i v : E) : A E := make (fun p z ↦ co v (p.D.s i z))
  (fun p z hz ↦ (p.near z hz).mono fun y hy ↦ (co v).contDiff.contDiffAt.comp y (hy.sms i))
  (fun _ _ _ _ h h' hl ↦ by rw [(coeff h h' hl i i).2.1])

def Pcomp (i u v : E) : A E := make (fun p z ↦ co v (p.D.P i z u))
  (fun p z hz ↦ (p.near z hz).mono fun y hy ↦ (co v).contDiff.contDiffAt.comp y
    ((hy.smP i).clm_apply contDiffAt_const))
  (fun _ _ _ _ h h' hl ↦ by rw [(coeff h h' hl i i).2.2])

theorem ev_r (hz : z ∈ p.P) (i j u v : E) :
    p.ev z hz (r i j u v) = co v (p.D.R i j z u) := rfl
theorem ev_s (hz : z ∈ p.P) (i j : E) : p.ev z hz (S i j) = co j (p.D.s i z) := rfl
theorem ev_p (hz : z ∈ p.P) (i u v : E) :
    p.ev z hz (Pcomp i u v) = co v (p.D.P i z u) := rfl
theorem ev_τ (hz : z ∈ p.P) : p.ev z hz τ = z.1.1 - p.a := rfl

theorem dco {f : Z E → E} (hf : DifferentiableAt ℝ f z) (v : E) (w : Z E) :
    fderiv ℝ (fun y ↦ co v (f y)) z w = co v (fderiv ℝ f z w) := by
  rw [dcomp (co v).differentiableAt hf, (co v).fderiv]

theorem dr (Y : VF E) (hz : z ∈ p.P) (i j u v : E) :
    p.ev z hz (Y.op (r i j u v)) = co v (fderiv ℝ (p.D.R i j) z (Y.v p z) u) := by
  have a := df ((p.good hz).smR i j)
  have b := a.clm_apply (differentiableAt_const u)
  rw [Y.eval' hz _ (g := fun y ↦ co v (p.D.R i j y u))
    ((co v).differentiableAt.comp z b) (fun _ h ↦ ev_r h i j u v), dco b, dac a]

theorem ds (Y : VF E) (hz : z ∈ p.P) (i v : E) :
    p.ev z hz (Y.op (S i v)) = co v (fderiv ℝ (p.D.s i) z (Y.v p z)) := by
  have a := df ((p.good hz).sms i)
  rw [Y.eval' hz _ (g := fun y ↦ co v (p.D.s i y))
    ((co v).differentiableAt.comp z a) (fun _ h ↦ ev_s h i v), dco a]

theorem dp (Y : VF E) (hz : z ∈ p.P) (i u v : E) :
    p.ev z hz (Y.op (Pcomp i u v)) = co v (fderiv ℝ (p.D.P i) z (Y.v p z) u) := by
  have a := df ((p.good hz).smP i)
  have b := a.clm_apply (differentiableAt_const u)
  rw [Y.eval' hz _ (g := fun y ↦ co v (p.D.P i y u))
    ((co v).differentiableAt.comp z b) (fun _ h ↦ ev_p h i u v), dco b, dac a]

theorem dτ (Y : VF E) (hz : z ∈ p.P) :
    p.ev z hz (Y.op τ) = (Y.v p z).1.1 := by
  have a := (differentiableAt_fst (𝕜 := ℝ) (p := z)).fst
  have b := differentiableAt_const (𝕜 := ℝ) (x := z) p.a
  rw [Y.eval' hz _ (a.fun_sub b) (fun _ h ↦ ev_τ h), fderiv_fun_sub a b,
    ContinuousLinearMap.sub_apply, dcomp differentiableAt_fst differentiableAt_fst,
    fderiv_fst, fderiv_fst, fderiv_fun_const]
  simp
theorem expand (u : E) : ∑ i : Ix E, co (e i) u • e i = u := by
  have h := (stdOrthonormalBasis ℝ E).sum_repr u
  simpa only [e, co_eq, real_inner_comm u, OrthonormalBasis.repr_apply_apply] using h

theorem expandMap {F : Type} [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (u : E) :
    L u = ∑ i : Ix E, co (e i) u • L (e i) := by
  simpa only [map_sum, map_smul] using (congrArg L (expand u)).symm

def mat (i j : E) : Lin E := (co i).smulRight j

theorem expandMat (L : Lin E) :
    ∑ i : Ix E, ∑ j : Ix E, co (e j) (L (e i)) • mat (e i) (e j) = L := by
  ext w
  simp only [ContinuousLinearMap.sum_apply, mat, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  refine Eq.trans ?_ (expandMap L.toLinearMap w).symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := congrArg (fun x : E ↦ co (e i) w • x) (expand (L (e i)))
  simpa only [Finset.smul_sum, smul_comm (co (e i) w)] using! h

def Aij (i j : E) : Lin E := (1 / 2 : ℝ) • (mat i j - mat j i)

theorem skewA (i j : E) : Skew (Aij i j) := by
  intro u v
  simp [Aij, mat, co_eq, inner_sub_left, real_inner_smul_left, real_inner_comm i,
    real_inner_comm j]
  ring

theorem expandA {L : Lin E} (h : Skew L) :
    ∑ i : Ix E, ∑ j : Ix E, co (e j) (L (e i)) • Aij (e i) (e j) = L := by
  simp only [Aij, smul_comm _ (1 / 2 : ℝ), ← Finset.smul_sum, smul_sub,
    Finset.sum_sub_distrib, expandMat]
  have he : ∑ i : Ix E, ∑ j : Ix E, co (e j) (L (e i)) • mat (e j) (e i) = -L := by
    rw [Finset.sum_comm, ← congrArg Neg.neg (expandMat L), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [co_eq, co_eq, h, neg_smul]
  rw [he, smul_neg, sub_neg_eq_add, ← add_smul]
  norm_num

theorem skewR (hz : z ∈ p.P) (i j : E) : Skew (p.D.R i j z) := by
  intro u v
  rw [p.pair z hz i j u v, p.pair z hz i j v u, R_flip u v, ContinuousLinearMap.neg_apply,
    inner_neg_left]

def turn (a b : E) := (rot (Aij a b) (skewA a b)).op

theorem decompV (hz : z ∈ p.P) (f : A E) {L : Lin E} (h : Skew L) :
    fderiv ℝ (p.rep f) z (V L z) =
      ∑ i : Ix E, ∑ j : Ix E, co (e j) (L (e i)) * p.ev z hz (turn (e i) (e j) f) := by
  rw [← vL_apply]
  have a := congrArg (fun B ↦ fderiv ℝ (p.rep f) z (vL z B)) (expandA h)
  simpa only [map_sum, map_smul, smul_eq_mul] using! a.symm

theorem decompX (hz : z ∈ p.P) (f : A E) (u : E) :
    fderiv ℝ (p.rep f) z (p.D.X u z) =
      ∑ i : Ix E, co (e i) u * p.ev z hz ((hor (e i)).op f) := by
  have a := congrArg (fun v ↦ fderiv ℝ (p.rep f) z (p.D.xL z v)) (expand u)
  simpa only [map_sum, map_smul, smul_eq_mul] using! a.symm

theorem hor_expand (u : E) (f : A E) :
    (hor u).op f = ∑ k : Ix E, co (e k) u • (hor (e k)).op f := by
  apply Patch.ext
  intro p z hz
  simpa only [map_sum, map_smul, smul_eq_mul] using! (decompX hz f u :
    p.ev z hz ((hor u).op f) = _)

theorem commXX (i j : E) (f : A E) :
    (hor i).op ((hor j).op f) - (hor j).op ((hor i).op f) =
      ∑ u : Ix E, ∑ v : Ix E, r i j (e u) (e v) * turn (e u) (e v) f := by
  apply Patch.ext
  intro p z hz
  rw [VF.comm]
  change fderiv ℝ _ _ (Br (p.D.X i) (p.D.X j) z) = _
  rw [(p.good hz).xx, decompV hz f (skewR hz i j)]
  simp only [map_sum, map_mul, ev_r]

theorem commTX (i : E) (f : A E) :
    (time E).op ((hor i).op f) - (hor i).op ((time E).op f) =
      (∑ k : Ix E, S i (e k) * (hor (e k)).op f) +
      ∑ u : Ix E, ∑ v : Ix E, Pcomp i (e u) (e v) * turn (e u) (e v) f := by
  apply Patch.ext
  intro p z hz
  rw [VF.comm]
  change fderiv ℝ _ _ (Br p.D.T (p.D.X i) z) = _
  rw [(p.good hz).tx, map_add, decompV hz f (p.ps z hz i), decompX hz f]
  simp only [map_sum, map_add, map_mul, ev_p, ev_s]

theorem commVX (a b i : E) (f : A E) :
    turn a b ((hor i).op f) - (hor i).op (turn a b f) ∈
      Submodule.span ℝ (range fun k : Ix E ↦ (hor (e k)).op f) := by
  have h : turn a b ((hor i).op f) - (hor i).op (turn a b f) =
      (hor (Aij a b i)).op f := by
    apply Patch.ext
    intro p z hz
    rw [turn, VF.comm]
    change fderiv ℝ _ _ (Br (V _) (p.D.X i) z) = _
    rw [(p.good hz).vx]
    rfl
  rw [h, hor_expand]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem expandR1 (hz : z ∈ p.P) (i j : E) :
    p.D.R i j z = ∑ k : Ix E, co (e k) i • p.D.R (e k) j z := by
  obtain ⟨L, hL⟩ := (p.good hz).rL j
  simpa only [hL] using expandMap L i

theorem expandR2 (hz : z ∈ p.P) (i j : E) :
    p.D.R i j z = ∑ k : Ix E, co (e k) j • p.D.R i (e k) z := by
  rw [R_flip i j, expandR1 hz j i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [R_flip (e k) i, smul_neg, neg_neg]

theorem r_expand1 (i j u v : E) : r i j u v =
    ∑ k : Ix E, co (e k) i • r (e k) j u v := by
  apply Patch.ext
  intro p z hz
  rw [ev_r, expandR1 hz]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ev_r]

theorem r_expand2 (i j u v : E) : r i j u v =
    ∑ k : Ix E, co (e k) j • r i (e k) u v := by
  apply Patch.ext
  intro p z hz
  rw [ev_r, expandR2 hz]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ev_r]

theorem r_pair (i j u v : E) : r i j u v = r u v i j :=
  Patch.ext fun p z hz ↦ p.pair z hz i j u v

def rBase (i j u v : Ix E) : A E := r (e i) (e j) (e u) (e v)

theorem r_span (i j u v : E) :
    r i j u v ∈ Submodule.span ℝ (range (asTuple rBase)) := by
  rw [r_expand1]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.smul_mem
  rw [r_expand2]
  apply Submodule.sum_mem
  intro b _
  apply Submodule.smul_mem
  rw [r_pair, r_expand1]
  apply Submodule.sum_mem
  intro c _
  apply Submodule.smul_mem
  rw [r_expand2]
  apply Submodule.sum_mem
  intro d _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(c, d, a, b), rfl⟩)

theorem turnR (a b i j u v : E) :
    turn a b (r i j u v) ∈ Submodule.span ℝ (range (asTuple rBase)) := by
  let L := Aij a b
  have he : turn a b (r i j u v) =
      r (L i) j u v + r i (L j) u v + (r i j (L u) v + r i j u (L v)) := by
    apply Patch.ext
    intro p z hz
    rw [turn, dr]
    change co v (fderiv ℝ (p.D.R i j) z (V L z) u) = _
    rw [vertical (p.near z hz)]
    simp only [map_add, ev_r, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, co_eq, inner_add_left, inner_sub_left]
    rw [show inner ℝ (L (p.D.R i j z u)) v = _ from skewA a b _ _, sub_neg_eq_add,
      real_inner_comm (p.D.R i j z u)]
  rw [he]
  exact Submodule.add_mem _ (Submodule.add_mem _ (r_span _ _ _ _) (r_span _ _ _ _))
    (Submodule.add_mem _ (r_span _ _ _ _) (r_span _ _ _ _))

theorem change_r (i j u v : E) :
    (time E).op (r i j u v) =
      (∑ k : Ix E, (S i (e k) * r (e k) j u v + S j (e k) * r i (e k) u v)) +
      ((hor i).op (Pcomp j u v) - (hor j).op (Pcomp i u v)) := by
  apply Patch.ext
  intro p z hz
  rw [dr]
  change co v (fderiv ℝ (p.D.R i j) z (p.D.T z) u) = _
  rw [(mixed (p.near z hz) i j).2, expandR1 hz (p.D.s i z), expandR2 hz i (p.D.s j z)]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, map_sub, map_mul, dp, ev_s, ev_r,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, Finset.sum_add_distrib]
  rfl

def frame (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Frame (Ix E) (A E) where
  X i := (hor (e i)).op
  T := (time E).op
  V i j := turn (e i) (e j)
  τ := τ
  r := rBase
  s i j := S (e i) (e j)
  p i j k := Pcomp (e i) (e j) (e k)
  Xτ i := Patch.ext fun _ _ hz ↦ by rw [dτ, map_zero]; rfl
  Tτ := Patch.ext fun _ _ hz ↦ by rw [dτ, map_one]; rfl
  XX i j f := commXX _ _ f
  TX i f := commTX _ f
  VX a b i f := commVX _ _ _ f
  Vr _ _ _ _ _ _ := turnR _ _ _ _ _ _
  trace_eq i j := Patch.ext fun p z hz ↦ by
    rw [map_sum]
    exact p.trace z hz (e i) (e j)
  pair_symm i j u v := r_pair _ _ _ _
  p_skew i j k := Patch.ext fun p z hz ↦ by
    rw [map_neg]
    exact p.ps z hz (e i) (e j) (e k)
  bianchi k i j u v := by
    apply Patch.ext
    intro p z hz
    unfold rBase
    rw [map_sub, dr, dr, dr]
    change co (e v) (fderiv ℝ (p.D.R _ _) z (p.D.X (e k) z) (e u)) = _
    rw [Fields.bianchi (p.near z hz), ContinuousLinearMap.sub_apply, map_sub]
    rfl
  mixed i j k := by
    apply Patch.ext
    intro p z hz
    rw [map_sub, map_sub, ds, ds, ev_p, ev_p, ← map_sub, (mixed (p.near z hz) _ _).1,
      map_sub]
    rfl
  evolution _ _ _ _ := change_r _ _ _ _
end Patch
end Natural

section Family

open Fields

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Family (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ℝ × E → Bil E

def slice (B : Family E) (t : ℝ) : E → Bil E := fun x ↦ B (t,x)

def fld (B : Family E) : Fields E where
  C x := christoffelMap (slice B x.1) x.2
  J x := (B x).inverse.comp ((-1/2 : ℝ) • (fderiv ℝ B x (1,0)))

structure Valid (B : Family E) (x : ℝ × E) : Prop where
  smooth : ContDiffAt ℝ ∞ B x
  symm : ∀ᶠ y in 𝓝 x, ∀ u v, B y u v = B y v u
  pos : ∀ v ≠ 0, 0 < B x v v

variable {B Q : Family E} {x : ℝ × E} {z : Z E}

theorem Valid.sl (h : Valid B x) : Riem (slice B x.1) x.2 := by
  exact ⟨h.smooth.comp _ (contDiffAt_const.prodMk contDiffAt_id),
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually h.symm, h.pos⟩

theorem smoothC {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {B : ℝ × V → Bil V} {x : ℝ × V}
    (hb : ContDiffAt ℝ ∞ B x) (hp : ∀ v ≠ 0, 0 < B x v v) :
    ContDiffAt ℝ ∞ (fun y : ℝ × V ↦ christoffelMap (fun z ↦ B (y.1,z)) y.2) x := by
  letI : NormedAddCommGroup (Bilinear V) := inferInstance
  letI : NormedSpace ℝ (Bilinear V) := inferInstance
  letI : NormedAddCommGroup (V →L[ℝ] Bilinear V) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := V) (F := Bilinear V)
  letI : NormedSpace ℝ (V →L[ℝ] Bilinear V) := ContinuousLinearMap.toNormedSpace
  let D : ℝ × V → V →L[ℝ] Bil V := fun y ↦ fderiv ℝ ((fun z ↦ B (y.1,z))) y.2
  have hd : ContDiffAt ℝ ∞ (Function.uncurry (fun y : ℝ × V ↦ (fun z ↦ B (y.1,z)))) (x,x.2) :=
    hb.comp _ ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  have hD : ContDiffAt ℝ ∞ D x := hd.fderiv contDiffAt_snd (by simp)
  have hI : ContDiffAt ℝ ∞ (fun y ↦ (B y).inverse) x :=
    (invertible_positive (B x) hp).contDiffAt_map_inverse.comp x hb
  let flipOuter : (V →L[ℝ] Bilinear V) →L[ℝ] V →L[ℝ] Bilinear V :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V (V →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hflip : ContDiffAt ℝ ∞ (fun y ↦ (D y).flip) x :=
    flipOuter.contDiff.contDiffAt.comp x hD
  let flipInner : Bilinear V →L[ℝ] Bilinear V :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hK := (hD.add hflip).sub ((contDiffAt_const (c := flipInner)).clm_comp hflip)
  have hC := (ContinuousLinearMap.compL ℝ V (V →L[ℝ] ℝ) V).contDiff.contDiffAt.comp x hI
  exact hC.clm_comp ((contDiffAt_const (c := (1 / 2 : ℝ))).smul hK)

theorem Valid.c (h : Valid B x) : ContDiffAt ℝ ∞ (fld B).C x := smoothC h.smooth h.pos

theorem Valid.j (h : Valid B x) : ContDiffAt ℝ ∞ (fld B).J x :=
  ((invertible_positive _ h.pos).contDiffAt_map_inverse.comp x h.smooth).clm_comp
    ((contDiffAt_const (c := (-1/2 : ℝ))).smul ((smoothD h.smooth).clm_apply
      (contDiffAt_const (c := ((1,0) : ℝ × E)))))

theorem Valid.good (h : Valid B z.1) (hi : z.2.IsInvertible) : (fld B).Good z :=
  ⟨h.c, h.j, h.sl.conn_sy, hi⟩

theorem Valid.j_apply (h : Valid B x) (u v : E) :
    B x ((fld B).J x u) v = -1/2 * fderiv ℝ B x (1,0) u v := by
  simp only [fld, ContinuousLinearMap.comp_apply,
    (invertible_positive _ h.pos).self_apply_inverse, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem dslice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F}
    (h : DifferentiableAt ℝ f x) (u : E) :
    fderiv ℝ (fun y ↦ f (x.1, y)) x.2 u = fderiv ℝ f x (0, u) := by
  rw [dcomp h ((differentiableAt_const _).prodMk differentiableAt_id)]
  have hd := dprod (z := x.2) (differentiableAt_const x.1) differentiableAt_id u
  change fderiv ℝ (Prod.mk x.1) x.2 u = _ at hd
  rw [hd]
  simp

theorem Valid.compat (h : Valid B x) (u v w : E) :
    fderiv ℝ B x (0,u) v w =
      B x ((fld B).C x u v) w + B x v ((fld B).C x u w) := by
  rw [← dslice (df h.smooth)]
  exact h.sl.compat u v w

theorem Valid.dtime (h : Valid B x) (u v : E) :
    fderiv ℝ B x (1,0) u v = fderiv ℝ B x (1,0) v u := by
  have he : (fun y ↦ B y u v) =ᶠ[𝓝 x] (fun y ↦ B y v u) :=
    h.symm.mono fun _ hy ↦ hy u v
  have hd := df h.smooth
  rw [← dac hd u, ← dac (hd.clm_apply (differentiableAt_const u)) v, he.fderiv_eq,
    dac (hd.clm_apply (differentiableAt_const v)), dac hd]

def gram (B : Family E) (z : Z E) : Bil E := (B z.1).bilinearComp z.2 z.2

theorem Valid.g (h : Valid B z.1) : ContDiffAt ℝ ∞ (gram B) z :=
  pull_smooth (h.smooth.comp _ contDiffAt_fst) contDiffAt_snd

theorem Valid.dg (h : Valid B z.1) (w : Z E) (u v : E) :
    fderiv ℝ (gram B) z w u v = B z.1 (z.2 u) (w.2 v) +
      (B z.1 (w.2 u) (z.2 v) + fderiv ℝ B z.1 w.1 (z.2 u) (z.2 v)) := by
  have h₁ := df h.g
  rw [← dac h₁ u, ← dac (h₁.clm_apply (differentiableAt_const u)) v]
  change fderiv ℝ (fun y : Z E ↦ B y.1 (y.2 u) (y.2 v)) z w = _
  have ha : DifferentiableAt ℝ (fun y : Z E ↦ B y.1) z := (df h.smooth).comp z
    differentiableAt_fst
  have hb (u : E) : DifferentiableAt ℝ (fun y : Z E ↦ y.2 u) z :=
    differentiableAt_snd.clm_apply (differentiableAt_const _)
  rw [da (ha.clm_apply (hb u)) (hb v), da ha (hb u),
    dcomp (df h.smooth) differentiableAt_fst, dac differentiableAt_snd,
    dac differentiableAt_snd, ContinuousLinearMap.add_apply, fderiv_fst, fderiv_snd]
  rfl

theorem Valid.dgx (h : Valid B z.1) (u : E) :
    fderiv ℝ (gram B) z ((fld B).X u z) = 0 := by
  ext v w
  rw [h.dg]
  simp only [X, h.compat, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
    map_neg, ContinuousLinearMap.zero_apply]
  ring

theorem Valid.dgt (h : Valid B z.1) :
    fderiv ℝ (gram B) z ((fld B).T z) = 0 := by
  ext v w
  rw [h.dg]
  simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply,
    h.symm.self_of_nhds (z.2 v), h.j_apply, h.dtime (z.2 w) (z.2 v)]
  ring

theorem Valid.dgv (h : Valid B z.1) (hon : ON (B z.1) z.2) (A : Lin E) :
    fderiv ℝ (gram B) z (V A z) = 0 ↔ Skew A := by
  have e (u v : E) :
      fderiv ℝ (gram B) z (V A z) u v = inner ℝ (A v) u + inner ℝ (A u) v := by
    rw [h.dg]
    simp only [V, ContinuousLinearMap.comp_apply, hon u (A v), hon (A u) v, map_zero,
      ContinuousLinearMap.zero_apply, add_zero, real_inner_comm u (A v)]
  constructor
  · intro hd u v
    have h' := e u v
    rw [hd, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply] at h'
    linarith
  · intro hs
    ext u v
    rw [e, hs v u, neg_add_cancel]
    rfl

theorem skewP (h : ∀ᶠ y in 𝓝 z, Valid B y.1) (hon : ON (B z.1) z.2) (u : E) :
    Skew ((fld B).P u z) := by
  have b := h.self_of_nhds
  have g := b.good hon.inv
  rw [← b.dgv hon]
  have hx : (fun y ↦ fderiv ℝ (gram B) y ((fld B).X u y)) =ᶠ[𝓝 z] fun _ ↦ 0 :=
    h.mono fun y hy ↦ hy.dgx (z := y) u
  have ht : (fun y ↦ fderiv ℝ (gram B) y ((fld B).T y)) =ᶠ[𝓝 z] fun _ ↦ 0 :=
    h.mono fun y hy ↦ hy.dgt (z := y)
  have e := actBr b.g g.t (g.x u)
  rw [g.tx, map_add, b.dgx, hx.fderiv_eq, ht.fderiv_eq] at e
  have hz : (0 : Bil E) + fderiv ℝ (gram B) z (V ((fld B).P u z) z) = 0 := by
    simpa using! e.symm
  exact (zero_add _).symm.trans hz

def frameSet (B : Family E) (s : Set (ℝ × E)) : Set (Z E) :=
  {z | z.1 ∈ s ∧ ON (B z.1) z.2}

theorem tang_gram {s : Set (ℝ × E)} {w : Z E}
    (hs : s ∈ 𝓝 z.1) (h : ∀ᶠ y in 𝓝 z, Valid B y.1) (hon : ON (B z.1) z.2)
    (hw : fderiv ℝ (gram B) z w = 0) : Tang (frameSet B s) z w := by
  letI : NormedAddCommGroup (Bil E) := inferInstance
  letI : NormedSpace ℝ (Bil E) := inferInstance
  letI : NormedAddCommGroup (Lin E) := inferInstance
  letI : NormedSpace ℝ (Lin E) := inferInstance
  obtain ⟨F, hf, hd, hF⟩ := near_on (E := E)
  let l (t : ℝ) := z + t • w
  have hl : l 0 = z := by simp [l]
  have dl : HasDerivAt l w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z
  have h0 : gram B (l 0) = innerSL ℝ := by
    rw [hl]
    exact ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext (hon u)
  have dg : HasDerivAt (fun t ↦ gram B (l t)) 0 0 := by
    have hg : DifferentiableAt ℝ (gram B) (l 0) := hl.symm ▸ df h.self_of_nhds.g
    have ht := hg.hasFDerivAt.comp_hasDerivAt (0 : ℝ) dl
    rw [hl, hw] at ht
    exact ht
  have df' : HasDerivAt (fun t ↦ F (gram B (l t))) 0 0 := by
    rw [← h0] at hd
    simpa using! hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) dg
  refine ⟨fun t ↦ ((l t).1, (l t).2.comp (F (gram B (l t)))), ?_, ?_, ?_⟩
  · dsimp only
    rw [h0, hf, hl, ContinuousLinearMap.comp_id]
  · have d₁ : HasDerivAt (fun t ↦ (l t).1) w.1 0 :=
      (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt _ dl
    have d₂ : HasDerivAt (fun t ↦ (l t).2) w.2 0 :=
      (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt _ dl
    simpa only [h0, hf, ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_zero, add_zero]
      using d₁.prodMk (d₂.clm_comp df')
  · have ht : Tendsto l (𝓝 0) (𝓝 z) := hl ▸ dl.continuousAt
    have hu : Tendsto (fun t ↦ gram B (l t)) (𝓝 0) (𝓝 (innerSL ℝ)) :=
      h0 ▸ dg.continuousAt
    filter_upwards [ht.eventually h, ht.eventually (continuousAt_snd.eventually (ev_inv hon.inv)),
      ht.eventually (continuousAt_fst.eventually (eventually_mem_set.mpr hs)), hu.eventually hF]
      with t ht hi hs' ht'
    refine ⟨hs', ht' (fun u v ↦ ht.symm.self_of_nhds _ _) (fun u ne ↦ ht.pos _ ?_)⟩
    intro he
    apply ne
    simpa using (hi.inverse_apply_self u).symm.trans (congrArg _ he)

theorem dtime_at {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F}
    (h : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t ↦ f (t,x.2)) (fderiv ℝ f x (1,0)) x.1 :=
  h.hasFDerivAt.comp_hasDerivAt (f := fun t ↦ (t,x.2)) x.1
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))

def liftMap (f : E → E) (z : Z E) : Z E :=
  ((z.1.1,f z.1.2), (fderiv ℝ f z.1.2).comp z.2)

variable {f : E → E}

theorem lift_sm (h : ContDiffAt ℝ ∞ f z.1.2) : ContDiffAt ℝ ∞ (liftMap f) z :=
  (contDiffAt_fst.fst.prodMk (h.comp z contDiffAt_fst.snd)).prodMk
    (((smoothD h).comp z contDiffAt_fst.snd).clm_comp contDiffAt_snd)

theorem dlift (h : ContDiffAt ℝ ∞ f z.1.2) (w : Z E) :
    fderiv ℝ (liftMap f) z w = ((w.1.1,fderiv ℝ f z.1.2 w.1.2),
      (fderiv ℝ f z.1.2).comp w.2 + (fderiv ℝ (fderiv ℝ f) z.1.2 w.1.2).comp z.2) := by
  have a : DifferentiableAt ℝ (fun y : Z E ↦ y.1.1) z := differentiableAt_fst.fst
  have b : DifferentiableAt ℝ (fun y : Z E ↦ y.1.2) z := differentiableAt_fst.snd
  have c : DifferentiableAt ℝ (fun y : Z E ↦ f y.1.2) z := (df h).comp z b
  have d : DifferentiableAt ℝ (fun y : Z E ↦ fderiv ℝ f y.1.2) z := (df (smoothD h)).comp z b
  unfold liftMap
  rw [dprod (a.prodMk c) (d.clm_comp differentiableAt_snd), dprod a c,
    dclm d differentiableAt_snd, dcomp (f := fun y : Z E ↦ y.1.2) (df h) b,
    dcomp (f := fun y : Z E ↦ y.1.2) (df (smoothD h)) b]
  simp only [dcomp (x := z) (f := Prod.fst) (g := Prod.fst) differentiableAt_fst differentiableAt_fst,
    dcomp (x := z) (f := Prod.fst) (g := Prod.snd) differentiableAt_snd differentiableAt_fst, fderiv_fst, fderiv_snd]
  rfl

def Pull (B Q : Family E) (f : E → E) (y : E) :=
  ∀ t u v, Q (t,f y) (fderiv ℝ f y u) (fderiv ℝ f y v) = B (t,y) u v

theorem Pull.J (hp : Pull B Q f x.2) (h : Valid B x) (k : Valid Q (x.1,f x.2))
    (u : E) : fderiv ℝ f x.2 ((fld B).J x u) =
      (fld Q).J (x.1,f x.2) (fderiv ℝ f x.2 u) := by
  let L := fderiv ℝ f x.2
  have hi : L.IsInvertible := by
    apply lin_inv
    intro a b e
    by_contra hn
    have he : Q (x.1, f x.2) (L (a - b)) (L (a - b)) = B x (a-b) (a-b) :=
      hp x.1 (a-b) (a-b)
    rw [map_sub, e, sub_self, map_zero] at he
    exact ne_of_gt (h.pos _ (sub_ne_zero.mpr hn)) he.symm
  apply k.sl.ext
  intro w
  obtain ⟨v, rfl⟩ : ∃ v, L v = w := ⟨_, hi.self_apply_inverse w⟩
  have d (q : ℝ × E) (M : Family E) (dM : Valid M q) (u v : E) :
      HasDerivAt (fun t ↦ M (t,q.2) u v) (fderiv ℝ M q (1,0) u v) q.1 := by
    have a := df dM.smooth
    have e := dtime_at ((a.clm_apply (differentiableAt_const u)).clm_apply
      (differentiableAt_const v))
    rw [dac (a.clm_apply (differentiableAt_const u)), dac a] at e
    exact e
  have e := (d x _ h u v).unique ((d _ _ k (L u) (L v)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (hp t u v).symm))
  change Q (x.1,f x.2) (L ((fld B).J x u)) (L v) =
    Q (x.1,f x.2) ((fld Q).J (x.1,f x.2) (L u)) (L v)
  rw [show Q (x.1,f x.2) (L ((fld B).J x u)) (L v) = B x ((fld B).J x u) v
    from hp _ _ _, h.j_apply, k.j_apply, e]

theorem rel_lift (hf : ContDiffAt ℝ ∞ f z.1.2) (hp : ∀ᶠ y in 𝓝 z.1.2, Pull B Q f y)
    (h : Valid B z.1) (k : Valid Q (liftMap f z).1) :
    Rel (fld B) (fld Q) (liftMap f) z := by
  refine ⟨lift_sm hf, ?_, ?_, ?_⟩
  · intro u
    rw [dlift hf]
    refine Prod.ext rfl ?_
    ext v
    have he := fderiv_fderiv_metric (B := slice B z.1.1) (Q := slice Q z.1.1)
      (df h.sl.smooth) (df k.sl.smooth) hf (hp.mono fun y hy ↦ hy z.1.1)
      k.sl.sy h.pos k.pos (z.2 u) (z.2 v)
    simp only [X, fld, liftMap, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.comp_apply, map_neg, christoffelMap_apply, he]
    abel
  · rw [dlift hf]
    simp only [T, liftMap, map_zero, ContinuousLinearMap.zero_comp, add_zero]
    refine Prod.ext rfl ?_
    ext u
    exact hp.self_of_nhds.J h k (z.2 u)
  · intro A
    rw [dlift hf]
    simp only [V, liftMap, Prod.fst_zero, Prod.snd_zero, map_zero,
      ContinuousLinearMap.zero_comp, add_zero]
    rfl

def center (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (t : ℝ) : Z E :=
  ((t,0), ContinuousLinearMap.id ℝ E)

theorem ON_center {t : ℝ} (h : Normal (slice B t)) :
    ON (B (center E t).1) (center E t).2 := by
  intro u v
  change slice B t 0 u v = _
  rw [h.val]
  rfl

theorem R_center {t : ℝ} (h : Valid B (t,0)) (n : Normal (slice B t)) (u v w q : E) :
    inner ℝ ((fld B).R u v (center E t) w) q = rZero (slice B t) u v w q := by
  have g : (fld B).Good (center E t) := h.good (ON_center n).inv
  have d (u : E) : fderiv ℝ (fld B).C (t,0) (0,u) =
      fderiv ℝ (christoffelMap (slice B t)) 0 u := (dslice (df h.c) u).symm
  have c (u v : E) : (fld B).C (t,0) u v = 0 := n.gamma_zero u v
  have e := g.R_apply u v w
  simp only [center, ContinuousLinearMap.id_apply, d, c, add_zero, sub_zero] at e
  rw [rZero, n.val]
  exact congrArg (fun y ↦ inner ℝ y q) e

theorem s_center {t : ℝ} (h : Valid B (t,0)) (n : Normal (slice B t))
    (he : HasDerivAt (fun s ↦ B (s,0)) ((3 : ℝ) • Δ (slice B t) 0) t) (u v : E) :
    inner ℝ ((fld B).s u (center E t)) v =
      ∑ k : Ix E, inner ℝ ((fld B).R (e k) u (center E t) (e k)) v := by
  simp only [R_center h n]
  unfold e
  rw [← n.trace_eq (stdOrthonormalBasis ℝ E)]
  have d := (dtime_at (df h.smooth)).unique he
  have a := h.j_apply u v
  rw [d, show B (t,0) = innerSL ℝ from n.val] at a
  simpa only [s, center, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply,
    neg_div] using! a


end Family

section Cylinder

open Fields

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

def flowB (G : ℝ → Met E M) (φ : E → M) : Family E := fun z ↦ PB (G z.1) φ z.2

def Ricci (G : ℝ → Met E M) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ φ, NChart (G t) φ →
    ContDiffOn ℝ ∞ (flowB G φ) (Icc a b ×ˢ univ) ∧
    HasDerivWithinAt (fun s ↦ PB (G s) φ 0) ((3 : ℝ) • Δ (PB (G t) φ) 0) (Icc a b) t

def Bound (a : Met E M) (m : ℕ) (K : ℝ) : Prop :=
  ∀ φ, NChart a φ → ‖iteratedFDeriv ℝ m (PB a φ) 0‖ ≤ K

def region (a b : ℝ) (φ : E → M) : Set (ℝ × E) :=
  {x | x.1 ∈ Ioo a b ∧ Reg φ x.2}

variable {φ ψ : E → M} {x : ℝ × E} {y : E} {z : Z E} {a b t K : ℝ} {G : ℝ → Met E M}

theorem region_near (h : x ∈ region a b φ) : region a b φ ∈ 𝓝 x :=
  Eventually.and (continuousAt_fst (p := x) (isOpen_Ioo.mem_nhds h.1))
    (continuousAt_snd.eventually h.2.ev)

def Transition (φ ψ : E → M) (f : E → E) (y : E) : Prop :=
  ∀ᶠ u in 𝓝 y, ContDiffAt ℝ ∞ f u ∧ φ u = ψ (f u)

theorem Transition.pull {f : E → E} (h : Transition φ ψ f y)
    (hψ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ψ) :
    ∀ᶠ u in 𝓝 y, Pull (flowB G φ) (flowB G ψ) f u := by
  filter_upwards [Eventually.eventually_nhds h] with x hx t u v
  exact (pb_comp (G t) hψ hx.self_of_nhds.1 (hx.mono fun _ p ↦ p.2) u v).symm

theorem NChart.orthogonal {g : Met E M} (h : NChart g φ) {U : Lin E}
    (ho : ∀ u v, inner ℝ (U u) (U v) = inner ℝ u v) : NChart g (φ ∘ U) := by
  refine ⟨h.1.comp (contMDiff_iff_contDiff.mpr U.contDiff), ?_⟩
  have ht : Tendsto U (𝓝 0) (𝓝 0) := by
    simpa using U.continuous.continuousAt.tendsto (x := 0)
  filter_upwards [ht.eventually h.2] with x hx v
  rw [pb_comp g h.1 (U.contDiff.contDiffAt (x := x)) EventuallyEq.rfl, U.fderiv, hx, ho]

theorem aligned {g : Met E M} (h : Reg φ y) {U : Lin E} (hu : ON (PB g φ y) U) :
    ∃ (ψ : E → M) (f : E → E), NChart g ψ ∧ Transition φ ψ f y ∧ f y = 0 ∧
      (fderiv ℝ f y).comp U = ContinuousLinearMap.id ℝ E := by
  obtain ⟨ψ, he, hn⟩ := exists_normal g (φ y)
  obtain ⟨f, hf, ht, _⟩ := h.transition hn.reg he.symm
  let L := (fderiv ℝ f y).comp U
  have hL : ∀ u v, inner ℝ (L u) (L v) = inner ℝ u v := by
    intro u v
    have e := pb_comp g hn.1 ht.self_of_nhds.1
      (show φ =ᶠ[𝓝 y] ψ ∘ f from ht.mono fun _ hz ↦ hz.2) (U u) (U v)
    rw [hf, hn.normal.val, hu u v] at e
    exact e.symm
  have hi : L.IsInvertible := ON.inv (B := innerSL ℝ) hL
  refine ⟨ψ ∘ L, L.inverse ∘ f, hn.orthogonal hL, ?_, by simp [hf], ?_⟩
  · filter_upwards [ht] with z hz
    refine ⟨L.inverse.contDiff.contDiffAt.comp z hz.1, ?_⟩
    simp only [Function.comp_apply, hi.self_apply_inverse, hz.2]
  · rw [fderiv_comp _ L.inverse.differentiableAt (df ht.self_of_nhds.1), L.inverse.fderiv]
    exact hi.inverse_comp_self

theorem Ricci.valid (h : Ricci G a b) (hx : x ∈ region a b φ) : Valid (flowB G φ) x := by
  refine ⟨?_, Eventually.of_forall fun _ ↦ pb_symm _ _ _, (hx.2.riem (G x.1)).pos⟩
  obtain ⟨ψ, he, hn⟩ := exists_normal (G x.1) (φ x.2)
  obtain ⟨f, hf, ht, _⟩ := hx.2.transition hn.reg he.symm
  have hp := Transition.pull (G := G) ht hn.1
  have hd := ht.self_of_nhds.1
  have hu : ContDiffAt ℝ ∞ (flowB G ψ) (x.1,f x.2) :=
    (h x.1 (Ioo_subset_Icc_self hx.1) ψ hn).1.contDiffAt
      (prod_mem_nhds (Icc_mem_nhds hx.1.1 hx.1.2) univ_mem)
  apply (pull_smooth (hu.comp x (contDiffAt_fst.prodMk (hd.comp x contDiffAt_snd)))
    ((smoothD hd).comp x contDiffAt_snd)).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually hp] with z hz
  exact ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ (hz z.1 u v).symm

theorem region_ev (h : z.1 ∈ region a b φ) : ∀ᶠ w in 𝓝 z, w.1 ∈ region a b φ :=
  continuousAt_fst (region_near h)

theorem Ricci.near (h : Ricci G a b) (hx : z.1 ∈ region a b φ) :
    ∀ᶠ w in 𝓝 z, Valid (flowB G φ) w.1 :=
  (region_ev hx).mono fun _ hw ↦ h.valid hw

theorem Ricci.nearRel (h : Ricci G a b) {f : E → E} (hx : z.1 ∈ region a b φ)
    (hy : (liftMap f z).1 ∈ region a b ψ) (hf : Transition φ ψ f z.1.2) :
    ∀ᶠ w in 𝓝 z, Rel (fld (flowB G φ)) (fld (flowB G ψ)) (liftMap f) w ∧
      (w ∈ frameSet (flowB G φ) (region a b φ) →
        liftMap f w ∈ frameSet (flowB G ψ) (region a b ψ)) := by
  have hc := (lift_sm (z := z) hf.self_of_nhds.1).continuousAt
  have hp := hf.pull (G := G) hy.2.smooth
  have hd : ContinuousAt (fun y : Z E ↦ y.1.2) z := continuousAt_fst.snd
  filter_upwards [region_ev hx, hc.eventually (region_ev hy), hd.eventually hf,
    hd.eventually hp.eventually_nhds] with w hw hv hf' hp'
  refine ⟨rel_lift hf'.1 hp' (h.valid hw) (h.valid hv), fun hm ↦ ⟨hv, ?_⟩⟩
  exact fun u v ↦ (hp'.self_of_nhds _ (w.2 u) (w.2 v)).trans (hm.2 u v)

theorem Ricci.represent (h : Ricci G a b) (hz : z ∈ frameSet (flowB G φ) (region a b φ)) :
    ∃ ψ : E → M, NChart (G z.1.1) ψ ∧
      (∀ i j u v, inner ℝ ((fld (flowB G φ)).R i j z u) v =
        rZero (PB (G z.1.1) ψ) i j u v) ∧
      (∀ u v, inner ℝ ((fld (flowB G φ)).s u z) v =
        ∑ k : Ix E, inner ℝ ((fld (flowB G φ)).R (e k) u z (e k)) v) := by
  obtain ⟨ψ, f, hn, ht, hf, he⟩ := aligned hz.1.2 (g := G z.1.1) hz.2
  have h0 : liftMap f z = center E z.1.1 := by rw [liftMap, he, hf]; rfl
  have h1 : (center E z.1.1).1 ∈ region a b ψ := ⟨hz.1.1, hn.reg⟩
  have vm := h.valid h1
  have nn : Normal (slice (flowB G ψ) z.1.1) := hn.normal
  have gd := vm.good (z := center E z.1.1) (ON_center nn).inv
  have rc := h.nearRel hz.1 (f := f) (ψ := ψ) (by rw [h0]; exact h1) ht
  have eq (i j : E) := rel_coeff ((h.valid hz.1).good (z := z) hz.2.inv)
    (show (fld (flowB G ψ)).Good (liftMap f z) by rw [h0]; exact gd)
    (rc.mono fun _ hw ↦ hw.1) i j
  simp only [h0] at eq
  refine ⟨ψ, hn, fun i j u v ↦ ?_, fun u v ↦ ?_⟩
  · rw [(eq i j).1]
    exact R_center vm nn i j u v
  · letI : NormedAddCommGroup (Bil E) := inferInstance
    letI : NormedSpace ℝ (Bil E) := inferInstance
    have hd := (h _ (Ioo_subset_Icc_self hz.1.1) ψ hn).2.hasDerivAt
      (Icc_mem_nhds hz.1.1.1 hz.1.1.2)
    rw [(eq u u).2.1, s_center vm nn hd]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [(eq (e k) u).1]

def Ricci.patch (h : Ricci G a b) (φ : E → M) (c : ℝ) : Patch E where
  D := fld (flowB G φ)
  a := c
  P := frameSet (flowB G φ) (region a b φ)
  near z hz := by
    filter_upwards [h.near hz.1, continuousAt_snd.eventually (ev_inv hz.2.inv)] with w hw hi
    exact hw.good hi
  tx z hz u := tang_gram (region_near hz.1) (h.near hz.1) hz.2 ((h.valid hz.1).dgx u)
  tt z hz := tang_gram (region_near hz.1) (h.near hz.1) hz.2 (h.valid hz.1).dgt
  tv z hz A ha := tang_gram (region_near hz.1) (h.near hz.1) hz.2
    (((h.valid hz.1).dgv hz.2 A).mpr ha)
  pair z hz i j u v := by
    obtain ⟨ψ, hn, he, _⟩ := h.represent hz
    rw [he, he, hn.normal.r_pair]
  trace z hz := by
    obtain ⟨_, _, _, ht⟩ := h.represent hz
    exact ht
  ps z hz i := skewP (h.near hz.1) hz.2 i

def unitBil (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Bil E := innerSL ℝ

theorem ON.small {B : Bil E} {U : Lin E} (h : ON B U)
    (hs : ‖B - unitBil E‖ < 1/2) : ‖U‖ ≤ 2 := by
  apply U.opNorm_le_bound (by norm_num)
  intro u
  have e := (((B - unitBil E) (U u)).le_opNorm (U u)).trans
    (mul_le_mul_of_nonneg_right ((B - unitBil E).le_opNorm (U u)) (norm_nonneg _))
  have g : |‖u‖ ^ 2 - ‖U u‖ ^ 2| ≤ 1/2 * ‖U u‖ * ‖U u‖ := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← h u u]
    exact e.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)) (norm_nonneg _))
  nlinarith [neg_le_abs (‖u‖ ^ 2 - ‖U u‖ ^ 2), norm_nonneg (U u), norm_nonneg u]

open Patch

namespace Ricci

variable (h : Ricci G a b) {c d : ℝ}

def points (h : Ricci G a b) (c : ℝ) (U : Set (ℝ × M)) : Set (Frame.Val (A E)) :=
  {v | ∃ (φ : E → M) (z : Z E) (hz : z ∈ (h.patch φ c).P),
    (z.1.1, φ z.1.2) ∈ U ∧ (h.patch φ c).ev z hz = v}

theorem transfer {z : Z E} (hz : z ∈ (h.patch φ c).P) {x : ℝ × E}
    (hx : x ∈ region a b ψ) (ht : z.1.1 = x.1) (he : φ z.1.2 = ψ x.2)
    (g : A E) : ∃ U, ON (flowB G ψ x) U ∧
      (h.patch ψ c).rep g (x,U) = (h.patch φ c).ev z hz g := by
  obtain ⟨f, hf, ht', _⟩ := Reg.transition hz.1.2 hx.2 he
  have h1 : (liftMap f z).1 = x := Prod.ext ht hf
  have h2 : (liftMap f z).1 ∈ region a b ψ := h1.symm ▸ hx
  have hr := h.nearRel hz.1 h2 ht'
  have hl : (h.patch φ c).Link (h.patch ψ c) (liftMap f) z :=
    hr.mono fun _ hv ↦ ⟨hv.1, rfl, hv.2⟩
  have hz' : liftMap f z ∈ (h.patch ψ c).P := hr.self_of_nhds.2 hz
  refine ⟨(liftMap f z).2, by rw [← h1]; exact hz'.2, ?_⟩
  rw [← h1, Prod.mk.eta, rep_eq g hz']
  exact ((nice g).agree _ _ _ _ hz hz' hl).symm

def box (G : ℝ → Met E M) (ψ : E → M) (K : Set (ℝ × E)) : Set (Z E) :=
  {w | w ∈ K ×ˢ Metric.closedBall (0 : Lin E) 2 ∧ gram (flowB G ψ) w = innerSL ℝ}

theorem box_mem {K : Set (ℝ × E)} (hk : K ⊆ region a b ψ) (hz : z ∈ box G ψ K) :
    z ∈ (h.patch ψ c).P :=
  ⟨hk hz.1.1, fun u v ↦ congrArg (fun B : Bil E ↦ B u v) hz.2⟩

include h in
theorem box_compact {K : Set (ℝ × E)} (hc : IsCompact K) (hk : K ⊆ region a b ψ) :
    IsCompact (box G ψ K) := by
  have h0 := hc.prod (isCompact_closedBall (0 : Lin E) 2)
  exact h0.of_isClosed_subset (h0.isClosed.isClosed_eq
    (f := gram (flowB G ψ)) (g := fun _ ↦ innerSL ℝ)
    (fun y hy ↦ (h.valid (hk hy.1)).g.continuousAt.continuousWithinAt)
    continuousOn_const) fun _ hz ↦ hz.1

theorem local_compact (g : A E) (hi : Icc c d ⊆ Ioo a b)
    (x : ℝ × M) (hx : x ∈ Icc c d ×ˢ (univ : Set M)) :
    ∃ U ∈ 𝓝[Icc c d ×ˢ (univ : Set M)] x, ∃ S : Set ℝ, IsCompact S ∧
      S ⊆ (fun v : Frame.Val (A E) ↦ v g) '' h.points c (Icc c d ×ˢ univ) ∧
      (fun v : Frame.Val (A E) ↦ v g) '' h.points c U ⊆ S := by
  obtain ⟨ψ, he, hn⟩ := exists_normal (G x.1) x.2
  have hg : (x.1, (0 : E)) ∈ region a b ψ := ⟨hi hx.1, hn.reg⟩
  have h0 : flowB G ψ (x.1, 0) = unitBil E := hn.normal.val
  letI : NormedAddCommGroup (Bil E) := inferInstance
  letI : NormedSpace ℝ (Bil E) := inferInstance
  have hn' : ∀ᶠ y in 𝓝 (x.1, (0 : E)), ‖flowB G ψ y - unitBil E‖ < 1/2 := by
    apply ((h.valid hg).smooth.continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds _)
    simp [h0]
  obtain ⟨K, ⟨hk, hck⟩, hsub⟩ := (compact_basis_nhds (x.1,(0 : E))).mem_iff.mp
    ((eventually_mem_set.mpr (region_near hg)).and hn')
  let J := K ∩ Icc c d ×ˢ (univ : Set E)
  have hc : IsCompact J := hck.inter_right (isClosed_Icc.prod isClosed_univ)
  have hj : J ⊆ region a b ψ := fun _ hy ↦ (hsub hy.1).1
  obtain ⟨χ, h1, h2⟩ := hn.reg.inv
  have hx0 : χ x.2 = 0 := he ▸ h1.self_of_nhds
  rw [he] at h2
  have ht : Tendsto (fun y : ℝ × M ↦ (y.1,χ y.2)) (𝓝 x) (𝓝 (x.1, (0 : E))) := by
    rw [← hx0]
    exact continuousAt_fst.prodMk_nhds (h2.self_of_nhds.1.continuousAt.comp continuousAt_snd)
  let U : Set (ℝ × M) := {y | (y.1,χ y.2) ∈ K ∧ ψ (χ y.2) = y.2} ∩ Icc c d ×ˢ univ
  have hu : U ∈ 𝓝[Icc c d ×ˢ (univ : Set M)] x := by
    rw [show U = _ from inter_comm _ _]
    exact inter_mem_nhdsWithin _ (Eventually.and (ht hk)
      (continuousAt_snd.eventually (h2.mono fun _ q ↦ q.2)))
  refine ⟨U, hu, (h.patch ψ c).rep g '' box G ψ J,
    (h.box_compact hc hj).image_of_continuousOn fun z hz ↦
      (rep_sm g (h.box_mem hj hz)).continuousAt.continuousWithinAt, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hz := h.box_mem (c := c) hj hw
    exact ⟨_, ⟨ψ, w, hz, ⟨hw.1.1.2.1, mem_univ _⟩, rfl⟩, (rep_eq g hz).symm⟩
  · rintro _ ⟨_, ⟨φ, z, hz, huv, rfl⟩, rfl⟩
    let p := (z.1.1, χ (φ z.1.2))
    have hp : p ∈ J := ⟨huv.1.1, huv.2.1, mem_univ _⟩
    obtain ⟨L, hL, hL'⟩ := h.transfer hz (hj hp) rfl huv.1.2.symm g
    have hl : L ∈ Metric.closedBall (0 : Lin E) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hL.small (hsub hp.1).2
    exact ⟨(p,L), ⟨⟨hp,hl⟩, ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext (hL u)⟩, hL'⟩

theorem compact_values [CompactSpace M] (g : A E) (hi : Icc c d ⊆ Ioo a b) :
    IsCompact ((fun v : Frame.Val (A E) ↦ v g) '' h.points c (Icc c d ×ˢ univ)) := by
  let V (U : Set (ℝ × M)) := (fun v : Frame.Val (A E) ↦ v g) '' h.points c U
  let S := Icc c d ×ˢ (univ : Set M)
  have hs : IsCompact S := isCompact_Icc.prod isCompact_univ
  have hv : ∃ T, IsCompact T ∧ T ⊆ V S ∧ V S ⊆ T := by
    refine hs.induction_on (p := fun U ↦ ∃ T, IsCompact T ∧ T ⊆ V S ∧ V U ⊆ T)
      ?_ ?_ ?_ (h.local_compact g hi)
    · refine ⟨∅, isCompact_empty, empty_subset _, ?_⟩
      rintro _ ⟨_, ⟨_, _, _, f, _⟩, _⟩
      exact f.elim
    · rintro U W hu ⟨T, ht, ht', ht''⟩
      refine ⟨T, ht, ht', Subset.trans (image_mono ?_) ht''⟩
      rintro _ ⟨φ, z, hz, hx, e⟩
      exact ⟨φ, z, hz, hu hx, e⟩
    · rintro U W ⟨T, ht, ht', ht''⟩ ⟨R, hr, hr', hr''⟩
      refine ⟨T ∪ R, ht.union hr, union_subset ht' hr', ?_⟩
      rintro _ ⟨v, ⟨φ, z, hz, hx | hx, e⟩, rfl⟩
      · exact Or.inl (ht'' ⟨v, ⟨φ, z, hz, hx, e⟩, rfl⟩)
      · exact Or.inr (hr'' ⟨v, ⟨φ, z, hz, hx, e⟩, rfl⟩)
  obtain ⟨T, ht, h1, h2⟩ := hv
  rw [Subset.antisymm h1 h2] at ht
  exact ht

end Ricci
end Cylinder

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/mo-344907.lean#L94-L101 (via LTS Wiki)

open Set Filter MeasureTheory

open scoped Topology

namespace OMA.S_mo_344907

private lemma second_deriv_nonpos {f : ℝ → ℝ} {x : ℝ}
    (h : IsLocalMax f x) (hf : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hp
  have hmin := isLocalMin_of_deriv_deriv_pos hp h.deriv_eq_zero hf
  have heq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [h, hmin] with y hy hz
    exact le_antisymm hy hz
  exact (ne_of_gt hp) (by simpa using heq.deriv.deriv_eq)

end OMA.S_mo_344907
end

section Orbit


variable {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem ev_const {f : ℝ → H} (h : ∀ᶠ t in 𝓝 0, HasDerivAt f 0 t) :
    ∀ᶠ t in 𝓝 0, f t = f 0 := by
  obtain ⟨ε, he, hε⟩ := Metric.mem_nhds_iff.mp (show {t | HasDerivAt f 0 t} ∈ 𝓝 0 from h)
  have ht (t) (ht : t ∈ Ioo (-ε) ε) : HasDerivAt f 0 t :=
    hε (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht)
  have h0 := neg_lt_zero.mpr he
  filter_upwards [Ioo_mem_nhds h0 he] with t hm
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (f := f) isPreconnected_Ioo
    (fun s h ↦ (ht s h).differentiableAt.differentiableWithinAt)
    (fun s h ↦ (ht s h).deriv) hm ⟨h0, he⟩

theorem localOrbit {Y : D → D} {z : D} (hy : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ Y w) :
    ∃ γ : ℝ → D, γ 0 = z ∧ ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ γ t ∧ HasDerivAt γ (Y (γ t)) t := by
  obtain ⟨Φ, hi, hf⟩ := localFlow hy
  refine ⟨fun t ↦ Φ (z,t), hi.self_of_nhds, ?_⟩
  have hc : ContDiff ℝ ∞ (fun t : ℝ ↦ (z,t)) := contDiff_const.prodMk contDiff_id
  filter_upwards [hc.continuous.continuousAt.eventually hf] with t ht
  exact ⟨ht.1.comp t hc.contDiffAt, ht.2⟩

theorem left_nonneg {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0)
    (he : ∀ᶠ t in 𝓝 0, t < 0 → f t ≤ f 0) : 0 ≤ d := by
  apply ge_of_tendsto h.tendsto_slope_zero_left
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
  rw [zero_add, smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (le_of_lt ht')) (sub_nonpos.mpr (ht ht'))

theorem second_nonpos {f : D → ℝ} {Y : D → D} {γ : ℝ → D}
    (hf : ∀ᶠ z in 𝓝 (γ 0), ContDiffAt ℝ ∞ f z) (hy : ContDiffAt ℝ ∞ Y (γ 0))
    (hγ : ∀ᶠ t in 𝓝 0, HasDerivAt γ (Y (γ t)) t) (hm : IsLocalMax (f ∘ γ) 0) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y (Y y)) (γ 0) (Y (γ 0)) ≤ 0 := by
  have d := hγ.self_of_nhds
  have de := ((df (smoothD hf.self_of_nhds)).clm_apply (df hy)).hasFDerivAt.comp_hasDerivAt 0 d
  have eq : deriv (f ∘ γ) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ f (γ t) (Y (γ t)) := by
    filter_upwards [d.continuousAt.eventually hf, hγ] with t ht hd
    exact ((df ht).hasFDerivAt.comp_hasDerivAt t hd).deriv
  rw [← (de.congr_of_eventuallyEq eq).deriv]
  exact OMA.S_mo_344907.second_deriv_nonpos hm
    (hf.self_of_nhds.continuousAt.comp d.continuousAt)

end Orbit

section Maximum

open Patch Fields

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {G : ℝ → Met E M} {a b c d K A₀ : ℝ} {φ : E → M} {z : Z E}

namespace Ricci

variable (h : Ricci G a b)

theorem orbit (hz : z ∈ (h.patch φ c).P) (Y : VF E) (q : ℝ)
    (hg : ∀ᶠ w in 𝓝 z, fderiv ℝ (gram (flowB G φ)) w (Y.v (h.patch φ c) w) = 0)
    (ht : ∀ w, (Y.v (h.patch φ c) w).1.1 = q) :
    ∃ γ : ℝ → Z E, γ 0 = z ∧ ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ γ t ∧
      HasDerivAt γ (Y.v (h.patch φ c) (γ t)) t ∧ γ t ∈ (h.patch φ c).P ∧
      (γ t).1.1 = z.1.1 + q * t := by
  letI : NormedAddCommGroup (Bil E) := inferInstance
  letI : NormedSpace ℝ (Bil E) := inferInstance
  obtain ⟨γ, he, hd⟩ := localOrbit (Y.sm _ _ hz)
  have ht' : Tendsto γ (𝓝 0) (𝓝 z) := he ▸ hd.self_of_nhds.2.continuousAt
  have hgc : ∀ᶠ t in 𝓝 0, gram (flowB G φ) (γ t) = gram (flowB G φ) (γ 0) := by
    apply ev_const (f := gram (flowB G φ) ∘ γ)
    filter_upwards [ht'.eventually (h.near hz.1), ht'.eventually hg, hd] with t ha hb hc
    rw [← hb]
    exact (df ha.g).hasFDerivAt.comp_hasDerivAt t hc.2
  have htime : ∀ᶠ t in 𝓝 0, (γ t).1.1 - q * t = (γ 0).1.1 - q * 0 := by
    apply ev_const (f := fun t ↦ (γ t).1.1 - q * t)
    filter_upwards [hd] with t ht'
    have d₁ : HasDerivAt (fun s ↦ (γ s).1) (Y.v (h.patch φ c) (γ t)).1 t :=
      (ContinuousLinearMap.fst ℝ (ℝ × E) (Lin E)).hasFDerivAt.comp_hasDerivAt _ ht'.2
    have d₂ : HasDerivAt (fun s ↦ (γ s).1.1) (Y.v (h.patch φ c) (γ t)).1.1 t :=
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt _ d₁
    simpa only [ht, mul_one, sub_self] using! d₂.sub ((hasDerivAt_id' t).const_mul q)
  refine ⟨γ, he, ?_⟩
  filter_upwards [ht'.eventually (region_ev hz.1), hd, hgc, htime] with t ha hb hc hd'
  rw [he] at hc hd'
  refine ⟨hb.1, hb.2, ⟨ha, fun u v ↦ ?_⟩, by linarith⟩
  exact (congrArg (fun B : Bil E ↦ B u v) hc).trans (hz.2 u v)

theorem x_orbit (hz : z ∈ (h.patch φ c).P) (u : E) :
    ∃ γ : ℝ → Z E, γ 0 = z ∧ ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ γ t ∧
      HasDerivAt γ ((h.patch φ c).D.X u (γ t)) t ∧ γ t ∈ (h.patch φ c).P ∧
      (γ t).1.1 = z.1.1 := by
  obtain ⟨γ, he, hd⟩ := h.orbit hz (hor u) 0
    ((h.near hz.1).mono fun y hy ↦ hy.dgx (z := y) u) (fun _ ↦ rfl)
  refine ⟨γ, he, hd.mono fun t ht ↦ ⟨ht.1, ht.2.1, ht.2.2.1, ?_⟩⟩
  simpa using ht.2.2.2

theorem MP_at {g : A E} (hz : z ∈ (h.patch φ c).P) (hc : c < z.1.1) (hd : z.1.1 ≤ d)
    (hm : ∀ w ∈ (h.patch φ c).P, w.1.1 ∈ Icc c d →
      (h.patch φ c).rep g w ≤ (h.patch φ c).rep g z) :
    0 ≤ (h.patch φ c).ev z hz ((frame E).L g) := by
  let p := h.patch φ c
  have hx (i : Ix E) : p.ev z hz ((hor (e i)).op ((hor (e i)).op g)) ≤ 0 := by
    rw [VF.eval₂]
    obtain ⟨γ, rfl, hγ⟩ := h.x_orbit hz (e i)
    refine second_nonpos ((p.rep_ext g).smooth _ hz) ((hor (e i)).sm _ _ hz).self_of_nhds
      (hγ.mono fun _ H ↦ H.2.1) ?_
    filter_upwards [hγ] with t ht
    exact hm _ ht.2.2.1 (by rw [ht.2.2.2]; exact ⟨hc.le, hd⟩)
  have ht : 0 ≤ p.ev z hz ((time E).op g) := by
    obtain ⟨γ, rfl, hγ⟩ := h.orbit hz (time E) 1
      ((h.near hz.1).mono fun y hy ↦ hy.dgt (z := y)) (fun _ ↦ rfl)
    rw [VF.eval]
    apply left_nonneg ((df (rep_sm g hz)).hasFDerivAt.comp_hasDerivAt 0 hγ.self_of_nhds.2.1)
    filter_upwards [hγ, lt_mem_nhds (sub_neg.mpr hc)] with t ht ht' ht''
    exact hm _ ht.2.2.1 (by rw [ht.2.2.2]; constructor <;> linarith)
  rw [Frame.L, map_sub, map_sum]
  exact sub_nonneg.mpr ((Finset.sum_nonpos fun i _ ↦ hx i).trans ht)

def weight (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
  (Fintype.card (words (Ix E) 0) : ℝ) * 4

theorem baseEnergy (hz : z ∈ (h.patch φ c).P) (hb : Bound (G z.1.1) 2 K) :
    (h.patch φ c).ev z hz ((frame E).energy 0) ≤ weight E * K ^ 2 := by
  obtain ⟨ψ, hn, he, _⟩ := h.represent hz
  have hn' (i : Ix E) : ‖e i‖ = 1 := (stdOrthonormalBasis ℝ E).norm_eq_one i
  rw [Frame.energy, map_sum]
  calc
    _ ≤ ∑ _ : words (Ix E) 0, (2 * K) ^ 2 := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [map_pow]
      change (inner ℝ ((fld (flowB G φ)).R (e w.1) (e w.2.1) z (e w.2.2.1)) (e w.2.2.2)) ^ 2 ≤ _
      rw [he]
      exact sq_le_sq.mpr ((hn.normal.r_bound (hb ψ hn) (hn' _) (hn' _) (hn' _) (hn' _)).trans
        (le_abs_self _))
    _ = _ := by simp [weight]; ring

theorem bounds [CompactSpace M] (hi : Icc c d ⊆ Ioo a b) (hk : 0 ≤ K)
    (hK : K * (b-a) ≤ A₀) (hb : ∀ t ∈ Icc a b, Bound (G t) 2 K) :
    (frame E).Bounds K (max A₀ 0) (weight E) (h.points c (Icc c d ×ˢ univ)) := by
  refine ⟨hk, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨φ, z, hz, ht, rfl⟩
    exact sub_nonneg.mpr ht.1.1
  · rintro _ ⟨φ, z, hz, ht, rfl⟩
    change K * (z.1.1 - c) ≤ _
    refine (mul_le_mul_of_nonneg_left ?_ hk).trans (hK.trans (le_max_left _ _))
    exact sub_le_sub (hi ht.1).2.le (hi ⟨le_rfl, ht.1.1.trans ht.1.2⟩).1.le
  · rintro _ ⟨φ, z, hz, ht, rfl⟩
    exact h.baseEnergy hz (hb _ (Ioo_subset_Icc_self (hi ht.1)))
  · intro g v hv
    obtain ⟨r, ⟨u, hu, he⟩, hm⟩ := (h.compact_values g hi).exists_isMaxOn
      ⟨_, v, hv, rfl⟩ (continuousOn_id (α := ℝ))
    subst r
    refine ⟨u, hu, hm ⟨v, hv, rfl⟩, ?_⟩
    obtain ⟨φ, z, hz, ht, rfl⟩ := hu
    rcases ht.1.1.eq_or_lt with e | e
    · left
      exact sub_eq_zero.mpr e.symm
    · right
      apply h.MP_at hz e ht.1.2
      intro w hw ht'
      rw [rep_eq g hw, rep_eq g hz]
      exact hm ⟨_, ⟨φ, w, hw, ⟨ht', mem_univ _⟩, rfl⟩, rfl⟩

end Ricci
end Maximum

end ShiEstimate

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate MeasureTheory
open scoped ContDiff ENNReal NNReal Bundle

namespace H3

section Dist

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

abbrev rb (a : Met E M) : Bundle.RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ, E) p) :=
  ⟨a.toRiemannianMetric⟩

theorem enorm_eq (a : Met E M) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    letI := rb a
    ‖v‖ₑ = ENNReal.ofReal (√(a.inner x v v)) := by
  letI := rb a
  rw [← ofReal_norm_eq_enorm, @norm_eq_sqrt_real_inner]
  rfl

def len (a : Met E M) (γ : ℝ → M) (s t : ℝ) : ℝ≥0∞ :=
  letI := rb a
  pathELength 𝓘(ℝ, E) γ s t

def dE (a : Met E M) (x y : M) : ℝ≥0∞ :=
  letI := rb a
  riemannianEDist 𝓘(ℝ, E) x y

theorem len_eq (a : Met E M) (γ : ℝ → M) (s t : ℝ) : len a γ s t =
    ∫⁻ u in Icc s t, ENNReal.ofReal (√(a.inner (γ u)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u 1))) := by
  letI := rb a
  rw [len, pathELength_eq_lintegral_mfderiv_Icc]
  exact lintegral_congr fun u ↦ enorm_eq a _ _

theorem len_add (a : Met E M) (γ : ℝ → M) {r s t : ℝ} (h : r ≤ s) (h' : s ≤ t) :
    len a γ r s + len a γ s t = len a γ r t := by
  letI := rb a
  exact pathELength_add h h'

theorem len_mono (a : Met E M) (γ : ℝ → M) {r s t u : ℝ} (h : r ≤ s) (h' : t ≤ u) :
    len a γ s t ≤ len a γ r u := by
  letI := rb a
  exact pathELength_mono h h'

theorem dE_le (a : Met E M) {γ : ℝ → M} {s t : ℝ}
    (h : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc s t)) (hs : s ≤ t) :
    dE a (γ s) (γ t) ≤ len a γ s t := by
  letI := rb a
  exact riemannianEDist_le_pathELength h rfl rfl hs

theorem dE_path (a : Met E M) {x y : M} {b : ℝ≥0∞} (h : dE a x y < b) : ∃ γ : ℝ → M,
    γ 0 = x ∧ γ 1 = y ∧ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ ∧ len a γ 0 1 < b := by
  letI := rb a
  obtain ⟨γ, h0, h1, h2, h3, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt (I := 𝓘(ℝ, E)) h zero_lt_one
  exact ⟨γ, h0, h1, h2, h3⟩

theorem dE_self (a : Met E M) (x : M) : dE a x x = 0 := by
  letI := rb a
  exact riemannianEDist_self

theorem dE_comm (a : Met E M) (x y : M) : dE a x y = dE a y x := by
  letI := rb a
  exact riemannianEDist_comm

theorem dE_tri (a : Met E M) (x y z : M) : dE a x z ≤ dE a x y + dE a y z := by
  letI := rb a
  exact riemannianEDist_triangle

theorem dE_chart (a : Met E M) {φ : E → M} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ) {S : Set E}
    (hS : Convex ℝ S) {L : ℝ} (hb : ∀ w ∈ S, ∀ ξ, PB a φ w ξ ξ ≤ (L * ‖ξ‖) ^ 2) (hL : 0 ≤ L)
    {u v : E} (hu : u ∈ S) (hv : v ∈ S) :
    dE a (φ u) (φ v) ≤ ENNReal.ofReal (L * ‖v - u‖) := by
  let γ : ℝ → E := fun t ↦ u + t • (v - u)
  have hγ : ContDiff ℝ ∞ γ := by fun_prop
  have hd (t : ℝ) : HasDerivAt γ (v - u) t := by
    have h := ((hasDerivAt_id t).smul_const (v - u)).const_add u
    rw [one_smul] at h
    exact h
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (φ ∘ γ) :=
    (hφ.comp hγ.contMDiff).of_le (by simp)
  have h2 : φ u = (φ ∘ γ) 0 := by simp [γ]
  have h3 : φ v = (φ ∘ γ) 1 := by simp [γ]
  rw [h2, h3]
  refine (dE_le a h1.contMDiffOn zero_le_one).trans ?_
  rw [len_eq]
  have h4 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ S := by
    have := hS.add_smul_sub_mem hu hv ht
    exact this
  have h5 (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (φ ∘ γ) t 1 = dm φ (γ t) (v - u) := by
    rw [mfderiv_comp t ((hφ _).mdifferentiableAt (by simp))
      (hγ.contMDiff _ |>.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    have h6 : fderiv ℝ γ t 1 = v - u := by simpa using (hd t).deriv
    exact congrArg (dm φ (γ t)) h6
  calc _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (L * ‖v - u‖) := by
        refine setLIntegral_mono measurable_const fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
        rw [h5]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hb _ (h4 t ht) _⟩
    _ = _ := by simp

end Dist

end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate MeasureTheory
open scoped ContDiff ENNReal NNReal Bundle

namespace H3

section Lift

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem len_zero (a : Met E M) (γ : ℝ → M) (t : ℝ) : len a γ t t = 0 := by
  rw [len_eq, Icc_self]
  exact setLIntegral_measure_zero _ _ (by simp)

theorem len_cont (a : Met E M) (γ : ℝ → M) (h : len a γ 0 1 ≠ ⊤) :
    ContinuousOn (fun t ↦ len a γ 0 t) (Icc 0 1) := by
  intro t ht
  let g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (√(a.inner (γ u)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u 1)))
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  let om : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ u in uIcc t s, g u ∂μ
  have hom : Tendsto om (𝓝[Icc 0 1] t) (𝓝 0) := by
    refine tendsto_setLIntegral_zero (μ := μ) (by rw [← len_eq]; exact h) ?_
    have h1 : Tendsto (fun s : ℝ ↦ ENNReal.ofReal |s - t|) (𝓝[Icc 0 1] t) (𝓝 0) := by
      have h2 : Continuous (fun s : ℝ ↦ ENNReal.ofReal |s - t|) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (h2.tendsto t).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ bot_le)
      fun s ↦ ?_
    calc μ (uIcc t s) ≤ volume (uIcc t s) := Measure.restrict_apply_le _ _
      _ = _ := by
        rw [uIcc, Real.volume_Icc]
        exact congrArg _ (max_sub_min_eq_abs _ _)
  have homs (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : len a γ (min t s) (max t s) = om s := by
    rw [len_eq]
    change ∫⁻ u in Icc (min t s) (max t s), g u = ∫⁻ u in uIcc t s, g u ∂μ
    rw [Measure.restrict_restrict measurableSet_uIcc]
    congr 2
    exact (inter_eq_left.mpr (uIcc_subset_Icc ht hs)).symm
  have h1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      len a γ 0 s ≤ len a γ 0 t + om s ∧ len a γ 0 t ≤ len a γ 0 s + om s := by
    rw [← homs s hs]
    rcases le_total t s with hts | hts
    · rw [min_eq_left hts, max_eq_right hts]
      exact ⟨(len_add a γ ht.1 hts).ge, (len_mono a γ le_rfl hts).trans le_self_add⟩
    · rw [min_eq_right hts, max_eq_left hts]
      exact ⟨(len_mono a γ le_rfl hts).trans le_self_add, (len_add a γ hs.1 hts).ge⟩
  have hf : len a γ 0 t ≠ ⊤ := ne_top_of_le_ne_top h (len_mono a γ le_rfl ht.2)
  have h2 : Tendsto (fun s ↦ len a γ 0 t + om s) (𝓝[Icc 0 1] t) (𝓝 (len a γ 0 t)) := by
    simpa using tendsto_const_nhds.add hom
  have h3 : Tendsto (fun s ↦ len a γ 0 t - om s) (𝓝[Icc 0 1] t) (𝓝 (len a γ 0 t)) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := len a γ 0 t)) hom (Or.inl hf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 h2 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact tsub_le_iff_right.mpr (h1 s hs).2
  · filter_upwards [self_mem_nhdsWithin] with s hs using (h1 s hs).1

theorem mid_pt (a : Met E M) {x y : M} {b c : ℝ≥0∞} (h : dE a x y < b + c) (hb : 0 < b)
    (hc : 0 < c) : ∃ z, dE a x z < b ∧ dE a z y < c := by
  obtain ⟨γ, h0, h1, h2, h3⟩ := dE_path a h
  by_cases hl : len a γ 0 1 < b
  · refine ⟨y, ?_, by rwa [dE_self]⟩
    have := dE_le a (h2.contMDiffOn (s := Icc 0 1)) zero_le_one
    rw [h0, h1] at this
    exact this.trans_lt hl
  · push Not at hl
    have ht : len a γ 0 1 ≠ ⊤ := ne_top_of_lt h3
    have h4 : len a γ 0 1 - c < b := by
      by_contra hcon
      push Not at hcon
      by_cases hct : c = ⊤
      · rw [hct, ENNReal.sub_top] at hcon
        exact absurd hb (not_lt.mpr hcon)
      · have h5 : b + c ≤ len a γ 0 1 - c + c := add_le_add_left hcon c
        by_cases h6 : c ≤ len a γ 0 1
        · rw [tsub_add_cancel_of_le h6] at h5
          exact absurd h3 (not_lt.mpr h5)
        · rw [tsub_eq_zero_of_le (not_le.mp h6).le] at hcon
          exact absurd hb (not_lt.mpr hcon)
    obtain ⟨τ, h5, h6⟩ := exists_between h4
    obtain ⟨t, ht1, ht2⟩ := intermediate_value_Icc zero_le_one (len_cont a γ ht)
      (⟨by rw [len_zero]; exact bot_le, h6.le.trans hl⟩ :
        τ ∈ Icc (len a γ 0 0) (len a γ 0 1))
    have ht2' : len a γ 0 t = τ := ht2
    refine ⟨γ t, ?_, ?_⟩
    · have := dE_le a (h2.contMDiffOn (s := Icc 0 t)) ht1.1
      rw [h0, ht2'] at this
      exact this.trans_lt h6
    · have := dE_le a (h2.contMDiffOn (s := Icc t 1)) ht1.2
      rw [h1] at this
      refine this.trans_lt ?_
      by_contra hcon
      push Not at hcon
      have h7 := len_add a γ ht1.1 ht1.2
      rw [ht2'] at h7
      have h8 : len a γ 0 1 < τ + c := by
        by_contra hn
        push Not at hn
        have hct : c ≠ ⊤ := fun e ↦ ht (top_le_iff.mp (by rwa [e, add_top] at hn))
        exact absurd h5 (not_lt.mpr (ENNReal.le_sub_of_add_le_right hct hn))
      exact absurd h8 (not_lt.mpr (by rw [← h7]; exact add_le_add_right hcon τ))

theorem inner_pb (a : Met E M) {φ : E → M} {x : M} {w ξ v : E} (hx : x = φ w)
    (hv : v = dm φ w ξ) : a.inner x v v = PB a φ w ξ ξ := by
  subst hx hv
  rfl

theorem lift_pt [T2Space M] (a : Met E M) {φ : E → M} {R L : ℝ} (hL : 0 < L)
    (hreg : ∀ w ∈ Metric.ball (0 : E) R, Reg φ w)
    (hb : ∀ w ∈ Metric.ball (0 : E) R, ∀ ξ, ‖ξ‖ ^ 2 ≤ L ^ 2 * PB a φ w ξ ξ)
    {u : E} {y : M} {b : ℝ} (hd : dE a (φ u) y < ENNReal.ofReal b) (hu : ‖u‖ + L * b ≤ R) :
    ∃ v, φ v = y ∧ ‖v - u‖ ≤ L * b := by
  have hb0 : 0 < b := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_lt.mp h)] at hd
    exact absurd hd not_lt_bot
  have hLb : 0 < L * b := by positivity
  obtain ⟨γ, h0, h1, h2, h3⟩ := dE_path a hd
  have hfin : len a γ 0 1 ≠ ⊤ := ne_top_of_lt h3
  have hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ :=
    (hreg u (by rw [mem_ball_zero_iff]; linarith)).smooth
  let ell : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal L * len a γ 0 t
  have hin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (v : E) (hv : ‖v - u‖ₑ ≤ ell t) :
      ‖v - u‖ < L * b := by
    have h4 : ‖v - u‖ₑ < ENNReal.ofReal (L * b) := by
      refine hv.trans_lt ?_
      rw [ENNReal.ofReal_mul hL.le]
      exact ENNReal.mul_lt_mul_right (by simpa using hL) ENNReal.ofReal_ne_top
        ((len_mono a γ le_rfl ht.2).trans_lt h3)
    rwa [← ofReal_norm_eq_enorm, ENNReal.ofReal_lt_ofReal_iff hLb] at h4
  let A : Set ℝ := {t | ∃ v, φ v = γ t ∧ ‖v - u‖ₑ ≤ ell t}
  have hcl : IsClosed (A ∩ Icc 0 1) := by
    refine IsSeqClosed.isClosed fun t t' ht ht' ↦ ?_
    have hI : t' ∈ Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto ht' (Eventually.of_forall fun n ↦ (ht n).2)
    choose v hv using fun n ↦ (ht n).1
    obtain ⟨w, -, κ, hκ, hw⟩ := (isCompact_closedBall u (L * b)).tendsto_subseq (x := v)
      (fun n ↦ by
        rw [mem_closedBall_iff_norm]
        exact (hin _ (ht n).2 _ (hv n).2).le)
    have hk := ht'.comp hκ.tendsto_atTop
    refine ⟨⟨w, ?_, ?_⟩, hI⟩
    · have e1 := (hφ.continuous.tendsto w).comp hw
      have e2 := (h2.continuous.tendsto t').comp hk
      refine tendsto_nhds_unique e1 (e2.congr fun n ↦ ?_)
      exact ((hv (κ n)).1).symm
    · have e1 : Tendsto (fun n ↦ ‖v (κ n) - u‖ₑ) atTop (𝓝 ‖w - u‖ₑ) :=
        ((continuous_id.sub continuous_const).enorm.tendsto w).comp hw
      have e2 : Tendsto (fun n ↦ ell (t (κ n))) atTop (𝓝 (ell t')) :=
        ENNReal.Tendsto.const_mul ((len_cont a γ hfin t' hI).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hk, Eventually.of_forall fun n ↦ (ht (κ n)).2⟩))
          (Or.inr ENNReal.ofReal_ne_top)
      exact le_of_tendsto_of_tendsto' e1 e2 fun n ↦ (hv (κ n)).2
  have hsub := hcl.Icc_subset_of_forall_mem_nhdsWithin (⟨u, h0.symm, by simp⟩ : (0 : ℝ) ∈ A) ?_
  · obtain ⟨v, hv1, hv2⟩ := hsub (right_mem_Icc.mpr zero_le_one)
    exact ⟨v, hv1.trans h1, (hin 1 ⟨zero_le_one, le_rfl⟩ v hv2).le⟩
  · rintro t ⟨⟨v, hv, hvu⟩, ht⟩
    have hvb : v ∈ Metric.ball (0 : E) R := by
      rw [mem_ball_zero_iff]
      have e1 := hin t ⟨ht.1, ht.2.le⟩ v hvu
      have e2 : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by simpa using norm_add_le (v - u) u
      linarith
    obtain ⟨ψ, hψ1, hψ2⟩ := (hreg v hvb).inv
    have hψv : ψ (γ t) = v := by rw [← hv]; exact hψ1.self_of_nhds
    have hγ : ContinuousAt γ t := h2.continuous.continuousAt
    rw [hv] at hψ2
    have e1 := hγ.eventually hψ2
    have hψc : ContinuousAt (fun s ↦ ψ (γ s)) t :=
      ContinuousAt.comp (f := γ) (g := ψ) hψ2.self_of_nhds.1.continuousAt hγ
    have e2 : ∀ᶠ s in 𝓝 t, ψ (γ s) ∈ Metric.ball (0 : E) R :=
      hψc.eventually (Metric.isOpen_ball.mem_nhds (by change ψ (γ t) ∈ _; rwa [hψv]))
    obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.mp (e1.and e2).eventually_nhds
    have hη (x : ℝ) (hx : dist x t < δ) : ContDiffAt ℝ 1 (ψ ∘ γ) x := by
      rw [← contMDiffAt_iff_contDiffAt]
      exact ((hs hx).self_of_nhds.1.1.of_le (by simp)).comp x (h2 x)
    filter_upwards [Ioo_mem_nhdsGT (show t < t + δ by linarith)] with s hs'
    have hd' (x : ℝ) (hx : x ∈ Icc t s) : dist x t < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2, hs'.2]
    refine ⟨ψ (γ s), (hs (hd' s ⟨hs'.1.le, le_rfl⟩)).self_of_nhds.1.2, ?_⟩
    have h5 : ‖(ψ ∘ γ) s - (ψ ∘ γ) t‖ₑ ≤ ∫⁻ x in Icc t s, ‖deriv (ψ ∘ γ) x‖ₑ :=
      enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc
        (fun x hx ↦ (hη x (hd' x hx)).contDiffWithinAt) hs'.1.le
    have h6 : ∫⁻ x in Icc t s, ‖deriv (ψ ∘ γ) x‖ₑ ≤ ENNReal.ofReal L * len a γ t s := by
      rw [len_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
      rw [← ENNReal.ofReal_mul hL.le, ← ofReal_norm_eq_enorm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx' := hs (hd' x hx)
      have h7 : γ =ᶠ[𝓝 x] φ ∘ (ψ ∘ γ) := hx'.mono fun q hq ↦ hq.1.2.symm
      have h8 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ x 1 = dm φ (ψ (γ x)) (deriv (ψ ∘ γ) x) := by
        rw [h7.mfderiv_eq, mfderiv_comp x ((hφ _).mdifferentiableAt (by simp))
          ((hη x (hd' x hx)).contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
        have h11 : fderiv ℝ (ψ ∘ γ) x 1 = deriv (ψ ∘ γ) x := fderiv_apply_one_eq_deriv
        exact congrArg (dm φ (ψ (γ x))) h11
      rw [inner_pb a hx'.self_of_nhds.1.2.symm h8]
      have h9 := hb _ hx'.self_of_nhds.2 (deriv (ψ ∘ γ) x)
      have h10 : ‖deriv (ψ ∘ γ) x‖ ≤ √(L ^ 2 * PB a φ (ψ (γ x)) (deriv (ψ ∘ γ) x)
          (deriv (ψ ∘ γ) x)) := Real.le_sqrt_of_sq_le h9
      rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq hL.le] at h10
    calc ‖ψ (γ s) - u‖ₑ = ‖((ψ ∘ γ) s - (ψ ∘ γ) t) + (v - u)‖ₑ := by
          simp [hψv]
      _ ≤ ‖(ψ ∘ γ) s - (ψ ∘ γ) t‖ₑ + ‖v - u‖ₑ := enorm_add_le _ _
      _ ≤ ENNReal.ofReal L * len a γ t s + ENNReal.ofReal L * len a γ 0 t :=
          add_le_add (h5.trans h6) hvu
      _ = ell s := by rw [add_comm, ← mul_add, len_add a γ ht.1 hs'.1.le]

end Lift
end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate MeasureTheory
open scoped ContDiff ENNReal NNReal Bundle

namespace H3

section Inj

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem dE_small (a : Met E M) (x : M) {c : ℝ≥0∞} (hc : 0 < c) : ∀ᶠ y in 𝓝 x, dE a x y < c := by
  letI := rb a
  haveI : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  haveI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace 𝓘(ℝ, E) p) :=
    ⟨⟨a.inner, a.contMDiff.continuous, fun x v w ↦ rfl⟩⟩
  exact eventually_riemannianEDist_lt 𝓘(ℝ, E) x hc

theorem dE_lt_top [ConnectedSpace M] (a : Met E M) (x y : M) : dE a x y < ⊤ := by
  have h : IsClopen {y : M | dE a x y < ⊤} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      filter_upwards [dE_small a z (c := 1) (by simp)] with w hw hw'
      refine hz ((dE_tri a x w z).trans_lt (ENNReal.add_lt_top.mpr ⟨hw', ?_⟩))
      rw [dE_comm]
      exact hw.trans (by simp)
    · rw [isOpen_iff_mem_nhds]
      intro z hz
      filter_upwards [dE_small a z (c := 1) (by simp)] with w hw
      exact (dE_tri a x z w).trans_lt (ENNReal.add_lt_top.mpr ⟨hz, hw.trans (by simp)⟩)
  have h1 := h.eq_univ ⟨x, by change dE a x x < ⊤; rw [dE_self]; simp⟩
  have h2 : y ∈ {y : M | dE a x y < ⊤} := by rw [h1]; exact mem_univ y
  exact h2

def dR (a : Met E M) (x y : M) : ℝ := (dE a x y).toReal

theorem dR_nonneg (a : Met E M) (x y : M) : 0 ≤ dR a x y := ENNReal.toReal_nonneg

theorem dR_self (a : Met E M) (x : M) : dR a x x = 0 := by simp [dR, dE_self]

theorem dR_comm (a : Met E M) (x y : M) : dR a x y = dR a y x := by rw [dR, dE_comm, dR]

variable [ConnectedSpace M]

theorem dR_of (a : Met E M) (x y : M) : ENNReal.ofReal (dR a x y) = dE a x y :=
  ENNReal.ofReal_toReal (dE_lt_top a x y).ne

theorem dR_tri (a : Met E M) (x y z : M) : dR a x z ≤ dR a x y + dR a y z := by
  rw [dR, dR, dR, ← ENNReal.toReal_add (dE_lt_top a x y).ne (dE_lt_top a y z).ne]
  exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨dE_lt_top a x y, dE_lt_top a y z⟩).ne
    (dE_tri a x y z)

theorem dR_lt_iff (a : Met E M) (x y : M) {c : ℝ} :
    dE a x y < ENNReal.ofReal c ↔ dR a x y < c := by
  constructor
  · intro h
    rw [← dR_of] at h
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (dR_nonneg a x y)).mp h
  · intro h
    rw [← dR_of]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (dR_nonneg a x y)).mpr h

theorem dR_cont (a : Met E M) : Continuous fun p : M × M ↦ dR a p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, y⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro c hc
  have h1 := (dE_small a x (c := ENNReal.ofReal (c / 2)) (by simpa using hc)).prod_nhds
    (dE_small a y (c := ENNReal.ofReal (c / 2)) (by simpa using hc))
  filter_upwards [h1] with p hp
  have h2 := (dR_lt_iff a _ _).mp hp.1
  have h3 := (dR_lt_iff a _ _).mp hp.2
  have h4 := dR_tri a p.1 x p.2
  have h5 := dR_tri a x y p.2
  have h6 := dR_tri a x p.1 y
  have h7 := dR_tri a p.1 p.2 y
  rw [dR_comm a p.1 x] at h4
  rw [dR_comm a p.2 y] at h7
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem graph_cont {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {s : Set X}
    {x : X} {K : Set Y} (hK : IsCompact K) {R : Set (X × Y)} (hR : IsClosed R)
    (h1 : ∀ x ∈ s, f x ∈ K) (h2 : ∀ x ∈ s, (x, f x) ∈ R) (h3 : ∀ y ∈ K, (x, y) ∈ R → y = f x) :
    ContinuousWithinAt f s x := by
  refine hK.tendsto_nhds_of_unique_mapClusterPt
    (eventually_mem_nhdsWithin.mono fun x hx ↦ h1 x hx) fun y hy hc ↦ h3 y hy ?_
  by_contra hn
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hR.isOpen_compl.mem_nhds hn)
  have h4 := (mapClusterPt_iff_frequently.mp hc V hV)
  have h5 : ∀ᶠ w in 𝓝[s] x, w ∈ U ∧ w ∈ s :=
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds hU)).and eventually_mem_nhdsWithin
  obtain ⟨w, hw1, hw2, hw3⟩ := (h4.and_eventually h5).exists
  exact hUV (mk_mem_prod hw2 hw1) (h2 w hw3)

variable [CompactSpace M] [T2Space M]

theorem mid_cont (a : Met E M) {ι₀ : ℝ} (hm : ∀ x y, dR a x y < ι₀ →
      ∃! m, dR a x m = dR a x y / 2 ∧ dR a y m = dR a x y / 2) :
    ∃ m : M × M → M, ContinuousOn m {p | dR a p.1 p.2 < ι₀} ∧
      ∀ p, dR a p.1 p.2 < ι₀ → dR a p.1 (m p) = dR a p.1 p.2 / 2 ∧
        dR a p.2 (m p) = dR a p.1 p.2 / 2 := by
  classical
  choose! m hm1 hm2 using hm
  refine ⟨fun p ↦ m p.1 p.2, fun p hp ↦ ?_, fun p hp ↦ hm1 _ _ hp⟩
  have hc := dR_cont a
  refine graph_cont (R := {q : (M × M) × M | dR a q.1.1 q.2 = dR a q.1.1 q.1.2 / 2 ∧
    dR a q.1.2 q.2 = dR a q.1.1 q.1.2 / 2}) isCompact_univ ?_ (fun _ _ ↦ mem_univ _)
    (fun q hq ↦ hm1 _ _ hq) (fun y _ hy ↦ hm2 _ _ hp y hy)
  have h0 : Continuous fun q : (M × M) × M ↦ dR a q.1.1 q.1.2 := hc.comp continuous_fst
  have h1 : Continuous fun q : (M × M) × M ↦ dR a q.1.1 q.2 :=
    hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h2 : Continuous fun q : (M × M) × M ↦ dR a q.1.2 q.2 :=
    hc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact (isClosed_eq h1 (h0.div_const 2)).inter (isClosed_eq h2 (h0.div_const 2))

def Om (a : Met E M) (φ : E → M) (r b : ℝ) : Set (E × M) :=
  {p | dR a (φ p.1) p.2 < b ∧ ‖p.1‖ + 3 / 2 * dR a (φ p.1) p.2 < r}

def Lft (a : Met E M) (φ : E → M) (r b : ℝ) : Prop :=
  ∃ Λ : E × M → E, ContinuousOn Λ (Om a φ r b) ∧
    ∀ p ∈ Om a φ r b, φ (Λ p) = p.2 ∧ ‖Λ p - p.1‖ ≤ 3 / 2 * dR a (φ p.1) p.2

theorem Lft.dbl {a : Met E M} {φ : E → M} {r b ι₀ : ℝ} (hφ : Continuous φ) (h : Lft a φ r b)
    (hm : ∀ x y, dR a x y < ι₀ → ∃! m, dR a x m = dR a x y / 2 ∧ dR a y m = dR a x y / 2)
    (hb : 2 * b ≤ ι₀) : Lft a φ r (2 * b) := by
  obtain ⟨Λ, hΛ, h1⟩ := h
  obtain ⟨m, hm1, hm2⟩ := mid_cont a hm
  have k0 (p : E × M) (hp : p ∈ Om a φ r (2 * b)) :
      dR a (φ p.1) (m (φ p.1, p.2)) = dR a (φ p.1) p.2 / 2 ∧
      dR a p.2 (m (φ p.1, p.2)) = dR a (φ p.1) p.2 / 2 := hm2 (φ p.1, p.2) (hp.1.trans_le hb)
  have k1 (p : E × M) (hp : p ∈ Om a φ r (2 * b)) : (p.1, m (φ p.1, p.2)) ∈ Om a φ r b := by
    obtain ⟨e1, e2⟩ := k0 p hp
    obtain ⟨e3, e4⟩ := hp
    have := dR_nonneg a (φ p.1) p.2
    constructor
    · change dR a (φ p.1) (m (φ p.1, p.2)) < b
      linarith
    · change ‖p.1‖ + 3 / 2 * dR a (φ p.1) (m (φ p.1, p.2)) < r
      linarith
  have k2 (p : E × M) (hp : p ∈ Om a φ r (2 * b)) :
      φ (Λ (p.1, m (φ p.1, p.2))) = m (φ p.1, p.2) ∧
      ‖Λ (p.1, m (φ p.1, p.2)) - p.1‖ ≤ 3 / 2 * dR a (φ p.1) (m (φ p.1, p.2)) := h1 _ (k1 p hp)
  have k3 (p : E × M) (hp : p ∈ Om a φ r (2 * b)) :
      (Λ (p.1, m (φ p.1, p.2)), p.2) ∈ Om a φ r b := by
    obtain ⟨e1, e2⟩ := k0 p hp
    obtain ⟨e5, e6⟩ := k2 p hp
    obtain ⟨e3, e4⟩ := hp
    have e7 : ‖Λ (p.1, m (φ p.1, p.2))‖ ≤ ‖Λ (p.1, m (φ p.1, p.2)) - p.1‖ + ‖p.1‖ := by
      simpa using norm_add_le (Λ (p.1, m (φ p.1, p.2)) - p.1) p.1
    have e8 : dR a (φ (Λ (p.1, m (φ p.1, p.2)))) p.2 = dR a (φ p.1) p.2 / 2 := by
      rw [e5, dR_comm, e2]
    have := dR_nonneg a (φ p.1) p.2
    constructor
    · change dR a (φ (Λ (p.1, m (φ p.1, p.2)))) p.2 < b
      linarith
    · change ‖Λ (p.1, m (φ p.1, p.2))‖ + 3 / 2 * dR a (φ (Λ (p.1, m (φ p.1, p.2)))) p.2 < r
      rw [e8]
      linarith
  have c1 : ContinuousOn (fun p : E × M ↦ m (φ p.1, p.2)) (Om a φ r (2 * b)) :=
    hm1.comp ((hφ.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp ↦ hp.1.trans_le hb
  have c2 : ContinuousOn (fun p : E × M ↦ Λ (p.1, m (φ p.1, p.2))) (Om a φ r (2 * b)) :=
    hΛ.comp (continuousOn_fst.prodMk c1) k1
  refine ⟨fun p ↦ Λ (Λ (p.1, m (φ p.1, p.2)), p.2), hΛ.comp (c2.prodMk continuousOn_snd) k3,
    fun p hp ↦ ⟨(h1 _ (k3 p hp)).1, ?_⟩⟩
  have e1 := (h1 _ (k3 p hp)).2
  have e2 := (k2 p hp).2
  have e3 := (k0 p hp).1
  have e5 : dR a (φ (Λ (p.1, m (φ p.1, p.2)))) p.2 = dR a (φ p.1) p.2 / 2 := by
    rw [(k2 p hp).1, dR_comm, (k0 p hp).2]
  dsimp only at e1
  rw [e5] at e1
  have e4 := norm_add_le (Λ (Λ (p.1, m (φ p.1, p.2)), p.2) - Λ (p.1, m (φ p.1, p.2)))
    (Λ (p.1, m (φ p.1, p.2)) - p.1)
  rw [sub_add_sub_cancel] at e4
  linarith

theorem loc_inj {φ : E → M} {r : ℝ} (hreg : ∀ u ∈ Metric.closedBall (0 : E) r, Reg φ u) :
    ∃ δ > 0, ∀ u ∈ Metric.closedBall (0 : E) r, ∀ v ∈ Metric.closedBall (0 : E) r,
      ‖u - v‖ < δ → φ u = φ v → u = v := by
  have h (u : E) (hu : u ∈ Metric.closedBall (0 : E) r) :
      ∃ U ∈ 𝓝 u, InjOn φ U := by
    obtain ⟨ψ, hψ, -⟩ := (hreg u hu).inv
    exact ⟨_, hψ, fun x hx y hy hxy ↦ by
      rw [← (show ψ (φ x) = x from hx), hxy]; exact hy⟩
  choose U hU hinj using h
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformity_basis_dist.lebesgue_number_lemma_nhds'
    (isCompact_closedBall (0 : E) r) hU
  refine ⟨δ, hδ, fun u hu v hv huv he ↦ ?_⟩
  obtain ⟨⟨y, hy⟩, h2⟩ := h1 u hu
  exact hinj y hy (h2 (show dist u u < δ by simpa using hδ))
    (h2 (show dist u v < δ by rwa [dist_eq_norm])) he

theorem Lft.base {a : Met E M} {φ : E → M} {r : ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ)
    (hreg : ∀ u ∈ Metric.closedBall (0 : E) r, Reg φ u)
    (hl : ∀ u ∈ Metric.closedBall (0 : E) r, ∀ w, (2 / 3 * ‖w‖) ^ 2 ≤ PB a φ u w w) :
    ∃ δ > 0, ∀ b ≤ δ, Lft a φ r b := by
  obtain ⟨δ, hδ, hinj⟩ := loc_inj hreg
  refine ⟨δ / 3, by positivity, fun b hb ↦ ?_⟩
  have key (p : E × M) (hp : p ∈ Om a φ r b) :
      ∃ v, φ v = p.2 ∧ ‖v - p.1‖ ≤ 3 / 2 * dR a (φ p.1) p.2 := by
    obtain ⟨u, y⟩ := p
    obtain ⟨h1, h2⟩ := hp
    dsimp only at h1 h2 ⊢
    set d := dR a (φ u) y with hd
    have hdn : 0 ≤ d := dR_nonneg a _ _
    let c (n : ℕ) : ℝ := d + (r - (‖u‖ + 3 / 2 * d)) / 2 * (1 / ((n : ℝ) + 1))
    have hc (n : ℕ) : ∃ v, φ v = y ∧ ‖v - u‖ ≤ 3 / 2 * c n := by
      have e1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have e2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have e3 : 0 < r - (‖u‖ + 3 / 2 * d) := by linarith
      have e4 : (r - (‖u‖ + 3 / 2 * d)) / 2 * (1 / ((n : ℝ) + 1)) ≤
          (r - (‖u‖ + 3 / 2 * d)) / 2 * 1 := by gcongr
      refine lift_pt a (L := 3 / 2) (R := r) (b := c n) (hL := by norm_num)
        (hreg := fun w hw ↦ hreg w (Metric.ball_subset_closedBall hw)) (hb := fun w hw ξ ↦ ?_)
        (hd := ?_) (hu := ?_)
      · have := hl w (Metric.ball_subset_closedBall hw) ξ
        nlinarith
      · rw [dR_lt_iff, ← hd]
        have : 0 < (r - (‖u‖ + 3 / 2 * d)) / 2 * (1 / ((n : ℝ) + 1)) := by positivity
        change d < d + _
        linarith
      · change ‖u‖ + 3 / 2 * (d + _) ≤ r
        linarith
    choose v hv1 hv2 using hc
    have hct : Tendsto c atTop (𝓝 d) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        ((r - (‖u‖ + 3 / 2 * d)) / 2)
      simpa [c] using this.const_add d
    have hbd (n : ℕ) : v n ∈ Metric.closedBall u (3 / 2 * (d + (r - (‖u‖ + 3 / 2 * d)) / 2)) := by
      rw [mem_closedBall_iff_norm]
      refine (hv2 n).trans ?_
      have e2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have e3 : 0 < r - (‖u‖ + 3 / 2 * d) := by linarith
      have e4 : (r - (‖u‖ + 3 / 2 * d)) / 2 * (1 / ((n : ℝ) + 1)) ≤
          (r - (‖u‖ + 3 / 2 * d)) / 2 * 1 := by gcongr
      change 3 / 2 * (d + _) ≤ _
      linarith
    obtain ⟨w, -, κ, hκ, hw⟩ := (isCompact_closedBall _ _).tendsto_subseq hbd
    refine ⟨w, ?_, ?_⟩
    · have e1 := (hφ.continuous.tendsto w).comp hw
      refine tendsto_nhds_unique e1 ?_
      simp only [Function.comp_def, hv1]
      exact tendsto_const_nhds
    · exact le_of_tendsto_of_tendsto' ((hw.sub_const u).norm)
        ((hct.comp hκ.tendsto_atTop).const_mul _) fun n ↦ hv2 (κ n)
  choose! Λ hΛ1 hΛ2 using key
  have hin (p : E × M) (hp : p ∈ Om a φ r b) : Λ p ∈ Metric.closedBall (0 : E) r := by
    rw [mem_closedBall_zero_iff]
    have e1 := hΛ2 p hp
    have e2 : ‖Λ p‖ ≤ ‖Λ p - p.1‖ + ‖p.1‖ := by simpa using norm_add_le (Λ p - p.1) p.1
    linarith [hp.2]
  refine ⟨Λ, fun p hp ↦ ?_, fun p hp ↦ ⟨hΛ1 p hp, hΛ2 p hp⟩⟩
  have hc := dR_cont a
  refine graph_cont (R := {q : (E × M) × E | φ q.2 = q.1.2 ∧
    ‖q.2 - q.1.1‖ ≤ 3 / 2 * dR a (φ q.1.1) q.1.2}) (isCompact_closedBall (0 : E) r) ?_ hin
    (fun q hq ↦ ⟨hΛ1 q hq, hΛ2 q hq⟩) (fun v hv hy ↦ ?_)
  · refine (isClosed_eq (hφ.continuous.comp continuous_snd)
      (continuous_snd.comp continuous_fst)).inter (isClosed_le
      (continuous_snd.sub (continuous_fst.comp continuous_fst)).norm (continuous_const.mul ?_))
    exact hc.comp ((hφ.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst))
  · refine hinj v hv _ (hin p hp) ?_ (hy.1.trans (hΛ1 p hp).symm)
    have e1 : ‖v - p.1‖ ≤ 3 / 2 * dR a (φ p.1) p.2 := hy.2
    have e2 := hΛ2 p hp
    have e3 := norm_sub_le (v - p.1) (Λ p - p.1)
    rw [sub_sub_sub_cancel_right] at e3
    linarith [hp.1]

theorem inj_ball {a : Met E M} {φ : E → M} {r ι₀ ρ : ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ)
    (hreg : ∀ u ∈ Metric.closedBall (0 : E) r, Reg φ u)
    (hl : ∀ u ∈ Metric.closedBall (0 : E) r, ∀ w, (2 / 3 * ‖w‖) ^ 2 ≤ PB a φ u w w)
    (hu : ∀ u ∈ Metric.closedBall (0 : E) r, ∀ w, PB a φ u w w ≤ (4 / 3 * ‖w‖) ^ 2)
    (hι : 0 < ι₀)
    (hm : ∀ x y, dR a x y < ι₀ → ∃! m, dR a x m = dR a x y / 2 ∧ dR a y m = dR a x y / 2)
    (h1 : 2 * ρ ≤ r) (h2 : 2 * ρ ≤ ι₀) : InjOn φ (Metric.ball (0 : E) ρ) := by
  have hL : Lft a φ r ι₀ := by
    obtain ⟨δ, hδ, hb⟩ := Lft.base hφ hreg hl
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ / ι₀ by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have h0 : Lft a φ r (ι₀ * (1 / 2) ^ k) := hb _ (by
      rw [lt_div_iff₀ hι] at hk
      linarith)
    have hs (j : ℕ) : j ≤ k → Lft a φ r (ι₀ * (1 / 2) ^ (k - j)) := by
      induction j with
      | zero => exact fun _ ↦ h0
      | succ j ih =>
        intro hj
        have e1 : ι₀ * (1 / 2) ^ (k - (j + 1)) = 2 * (ι₀ * (1 / 2) ^ (k - j)) := by
          rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ]
          ring
        rw [e1]
        refine (ih (by omega)).dbl hφ.continuous hm ?_
        rw [← e1]
        exact mul_le_of_le_one_right hι.le (pow_le_one₀ (by norm_num) (by norm_num))
    simpa using hs k le_rfl
  obtain ⟨Λ, hΛ, hΛ'⟩ := hL
  have hd (u : E) (hu' : u ∈ Metric.ball (0 : E) ρ) : ((0 : E), φ u) ∈ Om a φ r ι₀ := by
    rw [mem_ball_zero_iff] at hu'
    have hr : ‖u‖ ≤ r := by linarith [norm_nonneg u]
    have e1 : dE a (φ 0) (φ u) ≤ ENNReal.ofReal (4 / 3 * ‖u - 0‖) :=
      dE_chart a hφ (convex_closedBall (0 : E) r) hu (by norm_num)
        (Metric.mem_closedBall_self ((norm_nonneg u).trans hr)) (by simpa using hr)
    have e2 : dR a (φ 0) (φ u) ≤ 4 / 3 * ‖u‖ := by
      rw [sub_zero] at e1
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) e1
    constructor
    · change dR a (φ 0) (φ u) < ι₀
      linarith
    · change ‖(0 : E)‖ + 3 / 2 * dR a (φ 0) (φ u) < r
      rw [norm_zero]
      linarith
  have hc : ContinuousOn (fun u ↦ Λ (0, φ u)) (Metric.ball (0 : E) ρ) :=
    hΛ.comp (continuousOn_const.prodMk hφ.continuous.continuousOn) hd
  have hin (u : E) (hu' : u ∈ Metric.ball (0 : E) ρ) : u ∈ Metric.closedBall (0 : E) r := by
    rw [mem_ball_zero_iff] at hu'
    rw [mem_closedBall_zero_iff]
    linarith [norm_nonneg u]
  have key : Metric.ball (0 : E) ρ ⊆ {u | Λ (0, φ u) = u} := by
    rcases le_or_gt ρ 0 with hρ | hρ
    · rw [Metric.ball_eq_empty.mpr hρ]; exact empty_subset _
    refine IsPreconnected.subset_of_closure_inter_subset (convex_ball (0 : E) ρ).isPreconnected
      (u := {u | u ∈ Metric.ball (0 : E) ρ ∧ Λ (0, φ u) = u}) ?_ ?_ ?_ |>.trans fun u hu ↦ hu.2
    · rw [isOpen_iff_mem_nhds]
      rintro u ⟨hu1, hu2⟩
      obtain ⟨ψ, hψ, -⟩ := (hreg u (hin u hu1)).inv
      have e1 : ContinuousAt (fun u ↦ Λ (0, φ u)) u := hc.continuousAt (Metric.isOpen_ball.mem_nhds hu1)
      have e2 : ∀ᶠ v in 𝓝 u, ψ (φ (Λ (0, φ v))) = Λ (0, φ v) := by
        have e3 : ∀ᶠ x in 𝓝 (Λ (0, φ u)), ψ (φ x) = x := by rw [hu2]; exact hψ
        exact e1.eventually e3
      filter_upwards [e2, hψ, Metric.isOpen_ball.mem_nhds hu1] with v hv1 hv2 hv3
      refine ⟨hv3, ?_⟩
      rw [← hv1, (hΛ' _ (hd v hv3)).1, hv2]
    · have h0 : (0 : E) ∈ Metric.ball (0 : E) ρ := Metric.mem_ball_self hρ
      refine ⟨0, h0, h0, ?_⟩
      have e1 := (hΛ' _ (hd 0 h0)).2
      dsimp only at e1
      rw [dR_self, mul_zero, sub_zero] at e1
      exact norm_le_zero_iff.mp e1
    · rintro u ⟨hu1, hu2⟩
      refine ⟨hu2, ?_⟩
      have e1 : ContinuousAt (fun u ↦ Λ (0, φ u)) u := hc.continuousAt (Metric.isOpen_ball.mem_nhds hu2)
      have hn : (𝓝[{u | u ∈ Metric.ball (0 : E) ρ ∧ Λ (0, φ u) = u}] u).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hu1
      have t1 : Tendsto (fun u ↦ Λ (0, φ u)) (𝓝[{u | u ∈ Metric.ball (0 : E) ρ ∧ Λ (0, φ u) = u}] u)
          (𝓝 (Λ (0, φ u))) := e1.tendsto.mono_left nhdsWithin_le_nhds
      have t2 : Tendsto (fun u ↦ Λ (0, φ u)) (𝓝[{u | u ∈ Metric.ball (0 : E) ρ ∧ Λ (0, φ u) = u}] u)
          (𝓝 u) := by
        refine Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin] with v hv
        exact hv.2.symm
      exact tendsto_nhds_unique t1 t2
  intro u hu' v hv' he
  rw [← key hu', ← key hv', he]

end Inj
end H3

end

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace H3

section Interp

variable {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

theorem multiProper (m : ℕ) : ProperSpace (X [×m]→L[ℝ] G) := by
  haveI : FiniteDimensional ℝ (X [×m]→L[ℝ] G) :=
    FiniteDimensional.of_injective
      (ContinuousMultilinearMap.toMultilinearMapLinear :
        (X [×m]→L[ℝ] G) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin m ↦ X) G)
      ContinuousMultilinearMap.toMultilinearMap_injective
  exact FiniteDimensional.proper ℝ _

theorem cauchySub {g : ℕ → ℕ → X → G} {K : ℕ → Set X} (hK : ∀ j, IsCompact (K j))
    (hg : ∀ j i, ContDiff ℝ ∞ (g j i)) (h0 : ∀ j i, tsupport (g j i) ⊆ K j)
    (hb : ∀ j m, ∃ C, ∀ i x, ‖iteratedFDeriv ℝ m (g j i) x‖ ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ j m, ∀ ε > 0, ∃ N, ∀ a ≥ N, ∀ b ≥ N, ∀ x,
      ‖iteratedFDeriv ℝ m (g j (k a)) x - iteratedFDeriv ℝ m (g j (k b)) x‖ ≤ ε := by
  haveI : ∀ j, CompactSpace (K j) := fun j ↦ isCompact_iff_compactSpace.mp (hK j)
  haveI : ∀ m, ProperSpace (X [×m]→L[ℝ] G) := multiProper
  let F : ∀ p : ℕ × ℕ, ℕ → BoundedContinuousFunction (K p.1) (X [×p.2]→L[ℝ] G) := fun p i ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ iteratedFDeriv ℝ p.2 (g p.1 i) x,
      (((hg p.1 i).continuous_iteratedFDeriv (m := p.2) (by exact_mod_cast le_top)).comp
        continuous_subtype_val)⟩
  have hA : ∀ p, IsCompact (closure (range (F p))) := by
    intro p
    obtain ⟨C, hC⟩ := hb p.1 p.2
    obtain ⟨C', hC'⟩ := hb p.1 (p.2 + 1)
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 C)
      (isCompact_closedBall _ _)
    · rintro _ x ⟨i, rfl⟩
      simpa [F] using hC i x
    · apply UniformEquicontinuous.equicontinuous
      apply LipschitzWith.uniformEquicontinuous _ (Real.toNNReal C')
      rintro ⟨_, i, rfl⟩
      have hl : LipschitzWith (Real.toNNReal C') (iteratedFDeriv ℝ p.2 (g p.1 i)) := by
        apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
        · exact (hg p.1 i).differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top _)
        · intro x
          rw [← NNReal.coe_le_coe, coe_nnnorm, norm_fderiv_iteratedFDeriv]
          exact (hC' i x).trans (Real.le_coe_toNNReal _)
      exact (hl.comp (LipschitzWith.subtype_val _)).weaken (by simp)
  obtain ⟨a, -, k, hk, ht⟩ := (isCompact_univ_pi hA).tendsto_subseq
    (x := fun i p ↦ F p i) (fun i p _ ↦ subset_closure ⟨i, rfl⟩)
  refine ⟨k, hk, fun j m ε he ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ((tendsto_pi_nhds.mp ht (j, m)).cauchySeq) ε he
  refine ⟨N, fun a ha b hb x ↦ ?_⟩
  by_cases hx : x ∈ K j
  · have := (BoundedContinuousFunction.dist_coe_le_dist (f := F (j,m) (k a)) (g := F (j,m) (k b))
      ⟨x, hx⟩).trans (hN a ha b hb).le
    simpa [F, dist_eq_norm] using this
  · have hz : ∀ i, iteratedFDeriv ℝ m (g j i) x = 0 := fun i ↦ by
      by_contra hne
      exact hx (h0 j i (support_iteratedFDeriv_subset m (Function.mem_support.mpr hne)))
    simp [hz, he.le]

theorem smul_small {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {α : Z → ℝ}
    (ha : ContDiff ℝ ∞ α) (hα : ∀ m, ∃ C, ∀ z, ‖iteratedFDeriv ℝ m α z‖ ≤ C) (m : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (β : Z → G) (ε : ℝ), 0 ≤ ε → ContDiff ℝ ∞ β →
      (∀ l ≤ m, ∀ z, ‖iteratedFDeriv ℝ l β z‖ ≤ ε) →
      ∀ z, ‖iteratedFDeriv ℝ m (fun z ↦ α z • β z) z‖ ≤ A * ε := by
  choose C hC using hα
  refine ⟨1 + ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * |C i|, by positivity, ?_⟩
  intro β ε he hβ h z
  refine (norm_iteratedFDeriv_smul_le ha hβ z (n := m) (by exact_mod_cast le_top)).trans ?_
  rw [add_mul, one_mul, Finset.sum_mul]
  refine (Finset.sum_le_sum fun i hi ↦ ?_).trans (le_add_of_nonneg_left he)
  have h1 := (hC i z).trans (le_abs_self _)
  have h2 := h (m - i) (Nat.sub_le _ _) z
  gcongr

theorem cutoffSeq {Ω : Set X} (ho : IsOpen Ω) :
    ∃ ρ : ℕ → X → ℝ, (∀ j, ContDiff ℝ ∞ (ρ j) ∧ HasCompactSupport (ρ j) ∧ tsupport (ρ j) ⊆ Ω) ∧
      ∀ x ∈ Ω, ∃ j, ρ j =ᶠ[𝓝 x] 1 := by
  have h1 : ∀ x ∈ Ω, ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
      f =ᶠ[𝓝 x] 1 := by
    intro x hx
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp ho x hx
    let f : ContDiffBump x := ⟨r/4, r/2, by positivity, by linarith⟩
    refine ⟨f, f.contDiff, f.hasCompactSupport, ?_, f.eventuallyEq_one⟩
    rw [f.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change r/2 < r; linarith)).trans hs
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · refine ⟨fun _ _ ↦ 0, fun _ ↦ ⟨contDiff_const, HasCompactSupport.zero, ?_⟩, fun x hx ↦ hx.elim⟩
    simp [tsupport]
  choose! f hf using h1
  obtain ⟨t, ht, htc, hU⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := Ω) (f := fun x ↦ {y | f x =ᶠ[𝓝 y] 1})
    (fun x hx ↦ mem_nhdsWithin_of_mem_nhds (Eventually.eventually_nhds (hf x hx).2.2.2))
  have hne : t.Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.mp (hU hx0)
    exact ⟨y, hy⟩
  obtain ⟨e, rfl⟩ := htc.exists_eq_range hne
  refine ⟨fun j ↦ f (e j), fun j ↦ ?_, fun x hx ↦ ?_⟩
  · have := hf (e j) (ht ⟨j, rfl⟩)
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  · obtain ⟨y, ⟨j, rfl⟩, hy⟩ := mem_iUnion₂.mp (hU hx)
    exact ⟨j, hy⟩

theorem timeCut (i : ℕ) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    (∀ l : ℕ, i < l → χ (1 / ((l : ℝ) + 1)) = 1) ∧ ∀ l : ℕ, l ≤ i → χ (1 / ((l : ℝ) + 1)) = 0 := by
  let θ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  refine ⟨fun s ↦ θ s * Real.smoothTransition ((1 / ((i : ℝ) + 1) - s) * ((i + 1) * (i + 2))),
    θ.contDiff.mul (Real.smoothTransition.contDiff.comp (by fun_prop)),
    θ.hasCompactSupport.mul_right, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · have h1 : θ (1 / ((l : ℝ) + 1)) = 1 := by
      apply θ.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)]
      change _ ≤ (1 : ℝ)
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    simp only [h1, one_mul]
    apply Real.smoothTransition.one_of_one_le
    have hl' : (i : ℝ) + 1 ≤ l := by exact_mod_cast hl
    have h2 : 1 / ((l : ℝ) + 1) ≤ 1 / ((i : ℝ) + 2) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    have h3 : (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) * ((i + 1) * (i + 2)) = 1 := by
      field_simp; ring
    calc (1 : ℝ) = (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) * ((i + 1) * (i + 2)) := h3.symm
      _ ≤ _ := by gcongr
  · have hl' : (l : ℝ) ≤ i := by exact_mod_cast hl
    have h2 : 1 / ((i : ℝ) + 1) ≤ 1 / ((l : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    dsimp only
    rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem interp {Ω : Set X} (ho : IsOpen Ω) {f : ℕ → X → G}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) Ω)
    (hb : ∀ K ⊆ Ω, IsCompact K → ∀ m, ∃ C, ∀ i, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f i) x‖ ≤ C) :
    ∃ (k : ℕ → ℕ) (F : ℝ × X → G), StrictMono k ∧ ContDiffOn ℝ ∞ F (univ ×ˢ Ω) ∧
      ∀ i : ℕ, ∀ x ∈ Ω, F (1 / ((i : ℝ) + 1), x) = f (k i) x := by
  obtain ⟨ρ, hρ, hc⟩ := cutoffSeq ho
  let g : ℕ → ℕ → X → G := fun j i x ↦ ρ j x • f i x
  have hg : ∀ j i, ContDiff ℝ ∞ (g j i) := by
    intro j i
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact (hρ j).1.contDiffAt.smul ((hf i).contDiffAt (ho.mem_nhds hx))
    · have : g j i =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (ρ j)).isOpen_compl.mem_nhds
          (fun h ↦ hx ((hρ j).2.2 h))] with y hy
        simp [g, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hs : ∀ j i, tsupport (g j i) ⊆ tsupport (ρ j) := fun j i ↦
    closure_mono (Function.support_smul_subset_left _ _)
  have hgb : ∀ j m, ∃ C, ∀ i x, ‖iteratedFDeriv ℝ m (g j i) x‖ ≤ C := by
    intro j m
    have h1 : ∀ l, ∃ C, ∀ x, ‖iteratedFDeriv ℝ l (ρ j) x‖ ≤ C := fun l ↦
      ((hρ j).2.1.iteratedFDeriv l).exists_bound_of_continuous
        ((hρ j).1.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    choose A hA using h1
    choose C hC using hb _ (hρ j).2.2 (hρ j).2.1
    refine ⟨∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) * |A l| * |C (m - l)|, fun i x ↦ ?_⟩
    by_cases hx : x ∈ tsupport (ρ j)
    · have hxo := (hρ j).2.2 hx
      have h2 := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (𝕜' := ℝ) (s := Ω) (n := m)
        (hρ j).1.contDiffOn (hf i) ho.uniqueDiffOn hxo (by exact_mod_cast le_top)
      simp only [iteratedFDerivWithin_of_isOpen _ ho hxo] at h2
      refine h2.trans (Finset.sum_le_sum fun l _ ↦ ?_)
      have h3 := (hA l x).trans (le_abs_self _)
      have h4 := (hC (m - l) i x hx).trans (le_abs_self _)
      gcongr
    · have : iteratedFDeriv ℝ m (g j i) x = 0 := by
        by_contra hne
        exact hx (hs j i (support_iteratedFDeriv_subset m (Function.mem_support.mpr hne)))
      rw [this, norm_zero]
      positivity
  obtain ⟨k₀, hk₀, hC⟩ := cauchySub (fun j ↦ (hρ j).2.1) hg hs hgb
  choose χ hχ hχc hχ1 hχ0 using timeCut
  have hχb : ∀ i m, ∃ C, ∀ z : ℝ × X, ‖iteratedFDeriv ℝ m (fun z : ℝ × X ↦ χ i z.1) z‖ ≤ C := by
    intro i m
    obtain ⟨C, hC⟩ := ((hχc i).iteratedFDeriv m).exists_bound_of_continuous
        ((hχ i).continuous_iteratedFDeriv (by exact_mod_cast le_top))
    refine ⟨C, fun z ↦ ?_⟩
    have := (ContinuousLinearMap.fst ℝ ℝ X).iteratedFDeriv_comp_right (hχ i) z (i := m)
      (by exact_mod_cast le_top)
    change ‖iteratedFDeriv ℝ m (χ i ∘ ContinuousLinearMap.fst ℝ ℝ X) z‖ ≤ C
    rw [this]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hC _)
    exact Finset.prod_le_one (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ ContinuousLinearMap.norm_fst_le ..
  have hP : ∀ i, ∃ N, ∀ a ≥ N, ∀ b ≥ a, ∀ j ≤ i, ∀ m ≤ i, ∀ z : ℝ × X,
      ‖iteratedFDeriv ℝ m (fun z : ℝ × X ↦ χ i z.1 • (g j (k₀ b) z.2 - g j (k₀ a) z.2)) z‖ ≤
        (1/2 : ℝ)^i := by
    intro i
    have hq : ∀ j m, ∃ N, ∀ a ≥ N, ∀ b ≥ a, ∀ z : ℝ × X,
      ‖iteratedFDeriv ℝ m (fun z : ℝ × X ↦ χ i z.1 • (g j (k₀ b) z.2 - g j (k₀ a) z.2)) z‖ ≤
        (1/2 : ℝ)^i := by
      intro j m
      obtain ⟨A, hA, h⟩ := smul_small (G := G) (α := fun z : ℝ × X ↦ χ i z.1)
        ((hχ i).comp contDiff_fst) (hχb i) m
      have he : 0 < (1/2 : ℝ)^i / A := by positivity
      choose N hN using fun l ↦ hC j l _ he
      refine ⟨∑ l ∈ Finset.range (m + 1), N l, fun a ha b hb z ↦ ?_⟩
      have := h (fun z ↦ g j (k₀ b) z.2 - g j (k₀ a) z.2) _ he.le
        (((hg _ _).comp contDiff_snd).sub ((hg _ _).comp contDiff_snd)) ?_ z
      · rwa [mul_div_cancel₀ _ hA.ne'] at this
      · intro l hl z
        have hNl : N l ≤ a := (Finset.single_le_sum (f := N) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans ha
        have hd : ContDiff ℝ ∞ (g j (k₀ b) - g j (k₀ a)) := (hg _ _).sub (hg _ _)
        have := (ContinuousLinearMap.snd ℝ ℝ X).iteratedFDeriv_comp_right hd z (i := l)
          (by exact_mod_cast le_top)
        change ‖iteratedFDeriv ℝ l ((g j (k₀ b) - g j (k₀ a)) ∘ ContinuousLinearMap.snd ℝ ℝ X) z‖ ≤ _
        rw [this]
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_
        · exact Finset.prod_le_one (fun _ _ ↦ norm_nonneg _) fun _ _ ↦
            ContinuousLinearMap.norm_snd_le ..
        · rw [iteratedFDeriv_sub_apply ((hg _ _).contDiffAt.of_le (by exact_mod_cast le_top))
            ((hg _ _).contDiffAt.of_le (by exact_mod_cast le_top))]
          exact hN l b (hNl.trans hb) a hNl _
    choose N hN using hq
    refine ⟨∑ j ∈ Finset.range (i+1), ∑ m ∈ Finset.range (i+1), N j m, fun a ha b hb j hj m hm ↦ ?_⟩
    apply hN j m a _ b hb
    refine le_trans ?_ ha
    exact (Finset.single_le_sum (f := N j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans
      (Finset.single_le_sum (f := fun j ↦ ∑ m ∈ Finset.range (i+1), N j m)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_eventually' hP
  let k := k₀ ∘ φ
  refine ⟨k, fun z ↦ f (k 0) z.2 + ∑' i, χ i z.1 • (f (k (i+1)) z.2 - f (k i) z.2),
    hk₀.comp hφ, ?_, ?_⟩
  · rintro ⟨s, x⟩ ⟨-, hx⟩
    obtain ⟨j, hj⟩ := hc x hx
    have hF : ContDiff ℝ ∞ (fun z : ℝ × X ↦ g j (k 0) z.2 +
        ∑' i, χ i z.1 • (g j (k (i+1)) z.2 - g j (k i) z.2)) := by
      apply ((hg _ _).comp contDiff_snd).add
      apply contDiff_tsum_of_eventually (v := fun _ i ↦ (1/2 : ℝ)^i)
      · exact fun i ↦ ((hχ i).comp contDiff_fst).smul
          (((hg _ _).comp contDiff_snd).sub ((hg _ _).comp contDiff_snd))
      · exact fun _ _ ↦ summable_geometric_of_lt_one (by norm_num) (by norm_num)
      · intro m _
        rw [Nat.cofinite_eq_atTop]
        filter_upwards [eventually_ge_atTop (max j m)] with i hi z
        exact hφ' i (φ (i+1)) (hφ.monotone (Nat.le_succ i)) j ((le_max_left _ _).trans hi) m
          ((le_max_right _ _).trans hi) z
    refine (hF.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(continuousAt_snd (p := (s, x))).eventually hj] with z hz
    simp [g, show ρ j z.2 = 1 from hz]
  · intro i x hx
    dsimp only
    rw [tsum_eq_sum (s := Finset.range i)]
    · rw [Finset.sum_congr rfl (g := fun l ↦ f (k (l+1)) x - f (k l) x)]
      · rw [Finset.sum_range_sub (fun l ↦ f (k l) x)]
        abel
      · intro l hl
        rw [hχ1 l i (Finset.mem_range.mp hl), one_smul]
    · intro l hl
      rw [hχ0 l i (by simpa using hl), zero_smul]

end Interp
end H3

end

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace H3

section Unif

variable {ι : Type} {X Y Z V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniform bounds of the derivatives of order at most `m` of a family at the points of `S`. -/
def Bd (m : ℕ) (S : ι → Set X) (g : ι → X → Y) : Prop :=
  (∀ i, ∀ x ∈ S i, ContDiffAt ℝ ∞ (g i) x) ∧
    ∃ C : ℝ, ∀ i, ∀ x ∈ S i, ∀ l ≤ m, ‖iteratedFDeriv ℝ l (g i) x‖ ≤ C

variable {S : ι → Set X} {m n : ℕ} {f g : ι → X → Y}

theorem leNat (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem evN {f : X → Y} {x : X} (n : ℕ) (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n f y := (h.of_le (leNat n)).eventually (by simp)

theorem leib (B : Y →L[ℝ] Z →L[ℝ] V) {f : X → Y} {g : X → Z} {x : X} (n : ℕ)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ‖iteratedFDeriv ℝ n (fun y ↦ B (f y) (g y)) x‖ ≤ ‖B‖ * ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  obtain ⟨u, hu, hf'⟩ := hf.contDiffOn (m := n) (leNat n) (by simp)
  obtain ⟨v, hv, hg'⟩ := hg.contDiffOn (m := n) (leNat n) (by simp)
  obtain ⟨w, hw, ho, hx⟩ := mem_nhds_iff.mp (inter_mem hu hv)
  have := B.norm_iteratedFDerivWithin_le_of_bilinear (n := n)
    (hf'.mono (hw.trans inter_subset_left)) (hg'.mono (hw.trans inter_subset_right))
    ho.uniqueDiffOn hx le_rfl
  simpa only [iteratedFDerivWithin_of_isOpen _ ho hx] using this

theorem faa {g : Y → Z} {f : X → Y} {x : X} (n : ℕ)
    (hg : ContDiffAt ℝ ∞ g (f x)) (hf : ContDiffAt ℝ ∞ f x) {C D : ℝ}
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨u, hu, hf'⟩ := hf.contDiffOn (m := n) (leNat n) (by simp)
  obtain ⟨v, hv, hg'⟩ := hg.contDiffOn (m := n) (leNat n) (by simp)
  obtain ⟨t, htv, hto, hxt⟩ := mem_nhds_iff.mp hv
  obtain ⟨w, hw, ho, hx⟩ := mem_nhds_iff.mp
    (inter_mem hu (hf.continuousAt (hto.mem_nhds hxt)))
  have := norm_iteratedFDerivWithin_comp_le (n := n) (hg'.mono htv)
    (hf'.mono (hw.trans inter_subset_left)) le_rfl hto.uniqueDiffOn ho.uniqueDiffOn
    (fun y hy ↦ (hw hy).2) hx (C := C) (D := D)
    (fun i hi ↦ by rw [iteratedFDerivWithin_of_isOpen _ hto hxt]; exact hC i hi)
    (fun i h1 hi ↦ by rw [iteratedFDerivWithin_of_isOpen _ ho hx]; exact hD i h1 hi)
  rwa [iteratedFDerivWithin_of_isOpen _ ho hx] at this

namespace Bd

theorem mono (h : Bd m S f) (hn : n ≤ m) : Bd n S f :=
  ⟨h.1, h.2.imp fun _ hC i x hx l hl ↦ hC i x hx l (hl.trans hn)⟩

theorem subset {T : ι → Set X} (h : Bd m S f) (hs : ∀ i, T i ⊆ S i) : Bd m T f :=
  ⟨fun i x hx ↦ h.1 i x (hs i hx), h.2.imp fun _ hC i x hx ↦ hC i x (hs i hx)⟩

theorem congr (h : Bd m S f) (he : ∀ i, ∀ x ∈ S i, g i =ᶠ[𝓝 x] f i) : Bd m S g := by
  refine ⟨fun i x hx ↦ (h.1 i x hx).congr_of_eventuallyEq (he i x hx), ?_⟩
  obtain ⟨C, hC⟩ := h.2
  refine ⟨C, fun i x hx l hl ↦ ?_⟩
  rw [((he i x hx).iteratedFDeriv ℝ l).eq_of_nhds]
  exact hC i x hx l hl

theorem zero_iff : Bd 0 S f ↔ (∀ i, ∀ x ∈ S i, ContDiffAt ℝ ∞ (f i) x) ∧
    ∃ C : ℝ, ∀ i, ∀ x ∈ S i, ‖f i x‖ ≤ C := by
  refine and_congr_right fun _ ↦ exists_congr fun C ↦ forall_congr' fun i ↦ forall₂_congr
    fun x _ ↦ ⟨fun h ↦ by simpa using h 0 le_rfl, fun h l hl ↦ ?_⟩
  obtain rfl : l = 0 := by omega
  simpa using h

theorem succ_iff : Bd (m + 1) S f ↔ Bd 0 S f ∧ Bd m S (fun i ↦ fderiv ℝ (f i)) := by
  constructor
  · intro h
    refine ⟨h.mono (Nat.zero_le _), fun i x hx ↦ (h.1 i x hx).fderiv_right (by simp), ?_⟩
    obtain ⟨C, hC⟩ := h.2
    refine ⟨C, fun i x hx l hl ↦ ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    exact hC i x hx _ (Nat.succ_le_succ hl)
  · rintro ⟨h0, h1⟩
    obtain ⟨C, hC⟩ := h0.2
    obtain ⟨C', hC'⟩ := h1.2
    refine ⟨h0.1, max C C', fun i x hx l hl ↦ ?_⟩
    rcases l with _ | l
    · exact (hC i x hx 0 le_rfl).trans (le_max_left _ _)
    · rw [← norm_iteratedFDeriv_fderiv]
      exact (hC' i x hx l (Nat.le_of_succ_le_succ hl)).trans (le_max_right _ _)

theorem ofBound (hs : ∀ i, ∀ x ∈ S i, ContDiffAt ℝ ∞ (f i) x)
    (h : ∀ l ≤ m, ∃ C : ℝ, ∀ i, ∀ x ∈ S i, ‖iteratedFDeriv ℝ l (f i) x‖ ≤ C) : Bd m S f := by
  refine ⟨hs, ?_⟩
  induction m with
  | zero =>
    obtain ⟨C, hC⟩ := h 0 le_rfl
    exact ⟨C, fun i x hx l hl ↦ by obtain rfl : l = 0 := by omega
                                   exact hC i x hx⟩
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih fun l hl ↦ h l (hl.trans (Nat.le_succ _))
    obtain ⟨C', hC'⟩ := h (m + 1) le_rfl
    refine ⟨max C C', fun i x hx l hl ↦ ?_⟩
    rcases Nat.of_le_succ hl with hl | rfl
    · exact (hC i x hx l hl).trans (le_max_left _ _)
    · exact (hC' i x hx).trans (le_max_right _ _)

theorem bilin (B : Y →L[ℝ] Z →L[ℝ] V) {g : ι → X → Z} (hf : Bd m S f) (hg : Bd m S g) :
    Bd m S (fun i x ↦ B (f i x) (g i x)) := by
  refine ofBound (fun i x hx ↦ (B.contDiff.contDiffAt.comp x (hf.1 i x hx)).clm_apply
    (hg.1 i x hx)) fun l hl ↦ ?_
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨‖B‖ * ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * |C| * |D|, fun i x hx ↦ ?_⟩
  refine (leib B l (hf.1 i x hx) (hg.1 i x hx)).trans ?_
  gcongr with j hj
  · exact (hC i x hx j (by have := Finset.mem_range.mp hj; omega)).trans (le_abs_self _)
  · exact (hD i x hx _ (by omega)).trans (le_abs_self _)

theorem add (hf : Bd m S f) (hg : Bd m S g) : Bd m S (fun i x ↦ f i x + g i x) := by
  refine ofBound (fun i x hx ↦ (hf.1 i x hx).add (hg.1 i x hx)) fun l hl ↦ ?_
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨C + D, fun i x hx ↦ ?_⟩
  have : iteratedFDeriv ℝ l (f i + g i) x = _ :=
    iteratedFDeriv_add_apply ((hf.1 i x hx).of_le (leNat l)) ((hg.1 i x hx).of_le (leNat l))
  change ‖iteratedFDeriv ℝ l (f i + g i) x‖ ≤ _
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add (hC i x hx l hl) (hD i x hx l hl))

theorem const {c : ι → Y} {C : ℝ} (h : ∀ i, ‖c i‖ ≤ C) : Bd m S (fun i _ ↦ c i) := by
  refine ⟨fun i x _ ↦ contDiffAt_const, max C 0, fun i x _ l _ ↦ ?_⟩
  rcases l with _ | l
  · simpa using Or.inl (h i)
  · rw [iteratedFDeriv_const_of_ne (by simp)]
    simp

theorem comp {T : ι → Set Y} {g : ι → Y → Z} (hg : Bd m T g) (hf : Bd m S f)
    (hm : ∀ i, MapsTo (f i) (S i) (T i)) : Bd m S (fun i ↦ g i ∘ f i) := by
  refine ofBound (fun i x hx ↦ (hg.1 i _ (hm i hx)).comp x (hf.1 i x hx)) fun l hl ↦ ?_
  obtain ⟨C, hC⟩ := hg.2
  obtain ⟨D, hD⟩ := hf.2
  refine ⟨l.factorial * C * (max D 1)^l, fun i x hx ↦ ?_⟩
  refine faa l (hg.1 i _ (hm i hx)) (hf.1 i x hx) (fun j hj ↦ hC i _ (hm i hx) j (hj.trans hl))
    fun j h1 hj ↦ ((hD i x hx j (hj.trans hl)).trans (le_max_left _ 1)).trans ?_
  exact le_self_pow₀ (le_max_right _ _) (by omega)

theorem clm (L : Y →L[ℝ] Z) (hf : Bd m S f) : Bd m S (fun i x ↦ L (f i x)) := by
  refine ofBound (fun i x hx ↦ L.contDiff.contDiffAt.comp x (hf.1 i x hx)) fun l hl ↦ ?_
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨‖L‖ * C, fun i x hx ↦ ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left (hf.1 i x hx) (leNat l)).trans
    (mul_le_mul_of_nonneg_left (hC i x hx l hl) (norm_nonneg _))

theorem neg (hf : Bd m S f) : Bd m S (fun i x ↦ -f i x) := by
  simpa using hf.clm (-ContinuousLinearMap.id ℝ Y)

theorem sub (hf : Bd m S f) (hg : Bd m S g) : Bd m S (fun i x ↦ f i x - g i x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem prodMk {g : ι → X → Z} (hf : Bd m S f) (hg : Bd m S g) :
    Bd m S (fun i x ↦ (f i x, g i x)) := by
  simpa using (hf.clm (ContinuousLinearMap.inl ℝ Y Z)).add (hg.clm (ContinuousLinearMap.inr ℝ Y Z))

theorem app {F : ι → X → Y →L[ℝ] Z} (hF : Bd m S F) (hf : Bd m S f) :
    Bd m S (fun i x ↦ F i x (f i x)) := by
  simpa using hF.bilin (ContinuousLinearMap.id ℝ (Y →L[ℝ] Z)) hf

theorem compL {F : ι → X → Z →L[ℝ] V} {G : ι → X → Y →L[ℝ] Z} (hF : Bd m S F) (hG : Bd m S G) :
    Bd m S (fun i x ↦ (F i x).comp (G i x)) :=
  hF.bilin (ContinuousLinearMap.compL ℝ Y Z V) hG

theorem inv {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {g h : ι → X → R} (h0 : Bd 0 S h)
    (e : ∀ i, ∀ x ∈ S i, ∀ᶠ y in 𝓝 x, h i y * g i y = 1 ∧ g i y * h i y = 1) :
    ∀ m, Bd m S g → Bd m S h := by
  intro m
  induction m with
  | zero => exact fun _ ↦ h0
  | succ m ih =>
    intro hg
    have hm := ih (hg.mono (Nat.le_succ _))
    refine succ_iff.mpr ⟨h0, ?_⟩
    have h1 := (((hm.bilin (ContinuousLinearMap.mulLeftRight ℝ R) hm).compL
      (succ_iff.mp hg).2)).neg
    apply h1.congr
    intro i x hx
    filter_upwards [evN 1 (h0.1 i x hx), evN 1 (hg.1 i x hx),
      (e i x hx).eventually_nhds] with y h2 h3 h4
    ext v
    have h5 := (h2.differentiableAt (by simp)).hasFDerivAt.mul'
      (h3.differentiableAt (by simp)).hasFDerivAt
    have h6 : HasFDerivAt (fun y ↦ h i y * g i y) (0 : X →L[ℝ] R) y :=
      (hasFDerivAt_const (1 : R) y).congr_of_eventuallyEq (h4.mono fun _ h ↦ h.1)
    have h7 := DFunLike.congr_fun (h5.unique h6) v
    simp at h7
    have h8 : fderiv ℝ (h i) y v = fderiv ℝ (h i) y v * (g i y * h i y) := by
      rw [h4.self_of_nhds.2, mul_one]
    rw [h8, ← mul_assoc, eq_neg_of_add_eq_zero_right h7]
    simp

theorem auto {T : ι → Set Y} {R : ι → Y → X →L[ℝ] Y} (hR : ∀ m, Bd m T R) (h0 : Bd 0 S f)
    (hm : ∀ i, MapsTo (f i) (S i) (T i))
    (e : ∀ i, ∀ x ∈ S i, ∀ᶠ y in 𝓝 x, fderiv ℝ (f i) y = R i (f i y)) : ∀ m, Bd m S f := by
  intro m
  induction m with
  | zero => exact h0
  | succ m ih => exact succ_iff.mpr ⟨h0, ((hR m).comp ih hm).congr e⟩

end Bd

section Radial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ}

theorem radial_zero {q h : E → Y} {N : E → Y →L[ℝ] Y} {k : ℕ} (hr : 0 ≤ r)
    (hq : ∀ u ∈ Metric.closedBall (0 : E) r, ContDiffAt ℝ ∞ q u)
    (hN : ∀ u ∈ Metric.closedBall (0 : E) r, ‖N u‖ ≤ 1/2) {H : ℝ}
    (hh : ∀ u ∈ Metric.closedBall (0 : E) r, ‖h u‖ ≤ H)
    (e : ∀ u ∈ Metric.closedBall (0 : E) r,
      fderiv ℝ q u u + ((k : ℝ) + 1) • q u = N u (q u) + h u) :
    ∀ u ∈ Metric.closedBall (0 : E) r, ‖q u‖ ≤ 2 * H := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨w, hw, hmax⟩ := (isCompact_closedBall (0 : E) r).exists_isMaxOn
    ⟨0, by simpa using hr⟩ (f := fun u ↦ ‖q u‖)
    (fun u hu ↦ (hq u hu).continuousAt.norm.continuousWithinAt)
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, s • w ∈ Metric.closedBall (0 : E) r := by
    intro s hs
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (mem_closedBall_zero_iff.mp hw)
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ ↦ s^(k+1) • q (s • w))
      (s^k • (N (s • w) (q (s • w)) + h (s • w))) (Icc 0 1) s := by
    intro s hs'
    have h1 : HasDerivAt (fun s : ℝ ↦ s • w) w s := by
      simpa using (hasDerivAt_id s).smul_const w
    have h2 := ((hq _ (hs s hs')).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s h1
    have h3 := (hasDerivAt_pow (k+1) s).smul h2
    refine h3.hasDerivWithinAt.congr_deriv ?_
    rw [← e _ (hs s hs'), map_smul, smul_add, smul_smul, smul_smul]
    simp only [Function.comp, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    congr 2
    ring
  have hb := norm_image_sub_le_of_norm_deriv_le_segment_01' hd (C := ‖q w‖ / 2 + H) ?_
  · have h4 : ‖q w‖ ≤ ‖q w‖ / 2 + H := by simpa using hb
    intro u hu
    have h5 : ‖q u‖ ≤ ‖q w‖ := hmax hu
    linarith
  · intro s hs'
    have h1 := hs s (Ico_subset_Icc_self hs')
    have h5 : ‖q (s • w)‖ ≤ ‖q w‖ := hmax h1
    have h6 : ‖N (s • w) (q (s • w)) + h (s • w)‖ ≤ ‖q w‖ / 2 + H := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (hh _ h1))
      refine ((N _).le_opNorm _).trans ?_
      have := mul_le_mul (hN _ h1) h5 (norm_nonneg _) (by norm_num)
      linarith
    rw [norm_smul, norm_pow, Real.norm_of_nonneg hs'.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs'.1 hs'.2.le)).trans h6

theorem Bd.radial (hr : 0 ≤ r) (m : ℕ) : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {q h : ι → E → Y} {N : ι → E → Y →L[ℝ] Y} (k : ℕ),
    (∀ i, ∀ u ∈ Metric.closedBall (0 : E) r, ContDiffAt ℝ ∞ (q i) u) →
    (∀ i, ∀ u ∈ Metric.closedBall (0 : E) r, ‖N i u‖ ≤ 1/2) →
    (∀ i, ∀ u ∈ Metric.closedBall (0 : E) r, ∀ᶠ u in 𝓝 u,
      fderiv ℝ (q i) u u + ((k : ℝ) + 1) • q i u = N i u (q i u) + h i u) →
    Bd m (fun _ ↦ Metric.closedBall (0 : E) r) N → Bd m (fun _ ↦ Metric.closedBall (0 : E) r) h →
    Bd m (fun _ ↦ Metric.closedBall (0 : E) r) q := by
  have h0 : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {q h : ι → E → Y} {N : ι → E → Y →L[ℝ] Y} (k : ℕ),
    (∀ i, ∀ u ∈ Metric.closedBall (0 : E) r, ContDiffAt ℝ ∞ (q i) u) →
    (∀ i, ∀ u ∈ Metric.closedBall (0 : E) r, ‖N i u‖ ≤ 1/2) →
    (∀ i, ∀ u ∈ Metric.closedBall (0 : E) r, ∀ᶠ u in 𝓝 u,
      fderiv ℝ (q i) u u + ((k : ℝ) + 1) • q i u = N i u (q i u) + h i u) →
    Bd 0 (fun _ ↦ Metric.closedBall (0 : E) r) h →
    Bd 0 (fun _ ↦ Metric.closedBall (0 : E) r) q := by
    intro Y _ _ q h N k hq hN e hh
    obtain ⟨H, hH⟩ := (Bd.zero_iff.mp hh).2
    exact Bd.zero_iff.mpr ⟨hq, 2 * H, fun i ↦ radial_zero hr (hq i) (hN i) (hH i)
      fun u hu ↦ (e i u hu).self_of_nhds⟩
  induction m with
  | zero => exact fun k hq hN e _ hh ↦ h0 k hq hN e hh
  | succ m ih =>
    intro Y _ _ q h N k hq hN e hN' hh'
    have hq0 := h0 k hq hN e (hh'.mono (Nat.zero_le _))
    refine Bd.succ_iff.mpr ⟨hq0, ?_⟩
    have hqm := ih k hq hN e (hN'.mono (Nat.le_succ _)) (hh'.mono (Nat.le_succ _))
    apply ih (q := fun i ↦ fderiv ℝ (q i)) (k + 1)
      (h := fun i u ↦ ((ContinuousLinearMap.flip (fderiv ℝ (N i) u)) (q i u)) + fderiv ℝ (h i) u)
      (N := fun i u ↦ ContinuousLinearMap.compL ℝ E Y Y (N i u))
      (fun i u hu ↦ (hq i u hu).fderiv_right (by simp))
    · intro i u hu
      refine le_trans ?_ (hN i u hu)
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L ↦ ?_
      exact ContinuousLinearMap.opNorm_comp_le _ _
    · intro i u hu
      filter_upwards [(e i u hu).eventually_nhds, evN 2 (hq i u hu),
        evN 1 (hN'.1 i u hu), evN 1 (hh'.1 i u hu)] with v h1 h2 h3 h4
      ext w
      have hq2 : ContDiffAt ℝ 1 (fderiv ℝ (q i)) v := h2.fderiv_right (by norm_num)
      have d1 : HasFDerivAt (fun u ↦ fderiv ℝ (q i) u u + ((k : ℝ) + 1) • q i u) _ v :=
        ((hq2.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_id v)).add
          ((h2.differentiableAt (by simp)).hasFDerivAt.const_smul ((k : ℝ) + 1))
      have d2 : HasFDerivAt (fun u ↦ N i u (q i u) + h i u) _ v :=
        ((h3.differentiableAt (by simp)).hasFDerivAt.clm_apply
          (h2.differentiableAt (by simp)).hasFDerivAt).add
          (h4.differentiableAt (by simp)).hasFDerivAt
      have d3 := DFunLike.congr_fun (d1.unique (d2.congr_of_eventuallyEq h1)) w
      have hsym : fderiv ℝ (fderiv ℝ (q i)) v w v = fderiv ℝ (fderiv ℝ (q i)) v v w :=
        (h2.isSymmSndFDerivAt (by simp)) w v
      simp at d3 ⊢
      rw [hsym] at d3
      rw [← add_assoc, ← d3]
      module
    · exact Bd.clm (Z := (E →L[ℝ] Y) →L[ℝ] E →L[ℝ] Y) (ContinuousLinearMap.compL ℝ E Y Y)
        (hN'.mono (Nat.le_succ _))
    · refine Bd.add ?_ (Bd.succ_iff.mp hh').2
      exact (((Bd.succ_iff.mp hN').2).clm
        (ContinuousLinearMap.flipₗᵢ ℝ E Y Y).toContinuousLinearEquiv.toContinuousLinearMap).app hqm

end Radial

section Time

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Gronwall estimate on both sides of the initial time. -/
theorem gron {y y' : ℝ → Y} {J : Set ℝ} {t₀ t K ε δ R : ℝ} (ho : J.OrdConnected) (h0 : t₀ ∈ J)
    (ht : t ∈ J) (hR : |t - t₀| ≤ R) (hK : 0 ≤ K) (he : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hd : ∀ s ∈ J, HasDerivAt y (y' s) s) (hb : ∀ s ∈ J, ‖y' s‖ ≤ K * ‖y s‖ + ε)
    (hi : ‖y t₀‖ ≤ δ) : ‖y t‖ ≤ gronwallBound δ K ε R := by
  have key : ∀ (z z' : ℝ → Y) (T : ℝ), 0 ≤ T → T ≤ R →
      (∀ s ∈ Icc 0 T, HasDerivAt z (z' s) s) → (∀ s ∈ Icc 0 T, ‖z' s‖ ≤ K * ‖z s‖ + ε) →
      ‖z 0‖ ≤ δ → ‖z T‖ ≤ gronwallBound δ K ε R := by
    intro z z' T hT hTR hz hb hi
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := z) (f' := z') (a := 0) (b := T)
      (fun s hs ↦ (hz s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hz s (Ico_subset_Icc_self hs)).hasDerivWithinAt) hi
      (fun s hs ↦ hb s (Ico_subset_Icc_self hs)) T ⟨hT, le_rfl⟩
    rw [sub_zero] at this
    exact this.trans (gronwallBound_mono hδ he hK hTR)
  rcases le_total t₀ t with h | h
  · have hm : ∀ s ∈ Icc 0 (t - t₀), t₀ + s ∈ J := fun s hs ↦
      ho.out h0 ht ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have := key (fun s ↦ y (t₀ + s)) (fun s ↦ y' (t₀ + s)) (t - t₀) (by linarith)
      ((le_abs_self _).trans hR)
      (fun s hs ↦ by simpa using (hd _ (hm s hs)).comp_const_add t₀ s) (fun s hs ↦ hb _ (hm s hs))
      (by simpa using hi)
    simpa using this
  · have hm : ∀ s ∈ Icc 0 (t₀ - t), t₀ - s ∈ J := fun s hs ↦
      ho.out ht h0 ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have := key (fun s ↦ y (t₀ - s)) (fun s ↦ -y' (t₀ - s)) (t₀ - t) (by linarith)
      ((neg_sub t t₀ ▸ neg_le_abs _).trans hR)
      (fun s hs ↦ by simpa using (hd _ (hm s hs)).comp_const_sub t₀ s)
      (fun s hs ↦ by simpa using hb _ (hm s hs)) (by simpa using hi)
    simpa using this

theorem Bd.time {J : Set ℝ} {t₀ R : ℝ} {U : Set E} (ho : J.OrdConnected) (h0 : t₀ ∈ J)
    (hR : ∀ t ∈ J, |t - t₀| ≤ R) (m : ℕ) :
    ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {y h : ι → ℝ × E → Y} {A : ι → ℝ × E → Y →L[ℝ] Y},
    (∀ i, ∀ p ∈ J ×ˢ U, ContDiffAt ℝ ∞ (y i) p) →
    (∀ i, ∀ p ∈ J ×ˢ U, ∀ᶠ p in 𝓝 p, fderiv ℝ (y i) p (1, 0) = A i p (y i p) + h i p) →
    Bd m (fun _ ↦ J ×ˢ U) A → Bd m (fun _ ↦ J ×ˢ U) h →
    Bd m (fun _ ↦ U) (fun i u ↦ y i (t₀, u)) → Bd m (fun _ ↦ J ×ˢ U) y := by
  have base : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {y h : ι → ℝ × E → Y} {A : ι → ℝ × E → Y →L[ℝ] Y},
    (∀ i, ∀ p ∈ J ×ˢ U, ContDiffAt ℝ ∞ (y i) p) →
    (∀ i, ∀ p ∈ J ×ˢ U, ∀ᶠ p in 𝓝 p, fderiv ℝ (y i) p (1, 0) = A i p (y i p) + h i p) →
    Bd 0 (fun _ ↦ J ×ˢ U) A → Bd 0 (fun _ ↦ J ×ˢ U) h →
    Bd 0 (fun _ ↦ U) (fun i u ↦ y i (t₀, u)) → Bd 0 (fun _ ↦ J ×ˢ U) y := by
    intro Y _ _ y h A hy e hA hh hi
    obtain ⟨K, hK⟩ := (Bd.zero_iff.mp hA).2
    obtain ⟨ε, hε⟩ := (Bd.zero_iff.mp hh).2
    obtain ⟨δ, hδ⟩ := (Bd.zero_iff.mp hi).2
    refine Bd.zero_iff.mpr ⟨hy, gronwallBound |δ| |K| |ε| R, ?_⟩
    rintro i ⟨t, u⟩ ⟨ht, hu⟩
    apply gron (y := fun s ↦ y i (s, u)) (y' := fun s ↦ fderiv ℝ (y i) (s, u) (1, 0)) ho h0 ht
      (hR t ht) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    · intro s hs
      exact ((hy i (s, u) ⟨hs, hu⟩).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s u))
    · intro s hs
      rw [(e i (s, u) ⟨hs, hu⟩).self_of_nhds]
      refine (norm_add_le _ _).trans (add_le_add (((A i (s,u)).le_opNorm _).trans ?_)
        ((hε i (s, u) ⟨hs, hu⟩).trans (le_abs_self _)))
      exact mul_le_mul_of_nonneg_right ((hK i (s, u) ⟨hs, hu⟩).trans (le_abs_self _))
        (norm_nonneg _)
    · exact (hδ i u hu).trans (le_abs_self _)
  induction m with
  | zero => exact base
  | succ m ih =>
    intro Y _ _ y h A hy e hA hh hi
    have hym := ih hy e (hA.mono (Nat.le_succ _)) (hh.mono (Nat.le_succ _))
      (hi.mono (Nat.le_succ _))
    have hq := ih (y := fun i p ↦ (fderiv ℝ (y i) p).comp (ContinuousLinearMap.inr ℝ ℝ E))
      (A := fun i p ↦ ContinuousLinearMap.compL ℝ E Y Y (A i p))
      (h := fun i p ↦ (((ContinuousLinearMap.flip (fderiv ℝ (A i) p)) (y i p)) +
        fderiv ℝ (h i) p).comp (ContinuousLinearMap.inr ℝ ℝ E)) ?_ ?_ ?_ ?_ ?_
    · refine Bd.succ_iff.mpr ⟨hym.mono (Nat.zero_le _), ?_⟩
      have h1 : Bd m (fun _ ↦ J ×ˢ U) (fun i p ↦ A i p (y i p) + h i p) :=
        ((hA.mono (Nat.le_succ _)).app hym).add (hh.mono (Nat.le_succ _))
      have h2 := (h1.clm (ContinuousLinearMap.smulRightL ℝ (ℝ × E) Y
        (ContinuousLinearMap.fst ℝ ℝ E))).add
        (hq.clm ((ContinuousLinearMap.compL ℝ (ℝ × E) E Y).flip (ContinuousLinearMap.snd ℝ ℝ E)))
      apply h2.congr
      intro i p hp
      filter_upwards [e i p hp] with p' hp'
      ext v
      · simp [← hp']
        exact map_zero _
      · simp
    · intro i p hp
      exact ((hy i p hp).fderiv_right (by simp)).clm_comp contDiffAt_const
    · intro i p hp
      filter_upwards [(e i p hp).eventually_nhds, evN 2 (hy i p hp),
        evN 1 (hA.1 i p hp), evN 1 (hh.1 i p hp)] with v h1 h2 h3 h4
      ext w
      have hq2 : ContDiffAt ℝ 1 (fderiv ℝ (y i)) v := h2.fderiv_right (by norm_num)
      have d1 := (hq2.differentiableAt (by simp)).hasFDerivAt.clm_apply
        (hasFDerivAt_const ((1 : ℝ), (0 : E)) v)
      have d2 : HasFDerivAt (fun u ↦ A i u (y i u) + h i u) _ v :=
        ((h3.differentiableAt (by simp)).hasFDerivAt.clm_apply
          (h2.differentiableAt (by simp)).hasFDerivAt).add
          (h4.differentiableAt (by simp)).hasFDerivAt
      have d3 := DFunLike.congr_fun (d1.unique (d2.congr_of_eventuallyEq h1)) (0, w)
      have d4 := (hq2.differentiableAt (by simp)).hasFDerivAt.clm_comp
        (hasFDerivAt_const (ContinuousLinearMap.inr ℝ ℝ E) v)
      have hsym : fderiv ℝ (fderiv ℝ (y i)) v (0, w) (1, 0) =
        fderiv ℝ (fderiv ℝ (y i)) v (1, 0) (0, w) :=
        (h2.isSymmSndFDerivAt (by simp)) _ _
      rw [d4.fderiv]
      simp at d3 ⊢
      rw [← hsym, d3]
      abel
    · exact Bd.clm (Z := (E →L[ℝ] Y) →L[ℝ] E →L[ℝ] Y) (ContinuousLinearMap.compL ℝ E Y Y)
        (hA.mono (Nat.le_succ _))
    · refine Bd.clm ((ContinuousLinearMap.compL ℝ E (ℝ × E) Y).flip
        (ContinuousLinearMap.inr ℝ ℝ E)) (f := fun i p ↦
          ((ContinuousLinearMap.flip (fderiv ℝ (A i) p)) (y i p)) + fderiv ℝ (h i) p) ?_
      refine Bd.add ?_ (Bd.succ_iff.mp hh).2
      exact (((Bd.succ_iff.mp hA).2).clm (ContinuousLinearMap.flipₗᵢ ℝ (ℝ × E) Y
        Y).toContinuousLinearEquiv.toContinuousLinearMap).app hym
    · refine ((Bd.succ_iff.mp hi).2).congr fun i u hu ↦ ?_
      filter_upwards [(continuousAt_const.prodMk continuousAt_id : ContinuousAt
        (fun u : E ↦ (t₀, u)) u).eventually (evN 1 (hy i (t₀, u) ⟨h0, hu⟩))] with v hv
      have h1 := (hv.differentiableAt (by simp)).hasFDerivAt.comp v
        ((hasFDerivAt_const t₀ v).prodMk (hasFDerivAt_id v))
      rw [show fderiv ℝ (fun u ↦ y i (t₀, u)) v = _ from h1.fderiv]
      ext w
      simp

end Time
end Unif
end H3

end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/911085011af6f57b8a88e5d0ebeab0af5e7651fc/proofs/mo-176743.lean#L434-L518 (via LTS Wiki)

open scoped BigOperators ContDiff Manifold Topology NNReal

open Set Filter Function Metric

namespace OMA.EuclidFlow

section

universe u

variable {K : Type*} {E F : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def postcompose (f : E → F) (hf : Continuous f) (u : C(K, E)) : C(K, F) :=
  (⟨f, hf⟩ : C(E, F)).comp u

private noncomputable def pointwiseApply :
    C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) := by
  let L : C(K, E →L[ℝ] F) →ₗ[ℝ] C(K, E) →ₗ[ℝ] C(K, F) :=
    LinearMap.mk₂ ℝ (fun A u ↦ ⟨fun k ↦ A k (u k), A.continuous.clm_apply u.continuous⟩)
      (fun A B u ↦ by ext k; rfl)
      (fun a A u ↦ by ext k; rfl)
      (fun A u v ↦ by ext k; exact (A k).map_add (u k) (v k))
      (fun a A u ↦ by ext k; exact (A k).map_smul a (u k))
  refine LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := C(K, E →L[ℝ] F)) (F := C(K, E)) (G := C(K, F)) L 1 ?_
  intro A u
  rw [one_mul]
  refine (ContinuousMap.norm_le (L A u) (mul_nonneg (norm_nonneg A) (norm_nonneg u))).2 fun k ↦ ?_
  change ‖A k (u k)‖ ≤ _
  exact ((A k).le_opNorm (u k)).trans
    (mul_le_mul (A.norm_coe_le_norm k) (u.norm_coe_le_norm k) (norm_nonneg _) (norm_nonneg _))

private lemma pointwiseApply_apply (A : C(K, E →L[ℝ] F)) (u : C(K, E)) (k : K) :
    (pointwiseApply A u) k = A k (u k) := rfl

private lemma postcompose_hasFDerivAt {f : E → F} (hf : ContDiff ℝ 1 f) (u : C(K, E)) :
    HasFDerivAt (postcompose f hf.continuous)
      (pointwiseApply (postcompose (fderiv ℝ f) (hf.continuous_fderiv (by simp)) u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let S := closedBall (0 : E) (‖u‖ + 1)
  have huc := (isCompact_closedBall (0 : E) (‖u‖ + 1)).uniformContinuousOn_of_continuous
    (hf.continuous_fderiv (by simp)).continuousOn
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : C(K, E)) (lt_min hδ zero_lt_one)] with h hh
  have hh' : ‖h‖ < min δ 1 := by simpa [mem_ball, dist_eq_norm] using hh
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2 fun k ↦ ?_
  let v := u k
  have hv : v ∈ S := by
    rw [mem_closedBall_zero_iff]
    linarith [u.norm_coe_le_norm k]
  have hlocal : ball v (min δ 1) ⊆ S := by
    intro z hz
    rw [mem_ball, dist_eq_norm, lt_min_iff] at hz
    rw [mem_closedBall_zero_iff]
    linarith [norm_le_norm_sub_add z v, u.norm_coe_le_norm k]
  let g : E → F := fun z ↦ f z - fderiv ℝ f v z
  have hg (z : E) : HasFDerivAt g (fderiv ℝ f z - fderiv ℝ f v) z :=
    ((hf.differentiable (by simp) z).hasFDerivAt).sub (ContinuousLinearMap.hasFDerivAt _)
  have hb (z : E) (hz : z ∈ ball v (min δ 1)) :
      ‖fderiv ℝ f z - fderiv ℝ f v‖ ≤ ε := by
    rw [mem_ball, lt_min_iff] at hz
    have hc := hclose z (hlocal (mem_ball.mpr (lt_min hz.1 hz.2))) v hv hz.1
    exact (by simpa only [dist_eq_norm] using hc : ‖fderiv ℝ f z - fderiv ℝ f v‖ < ε).le
  have he : v + h k ∈ ball v (min δ 1) := by
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left] using
      (h.norm_coe_le_norm k).trans_lt hh'
  have hm := (convex_ball v (min δ 1)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hg z).hasFDerivWithinAt) hb
    (mem_ball_self (lt_min hδ zero_lt_one)) he
  simp only [ContinuousMap.sub_apply, pointwiseApply_apply, postcompose, ContinuousMap.comp_apply,
    ContinuousMap.add_apply, ContinuousMap.coe_mk]
  change ‖f (v + h k) - f v - fderiv ℝ f v (h k)‖ ≤ ε * ‖h‖
  have hrew : g (v + h k) - g v = f (v + h k) - f v - fderiv ℝ f v (h k) := by
    dsimp [g]
    rw [map_add]
    abel
  rw [hrew, add_sub_cancel_left] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm k) hε.le)

private lemma postcompose_contDiff_nat {m : ℕ} {f : E → F} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (postcompose (K := K) f hf.continuous) := by
  induction m generalizing F with
  | zero =>
    apply contDiff_zero.mpr
    exact (⟨f, hf.continuous⟩ : C(E, F)).continuous_postcomp
  | succ m ih =>
    have heq : ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 := by simp
    simp only [heq, contDiff_succ_iff_fderiv]
    have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
    refine ⟨fun u ↦ (postcompose_hasFDerivAt hf₁ u).differentiableAt, ?_, ?_⟩
    · simp
    · have hfd : ContDiff ℝ m (fderiv ℝ f) := hf.fderiv_right (by simpa only [← heq] using (le_rfl : ((m + 1 : ℕ) : ℕ∞ω) ≤ (m + 1 : ℕ)))
      convert pointwiseApply.contDiff.comp (ih hfd) using 1
      funext u
      exact (postcompose_hasFDerivAt hf₁ u).fderiv

private lemma postcompose_contDiff {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (postcompose (K := K) f hf.continuous) := by
  apply contDiff_infty.mpr
  intro m
  exact postcompose_contDiff_nat (contDiff_infty.mp hf m)

end

section

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

private lemma smooth_contractingFixedPoint {U : Set A} (hU : IsOpen U) {P : A × B → B}
    (hP : ContDiff ℝ ∞ P)
    (hC : ∀ a ∈ U, ∃ k : ℝ≥0, ContractingWith k (fun b ↦ P (a, b))) :
    ∃ Y : A → B, ContDiffOn ℝ ∞ Y U ∧ ∀ a ∈ U, IsFixedPt (fun b ↦ P (a, b)) (Y a) := by
  classical
  have hex (a : A) (ha : a ∈ U) : ∃ b, IsFixedPt (fun b ↦ P (a, b)) b := by
    obtain ⟨k, hk⟩ := hC a ha
    exact ⟨hk.fixedPoint _, hk.fixedPoint_isFixedPt⟩
  let Y (a : A) : B := if ha : a ∈ U then (hex a ha).choose else 0
  have hy (a : A) (ha : a ∈ U) : IsFixedPt (fun b ↦ P (a, b)) (Y a) := by
    simpa only [Y, dif_pos ha] using (hex a ha).choose_spec
  refine ⟨Y, hU.contDiffOn_iff.mpr ?_, hy⟩
  intro a ha
  let b := Y a
  let S : A × B → B := fun ab ↦ ab.2 - P ab
  have hS : ContDiffAt ℝ ∞ S (a, b) := (contDiff_snd.sub hP).contDiffAt
  have hD : (fderiv ℝ S (a, b) ∘L ContinuousLinearMap.inr ℝ A B).IsInvertible := by
    have he : fderiv ℝ S (a, b) ∘L ContinuousLinearMap.inr ℝ A B =
        1 - fderiv ℝ (fun y ↦ P (a, y)) b := by
      have hslice := (hS.differentiableAt (by simp)).hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)
      have hd := ((hP.differentiable (by simp) (a, b)).hasFDerivAt.comp b
        (hasFDerivAt_prodMk_right a b))
      have hid : HasFDerivAt (fun y : B ↦ y) (1 : B →L[ℝ] B) b := hasFDerivAt_id b
      change HasFDerivAt (fun y : B ↦ y - P (a, y)) _ b at hslice
      rw [← hslice.fderiv]
      exact (hid.sub hd.differentiableAt.hasFDerivAt).fderiv
    rw [he]
    obtain ⟨k, hk⟩ := hC a ha
    have hnorm := norm_fderiv_le_of_lipschitz ℝ (x₀ := b) hk.2
    have hlt : (k : ℝ) < 1 := by exact_mod_cast hk.1
    obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one (hnorm.trans_lt hlt)
    exact ⟨ContinuousLinearEquiv.ofUnit u, hu⟩
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  apply (hS.contDiffAt_implicitFunction hn hD).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds ha, hS.eventually_apply_implicitFunction hn hD] with a' ha' h'
  obtain ⟨k, hk⟩ := hC a' ha'
  apply hk.fixedPoint_unique' (hy a' ha')
  change P (a', hS.implicitFunction hn hD a') = hS.implicitFunction hn hD a'
  have hz : S (a, b) = 0 := sub_eq_zero.mpr (hy a ha).symm
  exact (sub_eq_zero.mp (h'.trans hz)).symm

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def extendCurve (u : C(unitInterval, E)) : ℝ → E :=
  u ∘ projIcc 0 1 zero_le_one

private lemma extendCurve_continuous (u : C(unitInterval, E)) :
    Continuous (extendCurve u) :=
  u.continuous.comp continuous_projIcc

private noncomputable def curvePrimitive : C(unitInterval, E) →L[ℝ] C(unitInterval, E) := by
  let L : C(unitInterval, E) →ₗ[ℝ] C(unitInterval, E) :=
    { toFun := fun u ↦
        ⟨fun s ↦ ∫ r in 0..(s : ℝ), extendCurve u r,
          (intervalIntegral.continuous_primitive
            (fun a b ↦ (extendCurve_continuous u).intervalIntegrable a b) 0).comp
              continuous_subtype_val⟩
      map_add' := fun u v ↦ by
        ext s
        exact intervalIntegral.integral_add
          ((extendCurve_continuous u).intervalIntegrable _ _)
          ((extendCurve_continuous v).intervalIntegrable _ _)
      map_smul' := fun c u ↦ by
        ext s
        exact intervalIntegral.integral_smul c (extendCurve u) }
  exact L.mkContinuous 1 fun u ↦ by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s ↦ ?_
    change ‖∫ r in 0..(s : ℝ), extendCurve u r‖ ≤ ‖u‖
    have hb (r : ℝ) (_ : r ∈ uIoc 0 (s : ℝ)) : ‖extendCurve u r‖ ≤ ‖u‖ :=
      u.norm_coe_le_norm _
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (by
      rw [sub_zero, abs_of_nonneg s.2.1]
      exact mul_le_of_le_one_right (norm_nonneg _) s.2.2)

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def normalizedPicard {V : E → E} (hV : Continuous V)
    (p : ℝ × E) (u : C(unitInterval, E)) : C(unitInterval, E) :=
  ContinuousLinearMap.const ℝ unitInterval p.2 +
    p.1 • curvePrimitive (postcompose V hV u)

private lemma normalizedPicard_apply {V : E → E} (hV : Continuous V)
    (p : ℝ × E) (u : C(unitInterval, E)) (s : unitInterval) :
    normalizedPicard hV p u s = p.2 + p.1 • ∫ r in 0..(s : ℝ), V (extendCurve u r) := rfl

private lemma normalizedPicard_contDiff {V : E → E} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fun z : (ℝ × E) × C(unitInterval, E) ↦ normalizedPicard hV.continuous z.1 z.2) :=
  by
    unfold normalizedPicard
    refine ContDiff.add ?_ ?_
    · let L : E →L[ℝ] C(unitInterval, E) := ContinuousLinearMap.const ℝ unitInterval
      exact L.contDiff.comp contDiff_fst.snd
    · exact contDiff_fst.fst.smul (curvePrimitive.contDiff.comp
        ((postcompose_contDiff hV).comp contDiff_snd))

private lemma normalizedPicard_iterate_bound {V : E → E} {K : ℝ≥0} (hV : LipschitzWith K V)
    (p : ℝ × E) (u v : C(unitInterval, E)) (m : ℕ) (s : unitInterval) :
    dist (((normalizedPicard hV.continuous p)^[m] u) s)
        (((normalizedPicard hV.continuous p)^[m] v) s) ≤
      (‖p.1‖ * (K : ℝ)) ^ m * (s : ℝ) ^ m / m.factorial * dist u v := by
  induction m generalizing s with
  | zero =>
    simpa using ContinuousMap.dist_apply_le_dist (f := u) (g := v) s
  | succ m ih =>
    let f := V ∘ extendCurve ((normalizedPicard hV.continuous p)^[m] u)
    let g := V ∘ extendCurve ((normalizedPicard hV.continuous p)^[m] v)
    have hf : Continuous f := hV.continuous.comp (extendCurve_continuous _)
    have hg : Continuous g := hV.continuous.comp (extendCurve_continuous _)
    let A : ℝ := (K : ℝ) * ((‖p.1‖ * (K : ℝ)) ^ m / m.factorial) * dist u v
    rw [iterate_succ_apply', iterate_succ_apply', normalizedPicard_apply, normalizedPicard_apply,
      dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
    change ‖p.1‖ * ‖(∫ r in 0..(s : ℝ), f r) - ∫ r in 0..(s : ℝ), g r‖ ≤ _
    rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    have hb : ‖∫ r in 0..(s : ℝ), f r - g r‖ ≤ ∫ r in 0..(s : ℝ), A * r ^ m := by
      apply intervalIntegral.norm_integral_le_of_norm_le s.2.1 _ (Continuous.intervalIntegrable (by fun_prop) _ _)
      exact Filter.Eventually.of_forall fun r hr ↦ by
        have hs : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans s.2.2⟩
        rw [← dist_eq_norm]
        refine (hV.dist_le_mul _ _).trans ?_
        simp only [extendCurve, Function.comp_apply, projIcc_of_mem _ hs]
        dsimp [A]
        have B := mul_le_mul_of_nonneg_left (ih ⟨r, hs⟩) K.coe_nonneg
        change _ ≤ (K : ℝ) * ((‖p.1‖ * (K : ℝ)) ^ m * r ^ m / m.factorial * dist u v) at B
        exact B.trans_eq (by simp only [Real.norm_eq_abs]; ring)
    refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m),
      sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ (‖p.1‖ * (K : ℝ))]
    dsimp [A]
    field_simp

private lemma normalizedPicard_iterate_contracts {V : E → E} {K : ℝ≥0}
    (hV : LipschitzWith K V) {T : ℝ} (hT : 0 ≤ T) :
    ∃ m : ℕ, ∃ k : ℝ≥0, ∀ p : ℝ × E, ‖p.1‖ ≤ T →
      ContractingWith k (normalizedPicard hV.continuous p)^[m] := by
  obtain ⟨m, hm⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop (T * (K : ℝ))).eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  let k : ℝ≥0 := ⟨(T * (K : ℝ)) ^ m / m.factorial, by positivity⟩
  refine ⟨m, k, fun p hp ↦ ⟨hm, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩⟩
  rw [ContinuousMap.dist_le]
  · intro s
    refine (normalizedPicard_iterate_bound hV p u v m s).trans ?_
    change _ ≤ (T * (K : ℝ)) ^ m / m.factorial * dist u v
    have hs : (s : ℝ) ^ m ≤ 1 := by
      simpa using (pow_le_pow_left₀ s.2.1 s.2.2 m)
    calc
      _ ≤ (T * (K : ℝ)) ^ m * 1 / m.factorial * dist u v := by gcongr; exact pow_nonneg s.2.1 _
      _ = _ := by rw [mul_one]
  · positivity

private lemma normalizedPicard_iterate_contDiff {V : E → E} (hV : ContDiff ℝ ∞ V) (m : ℕ) :
    ContDiff ℝ ∞ (fun z : (ℝ × E) × C(unitInterval, E) ↦
      ((normalizedPicard hV.continuous z.1)^[m]) z.2) := by
  induction m with
  | zero => exact contDiff_snd
  | succ m ih =>
    simpa only [iterate_succ_apply', Function.comp_def] using
      (normalizedPicard_contDiff hV).comp (contDiff_fst.prodMk ih)

private lemma smooth_normalized_solution {V : E → E} (hV : ContDiff ℝ ∞ V)
    {K : ℝ≥0} (hK : LipschitzWith K V) :
    ∃ Y : ℝ × E → C(unitInterval, E), ContDiff ℝ ∞ Y ∧
      ∀ p, IsFixedPt (normalizedPicard hV.continuous p) (Y p) := by
  classical
  have hex (p : ℝ × E) : ∃! u, IsFixedPt (normalizedPicard hV.continuous p) u := by
    obtain ⟨m, k, hc⟩ := normalizedPicard_iterate_contracts hK (norm_nonneg p.1)
    have h := hc p le_rfl
    refine ⟨h.fixedPoint _, h.isFixedPt_fixedPoint_iterate, fun v hv ↦ ?_⟩
    exact h.fixedPoint_unique (hv.iterate m)
  choose Y hY huniq using hex
  refine ⟨Y, contDiff_iff_contDiffAt.mpr fun p ↦ ?_, hY⟩
  let T := ‖p.1‖ + 1
  let U : Set (ℝ × E) := {q | ‖q.1‖ < T}
  have hU : IsOpen U := isOpen_lt continuous_fst.norm continuous_const
  have hpU : p ∈ U := by exact lt_add_one ‖p.1‖
  obtain ⟨m, k, hc⟩ := normalizedPicard_iterate_contracts hK (show 0 ≤ T from add_nonneg (norm_nonneg _) zero_le_one)
  obtain ⟨Z, hZ, hfix⟩ := smooth_contractingFixedPoint hU (normalizedPicard_iterate_contDiff hV m)
    (fun q hq ↦ ⟨k, hc q (le_of_lt hq)⟩)
  apply ((hU.contDiffOn_iff.mp hZ) hpU).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hpU] with q hq
  exact (hc q (le_of_lt hq)).fixedPoint_unique' ((hY q).iterate m) (hfix q hq)

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma smooth_euclidean_flow {V : E → E} (hV : ContDiff ℝ ∞ V)
    {K : ℝ≥0} (hK : LipschitzWith K V) :
    ∃ F : ℝ × E → E, ContDiff ℝ ∞ F ∧ (∀ x, F (0, x) = x) ∧
      (∀ t x, HasDerivAt (fun s ↦ F (s, x)) (V (F (t, x))) t) ∧
      ∀ s t x, F (s + t, x) = F (s, F (t, x)) := by
  obtain ⟨Y, hY, hfix⟩ := smooth_normalized_solution hV hK
  let F (tx : ℝ × E) := Y tx 1
  have hF : ContDiff ℝ ∞ F := by
    let L : C(unitInterval, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ (1 : unitInterval)
    exact L.contDiff.comp hY
  have heq (a : ℝ) (x : E) (s : unitInterval) :
      Y (a, x) s = x + a • ∫ r in 0..(s : ℝ), V (extendCurve (Y (a, x)) r) :=
    congrArg (fun u : C(unitInterval, E) ↦ u s) (hfix (a, x)).eq.symm
  have hzero (x : E) : F (0, x) = x := by
    simpa [F] using heq 0 x 1
  have hscale (a : ℝ) (x : E) (s : unitInterval) : F (a * s, x) = Y (a, x) s := by
    let g (t : unitInterval) : unitInterval :=
      ⟨(s : ℝ) * t, mul_nonneg s.2.1 t.2.1,
        (mul_le_mul_of_nonneg_left t.2.2 s.2.1).trans (by simpa using s.2.2)⟩
    have hg : Continuous g := (continuous_const.mul continuous_subtype_val).subtype_mk _
    let w : C(unitInterval, E) := (Y (a, x)).comp ⟨g, hg⟩
    have hw : IsFixedPt (normalizedPicard hV.continuous (a * (s : ℝ), x)) w := by
      ext t
      rw [normalizedPicard_apply]
      change x + (a * (s : ℝ)) • (∫ r in 0..(t : ℝ), V (extendCurve w r)) =
        Y (a, x) (g t)
      rw [heq a x (g t), mul_smul]
      congr 2
      change (s : ℝ) • (∫ r in 0..(t : ℝ), V (extendCurve w r)) =
        ∫ r in 0..(s : ℝ) * t, V (extendCurve (Y (a, x)) r)
      have hi := intervalIntegral.smul_integral_comp_mul_left
        (f := fun r ↦ V (extendCurve (Y (a, x)) r)) (a := 0) (b := (t : ℝ)) (s : ℝ)
      rw [mul_zero] at hi
      rw [← hi]
      congr 1
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le t.2.1] at hr
      have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans t.2.2⟩
      have hsr : (s : ℝ) * r ∈ Icc (0 : ℝ) 1 := (g ⟨r, hr'⟩).2
      simp only [Function.comp_apply, extendCurve, projIcc_of_mem _ hr', projIcc_of_mem _ hsr,
        w, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rfl
    obtain ⟨m, k, hc⟩ := normalizedPicard_iterate_contracts hK (norm_nonneg (a * (s : ℝ)))
    have h := (hc (a * (s : ℝ), x) le_rfl).fixedPoint_unique'
      ((hfix (a * (s : ℝ), x)).iterate m) (hw.iterate m)
    change Y (a * (s : ℝ), x) 1 = _
    rw [h]
    have hg1 : g 1 = s := Subtype.ext (mul_one _)
    exact congrArg (Y (a, x)) hg1
  have hscaled (a : ℝ) (x : E) (s : unitInterval) :
      HasDerivWithinAt (fun r : ℝ ↦ F (a * r, x)) (a • V (F (a * s, x))) (Icc 0 1) s := by
    let v := V ∘ extendCurve (Y (a, x))
    have hv : Continuous v := hV.continuous.comp (extendCurve_continuous _)
    have hd := intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 s)
      (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt
    have hh := (hd.const_smul a).const_add x
    have hs : v s = V (F (a * s, x)) := by
      rw [hscale]
      simp only [v, extendCurve, Function.comp_apply, projIcc_val]
    rw [hs] at hh
    apply hh.hasDerivWithinAt.congr
    · intro r hr
      exact (hscale a x ⟨r, hr⟩).trans (heq a x ⟨r, hr⟩)
    · exact (hscale a x s).trans (heq a x s)
  have hder (t : ℝ) (x : E) : HasDerivAt (fun s ↦ F (s, x)) (V (F (t, x))) t := by
    by_cases ht : t = 0
    · subst t
      have h := hscaled 1 x (0 : unitInterval)
      change HasDerivWithinAt (fun r : ℝ ↦ F (1 * r, x)) (1 • V (F (1 * 0, x)))
        (Icc 0 1) 0 at h
      simp only [one_smul, one_mul] at h
      have hslice : ContDiff ℝ ∞ (fun r : ℝ ↦ F (r, x)) :=
        hF.comp (contDiff_id.prodMk (contDiff_const (c := x)))
      have hd : DifferentiableAt ℝ (fun s ↦ F (s, x)) 0 :=
        hslice.differentiable (by simp) 0
      have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
        (uniqueDiffOn_Icc zero_lt_one) _ ⟨le_rfl, zero_le_one⟩
      rw [← h.derivWithin hu, hd.derivWithin hu]
      exact hd.hasDerivAt
    · let a := 2 * t
      let s : unitInterval := ⟨1 / 2, by norm_num⟩
      have ha : a ≠ 0 := mul_ne_zero (by norm_num) ht
      have hs : t / a = (s : ℝ) := by dsimp [a, s]; field_simp
      have ht' : a * (s : ℝ) = t := by rw [← hs]; field_simp
      have hd := (hscaled a x s).hasDerivAt
        (Icc_mem_nhds (show 0 < (s : ℝ) by norm_num [s]) (show (s : ℝ) < 1 by norm_num [s]))
      rw [ht'] at hd
      have hh := (hs.symm ▸ hd).scomp t ((hasDerivAt_id t).div_const a)
      have he : (1 / a : ℝ) • a • V (F (t, x)) = V (F (t, x)) := by
        rw [smul_smul, one_div, inv_mul_cancel₀ ha, one_smul]
      rw [he] at hh
      convert hh using 1
      funext r
      change F (r, x) = F (a * (r / a), x)
      congr 1
      field_simp
  refine ⟨F, hF, hzero, hder, fun s t x ↦ ?_⟩
  have he : (fun r : ℝ ↦ F (r + t, x)) = fun r ↦ F (r, F (t, x)) := by
    apply ODE_solution_unique_univ (v := fun _ z ↦ V z) (s := fun _ ↦ univ)
      (t₀ := 0) (fun _ ↦ hK.lipschitzOnWith)
    · intro r
      refine ⟨?_, mem_univ _⟩
      simpa only [one_smul, Function.comp_def, id_eq] using (hder (r + t) x).scomp r ((hasDerivAt_id r).add_const t)
    · exact fun r ↦ ⟨hder r _, mem_univ _⟩
    · simp [hzero]
  exact congrFun he s

end

end OMA.EuclidFlow
end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff

namespace H3

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]

variable (E) in
structure Emb (e : M → N) : Prop where
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,N) ∞ e
  emb : IsClosedEmbedding e
  inj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,N) e x)

theorem exists_emb [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M] :
    ∃ (n : ℕ) (e : M → EuclideanSpace ℝ (Fin n)), Emb E e := by
  obtain ⟨n, e, h1, h2, h3⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ,E)) (M := M)
  exact ⟨n, e, h1, h2, h3⟩

variable [IsManifold 𝓘(ℝ,E) ∞ M] {e : M → N} {φ ψ : E → M} {y : E}

theorem Emb.sm (he : Emb E e) (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ψ) : ContDiff ℝ ∞ (e ∘ ψ) :=
  contMDiff_iff_contDiff.mp (he.smooth.comp h)

theorem Emb.injD (he : Emb E e) (h : Reg ψ y) :
    Function.Injective (fderiv ℝ (e ∘ ψ) y) := by
  have hd : fderiv ℝ (e ∘ ψ) y =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,N) e (ψ y)).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) ψ y) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp y ((he.smooth _).mdifferentiableAt (by simp))
      ((h.smooth _).mdifferentiableAt (by simp))
  rw [hd]
  exact (he.inj _).comp h.invertible.injective

/-- chart coordinates extended to the ambient space -/
theorem Emb.left [FiniteDimensional ℝ N] (he : Emb E e) (h : Reg ψ y) :
    ∃ κ : N → E, κ (e (ψ y)) = y ∧
      ∀ᶠ p in 𝓝 (e (ψ y)), ContDiffAt ℝ ∞ κ p ∧ Reg ψ (κ p) ∧
        (∀ᶠ u in 𝓝 (κ p), κ (e (ψ u)) = u) ∧ ∀ x, e x = p → ψ (κ p) = x := by
  let g := e ∘ ψ
  have hg : ContDiff ℝ ∞ g := he.sm h.smooth
  obtain ⟨L₀, hL₀⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ g y).toLinearMap
    (LinearMap.ker_eq_bot.mpr (he.injD h))
  let L : N →L[ℝ] E := LinearMap.toContinuousLinearMap L₀
  have hL : L.comp (fderiv ℝ g y) = ContinuousLinearMap.id ℝ E := by
    ext v; exact LinearMap.congr_fun hL₀ v
  have hf : fderiv ℝ (L ∘ g) y = ContinuousLinearMap.id ℝ E := by
    rw [fderiv_comp _ L.differentiableAt (hg.differentiable (by simp) y), L.fderiv]; exact hL
  obtain ⟨k, hk, hk'⟩ := inv_local (f := L ∘ g) (x := y)
    (Eventually.of_forall fun _ ↦ (L.contDiff.comp hg).contDiffAt)
    (by rw [hf]; exact ⟨.refl ℝ E, rfl⟩)
  let κ : N → E := k ∘ L
  have k0 : κ (e (ψ y)) = y := hk.self_of_nhds
  have kc : ContinuousAt κ (e (ψ y)) :=
    (show ContinuousAt k (L (e (ψ y))) from hk'.self_of_nhds.1.continuousAt).comp
      L.continuous.continuousAt
  have kt : Tendsto κ (𝓝 (e (ψ y))) (𝓝 y) := by simpa only [ContinuousAt, k0] using kc
  obtain ⟨θ, h1, h2⟩ := h.inv
  have hx : ∀ᶠ x in 𝓝 (ψ y), ψ (κ (e x)) = x := by
    have ht : Tendsto θ (𝓝 (ψ y)) (𝓝 y) := by
      have := h2.self_of_nhds.1.continuousAt
      rwa [ContinuousAt, h1.self_of_nhds] at this
    filter_upwards [h2, ht.eventually hk] with x a b
    have hb : κ (e x) = θ x := by
      conv_lhs => rw [← a.2]
      exact b
    rw [hb, a.2]
  rw [he.emb.isInducing.nhds_eq_comap, eventually_comap] at hx
  refine ⟨κ, k0, ?_⟩
  have hk1 : ∀ᶠ p in 𝓝 (e (ψ y)), ContDiffAt ℝ ∞ k (L p) :=
    L.continuous.continuousAt.eventually (hk'.mono fun _ h ↦ h.1)
  filter_upwards [hk1, kt.eventually h.ev, kt.eventually hk.eventually_nhds, hx] with p a b c d
  exact ⟨a.comp p L.contDiff.contDiffAt, b, c, fun x hx ↦ hx ▸ d x hx⟩

abbrev FF (E N : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup N] [NormedSpace ℝ N] := (ℝ × N) × (E →L[ℝ] N)

def Lam (e : M → N) (ψ : E → M) (z : Z E) : FF E N :=
  ((z.1.1, e (ψ z.1.2)), (fderiv ℝ (e ∘ ψ) z.1.2).comp z.2)

def Rho (κ : N → E) (ζ : FF E N) : Z E :=
  ((ζ.1.1, κ ζ.1.2), (fderiv ℝ κ ζ.1.2).comp ζ.2)

theorem Emb.lam_sm (he : Emb E e) (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ψ) :
    ContDiff ℝ ∞ (Lam e ψ) :=
  ((contDiff_fst.fst).prodMk ((he.sm h).comp contDiff_fst.snd)).prodMk
    ((((he.sm h).fderiv_right (by simp)).comp contDiff_fst.snd).clm_comp contDiff_snd)

theorem rho_sm {κ : N → E} {ζ : FF E N} (h : ContDiffAt ℝ ∞ κ ζ.1.2) :
    ContDiffAt ℝ ∞ (Rho κ) ζ :=
  ((contDiffAt_fst.fst).prodMk (h.comp ζ contDiffAt_fst.snd)).prodMk
    (((h.fderiv_right (by simp)).comp ζ contDiffAt_fst.snd).clm_comp contDiffAt_snd)

theorem Emb.rho_lam (he : Emb E e) (hψ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ψ) {κ : N → E} {z : Z E}
    (hk : ∀ᶠ u in 𝓝 z.1.2, κ (e (ψ u)) = u) (hs : ContDiffAt ℝ ∞ κ (e (ψ z.1.2))) :
    Rho κ (Lam e ψ z) = z := by
  have hd : (fderiv ℝ κ (e (ψ z.1.2))).comp (fderiv ℝ (e ∘ ψ) z.1.2) =
      ContinuousLinearMap.id ℝ E := by
    have h1 := fderiv_comp (g := κ) (f := e ∘ ψ) z.1.2 (hs.differentiableAt (by simp))
      ((he.sm hψ).differentiable (by simp) z.1.2)
    rw [show (e ∘ ψ) z.1.2 = e (ψ z.1.2) from rfl] at h1
    rw [← h1]
    have h2 : κ ∘ (e ∘ ψ) =ᶠ[𝓝 z.1.2] id := hk
    rw [h2.fderiv_eq, fderiv_id]
  obtain ⟨⟨t, u⟩, W⟩ := z
  refine Prod.ext (Prod.ext rfl hk.self_of_nhds) ?_
  change (fderiv ℝ κ (e (ψ u))).comp ((fderiv ℝ (e ∘ ψ) u).comp W) = W
  rw [← ContinuousLinearMap.comp_assoc, hd, ContinuousLinearMap.id_comp]

theorem Emb.lam_trans (he : Emb E e) (hψ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ψ) {f : E → E} {z : Z E}
    (ht : Transition φ ψ f z.1.2) :
    ∀ᶠ w in 𝓝 z, Lam e φ w = Lam e ψ (liftMap f w) := by
  have hc : ContinuousAt (fun w : Z E ↦ w.1.2) z := continuousAt_fst.snd
  filter_upwards [hc.eventually (Eventually.eventually_nhds ht)] with w hw
  have h1 : e ∘ φ =ᶠ[𝓝 w.1.2] (e ∘ ψ) ∘ f := hw.mono fun u hu ↦ congrArg e hu.2
  have h2 := hw.self_of_nhds
  refine Prod.ext (Prod.ext rfl (congrArg e h2.2)) ?_
  change (fderiv ℝ (e ∘ φ) w.1.2).comp w.2 =
    (fderiv ℝ (e ∘ ψ) (f w.1.2)).comp ((fderiv ℝ f w.1.2).comp w.2)
  rw [h1.fderiv_eq, fderiv_comp _ ((he.sm hψ).differentiable (by simp) _)
    (h2.1.differentiableAt (by simp)), ContinuousLinearMap.comp_assoc]

/-- all frames over the image, seen through one chart -/
theorem Emb.local [FiniteDimensional ℝ N] (he : Emb E e) (h : Reg ψ y) (G : ℝ → Met E M) :
    ∃ κ : N → E, κ (e (ψ y)) = y ∧
      ∀ᶠ p in 𝓝 (e (ψ y)), ContDiffAt ℝ ∞ κ p ∧ Reg ψ (κ p) ∧
        (∀ᶠ u in 𝓝 (κ p), κ (e (ψ u)) = u) ∧ (∀ x, e x = p → ψ (κ p) = x) ∧
        ∀ (φ : E → M) (z : Z E), Reg φ z.1.2 → e (φ z.1.2) = p →
          Lam e ψ (Rho κ (Lam e φ z)) = Lam e φ z ∧
          (ON (flowB G φ z.1) z.2 →
            ON (flowB G ψ (Rho κ (Lam e φ z)).1) (Rho κ (Lam e φ z)).2) ∧
          ∃ f, Transition φ ψ f z.1.2 ∧ liftMap f z = Rho κ (Lam e φ z) := by
  obtain ⟨κ, h0, hk⟩ := he.left h
  refine ⟨κ, h0, ?_⟩
  filter_upwards [hk] with p hp
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, fun φ z hr hz ↦ ?_⟩
  obtain ⟨f, hf, ht, _⟩ := hr.transition hp.2.1 (hp.2.2.2 _ hz).symm
  have e1 := (he.lam_trans h.smooth (φ := φ) (f := f) (z := z) ht).self_of_nhds
  have e2 : liftMap f z = Rho κ (Lam e φ z) := by
    rw [e1]
    refine (he.rho_lam h.smooth (z := liftMap f z) ?_ ?_).symm
    · change ∀ᶠ u in 𝓝 (f z.1.2), _
      rw [hf]; exact hp.2.2.1
    · change ContDiffAt ℝ ∞ κ (e (ψ (f z.1.2)))
      rw [hf, hp.2.2.2 _ hz, hz]; exact hp.1
  refine ⟨by rw [← e2, ← e1], fun ho ↦ ?_, f, ht, e2⟩
  rw [← e2]
  have hpull := (Transition.pull (G := G) ht h.smooth).self_of_nhds
  exact fun u v ↦ (hpull z.1.1 (z.2 u) (z.2 v)).trans (ho u v)

end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff

namespace H3

open ShiEstimate.Fields

section Clm

variable {X V F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem cdClm {f : X → V →L[ℝ] F} {x : X} (h : ∀ v, ContDiffAt ℝ ∞ (fun y ↦ f y v) x) :
    ContDiffAt ℝ ∞ f x := by
  let d := Module.finrank ℝ V
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr fun i ↦ h _)

end Clm

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  {e : M → N} {φ ψ : E → M} {y : E} {G : ℝ → Met E M} {a b c d : ℝ} {J : Set ℝ}

/-- time and horizontal directions together -/
def TX (D : Fields E) (z : Z E) : (ℝ × E) →L[ℝ] Z E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ q.1 • D.T z + D.X q.2 z
      map_add' := fun p q ↦ by
        simp only [Fields.X, Fields.T, Prod.fst_add, Prod.snd_add, map_add, add_smul,
          ContinuousLinearMap.add_comp, neg_add]
        ext <;> simp <;> abel
      map_smul' := fun s q ↦ by
        simp only [Fields.X, Fields.T, Prod.smul_fst, Prod.smul_snd, map_smul,
          ContinuousLinearMap.smul_comp, RingHom.id_apply]
        ext <;> simp [mul_smul] }

theorem TX_apply (D : Fields E) (z : Z E) (q : ℝ × E) :
    TX D z q = q.1 • D.T z + D.X q.2 z := rfl

theorem TX_sm {D : Fields E} {z : Z E} (g : D.Good z) : ContDiffAt ℝ ∞ (TX D) z :=
  cdClm fun q ↦ by
    have h1 : ContDiffAt ℝ ∞ (fun y ↦ q.1 • D.T y) z := (contDiffAt_const (c := q.1)).smul g.t
    exact h1.add (g.x q.2)

def KK (G : ℝ → Met E M) (e : M → N) (J : Set ℝ) : Set (FF E N) :=
  {ζ | ∃ (φ : E → M) (z : Z E), z.1.1 ∈ J ∧ Reg φ z.1.2 ∧ ON (flowB G φ z.1) z.2 ∧
    Lam e φ z = ζ}

theorem gram_on {B : Family E} {z : Z E} : gram B z = innerSL ℝ ↔ ON (B z.1) z.2 :=
  ⟨fun h u v ↦ congrArg (fun B : Bil E ↦ B u v) h,
    fun h ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext (h u)⟩

theorem kk_closed [CompactSpace M] (he : Emb E e) (h : Ricci G a b) (hJ : IsClosed J)
    (hi : J ⊆ Ioo a b) : IsClosed (KK G e J) := by
  letI : NormedAddCommGroup (Bil E) := inferInstance
  letI : NormedSpace ℝ (Bil E) := inferInstance
  refine isClosed_of_closure_subset fun ζ hζ ↦ ?_
  have hf := mem_closure_iff_frequently.mp hζ
  have c1 : Tendsto (fun ζ : FF E N ↦ ζ.1.1) (𝓝 ζ) (𝓝 ζ.1.1) := continuousAt_fst.fst
  have c2 : Tendsto (fun ζ : FF E N ↦ ζ.1.2) (𝓝 ζ) (𝓝 ζ.1.2) := continuousAt_fst.snd
  have ht : ζ.1.1 ∈ J := by
    rw [← hJ.closure_eq, mem_closure_iff_frequently]
    refine c1.frequently (hf.mono ?_)
    rintro _ ⟨φ, z, hz, _, _, rfl⟩
    exact hz
  have hr : ζ.1.2 ∈ range e := by
    rw [← he.emb.isClosed_range.closure_eq, mem_closure_iff_frequently]
    refine c2.frequently (hf.mono ?_)
    rintro _ ⟨φ, z, _, _, _, rfl⟩
    exact mem_range_self _
  obtain ⟨x₀, hx₀⟩ := hr
  obtain ⟨ψ, y, rfl, hψ⟩ := exists_reg (E := E) x₀
  obtain ⟨κ, h0, hl⟩ := he.local hψ G
  rw [hx₀] at h0 hl
  have hκ := hl.self_of_nhds.1
  have hR : ContinuousAt (Rho κ) ζ := (rho_sm (ζ := ζ) hκ).continuousAt
  have hw : (Rho κ ζ).1 ∈ region a b ψ := ⟨hi ht, by change Reg ψ (κ ζ.1.2); rw [h0]; exact hψ⟩
  have hq : ∃ᶠ ζ' in 𝓝 ζ, Lam e ψ (Rho κ ζ') = ζ' ∧
      gram (flowB G ψ) (Rho κ ζ') = innerSL ℝ := by
    refine (hf.and_eventually (c2.eventually hl)).mono ?_
    rintro _ ⟨⟨φ, z, _, hr, ho, rfl⟩, hp⟩
    obtain ⟨p1, p2, _⟩ := hp.2.2.2.2 φ z hr rfl
    exact ⟨p1, gram_on.mpr (p2 ho)⟩
  have e1 : Lam e ψ (Rho κ ζ) = ζ :=
    tendsto_nhds_unique_of_frequently_eq
      ((he.lam_sm hψ.smooth).continuous.continuousAt.comp hR) tendsto_id (hq.mono fun _ h ↦ h.1)
  have e2 : gram (flowB G ψ) (Rho κ ζ) = innerSL ℝ :=
    tendsto_nhds_unique_of_frequently_eq
      ((h.valid hw).g.continuousAt.comp hR) tendsto_const_nhds (hq.mono fun _ h ↦ h.2)
  exact ⟨ψ, Rho κ ζ, ht, hw.2, gram_on.mp e2, e1⟩

theorem kk_compact [CompactSpace M] (he : Emb E e) (h : Ricci G a b) (hJ : IsCompact J)
    (hi : J ⊆ Ioo a b) : IsCompact (KK G e J) := by
  letI : NormedAddCommGroup (Bil E) := inferInstance
  letI : NormedSpace ℝ (Bil E) := inferInstance
  have key : ∃ Q : Set (FF E N), IsCompact Q ∧ ∀ ζ ∈ KK G e J, ∀ x, e x = ζ.1.2 →
      (ζ.1.1, x) ∈ J ×ˢ (univ : Set M) → ζ ∈ Q := by
    refine (hJ.prod isCompact_univ).induction_on
      (p := fun S ↦ ∃ Q : Set (FF E N), IsCompact Q ∧ ∀ ζ ∈ KK G e J, ∀ x, e x = ζ.1.2 →
        (ζ.1.1, x) ∈ S → ζ ∈ Q) ?_ ?_ ?_ ?_
    · exact ⟨∅, isCompact_empty, fun _ _ _ _ h ↦ h.elim⟩
    · rintro s t hst ⟨Q, h1, h2⟩
      exact ⟨Q, h1, fun ζ a x b c ↦ h2 ζ a x b (hst c)⟩
    · rintro s t ⟨Q, h1, h2⟩ ⟨Q', h1', h2'⟩
      exact ⟨Q ∪ Q', h1.union h1', fun ζ a x b c ↦
        c.elim (fun c ↦ Or.inl (h2 ζ a x b c)) (fun c ↦ Or.inr (h2' ζ a x b c))⟩
    · rintro ⟨s, x₀⟩ ⟨hs, _⟩
      obtain ⟨ψ, rfl, hn⟩ := exists_normal (G s) x₀
      obtain ⟨κ, hκ, hl⟩ := he.local hn.reg G
      have hg : (s, (0 : E)) ∈ region a b ψ := ⟨hi hs, hn.reg⟩
      have h0 : flowB G ψ (s, 0) = unitBil E := hn.normal.val
      have hn' : ∀ᶠ y in 𝓝 (s, (0 : E)), ‖flowB G ψ y - unitBil E‖ < 1/2 := by
        apply ((h.valid hg).smooth.continuousAt.sub continuousAt_const).norm.eventually
          (gt_mem_nhds _)
        simp [h0]
      obtain ⟨K, ⟨hk, hck⟩, hsub⟩ := (compact_basis_nhds (s,(0 : E))).mem_iff.mp
        ((eventually_mem_set.mpr (region_near hg)).and hn')
      have hec : ContinuousAt (fun w : ℝ × M ↦ e w.2) (s, ψ 0) :=
        ContinuousAt.comp (g := e) (f := fun w : ℝ × M ↦ w.2)
          he.smooth.continuous.continuousAt continuousAt_snd
      have hκc : Tendsto (fun w : ℝ × M ↦ (w.1, κ (e w.2))) (𝓝 (s, ψ 0)) (𝓝 (s, (0 : E))) := by
        have h1 : ContinuousAt (fun w : ℝ × M ↦ κ (e w.2)) (s, ψ 0) :=
          ContinuousAt.comp (g := κ) (f := fun w : ℝ × M ↦ e w.2)
            (show ContinuousAt κ (e (ψ 0)) from hl.self_of_nhds.1.continuousAt) hec
        rw [ContinuousAt, hκ] at h1
        exact continuousAt_fst.prodMk_nhds h1
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (Eventually.and (hκc hk) (hec.eventually hl)),
        Lam e ψ '' (K ×ˢ Metric.closedBall (0 : Lin E) 2),
        (hck.prod (isCompact_closedBall _ _)).image (he.lam_sm hn.1).continuous, ?_⟩
      rintro _ ⟨φ, z, _, hr, ho, rfl⟩ x hx ⟨hxK, hxl⟩
      obtain ⟨p1, p2, _⟩ := hxl.2.2.2.2 φ z hr hx.symm
      refine ⟨Rho κ (Lam e φ z), ⟨?_, ?_⟩, p1⟩
      · change (z.1.1, κ (e (φ z.1.2))) ∈ K
        rw [show e (φ z.1.2) = e x from hx.symm]; exact hxK
      · rw [Metric.mem_closedBall, dist_zero_right]
        refine (p2 ho).small (hsub ?_).2
        change (z.1.1, κ (e (φ z.1.2))) ∈ K
        rw [show e (φ z.1.2) = e x from hx.symm]; exact hxK
  obtain ⟨Q, h1, h2⟩ := key
  refine h1.of_isClosed_subset (kk_closed he h hJ.isClosed hi) ?_
  rintro ζ hζ
  obtain ⟨φ, z, hz, hr, ho, rfl⟩ := hζ
  exact h2 _ ⟨φ, z, hz, hr, ho, rfl⟩ (φ z.1.2) rfl ⟨hz, mem_univ _⟩

theorem frame_orbit (h : Ricci G a b) {z : Z E}
    (hz : z ∈ frameSet (flowB G ψ) (region a b ψ)) (q : ℝ × E) :
    ∃ γ : ℝ → Z E, γ 0 = z ∧ ∀ᶠ t in 𝓝 0, HasDerivAt γ (TX (fld (flowB G ψ)) (γ t) q) t ∧
      γ t ∈ frameSet (flowB G ψ) (region a b ψ) ∧ (γ t).1.1 = z.1.1 + q.1 * t := by
  letI : NormedAddCommGroup (Bil E) := inferInstance
  letI : NormedSpace ℝ (Bil E) := inferInstance
  have hgood : ∀ᶠ w in 𝓝 z, (fld (flowB G ψ)).Good w := (h.patch ψ 0).near z hz
  obtain ⟨γ, he, hd⟩ := localOrbit (Y := fun w ↦ TX (fld (flowB G ψ)) w q)
    (hgood.mono fun w hw ↦ (TX_sm hw).clm_apply contDiffAt_const)
  have ht' : Tendsto γ (𝓝 0) (𝓝 z) := he ▸ hd.self_of_nhds.2.continuousAt
  have hgc : ∀ᶠ t in 𝓝 0, gram (flowB G ψ) (γ t) = gram (flowB G ψ) (γ 0) := by
    apply ev_const (f := gram (flowB G ψ) ∘ γ)
    filter_upwards [ht'.eventually (h.near hz.1), hd] with t ha hc
    have h1 := (df ha.g).hasFDerivAt.comp_hasDerivAt t hc.2
    rw [TX_apply, map_add, map_smul, ha.dgt, ha.dgx, smul_zero, add_zero] at h1
    exact h1
  have htime : ∀ᶠ t in 𝓝 0, (γ t).1.1 - q.1 * t = (γ 0).1.1 - q.1 * 0 := by
    apply ev_const (f := fun t ↦ (γ t).1.1 - q.1 * t)
    filter_upwards [hd] with t ht'
    have d₁ : HasDerivAt (fun s ↦ (γ s).1) (TX (fld (flowB G ψ)) (γ t) q).1 t :=
      (ContinuousLinearMap.fst ℝ (ℝ × E) (Lin E)).hasFDerivAt.comp_hasDerivAt _ ht'.2
    have d₂ : HasDerivAt (fun s ↦ (γ s).1.1) (TX (fld (flowB G ψ)) (γ t) q).1.1 t :=
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt _ d₁
    have e1 : (TX (fld (flowB G ψ)) (γ t) q).1.1 = q.1 := by
      simp [TX_apply, Fields.T, Fields.X]
    rw [e1] at d₂
    simpa only [mul_one, sub_self] using! d₂.sub ((hasDerivAt_id' t).const_mul q.1)
  refine ⟨γ, he, ?_⟩
  filter_upwards [ht'.eventually (region_ev hz.1), hd, hgc, htime] with t ha hb hc hd'
  rw [he] at hc hd'
  refine ⟨hb.2, ⟨ha, fun u v ↦ ?_⟩, by linarith⟩
  exact (congrArg (fun B : Bil E ↦ B u v) hc).trans (hz.2 u v)

end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff

namespace H3

open ShiEstimate.Fields

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  {e : M → N} {φ ψ : E → M} {y : E} {G : ℝ → Met E M} {a b c d : ℝ} {J : Set ℝ}

def Field (G : ℝ → Met E M) (e : M → N) (J : Set ℝ)
    (F : FF E N → ((ℝ × E) →L[ℝ] FF E N)) : Prop :=
  ∀ (φ : E → M) (z : Z E), z.1.1 ∈ J → Reg φ z.1.2 → ON (flowB G φ z.1) z.2 →
    F (Lam e φ z) = (fderiv ℝ (Lam e φ) z).comp (TX (fld (flowB G φ)) z)

theorem field_ex [CompactSpace M] (he : Emb E e) (h : Ricci G a b) (hJ : IsClosed J)
    (hi : J ⊆ Ioo a b) : ∃ F : FF E N → ((ℝ × E) →L[ℝ] FF E N), ContDiff ℝ ∞ F ∧
      Field G e J F := by
  let t : FF E N → Set ((ℝ × E) →L[ℝ] FF E N) := fun ζ ↦
    {A | ∀ (φ : E → M) (z : Z E), z.1.1 ∈ J → Reg φ z.1.2 → ON (flowB G φ z.1) z.2 →
      Lam e φ z = ζ → A = (fderiv ℝ (Lam e φ) z).comp (TX (fld (flowB G φ)) z)}
  have ht : ∀ ζ, Convex ℝ (t ζ) := by
    intro ζ A hA B hB α β _ _ hab φ z h1 h2 h3 h4
    rw [hA φ z h1 h2 h3 h4, hB φ z h1 h2 h3 h4]
    exact Convex.combo_self hab _
  have hloc : ∀ ζ : FF E N, ∃ U ∈ 𝓝 ζ, ∃ g : FF E N → ((ℝ × E) →L[ℝ] FF E N),
      ContMDiffOn 𝓘(ℝ, FF E N) 𝓘(ℝ, (ℝ × E) →L[ℝ] FF E N) ∞ g U ∧ ∀ ζ' ∈ U, g ζ' ∈ t ζ' := by
    intro ζ
    by_cases hζ : ζ ∈ KK G e J
    · obtain ⟨ψ, z₀, hz, hr, ho, rfl⟩ := hζ
      obtain ⟨κ, hκ, hl⟩ := he.local hr G
      have hR0 : Rho κ (Lam e ψ z₀) = z₀ :=
        he.rho_lam hr.smooth (by have := hl.self_of_nhds.2.2.1; rwa [hκ] at this)
          hl.self_of_nhds.1
      have hR : Tendsto (Rho κ) (𝓝 (Lam e ψ z₀)) (𝓝 z₀) := by
        have h1 : ContinuousAt (Rho κ) (Lam e ψ z₀) :=
          (rho_sm (ζ := Lam e ψ z₀) hl.self_of_nhds.1).continuousAt
        rwa [ContinuousAt, hR0] at h1
      have hgood : ∀ᶠ w in 𝓝 z₀, (fld (flowB G ψ)).Good w :=
        (h.patch ψ 0).near z₀ ⟨⟨hi hz, hr⟩, ho⟩
      have c2 : Tendsto (fun ζ : FF E N ↦ ζ.1.2) (𝓝 (Lam e ψ z₀)) (𝓝 (e (ψ z₀.1.2))) :=
        continuousAt_fst.snd
      refine ⟨_, Eventually.and (hR.eventually hgood) (c2.eventually hl), fun ζ' ↦
        (fderiv ℝ (Lam e ψ) (Rho κ ζ')).comp (TX (fld (flowB G ψ)) (Rho κ ζ')), ?_, ?_⟩
      · rintro ζ' ⟨h1, h2⟩
        apply ContMDiffAt.contMDiffWithinAt
        rw [contMDiffAt_iff_contDiffAt]
        have hs := rho_sm (ζ := ζ') h2.1
        exact ((((he.lam_sm hr.smooth).fderiv_right (m := ∞) (by simp)).contDiffAt).comp ζ' hs).clm_comp
          ((TX_sm h1).comp ζ' hs)
      · rintro _ ⟨h1, h2⟩ φ z hz' hr' ho' rfl
        obtain ⟨_, _, f, hf, hf'⟩ := h2.2.2.2.2 φ z hr' rfl
        have hrel := (h.nearRel (z := z) ⟨hi hz', hr'⟩ (f := f) (ψ := ψ)
          (by rw [hf']; exact ⟨hi hz', h2.2.1⟩) hf).self_of_nhds.1
        have h3 : Lam e φ =ᶠ[𝓝 z] Lam e ψ ∘ liftMap f := he.lam_trans hr.smooth hf
        rw [h3.fderiv_eq, fderiv_comp _ ((he.lam_sm hr.smooth).differentiable (by simp) _)
          (hrel.sm.differentiableAt (by simp)), hf']
        refine ContinuousLinearMap.ext fun q ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, TX_apply, map_add, map_smul, hrel.x, hrel.t, hf']
    · refine ⟨(KK G e J)ᶜ, (kk_closed he h hJ hi).isOpen_compl.mem_nhds hζ, fun _ ↦ 0,
        contMDiffOn_const, fun ζ' h' φ z h1 h2 h3 h4 ↦ (h' ⟨φ, z, h1, h2, h3, h4⟩).elim⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, FF E N) ht hloc
  exact ⟨g, contMDiff_iff_contDiff.mp g.contMDiff, fun φ z h1 h2 h3 ↦ hg _ φ z h1 h2 h3 rfl⟩

/-- the flow of the time and horizontal fields on frames -/
theorem flow_ex [CompactSpace M] (he : Emb E e) (h : Ricci G a b) (hi : Icc c d ⊆ Ioo a b)
    {F : FF E N → ((ℝ × E) →L[ℝ] FF E N)} (hF : ContDiff ℝ ∞ F) (hf : Field G e (Icc c d) F) :
    ∃ (θ : ℝ × E → ℝ) (Φ : ℝ × (FF E N × (ℝ × E)) → FF E N), ContDiff ℝ ∞ Φ ∧
      (∀ q, ‖q‖ ≤ 1 → θ q = 1) ∧ (∀ ζ q, Φ (0, ζ, q) = ζ) ∧
      (∀ ζ q s, ‖q‖ ≤ 1 → ‖s • q‖ ≤ 1 → ∀ τ, Φ (τ, ζ, s • q) = Φ (s * τ, ζ, q)) ∧
      ∀ ζ ∈ KK G e (Icc c d), ∀ q s, ζ.1.1 ∈ Ioo c d → ζ.1.1 + s * (θ q * q.1) ∈ Ioo c d →
        Φ (s, ζ, q) ∈ KK G e (Icc c d) ∧ (Φ (s, ζ, q)).1.1 = ζ.1.1 + s * (θ q * q.1) ∧
        HasDerivAt (fun r ↦ Φ (r, ζ, q)) (F (Φ (s, ζ, q)) (θ q • q)) s := by
  have hK := kk_compact he h isCompact_Icc hi
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ KK G e (Icc c d) ⊆ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact ⟨max R 1, by positivity, hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  let χ : ContDiffBump (0 : FF E N) := ⟨R, R + 1, hR0, by linarith⟩
  let θ : ContDiffBump (0 : ℝ × E) := ⟨1, 2, one_pos, by norm_num⟩
  have hχ (ζ) (h : ζ ∈ KK G e (Icc c d)) : χ ζ = 1 := χ.one_of_mem_closedBall (hR h)
  have hθ (q : ℝ × E) (h : ‖q‖ ≤ 1) : θ q = 1 := θ.one_of_mem_closedBall (by simpa using h)
  let V : FF E N × (ℝ × E) → FF E N × (ℝ × E) := fun w ↦
    (χ w.1 • F w.1 (θ w.2 • w.2), 0)
  have hV : ContDiff ℝ ∞ V :=
    ((χ.contDiff.comp contDiff_fst).smul ((hF.comp contDiff_fst).clm_apply
      ((θ.contDiff.comp contDiff_snd).smul contDiff_snd))).prodMk contDiff_const
  have hVc : HasCompactSupport V := by
    apply HasCompactSupport.intro
      ((isCompact_closedBall (0 : FF E N) (R + 1)).prod (isCompact_closedBall (0 : ℝ × E) 2))
    rintro ⟨ζ, q⟩ hq
    by_cases h1 : ζ ∈ Metric.closedBall (0 : FF E N) (R + 1)
    · have h2 : q ∉ Metric.closedBall (0 : ℝ × E) 2 := fun h2 ↦ hq ⟨h1, h2⟩
      have : θ q = 0 := θ.zero_of_le_dist (by
        rw [dist_zero_right]
        exact (not_le.mp (fun h ↦ h2 (mem_closedBall_zero_iff.mpr h))).le)
      simp [V, this]
    · have : χ ζ = 0 := χ.zero_of_le_dist (by
        rw [dist_zero_right]
        exact (not_le.mp (fun h ↦ h1 (mem_closedBall_zero_iff.mpr h))).le)
      simp [V, this]
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hVc hV (by simp)
  obtain ⟨Ψ, hΨ, h0, hd, hg⟩ := OMA.EuclidFlow.smooth_euclidean_flow hV hC
  have hsnd (s : ℝ) (w) : (Ψ (s, w)).2 = w.2 := by
    have h1 (t : ℝ) : HasDerivAt (fun s ↦ (Ψ (s, w)).2) 0 t :=
      (ContinuousLinearMap.snd ℝ (FF E N) (ℝ × E)).hasFDerivAt.comp_hasDerivAt t (hd t w)
    have h2 := is_const_of_deriv_eq_zero (fun t ↦ (h1 t).differentiableAt) (fun t ↦ (h1 t).deriv) s 0
    simpa [h0] using h2
  have hder (s : ℝ) (ζ q) : HasDerivAt (fun r ↦ (Ψ (r, ζ, q)).1)
      (χ (Ψ (s, ζ, q)).1 • F (Ψ (s, ζ, q)).1 (θ q • q)) s := by
    have h1 := (ContinuousLinearMap.fst ℝ (FF E N) (ℝ × E)).hasFDerivAt.comp_hasDerivAt s (hd s (ζ, q))
    have h2 := hsnd s (ζ, q)
    simp only [V, ContinuousLinearMap.coe_fst', h2] at h1
    exact h1
  refine ⟨θ, fun p ↦ (Ψ p).1, contDiff_fst.comp hΨ, hθ, fun ζ q ↦ by simp [h0], ?_, ?_⟩
  · intro ζ q s hq hs τ
    have hu := uniqueCurve (F := V) (f := fun τ ↦ Ψ (τ, ζ, s • q))
      (g := fun τ ↦ ((Ψ (s * τ, ζ, q)).1, s • q)) (s := univ) (a := 0) (b := τ) isOpen_univ
      isPreconnected_univ (fun t _ ↦ ⟨hd t _, hV.contDiffAt⟩) (fun t _ ↦ ?_) (mem_univ _)
      (mem_univ _) (by simp [h0])
    · have h1 := congrArg Prod.fst hu
      exact h1
    · have h1 := (hder (s * t) ζ q).scomp t ((hasDerivAt_id t).const_mul s)
      have h2 : HasDerivAt (fun τ ↦ ((Ψ (s * τ, ζ, q)).1, s • q)) _ t :=
        h1.prodMk (hasDerivAt_const t (s • q))
      refine h2.congr_deriv ?_
      simp only [V, hθ _ hq, hθ _ hs, one_smul, mul_one, map_smul]
      rw [smul_comm]
  · intro ζ hζ q s h1 h2
    let S : Set ℝ := {s | ζ.1.1 + s * (θ q * q.1) ∈ Ioo c d}
    let T : Set ℝ := {s | s ∈ S ∧ (Ψ (s, ζ, q)).1 ∈ KK G e (Icc c d) ∧
      (Ψ (s, ζ, q)).1.1.1 = ζ.1.1 + s * (θ q * q.1)}
    have hSo : IsOpen S := isOpen_Ioo.preimage (f := fun s : ℝ ↦ ζ.1.1 + s * (θ q * q.1)) (by fun_prop)
    have hSc : IsPreconnected S := by
      apply Convex.isPreconnected
      rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ α β hα hβ hab
      have e1 : ζ.1.1 + (α • x + β • y) * (θ q * q.1) =
          α * (ζ.1.1 + x * (θ q * q.1)) + β * (ζ.1.1 + y * (θ q * q.1)) := by
        simp only [smul_eq_mul]
        linear_combination (-ζ.1.1) * hab
      have e2 := (convex_Ioo c d) ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ hα hβ hab
      change ζ.1.1 + (α • x + β • y) * (θ q * q.1) ∈ Ioo c d
      rw [e1]
      exact e2
    have hc : Continuous (fun s : ℝ ↦ (Ψ (s, ζ, q)).1) :=
      continuous_fst.comp (hΨ.continuous.comp (by fun_prop))
    have hTo : IsOpen T := by
      rw [isOpen_iff_mem_nhds]
      rintro s₁ ⟨hs1, hk1, ht1⟩
      obtain ⟨ψ, z, hz, hr, ho, hL⟩ := hk1
      have ht0 : z.1.1 = ζ.1.1 + s₁ * (θ q * q.1) := by rw [← ht1, ← hL]; rfl
      obtain ⟨γ, hγ0, hγ⟩ := frame_orbit h (z := z) ⟨⟨hi hz, hr⟩, ho⟩ (θ q • q)
      have hzz : z.1.1 ∈ Ioo c d := ht0 ▸ hs1
      have htc : Tendsto (fun t : ℝ ↦ z.1.1 + (θ q • q).1 * t) (𝓝 0) (𝓝 z.1.1) := by
        have : Continuous (fun t : ℝ ↦ z.1.1 + (θ q • q).1 * t) := by fun_prop
        simpa using this.tendsto 0
      have hγK : ∀ᶠ t in 𝓝 0, HasDerivAt (fun t ↦ (Lam e ψ (γ t), q))
          (V (Lam e ψ (γ t), q)) t ∧ Lam e ψ (γ t) ∈ KK G e (Icc c d) ∧
          (γ t).1.1 = z.1.1 + (θ q • q).1 * t := by
        filter_upwards [hγ, htc.eventually (isOpen_Ioo.mem_nhds hzz)] with t ht ht'
        have hk : Lam e ψ (γ t) ∈ KK G e (Icc c d) :=
          ⟨ψ, γ t, Ioo_subset_Icc_self (ht.2.2 ▸ ht'), ht.2.1.1.2, ht.2.1.2, rfl⟩
        refine ⟨?_, hk, ht.2.2⟩
        have h3 : HasDerivAt (fun t ↦ (Lam e ψ (γ t), q)) _ t := (((he.lam_sm hr.smooth).differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt
          t ht.1).prodMk (hasDerivAt_const t q)
        refine h3.congr_deriv ?_
        simp only [V, hχ _ hk, one_smul]
        rw [hf ψ (γ t) (Ioo_subset_Icc_self (ht.2.2 ▸ ht')) ht.2.1.1.2 ht.2.1.2]
        rfl
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hγK
      have hU : ∀ t ∈ Metric.ball (0 : ℝ) ε, Ψ (t, (Lam e ψ z, q)) = (Lam e ψ (γ t), q) := by
        intro t ht
        refine uniqueCurve (F := V) (f := fun τ ↦ Ψ (τ, (Lam e ψ z, q)))
          (g := fun t ↦ (Lam e ψ (γ t), q)) (s := Metric.ball 0 ε) (a := 0)
          Metric.isOpen_ball (convex_ball _ _).isPreconnected
          (fun t _ ↦ ⟨hd t _, hV.contDiffAt⟩) (fun t ht ↦ (hball t ht).1)
          (Metric.mem_ball_self hε) ht (by simp [h0, hγ0])
      have hstep : ∀ t ∈ Metric.ball (0 : ℝ) ε, Ψ (t + s₁, ζ, q) = (Lam e ψ (γ t), q) := by
        intro t ht
        rw [hg, ← hU t ht]
        congr 2
        exact Prod.ext hL.symm (hsnd _ _)
      have hsh : Tendsto (fun s : ℝ ↦ s - s₁) (𝓝 s₁) (𝓝 0) := by
        have : Continuous (fun s : ℝ ↦ s - s₁) := by fun_prop
        simpa using this.tendsto s₁
      filter_upwards [hsh.eventually (Metric.ball_mem_nhds 0 hε), hSo.mem_nhds hs1] with s hs hs'
      have h4 := hstep _ hs
      rw [sub_add_cancel] at h4
      refine ⟨hs', by rw [h4]; exact (hball _ hs).2.1, ?_⟩
      rw [h4]
      change (γ (s - s₁)).1.1 = _
      rw [(hball _ hs).2.2, ht0]
      simp only [Prod.smul_fst, smul_eq_mul]
      ring
    have h0T : (0 : ℝ) ∈ T := ⟨by simpa [S] using h1, by simpa [h0] using hζ, by simp [h0]⟩
    have hST : S ⊆ T := by
      refine hSc.subset_of_closure_inter_subset hTo ⟨0, h0T.1, h0T⟩ ?_
      rintro s ⟨hs, hs'⟩
      have hcl : IsClosed {s : ℝ | (Ψ (s, ζ, q)).1 ∈ KK G e (Icc c d) ∧
          (Ψ (s, ζ, q)).1.1.1 = ζ.1.1 + s * (θ q * q.1)} :=
        (hK.isClosed.preimage hc).inter (isClosed_eq (continuous_fst.fst.comp hc) (by fun_prop))
      exact ⟨hs', closure_minimal (fun _ h ↦ h.2) hcl hs⟩
    have hs := hST h2
    refine ⟨hs.2.1, hs.2.2, ?_⟩
    have h5 := hder s ζ q
    rwa [hχ _ hs.2.1, one_smul] at h5

end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff

namespace H3

open ShiEstimate.Fields

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  {e : M → N} {φ ψ : E → M} {y : E} {G : ℝ → Met E M} {a b c d t₀ : ℝ} {J : Set ℝ} {x : M}

def frm (e : M → N) (φ : E → M) (u : E) (V : E →L[ℝ] N) : Lin E :=
  Classical.epsilon fun W : Lin E ↦ (fderiv ℝ (e ∘ φ) u).comp W = V

omit [FiniteDimensional ℝ N] in
theorem Emb.frm_eq (he : Emb E e) (hr : Reg φ y) {V : E →L[ℝ] N} {W : Lin E}
    (h : (fderiv ℝ (e ∘ φ) y).comp W = V) : frm e φ y V = W := by
  have h1 : (fderiv ℝ (e ∘ φ) y).comp (frm e φ y V) = V :=
    Classical.epsilon_spec (p := fun W : Lin E ↦ (fderiv ℝ (e ∘ φ) y).comp W = V) ⟨W, h⟩
  refine ContinuousLinearMap.ext fun v ↦ he.injD hr ?_
  exact (DFunLike.congr_fun h1 v).trans (DFunLike.congr_fun h v).symm

theorem Emb.lam_inj (he : Emb E e) {z : Z E} (hr : Reg φ z.1.2) :
    Function.Injective (fderiv ℝ (Lam e φ) z) := by
  obtain ⟨κ, h0, hk⟩ := he.left hr
  have h1 : ∀ᶠ w in 𝓝 z, Rho κ (Lam e φ w) = w := by
    have hc : ContinuousAt (fun w : Z E ↦ w.1.2) z := continuousAt_fst.snd
    have hc' : ContinuousAt (fun w : Z E ↦ e (φ w.1.2)) z :=
      ContinuousAt.comp (g := e ∘ φ) (f := fun w : Z E ↦ w.1.2)
        (he.sm hr.smooth).continuous.continuousAt hc
    have h2 := hk.self_of_nhds.2.2.1
    rw [h0] at h2
    filter_upwards [hc.eventually h2.eventually_nhds, hc'.eventually hk] with w h3 h4
    exact he.rho_lam hr.smooth h3 h4.1
  have hs := rho_sm (ζ := Lam e φ z) hk.self_of_nhds.1
  have h5 : (fderiv ℝ (Rho κ) (Lam e φ z)).comp (fderiv ℝ (Lam e φ) z) =
      ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp z (hs.differentiableAt (by simp))
      ((he.lam_sm hr.smooth).differentiable (by simp) z)]
    have h6 : Rho κ ∘ Lam e φ =ᶠ[𝓝 z] id := h1
    rw [h6.fderiv_eq, fderiv_id]
  exact Function.LeftInverse.injective (g := fderiv ℝ (Rho κ) (Lam e φ z))
    fun v ↦ DFunLike.congr_fun h5 v

omit [FiniteDimensional ℝ N] in
theorem Emb.lam_base (he : Emb E e) (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ψ) (z w : Z E) :
    (fderiv ℝ (Lam e ψ) z w).1.2 = fderiv ℝ (e ∘ ψ) z.1.2 w.1.2 := by
  let P : FF E N →L[ℝ] N := (ContinuousLinearMap.snd ℝ ℝ N).comp
    (ContinuousLinearMap.fst ℝ (ℝ × N) (E →L[ℝ] N))
  let Q : Z E →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp
    (ContinuousLinearMap.fst ℝ (ℝ × E) (Lin E))
  have h1 : fderiv ℝ (P ∘ Lam e ψ) z w = P (fderiv ℝ (Lam e ψ) z w) := by
    rw [fderiv_comp _ P.differentiableAt ((he.lam_sm h).differentiable (by simp) z), P.fderiv]
    rfl
  have h2 : fderiv ℝ ((e ∘ ψ) ∘ Q) z w = fderiv ℝ (e ∘ ψ) (Q z) (Q w) := by
    rw [fderiv_comp _ ((he.sm h).differentiable (by simp) _) Q.differentiableAt, Q.fderiv]
    rfl
  exact h1.symm.trans h2

/-- a curve of frames over a regular chart -/
theorem desc {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (he : Emb E e)
    {u₀ : E} (hr : Reg φ u₀) {ζ : Y → FF E N} {g : Y → E} {p₀ : Y}
    (hζ : ContDiffAt ℝ ∞ ζ p₀) (hg : ContinuousAt g p₀) (h0 : g p₀ = u₀)
    (hk : ∀ᶠ p in 𝓝 p₀, ζ p ∈ KK G e J ∧ (ζ p).1.2 = e (φ (g p))) :
    ContDiffAt ℝ ∞ (fun p ↦ frm e φ (g p) (ζ p).2) p₀ ∧
      ∀ᶠ p in 𝓝 p₀, Lam e φ (((ζ p).1.1, g p), frm e φ (g p) (ζ p).2) = ζ p ∧
        ON (flowB G φ ((ζ p).1.1, g p)) (frm e φ (g p) (ζ p).2) := by
  obtain ⟨κ, hκ, hl⟩ := he.local hr G
  have h1 : Tendsto (fun p ↦ (ζ p).1.2) (𝓝 p₀) (𝓝 (e (φ u₀))) := by
    have h2 : ContinuousAt (fun p ↦ (ζ p).1.2) p₀ := hζ.continuousAt.fst.snd
    rwa [ContinuousAt, hk.self_of_nhds.2, h0] at h2
  have hg' : Tendsto g (𝓝 p₀) (𝓝 u₀) := h0 ▸ hg
  have h2 := hl.self_of_nhds.2.2.1
  rw [hκ] at h2
  have key : ∀ᶠ p in 𝓝 p₀, frm e φ (g p) (ζ p).2 = (Rho κ (ζ p)).2 ∧
      Lam e φ (((ζ p).1.1, g p), frm e φ (g p) (ζ p).2) = ζ p ∧
        ON (flowB G φ ((ζ p).1.1, g p)) (frm e φ (g p) (ζ p).2) := by
    filter_upwards [h1.eventually hl, hk, hg'.eventually h2, hg'.eventually hr.ev]
      with p h3 h4 h5 h6
    obtain ⟨⟨φ', z', _, hr', ho', hz'⟩, hb⟩ := h4
    obtain ⟨p1, p2, _⟩ := h3.2.2.2.2 φ' z' hr' (by rw [← hz']; rfl)
    rw [hz'] at p1 p2
    have p3 := p2 ho'
    have h7 : (Rho κ (ζ p)).1 = ((ζ p).1.1, g p) :=
      Prod.ext rfl (by change κ (ζ p).1.2 = g p; rw [hb, h5])
    have h8 : (((ζ p).1.1, g p), (Rho κ (ζ p)).2) = Rho κ (ζ p) := by rw [← h7]
    have h9 : frm e φ (g p) (ζ p).2 = (Rho κ (ζ p)).2 := by
      apply he.frm_eq h6
      have := congrArg Prod.snd p1
      rw [← h8] at this
      exact this
    refine ⟨h9, ?_, ?_⟩
    · rw [h9, h8, p1]
    · rw [h9, ← h7]; exact p3
  refine ⟨?_, key.mono fun p h ↦ h.2⟩
  have h3 : ContDiffAt ℝ ∞ (fun p ↦ (Rho κ (ζ p)).2) p₀ := by
    have h4 : ContDiffAt ℝ ∞ (Rho κ) (ζ p₀) := rho_sm (by rw [hk.self_of_nhds.2, h0]; exact hl.self_of_nhds.1)
    exact (h4.comp p₀ hζ).snd
  exact h3.congr_of_eventuallyEq (key.mono fun p h ↦ h.1)

structure Dev (G : ℝ → Met E M) (t₀ : ℝ) (e : M → N) (x : M) (φ : E → M) (Z₀ : E → FF E N) :
    Prop where
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ
  zero : φ 0 = x
  sm : ContDiff ℝ ∞ Z₀
  base : ∀ u, (Z₀ u).1 = (t₀, e (φ u))
  mem : ∀ u, Z₀ u ∈ KK G e {t₀}
  rad : ∀ u, ‖u‖ < 1 → ∀ (ψ : E → M) (z : Z E), z.1.1 = t₀ → Reg ψ z.1.2 →
    ON (flowB G ψ z.1) z.2 → Lam e ψ z = Z₀ u →
      fderiv ℝ Z₀ u u = fderiv ℝ (Lam e ψ) z ((fld (flowB G ψ)).X u z)

theorem dev0 [CompactSpace M] (he : Emb E e) (h : Ricci G a b) (hi : Icc c d ⊆ Ioo a b)
    (ht : t₀ ∈ Ioo c d) (x : M) : ∃ φ Z₀, Dev G t₀ e x φ Z₀ := by
  obtain ⟨F, hF, hf⟩ := field_ex he h (isClosed_Icc (a := c) (b := d)) hi
  obtain ⟨θ, Φ, hΦ, hθ, h0, hsc, hfl⟩ := flow_ex he h hi hF hf
  obtain ⟨ψ, y, rfl, hψ⟩ := exists_reg (E := E) x
  have hv : Valid (flowB G ψ) (t₀, y) := h.valid ⟨hi (Ioo_subset_Icc_self ht), hψ⟩
  obtain ⟨U, hU⟩ := exists_on hv.symm.self_of_nhds hv.pos
  let ζ₀ : FF E N := Lam e ψ ((t₀, y), U)
  have hζ₀ : ζ₀ ∈ KK G e (Icc c d) := ⟨ψ, ((t₀,y),U), Ioo_subset_Icc_self ht, hψ, hU, rfl⟩
  let Z₀ : E → FF E N := fun u ↦ Φ (1, ζ₀, (0, u))
  have hZ : ContDiff ℝ ∞ Z₀ :=
    hΦ.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
  have hk (u : E) (s : ℝ) := hfl ζ₀ hζ₀ (0, u) s ht
    (by change t₀ + s * (θ (0,u) * 0) ∈ Ioo c d; simpa using ht)
  have htime (u : E) : (Z₀ u).1.1 = t₀ := by
    have := (hk u 1).2.1
    simpa using! this
  have hmem (u : E) : Z₀ u ∈ KK G e {t₀} := by
    obtain ⟨φ, z, _, hr, ho, hz⟩ := (hk u 1).1
    refine ⟨φ, z, ?_, hr, ho, hz⟩
    have := htime u
    rw [show Z₀ u = Lam e φ z from hz.symm] at this
    exact this
  have hrange (u : E) : ∃ x, e x = (Z₀ u).1.2 := by
    obtain ⟨φ, z, _, _, _, hz⟩ := hmem u
    exact ⟨φ z.1.2, by rw [← hz]; rfl⟩
  choose φ hφ using hrange
  refine ⟨φ, Z₀, ?_, ?_, hZ, fun u ↦ Prod.ext (htime u) (hφ u).symm, hmem, ?_⟩
  · intro u₀
    obtain ⟨ψ', y', hy', hψ'⟩ := exists_reg (E := E) (φ u₀)
    obtain ⟨κ, hκ, hl⟩ := he.left hψ'
    rw [hy', hφ u₀] at hl
    have h1 : ContDiffAt ℝ ∞ (fun u ↦ (Z₀ u).1.2) u₀ := hZ.contDiffAt.fst.snd
    have h2 : φ =ᶠ[𝓝 u₀] ψ' ∘ (κ ∘ fun u ↦ (Z₀ u).1.2) := by
      filter_upwards [h1.continuousAt.eventually hl] with u hu
      exact (hu.2.2.2 _ (hφ u)).symm
    have h3 : ContDiffAt ℝ ∞ (κ ∘ fun u ↦ (Z₀ u).1.2) u₀ :=
      ContDiffAt.comp u₀ hl.self_of_nhds.1 h1
    exact ((hψ'.smooth _).comp u₀ h3.contMDiffAt).congr_of_eventuallyEq h2
  · apply he.emb.injective
    rw [hφ]
    have h1 := hsc ζ₀ (0, 0) 0 (by simp) (by simp) 1
    rw [zero_smul, zero_mul, h0] at h1
    change (Φ (1, ζ₀, 0)).1.2 = _
    rw [h1]
    rfl
  · intro u hu ψ' z hz hr ho hL
    have hq : ‖((0 : ℝ), u)‖ ≤ 1 := by simpa [Prod.norm_def] using hu.le
    have h1 := (hk u 1).2.2
    rw [hθ _ hq, one_smul, show Φ (1, ζ₀, 0, u) = Lam e ψ' z from hL.symm,
      hf ψ' z (hz ▸ Ioo_subset_Icc_self ht) hr ho] at h1
    have h2 : ∀ᶠ s in 𝓝 (1 : ℝ), Z₀ (s • u) = Φ (s, ζ₀, 0, u) := by
      have hc : Tendsto (fun s : ℝ ↦ ‖s • u‖) (𝓝 1) (𝓝 ‖u‖) := by
        have : Continuous fun s : ℝ ↦ ‖s • u‖ := by fun_prop
        simpa using this.tendsto 1
      filter_upwards [hc.eventually (gt_mem_nhds hu)] with s hs
      have h3 := hsc ζ₀ (0, u) s hq (by simpa [Prod.norm_def, norm_smul] using hs.le) 1
      rw [mul_one, Prod.smul_mk, smul_zero] at h3
      exact h3
    have h3 : HasDerivAt (fun s : ℝ ↦ Z₀ (s • u)) (fderiv ℝ Z₀ u u) 1 := by
      have h4 : HasDerivAt (fun s : ℝ ↦ s • u) u 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const u
      have h5 : HasFDerivAt Z₀ (fderiv ℝ Z₀ u) ((1 : ℝ) • u) := by
        rw [one_smul]; exact (hZ.differentiable (by simp) u).hasFDerivAt
      exact h5.comp_hasDerivAt 1 h4
    have h4 := (h1.congr_of_eventuallyEq h2).unique h3
    rw [← h4, ContinuousLinearMap.comp_apply, TX_apply]
    simp

end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff

namespace H3

open ShiEstimate.Fields

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  {e : M → N} {φ ψ : E → M} {y : E} {G : ℝ → Met E M} {a b c d t₀ : ℝ} {J : Set ℝ} {x : M}

/-- a radial chart with its parallel frame at the base time -/
structure Rad (G : ℝ → Met E M) (t₀ : ℝ) (φ : E → M) (W₀ : E → Lin E) : Prop where
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ
  reg0 : Reg φ 0
  on : ∀ u, ‖u‖ < 1 → Reg φ u → ON (flowB G φ (t₀,u)) (W₀ u)
  sm : ∀ u, ‖u‖ < 1 → Reg φ u → ContDiffAt ℝ ∞ W₀ u
  fix : ∀ u, ‖u‖ < 1 → Reg φ u → W₀ u u = u
  par : ∀ u, ‖u‖ < 1 → Reg φ u →
    fderiv ℝ W₀ u u = -(((fld (flowB G φ)).C (t₀,u) u).comp (W₀ u))
  clos : ∀ u, ‖u‖ < 1 → (∀ s ∈ Ico (0:ℝ) 1, Reg φ (s • u)) → ∀ c > 0,
    (∀ s ∈ Ico (0:ℝ) 1, ∀ w, c * ‖w‖ ≤ ‖(W₀ (s • u)).inverse w‖) → Reg φ u

/-- the frame carried along time -/
structure Tim (G : ℝ → Met E M) (t₀ c d : ℝ) (φ : E → M) (W₀ : E → Lin E)
    (W : ℝ × E → Lin E) : Prop where
  on : ∀ t ∈ Ioo c d, ∀ u, Reg φ u → ON (flowB G φ (t,u)) (W (t,u))
  sm : ∀ t ∈ Ioo c d, ∀ u, Reg φ u → ContDiffAt ℝ ∞ W (t,u)
  par : ∀ t ∈ Ioo c d, ∀ u, Reg φ u →
    fderiv ℝ W (t,u) (1,0) = ((fld (flowB G φ)).J (t,u)).comp (W (t,u))
  init : ∀ u, Reg φ u → W (t₀,u) = W₀ u

omit [FiniteDimensional ℝ N] in
theorem Emb.reg_of_inj (he : Emb E e) (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ)
    (hi : Function.Injective (fderiv ℝ (e ∘ φ) y)) : Reg φ y := by
  have hd : fderiv ℝ (e ∘ φ) y =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,N) e (φ y)).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) φ y) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp y ((he.smooth _).mdifferentiableAt (by simp))
      ((h _).mdifferentiableAt (by simp))
  apply reg_of_dm h
  apply lin_inv
  have h1 : Function.Injective (dm φ y) := by
    intro u v huv
    apply hi
    rw [hd]
    exact congrArg (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,N) e (φ y)) huv
  exact h1

omit [FiniteDimensional ℝ N] in
theorem kk_inj (he : Emb E e) {ζ : FF E N} (h : ζ ∈ KK G e J) : Function.Injective ζ.2 := by
  obtain ⟨ψ, z, _, hr, ho, rfl⟩ := h
  exact (he.injD hr).comp ho.inv.injective

variable {Z₀ : E → FF E N}

omit [FiniteDimensional ℝ N] in
theorem Dev.gauss (D : Dev G t₀ e x φ Z₀) (he : Emb E e) (u : E) (hu : ‖u‖ < 1) :
    fderiv ℝ (e ∘ φ) u u = (Z₀ u).2 u := by
  obtain ⟨ψ, z, hz, hr, ho, hL⟩ := D.mem u
  have h1 := congrArg (fun w : FF E N ↦ w.1.2) (D.rad u hu ψ z hz hr ho hL)
  simp only [he.lam_base hr.smooth] at h1
  let P : FF E N →L[ℝ] N := (ContinuousLinearMap.snd ℝ ℝ N).comp
    (ContinuousLinearMap.fst ℝ (ℝ × N) (E →L[ℝ] N))
  have h2 : fderiv ℝ (P ∘ Z₀) u u = P (fderiv ℝ Z₀ u u) := by
    rw [fderiv_comp _ P.differentiableAt (D.sm.differentiable (by simp) u), P.fderiv]
    rfl
  have h3 : P ∘ Z₀ = e ∘ φ := funext fun u ↦ congrArg Prod.snd (D.base u)
  rw [h3] at h2
  rw [h2, ← hL]
  exact h1

omit [FiniteDimensional ℝ N] in
theorem Dev.reg0 (D : Dev G t₀ e x φ Z₀) (he : Emb E e) : Reg φ 0 := by
  apply he.reg_of_inj D.smooth
  have hs := he.sm D.smooth
  have key (w : E) : fderiv ℝ (e ∘ φ) 0 w = (Z₀ 0).2 w := by
    have c1 : Continuous fun s : ℝ ↦ fderiv ℝ (e ∘ φ) (s • w) w :=
      ((hs.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
    have c2 : Continuous fun s : ℝ ↦ (Z₀ (s • w)).2 w :=
      ((continuous_snd.comp D.sm.continuous).comp (by fun_prop :
        Continuous fun s : ℝ ↦ s • w)).clm_apply continuous_const
    have t1 := (c1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have t2 := (c2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [zero_smul] at t1 t2
    refine tendsto_nhds_unique (t1.congr' ?_) t2
    have hc : Tendsto (fun s : ℝ ↦ ‖s • w‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun s : ℝ ↦ ‖s • w‖ := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds one_pos)),
      self_mem_nhdsWithin] with s h1 h2
    have h3 := D.gauss he _ h1
    rw [map_smul, map_smul] at h3
    exact smul_right_injective _ h2 h3
  intro u v huv
  rw [key, key] at huv
  exact kk_inj he (D.mem 0) huv

theorem Dev.rad_ex (D : Dev G t₀ e x φ Z₀) (he : Emb E e) :
    Rad G t₀ φ (fun u ↦ frm e φ u (Z₀ u).2) := by
  have hbase (u : E) : (Z₀ u).1.1 = t₀ := congrArg Prod.fst (D.base u)
  have hd (u : E) (hr : Reg φ u) := desc (J := {t₀}) (g := id) he hr D.sm.contDiffAt
    continuousAt_id rfl (Eventually.of_forall fun p ↦ ⟨D.mem p, congrArg Prod.snd (D.base p)⟩)
  simp only [hbase, id] at hd
  have hdz (u : E) (hu : ‖u‖ < 1) (hr : Reg φ u) :
      (fderiv ℝ (fun u ↦ frm e φ u (Z₀ u).2) u u, u) =
        (-(((fld (flowB G φ)).C (t₀,u) (frm e φ u (Z₀ u).2 u)).comp (frm e φ u (Z₀ u).2)),
          frm e φ u (Z₀ u).2 u) := by
    obtain ⟨h1, h2⟩ := hd u hr
    let W : E → Lin E := fun u ↦ frm e φ u (Z₀ u).2
    let z : E → Z E := fun p ↦ ((t₀, p), W p)
    have hz : HasFDerivAt z (((0 : E →L[ℝ] ℝ).prod (.id ℝ E)).prod (fderiv ℝ W u)) u :=
      ((hasFDerivAt_const t₀ u).prodMk (hasFDerivAt_id u)).prodMk
        (h1.differentiableAt (by simp)).hasFDerivAt
    have h3 : Z₀ =ᶠ[𝓝 u] Lam e φ ∘ z := h2.mono fun p hp ↦ hp.1.symm
    have h4 := D.rad u hu φ (z u) rfl hr h2.self_of_nhds.2 h2.self_of_nhds.1
    rw [h3.fderiv_eq, fderiv_comp _ ((he.lam_sm D.smooth).differentiable (by simp) _)
      hz.differentiableAt, hz.fderiv] at h4
    have h5 := he.lam_inj (z := z u) hr h4
    exact Prod.ext (congrArg Prod.snd h5) (congrArg (fun w : Z E ↦ w.1.2) h5)
  refine ⟨D.smooth, D.reg0 he, fun u hu hr ↦ (hd u hr).2.self_of_nhds.2,
    fun u hu hr ↦ (hd u hr).1, fun u hu hr ↦ (congrArg Prod.snd (hdz u hu hr)).symm,
    fun u hu hr ↦ ?_, ?_⟩
  · have h1 := congrArg Prod.fst (hdz u hu hr)
    have h2 := congrArg Prod.snd (hdz u hu hr)
    simp only at h1 h2
    rw [← h2] at h1
    exact h1
  · intro u hu hr c hc hW
    apply he.reg_of_inj D.smooth
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨k, hk, hk'⟩ := (Z₀ u).2.toLinearMap.exists_antilipschitzWith
      (LinearMap.ker_eq_bot.mpr (kk_inj he (D.mem u)))
    have hs := he.sm D.smooth
    have c1 : Continuous fun s : ℝ ↦ fderiv ℝ (e ∘ φ) (s • u) w :=
      ((hs.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
    have c2 : Continuous fun s : ℝ ↦ (Z₀ (s • u)).2 :=
      (continuous_snd.comp D.sm.continuous).comp (by fun_prop : Continuous fun s : ℝ ↦ s • u)
    have k0 : (0:ℝ) < k := hk
    have hinj : ∀ v, ‖v‖ ≤ k * ‖(Z₀ u).2 v‖ := fun v ↦ by
      have := hk'.le_mul_dist v 0
      simpa using this
    have e1 : ∀ᶠ s in 𝓝[<] (1:ℝ), ‖(Z₀ (s • u)).2 - (Z₀ u).2‖ < 1 / (2 * k) := by
      have : Tendsto (fun s : ℝ ↦ ‖(Z₀ (s • u)).2 - (Z₀ u).2‖) (𝓝 1) (𝓝 0) := by
        have := (c2.sub continuous_const).norm.tendsto (1:ℝ) (f := fun s : ℝ ↦
          ‖(Z₀ (s • u)).2 - (Z₀ u).2‖)
        simpa using this
      exact nhdsWithin_le_nhds (this.eventually (gt_mem_nhds (by positivity)))
    have e2 : ∀ᶠ s in 𝓝[<] (1:ℝ), c * ‖w‖ ≤ 2 * k * ‖fderiv ℝ (e ∘ φ) (s • u) w‖ := by
      filter_upwards [e1, Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s h1 h2
      have hrs := hr s ⟨h2.1.le, h2.2⟩
      have hW' := hW s ⟨h2.1.le, h2.2⟩ w
      let W := frm e φ (s • u) (Z₀ (s • u)).2
      have h3 := (hd _ hrs).2.self_of_nhds
      have h4 : fderiv ℝ (e ∘ φ) (s • u) w = (Z₀ (s • u)).2 (W.inverse w) := by
        have h5 := congrArg Prod.snd h3.1
        rw [← h5]
        change _ = fderiv ℝ (e ∘ φ) (s • u) (W (W.inverse w))
        rw [h3.2.inv.self_apply_inverse]
      let v := W.inverse w
      have h5 := hinj v
      have h6 : ‖(Z₀ u).2 v‖ ≤ ‖(Z₀ (s • u)).2 v‖ + 1 / (2 * k) * ‖v‖ := by
        have h7 := ((Z₀ (s • u)).2 - (Z₀ u).2).le_of_opNorm_le h1.le v
        rw [ContinuousLinearMap.sub_apply] at h7
        have h8 := norm_sub_norm_le ((Z₀ u).2 v) ((Z₀ (s • u)).2 v)
        rw [norm_sub_rev] at h8
        linarith
      rw [h4]
      have h9 : k * (1 / (2 * k) * ‖v‖) = ‖v‖ / 2 := by field_simp
      have h10 : ‖v‖ ≤ 2 * k * ‖(Z₀ (s • u)).2 v‖ := by nlinarith
      exact hW'.trans h10
    have e3 : Tendsto (fun s : ℝ ↦ 2 * k * ‖fderiv ℝ (e ∘ φ) (s • u) w‖) (𝓝[<] 1) (𝓝 0) := by
      have := ((c1.norm.const_mul (2 * (k:ℝ))).tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Iio 1))
      simpa [hw] using this
    have e4 : c * ‖w‖ ≤ 0 := ge_of_tendsto e3 e2
    have : ‖w‖ ≤ 0 := by
      by_contra hn
      have := mul_pos hc (not_le.mp hn)
      linarith
    exact norm_le_zero_iff.mp this

theorem Dev.tim_ex [CompactSpace M] (D : Dev G t₀ e x φ Z₀) (he : Emb E e) (h : Ricci G a b)
    (hi : Icc c d ⊆ Ioo a b) (ht : t₀ ∈ Ioo c d) :
    ∃ W, Tim G t₀ c d φ (fun u ↦ frm e φ u (Z₀ u).2) W := by
  obtain ⟨F, hF, hf⟩ := field_ex he h (isClosed_Icc (a := c) (b := d)) hi
  obtain ⟨θ, Φ, hΦ, hθ, h0, -, hfl⟩ := flow_ex he h hi hF hf
  have hbase (u : E) : (Z₀ u).1.1 = t₀ := congrArg Prod.fst (D.base u)
  have hmem (u : E) : Z₀ u ∈ KK G e (Icc c d) := by
    obtain ⟨ψ, z, hz, hr, ho, hL⟩ := D.mem u
    exact ⟨ψ, z, hz ▸ Ioo_subset_Icc_self ht, hr, ho, hL⟩
  let ζ : ℝ × E → FF E N := fun p ↦ Φ (p.1 - t₀, Z₀ p.2, (1, 0))
  have hζ : ContDiff ℝ ∞ ζ := hΦ.comp ((contDiff_fst.sub contDiff_const).prodMk
    ((D.sm.comp contDiff_snd).prodMk contDiff_const))
  have h1 : θ (1, 0) = 1 := hθ _ (by simp [Prod.norm_def])
  have hk (t : ℝ) (htt : t ∈ Ioo c d) (u : E) := hfl (Z₀ u) (hmem u) (1, 0) (t - t₀)
    (by rw [hbase]; exact ht) (by simpa [hbase, h1] using htt)
  simp only [hbase, h1, one_smul, mul_one, add_sub_cancel] at hk
  have hder (t : ℝ) (htt : t ∈ Ioo c d) (u : E) :
      HasDerivAt (fun r ↦ ζ (r, u)) (F (ζ (t, u)) (1, 0)) t :=
    (hk t htt u).2.2.comp_sub_const t t₀
  have hpt (t : ℝ) (htt : t ∈ Ioo c d) (u : E) : (ζ (t, u)).1.2 = e (φ u) := by
    let P : FF E N →L[ℝ] N := (ContinuousLinearMap.snd ℝ ℝ N).comp
      (ContinuousLinearMap.fst ℝ (ℝ × N) (E →L[ℝ] N))
    have h2 (s) (hs : s ∈ Ioo c d) : HasDerivAt (fun r ↦ P (ζ (r, u))) 0 s := by
      have h3 := P.hasFDerivAt.comp_hasDerivAt s (hder s hs u)
      obtain ⟨ψ, z, hz, hr, ho, hL⟩ := (hk s hs u).1
      have h4 : P (F (ζ (s, u)) (1, 0)) = 0 := by
        rw [show ζ (s,u) = Lam e ψ z from hL.symm, hf ψ z hz hr ho]
        change (fderiv ℝ (Lam e ψ) z (TX _ z (1, 0))).1.2 = 0
        rw [he.lam_base hr.smooth, TX_apply]
        simp [Fields.T, Fields.X]
      rw [h4] at h3
      exact h3
    have h5 := isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun r ↦ P (ζ (r, u)))
      isPreconnected_Ioo (fun s hs ↦ (h2 s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (h2 s hs).deriv) htt ht
    refine h5.trans ?_
    change (Φ (t₀ - t₀, Z₀ u, (1, 0))).1.2 = _
    rw [sub_self, h0]
    exact congrArg Prod.snd (D.base u)
  have hd (t : ℝ) (htt : t ∈ Ioo c d) (u : E) (hr : Reg φ u) := by
    refine desc (J := Icc c d) (g := Prod.snd) (p₀ := (t, u)) he hr hζ.contDiffAt
      continuousAt_snd rfl (G := G) ?_
    filter_upwards [continuousAt_fst (isOpen_Ioo.mem_nhds (show (t, u).1 ∈ Ioo c d from htt))]
      with p hp
    exact ⟨(hk p.1 hp p.2).1, hpt p.1 hp p.2⟩
  have htime (t : ℝ) (htt : t ∈ Ioo c d) (u : E) : (ζ (t, u)).1.1 = t := (hk t htt u).2.1
  refine ⟨fun p ↦ frm e φ p.2 (ζ p).2, fun t htt u hr ↦ ?_, fun t htt u hr ↦ (hd t htt u hr).1,
    fun t htt u hr ↦ ?_, fun u hr ↦ ?_⟩
  · have := (hd t htt u hr).2.self_of_nhds.2
    rwa [htime t htt u] at this
  · obtain ⟨h2, h3⟩ := hd t htt u hr
    let W : ℝ × E → Lin E := fun p ↦ frm e φ p.2 (ζ p).2
    let z : ℝ × E → Z E := fun p ↦ (p, W p)
    have hz : HasFDerivAt z ((ContinuousLinearMap.id ℝ (ℝ × E)).prod (fderiv ℝ W (t,u))) (t,u) :=
      (hasFDerivAt_id (t,u)).prodMk (h2.differentiableAt (by simp)).hasFDerivAt
    have h4 : ζ =ᶠ[𝓝 (t,u)] Lam e φ ∘ z := by
      filter_upwards [h3, continuousAt_fst (isOpen_Ioo.mem_nhds
        (show (t, u).1 ∈ Ioo c d from htt))] with p hp hp'
      rw [show (ζ p).1.1 = p.1 from htime p.1 hp' p.2] at hp
      exact hp.1.symm
    have h5 : fderiv ℝ ζ (t,u) (1,0) = F (ζ (t,u)) (1,0) := by
      have h6 : HasDerivAt (fun r : ℝ ↦ (r, u)) ((1 : ℝ), (0 : E)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t u)
      have h7 := (hζ.differentiable (by simp) (t,u)).hasFDerivAt.comp_hasDerivAt t h6
      exact h7.unique (hder t htt u)
    have hon := h3.self_of_nhds.2
    have hL := h4.self_of_nhds
    rw [htime t htt u] at hon
    rw [hL, h4.fderiv_eq, fderiv_comp _ ((he.lam_sm D.smooth).differentiable (by simp) _)
      hz.differentiableAt, hz.fderiv, Function.comp_apply,
      hf φ (z (t,u)) (Ioo_subset_Icc_self htt) hr hon] at h5
    have h6 := he.lam_inj (z := z (t,u)) hr h5
    have h7 : fderiv ℝ W (t,u) (1,0) = ((1 : ℝ) • (fld (flowB G φ)).T (z (t,u)) +
        (fld (flowB G φ)).X 0 (z (t,u))).2 := congrArg Prod.snd h6
    refine h7.trans ?_
    simp [Fields.X, Fields.T, z, W]
  · change frm e φ u (Φ (t₀ - t₀, Z₀ u, (1, 0))).2 = _
    rw [sub_self, h0]

theorem rad_ex [CompactSpace M] [T2Space M] (h : Ricci G a b) (ht : t₀ ∈ Ioo a b) (x : M) :
    ∃ (φ : E → M) (W₀ : E → Lin E), φ 0 = x ∧ Rad G t₀ φ W₀ ∧
      ∀ a b c d, Ricci G a b → Icc c d ⊆ Ioo a b → t₀ ∈ Ioo c d →
        ∃ W, Tim G t₀ c d φ W₀ W := by
  obtain ⟨n, e, he⟩ := exists_emb (E := E) (M := M)
  obtain ⟨c, h1, h2⟩ := exists_between ht.1
  obtain ⟨d, h3, h4⟩ := exists_between ht.2
  obtain ⟨φ, Z₀, D⟩ := dev0 he h (Icc_subset_Ioo h1 h4) ⟨h2, h3⟩ x
  exact ⟨φ, _, D.zero, D.rad_ex he, fun a b c d h hi ht ↦ D.tim_ex he h hi ht⟩

end H3

end

noncomputable section

open Set Filter Topology ShiEstimate
open scoped ContDiff

namespace H3

section Tame

variable {ι : Type} [Fintype ι] {A : Type} [CommRing A] [Algebra ℝ A] (D : Frame ι A)

def Tame : Subalgebra ℝ A := Algebra.adjoin ℝ {f | ∃ m, f ∈ D.W m}

theorem tameW {m : ℕ} {f : A} (h : f ∈ D.W m) : f ∈ Tame D := Algebra.subset_adjoin ⟨m, h⟩

theorem tameD (Y : Derivation ℝ A A) (h : ∀ m, ∀ f ∈ D.W m, Y f ∈ Tame D) {f : A}
    (hf : f ∈ Tame D) : Y f ∈ Tame D := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨m, hm⟩ := hx; exact h m x hm
  | algebraMap r => rw [Y.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Y.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem tameX (i : ι) {f : A} (hf : f ∈ Tame D) : D.X i f ∈ Tame D :=
  tameD D _ (fun _ _ h ↦ tameW D (D.X_mem i h)) hf

theorem tameV (i j : ι) {f : A} (hf : f ∈ Tame D) : D.V i j f ∈ Tame D :=
  tameD D _ (fun _ _ h ↦ tameW D (D.V_mem i j h)) hf

theorem tameT {f : A} (hf : f ∈ Tame D) : D.T f ∈ Tame D :=
  tameD D _ (fun m f hf ↦ by
    have h1 : D.T f = D.L f + ∑ i, D.X i (D.X i f) := by simp [Frame.L]
    rw [h1]
    refine add_mem ?_ (sum_mem fun i _ ↦ tameW D (D.X_mem i (D.X_mem i hf)))
    have h3 : D.Q m ≤ Subalgebra.toSubmodule (Tame D) := Submodule.span_le.mpr (by
      rintro _ ⟨i, j, _, f, hf, g, hg, rfl⟩
      exact (Tame D).mul_mem (tameW D hf) (tameW D hg))
    exact h3 (D.heat_mem m hf)) hf

theorem tame_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (K : ℝ) {τ₀ : ℝ} (h0 : 0 < τ₀) {f : A}
    (hf : f ∈ Tame D) : ∃ C : ℝ, ∀ σ : Set (Frame.Val A), D.Bounds K a b σ →
      ∀ z ∈ σ, τ₀ ≤ z D.τ → |z f| ≤ C := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨C, hC, hs⟩ := D.shi m a b ha hb
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      refine ⟨Real.sqrt (C * K ^ 2 / τ₀ ^ m), fun σ hσ z hz ht ↦ Real.abs_le_sqrt ?_⟩
      rw [le_div_iff₀ (pow_pos h0 m)]
      calc _ ≤ z (D.energy m) * τ₀ ^ m :=
            mul_le_mul_of_nonneg_right (D.jet_sq_le m w z) (pow_pos h0 m).le
        _ ≤ z (D.energy m) * z D.τ ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le ht m) (D.energy_nonneg m z)
        _ = z D.τ ^ m * z (D.energy m) := mul_comm _ _
        _ ≤ _ := hs K σ hσ z hz
    | zero => exact ⟨0, fun σ _ z _ _ ↦ by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨c', hc'⟩ := hy
      refine ⟨c + c', fun σ hσ z hz ht ↦ ?_⟩
      rw [map_add]
      exact (abs_add_le _ _).trans (add_le_add (hc σ hσ z hz ht) (hc' σ hσ z hz ht))
    | smul r x _ hx =>
      obtain ⟨c, hc⟩ := hx
      refine ⟨|r| * c, fun σ hσ z hz ht ↦ ?_⟩
      rw [map_smul, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hc σ hσ z hz ht) (abs_nonneg _)
  | algebraMap r => exact ⟨|r|, fun σ _ z _ _ ↦ by rw [AlgHom.commutes]; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨c', hc'⟩ := hy
    refine ⟨c + c', fun σ hσ z hz ht ↦ ?_⟩
    rw [map_add]
    exact (abs_add_le _ _).trans (add_le_add (hc σ hσ z hz ht) (hc' σ hσ z hz ht))
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨c', hc'⟩ := hy
    refine ⟨|c| * |c'|, fun σ hσ z hz ht ↦ ?_⟩
    rw [map_mul, abs_mul]
    exact mul_le_mul ((hc σ hσ z hz ht).trans (le_abs_self _))
      ((hc' σ hσ z hz ht).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)

end Tame

end H3

end

noncomputable section

open Set Filter Topology ShiEstimate ShiEstimate.Patch
open scoped ContDiff

namespace H3

open ShiEstimate.Fields

section Var

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Fields E}

theorem dcurve {z : Y → Z E} {α : Y → E} {β : Y → Lin E} {p : Y} (hz : ContDiffAt ℝ ∞ z p)
    (hg : D.Good (z p)) (hα : ContDiffAt ℝ ∞ α p) (hβ : ContDiffAt ℝ ∞ β p) (v : Y) :
    fderiv ℝ (fun q ↦ D.X (α q) (z q) + V (β q) (z q)) p v =
      D.X (fderiv ℝ α p v) (z p) + V (fderiv ℝ β p v) (z p) +
      (fderiv ℝ (D.X (α p)) (z p) (fderiv ℝ z p v) +
        fderiv ℝ (V (β p)) (z p) (fderiv ℝ z p v)) := by
  have hx : ContDiffAt ℝ ∞ (fun q ↦ D.xL (z q)) p := hg.xL_smooth.comp p hz
  have hv : ContDiffAt ℝ ∞ (fun q ↦ vL (z q)) p := (vL_smooth (z := z p)).comp p hz
  have h1 : fderiv ℝ (fun q ↦ D.xL (z q) (α q)) p v =
      D.X (fderiv ℝ α p v) (z p) + fderiv ℝ (D.X (α p)) (z p) (fderiv ℝ z p v) := by
    rw [da (df hx) (df hα), ← dac (df hx) (α p) v]
    exact congrArg _ (dcomp (df (hg.x (α p))) (df hz) v)
  have h2 : fderiv ℝ (fun q ↦ vL (z q) (β q)) p v =
      V (fderiv ℝ β p v) (z p) + fderiv ℝ (V (β p)) (z p) (fderiv ℝ z p v) := by
    rw [da (df hv) (df hβ), ← dac (df hv) (β p) v]
    exact congrArg _ (dcomp (df (smoothV (β p))) (df hz) v)
  have h3 : (fun q ↦ D.X (α q) (z q) + V (β q) (z q)) =
      fun q ↦ D.xL (z q) (α q) + vL (z q) (β q) := rfl
  rw [h3, fderiv_fun_add (df (hx.clm_apply hα)) (df (hv.clm_apply hβ)),
    ContinuousLinearMap.add_apply, h1, h2]
  abel

theorem X_add (z : Z E) (u v : E) : D.X (u + v) z = D.X u z + D.X v z := (D.xL z).map_add u v
theorem X_neg (z : Z E) (u : E) : D.X (-u) z = -D.X u z := (D.xL z).map_neg u
theorem V_add (z : Z E) (u v : Lin E) : V (u + v) z = V u z + V v z := (vL z).map_add u v
theorem V_neg (z : Z E) (u : Lin E) : V (-u) z = -V u z := (vL z).map_neg u
theorem V_zero (z : Z E) : V (0 : Lin E) z = 0 := (vL z).map_zero

theorem var_rad {z : E → Z E} {α : E → E} {β : E → Lin E} {u w : E} (hz : ContDiffAt ℝ ∞ z u)
    (hg : D.Good (z u)) (hα : ContDiffAt ℝ ∞ α u) (hβ : ContDiffAt ℝ ∞ β u)
    (hr : ∀ᶠ q in 𝓝 u, fderiv ℝ z q q = D.X q (z q))
    (hw : ∀ᶠ q in 𝓝 u, fderiv ℝ z q w = D.X (α q) (z q) + V (β q) (z q)) :
    fderiv ℝ α u u + α u = w + β u u ∧ fderiv ℝ β u u + β u = D.R (α u) u (z u) := by
  have h1 : fderiv ℝ (fderiv ℝ z) u u w = _ :=
    ((dac (df (smoothD hz)) w u).symm.trans (by rw [EventuallyEq.fderiv_eq hw])).trans
      (dcurve hz hg hα hβ u)
  have hr' : (fun q ↦ fderiv ℝ z q q) =ᶠ[𝓝 u]
      fun q ↦ D.X (id q) (z q) + V ((fun _ ↦ (0 : Lin E)) q) (z q) := by
    filter_upwards [hr] with q hq
    rw [hq, V_zero, add_zero, id]
  have h2 : fderiv ℝ z u w + fderiv ℝ (fderiv ℝ z) u w u = _ :=
    ((dai (df (smoothD hz)) w).symm.trans (by rw [EventuallyEq.fderiv_eq hr'])).trans
      (dcurve hz hg contDiffAt_id contDiffAt_const w)
  rw [dsymm hz, hw.self_of_nhds] at h2
  rw [hr.self_of_nhds] at h1
  simp only [fderiv_id, ContinuousLinearMap.id_apply, id, fderiv_fun_const, Pi.zero_apply,
    ContinuousLinearMap.zero_apply, dV, V_zero, add_zero] at h1 h2
  have hb := hg.xx (α u) u
  have hv := hg.vx (β u) u
  simp only [Br, dV] at hb hv
  refine hg.split ?_
  rw [X_add, X_add, V_add, ← hb, ← hv]
  rw [h1, map_add] at h2
  rw [← sub_eq_zero] at h2 ⊢
  rw [← h2]
  abel

theorem var_time {z : Y → Z E} {α : Y → E} {β : Y → Lin E} {p τ w : Y} (hz : ContDiffAt ℝ ∞ z p)
    (hg : D.Good (z p)) (hα : ContDiffAt ℝ ∞ α p) (hβ : ContDiffAt ℝ ∞ β p)
    (ht : ∀ᶠ q in 𝓝 p, fderiv ℝ z q τ = D.T (z q))
    (hw : ∀ᶠ q in 𝓝 p, fderiv ℝ z q w = D.X (α q) (z q) + V (β q) (z q)) :
    fderiv ℝ α p τ = -D.s (α p) (z p) ∧ fderiv ℝ β p τ = -D.P (α p) (z p) := by
  have h1 : fderiv ℝ (fderiv ℝ z) p τ w = _ :=
    ((dac (df (smoothD hz)) w τ).symm.trans (by rw [EventuallyEq.fderiv_eq hw])).trans
      (dcurve hz hg hα hβ τ)
  have h2 : fderiv ℝ (fderiv ℝ z) p w τ = fderiv ℝ D.T (z p) (fderiv ℝ z p w) :=
    ((dac (df (smoothD hz)) τ w).symm.trans (by rw [EventuallyEq.fderiv_eq ht])).trans
      (dcomp (df hg.t) (df hz) w)
  rw [dsymm hz, hw.self_of_nhds] at h2
  rw [ht.self_of_nhds] at h1
  have hb := hg.tx (α p)
  have hv := hg.vt (β p)
  simp only [Br, dV] at hb hv h1
  refine hg.split ?_
  rw [X_neg, V_neg]
  rw [h1, map_add] at h2
  rw [← neg_add, ← hb, eq_neg_iff_add_eq_zero]
  rw [sub_eq_zero] at hv
  rw [hv, ← sub_eq_zero] at h2
  rw [← h2]
  abel

theorem curve_split {y : Y → ℝ × E} {U : Y → Lin E} {q w : Y} {w' : E}
    (hy : DifferentiableAt ℝ y q) (hU : DifferentiableAt ℝ U q)
    (hi : (U q).IsInvertible) (hw : fderiv ℝ y q w = (0, w')) :
    fderiv ℝ (fun q ↦ (y q, U q)) q w = D.X ((U q).inverse w') (y q, U q) +
      V ((U q).inverse.comp (fderiv ℝ U q w + (D.C (y q) w').comp (U q))) (y q, U q) := by
  have h1 : U q ((U q).inverse w') = w' := hi.self_apply_inverse w'
  rw [dprod hy hU, hw]
  refine Prod.ext ?_ ?_
  · simp [Fields.X, V, h1]
  · simp only [Fields.X, V, h1, Prod.snd_add]
    ext x
    simp [hi.self_apply_inverse]

theorem skew_of {B : Family E} {z : Y → Z E} {p w : Y} {a : E} {b : Lin E}
    (hv : Valid B (z p).1) (hz : DifferentiableAt ℝ z p)
    (ho : ∀ᶠ q in 𝓝 p, ON (B (z q).1) (z q).2)
    (hw : fderiv ℝ z p w = (fld B).X a (z p) + V b (z p)) : Skew b := by
  have h1 : (fun q ↦ gram B (z q)) =ᶠ[𝓝 p] fun _ ↦ (innerSL ℝ : Bil E) := by
    filter_upwards [ho] with q hq using gram_on.mpr hq
  have h2 := dcomp (df hv.g) hz w
  rw [EventuallyEq.fderiv_eq h1] at h2
  refine (hv.dgv ho.self_of_nhds b).mp ?_
  have h3 : V b (z p) = fderiv ℝ z p w - (fld B).X a (z p) := by rw [hw]; abel
  have h4 : fderiv ℝ (gram B) (z p) (fderiv ℝ z p w) = 0 := by rw [← h2]; simp
  rw [h3, map_sub, h4, hv.dgx]
  exact sub_self (0 : Bil E)

theorem hat_deriv {p : Patch E} {z : Y → Z E} {x v : Y} (hz : DifferentiableAt ℝ z x)
    (hp : z x ∈ p.P) (f : A E) {θ : ℝ} {a : E} {b : Lin E} (hb : Skew b)
    (hv : fderiv ℝ z x v = θ • p.D.T (z x) + p.D.X a (z x) + V b (z x)) :
    fderiv ℝ (fun q ↦ p.rep f (z q)) x v = θ * p.rep ((time E).op f) (z x) +
      ∑ i : Ix E, co (e i) a * p.rep ((hor (e i)).op f) (z x) +
      ∑ i : Ix E, ∑ j : Ix E, co (e j) (b (e i)) * p.rep (turn (e i) (e j) f) (z x) := by
  rw [dcomp (df (rep_sm f hp)) hz, hv, map_add, map_add, map_smul, decompX hp, decompV hp f hb,
    rep_eq _ hp, smul_eq_mul]
  simp only [rep_eq _ hp]
  rfl

theorem PL {z : Z E} (h : D.Good z) : ∃ L : E →ₗ[ℝ] Lin E, ∀ u, L u = D.P u z := by
  have hx := df h.xL_smooth
  let L : E →L[ℝ] Lin E := (ContinuousLinearMap.compL ℝ E E E z.2.inverse).comp
    (((ContinuousLinearMap.snd ℝ (ℝ × E) (Lin E)).comp
      ((fderiv ℝ D.xL z (D.T z)) - (fderiv ℝ D.T z).comp (D.xL z))) -
      (ContinuousLinearMap.snd ℝ (ℝ × E) (Lin E)).comp ((D.xL z).comp
        (z.2.inverse.comp ((D.J z.1).comp z.2))))
  refine ⟨L.toLinearMap, fun u ↦ ?_⟩
  have h1 : fderiv ℝ (D.X u) z (D.T z) = fderiv ℝ D.xL z (D.T z) u := dac hx u _
  simp only [L, Fields.P, Br, h1, Fields.s]
  rfl

end Var

end H3

end

noncomputable section

open Set Filter Topology ShiEstimate ShiEstimate.Patch
open scoped ContDiff

namespace H3

open ShiEstimate.Fields

section BdMore

variable {ι : Type} {X Y Z V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {S : ι → Set X} {m : ℕ}

theorem Bd.cst (c : Y) : Bd m S (fun _ _ ↦ c) := Bd.const (C := ‖c‖) fun _ ↦ le_rfl

theorem Bd.sum {κ : Type} (s : Finset κ) {f : κ → ι → X → Y} (h : ∀ k ∈ s, Bd m S (f k)) :
    Bd m S (fun i x ↦ ∑ k ∈ s, f k i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bd.cst (m := m) (S := S) (0 : Y)
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem Bd.smulR {c : ι → X → ℝ} {f : ι → X → Y} (hc : Bd m S c) (hf : Bd m S f) :
    Bd m S (fun i x ↦ c i x • f i x) := Bd.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hc hf

theorem Bd.ofApply [FiniteDimensional ℝ Y] {F : ι → X → Y →L[ℝ] Z}
    (h : ∀ v, Bd m S (fun i x ↦ F i x v)) : Bd m S F := by
  let b := Module.finBasis ℝ Y
  have he : F = fun i x ↦ ∑ j, (ContinuousLinearMap.smulRightL ℝ Y Z
      (LinearMap.toContinuousLinearMap (b.coord j))) (F i x (b j)) := by
    funext i x
    ext v
    have h1 := congrArg (F i x) (b.sum_repr v)
    rw [map_sum] at h1
    rw [← h1]
    simp [ContinuousLinearMap.sum_apply, -Module.Basis.sum_repr]
  rw [he]
  exact Bd.sum _ fun j _ ↦ (h (b j)).clm _

end BdMore

abbrev QQ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Lin E × (E →L[ℝ] Lin E)

section Inst

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

instance triN : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] Lin E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := E →L[ℝ] Lin E)

instance triS : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] Lin E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := E →L[ℝ] Lin E)

instance qqN : NormedAddCommGroup (QQ E →L[ℝ] QQ E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := QQ E) (F := QQ E)

instance qqS : NormedSpace ℝ (QQ E →L[ℝ] QQ E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (E := QQ E) (F := QQ E)

end Inst

section Coef
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : Fields E} {p : Patch E} {z : Z E}

def bB (D : Fields E) (x : ℝ × E) (U : Lin E) (T : E →L[ℝ] Lin E) : E →L[ℝ] Lin E :=
  ((ContinuousLinearMap.compL ℝ E E E) U.inverse).comp
    (T + ((ContinuousLinearMap.compL ℝ E E E).flip U).comp (D.C x))

def RR (D : Fields E) (z : Z E) : E →L[ℝ] E →L[ℝ] Lin E :=
  ∑ i : Ix E, ∑ j : Ix E, (co (e i)).smulRight ((co (e j)).smulRight (D.R (e i) (e j) z))

theorem RR_apply (hz : z ∈ p.P) (u v : E) : RR p.D z u v = p.D.R u v z := by
  rw [expandR1 hz u v]
  simp only [RR, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.smul_sum, ← expandR2 hz (e i) v]

def SS (D : Fields E) (z : Z E) : Lin E := z.2.inverse.comp ((D.J z.1).comp z.2)

theorem SS_apply (u : E) : SS D z u = D.s u z := rfl

def PP (D : Fields E) (z : Z E) : E →L[ℝ] Lin E :=
  ∑ i : Ix E, (co (e i)).smulRight (D.P (e i) z)

theorem PP_apply (h : D.Good z) (u : E) : PP D z u = D.P u z := by
  obtain ⟨L, hL⟩ := PL h
  simp only [PP, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, ← hL]
  exact (expandMap L u).symm

def NN (R : E →L[ℝ] E →L[ℝ] Lin E) (u : E) : QQ E →L[ℝ] QQ E := LinearMap.toContinuousLinearMap
  { toFun := fun q ↦ (q.2.flip u, (R.flip u).comp q.1)
    map_add' := fun q q' ↦ by
      refine Prod.ext ?_ ?_
      · ext; simp
      · ext; simp
    map_smul' := fun c q ↦ by
      refine Prod.ext ?_ ?_
      · ext; simp
      · ext; simp }

theorem NN_apply (R : E →L[ℝ] E →L[ℝ] Lin E) (u : E) (q : QQ E) :
    NN R u q = (q.2.flip u, (R.flip u).comp q.1) := rfl

theorem NN_norm (R : E →L[ℝ] E →L[ℝ] Lin E) (u : E) : ‖NN R u‖ ≤ max 1 ‖R‖ * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q ↦ ?_
  rw [NN_apply, Prod.norm_def]
  have h1 : ‖q.2.flip u‖ ≤ ‖q.2‖ * ‖u‖ := by
    simpa using q.2.flip.le_opNorm u
  have h2 : ‖(R.flip u).comp q.1‖ ≤ ‖R‖ * ‖u‖ * ‖q.1‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa using R.flip.le_opNorm u) (norm_nonneg _))
  have h3 : ‖q.2‖ ≤ ‖q‖ := norm_snd_le q
  have h4 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
  have h5 : 0 ≤ ‖q‖ := (norm_nonneg _).trans h4
  refine max_le (h1.trans ?_) (h2.trans ?_)
  · calc ‖q.2‖ * ‖u‖ ≤ ‖q‖ * ‖u‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ = 1 * ‖u‖ * ‖q‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (norm_nonneg _)) h5
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) h4
      (norm_nonneg _) (by positivity)

def MM (S : Lin E) (P : E →L[ℝ] Lin E) : QQ E →L[ℝ] QQ E := LinearMap.toContinuousLinearMap
  { toFun := fun q ↦ (-(S.comp q.1), -(P.comp q.1))
    map_add' := fun q q' ↦ by
      refine Prod.ext ?_ ?_
      · ext; simp [add_comm]
      · ext; simp [add_comm]
    map_smul' := fun c q ↦ by
      refine Prod.ext ?_ ?_
      · ext; simp
      · ext; simp }

theorem MM_apply (S : Lin E) (P : E →L[ℝ] Lin E) (q : QQ E) :
    MM S P q = (-(S.comp q.1), -(P.comp q.1)) := rfl

theorem RR_coef (hz : z ∈ p.P) : RR p.D z = ∑ i : Ix E, ∑ j : Ix E, ∑ k : Ix E, ∑ l : Ix E,
    p.rep (r (e i) (e j) (e k) (e l)) z •
      (co (e i)).smulRight ((co (e j)).smulRight (mat (e k) (e l))) := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [← expandMat (p.D.R (e i) (e j) z)]
  ext u v w
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, Finset.smul_sum, rep_eq _ hz, ev_r]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [smul_smul]
  congr 1
  ring

theorem SS_coef (hz : z ∈ p.P) : SS p.D z = ∑ i : Ix E, ∑ j : Ix E,
    p.rep (S (e i) (e j)) z • mat (e i) (e j) := by
  conv_lhs => rw [← expandMat (SS p.D z)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rep_eq _ hz, ev_s, SS_apply]

theorem PP_coef (hz : z ∈ p.P) : PP p.D z = ∑ i : Ix E, ∑ j : Ix E, ∑ k : Ix E,
    p.rep (Pcomp (e i) (e j) (e k)) z • (co (e i)).smulRight (mat (e j) (e k)) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← expandMat (p.D.P (e i) z)]
  ext u w
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, Finset.smul_sum, rep_eq _ hz, ev_p]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [smul_smul]
  congr 1
  ring

end Coef

end H3

end

noncomputable section

open Set Filter Topology ShiEstimate ShiEstimate.Patch
open scoped ContDiff

namespace H3

open ShiEstimate.Fields

section Hat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {p : ι → Patch E} {z : ι → Y → Z E} {S : ι → Set Y} {m : ℕ}

theorem hat_succ {θ : Y →L[ℝ] ℝ}
    {α : ι → Y → Y →L[ℝ] E} {β : ι → Y → Y →L[ℝ] Lin E}
    (hz : ∀ i, ∀ x ∈ S i, ContDiffAt ℝ ∞ (z i) x)
    (hp : ∀ i, ∀ x ∈ S i, ∀ᶠ y in 𝓝 x, z i y ∈ (p i).P ∧ (∀ v, Skew (β i y v)) ∧
      ∀ v, fderiv ℝ (z i) y v = θ v • (p i).D.T (z i y) + (p i).D.X (α i y v) (z i y) +
        V (β i y v) (z i y))
    (h : ∀ f ∈ Tame (frame E), Bd m S (fun i y ↦ (p i).rep f (z i y)))
    (hα : Bd m S α) (hβ : Bd m S β) :
    ∀ f ∈ Tame (frame E), Bd (m + 1) S (fun i y ↦ (p i).rep f (z i y)) := by
  intro f hf
  refine Bd.succ_iff.mpr ⟨(h f hf).mono (Nat.zero_le m), Bd.ofApply fun v ↦ ?_⟩
  have h1 : Bd m S (fun i y ↦ θ v • (p i).rep ((time E).op f) (z i y) +
      ∑ k : Ix E, co (e k) (α i y v) • (p i).rep ((hor (e k)).op f) (z i y) +
      ∑ k : Ix E, ∑ l : Ix E, co (e l) (β i y v (e k)) •
        (p i).rep (turn (e k) (e l) f) (z i y)) := by
    refine ((Bd.smulR (Bd.cst (θ v)) (h _ (tameT (frame E) hf))).add
      (Bd.sum _ fun k _ ↦ ?_)).add (Bd.sum _ fun k _ ↦ Bd.sum _ fun l _ ↦ ?_)
    · exact Bd.smulR ((hα.clm (ContinuousLinearMap.apply ℝ E v)).clm (co (e k)))
        (h _ (tameX (frame E) k hf))
    · exact Bd.smulR (((hβ.clm (ContinuousLinearMap.apply ℝ (Lin E) v)).clm
        (ContinuousLinearMap.apply ℝ E (e k))).clm (co (e l))) (h _ (tameV (frame E) k l hf))
  refine h1.congr fun i x hx ↦ ?_
  filter_upwards [hp i x hx, evN 1 (hz i x hx)] with y hy hd
  exact hat_deriv (hd.differentiableAt (by simp)) hy.1 f (hy.2.1 v) (hy.2.2 v)

theorem RR_bd (hp : ∀ i, ∀ x ∈ S i, ∀ᶠ y in 𝓝 x, z i y ∈ (p i).P)
    (h : ∀ f ∈ Tame (frame E), Bd m S (fun i y ↦ (p i).rep f (z i y))) :
    Bd m S (fun i y ↦ RR (p i).D (z i y)) := by
  have h1 : Bd m S (fun i y ↦ ∑ a : Ix E, ∑ b : Ix E, ∑ c : Ix E, ∑ d : Ix E,
      (p i).rep (r (e a) (e b) (e c) (e d)) (z i y) •
        (co (e a)).smulRight ((co (e b)).smulRight (mat (e c) (e d)))) :=
    Bd.sum _ fun a _ ↦ Bd.sum _ fun b _ ↦ Bd.sum _ fun c _ ↦ Bd.sum _ fun d _ ↦
      Bd.smulR (h _ (tameW _ ((frame E).r_mem a b c d))) (Bd.cst _)
  refine h1.congr fun i x hx ↦ ?_
  filter_upwards [hp i x hx] with y hy using RR_coef hy

theorem SS_bd (hp : ∀ i, ∀ x ∈ S i, ∀ᶠ y in 𝓝 x, z i y ∈ (p i).P)
    (h : ∀ f ∈ Tame (frame E), Bd m S (fun i y ↦ (p i).rep f (z i y))) :
    Bd m S (fun i y ↦ SS (p i).D (z i y)) := by
  have h1 : Bd m S (fun i y ↦ ∑ a : Ix E, ∑ b : Ix E,
      (p i).rep (Patch.S (e a) (e b)) (z i y) • mat (e a) (e b)) :=
    Bd.sum _ fun a _ ↦ Bd.sum _ fun b _ ↦
      Bd.smulR (h _ (tameW _ ((frame E).s_mem a b))) (Bd.cst _)
  refine h1.congr fun i x hx ↦ ?_
  filter_upwards [hp i x hx] with y hy using SS_coef hy

theorem PP_bd (hp : ∀ i, ∀ x ∈ S i, ∀ᶠ y in 𝓝 x, z i y ∈ (p i).P)
    (h : ∀ f ∈ Tame (frame E), Bd m S (fun i y ↦ (p i).rep f (z i y))) :
    Bd m S (fun i y ↦ PP (p i).D (z i y)) := by
  have h1 : Bd m S (fun i y ↦ ∑ a : Ix E, ∑ b : Ix E, ∑ c : Ix E,
      (p i).rep (Pcomp (e a) (e b) (e c)) (z i y) • (co (e a)).smulRight (mat (e b) (e c))) :=
    Bd.sum _ fun a _ ↦ Bd.sum _ fun b _ ↦ Bd.sum _ fun c _ ↦
      Bd.smulR (h _ (tameW _ ((frame E).p_mem a b c))) (Bd.cst _)
  refine h1.congr fun i x hx ↦ ?_
  filter_upwards [hp i x hx] with y hy using PP_coef hy

end Hat

section RadT

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure RadAt (p : Patch E) (t₀ : ℝ) (U : E → Lin E) (u : E) : Prop where
  mem : ((t₀, u), U u) ∈ p.P
  sm : ContDiffAt ℝ ∞ U u
  par : fderiv ℝ U u u = -((p.D.C (t₀, u) u).comp (U u))
  fix : U u u = u
  skew : ∀ w, Skew (bB p.D (t₀, u) (U u) (fderiv ℝ U u) w)

def qR (D : Fields E) (t₀ : ℝ) (U : E → Lin E) (u : E) : QQ E :=
  ((U u).inverse, bB D (t₀, u) (U u) (fderiv ℝ U u))

theorem clm_cd {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : Y →L[ℝ] Z) {f : X → Y} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun y ↦ L (f y)) x :=
  L.contDiff.contDiffAt.comp x hf

theorem bB_sm {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Fields E}
    {y : Y → ℝ × E} {U : Y → Lin E} {T : Y → E →L[ℝ] Lin E} {x : Y}
    (hc : ContDiffAt ℝ ∞ D.C (y x)) (hy : ContDiffAt ℝ ∞ y x) (hU : ContDiffAt ℝ ∞ U x)
    (hi : (U x).IsInvertible) (hT : ContDiffAt ℝ ∞ T x) :
    ContDiffAt ℝ ∞ (fun q ↦ (U q).inverse) x ∧
      ContDiffAt ℝ ∞ (fun q ↦ bB D (y q) (U q) (T q)) x := by
  have ha : ContDiffAt ℝ ∞ (fun q ↦ (U q).inverse) x := hi.contDiffAt_map_inverse.comp x hU
  refine ⟨ha, ?_⟩
  letI : NormedAddCommGroup (Lin E →L[ℝ] Lin E) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Lin E) (F := Lin E)
  letI : NormedSpace ℝ (Lin E →L[ℝ] Lin E) :=
    ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Lin E) (F := Lin E)
  have h1 : ContDiffAt ℝ ∞ (fun q ↦ ContinuousLinearMap.compL ℝ E E E (U q).inverse) x :=
    clm_cd (Y := Lin E) (Z := Lin E →L[ℝ] Lin E) (ContinuousLinearMap.compL ℝ E E E) ha
  have h2 : ContDiffAt ℝ ∞ (fun q ↦ (ContinuousLinearMap.compL ℝ E E E).flip (U q)) x :=
    clm_cd (Y := Lin E) (Z := Lin E →L[ℝ] Lin E) (ContinuousLinearMap.compL ℝ E E E).flip hU
  have h3 : ContDiffAt ℝ ∞ (fun q ↦ D.C (y q)) x := hc.comp x hy
  exact h1.clm_comp (hT.add (h2.clm_comp h3))

theorem rad_curve {p : Patch E} {t₀ : ℝ} {U : E → Lin E} {q : E} (h : RadAt p t₀ U q) :
    fderiv ℝ (fun q ↦ ((t₀, q), U q)) q q = p.D.X q ((t₀, q), U q) ∧
    ∀ w, fderiv ℝ (fun q ↦ ((t₀, q), U q)) q w = p.D.X ((qR p.D t₀ U q).1 w) ((t₀, q), U q) +
      V ((qR p.D t₀ U q).2 w) ((t₀, q), U q) := by
  have hy : DifferentiableAt ℝ (fun q : E ↦ (t₀, q)) q :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hy' (w : E) : fderiv ℝ (fun q : E ↦ (t₀, q)) q w = (0, w) := by
    have h1 : HasFDerivAt (fun q : E ↦ (t₀, q))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) q :=
      (hasFDerivAt_const t₀ q).prodMk (hasFDerivAt_id q)
    rw [h1.fderiv]
    rfl
  refine ⟨?_, fun w ↦ curve_split hy (df h.sm) (p.good h.mem).inv (hy' w)⟩
  rw [dprod hy (df h.sm), hy', h.par]
  simp only [Fields.X, h.fix]

theorem rad_eq {p : Patch E} {t₀ : ℝ} {U : E → Lin E} {u : E}
    (h : ∀ᶠ q in 𝓝 u, RadAt p t₀ U q) : ContDiffAt ℝ ∞ (qR p.D t₀ U) u ∧
      fderiv ℝ (qR p.D t₀ U) u u + qR p.D t₀ U u =
        NN (RR p.D ((t₀, u), U u)) u (qR p.D t₀ U u) + ((1 : Lin E), 0) := by
  have h0 := h.self_of_nhds
  have hg := p.good h0.mem
  have hy : ContDiffAt ℝ ∞ (fun q : E ↦ (t₀, q)) u := contDiffAt_const.prodMk contDiffAt_id
  obtain ⟨ha, hb⟩ := bB_sm (D := p.D) (y := fun q ↦ (t₀, q)) hg.c hy h0.sm hg.inv (smoothD h0.sm)
  refine ⟨ha.prodMk hb, ?_⟩
  have hv (w : E) := var_rad (D := p.D) (z := fun q ↦ ((t₀, q), U q))
    (α := fun q ↦ (qR p.D t₀ U q).1 w) (β := fun q ↦ (qR p.D t₀ U q).2 w) (u := u) (w := w)
    (hy.prodMk h0.sm) hg (ha.clm_apply contDiffAt_const) (hb.clm_apply contDiffAt_const)
    (h.mono fun q hq ↦ (rad_curve hq).1) (h.mono fun q hq ↦ (rad_curve hq).2 w)
  have h1 : fderiv ℝ (qR p.D t₀ U) u u = (fderiv ℝ (fun q ↦ (U q).inverse) u u,
      fderiv ℝ (fun q ↦ bB p.D (t₀, q) (U q) (fderiv ℝ U q)) u u) := dprod (df ha) (df hb) u
  rw [h1, NN_apply]
  refine Prod.ext ?_ ?_
  · ext w
    have h2 := (hv w).1
    have h3 := dac (df ha) w u
    change fderiv ℝ (fun q ↦ (U q).inverse w) u u + (U u).inverse w = _ at h2
    rw [h3] at h2
    change fderiv ℝ (fun q ↦ (U q).inverse) u u w + (U u).inverse w =
      (qR p.D t₀ U u).2 w u + w
    rw [h2, add_comm]
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    have h2 := (hv w).2
    have h3 := dac (df hb) w u
    change fderiv ℝ (fun q ↦ bB p.D (t₀, q) (U q) (fderiv ℝ U q) w) u u +
      bB p.D (t₀, u) (U u) (fderiv ℝ U u) w = _ at h2
    rw [h3] at h2
    change fderiv ℝ (fun q ↦ bB p.D (t₀, q) (U q) (fderiv ℝ U q)) u u w +
      bB p.D (t₀, u) (U u) (fderiv ℝ U u) w =
        RR p.D ((t₀, u), U u) ((qR p.D t₀ U u).1 w) u + (0 : Lin E)
    rw [h2, RR_apply h0.mem, add_zero]

structure TimAt (p : Patch E) (W : ℝ × E → Lin E) (x : ℝ × E) : Prop where
  mem : (x, W x) ∈ p.P
  sm : ContDiffAt ℝ ∞ W x
  par : fderiv ℝ W x (1, 0) = (p.D.J x).comp (W x)
  skew : ∀ w, Skew (bB p.D x (W x) ((fderiv ℝ W x).comp (ContinuousLinearMap.inr ℝ ℝ E)) w)

def qT (D : Fields E) (W : ℝ × E → Lin E) (x : ℝ × E) : QQ E :=
  ((W x).inverse, bB D x (W x) ((fderiv ℝ W x).comp (ContinuousLinearMap.inr ℝ ℝ E)))

theorem tim_curve {p : Patch E} {W : ℝ × E → Lin E} {q : ℝ × E} (h : TimAt p W q) :
    fderiv ℝ (fun q ↦ (q, W q)) q (1, 0) = p.D.T (q, W q) ∧
    ∀ w, fderiv ℝ (fun q ↦ (q, W q)) q (0, w) = p.D.X ((qT p.D W q).1 w) (q, W q) +
      V ((qT p.D W q).2 w) (q, W q) := by
  have hy : DifferentiableAt ℝ (fun q : ℝ × E ↦ q) q := differentiableAt_id
  have hy' (w : ℝ × E) : fderiv ℝ (fun q : ℝ × E ↦ q) q w = w := by simp
  refine ⟨?_, fun w ↦ curve_split hy (df h.sm) (p.good h.mem).inv (hy' (0, w))⟩
  rw [dprod hy (df h.sm), hy', h.par]
  rfl

theorem tim_full {p : Patch E} {W : ℝ × E → Lin E} {q : ℝ × E} (h : TimAt p W q) (v : ℝ × E) :
    fderiv ℝ (fun q ↦ (q, W q)) q v = v.1 • p.D.T (q, W q) +
      p.D.X ((qT p.D W q).1 v.2) (q, W q) + V ((qT p.D W q).2 v.2) (q, W q) := by
  have h1 : v = v.1 • ((1 : ℝ), (0 : E)) + (0, v.2) := by ext <;> simp
  conv_lhs => rw [h1, map_add, map_smul, (tim_curve h).1, (tim_curve h).2]
  rw [add_assoc]

theorem tim_eq {p : Patch E} {W : ℝ × E → Lin E} {x : ℝ × E}
    (h : ∀ᶠ q in 𝓝 x, TimAt p W q) : ContDiffAt ℝ ∞ (qT p.D W) x ∧
      fderiv ℝ (qT p.D W) x (1, 0) =
        MM (SS p.D (x, W x)) (PP p.D (x, W x)) (qT p.D W x) := by
  have h0 := h.self_of_nhds
  have hg := p.good h0.mem
  have hT : ContDiffAt ℝ ∞ (fun q ↦ (fderiv ℝ W q).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    (smoothD h0.sm).clm_comp contDiffAt_const
  obtain ⟨ha, hb⟩ := bB_sm (D := p.D) (y := fun q ↦ q) hg.c contDiffAt_id h0.sm hg.inv hT
  refine ⟨ha.prodMk hb, ?_⟩
  have hv (w : E) := var_time (D := p.D) (z := fun q ↦ (q, W q))
    (α := fun q ↦ (qT p.D W q).1 w) (β := fun q ↦ (qT p.D W q).2 w) (p := x)
    (τ := (1, 0)) (w := (0, w))
    (contDiffAt_id.prodMk h0.sm) hg (ha.clm_apply contDiffAt_const) (hb.clm_apply contDiffAt_const)
    (h.mono fun q hq ↦ (tim_curve hq).1) (h.mono fun q hq ↦ (tim_curve hq).2 w)
  have h1 : fderiv ℝ (qT p.D W) x (1, 0) = (fderiv ℝ (fun q ↦ (W q).inverse) x (1, 0),
      fderiv ℝ (fun q ↦ bB p.D q (W q) ((fderiv ℝ W q).comp (ContinuousLinearMap.inr ℝ ℝ E)))
        x (1, 0)) := dprod (df ha) (df hb) _
  rw [h1, MM_apply]
  refine Prod.ext ?_ ?_
  · ext w
    exact (dac (df ha) w _).symm.trans (hv w).1
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    refine (dac (df hb) w _).symm.trans ((hv w).2.trans ?_)
    change _ = -(PP p.D (x, W x) ((qT p.D W x).1 w))
    rw [PP_apply hg]

end RadT

end H3

end

noncomputable section

open Set Filter Topology ShiEstimate ShiEstimate.Patch
open scoped ContDiff

namespace H3

open ShiEstimate.Fields

section Est

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} {p : ι → Patch E} {t₀ r : ℝ}

theorem Bd.idBall (m : ℕ) :
    Bd m (fun _ : ι ↦ Metric.closedBall (0 : E) r) (fun _ u ↦ u) := by
  have h0 : Bd 0 (fun _ : ι ↦ Metric.closedBall (0 : E) r) (fun _ u ↦ u) :=
    Bd.zero_iff.mpr ⟨fun _ _ _ ↦ contDiffAt_id, r, fun _ x hx ↦ by simpa using hx⟩
  cases m with
  | zero => exact h0
  | succ m =>
    refine Bd.succ_iff.mpr ⟨h0, ?_⟩
    have h1 : (fun _ : ι ↦ fderiv ℝ (fun u : E ↦ u)) = fun _ _ ↦ ContinuousLinearMap.id ℝ E := by
      funext i x
      exact fderiv_id'
    rw [h1]
    exact Bd.cst _

theorem NN_bd {S : ι → Set E} {m : ℕ} {R : ι → E → E →L[ℝ] E →L[ℝ] Lin E} (hR : Bd m S R)
    (hi : Bd m S (fun _ u ↦ u)) : Bd m S (fun i u ↦ NN (R i u) u) := by
  have h1 (q : QQ E) : Bd m S (fun _ u ↦ q.2.flip u) :=
    Bd.ofApply fun w ↦ hi.clm (q.2 w)
  have h2 (q : QQ E) : Bd m S (fun i u ↦ ((R i u).flip u).comp q.1) := Bd.ofApply fun w ↦ ?_
  · have h3 (q : QQ E) : Bd m S (fun i u ↦ NN (R i u) u q) := (h1 q).prodMk (h2 q)
    exact Bd.ofApply (Y := QQ E) (Z := QQ E) (F := fun i u ↦ NN (R i u) u) h3
  · exact (hR.clm (ContinuousLinearMap.apply ℝ (E →L[ℝ] Lin E) (q.1 w))).app hi

theorem MM_bd {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : ι → Set Y} {m : ℕ}
    {A : ι → Y → Lin E} {B : ι → Y → E →L[ℝ] Lin E} (hA : Bd m S A) (hB : Bd m S B) :
    Bd m S (fun i u ↦ MM (A i u) (B i u)) := by
  have h1 (q : QQ E) : Bd m S (fun i u ↦ (A i u).comp q.1) :=
    Bd.ofApply fun w ↦ hA.clm (ContinuousLinearMap.apply ℝ E (q.1 w))
  have h2 (q : QQ E) : Bd m S (fun i u ↦ (B i u).comp q.1) :=
    Bd.ofApply fun w ↦ hB.clm (ContinuousLinearMap.apply ℝ (Lin E) (q.1 w))
  have h3 (q : QQ E) : Bd m S (fun i u ↦ MM (A i u) (B i u) q) := (h1 q).neg.prodMk (h2 q).neg
  exact Bd.ofApply (Y := QQ E) (Z := QQ E) (F := fun i u ↦ MM (A i u) (B i u)) h3

theorem rad_est {U : ι → E → Lin E} (hr : 0 ≤ r)
    (h : ∀ i, ∀ u ∈ Metric.closedBall (0 : E) r, ∀ᶠ q in 𝓝 u, RadAt (p i) t₀ (U i) q)
    (hf : ∀ f ∈ Tame (frame E), ∃ C : ℝ, ∀ i, ∀ u ∈ Metric.closedBall (0 : E) r,
      |(p i).rep f ((t₀, u), U i u)| ≤ C)
    (hN : ∀ i, ∀ u ∈ Metric.closedBall (0 : E) r,
      ‖NN (RR (p i).D ((t₀, u), U i u)) u‖ ≤ 1/2) (m : ℕ) :
    (∀ f ∈ Tame (frame E), Bd m (fun _ ↦ Metric.closedBall (0 : E) r)
      (fun i u ↦ (p i).rep f ((t₀, u), U i u))) ∧
    Bd m (fun _ ↦ Metric.closedBall (0 : E) r) (fun i u ↦ qR (p i).D t₀ (U i) u) := by
  have hz (i : ι) (x : E) (hx : x ∈ Metric.closedBall (0 : E) r) :
      ContDiffAt ℝ ∞ (fun u ↦ (((t₀, u), U i u) : Z E)) x :=
    (contDiffAt_const.prodMk contDiffAt_id).prodMk (h i x hx).self_of_nhds.sm
  have step (m : ℕ) (hm : ∀ f ∈ Tame (frame E), Bd m (fun _ : ι ↦ Metric.closedBall (0 : E) r)
      (fun i u ↦ (p i).rep f ((t₀, u), U i u))) :
      Bd m (fun _ ↦ Metric.closedBall (0 : E) r) (fun i u ↦ qR (p i).D t₀ (U i) u) := by
    have hR := RR_bd (z := fun i u ↦ (((t₀, u), U i u) : Z E))
      (fun i x hx ↦ (h i x hx).mono fun q hq ↦ hq.mem) hm
    refine Bd.radial hr m (N := fun i u ↦ NN (RR (p i).D ((t₀, u), U i u)) u)
      (h := fun _ _ ↦ ((1 : Lin E), 0)) 0 (fun i u hu ↦ (rad_eq (h i u hu)).1) hN ?_
      (NN_bd hR (Bd.idBall m)) (Bd.cst _)
    intro i u hu
    filter_upwards [(h i u hu).eventually_nhds] with q hq
    simpa using (rad_eq hq).2
  induction m with
  | zero =>
    have h0 : ∀ f ∈ Tame (frame E), Bd 0 (fun _ : ι ↦ Metric.closedBall (0 : E) r)
        (fun i u ↦ (p i).rep f ((t₀, u), U i u)) := fun f hF ↦
      Bd.zero_iff.mpr ⟨fun i x hx ↦ (rep_sm f (h i x hx).self_of_nhds.mem).comp x (hz i x hx),
        (hf f hF).imp fun C hC i x hx ↦ hC i x hx⟩
    exact ⟨h0, step 0 h0⟩
  | succ m ih =>
    have h1 := hat_succ (p := p) (z := fun i u ↦ (((t₀, u), U i u) : Z E)) (θ := 0)
      (α := fun i u ↦ (qR (p i).D t₀ (U i) u).1) (β := fun i u ↦ (qR (p i).D t₀ (U i) u).2)
      hz (fun i x hx ↦ (h i x hx).mono fun q hq ↦ ⟨hq.mem, hq.skew, fun v ↦ by
        rw [(rad_curve hq).2 v]
        simp⟩) ih.1 (ih.2.clm (ContinuousLinearMap.fst ℝ _ _))
        (ih.2.clm (ContinuousLinearMap.snd ℝ _ _))
    exact ⟨h1, step _ h1⟩

theorem tim_est {W : ι → ℝ × E → Lin E} {K : Set E} {J : Set ℝ} {R : ℝ} (ho : J.OrdConnected)
    (h0 : t₀ ∈ J) (hR : ∀ t ∈ J, |t - t₀| ≤ R)
    (h : ∀ i, ∀ x ∈ J ×ˢ K, ∀ᶠ q in 𝓝 x, TimAt (p i) (W i) q)
    (hf : ∀ f ∈ Tame (frame E), ∃ C : ℝ, ∀ i, ∀ x ∈ J ×ˢ K, |(p i).rep f (x, W i x)| ≤ C)
    (hi : ∀ m, Bd m (fun _ ↦ K) (fun i u ↦ qT (p i).D (W i) (t₀, u))) (m : ℕ) :
    (∀ f ∈ Tame (frame E), Bd m (fun _ ↦ J ×ˢ K) (fun i x ↦ (p i).rep f (x, W i x))) ∧
    Bd m (fun _ ↦ J ×ˢ K) (fun i x ↦ qT (p i).D (W i) x) := by
  have hz (i : ι) (x : ℝ × E) (hx : x ∈ J ×ˢ K) :
      ContDiffAt ℝ ∞ (fun u ↦ ((u, W i u) : Z E)) x :=
    contDiffAt_id.prodMk (h i x hx).self_of_nhds.sm
  have step (m : ℕ) (hm : ∀ f ∈ Tame (frame E), Bd m (fun _ : ι ↦ J ×ˢ K)
      (fun i x ↦ (p i).rep f (x, W i x))) :
      Bd m (fun _ ↦ J ×ˢ K) (fun i x ↦ qT (p i).D (W i) x) := by
    have hS := SS_bd (z := fun i u ↦ ((u, W i u) : Z E))
      (fun i x hx ↦ (h i x hx).mono fun q hq ↦ hq.mem) hm
    have hP := PP_bd (z := fun i u ↦ ((u, W i u) : Z E))
      (fun i x hx ↦ (h i x hx).mono fun q hq ↦ hq.mem) hm
    refine Bd.time ho h0 hR m
      (A := fun i x ↦ MM (SS (p i).D (x, W i x)) (PP (p i).D (x, W i x)))
      (h := fun _ _ ↦ 0) (fun i u hu ↦ (tim_eq (h i u hu)).1) ?_
      (MM_bd hS hP) (Bd.cst _) (hi m)
    intro i u hu
    filter_upwards [(h i u hu).eventually_nhds] with q hq
    rw [(tim_eq hq).2, add_zero]
  induction m with
  | zero =>
    have h0 : ∀ f ∈ Tame (frame E), Bd 0 (fun _ : ι ↦ J ×ˢ K)
        (fun i x ↦ (p i).rep f (x, W i x)) := fun f hF ↦
      Bd.zero_iff.mpr ⟨fun i x hx ↦ (rep_sm f (h i x hx).self_of_nhds.mem).comp x (hz i x hx),
        (hf f hF).imp fun C hC i x hx ↦ hC i x hx⟩
    exact ⟨h0, step 0 h0⟩
  | succ m ih =>
    have h1 := hat_succ (p := p) (z := fun i u ↦ ((u, W i u) : Z E))
      (θ := ContinuousLinearMap.fst ℝ ℝ E)
      (α := fun i u ↦ (qT (p i).D (W i) u).1.comp (ContinuousLinearMap.snd ℝ ℝ E))
      (β := fun i u ↦ (qT (p i).D (W i) u).2.comp (ContinuousLinearMap.snd ℝ ℝ E))
      hz (fun i x hx ↦ (h i x hx).mono fun q hq ↦ ⟨hq.mem, fun v ↦ hq.skew v.2, fun v ↦
        tim_full hq v⟩) ih.1 ((ih.2.clm (ContinuousLinearMap.fst ℝ _ _)).compL (Bd.cst _))
        ((ih.2.clm (ContinuousLinearMap.snd ℝ _ _)).compL (Bd.cst _))
    exact ⟨h1, step _ h1⟩

theorem frame_bd {W : ι → ℝ × E → Lin E} {K : Set E} {J : Set ℝ} {R : ℝ} (ho : J.OrdConnected)
    (h0 : t₀ ∈ J) (hR : ∀ t ∈ J, |t - t₀| ≤ R)
    (h : ∀ i, ∀ x ∈ J ×ˢ K, ∀ᶠ q in 𝓝 x, TimAt (p i) (W i) q)
    (hf : ∀ f ∈ Tame (frame E), Bd 0 (fun _ ↦ J ×ˢ K) (fun i x ↦ (p i).rep f (x, W i x)))
    (hi : Bd 0 (fun _ ↦ K) (fun i u ↦ W i (t₀, u))) :
    Bd 0 (fun _ ↦ J ×ˢ K) W := by
  have hS := SS_bd (z := fun i u ↦ ((u, W i u) : Z E))
    (fun i x hx ↦ (h i x hx).mono fun q hq ↦ hq.mem) hf
  refine Bd.time ho h0 hR 0
    (A := fun i x ↦ (ContinuousLinearMap.compL ℝ E E E).flip (SS (p i).D (x, W i x)))
    (h := fun _ _ ↦ 0) (fun i u hu ↦ (h i u hu).self_of_nhds.sm) ?_
    (hS.clm _) (Bd.cst _) hi
  intro i u hu
  filter_upwards [h i u hu] with q hq
  rw [hq.par, add_zero]
  ext w
  exact (((p i).good hq.mem).inv.self_apply_inverse _).symm

theorem rad_small {p : Patch E} {U : E → Lin E} (hr : 0 ≤ r) (hr' : r ≤ 1 / 12)
    (h : ∀ u ∈ Metric.closedBall (0 : E) r, ∀ᶠ q in 𝓝 u, RadAt p t₀ U q)
    (hN : ∀ u ∈ Metric.closedBall (0 : E) r, ‖NN (RR p.D ((t₀, u), U u)) u‖ ≤ 1/2) :
    ∀ u ∈ Metric.closedBall (0 : E) r, ‖(U u).inverse - 1‖ ≤ 1 / 3 := by
  have h1 := radial_zero (k := 0) hr (fun u hu ↦ (rad_eq (h u hu)).1) hN
    (h := fun _ ↦ ((1 : Lin E), 0)) (H := 1) (fun u _ ↦ by
      rw [Prod.norm_def]
      exact max_le ContinuousLinearMap.norm_id_le
        (ContinuousLinearMap.opNorm_zero.trans_le zero_le_one))
    (fun u hu ↦ by simpa using (rad_eq (h u hu)).2)
  have h2 := radial_zero (q := fun u ↦ (U u).inverse - 1) (N := fun _ ↦ 0)
    (h := fun u ↦ (qR p.D t₀ U u).2.flip u) (k := 0) (H := 2 * r) hr
    (fun u hu ↦ ((rad_eq (h u hu)).1.fst).sub contDiffAt_const) (fun u _ ↦ by simp)
    (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · intro u hu
    exact (h2 u hu).trans (by linarith)
  · have h3 : ‖(qR p.D t₀ U u).2.flip u‖ ≤ ‖(qR p.D t₀ U u).2‖ * ‖u‖ := by
      simpa using (qR p.D t₀ U u).2.flip.le_opNorm u
    refine h3.trans (mul_le_mul ((norm_snd_le _).trans ((h1 u hu).trans (by norm_num)))
      (by simpa using hu) (norm_nonneg _) (by norm_num))
  · have h3 := congrArg Prod.fst (rad_eq (h u hu)).2
    have h4 : fderiv ℝ (fun u ↦ (U u).inverse - 1) u u = (fderiv ℝ (qR p.D t₀ U) u u).1 := by
      have h5 : (fun u ↦ (U u).inverse - 1) = fun u ↦ (qR p.D t₀ U u).1 - 1 := rfl
      have h6 := (df (rad_eq (h u hu)).1)
      rw [h5, fderiv_sub_const]
      exact congrArg (fun L : E →L[ℝ] Lin E ↦ L u) (fderiv.fst h6)
    rw [h4]
    rw [NN_apply] at h3
    change (fderiv ℝ (qR p.D t₀ U) u u).1 + (U u).inverse =
      (qR p.D t₀ U u).2.flip u + 1 at h3
    simp only [CharP.cast_eq_zero, zero_add, one_smul, ContinuousLinearMap.zero_apply]
    rw [← add_sub_assoc, h3, add_sub_cancel_right]

end Est

end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate ShiEstimate.Patch
open scoped ContDiff

namespace H3

open ShiEstimate.Fields

section Single

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {G : ℝ → Met E M} {a b c d t₀ r K : ℝ} {φ : E → M} {W₀ : E → Lin E} {W : ℝ × E → Lin E}

theorem Rad.near (h : Rad G t₀ φ W₀) {u : E} (hu : ‖u‖ < 1) (hr : Reg φ u) :
    ∀ᶠ q in 𝓝 u, ‖q‖ < 1 ∧ Reg φ q :=
  ((continuous_norm.tendsto u).eventually (gt_mem_nhds hu)).and hr.ev

theorem Rad.at (h : Rad G t₀ φ W₀) (hG : Ricci G a b) (ht : t₀ ∈ Ioo a b) {u : E}
    (hu : ‖u‖ < 1) (hr : Reg φ u) : RadAt (hG.patch φ c) t₀ W₀ u := by
  have hy : DifferentiableAt ℝ (fun q : E ↦ (t₀, q)) u :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hy' (w : E) : fderiv ℝ (fun q : E ↦ (t₀, q)) u w = (0, w) := by
    have h1 : HasFDerivAt (fun q : E ↦ (t₀, q))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) u :=
      (hasFDerivAt_const t₀ u).prodMk (hasFDerivAt_id u)
    rw [h1.fderiv]
    rfl
  have hx : (t₀, u) ∈ region a b φ := ⟨ht, hr⟩
  refine ⟨⟨hx, h.on u hu hr⟩, h.sm u hu hr, h.par u hu hr, h.fix u hu hr, fun w ↦ ?_⟩
  refine skew_of (B := flowB G φ) (z := fun q ↦ ((t₀, q), W₀ q)) (p := u) (hG.valid hx)
    (hy.prodMk (df (h.sm u hu hr))) ?_
    (curve_split hy (df (h.sm u hu hr)) (h.on u hu hr).inv (hy' w))
  filter_upwards [h.near hu hr] with q hq using h.on q hq.1 hq.2

theorem Tim.at (h : Tim G t₀ c d φ W₀ W) (hG : Ricci G a b) (hi : Ioo c d ⊆ Ioo a b)
    {x : ℝ × E} (hx : x.1 ∈ Ioo c d) (hr : Reg φ x.2) {c' : ℝ} : TimAt (hG.patch φ c') W x := by
  have hy : DifferentiableAt ℝ (fun q : ℝ × E ↦ q) x := differentiableAt_id
  have hy' (w : ℝ × E) : fderiv ℝ (fun q : ℝ × E ↦ q) x w = w := by simp
  have hx' : x ∈ region a b φ := ⟨hi hx, hr⟩
  have hon := h.on x.1 hx x.2 hr
  have hsm := h.sm x.1 hx x.2 hr
  refine ⟨⟨hx', hon⟩, hsm, h.par x.1 hx x.2 hr, fun w ↦ ?_⟩
  refine skew_of (B := flowB G φ) (z := fun q ↦ (q, W q)) (p := x) (hG.valid hx')
    (hy.prodMk (df hsm)) ?_ (curve_split hy (df hsm) hon.inv (hy' (0, w)))
  filter_upwards [region_near (a := c) (b := d) (φ := φ) (x := x) ⟨hx, hr⟩] with q hq
  exact h.on q.1 hq.1 q.2 hq.2

theorem lower_of {a : Lin E} (h : ‖a - 1‖ ≤ 1 / 3) (w : E) :
    2 / 3 * ‖w‖ ≤ ‖a w‖ ∧ ‖a w‖ ≤ 4 / 3 * ‖w‖ := by
  have h1 : ‖(a - 1) w‖ ≤ 1 / 3 * ‖w‖ :=
    ((a - 1).le_opNorm w).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have h2 : a w = w + (a - 1) w := by simp
  have h3 : ‖w‖ ≤ ‖a w‖ + ‖(a - 1) w‖ := by
    calc ‖w‖ = ‖a w - (a - 1) w‖ := by simp
      _ ≤ _ := norm_sub_le _ _
  have h4 : ‖a w‖ ≤ ‖w‖ + ‖(a - 1) w‖ := by
    conv_lhs => rw [h2]
    exact norm_add_le _ _
  constructor <;> linarith

theorem reg_ball (h : Rad G t₀ φ W₀) (hG : Ricci G a b) (ht : t₀ ∈ Ioo a b) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 12) (hK : max 1 K * r ≤ 1 / 2)
    (hb : ∀ u, ‖u‖ < 1 → Reg φ u → ‖RR (fld (flowB G φ)) ((t₀, u), W₀ u)‖ ≤ K) :
    (∀ u ∈ Metric.closedBall (0 : E) r, Reg φ u) ∧
    (∀ u ∈ Metric.closedBall (0 : E) r,
      ‖NN (RR (fld (flowB G φ)) ((t₀, u), W₀ u)) u‖ ≤ 1 / 2) ∧
    ∀ u ∈ Metric.closedBall (0 : E) r, ‖(W₀ u).inverse - 1‖ ≤ 1 / 3 := by
  have hn (u : E) (hu : ‖u‖ ≤ r) (hg : Reg φ u) :
      ‖NN (RR (fld (flowB G φ)) ((t₀, u), W₀ u)) u‖ ≤ 1 / 2 := by
    refine (NN_norm _ _).trans (le_trans ?_ hK)
    exact mul_le_mul (max_le_max le_rfl (hb u (by linarith) hg)) hu (norm_nonneg _)
      (zero_le_one.trans (le_max_left _ _))
  have key (ρ : ℝ) (h0 : 0 ≤ ρ) (hρ : ρ ≤ r)
      (hg : ∀ u ∈ Metric.closedBall (0 : E) ρ, Reg φ u) :
      ∀ u ∈ Metric.closedBall (0 : E) ρ, ‖(W₀ u).inverse - 1‖ ≤ 1 / 3 := by
    have hl (u : E) (hu : u ∈ Metric.closedBall (0 : E) ρ) : ‖u‖ ≤ r := by
      rw [mem_closedBall_zero_iff] at hu; linarith
    refine rad_small (p := hG.patch φ a) h0 (hρ.trans hr) (fun u hu ↦ ?_)
      fun u hu ↦ hn u (hl u hu) (hg u hu)
    filter_upwards [h.near (lt_of_le_of_lt (hl u hu) (by linarith)) (hg u hu)] with q hq
    exact h.at hG ht hq.1 hq.2
  have hall : ∀ u ∈ Metric.closedBall (0 : E) r, Reg φ u := by
    by_contra hne
    push Not at hne
    let A : Set E := Metric.closedBall (0 : E) r ∩ {u | ¬ Reg φ u}
    have ho : IsOpen {u | Reg φ u} := isOpen_iff_eventually.mpr fun u hu ↦ Reg.ev hu
    have hA : IsCompact A := (isCompact_closedBall _ _).inter_right ho.isClosed_compl
    obtain ⟨u, hu, hm⟩ := hA.exists_isMinOn (by obtain ⟨u, h1, h2⟩ := hne; exact ⟨u, h1, h2⟩)
      continuous_norm.continuousOn
    have hur : ‖u‖ ≤ r := by simpa using hu.1
    have hu0 : 0 < ‖u‖ := by
      rw [norm_pos_iff]
      rintro rfl
      exact hu.2 h.reg0
    have hlt (v : E) (hv : ‖v‖ < ‖u‖) : Reg φ v := by
      by_contra hc
      exact absurd (hm (⟨by simpa using (hv.le.trans hur), hc⟩ : v ∈ A)) (not_le.mpr hv)
    have hs (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : ‖s • u‖ < ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_lt_of_lt_one_left hu0 hs.2
    refine hu.2 (h.clos u (by linarith) (fun s hs' ↦ hlt _ (hs s hs')) (2 / 3) (by norm_num)
      fun s hs' w ↦ (lower_of ?_ w).1)
    refine key ‖s • u‖ (norm_nonneg _) ((hs s hs').le.trans hur) (fun v hv ↦ hlt v ?_) _ (by simp)
    exact lt_of_le_of_lt (by simpa using hv) (hs s hs')
  exact ⟨hall, fun u hu ↦ hn u (by simpa using hu) (hall u hu), key r hr0 le_rfl hall⟩

theorem ON.formula {B : Bil E} {U : Lin E} (h : ON B U) (w w' : E) :
    B w w' = inner ℝ (U.inverse w) (U.inverse w') := by
  have h1 := h (U.inverse w) (U.inverse w')
  rwa [h.inv.self_apply_inverse, h.inv.self_apply_inverse] at h1

theorem qT_init (h : Tim G t₀ c d φ W₀ W) {u : E} (ht : t₀ ∈ Ioo c d) (hr : Reg φ u)
    (D : Fields E) : qT D W (t₀, u) = qR D t₀ W₀ u := by
  have h1 : W (t₀, u) = W₀ u := h.init u hr
  have h2 : W₀ =ᶠ[𝓝 u] fun q ↦ W (t₀, q) := hr.ev.mono fun q hq ↦ (h.init q hq).symm
  have h3 : HasFDerivAt (fun q : E ↦ (t₀, q)) (ContinuousLinearMap.inr ℝ ℝ E) u :=
    (hasFDerivAt_const t₀ u).prodMk (hasFDerivAt_id u)
  have h4 : fderiv ℝ W₀ u = (fderiv ℝ W (t₀, u)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    rw [h2.fderiv_eq]
    exact ((df (h.sm t₀ ht u hr)).hasFDerivAt.comp u h3).fderiv
  rw [qT, qR, h1, h4]

end Single

theorem pad {I : Set ℝ} (ho : IsOpen I) (hc : I.OrdConnected) {t₀ c d : ℝ} (h0 : t₀ ∈ I)
    (hi : Icc c d ⊆ I) (hcd : c ≤ d) : ∃ a c' c₁ d₁ d' b, a < c' ∧ c' < c₁ ∧ c₁ < t₀ ∧ t₀ < d₁ ∧
      d₁ < d' ∧ d' < b ∧ Icc a b ⊆ I ∧ Icc c d ⊆ Icc c₁ d₁ := by
  have h1 : min c t₀ ∈ I := by
    rcases min_choice c t₀ with h | h <;> rw [h]
    exacts [hi ⟨le_rfl, hcd⟩, h0]
  have h2 : max d t₀ ∈ I := by
    rcases max_choice d t₀ with h | h <;> rw [h]
    exacts [hi ⟨hcd, le_rfl⟩, h0]
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp ho _ h1
  obtain ⟨δ, hd, hb'⟩ := Metric.isOpen_iff.mp ho _ h2
  have h3 : min c t₀ - ε / 2 ∈ I := hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h4 : max d t₀ + δ / 2 ∈ I := hb' (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h5 := min_le_left c t₀
  have h6 := min_le_right c t₀
  have h7 := le_max_left d t₀
  have h8 := le_max_right d t₀
  exact ⟨min c t₀ - ε / 2, min c t₀ - ε / 3, min c t₀ - ε / 4, max d t₀ + δ / 4,
    max d t₀ + δ / 3, max d t₀ + δ / 2, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, hc.out h3 h4, Icc_subset_Icc (by linarith) (by linarith)⟩

end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate ShiEstimate.Patch
open scoped ContDiff

namespace H3

open ShiEstimate.Fields

section Charts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} {M : ι → Type} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  {G : ∀ i, ℝ → Met E (M i)} {I : Set ℝ} {t₀ : ℝ}

structure Fam (G : ∀ i, ℝ → Met E (M i)) (I : Set ℝ) : Prop where
  op : IsOpen I
  oc : I.OrdConnected
  ricci : ∀ a b, Icc a b ⊆ I → ∀ i, Ricci (G i) a b
  curv : ∀ a b, Icc a b ⊆ I → ∃ K, 0 ≤ K ∧ ∀ i, ∀ t ∈ Icc a b, Bound (G i t) 2 K

theorem RR_norm {Q : Type} {p : Q → Patch E} {z : Q → Z E} (hz : ∀ q, z q ∈ (p q).P)
    (h : ∀ f ∈ Tame (frame E), ∃ C : ℝ, ∀ q, |(p q).rep f (z q)| ≤ C) :
    ∃ K, ∀ q, ‖RR (p q).D (z q)‖ ≤ K := by
  choose! C hC using h
  refine ⟨∑ a : Ix E, ∑ b : Ix E, ∑ c : Ix E, ∑ d : Ix E, C (r (e a) (e b) (e c) (e d)) *
    ‖(co (e a)).smulRight ((co (e b)).smulRight (mat (e c) (e d)))‖, fun q ↦ ?_⟩
  rw [RR_coef (hz q)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC _ (tameW _ ((frame E).r_mem a b c d)) q) (norm_nonneg _)

variable [∀ i, CompactSpace (M i)]

theorem Fam.tame (h : Fam G I) {a b c c₁ d : ℝ} (hab : Icc a b ⊆ I) (hi : Icc c d ⊆ Ioo a b)
    (hc : c < c₁) {f : A E} (hf : f ∈ Tame (frame E)) : ∃ C : ℝ, ∀ i, ∀ (ψ : E → M i) (z : Z E),
      z ∈ ((h.ricci a b hab i).patch ψ c).P → z.1.1 ∈ Icc c₁ d →
        |((h.ricci a b hab i).patch ψ c).rep f z| ≤ C := by
  obtain ⟨K, hK, hb⟩ := h.curv a b hab
  obtain ⟨C, hC⟩ := tame_bound (frame E) (a := max (K * (b - a)) 0) (b := Ricci.weight E)
    (le_max_right _ _) (by unfold Ricci.weight; positivity) K (sub_pos.mpr hc) hf
  refine ⟨C, fun i ψ z hz ht ↦ ?_⟩
  rw [rep_eq f hz]
  refine hC ((h.ricci a b hab i).points c (Icc c d ×ˢ univ))
    ((h.ricci a b hab i).bounds hi hK le_rfl (hb i)) _
    ⟨ψ, z, hz, ⟨⟨hc.le.trans ht.1, ht.2⟩, mem_univ _⟩, rfl⟩ ?_
  change c₁ - c ≤ z.1.1 - c
  linarith [ht.1]

variable [∀ i, T2Space (M i)]

theorem charts (h : Fam G I) (h0 : t₀ ∈ I) (x : ∀ i, M i) :
    ∃ (r : ℝ) (φ : ∀ i, E → M i), 0 < r ∧ r < 1 ∧ (∀ i, φ i 0 = x i) ∧
    (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ i)) ∧
    (∀ i, ∀ u ∈ Metric.closedBall (0 : E) r, Reg (φ i) u) ∧
    (∀ i, ∀ u ∈ Metric.closedBall (0 : E) r, ∀ w,
      (2 / 3 * ‖w‖) ^ 2 ≤ flowB (G i) (φ i) (t₀, u) w w ∧
      flowB (G i) (φ i) (t₀, u) w w ≤ (4 / 3 * ‖w‖) ^ 2) ∧
    ∀ c d, Icc c d ⊆ I →
      (∀ m, Bd m (fun _ ↦ Icc c d ×ˢ Metric.closedBall (0 : E) r)
        (fun i ↦ flowB (G i) (φ i))) ∧
      ∃ C : ℝ, ∀ i, ∀ x ∈ Icc c d ×ˢ Metric.closedBall (0 : E) r, ∀ w,
        ‖w‖ ^ 2 ≤ C * flowB (G i) (φ i) x w w := by
  obtain ⟨a, c', c₁, d₁, d', b, h1, h2, h3, h4, h5, h6, hab, -⟩ :=
    pad h.op h.oc h0 (c := t₀) (d := t₀) (by simpa using h0) le_rfl
  have hcd : Icc c' d' ⊆ Ioo a b := fun t ht ↦ ⟨h1.trans_le ht.1, ht.2.trans_lt h6⟩
  have ht : t₀ ∈ Ioo a b := by constructor <;> linarith
  have hex (i : ι) := rad_ex (h.ricci a b hab i) ht (x i)
  choose φ W₀ hφ0 hrad htim using hex
  let Q : Type := {q : ι × E // ‖q.2‖ < 1 ∧ Reg (φ q.1) q.2}
  obtain ⟨K, hK⟩ := RR_norm (Q := Q)
    (p := fun q ↦ (h.ricci a b hab q.1.1).patch (φ q.1.1) c')
    (z := fun q ↦ ((t₀, q.1.2), W₀ q.1.1 q.1.2))
    (fun q ↦ ((hrad _).at (h.ricci a b hab q.1.1) ht q.2.1 q.2.2).mem)
    (fun f hf ↦ (h.tame hab hcd h2 hf).imp fun C hC q ↦ hC _ _ _
      ((hrad _).at (h.ricci a b hab q.1.1) ht q.2.1 q.2.2).mem ⟨h3.le, by linarith⟩)
  let r := min (1 / 12) (1 / (2 * max 1 K))
  have hm : 0 < max 1 K := zero_lt_one.trans_le (le_max_left _ _)
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr : r ≤ 1 / 12 := min_le_left _ _
  have hKr : max 1 K * r ≤ 1 / 2 := by
    calc max 1 K * r ≤ max 1 K * (1 / (2 * max 1 K)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hm.le
      _ = 1 / 2 := by field_simp
  have hball (i : ι) := reg_ball (hrad i) (h.ricci a b hab i) ht hr0.le hr hKr
    (fun u hu hg ↦ hK ⟨(i, u), hu, hg⟩)
  have hlt (u : E) (hu : u ∈ Metric.closedBall (0 : E) r) : ‖u‖ < 1 := by
    rw [mem_closedBall_zero_iff] at hu; linarith
  refine ⟨r, φ, hr0, by linarith, hφ0, fun i ↦ (hrad i).smooth, fun i ↦ (hball i).1,
    fun i u hu w ↦ ?_, fun c d hI ↦ ?_⟩
  · have hon := (hrad i).on u (hlt u hu) ((hball i).1 u hu)
    have hl := lower_of ((hball i).2.2 u hu) w
    rw [ON.formula hon, real_inner_self_eq_norm_sq]
    exact ⟨pow_le_pow_left₀ (by positivity) hl.1 2, pow_le_pow_left₀ (norm_nonneg _) hl.2 2⟩
  rcases lt_or_ge d c with hdc | hdc
  · rw [Icc_eq_empty (not_le.mpr hdc), empty_prod]
    exact ⟨fun m ↦ ⟨fun _ _ h ↦ h.elim, 0, fun _ _ h ↦ h.elim⟩, 0, fun _ _ h ↦ h.elim⟩
  obtain ⟨A, C', C₁, D₁, D', B, e1, e2, e3, e4, e5, e6, hAB, hsub⟩ := pad h.op h.oc h0 hI hdc
  have hCD : Icc C' D' ⊆ Ioo A B := fun t ht ↦ ⟨e1.trans_le ht.1, ht.2.trans_lt e6⟩
  have ht₁ : t₀ ∈ Ioo A B := by constructor <;> linarith
  have ht₂ : t₀ ∈ Ioo C' D' := by constructor <;> linarith
  have ht₃ : t₀ ∈ Icc C₁ D₁ := ⟨e3.le, e4.le⟩
  let p (i : ι) : Patch E := (h.ricci A B hAB i).patch (φ i) C'
  have hat (i : ι) (u : E) (hu : u ∈ Metric.closedBall (0 : E) r) :
      ∀ᶠ q in 𝓝 u, RadAt (p i) t₀ (W₀ i) q := by
    filter_upwards [(hrad i).near (hlt u hu) ((hball i).1 u hu)] with q hq
    exact (hrad i).at _ ht₁ hq.1 hq.2
  have hR := rad_est (p := p) (U := W₀) hr0.le hat (fun f hf ↦ (h.tame hAB hCD e2 hf).imp
    fun C hC i u hu ↦ hC i _ _ (hat i u hu).self_of_nhds.mem ⟨e3.le, by linarith⟩)
    (fun i ↦ (hball i).2.1)
  choose W hW using fun i ↦ htim i A B C' D' (h.ricci A B hAB i) hCD ht₂
  have hTim (i : ι) (x : ℝ × E) (hx : x ∈ Icc C₁ D₁ ×ˢ Metric.closedBall (0 : E) r) :
      ∀ᶠ q in 𝓝 x, TimAt (p i) (W i) q := by
    have hx' : x ∈ region C' D' (φ i) :=
      ⟨⟨e2.trans_le hx.1.1, hx.1.2.trans_lt e5⟩, (hball i).1 _ hx.2⟩
    filter_upwards [region_near hx'] with q hq
    exact (hW i).at _ (Ioo_subset_Icc_self.trans hCD) hq.1 hq.2
  have hi (m : ℕ) : Bd m (fun _ ↦ Metric.closedBall (0 : E) r)
      (fun i u ↦ qT (p i).D (W i) (t₀, u)) := (hR m).2.congr fun i u hu ↦
    ((hball i).1 u hu).ev.mono fun q hq ↦ qT_init (hW i) ht₂ hq _
  have hT := tim_est (p := p) (R := D₁ - C₁) ordConnected_Icc ht₃ (fun t ht ↦ by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₃.1, ht₃.2]) hTim
    (fun f hf ↦ (h.tame hAB hCD e2 hf).imp fun C hC i x hx ↦
      hC i _ _ (hTim i x hx).self_of_nhds.mem ⟨hx.1.1, by linarith [hx.1.2]⟩) hi
  have hW0 : Bd 0 (fun _ : ι ↦ Metric.closedBall (0 : E) r) (fun i u ↦ W i (t₀, u)) := by
    have h7 : Bd 0 (fun _ : ι ↦ Metric.closedBall (0 : E) r) W₀ := by
      refine Bd.zero_iff.mpr ⟨fun i u hu ↦ (hat i u hu).self_of_nhds.sm, 3 / 2, fun i u hu ↦ ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      have h8 := (lower_of ((hball i).2.2 u hu) (W₀ i u v)).1
      rw [((hrad i).on u (hlt u hu) ((hball i).1 u hu)).inv.inverse_apply_self] at h8
      linarith
    exact h7.congr fun i u hu ↦ ((hball i).1 u hu).ev.mono fun q hq ↦ (hW i).init q hq
  have hWb := frame_bd (p := p) (R := D₁ - C₁) ordConnected_Icc ht₃ (fun t ht ↦ by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₃.1, ht₃.2]) hTim
    (fun f hf ↦ (hT 0).1 f hf) hW0
  have hsub' : Icc c d ×ˢ Metric.closedBall (0 : E) r ⊆ Icc C₁ D₁ ×ˢ Metric.closedBall (0 : E) r :=
    prod_mono hsub le_rfl
  have hon (i : ι) (x : ℝ × E) (hx : x ∈ region C' D' (φ i)) :
      ON (flowB (G i) (φ i) x) (W i x) := (hW i).on x.1 hx.1 x.2 hx.2
  have hreg (i : ι) (x : ℝ × E) (hx : x ∈ Icc C₁ D₁ ×ˢ Metric.closedBall (0 : E) r) :
      x ∈ region C' D' (φ i) :=
    ⟨⟨e2.trans_le hx.1.1, hx.1.2.trans_lt e5⟩, (hball i).1 _ hx.2⟩
  refine ⟨fun m ↦ Bd.subset ?_ fun _ ↦ hsub', ?_⟩
  · have ha : Bd m (fun _ ↦ Icc C₁ D₁ ×ˢ Metric.closedBall (0 : E) r)
        (fun i x ↦ (W i x).inverse) := (hT m).2.clm (ContinuousLinearMap.fst ℝ _ _)
    have hb : Bd m (fun _ ↦ Icc C₁ D₁ ×ˢ Metric.closedBall (0 : E) r)
        (fun i x ↦ ((innerSL ℝ : Bil E).bilinearComp (W i x).inverse (W i x).inverse : Bil E)) := by
      refine Bd.ofApply fun w ↦ Bd.ofApply fun w' ↦ ?_
      exact Bd.bilin (innerSL ℝ) (ha.clm (ContinuousLinearMap.apply ℝ E w))
        (ha.clm (ContinuousLinearMap.apply ℝ E w'))
    refine hb.congr fun i x hx ↦ ?_
    filter_upwards [region_near (hreg i x hx)] with q hq
    ext w w'
    exact ON.formula (hon i q hq) w w'
  · obtain ⟨-, C, hC⟩ := Bd.zero_iff.mp hWb
    refine ⟨C ^ 2, fun i x hx w ↦ ?_⟩
    have h7 := hon i x (hreg i x (hsub' hx))
    rw [ON.formula h7, real_inner_self_eq_norm_sq, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖w‖ = ‖W i x ((W i x).inverse w)‖ := by rw [h7.inv.self_apply_inverse]
      _ ≤ ‖W i x‖ * ‖(W i x).inverse w‖ := (W i x).le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hC i x (hsub' hx)) (norm_nonneg _)

end Charts

end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff

namespace H3

section Atlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} {M : ι → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]

structure UA (G : ∀ i, ℝ → Met E (M i)) (I : Set ℝ) (t₀ : ℝ) (n : ℕ) (ρ : ℝ)
    (φ : ∀ i, Fin n → E → M i) : Prop where
  pos : 0 < ρ
  sm : ∀ i a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ i a)
  reg : ∀ i a, ∀ u ∈ Metric.closedBall (0 : E) (4 * ρ), Reg (φ i a) u
  inj : ∀ i a, InjOn (φ i a) (Metric.closedBall (0 : E) (4 * ρ))
  cov : ∀ i y, ∃ a, ∃ u ∈ Metric.closedBall (0 : E) ρ, φ i a u = y
  cmp : ∀ i a, ∀ u ∈ Metric.closedBall (0 : E) (4 * ρ), ∀ w,
    (2 / 3 * ‖w‖) ^ 2 ≤ flowB (G i) (φ i a) (t₀, u) w w ∧
    flowB (G i) (φ i a) (t₀, u) w w ≤ (4 / 3 * ‖w‖) ^ 2
  bd : ∀ c d, Icc c d ⊆ I → ∀ m, Bd m
    (fun _ : ι × Fin n ↦ Icc c d ×ˢ Metric.closedBall (0 : E) (4 * ρ))
    (fun q ↦ flowB (G q.1) (φ q.1 q.2))
  low : ∀ c d, Icc c d ⊆ I → ∃ C : ℝ, ∀ i a, ∀ x ∈ Icc c d ×ˢ Metric.closedBall (0 : E) (4 * ρ),
    ∀ w, ‖w‖ ^ 2 ≤ C * flowB (G i) (φ i a) x w w

theorem cover_ex [∀ i, ConnectedSpace (M i)] [∀ i, T2Space (M i)] {g : ∀ i, Met E (M i)}
    {r ρ D : ℝ} {φ : ∀ i, M i → E → M i} (hρ : 0 < ρ) (h2 : 2 * ρ ≤ r) (h0 : ∀ i x, φ i x 0 = x)
    (hφ : ∀ i x, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ i x))
    (hreg : ∀ i x, ∀ u ∈ Metric.closedBall (0 : E) r, Reg (φ i x) u)
    (hl : ∀ i x, ∀ u ∈ Metric.closedBall (0 : E) r, ∀ w,
      (2 / 3 * ‖w‖) ^ 2 ≤ PB (g i) (φ i x) u w w)
    (hu : ∀ i x, ∀ u ∈ Metric.closedBall (0 : E) r, ∀ w,
      PB (g i) (φ i x) u w w ≤ (4 / 3 * ‖w‖) ^ 2)
    (hD : ∀ i x y, dR (g i) x y ≤ D) :
    ∃ n : ℕ, ∀ i, ∃ c : Fin n → M i, ∀ y, ∃ k, ∃ u ∈ Metric.closedBall (0 : E) ρ,
      φ i (c k) u = y := by
  have lift (i : ι) (x y : M i) (s : ℝ) (hs : s ≤ r) (hd : dR (g i) x y < 2 / 3 * s) :
      ∃ u ∈ Metric.closedBall (0 : E) s, φ i x u = y := by
    have e1 : dE (g i) (φ i x 0) y < ENNReal.ofReal (2 / 3 * s) := by
      rw [h0, dR_lt_iff]; exact hd
    obtain ⟨v, hv1, hv2⟩ := lift_pt (g i) (L := 3 / 2) (R := r) (b := 2 / 3 * s)
      (hL := by norm_num) (hreg := fun w hw ↦ hreg i x w (Metric.ball_subset_closedBall hw))
      (hb := fun w hw ξ ↦ by
        have := hl i x w (Metric.ball_subset_closedBall hw) ξ
        nlinarith) (hd := e1) (hu := by rw [norm_zero]; linarith)
    refine ⟨v, ?_, hv1⟩
    rw [mem_closedBall_zero_iff]
    rw [sub_zero] at hv2
    linarith
  obtain ⟨t, ht, htf, hc⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : E) (2 * ρ))
    (show 0 < ρ / 3 by positivity)
  have step (i : ι) (x y : M i) (hd : dR (g i) x y < 2 * (2 / 3 * ρ)) :
      ∃ v : t, dR (g i) (φ i x v) y < 2 / 3 * ρ := by
    obtain ⟨u, hu1, hu2⟩ := lift i x y (2 * ρ) h2 (by linarith)
    obtain ⟨v, hv, huv⟩ := mem_iUnion₂.mp (hc hu1)
    refine ⟨⟨v, hv⟩, ?_⟩
    have e1 : dE (g i) (φ i x v) (φ i x u) ≤ ENNReal.ofReal (4 / 3 * ‖u - v‖) :=
      dE_chart (g i) (hφ i x) (convex_closedBall (0 : E) r) (hu i x) (by norm_num)
        (Metric.closedBall_subset_closedBall h2 (ht hv))
        (Metric.closedBall_subset_closedBall h2 hu1)
    have e2 : dR (g i) (φ i x v) (φ i x u) ≤ 4 / 3 * ‖u - v‖ :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) e1
    rw [Metric.mem_ball, dist_eq_norm] at huv
    rw [← hu2]
    dsimp only
    linarith
  have main (j : ℕ) : ∃ (κ : Type) (_ : Finite κ), ∀ i (p : M i), ∃ c : κ → M i, ∀ y,
      dR (g i) p y < ((j : ℝ) + 1) * (2 / 3 * ρ) → ∃ k, dR (g i) (c k) y < 2 / 3 * ρ := by
    induction j with
    | zero => exact ⟨Unit, inferInstance, fun i p ↦ ⟨fun _ ↦ p, fun y hy ↦ ⟨(), by
        simpa using hy⟩⟩⟩
    | succ j ih =>
      obtain ⟨κ, hκ, h⟩ := ih
      haveI : Finite t := htf
      refine ⟨κ × t, inferInstance, fun i p ↦ ?_⟩
      obtain ⟨c, hc'⟩ := h i p
      refine ⟨fun k ↦ φ i (c k.1) k.2, fun y hy ↦ ?_⟩
      have e1 : dE (g i) p y < ENNReal.ofReal (((j : ℝ) + 1) * (2 / 3 * ρ)) +
          ENNReal.ofReal (2 / 3 * ρ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), dR_lt_iff]
        push_cast at hy
        linarith
      obtain ⟨z, hz1, hz2⟩ := mid_pt (g i) e1 (by simp; positivity) (by simp; positivity)
      rw [dR_lt_iff] at hz1 hz2
      obtain ⟨k, hk⟩ := hc' z hz1
      obtain ⟨v, hv⟩ := step i (c k) y (by linarith [dR_tri (g i) (c k) z y])
      exact ⟨(k, v), hv⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (D / (2 / 3 * ρ))
  obtain ⟨κ, hκ, h⟩ := main j
  obtain ⟨n, ⟨eq⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨n, fun i ↦ ?_⟩
  obtain ⟨c, hc'⟩ := h i (Classical.arbitrary (M i))
  refine ⟨fun k ↦ c (eq.symm k), fun y ↦ ?_⟩
  obtain ⟨k, hk⟩ := hc' y (by
    refine (hD i _ y).trans_lt ?_
    rw [div_lt_iff₀ (by positivity)] at hj
    linarith)
  refine ⟨eq k, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact lift i (c k) y ρ (by linarith) hk

theorem Fam.sig {G : ∀ i, ℝ → Met E (M i)} {I : Set ℝ} (h : Fam G I) :
    Fam (ι := Σ i, M i) (M := fun s ↦ M s.1) (fun s ↦ G s.1) I where
  op := h.op
  oc := h.oc
  ricci := fun a b hab s ↦ h.ricci a b hab s.1
  curv := fun a b hab ↦ by
    obtain ⟨K, hK, h1⟩ := h.curv a b hab
    exact ⟨K, hK, fun s ↦ h1 s.1⟩

theorem charts' [∀ i, CompactSpace (M i)] [∀ i, T2Space (M i)]
    {G : ∀ i, ℝ → Met E (M i)} {I : Set ℝ} {t₀ : ℝ} (h : Fam G I) (h0 : t₀ ∈ I) :
    ∃ (r : ℝ) (φ : ∀ i, M i → E → M i), 0 < r ∧ (∀ i x, φ i x 0 = x) ∧
    (∀ i x, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ i x)) ∧
    (∀ i x, ∀ u ∈ Metric.closedBall (0 : E) r, Reg (φ i x) u) ∧
    (∀ i x, ∀ u ∈ Metric.closedBall (0 : E) r, ∀ w,
      (2 / 3 * ‖w‖) ^ 2 ≤ flowB (G i) (φ i x) (t₀, u) w w ∧
      flowB (G i) (φ i x) (t₀, u) w w ≤ (4 / 3 * ‖w‖) ^ 2) ∧
    ∀ c d, Icc c d ⊆ I →
      (∀ m, Bd m (fun _ : Σ i, M i ↦ Icc c d ×ˢ Metric.closedBall (0 : E) r)
        (fun s ↦ flowB (G s.1) (φ s.1 s.2))) ∧
      ∃ C : ℝ, ∀ i x, ∀ y ∈ Icc c d ×ˢ Metric.closedBall (0 : E) r, ∀ w,
        ‖w‖ ^ 2 ≤ C * flowB (G i) (φ i x) y w w := by
  obtain ⟨r, φ, hr, -, hφ0, hφ, hreg, hcmp, hB⟩ :=
    charts (ι := Σ i, M i) (M := fun s ↦ M s.1) (G := fun s ↦ G s.1) h.sig h0 (fun s ↦ s.2)
  refine ⟨r, fun i x ↦ φ ⟨i, x⟩, hr, fun i x ↦ hφ0 ⟨i, x⟩, fun i x ↦ hφ ⟨i, x⟩,
    fun i x ↦ hreg ⟨i, x⟩, fun i x ↦ hcmp ⟨i, x⟩, fun c d hcd ↦ ⟨(hB c d hcd).1, ?_⟩⟩
  obtain ⟨C, hC⟩ := (hB c d hcd).2
  exact ⟨C, fun i x ↦ hC ⟨i, x⟩⟩

theorem ua_ex [∀ i, CompactSpace (M i)] [∀ i, T2Space (M i)] [∀ i, ConnectedSpace (M i)]
    {G : ∀ i, ℝ → Met E (M i)} {I : Set ℝ} {t₀ ι₀ D : ℝ} (h : Fam G I) (h0 : t₀ ∈ I)
    (hι : 0 < ι₀) (hD : ∀ i x y, dR (G i t₀) x y ≤ D)
    (hm : ∀ i x y, dR (G i t₀) x y < ι₀ →
      ∃! m, dR (G i t₀) x m = dR (G i t₀) x y / 2 ∧ dR (G i t₀) y m = dR (G i t₀) x y / 2) :
    ∃ (n : ℕ) (ρ : ℝ) (φ : ∀ i, Fin n → E → M i), UA G I t₀ n ρ φ := by
  obtain ⟨r, φ, hr, hφ0, hφ, hreg, hcmp, hB⟩ := charts' h h0
  have hmin : 0 < min r ι₀ := lt_min hr hι
  have hm1 : min r ι₀ ≤ r := min_le_left _ _
  have hm2 : min r ι₀ ≤ ι₀ := min_le_right _ _
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min r ι₀ / 16 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨n, hn⟩ := cover_ex (g := fun i ↦ G i t₀) (r := r) (ρ := ρ) (D := D)
    (φ := φ) hρ0 (by linarith) hφ0 hφ hreg (fun i x u hu w ↦ (hcmp i x u hu w).1)
    (fun i x u hu w ↦ (hcmp i x u hu w).2) hD
  choose c hc using hn
  have hsub : Metric.closedBall (0 : E) (4 * ρ) ⊆ Metric.closedBall (0 : E) r :=
    Metric.closedBall_subset_closedBall (by linarith)
  refine ⟨n, ρ, fun i a ↦ φ i (c i a), ?_⟩
  exact
    { pos := hρ0
      sm := fun i a ↦ hφ _ _
      reg := fun i a u hu ↦ hreg _ _ u (hsub hu)
      inj := fun i a ↦ (inj_ball (a := G i t₀) (r := r) (ι₀ := ι₀) (ρ := 5 * ρ) (hφ i (c i a))
        (hreg i (c i a)) (fun u hu w ↦ (hcmp i (c i a) u hu w).1)
        (fun u hu w ↦ (hcmp i (c i a) u hu w).2) hι (hm i)
        (by linarith) (by linarith)).mono (Metric.closedBall_subset_ball (by linarith))
      cov := hc
      cmp := fun i a u hu ↦ hcmp _ _ u (hsub hu)
      bd := fun a b hab m ↦ by
        obtain ⟨h1, C, h2⟩ := (hB a b hab).1 m
        exact ⟨fun q x hx ↦ h1 ⟨q.1, c q.1 q.2⟩ x ⟨hx.1, hsub hx.2⟩, C,
          fun q x hx ↦ h2 ⟨q.1, c q.1 q.2⟩ x ⟨hx.1, hsub hx.2⟩⟩
      low := fun a b hab ↦ by
        obtain ⟨C, h2⟩ := (hB a b hab).2
        exact ⟨C, fun i a x hx ↦ h2 i (c i a) x ⟨hx.1, hsub hx.2⟩⟩ }
end Atlas
end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff

namespace H3

section Gam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {κ : Type} {S : κ → Set E} {B : κ → E → Bil E} {C : ℝ}

theorem pos_of_low {b : Bil E} (hC : 0 ≤ C) (h : ∀ w, ‖w‖ ^ 2 ≤ C * b w w) : ∀ w ≠ 0, 0 < b w w := by
  intro w hw
  have h1 : 0 < C * b w w := (by positivity : 0 < ‖w‖ ^ 2).trans_le (h w)
  by_contra hn
  push Not at hn
  exact absurd h1 (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hC hn))

theorem Bd.invBil (h : ∀ m, Bd m S B) (hC : 0 ≤ C)
    (hl : ∀ q, ∀ u ∈ S q, ∀ w, ‖w‖ ^ 2 ≤ C * B q u w w) (m : ℕ) :
    Bd m S (fun q u ↦ (B q u).inverse) := by
  let I : Bil E := innerSL ℝ
  have hI : I.IsInvertible := invertible_positive I fun w hw ↦ by
    change 0 < inner ℝ w w
    exact real_inner_self_pos.mpr hw
  let g (q : κ) (u : E) : Lin E := I.inverse.comp (B q u)
  let k (q : κ) (u : E) : Lin E := (B q u).inverse.comp I
  have hiB (q : κ) (u : E) (hu : u ∈ S q) : (B q u).IsInvertible :=
    invertible_positive _ (pos_of_low hC (hl q u hu))
  have hg (m : ℕ) : Bd m S g := Bd.compL (Bd.cst I.inverse) (h m)
  have hs (q : κ) (u : E) (hu : u ∈ S q) : ContDiffAt ℝ ∞ (fun y ↦ (B q y).inverse) u :=
    (hiB q u hu).contDiffAt_map_inverse.comp u ((h 0).1 q u hu)
  have h0 : Bd 0 S k := by
    refine Bd.zero_iff.mpr ⟨fun q u hu ↦ (hs q u hu).clm_comp contDiffAt_const, C, fun q u hu ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun w ↦ ?_
    set x := k q u w with hx
    have e1 : B q u x = I w := by
      rw [hx]
      exact (hiB q u hu).self_apply_inverse (I w)
    have e2 := hl q u hu x
    rw [e1] at e2
    have e3 : (I w) x ≤ ‖w‖ * ‖x‖ := real_inner_le_norm w x
    have e4 : ‖x‖ ^ 2 ≤ C * (‖w‖ * ‖x‖) := e2.trans (by gcongr)
    rcases (norm_nonneg x).eq_or_lt with e5 | e5
    · rw [← e5]; positivity
    · nlinarith
  have hk : Bd m S k := by
    refine Bd.inv (g := g) h0 (fun q u hu ↦ ?_) m (hg m)
    have e1 : ∀ᶠ y in 𝓝 u, (B q y).IsInvertible := by
      have e2 : ∀ᶠ y in 𝓝 u, (g q y).IsInvertible := by
        have e3 : (g q u).IsInvertible := by
          obtain ⟨a, ha⟩ := hI
          obtain ⟨b, hb⟩ := hiB q u hu
          exact ⟨b.trans a.symm, by
            change _ = I.inverse.comp (B q u)
            rw [← ha, ← hb, ContinuousLinearMap.inverse_equiv]; rfl⟩
        exact ((hg 0).1 q u hu).continuousAt.eventually (ev_inv e3)
      filter_upwards [e2] with y hy
      obtain ⟨a, ha⟩ := hI
      obtain ⟨b, hb⟩ := hy
      refine ⟨b.trans a, ?_⟩
      ext x v
      change (a (b x)) v = _
      rw [show b x = I.inverse (B q y x) from DFunLike.congr_fun hb x, ← ha,
        ContinuousLinearMap.inverse_equiv]
      exact DFunLike.congr_fun (a.apply_symm_apply (B q y x)) v
    filter_upwards [e1] with y hy
    constructor
    · ext x
      change (B q y).inverse (I (I.inverse (B q y x))) = x
      rw [hI.self_apply_inverse, hy.inverse_apply_self]
    · ext x
      change I.inverse (B q y ((B q y).inverse (I x))) = x
      rw [hy.self_apply_inverse, hI.inverse_apply_self]
  refine (Bd.compL hk (Bd.cst I.inverse)).congr fun q u hu ↦ Eventually.of_forall fun y ↦ ?_
  ext w
  change (B q y).inverse w = (B q y).inverse (I (I.inverse w))
  rw [hI.self_apply_inverse]

theorem Bd.gam (h : ∀ m, Bd m S B) (hC : 0 ≤ C)
    (hl : ∀ q, ∀ u ∈ S q, ∀ w, ‖w‖ ^ 2 ≤ C * B q u w w) (m : ℕ) :
    Bd m S (fun q ↦ christoffelMap (B q)) := by
  letI : NormedAddCommGroup (Bil E) := inferInstance
  letI : NormedSpace ℝ (Bil E) := inferInstance
  letI : NormedAddCommGroup (E →L[ℝ] Bil E) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := Bil E)
  letI : NormedSpace ℝ (E →L[ℝ] Bil E) := ContinuousLinearMap.toNormedSpace
  let flipOuter : (E →L[ℝ] Bil E) →L[ℝ] E →L[ℝ] Bil E :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let flipInner : Bil E →L[ℝ] Bil E :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hD : Bd m S (fun q ↦ fderiv ℝ (B q)) := (Bd.succ_iff.mp (h (m + 1))).2
  have hF : Bd m S (fun q u ↦ (fderiv ℝ (B q) u).flip) := Bd.clm flipOuter hD
  have hG : Bd m S (fun q u ↦ flipInner.comp (fderiv ℝ (B q) u).flip) :=
    Bd.compL (Bd.cst flipInner) hF
  have hH := Bd.clm ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (E →L[ℝ] Bil E)) ((hD.add hF).sub hG)
  have hJ : Bd m S (fun q u ↦ ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (B q u).inverse) :=
    Bd.clm (Y := (E →L[ℝ] ℝ) →L[ℝ] E) (Z := Bil E →L[ℝ] Lin E)
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E) (Bd.invBil h hC hl m)
  exact Bd.compL hJ hH

end Gam

section Chi

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {φ ψ : E → M} {R : ℝ}

def chi (φ : E → M) (R : ℝ) : M → E := Function.invFunOn φ (Metric.closedBall 0 R)

theorem chi_of (hinj : InjOn φ (Metric.closedBall 0 R)) {w : E} (hw : w ∈ Metric.closedBall (0 : E) R) :
    chi φ R (φ w) = w := by
  have h1 : ∃ a ∈ Metric.closedBall (0 : E) R, φ a = φ w := ⟨w, hw, rfl⟩
  exact hinj (Function.invFunOn_mem h1) hw (Function.invFunOn_eq h1)

theorem chi_near (hinj : InjOn φ (Metric.closedBall 0 R)) {w : E} (hreg : Reg φ w)
    (hw : w ∈ Metric.ball (0 : E) R) : ∀ᶠ y in 𝓝 (φ w), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chi φ R) y ∧
      φ (chi φ R y) = y ∧ chi φ R y ∈ Metric.ball (0 : E) R := by
  obtain ⟨χ, h1, h2⟩ := hreg.inv
  have hc : ContinuousAt χ (φ w) := h2.self_of_nhds.1.continuousAt
  have h3 : ∀ᶠ y in 𝓝 (φ w), χ y ∈ Metric.ball (0 : E) R := by
    refine hc.eventually ?_
    rw [h1.self_of_nhds]
    exact Metric.isOpen_ball.mem_nhds hw
  have h4 : ∀ᶠ y in 𝓝 (φ w), chi φ R y = χ y := by
    filter_upwards [h2, h3] with y hy hy'
    conv_lhs => rw [← hy.2]
    exact chi_of hinj (Metric.ball_subset_closedBall hy')
  filter_upwards [h2, h3, h4.eventually_nhds] with y hy hy' hy''
  refine ⟨hy.1.congr_of_eventuallyEq hy'', ?_, ?_⟩
  · rw [hy''.self_of_nhds]; exact hy.2
  · rw [hy''.self_of_nhds]; exact hy'

def tau (φ ψ : E → M) (R : ℝ) : E → E := chi ψ R ∘ φ

theorem tau_near (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ) (hinj : InjOn ψ (Metric.closedBall 0 R))
    {u w : E} (hreg : Reg ψ w) (hw : w ∈ Metric.ball (0 : E) R) (he : φ u = ψ w) :
    tau φ ψ R u = w ∧ ∀ᶠ y in 𝓝 u, ContDiffAt ℝ ∞ (tau φ ψ R) y ∧ φ y = ψ (tau φ ψ R y) ∧
      tau φ ψ R y ∈ Metric.ball (0 : E) R := by
  refine ⟨by rw [tau, Function.comp_apply, he, chi_of hinj (Metric.ball_subset_closedBall hw)], ?_⟩
  have h1 := chi_near hinj hreg hw
  rw [← he] at h1
  filter_upwards [(hφ u).continuousAt.eventually h1] with y hy
  exact ⟨contMDiffAt_iff_contDiffAt.mp (hy.1.comp y (hφ y)), hy.2.1.symm, hy.2.2⟩

end Chi
end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff

namespace H3

theorem Bd.idOn {Y κ : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : κ → Set Y} {r : ℝ}
    (h : ∀ q, ∀ x ∈ T q, ‖x‖ ≤ r) (m : ℕ) : Bd m T (fun _ x ↦ x) := by
  have h0 : Bd 0 T (fun _ x ↦ x) := Bd.zero_iff.mpr ⟨fun _ _ _ ↦ contDiffAt_id, r, h⟩
  cases m with
  | zero => exact h0
  | succ m =>
    refine Bd.succ_iff.mpr ⟨h0, ?_⟩
    have e : (fun _ : κ ↦ fderiv ℝ (fun x : Y ↦ x)) = fun _ _ ↦ ContinuousLinearMap.id ℝ Y := by
      funext _ x
      exact fderiv_id
    rw [e]
    exact Bd.cst _

section RT

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def RT (Γa Γb : E → E →L[ℝ] Lin E) (p : E × E × Lin E) : E →L[ℝ] E × E × Lin E :=
  (ContinuousLinearMap.id ℝ E).prod (p.2.2.prod
    (((ContinuousLinearMap.compL ℝ E E E p.2.2).comp (Γa p.1)) -
      ((ContinuousLinearMap.compL ℝ E E E).flip p.2.2).comp ((Γb p.2.1).comp p.2.2)))

theorem RT_apply (Γa Γb : E → E →L[ℝ] Lin E) (p : E × E × Lin E) (v : E) : RT Γa Γb p v =
    (v, p.2.2 v, p.2.2.comp (Γa p.1 v) - (Γb p.2.1 (p.2.2 v)).comp p.2.2) := rfl

variable [FiniteDimensional ℝ E]

theorem RT_bd {κ : Type} {Γa Γb : κ → E → E →L[ℝ] Lin E} {S : Set E} {C r : ℝ}
    (hS : ∀ u ∈ S, ‖u‖ ≤ r)
    (ha : ∀ m, Bd m (fun _ ↦ S) Γa) (hb : ∀ m, Bd m (fun _ ↦ S) Γb) (m : ℕ) :
    Bd m (fun _ : κ ↦ S ×ˢ S ×ˢ Metric.closedBall (0 : Lin E) C) (fun q ↦ RT (Γa q) (Γb q)) := by
  have hid : Bd m (fun _ : κ ↦ S ×ˢ S ×ˢ Metric.closedBall (0 : Lin E) C)
      (fun _ (p : E × E × Lin E) ↦ p) := by
    refine Bd.idOn (r := max r (max r C)) (fun _ p hp ↦ ?_) m
    exact max_le_max (hS _ hp.1) (max_le_max (hS _ hp.2.1) (by simpa using hp.2.2))
  have h1 := Bd.clm (ContinuousLinearMap.fst ℝ E (E × Lin E)) hid
  have h23 := Bd.clm (ContinuousLinearMap.snd ℝ E (E × Lin E)) hid
  have h2 := Bd.clm (ContinuousLinearMap.fst ℝ E (Lin E)) h23
  have h3 := Bd.clm (ContinuousLinearMap.snd ℝ E (Lin E)) h23
  have ga := Bd.comp (ha m) h1 (fun _ p hp ↦ hp.1)
  have gb := Bd.comp (hb m) h2 (fun _ p hp ↦ hp.2.1)
  refine Bd.ofApply fun v ↦ ?_
  have t3 := Bd.app h3 (Bd.cst v)
  have g1 := Bd.app ga (Bd.cst v)
  have g2 := Bd.app gb t3
  exact (Bd.cst v).prodMk (t3.prodMk ((Bd.compL h3 g1).sub (Bd.compL g2 h3)))

end RT

section Trans

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} {M : ι → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] {G : ∀ i, ℝ → Met E (M i)} {I : Set ℝ} {t₀ : ℝ} {n : ℕ}
  {ρ : ℝ} {φ : ∀ i, Fin n → E → M i}

def ST (φ : ∀ i, Fin n → E → M i) (ρ : ℝ) (q : ι × Fin n × Fin n) : Set E :=
  {u | ‖u‖ < 4 * ρ ∧ ∃ w, ‖w‖ < 4 * ρ ∧ φ q.1 q.2.1 u = φ q.1 q.2.2 w}

def tt (φ : ∀ i, Fin n → E → M i) (ρ : ℝ) (q : ι × Fin n × Fin n) : E → E :=
  tau (φ q.1 q.2.1) (φ q.1 q.2.2) (4 * ρ)

theorem UA.tt_near (h : UA G I t₀ n ρ φ) {q : ι × Fin n × Fin n} {u : E} (hu : u ∈ ST φ ρ q) :
    ∀ᶠ y in 𝓝 u, y ∈ ST φ ρ q ∧ ContDiffAt ℝ ∞ (tt φ ρ q) y ∧
      φ q.1 q.2.1 y = φ q.1 q.2.2 (tt φ ρ q y) ∧ ‖tt φ ρ q y‖ < 4 * ρ := by
  obtain ⟨h1, w, hw, he⟩ := hu
  have h2 := (tau_near (h.sm q.1 q.2.1) (h.inj q.1 q.2.2)
    (h.reg q.1 q.2.2 w (by simpa using hw.le)) (by simpa using hw) he).2
  have h3 : ∀ᶠ y : E in 𝓝 u, ‖y‖ < 4 * ρ := continuous_norm.continuousAt.eventually (gt_mem_nhds h1)
  filter_upwards [h2, h3] with y hy hy'
  have h4 : ‖tt φ ρ q y‖ < 4 * ρ := mem_ball_zero_iff.mp hy.2.2
  exact ⟨⟨hy', _, h4, hy.2.1⟩, hy.1, hy.2.1, h4⟩

theorem UA.tt_pb (h : UA G I t₀ n ρ φ) {q : ι × Fin n × Fin n} {u : E} (hu : u ∈ ST φ ρ q)
    (g : Met E (M q.1)) (v w : E) : PB g (φ q.1 q.2.1) u v w =
      PB g (φ q.1 q.2.2) (tt φ ρ q u) (fderiv ℝ (tt φ ρ q) u v) (fderiv ℝ (tt φ ρ q) u w) := by
  have h1 := h.tt_near hu
  exact pb_comp g (h.sm q.1 q.2.2) h1.self_of_nhds.2.1 (h1.mono fun y hy ↦ hy.2.2.1) v w

theorem UA.tt_two (h : UA G I t₀ n ρ φ) {q : ι × Fin n × Fin n} {u : E} (hu : u ∈ ST φ ρ q) :
    ‖fderiv ℝ (tt φ ρ q) u‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have h1 := h.tt_pb hu (G q.1 t₀) v v
  have h2 := (h.cmp q.1 q.2.1 u (by simpa using hu.1.le) v).2
  have h3 := (h.cmp q.1 q.2.2 (tt φ ρ q u)
    (by simpa using (h.tt_near hu).self_of_nhds.2.2.2.le) (fderiv ℝ (tt φ ρ q) u v)).1
  have h4 : (2 / 3 * ‖fderiv ℝ (tt φ ρ q) u v‖) ^ 2 ≤ (4 / 3 * ‖v‖) ^ 2 :=
    h3.trans (h1.symm.le.trans h2)
  have h5 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h4
  linarith

theorem UA.pbd (h : UA G I t₀ n ρ φ) (h0 : t₀ ∈ I) (m : ℕ) :
    Bd m (fun _ : ι × Fin n ↦ Metric.closedBall (0 : E) (4 * ρ))
      (fun q ↦ PB (G q.1 t₀) (φ q.1 q.2)) := by
  have h1 := h.bd t₀ t₀ (by rw [Icc_self]; exact singleton_subset_iff.mpr h0) m
  have h2 : Bd m (fun _ : ι × Fin n ↦ Metric.closedBall (0 : E) (4 * ρ))
      (fun _ u ↦ (t₀, u)) := (Bd.cst t₀).prodMk (Bd.idOn (r := 4 * ρ) (fun _ x hx ↦ by simpa using hx) m)
  exact Bd.comp (g := fun q : ι × Fin n ↦ flowB (G q.1) (φ q.1 q.2)) (f := fun _ u ↦ (t₀, u)) h1 h2
    fun _ u hu ↦ ⟨⟨le_rfl, le_rfl⟩, hu⟩

theorem UA.plow (h : UA G I t₀ n ρ φ) (i : ι) (a : Fin n) {u : E}
    (hu : u ∈ Metric.closedBall (0 : E) (4 * ρ)) (w : E) :
    ‖w‖ ^ 2 ≤ 9 / 4 * PB (G i t₀) (φ i a) u w w := by
  have := (h.cmp i a u hu w).1
  change (2 / 3 * ‖w‖) ^ 2 ≤ PB (G i t₀) (φ i a) u w w at this
  nlinarith

theorem UA.gam (h : UA G I t₀ n ρ φ) (h0 : t₀ ∈ I) (m : ℕ) :
    Bd m (fun _ : ι × Fin n ↦ Metric.closedBall (0 : E) (4 * ρ))
      (fun q ↦ christoffelMap (PB (G q.1 t₀) (φ q.1 q.2))) :=
  Bd.gam (C := 9 / 4) (h.pbd h0) (by norm_num) (fun q u hu w ↦ h.plow q.1 q.2 hu w) m

theorem UA.tt_dd (h : UA G I t₀ n ρ φ) {q : ι × Fin n × Fin n} {u : E} (hu : u ∈ ST φ ρ q) (v : E) :
    fderiv ℝ (fderiv ℝ (tt φ ρ q)) u v =
      (fderiv ℝ (tt φ ρ q) u).comp (christoffelMap (PB (G q.1 t₀) (φ q.1 q.2.1)) u v) -
      (christoffelMap (PB (G q.1 t₀) (φ q.1 q.2.2)) (tt φ ρ q u) (fderiv ℝ (tt φ ρ q) u v)).comp
        (fderiv ℝ (tt φ ρ q) u) := by
  have h1 := h.tt_near hu
  ext w
  have h2 := fderiv_fderiv_metric (B := PB (G q.1 t₀) (φ q.1 q.2.1))
    (Q := PB (G q.1 t₀) (φ q.1 q.2.2)) (F := tt φ ρ q) (x := u)
    ((smooth_pb _ (h.sm _ _)).differentiable (by simp) u)
    ((smooth_pb _ (h.sm _ _)).differentiable (by simp) _) h1.self_of_nhds.2.1
    (h1.mono fun y hy v w ↦ (h.tt_pb hy.1 (G q.1 t₀) v w).symm)
    (fun v w ↦ pb_symm _ _ _ v w)
    (pos_of_low (by norm_num) (h.plow q.1 q.2.1 (by simpa using hu.1.le)))
    (pos_of_low (by norm_num) (h.plow q.1 q.2.2 (by simpa using h1.self_of_nhds.2.2.2.le))) v w
  rw [h2, ← christoffelMap_apply, ← christoffelMap_apply]
  rfl

theorem UA.tt_bd (h : UA G I t₀ n ρ φ) (h0 : t₀ ∈ I) (m : ℕ) : Bd m (ST φ ρ) (tt φ ρ) := by
  let F (q : ι × Fin n × Fin n) (u : E) : E × E × Lin E := (u, tt φ ρ q u, fderiv ℝ (tt φ ρ q) u)
  let Γa (q : ι × Fin n × Fin n) := christoffelMap (PB (G q.1 t₀) (φ q.1 q.2.1))
  let Γb (q : ι × Fin n × Fin n) := christoffelMap (PB (G q.1 t₀) (φ q.1 q.2.2))
  have ha (m : ℕ) : Bd m (fun _ ↦ Metric.closedBall (0 : E) (4 * ρ)) Γa := by
    obtain ⟨h1, C, h2⟩ := h.gam h0 m
    exact ⟨fun q ↦ h1 (q.1, q.2.1), C, fun q ↦ h2 (q.1, q.2.1)⟩
  have hb (m : ℕ) : Bd m (fun _ ↦ Metric.closedBall (0 : E) (4 * ρ)) Γb := by
    obtain ⟨h1, C, h2⟩ := h.gam h0 m
    exact ⟨fun q ↦ h1 (q.1, q.2.2), C, fun q ↦ h2 (q.1, q.2.2)⟩
  have hR (m : ℕ) := RT_bd (C := 2) (r := 4 * ρ) (fun u hu ↦ by simpa using hu) ha hb m
  have hin (q : ι × Fin n × Fin n) : MapsTo (F q) (ST φ ρ q)
      (Metric.closedBall (0 : E) (4 * ρ) ×ˢ Metric.closedBall (0 : E) (4 * ρ) ×ˢ
        Metric.closedBall (0 : Lin E) 2) := fun u hu ↦
    ⟨by simpa using hu.1.le, by simpa using (h.tt_near hu).self_of_nhds.2.2.2.le,
      by simpa using h.tt_two hu⟩
  have hs (q : ι × Fin n × Fin n) (u : E) (hu : u ∈ ST φ ρ q) : ContDiffAt ℝ ∞ (F q) u :=
    contDiffAt_id.prodMk ((h.tt_near hu).self_of_nhds.2.1.prodMk
      (smoothD (h.tt_near hu).self_of_nhds.2.1))
  have hF0 : Bd 0 (ST φ ρ) F := by
    refine Bd.zero_iff.mpr ⟨hs, max (4 * ρ) (max (4 * ρ) 2), fun q u hu ↦ ?_⟩
    have := hin q hu
    exact max_le_max (by simpa using this.1) (max_le_max (by simpa using this.2.1)
      (by simpa using this.2.2))
  have hF := Bd.auto hR hF0 hin (fun q u hu ↦ ?_) m
  · exact Bd.clm ((ContinuousLinearMap.fst ℝ E (Lin E)).comp
      (ContinuousLinearMap.snd ℝ E (E × Lin E))) hF
  · filter_upwards [h.tt_near hu] with y hy
    have h1 : HasFDerivAt (tt φ ρ q) (fderiv ℝ (tt φ ρ q) y) y := (df hy.2.1).hasFDerivAt
    have h2 : HasFDerivAt (fderiv ℝ (tt φ ρ q)) (fderiv ℝ (fderiv ℝ (tt φ ρ q)) y) y :=
      (df (smoothD hy.2.1)).hasFDerivAt
    have h3 := ((hasFDerivAt_id y).prodMk (h1.prodMk h2)).fderiv
    change fderiv ℝ (fun u ↦ (u, tt φ ρ q u, fderiv ℝ (tt φ ρ q) u)) y = _
    refine (show _ = _ from h3).trans ?_
    ext1 v
    rw [RT_apply]
    change (v, fderiv ℝ (tt φ ρ q) y v, fderiv ℝ (fderiv ℝ (tt φ ρ q)) y v) = _
    rw [h.tt_dd hy.1 v]

end Trans
end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff

namespace H3

section Bump

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure Bmp (ρ : ℝ) (β : E → ℝ) : Prop where
  sm : ContDiff ℝ ∞ β
  one : ∀ w, ‖w‖ ≤ 2 * ρ → β w = 1
  zero : ∀ w, 3 * ρ ≤ ‖w‖ → β w = 0

theorem bmp_ex {ρ : ℝ} (hρ : 0 < ρ) : ∃ β : E → ℝ, Bmp ρ β := by
  let f : ContDiffBump (0 : E) := ⟨2 * ρ, 3 * ρ, by positivity, by linarith⟩
  exact ⟨f, f.contDiff, fun w hw ↦ f.one_of_mem_closedBall (by simpa [f] using hw),
    fun w hw ↦ f.zero_of_le_dist (by simpa [f] using hw)⟩

def gb (β : E → ℝ) (w : E) : ℝ × E := (β w, β w • w)

theorem Bmp.gsm {ρ : ℝ} {β : E → ℝ} (h : Bmp ρ β) : ContDiff ℝ ∞ (gb β) :=
  h.sm.prodMk (h.sm.smul contDiff_id)

theorem Bmp.gone {ρ : ℝ} {β : E → ℝ} (h : Bmp ρ β) {w : E} (hw : ‖w‖ ≤ 2 * ρ) : gb β w = (1, w) := by
  rw [gb, h.one w hw, one_smul]

theorem Bmp.ginv {ρ δ : ℝ} {β : E → ℝ} (h : Bmp ρ β) {w u : E} (hw : ‖w‖ < 4 * ρ) (hδ : δ < 1)
    (hu : ‖gb β w - (1, u)‖ ≤ δ) : ‖w‖ < 3 * ρ ∧ ‖w - u‖ ≤ δ * (1 + 4 * ρ) := by
  have h1 : ‖β w - 1‖ ≤ δ := (norm_fst_le (gb β w - (1, u))).trans hu
  have h2 : ‖β w • w - u‖ ≤ δ := (norm_snd_le (gb β w - (1, u))).trans hu
  constructor
  · by_contra hn
    push Not at hn
    rw [h.zero w hn] at h1
    norm_num at h1
    linarith
  · have h3 : w - u = (β w • w - u) - (β w - 1) • w := by rw [sub_smul, one_smul]; abel
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have h4 : ‖β w - 1‖ * ‖w‖ ≤ δ * (4 * ρ) := by gcongr; exact (norm_nonneg _).trans h1
    linarith

end Bump

theorem Bd.single {X Y κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : X → Y} (hf : ContDiff ℝ ∞ f) {K : Set X} (hK : IsCompact K) (m : ℕ) :
    Bd m (fun _ : κ ↦ K) (fun _ ↦ f) := by
  refine Bd.ofBound (fun _ x _ ↦ hf.contDiffAt) fun l _ ↦ ?_
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := l) (leNat l)).continuousOn
  exact ⟨C, fun _ x hx ↦ hC x hx⟩

theorem Bd.pi {X Y κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {S : κ → Set X} {n m : ℕ} {f : κ → X → Fin n → Y}
    (h : ∀ b, Bd m S (fun q x ↦ f q x b)) : Bd m S f := by
  have h1 := Bd.sum (Finset.univ : Finset (Fin n)) (f := fun b q x ↦
    ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ Y) b (f q x b)) fun b _ ↦ Bd.clm _ (h b)
  refine h1.congr fun q x _ ↦ Eventually.of_forall fun y ↦ ?_
  exact (Finset.univ_sum_single (f q y)).symm

section Code

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} {M : ι → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] {G : ∀ i, ℝ → Met E (M i)} {I : Set ℝ} {t₀ : ℝ} {n : ℕ}
  {ρ : ℝ} {φ : ∀ i, Fin n → E → M i} {β : E → ℝ}

open Classical in
def code (φ : ∀ i, Fin n → E → M i) (ρ : ℝ) (β : E → ℝ) (i : ι) (y : M i) (b : Fin n) : ℝ × E :=
  if ∃ w, ‖w‖ < 4 * ρ ∧ φ i b w = y then gb β (chi (φ i b) (4 * ρ) y) else 0

theorem UA.code_of (h : UA G I t₀ n ρ φ) (i : ι) (b : Fin n) {w : E} (hw : ‖w‖ < 4 * ρ) :
    code φ ρ β i (φ i b w) b = gb β w := by
  rw [code, if_pos ⟨w, hw, rfl⟩, chi_of (h.inj i b) (by simpa using hw.le)]

theorem UA.code_inv (h : UA G I t₀ n ρ φ) (hβ : Bmp ρ β) (i : ι) (b : Fin n) {y : M i} {u : E}
    {δ : ℝ} (hδ : δ < 1) (hy : ‖code φ ρ β i y b - (1, u)‖ ≤ δ) :
    ∃ w, ‖w‖ < 3 * ρ ∧ φ i b w = y ∧ ‖w - u‖ ≤ δ * (1 + 4 * ρ) := by
  by_cases hw : ∃ w, ‖w‖ < 4 * ρ ∧ φ i b w = y
  · obtain ⟨w, hw, rfl⟩ := hw
    rw [h.code_of i b hw] at hy
    exact ⟨w, (hβ.ginv hw hδ hy).1, rfl, (hβ.ginv hw hδ hy).2⟩
  · rw [code, if_neg hw] at hy
    have h1 : ‖(0 : ℝ) - 1‖ ≤ δ := (norm_fst_le ((0 : ℝ × E) - (1, u))).trans hy
    norm_num at h1
    linarith

theorem UA.code_bd [∀ i, T2Space (M i)] (h : UA G I t₀ n ρ φ) (h0 : t₀ ∈ I) (hβ : Bmp ρ β) (m : ℕ) :
    Bd m (fun _ : ι × Fin n ↦ Metric.ball (0 : E) (4 * ρ))
      (fun q u ↦ code φ ρ β q.1 (φ q.1 q.2 u)) := by
  refine Bd.pi fun b ↦ ?_
  have h1 : Bd m (ST φ ρ) (fun q ↦ gb β ∘ tt φ ρ q) :=
    Bd.comp (Bd.single hβ.gsm (isCompact_closedBall (0 : E) (4 * ρ)) m) (h.tt_bd h0 m)
      fun q u hu ↦ by simpa using (h.tt_near hu).self_of_nhds.2.2.2.le
  have key (q : ι × Fin n) (u : E) (hu : u ∈ Metric.ball (0 : E) (4 * ρ)) :
      (u ∈ ST φ ρ (q.1, q.2, b) ∧ (fun u ↦ code φ ρ β q.1 (φ q.1 q.2 u) b) =ᶠ[𝓝 u]
        gb β ∘ tt φ ρ (q.1, q.2, b)) ∨
      (fun u ↦ code φ ρ β q.1 (φ q.1 q.2 u) b) =ᶠ[𝓝 u] fun _ ↦ 0 := by
    by_cases hw : ∃ w, ‖w‖ < 4 * ρ ∧ φ q.1 b w = φ q.1 q.2 u
    · left
      obtain ⟨w, hw, he⟩ := hw
      have hu' : u ∈ ST φ ρ (q.1, q.2, b) := ⟨by simpa using hu, w, hw, he.symm⟩
      refine ⟨hu', ?_⟩
      filter_upwards [h.tt_near hu'] with y hy
      have e1 : φ q.1 q.2 y = φ q.1 b (tt φ ρ (q.1, q.2, b) y) := hy.2.2.1
      change code φ ρ β q.1 (φ q.1 q.2 y) b = gb β (tt φ ρ (q.1, q.2, b) y)
      rw [e1, h.code_of q.1 b hy.2.2.2]
    · right
      have hK : IsClosed (φ q.1 b '' Metric.closedBall (0 : E) (3 * ρ)) :=
        ((isCompact_closedBall (0 : E) (3 * ρ)).image (h.sm q.1 b).continuous).isClosed
      have hu' : φ q.1 q.2 u ∈ (φ q.1 b '' Metric.closedBall (0 : E) (3 * ρ))ᶜ := by
        rintro ⟨w, hw1, hw2⟩
        rw [mem_closedBall_zero_iff] at hw1
        exact hw ⟨w, by linarith [h.pos], hw2⟩
      filter_upwards [(h.sm q.1 q.2).continuous.continuousAt.eventually
        (hK.isOpen_compl.mem_nhds hu')] with y hy
      by_cases hw' : ∃ w, ‖w‖ < 4 * ρ ∧ φ q.1 b w = φ q.1 q.2 y
      · obtain ⟨w, hw1, hw2⟩ := hw'
        have h3 : 3 * ρ ≤ ‖w‖ := by
          by_contra hn
          push Not at hn
          exact hy ⟨w, by simpa using hn.le, hw2⟩
        rw [← hw2, h.code_of q.1 b hw1, gb, hβ.zero w h3, zero_smul]
        rfl
      · rw [code, if_neg hw']
  obtain ⟨h2, C, h3⟩ := h1
  refine ⟨fun q u hu ↦ ?_, max C 0, fun q u hu l hl ↦ ?_⟩
  · rcases key q u hu with ⟨h4, h5⟩ | h5
    · exact (h2 _ u h4).congr_of_eventuallyEq h5
    · exact contDiffAt_const.congr_of_eventuallyEq h5
  · rcases key q u hu with ⟨h4, h5⟩ | h5
    · rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h5 l).self_of_nhds]
      exact (h3 _ u h4 l hl).trans (le_max_left _ _)
    · rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h5 l).self_of_nhds]
      refine le_trans (le_of_eq ?_) (le_max_right C 0)
      rw [iteratedFDeriv_zero_fun]
      simp

theorem UA.code_chain [∀ i, T2Space (M i)] (h : UA G I t₀ n ρ φ) (h0 : t₀ ∈ I) (hβ : Bmp ρ β)
    (i : ι) (a b : Fin n) {u w : E} (hu : ‖u‖ < 4 * ρ) (hw : ‖w‖ < 4 * ρ) (he : φ i a u = φ i b w)
    (η : E) : ∃ ξ, fderiv ℝ (fun u ↦ code φ ρ β i (φ i a u)) u η =
      fderiv ℝ (fun u ↦ code φ ρ β i (φ i b u)) w ξ := by
  have hu' : u ∈ ST φ ρ (i, a, b) := ⟨hu, w, hw, he⟩
  have h1 := h.tt_near hu'
  have h2 : tt φ ρ (i, a, b) u = w := by
    refine h.inj i b (by simpa using h1.self_of_nhds.2.2.2.le) (by simpa using hw.le) ?_
    rw [← he]
    exact h1.self_of_nhds.2.2.1.symm
  have h3 : (fun u ↦ code φ ρ β i (φ i a u)) =ᶠ[𝓝 u]
      fun u ↦ (fun u ↦ code φ ρ β i (φ i b u)) (tt φ ρ (i, a, b) u) := by
    filter_upwards [h1] with y hy
    have e1 : φ i a y = φ i b (tt φ ρ (i, a, b) y) := hy.2.2.1
    change code φ ρ β i (φ i a y) = code φ ρ β i (φ i b (tt φ ρ (i, a, b) y))
    rw [e1]
  have h4 : ContDiffAt ℝ ∞ (fun u ↦ code φ ρ β i (φ i b u)) (tt φ ρ (i, a, b) u) := by
    rw [h2]
    exact (h.code_bd h0 hβ 0).1 (i, b) w (by simpa using hw)
  refine ⟨fderiv ℝ (tt φ ρ (i, a, b)) u η, ?_⟩
  rw [h3.fderiv_eq, dcomp (df h4) (df h1.self_of_nhds.2.1), h2]

end Code
end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff

namespace H3

theorem Bd.reidx {X Y κ κ' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {S : κ → Set X} {m : ℕ} {g : κ → X → Y} (f : κ' → κ) (h : Bd m S g) :
    Bd m (fun q ↦ S (f q)) (fun q ↦ g (f q)) := by
  obtain ⟨h1, C, h2⟩ := h
  exact ⟨fun q ↦ h1 (f q), C, fun q ↦ h2 (f q)⟩

section Seq

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] {G : ∀ i, ℝ → Met E (M i)} {I : Set ℝ} {t₀ : ℝ} {n : ℕ}
  {ρ : ℝ} {φ : ∀ i, Fin n → E → M i} {β : E → ℝ}

structure Lm (G : ∀ i : ℕ, ℝ → Met E (M i)) (I : Set ℝ) (t₀ : ℝ) (n : ℕ) (ρ : ℝ)
    (φ : ∀ i, Fin n → E → M i) (β : E → ℝ) (cc : Fin n → ℝ × E → Fin n → ℝ × E)
    (BB : Fin n → ℝ × (ℝ × E) → Bil E) : Prop where
  ua : UA G I t₀ n ρ φ
  bmp : Bmp ρ β
  op : IsOpen I
  t0 : t₀ ∈ I
  csm : ∀ a s u, ‖u‖ < 4 * ρ → ContDiffAt ℝ ∞ (cc a) (s, u)
  bsm : ∀ a s t u, t ∈ I → ‖u‖ < 4 * ρ → ContDiffAt ℝ ∞ (BB a) (s, (t, u))
  ceq : ∀ (i : ℕ) a u, ‖u‖ < 4 * ρ → cc a (1 / ((i : ℝ) + 1), u) = code φ ρ β i (φ i a u)
  beq : ∀ (i : ℕ) a t u, t ∈ I → ‖u‖ < 4 * ρ →
    BB a (1 / ((i : ℝ) + 1), (t, u)) = flowB (G i) (φ i a) (t, u)

theorem UA.sub (h : UA G I t₀ n ρ φ) (k : ℕ → ℕ) :
    UA (M := fun i ↦ M (k i)) (fun i ↦ G (k i)) I t₀ n ρ (fun i ↦ φ (k i)) where
  pos := h.pos
  sm := fun i ↦ h.sm (k i)
  reg := fun i ↦ h.reg (k i)
  inj := fun i ↦ h.inj (k i)
  cov := fun i ↦ h.cov (k i)
  cmp := fun i ↦ h.cmp (k i)
  bd := fun c d hcd m ↦ Bd.reidx (fun q : ℕ × Fin n ↦ (k q.1, q.2)) (h.bd c d hcd m)
  low := fun c d hcd ↦ by
    obtain ⟨C, hC⟩ := h.low c d hcd
    exact ⟨C, fun i ↦ hC (k i)⟩

theorem UA.dat_bd [∀ i, T2Space (M i)] (h : UA G I t₀ n ρ φ) (h0 : t₀ ∈ I) (hβ : Bmp ρ β)
    {c d : ℝ} (hcd : Icc c d ⊆ I) (m : ℕ) :
    Bd m (fun _ : ℕ ↦ Icc c d ×ˢ Metric.ball (0 : E) (4 * ρ))
      (fun i x a ↦ (code φ ρ β i (φ i a x.2), flowB (G i) (φ i a) x)) := by
  refine Bd.pi fun a ↦ Bd.prodMk ?_ ?_
  · have h1 := Bd.reidx (fun i : ℕ ↦ (i, a)) (h.code_bd h0 hβ m)
    have h2 : Bd m (fun _ : ℕ ↦ Icc c d ×ˢ Metric.ball (0 : E) (4 * ρ)) (fun _ x ↦ x.2) := by
      refine Bd.clm (ContinuousLinearMap.snd ℝ ℝ E) (Bd.idOn (r := max (max |c| |d|) (4 * ρ)) ?_ m)
      rintro _ ⟨t, u⟩ ⟨ht, hu⟩
      exact max_le_max (abs_le_max_abs_abs ht.1 ht.2) (by simpa using (mem_ball_zero_iff.mp hu).le)
    exact Bd.comp (g := fun i u ↦ code φ ρ β i (φ i a u)) (f := fun _ (x : ℝ × E) ↦ x.2) h1 h2
      fun _ (x : ℝ × E) (hx : x ∈ Icc c d ×ˢ Metric.ball (0 : E) (4 * ρ)) ↦ hx.2
  · exact (Bd.reidx (fun i : ℕ ↦ (i, a)) (h.bd c d hcd m)).subset
      fun _ x hx ↦ ⟨hx.1, Metric.ball_subset_closedBall hx.2⟩

theorem lm_ex [∀ i, T2Space (M i)] (h : UA G I t₀ n ρ φ) (hop : IsOpen I) (hoc : I.OrdConnected)
    (h0 : t₀ ∈ I) : ∃ (β : E → ℝ) (k : ℕ → ℕ) (cc : Fin n → ℝ × E → Fin n → ℝ × E)
      (BB : Fin n → ℝ × (ℝ × E) → Bil E), StrictMono k ∧
      Lm (M := fun i ↦ M (k i)) (fun i ↦ G (k i)) I t₀ n ρ (fun i ↦ φ (k i)) β cc BB := by
  obtain ⟨β, hβ⟩ := bmp_ex (E := E) h.pos
  have ho : IsOpen (I ×ˢ Metric.ball (0 : E) (4 * ρ)) := hop.prod Metric.isOpen_ball
  haveI f1 : Module.Finite ℝ (Bil E) := inferInstance
  haveI f2 : Module.Finite ℝ ((Fin n → ℝ × E) × Bil E) := inferInstance
  haveI f3 : Module.Finite ℝ (Fin n → (Fin n → ℝ × E) × Bil E) := Module.Finite.pi
  obtain ⟨k, F, hk, hF, he⟩ := interp ho
    (f := fun i (x : ℝ × E) (a : Fin n) ↦ (code φ ρ β i (φ i a x.2), flowB (G i) (φ i a) x))
    (fun i x hx ↦ ((h.dat_bd h0 hβ (c := x.1) (d := x.1)
      (by rw [Icc_self]; exact singleton_subset_iff.mpr hx.1) 0).1 i x
      ⟨⟨le_rfl, le_rfl⟩, hx.2⟩).contDiffWithinAt) (by
    intro K hK hKc m
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, fun _ _ hx ↦ absurd hx (notMem_empty _)⟩
    obtain ⟨c, hc⟩ := (hKc.image continuous_fst).exists_isLeast (hne.image _)
    obtain ⟨d, hd⟩ := (hKc.image continuous_fst).exists_isGreatest (hne.image _)
    have hs : Prod.fst '' K ⊆ I := by rintro _ ⟨x, hx, rfl⟩; exact (hK hx).1
    obtain ⟨-, C, hC⟩ := h.dat_bd h0 hβ (hoc.out (hs hc.1) (hs hd.1)) m
    exact ⟨C, fun i x hx ↦ hC i x
      ⟨⟨hc.2 (mem_image_of_mem _ hx), hd.2 (mem_image_of_mem _ hx)⟩, (hK hx).2⟩ m le_rfl⟩)
  have hFa (s t : ℝ) (u : E) (ht : t ∈ I) (hu : ‖u‖ < 4 * ρ) : ContDiffAt ℝ ∞ F (s, (t, u)) :=
    hF.contDiffAt ((isOpen_univ.prod ho).mem_nhds ⟨mem_univ _, ht, by simpa using hu⟩)
  refine ⟨β, k, fun a p ↦ (F (p.1, (t₀, p.2)) a).1, fun a p ↦ (F p a).2, hk, h.sub k, hβ, hop, h0,
    fun a s u hu ↦ ?_, fun a s t u ht hu ↦ ?_, fun i a u hu ↦ ?_, fun i a t u ht hu ↦ ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ F (p.1, (t₀, p.2))) (s, u) :=
      (hFa s t₀ u h0 hu).comp (s, u)
        (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
    exact (contDiffAt_pi.mp h1 a).fst
  · exact (contDiffAt_pi.mp (hFa s t u ht hu) a).snd
  · have h1 := he i (t₀, u) ⟨h0, by simpa using hu⟩
    exact congrArg (fun q ↦ (q a).1) h1
  · have h1 := he i (t, u) ⟨ht, by simpa using hu⟩
    exact congrArg (fun q ↦ (q a).2) h1

theorem s_tends : Tendsto (fun i : ℕ ↦ 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {cc : Fin n → ℝ × E → Fin n → ℝ × E} {BB : Fin n → ℝ × (ℝ × E) → Bil E}

theorem Lm.c0 (h : Lm G I t₀ n ρ φ β cc BB) (a : Fin n) {u : E} (hu : ‖u‖ < 4 * ρ) :
    cc a (0, u) a = gb β u := by
  have h1 : Tendsto (fun i : ℕ ↦ cc a (1 / ((i : ℝ) + 1), u)) atTop (𝓝 (cc a (0, u))) :=
    (h.csm a 0 u hu).continuousAt.tendsto.comp (s_tends.prodMk_nhds tendsto_const_nhds)
  have h2 := ((continuous_apply a).tendsto _).comp h1
  refine tendsto_nhds_unique h2 ?_
  have h3 : ((fun f : Fin n → ℝ × E ↦ f a) ∘ fun i : ℕ ↦ cc a (1 / ((i : ℝ) + 1), u)) =
      fun _ ↦ gb β u := by
    funext i
    rw [Function.comp_apply, h.ceq i a u hu, h.ua.code_of i a hu]
  rw [h3]
  exact tendsto_const_nhds

theorem Lm.b0 (h : Lm G I t₀ n ρ φ β cc BB) (a : Fin n) {t : ℝ} {u : E} (ht : t ∈ I)
    (hu : ‖u‖ < 4 * ρ) : (∀ v w, BB a (0, (t, u)) v w = BB a (0, (t, u)) w v) ∧
      ∀ w ≠ 0, 0 < BB a (0, (t, u)) w w := by
  have h1 : Tendsto (fun i : ℕ ↦ BB a (1 / ((i : ℝ) + 1), (t, u))) atTop (𝓝 (BB a (0, (t, u)))) :=
    (h.bsm a 0 t u ht hu).continuousAt.tendsto.comp (s_tends.prodMk_nhds tendsto_const_nhds)
  have h2 (v w : E) : Tendsto (fun i : ℕ ↦ BB a (1 / ((i : ℝ) + 1), (t, u)) v w) atTop
      (𝓝 (BB a (0, (t, u)) v w)) := by
    have e : Continuous fun b : Bil E ↦ b v w :=
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)).continuous
    exact (e.tendsto _).comp h1
  constructor
  · intro v w
    refine tendsto_nhds_unique (h2 v w) ((h2 w v).congr fun i ↦ ?_)
    rw [h.beq i a t u ht hu]
    exact pb_symm _ _ _ _ _
  · obtain ⟨C, hC⟩ := h.ua.low t t (by rw [Icc_self]; exact singleton_subset_iff.mpr ht)
    refine pos_of_low (le_max_right C 0) fun w ↦ ?_
    refine ge_of_tendsto ((h2 w w).const_mul (max C 0)) (Eventually.of_forall fun i ↦ ?_)
    rw [h.beq i a t u ht hu]
    have h3 := hC i a (t, u) ⟨⟨le_rfl, le_rfl⟩, by simpa using hu.le⟩ w
    have h4 : 0 ≤ flowB (G i) (φ i a) (t, u) w w := by
      by_cases hz : dm (φ i a) u w = 0
      · change 0 ≤ (G i t).inner (φ i a u) (dm (φ i a) u w) (dm (φ i a) u w)
        rw [hz]
        exact (map_zero ((G i t).inner (φ i a u) (0 : TangentSpace 𝓘(ℝ, E) (φ i a u)))).ge
      · exact ((G i t).pos (φ i a u) _ hz).le
    exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) h4)

end Seq
end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff

namespace H3

theorem cpt_unif {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K) {P : X → ℝ → Prop}
    (hP : ∀ x r r', 0 < r' → r' ≤ r → P x r → P x r')
    (h : ∀ x ∈ K, ∃ r > 0, ∀ y, dist y x < r → P y r) : ∃ r > 0, ∀ x ∈ K, P x r := by
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun r x ↦ 0 < r → P x r) (fun x hx ↦ by
      obtain ⟨r, hr, h2⟩ := h x hx
      have h4 : ∀ᶠ z : ℝ × X in 𝓝 (0, x), z.1 < r :=
        continuous_fst.continuousAt.eventually (gt_mem_nhds hr)
      have h5 : ∀ᶠ z : ℝ × X in 𝓝 (0, x), z.2 ∈ Metric.ball x r :=
        (continuous_snd.tendsto ((0 : ℝ), x)).eventually (Metric.ball_mem_nhds x hr)
      have h3 : ∀ᶠ z : ℝ × X in 𝓝 (0, x), z.1 < r ∧ dist z.2 x < r := h4.and h5
      filter_upwards [h3] with z hz hz0
      exact hP _ _ _ hz0 hz.1.le (h2 _ hz.2))
  obtain ⟨r, h2, hr⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨r, hr, fun x hx ↦ h2 x hx hr⟩

theorem fin_unif {n : ℕ} {P : Fin n → ℝ → Prop} (hP : ∀ a r r', 0 < r' → r' ≤ r → P a r → P a r')
    (h : ∀ a, ∃ r > 0, P a r) : ∃ r > 0, ∀ a, P a r := by
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a, P a r := by
    refine eventually_all.mpr fun a ↦ ?_
    obtain ⟨r, hr, h2⟩ := h a
    filter_upwards [Ioc_mem_nhdsGT hr] with s hs
    exact hP a _ _ hs.1 hs.2 h2
  obtain ⟨r, h2, hr⟩ := (h1.and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨r, hr, h2⟩

section Ip

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def ip : (Fin n → ℝ × E) →L[ℝ] (Fin n → ℝ × E) →L[ℝ] ℝ := ∑ b : Fin n,
  ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      ((ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.proj b))
      ((ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.proj b)) +
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
      ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.proj b))
      ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.proj b)))

theorem ip_apply (x y : Fin n → ℝ × E) :
    ip x y = ∑ b, ((x b).1 * (y b).1 + inner ℝ (x b).2 (y b).2) := by
  simp only [ip, ContinuousLinearMap.sum_apply]
  rfl

theorem ip_low (x : Fin n → ℝ × E) (a : Fin n) : ‖(x a).2‖ ^ 2 ≤ ip x x := by
  rw [ip_apply]
  have h (b : Fin n) : 0 ≤ (x b).1 * (x b).1 + inner ℝ (x b).2 (x b).2 :=
    add_nonneg (mul_self_nonneg _) real_inner_self_nonneg
  refine le_trans ?_ (Finset.single_le_sum (fun b _ ↦ h b) (Finset.mem_univ a))
  rw [real_inner_self_eq_norm_sq]
  linarith [mul_self_nonneg (x a).1]

end Ip

section Sol

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {ρ : ℝ} {c : ℝ × E → Fin n → ℝ × E} {a : Fin n} {u₀ : E}

structure Cod (c : ℝ × E → Fin n → ℝ × E) (a : Fin n) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  sm : ∀ s u, ‖u‖ < 4 * ρ → ContDiffAt ℝ ∞ c (s, u)
  z0 : ∀ u, ‖u‖ ≤ 2 * ρ → c (0, u) a = (1, u)

def Ph (c : ℝ × E → Fin n → ℝ × E) (q : ((ℝ × ℝ) × E) × E) : E →L[ℝ] ℝ :=
  ((ip (c (q.1.1.1, q.1.2) - c (q.1.1.2, q.2))).comp (fderiv ℝ c (q.1.1.2, q.2))).comp
    (ContinuousLinearMap.inr ℝ ℝ E)

theorem Ph_apply (q : ((ℝ × ℝ) × E) × E) (η : E) : Ph c q η =
    ip (c (q.1.1.1, q.1.2) - c (q.1.1.2, q.2)) (fderiv ℝ c (q.1.1.2, q.2) (0, η)) := rfl

theorem Cod.ph_sm (h : Cod c a ρ) {q : ((ℝ × ℝ) × E) × E} (h1 : ‖q.1.2‖ < 4 * ρ)
    (h2 : ‖q.2‖ < 4 * ρ) : ContDiffAt ℝ ∞ (Ph c) q := by
  have f1 : ContDiffAt ℝ ∞ (fun q : ((ℝ × ℝ) × E) × E ↦ c (q.1.1.1, q.1.2)) q :=
    (h.sm q.1.1.1 q.1.2 h1).comp (f := fun q : ((ℝ × ℝ) × E) × E ↦ (q.1.1.1, q.1.2)) q (by fun_prop)
  have f2 : ContDiffAt ℝ ∞ (fun q : ((ℝ × ℝ) × E) × E ↦ c (q.1.1.2, q.2)) q :=
    (h.sm q.1.1.2 q.2 h2).comp (f := fun q : ((ℝ × ℝ) × E) × E ↦ (q.1.1.2, q.2)) q (by fun_prop)
  have f3 : ContDiffAt ℝ ∞ (fun q : ((ℝ × ℝ) × E) × E ↦ fderiv ℝ c (q.1.1.2, q.2)) q :=
    (smoothD (h.sm q.1.1.2 q.2 h2)).comp (f := fun q : ((ℝ × ℝ) × E) × E ↦ (q.1.1.2, q.2)) q
      (by fun_prop)
  have g1 : ContDiffAt ℝ ∞ (fun q : ((ℝ × ℝ) × E) × E ↦
      (ip : (Fin n → ℝ × E) →L[ℝ] (Fin n → ℝ × E) →L[ℝ] ℝ) (c (q.1.1.1, q.1.2) - c (q.1.1.2, q.2))) q :=
    ContDiffAt.comp (g := fun x : Fin n → ℝ × E ↦
      (ip : (Fin n → ℝ × E) →L[ℝ] (Fin n → ℝ × E) →L[ℝ] ℝ) x) q
      (ContinuousLinearMap.contDiff _).contDiffAt (f1.sub f2)
  have g2 : ContDiffAt ℝ ∞ (fun _ : ((ℝ × ℝ) × E) × E ↦ ContinuousLinearMap.inr ℝ ℝ E) q :=
    contDiffAt_const
  exact (g1.clm_comp f3).clm_comp g2

theorem Cod.dc (h : Cod c a ρ) (hu : ‖u₀‖ < 2 * ρ) (η : E) :
    (fderiv ℝ c (0, u₀) (0, η)) a = (0, η) := by
  have h4 : ‖u₀‖ < 4 * ρ := by linarith [h.pos]
  have h1 : HasFDerivAt (fun u : E ↦ c (0, u) a) (((ContinuousLinearMap.proj a).comp
      (fderiv ℝ c (0, u₀))).comp (ContinuousLinearMap.inr ℝ ℝ E)) u₀ := by
    have e1 : HasFDerivAt c (fderiv ℝ c (0, u₀)) (0, u₀) := (df (h.sm 0 u₀ h4)).hasFDerivAt
    have e2 : HasFDerivAt (fun u : E ↦ ((0 : ℝ), u)) (ContinuousLinearMap.inr ℝ ℝ E) u₀ :=
      hasFDerivAt_prodMk_right 0 u₀
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ × E) a).hasFDerivAt.comp u₀
      (e1.comp u₀ e2)
  have h2 : HasFDerivAt (fun u : E ↦ c (0, u) a) (ContinuousLinearMap.inr ℝ ℝ E) u₀ := by
    refine (hasFDerivAt_prodMk_right (1 : ℝ) u₀).congr_of_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hu)] with u hu'
    exact h.z0 u hu'.le
  exact DFunLike.congr_fun (h1.unique h2) η

theorem Cod.ph_d (h : Cod c a ρ) (hu : ‖u₀‖ < 2 * ρ) (ζ₁ ζ₂ η : E) :
    fderiv ℝ (Ph c) (((0, 0), u₀), u₀) (((0, 0), ζ₁), ζ₂) η =
      ip (fderiv ℝ c (0, u₀) (0, ζ₁) - fderiv ℝ c (0, u₀) (0, ζ₂)) (fderiv ℝ c (0, u₀) (0, η)) := by
  have h4 : ‖u₀‖ < 4 * ρ := by linarith [h.pos]
  let q₀ : ((ℝ × ℝ) × E) × E := (((0, 0), u₀), u₀)
  have hc : HasFDerivAt c (fderiv ℝ c (0, u₀)) (0, u₀) := (df (h.sm 0 u₀ h4)).hasFDerivAt
  let P1 : ((ℝ × ℝ) × E) × E →L[ℝ] ℝ × E :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E)).comp
        (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × E) E)).prod ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) E).comp
          (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × E) E))
  let P2 : ((ℝ × ℝ) × E) × E →L[ℝ] ℝ × E :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E)).comp
        (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × E) E)).prod (ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × E) E)
  have f1 : HasFDerivAt (fun q : ((ℝ × ℝ) × E) × E ↦ (q.1.1.1, q.1.2)) P1 q₀ := P1.hasFDerivAt
  have f2 : HasFDerivAt (fun q : ((ℝ × ℝ) × E) × E ↦ (q.1.1.2, q.2)) P2 q₀ := P2.hasFDerivAt
  have hA := (HasFDerivAt.comp (g := c) q₀ hc f1).sub (HasFDerivAt.comp (g := c) q₀ hc f2)
  have hB : DifferentiableAt ℝ (fun q : ((ℝ × ℝ) × E) × E ↦ fderiv ℝ c (q.1.1.2, q.2) (0, η)) q₀ := by
    have e1 : ContDiffAt ℝ ∞ (fun q : ((ℝ × ℝ) × E) × E ↦ fderiv ℝ c (q.1.1.2, q.2)) q₀ :=
      (smoothD (h.sm 0 u₀ h4)).comp (f := fun q : ((ℝ × ℝ) × E) × E ↦ (q.1.1.2, q.2)) q₀ (by fun_prop)
    exact df (e1.clm_apply contDiffAt_const)
  have hm := (ip (E := E) (n := n)).hasFDerivAt_of_bilinear hA hB.hasFDerivAt
  have e2 : fderiv ℝ (Ph c) q₀ (((0, 0), ζ₁), ζ₂) η =
      fderiv ℝ (fun q ↦ Ph c q η) q₀ (((0, 0), ζ₁), ζ₂) :=
    (dac (df (h.ph_sm (q := q₀) h4 h4)) η _).symm
  rw [e2]
  have e3 : HasFDerivAt (fun q ↦ Ph c q η) _ q₀ := hm
  rw [e3.fderiv]
  change ip (c (0, u₀) - c (0, u₀)) _ + ip _ _ = _
  rw [sub_self, map_zero, ContinuousLinearMap.zero_apply, zero_add]
  rfl

theorem inv_neg {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {L : F →L[ℝ] F'} (h : (-L).IsInvertible) : L.IsInvertible := by
  obtain ⟨e, he⟩ := h
  refine ⟨(ContinuousLinearEquiv.neg ℝ).trans e, ?_⟩
  ext x
  have h1 : e (-x) = (-L) (-x) := DFunLike.congr_fun he (-x)
  change e (-x) = L x
  rw [h1]
  simp

structure Imp (Φ : ((ℝ × ℝ) × E) × E → E →L[ℝ] ℝ) (u₀ : E) (v₀ : (ℝ × ℝ) × E → E) : Prop where
  base : v₀ ((0, 0), u₀) = u₀
  sm : ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), u₀), ContDiffAt ℝ ∞ v₀ p
  eq : ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), u₀), Φ (p, v₀ p) = 0
  uni : ∀ᶠ q in 𝓝 ((((0 : ℝ), (0 : ℝ)), u₀), u₀), Φ q = 0 → v₀ q.1 = q.2

theorem imp_ex {Φ : ((ℝ × ℝ) × E) × E → E →L[ℝ] ℝ}
    (he : ∀ᶠ q in 𝓝 ((((0 : ℝ), (0 : ℝ)), u₀), u₀), ContDiffAt ℝ ∞ Φ q)
    (h0 : Φ (((0, 0), u₀), u₀) = 0)
    (hi : (fderiv ℝ Φ (((0, 0), u₀), u₀) ∘L .inr ℝ ((ℝ × ℝ) × E) E).IsInvertible) :
    ∃ v₀, Imp Φ u₀ v₀ := by
  have hs := he.self_of_nhds
  let v₀ := hs.implicitFunction (by simp) hi
  have b0 : v₀ ((0, 0), u₀) = u₀ := hs.implicitFunction_apply_self (by simp) hi
  have s0 : ContDiffAt ℝ ∞ v₀ ((0, 0), u₀) := hs.contDiffAt_implicitFunction (by simp) hi
  have e0 : ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), u₀), Φ (p, v₀ p) = 0 := by
    filter_upwards [hs.eventually_apply_implicitFunction (by simp) hi] with p hp
    exact hp.trans h0
  have n0 : ∀ᶠ q in 𝓝 ((((0 : ℝ), (0 : ℝ)), u₀), u₀), Φ q = 0 → v₀ q.1 = q.2 := by
    filter_upwards [hs.eventually_apply_eq_iff_implicitFunction (by simp) hi] with q hq hq'
    exact hq.mp (by rw [hq', h0])
  refine ⟨v₀, b0, ?_, e0, n0⟩
  have k : Tendsto (fun p ↦ (p, v₀ p)) (𝓝 (((0 : ℝ), (0 : ℝ)), u₀)) (𝓝 (((0, 0), u₀), u₀)) := by
    have k1 : ContinuousAt (fun p ↦ (p, v₀ p)) (((0 : ℝ), (0 : ℝ)), u₀) :=
      continuousAt_id.prodMk s0.continuousAt
    have k2 := k1.tendsto
    rwa [b0] at k2
  have hi' : ∀ᶠ q in 𝓝 ((((0 : ℝ), (0 : ℝ)), u₀), u₀),
      (fderiv ℝ Φ q ∘L .inr ℝ ((ℝ × ℝ) × E) E).IsInvertible := by
    have h1 : ContinuousAt (fun q ↦ fderiv ℝ Φ q ∘L .inr ℝ ((ℝ × ℝ) × E) E)
        ((((0 : ℝ), (0 : ℝ)), u₀), u₀) := ((smoothD hs).clm_comp contDiffAt_const).continuousAt
    obtain ⟨L, hL⟩ := hi
    refine h1.eventually ?_
    change ∀ᶠ V in 𝓝 (fderiv ℝ Φ (((0, 0), u₀), u₀) ∘L .inr ℝ ((ℝ × ℝ) × E) E), V.IsInvertible
    rw [← hL]
    filter_upwards [L.nhds] with V hV
    exact hV
  filter_upwards [k.eventually he, k.eventually hi', k.eventually (eventually_eventually_nhds.mpr n0),
    e0] with p h1 h2 h3 h4
  refine (h1.contDiffAt_implicitFunction (by simp) h2).congr_of_eventuallyEq ?_
  have k1 : ContinuousAt (fun p' ↦ (p', h1.implicitFunction (by simp) h2 p')) p :=
    continuousAt_id.prodMk (h1.contDiffAt_implicitFunction (by simp) h2).continuousAt
  have k2 := k1.tendsto
  rw [show h1.implicitFunction (by simp) h2 p = v₀ p from
    h1.implicitFunction_apply_self (by simp) h2] at k2
  filter_upwards [h1.eventually_apply_implicitFunction (by simp) h2, k2.eventually h3] with p' h7 h8
  exact h8 (h7.trans h4)

theorem Cod.ph_ev (h : Cod c a ρ) (hu : ‖u₀‖ < 4 * ρ) :
    ∀ᶠ q in 𝓝 ((((0 : ℝ), (0 : ℝ)), u₀), u₀), ‖q.1.2‖ < 4 * ρ ∧ ‖q.2‖ < 4 * ρ ∧
      ContDiffAt ℝ ∞ (Ph c) q := by
  have h1 : ∀ᶠ q in 𝓝 ((((0 : ℝ), (0 : ℝ)), u₀), u₀), ‖q.1.2‖ < 4 * ρ :=
    (Continuous.tendsto (f := fun q : ((ℝ × ℝ) × E) × E ↦ ‖q.1.2‖) (by fun_prop) _).eventually
      (gt_mem_nhds hu)
  have h2 : ∀ᶠ q in 𝓝 ((((0 : ℝ), (0 : ℝ)), u₀), u₀), ‖q.2‖ < 4 * ρ :=
    (Continuous.tendsto (f := fun q : ((ℝ × ℝ) × E) × E ↦ ‖q.2‖) (by fun_prop) _).eventually
      (gt_mem_nhds hu)
  filter_upwards [h1, h2] with q h3 h4
  exact ⟨h3, h4, h.ph_sm h3 h4⟩

theorem Cod.base0 : Ph c ((((0 : ℝ), (0 : ℝ)), u₀), u₀) = 0 := by
  ext η
  rw [Ph_apply]
  simp

theorem Cod.pos0 (h : Cod c a ρ) (hu : ‖u₀‖ < 2 * ρ) {ζ : E} (hζ : ζ ≠ 0) :
    0 < ip (fderiv ℝ c (0, u₀) (0, ζ)) (fderiv ℝ c (0, u₀) (0, ζ)) := by
  refine lt_of_lt_of_le ?_ (ip_low _ a)
  rw [h.dc hu ζ]
  exact pow_pos (norm_pos_iff.mpr hζ) 2

theorem Cod.imp (h : Cod c a ρ) (hu : ‖u₀‖ < 2 * ρ) : ∃ v₀, Imp (Ph c) u₀ v₀ := by
  have h4 : ‖u₀‖ < 4 * ρ := by linarith [h.pos]
  refine imp_ex ((h.ph_ev h4).mono fun q hq ↦ hq.2.2) Cod.base0 (inv_neg ?_)
  refine invertible_positive _ fun ζ hζ ↦ ?_
  change 0 < -(fderiv ℝ (Ph c) (((0, 0), u₀), u₀) (((0, 0), 0), ζ) ζ)
  rw [h.ph_d hu 0 ζ ζ]
  have : fderiv ℝ c (0, u₀) (0, (0 : E)) = 0 := (fderiv ℝ c (0, u₀)).map_zero
  rw [this, zero_sub, map_neg, ContinuousLinearMap.neg_apply, neg_neg]
  exact h.pos0 hu hζ

def Phs (c : ℝ × E → Fin n → ℝ × E) (q : ((ℝ × ℝ) × E) × E) : E →L[ℝ] ℝ :=
  Ph c ((q.1.1, q.2), q.1.2)

theorem Cod.imps (h : Cod c a ρ) (hu : ‖u₀‖ < 2 * ρ) : ∃ v₀, Imp (Phs c) u₀ v₀ := by
  have h4 : ‖u₀‖ < 4 * ρ := by linarith [h.pos]
  let sw : ((ℝ × ℝ) × E) × E →L[ℝ] ((ℝ × ℝ) × E) × E :=
    (((ContinuousLinearMap.fst ℝ (ℝ × ℝ) E).comp (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × E) E)).prod
      (ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × E) E)).prod
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) E).comp (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × E) E))
  have h1 : ContDiffAt ℝ ∞ (Ph c) (sw (((0, 0), u₀), u₀)) :=
    h.ph_sm (q := (((0, 0), u₀), u₀)) h4 h4
  have h2 : HasFDerivAt (Phs c) ((fderiv ℝ (Ph c) (((0, 0), u₀), u₀)).comp sw) (((0, 0), u₀), u₀) :=
    HasFDerivAt.comp (g := Ph c) (f := sw) _ (df h1).hasFDerivAt sw.hasFDerivAt
  have h3 : ∀ᶠ q in 𝓝 ((((0 : ℝ), (0 : ℝ)), u₀), u₀), ContDiffAt ℝ ∞ (Phs c) q := by
    filter_upwards [h.ph_ev h4] with q hq
    exact ContDiffAt.comp (g := Ph c) (f := sw) q (h.ph_sm (q := sw q) hq.2.1 hq.1)
      sw.contDiff.contDiffAt
  refine imp_ex h3 Cod.base0 ?_
  refine invertible_positive _ fun ζ hζ ↦ ?_
  rw [h2.fderiv]
  change 0 < fderiv ℝ (Ph c) (((0, 0), u₀), u₀) (((0, 0), ζ), 0) ζ
  rw [h.ph_d hu ζ 0 ζ]
  have : fderiv ℝ c (0, u₀) (0, (0 : E)) = 0 := (fderiv ℝ c (0, u₀)).map_zero
  rw [this, sub_zero]
  exact h.pos0 hu hζ

theorem Imp.dinv {v₀ : (ℝ × ℝ) × E → E} (h : Imp (Ph c) u₀ v₀) :
    ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), u₀),
      (fderiv ℝ v₀ p ∘L .inr ℝ (ℝ × ℝ) E).IsInvertible := by
  have h1 : ContinuousAt (fun p ↦ fderiv ℝ v₀ p ∘L .inr ℝ (ℝ × ℝ) E) (((0 : ℝ), (0 : ℝ)), u₀) :=
    ((smoothD h.sm.self_of_nhds).clm_comp contDiffAt_const).continuousAt
  refine h1.eventually (ev_inv ?_)
  have h2 : HasFDerivAt (fun u : E ↦ v₀ ((0, 0), u))
      (fderiv ℝ v₀ ((0, 0), u₀) ∘L .inr ℝ (ℝ × ℝ) E) u₀ :=
    (df h.sm.self_of_nhds).hasFDerivAt.comp u₀ (hasFDerivAt_prodMk_right ((0 : ℝ), (0 : ℝ)) u₀)
  have h3 : HasFDerivAt (fun u : E ↦ v₀ ((0, 0), u)) (ContinuousLinearMap.id ℝ E) u₀ := by
    refine (hasFDerivAt_id u₀).congr_of_eventuallyEq ?_
    have h4 : Tendsto (fun u : E ↦ ((((0 : ℝ), (0 : ℝ)), u), u)) (𝓝 u₀) (𝓝 (((0, 0), u₀), u₀)) :=
      (Continuous.tendsto (by fun_prop) u₀)
    filter_upwards [h4.eventually h.uni] with u hu
    exact hu Cod.base0
  change (fderiv ℝ v₀ ((0, 0), u₀) ∘L .inr ℝ (ℝ × ℝ) E).IsInvertible
  rw [h2.unique h3]
  exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩

theorem uni1 {c : Fin n → ℝ × E → Fin n → ℝ × E} (hρ : 0 < ρ) (hc : ∀ a, Cod (c a) a ρ) :
    ∃ ε > 0, ∀ a, ∀ x ∈ Metric.closedBall (0 : E) ρ, ∃ v : (ℝ × ℝ) × E → E,
      (∀ p, dist p ((0, 0), x) < ε → ContDiffAt ℝ ∞ v p ∧ Ph (c a) (p, v p) = 0 ∧
        (fderiv ℝ v p ∘L .inr ℝ (ℝ × ℝ) E).IsInvertible ∧ ‖v p‖ < 4 * ρ) ∧
      ∀ p w, dist p ((0, 0), x) < ε → dist w x < ε → Ph (c a) (p, w) = 0 → v p = w := by
  refine fin_unif (P := fun a ε ↦ ∀ x ∈ Metric.closedBall (0 : E) ρ, ∃ v : (ℝ × ℝ) × E → E,
      (∀ p, dist p ((0, 0), x) < ε → ContDiffAt ℝ ∞ v p ∧ Ph (c a) (p, v p) = 0 ∧
        (fderiv ℝ v p ∘L .inr ℝ (ℝ × ℝ) E).IsInvertible ∧ ‖v p‖ < 4 * ρ) ∧
      ∀ p w, dist p ((0, 0), x) < ε → dist w x < ε → Ph (c a) (p, w) = 0 → v p = w)
    (fun a r r' _ hr h x hx ↦ ?_) fun a ↦ cpt_unif (isCompact_closedBall (0 : E) ρ)
      (P := fun x ε ↦ ∃ v : (ℝ × ℝ) × E → E,
      (∀ p, dist p ((0, 0), x) < ε → ContDiffAt ℝ ∞ v p ∧ Ph (c a) (p, v p) = 0 ∧
        (fderiv ℝ v p ∘L .inr ℝ (ℝ × ℝ) E).IsInvertible ∧ ‖v p‖ < 4 * ρ) ∧
      ∀ p w, dist p ((0, 0), x) < ε → dist w x < ε → Ph (c a) (p, w) = 0 → v p = w)
      (fun x r r' _ hr h ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨v, h1, h2⟩ := h x hx
    exact ⟨v, fun p hp ↦ h1 p (hp.trans_le hr), fun p w hp hw ↦ h2 p w (hp.trans_le hr) (hw.trans_le hr)⟩
  · obtain ⟨v, h1, h2⟩ := h
    exact ⟨v, fun p hp ↦ h1 p (hp.trans_le hr), fun p w hp hw ↦ h2 p w (hp.trans_le hr) (hw.trans_le hr)⟩
  · have hx' : ‖x‖ ≤ ρ := mem_closedBall_zero_iff.mp hx
    obtain ⟨v, hv⟩ := (hc a).imp (u₀ := x) (by linarith)
    have h0 : ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), x), ‖v p‖ < 4 * ρ := by
      refine hv.sm.self_of_nhds.continuousAt.norm.eventually (gt_mem_nhds ?_)
      change ‖v ((0, 0), x)‖ < 4 * ρ
      rw [hv.base]
      linarith
    obtain ⟨r1, hr1, h1⟩ := Metric.eventually_nhds_iff.mp (hv.sm.and (hv.eq.and (hv.dinv.and h0)))
    obtain ⟨r2, hr2, h2⟩ := Metric.eventually_nhds_iff.mp hv.uni
    refine ⟨min r1 r2 / 2, by positivity, fun y hy ↦ ⟨v, fun p hp ↦ h1 ?_, fun p w hp hw hq ↦
      h2 (y := (p, w)) ?_ hq⟩⟩
    · have := dist_triangle p ((0, 0), y) ((0, 0), x)
      rw [dist_prod_same_left] at this
      linarith [min_le_left r1 r2]
    · have h3 := dist_triangle p ((0, 0), y) ((0, 0), x)
      rw [dist_prod_same_left] at h3
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by linarith [min_le_right r1 r2], by linarith [min_le_right r1 r2, dist_triangle w y x]⟩

theorem uni2 {c : Fin n → ℝ × E → Fin n → ℝ × E} (hρ : 0 < ρ) (hc : ∀ a, Cod (c a) a ρ) :
    ∃ ε > 0, ∀ a, ∀ x ∈ Metric.closedBall (0 : E) ρ, ∀ s u u' w, dist s ((0 : ℝ), (0 : ℝ)) < ε →
      dist u x < ε → dist u' x < ε → dist w x < ε → Ph (c a) ((s, u), w) = 0 →
      Ph (c a) ((s, u'), w) = 0 → u = u' := by
  refine fin_unif (P := fun a ε ↦ ∀ x ∈ Metric.closedBall (0 : E) ρ, ∀ s u u' w,
      dist s ((0 : ℝ), (0 : ℝ)) < ε →
      dist u x < ε → dist u' x < ε → dist w x < ε → Ph (c a) ((s, u), w) = 0 →
      Ph (c a) ((s, u'), w) = 0 → u = u')
    (fun a r r' _ hr h x hx s u u' w h1 h2 h3 h4 ↦ h x hx s u u' w (h1.trans_le hr) (h2.trans_le hr)
      (h3.trans_le hr) (h4.trans_le hr)) fun a ↦ cpt_unif (isCompact_closedBall (0 : E) ρ)
      (P := fun x ε ↦ ∀ s u u' w, dist s ((0 : ℝ), (0 : ℝ)) < ε →
      dist u x < ε → dist u' x < ε → dist w x < ε → Ph (c a) ((s, u), w) = 0 →
      Ph (c a) ((s, u'), w) = 0 → u = u')
      (fun x r r' _ hr h s u u' w h1 h2 h3 h4 ↦ h s u u' w (h1.trans_le hr) (h2.trans_le hr)
      (h3.trans_le hr) (h4.trans_le hr)) fun x hx ↦ ?_
  have hx' : ‖x‖ ≤ ρ := mem_closedBall_zero_iff.mp hx
  obtain ⟨v, hv⟩ := (hc a).imps (u₀ := x) (by linarith)
  obtain ⟨r2, hr2, h2⟩ := Metric.eventually_nhds_iff.mp hv.uni
  refine ⟨r2 / 2, by positivity, fun y hy s u u' w hs hu hu' hw e1 e2 ↦ ?_⟩
  have key (z : E) (hz : dist z y < r2 / 2) (e : Ph (c a) ((s, z), w) = 0) : v (s, w) = z := by
    refine h2 (y := ((s, w), z)) ?_ e
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    exact ⟨⟨by change dist s _ < _; linarith, by change dist w x < _; linarith [dist_triangle w y x]⟩,
      by change dist z x < _; linarith [dist_triangle z y x]⟩
  rw [← key u hu e1, ← key u' hu' e2]

theorem uni3 {c : Fin n → ℝ × E → Fin n → ℝ × E} (hρ : 0 < ρ) (hc : ∀ a, Cod (c a) a ρ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ σ > 0, ∀ a, ∀ x ∈ Metric.closedBall (0 : E) ρ, ∀ s : ℝ × ℝ, dist s (0, 0) < σ →
      ∃ w, dist w x < ε ∧ Ph (c a) ((s, x), w) = 0 ∧ ‖c a (s.1, x) - c a (s.2, w)‖ < δ := by
  refine fin_unif (P := fun a σ ↦ ∀ x ∈ Metric.closedBall (0 : E) ρ, ∀ s : ℝ × ℝ, dist s (0, 0) < σ →
      ∃ w, dist w x < ε ∧ Ph (c a) ((s, x), w) = 0 ∧ ‖c a (s.1, x) - c a (s.2, w)‖ < δ)
    (fun a r r' _ hr h x hx s hs ↦ h x hx s (hs.trans_le hr)) fun a ↦
      cpt_unif (isCompact_closedBall (0 : E) ρ) (P := fun x σ ↦ ∀ s : ℝ × ℝ, dist s (0, 0) < σ →
      ∃ w, dist w x < ε ∧ Ph (c a) ((s, x), w) = 0 ∧ ‖c a (s.1, x) - c a (s.2, w)‖ < δ)
      (fun x r r' _ hr h s hs ↦ h s (hs.trans_le hr)) fun x hx ↦ ?_
  have hx' : ‖x‖ ≤ ρ := mem_closedBall_zero_iff.mp hx
  obtain ⟨v, hv⟩ := (hc a).imp (u₀ := x) (by linarith)
  have hv0 := hv.sm.self_of_nhds.continuousAt
  have h1 : ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), x), dist (v p) p.2 < ε := by
    have k : ContinuousAt (fun p : (ℝ × ℝ) × E ↦ dist (v p) p.2) (((0 : ℝ), (0 : ℝ)), x) :=
      hv0.dist continuousAt_snd
    refine k.eventually (gt_mem_nhds ?_)
    simp only [hv.base, dist_self]
    exact hε
  have hs1 : ContinuousAt (c a) (0, x) := ((hc a).sm 0 x (by linarith)).continuousAt
  have h2 : ∀ᶠ p in 𝓝 (((0 : ℝ), (0 : ℝ)), x), ‖c a (p.1.1, p.2) - c a (p.1.2, v p)‖ < δ := by
    have k1 : ContinuousAt (fun p : (ℝ × ℝ) × E ↦ c a (p.1.1, p.2)) (((0 : ℝ), (0 : ℝ)), x) :=
      ContinuousAt.comp (g := c a) (f := fun p : (ℝ × ℝ) × E ↦ (p.1.1, p.2)) hs1 (by fun_prop)
    have k2 : ContinuousAt (fun p : (ℝ × ℝ) × E ↦ c a (p.1.2, v p)) (((0 : ℝ), (0 : ℝ)), x) := by
      refine ContinuousAt.comp (g := c a) (f := fun p : (ℝ × ℝ) × E ↦ (p.1.2, v p)) ?_
        (ContinuousAt.prodMk (by fun_prop) hv0)
      change ContinuousAt (c a) (0, v ((0, 0), x))
      rwa [hv.base]
    refine (k1.sub k2).norm.eventually (gt_mem_nhds ?_)
    simp only [Pi.sub_apply, hv.base, sub_self, norm_zero]
    exact hδ
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.mp (h1.and (hv.eq.and h2))
  refine ⟨r, hr, fun y hy s hs ↦ ⟨v (s, y), ?_⟩⟩
  exact h3 (y := (s, y)) (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hs, hy⟩)

end Sol
end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff

namespace H3

section Glue

variable {E N M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem glue [CompactSpace N] [T2Space M] [ConnectedSpace M] [Nonempty N] (Ψ : N → M)
    (hinj : Function.Injective Ψ)
    (h : ∀ x₀ : N, ∃ (φ : E → N) (u₀ : E) (θ : E → M) (g : E → E), φ u₀ = x₀ ∧ Reg φ u₀ ∧
      Reg θ (g u₀) ∧ ContDiffAt ℝ ∞ g u₀ ∧ (fderiv ℝ g u₀).IsInvertible ∧
      ∀ᶠ u in 𝓝 u₀, Ψ (φ u) = θ (g u)) :
    ∃ e : N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, ⇑e = Ψ := by
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Ψ := by
    intro x₀
    obtain ⟨φ, u₀, θ, g, rfl, h1, h2, h3, h4, h5⟩ := h x₀
    obtain ⟨χ, k1, k2⟩ := h1.inv
    have k3 : χ (φ u₀) = u₀ := k1.self_of_nhds
    have k4 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ χ (φ u₀) := k2.self_of_nhds.1
    have k5 : Tendsto χ (𝓝 (φ u₀)) (𝓝 u₀) := by
      have := k4.continuousAt.tendsto
      rwa [k3] at this
    have k6 : Ψ =ᶠ[𝓝 (φ u₀)] θ ∘ (g ∘ χ) := by
      filter_upwards [k2, k5.eventually h5] with y hy hy'
      rwa [hy.2] at hy'
    have k7 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g (χ (φ u₀)) :=
      contMDiffAt_iff_contDiffAt.mpr (k3.symm ▸ h3)
    exact ((h2.smooth _).comp _ (k7.comp _ k4)).congr_of_eventuallyEq k6
  have hr : ∀ x₀, ∃ (φ : E → N) (u₀ : E), φ u₀ = x₀ ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ ∧
      Reg (Ψ ∘ φ) u₀ := by
    intro x₀
    obtain ⟨φ, u₀, θ, g, rfl, h1, h2, h3, h4, h5⟩ := h x₀
    refine ⟨φ, u₀, rfl, h1.smooth, reg_of_dm (hs.comp h1.smooth) ?_⟩
    have e : dm (Ψ ∘ φ) u₀ = (dm θ (g u₀)).comp (fderiv ℝ g u₀) := by
      have he : (Ψ ∘ φ) =ᶠ[𝓝 u₀] θ ∘ g := h5
      unfold dm
      rw [he.mfderiv_eq, mfderiv_comp _ ((h2.smooth _).mdifferentiableAt (by simp))
        ((contMDiffAt_iff_contDiffAt.mpr h3).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      rfl
    rw [e]
    exact h2.invertible.comp h4
  have ho : IsOpen (range Ψ) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x₀, rfl⟩
    obtain ⟨φ, u₀, rfl, h1, h2⟩ := hr x₀
    obtain ⟨χ, k1, k2⟩ := h2.inv
    filter_upwards [k2] with y hy
    exact ⟨_, hy.2⟩
  have hsur : Function.Surjective Ψ := range_eq_univ.mp
    (IsClopen.eq_univ ⟨(isCompact_range hs.continuous).isClosed, ho⟩ (range_nonempty Ψ))
  let e := Equiv.ofBijective Ψ ⟨hinj, hsur⟩
  refine ⟨⟨e, hs, ?_⟩, rfl⟩
  intro y
  obtain ⟨φ, u₀, h0, h1, h2⟩ := hr (e.symm y)
  obtain ⟨χ, k1, k2⟩ := h2.inv
  have h3 : (Ψ ∘ φ) u₀ = y := by
    change Ψ (φ u₀) = y
    rw [h0]
    exact e.apply_symm_apply y
  rw [h3] at k2
  have k6 : ⇑e.symm =ᶠ[𝓝 y] φ ∘ χ := by
    filter_upwards [k2] with z hz
    apply hinj
    exact (e.apply_symm_apply z).trans hz.2.symm
  exact ((h1 _).comp _ k2.self_of_nhds.1).congr_of_eventuallyEq k6

end Glue

section Main

def sq (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] {G : ∀ i, ℝ → Met E (M i)} {I : Set ℝ} {t₀ : ℝ}
  {n : ℕ} {ρ : ℝ} {φ : ∀ i, Fin n → E → M i} {β : E → ℝ}
  {cc : Fin n → ℝ × E → Fin n → ℝ × E} {BB : Fin n → ℝ × (ℝ × E) → Bil E}

theorem Lm.cod [∀ i, T2Space (M i)] (h : Lm G I t₀ n ρ φ β cc BB) (a : Fin n) : Cod (cc a) a ρ :=
  ⟨h.ua.pos, fun s u hu ↦ h.csm a s u hu,
    fun u hu ↦ (h.c0 a (by linarith [h.ua.pos])).trans (h.bmp.gone hu)⟩

def Rl (φ : ∀ i, Fin n → E → M i) (ρ : ℝ) (β : E → ℝ) (δ : ℝ) (l i : ℕ) (x : M l) (y : M i) : Prop :=
  ‖code φ ρ β l x - code φ ρ β i y‖ < δ ∧ ∀ b w, ‖w‖ < 4 * ρ → φ i b w = y → ∀ η : E,
    ip (code φ ρ β l x - code φ ρ β i y) (fderiv ℝ (fun u ↦ code φ ρ β i (φ i b u)) w η) = 0

theorem Lm.dcode (h : Lm G I t₀ n ρ φ β cc BB) (i : ℕ) (a : Fin n) {w : E} (hw : ‖w‖ < 4 * ρ) (η : E) :
    fderiv ℝ (cc a) (sq i, w) (0, η) = fderiv ℝ (fun u ↦ code φ ρ β i (φ i a u)) w η := by
  have h1 : HasFDerivAt (fun u : E ↦ cc a (sq i, u))
      ((fderiv ℝ (cc a) (sq i, w)).comp (.inr ℝ ℝ E)) w :=
    HasFDerivAt.comp (g := cc a) (f := fun u : E ↦ (sq i, u)) w (df (h.csm a (sq i) w hw)).hasFDerivAt
      (hasFDerivAt_prodMk_right (sq i) w)
  have h2 : (fun u ↦ code φ ρ β i (φ i a u)) =ᶠ[𝓝 w] fun u : E ↦ cc a (sq i, u) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with u hu
    exact (h.ceq i a u hu).symm
  rw [h2.fderiv_eq, h1.fderiv]
  rfl

theorem Lm.rl_iff [∀ i, T2Space (M i)] (h : Lm G I t₀ n ρ φ β cc BB) {δ : ℝ} (l i : ℕ) (a : Fin n) {u w : E}
    (hu : ‖u‖ < 4 * ρ) (hw : ‖w‖ < 4 * ρ) : Rl φ ρ β δ l i (φ l a u) (φ i a w) ↔
      ‖cc a (sq l, u) - cc a (sq i, w)‖ < δ ∧ Ph (cc a) (((sq l, sq i), u), w) = 0 := by
  have e1 : cc a (sq l, u) = code φ ρ β l (φ l a u) := h.ceq l a u hu
  have e2 : cc a (sq i, w) = code φ ρ β i (φ i a w) := h.ceq i a w hw
  unfold Rl
  rw [← e1, ← e2]
  refine and_congr_right fun _ ↦ ⟨fun h1 ↦ ?_, fun h1 b w' hw' he η ↦ ?_⟩
  · ext η
    rw [Ph_apply, h.dcode i a hw]
    exact h1 a w hw rfl η
  · obtain ⟨ξ, hξ⟩ := h.ua.code_chain h.t0 h.bmp i b a hw' hw he η
    rw [hξ, ← h.dcode i a hw]
    have h2 := DFunLike.congr_fun h1 ξ
    rwa [Ph_apply] at h2

structure Cst (ρ : ℝ) (cc : Fin n → ℝ × E → Fin n → ℝ × E) (ε δ σ : ℝ) : Prop where
  e0 : 0 < ε
  d0 : 0 < δ
  s0 : 0 < σ
  e1 : ε ≤ ρ
  d1 : 2 * δ < 1
  de : 2 * δ * (1 + 4 * ρ) < ε
  se : σ ≤ ε
  u1 : ∀ a, ∀ x ∈ Metric.closedBall (0 : E) ρ, ∃ v : (ℝ × ℝ) × E → E,
      (∀ p, dist p ((0, 0), x) < ε → ContDiffAt ℝ ∞ v p ∧ Ph (cc a) (p, v p) = 0 ∧
        (fderiv ℝ v p ∘L .inr ℝ (ℝ × ℝ) E).IsInvertible ∧ ‖v p‖ < 4 * ρ) ∧
      ∀ p w, dist p ((0, 0), x) < ε → dist w x < ε → Ph (cc a) (p, w) = 0 → v p = w
  u2 : ∀ a, ∀ x ∈ Metric.closedBall (0 : E) ρ, ∀ s u u' w, dist s ((0 : ℝ), (0 : ℝ)) < ε →
      dist u x < ε → dist u' x < ε → dist w x < ε → Ph (cc a) ((s, u), w) = 0 →
      Ph (cc a) ((s, u'), w) = 0 → u = u'
  u3 : ∀ a, ∀ x ∈ Metric.closedBall (0 : E) ρ, ∀ s : ℝ × ℝ, dist s (0, 0) < σ →
      ∃ w, dist w x < ε ∧ Ph (cc a) ((s, x), w) = 0 ∧ ‖cc a (s.1, x) - cc a (s.2, w)‖ < δ

theorem cst_ex (hρ : 0 < ρ) (hc : ∀ a, Cod (cc a) a ρ) : ∃ ε δ σ, Cst ρ cc ε δ σ := by
  obtain ⟨ε1, h1, k1⟩ := uni1 hρ hc
  obtain ⟨ε2, h2, k2⟩ := uni2 hρ hc
  let ε := min (min ε1 ε2) ρ
  have hε : 0 < ε := lt_min (lt_min h1 h2) hρ
  have l1 : ε ≤ ε1 := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : ε ≤ ε2 := (min_le_left _ _).trans (min_le_right _ _)
  let δ := min (1 / 4) (ε / (4 * (1 + 4 * ρ)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨σ, h3, k3⟩ := uni3 hρ hc hε hδ
  refine ⟨ε, δ, min σ ε, hε, hδ, lt_min h3 hε, min_le_right _ _, ?_, ?_, min_le_right _ _, ?_, ?_, ?_⟩
  · linarith [min_le_left (1 / 4) (ε / (4 * (1 + 4 * ρ)))]
  · have h4 : δ * (4 * (1 + 4 * ρ)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  · intro a x hx
    obtain ⟨v, m1, m2⟩ := k1 a x hx
    exact ⟨v, fun p hp ↦ m1 p (hp.trans_le l1),
      fun p w hp hw ↦ m2 p w (hp.trans_le l1) (hw.trans_le l1)⟩
  · exact fun a x hx s u u' w q1 q2 q3 q4 ↦ k2 a x hx s u u' w (q1.trans_le l2) (q2.trans_le l2)
      (q3.trans_le l2) (q4.trans_le l2)
  · exact fun a x hx s hs ↦ k3 a x hx s (hs.trans_le (min_le_left _ _))

variable {ε δ σ : ℝ}

theorem sq_pos (i : ℕ) : 0 < sq i := by unfold sq; positivity

theorem dist_sq {l i : ℕ} (hl : sq l < σ) (hi : sq i < σ) : dist (sq l, sq i) ((0 : ℝ), (0 : ℝ)) < σ := by
  rw [Prod.dist_eq, max_lt_iff]
  simp only [Real.dist_eq, sub_zero, abs_of_pos (sq_pos _)]
  exact ⟨hl, hi⟩

theorem Cst.pt [∀ i, T2Space (M i)] (k : Cst ρ cc ε δ σ) (h : Lm G I t₀ n ρ φ β cc BB) {l i : ℕ} {a : Fin n} {u : E}
    {δ' : ℝ} (h1 : δ' < 1) (h2 : δ' * (1 + 4 * ρ) < ε)
    (hu : ‖u‖ ≤ ρ) {y : M i} (hy : ‖code φ ρ β l (φ l a u) - code φ ρ β i y‖ ≤ δ') :
    ∃ w, ‖w‖ < 4 * ρ ∧ φ i a w = y ∧ dist w u < ε := by
  have hp := h.ua.pos
  have e1 : code φ ρ β l (φ l a u) a = (1, u) :=
    (h.ua.code_of l a (by linarith)).trans (h.bmp.gone (by linarith))
  obtain ⟨w, h3, h4, h5⟩ := h.ua.code_inv h.bmp i a (y := y) (u := u) h1 (by
    rw [← e1, norm_sub_rev]
    exact (norm_le_pi_norm (code φ ρ β l (φ l a u) - code φ ρ β i y) a).trans hy)
  exact ⟨w, by linarith, h4, by rw [dist_eq_norm]; linarith⟩

theorem Cst.ex [∀ i, T2Space (M i)] (k : Cst ρ cc ε δ σ) (h : Lm G I t₀ n ρ φ β cc BB) {l i : ℕ} (hl : sq l < σ)
    (hi : sq i < σ) (x : M l) : ∃ y : M i, Rl φ ρ β δ l i x y := by
  have hp := h.ua.pos
  obtain ⟨a, u, hu, rfl⟩ := h.ua.cov l x
  have hu' : ‖u‖ ≤ ρ := mem_closedBall_zero_iff.mp hu
  obtain ⟨w, h1, h2, h3⟩ := k.u3 a u hu (sq l, sq i) (dist_sq hl hi)
  have h4 : ‖w‖ < 4 * ρ := by
    have := norm_le_norm_add_norm_sub' w u
    rw [← dist_eq_norm] at this
    linarith [k.e1]
  exact ⟨φ i a w, (h.rl_iff l i a (by linarith) h4).mpr ⟨h3, h2⟩⟩

theorem Cst.un [∀ i, T2Space (M i)] (k : Cst ρ cc ε δ σ) (h : Lm G I t₀ n ρ φ β cc BB) {l i : ℕ} (hl : sq l < σ)
    (hi : sq i < σ) {x : M l} {y y' : M i} (h1 : Rl φ ρ β δ l i x y) (h2 : Rl φ ρ β δ l i x y') :
    y = y' := by
  have hp := h.ua.pos
  obtain ⟨a, u, hu, rfl⟩ := h.ua.cov l x
  have hu' : ‖u‖ ≤ ρ := mem_closedBall_zero_iff.mp hu
  have hd := k.d0
  have hdr : δ * (1 + 4 * ρ) < ε := by nlinarith [k.de, mul_pos hd (show 0 < 1 + 4 * ρ by linarith)]
  obtain ⟨w, w1, rfl, w2⟩ := k.pt h (by linarith [k.d1]) hdr hu' h1.1.le
  obtain ⟨w', w1', rfl, w2'⟩ := k.pt h (by linarith [k.d1]) hdr hu' h2.1.le
  obtain ⟨v, m1, m2⟩ := k.u1 a u hu
  have hq : dist ((sq l, sq i), u) (((0 : ℝ), (0 : ℝ)), u) < ε := by
    rw [dist_prod_same_right]
    exact (dist_sq hl hi).trans_le k.se
  rw [← m2 _ w hq w2 ((h.rl_iff l i a (by linarith) w1).mp h1).2,
    ← m2 _ w' hq w2' ((h.rl_iff l i a (by linarith) w1').mp h2).2]

theorem Cst.inj [∀ i, T2Space (M i)] (k : Cst ρ cc ε δ σ) (h : Lm G I t₀ n ρ φ β cc BB) {l i : ℕ} (hl : sq l < σ)
    (hi : sq i < σ) {x x' : M l} {y : M i} (h1 : Rl φ ρ β δ l i x y) (h2 : Rl φ ρ β δ l i x' y) :
    x = x' := by
  have hp := h.ua.pos
  obtain ⟨a, u, hu, rfl⟩ := h.ua.cov l x
  have hu' : ‖u‖ ≤ ρ := mem_closedBall_zero_iff.mp hu
  have hd := k.d0
  have hdr : δ * (1 + 4 * ρ) < ε := by nlinarith [k.de, mul_pos hd (show 0 < 1 + 4 * ρ by linarith)]
  obtain ⟨w, w1, rfl, w2⟩ := k.pt h (by linarith [k.d1]) hdr hu' h1.1.le
  have h3 : ‖code φ ρ β l (φ l a u) - code φ ρ β l x'‖ ≤ 2 * δ := by
    have := norm_sub_le_norm_sub_add_norm_sub (code φ ρ β l (φ l a u)) (code φ ρ β i (φ i a w))
      (code φ ρ β l x')
    rw [norm_sub_rev (code φ ρ β i (φ i a w))] at this
    linarith [h1.1, h2.1]
  obtain ⟨u', w1', rfl, w2'⟩ := k.pt h k.d1 k.de hu' h3
  rw [k.u2 a u hu (sq l, sq i) u u' w ((dist_sq hl hi).trans_le k.se) (by simpa using k.e0) w2' w2
    ((h.rl_iff l i a (by linarith) w1).mp h1).2 ((h.rl_iff l i a w1' w1).mp h2).2]

theorem Cst.loc [∀ i, T2Space (M i)] (k : Cst ρ cc ε δ σ) (h : Lm G I t₀ n ρ φ β cc BB) (a : Fin n) {u₀ : E}
    (hu : ‖u₀‖ ≤ ρ) {r s : ℝ} (hrs : dist (r, s) ((0 : ℝ), (0 : ℝ)) < σ) :
    ∃ v : ℝ × E → E, ∀ᶠ z in 𝓝 (s, u₀), ContDiffAt ℝ ∞ v z ∧
      (fderiv ℝ v z ∘L .inr ℝ ℝ E).IsInvertible ∧ ‖v z‖ < 4 * ρ ∧
      Ph (cc a) (((r, z.1), z.2), v z) = 0 ∧ ‖cc a (r, z.2) - cc a (z.1, v z)‖ < δ := by
  have hp := h.ua.pos
  obtain ⟨V, m1, m2⟩ := k.u1 a u₀ (mem_closedBall_zero_iff.mpr hu)
  let j : ℝ × E → (ℝ × ℝ) × E := fun z ↦ ((r, z.1), z.2)
  have hj : ContDiff ℝ ∞ j := by unfold j; fun_prop
  have hq : dist (j (s, u₀)) (((0 : ℝ), (0 : ℝ)), u₀) < ε := by
    change dist ((r, s), u₀) (((0 : ℝ), (0 : ℝ)), u₀) < ε
    rw [dist_prod_same_right]
    exact hrs.trans_le k.se
  have h1 : ∀ᶠ z in 𝓝 (s, u₀), dist (j z) (((0 : ℝ), (0 : ℝ)), u₀) < ε :=
    (hj.continuous.dist continuous_const).continuousAt.eventually (gt_mem_nhds hq)
  have h2 : ∀ᶠ z in 𝓝 (s, u₀), ‖cc a (r, z.2) - cc a (z.1, V (j z))‖ < δ := by
    have c1 : ContinuousAt (fun z : ℝ × E ↦ cc a (r, z.2)) (s, u₀) :=
      ContinuousAt.comp (g := cc a) (f := fun z : ℝ × E ↦ (r, z.2))
        (h.csm a r u₀ (by linarith)).continuousAt (by fun_prop)
    have c2 : ContinuousAt (fun z : ℝ × E ↦ V (j z)) (s, u₀) :=
      ContinuousAt.comp (g := V) (f := j) (m1 _ hq).1.continuousAt hj.continuous.continuousAt
    have c3 : ContinuousAt (fun z : ℝ × E ↦ cc a (z.1, V (j z))) (s, u₀) :=
      ContinuousAt.comp (g := cc a) (f := fun z : ℝ × E ↦ (z.1, V (j z)))
        (h.csm a s _ (m1 _ hq).2.2.2).continuousAt (continuousAt_fst.prodMk c2)
    refine (c1.sub c3).norm.eventually (gt_mem_nhds ?_)
    obtain ⟨w, w1, w2, w3⟩ := k.u3 a u₀ (mem_closedBall_zero_iff.mpr hu) (r, s) hrs
    have w4 : V (j (s, u₀)) = w := m2 _ w hq w1 w2
    change ‖cc a (r, u₀) - cc a (s, V (j (s, u₀)))‖ < δ
    rwa [w4]
  refine ⟨fun z ↦ V (j z), ?_⟩
  filter_upwards [h1, h2] with z hz hz'
  obtain ⟨n1, n2, n3, n4⟩ := m1 _ hz
  refine ⟨ContDiffAt.comp (g := V) (f := j) z n1 hj.contDiffAt, ?_, n4, n2, hz'⟩
  have e1 : HasFDerivAt j ((((0 : ℝ × E →L[ℝ] ℝ).prod (.fst ℝ ℝ E))).prod (.snd ℝ ℝ E)) z :=
    ((hasFDerivAt_const r z).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have e2 : HasFDerivAt (fun z ↦ V (j z)) _ z := HasFDerivAt.comp (g := V) z (df n1).hasFDerivAt e1
  rw [e2.fderiv]
  convert n3 using 1
  ext η
  rfl

theorem Lm.diffeos [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (h : Lm G I t₀ n ρ φ β cc BB) :
    ∃ (l : ℕ) (Ψ : ∀ j, M l ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M (l + j)), ∀ x₀ : M l,
      ∃ (a : Fin n) (u₀ : E) (v : ℝ × E → E), ‖u₀‖ ≤ ρ ∧ φ l a u₀ = x₀ ∧
        ∀ᶠ z in 𝓝 ((0 : ℝ), u₀), ContDiffAt ℝ ∞ v z ∧ (fderiv ℝ v z ∘L .inr ℝ ℝ E).IsInvertible ∧
          ‖v z‖ < 4 * ρ ∧ ∀ j, sq (l + j) = z.1 → Ψ j (φ l a z.2) = φ (l + j) a (v z) := by
  have hp := h.ua.pos
  obtain ⟨ε, δ, σ, k⟩ := cst_ex hp h.cod
  obtain ⟨l, hl⟩ := (s_tends.eventually (gt_mem_nhds k.s0)).exists
  have hj (j : ℕ) : sq (l + j) < σ := by
    refine lt_of_le_of_lt ?_ hl
    unfold sq
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  choose Ψ hΨ using fun (j : ℕ) (x : M l) ↦ k.ex h (i := l + j) hl (hj j) x
  have loc (j : ℕ) (a : Fin n) (u w : E) (hu : ‖u‖ < 4 * ρ) (hw : ‖w‖ < 4 * ρ)
      (h1 : Ph (cc a) (((sq l, sq (l + j)), u), w) = 0) (h2 : ‖cc a (sq l, u) - cc a (sq (l + j), w)‖ < δ) :
      Ψ j (φ l a u) = φ (l + j) a w :=
    k.un h hl (hj j) (hΨ j _) ((h.rl_iff l (l + j) a hu hw).mpr ⟨h2, h1⟩)
  have near (u₀ : E) (hu : ‖u₀‖ ≤ ρ) (s : ℝ) : ∀ᶠ z in 𝓝 (s, u₀), ‖z.2‖ < 4 * ρ :=
    continuous_snd.norm.continuousAt.eventually (gt_mem_nhds (by change ‖u₀‖ < _; linarith))
  have H (j : ℕ) : ∃ e : M l ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M (l + j), ⇑e = Ψ j := by
    refine glue (Ψ j) (fun x x' hx ↦ k.inj h hl (hj j) (hΨ j x) (hx ▸ hΨ j x')) fun x₀ ↦ ?_
    obtain ⟨a, u₀, hu, rfl⟩ := h.ua.cov l x₀
    have hu' : ‖u₀‖ ≤ ρ := mem_closedBall_zero_iff.mp hu
    obtain ⟨v, hv⟩ := k.loc h a hu' (dist_sq hl (hj j))
    obtain ⟨v1, v2, v3, -, -⟩ := hv.self_of_nhds
    have q1 : HasFDerivAt (fun u : E ↦ v (sq (l + j), u))
        (fderiv ℝ v (sq (l + j), u₀) ∘L .inr ℝ ℝ E) u₀ :=
      (df v1).hasFDerivAt.comp u₀ (hasFDerivAt_prodMk_right (sq (l + j)) u₀)
    refine ⟨φ l a, u₀, φ (l + j) a, fun u ↦ v (sq (l + j), u), rfl, h.ua.reg l a u₀ ?_,
      h.ua.reg _ a _ (mem_closedBall_zero_iff.mpr v3.le),
      ContDiffAt.comp (g := v) (f := fun u : E ↦ (sq (l + j), u)) u₀ v1 (by fun_prop), q1.fderiv ▸ v2, ?_⟩
    · exact mem_closedBall_zero_iff.mpr (by linarith)
    · have q2 : Tendsto (fun u : E ↦ (sq (l + j), u)) (𝓝 u₀) (𝓝 (sq (l + j), u₀)) :=
        Continuous.tendsto (by fun_prop) u₀
      filter_upwards [q2.eventually hv, q2.eventually (near u₀ hu' _)] with u hu1 hu2
      exact loc j a u _ hu2 hu1.2.2.1 hu1.2.2.2.1 hu1.2.2.2.2
  choose e he using H
  refine ⟨l, e, fun x₀ ↦ ?_⟩
  obtain ⟨a, u₀, hu, rfl⟩ := h.ua.cov l x₀
  have hu' : ‖u₀‖ ≤ ρ := mem_closedBall_zero_iff.mp hu
  have hr : dist (sq l, (0 : ℝ)) ((0 : ℝ), (0 : ℝ)) < σ := by
    rw [dist_prod_same_right, Real.dist_eq, sub_zero, abs_of_pos (sq_pos l)]
    exact hl
  obtain ⟨v, hv⟩ := k.loc h a hu' hr
  refine ⟨a, u₀, v, hu', rfl, ?_⟩
  filter_upwards [hv, near u₀ hu' 0] with z hz hz'
  refine ⟨hz.1, hz.2.1, hz.2.2.1, fun j hjz ↦ ?_⟩
  rw [he]
  have h1 := hz.2.2.2
  rw [← hjz] at h1
  refine loc j a z.2 _ hz' hz.2.2.1 h1.1 h1.2

end Main
end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff

namespace H3

section Form

open Bundle ContinuousLinearMap

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

abbrev tangentTriv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (x : X) :=
  trivializationAt E (TangentSpace 𝓘(ℝ, E) (M := X)) x

abbrev formSection {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (B : X → E →L[ℝ] E →L[ℝ] ℝ) (x : X) :
    TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :=
  ⟨x, B x⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/mo-372424.lean#L272-L294 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/statements/mo-372424.lean
theorem formSection_iff (B : X → E →L[ℝ] E →L[ℝ] ℝ) (x : X) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (formSection B) x ↔
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun y ↦ (B y).bilinearComp ((tangentTriv E x).symmL ℝ y)
        ((tangentTriv E x).symmL ℝ y)) x := by
  rw [contMDiffAt_hom_bundle]
  have heq : (fun y ↦ inCoordinates E (TangentSpace 𝓘(ℝ, E)) (E →L[ℝ] ℝ)
      (fun y ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) x y x y (B y)) =ᶠ[𝓝 x]
      (fun y ↦ (B y).bilinearComp ((tangentTriv E x).symmL ℝ y)
        ((tangentTriv E x).symmL ℝ y)) := by
    filter_upwards [(tangentTriv E x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x)] with y hy
    ext v w
    have hh := inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₃ := ℝ)
      (E₃ := Bundle.Trivial X ℝ) (ϕ := B y) (v := v) (w := w) hy hy (by simp)
    change _ = (Bundle.Trivial.trivialization X ℝ).linearMapAt ℝ y
      (B y ((tangentTriv E x).symm y v) ((tangentTriv E x).symm y w)) at hh
    rw [Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply] at hh
    change _ = B y ((tangentTriv E x).symmL ℝ y v) ((tangentTriv E x).symmL ℝ y w)
    rw [Trivialization.symmL_apply _ hy, Trivialization.symmL_apply _ hy]
    exact hh
  exact ⟨fun h ↦ h.2.congr_of_eventuallyEq heq.symm,
    fun h ↦ ⟨contMDiffAt_id, h.congr_of_eventuallyEq heq⟩⟩

end Form

variable {E N : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

theorem reg_chart (y : N) : ∃ φ : E → N, Reg φ (chartAt E y y) ∧
    ∀ᶠ z in 𝓝 (chartAt E y y), φ z = (chartAt E y).symm z := by
  let c := chartAt E y
  have hy : y ∈ c.source := mem_chart_source _ _
  obtain ⟨ρ, hr, he, hm⟩ := squeeze_nbhd (c.open_target.mem_nhds (c.map_source hy))
  have h₁ : ∀ᶠ z in 𝓝 (c y), (c.symm ∘ ρ) z = c.symm z :=
    he.mono fun _ hz ↦ congrArg c.symm hz
  have h₂ : (c.symm ∘ ρ) (c y) = y := h₁.self_of_nhds.trans (c.left_inv hy)
  refine ⟨c.symm ∘ ρ, ⟨?_, c, ?_, ?_⟩, h₁⟩
  · intro z
    exact (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (hm z))).comp z
      (contMDiffAt_iff_contDiffAt.mpr hr.contDiffAt)
  · filter_upwards [h₁, c.eventually_right_inverse (c.map_source hy)] with z hz hz'
    rwa [hz]
  · rw [h₂]
    filter_upwards [c.open_source.mem_nhds hy, (c.continuousAt hy).eventually h₁] with z hz hz'
    exact ⟨contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hz), hz'.trans (c.left_inv hz)⟩

theorem met_ex (q : N → Bil E) (hs : ∀ x v w, q x v w = q x w v)
    (hp : ∀ x, ∀ v ≠ 0, 0 < q x v v)
    (hq : ∀ (f : E → N) (u₀ : E), Reg f u₀ →
      ContDiffAt ℝ ∞ (fun u ↦ (q (f u)).bilinearComp (dm f u) (dm f u)) u₀) :
    ∃ g : Met E N, ∀ x, (show Bil E from g.inner x) = q x := by
  refine ⟨⟨fun x ↦ (show Bil E from q x), hs, hp, fun x ↦ ?_, fun x₀ ↦ ?_⟩, fun x ↦ rfl⟩
  · obtain ⟨U, hU⟩ := exists_on (hs x) (hp x)
    refine ((NormedSpace.isVonNBounded_ball ℝ E 1).image (U : E →L[ℝ] E)).subset ?_
    intro v hv
    have h1 : U (U.inverse v) = v := hU.inv.self_apply_inverse v
    refine ⟨U.inverse v, ?_, h1⟩
    have h2 := hU (U.inverse v) (U.inverse v)
    rw [h1, real_inner_self_eq_norm_sq] at h2
    have h3 : ‖U.inverse v‖ ^ 2 < 1 := h2 ▸ hv
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg (U.inverse v)]
  · refine (formSection_iff q x₀).mpr ?_
    obtain ⟨f, h1, h2⟩ := reg_chart (E := E) x₀
    let c := chartAt E x₀
    have hx : x₀ ∈ c.source := mem_chart_source _ _
    have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c x₀ :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx)
    have h3 := (contMDiffAt_iff_contDiffAt.mpr (hq f _ h1)).comp x₀ hc
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hx,
      hc.continuousAt.eventually h2.eventually_nhds] with y hy hy'
    have e1 : f (c y) = y := hy'.self_of_nhds.trans (c.left_inv hy)
    have e2 : (tangentTriv E x₀).symmL ℝ y = dm f (c y) := by
      have h4 := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) (𝕜 := ℝ) (x₀ := x₀) (x := y) hy
      refine h4.trans ?_
      unfold dm
      rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ]
      exact (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) hy').symm
    rw [e2]
    change _ = (q (f (c y))).bilinearComp (dm f (c y)) (dm f (c y))
    rw [e1]

end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff

namespace H3

section Chain

variable {E N : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

theorem dm_chain {φ ψ : E → N} {f : E → E} {x : E} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ)
    (hf : ContDiffAt ℝ ∞ f x) (he : ψ =ᶠ[𝓝 x] (φ ∘ f)) :
    dm ψ x = (dm φ (f x)).comp (fderiv ℝ f x) := by
  unfold dm
  rw [he.mfderiv_eq, mfderiv_comp _ ((hφ _).mdifferentiableAt (by simp))
    ((contMDiffAt_iff_contDiffAt.mpr hf).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

theorem dright {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : X × E → F} {z : X × E} (h : ContDiffAt ℝ ∞ f z) :
    HasFDerivAt (fun u : E ↦ f (z.1, u)) (fderiv ℝ f z ∘L .inr ℝ X E) z.2 :=
  HasFDerivAt.comp (g := f) (f := fun u : E ↦ (z.1, u)) z.2 (df h).hasFDerivAt
    (hasFDerivAt_prodMk_right z.1 z.2)

end Chain

structure Mdl {E N : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {M : ℕ → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] (G : ∀ i, ℝ → Met E (M i)) (I : Set ℝ) (s : ℕ → ℝ)
    (Ψ : ∀ j, N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M j) : Prop where
  op : IsOpen I
  s0 : Tendsto s atTop (𝓝 0)
  md : ∀ f : E → N, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f → ∀ u₀ : E, ∃ A : ℝ × (ℝ × E) → Bil E, ∀ t₁ ∈ I,
    (∀ᶠ z in 𝓝 ((0 : ℝ), (t₁, u₀)), ContDiffAt ℝ ∞ A z ∧
      ∀ j, s j = z.1 → PB (G j z.2.1) (Ψ j ∘ f) z.2.2 = A z) ∧
    (∀ v w, A (0, (t₁, u₀)) v w = A (0, (t₁, u₀)) w v) ∧
    (Reg f u₀ → ∀ w ≠ 0, 0 < A (0, (t₁, u₀)) w w)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] {G : ∀ i, ℝ → Met E (M i)} {I : Set ℝ} {t₀ : ℝ}
  {n : ℕ} {ρ : ℝ} {φ : ∀ i, Fin n → E → M i} {β : E → ℝ}
  {cc : Fin n → ℝ × E → Fin n → ℝ × E} {BB : Fin n → ℝ × (ℝ × E) → Bil E}

theorem Lm.mdl [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (h : Lm G I t₀ n ρ φ β cc BB) :
    ∃ (l : ℕ) (Ψ : ∀ j, M l ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M (l + j)),
      Mdl (M := fun j ↦ M (l + j)) (fun j ↦ G (l + j)) I (fun j ↦ sq (l + j)) Ψ := by
  have hp := h.ua.pos
  obtain ⟨l, Ψ, hΨ⟩ := h.diffeos
  refine ⟨l, Ψ, h.op, ?_, fun f hf u₀ ↦ ?_⟩
  · have h1 := s_tends.comp (tendsto_add_atTop_nat l)
    refine h1.congr fun j ↦ ?_
    simp only [Function.comp, sq, Nat.cast_add]
    ring_nf
  obtain ⟨a, w₀, v, hw, he, hv⟩ := hΨ (f u₀)
  have hw4 : ‖w₀‖ < 4 * ρ := by linarith
  obtain ⟨w1, w2⟩ := tau_near hf (h.ua.inj l a)
    (h.ua.reg l a w₀ (mem_closedBall_zero_iff.mpr hw4.le)) (mem_ball_zero_iff.mpr hw4) he.symm
  set w := tau f (φ l a) (4 * ρ) with hwd
  let θ : ℝ × E → E := fun z ↦ v (z.1, w z.2)
  have hk : ContinuousAt (fun z : ℝ × E ↦ (z.1, w z.2)) (0, u₀) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := w) (f := Prod.snd) (x := ((0 : ℝ), u₀))
      w2.self_of_nhds.1.continuousAt continuousAt_snd)
  have hk' : Tendsto (fun z : ℝ × E ↦ (z.1, w z.2)) (𝓝 (0, u₀)) (𝓝 (0, w₀)) := by
    have := hk.tendsto
    rwa [w1] at this
  have hs2 : Tendsto (Prod.snd : ℝ × E → E) (𝓝 (0, u₀)) (𝓝 u₀) := continuous_snd.tendsto _
  have hθ : ∀ᶠ z in 𝓝 ((0 : ℝ), u₀), ContDiffAt ℝ ∞ θ z ∧ ‖θ z‖ < 4 * ρ ∧
      ∀ j, sq (l + j) = z.1 → Ψ j (f z.2) = φ (l + j) a (θ z) := by
    filter_upwards [hk'.eventually hv, hs2.eventually w2] with z hz hz'
    refine ⟨?_, hz.2.2.1, fun j hj ↦ ?_⟩
    · exact ContDiffAt.comp (g := v) (f := fun z : ℝ × E ↦ (z.1, w z.2)) z hz.1
        (contDiffAt_fst.prodMk (ContDiffAt.comp (g := w) (f := Prod.snd) z hz'.1 contDiffAt_snd))
    · rw [hz'.2.1]
      exact hz.2.2.2 j hj
  let L : ℝ × E → Lin E := fun z ↦ fderiv ℝ θ z ∘L .inr ℝ ℝ E
  let A : ℝ × (ℝ × E) → Bil E := fun z ↦
    (BB a (z.1, (z.2.1, θ (z.1, z.2.2)))).bilinearComp (L (z.1, z.2.2)) (L (z.1, z.2.2))
  refine ⟨A, fun t₁ ht ↦ ⟨?_, ?_, ?_⟩⟩
  · let j0 : ℝ × (ℝ × E) → ℝ × E := fun z ↦ (z.1, z.2.2)
    have hj0 : ContDiff ℝ ∞ j0 := by unfold j0; fun_prop
    have q1 : Tendsto j0 (𝓝 (0, (t₁, u₀))) (𝓝 (0, u₀)) := hj0.continuous.tendsto _
    have q2 : ∀ᶠ z in 𝓝 ((0 : ℝ), (t₁, u₀)), z.2.1 ∈ I :=
      (Continuous.tendsto (f := fun z : ℝ × (ℝ × E) ↦ z.2.1) (by fun_prop) _).eventually
        (h.op.mem_nhds ht)
    filter_upwards [q1.eventually hθ.eventually_nhds, q2] with z hz hzI
    obtain ⟨m1, m2, m3⟩ := hz.self_of_nhds
    refine ⟨?_, fun j hj ↦ ?_⟩
    · have c1 : ContDiffAt ℝ ∞ (fun z : ℝ × (ℝ × E) ↦ θ (z.1, z.2.2)) z :=
        ContDiffAt.comp (g := θ) (f := j0) z m1 hj0.contDiffAt
      have c2 : ContDiffAt ℝ ∞ (fun z : ℝ × (ℝ × E) ↦ BB a (z.1, (z.2.1, θ (z.1, z.2.2)))) z :=
        ContDiffAt.comp (g := BB a) (f := fun z : ℝ × (ℝ × E) ↦ (z.1, (z.2.1, θ (z.1, z.2.2)))) z
          (h.bsm a z.1 z.2.1 _ hzI m2)
          (contDiffAt_fst.prodMk ((contDiffAt_fst.comp z contDiffAt_snd).prodMk c1))
      have c3 : ContDiffAt ℝ ∞ (fun z : ℝ × (ℝ × E) ↦ L (z.1, z.2.2)) z :=
        ContDiffAt.comp (g := L) (f := j0) z ((smoothD m1).clm_comp contDiffAt_const) hj0.contDiffAt
      exact pull_smooth c2 c3
    · have d1 : HasFDerivAt (fun u : E ↦ θ (z.1, u)) (L (z.1, z.2.2)) z.2.2 := dright m1
      have d2 : Tendsto (fun u : E ↦ (z.1, u)) (𝓝 z.2.2) (𝓝 (z.1, z.2.2)) :=
        Continuous.tendsto (by fun_prop) z.2.2
      have d3 : (Ψ j ∘ f) =ᶠ[𝓝 z.2.2] φ (l + j) a ∘ fun u : E ↦ θ (z.1, u) := by
        filter_upwards [d2.eventually hz] with u hu
        exact hu.2.2 j hj
      have d0 : ContDiffAt ℝ ∞ (fun u : E ↦ θ (z.1, u)) z.2.2 :=
        ContDiffAt.comp (g := θ) (f := fun u : E ↦ (z.1, u)) z.2.2 m1 (by fun_prop)
      ext x y
      rw [pb_comp (G (l + j) z.2.1) (h.ua.sm (l + j) a) d0 d3, d1.fderiv]
      have d4 := h.beq (l + j) a z.2.1 (θ (z.1, z.2.2)) hzI m2
      change _ = BB a (z.1, (z.2.1, θ (z.1, z.2.2))) (L (z.1, z.2.2) x) (L (z.1, z.2.2) y)
      rw [← hj]
      rw [← hj] at d4
      exact (congrArg (fun B : Bil E ↦ B (L (sq (l + j), z.2.2) x) (L (sq (l + j), z.2.2) y)) d4).symm
  · exact fun x y ↦ (h.b0 a ht hθ.self_of_nhds.2.1).1 _ _
  · intro hr x hx
    refine (h.b0 a ht hθ.self_of_nhds.2.1).2 _ fun h0 ↦ hx ?_
    have e1 : HasFDerivAt (fun u : E ↦ θ (0, u)) (L (0, u₀)) u₀ := dright hθ.self_of_nhds.1
    have e2 : HasFDerivAt (fun u : E ↦ θ (0, u))
        ((fderiv ℝ v (0, w u₀) ∘L .inr ℝ ℝ E) ∘L fderiv ℝ w u₀) u₀ := by
      have e3 : ContDiffAt ℝ ∞ v (0, w u₀) := by rw [w1]; exact hv.self_of_nhds.1
      exact HasFDerivAt.comp (g := fun x : E ↦ v (0, x)) u₀ (dright e3)
        (df w2.self_of_nhds.1).hasFDerivAt
    have e4 : L (0, u₀) x = (fderiv ℝ v (0, w₀) ∘L .inr ℝ ℝ E) (fderiv ℝ w u₀ x) := by
      rw [e1.unique e2, w1]
      rfl
    have e5 : fderiv ℝ w u₀ x = 0 := by
      apply hv.self_of_nhds.2.1.injective
      rw [← e4, map_zero]
      exact h0
    have e6 := dm_chain (h.ua.sm l a) w2.self_of_nhds.1 (w2.mono fun y hy ↦ hy.2.1)
    apply hr.invertible.injective
    rw [e6, ContinuousLinearMap.comp_apply, e5, map_zero, map_zero]

end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff

namespace H3

section Pull

variable {E N M' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M'] {f : E → N} {u : E}

def Qf (a : Met E M') (Ψ : N → M') (x : N) : Bil E :=
  (show Bil E from a.inner (Ψ x)).bilinearComp (show Lin E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x)
    (show Lin E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x)

theorem pb_q (a : Met E M') {Ψ : N → M'} (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Ψ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (u : E) :
    PB a (Ψ ∘ f) u = (Qf a Ψ (f u)).bilinearComp (dm f u) (dm f u) := by
  have e : dm (Ψ ∘ f) u = (show Lin E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ (f u)).comp (dm f u) :=
    mfderiv_comp _ ((hΨ _).mdifferentiableAt (by simp)) ((hf _).mdifferentiableAt (by simp))
  unfold PB
  rw [e]
  rfl

theorem q_pb (a : Met E M') {Ψ : N → M'} (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Ψ) (hr : Reg f u) :
    Qf a Ψ (f u) = (PB a (Ψ ∘ f) u).bilinearComp (dm f u).inverse (dm f u).inverse := by
  rw [pb_q a hΨ hr.smooth]
  ext v w
  change _ = Qf a Ψ (f u) (dm f u ((dm f u).inverse v)) (dm f u ((dm f u).inverse w))
  rw [hr.invertible.self_apply_inverse, hr.invertible.self_apply_inverse]

theorem reg_diffeo (h : Reg f u) (Ψ : N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M') : Reg (Ψ ∘ f) u := by
  obtain ⟨ψ, h1, h2⟩ := h.inv
  refine ⟨Ψ.contMDiff.comp h.smooth, ψ ∘ Ψ.symm, ?_, ?_⟩
  · filter_upwards [h1] with y hy
    change ψ (Ψ.symm (Ψ (f y))) = y
    rw [Ψ.symm_apply_apply, hy]
  · have k : Tendsto Ψ.symm (𝓝 (Ψ (f u))) (𝓝 (f u)) := by
      have := Ψ.symm.continuous.tendsto (Ψ (f u))
      rwa [Ψ.symm_apply_apply] at this
    filter_upwards [k.eventually h2] with y hy
    refine ⟨hy.1.comp y Ψ.symm.contMDiff.contMDiffAt, ?_⟩
    change Ψ (f (ψ (Ψ.symm y))) = y
    rw [hy.2, Ψ.apply_symm_apply]

theorem bc_tends {A : ℕ → Bil E} {q : Bil E} (h : Tendsto A atTop (𝓝 q)) (L : Lin E) :
    Tendsto (fun j ↦ (A j).bilinearComp L L) atTop (𝓝 (q.bilinearComp L L)) := by
  have h1 : ContDiffAt ℝ ∞ (fun B : Bil E ↦ B.bilinearComp L L) q :=
    pull_smooth (B := fun B : Bil E ↦ B) (L := fun _ ↦ L) contDiffAt_id contDiffAt_const
  exact h1.continuousAt.tendsto.comp h

theorem symz {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : X → Bil E} {z : X}
    (h : ContDiffAt ℝ ∞ A z) : ContDiffAt ℝ ∞ (fun y ↦ (1 / 2 : ℝ) • (A y + (A y).flip)) z := by
  have h1 (v w : E) : ContDiffAt ℝ ∞ (fun y ↦ A y v w) z :=
    (h.clm_apply (contDiffAt_const (c := v))).clm_apply (contDiffAt_const (c := w))
  refine cdClm fun v ↦ cdClm fun w ↦ ?_
  change ContDiffAt ℝ ∞ (fun y ↦ (1 / 2 : ℝ) * (A y v w + A y w v)) z
  exact contDiffAt_const.mul ((h1 v w).add (h1 w v))

end Pull

variable {E N : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  {M : ℕ → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] {G : ∀ i, ℝ → Met E (M i)} {I : Set ℝ} {t₀ : ℝ}
  {s : ℕ → ℝ} {Ψ : ∀ j, N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M j} {f : E → N} {A : ℝ × (ℝ × E) → Bil E}

theorem seq_lim (hs : Tendsto s atTop (𝓝 0)) {y : ℝ × E}
    (h : ∀ᶠ z in 𝓝 ((0 : ℝ), y), ContDiffAt ℝ ∞ A z ∧
      ∀ j, s j = z.1 → PB (G j z.2.1) (Ψ j ∘ f) z.2.2 = A z) :
    Tendsto (fun j ↦ PB (G j y.1) (Ψ j ∘ f) y.2) atTop (𝓝 (A (0, y))) := by
  have k : Tendsto (fun j ↦ (s j, y)) atTop (𝓝 ((0 : ℝ), y)) := hs.prodMk_nhds tendsto_const_nhds
  refine ((h.self_of_nhds.1.continuousAt.tendsto).comp k).congr' ?_
  filter_upwards [k.eventually h] with j hj
  exact (hj.2 j rfl).symm

theorem Mdl.lim (h : Mdl G I s Ψ) {t : ℝ} (ht : t ∈ I) (x : N) : ∃ q : Bil E,
    Tendsto (fun j ↦ Qf (G j t) (Ψ j) x) atTop (𝓝 q) ∧ (∀ v w, q v w = q w v) ∧
      ∀ v ≠ 0, 0 < q v v := by
  obtain ⟨f, u₀, rfl, hr⟩ := exists_reg (E := E) x
  obtain ⟨A, hA⟩ := h.md f hr.smooth u₀
  obtain ⟨h1, h2, h3⟩ := hA t ht
  refine ⟨(A (0, (t, u₀))).bilinearComp (dm f u₀).inverse (dm f u₀).inverse, ?_, fun v w ↦ h2 _ _,
    fun v hv ↦ h3 hr _ ?_⟩
  · refine (bc_tends (seq_lim h.s0 h1) _).congr fun j ↦ ?_
    exact (q_pb _ (Ψ j).contMDiff hr).symm
  · intro h0
    apply hv
    have h5 : (dm f u₀).inverse v = 0 := h0
    rw [← hr.invertible.self_apply_inverse v, h5, map_zero]

theorem eqv (hs : Tendsto s atTop (𝓝 0)) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) {y : ℝ × E}
    (h : ∀ᶠ z in 𝓝 ((0 : ℝ), y), ContDiffAt ℝ ∞ A z ∧
      ∀ j, s j = z.1 → PB (G j z.2.1) (Ψ j ∘ f) z.2.2 = A z) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), y), z.1 = 0 → ∀ q : Bil E,
      Tendsto (fun j ↦ Qf (G j z.2.1) (Ψ j) (f z.2.2)) atTop (𝓝 q) →
        q.bilinearComp (dm f z.2.2) (dm f z.2.2) = A z := by
  filter_upwards [h.eventually_nhds] with z hz hz0 q hq
  obtain ⟨r, y'⟩ := z
  obtain rfl : r = 0 := hz0
  refine tendsto_nhds_unique ((bc_tends hq _).congr fun j ↦ ?_) (seq_lim hs hz)
  exact (pb_q _ (Ψ j).contMDiff hf _).symm

structure Lim (G : ∀ i, ℝ → Met E (M i)) (I : Set ℝ) (s : ℕ → ℝ)
    (Ψ : ∀ j, N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M j) (H : ℝ → Met E N) : Prop where
  op : IsOpen I
  s0 : Tendsto s atTop (𝓝 0)
  md : ∀ f : E → N, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f → ∀ u₀ : E, ∃ A : ℝ × (ℝ × E) → Bil E,
    (∀ z v w, A z v w = A z w v) ∧ ∀ t₁ ∈ I, ∀ᶠ z in 𝓝 ((0 : ℝ), (t₁, u₀)), ContDiffAt ℝ ∞ A z ∧
      (∀ j, s j = z.1 → PB (G j z.2.1) (Ψ j ∘ f) z.2.2 = A z) ∧
      (z.1 = 0 → PB (H z.2.1) f z.2.2 = A z)

theorem Mdl.limit (h : Mdl G I s Ψ) (h0 : t₀ ∈ I) : ∃ H : ℝ → Met E N, Lim G I s Ψ H := by
  have key (t : ℝ) (ht : t ∈ I) : ∃ g : Met E N, ∀ x,
      Tendsto (fun j ↦ Qf (G j t) (Ψ j) x) atTop (𝓝 (show Bil E from g.inner x)) := by
    choose q q1 q2 q3 using h.lim ht
    obtain ⟨g, hg⟩ := met_ex q q2 q3 (fun f u₀ hr ↦ by
      obtain ⟨A, hA⟩ := h.md f hr.smooth u₀
      obtain ⟨h1, -, -⟩ := hA t ht
      have k : Tendsto (fun u : E ↦ ((0 : ℝ), (t, u))) (𝓝 u₀) (𝓝 (0, (t, u₀))) :=
        Continuous.tendsto (by fun_prop) u₀
      refine (ContDiffAt.comp (g := A) (f := fun u : E ↦ ((0 : ℝ), (t, u))) u₀ h1.self_of_nhds.1
        (by fun_prop)).congr_of_eventuallyEq ?_
      filter_upwards [k.eventually (eqv h.s0 hr.smooth h1)] with u hu
      exact hu rfl _ (q1 (f u)))
    exact ⟨g, fun x ↦ by rw [hg]; exact q1 x⟩
  choose g hg using key
  classical
  refine ⟨fun t ↦ if ht : t ∈ I then g t ht else g t₀ h0, h.op, h.s0, fun f hf u₀ ↦ ?_⟩
  obtain ⟨A, hA⟩ := h.md f hf u₀
  refine ⟨fun z ↦ (1 / 2 : ℝ) • (A z + (A z).flip), fun z v w ↦ ?_, fun t₁ ht ↦ ?_⟩
  · change (1 / 2 : ℝ) * (A z v w + A z w v) = (1 / 2 : ℝ) * (A z w v + A z v w)
    ring
  obtain ⟨h1, -, -⟩ := hA t₁ ht
  have q2 : ∀ᶠ z in 𝓝 ((0 : ℝ), (t₁, u₀)), z.2.1 ∈ I :=
    (Continuous.tendsto (f := fun z : ℝ × (ℝ × E) ↦ z.2.1) (by fun_prop) _).eventually
      (h.op.mem_nhds ht)
  have sy (B B' : Bil E) (hB : ∀ v w, B v w = B w v) (e : B = B') :
      B = (1 / 2 : ℝ) • (B' + B'.flip) := by
    subst e
    ext v w
    change B v w = (1 / 2 : ℝ) * (B v w + B w v)
    rw [hB w v]
    ring
  filter_upwards [h1, eqv h.s0 hf h1, q2] with z m1 m2 m3
  refine ⟨symz m1.1, fun j hj ↦ sy _ _ (pb_symm _ _ _) (m1.2 j hj),
    fun hz ↦ sy _ _ (pb_symm _ _ _) ?_⟩
  rw [dif_pos m3]
  exact m2 hz _ (hg z.2.1 m3 _)

end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff Laplacian

namespace H3

theorem dsnd {X Y F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X × Y → F} {z : X × Y}
    (h : ContDiffAt ℝ ∞ f z) :
    HasFDerivAt (fun y : Y ↦ f (z.1, y)) (fderiv ℝ f z ∘L .inr ℝ X Y) z.2 :=
  HasFDerivAt.comp (g := f) (f := fun y : Y ↦ (z.1, y)) z.2 (df h).hasFDerivAt
    (hasFDerivAt_prodMk_right z.1 z.2)

theorem ev_tends {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {L : ℕ → F →L[ℝ] F'} {L₀ : F →L[ℝ] F'} {x : ℕ → F} {x₀ : F}
    (h : Tendsto L atTop (𝓝 L₀)) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun j ↦ L j (x j)) atTop (𝓝 (L₀ x₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := F')).continuous.tendsto (L₀, x₀)).comp
    (h.prodMk_nhds hx)

section Slice

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {B Q : Family E} {t t' : ℝ} {W : Lin E}

theorem normal_congr {B B' : E → Bil E} (h : Normal B) (he : B =ᶠ[𝓝 0] B') : Normal B' := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.reg, he.eventuallyEq_nhds] with x hx hx'
    refine ⟨hx.smooth.congr_of_eventuallyEq hx'.symm, ?_, ?_⟩
    · filter_upwards [hx.symm, hx'] with y hy hy' u v
      rw [← hy']
      exact hy u v
    · intro v hv
      rw [← hx'.self_of_nhds]
      exact hx.pos v hv
  · filter_upwards [h.radial, he] with x hx hx' v
    rw [← hx']
    exact hx v

theorem c_slice (h : slice B t =ᶠ[𝓝 0] slice Q t') :
    (fun x ↦ (fld B).C (t, x)) =ᶠ[𝓝 0] fun x ↦ (fld Q).C (t', x) := by
  filter_upwards [h.eventuallyEq_nhds] with x hx
  change christoffelMap (slice B t) x = christoffelMap (slice Q t') x
  unfold christoffelMap
  rw [hx.self_of_nhds, hx.fderiv_eq]

theorem r_slice (hB : Valid B (t, 0)) (hQ : Valid Q (t', 0)) (h : slice B t =ᶠ[𝓝 0] slice Q t')
    (hW : W.IsInvertible) (u v : E) :
    (fld B).R u v ((t, 0), W) = (fld Q).R u v ((t', 0), W) := by
  have g1 : (fld B).Good ((t, 0), W) := hB.good (z := ((t, 0), W)) hW
  have g2 : (fld Q).Good ((t', 0), W) := hQ.good (z := ((t', 0), W)) hW
  have k := c_slice h
  have k0 : (fld B).C (t, 0) = (fld Q).C (t', 0) := k.self_of_nhds
  have k1 (w : E) : fderiv ℝ (fld B).C (t, 0) (0, w) = fderiv ℝ (fld Q).C (t', 0) (0, w) := by
    rw [← dslice (x := ((t, 0) : ℝ × E)) (df hB.c) w,
      ← dslice (x := ((t', 0) : ℝ × E)) (df hQ.c) w]
    exact congrArg (fun L : E →L[ℝ] Conn E ↦ L w) k.fderiv_eq
  ext w
  apply hW.injective
  have e1 := g1.R_apply u v w
  have e2 := g2.R_apply u v w
  simp only [k0, k1] at e1
  exact e1.trans e2.symm

end Slice

variable {E N : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  {M : ℕ → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] {G : ∀ i, ℝ → Met E (M i)} {I : Set ℝ} {t₀ : ℝ}
  {s : ℕ → ℝ} {Ψ : ∀ j, N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M j} {f : E → N} {H : ℝ → Met E N}

theorem Lim.smooth (h : Lim G I s Ψ H) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) :
    ContDiffOn ℝ ∞ (flowB H f) (I ×ˢ univ) := by
  rintro ⟨t, u⟩ ⟨ht, -⟩
  obtain ⟨A, -, hA⟩ := h.md f hf u
  have h1 := hA t ht
  have k : Tendsto (fun x : ℝ × E ↦ ((0 : ℝ), x)) (𝓝 (t, u)) (𝓝 (0, (t, u))) :=
    Continuous.tendsto (by fun_prop) (t, u)
  refine ContDiffAt.contDiffWithinAt ((ContDiffAt.comp (g := A) (f := fun x : ℝ × E ↦ ((0 : ℝ), x)) _
    h1.self_of_nhds.1 (by fun_prop)).congr_of_eventuallyEq ?_)
  filter_upwards [k.eventually h1] with x hx
  exact hx.2.2 rfl

theorem Lim.flow (h : Lim G I s Ψ H) {a b t : ℝ} (hab : Icc a b ⊆ I) (ht : t ∈ Ioo a b)
    (hR : ∀ j, Ricci (G j) a b) {φ : E → N} (hn : NChart (H t) φ) :
    HasDerivAt (fun r ↦ PB (H r) φ 0) ((3 : ℝ) • Δ (PB (H t) φ) 0) t := by
  obtain ⟨A, hsym, hA'⟩ := h.md φ hn.1 0
  have hA := hA' t (hab (Ioo_subset_Icc_self ht))
  let B : Family E := fun x ↦ A (x.1, (t, x.2))
  have hj0 : Tendsto (fun x : ℝ × E ↦ (x.1, (t, x.2))) (𝓝 (0, 0)) (𝓝 (0, (t, 0))) :=
    Continuous.tendsto (by fun_prop) ((0 : ℝ), (0 : E))
  have hB := hj0.eventually hA
  have smB {x : ℝ × E} (hx : ContDiffAt ℝ ∞ A (x.1, (t, x.2))) : ContDiffAt ℝ ∞ B x :=
    ContDiffAt.comp (g := A) (f := fun x : ℝ × E ↦ (x.1, (t, x.2))) x hx (by fun_prop)
  have e0 : PB (H t) φ =ᶠ[𝓝 0] slice B 0 := by
    have k : Tendsto (fun u : E ↦ ((0 : ℝ), u)) (𝓝 0) (𝓝 (0, 0)) :=
      Continuous.tendsto (by fun_prop) (0 : E)
    filter_upwards [k.eventually hB] with u hu
    exact hu.2.2 rfl
  have n0 : Normal (slice B 0) := normal_congr hn.normal e0
  have b0 : B (0, 0) = innerSL ℝ := n0.val
  have v0 : Valid B (0, 0) := ⟨smB hB.self_of_nhds.1, Eventually.of_forall fun y u v ↦ hsym _ _ _,
    n0.center.pos⟩
  have sj : Tendsto (fun j ↦ (s j, (0 : E))) atTop (𝓝 (0, 0)) :=
    h.s0.prodMk_nhds tendsto_const_nhds
  have sj' : Tendsto (fun j ↦ (s j, (t, (0 : E)))) atTop (𝓝 (0, (t, 0))) :=
    h.s0.prodMk_nhds tendsto_const_nhds
  obtain ⟨F, F0, F1, F2⟩ := near_on (E := E)
  let W : ℕ → Lin E := fun j ↦ F (B (s j, 0))
  have Bt : Tendsto (fun j ↦ B (s j, 0)) atTop (𝓝 (innerSL ℝ)) := by
    have := v0.smooth.continuousAt.tendsto.comp sj
    rwa [b0] at this
  have Wt : Tendsto W atTop (𝓝 (ContinuousLinearMap.id ℝ E)) := by
    have := F1.continuousAt.tendsto.comp Bt
    rwa [F0] at this
  have ev : ∀ᶠ j in atTop, ∀ u v : E,
      -1 / 2 * fderiv ℝ A (s j, (t, 0)) (0, (1, 0)) (W j u) (W j v) =
        ∑ k : Ix E, inner ℝ ((fld B).R (e k) u ((s j, 0), W j) (e k)) v := by
    filter_upwards [sj.eventually hB.eventually_nhds, sj'.eventually hA.eventually_nhds,
      Bt.eventually F2] with j h1 h2 h3 u v
    have rj : Reg (Ψ j ∘ φ) 0 := reg_diffeo hn.reg (Ψ j)
    have eB : flowB (G j) (Ψ j ∘ φ) (t, 0) = B (s j, 0) := h1.self_of_nhds.2.1 j rfl
    have val : Valid B (s j, 0) := ⟨smB h1.self_of_nhds.1,
      Eventually.of_forall fun y u v ↦ hsym _ _ _, by
        rw [← eB]
        exact (rj.riem (G j t)).pos⟩
    have on : ON (flowB (G j) (Ψ j ∘ φ) (t, 0)) (W j) := by
      rw [eB]
      exact h3 (fun u v ↦ hsym _ _ _) val.pos
    have hz : (((t, 0), W j) : Z E) ∈ frameSet (flowB (G j) (Ψ j ∘ φ)) (region a b (Ψ j ∘ φ)) :=
      ⟨⟨ht, rj⟩, on⟩
    obtain ⟨-, -, -, hs⟩ := (hR j).represent hz
    have v1 : Valid (flowB (G j) (Ψ j ∘ φ)) (t, 0) := (hR j).valid ⟨ht, rj⟩
    have sl : slice (flowB (G j) (Ψ j ∘ φ)) t =ᶠ[𝓝 0] slice B (s j) := by
      have k : Tendsto (fun u : E ↦ (s j, u)) (𝓝 0) (𝓝 (s j, 0)) :=
        Continuous.tendsto (by fun_prop) (0 : E)
      filter_upwards [k.eventually h1] with x hx
      exact hx.2.1 j rfl
    have h4 := hs u v
    simp only [r_slice v1 val sl on.inv] at h4
    rw [← h4]
    have e1 : inner ℝ ((fld (flowB (G j) (Ψ j ∘ φ))).s u ((t, 0), W j)) v =
        flowB (G j) (Ψ j ∘ φ) (t, 0) ((fld (flowB (G j) (Ψ j ∘ φ))).J (t, 0) (W j u)) (W j v) := by
      rw [← on]
      change flowB (G j) (Ψ j ∘ φ) (t, 0) (W j ((W j).inverse _)) _ = _
      rw [on.inv.self_apply_inverse]
    rw [e1, v1.j_apply]
    have e2 : flowB (G j) (Ψ j ∘ φ) =ᶠ[𝓝 (t, 0)] fun x : ℝ × E ↦ A (s j, x) := by
      have k : Tendsto (fun x : ℝ × E ↦ (s j, x)) (𝓝 (t, 0)) (𝓝 (s j, (t, 0))) :=
        Continuous.tendsto (by fun_prop) (t, (0 : E))
      filter_upwards [k.eventually h2] with x hx
      exact hx.2.1 j rfl
    rw [e2.fderiv_eq, (dsnd (z := (s j, (t, (0 : E)))) h2.self_of_nhds.1).fderiv]
    rfl
  have sA := hA.self_of_nhds.1
  have key : fderiv ℝ A (0, (t, 0)) (0, (1, 0)) = (3 : ℝ) • Δ (PB (H t) φ) 0 := by
    rw [(InnerProductSpace.laplacian_congr_nhds e0).self_of_nhds]
    ext u v
    have l1 : Tendsto (fun j ↦ -1 / 2 * fderiv ℝ A (s j, (t, 0)) (0, (1, 0)) (W j u) (W j v)) atTop
        (𝓝 (-1 / 2 * fderiv ℝ A (0, (t, 0)) (0, (1, 0)) u v)) := by
      have m1 : Tendsto (fun j ↦ fderiv ℝ A (s j, (t, 0)) (0, (1, 0))) atTop
          (𝓝 (fderiv ℝ A (0, (t, 0)) (0, (1, 0)))) :=
        (((smoothD sA).clm_apply contDiffAt_const).continuousAt.tendsto).comp sj'
      have m2 (x : E) : Tendsto (fun j ↦ W j x) atTop (𝓝 x) :=
        ev_tends Wt tendsto_const_nhds
      exact (ev_tends (ev_tends m1 (m2 u)) (m2 v)).const_mul _
    have l2 : Tendsto (fun j ↦ ∑ k : Ix E, inner ℝ ((fld B).R (e k) u ((s j, 0), W j) (e k)) v) atTop
        (𝓝 (∑ k : Ix E, inner ℝ ((fld B).R (e k) u (center E 0) (e k)) v)) := by
      refine tendsto_finsetSum _ fun k _ ↦ ?_
      have g : (fld B).Good (center E 0) := v0.good (ON_center n0).inv
      have m3 : Tendsto (fun j ↦ (((s j, 0), W j) : Z E)) atTop (𝓝 (center E 0)) :=
        sj.prodMk_nhds Wt
      exact (ev_tends ((g.smR (e k) u).continuousAt.tendsto.comp m3) tendsto_const_nhds).inner
        tendsto_const_nhds
    have l3 := tendsto_nhds_unique (l1.congr' (ev.mono fun j hj ↦ hj u v)) l2
    simp only [R_center v0 n0] at l3
    have l4 := n0.trace_eq (stdOrthonormalBasis ℝ E) u v
    have l5 : -1 / 2 * fderiv ℝ A (0, (t, 0)) (0, (1, 0)) u v =
        -(1 / 2 : ℝ) * (((3 : ℝ) • Δ (slice B 0) 0) u v) := l3.trans l4.symm
    linarith
  rw [← key]
  have d1 : HasDerivAt (fun r : ℝ ↦ A (0, (r, 0))) (fderiv ℝ A (0, (t, 0)) (0, (1, 0))) t :=
    (df sA).hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ ↦ ((0 : ℝ), (r, (0 : E)))) t
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)))
  have k : Tendsto (fun r : ℝ ↦ ((0 : ℝ), (r, (0 : E)))) (𝓝 t) (𝓝 (0, (t, 0))) :=
    Continuous.tendsto (by fun_prop) t
  have e3 : (fun r ↦ PB (H r) φ 0) =ᶠ[𝓝 t] fun r : ℝ ↦ A (0, (r, 0)) := by
    filter_upwards [k.eventually hA] with r hr
    exact hr.2.2 rfl
  letI : NormedAddCommGroup (Bil E) := inferInstance
  letI : NormedSpace ℝ (Bil E) := inferInstance
  exact HasDerivAt.congr_of_eventuallyEq (F := Bil E) d1 e3

end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff

namespace H3

section Jets
variable {X Y F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem jets_near {A : X × Y → F} {z₀ : X × Y} (h : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ A z) (m : ℕ) :
    ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞
      (fun z : X × Y ↦ iteratedFDeriv ℝ m (fun u ↦ A (z.1, u)) z.2) z := by
  induction m with
  | zero =>
    filter_upwards [h] with z hz
    have e : (fun z : X × Y ↦ iteratedFDeriv ℝ 0 (fun u ↦ A (z.1, u)) z.2) =
        fun z ↦ (continuousMultilinearCurryFin0 ℝ Y F).symm (A z) := by
      funext z
      rw [iteratedFDeriv_zero_eq_comp]
      rfl
    rw [e]
    exact (continuousMultilinearCurryFin0 ℝ Y F).symm.contDiff.contDiffAt.comp z hz
  | succ m ih =>
    filter_upwards [ih.eventually_nhds] with z hz
    let D : X × Y → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ Y) F :=
      fun z ↦ iteratedFDeriv ℝ m (fun u ↦ A (z.1, u)) z.2
    have e : (fun z : X × Y ↦ iteratedFDeriv ℝ (m + 1) (fun u ↦ A (z.1, u)) z.2) =ᶠ[𝓝 z]
        fun z ↦ (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ Y) F).symm
          (fderiv ℝ D z ∘L .inr ℝ X Y) := by
      filter_upwards [hz] with y hy
      have h1 : HasFDerivAt (fun u ↦ D (y.1, u)) (fderiv ℝ D y ∘L .inr ℝ X Y) y.2 := dsnd hy
      rw [iteratedFDeriv_succ_eq_comp_left]
      exact congrArg _ h1.fderiv
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
    have h2 : ContDiffAt ℝ ∞ (fderiv ℝ D) z := smoothD hz.self_of_nhds
    have h3 : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ D y ∘L .inr ℝ X Y) z :=
      h2.clm_comp contDiffAt_const
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ Y) F).symm.contDiff.contDiffAt.comp
      z h3

theorem conv_core {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A : ℝ × (ℝ × E) → F} {B : ℝ → E → F} {Bj : ℕ → ℝ → E → F} {s : ℕ → ℝ}
    (hs0 : Tendsto s atTop (𝓝 0)) {t₁ : ℝ} {u₁ : E}
    (hA : ∀ᶠ z in 𝓝 ((0 : ℝ), (t₁, u₁)), ContDiffAt ℝ ∞ A z ∧
      (∀ j, s j = z.1 → Bj j z.2.1 z.2.2 = A z) ∧ (z.1 = 0 → B z.2.1 z.2.2 = A z))
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 (t₁, u₁), ∀ᶠ j in atTop, ∀ z ∈ V,
      dist (iteratedFDeriv ℝ m (B z.1) z.2) (iteratedFDeriv ℝ m (Bj j z.1) z.2) < ε := by
  let g : (ℝ × ℝ) × E → ℝ × (ℝ × E) := fun z ↦ (z.1.1, (z.1.2, z.2))
  have hg : ContDiff ℝ ∞ g := by fun_prop
  have hg0 : Tendsto g (𝓝 ((0, t₁), u₁)) (𝓝 (0, (t₁, u₁))) := hg.continuous.tendsto _
  have hA' := hg0.eventually hA
  have hs : ∀ᶠ z in 𝓝 (((0 : ℝ), t₁), u₁), ContDiffAt ℝ ∞ (fun z ↦ A (g z)) z := by
    filter_upwards [hA'] with z hz
    exact hz.1.comp z hg.contDiffAt
  let D : (ℝ × ℝ) × E → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F :=
    fun z ↦ iteratedFDeriv ℝ m (fun u ↦ A (g (z.1, u))) z.2
  have hD : ContinuousAt D ((0, t₁), u₁) := (jets_near hs m).self_of_nhds.continuousAt
  have h1 := hD.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  have h2 := (h1.and hA'.eventually_nhds)
  rw [nhds_prod_eq, nhds_prod_eq] at h2
  obtain ⟨P, hP, Q, hQ, h3⟩ := eventually_prod_iff.mp h2
  obtain ⟨P1, hP1, P2, hP2, h4⟩ := eventually_prod_iff.mp hP
  have h5 : ∀ᶠ z in 𝓝 (t₁, u₁), P2 z.1 ∧ Q z.2 := by
    rw [nhds_prod_eq]
    exact hP2.prod_mk hQ
  refine ⟨{z | P2 z.1 ∧ Q z.2}, h5, ?_⟩
  have h0 : P1 0 := hP1.self_of_nhds
  filter_upwards [hs0.eventually hP1] with j hj z hz
  have a1 := h3 (h4 h0 hz.1) hz.2
  have a2 := h3 (h4 hj hz.1) hz.2
  have e1 : iteratedFDeriv ℝ m (B z.1) z.2 = D ((0, z.1), z.2) := by
    have : B z.1 =ᶠ[𝓝 z.2] fun u ↦ A (g ((0, z.1), u)) := by
      have hc : Tendsto (fun u : E ↦ (((0 : ℝ), z.1), u)) (𝓝 z.2) (𝓝 ((0, z.1), z.2)) :=
        (Continuous.prodMk_right _).tendsto _
      filter_upwards [hc.eventually a1.2] with u hu
      exact hu.2.2 rfl
    exact (Filter.EventuallyEq.iteratedFDeriv ℝ this m).self_of_nhds
  have e2 : iteratedFDeriv ℝ m (Bj j z.1) z.2 = D ((s j, z.1), z.2) := by
    have : Bj j z.1 =ᶠ[𝓝 z.2] fun u ↦ A (g ((s j, z.1), u)) := by
      have hc : Tendsto (fun u : E ↦ ((s j, z.1), u)) (𝓝 z.2) (𝓝 ((s j, z.1), z.2)) :=
        (Continuous.prodMk_right _).tendsto _
      filter_upwards [hc.eventually a2.2] with u hu
      exact hu.2.1 j rfl
    exact (Filter.EventuallyEq.iteratedFDeriv ℝ this m).self_of_nhds
  rw [e1, e2]
  calc dist (D ((0, z.1), z.2)) (D ((s j, z.1), z.2)) ≤
      dist (D ((0, z.1), z.2)) (D ((0, t₁), u₁)) + dist (D ((s j, z.1), z.2)) (D ((0, t₁), u₁)) :=
        dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add a1.1 a2.1
    _ = ε := add_halves ε

end Jets

variable {E N : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  {M : ℕ → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] {G : ∀ i, ℝ → Met E (M i)} {I : Set ℝ} {s : ℕ → ℝ}
  {Ψ : ∀ j, N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M j} {H : ℝ → Met E N}

theorem Lim.conv (h : Lim G I s Ψ H) {f : E → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (m : ℕ) :
    TendstoLocallyUniformlyOn
      (fun j (z : ℝ × E) ↦ iteratedFDeriv ℝ m (PB (G j z.1) (Ψ j ∘ f)) z.2)
      (fun z ↦ iteratedFDeriv ℝ m (PB (H z.1) f) z.2) atTop (I ×ˢ univ) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  rintro ε hε ⟨t₁, u₁⟩ ⟨ht, -⟩
  obtain ⟨A, -, hA⟩ := h.md f hf u₁
  obtain ⟨V, hV, h1⟩ := conv_core (F := Bil E) (B := fun t ↦ PB (H t) f)
    (Bj := fun j t ↦ PB (G j t) (Ψ j ∘ f)) h.s0 (hA t₁ ht) m hε
  exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, h1⟩

end H3

end

noncomputable section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff Laplacian

namespace H3

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section TVS
variable {F : Type} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
  {c : ℝ → F} {c' : F} {I J : Set ℝ} {t : ℝ}

theorem dw_mono (hJI : J ⊆ I) (h : HasDerivWithinAt c c' I t) : HasDerivWithinAt c c' J t :=
  ⟨h.isLittleOTVS.mono (Filter.prod_mono (nhdsWithin_mono t hJI) le_rfl)⟩

theorem dw_at (h : HasDerivAt c c' t) : HasDerivWithinAt c c' I t :=
  ⟨h.isLittleOTVS.mono (Filter.prod_mono nhdsWithin_le_nhds le_rfl)⟩

end TVS

/-- The Ricci flow equation on a set of times. -/
def RF {N : Type} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    (G : ℝ → Met E N) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ φ, NChart (G t) φ → ContDiffOn ℝ ∞ (flowB G φ) (I ×ˢ univ) ∧
    HasDerivWithinAt (fun s ↦ PB (G s) φ 0) ((3 : ℝ) • Δ (PB (G t) φ) 0) I t

theorem RF.ricci {N : Type} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {G : ℝ → Met E N} {I : Set ℝ} (h : RF G I) {a b : ℝ} (hab : Icc a b ⊆ I) : Ricci G a b :=
  by
  intro t ht φ hφ
  obtain ⟨h1, h2⟩ := h t (hab ht) φ hφ
  constructor
  · exact ContDiffOn.mono h1 (prod_mono hab Subset.rfl)
  · exact dw_mono hab h2

theorem main {M : ℕ → Type} [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
    [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
    {I : Set ℝ} {t₀ ι D : ℝ} {G : ∀ i, ℝ → Met E (M i)}
    (hop : IsOpen I) (hoc : I.OrdConnected) (h0 : t₀ ∈ I) (hι : 0 < ι) (hF : ∀ i, RF (G i) I)
    (hK : ∀ J ⊆ I, IsCompact J → ∃ K, ∀ i, ∀ t ∈ J, Bound (G i t) 2 K)
    (hd : ∀ i x y, dR (G i t₀) x y ≤ D ∧ (dR (G i t₀) x y < ι →
      ∃! m, dR (G i t₀) x m = dR (G i t₀) x y / 2 ∧ dR (G i t₀) y m = dR (G i t₀) x y / 2)) :
    ∃ (k : ℕ → ℕ) (H : ℝ → Met E (M (k 0)))
      (ψ : ∀ i, M (k 0) ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M (k i)),
      StrictMono k ∧ RF H I ∧ ∀ φ : E → M (k 0), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ →
      ∀ m, TendstoLocallyUniformlyOn
        (fun i (z : ℝ × E) ↦ iteratedFDeriv ℝ m (PB (G (k i) z.1) (ψ i ∘ φ)) z.2)
        (fun z ↦ iteratedFDeriv ℝ m (PB (H z.1) φ) z.2) atTop (I ×ˢ univ) := by
  have hfam : Fam G I := by
    refine ⟨hop, hoc, fun a b hab i ↦ (hF i).ricci hab, fun a b hab ↦ ?_⟩
    obtain ⟨K, hK'⟩ := hK (Icc a b) hab isCompact_Icc
    exact ⟨max K 0, le_max_right _ _, fun i t ht φ hφ ↦ (hK' i t ht φ hφ).trans (le_max_left _ _)⟩
  obtain ⟨n, ρ, φ, hU⟩ := ua_ex hfam h0 hι (fun i x y ↦ (hd i x y).1) (fun i x y ↦ (hd i x y).2)
  obtain ⟨β, k₂, cc, BB, hk, hL⟩ := lm_ex hU hop hoc h0
  obtain ⟨l, Ψ, hm⟩ := hL.mdl
  obtain ⟨H, hH⟩ := hm.limit h0
  refine ⟨fun j ↦ k₂ (l + j), H, Ψ, fun i j hij ↦ hk (Nat.add_lt_add_left hij l), ?_, ?_⟩
  · intro t ht f hf
    refine ⟨hH.smooth hf.1, ?_⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hop t ht
    have hab : Icc (t - ε / 2) (t + ε / 2) ⊆ I := by
      intro x hx
      apply hb
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have h3 : HasDerivAt (fun r ↦ PB (H r) f 0) ((3 : ℝ) • Δ (PB (H t) f) 0) t :=
      hH.flow hab ⟨by linarith, by linarith⟩ (fun j ↦ (hF _).ricci hab) hf
    exact dw_at h3
  · intro f hf m
    exact hH.conv hf m

end H3

end

section

open Set Filter Topology Manifold ShiEstimate
open scoped ContDiff Laplacian

theorem OMA.solution : OMA.R_mo_483679_R1_H1_R1.H3 := by
  intro E _ _ _ M _ _ _ _ _ _ _ X P N F I t₀ ι D G hop hoc h0 hι hF hK hd
  exact H3.main (E := E) (M := M) (G := G) hop hoc h0 hι hF hK hd

end
