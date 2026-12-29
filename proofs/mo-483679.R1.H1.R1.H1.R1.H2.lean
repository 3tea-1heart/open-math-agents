import OMAReductions.R_mo_483679_R1_H1_R1_H1_R1
import Mathlib

-- Source: proofs/mo-483679.R1.H1.R1.H2.lean
-- Credit: mo-483679.R1.H1.R1.H2, ShiEstimate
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

theorem koszulCovector_apply (B : E → Bilinear E) (x u v w : E) :
    koszulCovector B x u v w = koszul B x u v w := rfl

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

theorem Normal.geo (h : Normal B) :
    ∀ᶠ x in 𝓝 0, christoffelMap B x x x = 0 := by
  filter_upwards [h.first, h.reg, h.radial] with x hp hm hrad
  apply hm.ext
  intro w
  have he (u v : E) : B x u v + fderiv ℝ B x u x v = inner ℝ u v := by
    rw [← ContinuousLinearMap.add_apply, hp]
    rfl
  have he₁ := he x w
  have he₂ := he w x
  rw [hm.sy w x, hrad, real_inner_comm w x] at he₂
  rw [hm.spec, map_zero, ContinuousLinearMap.zero_apply]
  linarith only [he₁, he₂, hrad w]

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
namespace ShiEstimate
open Set Filter Topology Manifold
open scoped ContDiff Laplacian
open Bundle (ContMDiffRiemannianMetric RiemannianBundle)
open Patch Fields

namespace Terminal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {p : Patch E} {n : ℕ} {f g : Z E → ℝ} {z : Z E} {B : Family E} {S : Set E}
  {c d T : ℝ} {x : ℝ × E}

def Xv (p : Patch E) (v : E) (z : Z E) : Z E := p.D.X (z.2.inverse v) z

def dh (p : Patch E) (v : E) (f : Z E → ℝ) (z : Z E) : ℝ :=
  fderiv ℝ f z (Xv p v z)

def Sm (p : Patch E) (f : Z E → ℝ) := ∀ z ∈ p.P, ContDiffAt ℝ ∞ f z

def Bd (p : Patch E) (f : Z E → ℝ) := ∃ C : ℝ, ∀ z ∈ p.P, |f z| ≤ C

def HB (p : Patch E) : ℕ → (Z E → ℝ) → Prop
  | 0, f => Sm p f ∧ Bd p f
  | n+1, f => (Sm p f ∧ Bd p f) ∧ ∀ v, HB p n (dh p v f)

theorem Sm.dh (h : Sm p f) (v : E) : Sm p (dh p v f) := by
  intro z hz
  have hi : ContDiffAt ℝ ∞ (fun y : Z E ↦ y.2.inverse v) z :=
    ((p.good hz).inv.contDiffAt_map_inverse.comp z contDiffAt_snd).clm_apply contDiffAt_const
  exact (smoothD (h z hz)).clm_apply ((p.good hz).xL_smooth.clm_apply hi)

theorem HB.base (h : HB p n f) : Sm p f ∧ Bd p f := by
  cases n with
  | zero => exact h
  | succ => exact h.1

theorem HB.down (h : HB p (n+1) f) : HB p n f := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, fun v ↦ ih (h.2 v)⟩

theorem HB.congr (h : HB p n f) (hg : Sm p g) (he : ∀ z ∈ p.P, f z = g z) : HB p n g := by
  have b : Bd p g := by
    obtain ⟨C,hC⟩ := h.base.2
    exact ⟨C,fun z hz ↦ he z hz ▸ hC z hz⟩
  induction n generalizing f g with
  | zero => exact ⟨hg,b⟩
  | succ n ih =>
    have hh (v : E) (z : Z E) (hz : z ∈ p.P) : dh p v f z = dh p v g z :=
      (p.tx z hz (z.2.inverse v)).der (df (h.1.1 z hz)) (df (hg z hz))
        (Eventually.of_forall he)
    refine ⟨⟨hg,b⟩, fun v ↦ ih (h.2 v) (hg.dh v) (hh v) ?_⟩
    obtain ⟨C,hC⟩ := (h.2 v).base.2
    exact ⟨C,fun z hz ↦ hh v z hz ▸ hC z hz⟩

theorem HB.const (p : Patch E) (n : ℕ) (a : ℝ) : HB p n (fun _ ↦ a) := by
  have hc (r : ℝ) : Sm p (fun _ ↦ r) ∧ Bd p (fun _ ↦ r) :=
    ⟨fun _ _ ↦ contDiffAt_const, |r|, fun _ _ ↦ le_rfl⟩
  induction n generalizing a with
  | zero => exact hc a
  | succ n ih =>
    refine ⟨hc a, fun v ↦ ?_⟩
    unfold dh
    rw [fderiv_fun_const]
    exact ih 0

theorem HB.add (h : HB p n f) (k : HB p n g) : HB p n (fun z ↦ f z + g z) := by
  have aux {f g : Z E → ℝ} (h : Sm p f ∧ Bd p f) (k : Sm p g ∧ Bd p g) :
      HB p 0 (fun z ↦ f z + g z) := by
    obtain ⟨C,hC⟩ := h.2
    obtain ⟨D,hD⟩ := k.2
    exact ⟨fun z hz ↦ (h.1 z hz).add (k.1 z hz), C+D,
      fun z hz ↦ (abs_add_le _ _).trans (add_le_add (hC z hz) (hD z hz))⟩
  induction n generalizing f g with
  | zero => exact aux h.base k.base
  | succ n ih =>
    have h0 := aux h.base k.base
    refine ⟨h0, fun v ↦ ?_⟩
    have a : HB p n (fun z ↦ dh p v f z + dh p v g z) := by
      exact ih (h.2 v) (k.2 v)
    refine a.congr (h0.base.1.dh v) fun z hz ↦ ?_
    rw [dh, dh, dh, fderiv_fun_add (df (h.base.1 z hz)) (df (k.base.1 z hz))]
    rfl

theorem HB.mul (h : HB p n f) (k : HB p n g) : HB p n (fun z ↦ f z * g z) := by
  have aux {f g : Z E → ℝ} (h : Sm p f ∧ Bd p f) (k : Sm p g ∧ Bd p g) :
      HB p 0 (fun z ↦ f z * g z) := by
    obtain ⟨C,hC⟩ := h.2
    obtain ⟨D,hD⟩ := k.2
    refine ⟨fun z hz ↦ (h.1 z hz).mul (k.1 z hz), C*D, fun z hz ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hC z hz) (hD z hz) (abs_nonneg _) ((abs_nonneg _).trans (hC z hz))
  induction n generalizing f g with
  | zero => exact aux h.base k.base
  | succ n ih =>
    have h0 := aux h.base k.base
    refine ⟨h0, fun v ↦ ?_⟩
    refine ((ih h.down (k.2 v)).add (ih k.down (h.2 v))).congr (h0.base.1.dh v)
      fun z hz ↦ ?_
    rw [dh, dh, dh, fderiv_fun_mul (df (h.base.1 z hz)) (df (k.base.1 z hz))]
    rfl

theorem HB.sum {ι : Type} [Fintype ι] {F : ι → Z E → ℝ} (h : ∀ i, HB p n (F i)) :
    HB p n (fun z ↦ ∑ i, F i z) := by
  classical
  suffices ∀ s : Finset ι, HB p n (fun z ↦ ∑ i ∈ s, F i z) from this _
  intro s
  induction s using Finset.induction with
  | empty => simpa using HB.const p n 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

def In (p : Patch E) (n : ℕ) :=
  ∀ u v : E, HB p n (fun z ↦ co v (z.2.inverse u))

def Out (p : Patch E) (n : ℕ) :=
  ∀ u v : E, HB p n (fun z ↦ co v (z.2 u))

def Shi (p : Patch E) :=
  ∀ m : ℕ, ∀ f ∈ (frame E).W m, Bd p (p.rep f)

theorem control (hs : Shi p) (h : In p n) (m : ℕ) (a : A E) (ha : a ∈ (frame E).W m) :
    HB p n (p.rep a) := by
  have aux (m : ℕ) (a : A E) (ha : a ∈ (frame E).W m) : HB p 0 (p.rep a) :=
    ⟨fun _ hz ↦ rep_sm a hz, hs m a ha⟩
  induction n generalizing m a with
  | zero => exact aux m a ha
  | succ n ih =>
    refine ⟨aux m a ha, fun v ↦ ?_⟩
    have hi : In p n := fun u w ↦ (h u w).down
    have hb := HB.sum fun i : Ix E ↦ (hi v (e i)).mul
      (ih hi _ _ ((frame E).X_mem i ha))
    refine hb.congr ((aux m a ha).base.1.dh v) fun z hz ↦ ?_
    rw [dh, Xv, decompX hz]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (_ * ·) (rep_eq ((frame E).X i a) hz)


end Terminal
end ShiEstimate
end

noncomputable section
namespace ShiEstimate
open Set Filter Topology Manifold
open scoped ContDiff Laplacian
open Bundle (ContMDiffRiemannianMetric RiemannianBundle)
open Patch Fields

namespace Terminal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {p : Patch E} {n : ℕ} {f g : Z E → ℝ} {z : Z E} {B : Family E} {S : Set E}
  {c d T : ℝ} {x : ℝ × E}

local instance bilNA : NormedAddCommGroup (Bil E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := E →L[ℝ] ℝ)

local instance bilNS : NormedSpace ℝ (Bil E) := ContinuousLinearMap.toNormedSpace

local instance bxNA : NormedAddCommGroup (E →L[ℝ] Bil E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := Bil E)

local instance bxNS : NormedSpace ℝ (E →L[ℝ] Bil E) := ContinuousLinearMap.toNormedSpace

local instance connNA : NormedAddCommGroup (Conn E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := Lin E)

local instance connNS : NormedSpace ℝ (Conn E) := ContinuousLinearMap.toNormedSpace

local instance cxNA : NormedAddCommGroup (E →L[ℝ] Conn E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := Conn E)

local instance cxNS : NormedSpace ℝ (E →L[ℝ] Conn E) := ContinuousLinearMap.toNormedSpace


variable {D : Fields E}

theorem diff_U (h : D.Good z) {r t : Z E → E} (hr : DifferentiableAt ℝ r z)
    (ht : DifferentiableAt ℝ t z) (he : ∀ᶠ y in 𝓝 z, y.2 (r y) = t y) (w : Z E) :
    z.2 (fderiv ℝ r z w) + w.2 (r z) = fderiv ℝ t z w := by
  rw [← Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
    (show (fun y : Z E ↦ y.2 (r y)) =ᶠ[𝓝 z] t from he), da differentiableAt_snd hr, fderiv_snd]
  rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem time_C (h : D.Good z) (u v : E) :
    fderiv ℝ D.C z.1 (1,0) (z.2 u) (z.2 v) =
      -z.2 (D.P u z v + fderiv ℝ (D.s v) z (D.X u z)) := by
  have hj : DifferentiableAt ℝ (fun y : Z E ↦ D.J y.1) z := (df h.j).comp z differentiableAt_fst
  have hu := diff_U h (df (h.sms v))
    (hj.clm_apply (differentiableAt_snd.clm_apply (differentiableAt_const v)))
    (by filter_upwards [continuousAt_snd.eventually (ev_inv h.inv)] with y hy
        exact hy.self_apply_inverse _) (D.X u z)
  rw [da hj (differentiableAt_snd.clm_apply (differentiableAt_const v)),
    dac differentiableAt_snd, dcomp (df h.j) differentiableAt_fst, fderiv_snd, fderiv_fst] at hu
  have hx := congrArg (fun w : Z E ↦ w.2 v) (h.tx u)
  rw [Br,h.dX,h.dT] at hx
  simp only [X, V, Fields.T, s, Prod.snd_add, Prod.snd_sub, ContinuousLinearMap.neg_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_neg,
    h.inv.self_apply_inverse] at hx hu
  rw [map_add]
  change z.2 (fderiv ℝ (D.s v) z (D.X u z)) + _ =
    D.J z.1 (-(D.C z.1 (z.2 u) (z.2 v))) + fderiv ℝ D.J z.1 (0,z.2 u) (z.2 v) at hu
  rw [map_neg] at hu
  rw [eq_sub_iff_add_eq.mpr hu, eq_sub_iff_add_eq'.mpr hx.symm]
  abel

theorem resolve_bil (L : Bil E) {U : Lin E} (hi : U.IsInvertible) (u v : E) :
    L u v = ∑ i : Ix E, co (e i) (U.inverse u) *
      ∑ j : Ix E, co (e j) (U.inverse v) * L (U (e i)) (U (e j)) := by
  have he (w : E) : ∑ i : Ix E, co (e i) (U.inverse w) • U (e i) = w :=
    (expandMap U.toLinearMap _).symm.trans (hi.self_apply_inverse w)
  conv => lhs; rw [← he u, ← he v]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem lift_bil (hi : In p n) (L : Z E → Bil E)
    (hl : ∀ z ∈ p.P, ContDiffAt ℝ ∞ L z)
    (h : ∀ i j : Ix E, ∃ f, HB p n f ∧ ∀ z ∈ p.P, f z = L z (z.2 (e i)) (z.2 (e j)))
    (u v : E) : HB p n (fun z ↦ L z u v) := by
  choose f hf he using h
  have H := HB.sum fun i : Ix E ↦ (hi u (e i)).mul
    (HB.sum fun j : Ix E ↦ (hi v (e j)).mul (hf i j))
  refine H.congr (fun z hz ↦ ((hl z hz).clm_apply contDiffAt_const).clm_apply
    contDiffAt_const) fun z hz ↦ ?_
  rw [resolve_bil (L z) (p.good hz).inv u v]
  simp only [he _ _ z hz]

theorem time_B {z : Z E} (hv : Valid B z.1) (hU : ON (B z.1) z.2) (u v : E) :
    fderiv ℝ B z.1 (1,0) (z.2 u) (z.2 v) = -2 * co v ((fld B).s u z) := by
  have h := hU (z.2.inverse ((fld B).J z.1 (z.2 u))) v
  rw [hU.inv.self_apply_inverse, hv.j_apply] at h
  rw [co_eq, s]
  linarith

def dt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × E → F)
    (x : ℝ × E) := fderiv ℝ f x (1,0)

def lifted (f : ℝ × E → ℝ) (z : Z E) : ℝ := f z.1

structure Cylinder (p : Patch E) (B : Family E) (d T : ℝ) (S : Set E) : Prop where
  domain : p.P = frameSet B (Ioo d T ×ˢ S)
  fields : p.D = fld B
  valid : ∀ x ∈ Ico d T ×ˢ closure S, Valid B x
  op : IsOpen S
  comp : IsCompact (closure S)
  time : d < T
  shi : Shi p

namespace Cylinder

variable (h : Cylinder p B d T S)
include h

theorem mem (hz : z ∈ p.P) : z.1 ∈ Ioo d T ×ˢ S ∧ ON (B z.1) z.2 := by
  rw [h.domain] at hz
  exact hz

theorem hb (hz : z ∈ p.P) : Valid B z.1 :=
  h.valid _ ⟨⟨(h.mem hz).1.1.1.le,(h.mem hz).1.1.2⟩, subset_closure (h.mem hz).1.2⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem db (hi : In p n) (u v : E) :
    HB p n (lifted (dt fun x ↦ B x u v)) := by
  have hs (z : Z E) (hz : z ∈ p.P) : ContDiffAt ℝ ∞ (fun y : Z E ↦ dt B y.1) z :=
    ((smoothD (h.hb hz).smooth).clm_apply contDiffAt_const).comp z contDiffAt_fst
  have hk : HB p n (fun z ↦ dt B z.1 u v) := by
    refine lift_bil hi (fun z ↦ dt B z.1) hs ?_ u v
    intro i j
    refine ⟨_, (HB.const p n (-2)).mul (control h.shi hi _ _ ((frame E).s_mem i j)),
      fun z hz ↦ ?_⟩
    rw [rep_eq _ hz,dt,time_B (h.hb hz) (h.mem hz).2]
    change -2 * co (e j) (p.D.s (e i) z) = _
    rw [h.fields]
  refine hk.congr ?_ fun z hz ↦ ?_
  · intro z hz
    exact ((smoothD (((h.hb hz).smooth.clm_apply contDiffAt_const).clm_apply
      contDiffAt_const)).clm_apply contDiffAt_const).comp z contDiffAt_fst
  · have a := df (h.hb hz).smooth
    rw [lifted,dt,dt,dac (a.clm_apply (differentiableAt_const u)),dac a]

def proj (w : E) (L : Conn E) : Bil E :=
  (ContinuousLinearMap.compL ℝ E E ℝ (co w)).comp L

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem dc (hi : In p n) (ho : Out p n) (u v w : E) :
    HB p n (lifted (dt fun x ↦ co w ((fld B).C x u v))) := by
  have hs (z : Z E) (hz : z ∈ p.P) :
      ContDiffAt ℝ ∞ (fun y : Z E ↦ proj w (dt (fld B).C y.1)) z := by
    have a : ContDiffAt ℝ ∞ (fun y : Z E ↦ dt (fld B).C y.1) z :=
      ((smoothD (h.hb hz).c).clm_apply contDiffAt_const).comp z contDiffAt_fst
    exact contDiffAt_const.clm_comp a
  have hk : HB p n (fun z ↦ proj w (dt (fld B).C z.1) u v) := by
    refine lift_bil hi (fun z ↦ proj w (dt (fld B).C z.1)) hs ?_ u v
    intro i j
    refine ⟨_, (HB.const p n (-1)).mul (HB.sum fun k : Ix E ↦
      ((control h.shi hi _ _ ((frame E).p_mem i j k)).add
        (control h.shi hi _ _ ((frame E).X_mem i ((frame E).s_mem j k)))).mul
      (ho (e k) w)), fun z hz ↦ ?_⟩
    change _ = co w (fderiv ℝ (fld B).C z.1 (1,0) (z.2 (e i)) (z.2 (e j)))
    rw [← h.fields,time_C (p.good hz),map_neg,neg_one_mul]
    congr 1
    refine Eq.trans ?_ (expandMap ((co w).comp z.2).toLinearMap _).symm
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rep_eq _ hz,rep_eq _ hz,map_add]
    change (co (e k) (p.D.P (e i) z (e j)) +
      p.ev z hz ((hor (e i)).op (Patch.S (e j) (e k)))) * _ = _
    rw [ds _ hz]
    rfl
  refine hk.congr ?_ fun z hz ↦ ?_
  · intro z hz
    have a : ContDiffAt ℝ ∞ (fun x ↦ co w ((fld B).C x u v)) z.1 :=
      (co w).contDiff.contDiffAt.comp _ (((h.hb hz).c.clm_apply contDiffAt_const).clm_apply
        contDiffAt_const)
    exact ((smoothD a).clm_apply contDiffAt_const).comp z contDiffAt_fst
  · have a := df (h.hb hz).c
    have b := a.clm_apply (differentiableAt_const u)
    rw [lifted,dt,dt,dcomp (co w).differentiableAt
      (b.clm_apply (differentiableAt_const v)),(co w).fderiv,dac b,dac a]
    rfl

end Cylinder

end Terminal
end ShiEstimate
end

noncomputable section
namespace ShiEstimate
open Set Filter Topology Manifold
open scoped ContDiff Laplacian
open Bundle (ContMDiffRiemannianMetric RiemannianBundle)
open Patch Fields

namespace Terminal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {p : Patch E} {n : ℕ} {f g : Z E → ℝ} {z : Z E} {B : Family E} {S : Set E}
  {c d T : ℝ} {x : ℝ × E}

theorem osc {g q : ℝ → ℝ} {t C : ℝ} (ht : d < t)
    (hg : ∀ a ∈ Icc d t, HasDerivAt g (q a) a)
    (hq : ∀ a ∈ Ioo d t, |q a| ≤ C) : |g t - g d| ≤ C * (t - d) := by
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope g q ht
    (fun x hx ↦ (hg _ hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hg _ (Ioo_subset_Icc_self hx))
  have h := hq a ha
  rwa [he,abs_div,abs_of_pos (sub_pos.mpr ht),div_le_iff₀ (sub_pos.mpr ht)] at h

theorem compare {g q : ℝ → ℝ} {t C : ℝ} (ht : t ∈ Ioo d T) (hc : 0 ≤ C)
    (hp : ∀ a ∈ Icc d t, 0 < g a) (hg : ∀ a ∈ Icc d t, HasDerivAt g (q a) a)
    (hq : ∀ a ∈ Ioo d t, |q a| ≤ C * g a) :
    g t ≤ Real.exp (C * (T-d)) * g d ∧ g d ≤ Real.exp (C * (T-d)) * g t := by
  have h := osc (g := fun a ↦ Real.log (g a)) (q := fun a ↦ q a / g a) (C := C) ht.1
    (fun a ha ↦ (hg a ha).log (hp a ha).ne') (fun a ha ↦ by
      have h := hp a (Ioo_subset_Icc_self ha)
      rw [abs_div, abs_of_pos h,div_le_iff₀ h]
      exact hq a ha)
  have h' := abs_le.mp (h.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub ht.2.le (le_refl d)) hc))
  have e : ∀ a b : ℝ, 0 < a → 0 < b → Real.log a - Real.log b ≤ C * (T-d) →
      a ≤ Real.exp (C * (T-d)) * b := by
    intro a b ha hb he
    rw [← div_le_iff₀ hb]
    rw [← Real.log_div ha.ne' hb.ne'] at he
    exact (Real.log_le_iff_le_exp (by positivity)).mp he
  have a := hp d (left_mem_Icc.mpr ht.1.le)
  have b := hp t (right_mem_Icc.mpr ht.1.le)
  exact ⟨e _ _ b a h'.2,e _ _ a b (by linarith only [h'.1])⟩

def Close (B : Family E) (d : ℝ) (S : Set E) :=
  ∀ x ∈ S, ‖B (d,x) - unitBil E‖ < 1/2

theorem init_bound (hs : Close B d S) {y : E} (hy : y ∈ S) (u : E) :
    B (d,y) u u ≤ 2 * ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 ≤ 2 * B (d,y) u u := by
  have h := hs y hy
  have h' := ((B (d,y) - unitBil E) u).le_opNorm u
  have a := h'.trans (mul_le_mul_of_nonneg_right
    (((B (d,y) - unitBil E).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))) (norm_nonneg _))
  change |B (d,y) u u - inner ℝ u u| ≤ _ at a
  rw [real_inner_self_eq_norm_sq] at a
  exact ⟨by nlinarith [(abs_le.mp a).2], by nlinarith [(abs_le.mp a).1]⟩

theorem basis_le (u : E) (i : Ix E) : |co (e i) u| ≤ ‖u‖ := by
  rw [co_eq]
  exact (abs_real_inner_le_norm _ _).trans (by
    rw [show ‖e i‖ = 1 from (stdOrthonormalBasis ℝ E).norm_eq_one i, mul_one])


namespace Cylinder

variable (h : Cylinder p B d T S)
include h

theorem on_exists (hx : x ∈ Ioo d T ×ˢ S) : ∃ U, (x,U) ∈ p.P := by
  have v := h.valid x ⟨⟨hx.1.1.le,hx.1.2⟩,subset_closure hx.2⟩
  obtain ⟨U,hU⟩ := exists_on v.symm.self_of_nhds v.pos
  rw [h.domain]
  exact ⟨U,hx,hU⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ioo d T ×ˢ S, ∀ u : E, |dt B x u u| ≤ C * B x u u := by
  choose L hL using fun i j : Ix E ↦ h.shi 0 _ ((frame E).s_mem i j)
  refine ⟨∑ i, ∑ j, 2 * |L i j|, by positivity, fun x hx u ↦ ?_⟩
  obtain ⟨U,hU⟩ := h.on_exists hx
  have hu := (h.mem hU).2
  have hu' : ON (B x) U := hu
  have he : B x u u = ‖U.inverse u‖ ^ 2 := by
    simpa only [hu'.inv.self_apply_inverse,real_inner_self_eq_norm_sq] using
      hu' (U.inverse u) (U.inverse u)
  have bd (i j : Ix E) : |dt B x (U (e i)) (U (e j))| ≤ 2 * |L i j| := by
    have hi := hL i j (x,U) hU
    rw [rep_eq _ hU] at hi
    change |co (e j) (p.D.s (e i) (x,U))| ≤ _ at hi
    rw [h.fields] at hi
    rw [dt,time_B (z := (x,U)) (h.hb hU) hu,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (hi.trans (le_abs_self _)) (by norm_num)
  rw [resolve_bil (dt B x) hu'.inv u u,he,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.mul_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul,abs_mul]
  calc
    _ ≤ ‖U.inverse u‖ * (‖U.inverse u‖ * (2 * |L i j|)) :=
      mul_le_mul (basis_le _ i)
        (mul_le_mul (basis_le _ j) (bd i j) (abs_nonneg _) (norm_nonneg _))
        (by positivity) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem equivalence (hs : Close B d S) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ioo d T ×ˢ S, ∀ u : E,
      B x u u ≤ C * ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 ≤ C * B x u u := by
  obtain ⟨C,hc,H⟩ := h.rate
  refine ⟨2 * Real.exp (C * (T-d)),by positivity,?_⟩
  rintro ⟨t,y⟩ ⟨ht,hy⟩ u
  by_cases hu : u = 0
  · simp [hu]
  have hv (a : ℝ) (ha : a ∈ Icc d t) :=
    h.valid (a,y) ⟨⟨ha.1,ha.2.trans_lt ht.2⟩,subset_closure hy⟩
  have ht' (a : ℝ) (ha : a ∈ Icc d t) :
      HasDerivAt (fun b ↦ B (b,y) u u) (dt B (a,y) u u) a := by
    have h1 := df (hv a ha).smooth
    have h2 := h1.clm_apply (differentiableAt_const u)
    have hh := dtime_at (x := (a,y)) (h2.clm_apply (differentiableAt_const u))
    rw [dac h2,dac h1] at hh
    exact hh
  have hh := compare (g := fun a ↦ B (a,y) u u) (q := fun a ↦ dt B (a,y) u u)
    ht hc (fun a ha ↦ (hv a ha).pos u hu) ht'
    (fun a ha ↦ H (a,y) ⟨⟨ha.1,ha.2.trans ht.2⟩,hy⟩ u)
  have hi := init_bound hs hy u
  have hk := mul_le_mul_of_nonneg_left hi.1 (Real.exp_pos (C * (T-d))).le
  dsimp only at hi hh hk
  exact ⟨by linarith only [hh.1,hk], by linarith only [hi.2,hh.2]⟩

omit h in
theorem co_est {u : E} {C : ℝ} (h : ‖u‖ ^ 2 ≤ C) (v : E) : |co v u| ≤ (C+1)*‖v‖ := by
  rw [co_eq]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖u‖-1)]) (norm_nonneg v))

theorem frame_zero (hs : Close B d S) : In p 0 ∧ Out p 0 := by
  obtain ⟨C,hC,H⟩ := h.equivalence hs
  constructor
  · intro u v
    refine ⟨fun z hz ↦ (co v).contDiff.contDiffAt.comp z
      ((p.good hz).smoothInv.clm_apply contDiffAt_const), (C*‖u‖^2+1)*‖v‖,fun z hz ↦ ?_⟩
    apply co_est
    have ho := (h.mem hz).2
    have he := ho (z.2.inverse u) (z.2.inverse u)
    rw [ho.inv.self_apply_inverse,real_inner_self_eq_norm_sq] at he
    rw [← he]
    exact (H _ (h.mem hz).1 u).1
  · intro u v
    refine ⟨fun z _ ↦ (co v).contDiff.contDiffAt.comp z
      (contDiffAt_snd.clm_apply contDiffAt_const), (C*‖u‖^2+1)*‖v‖,fun z hz ↦ ?_⟩
    apply co_est
    have he := (H _ (h.mem hz).1 (z.2 u)).2
    rwa [(h.mem hz).2,real_inner_self_eq_norm_sq] at he


end Cylinder

end Terminal
end ShiEstimate
end

noncomputable section
namespace ShiEstimate
open Set Filter Topology Manifold
open scoped ContDiff Laplacian
open Bundle (ContMDiffRiemannianMetric RiemannianBundle)
open Patch Fields

namespace Terminal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {p : Patch E} {n : ℕ} {f g : Z E → ℝ} {z : Z E} {B : Family E} {S : Set E}
  {c d T : ℝ} {x : ℝ × E}

def dir {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E) (f : ℝ × E → F)
    (x : ℝ × E) := fderiv ℝ f x (0,u)

theorem dir_eq (hz : z ∈ p.P) (u : E) {f : ℝ × E → ℝ} (hf : ContDiffAt ℝ ∞ f z.1) :
    dh p u (lifted f) z = dir u f z.1 := by
  unfold dh lifted dir
  rw [dcomp (df hf) differentiableAt_fst,fderiv_fst]
  change fderiv ℝ f z.1 (0,z.2 (z.2.inverse u)) = _
  rw [(p.good hz).inv.self_apply_inverse]

theorem comm (u : E) {f : ℝ × E → ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    dir u (dt f) x = dt (dir u f) x := by
  unfold dt dir
  rw [dac (df (smoothD hf)),dac (df (smoothD hf)),dsymm hf]


namespace Cylinder

variable (h : Cylinder p B d T S)
include h

variable {f : ℝ × E → ℝ}

theorem mixed (hf : ∀ x ∈ Ioo d T ×ˢ S, ContDiffAt ℝ ∞ f x)
    (hb : HB p (n+1) (lifted (dt f))) (u : E) : HB p n (lifted (dt (dir u f))) := by
  refine (hb.2 u).congr ?_ ?_
  · intro z hz
    have a : ContDiffAt ℝ ∞ (dir u f) z.1 :=
      (smoothD (hf _ (h.mem hz).1)).clm_apply contDiffAt_const
    exact ((smoothD a).clm_apply contDiffAt_const).comp z contDiffAt_fst
  · intro z hz
    have a := hf _ (h.mem hz).1
    rw [dir_eq (f := dt f) hz _ ((smoothD a).clm_apply contDiffAt_const),comm _ a]
    rfl

theorem integrate_zero (hf : ∀ x ∈ Ico d T ×ˢ closure S, ContDiffAt ℝ ∞ f x)
    (hb : Bd p (lifted (dt f))) : Sm p (lifted f) ∧ Bd p (lifted f) := by
  have hc : ContinuousOn (fun y ↦ f (d,y)) (closure S) := by
    intro y hy
    exact ((hf (d,y) ⟨⟨le_rfl,h.time⟩,hy⟩).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  obtain ⟨L,hl⟩ := h.comp.exists_bound_of_continuousOn hc
  obtain ⟨C,hc⟩ := hb
  refine ⟨fun z hz ↦ (hf _ ⟨⟨(h.mem hz).1.1.1.le,(h.mem hz).1.1.2⟩,
    subset_closure (h.mem hz).1.2⟩).comp z contDiffAt_fst,
    |C| * (T-d) + L, fun z hz ↦ ?_⟩
  have ht := (h.mem hz).1.1
  have hy := (h.mem hz).1.2
  have ha := osc (g := fun t ↦ f (t,z.1.2)) (q := fun t ↦ dt f (t,z.1.2))
    (C := |C|) ht.1 (fun a ha ↦ dtime_at (x := (a,z.1.2))
      (df (hf _ ⟨⟨ha.1,ha.2.trans_lt ht.2⟩,subset_closure hy⟩))) (fun a ha ↦ by
        obtain ⟨U,hU⟩ := h.on_exists (x := (a,z.1.2)) ⟨⟨ha.1,ha.2.trans ht.2⟩,hy⟩
        exact (hc _ hU).trans (le_abs_self _))
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub ht.2.le (le_refl d)) (abs_nonneg C)
  have hn := hl z.1.2 (subset_closure hy)
  rw [Real.norm_eq_abs] at hn
  change |f z.1| ≤ _
  exact (sub_le_iff_le_add.mp
    ((abs_sub_abs_le_abs_sub (f z.1) (f (d,z.1.2))).trans (ha.trans hm))).trans
    (add_le_add le_rfl hn)

theorem integrate (hf : ∀ x ∈ Ico d T ×ˢ closure S, ContDiffAt ℝ ∞ f x)
    (hb : HB p n (lifted (dt f))) : HB p n (lifted f) := by
  induction n generalizing f with
  | zero => exact h.integrate_zero hf hb.base.2
  | succ n ih =>
    refine ⟨h.integrate_zero hf hb.base.2, fun v ↦ ?_⟩
    have hv : ∀ x ∈ Ioo d T ×ˢ S, ContDiffAt ℝ ∞ f x :=
      fun x hx ↦ hf x ⟨⟨hx.1.1.le,hx.1.2⟩,subset_closure hx.2⟩
    apply (ih (f := dir v f) (fun x hx ↦ (smoothD (hf x hx)).clm_apply contDiffAt_const)
      (h.mixed hv hb v)).congr ((h.integrate_zero hf hb.base.2).1.dh v)
    exact fun z hz ↦ (dir_eq hz v (hv _ (h.mem hz).1)).symm

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem connection (hi : In p n) (ho : Out p n) (u v w : E) :
    HB p n (fun z ↦ co w (p.D.C z.1 u v)) := by
  rw [h.fields]
  exact h.integrate (f := fun x ↦ co w ((fld B).C x u v)) (fun x hx ↦
    (co w).contDiff.contDiffAt.comp _ (((h.valid _ hx).c.clm_apply contDiffAt_const).clm_apply
      contDiffAt_const)) (h.dc hi ho u v w)

omit h in
theorem din (hz : z ∈ p.P) (u v w : E) :
    dh p w (fun y ↦ co v (y.2.inverse u)) z =
      co v (z.2.inverse (p.D.C z.1 w u)) := by
  have a := p.good hz
  have b := (df a.smoothInv).clm_apply (differentiableAt_const u)
  have he := diff_U a b (differentiableAt_const u)
    (by filter_upwards [continuousAt_snd.eventually (ev_inv a.inv)] with y hy
        exact hy.self_apply_inverse _) (Xv p w z)
  rw [fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.zero_apply] at he
  simp only [Xv,X,ContinuousLinearMap.neg_apply,ContinuousLinearMap.comp_apply,
    a.inv.self_apply_inverse] at he
  rw [dh,dco b]
  apply congrArg (co v)
  apply a.inv.injective
  rw [a.inv.self_apply_inverse]
  simpa only [Xv,X,a.inv.self_apply_inverse] using sub_eq_zero.mp (by
    rw [sub_eq_add_neg]; exact he : z.2 (fderiv ℝ (fun y : Z E ↦ y.2.inverse u) z
      ((0,w),-((p.D.C z.1 w).comp z.2))) - p.D.C z.1 w u = 0)

omit h in
theorem dout (hz : z ∈ p.P) (u v w : E) :
    dh p w (fun y ↦ co v (y.2 u)) z = -co v (p.D.C z.1 w (z.2 u)) := by
  rw [dh,dco (differentiableAt_snd.clm_apply (differentiableAt_const u)),
    dac differentiableAt_snd,fderiv_snd]
  change co v (-(p.D.C z.1 (z.2 (z.2.inverse w)) (z.2 u))) = _
  rw [(p.good hz).inv.self_apply_inverse,map_neg]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem frames (hs : Close B d S) (n : ℕ) : In p n ∧ Out p n := by
  induction n with
  | zero => exact h.frame_zero hs
  | succ n ih =>
    obtain ⟨hi,ho⟩ := ih
    have H := h.connection hi ho
    constructor
    · intro u v
      refine ⟨(hi u v).base, fun w ↦ ?_⟩
      refine (HB.sum fun i : Ix E ↦ (H w u (e i)).mul (hi (e i) v)).congr
        ((hi u v).base.1.dh w) fun z hz ↦ ?_
      rw [din hz]
      exact (expandMap ((co v).comp z.2.inverse).toLinearMap (p.D.C z.1 w u)).symm
    · intro u v
      refine ⟨(ho u v).base, fun w ↦ ?_⟩
      refine ((HB.const p n (-1)).mul (HB.sum fun i : Ix E ↦
        (ho u (e i)).mul (H w (e i) v))).congr ((ho u v).base.1.dh w) fun z hz ↦ ?_
      rw [dout hz,neg_one_mul]
      exact congrArg Neg.neg (expandMap ((co v).comp (p.D.C z.1 w)).toLinearMap (z.2 u)).symm

theorem metric (hs : Close B d S) (n : ℕ) (u v : E) :
    HB p n (lifted (dt fun x ↦ B x u v)) := h.db (h.frames hs n).1 u v


end Cylinder

end Terminal
end ShiEstimate
end

noncomputable section
namespace ShiEstimate
open Set Filter Topology Manifold
open scoped ContDiff Laplacian
open Bundle (ContMDiffRiemannianMetric RiemannianBundle)
open Patch Fields

namespace Terminal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {p : Patch E} {n : ℕ} {f g : Z E → ℝ} {z : Z E} {B : Family E} {S : Set E}
  {c d T : ℝ} {x : ℝ × E}

variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {G : ℝ → Met E M} {φ : E → M} {a b K : ℝ}

def Jets (G : ℝ → Met E M) (I : Set ℝ) :=
  ∀ φ : E → M, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ → ∀ m : ℕ,
    ContinuousOn (fun z : ℝ × E ↦ iteratedFDeriv ℝ m (PB (G z.1) φ) z.2) (I ×ˢ univ)

def Flow (G : ℝ → Met E M) (I : Set ℝ) :=
  Jets G I ∧ (∀ φ : E → M, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ →
    ContDiffOn ℝ ∞ (flowB G φ) (I ×ˢ univ)) ∧
  ∀ t ∈ I, ∀ φ, NChart (G t) φ →
    HasDerivWithinAt (fun s ↦ PB (G s) φ 0) ((3 : ℝ) • Δ (PB (G t) φ) 0) I t

structure Data (G : ℝ → Met E M) (T a b c d K : ℝ) : Prop where
  flow : Flow G (Ico 0 T)
  nonneg : 0 ≤ a
  ab : a < b
  bc : b < c
  cd : c < d
  dt : d < T
  k : 0 ≤ K
  bound : ∀ t ∈ Ioo a T, Bound (G t) 2 K

namespace Data
variable (h : Data G T a b c d K)
include h

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem closed {u : ℝ} (hu : u < T) : Ricci G b u := by
  have hs : Icc b u ⊆ Ico 0 T :=
    fun _ hx ↦ ⟨(h.nonneg.trans h.ab.le).trans hx.1,hx.2.trans_lt hu⟩
  intro t ht ψ hn
  exact ⟨(h.flow.2.1 ψ hn.1).mono (prod_mono hs (Subset.refl _)),
    ⟨(h.flow.2.2 t (hs ht) ψ hn).isLittleOTVS.mono
      (Filter.prod_mono (nhdsWithin_mono t hs) le_rfl)⟩⟩

theorem valid (hx : x.1 ∈ Ico d T) (hy : Reg φ x.2) : Valid (flowB G φ) x := by
  obtain ⟨u,hu,hu'⟩ := exists_between hx.2
  exact (h.closed hu').valid (x := x) ⟨⟨(h.bc.trans h.cd).trans_le hx.1,hu⟩,hy⟩

theorem cylinder (ho : IsOpen S) (hc : IsCompact (closure S)) (hs : ∀ y ∈ closure S, Reg φ y) :
    ∃ p : Patch E, p.P = frameSet (flowB G φ) (Ioo d T ×ˢ S) ∧
      p.D = fld (flowB G φ) ∧ p.a = c := by
  let F := flowB G φ
  let Ω := Ioo d T ×ˢ S
  have op : IsOpen Ω := isOpen_Ioo.prod ho
  have v (x : ℝ × E) (hx : x ∈ Ω) : Valid F x :=
    h.valid ⟨hx.1.1.le,hx.1.2⟩ (hs _ (subset_closure hx.2))
  have near (z : Z E) (hz : z ∈ frameSet F Ω) : ∀ᶠ w in 𝓝 z, Valid F w.1 :=
    (continuousAt_fst (p := z)).eventually ((op.eventually_mem hz.1).mono v)
  have matchAt (z : Z E) (hz : z ∈ frameSet F Ω) :
      ∃ q : Patch E, z ∈ q.P ∧ q.D = fld F := by
    obtain ⟨u,hu,hu'⟩ := exists_between hz.1.1.2
    exact ⟨(h.closed hu').patch φ c,
      ⟨⟨⟨(h.bc.trans h.cd).trans hz.1.1.1,hu⟩,hs _ (subset_closure hz.1.2)⟩,hz.2⟩,rfl⟩
  refine ⟨⟨fld F,c,frameSet F Ω,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl,rfl⟩
  · intro z hz
    filter_upwards [near z hz,continuousAt_snd.eventually (ev_inv hz.2.inv)] with w hw hi
    exact hw.good hi
  · exact fun z hz u ↦ tang_gram (op.mem_nhds hz.1) (near z hz) hz.2 ((v _ hz.1).dgx u)
  · exact fun z hz ↦ tang_gram (op.mem_nhds hz.1) (near z hz) hz.2 (v _ hz.1).dgt
  · exact fun z hz A ha ↦ tang_gram (op.mem_nhds hz.1) (near z hz) hz.2
      (((v _ hz.1).dgv hz.2 A).mpr ha)
  · intro z hz
    obtain ⟨q,hq,he⟩ := matchAt z hz
    rw [← he]
    exact q.pair _ hq
  · intro z hz
    obtain ⟨q,hq,he⟩ := matchAt z hz
    rw [← he]
    exact q.trace _ hq
  · intro z hz
    exact fun i ↦ skewP (near z hz) hz.2 i

end Data

theorem shi_of_point {A₀ K c d : ℝ} (ha : 0 ≤ A₀) (hc : c < d)
    (ht : ∀ z ∈ p.P, d < z.1.1) (hp : p.a = c)
    (h : ∀ z, ∀ hz : z ∈ p.P,
      (frame E).point A₀ (Ricci.weight E) K (p.ev z hz)) : Shi p := by
  intro m f hf
  have hb : (frame E).bounded A₀ (Ricci.weight E) m :=
    (frame E).potential_all ha (by unfold Ricci.weight; positivity) m |>.bounded _
  obtain ⟨L,hL,he⟩ := (frame E).w_control (v := fun k _ ↦ k^2) m hb hf
  refine ⟨Real.sqrt (L * K^2 / (d-c)^m),fun z hz ↦ ?_⟩
  have ht' : d-c ≤ p.ev z hz (frame E).τ := by
    change d-c ≤ z.1.1 - p.a
    rw [hp]
    exact sub_le_sub (ht z hz).le le_rfl
  rw [rep_eq f hz,← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr hc) m),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hc.le) ht' m)
    (sq_nonneg _)).trans (he K _ (h z hz))

namespace Data
variable [CompactSpace M] (h : Data G T a b c d K)
include h

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem estimates (hs : ∀ y ∈ closure S, Reg φ y)
    (hd : p.P = frameSet (flowB G φ) (Ioo d T ×ˢ S))
    (hf : p.D = fld (flowB G φ)) (hp : p.a = c) : Shi p := by
  have hm (z : Z E) (hz : z ∈ p.P) :
      z.1 ∈ Ioo d T ×ˢ S ∧ ON (flowB G φ z.1) z.2 := by
    rw [hd] at hz
    exact hz
  apply shi_of_point (K := K) (le_max_right (K*(T-b)) 0) h.cd
    (fun z hz ↦ (hm z hz).1.1.1) hp
  intro z hz
  have ht := (hm z hz).1.1
  obtain ⟨u,hu,hu'⟩ := exists_between ht.2
  let q := (h.closed hu').patch φ c
  have hq : z ∈ q.P := ⟨⟨⟨(h.bc.trans h.cd).trans ht.1,hu⟩,
    hs _ (subset_closure (hm z hz).1.2)⟩,(hm z hz).2⟩
  have he : p.ev z hz = q.ev z hq := by
    apply AlgHom.ext
    intro f
    apply (nice f).agree p q id z hz hq
    have ha : ∀ᶠ y : Z E in 𝓝 z, y.1.1 < u :=
      continuousAt_fst.fst.eventually (gt_mem_nhds hu)
    filter_upwards [ha] with y hy
    refine ⟨?_,by rw [hp]; rfl,fun hy' ↦ ⟨⟨⟨(h.bc.trans h.cd).trans (hm y hy').1.1.1,
      hy⟩,hs _ (subset_closure (hm y hy').1.2)⟩,(hm y hy').2⟩⟩
    rw [hf]
    exact ⟨contDiffAt_id,fun _ ↦ by simp; rfl,by simp; rfl,fun _ ↦ by simp⟩
  have hc := h.cd.trans ht.1
  have H : Icc c z.1.1 ⊆ Ioo b u :=
    fun t ht ↦ ⟨h.bc.trans_le ht.1,ht.2.trans_lt hu⟩
  have hb : ∀ t ∈ Icc b u, Bound (G t) 2 K :=
    fun t ht ↦ h.bound t ⟨h.ab.trans_le ht.1,ht.2.trans_lt hu'⟩
  rw [he]
  exact ⟨_, (h.closed hu').bounds H h.k
    (mul_le_mul_of_nonneg_left (sub_le_sub hu'.le (le_refl b)) h.k) hb,
    φ,z,hq,⟨⟨hc.le,le_rfl⟩,mem_univ _⟩,rfl⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem around (hn : NChart (G d) φ) :
    ∃ (p : Patch E) (S : Set E), 0 ∈ S ∧ Close (flowB G φ) d S ∧
      Cylinder p (flowB G φ) d T S := by
  letI : NormedAddCommGroup (Bil E) := inferInstance
  letI : NormedSpace ℝ (Bil E) := inferInstance
  have he : PB (G d) φ 0 = unitBil E := hn.normal.val
  have ht : ∀ᶠ x in 𝓝 0, ‖PB (G d) φ x - unitBil E‖ < 1/2 := by
    have a : ContinuousAt (fun x ↦ ‖PB (G d) φ x - unitBil E‖) 0 :=
      ((smooth_pb (G d) hn.1).continuous.continuousAt.sub continuousAt_const).norm
    refine a.eventually (gt_mem_nhds ?_)
    dsimp
    rw [he,sub_self,norm_zero]
    norm_num
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ht.and hn.reg.ev)
  let S := Metric.ball (0 : E) r
  have hs : ∀ y ∈ closure S, Reg φ y := fun _ hy ↦ (hsub (Metric.closure_ball_subset_closedBall hy)).2
  have hc := (isCompact_closedBall (0 : E) r).closure_of_subset Metric.ball_subset_closedBall
  obtain ⟨p,hd,hf,hp⟩ := h.cylinder Metric.isOpen_ball hc hs
  exact ⟨p,S,Metric.mem_ball_self hr,fun _ hy ↦ (hsub (Metric.ball_subset_closedBall hy)).1,
    hd,hf,fun x hx ↦ h.valid hx.1 (hs _ hx.2),Metric.isOpen_ball,hc,h.dt,h.estimates hs hd hf hp⟩

end Data

end Terminal
end ShiEstimate
end

noncomputable section
namespace ShiEstimate
open Set Filter Topology Manifold
open scoped ContDiff Laplacian
open Bundle (ContMDiffRiemannianMetric RiemannianBundle)
open Patch Fields

namespace Terminal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {p : Patch E} {n : ℕ} {f g : Z E → ℝ} {z : Z E} {B : Family E} {S : Set E}
  {c d T : ℝ} {x : ℝ × E}

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : ℝ × E → F} {u : E} {V : Set E}

def Arrive (T : ℝ) (x : E) (f : ℝ × E → F) : Prop :=
  ∃ y : F, Tendsto f ((𝓝[<] T) ×ˢ 𝓝 x) (𝓝 y)

def Moving (d T : ℝ) (S : Set E) (f : ℝ × E → F) :=
  ∀ x ∈ Ioo d T ×ˢ S, ContDiffAt ℝ ∞ f x

def Reach (d T : ℝ) (S : Set E) : ℕ → (ℝ × E → F) → Prop
  | 0,f => ∀ x ∈ S, Arrive T x f
  | n+1,f => (∀ x ∈ S, Arrive T x f) ∧ ∀ v, Reach d T S n (dir v f)

theorem Reach.base (h : Reach d T S n f) : ∀ x ∈ S, Arrive T x f := by
  cases n with
  | zero => exact h
  | succ => exact h.1

theorem Reach.down (h : Reach d T S (n+1) f) : Reach d T S n f := by
  induction n generalizing f with
  | zero => exact h.1
  | succ _ ih => exact ⟨h.1,fun v ↦ ih (h.2 v)⟩

theorem Moving.dir (h : Moving d T S f) (v : E) : Moving d T S (Terminal.dir v f) :=
  fun x hx ↦ (smoothD (h x hx)).clm_apply contDiffAt_const

theorem near_T (ht : d < T) (ho : IsOpen S) (hu : u ∈ S) :
    Ioo d T ×ˢ S ∈ (𝓝[<] T) ×ˢ 𝓝 u := prod_mem_prod (Ioo_mem_nhdsLT ht) (ho.mem_nhds hu)

theorem mul_small (ht : d < T) (C ε : ℝ) (he : 0 < ε) :
    ∃ c ∈ Ioo d T, |C| * (T-c) < ε := by
  have h : ContinuousAt (fun c ↦ |C| * (T-c)) T :=
    continuousAt_const.mul (continuousAt_const.sub continuousAt_id)
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ht)).and
    ((h.eventually (gt_mem_nhds (by simpa using he :
      (fun c ↦ |C| * (T-c)) T < ε))).filter_mono nhdsWithin_le_nhds)).exists

theorem arrive_of_bound {f : ℝ × E → ℝ} (ht : d < T) (ho : IsOpen S)
    (hf : Moving d T S f) (h : ∃ C : ℝ, ∀ x ∈ Ioo d T ×ˢ S, |dt f x| ≤ C)
    (hu : u ∈ S) : Arrive T u f := by
  obtain ⟨C,hC⟩ := h
  have he (ε : ℝ) (he : 0 < ε) :
      ∃ V ∈ (𝓝[<] T) ×ˢ 𝓝 u, ∃ r : ℝ, ∀ z ∈ V, dist (f z) r < ε := by
    obtain ⟨c,hc,hc'⟩ := mul_small ht C _ (half_pos he)
    have a : ContinuousAt (fun y ↦ f (c,y)) u :=
      (hf (c,u) ⟨hc,hu⟩).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
    refine ⟨Ioo c T ×ˢ (S ∩ {y | dist (f (c,y)) (f (c,u)) < ε/2}),
      prod_mem_prod (Ioo_mem_nhdsLT hc.2) (inter_mem (ho.mem_nhds hu)
        (Metric.tendsto_nhds.mp a _ (half_pos he))),f (c,u),?_⟩
    rintro ⟨t,y⟩ ⟨ht,hy,hy'⟩
    have b := osc (g := fun s ↦ f (s,y)) (q := fun s ↦ dt f (s,y)) (C := |C|)
      ht.1 (fun s hs ↦ dtime_at (x := (s,y)) (df (hf _ ⟨⟨hc.1.trans_le hs.1,
        hs.2.trans_lt ht.2⟩,hy⟩)))
      (fun s hs ↦ (hC (s,y) ⟨⟨hc.1.trans hs.1,hs.2.trans ht.2⟩,hy⟩).trans (le_abs_self _))
    have g : dist (f (t,y)) (f (c,y)) < ε / 2 := by
      rw [Real.dist_eq]
      exact b.trans_lt ((mul_le_mul_of_nonneg_left (sub_le_sub ht.2.le (le_refl c))
        (abs_nonneg C)).trans_lt hc')
    exact (dist_triangle _ (f (c,y)) _).trans_lt ((add_lt_add g hy').trans_eq (add_halves ε))
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε ↦ ?_⟩
  obtain ⟨V,hV,r,hr⟩ := he _ (half_pos hε)
  refine ⟨f '' V, image_mem_map hV, ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (dist_triangle_right _ _ r).trans_lt
    ((add_lt_add (hr x hx) (hr y hy)).trans_eq (add_halves ε))

theorem Cylinder.reach (h : Cylinder p B d T S) {f : ℝ × E → ℝ}
    (hf : Moving d T S f) (hb : HB p n (lifted (dt f))) : Reach d T S n f := by
  have aux {f : ℝ × E → ℝ} (hf : Moving d T S f) (hb : Bd p (lifted (dt f))) :
      ∀ x ∈ S, Arrive T x f := by
    obtain ⟨C,hC⟩ := hb
    exact fun _ hx ↦ arrive_of_bound h.time h.op hf ⟨C,fun x hx ↦ by
      obtain ⟨U,hU⟩ := h.on_exists hx
      exact hC _ hU⟩ hx
  induction n generalizing f with
  | zero => exact aux hf hb.base.2
  | succ n ih =>
    exact ⟨aux hf hb.base.2,fun v ↦ ih (hf.dir v) (h.mixed hf hb v)⟩

theorem Reach.congr (ht : d < T) (ho : IsOpen S) (h : Reach d T S n f)
    (he : EqOn g f (Ioo d T ×ˢ S)) : Reach d T S n g := by
  have aux {f g : ℝ × E → F} (h : ∀ x ∈ S, Arrive T x f)
      (he : EqOn g f (Ioo d T ×ˢ S)) : ∀ x ∈ S, Arrive T x g := by
    intro x hx
    obtain ⟨a,ha⟩ := h x hx
    exact ⟨a,ha.congr' (he.symm.eventuallyEq_of_mem (near_T ht ho hx))⟩
  induction n generalizing f g with
  | zero => exact aux h he
  | succ n ih =>
    refine ⟨aux h.1 he,fun v ↦ ih (h.2 v) fun x hx ↦ ?_⟩
    unfold dir
    rw [(he.eventuallyEq_of_mem ((isOpen_Ioo.prod ho).mem_nhds hx)).fderiv_eq]

theorem arrive_op {f : ℝ × E → E →L[ℝ] F}
    (h : ∀ v, Arrive T u (fun z ↦ f z v)) : Arrive T u f := by
  choose g hg using h
  let L (i : Ix E) := ContinuousLinearMap.smulRightL ℝ E F (co (e i))
  refine ⟨∑ i : Ix E, L i (g (e i)),?_⟩
  have a := tendsto_finsetSum (f := fun i z ↦ L i (f z (e i))) Finset.univ
    (fun i _ ↦ ((L i).continuous.tendsto _).comp (hg (e i)))
  refine a.congr' (Eventually.of_forall fun z ↦ ?_)
  ext v
  rw [ContinuousLinearMap.sum_apply]
  exact (expandMap (f z).toLinearMap v).symm

theorem Reach.op {f : ℝ × E → E →L[ℝ] F} (ht : d < T) (ho : IsOpen S)
    (hf : Moving d T S f) (h : ∀ v, Reach d T S n (fun z ↦ f z v)) :
    Reach d T S n f := by
  induction n generalizing f with
  | zero => exact fun _ hx ↦ arrive_op fun v ↦ (h v).base _ hx
  | succ _ ih =>
    refine ⟨fun _ hx ↦ arrive_op fun v ↦ (h v).base _ hx,fun v ↦ ih (hf.dir v) ?_⟩
    intro w
    exact ((h w).2 v).congr ht ho fun x hx ↦ (dac (df (hf _ hx)) w (0,v)).symm

def slopeX (f : ℝ × E → F) (z : ℝ × E) := fderiv ℝ (fun x ↦ f (z.1,x)) z.2

theorem Moving.slope (h : Moving d T S f) : Moving d T S (slopeX f) := by
  intro z hz
  have a : ContDiffAt ℝ ∞ (Function.uncurry fun y : ℝ × E ↦ fun x ↦ f (y.1,x)) (z,z.2) :=
    (h z hz).comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact a.fderiv contDiffAt_snd (by simp)

theorem Reach.slope (ht : d < T) (ho : IsOpen S) (hf : Moving d T S f)
    (h : Reach d T S (n+1) f) : Reach d T S n (slopeX f) :=
  Reach.op ht ho hf.slope fun v ↦ (h.2 v).congr ht ho fun _ hx ↦ dslice (df (hf _ hx)) v

theorem Cylinder.b_reach (h : Cylinder p B d T S) (hs : Close B d S) (n : ℕ) :
    Reach d T S n B := by
  have hf : Moving d T S B :=
    fun _ hx ↦ (h.valid _ ⟨⟨hx.1.1.le,hx.1.2⟩,subset_closure hx.2⟩).smooth
  refine Reach.op h.time h.op hf fun u ↦ Reach.op h.time h.op
    (fun z hz ↦ (hf z hz).clm_apply contDiffAt_const) fun v ↦ ?_
  exact h.reach (fun z hz ↦ ((hf z hz).clm_apply contDiffAt_const).clm_apply
    contDiffAt_const) (h.metric hs n u v)


end Terminal
end ShiEstimate
end

noncomputable section
namespace ShiEstimate
open Set Filter Topology Manifold
open scoped ContDiff Laplacian
open Bundle (ContMDiffRiemannianMetric RiemannianBundle)
open Patch Fields

namespace Terminal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {p : Patch E} {n : ℕ} {f g : Z E → ℝ} {z : Z E} {B : Family E} {S : Set E}
  {c d T : ℝ} {x : ℝ × E}

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : ℝ × E → F} {u : E} {V : Set E}

theorem Reach.add (ht : d < T) (ho : IsOpen S) (hf : Moving d T S f) (hg : Moving d T S g)
    (a : Reach d T S n f) (b : Reach d T S n g) : Reach d T S n (fun z ↦ f z + g z) := by
  have aux {f g : ℝ × E → F} (a : ∀ x ∈ S, Arrive T x f) (b : ∀ x ∈ S, Arrive T x g)
      (x : E) (hx : x ∈ S) : Arrive T x (fun z ↦ f z + g z) := by
    obtain ⟨_,h⟩ := a x hx
    obtain ⟨_,k⟩ := b x hx
    exact ⟨_,h.add k⟩
  induction n generalizing f g with
  | zero => exact aux a b
  | succ n ih =>
    refine ⟨aux a.1 b.1,fun v ↦ (ih (hf.dir v) (hg.dir v) (a.2 v) (b.2 v)).congr ht ho ?_⟩
    intro x hx
    unfold dir
    rw [fderiv_fun_add (df (hf x hx)) (df (hg x hx))]
    rfl

theorem Reach.eval {f : ℝ × E → E →L[ℝ] F} {q : E → E} (ht : d < T) (ho : IsOpen S)
    (hf : Moving d T S f) (hq : ∀ y ∈ S, ContDiffAt ℝ ∞ q y) (a : Reach d T S n f) :
    Reach d T S n (fun z ↦ f z (q z.2)) := by
  have aux {f : ℝ × E → E →L[ℝ] F} {q : E → E} (hq : ∀ y ∈ S, ContDiffAt ℝ ∞ q y)
      (a : ∀ x ∈ S, Arrive T x f) (x : E) (hx : x ∈ S) :
      Arrive T x (fun z ↦ f z (q z.2)) := by
    obtain ⟨L,h⟩ := a x hx
    have h' : ContinuousAt (fun p : (E →L[ℝ] F) × E ↦ p.1 p.2) (L,q x) :=
      continuousAt_fst.clm_apply continuousAt_snd
    exact ⟨_,h'.tendsto.comp (h.prodMk_nhds ((hq x hx).continuousAt.tendsto.comp tendsto_snd))⟩
  induction n generalizing f q with
  | zero => exact aux hq a
  | succ n ih =>
    refine ⟨aux hq a.1,fun v ↦ ?_⟩
    let r (y : E) := fderiv ℝ q y v
    have hr (y) (hy : y ∈ S) : ContDiffAt ℝ ∞ r y :=
      (smoothD (hq y hy)).clm_apply contDiffAt_const
    have b := ih hf hr a.down
    have c := ih (hf.dir v) hq (a.2 v)
    refine (b.add ht ho (fun z hz ↦ (hf z hz).clm_apply ((hr _ hz.2).comp z contDiffAt_snd))
      (fun z hz ↦ (hf.dir v z hz).clm_apply ((hq _ hz.2).comp z contDiffAt_snd)) c).congr ht ho ?_
    intro z hz
    have d := df (hq _ hz.2)
    have e : DifferentiableAt ℝ (fun y : ℝ × E ↦ q y.2) z := d.comp z differentiableAt_snd
    unfold dir
    rw [da (df (hf _ hz)) e,dcomp d differentiableAt_snd,fderiv_snd]
    rfl

def sub (q : E → E) (z : ℝ × E) := (z.1,q z.2)

theorem Moving.sub {q : E → E} (hf : Moving d T S f) (hq : ∀ y ∈ V, ContDiffAt ℝ ∞ q y)
    (hm : MapsTo q V S) : Moving d T V (f ∘ Terminal.sub q) :=
  fun z hz ↦ (hf (Terminal.sub q z) ⟨hz.1,hm hz.2⟩).comp z (contDiffAt_fst.prodMk
    ((hq _ hz.2).comp z contDiffAt_snd))

theorem Reach.sub {q : E → E} (ht : d < T) (ho : IsOpen S) (hv : IsOpen V)
    (hf : Moving d T S f) (hq : ∀ y ∈ V, ContDiffAt ℝ ∞ q y)
    (hm : MapsTo q V S) (a : Reach d T S n f) :
    Reach d T V n (f ∘ Terminal.sub q) := by
  have aux {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F}
      (a : ∀ x ∈ S, Arrive T x f) (x : E) (hx : x ∈ V) :
      Arrive T x (f ∘ Terminal.sub q) := by
    obtain ⟨L,h⟩ := a _ (hm hx)
    exact ⟨L,h.comp (tendsto_fst.prodMk ((hq _ hx).continuousAt.tendsto.comp tendsto_snd))⟩
  induction n generalizing F with
  | zero => exact aux a
  | succ n ih =>
    refine ⟨aux a.1,fun v ↦ ?_⟩
    have hs := ih hf.slope (a.slope ht ho hf)
    have hq' (y) (hy : y ∈ V) : ContDiffAt ℝ ∞ (fun x ↦ fderiv ℝ q x v) y :=
      (smoothD (hq y hy)).clm_apply contDiffAt_const
    apply (hs.eval ht hv (hf.slope.sub hq hm) hq').congr ht hv
    intro z hz
    have h := df (hf (Terminal.sub q z) ⟨hz.1,hm hz.2⟩)
    have b : DifferentiableAt ℝ (Terminal.sub q) z :=
      differentiableAt_fst.prodMk ((df (hq _ hz.2)).comp z differentiableAt_snd)
    rw [dir, fderiv_comp _ h b,ContinuousLinearMap.comp_apply]
    dsimp only [Function.comp_apply]
    rw [slopeX,dslice h]
    have d := df (hq _ hz.2)
    unfold Terminal.sub
    rw [dprod differentiableAt_fst (show DifferentiableAt ℝ (fun y : ℝ × E ↦ q y.2) z from d.comp z differentiableAt_snd),
      dcomp d differentiableAt_snd,fderiv_snd,fderiv_fst]
    rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {H : ℝ → Met E M} {φ : E → M} {a b K : ℝ}


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem Data.local_reach [CompactSpace M] (h : Data H T a b c d K)
    (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ) (u : E) :
    ∃ V : Set E, IsOpen V ∧ u ∈ V ∧ Moving d T V (flowB H φ) ∧
      ∀ n, Reach d T V n (flowB H φ) := by
  obtain ⟨ψ,he,hn⟩ := exists_normal (H d) (φ u)
  obtain ⟨p,S,h0,hs,hc⟩ := h.around hn
  obtain ⟨χ,h1,h2⟩ := hn.reg.inv
  have hχ : χ (φ u) = 0 := he ▸ h1.self_of_nhds
  rw [he] at h2
  let q := χ ∘ φ
  have ht : Transition φ ψ q u :=
    ((hφ u).continuousAt.eventually h2).mono fun y hy ↦
      ⟨contMDiffAt_iff_contDiffAt.mp (hy.1.comp y (hφ y)), hy.2.symm⟩
  have hm : ∀ᶠ y in 𝓝 u, q y ∈ S :=
    ht.self_of_nhds.1.continuousAt.eventually (hc.op.eventually_mem
      (show q u ∈ S by rw [show q u = 0 from hχ]; exact h0))
  have hp := Transition.pull (G := H) ht hn.1
  obtain ⟨V,hV,hvo,hvu⟩ := mem_nhds_iff.mp (ht.and (hm.and hp))
  have hq : ∀ y ∈ V, ContDiffAt ℝ ∞ q y := fun y hy ↦ (hV hy).1.1
  have hmap : MapsTo q V S := fun _ hy ↦ (hV hy).2.1
  have hd (v : E) (y : E) (hy : y ∈ V) : ContDiffAt ℝ ∞ (fun x ↦ fderiv ℝ q x v) y :=
    (smoothD (hq y hy)).clm_apply contDiffAt_const
  have hf : Moving d T S (flowB H ψ) :=
    fun _ hx ↦ (hc.valid _ ⟨⟨hx.1.1.le,hx.1.2⟩,subset_closure hx.2⟩).smooth
  have hg : Moving d T V (flowB H φ) := by
    intro z hz
    exact (h.flow.2.1 φ hφ).contDiffAt (prod_mem_nhds
      (Ico_mem_nhds (((h.nonneg.trans_lt h.ab).trans h.bc).trans (h.cd.trans hz.1.1))
        hz.1.2) univ_mem)
  refine ⟨V,hvo,hvu,hg,fun n ↦ Reach.op h.dt hvo hg fun v ↦
    Reach.op h.dt hvo (fun z hz ↦ (hg z hz).clm_apply contDiffAt_const) fun w ↦ ?_⟩
  have ha := (hc.b_reach hs n).sub h.dt hc.op hvo hf hq hmap
  have hb := hf.sub hq hmap
  have hd' := (ha.eval h.dt hvo hb (hd v)).eval h.dt hvo
    (fun z hz ↦ (hb z hz).clm_apply ((hd v _ hz.2).comp z contDiffAt_snd)) (hd w)
  exact hd'.congr h.dt hvo fun z hz ↦ ((hV hz.2).2.2 z.1 v w).symm

end Terminal
end ShiEstimate
end

noncomputable section
namespace ShiEstimate
open Set Filter Topology Manifold
open scoped ContDiff Laplacian
open Bundle (ContMDiffRiemannianMetric RiemannianBundle)
open Patch Fields

namespace Terminal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {p : Patch E} {n : ℕ} {f g : Z E → ℝ} {z : Z E} {B : Family E} {S : Set E}
  {c d T : ℝ} {x : ℝ × E}

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : ℝ × E → F} {u : E} {V : Set E}

def To (T : ℝ) (S : Set E) (f : ℝ × E → F) (g : E → F) :=
  ∀ x ∈ S, Tendsto f ((𝓝[<] T) ×ˢ 𝓝 x) (𝓝 (g x))

variable {r : E → F}

theorem To.at_time (h : To T S f r) (hu : u ∈ S) :
    Tendsto (fun t ↦ f (t,u)) (𝓝[<] T) (𝓝 (r u)) :=
  (h u hu).comp (tendsto_id.prodMk tendsto_const_nhds)

theorem To.cont (ho : IsOpen S) (h : To T S f r) (hu : u ∈ S) : ContinuousAt r u := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨a,ha,b,hb,hc⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (h _ hu) (ε/2) (half_pos he))
  filter_upwards [hb,ho.mem_nhds hu] with y hy hy'
  apply lt_of_le_of_lt _ (half_lt_self he)
  exact le_of_tendsto ((h.at_time hy').dist tendsto_const_nhds)
    (ha.mono fun t ht ↦ (hc ht hy).le)

theorem To.uniform (ho : IsOpen S) (h : To T S f r) (hu : u ∈ S) :
    TendstoUniformlyOnFilter (fun t x ↦ f (t,x)) r (𝓝[<] T) (𝓝 u) := by
  rw [tendstoUniformlyOnFilter_iff_tendsto]
  exact (((h.cont ho hu).tendsto.comp tendsto_snd).prodMk_nhds (h _ hu)).mono_right
    (nhds_le_uniformity _)

theorem Reach.to (h : Reach d T S n f) :
    To T S f (fun x ↦ limUnder (𝓝[<] T) (fun t ↦ f (t,x))) := by
  intro x hx
  obtain ⟨a,ha⟩ := h.base _ hx
  have k : Tendsto (fun t ↦ f (t,x)) (𝓝[<] T) (𝓝 a) :=
    ha.comp (tendsto_id.prodMk tendsto_const_nhds)
  dsimp only
  rw [k.limUnder_eq]
  exact ha

theorem Reach.align (h : Reach d T S n f)
    (hr : ∀ x ∈ S, Tendsto (fun t ↦ f (t,x)) (𝓝[<] T) (𝓝 (r x))) : To T S f r := by
  intro x hx
  exact (hr x hx).limUnder_eq ▸ h.to x hx

theorem To.diff {q : E → E →L[ℝ] F} (ht : d < T) (ho : IsOpen S)
    (hf : Moving d T S f) (h : To T S f r) (h' : To T S (slopeX f) q)
    (hu : u ∈ S) : HasFDerivAt r (q u) u := by
  apply hasFDerivAt_of_tendstoUniformlyOnFilter (f := fun t x ↦ f (t,x))
    (h'.uniform ho hu) _ _
  · filter_upwards [near_T ht ho hu] with z hz
    have hd : DifferentiableAt ℝ (fun y ↦ f (z.1,y)) z.2 :=
      (df (hf _ hz)).comp z.2 ((differentiableAt_const z.1).prodMk differentiableAt_id)
    exact hd.hasFDerivAt
  · filter_upwards [ho.mem_nhds hu] with y hy
    exact h.at_time hy

theorem Reach.next (ht : d < T) (ho : IsOpen S) (hf : Moving d T S f)
    (h : Reach d T S (n+1) f) (a : To T S f r) :
    DifferentiableOn ℝ r S ∧ To T S (slopeX f) (fderiv ℝ r) := by
  have h' := (h.slope ht ho hf).to
  exact ⟨fun _ hx ↦ (a.diff ht ho hf h' hx).differentiableAt.differentiableWithinAt,
    fun x hx ↦ by rw [(a.diff ht ho hf h' hx).fderiv]; exact h' x hx⟩

theorem Reach.smooth (ht : d < T) (ho : IsOpen S) (hf : Moving d T S f)
    (h : Reach d T S n f) (a : To T S f r) : ContDiffOn ℝ n r S := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx ↦ (a.cont ho hx).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    have v := h.next ht ho hf a
    exact ⟨v.1,by simp,ih hf.slope (h.slope ht ho hf) v.2⟩

theorem Reach.jets (ht : d < T) (ho : IsOpen S) (hf : Moving d T S f)
    (h : Reach d T S n f) (a : To T S f r) :
    To T S (fun z ↦ iteratedFDeriv ℝ n (fun y ↦ f (z.1,y)) z.2)
      (iteratedFDeriv ℝ n r) := by
  induction n generalizing F with
  | zero =>
    intro x hx
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.tendsto _).comp (a x hx)
  | succ n ih =>
    have h' := ih hf.slope (h.slope ht ho hf) (h.next ht ho hf a).2
    intro x hx
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    exact ((continuousMultilinearCurryRightEquiv' ℝ n E F).symm.continuous.tendsto _).comp
      (h' x hx)

end Terminal
end ShiEstimate
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/mo-333343.lean#L159-L169 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/statements/mo-333343.lean
-- Credit: mo-333343, MO333343
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology
noncomputable section
namespace MO333343

lemma isVonNBounded_of_posDef {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ v : V, v ≠ 0 → 0 < B v v) :
    Bornology.IsVonNBounded ℝ {v : V | B v v < 1} := by
  rw [NormedSpace.isVonNBounded_iff, Metric.isBounded_iff_subset_closedBall 0]
  by_cases hsub : Subsingleton V
  · refine ⟨1, fun v _ => ?_⟩
    rw [Metric.mem_closedBall, Subsingleton.elim v 0, dist_self]
    exact zero_le_one
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    have hS_ne : (Metric.sphere (0 : V) 1).Nonempty :=
      ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩
    have hS_comp : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
    have hB_cont : Continuous (fun v : V => B v v) :=
      B.continuous₂.comp (continuous_id.prodMk continuous_id)
    obtain ⟨u, hu_mem, hu_min⟩ := hS_comp.exists_isMinOn hS_ne hB_cont.continuousOn
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, Metric.mem_sphere, dist_self] at hu_mem
      exact zero_ne_one hu_mem
    have hm_pos : 0 < B u u := hpos u hu_ne
    refine ⟨Real.sqrt (B u u)⁻¹, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hv0 : v = 0
    · rw [hv0, norm_zero]; exact Real.sqrt_nonneg _
    · have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hunit : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
        simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hvn_pos)]
      have hmin : B u u ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hu_min hunit
      have hscale : B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = ‖v‖⁻¹ ^ 2 * B v v := by
        simp [map_smul, smul_eq_mul]; ring
      rw [hscale] at hmin
      have hB_lt : B v v < 1 := hv
      have hsq : ‖v‖ ^ 2 ≤ (B u u)⁻¹ := by
        have h1 : B u u * ‖v‖ ^ 2 ≤ B v v := by
          have h2 := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖)
          have hcancel : ‖v‖⁻¹ ^ 2 * B v v * ‖v‖ ^ 2 = B v v := by
            field_simp [ne_of_gt hvn_pos]
          linarith
        have h2 : B u u * ‖v‖ ^ 2 ≤ 1 := le_trans h1 (le_of_lt hB_lt)
        have h3 : ‖v‖ ^ 2 ≤ 1 / B u u := (le_div_iff₀' hm_pos).mpr h2
        rwa [one_div] at h3
      calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
        _ ≤ Real.sqrt (B u u)⁻¹ := Real.sqrt_le_sqrt hsq

lemma tangent_bilin_triv_apply {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
    (x₀ x : N) (hx : x ∈ (chartAt HN x₀).source)
    (B : TangentSpace IN x →L[ℝ] TangentSpace IN x →L[ℝ] ℝ) (u v : EN) :
    (trivializationAt (EN →L[ℝ] EN →L[ℝ] ℝ)
      (fun y => TangentSpace IN y →L[ℝ] TangentSpace IN y →L[ℝ] ℝ) x₀ ⟨x, B⟩).2 u v =
      B ((trivializationAt EN (TangentSpace IN) x₀).symmL ℝ x u)
        ((trivializationAt EN (TangentSpace IN) x₀).symmL ℝ x v) := by
  have hx_hom : x ∈ (trivializationAt (EN →L[ℝ] ℝ)
      (fun y => TangentSpace IN y →L[ℝ] ℝ) x₀).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hx, mem_univ x⟩
  rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [(trivializationAt (EN →L[ℝ] ℝ) (fun y => TangentSpace IN y →L[ℝ] ℝ)
    x₀).continuousLinearMapAt_apply_of_mem (R := ℝ) hx_hom, hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [(trivializationAt ℝ (fun _ : N => ℝ) x₀).continuousLinearMapAt_apply_of_mem (R := ℝ) (mem_univ x)]
  rfl

lemma contMDiffAt_bilin_section {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
    (B : ∀ x : N, TangentSpace IN x →L[ℝ] TangentSpace IN x →L[ℝ] ℝ) (x₀ : N) :
    ContMDiffAt IN (IN.prod 𝓘(ℝ, EN →L[ℝ] EN →L[ℝ] ℝ)) ∞
      (fun x : N => TotalSpace.mk' (EN →L[ℝ] EN →L[ℝ] ℝ) x (B x)) x₀ ↔
    ContMDiffAt IN 𝓘(ℝ, EN →L[ℝ] EN →L[ℝ] ℝ) ∞
      (fun x : N => (trivializationAt (EN →L[ℝ] EN →L[ℝ] ℝ)
        (fun y => TangentSpace IN y →L[ℝ] TangentSpace IN y →L[ℝ] ℝ) x₀ ⟨x, B x⟩).2) x₀ :=
  contMDiffAt_section (IB := IN) (F := EN →L[ℝ] EN →L[ℝ] ℝ)
    (E := fun y => TangentSpace IN y →L[ℝ] TangentSpace IN y →L[ℝ] ℝ) x₀

end MO333343

end

noncomputable section
namespace ShiEstimate
open Set Filter Topology Manifold
open scoped ContDiff Laplacian
open Bundle (ContMDiffRiemannianMetric RiemannianBundle)
open Patch Fields

namespace Terminal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {p : Patch E} {n : ℕ} {f g : Z E → ℝ} {z : Z E} {B : Family E} {S : Set E}
  {c d T : ℝ} {x : ℝ × E}

variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {G : ℝ → Met E M} {φ : E → M} {a b K : ℝ}

open Bundle

def chartB (A : M → Bil E) (φ : E → M) (x : E) : Bil E :=
  (A (φ x)).bilinearComp (dm φ x) (dm φ x)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem smooth_section (A : M → Bil E)
    (hA : ∀ φ : E → M, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ → ContDiff ℝ ∞ (chartB A φ)) :
    ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ, Bil E)) ∞
      (fun x : M ↦ TotalSpace.mk' (Bil E) (E := fun y : M ↦
        TangentSpace 𝓘(ℝ,E) y →L[ℝ] TangentSpace 𝓘(ℝ,E) y →L[ℝ] ℝ) x (A x)) := by
  intro x
  apply (MO333343.contMDiffAt_bilin_section (IN := 𝓘(ℝ,E)) (fun y : M ↦ A y) x).mpr
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source _ _
  obtain ⟨ρ, hr, he, hm⟩ := squeeze_nbhd (c.open_target.mem_nhds (c.map_source hx))
  let φ := c.symm ∘ ρ
  have hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ := fun z ↦
    (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (hm z))).comp z
      (contMDiffAt_iff_contDiffAt.mpr hr.contDiffAt)
  have h₁ : φ =ᶠ[𝓝 (c x)] c.symm := he.mono fun _ hz ↦ congrArg c.symm hz
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c x :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx)
  apply ((contMDiffAt_iff_contDiffAt.mpr (hA φ hφ).contDiffAt).comp x hc).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hx, hc.continuousAt.eventually
    h₁.eventually_nhds] with y hy he'
  have hm' : φ (c y) = y := he'.self_of_nhds.trans (c.left_inv hy)
  have hd : (trivializationAt E (TangentSpace 𝓘(ℝ,E)) x).symmL ℝ y = dm φ (c y) := by
    rw [TangentBundle.symmL_trivializationAt hy,dm,
      (show φ =ᶠ[𝓝 (c y)] c.symm from he').mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E)),modelWithCornersSelf_coe,
      Set.range_id,mfderivWithin_univ]
    rfl
  ext u v
  refine (MO333343.tangent_bilin_triv_apply (IN := 𝓘(ℝ,E)) x y hy (A y) u v).trans ?_
  rw [hd]
  change A y (dm φ (c y) u) (dm φ (c y) v) = A (φ (c y)) (dm φ (c y) u) (dm φ (c y) v)
  rw [hm']


end Terminal
end ShiEstimate
end

noncomputable section
namespace ShiEstimate
open Set Filter Topology Manifold
open scoped ContDiff Laplacian
open Bundle (ContMDiffRiemannianMetric RiemannianBundle)
open Patch Fields

namespace Terminal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {p : Patch E} {n : ℕ} {f g : Z E → ℝ} {z : Z E} {B : Family E} {S : Set E}
  {c d T : ℝ} {x : ℝ × E}

namespace EndMetric
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {G : ℝ → Met E M} {φ : E → M} {a b K : ℝ}

local instance bilNA : NormedAddCommGroup (Bil E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := E →L[ℝ] ℝ)

local instance bilNS : NormedSpace ℝ (Bil E) := ContinuousLinearMap.toNormedSpace

local instance bxNA : NormedAddCommGroup (E →L[ℝ] Bil E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := Bil E)

local instance bxNS : NormedSpace ℝ (E →L[ℝ] Bil E) := ContinuousLinearMap.toNormedSpace

local instance connNA : NormedAddCommGroup (Conn E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := Lin E)

local instance connNS : NormedSpace ℝ (Conn E) := ContinuousLinearMap.toNormedSpace

local instance cxNA : NormedAddCommGroup (E →L[ℝ] Conn E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := Conn E)

local instance cxNS : NormedSpace ℝ (E →L[ℝ] Conn E) := ContinuousLinearMap.toNormedSpace

def form (g : Met E M) (y : M) : Bil E := g.inner y

def last (G : ℝ → Met E M) (T : ℝ) (y : M) : Bil E :=
  limUnder (𝓝[<] T) (fun t ↦ form (G t) y)

theorem at_vectors {F : ℝ → Bil E} {L : Bil E}
    (h : Tendsto F (𝓝[<] T) (𝓝 L)) (u v : E) :
    Tendsto (fun t ↦ F t u v) (𝓝[<] T) (𝓝 (L u v)) := by
  have hc : Continuous (fun A : Bil E ↦ A u v) :=
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  exact (hc.tendsto _).comp h

theorem at_pull {F : ℝ → Bil E} {L : Bil E}
    (h : Tendsto F (𝓝[<] T) (𝓝 L)) (U : Lin E) :
    Tendsto (fun t ↦ (F t).bilinearComp U U) (𝓝[<] T) (𝓝 (L.bilinearComp U U)) := by
  have hc : ContDiffAt ℝ ∞ (fun A : Bil E ↦ A.bilinearComp U U) L :=
    pull_smooth contDiffAt_id contDiffAt_const
  exact hc.continuousAt.tendsto.comp h

variable [CompactSpace M] (h : Data G T a b c d K)
include h

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem converge (y : M) : Tendsto (fun t ↦ form (G t) y) (𝓝[<] T)
    (𝓝 (last G T y)) := by
  obtain ⟨ψ,he,hn⟩ := exists_normal (G d) y
  obtain ⟨p,S,h0,hs,hc⟩ := h.around hn
  have ha := at_pull ((hc.b_reach hs 0).to.at_time h0) (dm ψ 0).inverse
  have heq : (fun t ↦ (flowB G ψ (t,0)).bilinearComp (dm ψ 0).inverse (dm ψ 0).inverse) =
      (fun t ↦ form (G t) y) := by
    funext t
    ext u v
    change form (G t) (ψ 0) (dm ψ 0 ((dm ψ 0).inverse u))
      (dm ψ 0 ((dm ψ 0).inverse v)) = _
    rw [he,hn.reg.invertible.self_apply_inverse,hn.reg.invertible.self_apply_inverse]
  rw [heq] at ha
  unfold last
  rw [ha.limUnder_eq]
  exact ha

theorem converge_pb (φ : E → M) (x : E) :
    Tendsto (fun t ↦ PB (G t) φ x) (𝓝[<] T) (𝓝 (chartB (last G T) φ x)) :=
  at_pull (converge h (φ x)) (dm φ x)

theorem symmetry (y : M) (u v : E) : last G T y u v = last G T y v u :=
  tendsto_nhds_unique_of_eventuallyEq (at_vectors (converge h y) u v)
    (at_vectors (converge h y) v u) (Eventually.of_forall fun t ↦ (G t).symm y u v)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem positive (y : M) (u : E) (hu : u ≠ 0) : 0 < last G T y u u := by
  obtain ⟨ψ,he,hn⟩ := exists_normal (G d) y
  obtain ⟨p,S,h0,hs,hc⟩ := h.around hn
  obtain ⟨C,hC,H⟩ := hc.equivalence hs
  let v := (dm ψ 0).inverse u
  have hv : dm ψ 0 v = u := hn.reg.invertible.self_apply_inverse u
  have hv' : v ≠ 0 := fun he ↦ hu (hv.symm.trans (by rw [he,map_zero]))
  have h1 : ‖v‖ ^ 2 ≤ C * chartB (last G T) ψ 0 v v := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_const_nhds.mul (at_vectors (converge_pb h ψ 0) v v))
    filter_upwards [Ioo_mem_nhdsLT h.dt] with t ht
    exact (H (t,0) ⟨ht,h0⟩ v).2
  change ‖v‖ ^ 2 ≤ C * last G T (ψ 0) (dm ψ 0 v) (dm ψ 0 v) at h1
  rw [he,hv] at h1
  exact pos_of_mul_pos_right ((sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv')).trans_le h1) hC.le

theorem smooth_last (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ) :
    ContDiff ℝ ∞ (chartB (last G T) φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨V,ho,hv,hf,hr⟩ := h.local_reach hφ x
  exact (contDiffOn_infty.mpr fun n ↦ (hr n).smooth h.dt ho hf
    ((hr n).align fun y _ ↦ converge_pb h φ y)).contDiffAt (ho.mem_nhds hv)

def metric (h : Data G T a b c d K) : Met E M where
  inner y := last (E := E) G T y
  symm := symmetry h
  pos := positive h
  isVonNBounded y := MO333343.isVonNBounded_of_posDef (V := E) (last G T y) (positive h y)
  contMDiff := smooth_section (last G T) (fun _ hφ ↦ smooth_last h hφ)

end EndMetric

end Terminal
end ShiEstimate
end

noncomputable section
namespace ShiEstimate
open Set Filter Topology Manifold
open scoped ContDiff Laplacian
open Bundle (ContMDiffRiemannianMetric RiemannianBundle)
open Patch Fields

namespace Terminal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {p : Patch E} {n : ℕ} {f g : Z E → ℝ} {z : Z E} {B : Family E} {S : Set E}
  {c d T : ℝ} {x : ℝ × E}

namespace EndMetric
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {G : ℝ → Met E M} {φ : E → M} {a b K : ℝ}

variable [CompactSpace M]
def extend (h : Data G T a b c d K) (t : ℝ) : Met E M :=
  if t < T then G t else metric h

theorem before (h : Data G T a b c d K) {t : ℝ} (ht : t < T) :
    extend h t = G t := if_pos ht

theorem after (h : Data G T a b c d K) {t : ℝ} (ht : T ≤ t) :
    extend h t = metric h := if_neg ht.not_gt

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem jets (h : Data G T a b c d K) : Jets (extend h) (Icc 0 T) := by
  intro φ hφ m
  let f (y : ℝ × E) := iteratedFDeriv ℝ m (PB (extend h y.1) φ) y.2
  have hl : ContinuousOn f (Ico 0 T ×ˢ univ) := by
    apply (h.flow.1 φ hφ m).congr
    intro z hz
    unfold f
    rw [before h hz.1.2]
  rintro ⟨t,y⟩ ⟨ht,-⟩
  rcases ht.2.eq_or_lt with ht | ht'
  · change t = T at ht
    subst t
    obtain ⟨V,ho,hv,hf,hr⟩ := h.local_reach hφ y
    have a : To T V (flowB G φ) (PB (metric h) φ) :=
      (hr 0).align fun x _ ↦ converge_pb h φ x
    have ha := (hr m).jets h.dt ho hf a
    have he : f (T,y) = iteratedFDeriv ℝ m (PB (metric h) φ) y := by
      simp only [f,after h le_rfl]
    have h1 : ContinuousWithinAt f (Iio T ×ˢ univ) (T,y) := by
      unfold ContinuousWithinAt
      rw [nhdsWithin_prod_eq,nhdsWithin_univ,he]
      apply (ha _ hv).congr'
      filter_upwards [near_T h.dt ho hv] with z hz
      unfold f
      rw [before h hz.1.2]
      rfl
    have h2 : ContinuousWithinAt f (Ici T ×ˢ univ) (T,y) := by
      have hs : ContinuousAt (iteratedFDeriv ℝ m (PB (metric h) φ)) y :=
        ((smooth_pb (metric h) hφ).continuous_iteratedFDeriv (m := m)
          (WithTop.coe_le_coe.mpr le_top)).continuousAt
      unfold ContinuousWithinAt
      rw [nhdsWithin_prod_eq,nhdsWithin_univ,he]
      apply (hs.tendsto.comp tendsto_snd).congr'
      filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ici T))
        (univ_mem (α := E))] with z hz
      unfold f
      rw [after h hz.1]
      rfl
    apply (h1.union h2).mono
    intro z hz
    rcases lt_or_ge z.1 T with ht | ht
    · exact Or.inl ⟨ht,mem_univ _⟩
    · exact Or.inr ⟨ht,mem_univ _⟩
  · apply (hl (t,y) ⟨⟨ht.1,ht'⟩,mem_univ _⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (prod_mem_nhds (Iio_mem_nhds ht') (univ_mem (α := E)))] with z hz hz'
    exact ⟨⟨hz.1.1,hz'.1⟩,mem_univ _⟩


end EndMetric

end Terminal
end ShiEstimate
end

open ShiEstimate ShiEstimate.Terminal Set

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_mo_483679_R1_H1_R1_H1_R1.H2 := by
  intro E _ _ _ M _ _ _ _ _ _ X P N R J F G T a K ha haT hf hk
  obtain ⟨b,hab,hbT⟩ := exists_between haT
  obtain ⟨c,hbc,hcT⟩ := exists_between hbT
  obtain ⟨d,hcd,hdT⟩ := exists_between hcT
  have h : Terminal.Data G T a b c d (max K 0) :=
    ⟨hf,ha,hab,hbc,hcd,hdT,le_max_right _ _,
      fun t ht φ hn ↦ (hk t ht φ hn).trans (le_max_left _ _)⟩
  exact ⟨EndMetric.extend h,fun _ ht ↦ EndMetric.before h ht.2,EndMetric.jets h⟩
