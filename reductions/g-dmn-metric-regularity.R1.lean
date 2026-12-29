import OMAStatements.S_g_dmn_metric_regularity
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_g_dmn_metric_regularity

namespace OMA.R_g_dmn_metric_regularity_R1

private theorem finiteHeight {n : ℕ} {f : Space n → WithTop ℝ} {p v : Space n}
    (h : Subgrad f p v) : ∃ b : ℝ, f p = ↑b := by
  rcases h with ⟨b, hb, _⟩
  exact ⟨b, hb⟩

private theorem unique_of_height {n : ℕ} {f : Space n → WithTop ℝ}
    {x : Space n} {a : ℝ} (hp : ProxRegular f x a)
    (hc : SubdiffContinuous f x a) (hm : MetricRegular (Subgrad f) x)
    (hh : ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∀ (p q v : Space n) (b c : ℝ),
      dist p x < ρ → dist q x < ρ → ‖v‖ < δ →
      f p = ↑b → f q = ↑c → Subgrad f p v → Subgrad f q v →
      b - inner ℝ v p = c - inner ℝ v q) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∀ (p q v : Space n),
      dist p x < ρ → dist q x < ρ → ‖v‖ < δ →
      Subgrad f p v → Subgrad f q v → p = q := by
  rcases hp with ⟨ε, r, hε, hr, support⟩
  rcases hc ε hε with ⟨σ, hσ, continuity⟩
  rcases hm with ⟨μ, k, hμ, hk, regular⟩
  rcases hh with ⟨ρ, δ, hρ, hδ, height⟩
  let R := min (min ε σ) (min μ (min ρ δ))
  have hR : 0 < R := by dsimp [R]; positivity
  have re : R ≤ ε := by dsimp [R]; exact (min_le_left _ _).trans (min_le_left _ _)
  have rs : R ≤ σ := by dsimp [R]; exact (min_le_left _ _).trans (min_le_right _ _)
  have rm : R ≤ μ := by dsimp [R]; exact (min_le_right _ _).trans (min_le_left _ _)
  have rr : R ≤ ρ := by
    dsimp [R]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have rd : R ≤ δ := by
    dsimp [R]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨R / 2, R / 2, by positivity, by positivity, ?_⟩
  intro p q v hpx hqx hv hpv hqv
  by_contra hne
  let d := p - q
  let D := ‖d‖
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let M := 4 * r * k ^ 2 + 2 * k
  have hM : 0 < M := by dsimp [M]; positivity
  let s := min (R / (8 * (k + 1) * D)) (1 / (M + 1))
  have hs : 0 < s := by dsimp [s]; positivity
  have hsM : s * (M + 1) ≤ 1 := by
    exact (le_div_iff₀ (by positivity : 0 < M + 1)).mp (min_le_right _ _)
  let z := s • d
  let w := v + z
  let E := ‖z‖
  have hE : E = s * D := by
    dsimp [E, z, D]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have he : 0 < E := by rw [hE]; positivity
  have hsmall : 8 * (k + 1) * E ≤ R := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * (k + 1) * D)).mp
      (show s ≤ R / (8 * (k + 1) * D) from min_le_left _ _)
    rw [hE]
    linarith only [h, show 8 * (k + 1) * (s * D) =
        s * (8 * (k + 1) * D) by ring]
  have hsum : 0 < k * E := mul_pos hk he
  have heR : E < R / 2 := by linarith
  have hkR : k * (2 * E) < R / 2 := by linarith
  have hw : ‖w‖ < R := (norm_add_le v z).trans_lt (by change ‖v‖ + E < R; linarith)
  have hwv : dist w v = E := by simp [w, E, dist_eq_norm]
  obtain ⟨p', hp'w, hpp'⟩ := regular p w (by linarith) (hw.trans_le rm)
    (2 * E) ⟨v, hpv, by rw [hwv]; linarith⟩
  obtain ⟨q', hq'w, hqq'⟩ := regular q w (by linarith) (hw.trans_le rm)
    (2 * E) ⟨v, hqv, by rw [hwv]; linarith⟩
  have hp' : dist p' x < R :=
    (dist_triangle_left p' x p).trans_lt (by linarith)
  have hq' : dist q' x < R :=
    (dist_triangle_left q' x q).trans_lt (by linarith)
  obtain ⟨b, hb⟩ := finiteHeight hpv
  obtain ⟨c, hcq⟩ := finiteHeight hqv
  obtain ⟨b', hb'⟩ := finiteHeight hp'w
  obtain ⟨c', hc'⟩ := finiteHeight hq'w
  have hval := height p q v b c (by linarith) (by linarith) (by linarith) hb hcq hpv hqv
  have hval' := height p' q' w b' c' (hp'.trans_le rr) (hq'.trans_le rr)
    (hw.trans_le rd) hb' hc' hp'w hq'w
  have hpUpper := support p' w p b' (hp'.le.trans re) (by linarith) (hw.le.trans re)
    hb' (continuity p' w b' hp'w (hp'.trans_le rs) (hw.trans_le rs) hb').le hp'w
  have hqLower := support q v q' c (by linarith) (hq'.le.trans re) (by linarith)
    hcq (continuity q v c hqv (by linarith) (by linarith) hcq).le hqv
  rw [hb, WithTop.coe_le_coe] at hpUpper
  rw [hc', WithTop.coe_le_coe] at hqLower
  rw [dist_comm q' q] at hqLower
  simp only [inner_sub_right] at hpUpper hqLower
  have hlinear : inner ℝ z d =
      (inner ℝ w p - inner ℝ v p) - (inner ℝ w q - inner ℝ v q) := by
    simp only [d, w, inner_sub_right, inner_add_left]
    ring
  have hchange : inner ℝ z (q' - q) =
      (inner ℝ w q' - inner ℝ v q') - (inner ℝ w q - inner ℝ v q) := by
    simp only [w, inner_sub_right, inner_add_left]
    ring
  -- Compare the common tilted heights before and after lifting both points.
  -- Quadratic support bounds the change beyond the linear tilt by a second-order term.
  have hgap : inner ℝ z d ≤
      r / 2 * dist p p' ^ 2 + r / 2 * dist q q' ^ 2 + inner ℝ z (q' - q) := by
    linarith
  have hnorm : ‖q' - q‖ = dist q q' := by rw [dist_comm, dist_eq_norm]
  have hcross : inner ℝ z (q' - q) ≤ E * (k * (2 * E)) := by
    calc
      _ ≤ ‖z‖ * ‖q' - q‖ := real_inner_le_norm _ _
      _ ≤ _ := by rw [hnorm]; exact mul_le_mul_of_nonneg_left hqq'.le he.le
  have hpSq : dist p p' ^ 2 ≤ (k * (2 * E)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hpp'.le 2
  have hqSq : dist q q' ^ 2 ≤ (k * (2 * E)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hqq'.le 2
  have hbound : inner ℝ z d ≤ M * E ^ 2 := by
    calc
      _ ≤ _ := hgap
      _ ≤ r / 2 * (k * (2 * E)) ^ 2 + r / 2 * (k * (2 * E)) ^ 2 +
          E * (k * (2 * E)) := by gcongr
      _ = _ := by dsimp [M]; ring
  change inner ℝ (s • d) d ≤ M * E ^ 2 at hbound
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hE] at hbound
  change s * D ^ 2 ≤ M * (s * D) ^ 2 at hbound
  -- A nonzero separation gives a first-order term too large for this bound.
  have hcancel : s * D ^ 2 ≤ (M * s) * (s * D ^ 2) := by
    convert hbound using 1
    ring
  have hone : 1 ≤ M * s :=
    le_of_mul_le_mul_right (by simpa only [one_mul] using hcancel) (by positivity)
  nlinarith

def H1 : Prop :=
  ∀ (n : ℕ) (F : Space n → Space n → Prop) (x : Space n),
    F x 0 → MetricRegular F x →
    (∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∀ (p q v : Space n),
      dist p x < ρ → dist q x < ρ → ‖v‖ < δ → F p v → F q v → p = q) →
    InverseLocalization F x

-- Only one real tilted height is needed in each nearby fiber.
-- This scalar condition allows many points at the same height and has no Lipschitz bound.
def H2 : Prop :=
  ∀ (n : ℕ) (f : Space n → WithTop ℝ) (x : Space n) (a : ℝ),
    LowerSemicontinuous f → f x = ↑a → IsLocalMin f x → Subgrad f x 0 →
    ProxRegular f x a → SubdiffContinuous f x a → MetricRegular (Subgrad f) x →
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∀ (p q v : Space n) (b c : ℝ),
      dist p x < ρ → dist q x < ρ → ‖v‖ < δ →
      f p = ↑b → f q = ↑c → Subgrad f p v → Subgrad f q v →
      b - inner ℝ v p = c - inner ℝ v q

theorem main : H1 → H2 → type_of% @OMA.S_g_dmn_metric_regularity.main := by
  intro localization heights n f x a hf ha hx hzero hp hc hm
  exact localization n (Subgrad f) x hzero hm
    (unique_of_height hp hc hm (heights n f x a hf ha hx hzero hp hc hm))

end OMA.R_g_dmn_metric_regularity_R1
