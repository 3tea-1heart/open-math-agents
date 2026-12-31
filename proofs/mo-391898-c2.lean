import OMAStatements.S_mo_391898_c2
import Mathlib

namespace MK391
open OMA.S_mo_391898_c2

/-- Dot product. -/
def dot (p q : Pt) : ℝ := p.1 * q.1 + p.2 * q.2

theorem nsq_nonneg (p : Pt) : 0 ≤ nsq p := by unfold nsq; positivity

theorem nsq_pos {p : Pt} (h : p ≠ 0) : 0 < nsq p := by
  obtain ⟨x, y⟩ := p
  unfold nsq
  by_contra hc
  push Not at hc
  have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  apply h
  simp only [pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hx hy
  simp [hx, hy]

theorem indep {b c : Pt} (hd : det2 b c ≠ 0) {u v : ℝ} (h : u • b + v • c = 0) :
    u = 0 ∧ v = 0 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at h1 h2
  have hu : u * det2 b c = 0 := by unfold det2; linear_combination c.2 * h1 - c.1 * h2
  have hv : v * det2 b c = 0 := by unfold det2; linear_combination b.1 * h2 - b.2 * h1
  exact ⟨(mul_eq_zero.mp hu).resolve_right hd, (mul_eq_zero.mp hv).resolve_right hd⟩

theorem ne_zero_left {b c : Pt} (hd : det2 b c ≠ 0) : b ≠ 0 := by
  rintro rfl; apply hd; simp [det2]

theorem ne_zero_right {b c : Pt} (hd : det2 b c ≠ 0) : c ≠ 0 := by
  rintro rfl; apply hd; simp [det2]

theorem center_spec {b c : Pt} (hd : det2 b c ≠ 0) :
    2 * dot (center b c) b = nsq b ∧ 2 * dot (center b c) c = nsq c := by
  have h2 : 2 * det2 b c ≠ 0 := mul_ne_zero two_ne_zero hd
  constructor <;>
  · simp only [dot, center, nsq]
    field_simp
    unfold det2
    ring

/-- `F - E = λ (D - E)` gives collinearity and the length ratio `|λ|`. -/
theorem lam {D E F : Pt} {l : ℝ} (h : F - E = l • (D - E)) :
    det2 (E - D) (F - D) = 0 ∧ len E F = |l| * len E D := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  have hF1 : F.1 = E.1 + l * (D.1 - E.1) := by linarith
  have hF2 : F.2 = E.2 + l * (D.2 - E.2) := by linarith
  constructor
  · simp only [det2, Prod.fst_sub, Prod.snd_sub, hF1, hF2]; ring
  · have e : nsq (E - F) = l ^ 2 * nsq (E - D) := by
      simp only [nsq, Prod.fst_sub, Prod.snd_sub, hF1, hF2]; ring
    unfold len
    rw [e, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq_eq_abs]

/-- `det2 u v = 0` with `u ≠ 0` makes `v` a multiple of `u`. -/
theorem par {u v : Pt} (hu : u ≠ 0) (h : det2 u v = 0) : ∃ m : ℝ, v = m • u := by
  unfold det2 at h
  by_cases h1 : u.1 = 0
  · have h2 : u.2 ≠ 0 := by
      intro h2; apply hu; exact Prod.ext h1 h2
    refine ⟨v.2 / u.2, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul, h1, mul_zero]
      rw [h1] at h
      have : u.2 * v.1 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left h2
    · simp only [Prod.smul_snd, smul_eq_mul]; field_simp
  · refine ⟨v.1 / u.1, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]; field_simp
    · simp only [Prod.smul_snd, smul_eq_mul]; field_simp; linarith

/-- Numerical bounds for the chord in direction `b - e c`. -/
theorem chord {b c : Pt} (hd : det2 b c ≠ 0) {n e : ℝ} (hn : 1 < n)
    (he : e * (n * (nsq b + nsq c)) = nsq b) :
    0 < e ∧ e * n < 1 ∧ 0 < nsq (b - e • c) ∧ 0 < nsq b - e * nsq c ∧
      0 < (nsq b - e * nsq c) / nsq (b - e • c) ∧
      (nsq b - e * nsq c) / nsq (b - e • c) * (n - 1) ≤ n := by
  have hB := nsq_pos (ne_zero_left hd)
  have hC := nsq_pos (ne_zero_right hd)
  have he0 : 0 < e := by
    by_contra hc; push Not at hc
    have : e * (n * (nsq b + nsq c)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
    linarith
  have hen : e * n < 1 := by
    have : e * n * (nsq b + nsq c) < 1 * (nsq b + nsq c) := by nlinarith
    exact lt_of_mul_lt_mul_right this (by positivity)
  have hbc : 2 * dot b c ≤ nsq b + nsq c := by
    have := nsq_nonneg (b - c)
    simp only [nsq, dot, Prod.fst_sub, Prod.snd_sub] at this ⊢
    nlinarith
  have hQexp : nsq (b - e • c) = nsq b - 2 * e * dot b c + e ^ 2 * nsq c := by
    simp only [nsq, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hQ : nsq b * (n - 1) ≤ nsq (b - e • c) * n := by
    rw [hQexp]
    have h1 : 0 ≤ n * e * (nsq b + nsq c - 2 * dot b c) := by
      apply mul_nonneg (by positivity); linarith
    have h2 : 0 ≤ n * e ^ 2 * nsq c := by positivity
    nlinarith
  have hQpos : 0 < nsq (b - e • c) := by
    have : 0 < nsq b * (n - 1) := mul_pos hB (by linarith)
    have : 0 < nsq (b - e • c) * n := by linarith
    exact pos_of_mul_pos_left this (by linarith)
  have hnum : 0 < nsq b - e * nsq c := by
    have : e * nsq c * n < nsq b := by nlinarith
    nlinarith
  have hr := div_pos hnum hQpos
  refine ⟨he0, hen, hQpos, hnum, hr, ?_⟩
  set r := (nsq b - e * nsq c) / nsq (b - e • c) with hrdef
  have hrQ : r * nsq (b - e • c) = nsq b - e * nsq c := div_mul_cancel₀ _ hQpos.ne'
  have h3 : r * (nsq b * (n - 1)) ≤ r * (nsq (b - e • c) * n) :=
    mul_le_mul_of_nonneg_left hQ hr.le
  have h4 : r * (nsq (b - e • c) * n) ≤ nsq b * n := by
    have : r * (nsq (b - e • c) * n) = (nsq b - e * nsq c) * n := by rw [← hrQ]; ring
    rw [this]
    have : 0 ≤ e * nsq c := by positivity
    nlinarith
  have h5 : nsq b * (r * (n - 1)) ≤ nsq b * n := by nlinarith
  exact le_of_mul_le_mul_left h5 hB

/-- Second intersection of the line through `A` with direction `h` and the circle. -/
theorem circ_pt (A : Pt) {z h : Pt} {r : ℝ} (hr : r * nsq h = 2 * dot z h) :
    nsq (A + r • h - (A + z)) = nsq (A - (A + z)) := by
  simp only [nsq, dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at hr ⊢
  linear_combination r * hr

theorem circ_vertex (A b z : Pt) (h : 2 * dot z b = nsq b) :
    nsq (A - (A + z)) = nsq (A + b - (A + z)) := by
  simp only [nsq, dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at h ⊢
  linear_combination h

theorem oncirc (A B C D : Pt) (hd : det2 (B - A) (C - A) ≠ 0) {h : Pt} {r : ℝ}
    (hD : D = A + r • h) (hr : r * nsq h = 2 * dot (center (B - A) (C - A)) h) :
    OnCircum A B C D := by
  obtain ⟨hb, hc⟩ := center_spec hd
  refine ⟨A + center (B - A) (C - A), ?_, ?_, ?_⟩
  · have := circ_vertex A (B - A) _ hb
    rwa [add_sub_cancel] at this
  · have := circ_vertex A (C - A) _ hc
    rwa [add_sub_cancel] at this
  · rw [hD]; exact circ_pt A hr

theorem dot_sub_smul (z b c : Pt) (e : ℝ) : dot z (b - e • c) = dot z b - e * dot z c := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem first (A B C : Pt) (k : ℝ) (hd : det2 (B - A) (C - A) ≠ 0) (hk : 0 < k) :
    IsSol A B C k (D1 A B C k) (E1 A B C k) (F1 A B C k) ∧
      InOpenSeg A B (E1 A B C k) ∧ InOpenSeg A C (F1 A B C k) ∧
      F1 A B C k - E1 A B C k = (-k) • (D1 A B C k - E1 A B C k) := by
  set b := B - A with hb
  set c := C - A with hc
  set e := e1 b c k with hedef
  set r := r1 b c k with hrdef
  set n : ℝ := 4 * (1 + k) with hn
  have hn1 : 1 < n := by rw [hn]; linarith
  have hB := nsq_pos (ne_zero_left hd)
  have hC := nsq_pos (ne_zero_right hd)
  have he : e * (n * (nsq b + nsq c)) = nsq b := by
    rw [hedef, e1, hn]; field_simp
  obtain ⟨he0, hen, hQ, hnum, hr0, hrn⟩ := chord hd hn1 he
  have hr : r = (nsq b - e * nsq c) / nsq (b - e • c) := rfl
  rw [← hr] at hr0 hrn
  have hk1 : (1 : ℝ) + k ≠ 0 := by positivity
  set s := k * r / (1 + k) with hs
  set t := k * r * e with ht
  have hD : D1 A B C k = A + r • (b - e • c) := rfl
  have hE : E1 A B C k = A + s • b := rfl
  have hF : F1 A B C k = A + t • c := rfl
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by
    rw [hs, div_lt_one (by positivity)]
    have : k * r * (n - 1) ≤ k * n := by nlinarith
    have hn' : n - 1 = 3 + 4 * k := by rw [hn]; ring
    nlinarith
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by
    have h1 : t * (n - 1) ≤ k * (e * n) := by
      have : k * e * (r * (n - 1)) ≤ k * e * n := mul_le_mul_of_nonneg_left hrn (by positivity)
      rw [ht]; nlinarith
    have h2 : k * (e * n) < k := by nlinarith
    have hn' : n - 1 = 3 + 4 * k := by rw [hn]; ring
    nlinarith
  have hDE : D1 A B C k - E1 A B C k = (r - s) • b + (-(r * e)) • c := by
    rw [hD, hE]; ext <;> simp <;> ring
  have hFE : F1 A B C k - E1 A B C k = (-k) • (D1 A B C k - E1 A B C k) := by
    rw [hDE, hF, hE]
    have : -k * (r - s) = -s := by rw [hs]; field_simp; ring
    ext
    · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linear_combination (-b.1) * this + c.1 * ht
    · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linear_combination (-b.2) * this + c.2 * ht
  have hDEne : D1 A B C k ≠ E1 A B C k := by
    intro h0
    have h0' : (r - s) • b + (-(r * e)) • c = 0 := by rw [← hDE, h0, sub_self]
    have := (indep hd h0').2
    have : r * e = 0 := by linarith
    exact (mul_pos hr0 he0).ne' this
  have hdiff : D1 A B C k - E1 A B C k ≠ 0 := sub_ne_zero.mpr hDEne
  have hEF : E1 A B C k ≠ F1 A B C k := by
    intro h0
    have : F1 A B C k - E1 A B C k = 0 := by rw [h0, sub_self]
    rw [hFE] at this
    rcases smul_eq_zero.mp this with h1 | h1
    · linarith
    · exact hdiff h1
  have hDF : D1 A B C k ≠ F1 A B C k := by
    intro h0
    have : (1 + k) • (D1 A B C k - E1 A B C k) = 0 := by
      have e2 : D1 A B C k - E1 A B C k - (F1 A B C k - E1 A B C k) = 0 := by rw [h0]; abel
      rw [hFE] at e2
      rw [← e2]; module
    rcases smul_eq_zero.mp this with h1 | h1
    · exact hk1 h1
    · exact hdiff h1
  obtain ⟨hcol, hlen⟩ := lam hFE
  rw [abs_neg, abs_of_pos hk] at hlen
  have hcirc : OnCircum A B C (D1 A B C k) := by
    refine oncirc A B C _ hd hD ?_
    obtain ⟨hb2, hc2⟩ := center_spec hd
    rw [dot_sub_smul, hr, div_mul_cancel₀ _ hQ.ne']
    linear_combination -hb2 + e * hc2
  refine ⟨⟨hcirc, ⟨s, hs0.le, hs1.le, hE⟩, ⟨t, ht0.le, ht1.le, hF⟩, hDEne, hDF, hEF, hcol,
    hlen⟩, ⟨s, hs0, hs1, hE⟩, ⟨t, ht0, ht1, hF⟩, hFE⟩

theorem second (A B C : Pt) (k : ℝ) (hd : det2 (B - A) (C - A) ≠ 0) (hk : 0 < k) (hk1 : k < 1) :
    IsSol A B C k (D2 A B C k) (E2 A B C k) (F2 A B C k) ∧
      InOpenSeg A B (E2 A B C k) ∧ InOpenSeg A C (F2 A B C k) ∧
      F2 A B C k - E2 A B C k = k • (D2 A B C k - E2 A B C k) := by
  set b := B - A with hb
  set c := C - A with hc
  set e := e2 b c k with hedef
  set r := r2 b c k with hrdef
  set n : ℝ := 4 / (1 - k) with hn
  have hk1' : (0 : ℝ) < 1 - k := by linarith
  have hn1 : 1 < n := by rw [hn, lt_div_iff₀ hk1']; linarith
  have hnk : n * (1 - k) = 4 := by rw [hn]; field_simp
  have hd' : det2 c b ≠ 0 := by
    intro h0; apply hd; unfold det2 at h0 ⊢; linarith
  have he : e * (n * (nsq c + nsq b)) = nsq c := by
    have hB := nsq_pos (ne_zero_left hd)
    have hC := nsq_pos (ne_zero_right hd)
    rw [hedef, e2, hn]; field_simp; ring
  obtain ⟨he0, hen, hQ, hnum, hr0, hrn⟩ := chord hd' hn1 he
  have hr : r = (nsq c - e * nsq b) / nsq (c - e • b) := rfl
  rw [← hr] at hr0 hrn
  set s := k * r * e / (1 - k) with hs
  set t := k * r with ht
  have hD : D2 A B C k = A + r • (c - e • b) := rfl
  have hE : E2 A B C k = A + s • b := rfl
  have hF : F2 A B C k = A + t • c := rfl
  have hs0 : 0 < s := by positivity
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by
    have h1 : k * r * (n - 1) ≤ k * n := by nlinarith
    have h2 : k * n < n - 1 := by nlinarith
    have : t * (n - 1) < 1 * (n - 1) := by rw [ht]; linarith
    exact lt_of_mul_lt_mul_right this (by linarith)
  have hs1 : s < 1 := by
    rw [hs, div_lt_one hk1']
    have h1 : k * r * e * (n - 1) ≤ k * e * n := by
      have : k * e * (r * (n - 1)) ≤ k * e * n := mul_le_mul_of_nonneg_left hrn (by positivity)
      nlinarith
    have h2 : k * e * n < k := by nlinarith
    have h3 : k ≤ (1 - k) * (n - 1) := by nlinarith
    have : k * r * e * (n - 1) < (1 - k) * (n - 1) := by linarith
    exact lt_of_mul_lt_mul_right this (by linarith)
  have hDE : D2 A B C k - E2 A B C k = (-(r * e) - s) • b + r • c := by
    rw [hD, hE]; ext <;> simp <;> ring
  have hFE : F2 A B C k - E2 A B C k = k • (D2 A B C k - E2 A B C k) := by
    rw [hDE, hF, hE]
    have : k * (-(r * e) - s) = -s := by rw [hs]; field_simp; ring
    ext
    · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linear_combination (-b.1) * this + c.1 * ht
    · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linear_combination (-b.2) * this + c.2 * ht
  have hDEne : D2 A B C k ≠ E2 A B C k := by
    intro h0
    have h0' : (-(r * e) - s) • b + r • c = 0 := by rw [← hDE, h0, sub_self]
    exact hr0.ne' (indep hd h0').2
  have hdiff : D2 A B C k - E2 A B C k ≠ 0 := sub_ne_zero.mpr hDEne
  have hEF : E2 A B C k ≠ F2 A B C k := by
    intro h0
    have : F2 A B C k - E2 A B C k = 0 := by rw [h0, sub_self]
    rw [hFE] at this
    rcases smul_eq_zero.mp this with h1 | h1
    · linarith
    · exact hdiff h1
  have hDF : D2 A B C k ≠ F2 A B C k := by
    intro h0
    have : (1 - k) • (D2 A B C k - E2 A B C k) = 0 := by
      have e2 : D2 A B C k - E2 A B C k - (F2 A B C k - E2 A B C k) = 0 := by rw [h0]; abel
      rw [hFE] at e2
      rw [← e2]; module
    rcases smul_eq_zero.mp this with h1 | h1
    · linarith
    · exact hdiff h1
  obtain ⟨hcol, hlen⟩ := lam hFE
  rw [abs_of_pos hk] at hlen
  have hcirc : OnCircum A B C (D2 A B C k) := by
    refine oncirc A B C _ hd hD ?_
    obtain ⟨hb2, hc2⟩ := center_spec hd
    rw [dot_sub_smul, hr, div_mul_cancel₀ _ hQ.ne']
    linear_combination -hc2 + e * hb2
  refine ⟨⟨hcirc, ⟨s, hs0.le, hs1.le, hE⟩, ⟨t, ht0.le, ht1.le, hF⟩, hDEne, hDF, hEF, hcol,
    hlen⟩, ⟨s, hs0, hs1, hE⟩, ⟨t, ht0, ht1, hF⟩, hFE⟩

/-- A point of a closed segment between two points of a closed disc is in the disc. -/
theorem seg_disc {X Y Z O : Pt} {R : ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hZ : Z = X + s • (Y - X)) (hX : nsq (X - O) ≤ R) (hY : nsq (Y - O) ≤ R) :
    nsq (Z - O) ≤ R := by
  have e : nsq (Z - O) = (1 - s) * nsq (X - O) + s * nsq (Y - O) - s * (1 - s) * nsq (Y - X) := by
    rw [hZ]
    simp only [nsq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  rw [e]
  have := nsq_nonneg (Y - X)
  have : 0 ≤ s * (1 - s) := mul_nonneg hs0 (by linarith)
  nlinarith

theorem classify (A B C : Pt) (k : ℝ) (hk : 0 < k) (D E F : Pt) (h : IsSol A B C k D E F) :
    F - E = (-k) • (D - E) ∨ (k < 1 ∧ F - E = k • (D - E)) := by
  obtain ⟨⟨O, hAB, hAC, hDO⟩, ⟨s, hs0, hs1, hE⟩, ⟨t, ht0, ht1, hF⟩, hDE, hDF, hEF, hcol, hlen⟩ := h
  have hED : E - D ≠ 0 := sub_ne_zero.mpr (Ne.symm hDE)
  obtain ⟨m, hm⟩ := par hED hcol
  have hFE : F - E = (1 - m) • (D - E) := by
    have : F - E = (F - D) + (D - E) := by abel
    rw [this, hm]; module
  obtain ⟨_, hl⟩ := lam hFE
  have hEDpos : 0 < len E D := Real.sqrt_pos.mpr (nsq_pos hED)
  have habs : |1 - m| = k := by
    have : |1 - m| * len E D = k * len E D := by rw [← hl, hlen]
    exact mul_right_cancel₀ hEDpos.ne' this
  rcases abs_eq hk.le |>.mp habs with h1 | h1
  · right
    refine ⟨?_, by rw [hFE, h1]⟩
    by_contra hc
    push Not at hc
    rcases eq_or_lt_of_le hc with h2 | h2
    · apply hDF
      have : F - E = D - E := by rw [hFE, h1, ← h2, one_smul]
      have := congrArg (· + E) this
      simpa using this.symm
    · -- D lies strictly between E and F
      set R := nsq (A - O)
      have hEO : nsq (E - O) ≤ R := seg_disc hs0 hs1 hE le_rfl (by rw [hAB])
      have hFO : nsq (F - O) ≤ R := seg_disc ht0 ht1 hF le_rfl (by rw [hAC])
      have hDeq : D = E + k⁻¹ • (F - E) := by
        rw [hFE, h1, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]; abel
      have hFEpos : 0 < nsq (F - E) := nsq_pos (sub_ne_zero.mpr (Ne.symm hEF))
      have e : nsq (D - O) = (1 - k⁻¹) * nsq (E - O) + k⁻¹ * nsq (F - O)
          - k⁻¹ * (1 - k⁻¹) * nsq (F - E) := by
        rw [hDeq]
        simp only [nsq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul]
        ring
      have hi0 : 0 < k⁻¹ := inv_pos.mpr hk
      have hi1 : k⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
      have : 0 < k⁻¹ * (1 - k⁻¹) * nsq (F - E) := by
        apply mul_pos (mul_pos hi0 (by linarith)) hFEpos
      have : nsq (D - O) < R := by
        rw [e]; nlinarith
      linarith
  · left
    rw [hFE, show 1 - m = -k by linarith]

theorem final_thm : ∀ (A B C : Pt) (k : ℝ), det2 (B - A) (C - A) ≠ 0 → 0 < k →
    (IsSol A B C k (D1 A B C k) (E1 A B C k) (F1 A B C k) ∧
      InOpenSeg A B (E1 A B C k) ∧ InOpenSeg A C (F1 A B C k) ∧
      F1 A B C k - E1 A B C k = (-k) • (D1 A B C k - E1 A B C k)) ∧
    (k < 1 →
      IsSol A B C k (D2 A B C k) (E2 A B C k) (F2 A B C k) ∧
      InOpenSeg A B (E2 A B C k) ∧ InOpenSeg A C (F2 A B C k) ∧
      F2 A B C k - E2 A B C k = k • (D2 A B C k - E2 A B C k)) ∧
    (∀ D E F : Pt, IsSol A B C k D E F →
      F - E = (-k) • (D - E) ∨ (k < 1 ∧ F - E = k • (D - E))) :=
  fun A B C k hd hk =>
    ⟨first A B C k hd hk, second A B C k hd hk, fun D E F h => classify A B C k hk D E F h⟩

end MK391

theorem OMA.solution : type_of% @OMA.S_mo_391898_c2.main := MK391.final_thm
