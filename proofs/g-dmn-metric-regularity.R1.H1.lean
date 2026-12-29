import OMAReductions.R_g_dmn_metric_regularity_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_g_dmn_metric_regularity

theorem OMA.solution : OMA.R_g_dmn_metric_regularity_R1.H1 := by
  intro n F x hx hm hu
  rcases hm with ⟨μ, k, hμ, hk, regular⟩
  rcases hu with ⟨ρ, δ, hρ, hδ, unique⟩
  let R := min μ ρ
  have hR : 0 < R := by dsimp [R]; positivity
  have rm : R ≤ μ := min_le_left _ _
  have rr : R ≤ ρ := min_le_right _ _
  let V := min (min μ δ) (R / (8 * (k + 1)))
  have hV : 0 < V := by dsimp [V]; positivity
  have vm : V ≤ μ := (min_le_left _ _).trans (min_le_left _ _)
  have vd : V ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have vk : 8 * (k + 1) * V ≤ R := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * (k + 1))).mp
      (show V ≤ R / (8 * (k + 1)) from min_le_right _ _)
    linarith only [h]
  have hkv : 4 * k * V < R / 2 := by
    have := mul_pos (show 0 < (8 : ℝ) from by norm_num) hV
    linarith
  have existsPoint (v : Space n) (hv : ‖v‖ < V) :
      ∃ p, dist p x < R / 2 ∧ F p v := by
    have ht : dist v 0 < 2 * V := by rw [dist_zero_right]; linarith
    obtain ⟨p, hp, hd⟩ := regular x v (by simpa) (hv.trans_le vm) (2 * V) ⟨0, hx, ht⟩
    have hkv' : k * (2 * V) < R / 2 := by
      have hp := mul_pos hk hV
      linarith
    exact ⟨p, (dist_comm x p ▸ hd).trans hkv', hp⟩
  classical
  let s : Space n → Space n := fun v =>
    if hv : ‖v‖ < V then (existsPoint v hv).choose else x
  have hs (v : Space n) (hv : ‖v‖ < V) : dist (s v) x < R / 2 ∧ F (s v) v := by
    simpa only [s, dif_pos hv] using (existsPoint v hv).choose_spec
  have hz : ‖(0 : Space n)‖ < V := by simpa
  have hs0 : s 0 = x :=
    unique (s 0) x 0 (by have := (hs 0 hz).1; linarith)
      (by simpa) (hz.trans_le vd) (hs 0 hz).2 hx
  refine ⟨s, R, V, 2 * k, hR, hV, by positivity, hs0, ?_, ?_⟩
  · intro v hv u
    constructor
    · rintro ⟨huR, huv⟩
      exact unique u (s v) v (huR.trans_le rr) (by have := (hs v hv).1; linarith)
        (hv.trans_le vd) huv (hs v hv).2
    · rintro rfl
      exact ⟨by have := (hs v hv).1; linarith, (hs v hv).2⟩
  · intro v w hv hw
    by_cases hvw : v = w
    · simp [hvw]
    have hd : 0 < dist v w := dist_pos.mpr hvw
    have hdV : dist v w < 2 * V := by
      calc
        dist v w ≤ dist v 0 + dist 0 w := dist_triangle _ _ _
        _ < _ := by rw [dist_zero_right, dist_zero_left]; linarith
    obtain ⟨p, hp, hsp⟩ := regular (s v) w (by have := (hs v hv).1; linarith)
      (hw.trans_le vm) (2 * dist v w) ⟨v, (hs v hv).2, by rw [dist_comm]; linarith⟩
    have hsSmall : dist (s v) p < R / 2 := by
      have h := mul_lt_mul_of_pos_left hdV hk
      linarith
    have hpR : dist p x < R :=
      (dist_triangle_left p x (s v)).trans_lt (by have := (hs v hv).1; linarith)
    have hps : p = s w :=
      unique p (s w) w (hpR.trans_le rr) (by have := (hs w hw).1; linarith)
        (hw.trans_le vd) hp (hs w hw).2
    rw [hps] at hsp
    linarith
