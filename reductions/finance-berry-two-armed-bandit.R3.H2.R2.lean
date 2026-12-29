import OMAReductions.R_finance_berry_two_armed_bandit_R3
import Mathlib

-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex.
-- Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
-- First-failure motivation: @JasonZhu314, note 3251680, and @TommyMaHaoKun
-- https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/main/indifference-test-for-berrys-bandit-conjecture/crossing
-- Companion proofs: https://github.com/Magicalliuning/math-research-supplements/tree/main/increments/berry

namespace OMA.R_finance_berry_two_armed_bandit_R3_H2_R2
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap swap_gap equal_actions)

/-- Run recursion. Index N counts ALL pulls. Only a failure invokes the
positive-part comparison. The action order must include ties. -/
def H1 : Prop :=
  ∃ R : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ,
    (∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → R 0 a b c d = 1) ∧
    (∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
      R (N+1) a b c d =
        a/(a+b)*R N (a+1) b c d + (1-a/(a+b))*max (R N a (b+1) c d - R N c d a (b+1)) 0) ∧
    (∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
      (R (N+1) c d a b ≤ R (N+1) a b c d ↔ pullSecond N a b c d ≤ pullFirst N a b c d)) ∧
    (∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
      max (R N a (b+1) c d - R N c d a (b+1)) 0 ≤ R N (a+1) b c d)

/-- A weighted comparison against a fresh opponent, with i successes on the
other arm followed by a single failure and h further pulls. -/
def H2 : Prop :=
  ∀ R : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ,
    (∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → R 0 a b c d = 1) →
    (∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
      R (N+1) a b c d =
        a/(a+b)*R N (a+1) b c d + (1-a/(a+b))*max (R N a (b+1) c d - R N c d a (b+1)) 0) →
    ∀ (h i : ℕ) (p s t : ℝ), 2 ≤ h → 0 < i → 0 < p → p < 1 → 0 < s → s < t →
      1 < ((i:ℝ)+1)*(1-p) →
      let a := p*t+i
      let b := (1-p)*t
      let c := p*s+i
      let d := (1-p)*s
      let M := max (R h a (b+1) (p*s) d - R h (p*s) d a (b+1)) 0
      let L := max (R h c (d+1) (p*t) b - R h (p*t) b c (d+1)) 0
      let W := R h (a+1) b (p*s) d
      0 < M → (1-c/(c+d))*(M-L) ≤ (c/(c+d)-a/(a+b))*(W-M)

lemma run_one (R : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (z : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → R 0 a b c d = 1)
    (step : ∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
      R (N+1) a b c d =
        a/(a+b)*R N (a+1) b c d + (1-a/(a+b))*max (R N a (b+1) c d - R N c d a (b+1)) 0)
    (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    R 1 a b c d = a/(a+b) := by
  rw [step 0 a b c d ha hb hc hd,z _ _ _ _ (by positivity) hb hc hd,
    z _ _ _ _ ha (by positivity) hc hd,z _ _ _ _ hc hd ha (by positivity)]
  simp

lemma compare {v w X Y M L : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) (hw : w ≤ 1)
    (xy : X ≤ Y) (mx : M ≤ X) (hl : 0 ≤ L)
    (h : w*Y+(1-w)*L < v*X+(1-v)*M) :
    0 < M ∧ L < M ∧ (w-v)*(X-M) < (1-w)*(M-L) := by
  have drop : (w-v)*(X-M) < (1-w)*(M-L) := by
    linarith only [h,mul_le_mul_of_nonneg_left xy (hv.trans hvw)]
  have d := (mul_nonneg (sub_nonneg.mpr hvw) (sub_nonneg.mpr mx)).trans_lt drop
  have el := sub_pos.mp (pos_of_mul_pos_right d (sub_nonneg.mpr hw))
  exact ⟨hl.trans_lt el,el,drop⟩

lemma full (spec : H1) (cmp : H2) (n : ℕ) (p s t : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t) :
    pullSecond n (p*s) ((1-p)*s) (p*t) ((1-p)*t) ≤
    pullFirst n (p*s) ((1-p)*s) (p*t) ((1-p)*t) := by
  obtain ⟨R,z,step,ord,more⟩ := spec
  have ht := hs.trans hst
  have hu := sub_pos.mpr hp1
  have one := run_one R z step
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    have aux : ∀ (h i : ℕ), h+i = n+1 →
        R h (p*t+i) ((1-p)*t) (p*s) ((1-p)*s) ≤ R h (p*s+i) ((1-p)*s) (p*t) ((1-p)*t) := by
      intro h
      induction h with
      | zero =>
        intro i _
        rw [z _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity),
          z _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)]
      | succ h recu =>
        intro i hi
        have w := recu (i+1) (by omega)
        rw [Nat.cast_succ, ← add_assoc, ← add_assoc] at w
        let a := p*t+i
        let b := (1-p)*t
        let c := p*s+i
        let d := (1-p)*s
        have ha : 0 < a := by unfold a; positivity
        have hb : 0 < b := by unfold b; positivity
        have hc : 0 < c := by unfold c; positivity
        have hd : 0 < d := by unfold d; positivity
        have ea : a+b=t+i := by unfold a b; ring
        have ec : c+d=s+i := by unfold c d; ring
        have order : a/(a+b) ≤ c/(c+d) := by
          rw [ea,ec,div_le_div_iff₀ (by positivity) (by positivity)]
          unfold a c
          linarith only [mul_nonneg (mul_nonneg hu.le (sub_nonneg.mpr hst.le))
            (Nat.cast_nonneg (α:=ℝ) i)]
        change R (h+1) a b (p*s) d ≤ R (h+1) c d (p*t) b
        by_contra! lose
        rw [step h a b _ _ ha hb (by positivity) hd,
          step h c d _ _ hc hd (by positivity) hb] at lose
        obtain ⟨act,loss,drop⟩ := compare (by positivity) order
          ((div_le_one (by positivity)).mpr (by linarith)) w
          (more h a b (p*s) d ha hb (by positivity) hd) (le_max_right _ _) lose
        have positive := lt_of_not_ge (fun hle => act.not_ge (max_le hle le_rfl))
        have higher : 1 < ((i:ℝ)+1)*(1-p) := by
          by_contra! low
          cases h with
          | zero =>
            rw [z _ _ _ _ ha (by positivity) (by positivity) hd,
              z _ _ _ _ (by positivity) hd ha (by positivity)] at positive
            linarith
          | succ k =>
            have he : a+(b+1)=t+i+1 := by linarith
            have le : a ≤ p*(t+i+1) := by unfold a; linarith
            have ht' : s < t+i+1 := by linarith [Nat.cast_nonneg (α:=ℝ) i]
            have key := ih k (by omega) (t+i+1) ht' (hs.trans ht')
            have m := monotone_gap k a (b+1) (p*(t+i+1)) ((1-p)*(t+i+1)) (p*s) d
              ha (by positivity) (by positivity) hd le (by linarith)
            rw [swap_gap k a (b+1) (p*s) d,swap_gap k (p*(t+i+1)) ((1-p)*(t+i+1)) (p*s) d] at m
            have hyp := (ord k (p*s) d a (b+1) (by positivity) hd ha (by positivity)).mpr
              (by unfold d at *; linarith)
            exact positive.not_ge (sub_nonpos.mpr hyp)
        have ip : 0 < i := by
          by_contra! hz
          have hi0 : i = 0 := by omega
          rw [hi0] at higher
          norm_num at higher
          linarith
        rcases (show h = 0 ∨ h = 1 ∨ 2 ≤ h by omega) with rfl|rfl|hh
        · rw [z _ _ _ _ ha (by positivity) (by positivity) hd,
            z _ _ _ _ (by positivity) hd ha (by positivity)] at positive
          linarith
        · rw [one _ _ _ _ hc (by positivity) (by positivity) hb,
            one _ _ _ _ (by positivity) hb hc (by positivity),
            one _ _ _ _ ha (by positivity) (by positivity) hd,
            one _ _ _ _ (by positivity) hd ha (by positivity)] at loss
          have up : a/(a+(b+1)) ≤ c/(c+(d+1)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            unfold a b c d
            linarith only [mul_nonneg (sub_nonneg.mpr hst.le)
              (sub_nonneg.mpr higher.le)]
          have p0 : p*t/(p*t+b) = p := by
            rw [show p*t+b=t by unfold b; ring,mul_div_cancel_right₀ _ ht.ne']
          have p1 : p*s/(p*s+d) = p := by
            rw [show p*s+d=s by unfold d; ring,mul_div_cancel_right₀ _ hs.ne']
          rw [p0,p1] at loss
          exact loss.not_ge (max_le_max_right _ (sub_le_sub up le_rfl))
        exact drop.not_ge (cmp R z step h i p s t hh ip hp hp1 hs hst higher act)
    apply (ord n _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)).mp
    simpa only [Nat.cast_zero,add_zero] using aux (n+1) 0 (by omega)

theorem main : H1 → H2 → OMA.R_finance_berry_two_armed_bandit_R3.H2 := by
  intro spec cmp n a b c d ha hb hc hd he hs _ _
  let p := c/(c+d)
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have key := full spec cmp n p (a+b) (c+d) hp hp1 (add_pos ha hb) hs
  have x : p*(a+b)=a := by unfold p; rw [←he,div_mul_cancel₀ _ (by positivity)]
  have y : p*(c+d)=c := div_mul_cancel₀ _ (by positivity)
  rwa [x,y,show (1-p)*(a+b)=b by linarith,show (1-p)*(c+d)=d by linarith] at key

end OMA.R_finance_berry_two_armed_bandit_R3_H2_R2
