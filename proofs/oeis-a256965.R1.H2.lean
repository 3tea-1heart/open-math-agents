import OMAReductions.R_oeis_a256965_R1

/- Classical Steiner tree on three corners, together with the half diagonal
   from the center to the fourth. The fence problem is credited to Sudharsan
   Rajendiran in the statement. The reduction is by green1052. -/

namespace Fence224

open MeasureTheory Set OMA.S_oeis_a256965 Real

def arm (t a b : ℝ) := segment ℝ !₂[t,t] !₂[a,b]

def fence (t : ℝ) := ((arm t 0 0 ∪ arm t 1 0) ∪ arm t 0 1) ∪ arm (1/2) 1 1

lemma cover (t : ℝ) : IsFence (fence t) := by
  intro L hL ⟨x,hx,hs⟩
  let e : (P ⧸ L.direction) ≃ₗ[ℝ] ℝ := .ofFinrankEq _ _ (by simp [Submodule.finrank_quotient, hL])
  let f := e.toLinearMap ∘ₗ L.direction.mkQ
  by_contra hn
  have avoid : ∀ z ∈ fence t, f z ≠ f x := fun z hz he => hn ⟨z,
    (L.vsub_right_mem_direction_iff_mem hx z).1 ((Submodule.Quotient.eq _).1 (e.injective he)), hz⟩
  have h := sub_ne_zero.2 (avoid !₂[t,t] (.inl (.inl (.inl (left_mem_segment ℝ _ _))))).symm
  let g := (f x - f !₂[t,t]) • f
  have hy : g !₂[t,t] < g x := sub_pos.1 (by simpa [g, ← mul_sub] using mul_self_pos.2 h)
  have side (p y) (k : segment ℝ p y ⊆ fence t) (hp : g p < g x) : g y < g x := by
    by_contra! hy'
    obtain ⟨z,hz,he⟩ : g x ∈ g.toAffineMap '' segment ℝ p y := by
      rw [image_segment, segment_eq_Icc]
      exacts [⟨hp.le,hy'⟩, hp.le.trans hy']
    exact avoid z (k hz) (mul_left_cancel₀ h he)
  have lin (u v : ℝ) : g !₂[u,v] = u * g !₂[1,0] + v * g !₂[0,1] := by
    rw [show !₂[u,v] = u • !₂[1,0] + v • !₂[0,1] by ext i; fin_cases i <;> simp]
    simp
  have p := side _ !₂[0,0] (fun _ hz => .inl (.inl (.inl hz))) hy
  have q := side _ !₂[1,0] (fun _ hz => .inl (.inl (.inr hz))) hy
  have r := side _ !₂[0,1] (fun _ hz => .inl (.inr hz)) hy
  have s := side !₂[1/2,1/2] !₂[1,1] (fun _ hz => .inr hz) (by rw [lin]; linarith)
  rw [lin] at p s
  have u := lin (x 0) (x 1)
  rw [show !₂[x 0,x 1] = x by ext i; fin_cases i <;> rfl] at u
  have ⟨a,a'⟩ := hs 0
  have ⟨b,b'⟩ := hs 1
  rcases le_total 0 (g !₂[1,0]) with c|c <;> rcases le_total 0 (g !₂[0,1]) with d|d <;> nlinarith

lemma half {t a b p q c : ℝ} (h : p*t+q*t ≤ c) (k : p*a+q*b ≤ c) :
    arm t a b ⊆ {z : P | p*z 0+q*z 1 ≤ c} := by
  rw [arm,segment_eq_image]
  rintro _ ⟨s,⟨hs,hs'⟩,rfl⟩
  simp
  nlinarith

lemma addArm (p q : ℝ) {E : Set P} {t a b : ℝ} (hE : E ⊆ {z : P | p*z 0+q*z 1 ≤ p*t+q*t})
    (hd : 0 < p*(a-t)+q*(b-t)) : μH[1] (E ∪ arm t a b) = μH[1] E + μH[1] (arm t a b) := by
  have := Measure.nullSingletonClass_hausdorff P one_pos
  rw [arm,segment_eq_image]
  refine measure_union₀ (isCompact_Icc.image (by fun_prop)).measurableSet.nullMeasurableSet
    (measure_mono_null ?_ (measure_singleton !₂[t,t]))
  rintro _ ⟨hz,s,⟨hs,_⟩,rfl⟩
  have k := hE hz
  simp at k
  obtain rfl : s = 0 := le_antisymm (by nlinarith) hs
  simp

lemma distance (d : ℝ) {t a b : ℝ} (hd : 0 ≤ d) (e : (t-a)^2+(t-b)^2 = d^2) :
    μH[1] (arm t a b) = ENNReal.ofReal d := by
  simp [arm, edist_dist, EuclideanSpace.dist_eq, Real.dist_eq, e, hd]

lemma total (t : ℝ) (ht : t = (3-√3)/6) :
    μH[1] (fence t) = ENNReal.ofReal (√2 + √(3/2)) := by
  have hr : √2^2 = 2 := by simp
  have hs : √3^2 = 3 := by simp
  have ht0 : 0 ≤ t := by nlinarith
  have := sqrt_nonneg 3
  rw [fence, addArm 1 1, addArm (-1) 1, addArm 1 (-1), distance (√2*t),
    distance (√2*√3/3), distance (√2*√3/3), distance (√2/2), sqrt_div']
  simp (disch := positivity) only [← ENNReal.ofReal_add]
  congr 1
  grind
  all_goals repeat' first | refine union_subset ?_ ?_ | refine half ?_ ?_ | positivity | grind

end Fence224

theorem OMA.solution : OMA.R_oeis_a256965_R1.H2 := by
  exact ⟨_, Fence224.cover _, Fence224.total _ rfl⟩
