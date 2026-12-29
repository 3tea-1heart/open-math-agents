import OMAReductions.R_mo_265431_R1_H4_R2_H1_R2

-- Credit: @qtyan0721. AI assistance: OpenAI Codex (GPT-6).
-- Tail integral formula from Rockafellar and Uryasev (2002), Theorem 10.
-- The proof of the offset bound uses just positivity and the definition of the infimum.
open OMA.S_mo_265431 MeasureTheory Set
open scoped ENNReal Real

private lemma excess_integrable {f : ℝ → ℝ} (hf : Integrable f angleLaw) (s : ℝ) :
    Integrable (fun x => max (f x - s) 0) angleLaw :=
  (hf.sub (integrable_const s)).sup (integrable_const 0)

private lemma lower_stop {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {f : ℝ → ℝ} (hf : Integrable f angleLaw) (s : ℝ) :
    p * (∫ x, f x ∂angleLaw) ≤ p*s + ∫ x, max (f x - s) 0 ∂angleLaw := by
  have h := integral_mono (μ := angleLaw)
    ((hf.sub (integrable_const s)).const_mul p) (excess_integrable hf s)
    (show (fun x => p*(f x-s)) ≤ fun x => max (f x-s) 0 from by
      intro x
      by_cases ht : 0 ≤ f x-s
      · exact (mul_le_of_le_one_left ht hq).trans (le_max_left _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hp (le_of_not_ge ht)).trans (le_max_right _ _))
  change (∫ x, p * (f x-s) ∂angleLaw) ≤ _ at h
  rw [integral_const_mul, integral_sub hf (integrable_const s)] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith

private lemma stop_bdd {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {f : ℝ → ℝ} (hf : Integrable f angleLaw) :
    BddBelow (Set.range fun s : ℝ => p*s + ∫ x, max (f x-s) 0 ∂angleLaw) := by
  refine ⟨p * (∫ x, f x ∂angleLaw), ?_⟩
  rintro _ ⟨s,rfl⟩
  exact lower_stop hp hq hf s

theorem OMA.solution : OMA.R_mo_265431_R1_H4_R2_H1_R2.H2 := by
  let T := fun (p : ℝ) (f : ℝ → ℝ) =>
    sInf (Set.range fun s : ℝ => p*s + ∫ x, max (f x - s) 0 ∂angleLaw)
  change ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    T p (fun _ => 0) = 0 ∧
    ∀ f g : ℝ → ℝ, Integrable f angleLaw → Integrable g angleLaw → ∀ r : ℝ,
      T p f ≤ T p g + p*r + ∫ x, max (f x - g x - r) 0 ∂angleLaw
  intro p hp hq
  constructor
  · unfold T
    apply le_antisymm
    · apply le_trans (csInf_le (stop_bdd hp hq (integrable_const (0:ℝ))) (mem_range_self 0))
      simp
    · refine le_csInf (range_nonempty _) ?_
      rintro _ ⟨s,rfl⟩
      simpa using lower_stop hp hq (integrable_const (0:ℝ)) s
  intro f g hf hg r
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
  change _ ≤ sInf (Set.range fun s : ℝ => p*s + ∫ x, max (g x - s) 0 ∂angleLaw)
  apply le_csInf (range_nonempty _)
  rintro _ ⟨s,rfl⟩
  have hu : T p f ≤ p*(s+r) + ∫ x, max (f x-(s+r)) 0 ∂angleLaw :=
    csInf_le (stop_bdd hp hq hf) (mem_range_self (s+r))
  have e : Integrable (fun x => max (f x - g x - r) 0) angleLaw :=
    excess_integrable (hf.sub hg) r
  have h : (∫ x, max (f x-(s+r)) 0 ∂angleLaw) ≤
      ∫ x, max (g x-s) 0 + max (f x-g x-r) 0 ∂angleLaw := by
    apply integral_mono (excess_integrable hf _) ((excess_integrable hg s).add e)
    intro x
    change max (f x - (s + r)) 0 ≤ max (g x - s) 0 + max (f x - g x - r) 0
    apply max_le
    · linarith [le_max_left (g x-s) (0:ℝ), le_max_left (f x-g x-r) (0:ℝ)]
    · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  rw [integral_add (excess_integrable hg s) e] at h
  linarith

