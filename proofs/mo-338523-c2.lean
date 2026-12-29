import OMAStatements.S_mo_338523_c2

namespace OMA.P_mo_338523_c2
open OMA.S_mo_338523_c2

lemma value_nonneg : ∀ l : List ℕ, 0 ≤ value l
  | [] => by simp [value]
  | [a] => by simp [value]
  | a :: b :: l => by
      have h := value_nonneg (b :: l)
      simp only [value]
      positivity

lemma le_value (a : ℕ) (l : List ℕ) : (a : ℚ) ≤ value (a :: l) := by
  cases l with
  | nil => simp [value]
  | cons b l =>
      have h := value_nonneg (b :: l)
      simp only [value]
      have : 0 ≤ 1 / value (b :: l) := by positivity
      linarith

lemma even_value (l : List ℕ) (h : ∀ a ∈ l, 1 ≤ a) :
    value (evenTerms l) = 0 ∨ 1 ≤ value (evenTerms l) := by
  match l, h with
  | [], _ => left; simp [evenTerms, value]
  | [a], h =>
      right
      have h1 : (1 : ℚ) ≤ a := by exact_mod_cast h a (by simp)
      exact h1.trans (le_value a [])
  | a :: b :: l, h =>
      right
      have h1 : (1 : ℚ) ≤ a := by exact_mod_cast h a (by simp)
      exact h1.trans (le_value a (evenTerms l))

end OMA.P_mo_338523_c2

open OMA.S_mo_338523_c2 OMA.P_mo_338523_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338523_c2.main) := by
  rintro ⟨φ, hφ⟩
  have key : ∀ r : QPos, (r : ℚ) < 1 → ((φ.symm (r, r) : QPos) : ℚ) = 1 := by
    intro r hr
    by_contra hne
    obtain ⟨l, ⟨_, hl, _⟩, _, h2⟩ := hφ _ hne
    rw [φ.apply_symm_apply] at h2
    have h0 := r.2
    rcases even_value l.tail hl with h | h
    · rw [oddTerms, h] at h2
      exact h0.ne' h2
    · rw [oddTerms] at h2
      have h3 : (r : ℚ) = value (evenTerms l.tail) := h2
      linarith
  have a := key ⟨1 / 2, by norm_num⟩ (by norm_num)
  have b := key ⟨1 / 3, by norm_num⟩ (by norm_num)
  have c := φ.symm.injective (Subtype.ext (a.trans b.symm))
  have d := congrArg (fun p : QPos × QPos => (p.1 : ℚ)) c
  norm_num at d
