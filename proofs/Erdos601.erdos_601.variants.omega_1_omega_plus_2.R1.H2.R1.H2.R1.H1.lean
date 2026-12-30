import OMAReductions.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R1_H2_R1

-- Credit: @ordinarybob

/-!
# Proof of `Erdos601.erdos_601.variants.omega_1_omega_plus_2.R1.H2.R1.H2.R1.H1`

If `p` is injective and strictly decreases `d : α → ℕ` whenever `p x ≠ x`, then induction on `d x`
forces `p x = x` for every `x`. Hence `Set.univ` has order type `ω_ 1 ^ (ω + 2)` and satisfies
`p^[n] x ≠ y` for all `x ≠ y` and `n : ℕ`.
-/

namespace SolverH_Erdos601_H1

open Ordinal

private lemma eq_self_of_inj_descent {α : Type*} (p : α → α) (d : α → ℕ)
    (hinj : Function.Injective p)
    (hd : ∀ x, p x ≠ x → d x = d (p x) + 1) :
    ∀ x, p x = x := by
  have haux : ∀ k x, d x = k → p x = x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      by_contra hne
      have := hd x hne
      omega
    | succ k ih =>
      intro x hx
      by_contra hne
      have hdp : d (p x) = k := by
        have := hd x hne
        omega
      have hfix : p (p x) = p x := ih (p x) hdp
      exact hne (hinj hfix)
  intro x
  exact haux (d x) x rfl

end SolverH_Erdos601_H1

theorem OMA.solution :
    OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R1_H2_R1.H1 := by
  intro p d hinj hd _
  have hfix : ∀ x, p x = x := SolverH_Erdos601_H1.eq_self_of_inj_descent p d hinj hd
  let α : Ordinal.{0} := Ordinal.omega 1 ^ (Ordinal.omega0 + 2)
  let U : Set α.ToType := Set.univ
  refine ⟨U, ?_, ?_⟩
  · let iso : RelIso ((· < ·) : U → U → Prop) ((· < ·) : α.ToType → α.ToType → Prop) :=
      { toEquiv := Equiv.Set.univ α.ToType
        map_rel_iff' := Iff.rfl }
    change Ordinal.type ((· < ·) : U → U → Prop) = α
    rw [Ordinal.type_eq.mpr ⟨iso⟩, Ordinal.type_toType]
  · intro x _ y _ hxy n
    have hiter : p^[n] x = x := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, hfix x]
    rw [hiter]
    exact hxy
