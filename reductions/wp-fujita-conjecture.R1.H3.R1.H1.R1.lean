import OMAReductions.R_wp_fujita_conjecture_R1_H3_R1
import Mathlib

-- Credit: @kumagi
/-!
# Descent on the adjoint exponent in the first jet problem

Changing polarization handles every exponent with a proper divisor at
least n + 2. Multiplication by an ordinary section propagates a functional
on a first jet to a lower adjoint power. A tangent obstruction therefore
forces all the low powers to vanish to first order in that direction.
-/
namespace OMA.R_wp_fujita_conjecture_R1_H3_R1_H1_R1

open OMA.S_wp_fujita_conjecture
open scoped Manifold ContDiff

section

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    (L : HolomorphicLineBundle n M)

private lemma changePower (hl : IsPositive L) (k d : ℕ) (hk : 0 < k) :
    ∃ P : HolomorphicLineBundle n M, IsPositive P ∧ P.chart = L.chart ∧
      adjointTransition P d = adjointTransition L (k*d) := by
  let P : HolomorphicLineBundle n M := {
    chart := L.chart
    mem_source := L.mem_source
    compatible := L.compatible
    transition := fun i j x => L.transition i j x ^ k
    transition_ne := fun i j x hi hj => pow_ne_zero _ (L.transition_ne i j x hi hj)
    transition_holomorphic := fun i j => (L.transition_holomorphic i j).pow k
    transition_comp := by
      intro i j l x hi hj hl'
      rw [← mul_pow, L.transition_comp i j l x hi hj hl'] }
  refine ⟨P,?_,rfl,?_⟩
  · obtain ⟨h,smooth,pos,comp,curv⟩ := hl
    refine ⟨fun i z => h i z ^ k,fun i => (smooth i).pow k,
      fun i z hz => pow_pos (pos i z hz) k,?_,?_⟩
    · intro i j x hi hj
      change h i (L.chart i x) ^ k = ‖L.transition i j x ^ k‖ ^ 2 * h j (L.chart j x) ^ k
      rw [comp i j x hi hj, mul_pow, norm_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
    · intro i z hz v hv
      have eq : curvature (fun w => h i w ^ k) z v = k * curvature (h i) z v := by
        unfold curvature
        simp only [Real.log_pow, iteratedDeriv_const_mul_field]
        ring
      exact eq.symm ▸ mul_pos (by exact_mod_cast hk : 0 < (k:ℝ)) (curv i z hz v hv)
  · funext i j x
    simp only [adjointTransition,P,pow_mul]

private lemma multiply (m r : ℕ) (s : GlobalSection L (adjointTransition L m))
    (u : GlobalSection L (fun i j x => L.transition i j x ^ r))
    (x : M) (v : Coordinates n) (a b : ℂ)
    (ne : (a * u.val x (L.chart x x) + b * fderiv ℂ (u.val x) (L.chart x x) v) *
        s.val x (L.chart x x) +
        (b * u.val x (L.chart x x)) * fderiv ℂ (s.val x) (L.chart x x) v ≠ 0) :
    ∃ t : GlobalSection L (adjointTransition L (m+r)),
      a * t.val x (L.chart x x) + b * fderiv ℂ (t.val x) (L.chart x x) v ≠ 0 := by
  refine ⟨⟨fun i => s.val i * u.val i,fun i => (s.property.1 i).mul (u.property.1 i),?_⟩,?_⟩
  · intro i j y hi hj
    simp only [Pi.mul_apply,s.property.2 i j y hi hj,u.property.2 i j y hi hj,
      adjointTransition,pow_add]
    ring
  · have hx := (L.chart x).map_source (L.mem_source x)
    have h₁ := (s.property.1 x _ hx).differentiableAt
    have h₂ := (u.property.1 x _ hx).differentiableAt
    simp only [Pi.mul_apply, fderiv_mul h₁ h₂, add_apply,
      smul_apply, smul_eq_mul]
    convert ne using 1
    ring

end

/-- The first admissible exponent, with no restriction on the point. -/
def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (_ : 0 < n) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (L : HolomorphicLineBundle n M), IsPositive L →
    ∀ (x : M) (v : Coordinates n), v ≠ 0 → ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      ∃ s : GlobalSection L (adjointTransition L (n+2)),
        a * s.val x (L.chart x x) + b * fderiv ℂ (s.val x) (L.chart x x) v ≠ 0

/-- For higher exponents only the joint base locus matters. When the
functional uses a derivative, the low powers must also have zero
directional derivative there. -/
def H2 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (_ : 0 < n) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (L : HolomorphicLineBundle n M), IsPositive L → ∀ m, n + 2 < m →
    (∀ d : ℕ, d ∣ m → n + 2 ≤ d → d = m) →
    ∀ (x : M) (v : Coordinates n), v ≠ 0 → ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
    (∀ r : ℕ, 0 < r → n + 2 + r ≤ m →
      ∀ u : GlobalSection L (fun i j y => L.transition i j y ^ r),
        u.val x (L.chart x x) = 0 ∧ (b ≠ 0 → fderiv ℂ (u.val x) (L.chart x x) v = 0)) →
    ∃ s : GlobalSection L (adjointTransition L m),
      a * s.val x (L.chart x x) + b * fderiv ℂ (s.val x) (L.chart x x) v ≠ 0

theorem main : H1 → H2 → OMA.R_wp_fujita_conjecture_R1_H3_R1.H1 := by
  intro boundary higher n hn pos M top sep compact charts complex L hl m
  revert L
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro L hl hm x v hv a b ab
    by_cases hd : ∀ d : ℕ, d ∣ m → n + 2 ≤ d → d = m
    · by_cases low : ∃ r : ℕ, 0 < r ∧ n + 2 + r ≤ m ∧
          ∃ u : GlobalSection L (fun i j y => L.transition i j y ^ r),
          (a * u.val x (L.chart x x) + b * fderiv ℂ (u.val x) (L.chart x x) v ≠ 0 ∨
            b * u.val x (L.chart x x) ≠ 0)
      · obtain ⟨r,hr,lim,u,live⟩ := low
        obtain ⟨s,hs⟩ := ih (m-r) (by omega) L hl (by omega) x v hv _ _ live
        have got := multiply L (m-r) r s u x v a b hs
        rw [Nat.sub_add_cancel (show r ≤ m by omega)] at got
        exact got
      push Not at low
      rcases hm.eq_or_lt with eq|strict
      · subst m
        exact boundary n hn pos M L hl x v hv a b ab
      apply higher n hn pos M L hl m strict hd x v hv a b ab
      intro r hr le u
      obtain ⟨eq,hz⟩ := low r hr le u
      by_cases hb : b = 0
      · have ha := ab.resolve_right (not_not.mpr hb)
        exact ⟨by simpa [hb,ha] using eq,fun h => (h hb).elim⟩
      have uz := (mul_eq_zero.mp hz).resolve_left hb
      exact ⟨uz,fun _ => by simpa [uz,hb] using eq⟩
    · push Not at hd
      obtain ⟨d,div,large,ne⟩ := hd
      have less := lt_of_le_of_ne (Nat.le_of_dvd (by omega : 0 < m) div) ne
      obtain ⟨k,eq⟩ := div
      have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at eq; omega)
      obtain ⟨P,hp,chartsEq,tr⟩ := changePower L hl k d hk
      rw [Nat.mul_comm, ← eq] at tr
      obtain ⟨⟨f,spec⟩,hs⟩ := ih d less P hp large x v hv a b ab
      change a * f x (P.chart x x) + b * fderiv ℂ (f x) (P.chart x x) v ≠ 0 at hs
      rw [chartsEq,tr] at spec
      rw [chartsEq] at hs
      exact ⟨⟨f,spec⟩,hs⟩

end OMA.R_wp_fujita_conjecture_R1_H3_R1_H1_R1
