import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R1

-- Credit: @qixingyiguan
/-!
Separate passage to a complete domain from existence of a balanced big
Cohen-Macaulay algebra. Only the indicated mixed powers are needed.
The cancellation argument adapts @zxcipo753's parent lemma key: here
the receiving algebra need not be Noetherian or local. Thus the parent's
Noetherian permutation and powering lemmas are not assumed for it.
-/
open IsLocalRing RingTheory.Sequence
namespace OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R1_H2_R1

/-- Completion followed by passage to a full-dimensional minimal component. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (d : ℕ), 2 ≤ d →
    ringKrullDim R = d →
    ∀ x : Fin d → R, (Ideal.span (Set.range x)).radical = maximalIdeal R →
    ringChar R ≠ ringChar (ResidueField R) →
    ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : IsLocalRing T)
      (_ : IsNoetherianRing T) (f : R →+* T),
      IsAdicComplete (maximalIdeal T) T ∧ ringKrullDim T = d ∧
      (Ideal.span (Set.range (f ∘ x))).radical = maximalIdeal T

/-- A balanced big CM algebra for the specified parameters of a complete domain.
All orderings of positive powers of a system of parameters are again systems
of parameters. We ask only for the orderings used during cancellation. -/
def H2 : Prop :=
  ∀ (T : Type) [CommRing T] [IsDomain T] [IsLocalRing T] [IsNoetherianRing T],
    IsAdicComplete (maximalIdeal T) T → ∀ d : ℕ, 2 ≤ d → ringKrullDim T = d →
    ∀ y : Fin d → T, (Ideal.span (Set.range y)).radical = maximalIdeal T →
    ∃ (B : Type) (_ : CommRing B) (g : T →+* B),
      let L := List.ofFn (g ∘ y)
      (1 : B) ∉ Ideal.ofList L ∧
      ∀ (a : B) (A D : List B), (a :: (A ++ D)).Perm L →
        ∀ t : ℕ, IsWeaklyRegular B ((A.map (· ^ (t + 1)) ++ D) ++ [a])

lemma peel {B : Type} [CommRing B] (L : List B) (proper : (1 : B) ∉ Ideal.ofList L)
    (reg : ∀ (a : B) (A D : List B), (a :: (A ++ D)).Perm L →
      ∀ t : ℕ, IsWeaklyRegular B ((A.map (· ^ (t + 1)) ++ D) ++ [a]))
    (t : ℕ) (A : List B) :
    ∀ D : List B, (A ++ D).Perm L →
      A.prod ^ t ∉ Ideal.ofList (A.map (· ^ (t + 1))) ⊔ Ideal.ofList D := by
  induction A with
  | nil =>
    intro D perm bad
    have incl : Ideal.ofList D ≤ Ideal.ofList L := by
      apply Ideal.span_mono
      intro z hz
      exact perm.subset (by simpa using hz)
    apply proper
    apply incl
    simpa [Ideal.ofList_nil] using bad
  | cons a A ih =>
    intro D perm bad
    let J := Ideal.ofList (A.map (· ^ (t + 1)) ++ D)
    have h : (a * A.prod) ^ t ∈ Ideal.span {a ^ (t+1)} ⊔ J := by
      unfold J
      rw [Ideal.ofList_append, ← sup_assoc, ← Ideal.ofList_cons]
      simpa using bad
    obtain ⟨u,hu,z,hz,e⟩ := Submodule.mem_sup.mp h
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton'.mp hu
    have left : a ^ t * (A.prod ^ t - r * a) ∈ J := by
      have eq : a ^ t * (A.prod ^ t - r * a) = z := by
        rw [← sub_eq_iff_eq_add'.mpr e.symm, mul_pow]
        ring
      exact eq.symm ▸ hz
    have cancel := OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R1.regular_mod
      _ a t (reg a A D perm t) _ left
    apply ih (a :: D) (List.perm_middle.trans perm)
    rw [Ideal.ofList_append] at cancel
    rw [Ideal.ofList_cons]
    have larger : Ideal.ofList (A.map (· ^ (t+1))) ⊔ Ideal.ofList D ≤
        Ideal.ofList (A.map (· ^ (t+1))) ⊔ (Ideal.span {a} ⊔ Ideal.ofList D) :=
      sup_le_sup_left le_sup_right _
    have add := Ideal.add_mem _ (larger cancel) (Ideal.mem_sup_right
      (Ideal.mem_sup_left (Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self a))))
    simpa using add

theorem main : H1 → H2 → OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R1.H2 := by
  intro model big R _ _ _ d hd dim x hx _ hm t bad
  obtain ⟨T, tr, td, tl, tn, f, hc, ht, hy⟩ := model R d hd dim x hx hm
  obtain ⟨B, br, g, proper, reg⟩ := big T hc d hd ht (f ∘ x) hy
  let φ := g.comp f
  let z : Fin d → B := φ ∘ x
  have no := peel (List.ofFn z) proper reg t (List.ofFn z) [] (by simp)
  rw [List.prod_ofFn, Ideal.ofList_nil, sup_bot_eq, List.map_ofFn] at no
  apply no
  have pulled := Ideal.mem_map_of_mem φ bad
  rw [map_pow, map_prod, Ideal.map_span] at pulled
  have incl : Ideal.span (φ '' Set.range (fun i => x i ^ (t + 1))) ≤
      Ideal.ofList (List.ofFn ((· ^ (t + 1)) ∘ z)) := by
    apply Ideal.span_mono
    rintro _ ⟨_, ⟨i,rfl⟩,rfl⟩
    rw [map_pow]
    change φ (x i) ^ (t+1) ∈ List.ofFn ((· ^ (t+1)) ∘ z)
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  exact incl pulled

end OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R1_H2_R1
