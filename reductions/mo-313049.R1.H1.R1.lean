import OMAReductions.R_mo_313049_R1

/-! Evaluation at a vertex gives a common integral retraction. -/
-- Credit: @qixingyiguan
namespace OMA.R_mo_313049_R1_H1_R1

open OMA.S_mo_313049 Topology

private theorem emptyClasses {Y : Type} [TopologicalSpace Y] (hs : ¬ Nonempty (Simplex Y 0))
    (d : ℕ) (a b : Cochain Y ℚ d) : Cohomologous a b := by
  have eq : a = b := by
    funext t
    exact (hs ⟨restrictSimplex t (m := 0) (fun _ => 0)⟩).elim
  subst b
  cases d with
  | zero => exact rfl
  | succ d =>
    refine ⟨0, ?_⟩
    funext t
    exact (hs ⟨restrictSimplex t (m := 0) (fun _ => 0)⟩).elim

private theorem integralSpan {V : Type} [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] ℚ) (T : Set V) (ht : ∀ x ∈ T, ∃ z : ℤ, f x = z)
    (v : V) (hv : v ∈ Submodule.span ℤ T) : ∃ z : ℤ, f v = z := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact ht x hx
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ix iy =>
    obtain ⟨a,ha⟩ := ix
    obtain ⟨b,hb⟩ := iy
    exact ⟨a+b, by rw [map_add,ha,hb,Int.cast_add]⟩
  | smul m x _ ix =>
    obtain ⟨a,ha⟩ := ix
    exact ⟨m*a, by rw [map_zsmul,ha,Int.cast_mul,zsmul_eq_mul]⟩

/-- Pointwise rank integrality and the class of the trivial line, independently of
any choice of linear representatives or of the two lattices. -/
def H1 : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] (s : Simplex Y 0),
    (∀ b : EvenCochains Y, IsBundleCharacter b → ∃ z : ℤ, b 0 s = z) ∧
    ∃ c : EvenCochains Y, IsCocycle c ∧
      ∀ b : EvenCochains Y, IsCocycle b → (∀ k, Cohomologous (c k) (b k)) →
        IsIntegralClass b ∧ IsBundleCharacter b ∧ b 0 s = 1

/-- Realize pairs with the prescribed splitting, including the zero space. -/
def H2 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (H K : Submodule ℤ V), FullLattice H → FullLattice K →
    (Subsingleton V ∨ CommonSummand H K) → Realizable H K

theorem main : H1 → H2 → OMA.R_mo_313049_R1.H1 := by
  intro h1 h2 V _ _ _ H K _ hH hK
  refine ⟨?_,h2 V H K hH hK⟩
  rintro ⟨X,tx,sep,cw,fin,e,hc,hrep,hi,hk⟩
  by_cases hs : Nonempty (Simplex (X × Circle) 0)
  · right
    obtain ⟨s⟩ := hs
    obtain ⟨hint,c,hcoc,hline⟩ := h1 (X × Circle) s
    obtain ⟨u,hu,_⟩ := hrep c hcoc
    obtain ⟨iu,bu,one⟩ := hline (e u) (hc u) hu
    let f : V →ₗ[ℚ] ℚ :=
      { toFun := fun v => e v 0 s
        map_add' := by intro a b; rw [map_add]; rfl
        map_smul' := by intro a b; rw [map_smul]; rfl }
    refine ⟨u,f,(hi u).mpr iu,?_,one,?_⟩
    · rw [hk]
      exact Submodule.subset_span bu
    · intro v hv
      rcases hv with hv | hv
      · obtain ⟨a,_,ha⟩ := (hi v).mp hv 0
        change e v 0 = (fun t => (a t : ℚ)) at ha
        exact ⟨a s,congrFun ha s⟩
      · rw [hk] at hv
        exact integralSpan f _ (fun x hx => hint (e x) hx) v hv
  · left
    constructor
    intro v w
    exact (hrep (e v) (hc v)).unique
      (fun k => emptyClasses hs _ _ _) (fun k => emptyClasses hs _ _ _)

end OMA.R_mo_313049_R1_H1_R1
