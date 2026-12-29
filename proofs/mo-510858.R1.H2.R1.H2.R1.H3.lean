import OMAReductions.R_mo_510858_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_510858_R1_H2_R1_H2_R1_H3

open Filter SimpleGraph
open scoped commutatorElement DirectSum
open OMA.S_mo_510858 (latticeDistance QuasiIsometricToLattice)

private def cayleyGraph {Γ : Type} [Group Γ] (S : Finset Γ) : SimpleGraph Γ where
  Adj g h := g ≠ h ∧ (g⁻¹ * h ∈ S ∨ h⁻¹ * g ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def QuasiIsometric {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ (f : V → W) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
    (∀ x y : V, (G.dist x y : ℝ) / A - B ≤ (H.dist (f x) (f y) : ℝ) ∧
      (H.dist (f x) (f y) : ℝ) ≤ A * (G.dist x y : ℝ) + B) ∧
    (∀ w : W, ∃ x : V, (H.dist (f x) w : ℝ) ≤ B)

/-! Section 1: Cayley graph basics -/

section CayleyBasics

variable {Γ : Type} [Group Γ] (S : Finset Γ)

private theorem fg_iff_finset (G : Type*) [Group G] :
    Group.FG G ↔ ∃ T : Finset G, Subgroup.closure (T : Set G) = ⊤ := by
  classical
  rw [Group.fg_iff]
  constructor
  · rintro ⟨s, hcl, hs⟩
    exact ⟨hs.toFinset, by simpa only [Set.Finite.coe_toFinset] using hcl⟩
  · rintro ⟨T, hcl⟩
    exact ⟨(T : Set G), hcl, T.finite_toSet⟩

private def cayleyLeftMulIso (a : Γ) : cayleyGraph S ≃g cayleyGraph S where
  toFun g := a * g
  invFun g := a⁻¹ * g
  left_inv g := by simp
  right_inv g := by simp
  map_rel_iff' := by
    intro x y
    change (a * x ≠ a * y ∧ ((a * x)⁻¹ * (a * y) ∈ S ∨ (a * y)⁻¹ * (a * x) ∈ S)) ↔
           (x ≠ y ∧ (x⁻¹ * y ∈ S ∨ y⁻¹ * x ∈ S))
    simp [mul_assoc]

private theorem iso_dist_eq {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (hc : G.Connected) (e : G ≃g H) (x y : V) : H.dist (e x) (e y) = G.dist x y := by
  have hle : ∀ {A B : Type} {GA : SimpleGraph A} {GB : SimpleGraph B}
      (f : GA →g GB), GA.Connected → ∀ u v : A, GB.dist (f u) (f v) ≤ GA.dist u v := by
    intro A B GA GB f hA u v
    obtain ⟨p, hp⟩ := hA.exists_walk_length_eq_dist u v
    simpa only [Walk.length_map, hp] using GB.dist_le (p.map f)
  apply le_antisymm (hle e.toHom hc x y)
  simpa using hle e.symm.toHom (e.connected_iff.mp hc) (e x) (e y)

private theorem cayley_dist_leftMul (hc : (cayleyGraph S).Connected) (a x y : Γ) :
    (cayleyGraph S).dist (a * x) (a * y) = (cayleyGraph S).dist x y :=
  iso_dist_eq hc (cayleyLeftMulIso S a) x y

private theorem cayley_dist_eq_one (hc : (cayleyGraph S).Connected) (x y : Γ) :
    (cayleyGraph S).dist x y = (cayleyGraph S).dist 1 (x⁻¹ * y) := by
  have h := cayley_dist_leftMul S hc x⁻¹ x y
  simpa using h.symm

private theorem cayley_dist_inv (hc : (cayleyGraph S).Connected) (x : Γ) :
    (cayleyGraph S).dist 1 x⁻¹ = (cayleyGraph S).dist 1 x := by
  rw [SimpleGraph.dist_comm, cayley_dist_eq_one S hc]
  simp

private theorem cayley_dist_mul_le (hc : (cayleyGraph S).Connected) (x y : Γ) :
    (cayleyGraph S).dist 1 (x * y) ≤ (cayleyGraph S).dist 1 x + (cayleyGraph S).dist 1 y := by
  have htri : (cayleyGraph S).dist 1 (x * y) ≤
      (cayleyGraph S).dist 1 x + (cayleyGraph S).dist x (x * y) := hc.dist_triangle
  have h2 : (cayleyGraph S).dist x (x * y) = (cayleyGraph S).dist 1 y := by
    rw [cayley_dist_eq_one S hc x (x * y)]; simp
  omega

private theorem cayley_dist_pow_le (hc : (cayleyGraph S).Connected) (x : Γ) (n : ℕ) :
    (cayleyGraph S).dist 1 (x ^ n) ≤ n * (cayleyGraph S).dist 1 x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (cayley_dist_mul_le S hc (x ^ n) x).trans (Nat.add_le_add_right ih _)

private theorem cayley_dist_zpow_le (hc : (cayleyGraph S).Connected) (x : Γ) (n : ℤ) :
    (cayleyGraph S).dist 1 (x ^ n) ≤ n.natAbs * (cayleyGraph S).dist 1 x := by
  cases n with
  | ofNat k =>
    simpa using cayley_dist_pow_le S hc x k
  | negSucc k =>
    rw [zpow_negSucc, Int.natAbs_negSucc, cayley_dist_inv S hc]
    exact cayley_dist_pow_le S hc x (k + 1)

private theorem cayley_dist_list_prod_le {ι : Type*} (hc : (cayleyGraph S).Connected)
    (l : List ι) (f : ι → Γ) :
    (cayleyGraph S).dist 1 (l.map f).prod ≤ (l.map fun i => (cayleyGraph S).dist 1 (f i)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (cayley_dist_mul_le S hc (f a) (t.map f).prod).trans (Nat.add_le_add_left ih _)

private theorem cayley_connected (hgen : Subgroup.closure (S : Set Γ) = ⊤) :
    (cayleyGraph S).Connected := by
  have hreach : ∀ g : Γ, (cayleyGraph S).Reachable 1 g := by
    intro g
    have hg : g ∈ Subgroup.closure (S : Set Γ) := by rw [hgen]; trivial
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · intro s hs
      by_cases h1 : s = 1
      · subst h1; exact SimpleGraph.Reachable.refl 1
      · have hadj : (cayleyGraph S).Adj 1 s := ⟨Ne.symm h1, Or.inl (by simpa using hs)⟩
        exact hadj.reachable
    · exact SimpleGraph.Reachable.refl 1
    · intro x y _ _ hx hy
      have hmap : (cayleyGraph S).Reachable (x * 1) (x * y) :=
        hy.map (cayleyLeftMulIso S x).toHom
      rw [mul_one] at hmap
      exact hx.trans hmap
    · intro x _ hx
      have hmap : (cayleyGraph S).Reachable (x⁻¹ * 1) (x⁻¹ * x) :=
        hx.map (cayleyLeftMulIso S x⁻¹).toHom
      rw [mul_one, inv_mul_cancel] at hmap
      exact hmap.symm
  refine ⟨fun x y => (hreach x).symm.trans (hreach y)⟩

private theorem cayley_neighborSet_finite (g : Γ) :
    ((cayleyGraph S).neighborSet g).Finite := by
  classical
  have hsub : (cayleyGraph S).neighborSet g ⊆
      ((S.image (fun s => g * s) ∪ S.image (fun s => g * s⁻¹) : Finset Γ) : Set Γ) := by
    intro h hh
    have hh' : g ≠ h ∧ (g⁻¹ * h ∈ S ∨ h⁻¹ * g ∈ S) := hh
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
    rcases hh'.2 with hm | hm
    · exact Or.inl ⟨g⁻¹ * h, hm, by group⟩
    · exact Or.inr ⟨h⁻¹ * g, hm, by group⟩
  exact (Finset.finite_toSet _).subset hsub

private theorem cayley_ball_finite (hc : (cayleyGraph S).Connected) (g : Γ) (r : ℕ) :
    ({x : Γ | (cayleyGraph S).dist g x ≤ r} : Set Γ).Finite := by
  induction r generalizing g with
  | zero =>
    have hEq : ({x : Γ | (cayleyGraph S).dist g x ≤ 0} : Set Γ) = {g} := by
      ext x
      simp only [Set.mem_ofPred_eq, Nat.le_zero, Set.mem_singleton_iff]
      rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
      simp [hc g x, eq_comm]
    rw [hEq]
    exact Set.finite_singleton g
  | succ r ih =>
    have hsub : ({x : Γ | (cayleyGraph S).dist g x ≤ r + 1} : Set Γ) ⊆
        {x : Γ | (cayleyGraph S).dist g x ≤ r} ∪
        ⋃ y ∈ {x : Γ | (cayleyGraph S).dist g x ≤ r}, (cayleyGraph S).neighborSet y := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      by_cases hr : (cayleyGraph S).dist g x ≤ r
      · exact Or.inl hr
      · have hEq : (cayleyGraph S).dist g x = r + 1 := by omega
        obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist g x
        rw [hEq] at hp
        let q := p.reverse
        have hq_len : q.length = r + 1 := by simp [q, hp]
        cases hq : q with
        | nil => simp [hq] at hq_len
        | @cons _ y _ hadj' q' =>
          have hq'_len : q'.length = r := by
            simp only [hq, Walk.length_cons] at hq_len
            omega
          have hdy : (cayleyGraph S).dist g y ≤ r := by
            rw [SimpleGraph.dist_comm]
            exact ((cayleyGraph S).dist_le q').trans_eq hq'_len
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨y, hdy, hadj'.symm⟩)
    exact ((ih g).union ((ih g).biUnion fun y _ => cayley_neighborSet_finite S y)).subset hsub

private theorem cayley_ball_ncard_eq (hc : (cayleyGraph S).Connected) (g : Γ) (r : ℕ) :
    ({x : Γ | (cayleyGraph S).dist g x ≤ r} : Set Γ).ncard =
    ({x : Γ | (cayleyGraph S).dist 1 x ≤ r} : Set Γ).ncard := by
  have himg : (fun x => g * x) '' {x : Γ | (cayleyGraph S).dist 1 x ≤ r} =
      {x : Γ | (cayleyGraph S).dist g x ≤ r} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have heq : (cayleyGraph S).dist g (g * x) = (cayleyGraph S).dist 1 x := by
        simpa [mul_one] using cayley_dist_leftMul S hc g 1 x
      rw [heq]; exact hx
    · intro hy
      refine ⟨g⁻¹ * y, ?_, by group⟩
      simpa [cayley_dist_eq_one S hc] using hy
  rw [← himg, Set.ncard_image_of_injective _ (mul_right_injective g)]

end CayleyBasics

/-! Section 2: Quasi-isometries, growth transport, and finite-index subgroups -/

section QIBasics

private theorem latticeDistance_triangle {k : ℕ} (a b c : Fin k → ℤ) :
    latticeDistance a c ≤ latticeDistance a b + latticeDistance b c := by
  unfold latticeDistance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : (a i - c i).natAbs ≤ (a i - b i).natAbs + (b i - c i).natAbs := by
    have : a i - c i = (a i - b i) + (b i - c i) := by ring
    rw [this]
    exact Int.natAbs_add_le _ _
  exact_mod_cast h

private theorem qi_trans {U V W : Type} {G : SimpleGraph U} {H : SimpleGraph V}
    {K : SimpleGraph W} (hK : K.Connected)
    (h1 : QuasiIsometric G H) (h2 : QuasiIsometric H K) :
    QuasiIsometric G K := by
  rcases h1 with ⟨f1, A1, B1, hA1, hB1, hd1, hs1⟩
  rcases h2 with ⟨f2, A2, B2, hA2, hB2, hd2, hs2⟩
  have hA1_pos : 0 < A1 := by linarith
  have hA2_pos : 0 < A2 := by linarith
  refine ⟨fun u => f2 (f1 u), A1 * A2, A2 * B1 + 2 * B2 + B1 / A2,
    by nlinarith, by positivity, ?_, ?_⟩
  · intro x y
    dsimp only
    have h1xy := hd1 x y
    have h2xy := hd2 (f1 x) (f1 y)
    constructor
    · have hdiv : ((G.dist x y : ℝ) / A1 - B1) / A2 ≤ (H.dist (f1 x) (f1 y) : ℝ) / A2 :=
        div_le_div_of_nonneg_right h1xy.1 hA2_pos.le
      have hdiv2 : ((G.dist x y : ℝ) / A1 - B1) / A2 =
          (G.dist x y : ℝ) / (A1 * A2) - B1 / A2 := by
        rw [sub_div, div_div]
      have hA2B1 : 0 ≤ A2 * B1 := by positivity
      linarith
    · have hmul : A2 * (H.dist (f1 x) (f1 y) : ℝ) ≤ A2 * (A1 * (G.dist x y : ℝ) + B1) :=
        mul_le_mul_of_nonneg_left h1xy.2 hA2_pos.le
      have hB1div : 0 ≤ B1 / A2 := by positivity
      linarith
  · intro w
    obtain ⟨v, hv⟩ := hs2 w
    obtain ⟨u, hu⟩ := hs1 v
    refine ⟨u, ?_⟩
    dsimp only
    have htri : (K.dist (f2 (f1 u)) w : ℝ) ≤
        (K.dist (f2 (f1 u)) (f2 v) : ℝ) + (K.dist (f2 v) w : ℝ) := by
      exact_mod_cast hK.dist_triangle
    have h2uv := (hd2 (f1 u) v).2
    have hmul : A2 * (H.dist (f1 u) v : ℝ) ≤ A2 * B1 :=
      mul_le_mul_of_nonneg_left hu hA2_pos.le
    have hB1div : 0 ≤ B1 / A2 := by positivity
    linarith

private theorem qi_comp_lattice {U V : Type} {G : SimpleGraph U} {H : SimpleGraph V} {k : ℕ}
    (h1 : QuasiIsometric G H) (h2 : QuasiIsometricToLattice H k) :
    QuasiIsometricToLattice G k := by
  rcases h1 with ⟨f1, A1, B1, hA1, hB1, hd1, hs1⟩
  rcases h2 with ⟨f2, A2, B2, hA2, hB2, hd2, hs2⟩
  have hA1_pos : 0 < A1 := by linarith
  have hA2_pos : 0 < A2 := by linarith
  refine ⟨fun u => f2 (f1 u), A1 * A2, A2 * B1 + 2 * B2 + B1 / A2,
    by nlinarith, by positivity, ?_, ?_⟩
  · intro x y
    dsimp only
    have h1xy := hd1 x y
    have h2xy := hd2 (f1 x) (f1 y)
    constructor
    · have hdiv : ((G.dist x y : ℝ) / A1 - B1) / A2 ≤ (H.dist (f1 x) (f1 y) : ℝ) / A2 :=
        div_le_div_of_nonneg_right h1xy.1 hA2_pos.le
      have hdiv2 : ((G.dist x y : ℝ) / A1 - B1) / A2 =
          (G.dist x y : ℝ) / (A1 * A2) - B1 / A2 := by
        rw [sub_div, div_div]
      have hA2B1 : 0 ≤ A2 * B1 := by positivity
      linarith
    · have hmul : A2 * (H.dist (f1 x) (f1 y) : ℝ) ≤ A2 * (A1 * (G.dist x y : ℝ) + B1) :=
        mul_le_mul_of_nonneg_left h1xy.2 hA2_pos.le
      have hB1div : 0 ≤ B1 / A2 := by positivity
      linarith
  · intro z
    obtain ⟨v, hv⟩ := hs2 z
    obtain ⟨u, hu⟩ := hs1 v
    refine ⟨u, ?_⟩
    dsimp only
    have htri := latticeDistance_triangle (f2 (f1 u)) (f2 v) z
    have h2uv := (hd2 (f1 u) v).2
    have hmul : A2 * (H.dist (f1 u) v : ℝ) ≤ A2 * B1 :=
      mul_le_mul_of_nonneg_left hu hA2_pos.le
    have hB1div : 0 ≤ B1 / A2 := by positivity
    linarith

private theorem ball_finite_of_locallyFinite {V : Type} (G : SimpleGraph V) [G.LocallyFinite]
    (hc : G.Connected) (v : V) (r : ℕ) :
    ({x : V | G.dist v x ≤ r} : Set V).Finite := by
  induction r generalizing v with
  | zero =>
    have hEq : ({x : V | G.dist v x ≤ 0} : Set V) = {v} := by
      ext x
      simp only [Set.mem_ofPred_eq, Nat.le_zero, Set.mem_singleton_iff]
      rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
      simp [hc v x, eq_comm]
    rw [hEq]
    exact Set.finite_singleton v
  | succ r ih =>
    have hsub : ({x : V | G.dist v x ≤ r + 1} : Set V) ⊆
        {x : V | G.dist v x ≤ r} ∪
        ⋃ y ∈ {x : V | G.dist v x ≤ r}, G.neighborSet y := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      by_cases hr : G.dist v x ≤ r
      · exact Or.inl hr
      · have hEq : G.dist v x = r + 1 := by omega
        obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v x
        rw [hEq] at hp
        let q := p.reverse
        have hq_len : q.length = r + 1 := by simp [q, hp]
        cases hq : q with
        | nil => simp [hq] at hq_len
        | @cons _ y _ hadj' q' =>
          have hq'_len : q'.length = r := by
            simp only [hq, Walk.length_cons] at hq_len
            omega
          have hdy : G.dist v y ≤ r := by
            rw [SimpleGraph.dist_comm]
            exact (G.dist_le q').trans_eq hq'_len
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨y, hdy, hadj'.symm⟩)
    exact ((ih v).union ((ih v).biUnion fun y _ => Set.toFinite (G.neighborSet y))).subset hsub

private theorem infinite_of_qi {V W : Type} [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    {H : SimpleGraph W} (hc : G.Connected) (hqi : QuasiIsometric G H) : Infinite W := by
  classical
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  letI : Fintype W := Fintype.ofFinite W
  rcases hqi with ⟨f, A, B, hA, hB, hd, _⟩
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  let M : ℕ := (Finset.univ : Finset W).sup (fun w => H.dist (f v) w)
  let R : ℕ := Nat.ceil (A * ((M : ℝ) + B))
  have hsub : (Set.univ : Set V) ⊆ {x : V | G.dist v x ≤ R} := by
    intro x _
    simp only [Set.mem_ofPred_eq]
    have h1 := (hd v x).1
    have h2 : H.dist (f v) (f x) ≤ M := Finset.le_sup (f := fun w => H.dist (f v) w) (Finset.mem_univ _)
    have h2R : (H.dist (f v) (f x) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2
    have hApos : 0 < A := by linarith
    have h3 : (G.dist v x : ℝ) ≤ A * ((M : ℝ) + B) := by
      have : (G.dist v x : ℝ) / A ≤ (M : ℝ) + B := by linarith
      exact (div_le_iff₀ hApos).mp this |>.trans (by rw [mul_comm])
    have h4 : (G.dist v x : ℝ) ≤ (R : ℝ) := h3.trans (Nat.le_ceil _)
    exact_mod_cast h4
  have hVfin : (Set.univ : Set V).Finite := (ball_finite_of_locallyFinite G hc v R).subset hsub
  have : Finite V := Set.finite_univ_iff.mp hVfin
  exact not_finite V

private theorem subquartic_transport {V Γ : Type} [Group Γ] {G : SimpleGraph V} [G.LocallyFinite]
    (v : V) (hc : G.Connected) (S : Finset Γ) (hgen : Subgroup.closure (S : Set Γ) = ⊤)
    (hqi : QuasiIsometric G (cayleyGraph S))
    (hvol : ∀ c₀ : ℝ, 0 < c₀ → ∃ r : ℕ, 1 ≤ r ∧
      (({x : V | G.dist v x ≤ r} : Set V).ncard : ℝ) < c₀ * (r : ℝ) ^ (4 : ℕ)) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, 1 ≤ R ∧
      (({x : Γ | (cayleyGraph S).dist 1 x ≤ R} : Set Γ).ncard : ℝ) < ε * (R : ℝ) ^ (4 : ℕ) := by
  classical
  have hH := cayley_connected S hgen
  rcases hqi with ⟨f, A, B, hA, hB, hd, hs⟩
  have hApos : 0 < A := by linarith
  let bB : ℕ := Nat.floor B
  let CB : ℕ := ({w : Γ | (cayleyGraph S).dist 1 w ≤ bB} : Set Γ).ncard
  have hCB_pos : 0 < (CB : ℝ) := by
    have h1mem : (1 : Γ) ∈ ({w : Γ | (cayleyGraph S).dist 1 w ≤ bB} : Set Γ) := by simp
    have hpos : 0 < CB := (Set.ncard_pos (cayley_ball_finite S hH 1 bB)).mpr ⟨1, h1mem⟩
    exact_mod_cast hpos
  intro ε hε
  let M : ℝ := 8 * A * (B + 1)
  have hMpos : 0 < M := by positivity
  let c₀ : ℝ := min (ε / ((CB : ℝ) * (3 * A) ^ (4 : ℕ))) (1 / M ^ (4 : ℕ))
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  obtain ⟨r, hr1, hlt⟩ := hvol c₀ hc₀_pos
  have hball_ge_one : (1 : ℝ) ≤ (({x : V | G.dist v x ≤ r} : Set V).ncard : ℝ) := by
    have hvm : v ∈ ({x : V | G.dist v x ≤ r} : Set V) := by simp
    have hpos : 1 ≤ ({x : V | G.dist v x ≤ r} : Set V).ncard :=
      (Set.ncard_pos (ball_finite_of_locallyFinite G hc v r)).mpr ⟨v, hvm⟩
    exact_mod_cast hpos
  have hr4_gt : (1 : ℝ) < (1 / M ^ (4 : ℕ)) * (r : ℝ) ^ (4 : ℕ) := by
    have hc1 : c₀ ≤ 1 / M ^ (4 : ℕ) := min_le_right _ _
    calc (1 : ℝ) ≤ _ := hball_ge_one
      _ < c₀ * (r : ℝ) ^ (4 : ℕ) := hlt
      _ ≤ (1 / M ^ (4 : ℕ)) * (r : ℝ) ^ (4 : ℕ) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
  have hr_gt_M : M < (r : ℝ) := by
    by_contra hle
    have hle' : (r : ℝ) ≤ M := not_lt.mp hle
    have hrnonneg : (0 : ℝ) ≤ (r : ℝ) := by positivity
    have hpow : (r : ℝ) ^ (4 : ℕ) ≤ M ^ (4 : ℕ) := pow_le_pow_left₀ hrnonneg hle' 4
    have hdiv : (1 / M ^ (4 : ℕ)) * (r : ℝ) ^ (4 : ℕ) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      simpa using hpow
    linarith
  let R : ℕ := Nat.floor ((r : ℝ) / (2 * A))
  have hR_ge_4 : (4 : ℝ) ≤ (r : ℝ) / (2 * A) := by
    rw [le_div_iff₀ (by positivity)]
    dsimp [M] at hr_gt_M
    nlinarith
  have hR_ge_4_nat : 4 ≤ R := Nat.le_floor hR_ge_4
  have hR_pos_nat : 1 ≤ R := by omega
  have hR_le : (R : ℝ) ≤ (r : ℝ) / (2 * A) := Nat.floor_le (by positivity)
  have hR_gt : (r : ℝ) / (2 * A) - 1 < (R : ℝ) := Nat.sub_one_lt_floor _
  have hr_le_3AR : (r : ℝ) ≤ 3 * A * (R : ℝ) := by
    have h1 : (r : ℝ) / (2 * A) ≤ (R : ℝ) + 1 := by linarith
    have h2 : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_4_nat
    have h3 : (r : ℝ) ≤ ((R : ℝ) + 1) * (2 * A) := (div_le_iff₀ (by positivity)).mp h1
    nlinarith
  have hcover : ({w : Γ | (cayleyGraph S).dist (f v) w ≤ R} : Set Γ) ⊆
      ⋃ x ∈ ({x : V | G.dist v x ≤ r} : Set V),
        {w : Γ | (cayleyGraph S).dist (f x) w ≤ bB} := by
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    obtain ⟨x, hx⟩ := hs w
    have hxw_nat : (cayleyGraph S).dist (f x) w ≤ bB := Nat.le_floor hx
    have hfx_fv : ((cayleyGraph S).dist (f v) (f x) : ℝ) ≤ (R : ℝ) + B := by
      have htri : (cayleyGraph S).dist (f v) (f x) ≤
          (cayleyGraph S).dist (f v) w + (cayleyGraph S).dist w (f x) := hH.dist_triangle
      rw [SimpleGraph.dist_comm (G := cayleyGraph S) (u := w) (v := f x)] at htri
      have htriR : ((cayleyGraph S).dist (f v) (f x) : ℝ) ≤
          ((cayleyGraph S).dist (f v) w : ℝ) + ((cayleyGraph S).dist (f x) w : ℝ) := by
        exact_mod_cast htri
      have hwR : ((cayleyGraph S).dist (f v) w : ℝ) ≤ (R : ℝ) := by exact_mod_cast hw
      linarith
    have hgx : (G.dist v x : ℝ) ≤ (r : ℝ) := by
      have hlo := (hd v x).1
      have hdiv : (G.dist v x : ℝ) / A ≤ (R : ℝ) + 2 * B := by linarith
      have hmul : (G.dist v x : ℝ) ≤ A * ((R : ℝ) + 2 * B) := by
        have := (div_le_iff₀ hApos).mp hdiv
        linarith
      have hAR : A * (R : ℝ) ≤ (r : ℝ) / 2 := by
        have := mul_le_mul_of_nonneg_left hR_le hApos.le
        have heq : A * ((r : ℝ) / (2 * A)) = (r : ℝ) / 2 := by field_simp
        linarith
      have h2AB : 2 * A * B < (r : ℝ) / 2 := by
        dsimp [M] at hr_gt_M
        nlinarith
      linarith
    have hgx_nat : G.dist v x ≤ r := by exact_mod_cast hgx
    exact Set.mem_iUnion₂.mpr ⟨x, hgx_nat, hxw_nat⟩
  have hfinG : ({x : V | G.dist v x ≤ r} : Set V).Finite :=
    ball_finite_of_locallyFinite G hc v r
  have hcard_le : ({w : Γ | (cayleyGraph S).dist (f v) w ≤ R} : Set Γ).ncard ≤
      ({x : V | G.dist v x ≤ r} : Set V).ncard * CB := by
    let F : Finset V := hfinG.toFinset
    have hF_eq : (F : Set V) = {x : V | G.dist v x ≤ r} := hfinG.coe_toFinset
    have hcovF : ({w : Γ | (cayleyGraph S).dist (f v) w ≤ R} : Set Γ) ⊆
        (F.biUnion (fun x => (cayley_ball_finite S hH (f x) bB).toFinset) : Set Γ) := by
      intro w hw
      have hmem := hcover hw
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
      rcases hmem with ⟨x, hx, hwx⟩
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨x, hfinG.mem_toFinset.mpr hx, hwx⟩
    have hle1 : ({w : Γ | (cayleyGraph S).dist (f v) w ≤ R} : Set Γ).ncard ≤
        (F.biUnion (fun x => (cayley_ball_finite S hH (f x) bB).toFinset)).card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hcovF (Finset.finite_toSet _)
    have hle2 : (F.biUnion (fun x => (cayley_ball_finite S hH (f x) bB).toFinset)).card ≤
        ∑ x ∈ F, ((cayley_ball_finite S hH (f x) bB).toFinset).card := Finset.card_biUnion_le
    have hsum : ∑ x ∈ F, ((cayley_ball_finite S hH (f x) bB).toFinset).card = F.card * CB := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      exact cayley_ball_ncard_eq S hH (f x) bB
    rw [← hF_eq, Set.ncard_coe_finset]
    exact hle1.trans (hle2.trans hsum.le)
  refine ⟨R, hR_pos_nat, ?_⟩
  rw [← cayley_ball_ncard_eq S hH (f v) R]
  have hcard_leR : (({w : Γ | (cayleyGraph S).dist (f v) w ≤ R} : Set Γ).ncard : ℝ) ≤
      (({x : V | G.dist v x ≤ r} : Set V).ncard : ℝ) * (CB : ℝ) := by
    exact_mod_cast hcard_le
  have hc2 : c₀ ≤ ε / ((CB : ℝ) * (3 * A) ^ (4 : ℕ)) := min_le_left _ _
  have hpowR : (r : ℝ) ^ (4 : ℕ) ≤ (3 * A) ^ (4 : ℕ) * (R : ℝ) ^ (4 : ℕ) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hr_le_3AR 4
  calc (({w : Γ | (cayleyGraph S).dist (f v) w ≤ R} : Set Γ).ncard : ℝ)
      ≤ (({x : V | G.dist v x ≤ r} : Set V).ncard : ℝ) * (CB : ℝ) := hcard_leR
    _ < (c₀ * (r : ℝ) ^ (4 : ℕ)) * (CB : ℝ) := mul_lt_mul_of_pos_right hlt hCB_pos
    _ ≤ (ε / ((CB : ℝ) * (3 * A) ^ (4 : ℕ)) * ((3 * A) ^ (4 : ℕ) * (R : ℝ) ^ (4 : ℕ))) * (CB : ℝ) := by
        have h1 : c₀ * (r : ℝ) ^ (4 : ℕ) ≤
            (ε / ((CB : ℝ) * (3 * A) ^ (4 : ℕ))) * ((3 * A) ^ (4 : ℕ) * (R : ℝ) ^ (4 : ℕ)) :=
          mul_le_mul hc2 hpowR (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h1 hCB_pos.le
    _ = ε * (R : ℝ) ^ (4 : ℕ) := by
        have hne1 : (CB : ℝ) ≠ 0 := hCB_pos.ne'
        have hne2 : (3 * A) ^ (4 : ℕ) ≠ 0 := by positivity
        field_simp

private theorem qi_finiteIndex_subgroup {Γ : Type} [Group Γ] (S : Finset Γ)
    (hgenS : Subgroup.closure (S : Set Γ) = ⊤)
    (N : Subgroup Γ) [N.FiniteIndex] (T : Finset N)
    (hgenT : Subgroup.closure (T : Set N) = ⊤) :
    QuasiIsometric (cayleyGraph S) (cayleyGraph T) := by
  classical
  have hHS := cayley_connected S hgenS
  have hHT := cayley_connected T hgenT
  have : Finite (Γ ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  letI : Fintype (Γ ⧸ N) := Fintype.ofFinite (Γ ⧸ N)
  let q : Γ → Γ := fun g => Quotient.out (QuotientGroup.mk g⁻¹ : Γ ⧸ N)
  have hgq : ∀ g : Γ, g * q g ∈ N := by
    intro g
    have heq : (QuotientGroup.mk (q g) : Γ ⧸ N) = QuotientGroup.mk g⁻¹ :=
      Quotient.out_eq (QuotientGroup.mk g⁻¹ : Γ ⧸ N)
    have hmem : (q g)⁻¹ * g⁻¹ ∈ N := QuotientGroup.eq.mp heq
    have hinv : ((q g)⁻¹ * g⁻¹)⁻¹ ∈ N := N.inv_mem hmem
    simpa [mul_inv_rev] using hinv
  let φ : Γ → N := fun g => ⟨g * q g, hgq g⟩
  let Qset : Finset Γ := Finset.univ.image (fun c : Γ ⧸ N => Quotient.out c)
  have hq_mem : ∀ g : Γ, q g ∈ Qset := fun g =>
    Finset.mem_image.mpr ⟨(QuotientGroup.mk g⁻¹ : Γ ⧸ N), Finset.mem_univ _, rfl⟩
  let Ssym : Finset Γ := S ∪ S.image (fun s => s⁻¹)
  let steps : Finset Γ := (Qset ×ˢ Ssym ×ˢ Qset).image (fun p => p.1⁻¹ * p.2.1 * p.2.2)
  let A1 : ℕ := steps.sup (fun x => if hx : x ∈ N then (cayleyGraph T).dist 1 ⟨x, hx⟩ else 0) + 1
  have hstep_le : ∀ x y : Γ, (cayleyGraph S).Adj x y → (cayleyGraph T).dist (φ x) (φ y) ≤ A1 := by
    intro x y hadj
    have hadj' : x ≠ y ∧ (x⁻¹ * y ∈ S ∨ y⁻¹ * x ∈ S) := hadj
    have hs : x⁻¹ * y ∈ Ssym := by
      rcases hadj'.2 with hm | hm
      · exact Finset.mem_union_left _ hm
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y⁻¹ * x, hm, by group⟩)
    have hdiff_val : ((φ x)⁻¹ * φ y : N).1 = (q x)⁻¹ * (x⁻¹ * y) * q y := by
      simp [φ, mul_assoc]
    have hdiff_mem : ((φ x)⁻¹ * φ y : N).1 ∈ steps := by
      rw [hdiff_val]
      refine Finset.mem_image.mpr ⟨(q x, x⁻¹ * y, q y), ?_, rfl⟩
      exact Finset.mem_product.mpr ⟨hq_mem x, Finset.mem_product.mpr ⟨hs, hq_mem y⟩⟩
    rw [cayley_dist_eq_one T hHT]
    have hsup := Finset.le_sup (f := fun z => if hz : z ∈ N then (cayleyGraph T).dist 1 ⟨z, hz⟩ else 0) hdiff_mem
    simp only [SetLike.coe_mem, dite_true, Subtype.coe_eta] at hsup
    omega
  have hwalk_upper_aux : ∀ {x y : Γ} (p : (cayleyGraph S).Walk x y),
      (cayleyGraph T).dist (φ x) (φ y) ≤ A1 * p.length := by
    intro x y p
    induction p with
    | nil => simp
    | @cons u v w hadj p ih =>
      simp only [Walk.length_cons, Nat.mul_add, Nat.mul_one]
      calc (cayleyGraph T).dist (φ u) (φ w)
          ≤ (cayleyGraph T).dist (φ u) (φ v) + (cayleyGraph T).dist (φ v) (φ w) := hHT.dist_triangle
        _ ≤ A1 + A1 * p.length := Nat.add_le_add (hstep_le u v hadj) ih
        _ = A1 * p.length + A1 := by ring
  have hwalk_upper : ∀ x y : Γ, (cayleyGraph T).dist (φ x) (φ y) ≤ A1 * (cayleyGraph S).dist x y := by
    intro x y
    obtain ⟨p, hp⟩ := hHS.exists_walk_length_eq_dist x y
    simpa only [hp] using hwalk_upper_aux p
  let A2 : ℕ := T.sup (fun t => (cayleyGraph S).dist 1 (t : Γ)) + 1
  have hN_step : ∀ u v : N, (cayleyGraph T).Adj u v → (cayleyGraph S).dist (u : Γ) (v : Γ) ≤ A2 := by
    intro u v hadj
    have hadj' : u ≠ v ∧ (u⁻¹ * v ∈ T ∨ v⁻¹ * u ∈ T) := hadj
    rw [cayley_dist_eq_one S hHS]
    rcases hadj'.2 with hm | hm
    · have hle := Finset.le_sup (f := fun t : N => (cayleyGraph S).dist 1 (t : Γ)) hm
      have heq : (u : Γ)⁻¹ * (v : Γ) = ((u⁻¹ * v : N) : Γ) := rfl
      rw [heq]; omega
    · have hle := Finset.le_sup (f := fun t : N => (cayleyGraph S).dist 1 (t : Γ)) hm
      have heq : (u : Γ)⁻¹ * (v : Γ) = (((v⁻¹ * u : N) : Γ))⁻¹ := by
        simp [mul_inv_rev]
      rw [heq, cayley_dist_inv S hHS]; omega
  have hwalk_lowerN_aux : ∀ {u v : N} (p : (cayleyGraph T).Walk u v),
      (cayleyGraph S).dist (u : Γ) (v : Γ) ≤ A2 * p.length := by
    intro u v p
    induction p with
    | nil => simp
    | @cons a b c hadj p ih =>
      simp only [Walk.length_cons, Nat.mul_add, Nat.mul_one]
      calc (cayleyGraph S).dist (a : Γ) (c : Γ)
          ≤ (cayleyGraph S).dist (a : Γ) (b : Γ) + (cayleyGraph S).dist (b : Γ) (c : Γ) := hHS.dist_triangle
        _ ≤ A2 + A2 * p.length := Nat.add_le_add (hN_step a b hadj) ih
        _ = A2 * p.length + A2 := by ring
  have hwalk_lowerN : ∀ u v : N, (cayleyGraph S).dist (u : Γ) (v : Γ) ≤ A2 * (cayleyGraph T).dist u v := by
    intro u v
    obtain ⟨p, hp⟩ := hHT.exists_walk_length_eq_dist u v
    simpa only [hp] using hwalk_lowerN_aux p
  let MQ : ℕ := Qset.sup (fun z => (cayleyGraph S).dist 1 z)
  have hdist_x_φx : ∀ x : Γ, (cayleyGraph S).dist x ((φ x : N) : Γ) ≤ MQ := by
    intro x
    rw [cayley_dist_eq_one S hHS]
    have heq : x⁻¹ * ((φ x : N) : Γ) = q x := by simp [φ]
    rw [heq]
    exact Finset.le_sup (f := fun z => (cayleyGraph S).dist 1 z) (hq_mem x)
  let A : ℝ := max (A1 : ℝ) (A2 : ℝ)
  have hA1_ge : (1 : ℝ) ≤ (A1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hA_ge : 1 ≤ A := le_trans hA1_ge (le_max_left _ _)
  let B : ℝ := 2 * (MQ : ℝ)
  refine ⟨φ, A, B, hA_ge, by positivity, ?_, ?_⟩
  · intro x y
    constructor
    · have htri : (cayleyGraph S).dist x y ≤
          (cayleyGraph S).dist x (φ x : Γ) + (cayleyGraph S).dist (φ x : Γ) (φ y : Γ) +
          (cayleyGraph S).dist (φ y : Γ) y := by
        calc (cayleyGraph S).dist x y
            ≤ (cayleyGraph S).dist x (φ y : Γ) + (cayleyGraph S).dist (φ y : Γ) y := hHS.dist_triangle
          _ ≤ (cayleyGraph S).dist x (φ x : Γ) + (cayleyGraph S).dist (φ x : Γ) (φ y : Γ) +
              (cayleyGraph S).dist (φ y : Γ) y := Nat.add_le_add_right hHS.dist_triangle _
      have htri2 : (cayleyGraph S).dist x y ≤ A2 * (cayleyGraph T).dist (φ x) (φ y) + 2 * MQ := by
        have h1 := hdist_x_φx x
        have h2 := hwalk_lowerN (φ x) (φ y)
        have h3 : (cayleyGraph S).dist (φ y : Γ) y ≤ MQ := by
          rw [SimpleGraph.dist_comm]; exact hdist_x_φx y
        omega
      have htriR : ((cayleyGraph S).dist x y : ℝ) ≤
          (A2 : ℝ) * ((cayleyGraph T).dist (φ x) (φ y) : ℝ) + B := by
        have hcast : ((cayleyGraph S).dist x y : ℝ) ≤
            ((A2 * (cayleyGraph T).dist (φ x) (φ y) + 2 * MQ : ℕ) : ℝ) := by exact_mod_cast htri2
        push_cast at hcast
        simpa [B] using hcast
      have hApos : 0 < A := by linarith
      have hA2_le_A : (A2 : ℝ) ≤ A := le_max_right _ _
      have hmul : (A2 : ℝ) * ((cayleyGraph T).dist (φ x) (φ y) : ℝ) ≤
          A * ((cayleyGraph T).dist (φ x) (φ y) : ℝ) :=
        mul_le_mul_of_nonneg_right hA2_le_A (Nat.cast_nonneg _)
      have hdiv : ((cayleyGraph S).dist x y : ℝ) / A ≤
          ((cayleyGraph T).dist (φ x) (φ y) : ℝ) + B / A := by
        rw [div_le_iff₀ hApos]
        have : (((cayleyGraph T).dist (φ x) (φ y) : ℝ) + B / A) * A =
            A * ((cayleyGraph T).dist (φ x) (φ y) : ℝ) + B := by
          field_simp
        linarith
      have hBA : B / A ≤ B := div_le_self (by positivity) hA_ge
      linarith
    · have huR : ((cayleyGraph T).dist (φ x) (φ y) : ℝ) ≤
          (A1 : ℝ) * ((cayleyGraph S).dist x y : ℝ) := by
        exact_mod_cast hwalk_upper x y
      have hA1_le_A : (A1 : ℝ) ≤ A := le_max_left _ _
      have hmul : (A1 : ℝ) * ((cayleyGraph S).dist x y : ℝ) ≤
          A * ((cayleyGraph S).dist x y : ℝ) :=
        mul_le_mul_of_nonneg_right hA1_le_A (Nat.cast_nonneg _)
      have hBnn : 0 ≤ B := by positivity
      linarith
  · intro n
    have hq1_mem : q 1 ∈ N := by
      have := hgq 1
      simpa using this
    let x : Γ := (n : Γ) * (q 1)⁻¹
    have hxinv_mem : x⁻¹ ∈ N := by
      have : x⁻¹ = q 1 * (n : Γ)⁻¹ := by simp [x, mul_inv_rev]
      rw [this]
      exact N.mul_mem hq1_mem (N.inv_mem n.2)
    have hqx : q x = q 1 := by
      dsimp [q]
      have h1 : (QuotientGroup.mk x⁻¹ : Γ ⧸ N) = QuotientGroup.mk (1 : Γ) :=
        QuotientGroup.eq.mpr (by simpa using hxinv_mem)
      have h2 : (QuotientGroup.mk (1 : Γ)⁻¹ : Γ ⧸ N) = QuotientGroup.mk (1 : Γ) := by simp
      rw [h1, h2]
    have hφx : φ x = n := by
      ext
      simp [φ, hqx, x]
    refine ⟨x, ?_⟩
    rw [hφx, SimpleGraph.dist_self]
    simp only [Nat.cast_zero]
    positivity

end QIBasics

/-! Section 3: Lower central series finiteness for f.g. nilpotent groups -/

section NilpotentLCS

variable {N : Type} [Group N]

private abbrev lcs (N : Type) [Group N] (k : ℕ) : Subgroup N :=
  (⊤ : Subgroup N).lowerCentralSeries k

private theorem lcs_comm_mem {k : ℕ} {x : N} (hx : x ∈ lcs N k) (g : N) :
    ⁅x, g⁆ ∈ lcs N (k + 1) :=
  Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g)

private theorem lcs_le_succ (k : ℕ) : lcs N (k + 1) ≤ lcs N k :=
  Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup N) (Nat.le_succ k)

private theorem mk_commute_of_mem_lcs_succ {k : ℕ} {a : N} (ha : a ∈ lcs N (k + 1))
    (m : N ⧸ lcs N (k + 2)) :
    (QuotientGroup.mk' (lcs N (k + 2)) a) * m = m * (QuotientGroup.mk' (lcs N (k + 2)) a) := by
  induction m using QuotientGroup.induction_on with
  | H g =>
    have hcomm : ⁅a, g⁆ ∈ lcs N (k + 2) := lcs_comm_mem ha g
    have h1 : QuotientGroup.mk' (lcs N (k + 2)) ⁅a, g⁆ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hcomm
    simp only [commutatorElement_def, map_mul, map_inv] at h1
    have h2 : QuotientGroup.mk' (lcs N (k + 2)) a * QuotientGroup.mk' (lcs N (k + 2)) g *
        (QuotientGroup.mk' (lcs N (k + 2)) a)⁻¹ = QuotientGroup.mk' (lcs N (k + 2)) g := by
      calc _ = QuotientGroup.mk' (lcs N (k + 2)) a * QuotientGroup.mk' (lcs N (k + 2)) g *
                (QuotientGroup.mk' (lcs N (k + 2)) a)⁻¹ * (QuotientGroup.mk' (lcs N (k + 2)) g)⁻¹ *
                QuotientGroup.mk' (lcs N (k + 2)) g := by group
        _ = 1 * QuotientGroup.mk' (lcs N (k + 2)) g := by rw [h1]
        _ = QuotientGroup.mk' (lcs N (k + 2)) g := one_mul _
    calc QuotientGroup.mk' (lcs N (k + 2)) a * QuotientGroup.mk' (lcs N (k + 2)) g
        = (QuotientGroup.mk' (lcs N (k + 2)) a * QuotientGroup.mk' (lcs N (k + 2)) g *
            (QuotientGroup.mk' (lcs N (k + 2)) a)⁻¹) * QuotientGroup.mk' (lcs N (k + 2)) a := by group
      _ = QuotientGroup.mk' (lcs N (k + 2)) g * QuotientGroup.mk' (lcs N (k + 2)) a := by rw [h2]

private theorem mk_comm_mul_left {k : ℕ} {x y : N} (hx : x ∈ lcs N k) (hy : y ∈ lcs N k) (g : N) :
    QuotientGroup.mk' (lcs N (k + 2)) ⁅x * y, g⁆ =
    QuotientGroup.mk' (lcs N (k + 2)) ⁅x, g⁆ * QuotientGroup.mk' (lcs N (k + 2)) ⁅y, g⁆ := by
  let π := QuotientGroup.mk' (lcs N (k + 2))
  have hcy : π ⁅y, g⁆ * π x = π x * π ⁅y, g⁆ :=
    mk_commute_of_mem_lcs_succ (lcs_comm_mem hy g) (π x)
  have hcx : π ⁅x, g⁆ * π ⁅y, g⁆ = π ⁅y, g⁆ * π ⁅x, g⁆ :=
    mk_commute_of_mem_lcs_succ (lcs_comm_mem hx g) (π ⁅y, g⁆)
  have hid : π ⁅x * y, g⁆ = π x * π ⁅y, g⁆ * (π x)⁻¹ * π ⁅x, g⁆ := by
    simp only [π, commutatorElement_def, map_mul, map_inv]
    group
  change π ⁅x * y, g⁆ = π ⁅x, g⁆ * π ⁅y, g⁆
  rw [hid, ← hcy]
  calc π ⁅y, g⁆ * π x * (π x)⁻¹ * π ⁅x, g⁆
      = π ⁅y, g⁆ * π ⁅x, g⁆ := by group
    _ = π ⁅x, g⁆ * π ⁅y, g⁆ := hcx.symm

private theorem mk_comm_mul_right {k : ℕ} {x : N} (hx : x ∈ lcs N k) (g h : N) :
    QuotientGroup.mk' (lcs N (k + 2)) ⁅x, g * h⁆ =
    QuotientGroup.mk' (lcs N (k + 2)) ⁅x, g⁆ * QuotientGroup.mk' (lcs N (k + 2)) ⁅x, h⁆ := by
  let π := QuotientGroup.mk' (lcs N (k + 2))
  have hch : π ⁅x, h⁆ * π g = π g * π ⁅x, h⁆ :=
    mk_commute_of_mem_lcs_succ (lcs_comm_mem hx h) (π g)
  have hid : π ⁅x, g * h⁆ = π ⁅x, g⁆ * (π g * π ⁅x, h⁆ * (π g)⁻¹) := by
    simp only [π, commutatorElement_def, map_mul, map_inv]
    group
  change π ⁅x, g * h⁆ = π ⁅x, g⁆ * π ⁅x, h⁆
  rw [hid, ← hch]
  group

private def commLeftHom (k : ℕ) (g : N) : lcs N k →* N ⧸ lcs N (k + 2) where
  toFun x := QuotientGroup.mk' (lcs N (k + 2)) ⁅(x : N), g⁆
  map_one' := by
    change QuotientGroup.mk' (lcs N (k + 2)) ⁅(1 : N), g⁆ = 1
    have h1 : ⁅(1 : N), g⁆ = 1 := by simp [commutatorElement_def]
    rw [h1, map_one]
  map_mul' x y := mk_comm_mul_left x.2 y.2 g

private def commRightHom {k : ℕ} (x : lcs N k) : N →* N ⧸ lcs N (k + 2) where
  toFun g := QuotientGroup.mk' (lcs N (k + 2)) ⁅(x : N), g⁆
  map_one' := by
    change QuotientGroup.mk' (lcs N (k + 2)) ⁅(x : N), (1 : N)⁆ = 1
    have h1 : ⁅(x : N), (1 : N)⁆ = 1 := by simp [commutatorElement_def]
    rw [h1, map_one]
  map_mul' g h := mk_comm_mul_right x.2 g h

private theorem commLeftHom_eq_one_of_mem {k : ℕ} (g : N) {x : lcs N k}
    (hx : (x : N) ∈ lcs N (k + 1)) : commLeftHom k g x = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (lcs_comm_mem hx g)

private theorem lcs_quotient_abelian (k : ℕ) :
    ∀ a b : (lcs N k).map (QuotientGroup.mk' (lcs N (k + 1))), a * b = b * a := by
  rintro ⟨_, ⟨x, hx, rfl⟩⟩ ⟨_, ⟨y, hy, rfl⟩⟩
  ext
  change QuotientGroup.mk' (lcs N (k + 1)) x * QuotientGroup.mk' (lcs N (k + 1)) y =
         QuotientGroup.mk' (lcs N (k + 1)) y * QuotientGroup.mk' (lcs N (k + 1)) x
  have hcomm : ⁅x, y⁆ ∈ lcs N (k + 1) := lcs_comm_mem hx y
  have h1 : QuotientGroup.mk' (lcs N (k + 1)) ⁅x, y⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hcomm
  simp only [commutatorElement_def, map_mul, map_inv] at h1
  calc QuotientGroup.mk' (lcs N (k + 1)) x * QuotientGroup.mk' (lcs N (k + 1)) y
      = (QuotientGroup.mk' (lcs N (k + 1)) x * QuotientGroup.mk' (lcs N (k + 1)) y *
          (QuotientGroup.mk' (lcs N (k + 1)) x)⁻¹ * (QuotientGroup.mk' (lcs N (k + 1)) y)⁻¹) *
        (QuotientGroup.mk' (lcs N (k + 1)) y * QuotientGroup.mk' (lcs N (k + 1)) x) := by group
    _ = 1 * (QuotientGroup.mk' (lcs N (k + 1)) y * QuotientGroup.mk' (lcs N (k + 1)) x) := by rw [h1]
    _ = QuotientGroup.mk' (lcs N (k + 1)) y * QuotientGroup.mk' (lcs N (k + 1)) x := one_mul _

/-- Every lower-central-series quotient `lcs N k / lcs N (k+1)` of an f.g. group is f.g. -/
private theorem lcs_quotient_fg [Group.FG N] (k : ℕ) :
    ∃ F : Finset (lcs N k),
      Subgroup.closure ((fun x : lcs N k => QuotientGroup.mk' (lcs N (k + 1)) (x : N)) '' (F : Set (lcs N k))) =
      (lcs N k).map (QuotientGroup.mk' (lcs N (k + 1))) := by
  classical
  obtain ⟨T, hT⟩ := (fg_iff_finset N).mp (inferInstance : Group.FG N)
  induction k with
  | zero =>
    refine ⟨T.image (fun t => (⟨t, Subgroup.mem_top t⟩ : lcs N 0)), ?_⟩
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro y ⟨x, _, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro y ⟨x, _, rfl⟩
      have hx : x ∈ Subgroup.closure (T : Set N) := by rw [hT]; trivial
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
      · intro t ht
        apply Subgroup.subset_closure
        exact ⟨⟨t, Subgroup.mem_top t⟩, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t, ht, rfl⟩), rfl⟩
      · rw [map_one]; exact Subgroup.one_mem _
      · intro a b _ _ ha hb
        rw [map_mul]; exact Subgroup.mul_mem _ ha hb
      · intro a _ ha
        rw [map_inv]; exact Subgroup.inv_mem _ ha
  | succ k ih =>
    rcases ih with ⟨Fk, hFk⟩
    let Fnext : Finset (lcs N (k + 1)) :=
      (Fk ×ˢ T).image (fun p => (⟨⁅(p.1 : N), p.2⁆, lcs_comm_mem p.1.2 p.2⟩ : lcs N (k + 1)))
    refine ⟨Fnext, ?_⟩
    let K : Subgroup (N ⧸ lcs N (k + 2)) :=
      Subgroup.closure ((fun x : lcs N (k + 1) => QuotientGroup.mk' (lcs N (k + 2)) (x : N)) '' (Fnext : Set (lcs N (k + 1))))
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro y ⟨x, _, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · have hcomm_mem : ∀ (x : lcs N k) (g : N), commLeftHom k g x ∈ K := by
        intro x g
        have hFk_all : ∀ u ∈ Fk, ∀ h : N, commLeftHom k h u ∈ K := by
          intro u hu h
          have hh : h ∈ Subgroup.closure (T : Set N) := by rw [hT]; trivial
          change commRightHom u h ∈ K
          refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
          · intro t ht
            apply Subgroup.subset_closure
            refine ⟨⟨⁅(u : N), t⁆, lcs_comm_mem u.2 t⟩, ?_, rfl⟩
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(u, t), Finset.mem_product.mpr ⟨hu, ht⟩, rfl⟩)
          · rw [map_one]; exact K.one_mem
          · intro a b _ _ ha hb
            rw [map_mul]; exact K.mul_mem ha hb
          · intro a _ ha
            rw [map_inv]; exact K.inv_mem ha
        have hx_img : QuotientGroup.mk' (lcs N (k + 1)) (x : N) ∈
            Subgroup.closure ((fun u : lcs N k => QuotientGroup.mk' (lcs N (k + 1)) (u : N)) '' (Fk : Set (lcs N k))) := by
          rw [hFk]
          exact ⟨x.1, x.2, rfl⟩
        have hind : ∀ y ∈ Subgroup.closure ((fun u : lcs N k => QuotientGroup.mk' (lcs N (k + 1)) (u : N)) '' (Fk : Set (lcs N k))),
            ∃ z : lcs N k, QuotientGroup.mk' (lcs N (k + 1)) (z : N) = y ∧ commLeftHom k g z ∈ K := by
          intro y hy
          refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hy
          · rintro y0 ⟨u, hu, rfl⟩
            exact ⟨u, rfl, hFk_all u (Finset.mem_coe.mp hu) g⟩
          · exact ⟨1, map_one _, by rw [map_one]; exact K.one_mem⟩
          · rintro a b _ _ ⟨za, hza, hKa⟩ ⟨zb, hzb, hKb⟩
            refine ⟨za * zb, by rw [Subgroup.coe_mul, map_mul, hza, hzb], ?_⟩
            rw [map_mul]; exact K.mul_mem hKa hKb
          · rintro a _ ⟨za, hza, hKa⟩
            refine ⟨za⁻¹, by rw [Subgroup.coe_inv, map_inv, hza], ?_⟩
            rw [map_inv]; exact K.inv_mem hKa
        obtain ⟨z, hz, hKz⟩ := hind _ hx_img
        have hdiff : ((z⁻¹ * x : lcs N k) : N) ∈ lcs N (k + 1) := by
          apply (QuotientGroup.eq_one_iff _).mp
          change QuotientGroup.mk' (lcs N (k + 1)) ((z : N)⁻¹ * (x : N)) = 1
          rw [map_mul, map_inv, hz, inv_mul_cancel]
        have h1 : commLeftHom k g (z⁻¹ * x) = 1 := commLeftHom_eq_one_of_mem g hdiff
        have heq : commLeftHom k g x = commLeftHom k g z := by
          have : commLeftHom k g x = commLeftHom k g z * commLeftHom k g (z⁻¹ * x) := by
            rw [← map_mul]; simp
          rw [this, h1, mul_one]
        rw [heq]; exact hKz
      rintro y ⟨w, hw, rfl⟩
      have hw' : w ∈ (⊤ : Subgroup N).lowerCentralSeries (k + 1) := hw
      rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hw'
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hw'
      · rintro _ ⟨a, ha, b, _, rfl⟩
        exact hcomm_mem ⟨a, ha⟩ b
      · rw [map_one]; exact K.one_mem
      · intro a b _ _ ha hb
        rw [map_mul]; exact K.mul_mem ha hb
      · intro a _ ha
        rw [map_inv]; exact K.inv_mem ha

/-- If an abelian subgroup is generated by a finite set of torsion elements, it is finite. -/
private theorem finite_of_fg_abelian_exponent {G : Type*} [Group G] (H : Subgroup G)
    (hab : ∀ a b : H, a * b = b * a)
    (F : Finset H) (hF : Subgroup.closure (F : Set H) = ⊤)
    (e : ℕ) (he : 0 < e) (htor : ∀ u ∈ F, u ^ e = 1) : Finite H := by
  classical
  letI : CommGroup H := { (inferInstance : Group H) with mul_comm := hab }
  let φ : (F → ZMod e) → H := fun c => ∏ u : F, (u : H) ^ (c u).val
  have hsurj : Function.Surjective φ := by
    intro x
    have hx : x ∈ Subgroup.closure (F : Set H) := by rw [hF]; trivial
    have hmul_φ : ∀ c1 c2 : F → ZMod e, φ c1 * φ c2 = φ (c1 + c2) := by
      intro c1 c2
      simp only [φ, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [← pow_add]
      haveI : NeZero e := ⟨he.ne'⟩
      have hmod : ((c1 u).val + (c2 u).val) % e = ((c1 + c2) u).val := by
        simp [Pi.add_apply, ZMod.val_add]
      have hdiv := Nat.div_add_mod ((c1 u).val + (c2 u).val) e
      rw [← hdiv, pow_add, pow_mul, htor u.1 u.2, one_pow, one_mul, hmod]
    have hinv_φ : ∀ c : F → ZMod e, (φ c)⁻¹ = φ (-c) := by
      intro c
      have h1 : φ c * φ (-c) = φ 0 := by rw [hmul_φ, add_neg_cancel]
      have h0 : φ 0 = 1 := by
        simp only [φ, Pi.zero_apply, ZMod.val_zero, pow_zero, Finset.prod_const_one]
      rw [h0] at h1
      exact (eq_inv_of_mul_eq_one_right h1).symm
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · intro u hu
      haveI : NeZero e := ⟨he.ne'⟩
      refine ⟨Pi.single ⟨u, hu⟩ (1 : ZMod e), ?_⟩
      simp only [φ]
      rw [Finset.prod_eq_single ⟨u, hu⟩]
      · simp only [Pi.single_eq_same]
        by_cases he1 : e = 1
        · subst he1
          have hu1 : u = 1 := by simpa using htor u hu
          simp [hu1]
        · haveI : Fact (1 < e) := ⟨by omega⟩
          simp [ZMod.val_one]
      · intro v _ hne
        simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · exact ⟨0, by simp [φ]⟩
    · rintro a b _ _ ⟨ca, rfl⟩ ⟨cb, rfl⟩
      exact ⟨ca + cb, (hmul_φ ca cb).symm⟩
    · rintro a _ ⟨ca, rfl⟩
      exact ⟨-ca, (hinv_φ ca).symm⟩
  haveI : NeZero e := ⟨he.ne'⟩
  exact Finite.of_surjective φ hsurj

/-- Finiteness propagates up the lower central series quotients. -/
private theorem lcs_quotient_finite_step [Group.FG N] (k : ℕ)
    (hfin : Finite ((lcs N k).map (QuotientGroup.mk' (lcs N (k + 1))))) :
    Finite ((lcs N (k + 1)).map (QuotientGroup.mk' (lcs N (k + 2)))) := by
  classical
  letI : Fintype ((lcs N k).map (QuotientGroup.mk' (lcs N (k + 1)))) := Fintype.ofFinite _
  let e : ℕ := Fintype.card ((lcs N k).map (QuotientGroup.mk' (lcs N (k + 1))))
  have he : 0 < e := Fintype.card_pos
  have hpow : ∀ x : lcs N k, ((x : N) ^ e) ∈ lcs N (k + 1) := by
    intro x
    let y : (lcs N k).map (QuotientGroup.mk' (lcs N (k + 1))) :=
      ⟨QuotientGroup.mk' (lcs N (k + 1)) (x : N), ⟨x.1, x.2, rfl⟩⟩
    have hy : y ^ e = 1 := pow_card_eq_one
    have hyval : (QuotientGroup.mk' (lcs N (k + 1)) (x : N)) ^ e = 1 :=
      congrArg Subtype.val hy
    rw [← map_pow] at hyval
    exact (QuotientGroup.eq_one_iff _).mp hyval
  obtain ⟨T, hT⟩ := (fg_iff_finset N).mp (inferInstance : Group.FG N)
  obtain ⟨Fk, hFk⟩ := lcs_quotient_fg (N := N) k
  let H := (lcs N (k + 1)).map (QuotientGroup.mk' (lcs N (k + 2)))
  let Fnext : Finset H :=
    (Fk ×ˢ T).image (fun p =>
      (⟨QuotientGroup.mk' (lcs N (k + 2)) ⁅(p.1 : N), p.2⁆,
        ⟨⁅(p.1 : N), p.2⁆, lcs_comm_mem p.1.2 p.2, rfl⟩⟩ : H))
  have htor : ∀ u ∈ Fnext, u ^ e = 1 := by
    intro u hu
    simp only [Fnext, Finset.mem_image, Finset.mem_product] at hu
    rcases hu with ⟨⟨a, t⟩, ⟨_, _⟩, rfl⟩
    ext
    change (commLeftHom k t a) ^ e = 1
    rw [← map_pow]
    exact commLeftHom_eq_one_of_mem t (hpow a)
  have hFgen : Subgroup.closure (Fnext : Set H) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, ⟨w, hw, rfl⟩⟩ _
    let K : Subgroup (N ⧸ lcs N (k + 2)) := (Subgroup.closure (Fnext : Set H)).map H.subtype
    suffices hK : QuotientGroup.mk' (lcs N (k + 2)) w ∈ K by
      rcases hK with ⟨z, hz, hzval⟩
      have hzeq : z = ⟨QuotientGroup.mk' (lcs N (k + 2)) w, ⟨w, hw, rfl⟩⟩ := Subtype.ext hzval
      rwa [← hzeq]
    have hcomm_mem : ∀ (x : lcs N k) (g : N), commLeftHom k g x ∈ K := by
      intro x g
      have hFk_all : ∀ u ∈ Fk, ∀ h : N, commLeftHom k h u ∈ K := by
        intro u hu h
        have hh : h ∈ Subgroup.closure (T : Set N) := by rw [hT]; trivial
        change commRightHom u h ∈ K
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
        · intro t ht
          refine ⟨⟨QuotientGroup.mk' (lcs N (k + 2)) ⁅(u : N), t⁆,
            ⟨⁅(u : N), t⁆, lcs_comm_mem u.2 t, rfl⟩⟩, ?_, rfl⟩
          apply Subgroup.subset_closure
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(u, t), Finset.mem_product.mpr ⟨hu, ht⟩, rfl⟩)
        · rw [map_one]; exact K.one_mem
        · intro a b _ _ ha hb
          rw [map_mul]; exact K.mul_mem ha hb
        · intro a _ ha
          rw [map_inv]; exact K.inv_mem ha
      have hx_img : QuotientGroup.mk' (lcs N (k + 1)) (x : N) ∈
          Subgroup.closure ((fun u : lcs N k => QuotientGroup.mk' (lcs N (k + 1)) (u : N)) '' (Fk : Set (lcs N k))) := by
        rw [hFk]; exact ⟨x.1, x.2, rfl⟩
      have hind : ∀ y ∈ Subgroup.closure ((fun u : lcs N k => QuotientGroup.mk' (lcs N (k + 1)) (u : N)) '' (Fk : Set (lcs N k))),
          ∃ z : lcs N k, QuotientGroup.mk' (lcs N (k + 1)) (z : N) = y ∧ commLeftHom k g z ∈ K := by
        intro y hy
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hy
        · rintro y0 ⟨u, hu, rfl⟩
          exact ⟨u, rfl, hFk_all u (Finset.mem_coe.mp hu) g⟩
        · exact ⟨1, map_one _, by rw [map_one]; exact K.one_mem⟩
        · rintro a b _ _ ⟨za, hza, hKa⟩ ⟨zb, hzb, hKb⟩
          refine ⟨za * zb, by rw [Subgroup.coe_mul, map_mul, hza, hzb], ?_⟩
          rw [map_mul]; exact K.mul_mem hKa hKb
        · rintro a _ ⟨za, hza, hKa⟩
          refine ⟨za⁻¹, by rw [Subgroup.coe_inv, map_inv, hza], ?_⟩
          rw [map_inv]; exact K.inv_mem hKa
      obtain ⟨z, hz, hKz⟩ := hind _ hx_img
      have hdiff : ((z⁻¹ * x : lcs N k) : N) ∈ lcs N (k + 1) := by
        apply (QuotientGroup.eq_one_iff _).mp
        change QuotientGroup.mk' (lcs N (k + 1)) ((z : N)⁻¹ * (x : N)) = 1
        rw [map_mul, map_inv, hz, inv_mul_cancel]
      have h1 : commLeftHom k g (z⁻¹ * x) = 1 := commLeftHom_eq_one_of_mem g hdiff
      have heq : commLeftHom k g x = commLeftHom k g z := by
        have : commLeftHom k g x = commLeftHom k g z * commLeftHom k g (z⁻¹ * x) := by
          rw [← map_mul]; simp
        rw [this, h1, mul_one]
      rw [heq]; exact hKz
    have hw' : w ∈ (⊤ : Subgroup N).lowerCentralSeries (k + 1) := hw
    rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hw'
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hw'
    · rintro _ ⟨a, ha, b, _, rfl⟩
      exact hcomm_mem ⟨a, ha⟩ b
    · rw [map_one]; exact K.one_mem
    · intro a b _ _ ha hb
      rw [map_mul]; exact K.mul_mem ha hb
    · intro a _ ha
      rw [map_inv]; exact K.inv_mem ha
  exact finite_of_fg_abelian_exponent H (lcs_quotient_abelian (k + 1)) Fnext hFgen e he htor

/-- If a subgroup `B ≤ A` is finite and `A / B` is finite, then `A` is finite. -/
private theorem finite_of_quotient_and_sub_finite {A B : Subgroup N} [B.Normal]
    (hB : Finite B) (hQ : Finite (A.map (QuotientGroup.mk' B))) : Finite A := by
  classical
  let π : A →* A.map (QuotientGroup.mk' B) :=
    (QuotientGroup.mk' B).subgroupMap A
  have hker_fin : Finite (MonoidHom.ker π) := by
    let g : MonoidHom.ker π → B := fun x =>
      ⟨x.1.1, (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val x.2)⟩
    refine Finite.of_injective g ?_
    intro x y hxy
    have hval : x.1.1 = y.1.1 := congrArg (Subtype.val : B → N) hxy
    exact Subtype.ext (Subtype.ext hval)
  have hsurj_π : Function.Surjective π := by
    rintro ⟨_, ⟨a, ha, rfl⟩⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  let f : A.map (QuotientGroup.mk' B) × MonoidHom.ker π → A :=
    fun p => Function.surjInv hsurj_π p.1 * p.2.1
  refine Finite.of_surjective f ?_
  intro a
  let s : A := Function.surjInv hsurj_π (π a)
  have hs : π s = π a := Function.surjInv_eq hsurj_π (π a)
  have hker : s⁻¹ * a ∈ MonoidHom.ker π := by
    simp [MonoidHom.mem_ker, map_mul, map_inv, hs]
  refine ⟨(π a, ⟨s⁻¹ * a, hker⟩), ?_⟩
  simp [f, s]

/-- In an f.g. nilpotent group, if `lcs N k / lcs N (k+1)` is finite then `lcs N k` is finite. -/
private theorem lcs_finite_of_quotient_finite [Group.FG N] [Group.IsNilpotent N] (k : ℕ)
    (hfin : Finite ((lcs N k).map (QuotientGroup.mk' (lcs N (k + 1))))) :
    Finite (lcs N k) := by
  obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent N)
  have hc' : lcs N c = ⊥ := hc
  have hall : ∀ m : ℕ, k ≤ m → Finite ((lcs N m).map (QuotientGroup.mk' (lcs N (m + 1)))) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hfin
    | succ m _ ih => exact lcs_quotient_finite_step m ih
  suffices hdown : ∀ d : ℕ, d ≤ c → k ≤ c - d → Finite (lcs N (c - d)) by
    by_cases hkc : k ≤ c
    · have := hdown (c - k) (Nat.sub_le c k) (by omega)
      rwa [show c - (c - k) = k by omega] at this
    · have hle : lcs N k ≤ lcs N c := Subgroup.lowerCentralSeries_antitone ⊤ (by omega)
      rw [hc', le_bot_iff] at hle
      rw [hle]
      infer_instance
  intro d
  induction d with
  | zero =>
    intro _ _
    simp only [Nat.sub_zero, hc']
    infer_instance
  | succ d ih =>
    intro hle hge
    have hlt : c - (d + 1) + 1 = c - d := by omega
    have hprev : Finite (lcs N (c - (d + 1) + 1)) := by
      rw [hlt]; exact ih (by omega) (by omega)
    exact finite_of_quotient_and_sub_finite hprev (hall _ hge)

end NilpotentLCS

/-! Section 4: Sub-quartic f.g. nilpotent groups are QI to `ℤ^k` (`1 ≤ k ≤ 3`) -/

section NilpotentQI

variable {N : Type} [Group N]

/-- Helper: a quartic injection into balls contradicts sub-quartic ball growth. -/
private theorem not_subquartic_of_quartic_injection (T : Finset N)
    (hvol : ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, 1 ≤ R ∧
      (({x : N | (cayleyGraph T).dist 1 x ≤ R} : Set N).ncard : ℝ) < ε * (R : ℝ) ^ (4 : ℕ))
    (C : ℕ) (hC : 0 < C)
    (hinj : ∀ m : ℕ, 1 ≤ m →
      ∃ Φ : Fin m × Fin m × Fin m × Fin m → N,
        Function.Injective Φ ∧ ∀ p, (cayleyGraph T).dist 1 (Φ p) ≤ C * m)
    (hconn : (cayleyGraph T).Connected) : False := by
  let ε : ℝ := 1 / ((2 * C : ℝ) ^ (4 : ℕ))
  have hε : 0 < ε := by positivity
  obtain ⟨R, hR1, hlt⟩ := hvol ε hε
  by_cases hRC : R < C
  · have h1mem : (1 : N) ∈ ({x : N | (cayleyGraph T).dist 1 x ≤ R} : Set N) := by simp
    have hcard_ge : (1 : ℝ) ≤ (({x : N | (cayleyGraph T).dist 1 x ≤ R} : Set N).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos (cayley_ball_finite T hconn 1 R)).mpr ⟨1, h1mem⟩
    have hRle : (R : ℝ) ≤ (2 * C : ℝ) := by
      have : R ≤ 2 * C := by omega
      exact_mod_cast this
    have hpow : (R : ℝ) ^ (4 : ℕ) ≤ (2 * C : ℝ) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg R) hRle 4
    have hεR : ε * (R : ℝ) ^ (4 : ℕ) ≤ 1 := by
      dsimp [ε]
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      simpa using hpow
    linarith
  · have hRC' : C ≤ R := not_lt.mp hRC
    let m : ℕ := R / C
    have hm1 : 1 ≤ m := Nat.div_pos hRC' hC
    obtain ⟨Φ, hΦinj, hΦdist⟩ := hinj m hm1
    have hsub : Set.range Φ ⊆ {x : N | (cayleyGraph T).dist 1 x ≤ R} := by
      rintro _ ⟨p, rfl⟩
      exact (hΦdist p).trans (Nat.mul_div_le R C)
    have hcard_range : (Set.range Φ).ncard = m ^ 4 := by
      rw [Set.ncard_range_of_injective hΦinj, Nat.card_eq_fintype_card]
      simp [Fintype.card_prod, pow_succ]
      ring
    have hcard_ge : m ^ 4 ≤ ({x : N | (cayleyGraph T).dist 1 x ≤ R} : Set N).ncard := by
      rw [← hcard_range]
      exact Set.ncard_le_ncard hsub (cayley_ball_finite T hconn 1 R)
    have hR_le : R ≤ 2 * C * m := by
      have hdiv : R < C * (m + 1) := by
        have := Nat.lt_mul_div_succ R hC
        simpa [m] using this
      have : C * (m + 1) ≤ 2 * C * m := by nlinarith
      omega
    have hR_leR : (R : ℝ) ≤ (2 * C : ℝ) * (m : ℝ) := by exact_mod_cast hR_le
    have hpow : (R : ℝ) ^ (4 : ℕ) ≤ (2 * C : ℝ) ^ (4 : ℕ) * (m : ℝ) ^ (4 : ℕ) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg R) hR_leR 4
    have hεR : ε * (R : ℝ) ^ (4 : ℕ) ≤ (m : ℝ) ^ (4 : ℕ) := by
      dsimp [ε]
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      exact hpow
    have hcard_geR : (m : ℝ) ^ (4 : ℕ) ≤ (({x : N | (cayleyGraph T).dist 1 x ≤ R} : Set N).ncard : ℝ) := by
      exact_mod_cast hcard_ge
    linarith

private def addToMulHom {G : Type*} [Group G] {A : Type*} [AddGroup A]
    (f : Additive G →+ A) : G →* Multiplicative A where
  toFun g := Multiplicative.ofAdd (f (Additive.ofMul g))
  map_one' := by simp
  map_mul' x y := by
    change Multiplicative.ofAdd (f (Additive.ofMul x + Additive.ofMul y)) =
           Multiplicative.ofAdd (f (Additive.ofMul x)) * Multiplicative.ofAdd (f (Additive.ofMul y))
    rw [map_add, ofAdd_add]

/-- Abelianization structure: for an f.g. group `N`, extract `r` and a surjective hom
`π₀ : N →* Multiplicative (Fin r → ℤ)` whose kernel contains `lcs N 1` with finite `(ker π₀) / lcs N 1`. -/
private theorem abelianization_decomposition [Group.FG N] :
    ∃ (r : ℕ) (π₀ : N →* Multiplicative (Fin r → ℤ)),
      Function.Surjective π₀ ∧
      lcs N 1 ≤ MonoidHom.ker π₀ ∧
      Finite ((MonoidHom.ker π₀).map (QuotientGroup.mk' (lcs N 1))) := by
  classical
  let Q₀ := N ⧸ lcs N 1
  have hQ₀_ab : ∀ a b : Q₀, a * b = b * a := by
    intro a b
    let H := (lcs N 0).map (QuotientGroup.mk' (lcs N 1))
    have htop : H = ⊤ := by
      rw [eq_top_iff]
      intro x _
      induction x using QuotientGroup.induction_on with
      | H g => exact ⟨g, Subgroup.mem_top g, rfl⟩
    have ha : a ∈ H := htop.symm ▸ Subgroup.mem_top a
    have hb : b ∈ H := htop.symm ▸ Subgroup.mem_top b
    exact congrArg Subtype.val (lcs_quotient_abelian (N := N) 0 ⟨a, ha⟩ ⟨b, hb⟩)
  letI : CommGroup Q₀ := { (inferInstance : Group Q₀) with mul_comm := hQ₀_ab }
  haveI : Group.FG Q₀ := Group.fg_of_surjective (QuotientGroup.mk'_surjective (lcs N 1))
  haveI : AddGroup.FG (Additive Q₀) := by
    obtain ⟨S, hS⟩ := (fg_iff_finset Q₀).mp (inferInstance : Group.FG Q₀)
    refine AddGroup.fg_iff.mpr ⟨(S.image Additive.ofMul : Finset (Additive Q₀)), ?_, Finset.finite_toSet _⟩
    rw [eq_top_iff]
    intro x _
    have hx : Additive.toMul x ∈ Subgroup.closure (S : Set Q₀) := by rw [hS]; trivial
    have hcl : Additive.ofMul (Additive.toMul x) ∈
        AddSubgroup.closure ((S.image Additive.ofMul : Finset (Additive Q₀)) : Set (Additive Q₀)) := by
      refine Subgroup.closure_induction
        (p := fun y _ => Additive.ofMul y ∈ AddSubgroup.closure ((S.image Additive.ofMul : Finset (Additive Q₀)) : Set (Additive Q₀)))
        ?_ ?_ ?_ ?_ hx
      · intro s hs
        apply AddSubgroup.subset_closure
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
      · exact AddSubgroup.zero_mem _
      · intro a b _ _ ha hb
        exact AddSubgroup.add_mem _ ha hb
      · intro a _ ha
        exact AddSubgroup.neg_mem _ ha
    simpa using hcl
  obtain ⟨r, ι, hFι, p, hp, exp, ⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (Additive Q₀)
  letI : Fintype ι := hFι
  haveI : ∀ i : ι, NeZero (p i ^ exp i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let Tors := ⨁ i : ι, ZMod (p i ^ exp i)
  haveI : Finite Tors :=
    Finite.of_equiv (∀ i : ι, ZMod (p i ^ exp i)) (DFinsupp.equivFunOnFintype).symm
  let finsToFun : (Fin r →₀ ℤ) →+ (Fin r → ℤ) :=
    { toFun := fun f => (f : Fin r → ℤ), map_zero' := rfl, map_add' := fun _ _ => rfl }
  let projAdd : Additive Q₀ →+ (Fin r → ℤ) :=
    finsToFun.comp ((AddMonoidHom.fst (Fin r →₀ ℤ) Tors).comp e.toAddMonoidHom)
  let projMul : Q₀ →* Multiplicative (Fin r → ℤ) := addToMulHom projAdd
  let π₀ : N →* Multiplicative (Fin r → ℤ) :=
    projMul.comp (QuotientGroup.mk' (lcs N 1))
  have hsurj : Function.Surjective π₀ := by
    intro z
    let v : (Fin r →₀ ℤ) × Tors := (Finsupp.equivFunOnFinite.symm (Multiplicative.toAdd z), 0)
    let q : Q₀ := Additive.toMul (e.symm v)
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (lcs N 1) q
    refine ⟨g, ?_⟩
    change projMul (QuotientGroup.mk' (lcs N 1) g) = z
    rw [hg]
    change Multiplicative.ofAdd (finsToFun (e (e.symm v)).1) = z
    rw [e.apply_symm_apply]
    change Multiplicative.ofAdd (Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm (Multiplicative.toAdd z))) = z
    simp
  have hle : lcs N 1 ≤ MonoidHom.ker π₀ := by
    intro g hg
    simp only [MonoidHom.mem_ker, π₀, MonoidHom.comp_apply]
    have h1 : QuotientGroup.mk' (lcs N 1) g = 1 := (QuotientGroup.eq_one_iff _).mpr hg
    rw [h1, map_one]
  have hfin_ker : Finite ((MonoidHom.ker π₀).map (QuotientGroup.mk' (lcs N 1))) := by
    let ψ : (MonoidHom.ker π₀).map (QuotientGroup.mk' (lcs N 1)) → Tors :=
      fun x => (e (Additive.ofMul x.1)).2
    refine Finite.of_injective ψ ?_
    rintro ⟨q1, ⟨g1, hg1, rfl⟩⟩ ⟨q2, ⟨g2, hg2, rfl⟩⟩ hψ
    ext
    dsimp only
    have hfst : ∀ g ∈ MonoidHom.ker π₀, (e (Additive.ofMul (QuotientGroup.mk' (lcs N 1) g))).1 = 0 := by
      intro g hg
      have h0 : projAdd (Additive.ofMul (QuotientGroup.mk' (lcs N 1) g)) = 0 := by
        have h1 : Multiplicative.ofAdd (projAdd (Additive.ofMul (QuotientGroup.mk' (lcs N 1) g))) = 1 := hg
        exact Multiplicative.ofAdd.injective h1
      exact Finsupp.ext fun i => congrFun h0 i
    have h1 := hfst g1 hg1
    have h2 := hfst g2 hg2
    have heq : e (Additive.ofMul (QuotientGroup.mk' (lcs N 1) g1)) =
               e (Additive.ofMul (QuotientGroup.mk' (lcs N 1) g2)) :=
      Prod.ext (h1.trans h2.symm) hψ
    exact Additive.ofMul.injective (e.injective heq)
  exact ⟨r, π₀, hsurj, hle, hfin_ker⟩

/-- Main algebraic theorem: an infinite f.g. nilpotent group with sub-quartic ball growth
is quasi-isometric to `ℤ^k` for some `1 ≤ k ≤ 3`. -/
private theorem nilpotent_subquartic_qi_lattice [Infinite N] [Group.IsNilpotent N]
    (T : Finset N) (hT : Subgroup.closure (T : Set N) = ⊤)
    (hvol : ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, 1 ≤ R ∧
      (({x : N | (cayleyGraph T).dist 1 x ≤ R} : Set N).ncard : ℝ) < ε * (R : ℝ) ^ (4 : ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ QuasiIsometricToLattice (cayleyGraph T) k := by
  classical
  haveI : Group.FG N := (fg_iff_finset N).mpr ⟨T, hT⟩
  have hconn := cayley_connected T hT
  obtain ⟨r, π₀, hsurj, hlcs_le, hker_quot_fin⟩ := abelianization_decomposition (N := N)
  let π : N → (Fin r → ℤ) := fun g => Multiplicative.toAdd (π₀ g)
  have hπ_one : π 1 = 0 := by simp [π]
  have hπ_mul : ∀ x y : N, π (x * y) = π x + π y := by
    intro x y; simp [π, map_mul]
  have hπ_inv : ∀ x : N, π x⁻¹ = -π x := by
    intro x; simp [π, map_inv]
  have hπ_pow : ∀ (x : N) (n : ℕ), π (x ^ n) = n • π x := by
    intro x n
    induction n with
    | zero => simp [hπ_one]
    | succ n ih => rw [pow_succ, hπ_mul, ih, succ_nsmul]
  have hπ_zpow : ∀ (x : N) (n : ℤ), π (x ^ n) = n • π x := by
    intro x n
    cases n with
    | ofNat k => simpa using hπ_pow x k
    | negSucc k =>
      rw [zpow_negSucc, hπ_inv, hπ_pow]
      ext j
      simp [Int.negSucc_eq]
      ring
  have hπ_comm : ∀ x y : N, π ⁅x, y⁆ = 0 := by
    intro x y
    have hmem : ⁅x, y⁆ ∈ MonoidHom.ker π₀ := hlcs_le (lcs_comm_mem (Subgroup.mem_top x) y)
    simp [π, MonoidHom.mem_ker.mp hmem]
  have hbasis : ∀ i : Fin r, ∃ g : N, π g = Pi.single i (1 : ℤ) := by
    intro i
    obtain ⟨g, hg⟩ := hsurj (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
    exact ⟨g, by simp [π, hg]⟩
  choose u hu using hbasis
  -- Step A: `r ≠ 0`
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    have hker_top : MonoidHom.ker π₀ = ⊤ := by
      rw [eq_top_iff]
      intro g _
      rw [MonoidHom.mem_ker]
      apply Multiplicative.toAdd.injective
      ext i; exact Fin.elim0 i
    have hQ0_fin : Finite ((lcs N 0).map (QuotientGroup.mk' (lcs N 1))) := by
      simpa [lcs, hker_top] using hker_quot_fin
    have hN_fin : Finite (lcs N 0) := lcs_finite_of_quotient_finite 0 hQ0_fin
    have : Finite N := Finite.of_equiv (lcs N 0) Subgroup.topEquiv.toEquiv
    exact not_finite N
  -- Step B: `r ≤ 3`
  have hr_le3 : r ≤ 3 := by
    by_contra h4
    have hr4 : 4 ≤ r := by omega
    let i0 : Fin r := ⟨0, by omega⟩
    let i1 : Fin r := ⟨1, by omega⟩
    let i2 : Fin r := ⟨2, by omega⟩
    let i3 : Fin r := ⟨3, by omega⟩
    let M : ℕ := max (max ((cayleyGraph T).dist 1 (u i0)) ((cayleyGraph T).dist 1 (u i1)))
                     (max ((cayleyGraph T).dist 1 (u i2)) ((cayleyGraph T).dist 1 (u i3))) + 1
    apply not_subquartic_of_quartic_injection T hvol (4 * M) (by omega) _ hconn
    intro m hm1
    refine ⟨fun p => u i0 ^ p.1.val * u i1 ^ p.2.1.val * u i2 ^ p.2.2.1.val * u i3 ^ p.2.2.2.val, ?_, ?_⟩
    · intro p q hpq
      have hπeq := congrArg π hpq
      simp only [hπ_mul, hπ_pow, hu] at hπeq
      have hcoord : ∀ (k : Fin r),
          (p.1.val : ℤ) * ((Pi.single i0 (1 : ℤ) : Fin r → ℤ) k) +
          (p.2.1.val : ℤ) * ((Pi.single i1 (1 : ℤ) : Fin r → ℤ) k) +
          (p.2.2.1.val : ℤ) * ((Pi.single i2 (1 : ℤ) : Fin r → ℤ) k) +
          (p.2.2.2.val : ℤ) * ((Pi.single i3 (1 : ℤ) : Fin r → ℤ) k) =
          (q.1.val : ℤ) * ((Pi.single i0 (1 : ℤ) : Fin r → ℤ) k) +
          (q.2.1.val : ℤ) * ((Pi.single i1 (1 : ℤ) : Fin r → ℤ) k) +
          (q.2.2.1.val : ℤ) * ((Pi.single i2 (1 : ℤ) : Fin r → ℤ) k) +
          (q.2.2.2.val : ℤ) * ((Pi.single i3 (1 : ℤ) : Fin r → ℤ) k) := by
        intro k
        have := congrFun hπeq k
        simpa [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] using this
      have h0 := hcoord i0
      have h1 := hcoord i1
      have h2 := hcoord i2
      have h3 := hcoord i3
      simp [i0, i1, i2, i3] at h0 h1 h2 h3
      rcases p with ⟨p0, p1, p2, p3⟩
      rcases q with ⟨q0, q1, q2, q3⟩
      ext <;> dsimp only <;> omega
    · intro p
      have h0 : (cayleyGraph T).dist 1 (u i0 ^ p.1.val) ≤ m * M := by
        calc _ ≤ p.1.val * (cayleyGraph T).dist 1 (u i0) := cayley_dist_pow_le T hconn _ _
          _ ≤ m * M := Nat.mul_le_mul p.1.isLt.le (by omega)
      have h1 : (cayleyGraph T).dist 1 (u i1 ^ p.2.1.val) ≤ m * M := by
        calc _ ≤ p.2.1.val * (cayleyGraph T).dist 1 (u i1) := cayley_dist_pow_le T hconn _ _
          _ ≤ m * M := Nat.mul_le_mul p.2.1.isLt.le (by omega)
      have h2 : (cayleyGraph T).dist 1 (u i2 ^ p.2.2.1.val) ≤ m * M := by
        calc _ ≤ p.2.2.1.val * (cayleyGraph T).dist 1 (u i2) := cayley_dist_pow_le T hconn _ _
          _ ≤ m * M := Nat.mul_le_mul p.2.2.1.isLt.le (by omega)
      have h3 : (cayleyGraph T).dist 1 (u i3 ^ p.2.2.2.val) ≤ m * M := by
        calc _ ≤ p.2.2.2.val * (cayleyGraph T).dist 1 (u i3) := cayley_dist_pow_le T hconn _ _
          _ ≤ m * M := Nat.mul_le_mul p.2.2.2.isLt.le (by omega)
      have hd1 := cayley_dist_mul_le T hconn (u i0 ^ p.1.val * u i1 ^ p.2.1.val * u i2 ^ p.2.2.1.val) (u i3 ^ p.2.2.2.val)
      have hd2 := cayley_dist_mul_le T hconn (u i0 ^ p.1.val * u i1 ^ p.2.1.val) (u i2 ^ p.2.2.1.val)
      have hd3 := cayley_dist_mul_le T hconn (u i0 ^ p.1.val) (u i1 ^ p.2.1.val)
      linarith
  -- Step C: `lcs N 1` is finite (otherwise Heisenberg lower bound gives `≥ c R^4`)
  have hlcs1_fin : Finite (lcs N 1) := by
    apply lcs_finite_of_quotient_finite 1
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let Q₁ := (lcs N 1).map (QuotientGroup.mk' (lcs N 2))
    letI : CommGroup Q₁ := { (inferInstance : Group Q₁) with mul_comm := lcs_quotient_abelian 1 }
    obtain ⟨F1, hF1⟩ := lcs_quotient_fg (N := N) 1
    haveI : Group.FG Q₁ := by
      let F1Q : Finset Q₁ := F1.image (fun x : lcs N 1 => (⟨QuotientGroup.mk' (lcs N 2) (x : N), ⟨x.1, x.2, rfl⟩⟩ : Q₁))
      refine (fg_iff_finset Q₁).mpr ⟨F1Q, ?_⟩
      rw [eq_top_iff]
      rintro ⟨y, hy⟩ _
      have hy' : y ∈ Subgroup.closure ((fun x : lcs N 1 => QuotientGroup.mk' (lcs N 2) (x : N)) '' (F1 : Set (lcs N 1))) := by
        rw [hF1]; exact hy
      let K := Subgroup.closure (F1Q : Set Q₁)
      have hsub : Subgroup.closure ((fun x : lcs N 1 => QuotientGroup.mk' (lcs N 2) (x : N)) '' (F1 : Set (lcs N 1))) ≤ K.map Q₁.subtype := by
        rw [Subgroup.closure_le]
        rintro z ⟨x, hx, rfl⟩
        refine ⟨⟨QuotientGroup.mk' (lcs N 2) (x : N), ⟨x.1, x.2, rfl⟩⟩, ?_, rfl⟩
        apply Subgroup.subset_closure
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_coe.mp hx, rfl⟩)
      obtain ⟨z, hz, hzval⟩ := hsub hy'
      have hzeq : z = ⟨y, hy⟩ := Subtype.ext hzval
      rwa [← hzeq]
    haveI : AddGroup.FG (Additive Q₁) := by
      obtain ⟨S1, hS1⟩ := (fg_iff_finset Q₁).mp (inferInstance : Group.FG Q₁)
      refine AddGroup.fg_iff.mpr ⟨(S1.image Additive.ofMul : Finset (Additive Q₁)), ?_, Finset.finite_toSet _⟩
      rw [eq_top_iff]
      intro x _
      have hx : Additive.toMul x ∈ Subgroup.closure (S1 : Set Q₁) := by rw [hS1]; trivial
      have hcl : Additive.ofMul (Additive.toMul x) ∈
          AddSubgroup.closure ((S1.image Additive.ofMul : Finset (Additive Q₁)) : Set (Additive Q₁)) := by
        refine Subgroup.closure_induction
          (p := fun y _ => Additive.ofMul y ∈ AddSubgroup.closure ((S1.image Additive.ofMul : Finset (Additive Q₁)) : Set (Additive Q₁)))
          ?_ ?_ ?_ ?_ hx
        · intro s hs
          apply AddSubgroup.subset_closure
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
        · exact AddSubgroup.zero_mem _
        · intro a b _ _ ha hb; exact AddSubgroup.add_mem _ ha hb
        · intro a _ ha; exact AddSubgroup.neg_mem _ ha
      exact hcl
    obtain ⟨s, ι₁, hFι₁, p₁, hp₁, exp₁, ⟨e₁⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (Additive Q₁)
    letI : Fintype ι₁ := hFι₁
    haveI : ∀ i : ι₁, NeZero (p₁ i ^ exp₁ i) := fun i => ⟨pow_ne_zero _ (hp₁ i).ne_zero⟩
    let Tors₁ := ⨁ i : ι₁, ZMod (p₁ i ^ exp₁ i)
    haveI : Finite Tors₁ :=
      Finite.of_equiv (∀ i : ι₁, ZMod (p₁ i ^ exp₁ i)) (DFinsupp.equivFunOnFintype).symm
    have hs_pos : 0 < s := by
      by_contra hs0
      have hs0' : s = 0 := by omega
      subst hs0'
      haveI : Finite (Fin 0 →₀ ℤ) :=
        Finite.of_equiv (Fin 0 → ℤ) Finsupp.equivFunOnFinite.symm
      haveI : Finite (Additive Q₁) := Finite.of_equiv _ e₁.symm.toEquiv
      have : Finite Q₁ := Finite.of_equiv (Additive Q₁) Additive.toMul
      exact not_finite Q₁
    let i₀ : Fin s := ⟨0, hs_pos⟩
    let φ₁Add : Additive Q₁ →+ ℤ :=
      (Finsupp.applyAddHom i₀).comp ((AddMonoidHom.fst (Fin s →₀ ℤ) Tors₁).comp e₁.toAddMonoidHom)
    let φ₁ : Q₁ →* Multiplicative ℤ := addToMulHom φ₁Add
    have hφ₁_surj : Function.Surjective φ₁ := by
      intro z
      let v : (Fin s →₀ ℤ) × Tors₁ := (Finsupp.single i₀ (Multiplicative.toAdd z), 0)
      refine ⟨Additive.toMul (e₁.symm v), ?_⟩
      change Multiplicative.ofAdd ((Finsupp.applyAddHom i₀) (e₁ (e₁.symm v)).1) = z
      rw [e₁.apply_symm_apply]
      simp [v]
    let B : N → N → ℤ := fun x y =>
      Multiplicative.toAdd (φ₁ ⟨QuotientGroup.mk' (lcs N 2) ⁅x, y⁆,
        ⟨⁅x, y⁆, lcs_comm_mem (Subgroup.mem_top x) y, rfl⟩⟩)
    have hB_mul_left : ∀ x₁ x₂ y : N, B (x₁ * x₂) y = B x₁ y + B x₂ y := by
      intro x₁ x₂ y
      have hm := mk_comm_mul_left (k := 0) (Subgroup.mem_top x₁) (Subgroup.mem_top x₂) y
      have hQ : (⟨QuotientGroup.mk' (lcs N 2) ⁅x₁ * x₂, y⁆,
          ⟨⁅x₁ * x₂, y⁆, lcs_comm_mem (Subgroup.mem_top _) y, rfl⟩⟩ : Q₁) =
          ⟨QuotientGroup.mk' (lcs N 2) ⁅x₁, y⁆, ⟨⁅x₁, y⁆, lcs_comm_mem (Subgroup.mem_top _) y, rfl⟩⟩ *
          ⟨QuotientGroup.mk' (lcs N 2) ⁅x₂, y⁆, ⟨⁅x₂, y⁆, lcs_comm_mem (Subgroup.mem_top _) y, rfl⟩⟩ :=
        Subtype.ext hm
      change Multiplicative.toAdd (φ₁ _) = _
      rw [hQ, map_mul, toAdd_mul]
    have hB_mul_right : ∀ x y₁ y₂ : N, B x (y₁ * y₂) = B x y₁ + B x y₂ := by
      intro x y₁ y₂
      have hm := mk_comm_mul_right (k := 0) (Subgroup.mem_top x) y₁ y₂
      have hQ : (⟨QuotientGroup.mk' (lcs N 2) ⁅x, y₁ * y₂⁆,
          ⟨⁅x, y₁ * y₂⁆, lcs_comm_mem (Subgroup.mem_top _) _, rfl⟩⟩ : Q₁) =
          ⟨QuotientGroup.mk' (lcs N 2) ⁅x, y₁⁆, ⟨⁅x, y₁⁆, lcs_comm_mem (Subgroup.mem_top _) _, rfl⟩⟩ *
          ⟨QuotientGroup.mk' (lcs N 2) ⁅x, y₂⁆, ⟨⁅x, y₂⁆, lcs_comm_mem (Subgroup.mem_top _) _, rfl⟩⟩ :=
        Subtype.ext hm
      change Multiplicative.toAdd (φ₁ _) = _
      rw [hQ, map_mul, toAdd_mul]
    have hB_one_left : ∀ y : N, B 1 y = 0 := by
      intro y
      have h := hB_mul_left 1 1 y
      simp only [one_mul] at h
      omega
    have hB_one_right : ∀ x : N, B x 1 = 0 := by
      intro x
      have h := hB_mul_right x 1 1
      simp only [mul_one] at h
      omega
    have hB_inv_left : ∀ x y : N, B x⁻¹ y = -B x y := by
      intro x y
      have h := hB_mul_left x x⁻¹ y
      rw [mul_inv_cancel, hB_one_left] at h
      omega
    have hB_inv_right : ∀ x y : N, B x y⁻¹ = -B x y := by
      intro x y
      have h := hB_mul_right x y y⁻¹
      rw [mul_inv_cancel, hB_one_right] at h
      omega
    have hB_pow_left : ∀ (x y : N) (n : ℕ), B (x ^ n) y = (n : ℤ) * B x y := by
      intro x y n
      induction n with
      | zero => simp [hB_one_left]
      | succ n ih => rw [pow_succ, hB_mul_left, ih]; push_cast; ring
    have hB_pow_right : ∀ (x y : N) (n : ℕ), B x (y ^ n) = (n : ℤ) * B x y := by
      intro x y n
      induction n with
      | zero => simp [hB_one_right]
      | succ n ih => rw [pow_succ, hB_mul_right, ih]; push_cast; ring
    have hB_zpow_left : ∀ (x y : N) (n : ℤ), B (x ^ n) y = n * B x y := by
      intro x y n
      cases n with
      | ofNat k => simpa using hB_pow_left x y k
      | negSucc k => rw [zpow_negSucc, hB_inv_left, hB_pow_left, Int.negSucc_eq]; push_cast; ring
    have hB_zpow_right : ∀ (x y : N) (n : ℤ), B x (y ^ n) = n * B x y := by
      intro x y n
      cases n with
      | ofNat k => simpa using hB_pow_right x y k
      | negSucc k => rw [zpow_negSucc, hB_inv_right, hB_pow_right, Int.negSucc_eq]; push_cast; ring
    have hB_self : ∀ x : N, B x x = 0 := by
      intro x
      have h1 : ⁅x, x⁆ = 1 := by simp [commutatorElement_def]
      have hQ : (⟨QuotientGroup.mk' (lcs N 2) ⁅x, x⁆,
          ⟨⁅x, x⁆, lcs_comm_mem (Subgroup.mem_top x) x, rfl⟩⟩ : Q₁) = 1 := by
        ext; change QuotientGroup.mk' (lcs N 2) ⁅x, x⁆ = 1; rw [h1, map_one]
      change Multiplicative.toAdd (φ₁ _) = 0
      rw [hQ, map_one, toAdd_one]
    letI : Fintype ((MonoidHom.ker π₀).map (QuotientGroup.mk' (lcs N 1))) :=
      Fintype.ofFinite _
    let eK : ℕ := Fintype.card ((MonoidHom.ker π₀).map (QuotientGroup.mk' (lcs N 1)))
    have heK_pos : 0 < eK := Fintype.card_pos
    have hker_pow : ∀ x ∈ MonoidHom.ker π₀, x ^ eK ∈ lcs N 1 := by
      intro x hx
      let y : (MonoidHom.ker π₀).map (QuotientGroup.mk' (lcs N 1)) :=
        ⟨QuotientGroup.mk' (lcs N 1) x, ⟨x, hx, rfl⟩⟩
      have hy : y ^ eK = 1 := pow_card_eq_one
      have hyval : (QuotientGroup.mk' (lcs N 1) x) ^ eK = 1 := congrArg Subtype.val hy
      rw [← map_pow] at hyval
      exact (QuotientGroup.eq_one_iff _).mp hyval
    have hB_ker_left : ∀ x ∈ MonoidHom.ker π₀, ∀ y : N, B x y = 0 := by
      intro x hx y
      have hx_e : x ^ eK ∈ lcs N 1 := hker_pow x hx
      have hcomm2 : ⁅x ^ eK, y⁆ ∈ lcs N 2 := lcs_comm_mem hx_e y
      have hQ : (⟨QuotientGroup.mk' (lcs N 2) ⁅x ^ eK, y⁆,
          ⟨⁅x ^ eK, y⁆, lcs_comm_mem (Subgroup.mem_top _) y, rfl⟩⟩ : Q₁) = 1 := by
        ext; exact (QuotientGroup.eq_one_iff _).mpr hcomm2
      have h0 : B (x ^ eK) y = 0 := by
        change Multiplicative.toAdd (φ₁ _) = 0
        rw [hQ, map_one, toAdd_one]
      rw [hB_pow_left] at h0
      have heK_ne : (eK : ℤ) ≠ 0 := by exact_mod_cast heK_pos.ne'
      exact (mul_eq_zero.mp h0).resolve_left heK_ne
    have hB_ker_right : ∀ x : N, ∀ y ∈ MonoidHom.ker π₀, B x y = 0 := by
      intro x y hy
      have hy_e : y ^ eK ∈ lcs N 1 := hker_pow y hy
      have hcomm2 : ⁅x, y ^ eK⁆ ∈ lcs N 2 := by
        have hinv : ⁅y ^ eK, x⁆ ∈ lcs N 2 := lcs_comm_mem hy_e x
        have heq : ⁅x, y ^ eK⁆ = ⁅y ^ eK, x⁆⁻¹ := by simp [commutatorElement_def, mul_assoc]
        rw [heq]; exact (lcs N 2).inv_mem hinv
      have hQ : (⟨QuotientGroup.mk' (lcs N 2) ⁅x, y ^ eK⁆,
          ⟨⁅x, y ^ eK⁆, lcs_comm_mem (Subgroup.mem_top _) _, rfl⟩⟩ : Q₁) = 1 := by
        ext; exact (QuotientGroup.eq_one_iff _).mpr hcomm2
      have h0 : B x (y ^ eK) = 0 := by
        change Multiplicative.toAdd (φ₁ _) = 0
        rw [hQ, map_one, toAdd_one]
      rw [hB_pow_right] at h0
      have heK_ne : (eK : ℤ) ≠ 0 := by exact_mod_cast heK_pos.ne'
      exact (mul_eq_zero.mp h0).resolve_left heK_ne
    have hex_B_ne : ∃ x y : N, B x y ≠ 0 := by
      by_contra hall0
      have hall0' : ∀ x y : N, B x y = 0 := by
        intro x y; by_contra hne; exact hall0 ⟨x, y, hne⟩
      obtain ⟨q, hq⟩ := hφ₁_surj (Multiplicative.ofAdd (1 : ℤ))
      rcases q with ⟨_, ⟨w, hw, rfl⟩⟩
      have hmem_ker : ∀ z (hz : z ∈ lcs N 1),
          (⟨QuotientGroup.mk' (lcs N 2) z, ⟨z, hz, rfl⟩⟩ : Q₁) ∈ MonoidHom.ker φ₁ := by
        intro z hz
        have hz' : z ∈ (⊤ : Subgroup N).lowerCentralSeries 1 := hz
        rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hz'
        refine Subgroup.closure_induction
          (p := fun z _ => ∀ hzl : z ∈ lcs N 1,
            (⟨QuotientGroup.mk' (lcs N 2) z, ⟨z, hzl, rfl⟩⟩ : Q₁) ∈ MonoidHom.ker φ₁)
          ?_ ?_ ?_ ?_ hz' hz
        · rintro _ ⟨a, _, b, _, rfl⟩ _
          rw [MonoidHom.mem_ker]
          apply Multiplicative.toAdd.injective
          simpa [B] using hall0' a b
        · intro _
          rw [MonoidHom.mem_ker]
          have hQ1 : (⟨QuotientGroup.mk' (lcs N 2) 1, ⟨1, (lcs N 1).one_mem, rfl⟩⟩ : Q₁) = 1 := by
            ext; exact map_one _
          rw [hQ1, map_one]
        · intro a b ha hb iha ihb hmul
          have hal : a ∈ lcs N 1 := (Subgroup.mem_lowerCentralSeries_succ_iff ⊤ 0 a).mpr ha
          have hbl : b ∈ lcs N 1 := (Subgroup.mem_lowerCentralSeries_succ_iff ⊤ 0 b).mpr hb
          have h1 : (⟨QuotientGroup.mk' (lcs N 2) (a * b), ⟨a * b, hmul, rfl⟩⟩ : Q₁) =
              ⟨QuotientGroup.mk' (lcs N 2) a, ⟨a, hal, rfl⟩⟩ *
              ⟨QuotientGroup.mk' (lcs N 2) b, ⟨b, hbl, rfl⟩⟩ := by
            ext; exact map_mul _ a b
          rw [h1]; exact (MonoidHom.ker φ₁).mul_mem (iha hal) (ihb hbl)
        · intro a ha iha hinv
          have hal : a ∈ lcs N 1 := (Subgroup.mem_lowerCentralSeries_succ_iff ⊤ 0 a).mpr ha
          have h1 : (⟨QuotientGroup.mk' (lcs N 2) a⁻¹, ⟨a⁻¹, hinv, rfl⟩⟩ : Q₁) =
              (⟨QuotientGroup.mk' (lcs N 2) a, ⟨a, hal, rfl⟩⟩ : Q₁)⁻¹ := by
            ext; exact map_inv _ a
          rw [h1]; exact (MonoidHom.ker φ₁).inv_mem (iha hal)
      have hw0 : φ₁ ⟨QuotientGroup.mk' (lcs N 2) w, ⟨w, hw, rfl⟩⟩ = 1 :=
        MonoidHom.mem_ker.mp (hmem_ker w hw)
      have h10 : Multiplicative.ofAdd (1 : ℤ) = (1 : Multiplicative ℤ) := hq.symm.trans hw0
      have : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h10
      omega
    have hexpand : ∀ x : N, ∃ k ∈ MonoidHom.ker π₀,
        x = ((List.finRange r).map (fun i => u i ^ (π x i))).prod * k := by
      intro x
      let prod_u : N := ((List.finRange r).map (fun i => u i ^ (π x i))).prod
      refine ⟨prod_u⁻¹ * x, ?_, by dsimp [prod_u]; group⟩
      rw [MonoidHom.mem_ker]
      apply Multiplicative.toAdd.injective
      change π (prod_u⁻¹ * x) = 0
      rw [hπ_mul, hπ_inv]
      have hπ_prod : ∀ l : List (Fin r),
          π (l.map (fun i => u i ^ (π x i))).prod = (l.map (fun i => (π x i) • Pi.single i (1 : ℤ))).sum := by
        intro l
        induction l with
        | nil => simp [hπ_one]
        | cons a t ih =>
          simp only [List.map_cons, List.prod_cons, List.sum_cons, hπ_mul, hπ_zpow, hu, ih]
      have hπ_fin : π prod_u = π x := by
        dsimp [prod_u]
        rw [hπ_prod]
        ext j
        have hl : ∀ (l : List (Fin r → ℤ)), l.sum j = (l.map (fun f => f j)).sum := by
          intro l; induction l with
          | nil => simp
          | cons f t ih => simp [ih]
        rw [hl, List.map_map]
        change ((List.finRange r).map (fun i => ((π x i) • Pi.single i (1 : ℤ)) j)).sum = _
        rw [← Fin.sum_univ_def]
        simp [Pi.single_apply]
      rw [hπ_fin, neg_add_cancel]
    have hB_list_left : ∀ (l : List N) (y : N), B l.prod y = (l.map (fun a => B a y)).sum := by
      intro l y
      induction l with
      | nil => simp [hB_one_left]
      | cons a t ih => simp [hB_mul_left, ih]
    have hB_list_right : ∀ (x : N) (l : List N), B x l.prod = (l.map (fun b => B x b)).sum := by
      intro x l
      induction l with
      | nil => simp [hB_one_right]
      | cons b t ih => simp [hB_mul_right, ih]
    have hex_ij : ∃ i j : Fin r, i ≠ j ∧ B (u i) (u j) ≠ 0 := by
      obtain ⟨x, y, hxy⟩ := hex_B_ne
      obtain ⟨kx, hkx, hx_eq⟩ := hexpand x
      obtain ⟨ky, hky, hy_eq⟩ := hexpand y
      by_contra hall_ij
      have hall_u : ∀ i j : Fin r, B (u i) (u j) = 0 := by
        intro i j
        by_cases hij : i = j
        · subst hij; exact hB_self (u i)
        · by_contra hne; exact hall_ij ⟨i, j, hij, hne⟩
      have hBxy0 : B x y = 0 := by
        rw [hx_eq, hy_eq, hB_mul_left, hB_ker_left kx hkx, add_zero,
          hB_mul_right, hB_ker_right _ ky hky, add_zero, hB_list_left]
        apply List.sum_eq_zero
        intro z hz
        rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
        rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
        rw [hB_zpow_left, hB_list_right]
        have hsum0 : (List.map (fun b => B (u i) b) (List.map (fun j => u j ^ (π y j)) (List.finRange r))).sum = 0 := by
          apply List.sum_eq_zero
          intro w hw
          rcases List.mem_map.mp hw with ⟨b, hb, rfl⟩
          rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
          rw [hB_zpow_right, hall_u i j, mul_zero]
        rw [hsum0, mul_zero]
      exact hxy hBxy0
    obtain ⟨i, j, hij, hBij⟩ := hex_ij
    let a : N := u i
    let b : N := u j
    let Lab : ℕ := max ((cayleyGraph T).dist 1 a) ((cayleyGraph T).dist 1 b) + 1
    apply not_subquartic_of_quartic_injection T hvol (10 * Lab) (by omega) _ hconn
    intro m hm1
    refine ⟨fun p => a ^ p.1.val * b ^ p.2.1.val * ⁅a ^ p.2.2.1.val, b ^ m⁆ * ⁅a ^ p.2.2.2.val, b⁆, ?_, ?_⟩
    · intro p q hpq
      dsimp only at hpq
      have hπeq := congrArg π hpq
      simp only [hπ_mul, hπ_comm, add_zero, hπ_pow, a, b, hu] at hπeq
      have hci : (p.1.val : ℤ) = (q.1.val : ℤ) := by
        have := congrFun hπeq i
        simpa [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, hij] using this
      have hcj : (p.2.1.val : ℤ) = (q.2.1.val : ℤ) := by
        have := congrFun hπeq j
        simpa [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Ne.symm hij] using this
      have hp1 : p.1 = q.1 := Fin.ext (by omega)
      have hp2 : p.2.1 = q.2.1 := Fin.ext (by omega)
      rw [hp1, hp2] at hpq
      have hpq' : (a ^ q.1.val * b ^ q.2.1.val) * (⁅a ^ p.2.2.1.val, b ^ m⁆ * ⁅a ^ p.2.2.2.val, b⁆) =
                  (a ^ q.1.val * b ^ q.2.1.val) * (⁅a ^ q.2.2.1.val, b ^ m⁆ * ⁅a ^ q.2.2.2.val, b⁆) := by
        simpa only [mul_assoc] using hpq
      have hcomm_eq : ⁅a ^ p.2.2.1.val, b ^ m⁆ * ⁅a ^ p.2.2.2.val, b⁆ =
                      ⁅a ^ q.2.2.1.val, b ^ m⁆ * ⁅a ^ q.2.2.2.val, b⁆ :=
        mul_left_cancel hpq'
      have hmem1 : ∀ (k1 k2 : ℕ), ⁅a ^ k1, b ^ k2⁆ ∈ lcs N 1 :=
        fun k1 k2 => lcs_comm_mem (Subgroup.mem_top _) _
      have hmem1' : ∀ (k1 : ℕ), ⁅a ^ k1, b⁆ ∈ lcs N 1 :=
        fun k1 => lcs_comm_mem (Subgroup.mem_top _) _
      have hQeq : (⟨QuotientGroup.mk' (lcs N 2) ⁅a ^ p.2.2.1.val, b ^ m⁆,
            ⟨_, hmem1 _ _, rfl⟩⟩ : Q₁) *
          ⟨QuotientGroup.mk' (lcs N 2) ⁅a ^ p.2.2.2.val, b⁆, ⟨_, hmem1' _, rfl⟩⟩ =
          ⟨QuotientGroup.mk' (lcs N 2) ⁅a ^ q.2.2.1.val, b ^ m⁆, ⟨_, hmem1 _ _, rfl⟩⟩ *
          ⟨QuotientGroup.mk' (lcs N 2) ⁅a ^ q.2.2.2.val, b⁆, ⟨_, hmem1' _, rfl⟩⟩ := by
        ext
        simp only [Subgroup.coe_mul, ← map_mul, hcomm_eq]
      have hφeq := congrArg (fun x => Multiplicative.toAdd (φ₁ x)) hQeq
      simp only [map_mul, toAdd_mul] at hφeq
      have heval : ∀ (k1 k2 : ℕ),
          Multiplicative.toAdd (φ₁ ⟨QuotientGroup.mk' (lcs N 2) ⁅a ^ k1, b ^ k2⁆, ⟨_, hmem1 _ _, rfl⟩⟩) =
          (k1 : ℤ) * (k2 : ℤ) * B a b := by
        intro k1 k2
        change B (a ^ k1) (b ^ k2) = _
        rw [hB_pow_left, hB_pow_right]; ring
      have heval1 : ∀ (k1 : ℕ),
          Multiplicative.toAdd (φ₁ ⟨QuotientGroup.mk' (lcs N 2) ⁅a ^ k1, b⁆, ⟨_, hmem1' k1, rfl⟩⟩) =
          (k1 : ℤ) * B a b := by
        intro k1
        change B (a ^ k1) b = _
        rw [hB_pow_left]
      rw [heval, heval, heval1, heval1] at hφeq
      have hfac : ((p.2.2.1.val : ℤ) * (m : ℤ) + (p.2.2.2.val : ℤ)) * B a b =
                  ((q.2.2.1.val : ℤ) * (m : ℤ) + (q.2.2.2.val : ℤ)) * B a b := by linarith
      have hlin : (p.2.2.1.val : ℤ) * (m : ℤ) + (p.2.2.2.val : ℤ) =
                  (q.2.2.1.val : ℤ) * (m : ℤ) + (q.2.2.2.val : ℤ) :=
        mul_right_cancel₀ hBij hfac
      have hlinN : p.2.2.1.val * m + p.2.2.2.val = q.2.2.1.val * m + q.2.2.2.val := by omega
      have hsp := p.2.2.2.isLt
      have hsq := q.2.2.2.isLt
      have hqeq : p.2.2.1.val = q.2.2.1.val := by
        have h1 : (m * p.2.2.1.val + p.2.2.2.val) / m = (m * q.2.2.1.val + q.2.2.2.val) / m := by
          rw [Nat.mul_comm m p.2.2.1.val, Nat.mul_comm m q.2.2.1.val, hlinN]
        rw [Nat.mul_add_div (by omega : 0 < m), Nat.mul_add_div (by omega : 0 < m),
            Nat.div_eq_of_lt hsp, Nat.div_eq_of_lt hsq] at h1
        omega
      have hseq : p.2.2.2.val = q.2.2.2.val := by
        rw [hqeq] at hlinN
        omega
      rcases p with ⟨p0, p1, p2, p3⟩
      rcases q with ⟨q0, q1, q2, q3⟩
      simp only [Prod.mk.injEq] at *
      exact ⟨hp1, hp2, Fin.ext hqeq, Fin.ext hseq⟩
    · intro p
      have hda : (cayleyGraph T).dist 1 a ≤ Lab := by omega
      have hdb : (cayleyGraph T).dist 1 b ≤ Lab := by omega
      have hcomm_dist : ∀ x y : N, (cayleyGraph T).dist 1 ⁅x, y⁆ ≤
          2 * (cayleyGraph T).dist 1 x + 2 * (cayleyGraph T).dist 1 y := by
        intro x y
        rw [commutatorElement_def]
        have h1 := cayley_dist_mul_le T hconn (x * y * x⁻¹) y⁻¹
        have h2 := cayley_dist_mul_le T hconn (x * y) x⁻¹
        have h3 := cayley_dist_mul_le T hconn x y
        have hi1 := cayley_dist_inv T hconn y
        have hi2 := cayley_dist_inv T hconn x
        omega
      have h1 : (cayleyGraph T).dist 1 (a ^ p.1.val) ≤ m * Lab :=
        (cayley_dist_pow_le T hconn a _).trans (Nat.mul_le_mul p.1.isLt.le hda)
      have h2 : (cayleyGraph T).dist 1 (b ^ p.2.1.val) ≤ m * Lab :=
        (cayley_dist_pow_le T hconn b _).trans (Nat.mul_le_mul p.2.1.isLt.le hdb)
      have h3 : (cayleyGraph T).dist 1 (a ^ p.2.2.1.val) ≤ m * Lab :=
        (cayley_dist_pow_le T hconn a _).trans (Nat.mul_le_mul p.2.2.1.isLt.le hda)
      have h4 : (cayleyGraph T).dist 1 (b ^ m) ≤ m * Lab :=
        (cayley_dist_pow_le T hconn b m).trans (Nat.mul_le_mul_left m hdb)
      have h5 : (cayleyGraph T).dist 1 (a ^ p.2.2.2.val) ≤ m * Lab :=
        (cayley_dist_pow_le T hconn a _).trans (Nat.mul_le_mul p.2.2.2.isLt.le hda)
      have h6 : (cayleyGraph T).dist 1 b ≤ m * Lab := by nlinarith
      have hc1 := hcomm_dist (a ^ p.2.2.1.val) (b ^ m)
      have hc2 := hcomm_dist (a ^ p.2.2.2.val) b
      have hm1 := cayley_dist_mul_le T hconn (a ^ p.1.val * b ^ p.2.1.val * ⁅a ^ p.2.2.1.val, b ^ m⁆) ⁅a ^ p.2.2.2.val, b⁆
      have hm2 := cayley_dist_mul_le T hconn (a ^ p.1.val * b ^ p.2.1.val) ⁅a ^ p.2.2.1.val, b ^ m⁆
      have hm3 := cayley_dist_mul_le T hconn (a ^ p.1.val) (b ^ p.2.1.val)
      linarith
  -- Step D: `ker π₀` is finite, so `π : N → (Fin r → ℤ)` is a quasi-isometry!
  have hker_fin : Finite (MonoidHom.ker π₀) :=
    finite_of_quotient_and_sub_finite hlcs1_fin hker_quot_fin
  letI : Fintype (MonoidHom.ker π₀) := Fintype.ofFinite _
  refine ⟨r, hr_pos, hr_le3, ?_⟩
  let A1N : ℕ := T.sup (fun t => ∑ i : Fin r, (π t i).natAbs) + 1
  let A1 : ℝ := (A1N : ℝ)
  let A2 : ℕ := (Finset.univ : Finset (Fin r)).sup (fun i => (cayleyGraph T).dist 1 (u i)) + 1
  let BK : ℕ := (Finset.univ : Finset (MonoidHom.ker π₀)).sup (fun k => (cayleyGraph T).dist 1 (k : N))
  let A : ℝ := max A1 (A2 : ℝ)
  have hA1_ge : 1 ≤ A1 := by
    dsimp [A1]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hA_ge : 1 ≤ A := le_trans hA1_ge (le_max_left _ _)
  have hApos : 0 < A := by linarith
  let B : ℝ := (BK : ℝ)
  refine ⟨π, A, B, hA_ge, by positivity, ?_, ?_⟩
  · intro x y
    constructor
    · let g : N := x⁻¹ * y
      let prod_u : N := ((List.finRange r).map (fun i => u i ^ (π g i))).prod
      have hπ_prod : ∀ l : List (Fin r),
          π (l.map (fun i => u i ^ (π g i))).prod = (l.map (fun i => (π g i) • Pi.single i (1 : ℤ))).sum := by
        intro l
        induction l with
        | nil => simp [hπ_one]
        | cons a t ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, hπ_mul, hπ_zpow, hu, ih]
      have hπ_eq : π prod_u = π g := by
        dsimp [prod_u]
        rw [hπ_prod]
        ext j
        have hl : ∀ (l : List (Fin r → ℤ)), l.sum j = (l.map (fun f => f j)).sum := by
          intro l; induction l with
          | nil => simp
          | cons f t ih => simp [ih]
        rw [hl, List.map_map]
        change ((List.finRange r).map (fun i => ((π g i) • Pi.single i (1 : ℤ)) j)).sum = _
        rw [← Fin.sum_univ_def]
        simp [Pi.single_apply]
      have hk_mem : prod_u⁻¹ * g ∈ MonoidHom.ker π₀ := by
        rw [MonoidHom.mem_ker]
        apply Multiplicative.toAdd.injective
        change π (prod_u⁻¹ * g) = 0
        rw [hπ_mul, hπ_inv, hπ_eq, neg_add_cancel]
      have hdk : (cayleyGraph T).dist 1 (prod_u⁻¹ * g) ≤ BK :=
        Finset.le_sup (f := fun k : MonoidHom.ker π₀ => (cayleyGraph T).dist 1 (k : N))
          (Finset.mem_univ ⟨prod_u⁻¹ * g, hk_mem⟩)
      have hd_prod : (cayleyGraph T).dist 1 prod_u ≤
          A2 * ∑ i : Fin r, (π g i).natAbs := by
        have h1 := cayley_dist_list_prod_le T hconn (List.finRange r) (fun i => u i ^ (π g i))
        have h2 : ((List.finRange r).map (fun i => (cayleyGraph T).dist 1 (u i ^ (π g i)))).sum =
            ∑ i : Fin r, (cayleyGraph T).dist 1 (u i ^ (π g i)) := by
          rw [← Fin.sum_univ_def]
        rw [h2] at h1
        refine h1.trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        calc (cayleyGraph T).dist 1 (u i ^ (π g i))
            ≤ (π g i).natAbs * (cayleyGraph T).dist 1 (u i) := cayley_dist_zpow_le T hconn _ _
          _ ≤ (π g i).natAbs * A2 := Nat.mul_le_mul_left _ (by
              have := Finset.le_sup (f := fun i : Fin r => (cayleyGraph T).dist 1 (u i)) (Finset.mem_univ i)
              omega)
          _ = A2 * (π g i).natAbs := Nat.mul_comm _ _
      have hdxy : (cayleyGraph T).dist x y ≤ A2 * (∑ i : Fin r, (π g i).natAbs) + BK := by
        rw [cayley_dist_eq_one T hconn]
        have hg_eq : x⁻¹ * y = prod_u * (prod_u⁻¹ * g) := by dsimp [g]; group
        rw [hg_eq]
        exact (cayley_dist_mul_le T hconn prod_u (prod_u⁻¹ * g)).trans (Nat.add_le_add hd_prod hdk)
      have hlat_eq : latticeDistance (π x) (π y) = ((∑ i : Fin r, (π g i).natAbs : ℕ) : ℝ) := by
        unfold latticeDistance
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpi : π g i = π y i - π x i := by
          simp [g, hπ_mul, hπ_inv, sub_eq_add_neg, add_comm]
        rw [hpi, show π x i - π y i = -(π y i - π x i) by ring, Int.natAbs_neg]
      have hdxyR : ((cayleyGraph T).dist x y : ℝ) ≤ (A2 : ℝ) * latticeDistance (π x) (π y) + B := by
        rw [hlat_eq]
        have hcast : ((cayleyGraph T).dist x y : ℝ) ≤
            ((A2 * (∑ i : Fin r, (π g i).natAbs) + BK : ℕ) : ℝ) := by exact_mod_cast hdxy
        push_cast at hcast
        simpa [B] using hcast
      have hA2_le_A : (A2 : ℝ) ≤ A := le_max_right _ _
      have hlat_nn : 0 ≤ latticeDistance (π x) (π y) := by
        unfold latticeDistance; positivity
      have hmul : (A2 : ℝ) * latticeDistance (π x) (π y) ≤ A * latticeDistance (π x) (π y) :=
        mul_le_mul_of_nonneg_right hA2_le_A hlat_nn
      have hdiv : ((cayleyGraph T).dist x y : ℝ) / A ≤ latticeDistance (π x) (π y) + B / A := by
        rw [div_le_iff₀ hApos]
        have : (latticeDistance (π x) (π y) + B / A) * A = A * latticeDistance (π x) (π y) + B := by
          field_simp
        linarith
      have hBA : B / A ≤ B := div_le_self (by positivity) hA_ge
      linarith
    · have hstep : ∀ a b : N, (cayleyGraph T).Adj a b → latticeDistance (π a) (π b) ≤ A1 := by
        intro a b hadj
        have hadj' : a ≠ b ∧ (a⁻¹ * b ∈ T ∨ b⁻¹ * a ∈ T) := hadj
        have hdiff : ∀ t ∈ T, (∑ i : Fin r, ((π t i).natAbs : ℝ)) ≤ A1 := by
          intro t ht
          have hle : ∑ i : Fin r, (π t i).natAbs ≤ A1N := by
            have := Finset.le_sup (f := fun t => ∑ i : Fin r, (π t i).natAbs) ht
            omega
          have hleR : ((∑ i : Fin r, (π t i).natAbs : ℕ) : ℝ) ≤ (A1N : ℝ) := by exact_mod_cast hle
          push_cast at hleR
          exact hleR
        rcases hadj'.2 with hm | hm
        · have heq : latticeDistance (π a) (π b) = ∑ i : Fin r, ((π (a⁻¹ * b) i).natAbs : ℝ) := by
            unfold latticeDistance
            refine Finset.sum_congr rfl fun i _ => ?_
            have : π (a⁻¹ * b) i = π b i - π a i := by simp [hπ_mul, hπ_inv, sub_eq_add_neg, add_comm]
            rw [this, show π a i - π b i = -(π b i - π a i) by ring, Int.natAbs_neg]
          rw [heq]; exact hdiff (a⁻¹ * b) hm
        · have heq : latticeDistance (π a) (π b) = ∑ i : Fin r, ((π (b⁻¹ * a) i).natAbs : ℝ) := by
            unfold latticeDistance
            refine Finset.sum_congr rfl fun i _ => ?_
            have : π (b⁻¹ * a) i = π a i - π b i := by simp [hπ_mul, hπ_inv, sub_eq_add_neg, add_comm]
            rw [this]
          rw [heq]; exact hdiff (b⁻¹ * a) hm
      have hwalk_aux : ∀ {a b : N} (p : (cayleyGraph T).Walk a b),
          latticeDistance (π a) (π b) ≤ A1 * (p.length : ℝ) := by
        intro a b p
        induction p with
        | nil =>
          simp only [Walk.length_nil, Nat.cast_zero, mul_zero]
          unfold latticeDistance; simp
        | @cons a b c hadj p ih =>
          simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
          have htri := latticeDistance_triangle (π a) (π b) (π c)
          have hs := hstep a b hadj
          linarith
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
      have hwalk : latticeDistance (π x) (π y) ≤ A1 * ((cayleyGraph T).dist x y : ℝ) := by
        simpa only [hp] using hwalk_aux p
      have hA1_le_A : A1 ≤ A := le_max_left _ _
      have hmul : A1 * ((cayleyGraph T).dist x y : ℝ) ≤ A * ((cayleyGraph T).dist x y : ℝ) :=
        mul_le_mul_of_nonneg_right hA1_le_A (Nat.cast_nonneg _)
      have hBnn : 0 ≤ B := by positivity
      linarith
  · intro z
    obtain ⟨x, hx⟩ := hsurj (Multiplicative.ofAdd z)
    refine ⟨x, ?_⟩
    have hπx : π x = z := by simp [π, hx]
    rw [hπx]
    unfold latticeDistance
    simp only [sub_self, Int.natAbs_zero, Nat.cast_zero, Finset.sum_const_zero]
    positivity

end NilpotentQI

theorem prove_H3 : OMA.R_mo_510858_R1_H2_R1_H2_R1.H3 := by
  intro V _ G _ v hc hvol4 ⟨Γ, _, S, ⟨N, hNfin, hNnilp⟩, hgenS, H, hHadj, hqiH⟩
  have hHeq : H = cayleyGraph S :=
    SimpleGraph.ext (funext fun g => funext fun h => propext (hHadj g h))
  subst hHeq
  have hqiG : QuasiIsometric G (cayleyGraph S) := hqiH
  haveI : Group.FG Γ := (fg_iff_finset Γ).mpr ⟨S, hgenS⟩
  haveI : N.FiniteIndex := hNfin
  haveI : Group.IsNilpotent N := hNnilp
  haveI : Group.FG N := Subgroup.fg_of_index_ne_zero N
  obtain ⟨T, hgenT⟩ := (fg_iff_finset N).mp (inferInstance : Group.FG N)
  have hqiST := qi_finiteIndex_subgroup S hgenS N T hgenT
  have hHT := cayley_connected T hgenT
  have hqiGN : QuasiIsometric G (cayleyGraph T) := qi_trans hHT hqiG hqiST
  haveI : Infinite N := infinite_of_qi hc hqiGN
  have hvolN := subquartic_transport v hc T hgenT hqiGN hvol4
  obtain ⟨k, hk1, hk3, hqiLat⟩ := nilpotent_subquartic_qi_lattice T hgenT hvolN
  exact ⟨k, hk1, hk3, qi_comp_lattice hqiGN hqiLat⟩


end OMA.P_mo_510858_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_510858_R1_H2_R1_H2_R1.H3 :=
  OMA.P_mo_510858_R1_H2_R1_H2_R1_H3.prove_H3
