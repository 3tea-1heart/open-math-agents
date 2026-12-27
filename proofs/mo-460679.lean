import OMAStatements.S_mo_460679

-- On the common subspace P = N-perp the curvature form is skew for I, J and K; the twistor statement follows since each structure squares to -1.
open OMA.S_mo_460679 Module LinearMap

variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

lemma R (L : Submodule ℝ (B × B)) : ∃ f : B →ₗ[ℝ] B, ∀ b ∈ L.map (fst ℝ B B), (b, f b) ∈ L := by
  let p := (fst ℝ B B).domRestrict L
  obtain ⟨g, h⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  obtain ⟨f, k⟩ := (snd ℝ B B ∘ₗ L.subtype ∘ₗ g).exists_extend
  refine ⟨f, ?_⟩
  rintro _ ⟨u, m, rfl⟩
  let x : range p := ⟨u.1, ⟨u, m⟩, rfl⟩
  have a : p (g x) = u.1 := congrArg Subtype.val (LinearMap.congr_fun h x)
  have b : f u.1 = (g x).1.2 := LinearMap.congr_fun k x
  change (u.1, f u.1) ∈ L
  rw [b, ← a]
  exact (g x).2

lemma D [FiniteDimensional ℝ B] (L : Submodule ℝ (B × B)) : finrank ℝ L = finrank ℝ (L.map (fst ℝ B B)) + finrank ℝ (L.comap (inr ℝ B B)) := by
  let e : ker ((fst ℝ B B).domRestrict L) ≃ₗ[ℝ] L.comap (inr ℝ B B) :=
    { toFun := fun a => ⟨a.1.1.2, by
        obtain ⟨⟨⟨b, f⟩, h⟩, rfl : b = 0⟩ := a
        exact h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun a => ⟨⟨(0, a), a.2⟩, rfl⟩
      left_inv := by rintro ⟨⟨⟨b, f⟩, h⟩, rfl : b = 0⟩; rfl
      right_inv := fun _ => rfl }
  rw [← e.finrank_eq, ← range_domRestrict, finrank_range_add_finrank_ker]

theorem OMA.solution : type_of% @OMA.S_mo_460679.main := by
  intro B _ _ _ I s o
  have k x y : (inner ℝ (I x) y : ℝ) = -inner ℝ x (I y) := by
    have := o x (I y)
    rw [s, inner_neg_right] at this
    linarith
  have w x y : (inner ℝ x (I y) : ℝ) = -inner ℝ y (I x) := by rw [← k, real_inner_comm]
  have t x y z (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) u : twistor I x y z (twistor I x y z u) = -u := by
    ext <;> simp [twistor, cI, cJ, cK, s]
    · linear_combination (norm := module) -(h • u.1)
    · linear_combination (norm := module) -(h • u.2)
  refine ⟨fun x y z h u v => ⟨t x y z h u, ?_⟩, fun L => ?_⟩
  · simp [metric, twistor, cI, cJ, cK, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, k, s]
    linear_combination (inner ℝ u.1 v.1 + inner ℝ u.2 v.2) * h
  obtain ⟨f, l⟩ := R L
  let N := L.comap (inr ℝ B B)
  have D : finrank ℝ L = finrank ℝ (L.map (fst ℝ B B)) + finrank ℝ N := D L
  have d {b c} (h : (b, c) ∈ L) {g} (i : g ∈ Nᗮ) : (inner ℝ c g : ℝ) = inner ℝ (f b) g := by
    have := i (c - f b) (by simpa [N] using L.sub_mem h (l b ⟨_, h, rfl⟩))
    rwa [inner_sub_left, sub_eq_zero] at this
  let a := (innerₗ B).compl₁₂ (f ∘ₗ fst ℝ B B) (snd ℝ B B)
  refine ⟨⟨(a - a.flip).domRestrict₁₂ _ _, fun u v x y h i => ?_, fun F h => LinearMap.ext₂ fun u v => h u v _ _ (l _ u.2.1) (l _ v.2.1)⟩, fun F h => ?_⟩
  · rw [d h v.2.2, d i u.2.2]
    rfl
  replace h u v := h u v _ _ (l _ u.2.1) (l _ v.2.1)
  have O := N.finrank_add_finrank_orthogonal
  constructor
  · rintro ⟨i, e⟩
    simp [metric, cI, cJ, cK, k] at i
    have M : L.map (fst ℝ B B) = Nᗮ := Submodule.eq_of_le_of_finrank_eq (by
      rintro _ ⟨u, m, rfl⟩ c hc
      simpa [real_inner_comm] using (i _ _ m 0 c hc).1) (by
        rw [D, finrank_prod] at e
        omega)
    rw [M] at l
    have J b (hb : b ∈ Nᗮ) : I b ∈ Nᗮ := fun c hc => by
      simpa [w c] using (i _ _ (l b hb) 0 c hc).2
    have S b (hb : b ∈ Nᗮ) c (hc : c ∈ Nᗮ) : (inner ℝ (f b) c : ℝ) = inner ℝ (f c) b ∧ (inner ℝ (f b) (I c) : ℝ) = inner ℝ (f c) (I b) := by
      have := i _ _ (l b hb) _ _ (l c hc)
      rw [real_inner_comm (f c) b, w b] at this
      constructor <;> linarith
    intro x y z e
    have E (u v : B × B) : u.1 ∈ Nᗮ ∧ u.2 ∈ Nᗮ → v.1 ∈ Nᗮ ∧ v.2 ∈ Nᗮ → a (twistor I x y z u) v - a v (twistor I x y z u) + (a u (twistor I x y z v) - a (twistor I x y z v) u) = 0 := by
      rintro ⟨h, i⟩ ⟨j, m⟩
      have r b (hb : b ∈ Nᗮ) c (hc : c ∈ Nᗮ) := (S _ (J b hb) c hc).1.trans (S _ hc _ hb).2
      simp [a, twistor, cI, cJ, cK, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      linear_combination x * (r _ h _ m - r _ j _ i) - z * (r _ i _ m - r _ m _ i) + y * ((S _ h _ j).1 - (S _ i _ m).1) - z * ((S _ i _ m).2 + (S _ h _ j).2)
    have m u (h : u ∈ dualSupport L) : u.1 ∈ Nᗮ ∧ u.2 ∈ Nᗮ := ⟨M ▸ h.1, h.2⟩
    have c u (h : u ∈ dualSupport L) : (twistor I x y z u).1 ∈ Nᗮ ∧ (twistor I x y z u).2 ∈ Nᗮ := by
      have := m u h
      simp only [twistor, cI, cJ, cK]
      constructor <;> apply_rules [add_mem, sub_mem, neg_mem, Submodule.smul_mem, J, this.1, this.2]
    refine ⟨fun u h => ⟨M.symm ▸ (c u h).1, (c u h).2⟩, fun u v => ?_⟩
    have := E u (twistor I x y z v) (m _ u.2) (c _ v.2)
    rw [t x y z e] at this
    rw [h, h]
    simp [a] at this ⊢
    linarith
  · intro j
    obtain ⟨m, n⟩ := j 0 1 0 (by simp)
    obtain ⟨p, q⟩ := j 0 0 1 (by simp)
    simp [twistor, cI, cJ, cK, dualSupport] at m n p q
    have M b : (∃ x, (b, x) ∈ L) ↔ b ∈ Nᗮ := ⟨fun ⟨x, h⟩ => (m b 0 x h (zero_mem _)).2, fun h => (m 0 b 0 L.zero_mem h).1⟩
    have S b (hb : b ∈ Nᗮ) c (hc : c ∈ Nᗮ) : (inner ℝ (f b) c : ℝ) = inner ℝ (f c) b ∧ -(inner ℝ (f (I c)) (I b) : ℝ) = inner ℝ (f b) c := by
      obtain ⟨x, hb⟩ := (M b).2 hb
      have r := n b 0 x hb (zero_mem _) 0 c 0 L.zero_mem hc
      have s := q b 0 x hb (zero_mem _) 0 c 0 L.zero_mem hc
      replace r := (h _ _).symm.trans (r.trans (h _ _))
      replace s := (h _ _).symm.trans (s.trans (h _ _))
      simp at r s
      exact ⟨r.symm, s⟩
    constructor
    · simp [metric, cI, cJ, cK, k]
      intro b x hb c y hc
      have B := (M b).1 ⟨_, hb⟩
      have C := (M c).1 ⟨_, hc⟩
      have J := (p b 0 x hb (zero_mem _)).2
      have J' := (p c 0 y hc (zero_mem _)).2
      rw [d hb C, d hb J', real_inner_comm y b, d hc B, w b, d hc J, (S _ B _ C).1, (S _ B _ J').1, ← (S _ J _ C).1, ← (S _ J _ C).2]
      simp [s]
    · rw [D, finrank_prod, show L.map (fst ℝ B B) = Nᗮ by ext; simpa using M _]
      omega
