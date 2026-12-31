import OMAReductions.R_mo_233002_R1_H1_R1

-- Step mo-233002.R1.H1.R1.H2: hypothesis H2 of reduction mo-233002.R1.H1.R1
-- Credit: @chrisneeley
-- H2 := ∀ (Γ : Type) [Group Γ] [Group.IsNilpotent Γ] (d : ℕ) (e : Γ ≃ (Fin d → ℤ)),     ((∃ P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ,       ∀ x y : Γ, ∀ i, (e (x*y) i : ℚ) = MvPolynomial.eval         (Sum.elim (fun j => (e x j : ℚ)) (fun j => (e y j : ℚ))) (P i)) ∧     (∃ Q : Fin d → MvPolynomial (Fin d) ℚ,       ∀ x : Γ, ∀ i, (e x⁻¹ i : ℚ) = MvPolynomial.eval (fun j => (e x j : ℚ)) (Q i)) ∧     ∀ (x : Γ) (i : Fin d) (z : ℤ),       let y := e (x * e.symm (Pi.single i z))       (∀ j : Fin d, j < i → y j = e x j) ∧ y i = e x i + z) →     ∃ op : Group (EuclideanSpace ℝ (Fin d)),       let N := EuclideanSpace ℝ (Fin d)       letI : Group N := op       let grid := fun v : Fin d → ℤ => WithLp.toLp 2 (fun i => (v i : ℝ))       LieGroup (modelWithCornersSelf ℝ N) ∞ N ∧ Group.IsNilpotent N ∧       (∀ x y : Γ, grid (e (x*y)) = grid (e x) * grid (e y)) ∧       ∀ (x : N) (i : Fin d) (z : ℤ),         let y := x * grid (Pi.single i z)         (∀ j : Fin d, j < i → y j = x j) ∧ y i = x i + z

namespace Mo233002H2

open MvPolynomial
open scoped ContDiff Manifold commutatorElement

variable {d : ℕ}

noncomputable def mulF {A : Type*} [CommRing A] [Algebra ℚ A]
    (P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ) (x y : Fin d → A) : Fin d → A :=
  fun i => aeval (Sum.elim x y) (P i)

noncomputable def invF {A : Type*} [CommRing A] [Algebra ℚ A]
    (Q : Fin d → MvPolynomial (Fin d) ℚ) (x : Fin d → A) : Fin d → A :=
  fun i => aeval x (Q i)

lemma map_mulF {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ) (x y : Fin d → A) :
    (fun i => φ (mulF P x y i)) = mulF P (fun i => φ (x i)) (fun i => φ (y i)) := by
  funext i
  simp only [mulF, comp_aeval_apply]
  congr 2
  funext s
  cases s <;> rfl

lemma map_invF {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (Q : Fin d → MvPolynomial (Fin d) ℚ) (x : Fin d → A) :
    (fun i => φ (invF Q x i)) = invF Q (fun i => φ (x i)) := by
  funext i
  simp only [invF, comp_aeval_apply]

lemma transfer {σ : Type*} {p q : MvPolynomial σ ℚ}
    (h : ∀ v : σ → ℤ, aeval (fun s => (v s : ℝ)) p = aeval (fun s => (v s : ℝ)) q)
    (x : σ → ℝ) : aeval x p = aeval x q := by
  have key : ∀ (y : σ → ℝ) (r : MvPolynomial σ ℚ),
      eval y (map (algebraMap ℚ ℝ) r) = aeval y r := by
    intro y r
    rw [eval_map, aeval_def]
  have heq : map (algebraMap ℚ ℝ) p = map (algebraMap ℚ ℝ) q := by
    refine funext_set (fun _ => Set.range ((↑) : ℤ → ℝ))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective) ?_
    intro y hy
    choose v hv using fun s => hy s (Set.mem_univ s)
    have : y = fun s => (v s : ℝ) := funext fun s => (hv s).symm
    rw [this, key, key]
    exact h v
  rw [← key, ← key, heq]

lemma transferF {σ : Type*} {p q : Fin d → MvPolynomial σ ℚ}
    (h : ∀ v : σ → ℤ, (fun i => aeval (fun s => (v s : ℝ)) (p i)) =
      (fun i => aeval (fun s => (v s : ℝ)) (q i)))
    (x : σ → ℝ) : (fun i => aeval x (p i)) = (fun i => aeval x (q i)) :=
  funext fun i => transfer (fun v => congrFun (h v) i) x

def word {G : Type*} (c : G → G → G) : (n : ℕ) → G → (Fin n → G) → G
  | 0, x, _ => x
  | n + 1, x, ys => word c n (c x (ys 0)) (fun k => ys k.succ)

lemma map_word {G H : Type*} (f : G → H) (c : G → G → G) (c' : H → H → H)
    (hc : ∀ a b, f (c a b) = c' (f a) (f b)) :
    ∀ (n : ℕ) (x : G) (ys : Fin n → G), f (word c n x ys) = word c' n (f x) (fun k => f (ys k))
  | 0, _, _ => rfl
  | n + 1, x, ys => by
    simp only [word]
    rw [map_word f c c' hc n, hc]

lemma mem_upper_iff {G : Type*} [Group G] :
    ∀ (n : ℕ) (x : G), x ∈ Subgroup.upperCentralSeries G n ↔
      ∀ ys : Fin n → G, word (fun a b => ⁅a, b⁆) n x ys = 1
  | 0, x => by
    simp [word]
  | n + 1, x => by
    rw [Subgroup.mem_upperCentralSeries_succ_iff]
    constructor
    · intro h ys
      exact (mem_upper_iff n _).mp (h (ys 0)) _
    · intro h y
      refine (mem_upper_iff n _).mpr fun ys => ?_
      have := h (Fin.cons y ys)
      simpa [word] using this

lemma contDiff_aeval {σ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → σ → ℝ) (hf : ∀ s, ContDiff ℝ ∞ fun x => f x s) (p : MvPolynomial σ ℚ) :
    ContDiff ℝ ∞ fun x => aeval (f x) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact contDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p s hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (hf s)

lemma cast_eval {σ : Type*} (v : σ → ℤ) (p : MvPolynomial σ ℚ) :
    ((eval (fun s => (v s : ℚ)) p : ℚ) : ℝ) = aeval (fun s => (v s : ℝ)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp => simp [hp]

end Mo233002H2

open Mo233002H2 MvPolynomial in
open scoped ContDiff Manifold commutatorElement in
theorem OMA.solution : OMA.R_mo_233002_R1_H1_R1.H2 := by
  intro Γ _ _ d e ⟨⟨P, hP⟩, ⟨Q, hQ⟩, hT⟩
  let R : Γ → Fin d → ℝ := fun x i => (e x i : ℝ)
  have hR : ∀ x y, R (x * y) = mulF P (R x) (R y) := by
    intro x y
    funext i
    have h1 := congrArg (fun q : ℚ => (q : ℝ)) (hP x y i)
    have h2 := cast_eval (Sum.elim (e x) (e y)) (P i)
    have h3 : (fun s => ((Sum.elim (e x) (e y) s : ℤ) : ℚ)) =
        Sum.elim (fun j => (e x j : ℚ)) (fun j => (e y j : ℚ)) := by
      funext s; cases s <;> rfl
    have h4 : (fun s => ((Sum.elim (e x) (e y) s : ℤ) : ℝ)) = Sum.elim (R x) (R y) := by
      funext s; cases s <;> rfl
    rw [h3, h4] at h2
    simp only [Rat.cast_intCast] at h1
    exact h1.trans h2
  have hI : ∀ x, R x⁻¹ = invF Q (R x) := by
    intro x
    funext i
    have h1 := congrArg (fun q : ℚ => (q : ℝ)) (hQ x i)
    simp only [Rat.cast_intCast] at h1
    exact h1.trans (cast_eval (e x) (Q i))
  let one : Fin d → ℤ := e 1
  -- variables
  let V : Fin 3 → Fin d → MvPolynomial (Fin 3 × Fin d) ℚ := fun k i => X (k, i)
  let o : Fin d → MvPolynomial (Fin 3 × Fin d) ℚ := fun i => (one i : _)
  let g : (Fin 3 × Fin d → ℤ) → Fin 3 → Γ := fun v k => e.symm fun i => v (k, i)
  have hV : ∀ v k, (fun i => aeval (fun s => (v s : ℝ)) (V k i)) = R (g v k) := by
    intro v k
    funext i
    simp [V, R, g]
  have hO : ∀ x : Fin 3 × Fin d → ℝ, (fun i => aeval x (o i)) = R 1 := by
    intro x
    funext i
    simp [o, one, R]
  let pt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → Fin 3 × Fin d → ℝ :=
    fun a b c s => ![a, b, c] s.1 s.2
  have hV0 : ∀ a b c, (fun i => aeval (pt a b c) (V 0 i)) = a := by
    intro a b c; funext i; simp [V, pt]
  have hV1 : ∀ a b c, (fun i => aeval (pt a b c) (V 1 i)) = b := by
    intro a b c; funext i; simp [V, pt]
  have hV2 : ∀ a b c, (fun i => aeval (pt a b c) (V 2 i)) = c := by
    intro a b c; funext i; simp [V, pt]
  have assoc : ∀ a b c : Fin d → ℝ, mulF P (mulF P a b) c = mulF P a (mulF P b c) := by
    intro a b c
    have := transferF (p := mulF P (mulF P (V 0) (V 1)) (V 2))
      (q := mulF P (V 0) (mulF P (V 1) (V 2))) (fun v => by
        simp only [map_mulF, hV, ← hR, mul_assoc]) (pt a b c)
    simpa only [map_mulF, hV0, hV1, hV2] using this
  have one_mul' : ∀ a : Fin d → ℝ, mulF P (R 1) a = a := by
    intro a
    have := transferF (p := mulF P o (V 0)) (q := V 0) (fun v => by
      simp only [map_mulF, hV, hO, ← hR, one_mul]) (pt a a a)
    simpa only [map_mulF, hV0, hO] using this
  have inv_mul' : ∀ a : Fin d → ℝ, mulF P (invF Q a) a = R 1 := by
    intro a
    have := transferF (p := mulF P (invF Q (V 0)) (V 0)) (q := o) (fun v => by
      simp only [map_mulF, map_invF, hV, hO, ← hR, ← hI, inv_mul_cancel]) (pt a a a)
    simpa only [map_mulF, map_invF, hV0, hO] using this
  let N := EuclideanSpace ℝ (Fin d)
  let mulN : N → N → N := fun a b => WithLp.toLp 2 (mulF P a.ofLp b.ofLp)
  let invN : N → N := fun a => WithLp.toLp 2 (invF Q a.ofLp)
  let oneN : N := WithLp.toLp 2 (R 1)
  let op : Group N :=
    @Group.ofLeftAxioms N ⟨mulN⟩ ⟨invN⟩ ⟨oneN⟩
      (fun a b c => congrArg (WithLp.toLp 2) (assoc a.ofLp b.ofLp c.ofLp))
      (fun a => congrArg (WithLp.toLp 2) (one_mul' a.ofLp))
      (fun a => congrArg (WithLp.toLp 2) (inv_mul' a.ofLp))
  refine ⟨op, ?_⟩
  let : Group N := op
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcoord : ∀ i : Fin d, ContDiff ℝ ∞ fun x : N => x i :=
      fun i => contDiff_piLp_apply 2
    have hmul : ContDiff ℝ ∞ fun p : N × N => mulN p.1 p.2 := by
      refine contDiff_piLp' 2 fun i => ?_
      refine contDiff_aeval (fun p : N × N => Sum.elim p.1.ofLp p.2.ofLp) ?_ (P i)
      rintro (j | j)
      · exact (hcoord j).comp contDiff_fst
      · exact (hcoord j).comp contDiff_snd
    have hinv : ContDiff ℝ ∞ fun x : N => invN x := by
      refine contDiff_piLp' 2 fun i => ?_
      exact contDiff_aeval (fun x : N => x.ofLp) hcoord (Q i)
    refine { contMDiff_mul := ?_, contMDiff_inv := hinv.contMDiff }
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hmul.contMDiff
  · obtain ⟨n, hn⟩ := Group.IsNilpotent.nilpotent Γ
    let cF : ∀ {A : Type} [CommRing A] [Algebra ℚ A], (Fin d → A) → (Fin d → A) → Fin d → A :=
      fun a b => mulF P (mulF P (mulF P a b) (invF Q a)) (invF Q b)
    let W : Fin (n + 1) → Fin d → MvPolynomial (Fin (n + 1) × Fin d) ℚ := fun k i => X (k, i)
    let w := word (cF (A := MvPolynomial (Fin (n + 1) × Fin d) ℚ)) n (W 0) (fun k => W k.succ)
    let o' : Fin d → MvPolynomial (Fin (n + 1) × Fin d) ℚ := fun i => (one i : _)
    have hw : ∀ x : Fin (n + 1) × Fin d → ℝ, (fun i => aeval x (w i)) =
        word (cF (A := ℝ)) n (fun i => x (0, i)) (fun k i => x (k.succ, i)) := by
      intro x
      have := map_word (fun (p : Fin d → MvPolynomial (Fin (n + 1) × Fin d) ℚ) i => aeval x (p i))
        (cF (A := MvPolynomial (Fin (n + 1) × Fin d) ℚ)) (cF (A := ℝ))
        (fun a b => by simp only [cF, map_mulF, map_invF]) n (W 0) (fun k => W k.succ)
      simpa [w, W] using this
    have ho' : ∀ x : Fin (n + 1) × Fin d → ℝ, (fun i => aeval x (o' i)) = R 1 := by
      intro x; funext i; simp [o', one, R]
    have hcR : ∀ a b : Γ, R ⁅a, b⁆ = cF (R a) (R b) := by
      intro a b
      simp only [cF, commutatorElement_def, hR, hI]
    have hgrid : ∀ v : Fin (n + 1) × Fin d → ℤ, (fun i => aeval (fun s => (v s : ℝ)) (w i)) =
        (fun i => aeval (fun s => (v s : ℝ)) (o' i)) := by
      intro v
      rw [hw, ho']
      let G : Fin (n + 1) → Γ := fun k => e.symm fun i => v (k, i)
      have hG : ∀ k, (fun i => (v (k, i) : ℝ)) = R (G k) := by
        intro k; funext i; simp [R, G]
      rw [hG 0, show (fun (k : Fin n) i => (v (k.succ, i) : ℝ)) = fun k => R (G k.succ) from
        funext fun k => hG k.succ]
      rw [← map_word R (fun a b => ⁅a, b⁆) cF hcR n (G 0) (fun k => G k.succ)]
      have hmem : G 0 ∈ Subgroup.upperCentralSeries Γ n := by rw [hn]; trivial
      rw [(mem_upper_iff n _).mp hmem]
    refine ⟨⟨n, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    refine (mem_upper_iff n x).mpr fun ys => ?_
    let pt' : Fin (n + 1) × Fin d → ℝ := fun s => (Fin.cons x ys : Fin (n + 1) → N) s.1 s.2
    have h := transferF hgrid pt'
    rw [hw, ho'] at h
    have hN := map_word (fun a : N => a.ofLp) (fun a b => ⁅a, b⁆) (cF (A := ℝ))
      (fun a b => rfl) n x ys
    have h2 : (word (fun a b : N => ⁅a, b⁆) n x ys).ofLp = R 1 := by
      rw [hN]
      simpa [pt'] using h
    exact congrArg (WithLp.toLp 2) h2
  · intro x y
    exact congrArg (WithLp.toLp 2) (hR x y)
  · intro x i z
    let S : Fin d → MvPolynomial (Fin d) ℚ := fun j => ((Pi.single i z : Fin d → ℤ) j : _)
    let T := mulF P (X : Fin d → MvPolynomial (Fin d) ℚ) S
    have hS : ∀ y : Fin d → ℝ, (fun j => aeval y (S j)) = R (e.symm (Pi.single i z)) := by
      intro y; funext j; simp [S, R]
    have hTg : ∀ v : Fin d → ℤ, ∀ j, aeval (fun s => (v s : ℝ)) (T j) =
        R (e.symm v * e.symm (Pi.single i z)) j := by
      intro v j
      have := map_mulF (aeval fun s => (v s : ℝ)) P X S
      rw [hS] at this
      have hX : (fun j => aeval (fun s => (v s : ℝ)) (X j : MvPolynomial (Fin d) ℚ)) =
          R (e.symm v) := by funext j; simp [R]
      rw [hX, ← hR] at this
      exact congrFun this j
    have hTx : ∀ j, aeval x.ofLp (T j) = (x * WithLp.toLp 2 (fun j => ((Pi.single i z : Fin d → ℤ) j : ℝ)) : N) j := by
      intro j
      have := map_mulF (aeval x.ofLp) P X S
      rw [hS] at this
      have hX : (fun j => aeval x.ofLp (X j : MvPolynomial (Fin d) ℚ)) = x.ofLp := by
        funext j; simp
      rw [hX] at this
      have hR' : R (e.symm (Pi.single i z)) = fun j => ((Pi.single i z : Fin d → ℤ) j : ℝ) := by
        funext j; simp [R]
      rw [hR'] at this
      exact congrFun this j
    refine ⟨fun j hj => ?_, ?_⟩
    · have := transfer (p := T j) (q := X j) (fun v => by
        rw [hTg]
        have h := (hT (e.symm v) i z).1 j hj
        simp only [R, h, aeval_X, Equiv.apply_symm_apply]) x.ofLp
      rw [hTx] at this
      simpa using this
    · have := transfer (p := T i) (q := X i + (z : MvPolynomial (Fin d) ℚ)) (fun v => by
        rw [hTg]
        have h := (hT (e.symm v) i z).2
        simp only [R, h, map_add, aeval_X, map_intCast, Equiv.apply_symm_apply, Int.cast_add]) x.ofLp
      rw [hTx] at this
      simpa using this
