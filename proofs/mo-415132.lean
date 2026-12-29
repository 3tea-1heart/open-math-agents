import OMAStatements.S_mo_415132
section
open Matrix MvPolynomial
namespace OMA_Helpers
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {n : ℕ}
abbrev M (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev V (n : ℕ) (R : Type) := Fin n → R

def wd (X Y : M n R) (l : List Bool) : M n R := (l.map fun b => if b then X else Y).prod

section
variable (X Y : M n R) (i j : V n R) (hrel : X * Y - Y * X + vecMulVec i j = 0)

def gw (w : List Bool) : R := j ⬝ᵥ (wd X Y w *ᵥ i)

include hrel in
theorem gw_perm (k : ℕ) (hk : ∀ w : List Bool, w.length < k → gw X Y i j w = 0)
    {l1 l2 : List Bool} (h : l1.Perm l2) :
    ∀ u : List Bool, u.length + l1.length ≤ k → gw X Y i j (u ++ l1) = gw X Y i j (u ++ l2) := by
  induction h with
  | nil => simp
  | cons x _ ih =>
    intro u hu
    simpa using ih (u ++ [x]) (by simp at hu ⊢; omega)
  | swap x y l =>
    intro u hu
    have hu0 : gw X Y i j u = 0 := hk u (by simp at hu; omega)
    have e : X * Y = Y * X - vecMulVec i j := by linear_combination (norm := abel) hrel
    have : gw X Y i j (u ++ true :: false :: l) = gw X Y i j (u ++ false :: true :: l) := by
      simp [gw, wd] at hu0 ⊢
      simp [← mul_assoc X, e, sub_mul, mul_sub, sub_mulVec, ← mulVec_mulVec, vecMulVec_mulVec,
        mulVec_smul, hu0]
    cases x <;> cases y <;> simp [this]
  | trans h1 _ ih1 ih2 => exact fun u hu => (ih1 u hu).trans (ih2 u (h1.length_eq ▸ hu))

include hrel in
theorem gz [Algebra ℚ R] (w : List Bool) : gw X Y i j w = 0 := by
  have hp {v : List Bool} (hv : v.Perm w) : gw X Y i j v = gw X Y i j w :=
    gw_perm X Y i j hrel w.length (fun u _ => gz u) hv [] (by simp [hv.length_eq])
  have aux (l u : List Bool) (hl : (u ++ l).Perm (false :: w)) :
      trace (wd X Y u * (wd X Y l * X - X * wd X Y l)) = l.count false • gw X Y i j w := by
    induction l generalizing u with
    | nil => simp [wd]
    | cons b l il =>
      have e := il (u ++ [b]) (by simpa using hl)
      cases b
      · have g : trace (wd X Y u * (vecMulVec i j * wd X Y l)) = gw X Y i j w := by
          rw [← hp (List.perm_append_comm.trans (List.perm_middle.symm.trans hl).cons_inv),
            trace_mul_comm, mul_assoc, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
          simp [gw, wd]
        rw [show wd X Y (u ++ [false]) = wd X Y u * Y by simp [wd]] at e
        rw [show wd X Y (false :: l) = Y * wd X Y l from rfl,
          show Y * wd X Y l * X - X * (Y * wd X Y l) =
            Y * (wd X Y l * X - X * wd X Y l) + vecMulVec i j * wd X Y l by
              linear_combination (norm := noncomm_ring) -hrel * wd X Y l,
          mul_add, trace_add, ← mul_assoc, e, g, List.count_cons_self, succ_nsmul]
      · simpa [wd, mul_sub, mul_assoc] using e
  have e := aux (false :: w) [] (by simp)
  rw [show wd X Y [] = 1 from rfl, one_mul, trace_sub, trace_mul_comm, sub_self,
    ← Nat.cast_smul_eq_nsmul ℚ] at e
  exact (smul_eq_zero.1 e.symm).resolve_left (Nat.cast_ne_zero.2 (by simp))
termination_by w.length
end

def Cyc (X Y : M n R) (i : V n R) :=
  ∀ S : Submodule R (V n R), i ∈ S →
    (∀ v ∈ S, X *ᵥ v ∈ S) → (∀ v ∈ S, Y *ᵥ v ∈ S) → ∀ v, v ∈ S

theorem liftC [IsLocalRing A] [Nontrivial B] (f : A →+* B) (hf : Function.Surjective f)
    (X Y : M n A) (i : V n A) (h : Cyc (X.map f) (Y.map f) (f ∘ i)) : Cyc X Y i := by
  intro S hi hx hy v
  have : RingHomSurjective f := ⟨hf⟩
  let F : V n A →ₛₗ[f] V n B := ⟨⟨(f ∘ ·), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := RingHom.ker f) Module.Finite.fg_top
    ((IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top f)).trans (IsLocalRing.maximalIdeal_le_jacobson _))
    (fun v _ => ?_) (Submodule.mem_top (x := v))
  obtain ⟨u, hu, e⟩ : F v ∈ S.map F := h (S.map F) ⟨i, hi, rfl⟩
    (by rintro _ ⟨u,hu,rfl⟩; exact ⟨_, hx u hu, funext (f.map_mulVec X u)⟩)
    (by rintro _ ⟨u,hu,rfl⟩; exact ⟨_, hy u hu, funext (f.map_mulVec Y u)⟩) _
  rw [← add_sub_cancel u v]
  refine Submodule.add_mem_sup hu ?_
  rw [pi_eq_sum_univ (v - u)]
  exact sum_mem fun a _ => Submodule.smul_mem_smul ((RingHom.sub_mem_ker_iff f).2 (congrFun e a).symm) trivial

theorem kill [Algebra ℚ R] (X Y : M n R) (i j : V n R)
    (h : Cyc X Y i) (e : X * Y - Y * X + vecMulVec i j = 0) : X * Y = Y * X := by
  let S : Submodule R (V n R) := ⨅ w, LinearMap.ker (dotProductBilin R R j ∘ₗ (wd X Y w).mulVecLin)
  have hS (v) : v ∈ S ↔ ∀ w, j ⬝ᵥ (wd X Y w *ᵥ v) = 0 := by simp [S]
  have hs := h S ((hS i).2 (gz X Y i j e))
    (fun v hv => (hS _).2 fun w => by simpa [wd, mulVec_mulVec] using (hS v).1 hv (w ++ [true]))
    (fun v hv => (hS _).2 fun w => by simpa [wd, mulVec_mulVec] using (hS v).1 hv (w ++ [false]))
  have hj : j = 0 := dotProduct_eq_zero j fun v => by simpa [wd] using (hS v).1 (hs v) []
  simpa [hj, sub_eq_zero] using e

def D (X Y : M n R) (i : V n R) : M n R × M n R × V n R →ₗ[R] M n R :=
  (LinearMap.mulRight R Y - LinearMap.mulLeft R Y).coprod
    ((LinearMap.mulLeft R X - LinearMap.mulRight R X).coprod (vecMulVecBilin R R i))

theorem outer (X Y : M n R) (i : V n R) (h : Cyc X Y i) (v j : V n R) :
    ∃ p, D X Y i p = vecMulVec v j := by
  let S : Submodule R (V n R) := ⨅ t, (LinearMap.range (D X Y i)).comap ((vecMulVecBilin R R).flip t)
  have hS (u) : u ∈ S ↔ ∀ t, vecMulVec u t ∈ LinearMap.range (D X Y i) := by simp [S]
  refine (hS v).1 (h S ((hS i).2 fun t => ⟨(0,0,t), by simp [D]⟩) (fun u hu => (hS _).2 fun t => ?_)
    (fun u hu => (hS _).2 fun t => ?_) v) j
  · rw [show vecMulVec (X *ᵥ u) t = vecMulVec u (t ᵥ* X) + D X Y i (0, vecMulVec u t, 0) by
      simp [D, ← mul_vecMulVec, ← vecMulVec_mul]]
    exact add_mem ((hS u).1 hu _) ⟨_, rfl⟩
  · rw [show vecMulVec (Y *ᵥ u) t = vecMulVec u (t ᵥ* Y) + D X Y i (-vecMulVec u t, 0, 0) by
      simp [D, ← mul_vecMulVec, ← vecMulVec_mul]]
    exact add_mem ((hS u).1 hu _) ⟨_, rfl⟩

def small (I : Ideal R) (U : M n R) := ∀ a b, U a b ∈ I

theorem correct (X Y : M n R) (i : V n R) (h : Cyc X Y i) (I : Ideal R)
    (E : M n R) (he : small I E) :
    ∃ p, small I p.1 ∧ small I p.2.1 ∧ D X Y i p = E := by
  choose p hp using fun a b => outer X Y i h (Pi.single a 1) (Pi.single b 1)
  refine ⟨∑ a, ∑ b, E a b • p a b, fun x y => ?_, fun x y => ?_, ?_⟩
  pick_goal 3
  · conv_rhs => rw [matrix_eq_sum_single E]
    simp [hp, ← single_eq_single_vecMulVec_single, smul_single]
  all_goals
    simp [Prod.fst_sum, Prod.snd_sum, Matrix.sum_apply]
    exact sum_mem fun a _ => sum_mem fun b _ => I.mul_mem_right _ (he a b)

theorem deform [IsLocalRing A] [Nontrivial B] [Algebra ℚ A]
    (f : A →+* B) (hf : Function.Surjective f) (hn : IsNilpotent (IsLocalRing.maximalIdeal A))
    (X Y : M n B) (i : V n A) (hc : Cyc X Y (f ∘ i)) (he : X * Y = Y * X) :
    ∃ U W : M n A, U.map f = X ∧ W.map f = Y ∧ U * W = W * U := by
  let I := RingHom.ker f
  have step (k : ℕ) : ∃ U W : M n A, ∃ z, U.map f = X ∧ W.map f = Y ∧
      small (I ^ (k+1)) (U * W - W * U + vecMulVec i z) := by
    induction k with
    | zero =>
      obtain ⟨U, hu⟩ : ∃ U : M n A, U.map f = X := hf.comp_left.comp_left X
      obtain ⟨W, hw⟩ : ∃ W : M n A, W.map f = Y := hf.comp_left.comp_left Y
      refine ⟨U, W, 0, hu, hw, fun a b => ?_⟩
      have : f.mapMatrix (U * W - W * U) = 0 := by rw [map_sub, map_mul, map_mul]; simp [hu, hw, he]
      simpa [I] using congr_fun₂ this a b
    | succ k ih =>
      obtain ⟨U,W,z,hu,hw,hz⟩ := ih
      obtain ⟨p,hp,hq,eq⟩ := correct U W i (liftC f hf U W i (by rwa [hu,hw])) _ _ hz
      have le : I ^ (k+1) ≤ I := Ideal.pow_le_self (by omega)
      have sub (L N : M n A) (h : small (I ^ (k+1)) N) : (L-N).map f = L.map f := by
        ext a b
        simp [RingHom.mem_ker.mp (le (h a b))]
      have mul (L N : M n A) (hl : small (I^(k+1)) L) (hm : small (I^(k+1)) N) :
          small (I^(k+1+1)) (L*N) := fun a b => by
        rw [pow_succ, mul_apply]
        exact sum_mem fun x _ => Ideal.mul_mem_mul (hl a x) (le (hm x b))
      refine ⟨U-p.1, W-p.2.1, z-p.2.2, (sub _ _ hp).trans hu, (sub _ _ hq).trans hw, ?_⟩
      rw [show (U-p.1)*(W-p.2.1)-(W-p.2.1)*(U-p.1)+vecMulVec i (z-p.2.2) =
        (U*W-W*U+vecMulVec i z) - D U W i p + (p.1*p.2.1-p.2.1*p.1) by
          simp [D, vecMulVec_sub]; noncomm_ring,
        eq, sub_self, zero_add]
      exact fun a b => sub_mem (mul _ _ hp hq a b) (mul _ _ hq hp a b)
  obtain ⟨m,hm⟩ := hn
  obtain ⟨U,W,z,hu,hw,hz⟩ := step m
  refine ⟨U,W,hu,hw,kill U W i z (liftC f hf U W i (by rwa [hu,hw])) ?_⟩
  ext a b
  exact Ideal.mem_bot.1 (hm.le (pow_le_pow_left' (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top f)) m
    (Ideal.pow_le_pow_right (by omega) (hz a b))))

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_415132.main := by
  intro n A B _ _ _ _ _ f hf hn J ⟨e⟩
  let b := Module.Basis.ofEquivFun e
  let F := (Algebra.leftMulMatrix b).comp (Ideal.Quotient.mkₐ B J)
  have ev p : F p *ᵥ e 1 = e (Ideal.Quotient.mk J p) :=
    (Algebra.leftMulMatrix_mulVec_repr b _ 1).trans (by rw [mul_one]; rfl)
  obtain ⟨i,hi⟩ : ∃ i, f ∘ i = e 1 := hf.comp_left (e 1)
  have hc : Cyc (F (X 0)) (F (X 1)) (f ∘ i) := by
    rw [hi]
    intro S h1 hx hy v
    obtain ⟨p,rfl⟩ := e.surjective.comp Ideal.Quotient.mk_surjective v
    rw [Function.comp_apply, ← ev]
    induction p using MvPolynomial.induction_on with
    | C a => simpa [C_eq_smul_one, smul_mulVec] using S.smul_mem a h1
    | add p q hp hq => simpa [add_mulVec] using add_mem hp hq
    | mul_X p a hp =>
      rw [mul_comm, map_mul, ← mulVec_mulVec]
      fin_cases a
      exacts [hx _ hp, hy _ hp]
  obtain ⟨U,W,hu,hw,he⟩ := deform f hf hn _ _ i hc (by rw [← map_mul,mul_comm,map_mul])
  have := Algebra.isMulCommutative_adjoin A (s := Set.range ![U,W]) (by
    rintro _ ⟨a,rfl⟩ _ ⟨c,rfl⟩
    fin_cases a <;> fin_cases c <;> simp [he])
  open scoped IsMulCommutative in
  let G := (Algebra.adjoin A (Set.range ![U,W])).val.comp
    (aeval fun a => ⟨![U,W] a, Algebra.subset_adjoin ⟨a,rfl⟩⟩)
  have hg a : (G (X a)).map f = F (X a) := by
    fin_cases a <;> simp [G, hu, hw]
  have compat p : f.mapMatrix (G p) = F (MvPolynomial.map f p) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [map_C, ← algebraMap_eq, ← algebraMap_eq, F.commutes, G.commutes]
      simp [Matrix.algebraMap_eq_diagonal]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p a hp =>
      simp only [map_mul, map_X, hp, ← hg]
      rfl
  let L := (mulVecBilin A A).flip i ∘ₗ G.toLinearMap
  have hs : Function.Surjective L := by
    refine liftC f hf (G (X 0)) (G (X 1)) i (by rwa [hg, hg]) (LinearMap.range L) ⟨1, by simp [L]⟩ ?_ ?_
    all_goals rintro _ ⟨p,rfl⟩
    exacts [⟨X 0 * p, by simp [L]⟩, ⟨X 1 * p, by simp [L]⟩]
  let K : Ideal (MvPolynomial (Fin 2) A) := { LinearMap.ker L with
    smul_mem' := fun r p (hp : G p *ᵥ i = 0) => show G (r * p) *ᵥ i = 0 by simp [← mulVec_mulVec, hp] }
  have eq p : MvPolynomial.map f p ∈ J ↔ f ∘ L p = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← e.map_eq_zero_iff, ← ev, ← compat, ← hi]
    exact iff_of_eq (congrArg (· = 0) (funext (f.map_mulVec (G p) i)).symm)
  refine ⟨K, ⟨L.quotKerEquivOfSurjective hs⟩,
    le_antisymm (Ideal.map_le_iff_le_comap.2 fun p (hp : L p = 0) => (eq p).2 ?_) fun q hq => ?_⟩
  · rw [hp]; ext; simp
  · obtain ⟨p,rfl⟩ := MvPolynomial.map_surjective f hf q
    choose t ht using fun a => hs (Pi.single a 1)
    have h0 a : f (L p a) = 0 := congrFun ((eq p).1 hq) a
    rw [show MvPolynomial.map f p = MvPolynomial.map f (p - ∑ a, L p a • t a) by simp [smul_eq_C_mul, h0]]
    refine Ideal.mem_map_of_mem _ (show L (p - ∑ a, L p a • t a) = 0 from ?_)
    simp only [map_sub, map_sum, map_smul, ht]
    exact sub_eq_zero.2 (pi_eq_sum_univ' _)
end
