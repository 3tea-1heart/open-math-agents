import OMAReductions.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H1_R1

-- Step metric-tsp-subtour-lp-integrality-gap.R1.H2.R1.H1.R1.H1
-- Credit: @Cube-Oakley

open Finset Set Matrix
open scoped Matrix

/-- No strict separator means that zero lies in the convex hull.
Write the separating functional on the coordinate vectors. -/
private theorem zero_in_hull {ι : Type} [Fintype ι] {A : Set (ι → ℤ)} (fin : A.Finite)
    (test : ∀ c : ι → ℝ, ∃ z ∈ A, (∑ e, c e * (z e : ℝ)) ≤ 0) :
    (0 : ι → ℝ) ∈ convexHull ℝ ((fun z : ι → ℤ => fun i => (z i : ℝ)) '' A) := by
  classical
  let f := fun z : ι → ℤ => fun i => (z i : ℝ)
  by_contra h
  obtain ⟨l,t,lo,hi⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (fin.image f)).isClosed h
  rw [map_zero] at lo
  let c := fun i : ι => l (Pi.single i 1)
  obtain ⟨z,hz,hn⟩ := test c
  have hg : t < l (f z) := hi _ (subset_convexHull ℝ _ ⟨z,hz,rfl⟩)
  have eq : l (f z) = ∑ e, c e * (z e : ℝ) := by
    rw [← Finset.univ_sum_single (f z),map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (Pi.single i (f z i) : ι → ℝ) = f z i • Pi.single i 1 := by
      rw [← Pi.single_smul',smul_eq_mul,mul_one]
    rw [e,map_smul,smul_eq_mul,mul_comm]
  exact (lo.trans hg).not_ge (eq.le.trans hn)

/-- Keep the positive barycentric coordinates and number them by Fin k. -/
private theorem select_columns {ι : Type} [Fintype ι] {A : Set (ι → ℤ)}
    (zero : (0 : ι → ℝ) ∈ convexHull ℝ ((fun z : ι → ℤ => fun i => (z i : ℝ)) '' A)) :
    ∃ (k : ℕ) (z : Fin k → ι → ℤ) (p : Fin k → ℝ),
      0 < k ∧ k ≤ Fintype.card ι + 1 ∧ (∀ j, z j ∈ A) ∧
      AffineIndependent ℝ (fun j => fun e => (z j e : ℝ)) ∧
      (∀ j, 0 < p j) ∧ ∑ j, p j = 1 ∧ ∀ e, ∑ j, p j * (z j e : ℝ) = 0 := by
  classical
  obtain ⟨J,fJ,x,v,hx,hind,hpos,htot,hbar⟩ := eq_pos_convex_span_of_mem_convexHull zero
  have nonempty : Nonempty J := by
    by_contra! he
    simp at htot
  have bound : Fintype.card J ≤ Fintype.card ι + 1 := by
    simpa only [Module.finrank_pi] using hind.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let e := (Fintype.equivFin J).symm
  have pick (j : Fin (Fintype.card J)) : ∃ z ∈ A, (fun i => (z i : ℝ)) = x (e j) :=
    hx (Set.mem_range_self _)
  choose z hz he using pick
  refine ⟨Fintype.card J,z,v ∘ e,Fintype.card_pos,bound,hz,?_,
    fun j => hpos _,(Equiv.sum_comp e v).trans htot,?_⟩
  · rw [show (fun j i => (z j i : ℝ)) = x ∘ e from funext he]
    exact hind.comp_embedding e.toEmbedding
  · intro i
    have t := congrFun hbar i
    rw [Finset.sum_apply] at t
    calc
      _ = ∑ j, (v (e j) • x (e j)) i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← he j]
        rfl
      _ = _ := (Equiv.sum_comp e (fun j => (v j • x j) i)).trans t

/-- The augmented columns are independent, so the Gram determinant is nonzero.
Multiplying the normal equations by the adjugate identifies the integer
weights with a strictly positive multiple of the real weights. -/
private theorem gram_weights {ι : Type} [Fintype ι] {k : ℕ}
    (z : Fin k → ι → ℤ) (p : Fin k → ℝ)
    (hind : AffineIndependent ℝ (fun j => fun e => (z j e : ℝ)))
    (pos : ∀ j, 0 < p j) (total : ∑ j, p j = 1)
    (bal : ∀ e, ∑ j, p j * (z j e : ℝ) = 0) :
    let M : Matrix (Option ι) (Fin k) ℤ :=
      Matrix.of fun e j => Option.elim e 1 (fun i => z j i)
    let G := M.transpose * M
    let w := G.det • (G.adjugate *ᵥ (fun _ => (1 : ℤ)))
    (∀ i, 0 < w i) ∧ ∀ e, ∑ i, w i * z i e = 0 := by
  classical
  intro M G w
  let f := Int.castRingHom ℝ
  let N := M.map f
  let D := Nᵀ * N
  have n0 (j) : N none j = 1 := by simp [N,M,f]
  have ns (i j) : N (some i) j = (z j i : ℝ) := by simp [N,M,f]
  have nz : D.det ≠ 0 := by
    intro eq
    obtain ⟨v,ne,zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr eq
    have ker : v ∈ LinearMap.ker (Nᵀ * N).mulVecLin := LinearMap.mem_ker.mpr zero
    rw [Matrix.ker_mulVecLin_transpose_mul_self,LinearMap.mem_ker,Matrix.mulVecLin_apply] at ker
    have vt : ∑ j, v j = 0 := by
      simpa [Matrix.mulVec,dotProduct,n0] using congrFun ker none
    have vc : ∑ j, v j • (fun e => (z j e : ℝ)) = (0 : ι → ℝ) := by
      funext e
      rw [Finset.sum_apply]
      simpa [Matrix.mulVec,dotProduct,ns,mul_comm] using congrFun ker (some e)
    apply ne
    funext i
    apply (affineIndependent_iff_of_fintype ℝ _).mp hind v vt _ i
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ vt 0,
      Finset.weightedVSubOfPoint_apply]
    simpa only [vsub_eq_sub,sub_zero] using vc
  have sys : D *ᵥ p = (fun _ => 1) := by
    have lower (i) : (N *ᵥ p) (some i) = 0 := by
      simpa [Matrix.mulVec,dotProduct,ns,mul_comm] using bal i
    have up : (N *ᵥ p) none = 1 := by
      simpa [Matrix.mulVec,dotProduct,n0] using total
    unfold D
    rw [← Matrix.mulVec_mulVec]
    funext j
    change ∑ e, N e j * (N *ᵥ p) e = 1
    rw [Fintype.sum_option]
    simp [n0,up,lower]
  have solved : D.adjugate *ᵥ (fun _ => (1 : ℝ)) = D.det • p := by
    rw [← sys,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  have realG : f.mapMatrix G = D := by
    rw [RingHom.mapMatrix_apply]
    unfold G
    rw [Matrix.map_mul]
    rfl
  have realw (i) : (w i : ℝ) = D.det ^ 2 * p i := by
    change f (G.det * (G.adjugate *ᵥ (fun _ => (1 : ℤ))) i) = _
    rw [_root_.map_mul,RingHom.map_det,RingHom.map_mulVec]
    change (f.mapMatrix G).det * (f.mapMatrix G.adjugate *ᵥ
      (f ∘ (fun _ => (1 : ℤ)))) i = _
    rw [RingHom.map_adjugate,realG,
      show f ∘ (fun _ : Fin k => (1 : ℤ)) = (fun _ => (1 : ℝ)) by funext; simp,
      solved,Pi.smul_apply,smul_eq_mul]
    ring
  constructor
  · intro i
    have h : (0 : ℝ) < (w i : ℝ) := by
      rw [realw]
      exact mul_pos (sq_pos_of_ne_zero nz) (pos i)
    exact_mod_cast h
  · intro e
    have eq : (∑ j, (w j : ℝ) * (z j e : ℝ)) = 0 := by
      simp_rw [realw,mul_assoc]
      rw [← Finset.mul_sum,bal e,mul_zero]
    exact_mod_cast eq

/-- Multiply a putative strict separator by the positive certificate. -/
private theorem no_separator {ι : Type} [Fintype ι] {A : Set (ι → ℤ)}
    {k : ℕ} (hk : 0 < k) {z : Fin k → ι → ℤ} (hz : ∀ i, z i ∈ A)
    (w : Fin k → ℤ) (hw : ∀ i, 0 < w i) (hb : ∀ e, ∑ i, w i * z i e = 0)
    (c : ι → ℝ) : ∃ z ∈ A, (∑ e, c e * (z e : ℝ)) ≤ 0 := by
  by_contra! h
  have pos : 0 < ∑ i, (w i : ℝ) * (∑ e, c e * (z i e : ℝ)) :=
    Finset.sum_pos (fun i _ => mul_pos (by exact_mod_cast hw i) (h _ (hz i)))
      ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  simp_rw [Finset.mul_sum] at pos
  rw [Finset.sum_comm] at pos
  have s (e) : (∑ i, (w i : ℝ) * (c e * (z i e : ℝ))) = 0 := by
    have eq : ∑ i, (w i : ℝ) * (z i e : ℝ) = 0 := by exact_mod_cast hb e
    simp_rw [mul_left_comm _ (c e)]
    rw [← Finset.mul_sum,eq,mul_zero]
  simp [s] at pos

theorem OMA.solution : OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H1_R1.H1 := by
  intro ι _ A fin
  constructor
  · intro test
    obtain ⟨k,z,p,hk,b,hz,hi,hp,ht,hb⟩ := select_columns (zero_in_hull fin test)
    exact ⟨k,z,hk,b,hz,gram_weights z p hi hp ht hb⟩
  · rintro ⟨k,z,hk,_,hz,rest⟩
    exact no_separator hk hz _ rest.1 rest.2
