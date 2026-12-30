import OMAStatements.S_mo_168669_c2

namespace OMA.P_mo_168669_c2
open Metric Set OMA.S_mo_168669_c2

noncomputable def piIso {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) : (β → ℝ) ≃ₗᵢ[ℝ] (α → ℝ) where
  toLinearEquiv := LinearEquiv.funCongrLeft ℝ ℝ e
  norm_map' := fun f => by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm f (e i)
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      have := norm_le_pi_norm (LinearEquiv.funCongrLeft ℝ ℝ e f) (e.symm i)
      simpa [LinearEquiv.funCongrLeft_apply] using this

theorem sq_eq_one_iff_of_real {s : ℝ} (h : s ^ 2 = 1) : s = 1 ∨ s = -1 := by
  have : (s - 1) * (s + 1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

theorem mkCW {X : Type} [TopologicalSpace X] [T2Space X] (C : Set X) (J : Type)
    (T : J → Type) [∀ j, Fintype (T j)] (Φ : ∀ j, PartialEquiv (T j → ℝ) X)
    (hs : ∀ j, (Φ j).source = ball 0 1)
    (hc : ∀ j, ContinuousOn (Φ j) (closedBall 0 1))
    (hi : ∀ j, ContinuousOn (Φ j).symm (Φ j).target)
    (hd : ∀ j j', ∀ v, v ∈ (Φ j).target → v ∈ (Φ j').target → j = j')
    (hC : ∀ j, Φ j '' closedBall 0 1 ⊆ C)
    (hU : ∀ v ∈ C, ∃ j, v ∈ (Φ j).target)
    (hdim : ∀ j, ∀ z ∈ sphere (0 : T j → ℝ) 1, ∀ j', Φ j z ∈ (Φ j').target →
      Fintype.card (T j') < Fintype.card (T j))
    (hlf : LocallyFinite fun j => Φ j '' closedBall 0 1) :
    ∃ cw : Topology.CWComplex C, ∀ (k : ℕ) (A : Set X),
      (∃ i : cw.cell k, cw.map k i '' ball 0 1 = A) ↔ ∃ j, (Φ j).target = A ∧ Fintype.card (T j) = k := by
  classical
  let L : ∀ (k : ℕ) (i : {j // Fintype.card (T j) = k}), (Fin k → ℝ) ≃ₗᵢ[ℝ] (T i.1 → ℝ) := fun k i =>
    piIso (Fintype.equivFinOfCardEq i.2)
  have ib : ∀ k i, L k i '' ball 0 1 = ball 0 1 := fun k i => by
    rw [LinearIsometryEquiv.image_ball, map_zero]
  have icb : ∀ k i, L k i '' closedBall 0 1 = closedBall 0 1 := fun k i => by
    rw [LinearIsometryEquiv.image_closedBall, map_zero]
  let M : ∀ (k : ℕ) (i : {j // Fintype.card (T j) = k}), PartialEquiv (Fin k → ℝ) X := fun k i =>
    (L k i).toEquiv.toPartialEquiv.trans (Φ i.1)
  have Mim : ∀ k i s, M k i '' s = Φ i.1 '' (L k i '' s) := fun k i s => by
    rw [image_image]; rfl
  have tgt : ∀ j, Φ j '' ball 0 1 = (Φ j).target := fun j => by
    rw [← hs j, (Φ j).image_source_eq_target]
  have Mb : ∀ k i, M k i '' ball 0 1 = (Φ i.1).target := fun k i => by rw [Mim, ib, tgt]
  have Mc : ∀ k i, M k i '' closedBall 0 1 = Φ i.1 '' closedBall 0 1 := fun k i => by rw [Mim, icb]
  have hsub : ∀ j, (Φ j).target ⊆ Φ j '' closedBall 0 1 := fun j => by
    rw [← tgt]; exact image_mono ball_subset_closedBall
  have hK : ∀ j, IsCompact (Φ j '' closedBall 0 1) := fun j =>
    (isCompact_closedBall _ _).image_of_continuousOn (hc j)
  have maps : ∀ k i, MapsTo (L k i) (closedBall 0 1) (closedBall 0 1) := fun k i => by
    rw [mapsTo_iff_image_subset, icb]
  refine ⟨Topology.CWComplex.mk (fun k => {j // Fintype.card (T j) = k}) M ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · intro k i
    ext z
    simp [M, hs, (L k i).norm_map]
  · intro k i
    exact (hc i.1).comp (L k i).continuous.continuousOn (maps k i)
  · intro k i
    have : (M k i).target = (Φ i.1).target := by simp [M]
    rw [this]
    exact (L k i).symm.continuous.comp_continuousOn (hi i.1)
  · rintro ⟨k, i⟩ - ⟨k', i'⟩ - hne
    refine Set.disjoint_left.2 fun v hv hv' => hne ?_
    simp only [Mb] at hv hv'
    have := hd _ _ v hv hv'
    obtain ⟨i, rfl⟩ := i
    obtain ⟨i', rfl⟩ := i'
    subst this
    rfl
  · intro k i
    have fin : {j | ((Φ j '' closedBall 0 1) ∩ (Φ i.1 '' closedBall 0 1)).Nonempty}.Finite :=
      hlf.finite_nonempty_inter_compact (hK i.1)
    refine ⟨fun m => (fin.preimage (f := fun a : {j // Fintype.card (T j) = m} => a.1)
      Subtype.val_injective.injOn).toFinset, ?_⟩
    intro z hz
    have hz' : L k i z ∈ sphere (0 : T i.1 → ℝ) 1 := by
      simpa [(L k i).norm_map] using hz
    have hv : Φ i.1 (L k i z) ∈ Φ i.1 '' closedBall 0 1 := mem_image_of_mem _ (sphere_subset_closedBall hz')
    obtain ⟨j', hj'⟩ := hU _ (hC _ hv)
    have hlt := hdim _ _ hz' _ hj'
    rw [i.2] at hlt
    simp only [mem_iUnion]
    refine ⟨_, hlt, ⟨j', rfl⟩, ?_, ?_⟩
    · simp only [Finite.mem_toFinset, mem_preimage, mem_ofPred_eq]
      exact ⟨_, hsub _ hj', hv⟩
    · rw [Mc]; exact hsub _ hj'
  · intro A hA h
    have : A = ⋃ j, A ∩ (Φ j '' closedBall 0 1) := by
      rw [← inter_iUnion]
      refine (inter_eq_left.2 fun v hv => ?_).symm
      obtain ⟨j, hj⟩ := hU v (hA hv)
      exact mem_iUnion.2 ⟨j, hsub _ hj⟩
    rw [this]
    refine (hlf.subset fun j => inter_subset_right).isClosed_iUnion fun j => ?_
    have := h _ ⟨j, rfl⟩
    rwa [Mc] at this
  · ext v
    simp only [mem_iUnion, Mc]
    constructor
    · rintro ⟨k, i, h⟩; exact hC _ h
    · intro h
      obtain ⟨j, hj⟩ := hU v h
      exact ⟨_, ⟨j, rfl⟩, hsub _ hj⟩
  · intro k A
    constructor
    · rintro ⟨i, h⟩
      exact ⟨i.1, (Mb k i).symm.trans h, i.2⟩
    · rintro ⟨j, h, h'⟩
      exact ⟨⟨j, h'⟩, (Mb k ⟨j, h'⟩).trans h⟩

def d (r : ℕ) : Bool → ℕ
  | false => 0
  | true => r

noncomputable def den {r : ℕ} (u : Fin r → ℝ) : ℝ := ∑ i, u i ^ 2 + (1 - ‖u‖) ^ 2

theorem den_pos {r : ℕ} (u : Fin r → ℝ) : 0 < den u := by
  unfold den
  have h1 : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_contra h
  have h2 : ∑ i, u i ^ 2 = 0 := by nlinarith [sq_nonneg (1 - ‖u‖)]
  have h3 : u = 0 := by
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).1 h2 i (Finset.mem_univ i)
    simpa using this
  subst h3
  simp at h

noncomputable def phiT {r : ℕ} (u : Fin r → ℝ) : Fin (r + 1) → ℝ :=
  Fin.cons (1 - 2 * (1 - ‖u‖) ^ 2 / den u) (fun i => 2 * (1 - ‖u‖) / den u * u i)

noncomputable def phiTinv {r : ℕ} (x : Fin (r + 1) → ℝ) : Fin r → ℝ :=
  fun i => (1 - x 0 + ‖Fin.tail x‖)⁻¹ * x i.succ

theorem phiT_sq {r : ℕ} (u : Fin r → ℝ) : ∑ i, phiT u i ^ 2 = 1 := by
  have h := den_pos u
  have h2 : ∑ i, u i ^ 2 = den u - (1 - ‖u‖) ^ 2 := by unfold den; ring
  rw [Fin.sum_univ_succ]
  simp only [phiT, Fin.cons_zero, Fin.cons_succ, mul_pow]
  rw [← Finset.mul_sum, h2]
  field_simp
  ring

theorem ray_iff {r : ℕ} (x : Fin (r + 1) → ℝ) (h : ∑ i, x i ^ 2 = 1) : OnRay x ↔ x 0 = 1 := by
  rw [Fin.sum_univ_succ] at h
  constructor
  · intro hr
    have h0 := (hr 0).1 rfl
    have : ∑ i : Fin r, x i.succ ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by
      rw [(hr i.succ).2 (by simp)]; simp
    rw [this] at h
    nlinarith
  · intro h0
    rw [h0] at h
    have h2 : ∑ i : Fin r, x i.succ ^ 2 = 0 := by linarith
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun (i : Fin r) _ => sq_nonneg (x i.succ))).1 h2
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [h0]
    · have := h3 i (Finset.mem_univ i)
      simp at this
      simp [this]

theorem phiT_ray {r : ℕ} (u : Fin r → ℝ) : OnRay (phiT u) ↔ ‖u‖ = 1 := by
  rw [ray_iff _ (phiT_sq u)]
  have h := den_pos u
  simp only [phiT, Fin.cons_zero]
  constructor
  · intro h1
    have h2 : 2 * (1 - ‖u‖) ^ 2 / den u = 0 := by linarith
    rw [div_eq_zero_iff] at h2
    rcases h2 with h2 | h2
    · have : (1 - ‖u‖) ^ 2 = 0 := by linarith
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      linarith
    · linarith
  · intro h1; rw [h1]; simp

theorem phiT_left {r : ℕ} (u : Fin r → ℝ) (hu : ‖u‖ < 1) : phiTinv (phiT u) = u := by
  have h := den_pos u
  have hg : 0 < 1 - ‖u‖ := by linarith
  have ht : Fin.tail (phiT u) = (2 * (1 - ‖u‖) / den u) • u := by
    funext i; simp [phiT, Fin.tail]
  funext i
  have hn : ‖Fin.tail (phiT u)‖ = 2 * (1 - ‖u‖) / den u * ‖u‖ := by
    rw [ht, norm_smul, Real.norm_of_nonneg (by positivity)]
  simp only [phiTinv, hn]
  simp only [phiT, Fin.cons_zero, Fin.cons_succ]
  have : 1 - (1 - 2 * (1 - ‖u‖) ^ 2 / den u) + 2 * (1 - ‖u‖) / den u * ‖u‖ = 2 * (1 - ‖u‖) / den u := by
    field_simp; ring
  rw [this, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem x0_lt {r : ℕ} (x : Fin (r + 1) → ℝ) (h : ∑ i, x i ^ 2 = 1) (hr : ¬ OnRay x) : x 0 < 1 := by
  rw [ray_iff x h] at hr
  rw [Fin.sum_univ_succ] at h
  have : 0 ≤ ∑ i : Fin r, x i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  exact lt_of_le_of_ne (by nlinarith) hr

theorem phiTinv_norm {r : ℕ} (x : Fin (r + 1) → ℝ) (h : x 0 < 1) :
    ‖phiTinv x‖ = (1 - x 0 + ‖Fin.tail x‖)⁻¹ * ‖Fin.tail x‖ := by
  have : phiTinv x = (1 - x 0 + ‖Fin.tail x‖)⁻¹ • Fin.tail x := by
    funext i; simp [phiTinv, Fin.tail]
  have h1 := norm_nonneg (Fin.tail x)
  rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]

theorem phiTinv_lt {r : ℕ} (x : Fin (r + 1) → ℝ) (h : x 0 < 1) : ‖phiTinv x‖ < 1 := by
  have h1 := norm_nonneg (Fin.tail x)
  rw [phiTinv_norm x h, inv_mul_lt_iff₀ (by linarith)]
  linarith

theorem phiT_right {r : ℕ} (x : Fin (r + 1) → ℝ) (h : ∑ i, x i ^ 2 = 1) (h0 : x 0 < 1) :
    phiT (phiTinv x) = x := by
  have h1 := norm_nonneg (Fin.tail x)
  have hD : 0 < 1 - x 0 + ‖Fin.tail x‖ := by linarith
  have hx : 0 < 1 - x 0 := by linarith
  have hg : 1 - ‖phiTinv x‖ = (1 - x 0) / (1 - x 0 + ‖Fin.tail x‖) := by
    rw [phiTinv_norm x h0]; field_simp; ring
  rw [Fin.sum_univ_succ] at h
  have hN : ∑ i, phiTinv x i ^ 2 = (1 - x 0 ^ 2) / (1 - x 0 + ‖Fin.tail x‖) ^ 2 := by
    simp only [phiTinv, mul_pow]
    rw [← Finset.mul_sum, show ∑ i : Fin r, x i.succ ^ 2 = 1 - x 0 ^ 2 by linarith]
    field_simp
  have hd : den (phiTinv x) = 2 * (1 - x 0) / (1 - x 0 + ‖Fin.tail x‖) ^ 2 := by
    unfold den; rw [hN, hg]; field_simp; ring
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [phiT, Fin.cons_zero, hd, hg]
    field_simp; ring
  · simp only [phiT, Fin.cons_succ, hd, hg, phiTinv]
    field_simp

theorem phiT_cont {r : ℕ} : Continuous (phiT (r := r)) := by
  have hd : Continuous (den (r := r)) := by unfold den; fun_prop
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [phiT, Fin.cons_zero]
    exact continuous_const.sub (Continuous.div (by fun_prop) hd fun u => (den_pos u).ne')
  · simp only [phiT, Fin.cons_succ]
    exact (Continuous.div (by fun_prop) hd fun u => (den_pos u).ne').mul (continuous_apply i)

theorem phiTinv_cont {r : ℕ} : ContinuousOn (phiTinv (r := r)) {x | x 0 < 1} := by
  refine continuousOn_pi.2 fun i => ?_
  have ht : Continuous (fun x : Fin (r + 1) → ℝ => Fin.tail x) := by
    unfold Fin.tail; fun_prop
  refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_) (by fun_prop)
  have h1 := norm_nonneg (Fin.tail x)
  have : x 0 < 1 := hx
  linarith

noncomputable def phi (r : ℕ) : (b : Bool) → (Fin (d r b) → ℝ) → (Fin (r + 1) → ℝ)
  | false, _ => Fin.cons 1 0
  | true, u => phiT u

noncomputable def phiInv (r : ℕ) : (b : Bool) → (Fin (r + 1) → ℝ) → (Fin (d r b) → ℝ)
  | false, _ => 0
  | true, x => phiTinv x

theorem phi_sq (r b u) : ∑ i, phi r b u i ^ 2 = 1 := by
  cases b
  · simp [phi, Fin.sum_univ_succ]
  · exact phiT_sq u

theorem phi_ray (r b u) : OnRay (phi r b u) ↔ (b = false ∨ ‖u‖ = 1) := by
  cases b
  · rw [ray_iff _ (phi_sq r _ u)]; simp [phi]
  · simp only [Bool.true_eq_false, false_or]; exact phiT_ray u

theorem phi_left (r b u) (hu : ‖u‖ < 1) : phiInv r b (phi r b u) = u := by
  cases b
  · funext i; exact Fin.elim0 i
  · exact phiT_left u hu

theorem phi_right (r b x) (h : ∑ i, x i ^ 2 = 1) (hb : OnRay x ↔ b = false) :
    phi r b (phiInv r b x) = x ∧ ‖phiInv r b x‖ < 1 := by
  cases b
  · have hr := hb.2 rfl
    have h0 := (ray_iff x h).1 hr
    refine ⟨?_, by simp [phiInv]⟩
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [phi, h0]
    · simp [phi, (hr i.succ).2 (by simp)]
  · have h0 := x0_lt x h (by simpa using hb)
    exact ⟨phiT_right x h h0, phiTinv_lt x h0⟩

theorem phi_cont (r b) : Continuous (phi r b) := by
  cases b
  · exact continuous_const
  · exact phiT_cont

theorem phiInv_cont (r b) :
    ContinuousOn (phiInv r b) {x | ∑ i, x i ^ 2 = 1 ∧ (OnRay x ↔ b = false)} := by
  cases b
  · exact continuousOn_const
  · exact phiTinv_cont.mono fun x hx => x0_lt x hx.1 (by simpa using hx.2)

/-! ### Faces of the grid -/

section face
variable {q : ℕ}

noncomputable def face (S : Finset (Fin q)) (m : Fin q → ℤ) (w : S → ℝ) : Fin q → ℝ :=
  fun j => if h : j ∈ S then m j + (w ⟨j, h⟩ + 1) / 2 else m j

noncomputable def faceInv (S : Finset (Fin q)) (m : Fin q → ℤ) (y : Fin q → ℝ) : S → ℝ :=
  fun j => 2 * (y j - m j) - 1

theorem face_cont (S : Finset (Fin q)) (m : Fin q → ℤ) : Continuous (face S m) := by
  refine continuous_pi fun j => ?_
  unfold face
  by_cases h : j ∈ S
  · simp only [h, dite_true]; fun_prop
  · simp only [h, dite_false]; fun_prop

theorem faceInv_cont (S : Finset (Fin q)) (m : Fin q → ℤ) : Continuous (faceInv S m) := by
  unfold faceInv; fun_prop

theorem face_left (S : Finset (Fin q)) (m : Fin q → ℤ) (w) : faceInv S m (face S m w) = w := by
  funext j
  simp only [faceInv, face, j.2, dite_true]
  ring

theorem face_right (S : Finset (Fin q)) (m : Fin q → ℤ) (y) (hy : y ∈ openFace S m) :
    face S m (faceInv S m y) = y := by
  funext j
  by_cases h : j ∈ S
  · simp only [faceInv, face, h, dite_true]; ring
  · simp only [face, h, dite_false]; exact ((hy j).2 h).symm

theorem face_mem (S : Finset (Fin q)) (m : Fin q → ℤ) (w) (hw : ‖w‖ < 1) : face S m w ∈ openFace S m := by
  intro j
  refine ⟨fun h => ?_, fun h => by simp [face, h]⟩
  have := (pi_norm_lt_iff one_pos).1 hw ⟨j, h⟩
  rw [Real.norm_eq_abs, abs_lt] at this
  simp only [face, h, dite_true]
  constructor <;> linarith

theorem faceInv_lt (S : Finset (Fin q)) (m : Fin q → ℤ) (y) (hy : y ∈ openFace S m) :
    ‖faceInv S m y‖ < 1 := by
  refine (pi_norm_lt_iff one_pos).2 fun j => ?_
  have := (hy j).1 j.2
  rw [Real.norm_eq_abs, abs_lt]
  simp only [faceInv]
  constructor <;> linarith

theorem face_closed (S : Finset (Fin q)) (m : Fin q → ℤ) (w) (hw : ‖w‖ ≤ 1) (j) :
    (m j : ℝ) ≤ face S m w j ∧ face S m w j ≤ m j + 1 := by
  by_cases h : j ∈ S
  · have := (pi_norm_le_iff_of_nonneg one_pos.le).1 hw ⟨j, h⟩
    rw [Real.norm_eq_abs, abs_le] at this
    simp only [face, h, dite_true]
    constructor <;> linarith
  · simp [face, h]

theorem int_absurd {a b : ℤ} {y : ℝ} (h1 : (a : ℝ) < y) (h2 : y < a + 1) (h3 : y = b) : False := by
  subst h3
  have h1' : a < b := by exact_mod_cast h1
  have h2' : b < a + 1 := by exact_mod_cast h2
  omega

theorem openFace_unique (S S' : Finset (Fin q)) (m m' : Fin q → ℤ) (y)
    (h : y ∈ openFace S m) (h' : y ∈ openFace S' m') : S = S' ∧ m = m' := by
  have hS : S = S' := by
    ext j
    constructor
    · intro hj
      by_contra hj'
      exact int_absurd ((h j).1 hj).1 ((h j).1 hj).2 ((h' j).2 hj')
    · intro hj
      by_contra hj'
      exact int_absurd ((h' j).1 hj).1 ((h' j).1 hj).2 ((h j).2 hj')
  subst hS
  refine ⟨rfl, ?_⟩
  funext j
  by_cases hj : j ∈ S
  · have h1 := (h j).1 hj
    have h2 := (h' j).1 hj
    have a : m j < m' j + 1 := by exact_mod_cast h1.1.trans h2.2
    have b : m' j < m j + 1 := by exact_mod_cast h2.1.trans h1.2
    omega
  · have h1 := (h j).2 hj
    have h2 := (h' j).2 hj
    exact_mod_cast h1.symm.trans h2

theorem openFace_exists (y : Fin q → ℝ) : ∃ S m, y ∈ openFace S m := by
  classical
  refine ⟨Finset.univ.filter fun j => y j ≠ ⌊y j⌋, fun j => ⌊y j⌋, fun j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact ⟨lt_of_le_of_ne (Int.floor_le _) (Ne.symm h), Int.lt_floor_add_one _⟩
  · simpa using h

theorem face_subset (S S' : Finset (Fin q)) (m m' : Fin q → ℤ) (w)
    (h : face S m w ∈ openFace S' m') : S' ⊆ S := by
  intro j hj
  by_contra hj'
  exact int_absurd ((h j).1 hj).1 ((h j).1 hj).2 (by simp [face, hj'] : face S m w j = m j)

theorem face_ssubset (S S' : Finset (Fin q)) (m m' : Fin q → ℤ) (w) (hw : ‖w‖ = 1)
    (h : face S m w ∈ openFace S' m') : S'.card < S.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨face_subset S S' m m' w h, ?_⟩)
  rintro rfl
  have hlt : ‖w‖ < 1 := by
    refine (pi_norm_lt_iff one_pos).2 fun j => ?_
    have h1 := (h j).1 j.2
    have h2 := (pi_norm_le_iff_of_nonneg one_pos.le).1 hw.le j
    refine lt_of_le_of_ne h2 fun h3 => ?_
    simp only [face, j.2, dite_true] at h1
    rw [Real.norm_eq_abs] at h3
    rcases (abs_eq one_pos.le).1 h3 with h4 | h4
    · rw [h4] at h1
      exact int_absurd h1.1 h1.2 (b := m j + 1) (by push_cast; ring)
    · rw [h4] at h1
      exact int_absurd h1.1 h1.2 (b := m j) (by ring)
  linarith

end face

/-! ### The charts -/

section chart
variable {n r q : ℕ}

noncomputable def rho (y : Fin q → ℝ) : ℝ := √(1 + ∑ j, y j ^ 2)

theorem sum_nn (y : Fin q → ℝ) : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem rho_pos (y : Fin q → ℝ) : 0 < rho y := Real.sqrt_pos.2 (by have := sum_nn y; linarith)

theorem rho_sq (y : Fin q → ℝ) : rho y ^ 2 = 1 + ∑ j, y j ^ 2 :=
  Real.sq_sqrt (by have := sum_nn y; linarith)

theorem rho_cont : Continuous (rho (q := q)) := by unfold rho; fun_prop

theorem onRay_smul {p : ℕ} (c : ℝ) (hc : 0 < c) (x : Fin p → ℝ) : OnRay (c • x) ↔ OnRay x := by
  unfold OnRay
  simp [hc, hc.ne', mul_pos_iff_of_pos_left]

theorem sum_smul_sq {p : ℕ} (c : ℝ) (x : Fin p → ℝ) : ∑ i, (c • x) i ^ 2 = c ^ 2 * ∑ i, x i ^ 2 := by
  simp [mul_pow, Finset.mul_sum]

variable (Q : QuadraticForm ℝ (Fin n → ℝ)) (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin (r + 1) → ℝ) × (Fin q → ℝ))

/-- the point over `y` in the direction `s` -/
noncomputable def pt (s : Fin (r + 1) → ℝ) (y : Fin q → ℝ) : Fin n → ℝ := e.symm (rho y • s, y)

variable {Q}

theorem mem_quadric (he : IsSignatureCoord Q e) (v) :
    v ∈ quadric Q ↔ ∑ i, (e v).1 i ^ 2 = rho (e v).2 ^ 2 := by
  rw [rho_sq]
  change Q v = 1 ↔ _
  rw [he v]
  constructor <;> intro h <;> linarith

theorem pt_mem (he : IsSignatureCoord Q e) (s y) (hs : ∑ i, s i ^ 2 = 1) : pt e s y ∈ quadric Q := by
  rw [mem_quadric e he]
  simp only [pt, LinearEquiv.apply_symm_apply]
  rw [sum_smul_sq, hs, mul_one]

theorem econt : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
theorem escont : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional

theorem pt_cont2 {Z : Type} [TopologicalSpace Z] {s : Z → Fin (r + 1) → ℝ} {y : Z → Fin q → ℝ}
    (hs : Continuous s) (hy : Continuous y) : Continuous fun z => pt e (s z) (y z) := by
  have h1 : Continuous fun z => rho (y z) := rho_cont.comp hy
  have h2 : Continuous fun z => ((rho (y z) • s z, y z) : (Fin (r + 1) → ℝ) × (Fin q → ℝ)) :=
    (h1.smul hs).prodMk hy
  have h3 := escont e
  unfold pt
  exact h3.comp h2

noncomputable def dir (v : Fin n → ℝ) : Fin (r + 1) → ℝ := (rho (e v).2)⁻¹ • (e v).1

theorem dir_cont : Continuous (dir e) := by
  have h := econt e
  have h2 : Continuous fun v => rho (e v).2 := rho_cont.comp (by fun_prop)
  exact (h2.inv₀ fun v => (rho_pos _).ne').smul (by fun_prop)

theorem dir_sq (he : IsSignatureCoord Q e) (v) (hv : v ∈ quadric Q) : ∑ i, dir e v i ^ 2 = 1 := by
  rw [dir, sum_smul_sq, (mem_quadric e he v).1 hv]
  have := rho_pos (e v).2
  field_simp

theorem dir_ray (v) : OnRay (dir e v) ↔ OnRay (e v).1 := onRay_smul _ (inv_pos.2 (rho_pos _)) _

theorem pt_dir (v) : pt e (dir e v) (e v).2 = v := by
  rw [pt, dir, smul_smul, mul_inv_cancel₀ (rho_pos _).ne', one_smul]
  simp

theorem dir_pt (s y) : dir e (pt e s y) = s := by
  simp only [dir, pt, LinearEquiv.apply_symm_apply]
  rw [smul_smul, inv_mul_cancel₀ (rho_pos _).ne', one_smul]

theorem e_pt_snd (s y) : (e (pt e s y)).2 = y := by simp [pt]

theorem pt_ray (s y) : OnRay (e (pt e s y)).1 ↔ OnRay s := by rw [← dir_ray, dir_pt]

/-- index of all cells -/
abbrev Idx (q : ℕ) := Bool × Finset (Fin q) × (Fin q → ℤ)

variable (Q)
def cellOf (j : Idx q) : Set (Fin n → ℝ) :=
  {v | v ∈ quadric Q ∧ (OnRay (e v).1 ↔ j.1 = false) ∧ (e v).2 ∈ openFace j.2.1 j.2.2}

abbrev Tp (r : ℕ) (j : Idx q) : Type := Fin (d r j.1) ⊕ j.2.1

variable {Q}

theorem norm_inl {α β : Type} [Fintype α] [Fintype β] (z : α ⊕ β → ℝ) : ‖z ∘ Sum.inl‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm z (Sum.inl i)
theorem norm_inr {α β : Type} [Fintype α] [Fintype β] (z : α ⊕ β → ℝ) : ‖z ∘ Sum.inr‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm z (Sum.inr i)
theorem norm_elim {α β : Type} [Fintype α] [Fintype β] (z : α ⊕ β → ℝ) (h1 : ‖z ∘ Sum.inl‖ < 1)
    (h2 : ‖z ∘ Sum.inr‖ < 1) : ‖z‖ < 1 := by
  refine (pi_norm_lt_iff one_pos).2 ?_
  rintro (i | i)
  · exact (pi_norm_lt_iff one_pos).1 h1 i
  · exact (pi_norm_lt_iff one_pos).1 h2 i

noncomputable def chart (he : IsSignatureCoord Q e) (j : Idx q) : PartialEquiv (Tp r j → ℝ) (Fin n → ℝ) where
  toFun z := pt e (phi r j.1 (z ∘ Sum.inl)) (face j.2.1 j.2.2 (z ∘ Sum.inr))
  invFun v := Sum.elim (phiInv r j.1 (dir e v)) (faceInv j.2.1 j.2.2 (e v).2)
  source := ball 0 1
  target := cellOf Q e j
  map_source' z hz := by
    have hz' : ‖z‖ < 1 := by simpa using hz
    refine ⟨pt_mem e he _ _ (phi_sq _ _ _), ?_, ?_⟩
    · rw [pt_ray, phi_ray]
      have : ‖z ∘ Sum.inl‖ ≠ 1 := ((norm_inl z).trans_lt hz').ne
      simp [this]
    · rw [e_pt_snd]
      exact face_mem _ _ _ ((norm_inr z).trans_lt hz')
  map_target' v hv := by
    have := phi_right r j.1 (dir e v) (dir_sq e he v hv.1) ((dir_ray e v).trans hv.2.1)
    rw [mem_ball_zero_iff]
    apply norm_elim
    · simpa using this.2
    · simpa using faceInv_lt _ _ _ hv.2.2
  left_inv' z hz := by
    have hz' : ‖z‖ < 1 := by simpa using hz
    rw [dir_pt, e_pt_snd, face_left, phi_left _ _ _ ((norm_inl z).trans_lt hz')]
    exact Sum.elim_comp_inl_inr z
  right_inv' v hv := by
    have := phi_right r j.1 (dir e v) (dir_sq e he v hv.1) ((dir_ray e v).trans hv.2.1)
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, this.1, face_right _ _ _ hv.2.2, pt_dir]

theorem chart_cont (he : IsSignatureCoord Q e) (j : Idx q) : Continuous (chart e he j) := by
  change Continuous fun z => pt e (phi r j.1 (z ∘ Sum.inl)) (face j.2.1 j.2.2 (z ∘ Sum.inr))
  have a1 : Continuous fun z : Tp r j → ℝ => z ∘ Sum.inl := continuous_pi fun i => continuous_apply _
  have a2 : Continuous fun z : Tp r j → ℝ => z ∘ Sum.inr := continuous_pi fun i => continuous_apply _
  have h1 : Continuous fun z : Tp r j → ℝ => phi r j.1 (z ∘ Sum.inl) := (phi_cont r j.1).comp a1
  have h2 : Continuous fun z : Tp r j → ℝ => face j.2.1 j.2.2 (z ∘ Sum.inr) :=
    (face_cont j.2.1 j.2.2).comp a2
  exact pt_cont2 e h1 h2

theorem chart_symm_cont (he : IsSignatureCoord Q e) (j : Idx q) :
    ContinuousOn (chart e he j).symm (chart e he j).target := by
  change ContinuousOn (fun v => Sum.elim (phiInv r j.1 (dir e v)) (faceInv j.2.1 j.2.2 (e v).2)) (cellOf Q e j)
  have h1 : ContinuousOn (fun v => phiInv r j.1 (dir e v)) (cellOf Q e j) :=
    (phiInv_cont r j.1).comp (dir_cont e).continuousOn fun v hv =>
      ⟨dir_sq e he v hv.1, (dir_ray e v).trans hv.2.1⟩
  have h2 : Continuous (fun v => faceInv j.2.1 j.2.2 (e v).2) :=
    (faceInv_cont _ _).comp (continuous_snd.comp (econt e))
  refine continuousOn_pi.2 ?_
  rintro (i | i)
  · exact continuousOn_pi.1 h1 i
  · exact ((continuous_apply i).comp h2).continuousOn

theorem cell_unique (j j' : Idx q) (v) (h : v ∈ cellOf Q e j) (h' : v ∈ cellOf Q e j') : j = j' := by
  obtain ⟨b, S, m⟩ := j
  obtain ⟨b', S', m'⟩ := j'
  obtain ⟨rfl, rfl⟩ := openFace_unique _ _ _ _ _ h.2.2 h'.2.2
  have := h.2.1.symm.trans h'.2.1
  simp only at this
  cases b <;> cases b' <;> simp_all

theorem cell_exists (v) (h : v ∈ quadric Q) : ∃ j : Idx q, v ∈ cellOf Q e j := by
  obtain ⟨S, m, hy⟩ := openFace_exists (e v).2
  by_cases hr : OnRay (e v).1
  · exact ⟨(false, S, m), h, by simp [hr], hy⟩
  · exact ⟨(true, S, m), h, by simp [hr], hy⟩

theorem chart_dim (he : IsSignatureCoord Q e) (j j' : Idx q) (z : Tp r j → ℝ) (hz : z ∈ sphere (0 : Tp r j → ℝ) 1)
    (h : chart e he j z ∈ cellOf Q e j') : Fintype.card (Tp r j') < Fintype.card (Tp r j) := by
  have hz' : ‖z‖ = 1 := by simpa using hz
  obtain ⟨-, h1, h2⟩ := h
  change OnRay (e (pt e (phi r j.1 (z ∘ Sum.inl)) (face j.2.1 j.2.2 (z ∘ Sum.inr)))).1 ↔ _ at h1
  change (e (pt e (phi r j.1 (z ∘ Sum.inl)) (face j.2.1 j.2.2 (z ∘ Sum.inr)))).2 ∈ _ at h2
  rw [pt_ray, phi_ray] at h1
  rw [e_pt_snd] at h2
  obtain ⟨b, S, m⟩ := j
  obtain ⟨b', S', m'⟩ := j'
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
  change d r b' + S'.card < d r b + S.card
  simp only at h1 h2 z
  have hle : S'.card ≤ S.card := Finset.card_le_card (face_subset _ _ _ _ _ h2)
  by_cases hw : ‖z ∘ Sum.inr‖ = 1
  · have : S'.card < S.card := face_ssubset _ _ _ _ _ hw h2
    have : d r b' ≤ d r b := by
      cases b' <;> cases b <;> simp_all [d]
    omega
  · have hw' : ‖z ∘ Sum.inr‖ < 1 := lt_of_le_of_ne ((norm_inr z).trans hz'.le) hw
    have hu : ‖z ∘ Sum.inl‖ = 1 := by
      by_contra hu
      have := norm_elim z (lt_of_le_of_ne ((norm_inl z).trans hz'.le) hu) hw'
      linarith
    have hb' : b' = false := h1.1 (Or.inr hu)
    subst hb'
    have : 0 < d r b := by
      rcases Nat.eq_zero_or_pos (d r b) with h0 | h0
      · exfalso
        have : IsEmpty (Fin (d r b)) := by rw [h0]; infer_instance
        have : z ∘ Sum.inl = 0 := Subsingleton.elim _ _
        rw [this] at hu
        simp at hu
      · exact h0
    have h00 : d r false = 0 := rfl
    omega

theorem chart_lf (he : IsSignatureCoord Q e) :
    LocallyFinite fun j : Idx q => chart e he j '' closedBall 0 1 := by
  intro v
  refine ⟨{v' | ∀ j, (e v').2 j ∈ Ioo ((e v).2 j - 1) ((e v).2 j + 1)}, ?_, ?_⟩
  · have ho : IsOpen {v' | ∀ j, (e v').2 j ∈ Ioo ((e v).2 j - 1) ((e v).2 j + 1)} := by
      have h := econt e
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (by fun_prop)
    exact ho.mem_nhds fun j => ⟨by linarith, by linarith⟩
  · have fin : (Set.univ ×ˢ (Set.univ ×ˢ (Set.univ.pi fun j => Icc ⌊(e v).2 j - 2⌋ ⌈(e v).2 j + 1⌉)) :
        Set (Idx q)).Finite :=
      Set.finite_univ.prod (Set.finite_univ.prod (Set.Finite.pi fun j => Set.finite_Icc _ _))
    refine fin.subset ?_
    rintro ⟨b, S, m⟩ ⟨w, ⟨z, hz, rfl⟩, hw⟩
    refine ⟨mem_univ _, mem_univ _, fun j _ => ?_⟩
    have h1 := hw j
    change (e (pt e _ (face S m (z ∘ Sum.inr)))).2 j ∈ _ at h1
    rw [e_pt_snd] at h1
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    have h2 := face_closed S m _ ((norm_inr z).trans hz') j
    constructor
    · have : ((⌊(e v).2 j - 2⌋ : ℤ) : ℝ) ≤ m j := (Int.floor_le _).trans (by linarith [h1.1])
      exact_mod_cast this
    · have : ((m j : ℤ) : ℝ) ≤ ⌈(e v).2 j + 1⌉ := le_trans (by linarith [h1.2]) (Int.le_ceil _)
      exact_mod_cast this

theorem cw (he : IsSignatureCoord Q e) (C : Set (Fin n → ℝ)) (hC : C ∈ components (quadric Q)) :
    ∃ cw : Topology.CWComplex C, ∀ (k : ℕ) (A : Set (Fin n → ℝ)),
      (∃ i : cw.cell k, cw.map k i '' ball 0 1 = A) ↔
        ∃ j : Idx q, cellOf Q e j ⊆ C ∧ cellOf Q e j = A ∧ d r j.1 + j.2.1.card = k := by
  obtain ⟨v, hv, rfl⟩ := hC
  -- a closed cell meeting the component lies in it
  have key : ∀ j : Idx q, (chart e he j '' closedBall 0 1 ∩ connectedComponentIn (quadric Q) v).Nonempty →
      chart e he j '' closedBall 0 1 ⊆ connectedComponentIn (quadric Q) v := by
    rintro j ⟨a, ha, ha'⟩
    rw [connectedComponentIn_eq ha']
    refine IsPreconnected.subset_connectedComponentIn
      ((convex_closedBall _ _).isPreconnected.image _ (chart_cont e he j).continuousOn) ha ?_
    rintro _ ⟨z, -, rfl⟩
    exact pt_mem e he _ _ (phi_sq _ _ _)
  have tgt : ∀ j : Idx q, chart e he j '' ball 0 1 = cellOf Q e j := fun j =>
    (chart e he j).image_source_eq_target
  have sub : ∀ j : Idx q, cellOf Q e j ⊆ chart e he j '' closedBall 0 1 := fun j => by
    rw [← tgt]; exact image_mono ball_subset_closedBall
  obtain ⟨cw, h⟩ := mkCW (connectedComponentIn (quadric Q) v)
    {j : Idx q // cellOf Q e j ⊆ connectedComponentIn (quadric Q) v}
    (fun j => Tp r j.1) (fun j => chart e he j.1) (fun _ => rfl)
    (fun j => (chart_cont e he j.1).continuousOn) (fun j => chart_symm_cont e he j.1)
    (fun j j' v h h' => Subtype.ext (cell_unique e _ _ v h h'))
    (fun j => key j.1 (by
      have : chart e he j.1 0 ∈ cellOf Q e j.1 := (chart e he j.1).map_source (mem_ball_self one_pos)
      exact ⟨_, sub _ this, j.2 this⟩))
    (fun a ha => by
      obtain ⟨j, hj⟩ := cell_exists e a (connectedComponentIn_subset _ _ ha)
      exact ⟨⟨j, (sub j).trans (key j ⟨a, sub j hj, ha⟩)⟩, hj⟩)
    (fun j z hz j' h => chart_dim e he _ _ z hz h)
    ((chart_lf e he).comp_injective Subtype.val_injective)
  refine ⟨cw, fun k A => (h k A).trans ?_⟩
  constructor
  · rintro ⟨j, h1, h2⟩
    exact ⟨j.1, j.2, h1, by simpa using h2⟩
  · rintro ⟨j, h1, h2, h3⟩
    exact ⟨⟨j, h1⟩, h2, by simpa using h3⟩

/-! ### Number of components -/

theorem comps_one (H : Set (Fin n → ℝ)) (h : IsConnected H) : (components H).encard = 1 := by
  rw [encard_eq_one]
  refine ⟨H, ?_⟩
  ext C
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact h.isPreconnected.connectedComponentIn hv
  · rintro rfl
    obtain ⟨v, hv⟩ := h.nonempty
    exact ⟨v, hv, (h.isPreconnected.connectedComponentIn hv).symm⟩

theorem conn_ge (he : IsSignatureCoord Q e) (hr : 0 < r) : IsConnected (quadric Q) := by
  have : quadric Q = (fun a : (Fin r → ℝ) × (Fin q → ℝ) => pt e (phiT a.1) a.2) '' (closedBall 0 1 ×ˢ univ) := by
    ext v
    constructor
    · intro hv
      by_cases h : OnRay (dir e v)
      · have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
        refine ⟨(fun _ => 1, (e v).2), ⟨by simp, mem_univ _⟩, ?_⟩
        have h1 : OnRay (phiT (fun _ : Fin r => (1 : ℝ))) := (phiT_ray _).2 (by simp)
        have h2 : phiT (fun _ : Fin r => (1 : ℝ)) = dir e v := by
          funext i
          refine Fin.cases ?_ (fun i => ?_) i
          · rw [(ray_iff _ (phiT_sq _)).1 h1, (ray_iff _ (dir_sq e he v hv)).1 h]
          · rw [(h1 i.succ).2 (by simp), (h i.succ).2 (by simp)]
        change pt e (phiT _) _ = v
        rw [h2, pt_dir]
      · have h0 := x0_lt _ (dir_sq e he v hv) h
        refine ⟨(phiTinv (dir e v), (e v).2), ⟨?_, mem_univ _⟩, ?_⟩
        · simpa using (phiTinv_lt _ h0).le
        · change pt e (phiT _) _ = v
          rw [phiT_right _ (dir_sq e he v hv) h0, pt_dir]
    · rintro ⟨a, -, rfl⟩
      exact pt_mem e he _ _ (phiT_sq _)
  rw [this]
  refine IsConnected.image ?_ _ ?_
  · exact ((convex_closedBall _ _).isConnected ⟨0, by simp⟩).prod isConnected_univ
  · exact (pt_cont2 e (phiT_cont.comp continuous_fst) continuous_snd).continuousOn

theorem comps_two (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ) × (Fin q → ℝ)) (he : IsSignatureCoord Q e) :
    (components (quadric Q)).encard = 2 := by
  let P : ℝ → Set (Fin n → ℝ) := fun s => range fun y => pt e (fun _ => s) y
  have hsq : ∀ s : ℝ, s ^ 2 = 1 → ∑ i : Fin 1, (fun _ => s : Fin 1 → ℝ) i ^ 2 = 1 := fun s h => by simp [h]
  have hPc : ∀ s, IsPreconnected (P s) := fun s =>
    isPreconnected_range (pt_cont2 e continuous_const continuous_id)
  have hPs : ∀ s : ℝ, s ^ 2 = 1 → P s ⊆ quadric Q := by
    rintro s h _ ⟨y, rfl⟩; exact pt_mem e he _ _ (hsq s h)
  have hcov : ∀ v ∈ quadric Q, v ∈ P (dir e v 0) ∧ dir e v 0 ^ 2 = 1 := by
    intro v hv
    have h1 := dir_sq e he v hv
    refine ⟨⟨(e v).2, ?_⟩, by simpa using h1⟩
    have : (fun _ => dir e v 0 : Fin 1 → ℝ) = dir e v := by
      funext i; rw [Subsingleton.elim i 0]
    change pt e (fun _ => dir e v 0) _ = v
    rw [this, pt_dir]
  have hcomp : ∀ v ∈ quadric Q, connectedComponentIn (quadric Q) v = P (dir e v 0) := by
    intro v hv
    obtain ⟨h1, h2⟩ := hcov v hv
    refine Subset.antisymm ?_ ((hPc _).subset_connectedComponentIn h1 (hPs _ h2))
    intro w hw
    have hwH := connectedComponentIn_subset _ _ hw
    obtain ⟨h3, h4⟩ := hcov w hwH
    have hf : Continuous fun v => dir e v 0 := (continuous_apply 0).comp (dir_cont e)
    have hpre := (isPreconnected_connectedComponentIn (x := v) (F := quadric Q)).image _ hf.continuousOn
    have ho := hpre.ordConnected
    have m1 := mem_image_of_mem (fun v => dir e v 0) (mem_connectedComponentIn hv)
    have m2 := mem_image_of_mem (fun v => dir e v 0) hw
    have hno : (0 : ℝ) ∉ (fun v => dir e v 0) '' connectedComponentIn (quadric Q) v := by
      rintro ⟨u, hu, hu0⟩
      have := (hcov u (connectedComponentIn_subset _ _ hu)).2
      simp only at hu0
      rw [hu0] at this
      norm_num at this
    have heq : dir e w 0 = dir e v 0 := by
      rcases sq_eq_one_iff_of_real h2 with a | a <;> rcases sq_eq_one_iff_of_real h4 with b | b
      · rw [a, b]
      · exact absurd (ho.out m2 m1 (show (0:ℝ) ∈ Icc _ _ by simp only [a, b]; norm_num)) hno
      · exact absurd (ho.out m1 m2 (show (0:ℝ) ∈ Icc _ _ by simp only [a, b]; norm_num)) hno
      · rw [a, b]
    rwa [heq] at h3
  have : components (quadric Q) = {P 1, P (-1)} := by
    ext C
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [hcomp v hv]
      rcases sq_eq_one_iff_of_real (hcov v hv).2 with a | a <;> simp [a]
    · have : ∀ s : ℝ, s ^ 2 = 1 → P s ∈ components (quadric Q) := fun s hs => by
        have h0 : pt e (fun _ => s) 0 ∈ quadric Q := pt_mem e he _ _ (hsq s hs)
        exact ⟨_, h0, by rw [hcomp _ h0, dir_pt]⟩
      rintro (rfl | rfl)
      · exact this _ (by norm_num)
      · exact this _ (by norm_num)
  rw [this, encard_pair]
  intro h
  have h1 : pt e (fun _ => 1) 0 ∈ P (-1) := h ▸ ⟨0, rfl⟩
  obtain ⟨y, hy⟩ := h1
  have := congrArg (fun v => dir e v 0) hy
  simp only [dir_pt] at this
  norm_num at this

end chart

end OMA.P_mo_168669_c2

open OMA.S_mo_168669_c2 OMA.P_mo_168669_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_168669_c2.main := by
  intro n p q Q e he
  rcases p with _ | r
  · have h0 : quadric Q = ∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hv
      have h1 : Q v = 1 := hv
      rw [he v] at h1
      have h2 := sum_nn (e v).2
      simp at h1
      linarith
    have h1 : components (quadric Q) = ∅ := by
      ext C
      simp [components, h0]
    rw [h1]
    exact ⟨by simp, fun C hC => absurd hC (Set.notMem_empty C)⟩
  · refine ⟨?_, fun C hC => ?_⟩
    · rcases r with _ | r
      · simpa using comps_two e he
      · simpa using comps_one _ (conn_ge e he (Nat.succ_pos r))
    · obtain ⟨cw, h⟩ := cw e he C hC
      have hf : ∀ S m, cellOf Q e (false, S, m) = rayCell Q e S m := fun S m => by
        ext v; simp [cellOf, rayCell]
      have ht : ∀ S m, cellOf Q e (true, S, m) = offCell Q e S m := fun S m => by
        ext v; simp [cellOf, offCell]
      refine ⟨cw, fun k A => (h k A).trans ?_⟩
      constructor
      · rintro ⟨⟨b, S, m⟩, h1, rfl, h3⟩
        refine ⟨h1, S, m, ?_⟩
        cases b
        · left; exact ⟨hf S m, by simp only [d] at h3; omega⟩
        · right; exact ⟨ht S m, by simp only [d] at h3; omega⟩
      · rintro ⟨h1, S, m, ⟨rfl, h3⟩ | ⟨rfl, h3⟩⟩
        · exact ⟨(false, S, m), by rwa [hf], hf S m, by simp only [d]; omega⟩
        · exact ⟨(true, S, m), by rwa [ht], ht S m, by simp only [d]; omega⟩
