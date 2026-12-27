import OMAStatements.S_arxiv_2507_03676
open OMA.S_arxiv_2507_03676

namespace L2S
open Finset
open scoped Classical

/-- `φ` restricted to `D` is an embedding of `H[D]` in `G`. -/
def PE {n : ℕ} (G H : SimpleGraph (Fin n)) (D : Finset (Fin n)) (φ : Fin n → Fin n) : Prop :=
  Set.InjOn φ (D : Set (Fin n)) ∧ ∀ x ∈ D, ∀ y ∈ D, H.Adj x y → G.Adj (φ x) (φ y)

/-- every vertex has at most `q n` non-neighbours (itself included) -/
def Dns {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℝ) : Prop :=
  ∀ v, ((univ.filter fun x => ¬ G.Adj v x).card : ℝ) ≤ q * n

def Sprs {n : ℕ} (H : SimpleGraph (Fin n)) (Δ : ℕ) : Prop :=
  ∀ v, (univ.filter fun u => H.Adj v u).card ≤ Δ

noncomputable def goodSet {n : ℕ} (G H : SimpleGraph (Fin n)) (φ : Fin n → Fin n)
    (J : Finset (Fin n)) (y : Fin n) (L : Finset (Fin n)) : Finset (Fin n) :=
  J.filter fun v => (∀ z ∈ L, G.Adj z (φ v)) ∧ ∀ u, H.Adj v u → G.Adj y (φ u)

/-- iterated conditional expectation of `Ψ` when the coordinates in the list are drawn in turn -/
noncomputable def cE {X : Type} [Fintype X] (p : ℕ → (ℕ → X) → X → ℝ) :
    List ℕ → ((ℕ → X) → ℝ) → (ℕ → X) → ℝ
  | [], Ψ, φ => Ψ φ
  | i :: l, Ψ, φ => ∑ y, p i φ y * cE p l Ψ (Function.update φ i y)

/-- softmax kernel on the admissible set `C i φ` with penalties `w` -/
noncomputable def ker {X : Type} [Fintype X] (C : ℕ → (ℕ → X) → Finset X) (w : X → ℝ)
    (i : ℕ) (φ : ℕ → X) (x : X) : ℝ :=
  if x ∈ C i φ then Real.exp (- w x) / ∑ y ∈ C i φ, Real.exp (- w y) else 0



/-- vertex number `l` of the path from `x` that raises the coordinates in the order `σ` -/
def h1_v {d : ℕ} (x : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) (l : ℕ) : Fin d → ℕ :=
  fun i => x i + if (σ.symm i).val < l then 1 else 0

def h1_box (d N : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun _ => Finset.range N

def h1_M {d : ℕ} (b : Fin (d + 1) → (Fin d → ℕ) → ℤ) (x : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := Matrix.of fun r k => b r (h1_v x σ k.val)

noncomputable def h1_T {d : ℕ} (N : ℕ) (b : Fin (d + 1) → (Fin d → ℕ) → ℤ) : ℤ :=
  ∑ x ∈ h1_box d N, ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * (h1_M b x σ).det

def h1_good {d : ℕ} (N : ℕ) (b : Fin (d + 1) → (Fin d → ℕ) → ℤ) : Prop :=
  (∀ x, b 0 x = 1) ∧ ∀ i : Fin d, ∀ x, (x i = 0 → b i.succ x = 0) ∧ (x i = N → b i.succ x = 1)

lemma h1_shift {d N : ℕ} (a : Fin d) (g : (Fin d → ℕ) → ℤ)
    (h0 : ∀ x, x a = 0 → g x = 0) (hN : ∀ x, x a = N → g x = 0) :
    ∑ x ∈ h1_box d N, g (fun i => x i + if i = a then 1 else 0) = ∑ x ∈ h1_box d N, g x := by
  refine Finset.sum_bij_ne_zero (fun x _ _ => fun i => x i + if i = a then 1 else 0) ?_ ?_ ?_ ?_
  · intro x hx hgx
    simp only [h1_box, Fintype.mem_piFinset, Finset.mem_range] at hx ⊢
    intro i
    by_cases hi : i = a
    · subst hi
      have h1 := hx i
      have h2 : x i + 1 ≠ N := fun h => hgx (hN _ (by simpa using h))
      simp only [if_true]
      omega
    · simpa [hi] using hx i
  · intro x _ _ y _ _ h
    funext i
    have := congrFun h i
    simpa using this
  · intro y hy hgy
    have hya : y a ≠ 0 := fun h => hgy (h0 _ h)
    have key : (fun i => (y i - if i = a then 1 else 0) + if i = a then 1 else 0) = y := by
      funext i
      by_cases hi : i = a
      · subst hi; simp only [if_true]; omega
      · simp [hi]
    refine ⟨fun i => y i - if i = a then 1 else 0, ?_, ?_, key⟩
    · simp only [h1_box, Fintype.mem_piFinset, Finset.mem_range] at hy ⊢
      intro i
      exact lt_of_le_of_lt (Nat.sub_le _ _) (hy i)
    · simp only [key]; exact hgy
  · intro x _ _; rfl

lemma h1_swap {e : ℕ} (k : Fin e) (t : Fin (e + 1)) (l : ℕ) (hl : l ≠ k.val + 1) :
    ((Equiv.swap k.castSucc k.succ t).val < l ↔ t.val < l) := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp only [Fin.val_succ, Fin.val_castSucc]; omega
  · subst h2; simp only [Fin.val_succ, Fin.val_castSucc]; omega
  · rfl

lemma h1_mid {e : ℕ} (W : (Fin (e + 1) → (Fin (e + 1) → ℕ)) → ℤ) (x : Fin (e + 1) → ℕ)
    (k : Fin e) :
    ∑ σ : Equiv.Perm (Fin (e + 1)), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
      W (fun l => h1_v x σ ((k.castSucc.succ).succAbove l).val) = 0 := by
  have h := Equiv.sum_comp (Equiv.mulRight (Equiv.swap k.castSucc k.succ))
    (fun σ : Equiv.Perm (Fin (e + 1)) => ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
      W (fun l => h1_v x σ ((k.castSucc.succ).succAbove l).val))
  have h2 : ∀ σ : Equiv.Perm (Fin (e + 1)),
      ((Equiv.Perm.sign ((Equiv.mulRight (Equiv.swap k.castSucc k.succ)) σ) : ℤˣ) : ℤ) *
      W (fun l => h1_v x ((Equiv.mulRight (Equiv.swap k.castSucc k.succ)) σ)
        ((k.castSucc.succ).succAbove l).val) =
      - (((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
      W (fun l => h1_v x σ ((k.castSucc.succ).succAbove l).val)) := by
    intro σ
    have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ).ne
    have h3 : (fun l => h1_v x ((Equiv.mulRight (Equiv.swap k.castSucc k.succ)) σ)
        ((k.castSucc.succ).succAbove l).val) =
        (fun l => h1_v x σ ((k.castSucc.succ).succAbove l).val) := by
      funext l i
      have hl : ((k.castSucc.succ).succAbove l).val ≠ k.val + 1 := by
        intro h
        exact Fin.succAbove_ne (k.castSucc.succ) l (Fin.ext (by simpa using h))
      have h4 : ((Equiv.mulRight (Equiv.swap k.castSucc k.succ)) σ).symm i =
          Equiv.swap k.castSucc k.succ (σ.symm i) := by
        simp [Equiv.symm_apply_eq, Equiv.Perm.mul_apply]
      simp only [h1_v]
      rw [h4]
      simp only [h1_swap k (σ.symm i) _ hl]
    rw [h3]
    simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
  rw [Finset.sum_congr rfl (fun σ _ => h2 σ), Finset.sum_neg_distrib] at h
  omega

lemma h1_rot {e : ℕ} (x : Fin (e + 1) → ℕ) (σ : Equiv.Perm (Fin (e + 1))) (l : Fin (e + 1)) :
    h1_v (fun i => x i + if i = σ 0 then 1 else 0) (σ * finRotate (e + 1)) l.val =
      h1_v x σ (l.val + 1) := by
  funext i
  obtain ⟨s, rfl⟩ : ∃ s, i = σ (finRotate (e + 1) s) :=
    ⟨(finRotate (e + 1)).symm (σ.symm i), by simp⟩
  have h1 : (σ * finRotate (e + 1)).symm (σ (finRotate (e + 1) s)) = s := by
    rw [Equiv.symm_apply_eq]; rfl
  have h2 : (finRotate (e + 1) s).val = if s = Fin.last e then 0 else s.val + 1 := coe_finRotate s
  simp only [h1_v, h1, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
  have hl := l.isLt
  have hs := s.isLt
  by_cases hs' : s = Fin.last e
  · have h3 : finRotate (e + 1) s = 0 := by apply Fin.ext; rw [h2]; simp [hs']
    have h4 : s.val = e := by rw [hs']; rfl
    rw [h3]
    have h5 : ¬ (s.val < l.val) := by omega
    simp [h5]
  · have h3 : (finRotate (e + 1) s) ≠ 0 := by
      intro h; rw [h] at h2; simp [hs'] at h2
    rw [if_neg h3, h2, if_neg hs']
    simp

lemma h1_rot0 {e : ℕ} (x : Fin (e + 1) → ℕ) (σ : Equiv.Perm (Fin (e + 1))) (l : Fin (e + 1)) :
    h1_v x (σ * finRotate (e + 1)) l.val (σ 0) = x (σ 0) := by
  have h1 : (σ * finRotate (e + 1)).symm (σ 0) = Fin.last e := by
    rw [Equiv.symm_apply_eq]
    simp [Equiv.Perm.mul_apply]
  have hl := l.isLt
  simp only [h1_v, h1, Fin.val_last]
  rw [if_neg (by omega), add_zero]

lemma h1_ends {e N : ℕ} (W : (Fin (e + 1) → (Fin (e + 1) → ℕ)) → ℤ)
    (h0 : ∀ q a, (∀ l, q l a = 0) → W q = 0) (hN : ∀ q a, (∀ l, q l a = N) → W q = 0) :
    ∑ x ∈ h1_box (e + 1) N, ∑ σ : Equiv.Perm (Fin (e + 1)), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
      W (fun l => h1_v x σ l.val) =
    (-1) ^ e * ∑ x ∈ h1_box (e + 1) N, ∑ σ : Equiv.Perm (Fin (e + 1)),
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * W (fun l => h1_v x σ (l.val + 1)) := by
  rw [Finset.sum_comm, Finset.sum_comm (s := h1_box (e + 1) N), Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.mulRight (finRotate (e + 1)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hs : ((Equiv.Perm.sign ((Equiv.mulRight (finRotate (e + 1))) σ) : ℤˣ) : ℤ) =
      (-1) ^ e * ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
    simp [Equiv.Perm.sign_mul, sign_finRotate, mul_comm]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hs, mul_assoc]
  congr 2
  have := h1_shift (N := N) (σ 0) (fun x => W (fun l => h1_v x (σ * finRotate (e + 1)) l.val))
    (fun x hx => h0 _ (σ 0) fun l => by rw [h1_rot0, hx])
    (fun x hx => hN _ (σ 0) fun l => by rw [h1_rot0, hx])
  simp only [h1_rot] at this
  exact this.symm

lemma h1_cyc {e N : ℕ} (W : (Fin (e + 1) → (Fin (e + 1) → ℕ)) → ℤ)
    (h0 : ∀ q a, (∀ l, q l a = 0) → W q = 0) (hN : ∀ q a, (∀ l, q l a = N) → W q = 0) :
    ∑ k : Fin (e + 2), (-1 : ℤ) ^ (k.val) * ∑ x ∈ h1_box (e + 1) N,
      ∑ σ : Equiv.Perm (Fin (e + 1)), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
      W (fun l => h1_v x σ (k.succAbove l).val) = 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hm : ∑ k : Fin e, (-1 : ℤ) ^ ((k.castSucc.succ).val) * ∑ x ∈ h1_box (e + 1) N,
      ∑ σ : Equiv.Perm (Fin (e + 1)), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
      W (fun l => h1_v x σ ((k.castSucc.succ).succAbove l).val) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_eq_zero (fun x _ => h1_mid W x k), mul_zero]
  rw [hm]
  have hlast : (Fin.last e).succ = Fin.last (e + 1) := rfl
  rw [hlast]
  simp only [Fin.succAbove_last, Fin.val_castSucc, Fin.val_last, Fin.succAbove_zero, Fin.val_succ,
    Fin.val_zero, pow_zero, one_mul, zero_add]
  rw [h1_ends W h0 hN, ← mul_assoc, ← pow_add]
  have : (-1 : ℤ) ^ (e + 1 + e) = -1 := by
    rw [show e + 1 + e = 2 * e + 1 by ring]; simp [pow_succ, pow_mul]
  rw [this]; ring

lemma h1_det {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (i i0 : Fin (d + 1))
    (hi : i0 ≠ i) (h1 : ∀ k, A i0 k = 1) :
    A.det = - ((-1) ^ i.val * ∑ k : Fin (d + 1), (-1) ^ k.val *
      ((∑ l, A i (k.succAbove l)) * (A.submatrix i.succAbove k.succAbove).det)) := by
  have e1 := Matrix.det_succ_row A i
  have e2 := Matrix.det_succ_row (A.updateRow i (A i0)) i
  have e3 : (A.updateRow i (A i0)).det = 0 := by
    apply Matrix.det_zero_of_row_eq hi
    rw [Matrix.updateRow_self, Matrix.updateRow_ne hi]
  rw [e3] at e2
  simp only [Matrix.submatrix_updateRow_succAbove, Matrix.updateRow_self, h1] at e2
  have e4 : A.det + (-1) ^ i.val * ∑ k : Fin (d + 1), (-1) ^ k.val *
      ((∑ l, A i (k.succAbove l)) * (A.submatrix i.succAbove k.succAbove).det) =
      (∑ k, A i k) * ∑ k : Fin (d + 1), (-1) ^ (i.val + k.val) * 1 *
        (A.submatrix i.succAbove k.succAbove).det := by
    rw [e1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_succAbove (fun k => A i k) k, pow_add]
    ring
  rw [← e2, mul_zero] at e4
  linarith

lemma h1_T_zero {d N : ℕ} (b : Fin (d + 1) → (Fin d → ℕ) → ℤ) (j : Fin d)
    (hb0 : ∀ x, b 0 x = 1)
    (hb : ∀ i : Fin d, i ≠ j → ∀ x, (x i = 0 → b i.succ x = 0) ∧ (x i = N → b i.succ x = 1))
    (hj : ∀ x, (x j = 0 → b j.succ x = 0) ∧ (x j = N → b j.succ x = 0)) :
    h1_T N b = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := j.isLt; omega⟩
  obtain ⟨W, hW⟩ : ∃ W : (Fin (e + 1) → (Fin (e + 1) → ℕ)) → ℤ, W = fun q =>
    (∑ l, b j.succ (q l)) * (Matrix.of fun r l => b (j.succ.succAbove r) (q l) :
      Matrix (Fin (e + 1)) (Fin (e + 1)) ℤ).det := ⟨_, rfl⟩
  obtain ⟨r0, hr0⟩ := Fin.exists_succAbove_eq (x := (0 : Fin (e + 2))) (y := j.succ)
    (Fin.succ_ne_zero j).symm
  have W0 : ∀ q a, (∀ l, q l a = 0) → W q = 0 := by
    intro q a hq
    rw [hW]
    by_cases haj : a = j
    · subst haj
      simp only [fun l => (hj (q l)).1 (hq l), Finset.sum_const_zero, zero_mul]
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (x := a.succ) (y := j.succ)
        (fun h => haj (Fin.succ_injective _ h))
      have : (Matrix.of fun r l => b (j.succ.succAbove r) (q l) :
        Matrix (Fin (e + 1)) (Fin (e + 1)) ℤ).det = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero r
        intro l
        simp only [Matrix.of_apply, hr]
        exact (hb a haj (q l)).1 (hq l)
      simp only [this, mul_zero]
  have WN : ∀ q a, (∀ l, q l a = N) → W q = 0 := by
    intro q a hq
    rw [hW]
    by_cases haj : a = j
    · subst haj
      simp only [fun l => (hj (q l)).2 (hq l), Finset.sum_const_zero, zero_mul]
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (x := a.succ) (y := j.succ)
        (fun h => haj (Fin.succ_injective _ h))
      have : (Matrix.of fun r l => b (j.succ.succAbove r) (q l) :
        Matrix (Fin (e + 1)) (Fin (e + 1)) ℤ).det = 0 := by
        apply Matrix.det_zero_of_row_eq (i := r) (j := r0)
        · intro h
          rw [h, hr0] at hr
          exact Fin.succ_ne_zero a hr.symm
        · funext l
          simp only [Matrix.of_apply, hr, hr0, hb0]
          exact (hb a haj (q l)).2 (hq l)
      simp only [this, mul_zero]
  have hdet : ∀ x σ, (h1_M b x σ).det = - ((-1) ^ j.succ.val * ∑ k : Fin (e + 2),
      (-1) ^ k.val * W (fun l => h1_v x σ (k.succAbove l).val)) := by
    intro x σ
    rw [h1_det (h1_M b x σ) j.succ 0 (Fin.succ_ne_zero j).symm (fun k => hb0 _), hW]
    rfl
  have hc := h1_cyc (N := N) W W0 WN
  have : h1_T N b = - ((-1) ^ j.succ.val * ∑ k : Fin (e + 2), (-1 : ℤ) ^ (k.val) *
      ∑ x ∈ h1_box (e + 1) N, ∑ σ : Equiv.Perm (Fin (e + 1)), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
      W (fun l => h1_v x σ (k.succAbove l).val)) := by
    unfold h1_T
    simp only [hdet, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm' (t' := h1_box (e + 1) N) (s' := fun _ => (univ : Finset (Fin (e + 2))))
      (by simp)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [this, hc]; simp

lemma h1_T_one {d N : ℕ} (b b' : Fin (d + 1) → (Fin d → ℕ) → ℤ) (j : Fin d)
    (hb : h1_good N b) (hb' : h1_good N b') (h : ∀ r, r ≠ j.succ → b r = b' r) :
    h1_T N b = h1_T N b' := by
  obtain ⟨c, hc⟩ : ∃ c : Fin (d + 1) → (Fin d → ℕ) → ℤ,
    c = Function.update b j.succ (fun x => b j.succ x - b' j.succ x) := ⟨_, rfl⟩
  have c1 : c j.succ = fun x => b j.succ x - b' j.succ x := by rw [hc]; simp
  have c2 : ∀ r, r ≠ j.succ → c r = b r := fun r hr => by rw [hc]; simp [hr]
  have hz : h1_T N c = 0 := by
    apply h1_T_zero c j
    · intro x; rw [c2 0 (Fin.succ_ne_zero j).symm]; exact hb.1 x
    · intro i hi x
      rw [c2 i.succ (fun h => hi (Fin.succ_injective _ h))]; exact hb.2 i x
    · intro x
      rw [c1]
      exact ⟨fun hx => by simp only [(hb.2 j x).1 hx, (hb'.2 j x).1 hx, sub_self],
        fun hx => by simp only [(hb.2 j x).2 hx, (hb'.2 j x).2 hx, sub_self]⟩
  have hadd : ∀ x σ, (h1_M b x σ).det = (h1_M b' x σ).det + (h1_M c x σ).det := by
    intro x σ
    have g1 : h1_M b x σ = (h1_M b x σ).updateRow j.succ
        ((fun k => b' j.succ (h1_v x σ k.val)) + (fun k => c j.succ (h1_v x σ k.val))) := by
      ext r k
      by_cases hr : r = j.succ
      · subst hr; simp [Matrix.updateRow_self, c1, h1_M]
      · rw [Matrix.updateRow_ne hr]
    have g2 : h1_M b' x σ = (h1_M b x σ).updateRow j.succ
        (fun k => b' j.succ (h1_v x σ k.val)) := by
      ext r k
      by_cases hr : r = j.succ
      · subst hr; simp [Matrix.updateRow_self, h1_M]
      · rw [Matrix.updateRow_ne hr]; simp [h1_M, h r hr]
    have g3 : h1_M c x σ = (h1_M b x σ).updateRow j.succ
        (fun k => c j.succ (h1_v x σ k.val)) := by
      ext r k
      by_cases hr : r = j.succ
      · subst hr; simp [Matrix.updateRow_self, h1_M]
      · rw [Matrix.updateRow_ne hr]; simp [h1_M, c2 r hr]
    rw [g2, g3, ← Matrix.det_updateRow_add, ← g1]
  have : h1_T N b = h1_T N b' + h1_T N c := by
    unfold h1_T
    simp only [hadd, mul_add, Finset.sum_add_distrib]
  rw [this, hz, add_zero]

lemma h1_T_eq {d N : ℕ} (b b' : Fin (d + 1) → (Fin d → ℕ) → ℤ)
    (hb : h1_good N b) (hb' : h1_good N b') : h1_T N b = h1_T N b' := by
  obtain ⟨mix, hmix⟩ : ∃ mix : Finset (Fin d) → Fin (d + 1) → (Fin d → ℕ) → ℤ,
    mix = fun S r => if ∃ i ∈ S, r = i.succ then b r else b' r := ⟨_, rfl⟩
  have hs : ∀ S (i : Fin d), mix S i.succ = if i ∈ S then b i.succ else b' i.succ := by
    intro S i
    rw [hmix]
    by_cases hi : i ∈ S
    · have : ∃ i' ∈ S, i.succ = i'.succ := ⟨i, hi, rfl⟩
      simp only [if_pos this, if_pos hi]
    · have : ¬ ∃ i' ∈ S, i.succ = i'.succ := by
        rintro ⟨i', h1, h2⟩
        exact hi (Fin.succ_injective _ h2 ▸ h1)
      simp only [if_neg this, if_neg hi]
  have hz : ∀ S, mix S 0 = b' 0 := by
    intro S
    rw [hmix]
    have : ¬ ∃ i' ∈ S, (0 : Fin (d + 1)) = i'.succ := by
      rintro ⟨i', h1, h2⟩
      exact Fin.succ_ne_zero _ h2.symm
    simp only [if_neg this]
  have hg : ∀ S, h1_good N (mix S) := by
    intro S
    refine ⟨fun x => by rw [hz]; exact hb'.1 x, fun i x => ?_⟩
    rw [hs]
    split_ifs
    · exact hb.2 i x
    · exact hb'.2 i x
  have main : ∀ S, h1_T N (mix S) = h1_T N b' := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; rw [hmix]; funext r; simp
    | insert j S hj ih =>
      rw [← ih]
      apply h1_T_one _ _ j (hg _) (hg _)
      intro r hr
      induction r using Fin.cases with
      | zero => rw [hz, hz]
      | succ i =>
        have hij : i ≠ j := fun h => hr (h ▸ rfl)
        rw [hs, hs]
        simp [Finset.mem_insert, hij]
  rw [← main univ]
  congr 1
  funext r
  induction r using Fin.cases with
  | zero => rw [hz]; funext x; rw [hb.1, hb'.1]
  | succ i => rw [hs]; simp

lemma h1_base_det {d N : ℕ} (hN : 0 < N) (σ : Equiv.Perm (Fin d))
    (b : Fin (d + 1) → (Fin d → ℕ) → ℤ) (hb0 : ∀ x, b 0 x = 1)
    (hb : ∀ i : Fin d, ∀ x, b i.succ x = if x i = N then 1 else 0) :
    (h1_M b (fun _ => N - 1) σ).det = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
  obtain ⟨t, ht⟩ : ∃ t : Equiv.Perm (Fin (d + 1)), t = Equiv.Perm.decomposeFin.symm (0, σ) :=
    ⟨_, rfl⟩
  have t0 : t 0 = 0 := by rw [ht]; simp
  have ts : ∀ i : Fin d, t i.succ = (σ i).succ := by intro i; rw [ht]; simp
  have tsgn : Equiv.Perm.sign t = Equiv.Perm.sign σ := by rw [ht]; simp
  have hU : ((h1_M b (fun _ => N - 1) σ).submatrix t id).det = 1 := by
    have e : (h1_M b (fun _ => N - 1) σ).submatrix t id =
        Matrix.of fun r k : Fin (d + 1) => if r ≤ k then (1 : ℤ) else 0 := by
      ext r k
      induction r using Fin.cases with
      | zero => simp [t0, h1_M, hb0]
      | succ i =>
        simp only [Matrix.submatrix_apply, id, ts, h1_M, Matrix.of_apply, hb, h1_v,
          Equiv.symm_apply_apply, Fin.le_def, Fin.val_succ]
        by_cases hik : i.val < k.val
        · rw [if_pos hik, if_pos (by omega), if_pos (by omega)]
        · rw [if_neg hik, if_neg (by omega), if_neg (by omega)]
    rw [e, Matrix.det_of_isUpperTriangular]
    · simp
    · intro r k hrk
      have : ¬ r ≤ k := not_le.2 hrk
      simp [this]
  rw [Matrix.det_permute, tsgn] at hU
  simp only [Int.cast_id] at hU
  have h2 : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self]; rfl
  calc _ = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ((Equiv.Perm.sign σ : ℤˣ) : ℤ)) *
      (h1_M b (fun _ => N - 1) σ).det := by rw [h2, one_mul]
    _ = _ := by rw [mul_assoc, hU, mul_one]

lemma h1_base {d N : ℕ} (hN : 0 < N)
    (b : Fin (d + 1) → (Fin d → ℕ) → ℤ) (hb0 : ∀ x, b 0 x = 1)
    (hb : ∀ i : Fin d, ∀ x, b i.succ x = if x i = N then 1 else 0) :
    h1_T N b ≠ 0 := by
  have h : h1_T N b = ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
      (h1_M b (fun _ => N - 1) σ).det := by
    unfold h1_T
    apply Finset.sum_eq_single (fun _ : Fin d => N - 1)
    · intro x hx hne
      simp only [h1_box, Fintype.mem_piFinset, Finset.mem_range] at hx
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ N - 1 := by
        by_contra hcon
        push Not at hcon
        exact hne (funext hcon)
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [Matrix.det_eq_zero_of_row_eq_zero i.succ, mul_zero]
      intro k
      have h1 := hx i
      have h2 : h1_v x σ k.val i ≠ N := by
        simp only [h1_v]
        split_ifs <;> omega
      simp only [h1_M, Matrix.of_apply, hb, if_neg h2]
    · intro h
      exfalso; apply h
      simp only [h1_box, Fintype.mem_piFinset, Finset.mem_range]
      intro _; omega
  rw [h]
  have h2 : ∀ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
      (h1_M b (fun _ => N - 1) σ).det = 1 := by
    intro σ
    rw [h1_base_det hN σ b hb0 hb, ← Units.val_mul, Int.units_mul_self]; rfl
  simp only [h2, Finset.sum_const, Finset.card_univ]
  simp [Fintype.card_ne_zero]

lemma h1_kuhn {d N : ℕ} (hN : 0 < N) (P : Fin d → (Fin d → ℕ) → Prop)
    (hP0 : ∀ i x, x i = 0 → ¬ P i x) (hPN : ∀ i x, x i = N → P i x) :
    ∃ x : Fin d → ℕ, (∀ i, x i < N) ∧ ∀ i, ∃ y z : Fin d → ℕ,
      (∀ k, x k ≤ y k ∧ y k ≤ x k + 1) ∧ (∀ k, x k ≤ z k ∧ z k ≤ x k + 1) ∧ ¬ P i y ∧ P i z := by
  obtain ⟨b, hb⟩ : ∃ b : Fin (d + 1) → (Fin d → ℕ) → ℤ, b = fun r x =>
    Fin.cases 1 (fun i => if P i x then 1 else 0) r := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : Fin (d + 1) → (Fin d → ℕ) → ℤ, b' = fun r x =>
    Fin.cases 1 (fun i => if x i = N then 1 else 0) r := ⟨_, rfl⟩
  have b0 : ∀ x, b 0 x = 1 := fun x => by rw [hb]; rfl
  have bs : ∀ (i : Fin d) x, b i.succ x = if P i x then 1 else 0 := fun i x => by rw [hb]; rfl
  have b0' : ∀ x, b' 0 x = 1 := fun x => by rw [hb']; rfl
  have bs' : ∀ (i : Fin d) x, b' i.succ x = if x i = N then 1 else 0 :=
    fun i x => by rw [hb']; rfl
  have hT : h1_T N b ≠ 0 := by
    rw [h1_T_eq b b' ⟨b0, fun i x => ⟨fun h => by rw [bs, if_neg (hP0 i x h)],
      fun h => by rw [bs, if_pos (hPN i x h)]⟩⟩ ⟨b0', fun i x => ⟨fun h => by
        rw [bs', if_neg (by omega)], fun h => by rw [bs', if_pos h]⟩⟩]
    exact h1_base hN b' b0' bs'
  obtain ⟨x, hx, hx2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx2
  have hdet : (h1_M b x σ).det ≠ 0 := fun h => hσ (by rw [h, mul_zero])
  simp only [h1_box, Fintype.mem_piFinset, Finset.mem_range] at hx
  have hcell : ∀ l k, x k ≤ h1_v x σ l k ∧ h1_v x σ l k ≤ x k + 1 := by
    intro l k
    simp only [h1_v]
    split_ifs <;> omega
  refine ⟨x, hx, fun i => ?_⟩
  have g1 : ∃ k : Fin (d + 1), ¬ P i (h1_v x σ k.val) := by
    by_contra hcon
    push Not at hcon
    apply hdet
    apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i)
    funext k
    simp only [h1_M, Matrix.of_apply, b0, bs, if_pos (hcon k)]
  have g2 : ∃ k : Fin (d + 1), P i (h1_v x σ k.val) := by
    by_contra hcon
    push Not at hcon
    apply hdet
    apply Matrix.det_eq_zero_of_row_eq_zero i.succ
    intro k
    simp only [h1_M, Matrix.of_apply, bs, if_neg (hcon k)]
  obtain ⟨k1, hk1⟩ := g1
  obtain ⟨k2, hk2⟩ := g2
  exact ⟨_, _, hcell _, hcell _, hk1, hk2⟩

theorem brouwer_cube {ι : Type} [Fintype ι] (M : ℝ) (hM : 0 ≤ M) (F : (ι → ℝ) → (ι → ℝ))
    (hF : Continuous F) (hmap : ∀ x, (∀ i, 0 ≤ x i ∧ x i ≤ M) → ∀ i, 0 ≤ F x i ∧ F x i ≤ M) :
    ∃ x, (∀ i, 0 ≤ x i ∧ x i ≤ M) ∧ F x = x := by
  have step : ∀ m : ℕ, ∃ q : ι → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ M) ∧ ∀ i, ∃ y z : ι → ℝ,
      dist y q ≤ M / ((m : ℝ) + 1) ∧ dist z q ≤ M / ((m : ℝ) + 1) ∧
      y i ≤ F y i ∧ F z i ≤ z i := by
    intro m
    have hN : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    obtain ⟨pt, hpt⟩ : ∃ pt : (Fin (Fintype.card ι) → ℕ) → ι → ℝ,
      pt = fun a i => M * (a (Fintype.equivFin ι i) : ℝ) / ((m : ℝ) + 1) := ⟨_, rfl⟩
    have hpt' : ∀ a i, pt a i = M * (a (Fintype.equivFin ι i) : ℝ) / ((m : ℝ) + 1) :=
      fun a i => by rw [hpt]
    have hcube : ∀ a, (∀ k, a k ≤ m + 1) → ∀ i, 0 ≤ pt a i ∧ pt a i ≤ M := by
      intro a ha i
      have h1 : ((a (Fintype.equivFin ι i) : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast ha _
      rw [hpt']
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hN]
      exact mul_le_mul_of_nonneg_left h1 hM
    obtain ⟨x, hx, hx2⟩ := h1_kuhn (N := m + 1) (Nat.succ_pos m)
      (fun k a => a k = m + 1 ∨ (a k ≠ 0 ∧
        F (pt a) ((Fintype.equivFin ι).symm k) < pt a ((Fintype.equivFin ι).symm k)))
      (fun k a h => by
        rintro (h1 | h1)
        · omega
        · exact h1.1 h)
      (fun k a h => Or.inl h)
    have hdist : ∀ y : Fin (Fintype.card ι) → ℕ, (∀ k, x k ≤ y k ∧ y k ≤ x k + 1) →
        dist (pt y) (pt x) ≤ M / ((m : ℝ) + 1) := by
      intro y hy
      rw [dist_pi_le_iff (by positivity)]
      intro i
      have h1 : ((x (Fintype.equivFin ι i) : ℕ) : ℝ) ≤ y (Fintype.equivFin ι i) := by
        exact_mod_cast (hy _).1
      have h2 : ((y (Fintype.equivFin ι i) : ℕ) : ℝ) ≤ x (Fintype.equivFin ι i) + 1 := by
        exact_mod_cast (hy _).2
      rw [hpt', hpt', Real.dist_eq, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_nonneg hM,
        abs_of_pos hN]
      apply div_le_div_of_nonneg_right _ hN.le
      have h3 : |((y (Fintype.equivFin ι i) : ℕ) : ℝ) - x (Fintype.equivFin ι i)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_of_le_one_right hM h3
    refine ⟨pt x, hcube x (fun k => (hx k).le), fun i => ?_⟩
    obtain ⟨y, z, hy, hz, h1, h2⟩ := hx2 (Fintype.equivFin ι i)
    simp only [Equiv.symm_apply_apply] at h1 h2
    have hy' := hcube y (fun k => by have := (hy k).2; have := hx k; omega)
    have hz' := hcube z (fun k => by have := (hz k).2; have := hx k; omega)
    refine ⟨pt y, pt z, hdist y hy, hdist z hz, ?_, ?_⟩
    · push Not at h1
      by_cases h0 : y (Fintype.equivFin ι i) = 0
      · have : pt y i = 0 := by rw [hpt', h0]; simp
        rw [this]; exact (hmap _ hy' i).1
      · exact h1.2 h0
    · rcases h2 with h2 | h2
      · have : pt z i = M := by
          rw [hpt', h2]; push_cast; field_simp
        rw [this]; exact (hmap _ hz' i).2
      · exact h2.2.le
  choose q hq hq2 using step
  have hcomp : IsCompact (Set.Icc (0 : ι → ℝ) (fun _ => M)) := isCompact_Icc
  obtain ⟨x, hx, ψ, hψ, hlim⟩ := hcomp.tendsto_subseq (x := q)
    (fun m => ⟨fun i => (hq m i).1, fun i => (hq m i).2⟩)
  refine ⟨x, fun i => ⟨hx.1 i, hx.2 i⟩, ?_⟩
  have hsmall : Filter.Tendsto (fun m : ℕ => M / (((ψ m : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => M / ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul M
      simpa [div_eq_mul_inv] using this
    exact h1.comp hψ.tendsto_atTop
  have hconv : ∀ u : ℕ → ι → ℝ, (∀ m, dist (u m) (q (ψ m)) ≤ M / (((ψ m : ℕ) : ℝ) + 1)) →
      Filter.Tendsto u Filter.atTop (nhds x) := by
    intro u hu
    have h1 : Filter.Tendsto (fun m => dist (q (ψ m)) (u m)) Filter.atTop (nhds 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun m => by rw [dist_comm]; exact hu m) hsmall
    exact (tendsto_iff_of_dist h1).1 hlim
  funext i
  choose y z hy hz h1 h2 using fun m => hq2 (ψ m) i
  have ty := hconv y hy
  have tz := hconv z hz
  have cont : ∀ u : ℕ → ι → ℝ, Filter.Tendsto u Filter.atTop (nhds x) →
      Filter.Tendsto (fun m => F (u m) i) Filter.atTop (nhds (F x i)) := fun u hu =>
    ((continuous_apply i).comp hF).continuousAt.tendsto.comp hu
  have cont' : ∀ u : ℕ → ι → ℝ, Filter.Tendsto u Filter.atTop (nhds x) →
      Filter.Tendsto (fun m => u m i) Filter.atTop (nhds (x i)) := fun u hu =>
    (continuous_apply i).continuousAt.tendsto.comp hu
  apply le_antisymm
  · exact le_of_tendsto_of_tendsto' (cont z tz) (cont' z tz) h2
  · exact le_of_tendsto_of_tendsto' (cont' y ty) (cont y ty) h1

lemma h1_avg {B : Type} [Fintype B] [Nonempty B] (h : B → ℝ) (c L : ℝ)
    (hh : ∀ b, |h b - c| ≤ L) : |(∑ b, h b) / (Fintype.card B : ℝ) - c| ≤ L := by
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have h1 : (∑ b, h b) / (Fintype.card B : ℝ) - c =
      (∑ b, (h b - c)) / (Fintype.card B : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [h1, abs_div, abs_of_pos hB, div_le_iff₀ hB]
  calc |∑ b, (h b - c)| ≤ ∑ b, |h b - c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : B, L := Finset.sum_le_sum fun b _ => hh b
    _ = L * Fintype.card B := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

lemma h1_sq {B : Type} [Fintype B] [Nonempty B] (h : B → ℝ) (μ : ℝ) :
    ∑ b, (h b - μ) ^ 2 = ∑ b, (h b - (∑ b, h b) / (Fintype.card B : ℝ)) ^ 2 +
      (Fintype.card B : ℝ) * ((∑ b, h b) / (Fintype.card B : ℝ) - μ) ^ 2 := by
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  obtain ⟨m, hm⟩ : ∃ m, m = (∑ b, h b) / (Fintype.card B : ℝ) := ⟨_, rfl⟩
  have hs : ∑ b, h b = m * Fintype.card B := by rw [hm]; field_simp
  rw [← hm]
  have h1 : ∀ b, (h b - μ) ^ 2 = (h b - m) ^ 2 + (2 * (m - μ) * (h b - m) + (m - μ) ^ 2) := by
    intro b; ring
  simp only [h1, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hs]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma h1_var {A : Type} [Fintype A] [Nonempty A] (L : ℝ) (n : ℕ) (f : (Fin n → A) → ℝ)
    (hf : ∀ τ i a, |f (Function.update τ i a) - f τ| ≤ L) :
    ∑ τ, (f τ - (∑ τ, f τ) / (Fintype.card (Fin n → A) : ℝ)) ^ 2 ≤
      (Fintype.card (Fin n → A) : ℝ) * (n * L ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcons : ∀ F : (Fin (n + 1) → A) → ℝ, ∑ τ, F τ =
        ∑ a : A, ∑ τ : Fin n → A, F (Fin.cons a τ) := by
      intro F
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => A)) _ _ (fun _ => rfl)).symm
    have hk : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    have hZ : (0 : ℝ) < Fintype.card (Fin n → A) := by exact_mod_cast Fintype.card_pos
    have hcard : (Fintype.card (Fin (n + 1) → A) : ℝ) =
        Fintype.card A * Fintype.card (Fin n → A) := by
      simp [Fintype.card_pi, pow_succ, mul_comm]
    obtain ⟨g, hg⟩ : ∃ g : A → ℝ, g = fun a => (∑ τ : Fin n → A, f (Fin.cons a τ)) /
      (Fintype.card (Fin n → A) : ℝ) := ⟨_, rfl⟩
    have hmean : (∑ τ, f τ) / (Fintype.card (Fin (n + 1) → A) : ℝ) =
        (∑ a, g a) / (Fintype.card A : ℝ) := by
      rw [hcons, hcard, hg, ← Finset.sum_div, div_div, mul_comm]
    rw [hmean, hcons]
    have hgg : ∀ a a', |g a' - g a| ≤ L := by
      intro a a'
      have := h1_avg (fun τ : Fin n → A => f (Fin.cons a' τ) - f (Fin.cons a τ)) 0 L (by
        intro τ
        have h := hf (Fin.cons a τ) 0 a'
        rw [Fin.update_cons_zero] at h
        simpa using h)
      rw [Finset.sum_sub_distrib, sub_div, sub_zero] at this
      rw [hg]; exact this
    have hgm : ∀ a, (g a - (∑ a, g a) / (Fintype.card A : ℝ)) ^ 2 ≤ L ^ 2 := by
      intro a
      have h := h1_avg g (g a) L (fun a' => hgg a a')
      rw [abs_sub_comm] at h
      exact sq_le_sq' (by linarith [(abs_le.1 h).1]) (abs_le.1 h).2
    have hrow : ∀ a : A, ∑ τ : Fin n → A,
        (f (Fin.cons a τ) - (∑ a, g a) / (Fintype.card A : ℝ)) ^ 2 ≤
        (Fintype.card (Fin n → A) : ℝ) * ((n + 1) * L ^ 2) := by
      intro a
      rw [h1_sq (fun τ : Fin n → A => f (Fin.cons a τ))]
      have h1 := ih (fun τ => f (Fin.cons a τ)) (by
        intro τ i b
        have h := hf (Fin.cons a τ) i.succ b
        rw [← Fin.cons_update] at h
        exact h)
      have h2 := hgm a
      rw [hg] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hZ.le
      rw [hg]
      have h4 := add_le_add h1 h3
      refine h4.trans (le_of_eq ?_)
      ring
    calc _ ≤ ∑ _a : A, (Fintype.card (Fin n → A) : ℝ) * ((n + 1) * L ^ 2) :=
          Finset.sum_le_sum fun a _ => hrow a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; push_cast; ring

lemma h1_color {n Δ : ℕ} (H : SimpleGraph (Fin n)) (hH : Sprs H Δ) :
    ∃ c : Fin n → ℕ, (∀ v, c v < Δ + 1) ∧ ∀ u v, H.Adj u v → c u ≠ c v := by
  have main : ∀ S : Finset (Fin n), ∃ c : Fin n → ℕ, (∀ v, c v < Δ + 1) ∧
      ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → c u ≠ c v := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun _ => Nat.succ_pos _, by simp⟩
    | insert w S hw ih =>
      obtain ⟨c, h1, h2⟩ := ih
      obtain ⟨x, hx, hx2⟩ : ∃ x ∈ Finset.range (Δ + 1),
          x ∉ (univ.filter fun u => H.Adj w u).image c := by
        apply Finset.exists_mem_notMem_of_card_lt_card
        rw [Finset.card_range]
        exact Nat.lt_succ_of_le (Finset.card_image_le.trans (hH w))
      have hx3 : ∀ u, H.Adj w u → c u ≠ x := fun u hu h =>
        hx2 (Finset.mem_image.2 ⟨u, by simpa using hu, h⟩)
      refine ⟨Function.update c w x, ?_, ?_⟩
      · intro v
        by_cases hv : v = w
        · subst hv; simpa using hx
        · simpa [hv] using h1 v
      · intro u hu v hv huv
        by_cases huw : u = w
        · subst huw
          have : v ≠ u := huv.ne'
          simp only [Function.update_self, Function.update_of_ne this]
          exact (hx3 v huv).symm
        · by_cases hvw : v = w
          · subst hvw
            simp only [Function.update_self, Function.update_of_ne huw]
            exact hx3 u huv.symm
          · simp only [Function.update_of_ne huw, Function.update_of_ne hvw]
            exact h2 u (Finset.mem_of_mem_insert_of_ne hu huw) v
              (Finset.mem_of_mem_insert_of_ne hv hvw) huv
  obtain ⟨c, h1, h2⟩ := main univ
  exact ⟨c, h1, fun u v => h2 u (mem_univ _) v (mem_univ _)⟩

lemma h1_low {V : Type} (S : Finset V) (τ : V → ℕ) (j : ℕ) :
    min (j + 1) S.card ≤ (S.filter fun a => (S.filter fun b => τ b < τ a).card ≤ j).card := by
  by_cases hB : (S.filter fun a => ¬ (S.filter fun b => τ b < τ a).card ≤ j).Nonempty
  · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ τ hB
    obtain ⟨haS, ha2⟩ := Finset.mem_filter.1 ha
    refine (min_le_left _ _).trans (le_trans (Nat.succ_le_of_lt (not_le.1 ha2)) ?_)
    apply Finset.card_le_card
    intro b hb
    obtain ⟨hbS, hba⟩ := Finset.mem_filter.1 hb
    refine Finset.mem_filter.2 ⟨hbS, ?_⟩
    by_contra hcon
    have := hmin b (Finset.mem_filter.2 ⟨hbS, hcon⟩)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    refine (min_le_right _ _).trans (le_of_eq ?_)
    congr 1
    symm
    rw [Finset.filter_eq_self]
    intro a ha
    by_contra hcon
    have : a ∈ (∅ : Finset V) := hB ▸ Finset.mem_filter.2 ⟨ha, hcon⟩
    simp at this

lemma h1_sym {n T : ℕ} (S : Finset (Fin n)) (v : Fin n) (hv : v ∈ S) (j Δ : ℕ)
    (hS : S.card ≤ Δ + 1) (hj : j ≤ Δ) :
    (Fintype.card (Fin n → Fin T) : ℝ) * (((j : ℝ) + 1) / (Δ + 1)) ≤
      ∑ τ : Fin n → Fin T, if (S.filter fun b => (τ b).val < (τ v).val).card ≤ j then
        (1 : ℝ) else 0 := by
  obtain ⟨P, hP⟩ : ∃ P : Fin n → ℝ, P = fun a => ∑ τ : Fin n → Fin T,
    if (S.filter fun b => (τ b).val < (τ a).val).card ≤ j then (1 : ℝ) else 0 := ⟨_, rfl⟩
  have hsymm : ∀ a ∈ S, P a = P v := by
    intro a ha
    rw [hP]
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.swap a v) (Equiv.refl (Fin T))) _ _ ?_
    intro τ
    have hc : (S.filter fun b => (τ b).val < (τ a).val).card =
        (S.filter fun b => ((Equiv.arrowCongr (Equiv.swap a v) (Equiv.refl (Fin T))) τ b).val <
          ((Equiv.arrowCongr (Equiv.swap a v) (Equiv.refl (Fin T))) τ v).val).card := by
      have hmem : ∀ b ∈ S, Equiv.swap a v b ∈ S := by
        intro b hb
        rw [Equiv.swap_apply_def]
        split_ifs
        · exact hv
        · exact ha
        · exact hb
      apply Finset.card_bij (fun b _ => Equiv.swap a v b)
      · intro b hb
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
        refine Finset.mem_filter.2 ⟨hmem b h1, ?_⟩
        simpa [Equiv.arrowCongr] using h2
      · intro b _ b' _ h
        exact (Equiv.swap a v).injective h
      · intro b hb
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
        refine ⟨Equiv.swap a v b, Finset.mem_filter.2 ⟨hmem b h1, ?_⟩, by simp⟩
        simpa [Equiv.arrowCongr] using h2
    rw [hc]
  have hsum : (Fintype.card (Fin n → Fin T) : ℝ) * (min (j + 1) S.card : ℕ) ≤ ∑ a ∈ S, P a := by
    rw [hP, Finset.sum_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast h1_low S (fun a => (τ a).val) j
  rw [Finset.sum_congr rfl hsymm, Finset.sum_const, nsmul_eq_mul] at hsum
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨v, hv⟩
  have hPv : (∑ τ : Fin n → Fin T, if (S.filter fun b => (τ b).val < (τ v).val).card ≤ j then
        (1 : ℝ) else 0) = P v := by rw [hP]
  rw [hPv]
  have hZ : (0 : ℝ) ≤ Fintype.card (Fin n → Fin T) := by positivity
  have hmin : (S.card : ℝ) * (((j : ℝ) + 1) / (Δ + 1)) ≤ ((min (j + 1) S.card : ℕ) : ℝ) := by
    have h1 : (S.card : ℝ) ≤ Δ + 1 := by exact_mod_cast hS
    have h2 : (j : ℝ) + 1 ≤ Δ + 1 := by exact_mod_cast Nat.succ_le_succ hj
    have h3 : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
    rw [← mul_div_assoc, div_le_iff₀ h3]
    rcases min_choice (j + 1) S.card with h | h
    · rw [h]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
    · rw [h]
      exact mul_le_mul_of_nonneg_left h2 hSpos.le
  have h5 := mul_le_mul_of_nonneg_left hmin hZ
  have h6 : (S.card : ℝ) * ((Fintype.card (Fin n → Fin T) : ℝ) * (((j : ℝ) + 1) / (Δ + 1))) ≤
      S.card * P v := by
    calc _ = (Fintype.card (Fin n → Fin T) : ℝ) * ((S.card : ℝ) * (((j : ℝ) + 1) / (Δ + 1))) := by
          ring
      _ ≤ _ := h5.trans hsum
  exact le_of_mul_le_mul_left h6 hSpos

lemma h1_tie {n T : ℕ} (u v : Fin n) (huv : u ≠ v) :
    (T : ℝ) * (∑ τ : Fin n → Fin T, if τ u = τ v then (1 : ℝ) else 0) ≤
      (Fintype.card (Fin n → Fin T) : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h : (univ ×ˢ (univ.filter fun τ : Fin n → Fin T => τ u = τ v) :
      Finset (Fin T × (Fin n → Fin T))).card ≤ (univ : Finset (Fin n → Fin T)).card := by
    apply Finset.card_le_card_of_injOn (fun p => Function.update p.2 u p.1)
    · intro _ _; simp
    · rintro ⟨t, τ⟩ h1 ⟨t', τ'⟩ h2 h
      have h1 : τ u = τ v := by simpa using h1
      have h2 : τ' u = τ' v := by simpa using h2
      have h3 : ∀ w, Function.update τ u t w = Function.update τ' u t' w := fun w => congrFun h w
      have h4 : t = t' := by simpa using h3 u
      have h5 : ∀ w, w ≠ u → τ w = τ' w := fun w hw => by simpa [hw] using h3 w
      have h6 : τ = τ' := by
        funext w
        by_cases hw : w = u
        · subst hw; rw [h1, h2]; exact h5 v huv.symm
        · exact h5 w hw
      rw [h4, h6]
  rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin] at h
  exact_mod_cast h

theorem rank_order (Δ : ℕ) (β : ℝ) (hβ : 0 < β) :
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n → ∀ H : SimpleGraph (Fin n), Sprs H Δ →
      ∃ s : Fin n → ℕ, (∀ v, s v < K) ∧ (∀ u v, H.Adj u v → s u ≠ s v) ∧
        ∀ j : ℕ, j ≤ Δ → (((j : ℝ) + 1) / (Δ + 1) - β) * n ≤
          ((univ.filter fun v => (univ.filter fun u => H.Adj v u ∧ s u < s v).card ≤ j).card : ℝ) := by
  obtain ⟨T, hT⟩ := exists_nat_gt (2 * (Δ : ℝ) / β)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * ((Δ : ℝ) + 1) ^ 3 / β ^ 2)
  have hT0 : (0 : ℝ) < T := lt_of_le_of_lt (by positivity) hT
  have hT0' : 0 < T := by exact_mod_cast hT0
  have hT2 : (Δ : ℝ) ≤ β / 2 * T := by
    rw [div_lt_iff₀ hβ] at hT; linarith
  refine ⟨T * (Δ + 1), N, fun n hn H hH => ?_⟩
  obtain ⟨c, hc1, hc2⟩ := h1_color H hH
  have : Nonempty (Fin T) := ⟨⟨0, hT0'⟩⟩
  obtain ⟨s, hs⟩ : ∃ s : (Fin n → Fin T) → Fin n → ℕ,
    s = fun τ v => (τ v).val * (Δ + 1) + c v := ⟨_, rfl⟩
  have hs' : ∀ τ v, s τ v = (τ v).val * (Δ + 1) + c v := fun τ v => by rw [hs]
  have hsle : ∀ τ u v, s τ u < s τ v → (τ u).val ≤ (τ v).val := by
    intro τ u v h
    by_contra hcon
    have h1 : ((τ v).val + 1) * (Δ + 1) ≤ (τ u).val * (Δ + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [hs', hs'] at h
    have := hc1 v
    rw [Nat.add_mul, one_mul] at h1
    omega
  obtain ⟨I, hI⟩ : ∃ I : ℕ → (Fin n → Fin T) → Fin n → ℝ, I = fun j τ v =>
    if (univ.filter fun u => H.Adj v u ∧ s τ u < s τ v).card ≤ j then (1 : ℝ) else 0 := ⟨_, rfl⟩
  have hI' : ∀ j τ v, I j τ v = if (univ.filter fun u => H.Adj v u ∧ s τ u < s τ v).card ≤ j
    then (1 : ℝ) else 0 := fun j τ v => by rw [hI]
  have hIr : ∀ j τ v, 0 ≤ I j τ v ∧ I j τ v ≤ 1 := by
    intro j τ v; rw [hI']; split_ifs <;> norm_num
  obtain ⟨f, hf⟩ : ∃ f : ℕ → (Fin n → Fin T) → ℝ, f = fun j τ => ∑ v, I j τ v := ⟨_, rfl⟩
  have hf' : ∀ j τ, f j τ = ∑ v, I j τ v := fun j τ => by rw [hf]
  have hlip : ∀ j τ w a, |f j (Function.update τ w a) - f j τ| ≤ (Δ : ℝ) + 1 := by
    intro j τ w a
    rw [hf', hf', ← Finset.sum_sub_distrib]
    have h1 : ∀ v, |I j (Function.update τ w a) v - I j τ v| ≤
        if v = w ∨ H.Adj w v then (1 : ℝ) else 0 := by
      intro v
      by_cases hv : v = w ∨ H.Adj w v
      · rw [if_pos hv, abs_le]
        have h1 := hIr j τ v
        have h2 := hIr j (Function.update τ w a) v
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · rw [if_neg hv]
        push Not at hv
        have h2 : ∀ x, x ≠ w → s (Function.update τ w a) x = s τ x := by
          intro x hx; rw [hs', hs', Function.update_of_ne hx]
        have h3 : (univ.filter fun u => H.Adj v u ∧
            s (Function.update τ w a) u < s (Function.update τ w a) v) =
            (univ.filter fun u => H.Adj v u ∧ s τ u < s τ v) := by
          apply Finset.filter_congr
          intro u _
          constructor
          · rintro ⟨g1, g2⟩
            have hu : u ≠ w := fun h => hv.2 (h ▸ g1.symm)
            rw [h2 u hu, h2 v hv.1] at g2
            exact ⟨g1, g2⟩
          · rintro ⟨g1, g2⟩
            have hu : u ≠ w := fun h => hv.2 (h ▸ g1.symm)
            rw [h2 u hu, h2 v hv.1]
            exact ⟨g1, g2⟩
        rw [hI', hI', h3]; simp
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun v _ => h1 v).trans ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_or]
    have h4 := Finset.card_union_le (univ.filter fun v => v = w) (univ.filter fun v => H.Adj w v)
    have h5 : (univ.filter fun v => v = w).card = 1 := by
      rw [Finset.filter_eq']; simp
    have h6 := hH w
    have h7 : ((univ.filter fun v => v = w) ∪ (univ.filter fun v => H.Adj w v)).card ≤ Δ + 1 := by
      omega
    exact_mod_cast h7
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (Fintype.card (Fin n → Fin T) : ℝ) := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by rw [hZ]; exact_mod_cast Fintype.card_pos
  have hexp : ∀ j, j ≤ Δ → ∀ v, Z * (((j : ℝ) + 1) / (Δ + 1) - β / 2) ≤ ∑ τ, I j τ v := by
    intro j hj v
    obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n), S = insert v (univ.filter fun u => H.Adj v u) :=
      ⟨_, rfl⟩
    have hScard : S.card ≤ Δ + 1 := by
      rw [hS]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hH v))
    have h1 := h1_sym (T := T) S v (by rw [hS]; exact Finset.mem_insert_self _ _) j Δ hScard hj
    have h2 : ∀ τ : Fin n → Fin T,
        (if (S.filter fun b => (τ b).val < (τ v).val).card ≤ j then (1 : ℝ) else 0) -
        ∑ u ∈ univ.filter (fun u => H.Adj v u), (if τ u = τ v then (1 : ℝ) else 0) ≤ I j τ v := by
      intro τ
      by_cases htie : ∃ u, H.Adj v u ∧ τ u = τ v
      · obtain ⟨u, hu1, hu2⟩ := htie
        have h3 : (1 : ℝ) ≤ ∑ u ∈ univ.filter (fun u => H.Adj v u),
            (if τ u = τ v then (1 : ℝ) else 0) := by
          have := Finset.single_le_sum (f := fun u => if τ u = τ v then (1 : ℝ) else 0)
            (s := univ.filter (fun u => H.Adj v u))
            (fun i _ => by split_ifs <;> norm_num) (Finset.mem_filter.2 ⟨mem_univ u, hu1⟩)
          simpa [hu2] using this
        have h4 : (if (S.filter fun b => (τ b).val < (τ v).val).card ≤ j then (1 : ℝ) else 0) ≤ 1 := by
          split_ifs <;> norm_num
        linarith [(hIr j τ v).1]
      · push Not at htie
        have h3 : (0 : ℝ) ≤ ∑ u ∈ univ.filter (fun u => H.Adj v u),
            (if τ u = τ v then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
        by_cases h4 : (S.filter fun b => (τ b).val < (τ v).val).card ≤ j
        · have h5 : (univ.filter fun u => H.Adj v u ∧ s τ u < s τ v).card ≤ j := by
            refine le_trans (Finset.card_le_card ?_) h4
            intro u hu
            obtain ⟨-, g1, g2⟩ := Finset.mem_filter.1 hu
            refine Finset.mem_filter.2 ⟨by rw [hS]; exact Finset.mem_insert_of_mem (by simpa using g1), ?_⟩
            have g3 := hsle τ u v g2
            have g4 : (τ u).val ≠ (τ v).val := fun h => htie u g1 (Fin.ext h)
            omega
          rw [hI', if_pos h5, if_pos h4]; linarith
        · rw [if_neg h4]; linarith [(hIr j τ v).1]
    have h3 := Finset.sum_le_sum (s := univ) fun τ (_ : τ ∈ univ) => h2 τ
    rw [Finset.sum_sub_distrib, Finset.sum_comm] at h3
    have h4 : ∑ u ∈ univ.filter (fun u => H.Adj v u), ∑ τ : Fin n → Fin T,
        (if τ u = τ v then (1 : ℝ) else 0) ≤ Z * (β / 2) := by
      have h5 : ∀ u ∈ univ.filter (fun u => H.Adj v u), ∑ τ : Fin n → Fin T,
          (if τ u = τ v then (1 : ℝ) else 0) ≤ Z / T := by
        intro u hu
        have hu' : H.Adj v u := by simpa using hu
        rw [le_div_iff₀ hT0, mul_comm, hZ]
        exact h1_tie u v hu'.ne'
      refine (Finset.sum_le_sum h5).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h6 : ((univ.filter fun u => H.Adj v u).card : ℝ) ≤ β / 2 * T :=
        le_trans (by exact_mod_cast hH v) hT2
      calc _ ≤ β / 2 * T * (Z / T) := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = _ := by field_simp
    rw [← hZ] at h1
    rw [mul_sub]
    linarith
  have hvar : ∀ j, ∑ τ, (f j τ - (∑ τ, f j τ) / Z) ^ 2 ≤ Z * (n * ((Δ : ℝ) + 1) ^ 2) := by
    intro j
    rw [hZ]
    exact h1_var ((Δ : ℝ) + 1) n (f j) (fun τ w a => hlip j τ w a)
  obtain ⟨τ, -, hτ⟩ : ∃ τ ∈ (univ : Finset (Fin n → Fin T)),
      ∑ j ∈ range (Δ + 1), (f j τ - (∑ τ, f j τ) / Z) ^ 2 ≤ (n : ℝ) * ((Δ : ℝ) + 1) ^ 3 := by
    apply Finset.exists_le_of_sum_le Finset.univ_nonempty
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun j _ => hvar j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul,
      nsmul_eq_mul, ← hZ]
    push_cast; ring
  refine ⟨s τ, ?_, ?_, ?_⟩
  · intro v
    have h1 : ((τ v).val + 1) * (Δ + 1) ≤ T * (Δ + 1) := Nat.mul_le_mul_right _ (τ v).isLt
    have := hc1 v
    rw [Nat.add_mul, one_mul] at h1
    rw [hs']; omega
  · intro u v huv h
    rw [hs', hs'] at h
    have h1 := congrArg (fun x => x % (Δ + 1)) h
    simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt (hc1 _)] at h1
    exact hc2 u v huv h1
  · intro j hj
    have h1 : (f j τ - (∑ τ, f j τ) / Z) ^ 2 ≤ (n : ℝ) * ((Δ : ℝ) + 1) ^ 3 :=
      le_trans (Finset.single_le_sum (f := fun j => (f j τ - (∑ τ, f j τ) / Z) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))) hτ
    have hn' : 4 * ((Δ : ℝ) + 1) ^ 3 / β ^ 2 ≤ n :=
      hN.le.trans (by exact_mod_cast hn)
    have h2 : (n : ℝ) * ((Δ : ℝ) + 1) ^ 3 ≤ (β / 2 * n) ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hn'
      have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_le_mul_of_nonneg_left hn' h3]
    have h3 := (abs_le_of_sq_le_sq' (h1.trans h2) (by positivity)).1
    have h4 : (((j : ℝ) + 1) / (Δ + 1) - β / 2) * n ≤ (∑ τ, f j τ) / Z := by
      rw [le_div_iff₀ hZ0]
      simp only [hf']
      rw [Finset.sum_comm]
      calc _ = ∑ _v : Fin n, Z * (((j : ℝ) + 1) / (Δ + 1) - β / 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun v _ => hexp j hj v
    have h5 : ((univ.filter fun v => (univ.filter fun u => H.Adj v u ∧ s τ u < s τ v).card
        ≤ j).card : ℝ) = f j τ := by
      rw [hf']
      simp only [hI']
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h5]
    have h6 : (((j : ℝ) + 1) / (Δ + 1) - β) * n =
        (((j : ℝ) + 1) / (Δ + 1) - β / 2) * n - β / 2 * n := by ring
    rw [h6]; linarith

theorem switch {n Δ : ℕ} (k : ℕ) (G H : SimpleGraph (Fin n)) (hH : Sprs H Δ)
    (D : Finset (Fin n)) (φ : Fin n → Fin n) (J : Finset (Fin n)) (hPE : PE G H D φ)
    (hJD : J ⊆ D) (hJN : ∀ v ∈ J, ∀ u, H.Adj v u → u ∈ D)
    (hJ : ∀ v ∈ J, ∀ u ∈ J, ¬ H.Adj v u) (hk : n ≤ D.card + k)
    (hgood : ∀ y L, L.card ≤ Δ → k ≤ (goodSet G H φ J y L).card) :
    ∃ g : Fin n ↪ Fin n, (∀ x y, H.Adj x y → G.Adj (g x) (g y)) ∧
      ∀ x ∈ D, x ∉ J → g x = φ x := by
  induction k generalizing D φ J with
  | zero =>
    have hD : D = univ := by
      apply (Finset.card_eq_iff_eq_univ D).1
      apply le_antisymm (Finset.card_le_univ D)
      simpa using hk
    subst hD
    exact ⟨⟨φ, fun a b hab => hPE.1 (by simp) (by simp) hab⟩,
      fun x y hxy => hPE.2 x (mem_univ _) y (mem_univ _) hxy, fun _ _ _ => rfl⟩
  | succ k ih =>
    by_cases hD : D = univ
    · subst hD
      exact ⟨⟨φ, fun a b hab => hPE.1 (by simp) (by simp) hab⟩,
        fun x y hxy => hPE.2 x (mem_univ _) y (mem_univ _) hxy, fun _ _ _ => rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u ∉ D := by
      by_contra h
      push Not at h
      exact hD (Finset.eq_univ_iff_forall.2 h)
    obtain ⟨y, -, hy⟩ : ∃ y ∈ (univ : Finset (Fin n)), y ∉ D.image φ := by
      apply Finset.exists_mem_notMem_of_card_lt_card
      exact lt_of_le_of_lt Finset.card_image_le (Finset.card_lt_univ_of_notMem hu)
    have hy' : ∀ x ∈ D, φ x ≠ y := fun x hx h => hy (Finset.mem_image.2 ⟨x, hx, h⟩)
    have hL : ((D.filter fun w => H.Adj u w).image φ).card ≤ Δ := by
      refine Finset.card_image_le.trans (le_trans (Finset.card_le_card ?_) (hH u))
      exact Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hne : (goodSet G H φ J y ((D.filter fun w => H.Adj u w).image φ)).Nonempty := by
      rw [← Finset.card_pos]
      exact lt_of_lt_of_le (Nat.succ_pos k) (hgood y _ hL)
    obtain ⟨v, hv⟩ := hne
    obtain ⟨hvJ, h1, h2⟩ := Finset.mem_filter.1 hv
    have hvD := hJD hvJ
    have huv : u ≠ v := fun h => hu (h ▸ hvD)
    have h1' : ∀ w ∈ D, H.Adj u w → G.Adj (φ w) (φ v) := fun w hw huw =>
      h1 _ (Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, huw⟩, rfl⟩)
    have hnuv : ¬ H.Adj v u := fun h => hu (hJN v hvJ u h)
    obtain ⟨φ', hφ'⟩ : ∃ φ' : Fin n → Fin n, φ' = fun x => if x = u then φ v else
      if x = v then y else φ x := ⟨_, rfl⟩
    have e1 : φ' u = φ v := by simp [hφ']
    have e2 : φ' v = y := by simp [hφ', huv.symm]
    have e3 : ∀ x, x ≠ u → x ≠ v → φ' x = φ x := fun x h h' => by simp [hφ', h, h']
    have hedge : ∀ a ∈ insert u D, ∀ b ∈ insert u D, H.Adj a b → G.Adj (φ' a) (φ' b) := by
      intro a ha b hb hab
      by_cases hau : a = u
      · subst hau
        by_cases hbv : b = v
        · subst hbv; exact absurd hab.symm hnuv
        have hbu : b ≠ a := hab.ne'
        have hbD : b ∈ D := Finset.mem_of_mem_insert_of_ne hb hbu
        rw [e1, e3 b hbu hbv]
        exact (h1' b hbD hab).symm
      have haD : a ∈ D := Finset.mem_of_mem_insert_of_ne ha hau
      by_cases hbu : b = u
      · subst hbu
        by_cases hav : a = v
        · subst hav; exact absurd hab hnuv
        rw [e1, e3 a hau hav]
        exact h1' a haD hab.symm
      have hbD : b ∈ D := Finset.mem_of_mem_insert_of_ne hb hbu
      by_cases hav : a = v
      · subst hav
        rw [e2, e3 b hbu hab.ne']
        exact h2 b hab
      by_cases hbv : b = v
      · subst hbv
        rw [e2, e3 a hau hav]
        exact (h2 a hab.symm).symm
      rw [e3 a hau hav, e3 b hbu hbv]
      exact hPE.2 a haD b hbD hab
    have hinj : Set.InjOn φ' ((insert u D : Finset (Fin n)) : Set (Fin n)) := by
      intro a ha b hb hab
      have ha := Finset.mem_coe.1 ha
      have hb := Finset.mem_coe.1 hb
      by_cases hau : a = u
      · subst hau
        by_contra hne
        have hbD : b ∈ D := Finset.mem_of_mem_insert_of_ne hb (Ne.symm hne)
        by_cases hbv : b = v
        · subst hbv; rw [e1, e2] at hab; exact hy' _ hvD hab
        rw [e1, e3 b (Ne.symm hne) hbv] at hab
        exact hbv (hPE.1 hvD hbD hab).symm
      have haD : a ∈ D := Finset.mem_of_mem_insert_of_ne ha hau
      by_cases hbu : b = u
      · subst hbu
        exfalso
        by_cases hav : a = v
        · subst hav; rw [e1, e2] at hab; exact hy' _ hvD hab.symm
        rw [e1, e3 a hau hav] at hab
        exact hav (hPE.1 haD hvD hab)
      have hbD : b ∈ D := Finset.mem_of_mem_insert_of_ne hb hbu
      by_cases hav : a = v
      · subst hav
        by_contra hne
        rw [e2, e3 b hbu (Ne.symm hne)] at hab
        exact hy' b hbD hab.symm
      by_cases hbv : b = v
      · subst hbv
        rw [e2, e3 a hau hav] at hab
        exact absurd hab (hy' a haD)
      rw [e3 a hau hav, e3 b hbu hbv] at hab
      exact hPE.1 haD hbD hab
    obtain ⟨g, hg1, hg2⟩ := ih (insert u D) φ' (J.erase v) ⟨hinj, hedge⟩
      (fun x hx => Finset.mem_insert_of_mem (hJD (Finset.mem_of_mem_erase hx)))
      (fun x hx w hw => Finset.mem_insert_of_mem (hJN x (Finset.mem_of_mem_erase hx) w hw))
      (fun x hx w hw => hJ x (Finset.mem_of_mem_erase hx) w (Finset.mem_of_mem_erase hw))
      (by rw [Finset.card_insert_of_notMem hu]; omega)
      (by
        intro y' L' hL'
        have hsub : (goodSet G H φ J y' L').erase v ⊆ goodSet G H φ' (J.erase v) y' L' := by
          intro w hw
          obtain ⟨hwv, hw⟩ := Finset.mem_erase.1 hw
          obtain ⟨hwJ, g1, g2⟩ := Finset.mem_filter.1 hw
          have hwu : w ≠ u := fun h => hu (h ▸ hJD hwJ)
          refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hwv, hwJ⟩, ?_, ?_⟩
          · intro z hz; rw [e3 w hwu hwv]; exact g1 z hz
          · intro t ht
            have htu : t ≠ u := fun h => hu (h ▸ hJN w hwJ t ht)
            have htv : t ≠ v := fun h => hJ w hwJ v hvJ (h ▸ ht)
            rw [e3 t htu htv]; exact g2 t ht
        have := Finset.card_le_card hsub
        have h3 := Finset.pred_card_le_card_erase (a := v) (s := goodSet G H φ J y' L')
        have h4 := hgood y' L' hL'
        omega)
    refine ⟨g, hg1, fun x hx hxJ => ?_⟩
    rw [hg2 x (Finset.mem_insert_of_mem hx) (fun h => hxJ (Finset.mem_of_mem_erase h))]
    exact e3 x (fun h => hu (h ▸ hx)) (fun h => hxJ (h ▸ hvJ))


theorem h2_cE_mono {X : Type} [Fintype X] (p : ℕ → (ℕ → X) → X → ℝ)
    (hp : ∀ i φ x, 0 ≤ p i φ x) (l : List ℕ) (Ψ Ψ' : (ℕ → X) → ℝ) (h : ∀ φ, Ψ φ ≤ Ψ' φ) :
    ∀ φ, cE p l Ψ φ ≤ cE p l Ψ' φ := by
  induction l with
  | nil => intro φ; exact h φ
  | cons i l ih =>
    intro φ
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _) (hp i φ y)

theorem h2_cE_const {X : Type} [Fintype X] (p : ℕ → (ℕ → X) → X → ℝ)
    (hp1 : ∀ i φ, ∑ x, p i φ x = 1) (l : List ℕ) (c : ℝ) :
    ∀ φ, cE p l (fun _ => c) φ = c := by
  induction l with
  | nil => intro φ; rfl
  | cons i l ih =>
    intro φ
    simp only [cE, ih]
    rw [← Finset.sum_mul, hp1, one_mul]

theorem h2_cE_sum {X : Type} [Fintype X] (p : ℕ → (ℕ → X) → X → ℝ) (l : List ℕ)
    (s : Finset ℕ) (F : ℕ → (ℕ → X) → ℝ) :
    ∀ φ, cE p l (fun ψ => ∑ i ∈ s, F i ψ) φ = ∑ i ∈ s, cE p l (F i) φ := by
  induction l with
  | nil => intro φ; rfl
  | cons i l ih =>
    intro φ
    simp only [cE, ih, Finset.mul_sum]
    exact Finset.sum_comm

theorem h2_cE_indep {X : Type} [Fintype X] (p : ℕ → (ℕ → X) → X → ℝ)
    (hp1 : ∀ i φ, ∑ x, p i φ x = 1) (Ψ : (ℕ → X) → ℝ) (l : List ℕ)
    (h : ∀ i ∈ l, ∀ φ y, Ψ (Function.update φ i y) = Ψ φ) :
    ∀ φ, cE p l Ψ φ = Ψ φ := by
  induction l with
  | nil => intro φ; rfl
  | cons i l ih =>
    intro φ
    have ih' := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [cE, ih']
    have : ∀ y, Ψ (Function.update φ i y) = Ψ φ := h i List.mem_cons_self φ
    simp only [this]
    rw [← Finset.sum_mul, hp1, one_mul]

theorem h2_cE_dep {X : Type} [Fintype X] (p : ℕ → (ℕ → X) → X → ℝ) (U : ℕ → Finset ℕ)
    (hp1 : ∀ i φ, ∑ x, p i φ x = 1)
    (hU : ∀ i φ φ', (∀ j ∈ U i, j < i → φ j = φ' j) → p i φ = p i φ')
    (V : Finset ℕ) (hV : ∀ i ∈ V, U i ⊆ V) (Ψ : (ℕ → X) → ℝ)
    (hΨ : ∀ φ φ', (∀ j ∈ V, φ j = φ' j) → Ψ φ = Ψ φ') (l : List ℕ) :
    ∀ φ φ', (∀ j ∈ V, φ j = φ' j) → cE p l Ψ φ = cE p l Ψ φ' := by
  induction l with
  | nil => intro φ φ' h; exact hΨ φ φ' h
  | cons i l ih =>
    intro φ φ' h
    simp only [cE]
    by_cases hi : i ∈ V
    · rw [hU i φ φ' (fun j hj _ => h j (hV i hi hj))]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ih (Function.update φ i y) (Function.update φ' i y) ?_]
      intro j hj
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji, Function.update_of_ne hji]; exact h j hj
    · have key : ∀ ψ : ℕ → X, ∀ y, cE p l Ψ (Function.update ψ i y) = cE p l Ψ ψ := by
        intro ψ y
        apply ih
        intro j hj
        rw [Function.update_of_ne]
        rintro rfl; exact hi hj
      simp only [key]
      rw [← Finset.sum_mul, ← Finset.sum_mul, hp1, hp1, ih φ φ' h]

/-- all facts about the conditional loads used in `track` -/
theorem h2_loads_facts {n A : ℕ} (K : ℝ) (m : ℕ) (p : ℕ → (ℕ → Fin n) → Fin n → ℝ)
    (U : ℕ → Finset ℕ)
    (hp0 : ∀ i φ x, 0 ≤ p i φ x) (hp1 : ∀ i φ, ∑ x, p i φ x = 1) (hpK : ∀ i φ x, p i φ x ≤ K / n)
    (hU : ∀ i φ φ', (∀ j ∈ U i, j < i → φ j = φ' j) → p i φ = p i φ')
    (hUi : ∀ i, i ∈ U i) (hUc : ∀ i, ∀ j ∈ U i, U j ⊆ U i)
    (hUA : ∀ j, ((range m).filter fun i => j ∈ U i).card ≤ A) (hKn : 0 ≤ K / n)
    (Z : ℕ → Fin n → (ℕ → Fin n) → ℝ)
    (hZ : ∀ t x φ, Z t x φ = cE p (List.range' t (m - t)) (fun ψ => ∑ i ∈ range m, p i ψ x) φ) :
    (∀ t < m, ∀ x φ, ∑ i ∈ range (t + 1), p i φ x ≤ Z t x φ) ∧
    (∀ t < m, ∀ x φ, ∑ y, p t φ y * (Z (t + 1) x (Function.update φ t y) - Z t x φ) = 0) ∧
    (∀ t < m, ∀ x φ y, |Z (t + 1) x (Function.update φ t y) - Z t x φ| ≤ A * (K / n)) ∧
    (∀ t < m, ∀ x φ φ', (∀ j ∈ ((range m).filter fun i => t ∈ U i).biUnion U, φ j = φ' j) →
      ∀ y, Z (t + 1) x (Function.update φ t y) - Z t x φ
        = Z (t + 1) x (Function.update φ' t y) - Z t x φ') := by
  set q : ℕ → ℕ → Fin n → (ℕ → Fin n) → ℝ :=
    fun i t x φ => cE p (List.range' t (m - t)) (fun ψ => p i ψ x) φ with hq
  have hZq : ∀ t x φ, Z t x φ = ∑ i ∈ range m, q i t x φ := by
    intro t x φ
    rw [hZ, h2_cE_sum p _ (range m) (fun i ψ => p i ψ x)]
  have hq0 : ∀ i t x φ, 0 ≤ q i t x φ := by
    intro i t x φ
    have := h2_cE_mono p hp0 (List.range' t (m - t)) (fun _ => 0) (fun ψ => p i ψ x)
      (fun ψ => hp0 i ψ x) φ
    rwa [h2_cE_const p hp1] at this
  have hqK : ∀ i t x φ, q i t x φ ≤ K / n := by
    intro i t x φ
    have := h2_cE_mono p hp0 (List.range' t (m - t)) (fun ψ => p i ψ x) (fun _ => K / n)
      (fun ψ => hpK i ψ x) φ
    rwa [h2_cE_const p hp1] at this
  have hqstep : ∀ i, ∀ t < m, ∀ x φ,
      q i t x φ = ∑ y, p t φ y * q i (t + 1) x (Function.update φ t y) := by
    intro i t ht x φ
    have : m - t = (m - (t + 1)) + 1 := by omega
    simp only [hq]
    rw [this, List.range'_succ]
    rfl
  have hqdep : ∀ i t x φ φ', (∀ j ∈ U i, φ j = φ' j) → q i t x φ = q i t x φ' := by
    intro i t x φ φ' h
    refine h2_cE_dep p U hp1 hU (U i) (hUc i) (fun ψ => p i ψ x) ?_ _ φ φ' h
    intro ψ ψ' h'
    exact congrFun (hU i ψ ψ' fun j hj _ => h' j hj) x
  have hqle : ∀ i t x φ, i ≤ t → q i t x φ = p i φ x := by
    intro i t x φ hit
    refine h2_cE_indep p hp1 (fun ψ => p i ψ x) _ ?_ φ
    intro j hj ψ y
    have hj' : t ≤ j := by
      rw [List.mem_range'_1] at hj; exact hj.1
    refine congrFun (hU i _ _ fun k _ hk' => ?_) x
    rw [Function.update_of_ne]
    omega
  have hqoff : ∀ i, ∀ t < m, t ∉ U i → ∀ x φ y,
      q i (t + 1) x (Function.update φ t y) = q i t x φ := by
    intro i t ht hti x φ y
    have key : ∀ y, q i (t + 1) x (Function.update φ t y) = q i (t + 1) x φ := by
      intro y
      apply hqdep
      intro j hj
      rw [Function.update_of_ne]
      rintro rfl; exact hti hj
    rw [hqstep i t ht x φ]
    simp only [key]
    rw [← Finset.sum_mul, hp1, one_mul]
  have hdiff : ∀ t < m, ∀ x φ y, Z (t + 1) x (Function.update φ t y) - Z t x φ
      = ∑ i ∈ (range m).filter (fun i => t ∈ U i),
          (q i (t + 1) x (Function.update φ t y) - q i t x φ) := by
    intro t ht x φ y
    rw [hZq, hZq, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · rw [hqoff i t ht h, sub_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht x φ
    rw [hZq]
    calc ∑ i ∈ range (t + 1), p i φ x = ∑ i ∈ range (t + 1), q i t x φ := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hqle i t x φ (by have := Finset.mem_range.1 hi; omega)]
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hq0 i t x φ
          intro i hi
          have := Finset.mem_range.1 hi
          exact Finset.mem_range.2 (by omega)
  · intro t ht x φ
    have h1 : Z t x φ = ∑ y, p t φ y * Z (t + 1) x (Function.update φ t y) := by
      simp only [hZq, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => hqstep i t ht x φ
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← h1, ← Finset.sum_mul, hp1, one_mul, sub_self]
  · intro t ht x φ y
    rw [hdiff t ht]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (K / n) ?_).trans ?_
    · intro i _
      rw [abs_le]
      constructor <;> linarith [hq0 i (t + 1) x (Function.update φ t y), hq0 i t x φ,
        hqK i (t + 1) x (Function.update φ t y), hqK i t x φ]
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hUA t) hKn
  · intro t ht x φ φ' h y
    rw [hdiff t ht, hdiff t ht]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsub : ∀ j ∈ U i, φ j = φ' j := fun j hj => h j (Finset.mem_biUnion.2 ⟨i, hi, hj⟩)
    rw [hqdep i t x φ φ' hsub, hqdep i (t + 1) x (Function.update φ t y) (Function.update φ' t y) ?_]
    intro j hj
    by_cases hji : j = t
    · subst hji; simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]; exact hsub j hj

theorem h2_path {n : ℕ} {I : Type} [Fintype I] (m : ℕ) (F : ℕ → I → (ℕ → Fin n) → ℝ)
    (Inv : ℕ → (ℕ → Fin n) → Prop) (φ₀ : ℕ → Fin n) (θ : ℕ → ℝ) (lam b : ℝ) (hlam : 0 < lam)
    (hb : 0 ≤ b) (hlb : lam * b ≤ 1) (h0 : Inv 0 φ₀)
    (hr : Real.log (Fintype.card I) + m * (lam * b) ^ 2 ≤ lam * θ 0)
    (hstep : ∀ t < m, ∀ φ, Inv t φ → (∀ a, F t a φ - F 0 a φ₀ ≤ θ t) →
      ∃ π : Fin n → ℝ, (∀ y, 0 ≤ π y) ∧ ∑ y, π y = 1 ∧
        (∀ y, 0 < π y → Inv (t + 1) (Function.update φ t y)) ∧
        ∀ a, (∀ y, 0 < π y → |F (t + 1) a (Function.update φ t y) - F t a φ| ≤ b) ∧
          ∑ y, π y * (F (t + 1) a (Function.update φ t y) - F t a φ) ≤ θ (t + 1) - θ t) :
    ∃ φ, Inv m φ := by
  have claim : ∀ t ≤ m, ∃ φ, Inv t φ ∧
      ∑ a, Real.exp (lam * (F t a φ - F 0 a φ₀ - θ t + θ 0))
        ≤ Fintype.card I * Real.exp (t * (lam * b) ^ 2) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨φ₀, h0, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨φ, hφ, hpot⟩ := ih (by omega)
      have hgrow : ∀ a, F t a φ - F 0 a φ₀ ≤ θ t := by
        intro a
        have hc : (0 : ℝ) < Fintype.card I := by
          exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
        have h1 : Real.exp (lam * (F t a φ - F 0 a φ₀ - θ t + θ 0))
            ≤ Real.exp (Real.log (Fintype.card I) + t * (lam * b) ^ 2) := by
          rw [Real.exp_add, Real.exp_log hc]
          exact (Finset.single_le_sum (f := fun a => Real.exp (lam * (F t a φ - F 0 a φ₀ - θ t + θ 0)))
            (fun a _ => (Real.exp_pos _).le) (Finset.mem_univ a)).trans hpot
        have h2 := Real.exp_le_exp.1 h1
        have h3 : (t : ℝ) * (lam * b) ^ 2 ≤ m * (lam * b) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t ≤ m)) (sq_nonneg _)
        have h4 : lam * (F t a φ - F 0 a φ₀ - θ t) ≤ 0 := by nlinarith
        have h5 := nonpos_of_mul_nonpos_right h4 hlam
        linarith
      obtain ⟨π, hπ0, hπ1, hπI, hπa⟩ := hstep t (by omega) φ hφ hgrow
      have havg : ∑ y, π y * ∑ a, Real.exp (lam * (F (t + 1) a (Function.update φ t y)
          - F 0 a φ₀ - θ (t + 1) + θ 0))
          ≤ (∑ a, Real.exp (lam * (F t a φ - F 0 a φ₀ - θ t + θ 0)))
            * Real.exp ((lam * b) ^ 2) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ => ?_
        obtain ⟨hinc, hdr⟩ := hπa a
        have e1 : ∀ y, π y * Real.exp (lam * (F (t + 1) a (Function.update φ t y)
            - F 0 a φ₀ - θ (t + 1) + θ 0))
            ≤ Real.exp (lam * (F t a φ - F 0 a φ₀ - θ t + θ 0))
              * Real.exp (- (lam * (θ (t + 1) - θ t)))
              * (π y * (1 + (lam * b) ^ 2)
                + lam * (π y * (F (t + 1) a (Function.update φ t y) - F t a φ))) := by
          intro y
          rcases (hπ0 y).eq_or_lt with hy | hy
          · rw [← hy]; simp
          · have hz : |lam * (F (t + 1) a (Function.update φ t y) - F t a φ)| ≤ lam * b := by
              rw [abs_mul, abs_of_pos hlam]
              exact mul_le_mul_of_nonneg_left (hinc y hy) hlam.le
            have hz1 := Real.abs_exp_sub_one_sub_id_le (hz.trans hlb)
            have hz2 : (lam * (F (t + 1) a (Function.update φ t y) - F t a φ)) ^ 2
                ≤ (lam * b) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
            have hz3 := (abs_le.1 hz1).2
            have e2 : Real.exp (lam * (F (t + 1) a (Function.update φ t y)
                - F 0 a φ₀ - θ (t + 1) + θ 0))
                = Real.exp (lam * (F t a φ - F 0 a φ₀ - θ t + θ 0))
                  * Real.exp (- (lam * (θ (t + 1) - θ t)))
                  * Real.exp (lam * (F (t + 1) a (Function.update φ t y) - F t a φ)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            rw [e2]
            have hE := mul_pos (Real.exp_pos (lam * (F t a φ - F 0 a φ₀ - θ t + θ 0)))
              (Real.exp_pos (- (lam * (θ (t + 1) - θ t))))
            calc _ = (Real.exp (lam * (F t a φ - F 0 a φ₀ - θ t + θ 0))
                  * Real.exp (- (lam * (θ (t + 1) - θ t)))) * (π y *
                    Real.exp (lam * (F (t + 1) a (Function.update φ t y) - F t a φ))) := by ring
              _ ≤ (Real.exp (lam * (F t a φ - F 0 a φ₀ - θ t + θ 0))
                  * Real.exp (- (lam * (θ (t + 1) - θ t)))) * (π y * (1 + (lam * b) ^ 2
                    + lam * (F (t + 1) a (Function.update φ t y) - F t a φ))) := by
                  apply mul_le_mul_of_nonneg_left _ hE.le
                  apply mul_le_mul_of_nonneg_left _ hy.le
                  linarith
              _ = _ := by ring
        refine (Finset.sum_le_sum fun y _ => e1 y).trans ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hπ1, one_mul,
          ← Finset.mul_sum, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have e3 : 1 + (lam * b) ^ 2 + lam * ∑ y, π y *
            (F (t + 1) a (Function.update φ t y) - F t a φ)
            ≤ Real.exp ((lam * b) ^ 2 + lam * (θ (t + 1) - θ t)) := by
          have := Real.add_one_le_exp ((lam * b) ^ 2 + lam * (θ (t + 1) - θ t))
          have := mul_le_mul_of_nonneg_left hdr hlam.le
          linarith
        refine (mul_le_mul_of_nonneg_left e3 (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add]
        apply le_of_eq; congr 1; ring
      have hex : ∃ y, 0 < π y ∧ ∑ a, Real.exp (lam * (F (t + 1) a (Function.update φ t y)
          - F 0 a φ₀ - θ (t + 1) + θ 0))
          ≤ (∑ a, Real.exp (lam * (F t a φ - F 0 a φ₀ - θ t + θ 0)))
            * Real.exp ((lam * b) ^ 2) := by
        by_contra hcon
        push Not at hcon
        set Q := (∑ a, Real.exp (lam * (F t a φ - F 0 a φ₀ - θ t + θ 0)))
            * Real.exp ((lam * b) ^ 2) with hQ
        have hy0 : ∃ y, 0 < π y := by
          by_contra hno
          push Not at hno
          have : ∑ y, π y ≤ 0 := Finset.sum_nonpos fun y _ => hno y
          linarith
        obtain ⟨y0, hy0⟩ := hy0
        have : ∑ y, π y * Q < ∑ y, π y * ∑ a, Real.exp (lam * (F (t + 1) a (Function.update φ t y)
          - F 0 a φ₀ - θ (t + 1) + θ 0)) := by
          refine Finset.sum_lt_sum (fun y _ => ?_) ⟨y0, Finset.mem_univ _, ?_⟩
          · rcases (hπ0 y).eq_or_lt with hy | hy
            · rw [← hy]; simp
            · exact mul_le_mul_of_nonneg_left (hcon y hy).le hy.le
          · exact mul_lt_mul_of_pos_left (hcon y0 hy0) hy0
        rw [← Finset.sum_mul, hπ1, one_mul] at this
        linarith
      obtain ⟨y, hy, hle⟩ := hex
      refine ⟨Function.update φ t y, hπI y hy, hle.trans ?_⟩
      refine (mul_le_mul_of_nonneg_right hpot (Real.exp_pos _).le).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      apply le_of_eq; congr 2; push_cast; ring
  obtain ⟨φ, h, _⟩ := claim m le_rfl
  exact ⟨φ, h⟩

theorem h2_weights {n : ℕ} (hn : 0 < n) (K e η : ℝ) (hK : 1 ≤ K) (he : 0 < e) (hη : η ≤ 1 / 2)
    (p f : Fin n → ℝ) (Fr : Finset (Fin n)) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hpK : ∀ y, p y ≤ K / n) (hf : ∀ y, e ≤ f y - p y)
    (W : Fin n → ℝ) (hW : ∀ y, W y = if y ∈ Fr then 1 / f y else 0)
    (W' : Fin n → Fin n → ℝ)
    (hW' : ∀ z ∈ Fr, ∀ y, W' z y = if y ∈ Fr ∧ y ≠ z then 1 / (f y - p y) else 0)
    (hN : |∑ y, p y * (W y - 1)| ≤ η) :
    ∃ π : Fin n → ℝ, (∀ y, 0 ≤ π y) ∧ ∑ y, π y = 1 ∧ (∀ y, 0 < π y → y ∈ Fr ∧ 0 < p y) ∧
      (∀ h : Fin n → ℝ, (∀ y, |h y| ≤ 1 / n) →
        (∀ z, 0 < π z → |∑ y, h y * (W' z y - 1) - ∑ y, h y * (W y - 1)|
          ≤ (K / e ^ 2 + 1 / e) / n) ∧
        |∑ z, π z * (∑ y, h y * (W' z y - 1) - ∑ y, h y * (W y - 1))|
          ≤ 2 * K * η / e ^ 2 / n) ∧
      (∀ g : Fin n → ℝ, ∑ y, p y * g y = 0 →
        |∑ y, π y * g y| ≤ 2 * |∑ y, p y * g y * (W y - 1)|) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hN
  have hfe : ∀ y, e ≤ f y := fun y => by linarith [hf y, hp0 y]
  have hfpos : ∀ y, 0 < f y := fun y => he.trans_le (hfe y)
  have hfp : ∀ y, 0 < f y - p y := fun y => he.trans_le (hf y)
  have hW0 : ∀ y, 0 ≤ W y := by
    intro y; rw [hW]; split_ifs
    · exact (one_div_pos.2 (hfpos y)).le
    · exact le_rfl
  have hWe : ∀ y, W y ≤ 1 / e := by
    intro y; rw [hW]; split_ifs
    · exact one_div_le_one_div_of_le he (hfe y)
    · exact (one_div_pos.2 he).le
  set N := ∑ y, p y * W y with hNdef
  have hN1 : ∑ y, p y * (W y - 1) = N - 1 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hp1]; rfl
  rw [hN1] at hN
  have hNab := abs_le.1 hN
  have hNh : 1 / 2 ≤ N := by linarith
  have hNpos : 0 < N := by linarith
  have hNinv : 1 / N ≤ 2 := by
    rw [div_le_iff₀ hNpos]; linarith
  have hπ1 : ∑ y, p y * W y / N = 1 := by
    rw [← Finset.sum_div]; exact div_self hNpos.ne'
  have hπF : ∀ y, 0 < p y * W y / N → y ∈ Fr ∧ 0 < p y := by
    intro y hy
    have h1 : 0 < p y * W y := by
      by_contra hcon
      push Not at hcon
      have := div_nonpos_of_nonpos_of_nonneg hcon hNpos.le
      linarith
    refine ⟨?_, ?_⟩
    · by_contra hyF
      rw [hW, if_neg hyF, mul_zero] at h1
      exact lt_irrefl _ h1
    · rcases (hp0 y).eq_or_lt with h | h
      · rw [← h, zero_mul] at h1; exact absurd h1 (lt_irrefl _)
      · exact h
  have hπ0 : ∀ y, 0 ≤ p y * W y / N := fun y => div_nonneg (mul_nonneg (hp0 y) (hW0 y)) hNpos.le
  refine ⟨fun y => p y * W y / N, hπ0, hπ1, hπF, ?_, ?_⟩
  · intro h hh
    have hdiff : ∀ z, ∑ y, h y * (W' z y - 1) - ∑ y, h y * (W y - 1)
        = ∑ y, h y * (W' z y - W y) := by
      intro z
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have hKe : ∀ y, p y / (f y * (f y - p y)) ≤ K / n / e ^ 2 := by
      intro y
      apply div_le_div₀ (by positivity) (hpK y) (by positivity)
      rw [sq]
      exact mul_le_mul (hfe y) (hf y) he.le (hfpos y).le
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨hzF, _⟩ := hπF z hz
      rw [hdiff]
      have hb : ∀ y, |h y * (W' z y - W y)|
          ≤ 1 / n * (K / n / e ^ 2 + if y = z then 1 / e else 0) := by
        intro y
        rw [abs_mul]
        apply mul_le_mul (hh y) _ (abs_nonneg _) (by positivity)
        have hKn : 0 ≤ K / n / e ^ 2 := by positivity
        by_cases hyz : y = z
        · rw [hW' z hzF, if_neg (by tauto), if_pos hyz, zero_sub, abs_neg, abs_of_nonneg (hW0 y)]
          linarith [hWe y]
        · rw [if_neg hyz, add_zero, hW' z hzF, hW]
          by_cases hyF : y ∈ Fr
          · rw [if_pos ⟨hyF, hyz⟩, if_pos hyF]
            have : 1 / (f y - p y) - 1 / f y = p y / (f y * (f y - p y)) := by
              have h1 := (hfpos y).ne'
              have h2 := (hfp y).ne'
              field_simp
              ring
            rw [this, abs_of_nonneg (div_nonneg (hp0 y) (mul_pos (hfpos y) (hfp y)).le)]
            exact hKe y
          · rw [if_neg (by tauto), if_neg hyF, sub_zero, abs_zero]; exact hKn
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ => hb y).trans ?_)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ z]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.mem_univ, if_true]
      apply le_of_eq
      field_simp
    · have hsw : ∑ z, p z * W z / N * (∑ y, h y * (W' z y - 1) - ∑ y, h y * (W y - 1))
          = ∑ y, h y * (∑ z, p z * W z / N * W' z y - W y) := by
        simp only [hdiff, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_sub, Finset.mul_sum]
        have : ∀ z, p z * W z / N * (h y * (W' z y - W y))
            = h y * (p z * W z / N * W' z y) - (p z * W z / N) * (h y * W y) := by
          intro z; ring
        simp only [this, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul, hπ1, one_mul]
      rw [hsw]
      have hD : ∀ y, |∑ z, p z * W z / N * W' z y - W y| ≤ 2 * K * η / e ^ 2 / n := by
        intro y
        have e1 : ∀ z, p z * W z / N * W' z y
            = if y ∈ Fr then (p z * W z / N - if z = y then p z * W z / N else 0)
                * (1 / (f y - p y)) else 0 := by
          intro z
          rcases (hπ0 z).eq_or_lt with hz | hz
          · rw [← hz]; simp
          · rw [hW' z (hπF z hz).1]
            by_cases hyF : y ∈ Fr
            · by_cases hyz : y = z
              · subst hyz; simp
              · rw [if_pos ⟨hyF, hyz⟩, if_pos hyF, if_neg (Ne.symm hyz), sub_zero]
            · rw [if_neg (by tauto), if_neg hyF, mul_zero]
        have hrhs : 0 ≤ 2 * K * η / e ^ 2 / n := by positivity
        by_cases hyF : y ∈ Fr
        · simp only [e1, if_pos hyF]
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, hπ1,
            Finset.sum_ite_eq' Finset.univ y, if_pos (Finset.mem_univ y), hW y, if_pos hyF]
          have h1 := (hfpos y).ne'
          have h2 := (hfp y).ne'
          have h3 := hNpos.ne'
          have e2 : (1 - p y * (1 / f y) / N) * (1 / (f y - p y)) - 1 / f y
              = (1 / N) * (N - 1) * (p y / (f y * (f y - p y))) := by
            field_simp
            ring
          rw [e2, abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hNpos),
            abs_of_nonneg (div_nonneg (hp0 y) (mul_pos (hfpos y) (hfp y)).le)]
          calc 1 / N * |N - 1| * (p y / (f y * (f y - p y))) ≤ 2 * η * (K / n / e ^ 2) := by
                apply mul_le_mul _ (hKe y)
                  (div_nonneg (hp0 y) (mul_pos (hfpos y) (hfp y)).le) (by positivity)
                exact mul_le_mul hNinv hN (abs_nonneg _) (by norm_num)
            _ = _ := by ring
        · simp only [e1, if_neg hyF]
          rw [hW y, if_neg hyF]; simpa using hrhs
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ y, |h y * (∑ z, p z * W z / N * W' z y - W y)|
          ≤ 1 / n * (2 * K * η / e ^ 2 / n) := by
        intro y
        rw [abs_mul]
        exact mul_le_mul (hh y) (hD y) (abs_nonneg _) (by positivity)
      refine (Finset.sum_le_sum fun y _ => this y).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply le_of_eq
      field_simp
  · intro g hg
    have : ∑ y, p y * W y / N * g y = 1 / N * ∑ y, p y * g y * (W y - 1) := by
      have e1 : ∑ y, p y * g y * (W y - 1) = ∑ y, p y * g y * W y := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hg, sub_zero]
      rw [e1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    show |∑ y, p y * W y / N * g y| ≤ _
    rw [this, abs_mul, abs_of_pos (one_div_pos.2 hNpos)]
    exact mul_le_mul_of_nonneg_right hNinv (abs_nonneg _)

theorem h2_dec {n B : ℕ} (hn : 0 < n) (S : ℕ → Finset ℕ) (hS : ∀ t, (S t).card ≤ B) :
    ∃ dec : ℕ → (Fin (B + 1) → Fin n) → (ℕ → Fin n),
      ∀ t, ∀ φ : ℕ → Fin n, ∃ v, ∀ j ∈ S t, dec t v j = φ j := by
  have h1 : ∀ t, ∃ e : ℕ → Fin (B + 1), Set.InjOn e (S t : Set ℕ) := by
    intro t
    refine ⟨fun j => if h : j ∈ S t then
      Fin.castLE ((hS t).trans (Nat.le_succ B)) ((S t).equivFin ⟨j, h⟩) else 0, ?_⟩
    intro i hi j hj hij
    have hi' : i ∈ S t := hi
    have hj' : j ∈ S t := hj
    simp only [dif_pos hi', dif_pos hj'] at hij
    have := (S t).equivFin.injective (Fin.castLE_injective _ hij)
    exact congrArg Subtype.val this
  choose e he using h1
  refine ⟨fun t v j => v (e t j), fun t φ => ?_⟩
  refine ⟨fun k => if h : ∃ j ∈ S t, e t j = k then φ h.choose else ⟨0, hn⟩, fun j hj => ?_⟩
  have hex : ∃ j' ∈ S t, e t j' = e t j := ⟨j, hj, rfl⟩
  show (if h : ∃ j' ∈ S t, e t j' = e t j then φ h.choose else ⟨0, hn⟩) = φ j
  rw [dif_pos hex]
  rw [he t hex.choose_spec.1 hj hex.choose_spec.2]

theorem h2_large (B : ℕ) (c τ : ℝ) (hτ : 0 < τ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n ∧
    c ≤ Real.sqrt n ∧ Real.log (5 * (n : ℝ) ^ B) + c ^ 2 ≤ Real.sqrt n * τ := by
  have h1 : Filter.Tendsto (fun n : ℕ => Real.sqrt n) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun x : ℝ => Real.log x ^ 1 / (1 * x + 0)) Filter.atTop (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hpos : 0 < τ / (4 * (B + 1)) := by positivity
  have h3 := (h2.comp h1).eventually (gt_mem_nhds hpos)
  have h4 := h1.eventually_ge_atTop (max (max c 1) (2 * (Real.log 5 + c ^ 2) / τ))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h3.and h4)
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨h5, h6⟩ := hN n (by omega)
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hc : c ≤ Real.sqrt n := (le_max_left c 1).trans ((le_max_left _ _).trans h6)
  have h7 : 2 * (Real.log 5 + c ^ 2) / τ ≤ Real.sqrt n := (le_max_right _ _).trans h6
  refine ⟨hn0, hc, ?_⟩
  simp only [Function.comp, pow_one, one_mul, add_zero] at h5
  rw [div_lt_iff₀ hs, Real.log_sqrt hn'.le] at h5
  rw [div_le_iff₀ hτ] at h7
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hB : (0 : ℝ) < B + 1 := by positivity
  have h8 : (B : ℝ) * Real.log n ≤ Real.sqrt n * τ / 2 := by
    have h9 : (B : ℝ) * Real.log n ≤ (B + 1) * Real.log n := by
      have := Real.log_natCast_nonneg n
      linarith
    have h10 : (B + 1) * Real.log n ≤ (B + 1) * (2 * (τ / (4 * (B + 1)) * Real.sqrt n)) := by
      apply mul_le_mul_of_nonneg_left _ hB.le
      linarith
    have h11 : ((B : ℝ) + 1) * (2 * (τ / (4 * (B + 1)) * Real.sqrt n)) = Real.sqrt n * τ / 2 := by
      field_simp
      ring
    linarith
  linarith

set_option maxHeartbeats 4000000 in
theorem track (K : ℝ) (hK : 1 ≤ K) (A : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, m ≤ n →
    ∀ (p : ℕ → (ℕ → Fin n) → Fin n → ℝ) (U : ℕ → Finset ℕ) (φ₀ : ℕ → Fin n),
      (∀ i φ x, 0 ≤ p i φ x) → (∀ i φ, ∑ x, p i φ x = 1) → (∀ i φ x, p i φ x ≤ K / n) →
      (∀ i φ φ', (∀ j ∈ U i, j < i → φ j = φ' j) → p i φ = p i φ') →
      (∀ i, i ∈ U i) → (∀ i, (U i).card ≤ A) → (∀ i, ∀ j ∈ U i, U j ⊆ U i) →
      (∀ j, ((range m).filter fun i => j ∈ U i).card ≤ A) →
      (∀ x, cE p (List.range m) (fun φ => ∑ i ∈ range m, p i φ x) φ₀ ≤ 1 - ε) →
      ∃ φ : ℕ → Fin n, Set.InjOn φ (range m : Set ℕ) ∧ ∀ i < m, 0 < p i φ (φ i) := by
  -- constants
  obtain ⟨e, he, he1, heε⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ 2 * e ≤ ε :=
    ⟨min ε 1 / 2, by positivity, by linarith [min_le_right ε 1], by linarith [min_le_left ε 1]⟩
  set c : ℝ := 2 * A * K ^ 2 / e ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set τ : ℝ := e / (2 * K) with hτ
  have hKpos : 0 < K := by linarith
  have hτ0 : 0 < τ := by positivity
  set r : ℝ := τ * Real.exp (-c) with hr
  have hr0 : 0 < r := mul_pos hτ0 (Real.exp_pos _)
  obtain ⟨N, hN⟩ := h2_large (A * A + 1 + 2) c r hr0
  refine ⟨N, ?_⟩
  intro n hNn m hmn p U φ₀ hp0 hp1 hpK hU hUi hUcard hUc hUA hload
  obtain ⟨hn, hcn, hlog⟩ := hN n hNn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hKn : 0 ≤ K / n := by positivity
  have hA1 : (1 : ℝ) ≤ A := by
    have : 0 < (U 0).card := Finset.card_pos.2 ⟨0, hUi 0⟩
    exact_mod_cast this.trans_le (hUcard 0)
  have he2 : 0 < e ^ 2 := by positivity
  have he21 : e ^ 2 ≤ e := by nlinarith
  -- comparison of the constants with c
  have hc1 : K / e ^ 2 + 1 / e ≤ c := by
    have h1 : 1 / e ≤ K / e ^ 2 := by
      rw [div_le_div_iff₀ he he2]; nlinarith
    have h2 : K / e ^ 2 + K / e ^ 2 ≤ c := by
      rw [hc, ← add_div]
      apply div_le_div_of_nonneg_right _ he2.le
      nlinarith [mul_le_mul hA1 hK zero_le_one (by linarith : (0 : ℝ) ≤ A)]
    linarith
  have hc2 : A * K ≤ c := by
    rw [hc, le_div_iff₀ he2]
    have h1 : e ^ 2 ≤ 1 := by linarith
    have h2 : 0 ≤ A * K := by positivity
    nlinarith
  have hc3 : 2 * K ^ 2 / e ^ 2 ≤ c := by
    rw [hc]
    apply div_le_div_of_nonneg_right _ he2.le
    nlinarith [sq_nonneg K]
  have hc4 : 2 * A * K ^ 2 ≤ c := by
    rw [hc, le_div_iff₀ he2]
    have h1 : e ^ 2 ≤ 1 := by linarith
    have h2 : 0 ≤ 2 * A * K ^ 2 := by positivity
    nlinarith
  -- conditional loads
  set Z : ℕ → Fin n → (ℕ → Fin n) → ℝ :=
    fun t x φ => cE p (List.range' t (m - t)) (fun ψ => ∑ i ∈ range m, p i ψ x) φ with hZ
  obtain ⟨hZlow, hZmean, hZinc, hZdep⟩ := h2_loads_facts (A := A) K m p U hp0 hp1 hpK hU hUi hUc
    hUA hKn Z (fun _ _ _ => rfl)
  have hZ0 : ∀ x, Z 0 x φ₀ ≤ 1 - 2 * e := by
    intro x
    have := hload x
    rw [List.range_eq_range'] at this
    simp only [hZ, Nat.sub_zero]
    linarith
  -- the finite family of test functions
  set S : ℕ → Finset ℕ := fun t => ((range m).filter fun i => t ∈ U i).biUnion U with hS
  have hScard : ∀ t, (S t).card ≤ A * A := fun t =>
    Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => hUcard i) |>.trans
      (Nat.mul_le_mul_right _ (hUA t))
  obtain ⟨dec, hdec⟩ := h2_dec hn S hScard
  set G : Bool → ℕ → Fin n → (ℕ → Fin n) → Fin n → ℝ := fun b t x φ y =>
    if b then p t φ y / K else
      p t φ y * (Z (t + 1) x (Function.update φ t y) - Z t x φ) / (A * K ^ 2 / n) with hG
  have hGdep : ∀ b, ∀ t < m, ∀ x φ φ', (∀ j ∈ S t, φ j = φ' j) → G b t x φ = G b t x φ' := by
    intro b t ht x φ φ' h
    have h1 : p t φ = p t φ' := by
      refine hU t φ φ' fun j hj _ => h j ?_
      exact Finset.mem_biUnion.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, hUi t⟩, hj⟩
    funext y
    simp only [hG, h1, hZdep t ht x φ φ' h y]
  have hGb : ∀ b, ∀ t < m, ∀ x φ y, |G b t x φ y| ≤ 1 / n := by
    intro b t ht x φ y
    simp only [hG]
    split_ifs
    · rw [abs_of_nonneg (div_nonneg (hp0 _ _ _) hKpos.le), div_le_iff₀ hKpos]
      calc p t φ y ≤ K / n := hpK _ _ _
        _ = _ := by ring
    · have hd : 0 < A * K ^ 2 / (n : ℝ) := by positivity
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_mul, abs_of_nonneg (hp0 _ _ _)]
      calc _ ≤ K / n * (A * (K / n)) :=
            mul_le_mul (hpK _ _ _) (hZinc t ht x φ y) (abs_nonneg _) hKn
        _ = _ := by ring
  -- the weights
  set Fr : ℕ → (ℕ → Fin n) → Finset (Fin n) := fun t φ => univ \ (range t).image φ with hFr
  set W : ℕ → (ℕ → Fin n) → Fin n → ℝ := fun t φ y =>
    if y ∈ Fr t φ then 1 / (1 - ∑ i ∈ range t, p i φ y) else 0 with hW
  set F : ℕ → ((Bool × Bool × Fin m × Fin n × (Fin (A * A + 1) → Fin n)) ⊕ Fin n) →
      (ℕ → Fin n) → ℝ := fun t a φ =>
    match a with
    | Sum.inl (s, b, t', x, v) =>
        (if s then 1 else -1) * ∑ y, G b t' x (dec t' v) y * (W t φ y - 1)
    | Sum.inr x => Z t x φ with hF
  set θ : ℕ → ℝ := fun t => r * (1 + c / n) ^ t with hθ
  have hcn0 : 0 ≤ c / n := by positivity
  have hθτ : ∀ t < m, 0 ≤ θ t ∧ θ t ≤ τ := by
    intro t ht
    refine ⟨by positivity, ?_⟩
    have h1 : (1 + c / n) ^ t ≤ Real.exp c := by
      calc (1 + c / n) ^ t ≤ (Real.exp (c / n)) ^ t := by
            apply pow_le_pow_left₀ (by positivity)
            linarith [Real.add_one_le_exp (c / n)]
        _ = Real.exp (t * (c / n)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp c := by
            apply Real.exp_le_exp.2
            have : (t : ℝ) ≤ n := by exact_mod_cast (by omega : t ≤ n)
            calc (t : ℝ) * (c / n) ≤ n * (c / n) := mul_le_mul_of_nonneg_right this hcn0
              _ = c := by field_simp
    calc θ t ≤ r * Real.exp c := mul_le_mul_of_nonneg_left h1 hr0.le
      _ = τ := by rw [hr, mul_assoc, ← Real.exp_add]; simp
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
  have hlb : Real.sqrt n * (c / n) = c / Real.sqrt n := by
    field_simp
    rw [sq, hss]
    ring
  refine h2_path m F
    (fun t φ => Set.InjOn φ (range t : Set ℕ) ∧ ∀ i < t, 0 < p i φ (φ i)) φ₀ θ
    (Real.sqrt n) (c / n) hs hcn0 (by rw [hlb]; exact (div_le_one hs).2 hcn)
    (by simp) ?_ ?_
  · -- the size of the family
    have hcard : (Fintype.card ((Bool × Bool × Fin m × Fin n × (Fin (A * A + 1) → Fin n)) ⊕ Fin n) : ℝ)
        ≤ 5 * (n : ℝ) ^ (A * A + 1 + 2) := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_fun]
      push_cast
      have h1 : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have h2 : (0 : ℝ) < (n : ℝ) ^ (A * A + 1) := by positivity
      have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h4 : (n : ℝ) ≤ (n : ℝ) ^ (A * A + 1 + 2) := by
        exact le_self_pow₀ h3 (by omega)
      have h5 : (2 : ℝ) * (2 * (m * (n * (n : ℝ) ^ (A * A + 1)))) ≤ 4 * (n : ℝ) ^ (A * A + 1 + 2) := by
        rw [pow_add (n : ℝ) (A * A + 1) 2]
        have : (m : ℝ) * (n * (n : ℝ) ^ (A * A + 1)) ≤ n * (n * (n : ℝ) ^ (A * A + 1)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        nlinarith
      linarith
    have hcardpos : (0 : ℝ) < Fintype.card
        ((Bool × Bool × Fin m × Fin n × (Fin (A * A + 1) → Fin n)) ⊕ Fin n) := by
      have h0 : 0 < Fintype.card
          ((Bool × Bool × Fin m × Fin n × (Fin (A * A + 1) → Fin n)) ⊕ Fin n) :=
        Fintype.card_pos_iff.2 ⟨Sum.inr ⟨0, hn⟩⟩
      exact_mod_cast h0
    have h1 := Real.log_le_log hcardpos hcard
    have h2 : (m : ℝ) * (Real.sqrt n * (c / n)) ^ 2 ≤ c ^ 2 := by
      rw [hlb, div_pow, Real.sq_sqrt hn'.le]
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      calc (m : ℝ) * (c ^ 2 / n) ≤ n * (c ^ 2 / n) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = c ^ 2 := by field_simp
    have h3 : θ 0 = r := by simp [hθ]
    rw [h3]
    linarith
  · -- one step
    rintro t ht φ ⟨hinj, hpos⟩ hgrow
    obtain ⟨hθ0, hθt⟩ := hθτ t ht
    have hθstep : θ (t + 1) - θ t = c / n * θ t := by simp only [hθ]; ring
    have hKθ : K * θ t ≤ 1 / 2 := by
      calc K * θ t ≤ K * τ := mul_le_mul_of_nonneg_left hθt hKpos.le
        _ = e / 2 := by rw [hτ]; field_simp
        _ ≤ 1 / 2 := by linarith
    have hτe : τ ≤ e := by
      rw [hτ, div_le_iff₀ (by positivity)]; nlinarith
    have hZt : ∀ y, Z t y φ ≤ 1 - e := by
      intro y
      have h1 : Z t y φ - Z 0 y φ₀ ≤ θ t := hgrow (Sum.inr y)
      linarith [hZ0 y]
    have hf : ∀ y, e ≤ (1 - ∑ i ∈ range t, p i φ y) - p t φ y := by
      intro y
      have h1 := hZlow t ht y φ
      rw [Finset.sum_range_succ] at h1
      linarith [hZt y]
    have hW00 : ∀ y, W 0 φ₀ y = 1 := by intro y; simp [hW, hFr]
    -- control of every test function
    have hM : ∀ b, ∀ t' (ht' : t' < m), ∀ x ψ, |∑ y, G b t' x ψ y * (W t φ y - 1)| ≤ θ t := by
      intro b t' ht' x ψ
      obtain ⟨v, hv⟩ := hdec t' ψ
      rw [← hGdep b t' ht' x _ _ hv]
      have h0 : ∀ s, F 0 (Sum.inl (s, b, ⟨t', ht'⟩, x, v)) φ₀ = 0 := by
        intro s
        simp only [hF, hW00]
        simp
      have h1 := hgrow (Sum.inl (true, b, ⟨t', ht'⟩, x, v))
      have h2 := hgrow (Sum.inl (false, b, ⟨t', ht'⟩, x, v))
      rw [h0, sub_zero] at h1 h2
      simp only [hF, if_true, one_mul] at h1
      simp only [hF, Bool.false_eq_true, if_false, neg_mul, one_mul] at h2
      rw [abs_le]
      constructor <;> linarith
    have hNb : |∑ y, p t φ y * (W t φ y - 1)| ≤ K * θ t := by
      have h1 := hM true t ht ⟨0, hn⟩ φ
      have h2 : ∑ y, p t φ y * (W t φ y - 1)
          = K * ∑ y, G true t ⟨0, hn⟩ φ y * (W t φ y - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [hG, if_true]
        field_simp
      rw [h2, abs_mul, abs_of_pos hKpos]
      exact mul_le_mul_of_nonneg_left h1 hKpos.le
    have hpup : ∀ i ≤ t, ∀ z, p i (Function.update φ t z) = p i φ := by
      intro i hi z
      refine hU i _ _ fun j _ hj => ?_
      rw [Function.update_of_ne]; omega
    have hFrup : ∀ z y, y ∈ Fr (t + 1) (Function.update φ t z) ↔ y ∈ Fr t φ ∧ y ≠ z := by
      intro z y
      simp only [hFr, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range, not_exists, not_and]
      constructor
      · intro h
        refine ⟨fun i hi hy => ?_, fun hy => ?_⟩
        · exact h i (by omega) (by rw [Function.update_of_ne (by omega)]; exact hy)
        · exact h t (by omega) (by simp [hy])
      · rintro ⟨h1, h2⟩ i hi hy
        by_cases hit : i = t
        · subst hit; rw [Function.update_self] at hy; exact h2 hy.symm
        · rw [Function.update_of_ne hit] at hy; exact h1 i (by omega) hy
    obtain ⟨π, hπ0, hπ1, hπF, hπh, hπg⟩ := h2_weights hn K e (K * θ t) hK he hKθ (p t φ)
      (fun y => 1 - ∑ i ∈ range t, p i φ y) (Fr t φ) (hp0 t φ) (hp1 t φ) (hpK t φ) hf
      (W t φ) (fun y => rfl) (fun z y => W (t + 1) (Function.update φ t z) y)
      (by
        intro z _ y
        simp only [hW, hFrup]
        have : ∑ i ∈ range (t + 1), p i (Function.update φ t z) y
            = ∑ i ∈ range t, p i φ y + p t φ y := by
          rw [Finset.sum_range_succ, hpup t le_rfl]
          congr 1
          exact Finset.sum_congr rfl fun i hi => by
            rw [hpup i (Finset.mem_range.1 hi).le]
        rw [this, sub_sub])
      hNb
    refine ⟨π, hπ0, hπ1, ?_, ?_⟩
    · -- the invariant
      intro z hz
      obtain ⟨hzF, hzp⟩ := hπF z hz
      have hzF' : ∀ i < t, φ i ≠ z := by
        simpa [hFr] using hzF
      constructor
      · intro i hi j hj hij
        have hi' : i < t + 1 := by simpa using hi
        have hj' : j < t + 1 := by simpa using hj
        by_cases hit : i = t
        · by_cases hjt : j = t
          · rw [hit, hjt]
          · rw [hit, Function.update_self, Function.update_of_ne hjt] at hij
            exact absurd hij.symm (hzF' j (by omega))
        · by_cases hjt : j = t
          · rw [hjt, Function.update_self, Function.update_of_ne hit] at hij
            exact absurd hij (hzF' i (by omega))
          · rw [Function.update_of_ne hjt, Function.update_of_ne hit] at hij
            exact hinj (by simp; omega) (by simp; omega) hij
      · intro i hi
        rw [hpup i (by omega)]
        by_cases hit : i = t
        · subst hit; rw [Function.update_self]; exact hzp
        · rw [Function.update_of_ne hit]; exact hpos i (by omega)
    · rw [hθstep]
      rintro (⟨s, b, t', x, v⟩ | x)
      · obtain ⟨h1, h2⟩ := hπh (G b t' x (dec t' v)) (hGb b t' t'.2 x _)
        have hs1 : |(if s then (1 : ℝ) else -1)| = 1 := by cases s <;> simp
        refine ⟨fun z hz => ?_, ?_⟩
        · simp only [hF]
          rw [← mul_sub, abs_mul, hs1, one_mul]
          exact (h1 z hz).trans (div_le_div_of_nonneg_right hc1 hn'.le)
        · simp only [hF]
          have e1 : ∀ z, π z * ((if s then (1 : ℝ) else -1) * ∑ y, G b t' x (dec t' v) y *
              (W (t + 1) (Function.update φ t z) y - 1) - (if s then (1 : ℝ) else -1) *
              ∑ y, G b t' x (dec t' v) y * (W t φ y - 1))
              = (if s then (1 : ℝ) else -1) * (π z * (∑ y, G b t' x (dec t' v) y *
              (W (t + 1) (Function.update φ t z) y - 1) -
              ∑ y, G b t' x (dec t' v) y * (W t φ y - 1))) := by intro z; ring
          simp only [e1]
          rw [← Finset.mul_sum]
          refine (le_abs_self _).trans ?_
          rw [abs_mul, hs1, one_mul]
          refine h2.trans ?_
          calc 2 * K * (K * θ t) / e ^ 2 / n = 2 * K ^ 2 / e ^ 2 * (θ t / n) := by ring
            _ ≤ c * (θ t / n) := mul_le_mul_of_nonneg_right hc3 (by positivity)
            _ = _ := by ring
      · refine ⟨fun z _ => ?_, ?_⟩
        · refine (hZinc t ht x φ z).trans ?_
          calc A * (K / n) = A * K / n := by ring
            _ ≤ c / n := div_le_div_of_nonneg_right hc2 hn'.le
        · refine (le_abs_self _).trans ((hπg _ (hZmean t ht x φ)).trans ?_)
          have h1 := hM false t ht x φ
          have h2 : ∑ y, p t φ y * (Z (t + 1) x (Function.update φ t y) - Z t x φ) * (W t φ y - 1)
              = A * K ^ 2 / n * ∑ y, G false t x φ y * (W t φ y - 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            simp only [hG, Bool.false_eq_true, if_false]
            have : (A : ℝ) * K ^ 2 / n ≠ 0 := by positivity
            field_simp
          rw [h2, abs_mul, abs_of_nonneg (by positivity)]
          calc 2 * (A * K ^ 2 / n * |∑ y, G false t x φ y * (W t φ y - 1)|)
              ≤ 2 * (A * K ^ 2 / n * θ t) := by gcongr
            _ = 2 * A * K ^ 2 * (θ t / n) := by ring
            _ ≤ c * (θ t / n) := mul_le_mul_of_nonneg_right hc4 (by positivity)
            _ = _ := by ring

theorem h2_reach_aux (R : ℕ → ℕ → Prop) (s : ℕ → ℕ) (B : ℕ) (hs : ∀ i j, R i j → s j < s i)
    (S : ℕ → Finset ℕ) (hS : ∀ i j, R i j → j ∈ S i) (hB : ∀ i, (S i).card ≤ B) :
    ∀ k i, s i < k → ∃ T : Finset ℕ, (∀ j, Relation.ReflTransGen R i j → j ∈ T) ∧
      T.card ≤ (B + 1) ^ k := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    have h1 : ∀ j, ∃ T : Finset ℕ, (R i j → ∀ l, Relation.ReflTransGen R j l → l ∈ T) ∧
        T.card ≤ (B + 1) ^ k := by
      intro j
      by_cases hj : R i j
      · obtain ⟨T, hT, hc⟩ := ih j (by have := hs i j hj; omega)
        exact ⟨T, fun _ => hT, hc⟩
      · exact ⟨∅, fun h => absurd h hj, by simp⟩
    choose T hT hTc using h1
    refine ⟨insert i ((S i).biUnion T), ?_, ?_⟩
    · intro j hj
      rcases Relation.ReflTransGen.cases_head hj with h | ⟨l, hl, hlj⟩
      · rw [← h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨l, hS i l hl, hT l hl j hlj⟩)
    · have h2 : ((S i).biUnion T).card ≤ B * (B + 1) ^ k :=
        (Finset.card_biUnion_le_card_mul _ _ _ fun l _ => hTc l).trans
          (Nat.mul_le_mul_right _ (hB i))
      have h3 : 1 ≤ (B + 1) ^ k := Nat.one_le_pow _ _ (by omega)
      calc _ ≤ ((S i).biUnion T).card + 1 := Finset.card_insert_le _ _
        _ ≤ B * (B + 1) ^ k + (B + 1) ^ k := by omega
        _ = (B + 1) ^ (k + 1) := by ring

/-- descendants: each `i` has at most `B` successors, collected in `S i` -/
theorem h2_reach_out (R : ℕ → ℕ → Prop) (s : ℕ → ℕ) (K B : ℕ) (hK : ∀ i, s i < K)
    (hs : ∀ i j, R i j → s j < s i) (S : ℕ → Finset ℕ) (hS : ∀ i j, R i j → j ∈ S i)
    (hB : ∀ i, (S i).card ≤ B) (i : ℕ) :
    ∃ T : Finset ℕ, (∀ j, j ∈ T ↔ Relation.ReflTransGen R i j) ∧ T.card ≤ (B + 1) ^ K := by
  obtain ⟨T, hT, hc⟩ := h2_reach_aux R s B hs S hS hB K i (hK i)
  refine ⟨T.filter fun j => Relation.ReflTransGen R i j, fun j => ?_,
    (Finset.card_filter_le _ _).trans hc⟩
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hT j h, h⟩⟩

/-- ancestors: each `j` has at most `B` predecessors, collected in `S j` -/
theorem h2_reach_in (R : ℕ → ℕ → Prop) (s : ℕ → ℕ) (K B : ℕ) (hK : ∀ i, s i < K)
    (hs : ∀ i j, R i j → s j < s i) (S : ℕ → Finset ℕ) (hS : ∀ i j, R i j → i ∈ S j)
    (hB : ∀ j, (S j).card ≤ B) (j : ℕ) :
    ∃ T : Finset ℕ, (∀ i, i ∈ T ↔ Relation.ReflTransGen R i j) ∧ T.card ≤ (B + 1) ^ K := by
  have hK0 := hK
  obtain ⟨T, hT, hc⟩ := h2_reach_out (fun a b => R b a) (fun i => K - 1 - s i) K B
    (fun i => by have := hK i; omega)
    (fun a b hab => by have := hs b a hab; have := hK a; have := hK b; omega)
    S (fun a b hab => hS b a hab) hB j
  refine ⟨T, fun i => ?_, hc⟩
  rw [hT]
  exact Relation.reflTransGen_swap


section h3loads
variable {X : Type} [Fintype X]

lemma h3_cE_mono (p : ℕ → (ℕ → X) → X → ℝ) (hp : ∀ i φ x, 0 ≤ p i φ x) (l : List ℕ) :
    ∀ (Ψ Ψ' : (ℕ → X) → ℝ) (φ : ℕ → X), (∀ φ, Ψ φ ≤ Ψ' φ) → cE p l Ψ φ ≤ cE p l Ψ' φ := by
  induction l with
  | nil => intro Ψ Ψ' φ h; exact h φ
  | cons i l ih =>
    intro Ψ Ψ' φ h
    simp only [cE]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _ _ _ h) (hp _ _ _)

lemma h3_cE_const (p : ℕ → (ℕ → X) → X → ℝ) (hp : ∀ i φ, ∑ x, p i φ x = 1) (l : List ℕ) (c : ℝ) :
    ∀ (φ : ℕ → X), cE p l (fun _ => c) φ = c := by
  induction l with
  | nil => intro φ; rfl
  | cons i l ih =>
    intro φ
    simp only [cE, ih]
    rw [← Finset.sum_mul, hp, one_mul]

lemma h3_cE_sum (p : ℕ → (ℕ → X) → X → ℝ) {κ : Type} (s : Finset κ) (l : List ℕ) :
    ∀ (Ψ : κ → (ℕ → X) → ℝ) (φ : ℕ → X),
      cE p l (fun φ => ∑ a ∈ s, Ψ a φ) φ = ∑ a ∈ s, cE p l (Ψ a) φ := by
  induction l with
  | nil => intro Ψ φ; rfl
  | cons i l ih =>
    intro Ψ φ
    simp only [cE, ih, Finset.mul_sum]
    rw [Finset.sum_comm]

lemma h3_cE_cont {W : Type} [TopologicalSpace W] (p : W → ℕ → (ℕ → X) → X → ℝ)
    (hp : ∀ i φ x, Continuous fun w => p w i φ x) (l : List ℕ) :
    ∀ (Ψ : W → (ℕ → X) → ℝ) (φ : ℕ → X), (∀ φ, Continuous fun w => Ψ w φ) →
      Continuous fun w => cE (p w) l (Ψ w) φ := by
  induction l with
  | nil => intro Ψ φ h; exact h φ
  | cons i l ih =>
    intro Ψ φ h
    simp only [cE]
    exact continuous_finsetSum _ fun y _ => (hp i φ y).mul (ih _ _ h)

lemma h3_ker_nonneg (C : ℕ → (ℕ → X) → Finset X) (w : X → ℝ) (i : ℕ) (φ : ℕ → X) (x : X) :
    0 ≤ ker C w i φ x := by
  unfold ker
  split_ifs
  · exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  · exact le_rfl

lemma h3_ker_sum (C : ℕ → (ℕ → X) → Finset X) (w : X → ℝ) (i : ℕ) (φ : ℕ → X)
    (h : (C i φ).Nonempty) : ∑ x, ker C w i φ x = 1 := by
  unfold ker
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ => Real.exp_pos _) h).ne'

lemma h3_ker_cont (C : ℕ → (ℕ → X) → Finset X) (i : ℕ) (φ : ℕ → X) (x : X)
    (h : (C i φ).Nonempty) : Continuous fun w : X → ℝ => ker C w i φ x := by
  unfold ker
  split_ifs
  · refine Continuous.div ?_ ?_ fun w => (Finset.sum_pos (fun _ _ => Real.exp_pos _) h).ne'
    · exact Real.continuous_exp.comp (continuous_apply x).neg
    · exact continuous_finsetSum _ fun y _ => Real.continuous_exp.comp (continuous_apply y).neg
  · exact continuous_const

/-- pointwise upper bound -/
lemma h3_ker_le [DecidableEq X] (C : ℕ → (ℕ → X) → Finset X) (w : X → ℝ) (i : ℕ) (φ : ℕ → X) (x : X)
    (A : Finset X) (a g κ : ℝ) (hκ : 0 < κ) (hA : ∀ y ∈ A, w y ≤ a) (hx : a + g ≤ w x)
    (hc : κ ≤ ((A ∩ C i φ).card : ℝ)) : ker C w i φ x ≤ Real.exp (-g) / κ := by
  unfold ker
  split_ifs
  · have h1 : κ * Real.exp (-a) ≤ ∑ y ∈ C i φ, Real.exp (- w y) := by
      calc κ * Real.exp (-a) ≤ ((A ∩ C i φ).card : ℝ) * Real.exp (-a) :=
            mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
        _ = ∑ y ∈ A ∩ C i φ, Real.exp (-a) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ A ∩ C i φ, Real.exp (- w y) := Finset.sum_le_sum fun y hy =>
            Real.exp_le_exp.2 (neg_le_neg (hA y (Finset.mem_inter.1 hy).1))
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun _ _ _ => (Real.exp_pos _).le
    have h2 : 0 < κ * Real.exp (-a) := mul_pos hκ (Real.exp_pos _)
    rw [div_le_div_iff₀ (h2.trans_le h1) hκ]
    calc Real.exp (- w x) * κ ≤ Real.exp (-g + -a) * κ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hκ.le
      _ = Real.exp (-g) * (κ * Real.exp (-a)) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  · exact div_nonneg (Real.exp_pos _).le hκ.le

end h3loads

lemma h3_num (D j : ℝ) (γ ε α δ q κ : ℝ) (hD : 2 ≤ D) (hj : 0 ≤ j) (hγ : 0 < γ)
    (hγ' : γ ≤ 1 / (2 * D)) (hε : 0 < ε) (hq : q = 1 / D - γ)
    (hκ : κ = ε * γ / 4) (hα : 2 * ε ≤ α) (hδ0 : 0 ≤ δ) (hδ : δ ≤ γ / 8)
    (h : α < (j + 1) * q + κ) :
    α + γ * ε ≤ ((j + 1) / D - γ / (8 * D)) * (1 - δ) := by
  have hD0 : 0 < D := by linarith
  have hγ4 : γ ≤ 1 / 4 := hγ'.trans (by
    apply one_div_le_one_div_of_le <;> linarith)
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / D := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hDu : D * u = 1 := by rw [hu]; field_simp
  have e1 : (j + 1) / D = (j + 1) * u := by rw [hu]; ring
  have e2 : γ / (8 * D) = γ / 8 * u := by rw [hu]; field_simp
  rw [e1, e2]
  obtain ⟨s, hs⟩ : ∃ s, s = (j + 1) * u := ⟨_, rfl⟩
  have hs1 : (j + 1) = s * D := by rw [hs, mul_assoc, mul_comm u D, hDu, mul_one]
  have hsu : u ≤ s := by rw [hs]; nlinarith
  have hs0 : 0 < s := by linarith
  have h1 : α - κ < s - (j + 1) * γ := by
    rw [hs, hu]; rw [hq] at h; linarith
  have h2 : 2 * s * γ ≤ (j + 1) * γ := by
    rw [hs1]; nlinarith [mul_pos hs0 hγ]
  have h3 : ε ≤ s := by
    have : κ ≤ ε / 4 := by rw [hκ]; nlinarith
    have : 0 ≤ (j + 1) * γ := by positivity
    linarith
  rw [← hs]
  have h4 : s * (1 - γ / 8) * (1 - γ / 8) ≤ (s - γ / 8 * u) * (1 - δ) := by
    apply mul_le_mul _ (by linarith) (by linarith) _
    · nlinarith
    · nlinarith
  refine le_trans ?_ h4
  have h5 : γ * ε ≤ γ * s := mul_le_mul_of_nonneg_left h3 hγ.le
  have h6 : 0 ≤ s * γ * γ := by positivity
  nlinarith

set_option maxHeartbeats 4000000 in
theorem loads (Δ : ℕ) (hΔ : 0 < Δ) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / (2 * ((Δ : ℝ) + 1))) :
    ∃ β : ℝ, 0 < β ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∃ M : ℝ, 0 ≤ M ∧
    ∀ n : ℕ, 0 < n → ∀ (m : ℕ) (Y : Finset (Fin n)) (C : ℕ → (ℕ → Fin n) → Finset (Fin n))
      (r : ℕ → ℕ) (φ₀ : ℕ → Fin n),
      (∀ i, r i ≤ Δ) → (∀ i φ, C i φ ⊆ Y) →
      (∀ i φ, ((Y \ C i φ).card : ℝ) ≤ r i * (1 / ((Δ : ℝ) + 1) - γ) * n) →
      ((m : ℝ) + 4 * ε * n ≤ Y.card) →
      (∀ j : ℕ, j ≤ Δ → (((j : ℝ) + 1) / (Δ + 1) - β) * n ≤
        (((range m).filter fun i => r i ≤ j).card : ℝ)) →
      ∃ w : Fin n → ℝ, (∀ x, 0 ≤ w x ∧ w x ≤ M) ∧
        ∀ x, cE (ker C w) (List.range m) (fun φ => ∑ i ∈ range m, ker C w i φ x) φ₀ ≤ 1 - ε := by
  have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (Δ : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hD] at hγ' ⊢
  have hD2 : 2 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have hγ4 : γ ≤ 1 / 4 := hγ'.trans (by apply one_div_le_one_div_of_le <;> linarith)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 / D - γ := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    have : 1 / (2 * D) = 1 / D / 2 := by field_simp
    have : 0 < 1 / D := by positivity
    rw [hq]; linarith
  have hDq : (Δ : ℝ) * q = 1 - 1 / D - Δ * γ := by
    have : (Δ : ℝ) = D - 1 := by linarith
    rw [hq, this]; field_simp
  rw [← hq]
  have hβ0 : 0 < γ / (8 * D) := by positivity
  have hβ1 : γ / (8 * D) < 1 / D := by
    rw [div_lt_div_iff₀ (by positivity) hD0]; nlinarith
  refine ⟨γ / (8 * D), hβ0, fun ε hε hε4 => ?_⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ε * γ / 4 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 8 / (κ * γ) := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Real.exp (-g) / κ := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ γ / 8 := by
    rw [hδ, div_le_iff₀ hκ0, Real.exp_neg]
    have h1 : g ≤ Real.exp g := by linarith [Real.add_one_le_exp g]
    calc (Real.exp g)⁻¹ ≤ g⁻¹ := inv_anti₀ hg0 h1
      _ = γ / 8 * κ := by rw [hg]; field_simp
  obtain ⟨I, hI⟩ := exists_nat_gt (1 / (γ * ε))
  have hI' : 1 < I * (γ * ε) := by rwa [div_lt_iff₀ (by positivity)] at hI
  refine ⟨(I + 2) * g, by positivity, ?_⟩
  intro n hn m Y C r φ₀ hr hCY hC hY hcount
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (I + 2) * g := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  rw [← hM]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hYn : (Y.card : ℝ) ≤ n := by
    have := Finset.card_le_univ Y
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hmn : (m : ℝ) ≤ n := by
    have : 0 ≤ 4 * ε * n := by positivity
    linarith
  have hmβ : (1 - γ / (8 * D)) * n ≤ m := by
    have h1 := hcount Δ le_rfl
    have h2 : ((Δ : ℝ) + 1) / (Δ + 1) = 1 := div_self (by linarith)
    rw [hD, h2, ← hD] at h1
    refine h1.trans ?_
    have := Finset.card_filter_le (range m) (fun i => r i ≤ Δ)
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hsub : ∀ (A : Finset (Fin n)) i φ, A ⊆ Y → (A.card : ℝ) - r i * q * n ≤ ((A ∩ C i φ).card : ℝ) := by
    intro A i φ hA
    have h1 : A.card ≤ (A ∩ C i φ).card + (Y \ C i φ).card := by
      rw [← Finset.card_inter_add_card_sdiff A (C i φ)]
      exact Nat.add_le_add_left (Finset.card_le_card (Finset.sdiff_subset_sdiff hA le_rfl)) _
    have h2 : (A.card : ℝ) ≤ (A ∩ C i φ).card + (Y \ C i φ).card := by exact_mod_cast h1
    linarith [hC i φ]
  have hrq : ∀ i, (r i : ℝ) * q * n ≤ Δ * q * n := by
    intro i
    have : (r i : ℝ) ≤ Δ := by exact_mod_cast hr i
    gcongr
  have hCne : ∀ i φ, (C i φ).Nonempty := by
    intro i φ
    have h1 := hsub Y i φ le_rfl
    have h2 := hrq i
    have h3 : 0 < ((Y ∩ C i φ).card : ℝ) := by
      have h4 : (Δ : ℝ) * q * n ≤ (1 - 1 / D) * n := by
        have : 0 ≤ (Δ : ℝ) * γ := by positivity
        rw [hDq]; exact mul_le_mul_of_nonneg_right (by linarith) hn0.le
      have h5 : γ / (8 * D) * n < 1 / D * n := by gcongr
      have : 0 < 4 * ε * n := by positivity
      linarith
    have h4 : (Y ∩ C i φ).Nonempty := Finset.card_pos.1 (by exact_mod_cast h3)
    exact h4.mono Finset.inter_subset_right
  -- loads
  obtain ⟨L, hL⟩ : ∃ L : (Fin n → ℝ) → Fin n → ℝ, L = fun w x =>
    cE (ker C w) (List.range m) (fun φ => ∑ i ∈ range m, ker C w i φ x) φ₀ := ⟨_, rfl⟩
  have hLc : ∀ x, Continuous fun w => L w x := by
    intro x
    rw [hL]
    exact h3_cE_cont (fun w => ker C w) (fun i φ x => h3_ker_cont C i φ x (hCne i φ)) _
      (fun w φ => ∑ i ∈ range m, ker C w i φ x) φ₀
      fun φ => continuous_finsetSum _ fun i _ => h3_ker_cont C i φ x (hCne i φ)
  have hker1 : ∀ w i φ, ∑ x, ker C w i φ x = 1 := fun w i φ => h3_ker_sum C w i φ (hCne i φ)
  obtain ⟨w, hw, hfix⟩ := brouwer_cube M hM0 (fun w x => max 0 (min M (w x + L w x - (1 - ε))))
    (continuous_pi fun x => continuous_const.max (continuous_const.min
      (((continuous_apply x).add (hLc x)).sub continuous_const)))
    (fun w _ x => ⟨le_max_left _ _, max_le hM0 (min_le_left _ _)⟩)
  have hfix' : ∀ x, max 0 (min M (w x + L w x - (1 - ε))) = w x := fun x => congrFun hfix x
  have hlo : ∀ x, w x < M → L w x ≤ 1 - ε := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have h1 := hfix' x
    have h2 : w x < min M (w x + L w x - (1 - ε)) := lt_min hx (by linarith)
    have h3 := le_max_right 0 (min M (w x + L w x - (1 - ε)))
    linarith
  have hhi : ∀ x, 0 < w x → 1 - ε ≤ L w x := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have h1 := hfix' x
    have h2 : max 0 (min M (w x + L w x - (1 - ε))) < w x :=
      max_lt hx ((min_le_right _ _).trans_lt (by linarith))
    linarith
  refine ⟨w, hw, ?_⟩
  have hgoal : ∀ x, L w x ≤ 1 - ε := by
    have hsum : ∀ B : Finset (Fin n), ∑ x ∈ B, L w x =
        cE (ker C w) (List.range m) (fun φ => ∑ x ∈ B, ∑ i ∈ range m, ker C w i φ x) φ₀ := by
      intro B
      rw [h3_cE_sum, hL]
    have hL0 : ∀ x, 0 ≤ L w x := by
      intro x
      rw [hL]
      have := h3_cE_mono (ker C w) (h3_ker_nonneg C w) (List.range m) (fun _ => 0)
        (fun φ => ∑ i ∈ range m, ker C w i φ x) φ₀
        (fun φ => Finset.sum_nonneg fun i _ => h3_ker_nonneg C w i φ x)
      rwa [h3_cE_const _ (hker1 w)] at this
    have hker0 : ∀ i φ x, x ∉ Y → ker C w i φ x = 0 := by
      intro i φ x hx
      unfold ker
      rw [if_neg fun h => hx (hCY i φ h)]
    have hkerY : ∀ i φ, ∑ x ∈ Y, ker C w i φ x = 1 := by
      intro i φ
      rw [← hker1 w i φ]
      exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hker0 i φ x hx
    have hLm : ∑ x ∈ Y, L w x = m := by
      rw [hsum]
      have : (fun φ => ∑ x ∈ Y, ∑ i ∈ range m, ker C w i φ x) = fun _ => (m : ℝ) := by
        funext φ
        rw [Finset.sum_comm]
        simp [hkerY]
      rw [this, h3_cE_const _ (hker1 w)]
    obtain ⟨A, hA⟩ : ∃ A : ℕ → Finset (Fin n), A = fun i : ℕ => Y.filter fun x => w x ≤ i * g :=
      ⟨_, rfl⟩
    have hAY : ∀ i, A i ⊆ Y := fun i => by rw [hA]; exact Finset.filter_subset _ _
    have hAw : ∀ i, ∀ y ∈ A i, w y ≤ i * g := fun i y hy => by
      rw [hA] at hy; exact (Finset.mem_filter.1 hy).2
    have hAn : ∀ i, w = w ∧ ∀ y ∈ Y, y ∉ A i → i * g < w y := fun i => ⟨rfl, fun y hy hyA => by
      by_contra hcon
      push Not at hcon
      exact hyA (by rw [hA]; exact Finset.mem_filter.2 ⟨hy, hcon⟩)⟩
    have hbase : 2 * ε * n ≤ (A 0).card := by
      have h1 : ∑ x ∈ Y, L w x = ∑ x ∈ Y \ A 0, L w x + ∑ x ∈ A 0, L w x :=
        (Finset.sum_sdiff (hAY 0)).symm
      have h2 : ((Y \ A 0).card : ℝ) * (1 - ε) ≤ ∑ x ∈ Y \ A 0, L w x := by
        rw [← nsmul_eq_mul]
        apply Finset.card_nsmul_le_sum
        intro x hx
        apply hhi
        have := (hAn 0).2 x (Finset.mem_sdiff.1 hx).1 (Finset.mem_sdiff.1 hx).2
        simpa using this
      have h3 : 0 ≤ ∑ x ∈ A 0, L w x := Finset.sum_nonneg fun x _ => hL0 x
      have h4 : ((Y \ A 0).card : ℝ) = Y.card - (A 0).card := by
        rw [Finset.card_sdiff_of_subset (hAY 0), Nat.cast_sub (Finset.card_le_card (hAY 0))]
      rw [h4] at h2
      have h5 : 0 ≤ ((A 0).card : ℝ) * ε := by positivity
      have h6 : ((m : ℝ) + 4 * ε * n) * (1 - ε) ≤ Y.card * (1 - ε) :=
        mul_le_mul_of_nonneg_right hY (by linarith)
      have h7 : ε * m ≤ ε * n := mul_le_mul_of_nonneg_left hmn hε.le
      have h8 : ε * (ε * n) ≤ 1 / 4 * (ε * n) := mul_le_mul_of_nonneg_right hε4 (by positivity)
      nlinarith
    have hmonoA : ∀ i, ((A 0).card : ℝ) ≤ (A i).card := by
      intro i
      have : A 0 ⊆ A i := by
        rw [hA]
        intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        refine ⟨hx.1, hx.2.trans ?_⟩
        have : (0 : ℝ) ≤ i * g := by positivity
        simpa using this
      exact_mod_cast Finset.card_le_card this
    have hstep : ∀ i : ℕ, i ≤ I → ((A i).card : ℝ) < (Δ * q + κ) * n →
        (A i).card + γ * ε * n ≤ ((A (i + 1)).card : ℝ) := by
      intro i hi hlt
      obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (A i).card / n := ⟨_, rfl⟩
      have hαn : ((A i).card : ℝ) = α * n := by rw [hα]; field_simp
      have hα2 : 2 * ε ≤ α := by
        rw [hα, le_div_iff₀ hn0]; exact hbase.trans (hmonoA i)
      have hακ : 0 ≤ (α - κ) / q := by
        apply div_nonneg _ hq0.le
        have : κ ≤ ε := by rw [hκ]; nlinarith
        linarith
      obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌊(α - κ) / q⌋₊ := ⟨_, rfl⟩
      have hj1 : (j : ℝ) * q + κ ≤ α := by
        have := Nat.floor_le hακ
        rw [← hj, le_div_iff₀ hq0] at this
        linarith
      have hj2 : α < (j + 1) * q + κ := by
        have := Nat.lt_floor_add_one ((α - κ) / q)
        rw [← hj, div_lt_iff₀ hq0] at this
        linarith
      have hjΔ : j ≤ Δ := by
        rw [hαn] at hlt
        have h1 : α < Δ * q + κ := lt_of_mul_lt_mul_right hlt hn0.le
        have h2 : (j : ℝ) * q < Δ * q := by linarith
        have h3 : (j : ℝ) < Δ := lt_of_mul_lt_mul_right h2 hq0.le
        exact_mod_cast h3.le
      have hpt : ∀ φ : ℕ → Fin n, (((j : ℝ) + 1) / D - γ / (8 * D)) * n * (1 - δ) ≤
          ∑ x ∈ A (i + 1), ∑ k ∈ range m, ker C w k φ x := by
        intro φ
        rw [Finset.sum_comm]
        have h1 : ∀ k ∈ (range m).filter fun k => r k ≤ j,
            1 - δ ≤ ∑ x ∈ A (i + 1), ker C w k φ x := by
          intro k hk
          have hrk : (r k : ℝ) ≤ j := by exact_mod_cast (Finset.mem_filter.1 hk).2
          have hc : κ * n ≤ ((A i ∩ C k φ).card : ℝ) := by
            have h2 := hsub (A i) k φ (hAY i)
            have h3 : (r k : ℝ) * q * n ≤ j * q * n := by gcongr
            have h4 : ((j : ℝ) * q + κ) * n ≤ α * n := by gcongr
            rw [hαn] at h2
            linarith
          have h2 : ∑ x ∈ Y \ A (i + 1), ker C w k φ x ≤ δ := by
            calc ∑ x ∈ Y \ A (i + 1), ker C w k φ x
                ≤ ∑ x ∈ Y \ A (i + 1), Real.exp (-g) / (κ * n) := by
                  apply Finset.sum_le_sum
                  intro x hx
                  apply h3_ker_le C w k φ x (A i) (i * g) g (κ * n) (by positivity) (hAw i) _ hc
                  have := (hAn (i + 1)).2 x (Finset.mem_sdiff.1 hx).1 (Finset.mem_sdiff.1 hx).2
                  push_cast at this
                  linarith
              _ = ((Y \ A (i + 1)).card : ℝ) * (Real.exp (-g) / (κ * n)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ n * (Real.exp (-g) / (κ * n)) := by
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  refine le_trans ?_ hYn
                  exact_mod_cast Finset.card_le_card Finset.sdiff_subset
              _ = δ := by rw [hδ]; field_simp
          have h3 := Finset.sum_sdiff (f := fun x => ker C w k φ x) (hAY (i + 1))
          rw [hkerY k φ] at h3
          linarith
        have h2 := Finset.card_nsmul_le_sum _ _ _ h1
        rw [nsmul_eq_mul] at h2
        have h3 := hcount j hjΔ
        calc _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by linarith)
          _ ≤ _ := h2
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun k _ _ => Finset.sum_nonneg fun x _ => h3_ker_nonneg C w k φ x
      have hS : (((j : ℝ) + 1) / D - γ / (8 * D)) * n * (1 - δ) ≤ ∑ x ∈ A (i + 1), L w x := by
        rw [hsum]
        have := h3_cE_mono (ker C w) (h3_ker_nonneg C w) (List.range m)
          (fun _ => (((j : ℝ) + 1) / D - γ / (8 * D)) * n * (1 - δ)) _ φ₀ hpt
        rwa [h3_cE_const _ (hker1 w)] at this
      have hS2 : ∑ x ∈ A (i + 1), L w x ≤ ((A (i + 1)).card : ℝ) := by
        have := Finset.sum_le_card_nsmul (A (i + 1)) (L w) 1 (by
          intro x hx
          refine (hlo x ?_).trans (by linarith)
          have h1 := hAw _ x hx
          have h2 : (((i + 1 : ℕ) : ℝ)) * g < M := by
            rw [hM]
            apply mul_lt_mul_of_pos_right _ hg0
            have : (i : ℝ) ≤ I := by exact_mod_cast hi
            push_cast; linarith
          linarith)
        simpa using this
      have hnum := h3_num D j γ ε α δ q κ hD2 (Nat.cast_nonneg _) hγ hγ' hε hq hκ hα2 hδ0 hδ1 hj2
      have hnum' := mul_le_mul_of_nonneg_right hnum hn0.le
      rw [hαn]
      linarith
    have hbig : ∃ i : ℕ, i ≤ I ∧ (Δ * q + κ) * n ≤ ((A i).card : ℝ) := by
      by_contra hcon
      push Not at hcon
      have h1 : ∀ i : ℕ, i ≤ I → (i : ℝ) * (γ * ε) * n ≤ (A i).card := by
        intro i
        induction i with
        | zero => intro _; simp
        | succ i ih =>
          intro hi
          have h2 := ih (by omega)
          have h3 := hstep i (by omega) (hcon i (by omega))
          push_cast
          linarith
      have h2 := h1 I le_rfl
      have h3 : ((A I).card : ℝ) ≤ n :=
        le_trans (by exact_mod_cast Finset.card_le_card (hAY I)) hYn
      have h4 : 1 * (n : ℝ) < I * (γ * ε) * n := by gcongr
      linarith
    obtain ⟨i, hi, hAi⟩ := hbig
    intro x
    rcases lt_or_ge (w x) M with hx | hx
    · exact hlo x hx
    · have hpt : ∀ φ : ℕ → Fin n, ∑ k ∈ range m, ker C w k φ x ≤ δ := by
        intro φ
        calc ∑ k ∈ range m, ker C w k φ x ≤ ∑ k ∈ range m, Real.exp (-g) / (κ * n) := by
              apply Finset.sum_le_sum
              intro k _
              apply h3_ker_le C w k φ x (A i) (i * g) g (κ * n) (by positivity) (hAw i)
              · refine le_trans ?_ hx
                rw [hM]
                have : (i : ℝ) ≤ I := by exact_mod_cast hi
                nlinarith
              · have h2 := hsub (A i) k φ (hAY i)
                have h3 := hrq k
                linarith
          _ = (m : ℝ) * (Real.exp (-g) / (κ * n)) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
          _ ≤ n * (Real.exp (-g) / (κ * n)) := mul_le_mul_of_nonneg_right hmn (by positivity)
          _ = δ := by rw [hδ]; field_simp
      have h1 := h3_cE_mono (ker C w) (h3_ker_nonneg C w) (List.range m) _ (fun _ => δ) φ₀ hpt
      rw [h3_cE_const _ (hker1 w)] at h1
      have h2 : L w x ≤ δ := by rw [hL]; exact h1
      linarith
  intro x
  have := hgoal x
  rw [hL] at this
  exact this

lemma h3_count {V : Type} [Fintype V] [DecidableEq V] (Inv : List V → (V → V) → Prop) (k : ℝ)
    (hk : 0 ≤ k)
    (h : ∀ x l φ, (x :: l).Nodup → Inv (x :: l) φ →
      ∃ Y : Finset V, k ≤ (Y.card : ℝ) ∧ ∀ y ∈ Y, Inv l (Function.update φ x y)) :
    ∀ (l : List V) (φ : V → V), l.Nodup → Inv l φ →
      ∃ R : Finset (V → V), k ^ l.length ≤ (R.card : ℝ) ∧
        ∀ ψ ∈ R, Inv [] ψ ∧ ∀ x, x ∉ l → ψ x = φ x := by
  intro l
  induction l with
  | nil =>
    intro φ _ hI
    refine ⟨{φ}, by simp, ?_⟩
    intro ψ hψ
    rw [Finset.mem_singleton] at hψ
    subst hψ
    exact ⟨hI, fun _ _ => rfl⟩
  | cons x l ih =>
    intro φ hl hI
    obtain ⟨Y, hY, hYI⟩ := h x l φ hl hI
    have hx : x ∉ l := (List.nodup_cons.1 hl).1
    have hl' : l.Nodup := (List.nodup_cons.1 hl).2
    have h1 : ∀ y, ∃ R : Finset (V → V), y ∈ Y → k ^ l.length ≤ (R.card : ℝ) ∧
        ∀ ψ ∈ R, Inv [] ψ ∧ ∀ z, z ∉ l → ψ z = Function.update φ x y z := by
      intro y
      by_cases hy : y ∈ Y
      · obtain ⟨R, hR⟩ := ih (Function.update φ x y) hl' (hYI y hy)
        exact ⟨R, fun _ => hR⟩
      · exact ⟨∅, fun h => absurd h hy⟩
    choose R hR using h1
    refine ⟨Y.biUnion R, ?_, ?_⟩
    · rw [Finset.card_biUnion]
      · push_cast
        have h2 := Finset.card_nsmul_le_sum Y (fun y => ((R y).card : ℝ)) (k ^ l.length)
          fun y hy => (hR y hy).1
        rw [nsmul_eq_mul] at h2
        refine le_trans ?_ h2
        rw [List.length_cons, pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_right hY (pow_nonneg hk _)
      · intro y hy y' hy' hne
        change Disjoint (R y) (R y')
        rw [Finset.disjoint_left]
        intro ψ h2 h3
        have h4 := ((hR y hy).2 ψ h2).2 x hx
        have h5 := ((hR y' hy').2 ψ h3).2 x hx
        rw [Function.update_self] at h4 h5
        exact hne (h4.symm.trans h5)
    · intro ψ hψ
      obtain ⟨y, hy, hψ⟩ := Finset.mem_biUnion.1 hψ
      obtain ⟨h2, h3⟩ := (hR y hy).2 ψ hψ
      refine ⟨h2, fun z hz => ?_⟩
      rw [List.mem_cons, not_or] at hz
      rw [h3 z hz.2, Function.update_of_ne hz.1]

lemma h3_choose {n Δ : ℕ} (G : SimpleGraph (Fin n)) (q γ : ℝ) (hΔ : 0 < Δ) (hγ : 0 < γ)
    (hq0 : 0 ≤ q) (hq : ((Δ : ℝ) + 1) * q = 1 - (Δ + 1) * γ) (hG : Dns G q)
    (B T : Finset (Fin n)) (hB : (B.card : ℝ) ≤ γ * n) (hT : T.card ≤ Δ + 1) :
    ∃ Y : Finset (Fin n), γ * n ≤ (Y.card : ℝ) ∧ ∀ a ∈ Y, a ∉ B ∧ ∀ z ∈ T, G.Adj z a := by
  refine ⟨univ.filter fun a => a ∉ B ∧ ∀ z ∈ T, G.Adj z a, ?_, fun a ha => (Finset.mem_filter.1 ha).2⟩
  have h1 : (univ : Finset (Fin n)) ⊆ (univ.filter fun a => a ∉ B ∧ ∀ z ∈ T, G.Adj z a) ∪
      (B ∪ T.biUnion fun z => univ.filter fun x => ¬ G.Adj z x) := by
    intro a _
    by_cases h2 : a ∈ B
    · simp [h2]
    · by_cases h3 : ∀ z ∈ T, G.Adj z a
      · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl ⟨h2, h3⟩
      · push Not at h3
        obtain ⟨z, hz, hza⟩ := h3
        refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, hz, ?_⟩))
        simp [hza]
  have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h3 : (((T.biUnion fun z => univ.filter fun x => ¬ G.Adj z x).card : ℕ) : ℝ) ≤
      ((Δ : ℝ) + 1) * q * n := by
    have h4 : (((T.biUnion fun z => univ.filter fun x => ¬ G.Adj z x).card : ℕ) : ℝ) ≤
        ∑ z ∈ T, ((univ.filter fun x => ¬ G.Adj z x).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h5 := Finset.sum_le_card_nsmul T
      (fun z => ((univ.filter fun x => ¬ G.Adj z x).card : ℝ)) (q * n) fun z _ => hG z
    rw [nsmul_eq_mul] at h5
    have h6 : (T.card : ℝ) ≤ (Δ : ℝ) + 1 := by exact_mod_cast hT
    have h7 : (T.card : ℝ) * (q * n) ≤ ((Δ : ℝ) + 1) * (q * n) :=
      mul_le_mul_of_nonneg_right h6 (by positivity)
    linarith
  have h2' : (n : ℝ) ≤ ((univ.filter fun a => a ∉ B ∧ ∀ z ∈ T, G.Adj z a).card : ℝ) +
      ((B.card : ℝ) + ((T.biUnion fun z => univ.filter fun x => ¬ G.Adj z x).card : ℝ)) := by
    exact_mod_cast h2
  rw [hq] at h3
  have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have h8 : 0 ≤ ((Δ : ℝ) - 1) * (γ * n) := mul_nonneg (by linarith) (by positivity)
  nlinarith

lemma h3_PE_ext {n : ℕ} (G H : SimpleGraph (Fin n)) (P : Finset (Fin n)) (ψ : Fin n → Fin n)
    (hP : PE G H P ψ) (x a : Fin n) (hx : x ∉ P) (ha : a ∉ P.image ψ)
    (hadj : ∀ u ∈ P, H.Adj x u → G.Adj (ψ u) a) :
    PE G H (insert x P) (Function.update ψ x a) := by
  have hne : ∀ u ∈ P, Function.update ψ x a u = ψ u := fun u hu =>
    Function.update_of_ne (fun h => hx (by rw [← h]; exact hu)) _ _
  have ha' : ∀ u ∈ P, ψ u ≠ a := fun u hu h => ha (Finset.mem_image.2 ⟨u, hu, h⟩)
  refine ⟨?_, ?_⟩
  · intro u hu w hw huw
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hu) with rfl | hu' <;>
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hw) with h | hw'
    · exact h.symm
    · rw [Function.update_self, hne w hw'] at huw
      exact absurd huw.symm (ha' w hw')
    · subst h
      rw [Function.update_self, hne u hu'] at huw
      exact absurd huw (ha' u hu')
    · rw [hne u hu', hne w hw'] at huw
      exact hP.1 hu' hw' huw
  · intro u hu w hw huw
    rcases Finset.mem_insert.1 hu with rfl | hu' <;>
    rcases Finset.mem_insert.1 hw with h | hw'
    · subst h; exact absurd huw (H.loopless.irrefl _)
    · rw [Function.update_self, hne w hw']
      exact (hadj w hw' huw).symm
    · subst h
      rw [Function.update_self, hne u hu']
      exact hadj u hu' huw.symm
    · rw [hne u hu', hne w hw']
      exact hP.2 u hu' w hw' huw

lemma h3_good {n Δ : ℕ} (G H : SimpleGraph (Fin n)) (q γ : ℝ) (hΔ : 0 < Δ) (hγ : 0 < γ)
    (hq0 : 0 ≤ q) (hq : ((Δ : ℝ) + 1) * q = 1 - (Δ + 1) * γ) (hG : Dns G q) (hH : Sprs H Δ)
    (D : Finset (Fin n)) (φ : Fin n → Fin n) (hPE : PE G H D φ) (v : Fin n)
    (hv : ∀ x, x = v ∨ H.Adj v x → x ∉ D ∧ ∀ u ∈ D, ¬ H.Adj x u)
    (hD : (D.card : ℝ) + Δ + 1 ≤ γ * n) (y : Fin n) (L : Finset (Fin n)) (hL : L.card ≤ Δ) :
    ∃ R : Finset (Fin n → Fin n),
      (γ * n) ^ (insert v (univ.filter fun u => H.Adj v u)).card ≤ (R.card : ℝ) ∧
      ∀ ψ ∈ R, (PE G H (D ∪ insert v (univ.filter fun u => H.Adj v u)) ψ ∧
        ∀ x, x ∉ insert v (univ.filter fun u => H.Adj v u) → ψ x = φ x) ∧
        (∀ z ∈ L, G.Adj z (ψ v)) ∧ ∀ u, H.Adj v u → G.Adj y (ψ u) := by
  obtain ⟨Nv, hNv⟩ : ∃ Nv, Nv = insert v (univ.filter fun u => H.Adj v u) := ⟨_, rfl⟩
  rw [← hNv]
  have hmem : ∀ x, x ∈ Nv ↔ x = v ∨ H.Adj v x := by intro x; rw [hNv]; simp
  have hNvc : Nv.card ≤ Δ + 1 := by
    rw [hNv]; exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hH v) 1)
  have hvN : v ∉ (univ.filter fun u => H.Adj v u) := by simp
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ = v :: (univ.filter fun u => H.Adj v u).toList := ⟨_, rfl⟩
  have hl₀m : ∀ x, x ∈ l₀ ↔ x ∈ Nv := by intro x; rw [hl₀, hmem]; simp
  have hl₀n : l₀.Nodup := by
    rw [hl₀, List.nodup_cons]; exact ⟨by simp, Finset.nodup_toList _⟩
  have hl₀len : l₀.length = Nv.card := by
    rw [hl₀, hNv, Finset.card_insert_of_notMem hvN, List.length_cons, Finset.length_toList]
  have key := h3_count (fun l ψ => v ∉ l.tail ∧ (v ∈ l → ∀ u, H.Adj v u → u ∈ l) ∧
      (∀ x ∈ l, x ∈ Nv) ∧ PE G H (D ∪ Nv.filter fun x => x ∉ l) ψ ∧
      (v ∉ l → ∀ z ∈ L, G.Adj z (ψ v)) ∧ ∀ u, H.Adj v u → u ∉ l → G.Adj y (ψ u))
    (γ * n) (by positivity) ?_ l₀ φ hl₀n ?_
  · obtain ⟨R, hR, hR2⟩ := key
    refine ⟨R, by rwa [← hl₀len], fun ψ hψ => ?_⟩
    obtain ⟨⟨_, _, _, h1, h2, h3⟩, h4⟩ := hR2 ψ hψ
    refine ⟨⟨?_, fun x hx => h4 x (by rwa [hl₀m])⟩, h2 (by simp), fun u hu => h3 u hu (by simp)⟩
    simpa using h1
  · rintro x l ψ hnd ⟨h1, h2, h3, h4, h5, h6⟩
    have hvl : v ∉ l := h1
    have hxl : x ∉ l := (List.nodup_cons.1 hnd).1
    have hxN : x ∈ Nv := h3 x (by simp)
    obtain ⟨P, hP⟩ : ∃ P, P = D ∪ Nv.filter fun z => z ∉ x :: l := ⟨_, rfl⟩
    rw [← hP] at h4
    have hPmem : ∀ z, z ∈ P ↔ z ∈ D ∨ (z ∈ Nv ∧ z ≠ x ∧ z ∉ l) := by
      intro z; rw [hP]; simp
    have hxP : x ∉ P := by
      rw [hPmem]
      rintro (h | h)
      · exact (hv x ((hmem x).1 hxN)).1 h
      · exact h.2.1 rfl
    have hPins : (D ∪ Nv.filter fun z => z ∉ l) = insert x P := by
      ext z
      rw [Finset.mem_insert, hPmem, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h)
        · exact Or.inr (Or.inl h)
        · by_cases hz : z = x
          · exact Or.inl hz
          · exact Or.inr (Or.inr ⟨h.1, hz, h.2⟩)
      · rintro (h | h | h)
        · subst h; exact Or.inr ⟨hxN, hxl⟩
        · exact Or.inl h
        · exact Or.inr ⟨h.1, h.2.2⟩
    have hPc : ((P.image ψ).card : ℝ) ≤ γ * n := by
      have h7 : (P.image ψ).card ≤ D.card + (Δ + 1) := by
        refine Finset.card_image_le.trans ?_
        rw [hP]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
          ((Finset.card_filter_le _ _).trans hNvc) _)
      have h8 : ((P.image ψ).card : ℝ) ≤ D.card + (Δ + 1) := by exact_mod_cast h7
      linarith
    by_cases hxv : x = v
    · subst hxv
      obtain ⟨Y, hY, hYa⟩ := h3_choose G q γ hΔ hγ hq0 hq hG (P.image ψ) L hPc (by omega)
      refine ⟨Y, hY, fun a ha => ?_⟩
      obtain ⟨ha1, ha2⟩ := hYa a ha
      refine ⟨fun h => hvl (List.mem_of_mem_tail h), fun h => absurd h hvl,
        fun z hz => h3 z (List.mem_cons_of_mem _ hz), ?_, ?_, ?_⟩
      · rw [hPins]
        refine h3_PE_ext G H P ψ h4 x a hxP ha1 fun u hu hxu => ?_
        rcases (hPmem u).1 hu with h | h
        · exact absurd hxu ((hv x (Or.inl rfl)).2 u h)
        · have := h2 (by simp) u hxu
          rw [List.mem_cons] at this
          exact absurd this (not_or.2 h.2)
      · intro _ z hz
        rw [Function.update_self]; exact ha2 z hz
      · intro u hu hul
        have := h2 (by simp) u hu
        rw [List.mem_cons] at this
        rcases this with h | h
        · subst h; exact absurd hu (H.loopless.irrefl _)
        · exact absurd h hul
    · have hvx : H.Adj v x := ((hmem x).1 hxN).resolve_left hxv
      have hvl' : v ∉ x :: l := by
        rw [List.mem_cons, not_or]; exact ⟨fun h => hxv h.symm, hvl⟩
      obtain ⟨Y, hY, hYa⟩ := h3_choose G q γ hΔ hγ hq0 hq hG (P.image ψ)
        (insert y ((univ.filter fun u => H.Adj x u).image ψ)) hPc
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          (Finset.card_image_le.trans (hH x)) 1))
      refine ⟨Y, hY, fun a ha => ?_⟩
      obtain ⟨ha1, ha2⟩ := hYa a ha
      refine ⟨fun h => hvl (List.mem_of_mem_tail h), fun h => absurd h hvl,
        fun z hz => h3 z (List.mem_cons_of_mem _ hz), ?_, ?_, ?_⟩
      · rw [hPins]
        refine h3_PE_ext G H P ψ h4 x a hxP ha1 fun u hu hxu => ?_
        exact ha2 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp [hxu])))
      · intro _ z hz
        rw [Function.update_of_ne fun h => hxv h.symm]
        exact h5 hvl' z hz
      · intro u hu hul
        by_cases hux : u = x
        · subst hux
          rw [Function.update_self]
          exact ha2 y (Finset.mem_insert_self _ _)
        · rw [Function.update_of_ne hux]
          refine h6 u hu ?_
          rw [List.mem_cons, not_or]; exact ⟨hux, hul⟩
  · refine ⟨?_, ?_, fun x hx => (hl₀m x).1 hx, ?_, ?_, ?_⟩
    · rw [hl₀, List.tail_cons, Finset.mem_toList]; exact hvN
    · intro _ u hu; rw [hl₀m, hmem]; exact Or.inr hu
    · have : (D ∪ Nv.filter fun x => x ∉ l₀) = D := by
        ext z; simp only [Finset.mem_union, Finset.mem_filter, hl₀m]; tauto
      rw [this]; exact hPE
    · intro h; exact absurd ((hl₀m v).2 ((hmem v).2 (Or.inl rfl))) h
    · intro u hu h; exact absurd ((hl₀m u).2 ((hmem u).2 (Or.inr hu))) h

lemma h3_upper {n : ℕ} (φ : Fin n → Fin n) (Nv : Finset (Fin n)) (Ω : Finset (Fin n → Fin n))
    (h : ∀ ψ ∈ Ω, ∀ x, x ∉ Nv → ψ x = φ x) : Ω.card ≤ n ^ Nv.card := by
  have h1 : Ω.card ≤ (univ : Finset (Nv → Fin n)).card := by
    apply Finset.card_le_card_of_injOn (fun ψ (x : Nv) => ψ x) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    intro ψ hψ ψ' hψ' he
    funext x
    by_cases hx : x ∈ Nv
    · exact congrFun he ⟨x, hx⟩
    · rw [h ψ hψ x hx, h ψ' hψ' x hx]
  refine h1.trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

lemma h3_pot {A B : Type} (Ω : Finset A) (T : Finset B) (W : B → ℝ) (hW : ∀ θ ∈ T, 0 ≤ W θ)
    (P : A → B → Prop) [∀ a b, Decidable (P a b)] (c : ℝ) (hΩ : Ω.Nonempty)
    (h : ∀ θ ∈ T, c * Ω.card ≤ ((Ω.filter fun ω => P ω θ).card : ℝ)) :
    ∃ ω ∈ Ω, ∑ θ ∈ T, W θ * Real.exp (-(if P ω θ then 1 else 0)) ≤
      Real.exp (-(c / 2)) * ∑ θ ∈ T, W θ := by
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (by norm_num)
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : ∀ ω θ, Real.exp (-(if P ω θ then (1 : ℝ) else 0)) ≤ 1 - 1 / 2 * (if P ω θ then 1 else 0) := by
    intro ω θ
    split_ifs
    · linarith
    · simp
  have h2 : ∑ ω ∈ Ω, ∑ θ ∈ T, W θ * Real.exp (-(if P ω θ then 1 else 0)) ≤
      ∑ ω ∈ Ω, Real.exp (-(c / 2)) * ∑ θ ∈ T, W θ := by
    rw [Finset.sum_comm, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro θ hθ
    rw [← Finset.mul_sum]
    have h3 : ∑ ω ∈ Ω, Real.exp (-(if P ω θ then (1 : ℝ) else 0)) ≤
        ∑ ω ∈ Ω, (1 - 1 / 2 * (if P ω θ then (1 : ℝ) else 0)) :=
      Finset.sum_le_sum fun ω _ => h1 ω θ
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
      nsmul_eq_mul, mul_one] at h3
    have h4 := h θ hθ
    have h5 : -(c / 2) + 1 ≤ Real.exp (-(c / 2)) := Real.add_one_le_exp _
    have h6 : ((Ω.card : ℝ)) * (-(c / 2) + 1) ≤ Ω.card * Real.exp (-(c / 2)) :=
      mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
    calc W θ * ∑ ω ∈ Ω, Real.exp (-(if P ω θ then (1 : ℝ) else 0))
        ≤ W θ * (Ω.card * Real.exp (-(c / 2))) :=
          mul_le_mul_of_nonneg_left (by linarith) (hW θ hθ)
      _ = _ := by ring
  obtain ⟨ω, hω, h3⟩ := Finset.exists_le_of_sum_le hΩ h2
  exact ⟨ω, hω, h3⟩

lemma h3_far {n Δ : ℕ} (H : SimpleGraph (Fin n)) (hH : Sprs H Δ) (D : Finset (Fin n))
    (hD : D.card * (Δ + 1) * (Δ + 1) < n) :
    ∃ v, ∀ x, x = v ∨ H.Adj v x → x ∉ D ∧ ∀ u ∈ D, ¬ H.Adj x u := by
  obtain ⟨cl, hcl⟩ : ∃ cl : Finset (Fin n) → Finset (Fin n), cl = fun A =>
    A.biUnion fun x => insert x (univ.filter fun u => H.Adj x u) := ⟨_, rfl⟩
  have hc : ∀ A, (cl A).card ≤ A.card * (Δ + 1) := by
    intro A
    rw [hcl]
    exact Finset.card_biUnion_le_card_mul _ _ _ fun x _ =>
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hH x) 1)
  have hm : ∀ A x, x ∈ cl A ↔ ∃ u ∈ A, x = u ∨ H.Adj u x := by
    intro A x; rw [hcl]; simp
  have h1 : (cl (cl D)).card < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact ((hc _).trans (Nat.mul_le_mul_right _ (hc D))).trans_lt hD
  obtain ⟨v, hv⟩ : ∃ v, v ∉ cl (cl D) := by
    by_contra hcon
    push Not at hcon
    rw [Finset.eq_univ_iff_forall.2 hcon, Finset.card_univ] at h1
    exact lt_irrefl _ h1
  refine ⟨v, fun x hx => ?_⟩
  have h2 : x ∉ cl D := by
    intro h
    apply hv
    rw [hm]
    refine ⟨x, h, ?_⟩
    rcases hx with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  refine ⟨fun h => h2 ((hm _ _).2 ⟨x, h, Or.inl rfl⟩), fun u hu h => h2 ((hm _ _).2 ⟨u, hu, Or.inr h.symm⟩)⟩

lemma h3_goodSet {n : ℕ} (G H : SimpleGraph (Fin n)) (D J : Finset (Fin n)) (φ ψ : Fin n → Fin n)
    (hJD : J ⊆ D) (hJN : ∀ v ∈ J, ∀ u, H.Adj v u → u ∈ D) (hψ : ∀ x ∈ D, ψ x = φ x)
    (v : Fin n) (hv : v ∉ D) (y : Fin n) (L : Finset (Fin n)) :
    ((goodSet G H ψ (insert v J) y L).card : ℝ) = (goodSet G H φ J y L).card +
      (if (∀ z ∈ L, G.Adj z (ψ v)) ∧ ∀ u, H.Adj v u → G.Adj y (ψ u) then 1 else 0) := by
  have h1 : (J.filter fun v => (∀ z ∈ L, G.Adj z (ψ v)) ∧ ∀ u, H.Adj v u → G.Adj y (ψ u)) =
      goodSet G H φ J y L := by
    unfold goodSet
    apply Finset.filter_congr
    intro w hw
    rw [hψ w (hJD hw)]
    refine and_congr Iff.rfl (forall_congr' fun u => ?_)
    constructor
    · intro h hu; rw [← hψ u (hJN w hw u hu)]; exact h hu
    · intro h hu; rw [hψ u (hJN w hw u hu)]; exact h hu
  have h2 : v ∉ goodSet G H φ J y L := fun h => hv (hJD (Finset.mem_filter.1 h).1)
  rw [← h1] at h2 ⊢
  unfold goodSet
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem h2]; push_cast; ring
  · simp

lemma h3_step {n Δ : ℕ} (G H : SimpleGraph (Fin n)) (q γ : ℝ) (hΔ : 0 < Δ) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hn : 0 < n)
    (hq0 : 0 ≤ q) (hq : ((Δ : ℝ) + 1) * q = 1 - (Δ + 1) * γ) (hG : Dns G q) (hH : Sprs H Δ)
    (D : Finset (Fin n)) (φ : Fin n → Fin n) (J : Finset (Fin n)) (hPE : PE G H D φ)
    (hJD : J ⊆ D) (hJN : ∀ v ∈ J, ∀ u, H.Adj v u → u ∈ D) (hJ : ∀ v ∈ J, ∀ u ∈ J, ¬ H.Adj v u)
    (hD : (D.card : ℝ) + Δ + 1 ≤ γ * n) (hD2 : D.card * (Δ + 1) * (Δ + 1) < n)
    (T : Finset (Fin n × Finset (Fin n))) (hT : ∀ θ ∈ T, θ.2.card ≤ Δ) :
    ∃ (D' : Finset (Fin n)) (φ' : Fin n → Fin n) (J' : Finset (Fin n)),
      D ⊆ D' ∧ (∀ x ∈ D, φ' x = φ x) ∧ PE G H D' φ' ∧ D'.card ≤ D.card + (Δ + 1) ∧ J' ⊆ D' ∧
      (∀ v ∈ J', v ∈ J ∨ v ∉ D) ∧ (∀ v ∈ J', ∀ u, H.Adj v u → u ∈ D') ∧
      (∀ v ∈ J', ∀ u ∈ J', ¬ H.Adj v u) ∧
      ∑ θ ∈ T, Real.exp (-((goodSet G H φ' J' θ.1 θ.2).card : ℝ)) ≤
        Real.exp (-(γ ^ (Δ + 1) / 2)) *
          ∑ θ ∈ T, Real.exp (-((goodSet G H φ J θ.1 θ.2).card : ℝ)) := by
  obtain ⟨v, hv⟩ := h3_far H hH D hD2
  obtain ⟨Nv, hNv⟩ : ∃ Nv, Nv = insert v (univ.filter fun u => H.Adj v u) := ⟨_, rfl⟩
  have hmem : ∀ x, x ∈ Nv ↔ x = v ∨ H.Adj v x := by intro x; rw [hNv]; simp
  have hNvc : Nv.card ≤ Δ + 1 := by
    rw [hNv]; exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hH v) 1)
  have hgood := h3_good G H q γ hΔ hγ hq0 hq hG hH D φ hPE v hv hD
  rw [← hNv] at hgood
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Finset (Fin n → Fin n), Ω = univ.filter fun ψ =>
    PE G H (D ∪ Nv) ψ ∧ ∀ x, x ∉ Nv → ψ x = φ x := ⟨_, rfl⟩
  have hΩm : ∀ ψ, ψ ∈ Ω ↔ PE G H (D ∪ Nv) ψ ∧ ∀ x, x ∉ Nv → ψ x = φ x := by
    intro ψ; rw [hΩ]; simp
  have hΩc : (Ω.card : ℝ) ≤ (n : ℝ) ^ Nv.card := by
    exact_mod_cast h3_upper φ Nv Ω fun ψ hψ => ((hΩm ψ).1 hψ).2
  have hΩn : Ω.Nonempty := by
    obtain ⟨R, hR, hR2⟩ := hgood ⟨0, hn⟩ ∅ (by simp)
    have h1 : 0 < (R.card : ℝ) := lt_of_lt_of_le (by positivity) hR
    obtain ⟨ψ, hψ⟩ := Finset.card_pos.1 (by exact_mod_cast h1 : 0 < R.card)
    exact ⟨ψ, (hΩm ψ).2 (hR2 ψ hψ).1⟩
  obtain ⟨ψ, hψ, hpot⟩ := h3_pot Ω T
    (fun θ => Real.exp (-((goodSet G H φ J θ.1 θ.2).card : ℝ))) (fun _ _ => (Real.exp_pos _).le)
    (fun ψ θ => (∀ z ∈ θ.2, G.Adj z (ψ v)) ∧ ∀ u, H.Adj v u → G.Adj θ.1 (ψ u))
    (γ ^ (Δ + 1)) hΩn (by
      intro θ hθ
      obtain ⟨R, hR, hR2⟩ := hgood θ.1 θ.2 (hT θ hθ)
      calc γ ^ (Δ + 1) * (Ω.card : ℝ) ≤ γ ^ Nv.card * (n : ℝ) ^ Nv.card :=
            mul_le_mul (pow_le_pow_of_le_one hγ.le hγ1 hNvc) hΩc (Nat.cast_nonneg _)
              (by positivity)
        _ = (γ * n) ^ Nv.card := (mul_pow _ _ _).symm
        _ ≤ R.card := hR
        _ ≤ _ := by
            refine Nat.cast_le.2 (Finset.card_le_card fun ψ hψ => ?_)
            exact Finset.mem_filter.2 ⟨(hΩm ψ).2 (hR2 ψ hψ).1, (hR2 ψ hψ).2⟩)
  obtain ⟨hψ1, hψ2⟩ := (hΩm ψ).1 hψ
  have hψD : ∀ x ∈ D, ψ x = φ x := fun x hx => hψ2 x fun h => (hv x ((hmem x).1 h)).1 hx
  have hvD : v ∉ D := (hv v (Or.inl rfl)).1
  refine ⟨D ∪ Nv, ψ, insert v J, Finset.subset_union_left, hψD, hψ1,
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left hNvc _), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with h | h
    · exact Finset.mem_union_right _ ((hmem x).2 (Or.inl h))
    · exact Finset.mem_union_left _ (hJD h)
  · intro x hx
    rcases Finset.mem_insert.1 hx with h | h
    · subst h; exact Or.inr hvD
    · exact Or.inl h
  · intro x hx u hu
    rcases Finset.mem_insert.1 hx with h | h
    · subst h; exact Finset.mem_union_right _ ((hmem u).2 (Or.inr hu))
    · exact Finset.mem_union_left _ (hJN x h u hu)
  · intro x hx u hu
    rcases Finset.mem_insert.1 hx with h | h <;> rcases Finset.mem_insert.1 hu with h' | h'
    · subst h; subst h'; exact H.loopless.irrefl _
    · subst h; exact (hv x (Or.inl rfl)).2 u (hJD h')
    · subst h'; exact fun h1 => (hv u (Or.inl rfl)).2 x (hJD h) h1.symm
    · exact hJ x h u h'
  · refine le_trans (le_of_eq ?_) hpot
    apply Finset.sum_congr rfl
    intro θ _
    rw [h3_goodSet G H D J φ ψ hJD hJN hψD v hvD, neg_add, Real.exp_add]

lemma h3_ev (Δ : ℕ) (ρ c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ρ + ((Δ : ℝ) + 2) * Real.log ((n : ℝ) + 1) ≤ c * n := by
  have h1 := (Real.isLittleO_log_id_atTop.def (show 0 < c / (4 * ((Δ : ℝ) + 2)) by positivity))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 h1
  obtain ⟨N, hN⟩ := exists_nat_gt (max X (max 1 (2 * ρ / c)))
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : X < n := (le_max_left _ _).trans_lt (hN.trans_le hn')
  have h3 : 1 < (n : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hN.trans_le hn')
  have h4 : 2 * ρ / c < n := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hN.trans_le hn')
  rw [div_lt_iff₀ hc] at h4
  have h5 := hX ((n : ℝ) + 1) (by linarith)
  have h6 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  simp only [id, Real.norm_eq_abs, abs_of_nonneg h6] at h5
  have h7 := (le_abs_self _).trans h5
  have h8 : ((Δ : ℝ) + 2) * Real.log ((n : ℝ) + 1) ≤
      ((Δ : ℝ) + 2) * (c / (4 * ((Δ : ℝ) + 2)) * ((n : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  have h9 : ((Δ : ℝ) + 2) * (c / (4 * ((Δ : ℝ) + 2)) * ((n : ℝ) + 1)) = c / 4 * (n + 1) := by
    field_simp
  rw [h9] at h8
  have h10 : c * 1 ≤ c * n := mul_le_mul_of_nonneg_left h3.le hc.le
  linarith

lemma h3_tests (n Δ : ℕ) (h : Δ ≤ n) :
    ((univ : Finset (Fin n)) ×ˢ
      (univ.filter fun L : Finset (Fin n) => L.card ≤ Δ)).card ≤ (n + 1) ^ (Δ + 2) := by
  have h1 : (univ.filter fun L : Finset (Fin n) => L.card ≤ Δ) ⊆
      (range (Δ + 1)).biUnion fun k => powersetCard k univ := by
    intro L hL
    rw [Finset.mem_biUnion]
    exact ⟨L.card, Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hL).2),
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩
  have h2 : ((range (Δ + 1)).biUnion fun k => powersetCard k (univ : Finset (Fin n))).card ≤
      (range (Δ + 1)).card * (n + 1) ^ Δ := by
    apply Finset.card_biUnion_le_card_mul
    intro k hk
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    calc n.choose k ≤ n ^ k := Nat.choose_le_pow n k
      _ ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
      _ ≤ (n + 1) ^ Δ := Nat.pow_le_pow_right (Nat.succ_pos n)
        (Nat.le_of_lt_succ (Finset.mem_range.1 hk))
  rw [Finset.card_range] at h2
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  calc _ ≤ (n + 1) * ((n + 1) * (n + 1) ^ Δ) :=
        Nat.mul_le_mul (Nat.le_succ n) ((Finset.card_le_card h1).trans
          (h2.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))))
    _ = _ := by ring

lemma h3_iter {n Δ : ℕ} (G H : SimpleGraph (Fin n)) (q γ b : ℝ) (hΔ : 0 < Δ) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hn : 0 < n)
    (hq0 : 0 ≤ q) (hq : ((Δ : ℝ) + 1) * q = 1 - (Δ + 1) * γ) (hG : Dns G q) (hH : Sprs H Δ)
    (hb1 : b * n + Δ + 1 ≤ γ * n) (hb2 : b * ((Δ : ℝ) + 1) * (Δ + 1) < 1)
    (S : Finset (Fin n)) (f : Fin n → Fin n) (hS : PE G H S f)
    (T : Finset (Fin n × Finset (Fin n))) (hT : ∀ θ ∈ T, θ.2.card ≤ Δ) :
    ∀ i : ℕ, (S.card : ℝ) + i * (Δ + 1) ≤ b * n →
    ∃ (D : Finset (Fin n)) (φ : Fin n → Fin n) (J : Finset (Fin n)),
        S ⊆ D ∧ (∀ x ∈ S, φ x = f x) ∧ PE G H D φ ∧ (D.card : ℝ) ≤ S.card + i * (Δ + 1) ∧ J ⊆ D ∧
        (∀ v ∈ J, v ∉ S) ∧ (∀ v ∈ J, ∀ u, H.Adj v u → u ∈ D) ∧
        (∀ v ∈ J, ∀ u ∈ J, ¬ H.Adj v u) ∧
        ∑ θ ∈ T, Real.exp (-((goodSet G H φ J θ.1 θ.2).card : ℝ)) ≤
          Real.exp (-(i * (γ ^ (Δ + 1) / 2))) * T.card := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨S, f, ∅, le_rfl, fun _ _ => rfl, hS, by simp, by simp, by simp, by simp, by simp, ?_⟩
    simp [goodSet]
  | succ i ih =>
    intro hi
    push_cast at hi
    have hi' : (S.card : ℝ) + i * (Δ + 1) ≤ b * n := by
      have : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
      linarith
    obtain ⟨D, φ, J, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih hi'
    have hDb : (D.card : ℝ) ≤ b * n := h4.trans hi'
    obtain ⟨D', φ', J', k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := h3_step G H q γ hΔ hγ hγ1 hn hq0 hq
      hG hH D φ J h3 h5 h7 h8 (by linarith) (by
        have h10 : (D.card : ℝ) * (Δ + 1) * (Δ + 1) ≤ b * n * (Δ + 1) * (Δ + 1) := by gcongr
        have h11 : b * ((Δ : ℝ) + 1) * (Δ + 1) * n < 1 * n := mul_lt_mul_of_pos_right hb2 hn0
        have h12 : (D.card : ℝ) * (Δ + 1) * (Δ + 1) < n := by nlinarith
        exact_mod_cast h12) T hT
    refine ⟨D', φ', J', h1.trans k1, fun x hx => (k2 x (h1 hx)).trans (h2 x hx), k3, ?_, k5, ?_,
      k7, k8, ?_⟩
    · have : (D'.card : ℝ) ≤ D.card + (Δ + 1) := by exact_mod_cast k4
      push_cast; linarith
    · intro v hv
      rcases k6 v hv with h | h
      · exact h6 v h
      · exact fun h' => h (h1 h')
    · refine k9.trans ((mul_le_mul_of_nonneg_left h9 (Real.exp_pos _).le).trans (le_of_eq ?_))
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      push_cast; ring

set_option maxHeartbeats 800000 in
theorem plant (Δ : ℕ) (hΔ : 0 < Δ) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / (2 * ((Δ : ℝ) + 1)))
    (β : ℝ) (hβ : 0 < β) :
    ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G H : SimpleGraph (Fin n),
      Dns G (1 / ((Δ : ℝ) + 1) - γ) → Sprs H Δ →
      ∀ (S : Finset (Fin n)) (f : Fin n → Fin n), PE G H S f → (S.card : ℝ) ≤ η * n →
      ∃ (D : Finset (Fin n)) (φ : Fin n → Fin n) (J : Finset (Fin n)),
        S ⊆ D ∧ (∀ x ∈ S, φ x = f x) ∧ PE G H D φ ∧ (D.card : ℝ) ≤ β * n ∧ J ⊆ D ∧
        (∀ v ∈ J, v ∉ S) ∧ (∀ v ∈ J, ∀ u, H.Adj v u → u ∈ D) ∧
        (∀ v ∈ J, ∀ u ∈ J, ¬ H.Adj v u) ∧
        ∀ y L, L.card ≤ Δ → c * n ≤ ((goodSet G H φ J y L).card : ℝ) := by
  have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (Δ : ℝ) + 1 := ⟨_, rfl⟩
  have hE0 : 0 < E := by linarith
  have hγ1 : γ ≤ 1 := by
    refine hγ'.trans ?_
    rw [div_le_one (by positivity)]; linarith
  have hq0 : 0 ≤ 1 / ((Δ : ℝ) + 1) - γ := by
    have h1 : 1 / (2 * ((Δ : ℝ) + 1)) ≤ 1 / ((Δ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  have hq : ((Δ : ℝ) + 1) * (1 / ((Δ : ℝ) + 1) - γ) = 1 - (Δ + 1) * γ := by
    field_simp
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = min β (min (γ / 2) (1 / (2 * (E * E)))) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hbβ : b ≤ β := by rw [hb]; exact min_le_left _ _
  have hbγ : b ≤ γ / 2 := by rw [hb]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hbE : b ≤ 1 / (2 * (E * E)) := by
    rw [hb]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = γ ^ (Δ + 1) / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ρ * b / (4 * E) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨N₁, hN₁⟩ := h3_ev Δ ρ c hc0
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (E / (γ / 2))
  refine ⟨b / 2, by positivity, c, hc0, max N₁ (max N₂ (Δ + 1)), ?_⟩
  intro n hn G H hG hH S f hS hSc
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : Δ + 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnE : E < γ / 2 * n := by
    have h1 : (N₂ : ℝ) ≤ n := by exact_mod_cast hn2
    have h2 := hN₂.trans_le h1
    rw [div_lt_iff₀ (by positivity)] at h2
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊b * n / (2 * E)⌋₊ := ⟨_, rfl⟩
  have hm1 : (m : ℝ) * E ≤ b / 2 * n := by
    have h1 := Nat.floor_le (show 0 ≤ b * n / (2 * E) by positivity)
    rw [← hm, le_div_iff₀ (by positivity)] at h1
    linarith
  have hm2 : b * n / (2 * E) < m + 1 := by rw [hm]; exact Nat.lt_floor_add_one _
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n × Finset (Fin n)), T = (univ : Finset (Fin n)) ×ˢ
      (univ.filter fun L : Finset (Fin n) => L.card ≤ Δ) := ⟨_, rfl⟩
  have hTm : ∀ θ, θ ∈ T ↔ θ.2.card ≤ Δ := by intro θ; rw [hT]; simp
  have hTc : (T.card : ℝ) ≤ ((n : ℝ) + 1) ^ (Δ + 2) := by
    rw [hT]; exact_mod_cast h3_tests n Δ (by omega)
  have hbn : b * n ≤ γ / 2 * n := by gcongr
  have hSm : (S.card : ℝ) + m * (Δ + 1) ≤ b * n := by rw [← hE]; linarith
  obtain ⟨D, φ, J, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h3_iter G H _ γ b hΔ hγ hγ1 (by omega)
    hq0 hq hG hH (by linarith) (by
      rw [← hE]
      calc b * E * E ≤ 1 / (2 * (E * E)) * E * E := by gcongr
        _ = 1 / 2 := by field_simp
        _ < 1 := by norm_num) S f hS T (fun θ hθ => (hTm θ).1 hθ) m hSm
  refine ⟨D, φ, J, h1, h2, h3, ?_, h5, h6, h7, h8, ?_⟩
  · have : b * n ≤ β * n := by gcongr
    linarith
  · intro y L hL
    have k0 : (y, L) ∈ T := (hTm (y, L)).2 hL
    obtain ⟨F, hF⟩ : ∃ F : Fin n × Finset (Fin n) → ℝ, F = fun θ =>
      Real.exp (-((goodSet G H φ J θ.1 θ.2).card : ℝ)) := ⟨_, rfl⟩
    have hF0 : ∀ θ, F θ = Real.exp (-((goodSet G H φ J θ.1 θ.2).card : ℝ)) := by
      intro θ; rw [hF]
    have k1 : F (y, L) ≤ ∑ θ ∈ T, F θ :=
      Finset.single_le_sum (fun θ _ => by rw [hF0]; exact (Real.exp_pos _).le) k0
    simp only [hF0] at k1
    have hn1' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have k2 : (T.card : ℝ) ≤ Real.exp (((Δ : ℝ) + 2) * Real.log ((n : ℝ) + 1)) := by
      refine hTc.trans (le_of_eq ?_)
      rw [mul_comm, Real.exp_mul, Real.exp_log hn1']
      exact_mod_cast (Real.rpow_natCast ((n : ℝ) + 1) (Δ + 2)).symm
    have k3 := (k1.trans h9).trans (mul_le_mul_of_nonneg_left k2 (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp, ← hρ] at k3
    have k4 := hN₁ n hn1
    have k5 : ρ * (b * n / (2 * E)) ≤ ρ * (m + 1) := mul_le_mul_of_nonneg_left hm2.le hρ0.le
    have k6 : ρ * (b * n / (2 * E)) = 2 * (c * n) := by rw [hc]; field_simp; ring
    linarith


lemma nr_enum {n : ℕ} (hn : 0 < n) (R : Finset (Fin n)) (s : Fin n → ℕ) :
    ∃ e : ℕ → Fin n, (∀ i < R.card, e i ∈ R) ∧ (∀ i < R.card, ∀ j < R.card, e i = e j → i = j) ∧
      (∀ v ∈ R, ∃ i < R.card, e i = v) ∧
      ∀ i < R.card, ∀ j < R.card, s (e j) < s (e i) → j < i := by
  let e0 : Fin R.card ≃ R := R.equivFin.symm
  let f : Fin R.card → ℕ := fun i => s (e0 i)
  let σ := Tuple.sort f
  have hσ : Monotone (f ∘ σ) := Tuple.monotone_sort f
  refine ⟨fun i => if h : i < R.card then (e0 (σ ⟨i, h⟩) : Fin n) else ⟨0, hn⟩, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [hi, dif_pos]
    exact (e0 _).2
  · intro i hi j hj h
    simp only [hi, hj, dif_pos] at h
    have h1 := e0.injective (Subtype.ext h)
    have h2 := σ.injective h1
    simpa using h2
  · intro v hv
    refine ⟨(σ.symm (e0.symm ⟨v, hv⟩)), (σ.symm (e0.symm ⟨v, hv⟩)).2, ?_⟩
    simp
  · intro i hi j hj h
    simp only [hi, hj, dif_pos] at h
    by_contra hc
    have h1 : (⟨i, hi⟩ : Fin R.card) ≤ ⟨j, hj⟩ := by simpa using hc
    exact absurd (hσ h1) (not_le.mpr h)

lemma nr_main {n Δ K0 m : ℕ} (G H : SimpleGraph (Fin n)) (q : ℝ) (hq : 0 ≤ q) (hG : Dns G q)
    (hH : Sprs H Δ)
    (D : Finset (Fin n)) (φ : Fin n → Fin n) (hPE : PE G H D φ) (R : Finset (Fin n))
    (hRD : ∀ v ∈ R, v ∉ D) (s : Fin n → ℕ) (hsK : ∀ v, s v < K0)
    (hsp : ∀ u v, H.Adj u v → s u ≠ s v) (e : ℕ → Fin n) (he1 : ∀ i < m, e i ∈ R)
    (he2 : ∀ i < m, ∀ j < m, e i = e j → i = j) (he3 : ∀ v ∈ R, ∃ i < m, e i = v)
    (he4 : ∀ i < m, ∀ j < m, s (e j) < s (e i) → j < i) :
    ∃ (C : ℕ → (ℕ → Fin n) → Finset (Fin n)) (r : ℕ → ℕ) (U : ℕ → Finset ℕ),
      (∀ i, r i ≤ Δ) ∧ (∀ i ψ, C i ψ ⊆ univ \ D.image φ) ∧
      (∀ i ψ, ((((univ \ D.image φ) \ C i ψ).card : ℕ) : ℝ) ≤ r i * q * n) ∧
      (∀ i < m, r i = (univ.filter fun u => H.Adj (e i) u ∧ (u ∈ D ∨ s u < s (e i))).card) ∧
      (∀ i ψ ψ', (∀ j ∈ U i, j < i → ψ j = ψ' j) → C i ψ = C i ψ') ∧
      (∀ i, i ∈ U i) ∧ (∀ i, (U i).card ≤ (Δ + 1) ^ K0) ∧ (∀ i, ∀ j ∈ U i, U j ⊆ U i) ∧
      (∀ j, ((range m).filter fun i => j ∈ U i).card ≤ (Δ + 1) ^ K0) ∧
      ∀ ψ : ℕ → Fin n, Set.InjOn ψ (range m : Set ℕ) → (∀ i < m, ψ i ∈ C i ψ) →
        ∃ φ' : Fin n → Fin n, (∀ x ∈ D, φ' x = φ x) ∧ PE G H (D ∪ R) φ' := by
  let Rl : ℕ → ℕ → Prop := fun i j => i < m ∧ j < m ∧ H.Adj (e i) (e j) ∧ s (e j) < s (e i)
  have hK0 : ∀ i, s (e i) < K0 := fun i => hsK _
  have hSc : ∀ i, ((range m).filter fun j => H.Adj (e i) (e j)).card ≤ Δ := by
    intro i
    refine le_trans ?_ (hH (e i))
    refine Finset.card_le_card_of_injOn e ?_ ?_
    · intro j hj
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
      simp [hj.2]
    · intro a ha b hb hab
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha hb
      exact he2 a ha.1 b hb.1 hab
  have hout := fun i => h2_reach_out Rl (fun i => s (e i)) K0 Δ hK0 (fun i j h => h.2.2.2)
    (fun i => (range m).filter fun j => H.Adj (e i) (e j))
    (fun i j h => by simp [h.2.1, h.2.2.1]) hSc i
  have hin := fun j => h2_reach_in Rl (fun i => s (e i)) K0 Δ hK0 (fun i j h => h.2.2.2)
    (fun i => (range m).filter fun j => H.Adj (e i) (e j))
    (fun i j h => by simp [h.1, h.2.2.1.symm]) hSc j
  choose U hU hUc using hout
  choose U' hU' hUc' using hin
  let Y : Finset (Fin n) := univ \ D.image φ
  let C : ℕ → (ℕ → Fin n) → Finset (Fin n) := fun i ψ =>
    Y.filter fun x => i < m → (∀ u ∈ D, H.Adj (e i) u → G.Adj (φ u) x) ∧
      ∀ j < m, H.Adj (e i) (e j) → s (e j) < s (e i) → G.Adj (ψ j) x
  let Nb : ℕ → Finset (Fin n) := fun i =>
    univ.filter fun u => H.Adj (e i) u ∧ (u ∈ D ∨ s u < s (e i))
  let r : ℕ → ℕ := fun i => if i < m then (Nb i).card else 0
  refine ⟨C, r, U, ?_, ?_, ?_, ?_, ?_, ?_, hUc, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i < m
    · simp only [r, hi, if_true]
      refine le_trans (card_le_card ?_) (hH (e i))
      intro u hu
      simp only [Nb, mem_filter, mem_univ, true_and] at hu ⊢
      exact hu.1
    · simp [r, hi]
  · intro i ψ
    exact filter_subset _ _
  · intro i ψ
    by_cases hi : i < m
    · let pos : Fin n → Fin n := fun u =>
        if u ∈ D then φ u else if h : ∃ j < m, e j = u then ψ h.choose else u
      have hsub : Y \ C i ψ ⊆ (Nb i).biUnion fun u => univ.filter fun x => ¬ G.Adj (pos u) x := by
        intro x hx
        simp only [C, mem_sdiff, mem_filter, not_and] at hx
        have hx2 := hx.2 hx.1
        simp only [mem_biUnion, mem_filter, mem_univ, true_and, Nb]
        by_contra hcon
        push Not at hcon
        apply hx2
        intro _
        refine ⟨fun u hu hau => ?_, fun j hj haj hsj => ?_⟩
        · have := hcon u ⟨hau, Or.inl hu⟩
          simpa [pos, hu] using this
        · have h1 := hcon (e j) ⟨haj, Or.inr hsj⟩
          have hnD : e j ∉ D := hRD _ (he1 j hj)
          have hex : ∃ k < m, e k = e j := ⟨j, hj, rfl⟩
          have hch : hex.choose = j := he2 _ hex.choose_spec.1 _ hj hex.choose_spec.2
          simp only [pos, hnD, if_false, dif_pos hex, hch] at h1
          exact h1
      have h1 : ((Y \ C i ψ).card : ℝ) ≤
          ∑ u ∈ Nb i, ((univ.filter fun x => ¬ G.Adj (pos u) x).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      have h2 : ∑ u ∈ Nb i, ((univ.filter fun x => ¬ G.Adj (pos u) x).card : ℝ) ≤
          ∑ u ∈ Nb i, q * n := sum_le_sum fun u _ => hG _
      rw [sum_const, nsmul_eq_mul] at h2
      simp only [r, hi, if_true]
      calc _ ≤ _ := h1
        _ ≤ _ := h2
        _ = _ := by ring
    · have hem : Y \ C i ψ = ∅ := by
        ext x
        simp only [C, hi, mem_sdiff, mem_filter]
        simp
      have : ((Y \ C i ψ).card : ℝ) = 0 := by rw [hem]; simp
      simp only [Y] at this
      rw [this]
      simp [r, hi]
  · intro i hi
    simp [r, hi, Nb]
  · intro i ψ ψ' h
    simp only [C]
    refine filter_congr fun x _ => ?_
    refine forall_congr' fun hi => and_congr_right fun _ => ?_
    refine forall_congr' fun j => forall_congr' fun hj => forall_congr' fun haj =>
      forall_congr' fun hsj => ?_
    rw [h j ((hU i j).2 (Relation.ReflTransGen.single ⟨hi, hj, haj, hsj⟩)) (he4 i hi j hj hsj)]
  · intro i
    exact (hU i i).2 Relation.ReflTransGen.refl
  · intro i j hj k hk
    exact (hU i k).2 (((hU i j).1 hj).trans ((hU j k).1 hk))
  · intro j
    refine le_trans (card_le_card ?_) (hUc' j)
    intro i hi
    simp only [mem_filter] at hi
    exact (hU' j i).2 ((hU i j).1 hi.2)
  · intro ψ hinj hψ
    let φ' : Fin n → Fin n := fun v =>
      if v ∈ D then φ v else if h : ∃ j < m, e j = v then ψ h.choose else v
    have hD' : ∀ x ∈ D, φ' x = φ x := fun x hx => by simp [φ', hx]
    have hR' : ∀ i < m, φ' (e i) = ψ i := by
      intro i hi
      have hnD : e i ∉ D := hRD _ (he1 i hi)
      have hex : ∃ k < m, e k = e i := ⟨i, hi, rfl⟩
      have hch : hex.choose = i := he2 _ hex.choose_spec.1 _ hi hex.choose_spec.2
      simp only [φ', hnD, if_false, dif_pos hex, hch]
    have hCi : ∀ i < m, ψ i ∉ D.image φ ∧ (∀ u ∈ D, H.Adj (e i) u → G.Adj (φ u) (ψ i)) ∧
        ∀ j < m, H.Adj (e i) (e j) → s (e j) < s (e i) → G.Adj (ψ j) (ψ i) := by
      intro i hi
      have h1 := hψ i hi
      simp only [C, Y, mem_filter, mem_sdiff, mem_univ, true_and] at h1
      exact ⟨h1.1, h1.2 hi⟩
    refine ⟨φ', hD', ?_, ?_⟩
    · intro a ha b hb hab
      simp only [coe_union, Set.mem_union, mem_coe] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [hD' a ha, hD' b hb] at hab
        exact hPE.1 (mem_coe.2 ha) (mem_coe.2 hb) hab
      · obtain ⟨j, hj, rfl⟩ := he3 b hb
        rw [hD' a ha, hR' j hj] at hab
        exact absurd (mem_image.2 ⟨a, ha, hab⟩) (hCi j hj).1
      · obtain ⟨i, hi, rfl⟩ := he3 a ha
        rw [hD' b hb, hR' i hi] at hab
        exact absurd (mem_image.2 ⟨b, hb, hab.symm⟩) (hCi i hi).1
      · obtain ⟨i, hi, rfl⟩ := he3 a ha
        obtain ⟨j, hj, rfl⟩ := he3 b hb
        rw [hR' i hi, hR' j hj] at hab
        rw [hinj (by simpa using hi) (by simpa using hj) hab]
    · intro a ha b hb hab
      rw [mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [hD' a ha, hD' b hb]
        exact hPE.2 a ha b hb hab
      · obtain ⟨j, hj, rfl⟩ := he3 b hb
        rw [hD' a ha, hR' j hj]
        exact (hCi j hj).2.1 a ha hab.symm
      · obtain ⟨i, hi, rfl⟩ := he3 a ha
        rw [hD' b hb, hR' i hi]
        exact ((hCi i hi).2.1 b hb hab).symm
      · obtain ⟨i, hi, rfl⟩ := he3 a ha
        obtain ⟨j, hj, rfl⟩ := he3 b hb
        rw [hR' i hi, hR' j hj]
        rcases lt_or_gt_of_ne (hsp _ _ hab) with h | h
        · exact (hCi j hj).2.2 i hi hab.symm h
        · exact ((hCi i hi).2.2 j hj hab h).symm

set_option maxHeartbeats 2000000 in
theorem near (Δ : ℕ) (hΔ : 0 < Δ) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / (2 * ((Δ : ℝ) + 1))) :
    ∃ β : ℝ, 0 < β ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G H : SimpleGraph (Fin n),
      Dns G (1 / ((Δ : ℝ) + 1) - γ) → Sprs H Δ →
      ∀ (D : Finset (Fin n)) (φ : Fin n → Fin n), PE G H D φ → (D.card : ℝ) ≤ β * n →
      ∃ (D' : Finset (Fin n)) (φ' : Fin n → Fin n), D ⊆ D' ∧ (∀ x ∈ D, φ' x = φ x) ∧
        PE G H D' φ' ∧ (n : ℝ) ≤ D'.card + ε * n := by
  obtain ⟨βL, hβL, hloads⟩ := loads Δ hΔ γ hγ hγ'
  have hΔ1 : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
  have hΔR : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  set B : ℝ := min βL 1 with hB
  have hB0 : 0 < B := lt_min hβL one_pos
  have hB1 : B ≤ 1 := min_le_right _ _
  have hBL : B ≤ βL := min_le_left _ _
  set q : ℝ := 1 / ((Δ : ℝ) + 1) - γ with hq
  have hq0 : 0 ≤ q := by
    have : 1 / (2 * ((Δ : ℝ) + 1)) ≤ 1 / ((Δ : ℝ) + 1) :=
      one_div_le_one_div_of_le hΔ1 (by linarith)
    rw [hq]; linarith
  refine ⟨B / (4 * (Δ + 1)), by positivity, fun ε hε => ?_⟩
  set ε' : ℝ := min (ε / 8) (B / 16) with hε'
  have he0 : 0 < ε' := lt_min (by positivity) (by positivity)
  have he1 : ε' ≤ ε / 8 := min_le_left _ _
  have he2 : ε' ≤ B / 16 := min_le_right _ _
  obtain ⟨M, hM, hw⟩ := hloads ε' he0 (by linarith)
  obtain ⟨K0, N1, hrank⟩ := rank_order Δ (B / 4) (by positivity)
  set κ : ℝ := 1 / (2 * ((Δ : ℝ) + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκ, div_le_one (by positivity)]; linarith
  set K : ℝ := 2 * Real.exp M / κ with hK
  have hK1 : 1 ≤ K := by
    rw [hK, le_div_iff₀ hκ0]
    have := Real.one_le_exp hM
    linarith
  obtain ⟨N2, htrack⟩ := track K hK1 ((Δ + 1) ^ K0) ε' he0
  obtain ⟨N3, hN3⟩ := exists_nat_gt (4 / B + 2 / ε)
  refine ⟨max (max N1 N2) (max N3 1), fun n hn G H hG hH D φ hPE hD => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : 0 < n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn4
  have hnN : 4 / B + 2 / ε < n := lt_of_lt_of_le hN3 (by exact_mod_cast hn3)
  have hnB : 1 ≤ B / 4 * n := by
    have h1 : 4 / B < n := by
      have : 0 < 2 / ε := by positivity
      linarith
    rw [div_lt_iff₀ hB0] at h1
    linarith
  have hnε : 1 ≤ ε / 2 * n := by
    have h1 : 2 / ε < n := by
      have : 0 < 4 / B := by positivity
      linarith
    rw [div_lt_iff₀ hε] at h1
    linarith
  obtain ⟨s, hsK, hsp, hsr⟩ := hrank n hn1 H hH
  -- bounds on `D`
  have hDB : ((Δ : ℝ) + 1) * D.card ≤ B / 4 * n := by
    have h1 := mul_le_mul_of_nonneg_left hD hΔ1.le
    have h2 : ((Δ : ℝ) + 1) * (B / (4 * (Δ + 1)) * n) = B / 4 * n := by field_simp
    linarith
  have hDn : (D.card : ℝ) ≤ B / 8 * n := by
    have : (2 : ℝ) * D.card ≤ ((Δ : ℝ) + 1) * D.card :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  have hDκ : (D.card : ℝ) ≤ κ / 2 * n := by
    have h2 : B / (4 * ((Δ : ℝ) + 1)) ≤ κ / 2 := by
      rw [hκ, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hD.trans (mul_le_mul_of_nonneg_right h2 hnR.le)
  have hcompl : ((univ \ D).card : ℝ) = n - D.card := by
    rw [cast_card_sdiff (subset_univ _), card_univ, Fintype.card_fin]
  -- drop a few vertices
  set d : ℕ := ⌈4 * ε' * n⌉₊ with hd
  have hd1 : 4 * ε' * n ≤ d := Nat.le_ceil _
  have hd2 : (d : ℝ) < 4 * ε' * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hBn : B * n ≤ n := by nlinarith
  have hεn : ε' * n ≤ B / 16 * n := mul_le_mul_of_nonneg_right he2 hnR.le
  have hεn2 : ε' * n ≤ ε / 8 * n := mul_le_mul_of_nonneg_right he1 hnR.le
  have hdle : d ≤ (univ \ D).card := by
    have : (d : ℝ) ≤ ((univ \ D).card : ℝ) := by rw [hcompl]; linarith
    exact_mod_cast this
  obtain ⟨R, hRs, hRc⟩ := exists_subset_card_eq (s := univ \ D) (n := (univ \ D).card - d)
    (Nat.sub_le _ _)
  have hRcR : (R.card : ℝ) = n - D.card - d := by
    rw [hRc, Nat.cast_sub hdle, hcompl]
  have hRD : ∀ v ∈ R, v ∉ D := fun v hv => (mem_sdiff.1 (hRs hv)).2
  obtain ⟨e, hea, heb, hec, hed⟩ := nr_enum hn4 R s
  set m := R.card with hm
  obtain ⟨C, r, U, hrΔ, hCY, hCc, hr, hCd, hUi, hUc, hUcl, hUin, hfin⟩ :=
    nr_main G H q hq0 hG hH D φ hPE R hRD s hsK hsp e hea heb hec hed
  set Y : Finset (Fin n) := univ \ D.image φ with hY
  have hYc : (Y.card : ℝ) = n - D.card := by
    rw [hY, cast_card_sdiff (subset_univ _), card_univ, Fintype.card_fin, card_image_of_injOn hPE.1]
  -- the ranks
  have hranks : ∀ j : ℕ, j ≤ Δ → (((j : ℝ) + 1) / (Δ + 1) - βL) * n ≤
      (((range m).filter fun i => r i ≤ j).card : ℝ) := by
    intro j hj
    have h1 := hsr j hj
    set P := univ.filter fun v => (univ.filter fun u => H.Adj v u ∧ s u < s v).card ≤ j with hP
    let ND : Finset (Fin n) := D.biUnion fun u => insert u (univ.filter fun v => H.Adj u v)
    have hND : (ND.card : ℝ) ≤ ((Δ : ℝ) + 1) * D.card := by
      have h2 : ND.card ≤ D.card * (Δ + 1) := by
        refine card_biUnion_le_card_mul _ _ _ fun u _ => ?_
        exact (card_insert_le _ _).trans (Nat.succ_le_succ (hH u))
      have h3 : (ND.card : ℝ) ≤ ((D.card * (Δ + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h3
      linarith
    have hsub : P ⊆ ND ∪ (((univ \ D) \ R) ∪ ((range m).filter fun i => r i ≤ j).image e) := by
      intro v hv
      simp only [mem_union]
      by_cases hvD : v ∈ ND
      · exact Or.inl hvD
      right
      have hvD' : v ∉ D := fun h => hvD (mem_biUnion.2 ⟨v, h, mem_insert_self _ _⟩)
      by_cases hvR : v ∈ R
      · right
        obtain ⟨i, hi, rfl⟩ := hec v hvR
        refine mem_image.2 ⟨i, ?_, rfl⟩
        rw [mem_filter, mem_range]
        refine ⟨hi, ?_⟩
        rw [hr i hi]
        rw [hP, mem_filter] at hv
        refine le_trans (card_le_card ?_) hv.2
        intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        refine ⟨hu.1, hu.2.resolve_left fun huD => hvD ?_⟩
        exact mem_biUnion.2 ⟨u, huD, mem_insert_of_mem (by simp [hu.1.symm])⟩
      · left
        simp [hvD', hvR]
    have h2 : (P.card : ℝ) ≤ ND.card + (d + ((range m).filter fun i => r i ≤ j).card) := by
      have h3 := (card_le_card hsub).trans (card_union_le _ _)
      have h4 := card_union_le ((univ \ D) \ R) (((range m).filter fun i => r i ≤ j).image e)
      have h5 : ((univ \ D) \ R).card = d := by
        rw [card_sdiff_of_subset hRs]; omega
      have h6 : (((range m).filter fun i => r i ≤ j).image e).card ≤
          ((range m).filter fun i => r i ≤ j).card := card_image_le
      exact_mod_cast (show P.card ≤ ND.card + (d + ((range m).filter fun i => r i ≤ j).card) by omega)
    have h7 : B * n ≤ βL * n := mul_le_mul_of_nonneg_right hBL hnR.le
    have h8 : (((j : ℝ) + 1) / (Δ + 1) - B / 4) * n = ((j : ℝ) + 1) / (Δ + 1) * n - B / 4 * n := by
      ring
    have h9 : (((j : ℝ) + 1) / (Δ + 1) - βL) * n = ((j : ℝ) + 1) / (Δ + 1) * n - βL * n := by ring
    rw [h8] at h1
    rw [h9]
    linarith
  -- the penalties
  obtain ⟨w, hwM, hload⟩ := hw n hn4 m Y C r (fun _ => ⟨0, hn4⟩) hrΔ hCY hCc
    (by rw [hYc, hRcR]; linarith) hranks
  -- size of the candidate sets
  have hCbig : ∀ i ψ, κ / 2 * n ≤ ((C i ψ).card : ℝ) := by
    intro i ψ
    have h1 : ((Y \ C i ψ).card : ℝ) = Y.card - (C i ψ).card := cast_card_sdiff (hCY i ψ)
    have h2 := hCc i ψ
    rw [h1, hYc] at h2
    have h3 : (r i : ℝ) * q * n ≤ Δ * q * n := by
      have : (r i : ℝ) ≤ Δ := by exact_mod_cast hrΔ i
      gcongr
    have h4 : (Δ : ℝ) * q ≤ 1 - 2 * κ := by
      have h5 : (Δ : ℝ) * (1 / ((Δ : ℝ) + 1)) = 1 - 2 * κ := by
        rw [hκ]; field_simp; ring
      have : 0 ≤ (Δ : ℝ) * γ := by positivity
      rw [hq, mul_sub, h5]; linarith
    have h6 : (Δ : ℝ) * q * n ≤ (1 - 2 * κ) * n := mul_le_mul_of_nonneg_right h4 hnR.le
    have h7 : 0 ≤ κ * n := by positivity
    linarith
  have hCne : ∀ i ψ, (C i ψ).Nonempty := by
    intro i ψ
    have h1 := hCbig i ψ
    have h2 : 0 < κ / 2 * n := by positivity
    exact card_pos.1 (by exact_mod_cast h2.trans_le h1)
  have hker : ∀ i ψ x, ker C w i ψ x ≤ K / n := by
    intro i ψ x
    unfold ker
    split_ifs with hx
    · have h1 : κ / 2 * n * Real.exp (-M) ≤ ∑ y ∈ C i ψ, Real.exp (- w y) := by
        calc κ / 2 * n * Real.exp (-M) ≤ ((C i ψ).card : ℝ) * Real.exp (-M) :=
              mul_le_mul_of_nonneg_right (hCbig i ψ) (Real.exp_pos _).le
          _ = ∑ y ∈ C i ψ, Real.exp (-M) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := sum_le_sum fun y _ => Real.exp_le_exp.2 (neg_le_neg (hwM y).2)
      have h2 : Real.exp (- w x) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hwM x).1)
      have h3 : 0 < κ / 2 * n * Real.exp (-M) := by positivity
      calc Real.exp (- w x) / ∑ y ∈ C i ψ, Real.exp (- w y)
          ≤ 1 / (κ / 2 * n * Real.exp (-M)) := div_le_div₀ zero_le_one h2 h3 h1
        _ = K / n := by
          rw [hK, Real.exp_neg]
          field_simp
    · positivity
  have hmn : m ≤ n := by
    have := card_le_univ R
    rwa [Fintype.card_fin] at this
  obtain ⟨ψ, hψ1, hψ2⟩ := htrack n hn2 m hmn (ker C w) U (fun _ => ⟨0, hn4⟩)
    (h3_ker_nonneg C w) (fun i ψ => h3_ker_sum C w i ψ (hCne i ψ)) hker
    (fun i ψ ψ' h => by
      have h1 := hCd i ψ ψ' h
      funext x
      unfold ker
      rw [h1])
    hUi hUc hUcl hUin hload
  obtain ⟨φ', h1, h2⟩ := hfin ψ hψ1 (fun i hi => by
    have h3 := hψ2 i hi
    by_contra hc
    simp [ker, hc] at h3)
  refine ⟨D ∪ R, φ', subset_union_left, h1, h2, ?_⟩
  have h3 : (D ∪ R).card = D.card + R.card :=
    card_union_of_disjoint (disjoint_left.2 fun x hx hxR => hRD x hxR hx)
  have h4 : ((D ∪ R).card : ℝ) = D.card + (R.card : ℝ) := by rw [h3]; push_cast; rfl
  rw [h4, hRcR]
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/arxiv-2507.03676.R1.H2.R1.lean (via LTS Wiki)
lemma lower_bound (d : ℕ) (hd : 0 < d) (x : ℝ) (hx : ExtensionAt d x) :
    (d : ℝ) / (d + 1) ≤ x := by
  classical
  by_contra! hlt
  let γ := ((d : ℝ)/(d+1) - x) / 2
  have hγ : 0 < γ := by unfold γ; linarith
  obtain ⟨η, hη, N, hN⟩ := hx γ hγ
  obtain ⟨K,hK⟩ := exists_nat_gt (1 / γ)
  let k := K + N + 1
  let n := k * (d + 1)
  have hk : 0 < k := by unfold k; omega
  have hkn : k ≤ n := Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
  have hk1 : k + 1 ≤ n := by
    unfold n
    rw [Nat.mul_add, Nat.mul_one]
    have : 0 < k*d := Nat.mul_pos hk hd
    omega
  have hslack : (1:ℝ) ≤ γ * k := by
    have hak := (div_lt_iff₀ hγ).mp hK
    have hkk : (K:ℝ) ≤ k := by exact_mod_cast (show K ≤ k by unfold k; omega)
    nlinarith
  let A : Finset (Fin n) := (univ : Finset (Fin (k+1))).image (Fin.castLE hk1)
  have hA : A.card = k + 1 := by
    unfold A
    rw [ card_image_of_injective _ (Fin.castLE_injective hk1)]
    simp
  let G : SimpleGraph (Fin n) := {
    Adj := fun a b => a ≠ b ∧ (a ∉ A ∨ b ∉ A)
    symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  let E : Fin k × Fin (d+1) ≃ Fin n := finProdFinEquiv
  let H : SimpleGraph (Fin n) := {
    Adj := fun a b => a ≠ b ∧ (E.symm a).1 = (E.symm b).1
    symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have degG (a : Fin n) : (x + γ) * n ≤ ((G.neighborSet a).ncard : ℝ) := by
    have hc : ((G.neighborSet a)ᶜ).ncard ≤ k+1 := by
      by_cases ha : a ∈ A
      · rw [← hA, ← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard ?_
        intro b hb
        by_contra hb'
        exact hb ⟨fun he => hb' (he ▸ ha), Or.inr hb'⟩
      · have : ((G.neighborSet a)ᶜ) ⊆ {a} := by
          intro b hb
          by_contra h
          exact hb ⟨fun he => h he.symm, Or.inl ha⟩
        simpa using (Set.ncard_le_ncard this).trans (show ({a} : Set (Fin n)).ncard ≤ k+1 by simp)
    have hcount := Set.ncard_compl_add_ncard (G.neighborSet a)
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcount
    have hreal : (n:ℝ) ≤ k + 1 + ((G.neighborSet a).ncard:ℝ) := by
      exact_mod_cast (show n ≤ k + 1 + (G.neighborSet a).ncard by omega)
    have he : ((d:ℝ)/(d+1)) * n = n - (k:ℝ) := by
      dsimp [n]
      push_cast
      field_simp
      ring
    have hc' : (k:ℝ) ≤ n := by exact_mod_cast hkn
    have hsum : x + γ + γ = (d:ℝ)/(d+1) := by unfold γ; ring
    rw [← hsum] at he
    nlinarith
  have degH (a : Fin n) : (H.neighborSet a).ncard ≤ d := by
    let B := (univ : Finset (Fin (d+1))).erase (E.symm a).2
    have he : H.neighborSet a ⊆ (fun i => E ((E.symm a).1,i)) '' (B : Set (Fin (d+1))) := by
      intro b hb
      change a ≠ b ∧ (E.symm a).1 = (E.symm b).1 at hb
      refine ⟨(E.symm b).2, mem_erase.mpr ⟨?_, mem_univ _⟩, ?_⟩
      · intro h
        exact hb.1 (E.symm.injective (Prod.ext hb.2 h.symm))
      · rw [hb.2]
        exact E.apply_symm_apply _
    apply (Set.ncard_le_ncard he).trans
    apply (Set.ncard_image_le (Set.toFinite _)).trans
    simp [B]
  let f : ↥(∅ : Finset (Fin n)) ↪ Fin n := Function.Embedding.subtype _
  obtain ⟨g, h, -⟩ := hN n (le_trans (show N ≤ k by unfold k; omega) hkn) G H degG degH ∅ f
    (by simp; positivity) (by intro a; exact False.elim (notMem_empty _ a.property))
  have hg : Function.Surjective g := Finite.surjective_of_injective g.injective
  let e := Equiv.ofBijective g ⟨g.injective,hg⟩
  have hinj : Set.InjOn (fun x => (E.symm (e.symm x)).1) (A : Set (Fin n)) := by
    intro x hx y hy he
    by_contra hxy
    have adj := h _ _ (show H.Adj (e.symm x) (e.symm y) from
      ⟨fun h' => hxy (e.symm.injective h'), he⟩)
    change G.Adj (e (e.symm x)) (e (e.symm y)) at adj
    rw [e.apply_symm_apply, e.apply_symm_apply] at adj
    exact adj.2.elim (fun h' => h' hx) (fun h' => h' hy)
  have hsize := Finset.card_le_card_of_injOn (fun x => (E.symm (e.symm x)).1)
    (s := A) (t := univ) (fun _ _ => mem_univ _) hinj
  simp [hA] at hsize


lemma ncard_nbr {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (G.neighborSet v).ncard = (univ.filter fun u => G.Adj v u).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  simp

theorem upper (Δ : ℕ) (hΔ : 0 < Δ) : ExtensionAt Δ ((Δ : ℝ) / (Δ + 1)) := by
  intro γ₀ hγ₀
  have hΔ1 : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
  set γ : ℝ := min γ₀ (1 / (2 * ((Δ : ℝ) + 1))) with hγd
  have hγ : 0 < γ := lt_min hγ₀ (by positivity)
  have hγ' : γ ≤ 1 / (2 * ((Δ : ℝ) + 1)) := min_le_right _ _
  have hγ'' : γ ≤ γ₀ := min_le_left _ _
  obtain ⟨β, hβ, hnear⟩ := near Δ hΔ γ hγ hγ'
  obtain ⟨η, hη, c, hc, N1, hplant⟩ := plant Δ hΔ γ hγ hγ' β hβ
  obtain ⟨N2, hN2⟩ := hnear c hc
  refine ⟨η, hη, max N1 N2, fun n hn G H hG hH S f hS hf => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
  have hDns : Dns G (1 / ((Δ : ℝ) + 1) - γ) := by
    intro v
    have h1 := hG v
    rw [ncard_nbr] at h1
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun u => G.Adj v u)
    rw [card_univ, Fintype.card_fin] at h2
    have h3 : ((univ.filter fun u => G.Adj v u).card : ℝ) +
        ((univ.filter fun u => ¬ G.Adj v u).card : ℝ) = n := by exact_mod_cast h2
    have h4 : (Δ : ℝ) / (Δ + 1) = 1 - 1 / ((Δ : ℝ) + 1) := by field_simp; ring
    have h5 : γ * n ≤ γ₀ * n := mul_le_mul_of_nonneg_right hγ'' (Nat.cast_nonneg n)
    rw [h4] at h1
    linarith
  have hSp : Sprs H Δ := fun v => by
    have := hH v
    rwa [ncard_nbr] at this
  let f0 : Fin n → Fin n := fun x => if h : x ∈ S then f ⟨x, h⟩ else x
  have hf0 : ∀ x (h : x ∈ S), f0 x = f ⟨x, h⟩ := fun x h => by simp only [f0, dif_pos h]
  have hPE : PE G H S f0 := by
    refine ⟨fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
    · rw [hf0 a (mem_coe.1 ha), hf0 b (mem_coe.1 hb)] at hab
      exact congrArg Subtype.val (f.injective hab)
    · rw [hf0 a ha, hf0 b hb]
      exact hf ⟨a, ha⟩ ⟨b, hb⟩ hab
  obtain ⟨D, φ, J, hSD, hφf, hPD, hDc, hJD, hJS, hJN, hJi, hgood⟩ :=
    hplant n hn1 G H hDns hSp S f0 hPE hS
  obtain ⟨D', φ', hDD, hφ', hPD', hD'c⟩ := hN2 n hn2 G H hDns hSp D φ hPD hDc
  obtain ⟨g, hg1, hg2⟩ := switch (Δ := Δ) (n - D'.card) G H hSp D' φ' J hPD' (hJD.trans hDD)
    (fun v hv u huv => hDD (hJN v hv u huv)) hJi (by omega) (by
      intro y L hL
      have h1 := hgood y L hL
      have h2 : goodSet G H φ' J y L = goodSet G H φ J y L := by
        unfold goodSet
        refine filter_congr fun v hv => ?_
        rw [hφ' v (hJD hv)]
        refine and_congr_right fun _ => forall_congr' fun u => forall_congr' fun huv => ?_
        rw [hφ' u (hJN v hv u huv)]
      rw [h2]
      have h3 : D'.card ≤ n := by
        have := card_le_univ D'
        rwa [Fintype.card_fin] at this
      have h4 : ((n - D'.card : ℕ) : ℝ) ≤ ((goodSet G H φ J y L).card : ℝ) := by
        rw [Nat.cast_sub h3]
        linarith
      exact_mod_cast h4)
  refine ⟨g, hg1, fun x => ?_⟩
  have hx : x.val ∈ S := x.2
  rw [hg2 x.val (hDD (hSD hx)) (fun h => hJS _ h hx), hφ' _ (hSD hx), hφf _ hx, hf0 _ hx]

end L2S

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_03676.main := by
  intro Δ hΔ
  exact ⟨L2S.upper Δ hΔ, fun d hd => L2S.lower_bound Δ hΔ d hd⟩
