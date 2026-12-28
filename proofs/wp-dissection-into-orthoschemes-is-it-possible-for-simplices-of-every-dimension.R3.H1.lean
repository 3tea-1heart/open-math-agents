import OMAReductions.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R3
-- 基于 OrthoDev 形式化工作。数学证明参考 Martin Lotz, The orthoscheme dissection of a simplex (arXiv:2612.32687)。
section
namespace OrthoDev
open Set Finset
open scoped RealInnerProductSpace
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
open OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension
def IsOrthoschemeIn {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (n : ℕ) (S : Set V) : Prop :=
  ∃ v : Fin (n + 1) → V,
    (∀ i : Fin n, v i.succ - v i.castSucc ≠ 0) ∧
    (∀ i j : Fin n, i ≠ j → ⟪v i.succ - v i.castSucc, v j.succ - v j.castSucc⟫ = 0) ∧
    S = convexHull ℝ (Set.range v)
set_option maxHeartbeats 5000000 in
lemma vsub_zero_eq_sum_steps {V : Type*} [AddCommGroup V] {n : ℕ} (v : Fin (n + 1) → V)
    (j : Fin (n + 1)) :
    v j - v 0 = ∑ i : Fin n, if i.val < j.val then v i.succ - v i.castSucc else 0 := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hsplit : ∑ i : Fin n, (if i.val < j.succ.val then v i.succ - v i.castSucc else 0) =
        (∑ i : Fin n, if i.val < j.castSucc.val then v i.succ - v i.castSucc else 0) +
        (v j.succ - v j.castSucc) := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun i : Fin n => if i.val < j.succ.val then v i.succ - v i.castSucc else 0)
        (Finset.mem_univ j)]
      rw [← Finset.add_sum_erase Finset.univ
        (fun i : Fin n => if i.val < j.castSucc.val then v i.succ - v i.castSucc else 0)
        (Finset.mem_univ j)]
      have h1 : (if j.val < j.succ.val then v j.succ - v j.castSucc else 0) =
          v j.succ - v j.castSucc := by simp [Fin.val_succ]
      have h2 : (if j.val < j.castSucc.val then v j.succ - v j.castSucc else 0) = 0 := by
        simp [Fin.val_castSucc]
      rw [h1, h2, zero_add, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i.val ≠ j.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)
      have hiff : (i.val < j.succ.val) ↔ (i.val < j.castSucc.val) := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      by_cases hlt : i.val < j.castSucc.val
      · rw [if_pos (hiff.mpr hlt), if_pos hlt]
      · rw [if_neg (mt hiff.mp hlt), if_neg hlt]
    rw [hsplit, ← ih]
    abel
set_option maxHeartbeats 5000000 in
lemma affineIndependent_of_ortho_steps {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} (v : Fin (n + 1) → V)
    (hstep : ∀ i : Fin n, v i.succ - v i.castSucc ≠ 0)
    (horth : ∀ i j : Fin n, i ≠ j → ⟪v i.succ - v i.castSucc, v j.succ - v j.castSucc⟫ = 0) :
    AffineIndependent ℝ v := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0]
  have hli : LinearIndependent ℝ (fun i : Fin n => v i.succ - v i.castSucc) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hstep horth
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum_eq : ∑ j : Fin n, g ⟨j.succ, Fin.succ_ne_zero j⟩ • (v j.succ - v 0) = 0 := by
    have heq : (∑ j : {x : Fin (n + 1) // x ≠ 0}, g j • (v j.val - v 0)) =
        ∑ j : Fin n, g ⟨j.succ, Fin.succ_ne_zero j⟩ • (v j.succ - v 0) := by
      refine Fintype.sum_equiv
        { toFun := fun x => x.val.pred x.property
          invFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
          left_inv := fun x => by ext; simp [Fin.succ_pred]
          right_inv := fun i => by simp [Fin.pred_succ] } _ _ ?_
      intro x
      simp [Fin.succ_pred]
    simpa [vsub_eq_sub, heq] using hg
  have hsum_steps : ∑ i : Fin n, (∑ j : Fin n, if i ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ else 0) •
      (v i.succ - v i.castSucc) = 0 := by
    calc ∑ i : Fin n, (∑ j : Fin n, if i ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ else 0) •
          (v i.succ - v i.castSucc)
        = ∑ i : Fin n, ∑ j : Fin n,
          (if i ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ • (v i.succ - v i.castSucc) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
      _ = ∑ j : Fin n, ∑ i : Fin n,
          (if i ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ • (v i.succ - v i.castSucc) else 0) :=
          Finset.sum_comm
      _ = ∑ j : Fin n, g ⟨j.succ, Fin.succ_ne_zero j⟩ •
          (∑ i : Fin n, if i.val < j.succ.val then v i.succ - v i.castSucc else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hiff : i ≤ j ↔ i.val < j.succ.val := by
            simp only [Fin.le_iff_val_le_val, Fin.val_succ]
            omega
          by_cases h1 : i ≤ j
          · rw [if_pos h1, if_pos (hiff.mp h1)]
          · rw [if_neg h1, if_neg (mt hiff.mpr h1), smul_zero]
      _ = ∑ j : Fin n, g ⟨j.succ, Fin.succ_ne_zero j⟩ • (v j.succ - v 0) := by
          refine Finset.sum_congr rfl fun j _ => by rw [← vsub_zero_eq_sum_steps]
      _ = 0 := hsum_eq
  have hcoeff := (Fintype.linearIndependent_iff.mp hli) _ hsum_steps
  have hback : ∀ m : ℕ, (hm : m < n) →
      g ⟨⟨n - m, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this; omega⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      let idx : Fin n := ⟨n - 1 - m, by omega⟩
      have hcur := hcoeff idx
      rw [← Finset.add_sum_erase Finset.univ
        (fun j : Fin n => if idx ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ else 0)
        (Finset.mem_univ idx)] at hcur
      have htail : ∑ j ∈ Finset.univ.erase idx,
          (if idx ≤ j then g ⟨j.succ, Fin.succ_ne_zero j⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : j.val ≠ idx.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
        split_ifs with hle
        · have hgt : idx.val < j.val := by
            have := Fin.le_iff_val_le_val.mp hle
            omega
          have hm' : n - 1 - j.val < m := by
            change n - 1 - m < j.val at hgt
            omega
          have hih := ih (n - 1 - j.val) hm' (by omega)
          convert hih using 2
          ext
          show j.val + 1 = n - (n - 1 - j.val)
          omega
        · rfl
      rw [htail, add_zero] at hcur
      simp only [le_refl, ite_true] at hcur
      convert hcur using 2
      ext
      show n - m = idx.val + 1
      change n - m = (n - 1 - m) + 1
      omega
  intro ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hx
  have := hback (n - 1 - k.val) (by omega)
  convert this using 2
  ext
  show k.val + 1 = n - (n - 1 - k.val)
  omega
end OrthoDev
end
section
namespace OrthoDev
open Set Finset
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma bary_unique {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} {v : Fin m → V} (hv : AffineIndependent ℝ v)
    {w₁ w₂ : Fin m → ℝ}
    (hs₁ : ∑ i, w₁ i = 1) (hs₂ : ∑ i, w₂ i = 1)
    (heq : ∑ i, w₁ i • v i = ∑ i, w₂ i • v i) :
    w₁ = w₂ := by
  cases m with
  | zero => funext i; exact Fin.elim0 i
  | succ n =>
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp hv
    have hsum : ∑ i : {x : Fin (n + 1) // x ≠ 0}, (w₁ i.val - w₂ i.val) • (v i.val -ᵥ v 0) = 0 := by
      have hsub : ∑ i : Fin (n + 1), (w₁ i - w₂ i) • (v i - v 0) = 0 := by
        calc ∑ i : Fin (n + 1), (w₁ i - w₂ i) • (v i - v 0)
            = (∑ i : Fin (n + 1), w₁ i • v i - ∑ i : Fin (n + 1), w₂ i • v i) -
              (∑ i : Fin (n + 1), w₁ i - ∑ i : Fin (n + 1), w₂ i) • v 0 := by
              simp_rw [sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
              abel
          _ = 0 := by rw [heq, hs₁, hs₂]; simp
      rw [← Finset.add_sum_erase Finset.univ
        (fun i : Fin (n + 1) => (w₁ i - w₂ i) • (v i - v 0)) (Finset.mem_univ 0)] at hsub
      simp only [sub_self, smul_zero, zero_add] at hsub
      have heqv : (∑ i : {x : Fin (n + 1) // x ≠ 0}, (w₁ i.val - w₂ i.val) • (v i.val -ᵥ v 0)) =
          ∑ i ∈ Finset.univ.erase 0, (w₁ i - w₂ i) • (v i - v 0) := by
        refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ x.val⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro b hb
          exact ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩
        · intro x _; simp [vsub_eq_sub]
      rw [heqv, hsub]
    have hcoeff := (Fintype.linearIndependent_iff.mp hli) _ hsum
    funext i
    by_cases hi : i = 0
    · subst hi
      have hother : ∀ j ∈ Finset.univ.erase (0 : Fin (n + 1)), w₁ j = w₂ j := by
        intro j hj
        exact sub_eq_zero.mp (hcoeff ⟨j, (Finset.mem_erase.mp hj).1⟩)
      have h1 := (Finset.add_sum_erase Finset.univ w₁ (Finset.mem_univ 0)).symm
      have h2 := (Finset.add_sum_erase Finset.univ w₂ (Finset.mem_univ 0)).symm
      rw [hs₁] at h1; rw [hs₂] at h2
      have hse : ∑ j ∈ Finset.univ.erase 0, w₁ j = ∑ j ∈ Finset.univ.erase 0, w₂ j :=
        Finset.sum_congr rfl hother
      linarith
    · exact sub_eq_zero.mp (hcoeff ⟨i, hi⟩)
def orthoPoint {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V) (t : Fin n → ℝ) : V :=
  v 0 + ∑ i : Fin n, t i • (v i.succ - v i.castSucc)
def pathOfBary {n : ℕ} (w : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin (n + 1), if i.val < j.val then w j else 0
set_option maxHeartbeats 5000000 in
lemma orthoPoint_pathOfBary {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V) (w : Fin (n + 1) → ℝ) (hw : ∑ j, w j = 1) :
    orthoPoint v (pathOfBary w) = ∑ j : Fin (n + 1), w j • v j := by
  unfold orthoPoint pathOfBary
  calc v 0 + ∑ i : Fin n, (∑ j : Fin (n + 1), if i.val < j.val then w j else 0) •
          (v i.succ - v i.castSucc)
      = v 0 + ∑ i : Fin n, ∑ j : Fin (n + 1),
          (if i.val < j.val then w j • (v i.succ - v i.castSucc) else 0) := by
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
    _ = v 0 + ∑ j : Fin (n + 1), ∑ i : Fin n,
          (if i.val < j.val then w j • (v i.succ - v i.castSucc) else 0) := by
        congr 1; exact Finset.sum_comm
    _ = v 0 + ∑ j : Fin (n + 1), w j • (v j - v 0) := by
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        rw [vsub_zero_eq_sum_steps v j, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
    _ = (1 - ∑ j : Fin (n + 1), w j) • v 0 + ∑ j : Fin (n + 1), w j • v j := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        rw [sub_smul, one_smul]; abel
    _ = ∑ j : Fin (n + 1), w j • v j := by rw [hw]; simp
def baryOfPath {n : ℕ} (t : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  (if h : 0 < j.val then t ⟨j.val - 1, by omega⟩ else 1) -
  (if h : j.val < n then t ⟨j.val, h⟩ else 0)
set_option maxHeartbeats 5000000 in
lemma sum_baryOfPath {n : ℕ} (t : Fin n → ℝ) : ∑ j : Fin (n + 1), baryOfPath t j = 1 := by
  induction n with
  | zero => simp [baryOfPath]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : baryOfPath t (Fin.last (m + 1)) = t (Fin.last m) := by
      simp [baryOfPath, Fin.last]
    have hrest : ∑ j : Fin (m + 1), baryOfPath t j.castSucc =
        (∑ j : Fin (m + 1), baryOfPath (fun i : Fin m => t i.castSucc) j) - t (Fin.last m) := by
      rw [Fin.sum_univ_castSucc (n := m)]
      rw [Fin.sum_univ_castSucc (n := m)]
      have heq_init : ∀ j : Fin m,
          baryOfPath t j.castSucc.castSucc = baryOfPath (fun i : Fin m => t i.castSucc) j.castSucc := by
        intro j
        simp only [baryOfPath, Fin.val_castSucc]
        have hlt : j.val < m := j.isLt
        have hlt' : j.val < m + 1 := by omega
        rw [dif_pos hlt', dif_pos hlt]
        congr 1
      have hlast_m : baryOfPath t (Fin.last m).castSucc =
          baryOfPath (fun i : Fin m => t i.castSucc) (Fin.last m) - t (Fin.last m) := by
        simp only [baryOfPath, Fin.val_castSucc, Fin.val_last]
        have hlt : m < m + 1 := by omega
        rw [dif_pos hlt, dif_neg (lt_irrefl m)]
        congr 1
        · split_ifs with h0 <;> simp
      rw [hlast_m]
      have hsum_eq : ∑ j : Fin m, baryOfPath t j.castSucc.castSucc =
          ∑ j : Fin m, baryOfPath (fun i : Fin m => t i.castSucc) j.castSucc :=
        Finset.sum_congr rfl fun j _ => heq_init j
      linarith
    rw [hrest, hlast, ih]
    ring
set_option maxHeartbeats 5000000 in
lemma pathOfBary_baryOfPath {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    pathOfBary (baryOfPath t) i = t i := by
  unfold pathOfBary
  have haux : ∀ k : ℕ, (hk : i.val + k < n + 1) →
      ∑ j : Fin (n + 1), (if i.val < j.val ∧ j.val ≤ i.val + k then baryOfPath t j else 0) =
      t i - (if h : i.val + k < n then t ⟨i.val + k, h⟩ else 0) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hzero : ∑ j : Fin (n + 1),
          (if i.val < j.val ∧ j.val ≤ i.val + 0 then baryOfPath t j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => if_neg (by omega)
      rw [hzero]
      simp [Fin.eta]
    | succ k ih =>
      intro hk
      let j₀ : Fin (n + 1) := ⟨i.val + k + 1, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hj0 : (if i.val < j₀.val ∧ j₀.val ≤ i.val + (k + 1) then baryOfPath t j₀ else 0) =
          t ⟨i.val + k, by omega⟩ - (if h : i.val + k + 1 < n then t ⟨i.val + k + 1, h⟩ else 0) := by
        rw [if_pos (by change i.val < i.val + k + 1 ∧ i.val + k + 1 ≤ i.val + (k + 1); omega)]
        simp only [baryOfPath, j₀]
        rw [dif_pos (by omega)]
        congr 1
      have hrest : ∑ j ∈ Finset.univ.erase j₀,
          (if i.val < j.val ∧ j.val ≤ i.val + (k + 1) then baryOfPath t j else 0) =
          ∑ j : Fin (n + 1),
          (if i.val < j.val ∧ j.val ≤ i.val + k then baryOfPath t j else 0) := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun j : Fin (n + 1) => if i.val < j.val ∧ j.val ≤ i.val + k then baryOfPath t j else 0)
          (Finset.mem_univ j₀)]
        rw [if_neg (by change ¬(i.val < i.val + k + 1 ∧ i.val + k + 1 ≤ i.val + k); omega), zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j.val ≠ i.val + k + 1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
        have hiff : (i.val < j.val ∧ j.val ≤ i.val + (k + 1)) ↔ (i.val < j.val ∧ j.val ≤ i.val + k) := by omega
        by_cases hc : i.val < j.val ∧ j.val ≤ i.val + k
        · rw [if_pos (hiff.mpr hc), if_pos hc]
        · rw [if_neg (mt hiff.mp hc), if_neg hc]
      have hlt_k : i.val + k < n := by omega
      rw [hj0, hrest, ih (by omega), dif_pos hlt_k]
      have hcomm : i.val + (k + 1) = i.val + k + 1 := by omega
      by_cases hlt : i.val + k + 1 < n
      · rw [dif_pos hlt, dif_pos (by omega)]
        have : (⟨i.val + (k + 1), by omega⟩ : Fin n) = ⟨i.val + k + 1, hlt⟩ := Fin.ext hcomm
        rw [this]; ring
      · rw [dif_neg hlt, dif_neg (by omega)]; ring
  have hspec := haux (n - i.val) (by omega)
  have heq : ∑ j : Fin (n + 1), (if i.val < j.val then baryOfPath t j else 0) =
      ∑ j : Fin (n + 1), (if i.val < j.val ∧ j.val ≤ i.val + (n - i.val) then baryOfPath t j else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val ≤ i.val + (n - i.val) := by omega
    by_cases hlt : i.val < j.val
    · rw [if_pos hlt, if_pos ⟨hlt, hj⟩]
    · rw [if_neg hlt, if_neg (fun h => hlt h.1)]
  rw [heq, hspec, dif_neg (by omega), sub_zero]
set_option maxHeartbeats 5000000 in
lemma orthoscheme_interior_projects_to_relint
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} (v : Fin (n + 1) → V)
    (hstep : ∀ i : Fin n, v i.succ - v i.castSucc ≠ 0)
    (horth : ∀ i j : Fin n, i ≠ j → ⟪v i.succ - v i.castSucc, v j.succ - v j.castSucc⟫ = 0)
    (t : Fin n → ℝ)
    (ht_pos : ∀ i : Fin n, 0 < t i)
    (ht_lt_one : ∀ i : Fin n, t i < 1)
    (ht_anti : StrictAnti t)
    (I : Finset (Fin (n + 1))) (hI : I.Nonempty) :
    ∃ (μ : Fin (n + 1) → ℝ),
      (∀ a ∈ I, 0 < μ a) ∧
      (∀ a ∉ I, μ a = 0) ∧
      (∑ a : Fin (n + 1), μ a = 1) ∧
      ∀ a ∈ I, ∀ b ∈ I,
        ⟪(∑ x : Fin (n + 1), μ x • v x) - orthoPoint v t, v a - v b⟫ = 0 := by
  set k := I.card - 1
  have hk : I.card = k + 1 := by
    have := hI.card_pos; omega
  let e : Fin (k + 1) ↪o Fin (n + 1) := I.orderEmbOfFin hk
  let u : Fin n → V := fun i => v i.succ - v i.castSucc
  let B : Fin k → Finset (Fin n) := fun r =>
    Finset.univ.filter (fun i : Fin n => (e r.castSucc).val ≤ i.val ∧ i.val < (e r.succ).val)
  have hB_nonempty : ∀ r : Fin k, (B r).Nonempty := by
    intro r
    have hlt : (e r.castSucc).val < (e r.succ).val := e.strictMono (by simp [Fin.lt_def])
    exact ⟨⟨(e r.castSucc).val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlt⟩⟩
  have hB_wpos : ∀ r : Fin k, 0 < ∑ i ∈ B r, ‖u i‖ ^ 2 := by
    intro r
    obtain ⟨i₀, hi₀⟩ := hB_nonempty r
    have hterm : 0 < ‖u i₀‖ ^ 2 := by positivity [hstep i₀]
    have hle : ‖u i₀‖ ^ 2 ≤ ∑ i ∈ B r, ‖u i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2) (fun i _ => sq_nonneg ‖u i‖) hi₀
    linarith
  let sStar : Fin k → ℝ := fun r =>
    (∑ i ∈ B r, t i * ‖u i‖ ^ 2) / (∑ i ∈ B r, ‖u i‖ ^ 2)
  have hs_pos : ∀ r : Fin k, 0 < sStar r := by
    intro r
    refine div_pos ?_ (hB_wpos r)
    obtain ⟨i₀, hi₀⟩ := hB_nonempty r
    have hterm : 0 < t i₀ * ‖u i₀‖ ^ 2 := mul_pos (ht_pos i₀) (by positivity [hstep i₀])
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun i => t i * ‖u i‖ ^ 2)
        (fun i _ => mul_nonneg (le_of_lt (ht_pos i)) (sq_nonneg ‖u i‖)) hi₀)
  have hs_lt_one : ∀ r : Fin k, sStar r < 1 := by
    intro r
    rw [div_lt_one (hB_wpos r)]
    obtain ⟨i₀, hi₀⟩ := hB_nonempty r
    refine Finset.sum_lt_sum ?_ ⟨i₀, hi₀, ?_⟩
    · intro i _
      have := ht_lt_one i
      nlinarith [sq_nonneg ‖u i‖]
    · have := ht_lt_one i₀
      have hpos : 0 < ‖u i₀‖ ^ 2 := by positivity [hstep i₀]
      nlinarith
  have hs_anti : StrictAnti sStar := by
    intro r₁ r₂ hr
    have hr_le : r₁.succ ≤ r₂.castSucc := by
      simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      exact Fin.lt_def.mp hr
    have h1_lt : (e r₁.castSucc).val < (e r₁.succ).val := e.strictMono (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)
    let tmid : ℝ := t ⟨(e r₁.succ).val - 1, by
      have h2 := (e r₁.succ).isLt; omega⟩
    have hge : tmid ≤ sStar r₁ := by
      rw [le_div_iff₀ (hB_wpos r₁), Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hhi := (Finset.mem_filter.mp hi).2.2
      have hti : tmid ≤ t i := ht_anti.antitone (by
        change i.val ≤ (e r₁.succ).val - 1; omega)
      nlinarith [sq_nonneg ‖u i‖]
    have hlt : sStar r₂ < tmid := by
      rw [div_lt_iff₀ (hB_wpos r₂), Finset.mul_sum]
      obtain ⟨i₀, hi₀⟩ := hB_nonempty r₂
      have hbound : (e r₁.succ).val ≤ (e r₂.castSucc).val := e.monotone hr_le
      refine Finset.sum_lt_sum ?_ ⟨i₀, hi₀, ?_⟩
      · intro i hi
        have hlo := (Finset.mem_filter.mp hi).2.1
        have hti : t i < tmid := ht_anti (by
          change (e r₁.succ).val - 1 < i.val; omega)
        nlinarith [sq_nonneg ‖u i‖]
      · have hlo := (Finset.mem_filter.mp hi₀).2.1
        have hti : t i₀ < tmid := ht_anti (by
          change (e r₁.succ).val - 1 < i₀.val; omega)
        have hpos : 0 < ‖u i₀‖ ^ 2 := by positivity [hstep i₀]
        nlinarith
    linarith
  let ν : Fin (k + 1) → ℝ := baryOfPath sStar
  have hν_pos : ∀ a : Fin (k + 1), 0 < ν a := by
    intro a
    simp only [ν, baryOfPath]
    by_cases h0 : 0 < a.val
    · rw [dif_pos h0]
      by_cases hlt : a.val < k
      · rw [dif_pos hlt]
        have := hs_anti (show (⟨a.val - 1, by omega⟩ : Fin k) < ⟨a.val, hlt⟩ by
          change a.val - 1 < a.val; omega)
        linarith
      · rw [dif_neg hlt, sub_zero]
        exact hs_pos _
    · rw [dif_neg h0]
      by_cases hlt : a.val < k
      · rw [dif_pos hlt]
        linarith [hs_lt_one ⟨a.val, hlt⟩]
      · rw [dif_neg hlt]; norm_num
  have hν_sum : ∑ a : Fin (k + 1), ν a = 1 := sum_baryOfPath sStar
  let μ : Fin (n + 1) → ℝ := fun x => ∑ a : Fin (k + 1), if e a = x then ν a else 0
  have hμ_apply : ∀ a : Fin (k + 1), μ (e a) = ν a := by
    intro a
    simp only [μ]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [e.injective.ne hb]
    · intro h; exact (h (Finset.mem_univ a)).elim
  have hμ_mem : ∀ x ∈ I, 0 < μ x := by
    intro x hx
    have hrange : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨a, rfl⟩ := hrange
    rw [hμ_apply]; exact hν_pos a
  have hμ_not_mem : ∀ x ∉ I, μ x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]
    intro heq
    apply hx; rw [← heq]
    exact Finset.orderEmbOfFin_mem I hk a
  have hμ_sum : ∑ x : Fin (n + 1), μ x = 1 := by
    calc ∑ x : Fin (n + 1), ∑ a : Fin (k + 1), (if e a = x then ν a else 0)
        = ∑ a : Fin (k + 1), ∑ x : Fin (n + 1), (if e a = x then ν a else 0) := Finset.sum_comm
      _ = ∑ a : Fin (k + 1), ν a := Finset.sum_congr rfl fun a _ => by simp
      _ = 1 := hν_sum
  have hpath_const : ∀ r : Fin k, ∀ i ∈ B r, pathOfBary μ i = sStar r := by
    intro r i hi
    obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hi).2
    have hsum_eq : pathOfBary μ i = ∑ a : Fin (k + 1), if r.val < a.val then ν a else 0 := by
      calc pathOfBary μ i
          = ∑ x : Fin (n + 1), if i.val < x.val then
              (∑ a : Fin (k + 1), if e a = x then ν a else 0) else 0 := rfl
        _ = ∑ x : Fin (n + 1), ∑ a : Fin (k + 1),
              if i.val < x.val ∧ e a = x then ν a else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs with hx
            · refine Finset.sum_congr rfl fun a _ => by simp [hx]
            · symm; refine Finset.sum_eq_zero fun a _ => by simp [hx]
        _ = ∑ a : Fin (k + 1), ∑ x : Fin (n + 1),
              if i.val < x.val ∧ e a = x then ν a else 0 := Finset.sum_comm
        _ = ∑ a : Fin (k + 1), if i.val < (e a).val then ν a else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single (e a)]
            · simp
            · intro x _ hx; rw [if_neg (fun h => hx h.2.symm)]
            · intro h; exact (h (Finset.mem_univ _)).elim
        _ = ∑ a : Fin (k + 1), if r.val < a.val then ν a else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hiff : i.val < (e a).val ↔ r.val < a.val := by
              constructor
              · intro h
                by_contra hle; push Not at hle
                have := e.monotone (show a ≤ r.castSucc by simp [Fin.le_iff_val_le_val]; exact hle)
                have : (e a).val ≤ (e r.castSucc).val := this
                omega
              · intro h
                have := e.monotone (show r.succ ≤ a by simp [Fin.le_iff_val_le_val]; exact h)
                have : (e r.succ).val ≤ (e a).val := this
                omega
            by_cases h : r.val < a.val
            · rw [if_pos (hiff.mpr h), if_pos h]
            · rw [if_neg (mt hiff.mp h), if_neg h]
    rw [hsum_eq]
    exact pathOfBary_baryOfPath sStar r
  have hdiff_eq : (∑ x : Fin (n + 1), μ x • v x) - orthoPoint v t =
      ∑ i : Fin n, (pathOfBary μ i - t i) • u i := by
    rw [← orthoPoint_pathOfBary v μ hμ_sum]
    unfold orthoPoint
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [sub_smul]
  have hblock_zero : ∀ r : Fin k, ∑ i ∈ B r, (pathOfBary μ i - t i) * ‖u i‖ ^ 2 = 0 := by
    intro r
    calc ∑ i ∈ B r, (pathOfBary μ i - t i) * ‖u i‖ ^ 2
        = ∑ i ∈ B r, (sStar r - t i) * ‖u i‖ ^ 2 :=
          Finset.sum_congr rfl fun i hi => by rw [hpath_const r i hi]
      _ = sStar r * (∑ i ∈ B r, ‖u i‖ ^ 2) - ∑ i ∈ B r, t i * ‖u i‖ ^ 2 := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 0 := by
          simp only [sStar]
          rw [div_mul_cancel₀ _ (ne_of_gt (hB_wpos r)), sub_self]
  have horth_step_adj : ∀ r : Fin k,
      ⟪(∑ x : Fin (n + 1), μ x • v x) - orthoPoint v t, v (e r.succ) - v (e r.castSucc)⟫ = 0 := by
    intro r
    rw [hdiff_eq]
    have hvec : v (e r.succ) - v (e r.castSucc) = ∑ i ∈ B r, u i := by
      have h1 := vsub_zero_eq_sum_steps v (e r.succ)
      have h2 := vsub_zero_eq_sum_steps v (e r.castSucc)
      have hsub : v (e r.succ) - v (e r.castSucc) = (v (e r.succ) - v 0) - (v (e r.castSucc) - v 0) := by abel
      rw [hsub, h1, h2, ← Finset.sum_sub_distrib]
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hle : (e r.castSucc).val ≤ (e r.succ).val := le_of_lt (e.strictMono (by simp [Fin.lt_def]))
      by_cases h1 : i.val < (e r.succ).val
      · by_cases h2 : i.val < (e r.castSucc).val
        · rw [if_neg (by omega), if_pos h1, if_pos h2, sub_self]
        · rw [if_pos ⟨by omega, h1⟩, if_pos h1, if_neg h2, sub_zero]
      · rw [if_neg (by omega), if_neg h1, if_neg (by omega), sub_self]
    rw [hvec, inner_sum]
    calc ∑ j ∈ B r, ⟪∑ i : Fin n, (pathOfBary μ i - t i) • u i, u j⟫
        = ∑ j ∈ B r, (pathOfBary μ j - t j) * ‖u j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sum_inner, Finset.sum_eq_single j]
          · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
          · intro i _ hij
            rw [real_inner_smul_left, horth i j hij, mul_zero]
          · intro h; exact (h (Finset.mem_univ j)).elim
      _ = 0 := hblock_zero r
  have horth_from_zero : ∀ a : Fin (k + 1),
      ⟪(∑ x : Fin (n + 1), μ x • v x) - orthoPoint v t, v (e a) - v (e 0)⟫ = 0 := by
    intro a
    induction a using Fin.induction with
    | zero => simp
    | succ r ih =>
      have : v (e r.succ) - v (e 0) = (v (e r.succ) - v (e r.castSucc)) + (v (e r.castSucc) - v (e 0)) := by abel
      rw [this, inner_add_right, horth_step_adj r, ih, add_zero]
  refine ⟨μ, hμ_mem, hμ_not_mem, hμ_sum, ?_⟩
  intro a ha b hb
  have ha' : a ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact ha
  have hb' : b ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hb
  obtain ⟨a₀, rfl⟩ := ha'
  obtain ⟨b₀, rfl⟩ := hb'
  have : v (e a₀) - v (e b₀) = (v (e a₀) - v (e 0)) - (v (e b₀) - v (e 0)) := by abel
  rw [this, inner_sub_right, horth_from_zero a₀, horth_from_zero b₀, sub_self]
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter
open scoped RealInnerProductSpace Topology
set_option maxHeartbeats 5000000 in
lemma exists_gram_solution_tendsto
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m : ℕ} {u : ℕ → Fin m → V} {u₀ : Fin m → V}
    {y : ℕ → V} {y₀ : V} {α₀ : Fin m → ℝ}
    (hli : LinearIndependent ℝ u₀)
    (hu : ∀ q : Fin m, Tendsto (fun j => u j q) atTop (𝓝 (u₀ q)))
    (hy : Tendsto y atTop (𝓝 y₀))
    (hα₀ : ∀ p : Fin m, ⟪(∑ q : Fin m, α₀ q • u₀ q) - y₀, u₀ p⟫ = 0) :
    ∃ α : ℕ → Fin m → ℝ,
      Tendsto α atTop (𝓝 α₀) ∧
      ∀ᶠ j in atTop, ∀ p : Fin m, ⟪(∑ q : Fin m, α j q • u j q) - y j, u j p⟫ = 0 := by
  cases m with
  | zero =>
    refine ⟨fun _ => Fin.elim0, ?_, Filter.Eventually.of_forall fun _ p => Fin.elim0 p⟩
    have : α₀ = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst this
    exact tendsto_const_nhds
  | succ k =>
    let g : ℕ → Fin (k + 1) → Fin (k + 1) → ℝ := fun j p q => ⟪u j p, u j q⟫
    let g₀ : Fin (k + 1) → Fin (k + 1) → ℝ := fun p q => ⟪u₀ p, u₀ q⟫
    let rhs : ℕ → Fin (k + 1) → ℝ := fun j p => ⟪y j, u j p⟫
    let rhs₀ : Fin (k + 1) → ℝ := fun p => ⟪y₀, u₀ p⟫
    let G : ℕ → (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) := fun j =>
      { toFun := fun α p => ∑ q : Fin (k + 1), g j p q * α q
        map_add' := fun a b => by funext p; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring }
    let G₀ : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
      { toFun := fun α p => ∑ q : Fin (k + 1), g₀ p q * α q
        map_add' := fun a b => by funext p; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring }
    have hg_tend : ∀ p q : Fin (k + 1), Tendsto (fun j => g j p q) atTop (𝓝 (g₀ p q)) :=
      fun p q => (hu p).inner (hu q)
    have hrhs_tend : ∀ p : Fin (k + 1), Tendsto (fun j => rhs j p) atTop (𝓝 (rhs₀ p)) :=
      fun p => hy.inner (hu p)
    have hG₀_inj : Function.Injective G₀ := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      let w : V := ∑ q : Fin (k + 1), a q • u₀ q
      have hw_norm : ‖w‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        change ⟪∑ p, a p • u₀ p, ∑ q, a q • u₀ q⟫ = 0
        rw [sum_inner]
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [real_inner_smul_left, inner_sum]
        have hrow := congrFun ha p
        simp only [G₀, LinearMap.coe_mk, AddHom.coe_mk, g₀, Pi.zero_apply] at hrow
        have hrow' : ∑ q, ⟪u₀ p, a q • u₀ q⟫ = 0 := by
          simpa [real_inner_smul_right, mul_comm] using hrow
        rw [hrow', mul_zero]
      have hw_zero : w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg w])
      have h0 := (Fintype.linearIndependent_iff.mp hli) a hw_zero
      funext q; exact h0 q
    have hG₀_bij : Function.Bijective G₀ := ⟨hG₀_inj, LinearMap.surjective_of_injective hG₀_inj⟩
    let eG₀ : (Fin (k + 1) → ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ) :=
      (LinearEquiv.ofBijective G₀ hG₀_bij).toContinuousLinearEquiv
    set M : ℝ := ‖(eG₀.symm : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ))‖ + 1
    have hM_pos : 0 < M := by have := norm_nonneg (eG₀.symm : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ)); linarith
    have hlower : ∀ a : Fin (k + 1) → ℝ, ‖a‖ ≤ M * ‖G₀ a‖ := by
      intro a
      have h1 : ‖a‖ = ‖eG₀.symm (G₀ a)‖ := by congr 1; exact (eG₀.symm_apply_apply a).symm
      rw [h1]
      calc ‖(eG₀.symm : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ)) (G₀ a)‖
          ≤ ‖(eG₀.symm : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ))‖ * ‖G₀ a‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖G₀ a‖ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
    have hG₀_α₀ : G₀ α₀ = rhs₀ := by
      funext p
      have hp := hα₀ p
      rw [inner_sub_left, sum_inner] at hp
      simp only [G₀, LinearMap.coe_mk, AddHom.coe_mk, g₀, rhs₀]
      have hcomm : ∑ q : Fin (k + 1), ⟪u₀ p, u₀ q⟫ * α₀ q =
          ∑ q : Fin (k + 1), ⟪α₀ q • u₀ q, u₀ p⟫ := by
        refine Finset.sum_congr rfl fun q _ => by
          rw [real_inner_smul_left, real_inner_comm, mul_comm]
      rw [hcomm]; linarith
    set δg : ℝ := 1 / (2 * M * ((k : ℝ) + 1))
    have hδg_pos : 0 < δg := div_pos one_pos (by positivity)
    have hev_g : ∀ᶠ j in atTop, ∀ p q : Fin (k + 1), |g j p q - g₀ p q| < δg := by
      rw [Filter.eventually_all]; intro p
      rw [Filter.eventually_all]; intro q
      have hsub : Tendsto (fun j => |g j p q - g₀ p q|) atTop (𝓝 0) := by
        simpa using ((hg_tend p q).sub_const (g₀ p q)).abs
      exact hsub.eventually (Iio_mem_nhds hδg_pos)
    have hev_lower : ∀ᶠ j in atTop, ∀ a : Fin (k + 1) → ℝ, ‖a‖ ≤ 2 * M * ‖G j a‖ := by
      refine hev_g.mono fun j hj a => ?_
      have hdiff : ‖G j a - G₀ a‖ ≤ (1 / (2 * M)) * ‖a‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
        change |∑ q, g j p q * a q - ∑ q, g₀ p q * a q| ≤ _
        rw [← Finset.sum_sub_distrib]
        calc |∑ q, (g j p q * a q - g₀ p q * a q)|
            ≤ ∑ q, |g j p q * a q - g₀ p q * a q| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ q, |g j p q - g₀ p q| * |a q| :=
              Finset.sum_congr rfl fun q _ => by rw [← sub_mul, abs_mul]
          _ ≤ ∑ _q : Fin (k + 1), δg * ‖a‖ := by
              refine Finset.sum_le_sum fun q _ => mul_le_mul (hj p q).le ?_ (abs_nonneg _) hδg_pos.le
              have := norm_le_pi_norm a q; rwa [Real.norm_eq_abs] at this
          _ = ((k : ℝ) + 1) * (δg * ‖a‖) := by simp
          _ = (1 / (2 * M)) * ‖a‖ := by
              simp only [δg]
              have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
              have hMne : M ≠ 0 := hM_pos.ne'
              field_simp
      have htri : ‖G₀ a‖ ≤ ‖G j a‖ + ‖G j a - G₀ a‖ := by
        calc ‖G₀ a‖ = ‖G j a - (G j a - G₀ a)‖ := by congr 1; abel
          _ ≤ ‖G j a‖ + ‖G j a - G₀ a‖ := norm_sub_le _ _
      have h1 := hlower a
      have h3 : M * (1 / (2 * M)) = 1 / 2 := by field_simp [hM_pos.ne']
      nlinarith [norm_nonneg a, norm_nonneg (G j a)]
    classical
    let α : ℕ → Fin (k + 1) → ℝ := fun j =>
      if h : ∀ a : Fin (k + 1) → ℝ, ‖a‖ ≤ 2 * M * ‖G j a‖ then
        have hinj : Function.Injective (G j) := by
          rw [injective_iff_map_eq_zero]
          intro a ha
          have := h a; rw [ha, norm_zero, mul_zero] at this
          exact norm_eq_zero.mp (le_antisymm this (norm_nonneg a))
        (LinearMap.surjective_of_injective hinj (rhs j)).choose
      else α₀
    have hα_sol : ∀ᶠ j in atTop, G j (α j) = rhs j := by
      refine hev_lower.mono fun j hj => ?_
      simp only [α, dif_pos hj]
      have hinj : Function.Injective (G j) := by
        rw [injective_iff_map_eq_zero]
        intro a ha
        have := hj a; rw [ha, norm_zero, mul_zero] at this
        exact norm_eq_zero.mp (le_antisymm this (norm_nonneg a))
      exact (LinearMap.surjective_of_injective hinj (rhs j)).choose_spec
    have hα_tend : Tendsto α atTop (𝓝 α₀) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have h1 : ∀ᶠ j in atTop, ‖rhs j - rhs₀‖ < η / (4 * M) := by
        have ht : Tendsto (fun j => ‖rhs j - rhs₀‖) atTop (𝓝 0) := by
          have : Tendsto rhs atTop (𝓝 rhs₀) := tendsto_pi_nhds.mpr hrhs_tend
          simpa using (this.sub_const rhs₀).norm
        exact ht.eventually (Iio_mem_nhds (div_pos hη (by positivity)))
      have h2 : ∀ᶠ j in atTop, ‖G j α₀ - G₀ α₀‖ < η / (4 * M) := by
        have ht : Tendsto (fun j => G j α₀) atTop (𝓝 (G₀ α₀)) := by
          refine tendsto_pi_nhds.mpr fun p => ?_
          change Tendsto (fun j => ∑ q, g j p q * α₀ q) atTop (𝓝 (∑ q, g₀ p q * α₀ q))
          exact tendsto_finsetSum _ fun q _ => (hg_tend p q).mul_const (α₀ q)
        have ht' : Tendsto (fun j => ‖G j α₀ - G₀ α₀‖) atTop (𝓝 0) := by
          simpa using (ht.sub_const (G₀ α₀)).norm
        exact ht'.eventually (Iio_mem_nhds (div_pos hη (by positivity)))
      have hall := hev_lower.and (hα_sol.and (h1.and h2))
      rw [Filter.eventually_atTop] at hall
      obtain ⟨N, hN⟩ := hall
      refine ⟨N, fun j hj => ?_⟩
      obtain ⟨hlow, hsol, hr, hGa⟩ := hN j hj
      rw [dist_eq_norm]
      have hres : G j (α j - α₀) = (rhs j - rhs₀) - (G j α₀ - G₀ α₀) := by
        rw [map_sub, hsol, ← hG₀_α₀]; abel
      have hbound := hlow (α j - α₀)
      rw [hres] at hbound
      have htri : ‖(rhs j - rhs₀) - (G j α₀ - G₀ α₀)‖ ≤ ‖rhs j - rhs₀‖ + ‖G j α₀ - G₀ α₀‖ :=
        norm_sub_le _ _
      have h3 : 2 * M * (η / (4 * M) + η / (4 * M)) = η := by field_simp [hM_pos.ne']; ring
      nlinarith [hM_pos]
    refine ⟨α, hα_tend, hα_sol.mono fun j hsol p => ?_⟩
    rw [inner_sub_left, sum_inner]
    have hrow := congrFun hsol p
    simp only [G, LinearMap.coe_mk, AddHom.coe_mk, g, rhs] at hrow
    have hcomm : ∑ q : Fin (k + 1), ⟪α j q • u j q, u j p⟫ =
        ∑ q : Fin (k + 1), ⟪u j p, u j q⟫ * α j q := by
      refine Finset.sum_congr rfl fun q _ => by
        rw [real_inner_smul_left, real_inner_comm, mul_comm]
    rw [hcomm, hrow, sub_self]
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
structure LatticePath (k m : ℕ) where
  pt : Fin (k + m + 1) → Fin (k + 1) × Fin (m + 1)
  start_eq : pt ⟨0, by omega⟩ = (⟨0, by omega⟩, ⟨0, by omega⟩)
  end_eq : pt ⟨k + m, by omega⟩ = (⟨k, by omega⟩, ⟨m, by omega⟩)
  step_valid : ∀ r : Fin (k + m),
    ((pt r.succ).1.val = (pt r.castSucc).1.val + 1 ∧ (pt r.succ).2.val = (pt r.castSucc).2.val) ∨
    ((pt r.succ).1.val = (pt r.castSucc).1.val ∧ (pt r.succ).2.val = (pt r.castSucc).2.val + 1)
def LatticePath.swap {k m : ℕ} (γ : LatticePath k m) : LatticePath m k where
  pt r := ((γ.pt ⟨r.val, by omega⟩).2, (γ.pt ⟨r.val, by omega⟩).1)
  start_eq := by
    change ((γ.pt ⟨0, by omega⟩).2, (γ.pt ⟨0, by omega⟩).1) = (⟨0, by omega⟩, ⟨0, by omega⟩)
    rw [γ.start_eq]
  end_eq := by
    have : (⟨m + k, by omega⟩ : Fin (k + m + 1)) = ⟨k + m, by omega⟩ := Fin.ext (Nat.add_comm m k)
    dsimp only; rw [this, γ.end_eq]
  step_valid r := by
    let r' : Fin (k + m) := ⟨r.val, by omega⟩
    have hc1 : (⟨r.castSucc.val, by omega⟩ : Fin (k + m + 1)) = r'.castSucc := Fin.ext rfl
    have hc2 : (⟨r.succ.val, by omega⟩ : Fin (k + m + 1)) = r'.succ := Fin.ext rfl
    dsimp only; rw [hc1, hc2]
    rcases γ.step_valid r' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
end OrthoDev
end
section
namespace OrthoDev
open Set Finset
inductive IsValidFlag {n : ℕ} (acc : Finset (Fin (n + 1)) → Prop)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ) :
    Finset (Fin (n + 1)) → Finset (Fin (n + 1)) → List (Finset (Fin (n + 1)) × Fin (n + 1)) → Prop
  | stop {S : Finset (Fin (n + 1))} (hnot : ¬ acc S) :
      IsValidFlag acc β S S []
  | step {S stop : Finset (Fin (n + 1))} {a : Fin (n + 1)}
      {rest : List (Finset (Fin (n + 1)) × Fin (n + 1))}
      (hacc : acc S) (ha_mem : a ∈ S) (ha_pos : 0 < β S a)
      (hrest : IsValidFlag acc β (S.erase a) stop rest) :
      IsValidFlag acc β S stop ((S, a) :: rest)
def flagVertices {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V) (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (stop : Finset (Fin (n + 1))) (steps : List (Finset (Fin (n + 1)) × Fin (n + 1))) :
    Set V :=
  (v '' (stop : Set (Fin (n + 1)))) ∪
  {x | x ∈ steps.map (fun p => ∑ i : Fin (n + 1), β p.1 i • v i)}
def faceFoot {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V) (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (F : Finset (Fin (n + 1))) : V :=
  ∑ i : Fin (n + 1), β F i • v i
set_option maxHeartbeats 5000000 in
lemma partial_coning_cover_aux
    {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V)
    (acc : Finset (Fin (n + 1)) → Prop)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (hβ_nonneg : ∀ F, acc F → ∀ i ∈ F, 0 ≤ β F i)
    (hβ_zero : ∀ F, ∀ i ∉ F, β F i = 0)
    (hβ_sum : ∀ F, acc F → ∑ i : Fin (n + 1), β F i = 1) :
    ∀ (c : ℕ) (S : Finset (Fin (n + 1))) (w : Fin (n + 1) → ℝ),
      S.card = c →
      (∀ i ∈ S, 0 ≤ w i) → (∀ i ∉ S, w i = 0) → (∑ i : Fin (n + 1), w i = 1) →
      ∃ (stop : Finset (Fin (n + 1)))
        (steps : List (Finset (Fin (n + 1)) × Fin (n + 1)))
        (t : Fin (steps.length) → ℝ)
        (s : Fin (n + 1) → ℝ),
        IsValidFlag acc β S stop steps ∧
        (∀ r, 0 ≤ t r) ∧
        (∀ i ∈ stop, 0 ≤ s i) ∧ (∀ i ∉ stop, s i = 0) ∧
        (∑ r, t r) + (∑ i : Fin (n + 1), s i) = 1 ∧
        ∑ i : Fin (n + 1), w i • v i =
          (∑ r : Fin steps.length, t r • faceFoot v β (steps.get r).1) +
          ∑ i : Fin (n + 1), s i • v i := by
  intro c
  induction c with
  | zero =>
    intro S w hcard hw0 hwout hwsum
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS_empty
    have : ∑ i : Fin (n + 1), w i = 0 :=
      Finset.sum_eq_zero fun i _ => hwout i (Finset.notMem_empty i)
    linarith
  | succ m ih =>
    intro S w hcard hw0 hwout hwsum
    by_cases hacc : acc S
    ·
      let M : Finset (Fin (n + 1)) := S.filter (fun i => 0 < β S i)
      have hM_ne : M.Nonempty := by
        by_contra hM_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hM_empty
        have hzero_all : ∀ i : Fin (n + 1), β S i = 0 := by
          intro i
          by_cases hi : i ∈ S
          · have hnot : ¬ (0 < β S i) := fun hpos => by
              have : i ∈ M := Finset.mem_filter.mpr ⟨hi, hpos⟩
              rw [hM_empty] at this; exact Finset.notMem_empty i this
            linarith [hβ_nonneg S hacc i hi]
          · exact hβ_zero S i hi
        have : ∑ i : Fin (n + 1), β S i = 0 := Finset.sum_eq_zero fun i _ => hzero_all i
        linarith [hβ_sum S hacc]
      obtain ⟨a, ha_M, ha_min⟩ := Finset.exists_min_image M (fun i => w i / β S i) hM_ne
      have ha_S : a ∈ S := (Finset.mem_filter.mp ha_M).1
      have ha_pos : 0 < β S a := (Finset.mem_filter.mp ha_M).2
      set t₀ : ℝ := w a / β S a
      have ht₀_nonneg : 0 ≤ t₀ := div_nonneg (hw0 a ha_S) ha_pos.le
      let w' : Fin (n + 1) → ℝ := fun i => w i - t₀ * β S i
      have hw'_a : w' a = 0 := by
        dsimp [w', t₀]; field_simp [ha_pos.ne']; ring
      have hw'_nonneg : ∀ i ∈ S.erase a, 0 ≤ w' i := by
        intro i hi
        have hi_S : i ∈ S := Finset.mem_of_mem_erase hi
        by_cases hβi : 0 < β S i
        · have hi_M : i ∈ M := Finset.mem_filter.mpr ⟨hi_S, hβi⟩
          have hle : t₀ ≤ w i / β S i := ha_min i hi_M
          have := (le_div_iff₀ hβi).mp hle
          dsimp [w']; linarith
        · have hβ0 : β S i = 0 := le_antisymm (not_lt.mp hβi) (hβ_nonneg S hacc i hi_S)
          dsimp [w']; rw [hβ0, mul_zero, sub_zero]; exact hw0 i hi_S
      have hw'_out : ∀ i ∉ S.erase a, w' i = 0 := by
        intro i hi
        by_cases hia : i = a
        · subst hia; exact hw'_a
        · have hiS : i ∉ S := fun h => hi (Finset.mem_erase.mpr ⟨hia, h⟩)
          dsimp [w']; rw [hwout i hiS, hβ_zero S i hiS, mul_zero, sub_zero]
      have hw'_sum : ∑ i : Fin (n + 1), w' i = 1 - t₀ := by
        dsimp [w']
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hwsum, hβ_sum S hacc, mul_one]
      have hdecomp : ∑ i : Fin (n + 1), w i • v i =
          t₀ • faceFoot v β S + ∑ i : Fin (n + 1), w' i • v i := by
        dsimp [faceFoot, w']
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← add_smul]; congr 1; ring
      have ht₀_le_one : t₀ ≤ 1 := by
        have hsum_nn : 0 ≤ ∑ i : Fin (n + 1), w' i :=
          Finset.sum_nonneg fun i _ => by
            by_cases hi : i ∈ S.erase a
            · exact hw'_nonneg i hi
            · rw [hw'_out i hi]
        linarith
      have hcard_erase : (S.erase a).card = m := by
        rw [Finset.card_erase_of_mem ha_S, hcard]; omega
      by_cases ht1 : t₀ = 1
      ·
        have hex_flag : ∀ (c' : ℕ) (T : Finset (Fin (n + 1))), T.card = c' →
            ∃ (stop : Finset (Fin (n + 1)))
              (rest : List (Finset (Fin (n + 1)) × Fin (n + 1))),
              IsValidFlag acc β T stop rest := by
          intro c'
          induction c' with
          | zero =>
            intro T hT
            by_cases hTacc : acc T
            · exfalso
              have hTe : T = ∅ := Finset.card_eq_zero.mp hT
              subst hTe
              have : ∑ i : Fin (n + 1), β ∅ i = 0 :=
                Finset.sum_eq_zero fun i _ => hβ_zero ∅ i (Finset.notMem_empty i)
              linarith [hβ_sum ∅ hTacc]
            · exact ⟨T, [], IsValidFlag.stop hTacc⟩
          | succ m' ih' =>
            intro T hT
            by_cases hTacc : acc T
            · let MT : Finset (Fin (n + 1)) := T.filter (fun i => 0 < β T i)
              have hMT_ne : MT.Nonempty := by
                by_contra hMT_e
                rw [Finset.not_nonempty_iff_eq_empty] at hMT_e
                have hz : ∀ i : Fin (n + 1), β T i = 0 := fun i => by
                  by_cases hi : i ∈ T
                  · have hn : ¬ (0 < β T i) := fun hp => by
                      have : i ∈ MT := Finset.mem_filter.mpr ⟨hi, hp⟩
                      rw [hMT_e] at this; exact Finset.notMem_empty i this
                    linarith [hβ_nonneg T hTacc i hi]
                  · exact hβ_zero T i hi
                have : ∑ i : Fin (n + 1), β T i = 0 := Finset.sum_eq_zero fun i _ => hz i
                linarith [hβ_sum T hTacc]
              obtain ⟨b, hb_M⟩ := hMT_ne
              have hb_T : b ∈ T := (Finset.mem_filter.mp hb_M).1
              have hb_pos : 0 < β T b := (Finset.mem_filter.mp hb_M).2
              obtain ⟨stop, rest, hrest⟩ := ih' (T.erase b) (by rw [Finset.card_erase_of_mem hb_T, hT]; omega)
              exact ⟨stop, (T, b) :: rest, IsValidFlag.step hTacc hb_T hb_pos hrest⟩
            · exact ⟨T, [], IsValidFlag.stop hTacc⟩
        obtain ⟨stop, rest, hrest⟩ := hex_flag m (S.erase a) hcard_erase
        let t : Fin ((S, a) :: rest).length → ℝ := fun r => if r.val = 0 then 1 else 0
        refine ⟨stop, (S, a) :: rest, t, fun _ => 0,
          IsValidFlag.step hacc ha_S ha_pos hrest, ?_, fun _ _ => le_refl 0, fun _ _ => rfl, ?_, ?_⟩
        · intro r; dsimp [t]; split_ifs <;> norm_num
        · simp only [Finset.sum_const_zero, add_zero]
          change ∑ r : Fin (rest.length + 1), t r = 1
          rw [Fin.sum_univ_succ]; simp [t]
        · have hw'_all_zero : ∀ i : Fin (n + 1), w' i = 0 := by
            intro i
            have hsum0 : ∑ x : Fin (n + 1), w' x = 0 := by linarith
            have hnn_all : ∀ x ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ w' x := fun x _ => by
              by_cases hx : x ∈ S.erase a
              · exact hw'_nonneg x hx
              · rw [hw'_out x hx]
            exact (Finset.sum_eq_zero_iff_of_nonneg hnn_all).mp hsum0 i (Finset.mem_univ i)
          rw [hdecomp, ht1, one_smul]
          simp only [hw'_all_zero, zero_smul, Finset.sum_const_zero, add_zero]
          change faceFoot v β S = ∑ r : Fin (rest.length + 1), t r • faceFoot v β (((S, a) :: rest).get r).1
          rw [Fin.sum_univ_succ]
          simp [t]
      ·
        have hrem_pos : 0 < 1 - t₀ := by linarith [lt_of_le_of_ne ht₀_le_one ht1]
        let w'' : Fin (n + 1) → ℝ := fun i => w' i / (1 - t₀)
        have hw''_nn : ∀ i ∈ S.erase a, 0 ≤ w'' i := fun i hi => div_nonneg (hw'_nonneg i hi) hrem_pos.le
        have hw''_out : ∀ i ∉ S.erase a, w'' i = 0 := fun i hi => by dsimp [w'']; rw [hw'_out i hi, zero_div]
        have hw''_sum : ∑ i : Fin (n + 1), w'' i = 1 := by
          dsimp [w'']; rw [← Finset.sum_div, hw'_sum, div_self hrem_pos.ne']
        obtain ⟨stop, rest, t_rest, s_rest, hvalid, ht_nn, hs_nn, hs_out, hts_sum, hrep⟩ :=
          ih (S.erase a) w'' hcard_erase hw''_nn hw''_out hw''_sum
        let t : Fin ((S, a) :: rest).length → ℝ :=
          fun r => if hr : r.val = 0 then t₀ else (1 - t₀) * t_rest ⟨r.val - 1, by
            have := r.isLt; simp only [List.length_cons] at this; omega⟩
        let s : Fin (n + 1) → ℝ := fun i => (1 - t₀) * s_rest i
        refine ⟨stop, (S, a) :: rest, t, s, IsValidFlag.step hacc ha_S ha_pos hvalid, ?_, ?_, ?_, ?_, ?_⟩
        · intro r; dsimp [t]; split_ifs
          · exact ht₀_nonneg
          · exact mul_nonneg hrem_pos.le (ht_nn _)
        · intro i hi; exact mul_nonneg hrem_pos.le (hs_nn i hi)
        · intro i hi; dsimp [s]; rw [hs_out i hi, mul_zero]
        · have ht_sum : ∑ r : Fin ((S, a) :: rest).length, t r = t₀ + (1 - t₀) * ∑ r : Fin rest.length, t_rest r := by
            change ∑ r : Fin (rest.length + 1), t r = _
            rw [Fin.sum_univ_succ]
            simp only [t, Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff,
              one_ne_zero, and_false, Nat.add_sub_cancel, ← Finset.mul_sum]
          have hs_sum : ∑ i : Fin (n + 1), s i = (1 - t₀) * ∑ i : Fin (n + 1), s_rest i := by
            dsimp [s]; rw [← Finset.mul_sum]
          rw [ht_sum, hs_sum]; nlinarith [hts_sum]
        · have hw'_eq : ∑ i : Fin (n + 1), w' i • v i = (1 - t₀) • ∑ i : Fin (n + 1), w'' i • v i := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [w'']; rw [smul_smul]; congr 1; field_simp [hrem_pos.ne']
          rw [hdecomp, hw'_eq, hrep, smul_add]
          have hfoot_sum : ∑ r : Fin ((S, a) :: rest).length, t r • faceFoot v β (((S, a) :: rest).get r).1 =
              t₀ • faceFoot v β S + (1 - t₀) • ∑ r : Fin rest.length, t_rest r • faceFoot v β (rest.get r).1 := by
            change ∑ r : Fin (rest.length + 1), t r • faceFoot v β (((S, a) :: rest).get r).1 = _
            rw [Fin.sum_univ_succ, Finset.smul_sum]
            simp only [t, Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff,
              one_ne_zero, and_false, Nat.add_sub_cancel, smul_smul]
            congr 1
          have hs_eq : ∑ i : Fin (n + 1), s i • v i = (1 - t₀) • ∑ i : Fin (n + 1), s_rest i • v i := by
            dsimp [s]; rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
          rw [hfoot_sum, hs_eq]; abel
    ·
      refine ⟨S, [], Fin.elim0, w, IsValidFlag.stop hacc, fun r => Fin.elim0 r,
        hw0, hwout, by simp [hwsum], by simp⟩
set_option maxHeartbeats 5000000 in
lemma partial_coning_disjoint_aux
    {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {v : Fin (n + 1) → V} (hv : AffineIndependent ℝ v)
    (acc : Finset (Fin (n + 1)) → Prop)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (hβ_nonneg : ∀ F, acc F → ∀ i ∈ F, 0 ≤ β F i)
    (hβ_zero : ∀ F, ∀ i ∉ F, β F i = 0)
    (hβ_sum : ∀ F, acc F → ∑ i : Fin (n + 1), β F i = 1)
    {S stop₁ stop₂ : Finset (Fin (n + 1))}
    {steps₁ steps₂ : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (h₁ : IsValidFlag acc β S stop₁ steps₁)
    (h₂ : IsValidFlag acc β S stop₂ steps₂)
    {t₁ : Fin steps₁.length → ℝ} {s₁ : Fin (n + 1) → ℝ}
    {t₂ : Fin steps₂.length → ℝ} {s₂ : Fin (n + 1) → ℝ}
    (ht₁ : ∀ r, 0 < t₁ r) (hs₁_pos : ∀ i ∈ stop₁, 0 < s₁ i) (hs₁_out : ∀ i ∉ stop₁, s₁ i = 0)
    (ht₂ : ∀ r, 0 < t₂ r) (hs₂_pos : ∀ i ∈ stop₂, 0 < s₂ i) (hs₂_out : ∀ i ∉ stop₂, s₂ i = 0)
    (hsum₁ : (∑ r, t₁ r) + (∑ i : Fin (n + 1), s₁ i) = 1)
    (hsum₂ : (∑ r, t₂ r) + (∑ i : Fin (n + 1), s₂ i) = 1)
    (heq : (∑ r : Fin steps₁.length, t₁ r • faceFoot v β (steps₁.get r).1) + ∑ i : Fin (n + 1), s₁ i • v i =
           (∑ r : Fin steps₂.length, t₂ r • faceFoot v β (steps₂.get r).1) + ∑ i : Fin (n + 1), s₂ i • v i) :
    steps₁ = steps₂ ∧ stop₁ = stop₂ := by
  induction h₁ generalizing stop₂ steps₂ s₁ s₂ with
  | stop hnot =>
    cases h₂ with
    | stop _ => exact ⟨rfl, rfl⟩
    | step hacc _ _ _ => exact (hnot hacc).elim
  | @step S stop₁ a₁ rest₁ hacc ha₁_mem ha₁_pos hrest₁ ih =>
    cases h₂ with
    | stop hnot => exact (hnot hacc).elim
    | @step _ stop₂ a₂ rest₂ _ ha₂_mem ha₂_pos hrest₂ =>
      have hsub_flag : ∀ {T st : Finset (Fin (n + 1))}
          {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
          IsValidFlag acc β T st stps →
          st ⊆ T ∧ ∀ p ∈ stps, p.1 ⊆ T := by
        intro T st stps hv
        induction hv with
        | stop _ => exact ⟨Finset.Subset.refl _, fun _ h => by simp at h⟩
        | @step T' st' a' rst' _ _ _ _ ih' =>
          refine ⟨ih'.1.trans (Finset.erase_subset _ _), fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact Finset.Subset.refl _
          · exact (ih'.2 p hmem).trans (Finset.erase_subset _ _)
      have hsub₁ := hsub_flag hrest₁
      have hsub₂ := hsub_flag hrest₂
      let w₁ : Fin (n + 1) → ℝ := fun i =>
        (∑ r : Fin ((S, a₁) :: rest₁).length, t₁ r * β (((S, a₁) :: rest₁).get r).1 i) + s₁ i
      let w₂ : Fin (n + 1) → ℝ := fun i =>
        (∑ r : Fin ((S, a₂) :: rest₂).length, t₂ r * β (((S, a₂) :: rest₂).get r).1 i) + s₂ i
      have hvalid_sum : ∀ {T st : Finset (Fin (n + 1))}
          {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
          IsValidFlag acc β T st stps →
          ∀ r : Fin stps.length, ∑ i : Fin (n + 1), β (stps.get r).1 i = 1 := by
        intro T st stps hvf
        induction hvf with
        | stop _ => intro r; exact Fin.elim0 r
        | @step T' st' a' rst' hacc' _ _ _ ih' =>
          intro r; refine Fin.cases ?_ (fun r' => ih' r') r
          exact hβ_sum T' hacc'
      have hw₁_sum : ∑ i : Fin (n + 1), w₁ i = 1 := by
        dsimp [w₁]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        have : ∀ r : Fin ((S, a₁) :: rest₁).length,
            ∑ i : Fin (n + 1), t₁ r * β (((S, a₁) :: rest₁).get r).1 i = t₁ r := fun r => by
          rw [← Finset.mul_sum, hvalid_sum (IsValidFlag.step hacc ha₁_mem ha₁_pos hrest₁) r, mul_one]
        calc ∑ r : Fin ((S, a₁) :: rest₁).length, ∑ i : Fin (n + 1), t₁ r * β (((S, a₁) :: rest₁).get r).1 i + ∑ i : Fin (n + 1), s₁ i
            = ∑ r : Fin ((S, a₁) :: rest₁).length, t₁ r + ∑ i : Fin (n + 1), s₁ i := by
              congr 1; exact Finset.sum_congr rfl fun r _ => this r
          _ = 1 := hsum₁
      have hw₂_sum : ∑ i : Fin (n + 1), w₂ i = 1 := by
        dsimp [w₂]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        have : ∀ r : Fin ((S, a₂) :: rest₂).length,
            ∑ i : Fin (n + 1), t₂ r * β (((S, a₂) :: rest₂).get r).1 i = t₂ r := fun r => by
          rw [← Finset.mul_sum, hvalid_sum (IsValidFlag.step hacc ha₂_mem ha₂_pos hrest₂) r, mul_one]
        calc ∑ r : Fin ((S, a₂) :: rest₂).length, ∑ i : Fin (n + 1), t₂ r * β (((S, a₂) :: rest₂).get r).1 i + ∑ i : Fin (n + 1), s₂ i
            = ∑ r : Fin ((S, a₂) :: rest₂).length, t₂ r + ∑ i : Fin (n + 1), s₂ i := by
              congr 1; exact Finset.sum_congr rfl fun r _ => this r
          _ = 1 := hsum₂
      have hw_comb : ∀ (stps : List (Finset (Fin (n + 1)) × Fin (n + 1)))
          (t : Fin stps.length → ℝ) (s : Fin (n + 1) → ℝ),
          ∑ i : Fin (n + 1), ((∑ r : Fin stps.length, t r * β (stps.get r).1 i) + s i) • v i =
          (∑ r : Fin stps.length, t r • faceFoot v β (stps.get r).1) + ∑ i : Fin (n + 1), s i • v i := by
        intro stps t s
        simp_rw [add_smul, Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp [faceFoot]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
      have hw_eq : w₁ = w₂ := bary_unique hv hw₁_sum hw₂_sum (by rw [hw_comb, hw_comb, heq])
      have htail_nn : ∀ {T st : Finset (Fin (n + 1))}
          {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
          IsValidFlag acc β T st stps →
          ∀ r : Fin stps.length, ∀ i : Fin (n + 1), 0 ≤ β (stps.get r).1 i := by
        intro T st stps hvf
        induction hvf with
        | stop _ => intro r; exact Fin.elim0 r
        | @step T' st' a' rst' hacc' _ _ _ ih' =>
          intro r i; refine Fin.cases ?_ (fun r' => ih' r' i) r
          change 0 ≤ β T' i
          by_cases hi : i ∈ T'
          · exact hβ_nonneg T' hacc' i hi
          · rw [hβ_zero T' i hi]
      have htail_zero : ∀ {T st : Finset (Fin (n + 1))}
          {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
          IsValidFlag acc β T st stps →
          ∀ (r : Fin stps.length) (x : Fin (n + 1)), x ∉ T → β (stps.get r).1 x = 0 := by
        intro T st stps hvf r x hx
        have hsub := (hsub_flag hvf).2 (stps.get r) (List.get_mem _ _)
        exact hβ_zero _ x fun hmem => hx (hsub hmem)
      have htail_pos : ∀ {T st : Finset (Fin (n + 1))}
          {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
          IsValidFlag acc β T st stps →
          ∀ (t : Fin stps.length → ℝ) (s : Fin (n + 1) → ℝ),
          (∀ r, 0 < t r) → (∀ i ∈ st, 0 < s i) → (∀ i ∉ st, s i = 0) →
          ∀ x ∈ T, 0 < (∑ r : Fin stps.length, t r * β (stps.get r).1 x) + s x := by
        intro T st stps hvf
        induction hvf with
        | stop _ =>
          intro t s _ hs _ x hx; simp [hs x hx]
        | @step T' st' a' rst' hacc' _ ha'_pos hrest' ih' =>
          intro t s ht hs hsout x hx
          by_cases hxa : x = a'
          · subst hxa
            have h0 : 0 < t 0 * β T' x := mul_pos (ht 0) ha'_pos
            have hrest_nn : 0 ≤ (∑ r : Fin rst'.length, t r.succ * β (rst'.get r).1 x) + s x := by
              refine add_nonneg (Finset.sum_nonneg fun r _ => mul_nonneg (ht r.succ).le (htail_nn hrest' r x)) ?_
              by_cases hxs : x ∈ st'
              · exact (hs x hxs).le
              · rw [hsout x hxs]
            change 0 < (∑ r : Fin (rst'.length + 1), t r * β (((T', x) :: rst').get r).1 x) + s x
            rw [Fin.sum_univ_succ]
            change 0 < t 0 * β T' x + (∑ r : Fin rst'.length, t r.succ * β (rst'.get r).1 x) + s x
            linarith
          · have hx_er : x ∈ T'.erase a' := Finset.mem_erase.mpr ⟨hxa, hx⟩
            have hpos_r := ih' (fun r => t r.succ) s (fun r => ht r.succ) hs hsout x hx_er
            have h0_nn : 0 ≤ t 0 * β T' x := mul_nonneg (ht 0).le (hβ_nonneg T' hacc' x hx)
            change 0 < (∑ r : Fin (rst'.length + 1), t r * β (((T', a') :: rst').get r).1 x) + s x
            rw [Fin.sum_univ_succ]
            change 0 < t 0 * β T' x + (∑ r : Fin rst'.length, t r.succ * β (rst'.get r).1 x) + s x
            linarith
      have hw₁_a₁ : w₁ a₁ = t₁ 0 * β S a₁ := by
        dsimp [w₁]
        change (∑ r : Fin (rest₁.length + 1), t₁ r * β (((S, a₁) :: rest₁).get r).1 a₁) + s₁ a₁ = _
        rw [Fin.sum_univ_succ]
        have hs0 : s₁ a₁ = 0 := hs₁_out a₁ fun h => (Finset.notMem_erase a₁ S) (hsub₁.1 h)
        have hr0 : ∑ r : Fin rest₁.length, t₁ r.succ * β (rest₁.get r).1 a₁ = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [htail_zero hrest₁ r a₁ (Finset.notMem_erase a₁ S), mul_zero]
        change t₁ 0 * β S a₁ + ∑ r : Fin rest₁.length, t₁ r.succ * β (rest₁.get r).1 a₁ + s₁ a₁ = _
        rw [hr0, hs0, add_zero, add_zero]
      have hw₂_a₂ : w₂ a₂ = t₂ 0 * β S a₂ := by
        dsimp [w₂]
        change (∑ r : Fin (rest₂.length + 1), t₂ r * β (((S, a₂) :: rest₂).get r).1 a₂) + s₂ a₂ = _
        rw [Fin.sum_univ_succ]
        have hs0 : s₂ a₂ = 0 := hs₂_out a₂ fun h => (Finset.notMem_erase a₂ S) (hsub₂.1 h)
        have hr0 : ∑ r : Fin rest₂.length, t₂ r.succ * β (rest₂.get r).1 a₂ = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [htail_zero hrest₂ r a₂ (Finset.notMem_erase a₂ S), mul_zero]
        change t₂ 0 * β S a₂ + ∑ r : Fin rest₂.length, t₂ r.succ * β (rest₂.get r).1 a₂ + s₂ a₂ = _
        rw [hr0, hs0, add_zero, add_zero]
      have ha_eq : a₁ = a₂ := by
        by_contra hne
        have hpos_in_2 : 0 < (∑ r : Fin rest₂.length, t₂ r.succ * β (rest₂.get r).1 a₁) + s₂ a₁ :=
          htail_pos hrest₂ (fun r => t₂ r.succ) s₂ (fun r => ht₂ r.succ) hs₂_pos hs₂_out a₁
            (Finset.mem_erase.mpr ⟨hne, ha₁_mem⟩)
        have hpos_in_1 : 0 < (∑ r : Fin rest₁.length, t₁ r.succ * β (rest₁.get r).1 a₂) + s₁ a₂ :=
          htail_pos hrest₁ (fun r => t₁ r.succ) s₁ (fun r => ht₁ r.succ) hs₁_pos hs₁_out a₂
            (Finset.mem_erase.mpr ⟨Ne.symm hne, ha₂_mem⟩)
        have heq₁ : t₁ 0 * β S a₁ = w₂ a₁ := by rw [← hw₁_a₁, hw_eq]
        have heq₂ : t₂ 0 * β S a₂ = w₁ a₂ := by rw [← hw₂_a₂, ← hw_eq]
        have hlt₁ : t₂ 0 * β S a₁ < t₁ 0 * β S a₁ := by
          rw [heq₁]; dsimp [w₂]
          change t₂ 0 * β S a₁ < (∑ r : Fin (rest₂.length + 1), t₂ r * β (((S, a₂) :: rest₂).get r).1 a₁) + s₂ a₁
          rw [Fin.sum_univ_succ]
          change t₂ 0 * β S a₁ < t₂ 0 * β S a₁ + ∑ r : Fin rest₂.length, t₂ r.succ * β (rest₂.get r).1 a₁ + s₂ a₁
          linarith
        have hlt₂ : t₁ 0 * β S a₂ < t₂ 0 * β S a₂ := by
          rw [heq₂]; dsimp [w₁]
          change t₁ 0 * β S a₂ < (∑ r : Fin (rest₁.length + 1), t₁ r * β (((S, a₁) :: rest₁).get r).1 a₂) + s₁ a₂
          rw [Fin.sum_univ_succ]
          change t₁ 0 * β S a₂ < t₁ 0 * β S a₂ + ∑ r : Fin rest₁.length, t₁ r.succ * β (rest₁.get r).1 a₂ + s₁ a₂
          linarith
        have h1' : t₂ 0 < t₁ 0 := lt_of_mul_lt_mul_right hlt₁ ha₁_pos.le
        have h2' : t₁ 0 < t₂ 0 := lt_of_mul_lt_mul_right hlt₂ ha₂_pos.le
        linarith
      subst ha_eq
      have ht0_eq : t₁ 0 = t₂ 0 := by
        have : t₁ 0 * β S a₁ = t₂ 0 * β S a₁ := by rw [← hw₁_a₁, ← hw₂_a₂, hw_eq]
        exact mul_right_cancel₀ ha₁_pos.ne' this
      by_cases hEr : S.erase a₁ = ∅
      · have hnil : ∀ {T st : Finset (Fin (n + 1))}
            {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
            IsValidFlag acc β T st stps → T = ∅ → stps = [] ∧ st = ∅ := by
          intro T st stps hvf hTe
          cases hvf with
          | stop _ => exact ⟨rfl, hTe⟩
          | step _ hm _ _ => subst hTe; exact (Finset.notMem_empty _ hm).elim
        obtain ⟨hr1, hs1⟩ := hnil hrest₁ hEr
        obtain ⟨hr2, hs2⟩ := hnil hrest₂ hEr
        subst hr1; subst hs1; subst hr2; subst hs2
        exact ⟨rfl, rfl⟩
      have hEr_ne : (S.erase a₁).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEr
      have hrem_pos : 0 < 1 - t₁ 0 := by
        have hsum_r : ∑ r : Fin (rest₁.length + 1), t₁ r = t₁ 0 + ∑ r : Fin rest₁.length, t₁ r.succ :=
          Fin.sum_univ_succ _
        have htail_pos_sum : 0 < (∑ r : Fin rest₁.length, t₁ r.succ) + ∑ i : Fin (n + 1), s₁ i := by
          obtain ⟨x, hx⟩ := hEr_ne
          have hpx := htail_pos hrest₁ (fun r => t₁ r.succ) s₁ (fun r => ht₁ r.succ) hs₁_pos hs₁_out x hx
          have hle1 : ∑ r : Fin rest₁.length, t₁ r.succ * β (rest₁.get r).1 x ≤ ∑ r : Fin rest₁.length, t₁ r.succ := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hβle1 : β (rest₁.get r).1 x ≤ 1 := by
              have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ β (rest₁.get r).1 i :=
                fun i _ => htail_nn hrest₁ r i
              have := Finset.single_le_sum hnn (Finset.mem_univ x)
              linarith [hvalid_sum hrest₁ r]
            nlinarith [ht₁ r.succ]
          have hle2 : s₁ x ≤ ∑ i : Fin (n + 1), s₁ i :=
            Finset.single_le_sum (fun i _ => by
              by_cases hi : i ∈ stop₁
              · exact (hs₁_pos i hi).le
              · rw [hs₁_out i hi]) (Finset.mem_univ x)
          linarith
        change (∑ r : Fin (rest₁.length + 1), t₁ r) + ∑ i : Fin (n + 1), s₁ i = 1 at hsum₁
        linarith
      have heq_tail : (∑ r : Fin rest₁.length, t₁ r.succ • faceFoot v β (rest₁.get r).1) +
            ∑ i : Fin (n + 1), s₁ i • v i =
          (∑ r : Fin rest₂.length, t₂ r.succ • faceFoot v β (rest₂.get r).1) +
            ∑ i : Fin (n + 1), s₂ i • v i := by
        change (∑ r : Fin (rest₁.length + 1), t₁ r • faceFoot v β (((S, a₁) :: rest₁).get r).1) +
                 ∑ i : Fin (n + 1), s₁ i • v i =
               (∑ r : Fin (rest₂.length + 1), t₂ r • faceFoot v β (((S, a₁) :: rest₂).get r).1) +
                 ∑ i : Fin (n + 1), s₂ i • v i at heq
        rw [Fin.sum_univ_succ (fun r => t₁ r • faceFoot v β (((S, a₁) :: rest₁).get r).1),
            Fin.sum_univ_succ (fun r => t₂ r • faceFoot v β (((S, a₁) :: rest₂).get r).1)] at heq
        change t₁ 0 • faceFoot v β S + (∑ r : Fin rest₁.length, t₁ r.succ • faceFoot v β (rest₁.get r).1) +
                 ∑ i : Fin (n + 1), s₁ i • v i =
               t₂ 0 • faceFoot v β S + (∑ r : Fin rest₂.length, t₂ r.succ • faceFoot v β (rest₂.get r).1) +
                 ∑ i : Fin (n + 1), s₂ i • v i at heq
        rw [ht0_eq, add_assoc, add_assoc] at heq
        exact add_left_cancel heq
      have hdiv_eq : (∑ r : Fin rest₁.length, (t₁ r.succ / (1 - t₁ 0)) • faceFoot v β (rest₁.get r).1) +
            ∑ i : Fin (n + 1), (s₁ i / (1 - t₁ 0)) • v i =
          (∑ r : Fin rest₂.length, (t₂ r.succ / (1 - t₁ 0)) • faceFoot v β (rest₂.get r).1) +
            ∑ i : Fin (n + 1), (s₂ i / (1 - t₁ 0)) • v i := by
        have hsc := congrArg (fun x => (1 - t₁ 0)⁻¹ • x) heq_tail
        simp only [smul_add, Finset.smul_sum, smul_smul, div_eq_inv_mul] at hsc ⊢
        exact hsc
      have hsum₁' : (∑ r : Fin rest₁.length, t₁ r.succ / (1 - t₁ 0)) +
            ∑ i : Fin (n + 1), s₁ i / (1 - t₁ 0) = 1 := by
        rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
        have h1 : (∑ r : Fin (rest₁.length + 1), t₁ r) = t₁ 0 + ∑ r : Fin rest₁.length, t₁ r.succ :=
          Fin.sum_univ_succ _
        change (∑ r : Fin (rest₁.length + 1), t₁ r) + ∑ i : Fin (n + 1), s₁ i = 1 at hsum₁
        have : (∑ r : Fin rest₁.length, t₁ r.succ) + ∑ i : Fin (n + 1), s₁ i = 1 - t₁ 0 := by linarith
        rw [this, div_self hrem_pos.ne']
      have hsum₂' : (∑ r : Fin rest₂.length, t₂ r.succ / (1 - t₁ 0)) +
            ∑ i : Fin (n + 1), s₂ i / (1 - t₁ 0) = 1 := by
        rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
        have h2 : (∑ r : Fin (rest₂.length + 1), t₂ r) = t₂ 0 + ∑ r : Fin rest₂.length, t₂ r.succ :=
          Fin.sum_univ_succ _
        change (∑ r : Fin (rest₂.length + 1), t₂ r) + ∑ i : Fin (n + 1), s₂ i = 1 at hsum₂
        have : (∑ r : Fin rest₂.length, t₂ r.succ) + ∑ i : Fin (n + 1), s₂ i = 1 - t₁ 0 := by linarith
        rw [this, div_self hrem_pos.ne']
      have ⟨hrest_eq, hstop_eq⟩ := ih hrest₂
        (fun r => div_pos (ht₁ r.succ) hrem_pos)
        (fun i hi => div_pos (hs₁_pos i hi) hrem_pos)
        (fun i hi => by rw [hs₁_out i hi, zero_div])
        (fun r => div_pos (ht₂ r.succ) hrem_pos)
        (fun i hi => div_pos (hs₂_pos i hi) hrem_pos)
        (fun i hi => by rw [hs₂_out i hi, zero_div])
        hsum₁' hsum₂' hdiv_eq
      exact ⟨congrArg ((S, a₁) :: ·) hrest_eq, hstop_eq⟩
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
structure CellComb (n ℓ : ℕ) where
  R : Finset (Fin (ℓ + 1))
  Γ : Fin (ℓ + 1) → Finset (Fin (n + 1))
  L : List (List (Fin (n + 1)))
  Γ_nonempty : ∀ i ∈ R, (Γ i).Nonempty
  Γ_empty : ∀ i ∉ R, Γ i = ∅
  Γ_disjoint : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j)
  L_nonempty : ∀ γ ∈ L, γ ≠ []
  L_nodup : ∀ γ ∈ L, γ.Nodup
  L_disjoint_chains : L.Pairwise (fun γ₁ γ₂ => List.Disjoint γ₁ γ₂)
  L_disjoint_Γ : ∀ γ ∈ L, ∀ i, ∀ u ∈ γ, u ∉ Γ i
  cover : ∀ u : Fin (n + 1), (∃ i ∈ R, u ∈ Γ i) ∨ (∃ γ ∈ L, u ∈ γ)
namespace CellComb
variable {n ℓ : ℕ}
def IsAcceptable (C : CellComb n ℓ) (F : Finset (Fin (n + 1))) : Prop :=
  F.Nonempty ∧ ∀ i ∈ C.R, (F ∩ C.Γ i).Nonempty
def firstIn (γ : List (Fin (n + 1))) (F : Finset (Fin (n + 1))) : Option (Fin (n + 1)) :=
  γ.find? (fun u => u ∈ F)
set_option maxHeartbeats 5000000 in
lemma firstIn_some_mem {γ : List (Fin (n + 1))} {F : Finset (Fin (n + 1))}
    {u : Fin (n + 1)} (h : firstIn γ F = some u) : u ∈ γ ∧ u ∈ F := by
  unfold firstIn at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
set_option maxHeartbeats 5000000 in
lemma firstIn_isSome_iff {γ : List (Fin (n + 1))} {F : Finset (Fin (n + 1))} :
    (firstIn γ F).isSome ↔ ∃ u ∈ γ, u ∈ F := by
  unfold firstIn
  rw [List.find?_isSome]
  simp
set_option maxHeartbeats 5000000 in
lemma firstIn_eq_some_index {γ : List (Fin (n + 1))} {F : Finset (Fin (n + 1))}
    {u : Fin (n + 1)} (h : firstIn γ F = some u) :
    ∃ (p q : List (Fin (n + 1))), γ = p ++ u :: q ∧ u ∈ F ∧ ∀ x ∈ p, x ∉ F := by
  unfold firstIn at h
  obtain ⟨huF, p, q, hγeq, hnone⟩ := List.find?_eq_some_iff_append.mp h
  exact ⟨p, q, hγeq, by simpa using huF, fun x hx => by simpa using hnone x hx⟩
def isMinIn (C : CellComb n ℓ) (F : Finset (Fin (n + 1))) (u : Fin (n + 1)) : Prop :=
  (u ∈ F ∧ ∃ i ∈ C.R, u ∈ C.Γ i) ∨
  (∃ γ ∈ C.L, firstIn γ F = some u)
noncomputable def minSet (C : CellComb n ℓ) (F : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun u => C.isMinIn F u)
set_option maxHeartbeats 5000000 in
lemma mem_minSet_iff (C : CellComb n ℓ) (F : Finset (Fin (n + 1))) (u : Fin (n + 1)) :
    u ∈ C.minSet F ↔ C.isMinIn F u := by
  classical
  simp [minSet]
set_option maxHeartbeats 5000000 in
lemma minSet_subset (C : CellComb n ℓ) (F : Finset (Fin (n + 1))) :
    C.minSet F ⊆ F := by
  intro u hu
  rw [mem_minSet_iff] at hu
  rcases hu with ⟨huF, _⟩ | ⟨γ, _, hfirst⟩
  · exact huF
  · exact (firstIn_some_mem hfirst).2
set_option maxHeartbeats 5000000 in
lemma minSet_nonempty_of_nonempty (C : CellComb n ℓ) {F : Finset (Fin (n + 1))}
    (hF : F.Nonempty) : (C.minSet F).Nonempty := by
  obtain ⟨u, huF⟩ := hF
  rcases C.cover u with ⟨i, hiR, huΓ⟩ | ⟨γ, hγL, huγ⟩
  · exact ⟨u, (C.mem_minSet_iff F u).mpr (Or.inl ⟨huF, i, hiR, huΓ⟩)⟩
  · have hsome : (firstIn γ F).isSome := firstIn_isSome_iff.mpr ⟨u, huγ, huF⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨w, (C.mem_minSet_iff F w).mpr (Or.inr ⟨γ, hγL, hw⟩)⟩
def chainSteps : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: chainSteps (b :: rest)
def allChainSteps (C : CellComb n ℓ) : List (Fin (n + 1) × Fin (n + 1)) :=
  C.L.flatMap chainSteps
def initCell {n ℓ : ℕ}
    (Γ : Fin (ℓ + 1) → Finset (Fin (n + 1)))
    (hne : ∀ i, (Γ i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j))
    (hcov : ∀ u : Fin (n + 1), ∃ i, u ∈ Γ i) : CellComb n ℓ where
  R := Finset.univ
  Γ := Γ
  L := []
  Γ_nonempty := fun i _ => hne i
  Γ_empty := fun i hi => absurd (Finset.mem_univ i) hi
  Γ_disjoint := hdisj
  L_nonempty := by simp
  L_nodup := by simp
  L_disjoint_chains := by simp
  L_disjoint_Γ := by simp
  cover := fun u => Or.inl (by obtain ⟨i, hi⟩ := hcov u; exact ⟨i, Finset.mem_univ i, hi⟩)
set_option maxHeartbeats 5000000 in
lemma flag_stop_drops_one_cluster (C : CellComb n ℓ)
    (hR : C.R.Nonempty)
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    (hsupp : ∀ F, C.IsAcceptable F → ∀ u, 0 < β F u ↔ u ∈ C.minSet F)
    {S stop : Finset (Fin (n + 1))} {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hS : C.IsAcceptable S)
    (hvf : IsValidFlag C.IsAcceptable β S stop steps) :
    ∃ i₀ ∈ C.R, stop ∩ C.Γ i₀ = ∅ ∧ ∀ i ∈ C.R, i ≠ i₀ → (stop ∩ C.Γ i).Nonempty := by
  induction hvf with
  | stop hnot => exact absurd hS hnot
  | @step S' stop' a rest hacc' ha_mem ha_pos hrest ih =>
    have ha_min : C.isMinIn S' a := (C.mem_minSet_iff S' a).mp ((hsupp S' hacc' a).mp ha_pos)
    by_cases hacc_er : C.IsAcceptable (S'.erase a)
    · exact ih hacc_er
    · cases hrest with
      | step hacc_bad _ _ _ => exact absurd hacc_bad hacc_er
      | stop _ =>
        rcases ha_min with ⟨_, i₀, hi₀R, haΓ₀⟩ | ⟨γ, hγL, hfirst⟩
        · refine ⟨i₀, hi₀R, ?_, ?_⟩
          ·
            by_contra hne_emp
            have hne' : (S'.erase a ∩ C.Γ i₀).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_emp
            apply hacc_er
            refine ⟨hne'.mono Finset.inter_subset_left, fun i hiR => ?_⟩
            by_cases hi : i = i₀
            · subst hi; exact hne'
            · obtain ⟨x, hx⟩ := hacc'.2 i hiR
              have hx_ne_a : x ≠ a := fun hxa => by
                subst hxa
                exact Finset.disjoint_left.mp (C.Γ_disjoint i i₀ hi) (Finset.mem_inter.mp hx).2 haΓ₀
              exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hx_ne_a, (Finset.mem_inter.mp hx).1⟩,
                (Finset.mem_inter.mp hx).2⟩⟩
          · intro i hiR hne
            obtain ⟨x, hx⟩ := hacc'.2 i hiR
            have hx_ne_a : x ≠ a := fun hxa => by
              subst hxa
              exact Finset.disjoint_left.mp (C.Γ_disjoint i i₀ hne) (Finset.mem_inter.mp hx).2 haΓ₀
            exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hx_ne_a, (Finset.mem_inter.mp hx).1⟩,
              (Finset.mem_inter.mp hx).2⟩⟩
        · exfalso
          apply hacc_er
          have ha_not_Γ : ∀ i, a ∉ C.Γ i := fun i => C.L_disjoint_Γ γ hγL i a (firstIn_some_mem hfirst).1
          have hcl : ∀ i ∈ C.R, ((S'.erase a) ∩ C.Γ i).Nonempty := by
            intro i hiR
            obtain ⟨x, hx⟩ := hacc'.2 i hiR
            have hx_ne_a : x ≠ a := fun hxa => by
              subst hxa; exact ha_not_Γ i (Finset.mem_inter.mp hx).2
            exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hx_ne_a, (Finset.mem_inter.mp hx).1⟩,
              (Finset.mem_inter.mp hx).2⟩⟩
          obtain ⟨i, hiR⟩ := hR
          exact ⟨(hcl i hiR).mono Finset.inter_subset_left, hcl⟩
end CellComb
section CentreLemma
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma orthoscheme_barycentre_foot_pos
    {d k : ℕ} (b : Fin (k + 1) → E d)
    (horth : ∀ i j : Fin k, i ≠ j → ⟪b i.succ - b i.castSucc, b j.succ - b j.castSucc⟫ = 0)
    (hne : ∀ i : Fin k, b i.succ - b i.castSucc ≠ 0)
    (S : Finset (Fin (k + 1))) (hS : S.Nonempty) :
    ∃ α : Fin (k + 1) → ℝ,
      (∀ i ∈ S, 0 < α i) ∧
      (∀ i ∉ S, α i = 0) ∧
      (∑ i : Fin (k + 1), α i = 1) ∧
      ∀ i ∈ S, ∀ j ∈ S,
        ⟪(∑ l : Fin (k + 1), ((k : ℝ) + 1)⁻¹ • b l) - ∑ l : Fin (k + 1), α l • b l,
         b i - b j⟫ = 0 := by
  let w : Fin (k + 1) → ℝ := fun _ => ((k : ℝ) + 1)⁻¹
  have hw_pos : ∀ i, 0 < w i := fun _ => inv_pos.mpr (by positivity)
  have hw_sum : ∑ i : Fin (k + 1), w i = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul]
    field_simp
  let t : Fin k → ℝ := pathOfBary w
  have ht_pos : ∀ i : Fin k, 0 < t i := by
    intro i
    dsimp [t, pathOfBary]
    calc (0 : ℝ) < w i.succ := hw_pos i.succ
      _ ≤ ∑ j : Fin (k + 1), if i.val < j.val then w j else 0 := by
          have := Finset.single_le_sum (f := fun j : Fin (k + 1) => if i.val < j.val then w j else 0)
            (fun j _ => by split_ifs <;> [exact (hw_pos j).le; exact le_rfl]) (Finset.mem_univ i.succ)
          simpa [Fin.val_succ] using this
  have ht_lt_one : ∀ i : Fin k, t i < 1 := by
    intro i
    dsimp [t, pathOfBary]
    have h0 : w 0 > 0 := hw_pos 0
    have hsum : ∑ j : Fin (k + 1), (if i.val < j.val then w j else 0) +
        ∑ j : Fin (k + 1), (if ¬ i.val < j.val then w j else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      convert hw_sum using 1
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hrest : w 0 ≤ ∑ j : Fin (k + 1), if ¬ i.val < j.val then w j else 0 := by
      have := Finset.single_le_sum (f := fun j : Fin (k + 1) => if ¬ i.val < j.val then w j else 0)
        (fun j _ => by split_ifs <;> [exact le_rfl; exact (hw_pos j).le]) (Finset.mem_univ 0)
      simpa using this
    linarith
  have ht_anti : StrictAnti t := by
    intro i j hij
    dsimp [t, pathOfBary]
    have hdiff : ∑ l : Fin (k + 1), (if i.val < l.val then w l else 0) -
        ∑ l : Fin (k + 1), (if j.val < l.val then w l else 0) =
        ∑ l : Fin (k + 1), (if i.val < l.val ∧ l.val ≤ j.val then w l else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hi : i.val < l.val <;> by_cases hj : j.val < l.val <;> simp_all [not_le, not_lt]
      all_goals omega
    have hpos_mid : 0 < ∑ l : Fin (k + 1), (if i.val < l.val ∧ l.val ≤ j.val then w l else 0) := by
      have hmem := Finset.single_le_sum
        (f := fun l : Fin (k + 1) => if i.val < l.val ∧ l.val ≤ j.val then w l else 0)
        (fun l _ => by split_ifs <;> [exact (hw_pos l).le; exact le_rfl])
        (Finset.mem_univ j.castSucc)
      have hcond : i.val < j.castSucc.val ∧ j.castSucc.val ≤ j.val := by
        simp only [Fin.val_castSucc]; exact ⟨hij, le_rfl⟩
      rw [if_pos hcond] at hmem
      linarith [hw_pos j.castSucc]
    linarith
  obtain ⟨α, hα_pos, hα_out, hα_sum, hα_orth⟩ :=
    orthoscheme_interior_projects_to_relint b hne horth t ht_pos ht_lt_one ht_anti S hS
  have hy_eq : orthoPoint b t = ∑ l : Fin (k + 1), w l • b l := orthoPoint_pathOfBary b w hw_sum
  refine ⟨α, hα_pos, hα_out, hα_sum, fun i hi j hj => ?_⟩
  have h := hα_orth i hi j hj
  rw [hy_eq] at h
  have hneg : (∑ l : Fin (k + 1), w l • b l) - ∑ l : Fin (k + 1), α l • b l =
      -((∑ l : Fin (k + 1), α l • b l) - ∑ l : Fin (k + 1), w l • b l) := by abel
  rw [hneg, inner_neg_left, h, neg_zero]
set_option maxHeartbeats 5000000 in
private lemma chainSteps_fst_mem {α : Type*} {l : List α} {s : α × α}
    (hs : s ∈ CellComb.chainSteps l) : s.1 ∈ l := by
  induction l with
  | nil => simp [CellComb.chainSteps] at hs
  | cons a tl ih =>
    cases tl with
    | nil => simp [CellComb.chainSteps] at hs
    | cons b rest =>
      simp only [CellComb.chainSteps, List.mem_cons] at hs
      rcases hs with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)
set_option maxHeartbeats 5000000 in
private lemma chainSteps_snd_mem {α : Type*} {l : List α} {s : α × α}
    (hs : s ∈ CellComb.chainSteps l) : s.2 ∈ l := by
  induction l with
  | nil => simp [CellComb.chainSteps] at hs
  | cons a tl ih =>
    cases tl with
    | nil => simp [CellComb.chainSteps] at hs
    | cons b rest =>
      simp only [CellComb.chainSteps, List.mem_cons] at hs
      rcases hs with rfl | hr
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)
set_option maxHeartbeats 5000000 in
private lemma chainSteps_snd_mem_tail {α : Type*} {h : α} {t : List α} {s : α × α}
    (hs : s ∈ CellComb.chainSteps (h :: t)) : s.2 ∈ t := by
  induction t generalizing h with
  | nil => simp [CellComb.chainSteps] at hs
  | cons b rest ih =>
    simp only [CellComb.chainSteps, List.mem_cons] at hs
    rcases hs with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hr)
set_option maxHeartbeats 5000000 in
private lemma chainSteps_subset_append_right {α : Type*} (pre : List α) {z : α} (post : List α)
    {s : α × α} (hs : s ∈ CellComb.chainSteps (z :: post)) :
    s ∈ CellComb.chainSteps (pre ++ z :: post) := by
  induction pre with
  | nil => exact hs
  | cons a tl ih =>
    cases tl with
    | nil => exact List.mem_cons_of_mem _ hs
    | cons b tl2 => exact List.mem_cons_of_mem _ ih
set_option maxHeartbeats 5000000 in
private lemma chainSteps_subset_append_left {α : Type*} (pre : List α) {z : α} (post : List α)
    {s : α × α} (hs : s ∈ CellComb.chainSteps (pre ++ [z])) :
    s ∈ CellComb.chainSteps (pre ++ z :: post) := by
  induction pre with
  | nil => simp [CellComb.chainSteps] at hs
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.cons_append, List.nil_append, CellComb.chainSteps, List.mem_cons,
        List.not_mem_nil, or_false] at hs
      subst hs
      cases post with
      | nil => exact List.mem_cons_self
      | cons b rest => exact List.mem_cons_self
    | cons b tl2 =>
      simp only [List.cons_append, CellComb.chainSteps, List.mem_cons] at hs ⊢
      rcases hs with rfl | hr
      · exact Or.inl rfl
      · exact Or.inr (ih hr)
set_option maxHeartbeats 5000000 in
private lemma telescope_chainSteps_orth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {α : Type*} (v : α → V) (u : V) :
    ∀ (l : List α) (a : α),
      (∀ s ∈ CellComb.chainSteps (l ++ [a]), ⟪v s.2 - v s.1, u⟫ = 0) →
      ∀ (hd : α) (tl : List α), l = hd :: tl → ⟪v a - v hd, u⟫ = 0
  | [], _, _, _, _, h => by cases h
  | [x], a, hst, hd, tl, h => by
    simp only [List.cons.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact hst (x, a) (by simp [CellComb.chainSteps])
  | x :: y :: rest, a, hst, hd, tl, h => by
    simp only [List.cons.injEq] at h
    rcases h with ⟨rfl, _⟩
    have h1 : ⟪v y - v x, u⟫ = 0 := hst (x, y) (by simp [CellComb.chainSteps])
    have h2 : ⟪v a - v y, u⟫ = 0 :=
      telescope_chainSteps_orth v u (y :: rest) a
        (fun s hs => hst s (by simp only [List.cons_append, CellComb.chainSteps, List.mem_cons]; exact Or.inr hs))
        y rest rfl
    have hsp : v a - v x = (v a - v y) + (v y - v x) := by abel
    rw [hsp, inner_add_left, h2, h1, add_zero]
set_option maxHeartbeats 5000000 in
private lemma telescope_tail_orth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {α : Type*} (v : α → V) (u : V) :
    ∀ (z : α) (post : List α) (a : α),
      a ∈ z :: post →
      (∀ s ∈ CellComb.chainSteps (z :: post), ⟪u, v s.2 - v s.1⟫ = 0) →
      ⟪u, v a - v z⟫ = 0
  | z, [], a, ha, _ => by
    have : a = z := by simpa using ha
    subst this; simp
  | z, b :: rest, a, ha, hst => by
    rcases List.mem_cons.mp ha with rfl | hrest
    · simp
    · have h1 : ⟪u, v b - v z⟫ = 0 := hst (z, b) (by simp [CellComb.chainSteps])
      have h2 : ⟪u, v a - v b⟫ = 0 :=
        telescope_tail_orth v u b rest a hrest
          (fun s hs => hst s (by simp only [CellComb.chainSteps, List.mem_cons]; exact Or.inr hs))
      have hsp : v a - v z = (v a - v b) + (v b - v z) := by abel
      rw [hsp, inner_add_right, h2, h1, add_zero]
set_option maxHeartbeats 5000000 in
private lemma append_mid_nodup_unique {α : Type*} {p₁ p₂ q₁ q₂ : List α} {z : α}
    (hnd : (p₁ ++ z :: q₁).Nodup)
    (heq : p₁ ++ z :: q₁ = p₂ ++ z :: q₂) : p₁ = p₂ := by
  induction p₁ generalizing p₂ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons a t =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      have hz_in : z ∈ q₁ := by
        rw [htail]; exact List.mem_append_right _ List.mem_cons_self
      exact absurd hz_in (List.nodup_cons.mp (by simpa using hnd)).1
  | cons a t ih =>
    cases p₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      have hnd' : (a :: (t ++ a :: q₁)).Nodup := hnd
      have hz_in : a ∈ t ++ a :: q₁ := List.mem_append_right _ List.mem_cons_self
      exact absurd hz_in (List.nodup_cons.mp hnd').1
    | cons b t₂ =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      have hnd' : (t ++ z :: q₁).Nodup := (List.nodup_cons.mp hnd).2
      exact congrArg (a :: ·) (ih hnd' htail)
set_option maxHeartbeats 5000000 in
lemma foot_minSet_eq_foot_face
    {d n ℓ : ℕ} (C : CellComb n ℓ) (v : Fin (n + 1) → E d)
    (F : Finset (Fin (n + 1))) (_hF : F.Nonempty)
    (x p : E d)
    (hstep_orth_min : ∀ s ∈ C.allChainSteps,
      ∀ a ∈ C.minSet Finset.univ, ∀ b ∈ C.minSet Finset.univ,
        ⟪v s.2 - v s.1, v a - v b⟫ = 0)
    (hstep_orth_step : ∀ s₁ ∈ C.allChainSteps, ∀ s₂ ∈ C.allChainSteps,
      s₁ ≠ s₂ → ⟪v s₁.2 - v s₁.1, v s₂.2 - v s₂.1⟫ = 0)
    (hx_aff : ∃ α : Fin (n + 1) → ℝ,
      (∀ i ∉ C.minSet Finset.univ, α i = 0) ∧ ∑ i, α i = 1 ∧ x = ∑ i, α i • v i)
    (hp_aff : ∃ β : Fin (n + 1) → ℝ,
      (∀ i ∉ C.minSet F, β i = 0) ∧ ∑ i, β i = 1 ∧ p = ∑ i, β i • v i)
    (hp_orth_min : ∀ a ∈ C.minSet F, ∀ b ∈ C.minSet F, ⟪x - p, v a - v b⟫ = 0) :
    ∀ a ∈ F, ∀ b ∈ F, ⟪x - p, v a - v b⟫ = 0 := by
  have htail_diff : ∀ {γ : List (Fin (n + 1))} (a z : Fin (n + 1)),
      γ ∈ C.L → CellComb.firstIn γ F = some z → a ∈ γ → a ∈ F →
      ⟪x - p, v a - v z⟫ = 0 := by
    intro γ a z hγ hfirst haγ haF
    obtain ⟨pre, post, hγeq, _, hpre_not⟩ := CellComb.firstIn_eq_some_index hfirst
    have ha_in_tail : a ∈ z :: post := by
      have ha_app : a ∈ pre ++ z :: post := hγeq ▸ haγ
      rcases List.mem_append.mp ha_app with hap | hzt
      · exact absurd haF (hpre_not a hap)
      · exact hzt
    refine telescope_tail_orth v (x - p) z post a ha_in_tail fun s hs => ?_
    have hs_all : s ∈ C.allChainSteps :=
      List.mem_flatMap.mpr ⟨γ, hγ, hγeq ▸ chainSteps_subset_append_right pre post hs⟩
    have hs_not_pre : ∀ s' ∈ CellComb.chainSteps (pre ++ [z]), s' ≠ s := by
      intro s' hs' hEq
      subst hEq
      have hnd : (pre ++ z :: post).Nodup := hγeq ▸ C.L_nodup γ hγ
      have hnd_pair := List.nodup_append.mp hnd
      have h1 : s'.2 ∈ post := chainSteps_snd_mem_tail hs
      have h2 : s'.2 ∈ pre ++ [z] := chainSteps_snd_mem hs'
      rcases List.mem_append.mp h2 with h2p | h2z
      · exact hnd_pair.2.2 s'.2 h2p s'.2 (List.mem_cons_of_mem z h1) rfl
      · have hz_eq : s'.2 = z := by simpa using h2z
        subst hz_eq
        exact (List.nodup_cons.mp hnd_pair.2.1).1 h1
    have horth_min_v : ∀ w ∈ C.minSet F, ∀ r ∈ C.minSet Finset.univ,
        ⟪v w - v r, v s.2 - v s.1⟫ = 0 := by
      intro w hw r hr
      rw [CellComb.mem_minSet_iff] at hw
      rcases hw with ⟨_, i, hiR, hwΓ⟩ | ⟨γ', hγ'L, hfirst'⟩
      · have hw_minV : w ∈ C.minSet Finset.univ :=
          (C.mem_minSet_iff _ _).mpr (Or.inl ⟨Finset.mem_univ w, i, hiR, hwΓ⟩)
        rw [real_inner_comm]
        exact hstep_orth_min s hs_all w hw_minV r hr
      · cases hγ'eq : γ' with
        | nil => exact absurd hγ'eq (C.L_nonempty γ' hγ'L)
        | cons r' rest' =>
          have hr'_minV : r' ∈ C.minSet Finset.univ := by
            refine (C.mem_minSet_iff _ _).mpr (Or.inr ⟨γ', hγ'L, ?_⟩)
            simp [CellComb.firstIn, hγ'eq]
          have hdecomp : v w - v r = (v w - v r') + (v r' - v r) := by abel
          rw [hdecomp, inner_add_left]
          have hpart2 : ⟪v r' - v r, v s.2 - v s.1⟫ = 0 := by
            rw [real_inner_comm]
            exact hstep_orth_min s hs_all r' hr'_minV r hr
          have hpart1 : ⟪v w - v r', v s.2 - v s.1⟫ = 0 := by
            obtain ⟨pre', post', hγ'dec, _, _⟩ := CellComb.firstIn_eq_some_index hfirst'
            have hsteps_ok : ∀ s' ∈ CellComb.chainSteps (pre' ++ [w]),
                ⟪v s'.2 - v s'.1, v s.2 - v s.1⟫ = 0 := by
              intro s' hs'
              have hs'_all : s' ∈ C.allChainSteps :=
                List.mem_flatMap.mpr ⟨γ', hγ'L, hγ'dec ▸ chainSteps_subset_append_left pre' post' hs'⟩
              have hne_ss' : s' ≠ s := by
                by_cases hgg : γ' = γ
                · subst hgg
                  have hzw : z = w := Option.some.inj (hfirst.symm.trans hfirst')
                  subst hzw
                  have hnd' : (pre' ++ z :: post').Nodup := hγ'dec ▸ C.L_nodup γ' hγ'L
                  have hpre_eq : pre' = pre := append_mid_nodup_unique hnd' (hγ'dec.symm.trans hγeq)
                  subst hpre_eq
                  exact hs_not_pre s' hs'
                · intro hEq
                  subst hEq
                  have hdisj : List.Disjoint γ' γ := by
                    have hpw := C.L_disjoint_chains
                    rw [List.pairwise_iff_getElem] at hpw
                    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hγ'L
                    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hγ
                    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
                    · exact hpw i₁ i₂ hi₁ hi₂ hlt
                    · subst heq; exact absurd rfl hgg
                    · exact fun x h1 h2 => hpw i₂ i₁ hi₂ hi₁ hgt h2 h1
                  have hs1_in_γ' : s'.1 ∈ γ' := by
                    rw [hγ'dec]
                    have h := chainSteps_fst_mem hs'
                    rcases List.mem_append.mp h with hp | hw'
                    · exact List.mem_append_left _ hp
                    · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl (by simpa using hw')))
                  have hs1_in_γ : s'.1 ∈ γ :=
                    hγeq ▸ List.mem_append_right _ (chainSteps_fst_mem hs)
                  exact hdisj hs1_in_γ' hs1_in_γ
              exact hstep_orth_step s' hs'_all s hs_all hne_ss'
            cases hpre' : pre' with
            | nil =>
              have hrw : r' = w := by
                rw [hpre'] at hγ'dec
                have h := hγ'eq.symm.trans hγ'dec
                simp only [List.nil_append, List.cons.injEq] at h
                exact h.1
              subst hrw; simp
            | cons pa pt =>
              have hrp : r' = pa := by
                rw [hpre'] at hγ'dec
                have h := hγ'eq.symm.trans hγ'dec
                simp only [List.cons_append, List.cons.injEq] at h
                exact h.1
              subst hrp
              exact telescope_chainSteps_orth v (v s.2 - v s.1) pre' w hsteps_ok r' pt hpre'
          rw [hpart1, hpart2, add_zero]
    obtain ⟨α, hα_out, hα_sum, hx_eq⟩ := hx_aff
    obtain ⟨β, hβ_out, hβ_sum, hp_eq⟩ := hp_aff
    obtain ⟨r₀, hr₀⟩ := C.minSet_nonempty_of_nonempty (F := Finset.univ) Finset.univ_nonempty
    have hexp : x - p = (∑ i, α i • (v i - v r₀)) - ∑ j, β j • (v j - v r₀) := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
          hα_sum, hβ_sum, one_smul, ← hx_eq, ← hp_eq]
      abel
    rw [hexp, inner_sub_left, sum_inner, sum_inner]
    have h1 : ∑ i, ⟪α i • (v i - v r₀), v s.2 - v s.1⟫ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ C.minSet Finset.univ
      · rw [real_inner_smul_left, real_inner_comm, hstep_orth_min s hs_all i hi r₀ hr₀, mul_zero]
      · rw [hα_out i hi, zero_smul, inner_zero_left]
    have h2 : ∑ j, ⟪β j • (v j - v r₀), v s.2 - v s.1⟫ = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ C.minSet F
      · rw [real_inner_smul_left, horth_min_v j hj r₀ hr₀, mul_zero]
      · rw [hβ_out j hj, zero_smul, inner_zero_left]
    rw [h1, h2, sub_self]
  have hrep : ∀ a ∈ F, ∃ a₀ ∈ C.minSet F, ⟪x - p, v a - v a₀⟫ = 0 := by
    intro a haF
    rcases C.cover a with ⟨i, hiR, haΓ⟩ | ⟨γ, hγL, haγ⟩
    · exact ⟨a, (C.mem_minSet_iff F a).mpr (Or.inl ⟨haF, i, hiR, haΓ⟩), by simp⟩
    · have hsome : (CellComb.firstIn γ F).isSome := CellComb.firstIn_isSome_iff.mpr ⟨a, haγ, haF⟩
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsome
      exact ⟨z, (C.mem_minSet_iff F z).mpr (Or.inr ⟨γ, hγL, hz⟩), htail_diff a z hγL hz haγ haF⟩
  intro a ha b hb
  obtain ⟨a₀, ha₀, hda⟩ := hrep a ha
  obtain ⟨b₀, hb₀, hdb⟩ := hrep b hb
  have hsp : v a - v b = (v a - v a₀) + (v a₀ - v b₀) - (v b - v b₀) := by abel
  rw [hsp, inner_sub_right, inner_add_right, hda, hdb, hp_orth_min a₀ ha₀ b₀ hb₀]
  ring
set_option maxHeartbeats 5000000 in
lemma exists_bary_foot_tendsto
    {d m : ℕ} {w : ℕ → Fin (m + 1) → E d} {w₀ : Fin (m + 1) → E d}
    {x : ℕ → E d} {x₀ : E d} {α₀ : Fin (m + 1) → ℝ}
    (haff : AffineIndependent ℝ w₀)
    (hw : ∀ i : Fin (m + 1), Tendsto (fun j => w j i) atTop (𝓝 (w₀ i)))
    (hx : Tendsto x atTop (𝓝 x₀))
    (hα₀_sum : ∑ i : Fin (m + 1), α₀ i = 1)
    (hα₀_orth : ∀ i j : Fin (m + 1), ⟪(∑ l, α₀ l • w₀ l) - x₀, w₀ i - w₀ j⟫ = 0) :
    ∃ α : ℕ → Fin (m + 1) → ℝ,
      Tendsto α atTop (𝓝 α₀) ∧
      (∀ j, ∑ i : Fin (m + 1), α j i = 1) ∧
      ∀ᶠ j in atTop, ∀ i₁ i₂ : Fin (m + 1),
        ⟪(∑ l, α j l • w j l) - x j, w j i₁ - w j i₂⟫ = 0 := by
  let u : ℕ → Fin m → E d := fun j q => w j q.succ - w j 0
  let u₀ : Fin m → E d := fun q => w₀ q.succ - w₀ 0
  let y : ℕ → E d := fun j => x j - w j 0
  let y₀ : E d := x₀ - w₀ 0
  let β₀ : Fin m → ℝ := fun q => α₀ q.succ
  have hli : LinearIndependent ℝ u₀ := by
    have h := (affineIndependent_iff_linearIndependent_vsub ℝ w₀ (0 : Fin (m + 1))).mp haff
    let e : Fin m → {i : Fin (m + 1) // i ≠ 0} := fun q => ⟨q.succ, Fin.succ_ne_zero q⟩
    have he_inj : Function.Injective e := fun a b hab =>
      Fin.succ_injective m (congrArg Subtype.val hab)
    exact (h.comp e he_inj)
  have hu : ∀ q : Fin m, Tendsto (fun j => u j q) atTop (𝓝 (u₀ q)) :=
    fun q => (hw q.succ).sub (hw 0)
  have hy : Tendsto y atTop (𝓝 y₀) := hx.sub (hw 0)
  have hβ₀_orth : ∀ p : Fin m, ⟪(∑ q : Fin m, β₀ q • u₀ q) - y₀, u₀ p⟫ = 0 := by
    intro p
    have hsum_eq : (∑ q : Fin m, β₀ q • u₀ q) - y₀ = (∑ l : Fin (m + 1), α₀ l • w₀ l) - x₀ := by
      have h1 : ∑ l : Fin (m + 1), α₀ l • w₀ l = α₀ 0 • w₀ 0 + ∑ q : Fin m, α₀ q.succ • w₀ q.succ :=
        Fin.sum_univ_succ _
      have h2 : ∑ l : Fin (m + 1), α₀ l = α₀ 0 + ∑ q : Fin m, α₀ q.succ := Fin.sum_univ_succ _
      have h3 : ∑ q : Fin m, β₀ q • u₀ q = (∑ q : Fin m, α₀ q.succ • w₀ q.succ) - (∑ q : Fin m, α₀ q.succ) • w₀ 0 := by
        simp_rw [β₀, u₀, smul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [h1, h3]
      have hα0 : α₀ 0 = 1 - ∑ q : Fin m, α₀ q.succ := by linarith
      rw [hα0]
      dsimp [y₀]
      rw [sub_smul, one_smul]
      abel
    rw [hsum_eq]
    exact hα₀_orth p.succ 0
  obtain ⟨β, hβ_tend, hβ_ev⟩ := exists_gram_solution_tendsto hli hu hy hβ₀_orth
  let α : ℕ → Fin (m + 1) → ℝ := fun j =>
    Fin.cons (1 - ∑ q : Fin m, β j q) (β j)
  refine ⟨α, ?_, ?_, ?_⟩
  · rw [tendsto_pi_nhds]
    intro i
    cases i using Fin.cases with
    | zero =>
      have hsum_tend : Tendsto (fun j => ∑ q : Fin m, β j q) atTop (𝓝 (∑ q : Fin m, β₀ q)) :=
        tendsto_finsetSum _ fun q _ => (tendsto_pi_nhds.mp hβ_tend) q
      have h0 : α₀ 0 = 1 - ∑ q : Fin m, β₀ q := by
        have := Fin.sum_univ_succ α₀
        linarith
      rw [h0]
      simpa [α] using tendsto_const_nhds.sub hsum_tend
    | succ q =>
      simpa [α] using (tendsto_pi_nhds.mp hβ_tend) q
  · intro j
    rw [Fin.sum_univ_succ]
    simp [α]
  · refine hβ_ev.mono fun j hj i₁ i₂ => ?_
    have hsum_eq : (∑ l : Fin (m + 1), α j l • w j l) - x j =
        (∑ q : Fin m, β j q • u j q) - y j := by
      rw [Fin.sum_univ_succ]
      simp only [α, Fin.cons_zero, Fin.cons_succ]
      have h3 : ∑ q : Fin m, β j q • u j q =
          (∑ q : Fin m, β j q • w j q.succ) - (∑ q : Fin m, β j q) • w j 0 := by
        simp_rw [u, smul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [h3]; dsimp [y]; rw [sub_smul, one_smul]; abel
    have hdiff : ∀ i : Fin (m + 1), ⟪(∑ l, α j l • w j l) - x j, w j i - w j 0⟫ = 0 := by
      intro i
      cases i using Fin.cases with
      | zero => simp
      | succ p => rw [hsum_eq]; exact hj p
    have hsp : w j i₁ - w j i₂ = (w j i₁ - w j 0) - (w j i₂ - w j 0) := by abel
    rw [hsp, inner_sub_right, hdiff i₁, hdiff i₂, sub_self]
set_option maxHeartbeats 5000000 in
lemma centre_lemma_terminal
    {d n ℓ : ℕ} (C : CellComb n ℓ) (hR : C.R = ∅)
    (v : ℕ → Fin (n + 1) → E d)
    (u : Fin C.L.length → E d)
    (hL_pos : 0 < C.L.length)
    (hu_orth : ∀ i j : Fin (C.L.length - 1), i ≠ j →
      ⟪u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩,
       u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩⟫ = 0)
    (hu_ne : ∀ i : Fin (C.L.length - 1),
      u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩ ≠ 0)
    (hlim : ∀ idx : Fin C.L.length, ∀ x ∈ C.L.get idx,
      Tendsto (fun j => v j x) atTop (𝓝 (u idx)))
    (hstep_orth_min : ∀ j, ∀ s ∈ C.allChainSteps,
      ∀ a ∈ C.minSet Finset.univ, ∀ b ∈ C.minSet Finset.univ,
        ⟪v j s.2 - v j s.1, v j a - v j b⟫ = 0)
    (hstep_orth_step : ∀ j, ∀ s₁ ∈ C.allChainSteps, ∀ s₂ ∈ C.allChainSteps,
      s₁ ≠ s₂ → ⟪v j s₁.2 - v j s₁.1, v j s₂.2 - v j s₂.1⟫ = 0) :
    let x_seq : ℕ → E d := fun j =>
      ∑ idx : Fin C.L.length, (C.L.length : ℝ)⁻¹ •
        v j ((C.L.get idx).head (C.L_nonempty _ (List.get_mem _ _)))
    ∀ᶠ j in atTop, ∃ β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ,
      (∀ F, C.IsAcceptable F → ∀ a ∈ C.minSet F, 0 < β F a) ∧
      (∀ F, C.IsAcceptable F → ∀ a ∉ C.minSet F, β F a = 0) ∧
      (∀ F, C.IsAcceptable F → ∑ a : Fin (n + 1), β F a = 1) ∧
      ∀ F, C.IsAcceptable F → ∀ a ∈ F, ∀ b ∈ F,
        ⟪x_seq j - faceFoot (v j) β F, v j a - v j b⟫ = 0 := by
  intro x_seq
  let q := C.L.length
  let k := q - 1
  have hk : q = k + 1 := by omega
  let u' : Fin (k + 1) → E d := fun i => u ⟨i.val, by omega⟩
  have hu'_orth : ∀ i j : Fin k, i ≠ j → ⟪u' i.succ - u' i.castSucc, u' j.succ - u' j.castSucc⟫ = 0 := by
    intro i j hij
    exact hu_orth ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (fun h => hij (Fin.ext (congrArg Fin.val h)))
  have hu'_ne : ∀ i : Fin k, u' i.succ - u' i.castSucc ≠ 0 :=
    fun i => hu_ne ⟨i.val, by omega⟩
  have hu'_aff : AffineIndependent ℝ u' := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ u' (0 : Fin (k + 1))]
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hinner_vsub : ∀ (l : Fin k) (i : Fin (k + 1)),
        ⟪u' i - u' 0, u' l.succ - u' l.castSucc⟫ =
          if l.val < i.val then ‖u' l.succ - u' l.castSucc‖ ^ 2 else 0 := by
      intro l i
      rw [vsub_zero_eq_sum_steps u' i, sum_inner]
      have hsum : ∑ r : Fin k, ⟪if r.val < i.val then u' r.succ - u' r.castSucc else 0,
            u' l.succ - u' l.castSucc⟫ =
          ⟪if l.val < i.val then u' l.succ - u' l.castSucc else 0,
            u' l.succ - u' l.castSucc⟫ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
        have hrest : ∑ r ∈ Finset.univ.erase l,
            ⟪if r.val < i.val then u' r.succ - u' r.castSucc else 0,
              u' l.succ - u' l.castSucc⟫ = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          split_ifs
          · exact hu'_orth r l (Finset.ne_of_mem_erase hr)
          · simp
        rw [hrest, add_zero]
      rw [hsum]
      split_ifs
      · exact real_inner_self_eq_norm_sq _
      · simp
    have hstep_sum : ∀ l : Fin k,
        ⟪∑ i : {i : Fin (k + 1) // i ≠ 0}, a i • (u' i.val - u' 0),
         u' l.succ - u' l.castSucc⟫ =
        (∑ i : {i : Fin (k + 1) // i ≠ 0}, if l.val < i.val.val then a i else 0) *
          ‖u' l.succ - u' l.castSucc‖ ^ 2 := by
      intro l
      rw [sum_inner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left, hinner_vsub l i.val]
      split_ifs <;> ring
    have htail_zero : ∀ l : Fin k,
        ∑ i : {i : Fin (k + 1) // i ≠ 0}, (if l.val < i.val.val then a i else 0) = 0 := by
      intro l
      have h0 := hstep_sum l
      have ha' : ∑ i : {i : Fin (k + 1) // i ≠ 0}, a i • (u' i.val - u' 0) = 0 := ha
      rw [ha', inner_zero_left] at h0
      have hnsq_pos : 0 < ‖u' l.succ - u' l.castSucc‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (hu'_ne l))
      exact (mul_eq_zero.mp h0.symm).resolve_right hnsq_pos.ne'
    intro i
    have haux : ∀ m : ℕ, ∀ j : {j : Fin (k + 1) // j ≠ 0}, k - j.val.val = m → a j = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro j hmj
        have hj_pos : 0 < j.val.val := Nat.pos_of_ne_zero (fun h => j.property (Fin.ext h))
        let l : Fin k := ⟨j.val.val - 1, by omega⟩
        have htz := htail_zero l
        have hsplit : ∑ i : {i : Fin (k + 1) // i ≠ 0}, (if l.val < i.val.val then a i else 0) = a j := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          have hcond_j : l.val < j.val.val := by change j.val.val - 1 < j.val.val; omega
          rw [if_pos hcond_j]
          have hrest : ∑ i ∈ Finset.univ.erase j, (if l.val < i.val.val then a i else 0) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            split_ifs with hli
            · have hne : i.val.val ≠ j.val.val := Fin.val_ne_of_ne (Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hi))
              have hgt : j.val.val < i.val.val := by change j.val.val - 1 < i.val.val at hli; omega
              exact ihm (k - i.val.val) (by omega) i rfl
            · rfl
          rw [hrest, add_zero]
        linarith
    exact haux (k - i.val.val) i rfl
  have hx_tend : Tendsto x_seq atTop (𝓝 (∑ i : Fin (k + 1), ((k : ℝ) + 1)⁻¹ • u' i)) := by
    let e : Fin (k + 1) ≃ Fin q := finCongr hk.symm
    have heq_sum : ∀ j, x_seq j = ∑ i : Fin (k + 1), ((k : ℝ) + 1)⁻¹ •
        v j ((C.L.get (e i)).head (C.L_nonempty _ (List.get_mem _ _))) := by
      intro j
      dsimp [x_seq]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hcast : (C.L.length : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk
      rw [hcast]
    have hx_eq : x_seq = fun j => ∑ i : Fin (k + 1), ((k : ℝ) + 1)⁻¹ •
        v j ((C.L.get (e i)).head (C.L_nonempty _ (List.get_mem _ _))) := funext heq_sum
    rw [hx_eq]
    refine tendsto_finsetSum _ fun i _ => ?_
    refine (hlim (e i) _ (List.head_mem _)).const_smul _
  have hface : ∀ F : Finset (Fin (n + 1)), C.IsAcceptable F →
      ∀ᶠ j in atTop, ∃ βF : Fin (n + 1) → ℝ,
        (∀ a ∈ C.minSet F, 0 < βF a) ∧
        (∀ a ∉ C.minSet F, βF a = 0) ∧
        (∑ a : Fin (n + 1), βF a = 1) ∧
        ∀ a ∈ F, ∀ b ∈ F,
          ⟪x_seq j - ∑ x, βF x • v j x, v j a - v j b⟫ = 0 := by
    intro F hF
    let S : Finset (Fin (k + 1)) :=
      Finset.univ.filter (fun i => (CellComb.firstIn (C.L.get ⟨i.val, by omega⟩) F).isSome)
    have hS_ne : S.Nonempty := by
      obtain ⟨a, haF⟩ := hF.1
      rcases C.cover a with ⟨i, hiR, _⟩ | ⟨γ, hγL, haγ⟩
      · rw [hR] at hiR; exact absurd hiR (Finset.notMem_empty i)
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hγL
        let i : Fin (k + 1) := ⟨idx, by omega⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        exact CellComb.firstIn_isSome_iff.mpr ⟨a, haγ, haF⟩
    obtain ⟨α₀, hα₀_pos, hα₀_out, hα₀_sum, hα₀_orth⟩ :=
      orthoscheme_barycentre_foot_pos u' hu'_orth hu'_ne S hS_ne
    let m := S.card - 1
    have hm : S.card = m + 1 := by have := hS_ne.card_pos; omega
    let emb : Fin (m + 1) ↪o Fin (k + 1) := S.orderEmbOfFin hm
    let z : Fin (m + 1) → Fin (n + 1) := fun r =>
      let i := emb r
      (CellComb.firstIn (C.L.get ⟨i.val, by omega⟩) F).get (by
        exact (Finset.mem_filter.mp (S.orderEmbOfFin_mem hm r)).2)
    have hz_min : ∀ r : Fin (m + 1), z r ∈ C.minSet F := by
      intro r
      let i := emb r
      refine (C.mem_minSet_iff F (z r)).mpr (Or.inr ⟨C.L.get ⟨i.val, by omega⟩, List.get_mem _ _, ?_⟩)
      exact (Option.some_get _).symm
    have hz_mem_of_min : ∀ a ∈ C.minSet F, ∃ r : Fin (m + 1), z r = a := by
      intro a ha
      rw [CellComb.mem_minSet_iff] at ha
      rcases ha with ⟨_, i, hiR, _⟩ | ⟨γ, hγL, hfirst⟩
      · rw [hR] at hiR; exact absurd hiR (Finset.notMem_empty i)
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hγL
        let i : Fin (k + 1) := ⟨idx, by omega⟩
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change (CellComb.firstIn C.L[idx] F).isSome
          rw [hfirst]; rfl⟩
        have hrange : i ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact hiS
        obtain ⟨r, hr⟩ := hrange
        refine ⟨r, ?_⟩
        dsimp [z]
        have heq : (emb r).val = idx := congrArg Fin.val hr
        have hget : CellComb.firstIn (C.L.get ⟨(emb r).val, by omega⟩) F = some a := by
          have : (⟨(emb r).val, by omega⟩ : Fin C.L.length) = ⟨idx, hidx⟩ := Fin.ext heq
          rw [this]; exact hfirst
        exact Option.some.inj ((Option.some_get _).trans hget)
    have hz_inj : Function.Injective z := by
      intro r₁ r₂ hzz
      by_contra hne
      have hi_ne : (emb r₁).val ≠ (emb r₂).val := Fin.val_ne_of_ne (emb.injective.ne hne)
      have h1 : z r₁ ∈ C.L.get ⟨(emb r₁).val, by omega⟩ :=
        (CellComb.firstIn_some_mem (Option.some_get _).symm).1
      have h2 : z r₂ ∈ C.L.get ⟨(emb r₂).val, by omega⟩ :=
        (CellComb.firstIn_some_mem (Option.some_get _).symm).1
      rw [hzz] at h1
      have hpw := C.L_disjoint_chains
      rw [List.pairwise_iff_getElem] at hpw
      rcases lt_trichotomy (emb r₁).val (emb r₂).val with hlt | heq | hgt
      · exact hpw _ _ _ _ hlt h1 h2
      · exact hi_ne heq
      · exact hpw _ _ _ _ hgt h2 h1
    let w : ℕ → Fin (m + 1) → E d := fun j r => v j (z r)
    let w₀ : Fin (m + 1) → E d := fun r => u' (emb r)
    have hw_aff : AffineIndependent ℝ w₀ := hu'_aff.comp_embedding emb.toEmbedding
    have hw_tend : ∀ r : Fin (m + 1), Tendsto (fun j => w j r) atTop (𝓝 (w₀ r)) := by
      intro r
      exact hlim ⟨(emb r).val, by omega⟩ (z r) (CellComb.firstIn_some_mem (Option.some_get _).symm).1
    let αS : Fin (m + 1) → ℝ := fun r => α₀ (emb r)
    have hαS_sum : ∑ r : Fin (m + 1), αS r = 1 := by
      have : ∑ i : Fin (k + 1), α₀ i = ∑ i ∈ S, α₀ i :=
        (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hα₀_out i hi).symm
      rw [← hα₀_sum, this]
      refine Finset.sum_bij (fun (r : Fin (m + 1)) _ => emb r)
        (fun r _ => S.orderEmbOfFin_mem hm r)
        (fun r₁ _ r₂ _ h => emb.injective h)
        (fun i hi => by
          have : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi
          obtain ⟨r, rfl⟩ := this
          exact ⟨r, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hαS_orth : ∀ r₁ r₂ : Fin (m + 1),
        ⟪(∑ l, αS l • w₀ l) - ∑ i : Fin (k + 1), ((k : ℝ) + 1)⁻¹ • u' i, w₀ r₁ - w₀ r₂⟫ = 0 := by
      intro r₁ r₂
      have hsum_eq : ∑ l : Fin (m + 1), αS l • w₀ l = ∑ i : Fin (k + 1), α₀ i • u' i := by
        have hsub : ∑ i : Fin (k + 1), α₀ i • u' i = ∑ i ∈ S, α₀ i • u' i :=
          (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [hα₀_out i hi, zero_smul]).symm
        rw [hsub]
        refine Finset.sum_bij (fun (r : Fin (m + 1)) _ => emb r)
          (fun r _ => S.orderEmbOfFin_mem hm r)
          (fun r₁ _ r₂ _ h => emb.injective h)
          (fun i hi => by
            have : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi
            obtain ⟨r, rfl⟩ := this
            exact ⟨r, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hsum_eq]
      have h := hα₀_orth (emb r₁) (S.orderEmbOfFin_mem hm r₁) (emb r₂) (S.orderEmbOfFin_mem hm r₂)
      have hneg : (∑ i : Fin (k + 1), α₀ i • u' i) - ∑ i : Fin (k + 1), ((k : ℝ) + 1)⁻¹ • u' i =
          -((∑ i : Fin (k + 1), ((k : ℝ) + 1)⁻¹ • u' i) - ∑ i : Fin (k + 1), α₀ i • u' i) := by abel
      rw [hneg, inner_neg_left, h, neg_zero]
    obtain ⟨α, hα_tend, hα_sum, hα_ev⟩ := exists_bary_foot_tendsto hw_aff hw_tend hx_tend hαS_sum hαS_orth
    have hα_pos_ev : ∀ᶠ j in atTop, ∀ r : Fin (m + 1), 0 < α j r := by
      rw [Filter.eventually_all]; intro r
      exact ((tendsto_pi_nhds.mp hα_tend) r).eventually (Ioi_mem_nhds (hα₀_pos _ (S.orderEmbOfFin_mem hm r)))
    refine (hα_ev.and hα_pos_ev).mono fun j ⟨horth_j, hpos_j⟩ => ?_
    let βF : Fin (n + 1) → ℝ := fun a =>
      if h : ∃ r : Fin (m + 1), z r = a then α j h.choose else 0
    have hβF_z : ∀ r : Fin (m + 1), βF (z r) = α j r := by
      intro r
      have hex : ∃ r' : Fin (m + 1), z r' = z r := ⟨r, rfl⟩
      simp only [βF, dif_pos hex]
      exact congrArg (α j) (hz_inj hex.choose_spec)
    have hβF_out : ∀ a ∉ C.minSet F, βF a = 0 := by
      intro a ha
      have hnex : ¬ ∃ r : Fin (m + 1), z r = a := fun ⟨r, hr⟩ => ha (hr ▸ hz_min r)
      simp [βF, dif_neg hnex]
    have hβF_sum : ∑ a : Fin (n + 1), βF a = 1 := by
      have hsub : ∑ a : Fin (n + 1), βF a = ∑ r : Fin (m + 1), α j r := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image z))]
        · rw [Finset.sum_image (fun r₁ _ r₂ _ h => hz_inj h)]
          exact Finset.sum_congr rfl fun r _ => hβF_z r
        · intro a _ ha
          have hnex : ¬ ∃ r : Fin (m + 1), z r = a := fun ⟨r, hr⟩ =>
            ha (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
          simp [βF, dif_neg hnex]
      rw [hsub, hα_sum j]
    have hβF_pt : ∑ a : Fin (n + 1), βF a • v j a = ∑ r : Fin (m + 1), α j r • w j r := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image z))]
      · rw [Finset.sum_image (fun r₁ _ r₂ _ h => hz_inj h)]
        exact Finset.sum_congr rfl fun r _ => by rw [hβF_z r]
      · intro a _ ha
        have hnex : ¬ ∃ r : Fin (m + 1), z r = a := fun ⟨r, hr⟩ =>
          ha (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
        simp [βF, dif_neg hnex]
    refine ⟨βF, ?_, hβF_out, hβF_sum, ?_⟩
    · intro a ha
      obtain ⟨r, rfl⟩ := hz_mem_of_min a ha
      rw [hβF_z r]; exact hpos_j r
    · have hx_aff : ∃ γ : Fin (n + 1) → ℝ,
          (∀ i ∉ C.minSet Finset.univ, γ i = 0) ∧ ∑ i, γ i = 1 ∧ x_seq j = ∑ i, γ i • v j i := by
        let rootFn : Fin C.L.length → Fin (n + 1) :=
          fun idx => (C.L.get idx).head (C.L_nonempty _ (List.get_mem _ _))
        have hroot_inj : Function.Injective rootFn := by
          intro i₁ i₂ heq
          by_contra hne
          have h1 : rootFn i₁ ∈ C.L.get i₁ := List.head_mem _
          have h2 : rootFn i₂ ∈ C.L.get i₂ := List.head_mem _
          rw [heq] at h1
          have hpw := C.L_disjoint_chains
          rw [List.pairwise_iff_getElem] at hpw
          rcases lt_trichotomy i₁.val i₂.val with hlt | heq' | hgt
          · exact hpw _ _ _ _ hlt h1 h2
          · exact hne (Fin.ext heq')
          · exact hpw _ _ _ _ hgt h2 h1
        have hfirst_head : ∀ (l : List (Fin (n + 1))) (hne : l ≠ []),
            CellComb.firstIn l Finset.univ = some (l.head hne) := by
          intro l hne
          cases l with
          | nil => exact absurd rfl hne
          | cons hd tl => simp [CellComb.firstIn]
        have hroot_min : ∀ idx : Fin C.L.length, rootFn idx ∈ C.minSet Finset.univ := by
          intro idx
          exact (C.mem_minSet_iff _ _).mpr (Or.inr ⟨C.L.get idx, List.get_mem _ _, hfirst_head _ _⟩)
        let γ : Fin (n + 1) → ℝ := fun a =>
          if a ∈ Finset.univ.image rootFn then (C.L.length : ℝ)⁻¹ else 0
        refine ⟨γ, ?_, ?_, ?_⟩
        · intro a ha
          have : a ∉ Finset.univ.image rootFn := fun h => by
            obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp h
            exact ha (hroot_min idx)
          exact if_neg this
        · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image rootFn))]
          · rw [Finset.sum_image (fun i₁ _ i₂ _ h => hroot_inj h)]
            simp [γ, Finset.sum_const, nsmul_eq_mul]
            field_simp [Nat.cast_ne_zero.mpr hL_pos.ne']
          · intro a _ ha; exact if_neg ha
        · dsimp [x_seq]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image rootFn))]
          · rw [Finset.sum_image (fun i₁ _ i₂ _ h => hroot_inj h)]
            exact Finset.sum_congr rfl fun idx _ => by simp [γ, rootFn]
          · intro a _ ha; change (if a ∈ Finset.univ.image rootFn then (C.L.length : ℝ)⁻¹ else 0) • v j a = 0; rw [if_neg ha, zero_smul]
      have hp_orth_min : ∀ a ∈ C.minSet F, ∀ b ∈ C.minSet F,
          ⟪x_seq j - ∑ x, βF x • v j x, v j a - v j b⟫ = 0 := by
        intro a ha b hb
        obtain ⟨r₁, rfl⟩ := hz_mem_of_min a ha
        obtain ⟨r₂, rfl⟩ := hz_mem_of_min b hb
        rw [hβF_pt]
        have h := horth_j r₁ r₂
        have hneg : x_seq j - ∑ r, α j r • w j r = -((∑ r, α j r • w j r) - x_seq j) := by abel
        rw [hneg, inner_neg_left, h, neg_zero]
      exact foot_minSet_eq_foot_face C (v j) F hF.1 (x_seq j) (∑ x, βF x • v j x)
        (hstep_orth_min j) (hstep_orth_step j) hx_aff ⟨βF, hβF_out, hβF_sum, rfl⟩ hp_orth_min
  have hall : ∀ᶠ j in atTop, ∀ F : Finset (Fin (n + 1)),
      C.IsAcceptable F →
      ∃ βF : Fin (n + 1) → ℝ,
        (∀ a ∈ C.minSet F, 0 < βF a) ∧
        (∀ a ∉ C.minSet F, βF a = 0) ∧
        (∑ a : Fin (n + 1), βF a = 1) ∧
        ∀ a ∈ F, ∀ b ∈ F,
          ⟪x_seq j - ∑ x, βF x • v j x, v j a - v j b⟫ = 0 := by
    rw [Filter.eventually_all]
    intro F
    by_cases hF : C.IsAcceptable F
    · exact (hface F hF).mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => absurd h hF
  refine hall.mono fun j hj => ?_
  classical
  let β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ := fun F =>
    if hF : C.IsAcceptable F then (hj F hF).choose else 0
  refine ⟨β, ?_, ?_, ?_, ?_⟩
  · intro F hF a ha; simpa [β, dif_pos hF] using (hj F hF).choose_spec.1 a ha
  · intro F hF a ha; simpa [β, dif_pos hF] using (hj F hF).choose_spec.2.1 a ha
  · intro F hF; simpa [β, dif_pos hF] using (hj F hF).choose_spec.2.2.1
  · intro F hF a ha b hb; simpa [β, dif_pos hF, faceFoot] using (hj F hF).choose_spec.2.2.2 a ha b hb
end CentreLemma
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter
open scoped RealInnerProductSpace Topology
set_option maxHeartbeats 5000000 in
lemma linearIndependent_three_orth
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (u₁ : ι₁ → V) (u₂ : ι₂ → V) (u₃ : ι₃ → V)
    (h₁ : LinearIndependent ℝ u₁)
    (h₂ : LinearIndependent ℝ u₂)
    (h₃ : LinearIndependent ℝ u₃)
    (h₁₂ : ∀ i j, ⟪u₁ i, u₂ j⟫ = 0)
    (h₁₃ : ∀ i j, ⟪u₁ i, u₃ j⟫ = 0)
    (h₂₃ : ∀ i j, ⟪u₂ i, u₃ j⟫ = 0) :
    LinearIndependent ℝ (Sum.elim u₁ (Sum.elim u₂ u₃)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let w₁ : V := ∑ i : ι₁, a (Sum.inl i) • u₁ i
  let w₂ : V := ∑ i : ι₂, a (Sum.inr (Sum.inl i)) • u₂ i
  let w₃ : V := ∑ i : ι₃, a (Sum.inr (Sum.inr i)) • u₃ i
  have hsum : w₁ + w₂ + w₃ = 0 := by
    have : ∑ x : ι₁ ⊕ ι₂ ⊕ ι₃, a x • Sum.elim u₁ (Sum.elim u₂ u₃) x = w₁ + (w₂ + w₃) := by
      simp [Fintype.sum_sum_type, w₁, w₂, w₃]
    rw [this] at ha
    simpa [add_assoc] using ha
  have hw₁₂ : ⟪w₁, w₂⟫ = 0 := by
    rw [sum_inner]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [real_inner_smul_left, inner_sum]
    have : ∑ j : ι₂, ⟪u₁ i, a (Sum.inr (Sum.inl j)) • u₂ j⟫ = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [real_inner_smul_right, h₁₂ i j, mul_zero]
    rw [this, mul_zero]
  have hw₁₃ : ⟪w₁, w₃⟫ = 0 := by
    rw [sum_inner]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [real_inner_smul_left, inner_sum]
    have : ∑ j : ι₃, ⟪u₁ i, a (Sum.inr (Sum.inr j)) • u₃ j⟫ = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [real_inner_smul_right, h₁₃ i j, mul_zero]
    rw [this, mul_zero]
  have hw₂₃ : ⟪w₂, w₃⟫ = 0 := by
    rw [sum_inner]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [real_inner_smul_left, inner_sum]
    have : ∑ j : ι₃, ⟪u₂ i, a (Sum.inr (Sum.inr j)) • u₃ j⟫ = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [real_inner_smul_right, h₂₃ i j, mul_zero]
    rw [this, mul_zero]
  have hnorm : ⟪w₁, w₁⟫ + ⟪w₂, w₂⟫ + ⟪w₃, w₃⟫ = 0 := by
    have h0 : ⟪w₁ + w₂ + w₃, w₁ + w₂ + w₃⟫ = 0 := by rw [hsum, inner_zero_left]
    simp only [inner_add_left, inner_add_right] at h0
    have hw₂₁ : ⟪w₂, w₁⟫ = 0 := by rw [real_inner_comm]; exact hw₁₂
    have hw₃₁ : ⟪w₃, w₁⟫ = 0 := by rw [real_inner_comm]; exact hw₁₃
    have hw₃₂ : ⟪w₃, w₂⟫ = 0 := by rw [real_inner_comm]; exact hw₂₃
    linarith
  have h1z : w₁ = 0 := norm_eq_zero.mp (by
    nlinarith [real_inner_self_eq_norm_sq w₁, real_inner_self_eq_norm_sq w₂,
               real_inner_self_eq_norm_sq w₃, norm_nonneg w₁, norm_nonneg w₂, norm_nonneg w₃])
  have h2z : w₂ = 0 := norm_eq_zero.mp (by
    nlinarith [real_inner_self_eq_norm_sq w₁, real_inner_self_eq_norm_sq w₂,
               real_inner_self_eq_norm_sq w₃, norm_nonneg w₁, norm_nonneg w₂, norm_nonneg w₃])
  have h3z : w₃ = 0 := norm_eq_zero.mp (by
    nlinarith [real_inner_self_eq_norm_sq w₁, real_inner_self_eq_norm_sq w₂,
               real_inner_self_eq_norm_sq w₃, norm_nonneg w₁, norm_nonneg w₂, norm_nonneg w₃])
  have ha₁ := (Fintype.linearIndependent_iff.mp h₁) (fun i => a (Sum.inl i)) h1z
  have ha₂ := (Fintype.linearIndependent_iff.mp h₂) (fun i => a (Sum.inr (Sum.inl i))) h2z
  have ha₃ := (Fintype.linearIndependent_iff.mp h₃) (fun i => a (Sum.inr (Sum.inr i))) h3z
  intro x
  rcases x with i | (i | i)
  · exact ha₁ i
  · exact ha₂ i
  · exact ha₃ i
set_option maxHeartbeats 5000000 in
lemma exists_gram_solution_tendsto_fintype
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] {u : ℕ → ι → V} {u₀ : ι → V}
    {y : ℕ → V} {y₀ : V} {α₀ : ι → ℝ}
    (hli : LinearIndependent ℝ u₀)
    (hu : ∀ q : ι, Tendsto (fun j => u j q) atTop (𝓝 (u₀ q)))
    (hy : Tendsto y atTop (𝓝 y₀))
    (hα₀ : ∀ p : ι, ⟪(∑ q : ι, α₀ q • u₀ q) - y₀, u₀ p⟫ = 0) :
    ∃ α : ℕ → ι → ℝ,
      Tendsto α atTop (𝓝 α₀) ∧
      ∀ᶠ j in atTop, ∀ p : ι, ⟪(∑ q : ι, α j q • u j q) - y j, u j p⟫ = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hli' : LinearIndependent ℝ (u₀ ∘ e.symm) :=
    hli.comp e.symm e.symm.injective
  have hu' : ∀ q : Fin (Fintype.card ι), Tendsto (fun j => u j (e.symm q)) atTop (𝓝 (u₀ (e.symm q))) :=
    fun q => hu (e.symm q)
  have hα₀' : ∀ p : Fin (Fintype.card ι),
      ⟪(∑ q : Fin (Fintype.card ι), α₀ (e.symm q) • u₀ (e.symm q)) - y₀, u₀ (e.symm p)⟫ = 0 := by
    intro p
    rw [Equiv.sum_comp e.symm (fun q => α₀ q • u₀ q)]
    exact hα₀ (e.symm p)
  obtain ⟨α', htend', hev'⟩ := exists_gram_solution_tendsto hli' hu' hy hα₀'
  refine ⟨fun j q => α' j (e q), ?_, ?_⟩
  · rw [tendsto_pi_nhds]
    intro q
    simpa [Equiv.symm_apply_apply] using (tendsto_pi_nhds.mp htend') (e q)
  · refine hev'.mono fun j hj p => ?_
    have hsum : ∑ q : ι, α' j (e q) • u j q = ∑ r : Fin (Fintype.card ι), α' j r • u j (e.symm r) :=
      (Equiv.sum_comp e.symm (fun q => α' j (e q) • u j q)).symm.trans (by simp)
    rw [hsum]
    simpa [Equiv.symm_apply_apply] using hj (e p)
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter
open scoped RealInnerProductSpace Topology
set_option maxHeartbeats 5000000 in
lemma linearIndependent_orth_family
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ι : κ → Type*} [∀ k, Fintype (ι k)]
    (u : ∀ k, ι k → V)
    (hli : ∀ k, LinearIndependent ℝ (u k))
    (horth : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ i₁ i₂, ⟪u k₁ i₁, u k₂ i₂⟫ = 0) :
    LinearIndependent ℝ (fun p : Sigma ι => u p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let w : κ → V := fun k => ∑ i : ι k, a ⟨k, i⟩ • u k i
  have hsum : ∑ k : κ, w k = 0 := by
    have : ∑ p : Sigma ι, a p • u p.1 p.2 = ∑ k : κ, w k := by
      simp [Fintype.sum_sigma, w]
    rw [← this]; exact ha
  have hww : ∀ k₁ k₂ : κ, k₁ ≠ k₂ → ⟪w k₁, w k₂⟫ = 0 := by
    intro k₁ k₂ hne
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i₁ _ => ?_
    rw [real_inner_smul_left, inner_sum]
    have : ∑ i₂ : ι k₂, ⟪u k₁ i₁, a ⟨k₂, i₂⟩ • u k₂ i₂⟫ = 0 :=
      Finset.sum_eq_zero fun i₂ _ => by
        rw [real_inner_smul_right, horth k₁ k₂ hne i₁ i₂, mul_zero]
    rw [this, mul_zero]
  have hnorm_sum : ∑ k : κ, ⟪w k, w k⟫ = 0 := by
    have h0 : ⟪∑ k₁ : κ, w k₁, ∑ k₂ : κ, w k₂⟫ = 0 := by rw [hsum, inner_zero_left]
    rw [sum_inner] at h0
    have heq : ∑ k₁ : κ, ⟪w k₁, ∑ k₂ : κ, w k₂⟫ = ∑ k₁ : κ, ⟪w k₁, w k₁⟫ := by
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₁)]
      have hrest : ∑ k₂ ∈ Finset.univ.erase k₁, ⟪w k₁, w k₂⟫ = 0 :=
        Finset.sum_eq_zero fun k₂ hk₂ => hww k₁ k₂ (Finset.ne_of_mem_erase hk₂).symm
      rw [hrest, add_zero]
    rw [← heq]; exact h0
  have hw_zero : ∀ k : κ, w k = 0 := by
    intro k
    have hnonneg : ∀ r ∈ (Finset.univ : Finset κ), 0 ≤ ⟪w r, w r⟫ := fun r _ =>
      real_inner_self_nonneg
    have h0 : ⟪w k, w k⟫ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hnorm_sum k (Finset.mem_univ k)
    exact inner_self_eq_zero.mp h0
  intro ⟨k, i⟩
  exact (Fintype.linearIndependent_iff.mp (hli k)) (fun r => a ⟨k, r⟩) (hw_zero k) i
set_option maxHeartbeats 5000000 in
lemma linearIndependent_sub_of_affineIndependent
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → V} (hf : AffineIndependent ℝ f) (p₀ : ι) :
    LinearIndependent ℝ (fun i : {i : ι // i ≠ p₀} => f i.val - f p₀) :=
  (affineIndependent_iff_linearIndependent_vsub ℝ f p₀).mp hf
set_option maxHeartbeats 5000000 in
lemma centre_lemma_nonterminal_face
    {d n ℓ : ℕ} (C : CellComb n ℓ) (hR : C.R.Nonempty)
    (F : Finset (Fin (n + 1))) (hF : C.IsAcceptable F)
    (lam : Fin (ℓ + 1) → ℝ)
    (hlam_pos : ∀ i ∈ C.R, 0 < lam i)
    (hlam_sum : ∑ i ∈ C.R, lam i = 1)
    (t : ℕ → ℝ) (ht_pos : ∀ j, 0 < t j) (ht_lim : Tendsto t atTop (𝓝 0))
    (v : ℕ → Fin (n + 1) → E d)
    (b : Fin (ℓ + 1) → E d)
    (c : Fin (n + 1) → E d)
    (u : Fin C.L.length → E d)
    (x_seq : ℕ → E d)
    (a_R o_bar : E d)
    (ha_R_def : a_R = ∑ i ∈ C.R, lam i • b i)
    (c_bar : Fin (ℓ + 1) → E d)
    (hc_bar_def : ∀ i ∈ C.R, c_bar i = ∑ x ∈ C.Γ i, ((C.Γ i).card : ℝ)⁻¹ • c x)
    (ho_bar_def : o_bar = ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • (a_R + ∑ idx : Fin C.L.length, u idx))
    (hv_cluster_lim : ∀ i ∈ C.R, ∀ x ∈ C.Γ i, Tendsto (fun j => v j x) atTop (𝓝 (b i)))
    (hv_diff_lim : ∀ i ∈ C.R, ∀ x ∈ C.Γ i, ∀ y ∈ C.Γ i,
      Tendsto (fun j => (t j)⁻¹ • (v j x - v j y)) atTop (𝓝 (c x - c y)))
    (hv_chain_lim : ∀ idx : Fin C.L.length, ∀ z ∈ C.L.get idx,
      Tendsto (fun j => v j z) atTop (𝓝 (u idx)))
    (hcentre_lim : ∀ (p_choice : ∀ i : {i : Fin (ℓ + 1) // i ∈ C.R}, Fin (n + 1)),
      (∀ i, p_choice i ∈ C.Γ i.val) →
      Tendsto (fun j => (t j)⁻¹ • (x_seq j - ∑ i : {i : Fin (ℓ + 1) // i ∈ C.R}, lam i.val • v j (p_choice i)))
        atTop (𝓝 ((∑ i : {i : Fin (ℓ + 1) // i ∈ C.R}, lam i.val • (c_bar i.val - c (p_choice i))) + (o_bar - a_R))))
    (hc_aff : ∀ i ∈ C.R, AffineIndependent ℝ (fun x : {x : Fin (n + 1) // x ∈ C.Γ i} => c x.val))
    (hb_aff : AffineIndependent ℝ (fun i : {i : Fin (ℓ + 1) // i ∈ C.R} => b i.val))
    (hu_aff : AffineIndependent ℝ (Option.elim' a_R u))
    (hcc_orth : ∀ i₁ ∈ C.R, ∀ i₂ ∈ C.R, i₁ ≠ i₂ →
      ∀ x₁ ∈ C.Γ i₁, ∀ y₁ ∈ C.Γ i₁, ∀ x₂ ∈ C.Γ i₂, ∀ y₂ ∈ C.Γ i₂,
        ⟪c x₁ - c y₁, c x₂ - c y₂⟫ = 0)
    (hcb_orth : ∀ i ∈ C.R, ∀ x ∈ C.Γ i, ∀ y ∈ C.Γ i,
      ∀ i₁ ∈ C.R, ∀ i₂ ∈ C.R, ⟪c x - c y, b i₁ - b i₂⟫ = 0)
    (hco_orth : ∀ i ∈ C.R, ∀ x ∈ C.Γ i, ∀ y ∈ C.Γ i,
      ∀ idx : Fin C.L.length, ⟪c x - c y, u idx - a_R⟫ = 0)
    (hbo_orth : ∀ i₁ ∈ C.R, ∀ i₂ ∈ C.R,
      ∀ idx : Fin C.L.length, ⟪b i₁ - b i₂, u idx - a_R⟫ = 0)
    (hc_foot : ∀ i ∈ C.R,
      ∃ α : Fin (n + 1) → ℝ,
        (∀ x ∈ C.Γ i ∩ F, 0 < α x) ∧
        (∀ x ∉ C.Γ i ∩ F, α x = 0) ∧
        (∑ x : Fin (n + 1), α x = 1) ∧
        ∀ x ∈ C.Γ i ∩ F, ∀ y ∈ C.Γ i ∩ F,
          ⟪(∑ z ∈ C.Γ i ∩ F, α z • c z) - c_bar i, c x - c y⟫ = 0)
    (ho_foot :
      let L_F := {idx : Fin C.L.length // (CellComb.firstIn (C.L.get idx) F).isSome}
      ∃ ξ : L_F → ℝ,
        (∀ idx : L_F, 0 < ξ idx) ∧
        ∀ idx₀ : L_F,
          ⟪(∑ idx : L_F, ξ idx • (u idx.val - a_R)) - (o_bar - a_R), u idx₀.val - a_R⟫ = 0)
    (hstep_orth_min : ∀ j, ∀ s ∈ C.allChainSteps,
      ∀ a₁ ∈ C.minSet Finset.univ, ∀ b₁ ∈ C.minSet Finset.univ,
        ⟪v j s.2 - v j s.1, v j a₁ - v j b₁⟫ = 0)
    (hstep_orth_step : ∀ j, ∀ s₁ ∈ C.allChainSteps, ∀ s₂ ∈ C.allChainSteps,
      s₁ ≠ s₂ → ⟪v j s₁.2 - v j s₁.1, v j s₂.2 - v j s₂.1⟫ = 0)
    (hx_in_min : ∀ j, ∃ μ : Fin (n + 1) → ℝ,
      (∀ a₁ ∉ C.minSet Finset.univ, μ a₁ = 0) ∧
      ∑ a₁ : Fin (n + 1), μ a₁ = 1 ∧
      x_seq j = ∑ a₁ : Fin (n + 1), μ a₁ • v j a₁) :
    ∀ᶠ j in atTop,
      ∃ (β : Fin (n + 1) → ℝ),
        (∀ x ∈ C.minSet F, 0 < β x) ∧
        (∀ x ∉ C.minSet F, β x = 0) ∧
        (∑ x : Fin (n + 1), β x = 1) ∧
        (∀ x ∈ F, ∀ y ∈ F, ⟪x_seq j - ∑ z : Fin (n + 1), β z • v j z, v j x - v j y⟫ = 0) := by
  classical
  let RSub := {i : Fin (ℓ + 1) // i ∈ C.R}
  let i₀ : RSub := ⟨hR.choose, hR.choose_spec⟩
  have hTi_ne : ∀ i : RSub, (C.Γ i.val ∩ F).Nonempty := fun i => by
    rw [Finset.inter_comm]; exact hF.2 i.val i.property
  let p_i : RSub → Fin (n + 1) := fun i => (hTi_ne i).choose
  have hp_mem_Ti : ∀ i : RSub, p_i i ∈ C.Γ i.val ∩ F := fun i => (hTi_ne i).choose_spec
  have hp_mem_Γ : ∀ i : RSub, p_i i ∈ C.Γ i.val := fun i => (Finset.mem_inter.mp (hp_mem_Ti i)).1
  have hp_mem_F : ∀ i : RSub, p_i i ∈ F := fun i => (Finset.mem_inter.mp (hp_mem_Ti i)).2
  let p_pt : ℕ → E d := fun j => ∑ i : RSub, lam i.val • v j (p_i i)
  have hlam_sum_sub : ∑ i : RSub, lam i.val = 1 := by
    change ∑ i ∈ C.R.attach, lam i.val = 1
    rw [Finset.sum_attach C.R lam]; exact hlam_sum
  let L_F := {idx : Fin C.L.length // (CellComb.firstIn (C.L.get idx) F).isSome}
  let z_γ : L_F → Fin (n + 1) := fun idx => (CellComb.firstIn (C.L.get idx.val) F).get idx.property
  have hz_mem_chain_F : ∀ idx : L_F, z_γ idx ∈ C.L.get idx.val ∧ z_γ idx ∈ F := fun idx =>
    CellComb.firstIn_some_mem (Option.some_get idx.property).symm
  have hz_mem_chain : ∀ idx : L_F, z_γ idx ∈ C.L.get idx.val := fun idx => (hz_mem_chain_F idx).1
  have hz_mem_F : ∀ idx : L_F, z_γ idx ∈ F := fun idx => (hz_mem_chain_F idx).2
  have hp_inj : Function.Injective p_i := by
    intro i₁ i₂ h
    by_contra hne
    have hdisj := C.Γ_disjoint i₁.val i₂.val (fun heq => hne (Subtype.ext heq))
    exact Finset.disjoint_left.mp hdisj (hp_mem_Γ i₁) (h ▸ hp_mem_Γ i₂)
  have hz_inj : Function.Injective z_γ := by
    intro idx₁ idx₂ h
    by_contra hne
    have hpw := List.pairwise_iff_get.mp C.L_disjoint_chains
    rcases lt_or_gt_of_ne (fun heq => hne (Subtype.ext heq)) with hlt | hgt
    · exact hpw idx₁.val idx₂.val hlt (hz_mem_chain idx₁) (h ▸ hz_mem_chain idx₂)
    · exact hpw idx₂.val idx₁.val hgt (hz_mem_chain idx₂) (h.symm ▸ hz_mem_chain idx₁)
  have hz_not_mem_Γ : ∀ (idx : L_F) (i : RSub), z_γ idx ∉ C.Γ i.val := fun idx i =>
    C.L_disjoint_Γ (C.L.get idx.val) (List.get_mem _ _) i.val (z_γ idx) (hz_mem_chain idx)
  let ι₁_blk : RSub → Type := fun i => {x : Fin (n + 1) // x ∈ C.Γ i.val ∩ F ∧ x ≠ p_i i}
  let ι₁ := Sigma ι₁_blk
  let ι₂ := {i : RSub // i ≠ i₀}
  let ι₃ := L_F
  let w₁ : ℕ → ι₁ → E d := fun j ⟨i, x, _⟩ => (t j)⁻¹ • (v j x - v j (p_i i))
  let w₁₀ : ι₁ → E d := fun ⟨i, x, _⟩ => c x - c (p_i i)
  let w₂ : ℕ → ι₂ → E d := fun j i => v j (p_i i.val) - v j (p_i i₀)
  let w₂₀ : ι₂ → E d := fun i => b i.val.val - b i₀.val
  let w₃ : ℕ → ι₃ → E d := fun j idx => v j (z_γ idx) - p_pt j
  let w₃₀ : ι₃ → E d := fun idx => u idx.val - a_R
  let w : ℕ → ι₁ ⊕ ι₂ ⊕ ι₃ → E d := fun j => Sum.elim (w₁ j) (Sum.elim (w₂ j) (w₃ j))
  let w₀ : ι₁ ⊕ ι₂ ⊕ ι₃ → E d := Sum.elim w₁₀ (Sum.elim w₂₀ w₃₀)
  have hc_bar_sub : ∀ i : RSub,
      c_bar i.val - c (p_i i) =
        ∑ x ∈ C.Γ i.val, ((C.Γ i.val).card : ℝ)⁻¹ • (c x - c (p_i i)) := by
    intro i
    have hcard_pos : 0 < (C.Γ i.val).card := Finset.card_pos.mpr ⟨p_i i, hp_mem_Γ i⟩
    have hsum_inv : ∑ _x ∈ C.Γ i.val, ((C.Γ i.val).card : ℝ)⁻¹ = 1 := by
      simp [Finset.sum_const, nsmul_eq_mul, hcard_pos.ne']
    rw [hc_bar_def i.val i.property]
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_inv, one_smul]
  have ho_bar_sub :
      o_bar - a_R = ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx : Fin C.L.length, (u idx - a_R) := by
    rw [ho_bar_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hpos : ((C.L.length + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [smul_add, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ]
    have hcoef : ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • a_R +
        (((C.L.length + 1 : ℕ) : ℝ)⁻¹ * (C.L.length : ℝ)) • a_R = a_R := by
      rw [← add_smul]
      have : ((C.L.length + 1 : ℕ) : ℝ)⁻¹ + ((C.L.length + 1 : ℕ) : ℝ)⁻¹ * (C.L.length : ℝ) = 1 := by
        push_cast; field_simp; ring
      rw [this, one_smul]
    calc ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • a_R + ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx, u idx - a_R
        = ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • a_R + ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx, u idx -
            (((C.L.length + 1 : ℕ) : ℝ)⁻¹ • a_R + (((C.L.length + 1 : ℕ) : ℝ)⁻¹ * (C.L.length : ℝ)) • a_R) := by
              rw [hcoef]
      _ = ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx, u idx - ((C.L.length + 1 : ℕ) : ℝ)⁻¹ • ((C.L.length : ℝ) • a_R) := by
            rw [smul_smul]; abel
  have hli₁ : LinearIndependent ℝ w₁₀ := by
    refine linearIndependent_orth_family (fun i (x : ι₁_blk i) => c x.val - c (p_i i)) ?_ ?_
    · intro i
      have hsub := linearIndependent_sub_of_affineIndependent (hc_aff i.val i.property)
        ⟨p_i i, hp_mem_Γ i⟩
      exact hsub.comp
        (fun x : ι₁_blk i => ⟨⟨x.val, (Finset.mem_inter.mp x.property.1).1⟩,
          fun h => x.property.2 (congrArg Subtype.val h)⟩)
        (fun x y hxy => Subtype.ext (congrArg (fun z => z.val.val) hxy))
    · intro i₁ i₂ hne x₁ x₂
      exact hcc_orth i₁.val i₁.property i₂.val i₂.property (fun h => hne (Subtype.ext h))
        x₁.val (Finset.mem_inter.mp x₁.property.1).1 (p_i i₁) (hp_mem_Γ i₁)
        x₂.val (Finset.mem_inter.mp x₂.property.1).1 (p_i i₂) (hp_mem_Γ i₂)
  have hli₂ : LinearIndependent ℝ w₂₀ :=
    linearIndependent_sub_of_affineIndependent hb_aff i₀
  have hli₃ : LinearIndependent ℝ w₃₀ := by
    have hsub := linearIndependent_sub_of_affineIndependent hu_aff none
    exact hsub.comp (fun idx : ι₃ => ⟨some idx.val, Option.some_ne_none _⟩)
      (fun a b hab => Subtype.ext (Option.some.inj (congrArg Subtype.val hab)))
  have hli_w₀ : LinearIndependent ℝ w₀ :=
    linearIndependent_three_orth w₁₀ w₂₀ w₃₀ hli₁ hli₂ hli₃
      (fun ⟨i, x, hx⟩ i₂ =>
        hcb_orth i.val i.property x (Finset.mem_inter.mp hx.1).1 (p_i i) (hp_mem_Γ i)
          i₂.val.val i₂.val.property i₀.val i₀.property)
      (fun ⟨i, x, hx⟩ idx =>
        hco_orth i.val i.property x (Finset.mem_inter.mp hx.1).1 (p_i i) (hp_mem_Γ i) idx.val)
      (fun i₂ idx =>
        hbo_orth i₂.val.val i₂.val.property i₀.val i₀.property idx.val)
  have hp_lim : Tendsto p_pt atTop (𝓝 a_R) := by
    rw [ha_R_def]
    have hsum_eq : ∑ i ∈ C.R, lam i • b i = ∑ i : RSub, lam i.val • b i.val := by
      change ∑ i ∈ C.R, lam i • b i = ∑ i ∈ C.R.attach, lam i.val • b i.val
      exact (Finset.sum_attach C.R (fun i => lam i • b i)).symm
    rw [hsum_eq]
    exact tendsto_finsetSum _ fun i _ =>
      (hv_cluster_lim i.val i.property (p_i i) (hp_mem_Γ i)).const_smul (lam i.val)
  have hw_lim : ∀ q : ι₁ ⊕ ι₂ ⊕ ι₃, Tendsto (fun j => w j q) atTop (𝓝 (w₀ q)) := by
    rintro (⟨i, x, hx⟩ | (i₂ | idx))
    · exact hv_diff_lim i.val i.property x (Finset.mem_inter.mp hx.1).1 (p_i i) (hp_mem_Γ i)
    · exact (hv_cluster_lim i₂.val.val i₂.val.property (p_i i₂.val) (hp_mem_Γ i₂.val)).sub
        (hv_cluster_lim i₀.val i₀.property (p_i i₀) (hp_mem_Γ i₀))
    · exact (hv_chain_lim idx.val (z_γ idx) (hz_mem_chain idx)).sub hp_lim
  let y_seq : ℕ → E d := fun j => (t j)⁻¹ • (x_seq j - p_pt j)
  let y₀ : E d :=
    (∑ i : RSub, lam i.val • (c_bar i.val - c (p_i i))) + (o_bar - a_R)
  have hy_lim : Tendsto y_seq atTop (𝓝 y₀) := hcentre_lim p_i hp_mem_Γ
  choose α_c hα_c_pos hα_c_zero hα_c_sum hα_c_orth using fun i : RSub => hc_foot i.val i.property
  obtain ⟨ξ, hξ_pos, hξ_orth⟩ := ho_foot
  let α₀ : ι₁ ⊕ ι₂ ⊕ ι₃ → ℝ :=
    Sum.elim
      (fun ⟨i, x, _⟩ => lam i.val * α_c i x)
      (Sum.elim (fun _ => 0) ξ)
  have hci_res_sub : ∀ i : RSub,
      (∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c_bar i.val =
        (∑ x ∈ C.Γ i.val ∩ F, α_c i x • (c x - c (p_i i))) -
        (∑ x ∈ C.Γ i.val, ((C.Γ i.val).card : ℝ)⁻¹ • (c x - c (p_i i))) := by
    intro i
    have hs1 : ∑ x ∈ C.Γ i.val ∩ F, α_c i x = 1 := by
      rw [← hα_c_sum i]
      exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hα_c_zero i x hx
    have h1 : ∑ x ∈ C.Γ i.val ∩ F, α_c i x • (c x - c (p_i i)) =
        (∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c (p_i i) := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hs1, one_smul]
    rw [h1, ← hc_bar_sub i]; abel
  have hα₀_normal : ∀ q : ι₁ ⊕ ι₂ ⊕ ι₃,
      ⟪(∑ r : ι₁ ⊕ ι₂ ⊕ ι₃, α₀ r • w₀ r) - y₀, w₀ q⟫ = 0 := by
    have hres_eq : (∑ r : ι₁ ⊕ ι₂ ⊕ ι₃, α₀ r • w₀ r) - y₀ =
        (∑ i : RSub, lam i.val • ((∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c_bar i.val)) +
        ((∑ idx : ι₃, ξ idx • (u idx.val - a_R)) - (o_bar - a_R)) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [α₀, w₀, Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, zero_add]
      have h1 : ∑ p : ι₁, (lam p.1.val * α_c p.1 p.2.val) • w₁₀ p =
          ∑ i : RSub, lam i.val • ((∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c (p_i i)) := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hblk : ∑ x : ι₁_blk i, α_c i x.val • (c x.val - c (p_i i)) =
            (∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c (p_i i) := by
          have hs1 : ∑ x ∈ C.Γ i.val ∩ F, α_c i x = 1 := by
            rw [← hα_c_sum i]
            exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hα_c_zero i x hx
          have hs2 : ∑ x ∈ C.Γ i.val ∩ F, α_c i x • (c x - c (p_i i)) =
              ∑ x : ι₁_blk i, α_c i x.val • (c x.val - c (p_i i)) := by
            rw [← Finset.sum_erase_add (C.Γ i.val ∩ F) _ (hp_mem_Ti i), sub_self, smul_zero, add_zero]
            refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => congrArg Subtype.val h)
              (fun ⟨x, hxm, hxne⟩ _ => ⟨x, Finset.mem_erase.mpr ⟨hxne, hxm⟩, rfl⟩)
              (fun _ _ => rfl)
          rw [← hs2]
          simp_rw [smul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hs1, one_smul]
        rw [← hblk, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => by rw [mul_smul]
      rw [h1]
      dsimp only [y₀]
      have hsub : (∑ i : RSub, lam i.val • ((∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c (p_i i))) -
          (∑ i : RSub, lam i.val • (c_bar i.val - c (p_i i))) =
          ∑ i : RSub, lam i.val • ((∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c_bar i.val) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← smul_sub]; congr 1; abel
      calc (∑ i : RSub, lam i.val • ((∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c (p_i i))) +
            ∑ idx : ι₃, ξ idx • w₃₀ idx -
            ((∑ i : RSub, lam i.val • (c_bar i.val - c (p_i i))) + (o_bar - a_R))
          = ((∑ i : RSub, lam i.val • ((∑ x ∈ C.Γ i.val ∩ F, α_c i x • c x) - c (p_i i))) -
              (∑ i : RSub, lam i.val • (c_bar i.val - c (p_i i)))) +
            ((∑ idx : ι₃, ξ idx • (u idx.val - a_R)) - (o_bar - a_R)) := by abel
        _ = _ := by rw [hsub]
    rw [hres_eq]
    have hc_res_orth_c : ∀ i₁ i₂ : RSub, i₁ ≠ i₂ → ∀ x ∈ C.Γ i₁.val, ∀ y ∈ C.Γ i₁.val,
        ⟪(∑ z ∈ C.Γ i₂.val ∩ F, α_c i₂ z • c z) - c_bar i₂.val, c x - c y⟫ = 0 := by
      intro i₁ i₂ hne x hx y hy
      rw [hci_res_sub i₂, inner_sub_left]
      have h1 : ⟪∑ z ∈ C.Γ i₂.val ∩ F, α_c i₂ z • (c z - c (p_i i₂)), c x - c y⟫ = 0 := by
        rw [sum_inner]; refine Finset.sum_eq_zero fun z hz => ?_
        rw [real_inner_smul_left,
          hcc_orth i₂.val i₂.property i₁.val i₁.property (fun h => hne (Subtype.ext h.symm))
            z (Finset.mem_inter.mp hz).1 (p_i i₂) (hp_mem_Γ i₂) x hx y hy, mul_zero]
      have h2 : ⟪∑ z ∈ C.Γ i₂.val, ((C.Γ i₂.val).card : ℝ)⁻¹ • (c z - c (p_i i₂)), c x - c y⟫ = 0 := by
        rw [sum_inner]; refine Finset.sum_eq_zero fun z hz => ?_
        rw [real_inner_smul_left,
          hcc_orth i₂.val i₂.property i₁.val i₁.property (fun h => hne (Subtype.ext h.symm))
            z hz (p_i i₂) (hp_mem_Γ i₂) x hx y hy, mul_zero]
      rw [h1, h2, sub_self]
    have ho_res_orth_c : ∀ i : RSub, ∀ x ∈ C.Γ i.val, ∀ y ∈ C.Γ i.val,
        ⟪(∑ idx' : ι₃, ξ idx' • (u idx'.val - a_R)) - (o_bar - a_R), c x - c y⟫ = 0 := by
      intro i x hx y hy
      rw [ho_bar_sub, inner_sub_left]
      have h1 : ⟪∑ idx' : ι₃, ξ idx' • (u idx'.val - a_R), c x - c y⟫ = 0 := by
        rw [sum_inner]; refine Finset.sum_eq_zero fun idx' _ => ?_
        rw [real_inner_smul_left, real_inner_comm, hco_orth i.val i.property x hx y hy idx'.val, mul_zero]
      have h2 : ⟪((C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx' : Fin C.L.length, (u idx' - a_R), c x - c y⟫ = 0 := by
        rw [real_inner_smul_left, sum_inner]
        have : ∑ idx' : Fin C.L.length, ⟪u idx' - a_R, c x - c y⟫ = 0 :=
          Finset.sum_eq_zero fun idx' _ => by
            rw [real_inner_comm, hco_orth i.val i.property x hx y hy idx']
        rw [this, mul_zero]
      rw [h1, h2, sub_self]
    rintro (⟨i, x, hx⟩ | (i₂ | idx))
    · change ⟪∑ i' : RSub, lam i'.val • ((∑ z ∈ C.Γ i'.val ∩ F, α_c i' z • c z) - c_bar i'.val) +
          ((∑ idx' : ι₃, ξ idx' • (u idx'.val - a_R)) - (o_bar - a_R)), c x - c (p_i i)⟫ = 0
      rw [inner_add_left, ho_res_orth_c i x (Finset.mem_inter.mp hx.1).1 (p_i i) (hp_mem_Γ i), add_zero, sum_inner]
      refine Finset.sum_eq_zero fun i' _ => ?_
      rw [real_inner_smul_left]
      by_cases hi : i' = i
      · subst hi; rw [hα_c_orth i' x hx.1 (p_i i') (hp_mem_Ti i'), mul_zero]
      · rw [hc_res_orth_c i i' (Ne.symm hi) x (Finset.mem_inter.mp hx.1).1 (p_i i) (hp_mem_Γ i), mul_zero]
    · change ⟪∑ i' : RSub, lam i'.val • ((∑ z ∈ C.Γ i'.val ∩ F, α_c i' z • c z) - c_bar i'.val) +
          ((∑ idx' : ι₃, ξ idx' • (u idx'.val - a_R)) - (o_bar - a_R)), w₂₀ i₂⟫ = 0
      rw [inner_add_left]
      have h1 : ⟪∑ i' : RSub, lam i'.val • ((∑ z ∈ C.Γ i'.val ∩ F, α_c i' z • c z) - c_bar i'.val), w₂₀ i₂⟫ = 0 := by
        rw [sum_inner]; refine Finset.sum_eq_zero fun i' _ => ?_
        rw [real_inner_smul_left, hci_res_sub i', inner_sub_left]
        have ha1 : ⟪∑ z ∈ C.Γ i'.val ∩ F, α_c i' z • (c z - c (p_i i')), w₂₀ i₂⟫ = 0 := by
          rw [sum_inner]; refine Finset.sum_eq_zero fun z hz => ?_
          rw [real_inner_smul_left,
            hcb_orth i'.val i'.property z (Finset.mem_inter.mp hz).1 (p_i i') (hp_mem_Γ i')
              i₂.val.val i₂.val.property i₀.val i₀.property, mul_zero]
        have ha2 : ⟪∑ z ∈ C.Γ i'.val, ((C.Γ i'.val).card : ℝ)⁻¹ • (c z - c (p_i i')), w₂₀ i₂⟫ = 0 := by
          rw [sum_inner]; refine Finset.sum_eq_zero fun z hz => ?_
          rw [real_inner_smul_left,
            hcb_orth i'.val i'.property z hz (p_i i') (hp_mem_Γ i')
              i₂.val.val i₂.val.property i₀.val i₀.property, mul_zero]
        rw [ha1, ha2, sub_self, mul_zero]
      have h2 : ⟪(∑ idx' : ι₃, ξ idx' • (u idx'.val - a_R)) - (o_bar - a_R), w₂₀ i₂⟫ = 0 := by
        rw [ho_bar_sub, inner_sub_left]
        have hb1 : ⟪∑ idx' : ι₃, ξ idx' • (u idx'.val - a_R), w₂₀ i₂⟫ = 0 := by
          rw [sum_inner]; refine Finset.sum_eq_zero fun idx' _ => ?_
          rw [real_inner_smul_left, real_inner_comm,
            hbo_orth i₂.val.val i₂.val.property i₀.val i₀.property idx'.val, mul_zero]
        have hb2 : ⟪((C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx' : Fin C.L.length, (u idx' - a_R), w₂₀ i₂⟫ = 0 := by
          rw [real_inner_smul_left, sum_inner]
          have : ∑ idx' : Fin C.L.length, ⟪u idx' - a_R, w₂₀ i₂⟫ = 0 :=
            Finset.sum_eq_zero fun idx' _ => by
              rw [real_inner_comm, hbo_orth i₂.val.val i₂.val.property i₀.val i₀.property idx']
          rw [this, mul_zero]
        rw [hb1, hb2, sub_self]
      rw [h1, h2, add_zero]
    · change ⟪∑ i' : RSub, lam i'.val • ((∑ z ∈ C.Γ i'.val ∩ F, α_c i' z • c z) - c_bar i'.val) +
          ((∑ idx' : ι₃, ξ idx' • (u idx'.val - a_R)) - (o_bar - a_R)), u idx.val - a_R⟫ = 0
      rw [inner_add_left, hξ_orth idx, add_zero, sum_inner]
      refine Finset.sum_eq_zero fun i' _ => ?_
      rw [real_inner_smul_left, hci_res_sub i', inner_sub_left]
      have hc1 : ⟪∑ z ∈ C.Γ i'.val ∩ F, α_c i' z • (c z - c (p_i i')), u idx.val - a_R⟫ = 0 := by
        rw [sum_inner]; refine Finset.sum_eq_zero fun z hz => ?_
        rw [real_inner_smul_left,
          hco_orth i'.val i'.property z (Finset.mem_inter.mp hz).1 (p_i i') (hp_mem_Γ i') idx.val, mul_zero]
      have hc2 : ⟪∑ z ∈ C.Γ i'.val, ((C.Γ i'.val).card : ℝ)⁻¹ • (c z - c (p_i i')), u idx.val - a_R⟫ = 0 := by
        rw [sum_inner]; refine Finset.sum_eq_zero fun z hz => ?_
        rw [real_inner_smul_left,
          hco_orth i'.val i'.property z hz (p_i i') (hp_mem_Γ i') idx.val, mul_zero]
      rw [hc1, hc2, sub_self, mul_zero]
  obtain ⟨α, hα_lim, hev_gram⟩ := exists_gram_solution_tendsto_fintype hli_w₀ hw_lim hy_lim hα₀_normal
  have hα_lim_coord : ∀ q : ι₁ ⊕ ι₂ ⊕ ι₃, Tendsto (fun j => α j q) atTop (𝓝 (α₀ q)) :=
    fun q => (tendsto_pi_nhds.mp hα_lim) q
  have hev_w1_pos : ∀ᶠ j in atTop, ∀ p : ι₁, 0 < α j (Sum.inl p) := by
    rw [Filter.eventually_all]; intro ⟨i, x, hx⟩
    have hpos : 0 < lam i.val * α_c i x := mul_pos (hlam_pos i.val i.property) (hα_c_pos i x hx.1)
    exact (hα_lim_coord (Sum.inl ⟨i, x, hx⟩)).eventually (Ioi_mem_nhds hpos)
  have hev_w3_pos : ∀ᶠ j in atTop, ∀ idx : ι₃, 0 < α j (Sum.inr (Sum.inr idx)) := by
    rw [Filter.eventually_all]; intro idx
    exact (hα_lim_coord (Sum.inr (Sum.inr idx))).eventually (Ioi_mem_nhds (hξ_pos idx))
  let β_pi : ℕ → RSub → ℝ := fun j i =>
    lam i.val -
      (∑ x : ι₁_blk i, α j (Sum.inl ⟨i, x⟩)) +
      (if h : i ≠ i₀ then t j * α j (Sum.inr (Sum.inl ⟨i, h⟩))
       else -(t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)))) -
      t j * lam i.val * ∑ idx : ι₃, α j (Sum.inr (Sum.inr idx))
  have hβ_pi_lim : ∀ i : RSub, Tendsto (fun j => β_pi j i) atTop (𝓝 (lam i.val * α_c i (p_i i))) := by
    intro i
    have hsum1_lim : Tendsto (fun j => ∑ x : ι₁_blk i, α j (Sum.inl ⟨i, x⟩))
        atTop (𝓝 (∑ x : ι₁_blk i, lam i.val * α_c i x.val)) :=
      tendsto_finsetSum _ fun x _ => hα_lim_coord (Sum.inl ⟨i, x⟩)
    have hmid_lim : Tendsto (fun j =>
        if h : i ≠ i₀ then t j * α j (Sum.inr (Sum.inl ⟨i, h⟩))
        else -(t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)))) atTop (𝓝 0) := by
      split_ifs with h
      · simpa using ht_lim.mul (hα_lim_coord (Sum.inr (Sum.inl ⟨i, h⟩)))
      · have hs : Tendsto (fun j => ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)))
            atTop (𝓝 (∑ _i₂ : ι₂, (0 : ℝ))) :=
          tendsto_finsetSum _ fun i₂ _ => hα_lim_coord (Sum.inr (Sum.inl i₂))
        simpa using (ht_lim.mul hs).neg
    have hsum3_lim : Tendsto (fun j => t j * lam i.val * ∑ idx : ι₃, α j (Sum.inr (Sum.inr idx)))
        atTop (𝓝 0) := by
      have hs : Tendsto (fun j => ∑ idx : ι₃, α j (Sum.inr (Sum.inr idx)))
          atTop (𝓝 (∑ idx : ι₃, ξ idx)) :=
        tendsto_finsetSum _ fun idx _ => hα_lim_coord (Sum.inr (Sum.inr idx))
      simpa using (ht_lim.mul_const (lam i.val)).mul hs
    have hval : lam i.val - ∑ x : ι₁_blk i, lam i.val * α_c i x.val + 0 - 0 =
        lam i.val * α_c i (p_i i) := by
      rw [← Finset.mul_sum]
      have hs1 : ∑ x ∈ C.Γ i.val ∩ F, α_c i x = 1 := by
        rw [← hα_c_sum i]
        exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hα_c_zero i x hx
      have hs2 : ∑ x : ι₁_blk i, α_c i x.val + α_c i (p_i i) = 1 := by
        rw [← hs1, ← Finset.sum_erase_add (C.Γ i.val ∩ F) _ (hp_mem_Ti i)]
        congr 1
        refine Finset.sum_bij (fun (x : ι₁_blk i) _ => x.val)
          (fun x _ => Finset.mem_erase.mpr ⟨x.property.2, x.property.1⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      have hsum_eq : ∑ x : ι₁_blk i, α_c i x.val = 1 - α_c i (p_i i) := by linarith
      rw [hsum_eq]; ring
    rw [← hval]
    exact ((tendsto_const_nhds.sub hsum1_lim).add hmid_lim).sub hsum3_lim
  have hev_pi_pos : ∀ᶠ j in atTop, ∀ i : RSub, 0 < β_pi j i := by
    rw [Filter.eventually_all]; intro i
    have hpos : 0 < lam i.val * α_c i (p_i i) :=
      mul_pos (hlam_pos i.val i.property) (hα_c_pos i (p_i i) (hp_mem_Ti i))
    exact (hβ_pi_lim i).eventually (Ioi_mem_nhds hpos)
  refine ((hev_gram.and hev_w1_pos).and (hev_w3_pos.and hev_pi_pos)).mono ?_
  intro j ⟨⟨hgram, hw1_pos⟩, ⟨hw3_pos, hpi_pos⟩⟩
  let β : Fin (n + 1) → ℝ := fun z =>
    if h1 : ∃ i : RSub, z = p_i i then
      β_pi j h1.choose
    else if h2 : ∃ p : ι₁, z = p.2.val then
      α j (Sum.inl h2.choose)
    else if h3 : ∃ idx : ι₃, z = z_γ idx then
      t j * α j (Sum.inr (Sum.inr h3.choose))
    else 0
  have hβ_pi_eq : ∀ i : RSub, β (p_i i) = β_pi j i := by
    intro i
    have h1 : ∃ i' : RSub, p_i i = p_i i' := ⟨i, rfl⟩
    simp only [β, dif_pos h1]
    have : h1.choose = i := hp_inj h1.choose_spec.symm
    rw [this]
  have hβ_w1_eq : ∀ p : ι₁, β p.2.val = α j (Sum.inl p) := by
    intro ⟨i, x, hx⟩
    have hnot1 : ¬ ∃ i' : RSub, x = p_i i' := by
      rintro ⟨i', rfl⟩
      by_cases hi : i' = i
      · subst hi; exact hx.2 rfl
      · exact Finset.disjoint_left.mp (C.Γ_disjoint i.val i'.val
          (fun heq => hi (Subtype.ext heq.symm))) (Finset.mem_inter.mp hx.1).1 (hp_mem_Γ i')
    have h2 : ∃ p' : ι₁, x = p'.2.val := ⟨⟨i, x, hx⟩, rfl⟩
    simp only [β, dif_neg hnot1, dif_pos h2]
    have heq_p : h2.choose = ⟨i, x, hx⟩ := by
      have hv : h2.choose.2.val = x := h2.choose_spec.symm
      cases hq : h2.choose with
      | mk i' y' =>
        rw [hq] at hv
        dsimp at hv
        have hi : i' = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (C.Γ_disjoint i'.val i.val
            (fun heq => hne (Subtype.ext heq))) (Finset.mem_inter.mp y'.property.1).1
            (hv ▸ (Finset.mem_inter.mp hx.1).1)
        subst hi
        exact congrArg (Sigma.mk i') (Subtype.ext hv)
    rw [heq_p]
  have hβ_z_eq : ∀ idx : ι₃, β (z_γ idx) = t j * α j (Sum.inr (Sum.inr idx)) := by
    intro idx
    have hnot1 : ¬ ∃ i' : RSub, z_γ idx = p_i i' := by
      rintro ⟨i', heq⟩
      exact hz_not_mem_Γ idx i' (heq ▸ hp_mem_Γ i')
    have hnot2 : ¬ ∃ p' : ι₁, z_γ idx = p'.2.val := by
      rintro ⟨⟨i', x', hx'⟩, heq⟩
      exact hz_not_mem_Γ idx i' (heq ▸ (Finset.mem_inter.mp hx'.1).1)
    have h3 : ∃ idx' : ι₃, z_γ idx = z_γ idx' := ⟨idx, rfl⟩
    simp only [β, dif_neg hnot1, dif_neg hnot2, dif_pos h3]
    have : h3.choose = idx := hz_inj h3.choose_spec.symm
    rw [this]
  have hmem_minSet_iff : ∀ z : Fin (n + 1),
      z ∈ C.minSet F ↔
        (∃ i : RSub, z = p_i i) ∨ (∃ p : ι₁, z = p.2.val) ∨ (∃ idx : ι₃, z = z_γ idx) := by
    intro z
    rw [CellComb.mem_minSet_iff]
    constructor
    · rintro (⟨hzF, i, hi, hzΓ⟩ | ⟨γ, hγL, hfirst⟩)
      · let i' : RSub := ⟨i, hi⟩
        by_cases hzp : z = p_i i'
        · exact Or.inl ⟨i', hzp⟩
        · exact Or.inr (Or.inl ⟨⟨i', z, Finset.mem_inter.mpr ⟨hzΓ, hzF⟩, hzp⟩, rfl⟩)
      · obtain ⟨idx, hidx⟩ := List.get_of_mem hγL
        subst hidx
        have his : (CellComb.firstIn (C.L.get idx) F).isSome := by rw [hfirst]; rfl
        exact Or.inr (Or.inr ⟨⟨idx, his⟩, (Option.get_of_eq_some his hfirst).symm⟩)
    · rintro (⟨i, rfl⟩ | ⟨⟨i, x, hx⟩, rfl⟩ | ⟨idx, rfl⟩)
      · exact Or.inl ⟨hp_mem_F i, i.val, i.property, hp_mem_Γ i⟩
      · exact Or.inl ⟨(Finset.mem_inter.mp hx.1).2, i.val, i.property, (Finset.mem_inter.mp hx.1).1⟩
      · exact Or.inr ⟨C.L.get idx.val, List.get_mem _ _, (Option.some_get idx.property).symm⟩
  have hβ_pos : ∀ z ∈ C.minSet F, 0 < β z := by
    intro z hz
    rcases (hmem_minSet_iff z).mp hz with ⟨i, rfl⟩ | ⟨p, rfl⟩ | ⟨idx, rfl⟩
    · rw [hβ_pi_eq i]; exact hpi_pos i
    · rw [hβ_w1_eq p]; exact hw1_pos p
    · rw [hβ_z_eq idx]; exact mul_pos (ht_pos j) (hw3_pos idx)
  have hβ_zero : ∀ z ∉ C.minSet F, β z = 0 := by
    intro z hz
    have hnot1 : ¬ ∃ i : RSub, z = p_i i := fun h => hz ((hmem_minSet_iff z).mpr (Or.inl h))
    have hnot2 : ¬ ∃ p : ι₁, z = p.2.val := fun h => hz ((hmem_minSet_iff z).mpr (Or.inr (Or.inl h)))
    have hnot3 : ¬ ∃ idx : ι₃, z = z_γ idx := fun h => hz ((hmem_minSet_iff z).mpr (Or.inr (Or.inr h)))
    simp only [β, dif_neg hnot1, dif_neg hnot2, dif_neg hnot3]
  let S₁ : Finset (Fin (n + 1)) := Finset.univ.image p_i
  let S₂ : Finset (Fin (n + 1)) := Finset.univ.image (fun p : ι₁ => p.2.val)
  let S₃ : Finset (Fin (n + 1)) := Finset.univ.image z_γ
  have hS_eq : C.minSet F = S₁ ∪ S₂ ∪ S₃ := by
    ext z; rw [hmem_minSet_iff]
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]
    tauto
  have hD12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and] at hz1 hz2
    obtain ⟨i₁, rfl⟩ := hz1; obtain ⟨⟨i₂, x₂, hx₂⟩, heq⟩ := hz2
    dsimp at heq
    by_cases hi : i₁ = i₂
    · subst hi; exact hx₂.2 heq
    · exact Finset.disjoint_left.mp (C.Γ_disjoint i₁.val i₂.val
        (fun h => hi (Subtype.ext h))) (hp_mem_Γ i₁) (heq ▸ (Finset.mem_inter.mp hx₂.1).1)
  have hD13 : Disjoint S₁ S₃ := by
    rw [Finset.disjoint_left]; intro z hz1 hz3
    simp only [S₁, S₃, Finset.mem_image, Finset.mem_univ, true_and] at hz1 hz3
    obtain ⟨i₁, rfl⟩ := hz1; obtain ⟨idx, heq⟩ := hz3
    exact hz_not_mem_Γ idx i₁ (heq ▸ hp_mem_Γ i₁)
  have hD23 : Disjoint S₂ S₃ := by
    rw [Finset.disjoint_left]; intro z hz2 hz3
    simp only [S₂, S₃, Finset.mem_image, Finset.mem_univ, true_and] at hz2 hz3
    obtain ⟨⟨i₂, x₂, hx₂⟩, rfl⟩ := hz2; obtain ⟨idx, heq⟩ := hz3
    exact hz_not_mem_Γ idx i₂ (heq ▸ (Finset.mem_inter.mp hx₂.1).1)
  have hw1_inj : Function.Injective (fun p : ι₁ => p.2.val) := by
    rintro ⟨i₁, x₁, hx₁⟩ ⟨i₂, x₂, hx₂⟩ heq
    dsimp at heq
    have hi : i₁ = i₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (C.Γ_disjoint i₁.val i₂.val
        (fun h => hne (Subtype.ext h))) (Finset.mem_inter.mp hx₁.1).1
        (heq ▸ (Finset.mem_inter.mp hx₂.1).1)
    subst hi; subst heq; rfl
  have hsum_finset : ∀ (f : Fin (n + 1) → E d),
      (∀ z ∉ C.minSet F, β z = 0) →
      ∑ z : Fin (n + 1), β z • f z =
        (∑ i : RSub, β_pi j i • f (p_i i)) +
        (∑ p : ι₁, α j (Sum.inl p) • f p.2.val) +
        (∑ idx : ι₃, (t j * α j (Sum.inr (Sum.inr idx))) • f (z_γ idx)) := by
    intro f hzero
    calc ∑ z : Fin (n + 1), β z • f z
        = ∑ z ∈ C.minSet F, β z • f z :=
            (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by rw [hzero z hz, zero_smul]).symm
      _ = ∑ z ∈ S₁, β z • f z + ∑ z ∈ S₂, β z • f z + ∑ z ∈ S₃, β z • f z := by
            rw [hS_eq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hD13, hD23⟩),
              Finset.sum_union hD12]
      _ = (∑ i : RSub, β_pi j i • f (p_i i)) +
          (∑ p : ι₁, α j (Sum.inl p) • f p.2.val) +
          (∑ idx : ι₃, (t j * α j (Sum.inr (Sum.inr idx))) • f (z_γ idx)) := by
            congr 1
            · congr 1
              · rw [Finset.sum_image (fun a _ b _ h => hp_inj h)]
                exact Finset.sum_congr rfl fun i _ => by rw [hβ_pi_eq i]
              · rw [Finset.sum_image (fun a _ b _ h => hw1_inj h)]
                exact Finset.sum_congr rfl fun p _ => by rw [hβ_w1_eq p]
            · rw [Finset.sum_image (fun a _ b _ h => hz_inj h)]
              exact Finset.sum_congr rfl fun idx _ => by rw [hβ_z_eq idx]
  have hβ_sum_one : ∑ z : Fin (n + 1), β z = 1 := by
    have hmid_sum : ∑ i : RSub,
        (if h : i ≠ i₀ then t j * α j (Sum.inr (Sum.inl ⟨i, h⟩))
         else -(t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)))) = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      rw [dif_neg (not_not.mpr rfl)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀,
          (if h : i ≠ i₀ then t j * α j (Sum.inr (Sum.inl ⟨i, h⟩))
           else -(t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)))) =
          t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => congrArg Subtype.val h)
          (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩)
          (fun i hi => by simp [dif_pos (Finset.ne_of_mem_erase hi)])
      rw [hrest]; ring
    calc ∑ z : Fin (n + 1), β z
        = ∑ z ∈ C.minSet F, β z :=
            (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => hβ_zero z hz).symm
      _ = (∑ i : RSub, β_pi j i) + (∑ p : ι₁, α j (Sum.inl p)) +
          (∑ idx : ι₃, t j * α j (Sum.inr (Sum.inr idx))) := by
            rw [hS_eq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hD13, hD23⟩),
              Finset.sum_union hD12]
            congr 1
            · congr 1
              · rw [Finset.sum_image (fun a _ b _ h => hp_inj h)]
                exact Finset.sum_congr rfl fun i _ => hβ_pi_eq i
              · rw [Finset.sum_image (fun a _ b _ h => hw1_inj h)]
                exact Finset.sum_congr rfl fun p _ => hβ_w1_eq p
            · rw [Finset.sum_image (fun a _ b _ h => hz_inj h)]
              exact Finset.sum_congr rfl fun idx _ => hβ_z_eq idx
      _ = 1 := by
            dsimp only [β_pi]
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hmid_sum, add_zero]
            have hs1 : ∑ i : RSub, ∑ x : ι₁_blk i, α j (Sum.inl ⟨i, x⟩) = ∑ p : ι₁, α j (Sum.inl p) := by
              rw [Fintype.sum_sigma]
            have hs3 : ∑ i : RSub, t j * lam i.val * ∑ idx : ι₃, α j (Sum.inr (Sum.inr idx)) =
                ∑ idx : ι₃, t j * α j (Sum.inr (Sum.inr idx)) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum, hlam_sum_sub, mul_one, Finset.mul_sum]
            rw [hs1, hs3, hlam_sum_sub]; ring
  have hfoot_eq : ∑ z : Fin (n + 1), β z • v j z =
      p_pt j + t j • ∑ q : ι₁ ⊕ ι₂ ⊕ ι₃, α j q • w j q := by
    rw [hsum_finset (v j) hβ_zero]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, smul_add, smul_add]
    have ht_ne : t j ≠ 0 := (ht_pos j).ne'
    have hA : t j • ∑ p : ι₁, α j (Sum.inl p) • w₁ j p =
        (∑ p : ι₁, α j (Sum.inl p) • v j p.2.val) -
        ∑ i : RSub, (∑ x : ι₁_blk i, α j (Sum.inl ⟨i, x⟩)) • v j (p_i i) := by
      rw [Finset.smul_sum]
      have hterm : ∑ p : ι₁, t j • (α j (Sum.inl p) • w₁ j p) =
          ∑ p : ι₁, α j (Sum.inl p) • (v j p.2.val - v j (p_i p.1)) := by
        refine Finset.sum_congr rfl fun ⟨i, x, hx⟩ _ => ?_
        dsimp only [w₁]
        rw [smul_smul, smul_smul, show t j * α j (Sum.inl ⟨i, ⟨x, hx⟩⟩) * (t j)⁻¹ = α j (Sum.inl ⟨i, ⟨x, hx⟩⟩) by field_simp]
      rw [hterm]
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_smul]
    have hB : t j • ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)) • w₂ j i₂ =
        ∑ i : RSub,
          (if h : i ≠ i₀ then t j * α j (Sum.inr (Sum.inl ⟨i, h⟩))
           else -(t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)))) • v j (p_i i) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      rw [dif_neg (not_not.mpr rfl)]
      rw [Finset.smul_sum]
      have hleft : ∑ i₂ : ι₂, t j • (α j (Sum.inr (Sum.inl i₂)) • w₂ j i₂) =
          (∑ i₂ : ι₂, (t j * α j (Sum.inr (Sum.inl i₂))) • v j (p_i i₂.val)) -
          (t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂))) • v j (p_i i₀) := by
        simp_rw [w₂, smul_sub, smul_smul]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.mul_sum]
      rw [hleft, neg_smul]
      have hrest : ∑ i ∈ Finset.univ.erase i₀,
          (if h : i ≠ i₀ then t j * α j (Sum.inr (Sum.inl ⟨i, h⟩))
           else -(t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)))) • v j (p_i i) =
          ∑ i₂ : ι₂, (t j * α j (Sum.inr (Sum.inl i₂))) • v j (p_i i₂.val) := by
        refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => congrArg Subtype.val h)
          (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩)
          (fun i hi => by simp [dif_pos (Finset.ne_of_mem_erase hi)])
      rw [hrest]; abel
    have hC : t j • ∑ idx : ι₃, α j (Sum.inr (Sum.inr idx)) • w₃ j idx =
        (∑ idx : ι₃, (t j * α j (Sum.inr (Sum.inr idx))) • v j (z_γ idx)) -
        ∑ i : RSub, (t j * lam i.val * ∑ idx : ι₃, α j (Sum.inr (Sum.inr idx))) • v j (p_i i) := by
      rw [Finset.smul_sum]
      simp_rw [w₃, smul_sub, smul_smul]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.mul_sum]
      congr 1
      dsimp only [p_pt]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]; congr 1; ring
    change _ = p_pt j + (t j • ∑ p : ι₁, α j (Sum.inl p) • w₁ j p +
      (t j • ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)) • w₂ j i₂ +
       t j • ∑ idx : ι₃, α j (Sum.inr (Sum.inr idx)) • w₃ j idx))
    rw [hA, hB, hC]
    have hpi_expand : ∑ i : RSub, β_pi j i • v j (p_i i) =
        p_pt j -
        (∑ i : RSub, (∑ x : ι₁_blk i, α j (Sum.inl ⟨i, x⟩)) • v j (p_i i)) +
        (∑ i : RSub,
          (if h : i ≠ i₀ then t j * α j (Sum.inr (Sum.inl ⟨i, h⟩))
           else -(t j * ∑ i₂ : ι₂, α j (Sum.inr (Sum.inl i₂)))) • v j (p_i i)) -
        (∑ i : RSub, (t j * lam i.val * ∑ idx : ι₃, α j (Sum.inr (Sum.inr idx))) • v j (p_i i)) := by
      dsimp only [β_pi, p_pt]
      simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hpi_expand]; abel
  have horth_basis : ∀ q : ι₁ ⊕ ι₂ ⊕ ι₃, ⟪x_seq j - ∑ z : Fin (n + 1), β z • v j z, w j q⟫ = 0 := by
    intro q
    have hres : x_seq j - ∑ z : Fin (n + 1), β z • v j z =
        -(t j • ((∑ r : ι₁ ⊕ ι₂ ⊕ ι₃, α j r • w j r) - y_seq j)) := by
      rw [hfoot_eq]; dsimp only [y_seq]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (ht_pos j).ne', one_smul]
      abel
    rw [hres, inner_neg_left, real_inner_smul_left, hgram q, mul_zero, neg_zero]
  have horth_min_base : ∀ z ∈ C.minSet F,
      ⟪x_seq j - ∑ z' : Fin (n + 1), β z' • v j z', v j z - v j (p_i i₀)⟫ = 0 := by
    intro z hz
    have hpi_orth : ∀ i : RSub, ⟪x_seq j - ∑ z' : Fin (n + 1), β z' • v j z', v j (p_i i) - v j (p_i i₀)⟫ = 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp
      · exact horth_basis (Sum.inr (Sum.inl ⟨i, hi⟩))
    rcases (hmem_minSet_iff z).mp hz with ⟨i, rfl⟩ | ⟨⟨i, x, hx⟩, rfl⟩ | ⟨idx, rfl⟩
    · exact hpi_orth i
    · have hsp : v j z - v j (p_i i₀) = t j • w₁ j ⟨i, z, hx⟩ + (v j (p_i i) - v j (p_i i₀)) := by
        dsimp only [w₁]; rw [smul_smul, mul_inv_cancel₀ (ht_pos j).ne', one_smul]; abel
      rw [hsp, inner_add_right, real_inner_smul_right]
      have hw1_orth : ⟪x_seq j - ∑ z' : Fin (n + 1), β z' • v j z', w₁ j ⟨i, z, hx⟩⟫ = 0 :=
        horth_basis (Sum.inl ⟨i, z, hx⟩)
      rw [hw1_orth, mul_zero, hpi_orth i, add_zero]
    · have hp_orth : ⟪x_seq j - ∑ z' : Fin (n + 1), β z' • v j z', p_pt j - v j (p_i i₀)⟫ = 0 := by
        have hsub : p_pt j - v j (p_i i₀) = ∑ i : RSub, lam i.val • (v j (p_i i) - v j (p_i i₀)) := by
          dsimp only [p_pt]; simp_rw [smul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hlam_sum_sub, one_smul]
        rw [hsub, inner_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [real_inner_smul_right, hpi_orth i, mul_zero]
      have hsp : v j (z_γ idx) - v j (p_i i₀) = w₃ j idx + (p_pt j - v j (p_i i₀)) := by
        dsimp only [w₃]; abel
      rw [hsp, inner_add_right]
      have hw3_orth : ⟪x_seq j - ∑ z' : Fin (n + 1), β z' • v j z', w₃ j idx⟫ = 0 :=
        horth_basis (Sum.inr (Sum.inr idx))
      rw [hw3_orth, hp_orth, add_zero]
  have horth_min : ∀ a₁ ∈ C.minSet F, ∀ b₁ ∈ C.minSet F,
      ⟪x_seq j - ∑ z' : Fin (n + 1), β z' • v j z', v j a₁ - v j b₁⟫ = 0 := by
    intro a₁ ha₁ b₁ hb₁
    have hsp : v j a₁ - v j b₁ = (v j a₁ - v j (p_i i₀)) - (v j b₁ - v j (p_i i₀)) := by abel
    rw [hsp, inner_sub_right, horth_min_base a₁ ha₁, horth_min_base b₁ hb₁, sub_self]
  obtain ⟨μ, hμ_zero, hμ_sum, hx_eq⟩ := hx_in_min j
  have horth_F : ∀ a₁ ∈ F, ∀ b₁ ∈ F,
      ⟪x_seq j - ∑ z' : Fin (n + 1), β z' • v j z', v j a₁ - v j b₁⟫ = 0 :=
    foot_minSet_eq_foot_face C (v j) F hF.1 (x_seq j)
      (∑ z' : Fin (n + 1), β z' • v j z')
      (hstep_orth_min j) (hstep_orth_step j)
      ⟨μ, hμ_zero, hμ_sum, hx_eq⟩
      ⟨β, hβ_zero, hβ_sum_one, rfl⟩
      horth_min
  exact ⟨β, hβ_pos, hβ_zero, hβ_sum_one, horth_F⟩
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma ortho_foot_pos_option
    {d k : ℕ} (a₀ : E d) (u : Fin k → E d)
    (ho_ne : ∀ i : Fin k, (Fin.cons a₀ u : Fin (k + 1) → E d) i.succ - (Fin.cons a₀ u : Fin (k + 1) → E d) i.castSucc ≠ 0)
    (ho_orth : ∀ i j : Fin k, i ≠ j →
      ⟪(Fin.cons a₀ u : Fin (k + 1) → E d) i.succ - (Fin.cons a₀ u : Fin (k + 1) → E d) i.castSucc,
       (Fin.cons a₀ u : Fin (k + 1) → E d) j.succ - (Fin.cons a₀ u : Fin (k + 1) → E d) j.castSucc⟫ = 0)
    (S_sub : Finset (Fin k)) :
    ∃ ξ : {idx : Fin k // idx ∈ S_sub} → ℝ,
      (∀ idx, 0 < ξ idx) ∧
      ∀ idx₀ : {idx : Fin k // idx ∈ S_sub},
        ⟪(∑ idx : {idx : Fin k // idx ∈ S_sub}, ξ idx • (u idx.val - a₀)) -
         (((k + 1 : ℕ) : ℝ)⁻¹ • (a₀ + ∑ idx : Fin k, u idx) - a₀),
         u idx₀.val - a₀⟫ = 0 := by
  let b : Fin (k + 1) → E d := Fin.cons a₀ u
  let S : Finset (Fin (k + 1)) := insert 0 (S_sub.image Fin.succ)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  obtain ⟨α, hα_pos, hα_out, hα_sum, hα_orth⟩ :=
    orthoscheme_barycentre_foot_pos b ho_orth ho_ne S hS_ne
  let ξ : {idx : Fin k // idx ∈ S_sub} → ℝ := fun idx => α idx.val.succ
  refine ⟨ξ, ?_, ?_⟩
  · intro idx
    exact hα_pos idx.val.succ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.succ idx.property))
  · intro idx₀
    have h0_mem : (0 : Fin (k + 1)) ∈ S := Finset.mem_insert_self 0 _
    have hi_mem : idx₀.val.succ ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.succ idx₀.property)
    have h := hα_orth idx₀.val.succ hi_mem 0 h0_mem
    have hb0 : b 0 = a₀ := by simp [b]
    have hbu : ∀ idx : Fin k, b idx.succ = u idx := fun idx => by simp [b]
    have hb_sum : ∑ l : Fin (k + 1), b l = a₀ + ∑ idx : Fin k, u idx := by
      rw [Fin.sum_univ_succ, hb0]; simp [hbu]
    have ho_bar_eq : (∑ l : Fin (k + 1), ((k : ℝ) + 1)⁻¹ • b l) =
        ((k + 1 : ℕ) : ℝ)⁻¹ • (a₀ + ∑ idx : Fin k, u idx) := by
      rw [← Finset.smul_sum, hb_sum]; push_cast; rfl
    have hsum_α_sub : ∑ l : Fin (k + 1), α l • b l - a₀ =
        ∑ idx : {idx : Fin k // idx ∈ S_sub}, ξ idx • (u idx.val - a₀) := by
      calc ∑ l : Fin (k + 1), α l • b l - a₀
          = ∑ l : Fin (k + 1), α l • (b l - a₀) := by
              simp_rw [smul_sub]
              rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hα_sum, one_smul]
        _ = ∑ l ∈ S, α l • (b l - a₀) :=
              (Finset.sum_subset (Finset.subset_univ _) fun l _ hl => by
                rw [hα_out l hl, zero_smul]).symm
        _ = ∑ l ∈ S_sub.image Fin.succ, α l • (b l - a₀) := by
              rw [Finset.sum_insert (by simp [Fin.succ_ne_zero]), hb0, sub_self, smul_zero, zero_add]
        _ = ∑ idx ∈ S_sub, α idx.succ • (u idx - a₀) := by
              rw [Finset.sum_image (fun a _ b _ hab => Fin.succ_injective k hab)]
              exact Finset.sum_congr rfl fun idx _ => by rw [hbu idx]
        _ = ∑ idx : {idx : Fin k // idx ∈ S_sub}, ξ idx • (u idx.val - a₀) := by
              rw [← Finset.sum_attach S_sub (fun idx => α idx.succ • (u idx - a₀))]
              rfl
    have hres : (∑ idx : {idx : Fin k // idx ∈ S_sub}, ξ idx • (u idx.val - a₀)) -
        (((k + 1 : ℕ) : ℝ)⁻¹ • (a₀ + ∑ idx : Fin k, u idx) - a₀) =
        -((∑ l : Fin (k + 1), ((k : ℝ) + 1)⁻¹ • b l) - ∑ l : Fin (k + 1), α l • b l) := by
      rw [← hsum_α_sub, ho_bar_eq]; abel
    rw [hres, inner_neg_left, show u idx₀.val - a₀ = b idx₀.val.succ - b 0 by rw [hb0, hbu], h, neg_zero]
structure CompatSeq (d n ℓ : ℕ) where
  C : CellComb n ℓ
  lam : Fin (ℓ + 1) → ℝ
  hlam_pos : ∀ i ∈ C.R, 0 < lam i
  hlam_sum : ∑ i ∈ C.R, lam i = 1
  t : ℕ → ℝ
  ht_pos : ∀ j, 0 < t j
  ht_lim : Tendsto t atTop (𝓝 0)
  v : ℕ → Fin (n + 1) → E d
  b : Fin (ℓ + 1) → E d
  c : Fin (n + 1) → E d
  u : Fin C.L.length → E d
  hv_cluster_lim : ∀ i ∈ C.R, ∀ x ∈ C.Γ i, Tendsto (fun j => v j x) atTop (𝓝 (b i))
  hv_diff_lim : ∀ i ∈ C.R, ∀ x ∈ C.Γ i, ∀ y ∈ C.Γ i,
    Tendsto (fun j => (t j)⁻¹ • (v j x - v j y)) atTop (𝓝 (c x - c y))
  hv_chain_lim : ∀ idx : Fin C.L.length, ∀ z ∈ C.L.get idx,
    Tendsto (fun j => v j z) atTop (𝓝 (u idx))
  c_ord : ∀ i ∈ C.R, ∃ e : Fin (C.Γ i).card ≃ {x : Fin (n + 1) // x ∈ C.Γ i},
    (∀ k : Fin ((C.Γ i).card - 1),
      c (e ⟨k.val + 1, by omega⟩).val - c (e ⟨k.val, by omega⟩).val ≠ 0) ∧
    (∀ k₁ k₂ : Fin ((C.Γ i).card - 1), k₁ ≠ k₂ →
      ⟪c (e ⟨k₁.val + 1, by omega⟩).val - c (e ⟨k₁.val, by omega⟩).val,
       c (e ⟨k₂.val + 1, by omega⟩).val - c (e ⟨k₂.val, by omega⟩).val⟫ = 0)
  hb_aff : AffineIndependent ℝ (fun i : {i : Fin (ℓ + 1) // i ∈ C.R} => b i.val)
  ho_orth_nonempty : C.R.Nonempty →
    let a_R := ∑ i ∈ C.R, lam i • b i
    let o : Fin (C.L.length + 1) → E d := Fin.cons a_R u
    (∀ k : Fin C.L.length, o k.succ - o k.castSucc ≠ 0) ∧
    (∀ k₁ k₂ : Fin C.L.length, k₁ ≠ k₂ →
      ⟪o k₁.succ - o k₁.castSucc, o k₂.succ - o k₂.castSucc⟫ = 0)
  ho_orth_empty : C.R = ∅ →
    ∀ hL : 0 < C.L.length,
      (∀ k : Fin (C.L.length - 1),
        u ⟨k.val + 1, by omega⟩ - u ⟨k.val, by omega⟩ ≠ 0) ∧
      (∀ k₁ k₂ : Fin (C.L.length - 1), k₁ ≠ k₂ →
        ⟪u ⟨k₁.val + 1, by omega⟩ - u ⟨k₁.val, by omega⟩,
         u ⟨k₂.val + 1, by omega⟩ - u ⟨k₂.val, by omega⟩⟫ = 0)
  hcc_orth : ∀ i₁ ∈ C.R, ∀ i₂ ∈ C.R, i₁ ≠ i₂ →
    ∀ x₁ ∈ C.Γ i₁, ∀ y₁ ∈ C.Γ i₁, ∀ x₂ ∈ C.Γ i₂, ∀ y₂ ∈ C.Γ i₂,
      ⟪c x₁ - c y₁, c x₂ - c y₂⟫ = 0
  hcb_orth : ∀ i ∈ C.R, ∀ x ∈ C.Γ i, ∀ y ∈ C.Γ i,
    ∀ i₁ ∈ C.R, ∀ i₂ ∈ C.R, ⟪c x - c y, b i₁ - b i₂⟫ = 0
  hco_orth : C.R.Nonempty →
    let a_R := ∑ i ∈ C.R, lam i • b i
    ∀ i ∈ C.R, ∀ x ∈ C.Γ i, ∀ y ∈ C.Γ i,
      ∀ idx : Fin C.L.length, ⟪c x - c y, u idx - a_R⟫ = 0
  hbo_orth : C.R.Nonempty →
    let a_R := ∑ i ∈ C.R, lam i • b i
    ∀ i₁ ∈ C.R, ∀ i₂ ∈ C.R,
      ∀ idx : Fin C.L.length, ⟪b i₁ - b i₂, u idx - a_R⟫ = 0
  hstep_orth_min : ∀ j, ∀ s ∈ C.allChainSteps,
    ∀ a₁ ∈ C.minSet Finset.univ, ∀ b₁ ∈ C.minSet Finset.univ,
      ⟪v j s.2 - v j s.1, v j a₁ - v j b₁⟫ = 0
  hstep_orth_step : ∀ j, ∀ s₁ ∈ C.allChainSteps, ∀ s₂ ∈ C.allChainSteps,
    s₁ ≠ s₂ → ⟪v j s₁.2 - v j s₁.1, v j s₂.2 - v j s₂.1⟫ = 0
  hv_aff : ∀ᶠ j in atTop, AffineIndependent ℝ (v j)
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma affineIndependent_option_elim_of_cons_ortho
    {d k : ℕ} (a₀ : E d) (u : Fin k → E d)
    (hne : ∀ i : Fin k, (Fin.cons a₀ u : Fin (k + 1) → E d) i.succ - (Fin.cons a₀ u : Fin (k + 1) → E d) i.castSucc ≠ 0)
    (horth : ∀ i j : Fin k, i ≠ j →
      ⟪(Fin.cons a₀ u : Fin (k + 1) → E d) i.succ - (Fin.cons a₀ u : Fin (k + 1) → E d) i.castSucc,
       (Fin.cons a₀ u : Fin (k + 1) → E d) j.succ - (Fin.cons a₀ u : Fin (k + 1) → E d) j.castSucc⟫ = 0) :
    AffineIndependent ℝ (Option.elim' a₀ u) := by
  have haff : AffineIndependent ℝ (Fin.cons a₀ u : Fin (k + 1) → E d) :=
    affineIndependent_of_ortho_steps (Fin.cons a₀ u : Fin (k + 1) → E d) hne horth
  let e : Option (Fin k) ≃ Fin (k + 1) :=
    { toFun := fun o => Option.elim' 0 Fin.succ o
      invFun := fun i => Fin.cases none some i
      left_inv := fun o => by cases o <;> simp
      right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
  have hcomp : Option.elim' a₀ u = (Fin.cons a₀ u : Fin (k + 1) → E d) ∘ e := by
    funext o; cases o <;> simp [e]
  rw [hcomp]
  exact haff.comp_embedding e.toEmbedding
set_option maxHeartbeats 5000000 in
lemma affineIndependent_of_ord_ortho
    {d n : ℕ} (c : Fin (n + 1) → E d) (Γ : Finset (Fin (n + 1))) (hΓ : Γ.Nonempty)
    (e : Fin Γ.card ≃ {x : Fin (n + 1) // x ∈ Γ})
    (hne : ∀ k : Fin (Γ.card - 1),
      c (e ⟨k.val + 1, by omega⟩).val - c (e ⟨k.val, by omega⟩).val ≠ 0)
    (horth : ∀ k₁ k₂ : Fin (Γ.card - 1), k₁ ≠ k₂ →
      ⟪c (e ⟨k₁.val + 1, by omega⟩).val - c (e ⟨k₁.val, by omega⟩).val,
       c (e ⟨k₂.val + 1, by omega⟩).val - c (e ⟨k₂.val, by omega⟩).val⟫ = 0) :
    AffineIndependent ℝ (fun x : {x : Fin (n + 1) // x ∈ Γ} => c x.val) := by
  have hpos : 0 < Γ.card := Finset.card_pos.mpr hΓ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Γ.card = m + 1 := ⟨Γ.card - 1, by omega⟩
  let e' : Fin (m + 1) ≃ {x : Fin (n + 1) // x ∈ Γ} := (finCongr hm.symm).trans e
  let b : Fin (m + 1) → E d := fun k => c (e' k).val
  have hne' : ∀ k : Fin m, b k.succ - b k.castSucc ≠ 0 := fun k => by
    dsimp [b, e', finCongr]; convert hne ⟨k.val, by omega⟩ using 2
    congr 1 <;> congr 2 <;> ext <;> simp
  have horth' : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
      ⟪b k₁.succ - b k₁.castSucc, b k₂.succ - b k₂.castSucc⟫ = 0 := fun k₁ k₂ hne => by
    dsimp [b, e', finCongr]; convert horth ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩
      (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) using 2
    · congr 1 <;> congr 2 <;> ext <;> simp
    · congr 1 <;> congr 2 <;> ext <;> simp
  have haff : AffineIndependent ℝ b := affineIndependent_of_ortho_steps b hne' horth'
  have hcomp : (fun x : {x : Fin (n + 1) // x ∈ Γ} => c x.val) = b ∘ e'.symm := by
    funext x; simp [b]
  rw [hcomp]
  exact haff.comp_embedding e'.symm.toEmbedding
set_option maxHeartbeats 5000000 in
lemma cluster_foot_pos_of_ord
    {d n : ℕ} (c : Fin (n + 1) → E d) (Γ F : Finset (Fin (n + 1)))
    (hΓ : Γ.Nonempty) (hT : (Γ ∩ F).Nonempty)
    (e : Fin Γ.card ≃ {x : Fin (n + 1) // x ∈ Γ})
    (hne : ∀ k : Fin (Γ.card - 1),
      c (e ⟨k.val + 1, by omega⟩).val - c (e ⟨k.val, by omega⟩).val ≠ 0)
    (horth : ∀ k₁ k₂ : Fin (Γ.card - 1), k₁ ≠ k₂ →
      ⟪c (e ⟨k₁.val + 1, by omega⟩).val - c (e ⟨k₁.val, by omega⟩).val,
       c (e ⟨k₂.val + 1, by omega⟩).val - c (e ⟨k₂.val, by omega⟩).val⟫ = 0) :
    ∃ α : Fin (n + 1) → ℝ,
      (∀ x ∈ Γ ∩ F, 0 < α x) ∧
      (∀ x ∉ Γ ∩ F, α x = 0) ∧
      (∑ x : Fin (n + 1), α x = 1) ∧
      ∀ x ∈ Γ ∩ F, ∀ y ∈ Γ ∩ F,
        ⟪(∑ z ∈ Γ ∩ F, α z • c z) - ∑ z ∈ Γ, (Γ.card : ℝ)⁻¹ • c z, c x - c y⟫ = 0 := by
  classical
  have hpos : 0 < Γ.card := Finset.card_pos.mpr hΓ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Γ.card = m + 1 := ⟨Γ.card - 1, by omega⟩
  let e' : Fin (m + 1) ≃ {x : Fin (n + 1) // x ∈ Γ} := (finCongr hm.symm).trans e
  let b : Fin (m + 1) → E d := fun k => c (e' k).val
  have hne' : ∀ k : Fin m, b k.succ - b k.castSucc ≠ 0 := fun k => by
    dsimp [b, e', finCongr]; convert hne ⟨k.val, by omega⟩ using 2
    congr 1 <;> congr 2 <;> ext <;> simp
  have horth' : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
      ⟪b k₁.succ - b k₁.castSucc, b k₂.succ - b k₂.castSucc⟫ = 0 := fun k₁ k₂ h => by
    dsimp [b, e', finCongr]; convert horth ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩
      (fun heq => h (Fin.ext (by simpa using congrArg Fin.val heq))) using 2
    · congr 1 <;> congr 2 <;> ext <;> simp
    · congr 1 <;> congr 2 <;> ext <;> simp
  let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun k => (e' k).val ∈ F)
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hT
    have hxΓ : x ∈ Γ := (Finset.mem_inter.mp hx).1
    have hxF : x ∈ F := (Finset.mem_inter.mp hx).2
    refine ⟨e'.symm ⟨x, hxΓ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa using hxF
  obtain ⟨α', hα'_pos, hα'_out, hα'_sum, hα'_orth⟩ :=
    orthoscheme_barycentre_foot_pos b horth' hne' S hS_ne
  let α : Fin (n + 1) → ℝ := fun x =>
    if hx : x ∈ Γ then α' (e'.symm ⟨x, hx⟩) else 0
  have hα_val : ∀ k : Fin (m + 1), α (e' k).val = α' k := by
    intro k; simp [α, (e' k).property]
  have hmem_S_iff : ∀ k : Fin (m + 1), k ∈ S ↔ (e' k).val ∈ Γ ∩ F := by
    intro k; simp [S, (e' k).property]
  refine ⟨α, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxΓ : x ∈ Γ := (Finset.mem_inter.mp hx).1
    have hxF : x ∈ F := (Finset.mem_inter.mp hx).2
    simp only [α, dif_pos hxΓ]
    exact hα'_pos (e'.symm ⟨x, hxΓ⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxF⟩)
  · intro x hx
    by_cases hxΓ : x ∈ Γ
    · simp only [α, dif_pos hxΓ]
      have hnot : e'.symm ⟨x, hxΓ⟩ ∉ S := fun h => by
        have hF : x ∈ F := by simpa [S] using h
        exact hx (Finset.mem_inter.mpr ⟨hxΓ, hF⟩)
      exact hα'_out _ hnot
    · simp [α, dif_neg hxΓ]
  · calc ∑ x : Fin (n + 1), α x
        = ∑ x ∈ Γ, α x := (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [α, dif_neg hx]).symm
      _ = ∑ x : {x : Fin (n + 1) // x ∈ Γ}, α x.val := (Finset.sum_attach Γ α).symm
      _ = ∑ k : Fin (m + 1), α (e' k).val := (Fintype.sum_equiv e' _ _ fun _ => rfl).symm
      _ = ∑ k : Fin (m + 1), α' k := Finset.sum_congr rfl fun k _ => hα_val k
      _ = 1 := hα'_sum
  · intro x hx y hy
    have hxΓ : x ∈ Γ := (Finset.mem_inter.mp hx).1
    have hyΓ : y ∈ Γ := (Finset.mem_inter.mp hy).1
    have hxS : e'.symm ⟨x, hxΓ⟩ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_inter.mp hx).2⟩
    have hyS : e'.symm ⟨y, hyΓ⟩ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_inter.mp hy).2⟩
    have hsum_α : ∑ z ∈ Γ ∩ F, α z • c z = ∑ k : Fin (m + 1), α' k • b k := by
      calc ∑ z ∈ Γ ∩ F, α z • c z
          = ∑ z ∈ Γ, α z • c z :=
              Finset.sum_subset Finset.inter_subset_left fun z hzΓ hzT => by
                have hnot : z ∉ Γ ∩ F := hzT
                have hα0 : α z = 0 := by
                  simp only [α, dif_pos hzΓ]
                  exact hα'_out _ fun h => hnot (Finset.mem_inter.mpr ⟨hzΓ, by simpa [S] using h⟩)
                rw [hα0, zero_smul]
        _ = ∑ z : {z : Fin (n + 1) // z ∈ Γ}, α z.val • c z.val := (Finset.sum_attach Γ _).symm
        _ = ∑ k : Fin (m + 1), α (e' k).val • c (e' k).val := (Fintype.sum_equiv e' _ _ fun _ => rfl).symm
        _ = ∑ k : Fin (m + 1), α' k • b k := Finset.sum_congr rfl fun k _ => by rw [hα_val k]
    have hsum_b : ∑ z ∈ Γ, (Γ.card : ℝ)⁻¹ • c z = ∑ l : Fin (m + 1), ((m : ℝ) + 1)⁻¹ • b l := by
      calc ∑ z ∈ Γ, (Γ.card : ℝ)⁻¹ • c z
          = ∑ z : {z : Fin (n + 1) // z ∈ Γ}, (Γ.card : ℝ)⁻¹ • c z.val := (Finset.sum_attach Γ _).symm
        _ = ∑ l : Fin (m + 1), (Γ.card : ℝ)⁻¹ • c (e' l).val := (Fintype.sum_equiv e' _ _ fun _ => rfl).symm
        _ = ∑ l : Fin (m + 1), ((m : ℝ) + 1)⁻¹ • b l := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [hm]; push_cast; rfl
    rw [hsum_α, hsum_b]
    have h := hα'_orth _ hxS _ hyS
    have hneg : (∑ k : Fin (m + 1), α' k • b k) - ∑ l : Fin (m + 1), ((m : ℝ) + 1)⁻¹ • b l =
        -((∑ l : Fin (m + 1), ((m : ℝ) + 1)⁻¹ • b l) - ∑ k : Fin (m + 1), α' k • b k) := by abel
    rw [hneg, inner_neg_left]
    have hbx : b (e'.symm ⟨x, hxΓ⟩) = c x := by simp [b]
    have hby : b (e'.symm ⟨y, hyΓ⟩) = c y := by simp [b]
    rw [← hbx, ← hby, h, neg_zero]
noncomputable def CompatSeq.x_seq {d n ℓ : ℕ} (S : CompatSeq d n ℓ) (j : ℕ) : E d :=
  if S.C.R.Nonempty then
    let m_bar := ∑ i ∈ S.C.R, S.lam i • ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x
    let r_sum := ∑ idx : Fin S.C.L.length, S.v j ((S.C.L.get idx).head (S.C.L_nonempty _ (List.get_mem _ _)))
    m_bar + S.t j • (((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • (r_sum - (S.C.L.length : ℝ) • m_bar))
  else
    (S.C.L.length : ℝ)⁻¹ • ∑ idx : Fin S.C.L.length,
      S.v j ((S.C.L.get idx).head (S.C.L_nonempty _ (List.get_mem _ _)))
set_option maxHeartbeats 5000000 in
lemma CompatSeq.x_seq_nonempty {d n ℓ : ℕ} (S : CompatSeq d n ℓ) (hR : S.C.R.Nonempty) (j : ℕ) :
    let m_bar := ∑ i ∈ S.C.R, S.lam i • ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x
    let r_sum := ∑ idx : Fin S.C.L.length, S.v j ((S.C.L.get idx).head (S.C.L_nonempty _ (List.get_mem _ _)))
    S.x_seq j = m_bar + S.t j • (((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • (r_sum - (S.C.L.length : ℝ) • m_bar)) := by
  dsimp only [CompatSeq.x_seq]
  rw [if_pos hR]
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma CellComb.firstIn_univ_head {n : ℕ} (l : List (Fin (n + 1))) (hne : l ≠ []) :
    CellComb.firstIn l Finset.univ = some (l.head hne) := by
  cases l with
  | nil => exact absurd rfl hne
  | cons hd tl => simp [CellComb.firstIn]
set_option maxHeartbeats 5000000 in
lemma CellComb.root_injective {n ℓ : ℕ} (C : CellComb n ℓ) :
    Function.Injective (fun idx : Fin C.L.length =>
      (C.L.get idx).head (C.L_nonempty _ (List.get_mem _ _))) := by
  intro i₁ i₂ heq
  by_contra hne
  have h1 : (C.L.get i₁).head (C.L_nonempty _ (List.get_mem _ _)) ∈ C.L.get i₁ := List.head_mem _
  have h2 : (C.L.get i₂).head (C.L_nonempty _ (List.get_mem _ _)) ∈ C.L.get i₂ := List.head_mem _
  change (C.L.get i₁).head (C.L_nonempty _ (List.get_mem _ _)) =
    (C.L.get i₂).head (C.L_nonempty _ (List.get_mem _ _)) at heq
  rw [heq] at h1
  have hpw := List.pairwise_iff_get.mp C.L_disjoint_chains
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · exact hpw i₁ i₂ hlt h1 h2
  · exact hpw i₂ i₁ hgt h2 h1
set_option maxHeartbeats 5000000 in
lemma CellComb.root_mem_minSet_univ {n ℓ : ℕ} (C : CellComb n ℓ) (idx : Fin C.L.length) :
    (C.L.get idx).head (C.L_nonempty _ (List.get_mem _ _)) ∈ C.minSet Finset.univ :=
  (C.mem_minSet_iff _ _).mpr
    (Or.inr ⟨C.L.get idx, List.get_mem _ _, CellComb.firstIn_univ_head _ _⟩)
set_option maxHeartbeats 5000000 in
lemma CellComb.cluster_mem_minSet_univ {n ℓ : ℕ} (C : CellComb n ℓ)
    {i : Fin (ℓ + 1)} (hi : i ∈ C.R) {x : Fin (n + 1)} (hx : x ∈ C.Γ i) :
    x ∈ C.minSet Finset.univ :=
  (C.mem_minSet_iff _ _).mpr (Or.inl ⟨Finset.mem_univ _, i, hi, hx⟩)
set_option maxHeartbeats 5000000 in
lemma CompatSeq.x_seq_in_min_nonempty {d n ℓ : ℕ} (S : CompatSeq d n ℓ)
    (hR : S.C.R.Nonempty) (j : ℕ) :
    ∃ μ : Fin (n + 1) → ℝ,
      (∀ a₁ ∉ S.C.minSet Finset.univ, μ a₁ = 0) ∧
      ∑ a₁ : Fin (n + 1), μ a₁ = 1 ∧
      S.x_seq j = ∑ a₁ : Fin (n + 1), μ a₁ • S.v j a₁ := by
  classical
  let rootFn : Fin S.C.L.length → Fin (n + 1) :=
    fun idx => (S.C.L.get idx).head (S.C.L_nonempty _ (List.get_mem _ _))
  have hroot_inj : Function.Injective rootFn := S.C.root_injective
  let c₀ : ℝ := 1 - S.t j * ((S.C.L.length : ℝ) / ((S.C.L.length + 1 : ℕ) : ℝ))
  let c₁ : ℝ := S.t j * ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹
  let μ : Fin (n + 1) → ℝ := fun a =>
    if h1 : ∃ i ∈ S.C.R, a ∈ S.C.Γ i then
      c₀ * (S.lam h1.choose * ((S.C.Γ h1.choose).card : ℝ)⁻¹)
    else if a ∈ Finset.univ.image rootFn then c₁ else 0
  have hμ_cluster : ∀ i ∈ S.C.R, ∀ a ∈ S.C.Γ i,
      μ a = c₀ * (S.lam i * ((S.C.Γ i).card : ℝ)⁻¹) := by
    intro i hi a ha
    have h1 : ∃ i' ∈ S.C.R, a ∈ S.C.Γ i' := ⟨i, hi, ha⟩
    simp only [μ, dif_pos h1]
    have heq : h1.choose = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (S.C.Γ_disjoint _ _ hne) h1.choose_spec.2 ha
    rw [heq]
  have hμ_root : ∀ idx : Fin S.C.L.length, μ (rootFn idx) = c₁ := by
    intro idx
    have hnot : ¬ ∃ i ∈ S.C.R, rootFn idx ∈ S.C.Γ i := by
      rintro ⟨i, _, hi⟩
      exact S.C.L_disjoint_Γ (S.C.L.get idx) (List.get_mem _ _) i (rootFn idx) (List.head_mem _) hi
    simp only [μ, dif_neg hnot, if_pos (Finset.mem_image_of_mem rootFn (Finset.mem_univ idx))]
  have hroot_not_Γ : ∀ idx : Fin S.C.L.length, ∀ i ∈ S.C.R, rootFn idx ∉ S.C.Γ i := fun idx i _ =>
    S.C.L_disjoint_Γ (S.C.L.get idx) (List.get_mem _ _) i (rootFn idx) (List.head_mem _)
  let U_Γ : Finset (Fin (n + 1)) := S.C.R.biUnion S.C.Γ
  let U_r : Finset (Fin (n + 1)) := Finset.univ.image rootFn
  have hdisj : Disjoint U_Γ U_r := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨i, hi, haΓ⟩ := Finset.mem_biUnion.mp ha1
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp ha2
    exact hroot_not_Γ idx i hi haΓ
  have hμ_out_U : ∀ a ∉ U_Γ ∪ U_r, μ a = 0 := by
    intro a ha
    have h1 : ¬ ∃ i ∈ S.C.R, a ∈ S.C.Γ i := fun h =>
      ha (Finset.mem_union_left _ (Finset.mem_biUnion.mpr h))
    have h2 : a ∉ Finset.univ.image rootFn := fun h => ha (Finset.mem_union_right _ h)
    simp only [μ, dif_neg h1, if_neg h2]
  have hsum_split : ∀ (f : Fin (n + 1) → ℝ), (∀ a ∉ U_Γ ∪ U_r, μ a = 0) →
      (∑ a : Fin (n + 1), μ a * f a) =
        c₀ * (∑ i ∈ S.C.R, S.lam i * ∑ a ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ * f a) +
        c₁ * ∑ idx : Fin S.C.L.length, f (rootFn idx) := by
    intro f hzero
    calc ∑ a : Fin (n + 1), μ a * f a
        = ∑ a ∈ U_Γ ∪ U_r, μ a * f a :=
            (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by rw [hzero a ha, zero_mul]).symm
      _ = ∑ a ∈ U_Γ, μ a * f a + ∑ a ∈ U_r, μ a * f a := Finset.sum_union hdisj
      _ = c₀ * (∑ i ∈ S.C.R, S.lam i * ∑ a ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ * f a) +
          c₁ * ∑ idx : Fin S.C.L.length, f (rootFn idx) := by
            congr 1
            · rw [Finset.sum_biUnion (fun i _ j _ hij => S.C.Γ_disjoint i j hij), Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a ha => ?_
              rw [hμ_cluster i hi a ha]; ring
            · rw [Finset.sum_image (fun a _ b _ h => hroot_inj h), Finset.mul_sum]
              refine Finset.sum_congr rfl fun idx _ => by rw [hμ_root idx]
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro a ha
    refine hμ_out_U a fun hU => ha ?_
    rcases Finset.mem_union.mp hU with hΓ | hr
    · obtain ⟨i, hi, haΓ⟩ := Finset.mem_biUnion.mp hΓ
      exact S.C.cluster_mem_minSet_univ hi haΓ
    · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hr
      exact S.C.root_mem_minSet_univ idx
  · have h := hsum_split (fun _ => 1) hμ_out_U
    simp only [mul_one] at h
    rw [h]
    have hcard_sum : ∑ i ∈ S.C.R, S.lam i * ∑ _a ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ = 1 := by
      calc ∑ i ∈ S.C.R, S.lam i * ∑ _a ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹
          = ∑ i ∈ S.C.R, S.lam i := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hc : ((S.C.Γ i).card : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (S.C.Γ_nonempty i hi)).ne'
              simp only [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc, mul_one]
        _ = 1 := S.hlam_sum
    rw [hcard_sum, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    dsimp [c₀, c₁]; ring
  · rw [S.x_seq_nonempty hR j]
    calc (∑ i ∈ S.C.R, S.lam i • ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x) +
          S.t j • ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ •
            ((∑ idx : Fin S.C.L.length, S.v j (rootFn idx)) -
              (S.C.L.length : ℝ) • ∑ i ∈ S.C.R, S.lam i • ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x)
        = c₀ • (∑ i ∈ S.C.R, S.lam i • ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x) +
          c₁ • ∑ idx : Fin S.C.L.length, S.v j (rootFn idx) := by
            simp only [c₀, c₁, smul_sub, smul_smul, sub_smul, one_smul]
            have hcoef : S.t j * (((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ * (S.C.L.length : ℝ)) =
                S.t j * ((S.C.L.length : ℝ) / ((S.C.L.length + 1 : ℕ) : ℝ)) := by ring
            rw [hcoef]; abel
      _ = ∑ a ∈ U_Γ, μ a • S.v j a + ∑ a ∈ U_r, μ a • S.v j a := by
            congr 1
            · rw [Finset.sum_biUnion (fun i _ j _ hij => S.C.Γ_disjoint i j hij), Finset.smul_sum]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [Finset.smul_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun a ha => ?_
              rw [hμ_cluster i hi a ha, smul_smul, smul_smul, mul_assoc]
            · rw [Finset.sum_image (fun a _ b _ h => hroot_inj h), Finset.smul_sum]
              refine Finset.sum_congr rfl fun idx _ => by rw [hμ_root idx]
      _ = ∑ a ∈ U_Γ ∪ U_r, μ a • S.v j a := (Finset.sum_union hdisj).symm
      _ = ∑ a : Fin (n + 1), μ a • S.v j a :=
            Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by rw [hμ_out_U a ha, zero_smul]
set_option maxHeartbeats 5000000 in
lemma CompatSeq.x_seq_lim_nonempty {d n ℓ : ℕ} (S : CompatSeq d n ℓ) (hR : S.C.R.Nonempty)
    (p_choice : ∀ i : {i : Fin (ℓ + 1) // i ∈ S.C.R}, Fin (n + 1))
    (hp_mem : ∀ i, p_choice i ∈ S.C.Γ i.val) :
    let a_R := ∑ i ∈ S.C.R, S.lam i • S.b i
    let c_bar : Fin (ℓ + 1) → E d := fun i => ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.c x
    let o_bar := ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • (a_R + ∑ idx : Fin S.C.L.length, S.u idx)
    Tendsto (fun j => (S.t j)⁻¹ • (S.x_seq j - ∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R}, S.lam i.val • S.v j (p_choice i)))
      atTop (𝓝 ((∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R}, S.lam i.val • (c_bar i.val - S.c (p_choice i))) + (o_bar - a_R))) := by
  intro a_R c_bar o_bar
  let m_bar : ℕ → E d := fun j => ∑ i ∈ S.C.R, S.lam i • ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x
  let r_sum : ℕ → E d := fun j => ∑ idx : Fin S.C.L.length, S.v j ((S.C.L.get idx).head (S.C.L_nonempty _ (List.get_mem _ _)))
  have hm_lim : Tendsto m_bar atTop (𝓝 a_R) := by
    refine tendsto_finsetSum S.C.R fun i hi => ?_
    have hc : ((S.C.Γ i).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (S.C.Γ_nonempty i hi)).ne'
    have hsum : Tendsto (fun j => ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x)
        atTop (𝓝 (S.b i)) := by
      have h := tendsto_finsetSum (S.C.Γ i) fun x hx => (S.hv_cluster_lim i hi x hx).const_smul ((S.C.Γ i).card : ℝ)⁻¹
      simpa [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hc, one_smul] using h
    exact hsum.const_smul (S.lam i)
  have hr_lim : Tendsto r_sum atTop (𝓝 (∑ idx : Fin S.C.L.length, S.u idx)) :=
    tendsto_finsetSum _ fun idx _ => S.hv_chain_lim idx _ (List.head_mem _)
  have hterm2_lim : Tendsto (fun j => ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • (r_sum j - (S.C.L.length : ℝ) • m_bar j))
      atTop (𝓝 (o_bar - a_R)) := by
    have h := (hr_lim.sub (hm_lim.const_smul (S.C.L.length : ℝ))).const_smul ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹
    have heq : ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • ((∑ idx : Fin S.C.L.length, S.u idx) - (S.C.L.length : ℝ) • a_R) =
        o_bar - a_R := by
      dsimp only [o_bar]
      rw [smul_add, smul_sub, ← mul_smul]
      have hc : ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ + ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ * (S.C.L.length : ℝ) = 1 := by
        push_cast; field_simp; ring
      have hcoef : ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • a_R +
          (((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ * (S.C.L.length : ℝ)) • a_R = a_R := by
        rw [← add_smul, hc, one_smul]
      calc ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx, S.u idx - (((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ * (S.C.L.length : ℝ)) • a_R
          = ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • a_R + ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx, S.u idx -
              (((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • a_R + (((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ * (S.C.L.length : ℝ)) • a_R) := by abel
        _ = ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • a_R + ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • ∑ idx, S.u idx - a_R := by
              rw [hcoef]
    rwa [heq] at h
  have hterm1_lim : Tendsto (fun j => ∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R},
        S.lam i.val • ∑ x ∈ S.C.Γ i.val, ((S.C.Γ i.val).card : ℝ)⁻¹ •
          ((S.t j)⁻¹ • (S.v j x - S.v j (p_choice i))))
      atTop (𝓝 (∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R}, S.lam i.val • (c_bar i.val - S.c (p_choice i)))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have hc : ((S.C.Γ i.val).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (S.C.Γ_nonempty i.val i.property)).ne'
    have hsum := tendsto_finsetSum (S.C.Γ i.val) fun x hx =>
      (S.hv_diff_lim i.val i.property x hx (p_choice i) (hp_mem i)).const_smul ((S.C.Γ i.val).card : ℝ)⁻¹
    have heq : ∑ x ∈ S.C.Γ i.val, ((S.C.Γ i.val).card : ℝ)⁻¹ • (S.c x - S.c (p_choice i)) =
        c_bar i.val - S.c (p_choice i) := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ hc, one_smul]
    rw [heq] at hsum
    exact hsum.const_smul (S.lam i.val)
  have hcomb : ∀ j, (S.t j)⁻¹ • (S.x_seq j - ∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R}, S.lam i.val • S.v j (p_choice i)) =
      (∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R},
        S.lam i.val • ∑ x ∈ S.C.Γ i.val, ((S.C.Γ i.val).card : ℝ)⁻¹ •
          ((S.t j)⁻¹ • (S.v j x - S.v j (p_choice i)))) +
      ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • (r_sum j - (S.C.L.length : ℝ) • m_bar j) := by
    intro j
    rw [S.x_seq_nonempty hR j]
    have ht_ne : S.t j ≠ 0 := (S.ht_pos j).ne'
    have hsp : m_bar j + S.t j • ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • (r_sum j - (S.C.L.length : ℝ) • m_bar j) -
        ∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R}, S.lam i.val • S.v j (p_choice i) =
        (m_bar j - ∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R}, S.lam i.val • S.v j (p_choice i)) +
        S.t j • ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • (r_sum j - (S.C.L.length : ℝ) • m_bar j) := by abel
    rw [hsp, smul_add, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
    congr 1
    dsimp only [m_bar]
    rw [← Finset.sum_attach S.C.R (fun i => S.lam i • ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x)]
    change (S.t j)⁻¹ • ((∑ i : {i // i ∈ S.C.R}, S.lam i.val • ∑ x ∈ S.C.Γ i.val, ((S.C.Γ i.val).card : ℝ)⁻¹ • S.v j x) -
      ∑ i : {i // i ∈ S.C.R}, S.lam i.val • S.v j (p_choice i)) = _
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : ((S.C.Γ i.val).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (S.C.Γ_nonempty i.val i.property)).ne'
    rw [← smul_sub, smul_comm (S.t j)⁻¹ (S.lam i.val)]
    congr 1
    have hsub : (∑ x ∈ S.C.Γ i.val, ((S.C.Γ i.val).card : ℝ)⁻¹ • S.v j x) - S.v j (p_choice i) =
        ∑ x ∈ S.C.Γ i.val, ((S.C.Γ i.val).card : ℝ)⁻¹ • (S.v j x - S.v j (p_choice i)) := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ hc, one_smul]
    rw [hsub, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => smul_comm _ _ _
  simp_rw [hcomb]
  exact hterm1_lim.add hterm2_lim
set_option maxHeartbeats 5000000 in
theorem CompatSeq.centre_lemma {d n ℓ : ℕ} (S : CompatSeq d n ℓ) :
    ∀ᶠ j in atTop,
      ∃ β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ,
        (∀ F, S.C.IsAcceptable F → ∀ a ∈ S.C.minSet F, 0 < β F a) ∧
        (∀ F, S.C.IsAcceptable F → ∀ a ∉ S.C.minSet F, β F a = 0) ∧
        (∀ F, S.C.IsAcceptable F → ∑ a : Fin (n + 1), β F a = 1) ∧
        (∀ F, S.C.IsAcceptable F → ∀ a ∈ F, ∀ b ∈ F,
          ⟪S.x_seq j - faceFoot (S.v j) β F, S.v j a - S.v j b⟫ = 0) := by
  by_cases hR : S.C.R.Nonempty
  ·
    let a_R : E d := ∑ i ∈ S.C.R, S.lam i • S.b i
    let c_bar : Fin (ℓ + 1) → E d := fun i => ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.c x
    let o_bar : E d := ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ • (a_R + ∑ idx : Fin S.C.L.length, S.u idx)
    have hface : ∀ F : Finset (Fin (n + 1)), S.C.IsAcceptable F →
        ∀ᶠ j in atTop, ∃ βF : Fin (n + 1) → ℝ,
          (∀ x ∈ S.C.minSet F, 0 < βF x) ∧
          (∀ x ∉ S.C.minSet F, βF x = 0) ∧
          (∑ x : Fin (n + 1), βF x = 1) ∧
          (∀ x ∈ F, ∀ y ∈ F, ⟪S.x_seq j - ∑ z : Fin (n + 1), βF z • S.v j z, S.v j x - S.v j y⟫ = 0) := by
      intro F hF
      have ⟨ho_ne, ho_orth⟩ := S.ho_orth_nonempty hR
      refine centre_lemma_nonterminal_face S.C hR F hF S.lam S.hlam_pos S.hlam_sum
        S.t S.ht_pos S.ht_lim S.v S.b S.c S.u S.x_seq a_R o_bar rfl c_bar
        (fun i _ => rfl) rfl
        S.hv_cluster_lim S.hv_diff_lim S.hv_chain_lim
        (fun p_choice hp => S.x_seq_lim_nonempty hR p_choice hp)
        (fun i hi => by
          obtain ⟨e, hne, horth⟩ := S.c_ord i hi
          exact affineIndependent_of_ord_ortho S.c (S.C.Γ i) (S.C.Γ_nonempty i hi) e hne horth)
        S.hb_aff
        (affineIndependent_option_elim_of_cons_ortho a_R S.u ho_ne ho_orth)
        S.hcc_orth S.hcb_orth (S.hco_orth hR) (S.hbo_orth hR)
        (fun i hi => by
          obtain ⟨e, hne, horth⟩ := S.c_ord i hi
          have hT : (S.C.Γ i ∩ F).Nonempty := by rw [Finset.inter_comm]; exact hF.2 i hi
          exact cluster_foot_pos_of_ord S.c (S.C.Γ i) F (S.C.Γ_nonempty i hi) hT e hne horth)
        (by
          let S_sub : Finset (Fin S.C.L.length) :=
            Finset.univ.filter (fun idx => (CellComb.firstIn (S.C.L.get idx) F).isSome)
          obtain ⟨ξ, hξ_pos, hξ_orth⟩ := ortho_foot_pos_option a_R S.u ho_ne ho_orth S_sub
          let eL : {idx : Fin S.C.L.length // (CellComb.firstIn (S.C.L.get idx) F).isSome} ≃
              {idx : Fin S.C.L.length // idx ∈ S_sub} :=
            { toFun := fun x => ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
              invFun := fun x => ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          refine ⟨fun idx => ξ (eL idx), fun idx => hξ_pos (eL idx), fun idx₀ => ?_⟩
          have hsum_eq : ∑ idx, ξ (eL idx) • (S.u idx.val - a_R) =
              ∑ idx : {idx : Fin S.C.L.length // idx ∈ S_sub}, ξ idx • (S.u idx.val - a_R) :=
            Fintype.sum_equiv eL _ _ fun _ => rfl
          rw [hsum_eq]
          exact hξ_orth (eL idx₀))
        S.hstep_orth_min S.hstep_orth_step (S.x_seq_in_min_nonempty hR)
    have hall : ∀ᶠ j in atTop, ∀ F : Finset (Fin (n + 1)), S.C.IsAcceptable F →
        ∃ βF : Fin (n + 1) → ℝ,
          (∀ a ∈ S.C.minSet F, 0 < βF a) ∧
          (∀ a ∉ S.C.minSet F, βF a = 0) ∧
          (∑ a : Fin (n + 1), βF a = 1) ∧
          ∀ a ∈ F, ∀ b ∈ F, ⟪S.x_seq j - ∑ z : Fin (n + 1), βF z • S.v j z, S.v j a - S.v j b⟫ = 0 := by
      rw [Filter.eventually_all]
      intro F
      by_cases hF : S.C.IsAcceptable F
      · exact (hface F hF).mono fun _ h _ => h
      · exact Filter.Eventually.of_forall fun _ h => absurd h hF
    refine hall.mono fun j hj => ?_
    classical
    let β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ := fun F =>
      if hF : S.C.IsAcceptable F then (hj F hF).choose else 0
    refine ⟨β, ?_, ?_, ?_, ?_⟩
    · intro F hF a ha; simpa [β, dif_pos hF] using (hj F hF).choose_spec.1 a ha
    · intro F hF a ha; simpa [β, dif_pos hF] using (hj F hF).choose_spec.2.1 a ha
    · intro F hF; simpa [β, dif_pos hF] using (hj F hF).choose_spec.2.2.1
    · intro F hF a ha b hb; simpa [β, dif_pos hF, faceFoot] using (hj F hF).choose_spec.2.2.2 a ha b hb
  ·
    have hR_empty : S.C.R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
    have hL_pos : 0 < S.C.L.length := by
      by_contra h0
      have hL0 : S.C.L = [] := List.eq_nil_of_length_eq_zero (by omega)
      rcases S.C.cover ⟨0, Nat.zero_lt_succ n⟩ with ⟨i, hi, _⟩ | ⟨γ, hγ, _⟩
      · rw [hR_empty] at hi; exact Finset.notMem_empty i hi
      · rw [hL0] at hγ; exact List.not_mem_nil hγ
    have ⟨hu_ne, hu_orth⟩ := S.ho_orth_empty hR_empty hL_pos
    have hx_eq : ∀ j, S.x_seq j =
        ∑ idx : Fin S.C.L.length, (S.C.L.length : ℝ)⁻¹ •
          S.v j ((S.C.L.get idx).head (S.C.L_nonempty _ (List.get_mem _ _))) := by
      intro j; dsimp only [CompatSeq.x_seq]; rw [if_neg hR, Finset.smul_sum]
    simpa only [← hx_eq] using
      centre_lemma_terminal S.C hR_empty S.v S.u hL_pos hu_orth hu_ne S.hv_chain_lim
        S.hstep_orth_min S.hstep_orth_step
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma IsValidFlag.length_le_card {n : ℕ}
    {acc : Finset (Fin (n + 1)) → Prop}
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    {S stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (h : IsValidFlag acc β S stop steps) :
    steps.length ≤ S.card ∧ stop.card + steps.length = S.card := by
  induction h with
  | stop _ => simp
  | @step S stop a rest _ ha_mem _ _ ih =>
    have hcard : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha_mem
    simp only [List.length_cons]
    omega
set_option maxHeartbeats 5000000 in
lemma IsValidFlag.deleted_properties {n : ℕ}
    {acc : Finset (Fin (n + 1)) → Prop}
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    {S stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (h : IsValidFlag acc β S stop steps) :
    (steps.map Prod.snd).Nodup ∧
    (∀ a ∈ steps.map Prod.snd, a ∈ S) ∧
    (∀ a ∈ stop, a ∈ S ∧ a ∉ steps.map Prod.snd) := by
  induction h with
  | stop _ =>
    refine ⟨List.nodup_nil, by simp, fun a ha => ⟨ha, by simp⟩⟩
  | @step S stop a rest _ ha_mem _ _ ih =>
    obtain ⟨hnd, hmem, hstop⟩ := ih
    have ha_not_rest : a ∉ rest.map Prod.snd := fun h =>
      (Finset.notMem_erase a S) (hmem a h)
    refine ⟨List.nodup_cons.mpr ⟨ha_not_rest, hnd⟩, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hr
      · exact ha_mem
      · exact Finset.mem_of_mem_erase (hmem x hr)
    · intro x hx
      obtain ⟨hx_er, hx_not⟩ := hstop x hx
      have hne : x ≠ a := (Finset.mem_erase.mp hx_er).1
      exact ⟨Finset.mem_of_mem_erase hx_er, fun h => by
        rcases List.mem_cons.mp h with rfl | hr
        · exact hne rfl
        · exact hx_not hr⟩
noncomputable def flagVertexMap {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (steps : List (Finset (Fin (n + 1)) × Fin (n + 1)))
    (i : Fin (n + 1)) : V := by
  classical
  exact match steps.find? (fun p => p.2 == i) with
  | some p => faceFoot v β p.1
  | none => v i
set_option maxHeartbeats 5000000 in
lemma flagVertexMap_of_mem_stop {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V)
    {acc : Finset (Fin (n + 1)) → Prop}
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    {stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hvalid : IsValidFlag acc β Finset.univ stop steps)
    {i : Fin (n + 1)} (hi : i ∈ stop) :
    flagVertexMap v β steps i = v i := by
  classical
  have hnot : i ∉ steps.map Prod.snd := (hvalid.deleted_properties.2.2 i hi).2
  have hnone : steps.find? (fun p => p.2 == i) = none := by
    rw [List.find?_eq_none]
    intro p hp hbeq
    have : p.2 = i := by simpa using hbeq
    exact hnot (this ▸ List.mem_map_of_mem (f := Prod.snd) hp)
  simp [flagVertexMap, hnone]
set_option maxHeartbeats 5000000 in
lemma flagVertexMap_of_step {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V)
    {acc : Finset (Fin (n + 1)) → Prop}
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    {stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hvalid : IsValidFlag acc β Finset.univ stop steps)
    {p : Finset (Fin (n + 1)) × Fin (n + 1)} (hp : p ∈ steps) :
    flagVertexMap v β steps p.2 = faceFoot v β p.1 := by
  classical
  have hnd : (steps.map Prod.snd).Nodup := hvalid.deleted_properties.1
  have hfind : ∀ (l : List (Finset (Fin (n + 1)) × Fin (n + 1))),
      (l.map Prod.snd).Nodup → p ∈ l → l.find? (fun q => q.2 == p.2) = some p := by
    intro l
    induction l with
    | nil => intro _ hm; exact absurd hm (List.not_mem_nil)
    | cons hd tl ih =>
      intro hnd' hm
      rw [List.map_cons, List.nodup_cons] at hnd'
      rcases List.mem_cons.mp hm with rfl | htl
      · simp [List.find?]
      · have hne : hd.2 ≠ p.2 := fun heq => hnd'.1 (heq ▸ List.mem_map_of_mem (f := Prod.snd) htl)
        simp [List.find?, beq_false_of_ne hne, ih hnd'.2 htl]
  simp [flagVertexMap, hfind steps hnd hp]
set_option maxHeartbeats 5000000 in
lemma range_flagVertexMap_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V)
    {acc : Finset (Fin (n + 1)) → Prop}
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    {stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hvalid : IsValidFlag acc β Finset.univ stop steps) :
    Set.range (flagVertexMap v β steps) = flagVertices v β stop steps := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i ∈ stop
    · left
      exact ⟨i, hi, (flagVertexMap_of_mem_stop v β hvalid hi).symm⟩
    · right
      have hpart : ∀ {S st : Finset (Fin (n + 1))}
          {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
          IsValidFlag acc β S st stps →
          ∀ y ∈ S, y ∈ st ∨ y ∈ stps.map Prod.snd := by
        intro S st stps hv
        induction hv with
        | stop _ => intro y hy; exact Or.inl hy
        | @step S' st' a rst _ _ _ _ ih =>
          intro y hy
          by_cases hya : y = a
          · exact Or.inr (by simp [hya])
          · rcases ih y (Finset.mem_erase.mpr ⟨hya, hy⟩) with hs | hr
            · exact Or.inl hs
            · exact Or.inr (List.mem_cons_of_mem _ hr)
      rcases hpart hvalid i (Finset.mem_univ i) with hs | hr
      · exact absurd hs hi
      · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hr
        have hfx := flagVertexMap_of_step v β hvalid hp
        rw [hpeq] at hfx
        change flagVertexMap v β steps i ∈ steps.map (fun p => faceFoot v β p.1)
        exact List.mem_map.mpr ⟨p, hp, hfx.symm⟩
  · rintro (⟨i, hi, rfl⟩ | hx)
    · exact ⟨i, flagVertexMap_of_mem_stop v β hvalid hi⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact ⟨p.2, flagVertexMap_of_step v β hvalid hp⟩
set_option maxHeartbeats 5000000 in
lemma affineIndependent_flagVertexMap {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {v : Fin (n + 1) → V} (hv : AffineIndependent ℝ v)
    {acc : Finset (Fin (n + 1)) → Prop}
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    (hβ_zero : ∀ F, ∀ i ∉ F, β F i = 0)
    (hβ_sum : ∀ F, acc F → ∑ i : Fin (n + 1), β F i = 1)
    {stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hvalid : IsValidFlag acc β Finset.univ stop steps) :
    AffineIndependent ℝ (flagVertexMap v β steps) := by
  classical
  rw [affineIndependent_iff]
  intro s g hg0 hgsum
  let c : Fin (n + 1) → ℝ := fun i => if i ∈ s then g i else 0
  have hc_sum : ∑ i : Fin (n + 1), c i = 0 := by
    have : ∑ i : Fin (n + 1), c i = ∑ i ∈ s, g i := by
      calc ∑ i : Fin (n + 1), c i
          = ∑ i ∈ s, c i := (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => if_neg hi).symm
        _ = ∑ i ∈ s, g i := Finset.sum_congr rfl fun i hi => if_pos hi
    rw [this]; exact hg0
  have hc_vec : ∑ i : Fin (n + 1), c i • flagVertexMap v β steps i = 0 := by
    have h1 : ∑ i ∈ s, g i • flagVertexMap v β steps i = 0 := by
      simpa [Finset.weightedVSubOfPoint_apply] using hgsum
    calc ∑ i : Fin (n + 1), c i • flagVertexMap v β steps i
        = ∑ i ∈ s, c i • flagVertexMap v β steps i :=
            (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [c, if_neg hi]).symm
      _ = ∑ i ∈ s, g i • flagVertexMap v β steps i :=
            Finset.sum_congr rfl fun i hi => by simp [c, if_pos hi]
      _ = 0 := h1
  suffices hall : ∀ i : Fin (n + 1), c i = 0 by
    intro i hi; simpa [c, if_pos hi] using hall i
  have haux : ∀ {S st : Finset (Fin (n + 1))}
      {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
      IsValidFlag acc β S st stps →
      (∀ i ∉ S, c i = 0) →
      (∑ i ∈ st, c i • v i) + (∑ p ∈ stps.toFinset, c p.2 • faceFoot v β p.1) = 0 →
      (∑ i ∈ st, c i) + (∑ p ∈ stps.toFinset, c p.2) = 0 →
      ∀ i ∈ S, c i = 0 := by
    intro S st stps hv
    induction hv with
    | @stop S hnot =>
      intro hc_out hvec hsum i hi
      simp only [List.toFinset_nil, Finset.sum_empty, add_zero] at hvec hsum
      have hvec_all : ∑ x : Fin (n + 1), c x • v x = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by rw [hc_out x hx, zero_smul]]
        exact hvec
      have hsum_all : ∑ x : Fin (n + 1), c x = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hc_out x hx]
        exact hsum
      have := (affineIndependent_iff.mp hv) Finset.univ c hsum_all (by
        simpa [Finset.weightedVSubOfPoint_apply, hsum_all] using hvec_all)
      exact this i (Finset.mem_univ i)
    | @step S st a rst hacc ha_S ha_pos hrest ih =>
      intro hc_out hvec hsum
      have ha_not_rst : a ∉ rst.map Prod.snd := fun h =>
        (Finset.notMem_erase a S) (hrest.deleted_properties.2.1 a h)
      have ha_not_st : a ∉ st := fun h =>
        (Finset.notMem_erase a S) (hrest.deleted_properties.2.2 a h).1
      have hnd_step : (S, a) ∉ rst.toFinset := fun h => by
        rw [List.mem_toFinset] at h
        exact ha_not_rst (List.mem_map_of_mem (f := Prod.snd) h)
      have hsub_st : st ⊆ S.erase a := fun x hx => (hrest.deleted_properties.2.2 x hx).1
      have hsub_rst : ∀ p ∈ rst, p.1 ⊆ S.erase a := by
        have hsub_f : ∀ {T st' : Finset (Fin (n + 1))}
            {l : List (Finset (Fin (n + 1)) × Fin (n + 1))},
            IsValidFlag acc β T st' l → ∀ p ∈ l, p.1 ⊆ T := by
          intro T st' l hl
          induction hl with
          | stop _ => intro _ h; simp at h
          | @step T' _ a' _ _ _ _ _ ih' =>
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact Finset.Subset.refl _
            · exact (ih' p hmem).trans (Finset.erase_subset _ _)
        exact hsub_f hrest
      let w : Fin (n + 1) → ℝ := fun x =>
        (if x ∈ st then c x else 0) +
        (∑ p ∈ ((S, a) :: rst).toFinset, c p.2 * β p.1 x)
      have hw_sum : ∑ x : Fin (n + 1), w x = 0 := by
        dsimp only [w]
        rw [Finset.sum_add_distrib]
        have h1 : ∑ x : Fin (n + 1), (if x ∈ st then c x else 0) = ∑ x ∈ st, c x := by
          simp [Finset.sum_ite_mem]
        have h2 : ∑ x : Fin (n + 1), ∑ p ∈ ((S, a) :: rst).toFinset, c p.2 * β p.1 x =
            ∑ p ∈ ((S, a) :: rst).toFinset, c p.2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [← Finset.mul_sum]
          have hp_acc : acc p.1 := by
            have hvalid_acc : ∀ {T st' : Finset (Fin (n + 1))}
                {l : List (Finset (Fin (n + 1)) × Fin (n + 1))},
                IsValidFlag acc β T st' l → ∀ q ∈ l, acc q.1 := by
              intro T st' l hl
              induction hl with
              | stop _ => intro _ h; simp at h
              | step ha' _ _ _ ih' =>
                intro q hq
                rcases List.mem_cons.mp hq with rfl | hm
                · exact ha'
                · exact ih' q hm
            exact hvalid_acc (IsValidFlag.step hacc ha_S ha_pos hrest) p (List.mem_toFinset.mp hp)
          rw [hβ_sum p.1 hp_acc, mul_one]
        rw [h1, h2]; exact hsum
      have hw_vec : ∑ x : Fin (n + 1), w x • v x = 0 := by
        dsimp only [w]
        simp_rw [add_smul, Finset.sum_add_distrib]
        have h1 : ∑ x : Fin (n + 1), (if x ∈ st then c x else 0) • v x = ∑ x ∈ st, c x • v x := by
          simp_rw [ite_smul, zero_smul]; simp [Finset.sum_ite_mem]
        have h2 : ∑ x : Fin (n + 1), (∑ p ∈ ((S, a) :: rst).toFinset, c p.2 * β p.1 x) • v x =
            ∑ p ∈ ((S, a) :: rst).toFinset, c p.2 • faceFoot v β p.1 := by
          simp_rw [Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [faceFoot]; rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun x _ => by rw [smul_smul]
        rw [h1, h2]; exact hvec
      have hw_zero : ∀ x : Fin (n + 1), w x = 0 := by
        have := (affineIndependent_iff.mp hv) Finset.univ w hw_sum (by
          simpa [Finset.weightedVSubOfPoint_apply, hw_sum] using hw_vec)
        exact fun x => this x (Finset.mem_univ x)
      have hwa : w a = c a * β S a := by
        dsimp only [w]
        rw [if_neg ha_not_st, zero_add]
        rw [List.toFinset_cons, Finset.sum_insert hnd_step]
        have hrest_zero : ∑ p ∈ rst.toFinset, c p.2 * β p.1 a = 0 :=
          Finset.sum_eq_zero fun p hp => by
            have ha_not_p : a ∉ p.1 := fun h =>
              (Finset.notMem_erase a S) (hsub_rst p (List.mem_toFinset.mp hp) h)
            rw [hβ_zero p.1 a ha_not_p, mul_zero]
        rw [hrest_zero, add_zero]
      have hca_zero : c a = 0 := (mul_eq_zero.mp (hwa ▸ hw_zero a)).resolve_right ha_pos.ne'
      have hc_out_er : ∀ x ∉ S.erase a, c x = 0 := by
        intro x hx
        by_cases hxa : x = a
        · exact hxa ▸ hca_zero
        · exact hc_out x fun hS => hx (Finset.mem_erase.mpr ⟨hxa, hS⟩)
      have hvec_er : (∑ x ∈ st, c x • v x) + (∑ p ∈ rst.toFinset, c p.2 • faceFoot v β p.1) = 0 := by
        rw [List.toFinset_cons, Finset.sum_insert hnd_step, hca_zero, zero_smul, zero_add] at hvec
        exact hvec
      have hsum_er : (∑ x ∈ st, c x) + (∑ p ∈ rst.toFinset, c p.2) = 0 := by
        rw [List.toFinset_cons, Finset.sum_insert hnd_step, hca_zero, zero_add] at hsum
        exact hsum
      intro i hi
      by_cases hia : i = a
      · exact hia ▸ hca_zero
      · exact ih hc_out_er hvec_er hsum_er i (Finset.mem_erase.mpr ⟨hia, hi⟩)
  have hpart : ∀ i : Fin (n + 1), i ∈ stop ∨ i ∈ steps.map Prod.snd := by
    intro i
    have haux_p : ∀ {S st : Finset (Fin (n + 1))}
        {stps : List (Finset (Fin (n + 1)) × Fin (n + 1))},
        IsValidFlag acc β S st stps → ∀ y ∈ S, y ∈ st ∨ y ∈ stps.map Prod.snd := by
      intro S st stps hv
      induction hv with
      | stop _ => intro y hy; exact Or.inl hy
      | @step _ _ a _ _ _ _ _ ih =>
        intro y hy
        by_cases hya : y = a
        · exact Or.inr (by simp [hya])
        · rcases ih y (Finset.mem_erase.mpr ⟨hya, hy⟩) with hs | hr
          · exact Or.inl hs
          · exact Or.inr (List.mem_cons_of_mem _ hr)
    exact haux_p hvalid i (Finset.mem_univ i)
  have hdisj : Disjoint stop (steps.map Prod.snd).toFinset := by
    rw [Finset.disjoint_left]
    intro i hi hmap
    exact (hvalid.deleted_properties.2.2 i hi).2 (List.mem_toFinset.mp hmap)
  have hmap_eq : (steps.map Prod.snd).toFinset = steps.toFinset.image Prod.snd := by
    ext i; simp [List.mem_toFinset, Finset.mem_image]
  have hsnd_inj : Set.InjOn Prod.snd (steps.toFinset : Set (Finset (Fin (n + 1)) × Fin (n + 1))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := List.mem_toFinset.mp hp₁
    have h2 := List.mem_toFinset.mp hp₂
    have hnd := hvalid.deleted_properties.1
    have huniq : ∀ (l : List (Finset (Fin (n + 1)) × Fin (n + 1))),
        (l.map Prod.snd).Nodup → p₁ ∈ l → p₂ ∈ l → p₁.2 = p₂.2 → p₁ = p₂ := by
      intro l
      induction l with
      | nil => intro _ hm; exact absurd hm List.not_mem_nil
      | cons hd tl ih =>
        intro hnd' hm₁ hm₂ h
        rw [List.map_cons, List.nodup_cons] at hnd'
        rcases List.mem_cons.mp hm₁ with rfl | ht₁ <;> rcases List.mem_cons.mp hm₂ with rfl | ht₂
        · rfl
        · exact absurd (h ▸ List.mem_map_of_mem (f := Prod.snd) ht₂) hnd'.1
        · exact absurd (h.symm ▸ List.mem_map_of_mem (f := Prod.snd) ht₁) hnd'.1
        · exact ih hnd'.2 ht₁ ht₂ h
    exact huniq steps hnd h1 h2 heq
  have huniv_eq : (Finset.univ : Finset (Fin (n + 1))) = stop ∪ steps.toFinset.image Prod.snd := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, List.mem_toFinset, true_iff]
    rcases hpart i with h | h
    · exact Or.inl h
    · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp h
      exact Or.inr ⟨p, hp, hpeq⟩
  have hdisj' : Disjoint stop (steps.toFinset.image Prod.snd) := by rwa [← hmap_eq]
  have hsum_split : (∑ i ∈ stop, c i) + (∑ p ∈ steps.toFinset, c p.2) = 0 := by
    calc (∑ i ∈ stop, c i) + (∑ p ∈ steps.toFinset, c p.2)
        = (∑ i ∈ stop, c i) + (∑ i ∈ steps.toFinset.image Prod.snd, c i) := by
            rw [Finset.sum_image hsnd_inj]
      _ = ∑ i ∈ stop ∪ steps.toFinset.image Prod.snd, c i := (Finset.sum_union hdisj').symm
      _ = ∑ i : Fin (n + 1), c i := by rw [← huniv_eq]
      _ = 0 := hc_sum
  have hvec_split : (∑ i ∈ stop, c i • v i) + (∑ p ∈ steps.toFinset, c p.2 • faceFoot v β p.1) = 0 := by
    calc (∑ i ∈ stop, c i • v i) + (∑ p ∈ steps.toFinset, c p.2 • faceFoot v β p.1)
        = (∑ i ∈ stop, c i • flagVertexMap v β steps i) +
          (∑ p ∈ steps.toFinset, c p.2 • flagVertexMap v β steps p.2) := by
            congr 1
            · exact Finset.sum_congr rfl fun i hi => by rw [flagVertexMap_of_mem_stop v β hvalid hi]
            · exact Finset.sum_congr rfl fun p hp => by
                rw [flagVertexMap_of_step v β hvalid (List.mem_toFinset.mp hp)]
      _ = (∑ i ∈ stop, c i • flagVertexMap v β steps i) +
          (∑ i ∈ steps.toFinset.image Prod.snd, c i • flagVertexMap v β steps i) := by
            rw [Finset.sum_image hsnd_inj]
      _ = ∑ i ∈ stop ∪ steps.toFinset.image Prod.snd, c i • flagVertexMap v β steps i :=
            (Finset.sum_union hdisj').symm
      _ = ∑ i : Fin (n + 1), c i • flagVertexMap v β steps i := by rw [← huniv_eq]
      _ = 0 := hc_vec
  exact fun i => haux hvalid (fun x hx => absurd (Finset.mem_univ x) hx) hvec_split hsum_split i (Finset.mem_univ i)
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
def HasRelOrthoDissection {d m : ℕ} (S : Set (E d)) : Prop :=
  ∃ (k : ℕ) (w : Fin k → Fin (m + 1) → E d),
    (∀ i, IsOrthoschemeIn m (convexHull ℝ (Set.range (w i)))) ∧
    (∀ i, AffineIndependent ℝ (w i)) ∧
    (⋃ i, convexHull ℝ (Set.range (w i))) = S ∧
    ∀ i j, i ≠ j →
      Disjoint (intrinsicInterior ℝ (convexHull ℝ (Set.range (w i))))
               (intrinsicInterior ℝ (convexHull ℝ (Set.range (w j))))
set_option maxHeartbeats 5000000 in
lemma foot_step_orth {d n : ℕ} (v : Fin (n + 1) → E d)
    (x : E d)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    {F₁ F₂ : Finset (Fin (n + 1))} (hsub : F₂ ⊆ F₁)
    (horth₁ : ∀ a ∈ F₁, ∀ b ∈ F₁, ⟪x - faceFoot v β F₁, v a - v b⟫ = 0)
    (horth₂ : ∀ a ∈ F₂, ∀ b ∈ F₂, ⟪x - faceFoot v β F₂, v a - v b⟫ = 0)
    {a b : Fin (n + 1)} (ha : a ∈ F₂) (hb : b ∈ F₂) :
    ⟪faceFoot v β F₁ - faceFoot v β F₂, v a - v b⟫ = 0 := by
  have heq : faceFoot v β F₁ - faceFoot v β F₂ =
      (x - faceFoot v β F₂) - (x - faceFoot v β F₁) := by abel
  rw [heq, inner_sub_left, horth₂ a ha b hb, horth₁ a (hsub ha) b (hsub hb), sub_self]
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma isOrthoschemeIn_of_ortho_steps' {d m : ℕ} (w : Fin (m + 1) → E d)
    (hne : ∀ i : Fin m, w i.succ - w i.castSucc ≠ 0)
    (horth : ∀ i j : Fin m, i ≠ j →
      ⟪w i.succ - w i.castSucc, w j.succ - w j.castSucc⟫ = 0) :
    IsOrthoschemeIn m (convexHull ℝ (Set.range w)) :=
  ⟨w, hne, horth, rfl⟩
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma intrinsicInterior_subset_of_affineSpan_eq {d : ℕ} {S T : Set (E d)}
    (hsub : S ⊆ T) (hspan : affineSpan ℝ S = affineSpan ℝ T) :
    intrinsicInterior ℝ S ⊆ intrinsicInterior ℝ T := by
  intro x hx
  rw [mem_intrinsicInterior] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨U, hUsub, hUopen, hyU⟩ := mem_interior.mp hy
  rw [isOpen_induced_iff] at hUopen
  obtain ⟨V, hVopen, hVeq⟩ := hUopen
  refine ⟨⟨y.val, hspan ▸ y.property⟩, mem_interior.mpr ?_, rfl⟩
  refine ⟨Subtype.val ⁻¹' V, ?_, hVopen.preimage continuous_subtype_val, ?_⟩
  · intro z hz
    have hzS : (⟨z.val, hspan.symm ▸ z.property⟩ : affineSpan ℝ S) ∈ U := by
      rw [← hVeq]; exact hz
    exact hsub (hUsub hzS)
  · have : y ∈ Subtype.val ⁻¹' V := by rwa [hVeq]
    exact this
set_option maxHeartbeats 5000000 in
lemma mem_convexHull_range_iff_weights {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (v : Fin (n + 1) → V) {x : V} :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : Fin (n + 1) → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∑ i : Fin (n + 1), w i = 1) ∧ ∑ i : Fin (n + 1), w i • v i = x := by
  constructor
  · intro hx
    obtain ⟨ι, _hfin, c, z, hc_nn, hc_sum, hz_mem, rfl⟩ := (mem_convexHull_iff_exists_fintype).mp hx
    let idx : ι → Fin (n + 1) := fun j => (hz_mem j).choose
    have hidx : ∀ j, v (idx j) = z j := fun j => (hz_mem j).choose_spec
    let w : Fin (n + 1) → ℝ := fun i => ∑ j : ι, if idx j = i then c j else 0
    refine ⟨w, fun i => Finset.sum_nonneg fun j _ => by split_ifs; exact hc_nn j; exact le_rfl, ?_, ?_⟩
    · dsimp only [w]; rw [Finset.sum_comm]
      calc ∑ j : ι, ∑ i : Fin (n + 1), (if idx j = i then c j else 0)
          = ∑ j : ι, c j := Finset.sum_congr rfl fun j _ => by simp
        _ = 1 := hc_sum
    · dsimp only [w]
      calc ∑ i : Fin (n + 1), (∑ j : ι, if idx j = i then c j else 0) • v i
          = ∑ i : Fin (n + 1), ∑ j : ι, (if idx j = i then c j else 0) • v i :=
              Finset.sum_congr rfl fun i _ => Finset.sum_smul
        _ = ∑ j : ι, ∑ i : Fin (n + 1), (if idx j = i then c j else 0) • v i := Finset.sum_comm
        _ = ∑ j : ι, c j • v (idx j) := Finset.sum_congr rfl fun j _ => by simp [ite_smul]
        _ = ∑ j : ι, c j • z j := Finset.sum_congr rfl fun j _ => by rw [hidx j]
  · rintro ⟨w, hw_nn, hw_sum, rfl⟩
    have := Finset.centerMass_mem_convexHull (Finset.univ : Finset (Fin (n + 1))) (w := w) (z := v)
      (fun i _ => hw_nn i) (by rw [hw_sum]; exact zero_lt_one)
      (fun i _ => Set.mem_range_self i)
    simpa [Finset.centerMass, hw_sum] using this
set_option maxHeartbeats 5000000 in
lemma mem_intrinsicInterior_simplex_pos {d m : ℕ} {w : Fin (m + 1) → E d}
    (hw : AffineIndependent ℝ w) {x : E d}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range w))) :
    ∃ α : Fin (m + 1) → ℝ,
      (∀ i, 0 < α i) ∧ (∑ i : Fin (m + 1), α i = 1) ∧ ∑ i : Fin (m + 1), α i • w i = x := by
  have hx_hull : x ∈ convexHull ℝ (Set.range w) := intrinsicInterior_subset hx
  obtain ⟨α, hα_nn, hα_sum, hα_eq⟩ := (mem_convexHull_range_iff_weights w).mp hx_hull
  refine ⟨α, ?_, hα_sum, hα_eq⟩
  intro i₀
  by_contra hnotpos
  have hα0 : α i₀ = 0 := le_antisymm (le_of_not_gt hnotpos) (hα_nn i₀)
  rw [mem_intrinsicInterior] at hx
  obtain ⟨y, hy_int, hy_eq⟩ := hx
  obtain ⟨U, hUsub, hUopen, hyU⟩ := mem_interior.mp hy_int
  have hwy : w i₀ ∈ affineSpan ℝ (convexHull ℝ (Set.range w)) :=
    subset_affineSpan ℝ _ (subset_convexHull ℝ _ (Set.mem_range_self i₀))
  let γ : ℝ → affineSpan ℝ (convexHull ℝ (Set.range w)) := fun t =>
    ⟨(1 + t) • x - t • w i₀, by
      have h1 : x = y.val := hy_eq.symm
      rw [h1]
      have hlin : (1 + t) • y.val - t • w i₀ = t • (y.val - w i₀) + y.val := by module
      rw [hlin]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ t (AffineSubspace.vsub_mem_direction y.property hwy)) y.property⟩
  have hγ_cont : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  have hγ0 : γ 0 = y := by ext; simp [γ, hy_eq]
  have hmem_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγ_cont.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hUopen.mem_nhds hyU)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hmem_nhds
  let t := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp [t]; linarith
  have hγt_mem : (γ t).val ∈ convexHull ℝ (Set.range w) := hUsub (hδ ht_dist)
  obtain ⟨β, hβ_nn, hβ_sum, hβ_eq⟩ := (mem_convexHull_range_iff_weights w).mp hγt_mem
  let c : Fin (m + 1) → ℝ := fun i => β i - ((1 + t) * α i - if i = i₀ then t else 0)
  have hc_sum : ∑ i : Fin (m + 1), c i = 0 := by
    dsimp only [c]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hβ_sum, hα_sum]
    simp
  have hc_vec : ∑ i : Fin (m + 1), c i • w i = 0 := by
    dsimp only [c]
    simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hβ_eq, hα_eq]
    dsimp [γ]; exact sub_self _
  have hc_zero : ∀ i : Fin (m + 1), c i = 0 := fun i =>
    (affineIndependent_iff.mp hw) Finset.univ c hc_sum
      (by simpa [Finset.weightedVSubOfPoint_apply, hc_sum] using hc_vec) i (Finset.mem_univ i)
  have hβi₀ : β i₀ = -t := by
    have := hc_zero i₀; dsimp only [c] at this
    rw [hα0] at this; simp at this; linarith
  linarith [hβ_nn i₀]
set_option maxHeartbeats 5000000 in
lemma partial_coning_flag_disjoint_int {d n : ℕ}
    {v : Fin (n + 1) → E d} (hv : AffineIndependent ℝ v)
    (acc : Finset (Fin (n + 1)) → Prop)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (hβ_nonneg : ∀ F, acc F → ∀ i ∈ F, 0 ≤ β F i)
    (hβ_zero : ∀ F, ∀ i ∉ F, β F i = 0)
    (hβ_sum : ∀ F, acc F → ∑ i : Fin (n + 1), β F i = 1)
    {stop₁ stop₂ : Finset (Fin (n + 1))}
    {steps₁ steps₂ : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (h₁ : IsValidFlag acc β Finset.univ stop₁ steps₁)
    (h₂ : IsValidFlag acc β Finset.univ stop₂ steps₂)
    (hcover_del₁ : ∀ i : Fin (n + 1), i ∉ stop₁ → i ∈ steps₁.map Prod.snd)
    (hcover_del₂ : ∀ i : Fin (n + 1), i ∉ stop₂ → i ∈ steps₂.map Prod.snd)
    (hne : (stop₁, steps₁) ≠ (stop₂, steps₂)) :
    Disjoint
      (intrinsicInterior ℝ (convexHull ℝ (Set.range (flagVertexMap v β steps₁))))
      (intrinsicInterior ℝ (convexHull ℝ (Set.range (flagVertexMap v β steps₂)))) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have haff₁ : AffineIndependent ℝ (flagVertexMap v β steps₁) :=
    affineIndependent_flagVertexMap hv hβ_zero hβ_sum h₁
  have haff₂ : AffineIndependent ℝ (flagVertexMap v β steps₂) :=
    affineIndependent_flagVertexMap hv hβ_zero hβ_sum h₂
  obtain ⟨α₁, hα₁_pos, hα₁_sum, hα₁_eq⟩ := mem_intrinsicInterior_simplex_pos haff₁ hx₁
  obtain ⟨α₂, hα₂_pos, hα₂_sum, hα₂_eq⟩ := mem_intrinsicInterior_simplex_pos haff₂ hx₂
  have hsplit : ∀ {stop : Finset (Fin (n + 1))}
      {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
      (hvflag : IsValidFlag acc β Finset.univ stop steps)
      (hcover_del : ∀ i : Fin (n + 1), i ∉ stop → i ∈ steps.map Prod.snd)
      (α : Fin (n + 1) → ℝ) (hα_pos : ∀ i, 0 < α i) (hα_sum : ∑ i, α i = 1),
      ∃ (t : Fin steps.length → ℝ) (s : Fin (n + 1) → ℝ),
        (∀ r, 0 < t r) ∧
        (∀ i ∈ stop, 0 < s i) ∧ (∀ i ∉ stop, s i = 0) ∧
        (∑ r, t r) + (∑ i, s i) = 1 ∧
        (∑ r : Fin steps.length, t r • faceFoot v β (steps.get r).1) + ∑ i, s i • v i =
          ∑ i : Fin (n + 1), α i • flagVertexMap v β steps i := by
    intro stop steps hvflag hcover_del α hα_pos hα_sum
    have hdel := hvflag.deleted_properties
    let t : Fin steps.length → ℝ := fun r => α (steps.get r).2
    let s : Fin (n + 1) → ℝ := fun i => if i ∈ stop then α i else 0
    have hmem_del : ∀ i : Fin (n + 1),
        i ∈ stop ∨ ∃ r : Fin steps.length, (steps.get r).2 = i := by
      intro i
      by_cases hi : i ∈ stop
      · exact Or.inl hi
      · right
        obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp (hcover_del i hi)
        obtain ⟨r, hr⟩ := List.mem_iff_get.mp hp
        exact ⟨r, by rw [hr, hpeq]⟩
    have hdisj : ∀ r : Fin steps.length, (steps.get r).2 ∉ stop := fun r hr =>
      (hdel.2.2 _ hr).2 (List.mem_map.mpr ⟨steps.get r, List.get_mem _ _, rfl⟩)
    have hnodup : Function.Injective (fun r : Fin steps.length => (steps.get r).2) := by
      intro r₁ r₂ heq
      have hnd : (steps.map Prod.snd).Nodup := hdel.1
      have hget : ∀ r : Fin steps.length,
          (steps.map Prod.snd).get (r.cast (by simp)) = (steps.get r).2 := fun r => by simp
      have hcast : (steps.map Prod.snd).get (r₁.cast (by simp)) =
          (steps.map Prod.snd).get (r₂.cast (by simp)) := by
        rw [hget r₁, hget r₂]; exact heq
      have hfin := hnd.get_inj_iff.mp hcast
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    refine ⟨t, s, fun r => hα_pos _, fun i hi => by simp [s, hi, hα_pos i],
      fun i hi => by simp [s, hi], ?_, ?_⟩
    · have hsum_split : ∑ i : Fin (n + 1), α i =
          (∑ r : Fin steps.length, α (steps.get r).2) + ∑ i ∈ stop, α i := by
        rw [← Finset.sum_image (f := α) (s := Finset.univ) (g := fun r : Fin steps.length => (steps.get r).2)
              (fun a _ b _ h => hnodup h),
            ← Finset.sum_union (by
              rw [Finset.disjoint_left]
              intro x hx₁ hx₂
              obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx₁
              exact hdisj r hx₂)]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
        exact (hmem_del i).symm
      have hs_sum : ∑ i : Fin (n + 1), s i = ∑ i ∈ stop, α i := by
        dsimp [s]; simp [Finset.sum_ite_mem]
      change (∑ r : Fin steps.length, α (steps.get r).2) + ∑ i, s i = 1
      linarith
    · have hvec_split : ∑ i : Fin (n + 1), α i • flagVertexMap v β steps i =
          (∑ r : Fin steps.length, α (steps.get r).2 • flagVertexMap v β steps (steps.get r).2) +
          ∑ i ∈ stop, α i • flagVertexMap v β steps i := by
        rw [← Finset.sum_image (f := fun i => α i • flagVertexMap v β steps i)
              (s := Finset.univ) (g := fun r : Fin steps.length => (steps.get r).2)
              (fun a _ b _ h => hnodup h),
            ← Finset.sum_union (by
              rw [Finset.disjoint_left]
              intro x hx₁ hx₂
              obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx₁
              exact hdisj r hx₂)]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
        exact (hmem_del i).symm
      rw [hvec_split]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        have hval := flagVertexMap_of_step v β hvflag (List.get_mem steps r)
        rw [hval]
      · have hs_vec : ∑ i : Fin (n + 1), s i • v i = ∑ i ∈ stop, α i • v i := by
          dsimp [s]; simp [ite_smul, Finset.sum_ite_mem]
        rw [hs_vec]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [flagVertexMap_of_mem_stop v β hvflag hi]
  obtain ⟨t₁, s₁, ht₁, hs₁_pos, hs₁_out, hsum₁, heq₁⟩ := hsplit h₁ hcover_del₁ α₁ hα₁_pos hα₁_sum
  obtain ⟨t₂, s₂, ht₂, hs₂_pos, hs₂_out, hsum₂, heq₂⟩ := hsplit h₂ hcover_del₂ α₂ hα₂_pos hα₂_sum
  have hsame := partial_coning_disjoint_aux hv acc β hβ_nonneg hβ_zero hβ_sum h₁ h₂
    ht₁ hs₁_pos hs₁_out ht₂ hs₂_pos hs₂_out hsum₁ hsum₂ (by rw [heq₁, heq₂, hα₁_eq, hα₂_eq])
  exact hne (Prod.ext hsame.2 hsame.1)
set_option maxHeartbeats 5000000 in
lemma hasRelOrthoDissection_of_cover_disjoint {d m ι : ℕ} {S : Set (E d)}
    (P : Fin ι → Set (E d))
    (hdim : ∀ a, Module.finrank ℝ (affineSpan ℝ (P a)).direction = m)
    (hcov : ⋃ a, P a = S)
    (hdisj : ∀ a b, a ≠ b → Disjoint (intrinsicInterior ℝ (P a)) (intrinsicInterior ℝ (P b)))
    (hdis : ∀ a, HasRelOrthoDissection (m := m) (P a)) :
    HasRelOrthoDissection (m := m) S := by
  choose k T hT_ortho hT_aff hT_cov hT_disj using hdis
  let idx := Σ a : Fin ι, Fin (k a)
  let e : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
  have hspan_eq : ∀ a b, affineSpan ℝ (convexHull ℝ (Set.range (T a b))) = affineSpan ℝ (P a) := by
    intro a b
    have hsub : convexHull ℝ (Set.range (T a b)) ⊆ P a := by
      rw [← hT_cov a]
      exact Set.subset_iUnion (fun i => convexHull ℝ (Set.range (T a i))) b
    have hle := affineSpan_mono ℝ hsub
    have hfin₁ : Module.finrank ℝ (affineSpan ℝ (convexHull ℝ (Set.range (T a b)))).direction = m := by
      rw [affineSpan_convexHull, direction_affineSpan]
      have hcard := (hT_aff a b).finrank_vectorSpan (Fintype.card_fin (m + 1))
      simpa using hcard
    have hdir_le : (affineSpan ℝ (convexHull ℝ (Set.range (T a b)))).direction ≤
        (affineSpan ℝ (P a)).direction :=
      AffineSubspace.direction_le hle
    have hdir_eq : (affineSpan ℝ (convexHull ℝ (Set.range (T a b)))).direction =
        (affineSpan ℝ (P a)).direction :=
      Submodule.eq_of_le_of_finrank_eq hdir_le (by rw [hfin₁, hdim a])
    have hne_T : (convexHull ℝ (Set.range (T a b))).Nonempty :=
      ⟨T a b 0, subset_convexHull ℝ _ (Set.mem_range_self 0)⟩
    obtain ⟨x₀, hx₀⟩ := hne_T
    exact AffineSubspace.ext_of_direction_eq hdir_eq
      ⟨x₀, subset_affineSpan ℝ _ hx₀, subset_affineSpan ℝ _ (hsub hx₀)⟩
  refine ⟨Fintype.card idx, fun j => T (e j).1 (e j).2,
    fun j => hT_ortho _ _, fun j => hT_aff _ _, ?_, ?_⟩
  · ext x; constructor
    · rintro ⟨_, ⟨j, rfl⟩, hx⟩
      rw [← hcov]
      exact Set.mem_iUnion.mpr ⟨(e j).1, hT_cov _ ▸ Set.mem_iUnion.mpr ⟨(e j).2, hx⟩⟩
    · intro hx
      rw [← hcov] at hx
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
      rw [← hT_cov a] at ha
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp ha
      refine Set.mem_iUnion.mpr ⟨e.symm ⟨a, b⟩, ?_⟩
      change x ∈ convexHull ℝ (Set.range (T (e (e.symm ⟨a, b⟩)).1 (e (e.symm ⟨a, b⟩)).2))
      rw [e.apply_symm_apply]; exact hb
  · intro j₁ j₂ hne
    have hne' : e j₁ ≠ e j₂ := fun h => hne (e.injective h)
    by_cases ha : (e j₁).1 = (e j₂).1
    · rcases he₁ : e j₁ with ⟨a₁, b₁⟩
      rcases he₂ : e j₂ with ⟨a₂, b₂⟩
      rw [he₁, he₂] at ha hne'
      dsimp at ha; subst ha
      have hb : b₁ ≠ b₂ := fun h => hne' (by subst h; rfl)
      change Disjoint
        (intrinsicInterior ℝ (convexHull ℝ (Set.range (T (e j₁).1 (e j₁).2))))
        (intrinsicInterior ℝ (convexHull ℝ (Set.range (T (e j₂).1 (e j₂).2))))
      rw [he₁, he₂]
      exact hT_disj a₁ b₁ b₂ hb
    · have hsub₁ : convexHull ℝ (Set.range (T (e j₁).1 (e j₁).2)) ⊆ P (e j₁).1 := by
        rw [← hT_cov (e j₁).1]
        exact Set.subset_iUnion (fun i => convexHull ℝ (Set.range (T (e j₁).1 i))) (e j₁).2
      have hsub₂ : convexHull ℝ (Set.range (T (e j₂).1 (e j₂).2)) ⊆ P (e j₂).1 := by
        rw [← hT_cov (e j₂).1]
        exact Set.subset_iUnion (fun i => convexHull ℝ (Set.range (T (e j₂).1 i))) (e j₂).2
      exact (hdisj _ _ ha).mono
        (intrinsicInterior_subset_of_affineSpan_eq hsub₁ (hspan_eq _ _))
        (intrinsicInterior_subset_of_affineSpan_eq hsub₂ (hspan_eq _ _))
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma isValidFlag_cover_del_aux {n : ℕ}
    {acc : Finset (Fin (n + 1)) → Prop}
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    {S stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hv : IsValidFlag acc β S stop steps) :
    ∀ i ∈ S, i ∉ stop → i ∈ steps.map Prod.snd := by
  induction hv with
  | stop _ =>
    intro i hi hnot; exact (hnot hi).elim
  | @step S stop a rest _ ha_mem _ hrest ih =>
    intro i hi hnot
    by_cases hia : i = a
    · subst hia; simp
    · simp [ih i (Finset.mem_erase.mpr ⟨hia, hi⟩) hnot]
set_option maxHeartbeats 5000000 in
lemma isValidFlag_cover_del {n : ℕ}
    {acc : Finset (Fin (n + 1)) → Prop}
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    {stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hv : IsValidFlag acc β Finset.univ stop steps) :
    ∀ i : Fin (n + 1), i ∉ stop → i ∈ steps.map Prod.snd :=
  fun i hi => isValidFlag_cover_del_aux hv i (Finset.mem_univ i) hi
set_option maxHeartbeats 5000000 in
lemma hasRelOrthoDissection_of_partial_coning {d n : ℕ}
    {v : Fin (n + 1) → E d} (hv : AffineIndependent ℝ v)
    (acc : Finset (Fin (n + 1)) → Prop)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (hβ_nonneg : ∀ F, acc F → ∀ i ∈ F, 0 ≤ β F i)
    (hβ_zero : ∀ F, ∀ i ∉ F, β F i = 0)
    (hβ_sum : ∀ F, acc F → ∑ i : Fin (n + 1), β F i = 1)
    {ι : ℕ}
    (flags : Fin ι → Finset (Fin (n + 1)) × List (Finset (Fin (n + 1)) × Fin (n + 1)))
    (hvalid : ∀ a, IsValidFlag acc β Finset.univ (flags a).1 (flags a).2)
    (hinj : Function.Injective flags)
    (hcomplete : ∀ stop steps, IsValidFlag acc β Finset.univ stop steps → ∃ a, flags a = (stop, steps))
    (hdis : ∀ a, HasRelOrthoDissection (m := n)
      (convexHull ℝ (Set.range (flagVertexMap v β (flags a).2)))) :
    HasRelOrthoDissection (m := n) (convexHull ℝ (Set.range v)) := by
  let P : Fin ι → Set (E d) := fun a => convexHull ℝ (Set.range (flagVertexMap v β (flags a).2))
  have hsub_all : ∀ a, P a ⊆ convexHull ℝ (Set.range v) := by
    intro a
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨i, rfl⟩
    have hmem_range := range_flagVertexMap_eq v β (hvalid a)
    have : flagVertexMap v β (flags a).2 i ∈ flagVertices v β (flags a).1 (flags a).2 := by
      rw [← hmem_range]; exact Set.mem_range_self i
    rcases this with ⟨j, _, hj⟩ | hstep
    · rw [← hj]; exact subset_convexHull ℝ _ (Set.mem_range_self j)
    · obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp hstep
      rw [← hp_eq]
      have hacc : acc p.1 := by
        have hstep_acc : ∀ {S stop steps}, IsValidFlag acc β S stop steps →
            ∀ q ∈ steps, acc q.1 := by
          intro S stop steps hv'
          induction hv' with
          | stop _ => intro q hq; cases hq
          | step hacc _ _ _ ih =>
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hr
            · exact hacc
            · exact ih q hr
        exact hstep_acc (hvalid a) p hp
      have := Finset.centerMass_mem_convexHull (Finset.univ : Finset (Fin (n + 1))) (w := β p.1) (z := v)
        (fun i _ => by
          by_cases hi : i ∈ p.1
          · exact hβ_nonneg p.1 hacc i hi
          · rw [hβ_zero p.1 i hi])
        (by rw [hβ_sum p.1 hacc]; exact zero_lt_one)
        (fun i _ => Set.mem_range_self i)
      simpa [Finset.centerMass, hβ_sum p.1 hacc, faceFoot] using this
  have hdim : ∀ a, Module.finrank ℝ (affineSpan ℝ (P a)).direction = n := by
    intro a
    have haff : AffineIndependent ℝ (flagVertexMap v β (flags a).2) :=
      affineIndependent_flagVertexMap hv hβ_zero hβ_sum (hvalid a)
    rw [show P a = convexHull ℝ (Set.range (flagVertexMap v β (flags a).2)) from rfl,
      affineSpan_convexHull, direction_affineSpan]
    simpa using haff.finrank_vectorSpan (Fintype.card_fin (n + 1))
  have hcov : ⋃ a, P a = convexHull ℝ (Set.range v) := by
    ext x; constructor
    · rintro ⟨_, ⟨a, rfl⟩, hx⟩; exact hsub_all a hx
    · intro hx
      obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := (mem_convexHull_range_iff_weights v).mp hx
      obtain ⟨stop, steps, t, s, hvf, ht_nn, hs_nn, hs_out, hts_sum, hxe⟩ :=
        partial_coning_cover_aux v acc β hβ_nonneg hβ_zero hβ_sum
          (Finset.univ : Finset (Fin (n + 1))).card Finset.univ w rfl
          (fun i _ => hw_nn i) (fun i hi => (hi (Finset.mem_univ i)).elim) hw_sum
      obtain ⟨a, ha⟩ := hcomplete stop steps hvf
      refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      change x ∈ convexHull ℝ (Set.range (flagVertexMap v β (flags a).2))
      rw [ha, ← hw_eq, hxe]
      let c : Fin steps.length ⊕ Fin (n + 1) → ℝ := Sum.elim t s
      let z : Fin steps.length ⊕ Fin (n + 1) → E d :=
        Sum.elim (fun r => faceFoot v β (steps.get r).1) v
      have hc_nn : ∀ q, 0 ≤ c q := fun q => by
        cases q with
        | inl r => exact ht_nn r
        | inr i =>
          dsimp [c]
          by_cases hi : i ∈ stop
          · exact hs_nn i hi
          · rw [hs_out i hi]
      have hc_sum : ∑ q, c q = 1 := by
        rw [Fintype.sum_sum_type]; exact hts_sum
      have hz_mem : ∀ q, c q ≠ 0 → z q ∈ convexHull ℝ (Set.range (flagVertexMap v β steps)) := by
        intro q hq
        refine subset_convexHull ℝ _ ?_
        cases q with
        | inl r =>
          exact ⟨(steps.get r).2, flagVertexMap_of_step v β hvf (List.get_mem steps r)⟩
        | inr i =>
          have hi : i ∈ stop := by
            by_contra hnot; exact hq (hs_out i hnot)
          exact ⟨i, flagVertexMap_of_mem_stop v β hvf hi⟩
      let supp : Finset (Fin steps.length ⊕ Fin (n + 1)) := Finset.univ.filter (fun q => c q ≠ 0)
      have hsupp_sum : ∑ q ∈ supp, c q = 1 := by
        rw [Finset.sum_filter]
        calc ∑ q, (if c q ≠ 0 then c q else 0)
            = ∑ q, c q := Finset.sum_congr rfl fun q _ => by
                split_ifs with h; exact rfl; exact (not_not.mp h).symm
          _ = 1 := hc_sum
      have hsupp_vec : ∑ q ∈ supp, c q • z q =
          (∑ r : Fin steps.length, t r • faceFoot v β (steps.get r).1) +
          ∑ i : Fin (n + 1), s i • v i := by
        rw [Finset.sum_filter]
        calc ∑ q, (if c q ≠ 0 then c q • z q else 0)
            = ∑ q, c q • z q := Finset.sum_congr rfl fun q _ => by
                split_ifs with h; exact rfl; rw [not_not.mp h, zero_smul]
          _ = (∑ r : Fin steps.length, t r • faceFoot v β (steps.get r).1) +
              ∑ i : Fin (n + 1), s i • v i := by rw [Fintype.sum_sum_type]; rfl
      have hcm := (convex_convexHull ℝ (Set.range (flagVertexMap v β steps))).centerMass_mem
        (t := supp) (w := c) (z := z)
        (fun q _ => hc_nn q) (by rw [hsupp_sum]; exact zero_lt_one)
        (fun q hq => hz_mem q (Finset.mem_filter.mp hq).2)
      simpa [Finset.centerMass, hsupp_sum, hsupp_vec] using hcm
  have hdisj : ∀ a b, a ≠ b → Disjoint (intrinsicInterior ℝ (P a)) (intrinsicInterior ℝ (P b)) := by
    intro a b hab
    exact partial_coning_flag_disjoint_int hv acc β hβ_nonneg hβ_zero hβ_sum
      (hvalid a) (hvalid b)
      (isValidFlag_cover_del (hvalid a)) (isValidFlag_cover_del (hvalid b))
      (fun heq => hab (hinj heq))
  exact hasRelOrthoDissection_of_cover_disjoint P hdim hcov hdisj hdis
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma finite_isValidFlag {n : ℕ}
    (acc : Finset (Fin (n + 1)) → Prop)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ) :
    {p : Finset (Fin (n + 1)) × List (Finset (Fin (n + 1)) × Fin (n + 1)) |
      IsValidFlag acc β Finset.univ p.1 p.2}.Finite := by
  let α := Finset (Fin (n + 1)) × Fin (n + 1)
  have hsub : {p : Finset (Fin (n + 1)) × List α | IsValidFlag acc β Finset.univ p.1 p.2} ⊆
      (Set.univ : Set (Finset (Fin (n + 1)))) ×ˢ {l : List α | l.length ≤ n + 1} := by
    intro p hp
    refine ⟨Set.mem_univ _, ?_⟩
    have h := (IsValidFlag.length_le_card hp).1
    simpa [Finset.card_univ, Fintype.card_fin] using h
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.prod Set.finite_univ ?_
  have : {l : List α | l.length ≤ n + 1} = ⋃ k ∈ Finset.range (n + 2), {l : List α | l.length = k} := by
    ext l; simp [Nat.lt_succ_iff]
  rw [this]
  refine Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => ?_
  have hbij : {l : List α | l.length = k} = Set.range (fun f : Fin k → α => List.ofFn f) := by
    ext l; constructor
    · intro hl; exact ⟨fun i => l.get (i.cast hl.symm), by
        subst hl; exact List.ofFn_get l⟩
    · rintro ⟨f, rfl⟩; simp
  rw [hbij]
  exact Set.finite_range _
set_option maxHeartbeats 5000000 in
lemma exists_enum_isValidFlag {n : ℕ}
    (acc : Finset (Fin (n + 1)) → Prop)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ) :
    ∃ (ι : ℕ) (flags : Fin ι → Finset (Fin (n + 1)) × List (Finset (Fin (n + 1)) × Fin (n + 1))),
      (∀ a, IsValidFlag acc β Finset.univ (flags a).1 (flags a).2) ∧
      Function.Injective flags ∧
      ∀ stop steps, IsValidFlag acc β Finset.univ stop steps → ∃ a, flags a = (stop, steps) := by
  let S := {p : Finset (Fin (n + 1)) × List (Finset (Fin (n + 1)) × Fin (n + 1)) |
    IsValidFlag acc β Finset.univ p.1 p.2}
  have hfin : S.Finite := finite_isValidFlag acc β
  let _inst : Fintype S := hfin.fintype
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, fun a => (e a).val, fun a => (e a).property, ?_, ?_⟩
  · intro a b hab; exact e.injective (Subtype.ext hab)
  · intro stop steps hv
    refine ⟨e.symm ⟨(stop, steps), hv⟩, ?_⟩
    simp
set_option maxHeartbeats 5000000 in
lemma isValidFlag_steps_nested {n : ℕ}
    {acc : Finset (Fin (n + 1)) → Prop}
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    {S stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hv : IsValidFlag acc β S stop steps) :
    stop ⊆ S ∧
    (∀ p ∈ steps, p.1 ⊆ S ∧ acc p.1 ∧ p.2 ∈ p.1) ∧
    (∀ i j : Fin steps.length, i.val < j.val →
      (steps.get j).1 ⊆ (steps.get i).1 ∧ (steps.get i).2 ∉ (steps.get j).1) := by
  induction hv with
  | stop _ =>
    exact ⟨Finset.Subset.rfl, by simp, fun i => (Fin.elim0 i)⟩
  | @step S stop a rest hacc ha_mem ha_pos hrest ih =>
    obtain ⟨hstop_sub, hstep_mem, hnest⟩ := ih
    have her_sub : S.erase a ⊆ S := Finset.erase_subset a S
    refine ⟨hstop_sub.trans her_sub, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hr
      · exact ⟨Finset.Subset.rfl, hacc, ha_mem⟩
      · obtain ⟨hp1, hp2, hp3⟩ := hstep_mem p hr
        exact ⟨hp1.trans her_sub, hp2, hp3⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j' =>
          have hj_mem : rest.get j' ∈ rest := List.get_mem rest j'
          have hsub_er := (hstep_mem (rest.get j') hj_mem).1
          exact ⟨hsub_er.trans her_sub, fun hmem => Finset.notMem_erase a S (hsub_er hmem)⟩
      | succ i' =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j' =>
          exact hnest i' j' (by simpa using hij)
set_option maxHeartbeats 5000000 in
lemma isValidFlag_chain_suffix_filter {n ℓ : ℕ}
    (C : CellComb n ℓ)
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    (hsupp : ∀ F, C.IsAcceptable F → ∀ u, 0 < β F u ↔ u ∈ C.minSet F)
    {S stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hv : IsValidFlag C.IsAcceptable β S stop steps)
    {γ₀ γ : List (Fin (n + 1))} (hγ₀ : γ₀ ∈ C.L) (hpref : ∃ p, γ₀ = p ++ γ)
    (hγ_sub : ∀ u ∈ γ, u ∈ S) (hpref_out : ∀ p, γ₀ = p ++ γ → ∀ x ∈ p, x ∉ S) :
    ∃ pref, γ = pref ++ γ.filter (fun u => u ∈ stop) := by
  induction hv generalizing γ with
  | stop _ =>
    refine ⟨[], ?_⟩
    simp only [List.nil_append]
    exact (List.filter_eq_self.mpr fun u hu => by simpa using hγ_sub u hu).symm
  | @step S stop a rest hacc ha_mem ha_pos hrest ih =>
    have ha_min : C.isMinIn S a := (C.mem_minSet_iff S a).mp ((hsupp S hacc a).mp ha_pos)
    by_cases haγ : a ∈ γ
    · rcases ha_min with ⟨_, i, _, haΓ⟩ | ⟨γ₁, hγ₁L, hfirst⟩
      · obtain ⟨p, hp⟩ := hpref
        have haγ₀ : a ∈ γ₀ := hp ▸ List.mem_append_right p haγ
        exact (C.L_disjoint_Γ γ₀ hγ₀ i a haγ₀ haΓ).elim
      · have hγ_eq : γ₁ = γ₀ := by
          by_contra hne
          obtain ⟨p, hp⟩ := hpref
          have haγ₀ : a ∈ γ₀ := hp ▸ List.mem_append_right p haγ
          have haγ₁ : a ∈ γ₁ := (CellComb.firstIn_some_mem hfirst).1
          have hpw := C.L_disjoint_chains
          have : List.Disjoint γ₁ γ₀ := by
            have := List.pairwise_iff_get.mp hpw
            obtain ⟨i₁, hi₁⟩ := List.mem_iff_get.mp hγ₁L
            obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.mp hγ₀
            have hne_i : i₁ ≠ i₀ := fun heq => hne (by rw [← hi₁, ← hi₀, heq])
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_i) with hlt | hgt
            · rw [← hi₁, ← hi₀]; exact this i₁ i₀ hlt
            · rw [← hi₁, ← hi₀]; exact (this i₀ i₁ hgt).symm
          exact this haγ₁ haγ₀
        subst hγ_eq
        obtain ⟨p₁, q₁, hdecomp, _, hp₁_out⟩ := CellComb.firstIn_eq_some_index hfirst
        cases γ with
        | nil => exact (List.not_mem_nil haγ).elim
        | cons hd tl =>
          obtain ⟨p₀, hp₀⟩ := hpref
          have hnd := C.L_nodup γ₁ hγ₁L
          have hhd_eq : hd = a := by
            by_contra hne
            have hhd_S : hd ∈ S := hγ_sub hd (List.mem_cons_self ..)
            have hsplit : p₁ ++ a :: q₁ = p₀ ++ hd :: tl := hdecomp.symm.trans hp₀
            have hhd_not_p₁ : hd ∉ p₁ := fun hm => hp₁_out hd hm hhd_S
            have ha_not_p₀ : a ∉ p₀ := fun hm => hpref_out p₀ hp₀ a hm ha_mem
            have hlen_lt : p₀.length < p₁.length := by
              by_contra hge
              push Not at hge
              have := congrArg (fun l => l[p₁.length]?) hsplit
              simp [List.getElem?_append_right (Nat.le_refl _)] at this
              rcases lt_or_eq_of_le hge with hlt | heq
              · rw [List.getElem?_append_left hlt] at this
                exact ha_not_p₀ (List.mem_of_getElem? this.symm)
              · rw [heq, List.getElem?_append_right (Nat.le_refl _)] at this
                simp at this
                exact hne this.symm
            have := congrArg (fun l => l[p₀.length]?) hsplit
            rw [List.getElem?_append_left hlen_lt, List.getElem?_append_right (Nat.le_refl _)] at this
            simp at this
            exact hhd_not_p₁ (List.mem_of_getElem? this)
          subst hhd_eq
          have htl_sub : ∀ u ∈ tl, u ∈ S.erase hd := fun u hu => by
            refine Finset.mem_erase.mpr ⟨?_, hγ_sub u (List.mem_cons_of_mem hd hu)⟩
            intro heq; subst heq
            have hnd_cons : (u :: tl).Nodup := by
              rw [hp₀] at hnd; exact (List.nodup_append.mp hnd).2.1
            exact (List.nodup_cons.mp hnd_cons).1 hu
          have htl_pref : ∃ p, γ₁ = p ++ tl := ⟨p₀ ++ [hd], by rw [hp₀]; simp⟩
          have htl_out : ∀ p, γ₁ = p ++ tl → ∀ x ∈ p, x ∉ S.erase hd := by
            intro p hp x hx hmem
            have hxS : x ∈ S := Finset.mem_of_mem_erase hmem
            have hxa : x ≠ hd := (Finset.mem_erase.mp hmem).1
            have hp_eq : p = p₀ ++ [hd] := by
              have h1 : p ++ tl = (p₀ ++ [hd]) ++ tl := by rw [← hp, hp₀]; simp
              exact List.append_cancel_right h1
            subst hp_eq
            rcases List.mem_append.mp hx with hxp₀ | hxa'
            · exact hpref_out p₀ hp₀ x hxp₀ hxS
            · simp at hxa'; exact hxa hxa'
          obtain ⟨pref, hpref_tl⟩ := ih htl_pref htl_sub htl_out
          have ha_not_stop : hd ∉ stop := fun h =>
            Finset.notMem_erase hd S ((isValidFlag_steps_nested hrest).1 h)
          refine ⟨hd :: pref, ?_⟩
          rw [List.filter_cons, if_neg (by simpa using ha_not_stop), List.cons_append, ← hpref_tl]
    · have hsub_er : ∀ u ∈ γ, u ∈ S.erase a := fun u hu =>
        Finset.mem_erase.mpr ⟨fun heq => haγ (heq ▸ hu), hγ_sub u hu⟩
      have hout_er : ∀ p, γ₀ = p ++ γ → ∀ x ∈ p, x ∉ S.erase a := fun p hp x hx hmem =>
        hpref_out p hp x hx (Finset.mem_of_mem_erase hmem)
      exact ih hpref hsub_er hout_er
set_option maxHeartbeats 5000000 in
lemma chainSteps_append_right {α : Type*} (p q : List α) :
    ∀ s ∈ CellComb.chainSteps q, s ∈ CellComb.chainSteps (p ++ q) := by
  induction p with
  | nil => intro s hs; simpa using hs
  | cons a rest ih =>
    intro s hs
    have h1 : s ∈ CellComb.chainSteps (rest ++ q) := ih s hs
    cases h : rest ++ q with
    | nil => rw [h] at h1; simp [CellComb.chainSteps] at h1
    | cons b tl =>
      rw [h] at h1
      simp only [List.cons_append, h, CellComb.chainSteps, List.mem_cons]
      exact Or.inr h1
set_option maxHeartbeats 5000000 in
lemma CompatSeq.eventually_dissectable_empty {d n ℓ : ℕ} (S : CompatSeq d n ℓ)
    (hR_empty : S.C.R = ∅) :
    ∀ᶠ j in atTop, HasRelOrthoDissection (m := n) (convexHull ℝ (Set.range (S.v j))) := by
  filter_upwards [S.centre_lemma, S.hv_aff] with j hj hvj
  classical
  obtain ⟨β₀, hβ₀_pos, hβ₀_out, hβ₀_sum, hβ₀_orth⟩ := hj
  let β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ := fun F =>
    if S.C.IsAcceptable F then β₀ F else 0
  have hβ_nonneg : ∀ F, S.C.IsAcceptable F → ∀ i ∈ F, 0 ≤ β F i := fun F hF i _ => by
    simp only [β, if_pos hF]
    by_cases hi : i ∈ S.C.minSet F
    · exact (hβ₀_pos F hF i hi).le
    · rw [hβ₀_out F hF i hi]
  have hβ_zero : ∀ F, ∀ i ∉ F, β F i = 0 := fun F i hi => by
    by_cases hF : S.C.IsAcceptable F
    · simp only [β, if_pos hF]
      exact hβ₀_out F hF i fun hmin => hi (S.C.minSet_subset F hmin)
    · simp [β, if_neg hF]
  have hβ_sum : ∀ F, S.C.IsAcceptable F → ∑ i : Fin (n + 1), β F i = 1 := fun F hF => by
    simp only [β, if_pos hF]; exact hβ₀_sum F hF
  have hβ_orth : ∀ F, S.C.IsAcceptable F → ∀ a ∈ F, ∀ b ∈ F,
      ⟪S.x_seq j - faceFoot (S.v j) β F, S.v j a - S.v j b⟫ = 0 := fun F hF a ha b hb => by
    have : faceFoot (S.v j) β F = faceFoot (S.v j) β₀ F := by simp [faceFoot, β, if_pos hF]
    rw [this]; exact hβ₀_orth F hF a ha b hb
  obtain ⟨ι, flags, hvalid, hinj, hcomplete⟩ := exists_enum_isValidFlag S.C.IsAcceptable β
  refine hasRelOrthoDissection_of_partial_coning hvj S.C.IsAcceptable β hβ_nonneg hβ_zero hβ_sum
    flags hvalid hinj hcomplete ?_
  intro a
  set stop := (flags a).1
  set steps := (flags a).2
  have hva : IsValidFlag S.C.IsAcceptable β Finset.univ stop steps := hvalid a
  have hstop_empty : stop = ∅ := by
    have hnot : ¬ S.C.IsAcceptable stop := by
      have : ∀ {T st sp}, IsValidFlag S.C.IsAcceptable β T st sp → ¬ S.C.IsAcceptable st := by
        intro T st sp h; induction h with
        | stop h => exact h
        | step _ _ _ _ ih => exact ih
      exact this hva
    by_contra hne
    exact hnot ⟨Finset.nonempty_iff_ne_empty.mpr hne, fun i hi => by rw [hR_empty] at hi; exact (Finset.notMem_empty i hi).elim⟩
  have hlen : steps.length = n + 1 := by
    have h := (IsValidFlag.length_le_card hva).2
    rw [hstop_empty, Finset.card_empty, zero_add, Finset.card_univ, Fintype.card_fin] at h
    exact h
  let w : Fin (n + 1) → E d := fun r => faceFoot (S.v j) β (steps.get (r.cast hlen.symm)).1
  have hrange : Set.range w = Set.range (flagVertexMap (S.v j) β steps) := by
    rw [range_flagVertexMap_eq (S.v j) β hva]
    ext y; constructor
    · rintro ⟨r, rfl⟩
      exact Or.inr (List.mem_map.mpr ⟨steps.get (r.cast hlen.symm), List.get_mem _ _, rfl⟩)
    · rintro (⟨i, hi, _⟩ | hy)
      · rw [hstop_empty] at hi; exact (Finset.notMem_empty i hi).elim
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hp
        exact ⟨r.cast hlen, by simp [w, faceFoot]⟩
  have haff_flag : AffineIndependent ℝ (flagVertexMap (S.v j) β steps) :=
    affineIndependent_flagVertexMap hvj hβ_zero hβ_sum hva
  have haff_w : AffineIndependent ℝ w := by
    let e : Fin (n + 1) ≃ Fin (n + 1) :=
      Equiv.ofBijective (fun r => (steps.get (r.cast hlen.symm)).2)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ heq => by
          have hnd := hva.deleted_properties.1
          have hinj_get := (List.nodup_iff_injective_get (l := steps.map Prod.snd)).mp hnd
          have heq' : (steps.map Prod.snd).get (r₁.cast (by simp [hlen])) =
              (steps.map Prod.snd).get (r₂.cast (by simp [hlen])) := by
            simpa [List.get_eq_getElem] using heq
          have hfin := hinj_get heq'
          exact Fin.ext (by simpa using congrArg Fin.val hfin), rfl⟩)
    have hcomp : w = flagVertexMap (S.v j) β steps ∘ e := by
      funext r; exact (flagVertexMap_of_step (S.v j) β hva (List.get_mem steps (r.cast hlen.symm))).symm
    rw [hcomp]
    exact haff_flag.comp_embedding e.toEmbedding
  have hnest := isValidFlag_steps_nested hva
  have hne : ∀ k : Fin n, w k.succ - w k.castSucc ≠ 0 := fun k h0 => by
    have := congrArg Fin.val (haff_w.injective (sub_eq_zero.mp h0))
    simp at this
  have horth : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → ⟪w k₁.succ - w k₁.castSucc, w k₂.succ - w k₂.castSucc⟫ = 0 := by
    have hlt_case : ∀ k₁ k₂ : Fin n, k₁.val < k₂.val →
        ⟪w k₁.succ - w k₁.castSucc, w k₂.succ - w k₂.castSucc⟫ = 0 := by
      intro k₁ k₂ hlt
      let F₁ := (steps.get (k₁.castSucc.cast hlen.symm)).1
      let F₂ := (steps.get (k₁.succ.cast hlen.symm)).1
      let F₃ := (steps.get (k₂.castSucc.cast hlen.symm)).1
      let F₄ := (steps.get (k₂.succ.cast hlen.symm)).1
      have h21 : F₂ ⊆ F₁ := (hnest.2.2 _ _ (by simp)).1
      have h32 : F₃ ⊆ F₂ := by
        by_cases heq : k₁.val + 1 = k₂.val
        · have : k₁.succ.cast hlen.symm = k₂.castSucc.cast hlen.symm := Fin.ext (by simp [heq])
          simp [F₂, F₃, this]
        · exact (hnest.2.2 _ _ (by simp; omega)).1
      have h43 : F₄ ⊆ F₃ := (hnest.2.2 _ _ (by simp)).1
      have hacc₁ : S.C.IsAcceptable F₁ := (hnest.2.1 _ (List.get_mem steps (k₁.castSucc.cast hlen.symm))).2.1
      have hacc₂ : S.C.IsAcceptable F₂ := (hnest.2.1 _ (List.get_mem steps (k₁.succ.cast hlen.symm))).2.1
      have hacc₃ : S.C.IsAcceptable F₃ := (hnest.2.1 _ (List.get_mem steps (k₂.castSucc.cast hlen.symm))).2.1
      have hacc₄ : S.C.IsAcceptable F₄ := (hnest.2.1 _ (List.get_mem steps (k₂.succ.cast hlen.symm))).2.1
      have hmem_span : ∀ {F : Finset (Fin (n + 1))}, ∀ (u : Fin (n + 1) → ℝ),
          (∀ i ∉ F, u i = 0) → (∑ i : Fin (n + 1), u i = 1) →
          ∀ (y : E d), (∀ a ∈ F, ∀ b ∈ F, ⟪y, S.v j a - S.v j b⟫ = 0) →
          ∀ a₀ ∈ F, ⟪y, (∑ i : Fin (n + 1), u i • S.v j i) - S.v j a₀⟫ = 0 := by
        intro F u hu_out hu_sum y hy a₀ ha₀
        have heq : (∑ i : Fin (n + 1), u i • S.v j i) - S.v j a₀ = ∑ i ∈ F, u i • (S.v j i - S.v j a₀) := by
          calc (∑ i, u i • S.v j i) - S.v j a₀
              = (∑ i, u i • S.v j i) - (∑ i, u i) • S.v j a₀ := by rw [hu_sum, one_smul]
            _ = ∑ i, u i • (S.v j i - S.v j a₀) := by simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
            _ = ∑ i ∈ F, u i • (S.v j i - S.v j a₀) :=
                  (Finset.sum_subset (Finset.subset_univ F) fun i _ hi => by rw [hu_out i hi, zero_smul]).symm
        rw [heq, inner_sum]
        exact Finset.sum_eq_zero fun i hi => by rw [real_inner_smul_right, hy i hi a₀ ha₀, mul_zero]
      obtain ⟨a₀, ha₀⟩ := hacc₄.1
      have hdiff : w k₂.succ - w k₂.castSucc =
          (faceFoot (S.v j) β F₄ - S.v j a₀) - (faceFoot (S.v j) β F₃ - S.v j a₀) := by
        dsimp only [w, F₃, F₄]; abel
      have hL : w k₁.succ - w k₁.castSucc = -(faceFoot (S.v j) β F₁ - faceFoot (S.v j) β F₂) := by
        dsimp only [w, F₁, F₂]; abel
      rw [hL, hdiff, inner_neg_left, inner_sub_right]
      have h1 : ⟪faceFoot (S.v j) β F₁ - faceFoot (S.v j) β F₂, faceFoot (S.v j) β F₄ - S.v j a₀⟫ = 0 :=
        hmem_span (β F₄) (hβ_zero F₄) (hβ_sum F₄ hacc₄) _
          (fun a ha b hb => foot_step_orth (S.v j) (S.x_seq j) β h21
            (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂) (h32 (h43 ha)) (h32 (h43 hb))) a₀ ha₀
      have h2 : ⟪faceFoot (S.v j) β F₁ - faceFoot (S.v j) β F₂, faceFoot (S.v j) β F₃ - S.v j a₀⟫ = 0 :=
        hmem_span (β F₃) (hβ_zero F₃) (hβ_sum F₃ hacc₃) _
          (fun a ha b hb => foot_step_orth (S.v j) (S.x_seq j) β h21
            (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂) (h32 ha) (h32 hb)) a₀ (h43 ha₀)
      rw [h1, h2, sub_self, neg_zero]
    intro k₁ k₂ hne12
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne12) with hlt | hgt
    · exact hlt_case k₁ k₂ hlt
    · rw [real_inner_comm]; exact hlt_case k₂ k₁ hgt
  refine ⟨1, fun _ => w, fun _ => isOrthoschemeIn_of_ortho_steps' w hne horth,
    fun _ => haff_w, ?_, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  rw [Set.iUnion_const, hrange]
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma list_pairwise_filter_disjoint {α : Type*} [DecidableEq α]
    (p : α → Bool) (L : List (List α))
    (h : L.Pairwise (fun l₁ l₂ => List.Disjoint l₁ l₂)) :
    (L.map (fun l => l.filter p)).Pairwise (fun l₁ l₂ => List.Disjoint l₁ l₂) := by
  rw [List.pairwise_map]
  refine h.imp fun {l₁ l₂} hd x hx₁ hx₂ => ?_
  exact hd (List.mem_of_mem_filter hx₁) (List.mem_of_mem_filter hx₂)
def childCell {n ℓ : ℕ}
    (C : CellComb n ℓ)
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    {stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hacc : C.IsAcceptable Finset.univ)
    (hvf : IsValidFlag C.IsAcceptable β Finset.univ stop steps)
    (i₀ : Fin (ℓ + 1))
    (_hi₀ : i₀ ∈ C.R)
    (_hdrop : stop ∩ C.Γ i₀ = ∅)
    (hkeep : ∀ i ∈ C.R, i ≠ i₀ → (stop ∩ C.Γ i).Nonempty) : CellComb n ℓ := by
  classical
  let R' := C.R.erase i₀
  let Γ' : Fin (ℓ + 1) → Finset (Fin (n + 1)) := fun i =>
    if i ∈ R' then stop ∩ C.Γ i else ∅
  let γ_new : List (Fin (n + 1)) := (steps.map Prod.snd).reverse
  let L_old : List (List (Fin (n + 1))) :=
    (C.L.map (fun γ => γ.filter (fun u => decide (u ∈ stop)))).filter (fun γ => !γ.isEmpty)
  have hdel := hvf.deleted_properties
  have hsteps_ne : steps ≠ [] := by
    cases hvf with
    | stop hnot => exact (hnot hacc).elim
    | step _ _ _ _ => exact List.cons_ne_nil _ _
  refine {
    R := R'
    Γ := Γ'
    L := γ_new :: L_old
    Γ_nonempty := fun i hi => by
      simp only [Γ', if_pos hi]
      exact hkeep i (Finset.mem_of_mem_erase hi) (Finset.mem_erase.mp hi).1
    Γ_empty := fun i hi => by simp [Γ', if_neg hi]
    Γ_disjoint := fun i j hij => by
      simp only [Γ']
      split_ifs
      · exact (C.Γ_disjoint i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
    L_nonempty := fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | hold
      · intro heq
        have := congrArg List.length heq
        simp [γ_new] at this
        exact hsteps_ne this
      · have hne_empty := (List.mem_filter.mp hold).2
        intro heq; simp [heq] at hne_empty
    L_nodup := fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | hold
      · exact List.nodup_reverse.mpr hdel.1
      · have hm := (List.mem_filter.mp hold).1
        obtain ⟨γ₀, hγ₀L, rfl⟩ := List.mem_map.mp hm
        exact (C.L_nodup γ₀ hγ₀L).filter _
    L_disjoint_chains := by
      refine List.pairwise_cons.mpr ⟨?_, ?_⟩
      · intro γ hold u hu_new hu_old
        have hu_del : u ∈ steps.map Prod.snd := List.mem_reverse.mp hu_new
        have hm := (List.mem_filter.mp hold).1
        obtain ⟨γ₀, _, rfl⟩ := List.mem_map.mp hm
        have hu_stop : u ∈ stop := by simpa using (List.mem_filter.mp hu_old).2
        exact (hdel.2.2 u hu_stop).2 hu_del
      · exact (list_pairwise_filter_disjoint _ C.L C.L_disjoint_chains).filter _
    L_disjoint_Γ := fun γ hγ i u hu_γ hu_Γ => by
      simp only [Γ'] at hu_Γ
      split_ifs at hu_Γ with hi
      · have hu_stop : u ∈ stop := (Finset.mem_inter.mp hu_Γ).1
        have hu_Γ₀ : u ∈ C.Γ i := (Finset.mem_inter.mp hu_Γ).2
        rcases List.mem_cons.mp hγ with rfl | hold
        · exact (hdel.2.2 u hu_stop).2 (List.mem_reverse.mp hu_γ)
        · have hm := (List.mem_filter.mp hold).1
          obtain ⟨γ₀, hγ₀L, rfl⟩ := List.mem_map.mp hm
          exact C.L_disjoint_Γ γ₀ hγ₀L i u (List.mem_of_mem_filter hu_γ) hu_Γ₀
      · exact Finset.notMem_empty u hu_Γ
    cover := fun u => by
      by_cases hu_stop : u ∈ stop
      · rcases C.cover u with ⟨i, hiR, huΓ⟩ | ⟨γ₀, hγ₀L, huγ₀⟩
        · have hne : i ≠ i₀ := fun heq => by
            subst heq
            exact Finset.notMem_empty u (_hdrop ▸ Finset.mem_inter.mpr ⟨hu_stop, huΓ⟩)
          have hiR' : i ∈ R' := Finset.mem_erase.mpr ⟨hne, hiR⟩
          exact Or.inl ⟨i, hiR', by simp [Γ', if_pos hiR', hu_stop, huΓ]⟩
        · let γ' := γ₀.filter (fun x => decide (x ∈ stop))
          have hu_γ' : u ∈ γ' := List.mem_filter.mpr ⟨huγ₀, by simpa using hu_stop⟩
          have hne_empty : (!γ'.isEmpty) = true := by
            cases h : γ' with
            | nil => rw [h] at hu_γ'; exact (List.not_mem_nil hu_γ').elim
            | cons _ _ => rfl
          have hγ'_mem : γ' ∈ L_old :=
            List.mem_filter.mpr ⟨List.mem_map.mpr ⟨γ₀, hγ₀L, rfl⟩, hne_empty⟩
          exact Or.inr ⟨γ', List.mem_cons_of_mem γ_new hγ'_mem, hu_γ'⟩
      · have hu_del : u ∈ steps.map Prod.snd := isValidFlag_cover_del hvf u hu_stop
        exact Or.inr ⟨γ_new, List.mem_cons_self .., List.mem_reverse.mpr hu_del⟩
  }
set_option maxHeartbeats 5000000 in
lemma childCell_R_card_lt {n ℓ : ℕ}
    (C : CellComb n ℓ)
    {β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    {stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hacc : C.IsAcceptable Finset.univ)
    (hvf : IsValidFlag C.IsAcceptable β Finset.univ stop steps)
    (i₀ : Fin (ℓ + 1)) (hi₀ : i₀ ∈ C.R)
    (hdrop : stop ∩ C.Γ i₀ = ∅)
    (hkeep : ∀ i ∈ C.R, i ≠ i₀ → (stop ∩ C.Γ i).Nonempty) :
    (childCell C hacc hvf i₀ hi₀ hdrop hkeep).R.card < C.R.card := by
  exact Finset.card_erase_lt_of_mem hi₀
set_option maxHeartbeats 5000000 in
lemma mem_chainSteps_reverse {α : Type*} (l : List α) {s : α × α}
    (hs : s ∈ CellComb.chainSteps l.reverse) :
    (s.2, s.1) ∈ CellComb.chainSteps l := by
  have hrev_eq : ∀ l' : List α,
      CellComb.chainSteps l'.reverse = (CellComb.chainSteps l').reverse.map Prod.swap := by
    intro l'
    induction l' with
    | nil => simp [CellComb.chainSteps]
    | cons a tl ih =>
      cases tl with
      | nil => simp [CellComb.chainSteps]
      | cons b rest =>
        simp only [List.reverse_cons, CellComb.chainSteps]
        have h1 : ∀ (x : List α) (y z : α),
            CellComb.chainSteps (x ++ [y, z]) = CellComb.chainSteps (x ++ [y]) ++ [(y, z)] := by
          intro x y z
          induction x with
          | nil => simp [CellComb.chainSteps]
          | cons hd tl' ihx =>
            cases tl' with
            | nil => simp [CellComb.chainSteps]
            | cons hd2 tl'' =>
              simp only [List.cons_append, CellComb.chainSteps]
              exact congrArg (List.cons (hd, hd2)) ihx
        have h2 := h1 rest.reverse b a
        rw [show (rest.reverse ++ [b]) ++ [a] = rest.reverse ++ [b, a] by simp, h2]
        rw [List.reverse_cons] at ih
        rw [ih, List.map_append]
        simp
  rw [hrev_eq l] at hs
  obtain ⟨t, ht, hswap⟩ := List.mem_map.mp hs
  have ht_mem : t ∈ CellComb.chainSteps l := List.mem_reverse.mp ht
  have : (s.2, s.1) = t := by
    rw [← hswap]; cases t; rfl
  rwa [this]
set_option maxHeartbeats 5000000 in
lemma mem_chainSteps_map_snd_iff {α β : Type*} (l : List (α × β)) {u w : β}
    (h : (u, w) ∈ CellComb.chainSteps (l.map Prod.snd)) :
    ∃ r : Fin l.length, ∃ hr : r.val + 1 < l.length,
      (l.get r).2 = u ∧ (l.get ⟨r.val + 1, hr⟩).2 = w := by
  induction l with
  | nil => simp [CellComb.chainSteps] at h
  | cons a tl ih =>
    cases tl with
    | nil => simp [CellComb.chainSteps] at h
    | cons b rest =>
      simp only [List.map_cons, CellComb.chainSteps, List.mem_cons] at h
      rcases h with heq | hrest
      · obtain ⟨hu, hw⟩ := Prod.mk.inj heq
        exact ⟨⟨0, by simp⟩, by simp, hu.symm, hw.symm⟩
      · obtain ⟨r, hr, hu, hw⟩ := ih hrest
        exact ⟨⟨r.val + 1, by simpa using Nat.succ_lt_succ r.isLt⟩,
               by simpa using Nat.succ_lt_succ hr,
               by simpa using hu,
               by simpa using hw⟩
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma eventually_dissectable_of_terminal_cell {d n ℓ : ℕ}
    (C : CellComb n ℓ) (hR_empty : C.R = ∅)
    (v : ℕ → Fin (n + 1) → E d)
    (u : Fin C.L.length → E d)
    (hL_pos : 0 < C.L.length)
    (hu_orth : ∀ i j : Fin (C.L.length - 1), i ≠ j →
      ⟪u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩,
       u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩⟫ = 0)
    (hu_ne : ∀ i : Fin (C.L.length - 1),
      u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩ ≠ 0)
    (hlim : ∀ idx : Fin C.L.length, ∀ x ∈ C.L.get idx,
      Tendsto (fun j => v j x) atTop (𝓝 (u idx)))
    (hstep_orth_min : ∀ᶠ j in atTop, ∀ s ∈ C.allChainSteps,
      ∀ a ∈ C.minSet Finset.univ, ∀ b ∈ C.minSet Finset.univ,
        ⟪v j s.2 - v j s.1, v j a - v j b⟫ = 0)
    (hstep_orth_step : ∀ᶠ j in atTop, ∀ s₁ ∈ C.allChainSteps, ∀ s₂ ∈ C.allChainSteps,
      s₁ ≠ s₂ → ⟪v j s₁.2 - v j s₁.1, v j s₂.2 - v j s₂.1⟫ = 0)
    (hv_aff : ∀ᶠ j in atTop, AffineIndependent ℝ (v j)) :
    ∀ᶠ j in atTop, HasRelOrthoDissection (m := n) (convexHull ℝ (Set.range (v j))) := by
  have hterm : ∀ᶠ j in atTop,
      ∃ β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ,
        (∀ F, C.IsAcceptable F → ∀ a ∈ C.minSet F, 0 < β F a) ∧
        (∀ F, C.IsAcceptable F → ∀ a ∉ C.minSet F, β F a = 0) ∧
        (∀ F, C.IsAcceptable F → ∑ a : Fin (n + 1), β F a = 1) ∧
        (∀ F, C.IsAcceptable F → ∀ a ∈ F, ∀ b ∈ F,
          ⟪(∑ idx : Fin C.L.length, (C.L.length : ℝ)⁻¹ •
              v j ((C.L.get idx).head (C.L_nonempty _ (List.get_mem _ _)))) -
            faceFoot (v j) β F, v j a - v j b⟫ = 0) := by
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hstep_orth_min
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hstep_orth_step
    let N := max N₁ N₂
    have h := centre_lemma_terminal C hR_empty (fun j => v (j + N)) u hL_pos hu_orth hu_ne
      (fun idx x hx => (hlim idx x hx).comp (tendsto_add_atTop_nat N))
      (fun j => hN₁ (j + N) (by omega))
      (fun j => hN₂ (j + N) (by omega))
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp h
    exact Filter.eventually_atTop.mpr ⟨M + N, fun j hj => by
      have := hM (j - N) (by omega)
      have heq : j - N + N = j := Nat.sub_add_cancel (by omega)
      simpa only [heq] using this⟩
  filter_upwards [hterm, hv_aff] with j hj hvj
  classical
  let x_j : E d := ∑ idx : Fin C.L.length, (C.L.length : ℝ)⁻¹ •
    v j ((C.L.get idx).head (C.L_nonempty _ (List.get_mem _ _)))
  obtain ⟨β₀, hβ₀_pos, hβ₀_out, hβ₀_sum, hβ₀_orth⟩ := hj
  let β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ := fun F =>
    if C.IsAcceptable F then β₀ F else 0
  have hβ_nonneg : ∀ F, C.IsAcceptable F → ∀ i ∈ F, 0 ≤ β F i := fun F hF i _ => by
    simp only [β, if_pos hF]
    by_cases hi : i ∈ C.minSet F
    · exact (hβ₀_pos F hF i hi).le
    · rw [hβ₀_out F hF i hi]
  have hβ_zero : ∀ F, ∀ i ∉ F, β F i = 0 := fun F i hi => by
    by_cases hF : C.IsAcceptable F
    · simp only [β, if_pos hF]
      exact hβ₀_out F hF i fun hmin => hi (C.minSet_subset F hmin)
    · simp [β, if_neg hF]
  have hβ_sum : ∀ F, C.IsAcceptable F → ∑ i : Fin (n + 1), β F i = 1 := fun F hF => by
    simp only [β, if_pos hF]; exact hβ₀_sum F hF
  have hβ_orth : ∀ F, C.IsAcceptable F → ∀ a ∈ F, ∀ b ∈ F,
      ⟪x_j - faceFoot (v j) β F, v j a - v j b⟫ = 0 := fun F hF a ha b hb => by
    have : faceFoot (v j) β F = faceFoot (v j) β₀ F := by simp [faceFoot, β, if_pos hF]
    rw [this]; exact hβ₀_orth F hF a ha b hb
  obtain ⟨ι, flags, hvalid, hinj, hcomplete⟩ := exists_enum_isValidFlag C.IsAcceptable β
  refine hasRelOrthoDissection_of_partial_coning hvj C.IsAcceptable β hβ_nonneg hβ_zero hβ_sum
    flags hvalid hinj hcomplete ?_
  intro a
  set stop := (flags a).1
  set steps := (flags a).2
  have hva : IsValidFlag C.IsAcceptable β Finset.univ stop steps := hvalid a
  have hstop_empty : stop = ∅ := by
    have hnot : ¬ C.IsAcceptable stop := by
      have : ∀ {T st sp}, IsValidFlag C.IsAcceptable β T st sp → ¬ C.IsAcceptable st := by
        intro T st sp h; induction h with
        | stop h => exact h
        | step _ _ _ _ ih => exact ih
      exact this hva
    by_contra hne
    exact hnot ⟨Finset.nonempty_iff_ne_empty.mpr hne, fun i hi => by
      rw [hR_empty] at hi; exact (Finset.notMem_empty i hi).elim⟩
  have hlen : steps.length = n + 1 := by
    have h := (IsValidFlag.length_le_card hva).2
    rw [hstop_empty, Finset.card_empty, zero_add, Finset.card_univ, Fintype.card_fin] at h
    exact h
  let w : Fin (n + 1) → E d := fun r => faceFoot (v j) β (steps.get (r.cast hlen.symm)).1
  have hrange : Set.range w = Set.range (flagVertexMap (v j) β steps) := by
    rw [range_flagVertexMap_eq (v j) β hva]
    ext y; constructor
    · rintro ⟨r, rfl⟩
      exact Or.inr (List.mem_map.mpr ⟨steps.get (r.cast hlen.symm), List.get_mem _ _, rfl⟩)
    · rintro (⟨i, hi, _⟩ | hy)
      · rw [hstop_empty] at hi; exact (Finset.notMem_empty i hi).elim
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hp
        exact ⟨r.cast hlen, by simp [w, faceFoot]⟩
  have haff_flag : AffineIndependent ℝ (flagVertexMap (v j) β steps) :=
    affineIndependent_flagVertexMap hvj hβ_zero hβ_sum hva
  have haff_w : AffineIndependent ℝ w := by
    let e : Fin (n + 1) ≃ Fin (n + 1) :=
      Equiv.ofBijective (fun r => (steps.get (r.cast hlen.symm)).2)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ heq => by
          have hnd := hva.deleted_properties.1
          have hinj_get := (List.nodup_iff_injective_get (l := steps.map Prod.snd)).mp hnd
          have heq' : (steps.map Prod.snd).get (r₁.cast (by simp [hlen])) =
              (steps.map Prod.snd).get (r₂.cast (by simp [hlen])) := by
            simpa [List.get_eq_getElem] using heq
          have hfin := hinj_get heq'
          exact Fin.ext (by simpa using congrArg Fin.val hfin), rfl⟩)
    have hcomp : w = flagVertexMap (v j) β steps ∘ e := by
      funext r; exact (flagVertexMap_of_step (v j) β hva (List.get_mem steps (r.cast hlen.symm))).symm
    rw [hcomp]
    exact haff_flag.comp_embedding e.toEmbedding
  have hnest := isValidFlag_steps_nested hva
  have hne : ∀ k : Fin n, w k.succ - w k.castSucc ≠ 0 := fun k h0 => by
    have := congrArg Fin.val (haff_w.injective (sub_eq_zero.mp h0))
    simp at this
  have horth : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → ⟪w k₁.succ - w k₁.castSucc, w k₂.succ - w k₂.castSucc⟫ = 0 := by
    have hlt_case : ∀ k₁ k₂ : Fin n, k₁.val < k₂.val →
        ⟪w k₁.succ - w k₁.castSucc, w k₂.succ - w k₂.castSucc⟫ = 0 := by
      intro k₁ k₂ hlt
      let F₁ := (steps.get (k₁.castSucc.cast hlen.symm)).1
      let F₂ := (steps.get (k₁.succ.cast hlen.symm)).1
      let F₃ := (steps.get (k₂.castSucc.cast hlen.symm)).1
      let F₄ := (steps.get (k₂.succ.cast hlen.symm)).1
      have h21 : F₂ ⊆ F₁ := (hnest.2.2 _ _ (by simp)).1
      have h32 : F₃ ⊆ F₂ := by
        by_cases heq : k₁.val + 1 = k₂.val
        · have : k₁.succ.cast hlen.symm = k₂.castSucc.cast hlen.symm := Fin.ext (by simp [heq])
          simp [F₂, F₃, this]
        · exact (hnest.2.2 _ _ (by simp; omega)).1
      have h43 : F₄ ⊆ F₃ := (hnest.2.2 _ _ (by simp)).1
      have hacc₁ : C.IsAcceptable F₁ := (hnest.2.1 _ (List.get_mem steps (k₁.castSucc.cast hlen.symm))).2.1
      have hacc₂ : C.IsAcceptable F₂ := (hnest.2.1 _ (List.get_mem steps (k₁.succ.cast hlen.symm))).2.1
      have hacc₃ : C.IsAcceptable F₃ := (hnest.2.1 _ (List.get_mem steps (k₂.castSucc.cast hlen.symm))).2.1
      have hacc₄ : C.IsAcceptable F₄ := (hnest.2.1 _ (List.get_mem steps (k₂.succ.cast hlen.symm))).2.1
      have hmem_span : ∀ {F : Finset (Fin (n + 1))}, ∀ (uw : Fin (n + 1) → ℝ),
          (∀ i ∉ F, uw i = 0) → (∑ i : Fin (n + 1), uw i = 1) →
          ∀ (y : E d), (∀ a ∈ F, ∀ b ∈ F, ⟪y, v j a - v j b⟫ = 0) →
          ∀ a₀ ∈ F, ⟪y, (∑ i : Fin (n + 1), uw i • v j i) - v j a₀⟫ = 0 := by
        intro F uw hu_out hu_sum y hy a₀ ha₀
        have heq : (∑ i : Fin (n + 1), uw i • v j i) - v j a₀ = ∑ i ∈ F, uw i • (v j i - v j a₀) := by
          calc (∑ i, uw i • v j i) - v j a₀
              = (∑ i, uw i • v j i) - (∑ i, uw i) • v j a₀ := by rw [hu_sum, one_smul]
            _ = ∑ i, uw i • (v j i - v j a₀) := by simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
            _ = ∑ i ∈ F, uw i • (v j i - v j a₀) :=
                  (Finset.sum_subset (Finset.subset_univ F) fun i _ hi => by rw [hu_out i hi, zero_smul]).symm
        rw [heq, inner_sum]
        exact Finset.sum_eq_zero fun i hi => by rw [real_inner_smul_right, hy i hi a₀ ha₀, mul_zero]
      obtain ⟨a₀, ha₀⟩ := hacc₄.1
      have hdiff : w k₂.succ - w k₂.castSucc =
          (faceFoot (v j) β F₄ - v j a₀) - (faceFoot (v j) β F₃ - v j a₀) := by
        dsimp only [w, F₃, F₄]; abel
      have hL : w k₁.succ - w k₁.castSucc = -(faceFoot (v j) β F₁ - faceFoot (v j) β F₂) := by
        dsimp only [w, F₁, F₂]; abel
      rw [hL, hdiff, inner_neg_left, inner_sub_right]
      have h1 : ⟪faceFoot (v j) β F₁ - faceFoot (v j) β F₂, faceFoot (v j) β F₄ - v j a₀⟫ = 0 :=
        hmem_span (β F₄) (hβ_zero F₄) (hβ_sum F₄ hacc₄) _
          (fun a ha b hb => foot_step_orth (v j) x_j β h21
            (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂) (h32 (h43 ha)) (h32 (h43 hb))) a₀ ha₀
      have h2 : ⟪faceFoot (v j) β F₁ - faceFoot (v j) β F₂, faceFoot (v j) β F₃ - v j a₀⟫ = 0 :=
        hmem_span (β F₃) (hβ_zero F₃) (hβ_sum F₃ hacc₃) _
          (fun a ha b hb => foot_step_orth (v j) x_j β h21
            (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂) (h32 ha) (h32 hb)) a₀ (h43 ha₀)
      rw [h1, h2, sub_self, neg_zero]
    intro k₁ k₂ hne12
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne12) with hlt | hgt
    · exact hlt_case k₁ k₂ hlt
    · rw [real_inner_comm]; exact hlt_case k₂ k₁ hgt
  refine ⟨1, fun _ => w, fun _ => isOrthoschemeIn_of_ortho_steps' w hne horth,
    fun _ => haff_w, ?_, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  rw [Set.iUnion_const, hrange]
set_option maxHeartbeats 5000000 in
lemma CompatSeq.faceFoot_tendsto_aR {d n ℓ : ℕ} (S : CompatSeq d n ℓ)
    (hR : S.C.R.Nonempty)
    (F : Finset (Fin (n + 1))) (hF : S.C.IsAcceptable F)
    (β : ℕ → Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (hβ_zero : ∀ᶠ j in atTop, ∀ i ∉ F, β j F i = 0)
    (hβ_sum : ∀ᶠ j in atTop, ∑ i : Fin (n + 1), β j F i = 1)
    (hβ_orth : ∀ᶠ j in atTop, ∀ a ∈ F, ∀ b ∈ F,
      ⟪S.x_seq j - faceFoot (S.v j) (β j) F, S.v j a - S.v j b⟫ = 0) :
    Tendsto (fun j => faceFoot (S.v j) (β j) F) atTop (𝓝 (∑ i ∈ S.C.R, S.lam i • S.b i)) := by
  let a_R : E d := ∑ i ∈ S.C.R, S.lam i • S.b i
  have hpick : ∀ i : Fin (ℓ + 1), i ∈ S.C.R → ∃ p : Fin (n + 1), p ∈ F ∧ p ∈ S.C.Γ i := fun i hi => by
    obtain ⟨p, hp⟩ := hF.2 i hi
    exact ⟨p, (Finset.mem_inter.mp hp).1, (Finset.mem_inter.mp hp).2⟩
  classical
  let p_rep : Fin (ℓ + 1) → Fin (n + 1) := fun i =>
    if hi : i ∈ S.C.R then (hpick i hi).choose else ⟨0, Nat.zero_lt_succ n⟩
  have hp_F : ∀ i ∈ S.C.R, p_rep i ∈ F := fun i hi => by
    simpa [p_rep, dif_pos hi] using (hpick i hi).choose_spec.1
  have hp_Γ : ∀ i ∈ S.C.R, p_rep i ∈ S.C.Γ i := fun i hi => by
    simpa [p_rep, dif_pos hi] using (hpick i hi).choose_spec.2
  let m : ℕ → E d := fun j => ∑ i ∈ S.C.R, S.lam i • S.v j (p_rep i)
  have hm_lim : Tendsto m atTop (𝓝 a_R) :=
    tendsto_finsetSum S.C.R fun i hi => (S.hv_cluster_lim i hi (p_rep i) (hp_Γ i hi)).const_smul (S.lam i)
  have hx_lim : Tendsto S.x_seq atTop (𝓝 a_R) := by
    let m_bar : ℕ → E d := fun j =>
      ∑ i ∈ S.C.R, S.lam i • ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x
    let r_sum : ℕ → E d := fun j =>
      ∑ idx : Fin S.C.L.length, S.v j ((S.C.L.get idx).head (S.C.L_nonempty _ (List.get_mem _ _)))
    have hmb_lim : Tendsto m_bar atTop (𝓝 a_R) := by
      refine tendsto_finsetSum S.C.R fun i hi => ?_
      have hc : ((S.C.Γ i).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (S.C.Γ_nonempty i hi)).ne'
      have hsum : Tendsto (fun j => ∑ x ∈ S.C.Γ i, ((S.C.Γ i).card : ℝ)⁻¹ • S.v j x)
          atTop (𝓝 (S.b i)) := by
        have h := tendsto_finsetSum (S.C.Γ i) fun x hx =>
          (S.hv_cluster_lim i hi x hx).const_smul ((S.C.Γ i).card : ℝ)⁻¹
        simpa [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hc, one_smul] using h
      exact hsum.const_smul (S.lam i)
    have hr_lim : Tendsto r_sum atTop (𝓝 (∑ idx : Fin S.C.L.length, S.u idx)) :=
      tendsto_finsetSum _ fun idx _ => S.hv_chain_lim idx _ (List.head_mem _)
    have hdiff_lim : Tendsto (fun j => S.t j • ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹ •
        (r_sum j - (S.C.L.length : ℝ) • m_bar j)) atTop (𝓝 0) := by
      have h2 := (hr_lim.sub (hmb_lim.const_smul (S.C.L.length : ℝ))).const_smul
        ((S.C.L.length + 1 : ℕ) : ℝ)⁻¹
      simpa using S.ht_lim.smul h2
    have hadd := hmb_lim.add hdiff_lim
    rw [add_zero] at hadd
    exact hadd.congr fun j => (S.x_seq_nonempty hR j).symm
  have hle : ∀ᶠ j in atTop, ‖faceFoot (S.v j) (β j) F - m j‖ ≤ ‖S.x_seq j - m j‖ := by
    filter_upwards [hβ_zero, hβ_sum, hβ_orth] with j hz hs ho
    obtain ⟨a₀, ha₀⟩ := hF.1
    have horth_foot : ⟪S.x_seq j - faceFoot (S.v j) (β j) F, faceFoot (S.v j) (β j) F - m j⟫ = 0 := by
      have hf_eq : faceFoot (S.v j) (β j) F - S.v j a₀ = ∑ i ∈ F, β j F i • (S.v j i - S.v j a₀) := by
        calc faceFoot (S.v j) (β j) F - S.v j a₀
            = (∑ i, β j F i • S.v j i) - (∑ i, β j F i) • S.v j a₀ := by rw [faceFoot, hs, one_smul]
          _ = ∑ i, β j F i • (S.v j i - S.v j a₀) := by
                simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
          _ = ∑ i ∈ F, β j F i • (S.v j i - S.v j a₀) :=
                (Finset.sum_subset (Finset.subset_univ F) fun i _ hi => by rw [hz i hi, zero_smul]).symm
      have hm_eq : m j - S.v j a₀ = ∑ i ∈ S.C.R, S.lam i • (S.v j (p_rep i) - S.v j a₀) := by
        calc m j - S.v j a₀
            = (∑ i ∈ S.C.R, S.lam i • S.v j (p_rep i)) - (∑ i ∈ S.C.R, S.lam i) • S.v j a₀ := by
                rw [S.hlam_sum, one_smul]
          _ = ∑ i ∈ S.C.R, S.lam i • (S.v j (p_rep i) - S.v j a₀) := by
                simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have hdiff : faceFoot (S.v j) (β j) F - m j =
          (faceFoot (S.v j) (β j) F - S.v j a₀) - (m j - S.v j a₀) := by abel
      rw [hdiff, inner_sub_right, hf_eq, hm_eq, inner_sum, inner_sum]
      rw [Finset.sum_eq_zero fun i hi => by rw [real_inner_smul_right, ho i hi a₀ ha₀, mul_zero]]
      rw [Finset.sum_eq_zero fun i hi => by rw [real_inner_smul_right, ho (p_rep i) (hp_F i hi) a₀ ha₀, mul_zero]]
      ring
    have hpyth : ‖S.x_seq j - m j‖ ^ 2 =
        ‖S.x_seq j - faceFoot (S.v j) (β j) F‖ ^ 2 + ‖faceFoot (S.v j) (β j) F - m j‖ ^ 2 := by
      have heq : S.x_seq j - m j = (S.x_seq j - faceFoot (S.v j) (β j) F) + (faceFoot (S.v j) (β j) F - m j) := by
        abel
      rw [heq, norm_add_sq_real, horth_foot, mul_zero, add_zero]
    have hsq : ‖faceFoot (S.v j) (β j) F - m j‖ ^ 2 ≤ ‖S.x_seq j - m j‖ ^ 2 := by
      nlinarith [sq_nonneg ‖S.x_seq j - faceFoot (S.v j) (β j) F‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hnorm_zero : Tendsto (fun j => ‖S.x_seq j - m j‖) atTop (𝓝 0) := by
    have h := (hx_lim.sub hm_lim).norm
    simpa [sub_self] using h
  have hf_sub_m : Tendsto (fun j => faceFoot (S.v j) (β j) F - m j) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hle hnorm_zero)
  have hadd := hf_sub_m.add hm_lim
  rw [zero_add] at hadd
  exact hadd.congr fun j => sub_add_cancel _ _
set_option maxHeartbeats 5000000 in
lemma childCell_step_orth {d n ℓ : ℕ}
    (C : CellComb n ℓ)
    (v : Fin (n + 1) → E d)
    (x : E d)
    (β : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (hβ_pos : ∀ F, C.IsAcceptable F → ∀ u ∈ C.minSet F, 0 < β F u)
    (hβ_zero : ∀ F, ∀ u ∉ F, β F u = 0)
    (hβ_out : ∀ F, C.IsAcceptable F → ∀ u ∉ C.minSet F, β F u = 0)
    (hβ_sum : ∀ F, C.IsAcceptable F → ∑ u : Fin (n + 1), β F u = 1)
    (hβ_orth : ∀ F, C.IsAcceptable F → ∀ a ∈ F, ∀ b ∈ F,
      ⟪x - faceFoot v β F, v a - v b⟫ = 0)
    (hstep_orth_min : ∀ s ∈ C.allChainSteps,
      ∀ a ∈ C.minSet Finset.univ, ∀ b ∈ C.minSet Finset.univ,
        ⟪v s.2 - v s.1, v a - v b⟫ = 0)
    (hstep_orth_step : ∀ s₁ ∈ C.allChainSteps, ∀ s₂ ∈ C.allChainSteps,
      s₁ ≠ s₂ → ⟪v s₁.2 - v s₁.1, v s₂.2 - v s₂.1⟫ = 0)
    (hacc : C.IsAcceptable Finset.univ)
    {stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hvf : IsValidFlag C.IsAcceptable β Finset.univ stop steps)
    (i₀ : Fin (ℓ + 1)) (hi₀ : i₀ ∈ C.R)
    (hdrop : stop ∩ C.Γ i₀ = ∅)
    (hkeep : ∀ i ∈ C.R, i ≠ i₀ → (stop ∩ C.Γ i).Nonempty) :
    let C' := childCell C hacc hvf i₀ hi₀ hdrop hkeep
    let v' := flagVertexMap v β steps
    (∀ s ∈ C'.allChainSteps,
      ∀ a ∈ C'.minSet Finset.univ, ∀ b ∈ C'.minSet Finset.univ,
        ⟪v' s.2 - v' s.1, v' a - v' b⟫ = 0) ∧
    (∀ s₁ ∈ C'.allChainSteps, ∀ s₂ ∈ C'.allChainSteps,
      s₁ ≠ s₂ → ⟪v' s₁.2 - v' s₁.1, v' s₂.2 - v' s₂.1⟫ = 0) := by
  intro C' v'
  have hnest := isValidFlag_steps_nested hvf
  have hsupp : ∀ F, C.IsAcceptable F → ∀ u, 0 < β F u ↔ u ∈ C.minSet F := fun F hF u =>
    ⟨fun hp => by by_contra hm; linarith [hβ_out F hF u hm], fun hm => hβ_pos F hF u hm⟩
  have hsteps_ne : steps ≠ [] := by
    cases hvf with
    | stop hnot => exact (hnot hacc).elim
    | step _ _ _ _ => exact List.cons_ne_nil _ _
  let last_idx : Fin steps.length := ⟨steps.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hsteps_ne) Nat.one_pos⟩
  let F_last := (steps.get last_idx).1
  have hF_last_acc : C.IsAcceptable F_last := (hnest.2.1 _ (List.get_mem steps last_idx)).2.1
  have hF_last_sub : ∀ p ∈ steps, F_last ⊆ p.1 := fun p hp => by
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hp
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt r.isLt) with hlt | heq
    · exact (hnest.2.2 r last_idx hlt).1
    · have : r = last_idx := Fin.ext heq; rw [this]
  have hstop_sub_last : stop ⊆ F_last := by
    have haux : ∀ {S st sp}, IsValidFlag C.IsAcceptable β S st sp →
        ∀ hne : sp ≠ [], st ⊆ (sp.get ⟨sp.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos⟩).1 := by
      intro S st sp hv
      induction hv with
      | stop _ => intro hne; exact (hne rfl).elim
      | @step S st a rest hacc' ha_mem ha_pos hrest ih =>
        intro _
        cases rest with
        | nil =>
          simp only [List.length_cons, List.length_nil, Nat.sub_self, List.get_eq_getElem, List.getElem_cons_zero]
          exact (isValidFlag_steps_nested hrest).1.trans (Finset.erase_subset a S)
        | cons b tl =>
          have h := ih (List.cons_ne_nil b tl)
          simpa [List.length_cons] using h
    exact haux hvf hsteps_ne
  have hmem_span : ∀ {F : Finset (Fin (n + 1))}, ∀ (uw : Fin (n + 1) → ℝ),
      (∀ i ∉ F, uw i = 0) → (∑ i : Fin (n + 1), uw i = 1) →
      ∀ (y : E d), (∀ a ∈ F, ∀ b ∈ F, ⟪y, v a - v b⟫ = 0) →
      ∀ a₀ ∈ F, ⟪y, (∑ i : Fin (n + 1), uw i • v i) - v a₀⟫ = 0 := by
    intro F uw hu_out hu_sum y hy a₀ ha₀
    have heq : (∑ i : Fin (n + 1), uw i • v i) - v a₀ = ∑ i ∈ F, uw i • (v i - v a₀) := by
      calc (∑ i, uw i • v i) - v a₀
          = (∑ i, uw i • v i) - (∑ i, uw i) • v a₀ := by rw [hu_sum, one_smul]
        _ = ∑ i, uw i • (v i - v a₀) := by simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        _ = ∑ i ∈ F, uw i • (v i - v a₀) :=
              (Finset.sum_subset (Finset.subset_univ F) fun i _ hi => by rw [hu_out i hi, zero_smul]).symm
    rw [heq, inner_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [real_inner_smul_right, hy i hi a₀ ha₀, mul_zero]
  have horth_min_of_orth_Flast : ∀ (y : E d),
      (∀ p ∈ F_last, ∀ q ∈ F_last, ⟪y, v p - v q⟫ = 0) →
      ∀ a ∈ C'.minSet Finset.univ, ∀ b ∈ C'.minSet Finset.univ,
        ⟪y, v' a - v' b⟫ = 0 := by
    intro y hy a ha b hb
    obtain ⟨a₀, ha₀⟩ := hF_last_acc.1
    have hpt : ∀ z ∈ C'.minSet Finset.univ, ⟪y, v' z - v a₀⟫ = 0 := by
      intro z hz
      have hmz := (C'.mem_minSet_iff Finset.univ z).mp hz
      rcases hmz with ⟨_, i, hiR', hzΓ'⟩ | ⟨γ, hγL', hfirst⟩
      · have hcond : ¬i = i₀ ∧ i ∈ C.R := by
          have := Finset.mem_erase.mp hiR'; exact ⟨this.1, this.2⟩
        have hzΓ : z ∈ stop ∩ C.Γ i := by simpa [C', childCell, hcond] using hzΓ'
        have hz_stop : z ∈ stop := (Finset.mem_inter.mp hzΓ).1
        rw [show v' z = v z from flagVertexMap_of_mem_stop v β hvf hz_stop]
        exact hy z (hstop_sub_last hz_stop) a₀ ha₀
      · rcases List.mem_cons.mp hγL' with rfl | hγ_old
        · have hz_head : z = (steps.get last_idx).2 := by
            have hne_rev : (steps.map Prod.snd).reverse ≠ [] := by simp [hsteps_ne]
            have h := (CellComb.firstIn_univ_head (steps.map Prod.snd).reverse hne_rev).symm.trans hfirst
            have hhead := Option.some.inj h
            rw [← hhead]
            simp only [List.head_reverse, List.getLast_eq_getElem, List.getElem_map]
            simp [last_idx, List.get_eq_getElem]
          rw [hz_head, show v' (steps.get last_idx).2 = faceFoot v β F_last from
            flagVertexMap_of_step v β hvf (List.get_mem steps last_idx)]
          exact hmem_span (β F_last) (hβ_zero F_last) (hβ_sum F_last hF_last_acc) y hy a₀ ha₀
        · have hz_stop : z ∈ stop := by
            have hm := (List.mem_filter.mp hγ_old).1
            obtain ⟨γ₀, _, rfl⟩ := List.mem_map.mp hm
            have hmem_f := (CellComb.firstIn_some_mem hfirst).1
            simpa using (List.mem_filter.mp hmem_f).2
          rw [show v' z = v z from flagVertexMap_of_mem_stop v β hvf hz_stop]
          exact hy z (hstop_sub_last hz_stop) a₀ ha₀
    have hsub : v' a - v' b = (v' a - v a₀) - (v' b - v a₀) := by abel
    rw [hsub, inner_sub_right, hpt a ha, hpt b hb, sub_self]
  have hstep_cases : ∀ s ∈ C'.allChainSteps,
      (∃ r : Fin steps.length, ∃ hr : r.val + 1 < steps.length,
        s.1 = (steps.get ⟨r.val + 1, hr⟩).2 ∧ s.2 = (steps.get r).2) ∨
      (s.1 ∈ stop ∧ s.2 ∈ stop ∧ s ∈ C.allChainSteps) := by
    intro s hs
    obtain ⟨γ, hγL', hsγ⟩ := List.mem_flatMap.mp hs
    rcases List.mem_cons.mp hγL' with rfl | hγ_old
    · have hrev := mem_chainSteps_reverse (steps.map Prod.snd) hsγ
      obtain ⟨r, hr, hu, hw⟩ := mem_chainSteps_map_snd_iff steps hrev
      exact Or.inl ⟨r, hr, hw.symm, hu.symm⟩
    · have hm := (List.mem_filter.mp hγ_old).1
      obtain ⟨γ₀, hγ₀L, rfl⟩ := List.mem_map.mp hm
      have hpair_mem : s.1 ∈ γ₀.filter (fun u => decide (u ∈ stop)) ∧
          s.2 ∈ γ₀.filter (fun u => decide (u ∈ stop)) := by
        have hmem_cs : ∀ (l : List (Fin (n + 1))) {t : Fin (n + 1) × Fin (n + 1)},
            t ∈ CellComb.chainSteps l → t.1 ∈ l ∧ t.2 ∈ l := by
          intro l; induction l with
          | nil => intro t ht; simp [CellComb.chainSteps] at ht
          | cons a tl ih =>
            cases tl with
            | nil => intro t ht; simp [CellComb.chainSteps] at ht
            | cons b rest =>
              intro t ht
              simp only [CellComb.chainSteps, List.mem_cons] at ht
              rcases ht with rfl | hrest
              · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem a (List.mem_cons_self ..)⟩
              · obtain ⟨h1, h2⟩ := ih hrest
                exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
        exact hmem_cs _ hsγ
      have hs1_stop : s.1 ∈ stop := by simpa using (List.mem_filter.mp hpair_mem.1).2
      have hs2_stop : s.2 ∈ stop := by simpa using (List.mem_filter.mp hpair_mem.2).2
      obtain ⟨pref, hpref⟩ := isValidFlag_chain_suffix_filter C hsupp hvf hγ₀L ⟨[], rfl⟩
        (fun _ _ => Finset.mem_univ _) (fun p hp x hx => by
          have : p = [] := by
            have := congrArg List.length hp; simp at this; exact this
          simp [this] at hx)
      have hs_in_γ₀ : s ∈ CellComb.chainSteps γ₀ := by
        rw [hpref]; exact chainSteps_append_right pref _ s (by simpa using hsγ)
      exact Or.inr ⟨hs1_stop, hs2_stop, List.mem_flatMap.mpr ⟨γ₀, hγ₀L, hs_in_γ₀⟩⟩
  have hold_step_orth_min : ∀ s ∈ C.allChainSteps, s.1 ∈ stop → s.2 ∈ stop →
      ∀ a ∈ C'.minSet Finset.univ, ∀ b ∈ C'.minSet Finset.univ,
        ⟪v s.2 - v s.1, v' a - v' b⟫ = 0 := by
    intro s hs hs1 hs2 a ha b hb
    have hM_orth : ∀ p ∈ C.minSet F_last, ∀ q ∈ C.minSet F_last,
        ⟪v s.2 - v s.1, v p - v q⟫ = 0 := by
      have hreach : ∀ p ∈ C.minSet F_last,
          ∃ r ∈ C.minSet Finset.univ, ⟪v s.2 - v s.1, v p - v r⟫ = 0 := by
        intro p hp
        rcases (C.mem_minSet_iff F_last p).mp hp with ⟨_, i, hiR, hpΓ⟩ | ⟨γ₀, hγ₀L, hfirst⟩
        · exact ⟨p, C.cluster_mem_minSet_univ hiR hpΓ, by rw [sub_self, inner_zero_right]⟩
        · have hp_mem := (CellComb.firstIn_some_mem hfirst).1
          let r := γ₀.head (C.L_nonempty γ₀ hγ₀L)
          have hr_min : r ∈ C.minSet Finset.univ :=
            (C.mem_minSet_iff Finset.univ r).mpr
              (Or.inr ⟨γ₀, hγ₀L, CellComb.firstIn_univ_head γ₀ (C.L_nonempty γ₀ hγ₀L)⟩)
          have hpref_orth : ∀ (l : List (Fin (n + 1))) (hne : l ≠ []) (q : Fin (n + 1)),
              q ∈ l → (∀ t ∈ CellComb.chainSteps l, t ≠ s) →
              (∀ t ∈ CellComb.chainSteps l, t ∈ C.allChainSteps) →
              ⟪v s.2 - v s.1, v q - v (l.head hne)⟫ = 0 := by
            intro l; induction l with
            | nil => intro hne; exact (hne rfl).elim
            | cons a tl ih =>
              intro _ q hq hne_s hmem_all
              rcases List.mem_cons.mp hq with rfl | hq_tl
              · simp
              · cases tl with
                | nil => exact (List.not_mem_nil hq_tl).elim
                | cons b rest =>
                  have hstep_mem : (a, b) ∈ CellComb.chainSteps (a :: b :: rest) :=
                    List.mem_cons_self ..
                  have h1 : ⟪v s.2 - v s.1, v b - v a⟫ = 0 :=
                    hstep_orth_step s hs (a, b) (hmem_all _ hstep_mem) (hne_s _ hstep_mem).symm
                  have h2 : ⟪v s.2 - v s.1, v q - v b⟫ = 0 :=
                    ih (List.cons_ne_nil b rest) q hq_tl
                      (fun t ht => hne_s t (List.mem_cons_of_mem _ ht))
                      (fun t ht => hmem_all t (List.mem_cons_of_mem _ ht))
                  have heq : v q - v a = (v q - v b) + (v b - v a) := by abel
                  rw [List.head_cons, heq, inner_add_right, h1, h2, add_zero]
          obtain ⟨pref, suff, hdecomp, _, hpref_out⟩ := CellComb.firstIn_eq_some_index hfirst
          let l := pref ++ [p]
          have hl_ne : l ≠ [] := by simp [l]
          have hl_head : l.head hl_ne = r := by
            dsimp only [r]
            have h1 : ∀ (x : List (Fin (n + 1))) (a : Fin (n + 1)) (y : List (Fin (n + 1)))
                (h₁ : x ++ [a] ≠ []) (h₂ : x ++ a :: y ≠ []),
                (x ++ [a]).head h₁ = (x ++ a :: y).head h₂ := by
              intro x a y h₁ h₂; cases x <;> rfl
            have h2 : γ₀ = pref ++ p :: suff := hdecomp
            have hne2 : pref ++ p :: suff ≠ [] := by rw [← h2]; exact C.L_nonempty γ₀ hγ₀L
            have hr_eq : γ₀.head (C.L_nonempty γ₀ hγ₀L) = (pref ++ p :: suff).head hne2 := by
              subst h2; rfl
            rw [hr_eq]
            exact h1 pref p suff hl_ne hne2
          have hsub_cs : ∀ t ∈ CellComb.chainSteps l, t ∈ CellComb.chainSteps γ₀ := by
            intro t ht
            have h1 : ∀ (x y : List (Fin (n + 1))),
                ∀ t ∈ CellComb.chainSteps x, t ∈ CellComb.chainSteps (x ++ y) := by
              intro x y; induction x with
              | nil => intro t ht; simp [CellComb.chainSteps] at ht
              | cons a rest ihx =>
                cases rest with
                | nil => intro t ht; simp [CellComb.chainSteps] at ht
                | cons b tl =>
                  intro t ht
                  simp only [List.cons_append, CellComb.chainSteps, List.mem_cons] at ht ⊢
                  rcases ht with rfl | hr
                  · exact Or.inl rfl
                  · exact Or.inr (ihx t hr)
            rw [hdecomp]
            have : pref ++ p :: suff = (pref ++ [p]) ++ suff := by simp
            rw [this]
            exact h1 l suff t ht
          have hne_s : ∀ t ∈ CellComb.chainSteps l, t ≠ s := by
            intro t ht heq
            subst heq
            have hfst_in_pref : ∀ (x : List (Fin (n + 1))) (z : Fin (n + 1)) {u : Fin (n + 1) × Fin (n + 1)},
                u ∈ CellComb.chainSteps (x ++ [z]) → u.1 ∈ x := by
              intro x z; induction x with
              | nil => intro u hu; simp [CellComb.chainSteps] at hu
              | cons a rest ihx =>
                cases rest with
                | nil =>
                  intro u hu
                  simp only [List.cons_append, List.nil_append, CellComb.chainSteps, List.mem_singleton] at hu
                  rw [hu]; exact List.mem_cons_self ..
                | cons b tl =>
                  intro u hu
                  simp only [List.cons_append, CellComb.chainSteps, List.mem_cons] at hu
                  rcases hu with rfl | hr
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem a (ihx hr)
            exact hpref_out t.1 (hfst_in_pref pref p ht) (hstop_sub_last hs1)
          refine ⟨r, hr_min, ?_⟩
          have h := hpref_orth l hl_ne p (by simp [l]) hne_s
            (fun t ht => List.mem_flatMap.mpr ⟨γ₀, hγ₀L, hsub_cs t ht⟩)
          rwa [hl_head] at h
      intro p hp q hq
      obtain ⟨r₁, hr₁, h1⟩ := hreach p hp
      obtain ⟨r₂, hr₂, h2⟩ := hreach q hq
      have h3 : ⟪v s.2 - v s.1, v r₁ - v r₂⟫ = 0 := hstep_orth_min s hs r₁ hr₁ r₂ hr₂
      have heq : v p - v q = (v p - v r₁) + (v r₁ - v r₂) - (v q - v r₂) := by abel
      rw [heq, inner_sub_right, inner_add_right, h1, h2, h3]; ring
    obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ ∈ C.minSet F_last := by
      obtain ⟨w, hw⟩ := hF_last_acc.2 i₀ hi₀
      exact ⟨w, (C.mem_minSet_iff F_last w).mpr
        (Or.inl ⟨(Finset.mem_inter.mp hw).1, i₀, hi₀, (Finset.mem_inter.mp hw).2⟩)⟩
    have hstop_eq_erase_last : stop = F_last.erase (steps.get last_idx).2 := by
      have haux : ∀ {S st sp}, IsValidFlag C.IsAcceptable β S st sp →
          ∀ hne : sp ≠ [],
            st = (sp.get ⟨sp.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos⟩).1.erase
              (sp.get ⟨sp.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos⟩).2 := by
        intro S st sp hv
        induction hv with
        | stop _ => intro hne; exact (hne rfl).elim
        | @step S st a rest hacc' ha_mem ha_pos hrest ih =>
          intro _
          cases rest with
          | nil =>
            cases hrest with
            | stop _ => simp
          | cons b tl =>
            have h := ih (List.cons_ne_nil b tl)
            simpa [List.length_cons] using h
      exact haux hvf hsteps_ne
    have hu_last_in_Γ₀ : (steps.get last_idx).2 ∈ C.Γ i₀ := by
      obtain ⟨w, hw⟩ := hF_last_acc.2 i₀ hi₀
      have hwF : w ∈ F_last := (Finset.mem_inter.mp hw).1
      have hwΓ : w ∈ C.Γ i₀ := (Finset.mem_inter.mp hw).2
      have hw_not_stop : w ∉ stop := fun h =>
        Finset.notMem_empty w (hdrop ▸ Finset.mem_inter.mpr ⟨h, hwΓ⟩)
      rw [hstop_eq_erase_last] at hw_not_stop
      have hw_eq : w = (steps.get last_idx).2 := by
        by_contra hne; exact hw_not_stop (Finset.mem_erase.mpr ⟨hne, hwF⟩)
      rwa [← hw_eq]
    have hpt : ∀ z ∈ C'.minSet Finset.univ, ⟪v s.2 - v s.1, v' z - v p₀⟫ = 0 := by
      intro z hz
      rcases (C'.mem_minSet_iff Finset.univ z).mp hz with ⟨_, i, hiR', hzΓ'⟩ | ⟨γ, hγL', hfirst⟩
      · have hcond : ¬i = i₀ ∧ i ∈ C.R := by
          have := Finset.mem_erase.mp hiR'; exact ⟨this.1, this.2⟩
        have hzΓ : z ∈ stop ∩ C.Γ i := by simpa [C', childCell, hcond] using hzΓ'
        have hz_stop : z ∈ stop := (Finset.mem_inter.mp hzΓ).1
        have hz_Γ₀ : z ∈ C.Γ i := (Finset.mem_inter.mp hzΓ).2
        have hz_minF : z ∈ C.minSet F_last := (C.mem_minSet_iff F_last z).mpr
          (Or.inl ⟨hstop_sub_last hz_stop, i, Finset.mem_of_mem_erase hiR', hz_Γ₀⟩)
        rw [show v' z = v z from flagVertexMap_of_mem_stop v β hvf hz_stop]
        exact hM_orth z hz_minF p₀ hp₀
      · rcases List.mem_cons.mp hγL' with rfl | hγ_old
        · have hz_head : z = (steps.get last_idx).2 := by
            have hne_rev : (steps.map Prod.snd).reverse ≠ [] := by simp [hsteps_ne]
            have h := (CellComb.firstIn_univ_head (steps.map Prod.snd).reverse hne_rev).symm.trans hfirst
            have hhead := Option.some.inj h
            rw [← hhead]
            simp only [List.head_reverse, List.getLast_eq_getElem, List.getElem_map]
            simp [last_idx, List.get_eq_getElem]
          rw [hz_head, show v' (steps.get last_idx).2 = faceFoot v β F_last from
            flagVertexMap_of_step v β hvf (List.get_mem steps last_idx)]
          have hsub_eq : faceFoot v β F_last - v p₀ = ∑ i ∈ C.minSet F_last, β F_last i • (v i - v p₀) := by
            calc faceFoot v β F_last - v p₀
                = (∑ i, β F_last i • v i) - (∑ i, β F_last i) • v p₀ := by
                    rw [faceFoot, hβ_sum F_last hF_last_acc, one_smul]
              _ = ∑ i, β F_last i • (v i - v p₀) := by
                    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
              _ = ∑ i ∈ C.minSet F_last, β F_last i • (v i - v p₀) :=
                    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
                      rw [hβ_out F_last hF_last_acc i hi, zero_smul]).symm
          rw [hsub_eq, inner_sum]
          exact Finset.sum_eq_zero fun i hi => by rw [real_inner_smul_right, hM_orth i hi p₀ hp₀, mul_zero]
        · have hm := (List.mem_filter.mp hγ_old).1
          obtain ⟨γ₀, hγ₀L, rfl⟩ := List.mem_map.mp hm
          have hz_mem_f := (CellComb.firstIn_some_mem hfirst).1
          have hz_stop : z ∈ stop := by simpa using (List.mem_filter.mp hz_mem_f).2
          have hz_minF : z ∈ C.minSet F_last := by
            refine (C.mem_minSet_iff F_last z).mpr (Or.inr ⟨γ₀, hγ₀L, ?_⟩)
            have haux_first : ∀ (l : List (Fin (n + 1))), (∀ w ∈ l, w ∈ F_last → w ∈ stop) →
                CellComb.firstIn l F_last = CellComb.firstIn (l.filter (fun u => decide (u ∈ stop))) Finset.univ := by
              intro l hl
              induction l with
              | nil => simp [CellComb.firstIn]
              | cons a tl ih =>
                by_cases hastop : a ∈ stop
                · have haF : a ∈ F_last := hstop_sub_last hastop
                  simp [CellComb.firstIn, haF, hastop]
                · have haF : a ∉ F_last := fun h => hastop (hl a (List.mem_cons_self ..) h)
                  rw [CellComb.firstIn, List.find?_cons_of_neg (by simpa using haF),
                      List.filter_cons_of_neg (by simpa using hastop)]
                  exact ih fun w hw => hl w (List.mem_cons_of_mem a hw)
            have hno_del_in_Flast : ∀ w ∈ γ₀, w ∈ F_last → w ∈ stop := by
              intro w hwγ₀ hwF
              rw [hstop_eq_erase_last]
              refine Finset.mem_erase.mpr ⟨?_, hwF⟩
              intro heq; subst heq
              exact C.L_disjoint_Γ γ₀ hγ₀L i₀ _ hwγ₀ hu_last_in_Γ₀
            rw [haux_first γ₀ hno_del_in_Flast]; exact hfirst
          rw [show v' z = v z from flagVertexMap_of_mem_stop v β hvf hz_stop]
          exact hM_orth z hz_minF p₀ hp₀
    have hsub : v' a - v' b = (v' a - v p₀) - (v' b - v p₀) := by abel
    rw [hsub, inner_sub_right, hpt a ha, hpt b hb, sub_self]
  refine ⟨?_, ?_⟩
  ·
    intro s hs a ha b hb
    rcases hstep_cases s hs with ⟨r, hr, hs1, hs2⟩ | ⟨hs1, hs2, hs_old⟩
    · let F₁ := (steps.get r).1
      let F₂ := (steps.get ⟨r.val + 1, hr⟩).1
      have h21 : F₂ ⊆ F₁ := (hnest.2.2 r ⟨r.val + 1, hr⟩ (Nat.lt_succ_self _)).1
      have hlast2 : F_last ⊆ F₂ := hF_last_sub _ (List.get_mem steps ⟨r.val + 1, hr⟩)
      have hacc₁ : C.IsAcceptable F₁ := (hnest.2.1 _ (List.get_mem steps r)).2.1
      have hacc₂ : C.IsAcceptable F₂ := (hnest.2.1 _ (List.get_mem steps ⟨r.val + 1, hr⟩)).2.1
      have hv1 : v' s.1 = faceFoot v β F₂ := by
        rw [hs1]; exact flagVertexMap_of_step v β hvf (List.get_mem steps ⟨r.val + 1, hr⟩)
      have hv2 : v' s.2 = faceFoot v β F₁ := by
        rw [hs2]; exact flagVertexMap_of_step v β hvf (List.get_mem steps r)
      rw [hv1, hv2]
      exact horth_min_of_orth_Flast _ (fun p hp q hq =>
        foot_step_orth v x β h21 (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂) (hlast2 hp) (hlast2 hq))
        a ha b hb
    · rw [show v' s.2 = v s.2 from flagVertexMap_of_mem_stop v β hvf hs2,
          show v' s.1 = v s.1 from flagVertexMap_of_mem_stop v β hvf hs1]
      exact hold_step_orth_min s hs_old hs1 hs2 a ha b hb
  ·
    intro s₁ hs₁ s₂ hs₂ hne12
    rcases hstep_cases s₁ hs₁ with ⟨r₁, hr₁, h1a, h1b⟩ | ⟨h1a, h1b, h1_old⟩
    · let F₁ := (steps.get r₁).1
      let F₂ := (steps.get ⟨r₁.val + 1, hr₁⟩).1
      have h21 : F₂ ⊆ F₁ := (hnest.2.2 r₁ ⟨r₁.val + 1, hr₁⟩ (Nat.lt_succ_self _)).1
      have hlast2 : F_last ⊆ F₂ := hF_last_sub _ (List.get_mem steps ⟨r₁.val + 1, hr₁⟩)
      have hacc₁ : C.IsAcceptable F₁ := (hnest.2.1 _ (List.get_mem steps r₁)).2.1
      have hacc₂ : C.IsAcceptable F₂ := (hnest.2.1 _ (List.get_mem steps ⟨r₁.val + 1, hr₁⟩)).2.1
      have hv1a : v' s₁.1 = faceFoot v β F₂ := by
        rw [h1a]; exact flagVertexMap_of_step v β hvf (List.get_mem steps ⟨r₁.val + 1, hr₁⟩)
      have hv1b : v' s₁.2 = faceFoot v β F₁ := by
        rw [h1b]; exact flagVertexMap_of_step v β hvf (List.get_mem steps r₁)
      rcases hstep_cases s₂ hs₂ with ⟨r₂, hr₂, h2a, h2b⟩ | ⟨h2a, h2b, _⟩
      · have hr_ne : r₁.val ≠ r₂.val := fun heq => hne12 (Prod.ext
          (by rw [h1a, h2a]; exact congrArg Prod.snd (congrArg steps.get (Fin.ext (by dsimp; omega))))
          (by rw [h1b, h2b]; exact congrArg Prod.snd (congrArg steps.get (Fin.ext heq))))
        have hv2a : v' s₂.1 = faceFoot v β (steps.get ⟨r₂.val + 1, hr₂⟩).1 := by
          rw [h2a]; exact flagVertexMap_of_step v β hvf (List.get_mem steps ⟨r₂.val + 1, hr₂⟩)
        have hv2b : v' s₂.2 = faceFoot v β (steps.get r₂).1 := by
          rw [h2b]; exact flagVertexMap_of_step v β hvf (List.get_mem steps r₂)
        rw [hv1a, hv1b, hv2a, hv2b]
        rcases lt_or_gt_of_ne hr_ne with hlt | hgt
        · let F₃ := (steps.get r₂).1
          let F₄ := (steps.get ⟨r₂.val + 1, hr₂⟩).1
          have h32 : F₃ ⊆ F₂ := by
            by_cases heq : r₁.val + 1 = r₂.val
            · have : (⟨r₁.val + 1, hr₁⟩ : Fin steps.length) = r₂ := Fin.ext heq
              simp [F₂, F₃, this]
            · exact (hnest.2.2 ⟨r₁.val + 1, hr₁⟩ r₂ (by dsimp; omega)).1
          have h43 : F₄ ⊆ F₃ := (hnest.2.2 r₂ ⟨r₂.val + 1, hr₂⟩ (Nat.lt_succ_self _)).1
          have hacc₃ : C.IsAcceptable F₃ := (hnest.2.1 _ (List.get_mem steps r₂)).2.1
          have hacc₄ : C.IsAcceptable F₄ := (hnest.2.1 _ (List.get_mem steps ⟨r₂.val + 1, hr₂⟩)).2.1
          obtain ⟨a₀, ha₀⟩ := hacc₄.1
          have hdiff : faceFoot v β F₃ - faceFoot v β F₄ =
              (faceFoot v β F₃ - v a₀) - (faceFoot v β F₄ - v a₀) := by abel
          rw [hdiff, inner_sub_right]
          have hA : ⟪faceFoot v β F₁ - faceFoot v β F₂, faceFoot v β F₃ - v a₀⟫ = 0 :=
            hmem_span (β F₃) (hβ_zero F₃) (hβ_sum F₃ hacc₃) _
              (fun p hp q hq => foot_step_orth v x β h21 (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂) (h32 hp) (h32 hq))
              a₀ (h43 ha₀)
          have hB : ⟪faceFoot v β F₁ - faceFoot v β F₂, faceFoot v β F₄ - v a₀⟫ = 0 :=
            hmem_span (β F₄) (hβ_zero F₄) (hβ_sum F₄ hacc₄) _
              (fun p hp q hq => foot_step_orth v x β h21 (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂) (h32 (h43 hp)) (h32 (h43 hq)))
              a₀ ha₀
          rw [hA, hB, sub_self]
        · let F₃ := (steps.get r₂).1
          let F₄ := (steps.get ⟨r₂.val + 1, hr₂⟩).1
          have h43 : F₄ ⊆ F₃ := (hnest.2.2 r₂ ⟨r₂.val + 1, hr₂⟩ (Nat.lt_succ_self _)).1
          have h14 : F₁ ⊆ F₄ := by
            by_cases heq : r₂.val + 1 = r₁.val
            · have : (⟨r₂.val + 1, hr₂⟩ : Fin steps.length) = r₁ := Fin.ext heq
              simp [F₁, F₄, this]
            · exact (hnest.2.2 ⟨r₂.val + 1, hr₂⟩ r₁ (by dsimp; omega)).1
          have hacc₃ : C.IsAcceptable F₃ := (hnest.2.1 _ (List.get_mem steps r₂)).2.1
          have hacc₄ : C.IsAcceptable F₄ := (hnest.2.1 _ (List.get_mem steps ⟨r₂.val + 1, hr₂⟩)).2.1
          obtain ⟨a₀, ha₀⟩ := hacc₂.1
          rw [real_inner_comm]
          change ⟪faceFoot v β F₃ - faceFoot v β F₄, faceFoot v β F₁ - faceFoot v β F₂⟫ = 0
          have hdiff : faceFoot v β F₁ - faceFoot v β F₂ =
              (faceFoot v β F₁ - v a₀) - (faceFoot v β F₂ - v a₀) := by abel
          rw [hdiff, inner_sub_right]
          have hA : ⟪faceFoot v β F₃ - faceFoot v β F₄, faceFoot v β F₁ - v a₀⟫ = 0 :=
            hmem_span (β F₁) (hβ_zero F₁) (hβ_sum F₁ hacc₁) _
              (fun p hp q hq => foot_step_orth v x β h43 (hβ_orth F₃ hacc₃) (hβ_orth F₄ hacc₄) (h14 hp) (h14 hq))
              a₀ (h21 ha₀)
          have hB : ⟪faceFoot v β F₃ - faceFoot v β F₄, faceFoot v β F₂ - v a₀⟫ = 0 :=
            hmem_span (β F₂) (hβ_zero F₂) (hβ_sum F₂ hacc₂) _
              (fun p hp q hq => foot_step_orth v x β h43 (hβ_orth F₃ hacc₃) (hβ_orth F₄ hacc₄) (h14 (h21 hp)) (h14 (h21 hq)))
              a₀ ha₀
          rw [hA, hB, sub_self]
      · rw [hv1a, hv1b,
            show v' s₂.2 = v s₂.2 from flagVertexMap_of_mem_stop v β hvf h2b,
            show v' s₂.1 = v s₂.1 from flagVertexMap_of_mem_stop v β hvf h2a]
        exact foot_step_orth v x β h21 (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂)
          (hlast2 (hstop_sub_last h2b)) (hlast2 (hstop_sub_last h2a))
    · rcases hstep_cases s₂ hs₂ with ⟨r₂, hr₂, h2a, h2b⟩ | ⟨h2a, h2b, h2_old⟩
      · rw [real_inner_comm]
        let F₁ := (steps.get r₂).1
        let F₂ := (steps.get ⟨r₂.val + 1, hr₂⟩).1
        have h21 : F₂ ⊆ F₁ := (hnest.2.2 r₂ ⟨r₂.val + 1, hr₂⟩ (Nat.lt_succ_self _)).1
        have hlast2 : F_last ⊆ F₂ := hF_last_sub _ (List.get_mem steps ⟨r₂.val + 1, hr₂⟩)
        have hacc₁ : C.IsAcceptable F₁ := (hnest.2.1 _ (List.get_mem steps r₂)).2.1
        have hacc₂ : C.IsAcceptable F₂ := (hnest.2.1 _ (List.get_mem steps ⟨r₂.val + 1, hr₂⟩)).2.1
        rw [show v' s₂.1 = faceFoot v β F₂ by rw [h2a]; exact flagVertexMap_of_step v β hvf (List.get_mem steps ⟨r₂.val + 1, hr₂⟩),
            show v' s₂.2 = faceFoot v β F₁ by rw [h2b]; exact flagVertexMap_of_step v β hvf (List.get_mem steps r₂),
            show v' s₁.2 = v s₁.2 from flagVertexMap_of_mem_stop v β hvf h1b,
            show v' s₁.1 = v s₁.1 from flagVertexMap_of_mem_stop v β hvf h1a]
        exact foot_step_orth v x β h21 (hβ_orth F₁ hacc₁) (hβ_orth F₂ hacc₂)
          (hlast2 (hstop_sub_last h1b)) (hlast2 (hstop_sub_last h1a))
      · rw [show v' s₁.2 = v s₁.2 from flagVertexMap_of_mem_stop v β hvf h1b,
            show v' s₁.1 = v s₁.1 from flagVertexMap_of_mem_stop v β hvf h1a,
            show v' s₂.2 = v s₂.2 from flagVertexMap_of_mem_stop v β hvf h2b,
            show v' s₂.1 = v s₂.1 from flagVertexMap_of_mem_stop v β hvf h2a]
        exact hstep_orth_step s₁ h1_old s₂ h2_old hne12
end OrthoDev
end
section
namespace OrthoDev
open Set Finset Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000 in
lemma isValidFlag_congr_support {n : ℕ}
    (acc : Finset (Fin (n + 1)) → Prop)
    {β₁ β₂ : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ}
    (hsupp : ∀ F, acc F → ∀ u, 0 < β₁ F u ↔ 0 < β₂ F u)
    {S stop : Finset (Fin (n + 1))}
    {steps : List (Finset (Fin (n + 1)) × Fin (n + 1))}
    (hv : IsValidFlag acc β₁ S stop steps) :
    IsValidFlag acc β₂ S stop steps := by
  induction hv with
  | stop h => exact IsValidFlag.stop h
  | step hacc ha_mem ha_pos _ ih =>
    exact IsValidFlag.step hacc ha_mem ((hsupp _ hacc _).mp ha_pos) ih
set_option maxHeartbeats 5000000 in
lemma ortho_path_subseq {d L p : ℕ} (o : Fin (L + 1) → E d)
    (ho_ne : ∀ k : Fin L, o k.succ - o k.castSucc ≠ 0)
    (ho_orth : ∀ k₁ k₂ : Fin L, k₁ ≠ k₂ →
      ⟪o k₁.succ - o k₁.castSucc, o k₂.succ - o k₂.castSucc⟫ = 0)
    (idx : Fin (p + 1) → Fin (L + 1))
    (hmono : StrictMono idx) :
    (∀ k : Fin p, o (idx k.succ) - o (idx k.castSucc) ≠ 0) ∧
    (∀ k₁ k₂ : Fin p, k₁ ≠ k₂ →
      ⟪o (idx k₁.succ) - o (idx k₁.castSucc), o (idx k₂.succ) - o (idx k₂.castSucc)⟫ = 0) := by
  have htelescope : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ L),
      o ⟨b, by omega⟩ - o ⟨a, by omega⟩ =
        ∑ m ∈ Finset.Ico a b, (if hm : m < L then o ⟨m + 1, by omega⟩ - o ⟨m, by omega⟩ else 0) := by
    intro a b hab hb
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hle : a ≤ b := by omega
        have hbL : b < L := by omega
        rw [Finset.sum_Ico_succ_top hle, dif_pos hbL, ← ih hle (by omega)]
        abel
  have hinner_Ico : ∀ (a₁ b₁ a₂ b₂ : ℕ) (h1 : a₁ ≤ b₁) (hb1 : b₁ ≤ L) (h2 : a₂ ≤ b₂) (hb2 : b₂ ≤ L),
      Disjoint (Finset.Ico a₁ b₁) (Finset.Ico a₂ b₂) →
      ⟪o ⟨b₁, by omega⟩ - o ⟨a₁, by omega⟩, o ⟨b₂, by omega⟩ - o ⟨a₂, by omega⟩⟫ = 0 := by
    intro a₁ b₁ a₂ b₂ h1 hb1 h2 hb2 hdisj
    rw [htelescope a₁ b₁ h1 hb1, htelescope a₂ b₂ h2 hb2, sum_inner]
    refine Finset.sum_eq_zero fun m₁ hm₁ => ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
    have hm₁L : m₁ < L := by have := (Finset.mem_Ico.mp hm₁).2; omega
    have hm₂L : m₂ < L := by have := (Finset.mem_Ico.mp hm₂).2; omega
    have hne : m₁ ≠ m₂ := fun heq => Finset.disjoint_left.mp hdisj hm₁ (heq ▸ hm₂)
    rw [dif_pos hm₁L, dif_pos hm₂L]
    exact ho_orth ⟨m₁, hm₁L⟩ ⟨m₂, hm₂L⟩ (fun h => hne (congrArg Fin.val h))
  refine ⟨?_, ?_⟩
  · intro k h0
    have hlt : (idx k.castSucc).val < (idx k.succ).val := hmono (by simp)
    have hle : (idx k.castSucc).val ≤ (idx k.succ).val := hlt.le
    have hbd : (idx k.succ).val ≤ L := Nat.le_of_lt_succ (idx k.succ).isLt
    let m₀ := (idx k.castSucc).val
    have hm₀L : m₀ < L := by omega
    have hm₀_mem : m₀ ∈ Finset.Ico (idx k.castSucc).val (idx k.succ).val :=
      Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
    have hinner : ⟪o ⟨m₀ + 1, by omega⟩ - o ⟨m₀, by omega⟩, o (idx k.succ) - o (idx k.castSucc)⟫ =
        ‖o ⟨m₀ + 1, by omega⟩ - o ⟨m₀, by omega⟩‖ ^ 2 := by
      have heq := htelescope (idx k.castSucc).val (idx k.succ).val hle hbd
      rw [show o (idx k.succ) - o (idx k.castSucc) =
            o ⟨(idx k.succ).val, by omega⟩ - o ⟨(idx k.castSucc).val, by omega⟩ by rfl,
          heq, inner_sum]
      rw [Finset.sum_eq_single m₀]
      · rw [dif_pos hm₀L, real_inner_self_eq_norm_sq]
      · intro m hm hne
        have hmL : m < L := by have := (Finset.mem_Ico.mp hm).2; omega
        rw [dif_pos hmL]
        exact ho_orth ⟨m₀, hm₀L⟩ ⟨m, hmL⟩ (fun h => hne (congrArg Fin.val h).symm)
      · intro hn; exact (hn hm₀_mem).elim
    rw [h0, inner_zero_right] at hinner
    have hzero : o ⟨m₀ + 1, by omega⟩ - o ⟨m₀, by omega⟩ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hinner.symm)
    exact ho_ne ⟨m₀, hm₀L⟩ hzero
  · intro k₁ k₂ hne
    have hdisj : Disjoint (Finset.Ico (idx k₁.castSucc).val (idx k₁.succ).val)
        (Finset.Ico (idx k₂.castSucc).val (idx k₂.succ).val) := by
      refine Finset.disjoint_left.mpr fun m hm1 hm2 => ?_
      have ⟨h1l, h1u⟩ := Finset.mem_Ico.mp hm1
      have ⟨h2l, h2u⟩ := Finset.mem_Ico.mp hm2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have : (idx k₁.succ).val ≤ (idx k₂.castSucc).val :=
          hmono.monotone (show k₁.succ ≤ k₂.castSucc by simp [Fin.le_def]; omega)
        omega
      · have : (idx k₂.succ).val ≤ (idx k₁.castSucc).val :=
          hmono.monotone (show k₂.succ ≤ k₁.castSucc by simp [Fin.le_def]; omega)
        omega
    exact hinner_Ico _ _ _ _ (hmono (by simp)).le (Nat.le_of_lt_succ (idx k₁.succ).isLt)
      (hmono (by simp)).le (Nat.le_of_lt_succ (idx k₂.succ).isLt) hdisj
set_option maxHeartbeats 5000000 in
lemma c_ord_subset {d n : ℕ} (c : Fin (n + 1) → E d)
    {Γ Γ' : Finset (Fin (n + 1))} (hsub : Γ' ⊆ Γ) (hΓ'_ne : Γ'.Nonempty)
    (e : Fin Γ.card ≃ {x : Fin (n + 1) // x ∈ Γ})
    (he_ne : ∀ k : Fin (Γ.card - 1),
      c (e ⟨k.val + 1, by omega⟩).val - c (e ⟨k.val, by omega⟩).val ≠ 0)
    (he_orth : ∀ k₁ k₂ : Fin (Γ.card - 1), k₁ ≠ k₂ →
      ⟪c (e ⟨k₁.val + 1, by omega⟩).val - c (e ⟨k₁.val, by omega⟩).val,
       c (e ⟨k₂.val + 1, by omega⟩).val - c (e ⟨k₂.val, by omega⟩).val⟫ = 0) :
    ∃ e' : Fin Γ'.card ≃ {x : Fin (n + 1) // x ∈ Γ'},
      (∀ k : Fin (Γ'.card - 1),
        c (e' ⟨k.val + 1, by omega⟩).val - c (e' ⟨k.val, by omega⟩).val ≠ 0) ∧
      (∀ k₁ k₂ : Fin (Γ'.card - 1), k₁ ≠ k₂ →
        ⟪c (e' ⟨k₁.val + 1, by omega⟩).val - c (e' ⟨k₁.val, by omega⟩).val,
         c (e' ⟨k₂.val + 1, by omega⟩).val - c (e' ⟨k₂.val, by omega⟩).val⟫ = 0) := by
  let S : Finset (Fin Γ.card) := Finset.univ.filter (fun k => (e k).val ∈ Γ')
  have hS_card : S.card = Γ'.card := by
    refine Finset.card_bij (fun k _ => (e k).val) ?_ ?_ ?_
    · intro k hk; exact (Finset.mem_filter.mp hk).2
    · intro k₁ _ k₂ _ heq; exact e.injective (Subtype.ext heq)
    · intro x hx
      refine ⟨e.symm ⟨x, hsub hx⟩, ?_, by simp⟩
      simp [S, hx]
  have hΓ_pos : 0 < Γ.card := Finset.card_pos.mpr (hΓ'_ne.mono hsub)
  have hΓ'_pos : 0 < Γ'.card := Finset.card_pos.mpr hΓ'_ne
  let iso : Fin Γ'.card ≃o S := S.orderIsoOfFin hS_card
  let e' : Fin Γ'.card ≃ {x : Fin (n + 1) // x ∈ Γ'} :=
    { toFun := fun k => ⟨(e (iso k).val).val, (Finset.mem_filter.mp (iso k).property).2⟩
      invFun := fun x => iso.symm ⟨e.symm ⟨x.val, hsub x.property⟩, by simp [S, x.property]⟩
      left_inv := fun k => by simp
      right_inv := fun x => by simp }
  let L := Γ.card - 1
  let p := Γ'.card - 1
  let o : Fin (L + 1) → E d := fun k => c (e ⟨k.val, by omega⟩).val
  let idx : Fin (p + 1) → Fin (L + 1) := fun k => ⟨(iso ⟨k.val, by omega⟩).val.val, by omega⟩
  have hmono : StrictMono idx := fun a b hab => by
    have hlt_val : a.val < b.val := hab
    have h1 : (⟨a.val, by omega⟩ : Fin Γ'.card) < ⟨b.val, by omega⟩ := hlt_val
    exact iso.strictMono h1
  have hsub_ortho := ortho_path_subseq o he_ne he_orth idx hmono
  refine ⟨e', ?_, ?_⟩
  · intro k; exact hsub_ortho.1 k
  · intro k₁ k₂ hne; exact hsub_ortho.2 k₁ k₂ hne
set_option maxHeartbeats 5000000 in
lemma exists_subseq_of_filter_map {α : Type*} (L : List (List α)) (p : α → Bool) :
    let L_old := (L.map (fun γ => γ.filter p)).filter (fun γ => !γ.isEmpty)
    ∃ f : Fin L_old.length → Fin L.length,
      StrictMono f ∧
      ∀ idx : Fin L_old.length, L_old.get idx = (L.get (f idx)).filter p := by
  induction L with
  | nil =>
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | cons hd tl ih =>
    obtain ⟨f_tl, hmono_tl, hget_tl⟩ := ih
    have haux : ∀ (x : List α) (xs : List (List α)),
        (List.map (fun γ => γ.filter p) (x :: xs)).filter (fun γ => !γ.isEmpty) =
        if (!(x.filter p).isEmpty) = true then
          x.filter p :: (xs.map (fun γ => γ.filter p)).filter (fun γ => !γ.isEmpty)
        else
          (xs.map (fun γ => γ.filter p)).filter (fun γ => !γ.isEmpty) := by
      intro x xs
      simp only [List.map_cons, List.filter_cons]
    by_cases hne : (!(hd.filter p).isEmpty) = true
    · have heq : (List.map (fun γ => γ.filter p) (hd :: tl)).filter (fun γ => !γ.isEmpty) =
          hd.filter p :: (tl.map (fun γ => γ.filter p)).filter (fun γ => !γ.isEmpty) := by
        rw [haux hd tl, if_pos hne]
      let f : Fin ((hd.filter p :: (tl.map (fun γ => γ.filter p)).filter (fun γ => !γ.isEmpty)).length) →
          Fin ((hd :: tl).length) := Fin.cases 0 (fun i => (f_tl i).succ)
      refine ⟨fun i => f (i.cast (congrArg List.length heq)), ?_, ?_⟩
      · intro i j hij
        show f (i.cast (congrArg List.length heq)) < f (j.cast (congrArg List.length heq))
        have hij' : i.cast (congrArg List.length heq) < j.cast (congrArg List.length heq) := hij
        generalize i.cast (congrArg List.length heq) = i' at hij' ⊢
        generalize j.cast (congrArg List.length heq) = j' at hij' ⊢
        cases i' using Fin.cases with
        | zero =>
          cases j' using Fin.cases with
          | zero => exact (lt_irrefl _ hij').elim
          | succ j'' => exact Fin.succ_pos _
        | succ i'' =>
          cases j' using Fin.cases with
          | zero => exact (Nat.not_lt_zero _ hij').elim
          | succ j'' => exact Fin.succ_lt_succ_iff.mpr (hmono_tl (Fin.succ_lt_succ_iff.mp hij'))
      · intro i
        have hget_cast : ∀ (l₁ l₂ : List (List α)) (hl : l₁ = l₂) (k : Fin l₁.length),
            l₁.get k = l₂.get (k.cast (congrArg List.length hl)) := by
          intro l₁ l₂ hl k; subst hl; rfl
        rw [hget_cast _ _ heq i]
        change (hd.filter p :: (tl.map (fun γ => γ.filter p)).filter (fun γ => !γ.isEmpty)).get
            (i.cast (congrArg List.length heq)) =
          ((hd :: tl).get (f (i.cast (congrArg List.length heq)))).filter p
        generalize i.cast (congrArg List.length heq) = i'
        cases i' using Fin.cases with
        | zero => rfl
        | succ i'' => exact hget_tl i''
    · have heq : (List.map (fun γ => γ.filter p) (hd :: tl)).filter (fun γ => !γ.isEmpty) =
          (tl.map (fun γ => γ.filter p)).filter (fun γ => !γ.isEmpty) := by
        rw [haux hd tl, if_neg hne]
      refine ⟨fun i => (f_tl (i.cast (congrArg List.length heq))).succ, ?_, ?_⟩
      · intro i j hij
        exact Fin.succ_lt_succ_iff.mpr (hmono_tl hij)
      · intro i
        have hget_cast : ∀ (l₁ l₂ : List (List α)) (hl : l₁ = l₂) (k : Fin l₁.length),
            l₁.get k = l₂.get (k.cast (congrArg List.length hl)) := by
          intro l₁ l₂ hl k; subst hl; rfl
        rw [hget_cast _ _ heq i]
        exact hget_tl (i.cast (congrArg List.length heq))
set_option maxHeartbeats 5000000 in
theorem CompatSeq.eventually_dissectable {d n ℓ : ℕ} (S : CompatSeq d n ℓ)
    (hb_orth : ∀ i j : Fin ℓ, i ≠ j →
      ⟪S.b i.succ - S.b i.castSucc, S.b j.succ - S.b j.castSucc⟫ = 0)
    (hb_ne : ∀ i : Fin ℓ, S.b i.succ - S.b i.castSucc ≠ 0)
    (hfoot : ∀ i₁ ∈ S.C.R, ∀ i₂ ∈ S.C.R,
      ⟪(∑ i : Fin (ℓ + 1), ((ℓ : ℝ) + 1)⁻¹ • S.b i) -
       (∑ i ∈ S.C.R, S.lam i • S.b i), S.b i₁ - S.b i₂⟫ = 0) :
    ∀ᶠ j in atTop, HasRelOrthoDissection (m := n) (convexHull ℝ (Set.range (S.v j))) := by
  suffices h : ∀ k : ℕ, ∀ (S : CompatSeq d n ℓ), S.C.R.card = k →
      (∀ i j : Fin ℓ, i ≠ j → ⟪S.b i.succ - S.b i.castSucc, S.b j.succ - S.b j.castSucc⟫ = 0) →
      (∀ i : Fin ℓ, S.b i.succ - S.b i.castSucc ≠ 0) →
      (∀ i₁ ∈ S.C.R, ∀ i₂ ∈ S.C.R,
        ⟪(∑ i : Fin (ℓ + 1), ((ℓ : ℝ) + 1)⁻¹ • S.b i) -
         (∑ i ∈ S.C.R, S.lam i • S.b i), S.b i₁ - S.b i₂⟫ = 0) →
      ∀ᶠ j in atTop, HasRelOrthoDissection (m := n) (convexHull ℝ (Set.range (S.v j))) by
    exact h S.C.R.card S rfl hb_orth hb_ne hfoot
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hk hb_orth hb_ne hfoot
    by_cases hR : S.C.R.Nonempty
    · classical
      let hcentre := S.centre_lemma
      let Pβ : ℕ → (Finset (Fin (n + 1)) → Fin (n + 1) → ℝ) → Prop := fun j βF =>
        (∀ F, S.C.IsAcceptable F → ∀ a ∈ S.C.minSet F, 0 < βF F a) ∧
        (∀ F, S.C.IsAcceptable F → ∀ a ∉ S.C.minSet F, βF F a = 0) ∧
        (∀ F, S.C.IsAcceptable F → ∑ a : Fin (n + 1), βF F a = 1) ∧
        (∀ F, S.C.IsAcceptable F → ∀ a ∈ F, ∀ b ∈ F,
          ⟪S.x_seq j - faceFoot (S.v j) βF F, S.v j a - S.v j b⟫ = 0)
      let βj : ℕ → Finset (Fin (n + 1)) → Fin (n + 1) → ℝ := fun j F =>
        if hj : ∃ βF, Pβ j βF then
          if S.C.IsAcceptable F then hj.choose F else 0
        else 0
      have hβj_ev : ∀ᶠ j in atTop, Pβ j (βj j) := by
        filter_upwards [hcentre] with j hj
        have hex : ∃ βF, Pβ j βF := hj
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro F hF a ha; simpa [βj, dif_pos hex, if_pos hF] using hex.choose_spec.1 F hF a ha
        · intro F hF a ha; simpa [βj, dif_pos hex, if_pos hF] using hex.choose_spec.2.1 F hF a ha
        · intro F hF; simpa [βj, dif_pos hex, if_pos hF] using hex.choose_spec.2.2.1 F hF
        · intro F hF a ha b hb
          have hff : faceFoot (S.v j) (βj j) F = faceFoot (S.v j) hex.choose F := by
            simp [faceFoot, βj, dif_pos hex, if_pos hF]
          rw [hff]; exact hex.choose_spec.2.2.2 F hF a ha b hb
      have hβj_zero : ∀ j F u, u ∉ F → βj j F u = 0 := fun j F u hu => by
        by_cases hex : ∃ βF, Pβ j βF
        · by_cases hF : S.C.IsAcceptable F
          · simpa [βj, dif_pos hex, if_pos hF] using
              hex.choose_spec.2.1 F hF u fun hm => hu (S.C.minSet_subset F hm)
          · simp [βj, dif_pos hex, if_neg hF]
        · simp [βj, dif_neg hex]
      let β₀ : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ := fun F u =>
        if u ∈ S.C.minSet F then 1 else 0
      have hsupp_ev : ∀ᶠ j in atTop, ∀ F, S.C.IsAcceptable F → ∀ u,
          0 < βj j F u ↔ 0 < β₀ F u := by
        filter_upwards [hβj_ev] with j hj F hF u
        dsimp only [β₀]
        by_cases hu : u ∈ S.C.minSet F
        · simp [if_pos hu, hj.1 F hF u hu]
        · simp [if_neg hu, hj.2.1 F hF u hu]
      obtain ⟨ι, flags, hvalid₀, hinj₀, hcomplete₀⟩ := exists_enum_isValidFlag S.C.IsAcceptable β₀
      have hacc_univ : S.C.IsAcceptable Finset.univ :=
        ⟨⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_univ _⟩, fun i hi => by
          simpa using S.C.Γ_nonempty i hi⟩
      let b_bar : E d := ∑ i : Fin (ℓ + 1), ((ℓ : ℝ) + 1)⁻¹ • S.b i
      let a_R : E d := ∑ i ∈ S.C.R, S.lam i • S.b i
      have ⟨ho_ne, ho_orth⟩ := S.ho_orth_nonempty hR
      have hflag_ev : ∀ a : Fin ι,
          ∀ᶠ j in atTop,
            HasRelOrthoDissection (m := n)
              (convexHull ℝ (Set.range (flagVertexMap (S.v j) (βj j) (flags a).2))) := by
        intro a
        set stop := (flags a).1
        set steps := (flags a).2
        have hvf₀ : IsValidFlag S.C.IsAcceptable β₀ Finset.univ stop steps := hvalid₀ a
        have hsupp₀ : ∀ F, S.C.IsAcceptable F → ∀ u, 0 < β₀ F u ↔ u ∈ S.C.minSet F :=
          fun F _ u => by dsimp only [β₀]; by_cases hu : u ∈ S.C.minSet F <;> simp [hu]
        obtain ⟨i₀, hi₀, hdrop, hkeep⟩ :=
          CellComb.flag_stop_drops_one_cluster S.C hR hsupp₀ hacc_univ hvf₀
        let C' := childCell S.C hacc_univ hvf₀ i₀ hi₀ hdrop hkeep
        have hcard_lt : C'.R.card < k := by
          rw [← hk]; exact childCell_R_card_lt S.C hacc_univ hvf₀ i₀ hi₀ hdrop hkeep
        let p_stop : Fin (n + 1) → Bool := fun u => decide (u ∈ stop)
        obtain ⟨f_old, hf_mono, hf_get⟩ := exists_subseq_of_filter_map S.C.L p_stop
        let L_old := (S.C.L.map (fun γ => γ.filter p_stop)).filter (fun γ => !γ.isEmpty)
        have hC'L_len : C'.L.length = L_old.length + 1 := rfl
        let u' : Fin C'.L.length → E d :=
          fun idx => (Fin.cons a_R (fun i : Fin L_old.length => S.u (f_old i)) : Fin (L_old.length + 1) → E d) (idx.cast hC'L_len)
        let v' : ℕ → Fin (n + 1) → E d := fun j => flagVertexMap (S.v j) (βj j) steps
        have hlim_chain : ∀ idx : Fin C'.L.length, ∀ z ∈ C'.L.get idx,
            Tendsto (fun j => v' j z) atTop (𝓝 (u' idx)) := by
          intro idx z hz
          cases hidx : idx.cast hC'L_len using Fin.cases with
          | zero =>
            have hu'0 : u' idx = a_R := by simp [u', hidx]
            rw [hu'0]
            have hz_del : z ∈ steps.map Prod.snd := by
              have hval : idx.val = 0 := by have := congrArg Fin.val hidx; simpa using this
              have hz0 : z ∈ C'.L.get ⟨0, by rw [hC'L_len]; omega⟩ := by
                have : idx = ⟨0, by rw [hC'L_len]; omega⟩ := Fin.ext hval
                rwa [← this]
              exact List.mem_reverse.mp (by simpa [C', childCell] using hz0)
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz_del
            have hnest := isValidFlag_steps_nested hvf₀
            have hacc_p : S.C.IsAcceptable p.1 := (hnest.2.1 p hp).2.1
            have hfoot_lim : Tendsto (fun j => faceFoot (S.v j) (βj j) p.1) atTop (𝓝 a_R) :=
              S.faceFoot_tendsto_aR hR p.1 hacc_p βj
                (Filter.Eventually.of_forall fun j i hi => hβj_zero j p.1 i hi)
                (hβj_ev.mono fun j hj => hj.2.2.1 p.1 hacc_p)
                (hβj_ev.mono fun j hj => hj.2.2.2 p.1 hacc_p)
            refine hfoot_lim.congr' ?_
            filter_upwards [hsupp_ev] with j hsuppj
            exact (flagVertexMap_of_step (S.v j) (βj j) (isValidFlag_congr_support _ (fun F hF u => (hsuppj F hF u).symm) hvf₀) hp).symm
          | succ i' =>
            have hget_eq : C'.L.get idx = L_old.get i' := by
              have hval : idx.val = i'.val + 1 := by
                have := congrArg Fin.val hidx; simpa using this
              rw [List.get_eq_getElem, List.get_eq_getElem]
              simp only [C', childCell, L_old, p_stop, hval, List.getElem_cons_succ]
            rw [hget_eq, hf_get i'] at hz
            have hz_orig : z ∈ S.C.L.get (f_old i') := List.mem_of_mem_filter hz
            have hz_stop : z ∈ stop := by simpa [p_stop] using (List.mem_filter.mp hz).2
            have hu'_eq : u' idx = S.u (f_old i') := by simp [u', hidx]
            rw [hu'_eq]
            refine (S.hv_chain_lim (f_old i') z hz_orig).congr' ?_
            filter_upwards [hsupp_ev] with j hsuppj
            exact (flagVertexMap_of_mem_stop (S.v j) (βj j) (isValidFlag_congr_support _ (fun F hF u => (hsuppj F hF u).symm) hvf₀) hz_stop).symm
        have horth_ev : ∀ᶠ j in atTop,
            (∀ s ∈ C'.allChainSteps,
              ∀ a₁ ∈ C'.minSet Finset.univ, ∀ b₁ ∈ C'.minSet Finset.univ,
                ⟪v' j s.2 - v' j s.1, v' j a₁ - v' j b₁⟫ = 0) ∧
            (∀ s₁ ∈ C'.allChainSteps, ∀ s₂ ∈ C'.allChainSteps,
              s₁ ≠ s₂ → ⟪v' j s₁.2 - v' j s₁.1, v' j s₂.2 - v' j s₂.1⟫ = 0) := by
          filter_upwards [hβj_ev, hsupp_ev] with j hj hsuppj
          have hvfj := isValidFlag_congr_support _ (fun F hF u => (hsuppj F hF u).symm) hvf₀
          exact childCell_step_orth S.C (S.v j) (S.x_seq j) (βj j)
            hj.1 (hβj_zero j) hj.2.1 hj.2.2.1 hj.2.2.2
            (S.hstep_orth_min j) (S.hstep_orth_step j) hacc_univ hvfj i₀ hi₀ hdrop hkeep
        have hv'_aff : ∀ᶠ j in atTop, AffineIndependent ℝ (v' j) := by
          filter_upwards [S.hv_aff, hβj_ev, hsupp_ev] with j hvj hj hsuppj
          exact affineIndependent_flagVertexMap hvj (hβj_zero j) hj.2.2.1
            (isValidFlag_congr_support _ (fun F hF u => (hsuppj F hF u).symm) hvf₀)
        let idx_map : Fin (L_old.length + 1) → Fin (S.C.L.length + 1) :=
          Fin.cases 0 (fun i => (f_old i).succ)
        have hidx_mono : StrictMono idx_map := by
          intro x y hxy
          cases x using Fin.cases with
          | zero =>
            cases y using Fin.cases with
            | zero => exact (lt_irrefl _ hxy).elim
            | succ y' => exact Fin.succ_pos _
          | succ x' =>
            cases y using Fin.cases with
            | zero => exact (Nat.not_lt_zero _ hxy).elim
            | succ y' =>
              exact Fin.succ_lt_succ_iff.mpr (hf_mono (Fin.succ_lt_succ_iff.mp hxy))
        have ho_sub := ortho_path_subseq (Fin.cons a_R S.u) ho_ne ho_orth idx_map hidx_mono
        by_cases hR' : C'.R.Nonempty
        ·
          obtain ⟨lam', hlam'_pos, hlam'_out, hlam'_sum_univ, hlam'_orth⟩ :=
            orthoscheme_barycentre_foot_pos S.b hb_orth hb_ne C'.R hR'
          have hlam'_sum : ∑ i ∈ C'.R, lam' i = 1 := by
            rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hlam'_out i hi]
            exact hlam'_sum_univ
          let a_R' : E d := ∑ i ∈ C'.R, lam' i • S.b i
          have ha_R'_eq : ∑ i : Fin (ℓ + 1), lam' i • S.b i = a_R' :=
            (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [hlam'_out i hi, zero_smul]).symm
          have hfoot' : ∀ i₁ ∈ C'.R, ∀ i₂ ∈ C'.R, ⟪b_bar - a_R', S.b i₁ - S.b i₂⟫ = 0 := fun i₁ hi₁ i₂ hi₂ => by
            simpa only [b_bar, ha_R'_eq] using hlam'_orth i₁ hi₁ i₂ hi₂
          have ha_diff_orth_b : ∀ i₁ ∈ C'.R, ∀ i₂ ∈ C'.R, ⟪S.b i₁ - S.b i₂, a_R - a_R'⟫ = 0 := by
            intro i₁ hi₁ i₂ hi₂
            rw [real_inner_comm]
            have hdecomp : a_R - a_R' = (b_bar - a_R') - (b_bar - a_R) := by abel
            rw [hdecomp, inner_sub_left, hfoot' i₁ hi₁ i₂ hi₂,
              hfoot i₁ (Finset.mem_of_mem_erase hi₁) i₂ (Finset.mem_of_mem_erase hi₂), sub_self]
          have hlam'_sum_R : ∑ i ∈ S.C.R, lam' i = 1 := by
            rw [← Finset.sum_subset (Finset.erase_subset i₀ S.C.R) fun i _ hi => hlam'_out i hi]
            exact hlam'_sum
          have haR'_R : ∑ i ∈ S.C.R, lam' i • S.b i = a_R' :=
            (Finset.sum_subset (Finset.erase_subset i₀ S.C.R) fun i _ hi => by
              rw [hlam'_out i hi, zero_smul]).symm
          have ha_diff_in_span : ∀ (y : E d), (∀ i₁ ∈ S.C.R, ∀ i₂ ∈ S.C.R, ⟪S.b i₁ - S.b i₂, y⟫ = 0) →
              ⟪a_R - a_R', y⟫ = 0 := by
            intro y hy
            have heq : a_R - a_R' = ∑ i ∈ S.C.R, (S.lam i - lam' i) • (S.b i - S.b i₀) := by
              have hsub_sum : ∑ i ∈ S.C.R, (S.lam i - lam' i) = 0 := by
                rw [Finset.sum_sub_distrib, S.hlam_sum, hlam'_sum_R, sub_self]
              calc a_R - a_R'
                  = ∑ i ∈ S.C.R, S.lam i • S.b i - ∑ i ∈ S.C.R, lam' i • S.b i := by rw [haR'_R]
                _ = ∑ i ∈ S.C.R, (S.lam i - lam' i) • S.b i := by
                      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => (sub_smul ..).symm
                _ = ∑ i ∈ S.C.R, (S.lam i - lam' i) • S.b i -
                    (∑ i ∈ S.C.R, (S.lam i - lam' i)) • S.b i₀ := by
                      rw [hsub_sum, zero_smul, sub_zero]
                _ = ∑ i ∈ S.C.R, (S.lam i - lam' i) • (S.b i - S.b i₀) := by
                      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
                      exact Finset.sum_congr rfl fun i _ => (smul_sub ..).symm
            rw [heq, sum_inner]
            exact Finset.sum_eq_zero fun i hi => by
              rw [real_inner_smul_left, hy i hi i₀ hi₀, mul_zero]
          have ha_diff_ne : a_R - a_R' ≠ 0 := by
            intro h0
            let w : {i : Fin (ℓ + 1) // i ∈ S.C.R} → ℝ := fun i => S.lam i.val - lam' i.val
            have hw_sum : ∑ i : {i : Fin (ℓ + 1) // i ∈ S.C.R}, w i = 0 := by
              dsimp only [w]
              rw [Finset.sum_coe_sort S.C.R (fun i => S.lam i - lam' i), Finset.sum_sub_distrib,
                S.hlam_sum, hlam'_sum_R, sub_self]
            have hw_vsum : (Finset.univ.weightedVSub fun i : {i : Fin (ℓ + 1) // i ∈ S.C.R} => S.b i.val) w = 0 := by
              rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum (0 : E d)]
              simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero]
              dsimp only [w]
              rw [Finset.sum_coe_sort S.C.R (fun i => (S.lam i - lam' i) • S.b i)]
              have heq : ∑ i ∈ S.C.R, (S.lam i - lam' i) • S.b i = a_R - a_R' := by
                rw [← haR'_R, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun i _ => sub_smul ..
              rwa [heq]
            have hw0 := (affineIndependent_iff_of_fintype ℝ _).mp S.hb_aff w hw_sum hw_vsum ⟨i₀, hi₀⟩
            have hi₀_out : i₀ ∉ C'.R := Finset.notMem_erase i₀ S.C.R
            have : S.lam i₀ = 0 := by simpa [w, hlam'_out i₀ hi₀_out] using hw0
            linarith [S.hlam_pos i₀ hi₀]
          obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp horth_ev
          obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hsupp_ev
          obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hv'_aff
          let N := max N₁ (max N₂ N₃)
          have hmem_stop_of_Γ' : ∀ {i x}, i ∈ C'.R → x ∈ C'.Γ i → x ∈ stop ∧ x ∈ S.C.Γ i := by
            intro i x hi hx
            have hcond : ¬i = i₀ ∧ i ∈ S.C.R := by
              have := Finset.mem_erase.mp hi; exact ⟨this.1, this.2⟩
            exact Finset.mem_inter.mp (by simpa [C', childCell, hcond] using hx)
          have ha_diff_orth_O' : ∀ m : Fin L_old.length,
              ⟪a_R - a_R', (Fin.cons a_R S.u : Fin (S.C.L.length + 1) → E d) (idx_map m.succ) -
                (Fin.cons a_R S.u : Fin (S.C.L.length + 1) → E d) (idx_map m.castSucc)⟫ = 0 := by
            intro m
            refine ha_diff_in_span _ fun i₁ hi₁ i₂ hi₂ => ?_
            rcases Nat.eq_zero_or_pos m.val with hm0 | hmp
            · have hm_eq : m.castSucc = (0 : Fin (L_old.length + 1)) := Fin.ext hm0
              have hm_succ : idx_map m.succ = (f_old ⟨m.val, m.isLt⟩).succ := rfl
              rw [hm_eq, hm_succ]
              simpa [idx_map] using S.hbo_orth hR i₁ hi₁ i₂ hi₂ (f_old ⟨m.val, m.isLt⟩)
            · have hsub_lt : m.val - 1 < L_old.length := Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt
              have hm_cast : idx_map m.castSucc = (f_old ⟨m.val - 1, hsub_lt⟩).succ := by
                have hpos : ∃ k, m.val = k + 1 := ⟨m.val - 1, by omega⟩
                rcases hpos with ⟨k, hk⟩
                have : m.castSucc = Fin.succ ⟨k, by omega⟩ := Fin.ext (by simp [hk])
                rw [this]; simp [idx_map, hk]
              have hm_succ : idx_map m.succ = (f_old ⟨m.val, m.isLt⟩).succ := rfl
              rw [hm_cast, hm_succ]
              have heq : S.u (f_old ⟨m.val, m.isLt⟩) - S.u (f_old ⟨m.val - 1, hsub_lt⟩) =
                  (S.u (f_old ⟨m.val, m.isLt⟩) - a_R) - (S.u (f_old ⟨m.val - 1, hsub_lt⟩) - a_R) := by abel
              change ⟪S.b i₁ - S.b i₂, S.u (f_old ⟨m.val, m.isLt⟩) - S.u (f_old ⟨m.val - 1, hsub_lt⟩)⟫ = 0
              rw [heq, inner_sub_right,
                S.hbo_orth hR i₁ hi₁ i₂ hi₂ (f_old ⟨m.val, m.isLt⟩),
                S.hbo_orth hR i₁ hi₁ i₂ hi₂ (f_old ⟨m.val - 1, hsub_lt⟩), sub_self]
          let S' : CompatSeq d n ℓ := {
            C := C'
            lam := lam'
            hlam_pos := hlam'_pos
            hlam_sum := hlam'_sum
            t := fun j => S.t (j + N)
            ht_pos := fun j => S.ht_pos (j + N)
            ht_lim := S.ht_lim.comp (tendsto_add_atTop_nat N)
            v := fun j => v' (j + N)
            b := S.b
            c := S.c
            u := u'
            hv_cluster_lim := fun i hi x hx => by
              have ⟨hx_stop, hx_Γ⟩ := hmem_stop_of_Γ' hi hx
              refine ((S.hv_cluster_lim i (Finset.mem_of_mem_erase hi) x hx_Γ).comp
                (tendsto_add_atTop_nat N)).congr fun j => ?_
              have hsuppj := hN₂ (j + N) (by omega)
              exact (flagVertexMap_of_mem_stop (S.v (j + N)) (βj (j + N))
                (isValidFlag_congr_support _ (fun F hF u => (hsuppj F hF u).symm) hvf₀) hx_stop).symm
            hv_diff_lim := fun i hi x hx y hy => by
              have ⟨hx_stop, hx_Γ⟩ := hmem_stop_of_Γ' hi hx
              have ⟨hy_stop, hy_Γ⟩ := hmem_stop_of_Γ' hi hy
              refine ((S.hv_diff_lim i (Finset.mem_of_mem_erase hi) x hx_Γ y hy_Γ).comp
                (tendsto_add_atTop_nat N)).congr fun j => ?_
              have hsuppj := hN₂ (j + N) (by omega)
              have hvfj := isValidFlag_congr_support _ (fun F hF u => (hsuppj F hF u).symm) hvf₀
              change (S.t (j + N))⁻¹ • (S.v (j + N) x - S.v (j + N) y) =
                (S.t (j + N))⁻¹ • (v' (j + N) x - v' (j + N) y)
              rw [show v' (j + N) x = S.v (j + N) x from flagVertexMap_of_mem_stop _ _ hvfj hx_stop,
                  show v' (j + N) y = S.v (j + N) y from flagVertexMap_of_mem_stop _ _ hvfj hy_stop]
            hv_chain_lim := fun idx z hz => (hlim_chain idx z hz).comp (tendsto_add_atTop_nat N)
            c_ord := fun i hi => by
              have hi_S : i ∈ S.C.R := Finset.mem_of_mem_erase hi
              obtain ⟨e, he_ne, he_orth⟩ := S.c_ord i hi_S
              have hsub : C'.Γ i ⊆ S.C.Γ i := fun x hx => (hmem_stop_of_Γ' hi hx).2
              exact c_ord_subset S.c hsub (C'.Γ_nonempty i hi) e he_ne he_orth
            hb_aff := by
              let emb : {i : Fin (ℓ + 1) // i ∈ C'.R} ↪ {i : Fin (ℓ + 1) // i ∈ S.C.R} :=
                ⟨fun i => ⟨i.val, Finset.mem_of_mem_erase i.property⟩,
                 fun a b h => Subtype.ext (congrArg (fun x : {i : Fin (ℓ + 1) // i ∈ S.C.R} => x.val) h)⟩
              exact S.hb_aff.comp_embedding emb
            ho_orth_nonempty := fun _ => by
              have hcons_eq : ∀ k : Fin (L_old.length + 1),
                  (Fin.cons a_R S.u : Fin (S.C.L.length + 1) → E d) (idx_map k) =
                    (Fin.cons a_R (fun i : Fin L_old.length => S.u (f_old i)) : Fin (L_old.length + 1) → E d) k := by
                intro k; cases k using Fin.cases <;> rfl
              have hu'_succ : ∀ k : Fin (L_old.length + 1),
                  (Fin.cons a_R' u' : Fin (C'.L.length + 1) → E d) (Fin.succ (Fin.cast hC'L_len.symm k)) =
                    (Fin.cons a_R S.u : Fin (S.C.L.length + 1) → E d) (idx_map k) := by
                intro k
                rw [hcons_eq k]
                simp [u']
              have hstep_eq : ∀ m' : Fin L_old.length,
                  let idx : Fin C'.L.length := ⟨m'.val + 1, by rw [hC'L_len]; omega⟩
                  (Fin.cons a_R' u' : Fin (C'.L.length + 1) → E d) idx.succ -
                  (Fin.cons a_R' u' : Fin (C'.L.length + 1) → E d) idx.castSucc =
                  (Fin.cons a_R S.u : Fin (S.C.L.length + 1) → E d) (idx_map m'.succ) -
                  (Fin.cons a_R S.u : Fin (S.C.L.length + 1) → E d) (idx_map m'.castSucc) := by
                intro m' idx
                have h1 := hu'_succ m'.succ
                have h2 := hu'_succ m'.castSucc
                have hi1 : idx.succ = (Fin.cast hC'L_len.symm m'.succ).succ := Fin.ext rfl
                have hi2 : idx.castSucc = (Fin.cast hC'L_len.symm m'.castSucc).succ := Fin.ext rfl
                rw [hi1, hi2, h1, h2]
              have hstep0 :
                  (Fin.cons a_R' u' : Fin (C'.L.length + 1) → E d) (Fin.succ ⟨0, by rw [hC'L_len]; omega⟩) -
                  (Fin.cons a_R' u' : Fin (C'.L.length + 1) → E d) (Fin.castSucc ⟨0, by rw [hC'L_len]; omega⟩) =
                  a_R - a_R' := by
                change u' ⟨0, by rw [hC'L_len]; omega⟩ - a_R' = a_R - a_R'
                simp [u']
              refine ⟨?_, ?_⟩
              · intro m
                cases hm : m.cast hC'L_len using Fin.cases with
                | zero =>
                  have hm0 : m = ⟨0, by rw [hC'L_len]; omega⟩ := Fin.ext (by
                    have := congrArg Fin.val hm; simpa using this)
                  rw [hm0, hstep0]; exact ha_diff_ne
                | succ m' =>
                  have hmm : m = ⟨m'.val + 1, by rw [hC'L_len]; omega⟩ := Fin.ext (by
                    have := congrArg Fin.val hm; simpa using this)
                  rw [hmm]; exact (hstep_eq m').symm ▸ ho_sub.1 m'
              · intro m₁ m₂ hne
                cases hm1 : m₁.cast hC'L_len using Fin.cases with
                | zero =>
                  have hm₁0 : m₁ = ⟨0, by rw [hC'L_len]; omega⟩ := Fin.ext (by
                    have := congrArg Fin.val hm1; simpa using this)
                  cases hm2 : m₂.cast hC'L_len using Fin.cases with
                  | zero =>
                    have hm₂0 : m₂ = ⟨0, by rw [hC'L_len]; omega⟩ := Fin.ext (by
                      have := congrArg Fin.val hm2; simpa using this)
                    exact (hne (hm₁0.trans hm₂0.symm)).elim
                  | succ m₂' =>
                    have hm₂s : m₂ = ⟨m₂'.val + 1, by rw [hC'L_len]; omega⟩ := Fin.ext (by
                      have := congrArg Fin.val hm2; simpa using this)
                    rw [hm₁0, hm₂s, hstep0, hstep_eq m₂']
                    exact ha_diff_orth_O' m₂'
                | succ m₁' =>
                  have hm₁s : m₁ = ⟨m₁'.val + 1, by rw [hC'L_len]; omega⟩ := Fin.ext (by
                    have := congrArg Fin.val hm1; simpa using this)
                  cases hm2 : m₂.cast hC'L_len using Fin.cases with
                  | zero =>
                    have hm₂0 : m₂ = ⟨0, by rw [hC'L_len]; omega⟩ := Fin.ext (by
                      have := congrArg Fin.val hm2; simpa using this)
                    rw [hm₁s, hm₂0, real_inner_comm, hstep0, hstep_eq m₁']
                    exact ha_diff_orth_O' m₁'
                  | succ m₂' =>
                    have hm₂s : m₂ = ⟨m₂'.val + 1, by rw [hC'L_len]; omega⟩ := Fin.ext (by
                      have := congrArg Fin.val hm2; simpa using this)
                    rw [hm₁s, hm₂s, hstep_eq m₁', hstep_eq m₂']
                    exact ho_sub.2 m₁' m₂' (fun heq => hne (by
                      rw [hm₁s, hm₂s, heq]))
            ho_orth_empty := fun h => (hR'.ne_empty h).elim
            hcc_orth := fun i₁ hi₁ i₂ hi₂ hne x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ =>
              S.hcc_orth i₁ (Finset.mem_of_mem_erase hi₁) i₂ (Finset.mem_of_mem_erase hi₂) hne
                x₁ (hmem_stop_of_Γ' hi₁ hx₁).2 y₁ (hmem_stop_of_Γ' hi₁ hy₁).2
                x₂ (hmem_stop_of_Γ' hi₂ hx₂).2 y₂ (hmem_stop_of_Γ' hi₂ hy₂).2
            hcb_orth := fun i hi x hx y hy i₁ hi₁ i₂ hi₂ =>
              S.hcb_orth i (Finset.mem_of_mem_erase hi)
                x (hmem_stop_of_Γ' hi hx).2 y (hmem_stop_of_Γ' hi hy).2
                i₁ (Finset.mem_of_mem_erase hi₁) i₂ (Finset.mem_of_mem_erase hi₂)
            hco_orth := fun _ i hi x hx y hy idx => by
              cases hidx : idx.cast hC'L_len using Fin.cases with
              | zero =>
                have hu' : u' idx = a_R := by simp [u', hidx]
                rw [hu', real_inner_comm]
                exact ha_diff_in_span _ fun i₁ hi₁ i₂ hi₂ => by
                  rw [real_inner_comm]
                  exact S.hcb_orth i (Finset.mem_of_mem_erase hi) x (hmem_stop_of_Γ' hi hx).2
                    y (hmem_stop_of_Γ' hi hy).2 i₁ hi₁ i₂ hi₂
              | succ i' =>
                have hu' : u' idx = S.u (f_old i') := by simp [u', hidx]
                rw [hu']
                have hsplit : S.u (f_old i') - a_R' = (S.u (f_old i') - a_R) + (a_R - a_R') := by abel
                rw [hsplit, inner_add_right,
                  S.hco_orth hR i (Finset.mem_of_mem_erase hi) x (hmem_stop_of_Γ' hi hx).2
                    y (hmem_stop_of_Γ' hi hy).2 (f_old i'), zero_add, real_inner_comm]
                exact ha_diff_in_span _ fun i₁ hi₁ i₂ hi₂ => by
                  rw [real_inner_comm]
                  exact S.hcb_orth i (Finset.mem_of_mem_erase hi) x (hmem_stop_of_Γ' hi hx).2
                    y (hmem_stop_of_Γ' hi hy).2 i₁ hi₁ i₂ hi₂
            hbo_orth := fun _ i₁ hi₁ i₂ hi₂ idx => by
              cases hidx : idx.cast hC'L_len using Fin.cases with
              | zero =>
                have hu' : u' idx = a_R := by simp [u', hidx]
                rw [hu']
                exact ha_diff_orth_b i₁ hi₁ i₂ hi₂
              | succ i' =>
                have hu' : u' idx = S.u (f_old i') := by simp [u', hidx]
                rw [hu']
                have hsplit : S.u (f_old i') - a_R' = (S.u (f_old i') - a_R) + (a_R - a_R') := by abel
                rw [hsplit, inner_add_right,
                  S.hbo_orth hR i₁ (Finset.mem_of_mem_erase hi₁) i₂ (Finset.mem_of_mem_erase hi₂) (f_old i'),
                  zero_add]
                exact ha_diff_orth_b i₁ hi₁ i₂ hi₂
            hstep_orth_min := fun j => (hN₁ (j + N) (by omega)).1
            hstep_orth_step := fun j => (hN₁ (j + N) (by omega)).2
            hv_aff := Filter.Eventually.of_forall fun j => hN₃ (j + N) (by omega)
          }
          have hih := ih C'.R.card hcard_lt S' rfl hb_orth hb_ne hfoot'
          obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hih
          exact Filter.eventually_atTop.mpr ⟨M + N, fun j hj => by
            have := hM (j - N) (by omega)
            have heq : j - N + N = j := Nat.sub_add_cancel (by omega)
            simpa only [S', heq] using this⟩
        · have hR'_empty : C'.R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR'
          have hL'_pos : 0 < C'.L.length := by rw [hC'L_len]; omega
          have hcons_eq : ∀ k : Fin (L_old.length + 1),
              (Fin.cons a_R S.u : Fin (S.C.L.length + 1) → E d) (idx_map k) =
                (Fin.cons a_R (fun i : Fin L_old.length => S.u (f_old i)) : Fin (L_old.length + 1) → E d) k := by
            intro k; cases k using Fin.cases <;> rfl
          refine eventually_dissectable_of_terminal_cell C' hR'_empty v' u' hL'_pos ?_ ?_
            hlim_chain (horth_ev.mono fun _ h => h.1) (horth_ev.mono fun _ h => h.2) hv'_aff
          · intro m₁ m₂ hne
            have h := ho_sub.2 ⟨m₁.val, by omega⟩ ⟨m₂.val, by omega⟩
              (fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq)))
            rw [hcons_eq, hcons_eq, hcons_eq, hcons_eq] at h
            exact h
          · intro m
            have h := ho_sub.1 ⟨m.val, by omega⟩
            rw [hcons_eq, hcons_eq] at h
            exact h
      have hall_flags : ∀ᶠ j in atTop, ∀ a : Fin ι,
          HasRelOrthoDissection (m := n)
            (convexHull ℝ (Set.range (flagVertexMap (S.v j) (βj j) (flags a).2))) :=
        Filter.eventually_all.mpr hflag_ev
      filter_upwards [hβj_ev, hsupp_ev, S.hv_aff, hall_flags] with j hj hsuppj hvj hallj
      have hvalid_j : ∀ a, IsValidFlag S.C.IsAcceptable (βj j) Finset.univ (flags a).1 (flags a).2 :=
        fun a => isValidFlag_congr_support _ (fun F hF u => (hsuppj F hF u).symm) (hvalid₀ a)
      have hcomplete_j : ∀ stop steps, IsValidFlag S.C.IsAcceptable (βj j) Finset.univ stop steps →
          ∃ a, flags a = (stop, steps) :=
        fun stop steps hv => hcomplete₀ stop steps
          (isValidFlag_congr_support _ hsuppj hv)
      have hβ_nn : ∀ F, S.C.IsAcceptable F → ∀ i ∈ F, 0 ≤ βj j F i := fun F hF i _ => by
        by_cases hi : i ∈ S.C.minSet F
        · exact (hj.1 F hF i hi).le
        · rw [hj.2.1 F hF i hi]
      exact hasRelOrthoDissection_of_partial_coning hvj S.C.IsAcceptable (βj j) hβ_nn
        (hβj_zero j) hj.2.2.1 flags hvalid_j hinj₀ hcomplete_j hallj
    · exact S.eventually_dissectable_empty (Finset.not_nonempty_iff_eq_empty.mp hR)
end OrthoDev
end
section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace OrthoDev
set_option maxHeartbeats 5000000 in
theorem two_scale_eventually_dissectable {d n ℓ : ℕ}
    (Γ : Fin (ℓ + 1) → Finset (Fin (n + 1)))
    (hne : ∀ i, (Γ i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j))
    (hcov : ∀ u : Fin (n + 1), ∃ i, u ∈ Γ i)
    (t : ℕ → ℝ) (ht_pos : ∀ j, 0 < t j) (ht_lim : Tendsto t atTop (𝓝 0))
    (v : ℕ → Fin (n + 1) → E d)
    (b : Fin (ℓ + 1) → E d) (c : Fin (n + 1) → E d)
    (hv_cluster_lim : ∀ i, ∀ x ∈ Γ i, Tendsto (fun j => v j x) atTop (𝓝 (b i)))
    (hv_diff_lim : ∀ i, ∀ x ∈ Γ i, ∀ y ∈ Γ i,
      Tendsto (fun j => (t j)⁻¹ • (v j x - v j y)) atTop (𝓝 (c x - c y)))
    (c_ord : ∀ i, ∃ e : Fin (Γ i).card ≃ {x // x ∈ Γ i},
      (∀ k : Fin ((Γ i).card - 1),
        c (e ⟨k.val + 1, by omega⟩).val - c (e ⟨k.val, by omega⟩).val ≠ 0) ∧
      (∀ k₁ k₂ : Fin ((Γ i).card - 1), k₁ ≠ k₂ →
        ⟪c (e ⟨k₁.val + 1, by omega⟩).val - c (e ⟨k₁.val, by omega⟩).val,
         c (e ⟨k₂.val + 1, by omega⟩).val - c (e ⟨k₂.val, by omega⟩).val⟫ = 0))
    (hb_aff : AffineIndependent ℝ b)
    (hb_orth : ∀ i j : Fin ℓ, i ≠ j →
      ⟪b i.succ - b i.castSucc, b j.succ - b j.castSucc⟫ = 0)
    (hb_ne : ∀ i : Fin ℓ, b i.succ - b i.castSucc ≠ 0)
    (hcc_orth : ∀ i₁ i₂, i₁ ≠ i₂ →
      ∀ x₁ ∈ Γ i₁, ∀ y₁ ∈ Γ i₁, ∀ x₂ ∈ Γ i₂, ∀ y₂ ∈ Γ i₂,
        ⟪c x₁ - c y₁, c x₂ - c y₂⟫ = 0)
    (hcb_orth : ∀ i, ∀ x ∈ Γ i, ∀ y ∈ Γ i, ∀ i₁ i₂,
      ⟪c x - c y, b i₁ - b i₂⟫ = 0)
    (hv_aff : ∀ᶠ j in atTop, AffineIndependent ℝ (v j)) :
    ∀ᶠ j in atTop, HasRelOrthoDissection (m := n) (convexHull ℝ (Set.range (v j))) := by
  let C₀ : CellComb n ℓ := CellComb.initCell Γ hne hdisj hcov
  let S₀ : CompatSeq d n ℓ := {
    C := C₀
    lam := fun _ => ((ℓ : ℝ) + 1)⁻¹
    hlam_pos := fun _ _ => inv_pos.mpr (by positivity)
    hlam_sum := by
      simp [C₀, CellComb.initCell]
      field_simp
    t := t
    ht_pos := ht_pos
    ht_lim := ht_lim
    v := v
    b := b
    c := c
    u := fun idx => (Nat.not_lt_zero idx.val idx.isLt).elim
    hv_cluster_lim := fun i _ x hx => hv_cluster_lim i x hx
    hv_diff_lim := fun i _ x hx y hy => hv_diff_lim i x hx y hy
    hv_chain_lim := fun idx => (Nat.not_lt_zero idx.val idx.isLt).elim
    c_ord := fun i _ => c_ord i
    hb_aff := hb_aff.comp_embedding ⟨Subtype.val, Subtype.val_injective⟩
    ho_orth_nonempty := fun _ => ⟨fun m => (Nat.not_lt_zero m.val m.isLt).elim,
      fun m₁ => (Nat.not_lt_zero m₁.val m₁.isLt).elim⟩
    ho_orth_empty := fun h => by
      have : (Finset.univ : Finset (Fin (ℓ + 1))) = ∅ := h
      exact ((Finset.univ_nonempty (α := Fin (ℓ + 1))).ne_empty this).elim
    hcc_orth := fun i₁ _ i₂ _ hne' x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ =>
      hcc_orth i₁ i₂ hne' x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂
    hcb_orth := fun i _ x hx y hy i₁ _ i₂ _ => hcb_orth i x hx y hy i₁ i₂
    hco_orth := fun _ _ _ _ _ _ _ idx => (Nat.not_lt_zero idx.val idx.isLt).elim
    hbo_orth := fun _ _ _ _ _ idx => (Nat.not_lt_zero idx.val idx.isLt).elim
    hstep_orth_min := fun _ s hs => by simp [C₀, CellComb.initCell, CellComb.allChainSteps] at hs
    hstep_orth_step := fun _ s₁ hs₁ => by simp [C₀, CellComb.initCell, CellComb.allChainSteps] at hs₁
    hv_aff := hv_aff
  }
  refine S₀.eventually_dissectable hb_orth hb_ne ?_
  intro i₁ _ i₂ _
  simp [S₀, C₀, CellComb.initCell]
end OrthoDev
end
theorem OMA.solution : OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R3.H1 := @OrthoDev.two_scale_eventually_dissectable
