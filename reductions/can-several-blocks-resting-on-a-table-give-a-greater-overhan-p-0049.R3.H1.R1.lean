import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3
import Mathlib

-- Reduction can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R3.H1.R1 of step can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R3.H1
-- Credit: @Alex-Bouchet
-- Parent reduction by @TheBeems, PR 390990.
-- A. Zha, Q. Zhuang and Q. Chang, arXiv:2611.37113, sections 2.1 and 7.
-- The contact endpoint model is due to M. Paterson and U. Zwick, Overhang,
-- section 2. Here contacts may be singletons. Coordinates are centres.
--
-- Translate until the right table reaction is at zero. Each admissible
-- endpoint contributes a column of vertical forces and first moments.
-- The layer-weighted sum of its force coordinates is one, even for
-- a table column. Thus normalization by total layer count gives a
-- convex hull and any affinely independent selection is linearly
-- independent. At fixed geometry this leaves only finite choices of
-- at most 2N endpoints, with unique coefficients for any chosen basis.
-- The comparisons for touching and separated bases remain open.

namespace OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H1_R1

open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049 Finset

private lemma independent {N : ℕ} (L : Fin N → ℕ)
    (B : Finset (Fin N → ℝ × ℝ))
    (ha : AffineIndependent ℝ (fun b : B => b.val))
    (unit : ∀ b : B, ∑ i, (L i : ℝ) * (b.val i).1 = 1) :
    LinearIndependent ℝ (fun b : B => b.val) ∧ B.card ≤ 2 * N := by
  have h : LinearIndependent ℝ (fun b : B => b.val) := by
    rw [linearIndependent_iff']
    intro t w hw
    apply ha.eq_zero_of_sum_eq_zero _ hw
    calc
      ∑ b ∈ t, w b = ∑ b ∈ t, ∑ i, (L i : ℝ) * (w b * (b.val i).1) := by
        apply sum_congr rfl
        intro b _
        simpa only [mul_sum, mul_one, mul_left_comm (w b)] using
          congrArg (fun z => w b * z) (unit b).symm
      _ = 0 := by
        rw [sum_comm]
        apply sum_eq_zero
        intro i _
        rw [← mul_sum]
        have e := congrArg (fun v : Fin N → ℝ × ℝ => (v i).1) hw
        simp only [Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, Prod.smul_fst,
          smul_eq_mul, Pi.zero_apply, Prod.fst_zero] at e
        rw [e, mul_zero]
  refine ⟨h, ?_⟩
  simpa [Module.finrank_pi_fintype, Module.finrank_prod, mul_comm] using h.fintype_card_le_finrank

private lemma endpoints {N : ℕ} (d : Fin N → ℝ) (a b p : ℝ)
    (ha : a ≤ p) (hb : p ≤ b) (A : Set (Fin N → ℝ × ℝ))
    (u : (fun k => (d k, d k * a)) ∈ A) (v : (fun k => (d k, d k * b)) ∈ A) :
    (fun k => (d k, d k * p)) ∈ convexHull ℝ A := by
  have hp : p ∈ segment ℝ a b := by rw [segment_eq_Icc (ha.trans hb)]; exact ⟨ha,hb⟩
  obtain ⟨x, y, hx, hy, hxy, eq⟩ := hp
  have h := convex_convexHull ℝ A (subset_convexHull ℝ A u) (subset_convexHull ℝ A v) hx hy hxy
  rw [← eq]
  convert h using 1
  funext k
  apply Prod.ext
  · change d k = x * d k + y * d k
    rw [← add_mul, hxy, one_mul]
  · change d k * (x * a + y * b) = x * (d k * a) + y * (d k * b)
    ring

private lemma shift_to_edge {N : ℕ} (hN : 0 < N) (s : Stack N)
    (l r : Fin N) (hl : s.layer l = 1) (hr : s.layer r = 1)
    (sep : s.x l + 1 ≤ s.x r) (narrow : ∀ i j, s.layer i = 1 → s.layer j = 1 →
      s.x i + 2 > s.x j) (hs : IsBalanced s) :
    ∃ t : Stack N, IsValidPlacement t ∧ (∀ i, t.layer i = 1 ↔ i = l ∨ i = r) ∧
      t.x r - t.x l = s.x r - s.x l ∧ t.x r ∈ Set.Icc (-(1/2)) (1/2) ∧
      overhang hN s ≤ overhang hN t ∧
      ∃ (F p : Fin N → Option (Fin N) → ℝ), p r none = 0 ∧
        (∀ i j, 0 ≤ F i j) ∧
        (∀ i j, F i j ≠ 0 → t.layer i = supportLayer t.layer j + 1 ∧
          p i j ∈ supportInterval t.x (some i) ∧ p i j ∈ supportInterval t.x j) ∧
        (∀ i, ∑ j, F i j = 1 + ∑ k, F k (some i)) ∧
        (∀ i, ∑ j, F i j * p i j = t.x i + ∑ k, F k (some i) * p k (some i)) := by
  obtain ⟨valid, F, p, nn, edge, bal, mom⟩ := hs
  have only (i : Fin N) : s.layer i = 1 ↔ i = l ∨ i = r := by
    refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> assumption⟩
    by_contra! hne
    have a := valid.2 i l hne.1 (h.trans hl.symm)
    have b := valid.2 i r hne.2 (h.trans hr.symm)
    rcases le_abs.mp a with a | a <;> rcases le_abs.mp b with b | b <;>
      linarith [narrow i r h hr, narrow l i hl h, narrow l r hl hr]
  have pos : 0 < F r none := by
    have hz (k : Fin N) : F r (some k) = 0 := by
      by_contra ne
      have e : s.layer r = s.layer k + 1 := (edge r _ ne).1
      have := (valid.1 k).1
      omega
    have eq := bal r
    rw [Fintype.sum_option] at eq
    simp only [hz, sum_const_zero, add_zero] at eq
    rw [eq]
    exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun k _ => nn k _)
  have he := edge r none pos.ne'
  have pr : p r none ≤ 0 := he.2.2
  obtain ⟨lower, upper⟩ : s.x r - 1/2 ≤ p r none ∧ p r none ≤ s.x r + 1/2 := he.2.1
  let t : Stack N := ⟨fun i => s.x i - p r none, s.layer⟩
  refine ⟨t, ⟨valid.1, ?_⟩, only, ?_, ?_, ?_, F, fun i j => p i j - p r none,
    sub_self _, nn, ?_, bal, ?_⟩
  · intro i j ij e
    simpa [t, sub_sub_sub_cancel_right] using valid.2 i j ij e
  · dsimp [t]; ring
  · exact ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  · apply sup'_le
    intro i hi
    have le : s.x i + 1/2 ≤ t.x i + 1/2 := by dsimp [t]; linarith
    exact le.trans (le_sup' (fun k => t.x k + 1/2) hi)
  · intro i j nz
    obtain ⟨adj, inside, below⟩ := edge i j nz
    refine ⟨adj, ?_, ?_⟩
    · change s.x i - 1/2 ≤ p i j ∧ p i j ≤ s.x i + 1/2 at inside
      simp only [supportInterval, Set.mem_Icc, t]
      constructor <;> linarith [inside.1, inside.2]
    · cases j with
      | none =>
        change p i none - p r none ≤ 0
        rcases (only i).mp (by simpa [supportLayer] using adj) with h | h
        · subst i
          have le : p l none ≤ s.x l + 1/2 := inside.2
          linarith
        · subst i; exact sub_nonpos.mpr le_rfl
      | some k =>
        change s.x k - 1/2 ≤ p i (some k) ∧ p i (some k) ≤ s.x k + 1/2 at below
        simp only [supportInterval, Set.mem_Icc, t]
        constructor <;> linarith [below.1, below.2]
  · intro i
    dsimp [t]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, mom i, bal i]
    ring

private lemma layer_sum {N : ℕ} (L : Fin N → ℕ)
    (i : Fin N) (j : Option (Fin N)) (adj : L i = supportLayer L j + 1) :
    (∑ k, (L k : ℝ) * ((if i = k then 1 else 0) - (if j = some k then 1 else 0))) = 1 := by
  cases j with
  | none =>
    simp [supportLayer] at adj
    simp [mul_ite, adj]
  | some t =>
    change L i = L t + 1 at adj
    simp [mul_sub, sum_sub_distrib, mul_ite, adj]

private lemma column_sum {N : ℕ} (s : Stack N)
    (F p : Fin N → Option (Fin N) → ℝ)
    (bal : ∀ i, ∑ j, F i j = 1 + ∑ k, F k (some i))
    (mom : ∀ i, ∑ j, F i j * p i j = s.x i + ∑ k, F k (some i) * p k (some i)) :
  let col := fun (i : Fin N) (j : Option (Fin N)) (p : ℝ) (k : Fin N) =>
    let d : ℝ := (if i = k then 1 else 0) - (if j = some k then 1 else 0)
    (d, d * p)
  (∑ e : Fin N × Option (Fin N), F e.1 e.2 • col e.1 e.2 (p e.1 e.2)) =
    (fun k => ((1 : ℝ), s.x k)) := by
  intro col
  funext k
  rw [Fintype.sum_prod_type, Finset.sum_apply]
  apply Prod.ext
  · simp only [Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, Prod.smul_fst,
      smul_eq_mul, col, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, if_true]
    exact sub_eq_of_eq_add (bal k)
  · simp only [Finset.sum_apply, Prod.snd_sum, Pi.smul_apply, Prod.smul_snd,
      smul_eq_mul, col, sub_mul, mul_sub, sum_sub_distrib, ite_mul, mul_ite,
      one_mul, zero_mul, mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, if_true]
    exact sub_eq_of_eq_add (mom k)

set_option maxHeartbeats 800000 in
private lemma compress {N : ℕ} (s : Stack N) (r : Fin N) (hr : s.layer r = 1)
    (F p : Fin N → Option (Fin N) → ℝ) (zero : p r none = 0)
    (nn : ∀ i j, 0 ≤ F i j)
    (edge : ∀ i j, F i j ≠ 0 → s.layer i = supportLayer s.layer j + 1 ∧
      p i j ∈ supportInterval s.x (some i) ∧ p i j ∈ supportInterval s.x j)
    (bal : ∀ i, ∑ j, F i j = 1 + ∑ k, F k (some i))
    (mom : ∀ i, ∑ j, F i j * p i j = s.x i + ∑ k, F k (some i) * p k (some i)) :
  let lo := fun (i : Fin N) (j : Option (Fin N)) =>
    j.elim (if i = r then 0 else s.x i - 1/2) (fun k => max (s.x i - 1/2) (s.x k - 1/2))
  let hi := fun (i : Fin N) (j : Option (Fin N)) =>
    j.elim (min (s.x i + 1/2) 0) (fun k => min (s.x i + 1/2) (s.x k + 1/2))
  let col := fun (i : Fin N) (j : Option (Fin N)) (p : ℝ) (k : Fin N) =>
    let d : ℝ := (if i = k then 1 else 0) - (if j = some k then 1 else 0)
    (d, d * p)
  ∃ B : Finset (Fin N → ℝ × ℝ),
  (∀ v ∈ B, ∃ i j p, s.layer i = supportLayer s.layer j + 1 ∧ lo i j ≤ hi i j ∧
    (p = lo i j ∨ p = hi i j) ∧ v = col i j p) ∧
  LinearIndependent ℝ (fun v : B => v.val) ∧ B.card ≤ 2 * N ∧
  (∑ i, (s.layer i : ℝ))⁻¹ • (fun k => ((1 : ℝ), s.x k)) ∈ convexHull ℝ (B : Set _) := by
  classical
  intro lo hi col
  let A : Set (Fin N → ℝ × ℝ) := {v | ∃ i j p, s.layer i = supportLayer s.layer j + 1 ∧
    lo i j ≤ hi i j ∧ (p = lo i j ∨ p = hi i j) ∧ v = col i j p}
  have unit (v) (hv : v ∈ A) : ∑ i, (s.layer i : ℝ) * (v i).1 = 1 := by
    obtain ⟨i,j,z,adj,_,_,rfl⟩ := hv
    exact layer_sum s.layer i j adj
  let E := (univ : Finset (Fin N × Option (Fin N))).filter fun e => F e.1 e.2 ≠ 0
  let w := fun e : Fin N × Option (Fin N) => F e.1 e.2
  let z := fun e : Fin N × Option (Fin N) => col e.1 e.2 (p e.1 e.2)
  have forces : ∑ e ∈ E, w e • z e = (fun k => ((1 : ℝ), s.x k)) := by
    rw [show ∑ e ∈ E, w e • z e = ∑ e, w e • z e from
      sum_filter_of_ne (by intro e _ nz hz; exact nz (by simp [w,hz]))]
    exact column_sum s F p bal mom
  have inside (e) (he : e ∈ E) : z e ∈ convexHull ℝ A := by
    obtain ⟨i,j⟩ := e
    obtain ⟨adj,a,b⟩ := edge i j (mem_filter.mp he).2
    have bounds : lo i j ≤ p i j ∧ p i j ≤ hi i j := by
      cases j with
      | none =>
        have left : s.x i - 1/2 ≤ p i none := a.1
        have right : p i none ≤ s.x i + 1/2 := a.2
        have table : p i none ≤ 0 := b
        refine ⟨?_, ?_⟩
        · change (if i = r then 0 else s.x i - 1/2) ≤ p i none
          split
          · subst i; exact zero.ge
          · exact left
        · exact le_min right table
      | some k =>
        exact ⟨max_le a.1 b.1, le_min a.2 b.2⟩
    exact endpoints (fun k => (if i = k then 1 else 0) - (if j = some k then 1 else 0))
      _ _ _ bounds.1 bounds.2 A
      ⟨i,j,lo i j,adj,bounds.1.trans bounds.2,Or.inl rfl,rfl⟩
      ⟨i,j,hi i j,adj,bounds.1.trans bounds.2,Or.inr rfl,rfl⟩
  have total : ∑ e ∈ E, w e = ∑ i, (s.layer i : ℝ) := by
    calc
      ∑ e ∈ E, w e = ∑ e ∈ E, ∑ i, (s.layer i : ℝ) * (w e * (z e i).1) := by
        apply sum_congr rfl
        intro e he
        have u : ∑ i, (s.layer i : ℝ) * (z e i).1 = 1 :=
          layer_sum s.layer e.1 e.2 (edge _ _ (mem_filter.mp he).2).1
        simpa only [mul_sum, mul_one, mul_left_comm (w e)] using
          congrArg (fun y => w e * y) u.symm
      _ = ∑ i, (s.layer i : ℝ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [← mul_sum]
        have e := congrArg (fun v : Fin N → ℝ × ℝ => (v i).1) forces
        simp only [Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, Prod.smul_fst, smul_eq_mul] at e
        rw [e, mul_one]
  have pos : 0 < ∑ e ∈ E, w e := by
    rw [total]
    exact sum_pos' (fun i _ => Nat.cast_nonneg _) ⟨r, mem_univ _, by simp [hr]⟩
  have member := (convex_convexHull ℝ A).centerMass_mem
    (fun e _ => show 0 ≤ w e from nn _ _) pos inside
  rw [centerMass, forces, total, convexHull_eq_union] at member
  simp only [Set.mem_iUnion, exists_prop] at member
  obtain ⟨B,hB,ha,hmem⟩ := member
  obtain ⟨lin,card⟩ := independent s.layer B ha (fun b => unit _ (hB b.property))
  exact ⟨B,fun _ hv => hB hv,lin,card,hmem⟩

def H1 : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (s : Stack N) (l r : Fin N),
  IsValidPlacement s → (∀ i, s.layer i = 1 ↔ i = l ∨ i = r) →
  s.x l + 1 = s.x r → s.x r ∈ Set.Icc (-(1/2)) (1/2) →
  let lo := fun (i : Fin N) (j : Option (Fin N)) =>
    j.elim (if i = r then 0 else s.x i - 1/2) (fun k => max (s.x i - 1/2) (s.x k - 1/2))
  let hi := fun (i : Fin N) (j : Option (Fin N)) =>
    j.elim (min (s.x i + 1/2) 0) (fun k => min (s.x i + 1/2) (s.x k + 1/2))
  let col := fun (i : Fin N) (j : Option (Fin N)) (p : ℝ) (k : Fin N) =>
    let d : ℝ := (if i = k then 1 else 0) - (if j = some k then 1 else 0)
    (d, d * p)
  ∀ B : Finset (Fin N → ℝ × ℝ),
  (∀ v ∈ B, ∃ i j p, s.layer i = supportLayer s.layer j + 1 ∧ lo i j ≤ hi i j ∧
    (p = lo i j ∨ p = hi i j) ∧ v = col i j p) →
  LinearIndependent ℝ (fun v : B => v.val) → B.card ≤ 2 * N →
  (∑ i, (s.layer i : ℝ))⁻¹ • (fun k => ((1 : ℝ), s.x k)) ∈ convexHull ℝ (B : Set _) →
  ∀ ε : ℝ, 0 < ε → ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧
    overhang hN s - ε ≤ overhang hN t

def H2 : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (s : Stack N) (l r : Fin N),
  IsValidPlacement s → (∀ i, s.layer i = 1 ↔ i = l ∨ i = r) →
  s.x l + 1 < s.x r → s.x r < s.x l + 2 → s.x r ∈ Set.Icc (-(1/2)) (1/2) →
  let lo := fun (i : Fin N) (j : Option (Fin N)) =>
    j.elim (if i = r then 0 else s.x i - 1/2) (fun k => max (s.x i - 1/2) (s.x k - 1/2))
  let hi := fun (i : Fin N) (j : Option (Fin N)) =>
    j.elim (min (s.x i + 1/2) 0) (fun k => min (s.x i + 1/2) (s.x k + 1/2))
  let col := fun (i : Fin N) (j : Option (Fin N)) (p : ℝ) (k : Fin N) =>
    let d : ℝ := (if i = k then 1 else 0) - (if j = some k then 1 else 0)
    (d, d * p)
  ∀ B : Finset (Fin N → ℝ × ℝ),
  (∀ v ∈ B, ∃ i j p, s.layer i = supportLayer s.layer j + 1 ∧ lo i j ≤ hi i j ∧
    (p = lo i j ∨ p = hi i j) ∧ v = col i j p) →
  LinearIndependent ℝ (fun v : B => v.val) → B.card ≤ 2 * N →
  (∑ i, (s.layer i : ℝ))⁻¹ • (fun k => ((1 : ℝ), s.x k)) ∈ convexHull ℝ (B : Set _) →
  ∀ ε : ℝ, 0 < ε → ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧
    overhang hN s - ε ≤ overhang hN t

theorem main : H1 → H2 → OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3.H1 := by
  intro touch gap N hN s hs narrow pair ε pos
  obtain ⟨l,r,hl,hr,sep,_⟩ := pair
  obtain ⟨t,valid,only,diff,bound,reach,F,p,zero,nn,edge,bal,mom⟩ :=
    shift_to_edge hN s l r hl hr sep narrow hs
  obtain ⟨B,hB,lin,card,mem⟩ :=
    compress t r ((only r).mpr (Or.inr rfl)) F p zero nn edge bal mom
  have good : ∃ u : Stack N, IsBalanced u ∧ HasSingleBase u ∧
      overhang hN t - ε ≤ overhang hN u := by
    rcases eq_or_lt_of_le sep with e | e
    · exact touch N hN t l r valid only (by linarith) bound B hB lin card mem ε pos
    · exact gap N hN t l r valid only (by linarith) (by linarith [narrow l r hl hr])
        bound B hB lin card mem ε pos
  obtain ⟨u,balU,one,le⟩ := good
  exact ⟨u,balU,one,le_trans (sub_le_sub reach le_rfl) le⟩

end OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H1_R1
