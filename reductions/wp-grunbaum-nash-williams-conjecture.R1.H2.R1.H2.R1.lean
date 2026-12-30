import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1

/-!
基于 Qiyuan Gu 的 Grünbaum–Nash-Williams 形式证明。
-- Source: https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/2b50d9c72ac9542b4c96b67cf435c977102487cc/reductions
-- Credit: @Folqr (statement), @laurilehtinen (Lean 4.33.1 port in R2).
Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
R1 重新组织依赖，沿几何论证拆分证明。选定支撑边的方向，按端点重数和格长度分类。
-/

-- === MOD 62: GNW.TorusCylDiscDefs ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ}
namespace VFCurve
variable (S : M.VFCurve n)
public def holeC (o : Bool) (p : Fin (n + 1)) (t : ℕ) : D :=
  if o then S.outC (p - (t : Fin (n + 1))) else S.inC (p + 1 + (t : Fin (n + 1)))
public def hole (o : Bool) : S.cut.Face := if o then S.hOut else S.hIn
end VFCurve
namespace CylArc
variable {S : M.VFCurve n} (CA : CylArc S)
public def IsCutC (x : D) : Prop :=
  (∃ i, x = S.inC i ∨ x = S.outC i) ∨ ∃ k, x = CA.arc.inC k ∨ x = CA.arc.outC k
public def IsArcC (x : D) : Prop := ∃ k, x = CA.arc.inC k ∨ x = CA.arc.outC k
open Classical in
public noncomputable def eS : ℕ := if ∃ i, CA.arc.inC 0 = S.inC i ∨ CA.arc.inC 0 = S.outC i then 1 else 0
open Classical in
public noncomputable def eE : ℕ :=
  if ∃ i, CA.arc.outC (Fin.last CA.m) = S.inC i ∨ CA.arc.outC (Fin.last CA.m) = S.outC i then 1
  else 0
open Classical in
public noncomputable def oL : Bool := decide (CA.bL = S.hOut)
open Classical in
public noncomputable def pL : Fin (n + 1) :=
  if h : ∃ p, M.cornerFace (CA.arc.inC 0) = S.face p then Classical.choose h else 0
open Classical in
public noncomputable def pR : Fin (n + 1) :=
  if h : ∃ p, M.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.face p then Classical.choose h else 0
public noncomputable def lenL : ℕ := n + 1 - CA.eS
public noncomputable def lenR : ℕ := n + 1 - CA.eE
public noncomputable def N : ℕ := 2 * (CA.m + 1) + CA.lenL + CA.lenR
public noncomputable def w (s : ℕ) : D :=
  if s ≤ CA.m then CA.arc.outC (s : Fin (CA.m + 1))
  else if s ≤ CA.m + CA.lenR then S.holeC (!CA.oL) CA.pR (CA.m + CA.lenR - s + CA.eE)
  else if s ≤ 2 * CA.m + 1 + CA.lenR then
    CA.arc.inC ((2 * CA.m + 1 + CA.lenR - s : ℕ) : Fin (CA.m + 1))
  else S.holeC CA.oL CA.pL (CA.N - 1 - s + CA.eS)
public noncomputable def Kk : ℕ := CA.lenL + (CA.m + 1 - CA.eE)
public noncomputable def r0 : ℕ := if CA.oL then CA.N - CA.lenL else CA.eS
public noncomputable def ee (j : ℕ) : D := CA.w ((CA.r0 + j) % CA.N)
public def WalkTo (d y : D) : Prop :=
  ∃ t : ℕ, (CA.disc.φ ^ t) d = M.α y ∧ ∀ k < t, ¬ CA.IsCutC (M.α ((CA.disc.φ ^ k) d))
public def Next (x y : D) : Prop := CA.WalkTo (CA.disc.σ x) y
public def UO (k : Fin (CA.m + 1)) : Prop := ∃ i, S.cut.vert (CA.arc.inC k) = S.cut.vert (S.outC i)
public def UI (k : Fin (CA.m + 1)) : Prop := ∃ i, S.cut.vert (CA.arc.inC k) = S.cut.vert (S.inC i)
public def HighPart (x : D) : Prop :=
  (∀ d, CA.disc.vert d = CA.disc.vert x → CA.High d) ∧
    ∀ d, M.vert d = M.vert x → CA.High d → CA.disc.vert d = CA.disc.vert x
public def LowPart (x : D) : Prop :=
  (∀ d, CA.disc.vert d = CA.disc.vert x → CA.Low d) ∧
    ∀ d, M.vert d = M.vert x → CA.Low d → CA.disc.vert d = CA.disc.vert x
public def MixedPart (x : D) : Prop :=
  ∀ d, CA.disc.vert d = CA.disc.vert x → ¬ CA.High d ∧ ¬ CA.Low d
end CylArc
end GNW.CMap
end

-- === MOD 63: GNW.TorusCylDiscBasic ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
private lemma bool_ne_not_m63 (b : Bool) : b ≠ !b := by cases b <;> decide
namespace VFCurve
lemma hOut_ne_hIn (hS : S.IsSimple) : S.hOut ≠ S.hIn :=
  fun h => VFCurve.cut_cornerFace_inC_ne_outC hS 0 0 h.symm
lemma holeC_true (p : Fin (n + 1)) (t : ℕ) : S.holeC true p t = S.outC (p - (t : Fin (n + 1))) := rfl
lemma holeC_false (p : Fin (n + 1)) (t : ℕ) :
    S.holeC false p t = S.inC (p + 1 + (t : Fin (n + 1))) := rfl
lemma hole_true_eq_hOut : S.hole true = S.hOut := rfl
lemma hole_false_eq_hIn : S.hole false = S.hIn := rfl
lemma hole_injective (hS : S.IsSimple) {o o' : Bool} (h : S.hole o = S.hole o') : o = o' := by
  cases o <;> cases o'
  · rfl
  · rw [hole_false_eq_hIn, hole_true_eq_hOut] at h
    exact absurd h.symm (hOut_ne_hIn hS)
  · rw [hole_true_eq_hOut, hole_false_eq_hIn] at h
    exact absurd h (hOut_ne_hIn hS)
  · rfl
lemma cut_cornerFace_inC_eq_hole (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.inC i) = S.hole false := by
  rw [hole_false_eq_hIn]
  exact VFCurve.cut_cornerFace_inC hS i 0
lemma cut_cornerFace_outC_eq_hole (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.outC i) = S.hole true := by
  rw [hole_true_eq_hOut]
  exact VFCurve.cut_cornerFace_outC hS i 0
lemma cornerFace_inC_eq_face_pred (i : Fin (n + 1)) : M.cornerFace (S.inC i) = S.face (i - 1) :=
  (M.cornerFace_eq _).trans (S.face_α_inC i)
lemma cut_vert_inC_ne_outC (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.vert (S.inC i) ≠ S.cut.vert (S.outC i) := fun h =>
  VFCurve.inC_not_mem_sector (S := S) i ((VFCurve.cut_vert_eq_outC_iff hS i _).1 h)
lemma false_of_pair_cut_vert (hS : S.IsSimple) {i : Fin (n + 1)} {y z : D}
    (hy : y = S.inC i ∨ y = S.outC i) (hz : z = S.inC i ∨ z = S.outC i) (hne : y ≠ z)
    (hv : S.cut.vert y = S.cut.vert z) : False := by
  have h := cut_vert_inC_ne_outC hS i
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact hne rfl
  · exact h hv
  · exact h hv.symm
  · exact hne rfl
lemma exists_face_of_cut_cornerFace_hole {x : D} {o : Bool} (h : S.cut.cornerFace x = S.hole o) :
    ∃ p, M.cornerFace x = S.face p := by
  by_contra hno
  push_neg at hno
  have hz : ∀ i, M.face (M.α x) ≠ S.face i := fun i hi => hno i ((M.cornerFace_eq x).trans hi)
  have h2 := VFCurve.cut_face_ne_new_of_not_mem (S := S) hz
  have e : S.cut.face (M.α x) = S.cut.cornerFace x := (S.cut.cornerFace_eq x).symm
  rw [e, h] at h2
  cases o
  · rw [hole_false_eq_hIn] at h2
    exact h2.1 rfl
  · rw [hole_true_eq_hOut] at h2
    exact h2.2 rfl
lemma holeC_mem_S (o : Bool) (p : Fin (n + 1)) (t : ℕ) :
    ∃ j, S.holeC o p t = S.inC j ∨ S.holeC o p t = S.outC j := by
  cases o
  · exact ⟨_, Or.inl (holeC_false p t)⟩
  · exact ⟨_, Or.inr (holeC_true p t)⟩
lemma holeC_inj (hS : S.IsSimple) {o : Bool} {p : Fin (n + 1)} {t t' : ℕ} (ht : t ≤ n) (ht' : t' ≤ n)
    (h : S.holeC o p t = S.holeC o p t') : t = t' := by
  cases o
  · simp only [holeC_false] at h
    have h1 := (add_right_inj (p + 1)).1 (VFCurve.inC_injective hS h)
    exact natCast_inj_of_lt (by omega) (by omega) h1
  · simp only [holeC_true] at h
    have h1 := sub_right_inj.1 (VFCurve.outC_injective hS h)
    exact natCast_inj_of_lt (by omega) (by omega) h1
lemma holeC_ne (hS : S.IsSimple) {o o' : Bool} (ho : o ≠ o') (p p' : Fin (n + 1)) (t t' : ℕ) :
    S.holeC o p t ≠ S.holeC o' p' t' := by
  cases o <;> cases o'
  · exact absurd rfl ho
  · rw [holeC_false, holeC_true]
    exact VFCurve.inC_ne_outC hS _ _
  · rw [holeC_true, holeC_false]
    exact (VFCurve.inC_ne_outC hS _ _).symm
  · exact absurd rfl ho
lemma exists_holeC (o : Bool) (p i : Fin (n + 1)) :
    ∃ t ≤ n, S.holeC o p t = if o then S.outC i else S.inC i := by
  cases o
  · refine ⟨(i - p - 1).val, Nat.lt_succ_iff.1 (i - p - 1).isLt, ?_⟩
    rw [holeC_false, Fin.cast_val_eq_self]
    exact congrArg S.inC (by abel)
  · refine ⟨(p - i).val, Nat.lt_succ_iff.1 (p - i).isLt, ?_⟩
    rw [holeC_true, Fin.cast_val_eq_self, sub_sub_cancel]
    rfl
lemma cut_cornerFace_holeC (hS : S.IsSimple) (o : Bool) (p : Fin (n + 1)) (t : ℕ) :
    S.cut.cornerFace (S.holeC o p t) = S.hole o := by
  cases o
  · rw [holeC_false]
    exact cut_cornerFace_inC_eq_hole hS _
  · rw [holeC_true]
    exact cut_cornerFace_outC_eq_hole hS _
lemma holeC_mod (o : Bool) (p : Fin (n + 1)) (t : ℕ) : S.holeC o p (t + (n + 1)) = S.holeC o p t := by
  have h : ((t + (n + 1) : ℕ) : Fin (n + 1)) = (t : Fin (n + 1)) :=
    Fin.ext (by rw [Fin.val_natCast, Fin.val_natCast, Nat.add_mod_right])
  simp only [holeC, h]
end VFCurve
namespace CylArc
variable (CA : CylArc S)
lemma eS_le : CA.eS ≤ 1 := by
  unfold eS; split_ifs <;> omega
lemma eE_le : CA.eE ≤ 1 := by
  unfold eE; split_ifs <;> omega
lemma exists_of_eS_eq_one (h : CA.eS = 1) :
    ∃ i, CA.arc.inC 0 = S.inC i ∨ CA.arc.inC 0 = S.outC i := by
  by_contra hc
  unfold eS at h
  split_ifs at h
  all_goals first | omega | contradiction
lemma eS_eq_one_of (h : ∃ i, CA.arc.inC 0 = S.inC i ∨ CA.arc.inC 0 = S.outC i) : CA.eS = 1 := by
  unfold eS
  split_ifs
  all_goals rfl
lemma not_exists_of_eS_eq_zero (h : CA.eS = 0) :
    ¬ ∃ i, CA.arc.inC 0 = S.inC i ∨ CA.arc.inC 0 = S.outC i := by
  intro hc
  unfold eS at h
  split_ifs at h
lemma exists_of_eE_eq_one (h : CA.eE = 1) :
    ∃ i, CA.arc.outC (Fin.last CA.m) = S.inC i ∨ CA.arc.outC (Fin.last CA.m) = S.outC i := by
  by_contra hc
  unfold eE at h
  split_ifs at h
lemma eE_eq_one_of
    (h : ∃ i, CA.arc.outC (Fin.last CA.m) = S.inC i ∨ CA.arc.outC (Fin.last CA.m) = S.outC i) :
    CA.eE = 1 := by
  unfold eE
  split_ifs
  all_goals rfl
lemma not_exists_of_eE_eq_zero (h : CA.eE = 0) :
    ¬ ∃ i, CA.arc.outC (Fin.last CA.m) = S.inC i ∨ CA.arc.outC (Fin.last CA.m) = S.outC i := by
  intro hc
  unfold eE at h
  split_ifs at h
lemma zero_eq_last_of_m (hm : CA.m = 0) : (0 : Fin (CA.m + 1)) = Fin.last CA.m :=
  Fin.ext (by simp [hm])
lemma bL_eq_hole (hS : S.IsSimple) : CA.bL = S.hole CA.oL := by
  rcases CA.holes with ⟨h1, -⟩ | ⟨h1, -⟩
  · have ho : CA.oL = true := by simp [oL, h1]
    rw [ho, VFCurve.hole_true_eq_hOut]
    exact h1
  · have ho : CA.oL = false := by simp [oL, h1, (VFCurve.hOut_ne_hIn hS).symm]
    rw [ho, VFCurve.hole_false_eq_hIn]
    exact h1
lemma bR_eq_hole (hS : S.IsSimple) : CA.bR = S.hole (!CA.oL) := by
  rcases CA.holes with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ho : CA.oL = true := by simp [oL, h1]
    rw [ho, Bool.not_true, VFCurve.hole_false_eq_hIn]
    exact h2
  · have ho : CA.oL = false := by simp [oL, h1, (VFCurve.hOut_ne_hIn hS).symm]
    rw [ho, Bool.not_false, VFCurve.hole_true_eq_hOut]
    exact h2
lemma oL_eq_of_bL (hS : S.IsSimple) {o : Bool} (h : CA.bL = S.hole o) : CA.oL = o :=
  VFCurve.hole_injective hS ((CA.bL_eq_hole hS).symm.trans h)
lemma oL_eq_of_bR (hS : S.IsSimple) {o : Bool} (h : CA.bR = S.hole o) : CA.oL = !o := by
  have := VFCurve.hole_injective hS ((CA.bR_eq_hole hS).symm.trans h)
  rw [← this, Bool.not_not]
lemma cornerFace_inC_zero (hS : S.IsSimple) : M.cornerFace (CA.arc.inC 0) = S.face CA.pL := by
  have h := VFCurve.exists_face_of_cut_cornerFace_hole (CA.arc.start.trans (CA.bL_eq_hole hS))
  unfold pL
  split_ifs
  all_goals exact Classical.choose_spec h
lemma cornerFace_outC_last (hS : S.IsSimple) :
    M.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.face CA.pR := by
  have h := VFCurve.exists_face_of_cut_cornerFace_hole (CA.arc.stop.trans (CA.bR_eq_hole hS))
  unfold pR
  split_ifs
  all_goals exact Classical.choose_spec h
lemma inC_zero_eq_holeC (hS : S.IsSimple) (h : CA.eS = 1) : CA.arc.inC 0 = S.holeC CA.oL CA.pL 0 := by
  have hp := CA.cornerFace_inC_zero hS
  obtain ⟨i, hi | hi⟩ := CA.exists_of_eS_eq_one h
  · have hb : S.cut.cornerFace (CA.arc.inC 0) = S.hole false := by
      rw [hi]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i
    have ho : CA.oL = false := CA.oL_eq_of_bL hS (CA.arc.start.symm.trans hb)
    rw [hi, VFCurve.cornerFace_inC_eq_face_pred] at hp
    rw [ho, VFCurve.holeC_false, hi, ← hS.2 hp]
    simp
  · have hb : S.cut.cornerFace (CA.arc.inC 0) = S.hole true := by
      rw [hi]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i
    have ho : CA.oL = true := CA.oL_eq_of_bL hS (CA.arc.start.symm.trans hb)
    rw [hi] at hp
    have hp' : S.face i = S.face CA.pL := hp
    rw [ho, VFCurve.holeC_true, hi, ← hS.2 hp']
    simp
lemma outC_last_eq_holeC (hS : S.IsSimple) (h : CA.eE = 1) :
    CA.arc.outC (Fin.last CA.m) = S.holeC (!CA.oL) CA.pR 0 := by
  have hp := CA.cornerFace_outC_last hS
  obtain ⟨i, hi | hi⟩ := CA.exists_of_eE_eq_one h
  · have hb : S.cut.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.hole false := by
      rw [hi]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i
    have ho : CA.oL = true := CA.oL_eq_of_bR hS (o := false) (CA.arc.stop.symm.trans hb)
    rw [hi, VFCurve.cornerFace_inC_eq_face_pred] at hp
    rw [ho, Bool.not_true, VFCurve.holeC_false, hi, ← hS.2 hp]
    simp
  · have hb : S.cut.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.hole true := by
      rw [hi]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i
    have ho : CA.oL = false := CA.oL_eq_of_bR hS (o := true) (CA.arc.stop.symm.trans hb)
    rw [hi] at hp
    have hp' : S.face i = S.face CA.pR := hp
    rw [ho, Bool.not_false, VFCurve.holeC_true, hi, ← hS.2 hp']
    simp
lemma inC_zero_not_S (h : CA.eS = 0) (i : Fin (n + 1)) :
    CA.arc.inC 0 ≠ S.inC i ∧ CA.arc.inC 0 ≠ S.outC i := by
  have hc := CA.not_exists_of_eS_eq_zero h
  exact ⟨fun h1 => hc ⟨i, Or.inl h1⟩, fun h1 => hc ⟨i, Or.inr h1⟩⟩
lemma outC_last_not_S (h : CA.eE = 0) (i : Fin (n + 1)) :
    CA.arc.outC (Fin.last CA.m) ≠ S.inC i ∧ CA.arc.outC (Fin.last CA.m) ≠ S.outC i := by
  have hc := CA.not_exists_of_eE_eq_zero h
  exact ⟨fun h1 => hc ⟨i, Or.inl h1⟩, fun h1 => hc ⟨i, Or.inr h1⟩⟩
lemma arc_eq_S (hS : S.IsSimple) {k : Fin (CA.m + 1)} {i : Fin (n + 1)} {x : D}
    (hx : x = CA.arc.inC k ∨ x = CA.arc.outC k) (hxS : x = S.inC i ∨ x = S.outC i) :
    (x = CA.arc.inC 0 ∧ CA.eS = 1) ∨ (x = CA.arc.outC (Fin.last CA.m) ∧ CA.eE = 1) := by
  have hZv : ∀ j, S.cut.vert (CA.arc.inC j) = S.cut.vert (CA.arc.outC j) :=
    fun j => (CA.arc.vert_outC j).symm
  have hxv : M.vert x = S.vertex i := by
    rcases hxS with rfl | rfl
    · rfl
    · exact VFCurve.vert_outC S i
  have hkv : M.vert (CA.arc.inC k) = S.vertex i := by
    rcases hx with rfl | rfl
    · exact hxv
    · exact (VFCurve.vert_eq_of_cut_vert_eq (hZv k)).trans hxv
  have hkv' : M.vert (CA.arc.outC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (hZv k)).symm.trans hkv
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext (by simp [hk0])
    subst hk
    rcases hx with rfl | rfl
    · exact Or.inl ⟨rfl, CA.eS_eq_one_of ⟨i, hxS⟩⟩
    · by_cases hm : CA.m = 0
      · have hl := CA.zero_eq_last_of_m hm
        rw [hl] at hxS
        exact Or.inr ⟨by rw [hl], CA.eE_eq_one_of ⟨i, hxS⟩⟩
      · exfalso
        rcases CA.start i hkv with h1 | h1 | h1
        · exact VFCurve.false_of_pair_cut_vert hS (Or.inl h1) hxS (CA.arc.ne 0) (hZv 0)
        · exact VFCurve.false_of_pair_cut_vert hS (Or.inr h1) hxS (CA.arc.ne 0) (hZv 0)
        · exact hm h1.1
  · have hkm : k.val = CA.m := by
      by_contra hc
      exact CA.inner k (by omega) (by have := k.isLt; omega) i hkv
    have hk : k = Fin.last CA.m := Fin.ext hkm
    subst hk
    have hm : CA.m ≠ 0 := fun h => hk0 (by simp [h])
    rcases hx with rfl | rfl
    · exfalso
      rcases CA.stop i hkv' with h1 | h1 | h1
      · exact VFCurve.false_of_pair_cut_vert hS hxS (Or.inl h1) (CA.arc.ne _) (hZv _)
      · exact VFCurve.false_of_pair_cut_vert hS hxS (Or.inr h1) (CA.arc.ne _) (hZv _)
      · exact hm h1.1
    · exact Or.inr ⟨rfl, CA.eE_eq_one_of ⟨i, hxS⟩⟩
lemma holeC_L_not_arc (hS : S.IsSimple) {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    ¬ CA.IsArcC (S.holeC CA.oL CA.pL t) := by
  rintro ⟨k, hk⟩
  obtain ⟨i, hi⟩ := VFCurve.holeC_mem_S (S := S) CA.oL CA.pL t
  rcases CA.arc_eq_S hS hk hi with ⟨he, hs⟩ | ⟨he, hs⟩
  · rw [CA.inC_zero_eq_holeC hS hs] at he
    have := VFCurve.holeC_inj hS h2 (Nat.zero_le n) he
    omega
  · rw [CA.outC_last_eq_holeC hS hs] at he
    exact VFCurve.holeC_ne hS (bool_ne_not_m63 _) _ _ _ _ he
lemma holeC_R_not_arc (hS : S.IsSimple) {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    ¬ CA.IsArcC (S.holeC (!CA.oL) CA.pR t) := by
  rintro ⟨k, hk⟩
  obtain ⟨i, hi⟩ := VFCurve.holeC_mem_S (S := S) (!CA.oL) CA.pR t
  rcases CA.arc_eq_S hS hk hi with ⟨he, hs⟩ | ⟨he, hs⟩
  · rw [CA.inC_zero_eq_holeC hS hs] at he
    exact VFCurve.holeC_ne hS (bool_ne_not_m63 _).symm _ _ _ _ he
  · rw [CA.outC_last_eq_holeC hS hs] at he
    have := VFCurve.holeC_inj hS h2 (Nat.zero_le n) he
    omega
lemma disc_σ_inC (k : Fin (CA.m + 1)) : CA.disc.σ (CA.arc.inC k) = S.cut.σ (CA.arc.outC k) :=
  VFArc.cut_σ_inC CA.simple k
lemma disc_σ_outC (k : Fin (CA.m + 1)) : CA.disc.σ (CA.arc.outC k) = S.cut.σ (CA.arc.inC k) :=
  VFArc.cut_σ_outC CA.simple k
lemma disc_σ_of_not_arc {x : D} (hx : ¬ CA.IsArcC x) : CA.disc.σ x = S.cut.σ x :=
  VFArc.cut_σ_of_ne (A := CA.arc) fun k => ⟨fun h => hx ⟨k, Or.inl h⟩, fun h => hx ⟨k, Or.inr h⟩⟩
lemma disc_φ_of_not_cut {z : D} (hz : ¬ CA.IsCutC (M.α z)) : CA.disc.φ z = M.φ z := by
  have h1 : ¬ CA.IsArcC (M.α z) := fun h => hz (Or.inr h)
  have h2 : ∀ i, M.α z ≠ S.inC i ∧ M.α z ≠ S.outC i := fun i =>
    ⟨fun h => hz (Or.inl ⟨i, Or.inl h⟩), fun h => hz (Or.inl ⟨i, Or.inr h⟩)⟩
  show CA.disc.σ (M.α z) = M.σ (M.α z)
  rw [CA.disc_σ_of_not_arc h1, VFCurve.cut_σ_of_ne h2]
lemma disc_pow_eq_of_not_cut {d : D} {t : ℕ} (H : ∀ k < t, ¬ CA.IsCutC (M.α ((M.φ ^ k) d))) :
    ∀ j ≤ t, (CA.disc.φ ^ j) d = (M.φ ^ j) d := fun j hj =>
  pow_apply_eq_of_agree M.φ CA.disc.φ d j (fun k hk => CA.disc_φ_of_not_cut (H k (by omega)))
lemma disc_pow_eq_of_not_cut' {d : D} {t : ℕ}
    (H : ∀ k < t, ¬ CA.IsCutC (M.α ((CA.disc.φ ^ k) d))) :
    ∀ j ≤ t, (CA.disc.φ ^ j) d = (M.φ ^ j) d := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have e := ih (by omega)
    have hc : ¬ CA.IsCutC (M.α ((M.φ ^ j) d)) := by
      rw [← e]; exact H j (by omega)
    rw [pow_succ', Perm.mul_apply, e, CA.disc_φ_of_not_cut hc, pow_succ', Perm.mul_apply]
lemma walkTo_iff (d y : D) : CA.WalkTo d y ↔
    ∃ t : ℕ, (M.φ ^ t) d = M.α y ∧ ∀ k < t, ¬ CA.IsCutC (M.α ((M.φ ^ k) d)) := by
  constructor
  · rintro ⟨t, ht, H⟩
    have E := CA.disc_pow_eq_of_not_cut' H
    refine ⟨t, by rw [← E t le_rfl]; exact ht, fun k hk => ?_⟩
    rw [← E k hk.le]
    exact H k hk
  · rintro ⟨t, ht, H⟩
    have E := CA.disc_pow_eq_of_not_cut H
    refine ⟨t, by rw [E t le_rfl]; exact ht, fun k hk => ?_⟩
    rw [E k hk.le]
    exact H k hk
lemma onFace_of_hole {z : D} (h : S.cut.face z = S.hOut ∨ S.cut.face z = S.hIn) :
    CA.arc.OnFace z := by
  rcases CA.holes with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> rcases h with h | h
  · exact Or.inl (h.trans hL.symm)
  · exact Or.inr (Or.inl (h.trans hR.symm))
  · exact Or.inr (Or.inl (h.trans hR.symm))
  · exact Or.inl (h.trans hL.symm)
lemma disc_cornerFace_of_cut (hS : S.IsSimple) {x : D} (hx : CA.IsCutC x) :
    CA.disc.cornerFace x = CA.disc.cornerFace (CA.arc.inC 0) := by
  rw [CA.disc.cornerFace_eq x]
  apply (VFArc.cut_face_eq_bnd_iff CA.simple _).2
  rcases hx with ⟨i, rfl | rfl⟩ | ⟨k, rfl | rfl⟩
  · exact CA.onFace_of_hole (Or.inr ((S.cut.cornerFace_eq (S.inC i)).symm.trans
      (VFCurve.cut_cornerFace_inC hS i 0)))
  · exact CA.onFace_of_hole (Or.inl ((S.cut.cornerFace_eq (S.outC i)).symm.trans
      (VFCurve.cut_cornerFace_outC hS i 0)))
  · exact VFArc.onFace_α_inC (A := CA.arc) k
  · exact VFArc.onFace_α_outC (A := CA.arc) k
lemma split_of_cut (hS : S.IsSimple) {x : D} (hx : CA.IsCutC x) : CA.Split x := by
  rcases hx with ⟨i, rfl | rfl⟩ | ⟨k, rfl | rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inl ⟨i, VFCurve.vert_outC S i⟩
  · exact Or.inr ⟨k, rfl⟩
  · exact Or.inr ⟨k, CA.arc.vert_outC k⟩
lemma disc_face_of_ne (hS : S.IsSimple) {z : D}
    (hz : CA.disc.face z ≠ CA.disc.cornerFace (CA.arc.inC 0)) (w : D) :
    CA.disc.face w = CA.disc.face z ↔ M.face w = M.face z := by
  have h1 : ¬ CA.arc.OnFace z := fun h => hz ((VFArc.cut_face_eq_bnd_iff CA.simple z).2 h)
  have h2 : ∀ i, M.face z ≠ S.face i := by
    intro i hi
    apply h1
    rcases VFCurve.cut_face_of_mem hS hi with h | h
    · exact CA.onFace_of_hole (Or.inr h)
    · exact CA.onFace_of_hole (Or.inl h)
  rw [eq_comm (a := CA.disc.face w), VFArc.cut_face_eq_iff_of_not_onFace CA.simple h1 w,
    VFCurve.cut_face_eq_iff_of_not_mem h2 w, eq_comm]
lemma UO_cases (hS : S.IsSimple) {k : Fin (CA.m + 1)} (h : CA.UO k) :
    (k = 0 ∧ CA.eS = 1 ∧ CA.oL = true) ∨ (k = Fin.last CA.m ∧ CA.eE = 1 ∧ CA.oL = false) := by
  obtain ⟨i, hi⟩ := h
  have hZv : ∀ j, S.cut.vert (CA.arc.inC j) = S.cut.vert (CA.arc.outC j) :=
    fun j => (CA.arc.vert_outC j).symm
  have hio := VFCurve.cut_vert_inC_ne_outC hS i
  have hkv : M.vert (CA.arc.inC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq hi).trans (VFCurve.vert_outC S i)
  have hkv' : M.vert (CA.arc.outC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (hZv k)).symm.trans hkv
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext (by simp [hk0])
    subst hk
    rcases CA.start i hkv with h1 | h1 | ⟨hm, h1 | h1⟩
    · exfalso
      rw [h1] at hi
      exact hio hi
    · exact Or.inl ⟨rfl, CA.eS_eq_one_of ⟨i, Or.inr h1⟩, CA.oL_eq_of_bL hS (o := true)
        (CA.arc.start.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i))⟩
    · exfalso
      have hl := CA.zero_eq_last_of_m hm
      apply hio
      rw [← h1, ← hZv, ← hl]
      exact hi
    · have hl := CA.zero_eq_last_of_m hm
      exact Or.inr ⟨hl, CA.eE_eq_one_of ⟨i, Or.inr h1⟩, CA.oL_eq_of_bR hS (o := true)
        (CA.arc.stop.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i))⟩
  · have hkm : k.val = CA.m := by
      by_contra hc
      exact CA.inner k (by omega) (by have := k.isLt; omega) i hkv
    have hk : k = Fin.last CA.m := Fin.ext hkm
    subst hk
    rcases CA.stop i hkv' with h1 | h1 | ⟨hm, -⟩
    · exfalso
      rw [hZv, h1] at hi
      exact hio hi
    · exact Or.inr ⟨rfl, CA.eE_eq_one_of ⟨i, Or.inr h1⟩, CA.oL_eq_of_bR hS (o := true)
        (CA.arc.stop.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i))⟩
    · exact (hk0 (by simp [hm])).elim
lemma UI_cases (hS : S.IsSimple) {k : Fin (CA.m + 1)} (h : CA.UI k) :
    (k = 0 ∧ CA.eS = 1 ∧ CA.oL = false) ∨ (k = Fin.last CA.m ∧ CA.eE = 1 ∧ CA.oL = true) := by
  obtain ⟨i, hi⟩ := h
  have hZv : ∀ j, S.cut.vert (CA.arc.inC j) = S.cut.vert (CA.arc.outC j) :=
    fun j => (CA.arc.vert_outC j).symm
  have hio := VFCurve.cut_vert_inC_ne_outC hS i
  have hkv : M.vert (CA.arc.inC k) = S.vertex i := VFCurve.vert_eq_of_cut_vert_eq hi
  have hkv' : M.vert (CA.arc.outC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (hZv k)).symm.trans hkv
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext (by simp [hk0])
    subst hk
    rcases CA.start i hkv with h1 | h1 | ⟨hm, h1 | h1⟩
    · exact Or.inl ⟨rfl, CA.eS_eq_one_of ⟨i, Or.inl h1⟩, CA.oL_eq_of_bL hS (o := false)
        (CA.arc.start.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i))⟩
    · exfalso
      rw [h1] at hi
      exact hio hi.symm
    · have hl := CA.zero_eq_last_of_m hm
      exact Or.inr ⟨hl, CA.eE_eq_one_of ⟨i, Or.inl h1⟩, CA.oL_eq_of_bR hS (o := false)
        (CA.arc.stop.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i))⟩
    · exfalso
      have hl := CA.zero_eq_last_of_m hm
      apply hio
      rw [← h1, ← hZv, ← hl]
      exact hi.symm
  · have hkm : k.val = CA.m := by
      by_contra hc
      exact CA.inner k (by omega) (by have := k.isLt; omega) i hkv
    have hk : k = Fin.last CA.m := Fin.ext hkm
    subst hk
    rcases CA.stop i hkv' with h1 | h1 | ⟨hm, -⟩
    · exact Or.inr ⟨rfl, CA.eE_eq_one_of ⟨i, Or.inl h1⟩, CA.oL_eq_of_bR hS (o := false)
        (CA.arc.stop.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i))⟩
    · exfalso
      rw [hZv, h1] at hi
      exact hio hi.symm
    · exact (hk0 (by simp [hm])).elim
lemma UO_zero (hS : S.IsSimple) (h1 : CA.eS = 1) (h2 : CA.oL = true) : CA.UO 0 := by
  have h := CA.inC_zero_eq_holeC hS h1
  rw [h2, VFCurve.holeC_true] at h
  exact ⟨_, congrArg S.cut.vert h⟩
lemma UI_zero (hS : S.IsSimple) (h1 : CA.eS = 1) (h2 : CA.oL = false) : CA.UI 0 := by
  have h := CA.inC_zero_eq_holeC hS h1
  rw [h2, VFCurve.holeC_false] at h
  exact ⟨_, congrArg S.cut.vert h⟩
lemma UO_last (hS : S.IsSimple) (h1 : CA.eE = 1) (h2 : CA.oL = false) : CA.UO (Fin.last CA.m) := by
  have h := CA.outC_last_eq_holeC hS h1
  rw [h2, Bool.not_false, VFCurve.holeC_true] at h
  exact ⟨_, (CA.arc.vert_outC _).symm.trans (congrArg S.cut.vert h)⟩
lemma UI_last (hS : S.IsSimple) (h1 : CA.eE = 1) (h2 : CA.oL = true) : CA.UI (Fin.last CA.m) := by
  have h := CA.outC_last_eq_holeC hS h1
  rw [h2, Bool.not_true, VFCurve.holeC_false] at h
  exact ⟨_, (CA.arc.vert_outC _).symm.trans (congrArg S.cut.vert h)⟩
end CylArc
end GNW.CMap
end

-- === MOD 64: GNW.TorusCylDiscVert ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
section SectorOf
variable (N : CMap D)
private lemma dv_mem_sectorOf {c e x : D} :
    x ∈ N.sectorOf c e ↔ ∃ j : ℕ, 0 < j ∧ (N.σ ^ j) c = x ∧
      ∀ j' : ℕ, 0 < j' → j' < j → (N.σ ^ j') c ≠ e := by
  simp only [sectorOf, Finset.mem_filter, Finset.mem_univ, true_and]
private lemma dv_vert_of_mem_sectorOf {c e x : D} (hx : x ∈ N.sectorOf c e) :
    N.vert x = N.vert c := by
  obtain ⟨j, -, rfl, -⟩ := (dv_mem_sectorOf N).1 hx
  exact (N.vert_eq_iff _ _).2 (sameCycle_pow_apply N.σ c j).symm
private lemma dv_self_mem_sectorOf {c e : D} (hne : c ≠ e) (h : N.σ.SameCycle c e) :
    e ∈ N.sectorOf c e := by
  classical
  have hex : ∃ j : ℕ, 0 < j ∧ (N.σ ^ j) c = e := by
    obtain ⟨j, hj⟩ := sameCycle_iff_nat.1 h
    refine ⟨j, Nat.pos_of_ne_zero fun h0 => hne ?_, hj⟩
    rw [← hj, h0, pow_zero, Perm.one_apply]
  exact (dv_mem_sectorOf N).2 ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun j' hj0 hj' hje => Nat.find_min hex hj' ⟨hj0, hje⟩⟩
private lemma dv_not_mem_sectorOf_left {c e : D} (hne : c ≠ e) (h : N.σ.SameCycle c e) :
    c ∉ N.sectorOf c e := by
  intro hc
  obtain ⟨j, hj0, hjc, hmin⟩ := (dv_mem_sectorOf N).1 hc
  obtain ⟨p, hp⟩ := sameCycle_iff_nat.1 h
  have hper : ∀ q : ℕ, (N.σ ^ (j * q)) c = c := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show j * (q + 1) = j * q + j by ring, pow_add, Perm.mul_apply, hjc, ih]
  have hmod : (N.σ ^ (p % j)) c = e := by
    rw [← hp]
    calc (N.σ ^ (p % j)) c = (N.σ ^ (p % j)) ((N.σ ^ (j * (p / j))) c) := by rw [hper]
      _ = (N.σ ^ p) c := by rw [← Perm.mul_apply, ← pow_add, Nat.mod_add_div]
  have hpos : 0 < p % j := by
    refine Nat.pos_of_ne_zero fun h0 => hne ?_
    rw [← hmod, h0, pow_zero, Perm.one_apply]
  exact hmin (p % j) hpos (Nat.mod_lt _ hj0) hmod
private lemma dv_sameCycle_iff {g : Perm D} {c e : D} (hne : c ≠ e) (h : N.σ.SameCycle c e)
    (hge : g e = N.σ c) (hg : ∀ x ∈ N.sectorOf c e, x ≠ e → g x = N.σ x) (z : D) :
    g.SameCycle z e ↔ z ∈ N.sectorOf c e := by
  constructor
  · intro hz
    obtain ⟨k, rfl⟩ := sameCycle_iff_nat.1 hz.symm
    clear hz
    induction k with
    | zero => simpa using dv_self_mem_sectorOf N hne h
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases hxe : (g ^ k) e = e
      · rw [hxe, hge]
        exact (dv_mem_sectorOf N).2 ⟨1, one_pos, by rw [pow_one],
          fun j' h1 h2 => absurd h2 (by omega)⟩
      · rw [hg _ ih hxe]
        obtain ⟨j, hj0, hjx, hmin⟩ := (dv_mem_sectorOf N).1 ih
        refine (dv_mem_sectorOf N).2 ⟨j + 1, Nat.succ_pos j, ?_, fun j' h1 h2 => ?_⟩
        · rw [pow_succ', Perm.mul_apply, hjx]
        · rcases Nat.lt_or_ge j' j with hlt | hge'
          · exact hmin j' h1 hlt
          · rw [show j' = j by omega, hjx]
            exact hxe
  · intro hz
    obtain ⟨j, hj0, rfl, hmin⟩ := (dv_mem_sectorOf N).1 hz
    have key : ∀ t, 1 ≤ t → t ≤ j → (g ^ t) e = (N.σ ^ t) c := by
      intro t ht1 htj
      induction t with
      | zero => omega
      | succ t ih =>
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · simpa using hge
        · rw [pow_succ', Perm.mul_apply, ih ht0 (by omega), pow_succ' N.σ t, Perm.mul_apply]
          exact hg _ ((dv_mem_sectorOf N).2 ⟨t, ht0, rfl, fun j' h1 h2 => hmin j' h1 (by omega)⟩)
            (hmin t ht0 (by omega))
    exact (sameCycle_iff_nat.2 ⟨j, key j hj0 le_rfl⟩).symm
private lemma dv_mul_swap_sameCycle_iff {c e : D} (hne : c ≠ e) (h : N.σ.SameCycle c e) (z : D) :
    (N.σ * swap c e).SameCycle z e ↔ z ∈ N.sectorOf c e := by
  refine dv_sameCycle_iff N hne h ?_ (fun x hx hxe => ?_) z
  · rw [Perm.mul_apply, swap_apply_right]
  · have hxc : x ≠ c := by
      rintro rfl
      exact dv_not_mem_sectorOf_left N hne h hx
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hxc hxe]
private lemma dv_mem_sectorOf_or {c e z : D} (hne : c ≠ e) (h : N.σ.SameCycle c e)
    (hz : N.σ.SameCycle z c) : z ∈ N.sectorOf c e ∨ z ∈ N.sectorOf e c := by
  rcases sameCycle_mul_swap_or hne h hz with h1 | h1
  · right
    rw [swap_comm] at h1
    exact (dv_mul_swap_sameCycle_iff N hne.symm h.symm z).1 h1
  · left
    exact (dv_mul_swap_sameCycle_iff N hne h z).1 h1
end SectorOf
private lemma dv_M_vert_S (i : Fin (n + 1)) {x : D} (hx : x = S.inC i ∨ x = S.outC i) :
    M.vert x = S.vertex i := by
  rcases hx with rfl | rfl
  · rfl
  · exact VFCurve.vert_outC S i
private lemma dv_cut_vert_inC_ne_outC (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.vert (S.inC i) ≠ S.cut.vert (S.outC i) := fun h =>
  VFCurve.inC_not_mem_sector (S := S) i ((VFCurve.cut_vert_eq_outC_iff hS i _).1 h)
private lemma dv_S_corner_eq (hS : S.IsSimple) {i : Fin (n + 1)} {x y : D}
    (hx : x = S.inC i ∨ x = S.outC i) (hy : y = S.inC i ∨ y = S.outC i)
    (h : S.cut.vert x = S.cut.vert y) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact absurd h (dv_cut_vert_inC_ne_outC hS i)
  · exact absurd h.symm (dv_cut_vert_inC_ne_outC hS i)
  · rfl
namespace CylArc
variable (CA : CylArc S)
private lemma dv_arc_vert {x : D} {k : Fin (CA.m + 1)}
    (hk : x = CA.arc.inC k ∨ x = CA.arc.outC k) : S.cut.vert x = CA.arc.vertex k := by
  rcases hk with rfl | rfl
  · rfl
  · exact CA.arc.vert_outC k
private lemma dv_M_vert_outC (k : Fin (CA.m + 1)) :
    M.vert (CA.arc.outC k) = M.vert (CA.arc.inC k) :=
  VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) (CA.arc.vert_outC k)
private lemma dv_cut_vert_of_disc {y y' : D} (h : CA.disc.vert y = CA.disc.vert y') :
    S.cut.vert y = S.cut.vert y' := by
  rw [CMap.vert_eq_iff] at h ⊢
  exact S.cut.sameCycle_of_splitCorners CA.arc.pairs (VFArc.pairsAtVertices CA.arc) h
private lemma dv_not_arc {k : Fin (CA.m + 1)} {x : D} (hx : S.cut.vert x = CA.arc.vertex k)
    (h1 : x ≠ CA.arc.inC k) (h2 : x ≠ CA.arc.outC k) :
    ∀ k', x ≠ CA.arc.inC k' ∧ x ≠ CA.arc.outC k' := by
  intro k'
  refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
  · subst h
    have : k' = k := CA.simple.1 (show CA.arc.vertex k' = CA.arc.vertex k from hx)
    rw [this]
  · subst h
    rw [CA.arc.vert_outC] at hx
    have : k' = k := CA.simple.1 hx
    rw [this]
private lemma dv_disc_σ_eq {k : Fin (CA.m + 1)} {x : D} (hx : S.cut.vert x = CA.arc.vertex k)
    (h1 : x ≠ CA.arc.inC k) (h2 : x ≠ CA.arc.outC k) : CA.disc.σ x = S.cut.σ x :=
  VFArc.cut_σ_of_ne (dv_not_arc CA hx h1 h2)
private lemma dv_outC_mem_sector {k k' : Fin (CA.m + 1)}
    (h : S.cut.vert (CA.arc.outC k) = CA.arc.vertex k') : CA.arc.outC k ∈ CA.sector k' := by
  have : k = k' := CA.simple.1 ((CA.arc.vert_outC k).symm.trans h)
  rw [← this]
  exact dv_self_mem_sectorOf S.cut (CA.arc.ne k) (CA.arc.same_vertex k)
private lemma dv_inC_not_mem_sector {k k' : Fin (CA.m + 1)}
    (h : S.cut.vert (CA.arc.inC k) = CA.arc.vertex k') : CA.arc.inC k ∉ CA.sector k' := by
  have : k = k' := CA.simple.1 (show CA.arc.vertex k = CA.arc.vertex k' from h)
  rw [← this]
  exact dv_not_mem_sectorOf_left S.cut (CA.arc.ne k) (CA.arc.same_vertex k)
private lemma dv_S_corner_arc (hS : S.IsSimple) {i : Fin (n + 1)} {k : Fin (CA.m + 1)} {x : D}
    (hxS : x = S.inC i ∨ x = S.outC i) (hxk : S.cut.vert x = CA.arc.vertex k) : CA.IsArcC x := by
  have hMv : M.vert (CA.arc.inC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hxk).symm.trans
      (dv_M_vert_S i hxS)
  have hk : k.val = 0 ∨ k.val = CA.m := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    exact CA.inner k (Nat.pos_of_ne_zero hc1) (by have := k.isLt; omega) i hMv
  rcases hk with hk | hk
  · have hk0 : k = 0 := Fin.ext (by simp [hk])
    subst hk0
    rcases CA.start i hMv with h1 | h1 | ⟨hm0, h1 | h1⟩
    · exact ⟨0, Or.inl (dv_S_corner_eq hS hxS (Or.inl h1) hxk)⟩
    · exact ⟨0, Or.inl (dv_S_corner_eq hS hxS (Or.inr h1) hxk)⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex 0 = S.cut.vert (CA.arc.outC (Fin.last CA.m)) := by
        rw [CA.arc.vert_outC, hl]
      exact ⟨Fin.last CA.m, Or.inr (dv_S_corner_eq hS hxS (Or.inl h1) (hxk.trans e))⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex 0 = S.cut.vert (CA.arc.outC (Fin.last CA.m)) := by
        rw [CA.arc.vert_outC, hl]
      exact ⟨Fin.last CA.m, Or.inr (dv_S_corner_eq hS hxS (Or.inr h1) (hxk.trans e))⟩
  · have hkl : k = Fin.last CA.m := Fin.ext (by simp [hk])
    subst hkl
    have hMv' : M.vert (CA.arc.outC (Fin.last CA.m)) = S.vertex i :=
      (dv_M_vert_outC CA _).trans hMv
    have e0 : S.cut.vert x = S.cut.vert (CA.arc.outC (Fin.last CA.m)) :=
      hxk.trans (CA.arc.vert_outC _).symm
    rcases CA.stop i hMv' with h1 | h1 | ⟨hm0, h1 | h1⟩
    · exact ⟨Fin.last CA.m, Or.inr (dv_S_corner_eq hS hxS (Or.inl h1) e0)⟩
    · exact ⟨Fin.last CA.m, Or.inr (dv_S_corner_eq hS hxS (Or.inr h1) e0)⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex (Fin.last CA.m) = CA.arc.vertex 0 := by rw [hl]
      exact ⟨0, Or.inl (dv_S_corner_eq hS hxS (Or.inl h1) (hxk.trans e))⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex (Fin.last CA.m) = CA.arc.vertex 0 := by rw [hl]
      exact ⟨0, Or.inl (dv_S_corner_eq hS hxS (Or.inr h1) (hxk.trans e))⟩
theorem disc_vert_eq_outC_iff (hS : S.IsSimple) (k : Fin (CA.m + 1)) (d : D) :
    CA.disc.vert d = CA.disc.vert (CA.arc.outC k) ↔ d ∈ CA.sector k := by
  have hne := CA.arc.ne k
  have hsc := CA.arc.same_vertex k
  rw [CMap.vert_eq_iff]
  refine dv_sameCycle_iff S.cut hne hsc (CA.disc_σ_outC k) (fun x hx hxe => ?_) d
  refine dv_disc_σ_eq CA (k := k) (dv_vert_of_mem_sectorOf S.cut hx) (fun h => ?_) hxe
  rw [h] at hx
  exact dv_not_mem_sectorOf_left S.cut hne hsc hx
theorem disc_vert_eq_inC_iff (hS : S.IsSimple) (k : Fin (CA.m + 1)) (d : D) :
    CA.disc.vert d = CA.disc.vert (CA.arc.inC k) ↔
      S.cut.vert d = CA.arc.vertex k ∧ d ∉ CA.sector k := by
  have hne := CA.arc.ne k
  have hsc := CA.arc.same_vertex k
  have key : ∀ z, CA.disc.vert z = CA.disc.vert (CA.arc.inC k) ↔
      z ∈ S.cut.sectorOf (CA.arc.outC k) (CA.arc.inC k) := by
    intro z
    rw [CMap.vert_eq_iff]
    refine dv_sameCycle_iff S.cut hne.symm hsc.symm (CA.disc_σ_inC k) (fun x hx hxc => ?_) z
    refine dv_disc_σ_eq CA (k := k)
      ((dv_vert_of_mem_sectorOf S.cut hx).trans (CA.arc.vert_outC k)) hxc (fun h => ?_)
    rw [h] at hx
    exact dv_not_mem_sectorOf_left S.cut hne.symm hsc.symm hx
  rw [key]
  constructor
  · intro hz
    refine ⟨(dv_vert_of_mem_sectorOf S.cut hz).trans (CA.arc.vert_outC k), fun hs => ?_⟩
    have h1 := (CA.disc_vert_eq_outC_iff hS k d).2 hs
    have h2 := (key d).2 hz
    have h3 : CA.arc.inC k ∈ CA.sector k := (CA.disc_vert_eq_outC_iff hS k _).1 (h2.symm.trans h1)
    exact dv_not_mem_sectorOf_left S.cut hne hsc h3
  · rintro ⟨hz, hs⟩
    rcases dv_mem_sectorOf_or S.cut hne hsc ((S.cut.vert_eq_iff d (CA.arc.inC k)).1 hz) with h | h
    · exact absurd h hs
    · exact h
theorem disc_vert_eq_iff_of_not (hS : S.IsSimple) {d : D} (hd : ∀ k, S.cut.vert d ≠ CA.arc.vertex k)
    (d' : D) : CA.disc.vert d = CA.disc.vert d' ↔ S.cut.vert d = S.cut.vert d' := by
  rw [CMap.vert_eq_iff, CMap.vert_eq_iff]
  refine sameCycle_iff_of_agree (f := S.cut.σ) (g := CA.disc.σ) (fun w hw => ?_) d'
  have hwv : S.cut.vert w = S.cut.vert d := ((S.cut.vert_eq_iff _ _).2 hw).symm
  refine VFArc.cut_σ_of_ne (A := CA.arc) (fun k => ⟨fun hk => hd k ?_, fun hk => hd k ?_⟩)
  · rw [← hwv, hk]; rfl
  · rw [← hwv, hk]; exact (S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex k).symm
private lemma dv_arc_inj (hS : S.IsSimple) {y y' : D} (hy : CA.IsArcC y) (hy' : CA.IsArcC y')
    (h : CA.disc.vert y = CA.disc.vert y') : y = y' := by
  obtain ⟨k, hk⟩ := hy
  obtain ⟨k', hk'⟩ := hy'
  have hZ : S.cut.vert y = S.cut.vert y' := dv_cut_vert_of_disc CA h
  have hkk : k = k' := CA.simple.1 ((dv_arc_vert CA hk).symm.trans (hZ.trans (dv_arc_vert CA hk')))
  rw [← hkk] at hk'
  have hns : CA.arc.inC k ∉ CA.sector k :=
    dv_not_mem_sectorOf_left S.cut (CA.arc.ne k) (CA.arc.same_vertex k)
  rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
  · rfl
  · exact absurd ((CA.disc_vert_eq_outC_iff hS k _).1 h) hns
  · exact absurd ((CA.disc_vert_eq_outC_iff hS k _).1 h.symm) hns
  · rfl
theorem cut_inj (hS : S.IsSimple) {x x' : D} (hx : CA.IsCutC x) (hx' : CA.IsCutC x')
    (h : CA.disc.vert x = CA.disc.vert x') : x = x' := by
  have hZ := dv_cut_vert_of_disc CA h
  rcases hx with ⟨i, hi⟩ | hxa <;> rcases hx' with ⟨i', hi'⟩ | hxa'
  · have hii : i = i' := hS.1 ((dv_M_vert_S i hi).symm.trans
      ((VFCurve.vert_eq_of_cut_vert_eq hZ).trans (dv_M_vert_S i' hi')))
    subst hii
    exact dv_S_corner_eq hS hi hi' hZ
  · obtain ⟨k', hk'⟩ := hxa'
    exact dv_arc_inj CA hS (dv_S_corner_arc CA hS hi (hZ.trans (dv_arc_vert CA hk')))
      ⟨k', hk'⟩ h
  · obtain ⟨k, hk⟩ := hxa
    exact dv_arc_inj CA hS ⟨k, hk⟩
      (dv_S_corner_arc CA hS hi' (hZ.symm.trans (dv_arc_vert CA hk))) h
  · exact dv_arc_inj CA hS hxa hxa' h
theorem exists_cut_of_split (hS : S.IsSimple) {d : D} (hd : CA.Split d) :
    ∃ x, CA.IsCutC x ∧ CA.disc.vert d = CA.disc.vert x := by
  by_cases harc : ∃ k, S.cut.vert d = CA.arc.vertex k
  · obtain ⟨k, hk⟩ := harc
    by_cases hs : d ∈ CA.sector k
    · exact ⟨CA.arc.outC k, Or.inr ⟨k, Or.inr rfl⟩, (CA.disc_vert_eq_outC_iff hS k d).2 hs⟩
    · exact ⟨CA.arc.inC k, Or.inr ⟨k, Or.inl rfl⟩, (CA.disc_vert_eq_inC_iff hS k d).2 ⟨hk, hs⟩⟩
  · push_neg at harc
    rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
    · by_cases hs : d ∈ S.sector i
      · refine ⟨S.outC i, Or.inl ⟨i, Or.inr rfl⟩, ?_⟩
        exact (CA.disc_vert_eq_iff_of_not hS harc _).2 ((VFCurve.cut_vert_eq_outC_iff hS i d).2 hs)
      · refine ⟨S.inC i, Or.inl ⟨i, Or.inl rfl⟩, ?_⟩
        exact (CA.disc_vert_eq_iff_of_not hS harc _).2
          ((VFCurve.cut_vert_eq_inC_iff hS i d).2 ⟨hi, hs⟩)
    · exact absurd hk (harc k)
theorem highPart_outC_S (hS : S.IsSimple) (i : Fin (n + 1)) (hi : ¬ CA.IsArcC (S.outC i)) :
    CA.HighPart (S.outC i) := by
  have hno : ∀ k, S.cut.vert (S.outC i) ≠ CA.arc.vertex k := fun k hk =>
    hi (dv_S_corner_arc CA hS (x := S.outC i) (Or.inr rfl) hk)
  have key : ∀ d, CA.disc.vert d = CA.disc.vert (S.outC i) ↔ d ∈ S.sector i := fun d =>
    eq_comm.trans ((CA.disc_vert_eq_iff_of_not hS hno d).trans
      (eq_comm.trans (VFCurve.cut_vert_eq_outC_iff hS i d)))
  refine ⟨fun d hd => ?_, fun d hdv hd => (key d).2 (hd.1 i (hdv.trans (VFCurve.vert_outC S i)))⟩
  have hs := (key d).1 hd
  refine ⟨fun i' hi' => ?_, fun k hk => ?_⟩
  · have : i' = i := hS.1 (hi'.symm.trans (VFCurve.mem_sector_vert hs))
    rw [this]
    exact hs
  · exact absurd ((dv_cut_vert_of_disc CA hd).symm.trans hk) (hno k)
theorem lowPart_inC_S (hS : S.IsSimple) (i : Fin (n + 1)) (hi : ¬ CA.IsArcC (S.inC i)) :
    CA.LowPart (S.inC i) := by
  have hno : ∀ k, S.cut.vert (S.inC i) ≠ CA.arc.vertex k := fun k hk =>
    hi (dv_S_corner_arc CA hS (x := S.inC i) (Or.inl rfl) hk)
  have key : ∀ d, CA.disc.vert d = CA.disc.vert (S.inC i) ↔
      M.vert d = S.vertex i ∧ d ∉ S.sector i := fun d =>
    eq_comm.trans ((CA.disc_vert_eq_iff_of_not hS hno d).trans
      (eq_comm.trans (VFCurve.cut_vert_eq_inC_iff hS i d)))
  refine ⟨fun d hd => ?_, fun d hdv hd => (key d).2 ⟨hdv, hd.1 i hdv⟩⟩
  obtain ⟨hdv, hs⟩ := (key d).1 hd
  refine ⟨fun i' hi' => ?_, fun k hk => ?_⟩
  · have : i' = i := hS.1 (hi'.symm.trans hdv)
    rw [this]
    exact hs
  · exact absurd ((dv_cut_vert_of_disc CA hd).symm.trans hk) (hno k)
theorem highPart_outC (hS : S.IsSimple) (k : Fin (CA.m + 1)) (hk : ¬ CA.UI k) :
    CA.HighPart (CA.arc.outC k) := by
  refine ⟨fun d hd => ?_, fun d hdv hd => ?_⟩
  · have hs := (CA.disc_vert_eq_outC_iff hS k d).1 hd
    have hZ : S.cut.vert d = CA.arc.vertex k := dv_vert_of_mem_sectorOf S.cut hs
    refine ⟨fun i hi => ?_, fun k' hk' => ?_⟩
    · by_contra hns
      exact hk ⟨i, hZ.symm.trans ((VFCurve.cut_vert_eq_inC_iff hS i d).2 ⟨hi, hns⟩)⟩
    · have : k' = k := CA.simple.1 (hk'.symm.trans hZ)
      rw [this]
      exact hs
  · have hMv : M.vert d = M.vert (CA.arc.inC k) := hdv.trans (dv_M_vert_outC CA k)
    have hZ : S.cut.vert d = CA.arc.vertex k := by
      by_cases hon : ∃ i, M.vert (CA.arc.inC k) = S.vertex i
      · obtain ⟨i, hi⟩ := hon
        have hds : d ∈ S.sector i := hd.1 i (hMv.trans hi)
        by_cases has : CA.arc.inC k ∈ S.sector i
        · exact ((VFCurve.cut_vert_eq_outC_iff hS i d).2 hds).trans
            ((VFCurve.cut_vert_eq_outC_iff hS i _).2 has).symm
        · exact (hk ⟨i, (VFCurve.cut_vert_eq_inC_iff hS i _).2 ⟨hi, has⟩⟩).elim
      · push_neg at hon
        exact ((VFCurve.cut_vert_eq_iff_of_not hon d).2 hMv.symm).symm
    exact (CA.disc_vert_eq_outC_iff hS k d).2 (hd.2 k hZ)
theorem mixedPart_outC (hS : S.IsSimple) (k : Fin (CA.m + 1)) (hk : CA.UI k) :
    CA.MixedPart (CA.arc.outC k) := by
  obtain ⟨i, hi⟩ := hk
  intro d hd
  have hs := (CA.disc_vert_eq_outC_iff hS k d).1 hd
  have hZ : S.cut.vert d = CA.arc.vertex k := dv_vert_of_mem_sectorOf S.cut hs
  have h2 := (VFCurve.cut_vert_eq_inC_iff hS i d).1 (hZ.trans hi)
  exact ⟨fun hH => h2.2 (hH.1 i h2.1), fun hL => hL.2 k hZ hs⟩
theorem lowPart_inC (hS : S.IsSimple) (k : Fin (CA.m + 1)) (hk : ¬ CA.UO k) :
    CA.LowPart (CA.arc.inC k) := by
  refine ⟨fun d hd => ?_, fun d hdv hd => ?_⟩
  · obtain ⟨hZ, hs⟩ := (CA.disc_vert_eq_inC_iff hS k d).1 hd
    refine ⟨fun i hi hds => ?_, fun k' hk' => ?_⟩
    · exact hk ⟨i, hZ.symm.trans ((VFCurve.cut_vert_eq_outC_iff hS i d).2 hds)⟩
    · have : k' = k := CA.simple.1 (hk'.symm.trans hZ)
      rw [this]
      exact hs
  · have hZ : S.cut.vert d = CA.arc.vertex k := by
      by_cases hon : ∃ i, M.vert (CA.arc.inC k) = S.vertex i
      · obtain ⟨i, hi⟩ := hon
        have hds : d ∉ S.sector i := hd.1 i (hdv.trans hi)
        by_cases has : CA.arc.inC k ∈ S.sector i
        · exact (hk ⟨i, (VFCurve.cut_vert_eq_outC_iff hS i _).2 has⟩).elim
        · exact ((VFCurve.cut_vert_eq_inC_iff hS i d).2 ⟨hdv.trans hi, hds⟩).trans
            ((VFCurve.cut_vert_eq_inC_iff hS i _).2 ⟨hi, has⟩).symm
      · push_neg at hon
        exact ((VFCurve.cut_vert_eq_iff_of_not hon d).2 hdv.symm).symm
    exact (CA.disc_vert_eq_inC_iff hS k d).2 ⟨hZ, hd.2 k hZ⟩
theorem mixedPart_inC (hS : S.IsSimple) (k : Fin (CA.m + 1)) (hk : CA.UO k) :
    CA.MixedPart (CA.arc.inC k) := by
  obtain ⟨i, hi⟩ := hk
  intro d hd
  obtain ⟨hZ, hs⟩ := (CA.disc_vert_eq_inC_iff hS k d).1 hd
  have hds : d ∈ S.sector i := (VFCurve.cut_vert_eq_outC_iff hS i d).1 (hZ.trans hi)
  exact ⟨fun hH => hs (hH.2 k hZ), fun hL => hL.1 i (VFCurve.mem_sector_vert hds) hds⟩
theorem high_ex (hS : S.IsSimple) {d : D} (hd : CA.Split d) :
    ∃ d', M.vert d' = M.vert d ∧ CA.High d' := by
  by_cases hon : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hon
    by_cases ho : ∃ k, S.cut.vert (S.outC i) = CA.arc.vertex k
    · obtain ⟨k, hk⟩ := ho
      have has : CA.arc.outC k ∈ S.sector i :=
        (VFCurve.cut_vert_eq_outC_iff hS i _).1 ((CA.arc.vert_outC k).trans hk.symm)
      refine ⟨CA.arc.outC k, (VFCurve.mem_sector_vert has).trans hi.symm, fun i' hi' => ?_,
        fun k' hk' => dv_outC_mem_sector CA hk'⟩
      have : i' = i := hS.1 (hi'.symm.trans (VFCurve.mem_sector_vert has))
      rw [this]
      exact has
    · push_neg at ho
      refine ⟨S.outC i, (VFCurve.vert_outC S i).trans hi.symm, fun i' hi' => ?_,
        fun k hk => (ho k hk).elim⟩
      have : i' = i := hS.1 (hi'.symm.trans (VFCurve.vert_outC S i))
      rw [this]
      exact VFCurve.outC_mem_sector i
  · push_neg at hon
    rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact (hon i hi).elim
    · have hMv : M.vert d = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hk
      refine ⟨CA.arc.outC k, (dv_M_vert_outC CA k).trans hMv.symm, fun i hi => ?_,
        fun k' hk' => dv_outC_mem_sector CA hk'⟩
      exact (hon i ((hMv.trans (dv_M_vert_outC CA k).symm).trans hi)).elim
theorem low_ex (hS : S.IsSimple) {d : D} (hd : CA.Split d) :
    ∃ d', M.vert d' = M.vert d ∧ CA.Low d' := by
  by_cases hon : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hon
    by_cases ho : ∃ k, S.cut.vert (S.inC i) = CA.arc.vertex k
    · obtain ⟨k, hk⟩ := ho
      have h2 := (VFCurve.cut_vert_eq_inC_iff hS i (CA.arc.inC k)).1 hk.symm
      refine ⟨CA.arc.inC k, h2.1.trans hi.symm, fun i' hi' => ?_,
        fun k' hk' => dv_inC_not_mem_sector CA hk'⟩
      have : i' = i := hS.1 (hi'.symm.trans h2.1)
      rw [this]
      exact h2.2
    · push_neg at ho
      refine ⟨S.inC i, hi.symm, fun i' hi' => ?_, fun k hk => (ho k hk).elim⟩
      have : i' = i := hS.1 hi'.symm
      rw [this]
      exact VFCurve.inC_not_mem_sector i
  · push_neg at hon
    rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact (hon i hi).elim
    · have hMv : M.vert d = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hk
      refine ⟨CA.arc.inC k, hMv.symm, fun i hi => ?_, fun k' hk' => dv_inC_not_mem_sector CA hk'⟩
      exact (hon i (hMv.trans hi)).elim
end CylArc
end GNW.CMap
end

-- === MOD 65: GNW.TorusCylDiscCyc ===
section
open Equiv Function
namespace GNW
variable {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α)
public def HitB (z u v : α) : Prop := ∃ n : ℕ, (f ^ n) z = u ∧ ∀ k < n, (f ^ k) z ≠ v
variable {f}
theorem hitB_self (z v : α) : HitB f z z v := ⟨0, by simp, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
lemma pow_succ_apply_eq_apply (n : ℕ) (z : α) : (f ^ (n + 1)) z = (f ^ n) (f z) := by
  rw [pow_succ, Perm.mul_apply]
lemma pow_mod_apply_of_pow_apply_eq {L : ℕ} {x : α} (hL : (f ^ L) x = x) (t : ℕ) :
    (f ^ (t % L)) x = (f ^ t) x := by
  have h1 : ((f ^ L) ^ (t / L)) x = x := Perm.pow_apply_eq_self_of_apply_eq_self hL _
  have e : (f ^ t) x = (f ^ (t % L)) (((f ^ L) ^ (t / L)) x) := by
    rw [← Perm.mul_apply, ← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [e, h1]
theorem hitB_step {z u v : α} (hu : z ≠ u) (hv : z ≠ v) : HitB f z u v ↔ HitB f (f z) u v := by
  constructor
  · rintro ⟨n, hn, hk⟩
    cases n with
    | zero => exact (hu (by simpa using hn)).elim
    | succ m =>
      refine ⟨m, by rw [← pow_succ_apply_eq_apply]; exact hn, fun k hk' => ?_⟩
      rw [← pow_succ_apply_eq_apply]
      exact hk (k + 1) (by omega)
  · rintro ⟨m, hm, hk⟩
    refine ⟨m + 1, by rw [pow_succ_apply_eq_apply]; exact hm, fun k hk' => ?_⟩
    cases k with
    | zero => simpa using hv
    | succ j =>
      rw [pow_succ_apply_eq_apply]
      exact hk j (by omega)
theorem hitB_trans {z a b c : α} (h1 : HitB f z a b) (h2 : HitB f z b c) : HitB f z a c := by
  obtain ⟨n1, h1a, h1b⟩ := h1
  obtain ⟨n2, h2b, h2c⟩ := h2
  refine ⟨n1, h1a, fun k hk => h2c k ?_⟩
  by_contra hcon
  exact h1b n2 (by omega) h2b
theorem hitB_after {a b : α} (h : f.SameCycle a b) : HitB f (f a) b a := by
  obtain ⟨m, hm, hk⟩ := CMap.exists_hit_after f h
  exact ⟨m, hm, fun k hk' => (hk k hk').1⟩
theorem hitB_total {z a b : α} (h : f.SameCycle z a) : HitB f z a b ∨ HitB f z b a := by
  obtain ⟨t, ht⟩ := sameCycle_iff_nat.1 h
  obtain ⟨m, hm, hmin⟩ := CMap.exists_first_hit f z a b ⟨t, Or.inl ht⟩
  rcases hm with hm | hm
  · exact Or.inl ⟨m, hm, fun k hk => (hmin k hk).2⟩
  · exact Or.inr ⟨m, hm, fun k hk => (hmin k hk).1⟩
theorem hitB_antisymm {z a b : α} (hab : a ≠ b) (h : HitB f z a b) : ¬ HitB f z b a := by
  rintro ⟨n2, h2b, h2a⟩
  obtain ⟨n1, h1a, h1b⟩ := h
  rcases lt_trichotomy n1 n2 with hlt | heq | hgt
  · exact h2a n1 hlt h1a
  · subst heq
    exact hab (h1a.symm.trans h2b)
  · exact h1b n2 hgt h2b
theorem hitB_rotate {x y w : α} (hxy : x ≠ y) (hyw : y ≠ w) (hxw : x ≠ w)
    (hy : f.SameCycle x y) (hw : f.SameCycle x w) (h : HitB f (f x) y w) : HitB f (f y) w x := by
  obtain ⟨n, hn, hnw⟩ := h
  have hxy' : (f ^ (n + 1)) x = y := by rw [pow_succ_apply_eq_apply]; exact hn
  have hyw' : f.SameCycle (f y) w := (Perm.SameCycle.refl f y).apply_left.trans (hy.symm.trans hw)
  obtain ⟨t, ht⟩ := sameCycle_iff_nat.1 hyw'
  obtain ⟨m, hm, hmin⟩ := CMap.exists_first_hit f (f y) w x ⟨t, Or.inl ht⟩
  rcases hm with hm | hm
  · exact ⟨m, hm, fun k hk => (hmin k hk).2⟩
  · exfalso
    have hL : (f ^ ((m + 1) + (n + 1))) x = x := by
      rw [pow_add, Perm.mul_apply, hxy', pow_succ_apply_eq_apply, hm]
    have hnot : ∀ j < (m + 1) + (n + 1), (f ^ j) x ≠ w := by
      intro j hj
      by_cases hj1 : j ≤ n + 1
      · cases j with
        | zero => simpa using hxw
        | succ i =>
          rw [pow_succ_apply_eq_apply]
          by_cases hi : i < n
          · exact hnw i hi
          · have hin : i = n := by omega
            subst hin
            rw [hn]
            exact hyw
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + (n + 1 + 1) := ⟨j - (n + 1 + 1), by omega⟩
        rw [pow_add, Perm.mul_apply, pow_succ' f (n + 1), Perm.mul_apply, hxy']
        exact (hmin k (by omega)).1
    obtain ⟨s, hs⟩ := sameCycle_iff_nat.1 hw
    exact hnot (s % ((m + 1) + (n + 1))) (Nat.mod_lt _ (by omega))
      (by rw [pow_mod_apply_of_pow_apply_eq hL, hs])
theorem firstMark_of_hitB {T : α → Prop} {z u : α} (hzu : f.SameCycle z u)
    (h : ∀ v, T v → f.SameCycle z v → v ≠ u → HitB f z u v) :
    ∃ t : ℕ, (f ^ t) z = u ∧ ∀ k < t, ¬ T ((f ^ k) z) := by
  have hex : ∃ t : ℕ, (f ^ t) z = u := sameCycle_iff_nat.1 hzu
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk hT => ?_⟩
  have hne : (f ^ k) z ≠ u := Nat.find_min hex hk
  obtain ⟨n, hn, hnv⟩ := h _ hT (CMap.sameCycle_pow_apply f z k) hne
  have hle : Nat.find hex ≤ n := Nat.find_min' hex hn
  exact hnv k (by omega) rfl
end GNW
end

-- === MOD 66: GNW.TorusCylDiscWalk ===
section
open Equiv Function Fin.NatCast
namespace GNW
section WalkAux
variable {β : Type*} [Fintype β] [DecidableEq β] {f : Perm β}
private lemma wk_pow_pow (a b : ℕ) (z : β) : (f ^ a) ((f ^ b) z) = (f ^ (a + b)) z := by
  rw [pow_add, Perm.mul_apply]
private lemma wk_tail {z u v : β} {t : ℕ} (ht : (f ^ t) z = u) (hv : ∀ k < t, (f ^ k) z ≠ v)
    {k : ℕ} (hk : k ≤ t) : HitB f ((f ^ k) z) u v := by
  refine ⟨t - k, ?_, fun j hj => ?_⟩
  · rw [wk_pow_pow, Nat.sub_add_cancel hk, ht]
  · rw [wk_pow_pow]
    exact hv _ (by omega)
private lemma wk_concat {z w u v : β} (h1 : HitB f z w v) (h2 : HitB f w u v) : HitB f z u v := by
  obtain ⟨s, hs, hsv⟩ := h1
  obtain ⟨t, ht, htv⟩ := h2
  refine ⟨t + s, by rw [← wk_pow_pow, hs, ht], fun k hk => ?_⟩
  by_cases hks : k < s
  · exact hsv k hks
  · have e : (f ^ k) z = (f ^ (k - s)) w := by
      rw [← hs, wk_pow_pow, Nat.sub_add_cancel (by omega)]
    rw [e]
    exact htv _ (by omega)
private lemma wk_after {a b : β} (h : f.SameCycle a b) : HitB f (f a) b a := by
  obtain ⟨m, hm, hmin⟩ := CMap.exists_hit_after f h
  exact ⟨m, hm, fun k hk => (hmin k hk).1⟩
private lemma wk_step {z u v : β} (hzu : z ≠ u) (h : HitB f z u v) : HitB f (f z) u v := by
  obtain ⟨t, ht, htv⟩ := h
  cases t with
  | zero => exact absurd ht (by simpa using hzu)
  | succ t =>
    refine ⟨t, ?_, fun k hk => ?_⟩
    · rw [← ht, pow_succ, Perm.mul_apply]
    · have := htv (k + 1) (by omega)
      rwa [pow_succ, Perm.mul_apply] at this
private lemma wk_antisymm {z a b : β} (hab : a ≠ b) (h1 : HitB f z a b) (h2 : HitB f z b a) :
    False := by
  obtain ⟨s, hs, hsb⟩ := h1
  obtain ⟨t, ht, hta⟩ := h2
  rcases lt_trichotomy s t with hst | rfl | hst
  · exact hta s hst hs
  · exact hab (hs.symm.trans ht)
  · exact hsb t hst ht
private lemma wk_side {d u P Q v : β} (h1 : HitB f d u Q) (h2 : HitB f u P Q)
    (hv : ¬ HitB f v P Q) : HitB f d u v := by
  obtain ⟨s, hs, hsQ⟩ := h1
  refine ⟨s, hs, fun k hk heq => hv ?_⟩
  rw [← heq]
  exact wk_concat (wk_tail hs hsQ hk.le) h2
private lemma wk_firstMark {T : β → Prop} {z u : β} (hzu : f.SameCycle z u)
    (h : ∀ v, T v → f.SameCycle z v → v ≠ u → HitB f z u v) :
    ∃ t : ℕ, (f ^ t) z = u ∧ ∀ k < t, ¬ T ((f ^ k) z) := by
  classical
  have hex : ∃ t : ℕ, (f ^ t) z = u := hzu.exists_nat_pow_eq
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk hT => ?_⟩
  have hne : (f ^ k) z ≠ u := Nat.find_min hex hk
  obtain ⟨t', ht', ht'v⟩ := h _ hT (CMap.sameCycle_pow_apply f z k) hne
  exact ht'v k (lt_of_lt_of_le hk (Nat.find_min' hex ht')) rfl
private lemma wk_gl1 {T : β → Prop} {P Q : β} (hPQ : f.SameCycle Q P)
    (hT : ∀ v, T v → f.SameCycle Q v → v ≠ P → ¬ HitB f v P Q) :
    ∃ t : ℕ, (f ^ t) (f Q) = P ∧ ∀ k < t, ¬ T ((f ^ k) (f Q)) := by
  have hQ : f.SameCycle (f Q) Q := (Perm.SameCycle.refl f Q).apply_left
  refine wk_firstMark (hQ.trans hPQ) (fun v hv hzv hvP => ?_)
  exact wk_side (wk_after hPQ) (hitB_self P Q) (hT v hv (hQ.symm.trans hzv) hvP)
private lemma wk_gl2 {T : β → Prop} {P Q Y : β} (hPQ : P ≠ Q) (hQY : f.SameCycle Q Y)
    (hY : HitB f Y P Q) (hYP : Y ≠ P)
    (hT : ∀ v, T v → f.SameCycle Q v → v ≠ P → v ≠ Y → ¬ HitB f v P Q) :
    ∃ t : ℕ, (f ^ t) (f Q) = Y ∧ ∀ k < t, ¬ T ((f ^ k) (f Q)) := by
  have hQ : f.SameCycle (f Q) Q := (Perm.SameCycle.refl f Q).apply_left
  have hAfter : HitB f (f Q) Y Q := wk_after hQY
  refine wk_firstMark (hQ.trans hQY) (fun v hv hzv hvY => ?_)
  by_cases hvP : v = P
  · rw [hvP] at hzv ⊢
    have hvQ : f.SameCycle P Q := (hQ.symm.trans hzv).symm
    obtain ⟨s, hs, hsQ⟩ := hAfter
    refine ⟨s, hs, fun k hk heq => ?_⟩
    have h1 : HitB f P Y Q := by rw [← heq]; exact wk_tail hs hsQ hk.le
    exact wk_antisymm hPQ (wk_concat (wk_step (Ne.symm hYP) h1) hY) (wk_after hvQ)
  · exact wk_side hAfter hY (hT v hv (hQ.symm.trans hzv) hvP hvY)
private lemma wk_gl3 {T : β → Prop} {P Q Y : β} (hYP : f.SameCycle Y P)
    (hY : HitB f Y P Q) (hYP' : Y ≠ P)
    (hT : ∀ v, T v → f.SameCycle Y v → v ≠ P → v ≠ Y → ¬ HitB f v P Q) :
    ∃ t : ℕ, (f ^ t) (f Y) = P ∧ ∀ k < t, ¬ T ((f ^ k) (f Y)) := by
  have hY' : f.SameCycle (f Y) Y := (Perm.SameCycle.refl f Y).apply_left
  refine wk_firstMark (hY'.trans hYP) (fun v hv hzv hvP => ?_)
  by_cases hvY : v = Y
  · rw [hvY]; exact wk_after hYP
  · exact wk_side (wk_step hYP' hY) (hitB_self P Q) (hT v hv (hY'.symm.trans hzv) hvP hvY)
end WalkAux
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
private lemma σ_eq_φα (c : D) : M.σ c = M.φ (M.α c) := by
  rw [φ_apply, α_α']
namespace VFCurve
variable (S) in
private def nxP (o : Bool) (i : Fin (n + 1)) : D := if o then S.outC i else S.inC (i + 1)
variable (S) in
private def nxQ (o : Bool) (i : Fin (n + 1)) : D := if o then S.inC (i + 1) else S.outC i
variable (S) in
private def nxX (o : Bool) (i : Fin (n + 1)) : D := if o then S.outC (i + 1) else S.inC i
private def nxF (o : Bool) (p : Fin (n + 1)) (t : ℕ) : Fin (n + 1) :=
  if o then p - (t : Fin (n + 1)) - 1 else p + 1 + (t : Fin (n + 1))
private lemma face_nxP (o : Bool) (i : Fin (n + 1)) : M.face (M.α (S.nxP o i)) = S.face i := by
  cases o
  · show M.face (M.α (S.inC (i + 1))) = S.face i
    rw [face_α_inC, add_sub_cancel_right]
  · exact face_α_outC S i
private lemma face_nxQ (o : Bool) (i : Fin (n + 1)) : M.face (M.α (S.nxQ o i)) = S.face i := by
  cases o
  · exact face_α_outC S i
  · show M.face (M.α (S.inC (i + 1))) = S.face i
    rw [face_α_inC, add_sub_cancel_right]
private lemma nxP_ne_nxQ (hS : S.IsSimple) (o : Bool) (i : Fin (n + 1)) :
    M.α (S.nxP o i) ≠ M.α (S.nxQ o i) := by
  intro h
  have h' := M.α.injective h
  cases o
  · exact inC_ne_outC hS (i + 1) i h'
  · exact inC_ne_outC hS (i + 1) i h'.symm
private lemma cut_σ_nxX (hS : S.IsSimple) (o : Bool) (i : Fin (n + 1)) :
    S.cut.σ (S.nxX o i) = M.φ (M.α (S.nxQ o i)) := by
  cases o
  · show S.cut.σ (S.inC i) = M.φ (M.α (S.outC i))
    rw [cut_σ_inC hS, φ_apply, α_α']
  · show S.cut.σ (S.outC (i + 1)) = M.φ (M.α (S.inC (i + 1)))
    rw [cut_σ_outC hS, φ_apply, α_α']
private lemma hole_true_ne_false (hS : S.IsSimple) : S.hole true ≠ S.hole false :=
  (cut_cornerFace_inC_ne_outC hS 0 0).symm
private lemma half_iff (hS : S.IsSimple) {o : Bool} {i : Fin (n + 1)} {w : D} (hw : M.face w = S.face i) :
    HitB M.φ w (M.α (S.nxP o i)) (M.α (S.nxQ o i)) ↔ S.cut.face w = S.hole o := by
  cases o
  · exact (cut_face_eq_inC_iff hS hw).symm
  · exact (cut_face_eq_outC_iff hS hw).symm
private lemma holeC_eq_nxX (o : Bool) (p : Fin (n + 1)) (t : ℕ) : S.holeC o p t = S.nxX o (nxF o p t) := by
  cases o
  · rfl
  · show S.outC (p - (t : Fin (n + 1))) = S.outC (p - (t : Fin (n + 1)) - 1 + 1)
    rw [sub_add_cancel]
private lemma holeC_succ_eq_nxP (o : Bool) (p : Fin (n + 1)) (t : ℕ) :
    S.holeC o p (t + 1) = S.nxP o (nxF o p t) := by
  cases o
  · show S.inC (p + 1 + ((t + 1 : ℕ) : Fin (n + 1))) = S.inC (p + 1 + (t : Fin (n + 1)) + 1)
    rw [Nat.cast_succ, add_assoc (p + 1)]
  · show S.outC (p - ((t + 1 : ℕ) : Fin (n + 1))) = S.outC (p - (t : Fin (n + 1)) - 1)
    rw [Nat.cast_succ, sub_sub]
private lemma holeC_zero_eq_nxP (o : Bool) (p : Fin (n + 1)) : S.holeC o p 0 = S.nxP o p := by
  cases o
  · show S.inC (p + 1 + ((0 : ℕ) : Fin (n + 1))) = S.inC (p + 1)
    rw [Nat.cast_zero, add_zero]
  · show S.outC (p - ((0 : ℕ) : Fin (n + 1))) = S.outC p
    rw [Nat.cast_zero, sub_zero]
private lemma holeC_congr {o : Bool} {p : Fin (n + 1)} {t t' : ℕ} (h : t % (n + 1) = t' % (n + 1)) :
    S.holeC o p t = S.holeC o p t' := by
  have e : (t : Fin (n + 1)) = (t' : Fin (n + 1)) :=
    Fin.ext (by rw [Fin.val_natCast, Fin.val_natCast, h])
  unfold holeC
  rw [e]
private lemma nxF_n (o : Bool) (p : Fin (n + 1)) : nxF o p n = p := by
  have h0 : (n : Fin (n + 1)) + 1 = 0 := by
    have e : ((n + 1 : ℕ) : Fin (n + 1)) = 0 :=
      Fin.ext (by rw [Fin.val_natCast, Nat.mod_self, Fin.val_zero])
    rwa [Nat.cast_succ] at e
  cases o
  · show p + 1 + (n : Fin (n + 1)) = p
    rw [add_assoc, add_comm (1 : Fin (n + 1)), h0, add_zero]
  · show p - (n : Fin (n + 1)) - 1 = p
    rw [sub_sub, h0, sub_zero]
private lemma nxF_ne {o : Bool} {p : Fin (n + 1)} {t : ℕ} (ht : t < n) : nxF o p t ≠ p := by
  have h0 : (t : Fin (n + 1)) + 1 ≠ 0 := by
    intro h
    have e : ((t + 1 : ℕ) : Fin (n + 1)) = 0 := by rw [Nat.cast_succ]; exact h
    have h2 := congrArg Fin.val e
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at h2
    omega
  intro h
  apply h0
  cases o
  · change p + 1 + (t : Fin (n + 1)) = p at h
    have h' : p + ((t : Fin (n + 1)) + 1) = p + 0 := by
      rw [add_zero, add_comm (t : Fin (n + 1)), ← add_assoc]; exact h
    exact add_left_cancel h'
  · change p - (t : Fin (n + 1)) - 1 = p at h
    have h' : p - ((t : Fin (n + 1)) + 1) = p - 0 := by
      rw [sub_zero, ← sub_sub]; exact h
    exact sub_right_inj.1 h'
end VFCurve
namespace CylArc
variable (CA : CylArc S)
private def NxEnd (y : D) : Prop :=
  (y = CA.arc.inC 0 ∨ y = CA.arc.outC (Fin.last CA.m)) ∧ ∀ j, y ≠ S.inC j ∧ y ≠ S.outC j
private lemma nxEnd_ne_nxP {y : D} (hy : CA.NxEnd y) (o : Bool) (i : Fin (n + 1)) :
    y ≠ S.nxP o i := by
  cases o
  · exact (hy.2 _).1
  · exact (hy.2 _).2
private lemma nxEnd_unique {y y' : D} (hy : CA.NxEnd y) (hy' : CA.NxEnd y')
    (h : S.cut.cornerFace y = S.cut.cornerFace y') : y = y' := by
  have hLR := CA.simple.2.2.2
  rcases hy.1 with rfl | rfl <;> rcases hy'.1 with rfl | rfl
  · rfl
  · rw [CA.arc.start, CA.arc.stop] at h; exact absurd h hLR
  · rw [CA.arc.start, CA.arc.stop] at h; exact absurd h.symm hLR
  · rfl
private lemma inner_ne_hole (j : Fin CA.m) :
    CA.arc.innerFace j ≠ S.hIn ∧ CA.arc.innerFace j ≠ S.hOut := by
  obtain ⟨h1, h2⟩ := CA.simple.2.2.1 j
  rcases CA.holes with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · exact ⟨by rw [← hR]; exact h2, by rw [← hL]; exact h1⟩
  · exact ⟨by rw [← hL]; exact h1, by rw [← hR]; exact h2⟩
private lemma inner_not_S (hS : S.IsSimple) (j : Fin CA.m) {z : D}
    (hz : S.cut.face z = CA.arc.innerFace j) (i : Fin (n + 1)) : M.face z ≠ S.face i := by
  intro h
  have hne := CA.inner_ne_hole j
  rcases VFCurve.cut_face_of_mem hS h with h' | h'
  · exact hne.1 (hz.symm.trans h')
  · exact hne.2 (hz.symm.trans h')
private lemma notS_of_face {x : D} (h : ∀ i, M.face (M.α x) ≠ S.face i) :
    ∀ j, x ≠ S.inC j ∧ x ≠ S.outC j := by
  intro j
  constructor
  · rintro rfl; exact h _ (VFCurve.face_α_inC S j)
  · rintro rfl; exact h _ (VFCurve.face_α_outC S j)
private lemma S_corner_face (hS : S.IsSimple) {x : D} {i j : Fin (n + 1)}
    (hx : x = S.inC j ∨ x = S.outC j) (hf : M.cornerFace x = S.face i) :
    x = S.outC i ∨ x = S.inC (i + 1) := by
  rcases hx with rfl | rfl
  · right
    rw [cornerFace_eq, VFCurve.face_α_inC] at hf
    rw [← hS.2 hf, sub_add_cancel]
  · left
    rw [hS.2 hf]
private lemma cut_corner_cases (hS : S.IsSimple) {x : D} (hx : CA.IsCutC x) {i : Fin (n + 1)}
    (hf : M.cornerFace x = S.face i) :
    x = S.outC i ∨ x = S.inC (i + 1) ∨ CA.NxEnd x := by
  by_cases hxS : ∃ j, x = S.inC j ∨ x = S.outC j
  · obtain ⟨j, hj⟩ := hxS
    rcases S_corner_face hS hj hf with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · right; right
    push_neg at hxS
    refine ⟨?_, hxS⟩
    have hf' : M.face (M.α x) = S.face i := (M.cornerFace_eq x).symm.trans hf
    rcases hx with ⟨j, hj⟩ | ⟨k, hk | hk⟩
    · exfalso
      rcases hj with h | h
      · exact (hxS j).1 h
      · exact (hxS j).2 h
    · subst hk
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · exact Or.inl rfl
      · exfalso
        have hz : S.cut.face (M.α (CA.arc.inC j.succ)) = CA.arc.innerFace j :=
          CA.arc.face_α_inC_succ j
        exact CA.inner_not_S hS j hz i hf'
    · subst hk
      rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · exfalso
        have hz : S.cut.face (M.α (CA.arc.outC j.castSucc)) = CA.arc.innerFace j :=
          CA.arc.face_α_outC_castSucc j
        exact CA.inner_not_S hS j hz i hf'
      · exact Or.inr rfl
private lemma inner_corner_cases (hS : S.IsSimple) {k : ℕ} (hk : k < CA.m) {x : D}
    (hx : CA.IsCutC x)
    (hf : M.face (M.α x) = M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1))))) :
    x = CA.arc.outC (k : Fin (CA.m + 1)) ∨ x = CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)) := by
  have hz0 : S.cut.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) = CA.arc.innerFace ⟨k, hk⟩ :=
    CA.arc.face_α_outC_nat hk
  have hnS := CA.inner_not_S hS ⟨k, hk⟩ hz0
  have hZ : S.cut.face (M.α x) = CA.arc.innerFace ⟨k, hk⟩ := by
    rw [← hz0]; exact ((VFCurve.cut_face_eq_iff_of_not_mem hnS _).2 hf.symm).symm
  have hinj := CA.simple.2.1
  have hne := CA.simple.2.2.1 ⟨k, hk⟩
  rcases hx with ⟨j, hj | hj⟩ | ⟨k', hk' | hk'⟩
  · exfalso; rw [hj, VFCurve.face_α_inC] at hf; exact hnS _ hf.symm
  · exfalso; rw [hj, VFCurve.face_α_outC] at hf; exact hnS _ hf.symm
  · subst hk'
    rcases Fin.eq_zero_or_eq_succ k' with rfl | ⟨j, rfl⟩
    · exfalso
      have h0 : S.cut.face (M.α (CA.arc.inC 0)) = CA.bL := CA.arc.face_α_inC_zero
      exact hne.1 (hZ.symm.trans h0)
    · right
      have h1 : S.cut.face (M.α (CA.arc.inC j.succ)) = CA.arc.innerFace j :=
        CA.arc.face_α_inC_succ j
      have e := hinj (h1.symm.trans hZ)
      subst e
      rw [natCast_succ_eq_succ hk]
  · subst hk'
    rcases Fin.eq_castSucc_or_eq_last k' with ⟨j, rfl⟩ | rfl
    · left
      have h1 : S.cut.face (M.α (CA.arc.outC j.castSucc)) = CA.arc.innerFace j :=
        CA.arc.face_α_outC_castSucc j
      have e := hinj (h1.symm.trans hZ)
      subst e
      rw [natCast_eq_castSucc hk]
    · exfalso
      have h0 : S.cut.face (M.α (CA.arc.outC (Fin.last CA.m))) = CA.bR := CA.arc.face_α_outC_last
      exact hne.2 (hZ.symm.trans h0)
private lemma mark_side (hS : S.IsSimple) {o : Bool} {i : Fin (n + 1)} {v : D}
    (hvf : M.face v = S.face i) (hv : CA.IsCutC (M.α v)) (hvP : v ≠ M.α (S.nxP o i))
    (hH : HitB M.φ v (M.α (S.nxP o i)) (M.α (S.nxQ o i))) :
    CA.NxEnd (M.α v) ∧ M.cornerFace (M.α v) = S.face i ∧
      S.cut.cornerFace (M.α v) = S.hole o := by
  have hZ : S.cut.face v = S.hole o := (VFCurve.half_iff hS hvf).1 hH
  have hM : M.cornerFace (M.α v) = S.face i := by rw [cornerFace_eq, α_α']; exact hvf
  have hZc : S.cut.cornerFace (M.α v) = S.hole o := by
    rw [cornerFace_eq, VFCurve.cut_α, α_α']; exact hZ
  refine ⟨?_, hM, hZc⟩
  have hvα : ∀ c, M.α v = c → v = M.α c := fun c h => by rw [← h, α_α']
  rcases CA.cut_corner_cases hS hv hM with h | h | h
  · exfalso
    cases o
    · rw [h, VFCurve.cut_cornerFace_outC hS i 0] at hZc
      exact VFCurve.hole_true_ne_false hS hZc
    · exact hvP (hvα _ h)
  · exfalso
    cases o
    · exact hvP (hvα _ h)
    · rw [h, VFCurve.cut_cornerFace_inC hS (i + 1) 0] at hZc
      exact VFCurve.hole_true_ne_false hS hZc.symm
  · exact h
private lemma walk_step (hS : S.IsSimple) (o : Bool) (i : Fin (n + 1))
    (hno : ∀ y, CA.NxEnd y → M.cornerFace y = S.face i → S.cut.cornerFace y ≠ S.hole o) :
    CA.WalkTo (S.cut.σ (S.nxX o i)) (S.nxP o i) := by
  rw [VFCurve.cut_σ_nxX hS, walkTo_iff]
  have hPQ : M.φ.SameCycle (M.α (S.nxQ o i)) (M.α (S.nxP o i)) :=
    (M.face_eq_iff _ _).1 ((VFCurve.face_nxQ o i).trans (VFCurve.face_nxP o i).symm)
  refine wk_gl1 (T := fun v => CA.IsCutC (M.α v)) hPQ (fun v hv hQv hvP hH => ?_)
  have hvf : M.face v = S.face i := ((M.face_eq_iff _ _).2 hQv).symm.trans (VFCurve.face_nxQ o i)
  obtain ⟨h1, h2, h3⟩ := CA.mark_side hS hvf hv hvP hH
  exact hno _ h1 h2 h3
private lemma walk_ins1 (hS : S.IsSimple) {o : Bool} {i : Fin (n + 1)} {y : D} (hy : CA.NxEnd y)
    (hyM : M.cornerFace y = S.face i) (hyZ : S.cut.cornerFace y = S.hole o) :
    CA.WalkTo (S.cut.σ (S.nxX o i)) y := by
  rw [VFCurve.cut_σ_nxX hS, walkTo_iff]
  have hyf : M.face (M.α y) = S.face i := (M.cornerFace_eq y).symm.trans hyM
  have hQY : M.φ.SameCycle (M.α (S.nxQ o i)) (M.α y) :=
    (M.face_eq_iff _ _).1 ((VFCurve.face_nxQ o i).trans hyf.symm)
  have hyZ' : S.cut.face (M.α y) = S.hole o := (S.cut.cornerFace_eq y).symm.trans hyZ
  have hY : HitB M.φ (M.α y) (M.α (S.nxP o i)) (M.α (S.nxQ o i)) :=
    (VFCurve.half_iff hS hyf).2 hyZ'
  have hYP : M.α y ≠ M.α (S.nxP o i) := fun h => CA.nxEnd_ne_nxP hy o i (M.α.injective h)
  refine wk_gl2 (T := fun v => CA.IsCutC (M.α v)) (VFCurve.nxP_ne_nxQ hS o i) hQY hY hYP
    (fun v hv hQv hvP hvY hH => ?_)
  have hvf : M.face v = S.face i := ((M.face_eq_iff _ _).2 hQv).symm.trans (VFCurve.face_nxQ o i)
  obtain ⟨h1, -, h3⟩ := CA.mark_side hS hvf hv hvP hH
  apply hvY
  rw [← CA.nxEnd_unique h1 hy (h3.trans hyZ.symm), α_α']
private lemma walk_ins2 (hS : S.IsSimple) {o : Bool} {i : Fin (n + 1)} {y : D} (hy : CA.NxEnd y)
    (hyM : M.cornerFace y = S.face i) (hyZ : S.cut.cornerFace y = S.hole o) :
    CA.WalkTo (M.σ y) (S.nxP o i) := by
  rw [σ_eq_φα, walkTo_iff]
  have hyf : M.face (M.α y) = S.face i := (M.cornerFace_eq y).symm.trans hyM
  have hYP : M.φ.SameCycle (M.α y) (M.α (S.nxP o i)) :=
    (M.face_eq_iff _ _).1 (hyf.trans (VFCurve.face_nxP o i).symm)
  have hyZ' : S.cut.face (M.α y) = S.hole o := (S.cut.cornerFace_eq y).symm.trans hyZ
  have hY : HitB M.φ (M.α y) (M.α (S.nxP o i)) (M.α (S.nxQ o i)) :=
    (VFCurve.half_iff hS hyf).2 hyZ'
  have hYP' : M.α y ≠ M.α (S.nxP o i) := fun h => CA.nxEnd_ne_nxP hy o i (M.α.injective h)
  refine wk_gl3 (T := fun v => CA.IsCutC (M.α v)) hYP hY hYP' (fun v hv hYv hvP hvY hH => ?_)
  have hvf : M.face v = S.face i := ((M.face_eq_iff _ _).2 hYv).symm.trans hyf
  obtain ⟨h1, -, h3⟩ := CA.mark_side hS hvf hv hvP hH
  apply hvY
  rw [← CA.nxEnd_unique h1 hy (h3.trans hyZ.symm), α_α']
private lemma eS_cases : CA.eS = 0 ∨ CA.eS = 1 := by have := CA.eS_le; omega
private lemma eE_cases : CA.eE = 0 ∨ CA.eE = 1 := by have := CA.eE_le; omega
private lemma eS_eq_zero_of_nxEnd (h : CA.NxEnd (CA.arc.inC 0)) : CA.eS = 0 := by
  unfold eS
  split_ifs with hc
  · obtain ⟨i, hi | hi⟩ := hc
    · exact absurd hi (h.2 i).1
    · exact absurd hi (h.2 i).2
  · rfl
private lemma eE_eq_zero_of_nxEnd (h : CA.NxEnd (CA.arc.outC (Fin.last CA.m))) : CA.eE = 0 := by
  unfold eE
  split_ifs with hc
  · obtain ⟨i, hi | hi⟩ := hc
    · exact absurd hi (h.2 i).1
    · exact absurd hi (h.2 i).2
  · rfl
private lemma hyZ_L (hS : S.IsSimple) : S.cut.cornerFace (CA.arc.inC 0) = S.hole CA.oL :=
  CA.arc.start.trans (CA.bL_eq_hole hS)
private lemma hyZ_R (hS : S.IsSimple) :
    S.cut.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.hole (!CA.oL) :=
  CA.arc.stop.trans (CA.bR_eq_hole hS)
private lemma L_walk (hS : S.IsSimple) {t : ℕ} (ht : t < n ∨ CA.eS = 1) :
    CA.WalkTo (S.cut.σ (S.holeC CA.oL CA.pL t)) (S.holeC CA.oL CA.pL (t + 1)) := by
  rw [VFCurve.holeC_eq_nxX (S := S) CA.oL CA.pL t, VFCurve.holeC_succ_eq_nxP (S := S) CA.oL CA.pL t]
  refine CA.walk_step hS _ _ (fun y hy hyM hyZ => ?_)
  rcases hy.1 with rfl | rfl
  · have he := CA.eS_eq_zero_of_nxEnd hy
    have htn : t < n := by rcases ht with h | h; exact h; omega
    rw [CA.cornerFace_inC_zero hS] at hyM
    exact VFCurve.nxF_ne htn (hS.2 hyM).symm
  · rw [CA.arc.stop, ← CA.bL_eq_hole hS] at hyZ
    exact CA.simple.2.2.2 hyZ.symm
private lemma R_walk (hS : S.IsSimple) {t : ℕ} (ht : t < n ∨ CA.eE = 1) :
    CA.WalkTo (S.cut.σ (S.holeC (!CA.oL) CA.pR t)) (S.holeC (!CA.oL) CA.pR (t + 1)) := by
  rw [VFCurve.holeC_eq_nxX (S := S) (!CA.oL) CA.pR t,
    VFCurve.holeC_succ_eq_nxP (S := S) (!CA.oL) CA.pR t]
  refine CA.walk_step hS _ _ (fun y hy hyM hyZ => ?_)
  rcases hy.1 with rfl | rfl
  · rw [CA.arc.start, ← CA.bR_eq_hole hS] at hyZ
    exact CA.simple.2.2.2 hyZ
  · have he := CA.eE_eq_zero_of_nxEnd hy
    have htn : t < n := by rcases ht with h | h; exact h; omega
    rw [CA.cornerFace_outC_last hS] at hyM
    exact VFCurve.nxF_ne htn (hS.2 hyM).symm
theorem next_inC (hS : S.IsSimple) (k : ℕ) (hk : k < CA.m) :
    CA.Next (CA.arc.inC (k : Fin (CA.m + 1))) (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1))) := by
  have hz0 : S.cut.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) = CA.arc.innerFace ⟨k, hk⟩ :=
    CA.arc.face_α_outC_nat hk
  have hnS := CA.inner_not_S hS ⟨k, hk⟩ hz0
  have hz1 : S.cut.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) =
      CA.arc.innerFace ⟨k, hk⟩ := CA.arc.face_α_inC_nat_succ hk
  have hsame : M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) =
      M.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) :=
    (VFCurve.cut_face_eq_iff_of_not_mem hnS _).1 (hz0.trans hz1.symm)
  have hsc := (M.face_eq_iff _ _).1 hsame
  have h0 := (Perm.SameCycle.refl M.φ (M.α (CA.arc.outC (k : Fin (CA.m + 1))))).apply_left
  unfold Next
  rw [CA.disc_σ_inC, VFCurve.cut_σ_of_ne (notS_of_face hnS), σ_eq_φα, walkTo_iff]
  refine wk_firstMark (T := fun v => CA.IsCutC (M.α v)) (h0.trans hsc)
    (fun v hv hzv hvu => ?_)
  have hvf : M.face (M.α (M.α v)) = M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) := by
    rw [α_α']; exact ((M.face_eq_iff _ _).2 (h0.symm.trans hzv)).symm
  rcases CA.inner_corner_cases hS hk hv hvf with h | h
  · have e : v = M.α (CA.arc.outC (k : Fin (CA.m + 1))) := by rw [← h, α_α']
    rw [e]; exact wk_after hsc
  · exact (hvu (by rw [← h, α_α'])).elim
theorem next_outC (hS : S.IsSimple) (k : ℕ) (hk : k < CA.m) :
    CA.Next (CA.arc.outC ((k + 1 : ℕ) : Fin (CA.m + 1))) (CA.arc.outC (k : Fin (CA.m + 1))) := by
  have hz0 : S.cut.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) = CA.arc.innerFace ⟨k, hk⟩ :=
    CA.arc.face_α_outC_nat hk
  have hnS := CA.inner_not_S hS ⟨k, hk⟩ hz0
  have hz1 : S.cut.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) =
      CA.arc.innerFace ⟨k, hk⟩ := CA.arc.face_α_inC_nat_succ hk
  have hsame : M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) =
      M.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) :=
    (VFCurve.cut_face_eq_iff_of_not_mem hnS _).1 (hz0.trans hz1.symm)
  have hnS1 : ∀ i, M.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) ≠ S.face i :=
    fun i h => hnS i (hsame.trans h)
  have hsc := ((M.face_eq_iff _ _).1 hsame).symm
  have h0 :=
    (Perm.SameCycle.refl M.φ (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1))))).apply_left
  unfold Next
  rw [CA.disc_σ_outC, VFCurve.cut_σ_of_ne (notS_of_face hnS1), σ_eq_φα, walkTo_iff]
  refine wk_firstMark (T := fun v => CA.IsCutC (M.α v)) (h0.trans hsc)
    (fun v hv hzv hvu => ?_)
  have hvf : M.face (M.α (M.α v)) = M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) := by
    rw [α_α']; exact ((M.face_eq_iff _ _).2 (h0.symm.trans hzv)).symm.trans hsame.symm
  rcases CA.inner_corner_cases hS hk hv hvf with h | h
  · exact (hvu (by rw [← h, α_α'])).elim
  · have e : v = M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1))) := by rw [← h, α_α']
    rw [e]; exact wk_after hsc
theorem next_L_first (hS : S.IsSimple) (h : 0 < CA.lenL) :
    CA.Next (CA.arc.outC 0) (S.holeC CA.oL CA.pL CA.eS) := by
  unfold Next
  rw [CA.disc_σ_outC]
  rcases CA.eS_cases with he | he
  · have hns := CA.inC_zero_not_S he
    rw [VFCurve.cut_σ_of_ne hns, he, VFCurve.holeC_zero_eq_nxP]
    exact CA.walk_ins2 hS ⟨Or.inl rfl, hns⟩ (CA.cornerFace_inC_zero hS) (CA.hyZ_L hS)
  · have hn : 0 < n := by unfold lenL at h; omega
    rw [CA.inC_zero_eq_holeC hS he, he]
    exact CA.L_walk hS (t := 0) (Or.inl hn)
theorem next_L_empty (hS : S.IsSimple) (h : CA.lenL = 0) :
    CA.Next (CA.arc.outC 0) (CA.arc.inC 0) := by
  have he : CA.eS = 1 := by have := CA.eS_le; unfold lenL at h; omega
  have hn : n = 0 := by have := CA.eS_le; unfold lenL at h; omega
  unfold Next
  rw [CA.disc_σ_outC]
  have hw := CA.L_walk hS (t := 0) (Or.inr he)
  rw [VFCurve.holeC_congr (S := S) (t := 0 + 1) (t' := 0) (by simp [hn]),
    ← CA.inC_zero_eq_holeC hS he] at hw
  exact hw
theorem next_L_step (hS : S.IsSimple) {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t < n) :
    CA.Next (S.holeC CA.oL CA.pL t) (S.holeC CA.oL CA.pL (t + 1)) := by
  unfold Next
  rw [CA.disc_σ_of_not_arc (CA.holeC_L_not_arc hS h1 h2.le)]
  exact CA.L_walk hS (Or.inl h2)
theorem next_L_last (hS : S.IsSimple) (h : 0 < CA.lenL) :
    CA.Next (S.holeC CA.oL CA.pL n) (CA.arc.inC 0) := by
  have heS : CA.eS ≤ n := by unfold lenL at h; omega
  unfold Next
  rw [CA.disc_σ_of_not_arc (CA.holeC_L_not_arc hS heS le_rfl)]
  rcases CA.eS_cases with he | he
  · rw [VFCurve.holeC_eq_nxX (S := S) CA.oL CA.pL n, VFCurve.nxF_n]
    exact CA.walk_ins1 hS ⟨Or.inl rfl, CA.inC_zero_not_S he⟩ (CA.cornerFace_inC_zero hS)
      (CA.hyZ_L hS)
  · have hw := CA.L_walk hS (t := n) (Or.inr he)
    rw [VFCurve.holeC_congr (S := S) (t := n + 1) (t' := 0) (by simp),
      ← CA.inC_zero_eq_holeC hS he] at hw
    exact hw
theorem next_R_first (hS : S.IsSimple) (h : 0 < CA.lenR) :
    CA.Next (CA.arc.inC (Fin.last CA.m)) (S.holeC (!CA.oL) CA.pR CA.eE) := by
  unfold Next
  rw [CA.disc_σ_inC]
  rcases CA.eE_cases with he | he
  · have hns := CA.outC_last_not_S he
    rw [VFCurve.cut_σ_of_ne hns, he, VFCurve.holeC_zero_eq_nxP]
    exact CA.walk_ins2 hS ⟨Or.inr rfl, hns⟩ (CA.cornerFace_outC_last hS) (CA.hyZ_R hS)
  · have hn : 0 < n := by unfold lenR at h; omega
    rw [CA.outC_last_eq_holeC hS he, he]
    exact CA.R_walk hS (t := 0) (Or.inl hn)
theorem next_R_empty (hS : S.IsSimple) (h : CA.lenR = 0) :
    CA.Next (CA.arc.inC (Fin.last CA.m)) (CA.arc.outC (Fin.last CA.m)) := by
  have he : CA.eE = 1 := by have := CA.eE_le; unfold lenR at h; omega
  have hn : n = 0 := by have := CA.eE_le; unfold lenR at h; omega
  unfold Next
  rw [CA.disc_σ_inC]
  have hw := CA.R_walk hS (t := 0) (Or.inr he)
  rw [VFCurve.holeC_congr (S := S) (t := 0 + 1) (t' := 0) (by simp [hn]),
    ← CA.outC_last_eq_holeC hS he] at hw
  exact hw
theorem next_R_step (hS : S.IsSimple) {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t < n) :
    CA.Next (S.holeC (!CA.oL) CA.pR t) (S.holeC (!CA.oL) CA.pR (t + 1)) := by
  unfold Next
  rw [CA.disc_σ_of_not_arc (CA.holeC_R_not_arc hS h1 h2.le)]
  exact CA.R_walk hS (Or.inl h2)
theorem next_R_last (hS : S.IsSimple) (h : 0 < CA.lenR) :
    CA.Next (S.holeC (!CA.oL) CA.pR n) (CA.arc.outC (Fin.last CA.m)) := by
  have heE : CA.eE ≤ n := by unfold lenR at h; omega
  unfold Next
  rw [CA.disc_σ_of_not_arc (CA.holeC_R_not_arc hS heE le_rfl)]
  rcases CA.eE_cases with he | he
  · rw [VFCurve.holeC_eq_nxX (S := S) (!CA.oL) CA.pR n, VFCurve.nxF_n]
    exact CA.walk_ins1 hS ⟨Or.inr rfl, CA.outC_last_not_S he⟩ (CA.cornerFace_outC_last hS)
      (CA.hyZ_R hS)
  · have hw := CA.R_walk hS (t := n) (Or.inr he)
    rw [VFCurve.holeC_congr (S := S) (t := n + 1) (t' := 0) (by simp),
      ← CA.outC_last_eq_holeC hS he] at hw
    exact hw
end CylArc
end CMap
end GNW
end

-- === MOD 67: GNW.TorusCylDiscSeq ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylArc
lemma val_natCast_le {m a : ℕ} (ha : a ≤ m) : ((a : Fin (m + 1)) : ℕ) = a :=
  Fin.val_cast_of_lt (by omega)
lemma fin_natCast_inj {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (h : (a : Fin (m + 1)) = (b : Fin (m + 1))) : a = b := by
  have h' := congrArg Fin.val h
  rwa [val_natCast_le ha, val_natCast_le hb] at h'
lemma fin_natCast_eq_last_iff {m a : ℕ} (ha : a ≤ m) : (a : Fin (m + 1)) = Fin.last m ↔ a = m := by
  rw [Fin.ext_iff, val_natCast_le ha, Fin.val_last]
lemma fin_natCast_eq_zero_iff {m a : ℕ} (ha : a ≤ m) : (a : Fin (m + 1)) = 0 ↔ a = 0 := by
  rw [Fin.ext_iff, val_natCast_le ha, Fin.val_zero]
variable (CA : CylArc S)
lemma arith : CA.N = 2 * (CA.m + 1) + CA.lenL + CA.lenR ∧ CA.lenL + CA.eS = n + 1 ∧
    CA.lenR + CA.eE = n + 1 ∧ CA.eS ≤ 1 ∧ CA.eE ≤ 1 ∧ CA.Kk = CA.lenL + (CA.m + 1 - CA.eE) := by
  have h1 := CA.eS_le
  have h2 := CA.eE_le
  refine ⟨rfl, ?_, ?_, h1, h2, rfl⟩
  · unfold lenL; omega
  · unfold lenR; omega
theorem N_eq : CA.N = 2 * CA.Kk + CA.eE + CA.eS := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  omega
lemma w_outC_nat {s : ℕ} (hs : s ≤ CA.m) : CA.w s = CA.arc.outC (s : Fin (CA.m + 1)) := by
  unfold w; rw [if_pos hs]
lemma w_outC_fin {s : ℕ} {k : Fin (CA.m + 1)} (hk : s = k.val) : CA.w s = CA.arc.outC k := by
  have := k.isLt
  have hs : s ≤ CA.m := by omega
  rw [CA.w_outC_nat hs]
  congr 1
  apply Fin.ext
  rw [val_natCast_le hs]
  exact hk
lemma w_holeR {s t : ℕ} (h1 : CA.m < s) (h2 : s ≤ CA.m + CA.lenR)
    (ht : CA.m + CA.lenR - s + CA.eE = t) : CA.w s = S.holeC (!CA.oL) CA.pR t := by
  have c1 : ¬ s ≤ CA.m := by omega
  unfold w; rw [if_neg c1, if_pos h2, ht]
lemma w_inC_nat {s k : ℕ} (h1 : CA.m + CA.lenR < s) (h2 : s ≤ 2 * CA.m + 1 + CA.lenR)
    (hk : 2 * CA.m + 1 + CA.lenR - s = k) : CA.w s = CA.arc.inC (k : Fin (CA.m + 1)) := by
  have c1 : ¬ s ≤ CA.m := by omega
  have c2 : ¬ s ≤ CA.m + CA.lenR := by omega
  unfold w; rw [if_neg c1, if_neg c2, if_pos h2, hk]
lemma w_inC_fin {s : ℕ} {k : Fin (CA.m + 1)} (h1 : CA.m + CA.lenR < s)
    (h2 : s ≤ 2 * CA.m + 1 + CA.lenR) (hk : 2 * CA.m + 1 + CA.lenR - s = k.val) :
    CA.w s = CA.arc.inC k := by
  have := k.isLt
  have hk' : k.val ≤ CA.m := by omega
  rw [CA.w_inC_nat h1 h2 hk]
  congr 1
  apply Fin.ext
  rw [val_natCast_le hk']
lemma w_holeL {s t : ℕ} (h1 : 2 * CA.m + 1 + CA.lenR < s) (ht : CA.N - 1 - s + CA.eS = t) :
    CA.w s = S.holeC CA.oL CA.pL t := by
  have c1 : ¬ s ≤ CA.m := by omega
  have c2 : ¬ s ≤ CA.m + CA.lenR := by omega
  have c3 : ¬ s ≤ 2 * CA.m + 1 + CA.lenR := by omega
  unfold w; rw [if_neg c1, if_neg c2, if_neg c3, ht]
lemma w_cases (s : ℕ) :
    (s ≤ CA.m ∧ CA.w s = CA.arc.outC (s : Fin (CA.m + 1))) ∨
    (CA.m < s ∧ s ≤ CA.m + CA.lenR ∧
      CA.w s = S.holeC (!CA.oL) CA.pR (CA.m + CA.lenR - s + CA.eE)) ∨
    (CA.m + CA.lenR < s ∧ s ≤ 2 * CA.m + 1 + CA.lenR ∧
      CA.w s = CA.arc.inC ((2 * CA.m + 1 + CA.lenR - s : ℕ) : Fin (CA.m + 1))) ∨
    (2 * CA.m + 1 + CA.lenR < s ∧ CA.w s = S.holeC CA.oL CA.pL (CA.N - 1 - s + CA.eS)) := by
  by_cases h1 : s ≤ CA.m
  · exact Or.inl ⟨h1, CA.w_outC_nat h1⟩
  by_cases h2 : s ≤ CA.m + CA.lenR
  · exact Or.inr (Or.inl ⟨by omega, h2, CA.w_holeR (by omega) h2 rfl⟩)
  by_cases h3 : s ≤ 2 * CA.m + 1 + CA.lenR
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, CA.w_inC_nat (by omega) h3 rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, CA.w_holeL (by omega) rfl⟩))
lemma holeC_isCut (o : Bool) (p : Fin (n + 1)) (t : ℕ) : CA.IsCutC (S.holeC o p t) := by
  cases o
  · rw [VFCurve.holeC_false]; exact Or.inl ⟨_, Or.inl rfl⟩
  · rw [VFCurve.holeC_true]; exact Or.inl ⟨_, Or.inr rfl⟩
theorem w_isCut (hS : S.IsSimple) {s : ℕ} (hs : s < CA.N) : CA.IsCutC (CA.w s) := by
  rcases CA.w_cases s with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact Or.inr ⟨_, Or.inr rfl⟩
  · exact CA.holeC_isCut _ _ _
  · exact Or.inr ⟨_, Or.inl rfl⟩
  · exact CA.holeC_isCut _ _ _
lemma outC_ne_holeR (hS : S.IsSimple) {k : Fin (CA.m + 1)} {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    CA.arc.outC k ≠ S.holeC (!CA.oL) CA.pR t :=
  fun h => CA.holeC_R_not_arc hS h1 h2 ⟨k, Or.inr h.symm⟩
lemma inC_ne_holeR (hS : S.IsSimple) {k : Fin (CA.m + 1)} {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    CA.arc.inC k ≠ S.holeC (!CA.oL) CA.pR t :=
  fun h => CA.holeC_R_not_arc hS h1 h2 ⟨k, Or.inl h.symm⟩
lemma outC_ne_holeL (hS : S.IsSimple) {k : Fin (CA.m + 1)} {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    CA.arc.outC k ≠ S.holeC CA.oL CA.pL t :=
  fun h => CA.holeC_L_not_arc hS h1 h2 ⟨k, Or.inr h.symm⟩
lemma inC_ne_holeL (hS : S.IsSimple) {k : Fin (CA.m + 1)} {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    CA.arc.inC k ≠ S.holeC CA.oL CA.pL t :=
  fun h => CA.holeC_L_not_arc hS h1 h2 ⟨k, Or.inl h.symm⟩
theorem w_inj (hS : S.IsSimple) {s s' : ℕ} (hs : s < CA.N) (hs' : s' < CA.N)
    (h : CA.w s = CA.w s') : s = s' := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have hne : (!CA.oL) ≠ CA.oL := by cases CA.oL <;> decide
  rcases CA.w_cases s with ⟨a1, e1⟩ | ⟨a1, b1, e1⟩ | ⟨a1, b1, e1⟩ | ⟨a1, e1⟩ <;>
  rcases CA.w_cases s' with ⟨a2, e2⟩ | ⟨a2, b2, e2⟩ | ⟨a2, b2, e2⟩ | ⟨a2, e2⟩ <;>
  rw [e1, e2] at h
  · exact fin_natCast_inj a1 a2 (VFArc.outC_injective CA.simple h)
  · exact absurd h (CA.outC_ne_holeR hS (by omega) (by omega))
  · exact absurd h.symm (VFArc.inC_ne_outC CA.simple _ _)
  · exact absurd h (CA.outC_ne_holeL hS (by omega) (by omega))
  · exact absurd h.symm (CA.outC_ne_holeR hS (by omega) (by omega))
  · have := VFCurve.holeC_inj hS (by omega) (by omega) h
    omega
  · exact absurd h.symm (CA.inC_ne_holeR hS (by omega) (by omega))
  · exact absurd h (VFCurve.holeC_ne hS hne _ _ _ _)
  · exact absurd h (VFArc.inC_ne_outC CA.simple _ _)
  · exact absurd h (CA.inC_ne_holeR hS (by omega) (by omega))
  · have := fin_natCast_inj (by omega) (by omega) (VFArc.inC_injective CA.simple h)
    omega
  · exact absurd h (CA.inC_ne_holeL hS (by omega) (by omega))
  · exact absurd h.symm (CA.outC_ne_holeL hS (by omega) (by omega))
  · exact absurd h.symm (VFCurve.holeC_ne hS hne _ _ _ _)
  · exact absurd h.symm (CA.inC_ne_holeL hS (by omega) (by omega))
  · have := VFCurve.holeC_inj hS (by omega) (by omega) h
    omega
lemma exists_w_arc {x : D} (hx : CA.IsArcC x) : ∃ s < CA.N, CA.w s = x := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  obtain ⟨k, hk | hk⟩ := hx
  · have := k.isLt
    exact ⟨2 * CA.m + 1 + CA.lenR - k.val, by omega,
      (CA.w_inC_fin (s := 2 * CA.m + 1 + CA.lenR - k.val) (k := k) (by omega) (by omega)
        (by omega)).trans hk.symm⟩
  · have := k.isLt
    exact ⟨k.val, by omega, (CA.w_outC_fin (s := k.val) (k := k) rfl).trans hk.symm⟩
lemma exists_w_L (hS : S.IsSimple) {t : ℕ} (ht : t ≤ n) :
    ∃ s < CA.N, CA.w s = S.holeC CA.oL CA.pL t := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  by_cases hte : CA.eS ≤ t
  · exact ⟨CA.N - 1 + CA.eS - t, by omega,
      CA.w_holeL (s := CA.N - 1 + CA.eS - t) (t := t) (by omega) (by omega)⟩
  · have heS1 : CA.eS = 1 := by omega
    have ht0 : t = 0 := by omega
    subst ht0
    rw [← CA.inC_zero_eq_holeC hS heS1]
    exact CA.exists_w_arc ⟨0, Or.inl rfl⟩
lemma exists_w_R (hS : S.IsSimple) {t : ℕ} (ht : t ≤ n) :
    ∃ s < CA.N, CA.w s = S.holeC (!CA.oL) CA.pR t := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  by_cases hte : CA.eE ≤ t
  · exact ⟨CA.m + CA.lenR + CA.eE - t, by omega,
      CA.w_holeR (s := CA.m + CA.lenR + CA.eE - t) (t := t) (by omega) (by omega) (by omega)⟩
  · have heE1 : CA.eE = 1 := by omega
    have ht0 : t = 0 := by omega
    subst ht0
    rw [← CA.outC_last_eq_holeC hS heE1]
    exact CA.exists_w_arc ⟨Fin.last CA.m, Or.inr rfl⟩
theorem exists_w (hS : S.IsSimple) {x : D} (hx : CA.IsCutC x) : ∃ s < CA.N, CA.w s = x := by
  rcases hx with ⟨i, hi | hi⟩ | hx
  · subst hi
    cases hoL : CA.oL
    · obtain ⟨t, ht, he⟩ := VFCurve.exists_holeC (S := S) false CA.pL i
      obtain ⟨s, hs, hw⟩ := CA.exists_w_L hS ht
      rw [hoL] at hw
      exact ⟨s, hs, hw.trans (he.trans (if_neg (by decide)))⟩
    · obtain ⟨t, ht, he⟩ := VFCurve.exists_holeC (S := S) false CA.pR i
      obtain ⟨s, hs, hw⟩ := CA.exists_w_R hS ht
      rw [hoL, Bool.not_true] at hw
      exact ⟨s, hs, hw.trans (he.trans (if_neg (by decide)))⟩
  · subst hi
    cases hoL : CA.oL
    · obtain ⟨t, ht, he⟩ := VFCurve.exists_holeC (S := S) true CA.pR i
      obtain ⟨s, hs, hw⟩ := CA.exists_w_R hS ht
      rw [hoL, Bool.not_false] at hw
      exact ⟨s, hs, hw.trans (he.trans (if_pos rfl))⟩
    · obtain ⟨t, ht, he⟩ := VFCurve.exists_holeC (S := S) true CA.pL i
      obtain ⟨s, hs, hw⟩ := CA.exists_w_L hS ht
      rw [hoL] at hw
      exact ⟨s, hs, hw.trans (he.trans (if_pos rfl))⟩
  · exact CA.exists_w_arc hx
theorem next_w (hS : S.IsSimple) {s : ℕ} (hs : s + 1 < CA.N) : CA.Next (CA.w (s + 1)) (CA.w s) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  by_cases c1 : s + 1 ≤ CA.m
  · rw [CA.w_outC_nat c1, CA.w_outC_nat (s := s) (by omega)]
    exact CA.next_outC hS s (by omega)
  by_cases c2 : s = CA.m
  · rw [CA.w_outC_fin (s := s) (k := Fin.last CA.m) (by rw [Fin.val_last]; exact c2)]
    by_cases hR0 : CA.lenR = 0
    · rw [CA.w_inC_fin (s := s + 1) (k := Fin.last CA.m) (by omega) (by omega)
        (by rw [Fin.val_last]; omega)]
      exact CA.next_R_empty hS hR0
    · rw [CA.w_holeR (s := s + 1) (t := n) (by omega) (by omega) (by omega)]
      exact CA.next_R_last hS (by omega)
  by_cases c3 : s + 1 ≤ CA.m + CA.lenR
  · rw [CA.w_holeR (s := s + 1) (t := CA.m + CA.lenR - s - 1 + CA.eE) (by omega) c3 (by omega),
      CA.w_holeR (s := s) (t := CA.m + CA.lenR - s - 1 + CA.eE + 1) (by omega) (by omega)
        (by omega)]
    exact CA.next_R_step hS (by omega) (by omega)
  by_cases c4 : s = CA.m + CA.lenR
  · rw [CA.w_inC_fin (s := s + 1) (k := Fin.last CA.m) (by omega) (by omega)
        (by rw [Fin.val_last]; omega),
      CA.w_holeR (s := s) (t := CA.eE) (by omega) (by omega) (by omega)]
    exact CA.next_R_first hS (by omega)
  by_cases c5 : s + 1 ≤ 2 * CA.m + 1 + CA.lenR
  · rw [CA.w_inC_nat (s := s + 1) (k := 2 * CA.m + CA.lenR - s) (by omega) c5 (by omega),
      CA.w_inC_nat (s := s) (k := 2 * CA.m + CA.lenR - s + 1) (by omega) (by omega) (by omega)]
    exact CA.next_inC hS _ (by omega)
  by_cases c6 : s = 2 * CA.m + 1 + CA.lenR
  · rw [CA.w_holeL (s := s + 1) (t := n) (by omega) (by omega),
      CA.w_inC_fin (s := s) (k := 0) (by omega) (by omega) (by rw [Fin.val_zero]; omega)]
    exact CA.next_L_last hS (by omega)
  · rw [CA.w_holeL (s := s + 1) (t := CA.N - 2 - s + CA.eS) (by omega) (by omega),
      CA.w_holeL (s := s) (t := CA.N - 2 - s + CA.eS + 1) (by omega) (by omega)]
    exact CA.next_L_step hS (by omega) (by omega)
theorem next_w_wrap (hS : S.IsSimple) : CA.Next (CA.w 0) (CA.w (CA.N - 1)) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  rw [CA.w_outC_fin (s := 0) (k := 0) (by rw [Fin.val_zero])]
  by_cases hL0 : CA.lenL = 0
  · rw [CA.w_inC_fin (s := CA.N - 1) (k := 0) (by omega) (by omega) (by rw [Fin.val_zero]; omega)]
    exact CA.next_L_empty hS hL0
  · rw [CA.w_holeL (s := CA.N - 1) (t := CA.eS) (by omega) (by omega)]
    exact CA.next_L_first hS (by omega)
lemma r0_true (h : CA.oL = true) : CA.r0 = CA.N - CA.lenL := by
  unfold r0; simp [h]
lemma r0_false (h : CA.oL = false) : CA.r0 = CA.eS := by
  unfold r0; simp [h]
lemma pos_true_lt (h : CA.oL = true) {j : ℕ} (hj : j < CA.lenL) :
    (CA.r0 + j) % CA.N = CA.N - CA.lenL + j := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  rw [CA.r0_true h]
  exact Nat.mod_eq_of_lt (by omega)
lemma pos_true_ge (h : CA.oL = true) {j : ℕ} (hj1 : CA.lenL ≤ j) (hj2 : j < CA.N) :
    (CA.r0 + j) % CA.N = j - CA.lenL := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have e : CA.r0 + j = (j - CA.lenL) + CA.N := by rw [CA.r0_true h]; omega
  rw [e, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)
lemma pos_false_lt (h : CA.oL = false) {j : ℕ} (hj : CA.eS + j < CA.N) :
    (CA.r0 + j) % CA.N = CA.eS + j := by
  rw [CA.r0_false h]
  exact Nat.mod_eq_of_lt hj
lemma pos_false_last (h : CA.oL = false) (heS1 : CA.eS = 1) : (CA.r0 + (CA.N - 1)) % CA.N = 0 := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have e : CA.r0 + (CA.N - 1) = CA.N := by rw [CA.r0_false h]; omega
  rw [e, Nat.mod_self]
lemma holeL_high (hS : S.IsSimple) (hoL : CA.oL = true) {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    CA.HighPart (S.holeC CA.oL CA.pL t) := by
  have hna := CA.holeC_L_not_arc hS h1 h2
  rw [hoL, VFCurve.holeC_true] at hna ⊢
  exact CA.highPart_outC_S hS _ hna
lemma holeL_low (hS : S.IsSimple) (hoL : CA.oL = false) {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    CA.LowPart (S.holeC CA.oL CA.pL t) := by
  have hna := CA.holeC_L_not_arc hS h1 h2
  rw [hoL, VFCurve.holeC_false] at hna ⊢
  exact CA.lowPart_inC_S hS _ hna
lemma holeR_high (hS : S.IsSimple) (hoL : CA.oL = false) {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    CA.HighPart (S.holeC (!CA.oL) CA.pR t) := by
  have hna := CA.holeC_R_not_arc hS h1 h2
  rw [hoL, Bool.not_false, VFCurve.holeC_true] at hna ⊢
  exact CA.highPart_outC_S hS _ hna
lemma holeR_low (hS : S.IsSimple) (hoL : CA.oL = true) {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    CA.LowPart (S.holeC (!CA.oL) CA.pR t) := by
  have hna := CA.holeC_R_not_arc hS h1 h2
  rw [hoL, Bool.not_true, VFCurve.holeC_false] at hna ⊢
  exact CA.lowPart_inC_S hS _ hna
lemma not_UI (hS : S.IsSimple) {k : Fin (CA.m + 1)} (h0 : CA.eS = 1 → CA.oL = false → k ≠ 0)
    (h1 : CA.eE = 1 → CA.oL = true → k ≠ Fin.last CA.m) : ¬ CA.UI k := by
  intro hU
  rcases CA.UI_cases hS hU with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact h0 b c a
  · exact h1 b c a
lemma not_UO (hS : S.IsSimple) {k : Fin (CA.m + 1)} (h0 : CA.eS = 1 → CA.oL = true → k ≠ 0)
    (h1 : CA.eE = 1 → CA.oL = false → k ≠ Fin.last CA.m) : ¬ CA.UO k := by
  intro hU
  rcases CA.UO_cases hS hU with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact h0 b c a
  · exact h1 b c a
theorem ee_high (hS : S.IsSimple) {j : ℕ} (hj : j < CA.Kk) : CA.HighPart (CA.ee j) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  unfold ee
  cases hoL : CA.oL
  · rw [CA.pos_false_lt hoL (j := j) (by omega)]
    by_cases h1 : CA.eS + j ≤ CA.m
    · rw [CA.w_outC_nat h1]
      refine CA.highPart_outC hS _ (CA.not_UI hS (fun h _ => ?_) (fun _ h' => ?_))
      · rw [Ne, fin_natCast_eq_zero_iff h1]; omega
      · exact absurd (hoL.symm.trans h') (by decide)
    · rw [CA.w_holeR (s := CA.eS + j) (by omega) (by omega) rfl]
      exact CA.holeR_high hS hoL (by omega) (by omega)
  · by_cases h1 : j < CA.lenL
    · rw [CA.pos_true_lt hoL h1, CA.w_holeL (s := CA.N - CA.lenL + j) (by omega) rfl]
      exact CA.holeL_high hS hoL (by omega) (by omega)
    · have h2 : j - CA.lenL ≤ CA.m := by omega
      rw [CA.pos_true_ge hoL (by omega) (by omega), CA.w_outC_nat h2]
      refine CA.highPart_outC hS _ (CA.not_UI hS (fun _ h' => ?_) (fun h _ => ?_))
      · exact absurd (hoL.symm.trans h') (by decide)
      · rw [Ne, fin_natCast_eq_last_iff h2]; omega
theorem ee_mixed1 (hS : S.IsSimple) {j : ℕ} (h1 : CA.Kk ≤ j) (h2 : j < CA.Kk + CA.eE) :
    CA.MixedPart (CA.ee j) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have heE1 : CA.eE = 1 := by omega
  unfold ee
  cases hoL : CA.oL
  · rw [CA.pos_false_lt hoL (j := j) (by omega),
      CA.w_inC_fin (s := CA.eS + j) (k := Fin.last CA.m) (by omega) (by omega)
        (by rw [Fin.val_last]; omega)]
    exact CA.mixedPart_inC hS _ (CA.UO_last hS heE1 hoL)
  · rw [CA.pos_true_ge hoL (by omega) (by omega),
      CA.w_outC_fin (s := j - CA.lenL) (k := Fin.last CA.m) (by rw [Fin.val_last]; omega)]
    exact CA.mixedPart_outC hS _ (CA.UI_last hS heE1 hoL)
theorem ee_low (hS : S.IsSimple) {j : ℕ} (h1 : CA.Kk + CA.eE ≤ j) (h2 : j < 2 * CA.Kk + CA.eE) :
    CA.LowPart (CA.ee j) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  unfold ee
  cases hoL : CA.oL
  · rw [CA.pos_false_lt hoL (j := j) (by omega)]
    by_cases h3 : CA.eS + j ≤ 2 * CA.m + 1 + CA.lenR
    · have h4 : 2 * CA.m + 1 + CA.lenR - (CA.eS + j) ≤ CA.m := by omega
      rw [CA.w_inC_nat (s := CA.eS + j) (by omega) h3 rfl]
      refine CA.lowPart_inC hS _ (CA.not_UO hS (fun _ h' => ?_) (fun h _ => ?_))
      · exact absurd (hoL.symm.trans h') (by decide)
      · rw [Ne, fin_natCast_eq_last_iff h4]; omega
    · rw [CA.w_holeL (s := CA.eS + j) (by omega) rfl]
      exact CA.holeL_low hS hoL (by omega) (by omega)
  · rw [CA.pos_true_ge hoL (by omega) (by omega)]
    by_cases h3 : j - CA.lenL ≤ CA.m + CA.lenR
    · rw [CA.w_holeR (s := j - CA.lenL) (by omega) h3 rfl]
      exact CA.holeR_low hS hoL (by omega) (by omega)
    · have h4 : 2 * CA.m + 1 + CA.lenR - (j - CA.lenL) ≤ CA.m := by omega
      rw [CA.w_inC_nat (s := j - CA.lenL) (by omega) (by omega) rfl]
      refine CA.lowPart_inC hS _ (CA.not_UO hS (fun h _ => ?_) (fun _ h' => ?_))
      · rw [Ne, fin_natCast_eq_zero_iff h4]; omega
      · exact absurd (hoL.symm.trans h') (by decide)
theorem ee_mixed2 (hS : S.IsSimple) {j : ℕ} (h1 : 2 * CA.Kk + CA.eE ≤ j) (h2 : j < CA.N) :
    CA.MixedPart (CA.ee j) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have heS1 : CA.eS = 1 := by omega
  obtain rfl : j = CA.N - 1 := by omega
  unfold ee
  cases hoL : CA.oL
  · rw [CA.pos_false_last hoL heS1, CA.w_outC_fin (s := 0) (k := 0) (by rw [Fin.val_zero])]
    exact CA.mixedPart_outC hS _ (CA.UI_zero hS heS1 hoL)
  · rw [CA.pos_true_ge hoL (by omega) (by omega),
      CA.w_inC_fin (s := CA.N - 1 - CA.lenL) (k := 0) (by omega) (by omega)
        (by rw [Fin.val_zero]; omega)]
    exact CA.mixedPart_inC hS _ (CA.UO_zero hS heS1 hoL)
end CylArc
end GNW.CMap
end

-- === MOD 68: GNW.TorusCylDisc ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
public structure CylDisc (CA : CylArc S) where
  m' : ℕ
  c : Fin (m' + 1) → D
  Kk : ℕ
  e1 : ℕ
  e2 : ℕ
  he1 : e1 ≤ 1
  he2 : e2 ≤ 1
  hn : m' + 1 = 2 * Kk + e1 + e2
  hcv : Injective fun i => CA.disc.vert (c i)
  B : CA.disc.Face
  hB : ∀ i, CA.disc.cornerFace (c i) = B
  hseg : ∀ i, CA.disc.FirstHit c (CA.disc.σ (c i)) (i + 1)
  term_split : ∀ i, CA.Split (c i)
  split : ∀ d, CA.Split d → ∃ j : Fin (m' + 1), CA.disc.vert d = CA.disc.vert (c (-j))
  high : ∀ j : Fin (m' + 1), j.val < Kk → ∀ d, CA.disc.vert d = CA.disc.vert (c (-j)) → CA.High d
  high_all : ∀ j : Fin (m' + 1), j.val < Kk → ∀ d, M.vert d = M.vert (c (-j)) → CA.High d →
    CA.disc.vert d = CA.disc.vert (c (-j))
  low : ∀ j : Fin (m' + 1), Kk + e1 ≤ j.val → j.val < 2 * Kk + e1 →
    ∀ d, CA.disc.vert d = CA.disc.vert (c (-j)) → CA.Low d
  low_all : ∀ j : Fin (m' + 1), Kk + e1 ≤ j.val → j.val < 2 * Kk + e1 →
    ∀ d, M.vert d = M.vert (c (-j)) → CA.Low d → CA.disc.vert d = CA.disc.vert (c (-j))
  mixed : ∀ j : Fin (m' + 1), (Kk ≤ j.val ∧ j.val < Kk + e1) ∨ 2 * Kk + e1 ≤ j.val →
    ∀ d, CA.disc.vert d = CA.disc.vert (c (-j)) → ¬ CA.High d ∧ ¬ CA.Low d
  high_ex : ∀ d, CA.Split d → ∃ d', M.vert d' = M.vert d ∧ CA.High d'
  low_ex : ∀ d, CA.Split d → ∃ d', M.vert d' = M.vert d ∧ CA.Low d'
  face : ∀ z, CA.disc.face z ≠ B → ∀ w, CA.disc.face w = CA.disc.face z ↔ M.face w = M.face z
  hN : m' + 1 = CA.N
  hKk : Kk = CA.Kk
  he1eq : e1 = CA.eE
  he2eq : e2 = CA.eS
  c_eq : ∀ j : Fin (m' + 1), c (-j) = CA.ee j.val
private lemma mod_cases3 {N A : ℕ} (hN : 0 < N) (hA : A ≤ 2 * N) :
    (A % N = A ∧ A < N) ∨ (A % N = A - N ∧ N ≤ A ∧ A < 2 * N) ∨ (A % N = 0 ∧ A = 2 * N) := by
  rcases Nat.lt_or_ge A N with h1 | h1
  · exact Or.inl ⟨Nat.mod_eq_of_lt h1, h1⟩
  rcases Nat.lt_or_ge A (2 * N) with h2 | h2
  · refine Or.inr (Or.inl ⟨?_, h1, h2⟩)
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
  · refine Or.inr (Or.inr ⟨?_, by omega⟩)
    rw [show A = N * 2 by omega, Nat.mul_mod_right]
namespace CylArc
variable (CA : CylArc S)
lemma two_le_N : 2 ≤ CA.N := by
  unfold N; omega
lemma r0_le_N : CA.r0 ≤ CA.N := by
  have := CA.eS_le
  have := CA.two_le_N
  unfold r0; split_ifs <;> omega
public noncomputable def idx (i : ℕ) : ℕ := (CA.r0 + (CA.N - i)) % CA.N
lemma idx_lt (i : ℕ) : CA.idx i < CA.N := Nat.mod_lt _ (by have := CA.two_le_N; omega)
lemma idx_inj {i i' : ℕ} (hi : i < CA.N) (hi' : i' < CA.N) (h : CA.idx i = CA.idx i') : i = i' := by
  have hN := CA.two_le_N
  have hr := CA.r0_le_N
  unfold idx at h
  rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - i)) (by omega) (by omega) with
    ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - i')) (by omega) (by omega) with
    ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega
lemma idx_succ {i : ℕ} (hi : i < CA.N) :
    (CA.idx i = CA.idx ((i + 1) % CA.N) + 1) ∨
      (CA.idx i = 0 ∧ CA.idx ((i + 1) % CA.N) = CA.N - 1) := by
  have hN := CA.two_le_N
  have hr := CA.r0_le_N
  unfold idx
  rcases Nat.lt_or_ge (i + 1) CA.N with hi1 | hi1
  · rw [Nat.mod_eq_of_lt hi1]
    rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - i)) (by omega) (by omega) with
      ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - (i + 1))) (by omega) (by omega) with
      ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega
  · rw [show i + 1 = CA.N by omega, Nat.mod_self]
    rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - i)) (by omega) (by omega) with
      ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - 0)) (by omega) (by omega) with
      ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega
lemma idx_neg {j : ℕ} (hj : j < CA.N) : CA.idx ((CA.N - j) % CA.N) = (CA.r0 + j) % CA.N := by
  have hN := CA.two_le_N
  have hr := CA.r0_le_N
  unfold idx
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.add_zero, Nat.add_mod_right]
  · rw [Nat.mod_eq_of_lt (show CA.N - j < CA.N by omega), show CA.N - (CA.N - j) = j by omega]
lemma exists_idx {s : ℕ} (hs : s < CA.N) : ∃ j < CA.N, (CA.r0 + j) % CA.N = s := by
  have hN := CA.two_le_N
  have hr := CA.r0_le_N
  refine ⟨(s + CA.N - CA.r0) % CA.N, Nat.mod_lt _ (by omega), ?_⟩
  rw [Nat.add_mod_mod, show CA.r0 + (s + CA.N - CA.r0) = s + CA.N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hs]
lemma firstHit_of_next {m' : ℕ} {c : Fin (m' + 1) → D}
    (hc : ∀ j, CA.IsCutC (c j)) {x : D} {j : Fin (m' + 1)} (h : CA.Next x (c j)) :
    CA.disc.FirstHit c (CA.disc.σ x) j := by
  obtain ⟨t, ht, hmin⟩ := h
  refine ⟨t, ht, fun k hk j' hk' => hmin k hk ?_⟩
  have : M.α ((CA.disc.φ ^ k) (CA.disc.σ x)) = c j' := by
    rw [show CA.disc.α = M.α from rfl] at hk'
    rw [hk', M.α_α]
  rw [this]; exact hc j'
end CylArc
theorem CylArc.exists_cylDisc (hS : S.IsSimple) (CA : CylArc S) : Nonempty (CylDisc CA) := by
  classical
  have hN2 := CA.two_le_N
  have hNeq := CA.N_eq
  have hN1 : CA.N - 1 + 1 = CA.N := by omega
  let c : Fin (CA.N - 1 + 1) → D := fun i => CA.w (CA.idx i.val)
  have hcut : ∀ i, CA.IsCutC (c i) := fun i => CA.w_isCut hS (CA.idx_lt _)
  have hneg : ∀ j : Fin (CA.N - 1 + 1), c (-j) = CA.ee j.val := by
    intro j
    have hj : j.val < CA.N := by have := j.isLt; omega
    show CA.w (CA.idx (-j).val) = CA.w ((CA.r0 + j.val) % CA.N)
    have hv : ((-j : Fin (CA.N - 1 + 1)) : ℕ) = (CA.N - j.val) % CA.N := by
      rw [Fin.coe_neg]; congr 1 <;> omega
    rw [hv, CA.idx_neg hj]
  refine ⟨
    { m' := CA.N - 1
      c := c
      Kk := CA.Kk
      e1 := CA.eE
      e2 := CA.eS
      he1 := CA.eE_le
      he2 := CA.eS_le
      hn := by omega
      hcv := ?_
      B := CA.disc.cornerFace (CA.arc.inC 0)
      hB := fun i => CA.disc_cornerFace_of_cut hS (hcut i)
      hseg := ?_
      term_split := fun i => CA.split_of_cut hS (hcut i)
      split := ?_
      high := ?_
      high_all := ?_
      low := ?_
      low_all := ?_
      mixed := ?_
      high_ex := fun d hd => CA.high_ex hS hd
      low_ex := fun d hd => CA.low_ex hS hd
      face := fun z hz w => CA.disc_face_of_ne hS hz w
      hN := hN1
      hKk := rfl
      he1eq := rfl
      he2eq := rfl
      c_eq := hneg }⟩
  · intro i i' h
    have h1 := CA.cut_inj hS (hcut i) (hcut i') h
    have hi : i.val < CA.N := by have := i.isLt; omega
    have hi' : i'.val < CA.N := by have := i'.isLt; omega
    exact Fin.ext (CA.idx_inj hi hi' (CA.w_inj hS (CA.idx_lt _) (CA.idx_lt _) h1))
  · intro i
    apply CA.firstHit_of_next hcut
    have hi : i.val < CA.N := by have := i.isLt; omega
    have hval : (i + 1).val = (i.val + 1) % CA.N := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]; congr 1 <;> omega
    show CA.Next (CA.w (CA.idx i.val)) (CA.w (CA.idx (i + 1).val))
    rw [hval]
    rcases CA.idx_succ hi with h | ⟨h1, h2⟩
    · rw [h]; exact CA.next_w hS (by rw [← h]; exact CA.idx_lt _)
    · rw [h1, h2]; exact CA.next_w_wrap hS
  · intro d hd
    obtain ⟨x, hx, hdx⟩ := CA.exists_cut_of_split hS hd
    obtain ⟨s, hs, rfl⟩ := CA.exists_w hS hx
    obtain ⟨j, hj, hjs⟩ := CA.exists_idx hs
    refine ⟨⟨j, by omega⟩, ?_⟩
    rw [hneg]
    show CA.disc.vert d = CA.disc.vert (CA.w ((CA.r0 + j) % CA.N))
    rw [hjs]; exact hdx
  · intro j hj d hd
    rw [hneg] at hd
    exact (CA.ee_high hS hj).1 d hd
  · intro j hj d hd hH
    rw [hneg] at hd ⊢
    exact (CA.ee_high hS hj).2 d hd hH
  · intro j hj1 hj2 d hd
    rw [hneg] at hd
    exact (CA.ee_low hS hj1 hj2).1 d hd
  · intro j hj1 hj2 d hd hL
    rw [hneg] at hd ⊢
    exact (CA.ee_low hS hj1 hj2).2 d hd hL
  · intro j hj d hd
    rw [hneg] at hd
    have hjN : j.val < CA.N := by have := j.isLt; omega
    rcases hj with ⟨h1, h2⟩ | h1
    · exact CA.ee_mixed1 hS h1 h2 d hd
    · exact CA.ee_mixed2 hS h1 hjN d hd
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
public noncomputable def K (hMs : M.IsSimple) (hZ : S.cut.IsSphere) : Disc (CA.disc.addApex CD.m' CD.c) :=
  CA.disc.apexDisc (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg
lemma stripNat_lt' (j : Fin (CD.m' + 1)) : stripNat CD.Kk CD.e1 j < CD.m' + 1 := by
  have h1 := j.isLt
  have hn := CD.hn
  have h2 := stripNat_lt (K := CD.Kk) (e1 := CD.e1) (e2 := CD.e2) (j := j.val) (by omega)
  omega
public def pairing : Pairing (CD.m' + 1) where
  π j := ⟨stripNat CD.Kk CD.e1 j, CD.stripNat_lt' j⟩
  invol j := by
    apply Fin.ext
    have h1 := j.isLt
    have hn := CD.hn
    exact stripNat_stripNat (K := CD.Kk) (e1 := CD.e1) (e2 := CD.e2) (j := j.val) (by omega)
end CylDisc
end GNW.CMap
end

-- === MOD 69: GNW.SphereHomology ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {N : CMap D}
public structure SphTreeCotree (M : CMap D) where
  r : M.Vertex
  T : M.BFSTree (fun _ => True) r
  r' : M.homDual.Vertex
  T' : M.homDual.BFSTree (fun d => ¬ T.IsTreeDart d) r'
  cover : ∀ d, T.IsTreeDart d ∨ T'.IsTreeDart d
theorem IsSphere.exists_sphTreeCotree (h : N.IsSphere) [Nonempty D] :
    Nonempty N.SphTreeCotree := by
  classical
  obtain ⟨d0⟩ := ‹Nonempty D›
  have hreach : ∀ v, Relation.ReflTransGen (N.AStep fun _ => True) (N.vert d0) v := by
    intro v
    obtain ⟨e, rfl⟩ := N.vert_surjective v
    induction h.1 d0 e with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rcases hst with rfl | rfl
      · rw [N.vert_σ]; exact ih
      · exact ih.tail ⟨_, trivial, rfl, rfl⟩
  obtain ⟨T⟩ := N.exists_bfsTree (fun _ => True) (N.vert d0) hreach
  have hreach' : ∀ v, Relation.ReflTransGen (N.homDual.AStep fun d => ¬ T.IsTreeDart d)
      (N.homDual.vert d0) v := by
    let R : N.homDual.Vertex → Prop := fun v =>
      Relation.ReflTransGen (N.homDual.AStep fun d => ¬ T.IsTreeDart d) (N.homDual.vert d0) v
    let b : N.Face → ℤ := fun F => if R F then 1 else 0
    have hbal : N.BalancedN (fun d => b (N.face d)) := N.balancedN_face b
    have hsupp : ∀ d, N.flowN (fun d => b (N.face d)) d ≠ 0 → T.IsTreeDart d := by
      intro d hd
      by_contra hT
      apply hd
      have step1 : R (N.face d) → R (N.face (N.α d)) := fun hR => hR.tail ⟨d, hT, rfl, rfl⟩
      have hT' : ¬ T.IsTreeDart (N.α d) := fun h' => hT ((T.isTreeDart_α).1 h')
      have step2 : R (N.face (N.α d)) → R (N.face d) := fun hR =>
        hR.tail ⟨N.α d, hT', rfl, by show N.face (N.α (N.α d)) = N.face d; rw [N.α_α']⟩
      simp only [flowN, b]
      by_cases h1 : R (N.face d)
      · rw [if_pos h1, if_pos (step1 h1), sub_self]
      · rw [if_neg h1, if_neg (fun h2 => h1 (step2 h2)), sub_self]
    have hf := T.eq_zero_of_balanced _ (N.flowN_α _) hbal hsupp
    have hc : ∀ d, b (N.face (N.α d)) = b (N.face d) := fun d => by
      have := congrFun hf d
      simp only [flowN, Pi.zero_apply] at this
      linarith
    have hall : ∀ e, b (N.face e) = b (N.face d0) := by
      intro e
      induction h.1 d0 e with
      | refl => rfl
      | tail _ hst ih =>
        rcases hst with rfl | rfl
        · rw [← N.face_α_eq_face_σ, hc]; exact ih
        · rw [hc]; exact ih
    intro v
    obtain ⟨e, rfl⟩ := N.homDual.vert_surjective v
    have h0 : b (N.face d0) = 1 := if_pos Relation.ReflTransGen.refl
    have := hall e
    rw [h0] at this
    simp only [b] at this
    split_ifs at this with hR
    · exact hR
    · exact absurd this (by norm_num)
  obtain ⟨T'⟩ := N.homDual.exists_bfsTree (fun d => ¬ T.IsTreeDart d) (N.homDual.vert d0) hreach'
  have hdual : ∀ d, T'.IsTreeDart d → ¬ T.IsTreeDart d := by
    rintro d ⟨u, hu, rfl | rfl⟩
    · exact T'.par_A u hu
    · exact fun h' => T'.par_A u hu ((T.isTreeDart_α).1 h')
  have hV : Fintype.card N.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨N.vert d0⟩
  have hF : Fintype.card N.homDual.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨N.homDual.vert d0⟩
  have heu : (Fintype.card N.Vertex : ℤ) - Fintype.card N.Edge +
      Fintype.card N.homDual.Vertex = 2 := by
    have := h.2
    unfold euler numV numE numF at this
    simp only [Nat.card_eq_fintype_card] at this
    have eF : Fintype.card N.Face = Fintype.card N.homDual.Vertex :=
      Fintype.card_congr (Equiv.refl _)
    rw [eF] at this
    exact this
  let E1 : Finset N.Edge := T.edges
  let E2 : Finset N.Edge := T'.edges
  have hmem1 : ∀ d, N.edge d ∈ E1 ↔ T.IsTreeDart d := T.mem_edges_edge
  have hmem2 : ∀ d, N.edge d ∈ E2 ↔ T'.IsTreeDart d := T'.mem_edges_edge
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨d, rfl⟩ := N.edge_surjective e
    exact hdual d ((hmem2 d).1 he2) ((hmem1 d).1 he1)
  have hc1 : E1.card = Fintype.card N.Vertex - 1 := T.card_edges
  have hc2 : E2.card = Fintype.card N.homDual.Vertex - 1 := T'.card_edges
  have hL : (E1 ∪ E2)ᶜ.card = 0 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega
  have hL' : (E1 ∪ E2)ᶜ = ∅ := Finset.card_eq_zero.1 hL
  refine ⟨⟨N.vert d0, T, N.homDual.vert d0, T', fun d => ?_⟩⟩
  by_cases h1 : T.IsTreeDart d
  · exact Or.inl h1
  by_cases h2 : T'.IsTreeDart d
  · exact Or.inr h2
  exfalso
  have hd : N.edge d ∈ (E1 ∪ E2)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_union, not_or]
    exact ⟨fun h' => h1 ((hmem1 d).1 h'), fun h' => h2 ((hmem2 d).1 h')⟩
  rw [hL'] at hd
  simp at hd
namespace SphTreeCotree
variable {M : CMap D}
theorem exists_vertexPotential (K : M.SphTreeCotree) (η : D → ℤ) (hη : M.IsCocycle η) :
    ∃ P : M.Vertex → ℤ, ∀ d, η d = P (M.head d) - P (M.vert d) := by
  obtain ⟨hηα, hηF⟩ := hη
  set a := K.T.pot η with ha
  refine ⟨a, fun d => ?_⟩
  let ζ : D → ℤ := fun d => η d - (a (M.head d) - a (M.vert d))
  have hζα : ∀ d, ζ (M.homDual.α d) = -ζ d := by
    intro d
    show η (M.α d) - (a (M.head (M.α d)) - a (M.vert (M.α d))) =
      -(η d - (a (M.head d) - a (M.vert d)))
    have hh : M.head (M.α d) = M.vert d := by simp [head]
    have hv : M.vert (M.α d) = M.head d := rfl
    rw [hηα, hh, hv]
    ring
  have hζsum : ∀ v : M.homDual.Vertex,
      ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), ζ d = 0 := by
    intro v
    have e1 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), η d = 0 := hηF v
    have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v),
        (a (M.head d) - a (M.vert d)) = 0 := M.sum_face_coboundary a v
    simp only [ζ]
    rw [Finset.sum_sub_distrib, e1, e2, sub_zero]
  have hζsupp : ∀ d, ζ d ≠ 0 → K.T'.IsTreeDart d := by
    intro d hd
    rcases K.cover d with h | h
    · exfalso
      apply hd
      show η d - (a (M.head d) - a (M.vert d)) = 0
      rw [K.T.eq_coboundary_of_isTreeDart η hηα h]
      ring
    · exact h
  have hζ := K.T'.eq_zero_of_balanced ζ hζα hζsum hζsupp
  have := congrFun hζ d
  simp only [ζ, Pi.zero_apply] at this
  linarith
theorem exists_facePotential (K : M.SphTreeCotree) (n : D → ℤ) (hn : M.BalancedN n) :
    ∃ b : M.Face → ℤ, ∀ d, M.flowN n d = b (M.face d) - b (M.face (M.α d)) := by
  have hfα : ∀ d, M.flowN n (M.homDual.α d) = -M.flowN n d := fun d => M.flowN_α n d
  set p := K.T'.pot (M.flowN n) with hp
  let g : D → ℤ := fun d =>
    M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d))
  have hg_dual : ∀ d, K.T'.IsTreeDart d → g d = 0 := by
    intro d hd
    show M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)) = 0
    rw [K.T'.eq_coboundary_of_isTreeDart (M.flowN n) hfα hd, ← hp]
    ring
  have hgα : ∀ d, g (M.α d) = -g d := by
    intro d
    show M.flowN n (M.α d) - (p (M.homDual.head (M.α d)) - p (M.homDual.vert (M.α d))) =
      -(M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)))
    have hh : M.homDual.head (M.α d) = M.homDual.vert d := by
      show M.face (M.α (M.α d)) = M.face d
      rw [M.α_α']
    have hv : M.homDual.vert (M.α d) = M.homDual.head d := rfl
    rw [M.flowN_α, hh, hv]
    ring
  have hgsupp : ∀ d, g d ≠ 0 → K.T.IsTreeDart d := by
    intro d hd
    rcases K.cover d with h | h
    · exact h
    · exact absurd (hg_dual d h) hd
  have hgsum : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d = 0 := by
    intro v
    have e1 := hn v
    have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
        (p (M.homDual.vert d) - p (M.homDual.head d)) = 0 := M.balancedN_face p v
    have : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d =
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN n d +
          ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
            (p (M.homDual.vert d) - p (M.homDual.head d)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by simp only [g]; ring
    rw [this, e1, e2, add_zero]
  have hg := K.T.eq_zero_of_balanced g hgα hgsum hgsupp
  refine ⟨fun F => -p F, fun d => ?_⟩
  have := congrFun hg d
  simp only [g, Pi.zero_apply] at this
  show M.flowN n d = -p (M.homDual.vert d) - -p (M.homDual.head d)
  linarith
end SphTreeCotree
theorem IsSphere.exists_vertexPotential (hs : N.IsSphere) (η : D → ℤ) (hη : N.IsCocycle η) :
    ∃ P : N.Vertex → ℤ, ∀ d, η d = P (N.head d) - P (N.vert d) := by
  rcases isEmpty_or_nonempty D with hD | hD
  · exact ⟨fun _ => 0, fun d => isEmptyElim d⟩
  · obtain ⟨K⟩ := hs.exists_sphTreeCotree
    exact K.exists_vertexPotential η hη
theorem IsSphere.exists_vertexPotential₂ (hs : N.IsSphere) (η : D → ℤ × ℤ)
    (hα : ∀ d, η (N.α d) = -η d)
    (hF : ∀ F : N.Face, ∑ d ∈ Finset.univ.filter (fun d => N.face d = F), η d = 0) :
    ∃ P : N.Vertex → ℤ × ℤ, ∀ d, η d = P (N.head d) - P (N.vert d) := by
  have h1 : N.IsCocycle (fun d => (η d).1) := by
    refine ⟨fun d => ?_, fun F => ?_⟩
    · show (η (N.α d)).1 = -(η d).1
      rw [hα]; rfl
    · rw [← Prod.fst_sum, hF F]; rfl
  have h2 : N.IsCocycle (fun d => (η d).2) := by
    refine ⟨fun d => ?_, fun F => ?_⟩
    · show (η (N.α d)).2 = -(η d).2
      rw [hα]; rfl
    · rw [← Prod.snd_sum, hF F]; rfl
  obtain ⟨P1, hP1⟩ := hs.exists_vertexPotential _ h1
  obtain ⟨P2, hP2⟩ := hs.exists_vertexPotential _ h2
  refine ⟨fun v => (P1 v, P2 v), fun d => ?_⟩
  ext
  · exact hP1 d
  · exact hP2 d
theorem IsSphere.exists_facePotential (hs : N.IsSphere) (m : D → ℤ) (hm : N.BalancedN m) :
    ∃ b : N.Face → ℤ, ∀ d, N.flowN m d = b (N.face d) - b (N.face (N.α d)) := by
  rcases isEmpty_or_nonempty D with hD | hD
  · exact ⟨fun _ => 0, fun d => isEmptyElim d⟩
  · obtain ⟨K⟩ := hs.exists_sphTreeCotree
    exact K.exists_facePotential m hm
end GNW.CMap
end

-- === MOD 70: GNW.TorusLevel ===
section
open Equiv Function
namespace GNW
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
omit [Fintype D] [DecidableEq D] in
@[simp] private lemma vert_σ_pow_m70 (k : ℕ) (d : D) : M.vert ((M.σ ^ k) d) = M.vert d := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, M.vert_σ, ih]
omit [Fintype D] [DecidableEq D] in
@[simp] private lemma vert_σ_symm_m70 (d : D) : M.vert (M.σ.symm d) = M.vert d := by
  conv_rhs => rw [← M.σ.apply_symm_apply d]
  rw [M.vert_σ]
omit [Fintype D] [DecidableEq D] in
@[simp] private lemma head_α_m70 (d : D) : M.head (M.α d) = M.vert d := by
  simp [head]
omit [Fintype D] [DecidableEq D] in
private lemma vert_α_m70 (d : D) : M.vert (M.α d) = M.head d := rfl
public def IsCornerFace (v : M.Vertex) (F : M.Face) : Prop := ∃ c, M.vert c = v ∧ M.cornerFace c = F
omit [Fintype D] [DecidableEq D] in
lemma isCornerFace_cornerFace (c : D) : M.IsCornerFace (M.vert c) (M.cornerFace c) := ⟨c, rfl, rfl⟩
omit [Fintype D] [DecidableEq D] in
lemma isCornerFace_face (d : D) : M.IsCornerFace (M.vert d) (M.face d) :=
  ⟨M.σ.symm d, by simp, by simp [cornerFace]⟩
omit [Fintype D] [DecidableEq D] in
lemma isCornerFace_face_α (d : D) : M.IsCornerFace (M.vert d) (M.face (M.α d)) :=
  ⟨d, rfl, M.cornerFace_eq d⟩
omit [Fintype D] [DecidableEq D] in
lemma isCornerFace_head_face (d : D) : M.IsCornerFace (M.head d) (M.face d) := by
  have := M.isCornerFace_face_α (M.α d)
  simpa [vert_α_m70] using this
omit [Fintype D] [DecidableEq D] in
lemma isCornerFace_head_face_α (d : D) : M.IsCornerFace (M.head d) (M.face (M.α d)) := by
  have := M.isCornerFace_face (M.α d)
  simpa [vert_α_m70] using this
lemma crossing_even (p : M.Face → Prop) [DecidablePred p] (v : M.Vertex) :
    Even (Finset.univ.filter fun d => M.vert d = v ∧ ¬ (p (M.face d) ↔ p (M.face (M.α d)))).card := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  set S := Finset.univ.filter fun d => M.vert d = v with hS
  have h1 : ((Finset.univ.filter fun d => M.vert d = v ∧
      ¬ (p (M.face d) ↔ p (M.face (M.α d)))).card : ZMod 2) =
      ∑ d ∈ S, ((if p (M.face d) then 1 else 0) + (if p (M.face (M.α d)) then 1 else 0)) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases ha : p (M.face d) <;> by_cases hb : p (M.face (M.α d)) <;> simp [ha, hb]; decide
  have h2 : ∑ d ∈ S, (if p (M.face (M.α d)) then (1 : ZMod 2) else 0) =
      ∑ d ∈ S, (if p (M.face d) then (1 : ZMod 2) else 0) := by
    refine Finset.sum_nbij' (fun d => M.σ d) (fun d => M.σ.symm d) ?_ ?_ ?_ ?_ ?_
    · intro d hd; simpa [hS] using hd
    · intro d hd; simpa [hS] using hd
    · intro d _; simp
    · intro d _; simp
    · intro d _; rw [M.face_α_eq_face_σ]
  rw [h1, Finset.sum_add_distrib, h2]
  generalize ∑ d ∈ S, (if p (M.face d) then (1 : ZMod 2) else 0) = x
  fin_cases x <;> decide
lemma degIn_eq_card (F : Finset D) (v : M.Vertex) :
    M.degIn F v = (F.filter fun d => M.vert d = v).card := rfl
omit [Fintype D] [DecidableEq D] in
lemma fReach_symm {F : Finset D} (hF : ∀ d ∈ F, M.α d ∈ F) {v w : M.Vertex}
    (h : M.FReach F v w) : M.FReach F w v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    exact Relation.ReflTransGen.head ⟨M.α d, hF d hd, rfl, by simp⟩ ih
omit [Fintype D] [DecidableEq D] in
lemma fReach_mono {F G : Finset D} (hFG : F ⊆ G) {v w : M.Vertex} (h : M.FReach F v w) :
    M.FReach G v w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨d, hd, h1, h2⟩ := hst
    exact Relation.ReflTransGen.tail ih ⟨d, hFG hd, h1, h2⟩
omit [Fintype D] [DecidableEq D] in
lemma fReach_single {F : Finset D} {d : D} (hd : d ∈ F) : M.FReach F (M.vert d) (M.head d) :=
  Relation.ReflTransGen.single ⟨d, hd, rfl, rfl⟩
public structure IsSimplePathIn (F Q : Finset D) (x y : M.Vertex) : Prop where
  sub : Q ⊆ F
  α_mem : ∀ d ∈ Q, M.α d ∈ Q
  deg_x : M.degIn Q x = 1
  deg_y : M.degIn Q y = 1
  deg_mid : ∀ v, v ≠ x → v ≠ y → M.degIn Q v = 0 ∨ M.degIn Q v = 2
  reach : M.FReach Q x y
  conn : ∀ d ∈ Q, M.FReach Q (M.vert d) x
namespace IsSimplePathIn
variable {M} {F Q : Finset D} {x y : M.Vertex}
lemma symm (h : M.IsSimplePathIn F Q x y) : M.IsSimplePathIn F Q y x where
  sub := h.sub
  α_mem := h.α_mem
  deg_x := h.deg_y
  deg_y := h.deg_x
  deg_mid v h1 h2 := h.deg_mid v h2 h1
  reach := M.fReach_symm h.α_mem h.reach
  conn d hd := (h.conn d hd).trans h.reach
end IsSimplePathIn
end CMap
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
lemma vert_tDart (i : Fin K.n) : M.vert (K.tDart i) = K.ω := by simp [tDart, ω]
lemma head_α_tDart (i : Fin K.n) : M.head (M.α (K.tDart i)) = K.ω := by simp [K.vert_tDart]
lemma vert_α_tDart (i : Fin K.n) : M.vert (M.α (K.tDart i)) = K.t i := rfl
lemma t_ne_ω (i : Fin K.n) : K.t i ≠ K.ω := K.head_ne _ (K.vert_tDart i)
lemma t_injective : Injective K.t := fun i j h => K.term_inj i j h
lemma tDart_injective : Injective K.tDart := fun i j h => K.t_injective (by simp [t, h])
lemma n_pos : 0 < K.n := by
  rw [← K.deg_ω]; exact Finset.card_pos.2 ⟨K.x0, by simp⟩
lemma exists_tDart {d : D} (hd : M.vert d = K.ω) : ∃ i, K.tDart i = d := by
  have hsub : Finset.univ.image K.tDart ⊆ Finset.univ.filter fun d => M.vert d = M.vert K.x0 := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    simpa [ω] using K.vert_tDart i
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [K.deg_ω, Finset.card_image_of_injective _ K.tDart_injective]; simp)
  have : d ∈ Finset.univ.image K.tDart := by rw [heq]; simpa [ω] using hd
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
  exact ⟨i, hi⟩
lemma σ_pow_n : (M.σ ^ K.n) K.x0 = K.x0 := by
  have hv : M.vert ((M.σ ^ K.n) K.x0) = K.ω := by simp [ω]
  obtain ⟨i, hi⟩ := K.exists_tDart hv
  have hlt := i.isLt
  have h2 : (M.σ ^ (K.n - i)) K.x0 = K.x0 := by
    apply (M.σ ^ (i : ℕ)).injective
    rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
    exact hi.symm
  by_cases h0 : (i : ℕ) = 0
  · have : K.tDart i = K.x0 := by simp [tDart, h0]
    rw [← hi, this]
  · exfalso
    have : K.tDart ⟨K.n - i, by omega⟩ = K.tDart ⟨0, K.n_pos⟩ := by
      simp [tDart, h2]
    have := congrArg Fin.val (K.tDart_injective this)
    simp at this; omega
lemma σ_pow_mod (k : ℕ) : (M.σ ^ (k % K.n)) K.x0 = (M.σ ^ k) K.x0 := by
  have h : ∀ m : ℕ, (M.σ ^ (K.n * m)) K.x0 = K.x0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, K.σ_pow_n, ih]
  conv_rhs => rw [← Nat.mod_add_div k K.n, pow_add, Perm.mul_apply, h]
public def prev (i : Fin K.n) : Fin K.n := ⟨((i : ℕ) + K.n - 1) % K.n, Nat.mod_lt _ K.n_pos⟩
lemma σ_tDart_prev (i : Fin K.n) : M.σ (K.tDart (K.prev i)) = K.tDart i := by
  simp only [tDart, prev]
  rw [K.σ_pow_mod, ← Perm.mul_apply, ← pow_succ']
  have : (i : ℕ) + K.n - 1 + 1 = i + K.n := by have := K.n_pos; omega
  rw [this, pow_add, Perm.mul_apply, K.σ_pow_n]
public def gap (i : Fin K.n) : M.Face := M.cornerFace (K.tDart i)
lemma face_α_tDart (i : Fin K.n) : M.face (M.α (K.tDart i)) = K.gap i := (M.cornerFace_eq _).symm
lemma face_tDart (i : Fin K.n) : M.face (K.tDart i) = K.gap (K.prev i) := by
  rw [gap, CMap.cornerFace, K.σ_tDart_prev]
lemma eq_α_tDart {d : D} {i : Fin K.n} (h1 : M.vert d = K.t i) (h2 : M.head d = K.ω) :
    d = M.α (K.tDart i) :=
  K.noMulti d _ (by rw [h1]; rfl) (by rw [h2, CMap.head_α_m70, K.vert_tDart])
lemma head_ne_ω_of_not_t {d : D} (hv : ∀ i, M.vert d ≠ K.t i) : M.head d ≠ K.ω := by
  intro h
  obtain ⟨i, hi⟩ := K.exists_tDart (show M.vert (M.α d) = K.ω from h)
  apply hv i
  simp [t, hi]
public def IsLip (g : M.Face → ℤ) : Prop :=
  ∀ c c' : D, M.vert c = M.vert c' → M.vert c ≠ K.ω →
    |g (M.cornerFace c) - g (M.cornerFace c')| ≤ 1
variable {K} in
lemma IsLip.le {g : M.Face → ℤ} (hg : K.IsLip g) {v : M.Vertex} (hv : v ≠ K.ω) {F F' : M.Face}
    (hF : M.IsCornerFace v F) (hF' : M.IsCornerFace v F') : |g F - g F'| ≤ 1 := by
  obtain ⟨c, rfl, rfl⟩ := hF
  obtain ⟨c', hc', rfl⟩ := hF'
  exact hg c c' hc'.symm hv
variable {K} in
lemma IsLip.faces {g : M.Face → ℤ} (hg : K.IsLip g) {d : D} (hd : M.vert d ≠ K.ω) :
    |g (M.face d) - g (M.face (M.α d))| ≤ 1 :=
  hg.le hd (M.isCornerFace_face d) (M.isCornerFace_face_α d)
public def IsStep (t a b : ℤ) : Prop := (a = t - 1 ∧ b = t) ∨ (a = t ∧ b = t - 1)
public instance (t a b : ℤ) : Decidable (IsStep t a b) := by unfold IsStep; infer_instance
lemma IsStep.symm {t a b : ℤ} (h : IsStep t a b) : IsStep t b a := by
  unfold IsStep at *; omega
lemma isStep_iff_cross {t a b : ℤ} (h : |a - b| ≤ 1) : IsStep t a b ↔ ¬ (a < t ↔ b < t) := by
  rw [abs_le] at h
  unfold IsStep
  constructor
  · intro h1 h2; omega
  · intro h1
    by_cases ha : a < t <;> by_cases hb : b < t <;> simp_all <;> omega
public def layer (g : M.Face → ℤ) (t : ℤ) : Finset D :=
  Finset.univ.filter fun d =>
    M.vert d ≠ K.ω ∧ M.head d ≠ K.ω ∧ IsStep t (g (M.face d)) (g (M.face (M.α d)))
lemma mem_layer {g : M.Face → ℤ} {t : ℤ} {d : D} :
    d ∈ K.layer g t ↔
      M.vert d ≠ K.ω ∧ M.head d ≠ K.ω ∧ IsStep t (g (M.face d)) (g (M.face (M.α d))) := by
  simp [layer]
lemma α_mem_layer {g : M.Face → ℤ} {t : ℤ} {d : D} (h : d ∈ K.layer g t) :
    M.α d ∈ K.layer g t := by
  rw [mem_layer] at *
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h2, by simpa using h1, by simpa using h3.symm⟩
lemma layer_deg_ω (g : M.Face → ℤ) (t : ℤ) : M.degIn (K.layer g t) K.ω = 0 := by
  rw [CMap.degIn_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd h
  exact (K.mem_layer.1 hd).1 h
public def Straddles (g : M.Face → ℤ) (t : ℤ) (i : Fin K.n) : Prop :=
  IsStep t (g (K.gap (K.prev i))) (g (K.gap i))
public instance (g : M.Face → ℤ) (t : ℤ) : DecidablePred (K.Straddles g t) := fun i => by
  unfold Straddles; infer_instance
theorem layer_deg_even {g : M.Face → ℤ} (hg : K.IsLip g) (t : ℤ) {v : M.Vertex}
    (hv : v ≠ K.ω) (hvt : ∀ i, v ≠ K.t i) : Even (M.degIn (K.layer g t) v) := by
  have := M.crossing_even (fun F => g F < t) v
  rw [CMap.degIn_eq_card]
  convert this using 2
  ext d
  simp only [Finset.mem_filter, K.mem_layer, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, -, h3⟩, rfl⟩
    exact ⟨rfl, (isStep_iff_cross (hg.faces h1)).1 h3⟩
  · rintro ⟨rfl, h5⟩
    exact ⟨⟨hv, K.head_ne_ω_of_not_t hvt, (isStep_iff_cross (hg.faces hv)).2 h5⟩, rfl⟩
theorem layer_deg_t_odd_iff {g : M.Face → ℤ} (hg : K.IsLip g) (t : ℤ) (i : Fin K.n) :
    Odd (M.degIn (K.layer g t) (K.t i)) ↔ K.Straddles g t i := by
  set e := M.α (K.tDart i) with he_def
  set C := Finset.univ.filter fun d =>
    M.vert d = K.t i ∧ ¬ (g (M.face d) < t ↔ g (M.face (M.α d)) < t) with hC_def
  have hC : Even C.card := M.crossing_even (fun F => g F < t) (K.t i)
  have hL : (K.layer g t).filter (fun d => M.vert d = K.t i) = C.erase e := by
    ext d
    simp only [Finset.mem_filter, K.mem_layer, Finset.mem_erase, Finset.mem_univ, true_and, C]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨?_, h4, (isStep_iff_cross (hg.faces h1)).1 h3⟩
      rintro rfl
      exact h2 (K.head_α_tDart i)
    · rintro ⟨hne, h4, h5⟩
      have h1 : M.vert d ≠ K.ω := h4 ▸ K.t_ne_ω i
      have h2 : M.head d ≠ K.ω := fun h => hne (K.eq_α_tDart h4 h)
      exact ⟨⟨h1, h2, (isStep_iff_cross (hg.faces h1)).2 h5⟩, h4⟩
  have hve : M.vert e = K.t i := rfl
  have heC : e ∈ C ↔ K.Straddles g t i := by
    have hclose := hg.faces (show M.vert e ≠ K.ω from hve ▸ K.t_ne_ω i)
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, hve]
    rw [← isStep_iff_cross hclose]
    simp only [e, CMap.α_α', K.face_α_tDart, K.face_tDart, Straddles]
    constructor <;> intro h <;> exact IsStep.symm h
  rw [CMap.degIn_eq_card, hL, ← heC]
  by_cases he : e ∈ C
  · simp only [he, iff_true]
    rw [Finset.card_erase_of_mem he]
    obtain ⟨k, hk⟩ := hC
    have : 0 < C.card := Finset.card_pos.2 ⟨e, he⟩
    exact ⟨k - 1, by omega⟩
  · simp only [he, iff_false]
    rw [Finset.erase_eq_of_notMem he, Nat.not_odd_iff_even]
    exact hC
theorem layer_unique {g : M.Face → ℤ} (hg : K.IsLip g) {t t' : ℤ} {v : M.Vertex}
    (h : M.degIn (K.layer g t) v ≠ 0) (h' : M.degIn (K.layer g t') v ≠ 0) : t = t' := by
  obtain ⟨d, hd⟩ := Finset.card_ne_zero.1 h
  obtain ⟨d', hd'⟩ := Finset.card_ne_zero.1 h'
  simp only [Finset.mem_filter, K.mem_layer] at hd hd'
  obtain ⟨⟨h1, -, h3⟩, rfl⟩ := hd
  obtain ⟨⟨-, -, h3'⟩, hv⟩ := hd'
  have a1 := hg.le h1 (M.isCornerFace_face d) (by rw [← hv]; exact M.isCornerFace_face d')
  have a2 := hg.le h1 (M.isCornerFace_face d) (by rw [← hv]; exact M.isCornerFace_face_α d')
  have a3 := hg.le h1 (M.isCornerFace_face_α d) (by rw [← hv]; exact M.isCornerFace_face d')
  have a4 := hg.le h1 (M.isCornerFace_face_α d) (by rw [← hv]; exact M.isCornerFace_face_α d')
  rw [abs_le] at a1 a2 a3 a4
  unfold IsStep at h3 h3'
  omega
end Disc
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
public def dartGraph (F : Finset D) : SimpleGraph M.Vertex :=
  SimpleGraph.fromRel fun v w => ∃ d ∈ F, M.vert d = v ∧ M.head d = w
omit [Fintype D] [DecidableEq D] in
lemma dartGraph_adj {F : Finset D} (hF : ∀ d ∈ F, M.α d ∈ F) {v w : M.Vertex} :
    (M.dartGraph F).Adj v w ↔ v ≠ w ∧ ∃ d ∈ F, M.vert d = v ∧ M.head d = w := by
  simp only [dartGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | ⟨d, hd, h1, h2⟩⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, M.α d, hF d hd, by rw [vert_α_m70, h2], by rw [head_α_m70, h1]⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩
lemma reachable_of_fReach {F : Finset D} {v w : M.Vertex} (h : M.FReach F v w) :
    (M.dartGraph F).Reachable v w := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    by_cases hbc : M.vert d = M.head d
    · rw [← hbc]; exact ih
    · refine ih.trans (SimpleGraph.Adj.reachable ?_)
      simp only [dartGraph, SimpleGraph.fromRel_adj]
      exact ⟨hbc, Or.inl ⟨d, hd, rfl, rfl⟩⟩
omit [Fintype D] [DecidableEq D] in
lemma fReach_of_walk {F Q : Finset D} (hF : ∀ d ∈ F, M.α d ∈ F) {x y : M.Vertex}
    (p : (M.dartGraph F).Walk x y)
    (hQ : ∀ d ∈ F, s(M.vert d, M.head d) ∈ p.edges → d ∈ Q) :
    ∀ {a b : M.Vertex} (q : (M.dartGraph F).Walk a b), (∀ e ∈ q.edges, e ∈ p.edges) →
      ∀ u ∈ q.support, M.FReach Q a u := by
  intro a b q
  induction q with
  | nil =>
    intro _ u hu
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    rw [hu]
    exact Relation.ReflTransGen.refl
  | cons hadj q' ih =>
    rename_i a' c _
    intro hq u hu
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact Relation.ReflTransGen.refl
    · have hedge : s(a', c) ∈ p.edges := hq _ (by simp)
      obtain ⟨-, d, hd, h1, h2⟩ := (M.dartGraph_adj hF).1 hadj
      have hdQ : d ∈ Q := hQ d hd (by rw [h1, h2]; exact hedge)
      exact Relation.ReflTransGen.head ⟨d, hdQ, h1, h2⟩
        (ih (fun e he => hq e (by simp [he])) u hu)
public def level (g : M.Face → ℤ) (d : D) : ℤ := max (g (M.face d)) (g (M.face (M.α d)))
omit [Fintype D] [DecidableEq D] in
lemma level_α (g : M.Face → ℤ) (d : D) : M.level g (M.α d) = M.level g d := by
  simp [level, max_comm]
public def layerUnion (g : M.Face → ℤ) (Q : ℤ → Finset D) : Finset D :=
  Finset.univ.filter fun d => d ∈ Q (M.level g d)
end CMap
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
include K in
theorem exists_simplePath {F : Finset D} (hF : ∀ d ∈ F, M.α d ∈ F) {x y : M.Vertex}
    (hxy : x ≠ y) (h : M.FReach F x y) : ∃ Q, M.IsSimplePathIn F Q x y := by
  obtain ⟨p, hp⟩ := (M.reachable_of_fReach h).some.toPath
  set Q := F.filter fun d => s(M.vert d, M.head d) ∈ p.edges with hQdef
  have hQ : ∀ d ∈ F, s(M.vert d, M.head d) ∈ p.edges → d ∈ Q := fun d hd he =>
    Finset.mem_filter.2 ⟨hd, he⟩
  have hdeg : ∀ v, M.degIn Q v = (p.toSubgraph.neighborSet v).ncard := by
    intro v
    have hset : p.toSubgraph.neighborSet v =
        (((Q.filter fun d => M.vert d = v).image M.head : Finset M.Vertex) : Set M.Vertex) := by
      ext w
      simp only [SimpleGraph.Subgraph.mem_neighborSet,
        SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges, Finset.coe_image, Set.mem_image,
        Finset.mem_coe, Finset.mem_filter, Q]
      constructor
      · intro hw
        obtain ⟨-, d, hd, h1, h2⟩ := (M.dartGraph_adj hF).1 (p.adj_of_mem_edges hw)
        exact ⟨d, ⟨⟨hd, by rw [h1, h2]; exact hw⟩, h1⟩, h2⟩
      · rintro ⟨d, ⟨⟨_, he⟩, h1⟩, h2⟩
        rw [← h1, ← h2]
        exact he
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, CMap.degIn_eq_card]
    intro d hd e he hde
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hd he
    exact K.noMulti d e (by rw [hd.2, he.2]) hde
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hxy
  have hQα : ∀ d ∈ Q, M.α d ∈ Q := by
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    refine ⟨hF d hd.1, ?_⟩
    rw [CMap.vert_α_m70, CMap.head_α_m70, Sym2.eq_swap]
    exact hd.2
  have hreach := M.fReach_of_walk hF p hQ p (fun e he => he)
  refine ⟨Q, Finset.filter_subset _ _, hQα, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdeg, hp.neighborSet_toSubgraph_startpoint hnil, Set.ncard_singleton]
  · rw [hdeg, hp.neighborSet_toSubgraph_endpoint hnil, Set.ncard_singleton]
  · intro v hvx hvy
    rw [hdeg]
    by_cases hv : v ∈ p.support
    · right
      obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hv
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact hvx (by rw [← hk, SimpleGraph.Walk.getVert_zero])
      have hkl' : k < p.length := by
        rcases lt_or_eq_of_le hkl with h | h
        · exact h
        · exact absurd (by rw [← hk, h, SimpleGraph.Walk.getVert_length]) hvy
      rw [← hk]
      exact hp.ncard_neighborSet_toSubgraph_internal_eq_two hk0 hkl'
    · left
      rw [Set.ncard_eq_zero]
      ext w
      simp only [SimpleGraph.Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hw
      exact hv (SimpleGraph.Walk.mem_support_of_adj_toSubgraph hw)
  · exact hreach y p.end_mem_support
  · intro d hd
    have hmem : M.vert d ∈ p.support :=
      p.fst_mem_support_of_mem_edges (Finset.mem_filter.1 hd).2
    exact M.fReach_symm hQα (hreach _ hmem)
theorem layer_fReach {g : M.Face → ℤ} (hg : K.IsLip g) {t : ℤ} {i j : Fin K.n} (hij : i ≠ j)
    (hi : K.Straddles g t i) (hj : K.Straddles g t j)
    (honly : ∀ k, K.Straddles g t k → k = i ∨ k = j) :
    M.FReach (K.layer g t) (K.t i) (K.t j) := by
  classical
  set L := K.layer g t with hL
  set C := Finset.univ.filter fun v => M.FReach L (K.t i) v with hC
  set E := L.filter fun d => M.vert d ∈ C with hE
  have hEeven : ((E.card : ℕ) : ZMod 2) = 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_involution (fun d _ => M.α d) ?_ ?_ ?_ ?_
    · intro d _; simp only [Nat.cast_one]; decide
    · intro d _ _; exact M.α_ne d
    · intro d hd
      simp only [E, C, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact ⟨K.α_mem_layer hd.1, hd.2.tail ⟨d, hd.1, rfl, rfl⟩⟩
    · intro d _; simp
  have hsum : E.card = ∑ v ∈ C, M.degIn L v := by
    rw [Finset.card_eq_sum_card_fiberwise (s := E) (f := M.vert) (t := C)
      (fun d hd => (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2)]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [CMap.degIn_eq_card, hE, Finset.filter_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, h3 ▸ hv, h3⟩
  have hti : K.t i ≠ K.t j := K.t_injective.ne hij
  have hterm : ∀ v, ((M.degIn L v : ℕ) : ZMod 2) =
      (if v = K.t i then 1 else 0) + (if v = K.t j then 1 else 0) := by
    intro v
    by_cases hω : v = K.ω
    · subst hω
      rw [K.layer_deg_ω]
      simp [(K.t_ne_ω i).symm, (K.t_ne_ω j).symm]
    by_cases ht : ∃ k, v = K.t k
    · obtain ⟨k, rfl⟩ := ht
      by_cases hk : K.Straddles g t k
      · rw [(ZMod.natCast_eq_one_iff_odd).2 ((K.layer_deg_t_odd_iff hg t k).2 hk)]
        rcases honly k hk with rfl | rfl
        · simp [hti]
        · simp [hti.symm]
      · have hev : Even (M.degIn L (K.t k)) :=
          Nat.not_odd_iff_even.1 (mt (K.layer_deg_t_odd_iff hg t k).1 hk)
        rw [(ZMod.natCast_eq_zero_iff_even).2 hev]
        have hki : k ≠ i := fun h => hk (h ▸ hi)
        have hkj : k ≠ j := fun h => hk (h ▸ hj)
        simp [K.t_injective.ne hki, K.t_injective.ne hkj]
    · have ht' : ∀ k, v ≠ K.t k := fun k h => ht ⟨k, h⟩
      rw [(ZMod.natCast_eq_zero_iff_even).2 (K.layer_deg_even hg t hω ht')]
      simp [ht' i, ht' j]
  rw [hsum, Nat.cast_sum] at hEeven
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hEeven
  have hiC : K.t i ∈ C := by simp [C]; exact Relation.ReflTransGen.refl
  by_contra hjC
  have hjC' : K.t j ∉ C := by simpa [C] using hjC
  simp only [hiC, hjC', ite_true, ite_false] at hEeven
  exact absurd hEeven (by decide)
theorem exists_layer_path {g : M.Face → ℤ} (hg : K.IsLip g) {t : ℤ} {i j : Fin K.n}
    (hij : i ≠ j) (hi : K.Straddles g t i) (hj : K.Straddles g t j)
    (honly : ∀ k, K.Straddles g t k → k = i ∨ k = j) :
    ∃ Q, M.IsSimplePathIn (K.layer g t) Q (K.t i) (K.t j) :=
  K.exists_simplePath (fun _ hd => K.α_mem_layer hd) (K.t_injective.ne hij)
    (K.layer_fReach hg hij hi hj honly)
lemma level_of_mem_layer {g : M.Face → ℤ} {t : ℤ} {d : D} (h : d ∈ K.layer g t) :
    M.level g d = t := by
  obtain ⟨-, -, h3⟩ := K.mem_layer.1 h
  unfold CMap.level
  unfold IsStep at h3
  rcases h3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact max_eq_right (by omega)
  · exact max_eq_left (by omega)
lemma mem_layerUnion {g : M.Face → ℤ} {Q : ℤ → Finset D} (hsub : ∀ t, Q t ⊆ K.layer g t)
    {d : D} : d ∈ M.layerUnion g Q ↔ ∃ t, d ∈ Q t := by
  simp only [CMap.layerUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact ⟨_, h⟩
  · rintro ⟨t, ht⟩
    rwa [K.level_of_mem_layer (hsub t ht)]
lemma degIn_layerUnion_eq {g : M.Face → ℤ} (hg : K.IsLip g) {Q : ℤ → Finset D}
    (hsub : ∀ t, Q t ⊆ K.layer g t) {t : ℤ} {d0 : D} (hd0 : d0 ∈ Q t) :
    M.degIn (M.layerUnion g Q) (M.vert d0) = M.degIn (Q t) (M.vert d0) := by
  rw [CMap.degIn_eq_card, CMap.degIn_eq_card]
  congr 1
  ext d
  simp only [Finset.mem_filter, K.mem_layerUnion hsub]
  constructor
  · rintro ⟨⟨t', ht'⟩, hv⟩
    have : t' = t := K.layer_unique hg (v := M.vert d0)
      (Finset.card_ne_zero.2 ⟨d, Finset.mem_filter.2 ⟨hsub t' ht', hv⟩⟩)
      (Finset.card_ne_zero.2 ⟨d0, Finset.mem_filter.2 ⟨hsub t hd0, rfl⟩⟩)
    subst this
    exact ⟨ht', hv⟩
  · rintro ⟨h, hv⟩
    exact ⟨⟨t, h⟩, hv⟩
lemma degIn_layerUnion_zero {g : M.Face → ℤ} {Q : ℤ → Finset D}
    (hsub : ∀ t, Q t ⊆ K.layer g t) {v : M.Vertex} (h : ∀ t, ∀ d ∈ Q t, M.vert d ≠ v) :
    M.degIn (M.layerUnion g Q) v = 0 := by
  rw [CMap.degIn_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd hv
  obtain ⟨t, ht⟩ := (K.mem_layerUnion hsub).1 hd
  exact h t d ht hv
theorem isLinkage_layerUnion {g : M.Face → ℤ} (hg : K.IsLip g)
    (hcount : ∀ t, (Finset.univ.filter (K.Straddles g t)).card = 0 ∨
      (Finset.univ.filter (K.Straddles g t)).card = 2)
    (hflat : ∀ i, g (K.gap (K.prev i)) = g (K.gap i) →
      ∀ c, M.vert c = K.t i → g (M.cornerFace c) = g (K.gap i))
    (P : Pairing K.n)
    (hP : ∀ i, P.π i ≠ i → ∃ t, K.Straddles g t i ∧ K.Straddles g t (P.π i))
    (hPfix : ∀ i, P.π i = i → g (K.gap (K.prev i)) = g (K.gap i))
    (Q : ℤ → Finset D)
    (hQ0 : ∀ t, (∀ i, ¬ K.Straddles g t i) → Q t = ∅)
    (hQ : ∀ t i j, i ≠ j → K.Straddles g t i → K.Straddles g t j →
      M.IsSimplePathIn (K.layer g t) (Q t) (K.t i) (K.t j)) :
    K.IsLinkage P (M.layerUnion g Q) := by
  have hpair : ∀ t, (∃ i, K.Straddles g t i) →
      ∃ i j, i ≠ j ∧ K.Straddles g t i ∧ K.Straddles g t j := by
    rintro t ⟨i, hi⟩
    rcases hcount t with h0 | h2
    · exact absurd h0 (Finset.card_ne_zero.2 ⟨i, by simpa using hi⟩)
    · obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 h2
      have ha : a ∈ Finset.univ.filter (K.Straddles g t) := by rw [hs]; simp
      have hb : b ∈ Finset.univ.filter (K.Straddles g t) := by rw [hs]; simp
      exact ⟨a, b, hab, (Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2⟩
  have hpath : ∀ t, ∀ d ∈ Q t,
      ∃ i j, i ≠ j ∧ M.IsSimplePathIn (K.layer g t) (Q t) (K.t i) (K.t j) := by
    intro t d hd
    by_cases hs : ∃ i, K.Straddles g t i
    · obtain ⟨i, j, hij, hi, hj⟩ := hpair t hs
      exact ⟨i, j, hij, hQ t i j hij hi hj⟩
    · rw [hQ0 t (fun i hi => hs ⟨i, hi⟩)] at hd
      simp at hd
  have hsub : ∀ t, Q t ⊆ K.layer g t := by
    intro t d hd
    obtain ⟨i, j, -, hp⟩ := hpath t d hd
    exact hp.sub hd
  have hflat' : ∀ i, P.π i = i → ∀ t, ∀ d ∈ Q t, M.vert d ≠ K.t i := by
    intro i hi t d hd hv
    have h3 := (K.mem_layer.1 (hsub t hd)).2.2
    have e1 := hflat i (hPfix i hi) (M.σ.symm d) (by simpa using hv)
    have e2 := hflat i (hPfix i hi) d hv
    rw [show M.cornerFace (M.σ.symm d) = M.face d by simp [CMap.cornerFace]] at e1
    rw [M.cornerFace_eq] at e2
    rw [e1, e2] at h3
    unfold IsStep at h3
    omega
  have hunion : ∀ t, Q t ⊆ M.layerUnion g Q := fun t d hd =>
    (K.mem_layerUnion hsub).2 ⟨t, hd⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨t, ht⟩ := (K.mem_layerUnion hsub).1 hd
    obtain ⟨i, j, -, hp⟩ := hpath t d ht
    exact hunion t (hp.α_mem d ht)
  · intro d hd
    obtain ⟨t, ht⟩ := (K.mem_layerUnion hsub).1 hd
    exact (K.mem_layer.1 (hsub t ht)).1
  · intro v
    by_cases h : ∃ t, ∃ d ∈ Q t, M.vert d = v
    · obtain ⟨t, d, hd, rfl⟩ := h
      rw [K.degIn_layerUnion_eq hg hsub hd]
      obtain ⟨i, j, -, hp⟩ := hpath t d hd
      by_cases hvi : M.vert d = K.t i
      · rw [hvi, hp.deg_x]; omega
      by_cases hvj : M.vert d = K.t j
      · rw [hvj, hp.deg_y]; omega
      rcases hp.deg_mid _ hvi hvj with h | h <;> omega
    · have h' : ∀ t, ∀ d ∈ Q t, M.vert d ≠ v := fun t d hd hv => h ⟨t, d, hd, hv⟩
      rw [K.degIn_layerUnion_zero hsub h']
      omega
  · intro i
    by_cases hπ : P.π i = i
    · simp only [hπ, ↓reduceIte]
      exact K.degIn_layerUnion_zero hsub (hflat' i hπ)
    · simp only [hπ, ↓reduceIte]
      obtain ⟨t, hi, hπi⟩ := hP i hπ
      have hp := hQ t i (P.π i) (Ne.symm hπ) hi hπi
      have hpos : 0 < M.degIn (Q t) (K.t i) := by rw [hp.deg_x]; omega
      rw [CMap.degIn_eq_card] at hpos
      obtain ⟨d, hd⟩ := Finset.card_pos.1 hpos
      rw [Finset.mem_filter] at hd
      rw [← hd.2, K.degIn_layerUnion_eq hg hsub hd.1, hd.2, hp.deg_x]
  · intro v hv
    by_cases h : ∃ t, ∃ d ∈ Q t, M.vert d = v
    · obtain ⟨t, d, hd, rfl⟩ := h
      rw [K.degIn_layerUnion_eq hg hsub hd]
      obtain ⟨i, j, -, hp⟩ := hpath t d hd
      rcases hp.deg_mid _ (hv i) (hv j) with h | h <;> omega
    · have h' : ∀ t, ∀ d ∈ Q t, M.vert d ≠ v := fun t d hd hv => h ⟨t, d, hd, hv⟩
      rw [K.degIn_layerUnion_zero hsub h']
      omega
  · intro i
    by_cases hπ : P.π i = i
    · rw [hπ]
      exact Relation.ReflTransGen.refl
    · obtain ⟨t, hi, hπi⟩ := hP i hπ
      exact M.fReach_mono (hunion t) (hQ t i (P.π i) (Ne.symm hπ) hi hπi).reach
  · intro d hd
    obtain ⟨t, ht⟩ := (K.mem_layerUnion hsub).1 hd
    obtain ⟨i, j, -, hp⟩ := hpath t d ht
    exact ⟨i, M.fReach_mono (hunion t) (hp.conn d ht)⟩
theorem exists_layerPaths {g : M.Face → ℤ} (hg : K.IsLip g)
    (hcount : ∀ t, (Finset.univ.filter (K.Straddles g t)).card = 0 ∨
      (Finset.univ.filter (K.Straddles g t)).card = 2) :
    ∃ Q : ℤ → Finset D, (∀ t, (∀ i, ¬ K.Straddles g t i) → Q t = ∅) ∧
      ∀ t i j, i ≠ j → K.Straddles g t i → K.Straddles g t j →
        M.IsSimplePathIn (K.layer g t) (Q t) (K.t i) (K.t j) := by
  have key : ∀ t, ∃ Qt : Finset D, ((∀ i, ¬ K.Straddles g t i) → Qt = ∅) ∧
      ∀ i j, i ≠ j → K.Straddles g t i → K.Straddles g t j →
        M.IsSimplePathIn (K.layer g t) Qt (K.t i) (K.t j) := by
    intro t
    rcases hcount t with h0 | h2
    · refine ⟨∅, fun _ => rfl, fun i j _ hi _ => ?_⟩
      exact absurd h0 (Finset.card_ne_zero.2 ⟨i, by simpa using hi⟩)
    · obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 h2
      have hmem : ∀ k, K.Straddles g t k ↔ k = a ∨ k = b := by
        intro k
        have := Finset.ext_iff.1 hs k
        simpa using this
      obtain ⟨Qt, hQt⟩ := K.exists_layer_path hg hab ((hmem a).2 (Or.inl rfl))
        ((hmem b).2 (Or.inr rfl)) (fun k hk => (hmem k).1 hk)
      refine ⟨Qt, fun h => absurd ((hmem a).2 (Or.inl rfl)) (h a), ?_⟩
      intro i j hij hi hj
      rcases (hmem i).1 hi with rfl | rfl <;> rcases (hmem j).1 hj with rfl | rfl
      · exact absurd rfl hij
      · exact hQt
      · exact hQt.symm
      · exact absurd rfl hij
  choose Q hQ0 hQ using key
  exact ⟨Q, hQ0, hQ⟩
theorem exists_isLinkage {g : M.Face → ℤ} (hg : K.IsLip g)
    (hcount : ∀ t, (Finset.univ.filter (K.Straddles g t)).card = 0 ∨
      (Finset.univ.filter (K.Straddles g t)).card = 2)
    (hflat : ∀ i, g (K.gap (K.prev i)) = g (K.gap i) →
      ∀ c, M.vert c = K.t i → g (M.cornerFace c) = g (K.gap i))
    (P : Pairing K.n)
    (hP : ∀ i, P.π i ≠ i → ∃ t, K.Straddles g t i ∧ K.Straddles g t (P.π i))
    (hPfix : ∀ i, P.π i = i → g (K.gap (K.prev i)) = g (K.gap i)) :
    ∃ F, K.IsLinkage P F := by
  obtain ⟨Q, hQ0, hQ⟩ := K.exists_layerPaths hg hcount
  exact ⟨_, K.isLinkage_layerUnion hg hcount hflat P hP hPfix Q hQ0 hQ⟩
public def faceGraph : SimpleGraph M.Face where
  Adj F F' := F ≠ F' ∧ ∃ c c', M.vert c = M.vert c' ∧ M.vert c ≠ K.ω ∧
    M.cornerFace c = F ∧ M.cornerFace c' = F'
  symm := ⟨fun _ _ ⟨hne, c, c', h1, h2, h3, h4⟩ => ⟨hne.symm, c', c, h1.symm, h1 ▸ h2, h4, h3⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
public noncomputable def faceDist (F F' : M.Face) : ℕ := K.faceGraph.dist F F'
lemma faceGraph_adj_of_corner {v : M.Vertex} (hv : v ≠ K.ω) {F F' : M.Face}
    (hF : M.IsCornerFace v F) (hF' : M.IsCornerFace v F') (hne : F ≠ F') :
    K.faceGraph.Adj F F' := by
  obtain ⟨c, rfl, rfl⟩ := hF
  obtain ⟨c', hc', rfl⟩ := hF'
  exact ⟨hne, c, c', hc'.symm, hv, rfl, rfl⟩
lemma faceDist_le_one {v : M.Vertex} (hv : v ≠ K.ω) {F F' : M.Face}
    (hF : M.IsCornerFace v F) (hF' : M.IsCornerFace v F') : K.faceDist F F' ≤ 1 := by
  by_cases h : F = F'
  · subst h; simp [faceDist]
  · rw [faceDist, SimpleGraph.dist_eq_one_iff_adj.2 (K.faceGraph_adj_of_corner hv hF hF' h)]
lemma faceGraph_reachable_of_corner {v : M.Vertex} (hv : v ≠ K.ω) {F F' : M.Face}
    (hF : M.IsCornerFace v F) (hF' : M.IsCornerFace v F') : K.faceGraph.Reachable F F' := by
  by_cases h : F = F'
  · subst h; exact SimpleGraph.Reachable.refl _
  · exact (K.faceGraph_adj_of_corner hv hF hF' h).reachable
lemma faceGraph_reachable_α (d : D) : K.faceGraph.Reachable (M.face d) (M.face (M.α d)) := by
  by_cases h : M.vert d = K.ω
  · exact K.faceGraph_reachable_of_corner (K.head_ne d h) (M.isCornerFace_head_face d)
      (M.isCornerFace_head_face_α d)
  · exact K.faceGraph_reachable_of_corner h (M.isCornerFace_face d) (M.isCornerFace_face_α d)
theorem faceGraph_connected : K.faceGraph.Connected := by
  have : Nonempty M.Face := ⟨M.face K.x0⟩
  refine ⟨fun F F' => ?_⟩
  obtain ⟨d, rfl⟩ := M.face_surjective F
  obtain ⟨e, rfl⟩ := M.face_surjective F'
  induction K.sphere.1 d e with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hst ih =>
    rcases hst with rfl | rfl
    · rw [← M.face_α_eq_face_σ]
      exact ih.trans (K.faceGraph_reachable_α _)
    · exact ih.trans (K.faceGraph_reachable_α _)
variable {K} in
theorem IsLip.abs_sub_le_faceDist {g : M.Face → ℤ} (hg : K.IsLip g) (F F' : M.Face) :
    |g F - g F'| ≤ K.faceDist F F' := by
  obtain ⟨p, hp⟩ := K.faceGraph_connected.exists_walk_length_eq_dist F F'
  rw [faceDist, ← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons u v w hadj p ih =>
    have h12 : |g u - g v| ≤ 1 := by
      obtain ⟨-, c1, c2, h1, h2, e1, e2⟩ := hadj
      rw [← e1, ← e2]
      exact hg c1 c2 h1 h2
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    have := abs_sub_le (g u) (g v) (g w)
    linarith
lemma univ_nonempty_fin : (Finset.univ : Finset (Fin K.n)).Nonempty :=
  ⟨⟨0, K.n_pos⟩, Finset.mem_univ _⟩
public noncomputable def extend (val : Fin K.n → ℤ) (F : M.Face) : ℤ :=
  Finset.univ.inf' K.univ_nonempty_fin fun i => val i + (K.faceDist (K.gap i) F : ℤ)
theorem extend_gap (val : Fin K.n → ℤ)
    (hval : ∀ i j, |val i - val j| ≤ (K.faceDist (K.gap i) (K.gap j) : ℤ)) (j : Fin K.n) :
    K.extend val (K.gap j) = val j := by
  apply le_antisymm
  · refine (Finset.inf'_le _ (Finset.mem_univ j)).trans ?_
    simp [faceDist]
  · refine Finset.le_inf' _ _ fun i _ => ?_
    have := hval i j
    rw [abs_le] at this
    linarith
theorem extend_isLip (val : Fin K.n → ℤ) : K.IsLip (K.extend val) := by
  have key : ∀ F F', K.faceDist F F' ≤ 1 → K.extend val F' ≤ K.extend val F + 1 := by
    intro F F' hFF
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' K.univ_nonempty_fin
      (fun i => val i + (K.faceDist (K.gap i) F : ℤ))
    have htri : K.faceDist (K.gap i) F' ≤ K.faceDist (K.gap i) F + K.faceDist F F' :=
      K.faceGraph_connected.dist_triangle
    have h2 : (K.faceDist (K.gap i) F' : ℤ) ≤ K.faceDist (K.gap i) F + 1 := by
      exact_mod_cast htri.trans (Nat.add_le_add_left hFF _)
    calc K.extend val F' ≤ val i + (K.faceDist (K.gap i) F' : ℤ) :=
          Finset.inf'_le _ (Finset.mem_univ i)
      _ ≤ val i + K.faceDist (K.gap i) F + 1 := by linarith
      _ = K.extend val F + 1 := by rw [extend, hi]
  intro c c' hcc hc
  have hF : M.IsCornerFace (M.vert c) (M.cornerFace c) := M.isCornerFace_cornerFace c
  have hF' : M.IsCornerFace (M.vert c) (M.cornerFace c') := ⟨c', hcc.symm, rfl⟩
  have k1 := key _ _ (K.faceDist_le_one hc hF hF')
  have k2 := key _ _ (K.faceDist_le_one hc hF' hF)
  rw [abs_le]
  constructor <;> linarith
variable {K} in
theorem IsLip.max {g h : M.Face → ℤ} (hg : K.IsLip g) (hh : K.IsLip h) :
    K.IsLip fun F => max (g F) (h F) := fun c c' hcc hc =>
  (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hg c c' hcc hc) (hh c c' hcc hc))
variable {K} in
theorem IsLip.min {g h : M.Face → ℤ} (hg : K.IsLip g) (hh : K.IsLip h) :
    K.IsLip fun F => min (g F) (h F) := fun c c' hcc hc =>
  (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hg c c' hcc hc) (hh c c' hcc hc))
end Disc
end GNW
end

-- === MOD 71: GNW.TorusCylLinkVert ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
section General
variable {E : Type*} [Fintype E] [DecidableEq E] (N : CMap E)
theorem balanced_of_ne (C : Finset E) (v0 : N.Vertex)
    (h : ∀ v, v ≠ v0 → (C.filter fun d => N.vert d = v).card = (C.filter fun d => N.head d = v).card) :
    N.Balanced C := by
  have e1 : C.card = ∑ v, (C.filter fun d => N.vert d = v).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (N.vert x))
  have e2 : C.card = ∑ v, (C.filter fun d => N.head d = v).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (N.head x))
  have s1 := Finset.add_sum_erase (Finset.univ : Finset N.Vertex)
    (fun v => (C.filter fun d => N.vert d = v).card) (Finset.mem_univ v0)
  have s2 := Finset.add_sum_erase (Finset.univ : Finset N.Vertex)
    (fun v => (C.filter fun d => N.head d = v).card) (Finset.mem_univ v0)
  have s3 : ∑ v ∈ (Finset.univ : Finset N.Vertex).erase v0, (C.filter fun d => N.vert d = v).card =
      ∑ v ∈ (Finset.univ : Finset N.Vertex).erase v0, (C.filter fun d => N.head d = v).card :=
    Finset.sum_congr rfl fun v hv => h v (Finset.ne_of_mem_erase hv)
  intro v
  by_cases hv : v = v0
  · subst hv
    omega
  · exact h v hv
lemma flowN_ind_cases (C : Finset E) (x : E) :
    N.flowN (ind C) x = -1 ∨ N.flowN (ind C) x = 0 ∨ N.flowN (ind C) x = 1 := by
  unfold flowN ind
  split_ifs <;> simp
lemma mem_of_flowN_ind_eq_one {C : Finset E} {x : E} (h : N.flowN (ind C) x = 1) : x ∈ C := by
  unfold flowN ind at h
  by_contra hx
  rw [if_neg hx] at h
  split_ifs at h <;> omega
lemma α_mem_of_flowN_ind_eq_neg_one {C : Finset E} {x : E} (h : N.flowN (ind C) x = -1) :
    N.α x ∈ C := by
  unfold flowN ind at h
  by_contra hx
  rw [if_neg hx] at h
  split_ifs at h <;> omega
end General
namespace CylArc
variable {CA : CylArc S}
lemma lk_high_of_mem {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) {d : D}
    (hd : d ∈ A) : CA.High d :=
  ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.1 d hd hi, fun k hk => hpos.1 k d hd hk⟩
lemma lk_low_of_mem {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) {e : D}
    (he : e ∈ A) : CA.Low (M.α e) :=
  ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.2 e he hi,
    fun k hk => hpos.2.1 k e he hk⟩
lemma lk_not_high_low {d : D} (hs : CA.Split d) (hh : CA.High d) (hl : CA.Low d) : False := by
  rcases hs with ⟨i, hi⟩ | ⟨k, hk⟩
  · exact hl.1 i hi (hh.1 i hi)
  · exact hl.2 k hk (hh.2 k hk)
lemma lk_exists_out {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) {d : D}
    (hs : CA.Split d) : ∃ d' ∈ A, M.vert d' = M.vert d := by
  by_cases hS0 : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hS0
    obtain ⟨d', hd'A, hd's⟩ := (TorusCoords.tight_local hτ hA S hSN i).1
    exact ⟨d', hd'A, (VFCurve.mem_sector_vert hd's).trans hi.symm⟩
  · push_neg at hS0
    rcases hs with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact absurd hi (hS0 i)
    have hv : M.vert d = M.vert (CA.arc.inC k) :=
      VFCurve.vert_eq_of_cut_vert_eq (S := S) (show S.cut.vert d = S.cut.vert (CA.arc.inC k) from hk)
    obtain ⟨d', hd'A, hd'k⟩ := hpos.2.2 k (fun i h => hS0 i (hv.trans h))
    exact ⟨d', hd'A, (VFCurve.vert_eq_of_cut_vert_eq (S := S)
      (show S.cut.vert d' = S.cut.vert (CA.arc.inC k) from hd'k)).trans hv.symm⟩
lemma lk_disc_vert_iff_of_not_split {d0 : D} (h0 : ¬ CA.Split d0) (d : D) :
    CA.disc.vert d = CA.disc.vert d0 ↔ M.vert d = M.vert d0 :=
  ⟨CA.vert_eq_of_disc_vert_eq, fun h => (CA.disc_vert_eq_of_not_split h0 h.symm).symm⟩
lemma lk_split_of_disc_vert {d d' : D} (h : CA.disc.vert d = CA.disc.vert d') (hs : CA.Split d) :
    CA.Split d' :=
  (CA.split_iff_of_vert_eq (CA.vert_eq_of_disc_vert_eq h)).1 hs
end CylArc
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma lk_hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
public def lkHi (j : Fin (CD.m' + 1)) : Prop := j.val < CD.Kk
public def lkLo (j : Fin (CD.m' + 1)) : Prop := CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
public instance (j : Fin (CD.m' + 1)) : Decidable (CD.lkHi j) := by unfold lkHi; infer_instance
public instance (j : Fin (CD.m' + 1)) : Decidable (CD.lkLo j) := by unfold lkLo; infer_instance
public def lkP (A : Finset D) : D ⊕ (Fin (CD.m' + 1) × Bool) → Prop
  | Sum.inl d => d ∈ A
  | Sum.inr (i, true) => CD.lkHi (-i)
  | Sum.inr (i, false) => CD.lkLo (-i)
public instance (A : Finset D) : DecidablePred (CD.lkP A) := by
  intro x
  rcases x with d | ⟨i, _ | _⟩ <;> unfold lkP <;> infer_instance
public def lkA (A : Finset D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  Finset.univ.filter (CD.lkP A)
@[simp] lemma mem_lkA_inl {A : Finset D} {d : D} : Sum.inl d ∈ CD.lkA A ↔ d ∈ A := by
  simp [lkA, lkP]
@[simp] lemma mem_lkA_inr_true {A : Finset D} {i : Fin (CD.m' + 1)} :
    Sum.inr (i, true) ∈ CD.lkA A ↔ CD.lkHi (-i) := by
  simp [lkA, lkP]
@[simp] lemma mem_lkA_inr_false {A : Finset D} {i : Fin (CD.m' + 1)} :
    Sum.inr (i, false) ∈ CD.lkA A ↔ CD.lkLo (-i) := by
  simp [lkA, lkP]
lemma lk_vert_inl (d d0 : D) :
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) ↔
      CA.disc.vert d = CA.disc.vert d0 := by
  rw [CA.disc.addApex_vert_eq_iff CD.lk_hc]
  simp [apexVLabel]
lemma lk_vert_inr_true (i : Fin (CD.m' + 1)) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (i, true)) ≠
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  rw [Ne, CA.disc.addApex_vert_eq_iff CD.lk_hc]
  simp [apexVLabel]
lemma lk_vert_inr_false (i : Fin (CD.m' + 1)) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (i, false)) =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) ↔ CA.disc.vert (CD.c i) = CA.disc.vert d0 := by
  rw [CA.disc.addApex_vert_eq_iff CD.lk_hc]
  simp [apexVLabel]
lemma lk_head_inl (d d0 : D) :
    (CA.disc.addApex CD.m' CD.c).head (Sum.inl d) = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) ↔
      CA.disc.vert (M.α d) = CA.disc.vert d0 := by
  rw [head, addApex_α_inl]
  exact CD.lk_vert_inl _ _
lemma lk_head_inr_true (i : Fin (CD.m' + 1)) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).head (Sum.inr (i, true)) =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) ↔ CA.disc.vert (CD.c i) = CA.disc.vert d0 := by
  rw [head, addApex_α_inr]
  exact CD.lk_vert_inr_false _ _
lemma lk_head_inr_false (i : Fin (CD.m' + 1)) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).head (Sum.inr (i, false)) ≠
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  rw [head, addApex_α_inr]
  exact CD.lk_vert_inr_true _ _
lemma lk_vert_cases (v : (CA.disc.addApex CD.m' CD.c).Vertex) :
    v = (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (0, true)) ∨
      ∃ d0, v = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  obtain ⟨x, rfl⟩ := (CA.disc.addApex CD.m' CD.c).vert_surjective v
  rcases x with d | ⟨i, _ | _⟩
  · exact Or.inr ⟨d, rfl⟩
  · exact Or.inr ⟨CD.c i, CA.disc.addApex_vert_inr_false CD.lk_hc i⟩
  · exact Or.inl (CA.disc.addApex_vert_inr_true i)
public def lkOut (A : Finset D) (d0 : D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  (CD.lkA A).filter fun x => (CA.disc.addApex CD.m' CD.c).vert x =
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0)
public def lkIn (A : Finset D) (d0 : D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  (CD.lkA A).filter fun x => (CA.disc.addApex CD.m' CD.c).head x =
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0)
lemma mem_lkOut {A : Finset D} {d0 : D} {x : D ⊕ (Fin (CD.m' + 1) × Bool)} :
    x ∈ CD.lkOut A d0 ↔ x ∈ CD.lkA A ∧ (CA.disc.addApex CD.m' CD.c).vert x =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  simp [lkOut]
lemma mem_lkIn {A : Finset D} {d0 : D} {x : D ⊕ (Fin (CD.m' + 1) × Bool)} :
    x ∈ CD.lkIn A d0 ↔ x ∈ CD.lkA A ∧ (CA.disc.addApex CD.m' CD.c).head x =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  simp [lkIn]
lemma lk_term_iff {j : Fin (CD.m' + 1)} {d0 : D} (hj : CA.disc.vert d0 = CA.disc.vert (CD.c (-j)))
    (i : Fin (CD.m' + 1)) : CA.disc.vert (CD.c i) = CA.disc.vert d0 ↔ -i = j := by
  constructor
  · intro h
    have := CD.hcv (h.trans hj)
    rw [this, neg_neg]
  · rintro rfl
    rw [hj, neg_neg]
theorem lk_vertex {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) (d0 : D) :
    (CD.lkOut A d0).card ≤ 1 ∧ (CD.lkIn A d0).card ≤ 1 ∧
      (CD.lkOut A d0).card = (CD.lkIn A d0).card ∧
      ∀ j : Fin (CD.m' + 1), CA.disc.vert d0 = CA.disc.vert (CD.c (-j)) →
        ((CD.Kk ≤ j.val ∧ j.val < CD.Kk + CD.e1) ∨ 2 * CD.Kk + CD.e1 ≤ j.val) →
        CD.lkOut A d0 = ∅ ∧ CD.lkIn A d0 = ∅ := by
  have hHi := fun {d : D} (hd : d ∈ A) => CylArc.lk_high_of_mem hτ hA hSN hpos hd
  have hLo := fun {e : D} (he : e ∈ A) => CylArc.lk_low_of_mem hτ hA hSN hpos he
  by_cases h0 : CA.Split d0
  · obtain ⟨j, hj⟩ := CD.split d0 h0
    have hMj : M.vert d0 = M.vert (CD.c (-j)) := CA.vert_eq_of_disc_vert_eq hj
    have hterm := CD.lk_term_iff hj
    have hsp : ∀ d, M.vert d = M.vert d0 → CA.Split d := fun d hd =>
      (CA.split_iff_of_vert_eq hd).2 h0
    rcases Nat.lt_or_ge j.val CD.Kk with hjH | hjH
    ·
      obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos h0
      have hd1 : CA.disc.vert d1 = CA.disc.vert d0 :=
        (CD.high_all j hjH d1 (hd1v.trans hMj) (hHi hd1A)).trans hj.symm
      have hout : CD.lkOut A d0 = {Sum.inl d1} := by
        ext x
        rw [mem_lkOut, Finset.mem_singleton]
        rcases x with d | ⟨i, _ | _⟩
        · rw [mem_lkA_inl, lk_vert_inl]
          constructor
          · rintro ⟨hdA, hdv⟩
            rw [hA.out_unique hdA hd1A ((CA.vert_eq_of_disc_vert_eq hdv).trans hd1v.symm)]
          · intro h
            cases h
            exact ⟨hd1A, hd1⟩
        · rw [mem_lkA_inr_false, lk_vert_inr_false, hterm]
          simp only [reduceCtorEq, iff_false, not_and]
          rintro hlo rfl
          unfold lkLo at hlo
          omega
        · simp [lk_vert_inr_true]
      have hin : CD.lkIn A d0 = {Sum.inr (-j, true)} := by
        ext x
        rw [mem_lkIn, Finset.mem_singleton]
        rcases x with e | ⟨i, _ | _⟩
        · rw [mem_lkA_inl, lk_head_inl]
          simp only [reduceCtorEq, iff_false, not_and]
          intro heA hev
          have hh := CD.high j hjH (M.α e) (hev.trans hj)
          exact CylArc.lk_not_high_low (hsp _ (CA.vert_eq_of_disc_vert_eq hev)) hh (hLo heA)
        · simp [lk_head_inr_false]
        · rw [mem_lkA_inr_true, lk_head_inr_true, hterm]
          constructor
          · rintro ⟨-, rfl⟩
            simp
          · intro h
            simp only [Sum.inr.injEq, Prod.mk.injEq, and_true] at h
            subst h
            refine ⟨?_, by rw [neg_neg]⟩
            unfold lkHi
            rw [neg_neg]
            exact hjH
      refine ⟨by rw [hout]; simp, by rw [hin]; simp, by rw [hout, hin]; simp, ?_⟩
      intro j' hj' hmix
      have : -j = -j' := by
        have := CD.hcv (hj.symm.trans hj')
        exact this
      have hjj : j = j' := neg_injective this
      subst hjj
      omega
    rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with hjL | hjL
    · rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with hjM | hjM
      ·
        have hmix : CD.lkOut A d0 = ∅ ∧ CD.lkIn A d0 = ∅ := by
          constructor
          · ext x
            rw [mem_lkOut]
            simp only [Finset.notMem_empty, iff_false, not_and]
            rcases x with d | ⟨i, _ | _⟩
            · rw [mem_lkA_inl, lk_vert_inl]
              intro hdA hdv
              exact (CD.mixed j (Or.inl ⟨hjH, hjM⟩) d (hdv.trans hj)).1 (hHi hdA)
            · rw [mem_lkA_inr_false, lk_vert_inr_false, hterm]
              rintro hlo rfl
              unfold lkLo at hlo
              omega
            · intro _; exact CD.lk_vert_inr_true _ _
          · ext x
            rw [mem_lkIn]
            simp only [Finset.notMem_empty, iff_false, not_and]
            rcases x with e | ⟨i, _ | _⟩
            · rw [mem_lkA_inl, lk_head_inl]
              intro heA hev
              exact (CD.mixed j (Or.inl ⟨hjH, hjM⟩) (M.α e) (hev.trans hj)).2 (hLo heA)
            · intro _; exact CD.lk_head_inr_false _ _
            · rw [mem_lkA_inr_true, lk_head_inr_true, hterm]
              rintro hhi rfl
              unfold lkHi at hhi
              omega
        refine ⟨by rw [hmix.1]; simp, by rw [hmix.2]; simp, by rw [hmix.1, hmix.2], ?_⟩
        intro _ _ _; exact hmix
      ·
        obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos h0
        obtain ⟨e1, he1A, he1v⟩ := (hA.exists_head_iff (M.vert d0)).2 ⟨d1, hd1A, hd1v⟩
        have he1 : CA.disc.vert (M.α e1) = CA.disc.vert d0 :=
          (CD.low_all j hjM hjL (M.α e1) (he1v.trans hMj) (hLo he1A)).trans hj.symm
        have hout : CD.lkOut A d0 = {Sum.inr (-j, false)} := by
          ext x
          rw [mem_lkOut, Finset.mem_singleton]
          rcases x with d | ⟨i, _ | _⟩
          · rw [mem_lkA_inl, lk_vert_inl]
            simp only [reduceCtorEq, iff_false, not_and]
            intro hdA hdv
            have hl := CD.low j hjM hjL d (hdv.trans hj)
            exact CylArc.lk_not_high_low (hsp _ (CA.vert_eq_of_disc_vert_eq hdv)) (hHi hdA) hl
          · rw [mem_lkA_inr_false, lk_vert_inr_false, hterm]
            constructor
            · rintro ⟨-, rfl⟩
              simp
            · intro h
              simp only [Sum.inr.injEq, Prod.mk.injEq, and_true] at h
              subst h
              refine ⟨?_, by rw [neg_neg]⟩
              unfold lkLo
              rw [neg_neg]
              exact ⟨hjM, hjL⟩
          · simp [lk_vert_inr_true]
        have hin : CD.lkIn A d0 = {Sum.inl e1} := by
          ext x
          rw [mem_lkIn, Finset.mem_singleton]
          rcases x with e | ⟨i, _ | _⟩
          · rw [mem_lkA_inl, lk_head_inl]
            constructor
            · rintro ⟨heA, hev⟩
              rw [hA.in_unique heA he1A ((CA.vert_eq_of_disc_vert_eq hev).trans he1v.symm)]
            · intro h
              cases h
              exact ⟨he1A, he1⟩
          · simp [lk_head_inr_false]
          · rw [mem_lkA_inr_true, lk_head_inr_true, hterm]
            simp only [reduceCtorEq, iff_false, not_and]
            rintro hhi rfl
            unfold lkHi at hhi
            omega
        refine ⟨by rw [hout]; simp, by rw [hin]; simp, by rw [hout, hin]; simp, ?_⟩
        intro j' hj' hmix
        have hjj : j = j' := neg_injective (CD.hcv (hj.symm.trans hj'))
        subst hjj
        omega
    ·
      have hmix : CD.lkOut A d0 = ∅ ∧ CD.lkIn A d0 = ∅ := by
        constructor
        · ext x
          rw [mem_lkOut]
          simp only [Finset.notMem_empty, iff_false, not_and]
          rcases x with d | ⟨i, _ | _⟩
          · rw [mem_lkA_inl, lk_vert_inl]
            intro hdA hdv
            exact (CD.mixed j (Or.inr hjL) d (hdv.trans hj)).1 (hHi hdA)
          · rw [mem_lkA_inr_false, lk_vert_inr_false, hterm]
            rintro hlo rfl
            unfold lkLo at hlo
            omega
          · intro _; exact CD.lk_vert_inr_true _ _
        · ext x
          rw [mem_lkIn]
          simp only [Finset.notMem_empty, iff_false, not_and]
          rcases x with e | ⟨i, _ | _⟩
          · rw [mem_lkA_inl, lk_head_inl]
            intro heA hev
            exact (CD.mixed j (Or.inr hjL) (M.α e) (hev.trans hj)).2 (hLo heA)
          · intro _; exact CD.lk_head_inr_false _ _
          · rw [mem_lkA_inr_true, lk_head_inr_true, hterm]
            rintro hhi rfl
            unfold lkHi at hhi
            omega
      refine ⟨by rw [hmix.1]; simp, by rw [hmix.2]; simp, by rw [hmix.1, hmix.2], ?_⟩
      intro _ _ _; exact hmix
  ·
    have hout : CD.lkOut A d0 = (A.filter fun d => M.vert d = M.vert d0).map
        ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x
      rw [mem_lkOut, Finset.mem_map]
      rcases x with d | ⟨i, _ | _⟩
      · rw [mem_lkA_inl, lk_vert_inl, CylArc.lk_disc_vert_iff_of_not_split h0]
        simp
      · rw [mem_lkA_inr_false, lk_vert_inr_false]
        simp only [Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false,
          not_and]
        intro _ h
        exact h0 (CylArc.lk_split_of_disc_vert h (CD.term_split i))
      · simp [lk_vert_inr_true]
    have hin : CD.lkIn A d0 = (A.filter fun d => M.head d = M.vert d0).map
        ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x
      rw [mem_lkIn, Finset.mem_map]
      rcases x with e | ⟨i, _ | _⟩
      · rw [mem_lkA_inl, lk_head_inl, CylArc.lk_disc_vert_iff_of_not_split h0]
        simp
      · simp [lk_head_inr_false]
      · rw [mem_lkA_inr_true, lk_head_inr_true]
        simp only [Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false,
          not_and]
        intro _ h
        exact h0 (CylArc.lk_split_of_disc_vert h (CD.term_split i))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hout, Finset.card_map]; exact hA.out_le _
    · rw [hin, Finset.card_map]; exact hA.in_le _
    · rw [hout, hin, Finset.card_map, Finset.card_map]; exact (hA.in_eq_out _).symm
    · intro j hj _
      exact absurd (CylArc.lk_split_of_disc_vert hj.symm (CD.term_split (-j))) h0
theorem lk_balanced {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) :
    (CA.disc.addApex CD.m' CD.c).Balanced (CD.lkA A) := by
  refine balanced_of_ne _ _ ((CA.disc.addApex CD.m' CD.c).vert (Sum.inr (0, true))) fun v hv => ?_
  rcases CD.lk_vert_cases v with h | ⟨d0, rfl⟩
  · exact absurd h hv
  · exact (CD.lk_vertex hτ hA hSN hpos d0).2.2.1
end CylDisc
end GNW.CMap
end

-- === MOD 72: GNW.TorusCylLinkCorner ===
section
open Equiv Function
namespace GNW.CMap
variable {E : Type*} [Fintype E] [DecidableEq E] (N : CMap E)
private lemma vert_σ_pow_lnk (n : ℕ) (x : E) : N.vert ((N.σ ^ n) x) = N.vert x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, N.vert_σ, ih]
private lemma corner_step_lnk (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) (y : E) :
    b (N.cornerFace (N.σ y)) = b (N.cornerFace y) + -f (N.σ y) := by
  rw [hb, N.cornerFace_eq (N.σ y), cornerFace]; ring
private lemma pow_succ_ne_lnk {π : Perm E} {c c' : E} {k : ℕ} (hk : (π ^ k) c = c')
    (hmin : ∀ m < k, (π ^ m) c ≠ c') {i j : ℕ} (hij : i < j) (hj : j < k)
    (heq : (π ^ (i + 1)) c = (π ^ (j + 1)) c) : False := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have h1 : (π ^ (p + 1)) c = c := by
    have : (π ^ (i + 1)) ((π ^ (p + 1)) c) = (π ^ (i + 1)) c := by
      rw [← Perm.mul_apply, ← pow_add, heq]
      have e : i + 1 + (p + 1) = i + p + 1 + 1 := by omega
      rw [e]
    exact (π ^ (i + 1)).injective this
  have h2 : (π ^ (k - (p + 1))) c = c' := by
    have : (π ^ k) c = (π ^ (k - (p + 1))) ((π ^ (p + 1)) c) := by
      rw [← Perm.mul_apply, ← pow_add]
      have e : k = k - (p + 1) + (p + 1) := by omega
      rw [← e]
    rw [h1] at this
    rw [← this]
    exact hk
  exact hmin _ (by omega) h2
theorem exists_corner_sub (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) {c c' : E} (h : N.vert c = N.vert c') :
    ∃ T : Finset E, (∀ x ∈ T, N.vert x = N.vert c) ∧
      b (N.cornerFace c) - b (N.cornerFace c') = ∑ x ∈ T, f x := by
  classical
  have hsc : N.σ.SameCycle c c' := (N.vert_eq_iff c c').1 h
  have hex : ∃ k : ℕ, (N.σ ^ k) c = c' := hsc.exists_nat_pow_eq
  have hk : (N.σ ^ Nat.find hex) c = c' := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, (N.σ ^ m) c ≠ c' := fun m hm => Nat.find_min hex hm
  have hpot := potential_pow' (π := N.σ) (h := fun x => -f x)
    (G := fun y => b (N.cornerFace y)) (corner_step_lnk N b f hb) (Nat.find hex) c
  rw [hk] at hpot
  refine ⟨(Finset.range (Nat.find hex)).image (fun j => (N.σ ^ (j + 1)) c), ?_, ?_⟩
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact vert_σ_pow_lnk N _ _
  · rw [Finset.sum_image]
    · rw [hpot, Finset.sum_neg_distrib]; ring
    · intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact pow_succ_ne_lnk hk hmin hlt hj hij
      · exact pow_succ_ne_lnk hk hmin hlt hi hij.symm
theorem abs_corner_sub_le (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) {v : N.Vertex}
    (hf : ∀ x, N.vert x = v → f x = -1 ∨ f x = 0 ∨ f x = 1)
    (hp : ∀ x y, N.vert x = v → N.vert y = v → f x = 1 → f y = 1 → x = y)
    (hq : ∀ x y, N.vert x = v → N.vert y = v → f x = -1 → f y = -1 → x = y)
    {c c' : E} (hc : N.vert c = v) (hc' : N.vert c' = v) :
    |b (N.cornerFace c) - b (N.cornerFace c')| ≤ 1 := by
  classical
  obtain ⟨T, hT, hsum⟩ := exists_corner_sub N b f hb (hc.trans hc'.symm)
  rw [hsum]
  have hTv : ∀ x ∈ T, N.vert x = v := fun x hx => (hT x hx).trans hc
  have hpt : ∀ x ∈ T,
      f x = (if f x = 1 then (1 : ℤ) else 0) - (if f x = -1 then (1 : ℤ) else 0) := by
    intro x hx
    rcases hf x (hTv x hx) with h | h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have h1 : (T.filter (fun x => f x = 1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    exact hp x y (hTv x hx.1) (hTv y hy.1) hx.2 hy.2
  have h2 : (T.filter (fun x => f x = -1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    exact hq x y (hTv x hx.1) (hTv y hy.1) hx.2 hy.2
  rw [abs_le]
  constructor <;> omega
theorem corner_eq_of_zero (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) {v : N.Vertex}
    (hz : ∀ x, N.vert x = v → f x = 0) {c c' : E} (hc : N.vert c = v) (hc' : N.vert c' = v) :
    b (N.cornerFace c) = b (N.cornerFace c') := by
  obtain ⟨T, hT, hsum⟩ := exists_corner_sub N b f hb (hc.trans hc'.symm)
  have h0 : ∑ x ∈ T, f x = 0 := Finset.sum_eq_zero fun x hx => hz x ((hT x hx).trans hc)
  exact sub_eq_zero.1 (hsum.trans h0)
end GNW.CMap
end

-- === MOD 73: GNW.TorusCylLinkArith ===
section
namespace GNW
public def svNat (K e1 i : ℕ) : ℕ :=
  if i < K then i + 1 else if i < K + e1 then K else if i < 2 * K + e1 then 2 * K + e1 - 1 - i else 0
public def hStep (K e1 i : ℕ) : ℤ :=
  (if i < K then 1 else 0) - (if K + e1 ≤ i ∧ i < 2 * K + e1 then 1 else 0)
public def StrQ (K e1 : ℕ) (u : ℤ) (i : ℕ) : Prop :=
  (i < K ∧ u = i) ∨ (K + e1 ≤ i ∧ i < 2 * K + e1 ∧ u = ((2 * K + e1 - 1 - i : ℕ) : ℤ))
public instance instDecidableStrQ (K e1 : ℕ) (u : ℤ) (i : ℕ) : Decidable (StrQ K e1 u i) := by
  unfold StrQ; infer_instance
lemma svNat_zero (K e1 : ℕ) : (svNat K e1 0 : ℤ) = hStep K e1 0 := by
  unfold svNat hStep
  split_ifs <;> omega
lemma svNat_succ (K e1 i : ℕ) : (svNat K e1 (i + 1) : ℤ) = svNat K e1 i + hStep K e1 (i + 1) := by
  unfold svNat hStep
  split_ifs <;> omega
lemma isStep_sv_iff {K e1 e2 : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) {i : ℕ} (hi : i < 2 * K + e1 + e2)
    (β t : ℤ) :
    Disc.IsStep t (β - svNat K e1 ((i + (2 * K + e1 + e2) - 1) % (2 * K + e1 + e2)))
      (β - svNat K e1 i) ↔ StrQ K e1 (β - t) i := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have hp : (0 + (2 * K + e1 + e2) - 1) % (2 * K + e1 + e2) = 2 * K + e1 + e2 - 1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hp]
    unfold Disc.IsStep StrQ svNat
    split_ifs <;> omega
  · have hp : (i + (2 * K + e1 + e2) - 1) % (2 * K + e1 + e2) = i - 1 := by
      rw [show i + (2 * K + e1 + e2) - 1 = (i - 1) + (2 * K + e1 + e2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hp]
    unfold Disc.IsStep StrQ svNat
    split_ifs <;> omega
lemma card_strQ {K e1 e2 n : ℕ} (hn : n = 2 * K + e1 + e2) (u : ℤ) :
    (Finset.univ.filter fun i : Fin n => StrQ K e1 u i).card = 0 ∨
      (Finset.univ.filter fun i : Fin n => StrQ K e1 u i).card = 2 := by
  by_cases hu : 0 ≤ u ∧ u < K
  · right
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hu.1
    have hk : k < K := by omega
    rw [Finset.card_eq_two]
    refine ⟨⟨k, by omega⟩, ⟨2 * K + e1 - 1 - k, by omega⟩, ?_, ?_⟩
    · intro h
      rw [Fin.mk.injEq] at h
      omega
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      unfold StrQ
      omega
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    unfold StrQ
    omega
lemma strQ_pair {K e1 i : ℕ} (h : stripNat K e1 i ≠ i) :
    ∃ u : ℤ, StrQ K e1 u i ∧ StrQ K e1 u (stripNat K e1 i) := by
  by_cases h1 : i < K
  · have hs : stripNat K e1 i = 2 * K + e1 - 1 - i := by
      unfold stripNat; simp [h1]
    refine ⟨i, ?_, ?_⟩
    · unfold StrQ; omega
    · rw [hs]; unfold StrQ; omega
  · have h2 : K + e1 ≤ i ∧ i < 2 * K + e1 := by
      unfold stripNat at h; split_ifs at h <;> omega
    have hs : stripNat K e1 i = 2 * K + e1 - 1 - i := by
      unfold stripNat; split_ifs <;> omega
    refine ⟨((2 * K + e1 - 1 - i : ℕ) : ℤ), ?_, ?_⟩
    · unfold StrQ; omega
    · rw [hs]; unfold StrQ; omega
lemma hStep_of_fix {K e1 i : ℕ} (h : stripNat K e1 i = i) : hStep K e1 i = 0 := by
  unfold stripNat at h
  unfold hStep
  split_ifs at h ⊢ <;> omega
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma pairing_val_strip (j : Fin (CD.m' + 1)) :
    (CD.pairing.π j).val = stripNat CD.Kk CD.e1 j.val := rfl
theorem pairing_noncrossing' : CD.pairing.NonCrossing := by
  intro i j h1 h2 h3
  rw [Fin.lt_def, pairing_val_strip] at h2
  rw [Fin.lt_def, pairing_val_strip, pairing_val_strip] at h3
  rw [Fin.lt_def] at h1
  unfold stripNat at h2 h3
  split_ifs at h2 h3 <;> omega
theorem pairing_leaves' : CD.pairing.leaves.card ≤ 3 := by
  have hsub : CD.pairing.leaves.map Fin.valEmbedding ⊆ {CD.Kk - 1, CD.Kk, CD.m'} := by
    intro x hx
    simp only [Finset.mem_map, Pairing.leaves, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hil := i.isLt
    have hn := CD.hn
    have he1 := CD.he1
    have he2 := CD.he2
    by_cases hlast : i.val = CD.m'
    · exact Or.inr (Or.inr hlast)
    · have hmod : (i.val + 1) % (CD.m' + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [Fin.ext_iff, pairing_val_strip, hmod] at hi
      unfold stripNat at hi
      split_ifs at hi <;> omega
  calc CD.pairing.leaves.card = (CD.pairing.leaves.map Fin.valEmbedding).card :=
        (Finset.card_map _).symm
    _ ≤ ({CD.Kk - 1, CD.Kk, CD.m'} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 3 := Finset.card_le_three
theorem pairing_fix_iff' (j : Fin (CD.m' + 1)) :
    CD.pairing.π j = j ↔ (CD.Kk ≤ j.val ∧ j.val < CD.Kk + CD.e1) ∨ 2 * CD.Kk + CD.e1 ≤ j.val := by
  rw [Fin.ext_iff, pairing_val_strip]
  unfold stripNat
  split_ifs <;> omega
theorem pairing_high_low' (j : Fin (CD.m' + 1)) (hj : j.val < CD.Kk) :
    CD.Kk + CD.e1 ≤ (CD.pairing.π j).val ∧ (CD.pairing.π j).val < 2 * CD.Kk + CD.e1 := by
  rw [pairing_val_strip]
  unfold stripNat
  simp only [hj, ite_true]
  omega
theorem pairing_low_high' (j : Fin (CD.m' + 1)) (hj1 : CD.Kk + CD.e1 ≤ j.val)
    (hj2 : j.val < 2 * CD.Kk + CD.e1) : (CD.pairing.π j).val < CD.Kk := by
  rw [pairing_val_strip]
  unfold stripNat
  split_ifs <;> omega
end CylDisc
end CMap
end GNW
end

-- === MOD 74: GNW.TorusCylLink ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
theorem pairing_noncrossing : CD.pairing.NonCrossing := CD.pairing_noncrossing'
theorem pairing_leaves : CD.pairing.leaves.card ≤ 3 := CD.pairing_leaves'
theorem pairing_fix_iff (j : Fin (CD.m' + 1)) :
    CD.pairing.π j = j ↔ (CD.Kk ≤ j.val ∧ j.val < CD.Kk + CD.e1) ∨ 2 * CD.Kk + CD.e1 ≤ j.val :=
  CD.pairing_fix_iff' j
theorem pairing_high_low (j : Fin (CD.m' + 1)) (hj : j.val < CD.Kk) :
    CD.Kk + CD.e1 ≤ (CD.pairing.π j).val ∧ (CD.pairing.π j).val < 2 * CD.Kk + CD.e1 :=
  CD.pairing_high_low' j hj
theorem pairing_low_high (j : Fin (CD.m' + 1)) (hj1 : CD.Kk + CD.e1 ≤ j.val)
    (hj2 : j.val < 2 * CD.Kk + CD.e1) : (CD.pairing.π j).val < CD.Kk :=
  CD.pairing_low_high' j hj1 hj2
theorem exists_linkage {τ : M.TorusCoords} (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) :
    ∃ F, (CD.K hMs hZ).IsLinkage CD.pairing F := by
  have hbal : (CA.disc.addApex CD.m' CD.c).BalancedN (ind (CD.lkA A)) :=
    ((CA.disc.addApex CD.m' CD.c).balanced_iff_balancedN _).1 (CD.lk_balanced hτ hA hSN hpos)
  obtain ⟨b, hb⟩ := (CD.K hMs hZ).sphere.exists_facePotential _ hbal
  have hKn : (CD.K hMs hZ).n = CD.m' + 1 := rfl
  have hKn2 : (CD.K hMs hZ).n = 2 * CD.Kk + CD.e1 + CD.e2 := hKn.trans CD.hn
  have htD : ∀ i : Fin (CD.K hMs hZ).n,
      (CD.K hMs hZ).tDart i = Sum.inr (-(Fin.cast hKn i), true) := fun i =>
    CA.disc.apexDisc_tDart (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg
      (Fin.cast hKn i)
  have hgap : ∀ i : Fin (CD.K hMs hZ).n,
      b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) - b ((CD.K hMs hZ).gap i) =
        hStep CD.Kk CD.e1 i.val := by
    intro i
    rw [← (CD.K hMs hZ).face_tDart, ← (CD.K hMs hZ).face_α_tDart, ← hb, htD]
    simp only [CMap.flowN, CMap.ind, addApex_α_inr, Bool.not_true, mem_lkA_inr_true,
      mem_lkA_inr_false, lkHi, lkLo, neg_neg, Fin.coe_cast, hStep]
  obtain ⟨β, hβ⟩ : ∃ β, β = b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev ⟨0, (CD.K hMs hZ).n_pos⟩)) :=
    ⟨_, rfl⟩
  have hval : ∀ k (hk : k < (CD.K hMs hZ).n),
      b ((CD.K hMs hZ).gap ⟨k, hk⟩) = β - (svNat CD.Kk CD.e1 k : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 := hgap ⟨0, hk⟩
      rw [svNat_zero, hβ]
      simp only at h1
      linarith
    | succ k ih =>
      intro hk
      have h1 := hgap ⟨k + 1, hk⟩
      have hprev : (CD.K hMs hZ).prev ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
        apply Fin.ext
        show (k + 1 + (CD.K hMs hZ).n - 1) % (CD.K hMs hZ).n = k
        rw [show k + 1 + (CD.K hMs hZ).n - 1 = k + (CD.K hMs hZ).n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hprev, ih (by omega)] at h1
      rw [svNat_succ]
      simp only at h1
      push_cast
      linarith
  have hval' : ∀ i : Fin (CD.K hMs hZ).n,
      b ((CD.K hMs hZ).gap i) = β - (svNat CD.Kk CD.e1 i.val : ℤ) :=
    fun i => hval i.val i.isLt
  have hvalP : ∀ i : Fin (CD.K hMs hZ).n, b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) =
      β - (svNat CD.Kk CD.e1 ((i.val + (2 * CD.Kk + CD.e1 + CD.e2) - 1) %
        (2 * CD.Kk + CD.e1 + CD.e2)) : ℤ) := by
    intro i
    rw [hval' ((CD.K hMs hZ).prev i)]
    have : ((CD.K hMs hZ).prev i).val = (i.val + (CD.K hMs hZ).n - 1) % (CD.K hMs hZ).n := rfl
    rw [this]
    generalize (i : ℕ) = iv
    rw [hKn2]
  have hstr : ∀ (t : ℤ) (i : Fin (CD.K hMs hZ).n),
      (CD.K hMs hZ).Straddles b t i ↔ StrQ CD.Kk CD.e1 (β - t) i.val := by
    intro t i
    unfold Disc.Straddles
    rw [hvalP i, hval' i]
    have := i.isLt
    exact isStep_sv_iff CD.he1 CD.he2 (by omega) β t
  have hstr' : ∀ (u : ℤ) (i : Fin (CD.K hMs hZ).n), StrQ CD.Kk CD.e1 u i.val →
      (CD.K hMs hZ).Straddles b (β - u) i := by
    intro u i h
    rw [hstr, sub_sub_cancel]
    exact h
  have hcount : ∀ t, (Finset.univ.filter ((CD.K hMs hZ).Straddles b t)).card = 0 ∨
      (Finset.univ.filter ((CD.K hMs hZ).Straddles b t)).card = 2 := by
    intro t
    have e : Finset.univ.filter ((CD.K hMs hZ).Straddles b t) =
        Finset.univ.filter fun i : Fin (CD.K hMs hZ).n => StrQ CD.Kk CD.e1 (β - t) i.val :=
      Finset.filter_congr fun i _ => hstr t i
    rw [e]
    exact card_strQ hKn2 (β - t)
  have hLip : (CD.K hMs hZ).IsLip b := by
    intro c c' hcc hcω
    rcases CD.lk_vert_cases ((CA.disc.addApex CD.m' CD.c).vert c) with h | ⟨d0, hd0⟩
    · exact absurd h hcω
    · obtain ⟨hO, hI, -, -⟩ := CD.lk_vertex hτ hA hSN hpos d0
      refine abs_corner_sub_le (CA.disc.addApex CD.m' CD.c) b _ hb
        (fun x _ => (CA.disc.addApex CD.m' CD.c).flowN_ind_cases _ x) ?_ ?_ hd0 (hcc.symm.trans hd0)
      · intro x y hx hy hfx hfy
        exact Finset.card_le_one.1 hO x
          (CD.mem_lkOut.2 ⟨(CA.disc.addApex CD.m' CD.c).mem_of_flowN_ind_eq_one hfx, hx⟩) y
          (CD.mem_lkOut.2 ⟨(CA.disc.addApex CD.m' CD.c).mem_of_flowN_ind_eq_one hfy, hy⟩)
      · intro x y hx hy hfx hfy
        apply (CA.disc.addApex CD.m' CD.c).α.injective
        exact Finset.card_le_one.1 hI _
          (CD.mem_lkIn.2 ⟨(CA.disc.addApex CD.m' CD.c).α_mem_of_flowN_ind_eq_neg_one hfx,
            by rw [CMap.head_α]; exact hx⟩) _
          (CD.mem_lkIn.2 ⟨(CA.disc.addApex CD.m' CD.c).α_mem_of_flowN_ind_eq_neg_one hfy,
            by rw [CMap.head_α]; exact hy⟩)
  have hflat : ∀ i, b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) = b ((CD.K hMs hZ).gap i) →
      ∀ c, (CA.disc.addApex CD.m' CD.c).vert c = (CD.K hMs hZ).t i →
        b ((CA.disc.addApex CD.m' CD.c).cornerFace c) = b ((CD.K hMs hZ).gap i) := by
    intro i hi c hc
    have h0 : hStep CD.Kk CD.e1 i.val = 0 := by
      rw [← hgap i, hi, sub_self]
    have hmix : (CD.Kk ≤ (Fin.cast hKn i).val ∧ (Fin.cast hKn i).val < CD.Kk + CD.e1) ∨
        2 * CD.Kk + CD.e1 ≤ (Fin.cast hKn i).val := by
      rw [Fin.coe_cast]
      unfold hStep at h0
      split_ifs at h0 <;> omega
    have ht : (CD.K hMs hZ).t i =
        (CA.disc.addApex CD.m' CD.c).vert (Sum.inl (CD.c (-(Fin.cast hKn i)))) := by
      show (CA.disc.addApex CD.m' CD.c).head ((CD.K hMs hZ).tDart i) = _
      rw [htD, head, addApex_α_inr, Bool.not_true]
      exact CA.disc.addApex_vert_inr_false CD.lk_hc (-(Fin.cast hKn i))
    obtain ⟨-, -, -, hm⟩ := CD.lk_vertex hτ hA hSN hpos (CD.c (-(Fin.cast hKn i)))
    obtain ⟨ho, hin⟩ := hm (Fin.cast hKn i) rfl hmix
    have hz : ∀ x, (CA.disc.addApex CD.m' CD.c).vert x =
        (CA.disc.addApex CD.m' CD.c).vert (Sum.inl (CD.c (-(Fin.cast hKn i)))) →
        (CA.disc.addApex CD.m' CD.c).flowN (ind (CD.lkA A)) x = 0 := by
      intro x hx
      rcases (CA.disc.addApex CD.m' CD.c).flowN_ind_cases (CD.lkA A) x with h | h | h
      · exfalso
        have hm : (CA.disc.addApex CD.m' CD.c).α x ∈ CD.lkIn A (CD.c (-(Fin.cast hKn i))) :=
          CD.mem_lkIn.2 ⟨(CA.disc.addApex CD.m' CD.c).α_mem_of_flowN_ind_eq_neg_one h,
            by rw [CMap.head_α]; exact hx⟩
        rw [hin] at hm
        exact Finset.notMem_empty _ hm
      · exact h
      · exfalso
        have hm : x ∈ CD.lkOut A (CD.c (-(Fin.cast hKn i))) :=
          CD.mem_lkOut.2 ⟨(CA.disc.addApex CD.m' CD.c).mem_of_flowN_ind_eq_one h, hx⟩
        rw [ho] at hm
        exact Finset.notMem_empty _ hm
    obtain ⟨y, hy⟩ : ∃ y, y = (CA.disc.addApex CD.m' CD.c).α ((CD.K hMs hZ).tDart i) := ⟨_, rfl⟩
    have hc' : (CA.disc.addApex CD.m' CD.c).vert ((CA.disc.addApex CD.m' CD.c).σ.symm y) =
        (CA.disc.addApex CD.m' CD.c).vert (Sum.inl (CD.c (-(Fin.cast hKn i)))) := by
      have h1 := (CA.disc.addApex CD.m' CD.c).vert_σ ((CA.disc.addApex CD.m' CD.c).σ.symm y)
      rw [Equiv.apply_symm_apply] at h1
      rw [← h1, hy, (CD.K hMs hZ).vert_α_tDart, ht]
    have hcf : (CA.disc.addApex CD.m' CD.c).cornerFace ((CA.disc.addApex CD.m' CD.c).σ.symm y) =
        (CD.K hMs hZ).gap i := by
      rw [cornerFace, Equiv.apply_symm_apply, hy, (CD.K hMs hZ).face_α_tDart]
    rw [← hcf]
    exact corner_eq_of_zero (CA.disc.addApex CD.m' CD.c) b _ hb hz (hc.trans ht) hc'
  have hP : ∀ i : Fin (CD.K hMs hZ).n, CD.pairing.π i ≠ i →
      ∃ t, (CD.K hMs hZ).Straddles b t i ∧ (CD.K hMs hZ).Straddles b t (CD.pairing.π i) := by
    intro i hi
    have hi' : stripNat CD.Kk CD.e1 i.val ≠ i.val := fun h => hi (Fin.ext h)
    obtain ⟨u, hu1, hu2⟩ := strQ_pair hi'
    exact ⟨β - u, hstr' u i hu1, hstr' u (CD.pairing.π i) hu2⟩
  have hPfix : ∀ i : Fin (CD.K hMs hZ).n, CD.pairing.π i = i →
      b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) = b ((CD.K hMs hZ).gap i) := by
    intro i hi
    have h1 := hgap i
    rw [hStep_of_fix (show stripNat CD.Kk CD.e1 i.val = i.val from congrArg Fin.val hi)] at h1
    linarith
  exact (CD.K hMs hZ).exists_isLinkage hLip hcount hflat CD.pairing hP hPfix
end CylDisc
end GNW.CMap
end

-- === MOD 75: GNW.DiscOrient ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (N : CMap D)
private lemma or_reach_head {G : Finset D} {a b : N.Vertex} (h : N.FReach G a b) (hab : a ≠ b) :
    ∃ e ∈ G, N.head e = b := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, _, e, he, _, hb⟩
  · exact absurd h.symm hab
  · exact ⟨e, he, hb⟩
private lemma or_reach_vert {G : Finset D} {a b : N.Vertex} (h : N.FReach G a b) (hab : a ≠ b) :
    ∃ e ∈ G, N.vert e = a := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, ⟨e, he, ha, _⟩, _⟩
  · exact absurd h hab
  · exact ⟨e, he, ha⟩
private lemma or_degIn_erase (F : Finset D) (e : D) (v : N.Vertex) :
    N.degIn (F.erase e) v + (if e ∈ F ∧ N.vert e = v then 1 else 0) = N.degIn F v := by
  unfold degIn
  rw [Finset.filter_erase]
  split_ifs with h
  · exact Finset.card_erase_add_one (Finset.mem_filter.2 h)
  · rw [Finset.erase_eq_of_notMem (by simpa [Finset.mem_filter] using h), add_zero]
private lemma or_card_filter_insert {O : Finset D} {e : D} (he : e ∉ O) (p : D → Prop)
    [DecidablePred p] :
    ((insert e O).filter p).card = (O.filter p).card + (if p e then 1 else 0) := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun h' => he (Finset.mem_filter.1 h').1)]
  · rw [add_zero]
private lemma or_reach_erase {F : Finset D} (hα : ∀ e ∈ F, N.α e ∈ F) {d : D} {x y : N.Vertex}
    (hdv : N.vert d = x) (hdy : N.head d = y) (hxy : x ≠ y)
    (huniq : ∀ e ∈ F, N.vert e = x → e = d) {a b : N.Vertex} (ha : a ≠ x)
    (h : N.FReach F a b) :
    N.FReach ((F.erase d).erase (N.α d)) a (if b = x then y else b) := by
  induction h with
  | refl => rw [if_neg ha]; try exact Relation.ReflTransGen.refl
  | @tail b' c' _ hbc ih =>
    obtain ⟨e, he, heb, hec⟩ := hbc
    by_cases hcx : c' = x
    · have h1 : N.α e = d := huniq _ (hα e he) (hec.trans hcx)
      have he' : e = N.α d := by rw [← h1, N.α_α']
      have hb : b' = y := by rw [← heb, he']; exact hdy
      rw [if_pos hcx]
      rw [hb, if_neg (Ne.symm hxy)] at ih
      exact ih
    · rw [if_neg hcx]
      by_cases hbx : b' = x
      · have hed : e = d := huniq e he (heb.trans hbx)
        rw [if_pos hbx] at ih
        have hc : c' = y := by rw [← hec, hed]; exact hdy
        rw [hc]; exact ih
      · rw [if_neg hbx] at ih
        refine Relation.ReflTransGen.tail ih ⟨e, ?_, heb, hec⟩
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, he⟩⟩
        · intro hed
          apply hcx
          rw [← hec, hed]
          show N.vert (N.α (N.α d)) = x
          rw [N.α_α']; exact hdv
        · intro hed
          exact hbx (by rw [← heb, hed]; exact hdv)
private theorem or_main (n : ℕ) : ∀ (F : Finset D), F.card = n → (∀ d ∈ F, N.α d ∈ F) →
    (∀ v, N.degIn F v ≤ 2) → ∀ (st : N.Vertex → Prop) [DecidablePred st],
    (∀ v, N.degIn F v = 1 →
      ∃ w, w ≠ v ∧ N.degIn F w = 1 ∧ N.FReach F v w ∧ (st v ↔ ¬ st w)) →
    (∀ d ∈ F, ∃ w, N.degIn F w = 1 ∧ N.FReach F (N.vert d) w) →
    ∃ O ⊆ F, (∀ d ∈ F, d ∈ O ↔ N.α d ∉ O) ∧ ∀ v,
      (O.filter fun d => N.vert d = v).card =
          (if N.degIn F v = 2 ∨ (N.degIn F v = 1 ∧ st v) then 1 else 0) ∧
        (O.filter fun d => N.head d = v).card =
          (if N.degIn F v = 2 ∨ (N.degIn F v = 1 ∧ ¬ st v) then 1 else 0) := by
  induction n using Nat.strong_induction_on with | _ n ih
  intro F hcard hα hle st _ hst hacyc
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨d0, hd0⟩
  · refine ⟨∅, Finset.empty_subset _, by simp, fun v => ?_⟩
    simp [degIn]
  obtain ⟨x, hx1, -⟩ := hacyc d0 hd0
  obtain ⟨d, hdx⟩ := Finset.card_eq_one.1
    (show (F.filter fun d => N.vert d = x).card = 1 from hx1)
  have hdmem : d ∈ F.filter (fun d => N.vert d = x) := by
    rw [hdx]; exact Finset.mem_singleton_self d
  have hdF : d ∈ F := (Finset.mem_filter.1 hdmem).1
  have hdv : N.vert d = x := (Finset.mem_filter.1 hdmem).2
  have huniq : ∀ e ∈ F, N.vert e = x → e = d := fun e he hev => by
    have : e ∈ F.filter (fun d => N.vert d = x) := Finset.mem_filter.2 ⟨he, hev⟩
    rw [hdx] at this
    exact Finset.mem_singleton.1 this
  obtain ⟨y, hdy⟩ : ∃ y, N.head d = y := ⟨_, rfl⟩
  have hαd : N.α d ∈ F := hα d hdF
  have hαdv : N.vert (N.α d) = y := hdy
  have hαdh : N.head (N.α d) = x := by
    show N.vert (N.α (N.α d)) = x
    rw [N.α_α']; exact hdv
  have hxy : x ≠ y := by
    intro h
    exact N.α_ne d (huniq (N.α d) hαd (hαdv.trans h.symm))
  obtain ⟨F', hF'⟩ : ∃ F', F' = (F.erase d).erase (N.α d) := ⟨_, rfl⟩
  have hmem' : ∀ e, e ∈ F' ↔ e ≠ N.α d ∧ e ≠ d ∧ e ∈ F := by
    intro e; rw [hF', Finset.mem_erase, Finset.mem_erase]
  have hF'sub : F' ⊆ F := fun e he => ((hmem' e).1 he).2.2
  have hcard' : F'.card < n := by
    have h1 := Finset.card_erase_add_one hdF
    have h2 := Finset.card_erase_add_one
      (Finset.mem_erase.2 ⟨N.α_ne d, hαd⟩ : N.α d ∈ F.erase d)
    rw [hF']; omega
  have hα' : ∀ e ∈ F', N.α e ∈ F' := by
    intro e he
    rw [hmem'] at he ⊢
    obtain ⟨h1, h2, h3⟩ := he
    refine ⟨fun h => h2 (N.α.injective h), fun h => h1 ?_, hα e h3⟩
    rw [← h, N.α_α']
  have hdeg : ∀ v, N.degIn F' v + (if y = v then 1 else 0) + (if x = v then 1 else 0) =
      N.degIn F v := by
    intro v
    have h1 := N.or_degIn_erase (F.erase d) (N.α d) v
    have h2 := N.or_degIn_erase F d v
    have hm : N.α d ∈ F.erase d := Finset.mem_erase.2 ⟨N.α_ne d, hαd⟩
    simp only [hm, hdF, true_and, hαdv, hdv] at h1 h2
    rw [hF']; omega
  have hdeg_x : N.degIn F' x = 0 := by
    have := hdeg x
    rw [if_neg hxy.symm, if_pos rfl] at this
    omega
  have hdeg_y : N.degIn F' y + 1 = N.degIn F y := by
    have := hdeg y
    rw [if_pos rfl, if_neg hxy] at this
    omega
  have hdeg_o : ∀ v, v ≠ x → v ≠ y → N.degIn F' v = N.degIn F v := by
    intro v hvx hvy
    have := hdeg v
    rw [if_neg (Ne.symm hvy), if_neg (Ne.symm hvx)] at this
    omega
  have hle' : ∀ v, N.degIn F' v ≤ 2 := by
    intro v; have := hdeg v; have := hle v; omega
  have hyF' : (∃ e ∈ F', N.vert e = y) → N.degIn F y = 2 := by
    rintro ⟨e, he, hey⟩
    have h1 : 0 < N.degIn F' y := Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hey⟩⟩
    have := hle y
    omega
  have hreach_y : ∀ u, u ≠ y → N.FReach F' u y → N.degIn F y = 2 := by
    intro u hu h
    obtain ⟨e, he, hey⟩ := N.or_reach_head h hu
    exact hyF' ⟨N.α e, hα' e he, hey⟩
  have hfromx : ∀ w, w ≠ x → N.FReach F x w → N.FReach F y w := by
    intro w hw h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨c, ⟨e, he, hex, hec⟩, hcw⟩
    · exact absurd h hw.symm
    · have hed : e = d := huniq e he hex
      have hc : c = y := by rw [← hec, hed]; exact hdy
      rw [hc] at hcw
      exact hcw
  have hR : ∀ {a b : N.Vertex}, a ≠ x → N.FReach F a b → N.FReach F' a (if b = x then y else b) := by
    intro a b ha h
    rw [hF']
    exact N.or_reach_erase hα hdv hdy hxy huniq ha h
  obtain ⟨st', hsty, hsto⟩ : ∃ st' : N.Vertex → Prop, (st' y ↔ st x) ∧ ∀ v, v ≠ y → (st' v ↔ st v) :=
    ⟨fun v => if v = y then st x else st v, by simp, fun v hv => by simp [hv]⟩
  have hst' : ∀ v, N.degIn F' v = 1 →
      ∃ w, w ≠ v ∧ N.degIn F' w = 1 ∧ N.FReach F' v w ∧ (st' v ↔ ¬ st' w) := by
    intro v hv
    by_cases hvy : v = y
    · rw [hvy] at hv ⊢
      have hy2 : N.degIn F y = 2 := by have := hdeg_y; omega
      obtain ⟨w, hwx, hw1, hxw, hstw⟩ := hst x hx1
      have hyw := hR hxy.symm (hfromx w hwx hxw)
      rw [if_neg hwx] at hyw
      have hwy : w ≠ y := by intro h; rw [h] at hw1; omega
      refine ⟨w, hwy, ?_, hyw, ?_⟩
      · rw [hdeg_o w hwx hwy]; exact hw1
      · rw [hsty, hsto w hwy]; exact hstw
    · have hvx : v ≠ x := by intro h; rw [h, hdeg_x] at hv; exact absurd hv (by decide)
      have hv1 : N.degIn F v = 1 := by rw [← hdeg_o v hvx hvy]; exact hv
      obtain ⟨w, hwv, hw1, hvw, hstw⟩ := hst v hv1
      have hvw' := hR hvx hvw
      by_cases hwx : w = x
      · rw [if_pos hwx] at hvw'
        have hy2 := hreach_y v hvy hvw'
        refine ⟨y, Ne.symm hvy, by have := hdeg_y; omega, hvw', ?_⟩
        rw [hsto v hvy, hsty, ← hwx]; exact hstw
      · rw [if_neg hwx] at hvw'
        have hwy : w ≠ y := by
          intro h
          rw [h] at hvw' hw1
          have := hreach_y v hvy hvw'
          omega
        refine ⟨w, hwv, ?_, hvw', ?_⟩
        · rw [hdeg_o w hwx hwy]; exact hw1
        · rw [hsto v hvy, hsto w hwy]; exact hstw
  have hacyc' : ∀ e ∈ F', ∃ w, N.degIn F' w = 1 ∧ N.FReach F' (N.vert e) w := by
    intro e he
    obtain ⟨_, hed, heF⟩ := (hmem' e).1 he
    have hux : N.vert e ≠ x := fun h => hed (huniq e heF h)
    obtain ⟨w, hw1, hw⟩ := hacyc e heF
    have hw' := hR hux hw
    refine ⟨if w = x then y else w, ?_, hw'⟩
    by_cases hw'' : (if w = x then y else w) = y
    · rw [hw'']
      have hy2 : N.degIn F y = 2 := by
        by_cases huy : N.vert e = y
        · exact hyF' ⟨e, he, huy⟩
        · rw [hw''] at hw'
          exact hreach_y _ huy hw'
      have := hdeg_y
      omega
    · have hwx : w ≠ x := fun h => hw'' (if_pos h)
      rw [if_neg hwx] at hw'' ⊢
      rw [hdeg_o w hwx hw'']; exact hw1
  have hsty1 : N.degIn F y = 1 → (st y ↔ ¬ st x) := by
    intro hy1
    obtain ⟨w, hwx, _, hxw, hstw⟩ := hst x hx1
    have hyw := hR hxy.symm (hfromx w hwx hxw)
    rw [if_neg hwx] at hyw
    have hwy : w = y := by
      by_contra hwy
      obtain ⟨e, he, hey⟩ := N.or_reach_vert hyw (Ne.symm hwy)
      have := hyF' ⟨e, he, hey⟩
      omega
    rw [hwy] at hstw
    tauto
  obtain ⟨O', hO'sub, hO'α, hO'cnt⟩ := ih F'.card hcard' F' rfl hα' hle' st' hst' hacyc'
  obtain ⟨e0, he0, hve0, hhe0⟩ : ∃ e0, (e0 = d ∨ e0 = N.α d) ∧
      N.vert e0 = (if st x then x else y) ∧ N.head e0 = (if st x then y else x) := by
    by_cases hsx : st x
    · exact ⟨d, Or.inl rfl, by rw [if_pos hsx, hdv], by rw [if_pos hsx, hdy]⟩
    · exact ⟨N.α d, Or.inr rfl, by rw [if_neg hsx]; exact hαdv, by rw [if_neg hsx]; exact hαdh⟩
  have he0F : e0 ∈ F := by rcases he0 with h | h <;> rw [h] <;> assumption
  have he0F' : e0 ∉ F' := by
    intro h
    obtain ⟨h1, h2, _⟩ := (hmem' e0).1 h
    rcases he0 with h | h
    · exact h2 h
    · exact h1 h
  have he0O' : e0 ∉ O' := fun h => he0F' (hO'sub h)
  refine ⟨insert e0 O', Finset.insert_subset he0F (hO'sub.trans hF'sub), ?_, fun v => ?_⟩
  · intro z hz
    by_cases hzF' : z ∈ F'
    · have hαz := hα' z hzF'
      have hz0 : z ≠ e0 := fun h => he0F' (h ▸ hzF')
      have hαz0 : N.α z ≠ e0 := fun h => he0F' (h ▸ hαz)
      rw [Finset.mem_insert, Finset.mem_insert]
      simp only [hz0, hαz0, false_or]
      exact hO'α z hzF'
    · have hzd : z = d ∨ z = N.α d := by
        by_contra hc
        push_neg at hc
        exact hzF' ((hmem' z).2 ⟨hc.2, hc.1, hz⟩)
      have hzO' : z ∉ O' := fun h => hzF' (hO'sub h)
      have hαzF' : N.α z ∉ F' := fun h => hzF' (by simpa using hα' _ h)
      have hαzO' : N.α z ∉ O' := fun h => hαzF' (hO'sub h)
      rw [Finset.mem_insert, Finset.mem_insert]
      simp only [hzO', hαzO', or_false]
      have hne := N.α_ne d
      rcases hzd with h | h <;> rcases he0 with h' | h' <;> rw [h, h'] <;>
        simp [hne, Ne.symm hne]
  · rw [or_card_filter_insert he0O', or_card_filter_insert he0O', (hO'cnt v).1, (hO'cnt v).2,
      hve0, hhe0]
    by_cases hvx : v = x
    · rw [hvx, hdeg_x, hx1]
      by_cases hsx : st x <;> simp [hsx, hxy, hxy.symm]
    by_cases hvy : v = y
    · rw [hvy]
      have hy12 : N.degIn F y = 1 ∨ N.degIn F y = 2 := by
        have := hle y
        have : 0 < N.degIn F y := Finset.card_pos.2 ⟨N.α d, Finset.mem_filter.2 ⟨hαd, hαdv⟩⟩
        omega
      rcases hy12 with hy1 | hy2
      · have hy0 : N.degIn F' y = 0 := by have := hdeg_y; omega
        have h := hsty1 hy1
        rw [hy0, hy1]
        by_cases hsx : st x <;> simp [hsx, hxy, hxy.symm, h]
      · have hy1' : N.degIn F' y = 1 := by have := hdeg_y; omega
        rw [hy1', hy2]
        by_cases hsx : st x <;> simp [hsx, hxy, hxy.symm, hsty]
    · rw [hdeg_o v hvx hvy]
      by_cases hsx : st x <;> simp [hsx, Ne.symm hvx, Ne.symm hvy, hsto v hvy]
theorem exists_orientation (F : Finset D) (hα : ∀ d ∈ F, N.α d ∈ F)
    (hle : ∀ v, N.degIn F v ≤ 2) (st : N.Vertex → Prop) [DecidablePred st]
    (hst : ∀ v, N.degIn F v = 1 →
      ∃ w, w ≠ v ∧ N.degIn F w = 1 ∧ N.FReach F v w ∧ (st v ↔ ¬ st w))
    (hacyc : ∀ d ∈ F, ∃ w, N.degIn F w = 1 ∧ N.FReach F (N.vert d) w) :
    ∃ O ⊆ F, (∀ d ∈ F, d ∈ O ↔ N.α d ∉ O) ∧ ∀ v,
      (O.filter fun d => N.vert d = v).card =
          (if N.degIn F v = 2 ∨ (N.degIn F v = 1 ∧ st v) then 1 else 0) ∧
        (O.filter fun d => N.head d = v).card =
          (if N.degIn F v = 2 ∨ (N.degIn F v = 1 ∧ ¬ st v) then 1 else 0) :=
  N.or_main F.card F rfl hα hle st hst hacyc
end GNW.CMap
end

-- === MOD 76: GNW.TorusCylGlueBase ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D]
section SectorOf
variable {N : CMap D}
lemma mem_sectorOf_right {c e : D} (h : N.σ.SameCycle c e) (hne : c ≠ e) : e ∈ N.sectorOf c e := by
  classical
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have hex : ∃ j : ℕ, 0 < j ∧ (N.σ ^ j) c = e :=
    ⟨k, Nat.pos_of_ne_zero (by rintro rfl; exact hne (by simpa using hk)), hk⟩
  unfold sectorOf
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun j' hj'0 hj' h' => Nat.find_min hex hj' ⟨hj'0, h'⟩⟩
lemma not_mem_sectorOf_left {c e : D} (h : N.σ.SameCycle c e) (hne : c ≠ e) :
    c ∉ N.sectorOf c e := by
  classical
  unfold sectorOf
  rw [Finset.mem_filter]
  rintro ⟨-, j, hj0, hjc, hjmin⟩
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have hper : ∀ q : ℕ, (N.σ ^ (j * q)) c = c := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hjc, ih]
  have hmod : (N.σ ^ (k % j)) c = e := by
    rw [← hk]
    conv_rhs => rw [← Nat.mod_add_div k j]
    rw [pow_add, Perm.mul_apply, hper]
  have hpos : 0 < k % j := by
    rcases Nat.eq_zero_or_pos (k % j) with h0 | h0
    · rw [h0, pow_zero, Perm.one_apply] at hmod
      exact absurd hmod hne
    · exact h0
  exact hjmin (k % j) hpos (Nat.mod_lt _ hj0) hmod
end SectorOf
variable {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylArc
variable (CA : CylArc S)
public def LocPos (X : Finset D) : Prop :=
  (∀ d ∈ X, CA.Split d → CA.High d) ∧ ∀ e ∈ X, CA.Split (M.α e) → CA.Low (M.α e)
variable {CA}
lemma LocPos.mono {X Y : Finset D} (h : CA.LocPos X) (hYX : Y ⊆ X) : CA.LocPos Y :=
  ⟨fun d hd => h.1 d (hYX hd), fun e he => h.2 e (hYX he)⟩
variable (CA)
lemma not_high_and_low {d : D} (hs : CA.Split d) (hH : CA.High d) (hL : CA.Low d) : False := by
  rcases hs with ⟨i, hi⟩ | ⟨k, hk⟩
  · exact hL.1 i hi (hH.1 i hi)
  · exact hL.2 k hk (hH.2 k hk)
lemma split_inC (k : Fin (CA.m + 1)) : CA.Split (CA.arc.inC k) := Or.inr ⟨k, rfl⟩
lemma split_outC (k : Fin (CA.m + 1)) : CA.Split (CA.arc.outC k) :=
  Or.inr ⟨k, VFArc.vert_outC CA.arc k⟩
lemma vert_inC_eq_vert_outC (k : Fin (CA.m + 1)) :
    M.vert (CA.arc.inC k) = M.vert (CA.arc.outC k) :=
  VFCurve.vert_eq_of_cut_vert_eq (S := S) ((S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex k))
public def delta (P : CA.disc.Vertex → ℤ × ℤ) (k : Fin (CA.m + 1)) : ℤ × ℤ :=
  P (CA.disc.vert (CA.arc.inC k)) - P (CA.disc.vert (CA.arc.outC k))
lemma high_outC (k : Fin (CA.m + 1)) (hk : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i) :
    CA.High (CA.arc.outC k) := by
  refine ⟨fun i hi => absurd ((CA.vert_inC_eq_vert_outC k).trans hi) (hk i), fun k' hk' => ?_⟩
  have : k = k' := CA.simple.1 ((VFArc.vert_outC CA.arc k).symm.trans hk')
  subst this
  exact mem_sectorOf_right (CA.arc.same_vertex k) (CA.arc.ne k)
lemma low_inC (k : Fin (CA.m + 1)) (hk : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i) :
    CA.Low (CA.arc.inC k) := by
  refine ⟨fun i hi => absurd hi (hk i), fun k' hk' => ?_⟩
  have : k = k' := CA.simple.1 hk'
  subst this
  exact not_mem_sectorOf_left (CA.arc.same_vertex k) (CA.arc.ne k)
theorem locPos_of_tight {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) :
    CA.LocPos A :=
  ⟨fun d hd _ => ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.1 d hd hi,
      fun k hk => hpos.1 k d hd hk⟩,
    fun e he _ => ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.2 e he hi,
      fun k hk => hpos.2.1 k e he hk⟩⟩
theorem covers_split_of_tight {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D}
    (hA : M.IsFamily A) (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hpos : CA.APos A) : ∀ d, CA.Split d → ∃ e ∈ A, M.vert e = M.vert d := by
  intro d hd
  have hS : ∀ i, M.vert d = S.vertex i → ∃ e ∈ A, M.vert e = M.vert d := by
    intro i hi
    obtain ⟨e, he, hes⟩ := (TorusCoords.tight_local hτ hA S hSN i).1
    exact ⟨e, he, (VFCurve.mem_sector_vert hes).trans hi.symm⟩
  rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
  · exact hS i hi
  · have hdk : M.vert d = M.vert (CA.arc.inC k) := VFCurve.vert_eq_of_cut_vert_eq (S := S) hk
    by_cases hon : ∃ i, M.vert (CA.arc.inC k) = S.vertex i
    · obtain ⟨i, hi⟩ := hon
      exact hS i (hdk.trans hi)
    · push_neg at hon
      obtain ⟨e, he, hek⟩ := hpos.2.2 k hon
      exact ⟨e, he, (VFCurve.vert_eq_of_cut_vert_eq (S := S) hek).trans hdk.symm⟩
end CylArc
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma high_part {y : D} (hs : CA.Split y) (hH : CA.High y) :
    ∃ j : Fin (CD.m' + 1), j.val < CD.Kk ∧ CA.disc.vert y = CA.disc.vert (CD.c (-j)) := by
  obtain ⟨j, hj⟩ := CD.split y hs
  have hjl := j.isLt
  have hn := CD.hn
  by_cases h1 : j.val < CD.Kk
  · exact ⟨j, h1, hj⟩
  by_cases h2 : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
  · exact (CA.not_high_and_low hs hH (CD.low j h2.1 h2.2 y hj)).elim
  · exact ((CD.mixed j (by omega) y hj).1 hH).elim
lemma low_part {y : D} (hs : CA.Split y) (hL : CA.Low y) :
    ∃ j : Fin (CD.m' + 1), CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1 ∧
      CA.disc.vert y = CA.disc.vert (CD.c (-j)) := by
  obtain ⟨j, hj⟩ := CD.split y hs
  have hjl := j.isLt
  have hn := CD.hn
  by_cases h1 : j.val < CD.Kk
  · exact (CA.not_high_and_low hs (CD.high j h1 y hj) hL).elim
  by_cases h2 : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
  · exact ⟨j, h2.1, h2.2, hj⟩
  · exact ((CD.mixed j (by omega) y hj).2 hL).elim
include CD in
lemma high_eq {y y' : D} (hs : CA.Split y) (hH : CA.High y) (hH' : CA.High y')
    (hv : M.vert y = M.vert y') : CA.disc.vert y = CA.disc.vert y' := by
  obtain ⟨j, hj, hy⟩ := CD.high_part hs hH
  exact hy.trans (CD.high_all j hj y' (hv.symm.trans (CA.vert_eq_of_disc_vert_eq hy)) hH').symm
include CD in
lemma low_eq {y y' : D} (hs : CA.Split y) (hL : CA.Low y) (hL' : CA.Low y')
    (hv : M.vert y = M.vert y') : CA.disc.vert y = CA.disc.vert y' := by
  obtain ⟨j, hj1, hj2, hy⟩ := CD.low_part hs hL
  exact hy.trans
    (CD.low_all j hj1 hj2 y' (hv.symm.trans (CA.vert_eq_of_disc_vert_eq hy)) hL').symm
end CylDisc
end GNW.CMap
end

-- === MOD 77: GNW.TorusCylGlueFamSetup ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma fam_hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
lemma fam_vl (d : D) : (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) =
    CA.disc.apexIncl CD.c (CA.disc.vert d) :=
  CA.disc.addApex_vert_inl CD.fam_hc d
lemma fam_hl (d : D) : (CA.disc.addApex CD.m' CD.c).head (Sum.inl d) =
    CA.disc.apexIncl CD.c (CA.disc.head d) :=
  CA.disc.addApex_head_inl CD.fam_hc d
section
variable (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
lemma fam_t (j : Fin (CD.m' + 1)) :
    (CD.K hMs hZ).t j = CA.disc.apexIncl CD.c (CA.disc.vert (CD.c (-j))) :=
  CA.disc.apexDisc_t (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg j
lemma fam_ω : (CD.K hMs hZ).ω = CA.disc.apexVertex CD.m' CD.c := rfl
lemma fam_t_inj {i j : Fin (CD.m' + 1)} (h : (CD.K hMs hZ).t i = (CD.K hMs hZ).t j) : i = j := by
  rw [CD.fam_t hMs hZ, CD.fam_t hMs hZ] at h
  exact neg_injective (CD.hcv (CA.disc.apexIncl_injective CD.fam_hc h))
lemma fam_apexIncl_eq_t_iff (x : CA.disc.Vertex) (j : Fin (CD.m' + 1)) :
    CA.disc.apexIncl CD.c x = (CD.K hMs hZ).t j ↔ x = CA.disc.vert (CD.c (-j)) := by
  rw [CD.fam_t hMs hZ]
  exact (CA.disc.apexIncl_injective CD.fam_hc).eq_iff
lemma fam_inl {F : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))}
    (hF : (CD.K hMs hZ).IsLinkage CD.pairing F) {x : D ⊕ (Fin (CD.m' + 1) × Bool)} (hx : x ∈ F) :
    ∃ d, x = Sum.inl d := by
  rcases x with d | ⟨i, _ | _⟩
  · exact ⟨d, rfl⟩
  · exact absurd (CA.disc.addApex_head_inr_false i) (hF.avoid _ (hF.α_mem _ hx))
  · exact absurd (CA.disc.addApex_vert_inr_true i) (hF.avoid _ hx)
lemma fam_not_t {d : D} (hd : ¬ CA.Split d) (j : Fin (CD.m' + 1)) :
    CA.disc.apexIncl CD.c (CA.disc.vert d) ≠ (CD.K hMs hZ).t j := by
  intro h
  rw [CD.fam_apexIncl_eq_t_iff hMs hZ] at h
  exact hd ((CA.split_iff_of_vert_eq (CA.vert_eq_of_disc_vert_eq h)).2 (CD.term_split (-j)))
lemma fam_ne_ω (x : CA.disc.Vertex) : CA.disc.apexIncl CD.c x ≠ (CD.K hMs hZ).ω := by
  rw [CD.fam_ω hMs hZ]
  exact CA.disc.apexIncl_ne_apexVertex CD.fam_hc x
public structure FamOrient (F O : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))) : Prop where
  sub : O ⊆ F
  α_iff : ∀ d ∈ F, d ∈ O ↔ (CA.disc.addApex CD.m' CD.c).α d ∉ O
  inner : ∀ v, v ≠ (CD.K hMs hZ).ω → (∀ j, v ≠ (CD.K hMs hZ).t j) →
    (O.filter fun z => (CA.disc.addApex CD.m' CD.c).vert z = v).card = 1 ∧
      (O.filter fun z => (CA.disc.addApex CD.m' CD.c).head z = v).card = 1
  term_out : ∀ j : Fin (CD.m' + 1),
    (O.filter fun z => (CA.disc.addApex CD.m' CD.c).vert z = (CD.K hMs hZ).t j).card =
      if j.val < CD.Kk then 1 else 0
  term_in : ∀ j : Fin (CD.m' + 1),
    (O.filter fun z => (CA.disc.addApex CD.m' CD.c).head z = (CD.K hMs hZ).t j).card =
      if CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1 then 1 else 0
end
end CylDisc
end GNW.CMap
end

-- === MOD 78: GNW.TorusCylGlueFamOrient ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
theorem fam_orient (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (F : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))) (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hspan : (CD.K hMs hZ).Spans F) : ∃ O, CD.FamOrient hMs hZ F O := by
  classical
  let st : (CA.disc.addApex CD.m' CD.c).Vertex → Prop :=
    fun v => ∃ j : Fin (CD.m' + 1), j.val < CD.Kk ∧ v = (CD.K hMs hZ).t j
  have hst_t : ∀ j : Fin (CD.m' + 1), st ((CD.K hMs hZ).t j) ↔ j.val < CD.Kk := by
    intro j
    constructor
    · rintro ⟨j', hj', h⟩
      obtain rfl := CD.fam_t_inj hMs hZ h
      exact hj'
    · intro h
      exact ⟨j, h, rfl⟩
  have hdeg1 : ∀ j : Fin (CD.m' + 1), CD.pairing.π j ≠ j →
      (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K hMs hZ).t j) = 1 := by
    intro j hj
    have h := hF.deg_t j
    split_ifs at h with h'
    · exact absurd h' hj
    · exact h
  have hdeg0 : ∀ j : Fin (CD.m' + 1), CD.pairing.π j = j →
      (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K hMs hZ).t j) = 0 := by
    intro j hj
    have h := hF.deg_t j
    split_ifs at h with h'
    · exact h
    · exact absurd hj h'
  have hdeg01 : ∀ j : Fin (CD.m' + 1),
      (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K hMs hZ).t j) ≤ 1 := by
    intro j
    have h := hF.deg_t j
    split_ifs at h <;> omega
  have hst : ∀ v, (CA.disc.addApex CD.m' CD.c).degIn F v = 1 →
      ∃ w, w ≠ v ∧ (CA.disc.addApex CD.m' CD.c).degIn F w = 1 ∧
        (CA.disc.addApex CD.m' CD.c).FReach F v w ∧ (st v ↔ ¬ st w) := by
    intro v hv
    have hex : ∃ i : Fin (CD.m' + 1), v = (CD.K hMs hZ).t i := by
      by_contra hcon
      exact hF.deg_ne_one v (fun i hi => hcon ⟨i, hi⟩) hv
    obtain ⟨i, rfl⟩ := hex
    have hπi : CD.pairing.π i ≠ i := by
      intro h
      rw [hdeg0 i h] at hv
      omega
    refine ⟨(CD.K hMs hZ).t (CD.pairing.π i), fun h => hπi (CD.fam_t_inj hMs hZ h), ?_,
      hF.conn i, ?_⟩
    · apply hdeg1
      rw [CD.pairing.invol]
      exact Ne.symm hπi
    · rw [hst_t, hst_t]
      rcases Nat.lt_or_ge i.val CD.Kk with hi | hi
      · have := CD.pairing_high_low i hi
        constructor
        · intro _ h
          omega
        · intro _
          exact hi
      · have hi2 : CD.Kk + CD.e1 ≤ i.val ∧ i.val < 2 * CD.Kk + CD.e1 := by
          by_contra hc
          exact hπi ((CD.pairing_fix_iff i).2 (by omega))
        have := CD.pairing_low_high i hi2.1 hi2.2
        constructor
        · intro h
          omega
        · intro h
          exact absurd this h
  have hacyc : ∀ d ∈ F, ∃ w, (CA.disc.addApex CD.m' CD.c).degIn F w = 1 ∧
      (CA.disc.addApex CD.m' CD.c).FReach F ((CA.disc.addApex CD.m' CD.c).vert d) w := by
    intro d hd
    obtain ⟨i, hi⟩ := hF.noCycle d hd
    refine ⟨_, ?_, hi⟩
    have hpos : 0 < (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K hMs hZ).t i) := by
      unfold CMap.degIn
      rw [Finset.card_pos]
      rcases Relation.ReflTransGen.cases_tail hi with h | ⟨c, _, e, he, _, hec⟩
      · exact ⟨d, Finset.mem_filter.2 ⟨hd, h.symm⟩⟩
      · exact ⟨_, Finset.mem_filter.2 ⟨hF.α_mem e he, hec⟩⟩
    have h := hF.deg_t i
    split_ifs at h <;> omega
  obtain ⟨O, hOF, hOα, hOcnt⟩ :=
    (CA.disc.addApex CD.m' CD.c).exists_orientation F hF.α_mem hF.deg_le st hst hacyc
  refine ⟨O, ⟨hOF, hOα, ?_, ?_, ?_⟩⟩
  ·
    intro v hv hvt
    have h0 : (CA.disc.addApex CD.m' CD.c).degIn F v ≠ 0 := by
      have hs : (CA.disc.addApex CD.m' CD.c).degIn F v ≠ 0 ∨
          ∃ i : Fin (CD.m' + 1), v = (CD.K hMs hZ).t i := hspan v hv
      rcases hs with h | ⟨i, hi⟩
      · exact h
      · exact absurd hi (hvt i)
    have h2 : (CA.disc.addApex CD.m' CD.c).degIn F v = 2 := by
      have h1 := hF.deg_ne_one v hvt
      have := hF.deg_le v
      omega
    rw [(hOcnt v).1, (hOcnt v).2, if_pos (Or.inl h2), if_pos (Or.inl h2)]
    exact ⟨rfl, rfl⟩
  ·
    intro j
    rw [(hOcnt ((CD.K hMs hZ).t j)).1]
    by_cases hj : j.val < CD.Kk
    · have hπ : CD.pairing.π j ≠ j := fun h => by
        have := (CD.pairing_fix_iff j).1 h
        omega
      rw [if_pos hj, if_pos (Or.inr ⟨hdeg1 j hπ, (hst_t j).2 hj⟩)]
    · rw [if_neg hj, if_neg]
      rintro (h | ⟨_, h⟩)
      · have := hdeg01 j
        omega
      · exact hj ((hst_t j).1 h)
  ·
    intro j
    rw [(hOcnt ((CD.K hMs hZ).t j)).2]
    by_cases hj : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
    · have hπ : CD.pairing.π j ≠ j := fun h => by
        have := (CD.pairing_fix_iff j).1 h
        omega
      rw [if_pos hj, if_pos (Or.inr ⟨hdeg1 j hπ, fun h => by
        have := (hst_t j).1 h
        omega⟩)]
    · rw [if_neg hj, if_neg]
      rintro (h | ⟨h1, h⟩)
      · have := hdeg01 j
        omega
      · refine h ((hst_t j).2 ?_)
        by_contra hk
        have hπ : CD.pairing.π j = j := (CD.pairing_fix_iff j).2 (by omega)
        rw [hdeg0 j hπ] at h1
        omega
end CylDisc
end GNW.CMap
end

-- === MOD 79: GNW.TorusCylGlueFamCount ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
theorem fam_count (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    {F O : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))} (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hO : CD.FamOrient hMs hZ F O) {A' : Finset D} (hA'O : ∀ d, d ∈ A' ↔ Sum.inl d ∈ O) :
    M.IsFamily A' ∧ (∀ v : M.Vertex, ∃ d ∈ A', M.vert d = v) ∧ CA.LocPos A' := by
  have hout : ∀ x : CA.disc.Vertex, (A'.filter fun d => CA.disc.vert d = x).card =
      (O.filter fun z => (CA.disc.addApex CD.m' CD.c).vert z = CA.disc.apexIncl CD.c x).card := by
    intro x
    refine Finset.card_bij (fun d _ => Sum.inl d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨(hA'O d).1 hd.1, by rw [CD.fam_vl, hd.2]⟩
    · intro d _ d' _ h
      exact Sum.inl_injective h
    · intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨d, rfl⟩ := CD.fam_inl hMs hZ hF (hO.sub hz.1)
      rw [CD.fam_vl] at hz
      exact ⟨d, Finset.mem_filter.2 ⟨(hA'O d).2 hz.1, CA.disc.apexIncl_injective CD.fam_hc hz.2⟩,
        rfl⟩
  have hin : ∀ x : CA.disc.Vertex, (A'.filter fun d => CA.disc.head d = x).card =
      (O.filter fun z => (CA.disc.addApex CD.m' CD.c).head z = CA.disc.apexIncl CD.c x).card := by
    intro x
    refine Finset.card_bij (fun d _ => Sum.inl d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨(hA'O d).1 hd.1, by rw [CD.fam_hl, hd.2]⟩
    · intro d _ d' _ h
      exact Sum.inl_injective h
    · intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨d, rfl⟩ := CD.fam_inl hMs hZ hF (hO.sub hz.1)
      rw [CD.fam_hl] at hz
      exact ⟨d, Finset.mem_filter.2 ⟨(hA'O d).2 hz.1, CA.disc.apexIncl_injective CD.fam_hc hz.2⟩,
        rfl⟩
  have hle : ∀ x : CA.disc.Vertex, (A'.filter fun d => CA.disc.vert d = x).card ≤ 1 ∧
      (A'.filter fun d => CA.disc.head d = x).card ≤ 1 := by
    intro x
    rw [hout, hin]
    by_cases ht : ∃ j, CA.disc.apexIncl CD.c x = (CD.K hMs hZ).t j
    · obtain ⟨j, hj⟩ := ht
      rw [hj, hO.term_out j, hO.term_in j]
      constructor <;> split_ifs <;> omega
    · push_neg at ht
      have := hO.inner _ (CD.fam_ne_ω hMs hZ x) ht
      omega
  have hhigh : ∀ d ∈ A', CA.Split d → CA.High d := by
    intro d hd hs
    obtain ⟨j, hj⟩ := CD.split d hs
    have hmem : Sum.inl d ∈
        O.filter fun z => (CA.disc.addApex CD.m' CD.c).vert z = (CD.K hMs hZ).t j := by
      rw [Finset.mem_filter, CD.fam_vl, CD.fam_apexIncl_eq_t_iff hMs hZ]
      exact ⟨(hA'O d).1 hd, hj⟩
    have hpos := Finset.card_pos.2 ⟨_, hmem⟩
    rw [hO.term_out j] at hpos
    split_ifs at hpos with hjK
    · exact CD.high j hjK d hj
    · omega
  have hlow : ∀ e ∈ A', CA.Split (M.α e) → CA.Low (M.α e) := by
    intro e he hs
    obtain ⟨j, hj⟩ := CD.split (M.α e) hs
    have hmem : Sum.inl e ∈
        O.filter fun z => (CA.disc.addApex CD.m' CD.c).head z = (CD.K hMs hZ).t j := by
      rw [Finset.mem_filter, CD.fam_hl, CD.fam_apexIncl_eq_t_iff hMs hZ]
      exact ⟨(hA'O e).1 he, hj⟩
    have hpos := Finset.card_pos.2 ⟨_, hmem⟩
    rw [hO.term_in j] at hpos
    split_ifs at hpos with hjK
    · exact CD.low j hjK.1 hjK.2 (M.α e) hj
    · omega
  have hcnt : ∀ v : M.Vertex, (A'.filter fun d => M.vert d = v).card = 1 ∧
      (A'.filter fun d => M.head d = v).card = 1 := by
    intro v
    obtain ⟨d0, rfl⟩ := M.vert_surjective v
    by_cases hs0 : CA.Split d0
    · constructor
      · apply le_antisymm
        · apply Finset.card_le_one.2
          intro e he e' he'
          rw [Finset.mem_filter] at he he'
          have hse : CA.Split e := (CA.split_iff_of_vert_eq he.2).2 hs0
          have hse' : CA.Split e' := (CA.split_iff_of_vert_eq he'.2).2 hs0
          have hv : CA.disc.vert e = CA.disc.vert e' :=
            CD.high_eq hse (hhigh e he.1 hse) (hhigh e' he'.1 hse') (he.2.trans he'.2.symm)
          exact Finset.card_le_one.1 (hle (CA.disc.vert e)).1 e
            (Finset.mem_filter.2 ⟨he.1, rfl⟩) e' (Finset.mem_filter.2 ⟨he'.1, hv.symm⟩)
        · obtain ⟨d', hd'v, hH⟩ := CD.high_ex d0 hs0
          obtain ⟨j, hjK, hj⟩ := CD.high_part ((CA.split_iff_of_vert_eq hd'v).2 hs0) hH
          have h1 := hO.term_out j
          rw [if_pos hjK] at h1
          obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.one_pos.trans_eq h1.symm)
          rw [Finset.mem_filter] at hz
          obtain ⟨e, rfl⟩ := CD.fam_inl hMs hZ hF (hO.sub hz.1)
          rw [CD.fam_vl, CD.fam_apexIncl_eq_t_iff hMs hZ] at hz
          refine Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨(hA'O e).2 hz.1, ?_⟩⟩
          exact (CA.vert_eq_of_disc_vert_eq (hz.2.trans hj.symm)).trans hd'v
      · apply le_antisymm
        · apply Finset.card_le_one.2
          intro e he e' he'
          rw [Finset.mem_filter] at he he'
          have he2 : M.vert (M.α e) = M.vert d0 := he.2
          have he2' : M.vert (M.α e') = M.vert d0 := he'.2
          have hse : CA.Split (M.α e) := (CA.split_iff_of_vert_eq he2).2 hs0
          have hse' : CA.Split (M.α e') := (CA.split_iff_of_vert_eq he2').2 hs0
          have hv : CA.disc.vert (M.α e) = CA.disc.vert (M.α e') :=
            CD.low_eq hse (hlow e he.1 hse) (hlow e' he'.1 hse') (he2.trans he2'.symm)
          have hv' : CA.disc.head e' = CA.disc.head e := hv.symm
          exact Finset.card_le_one.1 (hle (CA.disc.head e)).2 e
            (Finset.mem_filter.2 ⟨he.1, rfl⟩) e' (Finset.mem_filter.2 ⟨he'.1, hv'⟩)
        · obtain ⟨d', hd'v, hL⟩ := CD.low_ex d0 hs0
          obtain ⟨j, hj1, hj2, hj⟩ := CD.low_part ((CA.split_iff_of_vert_eq hd'v).2 hs0) hL
          have h1 := hO.term_in j
          rw [if_pos ⟨hj1, hj2⟩] at h1
          obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.one_pos.trans_eq h1.symm)
          rw [Finset.mem_filter] at hz
          obtain ⟨e, rfl⟩ := CD.fam_inl hMs hZ hF (hO.sub hz.1)
          rw [CD.fam_hl, CD.fam_apexIncl_eq_t_iff hMs hZ] at hz
          refine Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨(hA'O e).2 hz.1, ?_⟩⟩
          have h2 : CA.disc.vert (M.α e) = CA.disc.vert d' := hz.2.trans hj.symm
          exact (CA.vert_eq_of_disc_vert_eq h2).trans hd'v
    · have hiff : ∀ e, M.vert e = M.vert d0 ↔ CA.disc.vert e = CA.disc.vert d0 := fun e =>
        ⟨fun h => (CA.disc_vert_eq_of_not_split hs0 h.symm).symm, CA.vert_eq_of_disc_vert_eq⟩
      have hiff' : ∀ e, M.head e = M.vert d0 ↔ CA.disc.head e = CA.disc.vert d0 := fun e =>
        hiff (M.α e)
      have hinner := hO.inner _ (CD.fam_ne_ω hMs hZ (CA.disc.vert d0)) (CD.fam_not_t hMs hZ hs0)
      constructor
      · rw [Finset.filter_congr (fun e _ => hiff e), hout]
        exact hinner.1
      · rw [Finset.filter_congr (fun e _ => hiff' e), hin]
        exact hinner.2
  refine ⟨⟨fun v => (hcnt v).1.le, fun v => (hcnt v).2.trans (hcnt v).1.symm,
    fun d hd hαd => ?_⟩, fun v => ?_, ⟨hhigh, hlow⟩⟩
  · have h1 := (hO.α_iff _ (hO.sub ((hA'O d).1 hd))).1 ((hA'O d).1 hd)
    rw [CMap.addApex_α_inl] at h1
    exact h1 ((hA'O (M.α d)).1 hαd)
  · obtain ⟨d, hd⟩ := Finset.card_pos.1 (Nat.one_pos.trans_eq (hcnt v).1.symm)
    rw [Finset.mem_filter] at hd
    exact ⟨d, hd.1, hd.2⟩
end CylDisc
end GNW.CMap
end

-- === MOD 80: GNW.TorusCylGlueFamCyc ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
theorem fam_cycles (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    {F O : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))} (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hO : CD.FamOrient hMs hZ F O) {A' : Finset D} (hA'O : ∀ d, d ∈ A' ↔ Sum.inl d ∈ O)
    (hA' : M.IsFamily A') : ∀ C ∈ M.famCycles A', ∃ d ∈ C, CA.Split d := by
  intro C hC
  by_contra hns
  push_neg at hns
  obtain ⟨hCyc, hCA'⟩ := hA'.mem_famCycles hC
  have hCF : M.IsFamily C := hCyc.1
  obtain ⟨e0, he0⟩ := hCyc.2.1
  have he0O : Sum.inl e0 ∈ O := (hA'O e0).1 (hCA' he0)
  obtain ⟨i, hi⟩ := hF.noCycle _ (hO.sub he0O)
  have step : ∀ (e : D) (f : D ⊕ (Fin (CD.m' + 1) × Bool)), e ∈ C → f ∈ F →
      (CA.disc.addApex CD.m' CD.c).vert f = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) →
      ∃ e' ∈ C, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e') =
        (CA.disc.addApex CD.m' CD.c).head f := by
    intro e f heC hfF hfv
    obtain ⟨f', rfl⟩ := CD.fam_inl hMs hZ hF hfF
    rw [CD.fam_vl, CD.fam_vl] at hfv
    have hdv : CA.disc.vert f' = CA.disc.vert e := CA.disc.apexIncl_injective CD.fam_hc hfv
    have hv : M.vert f' = M.vert e := CA.vert_eq_of_disc_vert_eq hdv
    by_cases hfO : Sum.inl f' ∈ O
    · have hf'A : f' ∈ A' := (hA'O f').2 hfO
      have hfe : f' = e := hA'.out_unique hf'A (hCA' heC) hv
      subst hfe
      refine ⟨M.famNext C f', hCF.famNext_mem heC, ?_⟩
      rw [CD.fam_vl, CD.fam_hl]
      congr 1
      exact CA.disc_vert_eq_of_not_split (hns _ (hCF.famNext_mem heC)) (hCF.vert_famNext heC)
    · have hαO : Sum.inl (M.α f') ∈ O := not_not.1 (mt (hO.α_iff _ hfF).2 hfO)
      have hαA : M.α f' ∈ A' := (hA'O _).2 hαO
      obtain ⟨h, hhC, hh⟩ := (hCF.exists_head_iff (M.vert e)).2 ⟨e, heC, rfl⟩
      have hhα : h = M.α f' := hA'.in_unique (hCA' hhC) hαA (by
        rw [hh, ← hv]
        show M.vert f' = M.vert (M.α (M.α f'))
        rw [M.α_α'])
      exact ⟨M.α f', hhα ▸ hhC, rfl⟩
  have key : ∀ w, (CA.disc.addApex CD.m' CD.c).FReach F
      ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl e0)) w →
      ∃ e ∈ C, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) = w := by
    intro w hw
    unfold CMap.FReach at hw
    induction hw with
    | refl => exact ⟨e0, he0, rfl⟩
    | tail _ hst ih =>
      obtain ⟨e, heC, he⟩ := ih
      obtain ⟨f, hfF, hfv, hfh⟩ := hst
      obtain ⟨e', he'C, he'⟩ := step e f heC hfF (hfv.trans he.symm)
      exact ⟨e', he'C, he'.trans hfh⟩
  obtain ⟨e, heC, he⟩ := key _ hi
  rw [CD.fam_vl] at he
  exact CD.fam_not_t hMs hZ (hns e heC) i he
end CylDisc
end GNW.CMap
end

-- === MOD 81: GNW.TorusCylGlueFam ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
theorem exists_family (hMs : M.IsSimple) (hS : S.IsSimple) (hZ : S.cut.IsSphere)
    (F : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))) (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hspan : (CD.K hMs hZ).Spans F) :
    ∃ A' : Finset D, M.IsFamily A' ∧ (∀ v : M.Vertex, ∃ d ∈ A', M.vert d = v) ∧ CA.LocPos A' ∧
      ∀ C ∈ M.famCycles A', ∃ d ∈ C, CA.Split d := by
  obtain ⟨O, hO⟩ := CD.fam_orient hMs hZ F hF hspan
  have hmem : ∀ d, d ∈ Finset.univ.filter (fun d => Sum.inl d ∈ O) ↔ Sum.inl d ∈ O := fun d => by
    simp
  obtain ⟨hA', hcov, hpos⟩ := CD.fam_count hMs hZ hF hO hmem
  exact ⟨_, hA', hcov, hpos, CD.fam_cycles hMs hZ hF hO hmem hA'⟩
end CylDisc
end GNW.CMap
end

-- === MOD 82: GNW.TorusCylGluePot ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
private lemma sum_comp_eq_card_smul {V : Type*} [Fintype V] [DecidableEq V] (X : Finset D)
    (g : D → V) (P : V → ℤ × ℤ) :
    ∑ d ∈ X, P (g d) = ∑ x, ((X.filter fun d => g d = x).card : ℤ) • P x := by
  rw [← Finset.sum_fiberwise' X g P]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_const, natCast_zsmul]
private lemma card_filter_eq_ite {β : Type*} [DecidableEq β] {X : Finset D} (g : D → β) (x : β)
    {e : D} (he : e ∈ X) (hu : ∀ d ∈ X, g d = x → d = e) :
    (X.filter fun d => g d = x).card = if g e = x then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨e, ?_⟩
    ext d
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hgd⟩
      exact hu d hd hgd
    · rintro rfl
      exact ⟨he, h⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d hd hgd
    rw [hu d hd hgd] at hgd
    exact h hgd
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
include CD in
theorem exists_potential (hZ : S.cut.IsSphere) (τ : M.TorusCoords) :
    ∃ P : CA.disc.Vertex → ℤ × ℤ, ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d) := by
  have hsph := CA.disc_isSphere hZ
  have htot : ∑ d, τ.ω d = 0 := by
    rw [← Finset.sum_fiberwise Finset.univ M.face τ.ω]
    exact Finset.sum_eq_zero fun F _ => τ.ω_face F
  have hne : ∀ F : CA.disc.Face, F ≠ CD.B →
      ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d = 0 := by
    intro F hFB
    obtain ⟨z, rfl⟩ := CA.disc.face_surjective F
    have hfil : Finset.univ.filter (fun d => CA.disc.face d = CA.disc.face z) =
        Finset.univ.filter (fun d => M.face d = M.face z) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact CD.face z hFB w
    rw [hfil]
    exact τ.ω_face (M.face z)
  have hF : ∀ F : CA.disc.Face,
      ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d = 0 := by
    intro F
    by_cases hFB : F = CD.B
    · subst hFB
      calc ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = CD.B), τ.ω d
          = ∑ F, ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d :=
            (Finset.sum_eq_single CD.B (fun F _ hF => hne F hF)
              (fun h => absurd (Finset.mem_univ _) h)).symm
        _ = ∑ d, τ.ω d := Finset.sum_fiberwise _ _ _
        _ = 0 := htot
    · exact hne F hFB
  exact hsph.exists_vertexPotential₂ τ.ω (fun d => τ.ω_α d) hF
include CD in
theorem cls_eq_of_locPos {τ : M.TorusCoords} {P : CA.disc.Vertex → ℤ × ℤ}
    (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d)) {X Y : Finset D}
    (hX : M.IsFamily X) (hY : M.IsFamily Y) (hXp : CA.LocPos X) (hYp : CA.LocPos Y)
    (hXs : ∀ d, CA.Split d → ∃ e ∈ X, M.vert e = M.vert d)
    (hYs : ∀ d, CA.Split d → ∃ e ∈ Y, M.vert e = M.vert d) : τ.cls X = τ.cls Y := by
  have hcls : ∀ Z : Finset D, τ.cls Z = ∑ x, (((Z.filter fun d => CA.disc.head d = x).card : ℤ) -
      (Z.filter fun d => CA.disc.vert d = x).card) • P x := by
    intro Z
    unfold TorusCoords.cls
    rw [Finset.sum_congr rfl fun d _ => hP d, Finset.sum_sub_distrib,
      sum_comp_eq_card_smul Z CA.disc.head P, sum_comp_eq_card_smul Z CA.disc.vert P,
      ← Finset.sum_sub_distrib]
    simp only [sub_smul]
  rw [hcls X, hcls Y]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  obtain ⟨d0, rfl⟩ := CA.disc.vert_surjective x
  by_cases hs : CA.Split d0
  ·
    obtain ⟨e, he, hev⟩ := hXs d0 hs
    obtain ⟨e', he', he'v⟩ := hYs d0 hs
    have hes : CA.Split e := (CA.split_iff_of_vert_eq hev).2 hs
    have he's : CA.Split e' := (CA.split_iff_of_vert_eq he'v).2 hs
    have hee' : CA.disc.vert e = CA.disc.vert e' :=
      CD.high_eq hes (hXp.1 e he hes) (hYp.1 e' he' he's) (hev.trans he'v.symm)
    obtain ⟨f, hf, hfv⟩ := (hX.exists_head_iff (M.vert d0)).2 ⟨e, he, hev⟩
    obtain ⟨f', hf', hf'v⟩ := (hY.exists_head_iff (M.vert d0)).2 ⟨e', he', he'v⟩
    have hfv' : M.vert (M.α f) = M.vert d0 := hfv
    have hf'v' : M.vert (M.α f') = M.vert d0 := hf'v
    have hfs : CA.Split (M.α f) := (CA.split_iff_of_vert_eq hfv').2 hs
    have hf's : CA.Split (M.α f') := (CA.split_iff_of_vert_eq hf'v').2 hs
    have hff' : CA.disc.head f = CA.disc.head f' :=
      CD.low_eq hfs (hXp.2 f hf hfs) (hYp.2 f' hf' hf's) (hfv'.trans hf'v'.symm)
    have cX1 := card_filter_eq_ite CA.disc.vert (CA.disc.vert d0) he
      (fun d hd hgd => hX.out_unique hd he ((CA.vert_eq_of_disc_vert_eq hgd).trans hev.symm))
    have cY1 := card_filter_eq_ite CA.disc.vert (CA.disc.vert d0) he'
      (fun d hd hgd => hY.out_unique hd he' ((CA.vert_eq_of_disc_vert_eq hgd).trans he'v.symm))
    have cX2 := card_filter_eq_ite CA.disc.head (CA.disc.vert d0) hf
      (fun d hd hgd => hX.in_unique hd hf
        ((CA.vert_eq_of_disc_vert_eq (d := M.α d) hgd).trans hfv.symm))
    have cY2 := card_filter_eq_ite CA.disc.head (CA.disc.vert d0) hf'
      (fun d hd hgd => hY.in_unique hd hf'
        ((CA.vert_eq_of_disc_vert_eq (d := M.α d) hgd).trans hf'v.symm))
    rw [cX1, cY1, cX2, cY2, hee', hff']
  ·
    have hiff : ∀ d, CA.disc.vert d = CA.disc.vert d0 ↔ M.vert d = M.vert d0 := fun d =>
      ⟨CA.vert_eq_of_disc_vert_eq, fun h => (CA.disc_vert_eq_of_not_split hs h.symm).symm⟩
    have hbal : ∀ Z : Finset D, M.IsFamily Z →
        ((Z.filter fun d => CA.disc.head d = CA.disc.vert d0).card : ℤ) -
          (Z.filter fun d => CA.disc.vert d = CA.disc.vert d0).card = 0 := by
      intro Z hZ
      have h1 : (Z.filter fun d => CA.disc.vert d = CA.disc.vert d0) =
          Z.filter fun d => M.vert d = M.vert d0 := Finset.filter_congr fun d _ => hiff d
      have h2 : (Z.filter fun d => CA.disc.head d = CA.disc.vert d0) =
          Z.filter fun d => M.head d = M.vert d0 := Finset.filter_congr fun d _ => hiff (M.α d)
      rw [h1, h2, hZ.in_eq_out, sub_self]
    rw [hbal X hX, hbal Y hY]
end CylDisc
end GNW.CMap
end

-- === MOD 83: GNW.TorusCylGlueDeltaArc ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylArc
variable (CA : CylArc S)
lemma innerFace_not_mem (hS : S.IsSimple) (i : Fin CA.m) {x : D}
    (hx : S.cut.face x = CA.arc.innerFace i) : ∀ j, M.face x ≠ S.face j := by
  intro j hj
  have hne := CA.simple.2.2.1 i
  have hholes := CA.holes
  simp only [VFCurve.hIn, VFCurve.hOut] at hholes
  rcases VFCurve.cut_face_of_mem hS hj with h | h <;> rw [hx] at h <;>
    rcases hholes with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne.2 (h.trans h2.symm)
  · exact hne.1 (h.trans h1.symm)
  · exact hne.1 (h.trans h1.symm)
  · exact hne.2 (h.trans h2.symm)
lemma head_sub_vert_φ {P : CA.disc.Vertex → ℤ × ℤ} (i : Fin CA.m) {x : D}
    (hx : S.cut.face x = CA.arc.innerFace i) :
    P (CA.disc.head x) - P (CA.disc.vert (S.cut.φ x)) =
      (if x = M.α (CA.arc.inC i.succ) then CA.delta P i.succ else 0) -
        (if x = M.α (CA.arc.outC i.castSucc) then CA.delta P i.castSucc else 0) := by
  have hne := CA.simple.2.2.1 i
  have hφ : S.cut.φ x = S.cut.σ (M.α x) := rfl
  have hhead : CA.disc.head x = CA.disc.vert (M.α x) := rfl
  by_cases h1 : ∃ k, M.α x = CA.arc.inC k
  · obtain ⟨k, hk⟩ := h1
    have hxk : x = M.α (CA.arc.inC k) := by rw [← hk, M.α_α']
    have hk' : k = i.succ := by
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · exfalso
        rw [hxk] at hx
        exact hne.1 (hx.symm.trans (VFArc.face_α_inC_zero CA.arc))
      · rw [hxk] at hx
        rw [CA.simple.2.1 ((VFArc.face_α_inC_succ CA.arc j).symm.trans hx)]
    subst hk'
    have hx2 : x ≠ M.α (CA.arc.outC i.castSucc) := by
      intro h
      apply VFArc.inC_ne_outC CA.simple i.succ i.castSucc
      rw [← hk, h, M.α_α']
    rw [if_pos hxk, if_neg hx2, sub_zero]
    have e2 : S.cut.φ x = CA.disc.σ (CA.arc.outC i.succ) := by
      rw [hφ, hk]
      exact (VFArc.cut_σ_outC CA.simple i.succ).symm
    rw [hhead, e2, CMap.vert_σ, hk]
    rfl
  by_cases h2 : ∃ k, M.α x = CA.arc.outC k
  · obtain ⟨k, hk⟩ := h2
    have hxk : x = M.α (CA.arc.outC k) := by rw [← hk, M.α_α']
    have hk' : k = i.castSucc := by
      rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · rw [hxk] at hx
        rw [CA.simple.2.1 ((VFArc.face_α_outC_castSucc CA.arc j).symm.trans hx)]
      · exfalso
        rw [hxk] at hx
        exact hne.2 (hx.symm.trans (VFArc.face_α_outC_last CA.arc))
    subst hk'
    have hx1 : x ≠ M.α (CA.arc.inC i.succ) := by
      intro h
      apply VFArc.inC_ne_outC CA.simple i.succ i.castSucc
      rw [← hk, h, M.α_α']
    rw [if_neg hx1, if_pos hxk]
    have e2 : S.cut.φ x = CA.disc.σ (CA.arc.inC i.castSucc) := by
      rw [hφ, hk]
      exact (VFArc.cut_σ_inC CA.simple i.castSucc).symm
    rw [hhead, e2, CMap.vert_σ, hk]
    unfold delta
    abel
  · push_neg at h1 h2
    have hx1 : x ≠ M.α (CA.arc.inC i.succ) := by
      intro h; exact h1 i.succ (by rw [h, M.α_α'])
    have hx2 : x ≠ M.α (CA.arc.outC i.castSucc) := by
      intro h; exact h2 i.castSucc (by rw [h, M.α_α'])
    rw [if_neg hx1, if_neg hx2, sub_zero, hhead, hφ,
      ← VFArc.cut_σ_of_ne (A := CA.arc) (fun k => ⟨h1 k, h2 k⟩)]
    change P (CA.disc.vert (M.α x)) - P (CA.disc.vert (CA.disc.σ (M.α x))) = 0
    rw [CMap.vert_σ, sub_self]
theorem delta_castSucc_eq_succ (hS : S.IsSimple) {τ : M.TorusCoords}
    {P : CA.disc.Vertex → ℤ × ℤ}
    (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d)) (i : Fin CA.m) :
    CA.delta P i.castSucc = CA.delta P i.succ := by
  have hd2face : S.cut.face (M.α (CA.arc.outC i.castSucc)) = CA.arc.innerFace i :=
    VFArc.face_α_outC_castSucc CA.arc i
  have hd1face : S.cut.face (M.α (CA.arc.inC i.succ)) = CA.arc.innerFace i :=
    VFArc.face_α_inC_succ CA.arc i
  have hz2 := CA.innerFace_not_mem hS i hd2face
  have hO : ∀ x, x ∈ Finset.univ.filter (fun d => M.face d = M.face (M.α (CA.arc.outC i.castSucc)))
      ↔ S.cut.face x = CA.arc.innerFace i := by
    intro x
    rw [Finset.mem_filter, ← hd2face]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro h; exact ((VFCurve.cut_face_eq_iff_of_not_mem hz2 x).2 h.symm).symm
    · intro h; exact ((VFCurve.cut_face_eq_iff_of_not_mem hz2 x).1 h.symm).symm
  have hω := τ.ω_face (M.face (M.α (CA.arc.outC i.castSucc)))
  have hb : ∑ x ∈ Finset.univ.filter (fun d => M.face d = M.face (M.α (CA.arc.outC i.castSucc))),
      P (CA.disc.vert (S.cut.φ x)) =
      ∑ x ∈ Finset.univ.filter (fun d => M.face d = M.face (M.α (CA.arc.outC i.castSucc))),
      P (CA.disc.vert x) := by
    refine Finset.sum_nbij' (fun x => S.cut.φ x) (fun x => S.cut.φ.symm x) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [hO] at ha ⊢
      rw [CMap.face_φ]; exact ha
    · intro a ha
      rw [hO] at ha ⊢
      rw [← CMap.face_φ, Equiv.apply_symm_apply]; exact ha
    · intro a _; exact Equiv.symm_apply_apply _ _
    · intro a _; exact Equiv.apply_symm_apply _ _
    · intro a _; rfl
  have hsum : ∑ x ∈ Finset.univ.filter (fun d => M.face d = M.face (M.α (CA.arc.outC i.castSucc))),
      (P (CA.disc.head x) - P (CA.disc.vert (S.cut.φ x))) = 0 := by
    rw [Finset.sum_sub_distrib, hb, ← Finset.sum_sub_distrib, ← hω]
    exact Finset.sum_congr rfl fun x _ => (hP x).symm
  rw [Finset.sum_congr rfl fun x hx => CA.head_sub_vert_φ (P := P) i ((hO x).1 hx),
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos ((hO _).2 hd1face), if_pos ((hO _).2 hd2face)] at hsum
  exact (sub_eq_zero.1 hsum).symm
theorem delta_eq (hS : S.IsSimple) {τ : M.TorusCoords} {P : CA.disc.Vertex → ℤ × ℤ}
    (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d)) (k : Fin (CA.m + 1)) :
    CA.delta P k = CA.delta P 0 := by
  induction k using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← CA.delta_castSucc_eq_succ hS hP i, ih]
end CylArc
end GNW.CMap
end

-- === MOD 84: GNW.TorusCylGlueDeltaCurve ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace VFCurve
lemma segDisp_eq_of_cut_invariant (hS : S.IsSimple) {τ : M.TorusCoords} {Q : D → ℤ × ℤ}
    (hQ : ∀ x, Q (S.cut.σ x) = Q x) (hω : ∀ d, τ.ω d = Q (M.α d) - Q d) (i : Fin (n + 1)) :
    τ.segDisp S i = Q (S.inC (i + 1)) - Q (S.inC i) := by
  unfold TorusCoords.segDisp
  set L := S.segLen i with hL
  set d0 := M.σ (S.outC i) with hd0
  have hLspec : (M.φ ^ L) d0 = M.σ (S.inC (i + 1)) := S.pow_segLen i
  have hLmin : ∀ t, t < L → (M.φ ^ t) d0 ≠ M.σ (S.inC (i + 1)) :=
    fun t ht => Nat.find_min (S.exists_segLen i) ht
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · exfalso
      have h' := hLspec
      rw [h, pow_zero, Perm.one_apply] at h'
      exact inC_ne_outC hS (i + 1) i (M.σ.injective h').symm
    · exact h
  have hface : ∀ t, M.face ((M.φ ^ t) d0) = S.face i := fun t =>
    (M.face_eq_iff _ _).2 (Perm.sameCycle_pow_left.2 (Perm.SameCycle.refl _ _))
  have hnc : ∀ t, t + 1 < L → ∀ j,
      M.α ((M.φ ^ t) d0) ≠ S.inC j ∧ M.α ((M.φ ^ t) d0) ≠ S.outC j := by
    intro t ht j
    have hstep : (M.φ ^ (t + 1)) d0 = M.σ (M.α ((M.φ ^ t) d0)) := by
      rw [pow_succ', Perm.mul_apply, φ_apply]
    have hf := hface (t + 1)
    rw [hstep] at hf
    constructor
    · intro hj
      rw [hj] at hstep hf
      have hj' : S.face (j - 1) = S.face i := by
        rw [← hf]
        show M.cornerFace (S.outC (j - 1)) = M.cornerFace (S.inC j)
        rw [S.same_face (j - 1), sub_add_cancel]
      have hji : j = i + 1 := by rw [← hS.2 hj', sub_add_cancel]
      rw [hji] at hstep
      exact hLmin (t + 1) ht hstep
    · intro hj
      rw [hj] at hstep hf
      have hji : j = i := hS.2 hf
      rw [hji] at hstep
      have hstep' : (M.φ ^ (t + 1)) d0 = d0 := hstep
      apply hLmin (L - (t + 1)) (by omega)
      rw [← hLspec]
      conv_rhs => rw [show L = (L - (t + 1)) + (t + 1) by omega, pow_add, Perm.mul_apply, hstep']
  have hend : M.α ((M.φ ^ (L - 1)) d0) = S.inC (i + 1) := by
    apply M.σ.injective
    have h' := hLspec
    rw [show L = (L - 1) + 1 by omega, pow_succ', Perm.mul_apply, φ_apply] at h'
    exact h'
  have hstepQ : ∀ t, t + 1 < L → Q ((M.φ ^ (t + 1)) d0) = Q (M.α ((M.φ ^ t) d0)) := by
    intro t ht
    rw [pow_succ', Perm.mul_apply, φ_apply, ← cut_σ_of_ne (S := S) (hnc t ht), hQ]
  have h0Q : Q d0 = Q (S.inC i) := by
    rw [hd0, ← cut_σ_inC hS i, hQ]
  let g : ℕ → ℤ × ℤ := fun t => if t = 0 then Q (S.inC i) else Q (M.α ((M.φ ^ (t - 1)) d0))
  have hg1 : ∀ t, g (t + 1) = Q (M.α ((M.φ ^ t) d0)) := fun t => by simp [g]
  have hg0 : ∀ t, t < L → g t = Q ((M.φ ^ t) d0) := by
    intro t ht
    rcases t with _ | t
    · simp [g, h0Q]
    · rw [hg1, hstepQ t ht]
  have hterm : ∀ t ∈ Finset.range L, τ.ω ((M.φ ^ t) d0) = g (t + 1) - g t := by
    intro t ht
    rw [hω, hg1, hg0 t (Finset.mem_range.1 ht)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub, show L = (L - 1) + 1 by omega, hg1, hend]
  simp [g]
end VFCurve
namespace CylArc
variable (CA : CylArc S)
lemma disc_potential_cut_σ {P : CA.disc.Vertex → ℤ × ℤ} (h0 : ∀ k, CA.delta P k = 0) (x : D) :
    P (CA.disc.vert (S.cut.σ x)) = P (CA.disc.vert x) := by
  by_cases hx : ∃ k, x = CA.arc.inC k ∨ x = CA.arc.outC k
  · obtain ⟨k, rfl | rfl⟩ := hx
    · rw [← VFArc.cut_σ_outC CA.simple k, CMap.vert_σ]
      have h := h0 k
      unfold delta at h
      exact (sub_eq_zero.1 h).symm
    · rw [← VFArc.cut_σ_inC CA.simple k, CMap.vert_σ]
      have h := h0 k
      unfold delta at h
      exact sub_eq_zero.1 h
  · push_neg at hx
    rw [← VFArc.cut_σ_of_ne (A := CA.arc) hx, CMap.vert_σ]
theorem curveCls_eq_zero_of_delta (hS : S.IsSimple) {τ : M.TorusCoords}
    {P : CA.disc.Vertex → ℤ × ℤ} (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d))
    (h0 : ∀ k, CA.delta P k = 0) : τ.curveCls S = 0 := by
  have hQ : ∀ x, P (CA.disc.vert (S.cut.σ x)) = P (CA.disc.vert x) :=
    CA.disc_potential_cut_σ h0
  have hω : ∀ d, τ.ω d = P (CA.disc.vert (M.α d)) - P (CA.disc.vert d) := fun d => hP d
  unfold TorusCoords.curveCls
  rw [Finset.sum_congr rfl (fun i _ =>
      VFCurve.segDisp_eq_of_cut_invariant (Q := fun x => P (CA.disc.vert x)) hS hQ hω i),
    Finset.sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun i => rfl)
end CylArc
end GNW.CMap
end

-- === MOD 85: GNW.TorusCylGlueDelta ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
include CD in
theorem cls_ne_zero_of_avoid (hS : S.IsSimple) {τ : M.TorusCoords} (hY : τ.curveCls S ≠ 0)
    {P : CA.disc.Vertex → ℤ × ℤ} (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d))
    {C : Finset D} (hC : M.IsFamily C) (hCp : CA.LocPos C)
    (havoid : ∀ d ∈ C, ∀ i, M.vert d ≠ S.vertex i) (hsplit : ∃ d ∈ C, CA.Split d) :
    τ.cls C ≠ 0 := by
  classical
  set δ0 := CA.delta P 0
  have hδ : ∀ k, CA.delta P k = δ0 := fun k => CA.delta_eq hS hP k
  have hδ0 : δ0 ≠ 0 := by
    intro h0
    exact hY (CA.curveCls_eq_zero_of_delta hS hP (fun k => (hδ k).trans h0))
  have hsum1 : τ.cls C = ∑ d ∈ C, (P (CA.disc.head d) - P (CA.disc.vert d)) := by
    unfold TorusCoords.cls
    exact Finset.sum_congr rfl fun d _ => hP d
  have hnext : ∑ d ∈ C, P (CA.disc.vert d) = ∑ d ∈ C, P (CA.disc.vert (M.famNext C d)) := by
    symm
    refine Finset.sum_bij (fun d _ => M.famNext C d) (fun d hd => hC.famNext_mem hd)
      (fun d₁ h₁ d₂ h₂ h => hC.famNext_inj h₁ h₂ h) (fun b hb => ?_) (fun d _ => rfl)
    obtain ⟨a, ha, hab⟩ := (hC.exists_head_iff (M.vert b)).2 ⟨b, hb, rfl⟩
    exact ⟨a, ha, hC.famNext_eq_of ha hb hab.symm⟩
  have hterm : ∀ d ∈ C, P (CA.disc.head d) - P (CA.disc.vert (M.famNext C d)) =
      if CA.Split (M.α d) then δ0 else 0 := by
    intro d hd
    have he := hC.famNext_mem hd
    have hev : M.vert (M.famNext C d) = M.vert (M.α d) := hC.vert_famNext hd
    by_cases hs : CA.Split (M.α d)
    · simp only [hs, ↓reduceIte]
      have hnS : ∀ i, M.vert (M.α d) ≠ S.vertex i := fun i hi => havoid _ he i (hev.trans hi)
      obtain ⟨k, hk⟩ : ∃ k, S.cut.vert (M.α d) = CA.arc.vertex k := by
        rcases hs with ⟨i, hi⟩ | h
        · exact absurd hi (hnS i)
        · exact h
      have hdk : M.vert (M.α d) = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) hk
      have hkS : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i := fun i hi => hnS i (hdk.trans hi)
      have h1 : CA.disc.vert (M.α d) = CA.disc.vert (CA.arc.inC k) :=
        CD.low_eq hs (hCp.2 d hd hs) (CA.low_inC k hkS) hdk
      have hse : CA.Split (M.famNext C d) := (CA.split_iff_of_vert_eq hev).2 hs
      have h2 : CA.disc.vert (M.famNext C d) = CA.disc.vert (CA.arc.outC k) :=
        CD.high_eq hse (hCp.1 _ he hse) (CA.high_outC k hkS)
          (hev.trans (hdk.trans (CA.vert_inC_eq_vert_outC k)))
      have h1' : CA.disc.head d = CA.disc.vert (CA.arc.inC k) := h1
      rw [h1', h2]
      exact hδ k
    · simp only [hs, ↓reduceIte]
      have : CA.disc.head d = CA.disc.vert (M.famNext C d) :=
        CA.disc_vert_eq_of_not_split hs hev.symm
      rw [this, sub_self]
  have hcls : τ.cls C = ∑ d ∈ C, (if CA.Split (M.α d) then δ0 else 0) := by
    rw [hsum1, Finset.sum_sub_distrib, hnext, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hterm
  obtain ⟨d0, hd0, hs0⟩ := hsplit
  obtain ⟨d, hd, hdv⟩ := (hC.exists_head_iff (M.vert d0)).2 ⟨d0, hd0, rfl⟩
  have hsd : CA.Split (M.α d) :=
    (CA.split_iff_of_vert_eq (show M.vert d0 = M.vert (M.α d) from hdv.symm)).1 hs0
  rw [hcls, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero]
  intro h
  rcases smul_eq_zero.1 h with h | h
  · have h' := Finset.card_eq_zero.1 h
    rw [Finset.filter_eq_empty_iff] at h'
    exact h' hd hsd
  · exact hδ0 h
end CylDisc
end GNW.CMap
end

-- === MOD 86: GNW.TorusCylGlueCross ===
section
open Equiv Function
namespace GNW
lemma det_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) (y : ℤ × ℤ) :
    det (∑ i ∈ s, f i) y = ∑ i ∈ s, det (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [det_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, det_add_left, ih]
lemma det_eq_zero_of_ne_zero {x y z : ℤ × ℤ} (hx : x ≠ 0) (hy : det x y = 0) (hz : det x z = 0) :
    det y z = 0 := by
  by_contra h
  apply hx
  have h1 : det y z * x.1 = 0 := by
    unfold det at hy hz ⊢
    linear_combination y.1 * hz - z.1 * hy
  have h2 : det y z * x.2 = 0 := by
    unfold det at hy hz ⊢
    linear_combination y.2 * hz - z.2 * hy
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_left h) ((mul_eq_zero.1 h2).resolve_left h)
lemma eq_or_eq_neg_of_det_eq_zero {x y : ℤ × ℤ} (hx : Lattice.Primitive x)
    (hy : Lattice.Primitive y) (h : det x y = 0) : x = y ∨ x = -y := by
  obtain ⟨t, rfl⟩ := Lattice.eq_smul_of_det_eq_zero hy h
  have h1 : Int.gcd (t * y.1) (t * y.2) = 1 := hx
  have hy' : Int.gcd y.1 y.2 = 1 := hy
  rw [Int.gcd_mul_left, hy', mul_one] at h1
  rcases Int.natAbs_eq_iff.1 h1 with ht | ht
  · left
    rw [ht]
    simp
  · right
    rw [ht]
    simp
lemma eq_of_nsmul_eq_nsmul {x a : ℤ × ℤ} (hx : Lattice.Primitive x) (ha : Lattice.Primitive a)
    {r k : ℕ} (hr : 0 < r) (hk : 0 < k) (h : r • x = k • a) : r = k ∧ x = a := by
  have hc1 : (r : ℤ) * x.1 = (k : ℤ) * a.1 := by
    have := congrArg Prod.fst h
    simpa [Prod.smul_fst, nsmul_eq_mul] using this
  have hc2 : (r : ℤ) * x.2 = (k : ℤ) * a.2 := by
    have := congrArg Prod.snd h
    simpa [Prod.smul_snd, nsmul_eq_mul] using this
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have hdet : det x a = 0 := by
    have e : (r : ℤ) * det x a = 0 := by
      unfold det
      linear_combination a.2 * hc1 - a.1 * hc2
    exact (mul_eq_zero.1 e).resolve_left hr'
  have ha0 := ha.ne_zero
  rcases eq_or_eq_neg_of_det_eq_zero hx ha hdet with hxa | hxa
  · subst hxa
    refine ⟨?_, rfl⟩
    by_contra hne
    have hrk : ((r : ℤ) - k) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
    apply ha0
    exact Prod.ext
      ((mul_eq_zero.1 (show ((r : ℤ) - k) * x.1 = 0 by linear_combination hc1)).resolve_left hrk)
      ((mul_eq_zero.1 (show ((r : ℤ) - k) * x.2 = 0 by linear_combination hc2)).resolve_left hrk)
  · subst hxa
    exfalso
    simp only [Prod.fst_neg, Prod.snd_neg] at hc1 hc2
    have hrk : ((r : ℤ) + k) ≠ 0 := by positivity
    apply ha0
    exact Prod.ext
      ((mul_eq_zero.1 (show ((r : ℤ) + k) * a.1 = 0 by linear_combination -hc1)).resolve_left hrk)
      ((mul_eq_zero.1 (show ((r : ℤ) + k) * a.2 = 0 by linear_combination -hc2)).resolve_left hrk)
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
theorem CylArc.det_cls_curveCls_of_locPos (CA : CylArc S) {τ : M.TorusCoords} (hτ : τ.IsGood)
    {C : Finset D} (hC : M.IsFamily C) (hCp : CA.LocPos C) :
    0 ≤ det (τ.cls C) (τ.curveCls S) ∧
      (det (τ.cls C) (τ.curveCls S) = 0 → ∀ d ∈ C, ∀ i, M.vert d ≠ S.vertex i) := by
  classical
  have hcr := hτ.1 n S C hC.balanced
  have hsec : ∀ i, ∑ d ∈ S.sector i, M.flow C d = (((S.sector i).filter (· ∈ C)).card : ℤ) := by
    intro i
    have h0 : (S.sector i).filter (fun d => M.α d ∈ C) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd hαd
      have hv : M.vert d = S.vertex i := VFCurve.mem_sector_vert hd
      have hs : CA.Split (M.α (M.α d)) := by
        rw [M.α_α']
        exact Or.inl ⟨i, hv⟩
      have hL := hCp.2 (M.α d) hαd hs
      rw [M.α_α'] at hL
      exact hL.1 i hv hd
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole]
    rw [h0]
    simp
  have hcross : S.crossing C = ∑ i, (((S.sector i).filter (· ∈ C)).card : ℤ) := by
    unfold VFCurve.crossing
    exact Finset.sum_congr rfl fun i _ => hsec i
  rw [← hcr, hcross]
  refine ⟨Finset.sum_nonneg (fun i _ => by positivity), fun h0 d hd i hdi => ?_⟩
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i
    (Finset.mem_univ _)
  have hH := hCp.1 d hd (Or.inl ⟨i, hdi⟩)
  have hmem : d ∈ (S.sector i).filter (· ∈ C) := Finset.mem_filter.2 ⟨hH.1 i hdi, hd⟩
  have : 0 < ((S.sector i).filter (· ∈ C)).card := Finset.card_pos.2 ⟨d, hmem⟩
  omega
end CMap
end GNW
end

-- === MOD 87: GNW.TorusCylGlue ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
theorem glue {τ : M.TorusCoords} (hM : M.IsTorus) (hMs : M.IsSimple) (hS : S.IsSimple)
    (hZ : S.cut.IsSphere) (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {a : ℤ × ℤ} (ha : a ≠ 0) (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (F : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))) (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hspan : (CD.K hMs hZ).Spans F) :
    ∃ A' : Finset D, M.IsFamily A' ∧ (∀ v : M.Vertex, ∃ d ∈ A', M.vert d = v) ∧
      τ.cls A' = τ.cls A ∧ (M.famCycles A').card = (M.famCycles A).card ∧
      ∀ C ∈ M.famCycles A', τ.cls C = a := by
  classical
  obtain ⟨A', hA', hcov, hA'p, hA'split⟩ := CD.exists_family hMs hS hZ F hF hspan
  obtain ⟨P, hP⟩ := CD.exists_potential hZ τ
  have hApos := CA.locPos_of_tight hτ hA hSN hpos
  have hAs := CA.covers_split_of_tight hτ hA hSN hpos
  have hcls : τ.cls A' = τ.cls A :=
    CD.cls_eq_of_locPos hP hA' hA hA'p hApos (fun d _ => hcov (M.vert d)) hAs
  have hdetA : det (τ.cls A') (τ.curveCls S) = (n : ℤ) + 1 := by
    rw [hcls, ← hSN]
    push_cast
    ring
  have hY : τ.curveCls S ≠ 0 := by
    intro h
    rw [h, det_zero_right] at hdetA
    omega
  have hcyc' : ∀ C ∈ M.famCycles A', M.IsCyc C ∧ M.IsFamily C ∧ CA.LocPos C := fun C hC =>
    ⟨(hA'.mem_famCycles hC).1, (hA'.mem_famCycles hC).1.1, hA'p.mono (hA'.mem_famCycles hC).2⟩
  have hsum : det (τ.cls A') (τ.curveCls S) =
      ∑ C ∈ M.famCycles A', det (τ.cls C) (τ.curveCls S) := by
    rw [TorusCoords.cls_eq_sum_famCycles hA', det_sum_left]
  obtain ⟨C0, hC0, hC0pos⟩ : ∃ C0 ∈ M.famCycles A', 0 < det (τ.cls C0) (τ.curveCls S) := by
    by_contra h
    push_neg at h
    have : ∑ C ∈ M.famCycles A', det (τ.cls C) (τ.curveCls S) ≤ 0 := Finset.sum_nonpos h
    omega
  have hposC : ∀ C ∈ M.famCycles A', 0 < det (τ.cls C) (τ.curveCls S) := by
    intro C hC
    obtain ⟨-, hCF, hCp⟩ := hcyc' C hC
    obtain ⟨h0, hav⟩ := CA.det_cls_curveCls_of_locPos hτ hCF hCp
    rcases h0.lt_or_eq with h | h
    · exact h
    exfalso
    have hne := CD.cls_ne_zero_of_avoid hS hY hP hCF hCp (hav h.symm) (hA'split C hC)
    have hCC0 : C ≠ C0 := by
      rintro rfl
      omega
    have hdisj := TorusCoords.det_cls_eq_zero_of_disjoint hτ hCF (hcyc' C0 hC0).2.1
      (hA'.famCycles_vertex_disjoint hC hC0 hCC0)
    have h3 := det_eq_zero_of_ne_zero hne h.symm hdisj
    have h4 : det (τ.cls C0) (τ.curveCls S) = 0 := by
      unfold det at h3 ⊢
      linear_combination -h3
    omega
  have hprim : ∀ C ∈ M.famCycles A', Lattice.Primitive (τ.cls C) := by
    intro C hC
    rcases TorusCoords.cls_cyc_primitive hτ (hcyc' C hC).1 with h | h
    · have := hposC C hC
      rw [h, det_zero_left] at this
      omega
    · exact h
  have hall : ∀ C ∈ M.famCycles A', τ.cls C = τ.cls C0 := by
    intro C hC
    have hdet : det (τ.cls C) (τ.cls C0) = 0 := by
      by_cases hCC0 : C = C0
      · rw [hCC0, det_self]
      · exact TorusCoords.det_cls_eq_zero_of_disjoint hτ (hcyc' C hC).2.1 (hcyc' C0 hC0).2.1
          (hA'.famCycles_vertex_disjoint hC hC0 hCC0)
    rcases eq_or_eq_neg_of_det_eq_zero (hprim C hC) (hprim C0 hC0) hdet with h | h
    · exact h
    · exfalso
      have := hposC C hC
      rw [h, det_neg_left] at this
      omega
  have hA'sum : τ.cls A' = (M.famCycles A').card • τ.cls C0 := by
    rw [TorusCoords.cls_eq_sum_famCycles hA', Finset.sum_congr rfl hall, Finset.sum_const]
  have hAsum : τ.cls A = (M.famCycles A).card • a := by
    rw [TorusCoords.cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcyc, Finset.sum_const]
  have hAne : (M.famCycles A).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.card_empty, zero_smul] at hAsum
    rw [hcls, hAsum, det_zero_left] at hdetA
    omega
  obtain ⟨C1, hC1⟩ := hAne
  have haprim : Lattice.Primitive a := by
    rcases TorusCoords.cls_cyc_primitive hτ (hA.mem_famCycles hC1).1 with h | h
    · exact absurd ((hcyc C1 hC1).symm.trans h) ha
    · rwa [hcyc C1 hC1] at h
  have hcard0 : 0 < (M.famCycles A').card := Finset.card_pos.2 ⟨C0, hC0⟩
  have hcard1 : 0 < (M.famCycles A).card := Finset.card_pos.2 ⟨C1, hC1⟩
  obtain ⟨hrk, hba⟩ := eq_of_nsmul_eq_nsmul (hprim C0 hC0) haprim hcard0 hcard1
    (hA'sum.symm.trans (hcls.trans hAsum))
  exact ⟨A', hA', hcov, hcls, hrk, fun C hC => (hall C hC).trans hba⟩
end CylDisc
end GNW.CMap
end

-- === MOD 156: GNW.TorusTightDefs ===
section
open Equiv Function
namespace GNW
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D]
lemma tdet_sub_left (x y z : ℤ × ℤ) : det (x - y) z = det x z - det y z := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
section RowNext
variable (M : CMap D)
public noncomputable def rowNext (A : Finset D) (d : D) : D :=
  open Classical in
  if h : ∃ e ∈ A, M.vert e = M.head d then Classical.choose h else d
public noncomputable def rowPrev (A : Finset D) (d : D) : D :=
  open Classical in
  if h : ∃ e ∈ A, M.head e = M.vert d then Classical.choose h else d
public noncomputable def orb (A : Finset D) (d : D) : Finset D :=
  open Classical in
  A.filter fun e => ∃ k : ℕ, (M.rowNext A)^[k] d = e
end RowNext
namespace IsFamily
variable {M : CMap D} {A : Finset D} (hA : M.IsFamily A)
include hA
lemma rowNext_spec {d : D} (hd : d ∈ A) : M.rowNext A d ∈ A ∧ M.vert (M.rowNext A d) = M.head d := by
  have h : ∃ e ∈ A, M.vert e = M.head d := (hA.exists_head_iff (M.head d)).1 ⟨d, hd, rfl⟩
  unfold rowNext
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h
lemma rowPrev_spec {d : D} (hd : d ∈ A) : M.rowPrev A d ∈ A ∧ M.head (M.rowPrev A d) = M.vert d := by
  have h : ∃ e ∈ A, M.head e = M.vert d := (hA.exists_head_iff (M.vert d)).2 ⟨d, hd, rfl⟩
  unfold rowPrev
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h
lemma rowNext_mem {d : D} (hd : d ∈ A) : M.rowNext A d ∈ A := (hA.rowNext_spec hd).1
lemma vert_rowNext {d : D} (hd : d ∈ A) : M.vert (M.rowNext A d) = M.head d :=
  (hA.rowNext_spec hd).2
lemma rowPrev_mem {d : D} (hd : d ∈ A) : M.rowPrev A d ∈ A := (hA.rowPrev_spec hd).1
lemma head_rowPrev {d : D} (hd : d ∈ A) : M.head (M.rowPrev A d) = M.vert d :=
  (hA.rowPrev_spec hd).2
lemma rowNext_rowPrev {d : D} (hd : d ∈ A) : M.rowNext A (M.rowPrev A d) = d :=
  hA.out_unique (hA.rowNext_mem (hA.rowPrev_mem hd)) hd
    (by rw [hA.vert_rowNext (hA.rowPrev_mem hd), hA.head_rowPrev hd])
lemma rowPrev_rowNext {d : D} (hd : d ∈ A) : M.rowPrev A (M.rowNext A d) = d :=
  hA.in_unique (hA.rowPrev_mem (hA.rowNext_mem hd)) hd
    (by rw [hA.head_rowPrev (hA.rowNext_mem hd), hA.vert_rowNext hd])
lemma eq_rowPrev {d e : D} (hd : d ∈ A) (he : e ∈ A) (h : M.head e = M.vert d) :
    e = M.rowPrev A d :=
  hA.in_unique he (hA.rowPrev_mem hd) (by rw [h, hA.head_rowPrev hd])
lemma eq_rowNext {d e : D} (hd : d ∈ A) (he : e ∈ A) (h : M.vert e = M.head d) :
    e = M.rowNext A d :=
  hA.out_unique he (hA.rowNext_mem hd) (by rw [h, hA.vert_rowNext hd])
lemma vIn_vert {d : D} (hd : d ∈ A) : M.vIn A (M.vert d) = Sum.inl (M.rowPrev A d) := by
  rw [← hA.head_rowPrev hd]
  exact hA.vIn_head (hA.rowPrev_mem hd)
end IsFamily
namespace VFCurve
variable {M : CMap D} {n : ℕ} (S : M.VFCurve n)
lemma tsum_inC_succ {A : Type*} [AddCommMonoid A] (g : D → A) :
    ∑ i, g (S.inC (i + 1)) = ∑ i, g (S.inC i) :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) (fun i => g (S.inC i))
end VFCurve
namespace TorusCoords
variable {M : CMap D} (τ : M.TorusCoords) {n : ℕ}
theorem curveCls_eq_sumG (S : M.VFCurve n) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) :
    τ.curveCls S = ∑ i, (G (M.σ (S.inC (i + 1))) - G (M.σ (S.outC i))) := by
  unfold curveCls segDisp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← S.pow_segLen i, potential_pow hG]
  abel
theorem curveCls_eq_sumG' (S : M.VFCurve n) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) :
    τ.curveCls S = ∑ i, (G (M.σ (S.inC i)) - G (M.σ (S.outC i))) := by
  rw [τ.curveCls_eq_sumG S hG, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    S.tsum_inC_succ (fun d => G (M.σ d))]
public structure TightSetup (τ : M.TorusCoords) where
  A : Finset D
  hA : M.IsFamily A
  Y : ℤ × ℤ
  p : ℤ × ℤ
  hp : Lattice.Primitive p
  hpY : 0 < det p Y
  hcyc : ∀ d ∈ A, ∑ e ∈ M.orb A d, τ.ω e = p
  hN : 0 < det (τ.cls A) Y
  G : D → ℤ × ℤ
  hG : ∀ d, G (M.φ d) = G d + τ.ω d
  P : M.Node → ℤ
  hP : ∀ a : M.Arc, M.IsArc A a → P a.src ≤ P a.tgt + det (M.arcCls τ.ω a) Y
  H : D × ℤ × ℤ → ℤ
  H_σ : ∀ (d : D) (z : ℤ × ℤ), H (M.σ d, z) = H (d, z) + M.flow A (M.σ d)
  H_face : ∀ (d : D) (z : ℤ × ℤ) (d' : D) (z' : ℤ × ℤ), M.face (M.σ d) = M.face (M.σ d') →
    z - G (M.σ d) = z' - G (M.σ d') → H (d, z) = H (d', z')
  H_shift : ∀ (d : D) (z w : ℤ × ℤ), H (d, z + w) = H (d, z) + det (τ.cls A) w
  hsurj : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y
namespace TightSetup
variable {τ : M.TorusCoords} (T : τ.TightSetup)
public noncomputable def lo (q : D × ℤ × ℤ) : ℤ :=
  T.P (M.vIn T.A (M.vert q.1)) + det (q.2 - M.nodeVolt τ.ω (M.vIn T.A (M.vert q.1))) T.Y
public noncomputable def hi (q : D × ℤ × ℤ) : ℤ := T.P (M.vOut T.A (M.vert q.1)) + det q.2 T.Y
public def lev (o : D) (z : ℤ × ℤ) : ℤ := T.H (M.σ.symm o, z)
public def IsX (o : D) (z : ℤ × ℤ) : Prop := o ∈ T.A ∧ T.lo (o, z) ≤ 0 ∧ 0 < T.hi (o, z)
public def g (q : D × ℤ × ℤ) : Prop := 0 < T.lo q ∨ 0 < T.lo (τ.cover.α q)
lemma lo_σ (d : D) (z : ℤ × ℤ) : T.lo (M.σ d, z) = T.lo (d, z) := by
  simp [lo]
lemma hi_σ (d : D) (z : ℤ × ℤ) : T.hi (M.σ d, z) = T.hi (d, z) := by
  simp [hi]
lemma lo_of_vert {d d' : D} (h : M.vert d = M.vert d') (z : ℤ × ℤ) :
    T.lo (d, z) = T.lo (d', z) := by
  simp [lo, h]
lemma hi_of_vert {d d' : D} (h : M.vert d = M.vert d') (z : ℤ × ℤ) :
    T.hi (d, z) = T.hi (d', z) := by
  simp [hi, h]
lemma lo_shift (d : D) (z w : ℤ × ℤ) : T.lo (d, z + w) = T.lo (d, z) + det w T.Y := by
  simp only [lo]
  rw [show z + w - M.nodeVolt τ.ω (M.vIn T.A (M.vert d)) =
    (z - M.nodeVolt τ.ω (M.vIn T.A (M.vert d))) + w by abel, det_add_left]
  ring
lemma hi_shift (d : D) (z w : ℤ × ℤ) : T.hi (d, z + w) = T.hi (d, z) + det w T.Y := by
  simp only [hi, det_add_left]
  ring
lemma lo_shiftY (d : D) (z : ℤ × ℤ) : T.lo (d, z + T.Y) = T.lo (d, z) := by
  rw [lo_shift, det_self, add_zero]
lemma hi_shiftY (d : D) (z : ℤ × ℤ) : T.hi (d, z + T.Y) = T.hi (d, z) := by
  rw [hi_shift, det_self, add_zero]
lemma lo_le_hi (q : D × ℤ × ℤ) : T.lo q ≤ T.hi q := by
  have h := T.hP ⟨M.vIn T.A (M.vert q.1), none, M.vOut T.A (M.vert q.1)⟩
    (Or.inl ⟨M.vert q.1, rfl⟩)
  simp only [arcCls, labVolt, add_zero] at h
  simp only [lo, hi]
  rw [tdet_sub_left]
  linarith
lemma lo_le_hi_α (q : D × ℤ × ℤ) : T.lo q ≤ T.hi (τ.cover.α q) := by
  have h := T.hP ⟨M.vIn T.A (M.vert q.1), some q.1, M.vOut T.A (M.head q.1)⟩
    (Or.inr ⟨q.1, rfl⟩)
  simp only [arcCls, labVolt] at h
  simp only [lo, hi, cover_α_apply]
  have e : M.vert (M.α q.1) = M.head q.1 := rfl
  rw [e, tdet_sub_left, det_add_left]
  rw [det_add_left] at h
  linarith
lemma lo_le_hi_α' (q : D × ℤ × ℤ) : T.lo (τ.cover.α q) ≤ T.hi q := by
  have h := T.lo_le_hi_α (τ.cover.α q)
  rwa [τ.cover.α_α] at h
lemma lev_shift (o : D) (z w : ℤ × ℤ) : T.lev o (z + w) = T.lev o z + det (τ.cls T.A) w :=
  T.H_shift _ _ _
lemma hi_of_mem {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.hi (o, z) = T.P (Sum.inl o) + det z T.Y := by
  simp only [hi]
  rw [T.hA.vOut_vert ho]
lemma lo_of_mem {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.lo (o, z) = T.P (Sum.inl (M.rowPrev T.A o)) + det (z - τ.ω (M.rowPrev T.A o)) T.Y := by
  simp only [lo]
  rw [T.hA.vIn_vert ho]
  rfl
lemma isX_shiftY {o : D} {z : ℤ × ℤ} : T.IsX o (z + T.Y) ↔ T.IsX o z := by
  simp only [IsX, lo_shiftY, hi_shiftY]
end TightSetup
end TorusCoords
end CMap
end GNW
end

-- === MOD 166: GNW.TorusMirror ===
section
open Equiv Function
namespace GNW
namespace TorusMirrorAux
lemma perm_apply_inv {X : Type*} (f : Perm X) (x : X) : f (f⁻¹ x) = x := f.apply_symm_apply x
lemma perm_inv_apply {X : Type*} (f : Perm X) (x : X) : f⁻¹ (f x) = x := f.symm_apply_apply x
lemma sameCycle_const {X : Type*} {π : Perm X} {v : X → ℤ} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hv]
    exact ih
  | pred i ih =>
    have hinv : ∀ y, v (π⁻¹ y) = v y := fun y => by
      rw [← hv (π⁻¹ y), perm_apply_inv]
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih
lemma choose_congr {X : Sort*} {P Q : X → Prop} (hPQ : P = Q) (h1 : ∃ x, P x) (h2 : ∃ x, Q x) :
    Classical.choose h1 = Classical.choose h2 := by
  subst hPQ
  rfl
@[simp] lemma lmirror_mirror (x : ℤ × ℤ) : Lattice.mirror (Lattice.mirror x) = x := by
  simp [Lattice.mirror_apply]
lemma det_lmirror (x y : ℤ × ℤ) : det (Lattice.mirror x) (Lattice.mirror y) = -det x y := by
  simp only [det, Lattice.mirror_apply]; ring
lemma lmirror_ne_zero {x : ℤ × ℤ} (hx : x ≠ 0) : Lattice.mirror x ≠ 0 := by
  intro h
  apply hx
  rw [← lmirror_mirror x, h, map_zero]
lemma α_inv_apply {D : Type*} (M : CMap D) (d : D) : M.α⁻¹ d = M.α d := M.α_symm_apply d
end TorusMirrorAux
open TorusMirrorAux
namespace CMap
variable {D : Type*} (M : CMap D)
public def reverse : CMap D where
  σ := M.σ⁻¹
  α := M.α
  α_α := M.α_α
  α_ne := M.α_ne
@[simp] lemma reverse_σ : M.reverse.σ = M.σ⁻¹ := rfl
@[simp] lemma reverse_α : M.reverse.α = M.α := rfl
lemma reverse_reverse : M.reverse.reverse = M := by
  cases M
  simp [reverse]
lemma reverse_φ : M.reverse.φ = M.α * M.φ⁻¹ * M.α⁻¹ := by
  ext d
  simp only [reverse_σ, reverse_α, Perm.mul_apply, φ, mul_inv_rev, α_inv_apply, α_α']
public def vertEquiv : M.Vertex ≃ M.reverse.Vertex :=
  Quotient.congr (Equiv.refl D) fun a b => by
    show M.σ.SameCycle a b ↔ M.σ⁻¹.SameCycle a b
    exact Perm.sameCycle_inv.symm
@[simp] lemma vertEquiv_vert (d : D) : M.vertEquiv (M.vert d) = M.reverse.vert d := rfl
lemma reverse_vert (d : D) : M.reverse.vert d = M.vertEquiv (M.vert d) := rfl
lemma reverse_head (d : D) : M.reverse.head d = M.vertEquiv (M.head d) := rfl
lemma reverse_vert_eq_iff (d e : D) :
    M.reverse.vert d = M.reverse.vert e ↔ M.vert d = M.vert e := by
  rw [reverse_vert, reverse_vert, Equiv.apply_eq_iff_eq]
lemma reverse_vert_eq_iff' (d : D) (v : M.reverse.Vertex) :
    M.reverse.vert d = v ↔ M.vert d = M.vertEquiv.symm v := by
  rw [reverse_vert]
  exact M.vertEquiv.eq_symm_apply.symm
lemma reverse_head_eq_iff' (d : D) (v : M.reverse.Vertex) :
    M.reverse.head d = v ↔ M.head d = M.vertEquiv.symm v :=
  M.reverse_vert_eq_iff' (M.α d) v
public def faceEquiv : M.reverse.Face ≃ M.Face :=
  Quotient.congr M.α fun a b => by
    show M.reverse.φ.SameCycle a b ↔ M.φ.SameCycle (M.α a) (M.α b)
    rw [reverse_φ, Perm.sameCycle_conj, Perm.sameCycle_inv, α_inv_apply, α_inv_apply]
@[simp] lemma faceEquiv_face (c : D) : M.faceEquiv (M.reverse.face c) = M.face (M.α c) := rfl
lemma faceEquiv_face' (c : D) : M.faceEquiv (M.reverse.face c) = M.cornerFace c :=
  (M.cornerFace_eq c).symm
lemma faceEquiv_cornerFace (c : D) :
    M.faceEquiv (M.reverse.cornerFace c) = M.cornerFace (M.σ⁻¹ c) :=
  M.faceEquiv_face' (M.σ⁻¹ c)
lemma faceEquiv_cornerFace_σ (c : D) :
    M.faceEquiv (M.reverse.cornerFace (M.σ c)) = M.cornerFace c := by
  rw [faceEquiv_cornerFace, perm_inv_apply]
lemma reverse_numV : M.reverse.numV = M.numV := Nat.card_congr M.vertEquiv.symm
lemma reverse_numE : M.reverse.numE = M.numE := rfl
lemma reverse_numF : M.reverse.numF = M.numF := Nat.card_congr M.faceEquiv
lemma reverse_euler : M.reverse.euler = M.euler := by
  unfold euler
  rw [reverse_numV, reverse_numE, reverse_numF]
variable {M} in
lemma Connected.reverse [Finite D] (h : M.Connected) : M.reverse.Connected := by
  have hstep : ∀ x : D, Relation.ReflTransGen
      (fun x y => y = M.reverse.σ x ∨ y = M.reverse.α x) x (M.σ x) := by
    intro x
    have hs : (M.σ⁻¹).SameCycle x (M.σ x) :=
      Perm.sameCycle_inv.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [← hk]
    clear hk
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      refine ih.tail (Or.inl ?_)
      rw [pow_succ', Perm.mul_apply]
      rfl
  unfold Connected at h ⊢
  intro d e
  induction h d e with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    rcases hbc with rfl | rfl
    · exact ih.trans (hstep _)
    · exact ih.tail (Or.inr rfl)
lemma reverse_connected_iff [Finite D] : M.reverse.Connected ↔ M.Connected := by
  constructor
  · intro h
    have := h.reverse
    rwa [reverse_reverse] at this
  · exact Connected.reverse
lemma reverse_isTorus_iff [Finite D] : M.reverse.IsTorus ↔ M.IsTorus := by
  unfold IsTorus
  rw [reverse_connected_iff, reverse_euler]
section Finite
variable {M} [Fintype D] [DecidableEq D]
lemma reverse_filter_vert (A : Finset D) (v : M.reverse.Vertex) :
    (A.filter fun d => M.reverse.vert d = v) = A.filter fun d => M.vert d = M.vertEquiv.symm v :=
  Finset.filter_congr fun d _ => M.reverse_vert_eq_iff' d v
lemma reverse_filter_head (A : Finset D) (v : M.reverse.Vertex) :
    (A.filter fun d => M.reverse.head d = v) = A.filter fun d => M.head d = M.vertEquiv.symm v :=
  Finset.filter_congr fun d _ => M.reverse_head_eq_iff' d v
lemma reverse_isFamily_iff (A : Finset D) : M.reverse.IsFamily A ↔ M.IsFamily A := by
  constructor
  · intro h
    refine ⟨fun v => ?_, fun v => ?_, h.α_not_mem⟩
    · have := h.out_le (M.vertEquiv v)
      rwa [reverse_filter_vert, Equiv.symm_apply_apply] at this
    · have := h.in_eq_out (M.vertEquiv v)
      rwa [reverse_filter_vert, reverse_filter_head, Equiv.symm_apply_apply] at this
  · intro h
    refine ⟨fun v => ?_, fun v => ?_, h.α_not_mem⟩
    · rw [reverse_filter_vert]
      exact h.out_le _
    · rw [reverse_filter_vert, reverse_filter_head]
      exact h.in_eq_out _
lemma reverse_balanced_iff (C : Finset D) : M.reverse.Balanced C ↔ M.Balanced C := by
  constructor
  · intro h v
    have := h (M.vertEquiv v)
    rwa [reverse_filter_vert, reverse_filter_head, Equiv.symm_apply_apply] at this
  · intro h v
    rw [reverse_filter_vert, reverse_filter_head]
    exact h _
@[simp] lemma reverse_flow (C : Finset D) : M.reverse.flow C = M.flow C := rfl
@[simp] lemma reverse_flowN (n : D → ℤ) : M.reverse.flowN n = M.flowN n := rfl
lemma reverse_famNext (A : Finset D) : M.reverse.famNext A = M.famNext A := by
  funext d
  have hiff : (∃ e ∈ A, M.reverse.vert e = M.reverse.head d) ↔ (∃ e ∈ A, M.vert e = M.head d) :=
    exists_congr fun e => and_congr_right' (M.reverse_vert_eq_iff e (M.α d))
  unfold famNext
  by_cases h : ∃ e ∈ A, M.vert e = M.head d
  · rw [dif_pos (hiff.2 h), dif_pos h]
    refine choose_congr ?_ _ _
    funext e
    exact propext (and_congr_right' (M.reverse_vert_eq_iff e (M.α d)))
  · rw [dif_neg (mt hiff.1 h), dif_neg h]
lemma reverse_famCycle (A : Finset D) : M.reverse.famCycle A = M.famCycle A := by
  funext d
  unfold famCycle
  rw [reverse_famNext]
lemma reverse_famCycles (A : Finset D) : M.reverse.famCycles A = M.famCycles A := by
  unfold famCycles
  rw [reverse_famCycle]
lemma reverse_isCyc_iff (C : Finset D) : M.reverse.IsCyc C ↔ M.IsCyc C := by
  unfold IsCyc
  rw [reverse_isFamily_iff, reverse_famCycles]
namespace VFCurve
variable {n : ℕ}
public def reverse (S : M.VFCurve n) : M.reverse.VFCurve n where
  inC i := M.σ (S.inC i)
  outC i := M.σ (S.outC i)
  same_vertex i := by
    show (M.σ⁻¹).SameCycle (M.σ (S.inC i)) (M.σ (S.outC i))
    rw [Perm.sameCycle_inv, Perm.sameCycle_apply_left, Perm.sameCycle_apply_right]
    exact S.same_vertex i
  ne i h := S.ne i (M.σ.injective h)
  same_face i := by
    show M.reverse.cornerFace (M.σ (S.outC i)) = M.reverse.cornerFace (M.σ (S.inC (i + 1)))
    apply M.faceEquiv.injective
    rw [faceEquiv_cornerFace_σ, faceEquiv_cornerFace_σ]
    exact S.same_face i
@[simp] lemma reverse_inC (S : M.VFCurve n) (i : Fin (n + 1)) : S.reverse.inC i = M.σ (S.inC i) :=
  rfl
@[simp] lemma reverse_outC (S : M.VFCurve n) (i : Fin (n + 1)) :
    S.reverse.outC i = M.σ (S.outC i) := rfl
public def ofReverse (S : M.reverse.VFCurve n) : M.VFCurve n where
  inC i := M.σ⁻¹ (S.inC i)
  outC i := M.σ⁻¹ (S.outC i)
  same_vertex i := by
    show M.σ.SameCycle (M.σ⁻¹ (S.inC i)) (M.σ⁻¹ (S.outC i))
    rw [← Perm.sameCycle_inv, Perm.sameCycle_apply_left, Perm.sameCycle_apply_right]
    exact S.same_vertex i
  ne i h := S.ne i ((M.σ⁻¹).injective h)
  same_face i := by
    show M.cornerFace (M.σ⁻¹ (S.outC i)) = M.cornerFace (M.σ⁻¹ (S.inC (i + 1)))
    rw [← faceEquiv_cornerFace, ← faceEquiv_cornerFace, S.same_face i]
lemma reverse_ofReverse (S : M.reverse.VFCurve n) : (ofReverse S).reverse = S := by
  cases S
  simp only [reverse, ofReverse, perm_apply_inv]
lemma ofReverse_reverse (S : M.VFCurve n) : ofReverse S.reverse = S := by
  cases S
  simp only [reverse, ofReverse, perm_inv_apply]
lemma exists_reverse (S : M.reverse.VFCurve n) : ∃ S₀ : M.VFCurve n, S₀.reverse = S :=
  ⟨ofReverse S, reverse_ofReverse S⟩
lemma reverse_injective : Injective (reverse : M.VFCurve n → M.reverse.VFCurve n) := by
  intro S S' h
  rw [← ofReverse_reverse S, h, ofReverse_reverse]
lemma reverse_vertex (S : M.VFCurve n) (i : Fin (n + 1)) :
    S.reverse.vertex i = M.vertEquiv (S.vertex i) := by
  show M.reverse.vert (M.σ (S.inC i)) = M.reverse.vert (S.inC i)
  rw [reverse_vert_eq_iff, vert_σ]
lemma faceEquiv_reverse_face (S : M.VFCurve n) (i : Fin (n + 1)) :
    M.faceEquiv (S.reverse.face i) = S.face i :=
  M.faceEquiv_cornerFace_σ (S.outC i)
lemma reverse_isSimple_iff (S : M.VFCurve n) : S.reverse.IsSimple ↔ S.IsSimple := by
  have hv : S.reverse.vertex = M.vertEquiv ∘ S.vertex := funext S.reverse_vertex
  have hf : S.reverse.face = M.faceEquiv.symm ∘ S.face := funext fun i =>
    M.faceEquiv.eq_symm_apply.2 (S.faceEquiv_reverse_face i)
  unfold IsSimple
  rw [hv, hf, Equiv.comp_injective, Equiv.comp_injective]
lemma reverse_crossing (S : M.VFCurve n) {C : Finset D} (hC : M.Balanced C) :
    S.reverse.crossing C = -S.crossing C := by
  have hm : M.BalancedN (ind C) := (M.balanced_iff_balancedN C).1 hC
  obtain ⟨Q, hQ⟩ := M.exists_sigmaPotential hm
  obtain ⟨Q', hQ'def⟩ : ∃ Q' : D → ℤ, ∀ e, Q' e = -Q e + M.flowN (ind C) e :=
    ⟨_, fun _ => rfl⟩
  have hQ' : ∀ c, Q' (M.reverse.σ c) = Q' c + M.flowN (ind C) (M.reverse.σ c) := by
    intro c
    have := hQ (M.σ⁻¹ c)
    rw [perm_apply_inv] at this
    rw [hQ'def, hQ'def, reverse_σ]
    linarith
  rw [S.reverse.crossing_eq_crossingN C, S.crossing_eq_crossingN C, reverse_flow, M.flow_eq_flowN,
    S.reverse.crossingN_eq_radSum hQ', S.crossingN_eq_radSum hQ]
  unfold radSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reverse_outC, reverse_inC, hQ'def, hQ'def, hQ, hQ]
  ring
end VFCurve
namespace TorusCoords
variable (τ : M.TorusCoords)
public def mirror : M.reverse.TorusCoords where
  ω d := Lattice.mirror (τ.ω d)
  ω_α d := by
    show Lattice.mirror (τ.ω (M.α d)) = -Lattice.mirror (τ.ω d)
    rw [τ.ω_α, map_neg]
  ω_face F := by
    show ∑ d ∈ Finset.univ.filter (fun d => M.reverse.face d = F), Lattice.mirror (τ.ω d) = 0
    have h1 : (Finset.univ.filter fun d => M.reverse.face d = F) =
        Finset.univ.filter fun d => M.face (M.α d) = M.faceEquiv F := by
      apply Finset.filter_congr
      intro d _
      rw [← faceEquiv_face, Equiv.apply_eq_iff_eq]
    have h2 : ∑ d ∈ Finset.univ.filter (fun d => M.face (M.α d) = M.faceEquiv F), τ.ω d =
        -∑ e ∈ Finset.univ.filter (fun e => M.face e = M.faceEquiv F), τ.ω e := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_nbij' (fun d => M.α d) (fun e => M.α e)
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        exact hd
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, α_α'] at he ⊢
        exact he
      · intro d _
        exact M.α_α' d
      · intro e _
        exact M.α_α' e
      · intro d _
        simp [τ.ω_α]
    rw [h1, ← map_sum, h2, τ.ω_face, neg_zero, map_zero]
@[simp] lemma mirror_ω (d : D) : τ.mirror.ω d = Lattice.mirror (τ.ω d) := rfl
lemma mirror_cls (C : Finset D) : τ.mirror.cls C = Lattice.mirror (τ.cls C) := by
  unfold cls
  rw [map_sum]
  rfl
lemma mirror_pairN (m : D → ℤ) : τ.mirror.pairN m = Lattice.mirror (τ.pairN m) := by
  unfold pairN
  rw [map_sum]
  simp only [mirror_ω, map_zsmul]
lemma mirror_curveCls {n : ℕ} (S : M.VFCurve n) :
    τ.mirror.curveCls S.reverse = Lattice.mirror (τ.curveCls S) := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨G', hG'def⟩ : ∃ G' : D → ℤ × ℤ, ∀ e, G' e = Lattice.mirror (G (M.σ e)) :=
    ⟨_, fun _ => rfl⟩
  have hG' : ∀ d, G' (M.reverse.φ d) = G' d + τ.mirror.ω d := by
    intro d
    have h1 := hG (M.α d)
    rw [φ_apply, α_α', τ.ω_α] at h1
    rw [hG'def, hG'def, φ_apply, reverse_σ, reverse_α, perm_apply_inv, mirror_ω, ← map_add,
      h1]
    congr 1
    abel
  rw [τ.mirror.curveCls_eq_radSum S.reverse hG', τ.curveCls_eq_radSum S hG]
  unfold VFCurve.radSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [VFCurve.reverse_outC, VFCurve.reverse_inC, reverse_σ, perm_inv_apply, hG'def,
    map_sub, map_neg]
lemma cover_cornerFace_mirror (d : D) (z : ℤ × ℤ) :
    τ.cover.cornerFace (M.reverse.φ d, Lattice.mirror (z + τ.mirror.ω d)) =
      τ.cover.cornerFace (d, Lattice.mirror z) := by
  unfold cornerFace
  simp only [cover_σ_apply, φ_apply, reverse_σ, reverse_α, perm_apply_inv, map_add, mirror_ω,
    lmirror_mirror]
  rw [← τ.cover.face_φ (M.α d, Lattice.mirror z + τ.ω d)]
  congr 1
  simp [τ.ω_α]
variable {τ}
theorem IsGood.mirror (hτ : τ.IsGood) : τ.mirror.IsGood := by
  refine ⟨?_, ?_, ?_⟩
  · intro n S' C hC
    obtain ⟨S, rfl⟩ := VFCurve.exists_reverse S'
    have hC' : M.Balanced C := (reverse_balanced_iff C).1 hC
    rw [S.reverse_crossing hC', hτ.1 n S C hC', mirror_cls, mirror_curveCls, det_lmirror]
  · intro Y hY
    obtain ⟨n, S, hS⟩ := hτ.2.1 (Lattice.mirror Y) (lmirror_ne_zero hY)
    exact ⟨n, S.reverse, by rw [mirror_curveCls, hS, lmirror_mirror]⟩
  · intro C hC
    have hC' : M.Balanced C := (reverse_balanced_iff C).1 hC
    obtain ⟨h, h1, h2⟩ := hτ.2.2 C hC'
    obtain ⟨v, hvdef⟩ : ∃ v : D × ℤ × ℤ → ℤ,
        ∀ q, v q = -h (τ.cover.cornerFace (q.1, Lattice.mirror q.2)) := ⟨_, fun _ => rfl⟩
    have hv : ∀ q, v (τ.mirror.cover.φ q) = v q := by
      rintro ⟨d, z⟩
      simp only [hvdef, cover_φ_apply]
      rw [τ.cover_cornerFace_mirror d z]
    let h' : τ.mirror.cover.Face → ℤ :=
      Quotient.lift v (fun q q' hqq => sameCycle_const hv hqq)
    refine ⟨h', ?_, ?_⟩
    · rintro ⟨c, z⟩
      show v (τ.mirror.cover.σ (M.reverse.σ c, z)) =
        v (τ.mirror.cover.σ (c, z)) + M.reverse.flow C (M.reverse.σ c)
      simp only [hvdef, cover_σ_apply, reverse_flow, reverse_σ]
      have := h1 (M.σ⁻¹ (M.σ⁻¹ c), Lattice.mirror z)
      simp only [perm_apply_inv] at this
      linarith
    · intro F w
      induction F using Quotient.inductionOn with
      | h q =>
        rcases q with ⟨d, z⟩
        show v (shift w (d, z)) = v (d, z) + det (τ.mirror.cls C) w
        simp only [hvdef, shift_apply, mirror_cls, map_add]
        have := h2 (τ.cover.cornerFace (d, Lattice.mirror z)) (Lattice.mirror w)
        have e : τ.shiftFace (Lattice.mirror w) (τ.cover.cornerFace (d, Lattice.mirror z)) =
            τ.cover.cornerFace (d, Lattice.mirror z + Lattice.mirror w) := rfl
        rw [e] at this
        rw [this]
        simp only [det, Lattice.mirror_apply]
        ring
variable (τ)
lemma mirror_isParFamily_iff (A : Finset D) : τ.mirror.IsParFamily A ↔ τ.IsParFamily A := by
  unfold IsParFamily
  rw [reverse_isFamily_iff, reverse_famCycles]
  simp only [mirror_cls, EmbeddingLike.apply_eq_iff_eq]
lemma famW_mirror : famW τ.mirror = (famW τ).image Lattice.mirror := by
  ext X
  simp only [famW, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    mirror_isParFamily_iff, mirror_cls]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨A, hA, rfl⟩
lemma sMax_famW_mirror (Δ : ℤ × ℤ) :
    Lattice.sMax (famW τ.mirror) (Lattice.mirror (-Δ)) = Lattice.sMax (famW τ) Δ := by
  rw [famW_mirror, Lattice.sMax_mirror]
end TorusCoords
end Finite
end CMap
end GNW
namespace SimpleGraph.RotationSystem
open GNW GNW.TorusMirrorAux
variable {V : Type*} {G : SimpleGraph V} (ρ : G.RotationSystem)
public def reverse : G.RotationSystem where
  σ := ρ.σ⁻¹
  fst_σ d := by
    have := ρ.fst_σ (ρ.σ⁻¹ d)
    rw [perm_apply_inv] at this
    exact this.symm
  sameCycle d e h := Perm.sameCycle_inv.2 (ρ.sameCycle d e h)
lemma reverse_toCMap : ρ.reverse.toCMap = ρ.toCMap.reverse := rfl
lemma reverse_numFaces : ρ.reverse.numFaces = ρ.numFaces := by
  unfold numFaces
  rw [reverse_toCMap, GNW.CMap.reverse_numF]
lemma reverse_euler : ρ.reverse.euler = ρ.euler := by
  unfold euler
  rw [reverse_numFaces]
end SimpleGraph.RotationSystem
end

-- === MOD 169: GNW.TorusTightVertexPf ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
private lemma tv_vert_pow (n : ℕ) (c : D) : M.vert ((M.σ ^ n) c) = M.vert c := by
  induction n with
  | zero => rw [pow_zero, Perm.one_apply]
  | succ n ih => rw [pow_succ', Perm.mul_apply, M.vert_σ, ih]
private lemma tv_r_ne {o : D} (ho : o ∈ T.A) : M.α (M.rowPrev T.A o) ≠ o := by
  intro h
  apply T.hA.α_not_mem _ (T.hA.rowPrev_mem ho)
  rw [h]; exact ho
private lemma tv_vert_r {o : D} (ho : o ∈ T.A) : M.vert (M.α (M.rowPrev T.A o)) = M.vert o :=
  T.hA.head_rowPrev ho
private lemma tv_flow_o {o : D} (ho : o ∈ T.A) : M.flow T.A o = 1 := by
  simp [CMap.flow, ho, T.hA.α_not_mem o ho]
private lemma tv_flow_r {o : D} (ho : o ∈ T.A) : M.flow T.A (M.α (M.rowPrev T.A o)) = -1 := by
  have hiA := T.hA.rowPrev_mem ho
  simp [CMap.flow, hiA, T.hA.α_not_mem _ hiA]
private lemma tv_flow_zero {o c : D} (ho : o ∈ T.A) (hc : M.vert c = M.vert o) (h1 : c ≠ o)
    (h2 : c ≠ M.α (M.rowPrev T.A o)) : M.flow T.A c = 0 := by
  have n1 : c ∉ T.A := fun h => h1 (T.hA.out_unique h ho hc)
  have n2 : M.α c ∉ T.A := by
    intro h
    apply h2
    have e : M.α c = M.rowPrev T.A o := T.hA.eq_rowPrev ho h (by
      show M.vert (M.α (M.α c)) = M.vert o
      rw [M.α_α']; exact hc)
    rw [← e, M.α_α']
  simp [CMap.flow, n1, n2]
theorem vertex_struct_pf {o : D} (ho : o ∈ T.A) : ∃ m L : ℕ, 0 < m ∧ m < L ∧
    (M.σ ^ L) o = o ∧ (M.σ ^ m) o = M.α (M.rowPrev T.A o) ∧
    (∀ i j, i < L → j < L → (M.σ ^ i) o = (M.σ ^ j) o → i = j) ∧
    (∀ c, M.vert c = M.vert o → ∃ j < L, (M.σ ^ j) o = c) ∧
    (∀ j, j < L → ∀ z, T.H ((M.σ ^ j) o, z) = if j < m then T.lev o z + 1 else T.lev o z) := by
  classical
  have hex : ∃ n, 0 < n ∧ (M.σ ^ n) o = o :=
    ⟨orderOf M.σ, orderOf_pos M.σ, by rw [pow_orderOf_eq_one, Perm.one_apply]⟩
  obtain ⟨L, hL, hLmin⟩ : ∃ L, (0 < L ∧ (M.σ ^ L) o = o) ∧
      ∀ n, 0 < n → n < L → (M.σ ^ n) o ≠ o :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n hn hnL h => Nat.find_min hex hnL ⟨hn, h⟩⟩
  have hinj : ∀ i j, i < L → j < L → (M.σ ^ i) o = (M.σ ^ j) o → i = j := by
    have aux : ∀ i j, i < j → j < L → (M.σ ^ i) o = (M.σ ^ j) o → False := by
      intro i j hij hj h
      apply hLmin (j - i) (by omega) (by omega)
      apply (M.σ ^ i).injective
      rw [← Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega, h]
    intro i j hi hj h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (aux i j hij hj h).elim
    · exact hij
    · exact (aux j i hij hi h.symm).elim
  have hpow : ∀ k, (M.σ ^ (L * k)) o = o := by
    intro k
    induction k with
    | zero => rw [Nat.mul_zero, pow_zero, Perm.one_apply]
    | succ k ih => rw [show L * (k + 1) = L * k + L by ring, pow_add, Perm.mul_apply, hL.2, ih]
  have hcov : ∀ c, M.vert c = M.vert o → ∃ j < L, (M.σ ^ j) o = c := by
    intro c hc
    obtain ⟨n, hn⟩ := ((M.vert_eq_iff o c).1 hc.symm).exists_nat_pow_eq
    refine ⟨n % L, Nat.mod_lt _ hL.1, ?_⟩
    rw [← hn]
    conv_rhs => rw [← Nat.mod_add_div n L]
    rw [pow_add, Perm.mul_apply, hpow]
  obtain ⟨m, hmL, hm⟩ := hcov _ (tv_vert_r T ho)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      apply tv_r_ne T ho
      rw [← hm, h, pow_zero, Perm.one_apply]
    · exact h
  have hH0 : ∀ z, T.H (o, z) = T.lev o z + 1 := by
    intro z
    have e := T.H_σ (M.σ.symm o) z
    rw [Equiv.apply_symm_apply, tv_flow_o T ho] at e
    exact e
  have hH : ∀ j, j < L → ∀ z, T.H ((M.σ ^ j) o, z) =
      if j < m then T.lev o z + 1 else T.lev o z := by
    intro j
    induction j with
    | zero =>
      intro _ z
      rw [if_pos hm0, pow_zero, Perm.one_apply, hH0]
    | succ j ih =>
      intro hj z
      have e : T.H ((M.σ ^ (j + 1)) o, z) =
          T.H ((M.σ ^ j) o, z) + M.flow T.A ((M.σ ^ (j + 1)) o) := by
        rw [pow_succ', Perm.mul_apply]; exact T.H_σ _ z
      rw [e, ih (by omega) z]
      have hne : (M.σ ^ (j + 1)) o ≠ o := hLmin (j + 1) (by omega) hj
      by_cases hjm : j + 1 = m
      · have hr : (M.σ ^ (j + 1)) o = M.α (M.rowPrev T.A o) := by rw [hjm, hm]
        rw [hr, tv_flow_r T ho, if_pos (by omega : j < m), if_neg (by omega : ¬ (j + 1 < m))]
        ring
      · have hnr : (M.σ ^ (j + 1)) o ≠ M.α (M.rowPrev T.A o) := by
          intro h
          apply hjm
          rw [← hm] at h
          exact hinj _ _ hj hmL h
        rw [tv_flow_zero T ho (tv_vert_pow _ _) hne hnr, add_zero]
        by_cases h1 : j + 1 < m
        · rw [if_pos (by omega : j < m), if_pos h1]
        · rw [if_neg (by omega : ¬ j < m), if_neg h1]
  exact ⟨m, L, hm0, hmL, hL.2, hm, hinj, hcov, hH⟩
theorem H_step_pf {c c' : D} (h : M.vert c = M.vert c') (z : ℤ × ℤ) :
    T.H (c', z) ≤ T.H (c, z) + 1 ∧
    (T.H (c', z) = T.H (c, z) + 1 → ∃ o ∈ T.A, M.vert o = M.vert c ∧ T.H (c, z) = T.lev o z) := by
  by_cases hex : ∃ o ∈ T.A, M.vert o = M.vert c
  · obtain ⟨o, ho, hoc⟩ := hex
    obtain ⟨m, L, -, -, -, -, -, hcov, hH⟩ := T.vertex_struct_pf ho
    have key : ∀ d, M.vert d = M.vert o →
        T.H (d, z) = T.lev o z ∨ T.H (d, z) = T.lev o z + 1 := by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := hcov d hd
      rw [hH j hj z]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have k1 := key c hoc.symm
    have k2 := key c' (h.symm.trans hoc.symm)
    refine ⟨by omega, fun he => ⟨o, ho, hoc, by omega⟩⟩
  · push_neg at hex
    have hflow : ∀ e, M.vert e = M.vert c → M.flow T.A e = 0 := by
      intro e he
      have n1 : e ∉ T.A := fun h' => hex e h' he
      have n2 : M.α e ∉ T.A := by
        intro h'
        obtain ⟨d, hd, hdv⟩ := (T.hA.exists_head_iff (M.vert c)).1 ⟨M.α e, h', by
          show M.vert (M.α (M.α e)) = M.vert c
          rw [M.α_α']; exact he⟩
        exact hex d hd hdv
      simp [CMap.flow, n1, n2]
    have hconst : ∀ n : ℕ, T.H ((M.σ ^ n) c, z) = T.H (c, z) := by
      intro n
      induction n with
      | zero => rw [pow_zero, Perm.one_apply]
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, T.H_σ, ih,
          hflow (M.σ ((M.σ ^ n) c)) (by rw [M.vert_σ, tv_vert_pow]), add_zero]
    obtain ⟨n, hn⟩ := ((M.vert_eq_iff c c').1 h).exists_nat_pow_eq
    rw [← hn, hconst n]
    exact ⟨by omega, fun h' => by exfalso; omega⟩
theorem lev_rowNext_pf {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.lev (M.rowNext T.A o) (z + τ.ω o) = T.lev o z := by
  have ho'' := T.hA.rowNext_mem ho
  obtain ⟨m, L, -, hmL, -, hm, -, -, hH⟩ := T.vertex_struct_pf ho''
  rw [T.hA.rowPrev_rowNext ho] at hm
  have h1 := hH m hmL (z + τ.ω o)
  rw [if_neg (lt_irrefl m), hm] at h1
  rw [← h1]
  show T.H (M.α o, z + τ.ω o) = T.H (M.σ.symm o, z)
  apply T.H_face
  · rw [Equiv.apply_symm_apply]
    exact M.face_φ o
  · rw [Equiv.apply_symm_apply]
    have hg : T.G (M.σ (M.α o)) = T.G o + τ.ω o := T.hG o
    rw [hg]
    abel
theorem not_g_of_hi_pf {q : D × ℤ × ℤ} (h : T.hi q ≤ 0) : ¬ T.g q := by
  unfold g
  rintro (h1 | h1)
  · linarith [T.lo_le_hi q]
  · linarith [T.lo_le_hi_α' q]
theorem g_of_lo_pf {q : D × ℤ × ℤ} (h : 0 < T.lo q) : T.g q := Or.inl h
theorem g_α_pf (q : D × ℤ × ℤ) : T.g (τ.cover.α q) ↔ T.g q := by
  unfold g
  rw [τ.cover.α_α]
  exact Or.comm
theorem g_out_pf {o : D} {z : ℤ × ℤ} (hx : T.IsX o z) : T.g (o, z) := by
  obtain ⟨ho, -, hhi⟩ := hx
  have e : T.lo (M.α o, z + τ.ω o) = T.P (Sum.inl o) + det z T.Y := by
    show T.P (M.vIn T.A (M.head o)) +
        det (z + τ.ω o - M.nodeVolt τ.ω (M.vIn T.A (M.head o))) T.Y = _
    rw [T.hA.vIn_head ho]
    show T.P (Sum.inl o) + det (z + τ.ω o - τ.ω o) T.Y = _
    rw [add_sub_cancel_right]
  refine Or.inr ?_
  show 0 < T.lo (M.α o, z + τ.ω o)
  rw [e, ← T.hi_of_mem ho]
  exact hhi
theorem not_g_in_pf {o : D} {z : ℤ × ℤ} (hx : T.IsX o z) : ¬ T.g (M.α (M.rowPrev T.A o), z) := by
  obtain ⟨ho, hlo, -⟩ := hx
  have hiA := T.hA.rowPrev_mem ho
  have e1 : T.lo (M.α (M.rowPrev T.A o), z) = T.lo (o, z) :=
    T.lo_of_vert (tv_vert_r T ho) z
  have e2 : τ.cover.α (M.α (M.rowPrev T.A o), z) =
      (M.rowPrev T.A o, z - τ.ω (M.rowPrev T.A o)) := by
    simp only [cover_α_apply, CMap.α_α', τ.ω_α, sub_eq_add_neg]
  have h2 := T.lo_le_hi (M.rowPrev T.A o, z - τ.ω (M.rowPrev T.A o))
  rw [T.hi_of_mem hiA] at h2
  have hlo' := hlo
  rw [T.lo_of_mem ho] at hlo'
  unfold g
  rw [e1, e2]
  rintro (h | h) <;> linarith
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 170: GNW.TorusTightVertex ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
theorem vertex_struct {o : D} (ho : o ∈ T.A) : ∃ m L : ℕ, 0 < m ∧ m < L ∧
    (M.σ ^ L) o = o ∧ (M.σ ^ m) o = M.α (M.rowPrev T.A o) ∧
    (∀ i j, i < L → j < L → (M.σ ^ i) o = (M.σ ^ j) o → i = j) ∧
    (∀ c, M.vert c = M.vert o → ∃ j < L, (M.σ ^ j) o = c) ∧
    (∀ j, j < L → ∀ z, T.H ((M.σ ^ j) o, z) = if j < m then T.lev o z + 1 else T.lev o z) :=
  T.vertex_struct_pf ho
theorem H_step {c c' : D} (h : M.vert c = M.vert c') (z : ℤ × ℤ) :
    T.H (c', z) ≤ T.H (c, z) + 1 ∧
    (T.H (c', z) = T.H (c, z) + 1 → ∃ o ∈ T.A, M.vert o = M.vert c ∧ T.H (c, z) = T.lev o z) :=
  T.H_step_pf h z
theorem lev_rowNext {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.lev (M.rowNext T.A o) (z + τ.ω o) = T.lev o z :=
  T.lev_rowNext_pf ho z
theorem not_g_of_hi {q : D × ℤ × ℤ} (h : T.hi q ≤ 0) : ¬ T.g q :=
  T.not_g_of_hi_pf h
theorem g_of_lo {q : D × ℤ × ℤ} (h : 0 < T.lo q) : T.g q :=
  T.g_of_lo_pf h
theorem g_α (q : D × ℤ × ℤ) : T.g (τ.cover.α q) ↔ T.g q :=
  T.g_α_pf q
theorem g_out {o : D} {z : ℤ × ℤ} (hx : T.IsX o z) : T.g (o, z) :=
  T.g_out_pf hx
theorem not_g_in {o : D} {z : ℤ × ℤ} (hx : T.IsX o z) : ¬ T.g (M.α (M.rowPrev T.A o), z) :=
  T.not_g_in_pf hx
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 171: GNW.TorusTightLiftPf ===
section
open Equiv Function
open Fin.NatCast
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
private lemma liftPf_ivt (a : ℕ → ℤ) (ha : ∀ k, a (k + 1) ≤ a k + 1) (u : ℤ) (h0 : a 0 ≤ u) :
    ∀ m, u < a m → ∃ k < m, a k = u ∧ a (k + 1) = a k + 1 := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro h
    by_cases hm : u < a m
    · obtain ⟨k, hk, h1, h2⟩ := ih hm
      exact ⟨k, by omega, h1, h2⟩
    · have := ha m
      exact ⟨m, by omega, by omega, by omega⟩
private lemma liftPf_det_smul (x y : ℤ × ℤ) (s : ℤ) : det x (s • y) = s * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem exists_lev_pf (v : ℤ) : ∃ o ∈ T.A, ∃ z : ℤ × ℤ, T.lev o z = v := by
  obtain ⟨n, S, hS⟩ := T.hsurj
  have hN : 0 < det (τ.cls T.A) T.Y := T.hN
  obtain ⟨inN, hinN⟩ : ∃ f : ℕ → D, ∀ k, f k = S.inC (k : Fin (n + 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨outN, houtN⟩ : ∃ f : ℕ → D, ∀ k, f k = S.outC (k : Fin (n + 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨z, hz⟩ : ∃ f : ℕ → ℤ × ℤ, ∀ k, f k = ∑ j ∈ Finset.range k,
      (T.G (M.σ (inN (j + 1))) - T.G (M.σ (outN j))) := ⟨_, fun _ => rfl⟩
  have hz0 : z 0 = 0 := by rw [hz]; simp
  have hzs : ∀ k, z (k + 1) = z k + (T.G (M.σ (inN (k + 1))) - T.G (M.σ (outN k))) := by
    intro k; rw [hz, hz, Finset.sum_range_succ]
  have hzY : z (n + 1) = T.Y := by
    rw [← hS, τ.curveCls_eq_sumG S T.hG, hz, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hinN, houtN, Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self]
  have hin0 : inN (n + 1) = inN 0 := by
    rw [hinN, hinN, Fin.natCast_self, Nat.cast_zero]
  have hvert : ∀ k, M.vert (inN k) = M.vert (outN k) := fun k => by
    rw [hinN, houtN]; exact (M.vert_eq_iff _ _).2 (S.same_vertex _)
  have hface : ∀ k, T.H (outN k, z k) = T.H (inN (k + 1), z (k + 1)) := by
    intro k
    apply T.H_face
    · have h := S.same_face (k : Fin (n + 1))
      rw [hinN, houtN, Nat.cast_succ]
      exact h
    · rw [hzs]; abel
  obtain ⟨a, ha⟩ : ∃ f : ℕ → ℤ, ∀ k, f k = T.H (inN k, z k) := ⟨_, fun _ => rfl⟩
  have hstep : ∀ k, a (k + 1) ≤ a k + 1 := by
    intro k
    rw [ha, ha, ← hface]
    exact (T.H_step (hvert k) (z k)).1
  have hrise : ∀ k, a (k + 1) = a k + 1 → ∃ o ∈ T.A, T.lev o (z k) = a k := by
    intro k hk
    rw [ha, ha, ← hface] at hk
    obtain ⟨o, ho, -, he⟩ := (T.H_step (hvert k) (z k)).2 hk
    exact ⟨o, ho, by rw [ha, he]⟩
  have hwrap : a (n + 1) = a 0 + det (τ.cls T.A) T.Y := by
    rw [ha, ha, hin0, hzY, hz0, ← T.H_shift, zero_add]
  have hall : ∀ u, a 0 ≤ u → u < a 0 + det (τ.cls T.A) T.Y →
      ∃ o ∈ T.A, ∃ w : ℤ × ℤ, T.lev o w = u := by
    intro u h0 h1
    obtain ⟨k, -, hk1, hk2⟩ := liftPf_ivt a hstep u h0 (n + 1) (by rw [hwrap]; exact h1)
    obtain ⟨o, ho, hl⟩ := hrise k hk2
    exact ⟨o, ho, z k, hl.trans hk1⟩
  have hr0 := Int.emod_nonneg (v - a 0) hN.ne'
  have hr1 := Int.emod_lt_of_pos (v - a 0) hN
  obtain ⟨o, ho, w, hw⟩ := hall (a 0 + (v - a 0) % det (τ.cls T.A) T.Y)
    (by linarith) (by linarith)
  refine ⟨o, ho, w + ((v - a 0) / det (τ.cls T.A) T.Y) • T.Y, ?_⟩
  rw [T.lev_shift, liftPf_det_smul, hw]
  have := Int.emod_def (v - a 0) (det (τ.cls T.A) T.Y)
  linear_combination this
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 172: GNW.TorusTightLift ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
theorem exists_lev (v : ℤ) : ∃ o ∈ T.A, ∃ z : ℤ × ℤ, T.lev o z = v :=
  T.exists_lev_pf v
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 173: GNW.TorusTightRowsPf ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
lemma rowsPf_iter_mem {d : D} (hd : d ∈ T.A) (j : ℕ) : (M.rowNext T.A)^[j] d ∈ T.A := by
  induction j with
  | zero => simpa using hd
  | succ j ih => rw [Function.iterate_succ_apply']; exact T.hA.rowNext_mem ih
lemma rowsPf_periodic {d : D} (hd : d ∈ T.A) : d ∈ periodicPts (M.rowNext T.A) := by
  let σA : Equiv.Perm {x // x ∈ T.A} :=
    { toFun := fun x => ⟨M.rowNext T.A x, T.hA.rowNext_mem x.2⟩
      invFun := fun x => ⟨M.rowPrev T.A x, T.hA.rowPrev_mem x.2⟩
      left_inv := fun x => Subtype.ext (T.hA.rowPrev_rowNext x.2)
      right_inv := fun x => Subtype.ext (T.hA.rowNext_rowPrev x.2) }
  have hpow : ∀ n : ℕ, ∀ x : {x // x ∈ T.A}, ((σA ^ n) x : D) = (M.rowNext T.A)^[n] x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]
      rfl
  refine ⟨orderOf σA, orderOf_pos σA, ?_⟩
  have h := hpow (orderOf σA) ⟨d, hd⟩
  rw [pow_orderOf_eq_one] at h
  exact h.symm
lemma rowsPf_L_pos {d : D} (hd : d ∈ T.A) : 0 < minimalPeriod (M.rowNext T.A) d :=
  minimalPeriod_pos_of_mem_periodicPts (T.rowsPf_periodic hd)
lemma rowsPf_iter_eq_of_mod (d : D) {m n : ℕ}
    (h : m % minimalPeriod (M.rowNext T.A) d = n % minimalPeriod (M.rowNext T.A) d) :
    (M.rowNext T.A)^[m] d = (M.rowNext T.A)^[n] d := by
  rw [← iterate_mod_minimalPeriod_eq (n := m), h, iterate_mod_minimalPeriod_eq]
lemma rowsPf_mem_orb {d e : D} :
    e ∈ M.orb T.A d ↔ e ∈ T.A ∧ ∃ k : ℕ, (M.rowNext T.A)^[k] d = e := by
  classical
  simp only [orb, Finset.mem_filter]
lemma rowsPf_self_mem {d : D} (hd : d ∈ T.A) : d ∈ M.orb T.A d :=
  T.rowsPf_mem_orb.2 ⟨hd, 0, rfl⟩
lemma rowsPf_orb_eq {d : D} (hd : d ∈ T.A) :
    M.orb T.A d = (Finset.range (minimalPeriod (M.rowNext T.A) d)).image
      (fun j => (M.rowNext T.A)^[j] d) := by
  ext e
  rw [T.rowsPf_mem_orb, Finset.mem_image]
  constructor
  · rintro ⟨_, k, rfl⟩
    exact ⟨k % _, Finset.mem_range.2 (Nat.mod_lt _ (T.rowsPf_L_pos hd)),
      iterate_mod_minimalPeriod_eq⟩
  · rintro ⟨j, _, rfl⟩
    exact ⟨T.rowsPf_iter_mem hd j, j, rfl⟩
lemma rowsPf_sum_period {d : D} (hd : d ∈ T.A) :
    ∑ j ∈ Finset.range (minimalPeriod (M.rowNext T.A) d), τ.ω ((M.rowNext T.A)^[j] d) = T.p := by
  rw [← T.hcyc d hd, T.rowsPf_orb_eq hd, Finset.sum_image]
  intro i hi j hj hij
  exact iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) hij
lemma rowsPf_orb_eq_of_mem {c x : D} (hc : c ∈ T.A) (hx : x ∈ M.orb T.A c) :
    M.orb T.A x = M.orb T.A c := by
  rw [T.rowsPf_mem_orb] at hx
  obtain ⟨_, k, hk⟩ := hx
  ext e
  rw [T.rowsPf_mem_orb, T.rowsPf_mem_orb]
  constructor
  · rintro ⟨he, m, rfl⟩
    exact ⟨he, m + k, by rw [Function.iterate_add_apply, hk]⟩
  · rintro ⟨he, m, rfl⟩
    refine ⟨he, m + (k + 1) * minimalPeriod (M.rowNext T.A) c - k, ?_⟩
    have hL := T.rowsPf_L_pos hc
    rw [← hk, ← Function.iterate_add_apply]
    apply T.rowsPf_iter_eq_of_mod
    have e1 : m + (k + 1) * minimalPeriod (M.rowNext T.A) c - k + k =
        m + (k + 1) * minimalPeriod (M.rowNext T.A) c := by
      have : k + 1 ≤ (k + 1) * minimalPeriod (M.rowNext T.A) c :=
        Nat.le_mul_of_pos_right _ hL
      omega
    rw [e1, Nat.add_mul_mod_self_right]
public noncomputable def rowsPf_nx (q : D × ℤ × ℤ) : D × ℤ × ℤ := (M.rowNext T.A q.1, q.2 + τ.ω q.1)
public noncomputable def rowsPf_S (o : D) (j : ℕ) : ℤ × ℤ :=
  ∑ i ∈ Finset.range j, τ.ω ((M.rowNext T.A)^[i] o)
lemma rowsPf_nx_iter (j : ℕ) (q : D × ℤ × ℤ) :
    T.rowsPf_nx^[j] q = ((M.rowNext T.A)^[j] q.1, q.2 + T.rowsPf_S q.1 j) := by
  induction j with
  | zero => simp [rowsPf_S]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [rowsPf_nx, rowsPf_S, Function.iterate_succ_apply', Finset.sum_range_succ, add_assoc]
lemma rowsPf_nx_iter_mem {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) (j : ℕ) :
    (T.rowsPf_nx^[j] q).1 ∈ T.A := by
  rw [rowsPf_nx_iter]
  exact T.rowsPf_iter_mem hq j
lemma rowsPf_nx_period {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.rowsPf_nx^[minimalPeriod (M.rowNext T.A) o] (o, z) = (o, z + T.p) := by
  rw [rowsPf_nx_iter]
  simp only [rowsPf_S]
  rw [iterate_minimalPeriod, T.rowsPf_sum_period ho]
lemma rowsPf_nx_period_mul {o : D} (ho : o ∈ T.A) (c : ℕ) (z : ℤ × ℤ) :
    T.rowsPf_nx^[c * minimalPeriod (M.rowNext T.A) o] (o, z) = (o, z + (c : ℤ) • T.p) := by
  induction c generalizing z with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, T.rowsPf_nx_period ho, ih]
    congr 1
    push_cast
    rw [add_smul, one_smul]
    abel
lemma rowsPf_lev_iter {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) (j : ℕ) :
    T.lev (T.rowsPf_nx^[j] q).1 (T.rowsPf_nx^[j] q).2 = T.lev q.1 q.2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (T.lev_rowNext (T.rowsPf_nx_iter_mem hq j) _).trans ih
lemma rowsPf_lo_nx {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) : T.lo (T.rowsPf_nx q) = T.hi q := by
  obtain ⟨o, z⟩ := q
  simp only [rowsPf_nx]
  rw [T.lo_of_mem (T.hA.rowNext_mem hq), T.hA.rowPrev_rowNext hq, T.hi_of_mem hq,
    add_sub_cancel_right]
lemma rowsPf_hi_mono {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) (j : ℕ) :
    T.hi q ≤ T.hi (T.rowsPf_nx^[j] q) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    calc T.hi q ≤ T.hi (T.rowsPf_nx^[j] q) := ih
      _ = T.lo (T.rowsPf_nx (T.rowsPf_nx^[j] q)) := (T.rowsPf_lo_nx (T.rowsPf_nx_iter_mem hq j)).symm
      _ ≤ _ := T.lo_le_hi _
lemma rowsPf_lo_ge {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) {m : ℕ} (hm : 1 ≤ m) :
    T.hi q ≤ T.lo (T.rowsPf_nx^[m] q) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Function.iterate_succ_apply', T.rowsPf_lo_nx (T.rowsPf_nx_iter_mem hq m')]
  exact T.rowsPf_hi_mono hq m'
lemma rowsPf_eq_of_common {q₀ : D × ℤ × ℤ} (h₀ : q₀.1 ∈ T.A) {a b : ℕ}
    (h₁ : T.IsX (T.rowsPf_nx^[a] q₀).1 (T.rowsPf_nx^[a] q₀).2)
    (h₂ : T.IsX (T.rowsPf_nx^[b] q₀).1 (T.rowsPf_nx^[b] q₀).2) :
    T.rowsPf_nx^[a] q₀ = T.rowsPf_nx^[b] q₀ := by
  wlog hab : a ≤ b generalizing a b with H
  · exact (H h₂ h₁ (by omega)).symm
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rfl
  · exfalso
    have hge := T.rowsPf_lo_ge (T.rowsPf_nx_iter_mem h₀ a) (m := c) hc
    rw [← Function.iterate_add_apply, add_comm c a] at hge
    have hx1 : 0 < T.hi (T.rowsPf_nx^[a] q₀) := h₁.2.2
    have hx2 : T.lo (T.rowsPf_nx^[a + c] q₀) ≤ 0 := h₂.2.1
    omega
public noncomputable def rowsPf_k : ℕ := (T.A.image (M.orb T.A)).card
lemma rowsPf_filter_orb {c : D} (hc : c ∈ T.A) :
    T.A.filter (fun x => M.orb T.A x = M.orb T.A c) = M.orb T.A c := by
  ext x
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx, h⟩
    rw [← h]
    exact T.rowsPf_self_mem hx
  · intro hx
    exact ⟨(T.rowsPf_mem_orb.1 hx).1, T.rowsPf_orb_eq_of_mem hc hx⟩
lemma rowsPf_cls : τ.cls T.A = T.rowsPf_k • T.p := by
  unfold rowsPf_k TorusCoords.cls
  rw [← Finset.sum_const]
  symm
  apply Finset.sum_image'
  intro c hc
  rw [T.rowsPf_filter_orb hc, T.hcyc c hc]
lemma rowsPf_det_smul (c : ℤ) (x y : ℤ × ℤ) : det (c • x) y = c * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
lemma rowsPf_det_cls (w : ℤ × ℤ) : det (τ.cls T.A) w = (T.rowsPf_k : ℤ) * det T.p w := by
  rw [T.rowsPf_cls, ← natCast_zsmul, rowsPf_det_smul]
lemma rowsPf_k_pos : 0 < (T.rowsPf_k : ℤ) := by
  have h := T.hN
  rw [rowsPf_det_cls] at h
  have := T.hpY
  rcases Nat.eq_zero_or_pos T.rowsPf_k with h0 | h0
  · rw [h0] at h
    simp at h
  · exact_mod_cast h0
public noncomputable def rowsPf_res (o : D) : ℤ := T.lev o 0 % (T.rowsPf_k : ℤ)
lemma rowsPf_lev_mod (o : D) (z : ℤ × ℤ) : T.lev o z % (T.rowsPf_k : ℤ) = T.rowsPf_res o := by
  have h := T.lev_shift o 0 z
  rw [zero_add, rowsPf_det_cls] at h
  rw [h, rowsPf_res, Int.add_mul_emod_self_left]
lemma rowsPf_res_rowNext {o : D} (ho : o ∈ T.A) :
    T.rowsPf_res (M.rowNext T.A o) = T.rowsPf_res o := by
  rw [← T.rowsPf_lev_mod (M.rowNext T.A o) (0 + τ.ω o), T.lev_rowNext ho, rowsPf_lev_mod]
lemma rowsPf_res_iter {o : D} (ho : o ∈ T.A) (j : ℕ) :
    T.rowsPf_res ((M.rowNext T.A)^[j] o) = T.rowsPf_res o := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', T.rowsPf_res_rowNext (T.rowsPf_iter_mem ho j), ih]
lemma rowsPf_res_orb {o e : D} (ho : o ∈ T.A) (he : e ∈ M.orb T.A o) :
    T.rowsPf_res e = T.rowsPf_res o := by
  obtain ⟨_, k, rfl⟩ := T.rowsPf_mem_orb.1 he
  exact T.rowsPf_res_iter ho k
public noncomputable def rowsPf_lab (C : Finset D) : ℤ :=
  open Classical in
  if h : ∃ d ∈ T.A, M.orb T.A d = C then T.rowsPf_res (Classical.choose h) else 0
lemma rowsPf_lab_orb {d : D} (hd : d ∈ T.A) : T.rowsPf_lab (M.orb T.A d) = T.rowsPf_res d := by
  have h : ∃ d' ∈ T.A, M.orb T.A d' = M.orb T.A d := ⟨d, hd, rfl⟩
  unfold rowsPf_lab
  rw [dif_pos h]
  obtain ⟨hc, hco⟩ := Classical.choose_spec h
  generalize Classical.choose h = c at hc hco ⊢
  have hmem : c ∈ M.orb T.A d := by
    rw [← hco]
    exact T.rowsPf_self_mem hc
  exact T.rowsPf_res_orb hd hmem
lemma rowsPf_injOn : Set.InjOn T.rowsPf_lab (T.A.image (M.orb T.A) : Set (Finset D)) := by
  apply Finset.card_image_iff.mp
  apply le_antisymm Finset.card_image_le
  have hsub : Finset.Ico (0 : ℤ) T.rowsPf_k ⊆ (T.A.image (M.orb T.A)).image T.rowsPf_lab := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    obtain ⟨o, ho, z, hz⟩ := T.exists_lev r
    rw [Finset.mem_image]
    refine ⟨M.orb T.A o, Finset.mem_image_of_mem _ ho, ?_⟩
    rw [T.rowsPf_lab_orb ho, ← T.rowsPf_lev_mod o z, hz, Int.emod_eq_of_lt hr.1 hr.2]
  have h := Finset.card_le_card hsub
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast] at h
  exact h
lemma rowsPf_same_orb {o₁ o₂ : D} (h₁ : o₁ ∈ T.A) (h₂ : o₂ ∈ T.A) {z₁ z₂ : ℤ × ℤ}
    (h : T.lev o₁ z₁ = T.lev o₂ z₂) : ∃ j, (M.rowNext T.A)^[j] o₁ = o₂ := by
  have hres : T.rowsPf_res o₁ = T.rowsPf_res o₂ := by
    rw [← T.rowsPf_lev_mod o₁ z₁, ← T.rowsPf_lev_mod o₂ z₂, h]
  have hlab : T.rowsPf_lab (M.orb T.A o₁) = T.rowsPf_lab (M.orb T.A o₂) := by
    rw [T.rowsPf_lab_orb h₁, T.rowsPf_lab_orb h₂, hres]
  have horb := T.rowsPf_injOn (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h₁))
    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h₂)) hlab
  have hmem : o₂ ∈ M.orb T.A o₁ := by
    rw [horb]
    exact T.rowsPf_self_mem h₂
  exact (T.rowsPf_mem_orb.1 hmem).2
lemma rowsPf_unique {o₁ o₂ : D} {z₁ z₂ : ℤ × ℤ} (h₁ : T.IsX o₁ z₁) (h₂ : T.IsX o₂ z₂)
    (hl : T.lev o₁ z₁ = T.lev o₂ z₂) : (o₁, z₁) = (o₂, z₂) := by
  have ho₁ : o₁ ∈ T.A := h₁.1
  have ho₂ : o₂ ∈ T.A := h₂.1
  obtain ⟨j, hj⟩ := T.rowsPf_same_orb ho₁ ho₂ hl
  have hiter : T.rowsPf_nx^[j] (o₁, z₁) = (o₂, z₁ + T.rowsPf_S o₁ j) := by
    rw [rowsPf_nx_iter, hj]
  have hlev : T.lev o₂ (z₁ + T.rowsPf_S o₁ j) = T.lev o₁ z₁ := by
    have h := T.rowsPf_lev_iter (q := (o₁, z₁)) ho₁ j
    rw [hiter] at h
    exact h
  have hw : det T.p (z₂ - (z₁ + T.rowsPf_S o₁ j)) = 0 := by
    have h := T.lev_shift o₂ (z₁ + T.rowsPf_S o₁ j) (z₂ - (z₁ + T.rowsPf_S o₁ j))
    rw [add_sub_cancel, rowsPf_det_cls, hlev, hl] at h
    have hk := T.rowsPf_k_pos
    have h0 : (T.rowsPf_k : ℤ) * det T.p (z₂ - (z₁ + T.rowsPf_S o₁ j)) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h' | h'
    · omega
    · exact h'
  obtain ⟨s, hs⟩ := Lattice.eq_smul_of_det_eq_zero T.hp (V := z₂ - (z₁ + T.rowsPf_S o₁ j)) (by
    simp only [det] at hw
    simp only [Lattice.det]
    linarith)
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, s = a - b := ⟨s.toNat, (-s).toNat, (Int.toNat_sub_toNat_neg s).symm⟩
  have e1 : T.rowsPf_nx^[b * minimalPeriod (M.rowNext T.A) o₁] (o₁, z₁ - (b : ℤ) • T.p) =
      (o₁, z₁) := by
    rw [T.rowsPf_nx_period_mul ho₁, sub_add_cancel]
  have e2 : T.rowsPf_nx^[j + a * minimalPeriod (M.rowNext T.A) o₁] (o₁, z₁ - (b : ℤ) • T.p) =
      (o₂, z₂) := by
    rw [Function.iterate_add_apply, T.rowsPf_nx_period_mul ho₁, rowsPf_nx_iter]
    simp only
    rw [hj]
    congr 1
    have hz : z₂ = (z₂ - (z₁ + T.rowsPf_S o₁ j)) + (z₁ + T.rowsPf_S o₁ j) := by abel
    rw [hz, hs, hab, sub_smul]
    abel
  rw [← e1, ← e2]
  exact T.rowsPf_eq_of_common ho₁ (by rw [e1]; exact h₁) (by rw [e2]; exact h₂)
lemma rowsPf_exists (v : ℤ) : ∃ q : D × ℤ × ℤ, T.IsX q.1 q.2 ∧ T.lev q.1 q.2 = v := by
  obtain ⟨o, ho, z, hz⟩ := T.exists_lev v
  have hpY := T.hpY
  have hhi0 : T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p) ≤ 0 := by
    rw [sub_eq_add_neg, T.hi_shift, det_neg_left, rowsPf_det_smul]
    have h3 : T.hi (o, z) ≤ ((T.hi (o, z)).toNat : ℤ) := Int.self_le_toNat _
    have h4 : (0 : ℤ) ≤ ((T.hi (o, z)).toNat : ℤ) := Int.natCast_nonneg _
    nlinarith
  have hlev0 : T.lev o (z - ((T.hi (o, z)).toNat : ℤ) • T.p) = v := by
    have hd : det T.p (-(((T.hi (o, z)).toNat : ℤ) • T.p)) = 0 := by
      simp only [det, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [sub_eq_add_neg, T.lev_shift, rowsPf_det_cls, hz, hd, mul_zero, add_zero]
  have hq0 : (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p).1 ∈ T.A := ho
  have hex : ∃ j, 0 < T.hi (T.rowsPf_nx^[j] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)) := by
    refine ⟨(1 - T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)).toNat *
      minimalPeriod (M.rowNext T.A) o, ?_⟩
    rw [T.rowsPf_nx_period_mul ho, T.hi_shift, rowsPf_det_smul]
    have h3 : 1 - T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p) ≤
        ((1 - T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)).toNat : ℤ) := Int.self_le_toNat _
    have h4 : (0 : ℤ) ≤ ((1 - T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)).toNat : ℤ) :=
      Int.natCast_nonneg _
    nlinarith
  obtain ⟨j₀, hj₀, hmin⟩ : ∃ j₀, 0 < T.hi (T.rowsPf_nx^[j₀] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)) ∧
      ∀ m < j₀, ¬ 0 < T.hi (T.rowsPf_nx^[m] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hj₀ne : j₀ ≠ 0 := by
    rintro rfl
    exact absurd hhi0 (not_le.2 hj₀)
  obtain ⟨j, rfl⟩ : ∃ j, j₀ = j + 1 := ⟨j₀ - 1, by omega⟩
  refine ⟨T.rowsPf_nx^[j + 1] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p),
    ⟨T.rowsPf_nx_iter_mem hq0 (j + 1), ?_, hj₀⟩, ?_⟩
  · show T.lo (T.rowsPf_nx^[j + 1] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)) ≤ 0
    rw [Function.iterate_succ_apply', T.rowsPf_lo_nx (T.rowsPf_nx_iter_mem hq0 j)]
    exact not_lt.1 (hmin j (by omega))
  · rw [T.rowsPf_lev_iter hq0 (j + 1)]
    exact hlev0
theorem existsUnique_X_pf (v : ℤ) : ∃! q : D × ℤ × ℤ, T.IsX q.1 q.2 ∧ T.lev q.1 q.2 = v := by
  obtain ⟨q, hq⟩ := T.rowsPf_exists v
  exact ⟨q, hq, fun q' hq' => T.rowsPf_unique hq'.1 hq.1 (hq'.2.trans hq.2.symm)⟩
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 174: GNW.TorusTightRows ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
theorem existsUnique_X (v : ℤ) : ∃! q : D × ℤ × ℤ, T.IsX q.1 q.2 ∧ T.lev q.1 q.2 = v :=
  T.existsUnique_X_pf v
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 175: GNW.TorusTightStripPf ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
private lemma strip_two (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide
private lemma strip_ind_xor (p q : Prop) [Decidable p] [Decidable q] [Decidable (¬(p ↔ q))] :
    (if ¬(p ↔ q) then (1 : ZMod 2) else 0) = (if p then 1 else 0) + (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q
  · have h : ¬¬(p ↔ q) := fun h => h (iff_of_true hp hq)
    rw [if_neg h, if_pos hp, if_pos hq]
    exact (strip_two 1).symm
  · have h : ¬(p ↔ q) := fun h => hq (h.1 hp)
    rw [if_pos h, if_pos hp, if_neg hq, add_zero]
  · have h : ¬(p ↔ q) := fun h => hp (h.2 hq)
    rw [if_pos h, if_neg hp, if_pos hq, zero_add]
  · have h : ¬¬(p ↔ q) := fun h => h (iff_of_false hp hq)
    rw [if_neg h, if_neg hp, if_neg hq, add_zero]
private lemma strip_tele (f : ℕ → ZMod 2) (n : ℕ) :
    ∑ j ∈ Finset.range n, (f j + f (j + 1)) = f 0 + f n := by
  induction n with
  | zero => rw [Finset.sum_range_zero]; exact (strip_two _).symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    linear_combination strip_two (f n)
private lemma strip_card_odd (b : ℕ → Prop) (n : ℕ) (hb0 : b 0) (hbn : ¬ b n) (S : Finset ℕ)
    (hS : ∀ j, j ∈ S ↔ j < n ∧ ¬(b j ↔ b (j + 1))) : ((S.card : ℕ) : ZMod 2) = 1 := by
  classical
  have hSe : S = (Finset.range n).filter fun j => ¬(b j ↔ b (j + 1)) := by
    ext j; simp [hS]
  subst hSe
  rw [Finset.natCast_card_filter]
  calc ∑ j ∈ Finset.range n, (if ¬(b j ↔ b (j + 1)) then (1 : ZMod 2) else 0)
      = ∑ j ∈ Finset.range n, ((fun i => if b i then (1 : ZMod 2) else 0) j +
          (fun i => if b i then (1 : ZMod 2) else 0) (j + 1)) :=
        Finset.sum_congr rfl fun j _ => strip_ind_xor _ _
    _ = (fun i => if b i then (1 : ZMod 2) else 0) 0 +
          (fun i => if b i then (1 : ZMod 2) else 0) n := strip_tele _ n
    _ = 1 := by simp [hb0, hbn]
private lemma strip_face_even (Fc : M.Face) (K : ℤ × ℤ) (S : Finset D)
    (hS : ∀ e, e ∈ S ↔ M.face e = Fc ∧ ¬(T.g (M.σ.symm e, K + T.G e) ↔ T.g (e, K + T.G e))) :
    ((S.card : ℕ) : ZMod 2) = 0 := by
  classical
  have hSe : S = Finset.univ.filter fun e =>
      M.face e = Fc ∧ ¬(T.g (M.σ.symm e, K + T.G e) ↔ T.g (e, K + T.G e)) := by
    ext e; simp [hS]
  subst hSe
  rw [Finset.natCast_card_filter]
  have h1 : ∀ e : D, (if (M.face e = Fc ∧ ¬(T.g (M.σ.symm e, K + T.G e) ↔ T.g (e, K + T.G e)))
      then (1 : ZMod 2) else 0) =
      (if M.face e = Fc then (if T.g (M.σ.symm e, K + T.G e) then (1 : ZMod 2) else 0) else 0) +
      (if M.face e = Fc then (if T.g (e, K + T.G e) then (1 : ZMod 2) else 0) else 0) := by
    intro e
    by_cases hf : M.face e = Fc
    · rw [if_pos hf, if_pos hf]
      exact (if_congr (and_iff_right hf) rfl rfl).trans (strip_ind_xor _ _)
    · have h : ¬(M.face e = Fc ∧ ¬(T.g (M.σ.symm e, K + T.G e) ↔ T.g (e, K + T.G e))) :=
        fun h => hf h.1
      rw [if_neg h, if_neg hf, if_neg hf, add_zero]
  have h2 : ∀ e : D,
      (if M.face (M.φ e) = Fc then
        (if T.g (M.σ.symm (M.φ e), K + T.G (M.φ e)) then (1 : ZMod 2) else 0) else 0) =
      (if M.face e = Fc then (if T.g (e, K + T.G e) then (1 : ZMod 2) else 0) else 0) := by
    intro e
    have hs : M.σ.symm (M.φ e) = M.α e := by
      rw [M.φ_apply, Equiv.symm_apply_apply]
    have hgα : T.g (M.σ.symm (M.φ e), K + T.G (M.φ e)) ↔ T.g (e, K + T.G e) := by
      rw [hs, T.hG, ← add_assoc]
      exact T.g_α (e, K + T.G e)
    rw [M.face_φ]
    by_cases hf : M.face e = Fc
    · rw [if_pos hf, if_pos hf]
      by_cases hg : T.g (e, K + T.G e)
      · rw [if_pos (hgα.2 hg), if_pos hg]
      · rw [if_neg (fun h => hg (hgα.1 h)), if_neg hg]
    · rw [if_neg hf, if_neg hf]
  have h3 : ∑ e, (if M.face e = Fc then
        (if T.g (M.σ.symm e, K + T.G e) then (1 : ZMod 2) else 0) else 0) =
      ∑ e, (if M.face e = Fc then (if T.g (e, K + T.G e) then (1 : ZMod 2) else 0) else 0) := by
    rw [← Equiv.sum_comp M.φ]
    exact Finset.sum_congr rfl fun e _ => h2 e
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_add_distrib, h3]
  exact strip_two _
private lemma strip_vert_pow (j : ℕ) (d : D) : M.vert ((M.σ ^ j) d) = M.vert d := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Perm.mul_apply, M.vert_σ, ih]
private lemma strip_pow_succ (j : ℕ) (d : D) : (M.σ ^ (j + 1)) d = M.σ ((M.σ ^ j) d) := by
  rw [pow_succ', Perm.mul_apply]
private lemma strip_change_X {c : D} {w : ℤ × ℤ} (h : ¬(T.g (c, w) ↔ T.g (M.σ c, w))) :
    ∃ o₂ ∈ T.A, M.vert o₂ = M.vert c ∧ T.IsX o₂ w := by
  have hlo : T.lo (c, w) ≤ 0 := by
    by_contra hlo
    push_neg at hlo
    exact h ⟨fun _ => T.g_of_lo (by rw [T.lo_σ]; exact hlo), fun _ => T.g_of_lo hlo⟩
  have hhi : 0 < T.hi (c, w) := by
    by_contra hhi
    push_neg at hhi
    exact h ⟨fun h1 => absurd h1 (T.not_g_of_hi hhi),
      fun h1 => absurd h1 (T.not_g_of_hi (by rw [T.hi_σ]; exact hhi))⟩
  rcases hv : M.vOut T.A (M.vert c) with o₂ | u
  · obtain ⟨ho₂, hvo⟩ := vOut_spec hv
    refine ⟨o₂, ho₂, hvo, ho₂, ?_, ?_⟩
    · rw [T.lo_of_vert hvo]; exact hlo
    · rw [T.hi_of_vert hvo]; exact hhi
  · obtain ⟨rfl, -⟩ := vOut_eq_inr hv
    have hin : M.vIn T.A (M.vert c) = Sum.inr (M.vert c) := T.hA.vIn_eq_inr_iff_vOut.2 hv
    exfalso
    have hlh : T.lo (c, w) = T.hi (c, w) := by
      simp only [lo, hi, hin, hv]
      simp [nodeVolt]
    omega
private lemma strip_fiber {v : ℤ} {o o' : D} {z z' : ℤ × ℤ} (hx : T.IsX o z) (hl : T.lev o z = v)
    (hx' : T.IsX o' z') (hl' : T.lev o' z' = v + 1)
    (hneg : ¬ ∃ c c' : D, M.vert c = M.vert o ∧ T.H (c, z) = v + 1 ∧ M.vert c' = M.vert o' ∧
      T.H (c', z') = v + 1 ∧ M.face (M.σ c) = M.face (M.σ c') ∧
      z - T.G (M.σ c) = z' - T.G (M.σ c'))
    {m L : ℕ} (hmL : m < L)
    (hinj : ∀ i j, i < L → j < L → (M.σ ^ i) o = (M.σ ^ j) o → i = j)
    (hsurj : ∀ c, M.vert c = M.vert o → ∃ j < L, (M.σ ^ j) o = c)
    (hH : ∀ j, j < L → ∀ z, T.H ((M.σ ^ j) o, z) = if j < m then T.lev o z + 1 else T.lev o z)
    (Cs : Finset ℕ)
    (hCs : ∀ j, j ∈ Cs ↔ j < m ∧ ¬(T.g ((M.σ ^ j) o, z) ↔ T.g ((M.σ ^ (j + 1)) o, z)))
    {j₀ : ℕ} (hj₀ : j₀ ∈ Cs) (Fib : Finset ℕ)
    (hFib : ∀ j, j ∈ Fib ↔ j ∈ Cs ∧ M.face ((M.σ ^ (j + 1)) o) = M.face ((M.σ ^ (j₀ + 1)) o) ∧
      z - T.G ((M.σ ^ (j + 1)) o) = z - T.G ((M.σ ^ (j₀ + 1)) o)) :
    ((Fib.card : ℕ) : ZMod 2) = 0 := by
  classical
  have hj₀m : j₀ < m := ((hCs j₀).1 hj₀).1
  have hHj₀ : T.H ((M.σ ^ j₀) o, z) = v + 1 := by
    rw [hH j₀ (by omega) z, if_pos hj₀m, hl]
  have hcard : Fib.card = (Finset.univ.filter fun e =>
      M.face e = M.face ((M.σ ^ (j₀ + 1)) o) ∧
        ¬(T.g (M.σ.symm e, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) ↔
          T.g (e, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e))).card := by
    refine Finset.card_bij (fun j _ => (M.σ ^ (j + 1)) o) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjC, hf, hG⟩ := (hFib j).1 hj
      obtain ⟨-, hch⟩ := (hCs j).1 hjC
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hf, ?_⟩
      have hK : z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G ((M.σ ^ (j + 1)) o) = z := by
        rw [← hG]; abel
      have hs : M.σ.symm ((M.σ ^ (j + 1)) o) = (M.σ ^ j) o := by
        rw [strip_pow_succ, Equiv.symm_apply_apply]
      rw [hK, hs]
      exact hch
    · intro a ha b hb hab
      have ha' := ((hCs a).1 ((hFib a).1 ha).1).1
      have hb' := ((hCs b).1 ((hFib b).1 hb).1).1
      have := hinj (a + 1) (b + 1) (by omega) (by omega) hab
      omega
    · intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨-, hfe, hch⟩ := he
      have hσ : M.σ (M.σ.symm e) = e := Equiv.apply_symm_apply _ _
      have hch' : ¬(T.g (M.σ.symm e, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) ↔
          T.g (M.σ (M.σ.symm e), z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e)) := by
        rw [hσ]; exact hch
      obtain ⟨o₂, ho₂, hvo₂, hxo₂⟩ := T.strip_change_X hch'
      have hHc : T.H (M.σ.symm e, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) = v + 1 := by
        rw [← hHj₀]
        apply T.H_face
        · rw [hσ, hfe, strip_pow_succ]
        · rw [hσ, ← strip_pow_succ]; abel
      obtain ⟨m₂, L₂, -, -, -, -, -, hsurj₂, hH₂⟩ := T.vertex_struct ho₂
      obtain ⟨i, hi, hie⟩ := hsurj₂ (M.σ.symm e) hvo₂.symm
      have hH2 := hH₂ i hi (z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e)
      rw [hie, hHc] at hH2
      have hlev : T.lev o₂ (z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) = v ∨
          T.lev o₂ (z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) = v + 1 := by
        split_ifs at hH2 <;> omega
      rcases hlev with hlv | hlv
      ·
        have heq := (T.existsUnique_X v).unique
          (y₁ := (o₂, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e)) (y₂ := (o, z)) ⟨hxo₂, hlv⟩ ⟨hx, hl⟩
        obtain ⟨ho, hw⟩ := Prod.mk.inj heq
        rw [hw] at hHc hch
        obtain ⟨j, hjL, hje⟩ := hsurj (M.σ.symm e) (by rw [← hvo₂, ho])
        have hjm : j < m := by
          by_contra hjm
          have h' := hH j hjL z
          rw [if_neg hjm, hje, hHc, hl] at h'
          omega
        have hje1 : (M.σ ^ (j + 1)) o = e := by rw [strip_pow_succ, hje, hσ]
        refine ⟨j, (hFib j).2 ⟨(hCs j).2 ⟨hjm, ?_⟩, ?_, ?_⟩, hje1⟩
        · rw [hje1, hje]; exact hch
        · rw [hje1]; exact hfe
        · rw [hje1]; linear_combination -hw
      ·
        have heq := (T.existsUnique_X (v + 1)).unique
          (y₁ := (o₂, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e)) (y₂ := (o', z')) ⟨hxo₂, hlv⟩
          ⟨hx', hl'⟩
        obtain ⟨ho, hw⟩ := Prod.mk.inj heq
        exfalso
        apply hneg
        refine ⟨(M.σ ^ j₀) o, M.σ.symm e, strip_vert_pow _ _, hHj₀, ?_, ?_, ?_, ?_⟩
        · rw [← hvo₂, ho]
        · rw [← hw]; exact hHc
        · rw [hσ, hfe, strip_pow_succ]
        · rw [hσ, ← hw, ← strip_pow_succ]; abel
  rw [hcard]
  exact T.strip_face_even (M.face ((M.σ ^ (j₀ + 1)) o)) (z - T.G ((M.σ ^ (j₀ + 1)) o)) _
    fun e => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
theorem exists_strip_pf {v : ℤ} {o o' : D} {z z' : ℤ × ℤ} (hx : T.IsX o z) (hl : T.lev o z = v)
    (hx' : T.IsX o' z') (hl' : T.lev o' z' = v + 1) :
    ∃ c c' : D, M.vert c = M.vert o ∧ T.H (c, z) = v + 1 ∧ M.vert c' = M.vert o' ∧
      T.H (c', z') = v + 1 ∧ M.face (M.σ c) = M.face (M.σ c') ∧
      z - T.G (M.σ c) = z' - T.G (M.σ c') := by
  classical
  by_contra hneg
  obtain ⟨m, L, -, hmL, -, hm, hinj, hsurj, hH⟩ := T.vertex_struct hx.1
  have hCs : ∀ j, j ∈ (Finset.range m).filter
      (fun j => ¬(T.g ((M.σ ^ j) o, z) ↔ T.g ((M.σ ^ (j + 1)) o, z))) ↔
      j < m ∧ ¬(T.g ((M.σ ^ j) o, z) ↔ T.g ((M.σ ^ (j + 1)) o, z)) := by
    intro j
    simp only [Finset.mem_filter, Finset.mem_range]
  have hodd := strip_card_odd (fun j => T.g ((M.σ ^ j) o, z)) m
    (by show T.g ((M.σ ^ 0) o, z); simpa using T.g_out hx)
    (by show ¬ T.g ((M.σ ^ m) o, z); rw [hm]; exact T.not_g_in hx) _ hCs
  have heven : ((((Finset.range m).filter
      (fun j => ¬(T.g ((M.σ ^ j) o, z) ↔ T.g ((M.σ ^ (j + 1)) o, z)))).card : ℕ) : ZMod 2) = 0 := by
    rw [Finset.card_eq_sum_card_image
      (fun j => (M.face ((M.σ ^ (j + 1)) o), z - T.G ((M.σ ^ (j + 1)) o))), Nat.cast_sum]
    refine Finset.sum_eq_zero fun κ hκ => ?_
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.1 hκ
    exact T.strip_fiber hx hl hx' hl' hneg hmL hinj hsurj hH _ hCs hj₀ _ fun j => by
      simp only [Finset.mem_filter, Prod.mk.injEq]
  rw [hodd] at heven
  exact absurd heven (by decide)
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 176: GNW.TorusTightStrip ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
theorem exists_strip {v : ℤ} {o o' : D} {z z' : ℤ × ℤ} (hx : T.IsX o z) (hl : T.lev o z = v)
    (hx' : T.IsX o' z') (hl' : T.lev o' z' = v + 1) :
    ∃ c c' : D, M.vert c = M.vert o ∧ T.H (c, z) = v + 1 ∧ M.vert c' = M.vert o' ∧
      T.H (c', z') = v + 1 ∧ M.face (M.σ c) = M.face (M.σ c') ∧
      z - T.G (M.σ c) = z' - T.G (M.σ c') :=
  T.exists_strip_pf hx hl hx' hl'
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 177: GNW.TorusTightCurvePf ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
private lemma curvePf_det_smul (x y : ℤ × ℤ) (t : ℤ) : det x (t • y) = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
private lemma curvePf_det_smul_left (x y : ℤ × ℤ) (t : ℤ) : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem exists_curve_X_pf : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = T.Y ∧
    ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y ∧
    (∀ i, ∃ o z, T.IsX o z ∧ S.vertex i = M.vert o) ∧
    (∀ o z, T.IsX o z → ∃ i, S.vertex i = M.vert o) := by
  have hX : ∀ v : ℤ, ∃ q : D × ℤ × ℤ, T.IsX q.1 q.2 ∧ T.lev q.1 q.2 = v :=
    fun v => (T.existsUnique_X v).exists
  choose q hqX hqL using hX
  have hper : ∀ s : ℤ, q (s + det (τ.cls T.A) T.Y) = ((q s).1, (q s).2 + T.Y) := by
    intro s
    refine (T.existsUnique_X (s + det (τ.cls T.A) T.Y)).unique ⟨hqX _, hqL _⟩ ⟨?_, ?_⟩
    · exact T.isX_shiftY.2 (hqX s)
    · show T.lev (q s).1 ((q s).2 + T.Y) = s + det (τ.cls T.A) T.Y
      rw [T.lev_shift, hqL s]
  choose c c' hcv hcH hc'v hc'H hface hcG using
    fun s : ℤ => T.exists_strip (hqX s) (hqL s) (hqX (s + 1)) (hqL (s + 1))
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le T.hN.le
  have hm1 : 1 ≤ m := by have := T.hN; omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hqN : q ((n : ℤ) + 1) = ((q 0).1, (q 0).2 + T.Y) := by
    have e : (n : ℤ) + 1 = 0 + det (τ.cls T.A) T.Y := by omega
    rw [e, hper 0]
  have hin : ∀ i : Fin (n + 1),
      M.vert (c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ)) = M.vert (q ((i : ℕ) : ℤ)).1 ∧
      T.H (c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ), (q ((i : ℕ) : ℤ)).2) = ((i : ℕ) : ℤ) := by
    intro i
    rw [Fin.coe_sub_one]
    split_ifs with h0
    · subst h0
      have h3 := hc'v (n : ℤ)
      have h4 := hc'H (n : ℤ)
      rw [hqN] at h3 h4
      dsimp only at h3 h4
      rw [T.H_shift] at h4
      simp only [Fin.val_zero, Nat.cast_zero]
      refine ⟨h3, ?_⟩
      omega
    · have hi : (i : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
      have e : (((i : ℕ) - 1 : ℕ) : ℤ) + 1 = ((i : ℕ) : ℤ) := by omega
      have h3 := hc'v (((i : ℕ) - 1 : ℕ) : ℤ)
      have h4 := hc'H (((i : ℕ) - 1 : ℕ) : ℤ)
      rw [e] at h3 h4
      exact ⟨h3, h4⟩
  have hterm : ∀ s : ℤ, T.G (M.σ (c' s)) - T.G (M.σ (c s)) = (q (s + 1)).2 - (q s).2 := by
    intro s
    have e := hcG s
    calc T.G (M.σ (c' s)) - T.G (M.σ (c s))
        = ((q s).2 - T.G (M.σ (c s))) - ((q s).2 - T.G (M.σ (c' s))) := by abel
      _ = ((q (s + 1)).2 - T.G (M.σ (c' s))) - ((q s).2 - T.G (M.σ (c' s))) := by rw [e]
      _ = (q (s + 1)).2 - (q s).2 := by abel
  have hsum : ∑ i : Fin (n + 1), ((q (((i : ℕ) : ℤ) + 1)).2 - (q ((i : ℕ) : ℤ)).2) =
      (q ((n : ℤ) + 1)).2 - (q 0).2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (q ((k : ℤ) + 1)).2 - (q (k : ℤ)).2) (n + 1)]
    have h2 := Finset.sum_range_sub (fun k : ℕ => (q (k : ℤ)).2) (n + 1)
    push_cast at h2
    exact h2
  let S : M.VFCurve n :=
    { inC := fun i => c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ)
      outC := fun i => c ((i : ℕ) : ℤ)
      same_vertex := fun i => (M.vert_eq_iff _ _).1 ((hin i).1.trans (hcv _).symm)
      ne := fun i h => by
        have h' : c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ) = c ((i : ℕ) : ℤ) := h
        have h1 := (hin i).2
        have h2 := hcH ((i : ℕ) : ℤ)
        rw [h'] at h1
        omega
      same_face := fun i => by
        show M.face (M.σ (c ((i : ℕ) : ℤ))) =
          M.face (M.σ (c' (((i + 1 - 1 : Fin (n + 1)) : ℕ) : ℤ)))
        rw [add_sub_cancel_right]
        exact hface _ }
  refine ⟨n, S, ?_, hm.symm, fun i => ⟨(q ((i : ℕ) : ℤ)).1, (q ((i : ℕ) : ℤ)).2,
    hqX _, (hin i).1⟩, ?_⟩
  swap
  · intro o z hx
    set N : ℤ := det (τ.cls T.A) T.Y with hNdef
    have hNpos : 0 < N := T.hN
    set v := T.lev o z with hv
    set r := v % N with hr
    set t := v / N with ht
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hNpos.ne'
    have hrN : r < N := Int.emod_lt_of_pos _ hNpos
    have hvrt : v = r + N * t := (Int.emod_add_mul_ediv v N).symm
    have hqr : q r = (o, z + (-t) • T.Y) := by
      refine (T.existsUnique_X r).unique ⟨hqX r, hqL r⟩ ⟨?_, ?_⟩
      · obtain ⟨hoA, hlo, hhi⟩ := hx
        refine ⟨hoA, ?_, ?_⟩
        · show T.lo (o, z + (-t) • T.Y) ≤ 0
          rw [T.lo_shift, curvePf_det_smul_left, det_self, mul_zero, add_zero]; exact hlo
        · show 0 < T.hi (o, z + (-t) • T.Y)
          rw [T.hi_shift, curvePf_det_smul_left, det_self, mul_zero, add_zero]; exact hhi
      · show T.lev o (z + (-t) • T.Y) = r
        rw [T.lev_shift, curvePf_det_smul, ← hv, ← hNdef]
        linarith
    obtain ⟨rn, hrn⟩ := Int.eq_ofNat_of_zero_le hr0
    have hrn' : rn < n + 1 := by omega
    refine ⟨⟨rn, hrn'⟩, ?_⟩
    show M.vert (S.inC ⟨rn, hrn'⟩) = M.vert o
    rw [(hin ⟨rn, hrn'⟩).1]
    show M.vert (q ((rn : ℕ) : ℤ)).1 = M.vert o
    rw [← hrn, hqr]
  rw [τ.curveCls_eq_sumG S T.hG]
  calc ∑ i : Fin (n + 1), (T.G (M.σ (S.inC (i + 1))) - T.G (M.σ (S.outC i)))
      = ∑ i : Fin (n + 1), ((q (((i : ℕ) : ℤ) + 1)).2 - (q ((i : ℕ) : ℤ)).2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        show T.G (M.σ (c' (((i + 1 - 1 : Fin (n + 1)) : ℕ) : ℤ))) - T.G (M.σ (c ((i : ℕ) : ℤ))) = _
        rw [add_sub_cancel_right]
        exact hterm _
    _ = (q ((n : ℤ) + 1)).2 - (q 0).2 := hsum
    _ = T.Y := by rw [hqN]; exact add_sub_cancel_left _ _
theorem exists_curve_pf : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = T.Y ∧
    ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y := by
  obtain ⟨n, S, h1, h2, -, -⟩ := T.exists_curve_X_pf
  exact ⟨n, S, h1, h2⟩
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 178: GNW.TorusTightCurve ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
theorem exists_curve : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = T.Y ∧
    ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y :=
  T.exists_curve_pf
theorem exists_curve_X : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = T.Y ∧
    ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y ∧
    (∀ i, ∃ o z, T.IsX o z ∧ S.vertex i = M.vert o) ∧
    (∀ o z, T.IsX o z → ∃ i, S.vertex i = M.vert o) :=
  T.exists_curve_X_pf
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 179: GNW.TorusTightSimplePf ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public def tspChain (M : CMap D) : M.Face → List (D × D) → M.Face → Prop
  | F, [], F' => F = F'
  | F, p :: L, F' => M.cornerFace p.1 = F ∧ tspChain M (M.cornerFace p.2) L F'
lemma tspChain_cons {F F' : M.Face} {p : D × D} {L : List (D × D)} :
    tspChain M F (p :: L) F' ↔ M.cornerFace p.1 = F ∧ tspChain M (M.cornerFace p.2) L F' :=
  Iff.rfl
lemma tspChain_head : ∀ {L : List (D × D)} {F F' : M.Face}, tspChain M F L F' →
    ∀ (hL : 0 < L.length), M.cornerFace (L[0]'hL).1 = F
  | [], _, _, _, hL => by simp at hL
  | _ :: _, _, _, h, _ => (tspChain_cons.1 h).1
lemma tspChain_succ : ∀ (L : List (D × D)) (F F' : M.Face), tspChain M F L F' →
    ∀ (k : ℕ) (hk : k + 1 < L.length),
      M.cornerFace (L[k]'(by omega)).2 = M.cornerFace (L[k + 1]'hk).1
  | [], _, _, _, k, hk => by simp at hk
  | p :: L, F, F', h, 0, hk => by
      have h2 := (tspChain_cons.1 h).2
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      exact (tspChain_head h2 (by rw [List.length_cons] at hk; omega)).symm
  | p :: L, F, F', h, k + 1, hk => by
      simp only [List.getElem_cons_succ]
      exact tspChain_succ L _ _ (tspChain_cons.1 h).2 k (by rw [List.length_cons] at hk; omega)
lemma tspChain_last : ∀ (L : List (D × D)) (F F' : M.Face), tspChain M F L F' →
    ∀ (k : ℕ) (hk : k + 1 = L.length), M.cornerFace (L[k]'(by omega)).2 = F'
  | [], _, _, _, k, hk => by simp at hk
  | [p], F, F', h, 0, _ => (tspChain_cons.1 h).2
  | p :: q :: L, F, F', h, 0, hk => by simp at hk
  | [p], F, F', h, k + 1, hk => by simp at hk
  | p :: q :: L, F, F', h, k + 1, hk => by
      simp only [List.getElem_cons_succ]
      exact tspChain_last (q :: L) _ _ (tspChain_cons.1 h).2 k
        (by simp only [List.length_cons] at hk ⊢; omega)
lemma tsp_getElem_eq {α : Type*} (L : List α) {a b : ℕ} (h : a = b) (ha : a < L.length)
    (hb : b < L.length) : L[a] = L[b] := by
  subst h; rfl
public def tspK (M : CMap D) (G : D → ℤ × ℤ) (p : D × D) : ℤ × ℤ := G (M.σ p.1) - G (M.σ p.2)
public def tspNd (L : List (D × D)) : List (D × D) := L.filter fun p => decide (p.1 ≠ p.2)
lemma tsp_sum_filter (G : D → ℤ × ℤ) (L : List (D × D)) :
    ((tspNd L).map (tspK M G)).sum = (L.map (tspK M G)).sum := by
  unfold tspNd
  induction L with
  | nil => rfl
  | cons p L ih =>
    by_cases hp : p.1 = p.2
    · rw [List.filter_cons_of_neg (by simpa using hp), ih, List.map_cons, List.sum_cons]
      simp [tspK, hp]
    · rw [List.filter_cons_of_pos (by simpa using hp), List.map_cons, List.map_cons,
        List.sum_cons, List.sum_cons, ih]
lemma tspChain_filter (L : List (D × D)) (F F' : M.Face) (h : tspChain M F L F') :
    tspChain M F (tspNd L) F' := by
  unfold tspNd
  induction L generalizing F with
  | nil => exact h
  | cons p L ih =>
    obtain ⟨h1, h2⟩ := tspChain_cons.1 h
    by_cases hp : p.1 = p.2
    · rw [List.filter_cons_of_neg (by simpa using hp)]
      have := ih _ h2
      rwa [← hp, h1] at this
    · rw [List.filter_cons_of_pos (by simpa using hp)]
      exact tspChain_cons.2 ⟨h1, ih _ h2⟩
theorem tsp_curve_of_chain (τ : M.TorusCoords) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (L : List (D × D)) (m : ℕ) (hm : L.length = m + 1)
    (F : M.Face) (hL : tspChain M F L F) (hsc : ∀ p ∈ L, M.σ.SameCycle p.1 p.2)
    (hnd : ∀ p ∈ L, p.1 ≠ p.2) :
    ∃ S : M.VFCurve m, τ.curveCls S = (L.map (tspK M G)).sum := by
  have hlt : ∀ i : Fin (m + 1), i.val < L.length := fun i => by have := i.isLt; omega
  refine ⟨⟨fun i => (L[i.val]'(hlt i)).1, fun i => (L[i.val]'(hlt i)).2,
    fun i => hsc _ (List.getElem_mem _), fun i => hnd _ (List.getElem_mem _), fun i => ?_⟩, ?_⟩
  · show M.cornerFace (L[i.val]'(hlt i)).2 = M.cornerFace (L[(i + 1).val]'(hlt (i + 1))).1
    by_cases hi : i = Fin.last m
    · have h1 : ((i + 1 : Fin (m + 1)) : ℕ) = 0 := by rw [Fin.val_add_one, if_pos hi]
      have h2 : i.val + 1 = L.length := by rw [hi, Fin.val_last, hm]
      rw [tsp_getElem_eq L h1 (hlt _) (by omega), tspChain_last L F F hL i.val h2,
        tspChain_head hL (by omega)]
    · have h1 : ((i + 1 : Fin (m + 1)) : ℕ) = i.val + 1 := by rw [Fin.val_add_one, if_neg hi]
      have h2 : i.val + 1 < L.length := by
        have : i.val ≠ m := fun h => hi (Fin.ext (by rw [h, Fin.val_last]))
        have := i.isLt
        omega
      rw [tsp_getElem_eq L h1 (hlt _) h2]
      exact tspChain_succ L F F hL i.val h2
  · rw [τ.curveCls_eq_sumG' _ hG]
    exact (Fin.sum_congr' (fun j : Fin L.length => tspK M G L[j.1]) hm.symm).trans
      (Fin.sum_univ_fun_getElem L (tspK M G))
theorem tsp_curve_or_zero (τ : M.TorusCoords) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (L : List (D × D)) (F : M.Face)
    (hL : tspChain M F L F) (hsc : ∀ p ∈ L, M.σ.SameCycle p.1 p.2) :
    (L.map (tspK M G)).sum = 0 ∨
      ∃ m, m + 1 ≤ L.length ∧ ∃ S : M.VFCurve m, τ.curveCls S = (L.map (tspK M G)).sum := by
  have hsum := tsp_sum_filter (M := M) G L
  have hlen : (tspNd L).length ≤ L.length := List.length_filter_le _ _
  have hch : tspChain M F (tspNd L) F := tspChain_filter L F F hL
  have hmem : ∀ p ∈ tspNd L, M.σ.SameCycle p.1 p.2 ∧ p.1 ≠ p.2 := by
    intro p hp
    simp only [tspNd, List.mem_filter] at hp
    exact ⟨hsc p hp.1, by simpa using hp.2⟩
  rcases hc : (tspNd L).length with _ | m
  · left
    rw [← hsum, List.eq_nil_of_length_eq_zero hc]
    rfl
  · right
    obtain ⟨S, hS⟩ := tsp_curve_of_chain τ hG (tspNd L) m hc F hch (fun p hp => (hmem p hp).1)
      (fun p hp => (hmem p hp).2)
    exact ⟨m, by omega, S, hS.trans hsum⟩
theorem tsp_lattice {Y XA XB Z₁ Z₂ : ℤ × ℤ} (hY : Lattice.Primitive Y) (hne : XB ≠ XA)
    (hBY : det XB Y = det XA Y) {c₁ c₂ : ℤ} (hc : c₁ + c₂ ≤ det XA Y) (hc₁ : 1 ≤ c₁)
    (hc₂ : 1 ≤ c₂) (hA₁ : det XA Z₁ ≤ c₁) (hA₂ : det XA Z₂ ≤ c₂) (hB₁ : det XB Z₁ ≤ c₁)
    (hB₂ : det XB Z₂ ≤ c₂) (hZ : Z₁ + Z₂ = Y) : False := by
  have eA : det XA Y = det XA Z₁ + det XA Z₂ := by rw [← hZ, det_add_right]
  have eB : det XB Y = det XB Z₁ + det XB Z₂ := by rw [← hZ, det_add_right]
  have a1 : det XA Z₁ = c₁ := by linarith
  have a2 : det XA Z₂ = c₂ := by linarith
  have b1 : det XB Z₁ = c₁ := by linarith
  have b2 : det XB Z₂ = c₂ := by linarith
  obtain ⟨s, hs⟩ := Lattice.eq_smul_of_det_eq_zero hY (V := XA - XB) (by
    simp only [Lattice.det, Prod.fst_sub, Prod.snd_sub]
    simp only [det] at hBY
    linear_combination (-1 : ℤ) * hBY)
  have hs1 : XA.1 - XB.1 = s * Y.1 := by
    have := congrArg Prod.fst hs
    simpa using this
  have hs2 : XA.2 - XB.2 = s * Y.2 := by
    have := congrArg Prod.snd hs
    simpa using this
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hne
    ext
    · linarith
    · linarith
  have key : ∀ Z : ℤ × ℤ, det XA Z = det XB Z → ∃ t : ℤ, Z = t • Y := by
    intro Z hZ'
    apply Lattice.eq_smul_of_det_eq_zero hY
    simp only [det] at hZ'
    simp only [Lattice.det]
    have h0 : s * (Z.1 * Y.2 - Z.2 * Y.1) = 0 := by
      linear_combination (-1 : ℤ) * hZ' + Z.2 * hs1 - Z.1 * hs2
    exact (mul_eq_zero.1 h0).resolve_left hs0
  obtain ⟨t₁, rfl⟩ := key Z₁ (by rw [a1, b1])
  obtain ⟨t₂, rfl⟩ := key Z₂ (by rw [a2, b2])
  have d1 : det XA (t₁ • Y) = t₁ * det XA Y := by
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have d2 : det XA (t₂ • Y) = t₂ * det XA Y := by
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [d1] at a1
  rw [d2] at a2
  have hN : 0 < det XA Y := by linarith
  have ht₁ : 0 < t₁ := by
    by_contra h
    nlinarith
  have ht₂ : 0 < t₂ := by
    by_contra h
    nlinarith
  have e1 : det XA Y ≤ t₁ * det XA Y := by nlinarith
  have e2 : det XA Y ≤ t₂ * det XA Y := by nlinarith
  linarith
theorem tsp_split (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hBY : det XB Y = det XA Y) (hne : XB ≠ XA) {n : ℕ} (hn : ((n + 1 : ℕ) : ℤ) = det XA Y)
    (hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m)
    {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    (l₁ l₂ : List (D × D)) (F₁ F₂ : M.Face) (h₁ : tspChain M F₁ l₁ F₁)
    (h₂ : tspChain M F₂ l₂ F₂)
    (hsc₁ : ∀ p ∈ l₁, M.σ.SameCycle p.1 p.2) (hsc₂ : ∀ p ∈ l₂, M.σ.SameCycle p.1 p.2)
    (hlen : l₁.length + l₂.length = n + 1) (hpos₁ : 1 ≤ l₁.length) (hpos₂ : 1 ≤ l₂.length)
    (hsum : (l₁.map (tspK M G)).sum + (l₂.map (tspK M G)).sum = Y) : False := by
  rcases tsp_curve_or_zero τ hG l₁ F₁ h₁ hsc₁ with z₁ | ⟨m₁, hm₁, S₁, hS₁⟩ <;>
    rcases tsp_curve_or_zero τ hG l₂ F₂ h₂ hsc₂ with z₂ | ⟨m₂, hm₂, S₂, hS₂⟩
  · exact hY.ne_zero (by rw [← hsum, z₁, z₂, add_zero])
  · have := hmin m₂ S₂ (by rw [hS₂, ← hsum, z₁, zero_add])
    omega
  · have := hmin m₁ S₁ (by rw [hS₁, ← hsum, z₂, add_zero])
    omega
  · refine tsp_lattice hY hne hBY (c₁ := (m₁ : ℤ) + 1) (c₂ := (m₂ : ℤ) + 1) ?_ (by omega)
      (by omega) (hwdA m₁ S₁) (hwdA m₂ S₂) (hwdB m₁ S₁) (hwdB m₂ S₂)
      (by rw [hS₁, hS₂, hsum])
    rw [← hn]
    push_cast
    omega
lemma tsp_sum_range'_add {A : Type*} [AddCommMonoid A] (h : ℕ → A) (a l₁ l₂ : ℕ) :
    ((List.range' a (l₁ + l₂)).map h).sum =
      ((List.range' a l₁).map h).sum + ((List.range' (a + l₁) l₂).map h).sum := by
  rw [← List.range'_append_1, List.map_append, List.sum_append]
lemma tsp_sum_split4 {A : Type*} [AddCommMonoid A] (h : ℕ → A) (i x y : ℕ) :
    ((List.range' i (x + 1 + (y + 1))).map h).sum =
      h i + ((List.range' (i + 1) x).map h).sum +
        (h (i + (x + 1)) + ((List.range' (i + (x + 1) + 1) y).map h).sum) := by
  rw [tsp_sum_range'_add h i (x + 1) (y + 1)]
  simp only [List.range'_succ, List.map_cons, List.sum_cons]
lemma tsp_sum_period {A : Type*} [AddCommMonoid A] (h : ℕ → A) (N : ℕ)
    (hper : ∀ k, h (k + N) = h k) :
    ∀ a, ((List.range' a N).map h).sum = ((List.range' 0 N).map h).sum
  | 0 => rfl
  | a + 1 => by
    rw [← tsp_sum_period h N hper a]
    cases N with
    | zero => rfl
    | succ N =>
      rw [tsp_sum_range'_add h (a + 1) N 1, List.range'_succ (s := a) (n := N), List.map_cons,
        List.sum_cons]
      have e : ((List.range' (a + 1 + N) 1).map h).sum = h a := by
        rw [List.range'_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          show a + 1 + N = a + (N + 1) by omega, hper]
      rw [e]
      exact add_comm _ _
lemma tsp_sum_range'_zero {A : Type*} [AddCommMonoid A] (h : ℕ → A) :
    ∀ N : ℕ, ((List.range' 0 N).map h).sum = ∑ i : Fin N, h i
  | 0 => by simp
  | N + 1 => by
    rw [tsp_sum_range'_add h 0 N 1, tsp_sum_range'_zero h N, Fin.sum_univ_castSucc]
    simp
public def tspF {n : ℕ} (S : M.VFCurve n) (k : ℕ) : D × D :=
  (S.inC (Fin.ofNat (n + 1) k), S.outC (Fin.ofNat (n + 1) k))
lemma tspF_face {n : ℕ} (S : M.VFCurve n) (k : ℕ) :
    M.cornerFace (tspF S k).2 = M.cornerFace (tspF S (k + 1)).1 := by
  have e : Fin.ofNat (n + 1) (k + 1) = Fin.ofNat (n + 1) k + 1 := by
    apply Fin.ext
    rw [Fin.val_add]
    exact Nat.add_mod k 1 (n + 1)
  simp only [tspF, e]
  exact S.same_face _
lemma tspF_per {n : ℕ} (S : M.VFCurve n) (k : ℕ) : tspF S (k + (n + 1)) = tspF S k := by
  have e : Fin.ofNat (n + 1) (k + (n + 1)) = Fin.ofNat (n + 1) k :=
    Fin.ext (Nat.add_mod_right k (n + 1))
  simp only [tspF, e]
lemma tspF_val {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) :
    tspF S i.val = (S.inC i, S.outC i) := by
  have e : Fin.ofNat (n + 1) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [tspF, e]
lemma tspF_sc {n : ℕ} (S : M.VFCurve n) (k : ℕ) : M.σ.SameCycle (tspF S k).1 (tspF S k).2 :=
  S.same_vertex _
lemma tspF_chain {n : ℕ} (S : M.VFCurve n) (a len : ℕ) :
    tspChain M (M.cornerFace (tspF S a).1) ((List.range' a len).map (tspF S))
      (M.cornerFace (tspF S (a + len)).1) := by
  induction len generalizing a with
  | zero => exact rfl
  | succ len ih =>
    rw [List.range'_succ, List.map_cons, tspChain_cons]
    refine ⟨rfl, ?_⟩
    rw [tspF_face S a, show a + (len + 1) = a + 1 + len by omega]
    exact ih (a + 1)
lemma tspF_sum (τ : M.TorusCoords) {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    {n : ℕ} (S : M.VFCurve n) (a : ℕ) :
    (((List.range' a (n + 1)).map (tspF S)).map (tspK M G)).sum = τ.curveCls S := by
  rw [List.map_map, tsp_sum_period (tspK M G ∘ tspF S) (n + 1)
      (fun k => by simp only [Function.comp_apply, tspF_per]) a,
    tsp_sum_range'_zero, τ.curveCls_eq_sumG' S hG]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, tspF_val, tspK]
theorem isSimple_of_min_pf (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hBY : det XB Y = det XA Y) (hne : XB ≠ XA)
    {n : ℕ} (S : M.VFCurve n) (hS : τ.curveCls S = Y) (hn : ((n + 1 : ℕ) : ℤ) = det XA Y)
    (hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m) : S.IsSimple := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hsplit := tsp_split τ hY hwdA hwdB hBY hne hn hmin hG
  have hsum : ∀ a, (((List.range' a (n + 1)).map (tspF S)).map (tspK M G)).sum = Y :=
    fun a => (tspF_sum τ hG S a).trans hS
  have hmemsc : ∀ (a len : ℕ), ∀ p ∈ (List.range' a len).map (tspF S),
      M.σ.SameCycle p.1 p.2 := by
    intro a len p hp
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    exact tspF_sc S k
  have vkey : ∀ a b : ℕ, a < b → b ≤ n →
      M.vert (tspF S a).1 = M.vert (tspF S b).1 → False := by
    intro a b hab hbn hv
    have hsc := (M.vert_eq_iff _ _).1 hv
    have c1 := tspF_chain S (a + 1) (b - a - 1)
    rw [show a + 1 + (b - a - 1) = b by omega, ← tspF_face S a] at c1
    have c2 := tspF_chain S (b + 1) (n + a - b)
    rw [show b + 1 + (n + a - b) = a + (n + 1) by omega, tspF_per, ← tspF_face S b] at c2
    have hs := hsum a
    rw [List.map_map, show n + 1 = b - a - 1 + 1 + (n + a - b + 1) by omega, tsp_sum_split4,
      show a + (b - a - 1 + 1) = b by omega] at hs
    refine hsplit (((tspF S b).1, (tspF S a).2) :: (List.range' (a + 1) (b - a - 1)).map (tspF S))
      (((tspF S a).1, (tspF S b).2) :: (List.range' (b + 1) (n + a - b)).map (tspF S))
      (M.cornerFace (tspF S b).1) (M.cornerFace (tspF S a).1)
      (tspChain_cons.2 ⟨rfl, c1⟩) (tspChain_cons.2 ⟨rfl, c2⟩) ?_ ?_ ?_ (by simp) (by simp) ?_
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hsc.symm.trans (tspF_sc S a)
      · exact hmemsc _ _ p hp
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hsc.trans (tspF_sc S b)
      · exact hmemsc _ _ p hp
    · simp only [List.length_cons, List.length_map, List.length_range']
      omega
    · rw [← hs]
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_apply, tspK]
      abel
  have fkey : ∀ a b : ℕ, a < b → b ≤ n →
      M.cornerFace (tspF S a).2 = M.cornerFace (tspF S b).2 → False := by
    intro a b hab hbn hf
    have c1 := tspF_chain S (a + 1) (b - a)
    rw [show a + 1 + (b - a) = b + 1 by omega, ← tspF_face S b, ← hf, tspF_face S a] at c1
    have c2 := tspF_chain S (b + 1) (n + 1 - (b - a))
    rw [show b + 1 + (n + 1 - (b - a)) = a + 1 + (n + 1) by omega, tspF_per, ← tspF_face S b,
      ← hf, tspF_face S a] at c2
    have hs := hsum (a + 1)
    rw [List.map_map, show n + 1 = (b - a) + (n + 1 - (b - a)) by omega, tsp_sum_range'_add,
      show a + 1 + (b - a) = b + 1 by omega] at hs
    refine hsplit ((List.range' (a + 1) (b - a)).map (tspF S))
      ((List.range' (b + 1) (n + 1 - (b - a))).map (tspF S))
      (M.cornerFace (tspF S (a + 1)).1) (M.cornerFace (tspF S (a + 1)).1) c1 c2
      (hmemsc _ _) (hmemsc _ _) ?_ ?_ ?_ ?_
    · simp only [List.length_map, List.length_range']
      omega
    · simp only [List.length_map, List.length_range']
      omega
    · simp only [List.length_map, List.length_range']
      omega
    · rw [List.map_map, List.map_map]
      exact hs
  show Injective S.vertex ∧ Injective S.face
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · by_contra hij'
    have hne' : i.val ≠ j.val := fun h => hij' (Fin.ext h)
    have hv : ∀ k : Fin (n + 1), S.vertex k = M.vert (tspF S k.val).1 := fun k => by
      simp only [tspF_val, VFCurve.vertex]
    rw [hv, hv] at hij
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact vkey _ _ h (Nat.le_of_lt_succ j.isLt) hij
    · exact vkey _ _ h (Nat.le_of_lt_succ i.isLt) hij.symm
  · by_contra hij'
    have hne' : i.val ≠ j.val := fun h => hij' (Fin.ext h)
    have hv : ∀ k : Fin (n + 1), S.face k = M.cornerFace (tspF S k.val).2 := fun k => by
      simp only [tspF_val, VFCurve.face]
    rw [hv, hv] at hij
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact fkey _ _ h (Nat.le_of_lt_succ j.isLt) hij
    · exact fkey _ _ h (Nat.le_of_lt_succ i.isLt) hij.symm
end GNW.CMap.TorusCoords
end

-- === MOD 180: GNW.TorusTightSimple ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
theorem isSimple_of_min (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hBY : det XB Y = det XA Y) (hne : XB ≠ XA)
    {n : ℕ} (S : M.VFCurve n) (hS : τ.curveCls S = Y) (hn : ((n + 1 : ℕ) : ℤ) = det XA Y)
    (hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m) : S.IsSimple :=
  isSimple_of_min_pf τ hY hwdA hwdB hBY hne S hS hn hmin
theorem isSimple_of_card (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hBY : det XB Y = det XA Y) (hne : XB ≠ XA)
    {n : ℕ} (S : M.VFCurve n) (hS : τ.curveCls S = Y) (hn : ((n + 1 : ℕ) : ℤ) = det XA Y) :
    S.IsSimple :=
  isSimple_of_min τ hY hwdA hwdB hBY hne S hS hn fun m S' hS' => by
    have h := hwdA m S'
    rw [hS', ← hn] at h
    push_cast at h
    omega
end GNW.CMap.TorusCoords
end

-- === MOD 181: GNW.TorusPotentialPf ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
private def potWalk (M : CMap D) (A : Finset D) : M.Node → List M.Arc → Prop
  | _, [] => True
  | x, a :: W => a.src = x ∧ M.IsArc A a ∧ potWalk M A a.tgt W
private lemma potWalk_split {A : Finset D} (b : M.Arc) (V : List M.Arc) :
    ∀ (U : List M.Arc) (y : M.Node), potWalk M A y (U ++ b :: V) →
      U.map Arc.src ++ [b.src] = y :: U.map Arc.tgt ∧ (∀ u ∈ U, M.IsArc A u) ∧
        potWalk M A b.src (b :: V) := by
  intro U
  induction U with
  | nil =>
    intro y h
    simp only [List.nil_append, potWalk] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1
    exact ⟨rfl, by simp, rfl, h2, h3⟩
  | cons u U ih =>
    intro y h
    simp only [List.cons_append, potWalk] at h
    obtain ⟨rfl, hu, h'⟩ := h
    obtain ⟨hc, hU, hb⟩ := ih u.tgt h'
    refine ⟨?_, ?_, hb⟩
    · simp only [List.map_cons, List.cons_append, hc]
    · intro c hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact hu
      · exact hU c hc'
private lemma potWalk_reduce {A : Finset D} (w : M.Arc → ℤ)
    (hw : ∀ W : List M.Arc, M.IsSimpleClosedWalk A W → 0 ≤ (W.map w).sum) :
    ∀ (W : List M.Arc) (x : M.Node), potWalk M A x W →
      ∃ W', potWalk M A x W' ∧ (W'.map Arc.src).Nodup ∧ (W'.map w).sum ≤ (W.map w).sum := by
  intro W
  induction W with
  | nil => intro x _; exact ⟨[], trivial, List.nodup_nil, le_rfl⟩
  | cons a W ih =>
    intro x h
    simp only [potWalk] at h
    obtain ⟨rfl, ha, hW⟩ := h
    obtain ⟨W₁, h₁, hnd, hle⟩ := ih a.tgt hW
    by_cases hmem : a.src ∈ W₁.map Arc.src
    · obtain ⟨b, hb, hba⟩ := List.mem_map.1 hmem
      obtain ⟨U, V, rfl⟩ := List.append_of_mem hb
      obtain ⟨hchain, hU, hbV⟩ := potWalk_split b V U a.tgt h₁
      have hnd' : (U.map Arc.src ++ b.src :: V.map Arc.src).Nodup := by
        simpa only [List.map_append, List.map_cons] using hnd
      have hbU : b.src ∉ U.map Arc.src := by
        intro hin
        have h2 := (List.nodup_cons.1 (List.nodup_middle.1 hnd')).1
        exact h2 (List.mem_append_left _ hin)
      have hrot : (a :: U).rotate 1 = U ++ [a] := by
        simp
      have hsimple : M.IsSimpleClosedWalk A (a :: U) :=
        { ne_nil := List.cons_ne_nil _ _
          arc := by
            intro c hc
            rcases List.mem_cons.1 hc with rfl | hc
            · exact ha
            · exact hU c hc
          chain := by
            rw [hrot, List.map_append]
            show a.tgt :: U.map Arc.tgt = U.map Arc.src ++ [a.src]
            rw [← hba, hchain]
          nodup := by
            rw [List.map_cons]
            refine List.nodup_cons.2 ⟨?_, hnd'.sublist (List.sublist_append_left _ _)⟩
            rw [← hba]
            exact hbU }
      have h0 := hw _ hsimple
      refine ⟨b :: V, ?_, ?_, ?_⟩
      · rw [← hba]
        exact hbV
      · rw [List.map_cons]
        exact hnd'.sublist (List.sublist_append_right _ _)
      · simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append] at h0 hle ⊢
        linarith
    · refine ⟨a :: W₁, ⟨rfl, ha, h₁⟩, ?_, ?_⟩
      · rw [List.map_cons]
        exact List.nodup_cons.2 ⟨hmem, hnd⟩
      · simp only [List.map_cons, List.sum_cons]
        linarith
omit [Fintype D] [DecidableEq D] in
private lemma potWalk_sum_ge (w : M.Arc → ℤ) (B : ℤ) (hB : ∀ a, -B ≤ w a) :
    ∀ W : List M.Arc, -((W.length : ℤ) * B) ≤ (W.map w).sum
  | [] => by simp
  | a :: W => by
      have h1 := potWalk_sum_ge w B hB W
      have h2 := hB a
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      push_cast
      linarith
private noncomputable abbrev potArcFintype (M : CMap D) : Fintype M.Arc :=
  Fintype.ofEquiv (M.Node × Option D × M.Node)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun a => (a.src, a.lab, a.tgt)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
private def potWalkSet (M : CMap D) (A : Finset D) (w : M.Arc → ℤ) (x : M.Node) : Set ℤ :=
  {s | ∃ W, potWalk M A x W ∧ (W.map w).sum = s}
theorem exists_arcPotential_pf {A : Finset D} (w : M.Arc → ℤ)
    (hw : ∀ W : List M.Arc, M.IsSimpleClosedWalk A W → 0 ≤ (W.map w).sum) :
    ∃ P : M.Node → ℤ, ∀ a : M.Arc, M.IsArc A a → P a.src ≤ P a.tgt + w a := by
  classical
  let _inst : Fintype M.Arc := potArcFintype M
  obtain ⟨B, hB, hB0⟩ : ∃ B : ℤ, (∀ a, -B ≤ w a) ∧ 0 ≤ B := by
    refine ⟨∑ a : M.Arc, |w a|, fun a => ?_, Finset.sum_nonneg (fun a _ => abs_nonneg (w a))⟩
    have h1 : |w a| ≤ ∑ a : M.Arc, |w a| :=
      Finset.single_le_sum (f := fun a => |w a|) (fun a _ => abs_nonneg (w a))
        (Finset.mem_univ a)
    have h2 := neg_abs_le (w a)
    linarith
  have hne : ∀ x, (potWalkSet M A w x).Nonempty := fun x => ⟨0, [], trivial, rfl⟩
  have hbdd : ∀ x, BddBelow (potWalkSet M A w x) := by
    intro x
    refine ⟨-((Fintype.card M.Node : ℤ) * B), ?_⟩
    rintro s ⟨W, hW, rfl⟩
    obtain ⟨W', -, hnd, hle⟩ := potWalk_reduce w hw W x hW
    have hlen : W'.length ≤ Fintype.card M.Node := by
      simpa using hnd.length_le_card
    have h1 := potWalk_sum_ge w B hB W'
    have h2 : (W'.length : ℤ) * B ≤ (Fintype.card M.Node : ℤ) * B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hB0
    linarith
  refine ⟨fun x => sInf (potWalkSet M A w x), fun a ha => ?_⟩
  have hm := Int.csInf_mem (hne a.tgt) (hbdd a.tgt)
  obtain ⟨W, hW, hWs⟩ := hm
  have hmem : w a + (W.map w).sum ∈ potWalkSet M A w a.src :=
    ⟨a :: W, ⟨rfl, ha, hW⟩, by simp⟩
  have h := csInf_le (hbdd a.src) hmem
  show sInf (potWalkSet M A w a.src) ≤ sInf (potWalkSet M A w a.tgt) + w a
  linarith
end GNW.CMap
end

-- === MOD 182: GNW.TorusPotential ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
theorem exists_arcPotential {A : Finset D} (w : M.Arc → ℤ)
    (hw : ∀ W : List M.Arc, M.IsSimpleClosedWalk A W → 0 ≤ (W.map w).sum) :
    ∃ P : M.Node → ℤ, ∀ a : M.Arc, M.IsArc A a → P a.src ≤ P a.tgt + w a :=
  exists_arcPotential_pf w hw
end GNW.CMap
end

-- === MOD 153: GNW.TorusHamilton ===
section
namespace GNW
open SimpleGraph
private lemma isHamiltonianCycle_iff_isCycle_and_forall_mem_support_m153 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u : V} (p : G.Walk u u) :
    p.IsHamiltonianCycle ↔ p.IsCycle ∧ ∀ v, v ∈ p.support := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  refine and_congr_right fun hc => ⟨fun h v => List.mem_of_mem_tail (List.count_pos_iff.mp (by rw [h v]; omega)), fun h v => ?_⟩
  have hnd : p.support.tail.Nodup := hc.support_nodup
  have hmem : v ∈ p.support.tail := by
    have hv := h v
    cases p with
    | nil => exact (hc.ne_nil rfl).elim
    | cons hadj q =>
      rw [SimpleGraph.Walk.support_cons] at hv
      rw [SimpleGraph.Walk.support_cons, List.tail_cons]
      rcases List.mem_cons.mp hv with rfl | hq
      · exact SimpleGraph.Walk.end_mem_support q
      · exact hq
  exact List.count_eq_one_of_mem hnd hmem
theorem isHamiltonian_of_twoRegular {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) (hHG : H ≤ G) (h2 : ∀ v, (H.neighborSet v).ncard = 2)
    (hconn : H.Connected) : G.IsHamiltonian := by
  intro _
  obtain ⟨v⟩ := hconn.nonempty
  have hcyc : H.IsCycles := fun w _ => h2 w
  have hn : (H.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [h2 v]; norm_num
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk v) rfl hn
  refine ⟨v, p.mapLe hHG, ?_⟩
  rw [isHamiltonianCycle_iff_isCycle_and_forall_mem_support_m153]
  refine ⟨hp.mapLe hHG, fun w => ?_⟩
  have hw : w ∈ (H.connectedComponentMk v).supp := by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact hconn.preconnected w v
  rw [← hverts, Walk.mem_verts_toSubgraph] at hw
  simpa [Walk.mapLe, Walk.support_map] using hw
end GNW
end

-- === MOD 165: GNW.TorusSpanCyc ===
section
namespace GNW
open SimpleGraph CMap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem isHamiltonian_of_spanning_cyc (h4 : G.IsKVertexConnected 4) (ρ : G.RotationSystem)
    {A : Finset G.Dart} (hA : ρ.toCMap.IsFamily A)
    (hspan : ∀ v : ρ.toCMap.Vertex, ∃ d ∈ A, ρ.toCMap.vert d = v)
    (h1 : (ρ.toCMap.famCycles A).card = 1) : G.IsHamiltonian := by
  classical
  set M := ρ.toCMap with hMdef
  have hconnG : G.Connected := h4.connected (by norm_num)
  have hcard : 2 ≤ Nat.card V := by
    have h1 := h4.one_lt_card (by norm_num)
    rw [ENat.card_eq_coe_natCard V] at h1
    exact_mod_cast h1
  have hout : ∀ u : V, ∃ d ∈ A, d.fst = u := by
    intro u
    obtain ⟨w, huw⟩ := hconnG.exists_adj_of_two_le_card hcard u
    obtain ⟨d, hd, hdv⟩ := hspan (M.vert (⟨(u, w), huw⟩ : G.Dart))
    exact ⟨d, hd, (ρ.vert_eq_vert_iff d _).1 hdv⟩
  have hin : ∀ u : V, ∃ d ∈ A, d.snd = u := by
    intro u
    obtain ⟨d, hd, hdu⟩ := hout u
    obtain ⟨e, he, heu⟩ := (hA.exists_head_iff (M.vert d)).2 ⟨d, hd, rfl⟩
    exact ⟨e, he, by rw [← hdu]; exact (ρ.head_eq_vert_iff e d).1 heu⟩
  have out_uniq : ∀ d ∈ A, ∀ d' ∈ A, d.fst = d'.fst → d = d' := fun d hd d' hd' h =>
    hA.out_unique hd hd' ((ρ.vert_eq_vert_iff d d').2 h)
  have in_uniq : ∀ d ∈ A, ∀ d' ∈ A, d.snd = d'.snd → d = d' := by
    intro d hd d' hd' h
    apply hA.in_unique hd hd'
    obtain ⟨e, -, he⟩ := hout d.snd
    have h2 : M.head d = M.vert e := (ρ.head_eq_vert_iff d e).2 he.symm
    have h3 : M.head d' = M.vert e := (ρ.head_eq_vert_iff d' e).2 (h.symm.trans he.symm)
    rw [h2, h3]
  let R : V → V → Prop := fun u v => ∃ d ∈ A, d.fst = u ∧ d.snd = v
  let H : SimpleGraph V := SimpleGraph.fromRel R
  have hHG : H ≤ G := by
    intro u v huv
    rcases huv with ⟨-, ⟨d, -, rfl, rfl⟩ | ⟨d, -, rfl, rfl⟩⟩
    · exact d.adj
    · exact d.adj.symm
  have hnbr : ∀ u, (H.neighborSet u).ncard = 2 := by
    intro u
    obtain ⟨d, hd, hdu⟩ := hout u
    obtain ⟨e, he, heu⟩ := hin u
    have hne : d.snd ≠ e.fst := by
      intro h
      have : e = d.symm := by
        ext
        · simp [h]
        · simp [heu, hdu]
      apply hA.α_not_mem d hd
      have : M.α d = e := by rw [this]; rfl
      rw [this]; exact he
    have hset : H.neighborSet u = {d.snd, e.fst} := by
      ext v
      simp only [SimpleGraph.mem_neighborSet, H, SimpleGraph.fromRel_adj, R, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, ⟨d', hd', hfst, hsnd⟩ | ⟨d', hd', hfst, hsnd⟩⟩
        · left; rw [← hsnd, out_uniq d' hd' d hd (hfst.trans hdu.symm)]
        · right; rw [← hfst, in_uniq d' hd' e he (hsnd.trans heu.symm)]
      · rintro (rfl | rfl)
        · refine ⟨?_, Or.inl ⟨d, hd, hdu, rfl⟩⟩
          rw [← hdu]; exact d.adj.ne
        · refine ⟨?_, Or.inr ⟨e, he, rfl, heu⟩⟩
          rw [← heu]; exact e.adj.ne.symm
    rw [hset, Set.ncard_pair hne]
  have hstep : ∀ d ∈ A, H.Reachable d.fst (M.famNext A d).fst ∧ M.famNext A d ∈ A := by
    intro d hd
    have hex : ∃ e ∈ A, M.vert e = M.head d := by
      obtain ⟨e, he, h⟩ := (hA.exists_head_iff (M.head d)).1 ⟨d, hd, rfl⟩
      exact ⟨e, he, h⟩
    have hspec : M.famNext A d ∈ A ∧ M.vert (M.famNext A d) = M.head d := by
      unfold CMap.famNext
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    refine ⟨?_, hspec.1⟩
    have hfst : (M.famNext A d).fst = d.snd := ((ρ.head_eq_vert_iff d _).1 hspec.2.symm).symm
    rw [hfst]
    exact SimpleGraph.Adj.reachable ⟨d.adj.ne, Or.inl ⟨d, hd, rfl, rfl⟩⟩
  have hiter : ∀ d ∈ A, ∀ k : ℕ, H.Reachable d.fst ((M.famNext A)^[k] d).fst ∧
      (M.famNext A)^[k] d ∈ A := by
    intro d hd k
    induction k with
    | zero => exact ⟨SimpleGraph.Reachable.refl _, hd⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1', h2'⟩ := hstep _ ih.2
      exact ⟨ih.1.trans h1', h2'⟩
  have hconn : H.Connected := by
    have : Nonempty V := hconnG.nonempty
    refine ⟨fun u v => ?_⟩
    obtain ⟨du, hdu, rfl⟩ := hout u
    obtain ⟨dv, hdv, rfl⟩ := hout v
    have hcu : M.famCycle A du ∈ M.famCycles A := Finset.mem_image_of_mem _ hdu
    have hcv : M.famCycle A dv ∈ M.famCycles A := Finset.mem_image_of_mem _ hdv
    have heq : M.famCycle A dv = M.famCycle A du :=
      Finset.card_le_one.1 h1.le _ hcv _ hcu
    have hmem : dv ∈ M.famCycle A du := by
      rw [← heq]; unfold CMap.famCycle; simp only [Finset.mem_filter]
      exact ⟨hdv, 0, rfl⟩
    unfold CMap.famCycle at hmem
    simp only [Finset.mem_filter] at hmem
    obtain ⟨-, k, hk⟩ := hmem
    have := (hiter du hdu k).1
    rw [hk] at this
    exact this
  exact isHamiltonian_of_twoRegular G H hHG hnbr hconn
end GNW
end

-- === MOD 186: GNW.TorusFiveData ===
section
namespace GNW.CMap.TorusCoords
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
public structure FiveData (ρ : G.RotationSystem) (τ : ρ.toCMap.TorusCoords) where
  h4 : G.IsKVertexConnected 4
  hnp : ¬ G.IsPlanar
  hT : ρ.toCMap.IsTorus
  hτ : τ.IsGood
  hZ : τ.ZeroClassBd
  A : Finset G.Dart
  B : Finset G.Dart
  hA : ρ.toCMap.IsFamily A
  hB : ρ.toCMap.IsFamily B
  hAspan : ∀ v : ρ.toCMap.Vertex, ∃ d ∈ A, ρ.toCMap.vert d = v
  a : ℤ × ℤ
  b : ℤ × ℤ
  ha : Lattice.Primitive a
  hb : Lattice.Primitive b
  hcA : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a
  hcB : ∀ C ∈ ρ.toCMap.famCycles B, τ.cls C = b
  k : ℕ
  ℓ : ℕ
  hk : (ρ.toCMap.famCycles A).card = k
  hℓ : (ρ.toCMap.famCycles B).card = ℓ
  hk2 : 2 ≤ k
  hℓ2 : 2 ≤ ℓ
  n : ℕ
  S : ρ.toCMap.VFCurve n
  hS : S.IsSimple
  hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)
  hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S)
  hd : τ.cls A - τ.cls B = τ.curveCls S
  hmax : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' →
    det (τ.cls A') (τ.curveCls S) ≤ det (τ.cls A) (τ.curveCls S)
  hedge : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' →
    det (τ.cls A') (τ.curveCls S) = det (τ.cls A) (τ.curveCls S) →
    τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B
  T : ℤ × ℤ
  hTΓ : det T (τ.curveCls S) = 1
  hσk : (k : ℤ) ≤ det (τ.cls A) T
  hβ : (k : ℤ) + ℓ - 1 ≤ (n + 1 : ℤ) - det (τ.cls A) T
  n' : ℕ
  S' : ρ.toCMap.VFCurve n'
  hS' : S'.IsSimple
  hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S')
  hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0
  hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
    a₀ ≤ n + 1 - k
end GNW.CMap.TorusCoords
end

namespace OMA.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1

open GNW CMap CMap.TorusCoords SimpleGraph

/-- 反转旋转系统给出同调多边形的镜像。 -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus)
    {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood) (hZ : τ.ZeroClassBd),
    ∃ (ρm : G.RotationSystem) (_ : ρm.toCMap.IsTorus) (τm : ρm.toCMap.TorusCoords),
      τm.IsGood ∧ τm.ZeroClassBd ∧ CMap.TorusCoords.famW τm = (CMap.TorusCoords.famW τ).image Lattice.mirror

/-- 只考虑选定方向后可能出现的四种边。 -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
    G.IsKVertexConnected 4 → ¬ G.IsPlanar → ∀ (ρ : G.RotationSystem), ρ.toCMap.IsTorus →
    ∀ {τ : ρ.toCMap.TorusCoords}, τ.IsGood → τ.ZeroClassBd → ∀ E : Lattice.EdgeSetup (famW τ),
    let N := Lattice.sMax (famW τ) E.Γ
    (E.k = 1 ∨ (2 * E.k ≤ N ∧ 2 ≤ E.d) ∨
      (E.k = N ∧ E.ℓ = N ∧ 2 ≤ N) ∨
      (E.d = 1 ∧ 2 ≤ E.k ∧ 2 ≤ E.ℓ ∧ ∃ T, Lattice.det T E.Γ = 1 ∧
        E.k ≤ Lattice.det E.A T ∧ E.k + E.ℓ - 1 ≤ N - Lattice.det E.A T)) → G.IsHamiltonian

theorem main : H1 → H2 → OMA.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1.H2 := by
  intro reflect solve V _ _ G _ h4 hnp ρ hT τ hτ hZ E
  classical
  have transfer : ∀ (σ : G.RotationSystem), σ.toCMap.IsTorus →
      ∀ {υ : σ.toCMap.TorusCoords}, υ.IsGood → υ.ZeroClassBd →
      ∀ {W : Finset (ℤ × ℤ)}, famW υ = W → ∀ E : Lattice.EdgeSetup W,
      let N := Lattice.sMax W E.Γ
      (E.k = 1 ∨ (2 * E.k ≤ N ∧ 2 ≤ E.d) ∨
        (E.k = N ∧ E.ℓ = N ∧ 2 ≤ N) ∨
        (E.d = 1 ∧ 2 ≤ E.k ∧ 2 ≤ E.ℓ ∧ ∃ T, Lattice.det T E.Γ = 1 ∧
          E.k ≤ Lattice.det E.A T ∧ E.k + E.ℓ - 1 ≤ N - Lattice.det E.A T)) → G.IsHamiltonian := by
    intro σ hs υ hυ hz W hw
    subst W
    exact solve h4 hnp σ hs hυ hz
  obtain ⟨ρm, hTm, τm, hτm, hZm, hmirW⟩ := reflect ρ hT hτ hZ
  obtain ⟨E', hE'Γ, hE'A, hE'B, hE'd, hE'k, hE'ℓ⟩ := E.swap
  have hNm : Lattice.sMax ((CMap.TorusCoords.famW τ).image Lattice.mirror) E'.Γ =
      Lattice.sMax (CMap.TorusCoords.famW τ) E.Γ := by
    rw [hE'Γ, Lattice.sMax_mirror]
  have hkN : E.k ∣ Lattice.sMax (CMap.TorusCoords.famW τ) E.Γ := by
    refine ⟨Lattice.det E.a E.Γ, ?_⟩
    rw [← E.A_max, E.A_eq, Lattice.det_smul_left]
  have hℓN : E.ℓ ∣ Lattice.sMax (CMap.TorusCoords.famW τ) E.Γ := by
    refine ⟨Lattice.det E.b E.Γ, ?_⟩
    rw [← E.B_max, E.B_eq, Lattice.det_smul_left]
  by_cases hk1 : E.k = 1
  · exact solve h4 hnp ρ hT hτ hZ E (Or.inl hk1)
  by_cases hℓ1 : E.ℓ = 1
  · exact transfer ρm hTm hτm hZm hmirW E'
      (Or.inl (hE'k.trans hℓ1))
  have hk2 : 2 ≤ E.k := by have := E.k_pos; omega
  have hℓ2 : 2 ≤ E.ℓ := by have := E.ℓ_pos; omega
  by_cases hd1 : E.d = 1
  · obtain ⟨W', S', T, hW', hNS', hd', hkℓ, hT1, hσ, hβ⟩ := E.choose_end hd1 hk2 hℓ2
    have hk2' : 2 ≤ S'.k := by rcases hkℓ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> assumption
    have hℓ2' : 2 ≤ S'.ℓ := by rcases hkℓ with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] <;> assumption
    rcases hW' with hW' | hW'
    · exact transfer ρ hT hτ hZ hW'.symm S'
        (Or.inr (Or.inr (Or.inr ⟨hd', hk2', hℓ2', T, hT1, hσ, hβ⟩)))
    · exact transfer ρm hTm hτm hZm (hmirW.trans hW'.symm) S'
        (Or.inr (Or.inr (Or.inr ⟨hd', hk2', hℓ2', T, hT1, hσ, hβ⟩)))
  have hd2 : 2 ≤ E.d := by have := E.d_pos; omega
  by_cases hrk : 2 * E.k ≤ Lattice.sMax (CMap.TorusCoords.famW τ) E.Γ
  · exact solve h4 hnp ρ hT hτ hZ E (Or.inr (Or.inl ⟨hrk, hd2⟩))
  by_cases hrℓ : 2 * E.ℓ ≤ Lattice.sMax (CMap.TorusCoords.famW τ) E.Γ
  · refine transfer ρm hTm hτm hZm hmirW E'
      (Or.inr (Or.inl ⟨?_, ?_⟩))
    · rw [hE'k, hNm]; exact hrℓ
    · rw [hE'd]; exact hd2
  have hkeq : E.k = Lattice.sMax (CMap.TorusCoords.famW τ) E.Γ := by
    obtain ⟨r, hr⟩ := hkN
    have hpos := E.N_pos
    have hrpos : 0 < r := by
      by_contra h
      push_neg at h
      have : E.k * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos E.k_pos.le h
      rw [← hr] at this; omega
    have hr1 : r = 1 := by
      by_contra hne
      have hr2 : 2 ≤ r := by omega
      apply hrk; rw [hr]; nlinarith [E.k_pos]
    rw [hr, hr1, mul_one]
  have hℓeq : E.ℓ = Lattice.sMax (CMap.TorusCoords.famW τ) E.Γ := by
    obtain ⟨r, hr⟩ := hℓN
    have hpos := E.N_pos
    have hrpos : 0 < r := by
      by_contra h
      push_neg at h
      have : E.ℓ * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos E.ℓ_pos.le h
      rw [← hr] at this; omega
    have hr1 : r = 1 := by
      by_contra hne
      have hr2 : 2 ≤ r := by omega
      apply hrℓ; rw [hr]; nlinarith [E.ℓ_pos]
    rw [hr, hr1, mul_one]
  exact solve h4 hnp ρ hT hτ hZ E
    (Or.inr (Or.inr (Or.inl ⟨hkeq, hℓeq, by rw [← hkeq]; exact hk2⟩)))

end OMA.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1
