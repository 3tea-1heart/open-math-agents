import OMAStatements.S_mo_514413
import Mathlib
-- Credit: @pankajarm

namespace OMA.R87W8G

open OMA.S_mo_514413

theorem invW_append (u v : List Lit) : invW (u ++ v) = invW v ++ invW u := by
  simp [invW]

theorem invW_cons (l : Lit) (t : List Lit) : invW (l :: t) = invW t ++ [l.inv] := by
  simp [invW]

theorem invW_invW (w : List Lit) : invW (invW w) = w := by
  have : Lit.inv ∘ Lit.inv = id := funext fun l => by cases l <;> rfl
  simp [invW, List.map_reverse, this]

theorem cancel_right (w : List Lit) : ArtinEq (w ++ invW w) [] := by
  induction w with
  | nil => exact .refl _
  | cons l t ih =>
    have h := (ArtinEq.refl [l]).congr_append (ih.congr_append (.refl [l.inv]))
    simp [invW_cons] at h ⊢
    refine h.trans ?_
    cases l
    exacts [.cancel_pn _, .cancel_np _]

theorem cancel_left (w : List Lit) : ArtinEq (invW w ++ w) [] := by
  simpa only [invW_invW] using cancel_right (invW w)

theorem inv_of_eq {u v : List Lit} (h : ArtinEq u v) : ArtinEq (invW u) (invW v) := by
  have h1 := (ArtinEq.refl (invW u)).congr_append (cancel_right v)
  have h2 := (ArtinEq.refl (invW u)).congr_append (h.symm.congr_append (.refl (invW v)))
  have h3 := (cancel_left u).congr_append (.refl (invW v))
  simp at h1 h2 h3
  exact h1.symm.trans (h2.trans h3)

theorem phiW_append (u v : List Lit) : phiW (u ++ v) = phiW u ++ phiW v := by
  simp [phiW]

theorem phiW3 (w : List Lit) : phiW (phiW (phiW w)) = w := by
  simp only [phiW, List.map_map]
  exact List.map_id'' (fun l => by rcases l with g|g <;> cases g <;> rfl) _

theorem phiW_invW (w : List Lit) : phiW (invW w) = invW (phiW w) := by
  simp only [phiW, invW, List.map_reverse, List.map_map]
  congr 2
  funext l
  cases l <;> rfl

theorem phi_resp {u v : List Lit} (h : ArtinEq u v) : ArtinEq (phiW u) (phiW v) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr_append _ _ ih1 ih2 => simpa only [phiW_append] using ih1.congr_append ih2
  | cancel_pn g => exact .cancel_pn _
  | cancel_np g => exact .cancel_np _
  | @braid x y h => exact .braid fun e => h (by revert e; cases x <;> cases y <;> decide)

theorem phi_ker (w : List Lit) : ArtinEq (phiW w) [] ↔ ArtinEq w [] :=
  ⟨fun h => phiW3 w ▸ phi_resp (phi_resp h), phi_resp⟩

theorem expSum_append (u v : List Lit) : expSum (u ++ v) = expSum u + expSum v := by
  induction u with
  | nil => simp [expSum]
  | cons l t ih => cases l <;> simp [expSum, ih] <;> ring

theorem expSum_invW (w : List Lit) : expSum (invW w) = - expSum w := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    rw [invW_cons, expSum_append, ih]
    cases l <;> simp [expSum, Lit.inv]

theorem expSum_phiW (w : List Lit) : expSum (phiW w) = expSum w := by
  induction w with
  | nil => rfl
  | cons l t ih => cases l <;> simp_all [phiW, phiLit, expSum]

theorem S3_assoc (a b c : S3) : S3.mul (S3.mul a b) c = S3.mul a (S3.mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem toS3_append (u v : List Lit) : toS3 (u ++ v) = S3.mul (toS3 u) (toS3 v) := by
  induction u with
  | nil => rfl
  | cons l t ih => cases l <;> simp only [List.cons_append, toS3, ih, S3_assoc]

def sinv : S3 → S3 | .r1 => .r2 | .r2 => .r1 | x => x

theorem toS3_invW (w : List Lit) : toS3 (invW w) = sinv (toS3 w) := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    rw [invW_cons, toS3_append, ih]
    rcases l with g|g <;> cases g <;> simp only [Lit.inv, toS3, toS3Gen] <;> cases toS3 t <;> rfl

def cf : S3 → S3 | .s01 => .s12 | .s12 => .s02 | .s02 => .s01 | x => x

theorem toS3_phiW (w : List Lit) : toS3 (phiW w) = cf (toS3 w) := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    change toS3 (phiLit l :: phiW t) = _
    rcases l with g|g <;> cases g <;> simp only [phiLit, phiGen, toS3, toS3Gen, ih] <;> cases toS3 t <;> rfl

def par : S3 → Int | .e => 0 | .r1 => 0 | .r2 => 0 | _ => 1

theorem par_toS3 (w : List Lit) : par (toS3 w) = expSum w % 2 := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    have key : ∀ g x, par (S3.mul (toS3Gen g) x) = 1 - par x := by
      intro g x; cases g <;> cases x <;> rfl
    cases l <;> simp only [toS3, expSum, key, ih] <;> omega

theorem part1 (u v : List Lit) (h : ArtinEq u v) :
    expSum u = expSum v ∧ toS3 u = toS3 v ∧ ArtinEq (phiW u) (phiW v) := by
  refine ⟨?_, ?_, phi_resp h⟩ <;> induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr_append _ _ ih1 ih2 => simp only [expSum_append, toS3_append, ih1, ih2]
  | cancel_pn g => cases g <;> rfl
  | cancel_np g => cases g <;> rfl
  | @braid x y _ => cases x <;> cases y <;> rfl

theorem psiW_append (α u v : List Lit) : psiW α (u ++ v) = psiW α u ++ psiW α v := by
  induction u with
  | nil => rfl
  | cons l t ih => cases l <;> simp [psiW, ih]

theorem psiW_invW (α w : List Lit) : psiW α (invW w) = invW (psiW α w) := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    rw [invW_cons, psiW_append, ih]
    cases l <;> simp [psiW, Lit.inv, invW_append, invW_invW]

theorem psiW_phiW (α w : List Lit) : psiW α (phiW w) = phiW (psiW α w) := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    change psiW α (phiLit l :: phiW t) = _
    rcases l with g|g <;> cases g <;> simp [psiW, psiGen, phiLit, phiGen, phiW_append, phiW3, phiW_invW, ih]

theorem psi_resp (α : List Lit) (hB : BraidCond α) {u v : List Lit} (h : ArtinEq u v) :
    ArtinEq (psiW α u) (psiW α v) := by
  simp only [BraidCond, List.append_assoc] at hB
  have h1 := phi_resp hB
  simp only [phiW_append] at h1
  have h2 := phi_resp h1
  simp only [phiW_append, phiW3] at h2
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr_append _ _ ih1 ih2 => simpa only [psiW_append] using ih1.congr_append ih2
  | cancel_pn g => simpa [psiW] using cancel_right _
  | cancel_np g => simpa [psiW] using cancel_left _
  | @braid x y h =>
    simp only [psiW, psiGen, List.append_nil]
    cases x <;> cases y <;> first | exact absurd rfl h | skip
    exacts [hB, h2.symm, hB.symm, h1, h2, h1.symm]

def T : S3 → S3 → S3 | .s12 => cf | .s02 => cf ∘ cf | _ => id

theorem toS3_psiW (α w : List Lit) (hs : par (toS3 α) = 1) :
    toS3 (psiW α w) = T (toS3 α) (toS3 w) := by
  have hg (g) : toS3 (psiGen α g) = T (toS3 α) (toS3Gen g) := by
    revert hs
    cases g <;> simp only [psiGen, toS3_phiW] <;> cases toS3 α <;> decide
  induction w with
  | nil => cases toS3 α <;> rfl
  | cons l t ih =>
    rcases l with g|g <;> simp only [psiW, toS3, toS3_append, toS3_invW, hg, ih] <;>
      cases toS3 α <;> cases g <;> cases toS3 t <;> rfl

theorem good (l : Lit) : BraidCond [l] ∧ ∀ w, InKerPsi [l] w ↔ ArtinEq w [] := by
  have hP (g : Gen) : BraidCond [.pos g] := .braid (by cases g <;> decide)
  have hB (l : Lit) : BraidCond [l] := by
    rcases l with g|g
    exacts [hP g, inv_of_eq (hP g)]
  refine ⟨hB l, fun w => ⟨fun h => ?_, psi_resp _ (hB l)⟩⟩
  obtain ⟨g, hg⟩ : ∃ g, l = .pos g ∨ l = .neg g := by cases l <;> simp
  have hm : ∀ w, psiW (psiGen [l] g) (psiW [l] w) = w := by
    intro w
    induction w with
    | nil => rfl
    | cons x t ih =>
      rw [show x :: t = [x] ++ t from rfl, psiW_append, psiW_append, ih]
      congr 1
      rcases hg with rfl | rfl <;> cases g <;> rcases x with y|y <;> cases y <;> rfl
  exact hm w ▸ psi_resp (psiGen [l] g) (by cases g <;> exact hB _) h

end OMA.R87W8G

open OMA.R87W8G OMA.S_mo_514413 in
theorem OMA.solution : type_of% @OMA.S_mo_514413.main := by
  refine ⟨part1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hB
    refine ⟨fun _ _ => psi_resp α hB, psiW_append α, fun w => psiW_phiW α w ▸ .refl _,
      .refl _, fun u v hu hv => ?_, fun w hw => ?_, fun g w hw => ?_, fun w => ?_⟩
    · simpa [InKerPsi, psiW_append] using hu.congr_append hv
    · have := inv_of_eq hw
      rwa [← psiW_invW] at this
    · have := ((ArtinEq.refl (psiW α g)).congr_append hw).congr_append (.refl (invW (psiW α g)))
      simp [InKerPsi, psiW_append, psiW_invW] at this ⊢
      exact this.trans (cancel_right _)
    · simp only [InKerPsi, psiW_phiW]
      exact phi_ker _
  · intro α _
    have hE : ∀ w, expSum (psiW α w) = expSum α * expSum w := by
      intro w
      induction w with
      | nil => simp [psiW, expSum]
      | cons l t ih =>
        rcases l with g|g <;> cases g <;>
          simp [psiW, psiGen, expSum_append, expSum_phiW, expSum_invW, ih, expSum] <;> ring
    refine ⟨hE, fun h0 => ?_⟩
    have key : ∀ w, InKerPsi α w → expSum w = 0 := fun w hw =>
      (mul_eq_zero.mp ((hE w).symm.trans (part1 _ _ hw).1)).resolve_left h0
    exact ⟨key, fun hw => absurd (key _ hw) (by decide)⟩
  · intro α _ hodd
    have hs : par (toS3 α) = 1 := by rw [par_toS3]; omega
    have key : ∀ w, InKerPsi α w → toS3 w = S3.e := by
      intro w hw
      have := (part1 _ _ hw).2.1
      rw [toS3_psiW α w hs] at this
      revert this
      cases toS3 α <;> cases toS3 w <;> decide
    exact ⟨key, fun hw => absurd (key _ hw) (by decide)⟩
  · intro α _ hev
    have hs : par (toS3 α) = 0 := by rw [par_toS3]; omega
    show toS3 (α ++ (invW (phiW α) ++ [])) = _
    simp only [List.append_nil, toS3_append, toS3_invW, toS3_phiW]
    revert hs
    cases toS3 α <;> decide
  · refine ⟨.refl _, fun w => ?_⟩
    have : psiW [] w = [] := by
      induction w with
      | nil => rfl
      | cons l t ih => rcases l with g|g <;> cases g <;> exact ih
    unfold InKerPsi; rw [this]; constructor
  · intro α hα
    fin_cases hα <;> exact good _
