import OMAStatements.S_mo_239330
import Mathlib
-- Credit: @pankajarm

section
open OMA.S_mo_239330
namespace OMA.X239330

abbrev acg {R E : Type} (L : LieAlgAct R E) : AddCommGroup R :=
  { @AddGroup.ofLeftAxioms R ⟨L.rAdd⟩ ⟨L.rNeg⟩ ⟨L.rZero⟩ L.rAdd_assoc L.rZero_add
      (fun a => (L.rAdd_comm _ _).trans (L.rAdd_neg a)) with
    add_comm := L.rAdd_comm }

variable {R E : Type} {L : LieAlgAct R E}

theorem rA (a b : R) : letI := acg L; L.rAdd a b = a + b := rfl

theorem rN (a : R) : letI := acg L; L.rNeg a = -a := rfl

theorem rZ : letI := acg L; L.rZero = 0 := rfl

theorem act0 (X : E) : letI := acg L; L.act X 0 = 0 :=
  letI := acg L; map_zero (AddMonoidHom.mk' (L.act X) (L.act_add_right X))

theorem split (S : Splitting L) (g : SymForm L) (Y Z : E) :
    g.val Y Z = L.rAdd (g.val (S.projH Y) Z) (g.val (S.projV Y) Z) := by
  rw [← g.add_left, S.decomp]

theorem horiz_projH (S : Splitting L) (X : E) : IsHoriz S (S.projH X) :=
  ⟨S.projH_idem X, S.projV_projH X⟩

theorem vert_projV (S : Splitting L) (X : E) : IsVert S (S.projV X) :=
  ⟨S.projV_idem X, S.projH_projV X⟩

theorem kos_XXV (S : Splitting L) (g : SymForm L)
    (hp : ∀ X V, IsHoriz S X → IsVert S V → g.val X V = L.rZero)
    {X V : E} (hX : IsHoriz S X) (hV : IsVert S V) :
    koszul L g X X V = L.rNeg (lieDerivH L S g V X X) := by
  let _ := acg L
  simp only [koszul, lieDerivH, rSub, hp X V hX hV, L.bracket_self, g.zero_left, L.bracket_skew V X,
    g.neg_left, split S g (L.bracket V X), g.symm (S.projV _), hp _ _ hX (vert_projV S _),
    g.symm X (S.projH _), rA, rN, rZ, act0]
  abel

theorem kos_UVX (S : Splitting L) (g : SymForm L)
    (hp : ∀ X V, IsHoriz S X → IsVert S V → g.val X V = L.rZero)
    (hinv : IsInvolutive S)
    {U V X : E} (hU : IsVert S U) (hV : IsVert S V) (hX : IsHoriz S X) :
    koszul L g U V X = L.rNeg (lieDerivV L S g X U V) := by
  let _ := acg L
  simp only [koszul, lieDerivV, rSub, g.symm V X, g.symm U X, g.symm (L.bracket U V), hp X V hX hV,
    hp X U hX hU, hp X _ hX (hinv U V hU hV), L.bracket_skew X U, L.bracket_skew X V, g.neg_left,
    split S g (L.bracket X _), hp _ _ (horiz_projH S _) hU, hp _ _ (horiz_projH S _) hV,
    g.symm (S.projV (L.bracket X V)), rA, rN, rZ, act0]
  abel

theorem Q_add_left (S : Splitting L) (h : SymForm L) (V X Y Z : E) :
    lieDerivH L S h V (L.eAdd X Y) Z =
      L.rAdd (lieDerivH L S h V X Z) (lieDerivH L S h V Y Z) := by
  let _ := acg L
  simp only [lieDerivH, rSub, h.add_left, L.act_add_right, L.bracket_skew _ V, L.bracket_add_left,
    S.projH_neg, S.projH_add, h.neg_left]
  simp only [rA, rN]
  abel

theorem Q_symm (S : Splitting L) (h : SymForm L) (V X Y : E) :
    lieDerivH L S h V X Y = lieDerivH L S h V Y X := by
  unfold lieDerivH rSub
  rw [h.symm Y X, h.symm (S.projH (L.bracket V Y)) X, h.symm Y (S.projH (L.bracket V X))]
  let _ := acg L
  exact add_right_comm _ _ _

theorem polar (S : Splitting L) (h : SymForm L) (V : E)
    (hzero : ∀ X, IsHoriz S X → lieDerivH L S h V X X = L.rZero)
    (X Y : E) (hX : IsHoriz S X) (hY : IsHoriz S Y) :
    lieDerivH L S h V X Y = L.rZero := by
  have h2 := horiz_projH S (L.eAdd X Y)
  rw [S.projH_add, hX.1, hY.1] at h2
  have h1 := hzero _ h2
  let _ := acg L
  rw [Q_add_left, Q_symm S h V X, Q_symm S h V Y, Q_add_left, Q_add_left, hzero X hX, hzero Y hY,
    Q_symm S h V Y X] at h1
  simp only [rA, rZ, zero_add, add_zero] at h1
  exact L.rTwo_cancel _ h1

end OMA.X239330

open OMA.X239330 in
theorem OMA.solution : type_of% @OMA.S_mo_239330.main := by
  intro R E L D H h hT hP hmul
  let _ := acg L
  constructor
  · rintro ⟨S, g, hAd, hInv, hTg, hPg, hgh, hperp, hBL, hTG⟩
    have hp := fun X V (hX : IsHoriz S X) => hperp X V ((hAd.1 X).1 hX)
    have hag := fun X Y (hX : IsHoriz S X) (hY : IsHoriz S Y) =>
      hgh X Y ((hAd.1 X).1 hX) ((hAd.1 Y).1 hY)
    refine ⟨S, hAd, hInv, fun V X Y hV => polar S h V (fun X hX => ?_) X Y, g, hTg,
      fun p X _ => hPg p X trivial, fun X U V hX hU hV =>
      neg_eq_zero.mp ((kos_UVX S g hp hInv hU hV hX).symm.trans (hTG U V X hU hV hX))⟩
    have := neg_eq_zero.mp ((kos_XXV S g hp hX hV).symm.trans (hBL X V hX hV))
    simpa only [lieDerivH, hag, hX, horiz_projH, rZ] using this
  · rintro ⟨S, hAd, hInv, hTI, v, hTv, hPv, hHP⟩
    have hpo : ∀ X V, IsHoriz S X → IsVert S V → (orthSum S h v).val X V = L.rZero := fun X V hX hV => by
      simp only [orthSum, hX.2, hV.2, v.zero_left, h.symm _ L.eZero, h.zero_left, L.rZero_add]
    have hagH : ∀ X Y, IsHoriz S X → IsHoriz S Y → (orthSum S h v).val X Y = h.val X Y := fun X Y hX hY => by
      simp only [orthSum, hX.1, hX.2, hY.1, v.zero_left, rA, rZ, add_zero]
    have hagV : ∀ X Y, IsVert S X → IsVert S Y → (orthSum S h v).val X Y = v.val X Y := fun X Y hX hY => by
      simp only [orthSum, hX.1, hX.2, hY.1, h.zero_left, L.rZero_add]
    refine ⟨S, orthSum S h v, hAd, hInv, ⟨fun a X Y => ?_, fun p X Y hz => ?_⟩, fun p X _ hz => ?_,
      fun X Y hX hY => hagH X Y ((hAd.1 X).2 hX) ((hAd.1 Y).2 hY),
      fun X V hX => hpo X V ((hAd.1 X).2 hX), fun X V hX hV => ?_, fun U V X hU hV hX => ?_⟩
    · simp only [orthSum, hAd.2.1, hAd.2.2.1, hT.1, hTv.1, hmul]
    · simp only [orthSum, D.add, hT.2 p _ _ (hAd.2.2.2 p X hz).1, hTv.2 p _ _ (hAd.2.2.2 p X hz).2,
        add_zero]
    · have a1 := hP p _ ((hAd.1 _).1 (horiz_projH S X))
      have a2 := hPv p _ (vert_projV S X)
      simp only [orthSum, D.add]
      by_cases h1 : D.zeroAt p (S.projH X)
      · rw [hT.2 p _ _ h1, zero_add]
        exact a2 fun h2 => hz (S.decomp X ▸ D.vanish p _ _ h1 h2)
      by_cases h2 : D.zeroAt p (S.projV X)
      · rw [hTv.2 p _ _ h2, add_zero]
        exact a1 h1
      exact add_pos (a1 h1) (a2 h2)
    · simp only [kos_XXV S _ hpo hX hV, lieDerivH, hagH, hX, horiz_projH]
      exact (congrArg L.rNeg (hTI V X X hV hX hX)).trans neg_zero
    · simp only [kos_UVX S _ hpo hInv hU hV hX, lieDerivV, hagV, hU, hV, vert_projV]
      exact (congrArg L.rNeg (hHP X U V hX hU hV)).trans neg_zero

end
