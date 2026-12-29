import OMAStatements.S_mo_99853
import Mathlib.Data.Nat.Init
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Push

open OMA.S_mo_99853

namespace OMA.P_mo_99853

def ls : Game → List Game
  | .mk l _ => l
def rs : Game → List Game
  | .mk _ r => r

theorem winL (g : Game) : LeftWinsGame g ↔ ∃ a ∈ ls g, ∀ b ∈ rs a, LeftWinsGame b := by
  cases g with
  | mk l r =>
    constructor
    · intro h
      cases h with
      | intro h1 h2 => exact ⟨_, h1, h2⟩
    · rintro ⟨⟨al, ar⟩, h1, h2⟩
      exact .intro h1 h2

theorem winR (g : Game) : RightWinsGame g ↔ ∃ a ∈ rs g, ∀ b ∈ ls a, RightWinsGame b := by
  cases g with
  | mk l r =>
    constructor
    · intro h
      cases h with
      | intro h1 h2 => exact ⟨_, h1, h2⟩
    · rintro ⟨⟨al, ar⟩, h1, h2⟩
      exact .intro h1 h2

theorem moveMem {V A : Type} (l : List (V × Nat)) (b : Nat)
    (f : V → Nat → A) (a : A) :
    a ∈ l.filterMap (fun (v,c) => if c ≤ b then some (f v c) else none) ↔
    ∃ v c, (v,c) ∈ l ∧ c ≤ b ∧ f v c = a := by
  simp only [List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨v,c,h,e⟩
    split at e
    · exact ⟨v,c,h,by assumption,Option.some.inj e⟩
    · contradiction
  · rintro ⟨v,c,h,hc,rfl⟩
    exact ⟨v,c,h,by simp [hc]⟩

theorem moveMap {V A D : Type} (l : List (V × Nat)) (b : Nat)
    (f : V → Nat → A) (j : A → D) (a : D) :
    a ∈ (l.filterMap (fun (v,c) => if c ≤ b then some (f v c) else none)).map j ↔
    ∃ v c, (v,c) ∈ l ∧ c ≤ b ∧ j (f v c) = a := by
  simp only [List.mem_map, moveMem]
  constructor
  · rintro ⟨_, ⟨v,c,h,hc,rfl⟩,rfl⟩
    exact ⟨v,c,h,hc,rfl⟩
  · rintro ⟨v,c,h,hc,rfl⟩
    exact ⟨_, ⟨v,c,h,hc,rfl⟩, rfl⟩


-- Pull existential and universal choices back along a move list.
section
variable {V : Type} {M : List (V × Nat)} {L : List Game} {b : Nat}
  {f : V → Nat → Game} {P : V → Nat → Prop} {Q : Game → Prop}
  (m : ∀ a, a ∈ L ↔ ∃ v c, (v,c) ∈ M ∧ c ≤ b ∧ f v c = a)
  (e : ∀ v c, (v,c) ∈ M → (P v c ↔ Q (f v c)))
include m e

theorem pullEx : (∃ v c, ∃ _ : (v,c) ∈ M, c ≤ b ∧ P v c) ↔ ∃ a ∈ L, Q a := by
  constructor
  · rintro ⟨v,c,h,d,p⟩
    exact ⟨_,(m _).2 ⟨v,c,h,d,rfl⟩,(e v c h).1 p⟩
  · rintro ⟨a,ha,q⟩
    obtain ⟨v,c,h,d,rfl⟩ := (m _).1 ha
    exact ⟨v,c,h,d,(e v c h).2 q⟩

theorem pullAll : (∀ v c, (v,c) ∈ M → c ≤ b → P v c) ↔ ∀ a ∈ L, Q a := by
  constructor
  · intro p a ha
    obtain ⟨v,c,h,d,rfl⟩ := (m _).1 ha
    exact (e v c h).1 (p _ _ h d)
  · exact fun q v c h d => (e v c h).2 (q _ ((m _).2 ⟨v,c,h,d,rfl⟩))

end

section
variable {V : Type} (G : ResourceGame V)

theorem memBurnedLeft (k : Nat) (u : V) (bL bR : Nat)
    (hk : G.rank u ≤ k) (a : Game) :
    a ∈ ls (reduceBurnedAux G k u bL bR) ↔
      ∃ v c, (v,c) ∈ G.leftMoves u ∧ c ≤ bL ∧ reduceBurnedAux G (k-1) v (bL - c) (bR) = a := by
  cases k with
  | zero =>
    simp only [reduceBurnedAux, ls, List.not_mem_nil, false_iff, not_exists]
    intro v c h
    have := G.left_rank u v c h.1
    omega
  | succ k =>
    simp only [reduceBurnedAux, ls, Nat.add_sub_cancel, legalLeftBurned]
    exact moveMap (G.leftMoves u) bL (fun v c => (v,bL-c,bR)) _ a

theorem memBurnedRight (k : Nat) (u : V) (bL bR : Nat)
    (hk : G.rank u ≤ k) (a : Game) :
    a ∈ rs (reduceBurnedAux G k u bL bR) ↔
      ∃ v c, (v,c) ∈ G.rightMoves u ∧ c ≤ bR ∧ reduceBurnedAux G (k-1) v (bL) (bR - c) = a := by
  cases k with
  | zero =>
    simp only [reduceBurnedAux, rs, List.not_mem_nil, false_iff, not_exists]
    intro v c h
    have := G.right_rank u v c h.1
    omega
  | succ k =>
    simp only [reduceBurnedAux, rs, Nat.add_sub_cancel, legalRightBurned]
    exact moveMap (G.rightMoves u) bR (fun v c => (v,bL,bR-c)) _ a

theorem memTransferLeft (k : Nat) (u : V) (bL bR : Nat)
    (hk : G.rank u ≤ k) (a : Game) :
    a ∈ ls (reduceTransferAux G k u bL bR) ↔
      ∃ v c, (v,c) ∈ G.leftMoves u ∧ c ≤ bL ∧ reduceTransferAux G (k-1) v (bL - c) (bR + c) = a := by
  cases k with
  | zero =>
    simp only [reduceTransferAux, ls, List.not_mem_nil, false_iff, not_exists]
    intro v c h
    have := G.left_rank u v c h.1
    omega
  | succ k =>
    simp only [reduceTransferAux, ls, Nat.add_sub_cancel, legalLeftTransfer]
    exact moveMap (G.leftMoves u) bL (fun v c => (v,bL-c,bR+c)) _ a

theorem memTransferRight (k : Nat) (u : V) (bL bR : Nat)
    (hk : G.rank u ≤ k) (a : Game) :
    a ∈ rs (reduceTransferAux G k u bL bR) ↔
      ∃ v c, (v,c) ∈ G.rightMoves u ∧ c ≤ bR ∧ reduceTransferAux G (k-1) v (bL + c) (bR - c) = a := by
  cases k with
  | zero =>
    simp only [reduceTransferAux, rs, List.not_mem_nil, false_iff, not_exists]
    intro v c h
    have := G.right_rank u v c h.1
    omega
  | succ k =>
    simp only [reduceTransferAux, rs, Nat.add_sub_cancel, legalRightTransfer]
    exact moveMap (G.rightMoves u) bR (fun v c => (v,bL+c,bR-c)) _ a

theorem equivBurnedLeft (k : Nat) (u : V) (bL bR : Nat)
    (hk : G.rank u ≤ k) : LeftWinsBurned G u bL bR ↔ LeftWinsGame (reduceBurnedAux G k u bL bR) := by
  induction k using Nat.strong_induction_on generalizing u bL bR with
  | h k ih =>
    rw [LeftWinsBurned, winL]
    apply pullEx (memBurnedLeft G k u bL bR hk)
    intro v c h
    have := G.left_rank u v c h
    apply pullAll (memBurnedRight G (k-1) v (bL-c) bR (by omega))
    intro w d hm
    have := G.right_rank v w d hm
    exact ih _ (by omega) w _ _ (by omega)

theorem equivBurnedRight (k : Nat) (u : V) (bL bR : Nat)
    (hk : G.rank u ≤ k) : RightWinsBurned G u bL bR ↔ RightWinsGame (reduceBurnedAux G k u bL bR) := by
  induction k using Nat.strong_induction_on generalizing u bL bR with
  | h k ih =>
    rw [RightWinsBurned, winR]
    apply pullEx (memBurnedRight G k u bL bR hk)
    intro v c h
    have := G.right_rank u v c h
    apply pullAll (memBurnedLeft G (k-1) v bL (bR-c) (by omega))
    intro w d hm
    have := G.left_rank v w d hm
    exact ih _ (by omega) w _ _ (by omega)

theorem equivTransferLeft (k : Nat) (u : V) (bL bR : Nat)
    (hk : G.rank u ≤ k) : LeftWinsTransfer G u bL bR ↔ LeftWinsGame (reduceTransferAux G k u bL bR) := by
  induction k using Nat.strong_induction_on generalizing u bL bR with
  | h k ih =>
    rw [LeftWinsTransfer, winL]
    apply pullEx (memTransferLeft G k u bL bR hk)
    intro v c h
    have := G.left_rank u v c h
    apply pullAll (memTransferRight G (k-1) v (bL-c) (bR+c) (by omega))
    intro w d hm
    have := G.right_rank v w d hm
    exact ih _ (by omega) w _ _ (by omega)

theorem equivTransferRight (k : Nat) (u : V) (bL bR : Nat)
    (hk : G.rank u ≤ k) : RightWinsTransfer G u bL bR ↔ RightWinsGame (reduceTransferAux G k u bL bR) := by
  induction k using Nat.strong_induction_on generalizing u bL bR with
  | h k ih =>
    rw [RightWinsTransfer, winR]
    apply pullEx (memTransferRight G k u bL bR hk)
    intro v c h
    have := G.right_rank u v c h
    apply pullAll (memTransferLeft G (k-1) v (bL+c) (bR-c) (by omega))
    intro w d hm
    have := G.left_rank v w d hm
    exact ih _ (by omega) w _ _ (by omega)

end

theorem determ {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat) :
    LeftSecondWinsBurned G u bL bR ↔ ¬ RightWinsBurned G u bL bR := by
  induction h : G.rank u using Nat.strong_induction_on generalizing u bL bR with
  | h k ih =>
    rw [LeftSecondWinsBurned, RightWinsBurned]
    push Not
    constructor
    · intro hs v c hv hc
      have hwin := hs v c hv hc
      rw [LeftWinsBurned] at hwin
      obtain ⟨w,d,hw,hd,hrest⟩ := hwin
      have hv' := G.right_rank u v c hv
      have hw' := G.left_rank v w d hw
      exact ⟨w,d,hw,hd,(ih _ (by omega) w _ _ rfl).1 hrest⟩
    · intro hs v c hv hc
      obtain ⟨w,d,hw,hd,hrest⟩ := hs v c hv hc
      have hv' := G.right_rank u v c hv
      have hw' := G.left_rank v w d hw
      rw [LeftWinsBurned]
      exact ⟨w,d,hw,hd,(ih _ (by omega) w _ _ rfl).2 hrest⟩

theorem monoB {V : Type} (G : ResourceGame V) (u : V) (a a' b b' : Nat)
    (ha : a ≤ a') (hb : b' ≤ b) (hw : LeftWinsBurned G u a b) : LeftWinsBurned G u a' b' := by
  rw [LeftWinsBurned] at hw ⊢
  obtain ⟨v,c,h,hc,hr⟩ := hw
  refine ⟨v,c,h,by omega,?_⟩
  intro w d hm hd
  have := G.left_rank u v c h
  have := G.right_rank v w d hm
  exact monoB G w _ _ _ _ (by omega) (by omega) (hr w d hm (by omega))
termination_by G.rank u

theorem reachB {V : Type} {G : ResourceGame V} {s t : V × Nat × Nat} (h : ReachBurned G s t) :
    t.2.1 ≤ s.2.1 ∧ t.2.2 ≤ s.2.2 := by
  induction h with
  | refl => simp
  | @leftStep u bL bR v bL' bR' t hm _ ih =>
    obtain ⟨w,c,h,hc,e⟩ := (moveMem (G.leftMoves u) bL (fun w c => (w,bL-c,bR)) _).1 hm
    obtain ⟨_,e1,e2⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    simp only at ih ⊢
    omega
  | @rightStep u bL bR v bL' bR' t hm _ ih =>
    obtain ⟨w,c,h,hc,e⟩ := (moveMem (G.rightMoves u) bR (fun w c => (w,bL,bR-c)) _).1 hm
    obtain ⟨_,e1,e2⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    simp only at ih ⊢
    omega

theorem reachT {V : Type} {G : ResourceGame V} {s t : V × Nat × Nat} (h : ReachTransfer G s t) :
    t.2.1 + t.2.2 = s.2.1 + s.2.2 := by
  induction h with
  | refl => rfl
  | @leftStep u bL bR v bL' bR' t hm _ ih =>
    obtain ⟨w,c,h,hc,e⟩ := (moveMem (G.leftMoves u) bL (fun w c => (w,bL-c,bR+c)) _).1 hm
    obtain ⟨_,e1,e2⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    simp only at ih ⊢
    omega
  | @rightStep u bL bR v bL' bR' t hm _ ih =>
    obtain ⟨w,c,h,hc,e⟩ := (moveMem (G.rightMoves u) bR (fun w c => (w,bL+c,bR-c)) _).1 hm
    obtain ⟨_,e1,e2⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    simp only at ih ⊢
    omega

theorem chain (B m k : Nat) (hm : 2*m+1 < 2*B+2) :
    LeftWinsBurned (chainGame B) ⟨2*m+1,hm⟩ k 0 ↔ m+1 ≤ k := by
  induction m generalizing k with
  | zero =>
    rw [LeftWinsBurned]
    simp [chainGame]
  | succ m ih =>
    let p : Fin (2*B+2) := ⟨2*(m+1),by omega⟩
    let q : Fin (2*B+2) := ⟨2*m+1,by omega⟩
    have h1 : 0 < 2*(m+1)+1 ∧ (2*(m+1)+1)%2=1 := by omega
    have h2 : 0 < 2*(m+1) ∧ (2*(m+1))%2=0 := by omega
    have hl : (chainGame B).leftMoves ⟨2*(m+1)+1,hm⟩ = [(p,1)] := by
      simp [chainGame, h1, p]
    have hr : (chainGame B).rightMoves p = [(q,0)] := by
      simp only [chainGame, p, q, Fin.val_mk, dif_pos h2, List.cons.injEq, Prod.mk.injEq, and_true]
      apply Fin.ext
      simp
      omega
    rw [LeftWinsBurned, hl]
    constructor
    · rintro ⟨v,c,h,hc,hw⟩
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      have hq := hw q 0 (by simp [hr]) (by omega)
      have := (ih (k-1) (by omega)).1 hq
      omega
    · intro hk
      refine ⟨p,1,by simp,by omega,?_⟩
      intro w d h hd
      simp only [hr, List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact (ih (k-1) (by omega)).2 (by omega)

end OMA.P_mo_99853

open OMA.P_mo_99853

theorem OMA.solution : type_of% @OMA.S_mo_99853.main := by
  refine ⟨?_, ?_, monoB, ?_, ?_, chain⟩
  · intro V G u bL bR
    exact ⟨equivBurnedLeft G _ u bL bR (Nat.le_refl _), equivBurnedRight G _ u bL bR (Nat.le_refl _),
      equivTransferLeft G _ u bL bR (Nat.le_refl _), equivTransferRight G _ u bL bR (Nat.le_refl _)⟩
  · intro V G u bL bR
    refine ⟨?_, determ G u bL bR⟩
    change LeftSecondWinsBurned G u bL bR ↔ _
    have hs (g : Game) : LeftSecondWinsGame g ↔ ∀ a ∈ rs g, LeftWinsGame a := by cases g <;> rfl
    rw [hs, LeftSecondWinsBurned]
    apply pullAll (memBurnedRight G (G.rank u) u bL bR (Nat.le_refl _))
    intro v c hv
    have := G.right_rank u v c hv
    exact equivBurnedLeft G _ v _ _ (by omega)
  · intro n G u v bL bR x y h
    exact reachB h
  · intro n G u v bL bR x y h
    have h' : x+y=bL+bR := reachT h
    exact ⟨h',by omega⟩
