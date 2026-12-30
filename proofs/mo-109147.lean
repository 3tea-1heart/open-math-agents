import OMAStatements.S_mo_109147
import Mathlib

section
open OMA.S_mo_109147

namespace OMA.P_mo_109147

lemma fs_ext {m k : Nat} {f g : FinStarHom m k} (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f
  cases g
  congr
  exact funext h

lemma hom_ext {n : Nat} {X Y : NFoldSimp n} {f g : NFoldHom X Y}
    (h : ∀ α x, f.app α x = g.app α x) : f = g := by
  cases f
  cases g
  congr
  exact funext₂ h

abbrev ap {n m k : Nat} (M : SymMonNFold n) (α : Fin n → Nat) (f : FinStarHom m k) :=
  (M.map f).app α

@[simp] lemma ap_comp {n l m k : Nat} (M : SymMonNFold n) (α : Fin n → Nat)
    (g : FinStarHom m k) (f : FinStarHom l m) (x : (M.obj l).obj α) :
    ap M α (g.comp f) x = ap M α g (ap M α f x) := by
  simp [ap, M.map_comp, NFoldHom.comp]

@[simp] lemma ap_id {n m : Nat} (M : SymMonNFold n) (α : Fin n → Nat) (x : (M.obj m).obj α) :
    ap M α (FinStarHom.id m) x = x := by simp [ap, M.map_id, NFoldHom.id]

lemma tensor_factor {n m : Nat} (M : SymMonNFold n) (α : Fin n → Nat)
    (f : FinStarHom m 2) (x : (M.obj m).obj α) :
    (extractTensor M).app α (pairFin2
      (ap M α ((inertRho 2 0).comp f) x)
      (ap M α ((inertRho 2 1).comp f) x)) =
    ap M α (activeMul.comp f) x := by
  simp only [ap_comp]
  refine congrArg (ap M α activeMul) (.trans (congrArg ((M.segInv 2).app α) ?_) (M.seg_left_inv 2 α _))
  funext i
  fin_cases i <;> rfl

def cutL : FinStarHom 3 2 := ⟨(·.bind ![some 0, some 1, none]), rfl⟩
def cutR : FinStarHom 3 2 := ⟨(·.bind ![none, some 0, some 1]), rfl⟩

lemma cL0 : (inertRho 2 0).comp cutL = inertRho 3 0 := fs_ext (by decide)
lemma cL1 : (inertRho 2 1).comp cutL = inertRho 3 1 := fs_ext (by decide)
lemma cR0 : (inertRho 2 0).comp cutR = inertRho 3 1 := fs_ext (by decide)
lemma cR1 : (inertRho 2 1).comp cutR = inertRho 3 2 := fs_ext (by decide)
lemma mL0 : (inertRho 2 0).comp mulLeft3 = activeMul.comp cutL := fs_ext (by decide)
lemma mL1 : (inertRho 2 1).comp mulLeft3 = inertRho 3 2 := fs_ext (by decide)
lemma mR0 : (inertRho 2 0).comp mulRight3 = inertRho 3 0 := fs_ext (by decide)
lemma mR1 : (inertRho 2 1).comp mulRight3 = activeMul.comp cutR := fs_ext (by decide)
lemma assocMap : activeMul.comp mulLeft3 = activeMul.comp mulRight3 := fs_ext (by decide)
lemma symMap : activeMul.comp swapMap = activeMul := fs_ext (by decide)
lemma uL : activeMul.comp unitLeftMap = FinStarHom.id 1 := fs_ext (by decide)
lemma uR : activeMul.comp unitRightMap = FinStarHom.id 1 := fs_ext (by decide)
lemma swap0 : (inertRho 2 0).comp swapMap = inertRho 2 1 := fs_ext (by decide)
lemma swap1 : (inertRho 2 1).comp swapMap = inertRho 2 0 := fs_ext (by decide)
lemma left0 : (inertRho 2 0).comp unitLeftMap = unitMap.comp (zeroMap 1 0) := fs_ext (by decide)
lemma left1 : (inertRho 2 1).comp unitLeftMap = FinStarHom.id 1 := fs_ext (by decide)
lemma right0 : (inertRho 2 0).comp unitRightMap = FinStarHom.id 1 := fs_ext (by decide)
lemma right1 : (inertRho 2 1).comp unitRightMap = unitMap.comp (zeroMap 1 0) := fs_ext (by decide)

lemma unit_factor {n : Nat} (M : SymMonNFold n) (α : Fin n → Nat) (x : (M.obj 1).obj α) :
    ap M α (unitMap.comp (zeroMap 1 0)) x = (extractUnit M).app α emptyFin0 := by
  rw [ap_comp]
  exact congrArg (ap M α unitMap) ((M.seg_left_inv 0 α _).symm.trans
    (congrArg ((M.segInv 0).app α) (funext fun i => i.elim0)))

def fibIso {n : Nat} (M : SymMonNFold n) (m k : Nat) : NFoldIso (fiberOver M m k) (M.obj m) where
  toHom := ⟨fun _ ⟨⟨_, v⟩, rfl⟩ => v, fun _ _ _ _ ⟨⟨_, _⟩, rfl⟩ => rfl, fun _ _ _ _ ⟨⟨_, _⟩, rfl⟩ => rfl⟩
  invHom := ⟨fun _ x => ⟨⟨constSimplex m k, x⟩, rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  left_inv := hom_ext fun _ ⟨⟨_, _⟩, rfl⟩ => rfl
  right_inv := rfl

def powHom {n : Nat} {X Y : NFoldSimp n} (m : Nat) (f : NFoldHom X Y) :
    NFoldHom (nFoldPow m X) (nFoldPow m Y) where
  app := fun α x i => f.app α (x i)
  comm_d := by intros; funext i; apply f.comm_d
  comm_s := by intros; funext i; apply f.comm_s

def constantFold (n : Nat) (T : Type) : NFoldSimp n :=
  ⟨fun _ => T, fun _ _ _ _ x => x, fun _ _ _ _ x => x⟩

lemma edgeConst (T : Type) (k j : Nat) (h : j < k) (x : T) :
    edgeAt ⟨fun _ => T, fun _ _ x => x, fun _ _ x => x⟩ k j h x = x := by
  fun_induction edgeAt <;> simp_all

lemma constantSegal (n : Nat) (T : Type) : IsNFoldSegal (constantFold n T) := by
  intro r α k hk
  refine ⟨fun sp => sp.edges ⟨0, hk⟩, fun sp j => ?_, fun x y h => ?_⟩
  · have h (i : Nat) (hi : i < k) : sp.edges ⟨0, hk⟩ = sp.edges ⟨i, hi⟩ := by
      induction i with
      | zero => rfl
      | succ i ih => exact (ih (by omega)).trans (sp.match_vert i hi)
    exact (edgeConst T _ _ j.isLt _).trans (h j j.isLt)
  · exact (edgeConst T k 0 hk x).symm.trans ((h ⟨0, hk⟩).trans (edgeConst T k 0 hk y))

def pushTuple {T : Type} [CommMonoid T] {m k : Nat} (f : FinStarHom m k) (x : Fin m → T) (j : Fin k) : T :=
  ∏ i with f.toFun (some i) = some j, x i

lemma push_id {T : Type} [CommMonoid T] (m : Nat) (x : Fin m → T) : pushTuple (FinStarHom.id m) x = x := by
  funext j
  simp [pushTuple, FinStarHom.id, Finset.filter_eq']

lemma push_comp {T : Type} [CommMonoid T] {l m k : Nat} (g : FinStarHom m k) (f : FinStarHom l m)
    (x : Fin l → T) : pushTuple (g.comp f) x = pushTuple g (pushTuple f x) := by
  funext j
  have h := Finset.prod_fiberwise_eq_prod_filter Finset.univ
    (Finset.map .some {a | g.toFun (some a) = some j}) (fun i => f.toFun (some i)) x
  rw [Finset.prod_map] at h
  refine .trans (congrArg (Finset.prod · x) (Finset.filter_congr fun i _ => ?_)) h.symm
  cases hf : f.toFun (some i) <;> simp [FinStarHom.comp, hf, g.map_none]

lemma push_rho {T : Type} [CommMonoid T] (m : Nat) (i : Fin m) (x : Fin m → T) (j : Fin 1) :
    pushTuple (inertRho m i) x j = x i := by
  simp [pushTuple, inertRho, Subsingleton.elim j 0, Fin.val_inj, Finset.filter_eq']

def realization (n : Nat) (T : Type) [CommMonoid T] : SymMonNFold n where
  obj m := constantFold n (Fin m → T)
  map f := ⟨fun _ => pushTuple f, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  map_id m := hom_ext fun _ => push_id m
  map_comp g f := hom_ext fun _ => push_comp g f
  isSegal _ := constantSegal n _
  segInv _ := ⟨fun _ xs i => xs i 0, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  seg_left_inv m _ x := funext fun i => push_rho m i x 0
  seg_right_inv m _ xs i := funext fun _ => (push_rho m i _ _).trans (congrArg (xs i) (Subsingleton.elim _ _))

end OMA.P_mo_109147

open OMA.P_mo_109147

theorem OMA.solution : type_of% @OMA.S_mo_109147.main := by
  refine ⟨⟨symMap, assocMap, uL, uR, fun h => ?_⟩, fun n M => ⟨fun m => ?_, fun α => ?_⟩, fun n M => ?_, fun n A => ?_⟩
  · have := congr_arg_heq (fun s : NerveFinStar 1 => s.step 0) h
    cases congrArg (·.toFun (some 0)) (eq_of_heq this : FinStarHom.id 1 = zeroMap 1 1)
  · exact ⟨⟨inertTuple M m, M.segInv m, hom_ext (M.seg_left_inv m),
      hom_ext fun α x => funext (M.seg_right_inv m α x)⟩, rfl⟩
  · refine ⟨fun x y z => ?_, fun x => ?_, fun x => ?_, fun x y => ?_⟩
    · let a := (M.segInv 3).app α ![x, y, z]
      have h (i : Fin 3) : ap M α (inertRho 3 i) a = ![x, y, z] i := M.seg_right_inv 3 α _ i
      have l := tensor_factor M α mulLeft3 a
      have r := tensor_factor M α mulRight3 a
      rw [mL0, mL1, ← tensor_factor M α cutL a, cL0, cL1, assocMap, h, h, h] at l
      rw [mR0, mR1, ← tensor_factor M α cutR a, cR0, cR1, h, h, h] at r
      exact l.trans r.symm
    · simpa only [left0, left1, unit_factor, uL, ap_id] using tensor_factor M α unitLeftMap x
    · simpa only [right0, right1, unit_factor, uR, ap_id] using tensor_factor M α unitRightMap x
    · have h (i : Fin 2) : ap M α (inertRho 2 i) ((M.segInv 2).app α (pairFin2 x y)) = pairFin2 x y i :=
        M.seg_right_inv 2 α _ i
      have he := tensor_factor M α swapMap ((M.segInv 2).app α (pairFin2 x y))
      rw [swap0, swap1, h, h, symMap] at he
      exact he.symm
  · refine ⟨fun m k f α x => ?_, fun m k => ⟨fibIso M m k⟩, fun m k => ⟨?_⟩⟩
    · refine ⟨⟨edgeSimplex f, x⟩, rfl, HEq.rfl, ?_⟩
      rintro l g ⟨b, v⟩ (rfl : b = _) hv
      cases hv
      refine ⟨⟨edgeSimplex g, ap M α f v⟩, ⟨rfl, HEq.rfl, heq_of_eq (ap_comp M α g f v).symm⟩, ?_⟩
      rintro ⟨b, v⟩ ⟨(rfl : b = _), hv, -⟩
      cases hv
      rfl
    · let a := fibIso M m k
      let b := fibIso M 1 k
      exact ⟨(powHom m b.invHom).comp ((inertTuple M m).comp a.toHom),
        a.invHom.comp ((M.segInv m).comp (powHom m b.toHom)),
        hom_ext fun α p => (congrArg (a.invHom.app α) (M.seg_left_inv m α (a.toHom.app α p))).trans
          (congrArg (·.app α p) a.left_inv),
        hom_ext fun α xs => funext fun i => (congrArg (b.invHom.app α) (M.seg_right_inv m α (fun j => b.toHom.app α (xs j)) i)).trans
          (congrArg (·.app α (xs i)) b.left_inv)⟩
  · let _ : CommMonoid A.carrier := { A with }
    exact ⟨realization n A.carrier, ⟨fun x => x 0, fun a _ => a,
      fun x => funext fun i => congrArg x (Subsingleton.elim _ _), fun _ => rfl⟩,
      fun _ _ _ f _ => ⟨f, rfl⟩,
      fun x y => show pushTuple activeMul (fun i => pairFin2 x y i 0) 0 = x 0 * y 0 by
        simp [pushTuple, activeMul, Fin.prod_univ_two, pairFin2], rfl⟩

end
