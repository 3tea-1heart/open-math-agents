import Mathlib.Init

namespace OMA.S_mo_474382

/-- Abstract Bruhat-Tits building represented as a chamber system with adjacency. -/
structure Building where
  Chamber : Type
  dim : Nat
  adj : Nat → Chamber → Chamber → Prop
  adj_refl : ∀ i c, i < dim → adj i c c
  adj_symm : ∀ i c d, adj i c d → adj i d c

structure BuildingIso (B1 B2 : Building) where
  toFun : B1.Chamber → B2.Chamber
  invFun : B2.Chamber → B1.Chamber
  left_inv : ∀ c, invFun (toFun c) = c
  right_inv : ∀ d, toFun (invFun d) = d
  dim_eq : B1.dim = B2.dim
  map_adj : ∀ i c d, B1.adj i c d ↔ B2.adj i (toFun c) (toFun d)

def isoRefl (B : Building) : BuildingIso B B where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  dim_eq := rfl
  map_adj := fun _ _ _ => Iff.rfl

def isoSymm {B1 B2 : Building} (e : BuildingIso B1 B2) : BuildingIso B2 B1 where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  dim_eq := e.dim_eq.symm
  map_adj := fun i c d => by
    have h := e.map_adj i (e.invFun c) (e.invFun d)
    rw [e.right_inv c, e.right_inv d] at h
    exact h.symm

def isoTrans {B1 B2 B3 : Building} (e1 : BuildingIso B1 B2) (e2 : BuildingIso B2 B3) :
    BuildingIso B1 B3 where
  toFun := fun c => e2.toFun (e1.toFun c)
  invFun := fun d => e1.invFun (e2.invFun d)
  left_inv := fun c => by simp [e2.left_inv, e1.left_inv]
  right_inv := fun d => by simp [e1.right_inv, e2.right_inv]
  dim_eq := e1.dim_eq.trans e2.dim_eq
  map_adj := fun i c d => (e1.map_adj i c d).trans (e2.map_adj i (e1.toFun c) (e1.toFun d))

def regularTree (deg : Nat) : Building where
  Chamber := Nat
  dim := 1
  adj := fun i c d => i = 0 ∧ (c = d ∨ (c / deg = d / deg))
  adj_refl := fun i c hi => by
    have : i = 0 := Nat.lt_one_iff.mp hi
    exact ⟨this, Or.inl rfl⟩
  adj_symm := fun i c d ⟨hi, h⟩ => ⟨hi, h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩

theorem main :
    (∀ B : Building, Nonempty (BuildingIso B B)) ∧
    (∀ B1 B2 : Building, Nonempty (BuildingIso B1 B2) → Nonempty (BuildingIso B2 B1)) ∧
    (∀ B1 B2 B3 : Building, Nonempty (BuildingIso B1 B2) → Nonempty (BuildingIso B2 B3) →
      Nonempty (BuildingIso B1 B3)) ∧
    (∀ B1 B2 : Building, Nonempty (BuildingIso B1 B2) → B1.dim = B2.dim) ∧
    (∀ (d : Nat), (regularTree d).dim = 1) := by
  sorry

end OMA.S_mo_474382
