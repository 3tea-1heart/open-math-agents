import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
/-!
Exact original six-cell lattice orbit classification. Credit: @nlhoahiep
(problem), merged reduction authors, @damred (proof). The physical
lattice transformations adapt @yhay81’s prior four-cell framework.
-/

namespace Astra2.BenzenoidFive
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators
def transCell (dx dy : ℤ) : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.1 + dx, c.2 + dy)
  invFun c := (c.1 - dx, c.2 - dy)
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

def transVert (dx dy : ℤ) : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.1 + dx, v.2.1 + dy, v.2.2)
  invFun v := (v.1 - dx, v.2.1 - dy, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; simp
  right_inv v := by rcases v with ⟨a, b, s⟩; simp

def swapCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.2, c.1)
  invFun c := (c.2, c.1)
  left_inv c := by rcases c with ⟨a, b⟩; rfl
  right_inv c := by rcases c with ⟨a, b⟩; rfl

def swapVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.2.1, v.1, v.2.2)
  invFun v := (v.2.1, v.1, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; rfl
  right_inv v := by rcases v with ⟨a, b, s⟩; rfl

def shearCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1 - c.2, c.2)
  invFun c := (1 - c.1 - c.2, c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp; ring
  right_inv c := by rcases c with ⟨a, b⟩; simp; ring

def shearVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  invFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> ring
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> ring

def flipCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1, 1 - c.2)
  invFun c := (1 - c.1, 1 - c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp
  right_inv c := by rcases c with ⟨a, b⟩; simp

def flipVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (-v.1, -v.2.1, !v.2.2)
  invFun v := (-v.1, -v.2.1, !v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp

lemma cellsOf_trans (dx dy : ℤ) (u : ℤ × ℤ × Bool) :
    cellsOf (transVert dx dy u) = (cellsOf u).image (transCell dx dy) := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, transVert, transCell] <;> omega

lemma cellsOf_swap (u : ℤ × ℤ × Bool) :
    cellsOf (swapVert u) = (cellsOf u).image swapCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, swapVert, swapCell] <;> tauto

lemma cellsOf_shear (u : ℤ × ℤ × Bool) :
    cellsOf (shearVert u) = (cellsOf u).image shearCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, shearVert, shearCell] <;> omega

lemma cellsOf_flip (u : ℤ × ℤ × Bool) :
    cellsOf (flipVert u) = (cellsOf u).image flipCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, flipVert, flipCell] <;> omega

lemma mem_corners_iff (c : ℤ × ℤ) (u : ℤ × ℤ × Bool) :
    u ∈ corners c ↔ c ∈ cellsOf u := by
  rcases c with ⟨a, b⟩; rcases u with ⟨x, y, s⟩
  cases s <;> simp [corners, cellsOf] <;> omega


lemma cellAdj_of_perm (fC : Equiv.Perm (ℤ × ℤ))
    (hadj : ∀ c d, cellAdj (fC c) (fC d) ↔ cellAdj c d)
    (H : Finset (ℤ × ℤ)) (hconn : (cellGraph.induce (H : Set (ℤ × ℤ))).Connected) :
    (cellGraph.induce ((H.image fC : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Connected := by
  have heq : ∀ x y : ℤ × ℤ, cellGraph.Adj (fC x) (fC y) ↔ cellGraph.Adj x y := by
    intro x y
    simp only [cellGraph, SimpleGraph.fromRel_adj, fC.injective.ne_iff, hadj]
  let e : ((H : Set (ℤ × ℤ))) ≃ ((H.image fC : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := {
    toFun x := ⟨fC x.1, by simp [x.2]⟩
    invFun y := ⟨fC.symm y.1, by
      have hy := y.2
      simp only [Finset.mem_coe, Finset.mem_image] at hy
      rcases hy with ⟨c, hc, heq'⟩
      have : fC.symm y.1 = c := by rw [← heq', Equiv.symm_apply_apply]
      simpa [this] using hc⟩
    left_inv x := Subtype.ext (by simp)
    right_inv y := Subtype.ext (by simp)
  }
  let gIso : cellGraph.induce (H : Set (ℤ × ℤ)) ≃g cellGraph.induce ((H.image fC : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := {
    toEquiv := e
    map_rel_iff' := by intro x y; exact heq x.1 y.1
  }
  exact hconn.map gIso.toHom gIso.surjective


lemma cellAdj_trans (dx dy : ℤ) (c d : ℤ × ℤ) : cellAdj (transCell dx dy c) (transCell dx dy d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  have hsub : (x + dx - (a + dx), y + dy - (b + dy)) = (x - a, y - b) := by ext <;> ring
  simp only [cellAdj, transCell, Equiv.coe_fn_mk, Prod.mk_sub_mk, hsub]

lemma cellAdj_swap (c d : ℤ × ℤ) : cellAdj (swapCell c) (swapCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, swapCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_shear (c d : ℤ × ℤ) : cellAdj (shearCell c) (shearCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, shearCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_flip (c d : ℤ × ℤ) : cellAdj (flipCell c) (flipCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, flipCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega




end Astra2.BenzenoidFive


namespace Astra2.BenzenoidSixEnumeration
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy Astra2.BenzenoidFive
open scoped BigOperators

def triad : Finset (ℤ × ℤ) := {(0,0),(1,0),(0,1)}

def dirs : Finset (ℤ × ℤ) := {(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)}

def neighbors (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (S.biUnion fun c => dirs.image fun d => c+d) \ S

lemma mem_neighbors (S : Finset (ℤ × ℤ)) {a c : ℤ × ℤ}
    (ha : a∈S) (hc : c∉S) (h : cellAdj a c) : c∈neighbors S := by
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨a,ha,?_⟩,hc⟩
  apply Finset.mem_image.mpr
  have H : c-a∈dirs := by simpa [dirs,cellAdj] using h
  exact ⟨c-a,H,by abel⟩

lemma cellAdj_symm {c d : ℤ × ℤ} (h : cellAdj d c) : cellAdj c d := by
  rcases c with ⟨a,b⟩;rcases d with ⟨x,y⟩
  simp only [cellAdj,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk_sub_mk,Prod.mk.injEq] at h ⊢
  omega

lemma connected_boundary (H S : Finset (ℤ × ℤ))
    (hconn : (cellGraph.induce (H : Set (ℤ × ℤ))).Connected)
    (hSH : S⊆H) (hn : S.Nonempty) (hrest : (H\S).Nonempty) :
    ∃ c∈H\S, c∈neighbors S := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := hrest
  have HB := Finset.mem_sdiff.mp hb
  have hr : (cellGraph.induce (H : Set (ℤ × ℤ))).Reachable ⟨a,hSH ha⟩ ⟨b,HB.1⟩ :=
    hconn.preconnected _ _
  obtain ⟨w⟩ := hr
  have go : ∀ {u v : (H : Set (ℤ × ℤ))}, (cellGraph.induce (H : Set (ℤ × ℤ))).Walk u v →
      u.1∈S → v.1∉S → ∃ x∈S, ∃ y∈H\S, cellAdj x y := by
    intro u v q hu hv
    induction q with
    | nil => exact (hv hu).elim
    | @cons u v z huv q ih =>
      by_cases h : v.1∈S
      · exact ih h hv
      · have A : cellAdj u.1 v.1 ∨ cellAdj v.1 u.1 := by
          change cellGraph.Adj u.1 v.1 at huv
          rw [cellGraph,SimpleGraph.fromRel_adj] at huv
          exact huv.2
        exact ⟨u.1,hu,v.1,Finset.mem_sdiff.mpr ⟨v.2,h⟩,A.elim id cellAdj_symm⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := go w ha HB.2
  exact ⟨y,hy,mem_neighbors S hx (Finset.mem_sdiff.mp hy).2 hxy⟩


def grow (F : Finset (Finset (ℤ × ℤ))) : Finset (Finset (ℤ × ℤ)) :=
  F.biUnion fun A => (neighbors A).image fun c => insert c A

lemma mem_grow_of (F : Finset (Finset (ℤ × ℤ))) {A : Finset (ℤ × ℤ)} {c : ℤ × ℤ}
    (hA : A∈F) (hc : c∈neighbors A) : insert c A∈grow F :=
  Finset.mem_biUnion.mpr ⟨A,hA,Finset.mem_image.mpr ⟨c,hc,rfl⟩⟩

lemma connected_six_order (H : Finset (ℤ × ℤ))
    (hconn : (cellGraph.induce (H : Set (ℤ × ℤ))).Connected)
    (hcard : H.card=6) (hs : triad⊆H) :
    ∃ c d e : ℤ × ℤ,c∈neighbors triad ∧
      d∈neighbors (insert c triad) ∧ e∈neighbors (insert d (insert c triad)) ∧
      H=insert e (insert d (insert c triad)) := by
  have ht : triad.card=3 := by decide
  have hrest : (H\triad).Nonempty := by
    have Hc : (H\triad).card=3 := by rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hs,hcard,ht]
    exact Finset.card_pos.mp (by omega)
  obtain ⟨c,hc,hcn⟩ := connected_boundary H triad hconn hs ⟨(0,0),by simp [triad]⟩ hrest
  have hcH := (Finset.mem_sdiff.mp hc).1
  have hcN := (Finset.mem_sdiff.mp hc).2
  let A := insert c triad
  have hAH : A⊆H := Finset.insert_subset hcH hs
  have hAc : A.card=4 := by dsimp [A];rw [Finset.card_insert_of_notMem hcN,ht]
  have hrest' : (H\A).Nonempty := by
    have Hc : (H\A).card=2 := by rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hAH,hcard,hAc]
    exact Finset.card_pos.mp (by omega)
  obtain ⟨d,hd,hdn⟩ := connected_boundary H A hconn hAH (by dsimp [A];simp) hrest'
  have hdH := (Finset.mem_sdiff.mp hd).1
  have hdN := (Finset.mem_sdiff.mp hd).2
  let B := insert d A
  have hBH : B⊆H := Finset.insert_subset hdH hAH
  have hBc : B.card=5 := by dsimp [B];rw [Finset.card_insert_of_notMem hdN,hAc]
  have hrest'' : (H\B).Nonempty := by
    have Hc : (H\B).card=1 := by rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hBH,hcard,hBc]
    exact Finset.card_pos.mp (by omega)
  obtain ⟨e,he,hen⟩ := connected_boundary H B hconn hBH (by dsimp [B];simp) hrest''
  have heH := (Finset.mem_sdiff.mp he).1
  have heN := (Finset.mem_sdiff.mp he).2
  have hTH : insert e B⊆H := Finset.insert_subset heH hBH
  have hTc : (insert e B).card=6 := by rw [Finset.card_insert_of_notMem heN,hBc]
  have E : insert e B=H := Finset.eq_of_subset_of_card_le hTH (by omega)
  exact ⟨c,d,e,hcn,hdn,hen,E.symm⟩

lemma verts_perm_card (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool))
    (hcells : ∀ u, cellsOf (fV u)=(cellsOf u).image fC)
    (H : Finset (ℤ × ℤ)) :
    (verts (H.image fC)).card=(verts H).card := by
  have hmem : ∀ u, u∈verts H ↔ fV u∈verts (H.image fC) := by
    intro u
    simp only [verts,Finset.mem_biUnion,Finset.mem_image,mem_corners_iff]
    constructor
    · rintro ⟨c,hc,hcu⟩
      exact ⟨fC c,⟨c,hc,rfl⟩,by rw [hcells u];exact Finset.mem_image_of_mem fC hcu⟩
    · rintro ⟨_,⟨c,hc,rfl⟩,hcu⟩
      rw [hcells u] at hcu
      rcases Finset.mem_image.mp hcu with ⟨c',hc',heq⟩
      exact ⟨c,hc,by rwa [fC.injective heq] at hc'⟩
  have E : verts (H.image fC)=(verts H).image fV := by
    ext x
    obtain ⟨u,rfl⟩ := fV.surjective x
    rw [← hmem u]
    constructor
    · exact Finset.mem_image_of_mem fV
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨v,hv,heq⟩
      exact (fV.injective heq) ▸ hv
  rw [E,Finset.card_image_of_injective _ fV.injective]



end Astra2.BenzenoidSixEnumeration


namespace Astra2.BenzenoidSixEnumeration
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

def growLiteral1 : Finset (Finset (ℤ × ℤ)) := {
  {(-1, 0), (0, 0), (0, 1), (1, 0)},
  {(-1, 1), (0, 0), (0, 1), (1, 0)},
  {(-1, 2), (0, 0), (0, 1), (1, 0)},
  {(0, -1), (0, 0), (0, 1), (1, 0)},
  {(0, 0), (0, 1), (0, 2), (1, 0)},
  {(0, 0), (0, 1), (1, -1), (1, 0)},
  {(0, 0), (0, 1), (1, 0), (1, 1)},
  {(0, 0), (0, 1), (1, 0), (2, -1)},
  {(0, 0), (0, 1), (1, 0), (2, 0)}
}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma growLiteral1_eq : grow {triad}=growLiteral1 := by decide +kernel
def growLiteral2 : Finset (Finset (ℤ × ℤ)) := {
  {(-2, 0), (-1, 0), (0, 0), (0, 1), (1, 0)},
  {(-2, 1), (-1, 0), (0, 0), (0, 1), (1, 0)},
  {(-2, 1), (-1, 1), (0, 0), (0, 1), (1, 0)},
  {(-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0)},
  {(-2, 2), (-1, 2), (0, 0), (0, 1), (1, 0)},
  {(-2, 3), (-1, 2), (0, 0), (0, 1), (1, 0)},
  {(-1, -1), (-1, 0), (0, 0), (0, 1), (1, 0)},
  {(-1, -1), (0, -1), (0, 0), (0, 1), (1, 0)},
  {(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)},
  {(-1, 0), (-1, 2), (0, 0), (0, 1), (1, 0)},
  {(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)},
  {(-1, 0), (0, 0), (0, 1), (0, 2), (1, 0)},
  {(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0)},
  {(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1)},
  {(-1, 0), (0, 0), (0, 1), (1, 0), (2, -1)},
  {(-1, 0), (0, 0), (0, 1), (1, 0), (2, 0)},
  {(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)},
  {(-1, 1), (0, -1), (0, 0), (0, 1), (1, 0)},
  {(-1, 1), (0, 0), (0, 1), (0, 2), (1, 0)},
  {(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)},
  {(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)},
  {(-1, 1), (0, 0), (0, 1), (1, 0), (2, -1)},
  {(-1, 1), (0, 0), (0, 1), (1, 0), (2, 0)},
  {(-1, 2), (-1, 3), (0, 0), (0, 1), (1, 0)},
  {(-1, 2), (0, -1), (0, 0), (0, 1), (1, 0)},
  {(-1, 2), (0, 0), (0, 1), (0, 2), (1, 0)},
  {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0)},
  {(-1, 2), (0, 0), (0, 1), (1, 0), (1, 1)},
  {(-1, 2), (0, 0), (0, 1), (1, 0), (2, -1)},
  {(-1, 2), (0, 0), (0, 1), (1, 0), (2, 0)},
  {(-1, 3), (0, 0), (0, 1), (0, 2), (1, 0)},
  {(0, -2), (0, -1), (0, 0), (0, 1), (1, 0)},
  {(0, -1), (0, 0), (0, 1), (0, 2), (1, 0)},
  {(0, -1), (0, 0), (0, 1), (1, -2), (1, 0)},
  {(0, -1), (0, 0), (0, 1), (1, -1), (1, 0)},
  {(0, -1), (0, 0), (0, 1), (1, 0), (1, 1)},
  {(0, -1), (0, 0), (0, 1), (1, 0), (2, -1)},
  {(0, -1), (0, 0), (0, 1), (1, 0), (2, 0)},
  {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)},
  {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0)},
  {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)},
  {(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)},
  {(0, 0), (0, 1), (0, 2), (1, 0), (2, -1)},
  {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)},
  {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0)},
  {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1)},
  {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2)},
  {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1)},
  {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0)},
  {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)},
  {(0, 0), (0, 1), (1, 0), (1, 1), (2, -1)},
  {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)},
  {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1)},
  {(0, 0), (0, 1), (1, 0), (2, -2), (2, -1)},
  {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0)},
  {(0, 0), (0, 1), (1, 0), (2, -1), (3, -2)},
  {(0, 0), (0, 1), (1, 0), (2, -1), (3, -1)},
  {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)},
  {(0, 0), (0, 1), (1, 0), (2, 0), (3, -1)},
  {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0)}
}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma growLiteral2_eq : grow growLiteral1=growLiteral2 := by decide +kernel

end Astra2.BenzenoidSixEnumeration


namespace Astra2.BenzenoidSixEnumeration
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
def prefix0 : Finset (Finset (ℤ × ℤ)) := {
  {(-2, 0), (-1, 0), (0, 0), (0, 1), (1, 0)},
  {(-2, 1), (-1, 0), (0, 0), (0, 1), (1, 0)},
  {(-2, 1), (-1, 1), (0, 0), (0, 1), (1, 0)},
  {(-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0)},
  {(-2, 2), (-1, 2), (0, 0), (0, 1), (1, 0)},
  {(-2, 3), (-1, 2), (0, 0), (0, 1), (1, 0)},
  {(-1, -1), (-1, 0), (0, 0), (0, 1), (1, 0)},
  {(-1, -1), (0, -1), (0, 0), (0, 1), (1, 0)},
  {(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)},
  {(-1, 0), (-1, 2), (0, 0), (0, 1), (1, 0)}
}
def prefix1 : Finset (Finset (ℤ × ℤ)) := {
  {(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)},
  {(-1, 0), (0, 0), (0, 1), (0, 2), (1, 0)},
  {(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0)},
  {(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1)},
  {(-1, 0), (0, 0), (0, 1), (1, 0), (2, -1)},
  {(-1, 0), (0, 0), (0, 1), (1, 0), (2, 0)},
  {(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)},
  {(-1, 1), (0, -1), (0, 0), (0, 1), (1, 0)},
  {(-1, 1), (0, 0), (0, 1), (0, 2), (1, 0)},
  {(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)}
}
def prefix2 : Finset (Finset (ℤ × ℤ)) := {
  {(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)},
  {(-1, 1), (0, 0), (0, 1), (1, 0), (2, -1)},
  {(-1, 1), (0, 0), (0, 1), (1, 0), (2, 0)},
  {(-1, 2), (-1, 3), (0, 0), (0, 1), (1, 0)},
  {(-1, 2), (0, -1), (0, 0), (0, 1), (1, 0)},
  {(-1, 2), (0, 0), (0, 1), (0, 2), (1, 0)},
  {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0)},
  {(-1, 2), (0, 0), (0, 1), (1, 0), (1, 1)},
  {(-1, 2), (0, 0), (0, 1), (1, 0), (2, -1)},
  {(-1, 2), (0, 0), (0, 1), (1, 0), (2, 0)}
}
def prefix3 : Finset (Finset (ℤ × ℤ)) := {
  {(-1, 3), (0, 0), (0, 1), (0, 2), (1, 0)},
  {(0, -2), (0, -1), (0, 0), (0, 1), (1, 0)},
  {(0, -1), (0, 0), (0, 1), (0, 2), (1, 0)},
  {(0, -1), (0, 0), (0, 1), (1, -2), (1, 0)},
  {(0, -1), (0, 0), (0, 1), (1, -1), (1, 0)},
  {(0, -1), (0, 0), (0, 1), (1, 0), (1, 1)},
  {(0, -1), (0, 0), (0, 1), (1, 0), (2, -1)},
  {(0, -1), (0, 0), (0, 1), (1, 0), (2, 0)},
  {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)},
  {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}
}
def prefix4 : Finset (Finset (ℤ × ℤ)) := {
  {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)},
  {(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)},
  {(0, 0), (0, 1), (0, 2), (1, 0), (2, -1)},
  {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)},
  {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0)},
  {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1)},
  {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2)},
  {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1)},
  {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0)},
  {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)}
}
def prefix5 : Finset (Finset (ℤ × ℤ)) := {
  {(0, 0), (0, 1), (1, 0), (1, 1), (2, -1)},
  {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)},
  {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1)},
  {(0, 0), (0, 1), (1, 0), (2, -2), (2, -1)},
  {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0)},
  {(0, 0), (0, 1), (1, 0), (2, -1), (3, -2)},
  {(0, 0), (0, 1), (1, 0), (2, -1), (3, -1)},
  {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)},
  {(0, 0), (0, 1), (1, 0), (2, 0), (3, -1)},
  {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0)}
}
def prefixGroup : Fin 6 → Finset (Finset (ℤ × ℤ))
  | ⟨0,_⟩ => prefix0
  | ⟨1,_⟩ => prefix1
  | ⟨2,_⟩ => prefix2
  | ⟨3,_⟩ => prefix3
  | ⟨4,_⟩ => prefix4
  | ⟨5,_⟩ => prefix5
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma prefixGroups_eq : (Finset.univ.biUnion prefixGroup)=growLiteral2 := by decide +kernel
end Astra2.BenzenoidSixEnumeration


namespace Astra2.BenzenoidSixEnumeration.H2
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy Astra2.BenzenoidFive
open scoped BigOperators

def shape5 : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)}
def shape16 : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, -1)}
def shape22 : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, -1)}
def shape32 : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2)}
def literal : Finset (Finset (ℤ × ℤ)) := {
  {(-2, 0), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)},
  {(-2, 1), (-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0)},
  {(-2, 1), (-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)},
  {(-2, 1), (-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)},
  {(-2, 1), (-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)},
  {(-2, 2), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)},
  {(-2, 2), (-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)},
  {(-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)},
  {(-2, 3), (-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)},
  {(-1, -1), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)},
  {(-1, -1), (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)},
  {(-1, -1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)},
  {(-1, 0), (-1, 1), (0, 0), (0, 1), (0, 2), (1, 0)},
  {(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0), (2, -1)},
  {(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0), (2, 0)},
  {(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)},
  {(-1, 0), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)},
  {(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)},
  {(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0), (2, -1)},
  {(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)},
  {(-1, 1), (-1, 2), (-1, 3), (0, 0), (0, 1), (1, 0)},
  {(-1, 1), (-1, 2), (0, -1), (0, 0), (0, 1), (1, 0)},
  {(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0), (2, -1)},
  {(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0), (2, 0)},
  {(-1, 1), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)},
  {(-1, 1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)},
  {(-1, 1), (0, 0), (0, 1), (1, -2), (1, -1), (1, 0)},
  {(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0), (2, -2)},
  {(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0), (2, 0)},
  {(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (1, 2)},
  {(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (2, -1)},
  {(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (2, 1)},
  {(-1, 1), (0, 0), (0, 1), (1, 0), (2, -1), (2, 0)},
  {(-1, 2), (-1, 3), (0, 0), (0, 1), (0, 2), (1, 0)},
  {(-1, 2), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)},
  {(-1, 2), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)},
  {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)},
  {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0), (2, -1)},
  {(-1, 2), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)},
  {(-1, 3), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)},
  {(0, -2), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)},
  {(0, -1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)},
  {(0, -1), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)},
  {(0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (2, -2)},
  {(0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (2, 0)},
  {(0, -1), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)},
  {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)},
  {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, -1)},
  {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, -1)},
  {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 1)},
  {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (1, 1)},
  {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2)},
  {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -1)},
  {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2)},
  {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -2)},
  {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 1)},
  {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -2)},
  {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1)},
  {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0)},
  {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1)},
  {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, -1)},
  {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0)},
  {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, -1)}
}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_0 :
    ∀ c∈neighbors {(-2, 0), (-1, 0), (0, 0), (0, 1), (1, 0)},(verts (insert c {(-2, 0), (-1, 0), (0, 0), (0, 1), (1, 0)})).card=23 → insert c {(-2, 0), (-1, 0), (0, 0), (0, 1), (1, 0)}∈({{(-2, 0), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_0_included : ({{(-2, 0), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_1 :
    ∀ c∈neighbors {(-2, 1), (-1, 0), (0, 0), (0, 1), (1, 0)},(verts (insert c {(-2, 1), (-1, 0), (0, 0), (0, 1), (1, 0)})).card=23 → insert c {(-2, 1), (-1, 0), (0, 0), (0, 1), (1, 0)}∈(∅ : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_1_included : (∅ : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_2 :
    ∀ c∈neighbors {(-2, 1), (-1, 1), (0, 0), (0, 1), (1, 0)},(verts (insert c {(-2, 1), (-1, 1), (0, 0), (0, 1), (1, 0)})).card=23 → insert c {(-2, 1), (-1, 1), (0, 0), (0, 1), (1, 0)}∈({{(-2, 1), (-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0)}, {(-2, 1), (-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)}, {(-2, 1), (-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)}, {(-2, 1), (-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_2_included : ({{(-2, 1), (-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0)}, {(-2, 1), (-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)}, {(-2, 1), (-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)}, {(-2, 1), (-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_3 :
    ∀ c∈neighbors {(-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0)},(verts (insert c {(-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0)})).card=23 → insert c {(-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0)}∈({{(-2, 1), (-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0)}, {(-2, 2), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)}, {(-2, 2), (-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)}, {(-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_3_included : ({{(-2, 1), (-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0)}, {(-2, 2), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)}, {(-2, 2), (-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)}, {(-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_4 :
    ∀ c∈neighbors {(-2, 2), (-1, 2), (0, 0), (0, 1), (1, 0)},(verts (insert c {(-2, 2), (-1, 2), (0, 0), (0, 1), (1, 0)})).card=23 → insert c {(-2, 2), (-1, 2), (0, 0), (0, 1), (1, 0)}∈(∅ : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_4_included : (∅ : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_5 :
    ∀ c∈neighbors {(-2, 3), (-1, 2), (0, 0), (0, 1), (1, 0)},(verts (insert c {(-2, 3), (-1, 2), (0, 0), (0, 1), (1, 0)})).card=23 → insert c {(-2, 3), (-1, 2), (0, 0), (0, 1), (1, 0)}∈({{(-2, 3), (-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_5_included : ({{(-2, 3), (-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_6 :
    ∀ c∈neighbors {(-1, -1), (-1, 0), (0, 0), (0, 1), (1, 0)},(verts (insert c {(-1, -1), (-1, 0), (0, 0), (0, 1), (1, 0)})).card=23 → insert c {(-1, -1), (-1, 0), (0, 0), (0, 1), (1, 0)}∈({{(-1, -1), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)}, {(-1, -1), (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_6_included : ({{(-1, -1), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)}, {(-1, -1), (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_7 :
    ∀ c∈neighbors {(-1, -1), (0, -1), (0, 0), (0, 1), (1, 0)},(verts (insert c {(-1, -1), (0, -1), (0, 0), (0, 1), (1, 0)})).card=23 → insert c {(-1, -1), (0, -1), (0, 0), (0, 1), (1, 0)}∈({{(-1, -1), (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)}, {(-1, -1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_7_included : ({{(-1, -1), (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)}, {(-1, -1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_8 :
    ∀ c∈neighbors {(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)},(verts (insert c {(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)})).card=23 → insert c {(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)}∈({{(-2, 0), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)}, {(-2, 2), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)}, {(-1, -1), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)}, {(-1, 0), (-1, 1), (0, 0), (0, 1), (0, 2), (1, 0)}, {(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0), (2, -1)}, {(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0), (2, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_8_included : ({{(-2, 0), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)}, {(-2, 2), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)}, {(-1, -1), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)}, {(-1, 0), (-1, 1), (0, 0), (0, 1), (0, 2), (1, 0)}, {(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0), (2, -1)}, {(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0), (2, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_9 :
    ∀ c∈neighbors {(-1, 0), (-1, 2), (0, 0), (0, 1), (1, 0)},(verts (insert c {(-1, 0), (-1, 2), (0, 0), (0, 1), (1, 0)})).card=23 → insert c {(-1, 0), (-1, 2), (0, 0), (0, 1), (1, 0)}∈(∅ : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_0_row_9_included : (∅ : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

lemma prefix0_cert :
    ∀ A∈prefix0,∀ c∈neighbors A,(verts (insert c A)).card=23 → insert c A∈literal := by
  intro A hA
  simp only [prefix0,Finset.mem_insert,Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro c hc hv
    exact physical_prefix_0_row_0_included (physical_prefix_0_row_0 c hc hv)
  · intro c hc hv
    exact physical_prefix_0_row_1_included (physical_prefix_0_row_1 c hc hv)
  · intro c hc hv
    exact physical_prefix_0_row_2_included (physical_prefix_0_row_2 c hc hv)
  · intro c hc hv
    exact physical_prefix_0_row_3_included (physical_prefix_0_row_3 c hc hv)
  · intro c hc hv
    exact physical_prefix_0_row_4_included (physical_prefix_0_row_4 c hc hv)
  · intro c hc hv
    exact physical_prefix_0_row_5_included (physical_prefix_0_row_5 c hc hv)
  · intro c hc hv
    exact physical_prefix_0_row_6_included (physical_prefix_0_row_6 c hc hv)
  · intro c hc hv
    exact physical_prefix_0_row_7_included (physical_prefix_0_row_7 c hc hv)
  · intro c hc hv
    exact physical_prefix_0_row_8_included (physical_prefix_0_row_8 c hc hv)
  · intro c hc hv
    exact physical_prefix_0_row_9_included (physical_prefix_0_row_9 c hc hv)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_0 :
    ∀ c∈neighbors {(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)},(verts (insert c {(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)})).card=23 → insert c {(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)}∈({{(-1, -1), (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)}, {(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_0_included : ({{(-1, -1), (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)}, {(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_1 :
    ∀ c∈neighbors {(-1, 0), (0, 0), (0, 1), (0, 2), (1, 0)},(verts (insert c {(-1, 0), (0, 0), (0, 1), (0, 2), (1, 0)})).card=23 → insert c {(-1, 0), (0, 0), (0, 1), (0, 2), (1, 0)}∈({{(-1, 0), (-1, 1), (0, 0), (0, 1), (0, 2), (1, 0)}, {(-1, 0), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_1_included : ({{(-1, 0), (-1, 1), (0, 0), (0, 1), (0, 2), (1, 0)}, {(-1, 0), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_2 :
    ∀ c∈neighbors {(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0)},(verts (insert c {(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0)})).card=23 → insert c {(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0)}∈({{(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)}, {(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0), (2, -1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_2_included : ({{(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)}, {(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0), (2, -1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_3 :
    ∀ c∈neighbors {(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1)},(verts (insert c {(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1)})).card=23 → insert c {(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1)}∈({{(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)}, {(-1, 0), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}, {(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)}, {(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_3_included : ({{(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)}, {(-1, 0), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}, {(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)}, {(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_4 :
    ∀ c∈neighbors {(-1, 0), (0, 0), (0, 1), (1, 0), (2, -1)},(verts (insert c {(-1, 0), (0, 0), (0, 1), (1, 0), (2, -1)})).card=23 → insert c {(-1, 0), (0, 0), (0, 1), (1, 0), (2, -1)}∈({{(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0), (2, -1)}, {(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0), (2, -1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_4_included : ({{(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0), (2, -1)}, {(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0), (2, -1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_5 :
    ∀ c∈neighbors {(-1, 0), (0, 0), (0, 1), (1, 0), (2, 0)},(verts (insert c {(-1, 0), (0, 0), (0, 1), (1, 0), (2, 0)})).card=23 → insert c {(-1, 0), (0, 0), (0, 1), (1, 0), (2, 0)}∈({{(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0), (2, 0)}, {(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_5_included : ({{(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0), (2, 0)}, {(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_6 :
    ∀ c∈neighbors {(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)},(verts (insert c {(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)})).card=23 → insert c {(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)}∈({{(-2, 1), (-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)}, {(-2, 3), (-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)}, {(-1, 1), (-1, 2), (-1, 3), (0, 0), (0, 1), (1, 0)}, {(-1, 1), (-1, 2), (0, -1), (0, 0), (0, 1), (1, 0)}, {(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0), (2, -1)}, {(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0), (2, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_6_included : ({{(-2, 1), (-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)}, {(-2, 3), (-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)}, {(-1, 1), (-1, 2), (-1, 3), (0, 0), (0, 1), (1, 0)}, {(-1, 1), (-1, 2), (0, -1), (0, 0), (0, 1), (1, 0)}, {(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0), (2, -1)}, {(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0), (2, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_7 :
    ∀ c∈neighbors {(-1, 1), (0, -1), (0, 0), (0, 1), (1, 0)},(verts (insert c {(-1, 1), (0, -1), (0, 0), (0, 1), (1, 0)})).card=23 → insert c {(-1, 1), (0, -1), (0, 0), (0, 1), (1, 0)}∈({{(-1, 1), (-1, 2), (0, -1), (0, 0), (0, 1), (1, 0)}, {(-1, 1), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_7_included : ({{(-1, 1), (-1, 2), (0, -1), (0, 0), (0, 1), (1, 0)}, {(-1, 1), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_8 :
    ∀ c∈neighbors {(-1, 1), (0, 0), (0, 1), (0, 2), (1, 0)},(verts (insert c {(-1, 1), (0, 0), (0, 1), (0, 2), (1, 0)})).card=23 → insert c {(-1, 1), (0, 0), (0, 1), (0, 2), (1, 0)}∈({{(-1, 0), (-1, 1), (0, 0), (0, 1), (0, 2), (1, 0)}, {(-1, 1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_8_included : ({{(-1, 0), (-1, 1), (0, 0), (0, 1), (0, 2), (1, 0)}, {(-1, 1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_9 :
    ∀ c∈neighbors {(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)},(verts (insert c {(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)})).card=23 → insert c {(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)}∈({{(-2, 1), (-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)}, {(-2, 2), (-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)}, {(-1, 1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}, {(-1, 1), (0, 0), (0, 1), (1, -2), (1, -1), (1, 0)}, {(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0), (2, -2)}, {(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0), (2, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_1_row_9_included : ({{(-2, 1), (-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)}, {(-2, 2), (-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)}, {(-1, 1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}, {(-1, 1), (0, 0), (0, 1), (1, -2), (1, -1), (1, 0)}, {(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0), (2, -2)}, {(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0), (2, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

lemma prefix1_cert :
    ∀ A∈prefix1,∀ c∈neighbors A,(verts (insert c A)).card=23 → insert c A∈literal := by
  intro A hA
  simp only [prefix1,Finset.mem_insert,Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro c hc hv
    exact physical_prefix_1_row_0_included (physical_prefix_1_row_0 c hc hv)
  · intro c hc hv
    exact physical_prefix_1_row_1_included (physical_prefix_1_row_1 c hc hv)
  · intro c hc hv
    exact physical_prefix_1_row_2_included (physical_prefix_1_row_2 c hc hv)
  · intro c hc hv
    exact physical_prefix_1_row_3_included (physical_prefix_1_row_3 c hc hv)
  · intro c hc hv
    exact physical_prefix_1_row_4_included (physical_prefix_1_row_4 c hc hv)
  · intro c hc hv
    exact physical_prefix_1_row_5_included (physical_prefix_1_row_5 c hc hv)
  · intro c hc hv
    exact physical_prefix_1_row_6_included (physical_prefix_1_row_6 c hc hv)
  · intro c hc hv
    exact physical_prefix_1_row_7_included (physical_prefix_1_row_7 c hc hv)
  · intro c hc hv
    exact physical_prefix_1_row_8_included (physical_prefix_1_row_8 c hc hv)
  · intro c hc hv
    exact physical_prefix_1_row_9_included (physical_prefix_1_row_9 c hc hv)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_0 :
    ∀ c∈neighbors {(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)},(verts (insert c {(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)})).card=23 → insert c {(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)}∈({{(-2, 1), (-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)}, {(-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)}, {(-1, 1), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)}, {(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (1, 2)}, {(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (2, -1)}, {(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (2, 1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_0_included : ({{(-2, 1), (-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)}, {(-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)}, {(-1, 1), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)}, {(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (1, 2)}, {(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (2, -1)}, {(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (2, 1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_1 :
    ∀ c∈neighbors {(-1, 1), (0, 0), (0, 1), (1, 0), (2, -1)},(verts (insert c {(-1, 1), (0, 0), (0, 1), (1, 0), (2, -1)})).card=23 → insert c {(-1, 1), (0, 0), (0, 1), (1, 0), (2, -1)}∈({{(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0), (2, -1)}, {(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0), (2, -1)}, {(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (2, -1)}, {(-1, 1), (0, 0), (0, 1), (1, 0), (2, -1), (2, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_1_included : ({{(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0), (2, -1)}, {(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0), (2, -1)}, {(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (2, -1)}, {(-1, 1), (0, 0), (0, 1), (1, 0), (2, -1), (2, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_2 :
    ∀ c∈neighbors {(-1, 1), (0, 0), (0, 1), (1, 0), (2, 0)},(verts (insert c {(-1, 1), (0, 0), (0, 1), (1, 0), (2, 0)})).card=23 → insert c {(-1, 1), (0, 0), (0, 1), (1, 0), (2, 0)}∈({{(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0), (2, 0)}, {(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0), (2, 0)}, {(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0), (2, 0)}, {(-1, 1), (0, 0), (0, 1), (1, 0), (2, -1), (2, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_2_included : ({{(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0), (2, 0)}, {(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0), (2, 0)}, {(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0), (2, 0)}, {(-1, 1), (0, 0), (0, 1), (1, 0), (2, -1), (2, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_3 :
    ∀ c∈neighbors {(-1, 2), (-1, 3), (0, 0), (0, 1), (1, 0)},(verts (insert c {(-1, 2), (-1, 3), (0, 0), (0, 1), (1, 0)})).card=23 → insert c {(-1, 2), (-1, 3), (0, 0), (0, 1), (1, 0)}∈({{(-1, 1), (-1, 2), (-1, 3), (0, 0), (0, 1), (1, 0)}, {(-1, 2), (-1, 3), (0, 0), (0, 1), (0, 2), (1, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_3_included : ({{(-1, 1), (-1, 2), (-1, 3), (0, 0), (0, 1), (1, 0)}, {(-1, 2), (-1, 3), (0, 0), (0, 1), (0, 2), (1, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_4 :
    ∀ c∈neighbors {(-1, 2), (0, -1), (0, 0), (0, 1), (1, 0)},(verts (insert c {(-1, 2), (0, -1), (0, 0), (0, 1), (1, 0)})).card=23 → insert c {(-1, 2), (0, -1), (0, 0), (0, 1), (1, 0)}∈({{(-1, 1), (-1, 2), (0, -1), (0, 0), (0, 1), (1, 0)}, {(-1, 2), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_4_included : ({{(-1, 1), (-1, 2), (0, -1), (0, 0), (0, 1), (1, 0)}, {(-1, 2), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_5 :
    ∀ c∈neighbors {(-1, 2), (0, 0), (0, 1), (0, 2), (1, 0)},(verts (insert c {(-1, 2), (0, 0), (0, 1), (0, 2), (1, 0)})).card=23 → insert c {(-1, 2), (0, 0), (0, 1), (0, 2), (1, 0)}∈({{(-1, 2), (-1, 3), (0, 0), (0, 1), (0, 2), (1, 0)}, {(-1, 2), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_5_included : ({{(-1, 2), (-1, 3), (0, 0), (0, 1), (0, 2), (1, 0)}, {(-1, 2), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_6 :
    ∀ c∈neighbors {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0)},(verts (insert c {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0)})).card=23 → insert c {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0)}∈({{(-1, 2), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)}, {(-1, 2), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}, {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)}, {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0), (2, -1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_6_included : ({{(-1, 2), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)}, {(-1, 2), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}, {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)}, {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0), (2, -1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_7 :
    ∀ c∈neighbors {(-1, 2), (0, 0), (0, 1), (1, 0), (1, 1)},(verts (insert c {(-1, 2), (0, 0), (0, 1), (1, 0), (1, 1)})).card=23 → insert c {(-1, 2), (0, 0), (0, 1), (1, 0), (1, 1)}∈({{(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)}, {(-1, 2), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_7_included : ({{(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)}, {(-1, 2), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_8 :
    ∀ c∈neighbors {(-1, 2), (0, 0), (0, 1), (1, 0), (2, -1)},(verts (insert c {(-1, 2), (0, 0), (0, 1), (1, 0), (2, -1)})).card=23 → insert c {(-1, 2), (0, 0), (0, 1), (1, 0), (2, -1)}∈({{(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0), (2, -1)}, {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0), (2, -1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_8_included : ({{(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0), (2, -1)}, {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0), (2, -1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_9 :
    ∀ c∈neighbors {(-1, 2), (0, 0), (0, 1), (1, 0), (2, 0)},(verts (insert c {(-1, 2), (0, 0), (0, 1), (1, 0), (2, 0)})).card=23 → insert c {(-1, 2), (0, 0), (0, 1), (1, 0), (2, 0)}∈({{(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0), (2, 0)}, {(-1, 2), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_2_row_9_included : ({{(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0), (2, 0)}, {(-1, 2), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

lemma prefix2_cert :
    ∀ A∈prefix2,∀ c∈neighbors A,(verts (insert c A)).card=23 → insert c A∈literal := by
  intro A hA
  simp only [prefix2,Finset.mem_insert,Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro c hc hv
    exact physical_prefix_2_row_0_included (physical_prefix_2_row_0 c hc hv)
  · intro c hc hv
    exact physical_prefix_2_row_1_included (physical_prefix_2_row_1 c hc hv)
  · intro c hc hv
    exact physical_prefix_2_row_2_included (physical_prefix_2_row_2 c hc hv)
  · intro c hc hv
    exact physical_prefix_2_row_3_included (physical_prefix_2_row_3 c hc hv)
  · intro c hc hv
    exact physical_prefix_2_row_4_included (physical_prefix_2_row_4 c hc hv)
  · intro c hc hv
    exact physical_prefix_2_row_5_included (physical_prefix_2_row_5 c hc hv)
  · intro c hc hv
    exact physical_prefix_2_row_6_included (physical_prefix_2_row_6 c hc hv)
  · intro c hc hv
    exact physical_prefix_2_row_7_included (physical_prefix_2_row_7 c hc hv)
  · intro c hc hv
    exact physical_prefix_2_row_8_included (physical_prefix_2_row_8 c hc hv)
  · intro c hc hv
    exact physical_prefix_2_row_9_included (physical_prefix_2_row_9 c hc hv)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_0 :
    ∀ c∈neighbors {(-1, 3), (0, 0), (0, 1), (0, 2), (1, 0)},(verts (insert c {(-1, 3), (0, 0), (0, 1), (0, 2), (1, 0)})).card=23 → insert c {(-1, 3), (0, 0), (0, 1), (0, 2), (1, 0)}∈({{(-1, 2), (-1, 3), (0, 0), (0, 1), (0, 2), (1, 0)}, {(-1, 3), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_0_included : ({{(-1, 2), (-1, 3), (0, 0), (0, 1), (0, 2), (1, 0)}, {(-1, 3), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_1 :
    ∀ c∈neighbors {(0, -2), (0, -1), (0, 0), (0, 1), (1, 0)},(verts (insert c {(0, -2), (0, -1), (0, 0), (0, 1), (1, 0)})).card=23 → insert c {(0, -2), (0, -1), (0, 0), (0, 1), (1, 0)}∈({{(0, -2), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_1_included : ({{(0, -2), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_2 :
    ∀ c∈neighbors {(0, -1), (0, 0), (0, 1), (0, 2), (1, 0)},(verts (insert c {(0, -1), (0, 0), (0, 1), (0, 2), (1, 0)})).card=23 → insert c {(0, -1), (0, 0), (0, 1), (0, 2), (1, 0)}∈({{(0, -1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}, {(0, -1), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_2_included : ({{(0, -1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}, {(0, -1), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_3 :
    ∀ c∈neighbors {(0, -1), (0, 0), (0, 1), (1, -2), (1, 0)},(verts (insert c {(0, -1), (0, 0), (0, 1), (1, -2), (1, 0)})).card=23 → insert c {(0, -1), (0, 0), (0, 1), (1, -2), (1, 0)}∈(∅ : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_3_included : (∅ : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_4 :
    ∀ c∈neighbors {(0, -1), (0, 0), (0, 1), (1, -1), (1, 0)},(verts (insert c {(0, -1), (0, 0), (0, 1), (1, -1), (1, 0)})).card=23 → insert c {(0, -1), (0, 0), (0, 1), (1, -1), (1, 0)}∈({{(-1, -1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)}, {(-1, 2), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)}, {(0, -2), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)}, {(0, -1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}, {(0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (2, -2)}, {(0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (2, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_4_included : ({{(-1, -1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)}, {(-1, 2), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)}, {(0, -2), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)}, {(0, -1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}, {(0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (2, -2)}, {(0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (2, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_5 :
    ∀ c∈neighbors {(0, -1), (0, 0), (0, 1), (1, 0), (1, 1)},(verts (insert c {(0, -1), (0, 0), (0, 1), (1, 0), (1, 1)})).card=23 → insert c {(0, -1), (0, 0), (0, 1), (1, 0), (1, 1)}∈({{(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)}, {(-1, 1), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)}, {(0, -1), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}, {(0, -1), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_5_included : ({{(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)}, {(-1, 1), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)}, {(0, -1), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}, {(0, -1), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_6 :
    ∀ c∈neighbors {(0, -1), (0, 0), (0, 1), (1, 0), (2, -1)},(verts (insert c {(0, -1), (0, 0), (0, 1), (1, 0), (2, -1)})).card=23 → insert c {(0, -1), (0, 0), (0, 1), (1, 0), (2, -1)}∈(∅ : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_6_included : (∅ : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_7 :
    ∀ c∈neighbors {(0, -1), (0, 0), (0, 1), (1, 0), (2, 0)},(verts (insert c {(0, -1), (0, 0), (0, 1), (1, 0), (2, 0)})).card=23 → insert c {(0, -1), (0, 0), (0, 1), (1, 0), (2, 0)}∈({{(0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (2, 0)}, {(0, -1), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_7_included : ({{(0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (2, 0)}, {(0, -1), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_8 :
    ∀ c∈neighbors {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)},(verts (insert c {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)})).card=23 → insert c {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)}∈({{(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_8_included : ({{(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_9 :
    ∀ c∈neighbors {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0)},(verts (insert c {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0)})).card=23 → insert c {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}∈({{(-1, 1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}, {(-1, 2), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}, {(0, -1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}, {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, -1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_3_row_9_included : ({{(-1, 1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}, {(-1, 2), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}, {(0, -1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}, {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, -1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

lemma prefix3_cert :
    ∀ A∈prefix3,∀ c∈neighbors A,(verts (insert c A)).card=23 → insert c A∈literal := by
  intro A hA
  simp only [prefix3,Finset.mem_insert,Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro c hc hv
    exact physical_prefix_3_row_0_included (physical_prefix_3_row_0 c hc hv)
  · intro c hc hv
    exact physical_prefix_3_row_1_included (physical_prefix_3_row_1 c hc hv)
  · intro c hc hv
    exact physical_prefix_3_row_2_included (physical_prefix_3_row_2 c hc hv)
  · intro c hc hv
    exact physical_prefix_3_row_3_included (physical_prefix_3_row_3 c hc hv)
  · intro c hc hv
    exact physical_prefix_3_row_4_included (physical_prefix_3_row_4 c hc hv)
  · intro c hc hv
    exact physical_prefix_3_row_5_included (physical_prefix_3_row_5 c hc hv)
  · intro c hc hv
    exact physical_prefix_3_row_6_included (physical_prefix_3_row_6 c hc hv)
  · intro c hc hv
    exact physical_prefix_3_row_7_included (physical_prefix_3_row_7 c hc hv)
  · intro c hc hv
    exact physical_prefix_3_row_8_included (physical_prefix_3_row_8 c hc hv)
  · intro c hc hv
    exact physical_prefix_3_row_9_included (physical_prefix_3_row_9 c hc hv)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_0 :
    ∀ c∈neighbors {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)},(verts (insert c {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)})).card=23 → insert c {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}∈({{(-1, 0), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}, {(-1, 3), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}, {(0, -1), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}, {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)}, {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, -1)}, {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_0_included : ({{(-1, 0), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}, {(-1, 3), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}, {(0, -1), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}, {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)}, {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, -1)}, {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_1 :
    ∀ c∈neighbors {(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)},(verts (insert c {(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)})).card=23 → insert c {(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)}∈(∅ : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_1_included : (∅ : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_2 :
    ∀ c∈neighbors {(0, 0), (0, 1), (0, 2), (1, 0), (2, -1)},(verts (insert c {(0, 0), (0, 1), (0, 2), (1, 0), (2, -1)})).card=23 → insert c {(0, 0), (0, 1), (0, 2), (1, 0), (2, -1)}∈({{(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, -1)}, {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, -1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_2_included : ({{(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, -1)}, {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, -1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_3 :
    ∀ c∈neighbors {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)},(verts (insert c {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)})).card=23 → insert c {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)}∈(∅ : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_3_included : (∅ : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_4 :
    ∀ c∈neighbors {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0)},(verts (insert c {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0)})).card=23 → insert c {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0)}∈({{(-1, 1), (0, 0), (0, 1), (1, -2), (1, -1), (1, 0)}, {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (1, 1)}, {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2)}, {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_4_included : ({{(-1, 1), (0, 0), (0, 1), (1, -2), (1, -1), (1, 0)}, {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (1, 1)}, {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2)}, {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_5 :
    ∀ c∈neighbors {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1)},(verts (insert c {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1)})).card=23 → insert c {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1)}∈({{(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)}, {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)}, {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (1, 1)}, {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2)}, {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -2)}, {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_5_included : ({{(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)}, {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)}, {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (1, 1)}, {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2)}, {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -2)}, {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_6 :
    ∀ c∈neighbors {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2)},(verts (insert c {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2)})).card=23 → insert c {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2)}∈({{(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0), (2, -2)}, {(0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (2, -2)}, {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2)}, {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -2)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_6_included : ({{(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0), (2, -2)}, {(0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (2, -2)}, {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2)}, {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -2)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_7 :
    ∀ c∈neighbors {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1)},(verts (insert c {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1)})).card=23 → insert c {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1)}∈({{(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0), (2, -1)}, {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0), (2, -1)}, {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, -1)}, {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -1)}, {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -2)}, {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_7_included : ({{(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0), (2, -1)}, {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0), (2, -1)}, {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, -1)}, {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -1)}, {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -2)}, {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_8 :
    ∀ c∈neighbors {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0)},(verts (insert c {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0)})).card=23 → insert c {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0)}∈({{(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0), (2, 0)}, {(0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (2, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_8_included : ({{(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0), (2, 0)}, {(0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (2, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_9 :
    ∀ c∈neighbors {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)},(verts (insert c {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)})).card=23 → insert c {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)}∈({{(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (1, 2)}, {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2)}, {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0)}, {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_4_row_9_included : ({{(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (1, 2)}, {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2)}, {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0)}, {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

lemma prefix4_cert :
    ∀ A∈prefix4,∀ c∈neighbors A,(verts (insert c A)).card=23 → insert c A∈literal := by
  intro A hA
  simp only [prefix4,Finset.mem_insert,Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro c hc hv
    exact physical_prefix_4_row_0_included (physical_prefix_4_row_0 c hc hv)
  · intro c hc hv
    exact physical_prefix_4_row_1_included (physical_prefix_4_row_1 c hc hv)
  · intro c hc hv
    exact physical_prefix_4_row_2_included (physical_prefix_4_row_2 c hc hv)
  · intro c hc hv
    exact physical_prefix_4_row_3_included (physical_prefix_4_row_3 c hc hv)
  · intro c hc hv
    exact physical_prefix_4_row_4_included (physical_prefix_4_row_4 c hc hv)
  · intro c hc hv
    exact physical_prefix_4_row_5_included (physical_prefix_4_row_5 c hc hv)
  · intro c hc hv
    exact physical_prefix_4_row_6_included (physical_prefix_4_row_6 c hc hv)
  · intro c hc hv
    exact physical_prefix_4_row_7_included (physical_prefix_4_row_7 c hc hv)
  · intro c hc hv
    exact physical_prefix_4_row_8_included (physical_prefix_4_row_8 c hc hv)
  · intro c hc hv
    exact physical_prefix_4_row_9_included (physical_prefix_4_row_9 c hc hv)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_0 :
    ∀ c∈neighbors {(0, 0), (0, 1), (1, 0), (1, 1), (2, -1)},(verts (insert c {(0, 0), (0, 1), (1, 0), (1, 1), (2, -1)})).card=23 → insert c {(0, 0), (0, 1), (1, 0), (1, 1), (2, -1)}∈({{(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (2, -1)}, {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, -1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_0_included : ({{(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (2, -1)}, {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, -1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_1 :
    ∀ c∈neighbors {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)},(verts (insert c {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)})).card=23 → insert c {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}∈({{(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}, {(-1, 2), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}, {(0, -1), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}, {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0)}, {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, -1)}, {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_1_included : ({{(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}, {(-1, 2), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}, {(0, -1), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}, {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0)}, {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, -1)}, {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_2 :
    ∀ c∈neighbors {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1)},(verts (insert c {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1)})).card=23 → insert c {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1)}∈({{(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (2, 1)}, {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 1)}, {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 1)}, {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_2_included : ({{(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (2, 1)}, {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 1)}, {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 1)}, {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_3 :
    ∀ c∈neighbors {(0, 0), (0, 1), (1, 0), (2, -2), (2, -1)},(verts (insert c {(0, 0), (0, 1), (1, 0), (2, -2), (2, -1)})).card=23 → insert c {(0, 0), (0, 1), (1, 0), (2, -2), (2, -1)}∈(∅ : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_3_included : (∅ : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_4 :
    ∀ c∈neighbors {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0)},(verts (insert c {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0)})).card=23 → insert c {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0)}∈({{(-1, 1), (0, 0), (0, 1), (1, 0), (2, -1), (2, 0)}, {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, -1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_4_included : ({{(-1, 1), (0, 0), (0, 1), (1, 0), (2, -1), (2, 0)}, {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, -1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_5 :
    ∀ c∈neighbors {(0, 0), (0, 1), (1, 0), (2, -1), (3, -2)},(verts (insert c {(0, 0), (0, 1), (1, 0), (2, -1), (3, -2)})).card=23 → insert c {(0, 0), (0, 1), (1, 0), (2, -1), (3, -2)}∈({{(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -2)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_5_included : ({{(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -2)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_6 :
    ∀ c∈neighbors {(0, 0), (0, 1), (1, 0), (2, -1), (3, -1)},(verts (insert c {(0, 0), (0, 1), (1, 0), (2, -1), (3, -1)})).card=23 → insert c {(0, 0), (0, 1), (1, 0), (2, -1), (3, -1)}∈({{(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1)}, {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, -1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_6_included : ({{(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1)}, {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, -1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_7 :
    ∀ c∈neighbors {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)},(verts (insert c {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)})).card=23 → insert c {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)}∈(∅ : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_7_included : (∅ : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_8 :
    ∀ c∈neighbors {(0, 0), (0, 1), (1, 0), (2, 0), (3, -1)},(verts (insert c {(0, 0), (0, 1), (1, 0), (2, 0), (3, -1)})).card=23 → insert c {(0, 0), (0, 1), (1, 0), (2, 0), (3, -1)}∈({{(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, -1)}, {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, -1)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_8_included : ({{(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, -1)}, {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, -1)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_9 :
    ∀ c∈neighbors {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0)},(verts (insert c {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0)})).card=23 → insert c {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0)}∈({{(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0)}} : Finset (Finset (ℤ × ℤ))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma physical_prefix_5_row_9_included : ({{(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0)}} : Finset (Finset (ℤ × ℤ)))⊆literal := by decide +kernel

lemma prefix5_cert :
    ∀ A∈prefix5,∀ c∈neighbors A,(verts (insert c A)).card=23 → insert c A∈literal := by
  intro A hA
  simp only [prefix5,Finset.mem_insert,Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro c hc hv
    exact physical_prefix_5_row_0_included (physical_prefix_5_row_0 c hc hv)
  · intro c hc hv
    exact physical_prefix_5_row_1_included (physical_prefix_5_row_1 c hc hv)
  · intro c hc hv
    exact physical_prefix_5_row_2_included (physical_prefix_5_row_2 c hc hv)
  · intro c hc hv
    exact physical_prefix_5_row_3_included (physical_prefix_5_row_3 c hc hv)
  · intro c hc hv
    exact physical_prefix_5_row_4_included (physical_prefix_5_row_4 c hc hv)
  · intro c hc hv
    exact physical_prefix_5_row_5_included (physical_prefix_5_row_5 c hc hv)
  · intro c hc hv
    exact physical_prefix_5_row_6_included (physical_prefix_5_row_6 c hc hv)
  · intro c hc hv
    exact physical_prefix_5_row_7_included (physical_prefix_5_row_7 c hc hv)
  · intro c hc hv
    exact physical_prefix_5_row_8_included (physical_prefix_5_row_8 c hc hv)
  · intro c hc hv
    exact physical_prefix_5_row_9_included (physical_prefix_5_row_9 c hc hv)

lemma prefix_cert (j : Fin 6) :
    ∀ A∈prefixGroup j,∀ c∈neighbors A,(verts (insert c A)).card=23 → insert c A∈literal := by
  fin_cases j
  · exact prefix0_cert
  · exact prefix1_cert
  · exact prefix2_cert
  · exact prefix3_cert
  · exact prefix4_cert
  · exact prefix5_cert

set_option maxRecDepth 8192 in
lemma connected_six_mem (H : Finset (ℤ × ℤ))
    (hc : (cellGraph.induce (H : Set (ℤ × ℤ))).Connected)
    (hcard : H.card=6) (hv : (verts H).card=23)
    (hs : triad⊆H) : H∈literal := by
  obtain ⟨c,d,e,hcn,hdn,hen,rfl⟩ := connected_six_order H hc hcard hs
  have hA : insert c triad∈growLiteral1 := by
    rw [←growLiteral1_eq]
    exact mem_grow_of _ (by simp) hcn
  have hB : insert d (insert c triad)∈growLiteral2 := by
    rw [←growLiteral2_eq]
    exact mem_grow_of _ hA hdn
  rw [←prefixGroups_eq] at hB
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hB
  exact prefix_cert j _ hj e hen hv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma literal_orbit (H : Finset (ℤ × ℤ)) (h : H∈literal) :
    ∃ (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool)),
      (∀ u, cellsOf (fV u)=(cellsOf u).image fC) ∧ (H.image fC=shape5 ∨ H.image fC=shape16 ∨ H.image fC=shape22 ∨ H.image fC=shape32) := by
  simp only [literal,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (0))), ((((Equiv.refl _).trans shearVert).trans swapVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-2, 0), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (0))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨(((Equiv.refl _).trans swapCell).trans (transCell (0) (0))), (((Equiv.refl _).trans swapVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-2, 1), (-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans swapCell).trans (transCell (0) (0))) = shape32 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inr rfl)))
  · refine ⟨((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (1))), ((((Equiv.refl _).trans swapVert).trans shearVert).trans (transVert (0) (1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-2, 1), (-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (1))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨((((Equiv.refl _).trans swapCell).trans flipCell).trans (transCell (0) (-1))), ((((Equiv.refl _).trans swapVert).trans flipVert).trans (transVert (0) (-1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-2, 1), (-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans swapCell).trans flipCell).trans (transCell (0) (-1))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨((((Equiv.refl _).trans swapCell).trans flipCell).trans (transCell (0) (0))), ((((Equiv.refl _).trans swapVert).trans flipVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-2, 1), (-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans swapCell).trans flipCell).trans (transCell (0) (0))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨(((Equiv.refl _).trans swapCell).trans (transCell (0) (1))), (((Equiv.refl _).trans swapVert).trans (transVert (0) (1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-2, 2), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans swapCell).trans (transCell (0) (1))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨(((((Equiv.refl _).trans swapCell).trans shearCell).trans flipCell).trans (transCell (0) (0))), (((((Equiv.refl _).trans swapVert).trans shearVert).trans flipVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-2, 2), (-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans swapCell).trans shearCell).trans flipCell).trans (transCell (0) (0))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨(((((Equiv.refl _).trans swapCell).trans shearCell).trans flipCell).trans (transCell (0) (-1))), (((((Equiv.refl _).trans swapVert).trans shearVert).trans flipVert).trans (transVert (0) (-1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans swapCell).trans shearCell).trans flipCell).trans (transCell (0) (-1))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨(((Equiv.refl _).trans shearCell).trans (transCell (0) (0))), (((Equiv.refl _).trans shearVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_trans, Finset.image_image]
    · have E : ({(-2, 3), (-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans shearCell).trans (transCell (0) (0))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨(((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (1) (-1))), (((((Equiv.refl _).trans swapVert).trans shearVert).trans swapVert).trans (transVert (1) (-1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, -1), (-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (1) (-1))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (1) (-2))), ((((Equiv.refl _).trans shearVert).trans swapVert).trans (transVert (1) (-2))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, -1), (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (1) (-2))) = shape32 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inr rfl)))
  · refine ⟨((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (1) (-1))), ((((Equiv.refl _).trans shearVert).trans swapVert).trans (transVert (1) (-1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, -1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (1) (-1))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (0))), ((((Equiv.refl _).trans shearVert).trans swapVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 0), (-1, 1), (0, 0), (0, 1), (0, 2), (1, 0)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (0))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (0))), ((((Equiv.refl _).trans swapVert).trans shearVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0), (2, -1)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (0))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨(((Equiv.refl _).trans swapCell).trans (transCell (0) (1))), (((Equiv.refl _).trans swapVert).trans (transVert (0) (1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0), (2, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans swapCell).trans (transCell (0) (1))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨(((((Equiv.refl _).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (-1))), (((((Equiv.refl _).trans shearVert).trans swapVert).trans flipVert).trans (transVert (0) (-1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (-1))) = shape32 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inr rfl)))
  · refine ⟨((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (0))), ((((Equiv.refl _).trans shearVert).trans swapVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 0), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (0))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨((((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (0))), ((((((Equiv.refl _).trans swapVert).trans shearVert).trans swapVert).trans flipVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)).image ((((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (0))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (0))), ((((Equiv.refl _).trans swapVert).trans shearVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0), (2, -1)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (0))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (1))), ((((Equiv.refl _).trans shearVert).trans swapVert).trans (transVert (0) (1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (1))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨((Equiv.refl _).trans (transCell (1) (-1))), ((Equiv.refl _).trans (transVert (1) (-1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 1), (-1, 2), (-1, 3), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image ((Equiv.refl _).trans (transCell (1) (-1))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨(((Equiv.refl _).trans shearCell).trans (transCell (0) (0))), (((Equiv.refl _).trans shearVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 1), (-1, 2), (0, -1), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans shearCell).trans (transCell (0) (0))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (1))), ((((Equiv.refl _).trans swapVert).trans shearVert).trans (transVert (0) (1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0), (2, -1)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (1))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨(((Equiv.refl _).trans swapCell).trans (transCell (0) (0))), (((Equiv.refl _).trans swapVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0), (2, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans swapCell).trans (transCell (0) (0))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨(((((Equiv.refl _).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (0))), (((((Equiv.refl _).trans shearVert).trans swapVert).trans flipVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 1), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (0))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨((((Equiv.refl _).trans shearCell).trans flipCell).trans (transCell (0) (0))), ((((Equiv.refl _).trans shearVert).trans flipVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_shear, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans flipCell).trans (transCell (0) (0))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨(((Equiv.refl _).trans flipCell).trans (transCell (0) (-1))), (((Equiv.refl _).trans flipVert).trans (transVert (0) (-1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 1), (0, 0), (0, 1), (1, -2), (1, -1), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans flipCell).trans (transCell (0) (-1))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨((((Equiv.refl _).trans shearCell).trans flipCell).trans (transCell (0) (0))), ((((Equiv.refl _).trans shearVert).trans flipVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_shear, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0), (2, -2)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans flipCell).trans (transCell (0) (0))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨(((((Equiv.refl _).trans swapCell).trans shearCell).trans flipCell).trans (transCell (0) (0))), (((((Equiv.refl _).trans swapVert).trans shearVert).trans flipVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0), (2, 0)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans swapCell).trans shearCell).trans flipCell).trans (transCell (0) (0))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨((((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (-1))), ((((((Equiv.refl _).trans swapVert).trans shearVert).trans swapVert).trans flipVert).trans (transVert (0) (-1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (1, 2)} : Finset (ℤ × ℤ)).image ((((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (-1))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨((((Equiv.refl _).trans swapCell).trans flipCell).trans (transCell (0) (0))), ((((Equiv.refl _).trans swapVert).trans flipVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (2, -1)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans swapCell).trans flipCell).trans (transCell (0) (0))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨(((((Equiv.refl _).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (0))), (((((Equiv.refl _).trans shearVert).trans swapVert).trans flipVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (2, 1)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (0))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨((((Equiv.refl _).trans swapCell).trans flipCell).trans (transCell (0) (-1))), ((((Equiv.refl _).trans swapVert).trans flipVert).trans (transVert (0) (-1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 1), (0, 0), (0, 1), (1, 0), (2, -1), (2, 0)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans swapCell).trans flipCell).trans (transCell (0) (-1))) = shape32 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inr rfl)))
  · refine ⟨((Equiv.refl _).trans (transCell (1) (-2))), ((Equiv.refl _).trans (transVert (1) (-2))), ?_, ?_⟩
    · intro u
      simp [cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 2), (-1, 3), (0, 0), (0, 1), (0, 2), (1, 0)} : Finset (ℤ × ℤ)).image ((Equiv.refl _).trans (transCell (1) (-2))) = shape32 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inr rfl)))
  · refine ⟨(((Equiv.refl _).trans shearCell).trans (transCell (0) (0))), (((Equiv.refl _).trans shearVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 2), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans shearCell).trans (transCell (0) (0))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨(((Equiv.refl _).trans flipCell).trans (transCell (0) (-1))), (((Equiv.refl _).trans flipVert).trans (transVert (0) (-1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 2), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans flipCell).trans (transCell (0) (-1))) = shape32 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inr rfl)))
  · refine ⟨(((Equiv.refl _).trans flipCell).trans (transCell (0) (0))), (((Equiv.refl _).trans flipVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans flipCell).trans (transCell (0) (0))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨(((Equiv.refl _).trans shearCell).trans (transCell (0) (1))), (((Equiv.refl _).trans shearVert).trans (transVert (0) (1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0), (2, -1)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans shearCell).trans (transCell (0) (1))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨(((Equiv.refl _).trans swapCell).trans (transCell (0) (0))), (((Equiv.refl _).trans swapVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 2), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans swapCell).trans (transCell (0) (0))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨(((Equiv.refl _).trans shearCell).trans (transCell (1) (-1))), (((Equiv.refl _).trans shearVert).trans (transVert (1) (-1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_trans, Finset.image_image]
    · have E : ({(-1, 3), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans shearCell).trans (transCell (1) (-1))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨(((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (0))), (((((Equiv.refl _).trans swapVert).trans shearVert).trans swapVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(0, -2), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (0))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨((Equiv.refl _).trans (transCell (0) (1))), ((Equiv.refl _).trans (transVert (0) (1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_trans, Finset.image_image]
    · have E : ({(0, -1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0)} : Finset (ℤ × ℤ)).image ((Equiv.refl _).trans (transCell (0) (1))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨(((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (1))), (((((Equiv.refl _).trans swapVert).trans shearVert).trans swapVert).trans (transVert (0) (1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(0, -1), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (1))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨((Equiv.refl _).trans (transCell (0) (1))), ((Equiv.refl _).trans (transVert (0) (1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_trans, Finset.image_image]
    · have E : ({(0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (2, -2)} : Finset (ℤ × ℤ)).image ((Equiv.refl _).trans (transCell (0) (1))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨(((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (0))), (((((Equiv.refl _).trans swapVert).trans shearVert).trans swapVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (2, 0)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (0))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨(((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (0))), (((((Equiv.refl _).trans swapVert).trans shearVert).trans swapVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(0, -1), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (0))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨((Equiv.refl _).trans (transCell (0) (0))), ((Equiv.refl _).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_trans, Finset.image_image]
    · have E : ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)} : Finset (ℤ × ℤ)).image ((Equiv.refl _).trans (transCell (0) (0))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨((Equiv.refl _).trans (transCell (0) (0))), ((Equiv.refl _).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_trans, Finset.image_image]
    · have E : ({(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, -1)} : Finset (ℤ × ℤ)).image ((Equiv.refl _).trans (transCell (0) (0))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨((Equiv.refl _).trans (transCell (0) (0))), ((Equiv.refl _).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_trans, Finset.image_image]
    · have E : ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, -1)} : Finset (ℤ × ℤ)).image ((Equiv.refl _).trans (transCell (0) (0))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨(((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (1))), (((((Equiv.refl _).trans swapVert).trans shearVert).trans swapVert).trans (transVert (0) (1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 1)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (1))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨(((Equiv.refl _).trans flipCell).trans (transCell (0) (0))), (((Equiv.refl _).trans flipVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_trans, Finset.image_image]
    · have E : ({(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans flipCell).trans (transCell (0) (0))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨((Equiv.refl _).trans (transCell (0) (0))), ((Equiv.refl _).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_trans, Finset.image_image]
    · have E : ({(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2)} : Finset (ℤ × ℤ)).image ((Equiv.refl _).trans (transCell (0) (0))) = shape32 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inr rfl)))
  · refine ⟨(((Equiv.refl _).trans shearCell).trans (transCell (0) (1))), (((Equiv.refl _).trans shearVert).trans (transVert (0) (1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_trans, Finset.image_image]
    · have E : ({(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -1)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans shearCell).trans (transCell (0) (1))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨((((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (0))), ((((((Equiv.refl _).trans swapVert).trans shearVert).trans swapVert).trans flipVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2)} : Finset (ℤ × ℤ)).image ((((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (0))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨((((Equiv.refl _).trans shearCell).trans flipCell).trans (transCell (0) (-1))), ((((Equiv.refl _).trans shearVert).trans flipVert).trans (transVert (0) (-1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_shear, cellsOf_trans, Finset.image_image]
    · have E : ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -2)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans flipCell).trans (transCell (0) (-1))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨(((((Equiv.refl _).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (-1))), (((((Equiv.refl _).trans shearVert).trans swapVert).trans flipVert).trans (transVert (0) (-1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_flip, cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 1)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (-1))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (0))), ((((Equiv.refl _).trans swapVert).trans shearVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -2)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (0))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨(((Equiv.refl _).trans swapCell).trans (transCell (1) (-1))), (((Equiv.refl _).trans swapVert).trans (transVert (1) (-1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans swapCell).trans (transCell (1) (-1))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (1))), ((((Equiv.refl _).trans shearVert).trans swapVert).trans (transVert (0) (1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (1))) = shape22 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inl rfl)))
  · refine ⟨((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (0))), ((((Equiv.refl _).trans shearVert).trans swapVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (0))) = shape32 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inr rfl)))
  · refine ⟨((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (1) (-1))), ((((Equiv.refl _).trans swapVert).trans shearVert).trans (transVert (1) (-1))), ?_, ?_⟩
    · intro u
      simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, -1)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (1) (-1))) = shape16 := by decide
      rw [E]
      exact (Or.inr (Or.inl rfl))
  · refine ⟨(((Equiv.refl _).trans swapCell).trans (transCell (0) (0))), (((Equiv.refl _).trans swapVert).trans (transVert (0) (0))), ?_, ?_⟩
    · intro u
      simp [cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans swapCell).trans (transCell (0) (0))) = shape5 := by decide
      rw [E]
      exact (Or.inl rfl)
  · refine ⟨(((Equiv.refl _).trans swapCell).trans (transCell (1) (-2))), (((Equiv.refl _).trans swapVert).trans (transVert (1) (-2))), ?_, ?_⟩
    · intro u
      simp [cellsOf_swap, cellsOf_trans, Finset.image_image]
    · have E : ({(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, -1)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans swapCell).trans (transCell (1) (-2))) = shape32 := by decide
      rw [E]
      exact (Or.inr (Or.inr (Or.inr rfl)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem full_geometry : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := by
  let Good (G : Finset (ℤ × ℤ)) : Prop :=
    ∃ (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool)),
      (∀ u, cellsOf (fV u)=(cellsOf u).image fC) ∧ (G.image fC = {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)} ∨
      G.image fC = {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, -1)} ∨
      G.image fC = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, -1)} ∨
      G.image fC = {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2)})
  have pull (H : Finset (ℤ × ℤ)) (fC : Equiv.Perm (ℤ × ℤ))
      (fV : Equiv.Perm (ℤ × ℤ × Bool))
      (hf : ∀ u, cellsOf (fV u)=(cellsOf u).image fC)
      (hg : Good (H.image fC)) : Good H := by
    obtain ⟨gC,gV,hg,hm⟩ := hg
    refine ⟨fC.trans gC,fV.trans gV,?_,?_⟩
    · intro u
      change cellsOf (gV (fV u))=(cellsOf u).image (fC.trans gC)
      rw [hg,hf,Finset.image_image] <;> rfl
    · have E : H.image (fC.trans gC)=(H.image fC).image gC := by
        rw [Finset.image_image] <;> rfl
      rw [E]
      exact hm
  have norm (H : Finset (ℤ × ℤ)) (hc : (cellGraph.induce (H:Set (ℤ × ℤ))).Connected)
      (hcard : H.card=6) (hv : (verts H).card=23) (hs : triad⊆H) : Good H :=
    literal_orbit H (connected_six_mem H hc hcard hv hs)
  intro H hB hcard hvcard ⟨v,hsub_v⟩
  let fC := transCell (-v.1) (-v.2.1)
  let fV := transVert (-v.1) (-v.2.1)
  apply pull H fC fV (cellsOf_trans (-v.1) (-v.2.1))
  let H₁ := H.image fC
  have hc₁ : (cellGraph.induce (H₁ : Set (ℤ × ℤ))).Connected :=
    cellAdj_of_perm _ (cellAdj_trans _ _) H hB.2.1
  have hcard₁ : H₁.card=6 := by rw [Finset.card_image_of_injective _ fC.injective]; exact hcard
  have hv₁ : (verts H₁).card=23 := by
    have E := verts_perm_card fC fV (cellsOf_trans _ _) H
    exact E.symm ▸ hvcard
  have hsub₁ : cellsOf (0,0,v.2.2)⊆H₁ := by
    have hv0 : fV v=(0,0,v.2.2) := by rcases v with ⟨a,b,t⟩;simp [fV,transVert]
    rw [←hv0]
    change cellsOf (transVert (-v.1) (-v.2.1) v)⊆H.image fC
    rw [cellsOf_trans]
    exact Finset.image_subset_image hsub_v
  cases hs : v.2.2
  · rw [hs] at hsub₁
    apply pull H₁ flipCell flipVert cellsOf_flip
    apply norm _ (cellAdj_of_perm _ cellAdj_flip H₁ hc₁)
    · rw [Finset.card_image_of_injective _ flipCell.injective];exact hcard₁
    · rw [verts_perm_card flipCell flipVert cellsOf_flip];exact hv₁
    · have E : triad=(cellsOf (0,0,false)).image flipCell := by decide
      rw [E];exact Finset.image_subset_image hsub₁
  · rw [hs] at hsub₁
    have E : triad=cellsOf (0,0,true) := by decide
    exact norm H₁ hc₁ hcard₁ hv₁ (E ▸ hsub₁)


end Astra2.BenzenoidSixEnumeration.H2

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 :=
  Astra2.BenzenoidSixEnumeration.H2.full_geometry
