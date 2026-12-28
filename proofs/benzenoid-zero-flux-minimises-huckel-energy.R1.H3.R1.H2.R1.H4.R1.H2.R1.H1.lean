import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib
/-!
# Zero-flux maximality for exactly two adjacent interior vertices

Credit: @nlhoahiep (problem), merged reduction authors, @SirMacke's
public alternate source for identifying the prior Lieb–Loss result and
two elementary Hermitian connection lemmas, @yhay81 for the earlier
four-cell framework, @damred (this proof). The genuine merged
catacondensed proof da5a685f45c503ac9cbaecb17279c101bb1cbfee supplies
explicitly credited triangular-grid and finite Coulson helpers.

Exact physical diamond core and four grafted catacondensed sectors:
eliminate the two centers, compare five signed determinant invariants of
each effective sector, pay the two negative Fourier contributions by
weighted cosine budgets, and apply the exact four-port Schur and
spectral Coulson transfer. No size, length, or phase restriction.
-/


section

/-!
Public merged catacondensed H2 helper prefix, exact adapted namespace. Blob da5a685f45c503ac9cbaecb17279c101bb1cbfee; original credits retained. Direct standalone catacondensed H2 proof. Mathematical prior result: E. H. Lieb and M. Loss, Fluxes, Laplacians and Kasteleyn's theorem (1993), Theorem 5.1. Credit original problem @nlhoahiep; merged reduction authors; @SirMacke's pinned public alternate source for identifying the prior result and the two elementary Hermitian connection lemmas. The independent proof below uses exact F₂ triangular-grid filling and integration, induced tree counting, the Leibniz determinant bound, and an elementary derivative-based finite Coulson comparison. No dependence on any unmerged reduction.
-/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section

open Finset
open scoped BigOperators
namespace FluxParity
abbrev F₂ := ZMod 2
lemma add_self_zero (x : F₂) : x+x=0 := ZModModule.add_self x

noncomputable def pref (A : ℤ) (f : ℤ → F₂) (a : ℤ) : F₂ :=
  ∑ i ∈ Ico A a, f i

lemma pref_left (A : ℤ) (f : ℤ → F₂) (a : ℤ) (ha : a ≤ A) : pref A f a = 0 := by
  simp [pref, Finset.Ico_eq_empty_of_le ha]

lemma pref_step (A : ℤ) (f : ℤ → F₂) (hf : ∀ i < A, f i=0) (a : ℤ) :
    pref A f (a+1) = pref A f a + f a := by
  by_cases ha : A ≤ a
  · have hs : Ico A (a+1) = insert a (Ico A a) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [pref, hs, Finset.sum_insert (by simp), ← pref, add_comm]
  · have hlt : a < A := lt_of_not_ge ha
    rw [pref_left A f (a+1) (by omega), pref_left A f a hlt.le, hf a hlt, add_zero]

lemma shift_horizontal (A : ℤ) (h : ℤ → ℤ → F₂) (hzero : ∀ x < A, ∀ y, h x y=0)
    (a b : ℤ) :
    pref A (fun x => h x b) (a+1) + pref A (fun x => h x b) a = h a b := by
  rw [pref_step A _ (fun x hx => hzero x hx b)]
  rw [show pref A (fun x => h x b) a + h a b + pref A (fun x => h x b) a =
      (pref A (fun x => h x b) a + pref A (fun x => h x b) a) + h a b by abel,
      add_self_zero, zero_add]

lemma shift_vertical (A : ℤ) (h v : ℤ → ℤ → F₂)
    (hzero : ∀ x < A, ∀ y, h x y=0)
    (vzero : ∀ x ≤ A, ∀ y, v x y=0)
    (curl : ∀ x y, h x y+h x (y+1)=v x y+v (x+1) y)
    (a b : ℤ) :
    pref A (fun x => h x b) a + pref A (fun x => h x (b+1)) a = v a b := by
  by_cases ha : A≤a
  · induction a, ha using Int.leInduction with
    | base => simp [pref, vzero A le_rfl]
    | succ x hx ih =>
      rw [pref_step A _ (fun z hz => hzero z hz b),
        pref_step A _ (fun z hz => hzero z hz (b+1))]
      calc
        _ = (pref A (fun z => h z b) x + pref A (fun z => h z (b+1)) x) +
              (h x b + h x (b+1)) := by abel
        _ = v (x+1) b := by
          rw [ih, curl, ← add_assoc, add_self_zero, zero_add]
  · have hle : a ≤ A := le_of_lt (lt_of_not_ge ha)
    rw [pref_left A _ a hle, pref_left A _ a hle, vzero a hle, add_zero]

lemma add_swap_cancel (x y : F₂) : x + (x+y) = y := by rw [←add_assoc,add_self_zero,zero_add]

theorem triangle_potential (A : ℤ) (h v d : ℤ → ℤ → F₂)
    (hzero : ∀ x < A, ∀ y, h x y=0)
    (vzero : ∀ x ≤ A, ∀ y, v x y=0)
    (up : ∀ x y, h x y+v x y+d x y=0)
    (down : ∀ x y, h x (y+1)+v (x+1) y+d x y=0) :
    ∃ p : ℤ → ℤ → F₂,
      (∀ a≤A, ∀ b, p a b=0) ∧
      (∀ a b, p (a+1) b + p a b = h a b) ∧
      (∀ a b, p a (b+1) + p a b = v a b) ∧
      (∀ a b, p (a+1) b + p a (b+1)=d a b) := by
  have solve (x y z : F₂) (H : x+y+z=0) : x+y=z := by
    calc x+y = (x+y+z)+z := by rw [add_assoc,add_self_zero,add_zero]
         _ = z := by rw [H,zero_add]
  have sq (x y : ℤ) : h x y+h x (y+1)=v x y+v (x+1) y := by
    have H := solve _ _ _ (up x y)
    have V := solve _ _ _ (down x y)
    calc
      _ = ((h x y+v x y)+(h x (y+1)+v (x+1) y)) + (v x y+v (x+1) y) := by
        calc
          _ = h x y+h x (y+1)+(v x y+v x y)+(v (x+1) y+v (x+1) y) := by
            rw [add_self_zero,add_self_zero,add_zero,add_zero]
          _ = _ := by abel
      _ = _ := by rw [H,V,add_self_zero,zero_add]
  let p (a b:ℤ) := pref A (fun x=>h x b) a
  refine ⟨p, fun a ha b => pref_left A _ a ha, ?_, ?_, ?_⟩
  · exact shift_horizontal A h hzero
  · intro a b
    rw [add_comm]
    exact shift_vertical A h v hzero vzero sq a b
  · intro a b
    have H := shift_horizontal A h hzero a b
    have V := shift_vertical A h v hzero vzero sq a b
    change p (a+1) b + p a (b+1)=d a b
    change p (a+1) b + p a b = h a b at H
    change p a b + p a (b+1) = v a b at V
    calc
      _ = (p (a+1) b+p a b)+(p a b+p a (b+1)) := by
        calc
          _ = p (a+1) b + p a (b+1) + (p a b+p a b) := by rw [add_self_zero,add_zero]
          _ = _ := by abel
      _ = _ := by rw [H,V,solve _ _ _ (up a b)]

lemma eq_of_sum_zero (x y : F₂) (h : x+y=0) : x=y := by
  calc x = (x+y)+y := by rw [add_assoc,add_self_zero,add_zero]
       _ = y := by rw [h,zero_add]

theorem triangle_fill (B : ℤ) (h v d : ℤ → ℤ → F₂)
    (hzero : ∀ a b, b<B → h a b=0)
    (vzero : ∀ a b, b<B → v a b=0)
    (dzero : ∀ a b, b<B → d a b=0)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    ∃ U D : ℤ → ℤ → F₂,
      (∀ a b, U a b+D a (b-1)=h a b) ∧
      (∀ a b, U a b+D (a-1) b=v a b) ∧
      (∀ a b, U a b+D a b=d a b) ∧
      (∀ a, (∀ b, h a b=0 ∧ d a b=0) → (∀ b, U a b=0 ∧ D a b=0)) := by
  let H (x y : ℤ) := h y x+d y x
  let V (x y : ℤ) := v (y+1) (x-1)+d (y+1) (x-1)
  have hz : ∀ x<B, ∀ y, H x y=0 := by
    intro x hx y
    simp [H,hzero y x hx,dzero y x hx]
  have vz : ∀ x≤B, ∀ y, V x y=0 := by
    intro x hx y
    simp [V,vzero (y+1) (x-1) (by omega),dzero (y+1) (x-1) (by omega)]
  have curl (x y : ℤ) : H x y+H x (y+1)=V x y+V (x+1) y := by
    apply eq_of_sum_zero
    have e := even (y+1) x
    have e' : h (y+1) x+h y x+v (y+1) x+v (y+1) (x-1)+
        d y x+d (y+1) (x-1)=0 := by
      simpa only [add_sub_cancel_right] using e
    unfold H V
    rw [add_sub_cancel_right]
    calc
      _ = (h (y+1) x+h y x+v (y+1) x+v (y+1) (x-1)+d y x+d (y+1) (x-1))+
          (d (y+1) x+d (y+1) x) := by abel
      _ = 0 := by rw [e',add_self_zero,add_zero]
  let D (a b : ℤ) := pref B (fun x=>H x a) (b+1)
  let U (a b : ℤ) := D a b + d a b
  refine ⟨U,D,?_,?_,?_,?_⟩
  · intro a b
    have H' := shift_horizontal B H hz b a
    change D a b + pref B (fun x=>H x a) b = h a b+d a b at H'
    have HD : pref B (fun x=>H x a) b = D a (b-1) := by unfold D; rw [sub_add_cancel]
    rw [HD] at H'
    change D a b+d a b+D a (b-1)=h a b
    calc
      _ = (D a b+D a (b-1))+d a b := by abel
      _ = _ := by rw [H',add_assoc,add_self_zero,add_zero]
  · intro a b
    have V' := shift_vertical B H V hz vz curl (b+1) (a-1)
    dsimp only [V] at V'
    simp only [sub_add_cancel, add_sub_cancel_right] at V'
    change D (a-1) b+D a b=v a b+d a b at V'
    change D a b+d a b+D (a-1) b=v a b
    calc
      _ = (D (a-1) b+D a b)+d a b := by abel
      _ = _ := by rw [V',add_assoc,add_self_zero,add_zero]
  · intro a b
    change D a b+d a b+D a b=d a b
    calc _ = (D a b+D a b)+d a b := by abel
         _ = _ := by rw [add_self_zero,zero_add]
  · intro a ha b
    have HD : D a b=0 := by
      unfold D H pref
      apply Finset.sum_eq_zero
      intro i hi
      rw [(ha i).1,(ha i).2,add_zero]
    exact ⟨by simp [U,HD,(ha b).2],HD⟩

end FluxParity


open Finset
open scoped BigOperators
namespace FluxHex
abbrev Cell := ℤ × ℤ
abbrev Vertex := ℤ × ℤ × Bool

lemma grid_neighbors (a b c d : ℤ) :
    cellGraph.Adj (a,b) (c,d) ↔
      (c,d)=(a+1,b) ∨ (c,d)=(a-1,b) ∨ (c,d)=(a,b+1) ∨
      (c,d)=(a,b-1) ∨ (c,d)=(a+1,b-1) ∨ (c,d)=(a-1,b+1) := by
  simp [cellGraph, cellAdj, Prod.mk_sub_mk, Prod.mk.injEq] <;> omega

lemma corner_iff (c : Cell) (v : Vertex) : v ∈ corners c ↔ c ∈ cellsOf v := by
  rcases c with ⟨a,b⟩
  rcases v with ⟨x,y,s⟩
  cases s <;> simp [corners,cellsOf,Prod.mk.injEq] <;> omega

lemma vert_iff (H : Finset Cell) (v : Vertex) :
    v ∈ verts H ↔ ∃ c ∈ H, c ∈ cellsOf v := by
  simp [verts,corner_iff]

lemma cells_card (v : Vertex) : (cellsOf v).card=3 := by
  rcases v with ⟨a,b,s⟩
  cases s <;> (unfold cellsOf; rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp <;> omega)

lemma no_triple (H : Finset Cell)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2) (v : Vertex) :
    ¬ cellsOf v ⊆ H := by
  intro hs
  have he : cellsOf v ∩ H = cellsOf v := Finset.inter_eq_left.mpr hs
  have hnon : (cellsOf v).Nonempty := Finset.card_pos.mp (by rw [cells_card]; decide)
  obtain ⟨c,hc⟩ := hnon
  have hv := (vert_iff H v).mpr ⟨c,hs hc,hc⟩
  have h := hcata v hv
  rw [he,cells_card] at h
  omega

def lace (u v : Vertex) : Prop := u≠v ∧ (cellsOf u ∩ cellsOf v).card=2

lemma inter_diag (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b,false) = {(a+1,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma inter_horizontal (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b-1,false) = {(a,b),(a+1,b)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma inter_vertical (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a-1,b,false) = {(a,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma lace_symm {u v : Vertex} (h : lace u v) : lace v u :=
  ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩

lemma lace_up (a b : ℤ) (w : Vertex) :
    lace (a,b,true) w ↔ w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false) := by
  constructor
  · intro h
    obtain ⟨hn,hc⟩ := h
    have hlt : 1<(cellsOf (a,b,true) ∩ cellsOf w).card := by omega
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
    rcases x with ⟨i,j⟩
    rcases y with ⟨k,l⟩
    rcases w with ⟨c,d,s⟩
    cases s <;> simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
  · rintro (rfl|rfl|rfl)
    · refine ⟨by simp,?_⟩
      rw [inter_diag, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_horizontal, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_vertical, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega

lemma lace_down (a b : ℤ) (w : Vertex) :
    lace (a,b,false) w ↔ w=(a,b,true) ∨ w=(a,b+1,true) ∨ w=(a+1,b,true) := by
  constructor
  · intro h
    rcases w with ⟨c,d,s⟩
    cases s
    · obtain ⟨hn,hc⟩ := h
      have hlt : 1<(cellsOf (a,b,false) ∩ cellsOf (c,d,false)).card := by omega
      obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
      rcases x with ⟨i,j⟩
      rcases y with ⟨k,l⟩
      simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
    · have h' := (lace_up c d (a,b,false)).mp (lace_symm h)
      simp only [Prod.mk.injEq, and_true] at h' ⊢
      omega
  · rintro (rfl|rfl|rfl) <;> apply lace_symm
    · exact (lace_up a b _).mpr (Or.inl rfl)
    · exact (lace_up a (b+1) _).mpr (Or.inr (Or.inl (by congr <;> omega)))
    · exact (lace_up (a+1) b _).mpr (Or.inr (Or.inr (by congr <;> omega)))

end FluxHex

namespace FluxHex
open FluxParity
lemma connected_constant {V β : Type*} (G : SimpleGraph V) (c : G.Connected)
    (f : V → β) (hf : ∀ u v, G.Adj u v → f u=f v) (u v : V) : f u=f v := by
  obtain ⟨p⟩ := c.preconnected u v
  induction p with
  | nil => rfl
  | cons h p ih => exact (hf _ _ h).trans ih

lemma cell_bounds (H : Finset Cell) :
    ∃ B A : ℤ, (∀ a b, b<B → (a,b)∉H) ∧ (∀ a b, A<a → (a,b)∉H) := by
  obtain ⟨B,hB⟩ := (H.image Prod.snd).bddBelow
  obtain ⟨A,hA⟩ := (H.image Prod.fst).bddAbove
  refine ⟨B,A,?_,?_⟩
  · intro a b hb h
    exact (not_le_of_gt hb) (hB (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd h)))
  · intro a b ha h
    exact (not_le_of_gt ha) (hA (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst h)))


end FluxHex
end
end Astra2.BenzenoidOneInterior.Geometry

end


section

namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity

theorem one_triangle_cut_no_even_flags (H : Finset Cell) (hB : IsBenzenoid H)
    (a₀ b₀ : ℤ) (s : Bool)
    (huniq : ∀ w : Vertex, cellsOf w ⊆ H → w = (a₀,b₀,s))
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (hcut : d a₀ b₀ = 0)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    (∀ a b, h a b=0) ∧ (∀ a b, v a b=0) ∧ (∀ a b, d a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have Uout (a b : ℤ) (hn : ¬ cellsOf (a,b,true) ⊆ H) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have Dout (a b : ℤ) (hn : ¬ cellsOf (a,b,false) ⊆ H) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  have bot : U a₀ b₀=0 ∧ D a₀ b₀=0 := by
    cases s
    · have hU : U a₀ b₀=0 := by
        apply Uout
        intro h
        have e := huniq (a₀,b₀,true) h
        simp at e
      have e := eD a₀ b₀
      rw [hU,zero_add,hcut] at e
      exact ⟨hU,e⟩
    · have hD : D a₀ b₀=0 := by
        apply Dout
        intro h
        have e := huniq (a₀,b₀,false) h
        simp at e
      have e := eD a₀ b₀
      rw [hD,add_zero,hcut] at e
      exact ⟨e,hD⟩
  have AU (a b : ℤ) : U a b=0 := by
    by_cases h : (a,b)=(a₀,b₀)
    · obtain ⟨ha,hb⟩ := Prod.mk.inj h
      rw [ha,hb]
      exact bot.1
    · apply Uout
      intro hsub
      exact h (congrArg (fun w : Vertex => (w.1,w.2.1)) (huniq (a,b,true) hsub))
  have AD (a b : ℤ) : D a b=0 := by
    by_cases h : (a,b)=(a₀,b₀)
    · obtain ⟨ha,hb⟩ := Prod.mk.inj h
      rw [ha,hb]
      exact bot.2
    · apply Dout
      intro hsub
      exact h (congrArg (fun w : Vertex => (w.1,w.2.1)) (huniq (a,b,false) hsub))
  exact ⟨fun a b => by simpa only [AU,AD,add_zero] using (eH a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eV a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eD a b).symm⟩

end FluxHex
end Astra2.BenzenoidOneInterior.Geometry

end


section

namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators
namespace FluxCycle
abbrev F₂ := ZMod 2

noncomputable def flag {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : F₂ := by
  classical
  exact if p.toSubgraph.Adj x y then 1 else 0

lemma flag_symm {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : flag p x y = flag p y x := by
  classical
  unfold flag
  rw [show p.toSubgraph.Adj x y = p.toSubgraph.Adj y x from propext ⟨fun h=>h.symm,fun h=>h.symm⟩]

lemma flag_nonzero {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : flag p x y≠0 ↔ p.toSubgraph.Adj x y := by
  classical
  unfold flag
  split <;> simp_all

lemma cycle_neighbor_parity {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) (x : V)
    (N : Finset V) (hN : ∀ y, G.Adj x y → y∈N) :
    (∑ y ∈ N, flag p x y)=0 := by
  classical
  let T := N.filter (p.toSubgraph.Adj x)
  have he : (↑T : Set V)=p.toSubgraph.neighborSet x := by
    ext y
    simp only [T,Finset.mem_coe, Finset.mem_filter, SimpleGraph.Subgraph.mem_neighborSet]
    exact ⟨fun h=>h.2,fun h=>⟨hN y (p.toSubgraph.adj_sub h),h⟩⟩
  have hc : (T.card : F₂)=0 := by
    by_cases h : x∈p.support
    · have h' := hp.ncard_neighborSet_toSubgraph_eq_two h
      rw [←he, Set.ncard_coe_finset] at h'
      rw [h']
      decide
    · have ht : T=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact h (p.mem_support_of_adj_toSubgraph (Finset.mem_filter.mp hy).2)
      simp [ht]
  unfold flag
  rw [←Finset.sum_filter]
  simpa [T] using hc

end FluxCycle

namespace FluxHex
open FluxCycle
open scoped BigOperators
lemma grid_sum_neighbors (a b : ℤ) (f : Cell → FluxCycle.F₂) :
    (∑ w ∈ ({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell), f w)
    = f (a+1,b)+f (a-1,b)+f (a,b+1)+f (a,b-1)+f (a-1,b+1)+f (a+1,b-1) := by
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] <;> abel

theorem every_dual_cycle_contains_unique_diagonal (H : Finset Cell)
    (hB : IsBenzenoid H) (a₀ b₀ : ℤ) (s : Bool)
    (huniq : ∀ w : Vertex, cellsOf w ⊆ H → w=(a₀,b₀,s))
    {u : ↑(H : Set Cell)} (c : (cellGraph.induce (H : Set Cell)).Walk u u) (hc : c.IsCycle) :
    (c.map (⟨Subtype.val, fun {_ _} h => h⟩ :
      cellGraph.induce (H : Set Cell) →g cellGraph)).toSubgraph.Adj
      (a₀+1,b₀) (a₀,b₀+1) := by
  classical
  by_contra hnc
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel] 
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  have hcut : d a₀ b₀=0 := by
    by_contra hn
    exact hnc ((flag_nonzero p _ _).mp hn)
  have allzero := one_triangle_cut_no_even_flags H hB a₀ b₀ s huniq h v d
    (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
    (fun a b => flagH (a+1,b) (a,b+1)) hcut heven
  have hadj := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨a,b,ha⟩ : ∃ a b, φ u=(a,b) := ⟨(φ u).1,(φ u).2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, p.snd=(i,j) := ⟨p.snd.1,p.snd.2,rfl⟩
  have hadj' : p.toSubgraph.Adj (a,b) (i,j) := by simpa only [ha,hb] using hadj
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hadj'
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hadj') with e|e|e|e|e|e
  · rw [e] at H0
    exact H0 (allzero.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [h,sub_add_cancel] using allzero.1 (a-1) b)
  · rw [e] at H0
    exact H0 (allzero.2.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [v,sub_add_cancel] using allzero.2.1 a (b-1))
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 a (b-1))
  · rw [e] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 (a-1) b)

end FluxHex
end Astra2.BenzenoidOneInterior.Geometry

end


section

namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity

/-- The finite F₂ fill of every even edge flag vanishes on all elementary
triangles not actually contained in a hole-free physical cell set. -/
theorem finite_triangle_fill_support (H : Finset Cell) (hB : IsBenzenoid H)
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    ∃ U D : ℤ → ℤ → FluxParity.F₂,
      (∀ a b, U a b + D a (b-1) = h a b) ∧
      (∀ a b, U a b + D (a-1) b = v a b) ∧
      (∀ a b, U a b + D a b = d a b) ∧
      (∀ a b, ¬ cellsOf (a,b,true) ⊆ H → U a b=0) ∧
      (∀ a b, ¬ cellsOf (a,b,false) ⊆ H → D a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have Uout (a b : ℤ) (hn : ¬ cellsOf (a,b,true) ⊆ H) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have Dout (a b : ℤ) (hn : ¬ cellsOf (a,b,false) ⊆ H) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  exact ⟨U,D,eH,eV,eD,Uout,Dout⟩

end FluxHex
end Astra2.BenzenoidOneInterior.Geometry

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset FluxCycle
open scoped BigOperators

/-- Every cycle edge of an arbitrary physical hole-free cell set is incident
to a full elementary triangle on at least one side; in particular each
endpoint belongs to the union of complete triangular faces. -/
theorem dual_cycle_edges_in_complete_triangles (H C : Finset Cell) (hB : IsBenzenoid H)
    (hcore : ∀ w : Vertex, cellsOf w⊆H → cellsOf w⊆C)
    {u : ↑(H : Set Cell)} (c : (cellGraph.induce (H : Set Cell)).Walk u u) (hc : c.IsCycle)
    (x y : ↑(H : Set Cell)) (hadj : c.toSubgraph.Adj x y) :
    x.val∈C ∧ y.val∈C := by
  classical
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel] 
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  obtain ⟨U,D,eH,eV,eD,Uout,Dout⟩ :=
    finite_triangle_fill_support H hB h v d
      (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
      (fun a b => flagH (a+1,b) (a,b+1)) heven
  have HC (a b : ℤ) (hn : h a b≠0) : (a,b)∈C ∧ (a+1,b)∈C := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨hcore _ hU (by simp [cellsOf]),hcore _ hU (by simp [cellsOf])⟩
    · have hD : cellsOf (a,b-1,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eH,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨hcore _ hD (by simp [cellsOf]),hcore _ hD (by simp [cellsOf])⟩
  have VC (a b : ℤ) (hn : v a b≠0) : (a,b)∈C ∧ (a,b+1)∈C := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨hcore _ hU (by simp [cellsOf]),hcore _ hU (by simp [cellsOf])⟩
    · have hD : cellsOf (a-1,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eV,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨hcore _ hD (by simp [cellsOf]),hcore _ hD (by simp [cellsOf])⟩
  have DC (a b : ℤ) (hn : d a b≠0) : (a+1,b)∈C ∧ (a,b+1)∈C := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨hcore _ hU (by simp [cellsOf]),hcore _ hU (by simp [cellsOf])⟩
    · have hD : cellsOf (a,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eD,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨hcore _ hD (by simp [cellsOf]),hcore _ hD (by simp [cellsOf])⟩
  have hpAdj : p.toSubgraph.Adj x.val y.val := by
    change (c.map φ).toSubgraph.Adj (φ x) (φ y)
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    exact ⟨x,y,hadj,rfl,rfl⟩
  obtain ⟨a,b,ha⟩ : ∃ a b, x.val=(a,b) := ⟨x.val.1,x.val.2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, y.val=(i,j) := ⟨y.val.1,y.val.2,rfl⟩
  rw [ha,hb] at hpAdj ⊢
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hpAdj
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hpAdj) with E|E|E|E|E|E
  · rw [E] at H0 ⊢
    exact HC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    simpa only [sub_add_cancel,and_comm] using HC (a-1) b (by simpa only [h,sub_add_cancel] using H0)
  · rw [E] at H0 ⊢
    exact VC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    simpa only [sub_add_cancel,and_comm] using VC a (b-1) (by simpa only [v,sub_add_cancel] using H0)
  · rw [E,flag_symm] at H0
    rw [E]
    simpa only [sub_add_cancel,and_comm] using DC a (b-1) (by simpa only [d,sub_add_cancel] using H0)
  · rw [E] at H0 ⊢
    simpa only [sub_add_cancel] using DC (a-1) b (by simpa only [d,sub_add_cancel] using H0)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

/-- If every cycle contains one fixed edge and that edge is not a bridge,
    deleting it gives a tree. -/
theorem mandatory_edge_tree {V : Type*} (G : SimpleGraph V) (x y : V)
    (hconn : G.Connected) (hnb : ¬ G.IsBridge s(x,y))
    (hcy : ∀ (u : V) (p : G.Walk u u), p.IsCycle → p.toSubgraph.Adj x y) :
    (G.deleteEdges {s(x,y)}).IsTree := by
  refine ⟨hconn.connected_delete_edge_of_not_isBridge hnb, ?_⟩
  intro u p hp
  have hle : G.deleteEdges {s(x,y)} ≤ G := SimpleGraph.deleteEdges_le _
  have hp' : (p.mapLe hle).IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=SimpleGraph.Hom.ofLE hle)
      (fun a b h => h)).mpr hp
  have h := hcy u (p.mapLe hle) hp'
  have ha := (SimpleGraph.Walk.adj_toSubgraph_mapLe hle).mp h
  have hd := p.toSubgraph.adj_sub ha
  exact (SimpleGraph.deleteEdges_adj.mp hd).2 (Set.mem_singleton _)

namespace FluxHex

/-- The diagonal endpoints of the unique complete triangular face are
    connected via its third cell even after their shared edge is deleted. -/
theorem unique_triangle_delete_diag_tree (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s) ⊆ H)
    (huniq : ∀ w : Vertex, cellsOf w ⊆ H → w=(a,b,s))
    (x y : ↑(H : Set Cell)) (hx : x.val=(a+1,b)) (hy : y.val=(a,b+1)) :
    ((cellGraph.induce (H : Set Cell)).deleteEdges {s(x,y)}).IsTree := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let c : Cell := if s then (a,b) else (a+1,b+1)
  have hc : c ∈ H := by apply htri; cases s <;> simp [c,cellsOf]
  let z : ↑(H : Set Cell) := ⟨c,hc⟩
  have hz : z.val=c := rfl
  have hxz : G.Adj x z := by
    change cellGraph.Adj x.val z.val
    rw [hx,hz]
    cases s <;> simp [c,grid_neighbors]
  have hzy : G.Adj z y := by
    change cellGraph.Adj z.val y.val
    rw [hy,hz]
    cases s <;> simp [c,grid_neighbors]
  have hxy : x≠y := by
    intro e
    have := congrArg Subtype.val e
    rw [hx,hy] at this
    simp [Prod.mk.injEq] at this
  have hnb : ¬ G.IsBridge s(x,y) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    have h₁ : (G.deleteEdges {s(x,y)}).Adj x z := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hxz,?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      exact fun h => h.elim (fun h => hzy.ne h.2) (fun h => hxy h.1)
    have h₂ : (G.deleteEdges {s(x,y)}).Adj z y := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hzy,?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      exact fun h => h.elim (fun h => hxz.ne h.1.symm) (fun h => hxy h.2.symm)
    exact h₁.reachable.trans h₂.reachable
  apply mandatory_edge_tree G x y hB.2.1 hnb
  intro u p hp
  have he := every_dual_cycle_contains_unique_diagonal H hB a b s huniq p hp
  rw [←hx,←hy,SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj] at he
  obtain ⟨u',v',hh,hu,hv⟩ := he
  have eu : u'=x := Subtype.ext hu
  have ev : v'=y := Subtype.ext hv
  rwa [eu,ev] at hh


end FluxHex
end Astra2.BenzenoidOneInterior.Geometry

end


section

namespace Astra2.BenzenoidOneInterior.Geometry
open scoped SimpleGraph BigOperators

/-- Two distinct edges on the exposed sides of a true diamond can be erased
to leave a spanning tree, when all cycles live in this original diamond. -/
theorem diamond_delete_two_tree {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) (x y z w : V)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hxw : G.Adj x w)
    (hyz : G.Adj y z) (hyw : G.Adj y w) (hzw : z≠w) (hnzw : ¬ G.Adj z w)
    (hcycle : ∀ (u : V) (p : G.Walk u u), p.IsCycle →
      ∀ a b, p.toSubgraph.Adj a b →
        a∈({x,y,z,w}:Set V) ∧ b∈({x,y,z,w}:Set V)) :
    ((G.deleteEdges {s(y,z)}).deleteEdges {s(y,w)}).IsTree := by
  classical
  let G1 := G.deleteEdges {s(y,z)}
  let G2 := G1.deleteEdges {s(y,w)}
  have hxy1 : G1.Adj x y := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxy,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxz.ne h.1)
  have hxz1 : G1.Adj x z := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxz,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxz.ne h.1)
  have hxw1 : G1.Adj x w := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxw,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxz.ne h.1)
  have hnb1 : ¬ G.IsBridge s(y,z) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact hxy1.symm.reachable.trans hxz1.reachable
  have hconn1 : G1.Connected := hconn.connected_delete_edge_of_not_isBridge hnb1
  have hxy2 : G2.Adj x y := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxy1,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxw.ne h.1)
  have hxw2 : G2.Adj x w := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxw1,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxw.ne h.1)
  have hnb2 : ¬ G1.IsBridge s(y,w) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact hxy2.symm.reachable.trans hxw2.reachable
  refine ⟨hconn1.connected_delete_edge_of_not_isBridge hnb2,?_⟩
  intro u p hp
  have hle1 : G1≤G := SimpleGraph.deleteEdges_le _
  have hle2 : G2≤G1 := SimpleGraph.deleteEdges_le _
  have hle := hle2.trans hle1
  have hp' : (p.mapLe hle).IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=SimpleGraph.Hom.ofLE hle)
      (fun a b h=>h)).mpr hp
  have inCore (a b : V) (hab : p.toSubgraph.Adj a b) :
      a∈({x,y,z,w}:Set V) ∧ b∈({x,y,z,w}:Set V) :=
    hcycle u (p.mapLe hle) hp' a b ((SimpleGraph.Walk.adj_toSubgraph_mapLe hle).mpr hab)
  have noYZ : ¬ G2.Adj y z := fun H =>
    (SimpleGraph.deleteEdges_adj.mp (SimpleGraph.deleteEdges_adj.mp H).1).2 (Set.mem_singleton _)
  have noYW : ¬ G2.Adj y w := fun H =>
    (SimpleGraph.deleteEdges_adj.mp H).2 (Set.mem_singleton _)
  have noZW : ¬ G2.Adj z w := fun H => hnzw (hle H)
  have star (a b : V) (hab : p.toSubgraph.Adj a b) (ha : a≠x) : b=x := by
    obtain ⟨H,K⟩ := inCore a b hab
    have H' := p.toSubgraph.adj_sub hab
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at H K
    rcases H with rfl|rfl|rfl|rfl
    · exact False.elim (ha rfl)
    all_goals
      rcases K with rfl|rfl|rfl|rfl
      · rfl
      all_goals
        first
        | exact False.elim (H'.ne rfl)
        | exact False.elim (noYZ H')
        | exact False.elim (noYZ H'.symm)
        | exact False.elim (noYW H')
        | exact False.elim (noYW H'.symm)
        | exact False.elim (noZW H')
        | exact False.elim (noZW H'.symm)
  have hfirst := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨a,ha,hsup⟩ : ∃ a : V, a≠x ∧ a∈p.support := by
    by_cases h : u=x
    · exact ⟨p.snd,fun e=>hfirst.ne (h.trans e.symm),p.mem_support_of_adj_toSubgraph hfirst.symm⟩
    · exact ⟨u,h,p.mem_support_of_adj_toSubgraph hfirst⟩
  have hs : p.toSubgraph.neighborSet a⊆({x}:Set V) := by
    intro b hb
    exact Set.mem_singleton_iff.mpr (star a b hb ha)
  have hc := Set.ncard_le_ncard hs (Set.finite_singleton _)
  rw [hp.ncard_neighborSet_toSubgraph_eq_two hsup,Set.ncard_singleton] at hc
  omega

end Astra2.BenzenoidOneInterior.Geometry

end


section

namespace Astra2.BenzenoidOneInterior.Geometry
open scoped SimpleGraph BigOperators
open Finset

/-- A connected finite unicyclic graph with a distinguished triangle
    has a leaf outside that triangle unless the triangle is the entire graph. -/
theorem triangle_outside_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : G.edgeFinset.card = Fintype.card V)
    (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hproper : ∃ w : V, w ∉ ({x,y,z} : Finset V)) :
    ∃ w : V, w ∉ ({x,y,z} : Finset V) ∧ G.degree w=1 := by
  classical
  letI : Nontrivial V := ⟨x,y,hxy.ne⟩
  have two {u a b : V} (ha : G.Adj u a) (hb : G.Adj u b) (hab : a≠b) :
      2 ≤ G.degree u := by
    have hsub : ({a,b} : Finset V) ⊆ G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · simpa using ha
      · simpa using hb
    have h := Finset.card_le_card hsub
    simpa [hab,G.card_neighborFinset_eq_degree] using h
  have three {u a b c : V} (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c)
      (hab : a≠b) (hac : a≠c) (hbc : b≠c) : 3 ≤ G.degree u := by
    have hsub : ({a,b,c} : Finset V) ⊆ G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · simpa using ha
      · simpa using hb
      · simpa using hc
    have h := Finset.card_le_card hsub
    simpa [hab,hac,hbc,G.card_neighborFinset_eq_degree] using h
  by_contra hn
  push_neg at hn
  have hle (u : V) : 2 ≤ G.degree u := by
    by_cases h : u∈({x,y,z}:Finset V)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact two hxy hzx.symm hyz.ne
      · exact two hyz hxy.symm hzx.ne
      · exact two hzx hyz.symm hxy.ne
    · have hp := hconn.preconnected.degree_pos_of_nontrivial u
      have hh := hn u h
      omega
  have htotal : (∑ u : V, (2:ℕ)) = ∑ u : V, G.degree u := by
    rw [G.sum_degrees_eq_twice_card_edges,hcard]
    simp [Nat.mul_comm]
  have hdeg (u : V) : G.degree u=2 :=
    (((Finset.sum_eq_sum_iff_of_le fun v (_ : v∈Finset.univ) => hle v).mp htotal) u (Finset.mem_univ _)).symm
  have stable (u v : V) (h : G.Adj u v) (hu : u∈({x,y,z}:Finset V)) :
      v∈({x,y,z}:Finset V) := by
    by_contra hv
    have hvx : v≠x := fun e => hv (by simp [e])
    have hvy : v≠y := fun e => hv (by simp [e])
    have hvz : v≠z := fun e => hv (by simp [e])
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · have h := three hxy hzx.symm h hyz.ne hvy.symm hvz.symm
      rw [hdeg] at h; omega
    · have h := three hyz hxy.symm h hzx.ne hvz.symm hvx.symm
      rw [hdeg] at h; omega
    · have h := three hzx hyz.symm h hxy.ne hvx.symm hvy.symm
      rw [hdeg] at h; omega
  obtain ⟨w,hw⟩ := hproper
  let f : V → Prop := fun u => u∈({x,y,z}:Finset V)
  have he := FluxHex.connected_constant G hconn f
    (fun u v h => propext ⟨stable u v h,stable v u h.symm⟩) x w
  have hfw : f w := he ▸ (show f x by simp [f])
  exact hw hfw

namespace FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

theorem triple_subset_iff (H : Finset Cell) (v : Vertex) :
    cellsOf v ⊆ H ↔ v∈verts H ∧ (cellsOf v∩H).card=3 := by
  constructor
  · intro hs
    have he : cellsOf v∩H=cellsOf v := Finset.inter_eq_left.mpr hs
    have hnon : (cellsOf v).Nonempty := Finset.card_pos.mp (by rw [cells_card]; decide)
    obtain ⟨c,hc⟩ := hnon
    exact ⟨(vert_iff H v).mpr ⟨c,hs hc,hc⟩,by rw [he,cells_card]⟩
  · rintro ⟨hv,hc⟩
    apply Finset.inter_eq_left.mp
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    rw [hc,cells_card]

theorem unique_triple_subset (H : Finset Cell)
    (h : ((verts H).filter fun v => (cellsOf v∩H).card=3).card=1) :
    ∃ v : Vertex, cellsOf v⊆H ∧ ∀ w : Vertex, cellsOf w⊆H → w=v := by
  classical
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp h
  have hvm : v∈(verts H).filter (fun w => (cellsOf w∩H).card=3) := by rw [hv];simp
  refine ⟨v,(triple_subset_iff _ _).mpr (Finset.mem_filter.mp hvm),?_⟩
  intro w hw
  have hm : w ∈ (verts H).filter (fun w => (cellsOf w∩H).card=3) := by
    rw [Finset.mem_filter]
    exact (triple_subset_iff H w).mp hw
  rw [hv,Finset.mem_singleton] at hm
  exact hm


end FluxHex
end Astra2.BenzenoidOneInterior.Geometry

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Every larger physical benzenoid with one complete triangle has a genuine
    dual leaf not in that triangle. -/
theorem one_interior_physical_leaf (H : Finset Cell)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj] (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s))
    (hproper : ∃ w∈H, w∉cellsOf (a,b,s)) :
    ∃ u : ↑(H : Set Cell), u.val∉cellsOf (a,b,s) ∧
      (cellGraph.induce (H : Set Cell)).degree u=1 := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let x : ↑(H : Set Cell) := ⟨(a+1,b),htri (by cases s <;> simp [cellsOf])⟩
  let y : ↑(H : Set Cell) := ⟨(a,b+1),htri (by cases s <;> simp [cellsOf])⟩
  let c : Cell := if s then (a,b) else (a+1,b+1)
  let z : ↑(H : Set Cell) := ⟨c,htri (by cases s <;> simp [c,cellsOf])⟩
  have hx : x.val=(a+1,b) := rfl
  have hy : y.val=(a,b+1) := rfl
  have hz : z.val=c := rfl
  have hxy : G.Adj x y := by
    change cellGraph.Adj x.val y.val
    rw [hx,hy]
    apply (grid_neighbors ..).mpr
    right; right; right; right; right
    congr <;> omega
  have hyz : G.Adj y z := by
    change cellGraph.Adj y.val z.val
    rw [hy,hz]
    cases s <;> simp [c,grid_neighbors]
  have hzx : G.Adj z x := by
    change cellGraph.Adj z.val x.val
    rw [hx,hz]
    cases s <;> simp [c,grid_neighbors]
  have tree := unique_triangle_delete_diag_tree H hB a b s htri huniq x y hx hy
  have hmem : s(x,y) ∈ G.edgeFinset := by
    simpa using hxy
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp tree).2
  have hcd : (G.deleteEdges {s(x,y)}).edgeSet.ncard + 1 = Nat.card ↑(H : Set Cell) := by
    simpa only [Nat.card_coe_set_eq] using hcard
  rw [SimpleGraph.edgeSet_deleteEdges,
    Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.mpr hxy)] at hcd
  have hgcard : G.edgeFinset.card=Fintype.card ↑(H : Set Cell) := by
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard,←Nat.card_eq_fintype_card]
    exact hcd
  have hcore (v : ↑(H : Set Cell)) :
      v∈({x,y,z}:Finset ↑(H : Set Cell)) ↔ v.val∈cellsOf (a,b,s) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,Subtype.ext_iff,hx,hy,hz]
    cases s <;> simp [c,cellsOf] <;> tauto
  obtain ⟨w,hw,hwo⟩ := hproper
  let w' : ↑(H : Set Cell) := ⟨w,hw⟩
  have hnoncore : w'∉({x,y,z}:Finset ↑(H : Set Cell)) :=
    fun h => hwo ((hcore w').mp h)
  obtain ⟨u,hu,hd⟩ := triangle_outside_leaf G hB.2.1 hgcard x y z hxy hyz hzx
    ⟨w',hnoncore⟩
  exact ⟨u,fun h => hu ((hcore u).mpr h),hd⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry
open scoped SimpleGraph BigOperators
open Finset

/-- A connected finite bicyclic graph with a distinguished diamond has
a genuine leaf outside it, unless there is no vertex outside the diamond. -/
theorem diamond_outside_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : G.edgeFinset.card = Fintype.card V+1)
    (x y z w : V) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxw : G.Adj x w) (hyw : G.Adj y w) (hzw : z≠w)
    (hproper : ∃ v : V, v ∉ ({x,y,z,w} : Finset V)) :
    ∃ v : V, v ∉ ({x,y,z,w} : Finset V) ∧ G.degree v=1 := by
  classical
  letI : Nontrivial V := ⟨x,y,hxy.ne⟩
  let C : Finset V := {x,y,z,w}
  have two {u a b : V} (ha : G.Adj u a) (hb : G.Adj u b) (hab : a≠b) :
      2≤G.degree u := by
    have H : ({a,b}:Finset V)⊆G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;> simpa
    simpa [hab,G.card_neighborFinset_eq_degree] using Finset.card_le_card H
  have three {u a b c : V} (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c)
      (hab : a≠b) (hac : a≠c) (hbc : b≠c) : 3≤G.degree u := by
    have H : ({a,b,c}:Finset V)⊆G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> simpa
    simpa [hab,hac,hbc,G.card_neighborFinset_eq_degree] using Finset.card_le_card H
  have four {u a b c d : V} (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c) (hd : G.Adj u d)
      (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
      4≤G.degree u := by
    have H : ({a,b,c,d}:Finset V)⊆G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> simpa
    simpa [hab,hac,had,hbc,hbd,hcd,G.card_neighborFinset_eq_degree] using Finset.card_le_card H
  by_contra hn
  push_neg at hn
  let base (u : V) : ℕ := 2+if u=x then 1 else if u=y then 1 else 0
  have hbase (u : V) : base u≤G.degree u := by
    by_cases hux : u=x
    · subst u; simpa [base] using three hxy hxz hxw hyz.ne hyw.ne hzw
    by_cases huy : u=y
    · subst u; simpa [base,hxy.ne.symm] using three hxy.symm hyz hyw hxz.ne hxw.ne hzw
    have ht : base u=2 := by simp [base,hux,huy]
    rw [ht]
    by_cases huz : u=z
    · subst u; exact two hxz.symm hyz.symm hxy.ne
    by_cases huw : u=w
    · subst u; exact two hxw.symm hyw.symm hxy.ne
    have hnot : u∉C := by simp [C,hux,huy,huz,huw]
    have H := hconn.preconnected.degree_pos_of_nontrivial u
    have H' := hn u hnot
    omega
  have htotal : (∑ u : V, base u) = ∑ u : V, G.degree u := by
    rw [G.sum_degrees_eq_twice_card_edges,hcard]
    have he (u : V) : base u=2+(if u=x then 1 else 0)+(if u=y then 1 else 0) := by
      by_cases h : u=x
      · subst u; simp [base,hxy.ne]
      · simp [base,h]
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    simp
    omega
  have hdeg (u : V) : G.degree u=base u :=
    (((Finset.sum_eq_sum_iff_of_le fun v (_ : v∈Finset.univ) => hbase v).mp htotal) u (Finset.mem_univ _)).symm
  have stable (u v : V) (h : G.Adj u v) (hu : u∈C) : v∈C := by
    by_contra hv
    have hvx : v≠x := fun e => hv (by simp [C,e])
    have hvy : v≠y := fun e => hv (by simp [C,e])
    have hvz : v≠z := fun e => hv (by simp [C,e])
    have hvw : v≠w := fun e => hv (by simp [C,e])
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · have H := four hxy hxz hxw h hyz.ne hyw.ne hvy.symm hzw hvz.symm hvw.symm
      rw [hdeg] at H
      simp [base] at H
    · have H := four hxy.symm hyz hyw h hxz.ne hxw.ne hvx.symm hzw hvz.symm hvw.symm
      rw [hdeg] at H
      simp [base,hxy.ne.symm] at H
    · have H := three hxz.symm hyz.symm h hxy.ne hvx.symm hvy.symm
      rw [hdeg] at H
      simp [base,hxz.ne.symm,hyz.ne.symm] at H
    · have H := three hxw.symm hyw.symm h hxy.ne hvx.symm hvy.symm
      rw [hdeg] at H
      simp [base,hxw.ne.symm,hyw.ne.symm] at H
  obtain ⟨v,hv⟩ := hproper
  let f : V → Prop := fun u => u∈C
  have he := FluxHex.connected_constant G hconn f
    (fun u v h => propext ⟨stable u v h,stable v u h.symm⟩) x v
  have hfw : f v := he ▸ (show f x by simp [f,C])
  exact hv hfw

end Astra2.BenzenoidOneInterior.Geometry

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Two actually adjacent lattice vertices have four distinct incident cells
forming the original diamond: two shared cells, and the two separate tips. -/
theorem adjacent_vertices_diamond {u v : Vertex} (h : lace u v) :
    ∃ x y z w : Cell, cellsOf u={x,y,z} ∧ cellsOf v={x,y,w} ∧
      cellGraph.Adj x y ∧ cellGraph.Adj x z ∧ cellGraph.Adj x w ∧
      cellGraph.Adj y z ∧ cellGraph.Adj y w ∧ z≠w ∧ ¬ cellGraph.Adj z w := by
  obtain ⟨a,b,t⟩ := u
  cases t
  · rcases (lace_down a b v).mp h with rfl|rfl|rfl
    · refine ⟨(a+1,b),(a,b+1),(a+1,b+1),(a,b),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)
    · refine ⟨(a,b+1),(a+1,b+1),(a+1,b),(a,b+2),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)
    · refine ⟨(a+1,b),(a+1,b+1),(a,b+1),(a+2,b),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)
  · rcases (lace_up a b v).mp h with rfl|rfl|rfl
    · refine ⟨(a+1,b),(a,b+1),(a,b),(a+1,b+1),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)
    · refine ⟨(a,b),(a+1,b),(a,b+1),(a+1,b-1),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)
    · refine ⟨(a,b),(a,b+1),(a+1,b),(a-1,b+1),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)

/-- The actual two-adjacent-interior cell set has an outside dual leaf
unless it consists exactly of the four-cell diamond. -/
theorem two_adjacent_physical_leaf (H : Finset Cell)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj] (hB : IsBenzenoid H)
    (u v : Vertex) (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (huv : lace u v)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=u ∨ w=v)
    (hproper : ∃ c∈H,c∉cellsOf u ∪ cellsOf v) :
    ∃ r : ↑(H : Set Cell),r.val∉cellsOf u ∪ cellsOf v ∧
      (cellGraph.induce (H : Set Cell)).degree r=1 := by
  classical
  obtain ⟨x,y,z,w,hex,hew,hxy,hxz,hxw,hyz,hyw,hzw,hnzw⟩ := adjacent_vertices_diamond huv
  let G := cellGraph.induce (H:Set Cell)
  let C := cellsOf u∪cellsOf v
  have HC : C={x,y,z,w} := by
    unfold C
    rw [hex,hew]
    ext c
    simp
  have hCsub : C⊆H := Finset.union_subset hu hv
  let x' : ↑(H:Set Cell) := ⟨x,hCsub (by rw [HC];simp)⟩
  let y' : ↑(H:Set Cell) := ⟨y,hCsub (by rw [HC];simp)⟩
  let z' : ↑(H:Set Cell) := ⟨z,hCsub (by rw [HC];simp)⟩
  let w' : ↑(H:Set Cell) := ⟨w,hCsub (by rw [HC];simp)⟩
  have hxy' : G.Adj x' y' := hxy
  have hxz' : G.Adj x' z' := hxz
  have hxw' : G.Adj x' w' := hxw
  have hyz' : G.Adj y' z' := hyz
  have hyw' : G.Adj y' w' := hyw
  have hzw' : z'≠w' := fun h=>hzw (congrArg Subtype.val h)
  have hnzw' : ¬ G.Adj z' w' := hnzw
  have hcore (r : ↑(H:Set Cell)) : r.val∈C ↔ r∈({x',y',z',w'}:Finset ↑(H:Set Cell)) := by
    rw [HC]
    simp [Subtype.ext_iff,x',y',z',w']
  have hcy (t : ↑(H:Set Cell)) (p : G.Walk t t) (hp : p.IsCycle)
      (a b : ↑(H:Set Cell)) (hab : p.toSubgraph.Adj a b) :
      a∈({x',y',z',w'}:Set ↑(H:Set Cell)) ∧ b∈({x',y',z',w'}:Set ↑(H:Set Cell)) := by
    have H := dual_cycle_edges_in_complete_triangles H C hB (fun r hr=>by
      rcases huniq r hr with rfl|rfl
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right) p hp a b hab
    simpa using And.intro ((hcore a).mp H.1) ((hcore b).mp H.2)
  have tree := diamond_delete_two_tree G hB.2.1 x' y' z' w'
    hxy' hxz' hxw' hyz' hyw' hzw' hnzw' hcy
  let G1 := G.deleteEdges {s(y',z')}
  let G2 := G1.deleteEdges {s(y',w')}
  have hyw1 : G1.Adj y' w' := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hyw',?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hzw' h.2.symm) (fun h=>hyz'.ne h.1)
  have hcd := (SimpleGraph.isTree_iff_connected_and_card.mp tree).2
  change G2.edgeSet.ncard+1=Nat.card ↑(H:Set Cell) at hcd
  have hcd1 := Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.mpr hyz')
  have hcd2 := Set.ncard_sdiff_singleton_add_one (G1.mem_edgeSet.mpr hyw1)
  rw [←SimpleGraph.edgeSet_deleteEdges] at hcd1 hcd2
  change G1.edgeSet.ncard+1=G.edgeSet.ncard at hcd1
  change G2.edgeSet.ncard+1=G1.edgeSet.ncard at hcd2
  have hgcard : G.edgeFinset.card=Fintype.card ↑(H:Set Cell)+1 := by
    rw [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard,←Nat.card_eq_fintype_card]
    omega
  obtain ⟨r,hr,hrC⟩ := hproper
  let r' : ↑(H:Set Cell) := ⟨r,hr⟩
  obtain ⟨t,ht,hd⟩ := diamond_outside_leaf G hB.2.1 hgcard x' y' z' w'
    hxy' hxz' hyz' hxw' hyw' hzw' ⟨r',fun h=>hrC ((hcore r').mpr h)⟩
  exact ⟨t,fun h => ht ((hcore t).mp h),hd⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Deleting a genuine leaf cell preserves both adjacently connected region
    and connected empty-cell complement. This is general, not a finite test. -/
theorem benzenoid_erase_dual_leaf (H : Finset Cell)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj] (hB : IsBenzenoid H)
    (u : ↑(H : Set Cell)) (hdeg : (cellGraph.induce (H : Set Cell)).degree u=1) :
    IsBenzenoid (H.erase u.val) := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  change G.degree u=1 at hdeg
  obtain ⟨w,hw,hunique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  let T := H.erase u.val
  have hwT : w.val∈T := by
    refine Finset.mem_erase.mpr ⟨?_,w.property⟩
    intro e
    exact hw.ne (Subtype.ext e.symm)
  have hTsub : (T : Set Cell)⊆(H:Set Cell) := by
    intro x hx
    exact Finset.mem_of_mem_erase hx
  let f : G.induce ({u}ᶜ : Set ↑(H:Set Cell)) →g cellGraph.induce (T:Set Cell) :=
    ⟨fun x => ⟨x.val.val, Finset.mem_erase.mpr
      ⟨fun e => x.property (Subtype.ext e),x.val.property⟩⟩, fun {_ _} h=>h⟩
  have hsurj : Function.Surjective f := by
    intro x
    let y : ↑(H:Set Cell) := ⟨x.val,hTsub x.property⟩
    have hy : y∈({u}ᶜ:Set ↑(H:Set Cell)) := by
      intro e
      exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val e)
    refine ⟨⟨y,hy⟩,?_⟩
    exact Subtype.ext rfl
  have hConnT : (cellGraph.induce (T:Set Cell)).Connected :=
    (hB.2.1.induce_compl_singleton_of_degree_eq_one hdeg).map f hsurj
  let r : Cell := (u.val.1+1,u.val.2)
  let l : Cell := (u.val.1-1,u.val.2)
  have hr : cellGraph.Adj u.val r := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1+1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inl rfl)
  have hl : cellGraph.Adj u.val l := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1-1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inr (Or.inl rfl))
  have houtside : ∃ c : Cell, c∉H ∧ cellGraph.Adj u.val c := by
    by_cases hR : r∈H
    · by_cases hL : l∈H
      · let r' : ↑(H:Set Cell) := ⟨r,hR⟩
        let l' : ↑(H:Set Cell) := ⟨l,hL⟩
        have hR' : G.Adj u r' := hr
        have hL' : G.Adj u l' := hl
        have e : r=l := congrArg Subtype.val ((hunique r' hR').trans (hunique l' hL').symm)
        unfold r l at e
        have := (Prod.mk.inj e).1
        omega
      · exact ⟨l,hL,hl⟩
    · exact ⟨r,hR,hr⟩
  obtain ⟨c,hc,huc⟩ := houtside
  have he : (T:Set Cell)ᶜ = (H:Set Cell)ᶜ ∪ {u.val} := by
    ext d
    change d∉H.erase u.val ↔ d∉H ∨ d=u.val
    simp only [Finset.mem_erase]
    tauto
  have hsingle : (cellGraph.induce ({u.val}:Set Cell)).Preconnected :=
    SimpleGraph.Preconnected.of_subsingleton
  have hC : (cellGraph.induce (T:Set Cell)ᶜ).Connected := by
    rw [he]
    exact SimpleGraph.connected_induce_union hB.2.2.preconnected hsingle hc
      (Set.mem_singleton _) huc.symm
  exact ⟨⟨w.val,hwT⟩,hConnT,hC⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- An actual finite cell set obtained from a prescribed core by successive
    single-edge leaf grafts. -/
inductive GraftedCells (core : Finset Cell) : Finset Cell → Prop where
  | base : GraftedCells core core
  | add (S : Finset Cell) (c : Cell) :
      GraftedCells core S → c∉S →
      (∃! d : Cell, d∈S ∧ cellGraph.Adj c d) →
      GraftedCells core (insert c S)

/-- The arbitrary-size physical one-interior-vertex geometry is a genuine
    triangle core followed by successive single-edge grafts. -/
theorem one_interior_graft_order (H : Finset Cell) (a b : ℤ) (s : Bool)
    (hB : IsBenzenoid H)
    (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s)) :
    GraftedCells (cellsOf (a,b,s)) H := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases h : H=cellsOf (a,b,s)
    · rw [h]; exact GraftedCells.base
    · have hproper : ∃ w∈H, w∉cellsOf (a,b,s) := by
        by_contra hn
        push_neg at hn
        exact h (Finset.Subset.antisymm hn htri)
      obtain ⟨u,hu,hdeg⟩ := one_interior_physical_leaf H hB a b s htri huniq hproper
      let S := H.erase u.val
      have hBS : IsBenzenoid S := benzenoid_erase_dual_leaf H hB u hdeg
      have hs : S⊂H := Finset.erase_ssubset u.property
      have htriS : cellsOf (a,b,s)⊆S := by
        intro w hw
        apply Finset.mem_erase.mpr
        exact ⟨fun e => hu (e ▸ hw),htri hw⟩
      have huniqS (w : Vertex) (hw : cellsOf w⊆S) : w=(a,b,s) :=
        huniq w (fun x hx => Finset.mem_of_mem_erase (hw hx))
      have below := ih S hs hBS htriS huniqS
      have hnew : u.val∉S := by simp [S]
      obtain ⟨v,hv,hvuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      have hvS : v.val∈S := Finset.mem_erase.mpr
        ⟨fun e => hv.ne (Subtype.ext e.symm),v.property⟩
      have hneighbor : ∃! d : Cell, d∈S ∧ cellGraph.Adj u.val d := by
        refine ⟨v.val,⟨hvS,hv⟩,?_⟩
        rintro d ⟨hd,hud⟩
        let d' : ↑(H:Set Cell) := ⟨d,Finset.mem_of_mem_erase hd⟩
        have h : (cellGraph.induce (H:Set Cell)).Adj u d' := hud
        exact congrArg Subtype.val (hvuniq d' h)
      have out := GraftedCells.add _ _ below hnew hneighbor
      simpa only [S,Finset.insert_erase u.property] using out

/-- The actual registered predicate with exactly one triple vertex produces
    a concrete triangular core/graft history. -/
theorem one_interior_graft_of_card (H : Finset Cell) (hB : IsBenzenoid H)
    (h : ((verts H).filter fun w => (cellsOf w∩H).card=3).card=1) :
    ∃ a b : ℤ, ∃ s : Bool, GraftedCells (cellsOf (a,b,s)) H := by
  obtain ⟨⟨a,b,s⟩,htri,huniq⟩ := unique_triple_subset H h
  exact ⟨a,b,s,one_interior_graft_order H a b s hB htri huniq⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma core_subset_of_grafted {core S : Finset Cell} (h : GraftedCells core S) :
    core⊆S := by
  induction h with
  | base => exact Finset.Subset.rfl
  | add S c h hc hneighbor ih => exact ih.trans (Finset.subset_insert c S)

/-- Partition the actual physical cell set by the three roots of its
    single-edge graft history. All inter-sector adjacencies are original core edges. -/
structure SectorPartition (core : Fin 3 → Cell) (H : Finset Cell) where
  part : Fin 3 → Finset Cell
  graft : ∀ i, GraftedCells {core i} (part i)
  cover : ∀ c, c∈H ↔ ∃ i, c∈part i
  disj : ∀ i j, i≠j → Disjoint (part i) (part j)
  cross : ∀ i j, i≠j → ∀ u∈part i, ∀ v∈part j,
    cellGraph.Adj u v → u=core i ∧ v=core j

theorem sector_partition_of_graft (core : Fin 3 → Cell)
    (hc : Function.Injective core) (H : Finset Cell)
    (h : GraftedCells (Finset.univ.image core) H) :
    Nonempty (SectorPartition core H) := by
  classical
  induction h with
  | base =>
    refine ⟨⟨(fun i => {core i}), (fun _ => GraftedCells.base), ?_, ?_, ?_⟩⟩
    · intro c
      simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
    · intro i j hij
      simp [hc.ne hij]
    · intro i j hij u hu v hv hadj
      simp only [Finset.mem_singleton] at hu hv
      exact ⟨hu,hv⟩
  | add S c h hnew hneighbor ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨d,hd,hunique⟩ := hneighbor
    obtain ⟨i,hi⟩ := (p.cover d).mp hd.1
    let part' : Fin 3 → Finset Cell := fun j =>
      if j=i then insert c (p.part j) else p.part j
    have oldSub (j : Fin 3) : p.part j ⊆ S :=
      fun w hw => (p.cover w).mpr ⟨j,hw⟩
    have hcnot (j : Fin 3) : c∉p.part j :=
      fun h => hnew (oldSub j h)
    have inNew (j : Fin 3) (w : Cell) :
        w∈part' j ↔ w∈p.part j ∨ (j=i ∧ w=c) := by
      by_cases h : j=i <;> simp [part',h] <;> tauto
    have forb (j : Fin 3) (hj : j≠i) (w : Cell) (hw : w∈p.part j)
        (hadj : cellGraph.Adj c w) : False := by
      have e := hunique w ⟨oldSub j hw,hadj⟩
      rw [e] at hw
      exact Finset.disjoint_left.mp (p.disj j i hj) hw hi
    refine ⟨⟨part', ?_, ?_, ?_, ?_⟩⟩
    · intro j
      by_cases h : j=i
      · subst j
        simp only [part',if_pos rfl]
        apply GraftedCells.add _ _ (p.graft i) (hcnot i)
        refine ⟨d,⟨hi,hd.2⟩,?_⟩
        rintro w ⟨hw,ha⟩
        exact hunique w ⟨oldSub i hw,ha⟩
      · simpa [part',h] using p.graft j
    · intro w
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl|hw)
        · exact ⟨i,(inNew _ _).mpr (Or.inr ⟨rfl,rfl⟩)⟩
        · obtain ⟨j,hj⟩ := (p.cover _).mp hw
          exact ⟨j,(inNew _ _).mpr (Or.inl hj)⟩
      · rintro ⟨j,hj⟩
        rcases (inNew _ _).mp hj with h|⟨_,rfl⟩
        · exact Or.inr (oldSub _ h)
        · exact Or.inl rfl
    · intro j k hjk
      apply Finset.disjoint_left.mpr
      intro w hw hv
      rcases (inNew _ _).mp hw with hwo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact Finset.disjoint_left.mp (p.disj j k hjk) hwo hvo
        · exact hcnot j hwo
      · rcases (inNew _ _).mp hv with hvo|⟨hki,_⟩
        · exact hcnot k hvo
        · exact hjk (hji.trans hki.symm)
    · intro j k hjk u hu v hv hadj
      rcases (inNew _ _).mp hu with huo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact p.cross j k hjk u huo v hvo hadj
        · exact False.elim (forb j (by rw [←hki]; exact hjk) u huo hadj.symm)
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact False.elim (forb k (by rw [←hji]; exact hjk.symm) v hvo hadj)
        · exact False.elim (hjk (hji.trans hki.symm))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Two distinct original cells meeting one physical vertex are adjacent.
    This elementary lemma is adapted from da5a685f, retaining the lattice. -/
lemma sector_cells_adj {v : Vertex} {c d : Cell} (hc : c∈cellsOf v)
    (hd : d∈cellsOf v) (hne : c≠d) : cellGraph.Adj c d := by
  rcases v with ⟨a,b,t⟩
  rcases c with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  cases t <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd <;>
    rcases hc with e|e|e <;> rcases hd with f|f|f <;> rw [e,f] at hne ⊢ <;>
    simp [grid_neighbors,Prod.mk.injEq] at hne ⊢ <;> omega

lemma sector_core_mem {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i : Fin 3) : core i∈p.part i :=
  core_subset_of_grafted (p.graft i) (by simp)

theorem sector_vertex_shared_cell {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j)
    (u : Vertex) (hu : u∈verts (p.part j))
    (c : Cell) (hc : c∈p.part i) (hcu : c∈cellsOf u) :
    c=core i := by
  obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
  have hcd : c≠d := by
    intro e
    exact Finset.disjoint_left.mp (p.disj i j hne) hc (e.symm ▸ hd)
  exact (p.cross i j hne c hc d hd (sector_cells_adj hcu hdu hcd)).1

theorem sector_vertices_inter {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j) :
    verts (p.part i)∩verts (p.part j)=corners (core i)∩corners (core j) := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hi,hj⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hi
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hj
    have e1 := sector_vertex_shared_cell p i j hne u hj c hc hcu
    have e2 := sector_vertex_shared_cell p j i hne.symm u hi d hd hdu
    exact ⟨e1 ▸ hcu,e2 ▸ hdu⟩
  · rintro ⟨hi,hj⟩
    exact ⟨(vert_iff _ _).mpr ⟨core i,sector_core_mem p i,hi⟩,
      (vert_iff _ _).mpr ⟨core j,sector_core_mem p j,hj⟩⟩

/-- A terminal shared with another sector has exactly its own core cell's
    physical incident edges inside this sector. -/
theorem sector_shared_vertex_edge_iff {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j)
    (u v : Vertex) (hu : u∈verts (p.part j)) :
    IsEdge (p.part i) u v ↔ IsEdge {core i} u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    have e := sector_vertex_shared_cell p i j hne u hu c hci (Finset.mem_inter.mp hc).1
    exact ⟨h₁,h₂,⟨c,hc,Finset.mem_singleton.mpr e⟩⟩
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    rw [Finset.mem_singleton.mp hci] at hc
    exact ⟨h₁,h₂,⟨core i,hc,sector_core_mem p i⟩⟩

theorem sector_edge_cover {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (u v : Vertex) :
    IsEdge H u v ↔ ∃ i, IsEdge (p.part i) u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hH⟩⟩
    obtain ⟨i,hi⟩ := (p.cover c).mp hH
    exact ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
  · rintro ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
    exact ⟨h₁,h₂,⟨c,hc,(p.cover c).mpr ⟨i,hi⟩⟩⟩

theorem sector_vertex_cover {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (u : Vertex) :
    u∈verts H ↔ ∃ i, u∈verts (p.part i) := by
  constructor
  · intro h
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp h
    obtain ⟨i,hi⟩ := (p.cover c).mp hc
    exact ⟨i,(vert_iff _ _).mpr ⟨c,hi,hu⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp hi
    exact (vert_iff _ _).mpr ⟨c,(p.cover c).mpr ⟨i,hc⟩,hu⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Partition the actual physical cell set by any finite root collection of its
    single-edge graft history. All inter-sector adjacencies are original core edges. -/
structure SectorPartitionGeneral {ι : Type*} (core : ι → Cell) (H : Finset Cell) where
  part : ι → Finset Cell
  graft : ∀ i, GraftedCells {core i} (part i)
  cover : ∀ c, c∈H ↔ ∃ i, c∈part i
  disj : ∀ i j, i≠j → Disjoint (part i) (part j)
  cross : ∀ i j, i≠j → ∀ u∈part i, ∀ v∈part j,
    cellGraph.Adj u v → u=core i ∧ v=core j

theorem sector_partition_of_graft_general {ι : Type*} [Fintype ι] (core : ι → Cell)
    (hc : Function.Injective core) (H : Finset Cell)
    (h : GraftedCells (Finset.univ.image core) H) :
    Nonempty (SectorPartitionGeneral core H) := by
  classical
  induction h with
  | base =>
    refine ⟨⟨(fun i => {core i}), (fun _ => GraftedCells.base), ?_, ?_, ?_⟩⟩
    · intro c
      simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
    · intro i j hij
      simp [hc.ne hij]
    · intro i j hij u hu v hv hadj
      simp only [Finset.mem_singleton] at hu hv
      exact ⟨hu,hv⟩
  | add S c h hnew hneighbor ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨d,hd,hunique⟩ := hneighbor
    obtain ⟨i,hi⟩ := (p.cover d).mp hd.1
    let part' : ι → Finset Cell := fun j =>
      if j=i then insert c (p.part j) else p.part j
    have oldSub (j : ι) : p.part j ⊆ S :=
      fun w hw => (p.cover w).mpr ⟨j,hw⟩
    have hcnot (j : ι) : c∉p.part j :=
      fun h => hnew (oldSub j h)
    have inNew (j : ι) (w : Cell) :
        w∈part' j ↔ w∈p.part j ∨ (j=i ∧ w=c) := by
      by_cases h : j=i <;> simp [part',h] <;> tauto
    have forb (j : ι) (hj : j≠i) (w : Cell) (hw : w∈p.part j)
        (hadj : cellGraph.Adj c w) : False := by
      have e := hunique w ⟨oldSub j hw,hadj⟩
      rw [e] at hw
      exact Finset.disjoint_left.mp (p.disj j i hj) hw hi
    refine ⟨⟨part', ?_, ?_, ?_, ?_⟩⟩
    · intro j
      by_cases h : j=i
      · subst j
        simp only [part',if_pos rfl]
        apply GraftedCells.add _ _ (p.graft i) (hcnot i)
        refine ⟨d,⟨hi,hd.2⟩,?_⟩
        rintro w ⟨hw,ha⟩
        exact hunique w ⟨oldSub i hw,ha⟩
      · simpa [part',h] using p.graft j
    · intro w
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl|hw)
        · exact ⟨i,(inNew _ _).mpr (Or.inr ⟨rfl,rfl⟩)⟩
        · obtain ⟨j,hj⟩ := (p.cover _).mp hw
          exact ⟨j,(inNew _ _).mpr (Or.inl hj)⟩
      · rintro ⟨j,hj⟩
        rcases (inNew _ _).mp hj with h|⟨_,rfl⟩
        · exact Or.inr (oldSub _ h)
        · exact Or.inl rfl
    · intro j k hjk
      apply Finset.disjoint_left.mpr
      intro w hw hv
      rcases (inNew _ _).mp hw with hwo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact Finset.disjoint_left.mp (p.disj j k hjk) hwo hvo
        · exact hcnot j hwo
      · rcases (inNew _ _).mp hv with hvo|⟨hki,_⟩
        · exact hcnot k hvo
        · exact hjk (hji.trans hki.symm)
    · intro j k hjk u hu v hv hadj
      rcases (inNew _ _).mp hu with huo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact p.cross j k hjk u huo v hvo hadj
        · exact False.elim (forb j (by rw [←hki]; exact hjk) u huo hadj.symm)
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact False.elim (forb k (by rw [←hji]; exact hjk.symm) v hvo hadj)
        · exact False.elim (hjk (hji.trans hki.symm))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma sector_core_mem_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (i : ι) : core i∈p.part i :=
  core_subset_of_grafted (p.graft i) (by simp)

theorem sector_vertex_shared_cell_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (i j : ι) (hne : i≠j)
    (u : Vertex) (hu : u∈verts (p.part j))
    (c : Cell) (hc : c∈p.part i) (hcu : c∈cellsOf u) :
    c=core i := by
  obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
  have hcd : c≠d := by
    intro e
    exact Finset.disjoint_left.mp (p.disj i j hne) hc (e.symm ▸ hd)
  exact (p.cross i j hne c hc d hd (sector_cells_adj hcu hdu hcd)).1

theorem sector_vertices_inter_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (i j : ι) (hne : i≠j) :
    verts (p.part i)∩verts (p.part j)=corners (core i)∩corners (core j) := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hi,hj⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hi
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hj
    have e1 := sector_vertex_shared_cell_general p i j hne u hj c hc hcu
    have e2 := sector_vertex_shared_cell_general p j i hne.symm u hi d hd hdu
    exact ⟨e1 ▸ hcu,e2 ▸ hdu⟩
  · rintro ⟨hi,hj⟩
    exact ⟨(vert_iff _ _).mpr ⟨core i,sector_core_mem_general p i,hi⟩,
      (vert_iff _ _).mpr ⟨core j,sector_core_mem_general p j,hj⟩⟩

/-- A terminal shared with another sector has exactly its own core cell's
    physical incident edges inside this sector. -/
theorem sector_shared_vertex_edge_iff_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (i j : ι) (hne : i≠j)
    (u v : Vertex) (hu : u∈verts (p.part j)) :
    IsEdge (p.part i) u v ↔ IsEdge {core i} u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    have e := sector_vertex_shared_cell_general p i j hne u hu c hci (Finset.mem_inter.mp hc).1
    exact ⟨h₁,h₂,⟨c,hc,Finset.mem_singleton.mpr e⟩⟩
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    rw [Finset.mem_singleton.mp hci] at hc
    exact ⟨h₁,h₂,⟨core i,hc,sector_core_mem_general p i⟩⟩

theorem sector_edge_cover_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (u v : Vertex) :
    IsEdge H u v ↔ ∃ i, IsEdge (p.part i) u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hH⟩⟩
    obtain ⟨i,hi⟩ := (p.cover c).mp hH
    exact ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
  · rintro ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
    exact ⟨h₁,h₂,⟨c,hc,(p.cover c).mpr ⟨i,hi⟩⟩⟩

theorem sector_vertex_cover_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (u : Vertex) :
    u∈verts H ↔ ∃ i, u∈verts (p.part i) := by
  constructor
  · intro h
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp h
    obtain ⟨i,hi⟩ := (p.cover c).mp hc
    exact ⟨i,(vert_iff _ _).mpr ⟨c,hi,hu⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp hi
    exact (vert_iff _ _).mpr ⟨c,(p.cover c).mpr ⟨i,hc⟩,hu⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

def coreCells (a b : ℤ) (s : Bool) : Fin 3 → Cell :=
  ![(a+1,b),(a,b+1),if s then (a,b) else (a+1,b+1)]

lemma coreCells_image (a b : ℤ) (s : Bool) :
    Finset.univ.image (coreCells a b s)=cellsOf (a,b,s) := by
  classical
  ext c
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> cases s <;> simp [coreCells,cellsOf]
  · intro hc
    cases s
    · simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl|rfl
      · exact ⟨2,rfl⟩
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩

lemma coreCells_injective (a b : ℤ) (s : Bool) : Function.Injective (coreCells a b s) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> cases s <;> simp_all [coreCells,Prod.mk.injEq] <;> omega

lemma coreCells_adj (a b : ℤ) (s : Bool) (i j : Fin 3) (hne : i≠j) :
    cellGraph.Adj (coreCells a b s i) (coreCells a b s j) := by
  fin_cases i <;> fin_cases j <;> cases s <;> simp_all [coreCells,grid_neighbors,Prod.mk.injEq] <;> omega

theorem actual_one_interior_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s)) :
    Nonempty (SectorPartition (coreCells a b s) H) := by
  have g := one_interior_graft_order H a b s hB htri huniq
  rw [←coreCells_image] at g
  exact sector_partition_of_graft _ (coreCells_injective a b s) H g

/-- No genuine sector contains a triple vertex: the unique original triple
    requires all three distinct core cells, in different sectors. -/
theorem actual_sector_no_triple (H : Finset Cell) (a b : ℤ) (s : Bool)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    ∀ v∈verts (p.part i), (cellsOf v∩p.part i).card≤2 := by
  intro v hv
  by_contra hn
  have hcard : (cellsOf v∩p.part i).card=3 := by
    have hc := Finset.card_le_card (Finset.inter_subset_left :
      cellsOf v∩p.part i⊆cellsOf v)
    rw [cells_card] at hc
    omega
  have he : cellsOf v∩p.part i=cellsOf v := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    rw [hcard,cells_card]
  have hsub : cellsOf v⊆p.part i := Finset.inter_eq_left.mp he
  have hv0 := huniq v (fun c hc => (p.cover c).mpr ⟨i,hsub hc⟩)
  obtain ⟨j,hji⟩ := exists_ne i
  have hcore : coreCells a b s j∈cellsOf v := by
    rw [hv0,←coreCells_image]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hj : coreCells a b s j∈p.part j :=
    core_subset_of_grafted (p.graft j) (by simp)
  exact Finset.disjoint_left.mp (p.disj i j hji.symm) (hsub hcore) hj


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Terminal k lies on exactly the two core hexagons other than k. -/
def terminal (a b : ℤ) (s : Bool) : Fin 3 → Vertex :=
  ![if s then (a-1,b,false) else (a,b+1,true),
    if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)]

/-- The noncentral neighbor of terminal k in the i-th core cell.
    Diagonal entries are immaterial and never used. -/
def terminalNext (a b : ℤ) (s : Bool) (i k : Fin 3) : Vertex :=
  if s then
    (![![(a,b,true),(a+1,b-1,true),(a+1,b,true)],
       ![(a-1,b+1,true),(a,b,true),(a,b+1,true)],
       ![(a-1,b,true),(a,b-1,true),(a,b,true)]] : Fin 3 → Fin 3 → Vertex) i k
  else
    (![![(a,b,false),(a+1,b-1,false),(a,b-1,false)],
       ![(a-1,b+1,false),(a,b,false),(a-1,b,false)],
       ![(a,b+1,false),(a+1,b,false),(a,b,false)]] : Fin 3 → Fin 3 → Vertex) i k

lemma terminal_injective (a b : ℤ) (s : Bool) : Function.Injective (terminal a b s) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> cases s <;> simp_all [terminal,Prod.mk.injEq] <;> omega

lemma terminal_color (a b : ℤ) (s : Bool) (k : Fin 3) : (terminal a b s k).2.2 = !s := by
  fin_cases k <;> cases s <;> rfl

lemma terminal_ne_center (a b : ℤ) (s : Bool) (k : Fin 3) :
    terminal a b s k ≠ (a,b,s) := by
  fin_cases k <;> cases s <;> simp [terminal,Prod.mk.injEq]

lemma core_corners_inter (a b : ℤ) (s : Bool) (i j k : Fin 3)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    corners (coreCells a b s i)∩corners (coreCells a b s j)={(a,b,s),terminal a b s k} := by
  ext u
  rcases u with ⟨x,y,t⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> cases s <;> cases t <;>
    simp_all [coreCells,terminal,corners,Prod.mk.injEq] <;> omega

lemma core_terminal_mem_iff (a b : ℤ) (s : Bool) (i k : Fin 3) :
    terminal a b s k∈corners (coreCells a b s i) ↔ i≠k := by
  fin_cases i <;> fin_cases k <;> cases s <;>
    simp [coreCells,terminal,corners,Prod.mk.injEq] <;> omega

lemma core_center_mem (a b : ℤ) (s : Bool) (i : Fin 3) :
    (a,b,s)∈corners (coreCells a b s i) := by
  fin_cases i <;> cases s <;> simp [coreCells,corners,Prod.mk.injEq] <;> omega

lemma edge_singleton_lace_iff (c : Cell) (u v : Vertex) :
    IsEdge {c} u v ↔ lace u v ∧ c∈cellsOf u ∧ c∈cellsOf v := by
  simp only [IsEdge,lace]
  constructor
  · rintro ⟨h1,h2,⟨d,hd,he⟩⟩
    rw [Finset.mem_singleton.mp he] at hd
    exact ⟨⟨h1,h2⟩,Finset.mem_inter.mp hd⟩
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    exact ⟨h1,h2,⟨c,Finset.mem_inter.mpr ⟨h3,h4⟩,by simp⟩⟩

lemma core_center_neighbors (a b : ℤ) (s : Bool) (i : Fin 3) (v : Vertex) :
    IsEdge {coreCells a b s i} (a,b,s) v ↔ ∃ k : Fin 3, i≠k ∧ v=terminal a b s k := by
  rcases v with ⟨x,y,t⟩
  fin_cases i <;> cases s <;> cases t <;>
    simp [edge_singleton_lace_iff,lace_up,lace_down,coreCells,terminal,cellsOf,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma core_terminal_neighbors (a b : ℤ) (s : Bool) (i k : Fin 3)
    (hik : i≠k) (v : Vertex) :
    IsEdge {coreCells a b s i} (terminal a b s k) v ↔
      v=(a,b,s) ∨ v=terminalNext a b s i k := by
  rcases v with ⟨x,y,t⟩
  fin_cases i <;> fin_cases k <;> cases s <;> cases t <;>
    simp_all [edge_singleton_lace_iff,lace_up,lace_down,coreCells,terminal,terminalNext,cellsOf,
      Prod.mk.injEq] <;> omega

lemma terminalNext_ne_center (a b : ℤ) (s : Bool) (i k : Fin 3) (hik : i≠k) :
    terminalNext a b s i k ≠ (a,b,s) := by
  fin_cases i <;> fin_cases k <;> cases s <;> simp_all [terminalNext,Prod.mk.injEq]

lemma terminalNext_ne_terminal (a b : ℤ) (s : Bool) (i k l : Fin 3) :
    terminalNext a b s i k ≠ terminal a b s l := by
  fin_cases i <;> fin_cases k <;> fin_cases l <;> cases s <;> simp [terminalNext,terminal,Prod.mk.injEq]

lemma terminalNext_inj_offdiag (a b : ℤ) (s : Bool) (i k l : Fin 3)
    (hik : i≠k) (hil : i≠l) (hkl : k≠l) :
    terminalNext a b s i k ≠ terminalNext a b s i l := by
  fin_cases i <;> fin_cases k <;> fin_cases l <;> cases s <;>
    simp_all [terminalNext,Prod.mk.injEq] <;> omega


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma exists_third_sector (i j : Fin 3) (hne : i≠j) :
    ∃ k : Fin 3, i≠k ∧ j≠k := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

lemma actual_center_in_sector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (a,b,s)∈verts (p.part i) := by
  exact (vert_iff _ _).mpr ⟨_,sector_core_mem p i,
    (corner_iff _ _).mp (core_center_mem a b s i)⟩

lemma actual_terminal_in_sector_iff {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) :
    terminal a b s k∈verts (p.part i) ↔ i≠k := by
  have yes (j : Fin 3) (hjk : j≠k) : terminal a b s k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,sector_core_mem p j,
      (corner_iff _ _).mp ((core_terminal_mem_iff a b s j k).mpr hjk)⟩
  refine ⟨?_,yes i⟩
  intro hi h
  obtain ⟨j,hji⟩ := exists_ne i
  have hj := yes j (by simpa only [←h] using hji)
  have hc : terminal a b s k∈verts (p.part i)∩verts (p.part j) :=
    Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [sector_vertices_inter p i j hji.symm] at hc
  exact (core_terminal_mem_iff a b s i k).mp (Finset.mem_inter.mp hc).1 h

theorem actual_sector_center_neigh {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (v : Vertex) :
    IsEdge (p.part i) (a,b,s) v ↔ ∃ k : Fin 3, i≠k ∧ v=terminal a b s k := by
  obtain ⟨j,hji⟩ := exists_ne i
  rw [sector_shared_vertex_edge_iff p i j hji.symm _ _ (actual_center_in_sector p j)]
  exact core_center_neighbors a b s i v

theorem actual_sector_terminal_neigh {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) (v : Vertex) :
    IsEdge (p.part i) (terminal a b s k) v ↔
      v=(a,b,s) ∨ v=terminalNext a b s i k := by
  obtain ⟨j,hij,hkj⟩ := exists_third_sector i k hik
  rw [sector_shared_vertex_edge_iff p i j hij _ _
    ((actual_terminal_in_sector_iff p j k).mpr hkj.symm)]
  exact core_terminal_neighbors a b s i k hik v

theorem actual_center_neighbors {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (v : Vertex) :
    IsEdge H (a,b,s) v ↔ ∃ k : Fin 3, v=terminal a b s k := by
  rw [sector_edge_cover p]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨k,_,hk⟩ := (actual_sector_center_neigh p i v).mp hi
    exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    obtain ⟨j,hjk⟩ := exists_ne k
    exact ⟨j,(actual_sector_center_neigh p j v).mpr ⟨k,hjk,hk⟩⟩

theorem actual_sector_terminal_next_mem {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) :
    terminalNext a b s i k∈verts (p.part i) := by
  obtain ⟨_,_,⟨c,hc,hci⟩⟩ := (actual_sector_terminal_neigh p i k hik _).mpr (Or.inr rfl)
  exact (vert_iff _ _).mpr ⟨c,hci,(Finset.mem_inter.mp hc).2⟩

/-- After removal of the shared center and all three terminals, there is no
    cross-sector vertex overlap. -/
theorem sector_interior_unique {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H)
    (u : Vertex) (hu : u≠(a,b,s)) (ht : ∀ k, u≠terminal a b s k)
    (i j : Fin 3) (hi : u∈verts (p.part i)) (hj : u∈verts (p.part j)) : i=j := by
  by_contra hne
  obtain ⟨k,hik,hjk⟩ := exists_third_sector i j hne
  have hc : u∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [sector_vertices_inter p i j hne,core_corners_inter a b s i j k hne hik hjk] at hc
  rcases Finset.mem_insert.mp hc with he|he
  · exact hu he
  · exact ht k (Finset.mem_singleton.mp he)

theorem no_cross_sector_internal_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H)
    (u v : Vertex) (hu : u≠(a,b,s)) (ht : ∀ k, u≠terminal a b s k)
    (hv : v≠(a,b,s)) (hs : ∀ k, v≠terminal a b s k)
    (i j : Fin 3) (hne : i≠j) (hi : u∈verts (p.part i)) (hj : v∈verts (p.part j)) :
    ¬ IsEdge H u v := by
  intro he
  obtain ⟨k,_,_,⟨c,hc,hck⟩⟩ := (sector_edge_cover p u v).mp he
  have huk := (vert_iff _ _).mpr ⟨c,hck,(Finset.mem_inter.mp hc).1⟩
  have hvk := (vert_iff _ _).mpr ⟨c,hck,(Finset.mem_inter.mp hc).2⟩
  exact hne ((sector_interior_unique p u hu ht i k hi huk).trans
    (sector_interior_unique p v hv hs k j hvk hj))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma grafted_core_subset {core S : Finset Cell} (h : GraftedCells core S) :
    core⊆S := by
  induction h with
  | base => exact Finset.Subset.rfl
  | add S c h hc hneighbor ih => exact ih.trans (Finset.subset_insert c S)

/-- Strip all grafts of one branch while retaining its root and any other
    disjoint physical cells meeting that branch only through the root. -/
theorem peel_graft_branch (r : Cell) (A E : Finset Cell)
    (hg : GraftedCells {r} A)
    (hdisj : Disjoint A E)
    (hcross : ∀ c∈A, c≠r → ∀ e∈E, ¬cellGraph.Adj c e)
    (hB : IsBenzenoid (A∪E)) :
    IsBenzenoid (insert r E) := by
  classical
  induction hg with
  | base => simpa [Finset.singleton_union] using hB
  | add S c hg hc hneighbor ih =>
    have hroot : r∈S := grafted_core_subset hg (by simp)
    have hcr : c≠r := by
      intro e
      exact hc (by simpa [e] using hroot)
    have hcE : c∉E := fun h =>
      Finset.disjoint_left.mp hdisj (by simp : c∈insert c S) h
    let H := insert c S ∪ E
    let u : ↑(H : Set Cell) := ⟨c,by simp [H]⟩
    obtain ⟨d,hd,hunique⟩ := hneighbor
    let d' : ↑(H : Set Cell) := ⟨d,by simp [H,hd.1]⟩
    have hdeg : (cellGraph.induce (H:Set Cell)).degree u=1 := by
      apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      refine ⟨d',hd.2,?_⟩
      intro e he
      have heAdj : cellGraph.Adj c e.val := he
      have heE : e.val∉E := fun h =>
        hcross c (by simp) hcr e.val h heAdj
      have hne : e.val≠c := fun eq => he.ne (Subtype.ext eq.symm)
      have heS : e.val∈S := by
        have hmem : e.val∈H := e.property
        simpa [H,heE,hne] using hmem
      exact Subtype.ext (hunique e.val ⟨heS,heAdj⟩)
    have hs := benzenoid_erase_dual_leaf H hB u hdeg
    have heq : H.erase u.val=S∪E := by
      ext w
      change w∈(insert c S∪E).erase c ↔ w∈S∪E
      by_cases hw : w=c
      · subst w; simp [hc,hcE]
      · simp [hw]
    rw [heq] at hs
    have ds : Disjoint S E :=
      Finset.disjoint_left.mpr fun w hw he =>
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hw) he
    have crossS : ∀ c∈S, c≠r → ∀ e∈E, ¬cellGraph.Adj c e :=
      fun w hw hwr e he => hcross w (Finset.mem_insert_of_mem hw) hwr e he
    exact ih ds crossS hs


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma erase_if_conn_and_outside (H : Finset Cell) (hB : IsBenzenoid H)
    (u : Cell) (hConn : (cellGraph.induce (H.erase u : Set Cell)).Connected)
    (houtside : ∃ c : Cell, c∉H ∧ cellGraph.Adj u c) :
    IsBenzenoid (H.erase u) := by
  classical
  obtain ⟨c,hc,huc⟩ := houtside
  have he : (H.erase u : Set Cell)ᶜ = (H : Set Cell)ᶜ ∪ {u} := by
    ext d
    change d∉H.erase u ↔ d∉H ∨ d=u
    simp only [Finset.mem_erase]
    tauto
  have hsingle : (cellGraph.induce ({u}:Set Cell)).Preconnected :=
    SimpleGraph.Preconnected.of_subsingleton
  have hC : (cellGraph.induce (H.erase u:Set Cell)ᶜ).Connected := by
    rw [he]
    exact SimpleGraph.connected_induce_union hB.2.2.preconnected hsingle hc
      (Set.mem_singleton _) huc.symm
  obtain ⟨v⟩ := hConn.nonempty
  exact ⟨⟨v.val,v.property⟩,hConn,hC⟩

/-- A triangle tip with exactly the two other triangle vertices as its cell
    neighbors can be removed, retaining the registered physical benzenoid. -/
theorem benzenoid_erase_triangle_tip (H : Finset Cell) (hB : IsBenzenoid H)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj]
    (u v w : ↑(H : Set Cell))
    (huv : (cellGraph.induce (H : Set Cell)).Adj u v)
    (hvw : (cellGraph.induce (H : Set Cell)).Adj v w)
    (hwu : (cellGraph.induce (H : Set Cell)).Adj w u)
    (honly : ∀ j, (cellGraph.induce (H : Set Cell)).Adj u j → j=v ∨ j=w) :
    IsBenzenoid (H.erase u.val) := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let K := G.deleteEdges {s(u,v)}
  have hle : K≤G := SimpleGraph.deleteEdges_le _
  have huwK : K.Adj u w := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hwu.symm,?_⟩
    simp [Sym2.eq_iff,huv.ne,hvw.ne.symm]
  have hwvK : K.Adj w v := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hvw.symm,?_⟩
    simp [Sym2.eq_iff,hwu.ne,hvw.ne.symm]
  have hnbr : ¬ G.IsBridge s(u,v) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact huwK.reachable.trans hwvK.reachable
  have hK : K.Connected := hB.2.1.connected_delete_edge_of_not_isBridge hnbr
  have hdK : K.degree u=1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨w,huwK,?_⟩
    intro j hj
    rcases honly j (hle hj) with e|e
    · exfalso
      subst j
      exact (SimpleGraph.deleteEdges_adj.mp hj).2 (Set.mem_singleton _)
    · exact e
  let T := H.erase u.val
  have hTsub : (T : Set Cell)⊆(H:Set Cell) := by
    intro x hx
    exact Finset.mem_of_mem_erase hx
  let f : K.induce ({u}ᶜ : Set ↑(H:Set Cell)) →g cellGraph.induce (T:Set Cell) :=
    ⟨fun x => ⟨x.val.val, Finset.mem_erase.mpr
      ⟨fun e => x.property (Subtype.ext e),x.val.property⟩⟩, fun {_ _} h=>hle h⟩
  have hsurj : Function.Surjective f := by
    intro x
    let y : ↑(H:Set Cell) := ⟨x.val,hTsub x.property⟩
    have hy : y∈({u}ᶜ:Set ↑(H:Set Cell)) := by
      intro e
      exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val e)
    refine ⟨⟨y,hy⟩,?_⟩
    exact Subtype.ext rfl
  have hConnT : (cellGraph.induce (T:Set Cell)).Connected :=
    (hK.induce_compl_singleton_of_degree_eq_one hdK).map f hsurj
  let r : Cell := (u.val.1+1,u.val.2)
  let l : Cell := (u.val.1-1,u.val.2)
  let p : Cell := (u.val.1,u.val.2+1)
  have hr : cellGraph.Adj u.val r := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1+1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inl rfl)
  have hl : cellGraph.Adj u.val l := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1-1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inr (Or.inl rfl))
  have hp : cellGraph.Adj u.val p := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1,u.val.2+1)
    exact (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hrl : r≠l := by simp [r,l,Prod.mk.injEq]; omega
  have hrp : r≠p := by simp [r,p,Prod.mk.injEq]
  have hlp : l≠p := by simp [l,p,Prod.mk.injEq]
  have houtside : ∃ c : Cell, c∉H ∧ cellGraph.Adj u.val c := by
    by_cases hR : r∈H
    · by_cases hL : l∈H
      · by_cases hP : p∈H
        · let r' : ↑(H:Set Cell) := ⟨r,hR⟩
          let l' : ↑(H:Set Cell) := ⟨l,hL⟩
          let p' : ↑(H:Set Cell) := ⟨p,hP⟩
          have hrl' : r'≠l' := fun e => hrl (congrArg Subtype.val e)
          have hrp' : r'≠p' := fun e => hrp (congrArg Subtype.val e)
          have hlp' : l'≠p' := fun e => hlp (congrArg Subtype.val e)
          have eR := honly r' hr
          have eL := honly l' hl
          have eP := honly p' hp
          grind
        · exact ⟨p,hP,hp⟩
      · exact ⟨l,hL,hl⟩
    · exact ⟨r,hR,hr⟩
  exact erase_if_conn_and_outside H hB u.val hConnT houtside


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- An entire physical branch in the three-sector decomposition is a
    connected hole-free benzenoid in its own right. -/
theorem one_sector_benzenoid (A B C : Finset Cell) (r s t : Cell)
    (hr : r∈A) (hs : s∈B) (ht : t∈C)
    (gB : GraftedCells {s} B) (gC : GraftedCells {t} C)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dBC : Disjoint B C)
    (cAB : ∀ u∈A, ∀ v∈B, cellGraph.Adj u v → u=r ∧ v=s)
    (cAC : ∀ u∈A, ∀ v∈C, cellGraph.Adj u v → u=r ∧ v=t)
    (cBC : ∀ u∈B, ∀ v∈C, cellGraph.Adj u v → u=s ∧ v=t)
    (hrs : cellGraph.Adj r s) (hst : cellGraph.Adj s t) (htr : cellGraph.Adj t r)
    (hH : IsBenzenoid (A∪B∪C)) :
    IsBenzenoid A := by
  classical
  have hsA : s∉A := fun h => Finset.disjoint_left.mp dAB h hs
  have htA : t∉A := fun h => Finset.disjoint_left.mp dAC h ht
  have hst' : s≠t := hst.ne
  have bdisj : Disjoint B (A∪C) := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    rcases Finset.mem_union.mp he with h|h
    · exact Finset.disjoint_left.mp dAB h hw
    · exact Finset.disjoint_left.mp dBC hw h
  have bx : ∀ u∈B, u≠s → ∀ e∈A∪C, ¬cellGraph.Adj u e := by
    intro u hu hne e he ha
    rcases Finset.mem_union.mp he with h|h
    · exact hne (cAB e h u hu ha.symm).2
    · exact hne (cBC u hu e h ha).1
  have hH₁ : IsBenzenoid (B∪(A∪C)) := by
    simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hH
  have cutB := peel_graft_branch s B (A∪C) gB bdisj bx hH₁
  have cdisj : Disjoint C (insert s A) := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    rcases Finset.mem_insert.mp he with rfl|h
    · exact Finset.disjoint_left.mp dBC hs hw
    · exact Finset.disjoint_left.mp dAC h hw
  have cx : ∀ u∈C, u≠t → ∀ e∈insert s A, ¬cellGraph.Adj u e := by
    intro u hu hne e he ha
    rcases Finset.mem_insert.mp he with heq|h
    · rw [heq] at ha
      exact hne (cBC s hs u hu ha.symm).2
    · exact hne (cAC e h u hu ha.symm).2
  have hH₂ : IsBenzenoid (C∪insert s A) := by
    simpa [Finset.union_insert,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using cutB
  have cutC := peel_graft_branch t C (insert s A) gC cdisj cx hH₂
  let T := insert t (insert s A)
  let u : ↑(T:Set Cell) := ⟨t,by simp [T]⟩
  let v : ↑(T:Set Cell) := ⟨r,by simp [T,hr]⟩
  let w : ↑(T:Set Cell) := ⟨s,by simp [T]⟩
  have honly : ∀ j, (cellGraph.induce (T:Set Cell)).Adj u j → j=v ∨ j=w := by
    intro j hj
    have hAdj : cellGraph.Adj t j.val := hj
    have hjm : j.val=t ∨ j.val=s ∨ j.val∈A := by simpa [T] using j.property
    rcases hjm with h|h|h
    · exact False.elim (hAdj.ne h.symm)
    · exact Or.inr (Subtype.ext h)
    · have he := (cAC j.val h t ht hAdj.symm).1
      exact Or.inl (Subtype.ext he)
  have cutTip := benzenoid_erase_triangle_tip T cutC u v w htr hrs hst honly
  have heq : T.erase u.val=insert s A := by
    ext d
    change d∈(insert t (insert s A)).erase t ↔ d∈insert s A
    by_cases h : d=t
    · subst d; simp [htA,hst'.symm]
    · simp [h]
  rw [heq] at cutTip
  let U := insert s A
  let u' : ↑(U:Set Cell) := ⟨s,by simp [U]⟩
  let v' : ↑(U:Set Cell) := ⟨r,by simp [U,hr]⟩
  have hdegree : (cellGraph.induce (U:Set Cell)).degree u'=1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨v',hrs.symm,?_⟩
    intro j hj
    have hAdj : cellGraph.Adj s j.val := hj
    have hjm : j.val=s ∨ j.val∈A := by simpa [U] using j.property
    rcases hjm with h|h
    · exact False.elim (hAdj.ne h.symm)
    · exact Subtype.ext (cAB j.val h s hs hAdj.symm).1
  have cutLast := benzenoid_erase_dual_leaf U cutTip u' hdegree
  have heq' : U.erase u'.val=A := by
    ext d
    change d∈(insert s A).erase s ↔ d∈A
    by_cases h : d=s
    · subst d; simp [hsA]
    · simp [h]
  rwa [heq'] at cutLast

/-- The three rooted physical sectors are each benzenoid. -/
theorem partition_sectors_benzenoid (core : Fin 3 → Cell) (H : Finset Cell)
    (p : SectorPartition core H) (hB : IsBenzenoid H)
    (ht : ∀ i j, i≠j → cellGraph.Adj (core i) (core j)) :
    ∀ i, IsBenzenoid (p.part i) := by
  classical
  have hroot (i : Fin 3) : core i∈p.part i :=
    core_subset_of_grafted (p.graft i) (by simp)
  have hU : p.part 0∪p.part 1∪p.part 2=H := by
    ext c
    simp only [Finset.mem_union,p.cover]
    constructor
    · rintro ((h|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
  intro i
  fin_cases i
  · exact one_sector_benzenoid _ _ _ _ _ _ (hroot 0) (hroot 1) (hroot 2)
      (p.graft 1) (p.graft 2) (p.disj 0 1 (by decide)) (p.disj 0 2 (by decide))
      (p.disj 1 2 (by decide)) (p.cross 0 1 (by decide)) (p.cross 0 2 (by decide))
      (p.cross 1 2 (by decide)) (ht 0 1 (by decide)) (ht 1 2 (by decide)) (ht 2 0 (by decide)) (by change IsBenzenoid (p.part 0∪p.part 1∪p.part 2); rw [hU]; exact hB)
  · apply one_sector_benzenoid (p.part 1) (p.part 2) (p.part 0) (core 1) (core 2) (core 0)
      (hroot 1) (hroot 2) (hroot 0) (p.graft 2) (p.graft 0)
      (p.disj 1 2 (by decide)) (p.disj 1 0 (by decide)) (p.disj 2 0 (by decide))
      (p.cross 1 2 (by decide)) (p.cross 1 0 (by decide)) (p.cross 2 0 (by decide))
      (ht 1 2 (by decide)) (ht 2 0 (by decide)) (ht 0 1 (by decide))
    rw [show p.part 1∪p.part 2∪p.part 0=H by
      simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hU]
    exact hB
  · apply one_sector_benzenoid (p.part 2) (p.part 0) (p.part 1) (core 2) (core 0) (core 1)
      (hroot 2) (hroot 0) (hroot 1) (p.graft 0) (p.graft 1)
      (p.disj 2 0 (by decide)) (p.disj 2 1 (by decide)) (p.disj 0 1 (by decide))
      (p.cross 2 0 (by decide)) (p.cross 2 1 (by decide)) (p.cross 0 1 (by decide))
      (ht 2 0 (by decide)) (ht 0 1 (by decide)) (ht 1 2 (by decide))
    rw [show p.part 2∪p.part 0∪p.part 1=H by
      simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hU]
    exact hB


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity FluxCycle
theorem no_even_flags (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    (∀ a b, h a b=0) ∧ (∀ a b, v a b=0) ∧ (∀ a b, d a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have AU (a b : ℤ) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp (no_triple H hcata (a,b,true))
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have AD (a b : ℤ) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp (no_triple H hcata (a,b,false))
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  exact ⟨fun a b => by simpa only [AU,AD,add_zero] using (eH a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eV a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eD a b).symm⟩

theorem dual_acyclic (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2) :
    (cellGraph.induce (H : Set Cell)).IsAcyclic := by
  classical
  intro u c hc
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel] 
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  have allzero := no_even_flags H hB hcata h v d
    (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
    (fun a b => flagH (a+1,b) (a,b+1)) heven
  have hadj := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨a,b,ha⟩ : ∃ a b, φ u=(a,b) := ⟨(φ u).1,(φ u).2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, p.snd=(i,j) := ⟨p.snd.1,p.snd.2,rfl⟩
  have hadj' : p.toSubgraph.Adj (a,b) (i,j) := by simpa only [ha,hb] using hadj
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hadj'
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hadj') with e|e|e|e|e|e
  · rw [e] at H0
    exact H0 (allzero.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [h,sub_add_cancel] using allzero.1 (a-1) b)
  · rw [e] at H0
    exact H0 (allzero.2.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [v,sub_add_cancel] using allzero.2.1 a (b-1))
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 a (b-1))
  · rw [e] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 (a-1) b)

end FluxHex


end Astra2.BenzenoidOneInterior.Geometry

end


section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxHex
lemma cells_adj {v : Vertex} {c d : Cell} (hc : c∈cellsOf v) (hd : d∈cellsOf v)
    (hne : c≠d) : cellGraph.Adj c d := by
  rcases v with ⟨a,b,t⟩
  rcases c with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  cases t <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd <;>
    rcases hc with e|e|e <;> rcases hd with f|f|f <;> rw [e,f] at hne ⊢ <;>
    simp [grid_neighbors,Prod.mk.injEq] at hne ⊢ <;> omega


lemma corners_card (c : Cell) : (corners c).card=6 := by
  rcases c with ⟨a,b⟩
  unfold corners
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.card_insert_of_notMem,Finset.card_singleton]
  <;> decide


lemma corner_inter_right (a b : ℤ) :
    corners (a,b) ∩ corners (a+1,b) = {(a,b,true),(a,b-1,false)} := by
  ext x
  rcases x with ⟨i,j,t⟩
  cases t <;> simp [corners,Prod.mk.injEq] <;> omega

lemma corner_inter_up (a b : ℤ) :
    corners (a,b) ∩ corners (a,b+1) = {(a,b,true),(a-1,b,false)} := by
  ext x
  rcases x with ⟨i,j,t⟩
  cases t <;> simp [corners,Prod.mk.injEq] <;> omega

lemma corner_inter_diag (a b : ℤ) :
    corners (a,b) ∩ corners (a+1,b-1) = {(a,b-1,true),(a,b-1,false)} := by
  ext x
  rcases x with ⟨i,j,t⟩
  cases t <;> simp [corners,Prod.mk.injEq] <;> omega

lemma overlap_card (c d : Cell) (h : cellGraph.Adj c d) :
    (corners c ∩ corners d).card=2 := by
  rcases c with ⟨a,b⟩
  rcases d with ⟨i,j⟩
  have H := (grid_neighbors a b i j).mp h
  have right (a b : ℤ) : (corners (a,b) ∩ corners (a+1,b)).card=2 := by
    rw [corner_inter_right,Finset.card_insert_of_notMem,Finset.card_singleton]
    simp
  have up (a b : ℤ) : (corners (a,b) ∩ corners (a,b+1)).card=2 := by
    rw [corner_inter_up,Finset.card_insert_of_notMem,Finset.card_singleton]
    simp
  have diag (a b : ℤ) : (corners (a,b) ∩ corners (a+1,b-1)).card=2 := by
    rw [corner_inter_diag,Finset.card_insert_of_notMem,Finset.card_singleton]
    simp
  rcases H with h|h|h|h|h|h <;> rw [h]
  · exact right a b
  · rw [Finset.inter_comm]
    simpa only [sub_add_cancel] using right (a-1) b
  · exact up a b
  · rw [Finset.inter_comm]
    simpa only [sub_add_cancel] using up a (b-1)
  · exact diag a b
  · rw [Finset.inter_comm]
    simpa only [sub_add_cancel,add_sub_cancel_right] using diag (a-1) (b+1)


end FluxHex

end

section
namespace FluxHex
theorem verts_card_tree_core
    (cellsAdj : ∀ {v : Vertex} {c d : Cell}, c∈cellsOf v → d∈cellsOf v → c≠d → cellGraph.Adj c d)
    (cornersCard : ∀ c : Cell, (corners c).card=6)
    (overlapCard : ∀ c d : Cell, cellGraph.Adj c d → (corners c ∩ corners d).card=2)
    (S : Finset Cell) :
    (cellGraph.induce (S : Set Cell)).IsTree → (verts S).card=4*S.card+2 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hT
    have hnon : S.Nonempty := by
      obtain ⟨u⟩ := hT.connected.nonempty
      exact ⟨u.val,u.property⟩
    by_cases h1 : S.card=1
    · obtain ⟨c,rfl⟩ := Finset.card_eq_one.mp h1
      simp [verts,cornersCard]
    have htwo : 1<S.card := by have := Finset.card_pos.mpr hnon; omega
    let G := cellGraph.induce (S:Set Cell)
    haveI : Nontrivial ↑(S:Set Cell) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using htwo)
    obtain ⟨u,hu⟩ := hT.exists_vert_degree_one_of_nontrivial
    change (G.neighborFinset u).card=1 at hu
    obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hu
    have huw : G.Adj u w := by
      rw [←SimpleGraph.mem_neighborFinset,hw]
      simp
    let T := S.erase u.val
    have hwT : w.val∈T := by
      refine Finset.mem_erase.mpr ⟨?_,w.property⟩
      intro e
      exact huw.ne (Subtype.ext e.symm)
    have hTsub : (T : Set Cell)⊆(S:Set Cell) := by
      intro x hx
      exact Finset.mem_of_mem_erase hx
    let f : G.induce ({u}ᶜ : Set ↑(S:Set Cell)) →g cellGraph.induce (T:Set Cell) :=
      ⟨fun x => ⟨x.val.val, Finset.mem_erase.mpr
        ⟨fun e => x.property (Subtype.ext e),x.val.property⟩⟩, fun {_ _} h=>h⟩
    have hsurj : Function.Surjective f := by
      intro x
      let y : ↑(S:Set Cell) := ⟨x.val,hTsub x.property⟩
      have hy : y∈({u}ᶜ:Set ↑(S:Set Cell)) := by
        intro e
        exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val e)
      refine ⟨⟨y,hy⟩,?_⟩
      exact Subtype.ext rfl
    have hu' : G.degree u=1 := by exact hu
    have connT : (cellGraph.induce (T:Set Cell)).Connected :=
      (hT.connected.induce_compl_singleton_of_degree_eq_one hu').map f hsurj
    have acT : (cellGraph.induce (T:Set Cell)).IsAcyclic :=
      hT.isAcyclic.embedding (cellGraph.induceHomOfLE hTsub)
    have hcard := ih T (Finset.erase_ssubset u.property) ⟨connT,acT⟩
    have eq1 : corners u.val ∩ verts T = corners u.val ∩ corners w.val := by
      ext v
      simp only [Finset.mem_inter,vert_iff]
      constructor
      · rintro ⟨hvu,⟨x,hx,hvx⟩⟩
        have hn : x≠u.val := (Finset.mem_erase.mp hx).1
        have adj := cellsAdj ((corner_iff _ _).mp hvu) hvx hn.symm
        let x' : ↑(S:Set Cell) := ⟨x,hTsub hx⟩
        have ha : G.Adj u x' := adj
        have hm : x'∈G.neighborFinset u := by
          rw [SimpleGraph.mem_neighborFinset]
          exact ha
        rw [hw,Finset.mem_singleton] at hm
        have he : x=w.val := congrArg Subtype.val hm
        exact ⟨hvu,(corner_iff _ _).mpr (he ▸ hvx)⟩
      · rintro ⟨hvu,hvw⟩
        exact ⟨hvu,⟨w.val,hwT,(corner_iff _ _).mp hvw⟩⟩
    have eUnion : verts S=corners u.val ∪ verts T := by
      unfold verts
      rw [← Finset.biUnion_insert,Finset.insert_erase u.property]
    have e := Finset.card_union_add_card_inter (corners u.val) (verts T)
    have ee : (corners u.val ∩ corners w.val).card=2 := overlapCard u.val w.val huw
    rw [←eUnion,eq1,cornersCard,ee,hcard] at e
    have ht : T.card+1=S.card := by
      rw [Finset.card_erase_of_mem u.property]
      omega
    omega



end FluxHex

end


end Astra2.BenzenoidOneInterior.Geometry

end


section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxHex
open FluxCycle FluxParity
open scoped BigOperators

-- Symmetry of the authentic edge relation, as in @SirMacke's public alternate R1.
lemma isEdge_symm {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : IsEdge H v u := by
  obtain ⟨h1,h2,h3⟩ := h
  exact ⟨h1.symm, by rwa [Finset.inter_comm], by rwa [Finset.inter_comm]⟩

def primalGraph (H : Finset Cell) : SimpleGraph Vertex := SimpleGraph.fromRel (IsEdge H)

lemma primal_adj (H : Finset Cell) (u v : Vertex) :
    (primalGraph H).Adj u v ↔ IsEdge H u v := by
  constructor
  · intro h
    rcases h.2 with e|e
    · exact e
    · exact isEdge_symm e
  · intro h
    exact ⟨h.1,Or.inl h⟩

lemma primal_lace (H : Finset Cell) {u v : Vertex} (h : (primalGraph H).Adj u v) :
    lace u v := ⟨((primal_adj H u v).mp h).1,((primal_adj H u v).mp h).2.1⟩

noncomputable def ph {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ) :
    FluxParity.F₂ := flag p (a,b,true) (a,b-1,false)
noncomputable def pv {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ) :
    FluxParity.F₂ := flag p (a,b,true) (a-1,b,false)
noncomputable def pd {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ) :
    FluxParity.F₂ := flag p (a,b,true) (a,b,false)

lemma ph_mem {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ)
    (h : ph p a b≠0) : (a,b)∈H ∨ (a+1,b)∈H := by
  have e := (primal_adj H _ _).mp (p.toSubgraph.adj_sub ((flag_nonzero p _ _).mp h))
  obtain ⟨c,hc,hH⟩ := e.2.2
  rw [inter_horizontal] at hc
  simp at hc
  rcases hc with rfl|rfl <;> simp [hH]
lemma pv_mem {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ)
    (h : pv p a b≠0) : (a,b)∈H ∨ (a,b+1)∈H := by
  have e := (primal_adj H _ _).mp (p.toSubgraph.adj_sub ((flag_nonzero p _ _).mp h))
  obtain ⟨c,hc,hH⟩ := e.2.2
  rw [inter_vertical] at hc
  simp at hc
  rcases hc with rfl|rfl <;> simp [hH]
lemma pd_mem {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ)
    (h : pd p a b≠0) : (a+1,b)∈H ∨ (a,b+1)∈H := by
  have e := (primal_adj H _ _).mp (p.toSubgraph.adj_sub ((flag_nonzero p _ _).mp h))
  obtain ⟨c,hc,hH⟩ := e.2.2
  rw [inter_diag] at hc
  simp at hc
  rcases hc with rfl|rfl <;> simp [hH]

lemma up_flag_even {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (hp : p.IsCycle) (a b : ℤ) :
    ph p a b+pv p a b+pd p a b=0 := by
  let N : Finset Vertex := {(a,b-1,false),(a-1,b,false),(a,b,false)}
  have hN (y : Vertex) (hy : (primalGraph H).Adj (a,b,true) y) : y∈N := by
    rcases (lace_up a b y).mp (primal_lace H hy) with rfl|rfl|rfl <;> simp [N]
  have e := cycle_neighbor_parity p hp (a,b,true) N hN
  change (∑ y ∈ ({(a,b-1,false),(a-1,b,false),(a,b,false)} : Finset Vertex), flag p (a,b,true) y)=0 at e
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] at e
  unfold ph pv pd
  simpa only [add_assoc] using e

lemma down_flag_even {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (hp : p.IsCycle) (a b : ℤ) :
    ph p a (b+1)+pv p (a+1) b+pd p a b=0 := by
  let N : Finset Vertex := {(a,b+1,true),(a+1,b,true),(a,b,true)}
  have hN (y : Vertex) (hy : (primalGraph H).Adj (a,b,false) y) : y∈N := by
    rcases (lace_down a b y).mp (primal_lace H hy) with rfl|rfl|rfl <;> simp [N]
  have e := cycle_neighbor_parity p hp (a,b,false) N hN
  change (∑ y ∈ ({(a,b+1,true),(a+1,b,true),(a,b,true)} : Finset Vertex), flag p (a,b,false) y)=0 at e
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] at e
  unfold ph pv pd
  simp only [add_sub_cancel_right]
  rw [flag_symm p (a,b+1,true) (a,b,false),flag_symm p (a+1,b,true) (a,b,false),
    flag_symm p (a,b,true) (a,b,false)]
  simpa only [add_assoc] using e

theorem primal_potential {H : Finset Cell} (hB : IsBenzenoid H)
    {u : Vertex} (p : (primalGraph H).Walk u u) (hp : p.IsCycle) :
    ∃ P : ℤ→ℤ→ FluxParity.F₂,
      (∀ a b, (a,b)∉H → P a b=0) ∧
      (∀ a b, P (a+1) b+P a b=ph p a b) ∧
      (∀ a b, P a (b+1)+P a b=pv p a b) ∧
      (∀ a b, P (a+1) b+P a (b+1)=pd p a b) := by
  obtain ⟨L,hL⟩ := (H.image Prod.fst).bddBelow
  have lo (a b:ℤ) (ha:a<L) : (a,b)∉H := by
    intro hm
    exact (not_le_of_gt ha) (hL (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst hm)))
  have hz : ∀ a<L-1, ∀ b, ph p a b=0 := by
    intro a ha b
    by_contra hn
    rcases ph_mem p a b hn with h|h
    · exact lo a b (by omega) h
    · exact lo (a+1) b (by omega) h
  have vz : ∀ a≤L-1, ∀ b, pv p a b=0 := by
    intro a ha b
    by_contra hn
    rcases pv_mem p a b hn with h|h
    · exact lo a b (by omega) h
    · exact lo a (b+1) (by omega) h
  obtain ⟨P,far,eH,eV,eD⟩ := triangle_potential (L-1) (ph p) (pv p) (pd p) hz vz
    (up_flag_even p hp) (down_flag_even p hp)
  have hcH (a b : ℤ) (h1:(a,b)∉H) (h2:(a+1,b)∉H) : P (a+1) b=P a b := by
    apply eq_of_sum_zero
    rw [eH]
    by_contra hn
    rcases ph_mem p a b hn with h|h
    · exact h1 h
    · exact h2 h
  have hcV (a b : ℤ) (h1:(a,b)∉H) (h2:(a,b+1)∉H) : P a (b+1)=P a b := by
    apply eq_of_sum_zero
    rw [eV]
    by_contra hn
    rcases pv_mem p a b hn with h|h
    · exact h1 h
    · exact h2 h
  have hcD (a b : ℤ) (h1:(a+1,b)∉H) (h2:(a,b+1)∉H) : P (a+1) b=P a (b+1) := by
    apply eq_of_sum_zero
    rw [eD]
    by_contra hn
    rcases pd_mem p a b hn with h|h
    · exact h1 h
    · exact h2 h
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell))
      (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      P c.1.1 c.1.2=P e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change P a b=P i j
    rcases (grid_neighbors a b i j).mp ha with e|e|e|e|e|e
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      exact (hcH a b hc he).symm
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using hcH (a-1) b he (by simpa only [sub_add_cancel] using hc)
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      exact (hcV a b hc he).symm
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using hcV a (b-1) he (by simpa only [sub_add_cancel] using hc)
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using (hcD a (b-1) he (by simpa only [sub_add_cancel] using hc)).symm
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using hcD (a-1) b (by simpa only [sub_add_cancel] using hc) he
  refine ⟨P,?_,eH,eV,eD⟩
  intro a b hc
  have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => P c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(L-1,0),lo _ _ (by omega)⟩
  exact e.trans (far (L-1) le_rfl 0)

end FluxHex

end


end Astra2.BenzenoidOneInterior.Geometry

end


section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxHex
open FluxParity FluxCycle
noncomputable def selected (H:Finset Cell) (P : ℤ→ℤ→FluxParity.F₂) : Finset Cell := by
  classical
  exact H.filter (fun c=>P c.1 c.2≠0)

lemma selected_iff (H : Finset Cell) (P : ℤ→ℤ→FluxParity.F₂)
    (Pzero : ∀ a b, (a,b)∉H → P a b=0) (c:Cell) :
    c∈selected H P ↔ P c.1 c.2≠0 := by
  classical
  unfold selected
  constructor
  · exact fun h=>(Finset.mem_filter.mp h).2
  · intro h
    have hm : c∈H := by
      by_contra hn
      exact h (Pzero c.1 c.2 (by simpa using hn))
    exact Finset.mem_filter.mpr ⟨hm,h⟩

lemma flag0_outside {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (w x : Vertex) (hn : w∉p.support) : flag p w x=0 := by
  by_contra h
  exact hn (p.mem_support_of_adj_toSubgraph ((flag_nonzero p w x).mp h))

lemma uniform_outside {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (P : ℤ→ℤ→FluxParity.F₂)
    (eH : ∀ a b, P (a+1) b+P a b=ph p a b)
    (eV : ∀ a b, P a (b+1)+P a b=pv p a b)
    (w : Vertex) (hn : w∉p.support) (c d : Cell)
    (hc : c∈cellsOf w) (hd : d∈cellsOf w) : P c.1 c.2=P d.1 d.2 := by
  rcases w with ⟨a,b,t⟩
  cases t
  · have h1 : P (a+1) (b+1)=P a (b+1) := by
      apply eq_of_sum_zero
      rw [eH,ph,add_sub_cancel_right,flag_symm]
      exact flag0_outside p _ _ hn
    have h2 : P (a+1) (b+1)=P (a+1) b := by
      apply eq_of_sum_zero
      rw [eV,pv,add_sub_cancel_right,flag_symm]
      exact flag0_outside p _ _ hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> simp [←h1,←h2]
  · have h1 : P (a+1) b=P a b := by
      apply eq_of_sum_zero
      rw [eH,ph]
      exact flag0_outside p _ _ hn
    have h2 : P a (b+1)=P a b := by
      apply eq_of_sum_zero
      rw [eV,pv]
      exact flag0_outside p _ _ hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> simp [h1,h2]


lemma up_common_selected {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (laceU : ∀ a b (w : Vertex), lace (a,b,true) w ↔
      w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false))
    (P : ℤ→ℤ→FluxParity.F₂)
    (Pzero : ∀ a b, (a,b)∉H → P a b=0)
    (eH : ∀ a b, P (a+1) b+P a b=ph p a b)
    (eV : ∀ a b, P a (b+1)+P a b=pv p a b)
    (eD : ∀ a b, P (a+1) b+P a (b+1)=pd p a b)
    (a b : ℤ) (y : Vertex) (hadj : p.toSubgraph.Adj (a,b,true) y) :
    ∃ c ∈ cellsOf (a,b,true) ∩ cellsOf y, c∈selected H P := by
  have nz := (flag_nonzero p _ _).mpr hadj
  rcases (laceU a b y).mp (primal_lace H (p.toSubgraph.adj_sub hadj)) with rfl|rfl|rfl
  · have hn : P (a+1) b+P a (b+1)≠0 := by rw [eD,pd]; exact nz
    rw [inter_diag]
    by_cases h : P (a+1) b=0
    · exact ⟨(a,b+1),by simp,(selected_iff H P Pzero _).mpr (by simpa [h] using hn)⟩
    · exact ⟨(a+1,b),by simp,(selected_iff H P Pzero _).mpr h⟩
  · have hn : P (a+1) b+P a b≠0 := by rw [eH,ph]; exact nz
    rw [inter_horizontal]
    by_cases h : P (a+1) b=0
    · exact ⟨(a,b),by simp,(selected_iff H P Pzero _).mpr (by simpa [h] using hn)⟩
    · exact ⟨(a+1,b),by simp,(selected_iff H P Pzero _).mpr h⟩
  · have hn : P a (b+1)+P a b≠0 := by rw [eV,pv]; exact nz
    rw [inter_vertical]
    by_cases h : P a (b+1)=0
    · exact ⟨(a,b),by simp,(selected_iff H P Pzero _).mpr (by simpa [h] using hn)⟩
    · exact ⟨(a,b+1),by simp,(selected_iff H P Pzero _).mpr h⟩

lemma common_selected {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (laceU : ∀ a b (w : Vertex), lace (a,b,true) w ↔
      w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false))
    (laceD : ∀ a b (w : Vertex), lace (a,b,false) w ↔
      w=(a,b,true) ∨ w=(a,b+1,true) ∨ w=(a+1,b,true))
    (P : ℤ→ℤ→FluxParity.F₂)
    (Pzero : ∀ a b, (a,b)∉H → P a b=0)
    (eH : ∀ a b, P (a+1) b+P a b=ph p a b)
    (eV : ∀ a b, P a (b+1)+P a b=pv p a b)
    (eD : ∀ a b, P (a+1) b+P a (b+1)=pd p a b)
    (x y : Vertex) (hadj : p.toSubgraph.Adj x y) :
    ∃ c ∈ cellsOf x ∩ cellsOf y, c∈selected H P := by
  rcases x with ⟨a,b,t⟩
  cases t
  · rcases (laceD a b y).mp (primal_lace H (p.toSubgraph.adj_sub hadj)) with rfl|rfl|rfl
    · simpa only [Finset.inter_comm] using up_common_selected p laceU P Pzero eH eV eD a b _ hadj.symm
    · simpa only [Finset.inter_comm] using up_common_selected p laceU P Pzero eH eV eD a (b+1) _ hadj.symm
    · simpa only [Finset.inter_comm] using up_common_selected p laceU P Pzero eH eV eD (a+1) b _ hadj.symm
  · exact up_common_selected p laceU P Pzero eH eV eD a b y hadj

theorem selected_support_core {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (hp : p.IsCycle)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    (P : ℤ→ℤ→ZMod 2) (Pzero : ∀ a b, (a,b)∉H → P a b=0)
    (uniform : ∀ (w:Vertex), w∉p.support → ∀ c d : Cell,
      c∈cellsOf w → d∈cellsOf w → P c.1 c.2=P d.1 d.2)
    (common : ∀ x y : Vertex, p.toSubgraph.Adj x y →
      ∃ c ∈ cellsOf x ∩ cellsOf y, c∈selected H P)
    (w : Vertex) : w∈verts (selected H P) ↔ w∈p.support := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨c,hc,hcv⟩ := (vert_iff _ w).mp h
    have hnz := (selected_iff H P Pzero c).mp hc
    apply no_triple H hcata w
    intro d hd
    by_contra hd0
    exact hnz ((uniform w hn c d hcv hd).trans
      (Pzero d.1 d.2 (by simpa using hd0)))
  · intro h
    have hn := hp.ncard_neighborSet_toSubgraph_eq_two h
    have he : 0<(p.toSubgraph.neighborSet w).ncard := by rw [hn]; decide
    obtain ⟨y,hy⟩ := (Set.ncard_pos (p.finite_neighborSet_toSubgraph (w:=w))).mp he
    obtain ⟨c,hc,hs⟩ := common w y hy
    exact (vert_iff _ w).mpr ⟨c,hs,(Finset.mem_inter.mp hc).1⟩

end FluxHex

end


end Astra2.BenzenoidOneInterior.Geometry

end


section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxConnected
theorem connected_colors {V C : Type*} (G : SimpleGraph C) {J : SimpleGraph V} {u : V}
    (p : J.Walk u u) (S : Set C) (incident : V→C→Prop)
    (hsup : ∀ w∈p.support, ∃ c∈S, incident w c)
    (hcover : ∀ c∈S, ∃ w∈p.support, incident w c)
    (hpair : ∀ w c d, incident w c → incident w d → c≠d → G.Adj c d)
    (hcommon : ∀ x y, p.toSubgraph.Adj x y → ∃ c∈S, incident x c ∧ incident y c) :
    (G.induce S).Connected := by
  classical
  let K := G.induce S
  have existsPick (w : p.toSubgraph.verts) : ∃ c∈S,incident w.val c :=
    hsup w.val (p.mem_verts_toSubgraph.mp w.property)
  let pick (w : p.toSubgraph.verts) : S :=
    ⟨Classical.choose (existsPick w),(Classical.choose_spec (existsPick w)).1⟩
  have pick_mem (w : p.toSubgraph.verts) : incident w.val (pick w).val :=
    (Classical.choose_spec (existsPick w)).2
  have reach_at (w : p.toSubgraph.verts) (c : S)
      (hc:incident w.val c.val) : K.Reachable (pick w) c := by
    by_cases h : pick w=c
    · rw [h]
    · apply SimpleGraph.Adj.reachable
      exact hpair w.val (pick w).val c.val (pick_mem w) hc (fun e=>h (Subtype.ext e))
  have picked_edge (x y : p.toSubgraph.verts) (e : p.toSubgraph.coe.Adj x y) :
      K.Reachable (pick x) (pick y) := by
    obtain ⟨c,hs,hcx,hcy⟩ := hcommon x.val y.val e
    let c' : S := ⟨c,hs⟩
    exact (reach_at x c' hcx).trans (reach_at y c' hcy).symm
  have reach_pick (x y : p.toSubgraph.verts) : K.Reachable (pick x) (pick y) := by
    obtain ⟨q⟩ := p.toSubgraph_connected x y
    induction q with
    | nil => rfl
    | cons h q ih => exact (picked_edge _ _ h).trans ih
  rw [SimpleGraph.connected_iff]
  constructor
  · intro c d
    obtain ⟨x,hx,hxc⟩ := hcover c.val c.property
    obtain ⟨y,hy,hyd⟩ := hcover d.val d.property
    let x' : p.toSubgraph.verts := ⟨x,p.mem_verts_toSubgraph.mpr hx⟩
    let y' : p.toSubgraph.verts := ⟨y,p.mem_verts_toSubgraph.mpr hy⟩
    exact (reach_at x' c hxc).symm.trans ((reach_pick x' y').trans (reach_at y' d hyd))
  · exact ⟨pick ⟨u,p.start_mem_verts_toSubgraph⟩⟩
end FluxConnected

end

section

open Equiv Equiv.Perm SimpleGraph
open scoped SimpleGraph
namespace FluxPermCycle

theorem cycleType_mod_of_graph {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (hcyc : ∀ (u : α) (p : G.Walk u u), p.IsCycle → p.length % 4=2)
    (σ : Perm α) (hσ : ∀ i, σ i≠i→G.Adj (σ i) i) :
    ∀ n∈σ.cycleType, n%4=2 := by
  classical
  intro n hn
  have hn2 := Equiv.Perm.two_le_of_mem_cycleType hn
  by_cases h2 : n=2
  · simp [h2]
  have h3 : 2<n := by omega
  obtain ⟨c,τ,heq,hd,hc,hcard⟩ := Equiv.Perm.mem_cycleType_iff.mp hn
  obtain ⟨x,hx⟩ := hc.nonempty_support
  have hcOn : c.IsCycleOn (c.support:Set α) := by
    have e : (c.support:Set α)={i|c i≠i} := by ext i; simp [Equiv.Perm.mem_support]
    rw [e]
    exact hc.isCycleOn
  haveI : NeZero n := ⟨by omega⟩
  let f (i : Fin n) : α := (c^i.val) x
  have hinj : Function.Injective f := by
    intro i j e
    apply Fin.ext
    have hh := (hcOn.pow_apply_eq_pow_apply hx).mp e
    rw [hcard, Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hh
    exact hh
  have hmov (i : Fin n) : c (f i)≠ f i :=
    Equiv.Perm.mem_support.mp (Equiv.Perm.pow_apply_mem_support.mpr hx)
  have hsame (i : Fin n) : σ (f i)=c (f i) := by
    rw [heq,Equiv.Perm.mul_apply, (hd (f i)).resolve_left (hmov i)]
  have hone : (1:Fin n).val=1 := by simp [Fin.val_one, Nat.mod_eq_of_lt (show 1<n by omega)]
  have step (i : Fin n) : f (i+1)=c (f i) := by
    unfold f
    rw [←Equiv.Perm.mul_apply, ←pow_succ']
    apply (hcOn.pow_apply_eq_pow_apply hx).mpr
    rw [hcard, Nat.ModEq, Fin.val_add, hone, Nat.mod_mod]
  have edge_step (i : Fin n) : G.Adj (f (i+1)) (f i) := by
    rw [step, ←hsame]
    exact hσ (f i) (by rw [hsame]; exact hmov i)
  let g : cycleGraph n →g G :=
    ⟨f, fun {a b} h => by
      rcases cycleGraph_adj'.mp h with h|h
      · have e : a-b=(1:Fin n) := Fin.ext (h.trans hone.symm)
        have e' : a=b+1 := by
          have hh := sub_eq_iff_eq_add.mp e
          simpa [add_comm] using hh
        rw [e']
        exact edge_step b
      · have e : b-a=(1:Fin n) := Fin.ext (h.trans hone.symm)
        have e' : b=a+1 := by
          have hh := sub_eq_iff_eq_add.mp e
          simpa [add_comm] using hh
        rw [e']
        exact (edge_step a).symm⟩
  have contains : cycleGraph n ⊑ G := ⟨⟨g,hinj⟩⟩
  obtain ⟨y,p,hp,hlen⟩ := (cycleGraph_isContained_iff h3).mp contains
  simpa only [hlen] using hcyc y p hp

lemma cycle_support_card {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) : p.support.toFinset.card=p.length := by
  have E : p.support.toFinset=p.dropLast.support.toFinset := by
    rw [←p.support_dropLast_concat hp.not_nil]
    ext x
    simp only [List.mem_toFinset,List.mem_append,List.mem_singleton]
    exact ⟨fun h=>h.elim id (fun e=>e ▸ p.dropLast.start_mem_support),Or.inl⟩
  have hn : p.dropLast.support.Nodup := by
    rw [p.support_dropLast hp.not_nil]
    exact hp.nodup_dropLast_support
  rw [E,List.toFinset_card_of_nodup hn,SimpleGraph.Walk.length_support,p.length_dropLast_add_one hp.not_nil]

end FluxPermCycle

end


end Astra2.BenzenoidOneInterior.Geometry

end


section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
theorem primal_cycle_mod (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    {u : Vertex} (p : (primalGraph H).Walk u u) (hp : p.IsCycle) :
    p.length%4=2 := by
  obtain ⟨P,hzero,eH,eV,eD⟩ := primal_potential hB p hp
  classical
  let S := selected H P
  have hsub : S⊆H := fun x hx => (Finset.mem_filter.mp hx).1
  have hverts : ∀ w : Vertex, w∈verts S ↔ w∈p.support :=
    selected_support_core p hp hcata P hzero (uniform_outside p P eH eV)
      (common_selected p lace_up lace_down P hzero eH eV eD)
  have hconn : (cellGraph.induce (S : Set Cell)).Connected :=
    FluxConnected.connected_colors cellGraph p (S : Set Cell)
      (fun w c => c ∈ cellsOf w)
      (fun w hw => (vert_iff S w).mp ((hverts w).mpr hw))
      (fun c hc => by
        let w : Vertex := (c.1,c.2,true)
        have he : c ∈ cellsOf w := by simp [w,cellsOf]
        exact ⟨w,(hverts w).mp ((vert_iff S w).mpr ⟨c,hc,he⟩),he⟩)
      (fun _ _ _ h1 h2 hn => cells_adj h1 h2 hn)
      (fun x y h => by
        obtain ⟨c,hc,hs⟩ := common_selected p lace_up lace_down P hzero eH eV eD x y h
        exact ⟨c,hs,(Finset.mem_inter.mp hc).1,(Finset.mem_inter.mp hc).2⟩)
  have hsub' : (S : Set Cell) ⊆ (H : Set Cell) := hsub
  have hacyc : (cellGraph.induce (S:Set Cell)).IsAcyclic :=
    (dual_acyclic H hB hcata).embedding (cellGraph.induceHomOfLE hsub')
  have hc := verts_card_tree_core cells_adj corners_card overlap_card S ⟨hconn,hacyc⟩
  have e : verts S=p.support.toFinset := by
    classical
    ext w
    simpa only [List.mem_toFinset] using hverts w
  rw [e, FluxPermCycle.cycle_support_card p hp] at hc
  omega

theorem finite_primal_cycle_mod (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    (u : verts H) (p : ((primalGraph H).induce (verts H:Set Vertex)).Walk u u)
    (hp : p.IsCycle) : p.length%4=2 := by
  classical
  let φ : (primalGraph H).induce (verts H:Set Vertex) →g primalGraph H :=
    ⟨Subtype.val, fun {_ _} h=>h⟩
  let q := p.map φ
  have hq : q.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h=>Subtype.ext h)).mpr hp
  simpa only [q,SimpleGraph.Walk.length_map] using primal_cycle_mod H hB hcata q hq

theorem actual_cycleType_mod (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v∈verts H,(cellsOf v ∩ H).card≤2)
    (σ : Equiv.Perm (verts H))
    (hσ : ∀ i, σ i≠i → IsEdge H (σ i).val i.val) :
    ∀ n∈σ.cycleType,n%4=2 := by
  classical
  let G := (primalGraph H).induce (verts H:Set Vertex)
  exact FluxPermCycle.cycleType_mod_of_graph G (finite_primal_cycle_mod H hB hcata) σ
    (fun i hi => (primal_adj H (σ i).val i.val).mpr (hσ i hi))

end FluxHex


end Astra2.BenzenoidOneInterior.Geometry

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxPermCycle

open Equiv Equiv.Perm SimpleGraph
open scoped SimpleGraph

/-- A directed nonphysical arc between two distinct terminal vertices may be
    replaced by the two actual spokes through a new central vertex. Therefore
    its augmented cycle has length 2 mod 4, and the original cycle length is
    1 mod 4, without assuming that all other cycles are simple face boundaries. -/
theorem one_artificial_cycle_mod {α β : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph β) (hcyc : ∀ (u : β) (p : G.Walk u u), p.IsCycle → p.length % 4=2)
    (f : α ↪ β) (o : β) (ho : ∀ x, f x≠o)
    (a b : α) (hab : a≠b) (hoa : G.Adj o (f a)) (hob : G.Adj (f b) o)
    (c : Perm α) (hc : c.IsCycle) (hca : c a=b)
    (hedge : ∀ i, c i≠i → i≠a → G.Adj (f (c i)) (f i)) :
    c.support.card % 4=1 := by
  classical
  let n := c.support.card
  have ha : a∈c.support := Equiv.Perm.mem_support.mpr (by rw [hca]; exact hab.symm)
  have hcOn : c.IsCycleOn (c.support : Set α) := by
    have e : (c.support : Set α)={i|c i≠i} := by ext i; simp [Equiv.Perm.mem_support]
    rw [e]
    exact hc.isCycleOn
  have hn : 2≤n := by
    change 2≤c.support.card
    apply Finset.one_lt_card.mpr
    exact ⟨a,ha,b,by rw [←hca]; exact Equiv.Perm.apply_mem_support.mpr ha,hab⟩
  haveI : NeZero (n+1) := ⟨by omega⟩
  let e (i : Fin (n+1)) : ℕ := if i.val=0 then 0 else i.val-1
  let F (i : Fin (n+1)) : β := if i.val=1 then o else f ((c^(e i)) a)
  have he (i : Fin (n+1)) : e i<n := by
    unfold e
    split <;> omega
  have hinj : Function.Injective F := by
    intro i j h
    apply Fin.ext
    by_cases hi : i.val=1
    · by_cases hj : j.val=1
      · omega
      · exact False.elim (ho _ (by simpa [F,hi,hj] using h.symm))
    · by_cases hj : j.val=1
      · exact False.elim (ho _ (by simpa [F,hi,hj] using h))
      · have hh : (c^(e i)) a=(c^(e j)) a := f.injective (by simpa [F,hi,hj] using h)
        have hmod := (hcOn.pow_apply_eq_pow_apply ha).mp hh
        change e i % n = e j % n at hmod
        rw [Nat.mod_eq_of_lt (he i),Nat.mod_eq_of_lt (he j)] at hmod
        unfold e at hmod
        split at hmod <;> split at hmod <;> omega
  have h0 : F (0 : Fin (n+1)) = f a := by
    simp [F,e]
  have h1 : F (1 : Fin (n+1)) = o := by
    simp [F,Fin.val_one,Nat.mod_eq_of_lt (show 1<n+1 by omega)]
  have hone : (1:Fin (n+1)).val=1 := by simp [Fin.val_one,Nat.mod_eq_of_lt (show 1<n+1 by omega)]
  have hp0 (r : ℕ) (hr : 0<r) (hrn : r<n) : (c^r) a≠a := by
    intro h
    have hh := (hcOn.pow_apply_eq_pow_apply ha).mp (show (c^r) a=(c^0) a by simpa using h)
    change r % n=0 % n at hh
    rw [Nat.mod_eq_of_lt hrn,Nat.zero_mod] at hh
    omega
  have hcycle : (c^n) a=a := by
    have hh : n % n = 0 % n := by simp
    have hh' : (c^n) a=(c^0) a := (hcOn.pow_apply_eq_pow_apply ha).mpr hh
    simpa using hh'
  have edge_step (i : Fin (n+1)) : G.Adj (F (i+1)) (F i) := by
    by_cases hi0 : i.val=0
    · have h : i=0 := Fin.ext hi0
      subst i
      simpa only [zero_add,h0,h1] using hoa
    by_cases hi1 : i.val=1
    · have hh : i=1 := Fin.ext (hi1.trans hone.symm)
      have hi2 : (i+1).val=2 := by
        rw [Fin.val_add,hi1,hone,Nat.mod_eq_of_lt (show 2<n+1 by omega)]
      have hF2 : F (i+1)=f b := by
        unfold F e
        rw [hi2]
        norm_num
        exact hca
      rw [hF2,hh,h1]
      exact hob
    have hprev : 0 < i.val-1 ∧ i.val-1 < n := by omega
    let x := (c^(i.val-1)) a
    have hmove : c x≠x := Equiv.Perm.mem_support.mp (Equiv.Perm.pow_apply_mem_support.mpr ha)
    have hxa : x≠a := hp0 _ hprev.1 hprev.2
    have hFi : F i=f x := by
      unfold F e x
      rw [if_neg hi1,if_neg hi0]
    have hsucc : F (i+1)=f (c x) := by
      by_cases hil : i.val=n
      · have he' : (i+1).val=0 := by rw [Fin.val_add,hil,hone,Nat.mod_self]
        have e0 : i+1=0 := Fin.ext he'
        rw [e0,h0]
        congr 1
        rw [show c x=(c^n) a by
          unfold x
          rw [←Perm.mul_apply,←pow_succ',show i.val-1+1=n by omega],hcycle]
      · have he' : (i+1).val=i.val+1 := by
          rw [Fin.val_add,hone,Nat.mod_eq_of_lt (by omega)]
        simp only [F,he',show i.val+1≠1 by omega,if_false,e,show i.val+1≠0 by omega,
          Nat.add_sub_cancel]
        congr 1
        unfold x
        rw [←Perm.mul_apply,←pow_succ',show i.val-1+1=i.val by omega]
    rw [hsucc,hFi]
    exact hedge x hmove hxa
  let g : cycleGraph (n+1) →g G :=
    ⟨F,fun {i j} h => by
      rcases cycleGraph_adj'.mp h with h|h
      · have h' : i-j=(1:Fin (n+1)) := Fin.ext (h.trans hone.symm)
        have e' : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h'
        rw [e']
        exact edge_step j
      · have h' : j-i=(1:Fin (n+1)) := Fin.ext (h.trans hone.symm)
        have e' : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h'
        rw [e']
        exact (edge_step i).symm⟩
  have hcont : cycleGraph (n+1) ⊑ G := ⟨⟨g,hinj⟩⟩
  obtain ⟨y,p,hp,hlen⟩ := (cycleGraph_isContained_iff (show 2<n+1 by omega)).mp hcont
  have hp' := hcyc y p hp
  rw [hlen] at hp'
  change n%4=1
  omega

theorem one_artificial_cycleType {α β : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph β) (hcyc : ∀ (u : β) (p : G.Walk u u), p.IsCycle → p.length % 4=2)
    (f : α ↪ β) (o : β) (ho : ∀ x, f x≠o)
    (a b : α) (hab : a≠b) (hoa : G.Adj o (f a)) (hob : G.Adj (f b) o)
    (σ : Perm α) (hσ : σ a=b)
    (hedge : ∀ i, σ i≠i → i≠a → G.Adj (f (σ i)) (f i)) :
    ∃ L rest, σ.cycleType=L ::ₘ rest ∧ L%4=1 ∧ ∀ l∈rest,l%4=2 := by
  classical
  let c := σ.cycleOf a
  have ha : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [hσ]; exact hab.symm)
  have hc : c∈σ.cycleFactorsFinset := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr ha
  have hcc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hsame := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
  have hca : c a=b := by rw [show c a=σ a from Equiv.Perm.cycleOf_apply_self _ _,hσ]
  have Lpar := one_artificial_cycle_mod G hcyc f o ho a b hab hoa hob c hcc hca
    (fun i hi hia => by rw [hsame i (Equiv.Perm.mem_support.mpr hi)]; exact hedge i (by rwa [←hsame i (Equiv.Perm.mem_support.mpr hi)]) hia)
  let τ := σ*c⁻¹
  have hd : Equiv.Perm.Disjoint τ c := Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hc
  have hs : σ=τ*c := by simp [τ]
  refine ⟨c.support.card,τ.cycleType,?_,Lpar,?_⟩
  · rw [hs,hd.cycleType_mul,hcc.cycleType]
    rw [add_comm,Multiset.singleton_add]
  · let J := G.comap f
    have hJ (u : α) (p : J.Walk u u) (hp : p.IsCycle) : p.length%4=2 := by
      let g : J →g G := ⟨f,fun {_ _} h=>h⟩
      have h := hcyc (f u) (p.map g) ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=g) f.injective).mpr hp)
      simpa only [SimpleGraph.Walk.length_map] using h
    apply cycleType_mod_of_graph J hJ τ
    intro i hi
    have hci : c i=i := (hd i).resolve_left hi
    have hia : i≠a := by intro e; subst i; rw [hca] at hci; exact hab hci.symm
    have hi' : σ i=τ i := by rw [hs,Perm.mul_apply,hci]
    change G.Adj (f (τ i)) (f i)
    rw [←hi']
    exact hedge i (by rwa [hi']) hia


end Astra2.BenzenoidOneInterior.Geometry.FluxPermCycle

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset Equiv

def sectorWithoutCenter {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) : Finset Vertex :=
  (verts (p.part i)).erase (a,b,s)

def terminalInSector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) :
    sectorWithoutCenter p i :=
  ⟨terminal a b s k,Finset.mem_erase.mpr ⟨terminal_ne_center a b s k,
    (actual_terminal_in_sector_iff p i k).mpr hik⟩⟩

theorem sector_all_cycle_parity {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {u : Vertex} (q : (primalGraph (p.part i)).Walk u u) (hq : q.IsCycle) :
    q.length%4=2 := by
  exact primal_cycle_mod (p.part i)
    (partition_sectors_benzenoid _ H p hB (coreCells_adj a b s) i)
    (actual_sector_no_triple H a b s huniq p i) q hq

/-- All principal induced subgraphs of a physical sector inherit ordinary
    permutation cycle parity. -/
theorem sector_principal_cycleType {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (U : Finset Vertex) (σ : Perm U)
    (hσ : ∀ x, σ x≠x → IsEdge (p.part i) (σ x).val x.val) :
    ∀ n∈σ.cycleType,n%4=2 := by
  let G := primalGraph (p.part i)
  let J := G.induce (U : Set Vertex)
  have hc (u : U) (q : J.Walk u u) (hq : q.IsCycle) : q.length%4=2 := by
    let f : J →g G := ⟨Subtype.val,fun {_ _} h=>h⟩
    have hh := sector_all_cycle_parity hB huniq p i (q.map f)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=f) Subtype.val_injective).mpr hq)
    simpa only [SimpleGraph.Walk.length_map] using hh
  exact FluxPermCycle.cycleType_mod_of_graph J hc σ
    (fun x hx => (primal_adj (p.part i) (σ x).val x.val).mpr (hσ x hx))

/-- The selected cofactor permutations of the true physical center-deleted
    sector have one length 1 mod 4 cycle and ordinary other cycles. -/
theorem sector_special_cycleType {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i k l : Fin 3)
    (hik : i≠k) (hil : i≠l) (hkl : k≠l)
    (σ : Perm (sectorWithoutCenter p i))
    (hσ : σ (terminalInSector p i k hik)=terminalInSector p i l hil)
    (hedge : ∀ x, σ x≠x → x≠terminalInSector p i k hik →
      IsEdge (p.part i) (σ x).val x.val) :
    ∃ L rest, σ.cycleType=L ::ₘ rest ∧ L%4=1 ∧ ∀ n∈rest,n%4=2 := by
  let G := primalGraph (p.part i)
  let f : sectorWithoutCenter p i ↪ Vertex := ⟨Subtype.val,Subtype.val_injective⟩
  let u := terminalInSector p i k hik
  let v := terminalInSector p i l hil
  have huv : u≠v := fun h => hkl (terminal_injective a b s (congrArg Subtype.val h))
  have ho : ∀ x, f x≠(a,b,s) := fun x => (Finset.mem_erase.mp x.property).1
  have hua : G.Adj (a,b,s) (f u) := (primal_adj _ _ _).mpr
    ((actual_sector_center_neigh p i _).mpr ⟨k,hik,rfl⟩)
  have hva : G.Adj (f v) (a,b,s) := ((primal_adj (p.part i) (a,b,s) (f v)).mpr
    ((actual_sector_center_neigh p i _).mpr ⟨l,hil,rfl⟩)).symm
  exact FluxPermCycle.one_artificial_cycleType G
    (fun _ q hq => sector_all_cycle_parity hB huniq p i q hq)
    f (a,b,s) ho u v huv hua hva σ hσ
    (fun x hx hxu => (primal_adj _ _ _).mpr (hedge x hx hxu))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

noncomputable def sectorInterior {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) : Finset Vertex :=
  (sectorWithoutCenter p i).filter (fun v => ∀ k : Fin 3, v≠terminal a b s k)

lemma sectorInterior_mem_iff {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (v : Vertex) :
    v∈sectorInterior p i ↔ v∈verts (p.part i) ∧ v≠(a,b,s) ∧ ∀ k, v≠terminal a b s k := by
  classical
  simp only [sectorInterior,sectorWithoutCenter,Finset.mem_filter,Finset.mem_erase]
  tauto

def sectorEnds (i : Fin 3) : Fin 2 → Fin 3 := ![i+1,i+2]

lemma sectorEnds_ne (i : Fin 3) (k : Fin 2) : i≠sectorEnds i k := by
  fin_cases i <;> fin_cases k <;> decide

lemma sectorEnds_injective (i : Fin 3) : Function.Injective (sectorEnds i) := by
  fin_cases i <;> decide

lemma sectorEnds_cover (i k : Fin 3) (h : i≠k) : ∃ j : Fin 2, sectorEnds i j=k := by
  fin_cases i <;> fin_cases k <;> simp_all <;> decide

noncomputable def nextInInterior {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    sectorInterior p i :=
  ⟨terminalNext a b s i (sectorEnds i j),(sectorInterior_mem_iff p i _).mpr
    ⟨actual_sector_terminal_next_mem p i (sectorEnds i j) (sectorEnds_ne i j),
     terminalNext_ne_center a b s i (sectorEnds i j) (sectorEnds_ne i j),
     terminalNext_ne_terminal a b s i (sectorEnds i j)⟩⟩

lemma nextInInterior_injective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Injective (nextInInterior p i) := by
  intro j k h
  by_contra hne
  exact terminalNext_inj_offdiag a b s i (sectorEnds i j) (sectorEnds i k)
    (sectorEnds_ne i j) (sectorEnds_ne i k) (fun h => hne (sectorEnds_injective i h))
    (congrArg Subtype.val h)

noncomputable def localSectorVertex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) → sectorWithoutCenter p i
  | Sum.inl v => ⟨v.val,Finset.mem_filter.mp v.property |>.1⟩
  | Sum.inr j => terminalInSector p i (sectorEnds i j) (sectorEnds_ne i j)

theorem localSectorVertex_bijective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Bijective (localSectorVertex p i) := by
  classical
  constructor
  · intro j k h
    rcases j with j|j <;> rcases k with k|k
    · have h' : j.val=k.val := congrArg (fun w : sectorWithoutCenter p i => w.val) h
      exact congrArg Sum.inl (Subtype.ext h')
    · exact False.elim ((sectorInterior_mem_iff p i j.val).mp j.property |>.2.2 _ (congrArg Subtype.val h))
    · exact False.elim ((sectorInterior_mem_iff p i k.val).mp k.property |>.2.2 _ (congrArg Subtype.val h.symm))
    · congr 1
      exact sectorEnds_injective i (terminal_injective a b s (congrArg Subtype.val h))
  · intro v
    by_cases h : ∃ k : Fin 3, v.val=terminal a b s k
    · obtain ⟨k,hk⟩ := h
      have hk' : i≠k := (actual_terminal_in_sector_iff p i k).mp
        (hk ▸ (Finset.mem_erase.mp v.property).2)
      obtain ⟨j,hj⟩ := sectorEnds_cover i k hk'
      refine ⟨Sum.inr j,Subtype.ext ?_⟩
      change terminal a b s (sectorEnds i j)=v.val
      rw [hj,hk]
    · have h' : v.val∈sectorInterior p i := Finset.mem_filter.mpr ⟨v.property,fun k e=>h ⟨k,e⟩⟩
      exact ⟨Sum.inl ⟨v.val,h'⟩,Subtype.ext rfl⟩

noncomputable def localSectorEquiv {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) ≃ sectorWithoutCenter p i :=
  Equiv.ofBijective _ (localSectorVertex_bijective p i)

abbrev ThreeSectorIndex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :=
  (Σ i : Fin 3, sectorInterior p i) ⊕ (Fin 3 ⊕ Unit)

noncomputable def globalSectorVertex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :
    ThreeSectorIndex p → verts H
  | Sum.inl ⟨i,v⟩ => ⟨v.val,(sector_vertex_cover p _).mpr
      ⟨i,((sectorInterior_mem_iff p i v.val).mp v.property).1⟩⟩
  | Sum.inr (Sum.inl k) => ⟨terminal a b s k,by
      obtain ⟨i,hik⟩ := exists_ne k
      exact (sector_vertex_cover p _).mpr ⟨i,(actual_terminal_in_sector_iff p i k).mpr hik⟩⟩
  | Sum.inr (Sum.inr _) => ⟨(a,b,s),(sector_vertex_cover p _).mpr ⟨0,actual_center_in_sector p 0⟩⟩

theorem globalSectorVertex_bijective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :
    Function.Bijective (globalSectorVertex p) := by
  classical
  have int_m (i : Fin 3) (v : sectorInterior p i) := (sectorInterior_mem_iff p i v.val).mp v.property
  constructor
  · intro x y he
    have e := congrArg Subtype.val he
    rcases x with ⟨i,u⟩|x <;> rcases y with ⟨j,v⟩|y
    · change u.val=v.val at e
      have hj := (int_m j v).1
      rw [←e] at hj
      have hij := sector_interior_unique p u.val (int_m i u).2.1 (int_m i u).2.2 i j (int_m i u).1 hj
      subst j
      have e' : u=v := Subtype.ext e
      subst v
      rfl
    · rcases y with k|_
      · exact False.elim ((int_m i u).2.2 k e)
      · exact False.elim ((int_m i u).2.1 e)
    · rcases x with k|_
      · exact False.elim ((int_m j v).2.2 k e.symm)
      · exact False.elim ((int_m j v).2.1 e.symm)
    · rcases x with k|x <;> rcases y with l|y
      · change terminal a b s k=terminal a b s l at e
        have hkl := terminal_injective a b s e
        subst l; rfl
      · exact False.elim (terminal_ne_center a b s k e)
      · exact False.elim (terminal_ne_center a b s l e.symm)
      · cases x; cases y; rfl
  · intro v
    by_cases h : v.val=(a,b,s)
    · exact ⟨Sum.inr (Sum.inr ()),Subtype.ext h.symm⟩
    by_cases h' : ∃ k : Fin 3, v.val=terminal a b s k
    · obtain ⟨k,hk⟩ := h'
      exact ⟨Sum.inr (Sum.inl k),Subtype.ext hk.symm⟩
    · obtain ⟨i,hi⟩ := (sector_vertex_cover p v.val).mp v.property
      have hm := (sectorInterior_mem_iff p i v.val).mpr ⟨hi,h,fun k e=>h' ⟨k,e⟩⟩
      exact ⟨Sum.inl ⟨i,⟨v.val,hm⟩⟩,Subtype.ext rfl⟩

noncomputable def globalSectorEquiv {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) : ThreeSectorIndex p ≃ verts H :=
  Equiv.ofBijective _ (globalSectorVertex_bijective p)


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section
/- Adapted signed permutation cycle identities from merged public catacondensed
proof da5a685f45c503ac9cbaecb17279c101bb1cbfee. This generalized determinant bound
allows arbitrary nonnegative real amplitudes and zero diagonal entries. -/
open Matrix Complex Finset
open Equiv
open scoped BigOperators
namespace Astra2.BenzenoidOneInterior.WeightedDet
lemma phase_power (n : ℕ) (hn : n % 4 = 2) :
    (Complex.I : ℂ)^n = -1 := by
  rw [show n=4*(n/4)+2 by omega, pow_add, pow_mul]
  simp [Complex.I_pow_four, Complex.I_sq]

lemma even_sign_power (n : ℕ) (hn : n % 4 = 2) :
    (-1 : ℂ)^n = 1 := by
  rw [show n=4*(n/4)+2 by omega, pow_add, pow_mul]
  norm_num

lemma sign_times_I (s : Multiset ℕ) (hs : ∀ n ∈ s, n%4=2) :
    (-1:ℂ)^(s.sum+s.card)*Complex.I^s.sum=1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    have hn := hs n (by simp)
    have hrest := ih (fun m hm => hs m (by simp [hm]))
    simp only [Multiset.sum_cons, Multiset.card_cons]
    rw [show n+s.sum+(s.card+1)=n+1+(s.sum+s.card) by omega,
      pow_add (-1:ℂ) (n+1) (s.sum+s.card),pow_succ (-1:ℂ) n,
      even_sign_power n hn,one_mul,pow_add Complex.I n s.sum,phase_power n hn]
    rw [show (-1:ℂ)*(-1)^(s.sum+s.card)*(-1*Complex.I^s.sum)=
      (-1)^(s.sum+s.card)*Complex.I^s.sum by ring,hrest]

lemma perm_sign_I {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Perm ι)
    (hs : ∀ n ∈ σ.cycleType, n%4=2) :
    (((Equiv.Perm.sign σ : ℤ) : ℂ)) * Complex.I ^ σ.support.card = 1 := by
  rw [← σ.sum_cycleType, Equiv.Perm.sign_of_cycleType]
  norm_num only [Units.val_pow_eq_pow_val, Int.cast_pow, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one]
  exact sign_times_I _ hs


noncomputable def weightedPhaseMatrix {ι : Type*} [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ) : Matrix ι ι ℂ := by
  classical
  exact fun i j => if i=j then (amp i j : ℂ)
    else if R i j then Complex.I*(amp i j:ℂ)*z i j else 0

noncomputable def signedTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (σ : Perm ι) :=
  (((Equiv.Perm.sign σ : ℤ):ℂ)) * ∏ i, M (σ i) i

theorem weighted_determinant_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ)
    (ha : ∀ i j, 0 ≤ amp i j)
    (hz : ∀ i j, R i j → ‖z i j‖=1)
    (hcyc : ∀ σ : Perm ι, (∀ i, σ i≠i→R (σ i) i) →
      ∀ n ∈ σ.cycleType, n%4=2) :
    ‖(weightedPhaseMatrix R amp z).det‖ ≤
      ‖(weightedPhaseMatrix R amp (fun _ _=>1)).det‖ := by
  classical
  let M := weightedPhaseMatrix R amp z
  let N := weightedPhaseMatrix R amp (fun _ _=>1)
  let w (σ : Perm ι) : ℝ :=
    if ∀ i, σ i≠i→R (σ i) i then ∏ i, amp (σ i) i else 0
  have hw (σ : Perm ι) : 0 ≤ w σ := by
    unfold w
    split
    · exact Finset.prod_nonneg fun i _ => ha _ _
    · norm_num
  have hnorm (σ : Perm ι) : ‖signedTerm M σ‖ = ‖signedTerm N σ‖ := by
    unfold signedTerm
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_prod, Complex.norm_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : σ i=i
    · simp [M,N,weightedPhaseMatrix,h]
    by_cases hr : R (σ i) i
    · simp [M,N,weightedPhaseMatrix,h,hr,Complex.norm_mul,hz _ _ hr]
    · simp [M,N,weightedPhaseMatrix,h,hr]
  have hzero (σ : Perm ι) : signedTerm N σ = (w σ:ℂ) := by
    by_cases H : ∀ i, σ i≠i→R (σ i) i
    · have hprod : (∏ i, N (σ i) i) =
          Complex.I^σ.support.card * ∏ i, (amp (σ i) i:ℂ) := by
        have hI : (∏ i : ι, if σ i=i then (1:ℂ) else Complex.I) =
            Complex.I^σ.support.card := by
          calc
            _ = ∏ i ∈ σ.support, (if σ i=i then (1:ℂ) else Complex.I) := by
              symm
              apply Finset.prod_subset (Finset.subset_univ _)
              intro i _ hi
              have he : σ i=i := by simpa [Equiv.Perm.mem_support] using hi
              simp [he]
            _ = _ := by
              rw [← Finset.prod_const]
              apply Finset.prod_congr rfl
              intro i hi
              have he : σ i≠i := Equiv.Perm.mem_support.mp hi
              simp [he]
        calc
          _ = ∏ i : ι, (if σ i=i then (1:ℂ) else Complex.I) * (amp (σ i) i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i hi
            by_cases h : σ i=i
            · simp [N,weightedPhaseMatrix,h]
            · simp [N,weightedPhaseMatrix,h,H i h]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I σ (hcyc σ H),one_mul]
      rw [show w σ = ∏ i, amp (σ i) i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→R (σ i) i := fun e => hr (e i hi)
      have e : N (σ i) i=0 := by simp [N,weightedPhaseMatrix,hi,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  rw [show (weightedPhaseMatrix R amp z)=M by rfl,
      show (weightedPhaseMatrix R amp (fun _ _=>1))=N by rfl]
  rw [Matrix.det_apply', Matrix.det_apply']
  change ‖∑ σ, signedTerm M σ‖ ≤ ‖∑ σ, signedTerm N σ‖
  calc
    _ ≤ ∑ σ, ‖signedTerm M σ‖ := norm_sum_le _ _
    _ = ∑ σ, w σ := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [hnorm,hzero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw σ)]
    _ = _ := by
      simp_rw [hzero]
      rw [← Complex.ofReal_sum,Complex.norm_real]
      exact (Real.norm_of_nonneg (Finset.sum_nonneg fun σ _=>hw σ)).symm

end Astra2.BenzenoidOneInterior.WeightedDet

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

lemma physical_edge_symm {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : IsEdge H v u := by
  obtain ⟨h1,h2,h3⟩ := h
  exact ⟨h1.symm,by simpa [Finset.inter_comm] using h2,by simpa [Finset.inter_comm] using h3⟩

lemma physical_edge_opposite {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) :
    u.2.2≠v.2.2 := by
  rcases u with ⟨a,b,t⟩
  have hl : lace (a,b,t) v := ⟨h.1,h.2.1⟩
  cases t
  · rcases (lace_down a b v).mp hl with rfl|rfl|rfl <;> simp
  · rcases (lace_up a b v).mp hl with rfl|rfl|rfl <;> simp

lemma next_color (a b : ℤ) (s : Bool) (i : Fin 3) (j : Fin 2) :
    (terminalNext a b s i (sectorEnds i j)).2.2=s := by
  fin_cases i <;> fin_cases j <;> cases s <;> rfl

noncomputable def phaseZ (θ : Vertex → Vertex → ℝ) (u v : Vertex) : ℂ :=
  Complex.exp (Complex.I*(θ u v : ℂ))

lemma phaseZ_norm (θ : Vertex → Vertex → ℝ) (u v : Vertex) : ‖phaseZ θ u v‖=1 := by
  simp [phaseZ,Complex.norm_exp,Complex.mul_re]

lemma phaseZ_star (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v)
    (u v : Vertex) : star (phaseZ θ u v)=phaseZ θ v u := by
  rw [phaseZ,phaseZ,Complex.star_def,←Complex.exp_conj,hθ]
  congr 1
  simp [Complex.conj_I]

noncomputable def physicalAdj {ι : Type*} (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) : Matrix ι ι ℂ := by
  classical
  exact fun i j=>if IsEdge H (f i) (f j) then phaseZ θ (f i) (f j) else 0

lemma physicalAdj_hermitian {ι : Type*} (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (f : ι → Vertex) :
    (physicalAdj H θ f).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply,physicalAdj]
  by_cases h : IsEdge H (f i) (f j)
  · rw [if_pos h,if_pos (physical_edge_symm h),phaseZ_star θ hθ]
  · have hh : ¬ IsEdge H (f j) (f i) := fun he=>h (physical_edge_symm he)
    rw [if_neg h,if_neg hh,star_zero]

lemma physicalAdj_same_color {ι : Type*} (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) (i j : ι)
    (hc : (f i).2.2=(f j).2.2) : physicalAdj H θ f i j=0 := by
  classical
  exact if_neg (fun h=>physical_edge_opposite h hc)

noncomputable def physicalShift {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) (t : ℝ) : Matrix ι ι ℂ :=
  1+(Complex.I*(t:ℂ)) • physicalAdj H θ f

lemma physicalShift_weighted {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) (t : ℝ) :
    physicalShift H θ f t = WeightedDet.weightedPhaseMatrix (fun i j=>IsEdge H (f i) (f j))
      (fun i j=>if i=j then 1 else t) (fun i j=>phaseZ θ (f i) (f j)) := by
  classical
  ext i j
  by_cases h : i=j
  · subst j
    simp [physicalShift,physicalAdj,WeightedDet.weightedPhaseMatrix,IsEdge,Matrix.one_apply,
      Matrix.add_apply,Matrix.smul_apply]
  · by_cases he : IsEdge H (f i) (f j)
    · simp [physicalShift,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply]
    · simp [physicalShift,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply]

noncomputable def zeroSpokePhase (θ : Vertex → Vertex → ℝ) (o : Vertex) :
    Vertex → Vertex → ℝ := fun u v=>θ u v-θ u o+θ v o

lemma zeroSpokePhase_antisymm (θ : Vertex → Vertex → ℝ) (o : Vertex)
    (hθ : ∀ u v,θ v u = -θ u v) : ∀ u v,zeroSpokePhase θ o v u = -zeroSpokePhase θ o u v := by
  intro u v
  unfold zeroSpokePhase
  rw [hθ u v]
  ring

lemma zeroSpokePhase_spoke (θ : Vertex → Vertex → ℝ) (o v : Vertex)
    (hθ : ∀ u v,θ v u = -θ u v) : zeroSpokePhase θ o o v=0 := by
  have h0 : θ o o=0 := by linarith only [hθ o o]
  unfold zeroSpokePhase
  rw [hθ o v,h0]
  ring

lemma phaseZ_gauge (θ : Vertex → Vertex → ℝ) (o u v : Vertex) :
    phaseZ (zeroSpokePhase θ o) u v=
      (phaseZ θ u o)⁻¹ * phaseZ θ u v * phaseZ θ v o := by
  unfold phaseZ zeroSpokePhase
  push_cast
  rw [show Complex.I*((θ u v : ℂ)-(θ u o : ℂ)+(θ v o : ℂ)) =
    -(Complex.I*(θ u o : ℂ)) + Complex.I*(θ u v : ℂ) + Complex.I*(θ v o : ℂ) by ring,
    Complex.exp_add,Complex.exp_add,Complex.exp_neg]

theorem physicalShift_gauge_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (o : Vertex) (f : ι → Vertex) (t : ℝ) :
    (physicalShift H (zeroSpokePhase θ o) f t).det=(physicalShift H θ f t).det := by
  classical
  let d : ι → ℂ := fun i=>phaseZ θ (f i) o
  have hd (i : ι) : d i≠0 := Complex.exp_ne_zero _
  have he : physicalShift H (zeroSpokePhase θ o) f t =
      Matrix.diagonal (fun i=>(d i)⁻¹)*physicalShift H θ f t*Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases h : i=j
    · subst j
      simp [physicalShift,physicalAdj,IsEdge,Matrix.one_apply,Matrix.add_apply,
        Matrix.smul_apply,hd]
    · by_cases hr : IsEdge H (f i) (f j)
      · simp [physicalShift,physicalAdj,Matrix.one_apply,Matrix.add_apply,
          Matrix.smul_apply,h,hr,phaseZ_gauge,d]
        ring
      · simp [physicalShift,physicalAdj,Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply,h,hr]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [show (∏ i,(d i)⁻¹)*(physicalShift H θ f t).det*(∏ i,d i)=
      (∏ i,(d i)⁻¹)*(∏ i,d i)*(physicalShift H θ f t).det by ring,
    ←Finset.prod_mul_distrib]
  simp [hd]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- The up triangle is (a,b,true); orientation names its three possible
adjacent down triangles. Root order: upper tip, lower tip, shared x, shared y. -/
def pairLower (a b : ℤ) (o : Fin 3) : Vertex :=
  ![(a,b,false),(a,b-1,false),(a-1,b,false)] o

def pairRoot (a b : ℤ) (o : Fin 3) : Fin 4 → Cell :=
  ![![(a,b),(a+1,b+1),(a+1,b),(a,b+1)],
    ![(a,b+1),(a+1,b-1),(a,b),(a+1,b)],
    ![(a+1,b),(a-1,b+1),(a,b),(a,b+1)]] o

/-- Terminal order: A1,A2,B1,B2, respectively the two spokes of each center. -/
def pairPort (a b : ℤ) (o : Fin 3) : Fin 4 → Vertex :=
  ![![(a,b-1,false),(a-1,b,false),(a+1,b,true),(a,b+1,true)],
    ![(a-1,b,false),(a,b,false),(a,b-1,true),(a+1,b-1,true)],
    ![(a,b-1,false),(a,b,false),(a-1,b,true),(a-1,b+1,true)]] o

def pairEnds (i : Fin 4) : Fin 2 → Fin 4 :=
  ![![0,1],![2,3],![0,2],![1,3]] i

def pairCenter (a b : ℤ) (o : Fin 3) (j : Fin 2) : Vertex :=
  ![(a,b,true),pairLower a b o] j

def pairGlobalVertex (a b : ℤ) (o : Fin 3) : Fin 4 ⊕ Fin 2 → Vertex :=
  Sum.elim (pairPort a b o) (pairCenter a b o)

lemma pairRoot_image (a b : ℤ) (o : Fin 3) :
    Finset.univ.image (pairRoot a b o) = cellsOf (a,b,true)∪cellsOf (pairLower a b o) := by
  ext c
  obtain ⟨i,j⟩ := c
  fin_cases o <;>
    simp [pairRoot,pairLower,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma pairRoot_injective (a b : ℤ) (o : Fin 3) : Function.Injective (pairRoot a b o) := by
  intro i j h
  fin_cases o <;> fin_cases i <;> fin_cases j <;> simp_all [pairRoot,Prod.mk.injEq] <;> omega

lemma pairRoot_adj (a b : ℤ) (o : Fin 3) (i j : Fin 4) :
    cellGraph.Adj (pairRoot a b o i) (pairRoot a b o j) ↔
      i≠j ∧ ¬(i=0 ∧ j=1) ∧ ¬(i=1 ∧ j=0) := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;>
    simp [pairRoot,grid_neighbors,Prod.mk.injEq] <;> omega

lemma pairGlobalVertex_injective (a b : ℤ) (o : Fin 3) :
    Function.Injective (pairGlobalVertex a b o) := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j <;> fin_cases o <;> fin_cases i <;> fin_cases j <;>
    simp_all [pairGlobalVertex,pairPort,pairCenter,pairLower,Prod.mk.injEq] <;> omega

lemma pairPort_color (a b : ℤ) (o : Fin 3) (i : Fin 4) :
    (pairPort a b o i).2.2 = decide (2≤ i.val) := by
  fin_cases o <;> fin_cases i <;> rfl

lemma pairEnds_injective (i : Fin 4) : Function.Injective (pairEnds i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [pairEnds]

lemma pairPort_root_iff (a b : ℤ) (o : Fin 3) (i j : Fin 4) :
    pairRoot a b o i∈cellsOf (pairPort a b o j) ↔ j∈Finset.univ.image (pairEnds i) := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;>
    simp [pairRoot,pairPort,pairEnds,cellsOf,Prod.mk.injEq,Fin.exists_fin_succ] <;> omega

lemma pairCenter_root_iff (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) :
    pairRoot a b o i∈cellsOf (pairCenter a b o j) ↔
      (i=0 ∧ j=0) ∨ (i=1 ∧ j=1) ∨ i=2 ∨ i=3 := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;>
    simp [pairRoot,pairCenter,pairLower,cellsOf,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
/-- All shared actual vertices of the four-cell core are precisely among
the four physical terminals and the two adjacent interior centers. -/
theorem pair_root_shared_vertex_page0 (a b : ℤ) (i j : Fin 4) (hij : i≠j)
    (w : Vertex) (hi : pairRoot a b 0 i∈cellsOf w)
    (hj : pairRoot a b 0 j∈cellsOf w) :
    ∃ k : Fin 4 ⊕ Fin 2, w=pairGlobalVertex a b 0 k := by
  obtain ⟨x,y,t⟩ := w
  rw [Sum.exists]
  fin_cases i <;> fin_cases j <;> cases t <;>
    simp_all [pairRoot,pairGlobalVertex,pairPort,pairCenter,pairLower,cellsOf,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
/-- All shared actual vertices of the four-cell core are precisely among
the four physical terminals and the two adjacent interior centers. -/
theorem pair_root_shared_vertex_page1 (a b : ℤ) (i j : Fin 4) (hij : i≠j)
    (w : Vertex) (hi : pairRoot a b 1 i∈cellsOf w)
    (hj : pairRoot a b 1 j∈cellsOf w) :
    ∃ k : Fin 4 ⊕ Fin 2, w=pairGlobalVertex a b 1 k := by
  obtain ⟨x,y,t⟩ := w
  rw [Sum.exists]
  fin_cases i <;> fin_cases j <;> cases t <;>
    simp_all [pairRoot,pairGlobalVertex,pairPort,pairCenter,pairLower,cellsOf,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
/-- All shared actual vertices of the four-cell core are precisely among
the four physical terminals and the two adjacent interior centers. -/
theorem pair_root_shared_vertex_page2 (a b : ℤ) (i j : Fin 4) (hij : i≠j)
    (w : Vertex) (hi : pairRoot a b 2 i∈cellsOf w)
    (hj : pairRoot a b 2 j∈cellsOf w) :
    ∃ k : Fin 4 ⊕ Fin 2, w=pairGlobalVertex a b 2 k := by
  obtain ⟨x,y,t⟩ := w
  rw [Sum.exists]
  fin_cases i <;> fin_cases j <;> cases t <;>
    simp_all [pairRoot,pairGlobalVertex,pairPort,pairCenter,pairLower,cellsOf,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- The arbitrary-size physical two-adjacent-interior geometry is a genuine
    diamond core followed by successive single-edge grafts. -/
theorem two_adjacent_graft_order (H : Finset Cell) (u v : Vertex)
    (hB : IsBenzenoid H)
    (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (huv : lace u v)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=u ∨ w=v) :
    GraftedCells ((cellsOf u ∪ cellsOf v)) H := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases h : H=(cellsOf u ∪ cellsOf v)
    · rw [h]; exact GraftedCells.base
    · have hproper : ∃ w∈H, w∉(cellsOf u ∪ cellsOf v) := by
        by_contra hn
        push_neg at hn
        exact h (Finset.Subset.antisymm hn (Finset.union_subset hu hv))
      obtain ⟨r,hr,hdeg⟩ := two_adjacent_physical_leaf H hB u v hu hv huv huniq hproper
      let S := H.erase r.val
      have hBS : IsBenzenoid S := benzenoid_erase_dual_leaf H hB r hdeg
      have hs : S⊂H := Finset.erase_ssubset r.property
      have htriS : (cellsOf u ∪ cellsOf v)⊆S := by
        intro w hw
        apply Finset.mem_erase.mpr
        exact ⟨fun e => hr (e ▸ hw),(Finset.union_subset hu hv) hw⟩
      have huniqS (w : Vertex) (hw : cellsOf w⊆S) : w=u ∨ w=v :=
        huniq w (fun x hx => Finset.mem_of_mem_erase (hw hx))
      have below := ih S hs hBS (Finset.subset_union_left.trans htriS) (Finset.subset_union_right.trans htriS) huniqS
      have hnew : r.val∉S := by simp [S]
      obtain ⟨n,hn,hnuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      have hvS : n.val∈S := Finset.mem_erase.mpr
        ⟨fun e => hn.ne (Subtype.ext e.symm),n.property⟩
      have hneighbor : ∃! d : Cell, d∈S ∧ cellGraph.Adj r.val d := by
        refine ⟨n.val,⟨hvS,hn⟩,?_⟩
        rintro d ⟨hd,hud⟩
        let d' : ↑(H:Set Cell) := ⟨d,Finset.mem_of_mem_erase hd⟩
        have h : (cellGraph.induce (H:Set Cell)).Adj r d' := hud
        exact congrArg Subtype.val (hnuniq d' h)
      have out := GraftedCells.add _ _ below hnew hneighbor
      simpa only [S,Finset.insert_erase r.property] using out


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Actual core intersection guarantee, assembled from the three separately
verified finite coordinate charts. -/
theorem pair_root_shared_vertex (a b : ℤ) (o : Fin 3) (i j : Fin 4) (hij : i≠j)
    (w : Vertex) (hi : pairRoot a b o i∈cellsOf w)
    (hj : pairRoot a b o j∈cellsOf w) :
    ∃ k : Fin 4 ⊕ Fin 2, w=pairGlobalVertex a b o k := by
  fin_cases o
  · exact pair_root_shared_vertex_page0 a b i j hij w hi hj
  · exact pair_root_shared_vertex_page1 a b i j hij w hi hj
  · exact pair_root_shared_vertex_page2 a b i j hij w hi hj

lemma pair_port_other_sector (i j : Fin 4) :
    ∃ k : Fin 4, k≠i ∧ j∈Finset.univ.image (pairEnds k) := by
  fin_cases i <;> fin_cases j <;> decide

lemma pair_center_other_sector (i : Fin 4) (j : Fin 2) :
    ∃ k : Fin 4, k≠i ∧ ((k=0 ∧ j=0) ∨ (k=1 ∧ j=1) ∨ k=2 ∨ k=3) := by
  fin_cases i <;> fin_cases j <;> decide

lemma pair_global_other_root (a b : ℤ) (o : Fin 3) (i : Fin 4) (k : Fin 4 ⊕ Fin 2) :
    ∃ j : Fin 4, j≠i ∧ pairRoot a b o j∈cellsOf (pairGlobalVertex a b o k) := by
  rcases k with k|k
  · obtain ⟨j,hji,hj⟩ := pair_port_other_sector i k
    exact ⟨j,hji,(pairPort_root_iff a b o j k).mpr hj⟩
  · obtain ⟨j,hji,hj⟩ := pair_center_other_sector i k
    exact ⟨j,hji,(pairCenter_root_iff a b o j k).mpr hj⟩

theorem pair_global_vertex_sector_iff {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (k : Fin 4 ⊕ Fin 2) :
    pairGlobalVertex a b o k∈verts (p.part i) ↔
      pairRoot a b o i∈cellsOf (pairGlobalVertex a b o k) := by
  obtain ⟨j,hji,hj⟩ := pair_global_other_root a b o i k
  have H : pairGlobalVertex a b o k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,sector_core_mem_general p j,hj⟩
  constructor
  · intro h
    have e : pairGlobalVertex a b o k∈verts (p.part i)∩verts (p.part j) :=
      Finset.mem_inter.mpr ⟨h,H⟩
    rw [sector_vertices_inter_general p i j hji.symm] at e
    exact (corner_iff _ _).mp (Finset.mem_inter.mp e).1
  · intro h
    exact (vert_iff _ _).mpr ⟨_,sector_core_mem_general p i,h⟩

theorem pair_sector_interior_unique {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (w : Vertex)
    (hw : ∀ k, w≠pairGlobalVertex a b o k)
    (i j : Fin 4) (hi : w∈verts (p.part i)) (hj : w∈verts (p.part j)) : i=j := by
  by_contra hn
  have H : w∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [sector_vertices_inter_general p i j hn] at H
  obtain ⟨k,hk⟩ := pair_root_shared_vertex a b o i j hn w
    ((corner_iff _ _).mp (Finset.mem_inter.mp H).1) ((corner_iff _ _).mp (Finset.mem_inter.mp H).2)
  exact hw k hk

theorem pair_partition {a b : ℤ} {o : Fin 3} (H : Finset Cell) (hB : IsBenzenoid H)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (huv : lace (a,b,true) (pairLower a b o))
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,true) ∨ w=pairLower a b o) :
    Nonempty (SectorPartitionGeneral (pairRoot a b o) H) := by
  have h := two_adjacent_graft_order H (a,b,true) (pairLower a b o) hB hu hv huv huniq
  rw [←pairRoot_image] at h
  exact sector_partition_of_graft_general _ (pairRoot_injective _ _ _) H h

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Unique inward neighbor of a terminal in its actual root sector. -/
def pairNext (a b : ℤ) (o : Fin 3) : Fin 4 → Fin 2 → Vertex :=
  ![![![(a,b-1,true), (a-1,b,true)], ![(a+1,b,false), (a,b+1,false)], ![(a+1,b-1,true), (a+1,b-1,false)], ![(a-1,b+1,true), (a-1,b+1,false)]],
    ![![(a-1,b+1,true), (a,b+1,true)], ![(a,b-2,false), (a+1,b-2,false)], ![(a-1,b,true), (a-1,b-1,false)], ![(a+1,b,true), (a+1,b-1,false)]],
    ![![(a+1,b-1,true), (a+1,b,true)], ![(a-2,b,false), (a-2,b+1,false)], ![(a,b-1,true), (a-1,b-1,false)], ![(a,b+1,true), (a-1,b+1,false)]]] o

def pairPortCenterIndex (j : Fin 4) : Fin 2 := ![0,0,1,1] j

lemma pairPortCenterIndex_color (a b : ℤ) (o : Fin 3) (i : Fin 4) :
    (pairCenter a b o (pairPortCenterIndex i)).2.2 ≠ (pairPort a b o i).2.2 := by
  fin_cases o <;> fin_cases i <;> simp [pairPortCenterIndex,pairCenter,pairLower,pairPort]

lemma pairNext_root_mem (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) :
    pairRoot a b o i∈cellsOf (pairNext a b o i j) := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;> simp [pairNext,pairRoot,cellsOf,Prod.mk.injEq] <;> omega

lemma pairNext_injective (a b : ℤ) (o : Fin 3) (i : Fin 4) :
    Function.Injective (pairNext a b o i) := by
  intro j k h
  fin_cases o <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [pairNext,Prod.mk.injEq] <;> omega

lemma pairNext_not_global (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) (k : Fin 4 ⊕ Fin 2) :
    pairNext a b o i j ≠ pairGlobalVertex a b o k := by
  rcases k with k|k <;> fin_cases o <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [pairNext,pairGlobalVertex,pairPort,pairCenter,pairLower,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

def pairGlobalSet (a b : ℤ) (o : Fin 3) : Finset Vertex :=
  Finset.univ.image (pairGlobalVertex a b o)

def pairInterior {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) : Finset Vertex :=
  verts (p.part i) \ pairGlobalSet a b o

lemma pairInterior_iff {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (w : Vertex) :
    w∈pairInterior p i ↔ w∈verts (p.part i) ∧ ∀ k, w≠pairGlobalVertex a b o k := by
  simp only [pairInterior,pairGlobalSet,Finset.mem_sdiff,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h,fun k e=>hn ⟨k,e.symm⟩⟩
  · rintro ⟨h,hn⟩
    exact ⟨h,fun ⟨k,e⟩=>hn k e.symm⟩

def pairNextInside {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) : pairInterior p i :=
  ⟨pairNext a b o i j, (pairInterior_iff p i _).mpr
    ⟨(vert_iff _ _).mpr ⟨_,sector_core_mem_general p i,pairNext_root_mem a b o i j⟩,
      pairNext_not_global a b o i j⟩⟩

lemma pairNextInside_injective {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) :
    Function.Injective (pairNextInside p i) := by
  intro j k h
  exact pairNext_injective a b o i (congrArg Subtype.val h)

def pairLocalEmbedding {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) :
    (pairInterior p i ⊕ Fin 2) ↪ Vertex where
  toFun := Sum.elim Subtype.val (fun j=>pairPort a b o (pairEnds i j))
  inj' := by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (((pairInterior_iff p i x.val).mp x.property).2 (.inl (pairEnds i y)) h)
    · exact False.elim (((pairInterior_iff p i y.val).mp y.property).2 (.inl (pairEnds i x)) h.symm)
    · exact congrArg Sum.inr ((pairEnds_injective i) (Sum.inl.inj ((pairGlobalVertex_injective a b o)
        (show pairGlobalVertex a b o (.inl (pairEnds i x)) =
          pairGlobalVertex a b o (.inl (pairEnds i y)) from h))))

lemma pairLocalEmbedding_inl {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (u : pairInterior p i) :
    pairLocalEmbedding p i (.inl u)=u.val := rfl
lemma pairLocalEmbedding_inr {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) :
    pairLocalEmbedding p i (.inr j)=pairPort a b o (pairEnds i j) := rfl

lemma pairLocalEmbedding_no_center {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (u : pairInterior p i ⊕ Fin 2) (j : Fin 2) :
    pairLocalEmbedding p i u≠pairCenter a b o j := by
  cases u with
  | inl u => exact ((pairInterior_iff p i u.val).mp u.property).2 (.inr j)
  | inr k =>
    intro h
    have H := pairGlobalVertex_injective a b o (show pairGlobalVertex a b o (.inl (pairEnds i k)) =
      pairGlobalVertex a b o (.inr j) from h)
    contradiction

/-- No sector contains a complete triple: any actual original triple is one
of the two centers, whose three root cells lie in different sectors. -/
theorem pair_actual_sector_no_triple {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (i : Fin 4) :
    ∀ w∈verts (p.part i), (cellsOf w∩p.part i).card≤2 := by
  intro w hw
  by_contra hn
  have hc := Finset.card_le_card (Finset.inter_subset_left : cellsOf w∩p.part i⊆cellsOf w)
  rw [cells_card] at hc
  have hcard : (cellsOf w∩p.part i).card=3 := by omega
  have hsub : cellsOf w⊆p.part i := by
    apply Finset.inter_eq_left.mp
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    rw [hcard,cells_card]
  have h := huniq w (fun c hc => (p.cover c).mpr ⟨i,hsub hc⟩)
  obtain ⟨j,hj⟩ : ∃ j : Fin 2,w=pairCenter a b o j := h.elim (fun h=>⟨0,h⟩) (fun h=>⟨1,h⟩)
  obtain ⟨k,hki,hk⟩ := pair_global_other_root a b o i (.inr j)
  have he : pairRoot a b o k∈cellsOf w := hj.symm ▸ hk
  exact Finset.disjoint_left.mp (p.disj i k hki.symm) (hsub he) (sector_core_mem_general p k)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- In a single physical root cell a port has exactly its corresponding
center edge and one inward edge. -/
theorem pair_root_port_edges (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) (w : Vertex) :
    IsEdge {pairRoot a b o i} (pairPort a b o (pairEnds i j)) w ↔
      w=pairCenter a b o (pairPortCenterIndex (pairEnds i j)) ∨ w=pairNext a b o i j := by
  obtain ⟨x,y,t⟩ := w
  fin_cases o <;> fin_cases i <;> fin_cases j <;> cases t <;>
    simp [edge_singleton_lace_iff,lace_up,lace_down,pairRoot,pairPort,pairEnds,pairCenter,
      pairLower,pairNext,pairPortCenterIndex,cellsOf,Prod.mk.injEq] <;> omega

/-- All four external terminals are mutually nonadjacent in the genuine
honeycomb lattice. In particular no terminal-to-terminal edge is lost from
the physical Schur decomposition. -/
theorem pair_ports_no_lace (a b : ℤ) (o : Fin 3) (i j : Fin 4) :
    ¬ lace (pairPort a b o i) (pairPort a b o j) := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;>
    simp [pairPort,lace_up,lace_down,Prod.mk.injEq] <;> omega

/-- Each of the two physical centers has its two terminal neighbors and
the other center, and there are no other lattice neighbors. -/
theorem pair_center_lace (a b : ℤ) (o : Fin 3) (j : Fin 2) (w : Vertex) :
    lace (pairCenter a b o j) w ↔
      w=pairCenter a b o (1-j) ∨ ∃ k : Fin 4, pairPortCenterIndex k=j ∧ w=pairPort a b o k := by
  obtain ⟨x,y,t⟩ := w
  fin_cases o <;> fin_cases j <;> cases t <;>
    simp [pairCenter,pairLower,pairPort,pairPortCenterIndex,lace_up,lace_down,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma edge_left_vertex {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : u∈verts H := by
  obtain ⟨_,_,⟨c,hc,hH⟩⟩ := h
  exact (vert_iff _ _).mpr ⟨c,hH,(Finset.mem_inter.mp hc).1⟩

lemma edge_right_vertex {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : v∈verts H := by
  obtain ⟨_,_,⟨c,hc,hH⟩⟩ := h
  exact (vert_iff _ _).mpr ⟨c,hH,(Finset.mem_inter.mp hc).2⟩

theorem internal_edge_iff_sector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) (v : Vertex) :
    IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (sector_edge_cover p _ _).mp h
    obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
    have e := sector_interior_unique p u.val hcenter hterm i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (sector_edge_cover p _ _).mpr ⟨i,h⟩

theorem sector_internal_terminal_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2)
    (u : sectorInterior p i) :
    IsEdge H (terminal a b s (sectorEnds i j)) u.val ↔ u=nextInInterior p i j := by
  have hs : IsEdge H (terminal a b s (sectorEnds i j)) u.val ↔
      IsEdge (p.part i) (terminal a b s (sectorEnds i j)) u.val := by
    constructor
    · intro h
      obtain ⟨k,hk⟩ := (sector_edge_cover p _ _).mp h
      obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
      have e := sector_interior_unique p u.val hcenter hterm i k hi (edge_right_vertex hk)
      exact e ▸ hk
    · intro h
      exact (sector_edge_cover p _ _).mpr ⟨i,h⟩
  rw [hs,actual_sector_terminal_neigh p i (sectorEnds i j) (sectorEnds_ne i j)]
  have hn := ((sectorInterior_mem_iff p i u.val).mp u.property).2.1
  simp only [hn,false_or]
  refine ⟨?_,?_⟩
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg (fun w : sectorInterior p i=>w.val) h

theorem sector_internal_missing_terminal_noedge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) :
    ¬ IsEdge H (terminal a b s i) u.val := by
  intro h
  obtain ⟨j,hj⟩ := (sector_edge_cover p _ _).mp h
  obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
  have e := sector_interior_unique p u.val hcenter hterm i j hi (edge_right_vertex hj)
  subst j
  exact (actual_terminal_in_sector_iff p i i).mp (edge_left_vertex hj) rfl

theorem sector_internal_not_center_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) :
    ¬ IsEdge H (a,b,s) u.val := by
  intro h
  obtain ⟨k,hk⟩ := (actual_center_neighbors p u.val).mp h
  exact ((sectorInterior_mem_iff p i u.val).mp u.property).2.2 k hk

theorem sector_internal_cross_noedge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i j : Fin 3) (hne : i≠j)
    (u : sectorInterior p i) (v : sectorInterior p j) : ¬ IsEdge H u.val v.val := by
  obtain ⟨hi,huc,hut⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
  obtain ⟨hj,hvc,hvt⟩ := (sectorInterior_mem_iff p j v.val).mp v.property
  exact no_cross_sector_internal_edge p u.val v.val huc hut hvc hvt i j hne hi hj


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

theorem pair_actual_sector_port_edges {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) (v : Vertex) :
    IsEdge (p.part i) (pairPort a b o (pairEnds i j)) v ↔
      v=pairCenter a b o (pairPortCenterIndex (pairEnds i j)) ∨ v=pairNext a b o i j := by
  obtain ⟨k,hki,hk⟩ := pair_global_other_root a b o i (.inl (pairEnds i j))
  have H : pairPort a b o (pairEnds i j)∈verts (p.part k) :=
    (pair_global_vertex_sector_iff p k (.inl (pairEnds i j))).mpr hk
  rw [sector_shared_vertex_edge_iff_general p i k hki.symm _ _ H]
  exact pair_root_port_edges a b o i j v

theorem pair_local_internal_port_edge {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) (u : pairInterior p i) :
    IsEdge (p.part i) (pairPort a b o (pairEnds i j)) u.val ↔ u=pairNextInside p i j := by
  rw [pair_actual_sector_port_edges p i j]
  have H := ((pairInterior_iff p i u.val).mp u.property).2 (.inr (pairPortCenterIndex (pairEnds i j)))
  simp only [pairGlobalVertex,Sum.elim_inr] at H
  simp only [H,false_or]
  exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩

lemma pair_lace_centers (a b : ℤ) (o : Fin 3) :
    lace (pairCenter a b o 0) (pairCenter a b o 1) := by
  fin_cases o <;> simp [pairCenter,pairLower,lace_up]

lemma pair_center_edge_in_cross {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=2 ∨ i=3) :
    IsEdge (p.part i) (pairCenter a b o 0) (pairCenter a b o 1) := by
  have H0 : pairRoot a b o i∈cellsOf (pairCenter a b o 0) :=
    (pairCenter_root_iff a b o i 0).mpr (by tauto)
  have H1 : pairRoot a b o i∈cellsOf (pairCenter a b o 1) :=
    (pairCenter_root_iff a b o i 1).mpr (by tauto)
  exact ⟨(pair_lace_centers a b o).1,(pair_lace_centers a b o).2,
    ⟨_,Finset.mem_inter.mpr ⟨H0,H1⟩,sector_core_mem_general p i⟩⟩

lemma pair_root_sub_H {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) :
    Finset.univ.image (pairRoot a b o)⊆H := by
  intro c hc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
  exact (p.cover _).mpr ⟨i,sector_core_mem_general p i⟩

theorem pair_actual_center_edges {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (j : Fin 2) (v : Vertex) :
    IsEdge H (pairCenter a b o j) v ↔
      v=pairCenter a b o (1-j) ∨ ∃ k : Fin 4, pairPortCenterIndex k=j ∧ v=pairPort a b o k := by
  have hs : cellsOf (pairCenter a b o j)⊆H := by
    have H := pair_root_sub_H p
    rw [pairRoot_image] at H
    fin_cases j
    · exact Finset.subset_union_left.trans H
    · exact Finset.subset_union_right.trans H
  rw [←pair_center_lace a b o j v]
  constructor
  · intro h
    exact ⟨h.1,h.2.1⟩
  · intro h
    obtain ⟨c,hc⟩ : (cellsOf (pairCenter a b o j)∩cellsOf v).Nonempty :=
      Finset.card_pos.mp (by rw [h.2];decide)
    exact ⟨h.1,h.2,⟨c,hc,hs (Finset.mem_inter.mp hc).1⟩⟩

theorem pair_internal_edge_iff {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (u : pairInterior p i)
    (v : Vertex) : IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (sector_edge_cover_general p _ _).mp h
    obtain ⟨hi,hnot⟩ := (pairInterior_iff p i u.val).mp u.property
    have e := pair_sector_interior_unique p u.val hnot i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (sector_edge_cover_general p _ _).mpr ⟨i,h⟩

lemma pair_internal_port_missing {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i k : Fin 4)
    (hk : k∉Finset.univ.image (pairEnds i)) (u : pairInterior p i) :
    ¬ IsEdge H (pairPort a b o k) u.val := by
  intro h
  have he := (pair_internal_edge_iff p i u _).mp (physical_edge_symm h)
  have hv := (pair_global_vertex_sector_iff p i (.inl k)).mp (edge_right_vertex he)
  exact hk ((pairPort_root_iff a b o i k).mp hv)

lemma pair_internal_center_noedge {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (u : pairInterior p i)
    (j : Fin 2) : ¬ IsEdge H (pairCenter a b o j) u.val := by
  intro h
  have hnot := ((pairInterior_iff p i u.val).mp u.property).2
  rcases (pair_actual_center_edges p j _).mp h with he|⟨k,hk,hv⟩
  · exact hnot (.inr (1-j)) he
  · exact hnot (.inl k) hv

lemma pair_internal_cross_noedge {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i j : Fin 4)
    (hij : i≠j) (u : pairInterior p i) (v : pairInterior p j) : ¬ IsEdge H u.val v.val := by
  intro h
  have he := (pair_internal_edge_iff p i u _).mp h
  obtain ⟨hj,hnot⟩ := (pairInterior_iff p j v.val).mp v.property
  exact hij ((pair_sector_interior_unique p v.val hnot j i hj (edge_right_vertex he)).symm)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- For any finite rooted cell partition with only root-to-root cross edges,
peel whichever entire graft branches are desired, retaining each root. -/
theorem peel_partition_to_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (hB : IsBenzenoid H)
    (T : Finset ι) :
    IsBenzenoid (Finset.univ.biUnion fun i => if i∈T then {core i} else p.part i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h : (Finset.univ.biUnion fun i=>p.part i)=H := by
      ext c
      simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,p.cover]
    simp only [Finset.notMem_empty,if_false,h]
    exact hB
  | insert j T hj ih =>
    let F (i : ι) := if i∈T then {core i} else p.part i
    let R := (Finset.univ.erase j).biUnion F
    have sub (i : ι) : F i⊆p.part i := by
      unfold F
      split
      · simp only [Finset.singleton_subset_iff]
        exact core_subset_of_grafted (p.graft i) (by simp)
      · exact Finset.Subset.rfl
    have hd : Disjoint (p.part j) R := by
      apply Finset.disjoint_left.mpr
      intro c hc hR
      obtain ⟨i,hi,hcF⟩ := Finset.mem_biUnion.mp hR
      have hne := (Finset.mem_erase.mp hi).1
      exact Finset.disjoint_left.mp (p.disj j i hne.symm) hc (sub i hcF)
    have hcross : ∀ u∈p.part j, u≠core j → ∀ e∈R, ¬cellGraph.Adj u e := by
      intro u hu hune e he hed
      obtain ⟨i,hi,heF⟩ := Finset.mem_biUnion.mp he
      exact hune (p.cross j i (Finset.mem_erase.mp hi).1.symm u hu e (sub i heF) hed).1
    have hOld : (Finset.univ.biUnion fun i=>F i)=p.part j ∪ R := by
      ext c
      simp only [Finset.mem_biUnion,Finset.mem_union,Finset.mem_univ,true_and,R,
        Finset.mem_erase,and_true]
      constructor
      · rintro ⟨i,hi⟩
        by_cases h : i=j
        · subst i; exact Or.inl (by simpa [F,hj] using hi)
        · exact Or.inr ⟨i,h,hi⟩
      · rintro (hc|⟨i,hi,hc⟩)
        · exact ⟨j,by simpa [F,hj] using hc⟩
        · exact ⟨i,hc⟩
    change IsBenzenoid (Finset.univ.biUnion F) at ih
    rw [hOld] at ih
    have hNew := peel_graft_branch (core j) (p.part j) R (p.graft j) hd hcross ih
    have hEq : (Finset.univ.biUnion fun i=>if i∈insert j T then {core i} else p.part i) =
        insert (core j) R := by
      ext c
      simp only [Finset.mem_biUnion,Finset.mem_insert,Finset.mem_univ,true_and,R,
        Finset.mem_erase,and_true]
      constructor
      · rintro ⟨i,hi⟩
        by_cases h : i=j
        · subst i; exact Or.inl (by simpa using hi)
        · exact Or.inr ⟨i,h,by simpa [F,h] using hi⟩
      · rintro (rfl|⟨i,hi,hc⟩)
        · exact ⟨j,by simp⟩
        · exact ⟨i,by simpa [F,hi] using hc⟩
    rw [hEq]
    exact hNew

/-- Every mixed partition with only one full sector is a genuine benzenoid;
all other roots remain. -/
theorem partition_single_sector_with_core {ι : Type*} [Fintype ι] [DecidableEq ι]
    {core : ι → Cell} {H : Finset Cell} (p : SectorPartitionGeneral core H)
    (hB : IsBenzenoid H) (i : ι) :
    IsBenzenoid (p.part i ∪ (Finset.univ.image core)) := by
  classical
  have H := peel_partition_to_roots p hB (Finset.univ.erase i)
  have he : (Finset.univ.biUnion fun j=>if j∈Finset.univ.erase i then {core j} else p.part j) =
      p.part i ∪ Finset.univ.image core := by
    ext c
    simp only [Finset.mem_biUnion,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro ⟨j,hj⟩
      by_cases h : j=i
      · subst j; exact Or.inl (by simpa using hj)
      · have e : c=core j := by simpa [h] using hj
        exact Or.inr ⟨j,e.symm⟩
    · rintro (h|⟨j,rfl⟩)
      · exact ⟨i,by simpa using h⟩
      · by_cases h : j=i
        · subst j; exact ⟨i,by simp [core_subset_of_grafted (p.graft i) (Finset.mem_singleton_self _)]⟩
        · exact ⟨j,by simp [h]⟩
  rwa [he] at H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

def sectorPlusCore {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (T : Finset (Fin 4)) : Finset Cell :=
  p.part i ∪ T.image (pairRoot a b o)

lemma sector_core_not_mem {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i j : Fin 4) (hij : i≠j) :
    pairRoot a b o j∉p.part i := fun h =>
  Finset.disjoint_left.mp (p.disj i j hij) h (sector_core_mem_general p j)

lemma sectorPlusCore_erase {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i j : Fin 4) (hij : i≠j)
    (T : Finset (Fin 4)) :
    (sectorPlusCore p i T).erase (pairRoot a b o j)=sectorPlusCore p i (T.erase j) := by
  ext c
  simp only [sectorPlusCore,Finset.mem_erase,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨hc,h|⟨k,hk,rfl⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨k,⟨fun e=>hc (congrArg (pairRoot a b o) e),hk⟩,rfl⟩
  · rintro (hc|⟨k,⟨hk,hT⟩,rfl⟩)
    · exact ⟨fun e=>sector_core_not_mem p i j hij (e ▸ hc),Or.inl hc⟩
    · exact ⟨fun e=>hk ((pairRoot_injective a b o) e),Or.inr ⟨k,hT,rfl⟩⟩

lemma sectorPlusCore_root_neighbors {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i j : Fin 4) (hij : i≠j)
    (T : Finset (Fin 4)) (hi : i∈T) (c : Cell) (hc : c∈sectorPlusCore p i T)
    (h : cellGraph.Adj (pairRoot a b o j) c) :
    ∃ k∈T, c=pairRoot a b o k ∧ cellGraph.Adj (pairRoot a b o j) (pairRoot a b o k) := by
  rcases Finset.mem_union.mp hc with hc|hc
  · have e := (p.cross j i hij.symm _ (sector_core_mem_general p j) c hc h).2
    exact ⟨i,hi,e,e ▸ h⟩
  · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
    exact ⟨k,hk,rfl,h⟩

theorem sectorPlusCore_erase_tip {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i j k l : Fin 4)
    (T : Finset (Fin 4)) (hi : i∈T) (hj : j∈T) (hk : k∈T) (hl : l∈T)
    (hij : i≠j)
    (hjk : cellGraph.Adj (pairRoot a b o j) (pairRoot a b o k))
    (hkl : cellGraph.Adj (pairRoot a b o k) (pairRoot a b o l))
    (hlj : cellGraph.Adj (pairRoot a b o l) (pairRoot a b o j))
    (honly : ∀ r∈T, cellGraph.Adj (pairRoot a b o j) (pairRoot a b o r) → r=k ∨ r=l)
    (hB : IsBenzenoid (sectorPlusCore p i T)) : IsBenzenoid (sectorPlusCore p i (T.erase j)) := by
  classical
  let S := sectorPlusCore p i T
  have H (r : Fin 4) (hr : r∈T) : pairRoot a b o r∈S :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨r,hr,rfl⟩))
  let u : ↑(S:Set Cell) := ⟨_,H j hj⟩
  let v : ↑(S:Set Cell) := ⟨_,H k hk⟩
  let w : ↑(S:Set Cell) := ⟨_,H l hl⟩
  have Honly (r : ↑(S:Set Cell)) (hr : (cellGraph.induce (S:Set Cell)).Adj u r) :
      r=v ∨ r=w := by
    obtain ⟨q,hq,he,hqa⟩ := sectorPlusCore_root_neighbors p i j hij T hi r.val r.property hr
    rcases honly q hq hqa with e|e
    · exact Or.inl (Subtype.ext (he.trans (congrArg (pairRoot a b o) e)))
    · exact Or.inr (Subtype.ext (he.trans (congrArg (pairRoot a b o) e)))
  have out := benzenoid_erase_triangle_tip S hB u v w hjk hkl hlj Honly
  change IsBenzenoid ((sectorPlusCore p i T).erase (pairRoot a b o j)) at out
  rwa [sectorPlusCore_erase p i j hij T] at out

theorem sectorPlusCore_erase_leaf {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i j k : Fin 4)
    (T : Finset (Fin 4)) (hi : i∈T) (hj : j∈T) (hk : k∈T)
    (hij : i≠j)
    (hjk : cellGraph.Adj (pairRoot a b o j) (pairRoot a b o k))
    (honly : ∀ r∈T, cellGraph.Adj (pairRoot a b o j) (pairRoot a b o r) → r=k)
    (hB : IsBenzenoid (sectorPlusCore p i T)) : IsBenzenoid (sectorPlusCore p i (T.erase j)) := by
  classical
  let S := sectorPlusCore p i T
  have H (r : Fin 4) (hr : r∈T) : pairRoot a b o r∈S :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨r,hr,rfl⟩))
  let u : ↑(S:Set Cell) := ⟨_,H j hj⟩
  let v : ↑(S:Set Cell) := ⟨_,H k hk⟩
  have hdeg : (cellGraph.induce (S:Set Cell)).degree u=1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨v,hjk,?_⟩
    intro r hr
    obtain ⟨q,hq,he,hqa⟩ := sectorPlusCore_root_neighbors p i j hij T hi r.val r.property hr
    exact Subtype.ext (he.trans (congrArg (pairRoot a b o) (honly q hq hqa)))
  have out := benzenoid_erase_dual_leaf S hB u hdeg
  change IsBenzenoid ((sectorPlusCore p i T).erase (pairRoot a b o j)) at out
  rwa [sectorPlusCore_erase p i j hij T] at out

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- All four actual rooted sectors are genuine connected hole-free physical
benzenoids after removing three known original diamond roots. -/
theorem pair_sectors_benzenoid {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (hB : IsBenzenoid H)
    (i : Fin 4) : IsBenzenoid (p.part i) := by
  classical
  have H0 : IsBenzenoid (sectorPlusCore p i Finset.univ) :=
    partition_single_sector_with_core p hB i
  fin_cases i
  · have H1 := sectorPlusCore_erase_tip p 0 1 2 3 (Finset.univ : Finset (Fin 4))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H0
    have H2 := sectorPlusCore_erase_tip p 0 3 0 2 ((Finset.univ : Finset (Fin 4)).erase 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H1
    have H3 := sectorPlusCore_erase_leaf p 0 2 0 (((Finset.univ : Finset (Fin 4)).erase 1).erase 3)
      (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H2
    have e : ((((Finset.univ : Finset (Fin 4)).erase 1).erase 3).erase 2) = ({0}:Finset (Fin 4)) := by decide
    rw [e] at H3
    have e' : sectorPlusCore p 0 ({0}:Finset (Fin 4))=p.part 0 := by
      unfold sectorPlusCore
      rw [Finset.image_singleton,Finset.union_eq_left]
      exact Finset.singleton_subset_iff.mpr (sector_core_mem_general p 0)
    rwa [e'] at H3
  · have H1 := sectorPlusCore_erase_tip p 1 0 2 3 (Finset.univ : Finset (Fin 4))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H0
    have H2 := sectorPlusCore_erase_tip p 1 3 1 2 ((Finset.univ : Finset (Fin 4)).erase 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H1
    have H3 := sectorPlusCore_erase_leaf p 1 2 1 (((Finset.univ : Finset (Fin 4)).erase 0).erase 3)
      (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H2
    have e : ((((Finset.univ : Finset (Fin 4)).erase 0).erase 3).erase 2) = ({1}:Finset (Fin 4)) := by decide
    rw [e] at H3
    have e' : sectorPlusCore p 1 ({1}:Finset (Fin 4))=p.part 1 := by
      unfold sectorPlusCore
      rw [Finset.image_singleton,Finset.union_eq_left]
      exact Finset.singleton_subset_iff.mpr (sector_core_mem_general p 1)
    rwa [e'] at H3
  · have H1 := sectorPlusCore_erase_tip p 2 0 2 3 (Finset.univ : Finset (Fin 4))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H0
    have H2 := sectorPlusCore_erase_tip p 2 1 2 3 ((Finset.univ : Finset (Fin 4)).erase 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H1
    have H3 := sectorPlusCore_erase_leaf p 2 3 2 (((Finset.univ : Finset (Fin 4)).erase 0).erase 1)
      (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H2
    have e : ((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 3) = ({2}:Finset (Fin 4)) := by decide
    rw [e] at H3
    have e' : sectorPlusCore p 2 ({2}:Finset (Fin 4))=p.part 2 := by
      unfold sectorPlusCore
      rw [Finset.image_singleton,Finset.union_eq_left]
      exact Finset.singleton_subset_iff.mpr (sector_core_mem_general p 2)
    rwa [e'] at H3
  · have H1 := sectorPlusCore_erase_tip p 3 0 2 3 (Finset.univ : Finset (Fin 4))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H0
    have H2 := sectorPlusCore_erase_tip p 3 1 2 3 ((Finset.univ : Finset (Fin 4)).erase 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide)) ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H1
    have H3 := sectorPlusCore_erase_leaf p 3 2 3 (((Finset.univ : Finset (Fin 4)).erase 0).erase 1)
      (by decide) (by decide) (by decide) (by decide)
      ((pairRoot_adj _ _ _ _ _).mpr (by decide))
      (by intro r hr he; fin_cases r <;> simp_all [pairRoot_adj]) H2
    have e : ((((Finset.univ : Finset (Fin 4)).erase 0).erase 1).erase 2) = ({3}:Finset (Fin 4)) := by decide
    rw [e] at H3
    have e' : sectorPlusCore p 3 ({3}:Finset (Fin 4))=p.part 3 := by
      unfold sectorPlusCore
      rw [Finset.image_singleton,Finset.union_eq_left]
      exact Finset.singleton_subset_iff.mpr (sector_core_mem_general p 3)
    rwa [e'] at H3

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxPermCycle

open Equiv Equiv.Perm SimpleGraph
open scoped SimpleGraph

/-- An opposite-colour artificial arc is closed through two adjacent new
physical centers. Its augmented cycle has length 2 mod 4, so the
original special cycle has length 0 mod 4. -/
theorem two_artificial_cycle_mod {α β : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph β) (hcyc : ∀ (u : β) (p : G.Walk u u), p.IsCycle → p.length % 4=2)
    (f : α ↪ β) (o1 o2 : β) (ho1 : ∀ x, f x≠o1) (ho2 : ∀ x, f x≠o2) (hoo : G.Adj o2 o1)
    (a b : α) (hab : a≠b) (hoa : G.Adj o1 (f a)) (hob : G.Adj (f b) o2)
    (c : Perm α) (hc : c.IsCycle) (hca : c a=b)
    (hedge : ∀ i, c i≠i → i≠a → G.Adj (f (c i)) (f i)) :
    c.support.card % 4=0 := by
  classical
  let n := c.support.card
  have ha : a∈c.support := Equiv.Perm.mem_support.mpr (by rw [hca]; exact hab.symm)
  have hcOn : c.IsCycleOn (c.support : Set α) := by
    have e : (c.support : Set α)={i|c i≠i} := by ext i; simp [Equiv.Perm.mem_support]
    rw [e]
    exact hc.isCycleOn
  have hn : 2≤n := by
    change 2≤c.support.card
    apply Finset.one_lt_card.mpr
    exact ⟨a,ha,b,by rw [←hca]; exact Equiv.Perm.apply_mem_support.mpr ha,hab⟩
  haveI : NeZero (n+2) := ⟨by omega⟩
  let e (i : Fin (n+2)) : ℕ := if i.val=0 then 0 else i.val-2
  let F (i : Fin (n+2)) : β := if i.val=1 then o1 else if i.val=2 then o2 else f ((c^(e i)) a)
  have he (i : Fin (n+2)) : e i<n := by
    unfold e
    split <;> omega
  have hf1 (i : Fin (n+2)) : F i=o1 ↔ i.val=1 := by
    by_cases h1 : i.val=1
    · simp [F,h1]
    by_cases h2 : i.val=2
    · simp [F,h1,h2,hoo.ne]
    · simp [F,h1,h2,ho1]
  have hf2 (i : Fin (n+2)) : F i=o2 ↔ i.val=2 := by
    by_cases h1 : i.val=1
    · have h2 : i.val≠2 := by omega
      simp [F,h1,h2,hoo.ne.symm]
    by_cases h2 : i.val=2
    · simp [F,h1,h2]
    · simp [F,h1,h2,ho2]
  have hinj : Function.Injective F := by
    intro i j h
    apply Fin.ext
    by_cases hi1 : i.val=1
    · have hj1 := (hf1 j).mp (h.symm.trans ((hf1 i).mpr hi1))
      omega
    by_cases hi2 : i.val=2
    · have hj2 := (hf2 j).mp (h.symm.trans ((hf2 i).mpr hi2))
      omega
    have hj1 : j.val≠1 := fun hh => hi1 ((hf1 i).mp (h.trans ((hf1 j).mpr hh)))
    have hj2 : j.val≠2 := fun hh => hi2 ((hf2 i).mp (h.trans ((hf2 j).mpr hh)))
    have hh : (c^(e i)) a=(c^(e j)) a := f.injective (by simpa [F,hi1,hi2,hj1,hj2] using h)
    have hmod := (hcOn.pow_apply_eq_pow_apply ha).mp hh
    change e i % n = e j % n at hmod
    rw [Nat.mod_eq_of_lt (he i),Nat.mod_eq_of_lt (he j)] at hmod
    unfold e at hmod
    split at hmod <;> split at hmod <;> omega
  have h0 : F (0 : Fin (n+2)) = f a := by
    simp [F,e]
  have hone : (1:Fin (n+2)).val=1 := by simp [Fin.val_one,Nat.mod_eq_of_lt (show 1<n+2 by omega)]
  have htwo : (2:Fin (n+2)).val=2 := by simp [Fin.val_natCast,Nat.mod_eq_of_lt (show 2<n+2 by omega)]
  have h1 : F (1 : Fin (n+2)) = o1 := (hf1 _).mpr hone
  have h2 : F (2 : Fin (n+2)) = o2 := (hf2 _).mpr htwo
  have hp0 (r : ℕ) (hr : 0<r) (hrn : r<n) : (c^r) a≠a := by
    intro h
    have hh := (hcOn.pow_apply_eq_pow_apply ha).mp (show (c^r) a=(c^0) a by simpa using h)
    change r % n=0 % n at hh
    rw [Nat.mod_eq_of_lt hrn,Nat.zero_mod] at hh
    omega
  have hcycle : (c^n) a=a := by
    have hh : n % n = 0 % n := by simp
    have hh' : (c^n) a=(c^0) a := (hcOn.pow_apply_eq_pow_apply ha).mpr hh
    simpa using hh'
  have edge_step (i : Fin (n+2)) : G.Adj (F (i+1)) (F i) := by
    by_cases hi0 : i.val=0
    · have h : i=0 := Fin.ext hi0
      subst i
      simpa only [zero_add,h0,h1] using hoa
    by_cases hi1 : i.val=1
    · have hh : i=1 := Fin.ext (hi1.trans hone.symm)
      have hi2 : (i+1).val=2 := by
        rw [Fin.val_add,hi1,hone,Nat.mod_eq_of_lt (show 2<n+2 by omega)]
      rw [show i+1=(2:Fin (n+2)) from Fin.ext (hi2.trans htwo.symm),hh,h1,h2]
      exact hoo
    by_cases hi2 : i.val=2
    · have hh : i=2 := Fin.ext (hi2.trans htwo.symm)
      have hi3 : (i+1).val=3 := by
        rw [Fin.val_add,hi2,hone,Nat.mod_eq_of_lt (show 3<n+2 by omega)]
      have hF3 : F (i+1)=f b := by
        unfold F e
        rw [hi3]
        norm_num
        exact hca
      rw [hF3,hh,h2]
      exact hob
    have hprev : 0 < i.val-2 ∧ i.val-2 < n := by omega
    let x := (c^(i.val-2)) a
    have hmove : c x≠x := Equiv.Perm.mem_support.mp (Equiv.Perm.pow_apply_mem_support.mpr ha)
    have hxa : x≠a := hp0 _ hprev.1 hprev.2
    have hFi : F i=f x := by
      unfold F e x
      rw [if_neg hi1,if_neg hi2,if_neg hi0]
    have hsucc : F (i+1)=f (c x) := by
      by_cases hil : i.val=n+1
      · have he' : (i+1).val=0 := by rw [Fin.val_add,hil,hone,show n+1+1=n+2 by omega,Nat.mod_self]
        have e0 : i+1=0 := Fin.ext he'
        rw [e0,h0]
        congr 1
        rw [show c x=(c^n) a by
          unfold x
          rw [←Perm.mul_apply,←pow_succ',show i.val-2+1=n by omega],hcycle]
      · have he' : (i+1).val=i.val+1 := by
          rw [Fin.val_add,hone,Nat.mod_eq_of_lt (by omega)]
        simp only [F,he',show i.val+1≠1 by omega,show i.val+1≠2 by omega,if_false,e,show i.val+1≠0 by omega,
          show i.val+1-2=i.val-1 by omega]
        congr 1
        unfold x
        rw [←Perm.mul_apply,←pow_succ',show i.val-2+1=i.val-1 by omega]
    rw [hsucc,hFi]
    exact hedge x hmove hxa
  let g : cycleGraph (n+2) →g G :=
    ⟨F,fun {i j} h => by
      rcases cycleGraph_adj'.mp h with h|h
      · have h' : i-j=(1:Fin (n+2)) := Fin.ext (h.trans hone.symm)
        have e' : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h'
        rw [e']
        exact edge_step j
      · have h' : j-i=(1:Fin (n+2)) := Fin.ext (h.trans hone.symm)
        have e' : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h'
        rw [e']
        exact (edge_step i).symm⟩
  have hcont : cycleGraph (n+2) ⊑ G := ⟨⟨g,hinj⟩⟩
  obtain ⟨y,p,hp,hlen⟩ := (cycleGraph_isContained_iff (show 2<n+2 by omega)).mp hcont
  have hp' := hcyc y p hp
  rw [hlen] at hp'
  change n%4=0
  omega

theorem two_artificial_cycleType {α β : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph β) (hcyc : ∀ (u : β) (p : G.Walk u u), p.IsCycle → p.length % 4=2)
    (f : α ↪ β) (o1 o2 : β) (ho1 : ∀ x, f x≠o1) (ho2 : ∀ x, f x≠o2) (hoo : G.Adj o2 o1)
    (a b : α) (hab : a≠b) (hoa : G.Adj o1 (f a)) (hob : G.Adj (f b) o2)
    (σ : Perm α) (hσ : σ a=b)
    (hedge : ∀ i, σ i≠i → i≠a → G.Adj (f (σ i)) (f i)) :
    ∃ L rest, σ.cycleType=L ::ₘ rest ∧ L%4=0 ∧ ∀ l∈rest,l%4=2 := by
  classical
  let c := σ.cycleOf a
  have ha : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [hσ]; exact hab.symm)
  have hc : c∈σ.cycleFactorsFinset := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr ha
  have hcc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hsame := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
  have hca : c a=b := by rw [show c a=σ a from Equiv.Perm.cycleOf_apply_self _ _,hσ]
  have Lpar := two_artificial_cycle_mod G hcyc f o1 o2 ho1 ho2 hoo a b hab hoa hob c hcc hca
    (fun i hi hia => by rw [hsame i (Equiv.Perm.mem_support.mpr hi)]; exact hedge i (by rwa [←hsame i (Equiv.Perm.mem_support.mpr hi)]) hia)
  let τ := σ*c⁻¹
  have hd : Equiv.Perm.Disjoint τ c := Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hc
  have hs : σ=τ*c := by simp [τ]
  refine ⟨c.support.card,τ.cycleType,?_,Lpar,?_⟩
  · rw [hs,hd.cycleType_mul,hcc.cycleType]
    rw [add_comm,Multiset.singleton_add]
  · let J := G.comap f
    have hJ (u : α) (p : J.Walk u u) (hp : p.IsCycle) : p.length%4=2 := by
      let g : J →g G := ⟨f,fun {_ _} h=>h⟩
      have h := hcyc (f u) (p.map g) ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=g) f.injective).mpr hp)
      simpa only [SimpleGraph.Walk.length_map] using h
    apply cycleType_mod_of_graph J hJ τ
    intro i hi
    have hci : c i=i := (hd i).resolve_left hi
    have hia : i≠a := by intro e; subst i; rw [hca] at hci; exact hab hci.symm
    have hi' : σ i=τ i := by rw [hs,Perm.mul_apply,hci]
    change G.Adj (f (τ i)) (f i)
    rw [←hi']
    exact hedge i (by rwa [hi']) hia


end Astra2.BenzenoidOneInterior.Geometry.FluxPermCycle

end


section

namespace Astra2.BenzenoidOneInterior.WeightedDet

open Matrix Complex Finset Equiv
open scoped BigOperators

lemma special_phase_power (L : ℕ) (hL : L%4=1) :
    (Complex.I : ℂ)^(L-1)=1 := by
  rw [show L-1=4*(L/4) by omega,pow_mul,Complex.I_pow_four,one_pow]

lemma special_sign_power (L : ℕ) (hL : L%4=1) :
    (-1:ℂ)^(L+1)=1 := by
  rw [show L+1=4*(L/4)+2 by omega,pow_add,pow_mul]
  norm_num

/-- All ordinary permutation cycles have length 2 mod 4, while the artificial
    edge closes one terminal path into a cycle of length 1 mod 4. Only that one
    artificial edge contributes no factor I. -/
lemma perm_sign_I_special {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Perm ι)
    (L : ℕ) (rest : Multiset ℕ)
    (ht : σ.cycleType = L ::ₘ rest) (hL : L%4=1)
    (hrest : ∀ n∈rest,n%4=2) :
    ((Equiv.Perm.sign σ : ℤ):ℂ)*Complex.I^(σ.support.card-1)=1 := by
  rw [← σ.sum_cycleType, Equiv.Perm.sign_of_cycleType,ht]
  norm_num only [Units.val_pow_eq_pow_val, Int.cast_pow, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one]
  simp only [Multiset.sum_cons,Multiset.card_cons]
  rw [show L+rest.sum+(rest.card+1)=L+1+(rest.sum+rest.card) by omega,
    show L+rest.sum-1=(L-1)+rest.sum by omega,pow_add (-1:ℂ) (L+1) (rest.sum+rest.card),
    pow_add Complex.I (L-1) rest.sum,special_phase_power L hL,special_sign_power L hL,one_mul,one_mul]
  exact sign_times_I rest hrest

noncomputable def addArc {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ)
    (a b : ι) : Matrix ι ι ℂ :=
  fun i j => if i=b ∧ j=a then 1 else M i j

/-- The selected permutation sum is exactly the coefficient of a directed
    artificial entry at (b,a), when that original entry is zero. -/
theorem det_arc_difference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (a b : ι) (hzero : M b a=0) :
    (addArc M a b).det-M.det =
      ∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b), signedTerm (addArc M a b) σ := by
  classical
  rw [Matrix.det_apply',Matrix.det_apply',←Finset.sum_sub_distrib,Finset.sum_filter]
  change ∑ σ : Perm ι, (signedTerm (addArc M a b) σ-signedTerm M σ) =
    ∑ σ : Perm ι, if σ a=b then signedTerm (addArc M a b) σ else 0
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : σ a=b
  · have hp : (∏ i, M (σ i) i)=0 := Finset.prod_eq_zero (Finset.mem_univ a) (by rw [h,hzero])
    have hh : signedTerm M σ=0 := by rw [signedTerm,hp,mul_zero]
    rw [if_pos h,hh,sub_zero]
  · have he : signedTerm (addArc M a b) σ=signedTerm M σ := by
      unfold signedTerm
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      have hn : ¬ (σ i=b ∧ i=a) := by
        rintro ⟨h₁,rfl⟩; exact h h₁
      simp only [addArc,if_neg hn]
    rw [if_neg h,he,sub_self]

theorem weighted_interface_norm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ)
    (a b : ι) (hne : a≠b)
    (ha : ∀ i j, 0 ≤ amp i j)
    (hz : ∀ i j, R i j → ‖z i j‖=1)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=1 ∧
        ∀ n∈rest,n%4=2) :
    ‖∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp z) a b) σ‖ ≤
    ‖∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ‖ := by
  classical
  let M := addArc (weightedPhaseMatrix R amp z) a b
  let N := addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b
  let S : Finset (Perm ι) := Finset.univ.filter fun σ => σ a=b
  let w (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→i≠a→R (σ i) i then
      ∏ i, if i=a then 1 else amp (σ i) i else 0
  have hw (σ : Perm ι) : 0 ≤ w σ := by
    unfold w
    split
    · apply Finset.prod_nonneg
      intro i _
      split
      · norm_num
      · exact ha _ _
    · norm_num
  have hnorm (σ : Perm ι) : ‖signedTerm M σ‖=‖signedTerm N σ‖ := by
    unfold signedTerm
    rw [Complex.norm_mul,Complex.norm_mul,Complex.norm_prod,Complex.norm_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : σ i=b ∧ i=a
    · obtain ⟨hb,rfl⟩ := h
      simp [M,N,addArc,hb]
    by_cases he : σ i=i
    · simp [M,N,addArc,h,weightedPhaseMatrix,he]
    by_cases hr : R (σ i) i
    · simp [M,N,addArc,h,weightedPhaseMatrix,he,hr,Complex.norm_mul,hz _ _ hr]
    · simp [M,N,addArc,h,weightedPhaseMatrix,he,hr]
  have hzero (σ : Perm ι) (hs : σ∈S) : signedTerm N σ=(w σ:ℂ) := by
    have sab : σ a=b := (Finset.mem_filter.mp hs).2
    by_cases H : ∀ i, σ i≠i→i≠a→R (σ i) i
    · obtain ⟨L,rest,ht,hL,hrest⟩ := hcyc σ sab H
      have ha_mem : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [sab]; exact hne.symm)
      let f : ι → ℂ := fun i => if i=a ∨ σ i=i then 1 else Complex.I
      let g : ι → ℝ := fun i => if i=a then 1 else amp (σ i) i
      have hI : (∏ i, f i)=Complex.I^(σ.support.card-1) := by
        calc
          _ = ∏ i ∈ σ.support.erase a, f i := by
            symm
            apply Finset.prod_subset (Finset.subset_univ _)
            intro i _ hi
            by_cases hia : i=a
            · simp [f,hia]
            by_cases hf : σ i=i
            · simp [f,hf]
            · exact False.elim (hi (Finset.mem_erase.mpr ⟨hia,Equiv.Perm.mem_support.mpr hf⟩))
          _ = _ := by
            rw [← Finset.card_erase_of_mem ha_mem,← Finset.prod_const]
            apply Finset.prod_congr rfl
            intro i hi
            have h := Finset.mem_erase.mp hi
            simp [f,h.1,Equiv.Perm.mem_support.mp h.2]
      have hprod : (∏ i, N (σ i) i)=Complex.I^(σ.support.card-1)*∏ i,(g i:ℂ) := by
        calc
          _ = ∏ i : ι, f i*(g i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i _
            by_cases hia : i=a
            · subst i; simp [N,addArc,sab,f,g]
            by_cases he : σ i=i
            · simp [N,addArc,weightedPhaseMatrix,hia,he,f,g]
            · simp [N,addArc,weightedPhaseMatrix,hia,he,H i he hia,f,g]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I_special σ L rest ht hL hrest,one_mul]
      rw [show w σ = ∏ i, g i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hia,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→i≠a→R (σ i) i := fun e => hr (e i hi hia)
      have e : N (σ i) i=0 := by simp [N,addArc,weightedPhaseMatrix,hi,hia,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  change ‖∑ σ ∈ S, signedTerm M σ‖ ≤ ‖∑ σ ∈ S, signedTerm N σ‖
  calc
    _ ≤ ∑ σ ∈ S, ‖signedTerm M σ‖ := norm_sum_le _ _
    _ = ∑ σ ∈ S, w σ := by
      apply Finset.sum_congr rfl
      intro σ hs
      rw [hnorm,hzero σ hs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw σ)]
    _ = _ := by
      have he : ∑ σ ∈ S, signedTerm N σ = ∑ σ ∈ S, (w σ:ℂ) :=
        Finset.sum_congr rfl hzero
      rw [he,← Complex.ofReal_sum,Complex.norm_real]
      exact (Real.norm_of_nonneg (Finset.sum_nonneg fun σ _=>hw σ)).symm


end Astra2.BenzenoidOneInterior.WeightedDet

end


section

namespace Astra2.BenzenoidOneInterior.WeightedDet

open Matrix Complex Finset Equiv
open scoped BigOperators

lemma cross_phase_power (L : ℕ) (hL : L%4=0) (hLpos : 2≤L) :
    (Complex.I : ℂ)^(L-1)=-Complex.I := by
  rw [show L-1=4*(L/4-1)+3 by omega,pow_add,pow_mul,Complex.I_pow_four,one_pow,one_mul]
  rw [show (3:ℕ)=2+1 by norm_num,pow_add,Complex.I_sq,pow_one,neg_one_mul]

lemma cross_sign_power (L : ℕ) (hL : L%4=0) :
    (-1:ℂ)^(L+1)= -1 := by
  rw [show L+1=4*(L/4)+1 by omega,pow_add,pow_mul]
  norm_num

/-- All ordinary cycles are 2 mod 4, while the artificial directed edge
closes an opposite-colour path into a cycle of length 0 mod 4. Every
nonzero zero-flux directed term has the same positive imaginary sign. -/
lemma perm_sign_I_cross {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Perm ι)
    (L : ℕ) (rest : Multiset ℕ)
    (ht : σ.cycleType = L ::ₘ rest) (hL : L%4=0)
    (hrest : ∀ n∈rest,n%4=2) :
    ((Equiv.Perm.sign σ : ℤ):ℂ)*Complex.I^(σ.support.card-1)=Complex.I := by
  have hLpos : 2≤L := Equiv.Perm.two_le_of_mem_cycleType (by rw [ht];simp)
  rw [← σ.sum_cycleType, Equiv.Perm.sign_of_cycleType,ht]
  norm_num only [Units.val_pow_eq_pow_val, Int.cast_pow, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one]
  simp only [Multiset.sum_cons,Multiset.card_cons]
  rw [show L+rest.sum+(rest.card+1)=L+1+(rest.sum+rest.card) by omega,
    show L+rest.sum-1=(L-1)+rest.sum by omega,pow_add (-1:ℂ) (L+1) (rest.sum+rest.card),
    pow_add Complex.I (L-1) rest.sum,cross_phase_power L hL hLpos,cross_sign_power L hL]
  calc
    _ = Complex.I*((-1:ℂ)^(rest.sum+rest.card)*Complex.I^rest.sum) := by ring
    _ = _ := by rw [sign_times_I rest hrest,mul_one]

theorem weighted_cross_interface_norm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ)
    (a b : ι) (hne : a≠b)
    (ha : ∀ i j, 0 ≤ amp i j)
    (hz : ∀ i j, R i j → ‖z i j‖=1)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=0 ∧
        ∀ n∈rest,n%4=2) :
    ‖∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp z) a b) σ‖ ≤
    ‖∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ‖ := by
  classical
  let M := addArc (weightedPhaseMatrix R amp z) a b
  let N := addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b
  let S : Finset (Perm ι) := Finset.univ.filter fun σ => σ a=b
  let w (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→i≠a→R (σ i) i then
      ∏ i, if i=a then 1 else amp (σ i) i else 0
  have hw (σ : Perm ι) : 0 ≤ w σ := by
    unfold w
    split
    · apply Finset.prod_nonneg
      intro i _
      split
      · norm_num
      · exact ha _ _
    · norm_num
  have hnorm (σ : Perm ι) : ‖signedTerm M σ‖=‖signedTerm N σ‖ := by
    unfold signedTerm
    rw [Complex.norm_mul,Complex.norm_mul,Complex.norm_prod,Complex.norm_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : σ i=b ∧ i=a
    · obtain ⟨hb,rfl⟩ := h
      simp [M,N,addArc,hb]
    by_cases he : σ i=i
    · simp [M,N,addArc,h,weightedPhaseMatrix,he]
    by_cases hr : R (σ i) i
    · simp [M,N,addArc,h,weightedPhaseMatrix,he,hr,Complex.norm_mul,hz _ _ hr]
    · simp [M,N,addArc,h,weightedPhaseMatrix,he,hr]
  have hzero (σ : Perm ι) (hs : σ∈S) : signedTerm N σ=Complex.I*(w σ:ℂ) := by
    have sab : σ a=b := (Finset.mem_filter.mp hs).2
    by_cases H : ∀ i, σ i≠i→i≠a→R (σ i) i
    · obtain ⟨L,rest,ht,hL,hrest⟩ := hcyc σ sab H
      have ha_mem : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [sab]; exact hne.symm)
      let f : ι → ℂ := fun i => if i=a ∨ σ i=i then 1 else Complex.I
      let g : ι → ℝ := fun i => if i=a then 1 else amp (σ i) i
      have hI : (∏ i, f i)=Complex.I^(σ.support.card-1) := by
        calc
          _ = ∏ i ∈ σ.support.erase a, f i := by
            symm
            apply Finset.prod_subset (Finset.subset_univ _)
            intro i _ hi
            by_cases hia : i=a
            · simp [f,hia]
            by_cases hf : σ i=i
            · simp [f,hf]
            · exact False.elim (hi (Finset.mem_erase.mpr ⟨hia,Equiv.Perm.mem_support.mpr hf⟩))
          _ = _ := by
            rw [← Finset.card_erase_of_mem ha_mem,← Finset.prod_const]
            apply Finset.prod_congr rfl
            intro i hi
            have h := Finset.mem_erase.mp hi
            simp [f,h.1,Equiv.Perm.mem_support.mp h.2]
      have hprod : (∏ i, N (σ i) i)=Complex.I^(σ.support.card-1)*∏ i,(g i:ℂ) := by
        calc
          _ = ∏ i : ι, f i*(g i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i _
            by_cases hia : i=a
            · subst i; simp [N,addArc,sab,f,g]
            by_cases he : σ i=i
            · simp [N,addArc,weightedPhaseMatrix,hia,he,f,g]
            · simp [N,addArc,weightedPhaseMatrix,hia,he,H i he hia,f,g]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I_cross σ L rest ht hL hrest]
      rw [show w σ = ∏ i, g i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hia,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→i≠a→R (σ i) i := fun e => hr (e i hi hia)
      have e : N (σ i) i=0 := by simp [N,addArc,weightedPhaseMatrix,hi,hia,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  change ‖∑ σ ∈ S, signedTerm M σ‖ ≤ ‖∑ σ ∈ S, signedTerm N σ‖
  calc
    _ ≤ ∑ σ ∈ S, ‖signedTerm M σ‖ := norm_sum_le _ _
    _ = ∑ σ ∈ S, w σ := by
      apply Finset.sum_congr rfl
      intro σ hs
      rw [hnorm,hzero σ hs,Complex.norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw σ)]
    _ = _ := by
      have he : ∑ σ ∈ S, signedTerm N σ = ∑ σ ∈ S, Complex.I*(w σ:ℂ) :=
        Finset.sum_congr rfl hzero
      rw [he,← Finset.mul_sum,← Complex.ofReal_sum,Complex.norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
      exact (Real.norm_of_nonneg (Finset.sum_nonneg fun σ _=>hw σ)).symm


end Astra2.BenzenoidOneInterior.WeightedDet

end


section

namespace Astra2.BenzenoidOneInterior.WeightedDet

open Matrix Complex Finset Equiv
open scoped BigOperators ComplexOrder

/-- At zero phase every contributing artificial-arc permutation term has
    positive imaginary sign. The actual directed coefficient is I times a nonnegative real. -/
theorem weighted_cross_interface_zero_imaginary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ)
    (a b : ι) (hne : a≠b)
    (ha : ∀ i j, 0 ≤ amp i j)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=0 ∧
        ∀ n∈rest,n%4=2) :
    ∃ r : ℝ, 0≤r ∧ (∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ) = Complex.I*(r:ℂ) := by
  classical
  let N := addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b
  let S : Finset (Perm ι) := Finset.univ.filter fun σ => σ a=b
  let w (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→i≠a→R (σ i) i then
      ∏ i, if i=a then 1 else amp (σ i) i else 0
  have hw (σ : Perm ι) : 0 ≤ w σ := by
    unfold w
    split
    · apply Finset.prod_nonneg
      intro i _
      split
      · norm_num
      · exact ha _ _
    · norm_num
  have hzero (σ : Perm ι) (hs : σ∈S) : signedTerm N σ=Complex.I*(w σ:ℂ) := by
    have sab : σ a=b := (Finset.mem_filter.mp hs).2
    by_cases H : ∀ i, σ i≠i→i≠a→R (σ i) i
    · obtain ⟨L,rest,ht,hL,hrest⟩ := hcyc σ sab H
      have ha_mem : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [sab]; exact hne.symm)
      let f : ι → ℂ := fun i => if i=a ∨ σ i=i then 1 else Complex.I
      let g : ι → ℝ := fun i => if i=a then 1 else amp (σ i) i
      have hI : (∏ i, f i)=Complex.I^(σ.support.card-1) := by
        calc
          _ = ∏ i ∈ σ.support.erase a, f i := by
            symm
            apply Finset.prod_subset (Finset.subset_univ _)
            intro i _ hi
            by_cases hia : i=a
            · simp [f,hia]
            by_cases hf : σ i=i
            · simp [f,hf]
            · exact False.elim (hi (Finset.mem_erase.mpr ⟨hia,Equiv.Perm.mem_support.mpr hf⟩))
          _ = _ := by
            rw [← Finset.card_erase_of_mem ha_mem,← Finset.prod_const]
            apply Finset.prod_congr rfl
            intro i hi
            have h := Finset.mem_erase.mp hi
            simp [f,h.1,Equiv.Perm.mem_support.mp h.2]
      have hprod : (∏ i, N (σ i) i)=Complex.I^(σ.support.card-1)*∏ i,(g i:ℂ) := by
        calc
          _ = ∏ i : ι, f i*(g i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i _
            by_cases hia : i=a
            · subst i; simp [N,addArc,sab,f,g]
            by_cases he : σ i=i
            · simp [N,addArc,weightedPhaseMatrix,hia,he,f,g]
            · simp [N,addArc,weightedPhaseMatrix,hia,he,H i he hia,f,g]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I_cross σ L rest ht hL hrest]
      rw [show w σ = ∏ i, g i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hia,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→i≠a→R (σ i) i := fun e => hr (e i hi hia)
      have e : N (σ i) i=0 := by simp [N,addArc,weightedPhaseMatrix,hi,hia,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  refine ⟨∑ σ ∈ S,w σ, Finset.sum_nonneg (fun σ _=>hw σ),?_⟩
  change (∑ σ ∈ S,signedTerm N σ)=Complex.I*((∑ σ ∈ S,w σ : ℝ):ℂ)
  rw [Complex.ofReal_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ hσ=>hzero σ hσ

end Astra2.BenzenoidOneInterior.WeightedDet

end


section

namespace Astra2.BenzenoidOneInterior.WeightedDet

open Matrix Complex Finset Equiv
open scoped BigOperators ComplexOrder

/-- At zero phase every contributing artificial-arc permutation term has
    positive sign. The entire actual coefficient is nonnegative real. -/
theorem weighted_interface_zero_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ)
    (a b : ι) (hne : a≠b)
    (ha : ∀ i j, 0 ≤ amp i j)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=1 ∧
        ∀ n∈rest,n%4=2) :
    0 ≤ ∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ := by
  classical
  let N := addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b
  let S : Finset (Perm ι) := Finset.univ.filter fun σ => σ a=b
  let w (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→i≠a→R (σ i) i then
      ∏ i, if i=a then 1 else amp (σ i) i else 0
  have hw (σ : Perm ι) : 0 ≤ w σ := by
    unfold w
    split
    · apply Finset.prod_nonneg
      intro i _
      split
      · norm_num
      · exact ha _ _
    · norm_num
  have hzero (σ : Perm ι) (hs : σ∈S) : signedTerm N σ=(w σ:ℂ) := by
    have sab : σ a=b := (Finset.mem_filter.mp hs).2
    by_cases H : ∀ i, σ i≠i→i≠a→R (σ i) i
    · obtain ⟨L,rest,ht,hL,hrest⟩ := hcyc σ sab H
      have ha_mem : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [sab]; exact hne.symm)
      let f : ι → ℂ := fun i => if i=a ∨ σ i=i then 1 else Complex.I
      let g : ι → ℝ := fun i => if i=a then 1 else amp (σ i) i
      have hI : (∏ i, f i)=Complex.I^(σ.support.card-1) := by
        calc
          _ = ∏ i ∈ σ.support.erase a, f i := by
            symm
            apply Finset.prod_subset (Finset.subset_univ _)
            intro i _ hi
            by_cases hia : i=a
            · simp [f,hia]
            by_cases hf : σ i=i
            · simp [f,hf]
            · exact False.elim (hi (Finset.mem_erase.mpr ⟨hia,Equiv.Perm.mem_support.mpr hf⟩))
          _ = _ := by
            rw [← Finset.card_erase_of_mem ha_mem,← Finset.prod_const]
            apply Finset.prod_congr rfl
            intro i hi
            have h := Finset.mem_erase.mp hi
            simp [f,h.1,Equiv.Perm.mem_support.mp h.2]
      have hprod : (∏ i, N (σ i) i)=Complex.I^(σ.support.card-1)*∏ i,(g i:ℂ) := by
        calc
          _ = ∏ i : ι, f i*(g i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i _
            by_cases hia : i=a
            · subst i; simp [N,addArc,sab,f,g]
            by_cases he : σ i=i
            · simp [N,addArc,weightedPhaseMatrix,hia,he,f,g]
            · simp [N,addArc,weightedPhaseMatrix,hia,he,H i he hia,f,g]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I_special σ L rest ht hL hrest,one_mul]
      rw [show w σ = ∏ i, g i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hia,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→i≠a→R (σ i) i := fun e => hr (e i hi hia)
      have e : N (σ i) i=0 := by simp [N,addArc,weightedPhaseMatrix,hi,hia,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  change 0 ≤ ∑ σ ∈ S, signedTerm N σ
  have he : ∑ σ ∈ S, signedTerm N σ = (∑ σ ∈ S,w σ : ℝ) := by
    push_cast
    exact Finset.sum_congr rfl fun σ hσ=>hzero σ hσ
  rw [he]
  exact_mod_cast Finset.sum_nonneg (fun σ _=>hw σ)


end Astra2.BenzenoidOneInterior.WeightedDet

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators Matrix ComplexOrder
open Finset Equiv Matrix

theorem pair_sector_all_cycle_parity {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    {u : Vertex} (q : (primalGraph (p.part i)).Walk u u) (hq : q.IsCycle) :
    q.length%4=2 :=
  primal_cycle_mod (p.part i) (pair_sectors_benzenoid p hB i)
    (pair_actual_sector_no_triple p huniq i) q hq

lemma pair_sector_cycleType_embedding {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (σ : Perm ι) (hσ : ∀ x,σ x≠x → IsEdge (p.part i) (f (σ x)) (f x)) :
    ∀ n∈σ.cycleType,n%4=2 := by
  let G := primalGraph (p.part i)
  let J := G.comap f
  let g : J →g G := ⟨f,fun {_ _} h=>h⟩
  have hc (u : ι) (q : J.Walk u u) (hq : q.IsCycle) : q.length%4=2 := by
    have hh := pair_sector_all_cycle_parity hB huniq p i (q.map g)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=g) f.injective).mpr hq)
    simpa only [SimpleGraph.Walk.length_map] using hh
  exact FluxPermCycle.cycleType_mod_of_graph J hc σ
    (fun x hx=>(primal_adj _ _ _).mpr (hσ x hx))

theorem pair_sector_weighted_norm_bound {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) (θ : Vertex → Vertex → ℝ) :
    ‖(WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun x y=>phaseZ θ (f x) (f y))).det‖ ≤
    ‖(WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)).det‖ :=
  WeightedDet.weighted_determinant_bound _ _ _ ha
    (fun x y _ => phaseZ_norm θ (f x) (f y))
    (fun σ hσ=>pair_sector_cycleType_embedding hB huniq p i f σ hσ)

theorem pair_local_special_cycleType {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (σ : Perm (pairInterior p i ⊕ Fin 2)) (hσ : σ (.inr 0)=.inr 1)
    (hedge : ∀ x,σ x≠x → x≠.inr 0 →
      IsEdge (p.part i) (pairLocalEmbedding p i (σ x)) (pairLocalEmbedding p i x)) :
    ∃ L rest, σ.cycleType=L ::ₘ rest ∧ L%4=(if i=0 ∨ i=1 then 1 else 0) ∧ ∀ n∈rest,n%4=2 := by
  classical
  let G := primalGraph (p.part i)
  let f := pairLocalEmbedding p i
  have hport (j : Fin 2) : G.Adj (pairCenter a b o (pairPortCenterIndex (pairEnds i j))) (f (.inr j)) := by
    apply (primal_adj _ _ _).mpr
    apply physical_edge_symm
    exact (pair_actual_sector_port_edges p i j _).mpr (Or.inl rfl)
  have hc (u : Vertex) (q : G.Walk u u) (hq : q.IsCycle) :=
    pair_sector_all_cycle_parity hB huniq p i q hq
  have ho (j : Fin 2) : ∀ u,f u≠pairCenter a b o j := fun u=>pairLocalEmbedding_no_center p i u j
  have hE (x : pairInterior p i ⊕ Fin 2) (hx : σ x≠x) (hx0 : x≠.inr 0) :
      G.Adj (f (σ x)) (f x) := (primal_adj _ _ _).mpr (hedge x hx hx0)
  by_cases hi : i=0 ∨ i=1
  · have H : pairPortCenterIndex (pairEnds i 0)=pairPortCenterIndex (pairEnds i 1) := by
      rcases hi with rfl|rfl <;> rfl
    have hu := hport 0
    have hv := hport 1
    rw [←H] at hv
    have out := FluxPermCycle.one_artificial_cycleType G hc f
      (pairCenter a b o (pairPortCenterIndex (pairEnds i 0))) (ho _) (.inr 0) (.inr 1)
      (by simp) hu hv.symm σ hσ hE
    simpa only [if_pos hi] using out
  · have hi' : i=2 ∨ i=3 := by fin_cases i <;> simp_all
    have E0 : pairPortCenterIndex (pairEnds i 0)=0 := by rcases hi' with rfl|rfl <;> rfl
    have E1 : pairPortCenterIndex (pairEnds i 1)=1 := by rcases hi' with rfl|rfl <;> rfl
    have hu := hport 0; rw [E0] at hu
    have hv := hport 1; rw [E1] at hv
    have he : G.Adj (pairCenter a b o 1) (pairCenter a b o 0) :=
      ((primal_adj _ _ _).mpr (pair_center_edge_in_cross p i hi')).symm
    have out := FluxPermCycle.two_artificial_cycleType G hc f
      (pairCenter a b o 0) (pairCenter a b o 1) (ho 0) (ho 1) he (.inr 0) (.inr 1)
      (by simp) hu hv.symm σ hσ hE
    simpa only [if_neg hi] using out

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior

open scoped Matrix ComplexOrder

/-- Exact general block determinant with the actual nonsingular inverse. -/
theorem det_sector_schur {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (D : Matrix m m ℂ)
    (B : Matrix m n ℂ) (C : Matrix n m ℂ) (A : Matrix n n ℂ)
    (hD : IsUnit D) :
    (Matrix.fromBlocks D B C A).det = D.det * (A - C*D⁻¹*B).det := by
  letI : Invertible D := hD.invertible
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]

/-- The actual lower-right inverse block of a unit-diagonal bipartite block matrix. -/
theorem inverse_opposite_block {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℂ) (C : Matrix n m ℂ)
    (h : IsUnit (1-C*B : Matrix n n ℂ)) (i j : n) :
    ((Matrix.fromBlocks (1 : Matrix m m ℂ) B C (1 : Matrix n n ℂ))⁻¹)
        (Sum.inr i) (Sum.inr j) = ((1-C*B : Matrix n n ℂ)⁻¹) i j := by
  letI : Invertible (1 : Matrix m m ℂ) := invertibleOne
  letI : Invertible (1-C*(⅟(1 : Matrix m m ℂ))*B : Matrix n n ℂ) :=
    (show IsUnit (1-C*(⅟(1 : Matrix m m ℂ))*B : Matrix n n ℂ) by simpa using h).invertible
  letI := Matrix.fromBlocks₁₁Invertible (1 : Matrix m m ℂ) B C (1 : Matrix n n ℂ)
  rw [← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq]
  simp [Matrix.invOf_eq_nonsing_inv]

/-- The Schur complement of I+i t times the physical bipartite adjacency. -/
lemma bipartite_schur_eq_gram {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) (t : ℝ) :
    (1-(Complex.I*(t:ℂ)) • Cᴴ * ((Complex.I*(t:ℂ)) • C) : Matrix n n ℂ) =
    1+t^2 • (Cᴴ*C) := by
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have h : (Complex.I*(t:ℂ))*(Complex.I*(t:ℂ)) = -((t^2:ℝ):ℂ) := by
    push_cast
    calc
      _ = Complex.I^2*(t:ℂ)^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [h,neg_smul,sub_neg_eq_add]
  rfl

theorem actual_internal_inverse_block {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (C : Matrix m n ℂ) (t : ℝ) (i j : n) :
    ((Matrix.fromBlocks (1 : Matrix m m ℂ) ((Complex.I*(t:ℂ)) • C)
        ((Complex.I*(t:ℂ)) • Cᴴ) (1 : Matrix n n ℂ))⁻¹)
      (Sum.inr i) (Sum.inr j) =
    ((1+t^2 • (Cᴴ*C) : Matrix n n ℂ)⁻¹) i j := by
  have hS := bipartite_schur_eq_gram C t
  have hp : (t^2 • (Cᴴ*C)).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self C).smul (sq_nonneg t)
  have he : (1+t^2 • (Cᴴ*C) : Matrix n n ℂ).PosDef :=
    Matrix.PosDef.one.add_posSemidef hp
  have hu : IsUnit (1-(Complex.I*(t:ℂ)) • Cᴴ * ((Complex.I*(t:ℂ)) • C) : Matrix n n ℂ) := hS ▸ he.isUnit
  rw [inverse_opposite_block _ _ hu, hS]


end Astra2.BenzenoidOneInterior

end


section

namespace Astra2.BenzenoidOneInterior

open scoped ComplexOrder Matrix

lemma scalar_contraction_bound (a c b : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (ha1 : a ≤ 1) (hc1 : c ≤ 1)
    (hbc : b^2 ≤ a*c) (hcomp : b^2 ≤ (1-a)*(1-c)) :
    b ≤ 1/2 ∧ b^2 ≤ a ∧ b^2 ≤ c := by
  have hs : b^2 ≤ (1/2:ℝ)^2 := by
    by_cases h : a+c ≤ 1
    · have h' := mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 1+a+c)
      nlinarith only [hbc,h',sq_nonneg (a-c)]
    · have hsum : (1-a)+(1-c) ≤ 1 := by linarith
      have h' := mul_nonneg (sub_nonneg.mpr hsum) (by linarith : 0 ≤ 1+(1-a)+(1-c))
      nlinarith only [hcomp,h',sq_nonneg ((1-a)-(1-c))]
  have hh : b ≤ 1/2 := by
    by_contra hn
    have hpos : 0 < (b-1/2)*(b+1/2) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [hs,hpos]
  exact ⟨hh,hbc.trans (by simpa using mul_le_mul_of_nonneg_left hc1 ha),
    hbc.trans (by simpa using mul_le_mul_of_nonneg_right ha1 hc)⟩

lemma psd_two_offdiag_bound (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosSemidef) :
    ‖A 0 1‖^2 ≤ (A 0 0).re * (A 1 1).re := by
  have h0 := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 0 0)).2
  have h1 := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 1 1)).2
  change (A 0 0).im = 0 at h0
  change (A 1 1).im = 0 at h1
  have hd : 0 ≤ A.det.re := (RCLike.nonneg_iff.mp hA.det_nonneg).1
  rw [Matrix.det_fin_two, ← hA.isHermitian.apply 1 0] at hd
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im,h0,h1,mul_zero,sub_zero] at hd
  have hn : ‖A 0 1‖^2 = (A 0 1).re^2 + (A 0 1).im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  nlinarith only [hd,hn]

/-- Every positive contraction on two coordinates has effective off-diagonal
    modulus at most one half, and the two diagonal Cauchy bounds. -/
theorem psd_contraction_two (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.PosSemidef) (hB : (1-A).PosSemidef) :
    ‖A 0 1‖ ≤ 1/2 ∧ ‖A 0 1‖^2 ≤ (A 0 0).re ∧
      ‖A 0 1‖^2 ≤ (A 1 1).re := by
  have ha : 0 ≤ (A 0 0).re := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 0 0)).1
  have hc : 0 ≤ (A 1 1).re := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 1 1)).1
  have ha' : 0 ≤ ((1-A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re :=
    (RCLike.nonneg_iff.mp (hB.diag_nonneg : 0 ≤ (1-A) 0 0)).1
  have hc' : 0 ≤ ((1-A : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re :=
    (RCLike.nonneg_iff.mp (hB.diag_nonneg : 0 ≤ (1-A) 1 1)).1
  have ha1 : (A 0 0).re ≤ 1 := by simpa [Matrix.sub_apply,Matrix.one_apply] using ha'
  have hc1 : (A 1 1).re ≤ 1 := by simpa [Matrix.sub_apply,Matrix.one_apply] using hc'
  have hcomp := psd_two_offdiag_bound (1-A) hB
  have hcomp' : ‖A 0 1‖^2 ≤ (1-(A 0 0).re)*(1-(A 1 1).re) := by
    simpa [Matrix.sub_apply,Matrix.one_apply] using hcomp
  exact scalar_contraction_bound _ _ _ ha hc (norm_nonneg _) ha1 hc1
    (psd_two_offdiag_bound A hA) hcomp'


end Astra2.BenzenoidOneInterior

end


section

namespace Astra2.BenzenoidOneInterior

open scoped ComplexOrder Matrix

/-- The opposite-colour block of the internal inverse, expressed as a Gram
    resolvent, is positive and bounded above by the identity. -/
theorem gram_inverse_contraction {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ((1+x • (Cᴴ * C) : Matrix n n ℂ)⁻¹).PosSemidef ∧
    (1-(1+x • (Cᴴ * C) : Matrix n n ℂ)⁻¹).PosSemidef := by
  let X : Matrix n n ℂ := x • (Cᴴ*C)
  let G : Matrix n n ℂ := 1+X
  have hX : X.PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self C).smul hx
  have hG : G.PosDef := Matrix.PosDef.one.add_posSemidef hX
  have hGi : G⁻¹.PosSemidef := hG.inv.posSemidef
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hGG := Matrix.mul_nonsing_inv G hdet
  have hG'G := Matrix.nonsing_inv_mul G hdet
  have hX2 : (X*X).PosSemidef := by
    simpa only [hX.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self X
  have hQ : (X+X*X).PosSemidef := hX.add hX2
  have hc := hQ.conjTranspose_mul_mul_same G⁻¹
  rw [hGi.isHermitian.eq] at hc
  have hform : X+X*X=G*G-G := by
    unfold G
    noncomm_ring
  have he : G⁻¹*(X+X*X)*G⁻¹=1-G⁻¹ := by
    rw [hform,mul_sub,sub_mul,←mul_assoc G⁻¹ G G,hG'G,one_mul,hGG,one_mul]
  rw [he] at hc
  exact ⟨hGi,hc⟩

theorem general_contraction_offdiag {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (hP : P.PosSemidef) (hQ : (1-P).PosSemidef)
    (u v : n) (huv : u≠v) :
    ‖P u v‖ ≤ 1/2 ∧ ‖P u v‖^2 ≤ (P u u).re ∧
      ‖P u v‖^2 ≤ (P v v).re := by
  let e : Fin 2 → n := ![u,v]
  have hP' : (P.submatrix e e).PosSemidef := hP.submatrix e
  have hQ' : (1-P.submatrix e e).PosSemidef := by
    have hh := hQ.submatrix e
    convert hh using 1
    ext i j
    simp only [Matrix.sub_apply,Matrix.submatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply,e,huv,huv.symm]
  simpa [Matrix.submatrix_apply,e] using
    psd_contraction_two (P.submatrix e e) hP' hQ'


end Astra2.BenzenoidOneInterior

end


section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder

lemma reindex_inverse {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (e : n ≃ m) (hA : IsUnit A) :
    (A.submatrix e e)⁻¹=A⁻¹.submatrix e e := by
  let B := A.submatrix e e
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdet' : IsUnit B.det := by
    unfold B
    rw [Matrix.det_submatrix_equiv_self]
    exact hdet
  have he : B*(A⁻¹.submatrix e e)=1 := by
    unfold B
    rw [Matrix.submatrix_mul_equiv,Matrix.mul_nonsing_inv _ hdet,Matrix.submatrix_one_equiv e]
  calc
    B⁻¹=B⁻¹*1 := by simp
    _=B⁻¹*(B*(A⁻¹.submatrix e e)) := by rw [he]
    _=A⁻¹.submatrix e e := Matrix.nonsing_inv_mul_cancel_left _ _ hdet'

def splitColor {ι : Type*} (color : ι → Bool) (s : Bool) :=
  Equiv.sumCompl (fun i=>color i≠s)

noncomputable def bipartiteBlock {ι : Type*} (color : ι → Bool) (s : Bool)
    (A : Matrix ι ι ℂ) :
    Matrix {i // color i≠s} {i // ¬color i≠s} ℂ := fun i j=>A i.val j.val

theorem bipartite_reindex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (s : Bool)
    (hA : A.IsHermitian) (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ) :
    (1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ).submatrix
      (splitColor color s) (splitColor color s) =
      Matrix.fromBlocks (1 : Matrix {i // color i≠s} {i // color i≠s} ℂ)
        ((Complex.I*(t:ℂ)) • bipartiteBlock color s A)
        ((Complex.I*(t:ℂ)) • (bipartiteBlock color s A)ᴴ)
        (1 : Matrix {i // ¬color i≠s} {i // ¬color i≠s} ℂ) := by
  classical
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · have hc : color i.val=color j.val := by
      have hi := i.property
      have hj := j.property
      cases h₁ : color i.val <;> cases h₂ : color j.val <;> cases s <;> simp_all
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,hz _ _ hc,Subtype.ext_iff]
  · have hn : i.val≠j.val := by intro e; exact i.property (e.symm ▸ not_not.mp j.property)
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,bipartiteBlock,hn]
  · have hn : i.val≠j.val := by intro e; exact j.property (e ▸ not_not.mp i.property)
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,bipartiteBlock,Matrix.conjTranspose_apply,hn]
    exact Or.inl (hA.apply i.val j.val).symm
  · have hc : color i.val=color j.val :=
      (not_not.mp i.property).trans (not_not.mp j.property).symm
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,hz _ _ hc,Subtype.ext_iff]

theorem bipartite_det_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (s : Bool)
    (hA : A.IsHermitian) (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ) :
    0 < (1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ).det := by
  classical
  let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
  let C := bipartiteBlock color s A
  have hh : D.det=(1+t^2 • (Cᴴ*C) : Matrix {i // ¬color i≠s} {i // ¬color i≠s} ℂ).det := by
    rw [←Matrix.det_submatrix_equiv_self (splitColor color s) D]
    change (D.submatrix (splitColor color s) (splitColor color s)).det=_
    rw [show D.submatrix (splitColor color s) (splitColor color s)=_ from bipartite_reindex A color s hA hz t]
    rw [det_sector_schur _ _ _ _ isUnit_one,Matrix.det_one,one_mul,inv_one,Matrix.mul_one,bipartite_schur_eq_gram]
  rw [show (1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ).det=D.det from rfl,hh]
  exact (Matrix.PosDef.one.add_posSemidef
    ((Matrix.posSemidef_conjTranspose_mul_self C).smul (sq_nonneg t))).det_pos

theorem bipartite_same_color_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (s : Bool)
    (hA : A.IsHermitian) (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ)
    (u v : {i // ¬color i≠s}) :
    ((1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ)⁻¹) u.val v.val =
    ((1+t^2 • ((bipartiteBlock color s A)ᴴ*bipartiteBlock color s A) :
      Matrix {i // ¬color i≠s} {i // ¬color i≠s} ℂ)⁻¹) u v := by
  classical
  let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr
    (isUnit_iff_ne_zero.mpr (ne_of_gt (bipartite_det_positive A color s hA hz t)))
  have he : D⁻¹ u.val v.val =
      (D.submatrix (splitColor color s) (splitColor color s))⁻¹ (Sum.inr u) (Sum.inr v) := by
    rw [reindex_inverse D _ hD]
    rfl
  change D⁻¹ u.val v.val=_
  rw [he,show D.submatrix (splitColor color s) (splitColor color s)=_ from bipartite_reindex A color s hA hz t]
  exact actual_internal_inverse_block _ _ _ _


end Astra2.BenzenoidOneInterior

end


section
namespace Astra2.BenzenoidFive

lemma one_sub_cos_add_le_narrow (a b : ℝ) :
    1 - Real.cos (a + b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  have h1 : 1 - Real.cos (a + b) = 2 * Real.sin ((a + b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a + b) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at this
    linarith
  have h2 : 1 - Real.cos a = 2 * Real.sin (a / 2) ^ 2 := by
    have := Real.cos_two_mul (a / 2)
    have hsq := Real.sin_sq_add_cos_sq (a / 2)
    rw [show 2 * (a / 2) = a by ring] at this
    linarith
  have h3 : 1 - Real.cos b = 2 * Real.sin (b / 2) ^ 2 := by
    have := Real.cos_two_mul (b / 2)
    have hsq := Real.sin_sq_add_cos_sq (b / 2)
    rw [show 2 * (b / 2) = b by ring] at this
    linarith
  rw [h1, h2, h3, show (a + b) / 2 = a / 2 + b / 2 by ring, Real.sin_add]
  nlinarith [sq_nonneg (Real.sin (a / 2) * Real.cos (b / 2) - Real.cos (a / 2) * Real.sin (b / 2)),
    sq_nonneg (Real.sin (a / 2)), sq_nonneg (Real.sin (b / 2)),
    Real.cos_sq_le_one (a / 2), Real.cos_sq_le_one (b / 2)]




end Astra2.BenzenoidFive

end


section

namespace Astra2.BenzenoidOneInterior

open Astra2.BenzenoidFive

noncomputable def rgap (φ : ℝ) : ℝ := 1 - Real.cos φ

lemma rgap_nonneg (φ : ℝ) : 0 ≤ rgap φ := by
  exact sub_nonneg.mpr (Real.cos_le_one _)

lemma rgap_add (a b : ℝ) : rgap (a + b) ≤ 2 * rgap a + 2 * rgap b := by
  simpa [rgap] using one_sub_cos_add_le_narrow a b

noncomputable def coreDet
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) : ℝ :=
  d₁ * d₂ * d₃ -
    d₃ * (x^2 + b₁^2 - 2*x*b₁*Real.cos φ₁) -
    d₁ * (x^2 + b₂^2 - 2*x*b₂*Real.cos φ₂) -
    d₂ * (x^2 + b₃^2 - 2*x*b₃*Real.cos φ₃) +
  2 * (x^3 - x^2 * (b₁*Real.cos φ₁ + b₂*Real.cos φ₂ + b₃*Real.cos φ₃) +
    x * (b₁*b₂*Real.cos (φ₁+φ₂) + b₂*b₃*Real.cos (φ₂+φ₃) +
         b₃*b₁*Real.cos (φ₃+φ₁)) - b₁*b₂*b₃*Real.cos (φ₁+(φ₂+φ₃)))

/-- Actual expanded three-sector determinant difference, with quantitative
    strict residuals of the inner one-vertex compensation. -/
lemma core_align_quantitative
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ)
    (hx : 0 ≤ x) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hd₁ : x ≤ d₁) (hd₂ : x ≤ d₂) (hd₃ : x + 1 ≤ d₃)
    (hhalf : 2*b₁ ≤ x) (hcomp : x + 2*b₂*b₃ ≤ x*(d₃-x)) :
    2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
      x*b₃*(d₂-x)*rgap φ₃) ≤
    coreDet x d₁ d₂ d₃ b₁ b₂ b₃ 0 0 0 -
      coreDet x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ := by
  have hB : 0 ≤ b₁*b₂*b₃ := by positivity
  have h1 : 0 ≤ x*b₁*(d₃-x) - 2*b₁*b₂*b₃ - x*b₁ := by
    calc
      0 ≤ x*(d₃-x)*b₁ - (x+2*b₂*b₃)*b₁ :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hcomp hb₁)
      _ = _ := by ring
  have h23 : 0 ≤ x*b₂*b₃ - 2*b₁*b₂*b₃ := by
    calc
      0 ≤ x*(b₂*b₃) - (2*b₁)*(b₂*b₃) :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hhalf (mul_nonneg hb₂ hb₃))
      _ = _ := by ring
  have ha := mul_nonneg h1 (rgap_nonneg φ₁)
  have hc := mul_nonneg h23 (rgap_nonneg (φ₂+φ₃))
  have hd := mul_nonneg (mul_nonneg (mul_nonneg hx hb₁) hb₂) (rgap_nonneg (φ₁+φ₂))
  have he := mul_nonneg (mul_nonneg (mul_nonneg hx hb₃) hb₁) (rgap_nonneg (φ₃+φ₁))
  have hf := mul_nonneg hB (sub_nonneg.mpr (rgap_add φ₁ (φ₂+φ₃)))
  let R := (x*b₁*(d₃-x)-2*b₁*b₂*b₃-x*b₁)*rgap φ₁ +
      (x*b₂*b₃-2*b₁*b₂*b₃)*rgap (φ₂+φ₃) +
      (x*b₁*b₂)*rgap (φ₁+φ₂) + (x*b₃*b₁)*rgap (φ₃+φ₁) +
      (b₁*b₂*b₃)*(2*rgap φ₁+2*rgap (φ₂+φ₃)-rgap (φ₁+(φ₂+φ₃)))
  have hR : 0 ≤ R := add_nonneg (add_nonneg (add_nonneg (add_nonneg ha hc) hd) he) hf
  calc
    _ ≤ 2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
        x*b₃*(d₂-x)*rgap φ₃) + 2*R :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) hR)
    _ = _ := by
      unfold R coreDet rgap
      simp only [add_zero, Real.cos_zero]
      ring

/-- Actual real three-terminal Schur determinant after effective alignment. -/
lemma core_glue_det
    (x da db dc p q u v b : ℝ) :
    Matrix.det (!![da+u,x-b,p; x-b,db+v,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ) =
     Matrix.det (!![da,x,p; x,db,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ)
       + (db*dc-q^2)*u + (da*dc-p^2)*v + dc*(u*v-b^2) + 2*(x*dc-p*q)*b := by
  simp [Matrix.det_fin_three]
  ring

lemma core_glue_nonnegative_coefficient
    (x dc p q : ℝ) (hx : 0 ≤ x) (hd : x ≤ dc)
    (hp : 0 ≤ p) (hpp : p ≤ x) (hq : 0 ≤ q) (hqq : q ≤ x) :
    0 ≤ x*dc-p*q := by
  have h₁ := mul_le_mul_of_nonneg_right hpp hq
  have h₂ := mul_le_mul_of_nonneg_left hqq hx
  have h₃ := mul_le_mul_of_nonneg_left hd hx
  linarith


end Astra2.BenzenoidOneInterior

end


section

namespace Astra2.BenzenoidOneInterior

/-- Schur sector data: the internal determinant, effective terminal diagonal
    increments, and rotated modulus of the terminal coupling. -/
structure SectorData where
  D : ℝ
  α : ℝ
  β : ℝ
  b : ℝ

def SectorData.Valid (x : ℝ) (s : SectorData) : Prop :=
  0 < s.D ∧ 0 ≤ s.α ∧ 0 ≤ s.β ∧ 0 ≤ s.b ∧
  2*s.b ≤ x ∧ s.b^2 ≤ x*s.α ∧ s.b^2 ≤ x*s.β ∧ s.b^2 ≤ s.α*s.β

def SectorData.InvariantsLE (s t : SectorData) : Prop :=
  s.D ≤ t.D ∧ s.D*s.α ≤ t.D*t.α ∧ s.D*s.β ≤ t.D*t.β ∧
  s.D*(s.α*s.β-s.b^2) ≤ t.D*(t.α*t.β-t.b^2) ∧ s.D*s.b ≤ t.D*t.b

noncomputable def gluedScore (x : ℝ) (s t u : SectorData) (φ ψ χ : ℝ) : ℝ :=
  s.D*t.D*u.D *
    coreDet x (1+x+s.α+u.β) (1+x+s.β+t.α) (1+x+t.β+u.α)
      s.b t.b u.b φ ψ χ

theorem gluedScore_align (x : ℝ) (s t u : SectorData) (φ ψ χ : ℝ)
    (hx : 0 ≤ x) (hs : s.Valid x) (ht : t.Valid x) (hu : u.Valid x) :
    gluedScore x s t u φ ψ χ ≤ gluedScore x s t u 0 0 0 := by
  obtain ⟨hDs,has,hbs,hss,hhalf,_,_,_⟩ := hs
  obtain ⟨hDt,hat,hbt,hst,_,_,htc,_⟩ := ht
  obtain ⟨hDu,hau,hbu,hsu,_,huc,_,_⟩ := hu
  have hc : x+2*t.b*u.b ≤ x*((1+x+t.β+u.α)-x) := by
    nlinarith only [htc,huc,sq_nonneg (t.b-u.b)]
  have he := core_align_quantitative x (1+x+s.α+u.β) (1+x+s.β+t.α)
    (1+x+t.β+u.α) s.b t.b u.b φ ψ χ hx hss hst hsu
      (by linarith) (by linarith) (by linarith) hhalf hc
  have ha := rgap_nonneg φ
  have hb := rgap_nonneg ψ
  have hχ := rgap_nonneg χ
  have hnon : 0 ≤ 2*(x*s.b*rgap φ+
    x*t.b*((1+x+s.α+u.β)-x)*rgap ψ+
    x*u.b*((1+x+s.β+t.α)-x)*rgap χ) := by
    have h₁ : 0≤(1+x+s.α+u.β)-x := by linarith
    have h₂ : 0≤(1+x+s.β+t.α)-x := by linarith
    positivity
  have hdet := sub_nonneg.mp (hnon.trans he)
  exact mul_le_mul_of_nonneg_left hdet (by positivity)

noncomputable def outsideDet (x a b c d r s : ℝ) : ℝ :=
  (Matrix.det (!![1+x+a,x,x-r; x,1+x+b,x-s; x-r,x-s,1+x+c+d] :
    Matrix (Fin 3) (Fin 3) ℝ))

/-- The actual outside Schur determinant is strictly positive even with one
    entire sector's terminal correction omitted. This is a polynomial proof,
    using the two remaining sector positive-compression inequalities. -/
lemma outsideDet_pos (x a b c d r s : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hR : r^2≤a*d) (hS : s^2≤b*c) :
    0 < outsideDet x a b c d r s := by
  have hform : outsideDet x a b c d r s =
    (1+a)*(1+b)+(1+a)*c+(1+b)*d+(1+a)*(b*c-s^2)+(1+b)*(a*d-r^2) +
      x*(a*b+a*c+(a*d-r^2)+2*a*s+2*a+(b*c-s^2)+b*d+2*b*r+2*b+
        2*c+2*d+2*r*s+2*r+2*s+3) := by
    simp [outsideDet,Matrix.det_fin_three]
    ring
  rw [hform]
  have hR' := sub_nonneg.mpr hR
  have hS' := sub_nonneg.mpr hS
  positivity

lemma aligned_core_is_det (x d₁ d₂ d₃ b₁ b₂ b₃ : ℝ) :
    coreDet x d₁ d₂ d₃ b₁ b₂ b₃ 0 0 0 =
      Matrix.det (!![d₁,x-b₁,x-b₃; x-b₁,d₂,x-b₂; x-b₃,x-b₂,d₃] :
        Matrix (Fin 3) (Fin 3) ℝ) := by
  simp [coreDet,Matrix.det_fin_three]
  ring

lemma two_by_two_coefficient (x d e q : ℝ) (hx : 0 ≤ x)
    (hd : x ≤ d) (he : x ≤ e) (hq : 0 ≤ q) (hqq : q ≤ x) :
    0 ≤ d*e-q^2 := by
  have h₁ : 0 ≤ (d-x)*e := mul_nonneg (sub_nonneg.mpr hd) (hx.trans he)
  have h₂ : 0 ≤ x*(e-x) := mul_nonneg hx (sub_nonneg.mpr he)
  have h₃ : 0 ≤ (x-q)*(x+q) := mul_nonneg (sub_nonneg.mpr hqq) (add_nonneg hx hq)
  nlinarith only [h₁,h₂,h₃]

/-- After effective alignment the five physically meaningful invariant
    comparisons suffice for replacing one actual sector. -/
theorem gluedScore_replace_first (x : ℝ) (s s' t u : SectorData)
    (hx : 0 ≤ x) (ht : t.Valid x) (hu : u.Valid x) (hle : s.InvariantsLE s') :
    gluedScore x s t u 0 0 0 ≤ gluedScore x s' t u 0 0 0 := by
  obtain ⟨hDt,hat,hbt,hst,hht,_,_,hct⟩ := ht
  obtain ⟨hDu,hau,hbu,hsu,hhu,_,_,hcu⟩ := hu
  obtain ⟨hD,hA,hB,hP,hC⟩ := hle
  let da := 1+x+u.β
  let db := 1+x+t.α
  let dc := 1+x+t.β+u.α
  let p := x-u.b
  let q := x-t.b
  let K := outsideDet x u.β t.α t.β u.α u.b t.b
  have hk : 0 ≤ K := (outsideDet_pos x u.β t.α t.β u.α u.b t.b hx hbu hat hbt hau hsu hst
    (by simpa [mul_comm] using hcu) hct).le
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp1 : p ≤ x := by dsimp [p]; linarith
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ x := by dsimp [q]; linarith
  have hda : x ≤ da := by dsimp [da]; linarith
  have hdb : x ≤ db := by dsimp [db]; linarith
  have hdc : x ≤ dc := by dsimp [dc]; linarith
  let A := db*dc-q^2
  let B := da*dc-p^2
  let C := 2*(x*dc-p*q)
  have hA0 : 0 ≤ A := two_by_two_coefficient _ _ _ _ hx hdb hdc hq0 hq1
  have hB0 : 0 ≤ B := two_by_two_coefficient _ _ _ _ hx hda hdc hp0 hp1
  have hC0 : 0 ≤ C := mul_nonneg (by norm_num)
    (core_glue_nonnegative_coefficient _ _ _ _ hx hdc hp0 hp1 hq0 hq1)
  have hc0 : 0 ≤ dc := hx.trans hdc
  have he (v : SectorData) : gluedScore x v t u 0 0 0 =
      (t.D*u.D)*(K*v.D+A*(v.D*v.α)+B*(v.D*v.β)+
        dc*(v.D*(v.α*v.β-v.b^2))+C*(v.D*v.b)) := by
    unfold gluedScore
    rw [aligned_core_is_det]
    have hdet := core_glue_det x da db dc p q v.α v.β v.b
    unfold da db dc p q at hdet
    rw [show 1+x+v.α+u.β=1+x+u.β+v.α by ring] 
    rw [show 1+x+v.β+t.α=1+x+t.α+v.β by ring]
    rw [hdet]
    unfold K A B C da db dc p q outsideDet
    ring
  rw [he,he]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hDt.le hDu.le)
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hD hk) (mul_le_mul_of_nonneg_left hA hA0))
    (mul_le_mul_of_nonneg_left hB hB0)) (mul_le_mul_of_nonneg_left hP hc0))
    (mul_le_mul_of_nonneg_left hC hC0)

lemma gluedScore_rotate (x : ℝ) (s t u : SectorData) :
    gluedScore x s t u 0 0 0=gluedScore x t u s 0 0 0 := by
  simp [gluedScore,coreDet]
  ring

theorem three_sector_invariant_comparison (x : ℝ) (s s' t t' u u' : SectorData)
    (φ ψ χ : ℝ) (hx : 0 ≤ x)
    (hs : s.Valid x) (ht : t.Valid x) (hu : u.Valid x)
    (hs' : s'.Valid x) (ht' : t'.Valid x) (hu' : u'.Valid x)
    (hss : s.InvariantsLE s') (htt : t.InvariantsLE t') (huu : u.InvariantsLE u') :
    gluedScore x s t u φ ψ χ ≤ gluedScore x s' t' u' 0 0 0 := by
  calc
    _ ≤ gluedScore x s t u 0 0 0 := gluedScore_align x s t u φ ψ χ hx hs ht hu
    _ ≤ gluedScore x s' t u 0 0 0 := gluedScore_replace_first x s s' t u hx ht hu hss
    _ = gluedScore x t u s' 0 0 0 := gluedScore_rotate x s' t u
    _ ≤ gluedScore x t' u s' 0 0 0 := gluedScore_replace_first x t t' u s' hx hu hs' htt
    _ = gluedScore x u s' t' 0 0 0 := gluedScore_rotate x t' u s'
    _ ≤ gluedScore x u' s' t' 0 0 0 := gluedScore_replace_first x u u' s' t' hx hs' ht' huu
    _ = _ := gluedScore_rotate x u' s' t'


end Astra2.BenzenoidOneInterior

end


section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder

noncomputable def terminalCouplingB {ι : Type*} [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (t : ℝ) : Matrix ι (Fin 2) ℂ :=
  fun i j=>if i=e j then Complex.I*(t:ℂ)*z j else 0

noncomputable def terminalCouplingC {ι : Type*} [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (t : ℝ) : Matrix (Fin 2) ι ℂ :=
  fun i j=>if j=e i then Complex.I*(t:ℂ)*star (z i) else 0

noncomputable def effectiveSector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (D : Matrix ι ι ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -(terminalCouplingC e z t*D⁻¹*terminalCouplingB e z t)

lemma terminalCoupling_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (P : Matrix ι ι ℂ) (t : ℝ)
    (i j : Fin 2) :
    (terminalCouplingC e z t*P*terminalCouplingB e z t) i j =
      -((t^2:ℝ):ℂ)*star (z i)*P (e i) (e j)*z j := by
  classical
  have he (k : ι) : (terminalCouplingC e z t*P) i k =
      Complex.I*(t:ℂ)*star (z i)*P (e i) k := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (e i)]
    · simp [terminalCouplingC]
    · intro a _ hne; simp [terminalCouplingC,hne]
    · simp
  rw [Matrix.mul_apply,Finset.sum_eq_single (e j)]
  · rw [he]
    simp only [terminalCouplingB,if_pos rfl]
    push_cast
    calc
      _=Complex.I^2*(t:ℂ)^2*star (z i)*P (e i) (e j)*z j := by ring
      _=_ := by rw [Complex.I_sq]; ring
  · intro a _ hne; simp [terminalCouplingB,hne]
  · simp

lemma effectiveSector_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (D : Matrix ι ι ℂ) (t : ℝ) (i j : Fin 2) :
    effectiveSector e z D t i j =
      ((t^2:ℝ):ℂ)*star (z i)*D⁻¹ (e i) (e j)*z j := by
  rw [effectiveSector,Matrix.neg_apply,terminalCoupling_product]
  ring

noncomputable def gramSector (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i j=>(x:ℂ)*star (z i)*P i j*z j

lemma gramSector_posSemidef (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ)
    (x : ℝ) (hx : 0 ≤ x) (hP : P.PosSemidef) :
    (gramSector P z x).PosSemidef := by
  let U := Matrix.diagonal z
  have h := (hP.conjTranspose_mul_mul_same U).smul hx
  convert h using 1
  ext i j
  simp [gramSector,U,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply]
  ring

lemma gramSector_diag (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x : ℝ)
    (hz : ∀ i,‖z i‖=1) (i : Fin 2) : gramSector P z x i i=(x:ℂ)*P i i := by
  have h : star (z i)*z i=1 := by
    apply Complex.ext
    · simp [Complex.star_def,Complex.mul_re,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz]
    · simp [Complex.star_def,Complex.mul_im]; ring
  unfold gramSector
  calc
    _=(x:ℂ)*P i i*(star (z i)*z i) := by ring
    _=_ := by rw [h,mul_one]

lemma gramSector_norm (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x : ℝ)
    (hx : 0 ≤ x) (hz : ∀ i,‖z i‖=1) (i j : Fin 2) :
    ‖gramSector P z x i j‖=x*‖P i j‖ := by
  simp [gramSector,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,hz]

noncomputable def dataOf (d : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) : SectorData :=
  ⟨d,(S 0 0).re,(S 1 1).re,‖S 0 1‖⟩

theorem gramSector_dataValid (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x d : ℝ)
    (hx : 0 ≤ x) (hd : 0 < d) (hz : ∀ i,‖z i‖=1)
    (hP : P.PosSemidef) (hQ : (1-P).PosSemidef) :
    (dataOf d (gramSector P z x)).Valid x := by
  have h := psd_contraction_two P hP hQ
  have hS := gramSector_posSemidef P z x hx hP
  have hS0 : 0 ≤ (gramSector P z x 0 0).re :=
    (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ gramSector P z x 0 0)).1
  have hS1 : 0 ≤ (gramSector P z x 1 1).re :=
    (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ gramSector P z x 1 1)).1
  change 0<d ∧ _ 
  refine ⟨hd,hS0,hS1,norm_nonneg _,?_,?_,?_,psd_two_offdiag_bound _ hS⟩
  · change 2*‖gramSector P z x 0 1‖≤x
    rw [gramSector_norm P z x hx hz]
    have hn := mul_le_mul_of_nonneg_left h.1 hx
    linarith
  · change ‖gramSector P z x 0 1‖^2≤x*(gramSector P z x 0 0).re
    rw [gramSector_norm P z x hx hz,gramSector_diag P z x hz]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left h.2.1 (sq_nonneg x)]
  · change ‖gramSector P z x 0 1‖^2≤x*(gramSector P z x 1 1).re
    rw [gramSector_norm P z x hx hz,gramSector_diag P z x hz]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg x)]


end Astra2.BenzenoidOneInterior

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def sectorInternalAdj {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) :
    Matrix (sectorInterior p i) (sectorInterior p i) ℂ :=
  physicalAdj (p.part i) θ Subtype.val

noncomputable def sectorD {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (sectorInterior p i) (sectorInterior p i) ℂ :=
  physicalShift (p.part i) θ Subtype.val t

noncomputable def sectorZ {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (j : Fin 2) : ℂ :=
  phaseZ θ (nextInInterior p i j).val (terminal a b s (sectorEnds i j))

noncomputable def sectorB {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (sectorInterior p i) (Fin 2) ℂ :=
  terminalCouplingB (nextInInterior p i) (sectorZ p i θ) t

noncomputable def sectorC {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (sectorInterior p i) ℂ :=
  terminalCouplingC (nextInInterior p i) (sectorZ p i θ) t

noncomputable def sectorS {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (nextInInterior p i) (sectorZ p i θ) (sectorD p i θ t) t

lemma sectorS_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    sectorS p i θ t= -sectorC p i θ t*(sectorD p i θ t)⁻¹*sectorB p i θ t := by
  simp [sectorS,effectiveSector,sectorC,sectorB,Matrix.neg_mul]

lemma sectorInternalAdj_hermitian {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) : (sectorInternalAdj p i θ).IsHermitian :=
  physicalAdj_hermitian _ _ hθ _

lemma sectorInternalAdj_same {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (u v : sectorInterior p i) (h : u.val.2.2=v.val.2.2) : sectorInternalAdj p i θ u v=0 :=
  physicalAdj_same_color _ _ _ _ _ h

theorem sectorD_pos {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) : 0 < (sectorD p i θ t).det :=
  bipartite_det_positive (sectorInternalAdj p i θ) (fun u=>u.val.2.2) s
    (sectorInternalAdj_hermitian p i θ hθ) (sectorInternalAdj_same p i θ) t

noncomputable def nextSameColor {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    {u : sectorInterior p i // ¬u.val.2.2≠s} :=
  ⟨nextInInterior p i j,not_not.mpr (next_color a b s i j)⟩

lemma nextSameColor_inj {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Injective (nextSameColor p i) :=
  fun _ _ h=>nextInInterior_injective p i (congrArg Subtype.val h)

noncomputable def sectorP {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let E := bipartiteBlock (fun u : sectorInterior p i=>u.val.2.2) s (sectorInternalAdj p i θ)
  ((1+t^2 • (Eᴴ*E))⁻¹).submatrix (nextSameColor p i) (nextSameColor p i)

theorem sectorP_contraction {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    (sectorP p i θ t).PosSemidef ∧ (1-sectorP p i θ t).PosSemidef := by
  classical
  let E := bipartiteBlock (fun u : sectorInterior p i=>u.val.2.2) s (sectorInternalAdj p i θ)
  have hc := gram_inverse_contraction E (t^2) (sq_nonneg t)
  let e := nextSameColor p i
  have he : Function.Injective e := nextSameColor_inj p i
  refine ⟨hc.1.submatrix e,?_⟩
  have hh := hc.2.submatrix e
  have hform : ((1-(1+t^2 • (Eᴴ*E))⁻¹).submatrix e e) =
      (1-sectorP p i θ t) := by
    ext j k
    simp only [Matrix.submatrix_apply,Matrix.sub_apply,sectorP]
    rw [Matrix.one_apply,Matrix.one_apply]
    have h : e j=e k ↔ j=k := he.eq_iff
    simp only [h]
    rfl
  rwa [hform] at hh

theorem sectorS_is_gram {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    sectorS p i θ t=gramSector (sectorP p i θ t) (sectorZ p i θ) (t^2) := by
  ext j k
  unfold sectorS
  rw [effectiveSector_apply]
  have h := bipartite_same_color_inverse (sectorInternalAdj p i θ)
    (fun u : sectorInterior p i=>u.val.2.2) s (sectorInternalAdj_hermitian p i θ hθ)
    (sectorInternalAdj_same p i θ) t (nextSameColor p i j) (nextSameColor p i k)
  change (sectorD p i θ t)⁻¹ (nextInInterior p i j) (nextInInterior p i k) = _ at h
  rw [h]
  rfl

theorem sectorS_psd_valid {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    (sectorS p i θ t).PosSemidef ∧
      (dataOf (sectorD p i θ t).det.re (sectorS p i θ t)).Valid (t^2) := by
  have hP := sectorP_contraction p i θ t
  have hD : 0 < (sectorD p i θ t).det.re :=
    (RCLike.pos_iff.mp (sectorD_pos p i θ hθ t)).1
  have hz : ∀ j,‖sectorZ p i θ j‖=1 := fun j=>phaseZ_norm θ _ _
  rw [sectorS_is_gram p i θ hθ t]
  exact ⟨gramSector_posSemidef _ _ _ (sq_nonneg t) hP.1,
    gramSector_dataValid _ _ _ _ (sq_nonneg t) hD hz hP.1 hP.2⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def localPhysicalEmbedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) ↪ Vertex :=
  ⟨fun j=>(localSectorVertex p i j).val,
    fun _ _ h=>(localSectorVertex_bijective p i).1 (Subtype.ext h)⟩

lemma localPhysicalEmbedding_inl {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (u : sectorInterior p i) :
    localPhysicalEmbedding p i (.inl u)=u.val := rfl

lemma localPhysicalEmbedding_inr {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    localPhysicalEmbedding p i (.inr j)=terminal a b s (sectorEnds i j) := rfl

lemma sector_terminal_edge_local {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2)
    (u : sectorInterior p i) :
    IsEdge (p.part i) (terminal a b s (sectorEnds i j)) u.val ↔ u=nextInInterior p i j := by
  rw [actual_sector_terminal_neigh p i (sectorEnds i j) (sectorEnds_ne i j)]
  have hn := ((sectorInterior_mem_iff p i u.val).mp u.property).2.1
  simp only [hn,false_or]
  refine ⟨?_,?_⟩
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg (fun w : sectorInterior p i=>w.val) h

lemma sector_B_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (u : sectorInterior p i) (j : Fin 2) (t : ℝ) :
    sectorB p i θ t u j =
      (by classical exact if IsEdge (p.part i) u.val (terminal a b s (sectorEnds i j)) then
        Complex.I*(t:ℂ)*phaseZ θ u.val (terminal a b s (sectorEnds i j)) else 0) := by
  classical
  have he : IsEdge (p.part i) u.val (terminal a b s (sectorEnds i j)) ↔
      u=nextInInterior p i j :=
    ⟨fun h=>(sector_terminal_edge_local p i j u).mp (physical_edge_symm h),
     fun h=>physical_edge_symm ((sector_terminal_edge_local p i j u).mpr h)⟩
  rw [he]
  by_cases h : u=nextInInterior p i j
  · subst u; simp [sectorB,terminalCouplingB,sectorZ]
  · simp [sectorB,terminalCouplingB,h]

lemma sector_C_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : sectorInterior p i) (j : Fin 2) (t : ℝ) :
    sectorC p i θ t j u =
      (by classical exact if IsEdge (p.part i) (terminal a b s (sectorEnds i j)) u.val then
        Complex.I*(t:ℂ)*phaseZ θ (terminal a b s (sectorEnds i j)) u.val else 0) := by
  classical
  rw [sector_terminal_edge_local p i j u]
  by_cases h : u=nextInInterior p i j
  · subst u; simp [sectorC,terminalCouplingC,sectorZ,phaseZ_star θ hθ]
  · simp [sectorC,terminalCouplingC,h]

noncomputable def localAmp {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (t : ℝ) (u v : ι ⊕ κ) : ℝ :=
  if u=v then (match u with | .inl _=>1 | .inr _=>0) else t

lemma localAmp_nonneg {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (t : ℝ)
    (ht : 0≤t) (u v : ι ⊕ κ) : 0≤localAmp t u v := by
  unfold localAmp
  split
  · cases u <;> norm_num
  · exact ht

theorem local_sector_matrix_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t)
      (0 : Matrix (Fin 2) (Fin 2) ℂ) =
    WeightedDet.weightedPhaseMatrix (fun u v=>IsEdge (p.part i) (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v))
      (localAmp t) (fun u v=>phaseZ θ (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v)) := by
  classical
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · simpa [sectorD,localAmp,WeightedDet.weightedPhaseMatrix,localPhysicalEmbedding_inl] using
      congrFun (congrFun (physicalShift_weighted (p.part i) θ (Subtype.val : sectorInterior p i → Vertex) t) u) v
  · rw [Matrix.fromBlocks_apply₁₂,sector_B_entry]
    simp [WeightedDet.weightedPhaseMatrix,localAmp,localPhysicalEmbedding_inl,localPhysicalEmbedding_inr]
  · rw [Matrix.fromBlocks_apply₂₁,sector_C_entry _ _ _ hθ]
    simp [WeightedDet.weightedPhaseMatrix,localAmp,localPhysicalEmbedding_inl,localPhysicalEmbedding_inr]
  · have hno : ¬ IsEdge (p.part i) (terminal a b s (sectorEnds i u)) (terminal a b s (sectorEnds i v)) := by
      intro h
      exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,localAmp,localPhysicalEmbedding_inr,hno,h]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder SimpleGraph BigOperators
open Matrix Equiv

lemma sector_cycleType_any_embedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (σ : Perm ι) (hσ : ∀ x,σ x≠x → IsEdge (p.part i) (f (σ x)) (f x)) :
    ∀ n∈σ.cycleType,n%4=2 := by
  let G := primalGraph (p.part i)
  let J := G.comap f
  let g : J →g G := ⟨f,fun {_ _} h=>h⟩
  have hc (u : ι) (q : J.Walk u u) (hq : q.IsCycle) : q.length%4=2 := by
    have hh := sector_all_cycle_parity hB huniq p i (q.map g)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=g) f.injective).mpr hq)
    simpa only [SimpleGraph.Walk.length_map] using hh
  exact FluxPermCycle.cycleType_mod_of_graph J hc σ
    (fun x hx=>(primal_adj _ _ _).mpr (hσ x hx))

theorem sector_weighted_norm_bound {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) (θ : Vertex → Vertex → ℝ) :
    ‖(WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun x y=>phaseZ θ (f x) (f y))).det‖ ≤
    ‖(WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)).det‖ := by
  exact WeightedDet.weighted_determinant_bound _ _ _ ha
    (fun x y _ => phaseZ_norm θ (f x) (f y))
    (fun σ hσ=>sector_cycleType_any_embedding hB huniq p i f σ hσ)

theorem sector_artificial_cycleType_any_embedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (σ : Perm ι) (hσ : σ u=v)
    (hedge : ∀ x,σ x≠x → x≠u → IsEdge (p.part i) (f (σ x)) (f x)) :
    ∃ L rest,σ.cycleType=L ::ₘ rest ∧ L%4=1 ∧ ∀ n∈rest,n%4=2 := by
  let G := primalGraph (p.part i)
  exact FluxPermCycle.one_artificial_cycleType G
    (fun _ q hq=>sector_all_cycle_parity hB huniq p i q hq) f (a,b,s) ho u v huv
    ((primal_adj _ _ _).mpr hu) ((primal_adj _ _ _).mpr hv).symm σ hσ
    (fun x hx hxu=>(primal_adj _ _ _).mpr (hedge x hx hxu))

theorem sector_directed_norm_bound {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (hno : ¬ IsEdge (p.part i) (f v) (f u))
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) (θ : Vertex → Vertex → ℝ) :
    let M := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun x y=>phaseZ θ (f x) (f y))
    let N := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)
    ‖(WeightedDet.addArc M u v).det-M.det‖≤‖(WeightedDet.addArc N u v).det-N.det‖ := by
  classical
  dsimp only
  rw [WeightedDet.det_arc_difference _ u v,WeightedDet.det_arc_difference _ u v]
  · exact WeightedDet.weighted_interface_norm_bound _ _ _ _ _ huv ha
      (fun x y _=>phaseZ_norm θ (f x) (f y))
      (sector_artificial_cycleType_any_embedding hB huniq p i f ho u v huv hu hv)
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]

theorem sector_directed_zero_nonneg {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (hno : ¬ IsEdge (p.part i) (f v) (f u))
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) :
    let N := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)
    0≤(WeightedDet.addArc N u v).det-N.det := by
  classical
  dsimp only
  rw [WeightedDet.det_arc_difference _ u v]
  · exact WeightedDet.weighted_interface_zero_nonneg _ _ _ _ huv ha
      (sector_artificial_cycleType_any_embedding hB huniq p i f ho u v huv hu hv)
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix

/-- The diagonal cofactor invariant is exactly the determinant with its one
    terminal retained but its diagonal set to zero. -/
theorem one_terminal_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) (k : Fin 2) :
    (Matrix.fromBlocks D (B.submatrix id (fun _ : Fin 1 => k))
      (C.submatrix (fun _ : Fin 1 => k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det =
      D.det * (-C*D⁻¹*B) k k := by
  rw [det_sector_schur _ _ _ _ hD,Matrix.det_fin_one]
  congr 1
  simp [Matrix.mul_apply,Matrix.submatrix_apply,Matrix.neg_apply,Finset.sum_neg_distrib,
    sub_eq_add_neg]

/-- The determinant with both terminal diagonals zero is the two-terminal
    Schur minor, multiplied by the physical internal determinant. -/
theorem two_terminal_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) :
    (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      D.det * (-C*D⁻¹*B).det := by
  rw [det_sector_schur _ _ _ _ hD,zero_sub,Matrix.neg_mul,Matrix.neg_mul]

/-- A directed unit arc from terminal zero to one modifies precisely entry
    (1,0) of the terminal block, not any physical edge or diagonal. -/
lemma directed_arc_block {ι : Type*} [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) :
    WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1) =
      Matrix.fromBlocks D B C (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · simp [WeightedDet.addArc]
  · simp [WeightedDet.addArc]
  · simp [WeightedDet.addArc]
  · fin_cases i <;> fin_cases j <;> simp [WeightedDet.addArc]

/-- Exact modulus of the interface coefficient, via a genuine directed
    determinant perturbation (not a two-terminal path count surrogate). -/
theorem interface_det_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) :
    ‖(WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
      (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ =
      ‖D.det‖*‖(-C*D⁻¹*B) 0 1‖ := by
  rw [directed_arc_block,det_sector_schur _ _ _ _ hD,two_terminal_det D B C hD]
  let S := -C*D⁻¹*B
  have he : (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)-C*D⁻¹*B =
      (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S := by
    simp [S,sub_eq_add_neg,Matrix.neg_mul]
  rw [he,show -C*D⁻¹*B=S from rfl,←mul_sub,Matrix.det_fin_two,Matrix.det_fin_two]
  have h : ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 0 0 *
        ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 1 1 -
      ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 0 1 *
        ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 1 0 -
      (S 0 0*S 1 1-S 0 1*S 1 0) = -S 0 1 := by
    simp [Matrix.add_apply]
    ring
  rw [h,norm_mul,norm_neg]


end Astra2.BenzenoidOneInterior

end


section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder

lemma complex_norm_eq_re_of_nonneg (z : ℂ) (hz : 0 ≤ z) : ‖z‖=z.re := by
  have h := congrArg Complex.re (Complex.norm_of_nonneg' hz)
  simpa using h

lemma real_of_complex_nonneg (z : ℂ) (hz : 0 ≤ z) : z=(z.re:ℂ) := by
  apply Complex.ext
  · simp
  · exact (RCLike.nonneg_iff.mp hz).2.trans (by simp)

lemma psd_two_det_re (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef) :
    S.det.re=(S 0 0).re*(S 1 1).re-‖S 0 1‖^2 := by
  have h0 := (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ S 0 0)).2
  have h1 := (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ S 1 1)).2
  change (S 0 0).im=0 at h0
  change (S 1 1).im=0 at h1
  rw [Matrix.det_fin_two,←hS.isHermitian.apply 1 0]
  simp only [Complex.sub_re,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
    h0,h1,mul_zero,sub_zero]
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

/-- Each of the four ordinary physical determinant norms and the genuine
    directed arc coefficient norm is exactly its scalar sector invariant.
    Thus their separate bounds give the five comparisons used by gluing. -/
theorem invariant_comparison_from_norms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D D' : Matrix ι ι ℂ) (B B' : Matrix ι (Fin 2) ℂ) (C C' : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) (hD' : IsUnit D') (hpos : 0≤D.det) (hpos' : 0≤D'.det)
    (hS : (-C*D⁻¹*B).PosSemidef) (hS' : (-C'*D'⁻¹*B').PosSemidef)
    (h0 : ‖D.det‖≤‖D'.det‖)
    (h1 : ∀ k : Fin 2,
      ‖(Matrix.fromBlocks D (B.submatrix id (fun _ : Fin 1=>k))
        (C.submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det‖ ≤
      ‖(Matrix.fromBlocks D' (B'.submatrix id (fun _ : Fin 1=>k))
        (C'.submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det‖)
    (h2 : ‖(Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ ≤
      ‖(Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖)
    (h3 : ‖(WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
        (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ ≤
      ‖(WeightedDet.addArc (Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
        (Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖) :
    (dataOf D.det.re (-C*D⁻¹*B)).InvariantsLE (dataOf D'.det.re (-C'*D'⁻¹*B')) := by
  rw [complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos'] at h0
  have h1' (k : Fin 2) := h1 k
  have hone (k : Fin 2) : D.det.re*((-C*D⁻¹*B) k k).re ≤
      D'.det.re*((-C'*D'⁻¹*B') k k).re := by
    have hh := h1' k
    rw [one_terminal_det _ _ _ hD,one_terminal_det _ _ _ hD',norm_mul,norm_mul,
      complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos',
      complex_norm_eq_re_of_nonneg _ (hS.diag_nonneg (i:=k)),
      complex_norm_eq_re_of_nonneg _ (hS'.diag_nonneg (i:=k))] at hh
    exact hh
  have htwo : D.det.re*(((-C*D⁻¹*B) 0 0).re*((-C*D⁻¹*B) 1 1).re-‖(-C*D⁻¹*B) 0 1‖^2) ≤
      D'.det.re*(((-C'*D'⁻¹*B') 0 0).re*((-C'*D'⁻¹*B') 1 1).re-‖(-C'*D'⁻¹*B') 0 1‖^2) := by
    rw [two_terminal_det _ _ _ hD,two_terminal_det _ _ _ hD',norm_mul,norm_mul,
      complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos',
      complex_norm_eq_re_of_nonneg _ hS.det_nonneg,
      complex_norm_eq_re_of_nonneg _ hS'.det_nonneg,psd_two_det_re _ hS,psd_two_det_re _ hS'] at h2
    exact h2
  rw [interface_det_norm _ _ _ hD,interface_det_norm _ _ _ hD',
    complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos'] at h3
  exact ⟨h0,hone 0,hone 1,htwo,h3⟩


end Astra2.BenzenoidOneInterior

end


section

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

theorem interface_det_signed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) :
    (WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
      (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      -(D.det * (-C*D⁻¹*B) 0 1) := by
  rw [directed_arc_block,det_sector_schur _ _ _ _ hD,two_terminal_det D B C hD]
  let S := -C*D⁻¹*B
  have he : (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)-C*D⁻¹*B =
      (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S := by
    simp [S,sub_eq_add_neg,Matrix.neg_mul]
  rw [he,show -C*D⁻¹*B=S from rfl,←mul_sub,Matrix.det_fin_two,Matrix.det_fin_two]
  have h : ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 0 0 *
        ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 1 1 -
      ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 0 1 *
        ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 1 0 -
      (S 0 0*S 1 1-S 0 1*S 1 0) = -S 0 1 := by
    simp [Matrix.add_apply]
    ring
  rw [h]
  ring



end Astra2.BenzenoidOneInterior

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

def oneTerminalEmbedding {ι : Type*} (k : Fin 2) : (ι ⊕ Fin 1) ↪ (ι ⊕ Fin 2) where
  toFun := fun u=>match u with | .inl v=>.inl v | .inr _=>.inr k
  inj' := by
    intro u v h
    rcases u with u|u <;> rcases v with v|v
    · have he : u=v := Sum.inl.inj (show (Sum.inl u : ι ⊕ Fin 2)=Sum.inl v from h)
      subst v; rfl
    · contradiction
    · contradiction
    · have he : u=v := Subsingleton.elim _ _
      subst v; rfl

lemma fromBlocks_one_terminal_submatrix {ι : Type*}
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (k : Fin 2) :
    Matrix.fromBlocks D (B.submatrix id (fun _ : Fin 1=>k))
      (C.submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ) =
    (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix
      (oneTerminalEmbedding k) (oneTerminalEmbedding k) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v <;> rfl

lemma weightedPhase_submatrix {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : κ ↪ ι) (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ) :
    (WeightedDet.weightedPhaseMatrix R amp z).submatrix e e =
    WeightedDet.weightedPhaseMatrix (fun u v=>R (e u) (e v)) (fun u v=>amp (e u) (e v))
      (fun u v=>z (e u) (e v)) := by
  classical
  ext u v
  simp [WeightedDet.weightedPhaseMatrix,Matrix.submatrix_apply,e.injective.eq_iff]

lemma phaseZ_zero (u v : Vertex) : phaseZ (fun _ _=>0) u v=1 := by simp [phaseZ]

theorem sector_invariants_compare {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) (ht : 0≤t) :
    (dataOf (sectorD p i θ t).det.re (sectorS p i θ t)).InvariantsLE
    (dataOf (sectorD p i (fun _ _=>0) t).det.re (sectorS p i (fun _ _=>0) t)) := by
  classical
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ₀ : ∀ u v,θ₀ v u = -θ₀ u v := by simp [θ₀]
  let D := sectorD p i θ t
  let D' := sectorD p i θ₀ t
  let B := sectorB p i θ t
  let B' := sectorB p i θ₀ t
  let C := sectorC p i θ t
  let C' := sectorC p i θ₀ t
  have hdpos : 0<D.det := sectorD_pos p i θ hθ t
  have hdpos' : 0<D'.det := sectorD_pos p i θ₀ hθ₀ t
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos))
  have hD' : IsUnit D' := (Matrix.isUnit_iff_isUnit_det D').mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos'))
  have hS : (-C*D⁻¹*B).PosSemidef := by
    change (-sectorC p i θ t*(sectorD p i θ t)⁻¹*sectorB p i θ t).PosSemidef
    rw [←sectorS_eq]
    exact (sectorS_psd_valid p i θ hθ t).1
  have hS' : (-C'*D'⁻¹*B').PosSemidef := by
    change (-sectorC p i θ₀ t*(sectorD p i θ₀ t)⁻¹*sectorB p i θ₀ t).PosSemidef
    rw [←sectorS_eq]
    exact (sectorS_psd_valid p i θ₀ hθ₀ t).1
  change (dataOf D.det.re (sectorS p i θ t)).InvariantsLE
    (dataOf D'.det.re (sectorS p i θ₀ t))
  rw [sectorS_eq,sectorS_eq]
  apply invariant_comparison_from_norms D D' B B' C C' hD hD' hdpos.le hdpos'.le hS hS'
  · change ‖(sectorD p i θ t).det‖≤‖(sectorD p i θ₀ t).det‖
    unfold sectorD
    rw [physicalShift_weighted,physicalShift_weighted]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i
      ⟨Subtype.val,Subtype.val_injective⟩ _ (fun u v=>by split <;> positivity) θ
  · intro k
    change ‖(Matrix.fromBlocks (sectorD p i θ t)
      ((sectorB p i θ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖≤
      ‖(Matrix.fromBlocks (sectorD p i θ₀ t)
      ((sectorB p i θ₀ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ₀ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖
    rw [fromBlocks_one_terminal_submatrix,fromBlocks_one_terminal_submatrix,
      local_sector_matrix_eq _ _ _ hθ,local_sector_matrix_eq _ _ _ hθ₀,
      weightedPhase_submatrix,weightedPhase_submatrix]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i
      ((oneTerminalEmbedding k).trans (localPhysicalEmbedding p i)) _
      (fun u v=>localAmp_nonneg t ht _ _) θ
  · change ‖(Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖≤
      ‖(Matrix.fromBlocks (sectorD p i θ₀ t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [local_sector_matrix_eq _ _ _ hθ,local_sector_matrix_eq _ _ _ hθ₀]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i (localPhysicalEmbedding p i) _
      (localAmp_nonneg t ht) θ
  · change ‖(WeightedDet.addArc (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t)
      (sectorC p i θ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖ ≤
      ‖(WeightedDet.addArc (Matrix.fromBlocks (sectorD p i θ₀ t) (sectorB p i θ₀ t)
      (sectorC p i θ₀ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (sectorD p i θ₀ t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [local_sector_matrix_eq _ _ _ hθ,local_sector_matrix_eq _ _ _ hθ₀]
    simp only [θ₀,phaseZ_zero]
    have ho (u : sectorInterior p i ⊕ Fin 2) : localPhysicalEmbedding p i u≠(a,b,s) :=
      (Finset.mem_erase.mp (localSectorVertex p i u).property).1
    have hu (j : Fin 2) : IsEdge (p.part i) (a,b,s)
        (localPhysicalEmbedding p i (.inr j)) :=
      (actual_sector_center_neigh p i _).mpr ⟨sectorEnds i j,sectorEnds_ne i j,rfl⟩
    have hno : ¬IsEdge (p.part i) (localPhysicalEmbedding p i (.inr 1)) (localPhysicalEmbedding p i (.inr 0)) := by
      intro h; exact physical_edge_opposite h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
    exact sector_directed_norm_bound hB huniq p i (localPhysicalEmbedding p i) ho
      (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1) hno _ (localAmp_nonneg t ht) θ

theorem sector_zero_sign {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (t : ℝ) (ht : 0≤t) :
    sectorS p i (fun _ _=>0) t 0 1 ≤ 0 := by
  classical
  let θ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ : ∀ u v,θ v u = -θ u v := by simp [θ]
  let D := sectorD p i θ t
  let B := sectorB p i θ t
  let C := sectorC p i θ t
  have hdpos : 0<D.det := sectorD_pos p i θ hθ t
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos))
  have ho (u : sectorInterior p i ⊕ Fin 2) : localPhysicalEmbedding p i u≠(a,b,s) :=
    (Finset.mem_erase.mp (localSectorVertex p i u).property).1
  have hu (j : Fin 2) : IsEdge (p.part i) (a,b,s)
      (localPhysicalEmbedding p i (.inr j)) :=
    (actual_sector_center_neigh p i _).mpr ⟨sectorEnds i j,sectorEnds_ne i j,rfl⟩
  have hno : ¬IsEdge (p.part i) (localPhysicalEmbedding p i (.inr 1)) (localPhysicalEmbedding p i (.inr 0)) := by
    intro h; exact physical_edge_opposite h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
  have hh : 0≤(WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
      (Sum.inr 0) (Sum.inr 1)).det-(Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det := by
    change 0≤(WeightedDet.addArc (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t)
        (sectorC p i θ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t) 0).det
    rw [local_sector_matrix_eq _ _ _ hθ]
    simp only [θ,phaseZ_zero]
    exact sector_directed_zero_nonneg hB huniq p i (localPhysicalEmbedding p i) ho
      (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1) hno _ (localAmp_nonneg t ht)
  rw [interface_det_signed _ _ _ hD] at hh
  have hs : sectorS p i θ t= -C*D⁻¹*B := sectorS_eq p i θ t
  rw [←hs,real_of_complex_nonneg D.det hdpos.le] at hh
  have hd : 0<D.det.re := (RCLike.pos_iff.mp hdpos).1
  let z := sectorS p i θ t 0 1
  have hr := (RCLike.nonneg_iff.mp hh).1
  have hi := (RCLike.nonneg_iff.mp hh).2
  change 0≤(-((D.det.re:ℂ)*z)).re at hr
  change (-((D.det.re:ℂ)*z)).im=0 at hi
  simp only [Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  simp only [Complex.neg_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,neg_eq_zero] at hi
  have hz1 : z.re≤0 := by
    by_contra hn
    have hh := mul_pos hd (lt_of_not_ge hn)
    linarith only [hr,hh]
  have hz2 : z.im=0 := (mul_eq_zero.mp hi).resolve_left (ne_of_gt hd)
  apply neg_nonneg.mp
  apply RCLike.nonneg_iff.mpr
  change 0 ≤ -z.re ∧ -z.im=0
  exact ⟨neg_nonneg.mpr hz1,by simp [hz2]⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def pairInternalAdj {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) :
    Matrix (pairInterior p i) (pairInterior p i) ℂ :=
  physicalAdj (p.part i) θ Subtype.val

noncomputable def pairD {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (pairInterior p i) (pairInterior p i) ℂ :=
  physicalShift (p.part i) θ Subtype.val t

noncomputable def pairZ {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (j : Fin 2) : ℂ :=
  phaseZ θ (pairNextInside p i j).val (pairPort a b o (pairEnds i j))

noncomputable def pairB {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (pairInterior p i) (Fin 2) ℂ :=
  terminalCouplingB (pairNextInside p i) (pairZ p i θ) t

noncomputable def pairC {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (pairInterior p i) ℂ :=
  terminalCouplingC (pairNextInside p i) (pairZ p i θ) t

noncomputable def pairS {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (pairNextInside p i) (pairZ p i θ) (pairD p i θ t) t

lemma pairS_eq {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    pairS p i θ t= -pairC p i θ t*(pairD p i θ t)⁻¹*pairB p i θ t := by
  simp [pairS,effectiveSector,pairC,pairB,Matrix.neg_mul]

lemma pairInternalAdj_hermitian {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) : (pairInternalAdj p i θ).IsHermitian :=
  physicalAdj_hermitian _ _ hθ _

lemma pairInternalAdj_same {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (u v : pairInterior p i) (h : u.val.2.2=v.val.2.2) : pairInternalAdj p i θ u v=0 :=
  physicalAdj_same_color _ _ _ _ _ h

theorem pairD_pos {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) : 0 < (pairD p i θ t).det :=
  bipartite_det_positive (pairInternalAdj p i θ) (fun u=>u.val.2.2) false
    (pairInternalAdj_hermitian p i θ hθ) (pairInternalAdj_same p i θ) t

/-- Colour of every original inward physical neighbor, as follows directly
from the actual coordinate chart. -/
lemma pairNext_colour (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) :
    (pairNext a b o i j).2.2 =
      if i=0 then true else if i=1 then false else decide (j=0) := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;> rfl

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

lemma pair_B_entry {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (u : pairInterior p i) (j : Fin 2) (t : ℝ) :
    pairB p i θ t u j =
      (by classical exact if IsEdge (p.part i) u.val (pairPort a b o (pairEnds i j)) then
        Complex.I*(t:ℂ)*phaseZ θ u.val (pairPort a b o (pairEnds i j)) else 0) := by
  classical
  have he : IsEdge (p.part i) u.val (pairPort a b o (pairEnds i j)) ↔
      u=pairNextInside p i j :=
    ⟨fun h=>(pair_local_internal_port_edge p i j u).mp (physical_edge_symm h),
     fun h=>physical_edge_symm ((pair_local_internal_port_edge p i j u).mpr h)⟩
  rw [he]
  by_cases h : u=pairNextInside p i j
  · subst u; simp [pairB,terminalCouplingB,pairZ]
  · simp [pairB,terminalCouplingB,h]

lemma pair_C_entry {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : pairInterior p i) (j : Fin 2) (t : ℝ) :
    pairC p i θ t j u =
      (by classical exact if IsEdge (p.part i) (pairPort a b o (pairEnds i j)) u.val then
        Complex.I*(t:ℂ)*phaseZ θ (pairPort a b o (pairEnds i j)) u.val else 0) := by
  classical
  rw [pair_local_internal_port_edge p i j u]
  by_cases h : u=pairNextInside p i j
  · subst u; simp [pairC,terminalCouplingC,pairZ,phaseZ_star θ hθ]
  · simp [pairC,terminalCouplingC,h]

theorem pair_local_sector_matrix_eq {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    Matrix.fromBlocks (pairD p i θ t) (pairB p i θ t) (pairC p i θ t)
      (0 : Matrix (Fin 2) (Fin 2) ℂ) =
    WeightedDet.weightedPhaseMatrix (fun u v=>IsEdge (p.part i) (pairLocalEmbedding p i u) (pairLocalEmbedding p i v))
      (localAmp t) (fun u v=>phaseZ θ (pairLocalEmbedding p i u) (pairLocalEmbedding p i v)) := by
  classical
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · simpa [pairD,localAmp,WeightedDet.weightedPhaseMatrix,pairLocalEmbedding_inl] using
      congrFun (congrFun (physicalShift_weighted (p.part i) θ (Subtype.val : pairInterior p i → Vertex) t) u) v
  · rw [Matrix.fromBlocks_apply₁₂,pair_B_entry]
    simp [WeightedDet.weightedPhaseMatrix,localAmp,pairLocalEmbedding_inl,pairLocalEmbedding_inr]
  · rw [Matrix.fromBlocks_apply₂₁,pair_C_entry _ _ _ hθ]
    simp [WeightedDet.weightedPhaseMatrix,localAmp,pairLocalEmbedding_inl,pairLocalEmbedding_inr]
  · have hno : ¬ IsEdge (p.part i) (pairPort a b o (pairEnds i u)) (pairPort a b o (pairEnds i v)) := by
      intro h
      exact pair_ports_no_lace a b o (pairEnds i u) (pairEnds i v) ⟨h.1,h.2.1⟩
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,localAmp,pairLocalEmbedding_inr,hno,h]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix Equiv

noncomputable def pairLocalMatrix {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (pairInterior p i ⊕ Fin 2) (pairInterior p i ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (pairD p i θ t) (pairB p i θ t) (pairC p i θ t) 0

noncomputable def pairDirectedDet {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) : ℂ :=
  (WeightedDet.addArc (pairLocalMatrix p i θ t) (.inr 0) (.inr 1)).det -
    (pairLocalMatrix p i θ t).det

lemma pair_local_matrix_eq {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (t : ℝ) :
    pairLocalMatrix p i θ t =
    WeightedDet.weightedPhaseMatrix (fun u v=>IsEdge (p.part i) (pairLocalEmbedding p i u) (pairLocalEmbedding p i v))
      (localAmp t) (fun u v=>phaseZ θ (pairLocalEmbedding p i u) (pairLocalEmbedding p i v)) :=
  pair_local_sector_matrix_eq p i θ hθ t

lemma pair_directed_zero_entry {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    (pairLocalMatrix p i θ t) (.inr 1) (.inr 0)=0 := rfl

theorem pair_directed_norm_compare {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (t : ℝ) (ht : 0≤t) :
    ‖pairDirectedDet p i θ t‖≤‖pairDirectedDet p i (fun _ _=>0) t‖ := by
  classical
  unfold pairDirectedDet
  rw [WeightedDet.det_arc_difference _ _ _ (pair_directed_zero_entry p i θ t),
    WeightedDet.det_arc_difference _ _ _ (pair_directed_zero_entry p i (fun _ _=>0) t)]
  rw [pair_local_matrix_eq p i θ hθ t,pair_local_matrix_eq p i (fun _ _=>0) (by simp) t]
  simp only [phaseZ_zero]
  let R (u v : pairInterior p i ⊕ Fin 2) :=
    IsEdge (p.part i) (pairLocalEmbedding p i u) (pairLocalEmbedding p i v)
  by_cases hi : i=0 ∨ i=1
  · exact WeightedDet.weighted_interface_norm_bound R _ _ _ _ (by simp) (localAmp_nonneg t ht)
      (fun x y _=>phaseZ_norm θ _ _) (fun σ hσ hh=>by
        simpa only [if_pos hi] using pair_local_special_cycleType hB huniq p i σ hσ hh)
  · exact WeightedDet.weighted_cross_interface_norm_bound R _ _ _ _ (by simp) (localAmp_nonneg t ht)
      (fun x y _=>phaseZ_norm θ _ _) (fun σ hσ hh=>by
        simpa only [if_neg hi] using pair_local_special_cycleType hB huniq p i σ hσ hh)

theorem pair_directed_zero_same {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1)
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (t : ℝ) (ht : 0≤t) :
    0≤pairDirectedDet p i (fun _ _=>0) t := by
  classical
  unfold pairDirectedDet
  rw [WeightedDet.det_arc_difference _ _ _ (pair_directed_zero_entry p i (fun _ _=>0) t),
    pair_local_matrix_eq p i (fun _ _=>0) (by simp) t]
  simp only [phaseZ_zero]
  exact WeightedDet.weighted_interface_zero_nonneg _ _ _ _ (by simp) (localAmp_nonneg t ht)
    (fun σ hσ hh=>by simpa only [if_pos hi] using pair_local_special_cycleType hB huniq p i σ hσ hh)

theorem pair_directed_zero_cross {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : ¬(i=0 ∨ i=1))
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (t : ℝ) (ht : 0≤t) :
    ∃ r : ℝ,0≤r ∧ pairDirectedDet p i (fun _ _=>0) t=Complex.I*(r:ℂ) := by
  classical
  unfold pairDirectedDet
  rw [WeightedDet.det_arc_difference _ _ _ (pair_directed_zero_entry p i (fun _ _=>0) t),
    pair_local_matrix_eq p i (fun _ _=>0) (by simp) t]
  simp only [phaseZ_zero]
  exact WeightedDet.weighted_cross_interface_zero_imaginary _ _ _ _ (by simp) (localAmp_nonneg t ht)
    (fun σ hσ hh=>by simpa only [if_neg hi] using pair_local_special_cycleType hB huniq p i σ hσ hh)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidTwoAdjacent

open Matrix

/-- Literal four-by-four determinant expansion, used to authenticate the exact
    four-terminal Fourier gap table. -/
theorem det_four_literal (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
    M 0 0*(M 1 1*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 1*M 3 3-M 2 3*M 3 1)+M 1 3*(M 2 1*M 3 2-M 2 2*M 3 1)) -
    M 0 1*(M 1 0*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 2-M 2 2*M 3 0)) +
    M 0 2*(M 1 0*(M 2 1*M 3 3-M 2 3*M 3 1)-M 1 1*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 1-M 2 1*M 3 0)) -
    M 0 3*(M 1 0*(M 2 1*M 3 2-M 2 2*M 3 1)-M 1 1*(M 2 0*M 3 2-M 2 2*M 3 0)+M 1 2*(M 2 0*M 3 1-M 2 1*M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove] <;> ring


end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_0 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((d1 * ((d2 * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + g) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))))))) + ((-1) * (d1 * ((d2 * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + (g * y)) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))))))))) = (((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) := by
  calc
    _ = (((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) + (((d1 * (d2 * (e ^ 2))) * (v*V-1)) + ((((d1 * d3) * ((J ^ 2) * (g ^ 2))) * (y*Y-1)) + (((((((-2) * d1) * (e * (c ^ 2))) + (((V * d1) * (e * (c ^ 2))) + ((d1 * e) * (v * (c ^ 2))))) + ((((-2) * c) * (d1 * (d3 * g))) + ((((-2) * c) * (d1 * (e * g))) + ((2 * a) * (c * (d1 * g)))))) + ((((Y * c) * (d1 * (d3 * g))) + (((c * d1) * (d3 * (g * y))) + (((-1) * (Y * a)) * (c * (d1 * g))))) + ((((-1) * (a * c)) * (d1 * (g * y))) + (((V * (c * d1)) * (e * (g * y))) + ((Y * (c * d1)) * (e * (g * v))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_1 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    (((b + ((-1) * a)) * (((a + ((-1) * b)) * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f))))))))) + ((-1) * ((((-1) * a) + (b * z)) * (((a + ((-1) * (Z * b))) * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f)))))))))))) = ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z)))))))))) := by
  calc
    _ = ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z)))))))))) + ((((((-1) * ((a ^ 2) * (b ^ 2))) + (d3 * (d4 * (b ^ 2)))) + (((V * a) * (e * (b ^ 2))) + (((a * e) * (v * (b ^ 2))) + (((-1) * V) * (v * ((b ^ 2) * (e ^ 2))))))) * (z*Z-1)) + ((((((-1) * ((a ^ 2) * (e ^ 2))) + ((-1) * ((b ^ 2) * (e ^ 2)))) + (((Z * a) * (b * (e ^ 2))) + ((a * b) * (z * (e ^ 2))))) * (v*V-1)) + (((((((((-1) * b) * (d3 * (c ^ 2))) + (((-1) * b) * (d4 * (c ^ 2)))) + ((((-1) * c) * (f * (a ^ 2))) + ((((-1) * c) * (g * (a ^ 2))) + (((-1) * f) * (g * (a ^ 2)))))) + (((((-2) * b) * (e * (c ^ 2))) + (((2 * a) * (b * (c ^ 2))) + ((2 * a) * (e * (c ^ 2))))) + (((W * c) * (f * (a ^ 2))) + (((a * b) * (c * f)) + ((a * b) * (c * g)))))) + (((((a * b) * (f * g)) + ((a * c) * (d3 * g))) + (((a * c) * (d4 * f)) + (((a * c) * (e * f)) + ((a * c) * (e * g))))) + ((((a * e) * (f * g)) + (((b * d3) * (z * (c ^ 2))) + ((b * d4) * (z * (c ^ 2))))) + (((c * g) * (y * (a ^ 2))) + ((((-1) * V) * (a * (e * (c ^ 2)))) + (((-1) * a) * (e * (v * (c ^ 2))))))))) + (((((((-1) * b) * (c * (d3 * g))) + (((-1) * b) * (c * (d4 * f)))) + ((((-1) * b) * (c * (e * f))) + ((((-1) * b) * (c * (e * g))) + (((-1) * b) * (e * (f * g)))))) + (((((-2) * a) * (b * (z * (c ^ 2)))) + (((V * b) * (e * (z * (c ^ 2)))) + ((W * f) * (g * (y * (a ^ 2)))))) + (((b * e) * (v * (z * (c ^ 2)))) + ((((-1) * (W * a)) * (c * (d4 * f))) + (((-1) * (a * c)) * (d3 * (g * y))))))) + (((((W * (b * c)) * (d4 * (f * z))) + ((b * (c * d3)) * (g * (y * z)))) + ((((-1) * (V * W)) * ((a * c) * (e * f))) + ((((-1) * (V * a)) * ((c * e) * (g * y))) + (((-1) * (W * a)) * ((b * c) * (f * z)))))) + (((((-1) * (a * b)) * ((c * g) * (y * z))) + (((V * (W * b)) * ((c * e) * (f * z))) + ((V * (b * c)) * ((e * g) * (y * z))))) + (((((-1) * V) * (W * a)) * ((e * f) * (g * y))) + (((((-1) * W) * (a * b)) * ((f * g) * (y * z))) + (((V * W) * (b * e)) * ((f * g) * (y * z))))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_2 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((J * ((c + (f * w)) * (((a + ((-1) * (Z * b))) * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g))))))))))) + (((-1) * J) * ((c + f) * (((a + ((-1) * b)) * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g))))))))))) = ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) := by
  calc
    _ = ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) + (((((((-1) * (J ^ 4)) * ((c ^ 2) * (f ^ 2))) + ((d2 * d4) * ((J ^ 2) * (f ^ 2)))) + ((((-1) * (Y * c)) * (g * ((J ^ 4) * (f ^ 2)))) + ((((-1) * (Y * y)) * ((J ^ 4) * ((f ^ 2) * (g ^ 2)))) + (((-1) * (c * g)) * (y * ((J ^ 4) * (f ^ 2))))))) * (w*W-1)) + (((((((-1) * (J ^ 4)) * ((c ^ 2) * (g ^ 2))) + (((-1) * (J ^ 4)) * ((f ^ 2) * (g ^ 2)))) + ((((-1) * (W * c)) * (f * ((J ^ 4) * (g ^ 2)))) + (((-1) * (c * f)) * (w * ((J ^ 4) * (g ^ 2)))))) * (y*Y-1)) + (((((((((-1) * (f * (c ^ 3))) + ((-1) * (g * (c ^ 3)))) + ((W * (f * (c ^ 3))) + (Y * (g * (c ^ 3))))) + (((a * (b * (c ^ 2))) + (a * (e * (c ^ 2)))) + ((f * ((J ^ 2) * (c ^ 3))) + ((g * ((J ^ 2) * (c ^ 3))) + (((-1) * b) * (d4 * (c ^ 2))))))) + ((((((-1) * b) * (e * (c ^ 2))) + (((-1) * c) * (f * (a ^ 2)))) + ((((-1) * c) * (g * (a ^ 2))) + (((-1) * d2) * (e * (c ^ 2))))) + (((((-1) * f) * (g * (a ^ 2))) + (((-3) * f) * (g * (c ^ 2)))) + ((((-2) * c) * (f * (g ^ 2))) + ((((-2) * c) * (g * (f ^ 2))) + ((W * c) * (f * (g ^ 2)))))))) + ((((((Y * c) * (g * (a ^ 2))) + ((Y * c) * (g * (f ^ 2)))) + (((Z * b) * (d4 * (c ^ 2))) + ((a * b) * (c * f)))) + ((((a * b) * (c * g)) + ((a * b) * (f * g))) + (((a * c) * (d2 * f)) + (((a * c) * (d4 * f)) + ((a * c) * (e * f)))))) + (((((a * c) * (e * g)) + ((a * e) * (f * g))) + (((c * f) * (w * (a ^ 2))) + ((c * f) * (w * (g ^ 2))))) + ((((c * g) * (y * (f ^ 2))) + ((d2 * e) * (v * (c ^ 2)))) + ((((-1) * W) * (f * ((J ^ 2) * (c ^ 3)))) + ((((-1) * Y) * (g * ((J ^ 2) * (c ^ 3)))) + (((-1) * Z) * (a * (b * (c ^ 2)))))))))) + ((((((((-1) * a) * (e * (v * (c ^ 2)))) + (((-1) * b) * (c * (d4 * f)))) + ((((-1) * b) * (c * (e * f))) + (((-1) * b) * (c * (e * g))))) + (((((-1) * b) * (e * (f * g))) + (((-1) * c) * (d2 * (e * f)))) + ((((-2) * c) * (d2 * (d4 * f))) + (((2 * c) * (f * ((J ^ 2) * (g ^ 2)))) + ((2 * c) * (g * ((J ^ 2) * (f ^ 2)))))))) + (((((3 * f) * (g * ((J ^ 2) * (c ^ 2)))) + ((W * Y) * (f * (g * (c ^ 2))))) + (((W * c) * (d2 * (d4 * f))) + ((W * f) * (g * (y * (c ^ 2)))))) + ((((Y * f) * (g * (w * (a ^ 2)))) + ((Y * f) * (g * (w * (c ^ 2))))) + (((Z * b) * (e * (v * (c ^ 2)))) + (((c * d2) * (d4 * (f * w))) + (((-1) * (W * c)) * (f * ((J ^ 2) * (g ^ 2))))))))) + (((((((-1) * (Y * c)) * (g * ((J ^ 2) * (f ^ 2)))) + (((-1) * (a * c)) * (d2 * (f * w)))) + ((((-1) * (a * c)) * (d4 * (f * w))) + (((-1) * (c * f)) * (w * ((J ^ 2) * (g ^ 2)))))) + (((((-1) * (c * g)) * (y * ((J ^ 2) * (f ^ 2)))) + ((Z * (b * c)) * (d4 * (f * w)))) + (((c * (d2 * e)) * (f * (v * w))) + ((((-1) * (W * Y)) * ((f * g) * ((J ^ 2) * (c ^ 2)))) + (((-1) * (W * f)) * ((g * y) * ((J ^ 2) * (c ^ 2)))))))) + ((((((-1) * (Y * Z)) * ((a * b) * (c * g))) + (((-1) * (Y * a)) * ((c * e) * (g * v)))) + ((((-1) * (Y * f)) * ((g * w) * ((J ^ 2) * (c ^ 2)))) + ((((-1) * (Z * a)) * ((b * c) * (f * w))) + (((-1) * (a * c)) * ((e * f) * (v * w)))))) + ((((Y * (Z * b)) * ((c * e) * (g * v))) + ((Z * (b * c)) * ((e * f) * (v * w)))) + (((((-1) * Y) * (Z * a)) * ((b * f) * (g * w))) + (((((-1) * Y) * (a * e)) * ((f * g) * (v * w))) + (((Y * Z) * (b * e)) * ((f * g) * (v * w)))))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_3 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((J * (c * (((a + ((-1) * b)) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f)))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g)))))))))) + (((-1) * J) * (c * (((a + ((-1) * (Z * b))) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g)))))))))))) = ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))) := by
  calc
    _ = ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))) + ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (a * (b * (c ^ 2))))) + (((a * (e * (c ^ 2))) + (f * (g * (c ^ 2)))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3)))))) + ((((((-1) * b) * (d3 * (c ^ 2))) + (((-1) * b) * (e * (c ^ 2)))) + ((((-1) * d2) * (e * (c ^ 2))) + (((-1) * f) * ((J ^ 2) * (c ^ 3))))) + (((((-1) * g) * ((J ^ 2) * (c ^ 3))) + ((V * d2) * (e * (c ^ 2)))) + (((W * f) * ((J ^ 2) * (c ^ 3))) + ((Y * g) * ((J ^ 2) * (c ^ 3))))))) + (((((Z * b) * (d3 * (c ^ 2))) + (((a * c) * (d2 * f)) + ((a * c) * (d3 * g)))) + (((((-1) * V) * (a * (e * (c ^ 2)))) + (((-1) * Z) * (a * (b * (c ^ 2))))) + ((((-1) * b) * (c * (d3 * g))) + (((-1) * c) * (d2 * (e * f)))))) + ((((((-1) * f) * (g * ((J ^ 2) * (c ^ 2)))) + ((V * Z) * (b * (e * (c ^ 2))))) + ((((-1) * (W * Y)) * (f * (g * (c ^ 2)))) + (((-1) * (W * a)) * (c * (d2 * f))))) + (((((-1) * (Y * a)) * (c * (d3 * g))) + ((V * (W * c)) * (d2 * (e * f)))) + (((W * (Y * f)) * (g * ((J ^ 2) * (c ^ 2)))) + ((Y * (Z * b)) * (c * (d3 * g)))))))) * (J^2+1)) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent
open Matrix

/-- Join the independently checked four exact pages. -/
theorem four_terminal_fourier (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    (!![d1, a - b, -J * (c + f), -J * c;
      a - b, d2, -J * c, -J * (c + g);
      -J * (c + f), -J * c, d3, a - e;
      -J * c, -J * (c + g), a - e, d4] : Matrix (Fin 4) (Fin 4) ℂ).det -
    (!![d1, a - b * z, -J * (c + f * w), -J * c;
      -Z * b + a, d2, -J * c, -J * (c + g * y);
      -J * (W * f + c), -J * c, d3, a - e * v;
      -J * c, -J * (Y * g + c), -V * e + a, d4] : Matrix (Fin 4) (Fin 4) ℂ).det =
    (c * g * (a ^ 2 - a * d1 - a * d3 + d1 * d3 + f ^ 2)) * (2 - y - Y) +
    (f * g * (a ^ 2 + c ^ 2)) * (2 - Y * w - W * y) +
    (c * f * (a ^ 2 - a * d2 - a * d4 + d2 * d4 + g ^ 2)) * (2 - w - W) +
    (-c * e * g * (a - d1)) * (2 - Y * v - V * y) +
    (-e * (a ^ 3 + a * b ^ 2 + 2 * a * c ^ 2 - a * d1 * d2 - c ^ 2 * d1 - c ^ 2 * d2)) * (2 - v - V) +
    (-a * e * f * g) * (2 - Y * v * w - V * W * y) +
    (-c * e * f * (a - d2)) * (2 - v * w - V * W) +
    (b * c * e * f) * (2 - V * W * z - Z * v * w) +
    (b * e * f * g) * (2 - V * W * y * z - Y * Z * v * w) +
    (b * e * (a ^ 2 + c ^ 2)) * (2 - V * z - Z * v) +
    (b * c * e * g) * (2 - V * y * z - Y * Z * v) +
    (-b * c * f * (a - d4)) * (2 - W * z - Z * w) +
    (-a * b * f * g) * (2 - W * y * z - Y * Z * w) +
    (-b * (a ^ 3 + 2 * a * c ^ 2 - a * d3 * d4 + a * e ^ 2 - c ^ 2 * d3 - c ^ 2 * d4)) * (2 - z - Z) +
    (-b * c * g * (a - d3)) * (2 - y * z - Y * Z) +
    (b * e * (a ^ 2 + c ^ 2)) * (2 - v * z - V * Z) := by
  rw [det_four_literal,det_four_literal]
  change ( (d1)*((d2)*((d3)*(d4)-(a - e)*(a - e))-(-J * c)*((-J * c)*(d4)-(a - e)*(-J * (c + g)))+(-J * (c + g))*((-J * c)*(a - e)-(d3)*(-J * (c + g)))) - (a - b)*((a - b)*((d3)*(d4)-(a - e)*(a - e))-(-J * c)*((-J * (c + f))*(d4)-(a - e)*(-J * c))+(-J * (c + g))*((-J * (c + f))*(a - e)-(d3)*(-J * c))) + (-J * (c + f))*((a - b)*((-J * c)*(d4)-(a - e)*(-J * (c + g)))-(d2)*((-J * (c + f))*(d4)-(a - e)*(-J * c))+(-J * (c + g))*((-J * (c + f))*(-J * (c + g))-(-J * c)*(-J * c))) - (-J * c)*((a - b)*((-J * c)*(a - e)-(d3)*(-J * (c + g)))-(d2)*((-J * (c + f))*(a - e)-(d3)*(-J * c))+(-J * c)*((-J * (c + f))*(-J * (c + g))-(-J * c)*(-J * c)))) - ( (d1)*((d2)*((d3)*(d4)-(a - e * v)*(-V * e + a))-(-J * c)*((-J * c)*(d4)-(a - e * v)*(-J * (Y * g + c)))+(-J * (c + g * y))*((-J * c)*(-V * e + a)-(d3)*(-J * (Y * g + c)))) - (a - b * z)*((-Z * b + a)*((d3)*(d4)-(a - e * v)*(-V * e + a))-(-J * c)*((-J * (W * f + c))*(d4)-(a - e * v)*(-J * c))+(-J * (c + g * y))*((-J * (W * f + c))*(-V * e + a)-(d3)*(-J * c))) + (-J * (c + f * w))*((-Z * b + a)*((-J * c)*(d4)-(a - e * v)*(-J * (Y * g + c)))-(d2)*((-J * (W * f + c))*(d4)-(a - e * v)*(-J * c))+(-J * (c + g * y))*((-J * (W * f + c))*(-J * (Y * g + c))-(-J * c)*(-J * c))) - (-J * c)*((-Z * b + a)*((-J * c)*(-V * e + a)-(d3)*(-J * (Y * g + c)))-(d2)*((-J * (W * f + c))*(-V * e + a)-(d3)*(-J * c))+(-J * c)*((-J * (W * f + c))*(-J * (Y * g + c))-(-J * c)*(-J * c)))) = _
  calc
    _ = ((((d1 * ((d2 * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + g) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))))))) + ((-1) * (d1 * ((d2 * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + (g * y)) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))))))))) + (((b + ((-1) * a)) * (((a + ((-1) * b)) * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f))))))))) + ((-1) * ((((-1) * a) + (b * z)) * (((a + ((-1) * (Z * b))) * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))))))))) + (((J * ((c + (f * w)) * (((a + ((-1) * (Z * b))) * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g))))))))))) + (((-1) * J) * ((c + f) * (((a + ((-1) * b)) * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g))))))))))) + ((J * (c * (((a + ((-1) * b)) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f)))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g)))))))))) + (((-1) * J) * (c * (((a + ((-1) * (Z * b))) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g)))))))))))))) := by ring
    _ = (((((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) + ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z))))))))))) + (((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) + ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))))) := by
      rw [fourier_page_0 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_1 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_2 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_3 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ]
    _ = _ := by ring

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent

open Astra2.BenzenoidOneInterior

lemma rgap_neg (φ : ℝ) : rgap (-φ)=rgap φ := by simp [rgap]

lemma weighted_square_le (k l A B : ℝ) (hk : 1<k) (hl : (k-1)*(l-1)=1) :
    (A+B)^2≤k*A^2+l*B^2 := by
  have hh : 0≤(k-1)*(k*A^2+l*B^2-(A+B)^2) := by
    calc
      _ = ((k-1)*A-B)^2 + ((k-1)*(l-1)-1)*B^2 := by ring
      _ ≥ 0 := by rw [hl,sub_self,zero_mul,add_zero]; exact sq_nonneg _
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by linarith))

lemma rgap_weighted_add (k l u v : ℝ) (hk : 1<k) (hl : 1<l)
    (hrel : (k-1)*(l-1)=1) :
    rgap (u+v)≤k*rgap u+l*rgap v := by
  have h (x : ℝ) : rgap x=2*Real.sin (x/2)^2 := by
    have hc := Real.cos_two_mul (x/2)
    have hs := Real.sin_sq_add_cos_sq (x/2)
    rw [show 2*(x/2)=x by ring] at hc
    unfold rgap
    linarith
  rw [h,h,h,show (u+v)/2=u/2+v/2 by ring,Real.sin_add]
  have hw := weighted_square_le k l
      (Real.sin (u/2)*Real.cos (v/2)) (Real.cos (u/2)*Real.sin (v/2)) hk hrel
  have h₁ : (Real.sin (u/2)*Real.cos (v/2))^2≤Real.sin (u/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (v/2)) (sq_nonneg (Real.sin (u/2)))
  have h₂ : (Real.cos (u/2)*Real.sin (v/2))^2≤Real.sin (v/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_right (Real.cos_sq_le_one (u/2)) (sq_nonneg (Real.sin (v/2)))
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0≤k)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0≤l)
  linarith

noncomputable def centerA (x : ℝ) : ℝ := x/(1+x)
noncomputable def weightK (x : ℝ) : ℝ := max 2 (1+4/(1+x))
noncomputable def weightL (x : ℝ) : ℝ := weightK x/(weightK x-1)

lemma pair_budget_corner (x a l b e : ℝ) (hx : 0<x) (ha : 0≤a) (hl : 0≤l)
    (hl2 : l≤2) (hcorner : l*a*x≤a*x+x^2/4)
    (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2) :
    l*a*(b+e)≤a*x+b*e := by
  let G (u v : ℝ) := a*x-l*a*(u+v)+u*v
  have g00 : 0≤G 0 0 := by unfold G; simp; positivity
  have g10 : 0≤G (x/2) 0 := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g01 : 0≤G 0 (x/2) := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g11 : 0≤G (x/2) (x/2) := by unfold G; nlinarith only [hcorner]
  have hform : (x/2)^2*G b e =
      (x/2-b)*(x/2-e)*G 0 0 + b*(x/2-e)*G (x/2) 0 +
      (x/2-b)*e*G 0 (x/2) + b*e*G (x/2) (x/2) := by unfold G; ring
  have hh : 0≤(x/2)^2*G b e := by
    rw [hform]
    have h₁ := sub_nonneg.mpr hbb
    have h₂ := sub_nonneg.mpr hee
    positivity
  have hg := nonneg_of_mul_nonneg_right hh (by positivity : 0<(x/2)^2)
  unfold G at hg
  linarith

theorem weight_properties (x : ℝ) (hx : 0<x) :
    1<weightK x ∧ 1<weightL x ∧ weightL x≤2 ∧
    (weightK x-1)*(weightL x-1)=1 ∧ centerA x*weightK x≤2 ∧
    weightL x*centerA x*x≤centerA x*x+x^2/4 := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  have hden : 0<1+x := by linarith
  have hk2 : 2≤k := le_max_left _ _
  have hk : 1<k := by linarith
  have hkm : 0<k-1 := by linarith
  have hrel : (k-1)*(l-1)=1 := by
    change (k-1)*(k/(k-1)-1)=1
    field_simp [ne_of_gt hkm] <;> ring
  have hl : 1<l := by
    unfold l weightL
    exact (lt_div_iff₀ hkm).mpr (by linarith)
  have hl2 : l≤2 := by
    unfold l weightL
    exact (div_le_iff₀ hkm).mpr (by linarith)
  have ha0 : 0≤a := div_nonneg hx.le hden.le
  have ha1 : a≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hak : a*k≤2 := by
    by_cases h : 1+4/(1+x)≤2
    · have h' : k=2 := max_eq_left h
      rw [h']; linarith
    · have h' : k=1+4/(1+x) := max_eq_right (le_of_not_ge h)
      rw [h']; unfold a centerA
      -- Clear the positive denominator after combining fractions.
      field_simp [ne_of_gt hden]
      nlinarith only [sq_nonneg (x-1/2)]
  have hc : l*a*x≤a*x+x^2/4 := by
    by_cases h : 3≤x
    · have hk' : k=2 := by
        unfold k weightK
        apply max_eq_left
        have hh : 4/(1+x)≤1 := (div_le_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=2 := by unfold l weightL; rw [show weightK x=2 from hk']; norm_num
      rw [hl']
      have hax : a≤x/4 := by
        unfold a centerA
        apply (div_le_iff₀ hden).mpr
        have hp := mul_nonneg hx.le (sub_nonneg.mpr h)
        nlinarith only [hp]
      have hmul := mul_le_mul_of_nonneg_right hax hx.le
      linarith
    · have hk' : k=1+4/(1+x) := by
        unfold k weightK
        apply max_eq_right
        have hh : 1≤4/(1+x) := (le_div_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=(5+x)/4 := by
        unfold l weightL
        rw [show weightK x=1+4/(1+x) from hk']
        field_simp [ne_of_gt hden]
        ring
      rw [hl']
      unfold a centerA
      field_simp [ne_of_gt hden]
      ring_nf
      linarith
  exact ⟨hk,hl,hl2,hrel,hak,hc⟩

/-- Entire compensation budget with exactly the two negative Fourier pairs.
The balanced rerouting produces the same single-angle coefficients on both
terminal pairs, independent of how much phase difference is reallocated. -/
theorem adjacent_negative_budget (x b e f g φ ψ η ξ : ℝ)
    (hx : 0<x) (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2)
    (hf : 0≤f) (hg : 0≤g) :
    centerA x*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ + 2*e*f*g*rgap ψ +
      centerA x*x*f*g*rgap (η-ξ) + b*e*f*g*rgap (φ-ψ-η+ξ) := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  let δ := η-ξ
  let ε := φ-ψ-δ
  obtain ⟨hk,hl,hl2,hrel,hak,hcorner⟩ := weight_properties x hx
  have ha : 0≤a := div_nonneg hx.le (by linarith)
  have hl0 : 0<l := by linarith
  have hcapacity := pair_budget_corner x a l b e hx ha hl0.le hl2 hcorner hb hbb he hee
  let h := max 0 (b+e-x/l)
  have hh0 : 0≤h := le_max_left _ _
  have hxl : x/2≤x/l := by
    apply (le_div_iff₀ hl0).mpr
    have hh := mul_le_mul_of_nonneg_left hl2 (by linarith : 0≤x/2)
    linarith
  have hhb : h≤b := max_le hb (by linarith)
  have hhe : h≤e := max_le he (by linarith)
  have hδ : l*(b+e-h)≤x := by
    have hh : b+e-h≤x/l := by have := le_max_right 0 (b+e-x/l); linarith
    have h' := (le_div_iff₀ hl0).mp hh
    simpa [mul_comm] using h'
  have hε : l*a*h≤b*e := by
    by_cases hz : b+e-x/l≤0
    · have hz' : h=0 := max_eq_left hz
      rw [hz',mul_zero]; positivity
    · have hz' : h=b+e-x/l := max_eq_right (le_of_not_ge hz)
      rw [hz']
      have hh : l*a*(b+e-x/l)=l*a*(b+e)-a*x := by
        field_simp [ne_of_gt hl0]
      rw [hh]
      linarith only [hcapacity]
  have haδ : rgap (φ-η+ξ)≤k*rgap φ+l*rgap δ := by
    rw [show φ-η+ξ=φ+(-δ) by unfold δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-δ) hk hl hrel
  have heδ : rgap (ψ+η-ξ)≤k*rgap ψ+l*rgap δ := by
    rw [show ψ+η-ξ=ψ+δ by unfold δ; ring]
    exact rgap_weighted_add k l ψ δ hk hl hrel
  have haε : rgap (φ-η+ξ)≤k*rgap ψ+l*rgap ε := by
    rw [show φ-η+ξ=ψ+ε by unfold ε δ; ring]
    exact rgap_weighted_add k l ψ ε hk hl hrel
  have heε : rgap (ψ+η-ξ)≤k*rgap φ+l*rgap ε := by
    rw [show ψ+η-ξ=φ+(-ε) by unfold ε δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-ε) hk hl hrel
  have ha₁ := mul_le_mul_of_nonneg_left haδ (show 0≤b-h/2 by linarith)
  have he₁ := mul_le_mul_of_nonneg_left heδ (show 0≤e-h/2 by linarith)
  have ha₂ := mul_le_mul_of_nonneg_left haε (show 0≤h/2 by linarith)
  have he₂ := mul_le_mul_of_nonneg_left heε (show 0≤h/2 by linarith)
  have hcombined : b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ) ≤
      k*(b*rgap φ+e*rgap ψ)+l*(b+e-h)*rgap δ+l*h*rgap ε := by
    linarith only [ha₁,he₁,ha₂,he₂]
  have hh := mul_le_mul_of_nonneg_left hcombined (mul_nonneg (mul_nonneg ha hf) hg)
  have hpφ := rgap_nonneg φ
  have hpψ := rgap_nonneg ψ
  have hpδ := rgap_nonneg δ
  have hpε := rgap_nonneg ε
  have hφ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤b*f*g*rgap φ)
  have hψ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤e*f*g*rgap ψ)
  have hδ' := mul_le_mul_of_nonneg_right hδ (by positivity : 0≤a*f*g*rgap δ)
  have hε' := mul_le_mul_of_nonneg_right hε (by positivity : 0≤f*g*rgap ε)
  change a*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ+2*e*f*g*rgap ψ+a*x*f*g*rgap (η-ξ)+b*e*f*g*rgap (φ-ψ-η+ξ)
  rw [show η-ξ=δ from rfl,show φ-ψ-η+ξ=ε by unfold ε δ; ring]
  linarith only [hh,hφ,hψ,hδ',hε']


end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

noncomputable def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ)*Complex.I)
lemma phase_add (u v : ℝ) : phase (u+v)=phase u*phase v := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
lemma phase_zero : phase 0=1 := by simp [phase]
lemma phase_unit (u : ℝ) : phase u*phase (-u)=1 := by
  rw [← phase_add,add_neg_cancel,phase_zero]
lemma phase_re (u : ℝ) : (phase u).re=Real.cos u := by simp [phase,Complex.exp_re,Complex.mul_re,Complex.mul_im]
lemma phase_im (u : ℝ) : (phase u).im=Real.sin u := by simp [phase,Complex.exp_im,Complex.mul_re,Complex.mul_im]
lemma phase_gap (u : ℝ) : (2:ℂ)-phase u-phase (-u)=((2*rgap u:ℝ):ℂ) := by
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.re_ofNat,phase_re,Real.cos_neg,Complex.ofReal_re,rgap]
    ring
  · simp only [Complex.sub_im,Complex.im_ofNat,phase_im,Real.sin_neg,Complex.ofReal_im]
    ring

noncomputable def coreMatrix (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
    !![(d1 : ℂ), (a : ℂ) - (b : ℂ) * phase (φ), -Complex.I * ((c : ℂ) + (f : ℂ) * phase (η)), -Complex.I * (c : ℂ);
      -phase (-φ) * (b : ℂ) + (a : ℂ), (d2 : ℂ), -Complex.I * (c : ℂ), -Complex.I * ((c : ℂ) + (g : ℂ) * phase (ξ));
      -Complex.I * (phase (-η) * (f : ℂ) + (c : ℂ)), -Complex.I * (c : ℂ), (d3 : ℂ), (a : ℂ) - (e : ℂ) * phase (ψ);
      -Complex.I * (c : ℂ), -Complex.I * (phase (-ξ) * (g : ℂ) + (c : ℂ)), -phase (-ψ) * (e : ℂ) + (a : ℂ), (d4 : ℂ)]

noncomputable def gapTable (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) : ℝ :=
    (c * g * (a ^ 2 - a * d1 - a * d3 + d1 * d3 + f ^ 2)) * rgap (ξ) +
    (f * g * (a ^ 2 + c ^ 2)) * rgap (η - ξ) +
    (c * f * (a ^ 2 - a * d2 - a * d4 + d2 * d4 + g ^ 2)) * rgap (η) +
    (-c * e * g * (a - d1)) * rgap (-ξ + ψ) +
    (-e * (a ^ 3 + a * b ^ 2 + 2 * a * c ^ 2 - a * d1 * d2 - c ^ 2 * d1 - c ^ 2 * d2)) * rgap (ψ) +
    (-a * e * f * g) * rgap (η - ξ + ψ) +
    (-c * e * f * (a - d2)) * rgap (η + ψ) +
    (b * c * e * f) * rgap (-η + φ - ψ) +
    (b * e * f * g) * rgap (-η + ξ + φ - ψ) +
    (b * e * (a ^ 2 + c ^ 2)) * rgap (φ - ψ) +
    (b * c * e * g) * rgap (ξ + φ - ψ) +
    (-b * c * f * (a - d4)) * rgap (-η + φ) +
    (-a * b * f * g) * rgap (-η + ξ + φ) +
    (-b * (a ^ 3 + 2 * a * c ^ 2 - a * d3 * d4 + a * e ^ 2 - c ^ 2 * d3 - c ^ 2 * d4)) * rgap (φ) +
    (-b * c * g * (a - d3)) * rgap (ξ + φ) +
    (b * e * (a ^ 2 + c ^ 2)) * rgap (φ + ψ)

theorem four_terminal_real_gap (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) :
    (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det.re -
      (coreMatrix a b e c f g d1 d2 d3 d4 φ ψ η ξ).det.re =
    2*gapTable a b e c f g d1 d2 d3 d4 φ ψ η ξ := by
  have H := four_terminal_fourier (a:ℂ) (b:ℂ) (e:ℂ) (c:ℂ) (f:ℂ) (g:ℂ)
    (d1:ℂ) (d2:ℂ) (d3:ℂ) (d4:ℂ)
    (phase φ) (phase (-φ)) (phase ψ) (phase (-ψ))
    (phase η) (phase (-η)) (phase ξ) (phase (-ξ)) Complex.I
    (phase_unit φ) (phase_unit ψ) (phase_unit η) (phase_unit ξ) Complex.I_sq
  have h0 : (2:ℂ)-phase (ξ)-phase (-ξ) = ((2*rgap (ξ):ℝ):ℂ) := by
    exact phase_gap (ξ)
  have h1 : (2:ℂ)-phase (-ξ) * phase (η)-phase (-η) * phase (ξ) = ((2*rgap (η - ξ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (η)=phase (η - ξ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-η) * phase (ξ)=phase (-(η - ξ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η - ξ)
  have h2 : (2:ℂ)-phase (η)-phase (-η) = ((2*rgap (η):ℝ):ℂ) := by
    exact phase_gap (η)
  have h3 : (2:ℂ)-phase (-ξ) * phase (ψ)-phase (-ψ) * phase (ξ) = ((2*rgap (-ξ + ψ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (ψ)=phase (-ξ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (ξ)=phase (-(-ξ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-ξ + ψ)
  have h4 : (2:ℂ)-phase (ψ)-phase (-ψ) = ((2*rgap (ψ):ℝ):ℂ) := by
    exact phase_gap (ψ)
  have h5 : (2:ℂ)-phase (-ξ) * phase (ψ) * phase (η)-phase (-ψ) * phase (-η) * phase (ξ) = ((2*rgap (η - ξ + ψ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (ψ) * phase (η)=phase (η - ξ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-η) * phase (ξ)=phase (-(η - ξ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η - ξ + ψ)
  have h6 : (2:ℂ)-phase (ψ) * phase (η)-phase (-ψ) * phase (-η) = ((2*rgap (η + ψ):ℝ):ℂ) := by
    rw [show phase (ψ) * phase (η)=phase (η + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-η)=phase (-(η + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η + ψ)
  have h7 : (2:ℂ)-phase (-ψ) * phase (-η) * phase (φ)-phase (-φ) * phase (ψ) * phase (η) = ((2*rgap (-η + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (-η) * phase (φ)=phase (-η + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (ψ) * phase (η)=phase (-(-η + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + φ - ψ)
  have h8 : (2:ℂ)-phase (-ψ) * phase (-η) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (ψ) * phase (η) = ((2*rgap (-η + ξ + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (-η) * phase (ξ) * phase (φ)=phase (-η + ξ + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (ψ) * phase (η)=phase (-(-η + ξ + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + ξ + φ - ψ)
  have h9 : (2:ℂ)-phase (-ψ) * phase (φ)-phase (-φ) * phase (ψ) = ((2*rgap (φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (φ)=phase (φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (ψ)=phase (-(φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (φ - ψ)
  have h10 : (2:ℂ)-phase (-ψ) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (ψ) = ((2*rgap (ξ + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (ξ) * phase (φ)=phase (ξ + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (ψ)=phase (-(ξ + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (ξ + φ - ψ)
  have h11 : (2:ℂ)-phase (-η) * phase (φ)-phase (-φ) * phase (η) = ((2*rgap (-η + φ):ℝ):ℂ) := by
    rw [show phase (-η) * phase (φ)=phase (-η + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (η)=phase (-(-η + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + φ)
  have h12 : (2:ℂ)-phase (-η) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (η) = ((2*rgap (-η + ξ + φ):ℝ):ℂ) := by
    rw [show phase (-η) * phase (ξ) * phase (φ)=phase (-η + ξ + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (η)=phase (-(-η + ξ + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + ξ + φ)
  have h13 : (2:ℂ)-phase (φ)-phase (-φ) = ((2*rgap (φ):ℝ):ℂ) := by
    exact phase_gap (φ)
  have h14 : (2:ℂ)-phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) = ((2*rgap (ξ + φ):ℝ):ℂ) := by
    rw [show phase (ξ) * phase (φ)=phase (ξ + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ)=phase (-(ξ + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (ξ + φ)
  have h15 : (2:ℂ)-phase (ψ) * phase (φ)-phase (-ψ) * phase (-φ) = ((2*rgap (φ + ψ):ℝ):ℂ) := by
    rw [show phase (ψ) * phase (φ)=phase (φ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-φ)=phase (-(φ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (φ + ψ)
  rw [h0] at H
  rw [h1] at H
  rw [h2] at H
  rw [h3] at H
  rw [h4] at H
  rw [h5] at H
  rw [h6] at H
  rw [h7] at H
  rw [h8] at H
  rw [h9] at H
  rw [h10] at H
  rw [h11] at H
  rw [h12] at H
  rw [h13] at H
  rw [h14] at H
  rw [h15] at H
  have HH : (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det -
      (coreMatrix a b e c f g d1 d2 d3 d4 φ ψ η ξ).det =
      ((2*gapTable a b e c f g d1 d2 d3 d4 φ ψ η ξ:ℝ):ℂ) := by
    convert H using 1
    · congr 1
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [coreMatrix,phase_zero] <;> ring
    · unfold gapTable
      push_cast
      ring
  simpa only [Complex.sub_re,Complex.ofReal_re] using congrArg Complex.re HH

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

/-- Actual 16-pair Fourier gap is nonnegative, once the two diagonal
incomes of each opposite-colour pair hold.  Every phase remains arbitrary. -/
theorem four_terminal_alignment (x a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ)
    (hx : 0<x) (ha : a=centerA x)
    (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2)
    (hc : 0≤c) (hf : 0≤f) (hg : 0≤g)
    (hd1 : a≤d1) (hd2 : a≤d2) (hd3 : a≤d3) (hd4 : a≤d4)
    (hcc : a^2+c^2=a*x)
    (hφ : 2*f*g≤a*(d3*d4-e^2-a^2)+c^2*(d3+d4-2*a))
    (hψ : 2*f*g≤a*(d1*d2-b^2-a^2)+c^2*(d1+d2-2*a)) :
    (coreMatrix a b e c f g d1 d2 d3 d4 φ ψ η ξ).det.re ≤
      (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det.re := by
  have ha0 : 0≤a := by rw [ha]; unfold centerA; positivity
  have h1 := sub_nonneg.mpr hd1
  have h2 := sub_nonneg.mpr hd2
  have h3 := sub_nonneg.mpr hd3
  have h4 := sub_nonneg.mpr hd4
  have hξ : 0≤c*g*((d1-a)*(d3-a)+f^2)*rgap ξ :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hη : 0≤c*f*((d2-a)*(d4-a)+g^2)*rgap η :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hψξ : 0≤c*e*g*(d1-a)*rgap (-ξ+ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hψη : 0≤c*e*f*(d2-a)*rgap (η+ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hpair1 : 0≤b*c*e*f*rgap (-η+φ-ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hpair2 : 0≤b*e*(a^2+c^2)*rgap (φ-ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hpair3 : 0≤b*c*e*g*rgap (ξ+φ-ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hφη : 0≤b*c*f*(d4-a)*rgap (-η+φ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hφξ : 0≤b*c*g*(d3-a)*rgap (ξ+φ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hφψ : 0≤b*e*(a^2+c^2)*rgap (φ+ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hPφ := mul_nonneg (sub_nonneg.mpr hφ) (show 0≤b*rgap φ by exact mul_nonneg hb (rgap_nonneg _))
  have hPψ := mul_nonneg (sub_nonneg.mpr hψ) (show 0≤e*rgap ψ by exact mul_nonneg he (rgap_nonneg _))
  have hbudget := adjacent_negative_budget x b e f g φ ψ η ξ hx hb hbb he hee hf hg
  rw [← ha] at hbudget
  have hδ : f*g*(a^2+c^2)*rgap (η-ξ)=a*x*f*g*rgap (η-ξ) := by rw [hcc];ring
  have hE : gapTable a b e c f g d1 d2 d3 d4 φ ψ η ξ ≥ 0 := by
    unfold gapTable
    rw [hδ,show η-ξ+ψ=ψ+η-ξ by ring,show -η+ξ+φ=φ-η+ξ by ring,
      show φ-η+ξ-ψ=φ-ψ-η+ξ by ring]
    linarith only [hbudget,hξ,hη,hψξ,hψη,hpair1,hpair2,hpair3,hφη,hφξ,hφψ,hPφ,hPψ]
  have H := four_terminal_real_gap a b e c f g d1 d2 d3 d4 φ ψ η ξ
  linarith only [hE,H]

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent

/-- Scalar polynomial for the same actual aligned block, with p and q the
real same-colour off-diagonals and U,V the two opposite-colour magnitudes. -/
noncomputable def alignedDet (p q U V c d1 d2 d3 d4 : ℝ) : ℝ :=
  (d1*d2-p^2)*(d3*d4-q^2)+d2*d4*U^2+d1*d3*V^2+(d2*d3+d1*d4)*c^2 -
    2*p*c*(d4*U+d3*V)-2*q*c*(d2*U+d1*V)+
    2*p*q*(U*V+c^2)+(U*V-c^2)^2

theorem alignedDet_eq (p q U V c d1 d2 d3 d4 : ℝ) :
    (!![(d1:ℂ),(p:ℂ),-Complex.I*(U:ℂ),-Complex.I*(c:ℂ);
        (p:ℂ),(d2:ℂ),-Complex.I*(c:ℂ),-Complex.I*(V:ℂ);
        -Complex.I*(U:ℂ),-Complex.I*(c:ℂ),(d3:ℂ),(q:ℂ);
        -Complex.I*(c:ℂ),-Complex.I*(V:ℂ),(q:ℂ),(d4:ℂ)] :
      Matrix (Fin 4) (Fin 4) ℂ).det = (alignedDet p q U V c d1 d2 d3 d4:ℂ) := by
  rw [det_four_literal]
  change
    (d1:ℂ)*((d2:ℂ)*((d3:ℂ)*(d4:ℂ)-(q:ℂ)*(q:ℂ))-
      (-Complex.I*(c:ℂ))*((-Complex.I*(c:ℂ))*(d4:ℂ)-(q:ℂ)*(-Complex.I*(V:ℂ)))+
      (-Complex.I*(V:ℂ))*((-Complex.I*(c:ℂ))*(q:ℂ)-(d3:ℂ)*(-Complex.I*(V:ℂ)))) -
    (p:ℂ)*((p:ℂ)*((d3:ℂ)*(d4:ℂ)-(q:ℂ)*(q:ℂ))-
      (-Complex.I*(c:ℂ))*((-Complex.I*(U:ℂ))*(d4:ℂ)-(q:ℂ)*(-Complex.I*(c:ℂ)))+
      (-Complex.I*(V:ℂ))*((-Complex.I*(U:ℂ))*(q:ℂ)-(d3:ℂ)*(-Complex.I*(c:ℂ)))) +
    (-Complex.I*(U:ℂ))*((p:ℂ)*((-Complex.I*(c:ℂ))*(d4:ℂ)-(q:ℂ)*(-Complex.I*(V:ℂ)))-
      (d2:ℂ)*((-Complex.I*(U:ℂ))*(d4:ℂ)-(q:ℂ)*(-Complex.I*(c:ℂ)))+
      (-Complex.I*(V:ℂ))*((-Complex.I*(U:ℂ))*(-Complex.I*(V:ℂ))-(-Complex.I*(c:ℂ))*(-Complex.I*(c:ℂ)))) -
    (-Complex.I*(c:ℂ))*((p:ℂ)*((-Complex.I*(c:ℂ))*(q:ℂ)-(d3:ℂ)*(-Complex.I*(V:ℂ)))-
      (d2:ℂ)*((-Complex.I*(U:ℂ))*(q:ℂ)-(d3:ℂ)*(-Complex.I*(c:ℂ)))+
      (-Complex.I*(c:ℂ))*((-Complex.I*(U:ℂ))*(-Complex.I*(V:ℂ))-(-Complex.I*(c:ℂ))*(-Complex.I*(c:ℂ)))) = _
  unfold alignedDet
  push_cast
  ring_nf
  simp only [Complex.I_sq,Complex.I_pow_four,mul_one]
  ring

theorem core_aligned_eq (a b e c f g d1 d2 d3 d4 : ℝ) :
    (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det =
      (alignedDet (a-b) (a-e) (c+f) (c+g) c d1 d2 d3 d4 : ℂ) := by
  rw [← alignedDet_eq]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coreMatrix,phase_zero] <;> ring

/-- Exact five-term coefficient of the adjacent same-colour rank-two update. -/
theorem aligned_same_update (p q U V c d1 d2 d3 d4 u v b : ℝ) :
    alignedDet (p-b) q U V c (d1+u) (d2+v) d3 d4 =
      alignedDet p q U V c d1 d2 d3 d4 +
      (d2*(d3*d4-q^2)+V^2*d3-2*V*c*q+c^2*d4)*u +
      (d1*(d3*d4-q^2)+U^2*d4-2*U*c*q+c^2*d3)*v +
      (d3*d4-q^2)*(u*v-b^2) +
      2*(p*(d3*d4-q^2)+c*(U*d4+V*d3)-q*(U*V+c^2))*b := by
  unfold alignedDet
  ring

/-- Exact five-term coefficient of the opposite-colour rank-two update. -/
theorem aligned_cross_update (p q U V c d1 d2 d3 d4 u v f : ℝ) :
    alignedDet p q (U+f) V c (d1+u) d2 (d3+v) d4 =
      alignedDet p q U V c d1 d2 d3 d4 +
      (d2*(d3*d4-q^2)+V^2*d3-2*V*c*q+c^2*d4)*u +
      (d4*(d1*d2-p^2)+V^2*d1-2*V*c*p+c^2*d2)*v +
      (d2*d4+V^2)*(u*v+f^2) +
      2*(U*(d2*d4+V^2)-V*c^2+V*p*q-c*d2*q-c*d4*p)*f := by
  unfold alignedDet
  ring

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent

/-- Each positive single-angle coefficient contains enough diagonal income to
 pay the full negative mixed sector interference, without assuming any
 relation between the two opposite-colour phases. -/
theorem singleton_coefficient_bound
    (x a c e u v F G f g : ℝ)
    (hx : 0<x) (ha : 0≤a) (hca : a*(1+a)+c^2=x)
    (hu : 0≤u) (hv : 0≤v) (hF : 0≤F) (hG : 0≤G)
    (he : e^2≤u*v) (hf : f^2≤x*F) (hg : g^2≤x*G) :
    2*f*g≤
      a*((1+a+u+F)*(1+a+v+G)-e^2-a^2)+
        c^2*((1+a+u+F)+(1+a+v+G)-2*a) := by
  have huv := mul_nonneg hu (add_nonneg hv hG)
  have huG := mul_nonneg hu hG
  have hvF := mul_nonneg hv hF
  have hFG := mul_nonneg hF hG
  have hsub : 0≤(u+F)*(v+G)-e^2 := by nlinarith only [he,huG,hvF,hFG]
  have hdiag : (1+a)*(F+G) ≤ (1+a+u+F)*(1+a+v+G)-e^2-a^2 := by
    have H := mul_nonneg (by linarith : 0≤1+a) (add_nonneg hu hv)
    nlinarith only [H,hsub,ha]
  have hlin : F+G≤(1+a+u+F)+(1+a+v+G)-2*a := by linarith only [hu,hv]
  have H := mul_le_mul_of_nonneg_left hdiag ha
  have K := mul_le_mul_of_nonneg_left hlin (sq_nonneg c)
  have Hfg : 2*f*g≤x*(F+G) := by nlinarith only [hf,hg,sq_nonneg (f-g)]
  calc
    2*f*g ≤ x*(F+G) := Hfg
    _ = a*((1+a)*(F+G))+c^2*(F+G) := by rw [← hca]; ring
    _ ≤ _ := add_le_add H K

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

/-- Opposite-colour sectors need both diagonal contraction estimates but
not a same-colour Hermitian determinant bound. -/
def CrossValid (x : ℝ) (s : SectorData) : Prop :=
  0<s.D ∧ 0≤ s.α ∧ 0≤ s.β ∧ 0≤ s.b ∧
  s.b^2≤x*s.α ∧ s.b^2≤x*s.β

def CrossInvLE (s t : SectorData) : Prop :=
  s.D≤ t.D ∧ s.D*s.α≤ t.D*t.α ∧ s.D*s.β≤ t.D*t.β ∧
  s.D*(s.α*s.β+s.b^2)≤ t.D*(t.α*t.β+t.b^2) ∧ s.D*s.b≤ t.D*t.b

noncomputable def adjacentCore (a c : ℝ) (s e f g : SectorData)
    (φ ψ η ξ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  coreMatrix a s.b e.b c f.b g.b
    (1+a+s.α+f.α) (1+a+s.β+g.α)
    (1+a+e.α+f.β) (1+a+e.β+g.β) φ ψ η ξ

noncomputable def adjacentScore (a c : ℝ) (s e f g : SectorData)
    (φ ψ η ξ : ℝ) : ℝ :=
  s.D*e.D*f.D*g.D*(adjacentCore a c s e f g φ ψ η ξ).det.re

noncomputable def alignedScore (a c : ℝ) (s e f g : SectorData) : ℝ :=
  s.D*e.D*f.D*g.D*alignedDet (a-s.b) (a-e.b) (c+f.b) (c+g.b) c
    (1+a+s.α+f.α) (1+a+s.β+g.α)
    (1+a+e.α+f.β) (1+a+e.β+g.β)

theorem alignedScore_eq (a c : ℝ) (s e f g : SectorData) :
    adjacentScore a c s e f g 0 0 0 0 = alignedScore a c s e f g := by
  unfold adjacentScore adjacentCore alignedScore
  rw [core_aligned_eq,Complex.ofReal_re]

/-- Every effective phase is aligned at once for the true four-sector core. -/
theorem adjacentScore_align (x a c : ℝ) (s e f g : SectorData) (φ ψ η ξ : ℝ)
    (hx : 0<x) (ha : a=centerA x) (hc : 0≤c) (hcc : a^2+c^2=a*x)
    (hs : s.Valid x) (he : e.Valid x) (hf : CrossValid x f) (hg : CrossValid x g) :
    adjacentScore a c s e f g φ ψ η ξ ≤ alignedScore a c s e f g := by
  obtain ⟨hDs,hsα,hsβ,hsb,hsh,_,_,hsP⟩ := hs
  obtain ⟨hDe,heα,heβ,heb,heh,_,_,heP⟩ := he
  obtain ⟨hDf,hfα,hfβ,hfb,hfA,hfB⟩ := hf
  obtain ⟨hDg,hgα,hgβ,hgb,hgA,hgB⟩ := hg
  have ha0 : 0≤a := by rw [ha]; unfold centerA; positivity
  have haq : a*(1+x)=x := by
    rw [ha]; unfold centerA
    field_simp [show 1+x≠0 by linarith]
  have hca : a*(1+a)+c^2=x := by linarith only [haq,hcc]
  have hφ := singleton_coefficient_bound x a c e.b e.α e.β f.β g.β f.b g.b
    hx ha0 hca heα heβ hfβ hgβ heP hfB hgB
  have hψ := singleton_coefficient_bound x a c s.b s.α s.β f.α g.α f.b g.b
    hx ha0 hca hsα hsβ hfα hgα hsP hfA hgA
  rw [← alignedScore_eq]
  unfold adjacentScore adjacentCore
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact four_terminal_alignment x a s.b e.b c f.b g.b
    (1+a+s.α+f.α) (1+a+s.β+g.α)
    (1+a+e.α+f.β) (1+a+e.β+g.β) φ ψ η ξ
    hx ha hsb (by linarith) heb (by linarith) hc hfb hgb
    (by linarith) (by linarith) (by linarith) (by linarith) hcc hφ hψ

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- Opposite-colour effective two-terminal Schur correction has real
nonnegative diagonal and skew-Hermitian off-diagonal; its determinant is
the plus-sign principal invariant. -/
theorem cross_two_det_formula (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i, 0≤S i i) (hskew : star (S 1 0) = -S 0 1) :
    S.det = (((S 0 0).re*(S 1 1).re+‖S 0 1‖^2:ℝ):ℂ) := by
  have H10 : S 1 0= -star (S 0 1) := by
    calc
      _ = star (star (S 1 0)) := by simp
      _ = _ := by rw [hskew,star_neg]
  rw [Matrix.det_fin_two,H10,mul_neg,sub_neg_eq_add,Complex.star_def,Complex.mul_conj,
    real_of_complex_nonneg _ (hdiag 0),real_of_complex_nonneg _ (hdiag 1),Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma cross_two_det_nonneg (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i, 0≤S i i) (hskew : star (S 1 0) = -S 0 1) :
    0≤S.det := by
  rw [cross_two_det_formula S hdiag hskew]
  exact_mod_cast add_nonneg
    (mul_nonneg (RCLike.nonneg_iff.mp (hdiag 0)).1 (RCLike.nonneg_iff.mp (hdiag 1)).1)
    (sq_nonneg ‖S 0 1‖)

lemma cross_two_det_re (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i, 0≤S i i) (hskew : star (S 1 0) = -S 0 1) :
    S.det.re=(S 0 0).re*(S 1 1).re+‖S 0 1‖^2 := by
  rw [cross_two_det_formula S hdiag hskew,Complex.ofReal_re]

/-- Each of the four ordinary physical determinant norms and the genuine
    directed arc coefficient norm is exactly its scalar sector invariant.
    Thus their separate bounds give the five comparisons used by gluing. -/
theorem cross_invariant_comparison_from_norms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D D' : Matrix ι ι ℂ) (B B' : Matrix ι (Fin 2) ℂ) (C C' : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) (hD' : IsUnit D') (hpos : 0≤D.det) (hpos' : 0≤D'.det)
    (hS : ∀ i,0≤(-C*D⁻¹*B) i i) (hS' : ∀ i,0≤(-C'*D'⁻¹*B') i i)
    (hskew : star ((-C*D⁻¹*B) 1 0) = -(-C*D⁻¹*B) 0 1)
    (hskew' : star ((-C'*D'⁻¹*B') 1 0) = -(-C'*D'⁻¹*B') 0 1)
    (h0 : ‖D.det‖≤‖D'.det‖)
    (h1 : ∀ k : Fin 2,
      ‖(Matrix.fromBlocks D (B.submatrix id (fun _ : Fin 1=>k))
        (C.submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det‖ ≤
      ‖(Matrix.fromBlocks D' (B'.submatrix id (fun _ : Fin 1=>k))
        (C'.submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det‖)
    (h2 : ‖(Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ ≤
      ‖(Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖)
    (h3 : ‖(WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
        (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ ≤
      ‖(WeightedDet.addArc (Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
        (Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖) :
    CrossInvLE (dataOf D.det.re (-C*D⁻¹*B)) (dataOf D'.det.re (-C'*D'⁻¹*B')) := by
  rw [complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos'] at h0
  have h1' (k : Fin 2) := h1 k
  have hone (k : Fin 2) : D.det.re*((-C*D⁻¹*B) k k).re ≤
      D'.det.re*((-C'*D'⁻¹*B') k k).re := by
    have hh := h1' k
    rw [one_terminal_det _ _ _ hD,one_terminal_det _ _ _ hD',norm_mul,norm_mul,
      complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos',
      complex_norm_eq_re_of_nonneg _ (hS k),
      complex_norm_eq_re_of_nonneg _ (hS' k)] at hh
    exact hh
  have htwo : D.det.re*(((-C*D⁻¹*B) 0 0).re*((-C*D⁻¹*B) 1 1).re+‖(-C*D⁻¹*B) 0 1‖^2) ≤
      D'.det.re*(((-C'*D'⁻¹*B') 0 0).re*((-C'*D'⁻¹*B') 1 1).re+‖(-C'*D'⁻¹*B') 0 1‖^2) := by
    rw [two_terminal_det _ _ _ hD,two_terminal_det _ _ _ hD',norm_mul,norm_mul,
      complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos',
      complex_norm_eq_re_of_nonneg _ (cross_two_det_nonneg _ hS hskew),
      complex_norm_eq_re_of_nonneg _ (cross_two_det_nonneg _ hS' hskew'),cross_two_det_re _ hS hskew,cross_two_det_re _ hS' hskew'] at h2
    exact h2
  rw [interface_det_norm _ _ _ hD,interface_det_norm _ _ _ hD',
    complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos'] at h3
  exact ⟨h0,hone 0,hone 1,htwo,h3⟩


end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def pairNextSameColor {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) (j : Fin 2) :
    {u : pairInterior p i // ¬u.val.2.2≠decide (i=0)} :=
  ⟨pairNextInside p i j,not_not.mpr (by
    change (pairNext a b o i j).2.2 = decide (i=0)
    rcases hi with rfl|rfl <;> simp [pairNext_colour])⟩

lemma pairNextSameColor_inj {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) :
    Function.Injective (pairNextSameColor p i hi) :=
  fun _ _ h=>pairNextInside_injective p i (congrArg Subtype.val h)

noncomputable def pairP {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let E := bipartiteBlock (fun u : pairInterior p i=>u.val.2.2) (decide (i=0)) (pairInternalAdj p i θ)
  ((1+t^2 • (Eᴴ*E))⁻¹).submatrix (pairNextSameColor p i hi) (pairNextSameColor p i hi)

theorem pairP_contraction {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    (pairP p i hi θ t).PosSemidef ∧ (1-pairP p i hi θ t).PosSemidef := by
  classical
  let E := bipartiteBlock (fun u : pairInterior p i=>u.val.2.2) (decide (i=0)) (pairInternalAdj p i θ)
  have hc := gram_inverse_contraction E (t^2) (sq_nonneg t)
  let e := pairNextSameColor p i hi
  have he : Function.Injective e := pairNextSameColor_inj p i hi
  refine ⟨hc.1.submatrix e,?_⟩
  have hh := hc.2.submatrix e
  have hform : ((1-(1+t^2 • (Eᴴ*E))⁻¹).submatrix e e) =
      (1-pairP p i hi θ t) := by
    ext j k
    simp only [Matrix.submatrix_apply,Matrix.sub_apply,pairP]
    rw [Matrix.one_apply,Matrix.one_apply]
    have h : e j=e k ↔ j=k := he.eq_iff
    simp only [h]
    rfl
  rwa [hform] at hh

theorem pairSameS_is_gram {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    pairS p i θ t=gramSector (pairP p i hi θ t) (pairZ p i θ) (t^2) := by
  ext j k
  unfold pairS
  rw [effectiveSector_apply]
  have h := bipartite_same_color_inverse (pairInternalAdj p i θ)
    (fun u : pairInterior p i=>u.val.2.2) (decide (i=0)) (pairInternalAdj_hermitian p i θ hθ)
    (pairInternalAdj_same p i θ) t (pairNextSameColor p i hi j) (pairNextSameColor p i hi k)
  change (pairD p i θ t)⁻¹ (pairNextInside p i j) (pairNextInside p i k) = _ at h
  rw [h]
  rfl

theorem pairSameS_psd_valid {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    (pairS p i θ t).PosSemidef ∧
      (dataOf (pairD p i θ t).det.re (pairS p i θ t)).Valid (t^2) := by
  have hP := pairP_contraction p i hi θ t
  have hD : 0 < (pairD p i θ t).det.re :=
    (RCLike.pos_iff.mp (pairD_pos p i θ hθ t)).1
  have hz : ∀ j,‖pairZ p i θ j‖=1 := fun j=>phaseZ_norm θ _ _
  rw [pairSameS_is_gram p i hi θ hθ t]
  exact ⟨gramSector_posSemidef _ _ _ (sq_nonneg t) hP.1,
    gramSector_dataValid _ _ _ _ (sq_nonneg t) hD hz hP.1 hP.2⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder

/-- Resolvent of a skew-Hermitian shift has both row and column Gram
 matrices equal to its Hermitian real part.  This is the exact estimate
 needed for opposite-colour terminal neighbors; they need not be distinct. -/
theorem inverse_gram_both {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : IsUnit D.det)
    (hreal : D+Dᴴ=(1:Matrix ι ι ℂ)+(1:Matrix ι ι ℂ)) :
    D⁻¹+(D⁻¹)ᴴ=D⁻¹*(D⁻¹)ᴴ+D⁻¹*(D⁻¹)ᴴ ∧
    D⁻¹+(D⁻¹)ᴴ=(D⁻¹)ᴴ*D⁻¹+(D⁻¹)ᴴ*D⁻¹ := by
  let R := D⁻¹
  have hRD : R*D=1 := Matrix.nonsing_inv_mul D hD
  have hDR : D*R=1 := Matrix.mul_nonsing_inv D hD
  have hDR' : Dᴴ*Rᴴ=1 := by
    have H := congrArg Matrix.conjTranspose hRD
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using H
  have hRD' : Rᴴ*Dᴴ=1 := by
    have H := congrArg Matrix.conjTranspose hDR
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using H
  change R+Rᴴ=R*Rᴴ+R*Rᴴ ∧ R+Rᴴ=Rᴴ*R+Rᴴ*R
  constructor
  · calc
      R+Rᴴ = R*(D+Dᴴ)*Rᴴ := by rw [mul_add,add_mul,hRD,one_mul,mul_assoc R Dᴴ Rᴴ,hDR',mul_one,add_comm]
      _ = _ := by rw [hreal,mul_add,mul_one,add_mul]
  · calc
      R+Rᴴ = Rᴴ*(D+Dᴴ)*R := by rw [mul_add,add_mul,hRD',one_mul,mul_assoc Rᴴ D R,hDR,mul_one,add_comm]
      _ = _ := by rw [hreal,mul_add,mul_one,add_mul]

lemma row_gram_re {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) (i : ι) :
    ((R*Rᴴ) i i).re = ∑ j, ‖R i j‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma col_gram_re {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) (i : ι) :
    ((Rᴴ*R) i i).re = ∑ j, ‖R j i‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem cross_inverse_entry_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : IsUnit D.det)
    (hreal : D+Dᴴ=(1:Matrix ι ι ℂ)+(1:Matrix ι ι ℂ)) (i j : ι) :
    ‖D⁻¹ i j‖^2 ≤ (D⁻¹ i i).re ∧
      ‖D⁻¹ i j‖^2 ≤ (D⁻¹ j j).re := by
  let R := D⁻¹
  obtain ⟨hrow,hcol⟩ := inverse_gram_both D hD hreal
  have hr := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hrow
  have hc := congrArg (fun M : Matrix ι ι ℂ => (M j j).re) hcol
  change (R i i + Rᴴ i i).re = ((R*Rᴴ) i i+(R*Rᴴ) i i).re at hr
  change (R j j + Rᴴ j j).re = ((Rᴴ*R) j j+(Rᴴ*R) j j).re at hc
  simp only [Complex.add_re,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_re,
    row_gram_re] at hr
  simp only [Complex.add_re,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_re,
    col_gram_re] at hc
  have Hi : ‖R i j‖^2 ≤ ∑ k, ‖R i k‖^2 :=
    Finset.single_le_sum (f:=fun k=>‖R i k‖^2) (fun k _=>sq_nonneg _) (Finset.mem_univ j)
  have Hj : ‖R i j‖^2 ≤ ∑ k, ‖R k j‖^2 :=
    Finset.single_le_sum (f:=fun k=>‖R k j‖^2) (fun k _=>sq_nonneg _) (Finset.mem_univ i)
  exact ⟨by linarith only [Hi,hr],by linarith only [Hj,hc]⟩

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- Exact opposite-colour effective sector. Every cross modulus has the
two required diagonal contraction bounds; the off-diagonal entries are
skew-Hermitian rather than a positive contraction. -/
theorem effective_cross_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : 0<D.det)
    (hreal : D+Dᴴ=(1:Matrix ι ι ℂ)+(1:Matrix ι ι ℂ))
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (t : ℝ)
    (hz : ∀ i,‖z i‖=1)
    (hRdiag : ∀ i, star (D⁻¹ (e i) (e i))=D⁻¹ (e i) (e i))
    (hRcross : star (D⁻¹ (e 1) (e 0))= -D⁻¹ (e 0) (e 1)) :
    (∀ i,0≤effectiveSector e z D t i i) ∧
    star (effectiveSector e z D t 1 0) = -effectiveSector e z D t 0 1 ∧
    CrossValid (t^2) (dataOf D.det.re (effectiveSector e z D t)) := by
  let R : Matrix (Fin 2) (Fin 2) ℂ := D⁻¹.submatrix e e
  have hD' : IsUnit D.det := isUnit_iff_ne_zero.mpr (ne_of_gt hD)
  have hS : effectiveSector e z D t=gramSector R z (t^2) := by
    ext i j
    rw [effectiveSector_apply]
    rfl
  have hDiag (i : Fin 2) : 0≤R i i := by
    have H := cross_inverse_entry_bounds D hD' hreal (e i) (e i)
    have Hr : 0≤(R i i).re := (sq_nonneg _).trans H.1
    have Hi := congrArg Complex.im (hRdiag i)
    change (star (R i i)).im=(R i i).im at Hi
    simp only [Complex.star_def,Complex.conj_im] at Hi
    exact RCLike.nonneg_iff.mpr ⟨Hr,by change (R i i).im=0; linarith only [Hi]⟩
  have hdpos : 0<D.det.re := (RCLike.pos_iff.mp hD).1
  have hSdiag (i : Fin 2) : 0≤gramSector R z (t^2) i i := by
    rw [gramSector_diag R z (t^2) hz]
    exact mul_nonneg (by exact_mod_cast sq_nonneg t) (hDiag i)
  have hSkew : star (gramSector R z (t^2) 1 0) = -gramSector R z (t^2) 0 1 := by
    unfold gramSector
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_conj]
    have H : (starRingEnd ℂ) (R 1 0) = -R 0 1 := hRcross
    rw [H]
    ring
  obtain ⟨h0,h1⟩ := cross_inverse_entry_bounds D hD' hreal (e 0) (e 1)
  have hA : ‖R 0 1‖^2≤(R 0 0).re := h0
  have hB : ‖R 0 1‖^2≤(R 1 1).re := h1
  rw [hS]
  refine ⟨hSdiag,hSkew,hdpos,(RCLike.nonneg_iff.mp (hSdiag 0)).1,
    (RCLike.nonneg_iff.mp (hSdiag 1)).1,norm_nonneg _,?_,?_⟩
  · change ‖gramSector R z (t^2) 0 1‖^2≤t^2*(gramSector R z (t^2) 0 0).re
    rw [gramSector_norm R z _ (sq_nonneg t) hz,gramSector_diag R z _ hz]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hA (sq_nonneg (t^2))]
  · change ‖gramSector R z (t^2) 0 1‖^2≤t^2*(gramSector R z (t^2) 1 1).re
    rw [gramSector_norm R z _ (sq_nonneg t) hz,gramSector_diag R z _ hz]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hB (sq_nonneg (t^2))]

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- The diagonal colour signature turns the Hermitian adjoint of a
bipartite imaginary shift back into itself. Its inverse is therefore
Hermitian within a colour, and skew-Hermitian across the two colours. -/
theorem inverse_colour_parity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ) (i j : ι) :
    let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
    star (D⁻¹ j i) = if color i=color j then D⁻¹ i j else -D⁻¹ i j := by
  classical
  let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
  let eps (i : ι) : ℂ := if color i then 1 else -1
  let J := Matrix.diagonal eps
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr
    (ne_of_gt (bipartite_det_positive A color false hA hz t))
  have hDstar : IsUnit Dᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hD.star
  have hJJ : J*J=1 := by
    ext i j
    by_cases h : i=j
    · subst j
      simp only [J,Matrix.diagonal_mul,Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
      cases he : color i <;> simp [eps,he]
    · simp [J,Matrix.diagonal_mul,Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  have hform : Dᴴ=J*D*J := by
    ext i j
    simp only [D,J,Matrix.conjTranspose_add,Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul,hA.eq,Matrix.add_apply,Matrix.smul_apply,
      Matrix.diagonal_mul,Matrix.mul_diagonal]
    have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
      simp [Complex.star_def,Complex.conj_I]
    rw [hI]
    by_cases h : color i=color j
    · rw [hz i j h]
      by_cases hij : i=j
      · subst j; cases he : color i <;> simp [eps,he,Matrix.one_apply]
      · simp [Matrix.one_apply,hij]
    · have hne : i≠j := fun e=>h (congrArg color e)
      rw [Matrix.one_apply_ne hne]
      cases hi : color i <;> cases hj : color j <;> simp_all [eps]
      all_goals ring
  have hDinv := Matrix.mul_nonsing_inv D hD
  have hInv : Dᴴ⁻¹=J*D⁻¹*J := by
    have H : Dᴴ*(J*D⁻¹*J)=1 := by
      rw [hform]
      calc
        _ = J*D*(J*J)*D⁻¹*J := by noncomm_ring
        _ = _ := by rw [hJJ,mul_one,mul_assoc J D D⁻¹,hDinv,mul_one,hJJ]
    exact ((Matrix.nonsing_inv_mul_cancel_left Dᴴ (J*D⁻¹*J) hDstar).symm.trans (by rw [H,mul_one])).symm
  have H := congrArg (fun M : Matrix ι ι ℂ => M i j) hInv
  rw [← Matrix.conjTranspose_nonsing_inv] at H
  simp only [Matrix.conjTranspose_apply,J,Matrix.diagonal_mul,Matrix.mul_diagonal] at H
  change star (D⁻¹ j i)=_
  rw [H]
  cases hi : color i <;> cases hj : color j <;> simp [eps,hi,hj] <;> ring

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder
open Matrix

lemma pairD_hermitian_sum {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (t : ℝ) :
    pairD p i θ t+(pairD p i θ t)ᴴ=1+1 := by
  let A := pairInternalAdj p i θ
  change (1+(Complex.I*(t:ℂ)) • A)+(1+(Complex.I*(t:ℂ)) • A)ᴴ=1+1
  have hA : A.IsHermitian := pairInternalAdj_hermitian p i θ hθ
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul,hA.eq]
  have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
    simp [Complex.star_def,Complex.conj_I]
  rw [hI,neg_smul]
  abel

theorem pairCrossS_valid {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=2 ∨ i=3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (t : ℝ) :
    (∀ j,0≤pairS p i θ t j j) ∧ star (pairS p i θ t 1 0)= -pairS p i θ t 0 1 ∧
    CrossValid (t^2) (dataOf (pairD p i θ t).det.re (pairS p i θ t)) := by
  let A := pairInternalAdj p i θ
  let e := pairNextInside p i
  have H (j k : Fin 2) := inverse_colour_parity A (fun u : pairInterior p i=>u.val.2.2)
    (pairInternalAdj_hermitian p i θ hθ) (pairInternalAdj_same p i θ) t (e j) (e k)
  have H' (j k : Fin 2) : star ((pairD p i θ t)⁻¹ (e k) (e j)) =
      if (e j).val.2.2=(e k).val.2.2 then (pairD p i θ t)⁻¹ (e j) (e k)
      else -((pairD p i θ t)⁻¹ (e j) (e k)) := H j k
  have hdiag (j : Fin 2) : star ((pairD p i θ t)⁻¹ (e j) (e j)) =
      (pairD p i θ t)⁻¹ (e j) (e j) := by
    have hh := H' j j
    rw [if_pos rfl] at hh
    exact hh
  have hc : (e 0).val.2.2≠(e 1).val.2.2 := by
    change (pairNext a b o i 0).2.2≠(pairNext a b o i 1).2.2
    rcases hi with rfl|rfl <;> simp [pairNext_colour]
  have hcross : star ((pairD p i θ t)⁻¹ (e 1) (e 0)) = -((pairD p i θ t)⁻¹ (e 0) (e 1)) := by
    simpa only [if_neg hc] using H' 0 1
  exact effective_cross_valid (pairD p i θ t) (pairD_pos p i θ hθ t)
    (pairD_hermitian_sum p i θ hθ t) e (pairZ p i θ) t (fun j=>phaseZ_norm θ _ _) hdiag hcross

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder
open Matrix

/-- All four ordinary determinant comparisons for the actual physical sector,
with its correct two terminal diagonal entries set to zero. -/
theorem pair_ordinary_norms {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (t : ℝ) (ht : 0≤t) :
    ‖(pairD p i θ t).det‖≤‖(pairD p i (fun _ _=>0) t).det‖ ∧
    (∀ k : Fin 2,
      ‖(Matrix.fromBlocks (pairD p i θ t)
        ((pairB p i θ t).submatrix id (fun _ : Fin 1=>k))
        ((pairC p i θ t).submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det‖ ≤
      ‖(Matrix.fromBlocks (pairD p i (fun _ _=>0) t)
        ((pairB p i (fun _ _=>0) t).submatrix id (fun _ : Fin 1=>k))
        ((pairC p i (fun _ _=>0) t).submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det‖) ∧
      ‖(pairLocalMatrix p i θ t).det‖≤‖(pairLocalMatrix p i (fun _ _=>0) t).det‖ := by
  classical
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  refine ⟨?_,?_,?_⟩
  · change ‖(pairD p i θ t).det‖≤‖(pairD p i θ₀ t).det‖
    unfold pairD
    rw [physicalShift_weighted,physicalShift_weighted]
    simp only [θ₀,phaseZ_zero]
    exact pair_sector_weighted_norm_bound hB huniq p i
      ⟨Subtype.val,Subtype.val_injective⟩ _ (fun u v=>by split <;> positivity) θ
  · intro k
    change ‖(Matrix.fromBlocks (pairD p i θ t)
      ((pairB p i θ t).submatrix id (fun _ : Fin 1=>k))
      ((pairC p i θ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖≤
      ‖(Matrix.fromBlocks (pairD p i θ₀ t)
      ((pairB p i θ₀ t).submatrix id (fun _ : Fin 1=>k))
      ((pairC p i θ₀ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖
    rw [fromBlocks_one_terminal_submatrix,fromBlocks_one_terminal_submatrix,
      pair_local_sector_matrix_eq _ _ _ hθ,pair_local_sector_matrix_eq _ _ _ hθ₀,
      weightedPhase_submatrix,weightedPhase_submatrix]
    simp only [θ₀,phaseZ_zero]
    exact pair_sector_weighted_norm_bound hB huniq p i
      ((oneTerminalEmbedding k).trans (pairLocalEmbedding p i)) _
      (fun u v=>localAmp_nonneg t ht _ _) θ
  · change ‖(Matrix.fromBlocks (pairD p i θ t) (pairB p i θ t) (pairC p i θ t) 0).det‖≤
      ‖(Matrix.fromBlocks (pairD p i θ₀ t) (pairB p i θ₀ t) (pairC p i θ₀ t) 0).det‖
    rw [pair_local_sector_matrix_eq _ _ _ hθ,pair_local_sector_matrix_eq _ _ _ hθ₀]
    simp only [θ₀,phaseZ_zero]
    exact pair_sector_weighted_norm_bound hB huniq p i (pairLocalEmbedding p i) _
      (localAmp_nonneg t ht) θ

/-- Same-colour sectors compare their five exact physical invariants. -/
theorem pair_same_invariants {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (t : ℝ) (ht : 0≤t) :
    (dataOf (pairD p i θ t).det.re (pairS p i θ t)).InvariantsLE
    (dataOf (pairD p i (fun _ _=>0) t).det.re (pairS p i (fun _ _=>0) t)) := by
  classical
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ₀ : ∀ u v,θ₀ v u = -θ₀ u v := by simp [θ₀]
  have hD (φ : Vertex → Vertex → ℝ) (hφ : ∀ u v,φ v u= -φ u v) : IsUnit (pairD p i φ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (pairD_pos p i φ hφ t)))
  obtain ⟨h0,h1,h2⟩ := pair_ordinary_norms hB huniq p i θ hθ t ht
  have h3 := pair_directed_norm_compare p i hB huniq θ hθ t ht
  rw [pairS_eq,pairS_eq]
  exact invariant_comparison_from_norms _ _ _ _ _ _ (hD θ hθ) (hD θ₀ hθ₀)
    (pairD_pos p i θ hθ t).le (pairD_pos p i θ₀ hθ₀ t).le
    (by rw [←pairS_eq];exact (pairSameS_psd_valid p i hi θ hθ t).1)
    (by rw [←pairS_eq];exact (pairSameS_psd_valid p i hi θ₀ hθ₀ t).1)
    h0 h1 h2 h3

/-- Opposite-colour sectors compare the signed-plus determinant invariant
instead, and all other four exact invariants. -/
theorem pair_cross_invariants {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=2 ∨ i=3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (t : ℝ) (ht : 0≤t) :
    CrossInvLE (dataOf (pairD p i θ t).det.re (pairS p i θ t))
      (dataOf (pairD p i (fun _ _=>0) t).det.re (pairS p i (fun _ _=>0) t)) := by
  classical
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ₀ : ∀ u v,θ₀ v u = -θ₀ u v := by simp [θ₀]
  have hD (φ : Vertex → Vertex → ℝ) (hφ : ∀ u v,φ v u= -φ u v) : IsUnit (pairD p i φ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (pairD_pos p i φ hφ t)))
  obtain ⟨h0,h1,h2⟩ := pair_ordinary_norms hB huniq p i θ hθ t ht
  have h3 := pair_directed_norm_compare p i hB huniq θ hθ t ht
  rw [pairS_eq,pairS_eq]
  exact cross_invariant_comparison_from_norms _ _ _ _ _ _ (hD θ hθ) (hD θ₀ hθ₀)
    (pairD_pos p i θ hθ t).le (pairD_pos p i θ₀ hθ₀ t).le
    (by rw [←pairS_eq];exact (pairCrossS_valid p i hi θ hθ t).1)
    (by rw [←pairS_eq];exact (pairCrossS_valid p i hi θ₀ hθ₀ t).1)
    (by rw [←pairS_eq];exact (pairCrossS_valid p i hi θ hθ t).2.1)
    (by rw [←pairS_eq];exact (pairCrossS_valid p i hi θ₀ hθ₀ t).2.1)
    h0 h1 h2 h3

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

lemma pair_directed_det_formula {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (t : ℝ) :
    pairDirectedDet p i θ t = -((pairD p i θ t).det*pairS p i θ t 0 1) := by
  have hD : IsUnit (pairD p i θ t) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (ne_of_gt (pairD_pos p i θ hθ t)))
  unfold pairDirectedDet pairLocalMatrix
  rw [interface_det_signed _ _ _ hD,←pairS_eq]

theorem pair_actual_same_zero {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=0 ∨ i=1)
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (t : ℝ) (ht : 0≤t) :
    pairS p i (fun _ _=>0) t 0 1≤0 := by
  classical
  let θ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ : ∀ u v,θ v u= -θ u v := by simp [θ]
  let D := pairD p i θ t
  let z := pairS p i θ t 0 1
  have hdpos : 0<D.det := pairD_pos p i θ hθ t
  have H := pair_directed_zero_same p i hi hB huniq t ht
  rw [pair_directed_det_formula p i θ hθ t] at H
  change 0≤-(D.det*z) at H
  rw [real_of_complex_nonneg D.det hdpos.le] at H
  have hd : 0<D.det.re := (RCLike.pos_iff.mp hdpos).1
  have hr := (RCLike.nonneg_iff.mp H).1
  have hs := (RCLike.nonneg_iff.mp H).2
  change 0≤(-((D.det.re:ℂ)*z)).re at hr
  change (-((D.det.re:ℂ)*z)).im=0 at hs
  simp only [Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  simp only [Complex.neg_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,neg_eq_zero] at hs
  have hz1 : z.re≤0 := by
    by_contra hn
    have hh := mul_pos hd (lt_of_not_ge hn)
    linarith only [hr,hh]
  have hz2 : z.im=0 := (mul_eq_zero.mp hs).resolve_left (ne_of_gt hd)
  apply neg_nonneg.mp
  apply RCLike.nonneg_iff.mpr
  change 0≤ -z.re ∧ -z.im=0
  exact ⟨neg_nonneg.mpr hz1,by simp [hz2]⟩

theorem pair_actual_cross_zero {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : ¬(i=0 ∨ i=1))
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (t : ℝ) (ht : 0≤t) :
    ∃ f : ℝ,0≤f ∧ pairS p i (fun _ _=>0) t 0 1= -Complex.I*(f:ℂ) := by
  classical
  let θ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ : ∀ u v,θ v u= -θ u v := by simp [θ]
  let D := pairD p i θ t
  let z := pairS p i θ t 0 1
  have hdpos : 0<D.det := pairD_pos p i θ hθ t
  obtain ⟨r,hr,H⟩ := pair_directed_zero_cross p i hi hB huniq t ht
  rw [pair_directed_det_formula p i θ hθ t] at H
  change -(D.det*z)=Complex.I*(r:ℂ) at H
  rw [real_of_complex_nonneg D.det hdpos.le] at H
  have hd : 0<D.det.re := (RCLike.pos_iff.mp hdpos).1
  refine ⟨r/D.det.re,div_nonneg hr hd.le,?_⟩
  change z= -Complex.I*((r/D.det.re:ℝ):ℂ)
  push_cast
  field_simp [show (D.det.re:ℂ)≠0 by exact_mod_cast ne_of_gt hd]
  linear_combination -H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

abbrev PairAllInterior {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) :=
  Σ i : Fin 4, pairInterior p i

def pairGlobalPhysicalVertex {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H)
    (u : PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2)) : Vertex :=
  Sum.elim (fun v=>v.2.val) (pairGlobalVertex a b o) u

lemma pairGlobalPhysicalVertex_mem {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H)
    (u : PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2)) :
    pairGlobalPhysicalVertex p u∈verts H := by
  rcases u with u|u
  · exact (sector_vertex_cover_general p _).mpr
      ⟨u.1,((pairInterior_iff p u.1 u.2.val).mp u.2.property).1⟩
  · obtain ⟨j,hj,hroot⟩ := pair_global_other_root a b o 0 u
    exact (sector_vertex_cover_general p _).mpr
      ⟨j,(pair_global_vertex_sector_iff p j u).mpr hroot⟩

def pairGlobalMap {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H)
    (u : PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2)) : verts H :=
  ⟨pairGlobalPhysicalVertex p u,pairGlobalPhysicalVertex_mem p u⟩

theorem pairGlobalMap_bijective {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) : Function.Bijective (pairGlobalMap p) := by
  classical
  constructor
  · intro u v h
    have H := congrArg Subtype.val h
    change pairGlobalPhysicalVertex p u=pairGlobalPhysicalVertex p v at H
    rcases u with u|u <;> rcases v with v|v
    · obtain ⟨i,u⟩ := u
      obtain ⟨j,v⟩ := v
      change u.val=v.val at H
      obtain ⟨hi,hnot⟩ := (pairInterior_iff p i u.val).mp u.property
      obtain ⟨hj,_⟩ := (pairInterior_iff p j v.val).mp v.property
      have e : i=j := pair_sector_interior_unique p u.val hnot i j hi (H.symm ▸ hj)
      subst j
      have e' : u=v := Subtype.ext H
      subst v
      rfl
    · exact False.elim (((pairInterior_iff p u.1 u.2.val).mp u.2.property).2 v H)
    · exact False.elim (((pairInterior_iff p v.1 v.2.val).mp v.2.property).2 u H.symm)
    · exact congrArg Sum.inr ((pairGlobalVertex_injective a b o) H)
  · intro w
    by_cases h : ∃ k : Fin 4 ⊕ Fin 2,w.val=pairGlobalVertex a b o k
    · obtain ⟨k,hk⟩ := h
      exact ⟨.inr k,Subtype.ext hk.symm⟩
    · obtain ⟨i,hi⟩ := (sector_vertex_cover_general p w.val).mp w.property
      have hn (k : Fin 4 ⊕ Fin 2) : w.val≠pairGlobalVertex a b o k := fun he=>h ⟨k,he⟩
      let wi : pairInterior p i := ⟨w.val,(pairInterior_iff p i w.val).mpr ⟨hi,hn⟩⟩
      exact ⟨.inl ⟨i,wi⟩,Subtype.ext rfl⟩

noncomputable def pairGlobalEquiv {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) :
    PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2) ≃ verts H :=
  Equiv.ofBijective (pairGlobalMap p) (pairGlobalMap_bijective p)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

noncomputable def centerPairMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1,Complex.I*(t:ℂ);Complex.I*(t:ℂ),1]

noncomputable def centerPairInverse (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/((1+t^2:ℝ):ℂ)) • (!![1,-Complex.I*(t:ℂ);-Complex.I*(t:ℂ),1] :
    Matrix (Fin 2) (Fin 2) ℂ)

theorem centerPair_det (t : ℝ) : (centerPairMatrix t).det = ((1+t^2:ℝ):ℂ) := by
  simp [centerPairMatrix,Matrix.det_fin_two]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem centerPair_inv (t : ℝ) : (centerPairMatrix t)⁻¹=centerPairInverse t := by
  have H : (centerPairMatrix t)*(centerPairInverse t)=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [centerPairMatrix,centerPairInverse,Matrix.mul_apply,
      Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two] <;> push_cast <;>
      field_simp [show (1+(t:ℂ)^2)≠0 by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity)] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  have hd : IsUnit (centerPairMatrix t).det := by
    rw [centerPair_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity))
  calc
    _ = (centerPairMatrix t)⁻¹*1 := by simp
    _ = (centerPairMatrix t)⁻¹*((centerPairMatrix t)*(centerPairInverse t)) := by rw [H]
    _ = _ := Matrix.nonsing_inv_mul_cancel_left _ _ hd

noncomputable def centerTerminalB (t : ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  fun i j=>if pairPortCenterIndex i=j then Complex.I*(t:ℂ) else 0
noncomputable def centerTerminalC (t : ℝ) : Matrix (Fin 2) (Fin 4) ℂ :=
  fun i j=>if pairPortCenterIndex j=i then Complex.I*(t:ℂ) else 0

noncomputable def centralContribution (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j=>if pairPortCenterIndex i=pairPortCenterIndex j then (centerA (t^2):ℂ)
    else -Complex.I*((t*centerA (t^2):ℝ):ℂ)

/-- Exact elimination of the two neighboring original center vertices. -/
theorem centerPair_schur (t : ℝ) :
    -(centerTerminalB t*(centerPairMatrix t)⁻¹*centerTerminalC t)=centralContribution t := by
  rw [centerPair_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centerTerminalB,centerTerminalC,centerPairInverse,centralContribution,pairPortCenterIndex,
      centerA,Matrix.mul_apply,Matrix.smul_apply,Matrix.neg_apply,Fin.sum_univ_two] <;>
    push_cast <;>
    field_simp [show (1+(t:ℂ)^2)≠0 by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity)] <;>
    ring_nf <;> simp [Complex.I_sq,Complex.I_pow_four] <;> ring

noncomputable def pairCentralBlock (t : ℝ) : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (1:Matrix (Fin 4) (Fin 4) ℂ) (centerTerminalB t)
    (centerTerminalC t) (centerPairMatrix t)

theorem centerPair_eliminate (t : ℝ) (P : Matrix (Fin 4) (Fin 4) ℂ) :
    (Matrix.fromBlocks P (centerTerminalB t) (centerTerminalC t) (centerPairMatrix t)).det =
      ((1+t^2:ℝ):ℂ)*(P+centralContribution t).det := by
  have hd : IsUnit (centerPairMatrix t).det := by
    rw [centerPair_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity))
  letI : Invertible (centerPairMatrix t) := Matrix.invertibleOfIsUnitDet _ hd
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,centerPair_det,←sub_neg_eq_add,←centerPair_schur]
  ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior

open Matrix Finset
open scoped Matrix BigOperators

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {S : ι → Type*} [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)]

def sigmaFiberEquiv (i : ι) : {v : Σ j,S j // v.1=i} ≃ S i where
  toFun v := cast (congrArg S v.property) v.val.2
  invFun v := ⟨⟨i,v⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨j,v⟩,h⟩
    change j=i at h
    subst j
    rfl
  right_inv := fun _=>rfl

theorem det_dependent_block_diagonal (D : ∀ i, Matrix (S i) (S i) ℂ) :
    (Matrix.blockDiagonal' D).det = ∏ i,(D i).det := by
  classical
  have ht : (Matrix.blockDiagonal' D).BlockTriangular (fun v => v.1) := by
    intro u v h
    rcases u with ⟨i,u⟩
    rcases v with ⟨j,v⟩
    exact Matrix.blockDiagonal'_apply_ne D u v (ne_of_gt h)
  rw [ht.det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Matrix.det_reindex_self (sigmaFiberEquiv (S:=S) i)]
  congr 1
  ext u v
  change Matrix.blockDiagonal' D ⟨i,u⟩ ⟨i,v⟩=D i u v
  exact Matrix.blockDiagonal'_apply_eq D i u v

lemma block_diagonal_isUnit (D : ∀ i, Matrix (S i) (S i) ℂ)
    (hD : ∀ i,IsUnit (D i)) : IsUnit (Matrix.blockDiagonal' D) := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det,det_dependent_block_diagonal]
  exact IsUnit.prod_univ_iff.mpr fun i => (Matrix.isUnit_iff_isUnit_det (D i)).mp (hD i)

theorem inverse_dependent_block_diagonal (D : ∀ i, Matrix (S i) (S i) ℂ)
    (hD : ∀ i,IsUnit (D i)) :
    (Matrix.blockDiagonal' D)⁻¹=Matrix.blockDiagonal' (fun i=>(D i)⁻¹) := by
  classical
  let M := Matrix.blockDiagonal' D
  let N := Matrix.blockDiagonal' (fun i=>(D i)⁻¹)
  have he : M*N=1 := by
    rw [show M*N=Matrix.blockDiagonal' (fun i=>D i*(D i)⁻¹) from
      (Matrix.blockDiagonal'_mul _ _).symm]
    have h : (fun i=>D i*(D i)⁻¹)=(1 : ∀ i,Matrix (S i) (S i) ℂ) := by
      funext i
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (D i)).mp (hD i))
    rw [h,Matrix.blockDiagonal'_one]
  have hM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (block_diagonal_isUnit D hD)
  calc
    M⁻¹=M⁻¹*1 := by simp
    _=M⁻¹*(M*N) := by rw [he]
    _=N := Matrix.nonsing_inv_mul_cancel_left _ _ hM

variable {γ : Type*} [Fintype γ]

def rowBlock (B : Matrix (Σ i,S i) γ ℂ) (i : ι) : Matrix (S i) γ ℂ :=
  fun u k=>B ⟨i,u⟩ k

def colBlock (C : Matrix γ (Σ i,S i) ℂ) (i : ι) : Matrix γ (S i) ℂ :=
  fun j u=>C j ⟨i,u⟩

lemma col_mul_dependent_diagonal (C : Matrix γ (Σ i,S i) ℂ)
    (D : ∀ i,Matrix (S i) (S i) ℂ) (j : γ) (i : ι) (v : S i) :
    (C*Matrix.blockDiagonal' D) j ⟨i,v⟩=(colBlock C i*D i) j v := by
  classical
  simp only [Matrix.mul_apply,← Finset.univ_sigma_univ,Finset.sum_sigma]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · intro j' _ hne
    apply Finset.sum_eq_zero
    intro u _
    rw [Matrix.blockDiagonal'_apply_ne D u v hne,mul_zero]
  · simp

theorem schur_dependent_block_sum (D : ∀ i,Matrix (S i) (S i) ℂ)
    (C : Matrix γ (Σ i,S i) ℂ) (B : Matrix (Σ i,S i) γ ℂ)
    (hD : ∀ i,IsUnit (D i)) :
    C*(Matrix.blockDiagonal' D)⁻¹*B=
      ∑ i, colBlock C i*(D i)⁻¹*rowBlock B i := by
  classical
  rw [inverse_dependent_block_diagonal D hD]
  ext j k
  simp only [Matrix.mul_apply,Matrix.sum_apply,← Finset.univ_sigma_univ,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro v _
  have hh := col_mul_dependent_diagonal C (fun i=>(D i)⁻¹) j i v
  simp only [Matrix.mul_apply,← Finset.univ_sigma_univ,Finset.sum_sigma] at hh
  rw [hh]
  rfl


end Astra2.BenzenoidOneInterior

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def pairGlobalShift {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix ((PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2))) ((PairAllInterior p ⊕ (Fin 4 ⊕ Fin 2))) ℂ :=
  physicalShift H θ (pairGlobalPhysicalVertex p) t

noncomputable def pairGlobalB {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Σ i : Fin 4,pairInterior p i) (Fin 4 ⊕ Fin 2) ℂ := fun u v=>
      pairGlobalShift p θ t (.inl u) (.inr v)

noncomputable def pairGlobalC {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 4 ⊕ Fin 2) (Σ i : Fin 4,pairInterior p i) ℂ := fun u v=>
      pairGlobalShift p θ t (.inr u) (.inl v)

theorem pairGlobalShift_fromBlocks {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (hgC : θ (pairCenter a b o 0) (pairCenter a b o 1)=0)
    (hgP : ∀ k,θ (pairCenter a b o (pairPortCenterIndex k)) (pairPort a b o k)=0) (t : ℝ) :
    pairGlobalShift p θ t = Matrix.fromBlocks
      (Matrix.blockDiagonal' (fun i=>pairD p i θ t))
      (pairGlobalB p θ t) (pairGlobalC p θ t) (pairCentralBlock t) := by
  classical
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq]
      unfold pairGlobalShift pairD physicalShift
      simp only [Matrix.add_apply,Matrix.smul_apply,physicalAdj,pairGlobalPhysicalVertex,pair_internal_edge_iff p i u]
      by_cases he : u=v
      · subst v; simp [IsEdge]
      · have hh : (Sigma.mk i u : Σ j : Fin 4,pairInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
        by_cases h : IsEdge (p.part i) u.val v.val
        · have hh := (pair_internal_edge_iff p i u v.val).mpr h
          simp [h,hh]
        · have hh : ¬IsEdge H u.val v.val := fun H=>(h ((pair_internal_edge_iff p i u v.val).mp H))
          simp [h,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne (fun k : Fin 4=>pairD p k θ t) u v h]
      have he : ¬IsEdge H u.val v.val := pair_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 4,pairInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,he,hh]
  · rfl
  · rfl

  · rcases u with u|u <;> rcases v with v|v
    · have hno : ¬ IsEdge H (pairPort a b o u) (pairPort a b o v) :=
        fun h=>pair_ports_no_lace a b o u v ⟨h.1,h.2.1⟩
      simp [pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,pairGlobalVertex,
        pairCentralBlock,hno,Matrix.one_apply]
    · have he : IsEdge H (pairPort a b o u) (pairCenter a b o v) ↔ pairPortCenterIndex u=v := by
        constructor
        · intro h
          rcases (pair_actual_center_edges p v _).mp (physical_edge_symm h) with h|⟨k,hk,h⟩
          · have H := pairGlobalVertex_injective a b o (show pairGlobalVertex a b o (.inl u)=
                pairGlobalVertex a b o (.inr (1-v)) from h)
            contradiction
          · have H := Sum.inl.inj ((pairGlobalVertex_injective a b o)
                (show pairGlobalVertex a b o (.inl u)=pairGlobalVertex a b o (.inl k) from h))
            exact H ▸ hk
        · intro h
          exact physical_edge_symm ((pair_actual_center_edges p v _).mpr (Or.inr ⟨u,h,rfl⟩))
      by_cases h : pairPortCenterIndex u=v
      · have hz : θ (pairPort a b o u) (pairCenter a b o v)=0 := by
          rw [hθ,←h,hgP,neg_zero]
        simp [pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,pairGlobalVertex,
          pairCentralBlock,centerTerminalB,he,h,phaseZ,hz]
      · simp [pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,pairGlobalVertex,
          pairCentralBlock,centerTerminalB,he,h]
    · have he : IsEdge H (pairCenter a b o u) (pairPort a b o v) ↔ pairPortCenterIndex v=u := by
        constructor
        · intro h
          rcases (pair_actual_center_edges p u _).mp h with h|⟨k,hk,h⟩
          · have H := pairGlobalVertex_injective a b o (show pairGlobalVertex a b o (.inl v)=
                pairGlobalVertex a b o (.inr (1-u)) from h)
            contradiction
          · have H := Sum.inl.inj ((pairGlobalVertex_injective a b o)
                (show pairGlobalVertex a b o (.inl v)=pairGlobalVertex a b o (.inl k) from h))
            exact H ▸ hk
        · intro h
          exact (pair_actual_center_edges p u _).mpr (Or.inr ⟨v,h,rfl⟩)
      by_cases h : pairPortCenterIndex v=u
      · have hz : θ (pairCenter a b o u) (pairPort a b o v)=0 := by rw [←h,hgP]
        simp [pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,pairGlobalVertex,
          pairCentralBlock,centerTerminalC,he,h,phaseZ,hz]
      · simp [pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,pairGlobalVertex,
          pairCentralBlock,centerTerminalC,he,h]
    · have h01 : IsEdge H (pairCenter a b o 0) (pairCenter a b o 1) :=
        (pair_actual_center_edges p 0 _).mpr (Or.inl rfl)
      have h10 := physical_edge_symm h01
      have hz10 : θ (pairCenter a b o 1) (pairCenter a b o 0)=0 := by rw [hθ,hgC,neg_zero]
      fin_cases u <;> fin_cases v <;>
        simp [pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,pairGlobalVertex,
          pairCentralBlock,centerPairMatrix,h01,h10,phaseZ,hgC,hz10] <;> simp [IsEdge]
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def pairExtendB {ι : Type*} (i : Fin 4) (B : Matrix ι (Fin 2) ℂ) :
    Matrix ι (Fin 4 ⊕ Fin 2) ℂ := fun u v=>match v with
    | .inl k=>if k=pairEnds i 0 then B u 0 else if k=pairEnds i 1 then B u 1 else 0
    | .inr _=>0

noncomputable def pairExtendC {ι : Type*} (i : Fin 4) (C : Matrix (Fin 2) ι ℂ) :
    Matrix (Fin 4 ⊕ Fin 2) ι ℂ := fun u v=>match u with
    | .inl k=>if k=pairEnds i 0 then C 0 v else if k=pairEnds i 1 then C 1 v else 0
    | .inr _=>0

lemma pairGlobalB_terminal_entry {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (u : pairInterior p i) (k : Fin 2) (t : ℝ) :
    pairGlobalB p θ t ⟨i,u⟩ (.inl (pairEnds i k))=pairB p i θ t u k := by
  classical
  rw [pair_B_entry]
  simp [pairGlobalB,pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,
    pairGlobalVertex,pair_internal_edge_iff p i u]

lemma pairGlobalC_terminal_entry {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : pairInterior p i) (k : Fin 2) (t : ℝ) :
    pairGlobalC p θ t (.inl (pairEnds i k)) ⟨i,u⟩=pairC p i θ t k u := by
  classical
  rw [pair_C_entry _ _ _ hθ]
  have h : IsEdge H (pairPort a b o (pairEnds i k)) u.val ↔
      IsEdge (p.part i) (pairPort a b o (pairEnds i k)) u.val :=
    ⟨fun he=>physical_edge_symm ((pair_internal_edge_iff p i u _).mp (physical_edge_symm he)),
     fun he=>physical_edge_symm ((pair_internal_edge_iff p i u _).mpr (physical_edge_symm he))⟩
  simp [pairGlobalC,pairGlobalShift,physicalShift,physicalAdj,pairGlobalPhysicalVertex,pairGlobalVertex,h]

theorem pairGlobalB_rowBlock {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rowBlock (pairGlobalB p θ t) i=pairExtendB i (pairB p i θ t) := by
  classical
  ext u v
  rcases v with k|k
  · by_cases h0 : k=pairEnds i 0
    · subst k
      change pairGlobalB p θ t ⟨i,u⟩ (.inl (pairEnds i 0))=_
      rw [pairGlobalB_terminal_entry]
      simp [pairExtendB]
    · by_cases h1 : k=pairEnds i 1
      · subst k
        change pairGlobalB p θ t ⟨i,u⟩ (.inl (pairEnds i 1))=_
        rw [pairGlobalB_terminal_entry]
        simp [pairExtendB,h0]
      · have hk : k∉Finset.univ.image (pairEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno : ¬IsEdge H u.val (pairPort a b o k) :=
          fun h=>pair_internal_port_missing p i k hk u (physical_edge_symm h)
        simp [rowBlock,pairExtendB,pairGlobalB,pairGlobalShift,physicalShift,physicalAdj,
          pairGlobalPhysicalVertex,pairGlobalVertex,hno,h0,h1]
  · have hno : ¬IsEdge H u.val (pairCenter a b o k) :=
      fun h=>pair_internal_center_noedge p i u k (physical_edge_symm h)
    simp [rowBlock,pairExtendB,pairGlobalB,pairGlobalShift,physicalShift,physicalAdj,
      pairGlobalPhysicalVertex,pairGlobalVertex,hno]

theorem pairGlobalC_colBlock {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    colBlock (pairGlobalC p θ t) i=pairExtendC i (pairC p i θ t) := by
  classical
  ext v u
  rcases v with k|k
  · by_cases h0 : k=pairEnds i 0
    · subst k
      change pairGlobalC p θ t (.inl (pairEnds i 0)) ⟨i,u⟩=_
      rw [pairGlobalC_terminal_entry _ _ _ hθ]
      simp [pairExtendC]
    · by_cases h1 : k=pairEnds i 1
      · subst k
        change pairGlobalC p θ t (.inl (pairEnds i 1)) ⟨i,u⟩=_
        rw [pairGlobalC_terminal_entry _ _ _ hθ]
        simp [pairExtendC,h0]
      · have hk : k∉Finset.univ.image (pairEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno := pair_internal_port_missing p i k hk u
        simp [colBlock,pairExtendC,pairGlobalC,pairGlobalShift,physicalShift,physicalAdj,
          pairGlobalPhysicalVertex,pairGlobalVertex,hno,h0,h1]
  · have hno := pair_internal_center_noedge p i u k
    simp [colBlock,pairExtendC,pairGlobalC,pairGlobalShift,physicalShift,physicalAdj,
      pairGlobalPhysicalVertex,pairGlobalVertex,hno]

def pairTerminalLift (i : Fin 4) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ := fun u v=>
      if u=pairEnds i 0 then
        if v=pairEnds i 0 then S 0 0 else if v=pairEnds i 1 then S 0 1 else 0
      else if u=pairEnds i 1 then
        if v=pairEnds i 0 then S 1 0 else if v=pairEnds i 1 then S 1 1 else 0
      else 0

def pairLiftSector (i : Fin 4) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (pairTerminalLift i S) (0 : Matrix (Fin 4) (Fin 2) ℂ)
    (0 : Matrix (Fin 2) (Fin 4) ℂ) (0 : Matrix (Fin 2) (Fin 2) ℂ)

theorem pairExtend_sector_mul {ι : Type*} [Fintype ι] (i : Fin 4)
    (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (P : Matrix ι ι ℂ) :
    pairExtendC i C*P*pairExtendB i B=pairLiftSector i (C*P*B) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;>
      simp [pairExtendC,pairExtendB,pairLiftSector,pairTerminalLift,pairEnds,Matrix.mul_apply]
  · simp [pairExtendB,Matrix.mul_apply,pairLiftSector]
  · simp [pairExtendC,Matrix.mul_apply,pairLiftSector]
  · simp [pairExtendC,Matrix.mul_apply,pairLiftSector]

lemma pairLiftSector_neg (i : Fin 4) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    pairLiftSector i (-S) = -pairLiftSector i S := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;>
      simp [pairLiftSector,pairTerminalLift,pairEnds,Matrix.neg_apply]
  · simp [pairLiftSector,Matrix.neg_apply]
  · simp [pairLiftSector,Matrix.neg_apply]
  · simp [pairLiftSector,Matrix.neg_apply]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def globalPhysicalEmbedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) : ThreeSectorIndex p ↪ Vertex :=
  ⟨fun u=>(globalSectorVertex p u).val,fun _ _ h=>(globalSectorVertex_bijective p).1 (Subtype.ext h)⟩

lemma globalPhysicalEmbedding_internal {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (u : sectorInterior p i) :
    globalPhysicalEmbedding p (.inl ⟨i,u⟩)=u.val := rfl

lemma globalPhysicalEmbedding_terminal {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (k : Fin 3) :
    globalPhysicalEmbedding p (.inr (.inl k))=terminal a b s k := rfl

lemma globalPhysicalEmbedding_center {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (u : Unit) :
    globalPhysicalEmbedding p (.inr (.inr u))=(a,b,s) := rfl

noncomputable def globalShift {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (ThreeSectorIndex p) (ThreeSectorIndex p) ℂ :=
  physicalShift H θ (globalPhysicalEmbedding p) t

noncomputable def globalB {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Σ i : Fin 3,sectorInterior p i) (Fin 3 ⊕ Unit) ℂ := fun u v=>
      globalShift p θ t (.inl u) (.inr v)

noncomputable def globalC {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 3 ⊕ Unit) (Σ i : Fin 3,sectorInterior p i) ℂ := fun u v=>
      globalShift p θ t (.inr u) (.inl v)

noncomputable def centralBlock (t : ℝ) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℂ)
    (fun _ _=>Complex.I*(t:ℂ)) (fun _ _=>Complex.I*(t:ℂ)) (1 : Matrix Unit Unit ℂ)

theorem globalShift_fromBlocks {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (hg : ∀ v,θ (a,b,s) v=0) (t : ℝ) :
    globalShift p θ t = Matrix.fromBlocks
      (Matrix.blockDiagonal' (fun i=>sectorD p i θ t))
      (globalB p θ t) (globalC p θ t) (centralBlock t) := by
  classical
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq]
      unfold globalShift sectorD physicalShift
      simp only [Matrix.add_apply,Matrix.smul_apply,physicalAdj,globalPhysicalEmbedding_internal,internal_edge_iff_sector p i u]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne (fun k : Fin 3=>sectorD p k θ t) u v h]
      have he : ¬IsEdge H u.val v.val := sector_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,he,hh]
  · rfl
  · rfl
  · rcases u with u|u <;> rcases v with v|v
    · have hno : ¬IsEdge H (terminal a b s u) (terminal a b s v) := by
        intro h; exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,centralBlock,hno,Matrix.one_apply]
      change (if u=v then (1:ℂ) else 0)=(1:Matrix (Fin 3) (Fin 3) ℂ) u v
      rw [Matrix.one_apply]
    · have he : IsEdge H (terminal a b s u) (a,b,s) :=
        physical_edge_symm ((actual_center_neighbors p _).mpr ⟨u,rfl⟩)
      have hz : θ (terminal a b s u) (a,b,s)=0 := by rw [hθ,hg,neg_zero]
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,globalPhysicalEmbedding_center,
        centralBlock,he,phaseZ,hz]
      rfl
    · have he : IsEdge H (a,b,s) (terminal a b s v) :=
        (actual_center_neighbors p _).mpr ⟨v,rfl⟩
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,globalPhysicalEmbedding_center,
        centralBlock,he,phaseZ,hg]
      rfl
    · cases u; cases v
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_center,centralBlock,IsEdge]
      change (1:ℂ)=(1:Matrix Unit Unit ℂ) () ()
      simp

noncomputable def extendB {ι : Type*} (i : Fin 3) (B : Matrix ι (Fin 2) ℂ) :
    Matrix ι (Fin 3 ⊕ Unit) ℂ := fun u v=>match v with
    | .inl k=>if k=i+1 then B u 0 else if k=i+2 then B u 1 else 0
    | .inr _=>0

noncomputable def extendC {ι : Type*} (i : Fin 3) (C : Matrix (Fin 2) ι ℂ) :
    Matrix (Fin 3 ⊕ Unit) ι ℂ := fun u v=>match u with
    | .inl k=>if k=i+1 then C 0 v else if k=i+2 then C 1 v else 0
    | .inr _=>0

lemma globalB_terminal_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (u : sectorInterior p i) (k : Fin 2) (t : ℝ) :
    globalB p θ t ⟨i,u⟩ (.inl (sectorEnds i k))=sectorB p i θ t u k := by
  classical
  rw [sector_B_entry]
  simp [globalB,globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,
    globalPhysicalEmbedding_terminal,internal_edge_iff_sector p i u]

lemma globalC_terminal_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : sectorInterior p i) (k : Fin 2) (t : ℝ) :
    globalC p θ t (.inl (sectorEnds i k)) ⟨i,u⟩=sectorC p i θ t k u := by
  classical
  rw [sector_C_entry _ _ _ hθ]
  have h : IsEdge H (terminal a b s (sectorEnds i k)) u.val ↔
      IsEdge (p.part i) (terminal a b s (sectorEnds i k)) u.val :=
    ⟨fun he=>physical_edge_symm ((internal_edge_iff_sector p i u _).mp (physical_edge_symm he)),
     fun he=>physical_edge_symm ((internal_edge_iff_sector p i u _).mpr (physical_edge_symm he))⟩
  simp [globalC,globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,h]

theorem globalB_rowBlock {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rowBlock (globalB p θ t) i=extendB i (sectorB p i θ t) := by
  classical
  ext u v
  rcases v with k|k
  · by_cases h : k=i
    · subst k
      have hno : ¬IsEdge H u.val (terminal a b s i) :=
        fun h=>sector_internal_missing_terminal_noedge p i u (physical_edge_symm h)
      have h0 := sectorEnds_ne i 0
      have h1 := sectorEnds_ne i 1
      change i≠i+1 at h0
      change i≠i+2 at h1
      simp [rowBlock,extendB,globalB,globalShift,physicalShift,physicalAdj,
        globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,hno,h0,h1]
    · obtain ⟨j,hj⟩ := sectorEnds_cover i k (Ne.symm h)
      subst k
      change globalB p θ t ⟨i,u⟩ (.inl (sectorEnds i j))=_
      rw [globalB_terminal_entry]
      have hneq : i+2≠i+1 := by fin_cases i <;> decide
      fin_cases j <;> simp [extendB,sectorEnds,hneq]
  · have hno : ¬IsEdge H u.val (a,b,s) := fun h=>sector_internal_not_center_edge p i u (physical_edge_symm h)
    simp [rowBlock,extendB,globalB,globalShift,physicalShift,physicalAdj,
      globalPhysicalEmbedding_internal,globalPhysicalEmbedding_center,hno]

theorem globalC_colBlock {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    colBlock (globalC p θ t) i=extendC i (sectorC p i θ t) := by
  classical
  ext v u
  rcases v with k|k
  · by_cases h : k=i
    · subst k
      have hno := sector_internal_missing_terminal_noedge p i u
      have h0 := sectorEnds_ne i 0
      have h1 := sectorEnds_ne i 1
      change i≠i+1 at h0
      change i≠i+2 at h1
      simp [colBlock,extendC,globalC,globalShift,physicalShift,physicalAdj,
        globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,hno,h0,h1]
    · obtain ⟨j,hj⟩ := sectorEnds_cover i k (Ne.symm h)
      subst k
      change globalC p θ t (.inl (sectorEnds i j)) ⟨i,u⟩=_
      rw [globalC_terminal_entry _ _ _ hθ]
      have hneq : i+2≠i+1 := by fin_cases i <;> decide
      fin_cases j <;> simp [extendC,sectorEnds,hneq]
  · have hno := sector_internal_not_center_edge p i u
    simp [colBlock,extendC,globalC,globalShift,physicalShift,physicalAdj,
      globalPhysicalEmbedding_internal,globalPhysicalEmbedding_center,hno]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior

/-- An explicitly phased complex effective off-diagonal. -/
noncomputable def coreQ (x b φ : ℝ) : ℂ :=
  ⟨x-b*Real.cos φ, -(b*Real.sin φ)⟩

lemma coreQ_sq (x b φ : ℝ) :
    (coreQ x b φ).re^2 + (coreQ x b φ).im^2 =
    x^2+b^2-2*x*b*Real.cos φ := by
  calc
    _ = x^2-2*x*b*Real.cos φ + b^2 * (Real.sin φ^2+Real.cos φ^2) := by
      simp only [coreQ]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

lemma coreQ_triple (x b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) :
    (coreQ x b₁ φ₁ * coreQ x b₂ φ₂ * coreQ x b₃ φ₃).re =
    x^3 - x^2*(b₁*Real.cos φ₁+b₂*Real.cos φ₂+b₃*Real.cos φ₃) +
    x*(b₁*b₂*Real.cos (φ₁+φ₂)+b₂*b₃*Real.cos (φ₂+φ₃)+
      b₃*b₁*Real.cos (φ₃+φ₁)) - b₁*b₂*b₃*Real.cos (φ₁+(φ₂+φ₃)) := by
  simp only [coreQ, Complex.mul_re, Complex.mul_im, Real.cos_add, Real.sin_add]
  ring

lemma hermitian_three_det_re (d₁ d₂ d₃ : ℝ) (z₁ z₂ z₃ : ℂ) :
    (Matrix.det
      (!![(d₁ : ℂ),z₁,star z₃; star z₁,(d₂ : ℂ),z₂;
          z₃,star z₂,(d₃ : ℂ)] : Matrix (Fin 3) (Fin 3) ℂ)).re =
    d₁*d₂*d₃ - d₃*(z₁.re^2+z₁.im^2) -
    d₁*(z₂.re^2+z₂.im^2) - d₂*(z₃.re^2+z₃.im^2) +
      2*(z₁*z₂*z₃).re := by
  simp [Matrix.det_fin_three, Complex.star_def, Complex.mul_re, Complex.mul_im]
  ring

noncomputable def coreMat (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  !![(d₁ : ℂ),coreQ x b₁ φ₁,star (coreQ x b₃ φ₃);
     star (coreQ x b₁ φ₁),(d₂ : ℂ),coreQ x b₂ φ₂;
     coreQ x b₃ φ₃,star (coreQ x b₂ φ₂),(d₃ : ℂ)]

lemma coreMat_det_re (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) :
    (Matrix.det (coreMat x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃)).re =
    coreDet x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ := by
  unfold coreMat coreDet
  rw [hermitian_three_det_re, coreQ_sq, coreQ_sq, coreQ_sq, coreQ_triple]

theorem actual_three_sector_alignment
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ)
    (hx : 0 ≤ x) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hd₁ : x ≤ d₁) (hd₂ : x ≤ d₂) (hd₃ : x + 1 ≤ d₃)
    (hhalf : 2*b₁ ≤ x) (hcomp : x + 2*b₂*b₃ ≤ x*(d₃-x)) :
    2*(x*b₁*rgap φ₁+x*b₂*(d₁-x)*rgap φ₂+x*b₃*(d₂-x)*rgap φ₃) ≤
      (Matrix.det (coreMat x d₁ d₂ d₃ b₁ b₂ b₃ 0 0 0)).re -
      (Matrix.det (coreMat x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃)).re := by
  rw [coreMat_det_re,coreMat_det_re]
  exact core_align_quantitative x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃
    hx hb₁ hb₂ hb₃ hd₁ hd₂ hd₃ hhalf hcomp


end Astra2.BenzenoidOneInterior

end


section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder BigOperators

/-- The two terminal positions of sector i are i+1,i+2 modulo three. -/
def terminalBlockLift (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun k l => if k=i+1 then (if l=i+1 then S 0 0 else if l=i+2 then S 0 1 else 0)
     else if k=i+2 then (if l=i+1 then S 1 0 else if l=i+2 then S 1 1 else 0)
     else 0

noncomputable def gluedCore (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun k l=>(if k=l then 1 else 0)+(x:ℂ)+∑ i : Fin 3,terminalBlockLift i (S i) k l

lemma coreQ_arg (x : ℝ) (z : ℂ) : coreQ x ‖z‖ (-z).arg=(x:ℂ)+z := by
  have hr := Complex.norm_mul_cos_arg (-z)
  have hi := Complex.norm_mul_sin_arg (-z)
  rw [norm_neg,Complex.neg_re] at hr
  rw [norm_neg,Complex.neg_im] at hi
  apply Complex.ext
  · simp [coreQ,hr]
  · simp [coreQ,hi]

lemma coreQ_nonpos (x : ℝ) (z : ℂ) (hz : z≤0) :
    coreQ x ‖z‖ 0=(x:ℂ)+z := by
  have hn : 0≤-z := neg_nonneg.mpr hz
  have he := complex_norm_eq_re_of_nonneg (-z) hn
  rw [norm_neg,Complex.neg_re] at he
  have hi : z.im=0 := by
    have hh := (RCLike.nonneg_iff.mp hn).2
    simpa using hh
  apply Complex.ext <;> simp [coreQ,he,hi]

lemma gluedCore_eq_explicit (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    gluedCore x S =
      !![1+(x:ℂ)+S 2 0 0+S 1 1 1, (x:ℂ)+S 2 0 1, (x:ℂ)+S 1 1 0;
        (x:ℂ)+S 2 1 0,1+(x:ℂ)+S 2 1 1+S 0 0 0,(x:ℂ)+S 0 0 1;
        (x:ℂ)+S 1 0 1,(x:ℂ)+S 0 1 0,1+(x:ℂ)+S 0 1 1+S 1 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gluedCore,terminalBlockLift,Fin.sum_univ_three,Matrix.sum_apply,Matrix.add_apply] <;> ring

lemma gluedCore_phased (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,(S i).PosSemidef) :
    gluedCore x S =
      coreMat x (1+x+(S 2 0 0).re+(S 1 1 1).re)
        (1+x+(S 2 1 1).re+(S 0 0 0).re) (1+x+(S 0 1 1).re+(S 1 0 0).re)
        ‖S 2 0 1‖ ‖S 0 0 1‖ ‖S 1 0 1‖
        (-S 2 0 1).arg (-S 0 0 1).arg (-S 1 0 1).arg := by
  rw [gluedCore_eq_explicit]
  have hdiag (i : Fin 3) (j : Fin 2) : ((S i j j).re:ℂ)=S i j j :=
    (real_of_complex_nonneg _ ((hS i).diag_nonneg (i:=j))).symm
  have hs (i : Fin 3) : S i 1 0=star (S i 0 1) := ((hS i).isHermitian.apply 1 0).symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coreMat,coreQ_arg,hdiag,hs] <;> ring

lemma gluedCore_aligned (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,(S i).PosSemidef) (hsign : ∀ i,S i 0 1≤0) :
    gluedCore x S =
      coreMat x (1+x+(S 2 0 0).re+(S 1 1 1).re)
        (1+x+(S 2 1 1).re+(S 0 0 0).re) (1+x+(S 0 1 1).re+(S 1 0 0).re)
        ‖S 2 0 1‖ ‖S 0 0 1‖ ‖S 1 0 1‖ 0 0 0 := by
  rw [gluedCore_eq_explicit]
  have hdiag (i : Fin 3) (j : Fin 2) : ((S i j j).re:ℂ)=S i j j :=
    (real_of_complex_nonneg _ ((hS i).diag_nonneg (i:=j))).symm
  have hs (i : Fin 3) : S i 1 0=star (S i 0 1) := ((hS i).isHermitian.apply 1 0).symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coreMat,coreQ_nonpos,hsign,hdiag,hs] <;> ring

theorem glued_core_comparison (x : ℝ) (d d' : Fin 3 → ℝ)
    (S S' : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hx : 0≤x)
    (hS : ∀ i,(S i).PosSemidef) (hS' : ∀ i,(S' i).PosSemidef)
    (hs : ∀ i,(dataOf (d i) (S i)).Valid x) (hs' : ∀ i,(dataOf (d' i) (S' i)).Valid x)
    (hsign : ∀ i,S' i 0 1≤0)
    (hle : ∀ i,(dataOf (d i) (S i)).InvariantsLE (dataOf (d' i) (S' i))) :
    (∏ i,d i)*(gluedCore x S).det.re≤(∏ i,d' i)*(gluedCore x S').det.re := by
  rw [gluedCore_phased x S hS,gluedCore_aligned x S' hS' hsign,
    coreMat_det_re,coreMat_det_re]
  simp only [Fin.prod_univ_three]
  have he := three_sector_invariant_comparison x
    (dataOf (d 2) (S 2)) (dataOf (d' 2) (S' 2))
    (dataOf (d 0) (S 0)) (dataOf (d' 0) (S' 0))
    (dataOf (d 1) (S 1)) (dataOf (d' 1) (S' 1))
    (-S 2 0 1).arg (-S 0 0 1).arg (-S 1 0 1).arg hx
    (hs 2) (hs 0) (hs 1) (hs' 2) (hs' 0) (hs' 1) (hle 2) (hle 0) (hle 1)
  unfold gluedScore dataOf at he
  convert he using 1 <;> ring


end Astra2.BenzenoidOneInterior

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

def liftSector4 (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (terminalBlockLift i S) (0 : Matrix (Fin 3) Unit ℂ)
    (0 : Matrix Unit (Fin 3) ℂ) (0 : Matrix Unit Unit ℂ)

theorem extend_sector_mul {ι : Type*} [Fintype ι] (i : Fin 3)
    (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (P : Matrix ι ι ℂ) :
    extendC i C*P*extendB i B=liftSector4 i (C*P*B) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;>
      simp [extendC,extendB,liftSector4,terminalBlockLift,Matrix.mul_apply]
  · simp [extendB,Matrix.mul_apply,liftSector4]
  · simp [extendC,Matrix.mul_apply,liftSector4]
  · simp [extendC,extendB,Matrix.mul_apply,liftSector4]

lemma liftSector4_neg (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    liftSector4 i (-S) = -liftSector4 i S := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;> simp [liftSector4,terminalBlockLift,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]

theorem globalSchur_sum {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    globalC p θ t*(Matrix.blockDiagonal' (fun i=>sectorD p i θ t))⁻¹*globalB p θ t =
      -((∑ i : Fin 3,liftSector4 i (sectorS p i θ t)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ) := by
  classical
  have hD (i : Fin 3) : IsUnit (sectorD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (sectorD_pos p i θ hθ t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [globalC_colBlock p i θ hθ t,globalB_rowBlock p i θ t,extend_sector_mul]
  rw [←liftSector4_neg,sectorS_eq]
  congr 1
  simp [Matrix.neg_mul]

noncomputable def sectorTerminalSum (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ := fun u v=>(if u=v then 1 else 0)+∑ i : Fin 3,terminalBlockLift i (S i) u v

lemma centralBlock_add_lifts (t : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    centralBlock t+((∑ i : Fin 3,liftSector4 i (S i)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ) =
    Matrix.fromBlocks (sectorTerminalSum S)
      (Matrix.of (fun (_ : Fin 3) (_ : Unit)=>Complex.I*(t:ℂ)))
      (Matrix.of (fun (_ : Unit) (_ : Fin 3)=>Complex.I*(t:ℂ))) (1 : Matrix Unit Unit ℂ) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [centralBlock,liftSector4,Matrix.add_apply,Matrix.sum_apply]
  · change (1:Matrix (Fin 3) (Fin 3) ℂ) u v+∑ i : Fin 3,terminalBlockLift i (S i) u v =
      (sectorTerminalSum S) u v
    simp [sectorTerminalSum,Matrix.one_apply]
  all_goals rfl

lemma centralBlock_det_eliminate (t : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    (centralBlock t+((∑ i : Fin 3,liftSector4 i (S i)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ)).det=(gluedCore (t^2) S).det := by
  rw [centralBlock_add_lifts]
  rw [Matrix.det_fromBlocks_one₂₂]
  congr 1
  ext u v
  simp [sectorTerminalSum,gluedCore,Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_unique]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Genuine full physical determinant, indexed by all original vertices,
    decomposed into the three internal determinants and the three-terminal
    Hermitian Schur core. -/
theorem full_physical_det_factorization {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (hg : ∀ v,θ (a,b,s) v=0) (t : ℝ) :
    (physicalShift H θ (Subtype.val : verts H→Vertex) t).det =
      (∏ i : Fin 3,(sectorD p i θ t).det)*(gluedCore (t^2) (fun i=>sectorS p i θ t)).det := by
  classical
  have hg' : (physicalShift H θ (Subtype.val : verts H→Vertex) t).submatrix
      (globalSectorEquiv p) (globalSectorEquiv p)=globalShift p θ t := by
    ext u v
    have hh : (globalSectorEquiv p u).val=globalPhysicalEmbedding p u := rfl
    have hh' : (globalSectorEquiv p v).val=globalPhysicalEmbedding p v := rfl
    simp [Matrix.submatrix_apply,physicalShift,physicalAdj,globalShift,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,hh,hh', (globalSectorEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (globalSectorEquiv p),hg',
    globalShift_fromBlocks p θ hθ hg t]
  have hD (i : Fin 3) : IsUnit (sectorD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (sectorD_pos p i θ hθ t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),
    det_dependent_block_diagonal,globalSchur_sum p θ hθ t,sub_neg_eq_add,centralBlock_det_eliminate]

/-- Every physical benzenoid with exactly one triply incident lattice vertex
    satisfies the shifted determinant comparison for all nonnegative shifts. -/
theorem actual_one_interior_det_compare {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) (ht : 0≤t) :
    ‖(physicalShift H θ (Subtype.val : verts H→Vertex) t).det‖ ≤
      ‖(physicalShift H (fun _ _=>0) (Subtype.val : verts H→Vertex) t).det‖ := by
  classical
  let ψ := zeroSpokePhase θ (a,b,s)
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hψ := zeroSpokePhase_antisymm θ (a,b,s) hθ
  have hψg : ∀ v,ψ (a,b,s) v=0 := fun v=>zeroSpokePhase_spoke θ (a,b,s) v hθ
  have hθ₀ : ∀ u v,θ₀ v u = -θ₀ u v := by simp [θ₀]
  have hθ₀g : ∀ v,θ₀ (a,b,s) v=0 := by simp [θ₀]
  have hpos (φ : Vertex → Vertex → ℝ) (hφ : ∀ u v,φ v u = -φ u v) :
      0<(physicalShift H φ (Subtype.val : verts H→Vertex) t).det :=
    bipartite_det_positive (physicalAdj H φ Subtype.val) (fun u : verts H=>u.val.2.2) s
      (physicalAdj_hermitian H φ hφ Subtype.val) (physicalAdj_same_color H φ Subtype.val) t
  rw [←physicalShift_gauge_det H θ (a,b,s) Subtype.val t]
  change ‖(physicalShift H ψ Subtype.val t).det‖≤‖(physicalShift H θ₀ Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ).le,complex_norm_eq_re_of_nonneg _ (hpos θ₀ hθ₀).le,
    full_physical_det_factorization p ψ hψ hψg t,
    full_physical_det_factorization p θ₀ hθ₀ hθ₀g t]
  have hprod (φ : Vertex → Vertex → ℝ) (hφ : ∀ u v,φ v u = -φ u v) :
      ∏ i : Fin 3,(sectorD p i φ t).det = ((∏ i : Fin 3,(sectorD p i φ t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact real_of_complex_nonneg _ (sectorD_pos p i φ hφ t).le
  rw [hprod ψ hψ,hprod θ₀ hθ₀]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply glued_core_comparison (t^2) _ _ _ _ (sq_nonneg t)
  · intro i; exact (sectorS_psd_valid p i ψ hψ t).1
  · intro i; exact (sectorS_psd_valid p i θ₀ hθ₀ t).1
  · intro i; exact (sectorS_psd_valid p i ψ hψ t).2
  · intro i; exact (sectorS_psd_valid p i θ₀ hθ₀ t).2
  · intro i; exact sector_zero_sign hB huniq p i t ht
  · intro i; exact sector_invariants_compare hB huniq p i ψ hψ t ht


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

noncomputable def pairTerminalSum (S : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ := 1+∑ i,pairTerminalLift i (S i)

theorem pairGlobalSchur_sum {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    pairGlobalC p θ t*(Matrix.blockDiagonal' (fun i=>pairD p i θ t))⁻¹*pairGlobalB p θ t =
      -((∑ i : Fin 4,pairLiftSector i (pairS p i θ t)) : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ) := by
  classical
  have hD (i : Fin 4) : IsUnit (pairD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (pairD_pos p i θ hθ t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pairGlobalC_colBlock p i θ hθ t,pairGlobalB_rowBlock p i θ t,pairExtend_sector_mul]
  rw [←pairLiftSector_neg,pairS_eq]
  congr 1
  simp [Matrix.neg_mul]

lemma pairCentralBlock_add_lifts (t : ℝ) (S : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    pairCentralBlock t+((∑ i : Fin 4,pairLiftSector i (S i)) : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ) =
    Matrix.fromBlocks (pairTerminalSum S) (centerTerminalB t) (centerTerminalC t) (centerPairMatrix t) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [pairCentralBlock,pairLiftSector,pairTerminalSum,Matrix.add_apply,Matrix.sum_apply]

lemma pairCentralBlock_eliminate (t : ℝ) (S : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    (pairCentralBlock t+((∑ i : Fin 4,pairLiftSector i (S i)) : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ)).det =
      ((1+t^2:ℝ):ℂ)*(pairTerminalSum S+centralContribution t).det := by
  rw [pairCentralBlock_add_lifts,centerPair_eliminate]

/-- Every original physical vertex and physical edge enters exactly its
four-sector internal determinant or the exact central two-vertex Schur
factorization. The five central spokes have been gauge normalized. -/
theorem pair_full_physical_det_factorization {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v)
    (hgC : θ (pairCenter a b o 0) (pairCenter a b o 1)=0)
    (hgP : ∀ k,θ (pairCenter a b o (pairPortCenterIndex k)) (pairPort a b o k)=0)
    (t : ℝ) :
    (physicalShift H θ (Subtype.val : verts H→Vertex) t).det =
      (∏ i : Fin 4,(pairD p i θ t).det)*((1+t^2:ℝ):ℂ)*
        (pairTerminalSum (fun i=>pairS p i θ t)+centralContribution t).det := by
  classical
  have hg' : (physicalShift H θ (Subtype.val : verts H→Vertex) t).submatrix
      (pairGlobalEquiv p) (pairGlobalEquiv p)=pairGlobalShift p θ t := by
    ext u v
    have hh : (pairGlobalEquiv p u).val=pairGlobalPhysicalVertex p u := rfl
    have hh' : (pairGlobalEquiv p v).val=pairGlobalPhysicalVertex p v := rfl
    simp [Matrix.submatrix_apply,physicalShift,physicalAdj,pairGlobalShift,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,hh,hh', (pairGlobalEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (pairGlobalEquiv p),hg',
    pairGlobalShift_fromBlocks p θ hθ hgC hgP t]
  have hD (i : Fin 4) : IsUnit (pairD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (pairD_pos p i θ hθ t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),
    det_dependent_block_diagonal,pairGlobalSchur_sum p θ hθ t,sub_neg_eq_add,pairCentralBlock_eliminate]
  ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidTwoAdjacent

lemma phase_star (u : ℝ) : star (phase u) = phase (-u) := by
  apply Complex.ext
  · simp only [Complex.star_def,Complex.conj_re,phase_re,Real.cos_neg]
  · simp only [Complex.star_def,Complex.conj_im,phase_im,Real.sin_neg]

lemma same_phase_exists (z : ℂ) : ∃ φ : ℝ,z=-(‖z‖:ℂ)*phase φ := by
  refine ⟨Complex.arg (-z),?_⟩
  have H := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg] at H
  change (‖z‖:ℂ)*phase (Complex.arg (-z))= -z at H
  linear_combination H

lemma cross_phase_exists (z : ℂ) : ∃ φ : ℝ,z= -Complex.I*(‖z‖:ℂ)*phase φ := by
  refine ⟨Complex.arg (Complex.I*z),?_⟩
  have H := Complex.norm_mul_exp_arg_mul_I (Complex.I*z)
  rw [norm_mul,Complex.norm_I,one_mul] at H
  change (‖z‖:ℂ)*phase (Complex.arg (Complex.I*z))=Complex.I*z at H
  calc
    _ = -Complex.I*(Complex.I*z) := by rw [←mul_assoc,neg_mul,←pow_two,Complex.I_sq]; ring
    _ = -Complex.I*((‖z‖:ℂ)*phase (Complex.arg (Complex.I*z))) :=
      congrArg (fun q : ℂ => -Complex.I*q) H.symm
    _ = _ := by ring

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

def SameShape (S : Matrix (Fin 2) (Fin 2) ℂ) (d : SectorData) (φ : ℝ) : Prop :=
  S 0 0=(d.α:ℂ) ∧ S 1 1=(d.β:ℂ) ∧
  S 0 1=-(d.b:ℂ)*phase φ ∧ S 1 0=-(d.b:ℂ)*phase (-φ)

def CrossShape (S : Matrix (Fin 2) (Fin 2) ℂ) (d : SectorData) (φ : ℝ) : Prop :=
  S 0 0=(d.α:ℂ) ∧ S 1 1=(d.β:ℂ) ∧
  S 0 1= -Complex.I*(d.b:ℂ)*phase φ ∧ S 1 0= -Complex.I*(d.b:ℂ)*phase (-φ)

lemma same_shape_exists (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef) :
    ∃ φ, SameShape S (dataOf D S) φ := by
  obtain ⟨φ,hφ⟩ := same_phase_exists (S 0 1)
  refine ⟨φ,real_of_complex_nonneg _ (hS.diag_nonneg (i:=0)),
    real_of_complex_nonneg _ (hS.diag_nonneg (i:=1)),hφ,?_⟩
  change S 1 0= -(‖S 0 1‖:ℂ)*phase (-φ)
  calc
    _ = star (S 0 1) := (hS.isHermitian.apply 1 0).symm
    _ = star (-(‖S 0 1‖:ℂ)*phase φ) := congrArg star hφ
    _ = _ := by
      rw [star_mul,star_neg,phase_star]
      simp only [Complex.star_def,Complex.conj_ofReal]
      ring


lemma same_shape_zero (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef)
    (hzero : S 0 1≤0) : SameShape S (dataOf D S) 0 := by
  have H := neg_nonneg.mpr hzero
  have H0 : -S 0 1=(‖S 0 1‖:ℂ) := by
    rw [real_of_complex_nonneg _ H,←complex_norm_eq_re_of_nonneg _ H,norm_neg]
  have hφ : S 0 1= -(‖S 0 1‖:ℂ) := by linear_combination -H0
  refine ⟨real_of_complex_nonneg _ (hS.diag_nonneg (i:=0)),
    real_of_complex_nonneg _ (hS.diag_nonneg (i:=1)),?_,?_⟩
  · simpa [dataOf,phase_zero] using hφ
  · rw [← hS.isHermitian.apply 1 0,hφ,star_neg]
    simp [dataOf,phase_zero,Complex.star_def,Complex.conj_ofReal]

lemma cross_shape_exists (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hskew : star (S 1 0)= -S 0 1) :
    ∃ φ, CrossShape S (dataOf D S) φ := by
  obtain ⟨φ,hφ⟩ := cross_phase_exists (S 0 1)
  refine ⟨φ,real_of_complex_nonneg _ (hdiag 0),
    real_of_complex_nonneg _ (hdiag 1),hφ,?_⟩
  change S 1 0= -Complex.I*(‖S 0 1‖:ℂ)*phase (-φ)
  calc
    _ = star (star (S 1 0)) := by simp
    _ = star (-S 0 1) := congrArg star hskew
    _ = star (-(-Complex.I*(‖S 0 1‖:ℂ)*phase φ)) := congrArg (fun q : ℂ=> star (-q)) hφ
    _ = _ := by
      rw [star_neg,star_mul,star_mul,star_neg,phase_star]
      simp only [Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
      ring


lemma cross_shape_zero (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hskew : star (S 1 0)= -S 0 1)
    (hzero : ∃ f : ℝ,0≤f ∧ S 0 1= -Complex.I*(f:ℂ)) :
    CrossShape S (dataOf D S) 0 := by
  obtain ⟨f,hf,he⟩ := hzero
  have hn : ‖S 0 1‖=f := by
    rw [he,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hf]
  refine ⟨real_of_complex_nonneg _ (hdiag 0),
    real_of_complex_nonneg _ (hdiag 1),?_,?_⟩
  · simpa [dataOf,phase_zero,hn] using he
  · change S 1 0 = -Complex.I*(‖S 0 1‖:ℂ)*phase (-0)
    calc
      _ = star (star (S 1 0)) := by simp
      _ = star (-S 0 1) := congrArg star hskew
      _ = star (-(-Complex.I*(f:ℂ))) := congrArg (fun q : ℂ=>star (-q)) he
      _ = _ := by
        rw [hn,neg_zero,phase_zero,star_neg,star_mul,star_neg]
        simp only [Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
        ring


end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- The actual physical Schur matrix after eliminating both centers is the
exact four-terminal matrix used by the kernel-checked scalar comparison. -/
theorem pair_core_representation (t : ℝ) (S : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (s e f g : SectorData) (φ ψ η ξ : ℝ)
    (hs : SameShape (S 0) s φ) (he : SameShape (S 1) e ψ)
    (hf : CrossShape (S 2) f η) (hg : CrossShape (S 3) g ξ) :
    pairTerminalSum S+centralContribution t =
      adjacentCore (centerA (t^2)) (t*centerA (t^2)) s e f g φ ψ η ξ := by
  obtain ⟨hs0,hs1,hs01,hs10⟩ := hs
  obtain ⟨he0,he1,he01,he10⟩ := he
  obtain ⟨hf0,hf1,hf01,hf10⟩ := hf
  obtain ⟨hg0,hg1,hg01,hg10⟩ := hg
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairTerminalSum,pairTerminalLift,pairEnds,centralContribution,pairPortCenterIndex,
      adjacentCore,coreMatrix,Matrix.add_apply,Matrix.sum_apply,Fin.sum_univ_four,Matrix.one_apply,
      hs0,hs1,hs01,hs10,he0,he1,he01,he10,hf0,hf1,hf01,hf10,hg0,hg1,hg01,hg10] <;> push_cast <;> ring

lemma pair_center_scalar_rel (t : ℝ) :
    centerA (t^2)^2+(t*centerA (t^2))^2=centerA (t^2)*t^2 := by
  unfold centerA
  field_simp [show 1+t^2≠0 by positivity]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def pairGauge (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ) :
    Vertex → Vertex → ℝ := fun u v=>θ u v-g u+g v

lemma pairGauge_antisymm (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) : ∀ u v,pairGauge θ g v u= -pairGauge θ g u v := by
  intro u v
  unfold pairGauge
  rw [hθ]
  ring

lemma pairGauge_phase (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ) (u v : Vertex) :
    phaseZ (pairGauge θ g) u v =
      (Complex.exp (Complex.I*(g u:ℂ)))⁻¹ * phaseZ θ u v * Complex.exp (Complex.I*(g v:ℂ)) := by
  unfold pairGauge phaseZ
  push_cast
  rw [show Complex.I*((θ u v:ℂ)-(g u:ℂ)+(g v:ℂ)) =
    -(Complex.I*(g u:ℂ))+Complex.I*(θ u v:ℂ)+Complex.I*(g v:ℂ) by ring,
    Complex.exp_add,Complex.exp_add,Complex.exp_neg]

theorem pairGauge_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ) (f : ι → Vertex) (t : ℝ) :
    (physicalShift H (pairGauge θ g) f t).det=(physicalShift H θ f t).det := by
  classical
  let d : ι → ℂ := fun i=>Complex.exp (Complex.I*(g (f i):ℂ))
  have hd (i : ι) : d i≠0 := Complex.exp_ne_zero _
  have he : physicalShift H (pairGauge θ g) f t =
      Matrix.diagonal (fun i=>(d i)⁻¹)*physicalShift H θ f t*Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases h : i=j
    · subst j
      simp [physicalShift,physicalAdj,IsEdge,Matrix.one_apply,Matrix.add_apply,
        Matrix.smul_apply,hd]
    · by_cases hr : IsEdge H (f i) (f j)
      · simp [physicalShift,physicalAdj,Matrix.one_apply,Matrix.add_apply,
          Matrix.smul_apply,h,hr,pairGauge_phase,d]
        ring
      · simp [physicalShift,physicalAdj,Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply,h,hr]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [show (∏ i,(d i)⁻¹)*(physicalShift H θ f t).det*(∏ i,d i)=
      (∏ i,(d i)⁻¹)*(∏ i,d i)*(physicalShift H θ f t).det by ring,
    ←Finset.prod_mul_distrib]
  simp [hd]

/-- Normalize the original five physical center/terminal spokes, which
form a tree. No noncentral phase is assumed or altered outside a gauge. -/
noncomputable def pairTreePotential (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ) (w : Vertex) : ℝ :=
  if w∈({pairCenter a b o 1,pairPort a b o 2,pairPort a b o 3}:Finset Vertex)
  then -θ (pairCenter a b o 0) (pairCenter a b o 1)-θ (pairCenter a b o 1) w
  else -θ (pairCenter a b o 0) w

noncomputable def pairTreePhase (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ) :=
  pairGauge θ (pairTreePotential a b o θ)

lemma pairTreePotential_centers (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) :
    pairTreePotential a b o θ (pairCenter a b o 0)=0 ∧
    pairTreePotential a b o θ (pairCenter a b o 1)= -θ (pairCenter a b o 0) (pairCenter a b o 1) := by
  have H (j : Fin 2) : θ (pairCenter a b o j) (pairCenter a b o j)=0 := by
    linarith only [hθ (pairCenter a b o j) (pairCenter a b o j)]
  have he (k l : Fin 4 ⊕ Fin 2) (h : k≠l) : pairGlobalVertex a b o k≠pairGlobalVertex a b o l :=
    (pairGlobalVertex_injective a b o).ne h
  have hn1 : pairCenter a b o 0≠pairCenter a b o 1 := he (.inr 0) (.inr 1) (by decide)
  have hn2 : pairCenter a b o 0≠pairPort a b o 2 := he (.inr 0) (.inl 2) (by decide)
  have hn3 : pairCenter a b o 0≠pairPort a b o 3 := he (.inr 0) (.inl 3) (by decide)
  simp [pairTreePotential,hn1,hn2,hn3,H]

lemma pairTreePotential_ports (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ) (k : Fin 4) :
    pairTreePotential a b o θ (pairPort a b o k) =
      if k.val<2 then -θ (pairCenter a b o 0) (pairPort a b o k)
      else -θ (pairCenter a b o 0) (pairCenter a b o 1)-θ (pairCenter a b o 1) (pairPort a b o k) := by
  have hc : pairPort a b o k≠pairCenter a b o 1 :=
    (pairGlobalVertex_injective a b o).ne (show (Sum.inl k : Fin 4⊕Fin 2)≠Sum.inr 1 by simp)
  have hp (j : Fin 4) : pairPort a b o k=pairPort a b o j ↔ k=j := by
    constructor
    · intro h
      exact Sum.inl.inj ((pairGlobalVertex_injective a b o) h)
    · rintro rfl; rfl
  unfold pairTreePotential
  simp only [Finset.mem_insert,Finset.mem_singleton,hc,false_or,hp]
  fin_cases k <;> simp

theorem pairTreePhase_zero (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) :
    pairTreePhase a b o θ (pairCenter a b o 0) (pairCenter a b o 1)=0 ∧
    ∀ k : Fin 4, pairTreePhase a b o θ (pairCenter a b o (pairPortCenterIndex k))
      (pairPort a b o k)=0 := by
  obtain ⟨h0,h1⟩ := pairTreePotential_centers a b o θ hθ
  constructor
  · simp [pairTreePhase,pairGauge,h0,h1]
  · intro k
    unfold pairTreePhase pairGauge
    rw [pairTreePotential_ports]
    fin_cases k <;> simp [pairPortCenterIndex,h0,h1] <;> ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidTwoAdjacent

/-- Exact elementary sum-of-squares proof of nonnegative aligned block
determinant, avoiding matrix elimination or any square-root pivot. -/
theorem alignedDet_nonneg (p q U V c d1 d2 d3 d4 : ℝ)
    (hd1 : 0<d1) (hd3 : 0<d3)
    (hP : 0≤d1*d2-p^2) (hQ : 0≤d3*d4-q^2) :
    0≤alignedDet p q U V c d1 d2 d3 d4 := by
  let T := d2*d4*U^2+d1*d3*V^2+(d2*d3+d1*d4)*c^2 -
      2*p*c*(d4*U+d3*V)-2*q*c*(d2*U+d1*V)+2*p*q*(U*V+c^2)
  have he : d1*d3*T =
      (d1*d3*V-d3*p*c-d1*q*c+p*q*U)^2 +
      (d1*d2-p^2)*(d3*c-q*U)^2 +
      (d3*d4-q^2)*(d1*c-p*U)^2 +
      (d1*d2-p^2)*(d3*d4-q^2)*U^2 := by unfold T; ring
  have H : 0≤d1*d3*T := by rw [he]; positivity
  have hT : 0≤T := nonneg_of_mul_nonneg_right H (mul_pos hd1 hd3)
  have H' := add_nonneg (add_nonneg (mul_nonneg hP hQ) hT) (sq_nonneg (U*V-c^2))
  unfold alignedDet T at *
  linarith only [H']

lemma pair_block_det_positive (a u v b F G : ℝ)
    (ha : 0≤a) (hu : 0≤u) (hv : 0≤v) (hb : 0≤b)
    (hF : 0≤F) (hG : 0≤G) (hC : b^2≤u*v) :
    0<(1+a+u+F)*(1+a+v+G)-(a-b)^2 := by
  have h₁ := mul_nonneg hu hG
  have h₂ := mul_nonneg hv hF
  have h₃ := mul_nonneg hF hG
  have h₄ := mul_nonneg (by linarith : 0≤1+a) (show 0≤u+v+F+G by positivity)
  have h₅ := mul_nonneg ha hb
  nlinarith only [h₁,h₂,h₃,h₄,h₅,hC,ha]

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent

theorem aligned_cofactor_nonneg (d1 d3 d4 q U c : ℝ)
    (hd1 : 0≤d1) (hd3 : 0<d3) (hd : 0≤d3*d4-q^2) :
    0≤d1*(d3*d4-q^2)+U^2*d3-2*U*c*q+c^2*d4 := by
  have H := add_nonneg (sq_nonneg (U*d3-c*q))
    (mul_nonneg (sq_nonneg c) hd)
  have he : (U*d3-c*q)^2+c^2*(d3*d4-q^2) =
      d3*(U^2*d3-2*U*c*q+c^2*d4) := by ring
  rw [he] at H
  have H' := nonneg_of_mul_nonneg_right H hd3
  linarith only [H',mul_nonneg hd1 hd]

/-- Same-colour off-diagonal coefficient: the exact diagonal singleton
bound pays the only negative cross interaction. -/
theorem aligned_same_coefficient_nonneg (a e c f g d3 d4 : ℝ)
    (ha : 0≤a) (ha1 : a≤1) (he : 0≤e)
    (hc : 0≤c) (hf : 0≤f) (hg : 0≤g)
    (hd3 : a≤d3) (hd4 : a≤d4)
    (hbudget : 2*f*g≤a*(d3*d4-e^2-a^2)+c^2*(d3+d4-2*a)) :
    0≤a*(d3*d4-(a-e)^2)+c*((c+f)*d4+(c+g)*d3)-
      (a-e)*((c+f)*(c+g)+c^2) := by
  have hd3' := sub_nonneg.mpr hd3
  have hd4' := sub_nonneg.mpr hd4
  have hfg := mul_nonneg hf hg
  have H := mul_le_mul_of_nonneg_right ha1 hfg
  have h₁ : 0≤a*(d3*d4-e^2-a^2)+c^2*(d3+d4-2*a)-a*f*g := by
    linarith only [hbudget,H,hfg]
  have h₂ : 0≤c*f*(d4-a) := by positivity
  have h₃ : 0≤c*g*(d3-a) := by positivity
  have h₄ : 0≤e*(2*a^2+2*c^2+c*(f+g)+f*g) := by positivity
  linarith only [h₁,h₂,h₃,h₄]

theorem aligned_cross_coefficient_nonneg (x a b e c g d2 d4 : ℝ)
    (ha : 0≤a) (hb : 0≤b) (he : 0≤e)
    (hbe : b+e≤x) (hc : 0≤c) (hg : 0≤g)
    (hd2 : a≤d2) (hd4 : a≤d4) (hcc : a^2+c^2=a*x) :
    0≤c*(d2*d4+(c+g)^2)-(c+g)*c^2+(c+g)*(a-b)*(a-e)-
      c*d2*(a-e)-c*d4*(a-b) := by
  have h1 : 0≤d2-(a-b) := by linarith
  have h2 : 0≤d4-(a-e) := by linarith
  have h3 : 0≤x-b-e := by linarith
  have H : 0≤c*((d2-(a-b))*(d4-(a-e))+g^2)+g*(a*(x-b-e)+b*e) := by positivity
  calc
    0 ≤ c*((d2-(a-b))*(d4-(a-e))+g^2)+g*(a*(x-b-e)+b*e) := H
    _ = _ := by
      linear_combination -g*hcc

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

/-- After alignment, each same-colour sector is replaceable using only its
five physical determinant invariants, with all other sector data fixed. -/
theorem alignedScore_replace_same (x a c : ℝ) (s s' e f g : SectorData)
    (hx : 0<x) (ha : a=centerA x) (hc : 0≤c) (hcc : a^2+c^2=a*x)
    (he : e.Valid x) (hf : CrossValid x f) (hg : CrossValid x g)
    (hle : s.InvariantsLE s') :
    alignedScore a c s e f g ≤ alignedScore a c s' e f g := by
  obtain ⟨hDe,heα,heβ,heb,heh,_,_,heP⟩ := he
  obtain ⟨hDf,hfα,hfβ,hfb,hfA,hfB⟩ := hf
  obtain ⟨hDg,hgα,hgβ,hgb,hgA,hgB⟩ := hg
  obtain ⟨hD,hA,hB,hP,hC⟩ := hle
  have ha0 : 0≤a := by rw [ha]; unfold centerA; positivity
  have ha1 : a≤1 := by rw [ha]; unfold centerA; exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have haq : a*(1+x)=x := by rw [ha]; unfold centerA; field_simp [show 1+x≠0 by linarith]
  have hca : a*(1+a)+c^2=x := by linarith only [haq,hcc]
  let d1 := 1+a+f.α
  let d2 := 1+a+g.α
  let d3 := 1+a+e.α+f.β
  let d4 := 1+a+e.β+g.β
  let q := a-e.b
  let U := c+f.b
  let V := c+g.b
  have h1 : 0<d1 := by dsimp [d1]; positivity
  have h2 : 0<d2 := by dsimp [d2]; positivity
  have h3 : 0<d3 := by dsimp [d3]; positivity
  have h4 : 0<d4 := by dsimp [d4]; positivity
  have hQ : 0≤d3*d4-q^2 := (pair_block_det_positive a e.α e.β e.b f.β g.β
    ha0 heα heβ heb hfβ hgβ heP).le
  have hP0 : 0≤d1*d2-a^2 := by
    simpa [d1,d2] using (pair_block_det_positive a 0 0 0 f.α g.α
      ha0 (by norm_num) (by norm_num) (by norm_num) hfα hgα (by norm_num)).le
  let K := alignedDet a q U V c d1 d2 d3 d4
  let A := d2*(d3*d4-q^2)+V^2*d3-2*V*c*q+c^2*d4
  let B := d1*(d3*d4-q^2)+U^2*d4-2*U*c*q+c^2*d3
  let P := d3*d4-q^2
  let C := 2*(a*(d3*d4-q^2)+c*(U*d4+V*d3)-q*(U*V+c^2))
  have hK : 0≤K := alignedDet_nonneg _ _ _ _ _ _ _ _ _ h1 h3 hP0 hQ
  have hA0 : 0≤A := aligned_cofactor_nonneg _ _ _ _ _ _ h2.le h3 hQ
  have hB0 : 0≤B := by
    dsimp [B]
    have H := aligned_cofactor_nonneg d1 d4 d3 q U c h1.le h4 (by simpa [mul_comm] using hQ)
    linarith only [H]
  have hC0 : 0≤C := by
    unfold C d3 d4 q U V
    apply mul_nonneg (by norm_num)
    exact aligned_same_coefficient_nonneg a e.b c f.b g.b _ _
      ha0 ha1 heb hc hfb hgb (by linarith) (by linarith)
      (singleton_coefficient_bound x a c e.b e.α e.β f.β g.β f.b g.b
        hx ha0 hca heα heβ hfβ hgβ heP hfB hgB)
  have form (r : SectorData) : alignedScore a c r e f g =
      (e.D*f.D*g.D)*(K*r.D+A*(r.D*r.α)+B*(r.D*r.β)+
        P*(r.D*(r.α*r.β-r.b^2))+C*(r.D*r.b)) := by
    unfold alignedScore
    have H := aligned_same_update a q U V c d1 d2 d3 d4 r.α r.β r.b
    unfold d1 d2 d3 d4 q U V at H
    rw [show 1+a+r.α+f.α=1+a+f.α+r.α by ring,
      show 1+a+r.β+g.α=1+a+g.α+r.β by ring,H]
    unfold K A B P C d1 d2 d3 d4 q U V
    ring
  rw [form,form]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hD hK) (mul_le_mul_of_nonneg_left hA hA0))
    (mul_le_mul_of_nonneg_left hB hB0)) (mul_le_mul_of_nonneg_left hP hQ))
    (mul_le_mul_of_nonneg_left hC hC0)

/-- Same for an opposite-colour sector: the signed principal minor
invariant is now D*(αβ+b²), with the plus sign forced by the exact block. -/
theorem alignedScore_replace_cross (x a c : ℝ) (s e f f' g : SectorData)
    (hx : 0<x) (ha : a=centerA x) (hc : 0≤c) (hcc : a^2+c^2=a*x)
    (hs : s.Valid x) (he : e.Valid x) (hg : CrossValid x g)
    (hle : CrossInvLE f f') :
    alignedScore a c s e f g ≤ alignedScore a c s e f' g := by
  obtain ⟨hDs,hsα,hsβ,hsb,hsh,_,_,hsP⟩ := hs
  obtain ⟨hDe,heα,heβ,heb,heh,_,_,heP⟩ := he
  obtain ⟨hDg,hgα,hgβ,hgb,hgA,hgB⟩ := hg
  obtain ⟨hD,hA,hB,hP,hC⟩ := hle
  have ha0 : 0≤a := by rw [ha]; unfold centerA; positivity
  let d1 := 1+a+s.α
  let d2 := 1+a+s.β+g.α
  let d3 := 1+a+e.α
  let d4 := 1+a+e.β+g.β
  let p := a-s.b
  let q := a-e.b
  let V := c+g.b
  have h1 : 0<d1 := by dsimp [d1]; positivity
  have h2 : 0<d2 := by dsimp [d2]; positivity
  have h3 : 0<d3 := by dsimp [d3]; positivity
  have h4 : 0<d4 := by dsimp [d4]; positivity
  have hP0 : 0≤d1*d2-p^2 := by
    simpa [d1,d2,p] using (pair_block_det_positive a s.α s.β s.b 0 g.α
      ha0 hsα hsβ hsb (by norm_num) hgα hsP).le
  have hQ : 0≤d3*d4-q^2 := by
    simpa [d3,d4,q] using (pair_block_det_positive a e.α e.β e.b 0 g.β
      ha0 heα heβ heb (by norm_num) hgβ heP).le
  let K := alignedDet p q c V c d1 d2 d3 d4
  let A := d2*(d3*d4-q^2)+V^2*d3-2*V*c*q+c^2*d4
  let B := d4*(d1*d2-p^2)+V^2*d1-2*V*c*p+c^2*d2
  let P := d2*d4+V^2
  let C := 2*(c*(d2*d4+V^2)-V*c^2+V*p*q-c*d2*q-c*d4*p)
  have hK : 0≤K := alignedDet_nonneg _ _ _ _ _ _ _ _ _ h1 h3 hP0 hQ
  have hA0 : 0≤A := aligned_cofactor_nonneg _ _ _ _ _ _ h2.le h3 hQ
  have hB0 : 0≤B := aligned_cofactor_nonneg _ _ _ _ _ _ h4.le h1 hP0
  have hP1 : 0≤P := by unfold P; positivity
  have hC0 : 0≤C := by
    unfold C d2 d4 p q V
    apply mul_nonneg (by norm_num)
    exact aligned_cross_coefficient_nonneg x a s.b e.b c g.b _ _
      ha0 hsb heb (by linarith) hc hgb (by linarith) (by linarith) hcc
  have form (r : SectorData) : alignedScore a c s e r g =
      (s.D*e.D*g.D)*(K*r.D+A*(r.D*r.α)+B*(r.D*r.β)+
        P*(r.D*(r.α*r.β+r.b^2))+C*(r.D*r.b)) := by
    unfold alignedScore
    have H := aligned_cross_update p q c V c d1 d2 d3 d4 r.α r.β r.b
    unfold d1 d2 d3 d4 p q V at H
    rw [H]
    unfold K A B P C d1 d2 d3 d4 p q V
    ring
  rw [form,form]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hD hK) (mul_le_mul_of_nonneg_left hA hA0))
    (mul_le_mul_of_nonneg_left hB hB0)) (mul_le_mul_of_nonneg_left hP hP1))
    (mul_le_mul_of_nonneg_left hC hC0)

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

def flipSector (s : SectorData) : SectorData := ⟨s.D,s.β,s.α,s.b⟩

lemma flip_same_valid (x : ℝ) (s : SectorData) (h : s.Valid x) : (flipSector s).Valid x := by
  obtain ⟨hD,hA,hB,hb,hh,hAA,hBB,hP⟩ := h
  exact ⟨hD,hB,hA,hb,hh,hBB,hAA,by simpa [flipSector,mul_comm] using hP⟩

lemma flip_cross_valid (x : ℝ) (s : SectorData) (h : CrossValid x s) : CrossValid x (flipSector s) :=
  ⟨h.1,h.2.2.1,h.2.1,h.2.2.2.1,h.2.2.2.2.2,h.2.2.2.2.1⟩

lemma flip_same_inv (s t : SectorData) (h : s.InvariantsLE t) : (flipSector s).InvariantsLE (flipSector t) := by
  obtain ⟨hD,hA,hB,hP,hC⟩ := h
  exact ⟨hD,hB,hA,by simpa [flipSector,mul_comm] using hP,hC⟩

lemma flip_cross_inv (s t : SectorData) (h : CrossInvLE s t) : CrossInvLE (flipSector s) (flipSector t) := by
  obtain ⟨hD,hA,hB,hP,hC⟩ := h
  exact ⟨hD,hB,hA,by simpa [flipSector,mul_comm] using hP,hC⟩

lemma alignedScore_swap_groups (a c : ℝ) (s e f g : SectorData) :
    alignedScore a c s e f g = alignedScore a c e s (flipSector f) (flipSector g) := by
  simp [alignedScore,alignedDet,flipSector]
  ring

lemma alignedScore_swap_columns (a c : ℝ) (s e f g : SectorData) :
    alignedScore a c s e f g = alignedScore a c (flipSector s) (flipSector e) g f := by
  simp [alignedScore,alignedDet,flipSector]
  ring

theorem alignedScore_replace_second_same (x a c : ℝ) (s e e' f g : SectorData)
    (hx : 0<x) (ha : a=centerA x) (hc : 0≤c) (hcc : a^2+c^2=a*x)
    (hs : s.Valid x) (hf : CrossValid x f) (hg : CrossValid x g)
    (h : e.InvariantsLE e') :
    alignedScore a c s e f g ≤ alignedScore a c s e' f g := by
  rw [alignedScore_swap_groups a c s e f g,alignedScore_swap_groups a c s e' f g]
  exact alignedScore_replace_same x a c e e' s (flipSector f) (flipSector g)
    hx ha hc hcc hs (flip_cross_valid _ _ hf) (flip_cross_valid _ _ hg) h

theorem alignedScore_replace_second_cross (x a c : ℝ) (s e f g g' : SectorData)
    (hx : 0<x) (ha : a=centerA x) (hc : 0≤c) (hcc : a^2+c^2=a*x)
    (hs : s.Valid x) (he : e.Valid x) (hf : CrossValid x f)
    (h : CrossInvLE g g') :
    alignedScore a c s e f g ≤ alignedScore a c s e f g' := by
  rw [alignedScore_swap_columns a c s e f g,alignedScore_swap_columns a c s e f g']
  exact alignedScore_replace_cross x a c (flipSector s) (flipSector e) g g' f
    hx ha hc hcc (flip_same_valid _ _ hs) (flip_same_valid _ _ he) hf h

/-- Entire four-sector scalar determinant comparison with arbitrary phases
and all five exact invariants for every physical same/cross sector. -/
theorem four_sector_invariant_comparison (x a c : ℝ) (s s' e e' f f' g g' : SectorData)
    (φ ψ η ξ : ℝ) (hx : 0<x) (ha : a=centerA x) (hc : 0≤c) (hcc : a^2+c^2=a*x)
    (hs : s.Valid x) (hs' : s'.Valid x) (he : e.Valid x) (he' : e'.Valid x)
    (hf : CrossValid x f) (hf' : CrossValid x f') (hg : CrossValid x g) (hg' : CrossValid x g')
    (hss : s.InvariantsLE s') (hee : e.InvariantsLE e')
    (hff : CrossInvLE f f') (hgg : CrossInvLE g g') :
    adjacentScore a c s e f g φ ψ η ξ ≤ adjacentScore a c s' e' f' g' 0 0 0 0 := by
  rw [alignedScore_eq]
  calc
    _ ≤ alignedScore a c s e f g := adjacentScore_align x a c s e f g φ ψ η ξ hx ha hc hcc hs he hf hg
    _ ≤ alignedScore a c s' e f g := alignedScore_replace_same x a c s s' e f g hx ha hc hcc he hf hg hss
    _ ≤ alignedScore a c s' e' f g := alignedScore_replace_second_same x a c s' e e' f g hx ha hc hcc hs' hf hg hee
    _ ≤ alignedScore a c s' e' f' g := alignedScore_replace_cross x a c s' e' f f' g hx ha hc hcc hs' he' hg hff
    _ ≤ alignedScore a c s' e' f' g' := alignedScore_replace_second_cross x a c s' e' f' g g' hx ha hc hcc hs' he' hf' hgg

end Astra2.BenzenoidTwoAdjacent

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder BigOperators
open Matrix

/-- Entire shifted determinant comparison for the original physical
arbitrary-size two-adjacent-interior benzenoid. -/
theorem actual_two_adjacent_det_compare {H : Finset Cell} {a b : ℤ} {o : Fin 3}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (p : SectorPartitionGeneral (pairRoot a b o) H)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) (ht : 0<t) :
    ‖(physicalShift H θ (Subtype.val : verts H→Vertex) t).det‖ ≤
      ‖(physicalShift H (fun _ _=>0) (Subtype.val : verts H→Vertex) t).det‖ := by
  classical
  let ψ := pairTreePhase a b o θ
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hψ := pairGauge_antisymm θ (pairTreePotential a b o θ) hθ
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  obtain ⟨hgC,hgP⟩ := pairTreePhase_zero a b o θ hθ
  have hp (φ : Vertex → Vertex → ℝ) (hφ : ∀ u v,φ v u= -φ u v) :
      0<(physicalShift H φ (Subtype.val : verts H→Vertex) t).det :=
    bipartite_det_positive (physicalAdj H φ Subtype.val) (fun u : verts H=>u.val.2.2) false
      (physicalAdj_hermitian H φ hφ Subtype.val) (physicalAdj_same_color H φ Subtype.val) t
  rw [←pairGauge_det H θ (pairTreePotential a b o θ) Subtype.val t]
  change ‖(physicalShift H ψ Subtype.val t).det‖≤‖(physicalShift H θ₀ Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hp ψ hψ).le,complex_norm_eq_re_of_nonneg _ (hp θ₀ hθ₀).le,
    pair_full_physical_det_factorization p ψ hψ hgC hgP t,
    pair_full_physical_det_factorization p θ₀ hθ₀ (by simp [θ₀]) (by simp [θ₀]) t]
  let S (i : Fin 4) := pairS p i ψ t
  let S' (i : Fin 4) := pairS p i θ₀ t
  let d (i : Fin 4) := dataOf (pairD p i ψ t).det.re (S i)
  let d' (i : Fin 4) := dataOf (pairD p i θ₀ t).det.re (S' i)
  obtain ⟨hS0,hd0⟩ := pairSameS_psd_valid p 0 (Or.inl rfl) ψ hψ t
  obtain ⟨hS1,hd1⟩ := pairSameS_psd_valid p 1 (Or.inr rfl) ψ hψ t
  obtain ⟨hS2,hskew2,hd2⟩ := pairCrossS_valid p 2 (Or.inl rfl) ψ hψ t
  obtain ⟨hS3,hskew3,hd3⟩ := pairCrossS_valid p 3 (Or.inr rfl) ψ hψ t
  obtain ⟨hS0',hd0'⟩ := pairSameS_psd_valid p 0 (Or.inl rfl) θ₀ hθ₀ t
  obtain ⟨hS1',hd1'⟩ := pairSameS_psd_valid p 1 (Or.inr rfl) θ₀ hθ₀ t
  obtain ⟨hS2',hskew2',hd2'⟩ := pairCrossS_valid p 2 (Or.inl rfl) θ₀ hθ₀ t
  obtain ⟨hS3',hskew3',hd3'⟩ := pairCrossS_valid p 3 (Or.inr rfl) θ₀ hθ₀ t
  obtain ⟨φ,hφ⟩ := same_shape_exists (pairD p 0 ψ t).det.re (S 0) hS0
  obtain ⟨χ,hχ⟩ := same_shape_exists (pairD p 1 ψ t).det.re (S 1) hS1
  obtain ⟨η,hη⟩ := cross_shape_exists (pairD p 2 ψ t).det.re (S 2) hS2 hskew2
  obtain ⟨ξ,hξ⟩ := cross_shape_exists (pairD p 3 ψ t).det.re (S 3) hS3 hskew3
  have h0' : SameShape (S' 0) (d' 0) 0 :=
    same_shape_zero _ _ hS0' (pair_actual_same_zero p 0 (Or.inl rfl) hB huniq t ht.le)
  have h1' : SameShape (S' 1) (d' 1) 0 :=
    same_shape_zero _ _ hS1' (pair_actual_same_zero p 1 (Or.inr rfl) hB huniq t ht.le)
  have h2' : CrossShape (S' 2) (d' 2) 0 :=
    cross_shape_zero _ _ hS2' hskew2' (pair_actual_cross_zero p 2 (by decide) hB huniq t ht.le)
  have h3' : CrossShape (S' 3) (d' 3) 0 :=
    cross_shape_zero _ _ hS3' hskew3' (pair_actual_cross_zero p 3 (by decide) hB huniq t ht.le)
  have hmat : pairTerminalSum S+centralContribution t =
      adjacentCore (centerA (t^2)) (t*centerA (t^2)) (d 0) (d 1) (d 2) (d 3) φ χ η ξ :=
    pair_core_representation t S _ _ _ _ φ χ η ξ hφ hχ hη hξ
  have hmat' : pairTerminalSum S'+centralContribution t =
      adjacentCore (centerA (t^2)) (t*centerA (t^2)) (d' 0) (d' 1) (d' 2) (d' 3) 0 0 0 0 :=
    pair_core_representation t S' _ _ _ _ 0 0 0 0 h0' h1' h2' h3'
  change ((∏ i : Fin 4,(pairD p i ψ t).det)*((1+t^2:ℝ):ℂ)*
      (pairTerminalSum S+centralContribution t).det).re ≤
    ((∏ i : Fin 4,(pairD p i θ₀ t).det)*((1+t^2:ℝ):ℂ)*
      (pairTerminalSum S'+centralContribution t).det).re
  rw [hmat,hmat']
  have hprod (ϕ : Vertex → Vertex → ℝ) (hϕ : ∀ u v,ϕ v u= -ϕ u v) :
      ∏ i : Fin 4,(pairD p i ϕ t).det = ((∏ i : Fin 4,(pairD p i ϕ t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact real_of_complex_nonneg _ (pairD_pos p i ϕ hϕ t).le
  rw [hprod ψ hψ,hprod θ₀ hθ₀]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.mul_im,mul_zero,add_zero]
  have hle := four_sector_invariant_comparison (t^2) (centerA (t^2)) (t*centerA (t^2))
    (d 0) (d' 0) (d 1) (d' 1) (d 2) (d' 2) (d 3) (d' 3) φ χ η ξ
    (by positivity) rfl (by unfold centerA; positivity) (pair_center_scalar_rel t)
    hd0 hd0' hd1 hd1' hd2 hd2' hd3 hd3'
    (pair_same_invariants hB huniq p 0 (Or.inl rfl) ψ hψ t ht.le)
    (pair_same_invariants hB huniq p 1 (Or.inr rfl) ψ hψ t ht.le)
    (pair_cross_invariants hB huniq p 2 (Or.inl rfl) ψ hψ t ht.le)
    (pair_cross_invariants hB huniq p 3 (Or.inr rfl) ψ hψ t ht.le)
  rw [Fin.prod_univ_four,Fin.prod_univ_four]
  calc
    _ = (1+t^2)*adjacentScore (centerA (t^2)) (t*centerA (t^2)) (d 0) (d 1) (d 2) (d 3) φ χ η ξ := by
      unfold adjacentScore
      change ((d 0).D*(d 1).D*(d 2).D*(d 3).D)*(1+t^2)*_ = _
      ring
    _ ≤ (1+t^2)*adjacentScore (centerA (t^2)) (t*centerA (t^2)) (d' 0) (d' 1) (d' 2) (d' 3) 0 0 0 0 :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by
      unfold adjacentScore
      change _ = ((d' 0).D*(d' 1).D*(d' 2).D*(d' 3).D)*(1+t^2)*_
      ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section
open Real Filter Set MeasureTheory Topology Finset
open scoped BigOperators

/- Exact public merged catacondensed source da5a685f; Coulson spectral comparison adapted with original credits, no change to mathematical statement. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxCoulson
noncomputable def primitive (a t : ℝ) : ℝ :=
  t * Real.log (1 + (a/t)^2) + 2*a*Real.arctan (t/a)

lemma primitive_zero : primitive 0 = fun _ => 0 := by
  funext t
  simp [primitive]

lemma deriv_primitive (a t : ℝ) (ht : 0 < t) (ha : 0 ≤ a) :
    HasDerivAt (primitive a) (Real.log (1 + (a/t)^2)) t := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simpa using (hasDerivAt_const t (0 : ℝ))
  have ha0 : a ≠ 0 := h
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hpos : 0 < 1+(a/t)^2 := by positivity
  have hdiv := (hasDerivAt_const t a).div (hasDerivAt_id t) ht0
  have hlog := ((hasDerivAt_const t (1:ℝ)).add (hdiv.pow 2)).log (ne_of_gt hpos)
  have har := (Real.hasDerivAt_arctan (t/a)).comp t ((hasDerivAt_id t).div_const a)
  have hf := ((hasDerivAt_id t).mul hlog).add (har.const_mul (2*a))
  convert hf using 1 <;> try rfl
  all_goals first | (funext x; rfl) | (change Real.log (1+(a/t)^2) = Real.log (1+(a/t)^2); rfl) | skip
  all_goals
    change Real.log (1+(a/t)^2) =
      1*Real.log (1+(a/t)^2) + t*((0+2*(a/t)^(2-1)*((0*t-a*1)/t^2))/(1+(a/t)^2))+
        2*a*(1/(1+(t/a)^2)*(1/a))
    norm_num
    field_simp [ha0, ht0, ne_of_gt hpos,
      show 1+(t/a)^2 ≠ 0 by positivity]
    <;> ring

lemma tendsto_primitive_top (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (primitive a) atTop (𝓝 (Real.pi*a)) := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simp
  have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
  have h1 : Tendsto (fun t : ℝ => t * (a/t)^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => a^2*t⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (a^2)
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    field_simp [ne_of_gt hx] <;> ring
  have hlog := Real.tendsto_mul_log_one_add_of_tendsto h1
  have hdiv : Tendsto (fun t : ℝ => t/a) atTop atTop :=
    tendsto_id.atTop_div_const hp
  have har := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hdiv
  have hh := hlog.add (har.const_mul (2*a))
  change Tendsto (fun t => t * Real.log (1 + (a/t)^2) + 2*a*Real.arctan (t/a))
      atTop (𝓝 (π*a))
  simpa only [Function.comp_apply, show (0:ℝ)+2*a*(π/2)=π*a by ring] using hh

lemma tendsto_primitive_zero (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (primitive a) (𝓝[>] 0) (𝓝 0) := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simp
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpoly : Tendsto (fun t : ℝ => t^2+a^2) (𝓝[>] 0) (𝓝 (0^2+a^2)) :=
    (ht.pow 2).add tendsto_const_nhds
  have hlog := hpoly.log (by simpa using pow_ne_zero 2 h)
  have hfirst := ht.mul hlog
  have hsecond : Tendsto (fun t : ℝ => 2 * t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have hh := tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 by norm_num)
    simpa [Real.rpow_one, mul_comm, mul_left_comm, mul_assoc] using hh.const_mul 2
  have hthird := ((Real.continuous_arctan.tendsto (0/a)).comp (ht.div_const a)).const_mul (2*a)
  have hf := (hfirst.sub hsecond).add hthird
  have hf0 : Tendsto (fun t : ℝ => t * Real.log (t^2+a^2)-2*t*Real.log t+2*a*Real.arctan (t/a))
      (𝓝[>] 0) (𝓝 0) := by simpa [Function.comp_def] using hf
  refine hf0.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht0
  have ht1 : 0 < t := ht0
  have hn : t ≠ 0 := ne_of_gt ht1
  unfold primitive
  rw [show 1+(a/t)^2=(t^2+a^2)/(t^2) by field_simp [hn] <;> ring,
      Real.log_div (by positivity) (pow_ne_zero 2 hn), Real.log_pow]
  ring

theorem spectral_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hprod : ∀ t : ℝ, 0 < t →
      (∏ i, (1+(a i/t)^2)) ≤ ∏ i, (1+(b i/t)^2)) :
    (∑ i, a i) ≤ ∑ i, b i := by
  classical
  let G (t : ℝ) := (∑ i, primitive (b i) t) - ∑ i, primitive (a i) t
  let D (t : ℝ) := (∑ i, Real.log (1+(b i/t)^2)) - ∑ i, Real.log (1+(a i/t)^2)
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt G (D t) t := by
    exact (HasDerivAt.fun_sum fun i _ => deriv_primitive (b i) t ht (hb i)).sub
      (HasDerivAt.fun_sum fun i _ => deriv_primitive (a i) t ht (ha i))
  have hd (t : ℝ) (ht : 0 < t) : 0 ≤ D t := by
    have H := Real.log_le_log (show 0 < ∏ i, (1+(a i/t)^2) by positivity) (hprod t ht)
    rw [Real.log_prod (fun i _ => by positivity), Real.log_prod (fun i _ => by positivity)] at H
    exact sub_nonneg.mpr H
  have hm : MonotoneOn G (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun t ht => (hg t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro t ht
      rw [(hg t ht).deriv]
      exact hd t ht
  have hzero : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset κ)
      (fun i _ => tendsto_primitive_zero (b i) (hb i))
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => tendsto_primitive_zero (a i) (ha i))
    simpa [G] using h1.sub h2
  have htop : Tendsto G atTop (𝓝 (π*((∑ i, b i)-∑ i, a i))) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset κ)
      (fun i _ => tendsto_primitive_top (b i) (hb i))
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => tendsto_primitive_top (a i) (ha i))
    simpa [G, Finset.mul_sum, mul_sub] using h1.sub h2
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ G t := by
    apply le_of_tendsto hzero
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
      (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with x hx hxt
    exact hm hx ht (le_of_lt hxt)
  have H := ge_of_tendsto htop ((eventually_gt_atTop (0:ℝ)).mono fun x hx => hn x hx)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left Real.pi_pos).mp H)

end FluxCoulson
end Astra2.BenzenoidOneInterior.Geometry

end


section
open Matrix Polynomial Complex Finset
open scoped BigOperators

/- Exact public merged catacondensed source da5a685f; Coulson spectral comparison adapted with original credits, no change to mathematical statement. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxSpectrum
noncomputable def scaled {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ := 1 + (Complex.I / (t:ℂ)) • A

lemma scaled_charmatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ)
    (ht : 0 < t) :
    scaled A t = (-Complex.I/(t:ℂ)) • (Matrix.scalar ι (Complex.I*(t:ℂ)) - A) := by
  ext i j
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  by_cases h : i=j
  · subst j
    simp [scaled, Matrix.one_apply, Matrix.scalar_apply]
    field_simp [ht0]
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [scaled, Matrix.one_apply, Matrix.scalar_apply, h]
    ring

lemma root_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) :
    (A.charpoly.roots.map (fun z => ‖z‖)).sum = ∑ i, |hA.eigenvalues i| := by
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp [Multiset.map_map, Function.comp_def, Complex.norm_real]

lemma determinant_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (t : ℝ) (ht : 0 < t) :
    ‖(scaled A t).det‖^2 = ∏ i, (1+(|hA.eigenvalues i|/t)^2) := by
  have Hnorm : ‖(scaled A t).det‖ =
      (1/t)^Fintype.card ι * ∏ i, ‖Complex.I*(t:ℂ)-(hA.eigenvalues i:ℂ)‖ := by
    rw [scaled_charmatrix A t ht, Matrix.det_smul, ← Matrix.eval_charpoly,
      hA.charpoly_eq, Polynomial.eval_prod, norm_mul, norm_pow]
    simp [norm_prod,Real.norm_eq_abs,abs_of_pos ht]
  have h (x : ℝ) : ‖Complex.I*(t:ℂ)-(x:ℂ)‖^2 = t^2+x^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp <;> ring
  have Hprod : (∏ i, ‖Complex.I*(t:ℂ)-(hA.eigenvalues i:ℂ)‖)^2 =
      ∏ i, (t^2+(hA.eigenvalues i)^2) := by
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i hi
    exact h _
  rw [Hnorm,mul_pow,Hprod,←pow_mul]
  rw [show (1/t)^(Fintype.card ι*2)=(∏ _ : ι, (1/t)^2) by
        rw [Finset.prod_const, Finset.card_univ, ← pow_mul, Nat.mul_comm],
      ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [div_pow, one_pow, sq_abs]
  field_simp [ne_of_gt ht] <;> ring

end FluxSpectrum
end Astra2.BenzenoidOneInterior.Geometry

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix BigOperators
open Matrix

lemma hamiltonian_eq_physicalAdj (H : Finset Cell) (θ : Vertex → Vertex → ℝ) :
    hamiltonian H θ=physicalAdj H θ (Subtype.val : verts H→Vertex) := by
  classical
  ext u v
  simp [hamiltonian,physicalAdj,phaseZ]

lemma scaled_eq_physicalShift (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    FluxSpectrum.scaled (hamiltonian H θ) t = physicalShift H θ (Subtype.val : verts H→Vertex) (t⁻¹) := by
  rw [hamiltonian_eq_physicalAdj]
  simp [FluxSpectrum.scaled,physicalShift,div_eq_mul_inv]

/-- Every unweighted physical benzenoid with exactly one triple lattice vertex,
    with arbitrary finite size and arbitrary antisymmetric phases, has its
    maximum Hückel energy at zero flux. -/
theorem one_interior_energy (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool) (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) :
    traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0) := by
  classical
  obtain ⟨p⟩ := actual_one_interior_partition H hB a b s htri huniq
  have ha : (hamiltonian H θ).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj]
    exact physicalAdj_hermitian H θ hθ _
  have hb : (hamiltonian H fun _ _=>0).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj]
    exact physicalAdj_hermitian H _ (by simp) _
  have hdet (t : ℝ) (ht : 0<t) :
      ‖(FluxSpectrum.scaled (hamiltonian H θ) t).det‖ ≤
      ‖(FluxSpectrum.scaled (hamiltonian H fun _ _=>0) t).det‖ := by
    rw [scaled_eq_physicalShift,scaled_eq_physicalShift]
    exact actual_one_interior_det_compare hB huniq p θ hθ _ (inv_nonneg.mpr ht.le)
  unfold traceAbs
  rw [FluxSpectrum.root_mass _ ha,FluxSpectrum.root_mass _ hb]
  apply FluxCoulson.spectral_sum_le _ _ (fun i=>abs_nonneg _) (fun i=>abs_nonneg _)
  intro t ht
  rw [←FluxSpectrum.determinant_norm_sq _ ha t ht,←FluxSpectrum.determinant_norm_sq _ hb t ht]
  exact pow_le_pow_left₀ (norm_nonneg _) (hdet t ht) 2


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix BigOperators
open Matrix

/-- Arbitrary-size unweighted hole-free physical benzenoid with exactly two
adjacent triply incident lattice vertices has maximal Hückel energy at zero
flux. No bound on size or phase and no restriction on grafted sector lengths. -/
theorem two_adjacent_energy_oriented (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (o : Fin 3)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) :
    traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0) := by
  classical
  obtain ⟨p⟩ := pair_partition H hB hu hv (pair_lace_centers a b o) huniq
  have ha : (hamiltonian H θ).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj]
    exact physicalAdj_hermitian H θ hθ _
  have hb : (hamiltonian H fun _ _=>0).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj]
    exact physicalAdj_hermitian H _ (by simp) _
  have hdet (t : ℝ) (ht : 0<t) :
      ‖(FluxSpectrum.scaled (hamiltonian H θ) t).det‖ ≤
      ‖(FluxSpectrum.scaled (hamiltonian H fun _ _=>0) t).det‖ := by
    rw [scaled_eq_physicalShift,scaled_eq_physicalShift]
    exact actual_two_adjacent_det_compare hB huniq p θ hθ _ (inv_pos.mpr ht)
  unfold traceAbs
  rw [FluxSpectrum.root_mass _ ha,FluxSpectrum.root_mass _ hb]
  apply FluxCoulson.spectral_sum_le _ _ (fun i=>abs_nonneg _) (fun i=>abs_nonneg _)
  intro t ht
  rw [←FluxSpectrum.determinant_norm_sq _ ha t ht,←FluxSpectrum.determinant_norm_sq _ hb t ht]
  exact pow_le_pow_left₀ (norm_nonneg _) (hdet t ht) 2

/-- Same actual physical conclusion without choosing the orientation of the
two original adjacent interior vertices. -/
theorem two_adjacent_energy (H : Finset Cell) (hB : IsBenzenoid H)
    (u v : Vertex) (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (huv : lace u v)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=u ∨ w=v)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ a b,θ b a= -θ a b) :
    traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0) := by
  have orient (a b : ℤ) (w : Vertex) (ha : cellsOf (a,b,true)⊆H)
      (hw : cellsOf w⊆H) (hl : lace (a,b,true) w)
      (hs : ∀ z : Vertex,cellsOf z⊆H → z=(a,b,true) ∨ z=w) :
      traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0) := by
    rcases (lace_up a b w).mp hl with rfl|rfl|rfl
    · exact two_adjacent_energy_oriented H hB a b 0 ha hw hs θ hθ
    · exact two_adjacent_energy_oriented H hB a b 1 ha hw hs θ hθ
    · exact two_adjacent_energy_oriented H hB a b 2 ha hw hs θ hθ
  obtain ⟨a,b,t⟩ := u
  cases t
  · rcases (lace_down a b v).mp huv with rfl|rfl|rfl
    · exact orient a b (a,b,false) hv hu (lace_symm huv)
        (fun z hz=>(huniq z hz).symm)
    · exact orient a (b+1) (a,b,false) hv hu (lace_symm huv)
        (fun z hz=>(huniq z hz).symm)
    · exact orient (a+1) b (a,b,false) hv hu (lace_symm huv)
        (fun z hz=>(huniq z hz).symm)
  · exact orient a b v hu hv huv huniq

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


open Astra2.BenzenoidOneInterior.Geometry.FluxHex in
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro H hB _ hv θ hθ _
  obtain ⟨u,v,hu,hv,hl,huniq⟩ := hv
  exact two_adjacent_energy H hB u v hu hv hl huniq θ hθ
