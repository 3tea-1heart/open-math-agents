import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
The two triples starting at i and i-1 fall short with the larger anchor.
The triple starting at i+3 falls short with the smaller anchor. Together
they count all vertices and one extra copy of the covering pair and its
anchor. Subtracting that copy gives a strict bound below twice the half size.
-/

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
    c surj hc obs he hrdeg hsize hprofile hu' pair_cap root_cap cut hd2
    i hone hlargest hcover hfloor htriples hcanonical hnextra
  classical
  let n := Fintype.card V
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  let s (j : Fin 7) := Nat.card {x : R // c x = j}
  let a := (N u).ncard
  let b := (N v).ncard
  let p (j : Fin 7) := s j+s (j+2)+s (j+4)
  have hdis : Disjoint (N u) (N v) :=
    Set.disjoint_left.mpr fun x hx hy =>
      G.isIndepSet_neighborSet_of_triangleFree htf x hx.symm hy.symm huv.ne huv
  have htotal : a+b+(∑ j,s j)=n := by
    have h := Set.ncard_add_ncard_compl (N u ∪ N v)
    rw [Set.ncard_union_eq hdis] at h
    change (∑ j,s j)=R.ncard at hsize
    rw [hsize]
    have hR : R = (N u ∪ N v)ᶜ := (Set.compl_eq_univ_sdiff _).symm
    rw [hR]
    exact h.trans Nat.card_eq_fintype_card
  let C (j : Fin 7) : Set R := {x | c x=j}
  have himage : Subtype.val '' (C i ∪ C (i+3)) =
      {x : V | ∃ hx : x∈R,c ⟨x,hx⟩=i∨c ⟨x,hx⟩=i+3} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,hc⟩
      exact ⟨⟨x,hx⟩,hc,rfl⟩
  have hT : ({x : V | ∃ hx : x∈R,c ⟨x,hx⟩=i∨c ⟨x,hx⟩=i+3}).ncard =
      s i+s (i+3) := by
    have hne : i ≠ i+3 := (by decide : ∀ j : Fin 7,j≠j+3) i
    have hC : Disjoint (C i) (C (i+3)) :=
      Set.disjoint_left.mpr fun _ hx hy => hne (hx.symm.trans hy)
    rw [← himage, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_union_eq hC]
    rfl
  change n/2 ≤ b+({x : V | ∃ hx : x∈R,c ⟨x,hx⟩=i∨c ⟨x,hx⟩=i+3}).ncard at hcover
  rw [hT] at hcover
  have ha : a+p (i+3)<n/2 := hu' _
  have hb : b+p i<n/2 :=
    hnextra i ((by decide : ∀ j : Fin 7,j≠j+3) i)
  have hc' : b+p (i-1)<n/2 :=
    hnextra (i-1) ((by decide : ∀ j : Fin 7,j-1≠j+3) i)
  have hcount (j : Fin 7) :
      p (j+3)+p j+p (j-1)=(∑ k,s k)+s j+s (j+3) := by
    have shift := Equiv.sum_comp (Equiv.addLeft j) s
    have hj : ∀ k : Fin 7,
        (k+3)+2=k+5 ∧ (k+3)+4=k+0 ∧ k-1=k+6 ∧
        (k-1)+2=k+1 ∧ (k-1)+4=k+3 := by decide
    obtain ⟨h5,h0,h6,h1,h3⟩ := hj j
    have hexpand (g : Fin 7 → ℕ) :
        (∑ k,g k)=g 0+(g 1+(g 2+(g 3+(g 4+(g 5+g 6))))) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
    rw [hexpand] at shift
    change s (j+0)+(s (j+1)+(s (j+2)+(s (j+3)+(s (j+4)+(s (j+5)+s (j+6)))))) =
      _ at shift
    rw [← shift]
    simp only [p]
    rw [h5, h0, h1, h3, h6]
    simp only [add_zero]
    omega
  have hcounti := hcount i
  exfalso
  omega
