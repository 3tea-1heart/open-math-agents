import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-!
Classify residual vertices by their contacts with the two root neighborhoods.
If no vertex touches both and no edge joins vertices that touch opposite sides,
the residual vertices with no contacts must contain an edge. Otherwise the
five resulting classes give a homomorphism to the five-cycle.
-/

open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d x := (N x).ncard
    let E S := (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C i : Set V := {x | c x=i}
    let a i := (C i).ncard
    let R := Set.univ \ (N u ∪ N v)
    let P z x := (N x ∩ N z).Nonempty
    G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 →
    11240*(∑ x, d x^2)+931*n^3<14163*n*e →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard<2*n) →
    (∀ x y, G.Adj x y → c x≠c y) →
    a 2≤a 1 → a 1≤a 0 → 5*a 0<2*n → n<5*a 2 →
    c u=0 → c v=1 →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard<n) →
    10*n*e<6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2<2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x<n) →
    (∀ x y, G.Adj x y → 500*(d x+d y)<361*n) →
    G.Adj u v → d u≤d v → n<2*(d u+d v) → 26*n<125*d u →
    (∀ x y, G.Adj x y → d x+d y≤d u+d v) →
    1000*E R<43*n^2 →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y)<n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n≤2*(N x ∪ N y ∪ N z).ncard) →
    (16≤n → ∃ x y z t, x≠z ∧ y≠t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬ G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard+d u+d v≤2*((n-1)/2)) →
    (∀ w : V → ℚ, (∀ x, 0≤w x ∧ w x≤1) →
      (↑(n/2) : ℚ)≤∑ x, w x →
      (n : ℚ)^2<25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    (∀ x ∈ ({u,v} : Set V), n^2*d x<50*(n/2-a (c x))*E (C (c x) ∪ N x)) →
    (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬(P u x ∧ P u y ∨ P v x ∧ P v y)) →
    (∃ x ∈ R, ∃ y ∈ R, G.Adj x y ∧ N x ⊆ R ∧ 4*d x<n) →
    (∃ z ∈ R, P u z ∧ P v z) →
    ∃ S : Set V, n≤2*S.ncard+1 ∧ 50*E S≤n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d x := (N x).ncard
    let E S := (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C i : Set V := {x | c x=i}
    let a i := (C i).ncard
    let R := Set.univ \ (N u ∪ N v)
    let P z x := (N x ∩ N z).Nonempty
    G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 →
    11240*(∑ x, d x^2)+931*n^3<14163*n*e →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard<2*n) →
    (∀ x y, G.Adj x y → c x≠c y) →
    a 2≤a 1 → a 1≤a 0 → 5*a 0<2*n → n<5*a 2 →
    c u=0 → c v=1 →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard<n) →
    10*n*e<6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2<2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x<n) →
    (∀ x y, G.Adj x y → 500*(d x+d y)<361*n) →
    G.Adj u v → d u≤d v → n<2*(d u+d v) → 26*n<125*d u →
    (∀ x y, G.Adj x y → d x+d y≤d u+d v) →
    1000*E R<43*n^2 →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y)<n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n≤2*(N x ∪ N y ∪ N z).ncard) →
    (16≤n → ∃ x y z t, x≠z ∧ y≠t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬ G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard+d u+d v≤2*((n-1)/2)) →
    (∀ w : V → ℚ, (∀ x, 0≤w x ∧ w x≤1) →
      (↑(n/2) : ℚ)≤∑ x, w x →
      (n : ℚ)^2<25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    (∀ x ∈ ({u,v} : Set V), n^2*d x<50*(n/2-a (c x))*E (C (c x) ∪ N x)) →
    (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬(P u x ∧ P u y ∨ P v x ∧ P v y)) →
    (∃ x ∈ R, ∃ y ∈ R, G.Adj x y ∧ N x ⊆ R ∧ 4*d x<n) →
    (∀ x ∈ R, ¬(P u x ∧ P v x)) →
    (∃ x ∈ R, ∃ y ∈ R, G.Adj x y ∧ P u x ∧ P v y) →
    ∃ S : Set V, n≤2*S.ncard+1 ∧ 50*E S≤n^2

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d x := (N x).ncard
    let E S := (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C i : Set V := {x | c x=i}
    let a i := (C i).ncard
    let R := Set.univ \ (N u ∪ N v)
    let P z x := (N x ∩ N z).Nonempty
    G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 →
    11240*(∑ x, d x^2)+931*n^3<14163*n*e →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard<2*n) →
    (∀ x y, G.Adj x y → c x≠c y) →
    a 2≤a 1 → a 1≤a 0 → 5*a 0<2*n → n<5*a 2 →
    c u=0 → c v=1 →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard<n) →
    10*n*e<6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2<2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x<n) →
    (∀ x y, G.Adj x y → 500*(d x+d y)<361*n) →
    G.Adj u v → d u≤d v → n<2*(d u+d v) → 26*n<125*d u →
    (∀ x y, G.Adj x y → d x+d y≤d u+d v) →
    1000*E R<43*n^2 →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y)<n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n≤2*(N x ∪ N y ∪ N z).ncard) →
    (16≤n → ∃ x y z t, x≠z ∧ y≠t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬ G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard+d u+d v≤2*((n-1)/2)) →
    (∀ w : V → ℚ, (∀ x, 0≤w x ∧ w x≤1) →
      (↑(n/2) : ℚ)≤∑ x, w x →
      (n : ℚ)^2<25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    (∀ x ∈ ({u,v} : Set V), n^2*d x<50*(n/2-a (c x))*E (C (c x) ∪ N x)) →
    (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬(P u x ∧ P u y ∨ P v x ∧ P v y)) →
    (∀ x ∈ R, ¬(P u x ∧ P v x)) →
    (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → N x ⊆ R ∨ N y ⊆ R) →
    (∃ x ∈ R, ∃ y ∈ R, G.Adj x y ∧ N x ⊆ R ∧ N y ⊆ R ∧ d x+d y+d u+d v≤2*((n-1)/2)) →
    ∃ S : Set V, n≤2*S.ncard+1 ∧ 50*E S≤n^2

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 V _ G c u v n N d E e C a R P hTF hn hlo hhi hm hind hc h21 h10
    h0 h2min hu hv hcycle hpair hm2 hm3 hcompl hmin hsum huv hord hheavy hdu
    hmax hR hlight htriple hC4 hrem hres hwcut hb hside hfree
  have hsub (x : V) (ha : ¬ P u x) (hb : ¬ P v x) : N x ⊆ R := by
    intro z hz
    refine ⟨Set.mem_univ _, ?_⟩
    rintro (hzu | hzv)
    · exact ha ⟨z, hz, hzu⟩
    · exact hb ⟨z, hz, hzv⟩
  have hdeg (x : V) (hx : x ∈ R) (hN : N x ⊆ R) :
      2*d x+d u+d v ≤ 2*((n-1)/2) := by
    have hd := hres x hx
    rw [Set.inter_eq_left.mpr hN] at hd
    change d x+d x+d u+d v ≤ _ at hd
    omega
  have hquiet : ∃ x∈R,∃ y∈R,G.Adj x y∧N x⊆R∧4*d x<n := by
    obtain ⟨x, hx, y, hy, hxy, hxu, hxv⟩ := hfree
    have hN := hsub x hxu hxv
    have hd := hdeg x hx hN
    exact ⟨x,hx,y,hy,hxy,hN,by omega⟩
  by_cases hBoth : ∃ z∈R,P u z∧P v z
  · exact h1 V G c u v hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv
      hcycle hpair hm2 hm3 hcompl hmin hsum huv hord hheavy hdu hmax hR hlight
      htriple hC4 hrem hres hwcut hb hside hquiet hBoth
  have hNoBoth (x : V) (hx : x ∈ R) : ¬ (P u x ∧ P v x) :=
    fun h => hBoth ⟨x, hx, h⟩
  by_cases hOpp : ∃ x∈R,∃ y∈R,G.Adj x y∧P u x∧P v y
  · exact h2 V G c u v hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv
      hcycle hpair hm2 hm3 hcompl hmin hsum huv hord hheavy hdu hmax hR hlight
      htriple hC4 hrem hres hwcut hb hside hquiet hNoBoth hOpp
  have hcontact (x y : V) (hx : x ∈ R) (hy : y ∈ R) (hxy : G.Adj x y) :
      (P u x ∨ P v x) → ¬ P u y ∧ ¬ P v y := by
    have hs := hside x hx y hy hxy
    exact fun hp => ⟨fun h => hp.elim (fun hu => hs (Or.inl ⟨hu,h⟩))
        (fun hv => hOpp ⟨y,hy,x,hx,hxy.symm,h,hv⟩),
      fun h => hp.elim (fun hu => hOpp ⟨x,hx,y,hy,hxy,hu,h⟩)
        (fun hv => hs (Or.inr ⟨hv,h⟩))⟩
  have hcover (x : V) (hx : x ∈ R) (y : V) (hy : y ∈ R) (hxy : G.Adj x y) :
      N x ⊆ R ∨ N y ⊆ R := by
    by_cases hp : P u x ∨ P v x
    · have hy' := hcontact x y hx hy hxy hp
      exact Or.inr (hsub y hy'.1 hy'.2)
    · exact Or.inl (hsub x (fun h => hp (Or.inl h)) (fun h => hp (Or.inr h)))
  by_cases hQQ : ∃ x∈R,∃ y∈R,G.Adj x y∧N x⊆R∧N y⊆R
  · obtain ⟨x, hx, y, hy, hxy, hNx, hNy⟩ := hQQ
    have hdx := hdeg x hx hNx
    have hdy := hdeg y hy hNy
    exact h3 V G c u v hTF hn hlo hhi hm hind hc h21 h10 h0 h2min hu hv
      hcycle hpair hm2 hm3 hcompl hmin hsum huv hord hheavy hdu hmax hR hlight
      htriple hC4 hrem hres hwcut hb hside hNoBoth hcover
      ⟨x,hx,y,hy,hxy,hNx,hNy,by
        change d x+d y+d u+d v ≤ 2*((n-1)/2)
        omega⟩
  exfalso
  apply hcycle
  let f (x : V) : Fin 5 :=
    if x ∈ N u then 0 else if x ∈ N v then 1 else
      if P u x then 4 else if P v x then 2 else 3
  refine ⟨f, ?_⟩
  have hA := G.isIndepSet_neighborSet_of_triangleFree hTF u
  have hB := G.isIndepSet_neighborSet_of_triangleFree hTF v
  have hdis (x : V) (hx : x ∈ N v) : x ∉ N u := by
    intro hx'
    have hi := G.isIndepSet_neighborSet_of_triangleFree hTF x
    exact hi (show G.Adj x u from (show G.Adj u x from hx').symm)
      (show G.Adj x v from (show G.Adj v x from hx).symm) huv.ne huv
  have houtside (x y : V) (hxy : G.Adj x y) (hx : x ∈ N u ∨ x ∈ N v) :
      f x+1=f y ∨ f y+1=f x := by
    rcases hx with hx | hx
    · have hyu : y ∉ N u := fun hy => hA hx hy hxy.ne hxy
      by_cases hyv : y ∈ N v
      · simp [f, hx, hyu, hyv]
      · have hp : P u y := ⟨x,hxy.symm,hx⟩
        simp [f, hx, hyu, hyv, hp]
    · have hyv : y ∉ N v := fun hy => hB hx hy hxy.ne hxy
      by_cases hyu : y ∈ N u
      · simp [f, hdis x hx, hx, hyu]
      · have hy : y ∈ R := ⟨Set.mem_univ _, fun h => h.elim hyu hyv⟩
        have hp : P v y := ⟨x,hxy.symm,hx⟩
        have hpu : ¬ P u y := fun h => hNoBoth y hy ⟨h,hp⟩
        simp [f, hdis x hx, hx, hyu, hyv, hpu, hp]
  have hRlabel (x : V) (hx : x ∈ R) :
      f x = (if P u x then 4 else if P v x then 2 else 3) := by
    simp [f, show x ∉ N u from fun h => hx.2 (Or.inl h),
      show x ∉ N v from fun h => hx.2 (Or.inr h)]
  have hactive (x y : V) (hx : x ∈ R) (hy : y ∈ R) (hxy : G.Adj x y)
      (hp : P u x ∨ P v x) : f x+1=f y ∨ f y+1=f x := by
    have hy' := hcontact x y hx hy hxy hp
    rw [hRlabel x hx, hRlabel y hy]
    rcases hp with h | h
    · simp [h, hy'.1, hy'.2]
    · have hu' : ¬ P u x := fun hu => hNoBoth x hx ⟨hu,h⟩
      simp [h, hu', hy'.1, hy'.2]
  intro x y hxy
  by_cases hx : x ∈ N u ∨ x ∈ N v
  · exact houtside x y hxy hx
  by_cases hy : y ∈ N u ∨ y ∈ N v
  · exact (houtside y x hxy.symm hy).symm
  have hxR : x ∈ R := ⟨Set.mem_univ _, hx⟩
  have hyR : y ∈ R := ⟨Set.mem_univ _, hy⟩
  by_cases hpx : P u x ∨ P v x
  · exact hactive x y hxR hyR hxy hpx
  by_cases hpy : P u y ∨ P v y
  · exact (hactive y x hyR hxR hxy.symm hpy).symm
  exact (hQQ ⟨x,hxR,y,hyR,hxy,hsub x (fun h => hpx (Or.inl h))
    (fun h => hpx (Or.inr h)),hsub y (fun h => hpy (Or.inl h))
    (fun h => hpy (Or.inr h))⟩).elim

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
