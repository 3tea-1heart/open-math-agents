import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1_H2_R3
import Mathlib

/-! ## Independent seed sets for collinear intersections

The exceptional lines are covered by pairs involving a seed and
by pairs of constructed points using a common seed. -/

-- Credit: @kumagi
namespace OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R3_H2_R1
open Green69 Finset OMA.R_Green69_green_69_variants_elekes_szabo_R1
open scoped Classical

private theorem fan_bound (A U : Finset (ℝ × ℝ)) (h : AtMostOnLine 3 A)
    (hu : U ⊆ A) (u : ℝ × ℝ) (us : u ∈ U) :
    #(U.biUnion fun v => (A \ U).filter fun p => u ≠ v ∧ p ∈ line[ℝ, u, v]) ≤ #U := by
  refine card_biUnion_le.trans ?_
  conv_rhs => rw [← Nat.mul_one #U, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro v vs
  apply card_le_one.mpr
  intro p hp r hr
  obtain ⟨hp,uv,pl⟩ := mem_filter.mp hp
  obtain ⟨hr,_,rl⟩ := mem_filter.mp hr
  obtain ⟨pa,pu⟩ := mem_sdiff.mp hp
  obtain ⟨ra,ru⟩ := mem_sdiff.mp hr
  by_contra pr
  have sub : ({p,r,u,v} : Finset _) ⊆ A := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact pa
    · exact ra
    · exact hu us
    · exact hu vs
  have cl : Collinear ℝ (line[ℝ, u, v] : Set (ℝ × ℝ)) := by
    rw [collinear_iff_finrank_le_one, ← direction_affineSpan,
      AffineSubspace.affineSpan_coe, direction_affineSpan]
    exact (collinear_pair ℝ u v).finrank_le_one
  have bound := h _ sub (cl.subset (by
    intro t ht
    simp only [mem_coe, mem_insert, mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact pl
    · exact rl
    · exact left_mem_affineSpan_pair _ _ _
    · exact right_mem_affineSpan_pair _ _ _))
  have p1 : p ≠ u := fun e => pu (e.symm ▸ us)
  have p2 : p ≠ v := fun e => pu (e.symm ▸ vs)
  have r1 : r ≠ u := fun e => ru (e.symm ▸ us)
  have r2 : r ≠ v := fun e => ru (e.symm ▸ vs)
  simp [pr,p1,p2,r1,r2,uv] at bound

private theorem density (n u k C t m j : ℕ)
    (hn : C * (2*k*(C+1))^2 < n) (hu : u^2 ≤ C*n)
    (ht : n^2 ≤ k*t) (hm : t ≤ m + (u*n + u^3)) (hj : m ≤ 3^12*j) :
    n^2 ≤ 2*k*3^12*j := by
  have small : u * (2*k*(C+1)) ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    calc
      _ ≤ C*n * (2*k*(C+1))^2 := Nat.mul_le_mul_right _ hu
      _ = C * (2*k*(C+1))^2 * n := by ring
      _ ≤ n^2 := by rw [sq n]; exact Nat.mul_le_mul_right _ hn.le
  have err : 2*k*(u*n + u^3) ≤ n^2 := by
    calc
      _ ≤ 2*k*(u*n + u*(C*n)) := by
        rw [show u^3 = u*u^2 by ring]
        gcongr
      _ = u * (2*k*(C+1)) * n := by ring
      _ ≤ n^2 := by rw [sq n]; exact Nat.mul_le_mul_right _ small
  linarith only [ht, err, Nat.mul_le_mul_left (2*k) hm, Nat.mul_le_mul_left (2*k) hj]

/-- Simultaneously meet a positive fraction of the local coloring requests. -/
def H1 : Prop :=
  ∀ (α ι : Type) (I : Finset ι) (X Y Z : ι → Finset α),
    (∀ i ∈ I, #(X i) ≤ 4 ∧ #(Y i) ≤ 4 ∧ #(Z i) ≤ 4 ∧
      Disjoint (X i) (Y i) ∧ Disjoint (X i) (Z i) ∧ Disjoint (Y i) (Z i)) →
    ∃ f : α → Fin 3, #I ≤ 3 ^ 12 * #(I.filter fun i =>
      (∀ a ∈ X i, f a = 0) ∧ (∀ a ∈ Y i, f a = 1) ∧ (∀ a ∈ Z i, f a = 2))

/-- Dense transversals between crossings built inside separate color classes. -/
def H2 : Prop :=
  ∀ d C : ℕ, ∃ n₀ : ℕ,
    ∀ A : Finset (ℝ × ℝ), n₀ < #A → AtMostOnLine 3 A →
    ∀ U ⊆ A, #U ^ 2 ≤ C * #A → ∀ f : (ℝ × ℝ) → Fin 3,
    let V := fun i => U.filter fun a => f a = i
    let B := fun i => (A \ U).filter fun p =>
      ∃ x ∈ V i, ∃ y ∈ V i, ∃ z ∈ V i, ∃ w ∈ V i,
        x ≠ y ∧ z ≠ w ∧ p ∈ line[ℝ, x, y] ∧ p ∈ line[ℝ, z, w] ∧
        line[ℝ, x, y] ≠ line[ℝ, z, w]
    ∀ J : Finset (AffineSubspace ℝ (ℝ × ℝ)), #A ^ 2 ≤ d * #J →
    (∀ L ∈ J, ∃ x ∈ B 0, ∃ y ∈ B 1, ∃ z ∈ B 2,
      x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ z ∈ line[ℝ, x, y] ∧ L = line[ℝ, x, y]) →
    ∃ S ⊆ A, #S = 10 ∧ OnCubic S


set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R3.H2 := by
  intro color geo c hc C
  obtain ⟨k,hk⟩ := exists_nat_gt (1/c)
  obtain ⟨n₀,hgeo⟩ := geo (2*k*3^12) C
  refine ⟨max n₀ (C * (2*k*(C+1))^2), ?_⟩
  intro A ha h U hu hs build many
  obtain ⟨ha₀,han⟩ := max_lt_iff.mp ha
  have low : #A^2 ≤ k * (tripleLines A).ncard := by
    have aux : (#A : ℝ)^2 ≤ (k : ℝ) * (tripleLines A).ncard := by
      calc
        _ ≤ (k * c) * (#A : ℝ)^2 := le_mul_of_one_le_left (sq_nonneg _)
          ((div_lt_iff₀ hc).mp hk).le
        _ ≤ _ := by rw [mul_assoc]; gcongr
    exact_mod_cast aux
  let fan := fun u => U.biUnion fun v => (A \ U).filter fun p => u ≠ v ∧ p ∈ line[ℝ, u, v]
  have labels : ∀ p ∈ A \ U, ∃ T : Finset (ℝ × ℝ), #T ≤ 4 ∧
      (∀ u ∈ T, u ∈ U ∧ p ∈ fan u) ∧
      ∀ V : Finset (ℝ × ℝ), T ⊆ V →
        ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, ∃ w ∈ V,
          x ≠ y ∧ z ≠ w ∧ p ∈ line[ℝ, x, y] ∧ p ∈ line[ℝ, z, w] ∧
          line[ℝ, x, y] ≠ line[ℝ, z, w] := by
    intro p hp
    obtain ⟨pa,pu⟩ := mem_sdiff.mp hp
    obtain ⟨x,hx,y,hy,z,hz,w,hw,xy,zw,l,r,d⟩ := build p pa pu
    have both : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → p ∈ line[ℝ, a, b] →
        p ∈ fan a ∧ p ∈ fan b := by
      intro a sa b sb ab pl
      have rev := line_eq_of_mem (right_mem_affineSpan_pair ℝ a b)
        (left_mem_affineSpan_pair ℝ a b) ab.symm
      exact ⟨mem_biUnion.mpr ⟨b,sb,mem_filter.mpr ⟨hp,ab,pl⟩⟩,
        mem_biUnion.mpr ⟨a,sa,mem_filter.mpr ⟨hp,ab.symm,rev.symm ▸ pl⟩⟩⟩
    refine ⟨{x,y,z,w}, ?_, ?_, ?_⟩
    · have c₁ := card_insert_le x ({y,z,w} : Finset _)
      have c₂ := card_insert_le y ({z,w} : Finset _)
      have c₃ := card_insert_le z ({w} : Finset _)
      rw [card_singleton] at c₃
      omega
    · obtain ⟨l₁,l₂⟩ := both x hx y hy xy l
      obtain ⟨r₁,r₂⟩ := both z hz w hw zw r
      intro u hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl|rfl|rfl|rfl
      · exact ⟨hx,l₁⟩
      · exact ⟨hy,l₂⟩
      · exact ⟨hz,r₁⟩
      · exact ⟨hw,r₂⟩
    · intro V sub
      exact ⟨x,sub (by simp),y,sub (by simp),z,sub (by simp),w,sub (by simp),xy,zw,l,r,d⟩
  choose! F hF using labels
  let joins := fun s t : Finset (ℝ × ℝ) => (s ×ˢ t).image fun p => line[ℝ, p.1, p.2]
  have bound : ∀ s t, #(joins s t) ≤ #s * #t := fun s t =>
    card_image_le.trans (card_product s t).le
  let bad := joins U A ∪ U.biUnion fun u => joins (fan u) (fan u)
  have cost : #bad ≤ #U * #A + #U^3 := by
    refine (card_union_le _ _).trans (Nat.add_le_add (bound U A) (card_biUnion_le.trans ?_))
    calc
      _ ≤ ∑ _u ∈ U, #U * #U := by
        apply sum_le_sum
        intro u us
        have b : #(fan u) ≤ #U := fan_bound A U h hu u us
        exact (bound _ _).trans (Nat.mul_le_mul b b)
      _ = _ := by rw [sum_const, smul_eq_mul]; ring
  let D := (tripleLines_finite A).toFinset
  let I := D \ bad
  have loss : (tripleLines A).ncard ≤ #I + (#U * #A + #U^3) := by
    rw [Set.ncard_eq_toFinset_card _ (tripleLines_finite A)]
    change #D ≤ _
    exact (card_sdiff_add_card_inter D bad).symm.le.trans
      (Nat.add_le_add_left ((card_le_card inter_subset_right).trans cost) _)
  have good : ∀ L ∈ I, ∃ x y z, x ∈ A \ U ∧ y ∈ A \ U ∧ z ∈ A \ U ∧
      Disjoint (F x) (F y) ∧ Disjoint (F x) (F z) ∧ Disjoint (F y) (F z) ∧
      x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ z ∈ line[ℝ, x, y] ∧ L = line[ℝ, x, y] := by
    intro L hL
    obtain ⟨hd,hb⟩ := mem_sdiff.mp hL
    obtain ⟨x,hx,y,hy,z,hz,xy,zx,zy,zl,rfl⟩ := (tripleLines_finite A).mem_toFinset.mp hd
    have key : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a ∈ line[ℝ,x,y] → b ∈ line[ℝ,x,y] →
        a ∈ A \ U ∧ b ∈ A \ U ∧ Disjoint (F a) (F b) := by
      intro a sa b sb ab al bl
      have aa : a ∈ A \ U := mem_sdiff.mpr ⟨sa,fun au => hb (mem_union_left _
        (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨au,sb⟩,line_eq_of_mem al bl ab⟩))⟩
      have bb : b ∈ A \ U := mem_sdiff.mpr ⟨sb,fun bu => hb (mem_union_left _
        (mem_image.mpr ⟨(b,a),mem_product.mpr ⟨bu,sa⟩,line_eq_of_mem bl al ab.symm⟩))⟩
      refine ⟨aa,bb,disjoint_left.mpr ?_⟩
      intro u ua ub
      obtain ⟨us,fa⟩ := (hF a aa).2.1 u ua
      have fb := ((hF b bb).2.1 u ub).2
      exact hb (mem_union_right _ (mem_biUnion.mpr ⟨u,us,
        mem_image.mpr ⟨(a,b),mem_product.mpr ⟨fa,fb⟩,line_eq_of_mem al bl ab⟩⟩))
    have xl := left_mem_affineSpan_pair ℝ x y
    have yl := right_mem_affineSpan_pair ℝ x y
    obtain ⟨ax,ay,dxy⟩ := key x hx y hy xy xl yl
    obtain ⟨_,az,dxz⟩ := key x hx z hz zx.symm xl zl
    exact ⟨x,y,z,ax,ay,az,dxy,dxz,(key y hy z hz zy.symm yl zl).2.2,xy,zx,zy,zl,rfl⟩
  choose! x y z xyz using good
  obtain ⟨f,hf⟩ := color _ _ I (fun L => F (x L)) (fun L => F (y L)) (fun L => F (z L))
    (by
      intro L hl
      obtain ⟨ax,ay,az,a,b,e,_⟩ := xyz L hl
      exact ⟨(hF _ ax).1,(hF _ ay).1,(hF _ az).1,a,b,e⟩)
  refine hgeo A ha₀ h U hu hs f _ (density _ _ _ _ _ _ _ han hs low loss hf) ?_
  intro L hl
  obtain ⟨li,cx,cy,cz⟩ := mem_filter.mp hl
  obtain ⟨ax,ay,az,_,_,_,rest⟩ := xyz L li
  have sub : ∀ p ∈ A \ U, ∀ i, (∀ a ∈ F p, f a = i) → F p ⊆ U.filter (fun a => f a = i) := by
    intro p ap i ok a ha
    exact mem_filter.mpr ⟨((hF _ ap).2.1 _ ha).1,ok a ha⟩
  exact ⟨x L,mem_filter.mpr ⟨ax,(hF _ ax).2.2 _ (sub _ ax 0 cx)⟩,
    y L,mem_filter.mpr ⟨ay,(hF _ ay).2.2 _ (sub _ ay 1 cy)⟩,
    z L,mem_filter.mpr ⟨az,(hF _ az).2.2 _ (sub _ az 2 cz)⟩,rest⟩

end OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R3_H2_R1
