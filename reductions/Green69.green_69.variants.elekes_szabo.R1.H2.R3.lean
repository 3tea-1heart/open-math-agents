import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1
import Mathlib

-- Credit: @kumagi
/-!
# One round of intersections for the Elekes–Szabó problem

Select first endpoints of many incident lines, then complete a few of
these lines at almost every point by selecting their other endpoints.
Discard exceptional points. The surviving configuration uses only a
square-root sized set of generators, without any iteration.

We use the line lemmas of @chris01-dev in the parent reduction.
-/

namespace OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R3

open Green69 Finset OMA.R_Green69_green_69_variants_elekes_szabo_R1
open scoped Classical

private theorem loss (A B : Finset (ℝ × ℝ)) :
    (tripleLines A).ncard ≤ (tripleLines B).ncard + #(A \ B) * #A := by
  let bad := ((A \ B) ×ˢ A).image fun t => line[ℝ, t.1, t.2]
  have sub : tripleLines A ⊆ tripleLines B ∪ (bad : Set _) := by
    rintro L ⟨x,hx,y,hy,z,hz,xy,zx,zy,h,rfl⟩
    by_cases xb : x ∈ B
    · by_cases yb : y ∈ B
      · by_cases zb : z ∈ B
        · exact Or.inl ⟨x,xb,y,yb,z,zb,xy,zx,zy,h,rfl⟩
        · exact Or.inr (mem_coe.mpr (mem_image.mpr ⟨(z,x),
            mem_product.mpr ⟨mem_sdiff.mpr ⟨hz,zb⟩,hx⟩,
            line_eq_of_mem h (left_mem_affineSpan_pair _ _ _) zx⟩))
      · exact Or.inr (mem_coe.mpr (mem_image.mpr ⟨(y,x),
          mem_product.mpr ⟨mem_sdiff.mpr ⟨hy,yb⟩,hx⟩,
          line_eq_of_mem (right_mem_affineSpan_pair _ _ _)
            (left_mem_affineSpan_pair _ _ _) xy.symm⟩))
    · exact Or.inr (mem_coe.mpr (mem_image.mpr ⟨(x,y),
        mem_product.mpr ⟨mem_sdiff.mpr ⟨hx,xb⟩,hy⟩,rfl⟩))
  refine (Set.ncard_le_ncard sub ((tripleLines_finite B).union bad.finite_toSet)).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  rw [Set.ncard_coe_finset]
  exact card_image_le.trans (by rw [card_product])

private theorem endpoints {A : Finset (ℝ × ℝ)} {p : ℝ × ℝ}
    {L : AffineSubspace ℝ (ℝ × ℝ)} (hl : L ∈ tripleLines A) (_hp : p ∈ L) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ p ∧ y ≠ p ∧ x ≠ y ∧ line[ℝ, x, y] = L := by
  obtain ⟨x,hx,y,hy,z,hz,xy,zx,zy,h,rfl⟩ := hl
  by_cases xp : x = p
  · subst p
    exact ⟨z,hz,y,hy,zx,xy.symm,zy,line_eq_of_mem h (right_mem_affineSpan_pair _ _ _) zy⟩
  by_cases yp : y = p
  · subst p
    exact ⟨z,hz,x,hx,zy,xy,zx,line_eq_of_mem h (left_mem_affineSpan_pair _ _ _) zx⟩
  exact ⟨x,hx,y,hy,xp,yp,xy,rfl⟩

private theorem fan_inj {p : ℝ × ℝ} {L : Finset (AffineSubspace ℝ (ℝ × ℝ))}
    {f : AffineSubspace ℝ (ℝ × ℝ) → ℝ × ℝ}
    (h : ∀ l ∈ L, line[ℝ, p, f l] = l) : Set.InjOn f L := by
  intro l hl m hm e
  exact (h l hl).symm.trans (by rw [e,h m hm])

/-- Capped coverage. Each row has at least 2k distinct labels from A.
Minimizing k times the selected size plus D times total unmet demand
should give both bounds by comparison with the empty set and single
insertions, respectively. -/
def H1 : Prop :=
  ∀ (α β : Type) [DecidableEq α] (A P : Finset α) (L : α → Finset β) (f : α → β → α)
    (D k b : ℕ), 0 < k → b ≤ k →
    (∀ p ∈ P, 2*k ≤ #(L p)) →
    (∀ p ∈ P, ∀ l ∈ L p, f p l ∈ A) →
    (∀ p ∈ P, Set.InjOn (f p) (L p)) →
    ∃ S ⊆ A, k * #S ≤ D * b * #P ∧
      D * #{p ∈ P | #{l ∈ L p | f p l ∈ S} < b} ≤ #A

/-- One round of straightedge constructions. Each non-seed point is
the intersection of two distinct lines spanned by seed points. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ C : ℕ, ∃ n₀ : ℕ,
    ∀ A : Finset (ℝ × ℝ), n₀ < #A → AtMostOnLine 3 A →
    ∀ U ⊆ A, #U ^ 2 ≤ C * #A →
    (∀ p ∈ A, p ∉ U →
      ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, ∃ w ∈ U,
        x ≠ y ∧ z ≠ w ∧ p ∈ line[ℝ, x, y] ∧ p ∈ line[ℝ, z, w] ∧
        line[ℝ, x, y] ≠ line[ℝ, z, w]) →
    c * (#A : ℝ) ^ 2 ≤ (tripleLines A).ncard →
    ∃ S ⊆ A, #S = 10 ∧ OnCubic S

/-- Two rounds of sampling labels, but only one round of geometric
intersections. The second sample is taken from the partners of the
first sample on the surviving lines. -/
theorem compress (cover : H1) (A : Finset (ℝ × ℝ)) (D t : ℕ) (ht : 2 ≤ t)
    (deg : ∀ p ∈ A, 2*(t*t) ≤
      ({L ∈ tripleLines A | p ∈ L} : Set (AffineSubspace ℝ (ℝ × ℝ))).ncard) :
    ∃ B ⊆ A, D * #(A \ B) ≤ 2 * #A ∧
      ∃ U ⊆ B, t * #U ≤ 4 * D * #A ∧
        ∀ p ∈ B, p ∉ U →
          ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, ∃ w ∈ U,
            x ≠ y ∧ z ≠ w ∧ p ∈ line[ℝ, x, y] ∧ p ∈ line[ℝ, z, w] ∧
            line[ℝ, x, y] ≠ line[ℝ, z, w] := by
  let fan (p : ℝ × ℝ) := {l ∈ tripleLines A | p ∈ l}
  have fin (p) : (fan p).Finite := (tripleLines_finite A).subset fun _ h => h.1
  let L := fun p => (fin p).toFinset
  have info (p) (l) (h : l ∈ L p) : l ∈ tripleLines A ∧ p ∈ l :=
    (fin p).mem_toFinset.mp h
  have ex (p) (l) (h : l ∈ L p) :
      ∃ x y : ℝ × ℝ, x ∈ A ∧ y ∈ A ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y ∧ line[ℝ,x,y] = l := by
    obtain ⟨x,hx,y,hy,d⟩ := endpoints (info p l h).1 (info p l h).2
    exact ⟨x,y,hx,hy,d⟩
  choose! f g hfg using ex
  have fx (p) (l) (h : l ∈ L p) : f p l ∈ l := by
    have hin := left_mem_affineSpan_pair ℝ (f p l) (g p l)
    rw [(hfg p l h).2.2.2.2.2] at hin
    exact hin
  have gy (p) (l) (h : l ∈ L p) : g p l ∈ l := by
    have hin := right_mem_affineSpan_pair ℝ (f p l) (g p l)
    rw [(hfg p l h).2.2.2.2.2] at hin
    exact hin
  have fanEq (p) (l) (h : l ∈ L p) (u : ℝ × ℝ) (hu : u ∈ l) (ne : u ≠ p) :
      line[ℝ,p,u] = l := by
    have e := (hfg p l h).2.2.2.2.2
    have hp := (info p l h).2
    rw [← e] at hp hu
    exact (line_eq_of_mem hp hu ne.symm).trans e
  have hd (p) (h : p ∈ A) : 2 * (t*t) ≤ #(L p) :=
    (deg p h).trans_eq (Set.ncard_eq_toFinset_card _ (fin p))
  obtain ⟨S,sa,sizeS,badS⟩ := cover _ _ A A L f D (t*t) (2*t)
    (by nlinarith) (Nat.mul_le_mul_right _ ht) hd (fun p _ l hl => (hfg p l hl).1)
    (fun p _ => fan_inj fun l hl => fanEq p l hl _ (fx p l hl) (hfg p l hl).2.2.1)
  let M := fun p => (L p).filter fun l => f p l ∈ S
  let P := A.filter fun p => 2*t ≤ #(M p)
  have pa : P ⊆ A := filter_subset _ _
  have badP : D * #(A \ P) ≤ #A := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) badS
    intro p hp
    obtain ⟨ha,hp⟩ := mem_sdiff.mp hp
    exact mem_filter.mpr ⟨ha,lt_of_not_ge fun ok => hp (mem_filter.mpr ⟨ha,ok⟩)⟩
  have ml (p) : M p ⊆ L p := filter_subset _ _
  obtain ⟨T,ta,sizeT,badT⟩ := cover _ _ A P M g D t 2 (by omega) ht
    (fun _ hp => (mem_filter.mp hp).2) (fun p _ l hl => (hfg p l (ml p hl)).2.1)
    (fun p _ => fan_inj fun l hl => fanEq p l (ml p hl) _ (gy p l (ml p hl))
      (hfg p l (ml p hl)).2.2.2.1)
  let Q := P.filter fun p => 2 ≤ #((M p).filter fun l => g p l ∈ T)
  have badQ : D * #(P \ Q) ≤ #A := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) badT
    intro p hp
    obtain ⟨ha,hp⟩ := mem_sdiff.mp hp
    exact mem_filter.mpr ⟨ha,lt_of_not_ge fun ok => hp (mem_filter.mpr ⟨ha,ok⟩)⟩
  let U := S ∪ T
  let B := Q ∪ U
  have qa : Q ⊆ A := Subset.trans (filter_subset _ _) pa
  have ba : B ⊆ A := union_subset qa (union_subset sa ta)
  refine ⟨B,ba,?_,U,subset_union_right,?_,?_⟩
  · have ss : A \ B ⊆ (A \ P) ∪ (P \ Q) := by
      intro p hp
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
      by_cases h : p ∈ P
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨h,fun he => hb (mem_union.mpr (.inl he))⟩))
      exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ha,h⟩))
    calc
      _ ≤ D * (#(A \ P) + #(P \ Q)) :=
        Nat.mul_le_mul_left _ ((card_le_card ss).trans (card_union_le _ _))
      _ ≤ _ := by rw [mul_add,two_mul]; exact Nat.add_le_add badP badQ
  · have hS : t * #S ≤ D * 2 * #A := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < t)
      convert sizeS using 1 <;> ring
    calc
      _ ≤ t * (#S + #T) := Nat.mul_le_mul_left _ (card_union_le _ _)
      _ ≤ D*2*#A + D*2*#A := by
        rw [mul_add]
        exact Nat.add_le_add hS (sizeT.trans (Nat.mul_le_mul_left _ (card_le_card pa)))
      _ = _ := by ring
  · intro p hp hu
    have hq : p ∈ Q := (mem_union.mp hp).resolve_right hu
    obtain ⟨l,hl,k,hk,ne⟩ := one_lt_card.mp (mem_filter.mp hq).2
    have both (i) (hi : i ∈ (M p).filter fun j => g p j ∈ T) :
        f p i ∈ U ∧ g p i ∈ U ∧ f p i ≠ g p i ∧ p ∈ line[ℝ,f p i,g p i] ∧
          line[ℝ,f p i,g p i] = i := by
      obtain ⟨hm,ht'⟩ := mem_filter.mp hi
      obtain ⟨hl',hs⟩ := mem_filter.mp hm
      obtain ⟨hne,he⟩ := (hfg p i hl').2.2.2.2
      exact ⟨mem_union.mpr (.inl hs),mem_union.mpr (.inr ht'),hne,
        he.symm ▸ (info p i hl').2,he⟩
    obtain ⟨hx,hy,lne,pl,el⟩ := both l hl
    obtain ⟨hz,hw,kne,pk,ek⟩ := both k hk
    exact ⟨_,hx,_,hy,_,hz,_,hw,lne,kne,pl,pk,by rw [el,ek]; exact ne⟩

private theorem square_budget {D t n b u : ℕ} (ht : 0 < t)
    (hN : n ≤ 4 * D * (t*t)) (hb : n ≤ 2*b) (hu : t*u ≤ 4*D*n) :
    u^2 ≤ 128 * D^3 * b := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
  calc
    _ = (t*u)^2 := (mul_pow _ _ _).symm
    _ ≤ (4*D*n)^2 := Nat.pow_le_pow_left hu _
    _ = 16*D^2*(n*n) := by ring
    _ ≤ 16*D^2*((4*D*(t*t))*(2*b)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hN hb)
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Green69_green_69_variants_elekes_szabo_R1.H2 := by
  intro cover straight c hc
  obtain ⟨D,hD⟩ := exists_nat_gt (max 4 (4 / c))
  have hd : 4 ≤ D := by exact_mod_cast (le_of_lt ((le_max_left _ _).trans_lt hD) : (4:ℝ) ≤ D)
  have pos : 0 < D := by omega
  have cd : 4 ≤ c * (D : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans hD.le)
  obtain ⟨n₀,go⟩ := straight (c/2) (by positivity) (128*D^3)
  refine ⟨1,1,by norm_num,fun _ => ⟨4*D+2*n₀,?_⟩⟩
  intro A big lines _ _ _ rich localdeg
  let t := Nat.sqrt (#A / D)
  have ht : 2 ≤ t := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le pos).mpr (by omega))
  have low : t*t*D ≤ #A := (Nat.le_div_iff_mul_le pos).mp (Nat.sqrt_le _)
  have high : #A ≤ 4 * D * (t*t) := by
    have sq : #A / D + 1 ≤ (t+1)*(t+1) := Nat.lt_succ_sqrt _
    calc
      _ ≤ D * (#A / D + 1) := (Nat.lt_mul_div_succ _ pos).le
      _ ≤ D * ((2*t)*(2*t)) := Nat.mul_le_mul_left _ (sq.trans (Nat.mul_le_mul
        (by omega : t+1 ≤ 2*t) (by omega : t+1 ≤ 2*t)))
      _ = _ := by ring
  have deg : ∀ p ∈ A, 2 * (t*t) ≤
      ({L ∈ tripleLines A | p ∈ L} : Set (AffineSubspace ℝ (ℝ × ℝ))).ncard := by
    intro p hp
    have ll : (2:ℝ) * (t*t : ℕ) ≤ c * (#A : ℝ) := by
      calc
        _ ≤ (c * D) * (t*t : ℕ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = c * ((t*t*D : ℕ) : ℝ) := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast low) hc.le
    exact_mod_cast ll.trans (localdeg p hp)
  obtain ⟨B,ba,exc,U,ub,small,construction⟩ := compress cover A D t ht deg
  have half : #A ≤ 2 * #B := by
    have := (Nat.mul_le_mul_right #(A \ B) hd).trans exc
    have := card_sdiff_add_card_eq_card ba
    omega
  have bend : AtMostOnLine 3 B :=
    fun T ts hcol => lines T (Subset.trans ts ba) hcol
  have density : c/2 * (#B : ℝ)^2 ≤ (tripleLines B).ncard := by
    have exr : (D:ℝ) * #(A \ B) ≤ 2 * (#A:ℝ) := by exact_mod_cast exc
    have cut : (#(A \ B) : ℝ) ≤ c/2 * #A := by
      have h : 4 * (#(A \ B):ℝ) ≤ c * (2 * (#A:ℝ)) := (mul_le_mul_of_nonneg_right cd (Nat.cast_nonneg #(A \ B))).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left exr hc.le)
      linarith
    have drop : ((tripleLines A).ncard : ℝ) ≤
        (tripleLines B).ncard + (#(A \ B) : ℝ)*#A := by exact_mod_cast loss A B
    have comp : (#B:ℝ) ≤ #A := by exact_mod_cast card_le_card ba
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) comp 2) hc.le
    have hl := mul_le_mul_of_nonneg_right cut (Nat.cast_nonneg #A)
    linarith
  obtain ⟨S,sb,size,cubic⟩ := go B (by omega) bend U ub
    (square_budget (by omega : 0 < t) high half small) construction density
  exact ⟨S,Subset.trans sb ba,size,cubic⟩

end OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R3
