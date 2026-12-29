import OMAReductions.R_Erdos41_erdos_41_R3_H2_R1

-- Credit: @kumagi
-- Source: https://www.erdosproblems.com/41
/-!
A uniform bound on the number of scales with few underpopulated intervals.
All bins have width H. A scale h tests the bins with indices in [h,4h).
-/
namespace OMA.R_Erdos41_erdos_41_R3_H2_R1_H1_R1

open Finset

/-- A bound for the entire weighted addition table, independent of its size. -/
def H1 : Prop := ∀ S : Finset ℕ, Erdos41.NtupleCondition (S : Set ℕ) 3 →
    ∀ H : ℕ, 0 < H → ∀ P : Finset (ℕ × ℕ), (∀ u ∈ P, 0 < u.1 ∧ 0 < u.2) →
    let w := fun i : ℕ => (S ∩ Ico (i*H) ((i+1)*H)).card
    (∑ u ∈ P, w u.1 * w u.2 * w (u.1+u.2)) ≤ 6*H

/-- Remaining finite problem. At each fixed width only a bounded number
of separated scales can have few underpopulated bins. -/
def H2 : Prop := ∀ k N₀ : ℕ, ∃ X : ℕ, N₀ ≤ X ∧
    ∀ S ∈ (Icc 0 X).powerset, 0 ∈ S → Erdos41.NtupleCondition (S : Set ℕ) 3 →
    (∀ H ∈ Icc 1 X, ∀ C ∈ Icc 1 X, ∀ F ∈ (Icc 1 X).powerset,
      (∀ h ∈ F, ∀ g ∈ F, h < g → 2*h ≤ g) →
      (∀ h ∈ F, 4*((Ico h (4*h)).filter fun i =>
        C*h^2*(S ∩ Ico (i*H) ((i+1)*H)).card^3 < H).card ≤ h) →
      F.card ≤ 24*C) →
    ∃ N ∈ Icc N₀ X, k^3 * (S ∩ Icc 1 N).card^3 < N

lemma recover {S : Finset ℕ} (hs : Erdos41.NtupleCondition (S : Set ℕ) 3)
    {a b c x y z : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (ac : a < c) (bc : b < c) (eq : a+b+z = x+y+c)
    (ord : decide (a ≤ b) = decide (x ≤ y)) : (a,b,c) = (x,y,z) := by
  have e : ({a,b,z} : Multiset ℕ) = {x,y,c} := by
    apply hs
    · intro i hi
      simp at hi
      rcases hi with rfl | rfl | rfl <;> assumption
    · intro i hi
      simp at hi
      rcases hi with rfl | rfl | rfl <;> assumption
    · simp
    · simp
    · simpa [add_assoc] using eq
  have cz : c ∈ ({a,b,z} : Multiset ℕ) := by rw [e]; simp
  have ax : a ∈ ({x,y,c} : Multiset ℕ) := by rw [← e]; simp
  simp at cz ax
  simp at ord
  exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))

theorem H1_holds : H1 := by
  intro S hs H hH P hP
  let B := fun i => S ∩ Ico (i*H) ((i+1)*H)
  let T := fun u : ℕ × ℕ => B u.1 ×ˢ (B u.2 ×ˢ B (u.1+u.2))
  have index {i x : ℕ} (hx : x ∈ B i) : x / H = i := by
    obtain ⟨l,r⟩ := mem_Ico.mp (mem_inter.mp hx).2
    exact Nat.div_eq_of_lt_le l r
  have dis : (P : Set (ℕ × ℕ)).PairwiseDisjoint T := by
    intro u _ v _ ne
    apply disjoint_left.mpr
    intro t h1 h2
    obtain ⟨a,d⟩ := mem_product.mp h1
    obtain ⟨b,e⟩ := mem_product.mp h2
    exact ne (Prod.ext ((index a).symm.trans (index b))
      ((index (mem_product.mp d).1).symm.trans (index (mem_product.mp e).1)))
  let U := P.biUnion T
  have spec {a b c : ℕ} (ht : (a,b,c) ∈ U) :
      a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a < c ∧ b < c ∧ c ≤ a+b+H ∧ a+b+H < c+3*H := by
    obtain ⟨⟨i,j⟩, hij, h⟩ := mem_biUnion.mp ht
    obtain ⟨pi,pj⟩ := hP _ hij
    change 0 < i at pi
    change 0 < j at pj
    simp only [T, B, mem_product, mem_inter, mem_Ico] at h
    obtain ⟨⟨ha,al,au⟩, ⟨hb,bl,bu⟩, hc,cl,cu⟩ := h
    simp only [add_mul, one_mul] at au bu cl cu
    have := Nat.le_mul_of_pos_left H pi
    have := Nat.le_mul_of_pos_left H pj
    exact ⟨ha,hb,hc,by omega,by omega,by omega,by omega⟩
  have count : U.card ≤ ((range (3*H)) ×ˢ (univ : Finset Bool)).card := by
    refine card_le_card_of_injOn (fun t => (t.1+t.2.1+H-t.2.2, decide (t.1 ≤ t.2.1))) ?_ ?_
    · rintro ⟨a,b,c⟩ ht
      obtain ⟨_,_,_,_,_,_,up⟩ := spec ht
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp; omega), mem_univ _⟩
    · rintro ⟨a,b,c⟩ ht ⟨x,y,z⟩ hu e
      obtain ⟨ha,hb,hc,ac,bc,lo,_⟩ := spec ht
      obtain ⟨hx,hy,hz,_,_,lo',_⟩ := spec hu
      simp only [Prod.mk.injEq] at e
      exact recover hs ha hb hc hx hy hz ac bc (by omega) e.2
  change (P.biUnion T).card ≤ _ at count
  rw [card_biUnion dis, card_product, card_range, show (univ : Finset Bool).card = 2 by decide] at count
  simpa only [T, B, card_product, ← mul_assoc, show 3*H*2 = 6*H by omega] using count

/-- Each exceptional index can spoil at most h pairs in each of the
three positions. The third position is encoded by (first index, sum). -/
lemma square_mass (H C h : ℕ) (ph : 0 < h) (w : ℕ → ℕ)
    (few : 4*((Ico h (4*h)).filter fun i => C*h^2*(w i)^3 < H).card ≤ h) :
    H ≤ 4*C*∑ u ∈ Ico h (2*h) ×ˢ Ico h (2*h), w u.1 * w u.2 * w (u.1+u.2) := by
  let D := (Ico h (4*h)).filter fun i => C*h^2*(w i)^3 < H
  let X := Ico h (2*h)
  let P := X ×ˢ X
  let E := (D ×ˢ X) ∪ (X ×ˢ D) ∪ ((X ×ˢ D).image fun z => (z.1,z.2-z.1))
  let W := fun u : ℕ × ℕ => w u.1 * w u.2 * w (u.1+u.2)
  have cx : X.card = h := by unfold X; rw [Nat.card_Ico]; omega
  have ce : E.card ≤ 3*h*D.card := by
    calc
      E.card ≤ (D ×ˢ X ∪ X ×ˢ D).card + (X ×ˢ D).card :=
        (card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)
      _ ≤ (D ×ˢ X).card + (X ×ˢ D).card + (X ×ˢ D).card :=
        Nat.add_le_add (card_union_le _ _) le_rfl
      _ = _ := by simp only [card_product, cx]; ring
  have size : h^2 ≤ 4*(P \ E).card := by
    have cover : P ⊆ (P \ E) ∪ E := by
      intro u hu
      by_cases e : u ∈ E
      · exact mem_union_right _ e
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hu, e⟩)
    have pc : P.card = h^2 := by rw [show P = X ×ˢ X from rfl, card_product, cx, sq]
    have tot := (card_le_card cover).trans (card_union_le _ _)
    change 4*D.card ≤ h at few
    nlinarith [Nat.mul_le_mul_left h few]
  have mass : (P \ E).card * H ≤ C*h^2 * ∑ u ∈ P, W u := by
    calc
      _ = ∑ _u ∈ P \ E, H := by simp
      _ ≤ ∑ u ∈ P \ E, C*h^2 * W u := by
        apply sum_le_sum
        rintro ⟨i,j⟩ hu
        obtain ⟨mem, clean⟩ := mem_sdiff.mp hu
        obtain ⟨hi, hj⟩ := mem_product.mp mem
        obtain ⟨il,iu⟩ := mem_Ico.mp hi
        obtain ⟨jl,ju⟩ := mem_Ico.mp hj
        change h ≤ i at il
        change h ≤ j at jl
        change i < 2*h at iu
        change j < 2*h at ju
        have good (t : ℕ) (l : h ≤ t) (u : t < 4*h) (nd : t ∉ D) :
            H ≤ C*h^2*(w t)^3 := by
          by_contra! lt
          exact nd (mem_filter.mpr ⟨mem_Ico.mpr ⟨l,u⟩, lt⟩)
        have a := good i il (by omega) (fun d =>
          clean (mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨d,hj⟩))))
        have b := good j jl (by omega) (fun d =>
          clean (mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hi,d⟩))))
        have c := good (i+j) (by omega) (by omega) (fun d =>
          clean (mem_union_right _ (mem_image.mpr ⟨(i,i+j),mem_product.mpr ⟨hi,d⟩,
            by simp⟩)))
        let t := min (min (w i) (w j)) (w (i+j))
        have ht : H ≤ C*h^2*t^3 := by
          unfold t
          simp only [min_def]
          split_ifs <;> assumption
        refine ht.trans (Nat.mul_le_mul_left _ ?_)
        change t^3 ≤ w i * w j * w (i+j)
        rw [pow_succ, sq]
        exact Nat.mul_le_mul (Nat.mul_le_mul
          ((min_le_left _ _).trans (min_le_left _ _))
          ((min_le_left _ _).trans (min_le_right _ _))) (min_le_right _ _)
      _ ≤ ∑ u ∈ P, C*h^2 * W u :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)
      _ = _ := (mul_sum _ _ _).symm
  apply Nat.le_of_mul_le_mul_left _ (show 0 < h^2 by positivity)
  change h^2*H ≤ h^2 * (4*C * ∑ u ∈ P, W u)
  calc
    _ ≤ 4*(P \ E).card*H := Nat.mul_le_mul_right _ size
    _ = 4*((P \ E).card*H) := by ring
    _ ≤ 4*(C*h^2 * ∑ u ∈ P, W u) := Nat.mul_le_mul_left _ mass
    _ = _ := by ring

/-- At a common width H the bound is uniform over all separated
families of scales, including arbitrary subsequences of powers of two. -/
theorem scarcity (pack : H1) (S : Finset ℕ) (hs : Erdos41.NtupleCondition (S : Set ℕ) 3)
    (H C : ℕ) (pos : 0 < H) (F : Finset ℕ) (hp : ∀ h ∈ F, 0 < h)
    (sep : ∀ h ∈ F, ∀ g ∈ F, h < g → 2*h ≤ g)
    (few : ∀ h ∈ F, 4*((Ico h (4*h)).filter fun i =>
        C*h^2*(S ∩ Ico (i*H) ((i+1)*H)).card^3 < H).card ≤ h) :
    F.card ≤ 24*C := by
  let R := fun h : ℕ => Ico h (2*h) ×ˢ Ico h (2*h)
  let w := fun i : ℕ => (S ∩ Ico (i*H) ((i+1)*H)).card
  let W := fun u : ℕ × ℕ => w u.1 * w u.2 * w (u.1+u.2)
  have dis : (F : Set ℕ).PairwiseDisjoint R := by
    intro h hh g hg ne
    apply disjoint_left.mpr
    intro u uh ug
    obtain ⟨l,r⟩ := mem_Ico.mp (mem_product.mp uh).1
    obtain ⟨l',r'⟩ := mem_Ico.mp (mem_product.mp ug).1
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact r.not_ge ((sep h hh g hg lt).trans l')
    · exact r'.not_ge ((sep g hg h hh gt).trans l)
  have bd : (∑ u ∈ F.biUnion R, W u) ≤ 6*H := by
    apply pack S hs H pos
    intro u hu
    obtain ⟨h,hh,hmem⟩ := mem_biUnion.mp hu
    obtain ⟨a,b⟩ := mem_product.mp hmem
    exact ⟨(hp h hh).trans_le (mem_Ico.mp a).1, (hp h hh).trans_le (mem_Ico.mp b).1⟩
  rw [sum_biUnion dis] at bd
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    F.card * H = ∑ _h ∈ F, H := by simp
    _ ≤ ∑ h ∈ F, 4*C * ∑ u ∈ R h, W u :=
      sum_le_sum (fun h hh => square_mass H C h (hp h hh) w (few h hh))
    _ = 4*C * ∑ h ∈ F, ∑ u ∈ R h, W u := (mul_sum _ _ _).symm
    _ ≤ 4*C*(6*H) := Nat.mul_le_mul_left _ bd
    _ = 24*C*H := by ring

theorem main : H1 → H2 → OMA.R_Erdos41_erdos_41_R3_H2_R1.H1 := by
  classical
  intro pack residual A hz ha _ k N₀
  obtain ⟨X, _, hx⟩ := residual k N₀
  let S := (Icc 0 X).filter (· ∈ A)
  have sub : S ⊆ Icc 0 X := filter_subset _ _
  have z : 0 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, hz⟩
  have hs : Erdos41.NtupleCondition (S : Set ℕ) 3 := by
    intro I J hi hj
    exact ha I J (fun x h => (mem_filter.mp (hi x h)).2)
      (fun x h => (mem_filter.mp (hj x h)).2)
  obtain ⟨N, hn, small⟩ := hx S (mem_powerset.mpr sub) z hs
    (fun H hH C _ F hF => scarcity pack S hs H C (mem_Icc.mp hH).1 F
      (fun _ hh => (mem_Icc.mp (mem_powerset.mp hF hh)).1))
  obtain ⟨low, up⟩ := mem_Icc.mp hn
  have eq : A ∩ Set.Icc 1 N = ((S ∩ Icc 1 N : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, mem_coe, mem_inter, S, mem_filter, mem_Icc]
    exact ⟨fun h => ⟨⟨⟨Nat.zero_le _, h.2.2.trans up⟩, h.1⟩, h.2⟩,
      fun h => ⟨h.1.2,h.2⟩⟩
  exact ⟨N, low, by rwa [eq, Set.ncard_coe_finset]⟩

end OMA.R_Erdos41_erdos_41_R3_H2_R1_H1_R1
