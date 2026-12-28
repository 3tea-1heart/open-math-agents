import OMAReductions.R_Erdos604_erdos_604_variants_average_R1

-- Reduction Erdos604.erdos_604.variants.average.R1.H1.R1 of step Erdos604.erdos_604.variants.average.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos604_erdos_604_variants_average_R1_H1_R1

open Finset Filter
open scoped Classical EuclideanGeometry

/-- On the segments with fewer than n/L translates, find one segment of
low degree in every dense subfamily. Count only equal lengths at the same
pin for which more than L points witness the tie. This includes self ties. -/
def H1 : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², A.card = n →
    let M := A.offDiag.sup fun p => (A.filter fun x => dist p.2 x = dist p.1 x).card
    let L := (Real.log n).sqrt
    let T := fun v => (A.offDiag.filter fun p => p.2 - p.1 = v).card
    L < (M : ℝ) + 1 → M ^ 2 ≤ n →
    let S := A.offDiag.filter fun p => (T (p.2 - p.1) : ℝ) * L < n
    let m := fun u v => (A.filter fun x => dist u x = dist v x).card
    let g := fun p : ℝ² × ℝ² => (p.1,dist p.2 p.1)
    ∀ Y ⊆ S, n^2 < 16*Y.card → ∃ p ∈ Y,
      ((Y.filter fun q => g q = g p ∧ L < (m p.2 q.2 : ℝ)).card : ℝ) ≤ C*L

/-- A question on small difference sets. Choose nonzero displacement vectors
with a large sum of the given weights. Apart from the occupancy condition,
the input is just the multiset of differences. One vector per length gives
its full multiplicity. Multiple vectors can contribute at the same length. -/
def H2 : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², A.card ≤ n → n ≤ 2*A.card →
    let M := A.offDiag.sup fun p => (A.filter fun x => dist p.2 x = dist p.1 x).card
    let L := (Real.log n).sqrt
    let T := fun v => (A.offDiag.filter fun p => p.2 - p.1 = v).card
    let U := A.offDiag.image (fun p => p.2-p.1)
    M^2 ≤ n → (U.card : ℝ) ≤ 3*(n:ℝ)*L^2 →
    ∃ F ⊆ U,
      (n:ℝ)^2 ≤ C*L*∑ v ∈ F, (T v : ℝ)^2 /
        ((T v : ℝ)+((∑ w ∈ F with w ≠ v ∧ ‖w‖ = ‖v‖, min (T v) (min (T w) (T (w-v))) : ℕ) : ℝ))


variable {V : Type*} [NormedAddCommGroup V] [DecidableEq V]

/- A pin and a radius contribute one in total when each incident segment
   is weighted by the reciprocal of its class size. -/
lemma harmonic {α : Type*} (S : Finset α) (m : α → ℕ)
    (h : ∀ x ∈ S, 0 < m x) :
    (S.card : ℝ)^2 ≤ (∑ x ∈ S, (m x : ℝ)) * ∑ x ∈ S, (m x : ℝ)⁻¹ := by
  let r := fun x => Real.sqrt (m x : ℝ)
  have cs := sum_mul_sq_le_sq_mul_sq S r (fun x => (r x)⁻¹)
  have c : (∑ x ∈ S, r x * (r x)⁻¹) = ∑ _ ∈ S, (1 : ℝ) := by
    apply sum_congr rfl
    intro x hx
    have hp : 0 < (m x : ℝ) := by exact_mod_cast h x hx
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne'
  have sq : ∀ x, r x ^ 2 = (m x : ℝ) := fun x => Real.sq_sqrt (by positivity)
  rw [c] at cs
  simpa only [sq,inv_pow,sum_const,nsmul_eq_mul,mul_one] using cs

lemma harmonic_sum {α β : Type*} [DecidableEq β] (S : Finset α) (g : α → β) :
    (∑ x ∈ S, (((S.filter fun y => g y = g x).card : ℝ))⁻¹) =
      ((S.image g).card : ℝ) := by
  let m := fun y => (S.filter fun x => g x = y).card
  have h : ∀ x ∈ S, g x ∈ S.image g := fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to' h (fun y => (m y : ℝ)⁻¹)]
  suffices e : (∑ y ∈ S.image g, ∑ x ∈ S with g x = y, (m y : ℝ)⁻¹) =
      ∑ _ ∈ S.image g, (1 : ℝ) by simpa using e
  apply sum_congr rfl
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have hp : 0 < m (g x) := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  rw [sum_const,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hp.ne')

/- Common origins of v and w inject into copies of w-v, by joining
   the two endpoints. Also use the individual counts of v and w. -/
lemma overlap_cost (A : Finset V) {v w : V} (ne : v ≠ w) :
    (A.offDiag.filter fun p => p.2-p.1 = v ∧ p.1+w ∈ A).card ≤
      (A.offDiag.filter fun p => p.2-p.1 = w-v).card := by
  apply card_le_card_of_injOn (fun p => (p.2, p.1+w))
  · intro p hp
    obtain ⟨h,e,m⟩ := mem_filter.mp hp
    have ev := sub_eq_iff_eq_add'.mp e
    have nw : p.2 ≠ p.1+w := by
      rw [ev]
      exact fun j => ne (add_left_cancel j)
    refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨(mem_offDiag.mp h).2.1,m,nw⟩,?_⟩
    change p.1+w-p.2 = w-v
    rw [ev]
    abel
  · intro a ha b hb eq
    exact Prod.ext (add_right_cancel (congrArg Prod.snd eq)) (congrArg Prod.fst eq)

lemma overlap_min (A : Finset V) {v w : V} (ne : w ≠ v) (hn : ‖w‖ = ‖v‖) :
    let T := fun u => (A.offDiag.filter fun p => p.2-p.1 = u).card
    (A.offDiag.filter fun p => p.2-p.1 = v ∧ p.1+w ∈ A).card ≤
      min (T v) (min (T w) (T (w-v))) := by
  intro T
  refine le_min ?_ (le_min ?_ (overlap_cost A ne.symm))
  · apply card_le_card
    intro p hp
    have h := mem_filter.mp hp
    exact mem_filter.mpr ⟨h.1,h.2.1⟩
  · have hw : w ≠ 0 := by
      intro h
      rw [h,norm_zero] at hn
      exact ne (h.trans (norm_eq_zero.mp hn.symm).symm)
    apply card_le_card_of_injOn (fun p => (p.1,p.1+w))
    · intro p hp
      obtain ⟨h,_,m⟩ := mem_filter.mp hp
      have np : p.1 ≠ p.1+w := by
        intro he
        exact hw (add_left_cancel (show p.1+w = p.1+0 by rw [add_zero]; exact he.symm))
      refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨(mem_offDiag.mp h).1,m,np⟩,?_⟩
      exact add_sub_cancel_left p.1 w
    · rintro ⟨a,b⟩ h ⟨c,d⟩ k eq
      have e : a = c := (Prod.mk.inj eq).1
      subst c
      have f : b-a = d-a := (mem_filter.mp h).2.1.trans (mem_filter.mp k).2.1.symm
      exact Prod.ext rfl (sub_left_injective f)

lemma same_pin (A : Finset V) (F : Finset V) (p : V × V) :
    let E := A.offDiag.filter fun q => q.2 - q.1 ∈ F
    let v := p.2 - p.1
    (E.filter fun q => (q.1, dist q.2 q.1) = (p.1, dist p.2 p.1)).card ≤
      1 + ∑ w ∈ F with w ≠ v ∧ ‖w‖ = ‖v‖, if p.1 + w ∈ A then 1 else 0 := by
  intro E v
  let B := (F.filter fun w => w ≠ v ∧ ‖w‖ = ‖v‖).filter fun w => p.1 + w ∈ A
  rw [← card_filter]
  apply le_trans (b := (insert v B).card)
  · apply card_le_card_of_injOn (fun q => q.2 - q.1)
    · intro q hq
      obtain ⟨h,eq⟩ := mem_filter.mp hq
      obtain ⟨he,mem⟩ := mem_filter.mp h
      have e := (Prod.mk.inj eq).1
      have r := (Prod.mk.inj eq).2
      rw [dist_eq_norm,dist_eq_norm] at r
      by_cases same : q.2 - q.1 = v
      · exact mem_insert.mpr (Or.inl same)
      · apply mem_insert_of_mem
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem,same,r⟩,?_⟩
        rw [← e,add_sub_cancel]
        exact (mem_offDiag.mp he).2.1
    · intro a ha b hb eq
      have e : a.1 = b.1 := (congrArg Prod.fst (mem_filter.mp ha).2).trans
        (congrArg Prod.fst (mem_filter.mp hb).2).symm
      change a.2 - a.1 = b.2 - b.1 at eq
      rw [e] at eq
      exact Prod.ext e (sub_left_injective eq)
  · rw [add_comm]
    exact card_insert_le _ _

lemma row (A : Finset V) (F : Finset V) (v : V) :
    let E := A.offDiag.filter fun p => p.2-p.1 ∈ F
    let T := fun u => (A.offDiag.filter fun p => p.2-p.1 = u).card
    let g := fun p : V × V => (p.1,dist p.2 p.1)
    (∑ p ∈ A.offDiag with p.2-p.1 = v, (E.filter fun q => g q = g p).card) ≤
      T v + ∑ w ∈ F with w ≠ v ∧ ‖w‖ = ‖v‖, min (T v) (min (T w) (T (w-v))) := by
  intro E T g
  let S := A.offDiag.filter fun p => p.2-p.1 = v
  let B := F.filter fun w => w ≠ v ∧ ‖w‖ = ‖v‖
  have each (p : V × V) (hp : p ∈ S) :
      (E.filter fun q => g q = g p).card ≤ 1 + ∑ w ∈ B, if p.1+w ∈ A then 1 else 0 := by
    have r := same_pin A F p
    dsimp only at r
    rw [(mem_filter.mp hp).2] at r
    exact r
  have total := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_comm] at total
  apply total.trans
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro w hw
  rw [← card_filter]
  dsimp only [S]
  rw [filter_filter]
  exact overlap_min A (mem_filter.mp hw).2.1 (mem_filter.mp hw).2.2

lemma share {α : Type*} (S : Finset α) (m : α → ℕ) (a : ℕ)
    (h : ∀ x ∈ S, 0 < m x) (b : (∑ x ∈ S, m x) ≤ S.card+a) :
    (S.card : ℝ)^2 / ((S.card : ℝ) + a) ≤ ∑ x ∈ S, (m x : ℝ)⁻¹ := by
  by_cases e : S = ∅
  · simp [e]
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  have lim : (∑ x ∈ S, (m x : ℝ)) ≤ (S.card : ℝ)+a := by exact_mod_cast b
  rw [div_le_iff₀ (by positivity : 0 < (S.card : ℝ)+a),mul_comm _ ((S.card : ℝ)+a)]
  exact (harmonic S m h).trans (mul_le_mul_of_nonneg_right lim (by positivity))

/- Apply Cauchy-Schwarz separately to the copies of each displacement.
   Restricting to F lets us omit vectors whose overlap costs are high. -/
lemma score (A : Finset V) (F : Finset V) :
    let T := fun u => (A.offDiag.filter fun p => p.2-p.1 = u).card
    (∑ v ∈ F, (T v : ℝ)^2 /
      ((T v : ℝ)+((∑ w ∈ F with w ≠ v ∧ ‖w‖ = ‖v‖, min (T v) (min (T w) (T (w-v))) : ℕ) : ℝ))) ≤
      ((A.offDiag.image (fun p => (p.1,dist p.2 p.1))).card : ℝ) := by
  intro T
  let d := fun p : V × V => p.2-p.1
  let g := fun p : V × V => (p.1,dist p.2 p.1)
  let E := A.offDiag.filter fun p => d p ∈ F
  let m := fun p => (E.filter fun q => g q = g p).card
  have cap : (E.image g).card ≤ (A.offDiag.image g).card :=
    card_le_card (image_subset_image (filter_subset _ _))
  calc
    _ ≤ ∑ v ∈ F, ∑ p ∈ A.offDiag with d p = v, (m p : ℝ)⁻¹ := by
      apply sum_le_sum
      intro v hv
      apply share _ m _ _ (row A F v)
      intro p hp
      obtain ⟨h,e⟩ := mem_filter.mp hp
      exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨h,by change p.2-p.1 ∈ F; rw [e]; exact hv⟩,rfl⟩⟩
    _ = ∑ p ∈ E, (m p : ℝ)⁻¹ :=
      sum_fiberwise_eq_sum_filter A.offDiag F d (fun p => (m p : ℝ)⁻¹)
    _ = ((E.image g).card : ℝ) := harmonic_sum E g
    _ ≤ _ := by exact_mod_cast cap

lemma pin_sum (A : Finset V) :
    (A.offDiag.image (fun p => (p.1, dist p.2 p.1))).card =
      ∑ x ∈ A, ((A.erase x).image fun y => dist y x).card := by
  let P := A.offDiag.image (fun p => (p.1, dist p.2 p.1))
  have h : Set.MapsTo Prod.fst (P : Set (V × ℝ)) (A : Set V) := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    exact (mem_offDiag.mp hp).1
  change P.card = _
  rw [card_eq_sum_card_fiberwise h]
  apply sum_congr rfl
  intro x hx
  have e : (P.filter fun z => z.1 = x) =
      (((A.erase x).image fun y => dist y x).image fun r => (x,r)) := by
    ext ⟨w,r⟩
    constructor
    · intro hz
      obtain ⟨hs,hw⟩ := mem_filter.mp hz
      obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp hs
      change w = x at hw
      have hax : a = x := (congrArg Prod.fst eq).trans hw
      subst w
      subst a
      obtain ⟨_,hb,hne⟩ := mem_offDiag.mp hab
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_erase.mpr ⟨hne.symm,hb⟩),eq⟩
    · intro hz
      obtain ⟨r,hr,eq⟩ := mem_image.mp hz
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
      obtain ⟨ne,h⟩ := mem_erase.mp hb
      rw [← eq]
      exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,b),mem_offDiag.mpr ⟨hx,h,ne.symm⟩,rfl⟩,rfl⟩
  rw [e]
  exact card_image_of_injOn (fun _ _ _ _ eq => congrArg Prod.snd eq)

/- The collision estimate in the parent reduction by @zarnab222-dev
   suggests counting fibers of the joint pin and radius map on subsets. -/
lemma collisions {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) :
    S.card ^ 2 ≤ (S.image f).card *
      ∑ p ∈ S, (S.filter fun q => f q = f p).card := by
  let B := S.image f
  let m := fun b => (S.filter fun p => f p = b).card
  have h : ∀ p ∈ S, f p ∈ B := fun p hp => mem_image_of_mem _ hp
  have cs := sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℕ)) m
  have count : S.card = ∑ b ∈ B, m b := card_eq_sum_card_image f S
  have e : (∑ p ∈ S, m (f p)) = ∑ b ∈ B, m b ^ 2 := by
    rw [← sum_fiberwise_of_maps_to' h m]
    simp only [sum_const,smul_eq_mul,m,pow_two]
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, ← count, ← e] at cs
  exact cs

/- Keep the removed vertices. Counting incident ties at removal bounds
   all ordered ties within this set, even for a relation with loops. -/
lemma peel {α : Type*} (R : α → α → Prop) [∀ x, DecidablePred (R x)]
    (sym : ∀ x y, R x y → R y x) (b : ℕ) (c : ℝ) (X : Finset α)
    (step : ∀ Y ⊆ X, b < 16*Y.card → ∃ x ∈ Y, ((Y.filter (R x)).card : ℝ) ≤ c) :
    ∃ U ⊆ X, 16*X.card ≤ 16*U.card+b ∧
      (∑ x ∈ U, ((U.filter (R x)).card : ℝ)) ≤ 2*c*U.card := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases big : b < 16*X.card
    · obtain ⟨x,hx,small⟩ := step X (Subset.refl X) big
      obtain ⟨Y,sub,hsize,hcost⟩ := ih (X.erase x) (erase_ssubset hx)
        (fun Z hz => step Z (hz.trans (erase_subset x X)))
      have no : x ∉ Y := fun h => (mem_erase.mp (sub h)).1 rfl
      have inside : insert x Y ⊆ X := insert_subset hx (sub.trans (erase_subset x X))
      refine ⟨insert x Y,inside,?_,?_⟩
      · rw [card_insert_of_notMem no]
        have h := card_erase_add_one hx
        omega
      have e (y : α) (hy : y ∈ Y) :
          (((insert x Y).filter (R y)).card : ℝ) ≤
            (Y.filter (R y)).card + if R x y then 1 else 0 := by
        rw [filter_insert]
        split
        · rename_i h
          rw [if_pos (sym y x h)]
          exact_mod_cast card_insert_le _ _
        · exact le_add_of_nonneg_right (by split <;> simp)
      have sum := sum_le_sum e
      rw [sum_add_distrib] at sum
      have cnt : (∑ y ∈ Y, if R x y then (1:ℝ) else 0) ≤ c := by
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        apply le_trans _ small
        exact_mod_cast card_le_card (filter_subset_filter (R x) (sub.trans (erase_subset x X)))
      have part : (((insert x Y).filter (R x)).card : ℝ) ≤ c :=
        le_trans (by exact_mod_cast card_le_card (filter_subset_filter (R x) inside)) small
      rw [sum_insert no,card_insert_of_notMem no,Nat.cast_add,Nat.cast_one]
      linarith only [part,sum,cnt,hcost]
    · exact ⟨∅,empty_subset _,by simp; omega,by simp⟩

/- A tie projects to its two endpoints. The remaining choice of pin has
   at most L possibilities on a lightly occupied perpendicular bisector. -/
lemma light_axes (A : Finset V) (S : Finset (V × V)) (sub : S ⊆ A.offDiag)
    (L : ℝ) (lp : 0 ≤ L) :
    let m := fun u v : V => (A.filter fun x => dist u x = dist v x).card
    let g := fun p : V × V => (p.1,dist p.2 p.1)
    (∑ p ∈ S, ((S.filter fun q => g q = g p ∧ (m p.2 q.2 : ℝ) ≤ L).card : ℝ)) ≤
      (A.card : ℝ)^2 * L := by
  intro m g
  let R := fun p q => g q = g p ∧ (m p.2 q.2 : ℝ) ≤ L
  let X := (S ×ˢ S).filter fun z => R z.1 z.2
  let f := fun z : (V × V) × (V × V) => (z.1.2,z.2.2)
  have eq : X.card = ∑ p ∈ S, (S.filter (R p)).card := by
    simp only [X,card_filter,sum_product]
  have h : Set.MapsTo f (X : Set ((V × V) × (V × V))) ↑(A ×ˢ A) := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hz).1
    exact mem_product.mpr ⟨(mem_offDiag.mp (sub ha)).2.1,(mem_offDiag.mp (sub hb)).2.1⟩
  have part (a : V × V) (ha : a ∈ A ×ˢ A) :
      ((X.filter fun z => f z = a).card : ℝ) ≤ L := by
    by_cases thin : (m a.1 a.2 : ℝ) ≤ L
    · apply le_trans _ thin
      suffices c : (X.filter fun z => f z = a).card ≤ m a.1 a.2 by exact_mod_cast c
      apply card_le_card_of_injOn (fun z => z.1.1)
      · intro z hz
        obtain ⟨hx,e⟩ := mem_filter.mp hz
        obtain ⟨hh,he,_⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨(mem_offDiag.mp (sub (mem_product.mp hh).1)).1,?_⟩
        rw [← e]
        obtain ⟨h1,h2⟩ := Prod.mk.inj he
        change dist z.1.2 z.1.1 = dist z.2.2 z.1.1
        rw [← h2,h1]
      · intro z hz t ht same
        have e := (mem_filter.mp hz).2.trans (mem_filter.mp ht).2.symm
        have y := (Prod.mk.inj (mem_filter.mp (mem_filter.mp hz).1).2.1).1
        have x := (Prod.mk.inj (mem_filter.mp (mem_filter.mp ht).1).2.1).1
        exact Prod.ext (Prod.ext same (Prod.mk.inj e).1)
          (Prod.ext (y.trans (same.trans x.symm)) (Prod.mk.inj e).2)
    · have zero : (X.filter fun z => f z = a) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨h,e⟩ := mem_filter.mp hz
        apply thin
        rw [← e]
        exact (mem_filter.mp h).2.2
      simpa [zero] using lp
  have sum := sum_le_sum part
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,← pow_two] at sum
  rw [← Nat.cast_sum,← eq,card_eq_sum_card_fiberwise h,Nat.cast_sum]
  exact sum

lemma few_ties (A : Finset V) (X : Finset (V × V)) (sub : X ⊆ A.offDiag)
    (L C : ℝ) (lp : 0 ≤ L) (cp : 0 ≤ C) (big : A.card^2 < 8*X.card) :
    let m := fun u v : V => (A.filter fun x => dist u x = dist v x).card
    let g := fun p : V × V => (p.1,dist p.2 p.1)
    let R := fun p q => g q = g p ∧ L < (m p.2 q.2 : ℝ)
    (∀ Y ⊆ X, A.card^2 < 16*Y.card → ∃ p ∈ Y, ((Y.filter (R p)).card : ℝ) ≤ C*L) →
    (A.card : ℝ)^2 ≤ 256*(2*C+1)*L*
      ((A.offDiag.image (fun p => (p.1,dist p.2 p.1))).card : ℝ) := by
  intro m g R step
  have sym (p q : V × V) (h : R p q) : R q p := by
    have sw : m q.2 p.2 = m p.2 q.2 := by
      dsimp [m]
      congr 1
      ext
      simp only [mem_filter,eq_comm]
    exact ⟨h.1.symm,by rw [sw]; exact h.2⟩
  obtain ⟨S,ss,keep,cost⟩ := peel R sym (A.card^2) (C*L) X step
  have ins := ss.trans sub
  have small : S.card ≤ A.card^2 := by
    apply (card_le_card ins).trans
    rw [offDiag_card,pow_two]
    omega
  have lower : A.card^2 < 16*S.card := by omega
  have low := light_axes A S ins L lp
  let B := (A.offDiag.image g).card
  let e := ∑ p ∈ S, (S.filter fun q => g q = g p).card
  have add (p : V × V) (hp : p ∈ S) :
      ((S.filter fun q => g q = g p).card : ℝ) =
        ((S.filter (R p)).card : ℝ) +
        ((S.filter fun q => g q = g p ∧ (m p.2 q.2 : ℝ) ≤ L).card : ℝ) := by
    have k := card_filter_add_card_filter_not (s := S.filter fun q => g q = g p)
      (fun q => L < (m p.2 q.2 : ℝ))
    simp only [filter_filter,not_lt] at k
    exact_mod_cast k.symm
  have up : (e:ℝ) ≤ (2*C+1)*L*(A.card:ℝ)^2 := by
    dsimp only [e]
    rw [Nat.cast_sum,sum_congr rfl add,sum_add_distrib]
    have b : (S.card : ℝ) ≤ (A.card : ℝ)^2 := by exact_mod_cast small
    have h := add_le_add (cost.trans (mul_le_mul_of_nonneg_left b (by positivity))) low
    exact h.trans_eq (by ring)
  have cs : (S.card : ℝ)^2 ≤ (B:ℝ)*e := by
    have inc : (S.image g).card ≤ B := card_le_card (image_subset_image ins)
    have nat : S.card^2 ≤ B*e := (collisions S g).trans (Nat.mul_le_mul_right _ inc)
    exact_mod_cast nat
  have base : (A.card : ℝ)^2 < 16*S.card := by exact_mod_cast lower
  have sq := pow_le_pow_left₀ (sq_nonneg _) base.le 2
  have lim := cs.trans (mul_le_mul_of_nonneg_left up (by positivity))
  have ap : 0 < A.card := by
    by_contra! h
    have : A.card = 0 := by omega
    rw [this] at small
    have z : S.card ≤ 0 := small
    omega
  apply le_of_mul_le_mul_left _ (show 0 < (A.card:ℝ)^2 by positivity)
  change (A.card:ℝ)^2*(A.card:ℝ)^2 ≤ (A.card:ℝ)^2*(256*(2*C+1)*L*B)
  nlinarith only [sq,lim]

lemma edge_mass {α : Type*} (A : Finset α) (P : α × α → Prop) [DecidablePred P] :
    (A.offDiag.filter P).card + (A.offDiag.filter fun p => ¬ P p).card + A.card =
      A.card * A.card := by
  rw [card_filter_add_card_filter_not, offDiag_card]
  exact Nat.sub_add_cancel (Nat.le_mul_self _)


lemma mono_pin (A B : Finset V) (sub : B ⊆ A) :
    (B.offDiag.image fun p => (p.1,dist p.2 p.1)).card ≤
      (A.offDiag.image fun p => (p.1,dist p.2 p.1)).card := by
  apply card_le_card
  apply image_subset_image
  intro p hp
  obtain ⟨a,b,e⟩ := mem_offDiag.mp hp
  exact mem_offDiag.mpr ⟨sub a,sub b,e⟩

lemma mono_bisector {V : Type*} [NormedAddCommGroup V] (A B : Finset V) (sub : B ⊆ A) :
    (B.offDiag.sup fun p => (B.filter fun x => dist p.2 x = dist p.1 x).card) ≤
      A.offDiag.sup fun p => (A.filter fun x => dist p.2 x = dist p.1 x).card := by
  apply Finset.sup_le_iff.mpr
  intro p hp
  obtain ⟨a,b,e⟩ := mem_offDiag.mp hp
  have h : p ∈ A.offDiag := mem_offDiag.mpr ⟨sub a,sub b,e⟩
  exact le_trans (card_le_card (filter_subset_filter _ sub)) (le_sup
    (f := fun q : V × V => (A.filter fun x => dist q.2 x = dist q.1 x).card) h)

variable {W : Type*} [AddCommGroup W] [DecidableEq W]

lemma many_starts {α : Type*} (A : Finset α) (D : α → ℕ)
    (lim : ∀ x ∈ A, D x ≤ A.card)
    (mass : 5 * A.card^2 ≤ 6 * ∑ x ∈ A, D x) :
    A.card ≤ 2 * (A.filter fun x => 2*A.card ≤ 3*D x).card := by
  let n := A.card
  let B := A.filter fun x => 2*n ≤ 3*D x
  have each : ∀ x ∈ A, 3 * D x ≤ 2*n + (if 2*n ≤ 3*D x then 1 else 0) * n := by
    intro x hx
    have hn : D x ≤ n := lim x hx
    split <;> omega
  have h := sum_le_sum each
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← sum_mul,← card_filter] at h
  by_cases zero : A.card = 0
  · exact zero ▸ Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero zero)
  dsimp [n] at h
  nlinarith only [mass,h]

/- Two good starting points have many common endpoints. Each such endpoint
   witnesses a different representation of their difference in U-U. -/
lemma common (A U : Finset W) {x y : W}
    (hx : 2*A.card ≤ 3*(A.filter fun z => z-x ∈ U).card)
    (hy : 2*A.card ≤ 3*(A.filter fun z => z-y ∈ U).card) :
    A.card ≤ 3 * ((U ×ˢ U).filter fun p => p.1-p.2 = y-x).card := by
  let X := A.filter fun z => z-x ∈ U
  let Y := A.filter fun z => z-y ∈ U
  have sub : X ∪ Y ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have eq := card_union_add_card_inter X Y
  have big : A.card ≤ 3*(X ∩ Y).card := by
    change 2*A.card ≤ 3*X.card at hx
    change 2*A.card ≤ 3*Y.card at hy
    have sz := card_le_card sub
    omega
  apply big.trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun z => (z-x,z-y))
  · intro z h
    obtain ⟨a,b⟩ := mem_inter.mp h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp a).2,(mem_filter.mp b).2⟩,?_⟩
    change z-x - (z-y) = y-x
    abel
  · intro a _ b _ h
    exact sub_left_injective (Prod.mk.inj h).1

lemma difference_set (A U B : Finset W)
    (large : ∀ x ∈ B, 2*A.card ≤ 3*(A.filter fun z => z-x ∈ U).card) :
    A.card * (B.offDiag.image fun p => p.2-p.1).card ≤ 3*U.card^2 := by
  let V := B.offDiag.image fun p => p.2-p.1
  let d := fun p : W × W => p.1-p.2
  have each : ∀ v ∈ V, A.card ≤ 3*((U ×ˢ U).filter fun p => d p = v).card := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨a,b,_⟩ := mem_offDiag.mp hp
    exact common A U (large _ a) (large _ b)
  have cs := sum_le_sum each
  rw [sum_const,smul_eq_mul, mul_comm V.card, ← mul_sum] at cs
  apply cs.trans
  apply Nat.mul_le_mul_left
  have s := sum_fiberwise_eq_sum_filter (U ×ˢ U) V d (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at s
  rw [s,pow_two, ← card_product]
  exact card_le_card (filter_subset _ _)

lemma density (A U : Finset W) :
    (A.offDiag.filter fun p => p.2-p.1 ∈ U).card ≤
      ∑ x ∈ A, (A.filter fun z => z-x ∈ U).card := by
  let E := A.offDiag.filter fun p => p.2-p.1 ∈ U
  have h : Set.MapsTo Prod.fst (E : Set (W × W)) (A : Set W) :=
    fun p hp => (mem_offDiag.mp (mem_filter.mp hp).1).1
  change E.card ≤ _
  rw [card_eq_sum_card_fiberwise h]
  apply sum_le_sum
  intro x _
  apply card_le_card_of_injOn Prod.snd
  · intro p hp
    obtain ⟨he,hx⟩ := mem_filter.mp hp
    obtain ⟨hh,hm⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_offDiag.mp hh).2.1, by rw [← hx]; exact hm⟩
  · intro a ha b hb eq
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq

lemma extract_set (A U : Finset W)
    (mass : 5 * A.card^2 ≤ 6 * (A.offDiag.filter fun p => p.2-p.1 ∈ U).card) :
    ∃ B ⊆ A, A.card ≤ 2*B.card ∧
      A.card * (B.offDiag.image fun p => p.2-p.1).card ≤ 3*U.card^2 := by
  let D := fun x => (A.filter fun z => z-x ∈ U).card
  have lim : ∀ x ∈ A, D x ≤ A.card := fun x _ => card_le_card (filter_subset _ _)
  refine ⟨A.filter (fun x => 2*A.card ≤ 3*D x),filter_subset _ _,
    many_starts A D lim (mass.trans (Nat.mul_le_mul_left 6 (density A U))),?_⟩
  exact difference_set A U _ (fun x hx => (mem_filter.mp hx).2)

lemma popular_count {α W : Type*} [DecidableEq W] (S : Finset α) (g : α → W) (n : ℕ) (L : ℝ)
    (np : 0 < n) (lp : 0 ≤ L) (sz : S.card ≤ n*n) :
    let T := fun v => (S.filter fun p => g p = v).card
    let U := (S.image g).filter fun v => ¬ ((T v : ℝ)*L < n)
    (U.card : ℝ) ≤ (n : ℝ)*L := by
  intro T U
  have each : ∀ v ∈ U, (n : ℝ) ≤ (T v : ℝ)*L :=
    fun _ h => le_of_not_gt (mem_filter.mp h).2
  have h := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,← sum_mul] at h
  have tot : (∑ v ∈ U, (T v : ℝ)) ≤ (n : ℝ)*n := by
    have cnt : S.card = ∑ v ∈ S.image g, T v := card_eq_sum_card_image g S
    have sub : U ⊆ S.image g := filter_subset _ _
    have le : (∑ v ∈ U, T v) ≤ n*n :=
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans (cnt.ge.trans sz)
    exact_mod_cast le
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n by positivity)
  exact (h.trans (mul_le_mul_of_nonneg_right tot lp)).trans_eq (by ring)

/- A displacement with at least n/L copies is one of at most nL choices.
   If these account for enough pairs, extract a large set with few differences. -/
lemma small_doubling (A : Finset W) (n : ℕ) (L : ℝ)
    (hn : 24 ≤ n) (size : A.card = n) (lp : 0 ≤ L) :
    let T := fun v => (A.offDiag.filter fun p => p.2 - p.1 = v).card
    let S := A.offDiag.filter fun p => (T (p.2-p.1) : ℝ)*L < n
    8*S.card ≤ n^2 →
    ∃ B ⊆ A, n ≤ 2*B.card ∧
      ((B.offDiag.image fun p => p.2-p.1).card : ℝ) ≤ 3*(n:ℝ)*L^2 := by
  intro T S few
  let d := fun p : W × W => p.2-p.1
  let U := (A.offDiag.image d).filter fun v => ¬ ((T v : ℝ)*L < n)
  have np : 0 < n := by omega
  have cap : A.offDiag.card ≤ n*n := by rw [offDiag_card,size]; omega
  have bound : (U.card : ℝ) ≤ (n : ℝ)*L := popular_count A.offDiag d n L np lp cap
  let E := A.offDiag.filter fun p => d p ∈ U
  have mass : S.card + E.card + n = n*n := by
    have e : E = A.offDiag.filter (fun p => ¬ ((T (d p) : ℝ)*L < n)) := by
      ext p
      simp only [E,U,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_image_of_mem _ h.1,h.2⟩⟩
    rw [e]
    have c := edge_mass A (fun p => (T (d p) : ℝ)*L < n)
    rw [size] at c
    exact c
  have dense : 5*A.card^2 ≤ 6*E.card := by
    rw [size]
    nlinarith only [mass,few,show 24*n ≤ n*n from Nat.mul_le_mul_right n hn]
  obtain ⟨B,sub,big,small⟩ := extract_set A U dense
  rw [size] at big small
  refine ⟨B,sub,big,?_⟩
  have e : (n:ℝ) * (B.offDiag.image d).card ≤ 3*(U.card : ℝ)^2 := by exact_mod_cast small
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by positivity)
  apply le_trans e
  calc
    _ ≤ 3*((n:ℝ)*L)^2 := by gcongr
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos604_erdos_604_variants_average_R1.H1 := by
  rintro ⟨C,cpos,light⟩ ⟨J,jpos,heavy⟩
  refine ⟨256*(2*C+1)+J,by positivity,?_⟩
  filter_upwards [light, heavy, eventually_ge_atTop (24 : ℕ)] with n hl hh hn
  intro A size M hM Mle
  let L := (Real.log n).sqrt
  let T := fun v => (A.offDiag.filter fun p => p.2 - p.1 = v).card
  let P := fun p : ℝ² × ℝ² => (T (p.2 - p.1) : ℝ) * L < n
  let S := A.offDiag.filter P
  let B := (A.offDiag.image (fun p => (p.1, dist p.2 p.1))).card
  let D := A.sup (distinctDistancesFrom A)
  have bd : B ≤ n*D := by
    have eq : B = ∑ x ∈ A, distinctDistancesFrom A x := by
      rw [show B = _ from pin_sum A]
      apply sum_congr rfl
      intro x _
      unfold distinctDistancesFrom
      congr! 5
    rw [eq]
    have top := sum_le_sum (s := A) (fun x hx => le_sup (f := distinctDistancesFrom A) hx)
    simpa only [sum_const,smul_eq_mul,size,D] using top
  have lp : 0 ≤ L := Real.sqrt_nonneg _
  have bp : 0 ≤ (B:ℝ) := by positivity
  have lower : (n:ℝ)^2 ≤ (256*(2*C+1)+J)*L*B := by
    by_cases thin : n^2 < 8*S.card
    · have high : A.card^2 < 8*S.card := by rw [size]; exact thin
      have arg := few_ties A S (filter_subset _ _) L C lp cpos.le high
      rw [size] at arg
      have bd' : (n:ℝ)^2 ≤ 256*(2*C+1)*L*B := arg (hl A size hM Mle)
      nlinarith only [bd',show 0 ≤ J*L*B by positivity]
    · obtain ⟨Q,sub,big,few⟩ := small_doubling A n L hn size lp (le_of_not_gt thin)
      have cap := (card_le_card sub).trans_eq size
      have occ := (Nat.pow_le_pow_left (mono_bisector A Q sub) 2).trans Mle
      obtain ⟨F,_,sel⟩ := hh Q cap big occ few
      have ib : ((Q.offDiag.image fun p => (p.1,dist p.2 p.1)).card : ℝ) ≤ B := by
        exact_mod_cast mono_pin A Q sub
      have eq : (n:ℝ)^2 ≤ J*L*B :=
        sel.trans (mul_le_mul_of_nonneg_left ((score Q F).trans ib) (by positivity))
      nlinarith only [eq,show 0 ≤ 256*(2*C+1)*L*B by positivity]
  have ub : (B:ℝ) ≤ (n:ℝ)*D := by exact_mod_cast bd
  have h := lower.trans (mul_le_mul_of_nonneg_left ub (by positivity))
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by exact_mod_cast (by omega : 0 < n))
  nlinarith only [h]

end OMA.R_Erdos604_erdos_604_variants_average_R1_H1_R1
