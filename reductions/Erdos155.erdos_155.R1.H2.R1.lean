import OMAReductions.R_Erdos155_erdos_155_R1

-- Reduction Erdos155.erdos_155.R1.H2.R1 of step Erdos155.erdos_155.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos155_erdos_155_R1_H2_R1

/-!
## Short shifts, cuts and interior patterns of Sidon sets

The shift of two holds for every positive starting point. More generally,
if F(n+k) grows by r, any maximizer in [1,n+k] needs at least r marks
in each end interval of length k. For n ≥ k these intervals are disjoint.
Their ordered pairs give at least 2r(r−1) different nonzero differences
of magnitude less than k. Thus r(r−1) ≤ k−1.

This also gives a local bound without any assumptions. Among L consecutive
starting points beginning at a ≥ L ≥ 1 let B count the exceptions for a
fixed k ≥ 2. Put D = 1 + floor(sqrt(4L−3)). Summing the increments in
two orders gives 4B ≤ kD and 2B ≤ (k−2)D. The second inequality uses
the shift of two to remove the first two terms of each increment.
These bounds allow sparse exceptions.

For a possible exception, stop at the first m with F(m) ≥ F(n)+2.
All maximizers at m must include 1 and m, since otherwise translation
gives the same size at m−1. Erase the two ends and normalize the remaining
set by translation. H1 concerns how many different patterns this gives.

There is a second constraint. Delete any single mark, then move everything
beyond a vacant strip of width t ≥ k toward the left by t. The result
fits in [1,n] and still has more than F(n) marks, so it has a sum collision.
A pair crossing the cut must collide with one lying entirely on one side.
The predicate locked records these explicit four-mark obstructions.

H2 only counts patterns of maximizers passing every such test. Separate
them by which end gap is shorter. For three or more marks a tie would
repeat a positive difference. Count patterns occurring on just one side.
If all maximizers pass the test, every other pattern needs at least two
maximizers. This contradicts the two counting estimates. Both estimates
remain open.
-/

open Filter Finset Erdos155
open scoped Classical
lemma attain (n : ℕ) : ∃ A : Finset ℕ, A ⊆ Icc 1 n ∧ IsSidon (A : Set ℕ) ∧ A.card = F n := by
  let D := (Icc 1 n).powerset.filter (fun A : Finset ℕ => IsSidon (A : Set ℕ))
  have hn : D.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    simp [IsSidon]
  obtain ⟨A,hA,he⟩ := exists_mem_eq_sup D hn card
  exact ⟨A,mem_powerset.mp (mem_filter.mp hA).1,(mem_filter.mp hA).2,he.symm⟩

/-- Translate a Sidon set into the standard interval without losing marks. -/
lemma fit (A : Finset ℕ) (n t : ℕ) (hs : IsSidon (A : Set ℕ))
    (hw : ∀ a ∈ A, t + 1 ≤ a ∧ a ≤ t + n) : A.card ≤ F n := by
  let f := fun a : ℕ => a-t
  have hb : A.image f ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have := hw a ha
    exact mem_Icc.mpr (by unfold f; omega)
  have hi : Set.InjOn f A := by
    intro a ha b hb e
    have := hw a ha
    have := hw b hb
    unfold f at e
    omega
  have hs' : IsSidon (A.image f : Set ℕ) := by
    intro i hi j hj l hl m hm h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hl
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    have := hw a ha
    have := hw b hb
    have := hw c hc
    have := hw d hd
    unfold f at *
    have := hs a ha b hb c hc d hd (by omega)
    omega
  rw [← card_image_of_injOn hi]
  exact le_sup (f := card) (s := (Icc 1 n).powerset.filter fun S : Finset ℕ => IsSidon (S : Set ℕ))
    (mem_filter.mpr ⟨mem_powerset.mpr hb,hs'⟩)

lemma restrict_sidon {A B : Finset ℕ} (hs : IsSidon (A : Set ℕ)) (hb : B ⊆ A) :
    IsSidon (B : Set ℕ) := by
  intro i hi j hj l hl m hm
  exact hs i (hb hi) j (hb hj) l (hb hl) m (hb hm)

/-- Any excess over F(n) has to be outside each window of length n. -/
lemma window (A : Finset ℕ) (n t : ℕ) (hs : IsSidon (A : Set ℕ)) :
    A.card ≤ F n + (A.filter fun a => a ≤ t ∨ t+n < a).card := by
  let P := fun a : ℕ => a ≤ t ∨ t+n < a
  have h := fit (A.filter fun a => ¬P a) n t (restrict_sidon hs (filter_subset _ _))
    (fun a ha => by have h := (mem_filter.mp ha).2; unfold P at h; omega)
  have e := card_filter_add_card_filter_not (s := A) P
  change A.card ≤ F n + (A.filter P).card
  omega

/-- Two opposite intervals of length k each contain the excess. -/
lemma ends (A : Finset ℕ) (n k : ℕ) (hb : A ⊆ Icc 1 (n+k))
    (hs : IsSidon (A : Set ℕ)) :
    let d := A.card - F n
    d ≤ (A.filter fun a => a ≤ k).card ∧ d ≤ (A.filter fun a => n < a).card := by
  have h := window A n k hs
  have g := window A n 0 hs
  have e : (A.filter fun a => a ≤ k ∨ k+n < a) = A.filter (fun a => a ≤ k) := by
    ext a; simp only [mem_filter]; constructor
    · rintro ⟨ha,h⟩
      have := mem_Icc.mp (hb ha)
      exact ⟨ha,by omega⟩
    · exact fun h => ⟨h.1, Or.inl h.2⟩
  have f : (A.filter fun a => a ≤ 0 ∨ 0+n < a) = A.filter (fun a => n < a) := by
    ext a; simp only [mem_filter]; constructor
    · rintro ⟨ha,h⟩
      have := mem_Icc.mp (hb ha)
      exact ⟨ha,by omega⟩
    · exact fun h => ⟨h.1, Or.inr (by simpa using h.2)⟩
  rw [e] at h
  rw [f] at g
  exact ⟨by omega,by omega⟩



lemma solve_quadratic (r k : ℕ) (hk : 1 ≤ k) (h : r*(r-1)+1 ≤ k) :
    2*r ≤ 1 + Nat.sqrt (4*k-3) := by
  cases r with
  | zero => simp
  | succ r =>
    rw [Nat.succ_sub_one] at h
    have he : 2*r + 1 ≤ Nat.sqrt (4*k-3) := by
      rw [Nat.le_sqrt]
      have he : 4*k-3+3 = 4*k := by omega
      nlinarith only [h,he]
    omega

/-- Inject both sets of ordered pairs into the same pool of signed differences. -/
lemma collar_bound (n k : ℕ) (hn : k ≤ n) (hk : 1 ≤ k) :
    2 * (F (n+k) - F n) ≤ 1 + Nat.sqrt (4*k-3) := by
  obtain ⟨A,hb,hs,hA⟩ := attain (n+k)
  let B := A.filter fun a => a ≤ k
  let C := A.filter fun a => n < a
  have edges := ends A n k hb hs
  let P := B.offDiag
  let Q := C.offDiag
  have specB (x y : ℕ) : (x,y) ∈ P ↔ x ∈ B ∧ y ∈ B ∧ x ≠ y := mem_offDiag
  have specC (x y : ℕ) : (x,y) ∈ Q ↔ x ∈ C ∧ y ∈ C ∧ x ≠ y := mem_offDiag
  have dis : Disjoint P Q := by
    rw [disjoint_left]
    rintro ⟨x,y⟩ hp hq
    have := (mem_filter.mp ((specB x y).mp hp).1).2
    have := (mem_filter.mp ((specC x y).mp hq).1).2
    omega
  have spec (x y : ℕ) (h : (x,y) ∈ P ∪ Q) :
      x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ x < y+k ∧ y < x+k := by
    have ub (z : ℕ) (hz : z ∈ B) : z ∈ A ∧ 1 ≤ z ∧ z ≤ k :=
      ⟨(mem_filter.mp hz).1,(mem_Icc.mp (hb (mem_filter.mp hz).1)).1,(mem_filter.mp hz).2⟩
    have uc (z : ℕ) (hz : z ∈ C) : z ∈ A ∧ n < z ∧ z ≤ n+k :=
      ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2,(mem_Icc.mp (hb (mem_filter.mp hz).1)).2⟩
    rw [mem_union,specB,specC] at h
    rcases h with ⟨hx,hy,e⟩ | ⟨hx,hy,e⟩
    · have u := ub x hx
      have v := ub y hy
      exact ⟨u.1,v.1,e,by omega,by omega⟩
    · have u := uc x hx
      have v := uc y hy
      exact ⟨u.1,v.1,e,by omega,by omega⟩
  have count : (P ∪ Q).card ≤ ((Icc 1 (2*k-1)).erase k).card := by
    apply card_le_card_of_injOn (fun p => k+p.1-p.2)
    · rintro ⟨x,y⟩ hp
      have := spec x y hp
      exact mem_erase.mpr ⟨by dsimp; omega, mem_Icc.mpr (by dsimp; omega)⟩
    · rintro ⟨x,y⟩ hp ⟨a,b⟩ hq he
      have u := spec x y hp
      have v := spec a b hq
      dsimp at he
      have := hs x u.1 a v.1 b v.2.1 y u.2.1 (by omega)
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  rw [card_union_of_disjoint dis,card_erase_of_mem (mem_Icc.mpr (by omega)),Nat.card_Icc] at count
  let r := F (n+k) - F n
  have er : r ≤ B.card ∧ r ≤ C.card := by unfold r; rw [← hA]; exact edges
  have lower (D : Finset ℕ) (h : r ≤ D.card) : r*(r-1) ≤ D.offDiag.card := by
    rw [offDiag_card,show D.card*D.card-D.card = D.card*(D.card-1) by
      rw [Nat.mul_sub,mul_one]]
    exact Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  have lb : r*(r-1) ≤ P.card := lower B er.1
  have lc : r*(r-1) ≤ Q.card := lower C er.2
  have quad : r*(r-1)+1 ≤ k := by omega
  change 2*r ≤ _
  exact solve_quadratic r k hk quad

lemma shift_two_large (n : ℕ) (hn : 2 ≤ n) : F (n+2) ≤ F n + 1 := by
  have h := collar_bound n 2 hn (by decide)
  have he : Nat.sqrt (4*2-3) < 3 := Nat.sqrt_lt.mpr (by decide)
  omega

/-- The entire case k = 2, including the overlapping end intervals at n = 1. -/
lemma shift_two (n : ℕ) (hn : 1 ≤ n) : F (n+2) ≤ F n + 1 := by
  by_cases hn' : 2 ≤ n
  · exact shift_two_large n hn'
  have he : n = 1 := by omega
  subst n
  have one : 1 ≤ F 1 := by
    have h : IsSidon (({1} : Finset ℕ) : Set ℕ) := by simp [IsSidon]
    simpa using fit {1} 1 0 h (by simp)
  obtain ⟨A,hb,hs,he⟩ := attain (1+2)
  have hcard := card_le_card hb
  rw [Nat.card_Icc] at hcard
  by_contra! h
  have eq : A = Icc 1 (1+2) := eq_of_subset_of_card_le hb (by rw [Nat.card_Icc]; omega)
  subst A
  have h := hs 1 (by decide) 2 (by decide) 3 (by decide) 2 (by decide) (by decide)
  omega

lemma F_mono : Monotone F := by
  intro p q hp
  obtain ⟨A,hb,hs,he⟩ := attain p
  rw [← he]
  apply fit A q 0 hs
  intro a ha
  have := mem_Icc.mp (hb ha)
  omega

/-- Increasing the shift by one adds just the net change across a length-L block. -/
lemma sliding_sum (a L k : ℕ) (hL : 1 ≤ L) (ha : L ≤ a) :
    (∑ i ∈ range L, 2 * F (a+i+k)) ≤
      (∑ i ∈ range L, 2 * F (a+i)) + k * (1+Nat.sqrt (4*L-3)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let g := fun i : ℕ => 2 * F (a+i+k)
    have h := (sum_range_succ' g L).symm.trans (sum_range_succ g L)
    have ec : (∑ i ∈ range L, 2 * F (a+i+(k+1))) + 2*F (a+k) =
        (∑ i ∈ range L, 2 * F (a+i+k)) + 2*F (a+k+L) := by
      have he : (fun i : ℕ => g (i+1)) = (fun i : ℕ => 2 * F (a+i+(k+1))) := by
        funext i; dsimp [g]; rw [show a+(i+1)+k=a+i+(k+1) by omega]
      rw [he] at h
      simpa only [g,add_zero,show a+L+k=a+k+L by omega] using h
    have hx := collar_bound (a+k) L (by omega) hL
    rw [Nat.succ_mul]
    omega

/-- Unconditional uniform bounds for the number of exceptions in a translated interval. -/
lemma local_exceptions (a L k : ℕ) (hL : 1 ≤ L) (ha : L ≤ a) (hk : 2 ≤ k) :
    let bad := (range L).filter fun i => F (a+i)+1 < F (a+i+k)
    4 * bad.card ≤ k * (1+Nat.sqrt (4*L-3)) ∧
    2 * bad.card ≤ (k-2) * (1+Nat.sqrt (4*L-3)) := by
  intro bad
  let p := fun i : ℕ => F (a+i)+1 < F (a+i+k)
  have hb : (∑ i ∈ range L, if p i then (1:ℕ) else 0) = bad.card := by
    rw [sum_boole]; exact Nat.cast_id _
  constructor
  · have h : (∑ i ∈ range L, 2 * F (a+i)) + 4 * bad.card ≤
        ∑ i ∈ range L, 2 * F (a+i+k) := by
      rw [← hb,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have hm := F_mono (show a+i ≤ a+i+k by omega)
      dsimp only [p]
      split <;> omega
    have e := sliding_sum a L k hL ha
    omega
  · have h : (∑ i ∈ range L, 2 * F (a+2+i)) + 2 * bad.card ≤
        ∑ i ∈ range L, 2 * F (a+2+i+(k-2)) := by
      rw [← hb,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have hm := F_mono (show a+2+i ≤ a+2+i+(k-2) by omega)
      have hg := shift_two (a+i) (by omega)
      rw [show a+i+2=a+2+i by omega] at hg
      dsimp only [p]
      rw [show a+i+k=a+2+i+(k-2) by omega]
      split <;> omega
    have e := sliding_sum (a+2) L (k-2) hL (by omega)
    omega

/-- Only a mixed pair and an unmixed pair can create a new sum equality across a cut. -/
lemma cut_sidon (S : Finset ℕ) (s t : ℕ) (hs : IsSidon (S : Set ℕ))
    (gap : ∀ a ∈ S, a ≤ s ∨ s+t < a)
    (good : ¬ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a ≤ s ∧ s+t < b ∧ ((c ≤ s ∧ d ≤ s ∧ a+b = c+d+t) ∨
        (s+t < c ∧ s+t < d ∧ c+d = a+b+t))) :
    IsSidon (S.image (fun a => if a ≤ s then a else a-t) : Set ℕ) := by
  let f := fun a : ℕ => if a ≤ s then a else a-t
  have side (a : ℕ) (ha : a ∈ S) :
      (a ≤ s ∧ f a = a) ∨ (s+t < a ∧ f a + t = a) := by
    dsimp only [f]
    have := gap a ha
    split <;> omega
  have mixed (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S)
      (c : ℕ) (hc : c ∈ S) (d : ℕ) (hd : d ∈ S)
      (u : a ≤ s) (v : s+t < b) (e : f a + f b = f c + f d) : a+b = c+d := by
    have := side a ha
    have := side b hb
    have := side c hc
    have := side d hd
    by_contra h
    exact good ⟨a,ha,b,hb,c,hc,d,hd,u,v,by omega⟩
  have eq (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S)
      (c : ℕ) (hc : c ∈ S) (d : ℕ) (hd : d ∈ S)
      (e : f a + f b = f c + f d) : a+b = c+d := by
    have h1 := mixed a ha b hb c hc d hd
    have h2 := mixed b hb a ha c hc d hd
    have h3 := mixed c hc d hd a ha b hb
    have h4 := mixed d hd c hc a ha b hb
    have := side a ha
    have := side b hb
    have := side c hc
    have := side d hd
    omega
  intro i hi j hj l hl p hp h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hl
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
  rcases hs a ha b hb c hc d hd (eq a ha c hc b hb d hd h) with ⟨e,g⟩ | ⟨e,g⟩
  · exact .inl ⟨congrArg f e,congrArg f g⟩
  · exact .inr ⟨congrArg f e,congrArg f g⟩

/-- The cut must fail even after any one mark has been deleted. -/
lemma obstruction (A : Finset ℕ) (n m k : ℕ) (hm : m ≤ n+k)
    (hb : A ⊆ Icc 1 m) (hs : IsSidon (A : Set ℕ)) (hf : F n + 1 < A.card) :
  let locked := fun A : Finset ℕ => ∀ x s t : ℕ, k ≤ t → s+t ≤ m →
    (∀ a ∈ A, a ≠ x → a ≤ s ∨ s+t < a) →
    ∃ a ∈ A.erase x, ∃ b ∈ A.erase x, ∃ c ∈ A.erase x, ∃ d ∈ A.erase x,
      a ≤ s ∧ s+t < b ∧ ((c ≤ s ∧ d ≤ s ∧ a+b = c+d+t) ∨
        (s+t < c ∧ s+t < d ∧ c+d = a+b+t))
  locked A := by
  intro locked x s t ht hst ho
  by_contra h
  let S := A.erase x
  let f := fun a : ℕ => if a ≤ s then a else a-t
  have gap (a : ℕ) (ha : a ∈ S) : a ≤ s ∨ s+t < a :=
    ho a (mem_erase.mp ha).2 (mem_erase.mp ha).1
  have hi : Set.InjOn f S := by
    intro a ha b hb e
    have := gap a ha
    have := gap b hb
    unfold f at e
    split_ifs at e <;> omega
  have ok := cut_sidon S s t (restrict_sidon hs (erase_subset x A)) gap h
  have b : (S.image f).card ≤ F n := by
    apply fit _ _ 0 ok
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    have := gap a ha
    have := mem_Icc.mp (hb (mem_erase.mp ha).2)
    split <;> omega
  rw [card_image_of_injOn hi] at b
  have e : A.card ≤ S.card + 1 := by
    dsimp only [S]
    by_cases hx : x ∈ A
    · exact (card_erase_add_one hx).symm.le
    · simp [erase_eq_of_notMem hx]
  omega

/-- Each pattern represented on both sides uses two different preimages. -/
lemma projection_bound {α β : Type*} [DecidableEq β] (M : Finset α) (f : α → β)
    (P : α → Prop) [DecidablePred P] :
    let L := (M.filter P).image f
    let R := (M.filter (fun a => ¬ P a)).image f
    2 * (M.image f).card ≤ M.card + ((L \ R).card + (R \ L).card) := by
  intro L R
  have e : M.image f = L ∪ R := by
    unfold L R
    rw [← image_union,filter_union_filter_not_eq]
  have a : L.card + R.card ≤ M.card := by
    refine (Nat.add_le_add card_image_le card_image_le).trans ?_
    exact (card_filter_add_card_filter_not (s := M) P).le
  have b := card_union_add_card_inter L R
  have c := card_sdiff_add_card_inter L R
  have d := card_sdiff_add_card_inter R L
  rw [inter_comm] at d
  rw [e]
  omega

lemma first_rise (n k : ℕ) (h : F n + 1 < F (n+k)) :
    ∃ m : ℕ, n < m ∧ m ≤ n+k ∧ F (m-1) < F m ∧ F n + 1 < F m := by
  have p : ∃ m : ℕ, n < m ∧ F n + 1 < F m := by
    refine ⟨n+k, ?_,h⟩
    by_cases hk : k = 0
    · simp [hk] at h
    · omega
  let m := Nat.find p
  obtain ⟨hn,hm⟩ : n < m ∧ F n + 1 < F m := Nat.find_spec p
  have hu : m ≤ n+k := Nat.find_min' p ⟨by
    by_cases hk : k = 0
    · simp [hk] at h
    · omega,h⟩
  have hmin : ¬(n < m-1 ∧ F n + 1 < F (m-1)) := Nat.find_min p (by change m-1 < m; omega)
  have hlt : F (m-1) < F m := by
    by_cases he : m-1 = n
    · rw [he]; omega
    · omega
  exact ⟨m,hn,hu,hlt,hm⟩

/-- At first attainment of a given size, more than three quarters as many
interior patterns as maximizers, counting reflections separately. -/
def H1 : Prop := ∀ᶠ m : ℕ in atTop, F (m-1) < F m →
  let M := (Icc 1 m).powerset.filter fun A : Finset ℕ =>
    IsSidon (A : Set ℕ) ∧ A.card = F m
  let shape := fun A : Finset ℕ =>
    let S := (A.erase 1).erase m
    if h : S.Nonempty then S.image (fun x => x - S.min' h) else ∅
  3 * M.card < 4 * (M.image shape).card

/-- Bound the number of interior patterns that appear in just one orientation
among the maximizers passing every cut obstruction. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → ∀ᶠ m : ℕ in atTop, F (m-1) < F m →
  let M := (Icc 1 m).powerset.filter fun A : Finset ℕ =>
    IsSidon (A : Set ℕ) ∧ A.card = F m
  let shape := fun A : Finset ℕ =>
    let S := (A.erase 1).erase m
    if h : S.Nonempty then S.image (fun x => x - S.min' h) else ∅
  let locked := fun A : Finset ℕ => ∀ x s t : ℕ, k ≤ t → s+t ≤ m →
    (∀ a ∈ A, a ≠ x → a ≤ s ∨ s+t < a) →
    ∃ a ∈ A.erase x, ∃ b ∈ A.erase x, ∃ c ∈ A.erase x, ∃ d ∈ A.erase x,
      a ≤ s ∧ s+t < b ∧ ((c ≤ s ∧ d ≤ s ∧ a+b = c+d+t) ∨
        (s+t < c ∧ s+t < d ∧ c+d = a+b+t))
  let left := fun A : Finset ℕ =>
    ∃ x ∈ A, 1 < x ∧ ∀ y ∈ A, y < m → x+y < m+1
  let U := M.filter locked
  let L := (U.filter left).image shape
  let R := (U.filter (fun A => ¬ left A)).image shape
  2 * ((L \ R).card + (R \ L).card) ≤ M.card

theorem main : H1 → H2 → OMA.R_Erdos155_erdos_155_R1.H2 := by
  intro h1 h2 k hk
  by_cases he : k = 2
  · subst k
    exact eventually_atTop.2 ⟨1,shift_two⟩
  obtain ⟨b,hb⟩ := eventually_atTop.1 (show ∀ᶠ m : ℕ in atTop, _ from h1)
  obtain ⟨c,hc⟩ := eventually_atTop.1 (h2 k (by omega))
  refine eventually_atTop.2 ⟨max b c,?_⟩
  intro n hn
  by_contra! hf
  obtain ⟨m,hg,hm,hr,hf'⟩ := first_rise n k hf
  let M := (Icc 1 m).powerset.filter fun A : Finset ℕ =>
    IsSidon (A : Set ℕ) ∧ A.card = F m
  let shape := fun A : Finset ℕ =>
    let S := (A.erase 1).erase m
    if h : S.Nonempty then S.image (fun x => x - S.min' h) else ∅
  let locked := fun A : Finset ℕ => ∀ x s t : ℕ, k ≤ t → s+t ≤ m →
    (∀ a ∈ A, a ≠ x → a ≤ s ∨ s+t < a) →
    ∃ a ∈ A.erase x, ∃ b ∈ A.erase x, ∃ c ∈ A.erase x, ∃ d ∈ A.erase x,
      a ≤ s ∧ s+t < b ∧ ((c ≤ s ∧ d ≤ s ∧ a+b = c+d+t) ∨
        (s+t < c ∧ s+t < d ∧ c+d = a+b+t))
  let left := fun A : Finset ℕ =>
    ∃ x ∈ A, 1 < x ∧ ∀ y ∈ A, y < m → x+y < m+1
  let U := M.filter locked
  let L := (U.filter left).image shape
  let R := (U.filter (fun A => ¬ left A)).image shape
  have all : U = M := by
    apply filter_true_of_mem
    intro A ha
    obtain ⟨hA,hs,hcard⟩ := mem_filter.mp ha
    exact obstruction A n m k hm (mem_powerset.mp hA) hs (by omega)
  have a : 3 * M.card < 4 * (M.image shape).card := hb m (by omega) hr
  have d : 2 * ((L \ R).card + (R \ L).card) ≤ M.card := hc m (by omega) hr
  have e : 2 * (U.image shape).card ≤ U.card + ((L \ R).card + (R \ L).card) :=
    projection_bound U shape left
  rw [all] at e
  omega
end OMA.R_Erdos155_erdos_155_R1_H2_R1
