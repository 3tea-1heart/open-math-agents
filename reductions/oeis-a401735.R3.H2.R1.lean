import OMAReductions.R_oeis_a401735_R3

-- Reduction oeis-a401735.R3.H2.R1 of step oeis-a401735.R3.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a401735_R3_H2_R1

/-!
Top colors of bounded triangular prefixes of the square mex array

Source https://oeis.org/A401735 by Alper Ferudun. The parent counting
argument and its trace lemmas are due to @billylubanski. See the earlier
finite check for the smaller square in R3.H1.

The theorem optimal shows that the existential optimization in R3.H2
is exact. Some threshold succeeds precisely when there are no common
steps at the record.

For the first interval we certify the entire square through column 455.
At level 10 the possible positive gaps are 3, 4, 11, 16. Only step 7
can give a progression. No two active columns are seven apart.

For the remaining colors we ask two local questions on the highest
layer seen just before a cell is filled. H1 uses only positive gaps.
H2 compares a column distance with the mean of two gaps. These are
sufficient conditions and may be stronger than the desired bound.
Neither requires comparing colors with a diagonal record. The theorem
bounded proves this comparison by going to the prefix just before a
first violation and using its three earlier corners.

The threshold 11 matters for the second question. In the prefix
preceding (455,455), columns 441 and 443 have color 10 below the
diagonal, and gaps 0 and 4 have color 10. Their mean 2 is the column
distance. The missing center prevents a common step.
-/

open OMA.S_oeis_a401735 Finset
open OMA.R_oeis_a401735_R3 (mex_witness mex_free traces T_symm)
open scoped Classical
variable {T : ℕ → ℕ → ℕ}

/-- Consider the lower triangle in increasing column order, and
increasing second coordinate within each column. At any cut, the
strictly positive gaps at the highest color contain no nonconstant
three-term progression. Only the gaps occur in this question. -/
def H1 : Prop :=
  ∀ T, IsT T → ∀ m n s : ℕ, 11 ≤ m → s ≤ n →
    let P := fun a b : ℕ => b ≤ a ∧ (a < n ∨ a = n ∧ b < s)
    let G := fun r : ℕ => ∃ a b, P a b ∧ T a b = m ∧ a-b = r
    (∀ a b, P a b → T a b ≤ m) →
    ∀ p q r : ℕ, 0 < p → p < q → p+r = 2*q → G p → G q → G r → False

/-- In the same top layer, the distance between two columns with
a strict occurrence cannot be the mean of two distinct gaps.
Zero here must be realized by an actual cell. There is no condition
on a third gap. -/
def H2 : Prop :=
  ∀ T, IsT T → ∀ m n s : ℕ, 11 ≤ m → s ≤ n →
    let P := fun a b : ℕ => b ≤ a ∧ (a < n ∨ a = n ∧ b < s)
    let U := fun a : ℕ => ∃ b < a, P a b ∧ T a b = m
    let G := fun r : ℕ => ∃ a b, P a b ∧ T a b = m ∧ a-b = r
    (∀ a b, P a b → T a b ≤ m) →
    ∀ u v p q : ℕ, u < v → p < q → p+q = 2*(v-u) → U u → U v → G p → G q → False

set_option maxHeartbeats 1800000 in
/-- In fact no smaller threshold helps. At a successful threshold k
every step must be realized at every off-diagonal cell of color m.
A common step at m would then keep generating larger steps at k. -/
theorem optimal (hT : IsT T) (n m : ℕ) :
    let U := fun k a : ℕ => ∃ b < a, T a b = k
    let G := fun k r : ℕ => r = 0 ∨ ∃ a ≤ n, ∃ b < a, a - b = r ∧ T a b = k
    let S := fun k : ℕ => (Icc 1 n).filter fun d =>
      (∃ v ≤ n, d ≤ v ∧ U k v ∧ U k (v - d)) ∧
      (∃ g : ℕ, 0 < g ∧ G k g ∧ G k (g+d) ∧ G k (g-d + (d-g)))
    (∃ k, k + (S k).card ≤ m) ↔ S m = ∅ := by
  intro U G S
  have col_le {k l : ℕ} (h : k ≤ l) {a : ℕ} (ha : U l a) : U k a := by
    obtain ⟨b,hb,e⟩ := ha
    exact (traces hT (le_refl a) hb (h.trans e.ge)).1

  have gap_le {k l g : ℕ} (h : k ≤ l) (hg : G l g) :
      G k g := by
    rcases hg with e | ⟨a,ha,b,hb,rfl,e⟩
    · exact .inl e
    exact .inr (traces hT ha hb (h.trans e.ge)).2

  have steps_mono {k l : ℕ} (h : k ≤ l) :
      S l ⊆ S k := by
    intro d hd
    obtain ⟨hi,⟨v,hv,hdv,h₁,h₂⟩,g,hg,f,g₁,g₂⟩ := mem_filter.mp hd
    obtain ⟨hpos,hlim⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,hlim⟩,
      ⟨v,hv,hdv,col_le h h₁,col_le h h₂⟩,
      g,hg,gap_le h f,gap_le h g₁,gap_le h g₂⟩
  /- The three high corners give a step. This uses the projection argument
  of R3, with the witness retained. -/
  have hit {k d : ℕ} {x y : ℕ} (hy : y < x) (hx : x ≤ n) (hd : 1 ≤ d)
      (hb : d ≤ min x y) (hA : k ≤ T (x-d) y) (hB : k ≤ T x (y-d))
      (hC : k ≤ T (x-d) (y-d)) : d ∈ S k := by
    have tB := traces hT hx (show y-d < x by omega) hB
    have tC := traces hT (show x-d ≤ n by omega) (show y-d < x-d by omega) hC
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,by omega⟩,⟨x,hx,by omega,tB.1,tC.1⟩,
      x-y,by omega,?_,?_,?_⟩
    · rw [show x-y = x-d-(y-d) by omega]
      exact .inr tC.2
    · rw [show x-y+d = x-(y-d) by omega]
      exact .inr tB.2
    · rcases lt_trichotomy (x-d) y with e|e|e
      · rw [show x-y-d + (d-(x-y)) = y-(x-d) by omega]
        rw [T_symm hT] at hA
        exact .inr (traces hT (show y ≤ n by omega) e hA).2
      · exact .inl (by omega)
      · rw [show x-y-d + (d-(x-y)) = x-d-y by omega]
        exact .inr (traces hT (show x-d ≤ n by omega) e hA).2

  /- If the count succeeds, every step has to work at every off-diagonal
  cell of color m. Otherwise one fewer step would cover the same interval. -/
  have forced {k d : ℕ} {x y : ℕ} (hy : y < x) (hx : x ≤ n)
      (he : T x y = m) (hs : k + (S k).card ≤ m) (hd : d ∈ S k) :
      d ≤ min x y ∧ k ≤ T (x-d) y ∧ k ≤ T x (y-d) ∧ k ≤ T (x-d) (y-d) := by
    by_contra no
    have sub : Ico k m ⊆ ((S k).erase d).image (fun t => T (x-t) (y-t)) := by
      intro c hc
      obtain ⟨lo,hi⟩ := mem_Ico.mp hc
      obtain ⟨t,ht,ht',a,b,e⟩ := mex_witness hT (hi.trans_eq he.symm)
      have h₁ := lo.trans a.ge
      have h₂ := lo.trans b.ge
      have h₃ := lo.trans e.ge
      refine mem_image.mpr ⟨t,mem_erase.mpr ⟨?_,hit hy hx ht ht' h₁ h₂ h₃⟩,e⟩
      rintro rfl
      exact no ⟨ht',h₁,h₂,h₃⟩
    have small := ((card_le_card sub).trans card_image_le).trans_lt (card_erase_lt_of_mem hd)
    rw [Nat.card_Ico] at small
    omega

  have pushGap {k g : ℕ} (hs : k + (S k).card ≤ m)
      {t : ℕ} (ht : t ∈ S k) (hg : 0 < g) (h : G m g) :
      G k (g+t) ∧ G k (g-t+(t-g)) := by
    rcases h with h | ⟨a,ha,b,hb,rfl,e⟩
    · omega
    obtain ⟨ht',u,v,_⟩ := forced hb ha e hs ht
    constructor
    · rw [show a-b+t = a-(b-t) by omega]
      exact .inr (traces hT ha (show b-t < a by omega) v).2
    · rcases lt_trichotomy (a-t) b with hu|hu|hu
      · rw [show a-b-t+(t-(a-b)) = b-(a-t) by omega]
        rw [T_symm hT] at u
        exact .inr (traces hT (show b ≤ n by omega) hu u).2
      · exact .inl (by omega)
      · rw [show a-b-t+(t-(a-b)) = a-t-b by omega]
        exact .inr (traces hT (show a-t ≤ n by omega) hu u).2

  /- A common step d propagates by addition, including the case that
  the initial lower endpoint is zero. -/
  have advance {k d g : ℕ} (hs : k + (S k).card ≤ m)
      (hc : ∃ v ≤ n, d ≤ v ∧ U m v ∧ U m (v-d))
      (hg : 0 < g) (f : G m g) (fp : G m (g+d)) (fm : G m (g-d+(d-g)))
      {t : ℕ} (ht : t ∈ S k) (hz : g=d → G k t) :
      t+d ∈ S k ∧ (g=d → G k (t+d)) := by
    have lower : k ≤ m := by omega
    have pp := pushGap hs ht (show 0 < g+d by omega) fp
    have qq := pushGap hs ht hg f
    obtain ⟨v,hv,hvd,c,b,hb,e⟩ := hc
    obtain ⟨ht',_,_,l⟩ := forced hb (show v-d ≤ n by omega) e hs ht
    have hp := (mem_Icc.mp (mem_filter.mp ht).1).1
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,⟨v,hv,by omega,
      col_le lower c,?_⟩, g,hg,gap_le lower f,?_,?_⟩,?_⟩
    · rw [show v-(t+d) = v-d-t by omega]
      exact (traces hT (show v-d-t ≤ n by omega) (show b-t < v-d-t by omega) l).1
    · rw [show g+(t+d) = g+d+t by omega]
      exact pp.1
    · rcases lt_trichotomy g d with h|h|h
      · rw [show g-(t+d)+(t+d-g) = g-d+(d-g)+t by omega]
        exact (pushGap hs ht (show 0 < g-d+(d-g) by omega) fm).1
      · rw [show g-(t+d)+(t+d-g) = t by omega]
        exact hz h
      · rw [show g-(t+d)+(t+d-g) = g-d+(d-g)-t+(t-(g-d+(d-g))) by omega]
        exact (pushGap hs ht (show 0 < g-d+(d-g) by omega) fm).2
    · intro h
      rw [show t+d = g+t by omega]
      exact qq.1
  constructor
  · rintro ⟨k,hs⟩
    refine eq_empty_of_forall_notMem ?_
    intro d hd
    obtain ⟨i,c,g,hg,f,fp,fm⟩ := mem_filter.mp hd
    have hd' := (mem_Icc.mp i).1
    have lower : k ≤ m := by omega
    have many (a : ℕ) : ∃ t ∈ S k, a ≤ t ∧ (g=d → G k t) := by
      induction a with
      | zero =>
        refine ⟨d,steps_mono lower hd, Nat.zero_le _, ?_⟩
        rintro rfl
        exact gap_le lower f
      | succ a ih =>
        obtain ⟨t,ht,ha,hz⟩ := ih
        obtain ⟨u,w⟩ := advance hs c hg f fp fm ht hz
        exact ⟨t+d,u,by omega,w⟩
    obtain ⟨t,ht,hbig,_⟩ := many (n+1)
    have ht' := (mem_Icc.mp (mem_filter.mp ht).1).2
    omega
  · intro e
    exact ⟨m,by rw [e, card_empty, Nat.add_zero]⟩

theorem bitBoxAux (B : ℕ) (e : B = ((B <<< 912) ||| (2^456-1)) % 2^415872)
    (x y : ℕ) (hx : x < 456) (hy : y < 912) :
    B.testBit (912*x+y) = true ↔ y < 456 := by
  induction x with
  | zero =>
    rw [e, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one]
    simp [Nat.not_le_of_lt hy, show y < 415872 by omega]
  | succ x ih =>
    have hh := ih (by omega)
    rw [e, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one, show 912 * (x+1) + y - 912 = 912*x + y by omega]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hh,
      show 912 * (x+1) + y < 415872 by omega, show 912 * (x+1) + y ≥ 912 by omega,
      show ¬ 912 * (x+1) + y < 456 by omega, true_and, or_false]

theorem bitBox (x y : ℕ) (hx : x < 456) (hy : y < 912) :
    ((2 ^ 415872 - 1) / (2 ^ 456 + 1) : ℕ).testBit (912*x+y) = true ↔ y < 456 ∧ 0 ≤ T x y := by
  rw [bitBoxAux _ (by decide +kernel) x y hx hy, and_iff_left (Nat.zero_le _)]

theorem bitUnion (C j i : ℕ) :
    (Nat.rec (motive := fun _ => ℕ) 0 (fun i v =>
    v ||| ((C <<< (i+1)) &&& ((C &&& (C <<< (i+1))) <<< (912 * (i+1))))) j).testBit i = true ↔
    ∃ d, 1 ≤ d ∧ d ≤ j ∧
      ((C <<< d) &&& ((C &&& (C <<< d)) <<< (912*d))).testBit i = true := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    simp only [Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨d,hd,hj,h⟩|h)
      · exact ⟨d,hd,by omega,h⟩
      · exact ⟨j+1,by omega,le_rfl,h⟩
    · rintro ⟨d,hd,hj,h⟩
      rcases eq_or_lt_of_le hj with rfl|e
      · exact .inr h
      · exact .inl ⟨d,hd,by omega,h⟩

theorem covered (C x y : ℕ) (hx : x < 456) (hy : y < 456)
    (pad : ∀ a b : ℕ, a < 456 → 456 ≤ b → b < 912 → C.testBit (912*a+b) ≠ true) :
    (Nat.rec (motive := fun _ => ℕ) 0 (fun i v =>
    v ||| ((C <<< (i+1)) &&& ((C &&& (C <<< (i+1))) <<< (912 * (i+1))))) 455).testBit (912*x+y) = true ↔
    ∃ d, 1 ≤ d ∧ d ≤ min x y ∧ C.testBit (912*(x-d)+y) = true ∧
      C.testBit (912*x+(y-d)) = true ∧ C.testBit (912*(x-d)+(y-d)) = true := by
  rw [bitUnion]
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨d,hd,hd',⟨_,u⟩,dx,p,_,q⟩
    have xd : d ≤ x := by omega
    have yd : d ≤ y := by
      by_contra h
      rw [show 912*x + y - d = 912*(x-1)+(912+y-d) by omega] at u
      exact pad (x-1) (912+y-d) (by omega) (by omega) (by omega) u
    rw [show 912*x+y-912*d = 912*(x-d)+y by omega] at p q
    rw [show 912*x+y-d = 912*x+(y-d) by omega] at u
    rw [show 912*(x-d)+y-d = 912*(x-d)+(y-d) by omega] at q
    exact ⟨d,hd,by omega,p,u,q⟩
  · rintro ⟨d,hd,hd',p,u,q⟩
    refine ⟨d,hd,by omega,⟨by omega,?_⟩,by omega,?_,by omega,?_⟩
    · rwa [show 912*x+y-d = 912*x+(y-d) by omega]
    · rwa [show 912*x+y-912*d = 912*(x-d)+y by omega]
    · rwa [show 912*x+y-912*d-d = 912*(x-d)+(y-d) by omega]

theorem splitMask (L C W : ℕ) (eq : L ^^^ C = L &&& W) (i : ℕ) :
    C.testBit i = true ↔ L.testBit i = true ∧ W.testBit i ≠ true := by
  have e := congrArg (fun w : ℕ => w.testBit i) eq
  simp only [Nat.testBit_xor, Nat.testBit_and] at e
  cases a : L.testBit i <;> cases b : C.testBit i <;> cases c : W.testBit i <;>
    simp [a,b,c] at e ⊢

theorem liveStep (hT : IsT T) (L C : ℕ) {k : ℕ}
    (hL : ∀ x y : ℕ, x < 456 → y < 912 →
      (L.testBit (912*x+y) = true ↔ y < 456 ∧ k ≤ T x y))
    (eq : L ^^^ C = L &&& (Nat.rec (motive := fun _ => ℕ) 0 (fun i v =>
    v ||| ((C <<< (i+1)) &&& ((C &&& (C <<< (i+1))) <<< (912 * (i+1))))) 455)) :
    ∀ x y : ℕ, x < 456 → y < 912 →
      ((L ^^^ C).testBit (912*x+y) = true ↔ y < 456 ∧ k+1 ≤ T x y) := by
  let W := Nat.rec (motive := fun _ => ℕ) 0 (fun i v =>
    v ||| ((C <<< (i+1)) &&& ((C &&& (C <<< (i+1))) <<< (912 * (i+1))))) 455
  have base (x y : ℕ) (hx : x < 456) (hy : y < 912) :
      C.testBit (912*x+y) = true ↔ (y < 456 ∧ k ≤ T x y) ∧ W.testBit (912*x+y) ≠ true :=
    (splitMask L C W eq _).trans (and_congr_left' (hL x y hx hy))
  have pad (a b : ℕ) (ha : a < 456) (hb : 456 ≤ b) (hb' : b < 912) :
      C.testBit (912*a+b) ≠ true := fun h => hb.not_gt ((base a b ha hb').mp h).1.1
  have model (j x y : ℕ) (hj : x+y = j) (hx : x < 456) (hy : y < 456) :
      C.testBit (912*x+y) = true ↔ T x y = k := by
    induction j using Nat.strong_induction_on generalizing x y with
    | h j ih =>
      rw [base x y hx (by omega)]
      constructor
      · rintro ⟨⟨_,lo⟩,neg⟩
        by_contra ne
        obtain ⟨d,hd,hlim,u,v,w⟩ := mex_witness hT (lt_of_le_of_ne lo (Ne.symm ne))
        apply neg
        exact (covered C x y hx hy pad).mpr ⟨d,hd,hlim,
          (ih _ (by omega) (x-d) y rfl (by omega) hy).mpr u,
          (ih _ (by omega) x (y-d) rfl hx (by omega)).mpr v,
          (ih _ (by omega) (x-d) (y-d) rfl (by omega) (by omega)).mpr w⟩
      · intro e
        refine ⟨⟨hy,e.ge⟩,?_⟩
        intro h
        obtain ⟨d,hd,hlim,u,v,w⟩ := (covered C x y hx hy pad).mp h
        apply mex_free hT x y
        rw [e]
        exact ⟨d,hd,hlim,
          (ih _ (by omega) (x-d) y rfl (by omega) hy).mp u,
          (ih _ (by omega) x (y-d) rfl hx (by omega)).mp v,
          (ih _ (by omega) (x-d) (y-d) rfl (by omega) (by omega)).mp w⟩
  intro x y hx hy
  rw [eq, Nat.testBit_and, Bool.and_eq_true, hL x y hx hy]
  constructor
  · rintro ⟨⟨by',lo⟩,hc⟩
    have ne : T x y ≠ k := fun e =>
      ((base x y hx hy).mp ((model _ x y rfl hx by').mpr e)).2 hc
    exact ⟨by',by omega⟩
  · rintro ⟨by',gt⟩
    refine ⟨⟨by',by omega⟩,?_⟩
    by_contra no
    have := (model _ x y rfl hx by').mp ((base x y hx hy).mpr ⟨⟨by',by omega⟩,no⟩)
    omega

set_option maxHeartbeats 1800000 in
theorem tenRegion (L : ℕ) (h : L = (
        2^218207 ||| 2^225511 ||| 2^228250 ||| 2^325941 ||| 2^326854 ||| 
        2^334158 ||| 2^335071 ||| 2^341462 ||| 2^342375 ||| 2^343288 ||| 
        2^344201 ||| 2^346027 ||| 2^346940 ||| 2^347853 ||| 2^348766 ||| 
        2^362461 ||| 2^369765 ||| 2^377069 ||| 2^383460 ||| 2^384373 ||| 
        2^386199 ||| 2^388938 ||| 2^389867 ||| 2^391688 ||| 2^394416 ||| 
        2^395329 ||| 2^396242 ||| 2^397155 ||| 2^398981 ||| 2^399894 ||| 
        2^399897 ||| 2^400823 ||| 2^401709 ||| 2^401720 ||| 2^402630 ||| 
        2^403546 ||| 2^404443 ||| 2^404459 ||| 2^405372 ||| 2^406285 ||| 
        2^408111 ||| 2^411763 ||| 2^411767 ||| 2^413589 ||| 2^415399 ||| 
        2^415411 ||| 2^415415)) (x y : ℕ)
    (hx : x < 456) (hy : y < x) (hbit : L.testBit (912*x+y) = true) :
    (x = 440 ∧ y = 429) ∨ (x = 441 ∧ y = 438) ∨ (x = 443 ∧ y = 427) ∨ (x = 455 ∧ y = 439) ∨ (x = 455 ∧ y = 451) := by
  rw [h] at hbit
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hbit
  omega

/- Four bit planes propose colors for the square 0 through 455.
Each list runs from column 455 down to column 0, with y in bit y.
Their only role is to give the kernel a witness for the equations
in liveStep. The 456 bits between columns are reserved for shifts. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem firstInterval (hT : IsT T) : 11 ≤ T 455 455 ∧
    ∀ x y : ℕ, x < 456 → y < x → 10 ≤ T x y →
      (x = 440 ∧ y = 429) ∨ (x = 441 ∧ y = 438) ∨ (x = 443 ∧ y = 427) ∨ (x = 455 ∧ y = 439) ∨ (x = 455 ∧ y = 451) := by
  let B : ℕ := (2 ^ 415872 - 1) / (2 ^ 456 + 1)
  let p0 := ([0xb7bd38061b38f464bce772de0fdb79783befffcc91ac802cd7418070e0032d216d437cd1baa24f000f15f3b954f49006f33e1e3e9eb6969696,
    0x617c5709cee8b4e321167671b7196119bb2cbeb56e6c4be7b4a4a7f211f8193f5e3ceeb324a95f8a284dfce1279ee153652c5c1c5c5c5c5c4c,
    0xcbbe7f069b0142e9978aff95cec0cfe20d056085eae53f77fd839167d1b2554ca814c659c80c3dec47ce1946f928705d499a1a9a1a9a1a9a1a,
    0x8223a24846c8d9702b0f7f6a2687a347fa72c56cac34a782ab1ecebde12d5dec7dee75850bd45645958e75422f5cc247acb0b0f0b0f0b0b0b0,
    0x23f119019eb05eaba37df41f3d4745ca93f12bb599361ac95a42814636a8ce7a740029edb70aba12cfffd008ebbab4d9796666e66666666666,
    0x80d1d0b198870011c59b5899b36f58479b141942762497b16a365dfb2947004fb65e15b444f510991a87f755174f345f54cccccccccccccccc,
    0xbbc49954981227a55b30464b94d95197063f40593e7fbb7a79843f8c7a900bd0295838396a40bc3767bab0e00d4126c201aaaaaaaaaaaaaaaa,
    0xea6fcdf3cb5fe695f2834089b5c6f9f1db7f5eed047aac82efe59fa18e7daf6132dde3bdffd0fd73b5b0a6a4ef9c6aaaab0000000000000000,
    0xae4bb21fff950202ef2f1f710fa73b46d2fbd2dd0d21d73437b771b2c567fdd6d26e272af84d625dc93eae884ca6c3a59e5514705bc65b7396,
    0x4fdd3940ae60fba0ac6a976edbadeedcfeef37834bd368ab44fc0a9b0cfbbc2decf57fdcff3f5830980c74ddd6fa46054c7a768ee010e0a44c,
    0xf90dcc2de1464ca31b7db1f84bcfcdb755d74f96c7ebb5f13c74e0dd75b557429458f13fd3834be31e69cfeeea214d075abe9f20714a694b1a,
    0xec4e33c47b10f48b45fb97bfd466eac1f6cf2249b8bf3eaabe4a57571a9b3db3bfa2ece6a6152a698f8288eba4551d64f0ea0c4aad332c6cb0,
    0xe1f3ff1726417378e20276d361161fb3df17fea91d33929dc160895d47ce8faf9f58931f7b449104f52e52ac19c1ebe1269ecb58ddad75b966,
    0xe371bc62c137f2c5c59c747bbf733a8ceb336ef399997805d3b901dcd7c5dac2734012ca2c370f3ef5101ef38ac73173ccd8fcc79893b254cc,
    0x319936d068c44079db61eebc12fd571e7ff50662531d8b268e158b5d9671ac3b7b5784768f5db5d7ce4aa4f69c71d939aa3c629653664721aa,
    0x9dee7e1d314f28fb0346d459d3956e7d5fc4f28a7de999131a0a62048c3fec252fb25a31ef9f7eab06fc69dfa495fcab00d3c9126d187eab00,
    0x17aceadeb7b597fcd3bcf3bb0f4ceccf6e1c750efd384a9e9be691a8597894887e3e3978651ef008d3655af611665336b6f6c606abd43b9696,
    0x65298db8b3862a67a43c57331c597bdbe4409e3d9a6db6a91513b3cce46a01cee445e7f786d33a96906f5f0d54ebec4c4c9b2aab04e9c45c4c,
    0xb0df9d027512d7a2c55b99b98f6dad56a7dbd9187e5c9d81841c090d582496199c3c537be55916c89b2f186bd7bf43ba1a92626ce549899a1a,
    0xeedf2d2b0e4f61e57f057b5e19a1fa04c08aa6a64ff38aa6ec8376748511baa7bca26c61db63b2bac6a11e4664af64b0f074b6b9a167ecb0b0,
    0xab6df49cdc3d289291057f5d6e6daa51b1541b3acc5f1a92a7f2b92273c7ead96fe3724a67b9ab8bb1fc0c270f53136626e3f221ad17b96666,
    0x612f7a3db4048530308253219df34fa8edac343fec19ea58317b893f966c71f73654445ed495df3e8f0f7d462a705bccccb44065661b54cccc,
    0x709b84072c3d2a97400ffeb9c04fe9079e5e54b93bd0bc870d02b8162ff0eaaf74da5c0f7cc60cd96c8e9f60c78f83aaaa6160fad78601aaaa,
    0x6b587023faa979e5e5690ac998e5f57771f05849cedf3d811faeaef731fdeb4ccaba9599a278a31b1a54c4c1f4ef6f0000241a777eaaab0000,
    0x512c8cfc5617206b07dca5c70ffdb13efc9dac11198da3b1bea2bd9a2bcb638575ae4c331679f617347d7520d7abc43169687c01b59b67396,
    0x135680811d7c790f246a6a1bc6fcd161fe5c9b38f2fccfae75f624cb6ba3d9afbf62d75d93ad59e951c945adc31e68645ce0d74340a55ca44c,
    0x524553c2660953a9e642d156db2c81ef3e52d17fb2dd5fdb9e31678b9c6f299e71c1ec09cd17d6a514b78dc507bba835a8ab51a49cb1a4b1a,
    0x78bcc37ca86cd60557af6aecc75bdbdee4836e9747ff6624b2f42c59e0c63bf74abca9a4292d6fdfeeacc8f84f1e0fcf0922f39ac8cf06cb0,
    0x50a1dcad0d7270f3129f9a8e36f748f713dcded23eb91a281f43d0c0cef08705bed2b1b93918abdc01e4e136b17bae6b66dae80d7d3966b966,
    0xa2b98eba3fcb2acbba7df51bf8efc84bcabf59746c4046972bb60f066114caa1fdefa7be611d5eb53ff6c60f81738c558c75355e9254cc54cc,
    0xa18cb39750d8578eccb8d891beb4293cd743a6d4bad9ba971fb749e76095807cd9b9507d755d8adf6c7a2be95b51aae1aa0fca464721aa21aa,
    0x4da917db8a17b17d61480f2a7fc7fbb75dabc98ee972b495407014b72e69fbcdbdb7629c1d0ce3b3db251bfe65c700ab00b4fd187aab00ab00,
    0x6fe4cd9115037f2a39ccaa5f7e6b364669ede4c722985af0a7dc5eaf93ae362cfbab00ac3d63181e9286fd1bf9f0ac969e4b525471b6969696,
    0x51b6299243263193f71f3b3d5df95fae76f8e420bf95309d692949d3fb280e655c2b70f58c1eea8b1c5f6849751c7c6c5c7f0749c45c5c5c4c,
    0xfbe7240984bc7db80b5cd4b6dbedd3cb0e437cf7eff2320a0b9cd5ddc7294c69084c723ac1de268f7ef71a91fa9abada755941899a1a9a1a,
    0xae91ed468c474f4d681dc32a2fc3bef74da25c14a47f8e93810b9a6aa6677d378e1bdf26be872ccf8df2cbc744a060b0f0a66127ecf0b0b0b0,
    0xefd21b5d388a9ecd3256c9c5223d695f75f9f9d47c509a0d6159331863f2283e2b3a683b427d69615037d3398bec6c6666143d1db966666666,
    0x58c8beec91879e57435cfb5ab4a49f1bae3ddc79cbd0051618700961efb21ae78ab059ad96bdb657584b43d052c88ccc8c1b031b54cccccccc,
    0xf9d8d13542aa437155d35fb415ebc26ba23545991e1b6c1a719e5d1fc2b7029cde1249b46ed5c6f383df9d8da52a22aaaa0c328601aaaaaaaa,
    0xa1b5e0cce50da1330ed8f63c82b56f7374e3e3da92dfa1fee974353ca212ab2ba88a98107abf2bdf93669febeb00000000bbaaeaab00000000,
    0x5c82c1162e2ba45351b6bf3dba3ecbfb8fe8f12c066aa43bda68e13596b05943ee60b464b4a7dc9813f153fd86aec94116acc9d1b6c65b7396,
    0x516b10ee107e41cd7740cf5dc788d9e7facd653c15f67f59db00b0e27d72419fac4895b77b7b337d5ce575fdac6e86e47c878ce55c10e0a44c,
    0xc8448be842c0e8cb1f23391d92f5ced8a76ee0d8edd196f07cc181cbfcdec734af4ec20b5e5fcf7808d71b52ba9557511a2c69eb9a4a694b1a,
    0x8b94aa4b0052063d78463fd79d7b1b0f761bae6893d9b66aa4416881b61bac23dd0e7bfe22a9bb7a30f5ffcbf09ffe3ea0898414b0332c6cb0,
    0xd1011b460bcb4cc5c2ba34a2f4d613814ebdbb63084624d21545ad57cefb1422ca4f9aba672cd181dd7cee8f8a7d872966e4eb1966ad75b966,
    0x5a7de5175475db2776a5fe9705b9a01eb1ea1bc01ff7406cfab00dabd52e4405f70fead019a7ad6dd7aed63ccd34704cc317514cc93b254cc,
    0x725701ddedf33b377d824f59ebbc0fec9b0b6a3cf2d483d95a491b276e0bef5cbf150cb8c3ad43f4365c95d82307b01aa977be1aa664721aa,
    0x258d9b85958f1d4ec51e1446d34fd9e73e15ffee5fc46c0e205886dcd33247416568012a1527545845ef3d7f00dcdceb0074fcab00187eab00,
    0xd154a4312da05a6277eef8f3971d3f6178312fab15c9485c6dd94476910c1745d17b891c9b5b12a159cc2b3c3ee653be16cde91e96d43b9696,
    0xb97e31da926ce3731e4b46fd758875b9c1e34ef8bd685e416e7c78a746b9a49b9a3e5ae01e07e4608ebbeebc0cbba75c4c058d1c5ce9c45c4c,
    0xc35d5bcde1a25cf085835ca7a0b2ff3b443f9193364b5fc338cc29be09d2fad0436c5c732eb22c7f46bf87bafa21d99a3a45c99a1a49899a1a,
    0xd85ca1ebec07b9a1307fda6dd0056e95e50885b4c33a170f949eed54c64f0a8ffa5c04293788ff5bac8818e0e05334b0f0cd7db0b067ecb0b0,
    0x18614b54bc2dbc45db7e713b7d6b501b356aa285d5589d48149e6eb3df5147a0813cc26a979538287a7ec7aecc879b66660439e66617b96666,
    0xcb30a432bc9d2c543cac5b0d3a044489d5f3764bf971ee3930a3d7f2367c9584e77b94c8b21c54f49c470d8c888b03cc8c5f1dcccc1b54cccc,
    0x2bcce2869e12c3f9aed5f881a85b49ad6f622ea8b0c4d1008653db2b158af6d11d14dfc3b0efaa52c5e5690aaa21a9aaaa9ea1aaaa8601aaaa,
    0x1248b573d3475229b41e458e3fe839bbb5ce525458c0d7daeecb62666906e60f4b4a11d399b7caff7035df00003fcf0000abab0000aaab0000,
    0x6b75bb0e486e322e0d177058a3bc3ed4fa6dd9a3cde9f2d46ceb137d0960d2f3d19c8262b2c397562b173665729ebcf356c19631b659b67396,
    0xf00fd11d3ee9ee40a36033aec3cb97bb63fcc15de18af7ed3c3d5a3c41f34eb82c3242adc6989bbc4efb783d2c177ce07ce64c245ca55ca44c,
    0xfa6bf539a316f38b1b8b0d47f25cabb2f8275f8a119412dd1045f26b10fb072979f0bf9185df43686dbef272aaf75ac15a619a631acb1a4b1a,
    0x150b8e296796661b55d07ceb25bfbbd5ab0322f727670557d75d49309a737036fdca1a16aebb9427dad5e057a0d1b0ccf0a6b0ccf08cf06cb0,
    0x281b8067b87103b812572f4e2dfa943defefefd8197eff7329ee7d212b6cba3d4904e6024923891934e9eef56ef7e45966216639663966b966,
    0x8304d3c33c590c879a067c3e764c9cd6bb96cd5c9470f3ee8cedfd76735fe64824a6f69cb539d6917d8388768c63cc55cc35cc15cc54cc54cc,
    0x48b16aeec5a7c0b45695ad905228237ceb9cad8f669f6a3ff57291217278ac5be579dc9c37bc98f7e9a9aa9baaa5aa81aa21aaa1aa21aa21aa,
    0x6f37534d7ffa5b34f83c538afec50bcef7a6c9d2f5ee702766dcc51703c27a13d6c37da4b84b5914fe9f007f005f00eb00eb00ab00ab00ab00,
    0xadcee9a660092b45c39e7b7e1dbe2a7a3e08e21260eaed5f12fd973b9d391fcc43a98ac3edeb46ba594014961ef42c361e3e163e9eb6969696,
    0x79eb31356df8813d39ccffee5a75e8d33564f8c66a17151b2b799bf1491282dea568674d4bd65a983a494d824fc6cac5c0c4c1c5c5c5c5c4c,
    0xd9c855c5f85697411debd5a44a1fb17f0cdec47a8353393ee3f9ffe7b5ba965d53fc4e60c97e3599696232b29ada8a9a9a1a9a9a1a9a1a9a1a,
    0xa3229cbceaf6dd3f66585fa7d2cdbfe9681b73efc444d74d30f28a47dca341867befc475624c08c5a6f0a0b0f0a0e0f0f0b0b0f0b0f0b0b0b0,
    0x92e21026b1304ea52895e78c6bc17aed3fd3d65b386c735b49d79dcbf1b37fedafe00e5a49289966f18e6486e4ae442666e666e66666666666,
    0xa4d471724367e792317f405a42a454531df5670e1b725898d627be519b3e5062105c6be9da68192a9b888ccc8cc88c8c8ccccccccccccccccc,
    0x3bab902c4d6eca6ed18938bc8da01a1b1198c673ee408e0ebd7fde7f3841da692145891858ca806a212222a2aa8a22aaaaaaaaaaaaaaaaaaaa,
    0x7eb7b911c6e7a8f0e65fff1fff4efd7f6fff1d9d7d77ef1ff8d83fec21bfaac092c036bdf6a6d8aecb00000000000000000000000000000000,
    0xa514840a838aa632eacc39c40a078042b8490beaf67a8b255ce07cb6665b0bffc19f772b39a06be3f65e6e0ba7f753fc335704705bc65b7396,
    0x887321f58f56da5835894606c540e392c0ef0b36d6a89afd6d5919c4034f87fbee6da453d6328c86f8ffbf7e6c96c71144f8f68ee010e0a44c,
    0x8af2c1f600ac9c41241e3e62293645fe29ae36fac5d4ee2575ebe9b095c1d369db812cec99d7c7af3afd6079fda3c1ad095e4720714a694b1a,
    0x4e34e09e5f8b1b9bdd2c05fed2cbaaa58b00e591ad0b7ffc051f607dba88cf6f8626df89b74f6e77e0f1b73e4ed6faaa0d39ae4aad332c6cb0,
    0x3cf4e3dff50fdd21f7f131218afc5ea34c16fd9d1d6ba531a58a6a47ca64e0087e473d6f0e6df5bd8c68b1e6b202e2b5c952db58ddad75b966,
    0xd8a5daacdc919f8fcdb713f86924cc87c27a3ff676bd69bc582af3518fb1e3c96b09979ff9702395ccf5df321da99a54b25c66c79893b254cc,
    0xf5d926586abdf9aca5257734ae45611562deda58cd7943331205184936f6529e71df3cc48353f27f8a7d75197f9ba5161193929653664721aa,
    0x9db23b8c722072aa2f4eb5a70dca4d044e27ae91dfc1ac6ced292417a542960cdfdf4eb6f5ef25f700b178d05dbec418679973126d187eab00,
    0x2873a29e9dc0920269013b1ed215da1cde7fb2c60829e91465f5be697f983d86473be81739af2d64fe7d7466cd307696c9725e06abd43b9696,
    0xff0fded63f44ff95fd4238b8d62c5583c50fded1a04bc8fd4f0bc85e87c714ffc7f93e3b10a1c7e8944773dfa13f2ea3e1423aab04e9c45c4c,
    0xf82e9a74c5ba8ade8babe08034c753182db157734ffb75ec63e7f68258425e39ddf92caa495a57fad21fe957e9146d7e49a2526ce549899a1a,
    0xfcfdfe1e67bdbed5b3afd56500a2cdec6833b4f4efd3ac3ba6fb4854fbfcb43f8bbdc41faf68e550d0507e7d5780550ec11eb4b9a167ecb0b0,
    0x34823bebeef4b63ed3a0cdad9f00141bb6f477178db6b849abaa30937b318d67f90ce00151f1a3c4e231330c99687bbb3947f821ad17b96666,
    0x7adf4a3523df613e79731cb11065900f0dfab65e090f97d93d9c3ece0c700595977ef46b3f934fccc85d5f41dc283ef7a0385065661b54cccc,
    0xf2dadfd9d7d45449d96683d625f5607ba5765c90cd81b46397c722d4de32c191389bf3499abb2c2a2a77b0a31cca3c98d5f960fad78601aaaa,
    0x30f0fc255ef40d6bf99f9b243847613703ab14dfb55fd0659ba982bf28578a8559ad5f896987450000df69363e78a8643fec18777eaaab0000,
    0xa53aa31a2a1ee3537a956e6f435d7246a9428cce0aa8823ef243d82b1b451bfeea30f4da3722962ff412ea71ca6f6218c9b781c01b59b67396,
    0xd2ed1980ac57d0b8c4b412bf2212b2a31c4b73c6b27e715be6671ac93e55ccc523dee5e6d91ffcd6047366577f271112c6ccd74340a55ca44c,
    0x50f6e611538ef854f23f5de251433c2b1d84ec2c5b4090e825dbd6beba6bd8ba7f88f56215dfbaec5ad9564c4fa4f239a98e651a49cb1a4b1a,
    0xecbffae6e7f2c886c716c646b975c53a3028fd76a489a3a2fea417b90436c6f6ebefe83b3fcdd0d1602ced89c91dcb4f4e4b0d39ac8cf06cb0,
    0x9f77bbddd5e45dddcf14c8c800440f69d537af1ff33052ac7126c7faf60e07314b157d1bb56be6abecb0f328707693190d5af00d7d3966b966,
    0xa85218b8ebf3756cfbd39bd54debae87feb299044731aa24f77dcc78e632d217fb9ec624a3be48a34c1a777b7c2991287eda355e9254cc54cc,
    0x9a5cd05d9419a97dd57182f3bad21384569cb2763011dfb2a530f024077612ad7ffd1a17fb57aa0ba2d6469aa8daff048366ca464721aa21aa,
    0x6f9def66c8f6fe3011091cc7b3aa57db448b0ac88e34acf913a88954a997cfc3763a87cf55c7009b0091607dbefef948a434fd187aab00ab00,
    0x6755275625fbb2e1535ac8132a135b9a7b6cb9beaf2948bcc6fea26dc95c4e00d55bede35deab60afeb34a40f2257cddc5c5d25471b6969696,
    0x20790af5c04d58677d54c0a41fb009c3bfdedfce0e615d03e792c0e2df9e05d660b1c3450ff86cfc547963816f63e98bf0770749c45c5c5c4c,
    0x5d0c08afbc8c6fbd4926235393576228b703b9f9f4bdd8f7029aab0a5e08453eb592d5a2ddfa9a883a8e484e794cdfbcf1185941899a1a9a1a,
    0x4f57558fe6bfdd279110ed337a919df00ba7399fd13fee0dae7a432d412fae898cd370e76830f030b0cfa808f47f15ac66eea127ecf0b0b0b0,
    0xa8e4fd37d0920f09abaf0916da402f39efd954bda0e310a00c0f65eb6988659ff21fc9d7e3eeacea6cfe2f09392862a11b18651db966666666,
    0xfb94ec7bf65ac91dc3436a0446eb760da440cb774fd07c77d6b86599d45a13d7484f8e397784840cc4567a56ac273513a2190b1b54cccccccc,
    0xf4e7a84bb9e385e73d9ac8c3ff06e840ead53ff8d1e240463c2b245bfba8b777f509ab2f41200a8a2a547c6d268564f3e30d2a8601aaaaaaaa,
    0xcdedb4215251c9d8cb650ab5631d6c6febeebaafb0a9fcaa66f513b3c404673c3fdcef6e7b0000000087c51cd6ebd3573fabaaeaab00000000,
    0xb3e315ef776a61d9de19320754d3a03c1c63a6d20e6dc3d49396a7f72174c0007bb03d7116cbb12bdef32f8e3f506e66833cc9d1b6c65b7396,
    0xaf36efddf23d0b6d195b27be2cc3f42141ae1937ed4a7519012a3d3230cd79ff2c39785db4c4ee44347a0eda773ded5a66ac8ce55c10e0a44c,
    0x4d63dfecfb2299ac62c56154427bf746682e7ec59f6a3790c3fefbed3961498b50667129a3f4971dadc66766b557b563b8661eb9a4a694b1a,
    0xc20f44fa69bea2b8a02882d2f19601bf9c013d1f3eb77f856122521a297f6e56b93e7a1fc093f65ce01ad7dffe1bd05cecd11414b0332c6cb0,
    0xc662eac4ead7cbfeb1194085050784bf85fc6d3b2bb809d4318335956e71ff36285604970a936e83ecd173a83a30eddcc1ecfb1966ad75b966,
    0x1dfbabdf0da994b5f5aee798233853be05467350dd6fb0193b29f0196c626c54a9e9b56f4c1df2a7cc6e20f1caa64c57f743dd14cc93b254cc,
    0x9dbc06adb29f2a58e1b13167a6fae1bcebac50b7749479f7829bab0be6c581fe62f7586da0acdc6fa27d8016c6d5a4e5611d73e1aa664721aa,
    0xdee77f9dfb379a517892a7b4b5e9433d6be4e6650da1c5f25faf2e121f6a2019eef5efca00fdf57e00b1391b5770e0abeb64feab00187eab00,
    0x3170bbf536e7207c31d4945412ea62144535dda8b6aa0e576f36b4bbe9ac57f1b967336c4e62efd8fe73010acfa57708d1ac791e96d43b9696,
    0xef73d7ed6be37e004d6ff391a747cde8514b0f221e4f64d3f48be5c0946cf7641123e9d0743e6d4c94a420fafc61f5b99cc5251c5ce9c45c4c,
    0xd1d5fb13b900f1b2b95203e42fe2b8ef1d93baadebc168d8c818effae5311d1782ebbb52f03e962ae2fa7b84025b5333c96ca19a1a49899a1a,
    0x878e51d1d45de9dc7f08ece394643f202c539cf2758ccd4425db35424f83daa4f164083060deedf070fcecdb7cb8879e05c56db0b067ecb0b0,
    0xa5fdfebf7df5b3b5db1d902cdb207afa752122561d8da5115d165c8725fc378ce4e4a3cc82073986eab65a8215f32d58ed0429e66617b96666,
    0x286ba510f520f4cc552d583d1d6850cd8e6348d5a5b65114119facbc6f5bd84a573acd08885efacc484df401b5fd7a91585519cccc1b54cccc,
    0x30df5c81d7bcb0f3da58a0cfac259a0ed3baf4537e492cc2eb53252d7f8ba118ddadff2a00ac8c822af56450532616d6d51ea3aaaa8601aaaa,
    0xfbaa67d36dd9e3733163711bd837508d422c3b36afb90a5f98420c26ef6fea939bc3e7000077df0000829ffa5fdc90752aabab0000aaab0000,
    0x2b7cc41970eb57f5587c5047d01e6dd69c39dc3eb8d907d94b2678c6971f642a33b59a711adfee82aedf3ad6d60eb7060b439631b659b67396,
    0xbdd1e94cbbe38097bda0128953206c8ea7dcb3672b8a215fe08d29f395c9e94f797dc05e4c7d385fa4723f4b79392ffd54364c245ca55ca44c,
    0xa129055b53c3e36ab938137839ff7822159d62d853a3c31a08dddecaf98b625aaa7f5ae0aa93eaf7daee1ee94e9c8f6361639a631acb1a4b1a,
    0xc36b69bb3da279fea762ab1198bf8894a6f916fdbe0b45a1f7694e452a8f14a60231b0edc0f7f0a010fe5c3ce70e5d1aada7b0ccf08cf06cb0,
    0xc847c4364eb26f4bfb20be39ad9f6f442cbefa57cf80a0cfa9c13151bdded152d7fda01be66960056cb1d528f2b2caad85236639663966b966,
    0x16e7b33bd853129f6937958605bfa7dab31b8a5036f0797fc067fe9193667563ccd288f74ccf4c15885d8715d50b6200de35cc15cc54cc54cc,
    0x3eaae3adffd32965a7ec4ff5c11c2ae4b232fad7e522ccb7849fd2c9d5b04c2a7399aa632ae9aa78aa5d80d4429b8e359169aaa1aa21aa21aa,
    0x5739cbdd3fddff587f1e4f6d4d592501a042c01e563d596275a6073ba83654a678fb0063005f00fb008df9004f5af5dc7ceb00ab00ab00ab00,
    0x5ddc7ef626e655bf00d4ca8c6f1a06d7d25004561c96c27a3dd7713d9bf2a230138e2c2eb6e836e6fe386c6bca03dc19613e963e9eb6969696,
    0x11ffd5f7f95ef6eb114fd00f8b63cb00e35fd687ce8d68a983342bede2f93daf46ccd0c03ca8b898f451e24f9b4e860b741c5c1c5c5c5c5c4c,
    0xd056edf0cf759bffd9a23a94ef23185f5d6c0923830a422ed1af3d9649960e7ac392b86af800f2ba8abb7cbc2435d31cd99a1a9a1a9a1a9a1a,
    0xddfb0b6b49518da5ce80887ee0906aa6a6c9cf58f46915c5f63b6de68c4f2db5c950f020b0e0d050f0e4b0a80f365267acf0b0f0b0f0b0b0b0,
    0xf54f86d5b4cf82bebdb9b4e4db933488269b7ca9b259b7381ce5cd95dade8d83038eea4e6a2aecea4833ae988d8411daf9e666e66666666666,
    0x227be6d35db93f09ad09ee6f6cbcbcf83cdd10d414525fda802458e70614b05cde840cccc0cccc04c03de77095a3341f54cccccccccccccccc,
    0xdfdfa2fe66fd02dfc9178906fb230756d8c5e68390e4f262beaf5d26e96b2723712a0000aa0aaa222a55700c2ea5ea8221aaaaaaaaaaaaaaaa,
    0xed2f2dabb8a65f5f4f3067a8f94fea6460ddfddfc97d9af9db8a885139c0aa8cbb00000000000000009de2d3e6f0f1baab0000000000000000,
    0x88f335add9ca454f2f622d275b6b22781fa52b6ef41a46dc416dc4bf2d09c9f87eabcd7d31bbf5e4960237e23447dba596d314705bc65b7396,
    0x99f36bfac9e04fc86dc68ec0cf8d5451f7137945a95549607d33f093f579f97bcce71c0e5c57aef9646fb6bfe23656314ce0368ee010e0a44c,
    0xdbc60525dfaaeee90565bf1c91cb8f9a2090be7c5d70763c046d4e53dfebd3f950a17498ffa09b6f785b9b96cb1181435a3acf20714a694b1a,
    0x1faeab4c4e1fa4467f0ebe0e4a08b2fecd79ae9e514d45a54d91ffc0f9187872a01efcbf6cf6b9ffa08efecfb493c664f0798c4aad332c6cb0,
    0xc3d0b6ddecfc39cab3e6c553c94a43fc7d1a65d4a3b60f5579c63789c11b1e5f28e65910c416bab5087802773b0d477926b5cb58ddad75b966,
    0xe77b8e6ca66d21ef656bca2ad34f81686783c5bcc644dcd137baf98804e8e9714cc651ed9e7dd6c4c8bc95d4ad69187bcc147cc79893b254cc,
    0x93fc320731346f3d796fd7cd71e4760f484c567e6da7b30160ef84abcf758b6b0a7d7d91ebd5ed5b8ad9d0a5a0367331aa9cd29653664721aa,
    0xabfe20a78f59e4b81dc1f1493a90fcb45fd539b22e4f916e1a1cf998e4c16ca80002fd2e60f5ceff00903af7b429bceb00d3c9126d187eab00,
    0xd08970cbcdbf38cfaa1bd4bee5a1b2cf5334c9b752de4408d3bcd3e375c2b7e6d6240c1b4aa73396ee5b121733e6d3b6b6764e06abd43b9696,
    0xb3ada38dffe145edfe1a6a704c2f86ab5b4e87ba0425f5bb1bb8e4dfa3db3b141452d3f5a18a66a88476d93d045ff44c6cb86aab04e9c45c4c,
    0xe85d9432c9ff8e1a943d9c7ab3bd2b6a0bf931ccd5d40d91cdbc06fb97751df8e2009ccfd4d54dfa3a9e0ea15bd6199ada90326ce549899a1a,
    0xc5c9efdc1c8b25a0192eff56fb56b3da4d633f18e81291abcd683e8b117fffd020c7d90583ff6330e0048caf1c5f3cb0f036b6b9a167ecb0b0,
    0xcd2c69ed1c19c2af41cf42bdf758f58e39f19f24ada9b18eefa73587e7bf65ce02640e770cf3e7ea66044788f1921be626cbf221ad17b96666,
    0xd16ed63ad653d62e6f3d7fb84ab9d290db3e5c4e992e32b0503fdf86ba9f2508084b367491e03dcc0c3cfbd1b3b2b3ccccb44065661b54cccc,
    0xc9ff58da211bcf38dee7ec4b47a5697e52b259496edc7c26d6be798b7db1afaa221423e653bf2528aa72f9003d1081aaaa7960fad78601aaaa,
    0x9c60a8652bcdb0ef55dc285cf67cc14031cdfb88589cfced5be8fd7af0f3970000be68dadcbfcf0000e89193f6e52f0000e41a777eaaab0000,
    0xe9ed129b8b27fabb51bdd3c1fba2b4324f1de17c507c0a6a5bc0b6c98b2ebead76d5362816f632a9eccafb4f319ebc63969687c01b59b67396,
    0x9796019ead39455d3aa6f5d366a51e7e95ea26ac81091f43a0e958375fbd480570efc6eec87c7c0574ff0d7a45dd78645ce8d74340a55ca44c,
    0x590e5e5464dfd29032e43032af6bf1d028a7c8fafa8ab3146dfdb33fb981aa07cad9f2820be4f8d3facad3aa971fbac35aa0d51a49cb1a4b1a,
    0x4aa46e6e3f64715dab7f7f1abede1fbf953fd0a3e903b8177e048a917c35f09be0859d87be51f06b30dfd689e05de0ecf01b0f39ac8cf06cb0,
    0x9399ef5127f5c66e7daa05a9fb38a0b119b677e23fae0db229b0e47c3f95ea47e660ade1e95f4ec7aeb06f01d5df2c6b66c0e80d7d3966b966,
    0xf9a0d427b8c51956554c9dfedd732ddbc5feacc3de3312fd9ab8d79e13a58cbe80c4adb4827ac0a3ccebb0b96b17cc55cc79355e9254cc54cc,
    0x4679c29810ba4b3bee4addad5da5bcbe393c43ddd0b04c656ef77f9da0c2af822d9d3f39f61a2a78afcbf7503312ae1aa1cd2464721aa21aa,
    0x6bdc47b0860aacd21b1969083d5b265a6b408216b9393a7959d1bf859fe500cf005804fef6f700d900586b9478a700af0094fd187aab00ab00,
    0xb834cd6375325ec532f35b59bb44a59a7bcc3c7700acbd732abc3eae5fec2af6d6ee173643a826147681bb05657e3c969ecc4a5471b6969696,
    0x6463bd752c231dc3d3e7322c3666322b51b6b3b645d8ab1305b6957d1c4854e8dcfc5cda56ececb89818e5f1ccd8584c4cff0749c45c5c5c4c,
    0x7611a67ff8206653cb94515aa95ab7d618cb1a391fcfe270db29b5c63baadaf28a583b90af7afaa86a8ffa1e29eaaa9a1a1d5941899a1a9a1a,
    0x8e1fe2fa6b51ef2d0dcd016a3336dab59eb0a5af2785b478e4b287ffdb2070c0e00ceff554604010f0c217c514b0b0b0f0266927ecf0b0b0b0,
    0x7addff2f4e2b45880f1bbea1c4fd6bd8c1631f3f2d6670967d78bf9a8a6ceee8a4b9d2d679ec88e8e6fb4132c946e4e6660c351db966666666,
    0x57a9bd1c7ae3e89753ff3b15e4d7df1fd4a76a0e7cbf4017ba8e5e01cb88c4888c67622b48c84c48ccdf4a49d7cc8ccc8c5b0b1b54cccccccc,
    0x6662736ae793301266c530edc498e37d680d822c30e8ebbe4e0b9f9cb5a8aa2282cf03b3e128a880aa18baa209aa2aaaaa8d328601aaaaaaaa,
    0x88ef92a16477dcf9253b3f2c966d3d6a217a2c5b79d18ba909d2c5b1af00000000b23eceaf00000000da99cbeb00000000abaaeaab00000000,
    0xa07513cae57583e3c0653a902f3bbdecc20aab28f76182e649ff4967120cb03f746765db7ee6c39b34e47b8b66307911162ed9d1b6c65b7396,
    0x63617b573dfdef9dbfab71604ee462841f75a2806baf6243e0a77e54c8eff5748ccfdd38e8f14cf7b06e2f4cccf3a4646c8c94e55c10e0a44c,
    0xffb9d07930c6549dcdcea8cdfbbd8527132a4c8d8ed0a37d013cf9c03a8dc2f31a9742dc9ab30b539addd75a7a61cbc19a95e1eb9a4a694b1a,
    0x1b5ebfdbdf741c2e25a6394f343a05858de8b3854537d306f4c36cf2f0959bd620edfdcf70195e1fa0155eadf0d93e3ea0192c14b0332c6cb0,
    0xc337edfab396f8cb88dee5d0b1ccdbd179918febe6486f24e1f9b7818466b7412c06baa164f437ef4eb4e333863e41b966f4ab1966ad75b966,
    0xfe126970714f023b19240d4130b65c01c35fe788bc532963e6fb9213c41b1edb84f6b5ff0c07f5b48c3fa342c0d20f48cc8bdd14cc93b254cc,
    0xb78191133cc305ba5987d401a74c472a48b943e2c54749e70fff6e920a09ef7aa7d50d9a28aa5f522fdfcc3aaec7921aa9363e1aa664721aa,
    0x22ff5d3a7336a492611ff716f9956bb15953485735d58981ebd5bbe100ff39db003c63cf00e960fb00c15fbb0091fceb006efcab00187eab00,
    0x97ab76f339b00fcc93e9dfb731a5182a8b075930f3b182d579a77596ce3f6d26d6e8bdb49eb603ceb627e17c1ef641969eac611e96d43b9696,
    0x40c484f4a247e7cfdd36e14af7d37437e6f4c3002e5a5239243de57c1c72d3680cf26f2c70189edc54fb1ea40c0db74c5cc7251c5ce9c45c4c,
    0x3374471363dd04cfe93dba5515766a4c4a224f31fa6e15a13ac7d7dacad1239a9a06f9b2ba72c2f09ac9871ada70299a3af7e99a1a49899a1a,
    0x2ebd6bbbe8747bed7c502f6a6d5604051f275f7598127789246bdb70b08e9e20f0595750a0345aa08089ddb0f0475cb0b0cd7db0b067ecb0b0,
    0x6b57bfca9a43ec0aa7f5d807f51ab307454c23d9c30d0e44c7575186eecfdb20aed6a3a660d627646e3cffea2e078bee660639e66617b96666,
    0x35b0637516fd7d58933936035551da921cbce34a900a3a48daee4bc8c85c72c8cc9b5b40cc4771884cd7d9cc8cdac2cc8c551dcccc1b54cccc,
    0x7e9adcdeb87075ee1bf2049e10b081a0afaa04e563f8df704706b8a8aaa789a8aaf789a222b3a9a8aa4289aaa262a9aaaa0fa1aaaa8601aaaa,
    0x76a3216005403b5cf99ea45240fb1cf51c5b7868c33d33756cffa700008e1f00009eff00002bf700006f3f0000f9cf0000abab0000aaab0000,
    0x5d78fb67d12821e40454643ba99b629a55947d0e0b83b08299a3fcb516bd7e7f56b75acc5acf7ed3d403e60bbee5361176c31631b659b67396,
    0x6a2004308178e9fcd8516f6126abf3cd97cd01c7b0e48f1ac4d5fc52fc97dc768c6e5ce95ca568d464ed3c69c8e638e07c654c245ca55ca44c,
    0xe6f250f8a1b2044f20ff73bfad230017eb71578db3ac63365117ba905ad3f05138ef5acb4ad3faf3506ad2e2d891bae95aa39a631acb1a4b1a,
    0x26a98ca7f7ea85baed5ed4c3a4efede68dac643dfe22c37f36e1b03ca0a7f065b067c0bca01df09ce0bbe042f0d4e08cf024b0ccf08cf06cb0,
    0x8a58c4e84bd39d66bf557ce9916421eceda1d985132254574db5e6bf60e4e673e6e32e89a4e32c7706776e432efb26d9261b6639663966b966,
    0xe08e92674d0790f7b3f5e18cb69a954e30b90b360eba89389e15c894c811cc5d8c36c826c86fc8468c53cce788f38c51ccb5cc15cc54cc54cc,
    0x73539ad6379d311fab0212d26703c36fa6015adaced600f8d5edaab902ada299029d2a3b828faa29a2fbaa3baa052a81aa69aaa1aa21aa21aa,
    0x6c6d63a758c2747bd9ea5f417476c9de511e7155c565f118ecdf00cf006f00bb00ff007b00bf008b004f00bf00cb00ab00eb00ab00ab00ab00,
    0xf11eb82091d6131667091bd6d482635e7700ba44345d0cc7a93e16ce36befefc3e1cb6d65696bcfe1eb4b63ebe6636b69e36963e9eb6969696,
    0xaf4c10514be4c1932de5e0dcc511ead531dabfb33adf8f6b443c1cdc3c3c5c7874b0f4b47cac7c7c5c280c0c342c6cfc4c5c4c1c5c5c5c5c4c,
    0x77b01c64cb31e5cb7369bcfe531cd259924e08789c5ff111999abaaa3ababa9a929abaaa98c2929a92da9a9a9a8aba9a1a9a9a9a1a9a1a9a1a,
    0xeab5c5ea06ea3c72d7a6079d068d4d11bb4dc7972c12a4b62cf0f0f0f0f0b0f0b030b0e0b070f0a0b060b0f0b0e0b0f0b0f0b0f0b0f0b0b0b0,
    0x3f3393be65e4e1cc0bc54d101a25aba88b5979bdaf81a58db9446ee6e4e64ce6e4e4e6e466c2e6e664cee46e66eec4e6666666e66666666666,
    0xe1f27b4a803edbd706f9d676df21d8139a743a325a145b5f54cccc8ccc8c8c8ccc8c8c88cc8c8c88cc888c8c8cc88c8c8ccccccccccccccccc,
    0x9d97899ea0c44311e4027bd5f58782905305cb96a6052e1401aaaaaaaaaaaaaaaaaaaa222a2aaaaaaaaaaaaa22aa2aaaaaaaaaaaaaaaaaaaaa,
    0xb38ccffedb4e801a2a79ef2f40dd9e99e1dcf9a969a98aaaab0000000000000000000000000000000000000000000000000000000000000000,
    0x63c499e68226bd8df9a8bf31e58b546bab1eebefd5dfa5db368a1cedf29fcd58728e9bbc75f384eae7a5ca5641966618336304705bc65b7396,
    0x89788ce98db9e3bfbbe0b2e49100133c88aa11e3099f3d531c509b7426ceff098cd673ecc3f7f84c673fc451dc3c6ea8667c368ee010e0a44c,
    0x45ec8df7458644cef6a5b95f977580957ee6ff6ef8eed59ad22bee008da763024ea1fffd4f741d7e510102ed5b957d27796e5f20714a694b1a,
    0x14e66c478f01da53fb509426f5a2be22d055e62dd9af496df0479b6ea337dcdf94738fdeeefa02a44e3565b8c8a9f20f2f84ce4aad332c6cb0,
    0x10552590fa85f9dda37d5d25be67747233a7f766aeae5503e6ac8554c0d0e184d5b4f3566502a1f8b8cee594f72e8d382574db58ddad75b966,
    0x57e2a156830a787dce12a65c89a18ce7eeabae32c4e3ef6fcc1b16878a05afff9a01319a4bf57429d2dd2f126beb87c4904066c79893b254cc,
    0x3c91dffe32041f8a5e3c7ae8fafbdf87b34e0e0257d6bfa1a2b4e68fe54f860681646775e34841168b0407fdd53d66c611168a9653664721aa,
    0xa186543a783c87f4ee73f3e40b2f567ebaf20c6322dff9ff003400b296db2c539c5595c06f42b4625f9b52224ccb611a4f12f3126d187eab00,
    0xf92acf0830eb1627fe24e1afe0a6e42609d7c5bd7b2f73fe367a57935874ee215bfe0e5cc462701043f55060d3724f16eb0b5606abd43b9696,
    0x14b1101ac290df7d22bc70ae5c3468b69ef5c74e05f2fccc1c22f4b9f50c984ad033e93f36201709833693aa7f27d7379cd25aab04e9c45c4c,
    0x42a15bc009d8792c25bdae02aeeff6ccf05d5baba87bc3fa3a227dc89d3058e7fbda956ecadc89345964280bfa11dded6165526ce549899a1a,
    0x2790da29bb4246eeefc6acf2015c98aea65d9fe7ee6fbaf0f0d4fdf0d7ce216fc78d04bc84be41862d20781e8596912ac1ccf4b9a167ecb0b0,
    0x174a2f86f6187a5c7fead4c520632df47f3517518ef116e66ef03a640f3e917320bb5219e53b9153054644960167db2b3d6eb821ad17b96666,
    0x57101165a3099c0daf81a43c0ee9ff353aba7d8fff5ae1c8ccaef60e7a9fca5b09600f50cec4be47a9e47659183d5221be107065661b54cccc,
    0x535351b498010fe0b70ca778b1b320374038b4b79e4f352aaa768fcd4597513695f3672aeed31895434932e52cb259f24df960fad78601aaaa,
    0x6f9eec864faa369fe96400193dea7249fa1d8f277ba9fd000058b2aad002c7bef76344a92cf1c0fecc8c6cb7f88bf0ce556458777eaaab0000,
    0x57e4c1dbe0776c0069e02f784da8ece67cdffe97bb3baeaffe87f360e1091192f1dbd871d82e100cd31d2068bd5461d8dbcf81c01b59b67396,
    0xec3e51fa746d95a43f5ed64dca8070fa5530e18a70f37441d8d83ade2c5de704487b7a4ec7eef12834d0ee2dd4bdff74621cd74340a55ca44c,
    0xf5809d2395c2effee3b081bed9e0a741d682a16ad193529a3ad1598e56c6ef5cac256dc4393a10e22941d02df2b7444d43f8351a49cb1a4b1a,
    0xd4fe17a16b8fbcd5c6b55b3d07fda44da9e1617e5b54f0fe5049d0558c749717fa4fed8a5192d50194348f5f6414753f241e8d79ac8cf06cb0,
    0x166ee4e09b2522e0cb12c5fcbe36a623c08f73aeda02661be692676a2650617a1c7d52307771435a07be09e5be67b9c0dfe6d08d7d3966b966,
    0x3a3f7717a389f1c573d9572390a80f90fe804c6df2c0c89dccde0e73383be5d174fa2df7882c34ba1411f6d1bed7a4245633b55e9254cc54cc,
    0x6cd00f47d26eef25fa896da86bf3b9e136e2ff64b894a849aa17856df175bc3e2d75c577a513d8f79553ec533dbcb2c2c174ca464721aa21aa,
    0x357a25d3e6b84aabfe1f89d09f8e8a5fcdeafaf3558f008b0086c2172363b732b2948847b45e949e52f76f1615a07dc4a4b07d187aab00ab00,
    0xb18754b8f7bd9810bc3d522dc722e1efda7b6da31f5cbe541ebf7192d877682ce87453b1e4fb7e3897464147743eac0be5449a5471b6969696,
    0xb2ace84e6e6b59461888ba0cff2eb7226a7b8b529454ac6c1c8ad7a2dcd299c9370f15c1847ccd190c12dbfad138c65af46b4749c45c5c5c4c,
    0x9e204be75d76050e2b93996d0adeaf3943d1cf3823321a58fad244cf12f351a26a2a9aedf97ca5e400161966f313d4bdd15c1941899a1a9a1a,
    0x6a36ad30e0f78e36fe32bae8666142ee8970b77ff2b050e0f081f526ffd5870af84d85bc92d38e7ca41e25322d1ed403c69ce127ecf0b0b0b0,
    0x751a279646c2998961cbfe1ea1d9739bbb206fbfd60ee646624ac54db01fad88d2922b0401892ab0574e9ed5f785a9a531da51db966666666,
    0x9ef561934fe5e00f0a7c65e650f7fca14e7aa59c30cc8c0cc637a7855d8edb1ce6e917f8bd594514e23ddcb2a579531065d031b54cccccccc,
    0xb1e0ed9df9b5c1f04dedaee622b1794cc226ccfbda0aaa2a2d51c2939ad59f400d23b1121740eb4db771c905ec9c8a3cf0c2a8601aaaaaaaa,
    0x74ac9b64ec45abcdad65d883dab1bfeea3fafaedb700000000327a831e21b3ea768910a90a7dcc157c47249e33757ddd3fabaaeaab00000000,
    0x6a7c0beaaeaa62617936d0014a629a7ae925cf6da6733bfabee9162076b6d45e176d00a849ed4dc2154e0e4bd308ae76c394e9d1b6c65b7396,
    0x45cecf29386e3cff02eb75e284df4d4cdb67f101c8496c29184b907bf41d00aff5565b5bc76c137db4a040465d7edf1a12e20ce55c10e0a44c,
    0x79e3e7c9decb44fabd0e1e36129de907c2663bd5ba4bc29bfa30a817a392b226c6b76dc15a3c614c21ed28e15fef643f21d421eb9a4a694b1a,
    0x6373938e0ffd6c76ed869f57c4b82c8bec5a7f580015e4e4f099ae5ef4e9885792991bfead2506df244de794532409f99f9b6414b0332c6cb0,
    0x5959c591c038d62ea5d09028fe51cff85afc5cc2eee59d83e6c35cc40659d33d4d3df93100d8956458152f3c92066f30a7cef31966ad75b966,
    0x15ad2db6b220950c054a51dbd1f2c99d3c023cdf88f99fdbccf6de7292c63be119e8c2919427b249bab6443991241416f91dfd14cc93b254cc,
    0xa4d94860bf7d33753dc3633f543517bdba28dd80204ddb71aaf31f25e0a735cfc3a633fd04dc1e550d77db1d443ed4e101b0dbe1aa664721aa,
    0x95f7194332185874dbe449e1105a37f052eb7f7d0075aaf700b706c7bb5a428c3f569969ddb080ac51a39c09f57fe0b86692deab00187eab00,
    0x9cfbbef0136678e237d1b75128a57488de693bc2efa5a7eb6decd775db8788b28333508fbc9c01fefd9c60088537f0da1ad691e96d43b9696,
    0x38a50f7510e52bd51e3e2275a9dcd5ef00f518587c60ccfcc8f8a76cae89cb08ce8fee0b5c61f4613922b2ea41821e43ed232d1c5ce9c45c4c,
    0x81d31fb1b916631f490c90001b5d4be4d755deba9ac9a4bab26d906f8d26b6fc7d4e6de91869cd594d21667c4ac71117d9d5e19a1a49899a1a,
    0x70f4b4e1948aa699ae23f0a60668fc1d4478f19070df5df0f0506a936baeb107ec9d18d34e32080ae98efa191d3abbdd810725b0b067ecb0b0,
    0xdbdf1b457d92304bcb90a9e1905c354279df72eeaa179bc4eed5e422ce14c085a9fbfe46ced85fc56d045f2a89ea5333710269e66617b96666,
    0xb9fba088d03fcf66a851fc59fb3ce8977a09bf844c4e91ccccd78177148222e7d4828ef5f0462f45a26a524d3fa737b1085d19cccc1b54cccc,
    0xb2c3bbdc723bbedabf7219f9718d920a32ad3aaaa3e7d8aa2668571192d67583fb1a5026fcbc4ce6185ad31b2fa2aee631623aaaa8601aaaa,
    0xf3b8455931e18c2098f48e896f4aea4c5ae6ff000059eb0000ec1bfd770e534231aa953af19982128c88025939bce17b2eabab0000aaab0000,
    0x129cde7506427ec099c6c7f35c62991159a1ba97fc372603be1c21846f47ac64c634f06dc004e82fe3f686f38059d6065bd31631b659b67396,
    0x3fa44d036487a286aff448d14656c46c24feb80bf87f44fcd8957c2c4b96279bf19c236cb9ea06447c910b5c8d1ca7cf42e74c245ca55ca44c,
    0xd95b16d6dd3a08f84ef078ba234ad097f2f7a286eae2dad9da04bb0ba76c24a9d752c8433a772620d30d5bdd6c993f2569339a631acb1a4b1a,
    0x4a922cb21a6262db20c276bc6f7fa328b4fc7016a0f720eff0950fbf0e98224c44bb258cc1036943d7ac3d08ef1b6f693c65b0ccf08cf06cb0,
    0x7c4aebf3ab40516eeaff70a239630ee265eb2e974c856687e6d4552ad9cbe274ee2859798351ead3755e98a64ae0fa3cc50b6639663966b966,
    0x74c9575bfe629518f893ddd66f5e78515508c8ed80d280d48c1e337282fb3c9aa1d81d5a9a2db03b9c9d475cd13f445594b5cc15cc54cc54cc,
    0x4cbe56501dd8519314d2d8b56e5a25ff6a5a8a3da2b7a0c92a377f9b31f29545dc44c24c585b0d761f773037d0e7e13485e9aa21aa21aa21aa,
    0xc55b3e7d55d3d3ab6af47f4f1e41a1445a6e00f900af00bf0055bc14445e9c636964b91cd4c2708a62136968f7d1f516f8eb00ab00ab00ab00,
    0x24f8716f97fadc9349f17c94ba35bb2c3550a03cfe46be5c3e5f73b19c725ceebad2020b4449985ef952bbac9414762c733616be9eb6969696,
    0xd8c6cbb6e29fb5bbf0efe9bfce831e4f76e4a0f8d08094884ca8f1d4b56a74fb031fdf1afd8e8e9a083139e1c56fe68b950c5c1c5c5c5c5c4c,
    0xbf57de7da9e114765a4e0af76bff98e3039832da189a1a38da8029b7f141bb4db77e1a1e3e3c4a72c148d3f50606c61c699a9a9a1a9a1a9a1a,
    0x5dbeb6dfc214d2b1352b2f27abb0d7cb87a0c0c0c0a0b0b0f09de39d51d52762a7a3976db08b5a04ff2c87a0938d906d5cb0b0f0b0f0b0b0b0,
    0xf25bb94ffffe5378586d3bbe15dd836515ce0420646a6e648665a47abc0dfa0b8c0bd89d6bacc2e7d139a10236dc318af1e666e66666666666,
    0xdc79fefd52f506570859e423b3610e0c44c4c088cccccccccc79132e4de976ba3f0378b1a0f541d0e51c5f8cd515521f54cccccccccccccccc,
    0x459f8de89eae7501f97dd4ff098325baed82aaaaa222aa8aa2a4b11165b342a8f67f766d5816d0250f58e7621c4c269401aaaaaaaaaaaaaaaa,
    0x921f08e7a837afbabaa7fd7ea3b4d7cabb00000000000000000ab78248cf2b657475d7fd7dffdd777cb3aefea7b8a8baab0000000000000000,
    0x11511b1f850200b5b9a3737671872b8fecec11f6cb74cfab6ee8ba8503365f54906b4a6b7b834c0e0b2184e33e22f3659ebf14305bc65b7396,
    0x97ee4ecc00efb5337f4b6452950fb96d504e5cefe6d6da790853a7de96c52827a3c737af8c2829ec3ba4212737bc64c15ce6360ee010e0a44c,
    0x50d1b957cc87ec66b850f59340d7fef902ea8948cd97c2fd5a3acf6eacae8b9933b26e71059a777593b6292d6b13ad4b5a0de360714a694b1a,
    0x676ba7ab1e06dee26483f6cff9db04ff301243a369275f87f059eacf82799af4e33725251f061e7af64622a48c2a9cd4f09b0c6aad332c6cb0,
    0x57a8a3b6f979fd92b4c7ff778f54266bca920563fa539563a680b8dc7d9c795c6a8b1d466dad7919ebc329991363214fe6704b58ddad75b966,
    0x75c2e42500387a8c76db1d5e0d3b9ae8cc5e9bd4d6ff2bf78ccb903bd4eb70c363504312a415fdc33a0094b83bc4795a8c48e4879893b254cc,
    0x94939bdddb38c555509b8655bc3ae525aadd554087ec6ffd22d0ebd46663ed30fefb371b22b3a57fa7403814a16cd9a1aa4a42d653664721aa,
    0x81424817d00a840392eff31ade47e3fb00e214f20ef216bb00355bfa59b8da105fda812eb051a15b5306fe911cf67eeb006799526d187eab00,
    0x613a41dc11ec8eaed2549ef5ef056fde7891707e185cab14feb96093340d4fa3590163b1ff943e84ad18944cf1b699f616e5c646abd43b9696,
    0xf1717ed37e366a4f34919ffcf973476058bf51625cf375f4486a4bfa806c68aa4fa4deaa478f973d1086b73d603d554c4c5fbaab04e9c45c4c,
    0xdbf0d88d4894002d05eaeef893f5eb1ab83307ac359de90afa6e42740a2aead10672bc58dec52f14e58c676ce3725b1a9a23326ce549899a1a,
    0x966dab6a55de6737019e47aa30d6a2b0707f74b2e95eb5e0f0ed28c8e75b998d7f4a7d3489342209cf82282d2ed5ccb0b0f636b9a167ecb0b0,
    0xca5192303f1ce233ae3be11a8fd376a6acdbb91c7158e7ee26b0c4f522797c2d6ca877e91b0a28e5adf540017d441b66666bfa21ad17b96666,
    0xf4d257e430c4362f79ff75eda5ad070084f3acddd1d4d148cc33b7365020ef14537a7e723b133581a240151d6d1cabcccc7e4825661b54cccc,
    0x61cd6875103c4afced9543074731aba208004ee2bf295daaaafa8e48aa564c42f3e6cdde636581b965ce345b131843aaaac920bad78601aaaa,
    0x1de8e14c16518321069c0369eba5ef00008f521eb2d5ff0000ff6636d67ba35d515f9ac272b912e72ea5e0dd5cc4eb0000b01a777eaaab0000,
    0xdd5441bdc65e4767853721c1b80948344436637f7bbfaaf8fcf51134f9b634100d40cb5ba79440b2e3ee74c143f3bec396d017c01b59b67396,
    0xa856fce260926f80fc6a06e1d9c7e8f76c846f4b59b714e1987ba4e764733cee13a82fad871df3a10873754aecf76c244c44974340a55ca44c,
    0x4fb3f00efedd78c175a96474b78692b7b0954ecf964cea577ae2738ebd9b25c817f1dc596cd466482bcfed2423539af35a084d5a49cb1a4b1a,
    0xe76be55f6b58a1365b45d09a0cf870cc00bacd07fae6b013c0bedc8e9e5e150d6d26b6a6903a6cd724894651c699e0fcb0d60f39ac8cf06cb0,
    0x2becaf5f8c3f9c460fbc779907578e58acf5a1c145f740fb24f4fb5035d3e1dffbc36aee7f3a39597fbaa91899a3862b66d8e04d7d3966b966,
    0x1d7a4647d6d48057512f90475b5e88548cd57e559935c894c8faf06734120cd33b59125fe1980b8c3b570d5f7017cc55cc9c751e9254cc54cc,
    0x40be6e94387b2b9888cdf4fbbb3d224fa851ab73cf952a27a21c625704505b24e0cf479ce12659d347e2b3dd0321aa23aa14ca464721aa21aa,
    0xfb2973ca4c66336095dcdf1bdede009f0096f81a169f006b00224987e76f74a89ff288e5236a74be453cf334e8db00bb0008fd187aab00ab00,
    0xa9f3756054828ff5e577124e28722c38b62e755f2362b41e3452bec7f4558ddd5445b0d6fa841af671dc92e033a6b6b69e5a5a1471b6969696,
    0x27e9be160b680048ff452943bf14f05c2c7ba349ded84ce4ccffaed8a8e1df93cb88e32ee3f9c22ad355b1cb54b84c0c4c7f8f49c45c5c5c4c,
    0xcbddab8eb3d836979195959e1d42702afab340192bda7a185a9b4b2ba21087607d8f87afd15b9e19c739a4524bca3ada1ad47901899a1a9a1a,
    0x89e816ebb5e1df8747f5cefba5e06080f0e4279358b0e0c0f08040b93025e5677391ad18aef78ccc5924cf8594f0b0b0b0666127ecf0b0b0b0,
    0xb3cf1229f362e119aeacb752f12c84e66a76897a2de4a4e4663527a425b1fa666bd8bc2898785cf0bc118f8e39ce66666614255db966666666,
    0x4d57ee23d6ab7876c15914b9e4c4c04cc07c2993718c8448ccb9df4bc0575a01e17ce0e811b191658bd7575455c88ccc8c5f0b1b54cccccccc,
    0x9b7b59503f78fcd2155a16964da888aa8a2692b7e1a2a2a28a77664815609a2c2892efc9d3a100ce518b43c7c9aaaaaaaa043a8601aaaaaaaa,
    0x196bb8cf804d992ea8b7bdffef00000000a2562aab00000000ef087a26d1835849b8decf675d4f8be0aeaba9eb00000000abaaeaab00000000,
    0xd5214e7037943bf2c3a1cf35ecdb12b6d4b3ffa1cceb8aebecd43750948b8b415daae1a4d66599cc953271bb0e783b91b664c951b6c65b7396,
    0x178a73a2aa6082a1b63f383be8c195df94573cff7cc92cac38f7a749f7caee6b8501222179b6966f80e77761d86b84a47caa9ce55c10e0a44c,
    0xc44419c08ddb231eedcdda8cfa23e35ad8b59fe7fae9b34d52f4d9ece3f570642d4a131b5ef0ab2461cbbdcbd2c3cb499a4463cb9a4a694b1a,
    0x1557ed3e4f66ad7660662e66703d75f100df3bdd2078fa3190f43b3bff2b192a272795fc7d79a83eadbf006ba0faee3ea0132494b0332c6cb0,
    0x68c3a94f4d7e9677fe19b27ce8a776cfce84534cee134197461238e5e9eaab46f968495d69142f5454ca88d166c01509e651e91966ad75b966,
    0x34df86c75fa94f22713981770c677fd5045fb3e9488c9cd7c46434c567f604a46f1cf2e291ce6372950d91508cdf6e58cc725d14cc93b254cc,
    0x8865d290d1e7e3b9a373a7efa8b8fdb50ad8db8d20a6afafaad99af39004167353b24c1b304779ae22e433c5aa8d4923aa91ebe1aa664721aa,
    0x44f77ce6bff1cbbdc03bcf7b00bd09ff00c7bb1b007507ff00c40b0a9594e33e958f674077920f247a13fdeb0032fceb00587ceb00187eab00,
    0xb0a9d9b66ba53de0b6a58fabcd7b7b27eff09366a866336bec92d537d0de38ccb07424074f0961d69a6519616fbc3169ebc619e96d43b9696,
    0xd1e184756aaf5525c1ba755c507fd5bc3c87797c74d535f45846915ac1a0ea993fac00f349063fb3c055655c5cff704c4c43255c5ce9c45c4c,
    0x2b93d9295d547a00609f9a6ad8dddcfaeadadef2e20f0ffada4d8444a02444bd006fbc79003e6569a9b7e99a9a58f19a3a9ef39a1a49899a1a,
    0x7f4bf4f4a4df9cd72d0a20f0b0972d50f0bc84f0201c55b0f065cef78c4e4805933cc54bacc2d53b24d94ca0f0451cb0b0c7fdb0b067ecb0b0,
    0xeb754eeef9b43b4b1dd086666a6adfe64e7b25686e7052eec6602602d3823c9af1dca81eb9bb43da4db01dee66500bee660639e66617b96666,
    0xf30726b436a37494e079f7c8cc5bf3848cc76f48c45e4988cca54415f79a6e6241b6e4313949f7411737d0c88c13d1cc8c5b55cccc1b54cccc,
    0xd8b57d9f677493e480b66caaa25ca5a2a26dd98aa0b8f9a22a1044089a560d687830f164e16dcd30e5a9a9aaaa8389aaaa1421aaaa8601aaaa,
    0xe12e0de9097810e96cadfd0000a1d90000b2bf0000ae8f00002a785860e82c12056f664e05af7ff53eefbf0000eadf0000abab0000aaab0000,
    0x64237a5f538c8546f1ed6c7d6a0c9eb1e8ddecaf6acff6f1be9813272a910a094c448fd79b8249ac0b63f68ffe3716a1361b9631b659b67396,
    0x31b222fa1f7577a21a93fc704873d46398f72c390c6be8ecc8e90d2a34fe6e5aad77093a9ecc2d32c2594c64586668f17c744ca45ca55ca44c,
    0x237514f52a72ed72cfbbe2ac58a73033aaf97a96684f3a2adabd2166ba4940a62b724bc1cc7773dc90f3da715aa15adb5a211af31acb1a4b1a,
    0xfc6571f87f737cfa01f305150319067705bb021d0f760f8e02aab0fd752a10ee53b629ba81cdb7b049ce09ca0edb08cf06db08cf08cf06cb0,
    0x6495bf7ad1f33968e72a66abee93e44368736e916c99c613e6ec41cdd875b285c0db522d73d2b8b1b93166ab6639663966296639663966b966,
    0x328e441eb54625d3197f8ce044574c6c84bd844a805ec85cc8723783337b8ec29be2e91596fb81a29c46ccd7c8d4ccd58cb4cc95cc54cc54cc,
    0x4b275d23f71633928ff322cf8a8f2ae1aa33a83e00f980adaaa31d2f0890939fe9970193c356585653a1aa21aa81aa81aaa1aa21aa21aa21aa,
    0x17b30bd75f4ab11e70bf009f00ae006d007b00ff00fb00ab00044e124d56ec9c0b2f5f5a2540f518fcfb00af00ab00ab00fb00ab00ab00ab00,
    0x19defc11b30c56135ddefc8a94bee8e6f496d2ae5e74b296368e4592924495b4bc3abc806dd4626da996363e96be96be9e3e1ebe9eb6969696,
    0x2a8e92f30c4fab77a9d4bcbcccbcbc28dc6498e4bc084cf04cf5a3810709baf9bd19328bf329ca4344ac4cac1cbc4c1c4c3c5c3c5c5c5c5c4c,
    0x430c0a96001019af3af08a9aba5abacad270baf8bad28a521ac814601174dec9955eafbc8933b309999a1a9a1a9a1a9a1a9a9a9a1a9a1a9a1a,
    0x156ce9f5cddc8d1d8ce0f0a0f0e0d030d0a02070d0e0e0a0f02d20d783cd407e9975400cda8d052f34f0f0b0f0f0f0b0b0f0b0f0b0f0b0b0b0,
    0xccf22717746cdcf7a56e862caaac8eaeaa2ea6ae662c2e04c61b3520470ef946d3cc996c1c11a98da9666666e6e6e6e666e666e66666666666,
    0xbb3f1616704d766d108cc0ccccccc0c8c0c0cccc8c8cccccccd1195eddd2a95e1712bb1b289c1f1554cccccccccccccccccccccccccccccccc,
    0xae33b595a38268d155a2aa22a2a2aaa2a282aa2aaa2aaa0aa2d7c289860484b312ff15ae640305c201aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
    0xbb9caced338f82a6ef00000000000000000000000000000000e3feaa8aa3fababeebbaaff6b4ae8aab00000000000000000000000000000000,
    0x3f111a5c92f1f27f5c75012bb9a97bb9311721febdab7452ae8d8549006593d401687bba877abb33f6af82b3085446ca138016e41bc65b7396,
    0x6823c9fe77ff8e58b0fed7625eeeb6f6526ac3f71de3676f380cae638bb2848aa21a0ee6c46a51e51c387dc45ceffb10e04db62ae010e0a44c,
    0xba9f81f39df6b6a727f8a58c8c7fa78bc4c474e08cec97ad2d0f4190e67649259e009cb31d2afab5ac0afc6bba4470559074b60714a694b1a,
    0x8b8509067abc69f110f7bfefcefbbadeef2fe65b4f3e4c1ea055c0df7a0e80cfcf20884dec917c79b0452f5ec44d29188c8dbc6a2d332c6cb0,
    0x7aeb6e72660df86b0ceaa534787634b7a57ea5f76f6679736e4d038810b0953c3e00a2b9a33c135166ca7b278ca47fe68feb4b589dad75b966,
    0xfcc9ef8deb7bafb148e6e7123f265eb717547c5224fe8d4988deed99bbbe1abe14716ba5d556e514cc92badc8051c35ab66b20c7d893b254cc,
    0x3e9a66b6ff256ce52ac063c6bdd4a9f028f0e2f43d44c7bf2a49480bf787548b813952ee07f9a5a5aa8fe0bd938cd0755345a25653664721aa,
    0xcc20f4e14ef367df0077ef61d18b868f6f628054ac37f5df00f582a7073ba267498809746e7577eb0092d24f945b28065f85ab02ed187eab00,
    0xcfb2039cbb1e693e545c22981112150f5d7657b6e32ebeb6bec840764c13d288bb85c12bf92d27b616a74b9f5114b6072dcec616abd43b9696,
    0xdc69c5fcfcde4b7808a7f5ffe7383e19e7124eb96cbb9cbc08d99d67cc56bc25260129f116c1f4fc5c4bc36ac7ef03894524bb6b84e9c45c4c,
    0xd7c3042ae05dc2fa3afbfbdd5ead76c1ffd1068fe2ce89da9a1c37c719387213cb7b73eb61e3639a9a7e15889c05d8fd7d080a6de549899a1a,
    0xfe4cf6a1abf111e0e05fde2c06192df932f7c7b6b3b35d60b001d62466035c3ae407c6c3c4e78da0b04d306fbd36061841361f796167ecb0b0,
    0x60b5fe33d33fd74e04c53590bec139f1a83176cba7d35f4e6684315b6eab1a79c52b102c19293b66667c8524b30c3d02f16bf481ad17b96666,
    0x55e65fd4a35d6d88ccd694760bf0177cacd4385a507379cccc5e0d57179daa941785e6f43c6159cccc702e588a2b89257eaa8c55e61b54cccc,
    0x85acd2873db8e9aa22d45ceeccf829e44df9acbbb6fd69aaa2a74655409afde4b71160139f4201aaaabdc4d1c59668294deab8ea978601aaaa,
    0xb42146cbbff7af00005e6d1c4999a14d04a44febd9edbf00001e4019fc1a0a75fe68646f5fe7eb000078e90a089906fd7fd43b777eaaab0000,
    0xc3ff817317d87c0afe09421240dc79a239f73d3553935e25363a4b0c4f3040a8f59d0182dbabbe9d76e6a281e56e150ac7c406c85b59b67396,
    0x7677b7a355f710bd4469f4e5a67453e2c59d04c255668c7c18e2869eece065e56380a3d6e67f4c640c75563f25b6dda200d8d70340a55ca44c,
    0xc33eaa4b09c5f8ed327c938d022c4138b4cb70664a19da679a33c3e8782c6a8bf3f4702181d11a6bda8a584ecd343af62d3c532a49cb1a4b1a,
    0x844780a9ace3e07ff07771c7057753962d6dc5476829b003b0de1d17531e33e6210f471f248ce034b0968653bd15e1a764138f59ac84f06cb0,
    0x88f96077ebdbee4344f2583f3bd9d178fa5058f425f1aec3ee3274f04d8f7d75852cf74e49b16e99e617f5694ba02b578fc8e0047d2966b966,
    0x256bdc7d12cbccdd8c58f96127b22096627fd083b050c405ccaa1b79a95a246ea572f5271e02c8d5cc7f986157f89765f23d752e9254cc54cc,
    0x3037bc9db13d2a37aadce34624f3d9c0c1f991e02baf2abfaa857913f5c0488a0bc002446ab1aa8daab9d17370944efdc74642464721aa21aa,
    0xc4556956dbdf00db00a276d54a151464c15bf59ed59b00cf0062277e8ca717a260e95f9653fb00af008b92de214b7d5ec420fd187aab00ab00,
    0x2977235cabfe3e363ea8ec939516c49ccd770d384d5e36f6b45ab1ec608d8ad7d512a059137636969e3f7eb08cc13a32d14c4a5471b6969696,
    0xa9e07363d51438881873b4fcf177d3ff8160295dcdf4307008ffe170eaf3603f4420edd5676858ec1c50c2ae16fa92a6f0af0f49c45c5c5c4c,
    0x79311509c370b2fa5aea614ffef8545823df8f95a1b21a9ada0c63beb501073109e6fc65891a1a9a1a2018d33dc4e4f9a354d413899a1a9a1a,
    0xa44ae12ae430a080b02f1f4db9d95fcc4499bfa91430b0b0f06ae5efebfd17079ecd8b0cdc60f0e0f063b81667550c69b2242127ecf0b0b0b0,
    0x3bae0c82896cee6ea677aff76cbcd161da2c32056b62eceea475678e1e60bd7802b51d492bc666e666e83538a84a5b0559187c5db966666666,
    0xd7d37b9152c4c84cccf7976557d3ddb53f955368d4c8cc88cc4b52df9a631471efd11d50548ccc88cc5972f4f1167151471f0b1b54cccccccc,
    0x5d642e420daaa2aaa29a11e1c3ffa3bbd368a52605aaaa8aaa2ce02c2fb8261939ec32b2a1aaaaaaaa224c0c51c4aeb7e90d328601aaaaaaaa,
    0x7f08aacfeb00000000a7f87068e18f555c2caeeeaf00000000aed88379f55d55556eaeaaaf0000000022dafd37fd555f7cbbaaaaab00000000,
    0xc9cd7311bcb5ccbafef7122303069d2a0f10adc9765785fd3eb5136702206f2b194591d9fe3ec337fe6a434ee38302ce81acd971b6c64b7396,
    0x965ecdbfac4d903de4900b8b71a36d014184f158ec76b7dd9c05888c0f61aa8b4a0f39e13cfcf9541cd54085fb5b8d4220f2a5a55c0ad0a44c,
    0xa8e2f5bcbacae32ed8a5cdeddd4dde4837478503b2eaa3ccda5ece6bc9771f0e41dbe0cad2d1c1f9da6854ec4136fe38098763cb9a68794b1a,
    0xd9532cfee03f51f9e0d3e11b10fb3d6b31727efed0dda53c00e2b6f6fd4393f58d61f6f55095ec8cf08593765565a0bd2c19a494b0332c6cb0,
    0x7d4073e86ed945816e074f97395035f7400d50f8e61a45096e5f0542dae31bf45b5246116ed6e119e6534d85494ab8e2e316f139669f65b966,
    0xd595b34148f989ebc8d160f9b66687b07acaf1fd8c0ad8d2c8ea5cfe957f2546fe47dd44880650d4ccfafaf237372a83f608fd54ccc3b254cc,
    0x4cc4fbed22d4dded2afb42cb55142a9fd4d2fcadaa4c9e4daa8ddb2cb46bfe1660b9a0edaa75c7c1aa4156c14cef241f65e7e3a1aa545721aa,
    0x63f7b3f003c7f7f00a640d4d772ec46a6bd517f007159af00376d6c2721a4b7542850ff0066d6bb0055651191d6a3266c2e7ceb00187eab00,
    0xd88b42bea4d96b9e347f013f615b51abe3b1c6b43c614f343c1c794ef6c311cb71b295be9671a7169e46a454627952b319d4f11e96963b9696,
    0x71ebf55058b7a16c58f9b8b3ebfde41db3dac05448ab951048f3eff17b6b899fe4c773544837e56c5cee22532d20ff11b403a55c5ce9c45c4c,
    0x6f0d51fada1252dad21aefa3ceebccc5070355fabad362faf2f301df81a9977bcbed05d2ba95605a1a598a39a63f7b513bc6f99a1a59899a1a,
    0xac178ca06033b8f000949e6fb530e791bdc7fce0d09350e0b0307f5b3d46fca99c97e8a0b08975b0b04aa8e5cd28fd5d8b877cb0b067ecb0b0,
    0x13b45eeec932be6e4146f13e0ec0c7a828539eee6b73b666668aa498bd8d2380137bde666b71b6666592e6b9a6c73cbf51431e66615b96666,
    0xe71518ccc7d51cccc43f602b6cedaf3c459518c8c55518ccceee075f5eec4f5e27150cccc5d118ccca899c733625565485b55cccc1b54cccc,
    0x13c8af2a227ecd2222dcccba29a0b6ee72da8d2222344daaa2d6cc4248c8def8e6812faaaab489aaaaecd12ecaa5e990e585a1aaaa8681aaaa,
    0x40beaf0000aeef0000e2385f7568f8f129aaaf0000aeeb00002dfad90558bd7308aeef0000aaaf00007c4cdd0d417ef12aabab0000aaab0000,
    0xb893633b641b6f376b8ce00fa0b56490b81be33be29be7bfe46238b2b1316404b5396b1b6c13ef7be886172629c8b2a43539641b679b67396,
    0x7e1c4cde4ce14cfd1084251183fe0b61183d4cfe4c654c6c580623eb4192535410fdccb42c254c640c8e212f35c83d2348b45c255ca54ca44c,
    0x19fba5b7a599ac1dab86d243a83616a11df9adb1a5b1a61da687e5426bb0f3a91839a7b9a531ac99a0a2776f23985d811e11adb1acb1a4b1a,
    0x6c06b014b030f08cb0cfaee8a77c7f53ad4eb004b098b08cf089c2d06dfd3d0f2714b035b094b06cf056312ba732f32aad94b084f08cf06cb0,
    0x2d0366196619e61966b13abdf059d859ed0d6619661d6e3966d939b0e9719358fd2d6619663d6e39e694738331b218bdcd3b66b9662966b966,
    0xb4f0cc54cc54cc14ccaeb512b1be13cb3490cc55cc50cc10cc36e17521a4b2efb698cc54cc50cc14cc2ba53f4b93140a9a15cc55cc54cc54cc,
    0xd725aaa9aa11aa81aa12fc5047e532b05f25aaa9aa11aa01aa33db12dae46bc14d2daaabaa13aa21aa8d88f9c3cf88d657a1aa21aa21aa21aa,
    0x7cef00af00ab00af00684c38cf07656ad4ef00af00ab00af00306c30b732fd7454eb00af00ab00ef0022e71e3f16fd497cbb00ab00ab00ab00,
    0x91969616b6161616360cd6e3e69dea1e3996b696963696169604d48bf29cf00f499e369696be9616965c088ff28c5a1c39be1eb69eb6969696,
    0xec745478784c58fc5849f2d4f25fae65ec74747c584c48f44861b3eefa856ae9bc784c6c484c48784c637f97cf0f0ecb445c4c3c5c5c5c5c4c,
    0xd91a9a1a1a5a3a5a1a854d2577770931db1ada1a1a5a3ada1af8ac51c12dcb31a91a1a1a1ada3ada1a44ad34735f6b11999a9a9a1a9a1a9a1a,
    0x8cb0b0f0f0e0b0f0f0860b046924c6476cb0b0f0b0a0f0f0b0a64d8c69542895dcf0b0b0b0e0b0f0b0a72d04d904e827acb0b0f0b0f0b0b0b0,
    0x39e66666e6666666e638a9bc09316d9539666666e666e666e631ce88031465b131e66666e666e666e639a7280b31b55db96666666666666666,
    0x54cccccccccccccccc51035d91545a5d54cccccccccccccccc594f1dd719411e54cccccccccccccccc1de7bb05174a1b54cccccccccccccccc,
    0x81aaaaaaaaaaaaaaaa8501561fe5018401aaaaaaaaaaaaaaaad184ec1fd903c081aaaaaaaaaaaaaaaa8f058e340c318601aaaaaaaaaaaaaaaa,
    0xeb0000000000000000bbfbaaabafbabaab0000000000000000bbbbaaabbefaaaeb0000000000000000abfbaaaeaababaab0000000000000000,
    0x363decf911da93d11e4323e49178d1113ecb6de9c36ef1a5361052a911fba1c73ed0939c2142b1073e9987c841e2b373b63f0ca84bc65b7396,
    0xcd59a4ce009b4e10ceccb5ed01d74a31cd18b4cc40974c35cec7baae46824d30c4fded8f4ad54511c4e8bcaa042a4a04c552f2bd414f0a44c,
    0xda729f4571ad017f9a50a78351c9a17f9a78d7645189a1779ae82b2f4142c1779ac9bd0051c4817fda0c5e2551c3016b9aad7f987178694b1a,
    0xb0eff49d6d070604b0ff968d6c920644f0bff697643a240cf04b46773cb726a4b098559eec1fa6c5f00011742d588cddf0cb0933ac332c6cb0,
    0xe67e402ac7b09701e675177c3fcaa303e6324a56efd5930b66609af07f1c850b66b64e2dc541a599e65cae6ccf950509e6b29258cdc8e5b966,
    0xccaa95877aebfe54cca419e3d2ebfe54cc0e9583fae9fe54cc7a39dabeacb654cce1d4567ea0ba54cc73d1a6f6abba54cce606c598d3b254cc,
    0xaa79e8bad5420751aaaaf8be512403f9aaa1989055876ba9aaa3c89c41595be9aad37c10d5547d81aa2c9e12456b7589aa9ca2d653464721aa,
    0x814a06e556f5af00930a90c71655bf00990a14673677ef0080a2844d14f5ff00b1ea00451a55bb007f0814473257af00f1a10c7d187eab00,
    0x162d98eb01d9e3b6365a18cb91cd23b6963b18eb01ed2336b61b18de998f21363625c84b41ca31963653ce5921dee396360b96b62b942b9696,
    0x4c4fae4bb0afb04c4c6dae6ba8af904c4c2fce6bb0a7b04c4c3df74b509fa84c4c2e8c2fb0afb44c4c28886fa8afb44c4c20369b84eb545c4c,
    0x1a467a3d1b2f9b1a1a555a2d1b2bfb1a1a447a0d1b3bfb1a1a451e251bbcfb1a1a647a0d3b3bfb1a1a574b0d1b7ffb1a1a635d54e559999a1a,
    0xf0e41965aa071cb0b04bfd4da01f84b0f0c639672ac51cb0b069fd6da00f04b0f0c179c5a2453cb0f0d05b652a8dbcf0b028ef1ba927ecb0b0,
    0xe63d411b29ebfd666618c91327cd9d66663dc119b59d3d66663a4913a3c7cd6666194d33e7cf1966e6397711cd853166e6f03d81a547b96666,
    0xccf490f5485554ccccf49075485550ccccf490f5485554ccccf49075485550ccccd490f5485554ccccd09cd5685554cccce4ffc1661b54cccc,
    0xaa6af9d2c70a01aaaa7fe042c70b03aaaa6af9d2c70a01aaaa7fe042c70b03aaaa6af9d2c72221aaaaebf1f2c72201aaaa6ed596c78601aaaa,
    0x2900f57caeff00002900f57caeff00002900f57caeff00002900f57caeff00002900f57caeff000029517554eeef0000713ef57eaaab0000,
    0x3e46528003e33e133e46528003e33e133e46528003e33e133e46528803e33e11be0652800373be75be840a8003733e39b6a6cfc64b49b67396,
    0x1c9c27c6e1e20c301c9c27c6e1e20c301c9c27c6e1e20c301c9c27d6e1e20c301c3ba1ea49e34c201cbe7792c8a54ca41c0e25aac0b55ca44c,
    0x9aa07f1011631aeb9aa07f1011631aeb9aa07f1011631aeb9aa07f1011631aeb9ab07f1011431aebdaf0732411cb1a4bdad0815859db1a4b1a,
    0xf08b13358c9cf08cf08b13358c9cf08cf08b13358c9cf08cf08b13358c9cf08cf08b13358c9cf0acf00a9511ac9cf02cf03af3332c8cf06cb0,
    0xe658723d4d29e619e658723d4d29e619e658723d4d29e619e658723d4d29e619e658723d4d29e619e65872b54d29e62966e950636d2966b966,
    0xcc46a50e9a54cc54cc46a50e9a54cc54cc46a50e9a54cc54cc46a50e9a54cc54cc46a50e9a54cc54cc86a50e9a54cc54cc07a383b254cc54cc,
    0xaa57c3661721aa21aa57c3661721aa21aa57c3661721aa21aa57c3661721aa21aa57c3661721aa21aa57c3663721aa21aa52d2de1721aa21aa,
    0x45d587ceb00af00045d587ceb00af00045d587ceb00af00045d587ceb00af00045d587ceb00af00047d507ceb00ef00545d1c7aab00ab00,
    0x965cba1479b69696965cba1479b69696965cba1479b69696965cba1479b69696965cba1479b69696964dee1479b69696965c7a4479b6969696,
    0x4ceb276bd44c4c5c4ceb276bd44c4c5c4ceb276bd44c4c5c4ceb276bd44c4c5c4ceb276bd44c4c5c4c6735ebd44c4c5c4ceb27e9c45c4c5c4c,
    0x1a71bd19999a1a9a1a71bd19999a1a9a1a71bd19999a1a9a1a71bd19999a1a9a1a71bd19999a1a9a1a71bd19999a1a9a1a31bd1d999a1a9a1a,
    0xf0ae038d8cf0f0f0f0ae038d8cf0f0f0f0ae038d8cf0f0f0f0ae038d8cf0f0f0f0ae038d8cf0f0f0f0ae038d8cf0f0f0f0670127acf0b0b0b0,
    0xe69d89b939666666e69d89b939666666e69d89b939666666e69d89b939666666e69d89b939666666e69d89b939666666e69d91b9b966666666,
    0xcc196f1a54cccccccc196f1a54cccccccc196f1a54cccccccc196f1a54cccccccc196f1a54cccccccc196f1a54cccccccc596f1a54cccccccc,
    0xaa82878701aaaaaaaa82878701aaaaaaaa82878701aaaaaaaa82878701aaaaaaaa82878701aaaaaaaa82878701aaaaaaaa82878701aaaaaaaa,
    0xbbbaaaab00000000bbbaaaab00000000bbbaaaab00000000bbbaaaab00000000bbbaaaab00000000bbbaaaab00000000abbaaaab00000000,
    0xb68cc371b68cc371b68cc371b68cc371b68cc371b68cc371b68cc371b68cc371b68cc371b68cc371b68cc371b68cc371b68cc371b6e64b7396,
    0x5ca2f0a45ca2f0a45ca2f0a45ca2f0a45ca2f0a45ca2f0a45ca2f0a45ca2f0a45ca2f0a45ca2f0a45ca2f0a45ca670a45cae68a45cb2d0a44c,
    0x9a1a514b9a1a514b9a1a514b9a1a514b9a1a514b9a1a514b9a1a514b9a1a514b9a1a514b9a1a514b9a1a514b9a3051cb9a30514b9ac8794b1a,
    0xf0558c8cf0558c8cf0558c8cf0558c8cf0558c8cf0558c8cf0558c8cf0558c8cf0558c8cf0558c8cf0558c84f01bac84f075a464f04b2c6cb0,
    0x662965b9662965b9662965b9662965b9662965b9662965b9662965b9662965b9662965b9662965b9662965a9666965b9662965b96638e5b966,
    0xcc8a9a54cc8a9a54cc8a9a54cc8a9a54cc8a9a54cc8a9a54cc8a9a54cc8a9a54cc8a9a54cc8a9a54cc8a9a54cc8a9a54ccc29a54cc83b254cc,
    0xaab61f21aab61f21aab61f21aab61f21aab61f21aab61f21aab61f21aab61f21aab61f21aab61f21aab61f21aadc9721aa965f21aad65721aa,
    0x1c7ceb001c7ceb001c7ceb001c7ceb001c7ceb001c7ceb001c7ceb001c7ceb001c7ceb001c7ceb001c7ceb001c7ceb00147ceb00147eab00,
    0x964479969644799696447996964479969644799696447996964479969644799696447996964479969644799696447b96964c3996964c3b9696,
    0x4ceb545c4ceb545c4ceb545c4ceb545c4ceb545c4ceb545c4ceb545c4ceb545c4ceb545c4ceb545c4ceb545c4ceb545c4ceb545c4ceb545c4c,
    0x1a7d999a1a7d999a1a7d999a1a7d999a1a7d999a1a7d999a1a7d999a1a7d999a1a7d999a1a7d999a1a7d999a1a3d999a1a7d999a1a3d999a1a,
    0xf08d8cf0f08d8cf0f08d8cf0f08d8cf0f08d8cf0f08d8cf0f08d8cf0f08d8cf0f08d8cf0f08d8cf0f08d8cf0f0678cb0f0c56cf0b067ecb0b0,
    0x66b1b96666b1b96666b1b96666b1b96666b1b96666b1b96666b1b96666b1b96666b1b96666b1b96666b1b96666b1b96666b1b96666b1b96666,
    0xcc1b54cccc1b54cccc1b54cccc1b54cccc1b54cccc1b54cccc1b54cccc1b54cccc1b54cccc1b54cccc1b54cccc1b54cccc1b54cccc1b54cccc,
    0xaa8781aaaa8781aaaa8781aaaa8781aaaa8781aaaa8781aaaa8781aaaa8781aaaa8781aaaa8781aaaa8781aaaa8781aaaa8781aaaa8781aaaa,
    0xaaab0000aaab0000aaab0000aaab0000aaab0000aaab0000aaab0000aaab0000aaab0000aaab0000aaab0000aaab0000aaab0000aaab0000,
    0xb649b649b649b649b649b649b649b649b649b649b649b649b649b649b649b649b649b649b649b649b649b649b649b649b649b649b649b66396,
    0x4cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44cb44c,
    0x1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1adb1a,
    0xf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf08cf06cb0,
    0x663966396639663966396639663966396639663966396639663966396639663966396639663966396639663966396639663966396639663966,
    0xcc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc54cc,
    0xaaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aaa1aa,
    0xab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00ab00,
    0x969696969696969696969696969696969696969696969696969696969696969696969696969696969696969696969696969696969696969696,
    0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c,
    0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a,
    0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0,
    0x666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666,
    0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
    0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
    0x0] : List ℕ).foldl (fun a b => (a <<< 912) ||| b) 0
  let p1 := ([0xad78ad24172e2b74927b56a993e84ea1656760e32fbfb3f9ecdc2dbd8f2f5b75c6b4eb380f2bfce3e0e08ea404f51526fe686868e8e8e8e8e8,
    0x99078e440eaa2e2ec0f4de75ededfb255388098f1e52be9c5d958deaa5dce1309531e1f239738249276736606af01b23ff0f0d0f0f0f0f0f0,
    0xb89fe76d5d8962f9ae3fa6c078af60edeef4fbc7956b62e1867dc26b4edd6a47d72d93b2b1c7361bb440a192a9ae76179ee060e0e0e0e0e0e0,
    0x2432180b6a7aaff1f47209f7f5529fc90486581fd36d1f377e8979d9ad90b319c072a26a9951c5b0e93fe8d6eedaf6d2eb4040404040404040,
    0xed1e2b2edf9f37acd76df3e21b703fae7d4e60a62edd6e7c4dd6deb4e134037d1b9f1e2460699444c899b75c89f7d5fd7e8888888888888888,
    0x98e78f96ebeff3cf97ccefe516bf65f4847d79f4599fe97ebc03e828d272dde20193e660c09c4ed7e1deaebea6debfafef0000000000000000,
    0x15239c4b72756695eab6ff3ffe433a7c8f0f5dd79ce4fd304e1a3fbc3750ebc029c82a3581d8d5d657779bbedfffebffe0000000000000000,
    0xca9a342930f43d21501bd52b1724dad41710a1927ba7127de0d5766487a10008d320424e83258b84e15b694d1573b755540000000000000000,
    0x65dc7eb57c3ee34fbe7eb86cd3124090839ec4b7f0da71b7ecdcae16509820c32e0309601db2dfa016cc0f9747c13c06c8ab15a93e277e76e8,
    0x869b2af3af017cfafd3618cd7c229d23700dedf8ad9d56153a74d0e8e3844392198b68288dd008c9637057b17f81290fa05b774b3b41bbbff0,
    0x94348ac7bf5879c6da164cb619f622a3a2d97ead2d26682e7f375f029a48a83c4cb816a4284e450b153c0424d76c3fe7205373a1f4a17cdee0,
    0xfbf667c5205ce5c4e3e0a142f68c657ea9b4e83d70f0ce587045b3816820e84e4a7d111c614253ffd0581391a9a071f200171448fbc37beb40,
    0xa9cbcf8eb1c17fbf70635de4b04af6f4684b59ece25dcdceaa1d63b3b9a9e0242d67b8c194e3e2b9805811673e3b0426c86353409e8176fe88,
    0x2cb4168bc132c293b5a7203a660a65d37dffd14c3fe7803fac92d59728ac032e22be6b05514de182217f358ddc0a6fa7403601838983a3ef00,
    0x3f58dec303ec7fdffb32038bc0862057cee46337bd2f60d078ed338bd8446bc085aed999669250d84f470786f68768fe0091b9b47ac47efe00,
    0x24490ef059cd4aeef52a53acebea99cdfc7f0861cc56b75626d837ff4fe380522a9f2cc64023347d2083d723a361311000b9b72339b92b5400,
    0xa42a26fe52dc512594445585a95d9ae8bb2eef23a2c7f95dfa06cdd79187e24026d5bfe6fce02f821698af1f96833c08e8ca99a63e543ee8e8,
    0x609a7994b27c0f4fef25befccf3131e03eb7b393e3a0e0b67af688e3e31569151fbeac0aea3cc2340bb4b584a78a81f0b03b506e1fa89ff0f0,
    0xebd0e590b122a7bb961bd2ec3acefae1493fde7fca2113d6e87b7fc235f8076267e6edbe28a0e084a405dd2f341fccc0602a81a6865b9ee0e0,
    0x5386488b4ece6d9684a6b49c0d9785313d4f13ca21f2bd538bdf91b95def544a013fa9b4ad64175a2b5c6dc83bf2bb0000a115d9b7f2eb4040,
    0xdeeb5d1c1456255f96a9ded69b7e11c57957e7b137adfd3df834a6dd28e91d7d715dce25ea0c4145123af627c47ddc0888c901a52e77fe8888,
    0xa59fac09a7ae8f8729eb067267a8c9af16c76fb8b3fe35a34d9c95ac0d334a89414d3aa4e2e86b442d3df0b870376d0040b34d6b63aaef0000,
    0x2cff8240341fbb94f7953ee359385bfc65eaa98bdc27e76ac20d89c81e912100ae23a3d46622eb75255a15057e6d7e00005381abf4dffe0000,
    0xae1869557e45193cffcb90b6276933ea3abfbc36757008e5d7d15649b2c2c70b75347ab2537b7580c2e6b996e6317c0000a39aa2ab55540000,
    0x46fff033f273742757c1ac2244d386521024edbfabec0b92ecc1a4f805db75edae29c3baa88891c68530daa8521140c6481d26e93e7ee876e8,
    0x62738314ff36ff16786e8fcf31dda48a874747d63d69b20aea5d430df11d208472b5be029502346938333091ba69803fb0d11a521bbff0bff0,
    0xe9c1809f717a8bbf977d937e596231667dd23dae98e7290d81cc6bed56780b461265652d66a79218942c15e7653740b7a08191a85cdee0dee0,
    0x4c1e9e18cb68684c94241f9e3884d064dbaafecba148b557fcebdb7b9c97c49db53ad64284d410bbb02c0b2f12a40eb00232ec9ebeb40eb40,
    0x390c9c284935e5fea4fdf7f18bf55decae81bcccf3aaab63a2348b3c954e3a78c32d12456bc0c517cf361054566ac2aec85975017e7e88fe88,
    0xeeb8c964124a3d4e25c81bf5e1cd9797b8637d473387e9d0f298b3c9b2cf13c71a8dcbc04f2a1523237d1059b3c4408f406028db83ef00ef00,
    0x1c6e90a029cc5706fe009656c90f5dc1a3c37de8c4fb0fafb309e63cfe8a3f83a87ec78b48e28d58098792c17606a0fe0087eec57e7e00fe00,
    0x31f615b05306f87cbe7ba6111cba851cef4f3cb43a0f1176f0bf01dfb1c50656cc45402623bfd4742f43a60777b8004000b9beb92f54005400,
    0xe6c64d09733733aa7066b682cdedfe5fa7f31b1906e211d8c6bbe50f35993bfb653df4bde64890c63794c27964cc048e84b13747ee8e8e8e8,
    0x7c8591e9179f121668111e07d6c3e77d6f92ff4ee1a01870d56fbabfc8b52d108ef6bf1c716846acc81555128be094e0b03a1e209ff0f0f0f0,
    0x17f867e228cee5d65dda530af65a9ee0f8fdfa39ccea32bc53b072ebc64bb0368e559bcdc5e82406f625c0ba4ea052e0a0c79b539ee0e0e0e0,
    0xaba9ebe5dced3e96218fddbdd730d9093daf66cf4bda714c558f558696280208b1e4c57fa83a534249a965f78710904000b2fef2eb40404040,
    0x3ce1115a31cacf99fc29d13bcf279020de86f62e2c3de1759a2ecef5b44937a3b4897f45b8cba3e95f427e0594220a08c8767f7dfe88888888,
    0xaae01f50d3ce32756eb866e3dab0a2d5d4e747eedd184fa86419f693b4f1a4b790cc6376627e587a03f8f2cd4f44400040aabaabef00000000,
    0x9e62d5c5c63d527ff23986564f15a8dadf82e5e5fb23f7f5da67406a1be3788721efd5048c7539df0e0435d5b620080000ddfbfffe00000000,
    0xae6f246bcc678433f22852436dca149d2e6a5d6953081cc9c6085fc435e2d65d74221855aec84e46f7df691f74000000005555555400000000,
    0x6d0b94127c62899ae33be138ed9ba66871638997a5ba43f7a44d3cc9eb1dde24041e0b5b081895abbcba7682f8d43adce0cc4cdee8277e76e8,
    0x553bd9a63da462dcfdc691e6ba95315ea50a154af8990132659c7a39da25e3ec63af5d4b80800999b70881027005aaaeb0039ebff041bbbff0,
    0xd78664f893e462a67c608e2d51cc371e4dbd7475b3a4f72f233a3a729325d49e76a51d640604272bb1158ee40036b26e600a7cfee0a17cdee0,
    0x19b4caf8c20367b54e59102d6ff3f6790bf368830ea653d31d7f0d50d1d5d4f94351020069f1702b2fa446b700e0e3e150f18b9300c37beb40,
    0xfcb3d6267e026f9bf365cf118788eaba3aef51e7ce7ef16f0cb27230115aedf011b05560cddea83e560cf250cc0b98668874b25e888176fe88,
    0x8f93df5b77611babbbb0b87f24a5c1d5135cf856aad151dd071dca23c69f087b908424b25d4389508ab5b0bf4c85a1f304b12def0083a3ef00,
    0xde843ef5ed9835ff50224ad2cfaf7d473248ffc0defde78b8edb6689c3999183a728049ea58cb3287cc07af2208b5e9c00f356fe00c47efe00,
    0x2e490388d3147d77bdca6abf30a62e2aed2e125f3a3f1ff48d25b146048dba8cbc1dc06bd6962a8c2f9b724000b5a25000e9ab5400b92b5400,
    0x54942679298053b14b04cf74a3fbd15a98e675b1793cbd7dce76e3bf19c228fea84cdc9b1297784f3e25dca2c88f6c68c086f448e8543ee8e8,
    0x26ff90cbaa79af576ae8891baa57d10e237ef34544c703d4b9d6e5b88f9cffde16d2933c31e210e00b50400c505e98f0b07c9fb0f0a89ff0f0,
    0xfdfa3acdb47b64b78102e243f8eff6510ff1e6ecebe6b62fe100fa247699d93eae08baa8b46a9213973a6628004dc660e054cce0e05b9ee0e0,
    0xf6a83c7d6078c078562b4aebf9946732f79788bec21b9fae26f52299202f701cf83aa5229d0316adb952b005032eb4040fafb0040f2eb4040,
    0x916b5765188d519c8ca8eaa738fe38bd68bf9792bebcca3fba8d820820dec25e9d8633ad8e41883637188e08ca1f588888666e888877fe8888,
    0x1b5a7cde391b765f2aa6ccb01dfd927528c7fedc06a2b4e5281e01338be3aafb23325ce18f4cc5ee2d29fb40042e9d0040eaef0000aaef0000,
    0xfe8f6672de7cc6725964a5fd407371c5911feab4834baea9e7e4853032579264fca016b405968b75dc0ddaa0a01f7a0000defe0000dffe0000,
    0x9dbaff6ea89fc8ee8684c9cbf4161e4a13348789c02efc271132643898db6a81906514e79323e2d2ff97a00000b9b000005554000055540000,
    0x7c7f363838fea91fbf4c632afeecdb2f8258755e72c259af98d2b2c3eab8c18d3217d998fb34550334102228c41300be606ce8bee87ee876e8,
    0xf6f3480d26434711eb22c1239efb3aafcf0b3e269aa09443c2d65f87ecb0bf0b60c17fc10b6a1931252218423050903bb02ee02ff0bff0bff0,
    0xfb49a1a98737a3213149492fa62b00edeee7fe6f7ef17de6eeaa3f1ae68471f3761f81f719000bb41e10025d125780cda06ce07ee0dee0dee0,
    0xb04e3b69ffdbeecfdbfb93b889250cbb3eb65c43bc8b3aa84ba07ce1cd680bcb13932f204f01a2874f4d502b508b102b00ba40e340eb40eb40,
    0x2ecb692d8ace0d90f649e8e178bacbf280fadfe90a84f8af5623c8fb6ea721d08fd27dba4dd10547d7700a04e804401ec866887e887e88fe88,
    0x8cbbdfff76737d934bb883a0b570bb21c2bcb1dbdb8409509b9bbee3d44d139994d18ba831231901283d40f8047f406f40ef006f00ef00ef00,
    0x44ef7ceef3af77962f4edb3efd0d0dccedaf8c0ac36273827899a8ff605805654e082fa61f1eabc3b654085608d620de007600fe007e00fe00,
    0x378eeca00f1ff4f428b3a87c0876f07f89311a7bc76903d818517b575eeceb3b8595165df8c91f3d8dfc009000b00014005400540054005400,
    0xfcf7fb3b8bcd39d866679c1150c74b9f7d37ae7ff75f420a7c5220406ea67e738435be33566b8c7e4e98c212284a4060e868e068e8e8e8e8e8,
    0x5b7b43d26ffac25cc53f2011930efd70c1bf56c4f5aa59545138e7206f58d2b0b5b1e60665fd05651c085c48cc0094f0b090f0d0f0f0f0f0f0,
    0x70df474fdfed44eb9000e8a3a92cbbe8fedf6077f2fba5449b0e606d60e8cdb64c1589c41f8615d9f642f06060c0d0e0e0e0e0e0e0e0e0e0e0,
    0x9fefabe32b6f02b830a68118bc3a8b6cb4e4337d69f126d8e72fd9a2de92fdc0ed3f50fe7698d4d5b9c0104040501040404040404040404040,
    0x62e245536c75ced702429ec58a0d34afe32d95b64fceccfd6890064d02488c3ff0d5074c47259bd7762eea62ea688ac8888888888888888888,
    0x7ec5fbafac71198ac69a3569ed73f399e6f7eaf22ae3c3af80dc8f7fd607334e65ed7bf8cf7fefbffc44404040044040400000000000000000,
    0xaeb26ba3879cc5de8d7bc0dfd7c09f1daf6976f9f5fc7efb4062235325d0e364225fbfdd7efbbdfffe88880880208800000000000000000000,
    0xc5747b4b0cdb2f6438020e200b000209090e2d2828800b090193c3182ef697d7e477f634d5927513400000000000000000000000000000000,
    0x6141f8c34454d15155c394f7357b7fee56bbab99c956e7ea2eec9748859ecc53f729c9ac610323a80fd90d85a2820f5862315a93e277e76e8,
    0x9c9885fd207952ba8ac7d3e7d1c2564662dfbc7c2896f8c252a8a11bf462ddcf31e25c0bbbd5156994d5c0e48b48f1d1994a774b3b41bbbff0,
    0xbadf5c690fae5e55d2285d4bc8b1c6d7aea3abf12e23fcfc91c28ddb7ffe4df36464523f3555301cc0921fc0303c428cf6baa3a1f4a17cdee0,
    0xb1e22229669400154698d7bdd3cd91a57d0f9b09417a8e063da58f92dd72239053991133a083f182d001c859972aaada53463648fbc37beb40,
    0xef812d6d3f9148be46b967b2fc4c9c01b3bba6dcf34f9f4d18f5c43001d5d7f617a9c5cd8c5239c242976e11c5ed39c0d8a3cb409e8176fe88,
    0x6ce4d26890488782d0c1937855f75edbe97f6ff9827ad78128f73d84706a3e069fd4caa92288dae988b238cfe176ac7bc5a803838983a3ef00,
    0xf3ef3551b0c33453de430c1a2f4d3eaff84ffee4b0119cac70ebe7bf390deba4fe2bbc0e1c071e6200827a6bacb09e1d68bc69b47ac47efe00,
    0xeb0c6fa95a980039c24fe5c966eb8ebde9e5bb6926775b0a2f60faee508dabc2204879719ad5500c003fa649800d387da3fb0d2339b92b5400,
    0x2d9079eb1aecff5fba55a5d61b17d32df526eb99e1fd6e57079ac78f8c92c27f7c88d3c026c068d2828aded1ca49eda520cf89a63e543ee8e8,
    0xcf29a818bd8badea2279592c7f23159ceed4f8e1b204708ae1fe7642300c5d80a10fc8c4a357ff884cbebf4e51c1d0e48b23d06e1fa89ff0f0,
    0x2e94528984853a89658989a9369a749b6222feb9f6b5f237919dac28a2adc7912ba0ec71b035e952206356a59a589777ae0d31a6865b9ee0e0,
    0x89c9fb2e795410128cf44da4c6f555cfd9795776762fa9e642a43b9b86e3120c748873d050a39eb0408793a038656c42154b1dd9b7f2eb4040,
    0x56e84ac4d02fcd2ba8a2755f9f50e65e100667ffea315f8b4f1c0d78cde717e006f2ddca44447c26accfc0fbe7d1e4a932d901a52e77fe8888,
    0xe728decb562896008c3b9a61d0238bef3fbfeec3fb7808f04fcaeb3da98fdacd31814910b558610c044a0dd0a9fec998f2335d6b63aaef0000,
    0xae036e6fe72ba896085c04d27b4cba79aedab47f85dec93f716c3c3533e54c2c266c5eacb002bf808000ab5e80baef15f85b81abf4dffe0000,
    0x5f1b807cb8c8c3f614fdf8d7d62960aede48bf7f117dcd0a421c0548f562dff984f0dd441010b800001fbce84c0b2ab0e9ed9aa2ab55540000,
    0xfe6bfb5c14431f1c2b59b393695d5dda7b88aa75a47dbee20ad804b6ec3706d1d6f70563a89c00ac182501f632d46bd130bf26e93e7ee876e8,
    0x7ed86e7e8746a3090fe58f51af06b2b6f19753be78e1e8bd48f91f3dcf3aa7735fd1203921ac481ea098cfb5a09816121b9b1e521bbff0bff0,
    0xdfad67bc9cf59eff255c741f943923beb6fbc36ca2555aa45c6524e54504b53b0a6bca6dd8780077621028a3bcfc32885c97c3a85cdee0dee0,
    0x12245d3f1a8fc613d21e8be9795f7ae16e69ffe7e2724ad5994df95e60d6f00f5414b3c5c04e802e307132400f4b8cb319230ec9ebeb40eb40,
    0x81c77070b8b553b316b76830b4ca7b3aea859bbd301c43fde8a8bc352b78e5c4b1fa2314e8b6064bc64280df2fc90bf310db57017e7e88fe88,
    0x54e9f96652759a230ad0d9208daa48fbc0b11efd134ee5f95702f21bd991626659c83d923dc0047a488724e5eb736e656b4338db83ef00ef00,
    0x5b360fe26f4779e223ea8ba1fef0f7cdf6a0f7ffeeae6acb387bab87a87d7c5a6b03a4ba438c00f400890fa9c2859d4572c3eec57e7e00fe00,
    0xd742825d5d3d6b68eef12df25d8696db9f671f61ff4bdf128b21c509b4f1b417c90259392001000400bd126f0a810ebc45f9beb92f54005400,
    0x929bc81e7ccaf1f67e781d6e5917db9e2d07ef7b06c27366b5635c2db6b9a3e5a28a934c2ef4663080ce2aef2948c1260e451f747ee8e8e8e8,
    0x72d746b67fb2238a86fd5793f9ac1c55dafbb43df189b05a2b253fa127259eaa1214f83db70c94d4b09cbe47812cd1efbb220e209ff0f0f0f0,
    0x325da554a1d5f9ae348b62da7b7fe899ea7f37859e6d6428e3a370fd293bffd04ee8ad55679040e838d317b1a1322f3e141b1b539ee0e0e0e0,
    0xfff82a6174613dced2dcef3be1f29f57f569dacaafd85f7bcf06f07ffab40010f62410023780005040560b5fe88229983dbabef2eb40404040,
    0x6a61fa2b8fd27cdb3c2acad7e8303ee3fb65eb5d68c0ba23ea21d8605ac58bc71fd2326c388a000062c5edfe90c5ae2110fb777dfe88888888,
    0x57545581fb9e15e6160f796f007b9e265bdbb4f98becac85e6c7f05828bcafc0f704628705400848881b25ba47fc0f1db3aabaabef00000000,
    0xcf956d187e5ad0e04a93fb422094febe55028fae2affe6fe3cc49ba0440efcea6ca23642dda2008280a189600f9774e768ddfbfffe00000000,
    0x9ba1df7e1bba941666d6cad5f14abb9a9b6c68e147ae10f4f36cd6f36b753cc2c12214694000000000f75d7d588c28a2ab4555555400000000,
    0xe63334ddc5ffbcc88375300f521f257fd6fe6840cdf47f067a795aa8feac86d6846b965178725cf638a4543185ae25259e2e5cdee8277e76e8,
    0xda29a9ece130eec586df1a9a350afda77ae2e7f3b7f4303b23b0c209afd890a8d950a7387c659f1be885c1059cc3030b0f0a8ebff041bbbff0,
    0xaf614f291c17aefd352555267c25be6fba6cfa37d7904896b8e0a2edfcec0f7b9872501f68192cc46086b8a0ad20a305be0ee4fee0a17cdee0,
    0x5ca0dac9b6d0df4d15a4b8b2be8e7fe27bdeb4c49ba9a9859a9bfbdade81118f2b8303a870c0cba3b0dec81020a0467e6bb31b9300c37beb40,
    0xe41daf57a1aabcea781b23bc65d301ef2cba3b2fd04d8d6a8c58c874742dee6c1fe077d8ee1db178c206c819c7ee1710c0c6b25e888176fe88,
    0x6732b84e8a676d93e89e92d1e2b2cd58a4b01fe2239372d42ff6279602c95a3b88c66ac60840089e888956e70759f14f67010def0083a3ef00,
    0x74ef38a3e993eb69d4c5e45db5dde14f845ffa49aae27e881bee6ab2780f5ead821eb3128204ab9a80036ccc3c28dfa74c9d16fe00c47efe00,
    0x2400d1ce4ad6f6728cb7d5b0a4aa6363b67dc43d804afa74a768e15900f75fa2c5e931770013861100364749128215cdafc9ab5400b92b5400,
    0x5149b4c5fe9ce48d76b98e43b766715e731efaef7cbb61bcc5cd0a000eaba87e9edeeef2c21f9186028b0ae98a9099025ea77648e8543ee8e8,
    0xe59c261ad01ef289c464b99ea25785c9c8e6936e67ed38b9167c1b017b9f249a4bcc847cacd132a0f008f97da16302801ff8afb0f0a89ff0f0,
    0x2e3e616046fb2a456c822b7a2bf398265bce53d66b8e176667a3a0022fd772e9f6ea0490723e41c06027b588a9aca1333e75aee0e05b9ee0e0,
    0x5b49eb2eb972efc56edef2dbdf70a91bd3abac2408deaec8db037c98b9f5b85a1e3bc1d010c17700006bc18a69413c0a6ff0fb0040f2eb4040,
    0xd941a61ab20b09def20f069cff7433524af9d6edd4df84f1f079bb2ada33c87a0f4b342828516e6a2c4884672958001cf6e76a888877fe8888,
    0xdc5c10dfe1b331124aef78835ef44353f0e7df6edf005eda5d403320a80bf6bb66ab36840cb97704c895001ae3b04c8e79e6ef0000aaef0000,
    0xdb28a384e4b935ccb6e78e7b9f310c19a8d76bc6b59930befaec446eda307d8b37333600a2c36b8000c816dff4c80bc7dcdefe0000dffe0000,
    0x5e555f3fd066c28ef690d4aa91dfdcf6dfa911849823ef065056d41156f24feb3f3c48000035000000672b83c28df9a4ff5554000055540000,
    0xffadef4ea70c0a7aacb775f7ab58415fa4b99739e7dd89ceb1a9097468e12750ecbb4c938eec449d52640436bbb5c4a14eece8bee87ee876e8,
    0x351febaae6d6b72b70e41e9758bfcda5df42fe88e1f446c15f2292aba80950b0328438b3a058e892888450aad02906053f2ef02ff0bff0bff0,
    0xee78f728e8991cfd7993877c0ef92151e0bb77dd625f98acf02e2a3d2f2c0c9cbd38a06f409ca2ae60a74c809c384582364ce07ee0dee0dee0,
    0x459e1285477cbc19c6a56aedf3849fa0c9b2ff955e6320d6e0b2593e1360e3892f4340323025800760e20082b4b24c82fbbb40e340eb40eb40,
    0x3811874953f9c9f3be87ffafa3aed28229eedaaedc65deafd4afcbcf66718ddc54924af084b2a45a82578efc99024221d666887e887e88fe88,
    0x2f1b0e3dc5664ee39af3dd62d6eaa1c0f47bfd1ebbb98a78205d6b44ebc9139d83b440098042006b48b06ee610dfab01cfef006f00ef00ef00,
    0x4a7605f4026bd1d988e63ded9ffbbd885ffe8ddfcde92bbb7d1678ee0bd2839c0e5280d6202420f72822c4fa23018fb5f6de00fe007e00fe00,
    0xb2673c06d5163ef58e3fb61778eb56e0f41e00de2b5723c42df82500558b72d9f30600df009c008c000f8f171e7386fc2f5400540054005400,
    0x26b3804fae4182ef7fafd36f79a757f5532fe93950e9b1e2f4e5c48666a375d99684e8dac8006878c00f4d5c5351dd307e68e068e8e8e8e8e8,
    0xea4f2a31eea10866ecd7f1de7ed0fd77cb73fba2b076d0850f8add42050cc600f1247c70d4484008680c1d3b364e26ae3fd0f0d0f0f0f0f0f0,
    0xa87ddb2ff1cb5c32beffe6fab87d86ad0eafcab41e5eae26a078546d9274125b9cc8da502a6822c058e61595a7b7b79f9ee060e0e0e0e0e0e0,
    0x4945dda4be8e8310b11a9de35ff1b5478a7693e3985090e88685663aabdad2c4b7f040d04000008000da73ba5aa3fff2ab4040404040404040,
    0x2a1ff93dfb39bc73a2375799ed786b5a7cf1020dd5dfc068712848da0e78d360eec004ecc6648002861cfc9c9fc777fbfe8888888888888888,
    0xfd0756795f613072b6b0c733928f01c72cef0e2b66a5e62091d77f2d66cf3be7fd0840800c040c480ca3abf3ecee37afef0000000000000000,
    0x21a2c54bcb1e71f42e6867bb6df1b942f0c62cec3ee17bcf4642ae1ccc9e25b62e088a28200802028021b7ddeffffffffe0000000000000000,
    0xc994ba7352f57343ca9d94c19f10b15ac18882a836875e7517cfba61543775734400000000000000003d736d5d4f3f55540000000000000000,
    0x32b6473a7e38ac3e756946ee44dc7fba2f2d11d1ff7f7972be86fa9ccaf3d62a90841ac2c6a68e77c88d851495d0bc06e8ac05a93e277e76e8,
    0xae2f1e67a59ef4a836c753317df36e4e5e145ec1d7f65aaba78994946af60904145c82f3dba8b9839808d00d8fb9382ba040774b3b41bbbff0,
    0xe617e394b5b9f93fdeadb43779ed5dbefc9eed8d7b9da83fb78767ac2204ac02f2b7df47c03d38d400a6914fa7ac57d720fc2ba1f4a17cdee0,
    0x67b56930e0347b9de54c5664649f8ab75869e9efce5ee3d211cf04a4c64ef1a9c0e10ba596882691d03035f0e2e432f300c61448fbc37beb40,
    0x4cedb311b16f5ace6ade17b075bbb9afa5b250b9ccb741f1f7384bf62ee5e89ac639e4ef136805a2e20e1862dede081ec861d3409e8176fe88,
    0xbcd7fdc1bc2dcf36fc57cc49a9b3e60bb6e2e66b938b4557e64a743e562735a18031b5164d1e296b44722be2d23fe3af40ea01838983a3ef00,
    0x988dff77dfd9ce7ae4feae61e6daf67ff62de36d92f2c8e8e3007a8030bc64bdaad3a20f540b73000027bb692a13d2f60093a9b47ac47efe00,
    0x846d7d4fb4b83e63eeff147dfc031fa4ec92226e9779581bcfe06463c5188e6500b562719e48e9b200afc8cca350215000b9b72339b92b5400,
    0x63d4eb986a866f2e8dfbe7bade73dcdef1365cbeb2f6aa54066f771cca07c8783ab873450d4d442830a8e85cbee62c48e88199a63e543ee8e8,
    0xbefeacc67f3ef6b86706fc7299e3ae7ce07eaefeec782f5417546b2c5b74d24868032a2f0b8efb44788903a62bbceff0902b106e1fa89ff0f0,
    0xaf72cfbffa36f6e4b7efef92edfa9274c2377dbbac1b201004f7fd062e40e26268dfcd1a43a03e68d042c98b3c7fac60e019c1a6865b9ee0e0,
    0x362c712fe96fdcfd5ad3735f743eedfc50c8bfd6fae929ff9193c170ee080020505c18f21c814880808120b05372230000fb15d9b7f2eb4040,
    0x3479a7bf6196167b84f7e59d9bae965ee670f7371ea2e6accf5cde3088229a28e8bb9d3b53589a04c8dc906d64f77c0888d101a52e77fe8888,
    0x2e0adff5f62adfaca4e3f17e6551cf60664ff7f04a8c0725fc0311f4d6d4e40c8a5e52e4a7f820cc0332d3ce6e7c50040334d6b63aaef0000,
    0x2022fc507c036f69d7bfbdffba6eeef87d475cadbeeba0c81f60c634e61f380888fd53292e60be8a00a0de4338ee7c00005981abf4dffe0000,
    0x274edef6c7cac98c1835997baa4c67b6d0b23d5e34542d9e97960d551e042a000053d7e22b20640000723df80333700000e19aa2ab55540000,
    0xefe85efb969abf0c4faeec5e3754ab7b73f8f276f2fbc491b292c85bdefcc08008e1df75f361881312b1c4e4541540c6c81f26e93e7ee876e8,
    0xa64d305e576f64bdf76f5fb79dd6ee2312d7559cdf2f90745344b660a128ac2aa8843d23238ac07ba8886022ea99807eb0991a521bbff0bff0,
    0x8cfbadb3af28a269bee77bffc76ddc88f71feebd65d710de9d30fc40c6bc92ff50ae163ad46da06ca0b720a151a26057a09391a85cdee0dee0,
    0x57d26dc1a0a58e85bfecbbcecc6120b7a088fdeebeeccd016379d5fc120a107d1077b224792a0094406b3997d42640e300e30ec9ebeb40eb40,
    0x527c36ba7d4135af92ddab6ede0bccef8f3fe774a6c7d52cb87c3fda0042209a24ebc71a96a20210c0cca44c8e3ac0a6c842fd017e7e88fe88,
    0x3ebe21fd5ead66e0f84a1bfe6a39ff3f2a33dff972c85f100b0329a0ed5e80e2041b4b93d1c1000c00728090dbec04af407828db83ef00ef00,
    0xb982f3e45cdd18f7ad001f52926ce60f5415fd9368b2a7405710883626f680a808742276e2ac02592090867efe5e80fe0070f6c57e7e00fe00,
    0xb2b3ea84b3b9d13db2b5ef9fed6b88b29cfe2e274d93c8f0862b00aa7a98000000c69ff5a9080060000300bfb350004400d9beb92f54005400,
    0x70cbe6bae6ee3b57e38eeeb374fb0fce58dff2d84f4ade138755d4c108c0f0602051adc57c14c06a381e8431427ad0c8e8650b747ee8e8e8e8,
    0x5799630a774af1a7fa18bc5349a8ecfa8cf850e7eb7cf3e80e60c70afbd4b84820823f6f8cd4100038ca94b8b270b0c0b08a1e209ff0f0f0f0,
    0xcbfedddd4ae5b8b0f66bfcfb5a46e2e547a0f3be51186c849e8b4ba84490008220654341f840f2e2b0e3c606bed070c0e00f8b539ee0e0e0e0,
    0x77960f7d876388f4e28a754d60788f1cfbe79bd43d2cfd615734e0112c90006090731a02fb9010c0000c0fdaa310104000bafef2eb40404040,
    0x8f6722f13e5fb87c1ce00c433e92b51f32b87a53d89407f0de5a70411ca6808e40502e7b9eae0204c06454b4ae28aa88487f777dfe88888888,
    0xa8670b422c9a5c31caa13283b1e0ce9a2fd96f7996809a05e75095ddd90448044853fd9dd304848008e9ffc7ab00400040eabaabef00000000,
    0x990cec9d133f2eefad2d7c37b77664b527f79adcc6b22b8fdff96a1648208028089c75497e02022a00ec26eebe000000009ffbfffe00000000,
    0xf7665dcc57a0a207da18870555f466c708e50061f086de5cdda366f2c000000000dfd33450000000006f677d54000000004555555400000000,
    0xcfd4dcae70f66cfc7fc0a242dff6fac68f6e9ebf0f57f30bfaa1188868d40f8800988a5842db582040db84a410c39e9c40645cdee8277e76e8,
    0x7a9d95e2b00e62a3be1d87f5becb58fbfad3d3bcc0bfec812bb2b0a27404028aa010a293e40eb34ae85c9633d406997e904a9ebff041bbbff0,
    0xf1367feaeabbbd637635bdd227d2c15ec6cbded2525da801862506656834051c68c8a8e06063d8fcc02b303628c07e66e00f7cfee0a17cdee0,
    0x8cd915121ccf8820b2d7afb812e49ae578fbe1a36afa2f5cd7b81180306e40bac09246a4a056d1e510ca7191102763c150732b9300c37beb40,
    0xbeca0ccbbdcb8b11eb1c978f7719faa6a8b576d4f07e9050762c104c2835c83a8277c41ee2ef6414804a5d0628c112ee88c6b25e888176fe88,
    0xdf6f8eb5883be90c8ac9f3ae27c878e96df8817859ebc511b784cced0ca6c2b64889cb97c0f5ef4f0020312e0485f9bb00270def0083a3ef00,
    0xa7a7962fb2996792ec7d12178307b93169deaaeb83ddba4437a4c11e8a8fb02080e7a81a8857164a8862dfc000cfe05c00d456fe00c47efe00,
    0xfd4eaa670a475231b4abb9e1621ccbbf8fad32e900e775613f225447006a4c410062fc70008fb51400fe400400e70250006bab5400b92b5400,
    0x841dda5c0a2abf482c7e33c54e1919acfc328edbd5eedd214ee20e4020ff925220b36618e0ebdc7848c6de90e8e9e4c8e8256c48e8543ee8e8,
    0x2efaca041ebe09aacee5eb7fb2a785484fdf0c9df1c5e44c0f93c880b02200c0f06e918c84ef67a08c482288f0b89bf0b06a3fb0f0a89ff0f0,
    0xeca3de6cba2ab73a32e0f0c6eed7d313a6b0fb0272f363239f2aec28786494d00234665a404dee924018b870806daee0c056cce0e05b9ee0e0,
    0x91c1bc41733db5fa426f68a1d9c76628d3c1006cd58b9554f355201040754990402aa010508b8550304eab0000d2fb4000f8fb0040f2eb4040,
    0x5e3899be45019bbc4afb9ff31cbb55ae23e3d115b77288bc46a4aa4c08360c8e0022fc8886e9688ec4802c88c87f6c8888676e888877fe8888,
    0x1a591e020723a7603abe8985368a3d482504499eb955d4026bbbbc0444e6ac4000fc248400fa9b44c082fb0040ef3c0040a6ef0000aaef0000,
    0xfb5122da26b36a13969da8bb9a87354f2750c806cf9221115e786c0280cd7e0288c44608087dfe02080dd600006ffa00005ffe0000dffe0000,
    0xd689bebf9effd0a7640d1b0d9098a183829c511e5a95b226ef67480000f1a00000de10000095080000bfe00000073400005554000055540000,
    0xe28a6586279756bb1f665cfe0736defbd25a1ba16a4008ab5ecc82c448ce906088cce8998ce0a0ec28d8422660ac08fc48fe68bee87ee876e8,
    0xef1bb31d5b9dd4657ae8949ed30d3cd59b9ed663591b504a0fe2848d803c2089a0ac0072a0e8d4ba88120c972008403bb02de02ff0bff0bff0,
    0xfda44f0b6ee9bfb80fa236ecbb49ea2ebdea1c495801a9a5d6e54027282d0864c01410701864a07ca01562fd60fd00fda00ee07ee0dee0dee0,
    0x9fd7f895ead5d8055ba0a65d5365ce1601bdf5e5891c1a0773926002600660d84010800350eb10e30043107a000f10eb403840e340eb40eb40,
    0xcd3c8a62b52eba999eab4b4e724ad6ae1a631b28439048c9464b884a8c0800a4482488564a2cc094c820e018c838c89ec85e887e887e88fe88,
    0x1dede933baadeda86cbab27887b5a3b96324d968271259340fae006b00e8008f40c500c800d904b8043944a940ec400b40ef006f00ef00ef00,
    0x16ad76cb00fa39ea86d1fb83dae8279aa2f51520828025d27e168056886480768816006e2856007608b2086600ca80de00fe00fe007e00fe00,
    0xf3c49d3a8bbeafc80e0caa5e1c50484a436d109096e5a2b8bf20003000f000640064008c0040007400f0005400340054005400540054005400,
    0xe58cbbefcb83fae435a06019bd399ab8b4ef19a9afb431210ecac8a8401008d060d06040e0a280f0e850c0e0e85040e8e8e0e868e8e8e8e8e8,
    0xd9b2efd57740b27ada425f6c3d80bf7a8a0f0c521f989fba0fd0a0806080a0848460284090609480e0002040cc7094b0b0f0f0d0f0f0f0f0f0,
    0x95ffe8df04e07e229897420aefe52ab7a8ee009804cf15131ee20242d81a2a7868383060206060286078606860d060e0e0e0e0e0e0e0e0e0e0,
    0x1472c9177a10498fe17a223683b25fea8db857ea3b9f32b32b40404040404040409040b040c040504090004000504040404040404040404040,
    0x9ceefcd08a1bccb7a81d0cfb5abe164340810e2c6bc1e7c7fea888888a0a06288a2a88a8082488888a28880808a20a88888888888888888888,
    0xfea50590d5df822890118c24960de44bd3edef23ff3febefef0000400040404000404044004040440044404040044040400000000000000000,
    0x3069d35e2b269a7c30c19d857dd7724053efcfd7fefffffffe0000000000000000000888808000000000000088008000000000000000000000,
    0x48201532707563147031ee15f147b4c34d7b5f7697577555540000000000000000000000000000000000000000000000000000000000000000,
    0xdb8755b5304a4af60cfef4c82676a299d5f1358023d6ccf4e83f1946f73df0b58a7db340d6df5ff1bade1b611e0c8e5d96b915a93e277e76e8,
    0xebd371f0c292d2c186af46f287afcf05a715ee58ce0093e8f024bfd870eaf4ce3544aca51e1cf8b999149b453a4a5b5d394a774b3b41bbbff0,
    0x22626809ea39933852df526be9e76af9a809a23953fbaf6528c9ee4d29aa6d7f975d909040af03b778edce9ea2444e04b4e19ba1f4a17cdee0,
    0xe9ed7d4d247ec5c7cd0ce9c200dc4917240879ba9e5056124080d6621debf353f7d1bc74457df9df3843305050f9a34b73331648fbc37beb40,
    0xf08b3677ddf61c2675c2efda019bcaad695c88192a18268c88a0e917d4d0ff0cd83f06aadacfceebb0ad374b45d1d7e198bbc3409e8176fe88,
    0xa9fade795ad5de40349c7b305706c32e95b0e948902e19a600c633281a6addcb8dffaf6f3e8ec14fa06e5eceda14936bc5ba83838983a3ef00,
    0xc24f011da3ad5ecb2a6c406b416317a47b4b1852941e55ea085ffb563fefdce2447fa8b44a3660928bb72a2f6b818cc709bf1b47ac47efe00,
    0x773a33c3d697180f111e2073ec90b88c9570b015a3a0552800a259f2bb7fedbe9229daf9969173bf9b4bbd3f96378c6b9b2c1d2339b92b5400,
    0x2ed4de9ecc05ea8e54fba41f1f792948c3c03af2d4466ccac87a958a5337998562b57334d05cdda26edddfa6898db5b72ef089a63e543ee8e8,
    0x7d6ca1623f4ef159708bc415bddb131efcaffab0fb076330903b1d3c96c654d9582ad3e5da9df2aa9acbcf4ecec08bb27720a06e1fa89ff0f0,
    0x979b28b6e4ebe1b7e347763e74373c2717a7e46c1b403e10406e170df53d1a5fed02c614bd1132baee9fc3f7e4cad3af920511a6865b9ee0e0,
    0x59773514f5e930f51105525cff905d5265c6ac788cd9040000d7edffae7dec524ffff608a957e0cbc2dfa5d2fbc1216bc79115d9b7f2eb4040,
    0xdca0e238c9f4207f15b53e5aca9ad8be4f8a69ae2284ef0888eb56da3ef5f27ca1c77eafcf54a7fd8e65f7688d99844dbec801a52e77fe8888,
    0x89a5ad929d9243744d3eebe9c1041301f675ab78c525a6400072f80d3e0ea25f7ecdc6ee363bc1f8f1f5954ea193a92ce9137d6b63aaef0000,
    0x2bbb296eed6eb8e54e13d44643f6cc6c17aaca4863208880207629e5966cea718957a3ff17bdce88b8d7fa81c42282d7a45b81abf4dffe0000,
    0x923fb67d1111c66156f69d5342154c9d4428f51c6412000000cff3775cfd13edea8bbb9365efa3a913b69b0822cea79181e79aa2ab55540000,
    0xda5ffeb57d82c0de103790a263b6104a88fa001da5d440c0c8439afe705de1afdaede67fe44f69b116f6471f4c8dca312a1da6693e7ee876e8,
    0x7341eba5abb1009faea149303d39028e690911f88d2d888e34f11b9e0ceffff4d7eed6b1c490d2d05ff927ff294250113b091e521bbff0bff0,
    0xaf4954ba6a6cf71e758b2ee8fbaa0ef2353d5a57216420258017538d7537376d175ecfa1e2e0b73598329edb7c21c6bc16c993a85cdee0dee0,
    0xda8d989bcc78c72b07fa1edc351f11b01acc9f9a17021003004b59d1d634d4fbf1b57bf71e2906e0cb6739aabb18148501f38e89ebeb40eb40,
    0xf6431fef62c2d92a2c63bd55b4f11a7a3ea4c499648e284c8864fce67757f5ff9af307ca80c21408f04e8d5f73510e92d861d7817e7e88fe88,
    0xc9858c7b5901a0432c8786fab02c02bea6fce712062f0ce200aa77ebbce95fdeab6c9ade7efdab6549262b4f8991eba94320b8db83ef00ef00,
    0x62afe011762584ef1673d09611162a5ad80d248b4343023e209999cdebdaeedde4bc8d8f96a8dde822ad4bf87d30b3e13058eec57e7e00fe00,
    0xb21fd9756cc694df2f62966ff1614168250105809c250064002a373679f36c27f8e7f6dbf3bd4b4db1bd456a49038a7375f93eb92f54005400,
    0xdf6ac15ffcf655f415d0bdc790f01e4432919ae44502424a28897216593fe935ffc37fffff4b33a338a526eda7092fb26e6517747ee8e8e8e8,
    0x2ed35062e0d620fff47509f41bba4b8d87d5d6a567e03490f0caa1bb84cf9fe7fa7a483a4acb242c7fb2ff2c694f03a6bb3a0e209ff0f0f0f0,
    0x585c69578d802aeae266679bf5ea74ec946a324750f8e03040e33caf1a4bdd7be7a0a8bc87fa443e3459f4d9c54e570b9c8e1b539ee0e0e0e0,
    0x4aab37f9f78b3051477430598ba5b11210641914c50600020ddefbdb6493fe097fcb6ee8865f1d08b8b7aefcda321130faaf6f2eb40404040,
    0xf03f1e1242c0c5d9d0b28cce3df2fee61ac8fd85deae28aa28351d47a70d7f2a9a99f665b17f5314be6fea10815e3660d25fe77dfe88888888,
    0xb10136aa3d05607dd67099e1c2f8a129cf1d37a63844040800987f7c59df133f60afd7e1e8db8e7ea2b684aa81aeea3d13eabaabef00000000,
    0xe7614326b2e676a9dd203248d9d4eb3ebcfcf3b3400200000887de1a38bccdeef21f9f466fa2baf9f081c9205bc250e7ccdffbfffe00000000,
    0x9b49f4d983bac410423a0f6c61407037500144444400000000b3a02b8c3e29dabd3eb9156d0897eab8439ff77b020aa8ab5555555400000000,
    0x31cdbb974717ede9b329be159cf5f18796ca00a3f8868785407a494746173dcff679c3f2e62b1e13bc3d7dd92d7601672ea64cdee8277e76e8,
    0x662339bdaf188f176bfc1b1b0965319e3cd8648ec091b787145f5bcf743bffa36d4aac21b81a192863fb9e73b0ef314b2b080ebff041bbbff0,
    0x8f1d3c20576004d9a1743bcbf5a99bb8a9ce4ce20a3dfd6700f7bb758356f7bb2efad896b6419286941d8c94b130a6a49c54a4fee0a17cdee0,
    0x7e8066e0c49e6bc252b880dfb5417b0a3bc342a770a89941a08bb9bb87e94e7de9efe61354fb9dd2f2b356540e98835a9ba56bd300c37beb40,
    0xe0ac38feb88f699769a7644aa6eec4655e1316f5001382ec28f737c6ff53f218b4cfaeecffa4789ee1e0e2cb2dad8690b2c6325e888176fe88,
    0xea46d04d40f54a2d852b6eb25fab7020677ec7a64cfebef20083fff8cfa3297aec76008f7a782487eec1aea4449a690eebc1adef0083a3ef00,
    0x8401958e230c9f0895749dd02203ed0397d48a1e0817cc902877c46be5effd7f7c4e4ea9b5e3689ea09d32220de0ae0314d8fefe00c47efe00,
    0xe309ded5eef7270c058b3e87e91ffccd858c8600000a93200091b9edfcdeabcdfef9fbeb86097d1b9dce93e00e4b8049bffb8b5400b92b5400,
    0x54398100a5fb7ec17acba579eec89c1a58b9e8e6ca0ea58240df9edae26b49df7dfe4e13ef738ee03691bcab2ca65d262e2c6e48e8543ee8e8,
    0xe45ad59003f879a1f3eae71e220f2f51d99ae480841d121014ff5adfaa7adb6d7091fec51128d914c787eb7f3059b7004f3eafb0f0a89ff0f0,
    0x30bac2da6e49d5699797007fa708f691873e2348c002075060fb1eeb99ef17ab26babe82b8f7f8953209ec84b7384117be1ceee0e05b9ee0e0,
    0x9400189eabb37264d44c5d3363573645bd944a30c002a28000dee97c7cea6a5e7e6eb062a9e363165bd3a9f4a860331cfb9abb0040f2eb4040,
    0xe6324c3a428de551b9e747026f2f9b2804698f4044891e20a02fb247fbd7d79ece3d3fb232a8056dd6bb169e4d3c283b76767a888877fe8888,
    0x460039934db85042b8ec6beb67ab47a8c3a7044000a12e00086f507f7af22b9b98d75bca8e96ba6f2a33da1a524187aa29eeef0000aaef0000,
    0xfa46a52f99c15f55c61fbdc4ecaf25977c816d2000c4820028182f665c797ecdc4caf1aac23fa8edc03e86adc210a1ef6ade7e0000dffe0000,
    0x9c466ba6c84a70ff377b6968ac31039e8f54000000a01000003f81ecffe7ec7d68007b4d52d53b47dd473b92eafc25aaff5554000055540000,
    0x6c204c68e7bc5bc70fb6d88efd3677f961e00ae28d4785cc0c7c1de53e1ae767c64bb463dfb05c0527864b3aba5c4a17e7e68bee87ee876e8,
    0xac93b8bd015cce3a97e98dceafa8b989bd01e434d001e4b3b4767f7e7397d3de6f7a9b81934ca5c8472ac2ad20ae24051bbff02ff0bff0bff0,
    0x8e2c2888acdca623eb2a8b64c26fad400f97b876921e00ab28a10bf9fe766193f8ef67143928a9aa150ca232ab0977903e26e07ee0dee0dee0,
    0xda614809e53cec2de938a1e330a4dcefa30a8038003cb012a0b17e5ea53e9de9f5b4aaa92d5ad63a4be5cec0ce233af17b6340e340eb40eb40,
    0x1b341d989175ecd50d409732427eff3fa09aca7a4af80854286f6dbe2fbfff537ba7772fa8e88aadecd136045b426e80964e887e887e88fe88,
    0xaa3c48e5a7e1ea822fce961d889a802e164300300c24082f40ebadefc693dbc3ffffe9feb4940d55cecc826f92b105d18faf006f00ef00ef00,
    0x64d53127ae26ec71ac6d80774bb5df0027a8206c285c8a060077349d6fe6bcedaabead52f1220cc036c0dd97d5664db5defe007e007e00fe00,
    0xf8804d968f1615f789e0a5f188362715a51700300001004400b4e7bbe4f3e73e96d19ecb8fc20273f4fa19a5bcd1a6b6af5400540054005400,
    0xb102029bfc07bb0dd806418995e7a0a5fcbe0e40105a42e248bd2bdffb9d0e378c9b3e716bde1b261e0b2f811fb47d247e6860e8e8e8e8e8e8,
    0xb1302d59017012623d3290d7374164894d387c200c34503cb018f5d3e6d7dbfc6dea09f6aa5c26eba32c2c67846a932a1fd0f0d0f0f0f0f0f0,
    0x8dabc29b63a6e05fe3f60a961027f15e22e848e060c040a052ad17e7fff1fe79e33d2ead82b3e324e9535e1d0e871f6ee0e0e0e0e0e0e0e0,
    0x294049749d2d4bb449de94dc5c68b369f4e0903010004000007944f9db8bd4bd3b3b5af27c3876d067f9dabbdaa997f85b4040404040404040,
    0x48f942976001ba0a3186a0672a7cd9b22e02eec20624028a288c778dc9779deef8bacfa66b4dc62616562747a7f635fbf68888888888888888,
    0xa0aae381e9a37a2ff5ae9bd03e89bfbabf48000c0000000040763462b1efbad5c52e8f8c9d6d7a7ef0254dbff4a6f3afef0000000000000000,
    0xab95e2fce07274ba039e2ae2fc1aff579a2a80000008200008b195ecfaa1384f12c35da67b77e8f030dff7f29ddffffffe0000000000000000,
    0x6d4a7d18125a1c1954dc644f0d594b35540000000000000000743a74b150805c758a8aa0a28baaa8a8135d5f4d2e7f55540000000000000000,
    0x8e67e0445e6c5a5d4c5cbdccaa1de4ccb8b3aee943b687c490149ddbbc39e63feb7751b1b9f972b4b6d776718f4714b6c8c18da93e277e76e8,
    0x5018ac33f610c14c0fe50bec28ede8123852339bbd2b4785c4f61eedd0ff96e5628c503cfbdb5a59612446a77cc31affb052370b3b41bbbff0,
    0xb13e73ea536a0700d4ea2ba833a937a4503d8eba300bfc49688dd0df75b5b8fe7c9afaeea7e2c82d23c8e9f78563b5d720d31ba1f4a17cdee0,
    0xde35d952e09944bdfa9409d8486293ae106fbb169fd8a532b0bc923a5ba5ec5798bef176e0d44e0bbb85ae7d83dc0b9240729468fbc37beb40,
    0x2a775c8e0ec3a022161bd22ca083fda02648ba2c03a455c028ad55e65ffbba66dd776f9459ffc8c10234a6eb64d534de88cf1bc09e8176fe88,
    0xaa1ffd6f76e589a1bf2442905406c145c0e13673230a67ef00ee9ef7171e9cbe04dac46f9cdb20112ffe68eba6332f8e00ee11838983a3ef00,
    0x5ccf7212c3c05cb813c248ab8bb6be9b0022693d551bd902080e7b69c77eb66effbd193cdede28f0d61123c86f49e8f600e539b47ac47efe00,
    0x6cd99efdaa7111f5ff1a44e200911e90003f6f9cb50e800400bf9f998e994c2db28afcd5fca6dd158da1a9f2c3e342540051772339b92b5400,
    0xb60afad6f201f0a4e28ee932e0c2d022a26e2d9985ef589808f777e73ff972d70d35793f89bbdd0ee6c43a17ac66bec868829be63e543ee8e8,
    0x854629a79e4984c8556dff21442c919cf429a78c271daa809403fcf1ccb3c72c1afd9f9faf107b70477c4f3403cc3bf09068d02e1fa89ff0f0,
    0x944df7704c04385ac703305e6e4f8e60c00fc452ce63bc80e0d69b91b9597bbea0399d9ff40bf43561241d2e366fbee0e001c1a6865b9ee0e0,
    0x683a8548eb68efc997f39b15dbab0e4060a49bf15701492020b3d9559f217fc9b2f3fd9971e1985893f755ea8beafb0040b15599b7f2eb4040,
    0xc8cffd54e9e0b4dea7c76f25600481c8e2b078c5dca708884a570936e36bedd7ff2bf75e8e6d831d8436f72dd6fddc0888c581a52e77fe8888,
    0x4c21e872da6e875bcbca2b8623c8ee80482c2de9ce19ae00005c3ceb9e5ae82bae0d7dcfa742600af6ef59897e6bfd0040610d2b63aaef0000,
    0xff248fceec907a57cf2492388ede860822f3c3bf79d4a200008ffffd9e9bedf99d2849a83ca6ef218c3c5d3bb6dd3e0000f981abf4dffe0000,
    0xa096b2b6fee848fe2f199d9da05b10000034afcde70440000084c33a87810fee6e9aff4c9cf644848f9747aee316300000939aa2ab55540000,
    0x222bb7862006afee368cda16041cb4cb9cd8110584744c851a6b4f7fb4af6e555fa9761efd7ea44d1a8e99797ecc0856c88936693e7ee876e8,
    0x1589821cbde915613f09f9b0ab8dd02bf8e99183eaa1206ee495469d9e895587d0350d3fe9763c4417099acabb8d807ea03152521bbff0bff0,
    0xbee0bdb1142d6f3e953522e34951c8784a595ff349310062385dcef0fccb1a1cfbf6825eb9a7a98394c6830ef02ce057a02b11a85cdee0dee0,
    0xe01233805586d2a996b1344f60ebf0dbf04538af0dcfb0e81031a3d5e1b08826d0dbf8e9e60d9bc23375f891aae300eb40a10ec9ebeb40eb40,
    0xd15260a2f0c3e88d1eee0a63c97848258a0a6e284e8aea870a0f1e8ff00f071d2466fffac2d4ee10fe126816ca4468ee885375817e7e88fe88,
    0x4935be397f224b237a2a4338ec254423083ec493c51c440b0454ee96bb2c41ac6e7fede52c2146300bd9887d2ae904af40b9289b83ef00ef00,
    0x7301e1c394c7912ad1f20886162780f380ee7d6e584e205a000e0f9fd2b5be8f7a34ece9839bb8fb3c5489d6fe4a007e0095eec57e7e00fe00,
    0x420e082ab9c18d61837d20f165a100e5007bcac5ee44009000474bf38d57c1598085f457d90be021cf89a6b1b724005400a9beb92f54005400,
    0x3548dcc0bb4b2d8104d966b8420ac2ccc8f100af7c5ec8c0c289f8ebbcebb64f65f7edfbad73cb12764d1b4144d0c8e8e81a13347ee8e8e8e8,
    0xe17cf2ee41d0099df80183a23f8a020d8e62cb6b7ecb01890bac9e5c79c83029a5b30d97dde806d1308dae85fc0f490b0628e209ff0f0f0f0,
    0x6832feb95d1270855274e6cdf8f86a52220003d3b2788042a00435a58feeb8befbf176f4f8ed4483c66916535ea0e0e0e0579b139ee0e0e0e0,
    0x328c8140c805e1a7b26337245ad03010405b18bcbf00103040cde617887e69e616cf33a1743c915d13b39a98d300404040b2f6f2eb40404040,
    0x92e0f89e9b9c1cfb274b00ac8aec4c80a445d711fa0202aa084c7814d74cb4b9fecfcbe5ee840c20976e846f6e808a8808e4777dfe88888888,
    0x80ca9264a32f2e1affaa8c04f64844884c979228ca40488000d72fd6a3bb849534276f94dd2a4685dbcea76faf04400040eabaabef00000000,
    0xc1024f2d85218dd2bec5c002f00aa28028d96fca1e88080800cd4e37e2ad8f41cb624c1a09b0a803d4ff75dffe0000000077fbfffe00000000,
    0xf1d4114d601e57fe6d60444676000000004ce9d51400000000103b01ab0ad0f3aee8d4e3c7045efbd55e455f54000000005555555400000000,
    0x64caa4ab295bd209725590ceba1056a900d0704e588dddd492af436f661a3d8da1ff932a6abb6511362ecc3c708f9e1ee0a64c5ee8277e76e8,
    0x387c951aef1c7c49c769cc3484d45ac468098ea460beeef7749899acfc36b1d9cefe1dc8e01aea091b01908f846bbbeeb00a9ebff041bbbff0,
    0x8989f727f61061c4ce00306882c0259a28e827ba082ccef8e83207373a9efaaa16a99be4b6bd7418f6125407687a165ee00a46dee0a17cdee0,
    0x56c241011699928a57e965a8a0a9ed6900240c00d096070600d1fe452c54a794d2dec1cad2fe6060fbe0a73540e5f18150952b9300c37beb40,
    0x8e244d957d8a2443d70404f24828a4e1627fcc7308c9fe5c00fcc797edd54af8ddcea89374f6c360571ce4c8885550fa88baf25e888176fe88,
    0x67245831862b86826c6368dac04aa1b30ca4c422cc5f632a08fcdb8518082744ce1b0bf8793ddd020ffec93f40c0f8bf00900def0083a3ef00,
    0xe0bb03671c0de346a61a52180a81a20c008644580afbd41280ae1588eed2b693a36fa7e3c4dab7023786cdd80047debe00d54efe00c47efe00,
    0xfb0d01310a14891dcf7370010069df10002294a400affb1400bb7795dcb3b3800fccb837a0a5e3452f9da35400d3835400c92b5400b92b5400,
    0x9b8c62ab888e2f129e147310405b807808c14ee0a475b6e8c85cdf661730e6782b29babbd24fe9b10e248ec8683b8ec868b47cc8e8543ee8e8,
    0x94be6f19551085801415ec40a0903ec0c003d140a0bcea4834dfd6c3380b70101ef9e70da5fda3440b2e5a30b0ee5ae0b06a2ff0f0a89ff0f0,
    0xe00da7402a3b911207b8ef00802a5e6aa0776320204d6aa0205379a4d20f3760778666eb02f3f3832e16dee0c01afee0e01a9ce0e05b9ee0e0,
    0xe89311e51692f0c53aff5b0040c8d40000626a0070f3865040d1e06a9bf96510b4c1f05211263d0271eebb1040d2fa0000dafb4040f2eb4040,
    0xc7c08602874d8a678e0efb4004f60a4084e57a8000a4af0008d8828706dbe72e877bd27a8b4499144e7cda88887f5e8888e66e888877fe8888,
    0xbea1914f61a00489f7425a0cc0e11c880498a300040ff244408a8a3a659588d65811a3cc2da6110b47eaaf04006a2b0040eaef0000aaef0000,
    0x2598d620592323330d86520880535e2022926e0a2a46660000ab6b758fa09519fdd04a1c854b62317e6d7c0000dffe0000dc7e0000dffe0000,
    0x13b49f9e9ae616ef6f586600005ab600004f40000055540000b58da7995159e4a001ca30908ffca6ff5f540000557400005554000055540000,
    0x95dea1804ac145323e1cd28262b6e2e330791210343068dcc8f9ffd2933ea2ea738a01322500a1d11e7ee8e660bee0bee01ee83ee87ee876e8,
    0x8e531ec31f04d70afb4ea02e74a8280ea4a46063b07694b3949c1c5717108fc7764a50d2511940c20ffa208af098947aa07ee0aff0bff0bff0,
    0xd09942454cba5e61c6c618b6a0984826808da061a2b0c0f7a0e9edb6e7408e39efa262074918833515ff206f20af20dfa03c60fee0dee0dee0,
    0x361b522b064c2b61bfa0b066d0cf00ca80b100da0029b06f90f12ce03e9b701516c7780e91a08aa353a350a310e340eb406b40e340eb40eb40,
    0x227b1072cefb9401a6e544dc244e08adc404a666826688e4285f7f0b674b0e7845709c8251600401ba7488ee88fc88fe886c887e887e88fe88,
    0x4f116e89e3098e39de210cf340a484b300a04c34083d0cab043508256c2e7f0c8ca1a9c0540149260fb8409840af40af00ee00ef00ef00ef00,
    0xa434909c37b8bd9a8e9aa87c02d6887e0acd02c0a2462a52003df000a5bf1531ec108432a30635547af6007e00de00de00fe007e007e00fe00,
    0xa6790a5c0af0a2df7f4400280051009600d400c20014001000ff19a582852f0d607d2aa377c1a6b8af54005400540054005400540054005400,
    0xfd1821b861e4330b36f48a48c65e44488ad83c68286a4c68c8cd7e391fbf4b0d45939f292f3001092ec0e068e0e8e0e8e868e8e8e8e8e8e8e8,
    0x9f520108f90a1318ae38502c186864b4e09c6c1808e0ac08f020b45c425c5bdd1442e409a7381f120fe0f0e0b0f0f0d0f0f0f0f0f0f0f0f0f0,
    0xb7453655a1f38dc63f00287068f068324008c062e04010a0e0bea60befdea40b77f4a41a80b3330b9ee060e0e0e0e0e0e0e0e0e0e0e0e0e0e0,
    0x60b0887029eabbaa7f500090609040802050e080e010100000f947e9ebb1b9a38e9214fadffa13ba3340400040404040404040404040404040,
    0x1802545b5a97d735d604488424c40c4664c04840c442c2ca88f3ea74d985151c8115038f0455ebcfee88888888888888888888888888888888,
    0x22a2a6a92bdbaffbef404c08000008000c040000000048040000a8c068a5c96fb887cf6babafafe5ef00000000000000000000000000000000,
    0x40c2d91daf5df93aaa0880280808808808080080000000000881f9d25c54fcd6d8bed5ddfcffefdffe00000000000000000000000000000000,
    0x1766569f9d717d59100000000000000000000000000000000041055550495170507571555d5f55755400000000000000000000000000000000,
    0x8c81c1021597110192eed847ebf4867434a1daea66918d8310aaf7c3d65fd81f32b595a516171476e80b738aa1b96d71b4fe95893e277e76e8,
    0xe7de13058d02401b34c02c18b9101b983004291c6fdbd091a4b5ded8294d119f3aa4d436af141febf02e7ed0b95a5345bb11274fbb41bbbff0,
    0xd2644decb494a44d08856091038131b6273787b42f27010f282e0df7ccd80ed1744d7e103a94defe605c607a6875cd61fcbbbb81f4a17cdee0,
    0x5f7cdeccc5a579af80ed41717511040c19140da680c121e7b0c2b7e164f29e891b8e5b1e132d29ef002e75d8d251f5b9d2f214e87bc37beb40,
    0x1dbc9e2495c92e15ca81cd43c414da01d9c9c858d7f9738428aff04b38e32ae5f22446c5ef8d5fe408f25ddc319fcb6d84d093809e8176fe88,
    0x56a6752e633c93170cc95985d9f925e9e9ab08289b41932004ecbf9f8ca343344edcffb28f8ffbab00722c765cce1d86a35545818983a3ef00,
    0x57070b5b09812140282ffd0cb53bb13bb42f2535e1bb9552009773bc5d515f418b841da81fa675f200dedfb63397abd47aaf19e47ac47efe00,
    0x1b072447f125971400d939972f46b529878354b125a00334003bfe53bbf6fd18b7931555b24103300080ffd0fcaed36d9bfbd563b9b92b5400,
    0xbc01ed93246c8f00aad1db484a78780b0ee3aa8ee4c2b7088861ff286f6df676123908f75cdfbc88c803593e08dbc5a7e4239b963e543ee8e8,
    0x53413c90fd9be614ec5aa84009df50669941a2c02d1b87aca426ea837a9864d237e45f1843ae6b94f0fb9ee79d10ca448b31190e1fa89ff0f0,
    0x7f04dd411f8f3580280f4334cc2261041f16957807347d28601b1a54f88ef1a8cabf8819061916e0e0f51fd2bc8e02a31ea3c1a7865b9ee0e0,
    0x4a5d6fee4e8f865070a6f11161a462407b7a0b104c7ea61000df8f3071d38d0b3380bed0f2607b1040dbfed0e6e5845917e9a51937f2eb4040,
    0x9780b18089229e4a4a3ec762db3ac12dcc0fa710140abc4208e5c33e5be4f513d535e6ded086fe88084ff7df384806ac585184152e77fe8888,
    0x8ce7fa21dab0a8004029e5466d872aafea90078affca8a44002ddce9e5f4aa9acfd87b012fbaa700005f7fe554224f2b7ba5411be3aaef0000,
    0xccd388830cbb3ea8882bf253f005830d170642023742d6a000eeebe6d95f4f7cbadac961f411fc0000c37df61db4a8b0f45b09ebb4dffe0000,
    0x6bdff32053401400002056c23f417101f7b66510151e140000c9fddf43815103af237fa287171400009baf5dc47647a8a3539baaab55540000,
    0xb6d655f236b6820500e4bdeeac26b37e3e1571b55e92c8648026b272b5adbbd3966f1553524aa8dc68db7ede759089813e3d26317e7ee876e8,
    0x5908102e162b04667cf7cf9ddb07ca0e873f8b8a17022033f4dc7c6fb1d950146bbf10c6ef0ba0abe07d7fbccbca10425b8d12521bbff0bff0,
    0xc6692cb0b036a294284239e7afa4c8ce551e5de3cbe420b6a083a853d747d2e556fd7b854c9460bae026c65fbde5b10d1c0f99905cdee0dee0,
    0x3ed0855c731e002780988ec83d98468bfe909517d970a079003130ea29f05da237b1c29f33975007007fbbf4417800d673610e89ebe340eb40,
    0xf04b484250468b442974b0b9d0bf64adb63ad0b5304483c282d4dfff488ce44351e3fe45fce886e88b889eca556adb8944077087e6e88fe88,
    0xddaeeb299f34402a004462cdd9464a8dabe1cc9b2fad00e30065e4ccd1347a4f6d70e92e0ff504ab000ecfffb1005a03c7292c8383ef00ef00,
    0x768ba931f1d6805288064aa9dc041fd7542c6253366c00d2002ff4fd154acda67f6db36a2f6400fa00a6eaa7fd51a7d73ec166c57e7e00fe00,
    0x3ddaa679f140030001fa86ff1cdcb0167622a318550006400c922ecb1c8c2c7ddfc8e95af74003000004d27d1ab8cee85f1beb92f54005400,
    0x3e37c954da888a884a5fae6678e8e7f82efd845f7e40e808c227fe14bc6033b75eb59b7b16486848e8d1716fff264b82566d0b347ee8e8e8e8,
    0x12e60fbb25ccd8987c8cc90615081740971c1cf68140ccace41e72ab73040f1a154b0daafbb4b0c4b03515d3aadcb2610baa1e209ff0f0f0f0,
    0x365b777703c20248a8261cecb0327e926633ee437e28c0e0a062357ac1e8f1e10c4ea7f70ea0c0e0e0eb38aef37e3623845d8f939ee0e0e0e0,
    0x16eb6df8bc0507000b070a0094302fdd98cb2b763d0400000d7103a0360640fb6402ee373804050405f6ea7b53a211127eabeb2eb40404040,
    0x3a5c1240648c880ac8c2b53d9362b8a91f4ae24e2e288808cac4d8f7539b99b9b3c294de6e2888080865ea62c6158425c07b7f7dfe88888888,
    0xd7eeeb2bbf0c0484401a093806ee02316fe8ac9a2b440000408b6aa2b09fa813efeeae83ef400000000577aa9df80f1f51aabaabef00000000,
    0x54ebd3cff600082008d0a89f060d8583fa7fd54ffe00000000e75118831127bc98977fdf7e00000000121040eb94eabec8dffbfffe00000000,
    0x2bf1503554000000005c4c1ce6ac7c8aabe151251400000000089c5fffaa28aaabb351415400000000ca42ffb6a202aaa95555555400000000,
    0xfed2d00560978113200a4eeb1fd9a7943ef8ce6420afd4a6281afd84165e81c59e595ad4e89552fee88fb2e147ff292524165c7ee8257e76e8,
    0x9fa11a4cc4906066b84cfcbc8c4c5a05cf99be07e0abbe26f07871486ac3550b4afbfe9ec07f5f1bf074997a64f440803b82bfbff04b9bbff0,
    0xeb391f796a3115050abe162464ba64f13674ff3cc811eead4813022214eab9d6dd25bc352070ccbce0a11731b5f928819c27d6dee0817cdee0,
    0x9f083da110a15be710262ee426048cb5a2cf79cbf0005829f01f0c1e08b46b058a1c0b008029bbcb40fac39a7efa522d3ba123d300c37beb40,
    0x762c6a59800aef1488f9a778c58e2b64476c624e8802eefe00d2a990ec5d696073127ee600e0eeee88cda85174b8c248f218e2fe889166fe88,
    0xee222e2684e5ee2e042d14a24f8821846f3cee9600572fb504a581806cc889c2af98ebe9049a4baf002f3328eac5d443a7c8a1ef0083a3ef00,
    0x7f0ef43a082adeb68014071432c9401d7f0ebf3a80d31f12084127417fc5805a6fe5b51200e3feb6004fa549b192a8147443d2fe00f07efe00,
    0xcbcbafe0004fabb40009d91f0a4451c7bb462dc0009faf3000199cadd04944b512ef2e5400db8b3400ba902308a545472ffb2b5400b92b5400,
    0x1f00784ad07d75606a56ee12c826a187b286644ac8c6f20a429defa7043b46817622bc60e8d7b2c8e83bd2ab4a0ecd1216957c48e8163ee8e8,
    0x3a162fbca412ba0ca460de84c21605b89a264fb8a4369a4cb46820e42604a0aa87031c28f41e7b94f0f9c504825dd3441f2abff0f0a89ff0f0,
    0x37f7970200f5930200dd9ba43ba431047fd5fb206836bf00201095069c665b798f2ef728605437a0e092022a72a211033e0deee0e05b9ee0e0,
    0xbfb19b0070aa4f50704b6062420f9100bff20b00f0ec5710404ea0522a40d030dfe8ff0040fe7b4040550064601475855b9a5b4040f2eb4040,
    0x6e6bf000acade000a1f979f3d02971693c8ea0008e47e8808e3448d8506881a8356fe8888c6fe0808ae468d86a2810576f576888875fe8888,
    0xbfacaf004002a4004006ba572e9b14f3ffa0ee0400a0ad0040a98938a82ac5efbbacae0440a2ab4000b49d0b2c05900b59eaef0000aaef0000,
    0x3724120828f33200083223ed2c7a424f7f36500008b9720008fc63afed3a54397755f20008e3fe00004b6d06e7184191f4ddfe0000dffe0000,
    0xcd755400001414000048a68af4efa326bf25540000545000005cf506f0d4f726ff3454000051040000ff85aa9481faa4ff5554000055540000,
    0x5e3660be60d648a268f8cdb9530347b37e36409ee89ce8bae80ae33ec32807bf1efee01ce85ee8bee816ab9b83601393767ee87ee87ee876e8,
    0x19326093f0bdf026fcdd708e421502011b33e0f3f07bf0b3b4df1a030ad102141b6be0fbb069e07bf0eb5053400d40430b3ef02ff0bff0bff0,
    0xce3e407a607ce0d4e085e91deb92218bde56605e006c60f0e00df4a7cfa08f93dec2605ea04e60dca0b9af096b90012116ec60dee0dee0dee0,
    0x7b134062008740cb40d727d934182803bb3b406200c740eb40c0c3e9941838373bfb40e340af00eb4092121a16028292fbd340e340ab40eb40,
    0xe42885e88e288fe08370c2174551c016e4c884688ce88fe88d73c2425551f007e4c885e88ee88fe88191d2907180401ce6e88fe886e88fe88,
    0xafee00ee00ea00af00a3e207e6b70f4367ae00ef00ea00ab00e2ae3046a4b243a7ef00ef00e700af004fc8330e9359048bef006f00ef00ef00,
    0xf6fe00fe006c00de00143058e356b6307efe00fe006c005e0015f209f2d6af016efe00fe00ee00fe0004a457a705a4d07e7e007e007e00fe00,
    0x2f6400740014007400c7aa9e4ee722ce2f7400340014007400ddbbd736c32ad62f6000340014003400f9b4a67cb53ee82f1400540054005400,
    0xb6c8c868e8c8e868e8ed670045a90b1e3ec8e8e8e068e868e8ad3f086b3d310f0ec868e8e0e868e8e8fdc30d2b2c031c3ee8e8e8e8e8e8e8e8,
    0x9f8ca48c8cb0b48cb43e0727021e9f9e8f8ca48cacb0a49cb416540d8a045b92bf90b494b4b0a490f0328e548e0a1f9a0ff0f0f0f0f0f0f0f0,
    0xde60e060e0e060e0e023af8657353d73dee0a060e020c060e072cec3c1cdbfb1ae60a060e0e0e0e0e0e6879211df2b939ee0e0e0e0e0e0e0e0,
    0xeb0040404050404040781efa7ca0ef7aeb0040404050404040fb686b6c3b39fadb4040004050400040f33efa847affb2ab0040404040404040,
    0xfe88888888080808884a6374d3f3f7d5fe8888888808888888498cc8f3f5f7f7f68888888808880888636ce24371755ffe8888888888888888,
    0xef0000000004000000a43021b0e7fbefef0000000000000000a4da21b2a3e9afef0000000000000000a8b2afb0a7ebabef0000000000000000,
    0xfe0000000000000000b16c46c5f5f9fffe000000000000000091f8e4ddddfbfffe00000000000000005775d6d05df9fffe0000000000000000,
    0x540000000000000000555155555555555400000000000000005555555555555554000000000000000045555555555555540000000000000000,
    0x68839d6336979614682f89eb1e1bde9668b79971560a1486e8ae9931369f164668ae9b971c9f9e0668bb344356559e34e88315013e377e76e8,
    0xf0688a4cab9b7fafb0519b0f8b097faff07c1b1f8ddb7b8ff0608b3b8f2f0f9bf0ff4e086f035f5ff09d1b1bbb070fbee05a6b489b41bbbff0,
    0xe08d75155c1f5cfea0af45915c90fcdca0ad55169c95dcd6e0bdc11dd491ccf6a01656755e88cc7ee0b3f495dc314ceee0323da1f4917cdee0,
    0x407746c95b1e731340230ee93a12731340233ee71a12339b409e96934b237bc34071134eb31eb3e340fd4b812b899bd340744843fad37beb40,
    0x88c1e889c6a156f48867bbc93ee342f688a572c57e6152fe08cf0ae37e43f6ce880c42a5846976fe88a312e4fe0d76ee884c8a40d6c0f6fe88,
    0x1400822b88ebef0012a1a083aaafef00b00080abaeafef00012180abb8efef000e08022b928bef008604e0a3a0abef001cc0818983a3ef00,
    0xfce712fc629e5e00f9d6fe7cf88e5e001654b87e7d6eae005e07107e895efe007c8128f6e87cd600b3a3205ee354de00e329d47ac47efe00,
    0xfb5ffba35701040089ffffab17a914000bfff1ab358b4400ba37f98b15015400ab3fff231301100067fff7ab33ab14008255ed39b92b5400,
    0x4803a3233659f6e8e828c323166976e8c80ba32b36493668e82ec3be1e2774686890eb03764834c8e8a9b921366e66c8e80ccb063e343ee8e8,
    0xf068440a1ba2bff0f04a442a0ba09ff0f048240a1ba2bff0f04a040a1b92aff0f001704a1baa9ff0f005240a0baabff0f055c88c0faa1ff0f0,
    0xe063009f1e2d9ee0e07220871e29fee0e063008f1e39dee0e04244871e3efee0e043008f1e19dee0e060108f1e5deee0e0622696865b9ee0e0,
    0x40fbd169ff6ad30040d0754dbf9a93404059d16b5fea530040f3356db70a1b40407fd1e9bf48b30040bbc1695fe2db4040a1110bbff2eb4040,
    0x880285577ef57e88080b9557f6d57e880822855df6f5fe888821855766d7fe8808aa851766d7fe888822c335fec1f688887ac5352677fe8888,
    0xd1149b59e6ef0000d114dbd9e6e70000d1149b59e6ef0000d114dbd9e6e70000d1149b59e6ef0000d5189f79e0ef0000a1288b73aaef0000,
    0x6901d3fe5b5e00007c01fbfe5bfe00006901d3fe5b5e00007c01fbfe5bfe00006981d3fe7b5e00006881dbfe7b7e000048a193f4dffe0000,
    0xefbe28ab15540000efbe28ab15540000efbe28ab15540000efbe28ab15540000efbe28ab15540000eff728ab55540000e39aa0ab55540000,
    0x68a6bbb716f6689268a6bbb716f6689268a6bbb716f6689268a6bb3f16f66890e8aebb3f1676e874e8bea337367e6838e82767b17e7ee876e8,
    0xf05854d6bbafa03ff05854d6bbafa03ff05854d6bbafa03ff05854c6bbbfa03ff01880d21baff03ff05302420bbff0bff05b004a0bbff0bff0,
    0xa0a3efa1de6660fea0a3efa1de6660fea0a3efa1de6660fea0a3efa1de6660fea0b3efa1de4660fee0132381dece60dee02109a15cdee0dee0,
    0x40021045bbfb40ab40021045bbfb40ab40021045bbfb40ab40021045bbfb40ab40021045bbfb40ab40009ce1bbfb40ab40022a837beb40eb40,
    0x88d056b50eee88ee88d056b50eee88ee88d056b50eee88ee88d056b50eee88ee88d056b50eee88ee88d057190eee88ee884154496e6e88fe88,
    0x2e8028bef00ef0002e8028bef00ef0002e8028bef00ef0002e8028bef00ef0002e8028bef00ef0042e8028bef00ef0003e803a3ef00ef00,
    0x45e74436fe00fe0045e74436fe00fe0045e74436fe00fe0045e74436fe00fe0045e74436fe00fe0041e74436fe00fe0010b6543e7e00fe00,
    0xe51e9f2f54005400e51e9f2f54005400e51e9f2f54005400e51e9f2f54005400e51e9f2f54005400e53e972f54005400b51ebd2f54005400,
    0xe83c33147ee8e8e8e83c33147ee8e8e8e83c33147ee8e8e8e83c33147ee8e8e8e83c33147ee8e8e8e86d27147ee8e8e8e87c33047ee8e8e8e8,
    0xf032063a9fe0f0f0f032063a9fe0f0f0f032063a9fe0f0f0f032063a9fe0f0f0f032063a9fe0f0f0f03204ba9fe0f0f0f03a06b88ff0f0f0f0,
    0xe0f39f9b9ee0e0e0e0f39f9b9ee0e0e0e0f39f9b9ee0e0e0e0f39f9b9ee0e0e0e0f39f9b9ee0e0e0e0f39f9b9ee0e0e0e0b39f9f9ee0e0e0e0,
    0x40fbd2eaeb40404040fbd2eaeb40404040fbd2eaeb40404040fbd2eaeb40404040fbd2eaeb40404040fbd2eaeb40404040fb96b2ab40404040,
    0x88dfc9fbfe88888888dfc9fbfe88888888dfc9fbfe88888888dfc9fbfe88888888dfc9fbfe88888888dfc9fbfe88888888d7d1fbfe88888888,
    0xa8faabef00000000a8faabef00000000a8faabef00000000a8faabef00000000a8faabef00000000a8faabef00000000a8faabef00000000,
    0xdafddffe00000000dafddffe00000000dafddffe00000000dafddffe00000000dafddffe00000000dafddffe00000000dafddffe00000000,
    0x5555555400000000555555540000000055555554000000005555555400000000555555540000000055555554000000004555555400000000,
    0xe83f5674e83f5674e83f5674e83f5674e83f5674e83f5674e83f5674e83f5674e83f5674e83f5674e83f5674e83f5674e83f5674e8137e76e8,
    0xf052bbbff052bbbff052bbbff052bbbff052bbbff052bbbff052bbbff052bbbff052bbbff052bbbff052bbbff0523baff05a3bbff0529bbff0,
    0xe0a15cdee0a15cdee0a15cdee0a15cdee0a15cdee0a15cdee0a15cdee0a15cdee0a15cdee0a15cdee0a15cdee0835cdee081dcdee0217cdee0,
    0x4001bbeb4001bbeb4001bbeb4001bbeb4001bbeb4001bbeb4001bbeb4001bbeb4001bbeb4001bbeb4001bbe3400bbbe340b1bbe340d37beb40,
    0x880166fe880166fe880166fe880166fe880166fe880166fe880166fe880166fe880166fe880166fe880166ee884166fe880166fe8800e6fe88,
    0x828bef00828bef00828bef00828bef00828bef00828bef00828bef00828bef00828bef00828bef00828bef00808bef00828bef0003a3ef00,
    0x943efe00943efe00943efe00943efe00943efe00943efe00943efe00943efe00943efe00943efe00943efe0054b6fe00947efe00d47efe00,
    0xfd2b5400fd2b5400fd2b5400fd2b5400fd2b5400fd2b5400fd2b5400fd2b5400fd2b5400fd2b5400fd2b5400fd2b5400f52b5400b52b5400,
    0xe8447ee8e8447ee8e8447ee8e8447ee8e8447ee8e8447ee8e8447ee8e8447ee8e8447ee8e8447ee8e8447ee8e8447ee8e84c3ee8e84c3ee8e8,
    0xf0ba1ff0f0ba1ff0f0ba1ff0f0ba1ff0f0ba1ff0f0ba1ff0f0ba1ff0f0ba1ff0f0ba1ff0f0ba1ff0f0ba1ff0f0ba1ff0f0ba1ff0f0ba1ff0f0,
    0xe0ff9ee0e0ff9ee0e0ff9ee0e0ff9ee0e0ff9ee0e0ff9ee0e0ff9ee0e0ff9ee0e0ff9ee0e0ff9ee0e0ff9ee0e0bf9ee0e0ff9ee0e0bf9ee0e0,
    0x40faeb4040faeb4040faeb4040faeb4040faeb4040faeb4040faeb4040faeb4040faeb4040faeb4040faeb4040f2eb4040faeb4040f2eb4040,
    0x88f3fe8888f3fe8888f3fe8888f3fe8888f3fe8888f3fe8888f3fe8888f3fe8888f3fe8888f3fe8888f3fe8888f3fe8888f3fe8888f3fe8888,
    0xaaef0000aaef0000aaef0000aaef0000aaef0000aaef0000aaef0000aaef0000aaef0000aaef0000aaef0000aaef0000aaef0000aaef0000,
    0xdffe0000dffe0000dffe0000dffe0000dffe0000dffe0000dffe0000dffe0000dffe0000dffe0000dffe0000dffe0000dffe0000dffe0000,
    0x5554000055540000555400005554000055540000555400005554000055540000555400005554000055540000555400005554000055540000,
    0xe87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee87ee876e8,
    0xf0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0bff0,
    0xe0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0dee0,
    0x40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40eb40,
    0x887e887e887e887e887e887e887e887e887e887e887e887e887e887e887e887e887e887e887e887e887e887e887e887e887e887e887e887e88,
    0xef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00,
    0xfe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00,
    0x5400540054005400540054005400540054005400540054005400540054005400540054005400540054005400540054005400540054005400,
    0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8,
    0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
    0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0,
    0x404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040,
    0x888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888,
    0x0,
    0x0,
    0x0] : List ℕ).foldl (fun a b => (a <<< 912) ||| b) 0
  let p2 := ([0x36f2748217bafe51fd8363feb0ee2ffdfcbf9dbccafeefc79efbdb4e7ff4f69f79cb17eee1dc139e963b614bfb0aead9008080800000000000,
    0x35d1eda4fa1a9bc2f7bcbb69d6b478fa9d96d36b9b3bd5dada57f729ec8ab6caf6eb5168dc4ec6d345808098d8509e0c800000200000000000,
    0xd918c36ffa8d4b3d7ffde16fdbf7971db7be3f7e7bdedfbc3be66f9ca9269df265fb7d6c4e78c9b46a3d4e2d065189a8200080000000000000,
    0xefac7f0d3f6c73f1efddf25bc37df87a906de3c98d93e0e9dd73f22252ffcae2330958b866aa3a4a1240022910210928100000000000000000,
    0x37ac330dfbcf574ff2591d51c1a2cdb9b7e99dfdf1aabdbfbea965795cdbf883ece3e1dadb9669bb302008a334082a02800000000000000000,
    0xdd114be9ced2cda95e67e7e3cb70963b6786960bf4621290c7efcec6bfbc73bdede4390fbb63a1201620400048204000000000000000000000,
    0x988c9f14b9d6bdaf7ed33fbfea3afedc9b1e8b26c7b3b6bdfedefc363e8ef15fffa7fd56a7e672a29a00060412000100000000000000000000,
    0x7c259a2d1402196b0d6cbe57ebd9272fec810040c110c100133a891b71567dd76c023c00000a00180a04101200000000000000000000000000,
    0xda5e7ebb6f1ec66e752fe5fe6dd1c579ecfcf9ea5e3f8beb6a43d9cd2ac6972c29dcf295464e087fe871f160b85888f820d4ea56c0d8808800,
    0xc0bb93f3974bfffbf3d7fc3685d607f1d3b650ff14b9c944d9eb6d755c21c04242ba872311c9b776d4ff8802800cd0f010a4c8f4c4fe444000,
    0x99548ec3ff5c7dc3eb3e4f65943b90698f7c52579253ebceabdb23bd46b324852bb76cd36771b8fce886f311089a801880ecec5e0a7e822000,
    0xe4e604892b0d958ffe67dcb7511c91fc1a96d5d7575d118523f84abee74c93dce09f121119eeac006b3fe426524f8a0900fcebb7003c801000,
    0x3ac3fe96a6806efdf78fa749f136747ba1adc832b6e929297cbb5ea8cc195a5be2af662a8c191c4a7af7ec18c004389800fcacbf607e880000,
    0x1bb0b6a9633ee3c67acff1f34d9cd732077de4b1444867cc277f2a6b835e7c338cb1c5328ee1d0698e89c86223b1800800cffe7c667c4c0000,
    0x80d896433f48bebfc4c78349bd3bcde62d0fdef971f53c8b77734474658ed4ecdc056ae3f1eb8a21b0b5d829010e0600006ec64b843b800000,
    0x45481c946fe16ad77a7e55e56be2b58d8a7d9d1d3789ddbde577ec03f30c7b8cd440c3e91dd88b00db50081c580a4a44004668dc8246800000,
    0x636e26fb6fdd47fd4ba4047f296bb83b29616effd2e59ca0ecf97e896ef8497f81c3e68f838f847da863c4e068d8c0e000356659c0abc00000,
    0xf4883d92b37ead7cfbe58feedb92b7f6bbca606b451a1f55c94b7f5c1cd7f672624c177159ca8dcbe40340fa18145a0000c4ffd0e056600000,
    0xd88cca94ed30f7bb749e838f7dfe878a54d4f2e34fa2ee2d3fe7a034828b7c9c30a76e01d6dfad7b4af867902a60302080f57e5978a4600000,
    0x9bcf4dcb5763dceffbfea0dff0ed51cf26f44df5f75cd5dd32616a0afa4a8b915a45d61e569a48e55022e1b3c0084040005eea264808100000,
    0x57a9735d632efbcf34e83bf53b96cbbc06accbccf0b68ce69cd95bcfd612d2a682de7fb790c3bef2ec01b9d838802080403efe5ad088000000,
    0xd2bfd2afffbdbeb98e2ec84e09dff31cf775a1f8d311f14faa626e42e38e8f12caaea7130d0210a3d2c20f178d888000004cb6949c44000000,
    0x3feeac464e0f1bffdeebf4dd3ffc077f18a567d4147ca2d5bef3763fe00e9c7ccbcd377183fdb20adaa5669a8012000000ae7e540a20000000,
    0x7e405821ebb971cdfe74c024c83feb2996f9e79721ede39e2c4d11ab4c003cf78a53ebc44d84ce762d19022819008000005c65080000000000,
    0xc4fdf42f8369be27fd6cf639e3a8efeeb0fe910bceffe6ccd13ff007fa26d803e0d43f745efe6e3828e82417a8e40238a0ead916c080008800,
    0x24629a15feb8ee8d0dc7e6763f271a4db8b7ff678573305113a1b8f00ed6d67ac8fc48a37cfeaa96c684cf5a44c014c0002ee4ade440004000,
    0x65c4859e747a1f3efafed73f83dff78624fdf2d2e4d323f2f631f7a721912d713ca3f813935aefc56ab0a3188a882048007e6e77a220002000,
    0x2c9e86bdbf7cae5fef7617ffc1fdb0b6537fd97c9d7269ee0b1e8fe53779144a8ac320fdd26aa54403d374d0a04101000dcd0361010001000,
    0x3d949cbb4d77d5bf3395d33182cffb8d403fc927e7f7e5dccd8d76ef6a81e88300fcefee943f3268304b0ec98884001000a68afe8080000000,
    0x7b092ee30fca3befcee8a260a49e7b369ff4befcd27fbe6b1d657c7f8e606c7ca2743a59bcf4e248d880eba44c080420009fd6246c00000000,
    0xa0ead6bd72dc1fef994597257d58de672efff1475d254c7466d696d3897cc27006cfbbe0821f70a0d641453680a800000078113a8080000000,
    0x3df69dde0d376d7f372bf9f6ddea457000f6bf4d45c9ee498f42ee20df9aa0b9628abf41d0400a8980ba403888000014004600468000000000,
    0x6e6865d037b62f7db0147d7f793fceb5b6aa8abffff3dce77903c9af4c8849c00dc4f7fc219b66f38ca882cc281212a000b4ec8b8000000000,
    0x6ca5bf7a16df77baf7c7dc64651eb07ebd75b2b7f66aefca3ed0e644a756f2ce232d65cadeb7195423a282bea010001000c4e0de6000000000,
    0x7abfed628be7f1edf19f97c8bcf466259cb989e7f797cdc5fcfdcd4c33b0c7a334f3263fb83fe9f908980845e110a000003864ac6000000000,
    0xfb625472cbde2feafec0956f11fea75afb518f2a5b04abb2ae702af969d0f0c24a3a3a8857608c3cb204180878400000004900081000000000,
    0x7eb3a75d33dff3dc5bc9bdb1d0bb82f701bbdfadfbc33dbafdd0890f4eacd05d436782dcffb6dc16a2a880fa6800a080008980820000000000,
    0x95ebb66dc3c32bfa359ed4173768b32763d6fa927667fbcfcfee9f2c480cd358672f8cdb8d81a381e4040c32a0000000004444440000000000,
    0xfcffdfd6fdcf73eedf1ec50efd4dfdb8a0ff9fea46fc082a8e0da295e40885784e80b6fb738ac020f0224a2248808000002204000000000000,
    0x9af7fd9dbfa87c6ebfdfedad996a8a2497972735bd204e0517f7a033ca1d00a28b5d67aa010090200800000000000000000000000000000000,
    0xae098556ff79acffbc97a5a2a1bf714e75eedffad8979ec4efb7c3ce28c6209839fdf2f4dbe32a64c04d882c004984228873b22000d8808800,
    0x1e63d0be7ebf63d5f27dbfedacb7774db7f79ffd3ec99ba718fb87c760cb1c21d8f4e26c968dd42240b31eb000d8515100fc614000fe444000,
    0x90057df9a1c5caf77f25e1a7f927e71901ff9bea3e3f591af447e5a54d802861d8bfbaddb9a3d8944e28601940c8089080f58200007e822000,
    0xc6a4e57bd8c127bf7be1f490377121199b2fddf56c87497cd2eed6ef0e2c4b943ca695cd9e5ecdc4c01bb04410011000005e7068403c801000,
    0xf8f6cfe65bc37fffff4f756029855c54eda7cc9afb857f85facac18b228c1a8dec6def8fba3137c9a8a30d2820a46498009b4ca0007e880000,
    0x3ab4ce1bfa635e3dfe8d1afdd9a9693354ffff3ff738abfa70e27dbc70a4f7b4227f9b53b2edf4ab200946400028180c004ec200007c4c0000,
    0xcfc45a3dfe4d0eee7fe1e99b136a86653fafe4af7127f6c2f2175a6c88f66568188fbb7572734cc3821f840408448062000ca800003b800000,
    0x285197996efe3cfbba7a6f74959d075bb9ffdd21b084858bf6da6a333a7a51b702e7ff95a869c57790048980000a0104001600000046800000,
    0xc6d67cd828a078f77ec6d4899afb88fd5fe7ffdebbe79682928e9cc9e7fdd50a16b773e4edecc7b880da00480018808028790aa000abc00000,
    0xbcedb9596b6caf777f8d1e2971d7085e95ea797ffe9ba0ff4681b25170434865e92d2cc7c69caf1ff06491e0a080410000c260400056600000,
    0x926f6dc5ffd9de95fe0f8547a429e635bfaf7b7f563f1b9d1e3fc7d982662587f0f7275f599565e428c0184200b2288000ab320000a4600000,
    0xdb723fae6b0dadbebbec8d2debf1d55adafe5f6012fe6a41fbe0b88769fa11fe347955fdca2fc094006ad410008c0000000000400008100000,
    0xe76b5ef795aff7cbd2aae1aa81abb3739bb9bffff3b364d9ef795df65ca939b17ae9ed5271ba77c988a1304020e02400009990000088000000,
    0x8efaf4ebd19f7f7d67fd8907f57e397ab57fc3e3e75f115adff0eacce40c6f25988da31670a3aa014294004040d16000000400000044000000,
    0xf8cfaef6de7e6fefee2eeb978baf9f97bcf5d55f7e37075e580b72ccc8a96dab42cfe14fea6974882212040000c00400002100000020000000,
    0x7f74eb2ffe585f94fdb9bb321c0fed064ddb69a6bf936b05440d9b8906249dfc6c92eb086c4c15200048000000400000000000000000000000,
    0x567fbf5e7efbbb3fca2087896ed268afcffe8bf39b9d8e7bc7844da817172c40ade03e5705ffaaecc8e8dc9288604600889200400080008800,
    0xd9eddb17bfebce33f4044193f541faef1ef7b2f33fff1a9259e1e0609a1d20e4df7c8c72f4f5e6ca90548490c0ad048400d110d00040004000,
    0x37caf6bff7bfd6c6fe0f8b6406cfe5ee87f639d39d6ecf383517c5c48f2a8cc488a06e68e6f7fc07a04b288040286032009200800020002000,
    0xb04be629ccfdf5cfced483c91357c4d46fffabacfafef87f2867825f2485c4b48c64d0ffb0fe4978a0a2008400244090004100180010001000,
    0x2fdaff6fff9f1e95e51240f3399f1f9a729f00afffcb87eef85d328c94195eff306d82edb2befab8888e200a00a80aa0009800800080000000,
    0x2a9fdbffabfef7bb8c09d9e5271be5c027eb8fb3727fe6bd7020001d0fa0bc274b6c7043cadce6ee92c0040140800080000000800000000000,
    0x4bf73aaf57bbdaf7d2855ecdcd519f97b4e9f3f5f8adbdfb8e4f7f448f87fa9e93b7e059c0e354280002202000080020008800000080000000,
    0xbf7bbfdfa0fdeedfc550ae07894efc5008cea70caa968c77872294a8a01314c42a6aa8220736a0c20000000000000000000000000000000000,
    0xd87a57b6f3cd3bff6d26881520ab92feacff17ecf9fdbbf5cb2bccdd915e808e78ce41eca9947385b0ee38e8c0009288008008800000000000,
    0xfefff3b47a7eeffbfe1d33590ebc6dd93aede17b3b5f8eeeef410e40c0e78d4a442e19f99a02fa9ae070202410900000006000200000000000,
    0xfafd79b9f5fff768de04ca5f6f9fd6858373bbbd7faddefb7c510d9aca152261baaa763fe071ea260098080810202000000000000000000000,
    0xeedd7bbbfffff9626bc16066012e6336270b8e8216bff9365a00247c216d123b1040ab008963232a4000400000000000000000000000000000,
    0xb735d7f61bbff3b4f72808e18eb5e11ab6afefedb3b3bb82b72a69308e0ce0c04e0af8b1b8da642888c0000800002000000000000000000000,
    0xf79a2fd557aee77def338ac71e880866870a1509c51c3c407f00608068f8ccb18a128407208000400000000000000000000000000000000000,
    0x7e7dd73d5b7ffeb27e043704e91b6af6ff97c9061a139124fe8440acc22f249bdca04022810442000000000000000000000000000000000000,
    0xf1e8d0cb6f3a55099c2200000801028011000420000012400766c3825d00140201388000000000000000000000000000000000000000000000,
    0xf24efa7c7d96dd12105c2dffc4e69f8eff74fddce7f39cdacd59f78977a417aa28a44064a8ef84046801852584c4bd0af8dcea56c0d8808800,
    0x3f575bf6595b941110aff7ed60c1e7dff3fbe7f1b757671199975eb54a9160744697e3a4210a62740008111111e148eea6b5c8f4c4fe444000,
    0x65b1dfb500731f808d4f5fead9361bfb5affffac5e9f0b4aeefc5664603b221c04feebc24aaa886000a6e1ae86c23c722a657c5e0a7e822000,
    0x7a613138a7c105194488f69bfbefbbdff6fdefee16f551a1eae27e1502857c612d6c24c459b09c2d00ee35a021cd0535a8bdc9b7003c801000,
    0x79ad3ea52f4d7f2448f167b3effd4fb36fff5f2baed6f6c6e6bc9bc97f1a2a0dc9300230f194022420c9d7ea0a9e843f267c34bf607e880000,
    0x75fff5fae7ecf672e2e193f87cffd6fdbb9e7c077de9366aa741026b534c443c40672c5447478c420009c328028d55842ed7fc7c667c4c0000,
    0x86ff36716789aa28856125beac78efb7cbfce7abefbe76c38fbc5024c68b9c638388c331e3a8818c20a9ed94126f41e2966ff64b843b800000,
    0xbede425b69fe6526546ea4cf2f67eff73b32b7fe39a874d790d7d7d0abb640359735808c00229a880040c5a627c22f829806fadc8246800000,
    0x75de77ef7ff2bfb5a45526cfda1fcb1f8bdfdf7efeefb3e8d8c659f043ef698088d707bfc812920800c5232d3796005a9eb4f659c0abc00000,
    0xb4f507f9c73b8a4e30781bbcffee4dbffdd663fefdb7a716be522dedec30a360583435694e08001420198ca5fe1ec95a74dcefd0e056600000,
    0xf7cc1ad589fb0b0152db8dbdafdde7bdfff16d1cc282ae0b6e5d5ff57d9c29e66406930e7682020048a4b76a75a7688830f6ee5978a4600000,
    0x5b550aabfc5cc10642744ae587a7deefeedefffb517f5a4cb913a5ac450069c3c467b9ae401450002069e05b839b83bdaab4e2264808100000,
    0x4b704c01c9475727aca074efcff6f6dfeffffb667fdfb97eb051cbcc128af8986f193e35ba8a110800043db2388e8d56cc2efe5ad088000000,
    0xff9c2e2ffd9f08302fbabf7f2759feb6e4a79ab5693b58fa025810076007172c8583ac442249c8000b3e02f060174660fcca6949c44000000,
    0xd72a68ee204543b3667cd5d766f1ff337e2fdf07763f36a8ae17eb5b05eab242c127a8966d44420000ab76e57f6540ea06a47e540a20000000,
    0xeeaf683bbbeb3ff442ee66a7ebd7c9cfbfe765867ee2369fbccefe8606982002b20e20b2866802000060030193c4550b021265080000000000,
    0x86957a0129f68ade0cffff4b1acf77ffefff6feedfb3d7fdddbdbb4b8e8af90c21090b144ce3ec5002c9944fdd8895eece40d916c080008800,
    0xfdafde55f04d203e7ce59eb7af1de3a7ffc569f7affb16a6b3d2e17375c41a98f02e9f0006d0002158c5918a1bc1eceda464e0ade440004000,
    0xe6f5c9ffd9ed592c18ee7d5ed77bfd5fbeee6dfb5ebe775be29efb88d0fb0bc4c4b40fb02221620080a6b5b4304b4d76a2683c77a220002000,
    0x9bd49af98c170348e09e666b3bfffc3fdfbfcc3af9ff9c7e62d29c16bf090ba02543541e90b0303080c2cbb7b0a2725ca2dcf0361010001000,
    0xf28af6b0b346d89260f7e8b1b4cf6fff7ef3f4fbefffff829659338a9fb5181e268998e81b002894008d2f65920ef48cee24a8fe8080000000,
    0xa3f1ff73d7653627b6c3ff618febafffafffe6fefcb9fa93a89c1b862d4e1de88625ca4942158004806c8a4e028cd1de84bcc6246c00000000,
    0xb7d4f47196a22f4934bb8ff0efba5f4fcffc79fbb7d73774c69f5ffc5682830294b4f7c80c2008020833f3773f6e42ba8c3c113a8080000000,
    0x7f3fbaba9d66f6dfecd9bfdc3eae627738f8f3ef06fff4efec567af6424c01b830ede6848ab800600042cf9065472043ba0600468000000000,
    0xff6a51bd2be5be430abafd6e5a4ec7ff7efefdddfdbfbed9e889b997cba318ba48e5fc14a20888cc0049d531d69faedbb0bae08b8000000000,
    0x7f9d7193ca2454c222fccf22bd2a0fdeedbb67fff257e2e5946ca11f40d1e171ed4b058a4020200008c205fcb2db0e5044dcf0de6000000000,
    0x838bbad6e6f874cca25f675b5937af917d65b87d67b2bfdf7c4dc795b7f428a100050aaa28002212c024b6761eedc0c1aae4e4ac6000000000,
    0xe03a7a53bf37c5580434c4b9f3c39bfffaa377fafee6aca630e58e82675b7166114c8f18c0d0008000a9f4b01b79c267824140081000000000,
    0x2787ef53a36c938b6f3fe9d7e8743fdfbebebcb6ff3fcfddb5deb7bea73a34b8c02c8c1004004204800a10956f3ad9deee0488820000000000,
    0x40e62257665125e66c8f7a6f43fef1b9e677fbdf767bc3ea09119f6737c1403810f01144b848c08040a08acdb942e0e24c4444440000000000,
    0x77014ae8041292b46c19fff79587f7fffffff3dfff39bb31c335467cba710204125cc0942208a020000a369ff0688b18962204000000000000,
    0x3ddfeee3d7bf5e5f3239797677a1b3f53e19d7deba74af070c1b280c109a800502c10094840000000008a282a7100408401000000000000000,
    0xe9c57ead38cddaa8ecdc7b9f175c267acffffefdfbcf96f9ccb6004fc3db7ba96e94498ea00482c8004981fcca439ada60d1a22000d8808800,
    0xb5c1b62b3712d4f300df6fbc9c8bedb7ed71ff9ebfffcff6fc5d7ad74722061042e71887801a00e0149935e40a4e98f4f0f5714000fe444000,
    0xfe2bb3c1bdf6be00d8bf5e376d27ffff6fff5d1bb7eff733e7eb119304e9fa846e9d99e092e0922a002145df16ee1cfa40f11a00007e822000,
    0x77fe6f36f8d1d49e6a2eaf722c8e3fffaa79bf7f4d4ad67e44cc0c65159899b944c1c456806d0048006125ed8b4fa9a1904ce068403c801000,
    0x9336b7bfdf87af2df61ee0ffc4d305ffbbff7fcdafebf6af7a2c0a4a8b931189c00d9865a0e8000c00e9a6e608adaaef3e3b4ca0007e880000,
    0xf05c3f7cf2e9473978bdfdd9aeb3fffff3f67eefeeeaefebc0a0c964f11c85c05f188010c4a78d400433ab18b4a90ea088fee200007c4c0000,
    0xaa6bed7dd9e2cfbdb2b5d9bff67dd3fffeffcf2adf4bcf77ec0df46f11782a023d004ea60873600008a8b33393eb2058b262e800003b800000,
    0x31a295788afdfb7eab5db7fc336e7fbebffb7fcefebd6d8b289078e5f5a8c84d300e0008002048c0004980a6ec4f4a32103600000046800000,
    0x3eb7edbadf22bb77a8d7bf74b766364f3463dedef95dffe938bbc56eb6565c204081418838e40c60004cfd94756f66fda05888a000abc00000,
    0x5a8e1dbfa2ec31f57a4ffbfb86670deddfa482ddfdfefbe6e90418fec4941b73ec181200d002c41408d346821e9e997ee006d0400056600000,
    0xd309c5ac76f42de55a532afd2ff59bedfeffff7bfefdfcb390cf530518a885842914e12888c1a89018808277de531ecc808a500000a4600000,
    0x763dd47e46c81e4ba0b41eb21f37af7baed7ffefc3755b3f60ecdae50039672d058a3e00802290008094337492bedbf5900a00400008100000,
    0xda0289de830cc7cb46bbd73e787577fafe5feffffb7c7b8e0e8323d04004a1855b9048c664ac900000877998f6a7ffe3081894000088000000,
    0xafcf62a3b26b333f60cf7ebeeafddbdfefdaf2a133fbb9ade2fc45c791a40164a9444040c0020040042aafe40e4ba160860800000044000000,
    0xa7446ffebd632a4ab3ffbecffbb7bdbff639defd57e6df7d04a1da9184e7566440400082281410288023b9210b3bf438222100000020000000,
    0xa9d77fbd16f51f2e58fbe7eeff7f7e3bfcdfee6b76dc30a8a7a9a3ca2001b004440110000088b0000018543c3c62060a000000000000000000,
    0xca5378a88a0082fee3ff7dccff7f6e6dbbf75bbfff6efe33ced9f61b80d8dacf4642204c70111a680889c1c904ca1b5eb01200400080008800,
    0xd2fa52c358cbdc75c6751dafdbbefcbffef1eaf3fe7bfcb2a0517654763606028703940414821468709982552ed6d8ba80d100d00040004000,
    0xddfecb87ef06ace0962f76dd97ff7bd2ffeef67fdffc77f3bf4147c000569da15087c0901a6058000210b13621c73a3c88b200800020002000,
    0xfedcce05da3dfe1bda7feabdffff1f65be7b6d7af19efebf1a04a0a3d4dfac58d98e3040408850588011ab710a4db27d004000180010001000,
    0xffb9bfd852f1d4e8c8f4fdbedebfffc7bed8bffff7ffff7a6a3cfeb891a972a3a808042c2a040aa00088618326edbdde289800800080000000,
    0xa3135eeeedcae3f2b6d7f9ffdb7fe6dbe787ffeeed5ef787ffa0142b2415883c7409c4e004348480042b9009aa2054fe200000800000000000,
    0x550ef2b65c855fea9efbdfffdaff9f6ff483f7e472dff66c9a612734a40f7c67946c000988d2000000ab3b059cee704a082000000080000000,
    0xade9935aac77aac2607fffffbf7ef7df5febff258eaaecbb8209dad623408d060c00000000200000007000e8a08c0803800000000000000000,
    0xfbe945c4f3597ea2aed6f9f65edf7ffe7dfe7e46efdefe9dca0aaac8880c880ee87092a0185e800000c1b2a3acae22cf808008800000000000,
    0x85c02418148c919802fa7edaf6e66f67f2034bbcf3fbbf7ef0774230ddc2085d2878208c0094246400a2a2c4c0b1d950802000200000000000,
    0xad8ad4f2d6cb261edadd7fedff7fbffedddabbdfe5bdf9d97e538a202409e5a422200080c09248182001a26258484860200080000000000000,
    0xfa5067c4f1d7fe4a4bf56379bb0febfbed9c79dd63ae6f3a795490c15130001a400000004050202000218c45a0580008500000000000000000,
    0xc3b3c246701bbbd1c2affffffbfb7df9bfcffff23ba07f97ee1e3320b1032c9c102020000080220420c3016360388804000000000000000000,
    0xeda63d36e1cee7f69e987ffeefe3ff7fbf16e5e6895f29cf6e2880509920c40000448000000000800048140c0210c840000000000000000000,
    0x2e755d069552b8fc7effbffe9fbf7efd4df9fb3fcd5f8cb4b93441c11341d8488080208200a00088008a082210000000000000000000000000,
    0x6e6ec4145dfbedb437cfe9d662ed44a5be2228010210a1026030458e82080000000000000000000000420c0000000000000000000000000000,
    0xedd87be7afeffbffca7ef9ffdaaf75efba2deefeeadebfaf48db2549d2e420c590d6e0bc384860882078c8f9ca2c00f8005ffa56c0d8808800,
    0x18a5f5a756e5d7f7e0fafdefa6ffbdf9aa37efdf7efdb7dfd8cc0f6b90c0268770507f442031402c449109e010c0c1d410ffc8f4c4fe444000,
    0xb8ed9fffeafffef6e8fb2bbffeffe2f183dff3fabe7e7fc268b7f1605df1092c08ca09a400e2c40082ad6cb01872a8288047f45e0a7e822000,
    0xe2f535ff7f651ff8a2fff89fcfff3fd8b66bbff9fbdbfe2feae6495f29b5061c10b0404a4169516010d3800d194b8908003debb7003c801000,
    0xbaaf49aaaab77d9fdc7e9eb7cbbb2f39bab355ff7f7ffeae081bb001748d95282005934828d7c04804c7e79d0031b4a000de2cbf607e880000,
    0xf6ff3eff47ffb6f9cabedbf6aeae79a49ce2effffdffffee881f3e55edd0d64e00890e0023e081140499cc0d21800c00005ffe7c667c4c0000,
    0xe65240db8ffff5fdbe6ddfbcdeafbdb7ed7df6ffff7d77379c9e755400ca7c00000c08e20b7288a420ac6496d5ec0c08006e764b843b800000,
    0x990f877a7b7faf5efa78abdc77fbbbd74afa3bbefb77eff460fb32847baed1160058028c0b8310000040c52348afc204004668dc8246800000,
    0xde9f2dfffeff8ed77af39a1dafd2ff6f2ef61defedebffeff8c5acd9acfd408080cfbea8b090aac0886777a1c019c0a000fee659c0abc00000,
    0x50fefb7a0c9ff7024afeffffd7efbff7deee2ffdebfffaeee8db7000344d0cec80ec25d054750010000fbcc8d442000020d6ffd0e056600000,
    0x3084e7774506e97368f77deffedd3d7fbff76eff7befffeffa0b71b1c09b760218226321ac4a800020a53774a280428000e67e5978a4600000,
    0xecf320f74ef5fa62a4ad9e0bbffdb6afba3b9acf373efe1c6a8445ac479032d0a0306608e0009460107ad34aa888c8400004ea264808100000,
    0xaa8b985dbefdf9b43abcbef2acffbbddfbd5f637fffffb733012037d5b5614008cc0e2a0a8a6408000233d929a088080402efe5ad088000000,
    0xac1793551bdf9a059dffb3bcd9ffbb3f8cdeefffffd7ffcda08802ec2470b1c404920b812500400000ca80cb0908380000ccb6949c44000000,
    0x7622ab65dfe4bcd7b87bda8557dfffefeaf77dfdcf775fffe88522e8096244820082ac14c0144000000f23fcc611820000a67e540a20000000,
    0xfa911fdb3bf5ffb7eefbffe3d77b389f7e7dc7afefabd22268698280013a400000000005004110000005c204c8088400001e65080000000000,
    0x98d6bf34eefa8dfeb8f355efdfcddece7cfff77f9fedfffeecaf3fa628c100d6b82aa1d2080cc444884e301baae0023820e0d916c080008800,
    0x79f2fe6722f0fee2c8d1d8eff79dfb7ebcfef6b5fefceeefacdf85cc005314d40438825154f510a00021d29d152614810066e4ade440004000,
    0xeacef44cfbf77ddee97bdcff78963fff4ebfeffebe7fef7be22a40a1c84a58a0a8040d5d301a02824008dd562c5900a8006c6e77a220002000,
    0xa87f9734c5dceae660c1f07efff0eaf87aff6eeffbff76fe98a72562c9c800c080186c7900845040901484682b801018001cf0361010001000,
    0xfcc3cc859aeeea19ecbbf4bff7fffbbc72fff7b7bdff7adfc61fd321d0a8c4b04a9630474208a03a0823d8b37284021800bd02fe8080000000,
    0xaa719b5fe956eb1baab5ebc5efdddaaff6cffffaefffe1efe44d04710c70444548b0b0482c144c50048c7f6f240000000087d6246c00000000,
    0x66f8e1faf6aeefec521fdfff5f77b9fcaeefbdbef7fd5abfa8a589448dab0a5780820d2801132880004f50818080200000af093a8080000000,
    0x5c77f1dbe9576eee6c4e166be6bc7fe9335effd9feee670f28565459042a0034002160020410000600e4944084280010002600468000000000,
    0xdf289cfce98dcdbb8ccae0dedbeff8fde6b7cfff7ef7e3ecf80a915eb436149a8c08c0a992ca1880806062cebc800220009af48b8000000000,
    0xaf96fcbffe9e6e1ea4a6ffbcfe97fbfef2dfef57fee36efef00968c6453c40144005c08031308054c4250a06018404300074e0de6000000000,
    0x2c0b1928ed7fcf5fe8cfcb5effededdef8fffd7fceff9fff60d46253db427848d292842e00800010001021f14020002000f074ac6000000000,
    0x6cfb9e06fdeffbfefa75dfb6dfe3effa487f3cfbdaf64a9ea8c91f405140e090008044080000a0200031e0205c404000004100081000000000,
    0xf080209299f8c3fbe22fc9fc9bdfe8e58effeffdfffbfb6fa0a5493cf38020208a06090020006482088aaa4b10800000808088820000000000,
    0x16dd72ebe774676834fecfefbe7f63eda26e9fefefffe5fa08ab20222440004000880040240000040006003804000000000444440000000000,
    0xe2b9b48cfe6cffdd7afaafeb7fef3febd9fb7ff7ff4fd470a024156303020282a0208814008000800003c91140008000006004000000000000,
    0x7b13755bb90e8de8ecc758daaafadebcfe1fff9e0f2c60a3220c180c1000000000000001000000000000000000000000001000000000000000,
    0xba4ba9b9aad9d9dbb8bfedffb0ed673bf8d4eddffc6ecefc845ea6d0e4f3e2c58a2231a6a40024c6aa146878c85c0062a8dba22000d8808800,
    0xa43e93fdce40947cc0dc995b55feffeec6ffeefffebffffed4dc090df01948955c7c00441806008054d1c09020c9428120f5614000fe444000,
    0xcecaabcec726ba76b897d3fdbf6d7ee9786ffbfffddfdffe78ebf81a807a3922806f9503104c242028164ea1803e009800f88200007e822000,
    0xf3f25efca2a47fd5defa5effef41fd7ee7ff5e7ebc7dfcfb2806d71dc0492541100d131000e128004029806600e08020008cd068403c801000,
    0xe8dd5385426474fef4279a7d8effedfff6fef9ff2fffffff883740ba62b98c8ce09901400a109808208da2cc403dac1000394ca0007e880000,
    0xa0929b9e36bbb6f7f47ada3bd9e1fbbeb6ef7effb7fafefe486c6d7004f72540082750000008003044d0cc914829000404dce200007c4c0000,
    0xfea068fcecb2ff7d5aeafffbfcfe46dfd6bdff3dfeedcffbc8230d0220734548008a072680206a220085203e00300ea2002fa800003b800000,
    0x52fb85ffacfaefcefaf4dedfceebb44a665fefbeee7baabec0c8021c0000823400cd000000500a000001b14000080104009400000046800000,
    0xfbe1bf8df4c7c0bffa88ec9dfffee6dfe3ddfde4aefffefeb03cf0aa18c18698084fd8ca0808240002182042a0061a2000da92a000abc00000,
    0xf165358be53a1934305b10ad4c7ffaffb83fffffdffefff2f0ccb70060cdad14000110d00c0618046014d150005640000094c0400056600000,
    0x9a2e27fd5c0e59169c4fef2ff32dedfffdfffcfdcd5dfedce01a1208a08bf82060fb88002282110828a746802092500020a9320000a4600000,
    0x6e13d4448ceaa452bf9f9fffa2b8fffee8feff9a2a7cfafe88b0c4801018a0401084caa0007020004030544000280000400200400008100000,
    0xa8ebe807fffc31f3fca0381cbb47fed9febdfeea78fffffbb80a34204081b0404889044408109000005b920400809000009890000088000000,
    0xea07f89fe98b8aaf64cf67fbb9ffa2ffdaffb6f166feeffda40401400009110404008a4800000400002804000000c100004800000044000000,
    0xa6a463b555ceb3ece96ef3eeeffedabed8fffffbf8effeeea0a5030000300000002930028000000000b220000890040000a000000020000000,
    0xe9fd55287c7d272a9a70ccaa2f67de2c7de7aea5ac6a4d88100010000000400000210000004000000000000000000000000000000000000000,
    0xfeb79bb8fccfe84ee89b87cdfccded75aeede6def5fffffce03b220aa0224a842020042222100200422618d08052c002a00080400080008800,
    0xd0e45eefe4965e9be5af98b3ecd6c22a6465eefceefefef5f01a102100d2d00550d1a084401a00851044c000d491d48400d210d00040004000,
    0x3a89a8269a5440bff2148ad356fef7fb529febf6efffdefaa8c8204980c02a8a62d0aa04a00842000aa808000202600200f000800020002000,
    0x6e01537a18346ef7b0c149b6aaf232f9fa431aba76fffcf8881c00d110d80002209e30400000000410f4009540a0001000c300180010001000,
    0x7aaf359d4e356ebe60a4bfb1ac9d9f1bf4dcf6fffcffbfbeb8b204b00ef308988098402a02902a88209c00a60006202000a000800080000000,
    0xaa757f9aa5d8631dd2095dd3795a5e16cedff6dff8edb6cfe04004a00406406000a844114420000140840010040000a4000000800000000000,
    0xc8a20d34de67c6db78af6d7d357f78fd5dfeebff7d7fda2f8080280020120a0020608080002008800004008080340020000000000080000000,
    0x9a9b7645a5497997a05325a5ebafb6b5acd2ae6f291a0c47000000000000000000000000000000000000000000000000000000000000000000,
    0xde61ceb93ebb9c8bcaffdfefcae665e7ca56e6fedacbfefef080207288cac202822288a8084c4200020a080800888800000800800000000000,
    0x56cbc0baacbf5fccf6b8a0b3a2fe548cfdf1f3ace06760c4f000403080400004084c480c0494000400d4d0b000800040000000200000000000,
    0x2abfb732f8af183c6e3c7f75b86bd56c7f31ffe7fb30eeece000d0900240400000404010421808400800080000200000000000000000000000,
    0xfb4a3ae4e97fb66c3e41d9c87848a0367242a810c060c948d00000000000000000400000000000000000400040000000000000000000000000,
    0xfae8ef0dfec83e5af6f2f385a5cbc8bebefef3d3943e1838000200020020e00000000002800800000000028080002000000000000000000000,
    0x9e0fab2f7fa16da36fae638b69f20ba42c0200cc00c00400000000000000000000000000000000000000000000000000000000000000000000,
    0xefb63663579bfc83df3e627a02280dbfac10302801000000000000000000000000000000000000000000000000000000000000000000000000,
    0x357760cd8d801ce1cdc610c00e2041241200000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xae78aa5a6dddd4c0027b81f698b5bf8400f3d6d23c61522a802ddffbf7ae8fcbffd2eef7ab4bf2feece3e4bee2e311e2e84eea56c0d8808800,
    0xf6f7ff077d7d1c5a61b5e959787034e270d1c14530e540240024b7fd47fccfe5bfff5f93ad8b07f3e6eb2cfea1c190f286b5c8f4c4fe444000,
    0xbd5fb6f435d43c55893a048052ac970e473101b20e2e928800cbfadff4bff6fb7be2fe36bfbafc5bae7fb960b4ebb0fa0a1f645e0a7e822000,
    0xd33f8ab279c32c2820eb7aff0fc184c87baf484920c8b0d80003ddafaf3faf9c79fee3a3563fa77ee3becfefa7460db488fee9b7003c801000,
    0x8f7cc9882659ab0a88aa21aee97ab5898ccf65ecd5e5e8f000a1ed776fbdbeeb2edffa6da47f32866ff7daacaa4c281eee5e3cbf607e880000,
    0x6605218e27b2a1ba036ba7a77ada74185a7692df2bdcc61000c33baf8befee7e7e727ce1c527afba6fb9f56925e96c942e5ffc7c667c4c0000,
    0xf7ef668385ffa2338951d37309a0a800e8bf68f984ba28c80835d77beedbeb37debb8622be1d9ce3d6fecc490a43e7338e6c7e4b843b800000,
    0xdceffbfca3e26b7ae0c53e8ab762abe360ade3de5c2a028000be0bb4ffd7c6497bdcff07717e8c5022b6eefca1cc539420f7eadc8246800000,
    0xd78120f3eff8f57181891ff0fc069399b428814a80b0d00020fa17cf6aefffff1dcbdec3ef8faadf98e6a65ffec7cac8d0fff659c0abc00000,
    0xfedbdebde0bf2ee28ff3ab632247b6e943327029683c900060ba2fb9f3dfcff6dfd47c13f1c3e9d6657c7ef5b15ff8ccc8dfffd0e056600000,
    0x7a65f6fd5325564a1c9053e9c94309da88afe29064a4c8a2806c5b6d6bed49bfbefffea313affdcd316c7e6c1b272c523cfaee5978a4600000,
    0xd288cbee0416db0b00fba1bf8c6372cd182f60899330e94020f6a8fffba65f6dfa62fff75e3c9f38fd2fdfa90e3ede94387eea264808100000,
    0xa7dddc55bc079d82e858ebb7955d5209a05480825966000200bd76ef7befb7db57fefffab88b7d8af89afbd7fe4c7db2c0b7fe5ad088000000,
    0x6e4bc62f6474a8a3f0f171123e1284ee01c690d51296580c00dacb2f6db1ebfff7f3fd6b8987ff9f5e5beba55e6c04d616ec86949c44000000,
    0xf43cde2b56d3671a41fd2baf3e483bebe8450f883091628000e7ed7de7f3fdce76ae7d1cf606fd7fceae577efbdd3d28daa47e540a20000000,
    0xe9e04920acec29a22989feeeec24ad220bf238da9a56460000dfe7a9fb93fe0b537ef46793145c03aa5b64eb9d71182a2a1865080000000000,
    0x24b8897a92fcbfa9a7c9f92fb8615f399301b7e04088901c20f5d96e07cedbbfafde997e9bd9975fe8ebf9e2f36315ced4e25996c080008800,
    0x8cc64c5e70d2ee72d02deac306dfdd6196f68e57f284043080eaba9737f1bef7eeb169fb3f5b6e6fe026d852bac98eee84f6e0ade440004000,
    0x5a7e237d953708c11a66f0430e17d01e68603ebc0e0c884cc0df7f8ea7f3ddffeee1347ebddf6c9a67fc2f6483ce3972a8366c77a220002000,
    0x2b72625613056814b851a253ea604acb4416a805a8bd0018e0eb52558ffd4e7f5e7e92bfff4fe83f7a9be6f5dcebaa7afa2c70761010001000,
    0xe9bcdb1cbc9ea79db28c5aaa4b8ac18c81d09e418979a0a000f6ffa7774744ff77def8fffe0febef7ef3f6f88c8cf17d269e287e8080000000,
    0xa6f26abceef61e3e92727917efd7f44301171cc2c9510000007dbefabfd2b5dfe6b3fe6ff583d0deeeef92be766814deacdf46246c00000000,
    0x97151fbe89d91810210403dddceac59501500090e62a808088be9cecfeaf7febda6bf27bf8cf260bde56b66f82cf4c3ecea7113a8080000000,
    0x49e58bae9b79f11480dc62c0e4f3369412dca82d2250007000feff582e7afe3be73abd740ec2ecb36e42bafda6ff048d8a0680468000000000,
    0x641d3e874302a66bea0340b8aa8dc69acdc4a03aa8f020a0c0b753365a7fa75bf6bff8dc9095ecdfe6dadbb2dacfd0dd909ae88b8000000000,
    0xd97b9f999f64de0067eef463d0c5485050ad383878d8480000ebff0a9f7bbfefe7d8fafff994fbd3e06d64d7be9cf8d944c4f0de6000000000,
    0xe79396a872cdd41114a964543e058147281dc4808cca608200bbff6f0fb39fdf9ddf77dbff05fbc9ebe66fae7eada8f42271e4ac6000000000,
    0x9f415891200548c8818c2c7a2717a4585ee94808b940901000a1594edfd6efff7a5b6b117f1e5a3b7675d318f2d8daecf05108081000000000,
    0xeec8d1cf9db31a662d49609c82082000c4358ab620008008801fbd17f70ffbdffee6bf9f7fa7acebfa9815ef7e83c99f2ca018820000000000,
    0xce7ac945ca308dbe098a77de3c71c256602cd407c484000c00fb06ff7ad7edd1ff596e9f77246181fd4d7a74fe5005c2ec0444440000000000,
    0x96b5bcdd6919a1e62adf8d9bbec88041038118002a08000820dffbfffd475777f7cae7ffdeddc50f0e7e36ffa43daf18322004000000000000,
    0xa5170433702090a6918db25cbcdf04095e351b127a00000000dd7ffc7bcfff6582614fea9282280803bc680884888002400000000000000000,
    0xdea2e469b8ee9a1644d3abeae5b9669840ffb09a088ce87880effff6353dded8c1e7ff555fdee3eee2e38236e6cbfe98d059b22000d8808800,
    0x9994d05650c3f000d404826576a282b142e6cef434b6c078e047eafdd73fffbff6b977b61efde693dc5661bc0a908af4d4fff14000fe444000,
    0xb46080962817bb2456a1c228aa63364814b1870fc0ae028808fcbe73e0d7cfbefbf7b6be2ffeefbbeae2f36e26ee1b5b62ab5a00007e822000,
    0x9d2cc873710390c9a46961287b9ed0f41034bd44c0ee125a007b4775f4eb8ffbbedafbe51a03fb3dc95ea9abf47ffca5605e9028403c801000,
    0x5e1fb6038f599e689e2eabb519b7309aa10be13b4078741080fee893c9d2f5bdeefbd86f43efe77b3eff9c24ea7af9ef4c39cca0007e880000,
    0xb79746d24d9ea5d2fa95a04d2004ce768099c800c004400400fdf89a9fe33bfffffbff69e3e7df3e053efb5bfeffcee1043e4200007c4c0000,
    0x7ba67ed140c370a3c22b8aa699c8827248032b63a2a620ce80b7dbafff7ec4fef2bdf402fa49f7a3fe62ccc9f25f51fcea272000003b800000,
    0x186860380140cadb72728038d6a8131e2a38e0c200deec08003fef7aeff4efb2c947feb668ffafe622356c1fe0b47fb6000420000046800000,
    0xfad25edb7e048136cc024a82413529b5a60d04081089f84088ffcfe5fdfb7cdc7edbf7f4948d7bdfc86e535ef3dda2d9d0d390a000abc00000,
    0x9f4fe8cefc17c61a0c559c8054a1928a2607a32c70c221c4a867f7bb1febda7bfffe61f6aad72bbef87cd480aefee8feb0c0d0400056600000,
    0xcf25612d50a62ec62a78ff8078a2191a28c2340038b47820083e8f47dd4d97fdfef5da3dc73c76aeecf6137b0ce7fee800e3100000a4600000,
    0xef9f6bd05c4d990f11920ecc98b8c3aa020f3c60a0202c4000289be76bccef7bafd5efacd21dffeda46c560a529fcce3046040400008100000,
    0x390db7ac80784fae441ab8fca0b3c0b7ca224022206860aa00def7f37df5d7ebfacbf5fdfd57faba284ce971b2c7ffc4888984000088000000,
    0xe1a667642246a7bd479600040844b2732c5e6a4c801ec00000fddb7ff7fbbbfe67ffbd35a3f9d590ddcc25e4acfe7844d60000000044000000,
    0xd4995c42641c040a30a8427202e252c800543002028180a280ffddd3fbf57df7faffff7db5e477323ec179523def5e10942180000020000000,
    0x27919430a617bf004080f4b7509c7c21202904000036440000d2fea6ff7d3fafdfff84a3ae6ae5a922b8c42d1603da04000000000000000000,
    0xfd333909f19d3b7b8e80b875a8bc28a828c0d6f892c880a800f8eeee7cffaf6edffb7ffbdbe7fe7fac8f9b4c545a3b5e808080400080008800,
    0x735ac376de2251e96852762450054692428454d62496180400edde7eff96fef5f6c1fdfb6ef7fabbb8d57c52fa71dafaa44000d00040004000,
    0x3486cb6723675f5c34d76415fc90d62e2028402908212004006ef4fb537f7fdbefb3beffc7ff5e7feaf23dec14f6887e80d800800020002000,
    0xa71cf7670e95191a16650c49cc504014581110cbd041c0080036ecfdbefff66faa7f55d7f6ada8fdb05a203f30dcc41e809800180010001000,
    0xc69ba2454e8a930ad2ac08cd8c991094da3c4000a00a802800bdbfbff8fefdb7be5bbefeff2f777ebaaec9fba4bd917f68b000800080000000,
    0x87b3ab14481d757f806d20a813213f87e8f544c740c944c04056f6fc7b6ea7d9bc5276a54febf2ee212338802c4eba2e604000800000000000,
    0xfb4ccdc87101b20ed382370a900240cb904522828220003080aeeffffa775fb9ddfb7ffd8ecdf3bfc83f22682a99b24a200000800080000000,
    0x8f2c91a928696e0c361b1000619958aa40c0000600d0004000ebbdffff5c7b7fef2eefb5283ded9d0b05a65a022e0849000000000000000000,
    0x4e1f8fd4016864f2260b97664808445a8280d8b2aaa8000880c274e7efff7bfff767f3feb6a3e6f9e0fcd07ee04b82db808088000000000000,
    0xef5b56c11e686b44ca4c7e60c8fccbb49040000c6048286000b75f7fdeefefe3f6d9f3b953b3f914fcd2d2987a946cd4e02000200000000000,
    0xffb860b5649c7989a09029d940a3640ce04810a0020820b200fd36edde7efe7dfe1de2f1f3fddd3dfab6aca1e2f178e0900000000000000000,
    0xd203302020f2bc4ab20141431607083608d020802050104000f7ff1abe76ebcefcc4eb0cc3c78d3b9802204424526802a00000000000000000,
    0x8fa6177093fa4df5ae98cc00c0a66c19c02028ac88c4880040fff0f23c3dfbbf3ffd377994b339d9e8a9d8b85809ca04080000000000000000,
    0x6f070022a61891d04a71383e40b651c700000c408040040000ceeefdee5cf5effed3e1636292a5810fcaa2400a480c40000000000000000000,
    0x52685f075f058a472c43090c03e408c0200000082880002080ef7fffdf7efff9ed3caa59a488370fde20080d62200000000000000000000000,
    0xb6a08200cd8040c6011b0a9050063c50000000000000000000f1cd8966a555a38a20200200000002034c000010410000000000000000000000,
    0xeefcaefba2f3afa2a2e2802b85f0983002b4ce0e340b387c00fbeeeceafeffe25c6ccefeeece9febd8f8898e61d88a48207efa56c0d8808800,
    0xec81dbcea9cd3add90349411d7500682c4e1c8000061a06270fdfdba7fbdffdedcafe7bfeff4f7f6dedbfd58c308c10000adc8f4c4fe444000,
    0x6e6c247c7cfdf8ff63bd52678c400002e81070c502e4238680763f7789ee67b38bdbf7ff7aff3fdafc77960832ec4a28807cec5e0a7e822000,
    0x20f409cc31e4b1420569cc2206a46800c0d1145c2048207800df6dddf47ef7be6e3f9edbbf3bb1f440fb518a7023e06900adeb97003c801000,
    0xf0d84e5b55ae5e4de9320dc95a2d501e4027c0d0847baa1c405bab9bf65ecf9b6af67ef77e7abffefcdf59048a08ca20003ce43f607e880000,
    0x6ba7edecdffe65ec0f5f367bae92432048ac0284875901040596b98a8a37711badbdffdeffedffec0578f04498880214017ee7c667c4c0000,
    0xeb78ad233c37a303ec64b350404110f000a0a68a28a6a01080febf9fbabdcfbf847d77fff56dd70f68ffcc2390b20608003ee64b843b800000,
    0xfa3eb3226daffe0a00459a9de1788164000c8001403deb40004aa466b5efbffaec76af3bab5ffaee227e160f200c810000bea8dc8246800000,
    0xac5952b8eff0f5b1d63324f9a3c206484888ac4e220b46280bbbd9fcabfbf69f6f57eeffeefe2fb58bbcde852894020807f6419c0abc00000,
    0x7aafb968c1c99b36aae200178292ac2400d03811d004900c60fdff4ef7dffad7f4ee9db9f8ffeccef8d7f8cafc42800020976fd0e056600000,
    0x2faaafbff3ebefa738745f03800030904ac0fa9d0080027000bd7f6ffef7deefff6b89ff6bfddbeb9efbfad18880000000fe7e5978a4600000,
    0xf7905ab792b7909468007c5a846851508048800c00b4c210006dffbfe8ffaefec83ed8fffe1e7fb76c4cba1070100040005eea664808100000,
    0x372229ef142f49e158241eecb8ea1800006686320a00b420c0edfecddd9d36eb129df6ffff97fffa7acbbbd2a8022080003e7e5ad088000000,
    0xa36cfe89e71978e02414c873d812104c0044d2323022088400e7ff252fe79fff08ffcfffdcfddff50910e66681800000009ef6d49c44000000,
    0x80dbff9fbbefa5a8306aace730025000804dbc400012142000fbb8167ff5b2affaff8dffc7fb7ede72e3e2c44822800000067e540a20000000,
    0xee454f8bc11fbf00d062f0e254a0a000006864a208ba000000511ec13bd4ded3dc6767bbeb09bb3b7058b81000290400006c65080000000000,
    0x98a3894adfb9d018c871972b63e28a24e2a3cc80c080d04280d4b858ef71d9ffe0feff7fcecfdffae471e6868022c0a82076c996c080008800,
    0xea23438fcef6fafec0b4440e04380c94005a40fc0448cc10008c9defe39ccafaaebebeb7f6ebceffe8944e350100148110deecade440004000,
    0xf04f4acaa3c29079eacad928202a200c80a2a812a082108880be3dff437dffefecefffdff67b5f7e6a383cf10ec200a800f4ee77a220002000,
    0x1ab45ea4aea73cd2680e8bb09b140020008042f00210400420e05afbfee1eefbeaff7feffbffe43dc892016e51041010005ef0361010001000,
    0xfc09901cff78333ae001f01e7081a08a40999036b0008408c0080efeef2c3aeadaf7ffbfbdef53ef004d16ed3438001000ac8a7e8080000000,
    0xa6809998a8fbf698a4d5be9187da08c840e1032822c2086040a913bdcef9fe3f90eebefeffffb9ffe4287682850000000046d6646c00000000,
    0x8e6e9c78670c6ed52620b31060d20a000212008920a2828808f3fdfe6f6b41f885fbbffdfefd472cc2ab662900b40080006a113a8080000000,
    0x4f3ee75263f729e6c02c80400480002000025788120000400ddf55e7e9c2ff76e7ffffbaef50fde3056084e00000000005600468000000000,
    0xce0eaa3f6cfdd27efa8a891195fc74022000ba008082022008eecfbee306ffbabad7dffff6fff4ed88a2ecbefa08000000e5eccb8000000000,
    0xf8a271d15a82ff66203ef68450044c9030105248000000442015d21e7e8f38fc74eefff6fe637fd2ecb24416a1040060009c70de6000000000,
    0x96220044aa2f8f78acca2a20a6888a8800ccbc244c8020a000ebca7e7c274f59a6fff97fef36fbfc3886e9aca050000000a864ec6000000000,
    0x4c5378fd7afe2c58481828180420c0e08080c060c060000000337bfeffd29a98e83adc7edbc36aa2ec48606228000000004908081000000000,
    0x6c1d45d46cb9b304d8b0ca8b2402a22a808b28840048c80080e29cfb7af349cf00fdfd9f7ffbf3df6880789090220000801b88820000000000,
    0x72ad35dc5c50c1e1000463c2090408440000644504804004407e927d3ee0ab7e8ade9eefeef5e9fa2420088000000000000444440000000000,
    0x3ea4b2a25ade522d40266d6d82200028000700088008208820b2b3d93ffe75fef4fdbbf7fe4f5ffc2a008a2000000000008804000000000000,
    0x8e73c7309fa0a881925e020800000000001704024000000000e5e5f47cac2eac70572b1c38aaa0042a01100000000000000000000000000000,
    0x9a57fbc4cee4ecfe8cba28d1102ca9526a2d8850a21020084060eca7cbedc6f6fee4eedf9dfedefec8c522c280f460e00859b2a000d8808800,
    0xe6f76ae5109783f6388403c0143aa02290be614080311100808940f302ef4fe630efe6ffdeaffdf6e49809702094401100f5614000fe444000,
    0x363602dc78af9efb30b305b3403f98250276484040121006003d30000c6d27fde87ee67fedefdfff0835223000a4a8a000f5b820007e822000,
    0xa82932eee81a68fda818905510420286f04ac267400918c8603b11e0d2e17c616c7d7e37ac9f9fdf004b58c010000060006ed068403c801000,
    0xf1dbf2eaa255db9c08e2490186580910809020a880248060a8fbb8fa12ebb53f22bff7fe8bf7fcbfa8f31b2600aaae04006d0ca0007e880000,
    0xca90a3de6854f1fd828c160400948a0cc0084ad400604000c01fb73afeedfafb30e7fc9fa6fffefde031268040290100046fe200007c4c0000,
    0x5f92fcfaeab21cbb58e5a88000465442a02b28228040604000fdee7f19bd49ecdcbddafcfbffcefdc879222200b82040002eb000003b800000,
    0x46eaa0ae4ef36e2308400a400162080005941420010000000deecfeaa5fdcfff833efffde7fbcba80620000002c2000003680000046800000,
    0x6477eb743f75d4ed60b7848486a47904802eb0885008080000b7f69deaff1dd7f4dfedd4adfffeeef0dbf02080c47020804b822000abc00000,
    0x6a0411a6aa77ba7eea4012a00c03403020f80e940802002080a06f7df6febfefe047fefafeeebcfaf4d0a5800010a5100094d0000056600000,
    0x1e702afea48c6eedf84000b8620221005880800a18b2900800bcee7bedfbfbdfce79db14fd4dfefcd0e9220020e5080000e5620000a4600000,
    0x926c0e0a496c0b2ac0119c1000201bf0001111508008680000aa3f847016beee6aff3faceafdfafc8a00404000280140402000000008100000,
    0x38bb79f178b244b86035048a8005a0a820028006801b400a2027ff79f935d8f178ad7fe576fffeebb08324000080b000001990000088000000,
    0x4058e9a0985feb66089404800004c0444020108408a0840000773fe38a6f37a9b6ee5ef3c2ffeef4a800000040848400000400000044000000,
    0xd2430bfd8488ccccf249a32028a0008808008020000300a880dc94ca70fffaee82efbfeb7ab6bfce8092820000200000002380000020000000,
    0xac4160206419e9109002080000040000001400000000200000547e8866bfd70b7efe3daf6e7003080000000000000000000000000000000000,
    0xea205c63a43ebacdc003040894c1200c068288628ac0004a00ceec2dece3fd578cfdfecdfefffeeee08000188840084008e000c00080008800,
    0x50ecf93ce09b28d50464008180d584d0401890944080000020f3e2cce88990bc88fdeeedeef6fefdf005901504010085108110500040004000,
    0x2ee6bd8ab3c5a19e38780051026082c8505210481026000000d6125918bf7bfeb0ddbdfeb6effceaea0080908050802000c280000020002000,
    0xe9e0a9d0f821d01840404098200060102004400c6004000000f5d6b5d07ccefbf87c9ff56eff745ca840004040180010009000180010001000,
    0x99ace28d300ccade5813880080b802d022c800080008200800b4befebbbcf9ffbaafebffaebffbfe448a001000020000009200800080000000,
    0xa0e0917058b170a4a0da400c8808400048460081448040504098e6dc8295f0bf625f567fabfeb6dde001042104000000400100000000000000,
    0xdac86f40884740657004000220200000000000290882000000fecfffdaefeaee13effbed5cf9caab8408008000200020000000800080000000,
    0x4886f421a40f4c20801000400000000000000000000000440062a7dbfe7a91f3be82b55c883e08470000000000000000000000000000000000,
    0x82e7ce479e9bc8fcc80000342800121000208090c080000000f29bc6ecf2f4fafaec60d6d0cffef6d028088008000800008000000000000000,
    0x60f97e7606f044805080204024000040004000204054508400de5efffcf2e422eafedbf658c6e0ecf010001040000020000000000000000000,
    0x28bac9a85e0c6230c08a5000000000402882200000a8600800fd79fdfcab7bfce82b5be57f4cccf46000800000000000000000000000000000,
    0x9e4b160e12014044800000400040204000101010004000500002bc1a1c4a465872e8eb012000e840c800004000000000000000000000000000,
    0x23bdaba4a128288808802042400260800000808808a0202020ac9f9f2e7aeeeb7eeafc70fbaa14301000000000000000000000000000000000,
    0xc4444942842000000000000000440404004c00044044000000ee562f964e3680466830845440400a0000000000000000000000000000000000,
    0xb71d266258220604000000800000002000200000008080a0807f073fbbab032927412a22030010200000000000000000000000000000000000,
    0x401101004000000000000000000000000000000000000000001c70202514040505000400000000000000000000000000000000000000000000,
    0x406e26e5e848ac9ca83aa6f8544a78caca7e2405084e223c40df8abca9a827e8ecdaea52e8c8ea88003cefffdeff928ecac7ea76c0d8808800,
    0x10c9a48a0080f1e4c81991d5c099c0018d9994838044085040eae5aff6fafe70c5ff7b89109be010003fc7ffe7f5ecfe44eed8f444fe444000,
    0xacdab2b1ca685890c0323726343e060750a2b849d01036b000fff2ec73aff12eaab3a2a6c42f200080dfdfffd7ea32fe226c647e0a7e822000,
    0xa0db213120528640600044020044517100d4101030e4da18403f4d3a9b5d6172e0ffe5f1406ec20040ef9a272ffe9a66293feb17803c801000,
    0xa0542199a8b691a8a05e528c9bcb85ce06a656a608188c2880767fb4cf1cdd9a8ddbb92e1052a00a80f37effee7f349a7a3fec7f607e880000,
    0x217a0250148344488030a86c20009800002ae39744aa60de403bf266775dfccba12f504920a0004000f3bfffeffffefd4cbefe7e667c4c0000,
    0x8078d409425a923a803006334a044e064b18de8a0e202a8080fb9fdfa2fea0be747fea13e0198a08007fb76fcc7b762b84fae61b843b800000,
    0xa0decb1a00de0820008ed6ca90fd4ad6b87ceb4a525b280000ec159c548902c7087eea8a01bea844007efd7fab752c92200e2a9c0246800000,
    0x40fe9864c89350c000af74f7b58fa6f4f09d55791a5d484040bf9cdf90be4989ece6ff80a200c26020f73eedffeffad8dadc6469c0abc00000,
    0xa4bef24702241080102f16139020c98800af916e92e47040509f7fd8f567db48c85ae6c6f810900000e91ff9f2fffdfaf4dee6f0e056600000,
    0x80b83ab40030082ac032be2a335e9e3ae02aea84b88b820000e5edbb67750e7734407fa6b8a6e800008f9eff63f9fd5ce07cfe5878a4600000,
    0x1a208101050788080582ae2ba429b268400f8ef00015880402c7acf9e2cf2e4c879792c09188040003fffff1b1a7ba6e816fae6c808100000,
    0x284f0c4c36c920a0a002481d04048e1213e4482c4aa400a0a07b7ce1a51f0aec2acef961ae58000080bdf6ebcfb7fbdbaeae7bead088000000,
    0x2218a6da044e12c4009b6aa9f278c500152fe8350024340000d7f33a6a0b5561206784eec004480400efffffefddf6d4845efee41c44000000,
    0x3220277cc2440000000ca31f270e7452e008b344c82828000819fe3fb6a4b08344253ece02ae220000fefdefee6b57df0ab4f6144a20000000,
    0x80a03c760009400000ffa97bc0f69eba0849ba242201400000341ea0b874aea800dc88102048400000e757a3bb89b80208ac64000000000000,
    0x4800fa0cc84140f0803b4a715ff9cc89c0eace4aa06c209a48d95d9dea52442c6890eaacac94402280ecffff8aef76fec8c2d9ce8080008800,
    0x8084c858a814ec008008328e64f834d178c07635a899d0800077ebfb4e26aeeb9440ee3910d0101010effebff6fdeefde476ecede440004000,
    0x3896d1074ec84002c0bdee3af0db3731aae1a21c34b2000840fd77bfaef82d3aa802847ab26a800400ffffdbf6fb4ffae2f0666fa220002000,
    0x41297ee34c6010c000421833faa6b97000aa2ae826c6409440c1ca5dd6c5aa59c8403960c86000e840ed74ffbeeffe39889ef0761018001000,
    0xf00b4b79d8a88008a82cb4c446b40985049c56d48c8a000080dfb30f3b77b1bbcaf1c01ba000008000effefffeff52ef6abf88ff8090000000,
    0x22110496e092001040a3c6be6ef9b562541e2364c01a081800d9ee376ee985b0928d06d9e008004000ffb6deeeffedfe2cd6d27c6c00000000,
    0x895456c24e00208800293cd6232b6028aa031cacc812800800d08bc6eab5b25980934c95d08a000000ff3ffe8eef582ac03e993a8080000000,
    0xb82214982020000400c0d79a8e3222de989d84ce2a2400100016dd134a1729182203206a0000004400fffff9ae5462117a0e00468000000000,
    0xc0c816ab640040c080a05198c7973807d082fb8380a080c208f9cbfbd79fcc48a04a6c84e88080a000efcffff6fff4fda892f4cb8000000000,
    0xc41990443a200464800062818a81a8006883c308328c005010808e94bc9f90c0ead4d2108004041040eeee6cbd636ddef454e0de6000000000,
    0x8884a880fc0848000011ea334f05896d980430bc8040a00000fdcac57ebfce5ef2b15808f0402000005de77deeb3dbdc7aa2706c6000000000,
    0xda914900101000006042ebfaf626f90222724848980000400020efd4fc169bf04932d0188810000000a0d178dac7faeed81140481000000000,
    0xc4a1edbd9a02008000084ac23cd96756a0b11db090840200000abf58ec4c66464c0c6a2090000080809f9f9f7ffbfbda3e8480820000000000,
    0x280004440000000000a1e683a925edca800242659400004400349d1d6fb467ac1000402c0000004400fe8e7feee7e0e0ae4444440000000000,
    0xa214203000000000002fd74ef9f27e5c04802a9800000020009abee7fceed943666880208000000000fdffffbe6b5541362004000000000000,
    0x80060500200000000051b3c31d1282200016045040000000005563a00000820000c40454400000000075bd004908a800020000000000000000,
    0x248cea02687e4c40fdb9d4e02e58ebc047309ac8502a50c0e5827bf9e5fe3a60a6a42200eaac0000f4edfebcecdefadae9a28000da808800,
    0x6090a0c010e20f8000f3036376f3a5fa307240a010d0408000ffcff794beeef4b5a040202080a0a000ffe6ffdeefffffc47d404000f4644000,
    0x14042082000c28f8204222123a2e9b0ec8ab00c1203e101220a43595223d66692232038a08af320200ffeafeeeffd77e62f82820007e822000,
    0x60a4c200e040a4004008d000d90072405c28822000aa62c200005301565fd4fa7082100a20c2403000df7c6da83fbfd2c05ed828403c801000,
    0x88f3942600e5906a001e58aefa7fd69bb8939d2100ed1000802d5e7ff3bed69f8ced8108800f101000bef7fe8bffffbf0cef1c00006e980000,
    0x5a4098000a1050009eeb0fa079d87b8083004840a8c00a0019fe2be237fe3d4021001240e1a40000ddccdf94fefffc48774e00007c4c0000,
    0x8033020080012000002bf83bccf3ffe2803140400020e0a800b2f0b388be7fa590124aa00808000800bedabefe7fd7eb8abc2c00000f800000,
    0x301400000090044000563661f09fae3840198220004c004000e6e3d3aa96bb4aa91081000004204000cfeffefe7bfab8900480000046800000,
    0xe0f485002a828000808858ccbed85e584c799b0002180cc08062d058fbdcf97e88dd428000284c2000d4ed54bdffbeede86a82a000e9c00000,
    0x8441d000004844b00046677e3c019a466441b000104064e00007d80ad89f7f507878808000c080000046fefffeef6cfae0d440000056600000,
    0x8808282028082c2028a12459841a8e3a8028040200080028082e6a386299ec867010080000abc800006ffdd5dd5deefcc0f2100000a4600000,
    0x404860508054000080a4059c08e07afe400804500000a84000e15bacd0bb2fce200000500000880000beff9abaff9afaa460a0000008100000,
    0xf89940000024200800e16860cafd78e96c361400000a8000801cfb727afd7fe57ca80000002820808055f97679ddfefa880a8800008a000000,
    0x4002004400880ac000bd0de8c124ab0c000e0140400a024000163ec706953a104402014000084400004f66f4c2feeff4a60400000044000000,
    0xc81340808000008880011012d28db9b080012288804280000003905012e5abc688aa00000008000000b69ef938ffbe6e0a2200000020000000,
    0x3200000000414000009759a40a105c88405000000001040000930aa80e2b0888004100000004500000007a246a7e050a000000000000000000,
    0xa0c888408828a05c804732ceacfcb84c80c8a8600062004400f5dcc5fcdff840e00008e200a0004000eddeecfcdffcec888000800080008800,
    0x80c19060004200000062cef5fceafc9ee4c010000080000040e0e4fcf46efcebe4901000409210800074eeecfef6fefcf4c100d00040004000,
    0x30c0a0848082002a007a16e2147dde7420a880a0e092800e00f20b7a305f706c203c80a040b08022407650fe94effefee81280200020002000,
    0x80e80099406800300038d836cae3d2fc40c0009940280010007f3c3eeae3c2f8c000001800404010006deef5e8fd7c7d002800180050001000,
    0xf0bc00a0000c000080c8f3de8baae3fe90b200b8002000000028c3dfdaaae0ff80b200a00000000000eeeafef8effbfe309000000090000000,
    0x4001000100050040005c1cfc1848f0bc8841000000050044001d54cfb85b4dbc480000000008004000f436ccf06ca6ff640000800000000000,
    0x80000000082002000ebcfa79ca949cf80000000008200a000ea2df60d2950fe900000000000000000fb5bae58fa5b2f808000800080000000,
    0x801000000040000000181141b0189811800000400040000000020009c83c9009801400400040004000060a59824a8017804000000000000000,
    0x4820208000a0008000d398ffba56f4e1c02000000880008000dacaf794c2cef0f0208000080080000082fcf2d4d3fce3c00000000000000000,
    0x80000000000008048884de0400010000800000010000088ca9255fa840c400400000000100400ccf0eb70f4e064f00000000000000000,
    0x208000800000800000fc7079a8cac28c2000408000c02080008d313c3e32404e50804080000000000039786dee20d46c600000000000000000,
    0x10400000000000000083e001825b108010400000000000000000b69092c0c60020000040000000400008c0017a810048504000000000000000,
    0x80808000b59c8b2c0c082a000000000080000000be73370c0a08080800000000800080009c9b9dbc8e8aa0000000000000000000,
    0x4ecece4e0804000000000000040000004e24ce4c4c1640000000000004000000464c444e481444000000000000000000,
    0x6e97b93a0a06000000000000000000006e071b22220400000000000000000000a88a292fa20600000000000000000000,
    0x400000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000,
    0x80fc629cc86868ea80d4f614e0e420688048e68ea8f5ea780051eecec860e8b880516468e26060f880c6cbbca8aa60ca00fceafec0c8808800,
    0xbf75b354f4c05040ae64f074f6805000efe4e072e48470009ff4c470d0f06400a0b1f790fca0a000e2e4e444fcf04110efd4f764fe444000,
    0x7aaaeaa2e0a200407aba6ea26f02224052aaeb626a22280053bef22a6e320840fba9aaa07f3280007e2b6a22eeb21000ffc27e0a6e822000,
    0x98b936a0f988e800dcf116c1ed88e800dcc118e1edc860007df96cb0dc803800affcf148e14818001ef67ed076602800bfb7bc012c801000,
    0x3e1ff6385ea80a009a4c36c01cbc0800de8d3a80beac0080bef51c80fc083000fbbd5a7a9e8800007fed1b00fa881000ff7dbf283f080000,
    0xffff7dc477040000fffe5f6c55400000ffff7f4457400000ffde7f4457000000fffffdc47f640000fdff5f4c5f440000ffff7e667c4c0000,
    0x71aed029d60a000072901820f70a000efeb478082905000bdf8ef8076a0000087fed70817822800df5cdfa01caa20007fd62b843b800000,
    0x4a00418a8aa500076000010e8024000f4000e10ca20100065c80630eaaa000054c00098ecaa440098000810cc0040007faa128246800000,
    0xa0fe5cdcc8a6080000d7fcdce896c80020f4dcd4c8b6c88000d5fc41e0d8ca8080ff14fc88b7ca2000de76dec891982000f7fcf9c0cbc00000,
    0xf7fbf4e45c400000f7fbd4f45e600000f7fbf4e45c400000f7fbf4e46c500000fefff4e454600000fefff4f454400000eeff72f054e00000,
    0xbdff60e0d2600000afff78e0d6000000bfff70e0c6200000bffb78e0c3000000bfff70e0e6200000bfff70e0a21000009dfb6978a4600000,
    0x46e9600902840002f8ab24060680000a66e94a010a840000eca9248f0e00000802e1640b2484000443e96a0182000005efef44008100000,
    0xfd7aa8800a800080f56aa8082a800080dd7aa2080a000000df7aa89828000080f57ae89828000000dd3cca003e0800008dfacad888000000,
    0x2eef64a6080000002eef2426080800002eef64a6080000002eef2426080800002eef64a6080000002ee760860e0000005ed7748c44000000,
    0x96fe2c00a4a0000083fe0400a400000096fe2c00a4a0000083fe0400a4000000967e2c0084a00000977e240084800000b77e6c0a20000000,
    0x1041820040000000104182004000000010418200400000001041820040000000104182004000000010088200000000001c650a0000000000,
    0x80594448e808806c80594448e808806c80594448e808806c805944c0e808806e005144c0e888008a00415cc8c88080c600d898ee8080008800,
    0xe7ea29445050c000e7ea29445050c000e7ea29445050c000e7ea39444050c000e77e2de45000c000ecfcfdf440004000e4fef5f440004000,
    0x405c107e20988000405c107e20988000405c107e20988000405c107e20988000404c107e20b8800000ecdc7e2030802000fef6fea220002000,
    0xfdeeba4000005000fdeeba4000005000fdeeba4000005000fdeeba4000005000fdeeba4000005000ff621e4000005000fdd47c8010001000,
    0x2fa94af0100010002fa94af0100010002fa94af0100010002fa94af0100010002fa94af0100010002fa8eef010001000beabbe9090000000,
    0xfd16fd6400000000fd16fd6400000000fd16fd6400000000fd16fd6400000000fd16fd6400000000fd16fd6400000000fc16fc4c00000000,
    0xba18bbc800000000ba18bbc800000000ba18bbc800000000ba18bbc800000000ba18bbc800000000be18bbc800000000ef49abc080000000,
    0x1aa06080000000001aa06080000000001aa06080000000001aa06080000000001aa06080000000001a806880000000004aa0428000000000,
    0xc3cceb8000000000c3cceb8000000000c3cceb8000000000c3cceb8000000000c3cceb800000000092d8eb800000000083ccfb8000000000,
    0xccf8c46010000000ccf8c46010000000ccf8c46010000000ccf8c46010000000ccf8c46010000000ccfa446010000000c4f8467000000000,
    0xc606460000000000c606460000000000c606460000000000c606460000000000c606460000000000c606460000000004c60606000000000,
    0x2c101000000000002c101000000000002c101000000000002c101000000000002c101000000000002c1010000000000068485000000000,
    0x203604000000000020360400000000002036040000000000203604000000000020360400000000002036040000000000282e040000000000,
    0x4604440000000000460444000000000046044400000000004604440000000000460444000000000046044400000000004604440000000000,
    0x2502200000000000250220000000000025022000000000002502200000000000250220000000000025022000000000002502200000000000,
    0x1000000000000000,
    0xc0a88a00c0a88a00c0a88a00c0a88a00c0a88a00c0a88a00c0a88a00c0a88a00c0a88a00c0a88a00c0a88a00c0a88a00c0a88a00ec808800,
    0xed444000ed444000ed444000ed444000ed444000ed444000ed444000ed444000ed444000ed444000ed444000edc45000e5c44000ed644000,
    0x7ea220007ea220007ea220007ea220007ea220007ea220007ea220007ea220007ea220007ea220007ea220007ca220007e222000fe822000,
    0xfe401000fe401000fe401000fe401000fe401000fe401000fe401000fe401000fe401000fe401000fe401800f44018004e4018003c801000,
    0xfe980000fe980000fe980000fe980000fe980000fe980000fe980000fe980000fe980000fe980000fe981000be980000fe980000ff180000,
    0x7d6400007d6400007d6400007d6400007d6400007d6400007d6400007d6400007d6400007d6400007d6400007f6400007d640000fc4c0000,
    0x6bc000006bc000006bc000006bc000006bc000006bc000006bc000006bc000006bc000006bc000006bc00000ab4800006b8000002b800000,
    0x280000002800000028000000280000002800000028000000280000002800000028000000280000002800000028000000a8000004a800000,
    0xbb800000bb800000bb800000bb800000bb800000bb800000bb800000bb800000bb800000bb800000bb800000bb800000b3c00000b3c00000,
    0x44e0000044e0000044e0000044e0000044e0000044e0000044e0000044e0000044e0000044e0000044e0000044e0000044e0000044e00000,
    0x60000000600000006000000060000000600000006000000060000000600000006000000060000000600000406000000060000040600000,
    0x10000000100000001000000010000000100000001000000010000000100000001000000010000000100000081000000010000008100000,
    0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c000000,
    0x4400000044000000440000004400000044000000440000004400000044000000440000004400000044000000440000004400000044000000,
    0x2000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000,
    0x0,
    0x8000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008800,
    0x4000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000,
    0x2000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000,
    0x1000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000,
    0x8000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0] : List ℕ).foldl (fun a b => (a <<< 912) ||| b) 0
  let p3 := ([0xc8058259e841008a00008800400080020000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xc226021a0105401c00400000000000040041000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x266018900072940200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x104080f08081000e00000000080000000100000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x8841c4d00020881008820000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x220820000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x6621402b4008001080048000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xa1814080c1189000800000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x3844440c40b4000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x62ab713800a3823804800000200000000000800000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x199832d4a20a3000000000080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x43c0069483e8000081000000e8100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xc04f49541cc11c2800000a04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4027613cc013000000081000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x8ab7e12b8012950000812802040000020000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x9891d9008022a80220038800508001000080000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xa67c2694c81508000120000200400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x423306b02cd084408202400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2030b234a010020000000020020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x201488a28881002048120000000004020000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x84005500040404040102080000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xc00053b981e0440000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xa7878a0002860200002500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x38000bc00c8401d800020180080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x988c64ea0041006082101000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x123b7a608a85604000000080000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xf83616142008301a00000800000000401000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xc26b6344b2880a0048000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x46101ce035c01000030000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x421129428423a01000022008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x82096201a0c8028000840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x90939a2fc848808048218080800000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x825a4004e820884000200080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x8000101d74100a0002202021010000080000040000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1400083000c00000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x800c48a0cc20002200000200004004000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1440822c30c40080010000000340000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x202800008c0000002001000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x400002000010028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x10f46aa90084520000400040004000000010000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xa084264180409c2200000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x287882064c3a150880980040040000201000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x204b1004253c984080000000000400800000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2082019803c80000000000c002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x404820a4009ca04000000000020004080000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x203b81020022c00080041000200000000000001000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xd0a668660001820000018000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x28298106d65f840880110000400000000008000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x400046241482508880102000002002000800000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x80320004214800700898030000800000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2085401000f0524040000010000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x894a0086250082020010440020004000000400000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x200503000660808080002040000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x3011092181100000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x100800020200000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x80804081810044c000800804000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x24e0401430cc00990c40000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x3408400840083800303090090010000008000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4ab000960000003020000004400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xd02400900020e06a08a01000820020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x504020000000004420400000088000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xb00081100840000800200000008240000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x20000400432c40090000080820004000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xc088000100000400000004000020400000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x40080000000081420100000104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x80828088000000808000012100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x402000000100000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x8a10001002000c800a3c200080840010080000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4000000000802104405008100e3c08200c00000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2000f000202a00b0a014264820000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x84c400020e06020770840041044000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2000000200040000e984c0002204c0000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x200000100020000001e6c07820021000400800000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x800c88600000000009ed241508200400400000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x180048401884000911a30901010000008400000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x820080008001000000aad82024e024c00000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x86e4430010a2400020000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x12502320044200024724240200840000c000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2004000020028000bb01a380820100000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x80058010000020c0005d8a00200909200000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x210000000840000444080d8860108000000000004000000000000000000000000000000000000000000000000000000000000000000000,
    0x400000800000000832a28800200840000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x3800000000000000108000016000010000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4a0c0002020800000a4842080000000100000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xa00c40001a604850e00c480020840000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x100020000000000182a0288400004000100000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x302008611014840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2000820000008174e4b3080000008000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4000000080090002c009e701410000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x10000000000000804700e000500300003000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2200000000064001805108000000001000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x8000000880050291a4a020008000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x80008008000080100002204c4251e0200000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2040000002000000209824a48010660080400200000000000000000000000000000000000000000000000000000000000000000000000000,
    0x800000000200280310440c0c60000010000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x101800800001002400c01428178bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x900000020020000708490bc0000400000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x8100400042808806400084a6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2000202000000408080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x880000000000600028460a8a0d8802000010000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x8c0000060208041427402480000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x840000040a0c882d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x51400d407180000000400000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x88000000000000000e01c001a2cfa004000800000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x40000010004002400026104c00000809800000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4001002080a020008020c000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1800000400008000000803481180000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x800000000000000000004088489988a08880000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x400000200900400588872122010600000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x8002cd400d00864100000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2000010104208850840000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x402841008a88050000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x8000804080080108140000224200000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x400000004100004842400000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x80000000000000040800000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x10200000008200008090804000204000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x41000000000000ae040244002400000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x200000004008026000842c0000080000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4000000000000014020000601a0004000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xa004000400080040004000384001000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x400000000200000000080200200018240800000100000000000000000000000000000000000000000000000000000000000000000000000000,
    0x800108000000000040000000200040100000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x200000000000800000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x400800080008000008000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x20000800880480004000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x20000000000000000000000008040002000040000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x100020000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x400000400000000480040000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x40460000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x40000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x800000000000008000002000800040d2000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4000000000000000000000000000000000c8002000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4040000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x80000000000100100040000094000000200000000000000000000000000000000000000000000000000000000000000000000000,
    0x80200001200800040000004caa0000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x200000000010001d100000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2000000000082080000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x400000000000000000000002000400080005c40100800000000000000000000000000000000000000000000000000000000000000000000000,
    0x2000000000000000040040000c00000009a20000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x80000010000201040000001500010000000000000000000000000000000000000000000000000000000000000000000000000,
    0x40800008800000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xa0000000000004402000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x20000a08c800000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2000000000000040000000002001000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x8820200000000000000000000000000000000000000000000000000000000000000000000000000,
    0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x8000088000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x804000084200000000000000000000000000000000000000000000000000000000000000000000000000,
    0x40100000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2000000000001000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x80840000000000000000000000000000000000000000000000000000000000000000000000000,
    0x400000000000000000000000000000000000000000000000000000000000000000000000000,
    0x200000000000024000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x40001000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x80000000000000000000000000000000000000000000000000000000000000000000000000,
    0x800000000000000000000000000000000000000000000000000000000000000000000000000,
    0x20000000000000000000000000000000000000000000000000000000000000000000000000,
    0x400000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0x0,
    0x0,
    0x1000000800000000000000000000000000000000000000000000000000000000000000000000000,
    0x400000000000000000000000000000000000000000000000000000000000000000000000,
    0x10000000200000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x8000000000000000000000000000000000000000000000000000000000000,
    0x40000000000000000000000000000000000000000000000000000000000000000000000,
    0x20000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0xc020000840000000000000000000000000000000000000000000000000000000,
    0xdb40028801001040000000000000000000000000000000000000000000000000,
    0x3401200240000000000000000000000000000000000000000000000000000000,
    0x7c20104000002000000000000000000000000000000000000000000000000000,
    0x5e12880002001000000000000000000000000000000000000000000000000000,
    0x3cc4506410000000000000000000000000000000000000000000000000000000,
    0x4a00001000000000000000000000000000000000000000000000000000000000,
    0x41a4090000100000020000000000000000000000000000000000000000000000,
    0x5e8308400000080000000000000000000000000000000000000000000000000,
    0x44c0420820200020000000000000000000000000000000000000000000000000,
    0x91a0920002a40000000000000000000000000000000000000000000000000000,
    0x812000000008000000000000000000000000000000000000000000000000000,
    0x80000000089008000080008000000000000000000000000000000000000000000000000,
    0x504d08040140000000000000000000000000000000000000000000000000000,
    0x812020800000000000000000000000000000000000000000000000000000000,
    0x2008000000000000000000000000000000000000000000000000000000000000,
    0x824818820044000000080000000000000000000000000000000000000000000,
    0x44460c000000800000000000000000000000000000000000000000000000000,
    0x2080700808000000000000000000000000000000000000000000000000000000,
    0x14a42a2002200000000000000000000000000000000000000000000000000000,
    0x9001888a80a0000000000000000000000000000000000000000000000000000,
    0x44004002000000000000000000000000000000000000000000000000000,
    0x4062120000000000000000000000000000000000000000000000000000000000,
    0x10081800400c000000000000000000000000000000000000000000000000000,
    0x408cc9a480108000000000000000000000000000000000000000000000000000,
    0x1400446000401000000000000000000000000000000000000000000000000000,
    0x40010e004200000000000000000000000000000000000000000000000000000,
    0x200000020000000000000000000000000000000000000000000000000000000,
    0xc042a808f0000000000000000000000000000000000000000000000000000000,
    0x480008420000000000000000000000000000000000000000000000000000000,
    0x2000000200200008200000000000000000000000000000000000000000000000,
    0x0,
    0x888c0002008000000000000000000000000000000000000000000000000,
    0xa0040008c0004000000000000000000000000000000000000000000000000000,
    0x40881c28004000000000000000000000000000000000000000000000000000,
    0x400000814300000000000000000000000000000000000000000000000000000,
    0x28002c084200000000000000000000000000000000000000000000000000,
    0x5201cc40000000000000000000000000000000000000000000000000000,
    0x820100000020000000000000000000000000000000000000000000000000000,
    0x4000000001100000000000000000000000000000000000000000000000000000,
    0x20000004822080000000000000000000000000000000000000000000000000,
    0x4004248000000000000000000000000000000000000000000000000000,
    0x60102210680000000000000000000000000000000000000000000000000000,
    0x104008011108000000000000000000000000000000000000000000000000000,
    0x8080008280000000000000000000000000000000000000000000000000000,
    0x24800004440000000000000000000000000000000000000000000000000000,
    0x80002800000000000000000000000000000000000000000000000000000,
    0x0,
    0x10018000508100000000000000000000000000000000000000000000000000,
    0x810068000000000000000000000000000000000000000000000000000000,
    0x1000040080802400000000000000000000000000000000000000000000000000,
    0x4800004000001000000000000000000000000000000000000000000000000000,
    0x400000000800000000000000000000000000000000000000000000000000,
    0x2400000000000000000000000000000000000000000000000000,
    0x8000200000000000000000000000000000000000000000000000000,
    0x8000000000000000000000000000000000000000000000000000,
    0x80000000800000000000000000000000000000000000000000000000000000,
    0x4000000000000000000000000000000000000000000000000000000000000000,
    0x40000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x8000280000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0x0,
    0x802000000000000000000000000000000000000000000000,
    0x500840000000000000000000000000000000000000000000,
    0x200000000240000000000000000000000000000000000000000000000,
    0x400000000000000000000000000000000000000000000000,
    0x88008800000000000000000000000000000000000000000,
    0x242000000000000000000000000000000000000000000000,
    0x100000000000000028000000000000000000000000000000000000000000000,
    0x10000000000000000000000000000000000000000000000,
    0xa8000000000000000000000000000000000000000000000,
    0x6040000000000000000000000000000000000000000000,
    0x846200000000000000000000000000000000000000000000,
    0x200000000000000000000000000000000000000000000,
    0x400800000000000000000000000000000000000000000000,
    0x0,
    0x3200000000000000000000000000000000000000000000,
    0x0,
    0x800000000000000080000000000000000000000000000000000000000000,
    0x404040000000000000000000000000000000000000000000,
    0x20000000000000000000000000000000000000000000,
    0x10000000000000000000000000000000000000000000,
    0x80000000000000000000000000000000000000000000000,
    0x0,
    0x2000000000000000000000000000000000000000000,
    0x0,
    0x80000000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x4000000000000000000000000000000000000000,
    0x0,
    0x0,
    0x800000000000000000000000000000000000000,
    0x0,
    0x0,
    0x0,
    0x0,
    0x40000000000000000000000000000000000000,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0xc0000000000000000000000000000000,
    0xc0000000000000000000000000000000,
    0x20000000000000000000000000000000,
    0x10000000000000000000000000000000,
    0xc800000000000000000000000000000,
    0xc400000000000000000000000000000,
    0x0,
    0x1000000000000000000000000000000,
    0x8800000000000000000000000000000,
    0x4600000000000000000000000000000,
    0x600000000000000000000000000000,
    0x0,
    0x80000000000000000000000000000,
    0x0,
    0x20000000000000000000000000000,
    0x0,
    0x0,
    0x4000000000000000000000000000,
    0x2000000000000000000000000000,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x40000000000000000000000000,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0] : List ℕ).foldl (fun a b => (a <<< 912) ||| b) 0
  let q0 := (B ^^^ p0) &&& (B ^^^ p1) &&& (B ^^^ p2) &&& (B ^^^ p3)
  let l1 := B ^^^ q0
  let q1 := p0 &&& (B ^^^ p1) &&& (B ^^^ p2) &&& (B ^^^ p3)
  let l2 := l1 ^^^ q1
  let q2 := (B ^^^ p0) &&& p1 &&& (B ^^^ p2) &&& (B ^^^ p3)
  let l3 := l2 ^^^ q2
  let q3 := p0 &&& p1 &&& (B ^^^ p2) &&& (B ^^^ p3)
  let l4 := l3 ^^^ q3
  let q4 := (B ^^^ p0) &&& (B ^^^ p1) &&& p2 &&& (B ^^^ p3)
  let l5 := l4 ^^^ q4
  let q5 := p0 &&& (B ^^^ p1) &&& p2 &&& (B ^^^ p3)
  let l6 := l5 ^^^ q5
  let q6 := (B ^^^ p0) &&& p1 &&& p2 &&& (B ^^^ p3)
  let l7 := l6 ^^^ q6
  let q7 := p0 &&& p1 &&& p2 &&& (B ^^^ p3)
  let l8 := l7 ^^^ q7
  let q8 := (B ^^^ p0) &&& (B ^^^ p1) &&& (B ^^^ p2) &&& p3
  let l9 := l8 ^^^ q8
  let q9 := p0 &&& (B ^^^ p1) &&& (B ^^^ p2) &&& p3
  let l10 := l9 ^^^ q9
  let q10 := (B ^^^ p0) &&& p1 &&& (B ^^^ p2) &&& p3
  let l11 := l10 ^^^ q10
  let f := fun (C : ℕ) => Nat.rec (motive := fun _ => ℕ) 0 (fun i v =>
    v ||| ((C <<< (i+1)) &&& ((C &&& (C <<< (i+1))) <<< (912 * (i+1))))) 455
  have eq0 : l1 = B &&& f q0 := by decide +kernel +revert
  have eq1 : l2 = l1 &&& f q1 := by decide +kernel +revert
  have eq2 : l3 = l2 &&& f q2 := by decide +kernel +revert
  have eq3 : l4 = l3 &&& f q3 := by decide +kernel +revert
  have eq4 : l5 = l4 &&& f q4 := by decide +kernel +revert
  have eq5 : l6 = l5 &&& f q5 := by decide +kernel +revert
  have eq6 : l7 = l6 &&& f q6 := by decide +kernel +revert
  have eq7 : l8 = l7 &&& f q7 := by decide +kernel +revert
  have eq8 : l9 = l8 &&& f q8 := by decide +kernel +revert
  have eq9 : l10 = l9 &&& f q9 := by decide +kernel +revert
  have eq10 : l11 = l10 &&& f q10 := by decide +kernel +revert

  have loc : l10 = (
        2^218207 ||| 2^225511 ||| 2^228250 ||| 2^325941 ||| 2^326854 ||| 
        2^334158 ||| 2^335071 ||| 2^341462 ||| 2^342375 ||| 2^343288 ||| 
        2^344201 ||| 2^346027 ||| 2^346940 ||| 2^347853 ||| 2^348766 ||| 
        2^362461 ||| 2^369765 ||| 2^377069 ||| 2^383460 ||| 2^384373 ||| 
        2^386199 ||| 2^388938 ||| 2^389867 ||| 2^391688 ||| 2^394416 ||| 
        2^395329 ||| 2^396242 ||| 2^397155 ||| 2^398981 ||| 2^399894 ||| 
        2^399897 ||| 2^400823 ||| 2^401709 ||| 2^401720 ||| 2^402630 ||| 
        2^403546 ||| 2^404443 ||| 2^404459 ||| 2^405372 ||| 2^406285 ||| 
        2^408111 ||| 2^411763 ||| 2^411767 ||| 2^413589 ||| 2^415399 ||| 
        2^415411 ||| 2^415415) := by decide +kernel +revert
  have high : l11.testBit (912*455+455) = true := by decide +kernel +revert
  have a0 := bitBox (T := T)
  have a1 := liveStep hT B q0 a0 eq0
  have a2 := liveStep hT l1 q1 a1 eq1
  have a3 := liveStep hT l2 q2 a2 eq2
  have a4 := liveStep hT l3 q3 a3 eq3
  have a5 := liveStep hT l4 q4 a4 eq4
  have a6 := liveStep hT l5 q5 a5 eq5
  have a7 := liveStep hT l6 q6 a6 eq6
  have a8 := liveStep hT l7 q7 a7 eq7
  have a9 := liveStep hT l8 q8 a8 eq8
  have a10 := liveStep hT l9 q9 a9 eq9
  have a11 := liveStep hT l10 q10 a10 eq10
  refine ⟨((a11 455 455 (by decide) (by decide)).mp high).2,?_⟩
  intro x y hx hy ht
  exact tenRegion l10 loc x y hx hy ((a10 x y hx (by omega)).mpr ⟨by omega,ht⟩)

theorem seven {g d : ℕ} (hg : 0 < g) (hd : 0 < d)
    (u : g = 0 ∨ g = 3 ∨ g = 4 ∨ g = 11 ∨ g = 16)
    (v : g+d = 0 ∨ g+d = 3 ∨ g+d = 4 ∨ g+d = 11 ∨ g+d = 16)
    (w : g-d+(d-g) = 0 ∨ g-d+(d-g) = 3 ∨ g-d+(d-g) = 4 ∨
      g-d+(d-g) = 11 ∨ g-d+(d-g) = 16) : d = 7 := by
  omega

theorem firstEmpty (hT : IsT T) (n : ℕ) (hn : n ≤ 455) :
    let U := fun a : ℕ => ∃ b < a, T a b = 10
    let G := fun r : ℕ => r = 0 ∨ ∃ a ≤ n, ∃ b < a, a - b = r ∧ T a b = 10
    ∀ d, 1 ≤ d →
      (∃ v ≤ n, d ≤ v ∧ U v ∧ U (v - d)) →
      (∃ g : ℕ, 0 < g ∧ G g ∧ G (g+d) ∧ G (g-d + (d-g))) → False := by
  intro U G d hd hc hgap
  have col (a : ℕ) (ha : a ≤ n) (hu : U a) :
      a = 440 ∨ a = 441 ∨ a = 443 ∨ a = 455 := by
    obtain ⟨b,hb,e⟩ := hu
    have := (firstInterval hT).2 a b (by omega) hb e.ge
    omega
  have gap (r : ℕ) (hr : G r) :
      r = 0 ∨ r = 3 ∨ r = 4 ∨ r = 11 ∨ r = 16 := by
    rcases hr with he|⟨a,ha,b,hb,rfl,e⟩
    · exact .inl he
    have := (firstInterval hT).2 a b (by omega) hb e.ge
    omega
  obtain ⟨g,hg,u,v,w⟩ := hgap
  have hd' := seven hg hd (gap _ u) (gap _ v) (gap _ w)
  obtain ⟨a,ha,_,s,t⟩ := hc
  have c₁ := col a ha s
  have c₂ := col (a-d) (by omega) t
  omega

/-- The two obstructions correspond to the two possible signs of
the lower endpoint of the signed progression. -/
theorem cut (h₁ : H1) (h₂ : H2) (hT : IsT T) {m n s : ℕ} (hm : 11 ≤ m) (hs : s ≤ n) :
    let P := fun a b : ℕ => b ≤ a ∧ (a < n ∨ a = n ∧ b < s)
    let U := fun a : ℕ => ∃ b < a, P a b ∧ T a b = m
    let G := fun r : ℕ => ∃ a b, P a b ∧ T a b = m ∧ a-b = r
    (∀ a b, P a b → T a b ≤ m) →
    ∀ d g v : ℕ, 1 ≤ d → 0 < g → d ≤ v →
      U (v-d) → U v → G g → G (g+d) → G (g-d+(d-g)) → False := by
  intro P U G bound d g v hd hg hv lo hi mid top bot
  rcases lt_or_ge d g with h|h
  · exact h₁ T hT m n s hm hs bound (g-d+(d-g)) g (g+d)
      (by omega) (by omega) (by omega) bot mid top
  · exact h₂ T hT m n s hm hs bound (v-d) v (g-d+(d-g)) (g+d)
      (by omega) (by omega) (by omega) lo hi bot top

/-- Even if the final triangle has a value above m, there is a
first such point. Its three m-witnesses already lie in the bounded
prefix strictly before it, after transposing one corner if necessary. -/
theorem bounded (h₁ : H1) (h₂ : H2) (hT : IsT T) (m n : ℕ) (hm : 11 ≤ m)
    (diag : ∀ i < n, T i i ≤ m) (x : ℕ) (hx : x ≤ n) (y : ℕ) (hy : y < x) :
    T x y ≤ m := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ix =>
    induction y using Nat.strong_induction_on with
    | h y iy =>
      by_contra! gt
      obtain ⟨d,hd,hb,a,b,c⟩ := mex_witness hT gt
      have upto (u v : ℕ) (p : v ≤ u ∧ (u < x ∨ u = x ∧ v < y)) : T u v ≤ m := by
        rcases p with ⟨p,q|⟨rfl,q⟩⟩
        · rcases p.eq_or_lt with e|l
          · subst v
            exact diag u (by omega)
          · exact ix u q (by omega) v l
        · exact iy v q (by omega)
      refine cut h₁ h₂ hT hm hy.le upto d (x-y) x hd (by omega) (by omega)
        ⟨y-d,by omega,⟨by omega,.inl (by omega)⟩,c⟩
        ⟨y-d,by omega,⟨by omega,.inr ⟨rfl,by omega⟩⟩,b⟩
        ⟨x-d,y-d,⟨by omega,.inl (by omega)⟩,c,by omega⟩
        ⟨x,y-d,⟨by omega,.inr ⟨rfl,by omega⟩⟩,b,by omega⟩ ?_
      rcases le_or_gt y (x-d) with hu|hu
      · exact ⟨x-d,y,⟨hu,.inl (by omega)⟩,a,by omega⟩
      · exact ⟨y,x-d,⟨hu.le,.inl hy⟩,(T_symm hT _ _).trans a,by omega⟩

theorem peakCell (T : ℕ → ℕ → ℕ) (n m : ℕ)
    (e : m = (range n).sup (fun i => T i i)) (hm : 11 ≤ m) :
    ∃ i < n, T i i = m := by
  by_contra no
  have sub : (range n).sup (fun i => T i i) ≤ m-1 := by
    apply Finset.sup_le
    intro i hi
    have le := (Finset.le_sup (f := fun i => T i i) hi).trans e.ge
    have ne : T i i ≠ m := fun he => no ⟨i,mem_range.mp hi,he⟩
    omega
  omega


theorem tailEmpty (h₁ : H1) (h₂ : H2) (hT : IsT T) (n m : ℕ)
    (e : m = (range n).sup (fun i => T i i)) (hm : 11 ≤ m) :
    let U := fun a : ℕ => ∃ b < a, T a b = m
    let G := fun r : ℕ => r = 0 ∨ ∃ a ≤ n, ∃ b < a, a - b = r ∧ T a b = m
    ∀ d, 1 ≤ d →
      (∃ v ≤ n, d ≤ v ∧ U v ∧ U (v - d)) →
      (∃ g : ℕ, 0 < g ∧ G g ∧ G (g+d) ∧ G (g-d + (d-g))) → False := by
  intro U G d hd hc hgap
  have bound (i : ℕ) (hi : i < n) : T i i ≤ m :=
    (Finset.le_sup (f := fun i => T i i) (mem_range.mpr hi)).trans e.ge
  have upto (a b : ℕ) (p : b ≤ a ∧ (a < n ∨ a = n ∧ b < n)) : T a b ≤ m := by
    rcases p.1.eq_or_lt with rfl|lt
    · exact bound _ (by omega)
    · exact bounded h₁ h₂ hT m n hm bound a (by omega) b lt
  have witness (r : ℕ) (h : G r) :
      ∃ a b, (b ≤ a ∧ (a < n ∨ a = n ∧ b < n)) ∧ T a b = m ∧ a-b = r := by
    rcases h with z|⟨a,ha,b,hb,ea,ca⟩
    · obtain ⟨i,hi,c⟩ := peakCell T n m e hm
      exact ⟨i,i,⟨le_rfl,.inl hi⟩,c,by omega⟩
    · exact ⟨a,b,⟨hb.le,by omega⟩,ca,ea⟩
  obtain ⟨v,hv,hvd,⟨u,hu,eu⟩,b,hb,eb⟩ := hc
  have before : v-d < n := (Nat.sub_lt (Nat.zero_lt_of_lt hu) hd).trans_le hv
  have here : v < n ∨ v = n ∧ u < n :=
    hv.lt_or_eq.imp_right fun e => ⟨e,hu.trans_le hv⟩
  obtain ⟨g,hg,mid,top,bot⟩ := hgap
  exact cut h₁ h₂ hT hm (le_refl n) upto d g v hd hg hvd
    ⟨b,hb,⟨hb.le,.inl before⟩,eb⟩ ⟨u,hu,⟨hu.le,here⟩,eu⟩
    (witness _ mid) (witness _ top) (witness _ bot)

theorem main : H1 → H2 → OMA.R_oeis_a401735_R3.H2 := by
  intro h₁ h₂ T hT n M hm
  apply (optimal hT n M).mpr
  apply eq_empty_of_forall_notMem
  intro d hd
  obtain ⟨di,cols,gaps⟩ := mem_filter.mp hd
  have hpos := (mem_Icc.mp di).1
  rcases hm.eq_or_lt with e|big
  · have small : n ≤ 455 := by
      by_contra! hi
      have high : 11 ≤ M := (firstInterval hT).1.trans
        (Finset.le_sup (f := fun i => T i i) (mem_range.mpr hi))
      omega
    rw [← e] at cols gaps
    exact firstEmpty hT n small d hpos cols gaps
  · exact tailEmpty h₁ h₂ hT n M rfl big d hpos cols gaps

end OMA.R_oeis_a401735_R3_H2_R1
