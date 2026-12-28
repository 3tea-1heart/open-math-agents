import OMAReductions.R_oeis_a322341_R1_H1_R3

-- Step oeis-a322341.R1.H1.R3.H2: hypothesis H2 of reduction oeis-a322341.R1.H1.R3
-- Credit: @czm111111
-- Source: https://oeis.org/A322341
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386824
-- The suggestion to use rotation coding and a jump of an interior
-- floor is due to @bjquinn in the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/proofs/oeis-a062205.lean#L97-L110 (via LTS Wiki)
-- Related eventual periodicity of powers. Here only base two is needed.

/-!
# Uniform hitting for decimal doubling

For the difference z between a value and its digit count D, a step
acts by z ↦ 2z + D. Any finite prefix of D can be written as
⌊t + i log₁₀ 2⌋ using the last value of that prefix.

In the resulting rotation over the real line modulo m, take an open
interval with the largest possible set of starting residues admitting
a uniformly bounded hit. Require the hit to be late enough that the
powers of two are periodic modulo m. Across an interior floor jump
a return to the interval has two effective translations differing by
one. Maximality implies closure under both backwards translations,
so every residue works. A bounded wait reaches that interval.
-/

namespace DecimalOrbit

open OMA.S_oeis_a322341
open OMA.R_oeis_a322341_R1_H1_R3 (lift_eq lift_pos ndig_pos ndig_le_of_lt digit_upper)
open Finset

/-- If the rotation has a small positive return, repeat that return
until the first crossing of a translate of the left endpoint. -/
lemma cross {α p a b : ℝ} (hp : 0 < p)
    (q : ℕ) (l : ℤ) (lo : 0 < (q:ℝ)*α-l*p) (hi : (q:ℝ)*α-l*p < b-a) :
    ∃ K : ℕ, ∀ t : ℝ, ∃ j ≤ K, ∃ z : ℤ, a < t+(j:ℝ)*α-z*p ∧ t+(j:ℝ)*α-z*p < b := by
  let δ := (q:ℝ)*α-l*p
  refine ⟨(⌊p/δ⌋₊+1)*q,?_⟩
  intro t
  let h := ⌊(t-a)/p⌋ + 1
  let g := a+(h:ℝ)*p-t
  have g0 : 0 < g := by
    have ld : (t-a)/p < (h:ℝ) := by
      unfold h
      push_cast
      exact Int.lt_floor_add_one _
    unfold g
    linarith [(div_lt_iff₀ hp).mp ld]
  have gp : g ≤ p := by
    have ld := (le_div_iff₀ hp).mp (Int.floor_le ((t-a)/p))
    unfold g h
    push_cast
    linarith
  let n := ⌊g/δ⌋₊+1
  have dn : g < (n:ℝ)*δ := by
    apply (div_lt_iff₀ lo).mp
    unfold n
    push_cast
    exact Nat.lt_floor_add_one _
  have nd : (n:ℝ)*δ ≤ g+δ := by
    have le := (le_div_iff₀ lo).mp (Nat.floor_le (div_nonneg g0.le lo.le))
    unfold n
    push_cast
    linarith
  refine ⟨n*q,Nat.mul_le_mul_right q (Nat.add_le_add_right
    (Nat.floor_mono (div_le_div_of_nonneg_right gp lo.le)) _),h+(n:ℤ)*l,?_⟩
  have id : t+((n*q:ℕ):ℝ)*α-((h+(n:ℤ)*l:ℤ):ℝ)*p = a+(n:ℝ)*δ-g := by
    push_cast
    unfold g δ
    ring
  rw [id]
  change δ < b-a at hi
  constructor <;> linarith

/-- Uniform hitting for an irrational rotation, expressed using real lifts. -/
lemma rotation {α : ℝ} (irr : ∀ i : ℕ, 0 < i → ∀ z : ℤ, (i:ℝ)*α ≠ z)
    (m : ℕ) (hm : 0 < m) (a b : ℝ) (hab : a < b) :
    ∃ K : ℕ, ∀ t : ℝ, ∃ j ≤ K, ∃ z : ℤ,
      a < t+(j:ℝ)*α-z*m ∧ t+(j:ℝ)*α-z*m < b := by
  have mp : 0 < (m:ℝ) := by positivity
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hab) mp)
  obtain ⟨q,hq,_,e⟩ := Real.exists_nat_abs_mul_sub_round_le α (show 0 < N+1 by omega)
  let z := round ((q:ℝ)*α)
  have small : |(q:ℝ)*α-z| * m < b-a := by
    apply (lt_div_iff₀ mp).mp
    refine lt_of_le_of_lt e (lt_of_le_of_lt ?_ hN)
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rcases lt_or_gt_of_ne (irr q hq z) with left|right
  · rw [abs_of_neg (by linarith)] at small
    obtain ⟨K,H⟩ := cross (α:=-α) (a:=-b) (b:=-a) mp (q*m) (-z)
      (by push_cast; nlinarith only [mul_lt_mul_of_pos_right left mp])
      (by push_cast; linarith only [small])
    refine ⟨K,fun t => ?_⟩
    obtain ⟨j,hj,w,h₁,h₂⟩ := H (-t)
    exact ⟨j,hj,-w,by push_cast; linarith,by push_cast; linarith⟩
  · rw [abs_of_pos (by linarith)] at small
    exact cross mp (q*m) z
      (by push_cast; nlinarith only [mul_lt_mul_of_pos_right right mp])
      (by push_cast; linarith only [small])

/-- Choose an interior jump and a longer return. Both the return length
and the number of steps after the jump are multiples of d. -/
lemma cut_return {α : ℝ} (irr : ∀ i : ℕ, 0 < i → ∀ z : ℤ, (i:ℝ)*α ≠ z)
    {m d : ℕ} (hm : 0 < m) (hd : 0 < d) {a b : ℝ} (hab : a < b) :
    ∃ (t : ℝ) (i n : ℕ) (w z : ℤ), i < n ∧ d ∣ n ∧ d ∣ n-1-i ∧
      a < t ∧ t < b ∧ a < t+n*α-w*m ∧ t+n*α-w*m < b ∧ t+i*α = z := by
  have ir : ∀ i : ℕ, 0 < i → ∀ z : ℤ, (i:ℝ)*(d*α) ≠ z := by
    intro i hi z h
    apply irr (i*d) (Nat.mul_pos hi hd) z
    push_cast
    rwa [mul_assoc]
  have neg : ∀ i : ℕ, 0 < i → ∀ z : ℤ, (i:ℝ)*(-(d*α)) ≠ z := by
    intro i hi z h
    exact ir i hi (-z) (by push_cast; linarith)
  obtain ⟨_,r⟩ := rotation neg m hm a b hab
  obtain ⟨j,_,v,lo,up⟩ := r (α-d*α)
  let t := α-d*α+(j:ℝ)*(-(d*α))-v*m
  let q := (j+1)*d
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨_,s⟩ := rotation ir m hm a b hab
  obtain ⟨k,_,w,lt,gt⟩ := s (t+q*α)
  refine ⟨t,q-1,q+k*d,w,-v*m,by omega,dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _),?_,
    lo,up,?_,?_,?_⟩
  · rw [show q+k*d-1-(q-1) = k*d by omega]
    exact dvd_mul_left _ _
  · push_cast
    linarith only [lt]
  · push_cast
    linarith only [gt]
  · rw [Nat.cast_sub hq]
    unfold t q
    push_cast
    ring

/-- The multiplier becomes periodic, including for even moduli. -/
lemma powers (m : ℕ) [NeZero m] :
    ∃ L d : ℕ, 0 < d ∧ ∀ j ≥ L, ∀ n : ℕ, d ∣ n →
      (2 : ZMod m)^j * 2^n = 2^j := by
  obtain ⟨i,j,neq,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (2:ZMod m)^n)
  obtain ⟨L,d,hd,e⟩ : ∃ L d : ℕ, 0 < d ∧ (2:ZMod m)^(L+d) = 2^L := by
    rcases lt_or_gt_of_ne neq with lt|gt
    · exact ⟨i,j-i,by omega,by rw [show i+(j-i) = j by omega]; exact eq.symm⟩
    · exact ⟨j,i-j,by omega,by rw [show j+(i-j) = i by omega]; exact eq⟩
  refine ⟨L,d,hd,?_⟩
  rintro k hk _ ⟨r,rfl⟩
  have step : (2:ZMod m)^k * 2^d = 2^k := by
    rw [← pow_add,show k+d = L+d+(k-L) by omega,pow_add,e,← pow_add]
    rw [show L+(k-L) = k by omega]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,pow_add, ← mul_assoc,ih,step]

/-- The inhomogeneous term for the update z ↦ 2z + ⌊t⌋.
Splitting after n steps gives an affine map on residues. -/
lemma split_time {m : ℕ} {α : ℝ} (B : ℝ → ℕ → ZMod m)
    (h₀ : ∀ t, B t 0 = 0)
    (h₁ : ∀ t (j : ℕ), B t (j+1) = 2*B t j + (⌊t+(j:ℝ)*α⌋ : ℤ))
    (t : ℝ) (n j : ℕ) :
    B t (n+j) = (2:ZMod m)^j*B t n + B (t+n*α) j := by
  induction j with
  | zero => simp [h₀]
  | succ j ih =>
    rw [← Nat.add_assoc,h₁,ih,h₁,pow_succ]
    rw [show t+((n+j:ℕ):ℝ)*α = t+n*α+j*α by push_cast; ring]
    ring

lemma shift {m : ℕ} {α : ℝ} (B : ℝ → ℕ → ZMod m)
    (h₀ : ∀ t, B t 0 = 0)
    (h₁ : ∀ t (j : ℕ), B t (j+1) = 2*B t j + (⌊t+(j:ℝ)*α⌋ : ℤ))
    (t : ℝ) (w : ℤ) (n : ℕ) :
    B (t+w) n = B t n + ((2:ZMod m)^n-1)*w := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    rw [h₁,h₁,ih,pow_succ,show t+w+n*α = t+n*α+w by ring,Int.floor_add_intCast]
    push_cast
    ring

lemma periodic {m : ℕ} {α : ℝ} (B : ℝ → ℕ → ZMod m)
    (h₀ : ∀ t, B t 0 = 0)
    (h₁ : ∀ t (j : ℕ), B t (j+1) = 2*B t j + (⌊t+(j:ℝ)*α⌋ : ℤ))
    (t : ℝ) (w : ℤ) (n : ℕ) :
    B (t-w*m) n = B t n := by
  convert shift B h₀ h₁ t (-w*m) n using 1
  · push_cast
    rw [neg_mul,sub_eq_add_neg]
  · push_cast
    simp

lemma stable_right {m : ℕ} {α : ℝ} (B : ℝ → ℕ → ZMod m)
    (h₀ : ∀ t, B t 0 = 0)
    (h₁ : ∀ t (j : ℕ), B t (j+1) = 2*B t j + (⌊t+(j:ℝ)*α⌋ : ℤ))
    (t : ℝ) (n : ℕ) :
    ∃ b : ℝ, t < b ∧ ∀ u : ℝ, t ≤ u → u < b → B u n = B t n := by
  induction n with
  | zero => exact ⟨t+1,by linarith,fun u _ _ => by rw [h₀,h₀]⟩
  | succ n ih =>
    obtain ⟨b,hb,same⟩ := ih
    have upper := Int.lt_floor_add_one (t+(n:ℝ)*α)
    refine ⟨min b (↑⌊t+(n:ℝ)*α⌋+1-n*α),lt_min hb (by linarith),?_⟩
    intro u hu hu'
    obtain ⟨ub,up⟩ := lt_min_iff.mp hu'
    have f : ⌊u+n*α⌋ = ⌊t+n*α⌋ := Int.floor_eq_iff.mpr
      ⟨by linarith [Int.floor_le (t+n*α)],by linarith⟩
    rw [h₁,h₁,same u hu ub,f]

lemma distinct_cuts {α t : ℝ}
    (irr : ∀ i : ℕ, 0 < i → ∀ z : ℤ, (i:ℝ)*α ≠ z)
    {i j : ℕ} {z w : ℤ} (hi : t+(i:ℝ)*α = z) (hj : t+(j:ℝ)*α = w) : i = j := by
  by_contra h
  rcases lt_or_gt_of_ne h with lt|gt
  · apply irr (j-i) (by omega) (w-z)
    rw [Nat.cast_sub lt.le]
    push_cast
    linarith
  · apply irr (i-j) (by omega) (z-w)
    rw [Nat.cast_sub gt.le]
    push_cast
    linarith

/-- Moving across a single discontinuity changes the output by
the weight of precisely that digit. -/
lemma jump {m : ℕ} {α : ℝ} (B : ℝ → ℕ → ZMod m)
    (h₀ : ∀ t, B t 0 = 0)
    (h₁ : ∀ t (j : ℕ), B t (j+1) = 2*B t j + (⌊t+(j:ℝ)*α⌋ : ℤ))
    (irr : ∀ i : ℕ, 0 < i → ∀ z : ℤ, (i:ℝ)*α ≠ z)
    {t : ℝ} {i : ℕ} {z : ℤ} (cut : t+(i:ℝ)*α = z) (n : ℕ) :
    ∃ a : ℝ, a < t ∧ ∀ u : ℝ, a < u → u < t →
      B t n = B u n + if i < n then 2^(n-1-i) else 0 := by
  induction n with
  | zero => exact ⟨t-1,by linarith,fun u _ _ => by simp [h₀]⟩
  | succ n ih =>
    obtain ⟨a,ha,h⟩ := ih
    by_cases eq : n = i
    · subst n
      refine ⟨max a (t-1),max_lt ha (by linarith),?_⟩
      intro u hu hu'
      obtain ⟨l,r⟩ := max_lt_iff.mp hu
      have f : ⌊u+i*α⌋ = z-1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      rw [h₁,h₁,cut,Int.floor_intCast,f,h _ l hu']
      simp
      ring
    · have strict : (⌊t+n*α⌋ : ℝ) < t+n*α := by
        refine lt_of_le_of_ne (Int.floor_le _) ?_
        intro e
        exact eq (distinct_cuts irr cut e.symm).symm
      refine ⟨max a (↑⌊t+n*α⌋-n*α),max_lt ha (by linarith),?_⟩
      intro u hu hu'
      obtain ⟨l,r⟩ := max_lt_iff.mp hu
      have f : ⌊u+n*α⌋ = ⌊t+n*α⌋ := Int.floor_eq_iff.mpr
        ⟨by linarith, by linarith [Int.lt_floor_add_one (t+n*α)]⟩
      rw [h₁,h₁,f,h _ l hu']
      by_cases earlier : i < n
      · rw [if_pos earlier,if_pos (show i < n+1 by omega),
          show n+1-1-i = (n-1-i)+1 by omega,pow_succ]
        ring
      · rw [if_neg earlier,if_neg (show ¬ i < n+1 by omega)]
        ring

lemma fill {m : ℕ} [NeZero m] (s : Finset (ZMod m)) (hs : s.Nonempty)
    (c : ZMod m) (first : ∀ x, x+c ∈ s → x ∈ s)
    (second : ∀ x, x+(c-1) ∈ s → x ∈ s) : ∀ x, x ∈ s := by
  have pull (x : ZMod m) (i : ℕ) (h : x+(i:ZMod m)*c ∈ s) : x ∈ s := by
    induction i with
    | zero => simpa using h
    | succ i ih =>
      apply ih
      apply first
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at h
      exact h
  have advance (x : ZMod m) (hx : x ∈ s) : x+1 ∈ s := by
    apply second
    apply pull _ (m-1)
    have hm := NeZero.pos m
    rw [Nat.cast_sub hm,ZMod.natCast_self,Nat.cast_one]
    convert hx using 1
    ring
  obtain ⟨x,hx⟩ := hs
  have all (i : ℕ) : x+(i:ZMod m) ∈ s := by
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact advance _ ih
  intro y
  simpa using all (y-x).val

/-- Pull a hit on the original interval back through a return map.
Maximality forces the starting residue to be in the old set. -/
lemma pull_back {m : ℕ} {α : ℝ} (B : ℝ → ℕ → ZMod m)
    (h₀ : ∀ t, B t 0 = 0)
    (h₁ : ∀ t (j : ℕ), B t (j+1) = 2*B t j + (⌊t+(j:ℝ)*α⌋ : ℤ))
    {L n : ℕ} {g : ZMod m} (s : Finset (ZMod m)) (a b : ℝ) (K : ℕ)
    (wins : ∀ x ∈ s, ∀ t : ℝ, a < t → t < b →
      ∃ j : ℕ, L ≤ j ∧ j ≤ K ∧ 2^j*x+B t j = g)
    (full : ∀ x : ZMod m, ∀ A C : ℝ, A < C → ∀ N : ℕ,
      (∀ y ∈ insert x s, ∀ t : ℝ, A < t → t < C →
        ∃ j : ℕ, L ≤ j ∧ j ≤ N ∧ 2^j*y+B t j = g) → x ∈ s)
    (w : ℤ) (period : ∀ j ≥ L, (2:ZMod m)^j*2^n = 2^j)
    (c : ZMod m) (A C : ℝ) (small : A < C)
    (window : ∀ t : ℝ, A < t → t < C → a < t ∧ t < b ∧
      a < t+n*α-w*m ∧ t+n*α-w*m < b ∧
      ∀ j ≥ L, (2:ZMod m)^j*B t n = 2^j*c) :
    ∀ x, x+c ∈ s → x ∈ s := by
  intro x hx
  apply full x A C small (n+K)
  intro y hy t tl tu
  obtain ⟨at',tb,lo,up,trans⟩ := window t tl tu
  rcases mem_insert.mp hy with eq | old
  · subst y
    obtain ⟨j,hj,hk,hit⟩ := wins _ hx _ lo up
    refine ⟨n+j,by omega,by omega,?_⟩
    rw [periodic B h₀ h₁] at hit
    rw [split_time B h₀ h₁, Nat.add_comm n j, pow_add, period j hj, trans j hj]
    rw [mul_add,add_assoc] at hit
    exact hit
  · obtain ⟨j,hj,hk,hit⟩ := wins y old t at' tb
    exact ⟨j,hj,by omega,hit⟩

set_option maxHeartbeats 600000 in
/-- On some open interval one common time bound works for every residue.
Choose an interval working for as many residues as possible. Two smaller
intervals straddling a cut give translations differing by one as far as
all hits at times ≥ L are concerned. -/
lemma maximal_interval {m : ℕ} {α : ℝ} (B : ℝ → ℕ → ZMod m)
    (h₀ : ∀ t, B t 0 = 0)
    (h₁ : ∀ t (j : ℕ), B t (j+1) = 2*B t j + (⌊t+(j:ℝ)*α⌋ : ℤ))
    [NeZero m] (irr : ∀ i : ℕ, 0 < i → ∀ z : ℤ, (i:ℝ)*α ≠ z) (g : ZMod m) :
    ∃ a b : ℝ, a < b ∧ ∃ K : ℕ, ∀ x : ZMod m, ∀ t : ℝ, a < t → t < b →
      ∃ j ≤ K, 2^j*x+B t j = g := by
  classical
  obtain ⟨L,d,hd,hpow⟩ := powers m
  let good (s : Finset (ZMod m)) := ∃ a b : ℝ, a < b ∧ ∃ K : ℕ,
    ∀ x ∈ s, ∀ t : ℝ, a < t → t < b →
      ∃ j : ℕ, L ≤ j ∧ j ≤ K ∧ 2^j*x+B t j = g
  let choices := univ.filter good
  let r := (B 0 L-g).val
  have seed : {-(r:ZMod m)} ∈ choices := by
    obtain ⟨b,hb,stable⟩ := stable_right B h₀ h₁ r L
    refine mem_filter.mpr ⟨mem_univ _,(r:ℝ),b,hb,L,?_⟩
    intro x hx t lo up
    rw [mem_singleton] at hx
    refine ⟨L,le_rfl,le_rfl,?_⟩
    have e := shift B h₀ h₁ 0 (r:ℤ) L
    rw [Int.cast_natCast,zero_add,Int.cast_natCast] at e
    rw [hx,stable t lo.le up,e]
    have val : (r:ZMod m) = B 0 L-g := ZMod.natCast_zmod_val _
    rw [val]
    ring
  obtain ⟨s,hs,mx⟩ := exists_max_image choices Finset.card ⟨_,seed⟩
  have non : s.Nonempty := card_pos.mp (by
    have := mx _ seed
    rw [card_singleton] at this
    omega)
  obtain ⟨a,b,ab,K,wins⟩ := (mem_filter.mp hs).2
  have full : ∀ x : ZMod m, ∀ A C : ℝ, A < C → ∀ N : ℕ,
      (∀ y ∈ insert x s, ∀ t : ℝ, A < t → t < C →
        ∃ j : ℕ, L ≤ j ∧ j ≤ N ∧ 2^j*y+B t j = g) → x ∈ s := by
    intro x A C lt N win
    have le := mx (insert x s) (mem_filter.mpr ⟨mem_univ _,A,C,lt,N,win⟩)
    by_contra no
    rw [card_insert_of_notMem no] at le
    omega
  obtain ⟨t,i,n,w,z,hin,hn,he,ta,tb,l,r',cut⟩ :=
    cut_return irr (NeZero.pos m) hd ab
  have pull := pull_back B h₀ h₁ s a b K wins full w (fun j h => hpow j h n hn)
  have right : ∀ x, x+B t n ∈ s → x ∈ s := by
    obtain ⟨c,tc,H⟩ := stable_right B h₀ h₁ t n
    refine pull (B t n) t (min c (min b (b-n*α+w*m)))
      (lt_min tc (lt_min tb (by linarith))) ?_
    intro u lu uu
    obtain ⟨uc,rest⟩ := lt_min_iff.mp uu
    obtain ⟨ub,ub'⟩ := lt_min_iff.mp rest
    exact ⟨by linarith,ub,by linarith,by linarith,fun j _ => by rw [H u lu.le uc]⟩
  have left : ∀ x, x+(B t n-1) ∈ s → x ∈ s := by
    obtain ⟨c,ct,H⟩ := jump B h₀ h₁ irr cut n
    refine pull (B t n-1) (max c (max a (a-n*α+w*m))) t
      (max_lt ct (max_lt ta (by linarith))) ?_
    intro u lu uu
    obtain ⟨cu,rest⟩ := max_lt_iff.mp lu
    obtain ⟨au,au'⟩ := max_lt_iff.mp rest
    refine ⟨au,by linarith,by linarith,by linarith,?_⟩
    intro j hj
    rw [H u cu uu,if_pos hin,mul_sub,mul_add,hpow j hj _ he,mul_one,add_sub_cancel_right]
  refine ⟨a,b,ab,K,?_⟩
  intro x u lo up
  obtain ⟨j,_,hj,h⟩ := wins x (fill s non _ right left x) u lo up
  exact ⟨j,hj,h⟩

lemma cover {m : ℕ} {α : ℝ} (B : ℝ → ℕ → ZMod m)
    (h₀ : ∀ t, B t 0 = 0)
    (h₁ : ∀ t (j : ℕ), B t (j+1) = 2*B t j + (⌊t+(j:ℝ)*α⌋ : ℤ))
    [NeZero m] (irr : ∀ i : ℕ, 0 < i → ∀ z : ℤ, (i:ℝ)*α ≠ z) (g : ZMod m) :
    ∃ K : ℕ, ∀ x : ZMod m, ∀ t : ℝ, ∃ j ≤ K, 2^j*x+B t j = g := by
  obtain ⟨a,b,lt,K,hit⟩ := maximal_interval B h₀ h₁ irr g
  obtain ⟨N,reach⟩ := rotation irr m (NeZero.pos m) _ _ lt
  refine ⟨N+K,fun x t => ?_⟩
  obtain ⟨n,hn,w,l,u⟩ := reach t
  obtain ⟨j,hj,h⟩ := hit (2^n*x+B t n) _ l u
  rw [periodic B h₀ h₁] at h
  refine ⟨n+j,by omega,?_⟩
  rw [split_time B h₀ h₁,pow_add]
  convert h using 1
  ring

lemma irrational_digit : ∀ i : ℕ, 0 < i → ∀ z : ℤ,
    (i:ℝ)*(Real.log 2 / Real.log 10) ≠ z := by
  intro i hi z h
  have h10 := Real.log_pos (show (1:ℝ) < 10 by norm_num)
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have z0 : 0 < (z:ℝ) := h ▸ mul_pos (by positivity) (div_pos h2 h10)
  have zp : 0 < z := by exact_mod_cast z0
  rw [← mul_div_assoc,div_eq_iff h10.ne'] at h
  have lt : 0 < z.toNat := by omega
  have e : (2:ℝ)^i = 10^z.toNat := by
    apply Real.log_injOn_pos (by exact Set.mem_Ioi.mpr (by positivity))
      (by exact Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow,Real.log_pow,show (z.toNat:ℝ) = z by exact_mod_cast Int.toNat_of_nonneg zp.le]
    exact h
  have same : (2:ℕ)^i = 10^z.toNat := by exact_mod_cast e
  have dvd : 5 ∣ (2:ℕ)^i := same.symm ▸
    dvd_trans (by decide : 5 ∣ 10) (dvd_pow_self 10 lt.ne')
  exact (by decide : ¬ (5:ℕ) ∣ 2) ((show Nat.Prime 5 by decide).dvd_of_dvd_pow dvd)

lemma bounds (F : ℕ → ℕ)
    (hF : ∀ x, F x = if ndig (2*x) = ndig x then 2*x else 2*x+1)
    (x k : ℕ) : 2^k*x ≤ F^[k] x ∧ F^[k] x < 2^k*(x+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',hF,pow_succ,mul_right_comm (2^k) 2 x,
      mul_right_comm (2^k) 2 (x+1)]
    split <;> omega

lemma lengths {x y k : ℕ} (hx : 0 < x) (hy : 0 < y)
    (lo : 2^k*x ≤ y) (hi : y < 2^k*(x+1)) :
    ⌊(Real.log y - k*Real.log 2)/Real.log 10 + 1⌋ = (ndig x:ℤ) := by
  have lower : 2^k*10^ndig x ≤ 10*y := by
    have e : 10^ndig x ≤ 10*x := Nat.base_pow_length_digits_le _ _ (by decide) hx.ne'
    calc
      _ ≤ 2^k*(10*x) := Nat.mul_le_mul_left _ e
      _ = 10*(2^k*x) := by ring
      _ ≤ 10*y := Nat.mul_le_mul_left _ lo
  have upper : y < 2^k*10^ndig x := lt_of_lt_of_le hi (Nat.mul_le_mul_left _ (digit_upper x))
  have l := Real.log_le_log (by positivity)
    (show (2:ℝ)^k*10^ndig x ≤ 10*y by exact_mod_cast lower)
  have r := Real.log_lt_log (by positivity)
    (show (y:ℝ) < 2^k*10^ndig x by exact_mod_cast upper)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at l
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at r
  have pos := Real.log_pos (show (1:ℝ) < 10 by norm_num)
  rw [Int.floor_eq_iff,Int.cast_natCast]
  constructor
  · rw [← sub_le_iff_le_add,(le_div_iff₀ pos)]
    linarith
  · rw [add_lt_add_iff_right,div_lt_iff₀ pos]
    linarith

/-- A finite word of digit lengths can be encoded using its final value.
No limiting mantissa, and hence no choice of expansion at a boundary. -/
lemma encoded (F : ℕ → ℕ)
    (hF : ∀ x, F x = if ndig (2*x) = ndig x then 2*x else 2*x+1)
    {x : ℕ} (hx : 0 < x) (K : ℕ) :
    ∃ t : ℝ, ∀ i ≤ K,
      ⌊t+(i:ℝ)*(Real.log 2/Real.log 10)⌋ = (ndig (F^[i] x):ℤ) := by
  refine ⟨Real.log (F^[K] x)/Real.log 10 + 1 - K*(Real.log 2/Real.log 10),?_⟩
  intro i hi
  have pair := bounds F hF (F^[i] x) (K-i)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi] at pair
  convert lengths (lift_pos F hF hx i) (lift_pos F hF hx K) pair.1 pair.2 using 2
  rw [Nat.cast_sub hi]
  ring

lemma lift_z (F : ℕ → ℕ)
    (hF : ∀ x, F x = if ndig (2*x) = ndig x then 2*x else 2*x+1)
    (x : ℕ) : F x - ndig (F x) = 2*(x-ndig x) + ndig x := by
  have eq := lift_eq F hF x
  have bound : ndig x ≤ x := ndig_le_of_lt (Nat.lt_pow_self (by decide : 1 < 10))
  omega

lemma word {m : ℕ} {α : ℝ} (B : ℝ → ℕ → ZMod m)
    (h₀ : ∀ t, B t 0 = 0)
    (h₁ : ∀ t (j : ℕ), B t (j+1) = 2*B t j + (⌊t+(j:ℝ)*α⌋ : ℤ))
    (F : ℕ → ℕ)
    (hF : ∀ x, F x = if ndig (2*x) = ndig x then 2*x else 2*x+1)
    (x K : ℕ) (t : ℝ) (ph : ∀ i ≤ K, ⌊t+(i:ℝ)*α⌋ = (ndig (F^[i] x):ℤ))
    (j : ℕ) (hj : j ≤ K) :
    ((F^[j] x - ndig (F^[j] x) : ℕ) : ZMod m) =
      2^j*((x-ndig x:ℕ):ZMod m) + B t j := by
  induction j with
  | zero => simp [h₀]
  | succ j ih =>
    rw [Function.iterate_succ_apply',lift_z F hF,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,ih (by omega),h₁,ph j (by omega),Int.cast_natCast,pow_succ]
    ring

end DecimalOrbit

open OMA.S_oeis_a322341

theorem OMA.solution : OMA.R_oeis_a322341_R1_H1_R3.H2 := by
  intro F hF m hm
  let : NeZero m := ⟨hm.ne'⟩
  let α := Real.log 2/Real.log 10
  let B (t : ℝ) (n : ℕ) := Nat.rec (motive := fun _ => ZMod m)
    0 (fun j x => 2*x+(⌊t+(j:ℝ)*α⌋ : ℤ)) n
  have h₀ : ∀ t, B t 0 = 0 := fun _ => rfl
  have h₁ : ∀ t (j : ℕ), B t (j+1) = 2*B t j + (⌊t+(j:ℝ)*α⌋ : ℤ) := fun _ _ => rfl
  obtain ⟨K,H⟩ := DecimalOrbit.cover B h₀ h₁ DecimalOrbit.irrational_digit (-(ndig m:ZMod m))
  refine ⟨K,?_⟩
  intro x hx
  obtain ⟨t,code⟩ := DecimalOrbit.encoded F hF hx K
  obtain ⟨j,hj,hit⟩ := H ((x-ndig x : ℕ):ZMod m) t
  refine ⟨j,hj,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add,DecimalOrbit.word B h₀ h₁ F hF x K t code j hj,hit,neg_add_cancel]
