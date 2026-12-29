import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1.H2
-- Credit: @czm111111

-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387034
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383769
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/54b1cb7fbeb5f6c202db5044e3f2b3fe48ef49d3/proofs/oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H1.lean
-- The last-step parity argument adapts @nnkostov via the parent reduction.

/-!
# Paths from the tip by Pascal parity

Use offsets (a,b) from (4s,2s), reflecting in the line y = 2s when
describing the two directions. Only the geometry of the offsets is
reflected, not the board. Depth is 2a-b.

The first input bounds the vertical spread in two columns up to, but
not including, time 3s. It gives a local cone of speed two vertically
and three diagonally. On the fastest diagonal the first three slots
are the first three entries of a Pascal row modulo two. These provide
the straight path at depth zero and a two-edge detour through depths
three and six. The second input is a test on two residue classes of
terminal hits. It suffices to attach the remaining sites. Neither
input refers to paths, or to a translated copy of the board.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1 (mem_nbrs mem_nbrs' knight_mem gen_mono gen_ny mem_gen_succ one_nbr)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2 (speed jump)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1 (birth_iff)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1 (persists)

/-- Two columns of the initial boundary. The endpoint is deliberately excluded. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let s : ℕ := 2^m
    ∀ j : ℕ, j < s → ∀ x y : ℤ, 4*(s:ℤ)-1 ≤ x → x ≤ 4*s → 0 ≤ y →
      (x,y) ∈ gen (2*s+j) → |y-2*(s:ℤ)| ≤ 2*(j:ℤ)

/-- At terminal depth one (respectively two), a hit requires horizontal
offset two (respectively three) modulo four. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let s : ℕ := 2^m
    ∀ x y : ℤ, 0 < y → y < 4*(s:ℤ) → (x,y) ∈ gen (3*s) →
      let a := x-4*(s:ℤ)
      let d := 2*a - |y-2*(s:ℤ)|
      1 ≤ d → d ≤ 2 → a % 4 = d+1

/-- Reflect a predecessor below the horizontal axis into the upper half-plane. -/
lemma move_bounds {x y a b : ℤ} (e : (x,y) ∈ nbrs (a,b)) (hy : 0 ≤ y) (z : ℤ) :
    x-2 ≤ a ∧ |y-z| ≤ |(|b|-z)|+2 ∧ x+|y-z| ≤ a+|(|b|-z)|+3 := by
  have h : |y-z| - |(|b|-z)| ≤ |y-(|b|)| := by
    simpa only [sub_sub_sub_cancel_right] using abs_sub_abs_le_abs_sub (y-z) (|b|-z)
  have h' : |y-(|b|)| ≤ |y-b| := by
    have ha := abs_sub_abs_le_abs_sub y b
    have hb := abs_sub_abs_le_abs_sub b y
    rw [abs_of_nonneg hy] at ha hb
    rw [abs_sub_comm b y] at hb
    exact abs_le.mpr ⟨by omega, ha⟩
  rw [mem_nbrs'] at e
  dsimp only at e
  rcases e with e|e|e|e|e|e|e|e <;>
    (rw [e.2] at h'; norm_num at h'; omega)

lemma speeds {s : ℕ}
    (wall : ∀ j : ℕ, j < s → ∀ x y : ℤ, 4*(s:ℤ)-1 ≤ x → x ≤ 4*s → 0 ≤ y →
      (x,y) ∈ gen (2*s+j) → |y-2*(s:ℤ)| ≤ 2*(j:ℤ))
    (j : ℕ) (hj : j < s) (x y : ℤ) (hx : 4*(s:ℤ)-1 ≤ x) (hy : 0 ≤ y)
    (hit : (x,y) ∈ gen (2*s+j)) :
    |y-2*(s:ℤ)| ≤ 2*(j:ℤ) ∧ x+|y-2*(s:ℤ)| ≤ 4*(s:ℤ)+3*(j:ℤ) := by
  induction j generalizing x y with
  | zero =>
    have h := (speed _ _ hit).1
    simp only [add_zero, Nat.cast_mul, Nat.cast_ofNat] at h
    have := wall 0 hj x y hx (by omega) hy hit
    omega
  | succ j ih =>
    by_cases h : x ≤ 4*(s:ℤ)
    · have := wall _ hj x y hx h hy hit
      omega
    rw [← Nat.add_assoc, mem_gen_succ] at hit
    rcases hit with old | ⟨⟨⟨a,b⟩,live,edge⟩,_⟩
    · have := ih (by omega) x y hx hy old
      omega
    have hb : (a,|b|) ∈ gen (2*s+j) := by
      rcases le_total 0 b with pos | neg
      · rwa [abs_of_nonneg pos]
      · rwa [abs_of_nonpos neg,gen_ny]
    have mv := move_bounds edge hy (2*(s:ℤ))
    have := ih (by omega) a |b| (by omega) (abs_nonneg _) hb
    omega

/-- On either leading diagonal only two incoming moves survive. -/
private lemma fastest {s j : ℕ} {e : ℤ} (sg : e = 1 ∨ e = -1)
    (P : ℤ → ℤ → ℤ × ℤ) (site : ∀ a b, P a b = (4*(s:ℤ)+a,2*(s:ℤ)+e*b))
    (spd : ∀ x y : ℤ, 4*(s:ℤ)-1 ≤ x → 0 ≤ y → (x,y) ∈ gen (2*s+j) →
      |y-2*(s:ℤ)| ≤ 2*(j:ℤ) ∧ x+|y-2*(s:ℤ)| ≤ 4*(s:ℤ)+3*(j:ℤ))
    (a b : ℤ) (ha : 1 ≤ a) (hb : 0 ≤ b) (hs : b+2 ≤ 2*(s:ℤ))
    (line : a+b = 3*((j:ℤ)+1)) :
    P a b ∈ gen (2*s+(j+1)) ↔
      ¬ (P (a-1) (b-2) ∈ gen (2*s+j) ↔ P (a-2) (b-1) ∈ gen (2*s+j)) := by
  let p := P a b
  let q := P (a-1) (b-2)
  let r := P (a-2) (b-1)
  have eq : q ∈ nbrs p := by
    rw [mem_nbrs']
    simp only [q,p,site]
    rcases sg with h|h <;> simp only [h,one_mul,neg_mul] <;> omega
  have er : r ∈ nbrs p := by
    rw [mem_nbrs']
    simp only [r,p,site]
    rcases sg with h|h <;> simp only [h,one_mul,neg_mul] <;> omega
  have ne : q ≠ r := by
    intro h
    have hx := congrArg Prod.fst h
    simp only [q,r,site] at hx
    omega
  have old : p ∉ gen (2*s+j) := by
    intro hit
    simp only [p,site] at hit
    have h := (spd _ _ (by omega) (by rcases sg with h|h <;> simp [h] <;> omega) hit).2
    have hi := le_abs_self ((2*(s:ℤ)+e*b)-2*(s:ℤ))
    have lo := neg_le_abs ((2*(s:ℤ)+e*b)-2*(s:ℤ))
    rcases sg with he|he <;> simp only [he,neg_mul,one_mul] at * <;> omega
  have force : ∀ z ∈ nbrs p, z ∈ gen (2*s+j) → z = q ∨ z = r := by
    rintro ⟨x,y⟩ hz hit
    rw [mem_nbrs'] at hz
    simp only [p,site] at hz
    have h := (spd x y (by omega)
      (by rcases sg with h|h <;> simp only [h,neg_mul,one_mul] at hz <;> omega) hit).2
    have hi := le_abs_self (y-2*(s:ℤ))
    have lo := neg_le_abs (y-2*(s:ℤ))
    simp only [q,r,site,Prod.mk.injEq]
    rcases sg with he|he <;> simp only [he,neg_mul,one_mul] at hz ⊢ <;> omega
  have f : ((nbrs p).filter fun z => z ∈ gen (2*s+j)) =
      (({q,r} : Finset (ℤ × ℤ)).filter fun z => z ∈ gen (2*s+j)) := by
    ext z
    rw [mem_filter, mem_filter, mem_insert, mem_singleton]
    constructor
    · exact fun h => ⟨force z h.1 h.2,h.2⟩
    · rintro ⟨rfl|rfl,h⟩
      · exact ⟨eq,h⟩
      · exact ⟨er,h⟩
  change p ∈ gen (2*s+(j+1)) ↔ ¬ (q ∈ gen (2*s+j) ↔ r ∈ gen (2*s+j))
  rw [← Nat.add_assoc,birth_iff,f,filter_insert,filter_singleton]
  by_cases hq : q ∈ gen (2*s+j) <;> by_cases hr : r ∈ gen (2*s+j) <;>
    simp [old,hq,hr,ne]

/-- The first three slots of the outward edge are the Pascal row
modulo two. We only use the row before the collision instant. -/
lemma slots {s : ℕ} {e : ℤ} (sg : e = 1 ∨ e = -1)
    (P : ℤ → ℤ → ℤ × ℤ) (site : ∀ a b, P a b = (4*(s:ℤ)+a,2*(s:ℤ)+e*b))
    (start : P 0 0 ∈ gen (2*s))
    (wall : ∀ j : ℕ, j < s → ∀ x y : ℤ, 4*(s:ℤ)-1 ≤ x → x ≤ 4*s → 0 ≤ y →
      (x,y) ∈ gen (2*s+j) → |y-2*(s:ℤ)| ≤ 2*(j:ℤ))
    (j : ℕ) (hj : j < s) :
    P j (2*(j:ℤ)) ∈ gen (2*s+j) ∧
    (P (j+1) (2*(j:ℤ)-1) ∈ gen (2*s+j) ↔ j%2=1) ∧
    (P (j+2) (2*(j:ℤ)-2) ∈ gen (2*s+j) ↔ 2 ≤ j%4) := by
  induction j with
  | zero =>
    have blank (a b : ℤ) (ha : 0 < a) : P a b ∉ gen (2*s) := by
      rw [site]
      intro h
      have hh := (speed _ _ h).1
      simp only [Nat.cast_mul,Nat.cast_ofNat] at hh
      omega
    simp only [add_zero,Nat.cast_zero,mul_zero]
    exact ⟨start,iff_of_false (blank _ _ (by omega)) (by decide),
      iff_of_false (blank _ _ (by omega)) (by decide)⟩
  | succ j ih =>
    have hj' : j < s := by omega
    obtain ⟨a,b,c⟩ := ih hj'
    have f := fastest sg P site (speeds wall j hj')
    have blank : P ((j:ℤ)-1) (2*(j:ℤ)+1) ∉ gen (2*s+j) := by
      rw [site]
      intro h
      have hh := (speeds wall j hj' _ _ (by omega)
        (by rcases sg with he|he <;> simp [he] <;> omega) h).1
      obtain ⟨l,r⟩ := abs_le.mp hh
      rcases sg with he|he <;> simp only [he,one_mul,neg_mul] at l r <;> omega
    have z := f ((j:ℤ)+1) (2*(j+1)) (by omega) (by omega) (by omega) (by omega)
    have o := f ((j:ℤ)+2) (2*(j+1)-1) (by omega) (by omega) (by omega) (by omega)
    have t := f ((j:ℤ)+3) (2*(j+1)-2) (by omega) (by omega) (by omega) (by omega)
    push_cast
    constructor
    · rw [z]
      convert (show ¬ (P j (2*(j:ℤ)) ∈ gen (2*s+j) ↔
        P ((j:ℤ)-1) (2*(j:ℤ)+1) ∈ gen (2*s+j)) from fun h => blank (h.mp a)) using 4 <;> ring
    constructor
    · rw [show (j:ℤ)+1+1 = j+2 by ring,o,
          show (j:ℤ)+2-1 = j+1 by ring, show 2*((j:ℤ)+1)-1-2 = 2*j-1 by ring,
          show (j:ℤ)+2-2 = j by ring, show 2*((j:ℤ)+1)-1-1 = 2*j by ring,
          b, iff_true_intro a]
      simp only [iff_true]
      omega
    · rw [show (j:ℤ)+1+2 = j+3 by ring,t,
          show (j:ℤ)+3-1 = j+2 by ring, show 2*((j:ℤ)+1)-2-2 = 2*j-2 by ring,
          show (j:ℤ)+3-2 = j+1 by ring, show 2*((j:ℤ)+1)-2-1 = 2*j-1 by ring,
          c,b]
      omega

private lemma only {p q r : ℤ × ℤ} {t : ℕ}
    (hp : p ∈ gen (t+1) \ gen t) (hq : q ∈ nbrs p) (hr : r ∈ nbrs p)
    (aq : q ∈ gen t) (ar : r ∈ gen t) : q = r := by
  obtain ⟨z, hz⟩ := card_eq_one.mp (one_nbr hp)
  have a := mem_filter.mpr (And.intro hq aq)
  have b := mem_filter.mpr (And.intro hr ar)
  rw [hz, mem_singleton] at a b
  exact a.trans b.symm

/-- Once an occupied neighbour exists, a site which is ever hit must
already be hit by the following instant. -/
private lemma by_next {p q : ℤ × ℤ} {t u : ℕ} (hp : p ∈ gen t)
    (edge : p ∈ nbrs q) (hq : q ∈ gen u) : q ∈ gen (t+1) := by
  induction u with
  | zero => exact persists (by omega : 0 ≤ t+1) hq
  | succ u ih =>
    by_cases old : q ∈ gen u
    · exact ih old
    by_cases le : u ≤ t
    · exact persists (by omega : u+1 ≤ t+1) hq
    have born : q ∈ gen (u+1) \ gen u := mem_sdiff.mpr ⟨hq, old⟩
    rw [birth_iff]
    refine Or.inr (card_eq_one.mpr ⟨p, ?_⟩)
    ext r
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hr, ar⟩
      exact only born hr edge (persists (by omega : t ≤ u) ar) (persists (by omega : t ≤ u) hp)
    · rintro rfl
      exact ⟨edge, hp⟩

private lemma parity {p : ℤ × ℤ} {t : ℕ} (hp : p ∈ gen (t+1) \ gen t) :
    (p.1 + p.2) % 2 = ((t:ℤ)+1) % 2 := by
  induction t generalizing p with
  | zero =>
    obtain ⟨q, hq⟩ := card_eq_one.mp (one_nbr hp)
    have h : q ∈ (nbrs p).filter (fun a => a ∈ gen 0) := by rw [hq]; simp
    obtain ⟨hn, ha⟩ := mem_filter.mp h
    simp only [gen, mem_singleton] at ha
    subst q
    rw [mem_nbrs'] at hn
    dsimp at hn
    omega
  | succ t ih =>
    obtain ⟨q, hq⟩ := card_eq_one.mp (one_nbr hp)
    have h : q ∈ (nbrs p).filter (fun a => a ∈ gen (t+1)) := by rw [hq]; simp
    obtain ⟨hn, ha⟩ := mem_filter.mp h
    have hb : q ∉ gen t := fun hqt =>
      (mem_sdiff.mp hp).2 (by_next hqt hn (mem_sdiff.mp hp).1)
    have he := ih (mem_sdiff.mpr ⟨ha,hb⟩)
    rw [mem_nbrs'] at hn
    rcases hn with h|h|h|h|h|h|h|h <;> omega

private lemma extreme_blank {s : ℕ} (hs : 0 < s)
    (wall : ∀ j : ℕ, j < s → ∀ x y : ℤ, 4*(s:ℤ)-1 ≤ x → x ≤ 4*s → 0 ≤ y →
      (x,y) ∈ gen (2*s+j) → |y-2*(s:ℤ)| ≤ 2*(j:ℤ))
    (x y : ℤ) (hy : 0 ≤ y) (hx : x = 4*(s:ℤ)+((s:ℤ)+1))
    (hb : |y-2*(s:ℤ)| = 2*(s:ℤ)-2) : (x,y) ∉ gen (3*s) := by
  intro hit
  have old : (x,y) ∉ gen (2*s+(s-1)) := by
    intro h
    have := (speeds wall (s-1) (by omega) x y (by omega) hy h).2
    omega
  have fresh : (x,y) ∈ gen (2*s+(s-1)+1) \ gen (2*s+(s-1)) :=
    mem_sdiff.mpr ⟨by rwa [show 2*s+(s-1)+1 = 3*s by omega],old⟩
  have he := parity fresh
  dsimp only at he
  rcases le_total 0 (y-2*(s:ℤ)) with h|h
  · rw [abs_of_nonneg h] at hb
    omega
  · rw [abs_of_nonpos h] at hb
    omega

private lemma tip (m : ℕ) :
    (4*(2:ℤ)^m,2*(2:ℤ)^m) ∈ gen (2*2^m) := by
  have h : 0 < (2:ℤ)^m := by positivity
  have a := jump (m+1) 0 (2*(2:ℤ)^m)
  simp only [zero_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, mul_zero, gen,
    mem_singleton, Prod.mk.injEq, true_and, pow_succ] at a
  have first : (4*(2:ℤ)^m,2*(2:ℤ)^m) ∈ gen (2*2^m) := by
    rw [show 4*(2:ℤ)^m = 2*((2:ℤ)^m*2) by ring, mul_comm (2:ℕ) (2^m), a]
    omega
  exact first

/-- Appending a neighbour may cause an immediate reversal. In that
case end the path at the previous vertex instead. -/
private lemma extend {V : ℤ × ℤ → Prop} {o p q : ℤ × ℤ}
    (path : ∃ (n : ℕ) (f : ℕ → ℤ × ℤ), f 0 = o ∧ f n = p ∧
      (∀ i ≤ n, V (f i)) ∧ (∀ i < n, f (i+1) ∈ nbrs (f i)) ∧
      ∀ i, i+2 ≤ n → f (i+2) ≠ f i)
    (mem : V q) (e : q ∈ nbrs p) :
    ∃ (n : ℕ) (f : ℕ → ℤ × ℤ), f 0 = o ∧ f n = q ∧
      (∀ i ≤ n, V (f i)) ∧ (∀ i < n, f (i+1) ∈ nbrs (f i)) ∧
      ∀ i, i+2 ≤ n → f (i+2) ≠ f i := by
  obtain ⟨n,f,st,en,m,a,b⟩ := path
  by_cases back : 0 < n ∧ q = f (n-1)
  · exact ⟨n-1,f,st,back.2.symm,fun i hi => m i (by omega),
      fun i hi => a i (by omega),fun i hi => b i (by omega)⟩
  let g (i : ℕ) := if i ≤ n then f i else q
  have g1 {i : ℕ} (h : i ≤ n) : g i = f i := if_pos h
  have g2 : g (n+1) = q := if_neg (by omega)
  refine ⟨n+1,g,(g1 (Nat.zero_le _)).trans st,g2,?_,?_,?_⟩
  · intro i hi
    by_cases h : i ≤ n
    · rw [g1 h]
      exact m i h
    · rwa [show i = n+1 by omega,g2]
  · intro i hi
    by_cases h : i < n
    · rw [g1 (by omega : i+1 ≤ n),g1 (by omega : i ≤ n)]
      exact a i h
    · rwa [show i = n by omega,g2,g1 le_rfl,en]
  · intro i hi
    rw [g1 (by omega : i ≤ n)]
    by_cases h : i+2 ≤ n
    · rw [g1 h]
      exact b i h
    · rw [show i+2 = n+1 by omega,g2,show i = n-1 by omega]
      exact fun he => back ⟨by omega,he⟩

private lemma link {s : ℕ} {e : ℤ} (sg : e = 1 ∨ e = -1)
    (P : ℤ → ℤ → ℤ × ℤ) (site : ∀ a b, P a b = (4*(s:ℤ)+a,2*(s:ℤ)+e*b))
    {a b c d : ℤ} (step : (c = a+1 ∧ d = b+2) ∨ (c = a+2 ∧ d = b+1) ∨
      (c = a-2 ∧ d = b+1) ∨ (c = a-1 ∧ d = b+2) ∨ (c = a+1 ∧ d = b-2)) :
    P c d ∈ nbrs (P a b) := by
  rw [mem_nbrs']
  simp only [site]
  rcases step with h|h|h|h|h <;> rcases sg with he|he <;>
    simp only [he,neg_mul,one_mul] <;> omega

set_option maxHeartbeats 1000000 in
/-- The first three entries on the leading edge supply a path at
depth zero and detours to the sixth level every four steps. -/
private lemma route {s : ℕ} (hs : 16 ≤ s) (div : s % 4 = 0)
    {e : ℤ} (sg : e = 1 ∨ e = -1)
    (P : ℤ → ℤ → ℤ × ℤ) (site : ∀ a b, P a b = (4*(s:ℤ)+a,2*(s:ℤ)+e*b))
    (start : P 0 0 ∈ gen (2*s))
    (wall : ∀ j : ℕ, j < s → ∀ x y : ℤ, 4*(s:ℤ)-1 ≤ x → x ≤ 4*s → 0 ≤ y →
      (x,y) ∈ gen (2*s+j) → |y-2*(s:ℤ)| ≤ 2*(j:ℤ))
    (a b : ℤ) (hb : 0 ≤ b) (bb : b < 2*(s:ℤ)) (lo : 0 ≤ 2*a-b) (hi : 2*a-b ≤ 4)
    (hit : P a b ∈ gen (3*s)) (res : 1 ≤ 2*a-b → 2*a-b ≤ 2 → a%4 = 2*a-b+1) :
    ∃ (n : ℕ) (p : ℕ → ℤ × ℤ), p 0 = P 0 0 ∧ p n = P a b ∧
      (∀ i ≤ n, p i ∈ gen (3*s) ∧ 0 < (p i).2 ∧ (p i).2 < 4*(s:ℤ) ∧
        0 ≤ 2*((p i).1 - 4*(s:ℤ)) - |(p i).2 - 2*(s:ℤ)| ∧
        2*((p i).1 - 4*(s:ℤ)) - |(p i).2 - 2*(s:ℤ)| ≤ 6) ∧
      (∀ i < n, p (i+1) ∈ nbrs (p i)) ∧ ∀ i, i+2 ≤ n → p (i+2) ≠ p i := by
  let V (q : ℤ × ℤ) := q ∈ gen (3*s) ∧ 0 < q.2 ∧ q.2 < 4*(s:ℤ) ∧
    0 ≤ 2*(q.1-4*(s:ℤ)) - |q.2-2*(s:ℤ)| ∧ 2*(q.1-4*(s:ℤ)) - |q.2-2*(s:ℤ)| ≤ 6
  let R (z : ℤ × ℤ) := ∃ (n : ℕ) (p : ℕ → ℤ × ℤ), p 0 = P 0 0 ∧ p n = z ∧
    (∀ i ≤ n, V (p i)) ∧ (∀ i < n, p (i+1) ∈ nbrs (p i)) ∧
    ∀ i, i+2 ≤ n → p (i+2) ≠ p i
  change R (P a b)
  have step {a b c d : ℤ} (h : R (P a b)) (ok : V (P c d))
      (delta : (c = a+1 ∧ d = b+2) ∨ (c = a+2 ∧ d = b+1) ∨
      (c = a-2 ∧ d = b+1) ∨ (c = a-1 ∧ d = b+2) ∨ (c = a+1 ∧ d = b-2)) :
      R (P c d) := extend h ok (link sg P site delta)
  have valid (x y : ℤ) (hy : 0 ≤ y) (hy' : y < 2*(s:ℤ)) (l : 0 ≤ 2*x-y)
      (r : 2*x-y ≤ 6) (live : P x y ∈ gen (3*s)) : V (P x y) := by
    refine ⟨live,?_⟩
    have h : |2*(s:ℤ)+e*y-2*s| = y := by
      rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hy]
      rcases sg with h|h <;> simp [h]
    simp only [site,h]
    rcases sg with he|he <;> simp only [he,neg_mul,one_mul] <;> omega
  have good := valid a b hb bb lo (by omega) hit
  have row := slots sg P site start wall
  have ray (n : ℕ) (hn : n < s) : R (P n (2*(n:ℤ))) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,mul_zero]
      have h := valid 0 0 (by omega) (by omega) (by omega) (by omega)
        (persists (by omega : 2*s ≤ 3*s) start)
      exact ⟨0,fun _ => P 0 0,rfl,rfl,fun _ _ => h,by intros; omega,by intros; omega⟩
    | succ n ih =>
      apply step (ih (by omega))
      · exact valid _ _ (by omega) (by omega) (by omega) (by omega)
          (persists (by omega : 2*s+(n+1) ≤ 3*s) (row _ hn).1)
      · omega
  have spur (k : ℕ) (hk : k%4 = 0) (hk' : k+4 ≤ s) :
      R (P ((k:ℤ)+4) (2*(k:ℤ)+2)) := by
    have m1 := (row (k+1) (by omega)).2.1.mpr (by omega)
    have m2 := (row (k+2) (by omega)).2.2.mpr (by omega)
    push_cast at m1 m2
    rw [show (k:ℤ)+1+1 = k+2 by ring,show 2*((k:ℤ)+1)-1 = 2*k+1 by ring] at m1
    rw [show (k:ℤ)+2+2 = k+4 by ring,show 2*((k:ℤ)+2)-2 = 2*k+2 by ring] at m2
    have h1 := valid _ _ (by omega) (by omega) (by omega) (by omega)
      (persists (by omega : 2*s+(k+1) ≤ 3*s) m1)
    have h2 := valid _ _ (by omega) (by omega) (by omega) (by omega)
      (persists (by omega : 2*s+(k+2) ≤ 3*s) m2)
    exact step (step (ray k (by omega)) h1 (by omega)) h2 (by omega)
  by_cases z : 2*a-b = 0
  · have h := ray a.toNat (by omega)
    rwa [show (a.toNat:ℤ) = a by omega,show 2*a = b by omega] at h
  by_cases three : 2*a-b = 3
  · exact step (ray (a-2).toNat (by omega)) good (by omega)
  by_cases four : 2*a-b = 4
  · by_cases ex : a = (s:ℤ)+1
    · have xx := good.2.1
      simp only [site] at hit xx
      have h : |2*(s:ℤ)+e*b-2*s| = b := by
        rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hb]
        rcases sg with h|h <;> simp [h]
      exact (extreme_blank (by omega) wall _ _ (by omega) (by omega) (by omega) hit).elim
    exact step (ray (a-1).toNat (by omega)) good (by omega)
  have rem := res (by omega) (by omega)
  exact step (spur (a-(2*a-b+1)).toNat (by omega) (by omega)) good (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro hw hr m hm x y hy hy' lo hi hit
  let s : ℕ := 2^m
  have hs : 16 ≤ s := by
    change 2^4 ≤ (2:ℕ)^m
    exact Nat.pow_le_pow_right (by decide) hm
  have div : s%4 = 0 := Nat.mod_eq_zero_of_dvd
    (show (2:ℕ)^2 ∣ 2^m from pow_dvd_pow 2 (by omega))
  have cast : (2:ℤ)^m = (s:ℤ) := by simp [s]
  rw [cast] at hy' lo hi ⊢
  let a := x-4*(s:ℤ)
  let b := |y-2*(s:ℤ)|
  let e : ℤ := if 2*(s:ℤ) ≤ y then 1 else -1
  let P (u v : ℤ) := (4*(s:ℤ)+u,2*(s:ℤ)+e*v)
  have sg : e = 1 ∨ e = -1 := by unfold e; split <;> simp
  have en : P a b = (x,y) := by
    simp only [P,a,b,e,Prod.mk.injEq]
    split
    · rw [abs_of_nonneg (by omega),one_mul]
      omega
    · rw [abs_of_nonpos (by omega),neg_mul,one_mul]
      omega
  have bd : b < 2*(s:ℤ) := abs_lt.mpr ⟨by omega,by omega⟩
  have st : P 0 0 = (4*(s:ℤ),2*(s:ℤ)) := by simp [P]
  have start : P 0 0 ∈ gen (2*s) := by
    rw [st,← cast]
    exact tip m
  have path := route hs div sg P (fun _ _ => rfl) start (hw m hm) a b (abs_nonneg _)
    bd lo hi (by rw [en]; exact hit) (hr m hm x y hy hy' hit)
  rw [en,st] at path
  exact path

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
