import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @czm111111

-- Source: https://oeis.org/A322051
-- Source: https://oeis.org/A319018
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387420
-- The leading-column and diagonal XOR recursions in the earlier
-- reductions motivate the alternating pattern used here.

/-!
# Recovering the speed bound from the board two steps before T

Take T dyadic. Write F for the births at time T-2. Around a possible
birth p at T the centre and its eight neighbours are empty at T-2.
The first two hypotheses test which members of F can be seen through
this region and whether contacts with the older board interfere.
The last one gives the two leading faces of F.

Measure offsets (u,v) inward from (2T,T). A neighbour with exactly
one contact with the two faces has u+v odd and at least three.
Its remaining test is just u = 2, u = 6, or the small diagonal band
u+v ≤ 9 with v ≤ u-3. Away from v = 0 there cannot be a singleton
of this pattern around the centre. Hence every birth at T strictly
to the right of x = T has absolute height T. Later births have an
unbroken lineage back to T, giving the speed bound.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1 (mem_nbrs' one_nbr mem_gen_succ gen_mono gen_ny)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1 (parent)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2 (speed)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1 (birth_iff)

/-- Visibility. The two-step neighbourhood of an empty star sees
only leading faces of the most recent layer. -/
def H1 : Prop :=
  ∀ m n : ℕ, 4 ≤ m → n+3 = 2^(m+1) →
    let T : ℤ := n+3
    ∀ x y : ℤ, T < x → x ≤ 2*T → 0 ≤ y → y ≠ T → x+y ≤ 3*T →
      (x,y) ∉ gen (n+1) → (∀ q ∈ nbrs (x,y), q ∉ gen (n+1)) →
      ∀ q ∈ nbrs (x,y), ∀ z ∈ nbrs q, z ∈ gen (n+1) \ gen n →
        z.1 = 2*T-4 ∨ z.1+z.2 = 3*T-6

/-- Separation. A neighbour of the star centre touching a new
leading cell has no contact with the older board. -/
def H2 : Prop :=
  ∀ m n : ℕ, 4 ≤ m → n+3 = 2^(m+1) →
    let T : ℤ := n+3
    ∀ x y : ℤ, T < x → x ≤ 2*T → 0 ≤ y → y ≠ T → x+y ≤ 3*T →
      (x,y) ∉ gen (n+1) → (∀ q ∈ nbrs (x,y), q ∉ gen (n+1)) →
      ∀ q ∈ nbrs (x,y), ∀ z ∈ nbrs q, z ∈ gen (n+1) \ gen n →
        (z.1 = 2*T-4 ∨ z.1+z.2 = 3*T-6) → ∀ w ∈ nbrs q, w ∉ gen n

/-- Alternating sites on the leading column and the leading diagonal. -/
def H3 : Prop :=
  ∀ m n : ℕ, 4 ≤ m → n+3 = 2^(m+1) →
    let T : ℤ := n+3
    ∀ u v : ℤ, u = 4 ∨ u+v = 6 →
      ((2*T-u,T-v) ∈ gen (n+1) \ gen n ↔
        (u = 4 ∧ v % 4 = 2 ∧ 2 ≤ v ∧ v ≤ 2*T-2) ∨
        (u+v = 6 ∧ u % 2 = 0 ∧ 4 ≤ u ∧ u ≤ T+2))

set_option maxHeartbeats 1000000 in
/-- Characterize a single contact with the alternating faces. -/
lemma single {T u v : ℤ} (ht : 32 ≤ T) (he : T % 2 = 0)
    (hu : u ≤ T+1) (hv : v ≤ T+2) (M F : ℤ → ℤ → Prop)
    (km : ∀ i j, M i j ↔ ((i = 1 ∨ i = -1) ∧ (j = 2 ∨ j = -2)) ∨ ((i = 2 ∨ i = -2) ∧ (j = 1 ∨ j = -1)))
    (kf : ∀ a b, F a b ↔ (a = 4 ∧ b % 4 = 2 ∧ 2 ≤ b ∧ b ≤ 2*T-2) ∨
      (a+b = 6 ∧ a % 2 = 0 ∧ 4 ≤ a ∧ a ≤ T+2)) :
    (∃ i j, M i j ∧ F (u+i) (v+j) ∧
      ∀ k l, M k l → F (u+k) (v+l) → k = i ∧ l = j) ↔
      (u+v)%2 = 1 ∧ 3 ≤ u+v ∧ (u = 2 ∨ u = 6 ∨ (u+v ≤ 9 ∧ v ≤ u-3)) := by
  constructor
  · rintro ⟨i,j,m,f,only⟩
    have bad : ¬ ((u = 3 ∨ u = 5) ∧ v % 4 = 0 ∧ 4 ≤ v) := by
      intro e
      have top := only (4-u) 2 ((km _ _).mpr (by omega))
        ((kf _ _).mpr (by left; omega))
      have bot := only (4-u) (-2) ((km _ _).mpr (by omega))
        ((kf _ _).mpr (by left; omega))
      omega
    rw [km] at m
    rw [kf] at f
    omega
  · intro good
    obtain ⟨i,j,m,f⟩ : ∃ i j, M i j ∧ F (u+i) (v+j) := by
      rcases good with ⟨odd,lo,h⟩
      by_cases side : (u = 2 ∨ u = 6) ∧ 1 ≤ v
      · by_cases hv' : v%4 = 1
        · exact ⟨4-u,1,(km _ _).mpr (by omega),(kf _ _).mpr (by left; omega)⟩
        · exact ⟨4-u,-1,(km _ _).mpr (by omega),(kf _ _).mpr (by left; omega)⟩
      have band : u+v ≤ 9 ∧ v ≤ u-3 := by omega
      have rows : u+v = 3 ∨ u+v = 5 ∨ u+v = 7 ∨ u+v = 9 := by omega
      by_cases par : u%2 = 0
      · rcases rows with e|e|e|e
        · exact ⟨2,1,(km _ _).mpr (by norm_num),(kf _ _).mpr (by right; omega)⟩
        · exact ⟨2,-1,(km _ _).mpr (by norm_num),(kf _ _).mpr (by right; omega)⟩
        · exact ⟨-2,1,(km _ _).mpr (by norm_num),(kf _ _).mpr (by right; omega)⟩
        · exact ⟨-2,-1,(km _ _).mpr (by norm_num),(kf _ _).mpr (by right; omega)⟩
      · rcases rows with e|e|e|e
        · exact ⟨1,2,(km _ _).mpr (by norm_num),(kf _ _).mpr (by right; omega)⟩
        · exact ⟨-1,2,(km _ _).mpr (by norm_num),(kf _ _).mpr (by right; omega)⟩
        · exact ⟨1,-2,(km _ _).mpr (by norm_num),(kf _ _).mpr (by right; omega)⟩
        · exact ⟨-1,-2,(km _ _).mpr (by norm_num),(kf _ _).mpr (by right; omega)⟩
    have uniq : ∀ i j, M i j → F (u+i) (v+j) →
        ∀ k l, M k l → F (u+k) (v+l) → k = i ∧ l = j := by
      intro i j mi fi k l mk fk
      rw [km] at mi mk
      rw [kf] at fi fk
      rcases fi with f|f <;> rcases fk with g|g <;> omega
    exact ⟨i,j,m,f,uniq _ _ m f⟩

set_option maxHeartbeats 650000 in
/-- No singleton on a second application of the knight rule. -/
lemma paired (a b : ℤ) (ha : 0 ≤ a) (hb : b ≠ 0) (hc : 0 ≤ a+b)
    (M S : ℤ → ℤ → Prop)
    (km : ∀ i j, M i j ↔ ((i = 1 ∨ i = -1) ∧ (j = 2 ∨ j = -2)) ∨ ((i = 2 ∨ i = -2) ∧ (j = 1 ∨ j = -1)))
    (ks : ∀ u v, S u v ↔ (u+v)%2 = 1 ∧ 3 ≤ u+v ∧ (u = 2 ∨ u = 6 ∨ (u+v ≤ 9 ∧ v ≤ u-3)))
    (i j : ℤ) (m : M i j) (h : S (a+i) (b+j))
    (alone : ∀ k l, M k l → S (a+k) (b+l) → k = i ∧ l = j) :
    False := by
    rw [km] at m
    rw [ks] at h
    have par : (a+b)%2 = 0 := by omega
    have splitPair (r s t w : ℤ) (e : M r s) (e' : M t w)
        (ne : r ≠ t ∨ s ≠ w) (a₁ : S (a+r) (b+s)) (a₂ : S (a+t) (b+w)) : False := by
      have := alone r s e a₁
      have := alone t w e' a₂
      omega
    rcases (show a+b = 0 ∨ a+b = 2 ∨ a+b = 4 ∨ 6 ≤ a+b by omega) with g|g|g|g
    · apply splitPair 1 2 2 1 ((km _ _).mpr (by norm_num))
        ((km _ _).mpr (by norm_num)) (by norm_num) <;> rw [ks] <;> omega
    · by_cases hx : a = 1
      · apply splitPair 1 2 2 (-1) ((km _ _).mpr (by norm_num))
          ((km _ _).mpr (by norm_num)) (by norm_num) <;> rw [ks] <;> omega
      apply splitPair 2 (-1) 2 1 ((km _ _).mpr (by norm_num))
        ((km _ _).mpr (by norm_num)) (by norm_num) <;> rw [ks] <;> omega
    · by_cases hx : a = 0
      · apply splitPair 2 (-1) 2 1 ((km _ _).mpr (by norm_num))
          ((km _ _).mpr (by norm_num)) (by norm_num) <;> rw [ks] <;> omega
      by_cases hy : a = 1
      · apply splitPair 1 (-2) 1 2 ((km _ _).mpr (by norm_num))
          ((km _ _).mpr (by norm_num)) (by norm_num) <;> rw [ks] <;> omega
      apply splitPair 1 (-2) 2 (-1) ((km _ _).mpr (by norm_num))
        ((km _ _).mpr (by norm_num)) (by norm_num) <;> rw [ks] <;> omega
    · have vertical (r : ℤ) (er : r = -2 ∨ r = -1 ∨ r = 1 ∨ r = 2)
          (col : a+r = 2 ∨ a+r = 6) : False := by
        by_cases e : r = 1 ∨ r = -1
        · apply splitPair r 2 r (-2) ((km _ _).mpr (by omega))
            ((km _ _).mpr (by omega)) (by norm_num) <;> rw [ks] <;> omega
        · apply splitPair r 1 r (-1) ((km _ _).mpr (by omega))
            ((km _ _).mpr (by omega)) (by norm_num) <;> rw [ks] <;> omega
      have band : a = 2 ∨ a = 6 ∨ 9 ≤ a := by
        by_contra no
        by_cases e : a ≤ 4
        · exact vertical (2-a) (by omega) (by omega)
        exact vertical (6-a) (by omega) (by omega)
      have rest : a = 6 ∧ a+b ≤ 10 ∨ 9 ≤ a ∧ a+b ≤ 12 := by omega
      rcases rest with case₁ | case₂
      · apply splitPair (-1) (-2) 1 (-2) ((km _ _).mpr (by norm_num))
          ((km _ _).mpr (by norm_num)) (by norm_num) <;> rw [ks] <;> omega
      · apply splitPair (-2) (-1) (-1) (-2) ((km _ _).mpr (by norm_num))
          ((km _ _).mpr (by norm_num)) (by norm_num) <;> rw [ks] <;> omega

lemma empty_star {n : ℕ} {p : ℤ × ℤ} (h : p ∈ gen (n+2) \ gen (n+1)) :
    ∀ q ∈ nbrs p, q ∉ gen n := by
  obtain ⟨r,hr,adj⟩ := parent h
  obtain ⟨a,ha⟩ := card_eq_one.mp (one_nbr h)
  have eq (w : ℤ × ℤ) (edge : w ∈ nbrs p) (hit : w ∈ gen (n+1)) : w = a :=
    mem_singleton.mp (ha ▸ (mem_filter.mpr ⟨edge,hit⟩ :
      w ∈ (nbrs p).filter fun d => d ∈ gen (n+1)))
  intro q hq old
  have e := (eq q hq (gen_mono n old)).trans (eq r adj (mem_sdiff.mp hr).1).symm
  exact (mem_sdiff.mp hr).2 (e ▸ old)

/-- A clean contact is equivalent to one visible member of the new layer. -/
lemma reveal {n : ℕ} {q : ℤ × ℤ} (free : q ∉ gen (n+1))
    (sep : ∀ z ∈ nbrs q, z ∈ gen (n+1) \ gen n → ∀ w ∈ nbrs q, w ∉ gen n) :
    q ∈ gen (n+2) ↔ ((nbrs q).filter (fun c => c ∈ gen (n+1) \ gen n)).card = 1 := by
  have eq (no : ∀ w ∈ nbrs q, w ∉ gen n) :
      ((nbrs q).filter fun c => c ∈ gen (n+1)) =
      ((nbrs q).filter fun c => c ∈ gen (n+1) \ gen n) := by
    ext w
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2,no w h.1⟩, fun h => ⟨h.1,h.2.1⟩⟩
  constructor
  · intro hit
    have birth := mem_sdiff.mpr ⟨hit,free⟩
    rw [← eq (empty_star birth)]
    exact one_nbr birth
  · intro card
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 <
      ((nbrs q).filter (fun c => c ∈ gen (n+1) \ gen n)).card by omega)
    obtain ⟨adj,live⟩ := mem_filter.mp hz
    rw [birth_iff,eq (sep z adj live)]
    exact Or.inr card

lemma offsets {T : ℤ} (P : ℤ → ℤ → ℤ × ℤ) (hp : ∀ u v, P u v = (2*T-u,T-v))
    (M : ℤ → ℤ → Prop) (km : ∀ i j, M i j ↔ ((i = 1 ∨ i = -1) ∧ (j = 2 ∨ j = -2)) ∨ ((i = 2 ∨ i = -2) ∧ (j = 1 ∨ j = -1)))
    (u v : ℤ) (G : Finset (ℤ × ℤ)) (F : ℤ → ℤ → Prop)
    (kf : ∀ i j, M i j → (P (u+i) (v+j) ∈ G ↔ F (u+i) (v+j))) :
    ((nbrs (P u v)).filter (fun c => c ∈ G)).card = 1 ↔
    (∃ i j, M i j ∧ F (u+i) (v+j) ∧ ∀ k l, M k l → F (u+k) (v+l) → k = i ∧ l = j) := by
  have coord (w : ℤ × ℤ) : ∃ i j, w = P (u+i) (v+j) := by
    refine ⟨2*T-w.1-u,T-w.2-v,?_⟩
    rw [hp,Prod.ext_iff]
    dsimp
    omega
  have mem (i j : ℤ) :
      P (u+i) (v+j) ∈ ((nbrs (P u v)).filter fun c => c ∈ G) ↔
      M i j ∧ F (u+i) (v+j) := by
    have adj : P (u+i) (v+j) ∈ nbrs (P u v) ↔ M i j := by
      rw [hp,hp,mem_nbrs',km]
      dsimp
      omega
    rw [mem_filter,adj]
    exact and_congr_right (kf i j)
  rw [card_eq_one]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨i,j,rfl⟩ := coord w
    have h := (mem i j).mp (by rw [hw]; exact mem_singleton_self _)
    refine ⟨i,j,h.1,h.2,?_⟩
    intro k l m f
    have := (mem k l).mpr ⟨m,f⟩
    rw [hw,mem_singleton,hp,hp,Prod.mk.injEq] at this
    omega
  · rintro ⟨i,j,m,f,only⟩
    refine ⟨P (u+i) (v+j),?_⟩
    ext w
    obtain ⟨k,l,rfl⟩ := coord w
    rw [mem,mem_singleton]
    constructor
    · rintro ⟨e,h⟩
      obtain ⟨rfl,rfl⟩ := only k l e h
      rfl
    · intro e
      rw [hp,hp,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ : k = i ∧ l = j := by omega
      exact ⟨m,f⟩

lemma inward (T u v i j : ℤ) (move : ((i = 1 ∨ i = -1) ∧ (j = 2 ∨ j = -2)) ∨ ((i = 2 ∨ i = -2) ∧ (j = 1 ∨ j = -1))) :
    (2*T-(u+i),T-(v+j)) ∈ nbrs (2*T-u,T-v) := by
  rw [mem_nbrs']
  dsimp only
  rw [show 2*T-(u+i)-(2*T-u) = -i by ring,show T-(v+j)-(T-v) = -j by ring]
  rcases move with ⟨h|h,e|e⟩|⟨h|h,e|e⟩ <;> rw [h,e] <;> norm_num

set_option maxHeartbeats 550000 in
lemma height (vis : H1) (sep : H2) (edge : H3)
    {m n : ℕ} (hm : 4 ≤ m) (hn : n+3 = 2^(m+1))
    (x y : ℤ) (hx : (n:ℤ)+3 < x) (hy : 0 ≤ y)
    (birth : (x,y) ∈ gen (n+3) \ gen (n+2)) :
    y = (n:ℤ)+3 := by
  by_contra miss
  let T : ℤ := (n:ℤ)+3
  have lower : 2^5 ≤ (2:ℕ)^(m+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have ht : 32 ≤ T := by norm_num at lower; omega
  have he : T % 2 = 0 := by rw [pow_succ] at hn; omega
  have sp := speed _ _ (mem_sdiff.mp birth).1
  simp only [Nat.cast_add,Nat.cast_ofNat] at sp
  have upper : x ≤ 2*T := sp.1
  have diag : x+y ≤ 3*T := sp.2.1
  have vacant : (x,y) ∉ gen (n+1) :=
    fun h => (mem_sdiff.mp birth).2 (gen_mono _ h)
  have empty := empty_star birth
  have view := vis m n hm hn x y hx upper hy miss diag vacant empty
  have shield := sep m n hm hn x y hx upper hy miss diag vacant empty
  let P (u v : ℤ) := (2*T-u,T-v)
  let M (i j : ℤ) : Prop := ((i = 1 ∨ i = -1) ∧ (j = 2 ∨ j = -2)) ∨ ((i = 2 ∨ i = -2) ∧ (j = 1 ∨ j = -1))
  let S (u v : ℤ) : Prop := (u+v)%2 = 1 ∧ 3 ≤ u+v ∧ (u = 2 ∨ u = 6 ∨ (u+v ≤ 9 ∧ v ≤ u-3))
  let F (a b : ℤ) : Prop := (a = 4 ∧ b % 4 = 2 ∧ 2 ≤ b ∧ b ≤ 2*T-2) ∨
      (a+b = 6 ∧ a % 2 = 0 ∧ 4 ≤ a ∧ a ≤ T+2)
  let a := 2*T-x
  let b := T-y
  have center : P a b = (x,y) := by simp [P,a,b]
  have occupied (i j : ℤ) (mv : M i j) :
      P (a+i) (b+j) ∈ gen (n+2) ↔ S (a+i) (b+j) := by
    let u := a+i
    let v := b+j
    have adj : P u v ∈ nbrs (x,y) := by
      rw [← center]
      exact inward T a b i j mv
    have clean := reveal (empty _ adj)
      (fun z hz h => shield _ adj z hz h (view _ adj z hz h))
    have face (k l : ℤ) (e : M k l) :
        P (u+k) (v+l) ∈ gen (n+1) \ gen n ↔ F (u+k) (v+l) := by
      have next : P (u+k) (v+l) ∈ nbrs (P u v) := inward T u v k l e
      by_cases c : u+k = 4 ∨ u+k+(v+l) = 6
      · exact edge m n hm hn _ _ c
      constructor
      · intro h
        have w := view _ adj _ next h
        change 2*T-(u+k) = 2*T-4 ∨ 2*T-(u+k)+(T-(v+l)) = 3*T-6 at w
        exact absurd (show u+k = 4 ∨ u+k+(v+l) = 6 by clear * - w; omega) c
      · intro h
        exact False.elim (c (h.imp (fun w => w.1) (fun w => w.1)))
    have bound : u ≤ T+1 ∧ v ≤ T+2 := by
      unfold M at mv
      clear * - mv hx hy
      omega
    exact clean.trans ((offsets (T:=T) P (fun _ _ => rfl) M (fun _ _ => Iff.rfl)
      u v _ F face).trans (single ht he bound.1 bound.2 M F
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)))
  have count := one_nbr birth
  rw [← center] at count
  obtain ⟨i,j,mv,h,only⟩ := (offsets (T:=T) P (fun _ _ => rfl) M
    (fun _ _ => Iff.rfl) a b _ S occupied).mp count
  exact paired a b (by omega) (by omega) (by omega)
    M S (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) i j mv h only

/-- Trace a birth back to T, allowing two units of motion per step. -/
lemma trace_height (vis : H1) (sep : H2) (edge : H3)
    {m n : ℕ} (hm : 4 ≤ m) (hn : n+3 = 2^(m+1)) (j : ℕ)
    (x y : ℤ) (far : (n:ℤ)+3 + 2*(j:ℤ) < x)
    (born : (x,y) ∈ gen (n+3+j) \ gen (n+2+j)) :
    |(|y|) - ((n:ℤ)+3)| ≤ 2*(j:ℤ) := by
  induction j generalizing x y with
  | zero =>
    have b : (x,|y|) ∈ gen (n+3) \ gen (n+2) := by
      rcases le_total 0 y with pos|neg
      · rwa [abs_of_nonneg pos]
      · rw [abs_of_nonpos neg,mem_sdiff,gen_ny,gen_ny]
        exact mem_sdiff.mp born
    rw [height vis sep edge hm hn x |y| (by omega) (abs_nonneg _) b]
    simp
  | succ j ih =>
    rw [show n+3+(j+1) = n+2+j+2 by omega, show n+2+(j+1) = n+2+j+1 by omega] at born
    obtain ⟨⟨a,b⟩,prev,adj⟩ := parent born
    rw [show n+2+j+1 = n+3+j by omega] at prev
    rw [mem_nbrs'] at adj
    dsimp at adj
    have d := ih a b (by omega) prev
    have h := abs_sub_abs_le_abs_sub (|y| - ((n:ℤ)+3)) (|b| - ((n:ℤ)+3))
    rw [sub_sub_sub_cancel_right] at h
    have eq : |(|y|) - (|b|)| ≤ 2 := abs_le.mpr (by
      have h₁ := abs_sub_abs_le_abs_sub y b
      have h₂ := abs_sub_abs_le_abs_sub b y
      have hi : |y-b| ≤ 2 := abs_le.mpr (by omega)
      rw [abs_sub_comm b y] at h₂
      omega)
    omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro vis sep edge m hm
  let s : ℕ := 2^m
  have low : 16 ≤ s := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  let n := 2*s-3
  have hn : n+3 = 2^(m+1) := by rw [pow_succ]; change n+3 = s*2; omega
  change ∀ j : ℕ, j < s → ∀ x y : ℤ, 4*(s:ℤ)-1 ≤ x → x ≤ 4*s → 0 ≤ y →
    (x,y) ∈ gen (2*s+j) → |y-2*(s:ℤ)| ≤ 2*(j:ℤ)
  intro j hj x y lo _ hy hit
  have e : n+3 = 2*s := by omega
  rw [← e] at hit
  induction j with
  | zero =>
    have initial : (x,y) ∉ gen (n+2+0) := by
      intro h
      have sp := (speed _ _ h).1
      dsimp at sp
      omega
    have b := trace_height vis sep edge hm hn 0 x y (by omega) (mem_sdiff.mpr ⟨hit,initial⟩)
    rw [abs_of_nonneg hy, show (n:ℤ)+3 = 2*(s:ℤ) by omega] at b
    exact b
  | succ j ih =>
    by_cases old : (x,y) ∈ gen (n+2+(j+1))
    · rw [show n+2+(j+1) = n+3+j by omega] at old
      have := ih (by omega) old
      omega
    have b := trace_height vis sep edge hm hn (j+1) x y (by omega) (mem_sdiff.mpr ⟨hit,old⟩)
    rw [abs_of_nonneg hy, show (n:ℤ)+3 = 2*(s:ℤ) by omega] at b
    exact b

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
