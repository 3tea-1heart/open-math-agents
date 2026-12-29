import OMAReductions.R_mo_509392_R1_H2_R1_H1_R1_H1_R1

-- Credit: @adamtaheri
-- AI assistance: Codex (gpt-6).
-- Give each directed edge capacity six and require strict slack at both
-- ends of its interval on unmarked lines. A perimeter estimate and a
-- covering argument show every cut has nonnegative capacity.
-- Integrate the resulting integer circulation on faces. A distance function
-- using just the unmarked lines can be added or subtracted before rounding,
-- so at least one choice gives the required absolute height at the centre.

open OMA.S_mo_509392
open scoped Classical
namespace OMA.P_mo_509392_R1_H2_R1_H1_R1_H1_R1_H1

def Board (n : ℕ) : Finset Cell := Finset.range n ×ˢ Finset.range n
theorem bd {p : Cell} {n : ℕ} : p ∈ Board n ↔ onBoard n p := by simp [Board,onBoard]

def Holes (n : ℕ) (m : Cell → Cell) : Finset Cell := (Board n).filter (fun p => m p = p)
def Black (p : Cell) := (p.1+p.2)%2 = 0
def Forward (m : Cell → Cell) (p q : Cell) := (Black p ↔ m p = q)
def Good (R C : Finset ℕ) (p q : Cell) :=
  (p.1 = q.1 ∧ p.1 ∉ R) ∨ (p.2 = q.2 ∧ p.2 ∉ C)
noncomputable def Cap (m : Cell → Cell) (R C : Finset ℕ) (p q : Cell) : ℤ :=
  if adjacent p q then (if Forward m p q then 6 else 0) - (if Good R C p q then 1 else 0) else 0
noncomputable def Cut (n : ℕ) (T : Finset Cell) (f : Cell → Cell → ℤ) : ℤ :=
  ∑ p ∈ T, ∑ q ∈ Board n \ T, f p q
noncomputable def per (p q : Cell) : ℤ := if adjacent p q then 1 else 0
noncomputable def out (m : Cell → Cell) (p q : Cell) : ℤ :=
  if adjacent p q ∧ Forward m p q then 1 else 0
noncomputable def bad (R C : Finset ℕ) (p q : Cell) : ℤ :=
  if adjacent p q ∧ ¬ Good R C p q then 1 else 0
def Gapless (A : Finset ℕ) := ∀ a ∈ A, ∀ b ∈ A, ∀ i : ℕ, a ≤ i → i ≤ b → i ∈ A
def Covers (F : Finset Cell) (k : Cell → ℕ) (R : Finset ℕ) :=
  ∀ A : Finset ℕ, Gapless A → (∃ a ∈ A, a ∉ R) →
    4 * (F.filter (fun p => k p ∈ A)).card ≤ (A ∩ R).card
def Spoil (n : ℕ) (m : Cell → Cell) : Finset Cell :=
  Holes n m ∪ {(0,0),(0,n-1),(n-1,0),(n-1,n-1)}

theorem revAdj {p q : Cell} : adjacent p q ↔ adjacent q p := by
  unfold adjacent
  omega

theorem revGood {p q : Cell} {R C : Finset ℕ} : Good R C p q ↔ Good R C q p := by
  unfold Good
  constructor <;> rintro (⟨h,g⟩|⟨h,g⟩)
  · exact .inl ⟨h.symm,h ▸ g⟩
  · exact .inr ⟨h.symm,h ▸ g⟩
  · exact .inl ⟨h.symm,h ▸ g⟩
  · exact .inr ⟨h.symm,h ▸ g⟩

theorem flipCut {n : ℕ} {T : Finset Cell} (ht : T ⊆ Board n) (f : Cell → Cell → ℤ) :
    Cut n (Board n \ T) f = Cut n T (fun p q => f q p) := by
  unfold Cut
  rw [Finset.sdiff_sdiff_eq_self ht, Finset.sum_comm]

theorem flipPer {n : ℕ} {T : Finset Cell} (ht : T ⊆ Board n) :
    Cut n (Board n \ T) per = Cut n T per := by
  rw [flipCut ht, show (fun p q => per q p) = per from by
    funext p q; unfold per; rw [revAdj]]

theorem flipBad {n : ℕ} {T : Finset Cell} (ht : T ⊆ Board n) (R C : Finset ℕ) :
    Cut n (Board n \ T) (bad R C) = Cut n T (bad R C) := by
  rw [flipCut ht, show (fun p q => bad R C q p) = bad R C from by
    funext p q; unfold bad; rw [revAdj,revGood]]

/-- Find the first unmarked position along a ray. If the ray is entirely
marked, there is no unmarked witness on this side to handle. -/
private theorem cvFirst (R : Finset ℕ) (f : ℕ → ℕ) :
    ∃ d : ℕ, ∀ i : ℕ, f i ∉ R → d ≤ i ∧ f d ∉ R := by
  by_cases h : ∃ i, f i ∉ R
  · exact ⟨Nat.find h,fun _ hi => ⟨Nat.find_min' h hi,Nat.find_spec h⟩⟩
  · exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩

/-- Each round marks at most two new coordinates. Any interval through x
that is still not fully marked must contain at least one of the new marks. -/
private theorem cvGrow (R : Finset ℕ) (x r : ℕ) :
    ∃ S : Finset ℕ, R ⊆ S ∧ S.card ≤ R.card + 2*r ∧
      ∀ A : Finset ℕ, Gapless A → x ∈ A → (∃ a ∈ A, a ∉ S) →
        (A ∩ R).card + r ≤ (A ∩ S).card := by
  induction r with
  | zero => exact ⟨R,Finset.Subset.rfl,by simp,fun _ _ _ _ => by simp⟩
  | succ r ih =>
    obtain ⟨T,ht,ct,grow⟩ := ih
    obtain ⟨a,ha⟩ := cvFirst T (fun i => x+i)
    obtain ⟨b,hb⟩ := cvFirst T (fun i => x-i)
    let S := insert (x+a) (insert (x-b) T)
    have sub : T ⊆ S := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
    refine ⟨S,ht.trans sub,?_,?_⟩
    · have h₁ := Finset.card_insert_le (x+a) (insert (x-b) T)
      have h₂ := Finset.card_insert_le (x-b) T
      unfold S
      omega
    rintro A gap hx ⟨y,hy,hs⟩
    have ht' : y ∉ T := fun h => hs (sub h)
    have hprev := grow A gap hx ⟨y,hy,ht'⟩
    obtain ⟨z,az,sz,tz⟩ : ∃ z ∈ A, z ∈ S ∧ z ∉ T := by
      rcases Nat.le_total x y with h|h
      · obtain ⟨le,fresh⟩ := ha (y-x) (by simpa only [Nat.add_sub_of_le h] using ht')
        exact ⟨x+a,gap x hx y hy _ (by omega) (by omega),Finset.mem_insert_self ..,fresh⟩
      · have subeq : x-(x-y) = y := by omega
        obtain ⟨le,fresh⟩ := hb (x-y) (by simpa only [subeq] using ht')
        exact ⟨x-b,gap y hy x hx _ (by omega) (by omega),
          Finset.mem_insert_of_mem (Finset.mem_insert_self ..),fresh⟩
    have strict : A ∩ T ⊂ A ∩ S := by
      refine ⟨Finset.inter_subset_inter Finset.Subset.rfl sub,fun back => ?_⟩
      exact tz (Finset.mem_inter.mp (back (Finset.mem_inter.mpr ⟨az,sz⟩))).2
    have := Finset.card_lt_card strict
    omega

theorem makeCover (F : Finset Cell) (k : Cell → ℕ) :
    ∃ R : Finset ℕ, R.card ≤ 8 * F.card ∧ Covers F k R := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,by simp,fun _ _ _ => by simp⟩
  | @insert p F hp ih =>
    obtain ⟨R,cr,cov⟩ := ih
    obtain ⟨S,sub,cs,grow⟩ := cvGrow R (k p) 4
    refine ⟨S,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hp]
      omega
    rintro A gap ⟨y,hy,hs⟩
    have prev := cov A gap ⟨y,hy,fun h => hs (sub h)⟩
    rw [Finset.filter_insert]
    by_cases h : k p ∈ A
    · rw [if_pos h,Finset.card_insert_of_notMem (fun h' => hp (Finset.mem_filter.mp h').1)]
      have inc := grow A gap h ⟨y,hy,hs⟩
      omega
    · rw [if_neg h]
      exact prev.trans (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl sub))

noncomputable def net (S : Finset Cell) (f : Cell → Cell → ℤ) (p : Cell) : ℤ :=
  ∑ q ∈ S, f p q

def Viable (S : Finset Cell) (c f : Cell → Cell → ℤ) : Prop :=
  (∀ p q, f p q = - f q p) ∧ (∀ p ∈ S, ∀ q ∈ S, f p q ≤ c p q)

noncomputable def penalty (S : Finset Cell) (f : Cell → Cell → ℤ) :=
  ∑ p ∈ S, (net S f p).natAbs

private theorem sumSkew {S : Finset Cell} {f : Cell → Cell → ℤ}
    (sk : ∀ p q, f p q = - f q p) : (∑ p ∈ S, net S f p) = 0 := by
  unfold net
  have e : ∑ p ∈ S, ∑ q ∈ S, f p q = ∑ p ∈ S, ∑ q ∈ S, - f q p :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => sk p q
  simp only [Finset.sum_neg_distrib] at e
  have rev : ∑ p ∈ S, ∑ q ∈ S, f q p = ∑ p ∈ S, ∑ q ∈ S, f p q := Finset.sum_comm
  rw [rev] at e
  omega

private theorem netCut {S W : Finset Cell} {f : Cell → Cell → ℤ}
    (sub : W ⊆ S) (sk : ∀ p q, f p q = - f q p) :
    ∑ p ∈ W, net S f p = ∑ p ∈ W, ∑ q ∈ S \ W, f p q := by
  calc
    _ = ∑ p ∈ W, ((∑ q ∈ S \ W, f p q) + net W f p) :=
      Finset.sum_congr rfl fun p _ => (Finset.sum_sdiff sub).symm
    _ = _ := by rw [Finset.sum_add_distrib, sumSkew sk, add_zero]

private def hit (x p : Cell) : ℤ := if x = p then 1 else 0

/-- One unit can be transported from a deficit at s to each vertex in W.
All modifications have both ends inside the explored set. -/
private def Reached (S : Finset Cell) (c f : Cell → Cell → ℤ) (s : Cell)
    (W : Finset Cell) : Prop :=
  s ∈ W ∧ ∀ x ∈ W, ∃ g, Viable S c g ∧
    (∀ p, net S g p = net S f p + hit s p - hit x p) ∧
    ∀ p q, p ∉ W ∨ q ∉ W → g p q = f p q

private theorem reachMore {S W : Finset Cell} {c f : Cell → Cell → ℤ} {s x y : Cell}
    (sub : W ⊆ S) (h : Reached S c f s W) (hx : x ∈ W) (hy : y ∈ S \ W)
    (free : f x y < c x y) : Reached S c f s (insert y W) := by
  obtain ⟨ys,yw⟩ := Finset.mem_sdiff.mp hy
  have outside (p : Cell) (e : p ∉ insert y W) : p ≠ y ∧ p ∉ W := by simpa using e
  refine ⟨Finset.mem_insert_of_mem h.1,?_⟩
  intro z hz
  rcases Finset.mem_insert.mp hz with ez|hz
  · subst z
    obtain ⟨g,⟨sk,b⟩,v,d⟩ := h.2 x hx
    let inc (p q : Cell) : ℤ := if p = x ∧ q = y then 1 else 0
    refine ⟨fun p q => g p q + inc p q - inc q p, ⟨?_,?_⟩,?_,?_⟩
    · intro p q
      dsimp only
      have := sk p q
      omega
    · intro p hp q hq
      have a := b p hp q hq
      dsimp only [inc]
      split
      · next he =>
          rcases he with ⟨rfl,rfl⟩
          rw [d _ _ (.inr yw)]
          split <;> omega
      · split <;> omega
    · intro p
      unfold net
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
      have a : ∑ q ∈ S, inc p q = hit x p := by
        by_cases e : x = p
        · subst p; simp [inc,hit,ys]
        · simp [inc,hit,e,Ne.symm e]
      have b : ∑ q ∈ S, inc q p = hit y p := by
        by_cases e : y = p
        · subst p; simp [inc,hit,sub hx]
        · simp [inc,hit,e,Ne.symm e]
      have l := v p
      unfold net at l
      omega
    · intro p q e
      rcases e with a|a
      · have u := outside p a
        have ex : p ≠ x := by rintro rfl; exact u.2 hx
        simp [inc,ex,u.1,d p q (.inl u.2)]
      · have u := outside q a
        have ex : q ≠ x := by rintro rfl; exact u.2 hx
        simp [inc,ex,u.1,d p q (.inr u.2)]
  · obtain ⟨g,a,b,d⟩ := h.2 z hz
    exact ⟨g,a,b,fun p q e => d p q (e.imp (fun h => (outside p h).2)
      (fun h => (outside q h).2))⟩

private theorem noExcess {S : Finset Cell} {c f : Cell → Cell → ℤ} {s x : Cell}
    (hs : s ∈ S) (less : net S f s < 0)
    (minim : ∀ g, Viable S c g → penalty S f ≤ penalty S g)
    (g : Cell → Cell → ℤ) (ok : Viable S c g)
    (chg : ∀ p, net S g p = net S f p + hit s p - hit x p) : net S f x ≤ 0 := by
  by_contra! more
  have ne : s ≠ x := by rintro rfl; omega
  have h : penalty S g < penalty S f := by
    refine Finset.sum_lt_sum ?_ ⟨s,hs,?_⟩
    · intro p _
      rw [chg p]
      by_cases a : s = p
      · subst p; simp only [hit,↓reduceIte,Ne.symm ne]; omega
      by_cases b : x = p
      · subst p; simp only [hit,↓reduceIte,ne]; omega
      simp [hit,a,b]
    · rw [chg s]
      simp only [hit,↓reduceIte,Ne.symm ne]
      omega
  exact (not_lt_of_ge (minim g ok)) h

/-- The integral circulation criterion, allowing negative upper bounds. -/
theorem circulate {S : Finset Cell} {c f₀ : Cell → Cell → ℤ} (init : Viable S c f₀)
    (cuts : ∀ W ⊆ S, 0 ≤ ∑ p ∈ W, ∑ q ∈ S \ W, c p q) :
    ∃ f, Viable S c f ∧ ∀ p ∈ S, net S f p = 0 := by
  have ex : ∃ k, ∃ f, Viable S c f ∧ penalty S f = k := ⟨_,_,init,rfl⟩
  obtain ⟨f,ok,e⟩ := Nat.find_spec ex
  have minim (g) (h : Viable S c g) : penalty S f ≤ penalty S g := by
    rw [e]
    exact Nat.find_min' ex ⟨g,h,rfl⟩
  have pos (s : Cell) (hs : s ∈ S) : 0 ≤ net S f s := by
    by_contra! neg
    have start : Reached S c f s {s} := by
      refine ⟨by simp,?_⟩
      intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact ⟨f,ok,fun _ => by omega,fun _ _ _ => rfl⟩
    let A := S.powerset.filter (Reached S c f s)
    have mem (W : Finset Cell) : W ∈ A ↔ W ⊆ S ∧ Reached S c f s W := by
      simp [A]
    obtain ⟨W,hw,maxi⟩ := Finset.exists_max_image A Finset.card
      ⟨{s},(mem _).mpr ⟨by simpa using hs,start⟩⟩
    obtain ⟨sub,h⟩ := (mem W).mp hw
    have sat (x) (hx : x ∈ W) (y) (hy : y ∈ S \ W) : c x y ≤ f x y := by
      by_contra! free
      have he := reachMore sub h hx hy free
      have a := maxi _ ((mem _).mpr ⟨Finset.insert_subset (Finset.mem_sdiff.mp hy).1 sub,he⟩)
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hy).2] at a
      omega
    have low : 0 ≤ ∑ p ∈ W, net S f p := by
      rw [netCut sub ok.1]
      exact (cuts W sub).trans (Finset.sum_le_sum fun x hx => Finset.sum_le_sum (sat x hx))
    have high : ∑ p ∈ W, net S f p < ∑ _p ∈ W, (0 : ℤ) := by
      refine Finset.sum_lt_sum ?_ ⟨s,h.1,neg⟩
      intro x hx
      obtain ⟨g,o,l,_⟩ := h.2 x hx
      exact noExcess hs neg minim g o l
    simp only [Finset.sum_const_zero] at high
    omega
  exact ⟨f,ok,(Finset.sum_eq_zero_iff_of_nonneg pos).mp (sumSkew ok.1)⟩

/-- On a line parallel to a side, weight each grid edge by two, increased
to three if the line is itself a side. The first coordinate fixes the line. -/
private noncomputable def fxLine (n i j k l : ℕ) : ℤ :=
  if i = k ∧ (j+1 = l ∨ l+1 = j) then
    (if i = 0 ∨ i+1 = n then 3 else 2)
  else 0

private noncomputable def fxWeight (n : ℕ) (p q : Cell) : ℤ :=
  fxLine n p.1 p.2 q.1 q.2 + fxLine n p.2 p.1 q.2 q.1

private theorem fxLineSymm (n i j k l : ℕ) :
    fxLine n i j k l = fxLine n k l i j := by
  by_cases h : i = k
  · subst k
    simp [fxLine,or_comm]
  · simp [fxLine,h,Ne.symm h]

private theorem fxWeightAway {p q : Cell} (n : ℕ) (ha : ¬ adjacent p q) :
    fxWeight n p q = 0 := by
  obtain ⟨h,v⟩ := not_or.mp ha
  simp [fxWeight,fxLine,h,v]

private theorem fxWeightEdge {p q : Cell} (n : ℕ) (ha : adjacent p q) :
    2 ≤ fxWeight n p q ∧ fxWeight n p q ≤ 3 := by
  rcases ha with h|h
  · have ne : p.2 ≠ q.2 := by omega
    simp only [fxWeight,fxLine,if_pos h,ne,false_and,if_false,add_zero]
    split <;> omega
  · have ne : p.1 ≠ q.1 := by omega
    simp only [fxWeight,fxLine,if_pos h,ne,false_and,if_false,zero_add]
    split <;> omega

private theorem fxLineSum {n i j : ℕ} (hn : 1000 ≤ n) (hi : i < n) (hj : j < n) :
    (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, fxLine n i j k l) =
      (if i = 0 ∨ i+1 = n then (3:ℤ) else 2) * (if j = 0 ∨ j+1 = n then 1 else 2) := by
  let c : ℤ := if i = 0 ∨ i+1 = n then 3 else 2
  have line (l : ℕ) : fxLine n i j i l =
      (if j+1 = l then c else 0) + (if j-1 = l then (if j = 0 then 0 else c) else 0) := by
    change (if i = i ∧ (j+1 = l ∨ l+1 = j) then c else 0) = _
    split_ifs <;> omega
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · simp only [line,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_range]
    change _ = c * _
    split_ifs <;> omega
  · intro k _ hk
    simp [fxLine,Ne.symm hk]

private theorem fxDegree {n : ℕ} (hn : 1000 ≤ n) (m : Cell → Cell)
    {p : Cell} (hp : p ∈ Board n) :
    let d := ∑ q ∈ Board n, fxWeight n p q
    6 ≤ d ∧ d ≤ 8 ∧ (p ∉ Spoil n m → d = 8) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨hi,hj⟩ := bd.mp hp
  have deg : (∑ q ∈ Board n, fxWeight n (i,j) q) =
      (if i = 0 ∨ i+1 = n then (3:ℤ) else 2) * (if j = 0 ∨ j+1 = n then 1 else 2) +
      (if j = 0 ∨ j+1 = n then (3:ℤ) else 2) * (if i = 0 ∨ i+1 = n then 1 else 2) := by
    unfold Board
    rw [Finset.sum_product]
    simp only [fxWeight,Finset.sum_add_distrib]
    apply congrArg₂ (· + ·)
    · exact fxLineSum hn hi hj
    · rw [Finset.sum_comm]
      exact fxLineSum hn hj hi
  dsimp only
  rw [deg]
  by_cases hr : i = 0 ∨ i+1 = n
  · by_cases hc : j = 0 ∨ j+1 = n
    · have bad : (i,j) ∈ Spoil n m := by
        apply Finset.mem_union_right
        simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
        omega
      norm_num [hr,hc,bad]
    · norm_num [hr,hc]
  · by_cases hc : j = 0 ∨ j+1 = n <;> norm_num [hr,hc]

/-- Positive flux travels in the alternating orientation. -/
private noncomputable def fxFlow (n : ℕ) (m : Cell → Cell) (p q : Cell) : ℤ :=
  if Black p then 8 * (if m p = q then per p q else 0) - fxWeight n p q
  else fxWeight n p q - 8 * (if m p = q then per p q else 0)

private theorem fxSkew {n : ℕ} {m : Cell → Cell} (pm : packing n m)
    {p q : Cell} (hp : p ∈ Board n) (hq : q ∈ Board n) :
    fxFlow n m q p = -fxFlow n m p q := by
  have rev : adjacent q p ↔ adjacent p q := revAdj
  by_cases h : adjacent p q
  · have mate : m q = p ↔ m p = q := by
      constructor
      · intro he
        rw [← he]
        exact (pm q (bd.mp hq)).2.1
      · intro he
        rw [← he]
        exact (pm p (bd.mp hp)).2.1
    have color : Black q ↔ ¬ Black p := by unfold Black; unfold adjacent at h; omega
    have symm : fxWeight n q p = fxWeight n p q :=
      congrArg₂ (· + ·) (fxLineSymm ..) (fxLineSymm ..)
    simp only [fxFlow,color,symm,mate,per,rev,h,if_true]
    split_ifs <;> omega
  · have hh := rev.not.mpr h
    simp [fxFlow,per,fxWeightAway n h,fxWeightAway n hh,h,hh]

private theorem fxPrice (n : ℕ) (m : Cell → Cell) (p q : Cell) :
    2 * per p q + fxFlow n m p q ≤ 8 * out m p q := by
  by_cases ha : adjacent p q
  · have := fxWeightEdge n ha
    simp only [per,fxFlow,out,Forward,ha,if_true,true_and]
    by_cases h : Black p <;> by_cases g : m p = q <;>
      simp only [h,g,iff_true,iff_false,not_true_eq_false,if_true,if_false] <;> omega
  · simp [per,fxFlow,out,ha,fxWeightAway n ha]

private theorem fxDiv {n : ℕ} {m : Cell → Cell} (hn : 1000 ≤ n) (pm : packing n m)
    {p : Cell} (hp : p ∈ Board n) :
    |∑ q ∈ Board n, fxFlow n m p q| ≤ 8 * (if p ∈ Spoil n m then (1:ℤ) else 0) := by
  have degree := fxDegree hn m hp
  dsimp only at degree
  obtain ⟨inB,_,hadj⟩ := pm p (bd.mp hp)
  have hit : (∑ q ∈ Board n, if m p = q then per p q else 0) = per p (m p) :=
    Finset.sum_ite_eq_of_mem _ _ _ (bd.mpr inB)
  have mh : per p (m p) = if m p = p then 0 else 1 := by
    rcases hadj with h | h
    · have na : ¬ adjacent p p := by unfold adjacent; omega
      simp [per,h,na]
    · have ne : m p ≠ p := by
        intro he
        rw [he] at h
        unfold adjacent at h
        omega
      simp [per,h,ne]
  have hole (h : m p = p) : p ∈ Spoil n m :=
    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h⟩)
  by_cases col : Black p <;>
    simp only [fxFlow,col,if_true,if_false,Finset.sum_sub_distrib,← Finset.mul_sum,hit,mh]
  all_goals
    by_cases h : m p = p
    · simp only [h,hole h,if_true,abs_le]
      omega
    · by_cases hs : p ∈ Spoil n m
      · simp only [h,hs,if_true,if_false,abs_le]
        omega
      · simp only [h,hs,if_false,degree.2.2 hs]
        norm_num

private theorem fxCancel {n : ℕ} {m : Cell → Cell} (pm : packing n m)
    {T : Finset Cell} (ht : T ⊆ Board n) :
    Cut n T (fxFlow n m) = ∑ p ∈ T, ∑ q ∈ Board n, fxFlow n m p q := by
  have h : (∑ p ∈ T, ∑ q ∈ T, fxFlow n m p q) = 0 := by
    have eq : (∑ p ∈ T, ∑ q ∈ T, fxFlow n m p q) =
        -(∑ p ∈ T, ∑ q ∈ T, fxFlow n m p q) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q hq => fxSkew pm (ht hp) (ht hq)
    omega
  rw [← add_zero (Cut n T (fxFlow n m)), ← h]
  unfold Cut
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_sdiff ht

private theorem fxCutPrice (n : ℕ) (m : Cell → Cell) (T : Finset Cell) :
    2 * Cut n T per + Cut n T (fxFlow n m) ≤ 8 * Cut n T (out m) := by
  unfold Cut
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => fxPrice n m p q

theorem flux {n : ℕ} {m : Cell → Cell} (hn : 1000 ≤ n) (pm : packing n m)
    (T : Finset Cell) (ht : T ⊆ Board n) :
    Cut n T per ≤ 4 * Cut n T (out m) + 4 * ((T ∩ Spoil n m).card : ℤ) ∧
    Cut n T per ≤ 4 * Cut n (Board n \ T) (out m) + 4 * ((T ∩ Spoil n m).card : ℤ) := by
  have div : |Cut n T (fxFlow n m)| ≤ 8 * ((T ∩ Spoil n m).card : ℤ) := by
    rw [fxCancel pm ht]
    calc
      _ ≤ ∑ p ∈ T, |∑ q ∈ Board n, fxFlow n m p q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ T, 8 * (if p ∈ Spoil n m then (1:ℤ) else 0) :=
        Finset.sum_le_sum fun _ hp => fxDiv hn pm (ht hp)
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_boole,Finset.filter_mem_eq_inter]
  have rev : Cut n (Board n \ T) (fxFlow n m) = -Cut n T (fxFlow n m) := by
    rw [flipCut ht]
    unfold Cut
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q hq => fxSkew pm (ht hp) (Finset.mem_sdiff.mp hq).1
  have hi := fxCutPrice n m T
  have ho := fxCutPrice n m (Board n \ T)
  rw [flipPer ht,rev] at ho
  rw [abs_le] at div
  omega

/-- Every nontrivial side has a perimeter: otherwise membership agrees
across each board edge, hence agrees everywhere with the corner. -/
private theorem gpPositive {n : ℕ} {T : Finset Cell} (ht : T ⊆ Board n)
    (ne : T.Nonempty) (other : ∃ p ∈ Board n, p ∉ T) : 0 < Cut n T per := by
  by_contra! no
  have nn (p q : Cell) : 0 ≤ per p q := by unfold per; split <;> decide
  have closed (p q : Cell) (hq : q ∈ Board n) (e : adjacent p q) (hp : p ∈ T) : q ∈ T := by
    by_contra hq'
    have b : per p q ≤ Cut n T per := by
      unfold Cut
      calc
        _ ≤ ∑ z ∈ Board n \ T, per p z :=
          Finset.single_le_sum (fun z _ => nn p z) (Finset.mem_sdiff.mpr ⟨hq,hq'⟩)
        _ ≤ _ := Finset.single_le_sum
          (fun x _ => Finset.sum_nonneg (fun z _ => nn x z)) hp
    rw [per, if_pos e] at b
    omega
  have step (p q : Cell) (hp : onBoard n p) (hq : onBoard n q) (e : adjacent p q) :
      p ∈ T ↔ q ∈ T :=
    ⟨closed p q (bd.mpr hq) e,closed q p (bd.mpr hp) (revAdj.mp e)⟩
  have same (p : Cell) (hp : p ∈ Board n) : (0,0) ∈ T ↔ p ∈ T := by
    rcases p with ⟨i,j⟩
    obtain ⟨hi,hj⟩ : i < n ∧ j < n := bd.mp hp
    clear hp
    have row : (0,0) ∈ T ↔ (i,0) ∈ T := by
      induction i with
      | zero => exact Iff.rfl
      | succ i ih =>
        exact (ih (by omega)).trans (step (i,0) (i+1,0)
          ⟨by change i < n; omega, by change 0 < n; omega⟩
          ⟨hi,by change 0 < n; omega⟩ (Or.inr ⟨rfl, Or.inl rfl⟩))
    induction j with
    | zero => exact row
    | succ j ih =>
      exact (ih (by omega)).trans (step (i,j) (i,j+1) ⟨hi,by change j < n; omega⟩
        ⟨hi,hj⟩ (Or.inl ⟨rfl,Or.inl rfl⟩))
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,outside⟩ := other
  exact outside ((same y hy).mp ((same x (ht hx)).mpr hx))

/-- If no grid edge joins a piece to the rest of its side, only terms
crossing the original cut contribute to its cut sum. -/
private theorem gpPiece {n : ℕ} {T A : Finset Cell} (ha : A ⊆ T)
    (sep : ∀ p ∈ A, ∀ q ∈ T, q ∉ A → ¬ adjacent p q)
    (f : Cell → Cell → ℤ) (zero : ∀ p q, ¬ adjacent p q → f p q = 0) :
    Cut n A f = ∑ p ∈ A, ∑ q ∈ Board n \ T, f p q := by
  apply Finset.sum_congr rfl
  intro p hp
  symm
  apply Finset.sum_subset (Finset.sdiff_subset_sdiff_right (Board n) ha)
  intro q hq h
  obtain ⟨bq,aq⟩ := Finset.mem_sdiff.mp hq
  have tq : q ∈ T := by
    by_contra v
    exact h (Finset.mem_sdiff.mpr ⟨bq,v⟩)
  exact zero p q (sep p hp q tq aq)

private theorem gpProjection {n : ℕ} {f : Cell → Cell → ℤ} {T : Finset Cell}
    (zero : ∀ p q, ¬ adjacent p q → f p q = 0)
    (ht : T ⊆ Board n) (neg : Cut n T f < 0)
    (least : ∀ U ⊆ Board n, Cut n U f < 0 → Cut n T per ≤ Cut n U per)
    (k : Cell → ℕ) (lip : ∀ p q, adjacent p q → k p ≤ k q + 1) :
    Gapless (T.image k) := by
  intro a ha b hb i ai ib
  by_contra gap
  have miss (p : Cell) (hp : p ∈ T) : k p ≠ i :=
    fun e => gap (Finset.mem_image.mpr ⟨p,hp,e⟩)
  have both (p : Cell) (hp : p ∈ T) (q : Cell) (hq : q ∈ T) (e : adjacent p q) :
      k p < i ↔ k q < i := by
    have h := miss p hp
    have g := miss q hq
    have u := lip p q e
    have v := lip q p (revAdj.mp e)
    omega
  let A := T.filter (fun p => k p < i)
  let B := T.filter (fun p => ¬ k p < i)
  have sa : A ⊆ T := Finset.filter_subset _ _
  have sb : B ⊆ T := Finset.filter_subset _ _
  have left : ∀ p ∈ A, ∀ q ∈ T, q ∉ A → ¬ adjacent p q := by
    intro p hp q hq no e
    exact no (Finset.mem_filter.mpr ⟨hq,(both p (sa hp) q hq e).mp (Finset.mem_filter.mp hp).2⟩)
  have right : ∀ p ∈ B, ∀ q ∈ T, q ∉ B → ¬ adjacent p q := by
    intro p hp q hq no e
    exact no (Finset.mem_filter.mpr ⟨hq,mt (both p (sb hp) q hq e).mpr (Finset.mem_filter.mp hp).2⟩)
  have add (g : Cell → Cell → ℤ) (z : ∀ p q, ¬ adjacent p q → g p q = 0) :
      Cut n A g + Cut n B g = Cut n T g := by
    rw [gpPiece sa left g z, gpPiece sb right g z]
    exact Finset.sum_filter_add_sum_filter_not T (fun p => k p < i) _
  obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hb
  have xa : x ∈ A := Finset.mem_filter.mpr ⟨hx,by have := miss x hx; omega⟩
  have yb : y ∈ B := Finset.mem_filter.mpr ⟨hy,by omega⟩
  have ya : y ∉ A := fun h => (Finset.mem_filter.mp yb).2 (Finset.mem_filter.mp h).2
  have xb : x ∉ B := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp xa).2
  have pa := gpPositive (sa.trans ht) ⟨x,xa⟩ ⟨y,ht hy,ya⟩
  have pb := gpPositive (sb.trans ht) ⟨y,yb⟩ ⟨x,ht hx,xb⟩
  have d := add f zero
  have e := add per (fun p q h => if_neg h)
  by_cases a : Cut n A f < 0
  · have l := least A (sa.trans ht) a
    omega
  · have l := least B (sb.trans ht) (by omega)
    omega

/-- Choose a violated cut of least perimeter. A gap on either side splits
that side into separated nonempty pieces. At least one still violates the
cut inequality, and each has strictly smaller perimeter. -/
theorem gaps {n : ℕ} {f : Cell → Cell → ℤ}
    (zero : ∀ p q, ¬ adjacent p q → f p q = 0)
    (badcut : ∃ T ⊆ Board n, Cut n T f < 0) :
    ∃ T ⊆ Board n, Cut n T f < 0 ∧ Gapless (T.image Prod.fst) ∧
      Gapless (T.image Prod.snd) ∧ Gapless ((Board n \ T).image Prod.fst) ∧
      Gapless ((Board n \ T).image Prod.snd) := by
  let family := (Board n).powerset.filter fun T => Cut n T f < 0
  have ne : family.Nonempty := by
    obtain ⟨U,hu,neg⟩ := badcut
    exact ⟨U,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu,neg⟩⟩
  obtain ⟨T,t,minimal⟩ := Finset.exists_min_image family (fun U => Cut n U per) ne
  obtain ⟨u,neg⟩ := Finset.mem_filter.mp t
  have ht := Finset.mem_powerset.mp u
  have least : ∀ U ⊆ Board n, Cut n U f < 0 → Cut n T per ≤ Cut n U per :=
    fun U hu h => minimal U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu,h⟩)
  let g := fun p q => f q p
  have rev : ∀ p q, ¬ adjacent p q → g p q = 0 :=
    fun p q h => zero _ _ (mt revAdj.mpr h)
  have worse : Cut n (Board n \ T) g < 0 := by
    rw [flipCut ht]
    exact neg
  have best : ∀ U ⊆ Board n, Cut n U g < 0 →
      Cut n (Board n \ T) per ≤ Cut n U per := by
    intro U hu h
    have l := least (Board n \ U) Finset.sdiff_subset (by rw [flipCut hu]; exact h)
    rw [flipPer hu] at l
    rw [flipPer ht]
    exact l
  have r (p q : Cell) (e : adjacent p q) : p.1 ≤ q.1 + 1 := by unfold adjacent at e; omega
  have c (p q : Cell) (e : adjacent p q) : p.2 ≤ q.2 + 1 := by unfold adjacent at e; omega
  exact ⟨T,ht,neg,gpProjection zero ht neg least _ r,gpProjection zero ht neg least _ c,
    gpProjection rev Finset.sdiff_subset worse best _ r,
    gpProjection rev Finset.sdiff_subset worse best _ c⟩
/-- Membership changing along a line gives a crossing in either orientation. -/
private theorem lnChange {n a b : ℕ} (P : ℕ → Prop)
    (ha : a < n) (hb : b < n) (pa : P a) (pb : ¬ P b) :
    ∃ i j : ℕ, i < n ∧ j < n ∧ P i ∧ ¬ P j ∧ (i+1 = j ∨ j+1 = i) := by
  by_contra h
  have uniform : ∀ i < n, P 0 ↔ P i := by
    intro i
    induction i with
    | zero => exact fun _ => Iff.rfl
    | succ i ih =>
      intro hi
      refine (ih (by omega)).trans ⟨?_,?_⟩
      · intro pi
        by_contra pn
        exact h ⟨i,i+1,by omega,hi,pi,pn,.inl rfl⟩
      · intro pn
        by_contra pi
        exact h ⟨i+1,i,hi,by omega,pn,pi,.inr rfl⟩
  exact pb ((uniform b hb).mp ((uniform a ha).mpr pa))

private theorem lnRow {n : ℕ} {V : Finset Cell} (hv : V ⊆ Board n) {r : ℕ}
    (hit : r ∈ V.image Prod.fst) (miss : r ∈ (Board n \ V).image Prod.fst) :
    ∃ p ∈ V, ∃ q ∈ Board n \ V, p.1 = r ∧ adjacent p q ∧ p.2 ≠ q.2 := by
  obtain ⟨⟨s,a⟩,ha,eq⟩ := Finset.mem_image.mp hit
  obtain ⟨⟨t,b⟩,hb,eq'⟩ := Finset.mem_image.mp miss
  change s = r at eq
  change t = r at eq'
  subst s t
  obtain ⟨hb',hb''⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨i,j,_,hj,hi,hj',edge⟩ := lnChange (n := n) (a := a) (b := b)
    (fun k => (r,k) ∈ V) (bd.mp (hv ha)).2 (bd.mp hb').2 ha hb''
  exact ⟨(r,i),hi,(r,j),Finset.mem_sdiff.mpr ⟨bd.mpr ⟨(bd.mp hb').1,hj⟩,hj'⟩,
    rfl,.inl ⟨rfl,edge⟩,by change i ≠ j; omega⟩

private theorem lnCol {n : ℕ} {V : Finset Cell} (hv : V ⊆ Board n) {c : ℕ}
    (hit : c ∈ V.image Prod.snd) (miss : c ∈ (Board n \ V).image Prod.snd) :
    ∃ p ∈ V, ∃ q ∈ Board n \ V, p.2 = c ∧ adjacent p q ∧ p.1 ≠ q.1 := by
  obtain ⟨⟨a,s⟩,ha,eq⟩ := Finset.mem_image.mp hit
  obtain ⟨⟨b,t⟩,hb,eq'⟩ := Finset.mem_image.mp miss
  change s = c at eq
  change t = c at eq'
  subst s t
  obtain ⟨hb',hb''⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨i,j,_,hj,hi,hj',edge⟩ := lnChange (n := n) (a := a) (b := b)
    (fun k => (k,c) ∈ V) (bd.mp (hv ha)).1 (bd.mp hb').1 ha hb''
  exact ⟨(i,c),hi,(j,c),Finset.mem_sdiff.mpr ⟨bd.mpr ⟨hj,(bd.mp hb').2⟩,hj'⟩,
    rfl,.inr ⟨rfl,edge⟩,by change i ≠ j; omega⟩

/-- Project the endpoints of counted edges. Each occupied line contributes
at least one to the cut, even if it contains several crossing edges. -/
private theorem lnCount {n : ℕ} {V : Finset Cell} {A : Finset ℕ}
    (k : Cell → ℕ) (P : Cell → Cell → Prop)
    (hits : ∀ i ∈ A, ∃ p ∈ V, ∃ q ∈ Board n \ V, k p = i ∧ P p q) :
    (A.card : ℤ) ≤ Cut n V (fun p q => if P p q then 1 else 0) := by
  let U := Board n \ V
  let W := V.filter fun p => ∃ q ∈ U, P p q
  have sub : A ⊆ W.image k := by
    intro i hi
    obtain ⟨p,hp,q,hq,eq,h⟩ := hits i hi
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,q,hq,h⟩,eq⟩
  calc
    (A.card : ℤ) ≤ (W.card : ℤ) := by
      exact_mod_cast (Finset.card_le_card sub).trans Finset.card_image_le
    _ = ∑ p ∈ V, if ∃ q ∈ U, P p q then (1 : ℤ) else 0 := by
      rw [Finset.sum_boole]
    _ ≤ _ := by
      unfold Cut
      refine Finset.sum_le_sum fun p _ => ?_
      rw [Finset.sum_boole]
      split
      · rename_i h
        obtain ⟨q,hq,h⟩ := h
        have pos : 0 < ((Board n \ V).filter (P p)).card :=
          Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,h⟩⟩
        exact_mod_cast (show 1 ≤ ((Board n \ V).filter (P p)).card from pos)
      · omega

private def lnWide (n : ℕ) (V : Finset Cell) :=
  (∀ i < n, i ∈ V.image Prod.fst) ∧ (∀ j < n, j ∈ V.image Prod.snd)

/-- A cut shorter than the side length leaves one side meeting every line. -/
private theorem lnAlternative {n : ℕ} {T : Finset Cell} (ht : T ⊆ Board n)
    (small : Cut n T per < (n : ℤ)) : lnWide n (Board n \ T) ∨ lnWide n T := by
  let U := Board n \ T
  have part (i j : ℕ) (hi : i < n) (hj : j < n) : (i,j) ∈ T ∨ (i,j) ∈ U := by
    by_cases h : (i,j) ∈ T
    · exact .inl h
    · exact .inr (Finset.mem_sdiff.mpr ⟨bd.mpr ⟨hi,hj⟩,h⟩)
  have x : (∀ i < n, i ∈ U.image Prod.fst) ∨ (∀ j < n, j ∈ T.image Prod.snd) := by
    by_cases h : ∀ i < n, i ∈ U.image Prod.fst
    · exact .inl h
    right
    intro j hj
    by_contra b
    apply h
    intro i hi
    rcases part i j hi hj with t|u
    · exact (b (Finset.mem_image_of_mem Prod.snd t)).elim
    · exact Finset.mem_image_of_mem Prod.fst u
  have y : (∀ j < n, j ∈ U.image Prod.snd) ∨ (∀ i < n, i ∈ T.image Prod.fst) := by
    by_cases h : ∀ j < n, j ∈ U.image Prod.snd
    · exact .inl h
    right
    intro i hi
    by_contra b
    apply h
    intro j hj
    rcases part i j hi hj with t|u
    · exact (b (Finset.mem_image_of_mem Prod.fst t)).elim
    · exact Finset.mem_image_of_mem Prod.snd u
  rcases x with x|x <;> rcases y with y|y
  · exact .inl ⟨x,y⟩
  · have bound : ((Finset.range n).card : ℤ) ≤ Cut n T per := by
      apply lnCount Prod.fst adjacent
      intro i hi
      have lt := Finset.mem_range.mp hi
      obtain ⟨p,hp,q,hq,e,a,_⟩ := lnRow ht (y i lt) (x i lt)
      exact ⟨p,hp,q,hq,e,a⟩
    rw [Finset.card_range] at bound
    exact (not_le_of_gt small bound).elim
  · have bound : ((Finset.range n).card : ℤ) ≤ Cut n T per := by
      apply lnCount Prod.snd adjacent
      intro i hi
      have lt := Finset.mem_range.mp hi
      obtain ⟨p,hp,q,hq,e,a,_⟩ := lnCol ht (x i lt) (y i lt)
      exact ⟨p,hp,q,hq,e,a⟩
    rw [Finset.card_range] at bound
    exact (not_le_of_gt small bound).elim
  · exact .inr ⟨y,x⟩

private theorem lnCover {n : ℕ} {V F : Finset Cell} {R C M : Finset ℕ} {k : Cell → ℕ}
    (cover : Covers F k M) (gap : Gapless (V.image k))
    (mark : ∃ i ∈ V.image k, i ∉ M)
    (charge : ∀ i ∈ V.image k, i ∈ M →
      ∃ p ∈ V, ∃ q ∈ Board n \ V, k p = i ∧ adjacent p q ∧ ¬ Good R C p q) :
    4 * ((V ∩ F).card : ℤ) ≤ Cut n V (bad R C) := by
  have sub : V ∩ F ⊆ F.filter (fun p => k p ∈ V.image k) := by
    intro p hp
    obtain ⟨hv,hf⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_filter.mpr ⟨hf,Finset.mem_image_of_mem k hv⟩
  have size := Finset.card_le_card sub
  have count := cover _ gap mark
  have bound : ((V.image k ∩ M).card : ℤ) ≤ Cut n V (bad R C) := by
    have eq : bad R C = fun p q =>
        @ite ℤ (adjacent p q ∧ ¬ Good R C p q) (Classical.propDecidable _) 1 0 := by
      funext p q
      unfold bad
      by_cases h : adjacent p q ∧ ¬ Good R C p q
      · simp only [if_pos h]
      · simp only [if_neg h]
    rw [eq]
    apply lnCount k (fun p q => adjacent p q ∧ ¬ Good R C p q)
    intro i hi
    obtain ⟨hi,hm⟩ := Finset.mem_inter.mp hi
    exact charge i hi hm
  omega

/-- One unmarked crossing activates the cover inequality on its axis.
Every marked line meeting V on the same axis has its own bad crossing. -/
private theorem lnSide {n : ℕ} {V : Finset Cell} (hv : V ⊆ Board n)
    {R C : Finset ℕ} {F : Finset Cell} (hr : Covers F Prod.fst R) (hc : Covers F Prod.snd C)
    (tr : Gapless (V.image Prod.fst)) (tc : Gapless (V.image Prod.snd))
    (wide : lnWide n (Board n \ V)) (any : Cut n V (bad R C) < Cut n V per) :
    4 * ((V ∩ F).card : ℤ) ≤ Cut n V (bad R C) := by
  have good : ∃ p ∈ V, ∃ q ∈ Board n \ V, adjacent p q ∧ Good R C p q := by
    by_contra no
    apply not_le_of_gt any
    unfold Cut
    refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
    by_cases h : adjacent p q
    · have ng : ¬ Good R C p q := fun g => no ⟨p,hp,q,hq,h,g⟩
      simp [per,bad,h,ng]
    · simp [per,bad,h]
  obtain ⟨p,hp,q,_,_,h⟩ := good
  rcases h with ⟨_,r⟩|⟨_,c⟩
  · refine lnCover hr tr ⟨p.1,Finset.mem_image_of_mem Prod.fst hp,r⟩ ?_
    intro i hi hm
    have lt : i < n := by
      obtain ⟨v,hv',rfl⟩ := Finset.mem_image.mp hi
      exact (bd.mp (hv hv')).1
    obtain ⟨v,hv',w,hw,eq,a,ne⟩ := lnRow hv hi (wide.1 i lt)
    refine ⟨v,hv',w,hw,eq,a,?_⟩
    rintro (⟨_,b⟩|⟨e,_⟩)
    · exact b (eq.symm ▸ hm)
    · exact ne e
  · refine lnCover hc tc ⟨p.2,Finset.mem_image_of_mem Prod.snd hp,c⟩ ?_
    intro i hi hm
    have lt : i < n := by
      obtain ⟨v,hv',rfl⟩ := Finset.mem_image.mp hi
      exact (bd.mp (hv hv')).2
    obtain ⟨v,hv',w,hw,eq,a,ne⟩ := lnCol hv hi (wide.2 i lt)
    refine ⟨v,hv',w,hw,eq,a,?_⟩
    rintro (⟨e,_⟩|⟨_,b⟩)
    · exact ne e
    · exact b (eq.symm ▸ hm)

theorem lines {n : ℕ} (hn : 1000 ≤ n) (T : Finset Cell) (ht : T ⊆ Board n)
    {R C : Finset ℕ} {F : Finset Cell} (hr : Covers F Prod.fst R) (hc : Covers F Prod.snd C)
    (tr : Gapless (T.image Prod.fst)) (tc : Gapless (T.image Prod.snd))
    (ur : Gapless ((Board n \ T).image Prod.fst)) (uc : Gapless ((Board n \ T).image Prod.snd))
    (small : Cut n T per < (n : ℤ)) (any : Cut n T (bad R C) < Cut n T per) :
    4 * ((T ∩ F).card : ℤ) ≤ Cut n T (bad R C) ∨
    4 * (((Board n \ T) ∩ F).card : ℤ) ≤ Cut n (Board n \ T) (bad R C) := by
  have _ := hn
  rcases lnAlternative ht small with w|w
  · exact .inl (lnSide ht hr hc tr tc w any)
  · right
    apply lnSide (Finset.sdiff_subset : Board n \ T ⊆ Board n) hr hc ur uc
    · rw [Finset.sdiff_sdiff_eq_self ht]
      exact w
    · rw [flipBad ht R C,flipPer ht]
      exact any

theorem spoilSize (n : ℕ) (m : Cell → Cell) :
    (Spoil n m).card ≤ (Holes n m).card + 4 := by
  unfold Spoil
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add_left
  have bound (a b c d : Cell) : ({a,b,c,d} : Finset Cell).card ≤ 4 := by
    have h := Finset.card_insert_le a ({b,c,d} : Finset Cell)
    have i := Finset.card_insert_le b ({c,d} : Finset Cell)
    have j := Finset.card_insert_le c ({d} : Finset Cell)
    rw [Finset.card_singleton] at j
    omega
  exact bound _ _ _ _

private theorem capTotal (n : ℕ) (m : Cell → Cell) (R C : Finset ℕ) (T : Finset Cell) :
    Cut n T (Cap m R C) = 6 * Cut n T (out m) - Cut n T per + Cut n T (bad R C) := by
  have point (p q : Cell) : Cap m R C p q = 6 * out m p q - per p q + bad R C p q := by
    by_cases a : adjacent p q
    · by_cases b : Forward m p q <;> by_cases c : Good R C p q <;>
        norm_num [Cap,out,per,bad,a,b,c]
    · simp [Cap,out,per,bad,a]
  simp only [Cut,point,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]

/-- A large perimeter absorbs all defects globally. On a smaller cut
with contiguous projections we charge the local defects to the marked
lines on whichever side contains neither a full row nor a full column. -/
theorem bounds {n : ℕ} {m : Cell → Cell} {R C : Finset ℕ}
    (hn : 1000 ≤ n) (pm : packing n m) (few : 100 * (Holes n m).card ≤ n)
    (hr : Covers (Spoil n m) Prod.fst R) (hc : Covers (Spoil n m) Prod.snd C)
    (T : Finset Cell) (ht : T ⊆ Board n)
    (tr : Gapless (T.image Prod.fst)) (tc : Gapless (T.image Prod.snd))
    (ur : Gapless ((Board n \ T).image Prod.fst)) (uc : Gapless ((Board n \ T).image Prod.snd)) :
    0 ≤ Cut n T (Cap m R C) := by
  have o : 0 ≤ Cut n T (out m) :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => by unfold out; split <;> omega
  have b : 0 ≤ Cut n T (bad R C) :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => by unfold bad; split <;> omega
  rw [capTotal]
  by_cases any : Cut n T (bad R C) < Cut n T per
  · have h := (flux hn pm T ht).1
    by_cases small : Cut n T per < (n : ℤ)
    · rcases lines hn T ht hr hc tr tc ur uc small any with h₁|h₂
      · omega
      · have h' := (flux hn pm (Board n \ T) Finset.sdiff_subset).2
        rw [Finset.sdiff_sdiff_eq_self ht,flipPer ht] at h'
        rw [flipBad ht] at h₂
        omega
    · have size := (Finset.card_le_card (Finset.inter_subset_right
        (s₁ := T) (s₂ := Spoil n m))).trans (spoilSize n m)
      omega
  · omega

private theorem reverseF {n : ℕ} {m : Cell → Cell} (pm : packing n m)
    {p q : Cell} (hp : p ∈ Board n) (hq : q ∈ Board n) (e : adjacent p q) :
    Forward m q p ↔ ¬ Forward m p q := by
  have flip : Black q ↔ ¬ Black p := by unfold Black; unfold adjacent at e; omega
  have inv : m q = p ↔ m p = q := by
    constructor
    · intro h; rw [← h]; exact (pm q (bd.mp hq)).2.1
    · intro h; rw [← h]; exact (pm p (bd.mp hp)).2.1
  unfold Forward
  rw [flip, inv]
  tauto

theorem startFlow {n : ℕ} {m : Cell → Cell} (pm : packing n m) (R C : Finset ℕ) :
    Viable (Board n) (Cap m R C) (fun p q => out m p q - out m q p) := by
  constructor
  · intro p q; ring
  intro p hp q hq
  dsimp only
  by_cases e : adjacent p q
  · have h := reverseF pm hp hq e
    by_cases b : Forward m p q <;> by_cases g : Good R C p q <;>
      norm_num [out,Cap,e,revAdj.mp e,h,b,g]
  · simp [out,Cap,e,mt revAdj.mpr e]

/-- Integrate across horizontal edges, starting at the top boundary. -/
private noncomputable def igG (f : Cell → Cell → ℤ) (p : Cell) : ℤ :=
  -(∑ k ∈ Finset.range p.1, f (k,p.2-1) (k,p.2))

private theorem igStep (f : Cell → Cell → ℤ) (i j : ℕ) :
    igG f (i,j) - igG f (i+1,j) = f (i,j-1) (i,j) := by
  simp only [igG, Finset.sum_range_succ]
  omega

/-- Missing neighbors contribute zero, including the coincident neighbors
created by truncated subtraction at the top and left sides. -/
private theorem igDiv {n : ℕ} {f : Cell → Cell → ℤ}
    (div : ∀ p, (∑ q ∈ Board n, f p q) = 0)
    (zero : ∀ p q, (p ∉ Board n ∨ q ∉ Board n ∨ ¬ adjacent p q) → f p q = 0)
    (i j : ℕ) :
    f (i,j) (i,j+1) + f (i,j) (i,j-1) + f (i,j) (i+1,j) + f (i,j) (i-1,j) = 0 := by
  have sum (r : Cell) : (∑ q ∈ Board n, if q = r then f (i,j) q else 0) = f (i,j) r := by
    rw [Finset.sum_ite_eq']
    split
    · rfl
    · exact (zero _ _ (Or.inr (Or.inl (by assumption)))).symm
  have splitSum (q : Cell) : f (i,j) q =
      (if q = (i,j+1) then f (i,j) q else 0) +
      (if q = (i,j-1) then f (i,j) q else 0) +
      (if q = (i+1,j) then f (i,j) q else 0) +
      (if q = (i-1,j) then f (i,j) q else 0) := by
    by_cases h : adjacent (i,j) q
    · rcases q with ⟨a,b⟩
      simp only [adjacent, Prod.mk.injEq] at *
      split_ifs <;> omega
    · simp [zero _ _ (Or.inr (Or.inr h))]
  have d := div (i,j)
  conv at d => lhs; arg 2; ext q; rw [splitSum q]
  simpa only [Finset.sum_add_distrib, sum] using d

/-- Conservation propagates the vertical-edge identity from the top row. -/
private theorem igIntegrate {n : ℕ} (f : Cell → Cell → ℤ)
    (sk : ∀ p q, f p q = -f q p)
    (div : ∀ p, (∑ q ∈ Board n, f p q) = 0)
    (zero : ∀ p q, (p ∉ Board n ∨ q ∉ Board n ∨ ¬ adjacent p q) → f p q = 0) :
    (∀ i j : ℕ, igG f (i,j+1) - igG f (i,j) = f (i-1,j) (i,j)) ∧
    (∀ p : Cell, (p.1 = 0 ∨ p.2 = 0 ∨ n ≤ p.1 ∨ n ≤ p.2) → igG f p = 0) := by
  have self (p : Cell) : f p p = 0 := by have h := sk p p; omega
  have horiz (i j : ℕ) : igG f (i,j+1) - igG f (i,j) = f (i-1,j) (i,j) := by
    induction i with
    | zero => simp [igG,self]
    | succ i ih =>
      have d := igDiv div zero i j
      have a := igStep f i j
      have b := igStep f i (j+1)
      have c := sk (i,j) (i,j-1)
      have e := sk (i,j) (i-1,j)
      simp only [Nat.add_sub_cancel] at b ⊢
      omega
  refine ⟨horiz,?_⟩
  rintro ⟨i,j⟩ h
  change i = 0 ∨ j = 0 ∨ n ≤ i ∨ n ≤ j at h
  rcases h with rfl|rfl|h|h
  · simp [igG]
  · simp [igG,self]
  · induction j with
    | zero => simp [igG,self]
    | succ j ih =>
      have v := horiz i j
      rw [zero _ _ (Or.inr (Or.inl (by simp [bd,onBoard, Nat.not_lt.mpr h]))), ih] at v
      simpa using v
  · have z (k : ℕ) : f (k,j-1) (k,j) = 0 :=
      zero _ _ (Or.inr (Or.inl (by simp [bd,onBoard, Nat.not_lt.mpr h])))
    simp [igG,z]

/-- Distance to the nearer end, counting only unmarked indices. -/
private def igCount (A : Finset ℕ) (i : ℕ) := (Finset.range i \ A).card
private def igDist (n : ℕ) (A : Finset ℕ) (i : ℕ) :=
  min (igCount A i) (igCount A n - igCount A i)
private def igTent (n : ℕ) (R C : Finset ℕ) (p : Cell) : ℤ :=
  (min (igDist n R p.1) (igDist n C p.2) : ℕ)

private theorem igDStep (n : ℕ) (A : Finset ℕ) (i : ℕ) :
    igDist n A i ≤ igDist n A (i+1) + 1 ∧
    igDist n A (i+1) ≤ igDist n A i + 1 ∧
    (i ∈ A → igDist n A i = igDist n A (i+1)) := by
  unfold igDist
  by_cases h : i ∈ A
  · have e : igCount A (i+1) = igCount A i := by
      rw [igCount,Finset.range_add_one,Finset.insert_sdiff_of_mem _ h]
      rfl
    rw [e]
    omega
  · have e : igCount A (i+1) = igCount A i + 1 := by
      rw [igCount,Finset.range_add_one,Finset.insert_sdiff_of_notMem _ h,
        Finset.card_insert_of_notMem (by simp)]
      rfl
    rw [e]
    refine ⟨?_,?_,fun hi => (h hi).elim⟩ <;> omega

private theorem igRim (n : ℕ) (R C : Finset ℕ) (p : Cell)
    (hp : p.1 = 0 ∨ p.2 = 0 ∨ n ≤ p.1 ∨ n ≤ p.2) : igTent n R C p = 0 := by
  have vanish (A : Finset ℕ) (i : ℕ) (hi : i = 0 ∨ n ≤ i) : igDist n A i = 0 := by
    rcases hi with rfl|h
    · simp [igDist,igCount]
    · have mono : igCount A n ≤ igCount A i := by
        apply Finset.card_le_card
        exact Finset.sdiff_subset_sdiff (Finset.range_mono h) (Finset.Subset.refl _)
      unfold igDist
      omega
  unfold igTent
  rcases hp with h|h|h|h
  · simp [vanish R p.1 (Or.inl h)]
  · simp [vanish C p.2 (Or.inl h)]
  · simp [vanish R p.1 (Or.inr h)]
  · simp [vanish C p.2 (Or.inr h)]

private theorem igPeak {n : ℕ} {R C : Finset ℕ} (hr : 6 * R.card ≤ n)
    (hc : 6 * C.card ≤ n) : (n : ℤ) ≤ 3 * igTent n R C (n/2,n/2) + 2 := by
  have lower (A : Finset ℕ) (h : 6 * A.card ≤ n) : n ≤ 3 * igDist n A (n/2) + 2 := by
    have count (i : ℕ) : i ≤ igCount A i + A.card := by
      simpa [igCount] using (Finset.card_le_card_sdiff_add_card
        (s := Finset.range i) (t := A))
    have a := count n
    have b := count (n/2)
    have c : igCount A (n/2) ≤ n/2 := by
      simpa [igCount] using Finset.card_le_card
        (Finset.sdiff_subset : Finset.range (n/2) \ A ⊆ Finset.range (n/2))
    unfold igDist
    omega
  have a := lower R hr
  have b := lower C hc
  dsimp only [igTent]
  omega

/-- The extra unit on a good edge is already reserved in the capacity.
Floor division turns a difference of at most six into a step of at most one. -/
private theorem igRound {n : ℕ} {m : Cell → Cell} {R C : Finset ℕ}
    {f : Cell → Cell → ℤ} {p q : Cell} {a b s t : ℤ}
    (zero : ∀ p q, (p ∉ Board n ∨ q ∉ Board n ∨ ¬ adjacent p q) → f p q = 0)
    (cap : ∀ p ∈ Board n, ∀ q ∈ Board n, f p q ≤ Cap m R C p q)
    (adj : adjacent p q) (edge : a-b = f p q) (unit : |s-t| ≤ 1)
    (flat : ¬ Good R C p q → s = t)
    (rim : p ∉ Board n ∨ q ∉ Board n → s = t) :
    (a+s)/6 - (b+t)/6 ≤ 1 ∧ ((b+t)/6 < (a+s)/6 → Forward m p q) := by
  have delta := abs_le.mp unit
  by_cases h : p ∈ Board n ∧ q ∈ Board n
  · have d := cap p h.1 q h.2
    rw [Cap, if_pos adj] at d
    by_cases g : Good R C p q
    · rw [if_pos g] at d
      by_cases e : Forward m p q
      · rw [if_pos e] at d
        exact ⟨by omega, fun _ => e⟩
      · rw [if_neg e] at d
        omega
    · rw [if_neg g] at d
      have eq := flat g
      by_cases e : Forward m p q
      · rw [if_pos e] at d
        exact ⟨by omega, fun _ => e⟩
      · rw [if_neg e] at d
        omega
  · have ho : p ∉ Board n ∨ q ∉ Board n := not_and_or.mp h
    have eq := rim ho
    have z := zero p q (by tauto)
    omega

private theorem igOK {n : ℕ} {m : Cell → Cell} {R C : Finset ℕ}
    {f : Cell → Cell → ℤ} {p q : Cell} {a b s t : ℤ}
    (sk : ∀ p q, f p q = -f q p)
    (zero : ∀ p q, (p ∉ Board n ∨ q ∉ Board n ∨ ¬ adjacent p q) → f p q = 0)
    (cap : ∀ p ∈ Board n, ∀ q ∈ Board n, f p q ≤ Cap m R C p q)
    (adj : adjacent p q) (edge : a-b = f p q) (unit : |s-t| ≤ 1)
    (flat : ¬ Good R C p q → s = t)
    (rim : p ∉ Board n ∨ q ∉ Board n → s = t) :
    |(a+s)/6 - (b+t)/6| ≤ 1 ∧ ((b+t)/6 < (a+s)/6 → Forward m p q) ∧
      ((a+s)/6 < (b+t)/6 → Forward m q p) := by
  have fst := igRound zero cap adj edge unit flat rim
  have snd := igRound zero cap (revAdj.mp adj)
    (show b-a = f q p by rw [sk q p, ← edge]; omega)
    ((abs_sub_comm t s).trans_le unit) (fun h => (flat (mt revGood.mp h)).symm)
    (fun h => (rim h.symm).symm)
  exact ⟨abs_le.mpr ⟨by omega, fst.1⟩, fst.2, snd.2⟩

/-- Choose the sign of the tent so that the two heights reinforce each
other at the center. The loss on flooring is strictly less than one. -/
theorem integrate {n : ℕ} {m : Cell → Cell} {R C : Finset ℕ} (hn : 1000 ≤ n)
    (_pm : packing n m) (hr : 6 * R.card ≤ n) (hc : 6 * C.card ≤ n)
    (f : Cell → Cell → ℤ) (sk : ∀ p q, f p q = -f q p)
    (div : ∀ p, (∑ q ∈ Board n, f p q) = 0)
    (zero : ∀ p q, (p ∉ Board n ∨ q ∉ Board n ∨ ¬ adjacent p q) → f p q = 0)
    (cap : ∀ p ∈ Board n, ∀ q ∈ Board n, f p q ≤ Cap m R C p q) :
    let black := fun p : Cell => (p.1 + p.2) % 2 = 0
    let ok := fun (p q : Cell) (a b : ℤ) => |a-b| ≤ 1 ∧
      (b < a → (black p ↔ m p = q)) ∧ (a < b → (black q ↔ m q = p))
    ∃ u : Cell → ℤ, (n : ℤ) ≤ 22 * |u (n/2,n/2)| ∧
      (∀ p : Cell, (p.1 = 0 ∨ p.2 = 0 ∨ n ≤ p.1 ∨ n ≤ p.2) → u p = 0) ∧
      (∀ i < n, ∀ j < n,
        ok (i,j) (i,j+1) (u (i,j+1)) (u (i+1,j+1)) ∧
        ok (i,j) (i+1,j) (u (i+1,j+1)) (u (i+1,j))) := by
  -- All orientation information needed below is already encoded in cap.
  obtain ⟨v, border⟩ := igIntegrate f sk div zero
  let mid : Cell := (n/2,n/2)
  obtain ⟨h,sign,peak⟩ : ∃ h : Cell → ℤ, (h = igTent n R C ∨ h = fun p => -igTent n R C p) ∧
      (n : ℤ) ≤ 22 * |(igG f mid + h mid)/6| := by
    have top : (n : ℤ) ≤ 3 * igTent n R C mid + 2 := igPeak hr hc
    by_cases g : 0 ≤ igG f mid
    · exact ⟨igTent n R C, Or.inl rfl, le_trans (by omega) (mul_le_mul_of_nonneg_left
        (le_abs_self _) (by decide : (0 : ℤ) ≤ 22))⟩
    · refine ⟨fun p => -igTent n R C p, Or.inr rfl, ?_⟩
      dsimp only
      apply le_trans _ (mul_le_mul_of_nonneg_left (neg_le_abs _) (by decide : (0 : ℤ) ≤ 22))
      omega
  have rim (p : Cell) (hp : p.1 = 0 ∨ p.2 = 0 ∨ n ≤ p.1 ∨ n ≤ p.2) : h p = 0 := by
    rcases sign with rfl|rfl <;> simp [igRim n R C p hp]
  have dist (p q : Cell) : |h p - h q| = |igTent n R C p - igTent n R C q| := by
    rcases sign with rfl|rfl
    · rfl
    · rw [neg_sub_neg, abs_sub_comm]
  refine ⟨fun p => (igG f p + h p)/6, peak, ?_, ?_⟩
  · intro p hp
    dsimp only
    rw [border p hp, rim p hp]
    rfl
  intro i hi j hj
  constructor
  · apply igOK (p := (i,j)) (q := (i,j+1)) sk zero cap (Or.inl ⟨rfl,Or.inl rfl⟩)
    · exact igStep f i (j+1)
    · rw [dist,abs_le]
      have d := igDStep n R i
      dsimp only [igTent]
      omega
    · intro no
      have a : i ∈ R := by
        by_contra hn'
        exact no (Or.inl ⟨rfl,hn'⟩)
      apply sub_eq_zero.mp
      apply abs_eq_zero.mp
      rw [dist]
      simp [igTent,(igDStep n R i).2.2 a]
    · intro off
      simp only [bd,onBoard] at off
      have a : n ≤ j+1 := by omega
      rw [rim (i,j+1) (Or.inr (Or.inr (Or.inr a))),
          rim (i+1,j+1) (Or.inr (Or.inr (Or.inr a)))]
  · apply igOK (p := (i,j)) (q := (i+1,j)) sk zero cap (Or.inr ⟨rfl,Or.inl rfl⟩)
    · exact v (i+1) j
    · rw [dist,abs_le]
      have d := igDStep n C j
      dsimp only [igTent]
      omega
    · intro no
      have a : j ∈ C := by
        by_contra hn'
        exact no (Or.inr ⟨rfl,hn'⟩)
      apply sub_eq_zero.mp
      apply abs_eq_zero.mp
      rw [dist]
      simp [igTent,(igDStep n C j).2.2 a]
    · intro off
      simp only [bd,onBoard] at off
      have a : n ≤ i+1 := by omega
      rw [rim (i+1,j+1) (Or.inr (Or.inr (Or.inl a))),
          rim (i+1,j) (Or.inr (Or.inr (Or.inl a)))]

end OMA.P_mo_509392_R1_H2_R1_H1_R1_H1_R1_H1

open OMA.P_mo_509392_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_509392_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hn m pm few
  change 100 * (Holes n m).card ≤ n at few
  obtain ⟨R,sr,hr⟩ := makeCover (Spoil n m) Prod.fst
  obtain ⟨C,sc,hc⟩ := makeCover (Spoil n m) Prod.snd
  have size := spoilSize n m
  have cuts (T : Finset Cell) (ht : T ⊆ Board n) : 0 ≤ Cut n T (Cap m R C) := by
    by_contra! neg
    obtain ⟨V,hv,b,tr,tc,ur,uc⟩ := gaps (n := n) (f := Cap m R C)
      (fun _ _ h => by simp [Cap,h]) ⟨T,ht,neg⟩
    exact (not_lt_of_ge (bounds hn pm few hr hc V hv tr tc ur uc)) b
  obtain ⟨f,⟨sk,cap⟩,div⟩ := circulate (startFlow pm R C) cuts
  let g := fun p q => if p ∈ Board n ∧ q ∈ Board n then f p q else 0
  have same {p q : Cell} (hp : p ∈ Board n) (hq : q ∈ Board n) : g p q = f p q :=
    if_pos ⟨hp,hq⟩
  apply integrate (R := R) (C := C) hn pm (by omega) (by omega) g
  · intro p q
    by_cases hp : p ∈ Board n
    · by_cases hq : q ∈ Board n
      · rw [same hp hq,same hq hp,sk p q]
      · simp [g,hq]
    · simp [g,hp]
  · intro p
    by_cases hp : p ∈ Board n
    · exact (Finset.sum_congr rfl (fun _ hq => same hp hq)).trans (div p hp)
    · simp [g,hp]
  · intro p q e
    by_cases h : p ∈ Board n ∧ q ∈ Board n
    · rw [same h.1 h.2]
      have a := (e.resolve_left (not_not.mpr h.1)).resolve_left (not_not.mpr h.2)
      have b := cap p h.1 q h.2
      have c := cap q h.2 p h.1
      rw [Cap,if_neg a] at b
      rw [Cap,if_neg (mt revAdj.mpr a)] at c
      have d := sk p q
      omega
    · exact if_neg h
  · intro p hp q hq
    rw [same hp hq]
    exact cap p hp q hq
