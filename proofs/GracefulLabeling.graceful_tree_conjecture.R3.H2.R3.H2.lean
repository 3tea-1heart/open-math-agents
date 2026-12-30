import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R3
-- Credit: @Zac0dev

open Finset SimpleGraph

namespace ForkLabels

variable {W : Type} [DecidableEq W]

/- Demand coverage of both vertex and edge labels. Counting the vertices
will then give injectivity, without separate disjointness checks. -/
def Covers (n : W → ℕ) (s : Finset W) (X Y : Finset ℕ) : Prop :=
  ∃ (f : W → ℕ) (L : W → Finset ℕ), (∀ v ∈ s, (L v).card = n v) ∧
    (∀ i ∈ X, ∃ v ∈ s, i = f v ∨ i ∈ L v) ∧
    (∀ d ∈ Y, ∃ v ∈ s, d = f v ∨ ∃ i ∈ L v, Nat.dist (f v) i = d)

variable {n : W → ℕ} {s : Finset W} {X Y X' Y' : Finset ℕ}

lemma place {v : W} (hv : v ∈ s) (a : ℕ) (T : Finset ℕ)
    (size : T.card = n v) (rest : Covers n (s.erase v) X' Y')
    (lab : ∀ i ∈ X, i = a ∨ i ∈ T ∨ i ∈ X')
    (len : ∀ d ∈ Y, d = a ∨ (∃ i ∈ T, Nat.dist a i = d) ∨ d ∈ Y') :
    Covers n s X Y := by
  obtain ⟨f,L,hc,hx,hy⟩ := rest
  refine ⟨fun x => if x = v then a else f x, fun x => if x = v then T else L x, ?_, ?_, ?_⟩
  · intro x h
    dsimp only
    split
    · subst x; exact size
    · exact hc x (mem_erase.mpr ⟨by assumption,h⟩)
  · intro i hi
    rcases lab i hi with h|h|h
    · exact ⟨v,hv,by simp [h]⟩
    · exact ⟨v,hv,by simp [h]⟩
    obtain ⟨x,hx',he⟩ := hx i h
    obtain ⟨hne,hm⟩ := mem_erase.mp hx'
    exact ⟨x,hm,by simpa only [if_neg hne] using he⟩
  · intro d hd
    rcases len d hd with h|h|h
    · exact ⟨v,hv,by simp [h]⟩
    · exact ⟨v,hv,by simp only [if_true]; exact Or.inr h⟩
    obtain ⟨x,hx',he⟩ := hy d h
    obtain ⟨hne,hm⟩ := mem_erase.mp hx'
    exact ⟨x,hm,by simpa only [if_neg hne] using he⟩

/- During the odd steps all unused labels form one interval. During the
even steps they form two equally long strips at its ends. A reflection
preserves each of these shapes, including the full interval of odd length. -/
def band (l r t : ℕ) := Ico l (l + (t+1)/2) ∪ Ico (r-t/2) r

lemma band_size {l r t : ℕ} (h : l+t ≤ r) : (band l r t).card = t := by
  unfold band
  rw [card_union_of_disjoint, Nat.card_Ico, Nat.card_Ico]
  · omega
  · rw [Finset.disjoint_left]
    simp only [mem_Ico]
    omega

lemma band_symm {l r t x : ℕ} (h : l+t ≤ r) (hf : l+t = r ∨ t%2 = 0)
    (hx : x ∈ band l r t) : l+r-1-x ∈ band l r t := by
  simp only [band,mem_union,mem_Ico] at *
  omega

def hubs (a b k : ℕ) (hi : Bool) :=
  Ico (a - (k + (if hi then 1 else 0))/2) a ∪
  Ico b (b + (k + (if hi then 0 else 1))/2)

omit [DecidableEq W] in
lemma sum_even (he : ∀ i ∈ s, n i % 2 = 0) : s.sum n % 2 = 0 := by
  rw [Finset.sum_nat_mod]
  rw [sum_eq_zero he]
  rfl

omit [DecidableEq W] in
lemma pick (hs : s.Nonempty) :
    ∃ v ∈ s, (n v % 2 = 1 ∨ ∀ i ∈ s, n i % 2 = 0) ∧
      (0 < n v ∨ s.sum n = 0) := by
  by_cases h : ∃ i ∈ s, n i % 2 = 1
  · obtain ⟨i,hi,e⟩ := h
    exact ⟨i,hi,.inl e,.inl (by omega)⟩
  push Not at h
  have he : ∀ i ∈ s, n i % 2 = 0 := fun i hi => by have := h i hi; omega
  by_cases hp : ∃ i ∈ s, 0 < n i
  · obtain ⟨i,hi,e⟩ := hp
    exact ⟨i,hi,.inr he,.inl e⟩
  push Not at hp
  obtain ⟨i,hi⟩ := hs
  exact ⟨i,hi,.inr he,.inr (sum_eq_zero fun j hj => Nat.eq_zero_of_le_zero (hp j hj))⟩

lemma transfer {l r t a b : ℕ} (h : l+t ≤ r) (hf : l+t = r ∨ t%2 = 0)
    (hs : t ≠ 0 → l+r = a+b+1) :
    (band l r t).image (Nat.dist b) ⊆ (band l r t).image (Nat.dist a) := by
  intro d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  refine mem_image.mpr ⟨_,band_symm h hf hx,?_⟩
  simp only [band,mem_union,mem_Ico] at hx
  unfold Nat.dist
  omega

def current (a b : ℕ) (hi : Bool) := if hi then a-1 else b
def prior (a b : ℕ) (hi : Bool) := if hi then b-1 else a

/- Use the high and low hubs alternately. The active leaf labels must give
the same distances from the current hub as from the preceding hub.
Their endpoints add up to the sum of those two hubs. An odd step
trims one more label at one end than at the other. Once all counts
are even, shift just one endpoint and enlarge the middle gap. -/
set_option maxHeartbeats 1500000 in
lemma chain (s : Finset W) (n : W → ℕ) (a b l r : ℕ) (hi : Bool)
    (hb : 1 ≤ b) (ha : (s.card + (if hi then 1 else 0))/2 ≤ a)
    (fit : l+s.sum n ≤ r)
    (full : l+s.sum n = r ∨ ∀ i ∈ s, n i % 2 = 0)
    (bal : s.sum n ≠ 0 → l+r = current a b hi + prior a b hi + 1) :
    Covers n s (hubs a b s.card hi ∪ band l r (s.sum n))
      (hubs a b s.card hi ∪ (band l r (s.sum n)).image (Nat.dist (prior a b hi))) := by
  induction s using Finset.strongInductionOn generalizing a b l r hi with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      refine ⟨fun _ => 0, fun _ => ∅, ?_, ?_, ?_⟩ <;> cases hi <;> simp [band,hubs]
    obtain ⟨v,hv,ho,hp⟩ := pick (n := n) h
    let z := s.erase v
    have card : z.card + 1 = s.card := card_erase_add_one hv
    have eq : z.sum n + n v = s.sum n := sum_erase_add _ _ hv
    have allE (e : n v % 2 ≠ 1) : ∀ i ∈ s, n i % 2 = 0 := ho.resolve_left e
    have allZ (e : ∀ i ∈ s, n i % 2 = 0) : ∀ i ∈ z, n i % 2 = 0 :=
      fun i hi' => e i (mem_of_mem_erase hi')
    let m := if n v % 2 = 1 then n v / 2 else 0
    let L := l + m + if hi then 1 else 0
    let R := r - m - if hi then 0 else 1
    let A := if hi then a-1 else a
    let B := if hi then b else b+1
    have fz : L + z.sum n ≤ R ∨ s.sum n = 0 := by
      unfold L R m
      split_ifs <;> omega
    by_cases hz : s.sum n = 0
    · have zz : z.sum n = 0 := by omega
      have rest := ih z (erase_ssubset hv) A B 0 0 (!hi)
        (by unfold B; split <;> omega) (by unfold A; cases hi <;> simp_all only [Bool.not_false,Bool.not_true, Bool.false_eq_true, if_true, if_false] <;> omega)
        (by omega) (.inl (by omega)) (by omega)
      rw [zz] at rest
      refine place hv (current a b hi) ∅ (by simp; omega) rest ?_ ?_ <;>
        simp only [hz,band,hubs,current,A,B,image_empty,Ico_self,union_empty,
          Nat.add_zero,Nat.sub_zero,show (0+1)/2 = 0 from rfl] <;>
        cases hi <;> simp only [mem_union,mem_Ico,
          Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false] <;> omega
    have f := fz.resolve_right hz
    have f' : L + z.sum n = R ∨ ∀ i ∈ z, n i % 2 = 0 := by
      by_cases e : n v % 2 = 1
      · have := full.resolve_right (fun h' => by have := h' v hv; omega)
        left
        unfold L R m
        split_ifs <;> omega
      exact .inr (allZ (allE e))
    have hbal := bal hz
    have rest := ih z (erase_ssubset hv) A B L R (!hi)
      (by unfold B; split <;> omega)
      (by unfold A; cases hi <;> simp_all only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false] <;> omega)
      f f' (by
        intro hn
        have nz : z.card ≠ 0 := fun e => hn (by rw [card_eq_zero.mp e,sum_empty])
        unfold L R A B current prior at *
        cases hi <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false] at * <;> omega)
    have sub : band L R (z.sum n) ⊆ band l r (s.sum n) := by
      intro x hx
      simp only [band,mem_union,mem_Ico,L,R,m] at hx ⊢
      rcases full with e|e
      · split_ifs at * <;> omega
      · have := e v hv
        have := sum_even e
        have := sum_even (allZ e)
        split_ifs at * <;> omega
    have hub (i : ℕ) (hi' : i ∈ hubs a b s.card hi) :
        i = current a b hi ∨ i ∈ hubs A B z.card (!hi) := by
      cases hi <;> simp only [hubs,A,B,current,mem_union,mem_Ico,Bool.not_false,
        Bool.not_true,Bool.false_eq_true,if_true,if_false] at hi' ⊢ <;> omega
    have same : prior A B (!hi) = current a b hi := by cases hi <;> simp [prior,current,A,B]
    rw [same] at rest
    refine place hv (current a b hi) (band l r (s.sum n) \ band L R (z.sum n))
      (by rw [card_sdiff_of_subset sub,band_size fit,band_size f]; omega) rest ?_ ?_
    · intro i h
      rcases mem_union.mp h with e|e
      · exact (hub i e).imp_right (fun he => .inr (mem_union_left _ he))
      by_cases hh : i ∈ band L R (z.sum n)
      · exact .inr (.inr (mem_union_right _ hh))
      exact .inr (.inl (mem_sdiff.mpr ⟨e,hh⟩))
    · intro d hd
      rcases mem_union.mp hd with e|e
      · exact (hub d e).imp_right (fun he => .inr (mem_union_left _ he))
      obtain ⟨x,hx,he⟩ := mem_image.mp (transfer fit (full.imp_right sum_even) bal e)
      by_cases hh : x ∈ band L R (z.sum n)
      · exact .inr (.inr (mem_union_right _ (mem_image.mpr ⟨x,hh,he⟩)))
      exact .inr (.inl ⟨x,mem_sdiff.mpr ⟨hx,hh⟩,he⟩)

lemma odd_labels (h : s.card % 2 = 1) (n : W → ℕ) :
    let N := s.card + s.sum n
    Covers n s (Icc 1 N) (Icc 1 N) := by
  intro N
  let l := s.card / 2 + 1
  let r := l + s.sum n
  have c := chain s n (N+1) 1 l r true le_rfl (by simp; unfold N; omega)
    (by unfold r; omega) (.inl rfl) (by simp [current,prior,r,l,N]; omega)
  have id0 : Nat.dist 0 = id := by funext x; simp [Nat.dist]
  simp only [prior, if_true, Nat.sub_self, id0, image_id] at c
  have e : hubs (N+1) 1 s.card true ∪ band l r (s.sum n) = Icc 1 N := by
    ext i
    simp only [hubs,band,if_true,mem_union,mem_Icc,mem_Ico,r,l,N]
    omega
  rwa [e] at c

lemma withEmpty (h : s.card%2 = 0) {v : W} (hv : v ∈ s) (e : n v = 0) :
    let N := s.card + s.sum n
    Covers n s (Icc 1 N) (Icc 1 N) := by
  intro N
  have sz := card_erase_add_one hv
  have ct : (s.erase v).sum n + n v = s.sum n := sum_erase_add s n hv
  have rest := odd_labels (s := s.erase v) (by omega) n
  refine place hv N ∅ (by simp [e]) rest ?_ ?_ <;>
    simp only [mem_Icc,N] <;> omega

/- The selected arms are recorded in order. The remaining arms are
labelled by the alternating construction above. -/
def Draw (n : W → ℕ) (s : Finset W) : List ℕ → Finset W → Prop
  | [], t => s = t
  | a::xs, t => ∃ v ∈ s, n v = a ∧ Draw n (s.erase v) xs t

def Frame (xs : List ℕ) (q r : ℕ) (U V : Finset ℕ) : Prop :=
  ∀ (W : Type) [DecidableEq W] {n : W → ℕ} {s t : Finset W},
    Draw n s xs t → t.card = q → t.sum n = r → Covers n s U V

lemma core (a b l d q r : ℕ) (hi : Bool)
    (hb : 1 ≤ b) (ha : (q + (if hi then 1 else 0))/2 ≤ a)
    (bal : l+l+r = current a b hi + prior a b hi + 1)
    (hd : d = if hi then b-1 else b) (hl : d ≤ l) :
    Frame [] q r (hubs a b q hi ∪ Ico l (l+r)) (hubs a b q hi ∪ Ico (l-d) (l-d+r)) := by
  intro W _ n s t draw cq sr
  change s = t at draw
  subst t q r
  have hh := chain s n a b l (l+s.sum n) hi hb ha le_rfl (.inl rfl) (by omega)
  have e : band l (l+s.sum n) (s.sum n) = Ico l (l+s.sum n) := by
    ext i
    simp only [band,mem_union,mem_Ico]
    omega
  rw [e] at hh
  obtain ⟨f,L,sz,v,h⟩ := hh
  refine ⟨f,L,sz,v,fun i hi' => h i ?_⟩
  rcases mem_union.mp hi' with he|he
  · exact mem_union_left _ he
  apply mem_union_right
  obtain ⟨_,_⟩ := mem_Ico.mp he
  cases hi
  · refine mem_image.mpr ⟨a-i,mem_Ico.mpr ?_,?_⟩ <;>
      simp [prior,current,Nat.dist] at bal hd ⊢ <;> omega
  · refine mem_image.mpr ⟨i+d,mem_Ico.mpr ?_,?_⟩ <;>
      simp [prior,current,Nat.dist] at bal hd ⊢ <;> omega

def Block (a m : ℕ) (U V : Finset ℕ) : Prop :=
  U.card ≤ m ∧ ∀ d ∈ V, ∃ x ∈ U, Nat.dist a x = d

namespace Block

variable {a i j q r : ℕ}

lemma point (a x y : ℕ) (e : Nat.dist a x = y) : Block a 1 {x} {y} := by
  refine ⟨by simp, fun z hz => ⟨x,mem_singleton_self _,?_⟩⟩
  rwa [mem_singleton.mp hz]

lemma up (a x y t : ℕ) (h : a+y = x) :
    Block a t (Ico x (x+t)) (Ico y (y+t)) := by
  refine ⟨by simp,fun z hz => ⟨a+z,mem_Ico.mpr ?_,?_⟩⟩
  · have := mem_Ico.mp hz; omega
  · unfold Nat.dist; omega

lemma down (a x y t : ℕ) (h : x+y+t = a+1) :
    Block a t (Ico x (x+t)) (Ico y (y+t)) := by
  refine ⟨by simp,fun z hz => ⟨a-z,mem_Ico.mpr ?_,?_⟩⟩
  · have := mem_Ico.mp hz; omega
  · have := mem_Ico.mp hz; unfold Nat.dist; omega

lemma join (p : Block a i X Y) (p' : Block a j X' Y') :
    Block a (i+j) (X ∪ X') (Y ∪ Y') := by
  refine ⟨(card_union_le _ _).trans (Nat.add_le_add p.1 p'.1),?_⟩
  intro d hd
  rcases mem_union.mp hd with h|h
  · obtain ⟨x,hx,e⟩ := p.2 _ h
    exact ⟨x,mem_union_left _ hx,e⟩
  obtain ⟨x,hx,e⟩ := p'.2 _ h
  exact ⟨x,mem_union_right _ hx,e⟩

lemma grow {xs : List ℕ} (p : Block a i X Y) (m : ℕ) (e : i = m)
    (rest : Frame xs q r X' Y') :
    Frame (m::xs) q r (insert a (X ∪ X')) (insert a (Y ∪ Y')) := by
  intro W _ n s t dr hq hr
  obtain ⟨v,hv,he,dr'⟩ := (show ∃ v ∈ s, n v = m ∧ Draw n (s.erase v) xs t from dr)
  obtain ⟨T,hT,_,size⟩ := exists_subsuperset_card_eq (show X ⊆ X ∪ range m from subset_union_left)
    (show X.card ≤ m by rw [← e]; exact p.1)
    (show m ≤ (X ∪ range m).card by simpa using card_le_card (show range m ⊆ X ∪ range m from subset_union_right))
  refine place hv a T (size.trans he.symm) (rest W dr' hq hr) ?_ ?_
  · simp only [mem_insert,mem_union]
    exact fun _ h => h.imp_right (Or.imp_left (fun h' => hT h'))
  · intro d hd
    rcases mem_insert.mp hd with h|h
    · exact .inl h
    rcases mem_union.mp h with h|h
    · obtain ⟨x,hx,hx'⟩ := p.2 d h
      exact .inr (.inl ⟨x,hT hx,hx'⟩)
    exact .inr (.inr h)

end Block

lemma fill {xs : List ℕ} {q r m : ℕ} (f : Frame xs q r X Y)
    (hx : ∀ i ∈ Icc 1 m, i ∈ X) (hy : ∀ i ∈ Icc 1 m, i ∈ Y) :
    Frame xs q r (Icc 1 m) (Icc 1 m) := by
  intro W _ n s t dr cq sr
  obtain ⟨g,L,h,hv,hd⟩ := f W dr cq sr
  exact ⟨g,L,h,fun i hi => hv i (hx i hi),fun d h' => hd d (hy d h')⟩

def Works (xs : List ℕ) (closed : Bool := false) : Prop :=
  ∀ q r : ℕ, (q+xs.length)%2 = 0 → (q = 0 → r = 0) → (closed = true → q = 0) →
    let N := q+r+xs.length+xs.sum
    Frame xs q r (Icc 1 N) (Icc 1 N)

open Block

/- Each scheme takes a short list of arms out of an even family.
The digits record their initial numbers of leaves, in increasing order.
The parameters t add pairs of leaves, each pair extending two blocks.
In the formulas q counts the other arms, r their leaves, and k is
the integer part of q/2. The core uses an interval of r labels and
an interval of r differences. The blocks fill both complements.
The last three schemes handle families with many singleton arms. -/

set_option maxHeartbeats 2500000 in
lemma scheme123 (t0 t2 : ℕ) :
    Works [(2+2*t0), 1, (3+2*t2)] := by
  intro q r par zero endq N
  simp only [List.length_cons,List.length_nil] at par
  let k := q/2
  have ck : q = 2*k+1 := by unfold k; omega
  have eq : N = (2*k+r+2*t0+2*t2+10) := by simp only [N,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]; omega
  have h := core (2*k+r+2*t0+2*t2+9) 2 (k+t0+t2+5) 1 q r true
    (by omega) (by simp; omega) (by simp [current,prior]; omega) (by simp) (by omega)
  have h := grow
    (join
      (point 1 (k+3) (k+2) (by unfold Nat.dist; omega))
    (join
      (up 1 (k+t0+4) (k+t0+3) t2 (by omega))
    (join
      (up 1 (k+r+t0+t2+8) (k+r+t0+t2+7) t2 (by omega))
    (join
      (point 1 (k+r+t0+t2+6) (k+r+t0+t2+5) (by unfold Nat.dist; omega))
      (point 1 (k+r+t0+t2+5) (k+r+t0+t2+4) (by unfold Nat.dist; omega))))))
    (3+2*t2) (by omega) h
  have h := grow
      (point (2*k+r+2*t0+2*t2+9) (k+2) (k+r+2*t0+2*t2+7) (by unfold Nat.dist; omega))
    1 (by omega) h
  have h := grow
    (join
      (down (2*k+r+2*t0+2*t2+10) (k+4) (k+r+t0+2*t2+7) t0 (by omega))
    (join
      (point (2*k+r+2*t0+2*t2+10) (k+t0+t2+4) (k+r+t0+t2+6) (by unfold Nat.dist; omega))
    (join
      (down (2*k+r+2*t0+2*t2+10) (k+r+t0+2*t2+8) (k+3) t0 (by omega))
      (point (2*k+r+2*t0+2*t2+10) (k+r+t0+t2+7) (k+t0+t2+3) (by unfold Nat.dist; omega)))))
    (2+2*t0) (by omega) h
  refine fill h ?_ ?_ <;> intro i hi <;> have hx := mem_Icc.mp hi
  all_goals
    simp only [hubs,mem_insert,mem_union,mem_Ico,mem_singleton,if_true]
    omega

set_option maxHeartbeats 2500000 in
lemma scheme133 (t1 t2 : ℕ) :
    Works [1, (3+2*t1), (3+2*t2)] := by
  intro q r par zero endq N
  simp only [List.length_cons,List.length_nil] at par
  let k := q/2
  have ck : q = 2*k+1 := by unfold k; omega
  have eq : N = (2*k+r+2*t1+2*t2+11) := by simp only [N,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]; omega
  have h := core (2*k+r+2*t1+2*t2+8) 3 (k+t1+t2+5) 2 q r true
    (by omega) (by simp; omega) (by simp [current,prior]; omega) (by simp) (by omega)
  have h := grow
    (join
      (point 2 (2*k+r+2*t1+2*t2+10) (2*k+r+2*t1+2*t2+8) (by unfold Nat.dist; omega))
    (join
      (up 2 (k+t1+5) (k+t1+3) t2 (by omega))
    (join
      (up 2 (k+r+t1+t2+7) (k+r+t1+t2+5) t2 (by omega))
    (join
      (point 2 (k+r+t1+t2+6) (k+r+t1+t2+4) (by unfold Nat.dist; omega))
      (point 2 (k+r+t1+t2+5) (k+r+t1+t2+3) (by unfold Nat.dist; omega))))))
    (3+2*t2) (by omega) h
  have h := grow
    (join
      (point (2*k+r+2*t1+2*t2+9) (2*k+r+2*t1+2*t2+8) 1 (by unfold Nat.dist; omega))
    (join
      (down (2*k+r+2*t1+2*t2+9) (k+3) (k+r+t1+2*t2+7) t1 (by omega))
    (join
      (point (2*k+r+2*t1+2*t2+9) (k+t1+3) (k+r+t1+2*t2+6) (by unfold Nat.dist; omega))
    (join
      (point (2*k+r+2*t1+2*t2+9) (k+t1+4) (k+r+t1+2*t2+5) (by unfold Nat.dist; omega))
      (down (2*k+r+2*t1+2*t2+9) (k+r+t1+2*t2+7) (k+3) t1 (by omega))))))
    (3+2*t1) (by omega) h
  have h := grow
      (point (2*k+r+2*t1+2*t2+11) 1 (2*k+r+2*t1+2*t2+10) (by unfold Nat.dist; omega))
    1 (by omega) h
  refine fill h ?_ ?_ <;> intro i hi <;> have hx := mem_Icc.mp hi
  all_goals
    simp only [hubs,mem_insert,mem_union,mem_Ico,mem_singleton,if_true]
    omega

set_option maxHeartbeats 2500000 in
lemma scheme222 :
    Works [2, 2, 2] := by
  intro q r par zero endq N
  simp only [List.length_cons,List.length_nil] at par
  let k := q/2
  have ck : q = 2*k+1 := by unfold k; omega
  have eq : N = (2*k+r+10) := by simp only [N,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]; omega
  have h := core (2*k+r+8) 3 (k+5) 2 q r true
    (by omega) (by simp; omega) (by simp [current,prior]; omega) (by simp) (by omega)
  have h := grow
    (join
      (point 2 (k+r+6) (k+r+4) (by unfold Nat.dist; omega))
      (point 2 (k+r+5) (k+r+3) (by unfold Nat.dist; omega)))
    2 (by omega) h
  have h := grow
    (join
      (point (2*k+r+8) (2*k+r+9) 1 (by unfold Nat.dist; omega))
      (point (2*k+r+8) (k+3) (k+r+5) (by unfold Nat.dist; omega)))
    2 (by omega) h
  have h := grow
    (join
      (point (2*k+r+10) 1 (2*k+r+9) (by unfold Nat.dist; omega))
      (point (2*k+r+10) (k+4) (k+r+6) (by unfold Nat.dist; omega)))
    2 (by omega) h
  refine fill h ?_ ?_ <;> intro i hi <;> have hx := mem_Icc.mp hi
  all_goals
    simp only [hubs,mem_insert,mem_union,mem_Ico,mem_singleton,if_true]
    omega

set_option maxHeartbeats 2500000 in
lemma scheme223 (t0 t1 t2 : ℕ) :
    Works [(2+2*t0), (2+2*t1), (3+2*t2)] := by
  intro q r par zero endq N
  simp only [List.length_cons,List.length_nil] at par
  let k := q/2
  have ck : q = 2*k+1 := by unfold k; omega
  have eq : N = (2*k+r+2*t0+2*t1+2*t2+11) := by simp only [N,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]; omega
  have h := core (2*k+r+2*t0+2*t1+2*t2+10) 3 (k+t0+t1+t2+6) 2 q r true
    (by omega) (by simp; omega) (by simp [current,prior]; omega) (by simp) (by omega)
  have h := grow
    (join
      (point 2 1 1 (by unfold Nat.dist; omega))
    (join
      (up 2 (k+t0+t1+5) (k+t0+t1+3) t2 (by omega))
    (join
      (point 2 (k+r+t0+2*t1+2*t2+8) (k+r+t0+2*t1+2*t2+6) (by unfold Nat.dist; omega))
    (join
      (up 2 (k+r+t0+t1+t2+8) (k+r+t0+t1+t2+6) t2 (by omega))
      (point 2 (k+r+t0+t1+t2+6) (k+r+t0+t1+t2+4) (by unfold Nat.dist; omega))))))
    (3+2*t2) (by omega) h
  have h := grow
    (join
      (down (2*k+r+2*t0+2*t1+2*t2+10) (k+t0+5) (k+r+t0+t1+2*t2+6) t1 (by omega))
    (join
      (point (2*k+r+2*t0+2*t1+2*t2+10) (k+t0+t1+t2+5) (k+r+t0+t1+t2+5) (by unfold Nat.dist; omega))
    (join
      (down (2*k+r+2*t0+2*t1+2*t2+10) (k+r+t0+t1+2*t2+8) (k+t0+3) t1 (by omega))
      (point (2*k+r+2*t0+2*t1+2*t2+10) (k+r+t0+t1+t2+7) (k+t0+t1+t2+3) (by unfold Nat.dist; omega)))))
    (2+2*t1) (by omega) h
  have h := grow
    (join
      (down (2*k+r+2*t0+2*t1+2*t2+11) (k+3) (k+r+t0+2*t1+2*t2+9) t0 (by omega))
    (join
      (point (2*k+r+2*t0+2*t1+2*t2+11) (k+t0+3) (k+r+t0+2*t1+2*t2+8) (by unfold Nat.dist; omega))
    (join
      (point (2*k+r+2*t0+2*t1+2*t2+11) (k+t0+4) (k+r+t0+2*t1+2*t2+7) (by unfold Nat.dist; omega))
      (down (2*k+r+2*t0+2*t1+2*t2+11) (k+r+t0+2*t1+2*t2+9) (k+3) t0 (by omega)))))
    (2+2*t0) (by omega) h
  refine fill h ?_ ?_ <;> intro i hi <;> have hx := mem_Icc.mp hi
  all_goals
    simp only [hubs,mem_insert,mem_union,mem_Ico,mem_singleton,if_true]
    omega

set_option maxHeartbeats 2500000 in
lemma scheme224 (t2 : ℕ) :
    Works [2, 2, (4+2*t2)] := by
  intro q r par zero endq N
  simp only [List.length_cons,List.length_nil] at par
  let k := q/2
  have ck : q = 2*k+1 := by unfold k; omega
  have eq : N = (2*k+r+2*t2+12) := by simp only [N,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]; omega
  have h := core (2*k+r+2*t2+10) 3 (k+t2+6) 2 q r true
    (by omega) (by simp; omega) (by simp [current,prior]; omega) (by simp) (by omega)
  have h := grow
    (join
      (up 2 (k+5) (k+3) t2 (by omega))
    (join
      (point 2 (k+t2+5) (k+t2+3) (by unfold Nat.dist; omega))
    (join
      (up 2 (k+r+t2+9) (k+r+t2+7) t2 (by omega))
    (join
      (point 2 (k+r+t2+8) (k+r+t2+6) (by unfold Nat.dist; omega))
    (join
      (point 2 (k+r+t2+7) (k+r+t2+5) (by unfold Nat.dist; omega))
      (point 2 (k+r+t2+6) (k+r+t2+4) (by unfold Nat.dist; omega)))))))
    (4+2*t2) (by omega) h
  have h := grow
    (join
      (point (2*k+r+2*t2+10) (2*k+r+2*t2+11) 1 (by unfold Nat.dist; omega))
      (point (2*k+r+2*t2+10) (k+3) (k+r+2*t2+7) (by unfold Nat.dist; omega)))
    2 (by omega) h
  have h := grow
    (join
      (point (2*k+r+2*t2+12) 1 (2*k+r+2*t2+11) (by unfold Nat.dist; omega))
      (point (2*k+r+2*t2+12) (k+4) (k+r+2*t2+8) (by unfold Nat.dist; omega)))
    2 (by omega) h
  refine fill h ?_ ?_ <;> intro i hi <;> have hx := mem_Icc.mp hi
  all_goals
    simp only [hubs,mem_insert,mem_union,mem_Ico,mem_singleton,if_true]
    omega

set_option maxHeartbeats 2500000 in
lemma scheme233 (t0 t1 t2 : ℕ) :
    Works [(2+2*t0), (3+2*t1), (3+2*t2)] := by
  intro q r par zero endq N
  simp only [List.length_cons,List.length_nil] at par
  let k := q/2
  have ck : q = 2*k+1 := by unfold k; omega
  have eq : N = (2*k+r+2*t0+2*t1+2*t2+12) := by simp only [N,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]; omega
  have h := core (2*k+r+2*t0+2*t1+2*t2+11) 2 (k+t0+t1+t2+6) 1 q r true
    (by omega) (by simp; omega) (by simp [current,prior]; omega) (by simp) (by omega)
  have h := grow
    (join
      (point 1 (k+4) (k+3) (by unfold Nat.dist; omega))
    (join
      (up 1 (k+t0+t1+6) (k+t0+t1+5) t2 (by omega))
    (join
      (point 1 (k+r+t0+2*t1+2*t2+7) (k+r+t0+2*t1+2*t2+6) (by unfold Nat.dist; omega))
    (join
      (up 1 (k+r+t0+t1+t2+7) (k+r+t0+t1+t2+6) t2 (by omega))
      (point 1 (k+r+t0+t1+t2+6) (k+r+t0+t1+t2+5) (by unfold Nat.dist; omega))))))
    (3+2*t2) (by omega) h
  have h := grow
    (join
      (point (2*k+r+2*t0+2*t1+2*t2+11) (k+2) (k+r+2*t0+2*t1+2*t2+9) (by unfold Nat.dist; omega))
    (join
      (point (2*k+r+2*t0+2*t1+2*t2+11) (k+3) (k+r+2*t0+2*t1+2*t2+8) (by unfold Nat.dist; omega))
    (join
      (down (2*k+r+2*t0+2*t1+2*t2+11) (k+t0+6) (k+r+t0+t1+2*t2+6) t1 (by omega))
    (join
      (point (2*k+r+2*t0+2*t1+2*t2+11) (k+r+2*t0+2*t1+2*t2+9) (k+2) (by unfold Nat.dist; omega))
      (down (2*k+r+2*t0+2*t1+2*t2+11) (k+r+t0+t1+2*t2+7) (k+t0+5) t1 (by omega))))))
    (3+2*t1) (by omega) h
  have h := grow
    (join
      (down (2*k+r+2*t0+2*t1+2*t2+12) (k+5) (k+r+t0+2*t1+2*t2+8) t0 (by omega))
    (join
      (point (2*k+r+2*t0+2*t1+2*t2+12) (k+t0+5) (k+r+t0+2*t1+2*t2+7) (by unfold Nat.dist; omega))
    (join
      (down (2*k+r+2*t0+2*t1+2*t2+12) (k+r+t0+2*t1+2*t2+9) (k+4) t0 (by omega))
      (point (2*k+r+2*t0+2*t1+2*t2+12) (k+r+t0+2*t1+2*t2+8) (k+t0+4) (by unfold Nat.dist; omega)))))
    (2+2*t0) (by omega) h
  refine fill h ?_ ?_ <;> intro i hi <;> have hx := mem_Icc.mp hi
  all_goals
    simp only [hubs,mem_insert,mem_union,mem_Ico,mem_singleton,if_true]
    omega

set_option maxHeartbeats 2500000 in
lemma scheme244 (t1 t2 : ℕ) :
    Works [2, (4+2*t1), (4+2*t2)] := by
  intro q r par zero endq N
  simp only [List.length_cons,List.length_nil] at par
  let k := q/2
  have ck : q = 2*k+1 := by unfold k; omega
  have eq : N = (2*k+r+2*t1+2*t2+14) := by simp only [N,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]; omega
  have h := core (2*k+r+2*t1+2*t2+12) 3 (k+t1+t2+7) 2 q r true
    (by omega) (by simp; omega) (by simp [current,prior]; omega) (by simp) (by omega)
  have h := grow
    (join
      (up 2 (k+t1+5) (k+t1+3) t2 (by omega))
    (join
      (point 2 (k+t1+t2+5) (k+t1+t2+3) (by unfold Nat.dist; omega))
    (join
      (point 2 (k+r+2*t1+2*t2+10) (k+r+2*t1+2*t2+8) (by unfold Nat.dist; omega))
    (join
      (up 2 (k+r+t1+t2+10) (k+r+t1+t2+8) t2 (by omega))
    (join
      (point 2 (k+r+t1+t2+9) (k+r+t1+t2+7) (by unfold Nat.dist; omega))
      (point 2 (k+r+t1+t2+7) (k+r+t1+t2+5) (by unfold Nat.dist; omega)))))))
    (4+2*t2) (by omega) h
  have h := grow
    (join
      (point (2*k+r+2*t1+2*t2+12) (2*k+r+2*t1+2*t2+13) 1 (by unfold Nat.dist; omega))
    (join
      (point (2*k+r+2*t1+2*t2+12) (k+3) (k+r+2*t1+2*t2+9) (by unfold Nat.dist; omega))
    (join
      (down (2*k+r+2*t1+2*t2+12) (k+5) (k+r+t1+2*t2+8) t1 (by omega))
    (join
      (point (2*k+r+2*t1+2*t2+12) (k+t1+t2+6) (k+r+t1+t2+6) (by unfold Nat.dist; omega))
    (join
      (down (2*k+r+2*t1+2*t2+12) (k+r+t1+2*t2+10) (k+3) t1 (by omega))
      (point (2*k+r+2*t1+2*t2+12) (k+r+t1+t2+8) (k+t1+t2+4) (by unfold Nat.dist; omega)))))))
    (4+2*t1) (by omega) h
  have h := grow
    (join
      (point (2*k+r+2*t1+2*t2+14) 1 (2*k+r+2*t1+2*t2+13) (by unfold Nat.dist; omega))
      (point (2*k+r+2*t1+2*t2+14) (k+4) (k+r+2*t1+2*t2+10) (by unfold Nat.dist; omega)))
    2 (by omega) h
  refine fill h ?_ ?_ <;> intro i hi <;> have hx := mem_Icc.mp hi
  all_goals
    simp only [hubs,mem_insert,mem_union,mem_Ico,mem_singleton,if_true]
    omega

set_option maxHeartbeats 2500000 in
lemma scheme444 (t0 t1 t2 : ℕ) :
    Works [(4+2*t0), (4+2*t1), (4+2*t2)] := by
  intro q r par zero endq N
  simp only [List.length_cons,List.length_nil] at par
  let k := q/2
  have ck : q = 2*k+1 := by unfold k; omega
  have eq : N = (2*k+r+2*t0+2*t1+2*t2+16) := by simp only [N,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]; omega
  have h := core (2*k+r+2*t0+2*t1+2*t2+14) 3 (k+t0+t1+t2+8) 2 q r true
    (by omega) (by simp; omega) (by simp [current,prior]; omega) (by simp) (by omega)
  have h := grow
    (join
      (point 2 (k+7) (k+5) (by unfold Nat.dist; omega))
    (join
      (up 2 (k+t0+t1+8) (k+t0+t1+6) t2 (by omega))
    (join
      (point 2 (k+r+t0+2*t1+2*t2+10) (k+r+t0+2*t1+2*t2+8) (by unfold Nat.dist; omega))
    (join
      (point 2 (k+r+t0+2*t1+2*t2+9) (k+r+t0+2*t1+2*t2+7) (by unfold Nat.dist; omega))
    (join
      (up 2 (k+r+t0+t1+t2+9) (k+r+t0+t1+t2+7) t2 (by omega))
      (point 2 (k+r+t0+t1+t2+8) (k+r+t0+t1+t2+6) (by unfold Nat.dist; omega)))))))
    (4+2*t2) (by omega) h
  have h := grow
    (join
      (point (2*k+r+2*t0+2*t1+2*t2+14) (2*k+r+2*t0+2*t1+2*t2+15) 1 (by unfold Nat.dist; omega))
    (join
      (point (2*k+r+2*t0+2*t1+2*t2+14) (k+3) (k+r+2*t0+2*t1+2*t2+11) (by unfold Nat.dist; omega))
    (join
      (point (2*k+r+2*t0+2*t1+2*t2+14) (k+5) (k+r+2*t0+2*t1+2*t2+9) (by unfold Nat.dist; omega))
    (join
      (down (2*k+r+2*t0+2*t1+2*t2+14) (k+t0+8) (k+r+t0+t1+2*t2+7) t1 (by omega))
    (join
      (point (2*k+r+2*t0+2*t1+2*t2+14) (k+r+2*t0+2*t1+2*t2+11) (k+3) (by unfold Nat.dist; omega))
      (down (2*k+r+2*t0+2*t1+2*t2+14) (k+r+t0+t1+2*t2+9) (k+t0+6) t1 (by omega)))))))
    (4+2*t1) (by omega) h
  have h := grow
    (join
      (point (2*k+r+2*t0+2*t1+2*t2+16) 1 (2*k+r+2*t0+2*t1+2*t2+15) (by unfold Nat.dist; omega))
    (join
      (point (2*k+r+2*t0+2*t1+2*t2+16) (k+4) (k+r+2*t0+2*t1+2*t2+12) (by unfold Nat.dist; omega))
    (join
      (point (2*k+r+2*t0+2*t1+2*t2+16) (k+6) (k+r+2*t0+2*t1+2*t2+10) (by unfold Nat.dist; omega))
    (join
      (down (2*k+r+2*t0+2*t1+2*t2+16) (k+8) (k+r+t0+2*t1+2*t2+9) t0 (by omega))
    (join
      (point (2*k+r+2*t0+2*t1+2*t2+16) (k+r+2*t0+2*t1+2*t2+12) (k+4) (by unfold Nat.dist; omega))
      (down (2*k+r+2*t0+2*t1+2*t2+16) (k+r+t0+2*t1+2*t2+11) (k+6) t0 (by omega)))))))
    (4+2*t0) (by omega) h
  refine fill h ?_ ?_ <;> intro i hi <;> have hx := mem_Icc.mp hi
  all_goals
    simp only [hubs,mem_insert,mem_union,mem_Ico,mem_singleton,if_true]
    omega

set_option maxHeartbeats 2500000 in
lemma scheme1112 (t3 : ℕ) :
    Works [1, 1, 1, (2+2*t3)] := by
  intro q r par zero endq N
  simp only [List.length_cons,List.length_nil] at par
  let k := q/2
  have ck : q = 2*k+0 := by unfold k; omega
  have eq : N = (2*k+r+2*t3+9) := by simp only [N,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]; omega
  have h := core (2*k+r+2*t3+7) 2 (k+t3+4) 1 q r true
    (by omega) (by simp; omega) (by simp [current,prior]; omega) (by simp) (by omega)
  have h := grow
    (join
      (up 1 (k+4) (k+3) t3 (by omega))
    (join
      (up 1 (k+r+t3+6) (k+r+t3+5) t3 (by omega))
    (join
      (point 1 (k+r+t3+5) (k+r+t3+4) (by unfold Nat.dist; omega))
      (point 1 (k+r+t3+4) (k+r+t3+3) (by unfold Nat.dist; omega)))))
    (2+2*t3) (by omega) h
  have h := grow
      (point (2*k+r+2*t3+8) (k+r+2*t3+6) (k+2) (by unfold Nat.dist; omega))
    1 (by omega) h
  have h := grow
      (point (2*k+r+2*t3+7) (k+2) (k+r+2*t3+5) (by unfold Nat.dist; omega))
    1 (by omega) h
  have h := grow
      (point (2*k+r+2*t3+9) (k+3) (k+r+2*t3+6) (by unfold Nat.dist; omega))
    1 (by omega) h
  refine fill h ?_ ?_ <;> intro i hi <;> have hx := mem_Icc.mp hi
  all_goals
    simp only [hubs,mem_insert,mem_union,mem_Ico,mem_singleton,if_true]
    omega

set_option maxHeartbeats 2500000 in
lemma scheme1124 (t2 t3 : ℕ) :
    Works [1, 1, (2+2*t2), (4+2*t3)] := by
  intro q r par zero endq N
  simp only [List.length_cons,List.length_nil] at par
  let k := q/2
  have ck : q = 2*k+0 := by unfold k; omega
  have eq : N = (2*k+r+2*t2+2*t3+12) := by simp only [N,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]; omega
  have h := core (2*k+r+2*t2+2*t3+8) 3 (k+t2+t3+5) 2 q r true
    (by omega) (by simp; omega) (by simp [current,prior]; omega) (by simp) (by omega)
  have h := grow
    (join
      (point 2 (2*k+r+2*t2+2*t3+11) (2*k+r+2*t2+2*t3+9) (by unfold Nat.dist; omega))
    (join
      (up 2 (k+t2+5) (k+t2+3) t3 (by omega))
    (join
      (up 2 (k+r+t2+t3+8) (k+r+t2+t3+6) t3 (by omega))
    (join
      (point 2 (k+r+t2+t3+7) (k+r+t2+t3+5) (by unfold Nat.dist; omega))
    (join
      (point 2 (k+r+t2+t3+6) (k+r+t2+t3+4) (by unfold Nat.dist; omega))
      (point 2 (k+r+t2+t3+5) (k+r+t2+t3+3) (by unfold Nat.dist; omega)))))))
    (4+2*t3) (by omega) h
  have h := grow
    (join
      (down (2*k+r+2*t2+2*t3+10) (k+3) (k+r+t2+2*t3+8) t2 (by omega))
    (join
      (point (2*k+r+2*t2+2*t3+10) (k+t2+3) (k+r+t2+2*t3+7) (by unfold Nat.dist; omega))
    (join
      (point (2*k+r+2*t2+2*t3+10) (k+t2+4) (k+r+t2+2*t3+6) (by unfold Nat.dist; omega))
      (down (2*k+r+2*t2+2*t3+10) (k+r+t2+2*t3+8) (k+3) t2 (by omega)))))
    (2+2*t2) (by omega) h
  have h := grow
      (point (2*k+r+2*t2+2*t3+8) (2*k+r+2*t2+2*t3+9) 1 (by unfold Nat.dist; omega))
    1 (by omega) h
  have h := grow
      (point (2*k+r+2*t2+2*t3+12) 1 (2*k+r+2*t2+2*t3+11) (by unfold Nat.dist; omega))
    1 (by omega) h
  refine fill h ?_ ?_ <;> intro i hi <;> have hx := mem_Icc.mp hi
  all_goals
    simp only [hubs,mem_insert,mem_union,mem_Ico,mem_singleton,if_true]
    omega

set_option maxHeartbeats 2500000 in
lemma scheme3333 :
    Works [3, 3, 3, 3] := by
  intro q r par zero endq N
  simp only [List.length_cons,List.length_nil] at par
  let k := q/2
  have ck : q = 2*k+0 := by unfold k; omega
  have eq : N = (2*k+r+16) := by simp only [N,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]; omega
  have h := core (2*k+r+12) 3 (k+8) 3 q r false
    (by omega) (by simp; omega) (by simp [current,prior]; omega) (by simp) (by omega)
  have h := grow
    (join
      (point 2 (2*k+r+15) (2*k+r+13) (by unfold Nat.dist; omega))
    (join
      (point 2 (k+r+9) (k+r+7) (by unfold Nat.dist; omega))
      (point 2 (k+r+8) (k+r+6) (by unfold Nat.dist; omega))))
    3 (by omega) h
  have h := grow
    (join
      (point (2*k+r+14) (2*k+r+13) 1 (by unfold Nat.dist; omega))
    (join
      (point (2*k+r+14) (k+r+11) (k+3) (by unfold Nat.dist; omega))
      (point (2*k+r+14) (k+r+10) (k+4) (by unfold Nat.dist; omega))))
    3 (by omega) h
  have h := grow
    (join
      (point (2*k+r+12) (k+3) (k+r+9) (by unfold Nat.dist; omega))
    (join
      (point (2*k+r+12) (k+4) (k+r+8) (by unfold Nat.dist; omega))
      (point (2*k+r+12) (k+7) (k+r+5) (by unfold Nat.dist; omega))))
    3 (by omega) h
  have h := grow
    (join
      (point (2*k+r+16) 1 (2*k+r+15) (by unfold Nat.dist; omega))
    (join
      (point (2*k+r+16) (k+5) (k+r+11) (by unfold Nat.dist; omega))
      (point (2*k+r+16) (k+6) (k+r+10) (by unfold Nat.dist; omega))))
    3 (by omega) h
  refine fill h ?_ ?_ <;> intro i hi <;> have hx := mem_Icc.mp hi
  all_goals
    simp only [hubs,mem_insert,mem_union,mem_Ico,mem_singleton,Bool.false_eq_true,if_false]
    omega

set_option maxHeartbeats 2500000 in
lemma scheme3335 (t0 t2 t1 t3 : ℕ) :
    Works [(3+2*t0), (3+2*t1), (3+2*t2), (5+2*t3)] := by
  intro q r par zero endq N
  simp only [List.length_cons,List.length_nil] at par
  let k := q/2
  have ck : q = 2*k+0 := by unfold k; omega
  have eq : N = (2*k+r+2*t0+2*t2+2*t1+2*t3+18) := by simp only [N,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]; omega
  have h := core (2*k+r+2*t0+2*t2+2*t1+2*t3+15) 4 (k+t0+t2+t1+t3+9) 3 q r true
    (by omega) (by simp; omega) (by simp [current,prior]; omega) (by simp) (by omega)
  have h := grow
    (join
      (point 3 1 2 (by unfold Nat.dist; omega))
    (join
      (up 3 (k+t0+t2+t1+8) (k+t0+t2+t1+5) t3 (by omega))
    (join
      (point 3 (k+r+t0+2*t2+2*t1+2*t3+14) (k+r+t0+2*t2+2*t1+2*t3+11) (by unfold Nat.dist; omega))
    (join
      (point 3 (k+r+t0+t2+2*t1+2*t3+12) (k+r+t0+t2+2*t1+2*t3+9) (by unfold Nat.dist; omega))
    (join
      (up 3 (k+r+t0+t2+t1+t3+12) (k+r+t0+t2+t1+t3+9) t3 (by omega))
    (join
      (point 3 (k+r+t0+t2+t1+t3+10) (k+r+t0+t2+t1+t3+7) (by unfold Nat.dist; omega))
      (point 3 (k+r+t0+t2+t1+t3+9) (k+r+t0+t2+t1+t3+6) (by unfold Nat.dist; omega))))))))
    (5+2*t3) (by omega) h
  have h := grow
    (join
      (point (2*k+r+2*t0+2*t2+2*t1+2*t3+17) 2 (2*k+r+2*t0+2*t2+2*t1+2*t3+15) (by unfold Nat.dist; omega))
    (join
      (down (2*k+r+2*t0+2*t2+2*t1+2*t3+17) (k+t0+7) (k+r+t0+t2+2*t1+2*t3+11) t2 (by omega))
    (join
      (point (2*k+r+2*t0+2*t2+2*t1+2*t3+17) (k+t0+t2+7) (k+r+t0+t2+2*t1+2*t3+10) (by unfold Nat.dist; omega))
    (join
      (down (2*k+r+2*t0+2*t2+2*t1+2*t3+17) (k+r+t0+t2+2*t1+2*t3+14) (k+t0+4) t2 (by omega))
      (point (2*k+r+2*t0+2*t2+2*t1+2*t3+17) (k+r+t0+t2+2*t1+2*t3+13) (k+t0+t2+4) (by unfold Nat.dist; omega))))))
    (3+2*t2) (by omega) h
  have h := grow
    (join
      (point (2*k+r+2*t0+2*t2+2*t1+2*t3+16) (2*k+r+2*t0+2*t2+2*t1+2*t3+15) 1 (by unfold Nat.dist; omega))
    (join
      (down (2*k+r+2*t0+2*t2+2*t1+2*t3+16) (k+t0+t2+8) (k+r+t0+t2+t1+2*t3+9) t1 (by omega))
    (join
      (point (2*k+r+2*t0+2*t2+2*t1+2*t3+16) (k+t0+t2+t1+t3+8) (k+r+t0+t2+t1+t3+8) (by unfold Nat.dist; omega))
    (join
      (down (2*k+r+2*t0+2*t2+2*t1+2*t3+16) (k+r+t0+t2+t1+2*t3+12) (k+t0+t2+5) t1 (by omega))
      (point (2*k+r+2*t0+2*t2+2*t1+2*t3+16) (k+r+t0+t2+t1+t3+11) (k+t0+t2+t1+t3+5) (by unfold Nat.dist; omega))))))
    (3+2*t1) (by omega) h
  have h := grow
    (join
      (down (2*k+r+2*t0+2*t2+2*t1+2*t3+18) (k+4) (k+r+t0+2*t2+2*t1+2*t3+15) t0 (by omega))
    (join
      (point (2*k+r+2*t0+2*t2+2*t1+2*t3+18) (k+t0+4) (k+r+t0+2*t2+2*t1+2*t3+14) (by unfold Nat.dist; omega))
    (join
      (point (2*k+r+2*t0+2*t2+2*t1+2*t3+18) (k+t0+5) (k+r+t0+2*t2+2*t1+2*t3+13) (by unfold Nat.dist; omega))
    (join
      (point (2*k+r+2*t0+2*t2+2*t1+2*t3+18) (k+t0+6) (k+r+t0+2*t2+2*t1+2*t3+12) (by unfold Nat.dist; omega))
      (down (2*k+r+2*t0+2*t2+2*t1+2*t3+18) (k+r+t0+2*t2+2*t1+2*t3+15) (k+4) t0 (by omega))))))
    (3+2*t0) (by omega) h
  refine fill h ?_ ?_ <;> intro i hi <;> have hx := mem_Icc.mp hi
  all_goals
    simp only [hubs,mem_insert,mem_union,mem_Ico,mem_singleton,if_true]
    omega

set_option maxHeartbeats 2500000 in
lemma schemesix (t3 : ℕ) :
    Works [1, 1, 1, (1+2*t3), 1, 1] := by
  intro q r par zero endq N
  simp only [List.length_cons,List.length_nil] at par
  let k := q/2
  have ck : q = 2*k+0 := by unfold k; omega
  have eq : N = (2*k+r+2*t3+12) := by simp only [N,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]; omega
  have h := core (2*k+r+2*t3+8) 3 (k+t3+5) 2 q r true
    (by omega) (by simp; omega) (by simp [current,prior]; omega) (by simp) (by omega)
  have h := grow
      (point (k+r+t3+6) (k+r+t3+7) 1 (by unfold Nat.dist; omega))
    1 (by omega) h
  have h := grow
      (point (k+r+t3+5) 2 (k+r+t3+3) (by unfold Nat.dist; omega))
    1 (by omega) h
  have h := grow
    (join
      (down (2*k+r+2*t3+10) (k+3) (k+r+t3+7) (t3+1) (by omega))
      (down (2*k+r+2*t3+10) (k+r+t3+8) (k+3) t3 (by omega)))
    (1+2*t3) (by omega) h
  have h := grow
      (point (2*k+r+2*t3+9) (2*k+r+2*t3+11) 2 (by unfold Nat.dist; omega))
    1 (by omega) h
  have h := grow
      (point (2*k+r+2*t3+8) (k+t3+4) (k+r+t3+4) (by unfold Nat.dist; omega))
    1 (by omega) h
  have h := grow
      (point (2*k+r+2*t3+12) 1 (2*k+r+2*t3+11) (by unfold Nat.dist; omega))
    1 (by omega) h
  refine fill h ?_ ?_ <;> intro i hi <;> have hx := mem_Icc.mp hi
  all_goals
    simp only [hubs,mem_insert,mem_union,mem_Ico,mem_singleton,if_true]
    omega

set_option maxHeartbeats 2500000 in
lemma schemesmall :
    Works [1, 1, 2, 2] true := by
  intro q r par zero endq N
  simp only [List.length_cons,List.length_nil] at par
  have ck := endq rfl
  have eq : N = 10 := by simp only [N,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]; omega
  have h : Frame [] q r ∅ ∅ := by
    intro W _ n s t dr _ _
    exact ⟨fun _ => 0,fun i => range (n i),by simp,by simp,by simp⟩
  have h := grow
      (down 7 4 2 2 (by omega))
    2 (by omega) h
  have h := grow
    (join
      (point 8 3 5 (by unfold Nat.dist; omega))
      (point 8 9 1 (by unfold Nat.dist; omega)))
    2 (by omega) h
  have h := grow
      (point 6 2 4 (by unfold Nat.dist; omega))
    1 (by omega) h
  have h := grow
      (point 10 1 9 (by unfold Nat.dist; omega))
    1 (by omega) h
  refine fill h ?_ ?_ <;> intro i hi <;> have hx := mem_Icc.mp hi
  all_goals
    simp only [mem_insert,mem_union,mem_Ico,mem_singleton]
    omega

set_option maxHeartbeats 2500000 in
lemma schemefour (t2 : ℕ) :
    Works [1, 1, (1+2*t2), 1] true := by
  intro q r par zero endq N
  simp only [List.length_cons,List.length_nil] at par
  have ck := endq rfl
  have eq : N = (2*t2+8) := by simp only [N,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]; omega
  have h : Frame [] q r ∅ ∅ := by
    intro W _ n s t dr _ _
    exact ⟨fun _ => 0,fun i => range (n i),by simp,by simp,by simp⟩
  have h := grow
      (point (2*t2+6) (t2+2) (t2+4) (by unfold Nat.dist; omega))
    1 (by omega) h
  have h := grow
    (join
      (down (2*t2+7) 2 (t2+6) t2 (by omega))
      (down (2*t2+7) (t2+5) 2 (t2+1) (by omega)))
    (1+2*t2) (by omega) h
  have h := grow
      (point 1 (t2+4) (t2+3) (by unfold Nat.dist; omega))
    1 (by omega) h
  have h := grow
      (point (2*t2+8) (t2+3) (t2+5) (by unfold Nat.dist; omega))
    1 (by omega) h
  refine fill h ?_ ?_ <;> intro i hi <;> have hx := mem_Icc.mp hi
  all_goals
    simp only [mem_insert,mem_union,mem_Ico,mem_singleton]
    omega

def tag (x : ℕ) := if x < 4 then x else 4 + x%2

def freq (n : W → ℕ) (s : Finset W) (i : ℕ) := ∑ v ∈ s, if tag (n v) = i then 1 else 0

omit [DecidableEq W] in
lemma freq_total (pos : ∀ v ∈ s, 0 < n v) :
    s.card = freq n s 1 + freq n s 2 + freq n s 3 + freq n s 4 + freq n s 5 := by
  unfold freq
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  conv => lhs; rw [show s.card = ∑ _i ∈ s, 1 by simp]
  apply sum_congr rfl
  intro i hi
  have e := pos i hi
  have ht : 1 ≤ tag (n i) ∧ tag (n i) ≤ 5 := by unfold tag; split <;> omega
  split_ifs <;> omega

lemma choose_tag {i : ℕ} (hi : 0 < freq n s i) :
    ∃ v ∈ s, tag (n v) = i ∧
      ∀ j, freq n (s.erase v) j + (if i = j then 1 else 0) = freq n s j := by
  have he : ∃ v ∈ s, tag (n v) = i := by
    by_contra! hn
    have hz : freq n s i = 0 := sum_eq_zero fun v hv => if_neg (hn v hv)
    omega
  obtain ⟨v,hv,e⟩ := he
  refine ⟨v,hv,e,fun j => ?_⟩
  rw [← e]
  exact sum_erase_add s (fun w => if tag (n w) = j then 1 else 0) hv

/- The first five requests specify the size classes 1, 2, 3, even ≥ 4,
odd ≥ 5. The last three allow any even size, odd ≥ 3, and any odd size. -/
def Supply (n : W → ℕ) (s : Finset W) (a b c d e f g h : ℕ) :=
  a ≤ freq n s 1 ∧ b ≤ freq n s 2 ∧ c ≤ freq n s 3 ∧ d ≤ freq n s 4 ∧ e ≤ freq n s 5 ∧
  b+d+f ≤ freq n s 2 + freq n s 4 ∧ c+e+g ≤ freq n s 3 + freq n s 5 ∧
  a+c+e+g+h ≤ freq n s 1 + freq n s 3 + freq n s 5

variable {a b c d e f g h : ℕ}

lemma take1 (hs : Supply n s (a+1) b c d e f g h) :
    ∃ v ∈ s, (n v = 1) ∧ Supply n (s.erase v) a b c d e f g h := by
  unfold Supply at *
  obtain ⟨v,hv,he,hz⟩ := choose_tag (n := n) (s := s) (i := 1) (by omega)
  refine ⟨v,hv,?_,?_⟩
  · unfold tag at he; split at he <;> omega
  · have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4; have h5 := hz 5
    norm_num at h1 h2 h3 h4 h5
    omega

lemma take2 (hs : Supply n s a (b+1) c d e f g h) :
    ∃ v ∈ s, (n v = 2) ∧ Supply n (s.erase v) a b c d e f g h := by
  unfold Supply at *
  obtain ⟨v,hv,he,hz⟩ := choose_tag (n := n) (s := s) (i := 2) (by omega)
  refine ⟨v,hv,?_,?_⟩
  · unfold tag at he; split at he <;> omega
  · have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4; have h5 := hz 5
    norm_num at h1 h2 h3 h4 h5
    omega

lemma take3 (hs : Supply n s a b (c+1) d e f g h) :
    ∃ v ∈ s, (n v = 3) ∧ Supply n (s.erase v) a b c d e f g h := by
  unfold Supply at *
  obtain ⟨v,hv,he,hz⟩ := choose_tag (n := n) (s := s) (i := 3) (by omega)
  refine ⟨v,hv,?_,?_⟩
  · unfold tag at he; split at he <;> omega
  · have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4; have h5 := hz 5
    norm_num at h1 h2 h3 h4 h5
    omega

lemma take4 (hs : Supply n s a b c (d+1) e f g h) :
    ∃ v ∈ s, (∃ t, n v = 4+2*t) ∧ Supply n (s.erase v) a b c d e f g h := by
  unfold Supply at *
  obtain ⟨v,hv,he,hz⟩ := choose_tag (n := n) (s := s) (i := 4) (by omega)
  refine ⟨v,hv,?_,?_⟩
  · refine ⟨(n v - 4)/2,?_⟩; unfold tag at he; split at he <;> omega
  · have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4; have h5 := hz 5
    norm_num at h1 h2 h3 h4 h5
    omega

lemma take5 (hs : Supply n s a b c d (e+1) f g h) :
    ∃ v ∈ s, (∃ t, n v = 5+2*t) ∧ Supply n (s.erase v) a b c d e f g h := by
  unfold Supply at *
  obtain ⟨v,hv,he,hz⟩ := choose_tag (n := n) (s := s) (i := 5) (by omega)
  refine ⟨v,hv,?_,?_⟩
  · refine ⟨(n v - 5)/2,?_⟩; unfold tag at he; split at he <;> omega
  · have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4; have h5 := hz 5
    norm_num at h1 h2 h3 h4 h5
    omega

lemma take6 (hs : Supply n s a b c d e (f+1) g h) :
    ∃ v ∈ s, (∃ t, n v = 2+2*t) ∧ Supply n (s.erase v) a b c d e f g h := by
  unfold Supply at *
  by_cases use2 : b < freq n s 2
  · obtain ⟨v,hv,he,hz⟩ := choose_tag (n := n) (s := s) (i := 2) (by omega)
    refine ⟨v,hv,?_,?_⟩
    · refine ⟨(n v - 2)/2,?_⟩; unfold tag at he; split at he <;> omega
    · have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4; have h5 := hz 5
      norm_num at h1 h2 h3 h4 h5
      omega
  obtain ⟨v,hv,he,hz⟩ := choose_tag (n := n) (s := s) (i := 4) (by omega)
  refine ⟨v,hv,?_,?_⟩
  · refine ⟨(n v - 2)/2,?_⟩; unfold tag at he; split at he <;> omega
  · have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4; have h5 := hz 5
    norm_num at h1 h2 h3 h4 h5
    omega

lemma take7 (hs : Supply n s a b c d e f (g+1) h) :
    ∃ v ∈ s, (∃ t, n v = 3+2*t) ∧ Supply n (s.erase v) a b c d e f g h := by
  unfold Supply at *
  by_cases use3 : c < freq n s 3
  · obtain ⟨v,hv,he,hz⟩ := choose_tag (n := n) (s := s) (i := 3) (by omega)
    refine ⟨v,hv,?_,?_⟩
    · refine ⟨(n v - 3)/2,?_⟩; unfold tag at he; split at he <;> omega
    · have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4; have h5 := hz 5
      norm_num at h1 h2 h3 h4 h5
      omega
  obtain ⟨v,hv,he,hz⟩ := choose_tag (n := n) (s := s) (i := 5) (by omega)
  refine ⟨v,hv,?_,?_⟩
  · refine ⟨(n v - 3)/2,?_⟩; unfold tag at he; split at he <;> omega
  · have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4; have h5 := hz 5
    norm_num at h1 h2 h3 h4 h5
    omega

lemma take8 (hs : Supply n s a b c d e f g (h+1)) :
    ∃ v ∈ s, (∃ t, n v = 1+2*t) ∧ Supply n (s.erase v) a b c d e f g h := by
  unfold Supply at *
  by_cases use1 : a < freq n s 1
  · obtain ⟨v,hv,he,hz⟩ := choose_tag (n := n) (s := s) (i := 1) (by omega)
    refine ⟨v,hv,?_,?_⟩
    · refine ⟨(n v - 1)/2,?_⟩; unfold tag at he; split at he <;> omega
    · have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4; have h5 := hz 5
      norm_num at h1 h2 h3 h4 h5
      omega
  by_cases use3 : c < freq n s 3
  · obtain ⟨v,hv,he,hz⟩ := choose_tag (n := n) (s := s) (i := 3) (by omega)
    refine ⟨v,hv,?_,?_⟩
    · refine ⟨(n v - 1)/2,?_⟩; unfold tag at he; split at he <;> omega
    · have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4; have h5 := hz 5
      norm_num at h1 h2 h3 h4 h5
      omega
  obtain ⟨v,hv,he,hz⟩ := choose_tag (n := n) (s := s) (i := 5) (by omega)
  refine ⟨v,hv,?_,?_⟩
  · refine ⟨(n v - 1)/2,?_⟩; unfold tag at he; split at he <;> omega
  · have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4; have h5 := hz 5
    norm_num at h1 h2 h3 h4 h5
    omega

def Complete (n : W → ℕ) (s : Finset W) :=
  Covers n s (Icc 1 (s.card + s.sum n)) (Icc 1 (s.card + s.sum n))

lemma draw_count {xs : List ℕ} {t : Finset W} (dr : Draw n s xs t) :
    s.card = t.card + xs.length ∧ s.sum n = t.sum n + xs.sum := by
  induction xs generalizing s with
  | nil =>
    change s = t at dr
    simp [dr]
  | cons a xs ih =>
    obtain ⟨v,hv,h,dr'⟩ := (show ∃ v ∈ s, n v = a ∧ Draw n (s.erase v) xs t from dr)
    obtain ⟨hi,hj⟩ := ih dr'
    have := card_erase_add_one hv
    have hs : (s.erase v).sum n + n v = s.sum n := sum_erase_add _ _ hv
    simp only [List.length_cons,List.sum_cons]
    omega

lemma useScheme {xs : List ℕ} {closed : Bool} (hs : Works xs closed)
    (par : s.card % 2 = 0) (size : closed = true → s.card = xs.length)
    (dr : ∃ t, Draw n s xs t) : Complete n s := by
  obtain ⟨t,ht⟩ := dr
  obtain ⟨hc,hn⟩ := draw_count ht
  have h := hs t.card (t.sum n) (by omega)
    (fun e => by rw [card_eq_zero.mp e,sum_empty]) (fun e => by have := size e; omega)
  have eq : s.card + s.sum n = t.card + t.sum n + xs.length + xs.sum := by omega
  unfold Complete
  rw [eq]
  exact h W ht rfl rfl

lemma use123 (par : s.card % 2 = 0)
    (hs : Supply n s 1 0 0 0 0 1 1 0) : Complete n s := by
  obtain ⟨v0,h0,⟨t0,e0⟩,hs⟩ := take6 hs
  obtain ⟨v1,h1,e1,hs⟩ := take1 hs
  obtain ⟨v2,h2,⟨t2,e2⟩,hs⟩ := take7 hs
  refine useScheme (scheme123 t0 t2) par (by simp) ?_
  exact ⟨_, v0,h0,e0,v1,h1,e1,v2,h2,e2,rfl⟩

lemma use133 (par : s.card % 2 = 0)
    (hs : Supply n s 1 0 0 0 0 0 2 0) : Complete n s := by
  obtain ⟨v0,h0,e0,hs⟩ := take1 hs
  obtain ⟨v1,h1,⟨t1,e1⟩,hs⟩ := take7 hs
  obtain ⟨v2,h2,⟨t2,e2⟩,hs⟩ := take7 hs
  refine useScheme (scheme133 t1 t2) par (by simp) ?_
  exact ⟨_, v0,h0,e0,v1,h1,e1,v2,h2,e2,rfl⟩

lemma use222 (par : s.card % 2 = 0)
    (hs : Supply n s 0 3 0 0 0 0 0 0) : Complete n s := by
  obtain ⟨v0,h0,e0,hs⟩ := take2 hs
  obtain ⟨v1,h1,e1,hs⟩ := take2 hs
  obtain ⟨v2,h2,e2,hs⟩ := take2 hs
  refine useScheme (scheme222) par (by simp) ?_
  exact ⟨_, v0,h0,e0,v1,h1,e1,v2,h2,e2,rfl⟩

lemma use223 (par : s.card % 2 = 0)
    (hs : Supply n s 0 0 0 0 0 2 1 0) : Complete n s := by
  obtain ⟨v0,h0,⟨t0,e0⟩,hs⟩ := take6 hs
  obtain ⟨v1,h1,⟨t1,e1⟩,hs⟩ := take6 hs
  obtain ⟨v2,h2,⟨t2,e2⟩,hs⟩ := take7 hs
  refine useScheme (scheme223 t0 t1 t2) par (by simp) ?_
  exact ⟨_, v0,h0,e0,v1,h1,e1,v2,h2,e2,rfl⟩

lemma use224 (par : s.card % 2 = 0)
    (hs : Supply n s 0 2 0 1 0 0 0 0) : Complete n s := by
  obtain ⟨v0,h0,e0,hs⟩ := take2 hs
  obtain ⟨v1,h1,e1,hs⟩ := take2 hs
  obtain ⟨v2,h2,⟨t2,e2⟩,hs⟩ := take4 hs
  refine useScheme (scheme224 t2) par (by simp) ?_
  exact ⟨_, v0,h0,e0,v1,h1,e1,v2,h2,e2,rfl⟩

lemma use233 (par : s.card % 2 = 0)
    (hs : Supply n s 0 0 0 0 0 1 2 0) : Complete n s := by
  obtain ⟨v0,h0,⟨t0,e0⟩,hs⟩ := take6 hs
  obtain ⟨v1,h1,⟨t1,e1⟩,hs⟩ := take7 hs
  obtain ⟨v2,h2,⟨t2,e2⟩,hs⟩ := take7 hs
  refine useScheme (scheme233 t0 t1 t2) par (by simp) ?_
  exact ⟨_, v0,h0,e0,v1,h1,e1,v2,h2,e2,rfl⟩

lemma use244 (par : s.card % 2 = 0)
    (hs : Supply n s 0 1 0 2 0 0 0 0) : Complete n s := by
  obtain ⟨v0,h0,e0,hs⟩ := take2 hs
  obtain ⟨v1,h1,⟨t1,e1⟩,hs⟩ := take4 hs
  obtain ⟨v2,h2,⟨t2,e2⟩,hs⟩ := take4 hs
  refine useScheme (scheme244 t1 t2) par (by simp) ?_
  exact ⟨_, v0,h0,e0,v1,h1,e1,v2,h2,e2,rfl⟩

lemma use444 (par : s.card % 2 = 0)
    (hs : Supply n s 0 0 0 3 0 0 0 0) : Complete n s := by
  obtain ⟨v0,h0,⟨t0,e0⟩,hs⟩ := take4 hs
  obtain ⟨v1,h1,⟨t1,e1⟩,hs⟩ := take4 hs
  obtain ⟨v2,h2,⟨t2,e2⟩,hs⟩ := take4 hs
  refine useScheme (scheme444 t0 t1 t2) par (by simp) ?_
  exact ⟨_, v0,h0,e0,v1,h1,e1,v2,h2,e2,rfl⟩

lemma use1112 (par : s.card % 2 = 0)
    (hs : Supply n s 3 0 0 0 0 1 0 0) : Complete n s := by
  obtain ⟨v0,h0,e0,hs⟩ := take1 hs
  obtain ⟨v1,h1,e1,hs⟩ := take1 hs
  obtain ⟨v2,h2,e2,hs⟩ := take1 hs
  obtain ⟨v3,h3,⟨t3,e3⟩,hs⟩ := take6 hs
  refine useScheme (scheme1112 t3) par (by simp) ?_
  exact ⟨_, v0,h0,e0,v1,h1,e1,v2,h2,e2,v3,h3,e3,rfl⟩

lemma use1124 (par : s.card % 2 = 0)
    (hs : Supply n s 2 0 0 1 0 1 0 0) : Complete n s := by
  obtain ⟨v0,h0,e0,hs⟩ := take1 hs
  obtain ⟨v1,h1,e1,hs⟩ := take1 hs
  obtain ⟨v2,h2,⟨t2,e2⟩,hs⟩ := take6 hs
  obtain ⟨v3,h3,⟨t3,e3⟩,hs⟩ := take4 hs
  refine useScheme (scheme1124 t2 t3) par (by simp) ?_
  exact ⟨_, v0,h0,e0,v1,h1,e1,v2,h2,e2,v3,h3,e3,rfl⟩

lemma use3333 (par : s.card % 2 = 0)
    (hs : Supply n s 0 0 4 0 0 0 0 0) : Complete n s := by
  obtain ⟨v0,h0,e0,hs⟩ := take3 hs
  obtain ⟨v1,h1,e1,hs⟩ := take3 hs
  obtain ⟨v2,h2,e2,hs⟩ := take3 hs
  obtain ⟨v3,h3,e3,hs⟩ := take3 hs
  refine useScheme (scheme3333) par (by simp) ?_
  exact ⟨_, v0,h0,e0,v1,h1,e1,v2,h2,e2,v3,h3,e3,rfl⟩

lemma use3335 (par : s.card % 2 = 0)
    (hs : Supply n s 0 0 0 0 1 0 3 0) : Complete n s := by
  obtain ⟨v0,h0,⟨t0,e0⟩,hs⟩ := take7 hs
  obtain ⟨v1,h1,⟨t1,e1⟩,hs⟩ := take7 hs
  obtain ⟨v2,h2,⟨t2,e2⟩,hs⟩ := take7 hs
  obtain ⟨v3,h3,⟨t3,e3⟩,hs⟩ := take5 hs
  refine useScheme (scheme3335 t0 t2 t1 t3) par (by simp) ?_
  exact ⟨_, v0,h0,e0,v1,h1,e1,v2,h2,e2,v3,h3,e3,rfl⟩

lemma usesmall (par : s.card % 2 = 0) (sz : s.card = 4)
    (hs : Supply n s 2 2 0 0 0 0 0 0) : Complete n s := by
  obtain ⟨v0,h0,e0,hs⟩ := take1 hs
  obtain ⟨v1,h1,e1,hs⟩ := take1 hs
  obtain ⟨v2,h2,e2,hs⟩ := take2 hs
  obtain ⟨v3,h3,e3,hs⟩ := take2 hs
  refine useScheme (schemesmall) par (fun _ => sz) ?_
  exact ⟨_, v0,h0,e0,v1,h1,e1,v2,h2,e2,v3,h3,e3,rfl⟩

lemma usefour (par : s.card % 2 = 0) (sz : s.card = 4)
    (hs : Supply n s 3 0 0 0 0 0 0 1) : Complete n s := by
  obtain ⟨v0,h0,e0,hs⟩ := take1 hs
  obtain ⟨v1,h1,e1,hs⟩ := take1 hs
  obtain ⟨v2,h2,⟨t2,e2⟩,hs⟩ := take8 hs
  obtain ⟨v3,h3,e3,hs⟩ := take1 hs
  refine useScheme (schemefour t2) par (fun _ => sz) ?_
  exact ⟨_, v0,h0,e0,v1,h1,e1,v2,h2,e2,v3,h3,e3,rfl⟩

lemma usesix (par : s.card % 2 = 0)
    (hs : Supply n s 5 0 0 0 0 0 0 1) : Complete n s := by
  obtain ⟨v0,h0,e0,hs⟩ := take1 hs
  obtain ⟨v1,h1,e1,hs⟩ := take1 hs
  obtain ⟨v2,h2,e2,hs⟩ := take1 hs
  obtain ⟨v3,h3,⟨t3,e3⟩,hs⟩ := take8 hs
  obtain ⟨v4,h4,e4,hs⟩ := take1 hs
  obtain ⟨v5,h5,e5,hs⟩ := take1 hs
  refine useScheme (schemesix t3) par (by simp) ?_
  exact ⟨_, v0,h0,e0,v1,h1,e1,v2,h2,e2,v3,h3,e3,v4,h4,e4,v5,h5,e5,rfl⟩

set_option maxHeartbeats 1500000 in
lemma even_labels (n : W → ℕ) (s : Finset W) (large : 4 ≤ s.card) (par : s.card % 2 = 0)
    (pos : ∀ v ∈ s, 0 < n v) : Complete n s := by
  have total := freq_total pos
  let E := freq n s 2 + freq n s 4
  let O := freq n s 3 + freq n s 5
  let U := freq n s 1
  have et : E = freq n s 2 + freq n s 4 := rfl
  have ot : O = freq n s 3 + freq n s 5 := rfl
  have ut : U = freq n s 1 := rfl
  by_cases he : 3 ≤ E
  · by_cases h : 3 ≤ freq n s 2
    · exact use222 par (by unfold Supply; omega)
    by_cases j : 3 ≤ freq n s 4
    · exact use444 par (by unfold Supply; omega)
    by_cases jj : 2 ≤ freq n s 4
    · exact use244 par (by unfold Supply; omega)
    exact use224 par (by unfold Supply; omega)
  by_cases ho : 4 ≤ O
  · by_cases h : 4 ≤ freq n s 3
    · exact use3333 par (by unfold Supply; omega)
    exact use3335 par (by unfold Supply; omega)
  by_cases h : 2 ≤ O
  · by_cases j : 1 ≤ U
    · exact use133 par (by unfold Supply; omega)
    exact use233 par (by unfold Supply; omega)
  by_cases ee : 1 ≤ E
  · by_cases j : 1 ≤ O
    · by_cases jj : 2 ≤ E
      · exact use223 par (by unfold Supply; omega)
      exact use123 par (by unfold Supply; omega)
    by_cases hh : 3 ≤ U
    · exact use1112 par (by unfold Supply; omega)
    by_cases hj : 1 ≤ freq n s 4
    · exact use1124 par (by unfold Supply; omega)
    exact usesmall par (by omega) (by unfold Supply; omega)
  by_cases z : s.card = 4
  · exact usefour par z (by unfold Supply; omega)
  exact usesix par (by unfold Supply; omega)

variable {G : SimpleGraph W} {u p : W}

lemma tips (ht : G.IsTree) (rad : ∀ x, x = u ∨ G.Adj u x ∨ ∃ y, G.Adj u y ∧ G.Adj y x)
    {v z : W} (hv : G.Adj u v) (hz : G.Adj v z) (hne : z ≠ u) :
    ∀ x, G.Adj z x → x = v := by
  have path2 {a b : W} (ha : G.Adj u a) (hb : G.Adj a b) (h : b ≠ u) :
      (Walk.cons ha (Walk.cons hb Walk.nil)).IsPath := by
    simp [Walk.cons_isPath_iff,ha.ne,hb.ne,h.symm]
  have short (x : W) (w : G.Walk u x) (hw : w.IsPath) : w.length ≤ 2 := by
    have eq {q : G.Walk u x} (hq : q.IsPath) :=  (ht.existsUnique_path u x).unique hw hq
    rcases rad x with rfl|hx|⟨y,hy,hx⟩
    · rw [eq Walk.IsPath.nil]; simp
    · rw [eq (show (Walk.cons hx Walk.nil).IsPath by simp [Walk.cons_isPath_iff,hx.ne])]; simp
    by_cases e : x = u
    · subst x; rw [eq Walk.IsPath.nil]; simp
    rw [eq (path2 hy hx e)]
    simp
  intro x hx
  by_contra h
  by_cases e : x = u
  · subst x
    have hh := (ht.existsUnique_path u z).unique (path2 hv hz hne)
      (show (Walk.cons hx.symm Walk.nil).IsPath by simp [Walk.cons_isPath_iff,hne.symm])
    have := congrArg Walk.length hh
    simp at this
  have hh := short x (Walk.cons hv (Walk.cons hz (Walk.cons hx Walk.nil))) (by
    simp [Walk.cons_isPath_iff,hv.ne,hz.ne,hx.ne,hne.symm,Ne.symm e,Ne.symm h])
  simp at hh

variable [Fintype W] [DecidableRel G.Adj]

def children (G : SimpleGraph W) [DecidableRel G.Adj] (u v : W) :=
  (G.neighborFinset v).erase u

def arms (G : SimpleGraph W) [DecidableRel G.Adj] (u p : W) :=
  (G.neighborFinset u).erase p

/- Put zero at the centre, use the arm construction on all branches
except p, and give p the maximum. Complement all labels at the end. -/
lemma realize (ht : G.IsTree) (hp : G.Adj p u)
    (leaf : ∀ y, G.Adj p y → y = u)
    (rad : ∀ x, x = u ∨ G.Adj u x ∨ ∃ y, G.Adj u y ∧ G.Adj y x)
    (good : let C := children G u
            let s := arms G u p
            let N := s.card + s.sum (fun i => (C i).card)
            Covers (fun i => (C i).card) s (Icc 1 N) (Icc 1 N)) :
    let m := G.edgeFinset.card
    ∃ g : W → ℕ, (Function.Injective g ∧ (∀ x, g x ≤ m) ∧
      ∀ d ∈ Icc 1 m, ∃ x y, G.Adj x y ∧ Nat.dist (g x) (g y) = d) ∧ g p = 0 := by
  classical
  intro m
  let C := children G u
  let s := arms G u p
  let N := s.card + s.sum (fun i => (C i).card)
  have ha (v : W) : v ∈ s ↔ v ≠ p ∧ G.Adj u v := by simp [s,arms]
  have hc (v x : W) : x ∈ C v ↔ x ≠ u ∧ G.Adj v x := by simp [C,children]
  have tip (v : W) (hv : v ∈ s) (x : W) (hx : x ∈ C v) :=
    tips ht rad ((ha v).mp hv).2 ((hc v x).mp hx).2 ((hc v x).mp hx).1
  have uniq (v : W) (hv : v ∈ s) (x : W) (hx : x ∈ C v) (w : W) (hw : x ∈ C w) :
      w = v := tip v hv x hx w ((hc w x).mp hw).2.symm
  have far (v : W) (hv : v ∈ s) (x : W) (hx : x ∈ C v) : ¬G.Adj u x :=
    fun h => ((ha v).mp hv).2.ne (tip _ hv _ hx _ h.symm)
  have cnt : m = N+1 := by
    have d : (↑s : Set W).PairwiseDisjoint C := by
      intro v hv w hw hne
      exact Finset.disjoint_left.mpr (fun x hx hx' => hne (uniq v hv x hx w hx').symm)
    have e : (univ : Finset W) = insert u (insert p (s ∪ s.biUnion C)) := by
      ext x
      simp only [mem_univ,true_iff,mem_insert,mem_union,mem_biUnion]
      by_cases e : x = u
      · exact .inl e
      by_cases e' : x = p
      · exact .inr (.inl e')
      rcases rad x with h|h|⟨y,h,h'⟩
      · exact .inl h
      · exact .inr (.inr (.inl ((ha x).mpr ⟨e',h⟩)))
      have hy : y ≠ p := by rintro rfl; exact e (leaf x h')
      exact .inr (.inr (.inr ⟨y,(ha y).mpr ⟨hy,h⟩,(hc y x).mpr ⟨e,h'⟩⟩))
    have dn : Disjoint s (s.biUnion C) := by
      rw [Finset.disjoint_left]
      intro x hx h
      obtain ⟨v,hv,hc'⟩ := mem_biUnion.mp h
      exact far _ hv _ hc' ((ha x).mp hx).2
    have pu : p ∉ s ∪ s.biUnion C := by
      simp only [mem_union,ha,mem_biUnion]
      rintro (⟨h,_⟩|⟨v,hv,h⟩)
      · exact h rfl
      · exact far v ((ha v).mpr hv) p h hp.symm
    have uu : u ∉ insert p (s ∪ s.biUnion C) := by
      simp [ha,hc,hp.ne.symm]
    have h := congrArg Finset.card e
    rw [card_univ,card_insert_of_notMem uu,card_insert_of_notMem pu,
      card_union_of_disjoint dn,card_biUnion d] at h
    unfold m N
    exact Nat.add_right_cancel (ht.card_edgeFinset.trans h)
  obtain ⟨f,L,hl,lab,len⟩ := good
  have maps (v : W) : ∃ t : (W → ℕ), ∀ i ∈ L v, v ∈ s → ∃ x ∈ C v, t x = i := by
    by_cases hv : v ∈ s
    · let e : ↥(C v) ≃ ↥(L v) := Fintype.equivOfCardEq (by
        rw [Fintype.card_coe,Fintype.card_coe]; exact (hl _ hv).symm)
      refine ⟨fun x => if h : x ∈ C v then (e ⟨x,h⟩).val else 0, ?_⟩
      intro i hi _
      obtain ⟨x,hx⟩ := e.surjective ⟨i,hi⟩
      exact ⟨x.val,x.property,by dsimp only; rw [dif_pos x.property,hx]⟩
    exact ⟨fun _ => 0,fun _ _ h => False.elim (hv h)⟩
  choose t ht' using maps
  let g := fun x : W => if x = u then 0 else if x = p then m else if x ∈ s then f x
    else if h : ∃ v ∈ s, x ∈ C v then t h.choose x else 0
  have gu : g u = 0 := by simp [g]
  have gp : g p = m := by simp [g,hp.ne]
  have gv (v : W) (hv : v ∈ s) : g v = f v := by
    obtain ⟨hne,h⟩ := (ha v).mp hv
    simp [g,h.ne.symm,hne,hv]
  have gx (v : W) (hv : v ∈ s) (i : ℕ) (hi : i ∈ L v) : ∃ x, G.Adj v x ∧ g x = i := by
    obtain ⟨x,hx,tx⟩ := ht' v i hi hv
    have ex : ∃ w ∈ s, x ∈ C w := ⟨v,hv,hx⟩
    have xp : x ≠ p := by rintro rfl; exact far v hv _ hx hp.symm
    have xs : x ∉ s := fun hh => far v hv x hx ((ha x).mp hh).2
    refine ⟨x,((hc _ _).mp hx).2,?_⟩
    unfold g
    rw [if_neg ((hc _ _).mp hx).1,if_neg xp,if_neg xs,dif_pos ex,
      uniq v hv x hx _ ex.choose_spec.2,tx]
  have sur : Icc 0 m ⊆ univ.image g := by
    intro i hi
    apply mem_image.mpr
    simp only [mem_univ,true_and]
    by_cases e : i = 0
    · exact ⟨u,gu.trans e.symm⟩
    by_cases e' : i = m
    · exact ⟨p,gp.trans e'.symm⟩
    obtain ⟨v,hv,h|h⟩ := lab i (show i ∈ Icc 1 N from mem_Icc.mpr (by have := mem_Icc.mp hi; omega))
    · exact ⟨v,(gv _ hv).trans h.symm⟩
    obtain ⟨x,_,hx⟩ := gx _ hv _ h
    exact ⟨x,hx⟩
  have sz : (Icc 0 m).card = Fintype.card W := by
    have pos := Fintype.card_pos_iff.mpr (show Nonempty W from ⟨u⟩)
    rw [Nat.card_Icc]
    unfold m
    have := ht.card_edgeFinset
    omega
  have eq := eq_of_subset_of_card_le sur (by rw [sz,← card_univ]; exact card_image_le)
  have bound (x : W) : g x ≤ m :=
    (mem_Icc.mp (show g x ∈ Icc 0 m by rw [eq]; exact mem_image_of_mem _ (mem_univ _))).2
  have inj : Function.Injective g := by
    have hh := card_image_iff.mp (show (univ.image g).card = univ.card by rw [← eq,sz,card_univ])
    exact fun x y h => hh (mem_univ x) (mem_univ y) h
  refine ⟨fun x => m-g x,⟨?_,fun _ => Nat.sub_le _ _,?_⟩,by simp [gp]⟩
  · intro x y h
    have := bound x
    have := bound y
    dsimp only at h
    exact inj (by omega)
  · intro d hd
    have dm := mem_Icc.mp hd
    by_cases e : d = m
    · exact ⟨p,u,hp,by dsimp only; rw [gp,gu]; simp only [Nat.dist]; omega⟩
    obtain ⟨v,hv,h|⟨i,hi,h⟩⟩ := len d (show d ∈ Icc 1 N from mem_Icc.mpr (by omega))
    · refine ⟨u,v,((ha v).mp hv).2,?_⟩
      dsimp only
      rw [gu,gv v hv]
      simp only [Nat.dist]
      omega
    obtain ⟨x,hx,hgx⟩ := gx _ hv _ hi
    refine ⟨v,x,hx,?_⟩
    have := bound v
    have := bound x
    rw [← gv v hv,← hgx] at h
    simp only [Nat.dist] at h ⊢
    omega

lemma conclude : OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R3.H2 := by
  intro V _ _ S _ p u ht hp leaf _ _ _ bad fork rad
  obtain ⟨v,w,hv,hw,hvp,hwp,hvw⟩ := fork
  let s := arms S u p
  let n := fun i => (children S u i).card
  let N := s.card + s.sum n
  have hv' : v ∈ s := by simp [s,arms,hvp,hv]
  have hw' : w ∈ s := by simp [s,arms,hwp,hw]
  have no : ¬Covers n s (Icc 1 N) (Icc 1 N) := fun h => bad (realize ht hp leaf rad h)
  have e : s.card%2 = 0 := by
    by_contra hc
    exact no (odd_labels (by omega) n)
  have pos (i : V) (hi : i ∈ s) : 0 < n i := by
    by_contra hc
    exact no (withEmpty e hi (by omega))
  have small : s.card < 4 := lt_of_not_ge fun h => no (even_labels n s h e pos)
  have child (i : V) (hi : i ∈ s) : ∃ z, S.Adj i z ∧ z ≠ u := by
    obtain ⟨z,hz⟩ := card_pos.mp (pos i hi)
    simp only [children,mem_erase,mem_neighborFinset] at hz
    exact ⟨z,hz.2,hz.1⟩
  refine ⟨v,w,hvp,hwp,hvw,hv,hw,?_,⟨child v hv',fun _ => tips ht rad hv⟩,
    ⟨child w hw',fun _ => tips ht rad hw⟩⟩
  have eq : ({v,w} : Finset V) = s := eq_of_subset_of_card_le
    (by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption) (by rw [card_pair hvw]; omega)
  intro y hy
  by_cases h : y = p
  · exact .inl h
  have hh : y ∈ s := by simp [s,arms,h,hy]
  rw [← eq] at hh
  exact .inr (by simpa using hh)

end ForkLabels

theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R3.H2 :=
  ForkLabels.conclude
