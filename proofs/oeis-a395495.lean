import OMAStatements.S_oeis_a395495
import Mathlib

/-!
# A size-57 counterexample at order 11

Myeongjin Kang gave this fixed-polyomino container in
https://mathdb.com/abs/2611.00029. We verify it using a rooted search.
The root is the leftmost cell on the bottom row. At each frontier cell,
the search includes or excludes it. A bit in the running intersection
records a single translation placing every included cell in the container.
-/
-- Credit: @VestigeClub
-- Credit: @eltociear (previous shortening)
-- Credit: Myeongjin Kang (57-cell construction)
-- Credit: @StarrySky123123 (single bitmap for all translations)
-- Source: https://oeis.org/A395495
-- Source: https://mathdb.com/abs/2611.00029
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/26997
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/46850
namespace PolyominoSearch
abbrev Cell := ℤ × ℤ

def inDiamond (p : Cell) : Bool :=
  decide (|p.1|+|p.2|≤5 ∧ ¬(|p.1|=2 ∧ |p.2|=2))

def shift (j : ℕ) : Cell := (((j%11 : ℕ):ℤ)-5, ((j/11 : ℕ):ℤ)-5)

/-- Read the row-major bitmap of the container at offset (x-10,y).
Moving up y rows drops 11*y bits. Moving horizontally could wrap a
translation into a different row, so intersect with the same clipped
11-bit column window in all eleven rows. The finite certificate below
rechecks geometric membership for every allowed translation. -/
def slot (x y : ℕ) : ℕ :=
  let shape := 0x80380f82e8ffbffbfe2e83e038020
  let rows := (2^121 - 1) / 2047
  let cols := ((2047 <<< (20-x)) >>> 10) % 2048
  let moved := ((shape >>> (11*y)) <<< (20-x)) >>> 10
  (moved &&& (rows*cols)) % 2^121

def movesFor (p : Cell) : ℕ :=
  if -10≤p.1 ∧ p.1≤10 ∧ 0≤p.2 ∧ p.2≤10 then slot (p.1+10).toNat p.2.toNat else 0

def afterRoot (p : Cell) : Bool := decide (0<p.2 ∨ (p.2=0 ∧ 0≤p.1))

def adjacent (p : Cell) : List Cell :=
  [(p.1+1,p.2), (p.1-1,p.2), (p.1,p.2+1), (p.1,p.2-1)]

def key (p : Cell) : ℕ := Encodable.encode p

def tagCells (xs : List Cell) (s : ℕ) : ℕ :=
  xs.foldr (fun p old => old ||| (1 <<< key p)) s

def fresh (p : Cell) (seen : ℕ) : List Cell :=
  (adjacent p).filter (fun q => afterRoot q && !(seen.testBit (key q)))

def inspect (later : List Cell → ℕ → ℕ → Bool) (seen possible : ℕ) : List Cell → Bool
  | [] => true
  | v::tail =>
      let add := fresh v seen
      later (add++tail) (tagCells add seen) (possible &&& movesFor v) &&
        inspect later seen possible tail

def check : ℕ → List Cell → ℕ → ℕ → Bool
  | 0, _, _, possible => possible != 0
  | n+1, queue, seen, possible => inspect (check n) seen possible queue

def origin : Cell := (0,0)
def firstQueue := fresh origin (tagCells [origin] 0)
def allFit (n : ℕ) : Bool :=
  check n firstQueue (tagCells firstQueue (tagCells [origin] 0)) (movesFor origin)

end PolyominoSearch

namespace PolyominoSearch

private theorem marked (xs : List Cell) (s : ℕ) (x : Cell) :
    (tagCells xs s).testBit (key x)=true ↔ x∈xs ∨ s.testBit (key x)=true := by
  induction xs with
  | nil => simp [tagCells]
  | cons a xs ih =>
    change ((tagCells xs s) ||| (1 <<< key a)).testBit (key x)=true ↔
      x∈a::xs ∨ s.testBit (key x)=true
    have injective : Function.Injective key := Encodable.encode_injective
    rw [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons,injective.eq_iff]
    tauto

def Boundary (whole : Finset Cell) : Prop :=
  ∀ A : Finset Cell, A.Nonempty → A⊆whole → A≠whole →
    ∃ u∈A, ∃ v∈whole, v∉A ∧ v∈adjacent u

def Covered (whole : Finset Cell) : Prop :=
  ∃ j : ℕ, ∀ p∈whole, (movesFor p).testBit j=true

private structure State (whole taken : Finset Cell) (todo : List Cell) (seen possible : ℕ) : Prop where
  sub : taken⊆whole
  nonempty : taken.Nonempty
  pending : ∀ p∈whole, seen.testBit (key p)=true → p∈taken ∨ p∈todo
  frontier : ∀ u∈taken, ∀ p∈whole, p∈adjacent u → seen.testBit (key p)=true
  usable : ∀ j, possible.testBit j=true → ∀ p∈taken, (movesFor p).testBit j=true

private theorem skip {whole taken v tail seen possible}
    (st : State whole taken (v::tail) seen possible) (miss : ¬(v∈whole ∧ v∉taken)) :
    State whole taken tail seen possible := by
  refine ⟨st.sub,st.nonempty,?_,st.frontier,st.usable⟩
  intro p hp bit
  rcases st.pending p hp bit with branch | mem
  · exact Or.inl branch
  rcases List.mem_cons.mp mem with rfl | later
  · exact Or.inl (by by_contra no; exact miss ⟨hp,no⟩)
  · exact Or.inr later

private theorem add {whole taken v tail seen possible}
    (st : State whole taken (v::tail) seen possible) (hv : v∈whole)
    (allowed : ∀ p∈whole, afterRoot p=true) :
    State whole (insert v taken) (fresh v seen++tail) (tagCells (fresh v seen) seen)
      (possible &&& movesFor v) := by
  refine ⟨Finset.insert_subset hv st.sub,Finset.insert_nonempty _ _,?_,?_,?_⟩
  · intro p hp bit
    rcases (marked _ _ _).mp bit with added | old
    · exact Or.inr (List.mem_append_left _ added)
    rcases st.pending p hp old with takenP | todo
    · exact Or.inl (Finset.mem_insert_of_mem takenP)
    rcases List.mem_cons.mp todo with rfl | later
    · exact Or.inl (Finset.mem_insert_self _ _)
    · exact Or.inr (List.mem_append_right _ later)
  · intro u hu p hp adj
    apply (marked _ _ _).mpr
    rcases Finset.mem_insert.mp hu with rfl | prior
    · by_cases seenP : seen.testBit (key p)=true
      · exact Or.inr seenP
      · exact Or.inl (List.mem_filter.mpr ⟨adj,by simp [allowed p hp,seenP]⟩)
    · exact Or.inr (st.frontier u prior p hp adj)
  · intro j bit p hp
    rw [Nat.testBit_and,Bool.and_eq_true] at bit
    rcases Finset.mem_insert.mp hp with rfl | prior
    · exact bit.2
    · exact st.usable j bit.1 p prior

/-- Follow the branch prescribed by the target piece. Connectivity guarantees a
frontier edge until the piece is complete. -/
private theorem check_sound (whole : Finset Cell) (boundary : Boundary whole)
    (allowed : ∀ p∈whole, afterRoot p=true) (n : ℕ) :
    ∀ todo seen possible taken, State whole taken todo seen possible →
    taken.card+n=whole.card → check n todo seen possible=true → Covered whole := by
  induction n with
  | zero =>
    intro todo seen possible taken st count checked
    have nonzero : possible ≠ 0 := by simpa [check] using checked
    obtain ⟨j,bit⟩ := Nat.exists_testBit_of_ne_zero nonzero
    have eq := Finset.eq_of_subset_of_card_le st.sub (by omega)
    exact ⟨j,eq ▸ st.usable j bit⟩
  | succ n ih =>
    intro todo
    induction todo with
    | nil =>
      intro seen possible taken st count checked
      have ne : taken≠whole := by intro eq; subst taken; omega
      obtain ⟨u,hu,v,hv,out,edge⟩ := boundary taken st.nonempty st.sub ne
      rcases st.pending v hv (st.frontier u hu v hv edge) with branch | bad
      · exact (out branch).elim
      · exact (List.not_mem_nil bad).elim
    | cons v tail lower =>
      intro seen possible taken st count checked
      change (check n (fresh v seen++tail) (tagCells (fresh v seen) seen)
        (possible &&& movesFor v) && inspect (check n) seen possible tail)=true at checked
      rw [Bool.and_eq_true] at checked
      obtain ⟨yes,no⟩ := checked
      by_cases has : v∈whole ∧ v∉taken
      · apply ih _ _ _ _ (add st has.1 allowed) _ yes
        rw [Finset.card_insert_of_notMem has.2]
        omega
      · exact lower seen possible taken (skip st has) count no

theorem rooted (whole : Finset Cell) (contains : origin∈whole) (n : ℕ) (size : whole.card=n+1)
    (allowed : ∀ p∈whole, afterRoot p=true) (boundary : Boundary whole)
    (verified : allFit n=true) : Covered whole := by
  apply check_sound whole boundary allowed n firstQueue _ _ {origin} _ (by simpa [Nat.add_comm] using size.symm) verified
  refine ⟨Finset.singleton_subset_iff.mpr contains,Finset.singleton_nonempty _,?_,?_,?_⟩
  · intro p hp bit
    rcases (marked _ _ _).mp bit with queue | before
    · exact Or.inr queue
    rcases (marked _ _ _).mp before with start | zero
    · exact Or.inl (by simpa using start)
    · simp at zero
  · intro u hu p hp edge
    have eq := Finset.mem_singleton.mp hu
    subst u
    apply (marked _ _ _).mpr
    by_cases old : (tagCells [origin] 0).testBit (key p)=true
    · exact Or.inr old
    · exact Or.inl (List.mem_filter.mpr ⟨edge,by simp [allowed p hp,old]⟩)
  · intro j hj p hp
    simpa only [Finset.mem_singleton.mp hp] using hj

end PolyominoSearch

namespace PolyominoSearch

private def slotCheck (y x j : ℕ) : Bool :=
  !(slot x y).testBit j || inDiamond ((((x : ℤ)-10,(y : ℤ)) : Cell)+shift j)

private theorem geometricTable :
    (List.range 11).all (fun y => (List.range 21).all (fun x =>
      (List.range 121).all (fun j => slotCheck y x j)))=true := by
  decide +kernel

theorem fits_of_bit {p : Cell} {j : ℕ} (bit : (movesFor p).testBit j=true) :
    inDiamond (p+shift j)=true := by
  unfold movesFor at bit
  split at bit
  next guard =>
    obtain ⟨xl,xh,yl,yh⟩ := guard
    have bound : slot (p.1+10).toNat p.2.toNat < 2^121 := Nat.mod_lt _ (by decide)
    have jbound : j<121 := by
      by_contra! large
      have off := Nat.testBit_lt_two_pow (lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide : 0<2) large))
      rw [off] at bit
      contradiction
    have x : (p.1+10).toNat < 21 := by omega
    have y : p.2.toNat < 11 := by omega
    have a := List.all_eq_true.mp geometricTable p.2.toNat (List.mem_range.mpr y)
    have b := List.all_eq_true.mp a (p.1+10).toNat (List.mem_range.mpr x)
    have c := List.all_eq_true.mp b j (List.mem_range.mpr jbound)
    have xpos : (((p.1+10).toNat : ℤ)-10)=p.1 := by omega
    have ypos : (p.2.toNat : ℤ)=p.2 := by omega
    simpa only [slotCheck,bit,Bool.not_true,Bool.false_or,xpos,ypos,Prod.mk.eta] using c
  next no => simp at bit

end PolyominoSearch

namespace PolyominoSearch

open OMA.S_oeis_a395495 (squareGrid Polyomino)

private theorem neighbors_iff (p q : Cell) : q ∈ adjacent p ↔ squareGrid.Adj p q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  change (c,d) ∈ [(a+1,b),(a-1,b),(a,b+1),(a,b-1)] ↔ |a-c|+|b-d|=1
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  simp only [abs_eq_max_neg]
  omega

private theorem shifted_neighbors {p q o : Cell} (edge : squareGrid.Adj p q) :
    q-o∈adjacent (p-o) := by
  apply (neighbors_iff _ _).mpr
  change |(p.1-o.1)-(q.1-o.1)|+|(p.2-o.2)-(q.2-o.2)|=1
  change |p.1-q.1|+|p.2-q.2|=1 at edge
  simpa only [sub_sub_sub_cancel_right] using edge

theorem translated_boundary (P : Finset Cell) (connected : Polyomino P) (o : Cell) :
    Boundary (P.image (fun p => p-o)) := by
  intro A existsA sub ne
  by_contra absent
  have closed {u v : ↥P} (adj : (squareGrid.induce (P : Set Cell)).Adj u v)
      (reached : u.val-o∈A) : v.val-o∈A := by
    by_contra outside
    exact absent ⟨u.val-o,reached,v.val-o,Finset.mem_image.mpr ⟨v.val,v.property,rfl⟩,
      outside,shifted_neighbors adj⟩
  have propagate {u v : ↥P} (walk : (squareGrid.induce (P : Set Cell)).Walk u v) :
      u.val-o∈A → v.val-o∈A := by
    induction walk with
    | nil => exact id
    | cons adj rest ih => exact fun hu => ih (closed adj hu)
  obtain ⟨a,ha⟩ := existsA
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp (sub ha)
  apply ne
  apply Finset.Subset.antisymm sub
  intro z hz
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨walk⟩ := connected.preconnected ⟨s,hs⟩ ⟨t,ht⟩
  exact propagate walk ha

noncomputable def container : Finset Cell :=
  ((Finset.Icc (-5 : ℤ) 5) ×ˢ (Finset.Icc (-5 : ℤ) 5)).filter (fun p => inDiamond p=true)

theorem inside_mem {p : Cell} (hp : inDiamond p=true) : p∈container := by
  have bounds := (of_decide_eq_true hp).1
  have hx : |p.1|≤5 := by have := abs_nonneg p.2; omega
  have hy : |p.2|≤5 := by have := abs_nonneg p.1; omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,hp⟩
  · exact Finset.mem_Icc.mpr (abs_le.mp hx)
  · exact Finset.mem_Icc.mpr (abs_le.mp hy)

theorem container_size : container.card=57 := by decide +kernel

private def weight (p : Cell) : ℕ := p.1.natAbs+p.2.natAbs

private theorem descent :
    ∀ p∈container, p≠origin → ∃ q∈adjacent p, q∈container ∧ weight q<weight p := by
  decide +kernel

private theorem center_mem : origin∈container := by decide +kernel

private theorem reachable_center (p : ↥container) :
    (squareGrid.induce (container : Set Cell)).Reachable p ⟨origin,center_mem⟩ := by
  by_cases center : p.val=origin
  · have eq : p=⟨origin,center_mem⟩ := Subtype.ext center
    subst p
    exact .rfl
  · obtain ⟨q,neighbor,member,less⟩ := descent p.val p.property center
    have edge : (squareGrid.induce (container : Set Cell)).Adj p ⟨q,member⟩ :=
      (neighbors_iff _ _).mp neighbor
    exact edge.reachable.trans (reachable_center ⟨q,member⟩)
termination_by weight p.val

theorem container_connected : Polyomino container where
  preconnected p q := (reachable_center p).trans (reachable_center q).symm
  nonempty := ⟨⟨origin,center_mem⟩⟩

end PolyominoSearch

namespace PolyominoSearch

open OMA.S_oeis_a395495 (Polyomino Universal)

theorem universal_of_search (tested : allFit 10=true) : Universal 11 container := by
  refine ⟨container_connected,?_⟩
  intro P card connected
  have nonempty : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,ha,low⟩ := P.exists_min_image Prod.snd nonempty
  let bottom := P.filter (fun p => p.2=a.2)
  have nonemptyBottom : bottom.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨o,ho,first⟩ := bottom.exists_min_image Prod.fst nonemptyBottom
  obtain ⟨member,level⟩ := Finset.mem_filter.mp ho
  let whole := P.image (fun p => p-o)
  have contains : origin∈whole := by
    exact Finset.mem_image.mpr ⟨o,member,by rw [sub_self]; rfl⟩
  have size : whole.card=10+1 := by
    change (P.image (fun p => p-o)).card=11
    rw [Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h),card]
  have allowed : ∀ p∈whole, afterRoot p=true := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    apply decide_eq_true
    change 0<q.2-o.2 ∨ (q.2-o.2=0 ∧ 0≤q.1-o.1)
    have atLeast := low q hq
    by_cases same : q.2=a.2
    · have hx := first q (Finset.mem_filter.mpr ⟨hq,same⟩)
      change o.1≤q.1 at hx
      exact Or.inr ⟨by omega,by omega⟩
    · change a.2≤q.2 at atLeast
      exact Or.inl (by omega)
  obtain ⟨j,covered⟩ := rooted whole contains 10 size allowed (translated_boundary P connected o) tested
  refine ⟨shift j-o,?_⟩
  intro p memberP
  have translated := inside_mem (fits_of_bit (covered (p-o) (Finset.mem_image.mpr ⟨p,memberP,rfl⟩)))
  have shift_eq : p+(shift j-o)=(p-o)+shift j := by abel
  simpa only [shift_eq] using translated

end PolyominoSearch

namespace PolyominoSearch

/-- Explicit starting states keep each closed kernel computation small. -/
private structure SearchState where
  remaining : ℕ
  queue : List Cell
  seen : ℕ
  possible : ℕ

private def validState (s : SearchState) := check s.remaining s.queue s.seen s.possible

private def takeFront (s : SearchState) : SearchState :=
  match s with
  | ⟨n+1,v::tail,seen,possible⟩ =>
      let next := fresh v seen
      ⟨n,next++tail,tagCells next seen,possible &&& movesFor v⟩
  | x => x

private def omitFront (s : SearchState) : SearchState :=
  match s with
  | ⟨n+1,_::tail,seen,possible⟩ => ⟨n+1,tail,seen,possible⟩
  | x => x

private theorem splitChecked (s : SearchState) (a : validState (takeFront s)=true)
    (b : validState (omitFront s)=true) : validState s=true := by
  obtain ⟨_ | n,queue,seen,possible⟩ := s
  · exact a
  · cases queue with
    | nil => rfl
    | cons v tail =>
      change (_ && _)=true
      rw [Bool.and_eq_true]
      exact ⟨a,b⟩

private def start : SearchState :=
  ⟨10,firstQueue,tagCells firstQueue (tagCells [origin] 0),movesFor origin⟩

private theorem testYYYYYY : validState (takeFront (takeFront (takeFront (takeFront (takeFront (takeFront start))))))=true := by decide +kernel

private theorem testYYYYYN : validState (omitFront (takeFront (takeFront (takeFront (takeFront (takeFront start))))))=true := by decide +kernel

private theorem testYYYYY : validState (takeFront (takeFront (takeFront (takeFront (takeFront start)))))=true := splitChecked _ testYYYYYY testYYYYYN

private theorem testYYYYNY : validState (takeFront (omitFront (takeFront (takeFront (takeFront (takeFront start))))))=true := by decide +kernel

private theorem testYYYYNN : validState (omitFront (omitFront (takeFront (takeFront (takeFront (takeFront start))))))=true := by decide +kernel

private theorem testYYYYN : validState (omitFront (takeFront (takeFront (takeFront (takeFront start)))))=true := splitChecked _ testYYYYNY testYYYYNN

private theorem testYYYY : validState (takeFront (takeFront (takeFront (takeFront start))))=true := splitChecked _ testYYYYY testYYYYN

private theorem testYYYNYY : validState (takeFront (takeFront (omitFront (takeFront (takeFront (takeFront start))))))=true := by decide +kernel

private theorem testYYYNYN : validState (omitFront (takeFront (omitFront (takeFront (takeFront (takeFront start))))))=true := by decide +kernel

private theorem testYYYNY : validState (takeFront (omitFront (takeFront (takeFront (takeFront start)))))=true := splitChecked _ testYYYNYY testYYYNYN

private theorem testYYYNNY : validState (takeFront (omitFront (omitFront (takeFront (takeFront (takeFront start))))))=true := by decide +kernel

private theorem testYYYNNN : validState (omitFront (omitFront (omitFront (takeFront (takeFront (takeFront start))))))=true := by decide +kernel

private theorem testYYYNN : validState (omitFront (omitFront (takeFront (takeFront (takeFront start)))))=true := splitChecked _ testYYYNNY testYYYNNN

private theorem testYYYN : validState (omitFront (takeFront (takeFront (takeFront start))))=true := splitChecked _ testYYYNY testYYYNN

private theorem testYYY : validState (takeFront (takeFront (takeFront start)))=true := splitChecked _ testYYYY testYYYN

private theorem testYYNYYY : validState (takeFront (takeFront (takeFront (omitFront (takeFront (takeFront start))))))=true := by decide +kernel

private theorem testYYNYYN : validState (omitFront (takeFront (takeFront (omitFront (takeFront (takeFront start))))))=true := by decide +kernel

private theorem testYYNYY : validState (takeFront (takeFront (omitFront (takeFront (takeFront start)))))=true := splitChecked _ testYYNYYY testYYNYYN

private theorem testYYNYNY : validState (takeFront (omitFront (takeFront (omitFront (takeFront (takeFront start))))))=true := by decide +kernel

private theorem testYYNYNN : validState (omitFront (omitFront (takeFront (omitFront (takeFront (takeFront start))))))=true := by decide +kernel

private theorem testYYNYN : validState (omitFront (takeFront (omitFront (takeFront (takeFront start)))))=true := splitChecked _ testYYNYNY testYYNYNN

private theorem testYYNY : validState (takeFront (omitFront (takeFront (takeFront start))))=true := splitChecked _ testYYNYY testYYNYN

private theorem testYYNNYY : validState (takeFront (takeFront (omitFront (omitFront (takeFront (takeFront start))))))=true := by decide +kernel

private theorem testYYNNYN : validState (omitFront (takeFront (omitFront (omitFront (takeFront (takeFront start))))))=true := by decide +kernel

private theorem testYYNNY : validState (takeFront (omitFront (omitFront (takeFront (takeFront start)))))=true := splitChecked _ testYYNNYY testYYNNYN

private theorem testYYNNNY : validState (takeFront (omitFront (omitFront (omitFront (takeFront (takeFront start))))))=true := by decide +kernel

private theorem testYYNNNN : validState (omitFront (omitFront (omitFront (omitFront (takeFront (takeFront start))))))=true := by decide +kernel

private theorem testYYNNN : validState (omitFront (omitFront (omitFront (takeFront (takeFront start)))))=true := splitChecked _ testYYNNNY testYYNNNN

private theorem testYYNN : validState (omitFront (omitFront (takeFront (takeFront start))))=true := splitChecked _ testYYNNY testYYNNN

private theorem testYYN : validState (omitFront (takeFront (takeFront start)))=true := splitChecked _ testYYNY testYYNN

private theorem testYY : validState (takeFront (takeFront start))=true := splitChecked _ testYYY testYYN

private theorem testYNYYYY : validState (takeFront (takeFront (takeFront (takeFront (omitFront (takeFront start))))))=true := by decide +kernel

private theorem testYNYYYN : validState (omitFront (takeFront (takeFront (takeFront (omitFront (takeFront start))))))=true := by decide +kernel

private theorem testYNYYY : validState (takeFront (takeFront (takeFront (omitFront (takeFront start)))))=true := splitChecked _ testYNYYYY testYNYYYN

private theorem testYNYYNY : validState (takeFront (omitFront (takeFront (takeFront (omitFront (takeFront start))))))=true := by decide +kernel

private theorem testYNYYNN : validState (omitFront (omitFront (takeFront (takeFront (omitFront (takeFront start))))))=true := by decide +kernel

private theorem testYNYYN : validState (omitFront (takeFront (takeFront (omitFront (takeFront start)))))=true := splitChecked _ testYNYYNY testYNYYNN

private theorem testYNYY : validState (takeFront (takeFront (omitFront (takeFront start))))=true := splitChecked _ testYNYYY testYNYYN

private theorem testYNYNYY : validState (takeFront (takeFront (omitFront (takeFront (omitFront (takeFront start))))))=true := by decide +kernel

private theorem testYNYNYN : validState (omitFront (takeFront (omitFront (takeFront (omitFront (takeFront start))))))=true := by decide +kernel

private theorem testYNYNY : validState (takeFront (omitFront (takeFront (omitFront (takeFront start)))))=true := splitChecked _ testYNYNYY testYNYNYN

private theorem testYNYNNY : validState (takeFront (omitFront (omitFront (takeFront (omitFront (takeFront start))))))=true := by decide +kernel

private theorem testYNYNNN : validState (omitFront (omitFront (omitFront (takeFront (omitFront (takeFront start))))))=true := by decide +kernel

private theorem testYNYNN : validState (omitFront (omitFront (takeFront (omitFront (takeFront start)))))=true := splitChecked _ testYNYNNY testYNYNNN

private theorem testYNYN : validState (omitFront (takeFront (omitFront (takeFront start))))=true := splitChecked _ testYNYNY testYNYNN

private theorem testYNY : validState (takeFront (omitFront (takeFront start)))=true := splitChecked _ testYNYY testYNYN

private theorem testYNNYYY : validState (takeFront (takeFront (takeFront (omitFront (omitFront (takeFront start))))))=true := by decide +kernel

private theorem testYNNYYN : validState (omitFront (takeFront (takeFront (omitFront (omitFront (takeFront start))))))=true := by decide +kernel

private theorem testYNNYY : validState (takeFront (takeFront (omitFront (omitFront (takeFront start)))))=true := splitChecked _ testYNNYYY testYNNYYN

private theorem testYNNYNY : validState (takeFront (omitFront (takeFront (omitFront (omitFront (takeFront start))))))=true := by decide +kernel

private theorem testYNNYNN : validState (omitFront (omitFront (takeFront (omitFront (omitFront (takeFront start))))))=true := by decide +kernel

private theorem testYNNYN : validState (omitFront (takeFront (omitFront (omitFront (takeFront start)))))=true := splitChecked _ testYNNYNY testYNNYNN

private theorem testYNNY : validState (takeFront (omitFront (omitFront (takeFront start))))=true := splitChecked _ testYNNYY testYNNYN

private theorem testYNNNYY : validState (takeFront (takeFront (omitFront (omitFront (omitFront (takeFront start))))))=true := by decide +kernel

private theorem testYNNNYN : validState (omitFront (takeFront (omitFront (omitFront (omitFront (takeFront start))))))=true := by decide +kernel

private theorem testYNNNY : validState (takeFront (omitFront (omitFront (omitFront (takeFront start)))))=true := splitChecked _ testYNNNYY testYNNNYN

private theorem testYNNNNY : validState (takeFront (omitFront (omitFront (omitFront (omitFront (takeFront start))))))=true := by decide +kernel

private theorem testYNNNNN : validState (omitFront (omitFront (omitFront (omitFront (omitFront (takeFront start))))))=true := by decide +kernel

private theorem testYNNNN : validState (omitFront (omitFront (omitFront (omitFront (takeFront start)))))=true := splitChecked _ testYNNNNY testYNNNNN

private theorem testYNNN : validState (omitFront (omitFront (omitFront (takeFront start))))=true := splitChecked _ testYNNNY testYNNNN

private theorem testYNN : validState (omitFront (omitFront (takeFront start)))=true := splitChecked _ testYNNY testYNNN

private theorem testYN : validState (omitFront (takeFront start))=true := splitChecked _ testYNY testYNN

private theorem testY : validState (takeFront start)=true := splitChecked _ testYY testYN

private theorem testNYYYYY : validState (takeFront (takeFront (takeFront (takeFront (takeFront (omitFront start))))))=true := by decide +kernel

private theorem testNYYYYN : validState (omitFront (takeFront (takeFront (takeFront (takeFront (omitFront start))))))=true := by decide +kernel

private theorem testNYYYY : validState (takeFront (takeFront (takeFront (takeFront (omitFront start)))))=true := splitChecked _ testNYYYYY testNYYYYN

private theorem testNYYYNY : validState (takeFront (omitFront (takeFront (takeFront (takeFront (omitFront start))))))=true := by decide +kernel

private theorem testNYYYNN : validState (omitFront (omitFront (takeFront (takeFront (takeFront (omitFront start))))))=true := by decide +kernel

private theorem testNYYYN : validState (omitFront (takeFront (takeFront (takeFront (omitFront start)))))=true := splitChecked _ testNYYYNY testNYYYNN

private theorem testNYYY : validState (takeFront (takeFront (takeFront (omitFront start))))=true := splitChecked _ testNYYYY testNYYYN

private theorem testNYYNYY : validState (takeFront (takeFront (omitFront (takeFront (takeFront (omitFront start))))))=true := by decide +kernel

private theorem testNYYNYN : validState (omitFront (takeFront (omitFront (takeFront (takeFront (omitFront start))))))=true := by decide +kernel

private theorem testNYYNY : validState (takeFront (omitFront (takeFront (takeFront (omitFront start)))))=true := splitChecked _ testNYYNYY testNYYNYN

private theorem testNYYNNY : validState (takeFront (omitFront (omitFront (takeFront (takeFront (omitFront start))))))=true := by decide +kernel

private theorem testNYYNNN : validState (omitFront (omitFront (omitFront (takeFront (takeFront (omitFront start))))))=true := by decide +kernel

private theorem testNYYNN : validState (omitFront (omitFront (takeFront (takeFront (omitFront start)))))=true := splitChecked _ testNYYNNY testNYYNNN

private theorem testNYYN : validState (omitFront (takeFront (takeFront (omitFront start))))=true := splitChecked _ testNYYNY testNYYNN

private theorem testNYY : validState (takeFront (takeFront (omitFront start)))=true := splitChecked _ testNYYY testNYYN

private theorem testNYNYYY : validState (takeFront (takeFront (takeFront (omitFront (takeFront (omitFront start))))))=true := by decide +kernel

private theorem testNYNYYN : validState (omitFront (takeFront (takeFront (omitFront (takeFront (omitFront start))))))=true := by decide +kernel

private theorem testNYNYY : validState (takeFront (takeFront (omitFront (takeFront (omitFront start)))))=true := splitChecked _ testNYNYYY testNYNYYN

private theorem testNYNYNY : validState (takeFront (omitFront (takeFront (omitFront (takeFront (omitFront start))))))=true := by decide +kernel

private theorem testNYNYNN : validState (omitFront (omitFront (takeFront (omitFront (takeFront (omitFront start))))))=true := by decide +kernel

private theorem testNYNYN : validState (omitFront (takeFront (omitFront (takeFront (omitFront start)))))=true := splitChecked _ testNYNYNY testNYNYNN

private theorem testNYNY : validState (takeFront (omitFront (takeFront (omitFront start))))=true := splitChecked _ testNYNYY testNYNYN

private theorem testNYNNYY : validState (takeFront (takeFront (omitFront (omitFront (takeFront (omitFront start))))))=true := by decide +kernel

private theorem testNYNNYN : validState (omitFront (takeFront (omitFront (omitFront (takeFront (omitFront start))))))=true := by decide +kernel

private theorem testNYNNY : validState (takeFront (omitFront (omitFront (takeFront (omitFront start)))))=true := splitChecked _ testNYNNYY testNYNNYN

private theorem testNYNNNY : validState (takeFront (omitFront (omitFront (omitFront (takeFront (omitFront start))))))=true := by decide +kernel

private theorem testNYNNNN : validState (omitFront (omitFront (omitFront (omitFront (takeFront (omitFront start))))))=true := by decide +kernel

private theorem testNYNNN : validState (omitFront (omitFront (omitFront (takeFront (omitFront start)))))=true := splitChecked _ testNYNNNY testNYNNNN

private theorem testNYNN : validState (omitFront (omitFront (takeFront (omitFront start))))=true := splitChecked _ testNYNNY testNYNNN

private theorem testNYN : validState (omitFront (takeFront (omitFront start)))=true := splitChecked _ testNYNY testNYNN

private theorem testNY : validState (takeFront (omitFront start))=true := splitChecked _ testNYY testNYN

private theorem testNNYYYY : validState (takeFront (takeFront (takeFront (takeFront (omitFront (omitFront start))))))=true := by decide +kernel

private theorem testNNYYYN : validState (omitFront (takeFront (takeFront (takeFront (omitFront (omitFront start))))))=true := by decide +kernel

private theorem testNNYYY : validState (takeFront (takeFront (takeFront (omitFront (omitFront start)))))=true := splitChecked _ testNNYYYY testNNYYYN

private theorem testNNYYNY : validState (takeFront (omitFront (takeFront (takeFront (omitFront (omitFront start))))))=true := by decide +kernel

private theorem testNNYYNN : validState (omitFront (omitFront (takeFront (takeFront (omitFront (omitFront start))))))=true := by decide +kernel

private theorem testNNYYN : validState (omitFront (takeFront (takeFront (omitFront (omitFront start)))))=true := splitChecked _ testNNYYNY testNNYYNN

private theorem testNNYY : validState (takeFront (takeFront (omitFront (omitFront start))))=true := splitChecked _ testNNYYY testNNYYN

private theorem testNNYNYY : validState (takeFront (takeFront (omitFront (takeFront (omitFront (omitFront start))))))=true := by decide +kernel

private theorem testNNYNYN : validState (omitFront (takeFront (omitFront (takeFront (omitFront (omitFront start))))))=true := by decide +kernel

private theorem testNNYNY : validState (takeFront (omitFront (takeFront (omitFront (omitFront start)))))=true := splitChecked _ testNNYNYY testNNYNYN

private theorem testNNYNNY : validState (takeFront (omitFront (omitFront (takeFront (omitFront (omitFront start))))))=true := by decide +kernel

private theorem testNNYNNN : validState (omitFront (omitFront (omitFront (takeFront (omitFront (omitFront start))))))=true := by decide +kernel

private theorem testNNYNN : validState (omitFront (omitFront (takeFront (omitFront (omitFront start)))))=true := splitChecked _ testNNYNNY testNNYNNN

private theorem testNNYN : validState (omitFront (takeFront (omitFront (omitFront start))))=true := splitChecked _ testNNYNY testNNYNN

private theorem testNNY : validState (takeFront (omitFront (omitFront start)))=true := splitChecked _ testNNYY testNNYN

private theorem testNNNYYY : validState (takeFront (takeFront (takeFront (omitFront (omitFront (omitFront start))))))=true := by decide +kernel

private theorem testNNNYYN : validState (omitFront (takeFront (takeFront (omitFront (omitFront (omitFront start))))))=true := by decide +kernel

private theorem testNNNYY : validState (takeFront (takeFront (omitFront (omitFront (omitFront start)))))=true := splitChecked _ testNNNYYY testNNNYYN

private theorem testNNNYNY : validState (takeFront (omitFront (takeFront (omitFront (omitFront (omitFront start))))))=true := by decide +kernel

private theorem testNNNYNN : validState (omitFront (omitFront (takeFront (omitFront (omitFront (omitFront start))))))=true := by decide +kernel

private theorem testNNNYN : validState (omitFront (takeFront (omitFront (omitFront (omitFront start)))))=true := splitChecked _ testNNNYNY testNNNYNN

private theorem testNNNY : validState (takeFront (omitFront (omitFront (omitFront start))))=true := splitChecked _ testNNNYY testNNNYN

private theorem testNNNNYY : validState (takeFront (takeFront (omitFront (omitFront (omitFront (omitFront start))))))=true := by decide +kernel

private theorem testNNNNYN : validState (omitFront (takeFront (omitFront (omitFront (omitFront (omitFront start))))))=true := by decide +kernel

private theorem testNNNNY : validState (takeFront (omitFront (omitFront (omitFront (omitFront start)))))=true := splitChecked _ testNNNNYY testNNNNYN

private theorem testNNNNNY : validState (takeFront (omitFront (omitFront (omitFront (omitFront (omitFront start))))))=true := by decide +kernel

private theorem testNNNNNN : validState (omitFront (omitFront (omitFront (omitFront (omitFront (omitFront start))))))=true := by decide +kernel

private theorem testNNNNN : validState (omitFront (omitFront (omitFront (omitFront (omitFront start)))))=true := splitChecked _ testNNNNNY testNNNNNN

private theorem testNNNN : validState (omitFront (omitFront (omitFront (omitFront start))))=true := splitChecked _ testNNNNY testNNNNN

private theorem testNNN : validState (omitFront (omitFront (omitFront start)))=true := splitChecked _ testNNNY testNNNN

private theorem testNN : validState (omitFront (omitFront start))=true := splitChecked _ testNNY testNNN

private theorem testN : validState (omitFront start)=true := splitChecked _ testNY testNN

private theorem test : validState start=true := splitChecked _ testY testN

theorem allElevenFit : allFit 10=true := test

end PolyominoSearch

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a395495.main) := by
  intro proposed
  have lower := (proposed 11 (by decide)).2
    (show 57 ∈ {k : ℕ | ∃ C : Finset OMA.S_oeis_a395495.Cell,
      OMA.S_oeis_a395495.Universal 11 C ∧ C.card=k} from
      ⟨PolyominoSearch.container,PolyominoSearch.universal_of_search
        PolyominoSearch.allElevenFit,PolyominoSearch.container_size⟩)
  norm_num at lower
