import OMAReductions.R_Erdos19_erdos_19_R2_H1_R2

/-!
# Matchings of the pairs left uncovered by three to five large blocks

Write `q = |D|` and give each block its own index. We look for `q` edge-disjoint matchings
of uncovered pairs, the `c`-th one avoiding the `c`-th block, such that every point `u` is met
by at least `q - ∑ (|a|-1)` of them (sum over the blocks through `u`). The uncovered pairs that
remain then have maximum degree at most `n-q-1`, so Vizing's theorem from the parent
reduction colours them with the other `n-q` indices (`finish`).

The matchings are built by induction on the number of points. A block with many points lying in no
other block gives one of them up; when it is restored it takes over at most two pairs of
other such points (`grow`). What is left are families with all blocks of size at most `q` and at most
`|b| + 2q` points. Up to the order of points and blocks these are finitely many words of
masks (`base`). For each, a greedy procedure builds matchings and tests every pair when it adds
it (`round`, `final`); `word_sound` proves that a successful run gives the matchings. The evaluation
is done by the kernel in small parts (`all_ok`).
-/

namespace EFLPack

/-! Computation. Sets are natural numbers; only operations that the kernel evaluates directly
on numerals are used, and recursion goes through the recursors. -/

/-- evaluate a number before passing it on -/
noncomputable def strict {β : Type} (n : ℕ) (k : ℕ → β) : β :=
  Nat.rec (k (nat_lit 0)) (fun m _ => k (Nat.succ m)) n

/-- evaluate a list of numbers before passing it on -/
noncomputable def strictL {β : Type} (l : List ℕ) : (List ℕ → β) → β :=
  List.rec (motive := fun _ => (List ℕ → β) → β) (fun k => k [])
    (fun a _ ih k => strict a fun a => ih fun l => k (a::l)) l

/-- bit `n` of `m` -/
def tb (m n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m n) (nat_lit 1)) (nat_lit 1)

/-- add the bit `n` -/
def sb (m n : ℕ) : ℕ := Nat.lor m (Nat.shiftLeft (nat_lit 1) n)

/-- the bits `c` of a mask, moved to the places `16*c` -/
def spread (s : ℕ) : ℕ :=
  Nat.lor (Nat.land s (nat_lit 1)) (Nat.lor (Nat.shiftLeft (Nat.land s (nat_lit 2)) (nat_lit 15)) (Nat.lor (Nat.shiftLeft (Nat.land s (nat_lit 4)) (nat_lit 30))
    (Nat.lor (Nat.shiftLeft (Nat.land s (nat_lit 8)) (nat_lit 45)) (Nat.shiftLeft (Nat.land s (nat_lit 16)) (nat_lit 60)))))

/-- all pairs (block, position of a point in it) -/
noncomputable def inc0 (W : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => (nat_lit 0))
    (fun s _ ih x => Nat.lor (Nat.shiftLeft (spread s) x) (ih (Nat.succ x))) W

/-- the points of the block `c`, if `c` belongs to `s` -/
def rowc (u s c : ℕ) : ℕ := cond (tb s c) (Nat.land (Nat.shiftRight u (Nat.mul (nat_lit 16) c)) (nat_lit 65535)) (nat_lit 0)

def row (u s : ℕ) : ℕ :=
  Nat.lor (rowc u s (nat_lit 0)) (Nat.lor (rowc u s (nat_lit 1)) (Nat.lor (rowc u s (nat_lit 2)) (Nat.lor (rowc u s (nat_lit 3)) (rowc u s (nat_lit 4)))))

/-- all covered pairs of positions -/
noncomputable def pair0 (u : ℕ) (W : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => (nat_lit 0))
    (fun s _ ih x => Nat.lor (Nat.shiftLeft (row u s) (Nat.mul (nat_lit 16) x)) (ih (Nat.succ x))) W

/-- first `y` of the list whose position is not in `F` -/
noncomputable def pick (F : ℕ) (kn : Bool) (ks : ℕ → Bool) (l : List ℕ) : Bool :=
  List.rec kn (fun p _ ih => strict (Nat.land p (nat_lit 15)) fun y => cond (tb F y) ih (ks y)) l

/-- as `pick`, but prefer the second candidate -/
noncomputable def pick2 (F : ℕ) (kn : Bool) (ks : ℕ → Bool) (l : List ℕ) : Bool :=
  List.rec kn (fun p t ih => strict (Nat.land p (nat_lit 15)) fun y => cond (tb F y) ih (pick F (ks y) ks t)) l

/-- one matching, greedily; every pair is checked when it is added -/
noncomputable def round (n c : ℕ) (rot : Bool) (k : ℕ → ℕ → Bool) (l : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) k
    (fun p t ih u H => cond (Nat.ble (nat_lit 16) p) (strict (Nat.land p (nat_lit 15)) fun x => strict (Nat.add (Nat.mul (nat_lit 16) c) x) fun cx =>
      cond (tb u cx) (ih u H)
        (strict (sb u cx) fun u1 =>
         strict (Nat.lor (Nat.shiftRight H (Nat.mul (nat_lit 16) x)) (Nat.shiftRight u1 (Nat.mul (nat_lit 16) c))) fun F =>
         cond rot (pick2 F) (pick F) (ih u H)
          (fun y => and (and (Nat.blt x n) (Nat.blt y n))
            (strict (sb u1 (Nat.add (Nat.mul (nat_lit 16) c) y)) fun u2 =>
             strict (sb (sb H (Nat.add (Nat.mul (nat_lit 16) x) y)) (Nat.add (Nat.mul (nat_lit 16) y) x)) fun H2 => ih u2 H2)) t)) (k u H)) l

/-- insertion into a decreasing list -/
noncomputable def ins (p : ℕ) (l : List ℕ) : List ℕ :=
  List.rec [p] (fun a t ih => cond (Nat.ble a p) (p::a::t) (a::ih)) l

/-- a point is `need*16+position`; `m` lists the pairs (colour, point) met so far -/
noncomputable def resort (m : ℕ) (c : ℕ) (l : List ℕ) : List ℕ :=
  List.rec [] (fun p _ ih => ins (cond (and (Nat.ble (nat_lit 16) p) (tb m (Nat.add (Nat.mul (nat_lit 16) c) (Nat.land p (nat_lit 15))))) (Nat.sub p (nat_lit 16)) p) ih) l

noncomputable def rounds (n u0 : ℕ) (k : ℕ → Bool) (rot : Bool) (cs : List ℕ) : List ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → Bool) (fun _ u _ => k u)
    (fun c _ ih P u H => round n c (and rot (Nat.beq c (nat_lit 0))) (fun u H =>
      strictL (resort (Nat.xor u u0) c P) fun P => ih P u H) P u H) cs

/-- sum over the bits `i` of `s` of `a_i-2` -/
noncomputable def wt2 (s : ℕ) (a : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => (nat_lit 0))
    (fun b _ ih i => Nat.add (cond (tb s i) (Nat.sub b (nat_lit 2)) (nat_lit 0)) (ih (Nat.succ i))) a

/-- number of colours at the position `x` -/
def bits (s x : ℕ) : ℕ := Nat.mod (Nat.land (Nat.shiftRight s x) (nat_lit 18447025552981295105)) (nat_lit 65535)

/-- needs including the blocks -/
noncomputable def needs (q : ℕ) (a W : List ℕ) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun s _ ih x => Nat.add (Nat.mul (Nat.sub q (wt2 s a (nat_lit 0))) (nat_lit 16)) x :: ih (Nat.succ x)) W

noncomputable def start (u0 : ℕ) (l : List ℕ) : List ℕ :=
  List.rec [] (fun p _ ih => ins (Nat.sub p (Nat.mul (nat_lit 16) (Nat.min (Nat.div p (nat_lit 16)) (bits u0 (Nat.land p (nat_lit 15)))))) ih) l

noncomputable def final (l : List ℕ) (u : ℕ) : Bool :=
  List.rec true (fun p _ ih => and (Nat.ble (Nat.div p (nat_lit 16)) (bits u (Nat.land p (nat_lit 15)))) ih) l

noncomputable def allR (P : ℕ → Bool) (l : List ℕ) : Bool := List.rec true (fun a _ ih => and (P a) ih) l
noncomputable def allRR (P : List ℕ → Bool) (l : List (List ℕ)) : Bool := List.rec true (fun a _ ih => and (P a) ih) l

noncomputable def word (cs : List ℕ) (q : ℕ) (a : List ℕ) (u0 H0 : ℕ) (W : List ℕ) : Bool :=
  strictL (needs q a W (nat_lit 0)) fun N => strictL (start u0 N) fun P => strict W.length fun n =>
  and (Nat.ble n (nat_lit 16)) (or (rounds n u0 (final N) false cs P u0 H0) (rounds n u0 (final N) true cs P u0 H0))

noncomputable def szR (i : ℕ) (W : List ℕ) : ℕ := List.rec (nat_lit 0) (fun s _ ih => Nat.add (Nat.land (Nat.shiftRight s i) (nat_lit 1)) ih) W

noncomputable def singlesR (a : List ℕ) : List ℕ → ℕ → List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ → List ℕ → List ℕ) (fun _ _ z => z)
    (fun b _ ih c s z => List.rec z (fun c0 c _ => List.replicate (Nat.sub b c0) s ++ ih c (Nat.mul (nat_lit 2) s) z) c) a

/-- pruning: the pairs (size, number of shared points) do not increase in lexicographic order, and no block has
more private points than necessary -/
noncomputable def okR (q : ℕ) (a : List ℕ) : List ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => true)
    (fun b _ ih c prev => List.rec true (fun c0 c _ => strict (Nat.add (Nat.mul (nat_lit 16) b) c0) fun key =>
      and (Nat.ble key prev) (and (Nat.ble c0 b) (and (or (Nat.ble b (nat_lit 3)) (Nat.ble (Nat.add b b) (Nat.add (Nat.succ q) c0))) (ih c key)))) c) a

noncomputable def leaf (cs : List ℕ) (q : ℕ) (vecs : List (List ℕ)) (acc : List ℕ) : Bool :=
  strictL (cs.map (fun i => szR i acc)) fun c => allRR (fun a =>
    cond (okR q a c (nat_lit 100))
      (strictL (acc.reverse ++ singlesR a c (nat_lit 1) []) fun W => strict (inc0 W (nat_lit 0)) fun u0 => strict (pair0 u0 W (nat_lit 0)) fun H0 =>
        allR (fun f => word cs q a u0 H0 (W ++ List.replicate f (nat_lit 0)))
          (List.range (Nat.sub (Nat.add (a.headD (nat_lit 0)) (Nat.succ (Nat.add q q))) W.length)))
      true) vecs

/-- two masks share at most one block -/
noncomputable def compat (s t : ℕ) : Bool := strict (Nat.land s t) fun x => Nat.beq (Nat.land x (Nat.pred x)) (nat_lit 0)

noncomputable def go (L : List ℕ → Bool) (l : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) L
    (fun s _ ih acc => and (ih acc) (cond (allR (compat s) acc) (ih (s::acc)) true)) l

/-- block numbers -/
def csl : ℕ → List ℕ
  | 3 => [0,1,2]
  | 4 => [0,1,2,3]
  | _ => [0,1,2,3,4]

/-- masks of the points on at least two blocks -/
def masks : ℕ → List ℕ
  | 3 => [3,5,6,7]
  | 4 => [3,5,6,7,9,10,11,12,13,14,15]
  | _ => [3,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]

/-- block sizes, in decreasing order -/
def vecs : ℕ → List (List ℕ)
  | 3 => [[3,3,3]]
  | 4 => [[4,4,4,4],[4,4,4,3],[4,4,3,3],[4,3,3,3],[3,3,3,3]]
  | _ => [[5,5,5,5,5],[5,5,5,5,4],[5,5,5,5,3],[5,5,5,4,4],[5,5,5,4,3],[5,5,5,3,3],[5,5,4,4,4],[5,5,4,4,3],
     [5,5,4,3,3],[5,5,3,3,3],[5,4,4,4,4],[5,4,4,4,3],[5,4,4,3,3],[5,4,3,3,3],[5,3,3,3,3],[4,4,4,4,4],[4,4,4,4,3],
     [4,4,4,3,3],[4,4,3,3,3],[4,3,3,3,3],[3,3,3,3,3]]

/-- every choice of present masks passes -/
noncomputable def all (q : ℕ) : Bool := go (leaf (csl q) q (vecs q)) (masks q) []

/-! Readable versions for the proofs. -/

def sz (W : List ℕ) (i : ℕ) : ℕ := W.countP (fun s => s.testBit i)

/-- sum over the bits `i` of `s` below the third argument of `a_i-1`, where `a` lists the block sizes -/
def wt (a : List ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => wt a s i + cond (s.testBit i) (a.getD i 0 - 1) 0

def singles (a c : List ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => singles a c i ++ List.replicate (a.getD i 0 - c.getD i 0) (2^i)

end EFLPack

namespace EFLPack
open Finset
open scoped Classical

/-- edge-disjoint matchings of uncovered pairs inside `V` -/
structure Pre {α : Type*} {q : ℕ} (A : Fin q → Finset α) (V : Finset α) (N : Fin q → α → α → Prop) : Prop where
  mem : ∀ c u v, N c u v → u ∈ V
  symm : ∀ c u v, N c u v → N c v u
  avoid : ∀ c u v, N c u v → u ∉ A c
  ne : ∀ c u v, N c u v → u ≠ v
  free : ∀ c u v, N c u v → ∀ d, u ∈ A d → v ∉ A d
  func : ∀ c u v w, N c u v → N c u w → v = w
  disj : ∀ c d u v, N c u v → N d u v → c = d

def Cov {α : Type*} {q : ℕ} (A : Fin q → Finset α) (V : Finset α) (N : Fin q → α → α → Prop) : Prop :=
  ∀ u ∈ V, q ≤ (univ.filter (fun c => ∃ v, N c u v)).card +
    ∑ c ∈ univ.filter (fun c => u ∈ A c), ((A c).card - 1)

end EFLPack

namespace EFLPack
open Finset
open scoped Classical

/-- `q` edge-disjoint matchings of uncovered pairs, the `c`-th one avoiding the block `A c`,
which leave few pairs at every point. -/
structure Good {n q : ℕ} (A : Fin q → Finset (Fin n)) (N : Fin q → Fin n → Fin n → Prop) : Prop where
  symm : ∀ c u v, N c u v → N c v u
  avoid : ∀ c u v, N c u v → u ∉ A c
  ne : ∀ c u v, N c u v → u ≠ v
  free : ∀ c u v, N c u v → ∀ d, u ∈ A d → v ∉ A d
  func : ∀ c u v w, N c u v → N c u w → v = w
  disj : ∀ c d u v, N c u v → N d u v → c = d
  cov : ∀ u, q ≤ (univ.filter (fun c => ∃ v, N c u v)).card +
    ∑ c ∈ univ.filter (fun c => u ∈ A c), ((A c).card - 1)

noncomputable def residual {n q : ℕ} (A : Fin q → Finset (Fin n)) (N : Fin q → Fin n → Fin n → Prop) :
    Finset (Finset (Fin n)) :=
  (powersetCard 2 univ).filter (fun p => (∀ c, ¬ p ⊆ A c) ∧ ∀ c u v, p = {u,v} → ¬ N c u v)

theorem residual_degree {n q : ℕ} (A : Fin q → Finset (Fin n)) (N : Fin q → Fin n → Fin n → Prop)
    (hl : ∀ c d, c ≠ d → (A c ∩ A d).card ≤ 1) (g : Good A N) (u : Fin n) :
    ((residual A N).filter (fun e => u ∈ e)).card + q + 1 ≤ n := by
  let X1 := univ.filter (fun v => v ≠ u ∧ ({u,v} : Finset (Fin n)) ∈ residual A N)
  let X2 := univ.filter (fun v => ∃ c, N c u v)
  let X3 := (univ.filter (fun c => u ∈ A c)).biUnion (fun c => (A c).erase u)
  have h1 : ((residual A N).filter (fun e => u ∈ e)).card ≤ X1.card := by
    refine le_trans (card_le_card ?_) (card_image_le (s := X1) (f := fun v => ({u,v} : Finset (Fin n))))
    intro e he
    obtain ⟨he,hu⟩ := mem_filter.mp he
    have h2 := (mem_powersetCard.mp (mem_filter.mp he).1).2
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h2
    rcases mem_insert.mp hu with rfl | hy
    · exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hxy.symm, he⟩, rfl⟩
    · obtain rfl := mem_singleton.mp hy
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hxy, by rwa [pair_comm]⟩, pair_comm ..⟩
  have h2 : (univ.filter (fun c => ∃ v, N c u v)).card ≤ X2.card := by
    have ch : ∀ c : Fin q, ∃ v, (∃ v, N c u v) → N c u v := by
      intro c
      by_cases h : ∃ v, N c u v
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨u, fun h' => (h h').elim⟩
    choose f hf using ch
    apply card_le_card_of_injOn f
    · intro c hc
      exact mem_filter.mpr ⟨mem_univ _, c, hf c (mem_filter.mp hc).2⟩
    · intro c hc d hd e
      have a := hf c (mem_filter.mp hc).2
      have b := hf d (mem_filter.mp hd).2
      rw [e] at a
      exact g.disj c d u _ a b
  have h3 : ∑ c ∈ univ.filter (fun c => u ∈ A c), ((A c).card - 1) = X3.card := by
    rw [card_biUnion]
    · refine sum_congr rfl fun c hc => ?_
      rw [card_erase_of_mem (mem_filter.mp hc).2]
    · intro c hc d hd hne
      change Disjoint ((A c).erase u) ((A d).erase u)
      rw [disjoint_left]
      intro w hw hw'
      obtain ⟨hwu,hwc⟩ := mem_erase.mp hw
      have := card_le_one.mp (hl c d hne) w (mem_inter.mpr ⟨hwc,(mem_erase.mp hw').2⟩) u
        (mem_inter.mpr ⟨(mem_filter.mp hc).2,(mem_filter.mp hd).2⟩)
      exact hwu this
  have d12 : Disjoint X1 X2 := by
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨c,hc⟩ := (mem_filter.mp hv').2
    exact (mem_filter.mp (mem_filter.mp hv).2.2).2.2 c u v rfl hc
  have d3 : Disjoint (X1 ∪ X2) X3 := by
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨d,hd,hvd⟩ := mem_biUnion.mp hv'
    have hud := (mem_filter.mp hd).2
    have hvd := (mem_erase.mp hvd).2
    rcases mem_union.mp hv with hv | hv
    · apply (mem_filter.mp (mem_filter.mp hv).2.2).2.1 d
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hud
      · rw [mem_singleton.mp hx]; exact hvd
    · obtain ⟨c,hc⟩ := (mem_filter.mp hv).2
      exact g.free c u v hc d hud hvd
  have sub : (X1 ∪ X2) ∪ X3 ⊆ univ.erase u := by
    intro v hv
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rcases mem_union.mp hv with hv | hv
    · rcases mem_union.mp hv with hv | hv
      · exact (mem_filter.mp hv).2.1
      · obtain ⟨c,hc⟩ := (mem_filter.mp hv).2
        exact (g.ne c u v hc).symm
    · obtain ⟨d,hd,hvd⟩ := mem_biUnion.mp hv
      exact (mem_erase.mp hvd).1
  have hc := card_le_card sub
  rw [card_union_of_disjoint d3, card_union_of_disjoint d12, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin] at hc
  have := g.cov u
  have := u.isLt
  omega

theorem finish {n q : ℕ} (D : Finset (Finset (Fin n))) (A : Fin q → Finset (Fin n))
    (hD : ∀ a, a ∈ D ↔ ∃ c, A c = a) (hne : ∃ c, (A c).Nonempty)
    (hl : ∀ c d, c ≠ d → (A c ∩ A d).card ≤ 1) (N) (g : Good A N) :
    ∃ (r : D → Fin n) (M : Fin n → Finset (Finset (Fin n))),
      (∀ a c : D, a ≠ c → r a = r c → Disjoint a.val c.val) ∧
      (∀ i, ∀ p ∈ M i, ∀ q ∈ M i, p ≠ q → Disjoint p q) ∧
      (∀ a : D, ∀ p ∈ M (r a), Disjoint a.val p) ∧
      (∀ p : Finset (Fin n), p.card = 2 → (∀ a ∈ D, ¬ p ⊆ a) → ∃ i, p ∈ M i) := by
  have hdeg := residual_degree A N hl g
  obtain ⟨c0,u0,_⟩ := hne
  have hqn : q + 1 ≤ n := by have := hdeg u0; omega
  have hv := OptMCVC.VizingCore.vizing_theorem (k := n - q) (G := residual A N)
    (fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2) (by
      intro v
      have h := hdeg v
      have h' : ((residual A N).filter (fun e => v ∈ e)).card + 1 ≤ n - q := by omega
      refine le_trans (Nat.add_le_add_right (card_le_card fun e he => ?_) 1) h'
      have he' := mem_filter.mp he
      exact mem_filter.mpr he')
  obtain ⟨col,hp,hcol⟩ := hv
  have hp2 : ∀ e f c, col e = some c → col f = some c → e ≠ f → Disjoint e f := hp.2
  have hcol' : ∀ e ∈ residual A N, (col e).isSome := by
    intro e he
    rw [← hcol] at he
    exact (mem_filter.mp he).2
  have hA : ∀ a : D, ∃ c, A c = a.val := fun a => (hD a.val).mp a.property
  choose idx hidx using hA
  let M : Fin n → Finset (Finset (Fin n)) := fun i =>
    if h : i.val < q then univ.filter (fun p => ∃ u v, p = {u,v} ∧ N ⟨i.val,h⟩ u v)
    else univ.filter (fun p => col p = some ⟨i.val - q, by omega⟩)
  refine ⟨fun a => ⟨(idx a).val, by have := (idx a).isLt; omega⟩, M, ?_, ?_, ?_, ?_⟩
  · intro a c hac e
    exfalso
    apply hac
    have e : (idx a).val = (idx c).val := by simpa using congrArg Fin.val e
    apply Subtype.ext
    rw [← hidx a, ← hidx c, Fin.ext e]
  · intro i p hp p' hp' hne
    by_cases h : i.val < q
    · simp only [M, dif_pos h, mem_filter, mem_univ, true_and] at hp hp'
      obtain ⟨u,v,rfl,huv⟩ := hp
      obtain ⟨x,y,rfl,hxy⟩ := hp'
      rw [disjoint_left]
      intro w hw hw'
      apply hne
      rcases mem_insert.mp hw with rfl | hw
      · rcases mem_insert.mp hw' with rfl | hw'
        · rw [g.func _ _ _ _ huv hxy]
        · obtain rfl := mem_singleton.mp hw'
          rw [g.func _ _ _ _ huv (g.symm _ _ _ hxy), pair_comm]
      · obtain rfl := mem_singleton.mp hw
        rcases mem_insert.mp hw' with rfl | hw'
        · rw [g.func _ _ _ _ (g.symm _ _ _ huv) hxy, pair_comm]
        · obtain rfl := mem_singleton.mp hw'
          rw [g.func _ _ _ _ (g.symm _ _ _ huv) (g.symm _ _ _ hxy)]
    · simp only [M, dif_neg h, mem_filter, mem_univ, true_and] at hp hp'
      exact hp2 _ _ _ hp hp' hne
  · intro a p hp
    have hlt := (idx a).isLt
    simp only [M, dif_pos hlt, mem_filter, mem_univ, true_and] at hp
    obtain ⟨u,v,rfl,huv⟩ := hp
    rw [← hidx a, disjoint_left]
    intro w hw hw'
    rcases mem_insert.mp hw' with rfl | hw'
    · exact g.avoid _ _ _ huv hw
    · obtain rfl := mem_singleton.mp hw'
      exact g.avoid _ _ _ (g.symm _ _ _ huv) hw
  · intro p h2 hun
    by_cases h : ∃ c u v, p = {u,v} ∧ N c u v
    · obtain ⟨c,u,v,hp,huv⟩ := h
      have hlt := c.isLt
      refine ⟨⟨c.val, by omega⟩, ?_⟩
      simp only [M, dif_pos hlt, mem_filter, mem_univ, true_and]
      exact ⟨u,v,hp,huv⟩
    · have hr : p ∈ residual A N := by
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, h2⟩, ?_, ?_⟩
        · intro c
          exact hun _ ((hD _).mpr ⟨c,rfl⟩)
        · intro c u v e huv
          exact h ⟨c,u,v,e,huv⟩
      obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp (hcol' p hr)
      have := j.isLt
      refine ⟨⟨q + j.val, by omega⟩, ?_⟩
      have hn : ¬ (q + j.val < q) := by omega
      simp only [M, dif_neg hn, mem_filter, mem_univ, true_and]
      rw [hj]
      congr 1
      apply Fin.ext
      simp

end EFLPack

namespace EFLPack
open Finset
open scoped Classical

theorem countP_range (q : ℕ) (p : ℕ → Bool) :
    (List.range q).countP p = ((Finset.range q).filter (fun i => p i = true)).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  simp

theorem strict_eq {β : Type} (n : ℕ) (k : ℕ → β) : strict n k = k n := by
  cases n <;> rfl

theorem strictL_eq {β : Type} (l : List ℕ) : ∀ k : List ℕ → β, strictL l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons a l ih =>
    intro k
    change strict a (fun a => strictL l fun l => k (a::l)) = _
    rw [strict_eq, ih]

theorem tb_eq (m n : ℕ) : tb m n = m.testBit n := by
  rw [Bool.eq_iff_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← Nat.shiftRight_eq_div_pow,
    ← Nat.and_one_is_mod]
  exact iff_of_eq Nat.beq_eq

theorem sb_testBit (m n k : ℕ) : (sb m n).testBit k = true ↔ m.testBit k = true ∨ n = k := by
  change (m ||| (1 <<< n)).testBit k = true ↔ _
  simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- sequences of admissible pairs leading to a set with property `fin` -/
inductive Run (q n : ℕ) (fin : ℕ → Prop) : ℕ → ℕ → Prop
  | done (u H : ℕ) : fin u → Run q n fin u H
  | step (c x y u H : ℕ) : c < q → x < n → y < n → x < 16 → y < 16 → u.testBit (16*c+x) = false →
      (sb u (16*c+x)).testBit (16*c+y) = false → H.testBit (16*x+y) = false →
      Run q n fin (sb (sb u (16*c+x)) (16*c+y)) (sb (sb H (16*x+y)) (16*y+x)) → Run q n fin u H

theorem and15 (p : ℕ) : Nat.land p 15 < 16 := lt_of_le_of_lt (Nat.and_le_right (n := p) (m := 15)) (by norm_num)

theorem pick_sound (F : ℕ) (kn : Bool) (ks : ℕ → Bool) (l : List ℕ) (h : pick F kn ks l = true) :
    kn = true ∨ ∃ y < 16, F.testBit y = false ∧ ks y = true := by
  induction l with
  | nil => exact Or.inl h
  | cons p l ih =>
    change strict (Nat.land p 15) (fun y => cond (tb F y) (pick F kn ks l) (ks y)) = true at h
    rw [strict_eq, tb_eq] at h
    cases hb : F.testBit (Nat.land p 15) with
    | true => rw [hb] at h; exact ih h
    | false => rw [hb] at h; exact Or.inr ⟨_, and15 p, hb, h⟩

theorem pick2_sound (F : ℕ) (kn : Bool) (ks : ℕ → Bool) (l : List ℕ) (h : pick2 F kn ks l = true) :
    kn = true ∨ ∃ y < 16, F.testBit y = false ∧ ks y = true := by
  induction l with
  | nil => exact Or.inl h
  | cons p l ih =>
    change strict (Nat.land p 15) (fun y => cond (tb F y) (pick2 F kn ks l) (pick F (ks y) ks l)) = true at h
    rw [strict_eq, tb_eq] at h
    cases hb : F.testBit (Nat.land p 15) with
    | true => rw [hb] at h; exact ih h
    | false =>
      rw [hb] at h
      rcases pick_sound _ _ _ _ h with h | h
      · exact Or.inr ⟨_, and15 p, hb, h⟩
      · exact Or.inr h

theorem round_sound (q n c : ℕ) (hc : c < q) (fin : ℕ → Prop) (rot : Bool) (k : ℕ → ℕ → Bool)
    (hk : ∀ u H, k u H = true → Run q n fin u H) (l : List ℕ) :
    ∀ u H, round n c rot k l u H = true → Run q n fin u H := by
  induction l with
  | nil => exact hk
  | cons p l ih =>
    intro u H h
    change cond (Nat.ble 16 p) (strict (Nat.land p 15) fun x => strict (16*c+x) fun cx =>
      cond (tb u cx) (round n c rot k l u H)
        (strict (sb u cx) fun u1 =>
         strict ((H >>> (16*x)) ||| (u1 >>> (16*c))) fun F =>
         cond rot (pick2 F) (pick F) (round n c rot k l u H)
          (fun y => and (and (Nat.blt x n) (Nat.blt y n))
            (strict (sb u1 (16*c+y)) fun u2 =>
             strict (sb (sb H (16*x+y)) (16*y+x)) fun H2 => round n c rot k l u2 H2)) l)) (k u H) = true at h
    cases hle : Nat.ble 16 p with
    | false => rw [hle] at h; exact hk _ _ h
    | true =>
      rw [hle] at h
      simp only [cond_true, strict_eq, tb_eq] at h
      cases hb : u.testBit (16*c + Nat.land p 15) with
      | true => rw [hb] at h; exact ih _ _ h
      | false =>
        rw [hb] at h
        have key : round n c rot k l u H = true ∨ ∃ y < 16,
            ((H >>> (16*(Nat.land p 15))) ||| ((sb u (16*c+Nat.land p 15)) >>> (16*c))).testBit y = false ∧
            (and (and (Nat.blt (Nat.land p 15) n) (Nat.blt y n))
              (round n c rot k l (sb (sb u (16*c+Nat.land p 15)) (16*c+y))
                (sb (sb H (16*(Nat.land p 15)+y)) (16*y+Nat.land p 15)))) = true := by
          cases rot with
          | true => exact pick2_sound _ _ _ _ h
          | false => exact pick_sound _ _ _ _ h
        rcases key with h | ⟨y,hy,hF,h⟩
        · exact ih _ _ h
        · rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_shiftRight, Nat.testBit_shiftRight] at hF
          simp only [Bool.and_eq_true, Nat.blt_eq] at h
          exact Run.step c _ y u H hc h.1.1 h.1.2 (and15 p) hy hb hF.2 hF.1 (ih _ _ h.2)

theorem rounds_sound (q n u0 : ℕ) (k : ℕ → Bool) (rot : Bool) (cs : List ℕ) (hcs : ∀ c ∈ cs, c < q) :
    ∀ P u H, rounds n u0 k rot cs P u H = true → Run q n (fun u => k u = true) u H := by
  induction cs with
  | nil => intro P u H h; exact Run.done u H h
  | cons c cs ih =>
    intro P u H h
    refine round_sound q n c (hcs c (by simp)) _ _ _ ?_ P u H h
    intro u H h
    rw [strictL_eq] at h
    exact ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) _ u H h

/-- a pair with its colour; `x` is met by it in colour `c` -/
def Hit (e : ℕ × ℕ × ℕ) (c x : ℕ) : Prop := e.1 = c ∧ (e.2.1 = x ∨ e.2.2 = x)
def Same (e : ℕ × ℕ × ℕ) (x y : ℕ) : Prop := (e.2.1 = x ∧ e.2.2 = y) ∨ (e.2.1 = y ∧ e.2.2 = x)

theorem run_sound (q n : ℕ) (fin : ℕ → Prop) (u H : ℕ) (h : Run q n fin u H) :
    ∃ E : List (ℕ × ℕ × ℕ),
      (∀ e ∈ E, e.1 < q ∧ e.2.1 < n ∧ e.2.2 < n ∧ e.2.1 < 16 ∧ e.2.2 < 16 ∧ e.2.1 ≠ e.2.2 ∧
        H.testBit (16*e.2.1+e.2.2) = false) ∧
      (∀ e ∈ E, ∀ c x, Hit e c x → u.testBit (16*c+x) = false) ∧
      E.Pairwise (fun e e' => (∀ c x, Hit e c x → ¬ Hit e' c x) ∧ ¬ Same e e'.2.1 e'.2.2) ∧
      ∃ u', fin u' ∧ ∀ c x, x < 16 → u'.testBit (16*c+x) = true →
        u.testBit (16*c+x) = true ∨ ∃ e ∈ E, Hit e c x := by
  induction h with
  | done u H h => exact ⟨[], by simp, by simp, List.Pairwise.nil, u, h, fun c x _ h => Or.inl h⟩
  | step c x y u H hc hx hy hx' hy' h1 h2 h3 _ ih =>
    obtain ⟨E,i1,i2,i3,u',i4,i5⟩ := ih
    have hxy : x ≠ y := by
      rintro rfl
      rw [← Bool.not_eq_true, sb_testBit] at h2
      exact h2 (Or.inr rfl)
    have h2' : u.testBit (16*c+y) = false := by
      rw [← Bool.not_eq_true, sb_testBit] at h2
      push Not at h2
      simpa using h2.1
    have old : ∀ e ∈ E, ∀ d z, Hit e d z → u.testBit (16*d+z) = false ∧ ¬ (16*c+x = 16*d+z) ∧ ¬ (16*c+y = 16*d+z) := by
      intro e he d z hh
      have := i2 e he d z hh
      rw [← Bool.not_eq_true, sb_testBit, sb_testBit] at this
      push Not at this
      exact ⟨by simpa using this.1.1, this.1.2, this.2⟩
    refine ⟨(c,x,y)::E, ?_, ?_, ?_, u', i4, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hc,hx,hy,hx',hy',hxy,h3⟩
      · obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := i1 e he
        refine ⟨a1,a2,a3,a4,a5,a6,?_⟩
        rw [← Bool.not_eq_true, sb_testBit, sb_testBit] at a7
        push Not at a7
        simpa using a7.1.1
    · intro e he d z hh
      rcases List.mem_cons.mp he with rfl | he
      · obtain ⟨h,h' | h'⟩ := hh
        · simp only at h h'; subst h h'; exact h1
        · simp only at h h'; subst h h'; exact h2'
      · exact (old e he d z hh).1
    · refine List.pairwise_cons.mpr ⟨?_, i3⟩
      intro e he
      constructor
      · intro d z hh hh'
        have := old e he d z hh'
        obtain ⟨h,h' | h'⟩ := hh
        · simp only at h h'; subst h h'; exact this.2.1 rfl
        · simp only at h h'; subst h h'; exact this.2.2 rfl
      · obtain ⟨_,_,_,_,_,_,a7⟩ := i1 e he
        rw [← Bool.not_eq_true, sb_testBit, sb_testBit] at a7
        push Not at a7
        rintro (⟨h,h'⟩ | ⟨h,h'⟩)
        · simp only at h h'
          exact a7.1.2 (by rw [h,h'])
        · simp only at h h'
          exact a7.2 (by rw [h,h'])
    · intro d z hz hh
      rcases i5 d z hz hh with hh | ⟨e,he,hh⟩
      · rw [sb_testBit, sb_testBit] at hh
        rcases hh with (hh | hh) | hh
        · exact Or.inl hh
        · exact Or.inr ⟨_, List.mem_cons_self, by change c = d; omega, Or.inl (by change x = z; omega)⟩
        · exact Or.inr ⟨_, List.mem_cons_self, by change c = d; omega, Or.inr (by change y = z; omega)⟩
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hh⟩

theorem spread_small : ∀ s < 32, spread s < 2^80 ∧ ∀ j < 80, (spread s).testBit j = true ↔
    (j % 16 = 0 ∧ s.testBit (j/16) = true) := by
  decide +kernel

theorem spread_spec (s : ℕ) (hs : s < 32) (j : ℕ) : (spread s).testBit j = true ↔
    (j % 16 = 0 ∧ s.testBit (j/16) = true) := by
  by_cases hj : j < 80
  · exact (spread_small s hs).2 j hj
  · have h1 : (spread s).testBit j = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (spread_small s hs).1 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : s.testBit (j/16) = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (show s < 2^5 from hs) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [h1, h2]

theorem inc0_spec (W : List ℕ) (hW : ∀ s ∈ W, s < 32) : ∀ k c x, k + W.length ≤ 16 → x < 16 →
    ((inc0 W k).testBit (16*c+x) = true ↔ k ≤ x ∧ (W.getD (x-k) 0).testBit c = true) := by
  induction W with
  | nil =>
    intro k c x _ _
    change (0:ℕ).testBit _ = true ↔ _
    simp
  | cons s W ih =>
    intro k c x hk hx
    rw [List.length_cons] at hk
    change ((spread s <<< k) ||| inc0 W (k+1)).testBit (16*c+x) = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      spread_spec s (hW s (by simp)),
      ih (fun t ht => hW t (List.mem_cons_of_mem _ ht)) (k+1) c x (by omega) hx]
    by_cases hx' : x = k
    · subst hx'
      have e1 : 16*c+x-x = 16*c := by omega
      rw [e1]
      simp
    · constructor
      · rintro (⟨h1,h2,_⟩ | ⟨h1,h2⟩)
        · omega
        · refine ⟨by omega, ?_⟩
          have : x - k = (x-(k+1)) + 1 := by omega
          rw [this]; exact h2
      · rintro ⟨h1,h2⟩
        refine Or.inr ⟨by omega, ?_⟩
        have : x - k = (x-(k+1)) + 1 := by omega
        rw [this] at h2; exact h2

theorem rowc_spec (u s c y : ℕ) (hy : y < 16) (h1 : s.testBit c = true) (h2 : u.testBit (16*c+y) = true) :
    (rowc u s c).testBit y = true := by
  change (cond (tb s c) ((u >>> (16*c)) &&& 65535) 0).testBit y = true
  rw [tb_eq, h1]
  change ((u >>> (16*c)) &&& 65535).testBit y = true
  rw [Nat.testBit_and, Nat.testBit_shiftRight, h2, Bool.true_and]
  have h65 : ∀ y < 16, Nat.testBit 65535 y = true := by decide
  exact h65 y hy

theorem row_spec (u s c y : ℕ) (hc : c < 5) (hy : y < 16) (h1 : s.testBit c = true)
    (h2 : u.testBit (16*c+y) = true) : (row u s).testBit y = true := by
  have h := rowc_spec u s c y hy h1 h2
  change (rowc u s 0 ||| (rowc u s 1 ||| (rowc u s 2 ||| (rowc u s 3 ||| rowc u s 4)))).testBit y = true
  simp only [Nat.testBit_or, Bool.or_eq_true]
  interval_cases c <;> tauto

theorem pair0_spec (u : ℕ) (W : List ℕ) : ∀ k c x y, k ≤ x → c < 5 → y < 16 →
    (W.getD (x-k) 0).testBit c = true → u.testBit (16*c+y) = true → (pair0 u W k).testBit (16*x+y) = true := by
  induction W with
  | nil => intro k c x y _ _ _ h; simp at h
  | cons s W ih =>
    intro k c x y hk hc hy h1 h2
    change ((row u s <<< (16*k)) ||| pair0 u W (k+1)).testBit (16*x+y) = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases hx : x = k
    · subst hx
      left
      have e1 : 16*x+y-16*x = y := by omega
      rw [Nat.testBit_shiftLeft, e1]
      have : s.testBit c = true := by simpa using h1
      simp [row_spec u s c y hc hy this h2]
    · right
      have : x - k = (x-(k+1)) + 1 := by omega
      rw [this] at h1
      exact ih (k+1) c x y (by omega) hc hy h1 h2

theorem bits_le (s x : ℕ) : bits s x ≤ ((Finset.range 5).filter (fun c => s.testBit (16*c+x) = true)).card := by
  have e : bits s x = ((s >>> x) &&& (2^0 ||| (2^16 ||| (2^32 ||| (2^48 ||| 2^64))))) % 65535 := by
    have : (18447025552981295105:ℕ) = (2^0 ||| (2^16 ||| (2^32 ||| (2^48 ||| 2^64)))) := by decide
    rw [← this]; rfl
  have c : ((Finset.range 5).filter (fun c => s.testBit (16*c+x) = true)).card =
      ∑ c ∈ Finset.range 5, if (s >>> x).testBit (16*c) = true then 1 else 0 := by
    rw [card_filter]
    refine sum_congr rfl fun c _ => ?_
    rw [Nat.testBit_shiftRight, add_comm x]
  rw [c, e]
  simp only [Nat.and_or_distrib_left, Nat.and_two_pow, Finset.sum_range_succ, Finset.sum_range_zero]
  generalize s >>> x = v
  norm_num only
  cases v.testBit 0 <;> cases v.testBit 16 <;> cases v.testBit 32 <;> cases v.testBit 48 <;>
    cases v.testBit 64 <;> decide

theorem needs_mem (q : ℕ) (a W : List ℕ) : ∀ k x, x < W.length →
    (q - wt2 (W.getD x 0) a 0)*16 + (k+x) ∈ needs q a W k := by
  induction W with
  | nil => intro k x hx; simp at hx
  | cons s W ih =>
    intro k x hx
    change _ ∈ ((q - wt2 s a 0)*16 + k) :: needs q a W (k+1)
    cases x with
    | zero => simp
    | succ x =>
      have := ih (k+1) x (by simpa using hx)
      rw [show k + 1 + x = k + (x+1) by omega] at this
      exact List.mem_cons_of_mem _ this

theorem final_sound (l : List ℕ) (u : ℕ) (h : final l u = true) : ∀ p ∈ l, p/16 ≤ bits u (Nat.land p 15) := by
  induction l with
  | nil => intro p hp; simp at hp
  | cons a l ih =>
    change and (Nat.ble (a/16) (bits u (Nat.land a 15))) (final l u) = true at h
    rw [Bool.and_eq_true, Nat.ble_eq] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

/-- what a successful check provides -/
theorem word_sound (cs : List ℕ) (q : ℕ) (_hq : q ≤ 5) (hcs : ∀ c ∈ cs, c < q) (a W : List ℕ) (u0 H0 : ℕ)
    (hu : ∀ c x, x < 16 → (u0.testBit (16*c+x) = true ↔ (W.getD x 0).testBit c = true))
    (hH : ∀ c x y, c < 5 → x < 16 → y < 16 → (W.getD x 0).testBit c = true → (W.getD y 0).testBit c = true →
      H0.testBit (16*x+y) = true)
    (h : word cs q a u0 H0 W = true) : ∃ R : ℕ → ℕ → ℕ → Prop,
      (∀ c x y, R c x y → R c y x) ∧
      (∀ c x y, R c x y → c < q ∧ x < W.length ∧ x ≠ y ∧
        (∀ d < 5, (W.getD x 0).testBit d = true → (W.getD y 0).testBit d = false) ∧
        (W.getD x 0).testBit c = false) ∧
      (∀ c x y z, R c x y → R c x z → y = z) ∧
      (∀ c d x y, R c x y → R d x y → c = d) ∧
      ∀ x < W.length, ∃ C : Finset ℕ, (∀ c ∈ C, ∃ y, R c x y) ∧
        q ≤ C.card + ((Finset.range 5).filter (fun c => (W.getD x 0).testBit c = true)).card + wt2 (W.getD x 0) a 0 := by
  obtain ⟨hlen,hrun⟩ : W.length ≤ 16 ∧ Run q W.length (fun u => final (needs q a W 0) u = true) u0 H0 := by
    simp only [word, strict_eq, strictL_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
    refine ⟨h.1, ?_⟩
    rcases h.2 with h | h
    · exact rounds_sound _ _ _ _ _ _ hcs _ _ _ h
    · exact rounds_sound _ _ _ _ _ _ hcs _ _ _ h
  obtain ⟨E,g1,g2,g3,u,g4,g5⟩ := run_sound _ _ _ _ _ hrun
  have pw : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → (∀ c x, Hit e c x → ¬ Hit e' c x) ∧ ∀ x y, Same e x y → ¬ Same e' x y := by
    intro e he e' he' hne
    have : Std.Symm (fun e e' : ℕ × ℕ × ℕ => (∀ c x, Hit e c x → ¬ Hit e' c x) ∧ ¬ Same e e'.2.1 e'.2.2) :=
      ⟨fun p r hh => ⟨fun c x a b => hh.1 c x b a, fun hs => hh.2 (by
        rcases hs with ⟨h,h'⟩ | ⟨h,h'⟩
        · exact Or.inl ⟨h.symm,h'.symm⟩
        · exact Or.inr ⟨h'.symm,h.symm⟩)⟩⟩
    have := g3.forall he he' hne
    refine ⟨this.1, fun x y hs hs' => this.2 ?_⟩
    rcases hs with ⟨h,h'⟩ | ⟨h,h'⟩ <;> rcases hs' with ⟨k,k'⟩ | ⟨k,k'⟩
    · exact Or.inl ⟨h.trans k.symm, h'.trans k'.symm⟩
    · exact Or.inr ⟨h.trans k'.symm, h'.trans k.symm⟩
    · exact Or.inr ⟨h.trans k'.symm, h'.trans k.symm⟩
    · exact Or.inl ⟨h.trans k.symm, h'.trans k'.symm⟩
  have loc : ∀ e ∈ E, ∀ x y, Same e x y → x < W.length ∧ x < 16 ∧ x ≠ y ∧
      (∀ d < 5, (W.getD x 0).testBit d = true → (W.getD y 0).testBit d = false) := by
    intro e he x y hs
    obtain ⟨_,a2,a3,a4,a5,a6,a7⟩ := g1 e he
    have nb : ∀ d < 5, (W.getD e.2.1 0).testBit d = true → (W.getD e.2.2 0).testBit d = true → False := by
      intro d hd h1 h2
      rw [hH d _ _ hd a4 a5 h1 h2] at a7
      cases a7
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨a2,a4,a6,fun d hd h1 => ?_⟩
      rw [← Bool.not_eq_true]
      exact fun h2 => nb d hd h1 h2
    · refine ⟨a3,a5,a6.symm,fun d hd h1 => ?_⟩
      rw [← Bool.not_eq_true]
      exact fun h2 => nb d hd h2 h1
  have toHit : ∀ e x y, Same e x y → Hit e e.1 x := by
    rintro e x y (⟨h,_⟩ | ⟨_,h⟩)
    · exact ⟨rfl,Or.inl h⟩
    · exact ⟨rfl,Or.inr h⟩
  refine ⟨fun c x y => ∃ e ∈ E, e.1 = c ∧ Same e x y, ?_, ?_, ?_, ?_, ?_⟩
  · rintro c x y ⟨e,he,hc,hs⟩
    exact ⟨e,he,hc,hs.symm⟩
  · rintro c x y ⟨e,he,rfl,hs⟩
    obtain ⟨l1,l2,l3,l4⟩ := loc e he x y hs
    refine ⟨(g1 e he).1,l1,l3,l4,?_⟩
    have := g2 e he _ _ (toHit e x y hs)
    rw [← Bool.not_eq_true] at this ⊢
    exact fun h => this ((hu _ _ l2).mpr h)
  · rintro c x y z ⟨e,he,hc,hs⟩ ⟨e',he',hc',hs'⟩
    have : e = e' := by
      by_contra hne
      have h1 := toHit e x y hs
      have h2 := toHit e' x z hs'
      rw [hc] at h1
      rw [hc'] at h2
      exact (pw e he e' he' hne).1 c x h1 h2
    subst this
    have := (g1 e he).2.2.2.2.2.1
    rcases hs with h | h <;> rcases hs' with h' | h' <;> omega
  · rintro c d x y ⟨e,he,hc,hs⟩ ⟨e',he',hc',hs'⟩
    have : e = e' := by
      by_contra hne
      exact (pw e he e' he' hne).2 x y hs hs'
    subst this
    omega
  · intro x hx
    have hx16 : x < 16 := by omega
    have hn := final_sound _ u g4 _ (needs_mem q a W 0 x hx)
    have e2 : Nat.land ((q - wt2 (W.getD x 0) a 0)*16 + (0+x)) 15 = x := by
      have : Nat.land ((q - wt2 (W.getD x 0) a 0)*16 + (0+x)) 15 = ((q - wt2 (W.getD x 0) a 0)*16 + (0+x)) % 2^4 :=
        Nat.and_two_pow_sub_one_eq_mod _ 4
      rw [this]; omega
    rw [e2] at hn
    have hb := bits_le u x
    refine ⟨(Finset.range 5).filter (fun c => ∃ e ∈ E, Hit e c x), ?_, ?_⟩
    · intro c hc
      obtain ⟨e,he,h1,h2 | h2⟩ := (mem_filter.mp hc).2
      · exact ⟨e.2.2,e,he,h1,Or.inl ⟨h2,rfl⟩⟩
      · exact ⟨e.2.1,e,he,h1,Or.inr ⟨rfl,h2⟩⟩
    · have : ((Finset.range 5).filter (fun c => u.testBit (16*c+x) = true)).card ≤
          ((Finset.range 5).filter (fun c => ∃ e ∈ E, Hit e c x)).card +
          ((Finset.range 5).filter (fun c => (W.getD x 0).testBit c = true)).card := by
        refine le_trans (card_le_card ?_) (card_union_le ..)
        intro c hc
        obtain ⟨hc,h⟩ := mem_filter.mp hc
        rcases g5 c x hx16 h with h | h
        · exact mem_union_right _ (mem_filter.mpr ⟨hc,(hu c x hx16).mp h⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hc,h⟩)
      omega

theorem wt2_eq (s : ℕ) (a : List ℕ) : ∀ i, wt2 s a i = ∑ j ∈ Finset.range a.length, if s.testBit (i+j) = true then a.getD j 0 - 2 else 0 := by
  induction a with
  | nil => intro i; rfl
  | cons b a ih =>
    intro i
    change cond (tb s i) (b-2) 0 + wt2 s a (i+1) = _
    rw [ih, tb_eq, List.length_cons, Finset.sum_range_succ', add_comm]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [show i+1+j = i+(j+1) by omega]
      simp
    · simp only [add_zero]
      cases s.testBit i <;> simp

end EFLPack

namespace EFLPack
open Finset
open scoped Classical

/-- transport a checked word to points -/
theorem word_transport {α : Type*} {q : ℕ} (hq5 : q ≤ 5) (cs : List ℕ) (hcs : ∀ c ∈ cs, c < q)
    (A : Fin q → Finset α) (V : Finset α)
    (μ : α → ℕ) (hμ0 : ∀ u, μ u < 2^q) (hμ : ∀ u (i : Fin q), (μ u).testBit i = true ↔ u ∈ A i)
    (l : List α) (hl : l.Nodup) (hlV : ∀ u, u ∈ l ↔ u ∈ V) (a W : List ℕ) (hW : l.map μ = W)
    (hal : a.length = q) (ha2 : ∀ i : Fin q, 2 ≤ (A i).card)
    (hcard : ∀ i : Fin q, a.getD i 0 = (A i).card) (u0 H0 : ℕ)
    (hu : ∀ c x, x < 16 → (u0.testBit (16*c+x) = true ↔ (W.getD x 0).testBit c = true))
    (hH : ∀ c x y, c < 5 → x < 16 → y < 16 → (W.getD x 0).testBit c = true → (W.getD y 0).testBit c = true →
      H0.testBit (16*x+y) = true)
    (h : word cs q a u0 H0 W = true) : ∃ N, Pre A V N ∧ Cov A V N := by
  obtain ⟨R,r1,r2,r3,r4,r5⟩ := word_sound cs q hq5 hcs a W u0 H0 hu hH h
  have hlen : W.length = l.length := by rw [← hW, List.length_map]
  have hget : ∀ (x : ℕ) (u : α), l[x]? = some u → W.getD x 0 = μ u := by
    intro x u hx
    rw [← hW]
    simp [List.getD, hx]
  have inj : ∀ (x y : ℕ) (u : α), l[x]? = some u → l[y]? = some u → x = y := by
    intro x y u hx hy
    obtain ⟨hx',hx⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hy',hy⟩ := List.getElem?_eq_some_iff.mp hy
    exact (List.Nodup.getElem_inj_iff hl).mp (hx.trans hy.symm)
  let N : Fin q → α → α → Prop := fun c u v => ∃ x y, l[x]? = some u ∧ l[y]? = some v ∧ R c x y
  refine ⟨N, ?_, ?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rintro c u v ⟨x,y,hx,hy,_⟩
      exact (hlV u).mp (List.mem_of_getElem? hx)
    · rintro c u v ⟨x,y,hx,hy,h⟩
      exact ⟨y,x,hy,hx,r1 _ _ _ h⟩
    · rintro c u v ⟨x,y,hx,hy,h⟩ hu
      have := (r2 _ _ _ h).2.2.2.2
      rw [hget x u hx, (hμ u c).mpr hu] at this
      cases this
    · rintro c u v ⟨x,y,hx,hy,h⟩ rfl
      exact (r2 _ _ _ h).2.2.1 (inj x y u hx hy)
    · rintro c u v ⟨x,y,hx,hy,h⟩ d hu hv
      have := (r2 _ _ _ h).2.2.2.1
      rw [hget x u hx, hget y v hy] at this
      have := this d (by omega) ((hμ u d).mpr hu)
      rw [(hμ v d).mpr hv] at this
      cases this
    · rintro c u v w ⟨x,y,hx,hy,h⟩ ⟨x',z,hx',hz,h'⟩
      obtain rfl := inj x x' u hx hx'
      obtain rfl := r3 _ _ _ _ h h'
      exact Option.some.inj (hy.symm.trans hz)
    · rintro c d u v ⟨x,y,hx,hy,h⟩ ⟨x',z,hx',hz,h'⟩
      obtain rfl := inj x x' u hx hx'
      obtain rfl := inj y z v hy hz
      exact Fin.ext (r4 _ _ _ _ h h')
  · intro u hu
    obtain ⟨x,hx⟩ := List.getElem?_of_mem ((hlV u).mpr hu)
    have hxl : x < l.length := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨C,hC,hq⟩ := r5 x (by omega)
    rw [add_assoc] at hq
    refine hq.trans (Nat.add_le_add ?_ (le_of_eq ?_))
    · have : C ⊆ (univ.filter (fun c : Fin q => ∃ v, N c u v)).map Fin.valEmbedding := by
        intro c hc
        obtain ⟨y,hy⟩ := hC c hc
        have hyl : y < l.length := by rw [← hlen]; exact (r2 _ _ _ (r1 _ _ _ hy)).2.1
        refine mem_map.mpr ⟨⟨c,(r2 _ _ _ hy).1⟩, mem_filter.mpr ⟨mem_univ _, l[y], x, y, hx, List.getElem?_eq_getElem hyl, hy⟩, rfl⟩
      exact (card_le_card this).trans (card_map _).le
    · rw [wt2_eq, hget x u hx, hal]
      have e1 : ((Finset.range 5).filter (fun c => (μ u).testBit c = true)).card =
          ∑ i ∈ Finset.range q, if (μ u).testBit i = true then 1 else 0 := by
        rw [← card_filter]
        congr 1
        ext c
        simp only [mem_filter, Finset.mem_range]
        refine and_congr_left fun hb => ?_
        have : c < q := by
          by_contra hge
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hμ0 u) (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)))] at hb
          cases hb
        omega
      rw [e1, ← Finset.sum_add_distrib, Finset.sum_range, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rw [zero_add, hcard i]
      have := ha2 i
      by_cases hi : u ∈ A i
      · rw [if_pos hi, if_pos ((hμ u i).mpr hi), if_pos ((hμ u i).mpr hi)]
        omega
      · rw [if_neg hi, if_neg (fun h => hi ((hμ u i).mp h)), if_neg (fun h => hi ((hμ u i).mp h))]
        rfl

end EFLPack

namespace EFLPack
open Finset
open scoped Classical
variable {α : Type*} {q : ℕ}

/-- redirect one coloured pair from the private point `y` to the new private point `z` -/
theorem redirect (A : Fin q → Finset α) (V : Finset α) (N : Fin q → α → α → Prop) (g : Pre A V N)
    (i : Fin q) (z y w : α) (c : Fin q) (hz : z ∈ V) (hzA : ∀ j, z ∈ A j ↔ j = i) (hyz : y ≠ z)
    (hy : y ∈ A i) (hyw : N c y w) (hzc : ∀ v, ¬ N c z v) (hzw : ∀ d, ¬ N d z w) :
    ∃ N', Pre A V N' ∧ (∀ d v, N' d z v → N d z v ∨ (d = c ∧ v = w)) ∧ (∃ v, N' c z v) ∧
      ∀ d u, (∃ v, N d u v) → ¬ (u = y ∧ d = c) → ∃ v, N' d u v := by
  have hwz : w ≠ z := by
    rintro rfl
    exact hzc y (g.symm _ _ _ hyw)
  have hwi : w ∉ A i := g.free _ _ _ hyw i hy
  have hci : c ≠ i := by
    rintro rfl
    exact g.avoid _ _ _ hyw hy
  have hwc : w ∉ A c := g.avoid _ _ _ (g.symm _ _ _ hyw)
  have hwy : y ≠ w := g.ne _ _ _ hyw
  let N' : Fin q → α → α → Prop := fun d u v => (N d u v ∧ ¬ (d = c ∧ (u = y ∨ v = y))) ∨
    (d = c ∧ ((u = z ∧ v = w) ∨ (u = w ∧ v = z)))
  refine ⟨N', ⟨?_,?_,?_,?_,?_,?_,?_⟩, ?_, ⟨w, Or.inr ⟨rfl, Or.inl ⟨rfl,rfl⟩⟩⟩, ?_⟩
  · rintro d u v (⟨h,_⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
    · exact g.mem _ _ _ h
    · exact hz
    · exact g.mem _ _ _ (g.symm _ _ _ hyw)
  · rintro d u v (⟨h,h'⟩ | ⟨h,h'⟩)
    · exact Or.inl ⟨g.symm _ _ _ h, fun t => h' ⟨t.1, t.2.symm⟩⟩
    · exact Or.inr ⟨h, by tauto⟩
  · rintro d u v (⟨h,_⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
    · exact g.avoid _ _ _ h
    · exact fun h => hci ((hzA _).mp h)
    · exact hwc
  · rintro d u v (⟨h,_⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
    · exact g.ne _ _ _ h
    · exact hwz.symm
    · exact hwz
  · rintro d u v (⟨h,_⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) e hu hv
    · exact g.free _ _ _ h e hu hv
    · obtain rfl := (hzA _).mp hu
      exact hwi hv
    · obtain rfl := (hzA _).mp hv
      exact hwi hu
  · rintro d u v v' (⟨h,h1⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) (⟨h',h1'⟩ | ⟨h2,⟨h3,h4⟩ | ⟨h3,h4⟩⟩)
    · exact g.func _ _ _ _ h h'
    · subst h2 h3
      exact (hzc _ h).elim
    · subst h2 h3
      have := g.func _ _ _ _ h (g.symm _ _ _ hyw)
      exact (h1 ⟨rfl, Or.inr this⟩).elim
    · exact (hzc _ h').elim
    · exact h4.symm
    · exact (hwz h3.symm).elim
    · have := g.func _ _ _ _ h' (g.symm _ _ _ hyw)
      exact (h1' ⟨rfl, Or.inr this⟩).elim
    · exact (hwz h3).elim
    · exact h4.symm
  · rintro d e u v (⟨h,h1⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) (⟨h',h1'⟩ | ⟨h2,⟨h3,h4⟩ | ⟨h3,h4⟩⟩)
    · exact g.disj _ _ _ _ h h'
    · subst h2 h3 h4
      exact (hzw _ h).elim
    · subst h2 h3 h4
      exact (hzw _ (g.symm _ _ _ h)).elim
    · exact (hzw _ h').elim
    · exact h2.symm
    · exact h2.symm
    · exact (hzw _ (g.symm _ _ _ h')).elim
    · exact h2.symm
    · exact h2.symm
  · rintro d v (⟨h,_⟩ | ⟨rfl,⟨_,rfl⟩ | ⟨h,_⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl,rfl⟩
    · exact (hwz h.symm).elim
  · rintro d u ⟨v,h⟩ hn
    by_cases hd : d = c
    · subst hd
      by_cases hv : v = y
      · subst hv
        have : u = w := g.func _ _ _ _ (g.symm _ _ _ h) hyw
        subst this
        exact ⟨z, Or.inr ⟨rfl, Or.inr ⟨rfl,rfl⟩⟩⟩
      · exact ⟨v, Or.inl ⟨h, by tauto⟩⟩
    · exact ⟨v, Or.inl ⟨h, fun t => hd t.1⟩⟩

/-- Restore a private point `z` of the block `A i`. -/
theorem grow (A : Fin q → Finset α) (V : Finset α) (hq : q ≤ 5) (i : Fin q) (z : α) (hz : z ∈ V)
    (hzA : ∀ j, z ∈ A j ↔ j = i) (hs : 4 ≤ (A i).card) (hV : ∀ j, A j ⊆ V)
    (hp : q + 1 - (A i).card < (V.filter (fun u => ∀ j, u ∈ A j ↔ j = i)).card)
    (N : Fin q → α → α → Prop) (g : Pre (fun j => (A j).erase z) (V.erase z) N)
    (hc : Cov (fun j => (A j).erase z) (V.erase z) N) : ∃ N, Pre A V N ∧ Cov A V N := by
  have g0 : Pre A V N := by
    refine ⟨?_, g.symm, ?_, g.ne, ?_, g.func, g.disj⟩
    · intro c u v h
      exact mem_of_mem_erase (g.mem c u v h)
    · intro c u v h hu
      exact g.avoid c u v h (mem_erase.mpr ⟨ne_of_mem_erase (g.mem c u v h), hu⟩)
    · intro c u v h d hu hv
      exact g.free c u v h d (mem_erase.mpr ⟨ne_of_mem_erase (g.mem c u v h), hu⟩)
        (mem_erase.mpr ⟨ne_of_mem_erase (g.mem c v u (g.symm _ _ _ h)), hv⟩)
  have hzN : ∀ d v, ¬ N d z v := fun d v h => ne_of_mem_erase (g.mem d z v h) rfl
  -- other points of the block gain one
  have hci : ((A i).erase z).card = (A i).card - 1 := card_erase_of_mem ((hzA i).mpr rfl)
  have hcj : ∀ j, j ≠ i → (A j).erase z = A j := fun j hj => erase_eq_of_notMem (fun h => hj ((hzA j).mp h))
  let S : α → ℕ := fun u => ∑ c ∈ univ.filter (fun c => u ∈ A c), ((A c).card - 1)
  have hS : ∀ u ∈ V.erase z, (∑ c ∈ univ.filter (fun c => u ∈ (A c).erase z), (((A c).erase z).card - 1)) +
      (if u ∈ A i then 1 else 0) = S u := by
    intro u hu
    have huz := ne_of_mem_erase hu
    have e1 : univ.filter (fun c => u ∈ (A c).erase z) = univ.filter (fun c => u ∈ A c) := by
      ext c; simp [huz]
    rw [e1]
    by_cases hi : u ∈ A i
    · have hm : i ∈ univ.filter (fun c => u ∈ A c) := mem_filter.mpr ⟨mem_univ _, hi⟩
      rw [if_pos hi]
      simp only [S]
      rw [← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm, hci]
      have : ∑ x ∈ (univ.filter (fun c => u ∈ A c)).erase i, (((A x).erase z).card - 1) =
          ∑ x ∈ (univ.filter (fun c => u ∈ A c)).erase i, ((A x).card - 1) :=
        sum_congr rfl fun x hx => by rw [hcj x (ne_of_mem_erase hx)]
      rw [this]
      omega
    · rw [if_neg hi, add_zero]
      refine sum_congr rfl fun x hx => ?_
      rw [hcj x (by rintro rfl; exact hi (mem_filter.mp hx).2)]
  let P := (V.filter (fun u => ∀ j, u ∈ A j ↔ j = i)).erase z
  have hP : P.card + 1 = (V.filter (fun u => ∀ j, u ∈ A j ↔ j = i)).card :=
    card_erase_add_one (mem_filter.mpr ⟨hz,hzA⟩)
  let T : (Fin q → α → α → Prop) → α → Finset (Fin q) := fun N u => univ.filter (fun c => ∃ v, N c u v)
  have hold : ∀ u ∈ V.erase z, q ≤ (T N u).card + S u - (if u ∈ A i then 1 else 0) := by
    intro u hu
    have h1 := hc u hu
    have h2 := hS u hu
    change q ≤ (T N u).card + _ at h1
    beta_reduce at h1
    split_ifs at h2 ⊢ <;> omega
  have hSz : S z = (A i).card - 1 := by
    simp only [S]
    have : univ.filter (fun c => z ∈ A c) = {i} := by ext c; simp [hzA]
    rw [this, sum_singleton]
  have hSP : ∀ u ∈ P, S u = (A i).card - 1 := by
    intro u hu
    simp only [S]
    have : univ.filter (fun c => u ∈ A c) = {i} := by
      ext c; simp [(mem_filter.mp (mem_of_mem_erase hu)).2]
    rw [this, sum_singleton]
  have hPT : ∀ u ∈ P, q + 2 ≤ (T N u).card + (A i).card := by
    intro u hu
    have hu' := mem_erase.mp hu
    have h1 := hold u (mem_erase.mpr ⟨hu'.1,(mem_filter.mp hu'.2).1⟩)
    rw [hSP u hu, if_pos (((mem_filter.mp hu'.2).2 i).mpr rfl)] at h1
    omega
  -- it suffices to give new matchings which lose at most one colour at old points of the block
  suffices H : ∃ N', Pre A V N' ∧ q + 1 ≤ (T N' z).card + (A i).card ∧
      ∀ u ∈ V.erase z, (T N u).card ≤ (T N' u).card + (if u ∈ A i then 1 else 0) by
    obtain ⟨N',h1,h2,h3⟩ := H
    refine ⟨N', h1, ?_⟩
    intro u hu
    change q ≤ (T N' u).card + S u
    by_cases huz : u = z
    · subst huz
      rw [hSz]; omega
    · have hu' := mem_erase.mpr ⟨huz,hu⟩
      have a := hold u hu'
      have b := h3 u hu'
      have c := hS u hu'
      omega
  by_cases d0 : q + 1 ≤ (A i).card
  · exact ⟨N, g0, by omega, fun u _ => Nat.le_add_right ..⟩
  obtain ⟨y,hy⟩ : P.Nonempty := card_pos.mp (by omega)
  have hyP := mem_erase.mp hy
  have hyA : y ∈ A i := ((mem_filter.mp hyP.2).2 i).mpr rfl
  obtain ⟨c,hcT⟩ : (T N y).Nonempty := card_pos.mp (by have := hPT y hy; omega)
  obtain ⟨w,hw⟩ := (mem_filter.mp hcT).2
  obtain ⟨N1,p1,p2,p3,p4⟩ := redirect A V N g0 i z y w c hz hzA hyP.1 hyA hw (hzN c) (fun d => hzN d w)
  have lose1 : ∀ u, (T N u).card ≤ (T N1 u).card + (if u = y then 1 else 0) := by
    intro u
    by_cases hu : u = y
    · subst hu
      have : (T N u).erase c ⊆ T N1 u := by
        intro d hd
        obtain ⟨h1,h2⟩ := mem_erase.mp hd
        exact mem_filter.mpr ⟨mem_univ _, p4 d u (mem_filter.mp h2).2 (fun t => h1 t.2)⟩
      have := card_le_card this
      rw [card_erase_of_mem hcT] at this
      simp only [if_true]; omega
    · have : T N u ⊆ T N1 u := by
        intro d hd
        exact mem_filter.mpr ⟨mem_univ _, p4 d u (mem_filter.mp hd).2 (fun t => hu t.1)⟩
      have := card_le_card this
      omega
  have hz1 : c ∈ T N1 z := mem_filter.mpr ⟨mem_univ _, p3⟩
  by_cases d1 : q ≤ (A i).card
  · refine ⟨N1, p1, ?_, ?_⟩
    · have : 0 < (T N1 z).card := card_pos.mpr ⟨c,hz1⟩
      omega
    · intro u _
      have h := lose1 u
      by_cases hu : u = y
      · subst hu; rw [if_pos hyA]; simpa using h
      · rw [if_neg hu] at h; omega
  obtain ⟨y2,hy2,hne⟩ : ∃ y2 ∈ P, y2 ≠ y := exists_mem_ne (by omega) y
  have hyP2 := mem_erase.mp hy2
  have hyA2 : y2 ∈ A i := ((mem_filter.mp hyP2.2).2 i).mpr rfl
  -- a colour other than `c` whose partner is not `w`
  obtain ⟨c2,w2,hw2,hc2,hww⟩ : ∃ c2 w2, N1 c2 y2 w2 ∧ c2 ≠ c ∧ w2 ≠ w := by
    by_contra hcon
    push Not at hcon
    have h3 : 3 ≤ (T N y2).card := by have := hPT y2 hy2; omega
    have h4 := lose1 y2
    rw [if_neg hne] at h4
    have : 1 < ((T N1 y2).erase c).card := by
      have := pred_card_le_card_erase (s := T N1 y2) (a := c)
      omega
    obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp this
    obtain ⟨ha1,ha2⟩ := mem_erase.mp ha
    obtain ⟨hb1,hb2⟩ := mem_erase.mp hb
    obtain ⟨v,hv⟩ := (mem_filter.mp ha2).2
    obtain ⟨v',hv'⟩ := (mem_filter.mp hb2).2
    have e1 := hcon a v hv ha1
    have e2 := hcon b v' hv' hb1
    subst e1 e2
    exact hab (p1.disj _ _ _ _ hv hv')
  obtain ⟨N2,r1,r2,r3,r4⟩ := redirect A V N1 p1 i z y2 w2 c2 hz hzA hyP2.1 hyA2 hw2
    (by
      intro v h
      rcases p2 _ _ h with h | h
      · exact hzN _ _ h
      · exact hc2 h.1)
    (by
      intro d h
      rcases p2 _ _ h with h | h
      · exact hzN _ _ h
      · exact hww h.2)
  have lose2 : ∀ u, (T N1 u).card ≤ (T N2 u).card + (if u = y2 then 1 else 0) := by
    intro u
    by_cases hu : u = y2
    · subst hu
      have : (T N1 u).erase c2 ⊆ T N2 u := by
        intro d hd
        obtain ⟨h1,h2⟩ := mem_erase.mp hd
        exact mem_filter.mpr ⟨mem_univ _, r4 d u (mem_filter.mp h2).2 (fun t => h1 t.2)⟩
      have hcT2 : c2 ∈ T N1 u := mem_filter.mpr ⟨mem_univ _, w2, hw2⟩
      have := card_le_card this
      rw [card_erase_of_mem hcT2] at this
      simp only [if_true]; omega
    · have : T N1 u ⊆ T N2 u := by
        intro d hd
        exact mem_filter.mpr ⟨mem_univ _, r4 d u (mem_filter.mp hd).2 (fun t => hu t.1)⟩
      have := card_le_card this
      omega
  refine ⟨N2, r1, ?_, ?_⟩
  · have : 1 < (T N2 z).card := one_lt_card_iff.mpr ⟨c, c2,
      mem_filter.mpr ⟨mem_univ _, r4 c z p3 (fun t => hyP2.1 t.1.symm)⟩, mem_filter.mpr ⟨mem_univ _, r3⟩, hc2.symm⟩
    omega
  · intro u _
    have h := lose1 u
    have h' := lose2 u
    by_cases hu : u = y
    · subst hu
      rw [if_neg (fun h => hne h.symm)] at h'
      rw [if_pos hyA]; simp only [if_true] at h; omega
    · rw [if_neg hu] at h
      by_cases hu2 : u = y2
      · subst hu2; rw [if_pos hyA2]; simp only [if_true] at h'; omega
      · rw [if_neg hu2] at h'; omega

end EFLPack

namespace EFLPack
open Finset
open scoped Classical

theorem allR_iff (P : ℕ → Bool) (l : List ℕ) : allR P l = true ↔ ∀ a ∈ l, P a = true := by
  induction l with
  | nil => simp; rfl
  | cons a l ih =>
    change and (P a) (allR P l) = true ↔ _
    rw [Bool.and_eq_true, ih]
    simp

theorem allRR_iff (P : List ℕ → Bool) (l : List (List ℕ)) : allRR P l = true ↔ ∀ a ∈ l, P a = true := by
  induction l with
  | nil => simp; rfl
  | cons a l ih =>
    change and (P a) (allRR P l) = true ↔ _
    rw [Bool.and_eq_true, ih]
    simp

theorem compat_small : ∀ x < 32, (∀ i < 5, ∀ j < 5, x.testBit i = true → x.testBit j = true → i = j) →
    Nat.beq (Nat.land x (Nat.pred x)) 0 = true := by
  decide +kernel

theorem compat_of (s t : ℕ) (hs : s < 32)
    (h : ∀ i j, s.testBit i = true → t.testBit i = true → s.testBit j = true → t.testBit j = true → i = j) :
    compat s t = true := by
  rw [compat, strict_eq]
  refine compat_small (s &&& t) (lt_of_le_of_lt Nat.and_le_left hs) ?_
  intro i _ j _ hi hj
  rw [Nat.testBit_and, Bool.and_eq_true] at hi hj
  exact h i j hi.1 hi.2 hj.1 hj.2

theorem go_sound (L : List ℕ → Bool) (P : ℕ → Prop)
    (hP : ∀ s t, P s → P t → s ≠ t → compat s t = true) :
    ∀ l acc, l.Nodup → (∀ s ∈ l, s ∉ acc) → (∀ s ∈ acc, P s) → go L l acc = true →
      L ((l.filter (fun s => decide (P s))).reverse ++ acc) = true := by
  intro l
  induction l with
  | nil => intro acc _ _ _ h; exact h
  | cons s l ih =>
    intro acc hn hd ha h
    obtain ⟨hsl,hn⟩ := List.nodup_cons.mp hn
    change and (go L l acc) (cond (allR (compat s) acc) (go L l (s::acc)) true) = true at h
    rw [Bool.and_eq_true] at h
    by_cases hs : P s
    · have hall : allR (compat s) acc = true := by
        rw [allR_iff]
        intro t ht
        exact hP s t hs (ha t ht) (fun e => hd s (by simp) (e ▸ ht))
      have h2 := h.2
      rw [hall] at h2
      have := ih (s::acc) hn (by
        intro t ht hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hsl ht
        · exact hd t (List.mem_cons_of_mem _ ht) hm) (by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hs
        · exact ha t ht) h2
      simpa [List.filter_cons, hs] using this
    · have := ih acc hn (fun t ht => hd t (List.mem_cons_of_mem _ ht)) ha h.1
      simpa [List.filter_cons, hs] using this

theorem go_sound' (L : List ℕ → Bool) (P : ℕ → Prop)
    (hP : ∀ s t, P s → P t → s ≠ t → compat s t = true) (l : List ℕ) (hn : l.Nodup)
    (h : go L l [] = true) : ∃ acc, L acc = true ∧ acc.reverse.Nodup ∧ ∀ s, s ∈ acc.reverse ↔ s ∈ l ∧ P s := by
  refine ⟨_, go_sound L P hP l [] hn (by simp) (by simp) h, ?_, ?_⟩
  · simpa using hn.filter _
  · intro s
    simp

theorem count_singles (a c : List ℕ) (s : ℕ) : ∀ i, (singles a c i).count s =
    ∑ j ∈ Finset.range i, if s = 2^j then a.getD j 0 - c.getD j 0 else 0 := by
  intro i
  induction i with
  | zero => simp [singles]
  | succ i ih =>
    rw [singles, List.count_append, ih, Finset.sum_range_succ, List.count_replicate]
    congr 1
    by_cases h : s = 2^i
    · subst h; simp
    · have : (2^i == s) = false := by simpa using Ne.symm h
      rw [this]; simp [h]

theorem length_singles (a c : List ℕ) : ∀ i, (singles a c i).length =
    ∑ j ∈ Finset.range i, (a.getD j 0 - c.getD j 0) := by
  intro i
  induction i with
  | zero => simp [singles]
  | succ i ih => simp [singles, ih, Finset.sum_range_succ]

theorem mask_cases (q : ℕ) (hq : 3 ≤ q ∧ q ≤ 5) : ∀ s < 2^q, s = 0 ∨ (∃ i < q, s = 2^i) ∨ s ∈ masks q := by
  obtain ⟨h1,h2⟩ := hq
  interval_cases q <;> decide +kernel

theorem masks_facts (q : ℕ) (hq : 3 ≤ q ∧ q ≤ 5) : 0 ∉ masks q ∧ (∀ i < q, 2^i ∉ masks q) ∧ (masks q).Nodup := by
  obtain ⟨h1,h2⟩ := hq
  interval_cases q <;> decide +kernel

theorem masks_two (q : ℕ) (hq : 3 ≤ q ∧ q ≤ 5) : ∀ s ∈ masks q, compat s s = false := by
  obtain ⟨h1,h2⟩ := hq
  interval_cases q <;> decide +kernel

theorem csl_eq (q : ℕ) (hq : 3 ≤ q ∧ q ≤ 5) : csl q = List.range q := by
  obtain ⟨h1,h2⟩ := hq
  interval_cases q <;> rfl

theorem szR_eq (i : ℕ) (W : List ℕ) : szR i W = sz W i := by
  induction W with
  | nil => rfl
  | cons s W ih =>
    change ((s >>> i) &&& 1) + szR i W = _
    have h := tb_eq s i
    change Nat.beq ((s >>> i) &&& 1) 1 = _ at h
    have h2 : (s >>> i) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
    rw [ih, sz, sz, List.countP_cons]
    cases hb : s.testBit i with
    | true =>
      rw [hb, Nat.beq_eq] at h
      simp [h, add_comm]
    | false =>
      have : (s >>> i) &&& 1 ≠ 1 := by
        intro e
        rw [e, hb] at h
        cases h
      have h0 : (s >>> i) &&& 1 = 0 := by omega
      simp [h0]

theorem singlesR_eq (q : ℕ) (hq : 3 ≤ q ∧ q ≤ 5) (f g : ℕ → ℕ) :
    singlesR ((List.range q).map f) ((List.range q).map g) 1 [] =
      singles ((List.range q).map f) ((List.range q).map g) q := by
  obtain ⟨h1,h2⟩ := hq
  have rec1 : ∀ b a c0 c s, singlesR (b::a) (c0::c) s [] = List.replicate (b - c0) s ++ singlesR a c (2*s) [] :=
    fun _ _ _ _ _ => rfl
  have rec0 : ∀ s, singlesR [] [] s [] = [] := fun _ => rfl
  interval_cases q
  · change singlesR [f 0, f 1, f 2] [g 0, g 1, g 2] 1 [] = singles [f 0, f 1, f 2] [g 0, g 1, g 2] 3
    simp [rec1, rec0, singles]
  · change singlesR [f 0, f 1, f 2, f 3] [g 0, g 1, g 2, g 3] 1 [] =
      singles [f 0, f 1, f 2, f 3] [g 0, g 1, g 2, g 3] 4
    simp [rec1, rec0, singles]
  · change singlesR [f 0, f 1, f 2, f 3, f 4] [g 0, g 1, g 2, g 3, g 4] 1 [] =
      singles [f 0, f 1, f 2, f 3, f 4] [g 0, g 1, g 2, g 3, g 4] 5
    simp [rec1, rec0, singles]

theorem okR_of (q : ℕ) (hq : 3 ≤ q ∧ q ≤ 5) (f g : ℕ → ℕ) (h5 : ∀ i < q, f i ≤ 5)
    (h1 : ∀ i < q, g i ≤ f i ∧ (f i ≤ 3 ∨ f i + f i ≤ q + 1 + g i))
    (hd : ∀ i, i+1 < q → 16*f (i+1) + g (i+1) ≤ 16*f i + g i) :
    okR q ((List.range q).map f) ((List.range q).map g) 100 = true := by
  have rec1 : ∀ b a c0 c prev, okR q (b::a) (c0::c) prev = true ↔
      16*b+c0 ≤ prev ∧ c0 ≤ b ∧ (b ≤ 3 ∨ b + b ≤ q + 1 + c0) ∧ okR q a c (16*b+c0) = true := by
    intro b a c0 c prev
    change strict (16*b+c0) (fun key => and (Nat.ble key prev) (and (Nat.ble c0 b)
      (and (or (Nat.ble b 3) (Nat.ble (b+b) (q+1+c0))) (okR q a c key)))) = true ↔ _
    rw [strict_eq]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
  have rec0 : ∀ prev, okR q [] [] prev = true := fun _ => rfl
  have a0 := h1 0 (by omega)
  have a1 := h1 1 (by omega)
  have a2 := h1 2 (by omega)
  have b0 := h5 0 (by omega)
  have d0 := hd 0 (by omega)
  have d1 := hd 1 (by omega)
  obtain ⟨hq1,hq2⟩ := hq
  interval_cases q
  · change okR 3 [f 0, f 1, f 2] [g 0, g 1, g 2] 100 = true
    simp only [rec1, rec0, and_true]
    exact ⟨by omega, a0.1, a0.2, d0, a1.1, a1.2, d1, a2.1, a2.2⟩
  · have a3 := h1 3 (by omega)
    have d2 := hd 2 (by omega)
    change okR 4 [f 0, f 1, f 2, f 3] [g 0, g 1, g 2, g 3] 100 = true
    simp only [rec1, rec0, and_true]
    exact ⟨by omega, a0.1, a0.2, d0, a1.1, a1.2, d1, a2.1, a2.2, d2, a3.1, a3.2⟩
  · have a3 := h1 3 (by omega)
    have d2 := hd 2 (by omega)
    have a4 := h1 4 (by omega)
    have d3 := hd 3 (by omega)
    change okR 5 [f 0, f 1, f 2, f 3, f 4] [g 0, g 1, g 2, g 3, g 4] 100 = true
    simp only [rec1, rec0, and_true]
    exact ⟨by omega, a0.1, a0.2, d0, a1.1, a1.2, d1, a2.1, a2.2, d2, a3.1, a3.2, d3, a4.1, a4.2⟩

theorem leaf_sound (cs : List ℕ) (q : ℕ) (vecs : List (List ℕ)) (acc a c : List ℕ) (h : leaf cs q vecs acc = true)
    (ha : a ∈ vecs) (hc : c = cs.map (fun i => szR i acc)) (hok : okR q a c 100 = true) (W : List ℕ)
    (hW : W = acc.reverse ++ singlesR a c 1 []) (f : ℕ) (hf : f + W.length < a.headD 0 + 2*q + 1) :
    word cs q a (inc0 W 0) (pair0 (inc0 W 0) W 0) (W ++ List.replicate f 0) = true := by
  rw [leaf, strictL_eq, allRR_iff] at h
  have h := h a ha
  rw [← hc, hok, cond_true, strictL_eq, strict_eq, strict_eq, allR_iff, ← hW] at h
  apply h f
  rw [List.mem_range]
  change f < (a.headD 0 + (q+q).succ) - W.length
  omega

theorem vecs_mem (q : ℕ) (hq : 3 ≤ q ∧ q ≤ 5) (f : ℕ → ℕ) (h3 : ∀ i < q, 3 ≤ f i ∧ f i ≤ q)
    (hd : ∀ i, i+1 < q → f (i+1) ≤ f i) : (List.range q).map f ∈ vecs q := by
  obtain ⟨h1,h2⟩ := hq
  interval_cases q
  · have a0 := h3 0 (by norm_num); have a1 := h3 1 (by norm_num); have a2 := h3 2 (by norm_num)
    change [f 0, f 1, f 2] ∈ vecs 3
    rw [show f 0 = 3 by omega, show f 1 = 3 by omega, show f 2 = 3 by omega]
    decide
  · have a0 := h3 0 (by norm_num); have a1 := h3 1 (by norm_num); have a2 := h3 2 (by norm_num)
    have a3 := h3 3 (by norm_num)
    have d0 : f 1 ≤ f 0 := hd 0 (by norm_num)
    have d1 : f 2 ≤ f 1 := hd 1 (by norm_num)
    have d2 : f 3 ≤ f 2 := hd 2 (by norm_num)
    change [f 0, f 1, f 2, f 3] ∈ vecs 4
    have : ∀ x0 ∈ Finset.Icc 3 4, ∀ x1 ∈ Finset.Icc 3 4, ∀ x2 ∈ Finset.Icc 3 4, ∀ x3 ∈ Finset.Icc 3 4,
      x1 ≤ x0 → x2 ≤ x1 → x3 ≤ x2 → [x0,x1,x2,x3] ∈ vecs 4 := by decide +kernel
    exact this _ (mem_Icc.mpr a0) _ (mem_Icc.mpr a1) _ (mem_Icc.mpr a2) _ (mem_Icc.mpr a3) d0 d1 d2
  · have a0 := h3 0 (by norm_num); have a1 := h3 1 (by norm_num); have a2 := h3 2 (by norm_num)
    have a3 := h3 3 (by norm_num); have a4 := h3 4 (by norm_num)
    have d0 : f 1 ≤ f 0 := hd 0 (by norm_num)
    have d1 : f 2 ≤ f 1 := hd 1 (by norm_num)
    have d2 : f 3 ≤ f 2 := hd 2 (by norm_num)
    have d3 : f 4 ≤ f 3 := hd 3 (by norm_num)
    change [f 0, f 1, f 2, f 3, f 4] ∈ vecs 5
    have : ∀ x0 ∈ Finset.Icc 3 5, ∀ x1 ∈ Finset.Icc 3 5, ∀ x2 ∈ Finset.Icc 3 5, ∀ x3 ∈ Finset.Icc 3 5,
      ∀ x4 ∈ Finset.Icc 3 5, x1 ≤ x0 → x2 ≤ x1 → x3 ≤ x2 → x4 ≤ x3 → [x0,x1,x2,x3,x4] ∈ vecs 5 := by
      decide +kernel
    exact this _ (mem_Icc.mpr a0) _ (mem_Icc.mpr a1) _ (mem_Icc.mpr a2) _ (mem_Icc.mpr a3)
      _ (mem_Icc.mpr a4) d0 d1 d2 d3

theorem getD_map_range (q : ℕ) (f : ℕ → ℕ) (i : ℕ) (h : i < q) : ((List.range q).map f).getD i 0 = f i := by
  simp [List.getD, h]

/-- the points lying only in the block `A i` -/
noncomputable def priv {α : Type*} {q : ℕ} (A : Fin q → Finset α) (V : Finset α) (i : Fin q) : Finset α :=
  V.filter (fun u => ∀ j, u ∈ A j ↔ j = i)

end EFLPack

namespace EFLPack
open Finset
open scoped Classical

theorem base_sorted {α : Type*} {q : ℕ} (hq : 3 ≤ q ∧ q ≤ 5) (hall : all q = true)
    (A : Fin q → Finset α) (V : Finset α) (hV : ∀ i, A i ⊆ V)
    (hs : ∀ i, 3 ≤ (A i).card ∧ (A i).card ≤ q)
    (hl : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1)
    (hc : ∀ i, (A i).card ≤ 3 ∨ (A i).card + (priv A V i).card ≤ q + 1)
    (hn : V.card ≤ (A ⟨0, by omega⟩).card + 2*q)
    (hsort : ∀ i j : Fin q, i ≤ j → 17*(A j).card - (priv A V j).card ≤ 17*(A i).card - (priv A V i).card) :
    ∃ N, Pre A V N ∧ Cov A V N := by
  obtain ⟨m0,m1,m2⟩ := masks_facts q hq
  let μ : α → ℕ := fun u => ∑ i : Fin q, if u ∈ A i then 2^(i:ℕ) else 0
  have hμ' : ∀ u, μ u < 2^q ∧ ∀ i : Fin q, (μ u).testBit i = true ↔ u ∈ A i := by
    intro u
    have key : ∀ (b : Fin q → Bool), (∑ i : Fin q, if b i then 2^(i:ℕ) else 0) < 2^q ∧
        ∀ i : Fin q, (∑ i : Fin q, if b i then 2^(i:ℕ) else 0).testBit i = b i := by
      obtain ⟨h1,h2⟩ := hq
      clear * - h1 h2
      interval_cases q <;> decide +kernel
    have := key (fun i => decide (u ∈ A i))
    have e : μ u = ∑ i : Fin q, if (fun i => decide (u ∈ A i)) i = true then 2^(i:ℕ) else 0 := by simp [μ]
    rw [e]
    exact ⟨this.1, fun i => by rw [this.2 i]; simp⟩
  have hμ : ∀ u (i : Fin q), (μ u).testBit i = true ↔ u ∈ A i := fun u => (hμ' u).2
  let P : ℕ → Prop := fun s => s ∈ masks q ∧ ∃ u ∈ V, μ u = s
  let k : ℕ → ℕ := fun s => (V.filter (fun u => μ u = s)).card
  have h32 : ∀ u, μ u < 32 := fun u => lt_of_lt_of_le (hμ' u).1 (Nat.pow_le_pow_right (n := 2) (by norm_num) hq.2)
  have two : ∀ u v, u ≠ v → compat (μ u) (μ v) = true := by
    intro u v huv
    apply compat_of _ _ (h32 u)
    intro i j h1 h2 h3 h4
    have t : ∀ i, (μ u).testBit i = true → i < q := by
      intro i hi
      by_contra hge
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (hμ' u).1 (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)))
      rw [this] at hi
      cases hi
    have hi := t i h1
    have hj := t j h3
    by_contra hij
    exact huv (card_le_one.mp (hl ⟨i,hi⟩ ⟨j,hj⟩ (fun e => hij (congrArg Fin.val e))) u
      (mem_inter.mpr ⟨(hμ u ⟨i,hi⟩).mp h1, (hμ u ⟨j,hj⟩).mp h3⟩) v
      (mem_inter.mpr ⟨(hμ v ⟨i,hi⟩).mp h2, (hμ v ⟨j,hj⟩).mp h4⟩))
  obtain ⟨acc,hleaf,hnod,memacc0⟩ := go_sound' (leaf (csl q) q (vecs q)) (fun s => ∃ u ∈ V, μ u = s) (by
    rintro s t ⟨u,_,rfl⟩ ⟨v,_,rfl⟩ hst
    exact two u v (fun e => hst (by rw [e]))) (masks q) m2 hall
  have memacc : ∀ s, s ∈ acc.reverse ↔ P s := memacc0
  have hk : ∀ s ∈ masks q, k s ≤ 1 := by
    intro s hs
    apply card_le_one.mpr
    intro u hu v hv
    by_contra hne
    have h1 := two u v hne
    rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2, masks_two q hq s hs] at h1
    cases h1
  have hpriv : ∀ i : Fin q, (priv A V i).card = k (2^(i:ℕ)) := by
    intro i
    simp only [k, priv]
    congr 1
    ext u
    simp only [mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      simp only [μ]
      rw [Finset.sum_eq_single i]
      · rw [if_pos ((h i).mpr rfl)]
      · intro j _ hj
        rw [if_neg (fun t => hj ((h j).mp t))]
      · simp
    · intro h j
      rw [← hμ, h, Nat.testBit_two_pow]
      simp only [decide_eq_true_eq]
      constructor
      · intro e; exact Fin.ext e.symm
      · rintro rfl; rfl
  have hszacc : ∀ i : Fin q, (A i).card = sz acc i + (priv A V i).card := by
    intro i
    have e1 : sz acc i = ((A i).filter (fun u => μ u ∈ masks q)).card := by
      rw [sz, ← List.countP_reverse, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (hnod.filter _)]
      symm
      apply card_bij (fun u _ => μ u)
      · intro u hu
        obtain ⟨hu,hm⟩ := mem_filter.mp hu
        rw [List.mem_toFinset, List.mem_filter, memacc]
        exact ⟨⟨hm,u,hV i hu,rfl⟩, (hμ u i).mpr hu⟩
      · intro u hu v hv e
        obtain ⟨hu,hm⟩ := mem_filter.mp hu
        obtain ⟨hv,_⟩ := mem_filter.mp hv
        exact card_le_one.mp (hk _ hm) u (mem_filter.mpr ⟨hV i hu, rfl⟩) v (mem_filter.mpr ⟨hV i hv, e.symm⟩)
      · intro s hs
        rw [List.mem_toFinset, List.mem_filter, memacc] at hs
        obtain ⟨⟨hm,u,hu,rfl⟩,hb⟩ := hs
        exact ⟨u, mem_filter.mpr ⟨(hμ u i).mp hb, hm⟩, rfl⟩
    have e2 : (priv A V i) = (A i).filter (fun u => ¬ μ u ∈ masks q) := by
      ext u
      simp only [priv, mem_filter]
      constructor
      · rintro ⟨hu,h⟩
        refine ⟨(h i).mpr rfl, ?_⟩
        have : u ∈ priv A V i := mem_filter.mpr ⟨hu,h⟩
        have hh : μ u = 2^(i:ℕ) := by
          simp only [μ]
          rw [Finset.sum_eq_single i]
          · rw [if_pos ((h i).mpr rfl)]
          · intro j _ hj
            rw [if_neg (fun t => hj ((h j).mp t))]
          · simp
        rw [hh]
        exact m1 i i.isLt
      · rintro ⟨hu,h⟩
        refine ⟨hV i hu, ?_⟩
        have hb := (hμ u i).mpr hu
        rcases mask_cases q hq (μ u) (hμ' u).1 with h0 | ⟨j,hj,h0⟩ | h0
        · rw [h0] at hb; simp at hb
        · intro j'
          rw [h0, Nat.testBit_two_pow] at hb
          have hb : j = i := by simpa using hb
          rw [← hμ, h0, Nat.testBit_two_pow]
          simp only [decide_eq_true_eq]
          constructor
          · intro e; exact Fin.ext (by omega)
          · rintro rfl; exact hb
        · exact (h h0).elim
    rw [e1, e2, card_filter_add_card_filter_not]
  let f : ℕ → ℕ := fun i => if h : i < q then (A ⟨i,h⟩).card else 0
  have hf : ∀ i : Fin q, f i = (A i).card := fun i => by simp [f]
  let a := (List.range q).map f
  let c := (List.range q).map (sz acc)
  have ha : ∀ i : Fin q, a.getD i 0 = (A i).card := fun i => (getD_map_range q f i i.isLt).trans (hf i)
  have hcc : ∀ i : Fin q, c.getD i 0 = sz acc i := fun i => getD_map_range q _ i i.isLt
  have hpk : ∀ i : Fin q, a.getD i 0 - c.getD i 0 = k (2^(i:ℕ)) := by
    intro i
    rw [ha, hcc, ← hpriv, hszacc i]
    omega
  have hav : a ∈ vecs q := by
    apply vecs_mem q hq f
    · intro i hi
      have e := hf ⟨i,hi⟩
      have := hs ⟨i,hi⟩
      simp only at e
      omega
    · intro i hi
      have h1 := hsort ⟨i,by omega⟩ ⟨i+1,hi⟩ (by simp)
      have h2 := hszacc ⟨i,by omega⟩
      have h3 := hszacc ⟨i+1,hi⟩
      have h4 := hs ⟨i,by omega⟩
      have h5 := hs ⟨i+1,hi⟩
      have e1 := hf ⟨i,by omega⟩
      have e2 := hf ⟨i+1,hi⟩
      simp only at e1 e2
      omega
  have hok : okR q a c 100 = true := by
    apply okR_of q hq f (sz acc)
    · intro i hi
      have e := hf ⟨i,hi⟩
      have := hs ⟨i,hi⟩
      simp only at e
      omega
    · intro i hi
      have h2 := hszacc ⟨i,hi⟩
      have e1 := hf ⟨i,hi⟩
      have h4 := hc ⟨i,hi⟩
      simp only at e1 h2
      omega
    · intro i hi
      have h1 := hsort ⟨i,by omega⟩ ⟨i+1,hi⟩ (by simp)
      have h2 := hszacc ⟨i,by omega⟩
      have h3 := hszacc ⟨i+1,hi⟩
      have e1 := hf ⟨i,by omega⟩
      have e2 := hf ⟨i+1,hi⟩
      simp only at e1 e2 h2 h3
      omega
  -- the word has the right counts
  let W := (acc.reverse ++ singles a c q) ++ List.replicate (k 0) 0
  have hperm : (V.toList.map μ).Perm W := by
    rw [List.perm_iff_count]
    intro s
    have hL : (V.toList.map μ).count s = k s := by
      rw [List.count, List.countP_map, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (V.nodup_toList.filter _)]
      simp only [k]
      congr 1
      ext u
      simp
    rw [hL]
    simp only [W, List.count_append, List.count_replicate, count_singles]
    by_cases hlt : s < 2^q
    · rcases mask_cases q hq s hlt with rfl | ⟨i,hi,rfl⟩ | hm
      · have e1 : acc.reverse.count 0 = 0 := List.count_eq_zero.mpr (fun h => m0 ((memacc 0).mp h).1)
        have e2 : ∑ j ∈ Finset.range q, (if 0 = 2^j then a.getD j 0 - c.getD j 0 else 0) = 0 :=
          sum_eq_zero fun j _ => if_neg (Nat.two_pow_pos j).ne
        rw [e1, e2]; simp
      · have e1 : acc.reverse.count (2^i) = 0 := List.count_eq_zero.mpr (fun h => m1 i hi ((memacc _).mp h).1)
        have e2 : ∑ j ∈ Finset.range q, (if 2^i = 2^j then a.getD j 0 - c.getD j 0 else 0) = k (2^i) := by
          rw [Finset.sum_eq_single i]
          · rw [if_pos rfl]; exact hpk ⟨i,hi⟩
          · intro j _ hj
            exact if_neg (fun e => hj (Nat.pow_right_injective (le_refl 2) e).symm)
          · intro h; exact (h (Finset.mem_range.mpr hi)).elim
        rw [e1, e2]
        have : ¬ (0 = 2^i) := (Nat.two_pow_pos i).ne
        simp [this]
      · have e2 : ∑ j ∈ Finset.range q, (if s = 2^j then a.getD j 0 - c.getD j 0 else 0) = 0 :=
          sum_eq_zero fun j hj => if_neg (fun e : s = 2^j => m1 j (Finset.mem_range.mp hj) (e ▸ hm))
        have h0 : s ≠ 0 := fun e => m0 (e ▸ hm)
        rw [e2]
        have : (0 == s) = false := by simpa using h0.symm
        rw [this]
        by_cases hP : P s
        · have e1 : acc.reverse.count s = 1 := List.count_eq_one_of_mem hnod ((memacc s).mpr hP)
          have : 0 < k s := by
            obtain ⟨_,u,hu,e⟩ := hP
            exact card_pos.mpr ⟨u, mem_filter.mpr ⟨hu,e⟩⟩
          have := hk s hm
          simp only [e1]
          simp; omega
        · have e1 : acc.reverse.count s = 0 := List.count_eq_zero.mpr (fun h => hP ((memacc s).mp h))
          have : k s = 0 := by
            apply card_eq_zero.mpr
            apply filter_eq_empty_iff.mpr
            intro u hu e
            exact hP ⟨hm,u,hu,e⟩
          simp [e1, this]
    · have h0 : k s = 0 := by
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro u _ e
        exact hlt (e ▸ (hμ' u).1)
      have e1 : acc.reverse.count s = 0 := List.count_eq_zero.mpr (fun h => by
        obtain ⟨_,u,_,e⟩ := (memacc s).mp h
        exact hlt (e ▸ (hμ' u).1))
      have e2 : ∑ j ∈ Finset.range q, (if s = 2^j then a.getD j 0 - c.getD j 0 else 0) = 0 :=
        sum_eq_zero fun j hj => if_neg (fun e : s = 2^j => hlt (e ▸ Nat.pow_lt_pow_right (by norm_num) (Finset.mem_range.mp hj)))
      have : (0 == s) = false := by
        have : s ≠ 0 := by rintro rfl; exact hlt (by positivity)
        simpa using this.symm
      rw [e1, e2, h0, this]; simp
  have hlen : W.length = V.card := by rw [← hperm.length_eq]; simp
  let W0 := acc.reverse ++ singles a c q
  have hWW : W = W0 ++ List.replicate (k 0) 0 := rfl
  have hlen0 : k 0 + W0.length = V.card := by
    have h1 : W.length = W0.length + (List.replicate (k 0) 0).length := List.length_append (as := W0)
    rw [List.length_replicate] at h1
    omega
  have hcs : csl q = List.range q := csl_eq q hq
  have hwW := leaf_sound (csl q) q (vecs q) acc a c hleaf hav (by
      rw [hcs]
      exact List.map_congr_left fun i _ => (szR_eq i acc).symm) hok W0
      (by rw [singlesR_eq q hq f (sz acc)]) (k 0) (by
      have h2 := ha ⟨0, by omega⟩
      have h3 : a.headD 0 = a.getD 0 0 := by cases a <;> rfl
      simp only at h2
      rw [h3, h2, hlen0]
      omega)
  rw [← hWW] at hwW
  have hW32 : ∀ s ∈ W0, s < 32 := by
    intro s hs
    have hs' : s ∈ V.toList.map μ := hperm.symm.subset (List.mem_append_left _ hs)
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hs'
    exact h32 u
  have hgetW : ∀ x, W.getD x 0 = W0.getD x 0 := by
    intro x
    rw [hWW]
    by_cases hx : x < W0.length
    · rw [List.getD_append _ _ _ _ hx]
    · rw [List.getD_append_right _ _ _ _ (not_lt.mp hx), List.getD_eq_default _ _ (not_lt.mp hx)]
      simp [List.getD, List.getElem?_replicate]
      split_ifs <;> rfl
  have hW16 : W0.length ≤ 16 := by
    have h1 := hn
    have h2 := hs ⟨0, by omega⟩
    omega
  have hu0 : ∀ c x, x < 16 → ((inc0 W0 0).testBit (16*c+x) = true ↔ (W.getD x 0).testBit c = true) := by
    intro c x hx
    rw [inc0_spec W0 hW32 0 c x (by omega) hx, hgetW]
    simp
  obtain ⟨l,hl1,hl2⟩ : ∃ l : List α, l.Perm V.toList ∧ l.map μ = W := by
    have : ∀ (W : List ℕ) (l0 : List α), (l0.map μ).Perm W → ∃ l : List α, l.Perm l0 ∧ l.map μ = W := by
      intro W
      induction W with
      | nil => intro l0 h; exact ⟨[], by simpa using h⟩
      | cons s W ih =>
        intro l0 h
        have hs : s ∈ l0.map μ := h.symm.subset (by simp)
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
        have p1 := List.perm_cons_erase hu
        have p2 : ((l0.erase u).map μ).Perm W :=
          List.Perm.cons_inv (a := μ u) (((p1.map μ).symm).trans h)
        obtain ⟨l,h1,h2⟩ := ih _ p2
        exact ⟨u::l, (h1.cons u).trans p1.symm, by simp [h2]⟩
    exact this W V.toList hperm
  exact word_transport hq.2 (csl q) (fun c hc => by rw [hcs] at hc; exact List.mem_range.mp hc) A V
    μ (fun u => (hμ' u).1) hμ l (hl1.nodup_iff.mpr V.nodup_toList) (fun u => by
    rw [hl1.mem_iff, Finset.mem_toList]) a W hl2 (by simp [a]) (fun i => by have := hs i; omega) ha _ _ hu0
    (fun c x y hc hx hy h1 h2 => pair0_spec _ W0 0 c x y (Nat.zero_le _) hc hy
      (by rw [Nat.sub_zero, ← hgetW]; exact h1) ((hu0 c y hy).mpr h2)) hwW

end EFLPack

namespace EFLPack
open Finset
open scoped Classical

/-- reorder the blocks -/
theorem reindex {α : Type*} {q : ℕ} (A : Fin q → Finset α) (V : Finset α) (σ : Equiv.Perm (Fin q))
    (h : ∃ N, Pre (fun i => A (σ i)) V N ∧ Cov (fun i => A (σ i)) V N) : ∃ N, Pre A V N ∧ Cov A V N := by
  obtain ⟨N,g,hc⟩ := h
  refine ⟨fun c => N (σ.symm c), ⟨fun c => g.mem _, fun c => g.symm _, ?_, fun c => g.ne _, ?_, fun c => g.func _, ?_⟩, ?_⟩
  · intro c u v h
    simpa using g.avoid _ u v h
  · intro c u v h d
    simpa using g.free _ u v h (σ.symm d)
  · intro c d u v h h'
    exact σ.symm.injective (g.disj _ _ u v h h')
  · intro u hu
    refine (hc u hu).trans (Nat.add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · apply card_bij (fun c _ => σ c)
      · intro c hc; simpa using hc
      · intro c _ d _ e; exact σ.injective e
      · intro c hc; exact ⟨σ.symm c, by simpa using hc, by simp⟩
    · apply sum_bij (fun c _ => σ c)
      · intro c hc; simpa using hc
      · intro c _ d _ e; exact σ.injective e
      · intro c hc; exact ⟨σ.symm c, by simpa using hc, by simp⟩
      · intro c _; rfl

theorem base {α : Type*} {q : ℕ} (hq : 3 ≤ q ∧ q ≤ 5) (hall : all q = true)
    (A : Fin q → Finset α) (V : Finset α) (hV : ∀ i, A i ⊆ V)
    (hs : ∀ i, 3 ≤ (A i).card ∧ (A i).card ≤ q)
    (hl : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1)
    (hc : ∀ i, (A i).card ≤ 3 ∨ (A i).card + (priv A V i).card ≤ q + 1)
    (hn : ∃ i, V.card ≤ (A i).card + 2*q) : ∃ N, Pre A V N ∧ Cov A V N := by
  have hp : ∀ i, (priv A V i).card ≤ (A i).card := fun i => card_le_card fun u hu =>
    ((mem_filter.mp hu).2 i).mpr rfl
  let key : Fin q → ℕᵒᵈ := fun i => OrderDual.toDual (17*(A i).card - (priv A V i).card)
  let σ := Tuple.sort key
  have hm : Monotone (key ∘ σ) := Tuple.monotone_sort key
  have hsort : ∀ i j : Fin q, i ≤ j → 17*(A (σ j)).card - (priv A V (σ j)).card ≤
      17*(A (σ i)).card - (priv A V (σ i)).card := fun i j h => hm h
  have hpr : ∀ i, priv (fun i => A (σ i)) V i = priv A V (σ i) := by
    intro i
    ext u
    simp only [priv, mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h j
      have := h (σ.symm j)
      simp only [Equiv.apply_symm_apply] at this
      rw [this, Equiv.symm_apply_eq]
    · intro h j
      change u ∈ A (σ j) ↔ _
      rw [h, σ.injective.eq_iff]
  apply reindex A V σ
  apply base_sorted hq hall (fun i => A (σ i)) V (fun i => hV _) (fun i => hs _)
    (fun i j h => hl _ _ (fun e => h (σ.injective e))) (fun i => by rw [hpr]; exact hc _)
  · obtain ⟨i,hi⟩ := hn
    have h0 := hsort ⟨0, by omega⟩ (σ.symm i) (by simp [Fin.le_def])
    simp only [Equiv.apply_symm_apply] at h0
    have h1 := hp i
    have h2 := hp (σ ⟨0, by omega⟩)
    have h3 := hs i
    have h4 := hs (σ ⟨0, by omega⟩)
    change V.card ≤ (A (σ ⟨0, by omega⟩)).card + 2*q
    omega
  · intro i j h
    simp only [hpr]
    exact hsort i j h

end EFLPack

namespace EFLPack

/-- the check for five blocks -/
noncomputable def L5 : List ℕ → Bool := leaf (csl 5) 5 (vecs 5)

theorem go_step (L : List ℕ → Bool) (s : ℕ) (l acc : List ℕ) (h1 : go L l acc = true)
    (h2 : allR (compat s) acc = true → go L l (s::acc) = true) : go L (s::l) acc = true := by
  change and (go L l acc) (cond (allR (compat s) acc) (go L l (s::acc)) true) = true
  rw [h1]
  cases h : allR (compat s) acc with
  | true => exact h2 h
  | false => rfl

theorem all3 : all 3 = true := by decide +kernel
theorem all4 : all 4 = true := by decide +kernel

theorem p6 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [] = true := by decide +kernel
theorem p7 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9] = true := by decide +kernel
theorem p5 : go L5 [9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [] = true :=
  go_step L5 9 _ _ p6 (fun _ => p7)
theorem p9 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [7] = true := by decide +kernel
theorem p11 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,7] = true := by decide +kernel
theorem p12 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,7] = true := by decide +kernel
theorem p10 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,7] = true :=
  go_step L5 10 _ _ p11 (fun _ => p12)
theorem p8 : go L5 [9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [7] = true :=
  go_step L5 9 _ _ p9 (fun _ => p10)
theorem p4 : go L5 [7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [] = true :=
  go_step L5 7 _ _ p5 (fun _ => p8)
theorem p17 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6] = true := by decide +kernel
theorem p18 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [11,6] = true := by decide +kernel
theorem p16 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6] = true :=
  go_step L5 11 _ _ p17 (fun _ => p18)
theorem p19 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,6] = true := by decide +kernel
theorem p15 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6] = true :=
  go_step L5 10 _ _ p16 (fun _ => p19)
theorem p21 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6] = true := by decide +kernel
theorem p22 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,6] = true := by decide +kernel
theorem p20 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6] = true :=
  go_step L5 10 _ _ p21 (fun _ => p22)
theorem p14 : go L5 [9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6] = true :=
  go_step L5 9 _ _ p15 (fun _ => p20)
theorem p13 : go L5 [7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6] = true :=
  go_step L5 7 _ _ p14 (fun h => absurd h (by decide +kernel))
theorem p3 : go L5 [6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [] = true :=
  go_step L5 6 _ _ p4 (fun _ => p13)
theorem p28 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [5] = true := by decide +kernel
theorem p29 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [11,5] = true := by decide +kernel
theorem p27 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [5] = true :=
  go_step L5 11 _ _ p28 (fun _ => p29)
theorem p30 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,5] = true := by decide +kernel
theorem p26 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [5] = true :=
  go_step L5 10 _ _ p27 (fun _ => p30)
theorem p32 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,5] = true := by decide +kernel
theorem p33 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,5] = true := by decide +kernel
theorem p31 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,5] = true :=
  go_step L5 10 _ _ p32 (fun _ => p33)
theorem p25 : go L5 [9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [5] = true :=
  go_step L5 9 _ _ p26 (fun _ => p31)
theorem p24 : go L5 [7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [5] = true :=
  go_step L5 7 _ _ p25 (fun h => absurd h (by decide +kernel))
theorem p38 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6,5] = true := by decide +kernel
theorem p40 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [11,6,5] = true := by decide +kernel
theorem p41 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,11,6,5] = true := by decide +kernel
theorem p39 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [11,6,5] = true :=
  go_step L5 12 _ _ p40 (fun _ => p41)
theorem p37 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6,5] = true :=
  go_step L5 11 _ _ p38 (fun _ => p39)
theorem p42 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,6,5] = true := by decide +kernel
theorem p36 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6,5] = true :=
  go_step L5 10 _ _ p37 (fun _ => p42)
theorem p44 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,5] = true := by decide +kernel
theorem p52 : go L5 [19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,6,5] = true := by decide +kernel
theorem p53 : go L5 [19,20,21,22,23,24,25,26,27,28,29,30,31] [18,10,9,6,5] = true := by decide +kernel
theorem p51 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,6,5] = true :=
  go_step L5 18 _ _ p52 (fun _ => p53)
theorem p54 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [17,10,9,6,5] = true := by decide +kernel
theorem p50 : go L5 [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,6,5] = true :=
  go_step L5 17 _ _ p51 (fun _ => p54)
theorem p49 : go L5 [15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,6,5] = true :=
  go_step L5 15 _ _ p50 (fun h => absurd h (by decide +kernel))
theorem p48 : go L5 [14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,6,5] = true :=
  go_step L5 14 _ _ p49 (fun h => absurd h (by decide +kernel))
theorem p47 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,6,5] = true :=
  go_step L5 13 _ _ p48 (fun h => absurd h (by decide +kernel))
theorem p55 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,9,6,5] = true := by decide +kernel
theorem p46 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,6,5] = true :=
  go_step L5 12 _ _ p47 (fun _ => p55)
theorem p45 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,6,5] = true :=
  go_step L5 11 _ _ p46 (fun h => absurd h (by decide +kernel))
theorem p43 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,5] = true :=
  go_step L5 10 _ _ p44 (fun _ => p45)
theorem p35 : go L5 [9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6,5] = true :=
  go_step L5 9 _ _ p36 (fun _ => p43)
theorem p34 : go L5 [7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6,5] = true :=
  go_step L5 7 _ _ p35 (fun h => absurd h (by decide +kernel))
theorem p23 : go L5 [6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [5] = true :=
  go_step L5 6 _ _ p24 (fun _ => p34)
theorem p2 : go L5 [5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [] = true :=
  go_step L5 5 _ _ p3 (fun _ => p23)
theorem p63 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [3] = true := by decide +kernel
theorem p64 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,3] = true := by decide +kernel
theorem p62 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [3] = true :=
  go_step L5 12 _ _ p63 (fun _ => p64)
theorem p61 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [3] = true :=
  go_step L5 11 _ _ p62 (fun h => absurd h (by decide +kernel))
theorem p65 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,3] = true := by decide +kernel
theorem p60 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [3] = true :=
  go_step L5 10 _ _ p61 (fun _ => p65)
theorem p69 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,3] = true := by decide +kernel
theorem p70 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,9,3] = true := by decide +kernel
theorem p68 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,3] = true :=
  go_step L5 12 _ _ p69 (fun _ => p70)
theorem p67 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,3] = true :=
  go_step L5 11 _ _ p68 (fun h => absurd h (by decide +kernel))
theorem p71 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,3] = true := by decide +kernel
theorem p66 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,3] = true :=
  go_step L5 10 _ _ p67 (fun _ => p71)
theorem p59 : go L5 [9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [3] = true :=
  go_step L5 9 _ _ p60 (fun _ => p66)
theorem p58 : go L5 [7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [3] = true :=
  go_step L5 7 _ _ p59 (fun h => absurd h (by decide +kernel))
theorem p77 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6,3] = true := by decide +kernel
theorem p78 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,6,3] = true := by decide +kernel
theorem p76 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6,3] = true :=
  go_step L5 12 _ _ p77 (fun _ => p78)
theorem p75 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6,3] = true :=
  go_step L5 11 _ _ p76 (fun h => absurd h (by decide +kernel))
theorem p81 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,6,3] = true := by decide +kernel
theorem p82 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,6,3] = true := by decide +kernel
theorem p80 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,6,3] = true :=
  go_step L5 12 _ _ p81 (fun _ => p82)
theorem p79 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,6,3] = true :=
  go_step L5 11 _ _ p80 (fun h => absurd h (by decide +kernel))
theorem p74 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6,3] = true :=
  go_step L5 10 _ _ p75 (fun _ => p79)
theorem p90 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,3] = true := by decide +kernel
theorem p91 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [17,9,6,3] = true := by decide +kernel
theorem p89 : go L5 [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,3] = true :=
  go_step L5 17 _ _ p90 (fun _ => p91)
theorem p88 : go L5 [15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,3] = true :=
  go_step L5 15 _ _ p89 (fun h => absurd h (by decide +kernel))
theorem p87 : go L5 [14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,3] = true :=
  go_step L5 14 _ _ p88 (fun h => absurd h (by decide +kernel))
theorem p86 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,3] = true :=
  go_step L5 13 _ _ p87 (fun h => absurd h (by decide +kernel))
theorem p96 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,9,6,3] = true := by decide +kernel
theorem p97 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [17,12,9,6,3] = true := by decide +kernel
theorem p95 : go L5 [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,9,6,3] = true :=
  go_step L5 17 _ _ p96 (fun _ => p97)
theorem p94 : go L5 [15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,9,6,3] = true :=
  go_step L5 15 _ _ p95 (fun h => absurd h (by decide +kernel))
theorem p93 : go L5 [14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,9,6,3] = true :=
  go_step L5 14 _ _ p94 (fun h => absurd h (by decide +kernel))
theorem p92 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,9,6,3] = true :=
  go_step L5 13 _ _ p93 (fun h => absurd h (by decide +kernel))
theorem p85 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,3] = true :=
  go_step L5 12 _ _ p86 (fun _ => p92)
theorem p84 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,3] = true :=
  go_step L5 11 _ _ p85 (fun h => absurd h (by decide +kernel))
theorem p98 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,6,3] = true := by decide +kernel
theorem p83 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,3] = true :=
  go_step L5 10 _ _ p84 (fun _ => p98)
theorem p73 : go L5 [9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6,3] = true :=
  go_step L5 9 _ _ p74 (fun _ => p83)
theorem p72 : go L5 [7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6,3] = true :=
  go_step L5 7 _ _ p73 (fun h => absurd h (by decide +kernel))
theorem p57 : go L5 [6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [3] = true :=
  go_step L5 6 _ _ p58 (fun _ => p72)
theorem p107 : go L5 [15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [5,3] = true := by decide +kernel
theorem p108 : go L5 [15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [14,5,3] = true := by decide +kernel
theorem p106 : go L5 [14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [5,3] = true :=
  go_step L5 14 _ _ p107 (fun _ => p108)
theorem p105 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [5,3] = true :=
  go_step L5 13 _ _ p106 (fun h => absurd h (by decide +kernel))
theorem p109 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,5,3] = true := by decide +kernel
theorem p104 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [5,3] = true :=
  go_step L5 12 _ _ p105 (fun _ => p109)
theorem p103 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [5,3] = true :=
  go_step L5 11 _ _ p104 (fun h => absurd h (by decide +kernel))
theorem p112 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,5,3] = true := by decide +kernel
theorem p117 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,5,3] = true := by decide +kernel
theorem p118 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [17,12,10,5,3] = true := by decide +kernel
theorem p116 : go L5 [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,5,3] = true :=
  go_step L5 17 _ _ p117 (fun _ => p118)
theorem p115 : go L5 [15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,5,3] = true :=
  go_step L5 15 _ _ p116 (fun h => absurd h (by decide +kernel))
theorem p114 : go L5 [14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,5,3] = true :=
  go_step L5 14 _ _ p115 (fun h => absurd h (by decide +kernel))
theorem p113 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,5,3] = true :=
  go_step L5 13 _ _ p114 (fun h => absurd h (by decide +kernel))
theorem p111 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,5,3] = true :=
  go_step L5 12 _ _ p112 (fun _ => p113)
theorem p110 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,5,3] = true :=
  go_step L5 11 _ _ p111 (fun h => absurd h (by decide +kernel))
theorem p102 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [5,3] = true :=
  go_step L5 10 _ _ p103 (fun _ => p110)
theorem p126 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,5,3] = true := by decide +kernel
theorem p127 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [17,9,5,3] = true := by decide +kernel
theorem p125 : go L5 [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,5,3] = true :=
  go_step L5 17 _ _ p126 (fun _ => p127)
theorem p124 : go L5 [15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,5,3] = true :=
  go_step L5 15 _ _ p125 (fun h => absurd h (by decide +kernel))
theorem p130 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [14,9,5,3] = true := by decide +kernel
theorem p131 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [17,14,9,5,3] = true := by decide +kernel
theorem p129 : go L5 [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [14,9,5,3] = true :=
  go_step L5 17 _ _ p130 (fun _ => p131)
theorem p128 : go L5 [15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [14,9,5,3] = true :=
  go_step L5 15 _ _ p129 (fun h => absurd h (by decide +kernel))
theorem p123 : go L5 [14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,5,3] = true :=
  go_step L5 14 _ _ p124 (fun _ => p128)
theorem p122 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,5,3] = true :=
  go_step L5 13 _ _ p123 (fun h => absurd h (by decide +kernel))
theorem p132 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,9,5,3] = true := by decide +kernel
theorem p121 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,5,3] = true :=
  go_step L5 12 _ _ p122 (fun _ => p132)
theorem p120 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,5,3] = true :=
  go_step L5 11 _ _ p121 (fun h => absurd h (by decide +kernel))
theorem p139 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,5,3] = true := by decide +kernel
theorem p140 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [17,10,9,5,3] = true := by decide +kernel
theorem p138 : go L5 [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,5,3] = true :=
  go_step L5 17 _ _ p139 (fun _ => p140)
theorem p137 : go L5 [15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,5,3] = true :=
  go_step L5 15 _ _ p138 (fun h => absurd h (by decide +kernel))
theorem p136 : go L5 [14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,5,3] = true :=
  go_step L5 14 _ _ p137 (fun h => absurd h (by decide +kernel))
theorem p135 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,5,3] = true :=
  go_step L5 13 _ _ p136 (fun h => absurd h (by decide +kernel))
theorem p145 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,9,5,3] = true := by decide +kernel
theorem p146 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [17,12,10,9,5,3] = true := by decide +kernel
theorem p144 : go L5 [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,9,5,3] = true :=
  go_step L5 17 _ _ p145 (fun _ => p146)
theorem p143 : go L5 [15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,9,5,3] = true :=
  go_step L5 15 _ _ p144 (fun h => absurd h (by decide +kernel))
theorem p142 : go L5 [14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,9,5,3] = true :=
  go_step L5 14 _ _ p143 (fun h => absurd h (by decide +kernel))
theorem p141 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,9,5,3] = true :=
  go_step L5 13 _ _ p142 (fun h => absurd h (by decide +kernel))
theorem p134 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,5,3] = true :=
  go_step L5 12 _ _ p135 (fun _ => p141)
theorem p133 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,5,3] = true :=
  go_step L5 11 _ _ p134 (fun h => absurd h (by decide +kernel))
theorem p119 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,5,3] = true :=
  go_step L5 10 _ _ p120 (fun _ => p133)
theorem p101 : go L5 [9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [5,3] = true :=
  go_step L5 9 _ _ p102 (fun _ => p119)
theorem p100 : go L5 [7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [5,3] = true :=
  go_step L5 7 _ _ p101 (fun h => absurd h (by decide +kernel))
theorem p150 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6,5,3] = true := by decide +kernel
theorem p153 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,6,5,3] = true := by decide +kernel
theorem p154 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,6,5,3] = true := by decide +kernel
theorem p152 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,6,5,3] = true :=
  go_step L5 12 _ _ p153 (fun _ => p154)
theorem p151 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,6,5,3] = true :=
  go_step L5 11 _ _ p152 (fun h => absurd h (by decide +kernel))
theorem p149 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6,5,3] = true :=
  go_step L5 10 _ _ p150 (fun _ => p151)
theorem p162 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,5,3] = true := by decide +kernel
theorem p163 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [17,9,6,5,3] = true := by decide +kernel
theorem p161 : go L5 [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,5,3] = true :=
  go_step L5 17 _ _ p162 (fun _ => p163)
theorem p160 : go L5 [15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,5,3] = true :=
  go_step L5 15 _ _ p161 (fun h => absurd h (by decide +kernel))
theorem p159 : go L5 [14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,5,3] = true :=
  go_step L5 14 _ _ p160 (fun h => absurd h (by decide +kernel))
theorem p158 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,5,3] = true :=
  go_step L5 13 _ _ p159 (fun h => absurd h (by decide +kernel))
theorem p168 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,9,6,5,3] = true := by decide +kernel
theorem p170 : go L5 [19,20,21,22,23,24,25,26,27,28,29,30,31] [17,12,9,6,5,3] = true := by decide +kernel
theorem p171 : go L5 [19,20,21,22,23,24,25,26,27,28,29,30,31] [18,17,12,9,6,5,3] = true := by decide +kernel
theorem p169 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [17,12,9,6,5,3] = true :=
  go_step L5 18 _ _ p170 (fun _ => p171)
theorem p167 : go L5 [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,9,6,5,3] = true :=
  go_step L5 17 _ _ p168 (fun _ => p169)
theorem p166 : go L5 [15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,9,6,5,3] = true :=
  go_step L5 15 _ _ p167 (fun h => absurd h (by decide +kernel))
theorem p165 : go L5 [14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,9,6,5,3] = true :=
  go_step L5 14 _ _ p166 (fun h => absurd h (by decide +kernel))
theorem p164 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,9,6,5,3] = true :=
  go_step L5 13 _ _ p165 (fun h => absurd h (by decide +kernel))
theorem p157 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,5,3] = true :=
  go_step L5 12 _ _ p158 (fun _ => p164)
theorem p156 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,5,3] = true :=
  go_step L5 11 _ _ p157 (fun h => absurd h (by decide +kernel))
theorem p178 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,6,5,3] = true := by decide +kernel
theorem p182 : go L5 [21,22,23,24,25,26,27,28,29,30,31] [17,10,9,6,5,3] = true := by decide +kernel
theorem p183 : go L5 [21,22,23,24,25,26,27,28,29,30,31] [20,17,10,9,6,5,3] = true := by decide +kernel
theorem p181 : go L5 [20,21,22,23,24,25,26,27,28,29,30,31] [17,10,9,6,5,3] = true :=
  go_step L5 20 _ _ p182 (fun _ => p183)
theorem p180 : go L5 [19,20,21,22,23,24,25,26,27,28,29,30,31] [17,10,9,6,5,3] = true :=
  go_step L5 19 _ _ p181 (fun h => absurd h (by decide +kernel))
theorem p184 : go L5 [19,20,21,22,23,24,25,26,27,28,29,30,31] [18,17,10,9,6,5,3] = true := by decide +kernel
theorem p179 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [17,10,9,6,5,3] = true :=
  go_step L5 18 _ _ p180 (fun _ => p184)
theorem p177 : go L5 [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,6,5,3] = true :=
  go_step L5 17 _ _ p178 (fun _ => p179)
theorem p176 : go L5 [15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,6,5,3] = true :=
  go_step L5 15 _ _ p177 (fun h => absurd h (by decide +kernel))
theorem p175 : go L5 [14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,6,5,3] = true :=
  go_step L5 14 _ _ p176 (fun h => absurd h (by decide +kernel))
theorem p174 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,6,5,3] = true :=
  go_step L5 13 _ _ p175 (fun h => absurd h (by decide +kernel))
theorem p189 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,9,6,5,3] = true := by decide +kernel
theorem p191 : go L5 [19,20,21,22,23,24,25,26,27,28,29,30,31] [17,12,10,9,6,5,3] = true := by decide +kernel
theorem p192 : go L5 [19,20,21,22,23,24,25,26,27,28,29,30,31] [18,17,12,10,9,6,5,3] = true := by decide +kernel
theorem p190 : go L5 [18,19,20,21,22,23,24,25,26,27,28,29,30,31] [17,12,10,9,6,5,3] = true :=
  go_step L5 18 _ _ p191 (fun _ => p192)
theorem p188 : go L5 [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,9,6,5,3] = true :=
  go_step L5 17 _ _ p189 (fun _ => p190)
theorem p187 : go L5 [15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,9,6,5,3] = true :=
  go_step L5 15 _ _ p188 (fun h => absurd h (by decide +kernel))
theorem p186 : go L5 [14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,9,6,5,3] = true :=
  go_step L5 14 _ _ p187 (fun h => absurd h (by decide +kernel))
theorem p185 : go L5 [13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [12,10,9,6,5,3] = true :=
  go_step L5 13 _ _ p186 (fun h => absurd h (by decide +kernel))
theorem p173 : go L5 [12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,6,5,3] = true :=
  go_step L5 12 _ _ p174 (fun _ => p185)
theorem p172 : go L5 [11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [10,9,6,5,3] = true :=
  go_step L5 11 _ _ p173 (fun h => absurd h (by decide +kernel))
theorem p155 : go L5 [10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [9,6,5,3] = true :=
  go_step L5 10 _ _ p156 (fun _ => p172)
theorem p148 : go L5 [9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6,5,3] = true :=
  go_step L5 9 _ _ p149 (fun _ => p155)
theorem p147 : go L5 [7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [6,5,3] = true :=
  go_step L5 7 _ _ p148 (fun h => absurd h (by decide +kernel))
theorem p99 : go L5 [6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [5,3] = true :=
  go_step L5 6 _ _ p100 (fun _ => p147)
theorem p56 : go L5 [5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [3] = true :=
  go_step L5 5 _ _ p57 (fun _ => p99)
theorem p1 : go L5 [3,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] [] = true :=
  go_step L5 3 _ _ p2 (fun _ => p56)

theorem all_ok : ∀ q, 3 ≤ q ∧ q ≤ 5 → all q = true := by
  rintro q ⟨h1,h2⟩
  interval_cases q
  · exact all3
  · exact all4
  · exact p1

end EFLPack

namespace EFLPack
open Finset
open scoped Classical

theorem shared_le {α : Type*} {q : ℕ} (A : Fin q → Finset α) (V : Finset α) (hV : ∀ i, A i ⊆ V)
    (hl : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) (i : Fin q) :
    (A i).card + 1 ≤ (priv A V i).card + q := by
  have h1 : (A i).card ≤ (priv A V i).card + ((A i).filter (fun u => ∃ j, j ≠ i ∧ u ∈ A j)).card := by
    refine le_trans (card_le_card ?_) (card_union_le ..)
    intro u hu
    by_cases h : ∃ j, j ≠ i ∧ u ∈ A j
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,h⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨hV i hu, fun j => ⟨fun hj => ?_, fun e => e ▸ hu⟩⟩)
      by_contra hne
      exact h ⟨j,hne,hj⟩
  have h2 : ((A i).filter (fun u => ∃ j, j ≠ i ∧ u ∈ A j)).card ≤ (univ.erase i).card := by
    have ch : ∀ u : α, ∃ j : Fin q, (∃ j, j ≠ i ∧ u ∈ A j) → j ≠ i ∧ u ∈ A j := by
      intro u
      by_cases h : ∃ j, j ≠ i ∧ u ∈ A j
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨i, fun h' => (h h').elim⟩
    choose f hf using ch
    apply card_le_card_of_injOn f
    · intro u hu
      exact mem_coe.mpr (mem_erase.mpr ⟨(hf u (mem_filter.mp hu).2).1, mem_univ _⟩)
    · intro u hu v hv e
      have a := hf u (mem_filter.mp hu).2
      have b := hf v (mem_filter.mp hv).2
      rw [e] at a
      exact card_le_one.mp (hl i (f v) b.1.symm) u (mem_inter.mpr ⟨(mem_filter.mp hu).1, a.2⟩) v
        (mem_inter.mpr ⟨(mem_filter.mp hv).1, b.2⟩)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h2
  have := i.isLt
  omega

theorem exists_matchings {α : Type*} {q : ℕ} (hq : 3 ≤ q ∧ q ≤ 5) (hall : all q = true) :
    ∀ (k : ℕ) (V : Finset α) (A : Fin q → Finset α), V.card = k → (∀ i, A i ⊆ V) →
    (∀ i, 3 ≤ (A i).card) → (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) →
    (∃ i, V.card ≤ (A i).card + 2*q) → ∃ N, Pre A V N ∧ Cov A V N := by
  intro k
  induction k with
  | zero =>
    intro V A hk hV hs _ _
    have := card_le_card (hV ⟨0, by omega⟩)
    have := hs ⟨0, by omega⟩
    omega
  | succ k ih =>
    intro V A hk hV hs hl hn
    by_cases h : ∃ i, 4 ≤ (A i).card ∧ q + 1 - (A i).card < (priv A V i).card
    · obtain ⟨i,h4,hp⟩ := h
      obtain ⟨z,hz⟩ : (priv A V i).Nonempty := card_pos.mp (by omega)
      obtain ⟨hzV,hzA⟩ := mem_filter.mp hz
      have hci : ((A i).erase z).card = (A i).card - 1 := card_erase_of_mem ((hzA i).mpr rfl)
      have hcj : ∀ j, j ≠ i → (A j).erase z = A j := fun j hj => erase_eq_of_notMem (fun h => hj ((hzA j).mp h))
      have hge : ∀ j, (A j).card - 1 ≤ ((A j).erase z).card := fun j => pred_card_le_card_erase
      have hVc : (V.erase z).card = k := by rw [card_erase_of_mem hzV, hk]; rfl
      obtain ⟨N,g,hc⟩ := ih (V.erase z) (fun j => (A j).erase z) hVc (fun j => erase_subset_erase _ (hV j))
        (by
          intro j
          by_cases hj : j = i
          · subst hj; rw [hci]; omega
          · rw [hcj j hj]; exact hs j)
        (fun j j' hne => (card_le_card (inter_subset_inter (erase_subset _ _) (erase_subset _ _))).trans (hl j j' hne))
        (by
          obtain ⟨j,hj⟩ := hn
          refine ⟨j, ?_⟩
          have := hge j
          have := hs j
          omega)
      exact grow A V hq.2 i z hzV hzA h4 hV hp N g hc
    · push Not at h
      apply base hq hall A V hV _ hl _ hn
      · intro i
        refine ⟨hs i, ?_⟩
        by_contra hgt
        have h1 := h i (by omega)
        have h2 := shared_le A V hV hl i
        omega
      · intro i
        by_cases h4 : 4 ≤ (A i).card
        · right
          have h1 := h i h4
          have h2 := shared_le A V hV hl i
          have h3 := hs i
          omega
        · left; omega

theorem solve (hall : ∀ q, 3 ≤ q ∧ q ≤ 5 → all q = true) : OMA.R_Erdos19_erdos_19_R2_H1_R2.H2 := by
  intro n D b hs hl hb _ h3 h5 _ hn _
  have hq : 3 ≤ D.card ∧ D.card ≤ 5 := ⟨h3,h5⟩
  let e : D ≃ Fin D.card := D.equivFin
  let A : Fin D.card → Finset (Fin n) := fun i => (e.symm i).val
  have hA : ∀ i, A i ∈ D := fun i => (e.symm i).property
  have hAl : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1 := by
    intro i j hij
    exact hl _ (hA i) _ (hA j) (fun h => hij (e.symm.injective (Subtype.ext h)))
  have hAb : A (e ⟨b,hb⟩) = b := by simp [A]
  obtain ⟨N,g,hc⟩ := exists_matchings hq (hall _ hq) _ univ A rfl (fun _ => subset_univ _)
    (fun i => hs _ (hA i)) (fun i j h => by convert hAl i j h) ⟨e ⟨b,hb⟩, by
      rw [hAb, card_univ, Fintype.card_fin]
      omega⟩
  refine finish D A ?_ ⟨e ⟨b,hb⟩, ?_⟩ hAl N ⟨g.symm, g.avoid, g.ne, g.free, g.func, g.disj, fun u => by convert hc u (mem_univ _)⟩
  · intro a
    constructor
    · intro ha
      exact ⟨e ⟨a,ha⟩, by simp [A]⟩
    · rintro ⟨i,rfl⟩
      exact hA i
  · rw [hAb]
    have := hs b hb
    exact card_pos.mp (by omega)

end EFLPack

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H1_R2.H2 := EFLPack.solve EFLPack.all_ok
