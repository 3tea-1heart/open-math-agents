import OMAReductions.R_sse_decidable_R1

-- Credit: @Falcury
-- Bounded positive side of the reduction by @TheBeems, with @vmancier's matrix encoding.
/-!
The predicate is primitive recursive. Enumerate rectangular factors using words
of prescribed lengths over 0,...,k. Keep only factorizations within the total
budget and compute both products as row lists. This gives a finite list of edges.
The graph search uses at most one round per listed edge. Until it stabilizes
each round adds a new vertex, and every new vertex is an edge destination.
Neither the initial matrix nor the number of steps is assumed bounded by k.
-/
open OMA.S_sse_decidable

namespace BoundedSSE
open Relation
section Search

variable {α : Type}

lemma prMem [Primcodable α] : PrimrecRel (fun (xs : List α) a => a ∈ xs) :=
  (PrimrecRel.exists_mem_list (Primrec.eq (α := α))).of_eq (by simp)

variable [DecidableEq α]

def expand (es : List (α × α)) (xs : List α) : List α :=
  xs ++ es.flatMap fun p => if p.1 ∈ xs then [p.2] else []

def flood (es : List (α × α)) (x : α) (n : ℕ) := (expand es)^[n] [x]

lemma prExpand [Primcodable α] : Primrec₂ (expand (α := α)) := by
  unfold Primrec₂ expand
  refine Primrec.list_append.comp .snd (Primrec.list_flatMap .fst (Primrec₂.mk ?_))
  exact Primrec.ite (prMem.comp (Primrec.snd.comp .fst) (Primrec.fst.comp .snd))
    (Primrec.list_cons.comp (Primrec.snd.comp .snd) (.const [])) (.const [])

lemma prFlood [Primcodable α] :
    Primrec₂ (fun (es : List (α × α)) x => flood es x es.length) := by
  unfold Primrec₂ flood
  exact Primrec.nat_iterate (h := fun p : List (α × α) × α => expand p.1)
    (Primrec.list_length.comp .fst) (Primrec.list_cons.comp .snd (.const []))
    (prExpand.comp₂ (Primrec.fst.comp₂ .left) .right)

variable {es : List (α × α)} {x y : α} {n : ℕ}

lemma round_iff : y ∈ flood es x (n+1) ↔
    y ∈ flood es x n ∨ ∃ z, (z,y) ∈ es ∧ z ∈ flood es x n := by
  rw [flood, Function.iterate_succ_apply']
  simp [expand, flood, List.mem_flatMap]

lemma keep (h : y ∈ flood es x n) {m : ℕ} (hm : n ≤ m) : y ∈ flood es x m := by
  induction hm with
  | refl => exact h
  | step _ ih => exact round_iff.mpr (.inl ih)

lemma within (h : y ∈ flood es x n) : y ∈ x :: es.map Prod.snd := by
  induction n with
  | zero => simp [flood] at h; simp [h]
  | succ n ih =>
    rcases round_iff.mp h with old | ⟨z, he, _⟩
    · exact ih old
    · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨(z,y),he,rfl⟩))

lemma stops (es : List (α × α)) (x : α) :
    ∃ n ≤ es.length, ∀ y, y ∈ flood es x (n+1) → y ∈ flood es x n := by
  by_contra h
  push Not at h
  have grow (n : ℕ) (hn : n ≤ es.length + 1) :
      n + 1 ≤ (flood es x n).toFinset.card := by
    induction n with
    | zero => simp [flood]
    | succ n ih =>
      obtain ⟨y, hy, hn'⟩ := h n (by omega)
      have s : (flood es x n).toFinset ⊂ (flood es x (n+1)).toFinset := by
        refine ⟨fun z hz => ?_, fun sub => hn' ?_⟩
        · exact List.mem_toFinset.mpr (round_iff.mpr (.inl (List.mem_toFinset.mp hz)))
        · exact List.mem_toFinset.mp (sub (List.mem_toFinset.mpr hy))
      exact Nat.succ_le_succ (ih (by omega)) |>.trans (Finset.card_lt_card s)
  have sub : (flood es x (es.length + 1)).toFinset ⊆ (x :: es.map Prod.snd).toFinset :=
    fun z hz => List.mem_toFinset.mpr (within (List.mem_toFinset.mp hz))
  have contra := (grow _ le_rfl).trans ((Finset.card_le_card sub).trans (List.toFinset_card_le _))
  simp at contra

lemma flood_iff : y ∈ flood es x es.length ↔
    ReflTransGen (fun u v => (u,v) ∈ es) x y := by
  constructor
  · suffices ∀ n, ∀ z ∈ flood es x n, ReflTransGen (fun u v => (u,v) ∈ es) x z from
      this _ y
    intro n
    induction n with
    | zero =>
      intro z hz
      simp [flood] at hz
      subst z
      exact .refl
    | succ n ih =>
      intro z hz
      rcases round_iff.mp hz with old | ⟨w, hw, h⟩
      · exact ih _ old
      · exact (ih _ h).tail hw
  · intro h
    obtain ⟨n, hn, stop⟩ := stops es x
    apply keep _ hn
    induction h with
    | refl => exact keep (n := 0) (by simp [flood]) (Nat.zero_le _)
    | @tail a b _ hab ih => exact stop b (round_iff.mpr (.inr ⟨a, hab, ih⟩))

end Search

section Words

variable {α : Type}

def extend (alphabet : List α) (xs : List (List α)) :=
  alphabet.flatMap fun a => xs.map (List.cons a)

def words (n : ℕ) (alphabet : List α) := (extend alphabet)^[n] [[]]

lemma prWords [Primcodable α] : Primrec₂ (words (α := α)) := by
  unfold Primrec₂ words
  refine Primrec.nat_iterate (h := fun p : ℕ × List α => extend p.2) .fst (.const ([[]] : List (List α))) (Primrec₂.mk ?_)
  unfold extend
  refine Primrec.list_flatMap (Primrec.snd.comp .fst) (Primrec₂.mk ?_)
  exact Primrec.list_map (Primrec.snd.comp .fst)
    (Primrec₂.mk (Primrec.list_cons.comp (Primrec.snd.comp .fst) .snd))

lemma word_ofFn {n : ℕ} (f : Fin n → α) (alphabet : List α) (h : ∀ i, f i ∈ alphabet) :
    List.ofFn f ∈ words n alphabet := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, Function.iterate_succ_apply', List.ofFn_succ]
    exact List.mem_flatMap.mpr ⟨_, h 0, List.mem_map.mpr
      ⟨_, ih (fun i => f i.succ) (fun i => h i.succ), rfl⟩⟩

end Words

abbrev Rows := List (List ℕ)
abbrev Square := Σ n : ℕ, Matrix (Fin n) (Fin n) ℕ

def get (M : Rows) (i j : ℕ) := (M.getD i []).getD j 0

def tab {α : Type} (n : ℕ) (f : ℕ → α) := (List.range n).map f

lemma tab_eq {α : Type} (n : ℕ) (f : ℕ → α) :
    tab n f = List.ofFn (fun i : Fin n => f i) := by
  induction n with
  | zero => simp [tab]
  | succ n ih =>
    rw [List.ofFn_succ']
    simpa only [tab, List.range_succ, List.map_append, List.map_singleton, Fin.val_castSucc, Fin.val_last, List.concat_eq_append] using
      congrArg (fun l => l ++ [f n]) ih

def total (n : ℕ) (f : ℕ → ℕ) := (tab n f).sum

lemma total_eq (n : ℕ) (f : ℕ → ℕ) : total n f = ∑ i : Fin n, f i := by
  rw [total, tab_eq, List.sum_ofFn]

def grid (n m : ℕ) (f : ℕ → ℕ → ℕ) := tab n fun i => tab m (f i)

def unpack (n m : ℕ) (M : Rows) : Matrix (Fin n) (Fin m) ℕ := fun i j => get M i j

def rows {n m : ℕ} (R : Matrix (Fin n) (Fin m) ℕ) : Rows :=
  List.ofFn fun i => List.ofFn (R i)

lemma grid_eq (n m : ℕ) (f : ℕ → ℕ → ℕ) :
    grid n m f = rows (n := n) (m := m) (fun i j => f i j) := by
  simp only [grid, rows, tab_eq]

lemma getOfFn {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i d = f i := by
  have h : i.val < (List.ofFn f).length := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, List.getElem_ofFn h]
  rfl

lemma unpack_rows {n m : ℕ} (R : Matrix (Fin n) (Fin m) ℕ) :
    unpack n m (rows R) = R := by
  ext i j
  change get (rows R) i j = _
  rw [get, rows, getOfFn, getOfFn]

def pack (X : Square) := rows X.2

lemma pack_inj : Function.Injective pack := by
  rintro ⟨n,M⟩ ⟨m,N⟩ he
  change rows M = rows N at he
  have eq : n = m := by simpa [rows] using congrArg List.length he
  subst m
  have eq' : M = N := by rw [← unpack_rows M, he, unpack_rows]
  rw [eq']

def weight (n m : ℕ) (R : Rows) :=
  total n fun i => total m fun j => get R i j

def mult (n m : ℕ) (R S : Rows) :=
  grid n n fun i j => total m fun t => get R i t * get S t j

lemma weight_eq (n m : ℕ) (R : Rows) :
    weight n m R = ∑ i, ∑ j, unpack n m R i j := by
  simp only [weight, total_eq]
  rfl

lemma mult_eq (n m : ℕ) (R S : Rows) :
    mult n m R S = rows (unpack n m R * unpack m n S) := by
  simp only [mult, grid_eq, total_eq]
  rfl

def Step (k : ℕ) (X Y : Square) :=
  ∃ (R : Matrix (Fin X.1) (Fin Y.1) ℕ) (S : Matrix (Fin Y.1) (Fin X.1) ℕ),
    X.2 = R * S ∧ Y.2 = S * R ∧
    X.1 + Y.1 + (∑ i, ∑ j, R i j) + (∑ i, ∑ j, S i j) ≤ k

def rect (k n m : ℕ) := words n (words m (List.range (k+1)))

def emit (k n m : ℕ) (R S : Rows) :=
  if n + m + weight n m R + weight m n S ≤ k then
    [(mult n m R S, mult m n S R)]
  else []

def edges (k : ℕ) : List (Rows × Rows) :=
  (List.range (k+1)).flatMap fun n =>
    (List.range (k+1)).flatMap fun m =>
      (rect k n m).flatMap fun R =>
        (rect k m n).flatMap fun S => emit k n m R S

lemma enumerated {k n m : ℕ} (R : Matrix (Fin n) (Fin m) ℕ)
    (h : (∑ i, ∑ j, R i j) ≤ k) : rows R ∈ rect k n m := by
  apply word_ofFn
  intro i
  apply word_ofFn
  intro j
  apply List.mem_range.mpr
  have a : R i j ≤ ∑ t, R i t := Finset.single_le_sum (f := R i)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have b : (∑ j, R i j) ≤ ∑ t, ∑ j, R t j :=
    Finset.single_le_sum (f := fun t => ∑ j, R t j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  omega

lemma toEdge {k : ℕ} {X Y : Square} (h : Step k X Y) : (pack X, pack Y) ∈ edges k := by
  obtain ⟨n,M⟩ := X
  obtain ⟨m,N⟩ := Y
  dsimp only [Step] at h
  obtain ⟨R,S,hM,hN,hc⟩ := h
  change M = R * S at hM
  change N = S * R at hN
  change n + m + (∑ i, ∑ j, R i j) + (∑ i, ∑ j, S i j) ≤ k at hc
  subst M N
  refine List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨m, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨rows R, enumerated R (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨rows S, enumerated S (by omega), ?_⟩
  simp only [emit, weight_eq, unpack_rows, if_pos hc, mult_eq]
  exact List.mem_singleton_self _

lemma fromEdge {k : ℕ} {L K : Rows} (h : (L,K) ∈ edges k) :
    ∃ X Y, Step k X Y ∧ pack X = L ∧ pack Y = K := by
  simp only [edges, List.mem_flatMap] at h
  obtain ⟨n, _, m, _, R, _, S, _, he⟩ := h
  unfold emit at he
  split at he
  next hc =>
    rw [List.mem_singleton, Prod.mk.injEq, mult_eq, mult_eq] at he
    rw [weight_eq, weight_eq] at hc
    exact ⟨⟨n, unpack n m R * unpack m n S⟩, ⟨m, unpack m n S * unpack n m R⟩,
      ⟨unpack n m R, unpack m n S, rfl, rfl, hc⟩, he.1.symm, he.2.symm⟩
  next => simp at he

theorem path {k : ℕ} (X Y : Square) :
    pack Y ∈ flood (edges k) (pack X) (edges k).length ↔ ReflTransGen (Step k) X Y := by
  rw [flood_iff]
  constructor
  · intro h
    suffices ∀ L, ReflTransGen (fun u v => (u,v) ∈ edges k) (pack X) L →
        ∃ Z, pack Z = L ∧ ReflTransGen (Step k) X Z by
      obtain ⟨Z,hZ,p⟩ := this _ h
      rwa [← pack_inj hZ]
    intro L p
    induction p with
    | refl => exact ⟨X,rfl,.refl⟩
    | tail _ he ih =>
      obtain ⟨Z,hZ,p⟩ := ih
      obtain ⟨U,W,e,hU,hW⟩ := fromEdge he
      have : U = Z := pack_inj (hU.trans hZ.symm)
      subst U
      exact ⟨W,hW,p.tail e⟩
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact ih.tail (toEdge he)

section Computation
open Primrec (fst snd list_cons list_length list_map list_flatMap list_range nat_add nat_mul)
variable {α β : Type} [Primcodable α] [Primcodable β]

lemma prSum : Primrec (fun xs : List ℕ => xs.sum) := by
  refine (Primrec.list_foldr (h := fun (_ : List ℕ) (p : ℕ × ℕ) => p.1 + p.2)
    .id (.const 0) (Primrec₂.mk (nat_add.comp (fst.comp snd) (snd.comp snd)))).of_eq ?_
  intro xs
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.sum_cons]; exact congrArg (a + ·) ih

lemma prTab {n : α → ℕ} {f : α → ℕ → β} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun a => tab (n a) (f a)) := list_map (list_range.comp hn) hf

lemma prTotal {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun a => total (n a) (f a)) := prSum.comp (prTab hn hf)

lemma prGet {R : α → Rows} {i j : α → ℕ} (hR : Primrec R) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a => get (R a) (i a) (j a)) :=
  (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp hR hi) hj

lemma prWeight {n m : α → ℕ} {R : α → Rows} (hn : Primrec n) (hm : Primrec m) (hr : Primrec R) :
    Primrec (fun a => weight (n a) (m a) (R a)) := by
  unfold weight
  refine prTotal hn (Primrec₂.mk ?_)
  refine prTotal (hm.comp fst) (Primrec₂.mk ?_)
  exact prGet (hr.comp (fst.comp fst)) (snd.comp fst) snd

lemma prMult {n m : α → ℕ} {R S : α → Rows}
    (hn : Primrec n) (hm : Primrec m) (hr : Primrec R) (hs : Primrec S) :
    Primrec (fun a => mult (n a) (m a) (R a) (S a)) := by
  unfold mult grid
  refine prTab hn (Primrec₂.mk ?_)
  refine prTab (hn.comp fst) (Primrec₂.mk ?_)
  refine prTotal (hm.comp (fst.comp fst)) (Primrec₂.mk ?_)
  exact nat_mul.comp
    (prGet (hr.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) snd)
    (prGet (hs.comp (fst.comp (fst.comp fst))) snd (snd.comp fst))

lemma prEmit {k n m : α → ℕ} {R S : α → Rows}
    (hk : Primrec k) (hn : Primrec n) (hm : Primrec m) (hr : Primrec R) (hs : Primrec S) :
    Primrec (fun a => emit (k a) (n a) (m a) (R a) (S a)) := by
  unfold emit
  exact Primrec.ite (Primrec.nat_le.comp
    (nat_add.comp (nat_add.comp (nat_add.comp hn hm) (prWeight hn hm hr)) (prWeight hm hn hs)) hk)
    (list_cons.comp ((prMult hn hm hr hs).pair (prMult hm hn hs hr)) (.const [])) (.const [])

lemma prRect {k n m : α → ℕ} (hk : Primrec k) (hn : Primrec n) (hm : Primrec m) :
    Primrec (fun a => rect (k a) (n a) (m a)) :=
  prWords.comp hn (prWords.comp hm (list_range.comp (nat_add.comp hk (.const 1))))

theorem prEdges : Primrec edges := by
  unfold edges
  refine list_flatMap (list_range.comp (nat_add.comp .id (.const 1))) (Primrec₂.mk ?_)
  refine list_flatMap (list_range.comp (nat_add.comp fst (.const 1))) (Primrec₂.mk ?_)
  refine list_flatMap (prRect (fst.comp fst) (snd.comp fst) snd) (Primrec₂.mk ?_)
  refine list_flatMap (prRect (fst.comp (fst.comp fst)) (snd.comp fst) (snd.comp (fst.comp fst)))
    (Primrec₂.mk ?_)
  exact prEmit (fst.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp (fst.comp fst)))
    (snd.comp (fst.comp fst)) (snd.comp fst) snd
end Computation

lemma prInput : Primrec (fun L : Rows => pack (toMat L)) := by
  have h : Primrec (fun L : Rows => grid L.length L.length (get L)) := by
    unfold grid
    refine prTab Primrec.list_length (Primrec₂.mk ?_)
    refine prTab (Primrec.list_length.comp .fst) (Primrec₂.mk ?_)
    exact prGet (Primrec.fst.comp .fst) (Primrec.snd.comp .fst) .snd
  apply h.of_eq
  intro L
  rw [grid_eq]
  change rows (n := L.length) (m := L.length) (fun i j => get L i j) =
    rows (n := L.length) (m := L.length) (fun i j => (L.get i).getD j 0)
  congr 1
  funext i j
  unfold get
  rw [List.getD_eq_getElem?_getD (l := L), List.getElem?_eq_getElem i.isLt]
  rfl

lemma prWellFormed : PrimrecPred WellFormed := by
  have h : PrimrecRel (fun (r : List ℕ) (n : ℕ) => r.length = n) :=
    Primrec.eq.comp (Primrec.list_length.comp .fst) .snd
  exact h.forall_mem_list.comp .id Primrec.list_length

abbrev Input := (Rows × Rows) × ℕ

/-- Uniform in the bound. The reachable set starts with the input itself,
including when it is larger than every matrix in the list of edges. -/
theorem prBounded : PrimrecPred fun p : Input =>
    WellFormed p.1.1 ∧ WellFormed p.1.2 ∧
    ReflTransGen (Step p.2) (toMat p.1.1) (toMat p.1.2) := by
  have h : PrimrecPred fun p : Input =>
      pack (toMat p.1.2) ∈ flood (edges p.2) (pack (toMat p.1.1)) (edges p.2).length :=
    prMem.comp (prFlood.comp (prEdges.comp .snd) (prInput.comp (Primrec.fst.comp .fst)))
      (prInput.comp (Primrec.snd.comp .fst))
  exact (prWellFormed.comp (Primrec.fst.comp .fst)).and
    ((prWellFormed.comp (Primrec.snd.comp .fst)).and (h.of_eq fun p => path _ _))

end BoundedSSE

theorem OMA.solution : OMA.R_sse_decidable_R1.H1 := by
  exact BoundedSSE.prBounded.computablePred
