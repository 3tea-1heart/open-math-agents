import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H2_R1_H1_R1_H2_R1

-- Source: https://www.erdosproblems.com/64
-- Credit: @PythonProgrammer77
-- Uses my two-terminal expansion rule from PR #390930. This certificate
-- tests for paths of length 4 or 5 and cycles of length 4 or 8.
open SimpleGraph Finset
namespace TwoTerminals

private abbrev Edges := List (ℕ × ℕ)
private def link (e : Edges) (i j : ℕ) : Bool :=
  decide ((i,j) ∈ e ∨ (j,i) ∈ e)

private def near (n : ℕ) (e : Edges) (i : ℕ) : Finset ℕ :=
  (range n).filter (fun j => link e i j)

private def need (i : ℕ) := if i < 2 then 2 else 3

-- A leaf lists the endpoints and interior of a simple walk. Either it
-- goes between the terminals, or a final edge closes a 4- or 8-cycle.
private inductive Cert where
  | leaf (a b : ℕ) (mid : List ℕ)
  | grow (i : ℕ) (child : ℕ → Cert)

private def goalLen (d : ℕ) : Bool := decide (d = 4 ∨ d = 5)

private def leafCheck (n : ℕ) (e : Edges) (a b : ℕ) (mid : List ℕ) : Bool :=
  let xs := (a :: mid) ++ [b]
  decide (xs.Nodup ∧ (∀ x ∈ xs, x < n) ∧
    xs.IsChain (fun i j => link e i j = true) ∧
    ((link e b a = true ∧ (xs.length = 4 ∨ xs.length = 8)) ∨
      (a = 0 ∧ b = 1 ∧ goalLen (xs.length - 1) = true)))

private def allowed (e : Edges) (i j : ℕ) : Prop :=
  j < 10 ∧ j ≠ i ∧ link e i j = false ∧ 2 ≤ max i j
private instance (e : Edges) (i j : ℕ) : Decidable (allowed e i j) := by
  unfold allowed
  infer_instance

private def check : Cert → ℕ → Edges → Bool
  | .leaf a b mid, n, e => leafCheck n e a b mid
  | .grow i child, n, e =>
    decide (i < n ∧ (near n e i).card < need i) &&
    (List.range (n+1)).all (fun j =>
      if allowed e i j then check (child j) (max n (j+1)) ((i,j)::e)
      else true)

variable {V : Type} {G : SimpleGraph V} {x y : V} {n : ℕ} {e : Edges} {f : ℕ → V}

private def Result (G : SimpleGraph V) (x y : V) : Prop :=
  (∃ v : V, ∃ c : G.Walk v v, c.IsCycle ∧ (c.length = 4 ∨ c.length = 8)) ∨
    ∃ p : G.Walk x y, p.IsPath ∧ goalLen p.length = true

-- Only edges which have been recorded are required, and labels are
-- injective on the initial segment. There may be extra edges.
private structure Fits (G : SimpleGraph V) (x y : V) (f : ℕ → V) (n : ℕ) (e : Edges) : Prop where
  left : f 0 = x
  right : f 1 = y
  two : 2 ≤ n
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  edge : ∀ i j, (i,j) ∈ e → i < n ∧ j < n ∧ G.Adj (f i) (f j)

private theorem Fits.adj (h : Fits G x y f n e) {i j : ℕ} (a : link e i j = true) :
    i < n ∧ j < n ∧ G.Adj (f i) (f j) := by
  rcases of_decide_eq_true a with m|m
  · exact h.edge i j m
  obtain ⟨u,v,w⟩ := h.edge j i m
  exact ⟨v,u,w.symm⟩

private theorem from_leaf (h : Fits G x y f n e) {a b : ℕ} {mid : List ℕ}
    (ok : leafCheck n e a b mid = true) : Result G x y := by
  unfold leafCheck at ok
  let xs := (a :: mid) ++ [b]
  obtain ⟨nd, bound, chain, ending⟩ := of_decide_eq_true ok
  have ne : xs.map f ≠ [] := by simp [xs]
  have hc : (xs.map f).IsChain G.Adj :=
    (List.isChain_map f).mpr (chain.imp fun _ _ t => (h.adj t).2.2)
  have first : (xs.map f).head ne = f a := by rw [List.head_map]; rfl
  have last : (xs.map f).getLast ne = f b := by
    rw [List.getLast_map]
    exact congrArg f (List.getLast_append_singleton (a :: mid))
  let p : G.Walk (f a) (f b) := (Walk.ofSupport _ ne hc).copy first last
  have path : p.IsPath := by
    unfold p
    rw [Walk.isPath_copy, Walk.isPath_def, Walk.support_ofSupport]
    exact nd.map_on fun i hi j hj => h.inj _ (bound i hi) _ (bound j hj)
  have len : p.length = xs.length - 1 := by
    unfold p
    rw [Walk.length_copy, Walk.length_ofSupport, List.length_map]
  rcases ending with ⟨back, size⟩ | ⟨rfl, rfl, size⟩
  · change xs.length = 4 ∨ xs.length = 8 at size
    have a' := (h.adj back).2.2
    refine Or.inl ⟨f b, .cons a' p, ?_, ?_⟩
    · apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      constructor
      · rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ (by simp), Walk.support_cons, List.tail_cons]
        exact path.support_nodup
      · rw [Walk.length_cons]
        omega
    · rw [Walk.length_cons]
      omega
  · refine Or.inr ⟨p.copy h.left h.right, (Walk.isPath_copy ..).mpr path, ?_⟩
    rw [Walk.length_copy, len]
    exact size

variable [Fintype V] [DecidableRel G.Adj]

-- Choose a missing neighbour. If the vertex already has a name we
-- use that label. Otherwise extend the injection at the next index.
private theorem grow_step (h : Fits G x y f n e) (size : Fintype.card V ≤ 10)
    (notAdj : ¬ G.Adj x y) (two : ∀ v, 2 ≤ G.degree v)
    (three : ∀ v, v ≠ x → v ≠ y → 3 ≤ G.degree v)
    (i : ℕ) (hi : i < n) (small : (near n e i).card < need i) :
    ∃ j ∈ List.range (n+1), allowed e i j ∧
      ∃ f' : ℕ → V, Fits G x y f' (max n (j+1)) ((i,j)::e) := by
  classical
  have nn := h.two
  have deg : need i ≤ G.degree (f i) := by
    unfold need
    split
    · exact two _
    · apply three
      · intro a
        have := h.inj i hi 0 (by omega) (a.trans h.left.symm)
        omega
      · intro a
        have := h.inj i hi 1 (by omega) (a.trans h.right.symm)
        omega
  have lt : ((near n e i).image f).card < (G.neighborFinset (f i)).card := by
    rw [G.card_neighborFinset_eq_degree]
    exact lt_of_le_of_lt card_image_le (lt_of_lt_of_le small deg)
  obtain ⟨z,hx,miss⟩ := exists_mem_notMem_of_card_lt_card lt
  have ax := (G.mem_neighborFinset _ _).mp hx
  have hn : n ≤ 10 := by
    have t := Fintype.card_le_of_injective (fun a : Fin n => f a)
      (fun a b h' => Fin.ext (h.inj _ a.isLt _ b.isLt h'))
    rw [Fintype.card_fin] at t
    omega
  by_cases old : ∃ j < n, f j = z
  · obtain ⟨j,hj,rfl⟩ := old
    have absent : link e i j = false := by
      by_contra! a
      exact miss (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,by simpa using a⟩,rfl⟩)
    have dif : j ≠ i := fun t => ax.ne (congrArg f t.symm)
    have high : 2 ≤ max i j := by
      by_contra! bad
      rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [h.left, h.right] at ax
        exact notAdj ax
      · rw [h.left, h.right] at ax
        exact notAdj ax.symm
    refine ⟨j, List.mem_range.mpr (by omega), ⟨by omega, dif, absent, high⟩, f, ?_⟩
    rw [max_eq_left hj]
    refine ⟨h.left, h.right, h.two, h.inj, ?_⟩
    intro a b hab
    rcases List.mem_cons.mp hab with e|e
    · cases e
      exact ⟨hi,hj,ax⟩
    · exact h.edge a b e
  · push Not at old
    let g : ℕ → V := fun u => if u = n then z else f u
    have prev (a : ℕ) (ha : a < n) : g a = f a := if_neg (by omega)
    have fresh : g n = z := if_pos rfl
    have inj : ∀ a < n+1, ∀ b < n+1, g a = g b → a = b := by
      intro a ha b hb eq
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl|ha'
      · by_cases e : b = a
        · exact e.symm
        rw [fresh, prev b (by omega)] at eq
        exact (old b (by omega) eq.symm).elim
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl|hb'
      · rw [fresh, prev a ha'] at eq
        exact (old a ha' eq).elim
      rw [prev a ha',prev b hb'] at eq
      exact h.inj a ha' b hb' eq
    have hn' : n < 10 := by
      have t := Fintype.card_le_of_injective (fun a : Fin (n+1) => g a)
        (fun a b h' => Fin.ext (inj _ a.isLt _ b.isLt h'))
      rw [Fintype.card_fin] at t
      omega
    have absent : link e i n = false := by
      cases a : link e i n with
      | false => rfl
      | true => exact (Nat.lt_irrefl n (h.adj a).2.1).elim
    refine ⟨n, List.mem_range.mpr (by omega), ⟨hn', by omega, absent, by omega⟩, g, ?_⟩
    rw [max_eq_right (by omega : n ≤ n+1)]
    refine ⟨(prev _ (by omega)).trans h.left, (prev _ (by omega)).trans h.right, by omega, inj, ?_⟩
    intro a b hab
    rcases List.mem_cons.mp hab with e|e
    · cases e
      exact ⟨by omega, by omega, by rwa [prev i hi, fresh]⟩
    · obtain ⟨ha,hb,ab⟩ := h.edge a b e
      exact ⟨by omega, by omega, by rwa [prev a ha,prev b hb]⟩

private theorem sound (size : Fintype.card V ≤ 10)
    (notAdj : ¬ G.Adj x y) (two : ∀ v, 2 ≤ G.degree v)
    (three : ∀ v, v ≠ x → v ≠ y → 3 ≤ G.degree v)
    (tree : Cert) (ok : check tree n e = true) (h : Fits G x y f n e) :
    Result G x y := by
  induction tree generalizing n e f with
  | leaf a b mid => exact from_leaf h ok
  | grow i child ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨j,hj,go,g,hg⟩ := grow_step h size notAdj two three i ok.1.1 ok.1.2
    have z := ok.2 j hj
    rw [if_pos go] at z
    exact ih j z hg

omit [Fintype V] in
private theorem initial (G : SimpleGraph V) (dif : x ≠ y) :
    Fits G x y (fun i => if i = 0 then x else y) 2 [] := by
  refine ⟨rfl, rfl, le_rfl, ?_, by simp⟩
  intro i hi j hj eq
  interval_cases i <;> interval_cases j <;> simp_all [Ne.symm dif]

-- Repeated witnesses are shared by different branches.
private def w1 : Cert := .leaf 0 3 [2,1]
private def w2 : Cert := .leaf 0 4 [2,1]
private def w3 : Cert := .leaf 0 1 [3,2,4]
private def w4 : Cert := .leaf 0 1 [2,3,4]
private def w5 : Cert := .leaf 0 6 [2,3]
private def w6 : Cert := .leaf 0 1 [2,3,6]
private def w7 : Cert := .leaf 0 3 [2,6]
private def w8 : Cert := .leaf 0 1 [2,3,6,4]
private def w9 : Cert := .leaf 0 1 [3,6,5,4]
private def w10 : Cert := .leaf 0 1 [3,6,7,4]
private def w11 : Cert := .leaf 0 1 [3,6,8,4]
private def w12 : Cert := .leaf 0 7 [3,6]
private def w13 : Cert := .leaf 0 1 [2,3,6,7]
private def w14 : Cert := .leaf 0 1 [3,6,7,2]
private def w15 : Cert := .leaf 0 9 [3,6]
private def w16 : Cert := .leaf 3 7 [6,9]
private def w17 : Cert := .leaf 0 3 [2,1,4,8,9,6]
private def w18 : Cert := .leaf 0 3 [2,1,4,5,7,6]
private def w19 : Cert := .leaf 0 3 [2,1,4,8,7,6]
private def w20 : Cert := .leaf 0 3 [2,1,4,7,9,6]
private def w21 : Cert := .leaf 0 3 [2,4]
private def w22 : Cert := .leaf 0 3 [2,5]
private def w23 : Cert := .leaf 0 1 [6,3,4]
private def w24 : Cert := .leaf 1 6 [4,3]
private def w25 : Cert := .leaf 0 1 [3,6,4]
private def w26 : Cert := .leaf 0 1 [3,6,5,2]
private def w27 : Cert := .leaf 0 1 [2,5,4]
private def w28 : Cert := .leaf 0 8 [3,4]
private def w29 : Cert := .leaf 0 1 [3,4,8]
private def w30 : Cert := .leaf 0 1 [2,8,4]
private def w31 : Cert := .leaf 0 1 [3,8,4]
private def w32 : Cert := .leaf 0 1 [2,5,8,4]
private def w33 : Cert := .leaf 0 1 [3,5,4]
private def w34 : Cert := .leaf 0 7 [2,4]
private def w35 : Cert := .leaf 0 1 [2,4,7]
private def w36 : Cert := .leaf 0 1 [2,7,4]
private def w37 : Cert := .leaf 0 1 [3,7,4]
private def w38 : Cert := .leaf 0 1 [3,5,7,4]
private def w39 : Cert := .leaf 0 1 [8,7,4]
private def w40 : Cert := .leaf 0 1 [2,4,7,8]
private def w41 : Cert := .leaf 0 1 [2,8,7,4]
private def w42 : Cert := .leaf 0 1 [3,8,7,4]
private def w43 : Cert := .leaf 0 1 [9,7,4]
private def w44 : Cert := .leaf 0 1 [2,9,7,4]
private def w45 : Cert := .leaf 4 9 [8,7]
private def w46 : Cert := .leaf 4 8 [7,9]
private def w47 : Cert := .leaf 0 3 [2,1,4,7,8,5]
private def w48 : Cert := .leaf 0 3 [2,1,4,7,8,6]
private def w49 : Cert := .leaf 0 1 [5,3,4]
private def w50 : Cert := .leaf 1 5 [4,3]
private def w51 : Cert := .leaf 0 1 [3,5,6,4]
private def w52 : Cert := .leaf 0 1 [3,5,8,4]
private def w53 : Cert := .leaf 0 1 [2,7,8,4]
private def w54 : Cert := .leaf 0 1 [3,5,7,2]
private def w55 : Cert := .leaf 0 7 [5,3]
private def w56 : Cert := .leaf 0 1 [5,3,7]
private def w57 : Cert := .leaf 0 3 [2,7]
private def w58 : Cert := .leaf 0 5 [3,7]
private def w59 : Cert := .leaf 0 5 [2,1,4,6,7,3]
private def w60 : Cert := .leaf 0 5 [2,1]
private def w61 : Cert := .leaf 3 7 [5,8]
private def w62 : Cert := .leaf 0 1 [2,3,5]
private def w63 : Cert := .leaf 0 1 [3,7,5]
private def w64 : Cert := .leaf 0 1 [3,7,6,4]
private def w65 : Cert := .leaf 0 1 [3,7,8,5]
private def w66 : Cert := .leaf 0 9 [3,5]
private def w67 : Cert := .leaf 0 1 [3,5,9]
private def w68 : Cert := .leaf 0 1 [2,9,5]
private def w69 : Cert := .leaf 0 1 [3,9,5]
private def w70 : Cert := .leaf 0 7 [3,5]
private def w71 : Cert := .leaf 0 1 [3,5,7]
private def w72 : Cert := .leaf 0 3 [2,1,4,6,5,7]
private def w73 : Cert := .leaf 0 8 [3,5]
private def w74 : Cert := .leaf 0 1 [3,5,8]
private def w75 : Cert := .leaf 0 3 [2,1,4,6,7,5]
private def w76 : Cert := .leaf 5 8 [7,9]
private def w77 : Cert := .leaf 0 8 [3,7]
private def w78 : Cert := .leaf 0 1 [3,7,8,2]
private def w79 : Cert := .leaf 0 3 [2,1,4,8,7,5]
private def w80 : Cert := .leaf 5 9 [7,8]
private def w81 : Cert := .leaf 0 6 [2,4]
private def w82 : Cert := .leaf 0 1 [2,4,6]
private def w83 : Cert := .leaf 0 1 [2,6,4]
private def w84 : Cert := .leaf 0 3 [2,4,6,8,7,5]
private def w85 : Cert := .leaf 0 3 [2,4,6,9,7,5]
private def w86 : Cert := .leaf 0 6 [3,4]
private def w87 : Cert := .leaf 0 1 [3,4,6]
private def w88 : Cert := .leaf 0 4 [3,1]
private def w89 : Cert := .leaf 0 6 [3,2]
private def w90 : Cert := .leaf 0 1 [3,2,6]
private def w91 : Cert := .leaf 0 1 [2,6,5,4]
private def w92 : Cert := .leaf 0 1 [2,6,7,4]
private def w93 : Cert := .leaf 0 1 [2,6,8,4]
private def w94 : Cert := .leaf 0 7 [2,6]
private def w95 : Cert := .leaf 0 1 [2,6,7]
private def w96 : Cert := .leaf 0 9 [2,6]
private def w97 : Cert := .leaf 0 1 [2,6,9,4]
private def w98 : Cert := .leaf 2 7 [6,9]
private def w99 : Cert := .leaf 0 1 [2,6,7,3]
private def w100 : Cert := .leaf 0 3 [2,6,7,5,4,1]
private def w101 : Cert := .leaf 0 3 [2,6,7,8,4,1]
private def w102 : Cert := .leaf 0 1 [5,2,4]
private def w103 : Cert := .leaf 1 5 [4,2]
private def w104 : Cert := .leaf 0 1 [2,5,6,3]
private def w105 : Cert := .leaf 0 1 [2,5,6,4]
private def w106 : Cert := .leaf 0 1 [2,4,7,3]
private def w107 : Cert := .leaf 0 8 [2,4]
private def w108 : Cert := .leaf 0 1 [2,4,8]
private def w109 : Cert := .leaf 0 1 [2,4,8,3]
private def w110 : Cert := .leaf 0 3 [2,5,6,8,4,1]
private def w111 : Cert := .leaf 0 1 [3,7,8,4]
private def w112 : Cert := .leaf 0 1 [2,5,7,3]
private def w113 : Cert := .leaf 0 3 [2,5,9,8,4,1]
private def w114 : Cert := .leaf 0 7 [3,4]
private def w115 : Cert := .leaf 0 1 [3,4,7]
private def w116 : Cert := .leaf 0 1 [2,5,7,4]
private def w117 : Cert := .leaf 0 1 [3,4,7,8]
private def w118 : Cert := .leaf 0 3 [2,5,8,7,4,1]
private def w119 : Cert := .leaf 0 3 [2,6,8,7,4,1]
private def w120 : Cert := .leaf 0 7 [5,2]
private def w121 : Cert := .leaf 0 1 [5,2,7]
private def w122 : Cert := .leaf 0 5 [2,7]
private def w123 : Cert := .leaf 0 1 [2,7,6,4]
private def w124 : Cert := .leaf 0 5 [3,1]
private def w125 : Cert := .leaf 2 7 [5,8]
private def w126 : Cert := .leaf 0 1 [3,2,5]
private def w127 : Cert := .leaf 0 1 [2,7,5]
private def w128 : Cert := .leaf 0 1 [2,7,8,5]
private def w129 : Cert := .leaf 0 9 [2,5]
private def w130 : Cert := .leaf 0 1 [2,5,9]
private def w131 : Cert := .leaf 0 1 [2,5,9,4]
private def w132 : Cert := .leaf 0 1 [2,7,9,5]
private def w133 : Cert := .leaf 0 7 [2,5]
private def w134 : Cert := .leaf 0 1 [2,5,7]
private def w135 : Cert := .leaf 0 3 [2,5,7,6,4,1]
private def w136 : Cert := .leaf 0 8 [2,7]
private def w137 : Cert := .leaf 0 3 [2,5,7,8,4,1]
private def w138 : Cert := .leaf 0 1 [2,4,6,3]
private def w139 : Cert := .leaf 0 1 [3,8,6,4]
private def w140 : Cert := .leaf 0 1 [3,9,6,4]
private def w141 : Cert := .leaf 0 1 [2,3,6,5]
private def w142 : Cert := .leaf 0 1 [2,4,5]
private def w143 : Cert := .leaf 0 3 [2,1,5,4,7,6]
private def w144 : Cert := .leaf 0 1 [9,4,5]
private def w145 : Cert := .leaf 1 9 [5,4]
private def w146 : Cert := .leaf 0 1 [2,9,4]
private def w147 : Cert := .leaf 0 1 [2,3,9,4]
private def w148 : Cert := .leaf 1 5 [4,9]
private def w149 : Cert := .leaf 0 3 [2,1,5,4,9,6]
private def w150 : Cert := .leaf 0 3 [2,1,4,9,7,6]
private def w151 : Cert := .leaf 0 3 [2,1,4,9,8,6]
private def w152 : Cert := .leaf 0 1 [3,6,7,5]
private def w153 : Cert := .leaf 0 1 [3,6,8,5]
private def w154 : Cert := .leaf 0 1 [3,6,5]
private def w155 : Cert := .leaf 0 1 [3,4,5]
private def w156 : Cert := .leaf 0 1 [6,3,5]
private def w157 : Cert := .leaf 1 6 [5,3]
private def w158 : Cert := .leaf 0 6 [3,7]
private def w159 : Cert := .leaf 0 6 [2,1]
private def w160 : Cert := .leaf 3 7 [6,8]
private def w161 : Cert := .leaf 0 1 [3,7,6]
private def w162 : Cert := .leaf 0 1 [3,6,7]
private def w163 : Cert := .leaf 3 8 [7,6]
private def w164 : Cert := .leaf 6 8 [7,9]
private def w165 : Cert := .leaf 6 9 [7,8]
private def w166 : Cert := .leaf 0 1 [2,6,5]
private def w167 : Cert := .leaf 0 1 [2,6,7,5]
private def w168 : Cert := .leaf 0 1 [2,6,8,5]
private def w169 : Cert := .leaf 2 6 [3,7]
private def w170 : Cert := .leaf 0 5 [4,1]
private def w171 : Cert := .leaf 0 1 [2,3,9,5]
private def w172 : Cert := .leaf 0 1 [9,3,5]
private def w173 : Cert := .leaf 1 9 [5,3]
private def w174 : Cert := .leaf 0 3 [2,9]
private def w175 : Cert := .leaf 0 1 [3,9,4]
private def w176 : Cert := .leaf 0 1 [6,2,4]
private def w177 : Cert := .leaf 1 6 [4,2]
private def w178 : Cert := .leaf 0 1 [2,4,9,5]
private def w179 : Cert := .leaf 0 1 [2,6,9,5]
private def w180 : Cert := .leaf 0 4 [2,6,7,9,5,1]
private def w181 : Cert := .leaf 0 4 [2,6,8,9,5,1]
private def w182 : Cert := .leaf 0 5 [2,6,7,9,4,1]
private def w183 : Cert := .leaf 0 5 [2,6,8,9,4,1]
private def w184 : Cert := .leaf 0 1 [3,7,6,5]
private def w185 : Cert := .leaf 0 1 [3,8,6,5]
private def w186 : Cert := .leaf 0 1 [9,3,4]
private def w187 : Cert := .leaf 1 9 [4,3]
private def w188 : Cert := .leaf 0 1 [6,2,5]
private def w189 : Cert := .leaf 1 6 [5,2]
private def w190 : Cert := .leaf 0 6 [2,7]
private def w191 : Cert := .leaf 0 6 [4,1]
private def w192 : Cert := .leaf 0 1 [2,7,9,4]
private def w193 : Cert := .leaf 2 7 [6,8]
private def w194 : Cert := .leaf 0 1 [2,7,6]
private def w195 : Cert := .leaf 0 1 [3,8,7,6]
private def w196 : Cert := .leaf 0 1 [3,9,7,6]
private def w197 : Cert := .leaf 0 8 [2,6]
private def w198 : Cert := .leaf 0 1 [2,6,8]
private def w199 : Cert := .leaf 0 3 [2,8]
private def w200 : Cert := .leaf 0 1 [2,6,7,8]
private def w201 : Cert := .leaf 2 8 [6,7]
private def w202 : Cert := .leaf 2 9 [6,7]

-- In each split the argument of the child function is the label
-- of the new neighbour. Only the cases allowed by check are used.
private def t1 : Cert := .grow 9 (fun j =>
  if j = 0 then w15 else
  if j = 1 then .leaf 0 1 [2,3,6,9] else
  if j = 2 then .leaf 0 1 [3,6,9,2] else
  if j = 3 then .leaf 3 9 [7,6] else
  if j = 4 then .leaf 0 3 [2,1,4,9,6,7] else
  if j = 5 then .leaf 0 3 [2,1,4,5,9,6] else
  if j = 7 then w16 else
  w17)
private def t2 : Cert := .grow 7 (fun j =>
  if j = 0 then w12 else
  if j = 1 then w13 else
  if j = 2 then w14 else
  if j = 3 then w16 else
  if j = 4 then w20 else
  if j = 5 then w18 else
  w19)
private def t3 : Cert := .grow 7 (fun j =>
  if j = 0 then w12 else
  if j = 1 then w13 else
  if j = 2 then w14 else
  if j = 3 then t1 else
  if j = 4 then w10 else
  if j = 5 then w18 else
  if j = 8 then w19 else
  t2)
private def t4 : Cert := .grow 6 (fun j =>
  if j = 0 then w5 else
  if j = 1 then w6 else
  if j = 2 then w7 else
  if j = 4 then w8 else
  if j = 5 then w9 else
  if j = 8 then w11 else
  t3)
private def t5 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w3 else
  if j = 3 then w4 else
  if j = 6 then w8 else
  if j = 7 then w10 else
  t4)
private def t6 : Cert := .grow 6 (fun j =>
  if j = 0 then w5 else
  if j = 1 then w6 else
  if j = 2 then w7 else
  if j = 4 then w8 else
  if j = 5 then w9 else
  t5)
private def t7 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 4 then w4 else
  if j = 5 then .leaf 0 1 [2,3,5,4] else
  t6)
private def t8 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w3 else
  if j = 3 then w4 else
  t7)
private def t9 : Cert := .grow 6 (fun j =>
  if j = 0 then w23 else
  if j = 1 then w24 else
  if j = 2 then w7 else
  if j = 4 then w25 else
  if j = 5 then w26 else
  if j = 8 then w11 else
  w17)
private def t10 : Cert := .grow 8 (fun j =>
  if j = 0 then w28 else
  if j = 1 then w29 else
  if j = 2 then w30 else
  if j = 3 then w31 else
  if j = 5 then w32 else
  if j = 6 then w11 else
  if j = 7 then w19 else
  t9)
private def t11 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w21 else
  if j = 5 then w27 else
  if j = 6 then w25 else
  if j = 7 then w10 else
  t10)
private def t12 : Cert := .grow 6 (fun j =>
  if j = 0 then w23 else
  if j = 1 then w24 else
  if j = 2 then w7 else
  if j = 4 then w25 else
  if j = 5 then w26 else
  t11)
private def t13 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w4 else
  if j = 5 then w22 else
  t12)
private def t14 : Cert := .grow 2 (fun j =>
  if j = 3 then w4 else
  if j = 4 then w21 else
  t13)
private def t15 : Cert := .grow 9 (fun j =>
  if j = 0 then w43 else
  if j = 1 then .leaf 0 1 [2,4,7,9] else
  if j = 2 then w44 else
  if j = 3 then .leaf 0 3 [2,1,4,8,7,9] else
  if j = 4 then w45 else
  if j = 5 then .leaf 0 3 [2,1,4,7,9,5] else
  if j = 6 then w20 else
  w46)
private def t16 : Cert := .grow 8 (fun j =>
  if j = 0 then w39 else
  if j = 1 then w40 else
  if j = 2 then w41 else
  if j = 3 then .leaf 0 3 [2,1,4,7,9,8] else
  if j = 4 then w46 else
  if j = 5 then w47 else
  w48)
private def t17 : Cert := .grow 8 (fun j =>
  if j = 0 then w39 else
  if j = 1 then w40 else
  if j = 2 then w41 else
  if j = 3 then w42 else
  if j = 4 then t15 else
  if j = 5 then w47 else
  if j = 6 then w48 else
  t16)
private def t18 : Cert := .grow 7 (fun j =>
  if j = 0 then w34 else
  if j = 1 then w35 else
  if j = 2 then w36 else
  if j = 3 then w37 else
  if j = 5 then w38 else
  if j = 6 then w10 else
  t17)
private def t19 : Cert := .grow 7 (fun j =>
  if j = 0 then w34 else
  if j = 1 then w35 else
  if j = 2 then w36 else
  if j = 3 then w37 else
  if j = 5 then w38 else
  if j = 6 then w10 else
  t18)
private def t20 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 3 then w21 else
  if j = 5 then w33 else
  if j = 6 then w25 else
  t19)
private def t21 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w3 else
  if j = 4 then w21 else
  t20)
private def t22 : Cert := .grow 5 (fun j =>
  if j = 0 then w49 else
  if j = 1 then w50 else
  if j = 2 then w22 else
  if j = 4 then w33 else
  if j = 7 then w54 else
  if j = 8 then w52 else
  .leaf 0 3 [2,1,4,8,9,5])
private def t23 : Cert := .grow 8 (fun j =>
  if j = 0 then w28 else
  if j = 1 then w29 else
  if j = 2 then w30 else
  if j = 3 then w31 else
  if j = 5 then w52 else
  if j = 6 then .leaf 0 3 [2,1,4,8,6,5] else
  if j = 7 then w53 else
  t22)
private def t24 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w21 else
  if j = 5 then w33 else
  if j = 6 then w51 else
  if j = 7 then w36 else
  t23)
private def t25 : Cert := .grow 2 (fun j =>
  if j = 3 then w4 else
  if j = 4 then w21 else
  if j = 5 then w22 else
  if j = 6 then .leaf 0 1 [3,5,6,2] else
  t24)
private def t26 : Cert := .grow 5 (fun j =>
  if j = 0 then w49 else
  if j = 1 then w50 else
  if j = 2 then w22 else
  if j = 4 then w33 else
  t25)
private def t27 : Cert := .grow 7 (fun j =>
  if j = 0 then w55 else
  if j = 1 then w56 else
  if j = 2 then w57 else
  if j = 4 then w37 else
  if j = 5 then w58 else
  if j = 6 then w59 else
  .leaf 3 7 [5,9])
private def t28 : Cert := .grow 5 (fun j =>
  if j = 1 then w60 else
  if j = 2 then w22 else
  if j = 4 then w33 else
  if j = 6 then w51 else
  if j = 7 then w58 else
  if j = 8 then w61 else
  t27)
private def t29 : Cert := .grow 7 (fun j =>
  if j = 0 then w55 else
  if j = 1 then w56 else
  if j = 2 then w57 else
  if j = 4 then w37 else
  if j = 5 then w58 else
  if j = 6 then w59 else
  t28)
private def t30 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then .leaf 0 5 [2,3] else
  if j = 4 then w49 else
  if j = 6 then w25 else
  t29)
private def t31 : Cert := .grow 9 (fun j =>
  if j = 0 then w66 else
  if j = 1 then w67 else
  if j = 2 then w68 else
  if j = 3 then w69 else
  if j = 4 then .leaf 0 1 [3,5,9,4] else
  if j = 6 then .leaf 0 3 [2,1,4,6,9,5] else
  if j = 7 then .leaf 0 1 [3,7,9,5] else
  .leaf 0 3 [2,1,5,9,8,7])
private def t32 : Cert := .grow 5 (fun j =>
  if j = 0 then w60 else
  if j = 2 then w22 else
  if j = 4 then w33 else
  if j = 6 then w51 else
  if j = 7 then w63 else
  if j = 8 then w65 else
  t31)
private def t33 : Cert := .grow 7 (fun j =>
  if j = 0 then .leaf 0 1 [7,3,5] else
  if j = 1 then .leaf 1 7 [5,3] else
  if j = 2 then w57 else
  if j = 4 then w37 else
  if j = 5 then w63 else
  if j = 6 then w64 else
  t32)
private def t34 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w62 else
  if j = 4 then w50 else
  if j = 6 then w25 else
  t33)
private def t35 : Cert := .grow 7 (fun j =>
  if j = 0 then w70 else
  if j = 1 then w71 else
  if j = 2 then w57 else
  if j = 4 then w38 else
  if j = 6 then w75 else
  if j = 8 then w61 else
  w76)
private def t36 : Cert := .grow 8 (fun j =>
  if j = 0 then w73 else
  if j = 1 then w74 else
  if j = 2 then .leaf 0 1 [3,5,8,2] else
  if j = 3 then .leaf 3 8 [7,5] else
  if j = 4 then .leaf 0 3 [2,1,4,8,5,7] else
  if j = 6 then .leaf 0 3 [2,1,4,6,8,5] else
  if j = 7 then w61 else
  t35)
private def t37 : Cert := .grow 5 (fun j =>
  if j = 0 then w58 else
  if j = 1 then w63 else
  if j = 2 then w22 else
  if j = 4 then w33 else
  if j = 6 then w72 else
  t36)
private def t38 : Cert := .grow 5 (fun j =>
  if j = 0 then w58 else
  if j = 1 then w63 else
  if j = 2 then w22 else
  if j = 4 then w33 else
  if j = 6 then w72 else
  if j = 8 then w61 else
  w80)
private def t39 : Cert := .grow 8 (fun j =>
  if j = 0 then w77 else
  if j = 1 then .leaf 0 1 [3,5,7,8] else
  if j = 2 then w78 else
  if j = 3 then .leaf 3 8 [5,7] else
  if j = 4 then w79 else
  if j = 5 then w61 else
  if j = 6 then .leaf 0 3 [2,1,4,6,8,7] else
  t38)
private def t40 : Cert := .grow 6 (fun j =>
  if j = 0 then w81 else
  if j = 1 then w82 else
  if j = 2 then w83 else
  if j = 3 then w25 else
  if j = 5 then w51 else
  if j = 7 then w75 else
  if j = 8 then w84 else
  w85)
private def t41 : Cert := .grow 2 (fun j =>
  if j = 3 then w4 else
  if j = 4 then w21 else
  if j = 5 then w22 else
  if j = 6 then w83 else
  if j = 7 then w54 else
  if j = 8 then .leaf 0 1 [2,8,6,4] else
  .leaf 0 3 [2,9,7,8,6,4])
private def t42 : Cert := .grow 2 (fun j =>
  if j = 3 then w4 else
  if j = 4 then w21 else
  if j = 5 then w22 else
  if j = 6 then w83 else
  if j = 7 then w54 else
  if j = 8 then .leaf 0 3 [2,8,7,9,6,4] else
  .leaf 0 1 [2,9,6,4])
private def t43 : Cert := .grow 6 (fun j =>
  if j = 0 then w86 else
  if j = 1 then w87 else
  if j = 2 then w83 else
  if j = 3 then w25 else
  if j = 5 then w51 else
  if j = 7 then w75 else
  if j = 8 then t41 else
  t42)
private def t44 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then t40 else
  if j = 3 then t43 else
  if j = 5 then w33 else
  if j = 7 then w38 else
  if j = 8 then w79 else
  .leaf 0 3 [2,1,4,9,7,5])
private def t45 : Cert := .grow 7 (fun j =>
  if j = 0 then w70 else
  if j = 1 then w71 else
  if j = 2 then w54 else
  if j = 3 then t39 else
  if j = 4 then w38 else
  if j = 6 then w75 else
  t44)
private def t46 : Cert := .grow 7 (fun j =>
  if j = 0 then w70 else
  if j = 1 then w71 else
  if j = 2 then w54 else
  if j = 3 then t37 else
  if j = 4 then w38 else
  if j = 6 then w75 else
  t45)
private def t47 : Cert := .grow 5 (fun j =>
  if j = 0 then t30 else
  if j = 1 then t34 else
  if j = 2 then w22 else
  if j = 4 then w33 else
  if j = 6 then w51 else
  t46)
private def t48 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then t21 else
  if j = 3 then t26 else
  if j = 5 then w33 else
  t47)
private def t49 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then t8 else
  if j = 4 then t14 else
  t48)
private def t50 : Cert := .grow 1 (fun j =>
  if j = 3 then w1 else
  t49)
private def t51 : Cert := .grow 9 (fun j =>
  if j = 0 then w96 else
  if j = 1 then .leaf 0 1 [2,6,9] else
  if j = 2 then .leaf 2 9 [7,6] else
  if j = 3 then .leaf 0 1 [2,6,9,3] else
  if j = 4 then w97 else
  if j = 5 then .leaf 0 3 [2,6,9,5,4,1] else
  if j = 7 then w98 else
  .leaf 0 3 [2,6,9,8,4,1])
private def t52 : Cert := .grow 7 (fun j =>
  if j = 0 then w94 else
  if j = 1 then w95 else
  if j = 2 then w98 else
  if j = 3 then w99 else
  if j = 4 then w92 else
  if j = 5 then w100 else
  w101)
private def t53 : Cert := .grow 7 (fun j =>
  if j = 0 then w94 else
  if j = 1 then w95 else
  if j = 2 then t51 else
  if j = 3 then w99 else
  if j = 4 then w92 else
  if j = 5 then w100 else
  if j = 8 then w101 else
  t52)
private def t54 : Cert := .grow 6 (fun j =>
  if j = 0 then w89 else
  if j = 1 then w90 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w91 else
  if j = 8 then w93 else
  t53)
private def t55 : Cert := .grow 4 (fun j =>
  if j = 0 then w88 else
  if j = 2 then w3 else
  if j = 3 then w4 else
  if j = 6 then w83 else
  if j = 7 then w92 else
  t54)
private def t56 : Cert := .grow 6 (fun j =>
  if j = 0 then w89 else
  if j = 1 then w90 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w91 else
  t55)
private def t57 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 4 then w3 else
  if j = 5 then w27 else
  t56)
private def t58 : Cert := .grow 4 (fun j =>
  if j = 0 then w88 else
  if j = 2 then w3 else
  if j = 3 then w4 else
  t57)
private def t59 : Cert := .grow 5 (fun j =>
  if j = 0 then w102 else
  if j = 1 then w103 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  if j = 7 then w112 else
  if j = 8 then w32 else
  w113)
private def t60 : Cert := .grow 8 (fun j =>
  if j = 0 then w107 else
  if j = 1 then w108 else
  if j = 2 then w30 else
  if j = 3 then w109 else
  if j = 5 then w32 else
  if j = 6 then w110 else
  if j = 7 then w111 else
  t59)
private def t61 : Cert := .grow 4 (fun j =>
  if j = 0 then w88 else
  if j = 3 then w21 else
  if j = 5 then w27 else
  if j = 6 then w105 else
  if j = 7 then w106 else
  t60)
private def t62 : Cert := .grow 3 (fun j =>
  if j = 2 then w3 else
  if j = 4 then w21 else
  if j = 5 then w22 else
  if j = 6 then w104 else
  t61)
private def t63 : Cert := .grow 5 (fun j =>
  if j = 0 then w102 else
  if j = 1 then w103 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  t62)
private def t64 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 3 then w3 else
  t63)
private def t65 : Cert := .grow 5 (fun j =>
  if j = 0 then w102 else
  if j = 1 then w103 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  if j = 7 then w112 else
  if j = 8 then w32 else
  w113)
private def t66 : Cert := .grow 8 (fun j =>
  if j = 0 then w107 else
  if j = 1 then w108 else
  if j = 2 then w30 else
  if j = 3 then w109 else
  if j = 5 then w32 else
  if j = 6 then w110 else
  if j = 7 then w111 else
  t65)
private def t67 : Cert := .grow 4 (fun j =>
  if j = 0 then w88 else
  if j = 3 then w21 else
  if j = 5 then w27 else
  if j = 6 then w105 else
  if j = 7 then w106 else
  t66)
private def t68 : Cert := .grow 3 (fun j =>
  if j = 2 then w3 else
  if j = 4 then w21 else
  if j = 5 then w22 else
  if j = 6 then w104 else
  t67)
private def t69 : Cert := .grow 5 (fun j =>
  if j = 0 then w102 else
  if j = 1 then w103 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  t68)
private def t70 : Cert := .grow 9 (fun j =>
  if j = 0 then w43 else
  if j = 1 then .leaf 0 1 [3,4,7,9] else
  if j = 2 then w44 else
  if j = 3 then .leaf 0 1 [3,9,7,4] else
  if j = 4 then w45 else
  if j = 5 then .leaf 0 3 [2,5,9,7,4,1] else
  if j = 6 then .leaf 0 3 [2,6,9,7,4,1] else
  w46)
private def t71 : Cert := .grow 8 (fun j =>
  if j = 0 then w39 else
  if j = 1 then w117 else
  if j = 2 then w41 else
  if j = 3 then w42 else
  if j = 4 then w46 else
  if j = 5 then w118 else
  w119)
private def t72 : Cert := .grow 8 (fun j =>
  if j = 0 then w39 else
  if j = 1 then w117 else
  if j = 2 then w41 else
  if j = 3 then w42 else
  if j = 4 then t70 else
  if j = 5 then w118 else
  if j = 6 then w119 else
  t71)
private def t73 : Cert := .grow 7 (fun j =>
  if j = 0 then w114 else
  if j = 1 then w115 else
  if j = 2 then w36 else
  if j = 3 then w37 else
  if j = 5 then w116 else
  if j = 6 then w92 else
  t72)
private def t74 : Cert := .grow 7 (fun j =>
  if j = 0 then w114 else
  if j = 1 then w115 else
  if j = 2 then w36 else
  if j = 3 then w37 else
  if j = 5 then w116 else
  if j = 6 then w92 else
  t73)
private def t75 : Cert := .grow 4 (fun j =>
  if j = 0 then w88 else
  if j = 2 then w21 else
  if j = 5 then w27 else
  if j = 6 then w83 else
  t74)
private def t76 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 3 then w4 else
  if j = 4 then w21 else
  t75)
private def t77 : Cert := .grow 7 (fun j =>
  if j = 0 then w120 else
  if j = 1 then w121 else
  if j = 3 then w57 else
  if j = 4 then w36 else
  if j = 5 then w122 else
  if j = 6 then w123 else
  .leaf 2 7 [5,9])
private def t78 : Cert := .grow 5 (fun j =>
  if j = 1 then w124 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  if j = 6 then w105 else
  if j = 7 then w122 else
  if j = 8 then w125 else
  t77)
private def t79 : Cert := .grow 7 (fun j =>
  if j = 0 then w120 else
  if j = 1 then w121 else
  if j = 3 then w57 else
  if j = 4 then w36 else
  if j = 5 then w122 else
  if j = 6 then w123 else
  t78)
private def t80 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 3 then .leaf 0 5 [3,2] else
  if j = 4 then w102 else
  if j = 6 then w83 else
  t79)
private def t81 : Cert := .grow 9 (fun j =>
  if j = 0 then w129 else
  if j = 1 then w130 else
  if j = 2 then w68 else
  if j = 3 then .leaf 0 1 [2,5,9,3] else
  if j = 4 then w131 else
  if j = 6 then .leaf 0 3 [2,5,9,6,4,1] else
  if j = 7 then w132 else
  .leaf 0 3 [2,7,8,9,5,1])
private def t82 : Cert := .grow 5 (fun j =>
  if j = 0 then w124 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  if j = 6 then w105 else
  if j = 7 then w127 else
  if j = 8 then w128 else
  t81)
private def t83 : Cert := .grow 7 (fun j =>
  if j = 0 then .leaf 0 1 [7,2,5] else
  if j = 1 then .leaf 1 7 [5,2] else
  if j = 3 then w57 else
  if j = 4 then w36 else
  if j = 5 then w127 else
  if j = 6 then w123 else
  t82)
private def t84 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 3 then w126 else
  if j = 4 then w103 else
  if j = 6 then w83 else
  t83)
private def t85 : Cert := .grow 7 (fun j =>
  if j = 0 then w133 else
  if j = 1 then w134 else
  if j = 3 then w112 else
  if j = 4 then w116 else
  if j = 6 then w135 else
  if j = 8 then w125 else
  w76)
private def t86 : Cert := .grow 8 (fun j =>
  if j = 0 then .leaf 0 8 [2,5] else
  if j = 1 then .leaf 0 1 [2,5,8] else
  if j = 2 then .leaf 2 8 [7,5] else
  if j = 3 then .leaf 0 1 [2,5,8,3] else
  if j = 4 then w32 else
  if j = 6 then .leaf 0 3 [2,5,8,6,4,1] else
  if j = 7 then w125 else
  t85)
private def t87 : Cert := .grow 5 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w127 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  if j = 6 then w105 else
  t86)
private def t88 : Cert := .grow 5 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w127 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  if j = 6 then w105 else
  if j = 8 then w125 else
  w80)
private def t89 : Cert := .grow 8 (fun j =>
  if j = 0 then w136 else
  if j = 1 then .leaf 0 1 [2,5,7,8] else
  if j = 2 then .leaf 2 8 [5,7] else
  if j = 3 then .leaf 0 1 [2,7,8,3] else
  if j = 4 then w137 else
  if j = 5 then w125 else
  if j = 6 then .leaf 0 3 [2,7,8,6,4,1] else
  t88)
private def t90 : Cert := .grow 3 (fun j =>
  if j = 2 then w3 else
  if j = 4 then w21 else
  if j = 5 then w84 else
  if j = 6 then w138 else
  if j = 7 then w112 else
  if j = 8 then w139 else
  .leaf 0 3 [2,4,6,8,7,9])
private def t91 : Cert := .grow 3 (fun j =>
  if j = 2 then w3 else
  if j = 4 then w21 else
  if j = 5 then w85 else
  if j = 6 then w138 else
  if j = 7 then w112 else
  if j = 8 then .leaf 0 3 [2,4,6,9,7,8] else
  w140)
private def t92 : Cert := .grow 6 (fun j =>
  if j = 0 then w81 else
  if j = 1 then w82 else
  if j = 2 then w83 else
  if j = 3 then w138 else
  if j = 5 then w105 else
  if j = 7 then w135 else
  if j = 8 then t90 else
  t91)
private def t93 : Cert := .grow 6 (fun j =>
  if j = 0 then w86 else
  if j = 1 then w87 else
  if j = 2 then w83 else
  if j = 3 then w25 else
  if j = 5 then w105 else
  if j = 7 then w135 else
  if j = 8 then .leaf 0 3 [2,5,7,8,6,4] else
  .leaf 0 3 [2,5,7,9,6,4])
private def t94 : Cert := .grow 4 (fun j =>
  if j = 0 then w88 else
  if j = 2 then t92 else
  if j = 3 then t93 else
  if j = 5 then w27 else
  if j = 7 then w116 else
  if j = 8 then w137 else
  .leaf 0 3 [2,5,7,9,4,1])
private def t95 : Cert := .grow 7 (fun j =>
  if j = 0 then w133 else
  if j = 1 then w134 else
  if j = 2 then t89 else
  if j = 3 then w112 else
  if j = 4 then w116 else
  if j = 6 then w135 else
  t94)
private def t96 : Cert := .grow 7 (fun j =>
  if j = 0 then w133 else
  if j = 1 then w134 else
  if j = 2 then t87 else
  if j = 3 then w112 else
  if j = 4 then w116 else
  if j = 6 then w135 else
  t95)
private def t97 : Cert := .grow 5 (fun j =>
  if j = 0 then t80 else
  if j = 1 then t84 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  if j = 6 then w105 else
  t96)
private def t98 : Cert := .grow 4 (fun j =>
  if j = 0 then w88 else
  if j = 2 then t69 else
  if j = 3 then t76 else
  if j = 5 then w27 else
  t97)
private def t99 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 3 then t58 else
  if j = 4 then t64 else
  t98)
private def t100 : Cert := .grow 1 (fun j =>
  if j = 2 then w1 else
  t99)
private def t101 : Cert := .grow 9 (fun j =>
  if j = 0 then w15 else
  if j = 1 then .leaf 0 1 [2,3,6,9] else
  if j = 2 then .leaf 0 1 [3,6,9,2] else
  if j = 3 then .leaf 3 9 [7,6] else
  if j = 4 then .leaf 0 3 [2,1,4,9,6,7] else
  if j = 5 then .leaf 0 3 [2,1,4,5,9,6] else
  if j = 7 then w16 else
  w17)
private def t102 : Cert := .grow 7 (fun j =>
  if j = 0 then w12 else
  if j = 1 then w13 else
  if j = 2 then w14 else
  if j = 3 then w16 else
  if j = 4 then w20 else
  if j = 5 then w18 else
  w19)
private def t103 : Cert := .grow 7 (fun j =>
  if j = 0 then w12 else
  if j = 1 then w13 else
  if j = 2 then w14 else
  if j = 3 then t101 else
  if j = 4 then w10 else
  if j = 5 then w18 else
  if j = 8 then w19 else
  t102)
private def t104 : Cert := .grow 6 (fun j =>
  if j = 0 then w5 else
  if j = 1 then w6 else
  if j = 2 then w7 else
  if j = 4 then w8 else
  if j = 5 then w9 else
  if j = 8 then w11 else
  t103)
private def t105 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w3 else
  if j = 3 then w4 else
  if j = 6 then w8 else
  if j = 7 then w10 else
  t104)
private def t106 : Cert := .grow 6 (fun j =>
  if j = 0 then w5 else
  if j = 1 then w6 else
  if j = 2 then w7 else
  if j = 4 then w8 else
  if j = 5 then w9 else
  t105)
private def t107 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 4 then w4 else
  if j = 5 then .leaf 0 1 [2,3,5,4] else
  t106)
private def t108 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w3 else
  if j = 3 then w4 else
  t107)
private def t109 : Cert := .grow 6 (fun j =>
  if j = 0 then w23 else
  if j = 1 then w24 else
  if j = 2 then w7 else
  if j = 4 then w25 else
  if j = 5 then w26 else
  if j = 8 then w11 else
  w17)
private def t110 : Cert := .grow 8 (fun j =>
  if j = 0 then w28 else
  if j = 1 then w29 else
  if j = 2 then w30 else
  if j = 3 then w31 else
  if j = 5 then w32 else
  if j = 6 then w11 else
  if j = 7 then w19 else
  t109)
private def t111 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w21 else
  if j = 5 then w27 else
  if j = 6 then w25 else
  if j = 7 then w10 else
  t110)
private def t112 : Cert := .grow 6 (fun j =>
  if j = 0 then w23 else
  if j = 1 then w24 else
  if j = 2 then w7 else
  if j = 4 then w25 else
  if j = 5 then w26 else
  t111)
private def t113 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w4 else
  if j = 5 then w22 else
  t112)
private def t114 : Cert := .grow 2 (fun j =>
  if j = 3 then w4 else
  if j = 4 then w21 else
  t113)
private def t115 : Cert := .grow 9 (fun j =>
  if j = 0 then w43 else
  if j = 1 then .leaf 0 1 [2,4,7,9] else
  if j = 2 then w44 else
  if j = 3 then .leaf 0 3 [2,1,4,8,7,9] else
  if j = 4 then w45 else
  if j = 5 then .leaf 0 3 [2,1,4,7,9,5] else
  if j = 6 then w20 else
  w46)
private def t116 : Cert := .grow 8 (fun j =>
  if j = 0 then w39 else
  if j = 1 then w40 else
  if j = 2 then w41 else
  if j = 3 then .leaf 0 3 [2,1,4,7,9,8] else
  if j = 4 then w46 else
  if j = 5 then w47 else
  w48)
private def t117 : Cert := .grow 8 (fun j =>
  if j = 0 then w39 else
  if j = 1 then w40 else
  if j = 2 then w41 else
  if j = 3 then w42 else
  if j = 4 then t115 else
  if j = 5 then w47 else
  if j = 6 then w48 else
  t116)
private def t118 : Cert := .grow 7 (fun j =>
  if j = 0 then w34 else
  if j = 1 then w35 else
  if j = 2 then w36 else
  if j = 3 then w37 else
  if j = 5 then w38 else
  if j = 6 then w10 else
  t117)
private def t119 : Cert := .grow 7 (fun j =>
  if j = 0 then w34 else
  if j = 1 then w35 else
  if j = 2 then w36 else
  if j = 3 then w37 else
  if j = 5 then w38 else
  if j = 6 then w10 else
  t118)
private def t120 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 3 then w21 else
  if j = 5 then w33 else
  if j = 6 then w25 else
  t119)
private def t121 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w3 else
  if j = 4 then w21 else
  t120)
private def t122 : Cert := .grow 5 (fun j =>
  if j = 0 then w49 else
  if j = 1 then w50 else
  if j = 2 then w22 else
  if j = 4 then w33 else
  if j = 7 then w54 else
  if j = 8 then w52 else
  .leaf 0 3 [2,1,4,8,9,5])
private def t123 : Cert := .grow 8 (fun j =>
  if j = 0 then w28 else
  if j = 1 then w29 else
  if j = 2 then w30 else
  if j = 3 then w31 else
  if j = 5 then w52 else
  if j = 6 then .leaf 0 3 [2,1,4,8,6,5] else
  if j = 7 then w53 else
  t122)
private def t124 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w21 else
  if j = 5 then w33 else
  if j = 6 then w51 else
  if j = 7 then w36 else
  t123)
private def t125 : Cert := .grow 2 (fun j =>
  if j = 3 then w4 else
  if j = 4 then w21 else
  if j = 5 then w22 else
  if j = 6 then .leaf 0 1 [3,5,6,2] else
  t124)
private def t126 : Cert := .grow 5 (fun j =>
  if j = 0 then w49 else
  if j = 1 then w50 else
  if j = 2 then w22 else
  if j = 4 then w33 else
  t125)
private def t127 : Cert := .grow 7 (fun j =>
  if j = 0 then w55 else
  if j = 1 then w56 else
  if j = 2 then w57 else
  if j = 4 then w37 else
  if j = 5 then w58 else
  if j = 6 then w59 else
  .leaf 3 7 [5,9])
private def t128 : Cert := .grow 5 (fun j =>
  if j = 1 then w60 else
  if j = 2 then w22 else
  if j = 4 then w33 else
  if j = 6 then w51 else
  if j = 7 then w58 else
  if j = 8 then w61 else
  t127)
private def t129 : Cert := .grow 7 (fun j =>
  if j = 0 then w55 else
  if j = 1 then w56 else
  if j = 2 then w57 else
  if j = 4 then w37 else
  if j = 5 then w58 else
  if j = 6 then w59 else
  t128)
private def t130 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then .leaf 0 5 [2,3] else
  if j = 4 then w49 else
  if j = 6 then w25 else
  t129)
private def t131 : Cert := .grow 9 (fun j =>
  if j = 0 then w66 else
  if j = 1 then w67 else
  if j = 2 then w68 else
  if j = 3 then w69 else
  if j = 4 then .leaf 0 1 [3,5,9,4] else
  if j = 6 then .leaf 0 3 [2,1,4,6,9,5] else
  if j = 7 then .leaf 0 1 [3,7,9,5] else
  .leaf 0 3 [2,1,5,9,8,7])
private def t132 : Cert := .grow 5 (fun j =>
  if j = 0 then w60 else
  if j = 2 then w22 else
  if j = 4 then w33 else
  if j = 6 then w51 else
  if j = 7 then w63 else
  if j = 8 then w65 else
  t131)
private def t133 : Cert := .grow 7 (fun j =>
  if j = 0 then .leaf 0 1 [7,3,5] else
  if j = 1 then .leaf 1 7 [5,3] else
  if j = 2 then w57 else
  if j = 4 then w37 else
  if j = 5 then w63 else
  if j = 6 then w64 else
  t132)
private def t134 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w62 else
  if j = 4 then w50 else
  if j = 6 then w25 else
  t133)
private def t135 : Cert := .grow 7 (fun j =>
  if j = 0 then w70 else
  if j = 1 then w71 else
  if j = 2 then w57 else
  if j = 4 then w38 else
  if j = 6 then w75 else
  if j = 8 then w61 else
  w76)
private def t136 : Cert := .grow 8 (fun j =>
  if j = 0 then w73 else
  if j = 1 then w74 else
  if j = 2 then .leaf 0 1 [3,5,8,2] else
  if j = 3 then .leaf 3 8 [7,5] else
  if j = 4 then .leaf 0 3 [2,1,4,8,5,7] else
  if j = 6 then .leaf 0 3 [2,1,4,6,8,5] else
  if j = 7 then w61 else
  t135)
private def t137 : Cert := .grow 5 (fun j =>
  if j = 0 then w58 else
  if j = 1 then w63 else
  if j = 2 then w22 else
  if j = 4 then w33 else
  if j = 6 then w72 else
  t136)
private def t138 : Cert := .grow 5 (fun j =>
  if j = 0 then w58 else
  if j = 1 then w63 else
  if j = 2 then w22 else
  if j = 4 then w33 else
  if j = 6 then w72 else
  if j = 8 then w61 else
  w80)
private def t139 : Cert := .grow 8 (fun j =>
  if j = 0 then w77 else
  if j = 1 then .leaf 0 1 [3,5,7,8] else
  if j = 2 then w78 else
  if j = 3 then .leaf 3 8 [5,7] else
  if j = 4 then w79 else
  if j = 5 then w61 else
  if j = 6 then .leaf 0 3 [2,1,4,6,8,7] else
  t138)
private def t140 : Cert := .grow 6 (fun j =>
  if j = 0 then w81 else
  if j = 1 then w82 else
  if j = 2 then w83 else
  if j = 3 then w25 else
  if j = 5 then w51 else
  if j = 7 then w75 else
  if j = 8 then w84 else
  w85)
private def t141 : Cert := .grow 2 (fun j =>
  if j = 3 then w4 else
  if j = 4 then w21 else
  if j = 5 then w22 else
  if j = 6 then w83 else
  if j = 7 then w54 else
  if j = 8 then .leaf 0 1 [2,8,6,4] else
  .leaf 0 3 [2,9,7,8,6,4])
private def t142 : Cert := .grow 2 (fun j =>
  if j = 3 then w4 else
  if j = 4 then w21 else
  if j = 5 then w22 else
  if j = 6 then w83 else
  if j = 7 then w54 else
  if j = 8 then .leaf 0 3 [2,8,7,9,6,4] else
  .leaf 0 1 [2,9,6,4])
private def t143 : Cert := .grow 6 (fun j =>
  if j = 0 then w86 else
  if j = 1 then w87 else
  if j = 2 then w83 else
  if j = 3 then w25 else
  if j = 5 then w51 else
  if j = 7 then w75 else
  if j = 8 then t141 else
  t142)
private def t144 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then t140 else
  if j = 3 then t143 else
  if j = 5 then w33 else
  if j = 7 then w38 else
  if j = 8 then w79 else
  .leaf 0 3 [2,1,4,9,7,5])
private def t145 : Cert := .grow 7 (fun j =>
  if j = 0 then w70 else
  if j = 1 then w71 else
  if j = 2 then w54 else
  if j = 3 then t139 else
  if j = 4 then w38 else
  if j = 6 then w75 else
  t144)
private def t146 : Cert := .grow 7 (fun j =>
  if j = 0 then w70 else
  if j = 1 then w71 else
  if j = 2 then w54 else
  if j = 3 then t137 else
  if j = 4 then w38 else
  if j = 6 then w75 else
  t145)
private def t147 : Cert := .grow 5 (fun j =>
  if j = 0 then t130 else
  if j = 1 then t134 else
  if j = 2 then w22 else
  if j = 4 then w33 else
  if j = 6 then w51 else
  t146)
private def t148 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then t121 else
  if j = 3 then t126 else
  if j = 5 then w33 else
  t147)
private def t149 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then t108 else
  if j = 4 then t114 else
  t148)
private def t150 : Cert := .grow 9 (fun j =>
  if j = 0 then w96 else
  if j = 1 then .leaf 0 1 [2,6,9] else
  if j = 2 then .leaf 2 9 [7,6] else
  if j = 3 then .leaf 0 1 [2,6,9,3] else
  if j = 4 then w97 else
  if j = 5 then .leaf 0 3 [2,6,9,5,4,1] else
  if j = 7 then w98 else
  .leaf 0 3 [2,6,9,8,4,1])
private def t151 : Cert := .grow 7 (fun j =>
  if j = 0 then w94 else
  if j = 1 then w95 else
  if j = 2 then w98 else
  if j = 3 then w99 else
  if j = 4 then w92 else
  if j = 5 then w100 else
  w101)
private def t152 : Cert := .grow 7 (fun j =>
  if j = 0 then w94 else
  if j = 1 then w95 else
  if j = 2 then t150 else
  if j = 3 then w99 else
  if j = 4 then w92 else
  if j = 5 then w100 else
  if j = 8 then w101 else
  t151)
private def t153 : Cert := .grow 6 (fun j =>
  if j = 0 then w89 else
  if j = 1 then w90 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w91 else
  if j = 8 then w93 else
  t152)
private def t154 : Cert := .grow 4 (fun j =>
  if j = 0 then w88 else
  if j = 2 then w3 else
  if j = 3 then w4 else
  if j = 6 then w83 else
  if j = 7 then w92 else
  t153)
private def t155 : Cert := .grow 6 (fun j =>
  if j = 0 then w89 else
  if j = 1 then w90 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w91 else
  t154)
private def t156 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 4 then w3 else
  if j = 5 then w27 else
  t155)
private def t157 : Cert := .grow 4 (fun j =>
  if j = 0 then w88 else
  if j = 2 then w3 else
  if j = 3 then w4 else
  t156)
private def t158 : Cert := .grow 5 (fun j =>
  if j = 0 then w102 else
  if j = 1 then w103 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  if j = 7 then w112 else
  if j = 8 then w32 else
  w113)
private def t159 : Cert := .grow 8 (fun j =>
  if j = 0 then w107 else
  if j = 1 then w108 else
  if j = 2 then w30 else
  if j = 3 then w109 else
  if j = 5 then w32 else
  if j = 6 then w110 else
  if j = 7 then w111 else
  t158)
private def t160 : Cert := .grow 4 (fun j =>
  if j = 0 then w88 else
  if j = 3 then w21 else
  if j = 5 then w27 else
  if j = 6 then w105 else
  if j = 7 then w106 else
  t159)
private def t161 : Cert := .grow 3 (fun j =>
  if j = 2 then w3 else
  if j = 4 then w21 else
  if j = 5 then w22 else
  if j = 6 then w104 else
  t160)
private def t162 : Cert := .grow 5 (fun j =>
  if j = 0 then w102 else
  if j = 1 then w103 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  t161)
private def t163 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 3 then w3 else
  t162)
private def t164 : Cert := .grow 5 (fun j =>
  if j = 0 then w102 else
  if j = 1 then w103 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  if j = 7 then w112 else
  if j = 8 then w32 else
  w113)
private def t165 : Cert := .grow 8 (fun j =>
  if j = 0 then w107 else
  if j = 1 then w108 else
  if j = 2 then w30 else
  if j = 3 then w109 else
  if j = 5 then w32 else
  if j = 6 then w110 else
  if j = 7 then w111 else
  t164)
private def t166 : Cert := .grow 4 (fun j =>
  if j = 0 then w88 else
  if j = 3 then w21 else
  if j = 5 then w27 else
  if j = 6 then w105 else
  if j = 7 then w106 else
  t165)
private def t167 : Cert := .grow 3 (fun j =>
  if j = 2 then w3 else
  if j = 4 then w21 else
  if j = 5 then w22 else
  if j = 6 then w104 else
  t166)
private def t168 : Cert := .grow 5 (fun j =>
  if j = 0 then w102 else
  if j = 1 then w103 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  t167)
private def t169 : Cert := .grow 9 (fun j =>
  if j = 0 then w43 else
  if j = 1 then .leaf 0 1 [3,4,7,9] else
  if j = 2 then w44 else
  if j = 3 then .leaf 0 1 [3,9,7,4] else
  if j = 4 then w45 else
  if j = 5 then .leaf 0 3 [2,5,9,7,4,1] else
  if j = 6 then .leaf 0 3 [2,6,9,7,4,1] else
  w46)
private def t170 : Cert := .grow 8 (fun j =>
  if j = 0 then w39 else
  if j = 1 then w117 else
  if j = 2 then w41 else
  if j = 3 then w42 else
  if j = 4 then w46 else
  if j = 5 then w118 else
  w119)
private def t171 : Cert := .grow 8 (fun j =>
  if j = 0 then w39 else
  if j = 1 then w117 else
  if j = 2 then w41 else
  if j = 3 then w42 else
  if j = 4 then t169 else
  if j = 5 then w118 else
  if j = 6 then w119 else
  t170)
private def t172 : Cert := .grow 7 (fun j =>
  if j = 0 then w114 else
  if j = 1 then w115 else
  if j = 2 then w36 else
  if j = 3 then w37 else
  if j = 5 then w116 else
  if j = 6 then w92 else
  t171)
private def t173 : Cert := .grow 7 (fun j =>
  if j = 0 then w114 else
  if j = 1 then w115 else
  if j = 2 then w36 else
  if j = 3 then w37 else
  if j = 5 then w116 else
  if j = 6 then w92 else
  t172)
private def t174 : Cert := .grow 4 (fun j =>
  if j = 0 then w88 else
  if j = 2 then w21 else
  if j = 5 then w27 else
  if j = 6 then w83 else
  t173)
private def t175 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 3 then w4 else
  if j = 4 then w21 else
  t174)
private def t176 : Cert := .grow 7 (fun j =>
  if j = 0 then w120 else
  if j = 1 then w121 else
  if j = 3 then w57 else
  if j = 4 then w36 else
  if j = 5 then w122 else
  if j = 6 then w123 else
  .leaf 2 7 [5,9])
private def t177 : Cert := .grow 5 (fun j =>
  if j = 1 then w124 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  if j = 6 then w105 else
  if j = 7 then w122 else
  if j = 8 then w125 else
  t176)
private def t178 : Cert := .grow 7 (fun j =>
  if j = 0 then w120 else
  if j = 1 then w121 else
  if j = 3 then w57 else
  if j = 4 then w36 else
  if j = 5 then w122 else
  if j = 6 then w123 else
  t177)
private def t179 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 3 then .leaf 0 5 [3,2] else
  if j = 4 then w102 else
  if j = 6 then w83 else
  t178)
private def t180 : Cert := .grow 9 (fun j =>
  if j = 0 then w129 else
  if j = 1 then w130 else
  if j = 2 then w68 else
  if j = 3 then .leaf 0 1 [2,5,9,3] else
  if j = 4 then w131 else
  if j = 6 then .leaf 0 3 [2,5,9,6,4,1] else
  if j = 7 then w132 else
  .leaf 0 3 [2,7,8,9,5,1])
private def t181 : Cert := .grow 5 (fun j =>
  if j = 0 then w124 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  if j = 6 then w105 else
  if j = 7 then w127 else
  if j = 8 then w128 else
  t180)
private def t182 : Cert := .grow 7 (fun j =>
  if j = 0 then .leaf 0 1 [7,2,5] else
  if j = 1 then .leaf 1 7 [5,2] else
  if j = 3 then w57 else
  if j = 4 then w36 else
  if j = 5 then w127 else
  if j = 6 then w123 else
  t181)
private def t183 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 3 then w126 else
  if j = 4 then w103 else
  if j = 6 then w83 else
  t182)
private def t184 : Cert := .grow 7 (fun j =>
  if j = 0 then w133 else
  if j = 1 then w134 else
  if j = 3 then w112 else
  if j = 4 then w116 else
  if j = 6 then w135 else
  if j = 8 then w125 else
  w76)
private def t185 : Cert := .grow 8 (fun j =>
  if j = 0 then .leaf 0 8 [2,5] else
  if j = 1 then .leaf 0 1 [2,5,8] else
  if j = 2 then .leaf 2 8 [7,5] else
  if j = 3 then .leaf 0 1 [2,5,8,3] else
  if j = 4 then w32 else
  if j = 6 then .leaf 0 3 [2,5,8,6,4,1] else
  if j = 7 then w125 else
  t184)
private def t186 : Cert := .grow 5 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w127 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  if j = 6 then w105 else
  t185)
private def t187 : Cert := .grow 5 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w127 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  if j = 6 then w105 else
  if j = 8 then w125 else
  w80)
private def t188 : Cert := .grow 8 (fun j =>
  if j = 0 then w136 else
  if j = 1 then .leaf 0 1 [2,5,7,8] else
  if j = 2 then .leaf 2 8 [5,7] else
  if j = 3 then .leaf 0 1 [2,7,8,3] else
  if j = 4 then w137 else
  if j = 5 then w125 else
  if j = 6 then .leaf 0 3 [2,7,8,6,4,1] else
  t187)
private def t189 : Cert := .grow 3 (fun j =>
  if j = 2 then w3 else
  if j = 4 then w21 else
  if j = 5 then w84 else
  if j = 6 then w138 else
  if j = 7 then w112 else
  if j = 8 then w139 else
  .leaf 0 3 [2,4,6,8,7,9])
private def t190 : Cert := .grow 3 (fun j =>
  if j = 2 then w3 else
  if j = 4 then w21 else
  if j = 5 then w85 else
  if j = 6 then w138 else
  if j = 7 then w112 else
  if j = 8 then .leaf 0 3 [2,4,6,9,7,8] else
  w140)
private def t191 : Cert := .grow 6 (fun j =>
  if j = 0 then w81 else
  if j = 1 then w82 else
  if j = 2 then w83 else
  if j = 3 then w138 else
  if j = 5 then w105 else
  if j = 7 then w135 else
  if j = 8 then t189 else
  t190)
private def t192 : Cert := .grow 6 (fun j =>
  if j = 0 then w86 else
  if j = 1 then w87 else
  if j = 2 then w83 else
  if j = 3 then w25 else
  if j = 5 then w105 else
  if j = 7 then w135 else
  if j = 8 then .leaf 0 3 [2,5,7,8,6,4] else
  .leaf 0 3 [2,5,7,9,6,4])
private def t193 : Cert := .grow 4 (fun j =>
  if j = 0 then w88 else
  if j = 2 then t191 else
  if j = 3 then t192 else
  if j = 5 then w27 else
  if j = 7 then w116 else
  if j = 8 then w137 else
  .leaf 0 3 [2,5,7,9,4,1])
private def t194 : Cert := .grow 7 (fun j =>
  if j = 0 then w133 else
  if j = 1 then w134 else
  if j = 2 then t188 else
  if j = 3 then w112 else
  if j = 4 then w116 else
  if j = 6 then w135 else
  t193)
private def t195 : Cert := .grow 7 (fun j =>
  if j = 0 then w133 else
  if j = 1 then w134 else
  if j = 2 then t186 else
  if j = 3 then w112 else
  if j = 4 then w116 else
  if j = 6 then w135 else
  t194)
private def t196 : Cert := .grow 5 (fun j =>
  if j = 0 then t179 else
  if j = 1 then t183 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  if j = 6 then w105 else
  t195)
private def t197 : Cert := .grow 4 (fun j =>
  if j = 0 then w88 else
  if j = 2 then t168 else
  if j = 3 then t175 else
  if j = 5 then w27 else
  t196)
private def t198 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 3 then t157 else
  if j = 4 then t163 else
  t197)
private def t199 : Cert := .grow 9 (fun j =>
  if j = 0 then w144 else
  if j = 1 then w145 else
  if j = 2 then w146 else
  if j = 3 then w147 else
  if j = 5 then w148 else
  if j = 6 then w149 else
  if j = 7 then w150 else
  w151)
private def t200 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w142 else
  if j = 3 then w4 else
  if j = 6 then w8 else
  if j = 7 then w143 else
  if j = 8 then .leaf 0 3 [2,1,5,4,8,6] else
  t199)
private def t201 : Cert := .grow 9 (fun j =>
  if j = 0 then w144 else
  if j = 1 then w145 else
  if j = 2 then w146 else
  if j = 3 then w147 else
  if j = 5 then w148 else
  if j = 6 then w149 else
  if j = 7 then w150 else
  w151)
private def t202 : Cert := .grow 5 (fun j =>
  if j = 0 then w60 else
  if j = 2 then w126 else
  if j = 3 then w62 else
  if j = 4 then t201 else
  if j = 6 then w141 else
  if j = 7 then w152 else
  if j = 8 then w153 else
  w148)
private def t203 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w3 else
  if j = 3 then w4 else
  if j = 5 then t200 else
  if j = 6 then w8 else
  if j = 7 then w10 else
  if j = 8 then w11 else
  t202)
private def t204 : Cert := .grow 6 (fun j =>
  if j = 0 then w5 else
  if j = 1 then w6 else
  if j = 2 then w7 else
  if j = 4 then w8 else
  if j = 5 then w141 else
  t203)
private def t205 : Cert := .grow 6 (fun j =>
  if j = 0 then w5 else
  if j = 1 then w6 else
  if j = 2 then w7 else
  if j = 4 then w8 else
  if j = 5 then w141 else
  t204)
private def t206 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 4 then w4 else
  if j = 5 then w62 else
  t205)
private def t207 : Cert := .grow 6 (fun j =>
  if j = 0 then w23 else
  if j = 1 then w24 else
  if j = 2 then w7 else
  if j = 4 then w25 else
  if j = 5 then w154 else
  if j = 8 then w11 else
  w17)
private def t208 : Cert := .grow 8 (fun j =>
  if j = 0 then w28 else
  if j = 1 then w29 else
  if j = 2 then w30 else
  if j = 3 then w31 else
  if j = 5 then .leaf 0 1 [3,4,8,5] else
  if j = 6 then w11 else
  if j = 7 then w19 else
  t207)
private def t209 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w21 else
  if j = 5 then w155 else
  if j = 6 then w25 else
  if j = 7 then w10 else
  t208)
private def t210 : Cert := .grow 6 (fun j =>
  if j = 0 then w23 else
  if j = 1 then w24 else
  if j = 2 then w7 else
  if j = 4 then w25 else
  if j = 5 then w154 else
  t209)
private def t211 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w4 else
  if j = 5 then w50 else
  t210)
private def t212 : Cert := .grow 6 (fun j =>
  if j = 0 then w156 else
  if j = 1 then w157 else
  if j = 2 then w7 else
  if j = 4 then w25 else
  if j = 5 then w154 else
  if j = 8 then w153 else
  .leaf 0 3 [2,1,5,8,9,6])
private def t213 : Cert := .grow 8 (fun j =>
  if j = 0 then w73 else
  if j = 1 then w74 else
  if j = 2 then .leaf 0 1 [2,8,5] else
  if j = 3 then .leaf 0 1 [3,8,5] else
  if j = 4 then w52 else
  if j = 6 then w153 else
  if j = 7 then .leaf 0 3 [2,1,5,8,7,6] else
  t212)
private def t214 : Cert := .grow 5 (fun j =>
  if j = 0 then w60 else
  if j = 2 then w22 else
  if j = 4 then w33 else
  if j = 6 then w154 else
  if j = 7 then w152 else
  t213)
private def t215 : Cert := .grow 6 (fun j =>
  if j = 0 then w156 else
  if j = 1 then w157 else
  if j = 2 then w7 else
  if j = 4 then w25 else
  if j = 5 then w154 else
  t214)
private def t216 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w62 else
  if j = 4 then w50 else
  t215)
private def t217 : Cert := .grow 7 (fun j =>
  if j = 0 then .leaf 0 7 [6,3] else
  if j = 1 then .leaf 0 1 [6,3,7] else
  if j = 2 then w57 else
  if j = 4 then w37 else
  if j = 5 then w63 else
  if j = 6 then w158 else
  w16)
private def t218 : Cert := .grow 6 (fun j =>
  if j = 1 then w159 else
  if j = 2 then w7 else
  if j = 4 then w25 else
  if j = 5 then w154 else
  if j = 7 then w158 else
  if j = 8 then w160 else
  t217)
private def t219 : Cert := .grow 7 (fun j =>
  if j = 0 then .leaf 0 7 [6,3] else
  if j = 1 then .leaf 0 1 [6,3,7] else
  if j = 2 then w57 else
  if j = 4 then w37 else
  if j = 5 then w63 else
  if j = 6 then w158 else
  t218)
private def t220 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w5 else
  if j = 4 then w23 else
  if j = 5 then w156 else
  t219)
private def t221 : Cert := .grow 9 (fun j =>
  if j = 0 then w15 else
  if j = 1 then .leaf 0 1 [3,6,9] else
  if j = 2 then .leaf 0 1 [2,9,6] else
  if j = 3 then .leaf 0 1 [3,9,6] else
  if j = 4 then .leaf 0 1 [3,6,9,4] else
  if j = 5 then .leaf 0 1 [3,6,9,5] else
  if j = 7 then .leaf 0 1 [3,7,9,6] else
  .leaf 0 3 [2,1,6,9,8,7])
private def t222 : Cert := .grow 6 (fun j =>
  if j = 0 then w159 else
  if j = 2 then w7 else
  if j = 4 then w25 else
  if j = 5 then w154 else
  if j = 7 then w161 else
  if j = 8 then .leaf 0 1 [3,7,8,6] else
  t221)
private def t223 : Cert := .grow 7 (fun j =>
  if j = 0 then .leaf 0 1 [7,3,6] else
  if j = 1 then .leaf 1 7 [6,3] else
  if j = 2 then w57 else
  if j = 4 then w37 else
  if j = 5 then w63 else
  if j = 6 then w161 else
  t222)
private def t224 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w6 else
  if j = 4 then w24 else
  if j = 5 then w157 else
  t223)
private def t225 : Cert := .grow 7 (fun j =>
  if j = 0 then w12 else
  if j = 1 then w162 else
  if j = 2 then w57 else
  if j = 4 then w10 else
  if j = 5 then w152 else
  if j = 8 then w160 else
  w164)
private def t226 : Cert := .grow 8 (fun j =>
  if j = 0 then .leaf 0 8 [3,6] else
  if j = 1 then .leaf 0 1 [3,6,8] else
  if j = 2 then .leaf 0 1 [3,6,8,2] else
  if j = 3 then w163 else
  if j = 4 then .leaf 0 3 [2,1,4,8,6,7] else
  if j = 5 then .leaf 0 3 [2,1,5,8,6,7] else
  if j = 7 then w160 else
  t225)
private def t227 : Cert := .grow 6 (fun j =>
  if j = 0 then w158 else
  if j = 1 then w161 else
  if j = 2 then w7 else
  if j = 4 then w25 else
  if j = 5 then w154 else
  t226)
private def t228 : Cert := .grow 6 (fun j =>
  if j = 0 then w158 else
  if j = 1 then w161 else
  if j = 2 then w7 else
  if j = 4 then w25 else
  if j = 5 then w154 else
  if j = 8 then w160 else
  w165)
private def t229 : Cert := .grow 8 (fun j =>
  if j = 0 then w77 else
  if j = 1 then .leaf 0 1 [3,6,7,8] else
  if j = 2 then w78 else
  if j = 3 then .leaf 3 8 [6,7] else
  if j = 4 then w19 else
  if j = 5 then .leaf 0 3 [2,1,5,8,7,6] else
  if j = 6 then w160 else
  t228)
private def t230 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 3 then w21 else
  if j = 5 then w142 else
  if j = 6 then w25 else
  if j = 7 then w10 else
  if j = 8 then w19 else
  w150)
private def t231 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w21 else
  if j = 5 then w155 else
  if j = 6 then w25 else
  if j = 7 then w10 else
  if j = 8 then w19 else
  w150)
private def t232 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w142 else
  if j = 3 then w155 else
  if j = 6 then w25 else
  if j = 7 then w143 else
  if j = 8 then w19 else
  w150)
private def t233 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then t230 else
  if j = 3 then t231 else
  if j = 5 then t232 else
  if j = 6 then w25 else
  if j = 7 then w10 else
  if j = 8 then w19 else
  w150)
private def t234 : Cert := .grow 7 (fun j =>
  if j = 0 then w12 else
  if j = 1 then w162 else
  if j = 2 then w14 else
  if j = 3 then t229 else
  if j = 4 then w10 else
  if j = 5 then w152 else
  t233)
private def t235 : Cert := .grow 7 (fun j =>
  if j = 0 then w12 else
  if j = 1 then w162 else
  if j = 2 then w14 else
  if j = 3 then t227 else
  if j = 4 then w10 else
  if j = 5 then w152 else
  t234)
private def t236 : Cert := .grow 6 (fun j =>
  if j = 0 then t220 else
  if j = 1 then t224 else
  if j = 2 then w7 else
  if j = 4 then w25 else
  if j = 5 then w154 else
  t235)
private def t237 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then t206 else
  if j = 4 then t211 else
  if j = 5 then t216 else
  t236)
private def t238 : Cert := .grow 9 (fun j =>
  if j = 0 then w144 else
  if j = 1 then w145 else
  if j = 2 then w146 else
  if j = 3 then w147 else
  if j = 5 then w148 else
  if j = 6 then w149 else
  if j = 7 then w150 else
  w151)
private def t239 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w142 else
  if j = 3 then w4 else
  if j = 6 then w8 else
  if j = 7 then w143 else
  if j = 8 then .leaf 0 3 [2,1,5,4,8,6] else
  t238)
private def t240 : Cert := .grow 9 (fun j =>
  if j = 0 then w144 else
  if j = 1 then w145 else
  if j = 2 then w146 else
  if j = 3 then w147 else
  if j = 5 then w148 else
  if j = 6 then w149 else
  if j = 7 then w150 else
  w151)
private def t241 : Cert := .grow 5 (fun j =>
  if j = 0 then w60 else
  if j = 2 then w126 else
  if j = 3 then w62 else
  if j = 4 then t240 else
  if j = 6 then w141 else
  if j = 7 then w152 else
  if j = 8 then w153 else
  w148)
private def t242 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w3 else
  if j = 3 then w4 else
  if j = 5 then t239 else
  if j = 6 then w8 else
  if j = 7 then w10 else
  if j = 8 then w11 else
  t241)
private def t243 : Cert := .grow 6 (fun j =>
  if j = 0 then w5 else
  if j = 1 then w6 else
  if j = 2 then w7 else
  if j = 4 then w8 else
  if j = 5 then w141 else
  t242)
private def t244 : Cert := .grow 6 (fun j =>
  if j = 0 then w5 else
  if j = 1 then w6 else
  if j = 2 then w7 else
  if j = 4 then w8 else
  if j = 5 then w141 else
  t243)
private def t245 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 4 then w4 else
  if j = 5 then w62 else
  t244)
private def t246 : Cert := .grow 9 (fun j =>
  if j = 0 then w144 else
  if j = 1 then w145 else
  if j = 2 then w146 else
  if j = 3 then w147 else
  if j = 5 then w148 else
  if j = 6 then w97 else
  if j = 7 then .leaf 0 3 [2,6,7,9,4,1] else
  .leaf 0 3 [2,6,8,9,4,1])
private def t247 : Cert := .grow 4 (fun j =>
  if j = 0 then w88 else
  if j = 2 then w142 else
  if j = 3 then w4 else
  if j = 6 then w83 else
  if j = 7 then w92 else
  if j = 8 then w93 else
  t246)
private def t248 : Cert := .grow 9 (fun j =>
  if j = 0 then w144 else
  if j = 1 then w145 else
  if j = 2 then w146 else
  if j = 3 then w147 else
  if j = 5 then w148 else
  if j = 6 then w97 else
  if j = 7 then .leaf 0 3 [2,6,7,9,4,1] else
  .leaf 0 3 [2,6,8,9,4,1])
private def t249 : Cert := .grow 5 (fun j =>
  if j = 0 then w124 else
  if j = 2 then w126 else
  if j = 3 then w62 else
  if j = 4 then t248 else
  if j = 6 then w166 else
  if j = 7 then w167 else
  if j = 8 then w168 else
  w148)
private def t250 : Cert := .grow 4 (fun j =>
  if j = 0 then w88 else
  if j = 2 then w3 else
  if j = 3 then w4 else
  if j = 5 then t247 else
  if j = 6 then w83 else
  if j = 7 then w92 else
  if j = 8 then w93 else
  t249)
private def t251 : Cert := .grow 5 (fun j =>
  if j = 0 then w170 else
  if j = 2 then .leaf 0 4 [2,5] else
  if j = 3 then w62 else
  if j = 6 then w166 else
  if j = 7 then w167 else
  if j = 8 then w168 else
  w171)
private def t252 : Cert := .grow 5 (fun j =>
  if j = 0 then w170 else
  if j = 2 then w126 else
  if j = 3 then w62 else
  if j = 4 then t251 else
  if j = 6 then w166 else
  if j = 7 then w167 else
  if j = 8 then w168 else
  w171)
private def t253 : Cert := .grow 5 (fun j =>
  if j = 0 then w170 else
  if j = 2 then .leaf 0 4 [2,5] else
  if j = 3 then w62 else
  if j = 6 then w166 else
  if j = 7 then w167 else
  if j = 8 then w168 else
  w171)
private def t254 : Cert := .grow 4 (fun j =>
  if j = 0 then t253 else
  if j = 2 then w142 else
  if j = 3 then w4 else
  if j = 6 then w83 else
  if j = 7 then w92 else
  if j = 8 then w93 else
  w147)
private def t255 : Cert := .grow 4 (fun j =>
  if j = 0 then t252 else
  if j = 2 then w3 else
  if j = 3 then w4 else
  if j = 5 then t254 else
  if j = 6 then w83 else
  if j = 7 then w92 else
  if j = 8 then w93 else
  w147)
private def t256 : Cert := .grow 3 (fun j =>
  if j = 1 then t250 else
  if j = 4 then w4 else
  if j = 5 then w62 else
  if j = 6 then w7 else
  if j = 7 then w169 else
  if j = 8 then .leaf 2 6 [3,8] else
  t255)
private def t257 : Cert := .grow 6 (fun j =>
  if j = 0 then w89 else
  if j = 1 then w90 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w166 else
  t256)
private def t258 : Cert := .grow 6 (fun j =>
  if j = 0 then w89 else
  if j = 1 then w90 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w166 else
  t257)
private def t259 : Cert := .grow 2 (fun j =>
  if j = 1 then t245 else
  if j = 4 then w3 else
  if j = 5 then w126 else
  t258)
private def t260 : Cert := .grow 9 (fun j =>
  if j = 0 then w172 else
  if j = 1 then w173 else
  if j = 2 then w174 else
  if j = 4 then w175 else
  if j = 5 then w69 else
  if j = 6 then w140 else
  if j = 7 then .leaf 0 3 [2,1,4,6,7,9] else
  .leaf 0 3 [2,1,4,6,8,9])
private def t261 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w62 else
  if j = 4 then w21 else
  if j = 6 then w25 else
  if j = 7 then w64 else
  if j = 8 then w139 else
  t260)
private def t262 : Cert := .grow 9 (fun j =>
  if j = 0 then w172 else
  if j = 1 then w173 else
  if j = 2 then w174 else
  if j = 4 then w175 else
  if j = 5 then w69 else
  if j = 6 then w140 else
  if j = 7 then .leaf 0 3 [2,1,4,6,7,9] else
  .leaf 0 3 [2,1,4,6,8,9])
private def t263 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w3 else
  if j = 4 then w21 else
  if j = 5 then t262 else
  if j = 6 then w25 else
  if j = 7 then w64 else
  w139)
private def t264 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w3 else
  if j = 4 then w21 else
  if j = 5 then t261 else
  if j = 6 then w25 else
  if j = 7 then w64 else
  if j = 8 then w139 else
  t263)
private def t265 : Cert := .grow 6 (fun j =>
  if j = 0 then w81 else
  if j = 1 then w82 else
  if j = 2 then w83 else
  if j = 3 then w25 else
  if j = 5 then .leaf 0 1 [2,4,6,5] else
  t264)
private def t266 : Cert := .grow 6 (fun j =>
  if j = 0 then w81 else
  if j = 1 then w82 else
  if j = 2 then w83 else
  if j = 3 then w25 else
  if j = 5 then .leaf 0 1 [2,4,6,5] else
  t265)
private def t267 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 3 then w21 else
  if j = 5 then w142 else
  t266)
private def t268 : Cert := .grow 9 (fun j =>
  if j = 0 then w172 else
  if j = 1 then w173 else
  if j = 2 then w174 else
  if j = 4 then .leaf 0 4 [3,9] else
  if j = 5 then w69 else
  if j = 6 then .leaf 0 4 [2,6,9,3,5,1] else
  if j = 7 then .leaf 1 5 [4,2,6,7,9,3] else
  .leaf 1 5 [4,2,6,8,9,3])
private def t269 : Cert := .grow 3 (fun j =>
  if j = 1 then w88 else
  if j = 2 then w62 else
  if j = 4 then w21 else
  if j = 6 then w7 else
  if j = 7 then .leaf 0 4 [2,6,7,3,5,1] else
  if j = 8 then .leaf 0 4 [2,6,8,3,5,1] else
  t268)
private def t270 : Cert := .grow 9 (fun j =>
  if j = 0 then w66 else
  if j = 1 then w67 else
  if j = 2 then w68 else
  if j = 3 then w69 else
  if j = 4 then w178 else
  if j = 6 then w179 else
  if j = 7 then w180 else
  w181)
private def t271 : Cert := .grow 5 (fun j =>
  if j = 0 then w170 else
  if j = 2 then .leaf 0 1 [4,2,5] else
  if j = 3 then t270 else
  if j = 4 then w142 else
  if j = 6 then w166 else
  if j = 7 then w167 else
  w168)
private def t272 : Cert := .grow 5 (fun j =>
  if j = 0 then w170 else
  if j = 2 then .leaf 0 1 [4,2,5] else
  if j = 3 then t269 else
  if j = 4 then w142 else
  if j = 6 then w166 else
  if j = 7 then w167 else
  if j = 8 then w168 else
  t271)
private def t273 : Cert := .grow 9 (fun j =>
  if j = 0 then .leaf 0 9 [2,4] else
  if j = 1 then .leaf 0 1 [2,4,9] else
  if j = 2 then w146 else
  if j = 3 then w175 else
  if j = 5 then w178 else
  if j = 6 then w97 else
  if j = 7 then w182 else
  w183)
private def t274 : Cert := .grow 9 (fun j =>
  if j = 0 then .leaf 0 9 [2,4] else
  if j = 1 then .leaf 0 1 [2,4,9] else
  if j = 2 then w146 else
  if j = 3 then w175 else
  if j = 5 then w178 else
  if j = 6 then w97 else
  if j = 7 then w182 else
  w183)
private def t275 : Cert := .grow 5 (fun j =>
  if j = 0 then t274 else
  if j = 2 then w22 else
  if j = 4 then w142 else
  if j = 6 then w166 else
  if j = 7 then w167 else
  if j = 8 then w168 else
  w178)
private def t276 : Cert := .grow 5 (fun j =>
  if j = 0 then t273 else
  if j = 2 then w103 else
  if j = 3 then t275 else
  if j = 4 then w142 else
  if j = 6 then w166 else
  if j = 7 then w167 else
  if j = 8 then w168 else
  w178)
private def t277 : Cert := .grow 4 (fun j =>
  if j = 0 then t272 else
  if j = 3 then w21 else
  if j = 5 then w142 else
  if j = 6 then w83 else
  if j = 7 then w92 else
  if j = 8 then w93 else
  t276)
private def t278 : Cert := .grow 6 (fun j =>
  if j = 0 then w176 else
  if j = 1 then w177 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w166 else
  t277)
private def t279 : Cert := .grow 6 (fun j =>
  if j = 0 then w176 else
  if j = 1 then w177 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w166 else
  t278)
private def t280 : Cert := .grow 2 (fun j =>
  if j = 1 then t267 else
  if j = 3 then w3 else
  if j = 5 then w103 else
  t279)
private def t281 : Cert := .grow 9 (fun j =>
  if j = 0 then w186 else
  if j = 1 then w187 else
  if j = 2 then w174 else
  if j = 4 then w175 else
  if j = 5 then w69 else
  if j = 6 then .leaf 0 1 [3,9,6,5] else
  if j = 7 then .leaf 0 3 [2,1,5,6,7,9] else
  .leaf 0 3 [2,1,5,6,8,9])
private def t282 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w4 else
  if j = 5 then w22 else
  if j = 6 then w154 else
  if j = 7 then w184 else
  if j = 8 then w185 else
  t281)
private def t283 : Cert := .grow 9 (fun j =>
  if j = 0 then w186 else
  if j = 1 then w187 else
  if j = 2 then w174 else
  if j = 4 then w175 else
  if j = 5 then w69 else
  if j = 6 then .leaf 0 1 [3,9,6,5] else
  if j = 7 then .leaf 0 3 [2,1,5,6,7,9] else
  .leaf 0 3 [2,1,5,6,8,9])
private def t284 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w126 else
  if j = 4 then t283 else
  if j = 5 then w22 else
  if j = 6 then w154 else
  if j = 7 then w184 else
  w185)
private def t285 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w126 else
  if j = 4 then t282 else
  if j = 5 then w22 else
  if j = 6 then w154 else
  if j = 7 then w184 else
  if j = 8 then w185 else
  t284)
private def t286 : Cert := .grow 6 (fun j =>
  if j = 0 then .leaf 0 6 [2,5] else
  if j = 1 then .leaf 0 1 [2,5,6] else
  if j = 2 then w166 else
  if j = 3 then w154 else
  if j = 4 then w105 else
  t285)
private def t287 : Cert := .grow 6 (fun j =>
  if j = 0 then .leaf 0 6 [2,5] else
  if j = 1 then .leaf 0 1 [2,5,6] else
  if j = 2 then w166 else
  if j = 3 then w154 else
  if j = 4 then w105 else
  t286)
private def t288 : Cert := .grow 5 (fun j =>
  if j = 0 then w60 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  t287)
private def t289 : Cert := .grow 9 (fun j =>
  if j = 0 then w186 else
  if j = 1 then w187 else
  if j = 2 then w174 else
  if j = 4 then w175 else
  if j = 5 then .leaf 0 5 [3,9] else
  if j = 6 then .leaf 0 5 [2,6,9,3,4,1] else
  if j = 7 then .leaf 1 5 [4,3,9,7,6,2] else
  .leaf 1 5 [4,3,9,8,6,2])
private def t290 : Cert := .grow 3 (fun j =>
  if j = 1 then w124 else
  if j = 2 then w4 else
  if j = 5 then w22 else
  if j = 6 then w7 else
  if j = 7 then .leaf 0 5 [2,6,7,3,4,1] else
  if j = 8 then .leaf 0 5 [2,6,8,3,4,1] else
  t289)
private def t291 : Cert := .grow 9 (fun j =>
  if j = 0 then .leaf 0 9 [3,4] else
  if j = 1 then .leaf 0 1 [3,4,9] else
  if j = 2 then w146 else
  if j = 3 then w175 else
  if j = 5 then w131 else
  if j = 6 then w97 else
  if j = 7 then w182 else
  w183)
private def t292 : Cert := .grow 4 (fun j =>
  if j = 0 then w170 else
  if j = 2 then w102 else
  if j = 3 then t291 else
  if j = 5 then w27 else
  if j = 6 then w83 else
  if j = 7 then w92 else
  w93)
private def t293 : Cert := .grow 4 (fun j =>
  if j = 0 then w170 else
  if j = 2 then w102 else
  if j = 3 then t290 else
  if j = 5 then w27 else
  if j = 6 then w83 else
  if j = 7 then w92 else
  if j = 8 then w93 else
  t292)
private def t294 : Cert := .grow 9 (fun j =>
  if j = 0 then w129 else
  if j = 1 then w130 else
  if j = 2 then w68 else
  if j = 3 then w69 else
  if j = 4 then w131 else
  if j = 6 then w179 else
  if j = 7 then w180 else
  w181)
private def t295 : Cert := .grow 9 (fun j =>
  if j = 0 then w129 else
  if j = 1 then w130 else
  if j = 2 then w68 else
  if j = 3 then w69 else
  if j = 4 then w131 else
  if j = 6 then w179 else
  if j = 7 then w180 else
  w181)
private def t296 : Cert := .grow 4 (fun j =>
  if j = 0 then t295 else
  if j = 2 then w21 else
  if j = 5 then w27 else
  if j = 6 then w83 else
  if j = 7 then w92 else
  if j = 8 then w93 else
  w131)
private def t297 : Cert := .grow 4 (fun j =>
  if j = 0 then t294 else
  if j = 2 then w103 else
  if j = 3 then t296 else
  if j = 5 then w27 else
  if j = 6 then w83 else
  if j = 7 then w92 else
  if j = 8 then w93 else
  w131)
private def t298 : Cert := .grow 5 (fun j =>
  if j = 0 then t293 else
  if j = 3 then w22 else
  if j = 4 then w27 else
  if j = 6 then w166 else
  if j = 7 then w167 else
  if j = 8 then w168 else
  t297)
private def t299 : Cert := .grow 6 (fun j =>
  if j = 0 then w188 else
  if j = 1 then w189 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w166 else
  t298)
private def t300 : Cert := .grow 6 (fun j =>
  if j = 0 then w188 else
  if j = 1 then w189 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w166 else
  t299)
private def t301 : Cert := .grow 2 (fun j =>
  if j = 1 then t288 else
  if j = 3 then w126 else
  if j = 4 then w103 else
  t300)
private def t302 : Cert := .grow 5 (fun j =>
  if j = 0 then w60 else
  if j = 2 then w188 else
  if j = 3 then w50 else
  if j = 4 then w155 else
  if j = 6 then w166 else
  if j = 7 then w167 else
  if j = 8 then .leaf 0 6 [3,4,1,5,8,7] else
  .leaf 0 6 [3,4,1,5,9,7])
private def t303 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w142 else
  if j = 3 then w155 else
  if j = 6 then w83 else
  if j = 7 then w92 else
  if j = 8 then .leaf 0 6 [2,1,5,4,8,7] else
  .leaf 0 6 [2,1,5,4,9,7])
private def t304 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w176 else
  if j = 3 then t302 else
  if j = 5 then t303 else
  if j = 6 then w83 else
  if j = 7 then w92 else
  if j = 8 then .leaf 0 1 [6,7,8,4] else
  .leaf 0 1 [6,7,9,4])
private def t305 : Cert := .grow 7 (fun j =>
  if j = 0 then w94 else
  if j = 1 then w95 else
  if j = 2 then w190 else
  if j = 3 then w158 else
  if j = 4 then w92 else
  if j = 5 then w167 else
  t304)
private def t306 : Cert := .grow 7 (fun j =>
  if j = 0 then w94 else
  if j = 1 then w95 else
  if j = 2 then w190 else
  if j = 3 then w158 else
  if j = 4 then w92 else
  if j = 5 then w167 else
  t305)
private def t307 : Cert := .grow 6 (fun j =>
  if j = 1 then w159 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w166 else
  t306)
private def t308 : Cert := .grow 5 (fun j =>
  if j = 0 then .leaf 0 6 [5,1] else
  if j = 2 then w188 else
  if j = 3 then w50 else
  if j = 4 then w155 else
  if j = 6 then w166 else
  if j = 7 then w127 else
  if j = 8 then w128 else
  w132)
private def t309 : Cert := .grow 4 (fun j =>
  if j = 0 then w191 else
  if j = 2 then w142 else
  if j = 3 then w155 else
  if j = 6 then w83 else
  if j = 7 then w36 else
  if j = 8 then w53 else
  w192)
private def t310 : Cert := .grow 4 (fun j =>
  if j = 0 then w191 else
  if j = 2 then w176 else
  if j = 3 then t308 else
  if j = 5 then t309 else
  if j = 6 then w83 else
  if j = 7 then w36 else
  if j = 8 then w53 else
  w192)
private def t311 : Cert := .grow 6 (fun j =>
  if j = 1 then t310 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w166 else
  if j = 7 then w190 else
  if j = 8 then w193 else
  w98)
private def t312 : Cert := .grow 7 (fun j =>
  if j = 0 then .leaf 0 7 [6,2] else
  if j = 1 then .leaf 0 1 [6,2,7] else
  if j = 3 then w57 else
  if j = 4 then w36 else
  if j = 5 then w127 else
  if j = 6 then w190 else
  t311)
private def t313 : Cert := .grow 7 (fun j =>
  if j = 0 then .leaf 0 7 [6,2] else
  if j = 1 then .leaf 0 1 [6,2,7] else
  if j = 3 then w57 else
  if j = 4 then w36 else
  if j = 5 then w127 else
  if j = 6 then w190 else
  t312)
private def t314 : Cert := .grow 2 (fun j =>
  if j = 1 then t307 else
  if j = 3 then w89 else
  if j = 4 then w176 else
  if j = 5 then w188 else
  t313)
private def t315 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w4 else
  if j = 5 then w50 else
  if j = 6 then w7 else
  if j = 7 then w161 else
  if j = 8 then w195 else
  w196)
private def t316 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w62 else
  if j = 4 then w50 else
  if j = 6 then w7 else
  if j = 7 then w161 else
  if j = 8 then w195 else
  w196)
private def t317 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w90 else
  if j = 4 then t315 else
  if j = 5 then t316 else
  if j = 6 then w7 else
  if j = 7 then w161 else
  if j = 8 then w195 else
  w196)
private def t318 : Cert := .grow 7 (fun j =>
  if j = 0 then w94 else
  if j = 1 then w95 else
  if j = 2 then w194 else
  if j = 3 then w161 else
  if j = 4 then w92 else
  if j = 5 then w167 else
  t317)
private def t319 : Cert := .grow 7 (fun j =>
  if j = 0 then w94 else
  if j = 1 then w95 else
  if j = 2 then w194 else
  if j = 3 then w161 else
  if j = 4 then w92 else
  if j = 5 then w167 else
  t318)
private def t320 : Cert := .grow 6 (fun j =>
  if j = 0 then w159 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w166 else
  t319)
private def t321 : Cert := .grow 5 (fun j =>
  if j = 0 then .leaf 0 6 [5,1] else
  if j = 2 then w188 else
  if j = 3 then w50 else
  if j = 4 then w155 else
  if j = 6 then w166 else
  if j = 7 then w127 else
  if j = 8 then w128 else
  w132)
private def t322 : Cert := .grow 4 (fun j =>
  if j = 0 then w191 else
  if j = 2 then w142 else
  if j = 3 then w155 else
  if j = 6 then w83 else
  if j = 7 then w36 else
  if j = 8 then w53 else
  w192)
private def t323 : Cert := .grow 4 (fun j =>
  if j = 0 then w191 else
  if j = 2 then w176 else
  if j = 3 then t321 else
  if j = 5 then t322 else
  if j = 6 then w83 else
  if j = 7 then w36 else
  if j = 8 then w53 else
  w192)
private def t324 : Cert := .grow 6 (fun j =>
  if j = 0 then t323 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w166 else
  if j = 7 then w194 else
  if j = 8 then .leaf 0 1 [2,7,8,6] else
  .leaf 0 1 [2,7,9,6])
private def t325 : Cert := .grow 7 (fun j =>
  if j = 0 then .leaf 0 1 [7,2,6] else
  if j = 1 then .leaf 1 7 [6,2] else
  if j = 3 then w57 else
  if j = 4 then w36 else
  if j = 5 then w127 else
  if j = 6 then w194 else
  t324)
private def t326 : Cert := .grow 7 (fun j =>
  if j = 0 then .leaf 0 1 [7,2,6] else
  if j = 1 then .leaf 1 7 [6,2] else
  if j = 3 then w57 else
  if j = 4 then w36 else
  if j = 5 then w127 else
  if j = 6 then w194 else
  t325)
private def t327 : Cert := .grow 2 (fun j =>
  if j = 1 then t320 else
  if j = 3 then w90 else
  if j = 4 then w177 else
  if j = 5 then w189 else
  t326)
private def t328 : Cert := .grow 8 (fun j =>
  if j = 0 then w197 else
  if j = 1 then w198 else
  if j = 2 then w199 else
  if j = 4 then w93 else
  if j = 5 then w168 else
  if j = 7 then w193 else
  w164)
private def t329 : Cert := .grow 8 (fun j =>
  if j = 0 then w197 else
  if j = 1 then w198 else
  if j = 2 then .leaf 2 8 [7,6] else
  if j = 3 then t328 else
  if j = 4 then w93 else
  if j = 5 then w168 else
  if j = 7 then w193 else
  w164)
private def t330 : Cert := .grow 7 (fun j =>
  if j = 0 then w94 else
  if j = 1 then w95 else
  if j = 3 then w57 else
  if j = 4 then w92 else
  if j = 5 then w167 else
  if j = 8 then w193 else
  t329)
private def t331 : Cert := .grow 6 (fun j =>
  if j = 0 then w190 else
  if j = 1 then w194 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w166 else
  t330)
private def t332 : Cert := .grow 5 (fun j =>
  if j = 0 then .leaf 0 5 [3,7,6,2,4,1] else
  if j = 2 then w103 else
  if j = 3 then .leaf 1 5 [4,2,6,8,7,3] else
  if j = 4 then w142 else
  if j = 6 then .leaf 0 3 [2,4,1,5,6,7] else
  if j = 7 then w167 else
  if j = 8 then .leaf 0 3 [2,4,1,5,8,7] else
  .leaf 1 5 [4,2,6,7,8,9])
private def t333 : Cert := .grow 4 (fun j =>
  if j = 0 then .leaf 0 4 [3,7,6,2,5,1] else
  if j = 2 then w103 else
  if j = 3 then .leaf 1 5 [4,3,7,8,6,2] else
  if j = 5 then w27 else
  if j = 6 then .leaf 0 3 [2,5,1,4,6,7] else
  if j = 7 then w92 else
  if j = 8 then .leaf 0 3 [2,5,1,4,8,7] else
  .leaf 1 5 [4,9,8,7,6,2])
private def t334 : Cert := .grow 2 (fun j =>
  if j = 1 then .leaf 0 1 [3,7,6,2] else
  if j = 3 then w169 else
  if j = 4 then t332 else
  if j = 5 then t333 else
  if j = 7 then w57 else
  if j = 8 then w201 else
  .leaf 2 9 [6,8])
private def t335 : Cert := .grow 8 (fun j =>
  if j = 0 then w197 else
  if j = 1 then w200 else
  if j = 2 then w201 else
  if j = 3 then w163 else
  if j = 4 then w93 else
  if j = 5 then w168 else
  t334)
private def t336 : Cert := .grow 8 (fun j =>
  if j = 0 then w197 else
  if j = 1 then w198 else
  if j = 3 then w199 else
  if j = 4 then w93 else
  if j = 5 then w168 else
  if j = 7 then w201 else
  w164)
private def t337 : Cert := .grow 8 (fun j =>
  if j = 0 then w197 else
  if j = 1 then w200 else
  if j = 2 then w201 else
  if j = 3 then w163 else
  if j = 4 then w93 else
  if j = 5 then w168 else
  w164)
private def t338 : Cert := .grow 8 (fun j =>
  if j = 0 then w197 else
  if j = 1 then w198 else
  if j = 2 then t336 else
  if j = 3 then w163 else
  if j = 4 then w93 else
  if j = 5 then w168 else
  if j = 7 then t337 else
  w164)
private def t339 : Cert := .grow 7 (fun j =>
  if j = 0 then w94 else
  if j = 1 then w95 else
  if j = 2 then w57 else
  if j = 4 then w92 else
  if j = 5 then w167 else
  if j = 8 then t335 else
  t338)
private def t340 : Cert := .grow 6 (fun j =>
  if j = 0 then w158 else
  if j = 1 then w161 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w166 else
  t339)
private def t341 : Cert := .grow 8 (fun j =>
  if j = 0 then w136 else
  if j = 1 then w200 else
  if j = 2 then w199 else
  if j = 4 then w53 else
  if j = 5 then w128 else
  if j = 6 then w193 else
  w165)
private def t342 : Cert := .grow 8 (fun j =>
  if j = 0 then w136 else
  if j = 1 then w200 else
  if j = 2 then w201 else
  if j = 3 then t341 else
  if j = 4 then w53 else
  if j = 5 then w128 else
  if j = 6 then w193 else
  w165)
private def t343 : Cert := .grow 6 (fun j =>
  if j = 0 then w190 else
  if j = 1 then w194 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w166 else
  if j = 8 then w193 else
  t342)
private def t344 : Cert := .grow 5 (fun j =>
  if j = 0 then .leaf 0 5 [3,7,6,2,4,1] else
  if j = 2 then w103 else
  if j = 3 then .leaf 1 5 [4,2,6,8,7,3] else
  if j = 4 then w142 else
  if j = 6 then .leaf 0 3 [2,4,1,5,6,7] else
  if j = 7 then w167 else
  if j = 8 then .leaf 0 3 [2,4,1,5,8,7] else
  .leaf 1 5 [4,2,6,7,8,9])
private def t345 : Cert := .grow 4 (fun j =>
  if j = 0 then .leaf 0 4 [3,7,6,2,5,1] else
  if j = 2 then w103 else
  if j = 3 then .leaf 1 5 [4,3,7,8,6,2] else
  if j = 5 then w27 else
  if j = 6 then .leaf 0 3 [2,5,1,4,6,7] else
  if j = 7 then w92 else
  if j = 8 then .leaf 0 3 [2,5,1,4,8,7] else
  .leaf 1 5 [4,9,8,7,6,2])
private def t346 : Cert := .grow 2 (fun j =>
  if j = 1 then .leaf 0 1 [3,7,6,2] else
  if j = 3 then w169 else
  if j = 4 then t344 else
  if j = 5 then t345 else
  if j = 7 then w57 else
  if j = 8 then w201 else
  .leaf 2 9 [6,8])
private def t347 : Cert := .grow 8 (fun j =>
  if j = 0 then w197 else
  if j = 1 then w200 else
  if j = 2 then w201 else
  if j = 3 then w163 else
  if j = 4 then w93 else
  if j = 5 then w168 else
  t346)
private def t348 : Cert := .grow 8 (fun j =>
  if j = 0 then w77 else
  if j = 1 then w200 else
  if j = 2 then w199 else
  if j = 4 then w111 else
  if j = 5 then w65 else
  if j = 6 then w163 else
  w165)
private def t349 : Cert := .grow 8 (fun j =>
  if j = 0 then w197 else
  if j = 1 then w200 else
  if j = 2 then w201 else
  if j = 3 then w163 else
  if j = 4 then w93 else
  if j = 5 then w168 else
  w165)
private def t350 : Cert := .grow 8 (fun j =>
  if j = 0 then w77 else
  if j = 1 then w200 else
  if j = 2 then w201 else
  if j = 3 then t348 else
  if j = 4 then w111 else
  if j = 5 then w65 else
  if j = 6 then t349 else
  w165)
private def t351 : Cert := .grow 6 (fun j =>
  if j = 0 then w158 else
  if j = 1 then w161 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w166 else
  if j = 8 then t347 else
  t350)
private def t352 : Cert := .grow 5 (fun j =>
  if j = 0 then w60 else
  if j = 2 then w188 else
  if j = 3 then w50 else
  if j = 4 then w155 else
  if j = 6 then w166 else
  if j = 7 then w167 else
  if j = 8 then .leaf 0 6 [3,4,1,5,8,7] else
  .leaf 0 6 [3,4,1,5,9,7])
private def t353 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w142 else
  if j = 3 then w155 else
  if j = 6 then w83 else
  if j = 7 then w92 else
  if j = 8 then .leaf 0 6 [2,1,5,4,8,7] else
  .leaf 0 6 [2,1,5,4,9,7])
private def t354 : Cert := .grow 4 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w176 else
  if j = 3 then t352 else
  if j = 5 then t353 else
  if j = 6 then w83 else
  if j = 7 then w92 else
  if j = 8 then .leaf 0 1 [6,7,8,4] else
  .leaf 0 1 [6,7,9,4])
private def t355 : Cert := .grow 2 (fun j =>
  if j = 1 then t354 else
  if j = 3 then w89 else
  if j = 4 then w176 else
  if j = 5 then w188 else
  if j = 7 then w190 else
  if j = 8 then w201 else
  w202)
private def t356 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w4 else
  if j = 5 then w50 else
  if j = 6 then w7 else
  if j = 7 then w161 else
  if j = 8 then w195 else
  w196)
private def t357 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w62 else
  if j = 4 then w50 else
  if j = 6 then w7 else
  if j = 7 then w161 else
  if j = 8 then w195 else
  w196)
private def t358 : Cert := .grow 3 (fun j =>
  if j = 1 then w1 else
  if j = 2 then w90 else
  if j = 4 then t356 else
  if j = 5 then t357 else
  if j = 6 then w7 else
  if j = 7 then w161 else
  if j = 8 then w195 else
  w196)
private def t359 : Cert := .grow 2 (fun j =>
  if j = 1 then t358 else
  if j = 3 then w90 else
  if j = 4 then w177 else
  if j = 5 then w189 else
  if j = 7 then w194 else
  if j = 8 then .leaf 0 1 [2,8,7,6] else
  .leaf 0 1 [2,9,7,6])
private def t360 : Cert := .grow 5 (fun j =>
  if j = 0 then .leaf 0 5 [3,8,6,2,4,1] else
  if j = 2 then w103 else
  if j = 3 then .leaf 1 5 [4,2,6,7,8,3] else
  if j = 4 then w142 else
  if j = 6 then .leaf 0 3 [2,4,1,5,6,8] else
  if j = 7 then .leaf 0 3 [2,4,1,5,7,8] else
  if j = 8 then w168 else
  .leaf 1 5 [4,2,6,8,7,9])
private def t361 : Cert := .grow 4 (fun j =>
  if j = 0 then .leaf 0 4 [3,8,6,2,5,1] else
  if j = 2 then w103 else
  if j = 3 then .leaf 1 5 [4,3,8,7,6,2] else
  if j = 5 then w27 else
  if j = 6 then .leaf 0 3 [2,5,1,4,6,8] else
  if j = 7 then .leaf 0 3 [2,5,1,4,7,8] else
  if j = 8 then w93 else
  .leaf 1 5 [4,9,7,8,6,2])
private def t362 : Cert := .grow 2 (fun j =>
  if j = 1 then .leaf 0 1 [3,8,6,2] else
  if j = 3 then .leaf 2 6 [3,8] else
  if j = 4 then t360 else
  if j = 5 then t361 else
  if j = 7 then w193 else
  if j = 8 then w199 else
  w202)
private def t363 : Cert := .grow 8 (fun j =>
  if j = 0 then w197 else
  if j = 1 then w200 else
  if j = 2 then w201 else
  if j = 3 then t362 else
  if j = 4 then w93 else
  if j = 5 then w168 else
  w164)
private def t364 : Cert := .grow 5 (fun j =>
  if j = 0 then .leaf 0 5 [3,9,6,2,4,1] else
  if j = 2 then w103 else
  if j = 3 then .leaf 1 5 [4,2,6,7,9,3] else
  if j = 4 then w142 else
  if j = 6 then .leaf 0 3 [2,4,1,5,6,9] else
  if j = 7 then .leaf 0 3 [2,4,1,5,7,9] else
  if j = 8 then .leaf 1 5 [4,2,6,9,7,8] else
  w179)
private def t365 : Cert := .grow 4 (fun j =>
  if j = 0 then .leaf 0 4 [3,9,6,2,5,1] else
  if j = 2 then w103 else
  if j = 3 then .leaf 1 5 [4,3,9,7,6,2] else
  if j = 5 then w27 else
  if j = 6 then .leaf 0 3 [2,5,1,4,6,9] else
  if j = 7 then .leaf 0 3 [2,5,1,4,7,9] else
  if j = 8 then .leaf 1 5 [4,8,7,9,6,2] else
  w97)
private def t366 : Cert := .grow 2 (fun j =>
  if j = 1 then .leaf 0 1 [3,9,6,2] else
  if j = 3 then .leaf 2 6 [3,9] else
  if j = 4 then t364 else
  if j = 5 then t365 else
  if j = 7 then w98 else
  if j = 8 then w201 else
  w174)
private def t367 : Cert := .grow 9 (fun j =>
  if j = 0 then w96 else
  if j = 1 then .leaf 0 1 [2,6,7,9] else
  if j = 2 then w202 else
  if j = 3 then t366 else
  if j = 4 then w97 else
  if j = 5 then w179 else
  w165)
private def t368 : Cert := .grow 6 (fun j =>
  if j = 0 then t355 else
  if j = 1 then t359 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w166 else
  if j = 8 then t363 else
  t367)
private def t369 : Cert := .grow 7 (fun j =>
  if j = 0 then w94 else
  if j = 1 then w95 else
  if j = 2 then t343 else
  if j = 3 then t351 else
  if j = 4 then w92 else
  if j = 5 then w167 else
  t368)
private def t370 : Cert := .grow 7 (fun j =>
  if j = 0 then w94 else
  if j = 1 then w95 else
  if j = 2 then t331 else
  if j = 3 then t340 else
  if j = 4 then w92 else
  if j = 5 then w167 else
  t369)
private def t371 : Cert := .grow 6 (fun j =>
  if j = 0 then t314 else
  if j = 1 then t327 else
  if j = 3 then w7 else
  if j = 4 then w83 else
  if j = 5 then w166 else
  t370)
private def t372 : Cert := .grow 2 (fun j =>
  if j = 1 then t237 else
  if j = 3 then t259 else
  if j = 4 then t280 else
  if j = 5 then t301 else
  t371)
private def t373 : Cert := .grow 1 (fun j =>
  if j = 2 then t149 else
  if j = 3 then t198 else
  t372)
private def t374 : Cert := .grow 1 (fun j =>
  if j = 2 then t50 else
  if j = 3 then t100 else
  t373)
private def t375 : Cert := .grow 0 (fun _ => t374)
private def t376 : Cert := .grow 0 (fun _ => t375)

set_option maxRecDepth 8192 in
private theorem verified : check t376 2 [] = true := by decide +kernel

private theorem find (size : Fintype.card V ≤ 10) (dif : x ≠ y)
    (notAdj : ¬ G.Adj x y) (two : ∀ v, 2 ≤ G.degree v)
    (three : ∀ v, v ≠ x → v ≠ y → 3 ≤ G.degree v) :
    Result G x y :=
  sound size notAdj two three t376 verified (initial G dif)

end TwoTerminals

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro V G _ _ x y size dif na two three _ _
  rcases TwoTerminals.find size dif na two three with ⟨v,c,hc,h⟩|⟨p,hp,h⟩
  · left
    rcases h with h|h
    · exact ⟨2,v,c,by decide,hc,h⟩
    · exact ⟨3,v,c,by decide,hc,h⟩
  · right
    unfold TwoTerminals.goalLen at h
    refine ⟨3,p,by decide,hp,?_⟩
    rcases of_decide_eq_true h with h|h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
