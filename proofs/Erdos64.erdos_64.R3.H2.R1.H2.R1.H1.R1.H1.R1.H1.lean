import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H2_R1_H1_R1_H1_R1

-- Source: https://www.erdosproblems.com/64
-- Credit: @PythonProgrammer77
-- Adapts the partial graph embeddings of my PR #390849 to lower degree
-- bounds, with two named terminals and certificates for simple walks.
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

private def goalLen (d : ℕ) : Bool := decide (d = 2 ∨ d = 5 ∨ d = 6)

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
private def w1 : Cert := .leaf 0 1 [2]
private def w2 : Cert := .leaf 0 1 [3]
private def w3 : Cert := .leaf 0 1 [4]
private def w4 : Cert := .leaf 0 4 [2,3]
private def w5 : Cert := .leaf 0 1 [4,2,3,5]
private def w6 : Cert := .leaf 0 6 [2,3]
private def w7 : Cert := .leaf 0 1 [4,2,3,6]
private def w8 : Cert := .leaf 0 1 [4,2,6,3]
private def w9 : Cert := .leaf 0 1 [2,4,6,3]
private def w10 : Cert := .leaf 0 1 [2,3,6,5]
private def w11 : Cert := .leaf 0 1 [5]
private def w12 : Cert := .leaf 1 5 [3,2]
private def w13 : Cert := .leaf 0 5 [2,4]
private def w14 : Cert := .leaf 0 4 [2,5]
private def w15 : Cert := .leaf 0 1 [2,4,5,3]
private def w16 : Cert := .leaf 0 1 [2,3,6,7,5]
private def w17 : Cert := .leaf 0 1 [2,3,6,8,5]
private def w18 : Cert := .leaf 0 9 [4,5]
private def w19 : Cert := .leaf 0 1 [2,4,5,9]
private def w20 : Cert := .leaf 0 1 [4,2,9,5]
private def w21 : Cert := .leaf 0 1 [2,3,9,5]
private def w22 : Cert := .leaf 0 1 [2,4,9,5]
private def w23 : Cert := .leaf 0 1 [2,3,6,9,5]
private def w24 : Cert := .leaf 0 4 [2,3,6,7,9,5]
private def w25 : Cert := .leaf 0 4 [2,3,6,8,9,5]
private def w26 : Cert := .leaf 0 6 [4,2]
private def w27 : Cert := .leaf 1 6 [3,2]
private def w28 : Cert := .leaf 0 4 [2,6]
private def w29 : Cert := .leaf 0 1 [4,2,6,5]
private def w30 : Cert := .leaf 0 1 [2,6,7,3]
private def w31 : Cert := .leaf 0 8 [2,3]
private def w32 : Cert := .leaf 0 1 [2,3,8,5]
private def w33 : Cert := .leaf 0 1 [2,6,8,3]
private def w34 : Cert := .leaf 0 1 [2,6,7,8,3]
private def w35 : Cert := .leaf 0 1 [2,3,8,4,5]
private def w36 : Cert := .leaf 0 1 [2,6,7,5]
private def w37 : Cert := .leaf 0 7 [6,2,3,1,5,4]
private def w38 : Cert := .leaf 1 7 [5,4]
private def w39 : Cert := .leaf 0 4 [2,7]
private def w40 : Cert := .leaf 0 1 [2,3,7,4,5]
private def w41 : Cert := .leaf 0 6 [4,7,5,1,3,2]
private def w42 : Cert := .leaf 0 6 [2,3,1,5,4,7]
private def w43 : Cert := .leaf 0 1 [6,2,3,5]
private def w44 : Cert := .leaf 0 1 [4,7,8,3]
private def w45 : Cert := .leaf 0 9 [2,3]
private def w46 : Cert := .leaf 0 6 [4,5,1,9,3,2]
private def w47 : Cert := .leaf 0 6 [4,5,1,3,9,2]
private def w48 : Cert := .leaf 0 1 [2,3,9,4,5]
private def w49 : Cert := .leaf 0 1 [2,6,9,3]
private def w50 : Cert := .leaf 0 1 [4,7,9,3]
private def w51 : Cert := .leaf 0 1 [4,7,8,9,3]
private def w52 : Cert := .leaf 0 7 [2,6,3,1,5,4]
private def w53 : Cert := .leaf 0 4 [2,6,3,1,5,7]
private def w54 : Cert := .leaf 0 1 [2,6,7,4,5]
private def w55 : Cert := .leaf 0 1 [2,6,3,5]
private def w56 : Cert := .leaf 0 4 [2,3,1,5,8,7]
private def w57 : Cert := .leaf 0 4 [2,6,3,1,9,5]
private def w58 : Cert := .leaf 0 1 [4,5,9,2,3]
private def w59 : Cert := .leaf 0 4 [2,6,3,1,5,9]
private def w60 : Cert := .leaf 0 4 [2,3,1,5,9,7]
private def w61 : Cert := .leaf 0 1 [4,7,8,9,5]
private def w62 : Cert := .leaf 0 1 [4,5,6,2,3]
private def w63 : Cert := .leaf 0 1 [7,4,5,3]
private def w64 : Cert := .leaf 0 7 [2,3]
private def w65 : Cert := .leaf 0 7 [2,3,9,1,5,4]
private def w66 : Cert := .leaf 0 7 [2,9,3,1,5,4]
private def w67 : Cert := .leaf 0 1 [2,6,8,9,3]
private def w68 : Cert := .leaf 0 1 [4,7,5,3]
private def w69 : Cert := .leaf 0 4 [2,3,9,1,5,7]
private def w70 : Cert := .leaf 0 4 [2,9,3,1,5,7]
private def w71 : Cert := .leaf 0 1 [2,3,9,7,5]
private def w72 : Cert := .leaf 1 5 [3,2,6,8,7,4]
private def w73 : Cert := .leaf 0 1 [4,5,3,2,6]
private def w74 : Cert := .leaf 0 1 [2,6,5,3]
private def w75 : Cert := .leaf 1 5 [3,2,6,9,7,4]
private def w76 : Cert := .leaf 0 8 [2,6]
private def w77 : Cert := .leaf 0 1 [2,3,6,8]
private def w78 : Cert := .leaf 0 1 [2,8,6,3]
private def w79 : Cert := .leaf 0 1 [2,6,8,4,5]
private def w80 : Cert := .leaf 0 1 [4,7,8,6,3]
private def w81 : Cert := .leaf 0 4 [2,3,6,8,9,7]
private def w82 : Cert := .leaf 0 1 [4,7,6,2,3]
private def w83 : Cert := .leaf 0 1 [2,4,7,3]
private def w84 : Cert := .leaf 0 1 [4,2,9,3]
private def w85 : Cert := .leaf 0 1 [2,4,9,3]
private def w86 : Cert := .leaf 0 1 [2,4,7,9,3]
private def w87 : Cert := .leaf 0 1 [6]
private def w88 : Cert := .leaf 0 4 [2,6,5,1,3,7]
private def w89 : Cert := .leaf 0 4 [2,6,5,1,3,8]
private def w90 : Cert := .leaf 0 1 [6,2,3,9]
private def w91 : Cert := .leaf 0 1 [6,2,9,3]
private def w92 : Cert := .leaf 0 4 [2,6,5,1,3,9]
private def w93 : Cert := .leaf 0 1 [2,3,9,6,5]
private def w94 : Cert := .leaf 0 1 [4,8,9,3]
private def w95 : Cert := .leaf 0 6 [4,7]
private def w96 : Cert := .leaf 0 6 [4,8]
private def w97 : Cert := .leaf 0 9 [2,6]
private def w98 : Cert := .leaf 1 9 [5,6]
private def w99 : Cert := .leaf 0 6 [2,9]
private def w100 : Cert := .leaf 0 4 [2,3,1,5,6,9]
private def w101 : Cert := .leaf 0 1 [2,6,9,5]
private def w102 : Cert := .leaf 0 1 [4,7,9,6,5]
private def w103 : Cert := .leaf 0 1 [4,8,9,6,5]
private def w104 : Cert := .leaf 0 6 [4,8,5,1,3,2]
private def w105 : Cert := .leaf 0 1 [4,8,6,2,3]
private def w106 : Cert := .leaf 0 1 [2,3,6,9]
private def w107 : Cert := .leaf 0 1 [2,9,6,3]
private def w108 : Cert := .leaf 0 1 [4,9,6,2,3]
private def w109 : Cert := .leaf 0 1 [4,7,9,6,3]
private def w110 : Cert := .leaf 0 1 [4,8,9,6,3]
private def w111 : Cert := .leaf 0 1 [2,9,6,5]
private def w112 : Cert := .leaf 0 5 [4,2]
private def w113 : Cert := .leaf 0 1 [4,2,5,3]
private def w114 : Cert := .leaf 0 6 [2,5]
private def w115 : Cert := .leaf 0 1 [4,2,5,6]
private def w116 : Cert := .leaf 0 1 [2,5,6,3]
private def w117 : Cert := .leaf 0 1 [2,4,6,5]
private def w118 : Cert := .leaf 0 3 [2,4]
private def w119 : Cert := .leaf 0 1 [2,4,3,5]
private def w120 : Cert := .leaf 0 1 [2,5,6,7,3]
private def w121 : Cert := .leaf 0 1 [2,5,6,8,3]
private def w122 : Cert := .leaf 0 9 [4,3]
private def w123 : Cert := .leaf 0 1 [2,4,3,9]
private def w124 : Cert := .leaf 0 1 [2,4,3,9,5]
private def w125 : Cert := .leaf 0 1 [2,5,6,9,3]
private def w126 : Cert := .leaf 0 4 [2,5,6,7,9,3]
private def w127 : Cert := .leaf 0 4 [2,5,6,8,9,3]
private def w128 : Cert := .leaf 0 7 [2,6]
private def w129 : Cert := .leaf 0 1 [4,2,6,7]
private def w130 : Cert := .leaf 0 1 [4,2,7,6]
private def w131 : Cert := .leaf 0 1 [2,4,7,6]
private def w132 : Cert := .leaf 1 6 [5,2]
private def w133 : Cert := .leaf 1 5 [3,4]
private def w134 : Cert := .leaf 0 1 [2,6,7,8,5]
private def w135 : Cert := .leaf 0 1 [2,6,7,9,3]
private def w136 : Cert := .leaf 0 6 [2,7]
private def w137 : Cert := .leaf 0 1 [2,7,6,3]
private def w138 : Cert := .leaf 0 1 [2,7,6,5]
private def w139 : Cert := .leaf 0 1 [2,6,8,5]
private def w140 : Cert := .leaf 2 7 [6,8]
private def w141 : Cert := .leaf 2 6 [4,7]
private def w142 : Cert := .leaf 0 1 [6,2,5,3]
private def w143 : Cert := .leaf 0 1 [4,3,5,2,6]
private def w144 : Cert := .leaf 0 1 [2,6,7,4,3]
private def w145 : Cert := .leaf 0 4 [2,8]
private def w146 : Cert := .leaf 0 1 [2,6,8,4,3]
private def w147 : Cert := .leaf 0 1 [4,3,6,2,5]
private def w148 : Cert := .leaf 0 7 [4,3]
private def w149 : Cert := .leaf 0 1 [4,3,7,2,5]
private def w150 : Cert := .leaf 0 6 [4,7,3,1,5,2]
private def w151 : Cert := .leaf 0 1 [2,5,7,3]
private def w152 : Cert := .leaf 1 9 [3,4]
private def w153 : Cert := .leaf 0 4 [2,9]
private def w154 : Cert := .leaf 0 6 [4,9,3,1,5,2]
private def w155 : Cert := .leaf 0 1 [2,5,9,4,3]
private def w156 : Cert := .leaf 0 4 [2,5,1,3,7,9]
private def w157 : Cert := .leaf 0 1 [2,6,9,4,3]
private def w158 : Cert := .leaf 0 1 [2,4,3,7]
private def w159 : Cert := .leaf 1 7 [3,4]
private def w160 : Cert := .leaf 0 1 [4,7,3,5]
private def w161 : Cert := .leaf 0 9 [2,5]
private def w162 : Cert := .leaf 0 4 [2,5,9,1,3,7]
private def w163 : Cert := .leaf 0 4 [2,9,5,1,3,7]
private def w164 : Cert := .leaf 0 1 [2,5,9,3]
private def w165 : Cert := .leaf 0 1 [2,5,9,7,3]
private def w166 : Cert := .leaf 0 1 [2,6,8,9,5]
private def w167 : Cert := .leaf 0 1 [2,6,8,7,3]
private def w168 : Cert := .leaf 0 1 [4,2,6,8]
private def w169 : Cert := .leaf 0 6 [2,8]
private def w170 : Cert := .leaf 0 1 [2,8,6,5]
private def w171 : Cert := .leaf 0 1 [2,6,9,7,3]
private def w172 : Cert := .leaf 0 4 [2,6,8,9,7,3]
private def w173 : Cert := .leaf 0 1 [4,7,6,2,5]
private def w174 : Cert := .leaf 0 1 [2,4,7,5]
private def w175 : Cert := .leaf 0 1 [2,4,7,9,5]
private def w176 : Cert := .leaf 0 7 [6,2,5,1,3,4]
private def w177 : Cert := .leaf 0 1 [2,5,7,4,3]
private def w178 : Cert := .leaf 0 6 [2,5,1,3,4,7]
private def w179 : Cert := .leaf 0 6 [4,3]
private def w180 : Cert := .leaf 0 4 [2,5,1,3,8,7]
private def w181 : Cert := .leaf 0 6 [4,3,9,1,5,2]
private def w182 : Cert := .leaf 0 1 [4,3,9,2,5]
private def w183 : Cert := .leaf 0 4 [2,5,1,3,9,7]
private def w184 : Cert := .leaf 0 7 [2,6,5,1,3,4]
private def w185 : Cert := .leaf 0 4 [2,6,5,1,9,3]
private def w186 : Cert := .leaf 0 1 [7,4,3,5]
private def w187 : Cert := .leaf 0 7 [2,5,1,9,3,4]
private def w188 : Cert := .leaf 0 7 [2,5,1,3,9,4]
private def w189 : Cert := .leaf 1 5 [3,4,7,8,6,2]
private def w190 : Cert := .leaf 1 5 [3,4,7,9,6,2]
private def w191 : Cert := .leaf 0 9 [2,5,1,3,4,7]
private def w192 : Cert := .leaf 0 4 [2,5,1,9,7,3]
private def w193 : Cert := .leaf 0 1 [2,9,7,3]
private def w194 : Cert := .leaf 0 3 [2,6]
private def w195 : Cert := .leaf 0 6 [4,8,3,1,5,2]
private def w196 : Cert := .leaf 1 9 [3,6]
private def w197 : Cert := .leaf 0 4 [2,5,1,3,6,9]
private def w198 : Cert := .leaf 0 1 [2,5,9,6,3]
private def w199 : Cert := .leaf 0 1 [4,7,9,5]
private def w200 : Cert := .leaf 0 1 [4,8,6,2,5]
private def w201 : Cert := .leaf 0 1 [2,5,6,9]
private def w202 : Cert := .leaf 0 1 [4,9,6,2,5]
private def w203 : Cert := .leaf 0 1 [2,4,3,7,5]
private def w204 : Cert := .leaf 0 1 [4,3,7,9,5]
private def w205 : Cert := .leaf 0 7 [2,4]
private def w206 : Cert := .leaf 0 1 [7]
private def w207 : Cert := .leaf 0 4 [2,8,3,1,5,7]
private def w208 : Cert := .leaf 0 1 [7,4,3,9]
private def w209 : Cert := .leaf 0 1 [7,4,9,3]
private def w210 : Cert := .leaf 0 1 [4,3,9,5]
private def w211 : Cert := .leaf 0 1 [4,3,9,7,5]
private def w212 : Cert := .leaf 0 1 [2,8,9,3]
private def w213 : Cert := .leaf 0 7 [2,8]
private def w214 : Cert := .leaf 0 1 [4,3,8,2,5]
private def w215 : Cert := .leaf 0 9 [4,7]
private def w216 : Cert := .leaf 1 9 [5,7]
private def w217 : Cert := .leaf 0 7 [2,9]
private def w218 : Cert := .leaf 0 7 [4,9]
private def w219 : Cert := .leaf 0 1 [2,6,9,7,5]
private def w220 : Cert := .leaf 0 1 [2,8,9,7,5]
private def w221 : Cert := .leaf 0 7 [2,8,5,1,3,4]
private def w222 : Cert := .leaf 0 1 [4,3,7,5]
private def w223 : Cert := .leaf 0 1 [2,8,7,3]
private def w224 : Cert := .leaf 0 1 [4,3,7,9]
private def w225 : Cert := .leaf 0 1 [4,9,7,3]
private def w226 : Cert := .leaf 0 1 [2,8,9,7,3]
private def w227 : Cert := .leaf 0 1 [2,8,7,4,3]
private def w228 : Cert := .leaf 0 1 [4,9,7,5]
private def w229 : Cert := .leaf 0 7 [4,5]
private def w230 : Cert := .leaf 0 1 [2,4,5,7,3]
private def w231 : Cert := .leaf 0 1 [4,5,7,9,3]
private def w232 : Cert := .leaf 0 7 [2,8,3,1,5,4]
private def w233 : Cert := .leaf 0 1 [4,7,3,9]
private def w234 : Cert := .leaf 0 1 [7,3,9,4,5]
private def w235 : Cert := .leaf 0 1 [4,5,9,3]
private def w236 : Cert := .leaf 1 9 [3,7]
private def w237 : Cert := .leaf 0 1 [4,5,9,7,3]
private def w238 : Cert := .leaf 0 1 [4,5,7,3]
private def w239 : Cert := .leaf 0 4 [2,8,5,1,3,7]
private def w240 : Cert := .leaf 0 1 [7,4,9,5]
private def w241 : Cert := .leaf 0 1 [2,8,7,4,5]
private def w242 : Cert := .leaf 0 1 [4,5,7,9]
private def w243 : Cert := .leaf 0 1 [2,9,7,4,5]
private def w244 : Cert := .leaf 0 1 [4,2,8,6]
private def w245 : Cert := .leaf 0 1 [2,4,8,6]
private def w246 : Cert := .leaf 0 1 [2,4,7,8,6]
private def w247 : Cert := .leaf 0 8 [6,2]
private def w248 : Cert := .leaf 1 8 [3,2]
private def w249 : Cert := .leaf 0 1 [6,2,8,3]
private def w250 : Cert := .leaf 0 1 [6,2,8,5]
private def w251 : Cert := .leaf 0 1 [8,2,6,5]
private def w252 : Cert := .leaf 0 4 [2,8,3,1,5,9]
private def w253 : Cert := .leaf 0 9 [7,4]
private def w254 : Cert := .leaf 0 1 [9,4,7,5]
private def w255 : Cert := .leaf 0 4 [2,8,5,1,3,9]
private def w256 : Cert := .leaf 0 1 [2,8,3,5]
private def w257 : Cert := .leaf 0 1 [4,9,3,5]

-- In each split the argument of the child function is the label
-- of the new neighbour. Only the cases allowed by check are used.
private def t1 : Cert := .grow 9 (fun j =>
  if j = 0 then w18 else
  if j = 1 then w19 else
  if j = 2 then w20 else
  if j = 3 then w21 else
  if j = 4 then w22 else
  if j = 6 then w23 else
  if j = 7 then w24 else
  w25)
private def t2 : Cert := .grow 5 (fun j =>
  if j = 0 then w13 else
  if j = 2 then w14 else
  if j = 3 then w15 else
  if j = 6 then w10 else
  if j = 7 then w16 else
  if j = 8 then w17 else
  t1)
private def t3 : Cert := .grow 9 (fun j =>
  if j = 0 then w18 else
  if j = 1 then w19 else
  if j = 2 then w20 else
  if j = 3 then w21 else
  if j = 4 then w22 else
  if j = 6 then w23 else
  if j = 7 then w24 else
  w25)
private def t4 : Cert := .grow 4 (fun j =>
  if j = 1 then w3 else
  if j = 3 then w4 else
  if j = 5 then t3 else
  if j = 6 then w9 else
  if j = 7 then .leaf 0 1 [2,4,7,6,3] else
  if j = 8 then .leaf 0 1 [2,4,8,6,3] else
  w22)
private def t5 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then w12 else
  if j = 3 then w5 else
  if j = 4 then t2 else
  if j = 6 then w10 else
  if j = 7 then w16 else
  if j = 8 then w17 else
  t4)
private def t6 : Cert := .grow 6 (fun j =>
  if j = 0 then w6 else
  if j = 1 then w7 else
  if j = 2 then w8 else
  if j = 4 then w9 else
  if j = 5 then w10 else
  t5)
private def t7 : Cert := .grow 6 (fun j =>
  if j = 0 then w6 else
  if j = 1 then w7 else
  if j = 2 then w8 else
  if j = 4 then w9 else
  if j = 5 then w10 else
  t6)
private def t8 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w5 else
  t7)
private def t9 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 1 then w27 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  if j = 8 then w33 else
  .leaf 0 1 [2,6,9,8,3])
private def t10 : Cert := .grow 8 (fun j =>
  if j = 0 then w31 else
  if j = 1 then .leaf 0 1 [4,2,3,8] else
  if j = 2 then .leaf 0 1 [4,2,8,3] else
  if j = 4 then .leaf 0 1 [2,4,8,3] else
  if j = 5 then w32 else
  if j = 6 then w33 else
  if j = 7 then w34 else
  t9)
private def t11 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w5 else
  if j = 6 then w8 else
  if j = 7 then w30 else
  t10)
private def t12 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 1 then w27 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  t11)
private def t13 : Cert := .grow 5 (fun j =>
  if j = 0 then w13 else
  if j = 2 then w14 else
  if j = 3 then w15 else
  if j = 6 then w29 else
  if j = 7 then w36 else
  if j = 8 then w32 else
  .leaf 0 1 [2,3,8,9,5])
private def t14 : Cert := .grow 8 (fun j =>
  if j = 0 then w31 else
  if j = 1 then .leaf 0 1 [4,2,3,8] else
  if j = 2 then .leaf 0 1 [4,2,8,3] else
  if j = 4 then w35 else
  if j = 5 then w32 else
  if j = 6 then w33 else
  if j = 7 then w34 else
  t13)
private def t15 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w15 else
  if j = 6 then w8 else
  if j = 7 then w30 else
  t14)
private def t16 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 1 then w27 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  t15)
private def t17 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then w46 else
  if j = 2 then w47 else
  if j = 4 then w48 else
  if j = 5 then w21 else
  if j = 6 then w49 else
  if j = 7 then w50 else
  w51)
private def t18 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w43 else
  if j = 6 then w6 else
  if j = 7 then w40 else
  if j = 8 then w44 else
  t17)
private def t19 : Cert := .grow 7 (fun j =>
  if j = 0 then w37 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then w40 else
  if j = 5 then w41 else
  if j = 6 then w42 else
  t18)
private def t20 : Cert := .grow 9 (fun j =>
  if j = 0 then w18 else
  if j = 1 then w57 else
  if j = 2 then w58 else
  if j = 3 then w21 else
  if j = 4 then w59 else
  if j = 6 then w23 else
  if j = 7 then w60 else
  w61)
private def t21 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then w14 else
  if j = 3 then w55 else
  if j = 6 then w10 else
  if j = 7 then w53 else
  if j = 8 then w56 else
  t20)
private def t22 : Cert := .grow 7 (fun j =>
  if j = 0 then w52 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then w40 else
  if j = 5 then w53 else
  if j = 6 then w54 else
  t21)
private def t23 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then w65 else
  if j = 2 then w66 else
  if j = 4 then w48 else
  if j = 5 then w21 else
  if j = 6 then w49 else
  if j = 7 then w50 else
  w67)
private def t24 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w63 else
  if j = 6 then w52 else
  if j = 7 then w64 else
  if j = 8 then w33 else
  t23)
private def t25 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then w69 else
  if j = 2 then w70 else
  if j = 4 then w48 else
  if j = 5 then w21 else
  if j = 6 then w49 else
  if j = 7 then w71 else
  w67)
private def t26 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w68 else
  if j = 6 then w53 else
  if j = 7 then w40 else
  if j = 8 then w33 else
  t25)
private def t27 : Cert := .grow 6 (fun j =>
  if j = 0 then w43 else
  if j = 1 then w73 else
  if j = 3 then w55 else
  if j = 4 then w28 else
  if j = 5 then w74 else
  if j = 7 then w54 else
  w75)
private def t28 : Cert := .grow 8 (fun j =>
  if j = 0 then w76 else
  if j = 1 then w77 else
  if j = 2 then w78 else
  if j = 3 then w33 else
  if j = 4 then w79 else
  if j = 5 then w17 else
  if j = 7 then w80 else
  w81)
private def t29 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then t27 else
  if j = 6 then t28 else
  if j = 7 then w40 else
  if j = 8 then w33 else
  w50)
private def t30 : Cert := .grow 7 (fun j =>
  if j = 0 then t24 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then w40 else
  if j = 5 then t26 else
  if j = 6 then w54 else
  if j = 8 then w72 else
  t29)
private def t31 : Cert := .grow 6 (fun j =>
  if j = 0 then t19 else
  if j = 1 then w27 else
  if j = 3 then t22 else
  if j = 4 then w28 else
  if j = 5 then w62 else
  if j = 7 then w54 else
  t30)
private def t32 : Cert := .grow 4 (fun j =>
  if j = 1 then w3 else
  if j = 2 then t16 else
  if j = 3 then w4 else
  if j = 6 then w28 else
  t31)
private def t33 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then .leaf 0 1 [4,2,3,9] else
  if j = 2 then w84 else
  if j = 4 then w85 else
  if j = 5 then w21 else
  if j = 6 then w49 else
  if j = 7 then w86 else
  w67)
private def t34 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w5 else
  if j = 6 then w8 else
  if j = 7 then w83 else
  if j = 8 then w33 else
  t33)
private def t35 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 1 then w27 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  if j = 7 then w82 else
  t34)
private def t36 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then w46 else
  if j = 2 then w47 else
  if j = 4 then w48 else
  if j = 5 then w21 else
  if j = 6 then w49 else
  if j = 7 then w50 else
  w51)
private def t37 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w43 else
  if j = 6 then w6 else
  if j = 7 then w40 else
  if j = 8 then w44 else
  t36)
private def t38 : Cert := .grow 7 (fun j =>
  if j = 0 then w37 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then w40 else
  if j = 5 then w41 else
  if j = 6 then w42 else
  t37)
private def t39 : Cert := .grow 9 (fun j =>
  if j = 0 then w18 else
  if j = 1 then w57 else
  if j = 2 then w58 else
  if j = 3 then w21 else
  if j = 4 then w59 else
  if j = 6 then w23 else
  if j = 7 then w60 else
  w61)
private def t40 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then w14 else
  if j = 3 then w55 else
  if j = 6 then w10 else
  if j = 7 then w53 else
  if j = 8 then w56 else
  t39)
private def t41 : Cert := .grow 7 (fun j =>
  if j = 0 then w52 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then w40 else
  if j = 5 then w53 else
  if j = 6 then w54 else
  t40)
private def t42 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then w65 else
  if j = 2 then w66 else
  if j = 4 then w48 else
  if j = 5 then w21 else
  if j = 6 then w49 else
  if j = 7 then w50 else
  w67)
private def t43 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w63 else
  if j = 6 then w52 else
  if j = 7 then w64 else
  if j = 8 then w33 else
  t42)
private def t44 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then w69 else
  if j = 2 then w70 else
  if j = 4 then w48 else
  if j = 5 then w21 else
  if j = 6 then w49 else
  if j = 7 then w71 else
  w67)
private def t45 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w68 else
  if j = 6 then w53 else
  if j = 7 then w40 else
  if j = 8 then w33 else
  t44)
private def t46 : Cert := .grow 6 (fun j =>
  if j = 0 then w43 else
  if j = 1 then w73 else
  if j = 3 then w55 else
  if j = 4 then w28 else
  if j = 5 then w74 else
  if j = 7 then w54 else
  w75)
private def t47 : Cert := .grow 8 (fun j =>
  if j = 0 then w76 else
  if j = 1 then w77 else
  if j = 2 then w78 else
  if j = 3 then w33 else
  if j = 4 then w79 else
  if j = 5 then w17 else
  if j = 7 then w80 else
  w81)
private def t48 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then t46 else
  if j = 6 then t47 else
  if j = 7 then w40 else
  if j = 8 then w33 else
  w50)
private def t49 : Cert := .grow 7 (fun j =>
  if j = 0 then t43 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then w40 else
  if j = 5 then t45 else
  if j = 6 then w54 else
  if j = 8 then w72 else
  t48)
private def t50 : Cert := .grow 6 (fun j =>
  if j = 0 then t38 else
  if j = 1 then w27 else
  if j = 3 then t41 else
  if j = 4 then w28 else
  if j = 5 then w62 else
  if j = 7 then w54 else
  t49)
private def t51 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then w90 else
  if j = 2 then w91 else
  if j = 4 then w92 else
  if j = 5 then w21 else
  if j = 6 then w93 else
  if j = 7 then w50 else
  w94)
private def t52 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w74 else
  if j = 6 then w6 else
  if j = 7 then w88 else
  if j = 8 then w89 else
  t51)
private def t53 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w43 else
  if j = 6 then w6 else
  if j = 7 then w40 else
  if j = 8 then w35 else
  w49)
private def t54 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w98 else
  if j = 2 then w99 else
  if j = 3 then w93 else
  if j = 4 then w100 else
  if j = 5 then w101 else
  if j = 7 then w102 else
  w103)
private def t55 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then w12 else
  if j = 3 then w43 else
  if j = 4 then t53 else
  if j = 6 then t54 else
  if j = 7 then w41 else
  if j = 8 then w104 else
  w101)
private def t56 : Cert := .grow 6 (fun j =>
  if j = 1 then w87 else
  if j = 3 then w6 else
  if j = 4 then w28 else
  if j = 5 then t52 else
  if j = 7 then w95 else
  if j = 8 then w96 else
  t55)
private def t57 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w106 else
  if j = 2 then w107 else
  if j = 3 then w49 else
  if j = 4 then w108 else
  if j = 5 then w23 else
  if j = 7 then w109 else
  w110)
private def t58 : Cert := .grow 6 (fun j =>
  if j = 0 then w6 else
  if j = 1 then w27 else
  if j = 4 then w28 else
  if j = 5 then w10 else
  if j = 7 then w82 else
  if j = 8 then w105 else
  t57)
private def t59 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then w90 else
  if j = 2 then w91 else
  if j = 4 then w92 else
  if j = 5 then w21 else
  if j = 6 then w93 else
  if j = 7 then w50 else
  w94)
private def t60 : Cert := .grow 6 (fun j =>
  if j = 0 then t59 else
  if j = 1 then w27 else
  if j = 3 then w10 else
  if j = 4 then w28 else
  if j = 7 then .leaf 0 4 [2,3,1,5,6,7] else
  if j = 8 then .leaf 0 4 [2,3,1,5,6,8] else
  w93)
private def t61 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w74 else
  if j = 6 then w10 else
  if j = 7 then w88 else
  if j = 8 then w89 else
  t60)
private def t62 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w43 else
  if j = 6 then w6 else
  if j = 7 then w40 else
  if j = 8 then w35 else
  w49)
private def t63 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w98 else
  if j = 2 then w99 else
  if j = 3 then w93 else
  if j = 4 then w100 else
  if j = 5 then w101 else
  if j = 7 then w102 else
  w103)
private def t64 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then w12 else
  if j = 3 then w43 else
  if j = 4 then t62 else
  if j = 6 then t63 else
  if j = 7 then w41 else
  if j = 8 then w104 else
  w101)
private def t65 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w106 else
  if j = 2 then w107 else
  if j = 3 then w49 else
  if j = 4 then w108 else
  if j = 5 then w23 else
  if j = 7 then w109 else
  w110)
private def t66 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w98 else
  if j = 2 then w111 else
  if j = 3 then w93 else
  if j = 4 then w100 else
  if j = 5 then w101 else
  if j = 7 then w102 else
  w103)
private def t67 : Cert := .grow 6 (fun j =>
  if j = 0 then t64 else
  if j = 1 then w27 else
  if j = 3 then t65 else
  if j = 4 then w28 else
  if j = 5 then t66 else
  if j = 7 then w82 else
  w105)
private def t68 : Cert := .grow 6 (fun j =>
  if j = 0 then t56 else
  if j = 1 then w27 else
  if j = 3 then t58 else
  if j = 4 then w28 else
  if j = 5 then t61 else
  if j = 7 then w82 else
  if j = 8 then w105 else
  t67)
private def t69 : Cert := .grow 4 (fun j =>
  if j = 1 then w3 else
  if j = 2 then t35 else
  if j = 3 then w4 else
  if j = 5 then t50 else
  if j = 6 then w28 else
  t68)
private def t70 : Cert := .grow 4 (fun j =>
  if j = 1 then w3 else
  if j = 2 then t12 else
  if j = 3 then w4 else
  if j = 5 then t32 else
  if j = 6 then w28 else
  t69)
private def t71 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 4 then t8 else
  if j = 5 then w12 else
  t70)
private def t72 : Cert := .grow 9 (fun j =>
  if j = 0 then w18 else
  if j = 1 then w19 else
  if j = 2 then w20 else
  if j = 3 then w21 else
  if j = 4 then w22 else
  if j = 6 then w23 else
  if j = 7 then w24 else
  w25)
private def t73 : Cert := .grow 5 (fun j =>
  if j = 0 then w13 else
  if j = 2 then w14 else
  if j = 3 then w15 else
  if j = 6 then w10 else
  if j = 7 then w16 else
  if j = 8 then w17 else
  t72)
private def t74 : Cert := .grow 9 (fun j =>
  if j = 0 then w18 else
  if j = 1 then w19 else
  if j = 2 then w20 else
  if j = 3 then w21 else
  if j = 4 then w22 else
  if j = 6 then w23 else
  if j = 7 then w24 else
  w25)
private def t75 : Cert := .grow 4 (fun j =>
  if j = 1 then w3 else
  if j = 3 then w4 else
  if j = 5 then t74 else
  if j = 6 then w9 else
  if j = 7 then .leaf 0 1 [2,4,7,6,3] else
  if j = 8 then .leaf 0 1 [2,4,8,6,3] else
  w22)
private def t76 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then w12 else
  if j = 3 then w5 else
  if j = 4 then t73 else
  if j = 6 then w10 else
  if j = 7 then w16 else
  if j = 8 then w17 else
  t75)
private def t77 : Cert := .grow 6 (fun j =>
  if j = 0 then w6 else
  if j = 1 then w7 else
  if j = 2 then w8 else
  if j = 4 then w9 else
  if j = 5 then w10 else
  t76)
private def t78 : Cert := .grow 6 (fun j =>
  if j = 0 then w6 else
  if j = 1 then w7 else
  if j = 2 then w8 else
  if j = 4 then w9 else
  if j = 5 then w10 else
  t77)
private def t79 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w5 else
  t78)
private def t80 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w123 else
  if j = 2 then w84 else
  if j = 4 then w85 else
  if j = 5 then w124 else
  if j = 6 then w125 else
  if j = 7 then w126 else
  w127)
private def t81 : Cert := .grow 3 (fun j =>
  if j = 0 then w118 else
  if j = 2 then w4 else
  if j = 5 then w119 else
  if j = 6 then .leaf 0 1 [2,4,3,6,5] else
  if j = 7 then w120 else
  if j = 8 then w121 else
  t80)
private def t82 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w123 else
  if j = 2 then w84 else
  if j = 4 then w85 else
  if j = 5 then w124 else
  if j = 6 then w125 else
  if j = 7 then w126 else
  w127)
private def t83 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w12 else
  if j = 4 then t82 else
  if j = 5 then w113 else
  if j = 6 then w116 else
  if j = 7 then w120 else
  w121)
private def t84 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w12 else
  if j = 4 then t81 else
  if j = 5 then w113 else
  if j = 6 then w116 else
  if j = 7 then w120 else
  if j = 8 then w121 else
  t83)
private def t85 : Cert := .grow 6 (fun j =>
  if j = 0 then w114 else
  if j = 1 then w115 else
  if j = 2 then w29 else
  if j = 3 then w116 else
  if j = 4 then w117 else
  t84)
private def t86 : Cert := .grow 6 (fun j =>
  if j = 0 then w114 else
  if j = 1 then w115 else
  if j = 2 then w29 else
  if j = 3 then w116 else
  if j = 4 then w117 else
  t85)
private def t87 : Cert := .grow 5 (fun j =>
  if j = 0 then w112 else
  if j = 3 then w113 else
  if j = 4 then w14 else
  t86)
private def t88 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then w132 else
  if j = 3 then w119 else
  if j = 4 then w133 else
  if j = 6 then w29 else
  if j = 7 then w36 else
  if j = 8 then w134 else
  .leaf 0 1 [2,6,7,9,5])
private def t89 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w5 else
  if j = 4 then w119 else
  if j = 6 then w55 else
  if j = 7 then w30 else
  if j = 8 then w34 else
  w135)
private def t90 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w27 else
  if j = 4 then t88 else
  if j = 5 then t89 else
  if j = 6 then w8 else
  if j = 7 then w30 else
  if j = 8 then w34 else
  w135)
private def t91 : Cert := .grow 7 (fun j =>
  if j = 0 then w128 else
  if j = 1 then w129 else
  if j = 2 then w130 else
  if j = 3 then w30 else
  if j = 4 then w131 else
  if j = 5 then w36 else
  t90)
private def t92 : Cert := .grow 7 (fun j =>
  if j = 0 then w128 else
  if j = 1 then w129 else
  if j = 2 then w130 else
  if j = 3 then w30 else
  if j = 4 then w131 else
  if j = 5 then w36 else
  t91)
private def t93 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  t92)
private def t94 : Cert := .grow 7 (fun j =>
  if j = 0 then w128 else
  if j = 1 then w129 else
  if j = 3 then w30 else
  if j = 4 then w39 else
  if j = 5 then w36 else
  if j = 8 then w140 else
  .leaf 6 8 [7,9])
private def t95 : Cert := .grow 8 (fun j =>
  if j = 0 then w76 else
  if j = 1 then .leaf 0 1 [2,7,6,8] else
  if j = 2 then .leaf 2 8 [7,6] else
  if j = 3 then w33 else
  if j = 4 then .leaf 2 6 [4,8] else
  if j = 5 then w139 else
  if j = 7 then w140 else
  t94)
private def t96 : Cert := .grow 6 (fun j =>
  if j = 0 then w136 else
  if j = 1 then w130 else
  if j = 3 then w137 else
  if j = 4 then w28 else
  if j = 5 then w138 else
  t95)
private def t97 : Cert := .grow 6 (fun j =>
  if j = 0 then w136 else
  if j = 1 then w130 else
  if j = 3 then w137 else
  if j = 4 then w28 else
  if j = 5 then w138 else
  if j = 8 then w140 else
  .leaf 6 9 [7,8])
private def t98 : Cert := .grow 8 (fun j =>
  if j = 0 then .leaf 0 8 [2,7] else
  if j = 1 then .leaf 0 1 [2,6,7,8] else
  if j = 2 then .leaf 2 8 [6,7] else
  if j = 3 then w34 else
  if j = 4 then .leaf 2 7 [4,8] else
  if j = 5 then w134 else
  if j = 6 then w140 else
  t97)
private def t99 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w5 else
  if j = 6 then w8 else
  if j = 7 then w30 else
  if j = 8 then w34 else
  w135)
private def t100 : Cert := .grow 3 (fun j =>
  if j = 0 then w118 else
  if j = 2 then w4 else
  if j = 5 then w119 else
  if j = 6 then w8 else
  if j = 7 then w30 else
  if j = 8 then w34 else
  w135)
private def t101 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w5 else
  if j = 4 then w119 else
  if j = 6 then w55 else
  if j = 7 then w30 else
  if j = 8 then w34 else
  w135)
private def t102 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then t99 else
  if j = 4 then t100 else
  if j = 5 then t101 else
  if j = 6 then w8 else
  if j = 7 then w30 else
  if j = 8 then w34 else
  w135)
private def t103 : Cert := .grow 7 (fun j =>
  if j = 0 then w128 else
  if j = 1 then w129 else
  if j = 2 then t98 else
  if j = 3 then w30 else
  if j = 4 then w141 else
  if j = 5 then w36 else
  t102)
private def t104 : Cert := .grow 7 (fun j =>
  if j = 0 then w128 else
  if j = 1 then w129 else
  if j = 2 then t96 else
  if j = 3 then w30 else
  if j = 4 then w141 else
  if j = 5 then w36 else
  t103)
private def t105 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 1 then t93 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  t104)
private def t106 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 3 then t79 else
  if j = 5 then t87 else
  t105)
private def t107 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w123 else
  if j = 2 then w84 else
  if j = 4 then w85 else
  if j = 5 then w124 else
  if j = 6 then w125 else
  if j = 7 then w126 else
  w127)
private def t108 : Cert := .grow 3 (fun j =>
  if j = 0 then w118 else
  if j = 2 then w4 else
  if j = 5 then w119 else
  if j = 6 then .leaf 0 1 [2,4,3,6,5] else
  if j = 7 then w120 else
  if j = 8 then w121 else
  t107)
private def t109 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w123 else
  if j = 2 then w84 else
  if j = 4 then w85 else
  if j = 5 then w124 else
  if j = 6 then w125 else
  if j = 7 then w126 else
  w127)
private def t110 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w12 else
  if j = 4 then t109 else
  if j = 5 then w113 else
  if j = 6 then w116 else
  if j = 7 then w120 else
  w121)
private def t111 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w12 else
  if j = 4 then t108 else
  if j = 5 then w113 else
  if j = 6 then w116 else
  if j = 7 then w120 else
  if j = 8 then w121 else
  t110)
private def t112 : Cert := .grow 6 (fun j =>
  if j = 0 then w114 else
  if j = 1 then w115 else
  if j = 2 then w29 else
  if j = 3 then w116 else
  if j = 4 then w117 else
  t111)
private def t113 : Cert := .grow 6 (fun j =>
  if j = 0 then w114 else
  if j = 1 then w115 else
  if j = 2 then w29 else
  if j = 3 then w116 else
  if j = 4 then w117 else
  t112)
private def t114 : Cert := .grow 5 (fun j =>
  if j = 0 then w112 else
  if j = 3 then w113 else
  if j = 4 then w14 else
  t113)
private def t115 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 1 then w132 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  if j = 8 then w139 else
  .leaf 0 1 [2,6,9,8,5])
private def t116 : Cert := .grow 8 (fun j =>
  if j = 0 then .leaf 0 8 [2,5] else
  if j = 1 then .leaf 0 1 [4,2,5,8] else
  if j = 2 then .leaf 0 1 [4,2,8,5] else
  if j = 3 then .leaf 0 1 [2,5,8,3] else
  if j = 4 then .leaf 0 1 [2,4,8,5] else
  if j = 6 then w139 else
  if j = 7 then w134 else
  t115)
private def t117 : Cert := .grow 5 (fun j =>
  if j = 0 then w112 else
  if j = 3 then w113 else
  if j = 4 then w14 else
  if j = 6 then w29 else
  if j = 7 then w36 else
  t116)
private def t118 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 1 then w132 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  t117)
private def t119 : Cert := .grow 6 (fun j =>
  if j = 0 then w142 else
  if j = 1 then w143 else
  if j = 3 then w55 else
  if j = 4 then w28 else
  if j = 5 then w74 else
  if j = 8 then w146 else
  .leaf 1 5 [3,4,8,9,6,2])
private def t120 : Cert := .grow 8 (fun j =>
  if j = 0 then .leaf 0 1 [8,4,3,5] else
  if j = 1 then .leaf 0 1 [2,5,3,4,8] else
  if j = 2 then w145 else
  if j = 3 then .leaf 0 1 [4,8,3,5] else
  if j = 5 then .leaf 0 1 [2,5,8,4,3] else
  if j = 6 then w146 else
  if j = 7 then .leaf 1 5 [3,4,8,7,6,2] else
  t119)
private def t121 : Cert := .grow 4 (fun j =>
  if j = 1 then .leaf 0 1 [2,5,3,4] else
  if j = 2 then w119 else
  if j = 5 then w14 else
  if j = 6 then w28 else
  if j = 7 then w144 else
  t120)
private def t122 : Cert := .grow 6 (fun j =>
  if j = 0 then w142 else
  if j = 1 then w143 else
  if j = 3 then w55 else
  if j = 4 then w28 else
  if j = 5 then w74 else
  t121)
private def t123 : Cert := .grow 9 (fun j =>
  if j = 0 then .leaf 0 9 [6,2,5,1,3,4] else
  if j = 1 then w152 else
  if j = 2 then w153 else
  if j = 3 then w154 else
  if j = 5 then w155 else
  if j = 6 then .leaf 0 6 [2,5,1,3,4,9] else
  if j = 7 then w156 else
  .leaf 0 1 [4,9,8,7,3])
private def t124 : Cert := .grow 4 (fun j =>
  if j = 1 then w3 else
  if j = 2 then w26 else
  if j = 5 then w14 else
  if j = 6 then w28 else
  if j = 7 then w150 else
  if j = 8 then .leaf 0 4 [2,5,1,3,7,8] else
  t123)
private def t125 : Cert := .grow 7 (fun j =>
  if j = 0 then w148 else
  if j = 1 then .leaf 0 6 [4,3,7,1,5,2] else
  if j = 2 then w149 else
  if j = 4 then w150 else
  if j = 5 then w151 else
  if j = 6 then w30 else
  t124)
private def t126 : Cert := .grow 9 (fun j =>
  if j = 0 then .leaf 0 9 [2,6,5,1,3,4] else
  if j = 1 then w152 else
  if j = 2 then w153 else
  if j = 3 then w92 else
  if j = 5 then w155 else
  if j = 6 then w157 else
  if j = 7 then w156 else
  .leaf 0 1 [4,9,8,7,3])
private def t127 : Cert := .grow 4 (fun j =>
  if j = 1 then w3 else
  if j = 2 then w29 else
  if j = 5 then w14 else
  if j = 6 then .leaf 0 1 [2,5,6,4,3] else
  if j = 7 then w88 else
  if j = 8 then .leaf 0 4 [2,5,1,3,7,8] else
  t126)
private def t128 : Cert := .grow 7 (fun j =>
  if j = 0 then w148 else
  if j = 1 then .leaf 0 4 [2,6,5,1,7,3] else
  if j = 2 then w149 else
  if j = 4 then w88 else
  if j = 5 then w151 else
  if j = 6 then w120 else
  t127)
private def t129 : Cert := .grow 9 (fun j =>
  if j = 0 then .leaf 0 9 [2,5,1,7,3,4] else
  if j = 1 then w152 else
  if j = 2 then w153 else
  if j = 3 then .leaf 0 4 [2,5,1,7,3,9] else
  if j = 5 then w155 else
  if j = 6 then w157 else
  if j = 7 then w156 else
  .leaf 1 5 [3,4,9,8,6,2])
private def t130 : Cert := .grow 4 (fun j =>
  if j = 1 then w3 else
  if j = 2 then w158 else
  if j = 5 then w14 else
  if j = 6 then w28 else
  if j = 7 then w159 else
  if j = 8 then w146 else
  t129)
private def t131 : Cert := .grow 9 (fun j =>
  if j = 0 then w161 else
  if j = 1 then w162 else
  if j = 2 then w163 else
  if j = 3 then w164 else
  if j = 4 then w155 else
  if j = 6 then w101 else
  if j = 7 then w165 else
  w166)
private def t132 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 3 then w160 else
  if j = 4 then w14 else
  if j = 6 then w88 else
  if j = 7 then w151 else
  if j = 8 then w139 else
  t131)
private def t133 : Cert := .grow 4 (fun j =>
  if j = 1 then w3 else
  if j = 2 then w168 else
  if j = 5 then w14 else
  if j = 6 then w28 else
  if j = 7 then .leaf 0 4 [2,6,8,1,3,7] else
  if j = 8 then w146 else
  w156)
private def t134 : Cert := .grow 6 (fun j =>
  if j = 0 then w169 else
  if j = 1 then w132 else
  if j = 3 then w78 else
  if j = 4 then w28 else
  if j = 5 then w170 else
  if j = 7 then w30 else
  w171)
private def t135 : Cert := .grow 8 (fun j =>
  if j = 0 then w76 else
  if j = 1 then t133 else
  if j = 2 then t134 else
  if j = 3 then w33 else
  if j = 4 then w146 else
  if j = 5 then w139 else
  if j = 7 then w167 else
  w172)
private def t136 : Cert := .grow 7 (fun j =>
  if j = 0 then w148 else
  if j = 1 then t130 else
  if j = 2 then w149 else
  if j = 4 then t132 else
  if j = 5 then w151 else
  if j = 6 then w30 else
  if j = 8 then w167 else
  t135)
private def t137 : Cert := .grow 6 (fun j =>
  if j = 0 then t125 else
  if j = 1 then w132 else
  if j = 3 then w147 else
  if j = 4 then w28 else
  if j = 5 then t128 else
  if j = 7 then w30 else
  t136)
private def t138 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then t122 else
  if j = 6 then w147 else
  t137)
private def t139 : Cert := .grow 9 (fun j =>
  if j = 0 then w161 else
  if j = 1 then .leaf 0 1 [4,2,5,9] else
  if j = 2 then w20 else
  if j = 3 then w164 else
  if j = 4 then w22 else
  if j = 6 then w101 else
  if j = 7 then w175 else
  w166)
private def t140 : Cert := .grow 5 (fun j =>
  if j = 0 then w112 else
  if j = 3 then w113 else
  if j = 4 then w14 else
  if j = 6 then w29 else
  if j = 7 then w174 else
  if j = 8 then w139 else
  t139)
private def t141 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 1 then w132 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  if j = 7 then w173 else
  t140)
private def t142 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w181 else
  if j = 2 then w182 else
  if j = 4 then w154 else
  if j = 5 then w164 else
  if j = 6 then w49 else
  if j = 7 then w183 else
  w51)
private def t143 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w142 else
  if j = 6 then w179 else
  if j = 7 then w150 else
  if j = 8 then w180 else
  t142)
private def t144 : Cert := .grow 7 (fun j =>
  if j = 0 then w176 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then w150 else
  if j = 5 then w177 else
  if j = 6 then w178 else
  t143)
private def t145 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w185 else
  if j = 2 then w182 else
  if j = 4 then w92 else
  if j = 5 then w164 else
  if j = 6 then w125 else
  if j = 7 then w183 else
  w51)
private def t146 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w74 else
  if j = 6 then w116 else
  if j = 7 then w88 else
  if j = 8 then w180 else
  t145)
private def t147 : Cert := .grow 7 (fun j =>
  if j = 0 then w184 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then w88 else
  if j = 5 then w177 else
  if j = 6 then w144 else
  t146)
private def t148 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w187 else
  if j = 2 then w182 else
  if j = 4 then w188 else
  if j = 5 then w164 else
  if j = 6 then w49 else
  if j = 7 then w183 else
  w67)
private def t149 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w186 else
  if j = 6 then w147 else
  if j = 7 then w148 else
  if j = 8 then w33 else
  t148)
private def t150 : Cert := .grow 9 (fun j =>
  if j = 0 then w161 else
  if j = 1 then w162 else
  if j = 2 then w163 else
  if j = 3 then w164 else
  if j = 4 then w155 else
  if j = 6 then w101 else
  if j = 7 then w165 else
  w166)
private def t151 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 3 then w160 else
  if j = 4 then w14 else
  if j = 6 then w88 else
  if j = 7 then w151 else
  if j = 8 then w139 else
  t150)
private def t152 : Cert := .grow 6 (fun j =>
  if j = 0 then w142 else
  if j = 1 then w143 else
  if j = 3 then w55 else
  if j = 4 then w28 else
  if j = 5 then w74 else
  if j = 7 then w144 else
  w190)
private def t153 : Cert := .grow 9 (fun j =>
  if j = 0 then w191 else
  if j = 1 then w192 else
  if j = 2 then w193 else
  if j = 3 then w183 else
  if j = 4 then w156 else
  if j = 5 then w165 else
  if j = 6 then w171 else
  w172)
private def t154 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then t152 else
  if j = 6 then w147 else
  if j = 7 then t153 else
  if j = 8 then w33 else
  w183)
private def t155 : Cert := .grow 7 (fun j =>
  if j = 0 then t149 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then t151 else
  if j = 5 then w177 else
  if j = 6 then w144 else
  if j = 8 then w189 else
  t154)
private def t156 : Cert := .grow 6 (fun j =>
  if j = 0 then t144 else
  if j = 1 then w132 else
  if j = 3 then w147 else
  if j = 4 then w28 else
  if j = 5 then t147 else
  if j = 7 then w144 else
  t155)
private def t157 : Cert := .grow 9 (fun j =>
  if j = 0 then .leaf 0 9 [6,3] else
  if j = 1 then .leaf 0 1 [2,6,3,9] else
  if j = 2 then w91 else
  if j = 4 then w154 else
  if j = 5 then w164 else
  if j = 6 then w49 else
  if j = 7 then w183 else
  .leaf 0 4 [2,5,1,3,9,8])
private def t158 : Cert := .grow 3 (fun j =>
  if j = 0 then w194 else
  if j = 2 then w6 else
  if j = 4 then w179 else
  if j = 5 then w55 else
  if j = 7 then w150 else
  if j = 8 then w195 else
  t157)
private def t159 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w142 else
  if j = 6 then w179 else
  if j = 7 then w150 else
  if j = 8 then w195 else
  w49)
private def t160 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w196 else
  if j = 2 then w99 else
  if j = 3 then w49 else
  if j = 4 then w197 else
  if j = 5 then w198 else
  if j = 7 then w109 else
  w110)
private def t161 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w12 else
  if j = 4 then t159 else
  if j = 5 then w142 else
  if j = 6 then t160 else
  if j = 7 then w150 else
  if j = 8 then w195 else
  w49)
private def t162 : Cert := .grow 6 (fun j =>
  if j = 1 then w87 else
  if j = 3 then t158 else
  if j = 4 then w28 else
  if j = 5 then w114 else
  if j = 7 then w95 else
  if j = 8 then w96 else
  t161)
private def t163 : Cert := .grow 9 (fun j =>
  if j = 0 then w161 else
  if j = 1 then .leaf 0 1 [6,2,5,9] else
  if j = 2 then .leaf 0 1 [6,2,9,5] else
  if j = 3 then w164 else
  if j = 4 then w59 else
  if j = 6 then w198 else
  if j = 7 then w199 else
  .leaf 0 1 [4,8,9,5])
private def t164 : Cert := .grow 6 (fun j =>
  if j = 0 then t163 else
  if j = 1 then w132 else
  if j = 4 then w28 else
  if j = 5 then w116 else
  if j = 7 then .leaf 0 4 [2,5,1,3,6,7] else
  if j = 8 then .leaf 0 4 [2,5,1,3,6,8] else
  w198)
private def t165 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 3 then w55 else
  if j = 4 then w14 else
  if j = 6 then w116 else
  if j = 7 then w53 else
  if j = 8 then .leaf 0 4 [2,6,3,1,5,8] else
  t164)
private def t166 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w201 else
  if j = 2 then w111 else
  if j = 3 then w125 else
  if j = 4 then w202 else
  if j = 5 then w101 else
  if j = 7 then w102 else
  w103)
private def t167 : Cert := .grow 6 (fun j =>
  if j = 0 then w114 else
  if j = 1 then w132 else
  if j = 3 then w116 else
  if j = 4 then w28 else
  if j = 7 then w173 else
  if j = 8 then w200 else
  t166)
private def t168 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w142 else
  if j = 6 then w179 else
  if j = 7 then w150 else
  if j = 8 then w195 else
  w49)
private def t169 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w196 else
  if j = 2 then w99 else
  if j = 3 then w49 else
  if j = 4 then w197 else
  if j = 5 then w198 else
  if j = 7 then w109 else
  w110)
private def t170 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w12 else
  if j = 4 then t168 else
  if j = 5 then w142 else
  if j = 6 then t169 else
  if j = 7 then w150 else
  if j = 8 then w195 else
  w49)
private def t171 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w196 else
  if j = 2 then w107 else
  if j = 3 then w49 else
  if j = 4 then w197 else
  if j = 5 then w198 else
  if j = 7 then w109 else
  w110)
private def t172 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w201 else
  if j = 2 then w111 else
  if j = 3 then w125 else
  if j = 4 then w202 else
  if j = 5 then w101 else
  if j = 7 then w102 else
  w103)
private def t173 : Cert := .grow 6 (fun j =>
  if j = 0 then t170 else
  if j = 1 then w132 else
  if j = 3 then t171 else
  if j = 4 then w28 else
  if j = 5 then t172 else
  if j = 7 then w173 else
  w200)
private def t174 : Cert := .grow 6 (fun j =>
  if j = 0 then t162 else
  if j = 1 then w132 else
  if j = 3 then t165 else
  if j = 4 then w28 else
  if j = 5 then t167 else
  if j = 7 then w173 else
  if j = 8 then w200 else
  t173)
private def t175 : Cert := .grow 4 (fun j =>
  if j = 1 then w3 else
  if j = 2 then t141 else
  if j = 3 then t156 else
  if j = 5 then w14 else
  if j = 6 then w28 else
  t174)
private def t176 : Cert := .grow 4 (fun j =>
  if j = 1 then w3 else
  if j = 2 then t118 else
  if j = 3 then t138 else
  if j = 5 then w14 else
  if j = 6 then w28 else
  t175)
private def t177 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 3 then w12 else
  if j = 4 then t114 else
  t176)
private def t178 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then w132 else
  if j = 3 then w119 else
  if j = 4 then w133 else
  if j = 6 then w29 else
  if j = 7 then w36 else
  if j = 8 then w134 else
  .leaf 0 1 [2,6,7,9,5])
private def t179 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w5 else
  if j = 4 then w119 else
  if j = 6 then w55 else
  if j = 7 then w30 else
  if j = 8 then w34 else
  w135)
private def t180 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w27 else
  if j = 4 then t178 else
  if j = 5 then t179 else
  if j = 6 then w8 else
  if j = 7 then w30 else
  if j = 8 then w34 else
  w135)
private def t181 : Cert := .grow 7 (fun j =>
  if j = 0 then w128 else
  if j = 1 then w129 else
  if j = 2 then w130 else
  if j = 3 then w30 else
  if j = 4 then w131 else
  if j = 5 then w36 else
  t180)
private def t182 : Cert := .grow 7 (fun j =>
  if j = 0 then w128 else
  if j = 1 then w129 else
  if j = 2 then w130 else
  if j = 3 then w30 else
  if j = 4 then w131 else
  if j = 5 then w36 else
  t181)
private def t183 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  t182)
private def t184 : Cert := .grow 7 (fun j =>
  if j = 0 then w128 else
  if j = 1 then w129 else
  if j = 3 then w30 else
  if j = 4 then w39 else
  if j = 5 then w36 else
  if j = 8 then w140 else
  .leaf 6 8 [7,9])
private def t185 : Cert := .grow 8 (fun j =>
  if j = 0 then w76 else
  if j = 1 then .leaf 0 1 [2,7,6,8] else
  if j = 2 then .leaf 2 8 [7,6] else
  if j = 3 then w33 else
  if j = 4 then .leaf 2 6 [4,8] else
  if j = 5 then w139 else
  if j = 7 then w140 else
  t184)
private def t186 : Cert := .grow 6 (fun j =>
  if j = 0 then w136 else
  if j = 1 then w130 else
  if j = 3 then w137 else
  if j = 4 then w28 else
  if j = 5 then w138 else
  t185)
private def t187 : Cert := .grow 6 (fun j =>
  if j = 0 then w136 else
  if j = 1 then w130 else
  if j = 3 then w137 else
  if j = 4 then w28 else
  if j = 5 then w138 else
  if j = 8 then w140 else
  .leaf 6 9 [7,8])
private def t188 : Cert := .grow 8 (fun j =>
  if j = 0 then .leaf 0 8 [2,7] else
  if j = 1 then .leaf 0 1 [2,6,7,8] else
  if j = 2 then .leaf 2 8 [6,7] else
  if j = 3 then w34 else
  if j = 4 then .leaf 2 7 [4,8] else
  if j = 5 then w134 else
  if j = 6 then w140 else
  t187)
private def t189 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w5 else
  if j = 6 then w8 else
  if j = 7 then w30 else
  if j = 8 then w34 else
  w135)
private def t190 : Cert := .grow 3 (fun j =>
  if j = 0 then w118 else
  if j = 2 then w4 else
  if j = 5 then w119 else
  if j = 6 then w8 else
  if j = 7 then w30 else
  if j = 8 then w34 else
  w135)
private def t191 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w5 else
  if j = 4 then w119 else
  if j = 6 then w55 else
  if j = 7 then w30 else
  if j = 8 then w34 else
  w135)
private def t192 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then t189 else
  if j = 4 then t190 else
  if j = 5 then t191 else
  if j = 6 then w8 else
  if j = 7 then w30 else
  if j = 8 then w34 else
  w135)
private def t193 : Cert := .grow 7 (fun j =>
  if j = 0 then w128 else
  if j = 1 then w129 else
  if j = 2 then t188 else
  if j = 3 then w30 else
  if j = 4 then w141 else
  if j = 5 then w36 else
  t192)
private def t194 : Cert := .grow 7 (fun j =>
  if j = 0 then w128 else
  if j = 1 then w129 else
  if j = 2 then t186 else
  if j = 3 then w30 else
  if j = 4 then w141 else
  if j = 5 then w36 else
  t193)
private def t195 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 1 then t183 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  t194)
private def t196 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 1 then w132 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  if j = 7 then w30 else
  if j = 8 then w167 else
  w171)
private def t197 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then t196 else
  if j = 3 then w119 else
  if j = 4 then w133 else
  if j = 6 then w29 else
  if j = 7 then w203 else
  if j = 8 then .leaf 0 1 [4,3,7,8,5] else
  w204)
private def t198 : Cert := .grow 7 (fun j =>
  if j = 0 then w148 else
  if j = 1 then w158 else
  if j = 2 then .leaf 0 1 [4,2,7,3] else
  if j = 4 then w83 else
  if j = 5 then w203 else
  if j = 6 then w30 else
  t197)
private def t199 : Cert := .grow 7 (fun j =>
  if j = 0 then w148 else
  if j = 1 then w158 else
  if j = 2 then .leaf 0 1 [4,2,7,3] else
  if j = 4 then w83 else
  if j = 5 then w203 else
  if j = 6 then w30 else
  t198)
private def t200 : Cert := .grow 3 (fun j =>
  if j = 0 then w118 else
  if j = 2 then w4 else
  if j = 5 then w119 else
  if j = 6 then w8 else
  t199)
private def t201 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w123 else
  if j = 2 then w84 else
  if j = 4 then w85 else
  if j = 5 then w124 else
  if j = 6 then w49 else
  if j = 7 then w86 else
  w51)
private def t202 : Cert := .grow 3 (fun j =>
  if j = 0 then w118 else
  if j = 2 then w4 else
  if j = 5 then w119 else
  if j = 6 then w8 else
  if j = 7 then w83 else
  if j = 8 then .leaf 0 1 [2,4,7,8,3] else
  t201)
private def t203 : Cert := .grow 7 (fun j =>
  if j = 0 then w205 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then w83 else
  if j = 5 then w174 else
  if j = 6 then w144 else
  t202)
private def t204 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w181 else
  if j = 2 then w182 else
  if j = 4 then w154 else
  if j = 5 then w164 else
  if j = 6 then w49 else
  if j = 7 then w183 else
  w51)
private def t205 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w142 else
  if j = 6 then w179 else
  if j = 7 then w150 else
  if j = 8 then w180 else
  t204)
private def t206 : Cert := .grow 7 (fun j =>
  if j = 0 then w176 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then w150 else
  if j = 5 then w177 else
  if j = 6 then w178 else
  t205)
private def t207 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w185 else
  if j = 2 then w182 else
  if j = 4 then w92 else
  if j = 5 then w164 else
  if j = 6 then w125 else
  if j = 7 then w183 else
  w51)
private def t208 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w74 else
  if j = 6 then w116 else
  if j = 7 then w88 else
  if j = 8 then w180 else
  t207)
private def t209 : Cert := .grow 7 (fun j =>
  if j = 0 then w184 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then w88 else
  if j = 5 then w177 else
  if j = 6 then w144 else
  t208)
private def t210 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w187 else
  if j = 2 then w182 else
  if j = 4 then w188 else
  if j = 5 then w164 else
  if j = 6 then w49 else
  if j = 7 then w183 else
  w67)
private def t211 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w186 else
  if j = 6 then w147 else
  if j = 7 then w148 else
  if j = 8 then w33 else
  t210)
private def t212 : Cert := .grow 9 (fun j =>
  if j = 0 then w161 else
  if j = 1 then w162 else
  if j = 2 then w163 else
  if j = 3 then w164 else
  if j = 4 then w155 else
  if j = 6 then w101 else
  if j = 7 then w165 else
  w166)
private def t213 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 3 then w160 else
  if j = 4 then w14 else
  if j = 6 then w88 else
  if j = 7 then w151 else
  if j = 8 then w139 else
  t212)
private def t214 : Cert := .grow 6 (fun j =>
  if j = 0 then w142 else
  if j = 1 then w143 else
  if j = 3 then w55 else
  if j = 4 then w28 else
  if j = 5 then w74 else
  if j = 7 then w144 else
  w190)
private def t215 : Cert := .grow 9 (fun j =>
  if j = 0 then w191 else
  if j = 1 then w192 else
  if j = 2 then w193 else
  if j = 3 then w183 else
  if j = 4 then w156 else
  if j = 5 then w165 else
  if j = 6 then w171 else
  w172)
private def t216 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then t214 else
  if j = 6 then w147 else
  if j = 7 then t215 else
  if j = 8 then w33 else
  w183)
private def t217 : Cert := .grow 7 (fun j =>
  if j = 0 then t211 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then t213 else
  if j = 5 then w177 else
  if j = 6 then w144 else
  if j = 8 then w189 else
  t216)
private def t218 : Cert := .grow 6 (fun j =>
  if j = 0 then t206 else
  if j = 1 then w132 else
  if j = 3 then w147 else
  if j = 4 then w28 else
  if j = 5 then t209 else
  if j = 7 then w144 else
  t217)
private def t219 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w208 else
  if j = 2 then w70 else
  if j = 4 then w209 else
  if j = 5 then w210 else
  if j = 6 then w49 else
  if j = 7 then w211 else
  w212)
private def t220 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w68 else
  if j = 6 then w53 else
  if j = 7 then w148 else
  if j = 8 then w207 else
  t219)
private def t221 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w186 else
  if j = 6 then w147 else
  if j = 7 then w148 else
  if j = 8 then w214 else
  w183)
private def t222 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w216 else
  if j = 2 then w217 else
  if j = 3 then w211 else
  if j = 4 then w218 else
  if j = 5 then w199 else
  if j = 6 then w219 else
  w220)
private def t223 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then t221 else
  if j = 3 then w186 else
  if j = 4 then w133 else
  if j = 6 then w184 else
  if j = 7 then t222 else
  if j = 8 then w221 else
  w199)
private def t224 : Cert := .grow 7 (fun j =>
  if j = 1 then w206 else
  if j = 2 then w39 else
  if j = 3 then w148 else
  if j = 5 then t220 else
  if j = 6 then w128 else
  if j = 8 then w213 else
  t223)
private def t225 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w224 else
  if j = 2 then w193 else
  if j = 3 then w50 else
  if j = 4 then w225 else
  if j = 5 then w204 else
  if j = 6 then w171 else
  w226)
private def t226 : Cert := .grow 7 (fun j =>
  if j = 0 then w148 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 5 then w222 else
  if j = 6 then w30 else
  if j = 8 then w223 else
  t225)
private def t227 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w208 else
  if j = 2 then w70 else
  if j = 4 then w209 else
  if j = 5 then w210 else
  if j = 6 then w49 else
  if j = 7 then w211 else
  w212)
private def t228 : Cert := .grow 7 (fun j =>
  if j = 0 then t227 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then w222 else
  if j = 6 then w144 else
  if j = 8 then w227 else
  w211)
private def t229 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w68 else
  if j = 6 then w53 else
  if j = 7 then w222 else
  if j = 8 then w207 else
  t228)
private def t230 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w186 else
  if j = 6 then w147 else
  if j = 7 then w148 else
  if j = 8 then w214 else
  w183)
private def t231 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w216 else
  if j = 2 then w217 else
  if j = 3 then w211 else
  if j = 4 then w218 else
  if j = 5 then w199 else
  if j = 6 then w219 else
  w220)
private def t232 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then t230 else
  if j = 3 then w186 else
  if j = 4 then w133 else
  if j = 6 then w184 else
  if j = 7 then t231 else
  if j = 8 then w221 else
  w199)
private def t233 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w224 else
  if j = 2 then w193 else
  if j = 3 then w50 else
  if j = 4 then w225 else
  if j = 5 then w204 else
  if j = 6 then w171 else
  w226)
private def t234 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w216 else
  if j = 2 then .leaf 0 1 [2,9,7,4,3] else
  if j = 3 then w211 else
  if j = 4 then w228 else
  if j = 5 then w199 else
  if j = 6 then w219 else
  w220)
private def t235 : Cert := .grow 7 (fun j =>
  if j = 0 then t232 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then t233 else
  if j = 5 then t234 else
  if j = 6 then w144 else
  w227)
private def t236 : Cert := .grow 7 (fun j =>
  if j = 0 then t224 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then t226 else
  if j = 5 then t229 else
  if j = 6 then w144 else
  if j = 8 then w227 else
  t235)
private def t237 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 3 then w4 else
  if j = 4 then t203 else
  if j = 5 then t218 else
  if j = 7 then w39 else
  t236)
private def t238 : Cert := .grow 4 (fun j =>
  if j = 1 then w3 else
  if j = 2 then t200 else
  if j = 5 then w133 else
  if j = 6 then w28 else
  t237)
private def t239 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 1 then w27 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  if j = 7 then w36 else
  if j = 8 then .leaf 0 1 [2,6,8,7,5] else
  w219)
private def t240 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then t239 else
  if j = 4 then w133 else
  if j = 5 then w15 else
  if j = 6 then w8 else
  if j = 7 then w230 else
  if j = 8 then .leaf 0 1 [4,5,7,8,3] else
  w231)
private def t241 : Cert := .grow 7 (fun j =>
  if j = 0 then w229 else
  if j = 1 then .leaf 0 1 [2,4,5,7] else
  if j = 2 then .leaf 0 1 [4,2,7,5] else
  if j = 3 then w230 else
  if j = 4 then w174 else
  if j = 6 then w36 else
  t240)
private def t242 : Cert := .grow 7 (fun j =>
  if j = 0 then w229 else
  if j = 1 then .leaf 0 1 [2,4,5,7] else
  if j = 2 then .leaf 0 1 [4,2,7,5] else
  if j = 3 then w230 else
  if j = 4 then w174 else
  if j = 6 then w36 else
  t241)
private def t243 : Cert := .grow 5 (fun j =>
  if j = 0 then w13 else
  if j = 2 then w14 else
  if j = 3 then w15 else
  if j = 6 then w29 else
  t242)
private def t244 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then w46 else
  if j = 2 then w47 else
  if j = 4 then w48 else
  if j = 5 then w21 else
  if j = 6 then w49 else
  if j = 7 then w50 else
  w51)
private def t245 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w43 else
  if j = 6 then w6 else
  if j = 7 then w40 else
  if j = 8 then w44 else
  t244)
private def t246 : Cert := .grow 7 (fun j =>
  if j = 0 then w37 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then w40 else
  if j = 5 then w41 else
  if j = 6 then w42 else
  t245)
private def t247 : Cert := .grow 9 (fun j =>
  if j = 0 then w18 else
  if j = 1 then w57 else
  if j = 2 then w58 else
  if j = 3 then w21 else
  if j = 4 then w59 else
  if j = 6 then w23 else
  if j = 7 then w60 else
  w61)
private def t248 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then w14 else
  if j = 3 then w55 else
  if j = 6 then w10 else
  if j = 7 then w53 else
  if j = 8 then w56 else
  t247)
private def t249 : Cert := .grow 7 (fun j =>
  if j = 0 then w52 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then w40 else
  if j = 5 then w53 else
  if j = 6 then w54 else
  t248)
private def t250 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then w65 else
  if j = 2 then w66 else
  if j = 4 then w48 else
  if j = 5 then w21 else
  if j = 6 then w49 else
  if j = 7 then w50 else
  w67)
private def t251 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w63 else
  if j = 6 then w52 else
  if j = 7 then w64 else
  if j = 8 then w33 else
  t250)
private def t252 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then w69 else
  if j = 2 then w70 else
  if j = 4 then w48 else
  if j = 5 then w21 else
  if j = 6 then w49 else
  if j = 7 then w71 else
  w67)
private def t253 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w68 else
  if j = 6 then w53 else
  if j = 7 then w40 else
  if j = 8 then w33 else
  t252)
private def t254 : Cert := .grow 6 (fun j =>
  if j = 0 then w43 else
  if j = 1 then w73 else
  if j = 3 then w55 else
  if j = 4 then w28 else
  if j = 5 then w74 else
  if j = 7 then w54 else
  w75)
private def t255 : Cert := .grow 8 (fun j =>
  if j = 0 then w76 else
  if j = 1 then w77 else
  if j = 2 then w78 else
  if j = 3 then w33 else
  if j = 4 then w79 else
  if j = 5 then w17 else
  if j = 7 then w80 else
  w81)
private def t256 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then t254 else
  if j = 6 then t255 else
  if j = 7 then w40 else
  if j = 8 then w33 else
  w50)
private def t257 : Cert := .grow 7 (fun j =>
  if j = 0 then t251 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then w40 else
  if j = 5 then t253 else
  if j = 6 then w54 else
  if j = 8 then w72 else
  t256)
private def t258 : Cert := .grow 6 (fun j =>
  if j = 0 then t246 else
  if j = 1 then w27 else
  if j = 3 then t249 else
  if j = 4 then w28 else
  if j = 5 then w62 else
  if j = 7 then w54 else
  t257)
private def t259 : Cert := .grow 9 (fun j =>
  if j = 0 then w18 else
  if j = 1 then w19 else
  if j = 2 then w20 else
  if j = 3 then .leaf 0 1 [2,4,5,9,3] else
  if j = 4 then w22 else
  if j = 6 then w101 else
  if j = 7 then w175 else
  w61)
private def t260 : Cert := .grow 5 (fun j =>
  if j = 0 then w13 else
  if j = 2 then w14 else
  if j = 3 then w15 else
  if j = 6 then w29 else
  if j = 7 then w174 else
  if j = 8 then .leaf 0 1 [2,4,7,8,5] else
  t259)
private def t261 : Cert := .grow 7 (fun j =>
  if j = 0 then w205 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then w83 else
  if j = 5 then w174 else
  if j = 6 then w54 else
  t260)
private def t262 : Cert := .grow 9 (fun j =>
  if j = 0 then .leaf 0 9 [7,3] else
  if j = 1 then w233 else
  if j = 2 then w66 else
  if j = 4 then w234 else
  if j = 5 then w235 else
  if j = 6 then w49 else
  if j = 7 then w50 else
  w212)
private def t263 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w64 else
  if j = 4 then w148 else
  if j = 5 then w160 else
  if j = 6 then w52 else
  if j = 8 then w232 else
  t262)
private def t264 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w63 else
  if j = 6 then w52 else
  if j = 7 then w64 else
  if j = 8 then w232 else
  w50)
private def t265 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w236 else
  if j = 2 then w217 else
  if j = 3 then w50 else
  if j = 4 then w218 else
  if j = 5 then w237 else
  if j = 6 then w171 else
  w226)
private def t266 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then t264 else
  if j = 4 then w133 else
  if j = 5 then w63 else
  if j = 6 then w52 else
  if j = 7 then t265 else
  if j = 8 then w232 else
  w50)
private def t267 : Cert := .grow 7 (fun j =>
  if j = 1 then w206 else
  if j = 2 then w39 else
  if j = 3 then t263 else
  if j = 5 then w229 else
  if j = 6 then w128 else
  if j = 8 then w213 else
  t266)
private def t268 : Cert := .grow 9 (fun j =>
  if j = 0 then w18 else
  if j = 1 then .leaf 0 1 [7,4,5,9] else
  if j = 2 then w163 else
  if j = 3 then w235 else
  if j = 4 then w240 else
  if j = 6 then w101 else
  if j = 7 then w237 else
  .leaf 0 1 [2,8,9,5])
private def t269 : Cert := .grow 7 (fun j =>
  if j = 0 then t268 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 5 then w238 else
  if j = 6 then w30 else
  if j = 8 then w223 else
  w237)
private def t270 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then w14 else
  if j = 3 then w160 else
  if j = 6 then w88 else
  if j = 7 then w238 else
  if j = 8 then w239 else
  t269)
private def t271 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w242 else
  if j = 2 then w243 else
  if j = 3 then w231 else
  if j = 4 then w228 else
  if j = 5 then w199 else
  if j = 6 then w219 else
  w220)
private def t272 : Cert := .grow 7 (fun j =>
  if j = 0 then w229 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then w238 else
  if j = 6 then w54 else
  if j = 8 then w241 else
  t271)
private def t273 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w63 else
  if j = 6 then w52 else
  if j = 7 then w64 else
  if j = 8 then w232 else
  w50)
private def t274 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w236 else
  if j = 2 then w217 else
  if j = 3 then w50 else
  if j = 4 then w218 else
  if j = 5 then w237 else
  if j = 6 then w171 else
  w226)
private def t275 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then t273 else
  if j = 4 then w133 else
  if j = 5 then w63 else
  if j = 6 then w52 else
  if j = 7 then t274 else
  if j = 8 then w232 else
  w50)
private def t276 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w236 else
  if j = 2 then w193 else
  if j = 3 then w50 else
  if j = 4 then w225 else
  if j = 5 then w237 else
  if j = 6 then w171 else
  w226)
private def t277 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w242 else
  if j = 2 then w243 else
  if j = 3 then w231 else
  if j = 4 then w228 else
  if j = 5 then w199 else
  if j = 6 then w219 else
  w220)
private def t278 : Cert := .grow 7 (fun j =>
  if j = 0 then t275 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then t276 else
  if j = 5 then t277 else
  if j = 6 then w54 else
  w241)
private def t279 : Cert := .grow 7 (fun j =>
  if j = 0 then t267 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then t270 else
  if j = 5 then t272 else
  if j = 6 then w54 else
  if j = 8 then w241 else
  t278)
private def t280 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 3 then t258 else
  if j = 4 then t261 else
  if j = 5 then w14 else
  if j = 7 then w39 else
  t279)
private def t281 : Cert := .grow 4 (fun j =>
  if j = 1 then w3 else
  if j = 2 then t243 else
  if j = 3 then w133 else
  if j = 6 then w28 else
  t280)
private def t282 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then .leaf 0 1 [4,2,3,9] else
  if j = 2 then w84 else
  if j = 4 then w85 else
  if j = 5 then w21 else
  if j = 6 then w49 else
  if j = 7 then w86 else
  w67)
private def t283 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w5 else
  if j = 6 then w8 else
  if j = 7 then w83 else
  if j = 8 then w33 else
  t282)
private def t284 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 1 then w27 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  if j = 7 then w82 else
  t283)
private def t285 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then w46 else
  if j = 2 then w47 else
  if j = 4 then w48 else
  if j = 5 then w21 else
  if j = 6 then w49 else
  if j = 7 then w50 else
  w51)
private def t286 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w43 else
  if j = 6 then w6 else
  if j = 7 then w40 else
  if j = 8 then w44 else
  t285)
private def t287 : Cert := .grow 7 (fun j =>
  if j = 0 then w37 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then w40 else
  if j = 5 then w41 else
  if j = 6 then w42 else
  t286)
private def t288 : Cert := .grow 9 (fun j =>
  if j = 0 then w18 else
  if j = 1 then w57 else
  if j = 2 then w58 else
  if j = 3 then w21 else
  if j = 4 then w59 else
  if j = 6 then w23 else
  if j = 7 then w60 else
  w61)
private def t289 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then w14 else
  if j = 3 then w55 else
  if j = 6 then w10 else
  if j = 7 then w53 else
  if j = 8 then w56 else
  t288)
private def t290 : Cert := .grow 7 (fun j =>
  if j = 0 then w52 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then w40 else
  if j = 5 then w53 else
  if j = 6 then w54 else
  t289)
private def t291 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then w65 else
  if j = 2 then w66 else
  if j = 4 then w48 else
  if j = 5 then w21 else
  if j = 6 then w49 else
  if j = 7 then w50 else
  w67)
private def t292 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w63 else
  if j = 6 then w52 else
  if j = 7 then w64 else
  if j = 8 then w33 else
  t291)
private def t293 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then w69 else
  if j = 2 then w70 else
  if j = 4 then w48 else
  if j = 5 then w21 else
  if j = 6 then w49 else
  if j = 7 then w71 else
  w67)
private def t294 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w68 else
  if j = 6 then w53 else
  if j = 7 then w40 else
  if j = 8 then w33 else
  t293)
private def t295 : Cert := .grow 6 (fun j =>
  if j = 0 then w43 else
  if j = 1 then w73 else
  if j = 3 then w55 else
  if j = 4 then w28 else
  if j = 5 then w74 else
  if j = 7 then w54 else
  w75)
private def t296 : Cert := .grow 8 (fun j =>
  if j = 0 then w76 else
  if j = 1 then w77 else
  if j = 2 then w78 else
  if j = 3 then w33 else
  if j = 4 then w79 else
  if j = 5 then w17 else
  if j = 7 then w80 else
  w81)
private def t297 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then t295 else
  if j = 6 then t296 else
  if j = 7 then w40 else
  if j = 8 then w33 else
  w50)
private def t298 : Cert := .grow 7 (fun j =>
  if j = 0 then t292 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then w40 else
  if j = 5 then t294 else
  if j = 6 then w54 else
  if j = 8 then w72 else
  t297)
private def t299 : Cert := .grow 6 (fun j =>
  if j = 0 then t287 else
  if j = 1 then w27 else
  if j = 3 then t290 else
  if j = 4 then w28 else
  if j = 5 then w62 else
  if j = 7 then w54 else
  t298)
private def t300 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then w90 else
  if j = 2 then w91 else
  if j = 4 then w92 else
  if j = 5 then w21 else
  if j = 6 then w93 else
  if j = 7 then w50 else
  w94)
private def t301 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w74 else
  if j = 6 then w6 else
  if j = 7 then w88 else
  if j = 8 then w89 else
  t300)
private def t302 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w43 else
  if j = 6 then w6 else
  if j = 7 then w40 else
  if j = 8 then w35 else
  w49)
private def t303 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w98 else
  if j = 2 then w99 else
  if j = 3 then w93 else
  if j = 4 then w100 else
  if j = 5 then w101 else
  if j = 7 then w102 else
  w103)
private def t304 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then w12 else
  if j = 3 then w43 else
  if j = 4 then t302 else
  if j = 6 then t303 else
  if j = 7 then w41 else
  if j = 8 then w104 else
  w101)
private def t305 : Cert := .grow 6 (fun j =>
  if j = 1 then w87 else
  if j = 3 then w6 else
  if j = 4 then w28 else
  if j = 5 then t301 else
  if j = 7 then w95 else
  if j = 8 then w96 else
  t304)
private def t306 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w106 else
  if j = 2 then w107 else
  if j = 3 then w49 else
  if j = 4 then w108 else
  if j = 5 then w23 else
  if j = 7 then w109 else
  w110)
private def t307 : Cert := .grow 6 (fun j =>
  if j = 0 then w6 else
  if j = 1 then w27 else
  if j = 4 then w28 else
  if j = 5 then w10 else
  if j = 7 then w82 else
  if j = 8 then w105 else
  t306)
private def t308 : Cert := .grow 9 (fun j =>
  if j = 0 then w45 else
  if j = 1 then w90 else
  if j = 2 then w91 else
  if j = 4 then w92 else
  if j = 5 then w21 else
  if j = 6 then w93 else
  if j = 7 then w50 else
  w94)
private def t309 : Cert := .grow 6 (fun j =>
  if j = 0 then t308 else
  if j = 1 then w27 else
  if j = 3 then w10 else
  if j = 4 then w28 else
  if j = 7 then .leaf 0 4 [2,3,1,5,6,7] else
  if j = 8 then .leaf 0 4 [2,3,1,5,6,8] else
  w93)
private def t310 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w74 else
  if j = 6 then w10 else
  if j = 7 then w88 else
  if j = 8 then w89 else
  t309)
private def t311 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w43 else
  if j = 6 then w6 else
  if j = 7 then w40 else
  if j = 8 then w35 else
  w49)
private def t312 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w98 else
  if j = 2 then w99 else
  if j = 3 then w93 else
  if j = 4 then w100 else
  if j = 5 then w101 else
  if j = 7 then w102 else
  w103)
private def t313 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then w12 else
  if j = 3 then w43 else
  if j = 4 then t311 else
  if j = 6 then t312 else
  if j = 7 then w41 else
  if j = 8 then w104 else
  w101)
private def t314 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w106 else
  if j = 2 then w107 else
  if j = 3 then w49 else
  if j = 4 then w108 else
  if j = 5 then w23 else
  if j = 7 then w109 else
  w110)
private def t315 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w98 else
  if j = 2 then w111 else
  if j = 3 then w93 else
  if j = 4 then w100 else
  if j = 5 then w101 else
  if j = 7 then w102 else
  w103)
private def t316 : Cert := .grow 6 (fun j =>
  if j = 0 then t313 else
  if j = 1 then w27 else
  if j = 3 then t314 else
  if j = 4 then w28 else
  if j = 5 then t315 else
  if j = 7 then w82 else
  w105)
private def t317 : Cert := .grow 6 (fun j =>
  if j = 0 then t305 else
  if j = 1 then w27 else
  if j = 3 then t307 else
  if j = 4 then w28 else
  if j = 5 then t310 else
  if j = 7 then w82 else
  if j = 8 then w105 else
  t316)
private def t318 : Cert := .grow 4 (fun j =>
  if j = 1 then w3 else
  if j = 2 then t284 else
  if j = 3 then w4 else
  if j = 5 then t299 else
  if j = 6 then w28 else
  t317)
private def t319 : Cert := .grow 8 (fun j =>
  if j = 0 then w76 else
  if j = 1 then w168 else
  if j = 2 then w244 else
  if j = 3 then w33 else
  if j = 4 then w245 else
  if j = 5 then w139 else
  w246)
private def t320 : Cert := .grow 8 (fun j =>
  if j = 0 then w76 else
  if j = 1 then w168 else
  if j = 2 then w244 else
  if j = 3 then w33 else
  if j = 4 then w245 else
  if j = 5 then w139 else
  if j = 7 then w246 else
  t319)
private def t321 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  if j = 7 then w131 else
  t320)
private def t322 : Cert := .grow 8 (fun j =>
  if j = 0 then w76 else
  if j = 1 then w168 else
  if j = 2 then w244 else
  if j = 3 then w33 else
  if j = 4 then w245 else
  if j = 5 then w139 else
  w246)
private def t323 : Cert := .grow 8 (fun j =>
  if j = 0 then w76 else
  if j = 1 then w168 else
  if j = 2 then w244 else
  if j = 3 then w33 else
  if j = 4 then w245 else
  if j = 5 then w139 else
  if j = 7 then w246 else
  t322)
private def t324 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w5 else
  if j = 6 then w8 else
  if j = 7 then w83 else
  if j = 8 then w33 else
  w49)
private def t325 : Cert := .grow 3 (fun j =>
  if j = 0 then w118 else
  if j = 2 then w4 else
  if j = 5 then w119 else
  if j = 6 then w8 else
  if j = 7 then w83 else
  if j = 8 then w33 else
  w49)
private def t326 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w5 else
  if j = 4 then w119 else
  if j = 6 then w55 else
  if j = 7 then w83 else
  if j = 8 then w33 else
  w49)
private def t327 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then t324 else
  if j = 4 then t325 else
  if j = 5 then t326 else
  if j = 6 then w8 else
  if j = 7 then w83 else
  if j = 8 then w33 else
  w49)
private def t328 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 1 then t323 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  if j = 7 then w141 else
  t327)
private def t329 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 1 then t321 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  if j = 7 then w141 else
  t328)
private def t330 : Cert := .grow 9 (fun j =>
  if j = 0 then w161 else
  if j = 1 then .leaf 0 1 [4,2,5,9] else
  if j = 2 then w20 else
  if j = 3 then w164 else
  if j = 4 then w22 else
  if j = 6 then w101 else
  if j = 7 then w175 else
  w166)
private def t331 : Cert := .grow 5 (fun j =>
  if j = 0 then w112 else
  if j = 3 then w113 else
  if j = 4 then w14 else
  if j = 6 then w29 else
  if j = 7 then w174 else
  if j = 8 then w139 else
  t330)
private def t332 : Cert := .grow 6 (fun j =>
  if j = 0 then w26 else
  if j = 1 then w132 else
  if j = 3 then w8 else
  if j = 4 then w28 else
  if j = 5 then w29 else
  if j = 7 then w173 else
  t331)
private def t333 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w181 else
  if j = 2 then w182 else
  if j = 4 then w154 else
  if j = 5 then w164 else
  if j = 6 then w49 else
  if j = 7 then w183 else
  w51)
private def t334 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w142 else
  if j = 6 then w179 else
  if j = 7 then w150 else
  if j = 8 then w180 else
  t333)
private def t335 : Cert := .grow 7 (fun j =>
  if j = 0 then w176 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then w150 else
  if j = 5 then w177 else
  if j = 6 then w178 else
  t334)
private def t336 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w185 else
  if j = 2 then w182 else
  if j = 4 then w92 else
  if j = 5 then w164 else
  if j = 6 then w125 else
  if j = 7 then w183 else
  w51)
private def t337 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w74 else
  if j = 6 then w116 else
  if j = 7 then w88 else
  if j = 8 then w180 else
  t336)
private def t338 : Cert := .grow 7 (fun j =>
  if j = 0 then w184 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then w88 else
  if j = 5 then w177 else
  if j = 6 then w144 else
  t337)
private def t339 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w187 else
  if j = 2 then w182 else
  if j = 4 then w188 else
  if j = 5 then w164 else
  if j = 6 then w49 else
  if j = 7 then w183 else
  w67)
private def t340 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w186 else
  if j = 6 then w147 else
  if j = 7 then w148 else
  if j = 8 then w33 else
  t339)
private def t341 : Cert := .grow 9 (fun j =>
  if j = 0 then w161 else
  if j = 1 then w162 else
  if j = 2 then w163 else
  if j = 3 then w164 else
  if j = 4 then w155 else
  if j = 6 then w101 else
  if j = 7 then w165 else
  w166)
private def t342 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 3 then w160 else
  if j = 4 then w14 else
  if j = 6 then w88 else
  if j = 7 then w151 else
  if j = 8 then w139 else
  t341)
private def t343 : Cert := .grow 6 (fun j =>
  if j = 0 then w142 else
  if j = 1 then w143 else
  if j = 3 then w55 else
  if j = 4 then w28 else
  if j = 5 then w74 else
  if j = 7 then w144 else
  w190)
private def t344 : Cert := .grow 9 (fun j =>
  if j = 0 then w191 else
  if j = 1 then w192 else
  if j = 2 then w193 else
  if j = 3 then w183 else
  if j = 4 then w156 else
  if j = 5 then w165 else
  if j = 6 then w171 else
  w172)
private def t345 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then t343 else
  if j = 6 then w147 else
  if j = 7 then t344 else
  if j = 8 then w33 else
  w183)
private def t346 : Cert := .grow 7 (fun j =>
  if j = 0 then t340 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then t342 else
  if j = 5 then w177 else
  if j = 6 then w144 else
  if j = 8 then w189 else
  t345)
private def t347 : Cert := .grow 6 (fun j =>
  if j = 0 then t335 else
  if j = 1 then w132 else
  if j = 3 then w147 else
  if j = 4 then w28 else
  if j = 5 then t338 else
  if j = 7 then w144 else
  t346)
private def t348 : Cert := .grow 9 (fun j =>
  if j = 0 then .leaf 0 9 [6,3] else
  if j = 1 then .leaf 0 1 [2,6,3,9] else
  if j = 2 then w91 else
  if j = 4 then w154 else
  if j = 5 then w164 else
  if j = 6 then w49 else
  if j = 7 then w183 else
  .leaf 0 4 [2,5,1,3,9,8])
private def t349 : Cert := .grow 3 (fun j =>
  if j = 0 then w194 else
  if j = 2 then w6 else
  if j = 4 then w179 else
  if j = 5 then w55 else
  if j = 7 then w150 else
  if j = 8 then w195 else
  t348)
private def t350 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w142 else
  if j = 6 then w179 else
  if j = 7 then w150 else
  if j = 8 then w195 else
  w49)
private def t351 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w196 else
  if j = 2 then w99 else
  if j = 3 then w49 else
  if j = 4 then w197 else
  if j = 5 then w198 else
  if j = 7 then w109 else
  w110)
private def t352 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w12 else
  if j = 4 then t350 else
  if j = 5 then w142 else
  if j = 6 then t351 else
  if j = 7 then w150 else
  if j = 8 then w195 else
  w49)
private def t353 : Cert := .grow 6 (fun j =>
  if j = 1 then w87 else
  if j = 3 then t349 else
  if j = 4 then w28 else
  if j = 5 then w114 else
  if j = 7 then w95 else
  if j = 8 then w96 else
  t352)
private def t354 : Cert := .grow 9 (fun j =>
  if j = 0 then w161 else
  if j = 1 then .leaf 0 1 [6,2,5,9] else
  if j = 2 then .leaf 0 1 [6,2,9,5] else
  if j = 3 then w164 else
  if j = 4 then w59 else
  if j = 6 then w198 else
  if j = 7 then w199 else
  .leaf 0 1 [4,8,9,5])
private def t355 : Cert := .grow 6 (fun j =>
  if j = 0 then t354 else
  if j = 1 then w132 else
  if j = 4 then w28 else
  if j = 5 then w116 else
  if j = 7 then .leaf 0 4 [2,5,1,3,6,7] else
  if j = 8 then .leaf 0 4 [2,5,1,3,6,8] else
  w198)
private def t356 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 3 then w55 else
  if j = 4 then w14 else
  if j = 6 then w116 else
  if j = 7 then w53 else
  if j = 8 then .leaf 0 4 [2,6,3,1,5,8] else
  t355)
private def t357 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w201 else
  if j = 2 then w111 else
  if j = 3 then w125 else
  if j = 4 then w202 else
  if j = 5 then w101 else
  if j = 7 then w102 else
  w103)
private def t358 : Cert := .grow 6 (fun j =>
  if j = 0 then w114 else
  if j = 1 then w132 else
  if j = 3 then w116 else
  if j = 4 then w28 else
  if j = 7 then w173 else
  if j = 8 then w200 else
  t357)
private def t359 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w142 else
  if j = 6 then w179 else
  if j = 7 then w150 else
  if j = 8 then w195 else
  w49)
private def t360 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w196 else
  if j = 2 then w99 else
  if j = 3 then w49 else
  if j = 4 then w197 else
  if j = 5 then w198 else
  if j = 7 then w109 else
  w110)
private def t361 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w12 else
  if j = 4 then t359 else
  if j = 5 then w142 else
  if j = 6 then t360 else
  if j = 7 then w150 else
  if j = 8 then w195 else
  w49)
private def t362 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w196 else
  if j = 2 then w107 else
  if j = 3 then w49 else
  if j = 4 then w197 else
  if j = 5 then w198 else
  if j = 7 then w109 else
  w110)
private def t363 : Cert := .grow 9 (fun j =>
  if j = 0 then w97 else
  if j = 1 then w201 else
  if j = 2 then w111 else
  if j = 3 then w125 else
  if j = 4 then w202 else
  if j = 5 then w101 else
  if j = 7 then w102 else
  w103)
private def t364 : Cert := .grow 6 (fun j =>
  if j = 0 then t361 else
  if j = 1 then w132 else
  if j = 3 then t362 else
  if j = 4 then w28 else
  if j = 5 then t363 else
  if j = 7 then w173 else
  w200)
private def t365 : Cert := .grow 6 (fun j =>
  if j = 0 then t353 else
  if j = 1 then w132 else
  if j = 3 then t356 else
  if j = 4 then w28 else
  if j = 5 then t358 else
  if j = 7 then w173 else
  if j = 8 then w200 else
  t364)
private def t366 : Cert := .grow 4 (fun j =>
  if j = 1 then w3 else
  if j = 2 then t332 else
  if j = 3 then t347 else
  if j = 5 then w14 else
  if j = 6 then w28 else
  t365)
private def t367 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then .leaf 0 1 [2,4,7,9] else
  if j = 2 then .leaf 0 1 [4,2,9,7] else
  if j = 3 then w86 else
  if j = 4 then .leaf 0 1 [2,4,9,7] else
  if j = 5 then w175 else
  if j = 6 then .leaf 0 1 [2,6,9,7] else
  .leaf 0 1 [2,8,9,7])
private def t368 : Cert := .grow 7 (fun j =>
  if j = 0 then w205 else
  if j = 2 then w39 else
  if j = 3 then w83 else
  if j = 5 then w174 else
  if j = 6 then w129 else
  if j = 8 then .leaf 0 1 [4,2,8,7] else
  t367)
private def t369 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then .leaf 0 1 [2,4,7,9] else
  if j = 2 then .leaf 0 1 [4,2,9,7] else
  if j = 3 then w86 else
  if j = 4 then .leaf 0 1 [2,4,9,7] else
  if j = 5 then w175 else
  if j = 6 then .leaf 0 1 [2,6,9,7] else
  .leaf 0 1 [2,8,9,7])
private def t370 : Cert := .grow 7 (fun j =>
  if j = 0 then w205 else
  if j = 1 then t369 else
  if j = 2 then w39 else
  if j = 3 then w83 else
  if j = 5 then w174 else
  if j = 6 then w141 else
  .leaf 2 8 [4,7])
private def t371 : Cert := .grow 7 (fun j =>
  if j = 0 then w205 else
  if j = 1 then t368 else
  if j = 2 then w39 else
  if j = 3 then w83 else
  if j = 5 then w174 else
  if j = 6 then w141 else
  if j = 8 then .leaf 2 8 [4,7] else
  t370)
private def t372 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w208 else
  if j = 2 then w70 else
  if j = 4 then w209 else
  if j = 5 then w210 else
  if j = 6 then w49 else
  if j = 7 then w211 else
  w212)
private def t373 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w68 else
  if j = 6 then w53 else
  if j = 7 then w148 else
  if j = 8 then w207 else
  t372)
private def t374 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w186 else
  if j = 6 then w147 else
  if j = 7 then w148 else
  if j = 8 then w214 else
  w183)
private def t375 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w216 else
  if j = 2 then w217 else
  if j = 3 then w211 else
  if j = 4 then w218 else
  if j = 5 then w199 else
  if j = 6 then w219 else
  w220)
private def t376 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then t374 else
  if j = 3 then w186 else
  if j = 4 then w133 else
  if j = 6 then w184 else
  if j = 7 then t375 else
  if j = 8 then w221 else
  w199)
private def t377 : Cert := .grow 7 (fun j =>
  if j = 1 then w206 else
  if j = 2 then w39 else
  if j = 3 then w148 else
  if j = 5 then t373 else
  if j = 6 then w128 else
  if j = 8 then w213 else
  t376)
private def t378 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w224 else
  if j = 2 then w193 else
  if j = 3 then w50 else
  if j = 4 then w225 else
  if j = 5 then w204 else
  if j = 6 then w171 else
  w226)
private def t379 : Cert := .grow 7 (fun j =>
  if j = 0 then w148 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 5 then w222 else
  if j = 6 then w30 else
  if j = 8 then w223 else
  t378)
private def t380 : Cert := .grow 9 (fun j =>
  if j = 0 then w122 else
  if j = 1 then w208 else
  if j = 2 then w70 else
  if j = 4 then w209 else
  if j = 5 then w210 else
  if j = 6 then w49 else
  if j = 7 then w211 else
  w212)
private def t381 : Cert := .grow 7 (fun j =>
  if j = 0 then t380 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then w222 else
  if j = 6 then w144 else
  if j = 8 then w227 else
  w211)
private def t382 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w68 else
  if j = 6 then w53 else
  if j = 7 then w222 else
  if j = 8 then w207 else
  t381)
private def t383 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w4 else
  if j = 5 then w186 else
  if j = 6 then w147 else
  if j = 7 then w148 else
  if j = 8 then w214 else
  w183)
private def t384 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w216 else
  if j = 2 then w217 else
  if j = 3 then w211 else
  if j = 4 then w218 else
  if j = 5 then w199 else
  if j = 6 then w219 else
  w220)
private def t385 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then t383 else
  if j = 3 then w186 else
  if j = 4 then w133 else
  if j = 6 then w184 else
  if j = 7 then t384 else
  if j = 8 then w221 else
  w199)
private def t386 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w224 else
  if j = 2 then w193 else
  if j = 3 then w50 else
  if j = 4 then w225 else
  if j = 5 then w204 else
  if j = 6 then w171 else
  w226)
private def t387 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w216 else
  if j = 2 then .leaf 0 1 [2,9,7,4,3] else
  if j = 3 then w211 else
  if j = 4 then w228 else
  if j = 5 then w199 else
  if j = 6 then w219 else
  w220)
private def t388 : Cert := .grow 7 (fun j =>
  if j = 0 then t385 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then t386 else
  if j = 5 then t387 else
  if j = 6 then w144 else
  w227)
private def t389 : Cert := .grow 7 (fun j =>
  if j = 0 then t377 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then t379 else
  if j = 5 then t382 else
  if j = 6 then w144 else
  if j = 8 then w227 else
  t388)
private def t390 : Cert := .grow 9 (fun j =>
  if j = 0 then .leaf 0 9 [7,3] else
  if j = 1 then w233 else
  if j = 2 then w66 else
  if j = 4 then w234 else
  if j = 5 then w235 else
  if j = 6 then w49 else
  if j = 7 then w50 else
  w212)
private def t391 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w64 else
  if j = 4 then w148 else
  if j = 5 then w160 else
  if j = 6 then w52 else
  if j = 8 then w232 else
  t390)
private def t392 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w63 else
  if j = 6 then w52 else
  if j = 7 then w64 else
  if j = 8 then w232 else
  w50)
private def t393 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w236 else
  if j = 2 then w217 else
  if j = 3 then w50 else
  if j = 4 then w218 else
  if j = 5 then w237 else
  if j = 6 then w171 else
  w226)
private def t394 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then t392 else
  if j = 4 then w133 else
  if j = 5 then w63 else
  if j = 6 then w52 else
  if j = 7 then t393 else
  if j = 8 then w232 else
  w50)
private def t395 : Cert := .grow 7 (fun j =>
  if j = 1 then w206 else
  if j = 2 then w39 else
  if j = 3 then t391 else
  if j = 5 then w229 else
  if j = 6 then w128 else
  if j = 8 then w213 else
  t394)
private def t396 : Cert := .grow 9 (fun j =>
  if j = 0 then w18 else
  if j = 1 then .leaf 0 1 [7,4,5,9] else
  if j = 2 then w163 else
  if j = 3 then w235 else
  if j = 4 then w240 else
  if j = 6 then w101 else
  if j = 7 then w237 else
  .leaf 0 1 [2,8,9,5])
private def t397 : Cert := .grow 7 (fun j =>
  if j = 0 then t396 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 5 then w238 else
  if j = 6 then w30 else
  if j = 8 then w223 else
  w237)
private def t398 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then w14 else
  if j = 3 then w160 else
  if j = 6 then w88 else
  if j = 7 then w238 else
  if j = 8 then w239 else
  t397)
private def t399 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w242 else
  if j = 2 then w243 else
  if j = 3 then w231 else
  if j = 4 then w228 else
  if j = 5 then w199 else
  if j = 6 then w219 else
  w220)
private def t400 : Cert := .grow 7 (fun j =>
  if j = 0 then w229 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then w238 else
  if j = 6 then w54 else
  if j = 8 then w241 else
  t399)
private def t401 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 4 then w4 else
  if j = 5 then w63 else
  if j = 6 then w52 else
  if j = 7 then w64 else
  if j = 8 then w232 else
  w50)
private def t402 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w236 else
  if j = 2 then w217 else
  if j = 3 then w50 else
  if j = 4 then w218 else
  if j = 5 then w237 else
  if j = 6 then w171 else
  w226)
private def t403 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then t401 else
  if j = 4 then w133 else
  if j = 5 then w63 else
  if j = 6 then w52 else
  if j = 7 then t402 else
  if j = 8 then w232 else
  w50)
private def t404 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w236 else
  if j = 2 then w193 else
  if j = 3 then w50 else
  if j = 4 then w225 else
  if j = 5 then w237 else
  if j = 6 then w171 else
  w226)
private def t405 : Cert := .grow 9 (fun j =>
  if j = 0 then w215 else
  if j = 1 then w242 else
  if j = 2 then w243 else
  if j = 3 then w231 else
  if j = 4 then w228 else
  if j = 5 then w199 else
  if j = 6 then w219 else
  w220)
private def t406 : Cert := .grow 7 (fun j =>
  if j = 0 then t403 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then t404 else
  if j = 5 then t405 else
  if j = 6 then w54 else
  w241)
private def t407 : Cert := .grow 7 (fun j =>
  if j = 0 then t395 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then t398 else
  if j = 5 then t400 else
  if j = 6 then w54 else
  if j = 8 then w241 else
  t406)
private def t408 : Cert := .grow 8 (fun j =>
  if j = 0 then w247 else
  if j = 1 then w248 else
  if j = 3 then w249 else
  if j = 4 then w145 else
  if j = 5 then w250 else
  if j = 6 then w169 else
  if j = 7 then .leaf 0 1 [4,7,8,2,3] else
  .leaf 0 1 [4,9,8,2,3])
private def t409 : Cert := .grow 6 (fun j =>
  if j = 0 then w6 else
  if j = 1 then w27 else
  if j = 4 then w28 else
  if j = 5 then w10 else
  if j = 7 then w82 else
  if j = 8 then w78 else
  w108)
private def t410 : Cert := .grow 5 (fun j =>
  if j = 0 then .leaf 0 5 [2,6] else
  if j = 2 then w12 else
  if j = 3 then w74 else
  if j = 4 then w62 else
  if j = 7 then w207 else
  if j = 8 then w32 else
  w252)
private def t411 : Cert := .grow 8 (fun j =>
  if j = 0 then w251 else
  if j = 1 then w248 else
  if j = 3 then t410 else
  if j = 4 then w145 else
  if j = 5 then .leaf 2 8 [6,5] else
  if j = 6 then w170 else
  if j = 7 then .leaf 0 1 [4,7,8,2,3] else
  .leaf 0 1 [4,9,8,2,3])
private def t412 : Cert := .grow 6 (fun j =>
  if j = 0 then w169 else
  if j = 1 then w27 else
  if j = 3 then w78 else
  if j = 4 then w28 else
  if j = 5 then w170 else
  if j = 7 then w82 else
  w108)
private def t413 : Cert := .grow 6 (fun j =>
  if j = 0 then t408 else
  if j = 1 then w27 else
  if j = 3 then t409 else
  if j = 4 then w28 else
  if j = 5 then t411 else
  if j = 7 then w82 else
  if j = 8 then t412 else
  w108)
private def t414 : Cert := .grow 9 (fun j =>
  if j = 0 then w253 else
  if j = 1 then w152 else
  if j = 2 then w153 else
  if j = 3 then w209 else
  if j = 5 then w240 else
  if j = 6 then w157 else
  if j = 7 then w218 else
  .leaf 0 1 [2,8,9,4,3])
private def t415 : Cert := .grow 7 (fun j =>
  if j = 0 then w148 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 5 then w222 else
  if j = 6 then w30 else
  if j = 8 then w223 else
  w225)
private def t416 : Cert := .grow 5 (fun j =>
  if j = 0 then .leaf 0 5 [4,7] else
  if j = 2 then w177 else
  if j = 3 then w68 else
  if j = 4 then w133 else
  if j = 6 then w92 else
  if j = 8 then w255 else
  w210)
private def t417 : Cert := .grow 9 (fun j =>
  if j = 0 then w254 else
  if j = 1 then w152 else
  if j = 2 then w153 else
  if j = 3 then t416 else
  if j = 5 then .leaf 4 9 [7,5] else
  if j = 6 then w157 else
  if j = 7 then w228 else
  .leaf 0 1 [2,8,9,4,3])
private def t418 : Cert := .grow 7 (fun j =>
  if j = 0 then w218 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then w225 else
  if j = 5 then w228 else
  if j = 6 then w144 else
  w227)
private def t419 : Cert := .grow 7 (fun j =>
  if j = 0 then t414 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then t415 else
  if j = 5 then t417 else
  if j = 6 then w144 else
  if j = 8 then w227 else
  t418)
private def t420 : Cert := .grow 6 (fun j =>
  if j = 0 then w169 else
  if j = 1 then w27 else
  if j = 3 then w55 else
  if j = 4 then w28 else
  if j = 5 then w74 else
  if j = 7 then w82 else
  w108)
private def t421 : Cert := .grow 6 (fun j =>
  if j = 0 then w43 else
  if j = 1 then w27 else
  if j = 3 then w55 else
  if j = 4 then w28 else
  if j = 5 then w74 else
  if j = 7 then w82 else
  if j = 8 then t420 else
  w108)
private def t422 : Cert := .grow 7 (fun j =>
  if j = 0 then w218 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then w160 else
  if j = 5 then w68 else
  if j = 6 then w144 else
  w227)
private def t423 : Cert := .grow 7 (fun j =>
  if j = 0 then w186 else
  if j = 1 then w159 else
  if j = 2 then w39 else
  if j = 3 then w160 else
  if j = 5 then w68 else
  if j = 6 then w144 else
  if j = 8 then w227 else
  t422)
private def t424 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then t421 else
  if j = 4 then t423 else
  if j = 6 then w55 else
  if j = 7 then w160 else
  if j = 8 then w256 else
  w257)
private def t425 : Cert := .grow 8 (fun j =>
  if j = 0 then w247 else
  if j = 1 then .leaf 1 8 [5,2] else
  if j = 3 then w249 else
  if j = 4 then w145 else
  if j = 5 then w250 else
  if j = 6 then w169 else
  if j = 7 then .leaf 0 1 [4,7,8,2,5] else
  .leaf 0 1 [4,9,8,2,5])
private def t426 : Cert := .grow 3 (fun j =>
  if j = 0 then w194 else
  if j = 2 then w6 else
  if j = 4 then .leaf 0 1 [2,6,3,4,5] else
  if j = 5 then w55 else
  if j = 7 then .leaf 0 1 [6,3,7,4,5] else
  if j = 8 then .leaf 0 6 [4,5,1,3,8,2] else
  .leaf 0 1 [6,3,9,4,5])
private def t427 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then t425 else
  if j = 3 then w55 else
  if j = 4 then t426 else
  if j = 6 then .leaf 1 5 [3,6] else
  if j = 7 then w53 else
  if j = 8 then w250 else
  w59)
private def t428 : Cert := .grow 3 (fun j =>
  if j = 0 then w194 else
  if j = 2 then w27 else
  if j = 4 then .leaf 0 4 [2,8,5,1,6,3] else
  if j = 5 then w55 else
  if j = 7 then w239 else
  if j = 8 then .leaf 0 1 [2,6,3,8,5] else
  w255)
private def t429 : Cert := .grow 8 (fun j =>
  if j = 0 then .leaf 0 1 [8,2,6,3] else
  if j = 1 then .leaf 1 8 [6,2] else
  if j = 3 then .leaf 0 1 [2,8,3,6] else
  if j = 4 then w145 else
  if j = 5 then t428 else
  if j = 6 then w78 else
  if j = 7 then .leaf 0 1 [4,7,8,2,6] else
  .leaf 0 1 [4,9,8,2,6])
private def t430 : Cert := .grow 6 (fun j =>
  if j = 0 then t427 else
  if j = 1 then t429 else
  if j = 4 then w28 else
  if j = 5 then .leaf 1 5 [3,6] else
  if j = 7 then .leaf 0 1 [4,7,6,3] else
  if j = 8 then w78 else
  .leaf 0 1 [4,9,6,3])
private def t431 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w64 else
  if j = 4 then w148 else
  if j = 5 then w160 else
  if j = 6 then .leaf 0 1 [7,3,6,2,5] else
  if j = 8 then .leaf 0 1 [7,3,8,2,5] else
  w188)
private def t432 : Cert := .grow 9 (fun j =>
  if j = 0 then w253 else
  if j = 1 then .leaf 1 9 [5,4] else
  if j = 2 then w153 else
  if j = 3 then w234 else
  if j = 5 then w240 else
  if j = 6 then .leaf 0 1 [2,6,9,4,5] else
  if j = 7 then w218 else
  .leaf 0 1 [2,8,9,4,5])
private def t433 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then t431 else
  if j = 3 then w160 else
  if j = 4 then t432 else
  if j = 6 then w88 else
  if j = 7 then .leaf 1 5 [3,7] else
  if j = 8 then w239 else
  w240)
private def t434 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then .leaf 0 4 [2,3,7,1,5,9] else
  if j = 4 then w159 else
  if j = 5 then w160 else
  if j = 6 then w59 else
  if j = 8 then w252 else
  .leaf 0 1 [4,7,3,9,5])
private def t435 : Cert := .grow 9 (fun j =>
  if j = 0 then .leaf 0 1 [9,4,7,3] else
  if j = 1 then .leaf 1 9 [7,4] else
  if j = 2 then w153 else
  if j = 3 then .leaf 0 1 [4,9,3,7] else
  if j = 5 then t434 else
  if j = 6 then .leaf 0 1 [2,6,9,4,7] else
  if j = 7 then w225 else
  .leaf 0 1 [2,8,9,4,7])
private def t436 : Cert := .grow 7 (fun j =>
  if j = 0 then t433 else
  if j = 1 then t435 else
  if j = 2 then w39 else
  if j = 5 then .leaf 1 5 [3,7] else
  if j = 6 then w30 else
  if j = 8 then w223 else
  w225)
private def t437 : Cert := .grow 6 (fun j =>
  if j = 0 then w247 else
  if j = 1 then w132 else
  if j = 3 then .leaf 0 1 [8,2,6,3] else
  if j = 4 then w28 else
  if j = 5 then w251 else
  if j = 7 then w173 else
  if j = 8 then w76 else
  w202)
private def t438 : Cert := .grow 3 (fun j =>
  if j = 0 then .leaf 0 3 [2,8] else
  if j = 2 then w31 else
  if j = 4 then .leaf 0 1 [2,8,3,4,5] else
  if j = 5 then w256 else
  if j = 6 then .leaf 0 8 [4,5,1,3,6,2] else
  if j = 7 then .leaf 0 1 [8,3,7,4,5] else
  .leaf 0 1 [8,3,9,4,5])
private def t439 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then t437 else
  if j = 3 then w256 else
  if j = 4 then t438 else
  if j = 6 then w251 else
  if j = 7 then w207 else
  if j = 8 then .leaf 1 5 [3,8] else
  w252)
private def t440 : Cert := .grow 3 (fun j =>
  if j = 0 then .leaf 0 3 [2,8] else
  if j = 2 then w248 else
  if j = 4 then .leaf 0 4 [2,6,5,1,8,3] else
  if j = 5 then w74 else
  if j = 6 then .leaf 0 1 [2,6,3,8] else
  if j = 7 then w88 else
  w92)
private def t441 : Cert := .grow 6 (fun j =>
  if j = 0 then w249 else
  if j = 1 then .leaf 1 8 [6,2] else
  if j = 3 then .leaf 0 1 [2,6,3,8] else
  if j = 4 then w28 else
  if j = 5 then t440 else
  if j = 7 then .leaf 0 1 [4,7,6,2,8] else
  if j = 8 then w33 else
  .leaf 0 1 [4,9,6,2,8])
private def t442 : Cert := .grow 8 (fun j =>
  if j = 0 then t439 else
  if j = 1 then t441 else
  if j = 4 then w145 else
  if j = 5 then .leaf 1 5 [3,8] else
  if j = 6 then w33 else
  if j = 7 then w44 else
  .leaf 0 1 [4,9,8,3])
private def t443 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w45 else
  if j = 4 then w122 else
  if j = 5 then w257 else
  if j = 6 then .leaf 0 1 [9,3,6,2,5] else
  if j = 7 then .leaf 0 9 [2,5,1,3,7,4] else
  .leaf 0 1 [9,3,8,2,5])
private def t444 : Cert := .grow 7 (fun j =>
  if j = 0 then w253 else
  if j = 1 then w38 else
  if j = 2 then w39 else
  if j = 3 then .leaf 0 1 [9,3,7,4,5] else
  if j = 5 then w254 else
  if j = 6 then w54 else
  if j = 8 then w241 else
  w215)
private def t445 : Cert := .grow 5 (fun j =>
  if j = 0 then w11 else
  if j = 2 then t443 else
  if j = 3 then w257 else
  if j = 4 then t444 else
  if j = 6 then w92 else
  if j = 7 then w254 else
  if j = 8 then w255 else
  .leaf 1 5 [3,9])
private def t446 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then w69 else
  if j = 4 then w152 else
  if j = 5 then w68 else
  if j = 6 then w53 else
  if j = 7 then w233 else
  w207)
private def t447 : Cert := .grow 7 (fun j =>
  if j = 0 then w209 else
  if j = 1 then .leaf 1 9 [7,4] else
  if j = 2 then w39 else
  if j = 3 then w233 else
  if j = 5 then t446 else
  if j = 6 then .leaf 0 1 [2,6,7,4,9] else
  if j = 8 then .leaf 0 1 [2,8,7,4,9] else
  w50)
private def t448 : Cert := .grow 9 (fun j =>
  if j = 0 then t445 else
  if j = 1 then t447 else
  if j = 2 then w153 else
  if j = 5 then .leaf 1 5 [3,9] else
  if j = 6 then w49 else
  if j = 7 then w50 else
  w212)
private def t449 : Cert := .grow 3 (fun j =>
  if j = 0 then w2 else
  if j = 2 then t413 else
  if j = 4 then t419 else
  if j = 5 then t424 else
  if j = 6 then t430 else
  if j = 7 then t436 else
  if j = 8 then t442 else
  t448)
private def t450 : Cert := .grow 4 (fun j =>
  if j = 1 then w3 else
  if j = 2 then t371 else
  if j = 3 then t389 else
  if j = 5 then t407 else
  if j = 6 then w28 else
  if j = 8 then w145 else
  t449)
private def t451 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 3 then t318 else
  if j = 4 then t329 else
  if j = 5 then t366 else
  if j = 7 then w39 else
  t450)
private def t452 : Cert := .grow 4 (fun j =>
  if j = 1 then w3 else
  if j = 2 then t195 else
  if j = 3 then t238 else
  if j = 5 then t281 else
  if j = 6 then w28 else
  t451)
private def t453 : Cert := .grow 2 (fun j =>
  if j = 1 then w1 else
  if j = 3 then t71 else
  if j = 4 then t106 else
  if j = 5 then t177 else
  t452)
private def t454 : Cert := .grow 1 (fun j =>
  if j = 2 then w1 else
  if j = 4 then w3 else
  t453)
private def t455 : Cert := .grow 0 (fun j =>
  if j = 3 then w2 else
  t454)
private def t456 : Cert := .grow 1 (fun j =>
  if j = 2 then w1 else
  t455)
private def t457 : Cert := .grow 0 (fun _ => t456)

set_option maxRecDepth 8192 in
private theorem verified : check t457 2 [] = true := by decide +kernel

private theorem find (size : Fintype.card V ≤ 10) (dif : x ≠ y)
    (notAdj : ¬ G.Adj x y) (two : ∀ v, 2 ≤ G.degree v)
    (three : ∀ v, v ≠ x → v ≠ y → 3 ≤ G.degree v) :
    Result G x y :=
  sound size notAdj two three t457 verified (initial G dif)

end TwoTerminals

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro V G _ _ x y size dif na _ two three _ _
  rcases TwoTerminals.find size dif na two three with ⟨v,c,hc,h⟩|⟨p,hp,h⟩
  · left
    rcases h with h|h
    · exact ⟨2,v,c,by decide,hc,h⟩
    · exact ⟨3,v,c,by decide,hc,h⟩
  · right
    unfold TwoTerminals.goalLen at h
    rcases of_decide_eq_true h with h|h|h
    · exact ⟨2,p,by decide,hp,Or.inl (by omega)⟩
    · exact ⟨3,p,by decide,hp,Or.inr (by omega)⟩
    · exact ⟨3,p,by decide,hp,Or.inl (by omega)⟩
