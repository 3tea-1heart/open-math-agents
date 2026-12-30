import OMAReductions.R_wpc_graph_isomorphism_in_p_R1

/-!
# Proof of H1 for wpc-graph-isomorphism-in-p.R1

We construct a uniform graph transformation `f : FiniteGraph → FiniteGraph` with
`(f g).n = 64 * g.n + 126` via a 5-block half-graph `H(g)` on `32 * g.n + 63` vertices
and its antipodal double `Double(H(g))`. Every vertex has exact degree `32 * g.n + 62`,
the graph has a clique of size `24 * g.n + 48 ≥ 3 * N / 8`, diameter at most `3`,
and remains connected after deleting fewer than `N / 32` vertices.
Isomorphism preservation is proved via true-twin classes and common-neighbor counts.
Polytime computability under composition is proved by an explicit multi-stack `FinTM2`
machine composed with any polytime decider.
-/

namespace OMA_wpc_gi_R1_H1

open OMA.S_wpc_graph_isomorphism_in_p

/-! ## Section 1: Graph gadget `f` and its structural properties -/

abbrev halfSize (n : ℕ) : ℕ := 32 * n + 63
abbrev fullSize (n : ℕ) : ℕ := 64 * n + 126

inductive Block
  | A | Ka | Kb | Za | Zb
  deriving DecidableEq

instance : Fintype Block :=
  ⟨{.A, .Ka, .Kb, .Za, .Zb}, by intro b; cases b <;> simp⟩

def blkOf (n : ℕ) (u : Fin (halfSize n)) : Block :=
  if u.val < n then .A
  else if u.val < 13 * n + 24 then .Ka
  else if u.val < 25 * n + 48 then .Kb
  else if u.val < 29 * n + 56 then .Za
  else .Zb

def blkAdj : Block → Block → Bool
  | .A,  .Ka => true | .A,  .Kb => true | .A,  .Za => true
  | .Ka, .A  => true | .Ka, .Ka => true | .Ka, .Kb => true | .Ka, .Za => true | .Ka, .Zb => true
  | .Kb, .A  => true | .Kb, .Ka => true | .Kb, .Kb => true
  | .Za, .A  => true | .Za, .Ka => true | .Za, .Za => true
  | .Zb, .Ka => true | .Zb, .Zb => true
  | _,   _   => false

lemma blkAdj_symm (a b : Block) : blkAdj a b = blkAdj b a := by
  cases a <;> cases b <;> rfl

def halfAdj (g : FiniteGraph) (u v : Fin (halfSize g.n)) : Prop :=
  if hu : u.val < g.n then
    if hv : v.val < g.n then
      g.graph.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
    else
      blkAdj .A (blkOf g.n v) = true
  else if v.val < g.n then
    blkAdj (blkOf g.n u) .A = true
  else
    u ≠ v ∧ blkAdj (blkOf g.n u) (blkOf g.n v) = true

def halfGraph (g : FiniteGraph) : SimpleGraph (Fin (halfSize g.n)) where
  Adj := halfAdj g
  symm := ⟨by
    intro u v h
    unfold halfAdj at h ⊢
    by_cases hu : u.val < g.n <;> by_cases hv : v.val < g.n <;> simp only [hu, hv, ↓reduceDIte, ↓reduceIte] at h ⊢
    · exact g.graph.symm.symm _ _ h
    · rwa [blkAdj_symm]
    · rwa [blkAdj_symm]
    · exact ⟨h.1.symm, by rw [blkAdj_symm]; exact h.2⟩⟩
  loopless := ⟨by
    intro u h
    unfold halfAdj at h
    by_cases hu : u.val < g.n <;> simp only [hu, ↓reduceDIte, ↓reduceIte] at h
    · exact g.graph.loopless.irrefl _ h
    · exact h.1 rfl⟩

def side (n : ℕ) (x : Fin (fullSize n)) : Bool :=
  decide (halfSize n ≤ x.val)

def proj (n : ℕ) (x : Fin (fullSize n)) : Fin (halfSize n) :=
  ⟨if x.val < halfSize n then x.val else x.val - halfSize n, by
    have hx := x.isLt; unfold halfSize fullSize at *; split_ifs <;> omega⟩

def liftV (n : ℕ) (s : Bool) (u : Fin (halfSize n)) : Fin (fullSize n) :=
  ⟨if s then u.val + halfSize n else u.val, by
    have hu := u.isLt; unfold halfSize fullSize at *; split_ifs <;> omega⟩

@[simp] lemma side_liftV (n : ℕ) (s : Bool) (u : Fin (halfSize n)) :
    side n (liftV n s u) = s := by
  unfold side liftV
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_le]; exact u.isLt
  · simp only [↓reduceIte, decide_eq_true_eq]; omega

@[simp] lemma proj_liftV (n : ℕ) (s : Bool) (u : Fin (halfSize n)) :
    proj n (liftV n s u) = u := by
  ext; unfold proj liftV
  cases s
  · simp [u.isLt]
  · have hu := u.isLt; simp only [↓reduceIte]; split_ifs <;> omega

@[simp] lemma liftV_side_proj (n : ℕ) (x : Fin (fullSize n)) :
    liftV n (side n x) (proj n x) = x := by
  ext; unfold liftV side proj
  by_cases h : x.val < halfSize n
  · have h1 : ¬ (halfSize n ≤ x.val) := by omega
    simp [h, h1]
  · have h1 : halfSize n ≤ x.val := by omega
    simp [h, h1]

def fullAdj (g : FiniteGraph) (x y : Fin (fullSize g.n)) : Prop :=
  if side g.n x = side g.n y then
    (halfGraph g).Adj (proj g.n x) (proj g.n y)
  else
    proj g.n x ≠ proj g.n y ∧ ¬ (halfGraph g).Adj (proj g.n x) (proj g.n y)

def fullGraph (g : FiniteGraph) : SimpleGraph (Fin (fullSize g.n)) where
  Adj := fullAdj g
  symm := ⟨by
    intro x y h
    unfold fullAdj at h ⊢
    by_cases hs : side g.n x = side g.n y
    · rw [if_pos hs] at h; rw [if_pos hs.symm]
      exact (halfGraph g).symm.symm _ _ h
    · have hs' : side g.n y ≠ side g.n x := Ne.symm hs
      rw [if_neg hs] at h; rw [if_neg hs']
      exact ⟨h.1.symm, fun hadj => h.2 ((halfGraph g).symm.symm _ _ hadj)⟩⟩
  loopless := ⟨by
    intro x h
    unfold fullAdj at h
    rw [if_pos rfl] at h
    exact (halfGraph g).loopless.irrefl _ h⟩

def gadget (g : FiniteGraph) : FiniteGraph :=
  ⟨fullSize g.n, fullGraph g⟩

lemma gadget_regular (g : FiniteGraph) (x : Fin (fullSize g.n)) :
    2 * (Nat.card ((fullGraph g).neighborSet x) + 1) = fullSize g.n := by
  classical
  let e : ((fullGraph g).neighborSet x) ≃ {v : Fin (halfSize g.n) // v ≠ proj g.n x} :=
    { toFun := fun y => ⟨proj g.n y.1, by
        intro heq
        have hy : fullAdj g x y.1 := y.2
        unfold fullAdj at hy
        split_ifs at hy
        · rw [heq] at hy; exact (halfGraph g).loopless.irrefl _ hy
        · exact hy.1 heq.symm⟩
      invFun := fun v =>
        ⟨liftV g.n (if (halfGraph g).Adj (proj g.n x) v.1 then side g.n x else !(side g.n x)) v.1, by
          show fullAdj g x _
          unfold fullAdj
          simp only [side_liftV, proj_liftV]
          by_cases h : (halfGraph g).Adj (proj g.n x) v.1
          · simp [h]
          · have hne : side g.n x ≠ !(side g.n x) := by cases side g.n x <;> decide
            simp [h, hne, v.2.symm]⟩
      left_inv := by
        rintro ⟨y, hy⟩
        ext1
        have hy' : fullAdj g x y := hy
        unfold fullAdj at hy'
        by_cases hs : side g.n x = side g.n y
        · simp only [hs, ↓reduceIte] at hy'
          simp [hy', hs]
        · simp only [hs, ↓reduceIte] at hy'
          have hnot : (!side g.n x) = side g.n y := by
            cases h1 : side g.n x <;> cases h2 : side g.n y <;> simp_all
          simp [hy'.2, hnot]
      right_inv := by
        rintro ⟨v, hv⟩
        ext1
        simp }
  have hcard : Nat.card ((fullGraph g).neighborSet x) = Nat.card {v : Fin (halfSize g.n) // v ≠ proj g.n x} :=
    Nat.card_congr e
  have hcard2 : Nat.card {v : Fin (halfSize g.n) // v ≠ proj g.n x} = halfSize g.n - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hcard, hcard2]
  unfold halfSize fullSize
  omega

lemma gadget_clique (g : FiniteGraph) :
    Nonempty ((⊤ : SimpleGraph (Fin (3 * fullSize g.n / 8))) ↪g fullGraph g) := by
  have hlt (i : Fin (3 * fullSize g.n / 8)) : g.n + i.val < halfSize g.n := by
    have hi := i.isLt; unfold fullSize halfSize at *; omega
  have hlt2 (i : Fin (3 * fullSize g.n / 8)) : g.n + i.val < 25 * g.n + 48 := by
    have hi := i.isLt; unfold fullSize at *; omega
  let emb : Fin (3 * fullSize g.n / 8) ↪ Fin (fullSize g.n) :=
    ⟨fun i => liftV g.n false ⟨g.n + i.val, hlt i⟩, by
      intro i j hij
      have := congrArg (fun x => (proj g.n x).val) hij
      simp only [proj_liftV] at this
      ext; omega⟩
  refine ⟨⟨emb, ?_⟩⟩
  intro i j
  rw [SimpleGraph.top_adj]
  change fullAdj g (liftV g.n false ⟨g.n + i.val, hlt i⟩) (liftV g.n false ⟨g.n + j.val, hlt j⟩) ↔ i ≠ j
  unfold fullAdj
  simp only [side_liftV, proj_liftV, ↓reduceIte]
  show halfAdj g _ _ ↔ i ≠ j
  unfold halfAdj
  have hi : ¬ (g.n + i.val < g.n) := by omega
  have hj : ¬ (g.n + j.val < g.n) := by omega
  simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
  have hbi : blkOf g.n ⟨g.n + i.val, hlt i⟩ = .Ka ∨ blkOf g.n ⟨g.n + i.val, hlt i⟩ = .Kb := by
    have := hlt2 i
    unfold blkOf; dsimp only; split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
  have hbj : blkOf g.n ⟨g.n + j.val, hlt j⟩ = .Ka ∨ blkOf g.n ⟨g.n + j.val, hlt j⟩ = .Kb := by
    have := hlt2 j
    unfold blkOf; dsimp only; split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
  have hadj : blkAdj (blkOf g.n ⟨g.n + i.val, hlt i⟩) (blkOf g.n ⟨g.n + j.val, hlt j⟩) = true := by
    rcases hbi with h1 | h1 <;> rcases hbj with h2 | h2 <;> simp [h1, h2, blkAdj]
  simp only [hadj, and_true, ne_eq, Fin.mk.injEq, add_right_inj, Fin.ext_iff]

lemma blkOf_eq_A_iff (n : ℕ) (u : Fin (halfSize n)) : blkOf n u = .A ↔ u.val < n := by
  unfold blkOf; split_ifs with h1 <;> simp [h1]

lemma halfAdj_of_not_both_A (g : FiniteGraph) {u v : Fin (halfSize g.n)}
    (h : blkOf g.n u ≠ .A ∨ blkOf g.n v ≠ .A) :
    (halfGraph g).Adj u v ↔ u ≠ v ∧ blkAdj (blkOf g.n u) (blkOf g.n v) = true := by
  show halfAdj g u v ↔ _
  unfold halfAdj
  by_cases hu : u.val < g.n <;> by_cases hv : v.val < g.n
  · exfalso
    rcases h with h | h
    · exact h ((blkOf_eq_A_iff g.n u).2 hu)
    · exact h ((blkOf_eq_A_iff g.n v).2 hv)
  · have hbu : blkOf g.n u = .A := (blkOf_eq_A_iff g.n u).2 hu
    have hne : u ≠ v := fun heq => hv (heq ▸ hu)
    simp [hu, hv, hbu, hne]
  · have hbv : blkOf g.n v = .A := (blkOf_eq_A_iff g.n v).2 hv
    have hne : u ≠ v := fun heq => hu (heq.symm ▸ hv)
    simp [hu, hv, hbv, hne]
  · simp [hu, hv]

lemma fullAdj_of_not_both_A (g : FiniteGraph) {x y : Fin (fullSize g.n)}
    (h : blkOf g.n (proj g.n x) ≠ .A ∨ blkOf g.n (proj g.n y) ≠ .A) :
    (fullGraph g).Adj x y ↔
      proj g.n x ≠ proj g.n y ∧
        (if side g.n x = side g.n y then
          blkAdj (blkOf g.n (proj g.n x)) (blkOf g.n (proj g.n y)) = true
        else
          blkAdj (blkOf g.n (proj g.n x)) (blkOf g.n (proj g.n y)) = false) := by
  show fullAdj g x y ↔ _
  unfold fullAdj
  by_cases hs : side g.n x = side g.n y
  · simp only [hs, ↓reduceIte, halfAdj_of_not_both_A g h]
  · simp only [hs, ↓reduceIte, halfAdj_of_not_both_A g h]
    constructor
    · rintro ⟨hne, hnot⟩
      refine ⟨hne, ?_⟩
      cases hb : blkAdj (blkOf g.n (proj g.n x)) (blkOf g.n (proj g.n y))
      · rfl
      · exfalso; exact hnot ⟨hne, hb⟩
    · rintro ⟨hne, hfalse⟩
      exact ⟨hne, fun ⟨_, ht⟩ => by rw [hfalse] at ht; cases ht⟩

def repPt (n : ℕ) (s : Bool) : Block → Fin (fullSize n)
  | .A  => liftV n s ⟨0, by unfold halfSize; omega⟩
  | .Ka => liftV n s ⟨n, by unfold halfSize; omega⟩
  | .Kb => liftV n s ⟨13 * n + 24, by unfold halfSize; omega⟩
  | .Za => liftV n s ⟨25 * n + 48, by unfold halfSize; omega⟩
  | .Zb => liftV n s ⟨29 * n + 56, by unfold halfSize; omega⟩

lemma side_repPt (n : ℕ) (s : Bool) (b : Block) : side n (repPt n s b) = s := by
  cases b <;> simp [repPt]

lemma blkOf_proj_repPt (n : ℕ) (s : Bool) (b : Block) (hb : b ≠ .A) :
    blkOf n (proj n (repPt n s b)) = b := by
  cases b
  · contradiction
  · simp only [repPt, proj_liftV, blkOf]; split_ifs <;> first | rfl | omega
  · simp only [repPt, proj_liftV, blkOf]; split_ifs <;> first | rfl | omega
  · simp only [repPt, proj_liftV, blkOf]; split_ifs <;> first | rfl | omega
  · simp only [repPt, proj_liftV, blkOf]; split_ifs <;> first | rfl | omega

lemma fullAdj_pure (g : FiniteGraph) {x y : Fin (fullSize g.n)}
    (hx : blkOf g.n (proj g.n x) ≠ .A ∨ blkOf g.n (proj g.n y) ≠ .A)
    (hblk : blkOf g.n (proj g.n x) ≠ blkOf g.n (proj g.n y))
    (hadj : (if side g.n x = side g.n y then
      blkAdj (blkOf g.n (proj g.n x)) (blkOf g.n (proj g.n y))
      else !(blkAdj (blkOf g.n (proj g.n x)) (blkOf g.n (proj g.n y)))) = true) :
    (fullGraph g).Adj x y := by
  rw [fullAdj_of_not_both_A g hx]
  refine ⟨fun hp => hblk (congrArg (blkOf g.n) hp), ?_⟩
  by_cases hs : side g.n x = side g.n y
  · simp only [hs, ↓reduceIte] at hadj ⊢; exact hadj
  · simp only [hs, ↓reduceIte, Bool.not_eq_true'] at hadj ⊢; exact hadj

lemma fullAdj_same_pure (g : FiniteGraph) {x y : Fin (fullSize g.n)}
    (hxy : x ≠ y) (hs : side g.n x = side g.n y)
    (hbx : blkOf g.n (proj g.n x) ≠ .A)
    (hb : blkOf g.n (proj g.n x) = blkOf g.n (proj g.n y)) :
    (fullGraph g).Adj x y := by
  rw [fullAdj_of_not_both_A g (Or.inl hbx)]
  refine ⟨fun hp => hxy (by rw [← liftV_side_proj g.n x, ← liftV_side_proj g.n y, hs, hp]), ?_⟩
  simp only [hs, ↓reduceIte, ← hb]
  cases h : blkOf g.n (proj g.n x)
  · exact absurd h hbx
  · rfl
  · rfl
  · rfl
  · rfl

def pairAdj (p q : Bool × Block) : Bool :=
  if p.1 = q.1 then blkAdj p.2 q.2 else !(blkAdj p.2 q.2)

def stepOK (p q : Bool × Block) : Bool :=
  decide (p.2 ≠ q.2) && pairAdj p q

def pureBlks : List (Bool × Block) :=
  [(false, .Ka), (false, .Kb), (false, .Za), (false, .Zb),
   (true, .Ka), (true, .Kb), (true, .Za), (true, .Zb)]

def findMid (p q : Bool × Block) : List (Bool × Block) :=
  if stepOK p q then []
  else match pureBlks.find? (fun m => stepOK p m && stepOK m q) with
    | some m => [m]
    | none =>
      match pureBlks.findSome? (fun m1 =>
        if stepOK p m1 then
          (pureBlks.find? (fun m2 => stepOK m1 m2 && stepOK m2 q)).map (fun m2 => [m1, m2])
        else none) with
      | some ms => ms
      | none => []

def checkMid (p q : Bool × Block) : Bool :=
  match findMid p q with
  | [] => stepOK p q
  | [m] => decide (m.2 ≠ .A) && stepOK p m && stepOK m q
  | [m1, m2] => decide (m1.2 ≠ .A) && decide (m2.2 ≠ .A) && stepOK p m1 && stepOK m1 m2 && stepOK m2 q
  | _ => false

lemma checkMid_true (s1 s2 : Bool) (b1 b2 : Block) :
    checkMid (s1, b1) (s2, b2) = true := by
  cases s1 <;> cases s2 <;> cases b1 <;> cases b2 <;> rfl

lemma findMid_spec (p q : Bool × Block) :
    (∀ m ∈ findMid p q, m.2 ≠ .A) ∧
    match findMid p q with
    | [] => stepOK p q = true
    | [m] => stepOK p m = true ∧ stepOK m q = true
    | [m1, m2] => stepOK p m1 = true ∧ stepOK m1 m2 = true ∧ stepOK m2 q = true
    | _ => False := by
  have hc := checkMid_true p.1 q.1 p.2 q.2
  unfold checkMid at hc
  cases hm : findMid p q with
  | nil => rw [hm] at hc; exact ⟨by simp, hc⟩
  | cons m1 rest =>
    cases rest with
    | nil =>
      rw [hm] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨by intro m hm'; simp at hm'; subst hm'; exact hc.1.1, hc.1.2, hc.2⟩
    | cons m2 rest2 =>
      cases rest2 with
      | nil =>
        rw [hm] at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨?_, hc.1.1.2, hc.1.2, hc.2⟩
        intro m hm'; simp at hm'
        rcases hm' with rfl | rfl
        · exact hc.1.1.1.1
        · exact hc.1.1.1.2
      | cons _ _ => rw [hm] at hc; cases hc

lemma adj_of_stepOK (g : FiniteGraph) {x y : Fin (fullSize g.n)}
    (hx : blkOf g.n (proj g.n x) ≠ .A ∨ blkOf g.n (proj g.n y) ≠ .A)
    (h : stepOK (side g.n x, blkOf g.n (proj g.n x)) (side g.n y, blkOf g.n (proj g.n y)) = true) :
    (fullGraph g).Adj x y := by
  simp only [stepOK, pairAdj, Bool.and_eq_true, decide_eq_true_eq] at h
  exact fullAdj_pure g hx h.1 h.2

lemma gadget_diam (g : FiniteGraph) (x y : Fin (fullSize g.n)) :
    ∃ p : (fullGraph g).Walk x y, p.length ≤ 3 := by
  by_cases hxy : x = y
  · subst hxy; exact ⟨SimpleGraph.Walk.nil, by simp⟩
  set px := (side g.n x, blkOf g.n (proj g.n x))
  set py := (side g.n y, blkOf g.n (proj g.n y))
  have hspec := findMid_spec px py
  rcases hspec with ⟨hpure, hmatch⟩
  cases hm : findMid px py with
  | nil =>
    rw [hm] at hmatch
    have hne : px.2 ≠ py.2 := by
      simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at hmatch; exact hmatch.1
    have hnotA : px.2 ≠ .A ∨ py.2 ≠ .A := by
      by_cases h : px.2 = .A
      · exact Or.inr (fun h2 => hne (h.trans h2.symm))
      · exact Or.inl h
    exact ⟨SimpleGraph.Walk.cons (adj_of_stepOK g hnotA hmatch) SimpleGraph.Walk.nil, by simp⟩
  | cons m1 rest =>
    cases rest with
    | nil =>
      rw [hm] at hmatch hpure
      have hm1A : m1.2 ≠ .A := hpure m1 (by simp)
      let r1 := repPt g.n m1.1 m1.2
      have hr1 : (side g.n r1, blkOf g.n (proj g.n r1)) = m1 :=
        Prod.ext (side_repPt g.n m1.1 m1.2) (blkOf_proj_repPt g.n m1.1 m1.2 hm1A)
      have h1 : (fullGraph g).Adj x r1 :=
        adj_of_stepOK g (Or.inr (by rw [blkOf_proj_repPt g.n m1.1 m1.2 hm1A]; exact hm1A)) (by rw [hr1]; exact hmatch.1)
      have h2 : (fullGraph g).Adj r1 y :=
        adj_of_stepOK g (Or.inl (by rw [blkOf_proj_repPt g.n m1.1 m1.2 hm1A]; exact hm1A)) (by rw [hr1]; exact hmatch.2)
      exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil), by simp⟩
    | cons m2 rest2 =>
      cases rest2 with
      | nil =>
        rw [hm] at hmatch hpure
        have hm1A : m1.2 ≠ .A := hpure m1 (by simp)
        have hm2A : m2.2 ≠ .A := hpure m2 (by simp)
        let r1 := repPt g.n m1.1 m1.2
        let r2 := repPt g.n m2.1 m2.2
        have hr1 : (side g.n r1, blkOf g.n (proj g.n r1)) = m1 :=
          Prod.ext (side_repPt g.n m1.1 m1.2) (blkOf_proj_repPt g.n m1.1 m1.2 hm1A)
        have hr2 : (side g.n r2, blkOf g.n (proj g.n r2)) = m2 :=
          Prod.ext (side_repPt g.n m2.1 m2.2) (blkOf_proj_repPt g.n m2.1 m2.2 hm2A)
        have h1 : (fullGraph g).Adj x r1 :=
          adj_of_stepOK g (Or.inr (by rw [blkOf_proj_repPt g.n m1.1 m1.2 hm1A]; exact hm1A)) (by rw [hr1]; exact hmatch.1)
        have h2 : (fullGraph g).Adj r1 r2 :=
          adj_of_stepOK g (Or.inl (by rw [blkOf_proj_repPt g.n m1.1 m1.2 hm1A]; exact hm1A)) (by rw [hr1, hr2]; exact hmatch.2.1)
        have h3 : (fullGraph g).Adj r2 y :=
          adj_of_stepOK g (Or.inl (by rw [blkOf_proj_repPt g.n m2.1 m2.2 hm2A]; exact hm2A)) (by rw [hr2]; exact hmatch.2.2)
        exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil)), by simp⟩
      | cons _ _ =>
        rw [hm] at hmatch; exact False.elim hmatch

def pureSet (n : ℕ) (s : Bool) (b : Block) : Finset (Fin (fullSize n)) :=
  Finset.univ.filter fun x => side n x = s ∧ blkOf n (proj n x) = b

lemma card_pureSet_ge (n : ℕ) (s : Bool) (b : Block) (hb : b ≠ .A) :
    3 * n + 7 ≤ (pureSet n s b).card := by
  let start : ℕ := match b with
    | .A => 0 | .Ka => n | .Kb => 13 * n + 24 | .Za => 25 * n + 48 | .Zb => 29 * n + 56
  let f : Fin (3 * n + 7) → Fin (fullSize n) := fun i =>
    liftV n s ⟨start + i.val, by cases b <;> dsimp only [start] <;> unfold halfSize <;> omega⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have := congrArg (fun x => (proj n x).val) hij
    simp only [f, proj_liftV] at this
    ext; omega
  have hsub : Finset.univ.image f ⊆ pureSet n s b := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
    simp only [pureSet, Finset.mem_filter, Finset.mem_univ, true_and, f, side_liftV, proj_liftV]
    cases b
    · exact absurd rfl hb
    · unfold blkOf; dsimp only [start]; split_ifs <;> first | rfl | omega
    · unfold blkOf; dsimp only [start]; split_ifs <;> first | rfl | omega
    · unfold blkOf; dsimp only [start]; split_ifs <;> first | rfl | omega
    · unfold blkOf; dsimp only [start]; split_ifs <;> first | rfl | omega
  calc 3 * n + 7 = (Finset.univ : Finset (Fin (3 * n + 7))).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (pureSet n s b).card := Finset.card_le_card hsub

lemma exists_pure_not_mem (n : ℕ) (D : Finset (Fin (fullSize n))) (hD : D.card < 3 * n + 7)
    (s : Bool) (b : Block) (hb : b ≠ .A) :
    ∃ x : Fin (fullSize n), x ∉ D ∧ side n x = s ∧ blkOf n (proj n x) = b := by
  have hlt : D.card < (pureSet n s b).card := lt_of_lt_of_le hD (card_pureSet_ge n s b hb)
  obtain ⟨x, hx1, hx2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [pureSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
  exact ⟨x, hx2, hx1.1, hx1.2⟩

lemma gadget_conn (g : FiniteGraph) (D : Finset (Fin (fullSize g.n)))
    (hD : D.card < fullSize g.n / 32) :
    ((fullGraph g).induce {v | v ∉ D}).Connected := by
  have hD' : D.card < 3 * g.n + 7 := by
    have : fullSize g.n / 32 ≤ 2 * g.n + 3 := by unfold fullSize; omega
    omega
  have hne : Nonempty {v : Fin (fullSize g.n) | v ∉ D} := by
    obtain ⟨x, hx, _, _⟩ := exists_pure_not_mem g.n D hD' false .Ka (by decide)
    exact ⟨⟨x, hx⟩⟩
  refine @SimpleGraph.Connected.mk _ _ (fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_) hne
  by_cases hxy : x = y
  · subst hxy; exact SimpleGraph.Reachable.refl _
  set px := (side g.n x, blkOf g.n (proj g.n x))
  set py := (side g.n y, blkOf g.n (proj g.n y))
  have hspec := findMid_spec px py
  rcases hspec with ⟨hpure, hmatch⟩
  cases hm : findMid px py with
  | nil =>
    rw [hm] at hmatch
    have hne' : px.2 ≠ py.2 := by
      simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at hmatch; exact hmatch.1
    have hnotA : px.2 ≠ .A ∨ py.2 ≠ .A := by
      by_cases h : px.2 = .A
      · exact Or.inr (fun h2 => hne' (h.trans h2.symm))
      · exact Or.inl h
    exact SimpleGraph.Adj.reachable (adj_of_stepOK g hnotA hmatch)
  | cons m1 rest =>
    cases rest with
    | nil =>
      rw [hm] at hmatch hpure
      have hm1A : m1.2 ≠ .A := hpure m1 (by simp)
      obtain ⟨r1, hr1D, hr1s, hr1b⟩ := exists_pure_not_mem g.n D hD' m1.1 m1.2 hm1A
      have hr1 : (side g.n r1, blkOf g.n (proj g.n r1)) = m1 := Prod.ext hr1s hr1b
      have h1 : (fullGraph g).Adj x r1 :=
        adj_of_stepOK g (Or.inr (by rw [hr1b]; exact hm1A)) (by rw [hr1]; exact hmatch.1)
      have h2 : (fullGraph g).Adj r1 y :=
        adj_of_stepOK g (Or.inl (by rw [hr1b]; exact hm1A)) (by rw [hr1]; exact hmatch.2)
      exact (SimpleGraph.Adj.reachable (G := (fullGraph g).induce {v | v ∉ D})
        (u := ⟨x, hx⟩) (v := ⟨r1, hr1D⟩) h1).trans
        (SimpleGraph.Adj.reachable (G := (fullGraph g).induce {v | v ∉ D})
        (u := ⟨r1, hr1D⟩) (v := ⟨y, hy⟩) h2)
    | cons m2 rest2 =>
      cases rest2 with
      | nil =>
        rw [hm] at hmatch hpure
        have hm1A : m1.2 ≠ .A := hpure m1 (by simp)
        have hm2A : m2.2 ≠ .A := hpure m2 (by simp)
        obtain ⟨r1, hr1D, hr1s, hr1b⟩ := exists_pure_not_mem g.n D hD' m1.1 m1.2 hm1A
        obtain ⟨r2, hr2D, hr2s, hr2b⟩ := exists_pure_not_mem g.n D hD' m2.1 m2.2 hm2A
        have hr1 : (side g.n r1, blkOf g.n (proj g.n r1)) = m1 := Prod.ext hr1s hr1b
        have hr2 : (side g.n r2, blkOf g.n (proj g.n r2)) = m2 := Prod.ext hr2s hr2b
        have h1 : (fullGraph g).Adj x r1 :=
          adj_of_stepOK g (Or.inr (by rw [hr1b]; exact hm1A)) (by rw [hr1]; exact hmatch.1)
        have h2 : (fullGraph g).Adj r1 r2 :=
          adj_of_stepOK g (Or.inl (by rw [hr1b]; exact hm1A)) (by rw [hr1, hr2]; exact hmatch.2.1)
        have h3 : (fullGraph g).Adj r2 y :=
          adj_of_stepOK g (Or.inl (by rw [hr2b]; exact hm2A)) (by rw [hr2]; exact hmatch.2.2)
        exact ((SimpleGraph.Adj.reachable (G := (fullGraph g).induce {v | v ∉ D})
          (u := ⟨x, hx⟩) (v := ⟨r1, hr1D⟩) h1).trans
          (SimpleGraph.Adj.reachable (G := (fullGraph g).induce {v | v ∉ D})
          (u := ⟨r1, hr1D⟩) (v := ⟨r2, hr2D⟩) h2)).trans
          (SimpleGraph.Adj.reachable (G := (fullGraph g).induce {v | v ∉ D})
          (u := ⟨r2, hr2D⟩) (v := ⟨y, hy⟩) h3)
      | cons _ _ =>
        rw [hm] at hmatch; exact False.elim hmatch

/-! ## Section 2: Isomorphism preservation -/

def liftIsoHalf {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    halfGraph ⟨n, G⟩ ≃g halfGraph ⟨n, H⟩ where
  toFun u :=
    if hu : u.val < n then ⟨(e ⟨u.val, hu⟩).val, by have := (e ⟨u.val, hu⟩).isLt; dsimp only; unfold halfSize; omega⟩
    else u
  invFun u :=
    if hu : u.val < n then ⟨(e.symm ⟨u.val, hu⟩).val, by have := (e.symm ⟨u.val, hu⟩).isLt; dsimp only; unfold halfSize; omega⟩
    else u
  left_inv u := by
    by_cases hu : u.val < n
    · have h1 : (e ⟨u.val, hu⟩).val < n := (e ⟨u.val, hu⟩).isLt
      simp only [hu, ↓reduceDIte, h1]
      ext; simp
    · simp [hu]
  right_inv u := by
    by_cases hu : u.val < n
    · have h1 : (e.symm ⟨u.val, hu⟩).val < n := (e.symm ⟨u.val, hu⟩).isLt
      simp only [hu, ↓reduceDIte, h1]
      ext; simp
    · simp [hu]
  map_rel_iff' := by
    intro u v
    show halfAdj ⟨n, H⟩ (if hu : u.val < n then ⟨(e ⟨u.val, hu⟩).val, _⟩ else u)
      (if hv : v.val < n then ⟨(e ⟨v.val, hv⟩).val, _⟩ else v) ↔ halfAdj ⟨n, G⟩ u v
    unfold halfAdj
    dsimp only
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · have h1 : (e ⟨u.val, hu⟩).val < n := (e ⟨u.val, hu⟩).isLt
      have h2 : (e ⟨v.val, hv⟩).val < n := (e ⟨v.val, hv⟩).isLt
      simp only [hu, hv, ↓reduceDIte, h1, h2, Fin.eta, RelIso.map_rel_iff]
    · have h1 : (e ⟨u.val, hu⟩).val < n := (e ⟨u.val, hu⟩).isLt
      simp only [hu, hv, ↓reduceDIte, h1]
    · have h2 : (e ⟨v.val, hv⟩).val < n := (e ⟨v.val, hv⟩).isLt
      simp only [hu, hv, ↓reduceDIte, h2, ↓reduceIte]
    · simp only [hu, hv, ↓reduceDIte, ↓reduceIte]

def liftIsoFull {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    fullGraph ⟨n, G⟩ ≃g fullGraph ⟨n, H⟩ where
  toFun x := liftV n (side n x) (liftIsoHalf e (proj n x))
  invFun x := liftV n (side n x) ((liftIsoHalf e).symm (proj n x))
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by
    intro x y
    show fullAdj ⟨n, H⟩ (liftV n (side n x) (liftIsoHalf e (proj n x)))
      (liftV n (side n y) (liftIsoHalf e (proj n y))) ↔ fullAdj ⟨n, G⟩ x y
    unfold fullAdj
    dsimp only
    simp only [side_liftV, proj_liftV, RelIso.map_rel_iff, ne_eq, EmbeddingLike.apply_eq_iff_eq]

def swapIso (g : FiniteGraph) : fullGraph g ≃g fullGraph g where
  toFun x := liftV g.n (!(side g.n x)) (proj g.n x)
  invFun x := liftV g.n (!(side g.n x)) (proj g.n x)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by
    intro x y
    show fullAdj g (liftV g.n (!(side g.n x)) (proj g.n x))
      (liftV g.n (!(side g.n y)) (proj g.n y)) ↔ fullAdj g x y
    unfold fullAdj
    simp only [side_liftV, proj_liftV, Bool.not_inj_iff]

def TrueTwin {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  x = y ∨ (G.Adj x y ∧ ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z))

lemma trueTwin_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x y : V) :
    TrueTwin H (e x) (e y) ↔ TrueTwin G x y := by
  unfold TrueTwin
  constructor
  · rintro (heq | ⟨hadj, hall⟩)
    · exact Or.inl (e.injective heq)
    · refine Or.inr ⟨e.map_rel_iff.1 hadj, fun z hzx hzy => ?_⟩
      have h1 := hall (e z) (fun h => hzx (e.injective h)) (fun h => hzy (e.injective h))
      simpa only [RelIso.map_rel_iff] using h1
  · rintro (rfl | ⟨hadj, hall⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨e.map_rel_iff.2 hadj, fun z hzx hzy => ?_⟩
      have h1 := hall (e.symm z) (fun h => hzx (by simpa using congrArg e h))
        (fun h => hzy (by simpa using congrArg e h))
      rw [← e.map_rel_iff, ← e.map_rel_iff, e.apply_symm_apply] at h1
      exact h1

lemma trueTwin_of_same_pure (g : FiniteGraph) {x y : Fin (fullSize g.n)}
    (hs : side g.n x = side g.n y) (hbx : blkOf g.n (proj g.n x) ≠ .A)
    (hb : blkOf g.n (proj g.n x) = blkOf g.n (proj g.n y)) :
    TrueTwin (fullGraph g) x y := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  · refine Or.inr ⟨fullAdj_same_pure g hxy hs hbx hb, fun z hzx hzy => ?_⟩
    rw [fullAdj_of_not_both_A g (Or.inl hbx),
      fullAdj_of_not_both_A g (Or.inl (hb ▸ hbx)), hs, hb]
    by_cases hsz : side g.n y = side g.n z
    · simp only [hsz, ↓reduceIte]
      have h1 : proj g.n x ≠ proj g.n z := fun hp =>
        hzx (by rw [← liftV_side_proj g.n x, ← liftV_side_proj g.n z, hs, hsz, hp])
      have h2 : proj g.n y ≠ proj g.n z := fun hp =>
        hzy (by rw [← liftV_side_proj g.n y, ← liftV_side_proj g.n z, hsz, hp])
      simp [h1, h2]
    · simp only [hsz, ↓reduceIte]
      by_cases hbz : blkOf g.n (proj g.n y) = blkOf g.n (proj g.n z)
      · have htrue : blkAdj (blkOf g.n (proj g.n y)) (blkOf g.n (proj g.n z)) = true := by
          rw [← hbz]; cases h : blkOf g.n (proj g.n y) <;> first | exact absurd h (hb ▸ hbx) | rfl
        simp [htrue]
      · have h1 : proj g.n x ≠ proj g.n z := fun hp => hbz (by rw [← hb, hp])
        have h2 : proj g.n y ≠ proj g.n z := fun hp => hbz (congrArg (blkOf g.n) hp)
        simp [h1, h2]

lemma card_trueTwin_pure_gt (g : FiniteGraph) {x : Fin (fullSize g.n)}
    (hbx : blkOf g.n (proj g.n x) ≠ .A) :
    g.n < Nat.card {y : Fin (fullSize g.n) // TrueTwin (fullGraph g) x y} := by
  classical
  have hsub : pureSet g.n (side g.n x) (blkOf g.n (proj g.n x)) ⊆
      Finset.univ.filter (fun y => TrueTwin (fullGraph g) x y) := by
    intro y hy
    simp only [pureSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact trueTwin_of_same_pure g hy.1.symm hbx hy.2.symm
  have h1 := card_pureSet_ge g.n (side g.n x) (blkOf g.n (proj g.n x)) hbx
  have h2 := Finset.card_le_card hsub
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

lemma not_trueTwin_A_outside (g : FiniteGraph) {x y : Fin (fullSize g.n)}
    (hbx : blkOf g.n (proj g.n x) = .A)
    (hout : side g.n y ≠ side g.n x ∨ blkOf g.n (proj g.n y) ≠ .A) :
    ¬ TrueTwin (fullGraph g) x y := by
  rintro (rfl | ⟨_, hall⟩)
  · rcases hout with h | h
    · exact h rfl
    · exact h hbx
  · have hsz_cases : ∀ (s1 s2 : Bool) (by_ : Block), (s2 ≠ s1 ∨ by_ ≠ .A) →
        ∃ (sz : Bool) (bz : Block), bz ≠ .A ∧ bz ≠ by_ ∧
          pairAdj (s1, .A) (sz, bz) ≠ pairAdj (s2, by_) (sz, bz) := by
      intro s1 s2 by_ h
      cases s1 <;> cases s2 <;> cases by_
      · exfalso; rcases h with h | h <;> exact h rfl
      · exact ⟨false, .Zb, by decide, by decide, by decide⟩
      · exact ⟨false, .Za, by decide, by decide, by decide⟩
      · exact ⟨false, .Kb, by decide, by decide, by decide⟩
      · exact ⟨false, .Kb, by decide, by decide, by decide⟩
      · exact ⟨false, .Ka, by decide, by decide, by decide⟩
      · exact ⟨false, .Kb, by decide, by decide, by decide⟩
      · exact ⟨false, .Ka, by decide, by decide, by decide⟩
      · exact ⟨false, .Ka, by decide, by decide, by decide⟩
      · exact ⟨false, .Ka, by decide, by decide, by decide⟩
      · exact ⟨true, .Ka, by decide, by decide, by decide⟩
      · exact ⟨true, .Kb, by decide, by decide, by decide⟩
      · exact ⟨true, .Ka, by decide, by decide, by decide⟩
      · exact ⟨true, .Ka, by decide, by decide, by decide⟩
      · exact ⟨true, .Ka, by decide, by decide, by decide⟩
      · exfalso; rcases h with h | h <;> exact h rfl
      · exact ⟨true, .Zb, by decide, by decide, by decide⟩
      · exact ⟨true, .Za, by decide, by decide, by decide⟩
      · exact ⟨true, .Kb, by decide, by decide, by decide⟩
      · exact ⟨true, .Kb, by decide, by decide, by decide⟩
    obtain ⟨sz, bz, hbzA, hbzy, hdiff⟩ := hsz_cases (side g.n x) (side g.n y) (blkOf g.n (proj g.n y)) hout
    let z := repPt g.n sz bz
    have hsz : side g.n z = sz := side_repPt g.n sz bz
    have hbz : blkOf g.n (proj g.n z) = bz := blkOf_proj_repPt g.n sz bz hbzA
    have hzx : z ≠ x := fun h => hbzA (by rw [← hbz, h, hbx])
    have hzy : z ≠ y := fun h => hbzy (by rw [← hbz, h])
    have hpxz : proj g.n x ≠ proj g.n z := fun h => hbzA (by rw [← hbz, ← h, hbx])
    have hpyz : proj g.n y ≠ proj g.n z := fun h => hbzy (by rw [← hbz, ← h])
    have hxz : (fullGraph g).Adj x z ↔ pairAdj (side g.n x, .A) (sz, bz) = true := by
      rw [fullAdj_of_not_both_A g (Or.inr (by rw [hbz]; exact hbzA)), hbx, hsz, hbz]
      simp only [hpxz, ne_eq, not_false_eq_true, true_and, pairAdj]
      by_cases hs : side g.n x = sz <;> simp [hs]
    have hyz : (fullGraph g).Adj y z ↔ pairAdj (side g.n y, blkOf g.n (proj g.n y)) (sz, bz) = true := by
      rw [fullAdj_of_not_both_A g (Or.inr (by rw [hbz]; exact hbzA)), hsz, hbz]
      simp only [hpyz, ne_eq, not_false_eq_true, true_and, pairAdj]
      by_cases hs : side g.n y = sz <;> simp [hs]
    have heq := (hxz.symm.trans (hall z hzx hzy)).trans hyz
    exact hdiff (Bool.eq_iff_iff.2 heq)

lemma card_trueTwin_A_le (g : FiniteGraph) {x : Fin (fullSize g.n)}
    (hbx : blkOf g.n (proj g.n x) = .A) :
    Nat.card {y : Fin (fullSize g.n) // TrueTwin (fullGraph g) x y} ≤ g.n := by
  classical
  let f : Fin g.n → Fin (fullSize g.n) := fun i =>
    liftV g.n (side g.n x) ⟨i.val, by have := i.isLt; unfold halfSize; omega⟩
  have hsub : Finset.univ.filter (fun y => TrueTwin (fullGraph g) x y) ⊆ Finset.univ.image f := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hnot : ¬ (side g.n y ≠ side g.n x ∨ blkOf g.n (proj g.n y) ≠ .A) :=
      fun h => not_trueTwin_A_outside g hbx h hy
    push_neg at hnot
    have hlt : (proj g.n y).val < g.n := (blkOf_eq_A_iff g.n (proj g.n y)).1 hnot.2
    refine Finset.mem_image.2 ⟨⟨(proj g.n y).val, hlt⟩, Finset.mem_univ _, ?_⟩
    simp only [f, ← hnot.1, Fin.eta, liftV_side_proj]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (Finset.univ.filter (fun y => TrueTwin (fullGraph g) x y)).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin g.n)).card := Finset.card_image_le
    _ = g.n := by simp

lemma card_common_same_side (g : FiniteGraph) {x y : Fin (fullSize g.n)}
    (hbx : blkOf g.n (proj g.n x) = .A) (hby : blkOf g.n (proj g.n y) = .A)
    (hs : side g.n x = side g.n y) :
    2 * g.n < Nat.card {z : Fin (fullSize g.n) // (fullGraph g).Adj x z ∧ (fullGraph g).Adj y z} := by
  classical
  have hsub : pureSet g.n (side g.n x) .Ka ⊆
      Finset.univ.filter (fun z => (fullGraph g).Adj x z ∧ (fullGraph g).Adj y z) := by
    intro z hz
    simp only [pureSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    constructor
    · exact fullAdj_pure g (Or.inr (by rw [hz.2]; decide)) (by rw [hbx, hz.2]; decide)
        (by simp [hz.1, hbx, hz.2, blkAdj])
    · exact fullAdj_pure g (Or.inr (by rw [hz.2]; decide)) (by rw [hby, hz.2]; decide)
        (by simp [← hs, hz.1, hby, hz.2, blkAdj])
  have h1 := card_pureSet_ge g.n (side g.n x) .Ka (by decide)
  have h2 := Finset.card_le_card hsub
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

lemma card_common_diff_side (g : FiniteGraph) {x y : Fin (fullSize g.n)}
    (hbx : blkOf g.n (proj g.n x) = .A) (hby : blkOf g.n (proj g.n y) = .A)
    (hs : side g.n x ≠ side g.n y) :
    Nat.card {z : Fin (fullSize g.n) // (fullGraph g).Adj x z ∧ (fullGraph g).Adj y z} ≤ 2 * g.n := by
  classical
  let f : Bool × Fin g.n → Fin (fullSize g.n) := fun p =>
    liftV g.n p.1 ⟨p.2.val, by have := p.2.isLt; unfold halfSize; omega⟩
  have hsub : Finset.univ.filter (fun z => (fullGraph g).Adj x z ∧ (fullGraph g).Adj y z) ⊆
      Finset.univ.image f := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hbz : blkOf g.n (proj g.n z) = .A := by
      by_contra hne
      have h1 := (fullAdj_of_not_both_A g (Or.inr hne)).1 hz.1
      have h2 := (fullAdj_of_not_both_A g (Or.inr hne)).1 hz.2
      rw [hbx] at h1; rw [hby] at h2
      by_cases hs1 : side g.n x = side g.n z
      · have hs2 : side g.n y ≠ side g.n z := fun h => hs (hs1.trans h.symm)
        simp only [hs1, hs2, ↓reduceIte] at h1 h2
        rw [h1.2] at h2; cases h2.2
      · have hs2 : side g.n y = side g.n z := by
          cases h1' : side g.n x <;> cases h2' : side g.n y <;> cases h3' : side g.n z <;> simp_all
        simp only [hs1, hs2, ↓reduceIte] at h1 h2
        rw [h1.2] at h2; cases h2.2
    have hlt : (proj g.n z).val < g.n := (blkOf_eq_A_iff g.n (proj g.n z)).1 hbz
    refine Finset.mem_image.2 ⟨(side g.n z, ⟨(proj g.n z).val, hlt⟩), Finset.mem_univ _, ?_⟩
    simp only [f, Fin.eta, liftV_side_proj]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (Finset.univ.filter (fun z => (fullGraph g).Adj x z ∧ (fullGraph g).Adj y z)).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Bool × Fin g.n)).card := Finset.card_image_le
    _ = 2 * g.n := by simp

def embedA (n : ℕ) (i : Fin n) : Fin (fullSize n) :=
  liftV n false ⟨i.val, by have := i.isLt; unfold halfSize; omega⟩

lemma gadget_iso_iff (g h : FiniteGraph) :
    Nonempty ((fullGraph g) ≃g (fullGraph h)) ↔ Nonempty (g.graph ≃g h.graph) := by
  constructor
  · rintro ⟨φ⟩
    rcases g with ⟨n, gG⟩
    rcases h with ⟨m, hG⟩
    have hcard : fullSize n = fullSize m := by
      have := Fintype.card_congr φ.toEquiv
      simpa only [Fintype.card_fin] using this
    have hnm : n = m := by unfold fullSize at hcard; omega
    subst hnm
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨⟨Equiv.refl _, fun {a} => Fin.elim0 a⟩⟩
    have hblk (x : Fin (fullSize n)) :
        blkOf n (proj n (φ x)) = .A ↔ blkOf n (proj n x) = .A := by
      have hcardEq : Nat.card {y : Fin (fullSize n) // TrueTwin (fullGraph ⟨n, gG⟩) x y} =
          Nat.card {y : Fin (fullSize n) // TrueTwin (fullGraph ⟨n, hG⟩) (φ x) y} :=
        Nat.card_congr
          { toFun := fun y => ⟨φ y.1, (trueTwin_iso φ x y.1).2 y.2⟩
            invFun := fun y => ⟨φ.symm y.1,
              (trueTwin_iso φ x (φ.symm y.1)).1 (by simpa only [RelIso.apply_symm_apply] using y.2)⟩
            left_inv := fun y => by ext1; simp
            right_inv := fun y => by ext1; simp }
      constructor
      · intro hφ
        by_contra hx
        have hgt := card_trueTwin_pure_gt ⟨n, gG⟩ hx
        have hle := card_trueTwin_A_le ⟨n, hG⟩ hφ
        dsimp only at hgt hle
        rw [hcardEq] at hgt
        omega
      · intro hx
        by_contra hφ
        have hgt := card_trueTwin_pure_gt ⟨n, hG⟩ hφ
        have hle := card_trueTwin_A_le ⟨n, gG⟩ hx
        dsimp only at hgt hle
        rw [← hcardEq] at hgt
        omega
    let u0 : Fin (fullSize n) := embedA n ⟨0, hn⟩
    let ψ : fullGraph ⟨n, gG⟩ ≃g fullGraph ⟨n, hG⟩ :=
      if side n (φ u0) then φ.trans (swapIso ⟨n, hG⟩) else φ
    have hψ_blk (x : Fin (fullSize n)) :
        blkOf n (proj n (ψ x)) = .A ↔ blkOf n (proj n x) = .A := by
      dsimp only [ψ]
      split_ifs
      · change blkOf n (proj n (liftV n (!(side n (φ x))) (proj n (φ x)))) = .A ↔ _
        rw [proj_liftV]; exact hblk x
      · exact hblk x
    have hψ_u0 : side n (ψ u0) = false := by
      dsimp only [ψ]
      split_ifs with hs
      · change side n (liftV n (!(side n (φ u0))) (proj n (φ u0))) = false
        rw [side_liftV, hs]; rfl
      · cases h1 : side n (φ u0)
        · rfl
        · exact absurd h1 hs
    have hψ_side (i : Fin n) :
        side n (ψ (embedA n i)) = false ∧ (proj n (ψ (embedA n i))).val < n := by
      set x := embedA n i
      have hxA : blkOf n (proj n x) = .A := (blkOf_eq_A_iff n _).2 (by simp [x, embedA, i.isLt])
      have hu0A : blkOf n (proj n u0) = .A := (blkOf_eq_A_iff n _).2 (by simp [u0, embedA, hn])
      have hψxA : blkOf n (proj n (ψ x)) = .A := (hψ_blk x).2 hxA
      have hψu0A : blkOf n (proj n (ψ u0)) = .A := (hψ_blk u0).2 hu0A
      have hlt : (proj n (ψ x)).val < n := (blkOf_eq_A_iff n _).1 hψxA
      refine ⟨?_, hlt⟩
      have hcmEq :
          Nat.card {z : Fin (fullSize n) // (fullGraph ⟨n, gG⟩).Adj u0 z ∧ (fullGraph ⟨n, gG⟩).Adj x z} =
          Nat.card {z : Fin (fullSize n) // (fullGraph ⟨n, hG⟩).Adj (ψ u0) z ∧ (fullGraph ⟨n, hG⟩).Adj (ψ x) z} :=
        Nat.card_congr
          { toFun := fun z => ⟨ψ z.1, ψ.map_rel_iff.2 z.2.1, ψ.map_rel_iff.2 z.2.2⟩
            invFun := fun z => ⟨ψ.symm z.1,
              by simpa using (ψ.map_rel_iff (a := u0) (b := ψ.symm z.1)).1 (by simpa using z.2.1),
              by simpa using (ψ.map_rel_iff (a := x) (b := ψ.symm z.1)).1 (by simpa using z.2.2)⟩
            left_inv := fun z => by ext1; simp
            right_inv := fun z => by ext1; simp }
      have hgt := card_common_same_side ⟨n, gG⟩ hu0A hxA (by simp [u0, x, embedA])
      by_contra hne
      have hne' : side n (ψ u0) ≠ side n (ψ x) := by rw [hψ_u0]; exact Ne.symm hne
      have hle := card_common_diff_side ⟨n, hG⟩ hψu0A hψxA hne'
      dsimp only at hgt hle
      rw [hcmEq] at hgt
      omega
    let fFun : Fin n → Fin n := fun i => ⟨(proj n (ψ (embedA n i))).val, (hψ_side i).2⟩
    have hfInj : Function.Injective fFun := by
      intro i j hij
      have hval : proj n (ψ (embedA n i)) = proj n (ψ (embedA n j)) :=
        Fin.ext (show (proj n (ψ (embedA n i))).val = (proj n (ψ (embedA n j))).val from
          congrArg (Fin.val : Fin n → ℕ) hij)
      have hfull : ψ (embedA n i) = ψ (embedA n j) := by
        rw [← liftV_side_proj n (ψ (embedA n i)), ← liftV_side_proj n (ψ (embedA n j)),
          (hψ_side i).1, (hψ_side j).1, hval]
      have harg := ψ.injective hfull
      have := congrArg (fun x => (proj n x).val) harg
      simp only [embedA, proj_liftV] at this
      exact Fin.ext this
    let e : Fin n ≃ Fin n := Equiv.ofBijective fFun ((Finite.injective_iff_bijective).1 hfInj)
    refine ⟨⟨e, ?_⟩⟩
    intro i j
    have h1 := ψ.map_rel_iff (a := embedA n i) (b := embedA n j)
    have hLHS : (fullGraph ⟨n, gG⟩).Adj (embedA n i) (embedA n j) ↔ gG.Adj i j := by
      show fullAdj ⟨n, gG⟩ (embedA n i) (embedA n j) ↔ gG.Adj i j
      unfold fullAdj; dsimp only; simp only [embedA, side_liftV, proj_liftV, ↓reduceIte]
      show halfAdj ⟨n, gG⟩ _ _ ↔ gG.Adj i j
      unfold halfAdj; dsimp only; simp only [i.isLt, j.isLt, ↓reduceDIte, Fin.eta]
    have hRHS : (fullGraph ⟨n, hG⟩).Adj (ψ (embedA n i)) (ψ (embedA n j)) ↔ hG.Adj (e i) (e j) := by
      show fullAdj ⟨n, hG⟩ _ _ ↔ hG.Adj (e i) (e j)
      unfold fullAdj; dsimp only
      rw [(hψ_side i).1, (hψ_side j).1, if_pos rfl]
      show halfAdj ⟨n, hG⟩ _ _ ↔ hG.Adj (e i) (e j)
      unfold halfAdj; dsimp only
      simp only [(hψ_side i).2, (hψ_side j).2, ↓reduceDIte]
      rfl
    exact hRHS.symm.trans (h1.trans hLHS)
  · rintro ⟨e⟩
    rcases g with ⟨n, gG⟩
    rcases h with ⟨m, hG⟩
    have hnm : n = m := by
      have := Fintype.card_congr e.toEquiv
      simpa only [Fintype.card_fin] using this
    subst hnm
    exact ⟨liftIsoFull e⟩

lemma gadget_iso (g h : FiniteGraph) :
    isIsomorphic (gadget g, gadget h) = isIsomorphic (g, h) := by
  classical
  unfold isIsomorphic
  exact decide_eq_decide.2 (gadget_iso_iff g h)

/-! ## Section 3a: Row-major matrix layout matching the TM segment interpreter -/

inductive Seg
  | lin (a b : ℕ) (bit : Bool)
  | diag
  | matRaw
  | matNeg
  deriving DecidableEq

abbrev blkCount (b : Fin 10) : ℕ × ℕ :=
  match b.val with
  | 0 => (1, 0)
  | 1 => (12, 24)
  | 2 => (12, 24)
  | 3 => (4, 8)
  | 4 => (3, 7)
  | 5 => (1, 0)
  | 6 => (12, 24)
  | 7 => (12, 24)
  | 8 => (4, 8)
  | _ => (3, 7)

def blkSegs (b : Fin 10) : List Seg :=
  match b.val with
  | 0 => [.matRaw, .lin 28 56 true, .lin 3 7 false, .matNeg, .lin 28 56 false, .lin 3 7 true]
  | 1 => [.lin 1 0 true, .diag, .lin 19 39 true, .lin 32 63 false]
  | 2 => [.lin 13 24 true, .diag, .lin 32 63 false, .lin 7 15 true]
  | 3 => [.lin 13 24 true, .lin 12 24 false, .diag, .lin 16 31 false, .lin 12 24 true, .lin 4 8 false, .lin 3 7 true]
  | 4 => [.lin 1 0 false, .lin 12 24 true, .lin 16 32 false, .diag, .lin 1 0 true, .lin 12 24 false, .lin 16 32 true, .lin 3 7 false]
  | 5 => [.matNeg, .lin 28 56 false, .lin 3 7 true, .matRaw, .lin 28 56 true, .lin 3 7 false]
  | 6 => [.lin 32 63 false, .lin 1 0 true, .diag, .lin 19 39 true]
  | 7 => [.lin 25 48 false, .lin 7 15 true, .lin 13 24 true, .diag, .lin 7 15 false]
  | 8 => [.lin 13 24 false, .lin 12 24 true, .lin 4 8 false, .lin 3 7 true, .lin 13 24 true, .lin 12 24 false, .diag, .lin 3 7 false]
  | _ => [.lin 1 0 true, .lin 12 24 false, .lin 16 32 true, .lin 3 7 false, .lin 1 0 false, .lin 12 24 true, .lin 16 32 false, .diag]

def evalSeg (n : ℕ) (i aft : ℕ) (row : List Bool) : Seg → List Bool
  | .lin a b bit => List.replicate (a * n + b) bit
  | .diag => List.replicate i true ++ [false] ++ List.replicate aft true
  | .matRaw => row
  | .matNeg => (row.take i).map (!·) ++ [false] ++ (row.drop (i + 1)).map (!·)

def evalSegs (n i aft : ℕ) (row : List Bool) (segs : List Seg) : List Bool :=
  segs.flatMap (evalSeg n i aft row)

def rowBits (n : ℕ) (A : Fin n → Fin n → Bool) (i : ℕ) : List Bool :=
  if hi : i < n then (List.finRange n).map (A ⟨i, hi⟩) else []

def blkMat (n : ℕ) (A : Fin n → Fin n → Bool) (b : Fin 10) : List Bool :=
  let len := (blkCount b).1 * n + (blkCount b).2
  (List.finRange len).flatMap fun i =>
    let row := if b.val = 0 ∨ b.val = 5 then rowBits n A i.val else []
    evalSegs n i.val (len - 1 - i.val) row (blkSegs b)

def gadgetMat (n : ℕ) (A : Fin n → Fin n → Bool) : List Bool :=
  (List.finRange 10).flatMap (blkMat n A)

lemma flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

lemma finRange_split_map {α : Type*} (a b : ℕ) (f : Fin (a + b) → α) :
    (List.finRange (a + b)).map f =
      (List.finRange a).map (fun i => f ⟨i.val, by omega⟩) ++
      (List.finRange b).map (fun j => f ⟨a + j.val, by omega⟩) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_append, List.length_map,
      List.length_finRange]
    split_ifs with h
    · rfl
    · congr 1; ext; simp only [Fin.val_cast]; omega

lemma finRange_split_flatMap {α : Type*} (a b : ℕ) (f : Fin (a + b) → List α) :
    (List.finRange (a + b)).flatMap f =
      (List.finRange a).flatMap (fun i => f ⟨i.val, by omega⟩) ++
      (List.finRange b).flatMap (fun j => f ⟨a + j.val, by omega⟩) := by
  rw [flatMap_eq_flatten_map, finRange_split_map, List.flatten_append,
    ← flatMap_eq_flatten_map, ← flatMap_eq_flatten_map]

lemma finRange_map_ne (len : ℕ) (i : Fin len) :
    (List.finRange len).map (fun j => decide (i ≠ j)) =
      List.replicate i.val true ++ [false] ++ List.replicate (len - 1 - i.val) true := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    have hj : j < len := by simpa using hj1
    simp only [List.getElem_map, List.getElem_finRange, List.append_assoc, List.getElem_append,
      List.length_replicate, List.length_cons, List.length_nil, Fin.cast_eq_self]
    by_cases h1 : j < i.val
    · simp only [h1, ↓reduceDIte, List.getElem_replicate]
      have : i ≠ ⟨j, hj⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [this]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j - i.val < 0 + 1
      · simp only [h2, ↓reduceDIte]
        have hji : j = i.val := by omega
        have : i = ⟨j, hj⟩ := Fin.ext hji.symm
        simp [this]
      · simp only [h2, ↓reduceDIte, List.getElem_replicate]
        have : i ≠ ⟨j, hj⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [this]

lemma finRange_map_negDiag (n : ℕ) (A : Fin n → Fin n → Bool) (i : Fin n) :
    (List.finRange n).map (fun j => decide (i ≠ j) && !(A i j)) =
      (((List.finRange n).map (A i)).take i.val).map (!·) ++ [false] ++
      (((List.finRange n).map (A i)).drop (i.val + 1)).map (!·) := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    have hj : j < n := by simpa using hj1
    simp only [List.getElem_map, List.getElem_finRange, List.append_assoc, List.getElem_append,
      List.length_map, List.length_take, List.length_finRange, Nat.min_eq_left (Nat.le_of_lt i.isLt),
      List.length_cons, List.length_nil, Fin.cast_eq_self]
    by_cases h1 : j < i.val
    · simp only [h1, ↓reduceDIte, List.getElem_map, List.getElem_take, List.getElem_finRange, Fin.cast_eq_self]
      have : i ≠ ⟨j, hj⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [this]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j - i.val < 0 + 1
      · simp only [h2, ↓reduceDIte]
        have hji : j = i.val := by omega
        have : i = ⟨j, hj⟩ := Fin.ext hji.symm
        simp [this]
      · simp only [h2, ↓reduceDIte, List.getElem_map, List.getElem_drop, List.getElem_finRange, Fin.cast_eq_self]
        have hidx : i.val + 1 + (j - i.val - (0 + 1)) = j := by omega
        have : i ≠ ⟨j, hj⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [this, hidx]

lemma finRange_full_map {α : Type*} (n : ℕ) (f : Fin (fullSize n) → α) :
    (List.finRange (fullSize n)).map f =
      (List.finRange (halfSize n)).map (fun u => f (liftV n false u)) ++
      (List.finRange (halfSize n)).map (fun u => f (liftV n true u)) := by
  have hsz : fullSize n = halfSize n + halfSize n := by unfold fullSize halfSize; omega
  rw [show List.finRange (fullSize n) = (List.finRange (halfSize n + halfSize n)).map (Fin.cast hsz.symm) by
    apply List.ext_getElem <;> simp [hsz]]
  rw [List.map_map, finRange_split_map]
  congr 1
  · apply List.map_congr_left; intro u _; exact congrArg f (Fin.ext (by dsimp [liftV]; omega))

lemma finRange_half_map {α : Type*} (n : ℕ) (f : Fin (halfSize n) → α) :
    (List.finRange (halfSize n)).map f =
      (List.finRange n).map (fun i => f ⟨i.val, by unfold halfSize; omega⟩) ++
      (List.finRange (12 * n + 24)).map (fun i => f ⟨n + i.val, by unfold halfSize; omega⟩) ++
      (List.finRange (12 * n + 24)).map (fun i => f ⟨13 * n + 24 + i.val, by unfold halfSize; omega⟩) ++
      (List.finRange (4 * n + 8)).map (fun i => f ⟨25 * n + 48 + i.val, by unfold halfSize; omega⟩) ++
      (List.finRange (3 * n + 7)).map (fun i => f ⟨29 * n + 56 + i.val, by unfold halfSize; omega⟩) := by
  apply List.ext_getElem
  · simp [halfSize]; omega
  · intro i hi1 hi2
    have hi : i < halfSize n := by simpa using hi1
    simp only [List.getElem_map, List.getElem_finRange, List.append_assoc, List.getElem_append,
      List.length_map, List.length_finRange]
    by_cases h1 : i < n
    · simp only [h1, ↓reduceDIte]; exact congrArg f (Fin.ext (by simp))
    · by_cases h2 : i - n < 12 * n + 24
      · simp only [h1, h2, ↓reduceDIte]; exact congrArg f (Fin.ext (by simp; omega))
      · by_cases h3 : i - n - (12 * n + 24) < 12 * n + 24
        · simp only [h1, h2, h3, ↓reduceDIte]; exact congrArg f (Fin.ext (by simp; omega))
        · by_cases h4 : i - n - (12 * n + 24) - (12 * n + 24) < 4 * n + 8
          · simp only [h1, h2, h3, h4, ↓reduceDIte]; exact congrArg f (Fin.ext (by simp; omega))
          · simp only [h1, h2, h3, h4, ↓reduceDIte]; exact congrArg f (Fin.ext (by simp; omega))

lemma finRange_full_flatMap {α : Type*} (n : ℕ) (f : Fin (fullSize n) → List α) :
    (List.finRange (fullSize n)).flatMap f =
      (List.finRange (halfSize n)).flatMap (fun u => f (liftV n false u)) ++
      (List.finRange (halfSize n)).flatMap (fun u => f (liftV n true u)) := by
  rw [flatMap_eq_flatten_map, finRange_full_map, List.flatten_append,
    ← flatMap_eq_flatten_map, ← flatMap_eq_flatten_map]

lemma finRange_half_flatMap {α : Type*} (n : ℕ) (f : Fin (halfSize n) → List α) :
    (List.finRange (halfSize n)).flatMap f =
      (List.finRange n).flatMap (fun i => f ⟨i.val, by unfold halfSize; omega⟩) ++
      (List.finRange (12 * n + 24)).flatMap (fun i => f ⟨n + i.val, by unfold halfSize; omega⟩) ++
      (List.finRange (12 * n + 24)).flatMap (fun i => f ⟨13 * n + 24 + i.val, by unfold halfSize; omega⟩) ++
      (List.finRange (4 * n + 8)).flatMap (fun i => f ⟨25 * n + 48 + i.val, by unfold halfSize; omega⟩) ++
      (List.finRange (3 * n + 7)).flatMap (fun i => f ⟨29 * n + 56 + i.val, by unfold halfSize; omega⟩) := by
  simp only [flatMap_eq_flatten_map, finRange_half_map, List.flatten_append]

lemma decide_fullAdj_same (g : FiniteGraph) (s : Bool) (u v : Fin (halfSize g.n)) :
    @decide ((fullGraph g).Adj (liftV g.n s u) (liftV g.n s v)) (Classical.propDecidable _) =
    @decide ((halfGraph g).Adj u v) (Classical.propDecidable _) := by
  apply decide_eq_decide.2
  show fullAdj g (liftV g.n s u) (liftV g.n s v) ↔ (halfGraph g).Adj u v
  unfold fullAdj; simp

lemma decide_fullAdj_opp (g : FiniteGraph) (s : Bool) (u v : Fin (halfSize g.n)) :
    @decide ((fullGraph g).Adj (liftV g.n s u) (liftV g.n (!s) v)) (Classical.propDecidable _) =
    (decide (u ≠ v) && !(@decide ((halfGraph g).Adj u v) (Classical.propDecidable _))) := by
  have hne : s ≠ !s := by cases s <;> decide
  have hiff : (fullGraph g).Adj (liftV g.n s u) (liftV g.n (!s) v) ↔
      u ≠ v ∧ ¬ (halfGraph g).Adj u v := by
    show fullAdj g (liftV g.n s u) (liftV g.n (!s) v) ↔ _
    unfold fullAdj; simp [hne]
  by_cases h1 : u ≠ v <;> by_cases h2 : (halfGraph g).Adj u v <;> simp [hiff, h1, h2]

lemma map_halfAdj_A (g : FiniteGraph) (i : Fin g.n) :
    (List.finRange (halfSize g.n)).map (fun v =>
      @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)) =
    (List.finRange g.n).map (fun j => @decide (g.graph.Adj i j) (Classical.propDecidable _)) ++
    List.replicate (28 * g.n + 56) true ++ List.replicate (3 * g.n + 7) false := by
  classical
  rw [finRange_half_map]
  have h0 : (List.finRange g.n).map (fun j =>
      @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _)) =
      (List.finRange g.n).map (fun j => @decide (g.graph.Adj i j) (Classical.propDecidable _)) := by
    apply List.map_congr_left; intro j _
    apply decide_eq_decide.2
    show halfAdj g _ _ ↔ g.graph.Adj i j
    unfold halfAdj; simp [i.isLt, j.isLt]
  have hKa : ∀ j : Fin (12 * g.n + 24),
      @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨g.n + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = true := by
    intro j; rw [decide_eq_true_iff]; show halfAdj g _ _; unfold halfAdj
    have hlt : ¬ (g.n + j.val < g.n) := by omega
    simp only [i.isLt, hlt, ↓reduceDIte]
    have : blkOf g.n ⟨g.n + j.val, by unfold halfSize; omega⟩ = .Ka := by
      unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
    rw [this]; rfl
  have hKb : ∀ j : Fin (12 * g.n + 24),
      @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨13 * g.n + 24 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = true := by
    intro j; rw [decide_eq_true_iff]; show halfAdj g _ _; unfold halfAdj
    have hlt : ¬ (13 * g.n + 24 + j.val < g.n) := by omega
    simp only [i.isLt, hlt, ↓reduceDIte]
    have : blkOf g.n ⟨13 * g.n + 24 + j.val, by unfold halfSize; omega⟩ = .Kb := by
      unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
    rw [this]; rfl
  have hZa : ∀ j : Fin (4 * g.n + 8),
      @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨25 * g.n + 48 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = true := by
    intro j; rw [decide_eq_true_iff]; show halfAdj g _ _; unfold halfAdj
    have hlt : ¬ (25 * g.n + 48 + j.val < g.n) := by omega
    simp only [i.isLt, hlt, ↓reduceDIte]
    have : blkOf g.n ⟨25 * g.n + 48 + j.val, by unfold halfSize; omega⟩ = .Za := by
      unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
    rw [this]; rfl
  have hZb : ∀ j : Fin (3 * g.n + 7),
      @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨29 * g.n + 56 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = false := by
    intro j; rw [decide_eq_false_iff_not]; show ¬ halfAdj g _ _; unfold halfAdj
    have hlt : ¬ (29 * g.n + 56 + j.val < g.n) := by omega
    simp only [i.isLt, hlt, ↓reduceDIte]
    have : blkOf g.n ⟨29 * g.n + 56 + j.val, by unfold halfSize; omega⟩ = .Zb := by
      unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
    rw [this]; decide
  rw [h0, List.map_congr_left (fun j _ => hKa j), List.map_congr_left (fun j _ => hKb j),
    List.map_congr_left (fun j _ => hZa j), List.map_congr_left (fun j _ => hZb j)]
  simp only [List.map_const', List.length_finRange, List.append_assoc, List.replicate_append_replicate]
  congr 2; congr 1; omega

lemma map_halfAdj_opp_A (g : FiniteGraph) (i : Fin g.n) :
    (List.finRange (halfSize g.n)).map (fun v =>
      decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
      !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) =
    (List.finRange g.n).map (fun j => decide (i ≠ j) && !(@decide (g.graph.Adj i j) (Classical.propDecidable _))) ++
    List.replicate (28 * g.n + 56) false ++ List.replicate (3 * g.n + 7) true := by
  classical
  have h1 : ∀ l : List (Fin (halfSize g.n)),
      l.map (fun v => decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) =
      l.map (fun v => decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) := fun _ => rfl
  rw [finRange_half_map]
  have h0 : (List.finRange g.n).map (fun j =>
      decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ ⟨j.val, by unfold halfSize; omega⟩) &&
      !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _))) =
      (List.finRange g.n).map (fun j => decide (i ≠ j) && !(@decide (g.graph.Adj i j) (Classical.propDecidable _))) := by
    apply List.map_congr_left; intro j _
    have hne : decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ ⟨j.val, by unfold halfSize; omega⟩) =
        decide (i ≠ j) := by apply decide_eq_decide.2; simp [Fin.ext_iff]
    have hadj : @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = @decide (g.graph.Adj i j) (Classical.propDecidable _) := by
      apply decide_eq_decide.2; show halfAdj g _ _ ↔ g.graph.Adj i j
      unfold halfAdj; simp [i.isLt, j.isLt]
    rw [hne, hadj]
  have hPure (v : Fin (halfSize g.n)) (hv : ¬ v.val < g.n) :
      decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
      !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)) =
      !(blkAdj .A (blkOf g.n v)) := by
    have hne : (⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hadj : @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _) =
        blkAdj .A (blkOf g.n v) := by
      apply Bool.eq_iff_iff.2; rw [decide_eq_true_iff]
      show halfAdj g _ _ ↔ _; unfold halfAdj; simp [i.isLt, hv]
    simp [hne, hadj]
  have hKa : ∀ j : Fin (12 * g.n + 24),
      (decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ ⟨g.n + j.val, by unfold halfSize; omega⟩) &&
      !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨g.n + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _))) = false := fun j => by
    have h1 : @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨g.n + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = true := by
      rw [decide_eq_true_iff]; show halfAdj g _ _; unfold halfAdj
      have hlt : ¬ (g.n + j.val < g.n) := by omega
      simp only [i.isLt, hlt, ↓reduceDIte]
      have : blkOf g.n ⟨g.n + j.val, by unfold halfSize; omega⟩ = .Ka := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [this]; rfl
    rw [h1]; simp only [Bool.not_true, Bool.and_false]
  have hKb : ∀ j : Fin (12 * g.n + 24),
      (decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ ⟨13 * g.n + 24 + j.val, by unfold halfSize; omega⟩) &&
      !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨13 * g.n + 24 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _))) = false := fun j => by
    have h1 : @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨13 * g.n + 24 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = true := by
      rw [decide_eq_true_iff]; show halfAdj g _ _; unfold halfAdj
      have hlt : ¬ (13 * g.n + 24 + j.val < g.n) := by omega
      simp only [i.isLt, hlt, ↓reduceDIte]
      have : blkOf g.n ⟨13 * g.n + 24 + j.val, by unfold halfSize; omega⟩ = .Kb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [this]; rfl
    rw [h1]; simp only [Bool.not_true, Bool.and_false]
  have hZa : ∀ j : Fin (4 * g.n + 8),
      (decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ ⟨25 * g.n + 48 + j.val, by unfold halfSize; omega⟩) &&
      !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨25 * g.n + 48 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _))) = false := fun j => by
    have h1 : @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨25 * g.n + 48 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = true := by
      rw [decide_eq_true_iff]; show halfAdj g _ _; unfold halfAdj
      have hlt : ¬ (25 * g.n + 48 + j.val < g.n) := by omega
      simp only [i.isLt, hlt, ↓reduceDIte]
      have : blkOf g.n ⟨25 * g.n + 48 + j.val, by unfold halfSize; omega⟩ = .Za := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [this]; rfl
    rw [h1]; simp only [Bool.not_true, Bool.and_false]
  have hZb : ∀ j : Fin (3 * g.n + 7),
      (decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ ⟨29 * g.n + 56 + j.val, by unfold halfSize; omega⟩) &&
      !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨29 * g.n + 56 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _))) = true := fun j => by
    have hne : (⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ ⟨29 * g.n + 56 + j.val, by unfold halfSize; omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h1 : @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ ⟨29 * g.n + 56 + j.val, by unfold halfSize; omega⟩)
        (Classical.propDecidable _) = false := by
      rw [decide_eq_false_iff_not]; show ¬ halfAdj g _ _; unfold halfAdj
      have hlt : ¬ (29 * g.n + 56 + j.val < g.n) := by omega
      simp only [i.isLt, hlt, ↓reduceDIte]
      have : blkOf g.n ⟨29 * g.n + 56 + j.val, by unfold halfSize; omega⟩ = .Zb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [this]; decide
    simp [hne, h1]
  rw [h0, List.map_congr_left (fun j _ => hKa j), List.map_congr_left (fun j _ => hKb j),
    List.map_congr_left (fun j _ => hZa j), List.map_congr_left (fun j _ => hZb j)]
  simp only [List.map_const', List.length_finRange, List.append_assoc, List.replicate_append_replicate]
  congr 2; congr 1; omega

lemma decide_halfAdj_pure (g : FiniteGraph) {u v : Fin (halfSize g.n)}
    (hu : blkOf g.n u ≠ .A) :
    @decide ((halfGraph g).Adj u v) (Classical.propDecidable _) =
      (decide (u ≠ v) && blkAdj (blkOf g.n u) (blkOf g.n v)) := by
  classical
  apply Bool.eq_iff_iff.2
  rw [decide_eq_true_iff, Bool.and_eq_true, decide_eq_true_eq]
  exact halfAdj_of_not_both_A g (Or.inl hu)

lemma decide_opp_pure (g : FiniteGraph) {u v : Fin (halfSize g.n)}
    (hu : blkOf g.n u ≠ .A) :
    (decide (u ≠ v) && !(@decide ((halfGraph g).Adj u v) (Classical.propDecidable _))) =
      !(blkAdj (blkOf g.n u) (blkOf g.n v)) := by
  classical
  rw [decide_halfAdj_pure g hu]
  by_cases huv : u = v
  · subst huv
    have htrue : blkAdj (blkOf g.n u) (blkOf g.n u) = true := by
      cases h : blkOf g.n u <;> first | exact absurd h hu | rfl
    simp [htrue]
  · simp [huv]

lemma map_half_blkOf_const (n : ℕ) (f : Block → Bool) :
    (List.finRange (halfSize n)).map (fun v => f (blkOf n v)) =
      List.replicate n (f .A) ++
      List.replicate (12 * n + 24) (f .Ka) ++
      List.replicate (12 * n + 24) (f .Kb) ++
      List.replicate (4 * n + 8) (f .Za) ++
      List.replicate (3 * n + 7) (f .Zb) := by
  rw [finRange_half_map]
  have h0 : ∀ j : Fin n, blkOf n ⟨j.val, by unfold halfSize; omega⟩ = .A := fun j => by
    unfold blkOf; dsimp only; rw [if_pos j.isLt]
  have h1 : ∀ j : Fin (12 * n + 24), blkOf n ⟨n + j.val, by unfold halfSize; omega⟩ = .Ka := fun j => by
    unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
  have h2 : ∀ j : Fin (12 * n + 24), blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩ = .Kb := fun j => by
    unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
  have h3 : ∀ j : Fin (4 * n + 8), blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩ = .Za := fun j => by
    unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
  have h4 : ∀ j : Fin (3 * n + 7), blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩ = .Zb := fun j => by
    unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
  simp_rw [h0, h1, h2, h3, h4]
  simp only [List.map_const', List.length_finRange]

lemma map_half_ne_blkOf (n : ℕ) (u : Fin (halfSize n)) (b : Block) (hb : blkOf n u = b)
    (off len : ℕ) (idx : Fin len) (hu : u.val = off + idx.val)
    (hoff : (b = .Ka ∧ off = n ∧ len = 12 * n + 24) ∨
            (b = .Kb ∧ off = 13 * n + 24 ∧ len = 12 * n + 24) ∨
            (b = .Za ∧ off = 25 * n + 48 ∧ len = 4 * n + 8) ∨
            (b = .Zb ∧ off = 29 * n + 56 ∧ len = 3 * n + 7)) :
    (List.finRange (halfSize n)).map (fun v => decide (u ≠ v) && blkAdj b (blkOf n v)) =
      (if b = .Ka then List.replicate n true ++ List.replicate idx.val true ++ [false] ++
          List.replicate (12 * n + 23 - idx.val) true ++ List.replicate (19 * n + 39) true
       else if b = .Kb then List.replicate (13 * n + 24) true ++ List.replicate idx.val true ++ [false] ++
          List.replicate (12 * n + 23 - idx.val) true ++ List.replicate (7 * n + 15) false
       else if b = .Za then List.replicate (13 * n + 24) true ++ List.replicate (12 * n + 24) false ++
          List.replicate idx.val true ++ [false] ++ List.replicate (4 * n + 7 - idx.val) true ++
          List.replicate (3 * n + 7) false
       else List.replicate n false ++ List.replicate (12 * n + 24) true ++
          List.replicate (16 * n + 32) false ++ List.replicate idx.val true ++ [false] ++
          List.replicate (3 * n + 6 - idx.val) true) := by
  rw [finRange_half_map]
  have hne_of_blk : ∀ v : Fin (halfSize n), blkOf n v ≠ b → decide (u ≠ v) = true := by
    intro v hv; rw [decide_eq_true_iff]; intro heq; exact hv (heq ▸ hb)
  rcases hoff with ⟨rfl, hoff, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · subst off
    have h0 : ∀ j : Fin n, (decide (u ≠ ⟨j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Ka (blkOf n ⟨j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have h1 : blkOf n ⟨j.val, by unfold halfSize; omega⟩ = .A := by unfold blkOf; dsimp only; rw [if_pos j.isLt]
      rw [hne_of_blk _ (by rw [h1]; decide), h1]; rfl
    have h1 : (List.finRange (12 * n + 24)).map (fun j =>
        decide (u ≠ ⟨n + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Ka (blkOf n ⟨n + j.val, by unfold halfSize; omega⟩)) =
        (List.finRange (12 * n + 24)).map (fun j => decide (idx ≠ j)) := by
      apply List.map_congr_left; intro j _
      have hb' : blkOf n ⟨n + j.val, by unfold halfSize; omega⟩ = .Ka := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; simp only [blkAdj, Bool.and_true]
      apply decide_eq_decide.2; simp only [ne_eq, Fin.ext_iff, hu]; omega
    have h2 : ∀ j : Fin (12 * n + 24), (decide (u ≠ ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Ka (blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have hb' : blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩ = .Kb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hne_of_blk _ (by rw [hb']; decide), hb']; rfl
    have h3 : ∀ j : Fin (4 * n + 8), (decide (u ≠ ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Ka (blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have hb' : blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩ = .Za := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hne_of_blk _ (by rw [hb']; decide), hb']; rfl
    have h4 : ∀ j : Fin (3 * n + 7), (decide (u ≠ ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Ka (blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have hb' : blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩ = .Zb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hne_of_blk _ (by rw [hb']; decide), hb']; rfl
    rw [List.map_congr_left (fun j _ => h0 j), h1, finRange_map_ne,
      List.map_congr_left (fun j _ => h2 j), List.map_congr_left (fun j _ => h3 j),
      List.map_congr_left (fun j _ => h4 j)]
    simp only [↓reduceIte, List.map_const', List.length_finRange, ← List.append_assoc,
      List.replicate_append_replicate]
    have ha : 12 * n + 24 - 1 - idx.val + (12 * n + 24) + (4 * n + 8) + (3 * n + 7) =
        12 * n + 23 - idx.val + (19 * n + 39) := by omega
    simp only [List.append_assoc, List.replicate_append_replicate, ha]
  · have h0 : ∀ j : Fin n, (decide (u ≠ ⟨j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Kb (blkOf n ⟨j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have hb' : blkOf n ⟨j.val, by unfold halfSize; omega⟩ = .A := by unfold blkOf; dsimp only; rw [if_pos j.isLt]
      rw [hne_of_blk _ (by rw [hb']; decide), hb']; rfl
    have h1 : ∀ j : Fin (12 * n + 24), (decide (u ≠ ⟨n + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Kb (blkOf n ⟨n + j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have hb' : blkOf n ⟨n + j.val, by unfold halfSize; omega⟩ = .Ka := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hne_of_blk _ (by rw [hb']; decide), hb']; rfl
    have h2 : (List.finRange (12 * n + 24)).map (fun j =>
        decide (u ≠ ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Kb (blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩)) =
        (List.finRange (12 * n + 24)).map (fun j => decide (idx ≠ j)) := by
      apply List.map_congr_left; intro j _
      have hb' : blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩ = .Kb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; simp only [blkAdj, Bool.and_true]
      apply decide_eq_decide.2; simp only [ne_eq, Fin.ext_iff, hu]; omega
    have h3 : ∀ j : Fin (4 * n + 8), (decide (u ≠ ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Kb (blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩)) = false := fun j => by
      have hb' : blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩ = .Za := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; change (_ && false) = false; exact Bool.and_false _
    have h4 : ∀ j : Fin (3 * n + 7), (decide (u ≠ ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Kb (blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩)) = false := fun j => by
      have hb' : blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩ = .Zb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; change (_ && false) = false; exact Bool.and_false _
    rw [List.map_congr_left (fun j _ => h0 j), List.map_congr_left (fun j _ => h1 j),
      h2, finRange_map_ne, List.map_congr_left (fun j _ => h3 j),
      List.map_congr_left (fun j _ => h4 j)]
    simp only [reduceCtorEq, ↓reduceIte, List.map_const', List.length_finRange,
      List.append_assoc, List.replicate_append_replicate]
    have hadd1 : n + (12 * n + 24) = 13 * n + 24 := by omega
    have hadd2 : 12 * n + 24 - 1 - idx.val = 12 * n + 23 - idx.val := by omega
    have hadd3 : 4 * n + 8 + (3 * n + 7) = 7 * n + 15 := by omega
    simp only [← List.append_assoc, List.replicate_append_replicate, hadd1, hadd2, hadd3]
  · have h0 : ∀ j : Fin n, (decide (u ≠ ⟨j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Za (blkOf n ⟨j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have hb' : blkOf n ⟨j.val, by unfold halfSize; omega⟩ = .A := by unfold blkOf; dsimp only; rw [if_pos j.isLt]
      rw [hne_of_blk _ (by rw [hb']; decide), hb']; rfl
    have h1 : ∀ j : Fin (12 * n + 24), (decide (u ≠ ⟨n + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Za (blkOf n ⟨n + j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have hb' : blkOf n ⟨n + j.val, by unfold halfSize; omega⟩ = .Ka := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hne_of_blk _ (by rw [hb']; decide), hb']; rfl
    have h2 : ∀ j : Fin (12 * n + 24), (decide (u ≠ ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Za (blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩)) = false := fun j => by
      have hb' : blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩ = .Kb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; change (_ && false) = false; exact Bool.and_false _
    have h3 : (List.finRange (4 * n + 8)).map (fun j =>
        decide (u ≠ ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Za (blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩)) =
        (List.finRange (4 * n + 8)).map (fun j => decide (idx ≠ j)) := by
      apply List.map_congr_left; intro j _
      have hb' : blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩ = .Za := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; simp only [blkAdj, Bool.and_true]
      apply decide_eq_decide.2; simp only [ne_eq, Fin.ext_iff, hu]; omega
    have h4 : ∀ j : Fin (3 * n + 7), (decide (u ≠ ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Za (blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩)) = false := fun j => by
      have hb' : blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩ = .Zb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; change (_ && false) = false; exact Bool.and_false _
    rw [List.map_congr_left (fun j _ => h0 j), List.map_congr_left (fun j _ => h1 j),
      List.map_congr_left (fun j _ => h2 j), h3, finRange_map_ne,
      List.map_congr_left (fun j _ => h4 j)]
    simp only [reduceCtorEq, ↓reduceIte, List.map_const', List.length_finRange,
      List.append_assoc, List.replicate_append_replicate]
    have hadd1 : n + (12 * n + 24) = 13 * n + 24 := by omega
    have hadd2 : 4 * n + 8 - 1 - idx.val = 4 * n + 7 - idx.val := by omega
    simp only [← List.append_assoc, List.replicate_append_replicate, hadd1, hadd2]
  · have h0 : ∀ j : Fin n, (decide (u ≠ ⟨j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Zb (blkOf n ⟨j.val, by unfold halfSize; omega⟩)) = false := fun j => by
      have hb' : blkOf n ⟨j.val, by unfold halfSize; omega⟩ = .A := by unfold blkOf; dsimp only; rw [if_pos j.isLt]
      rw [hb']; change (_ && false) = false; exact Bool.and_false _
    have h1 : ∀ j : Fin (12 * n + 24), (decide (u ≠ ⟨n + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Zb (blkOf n ⟨n + j.val, by unfold halfSize; omega⟩)) = true := fun j => by
      have hb' : blkOf n ⟨n + j.val, by unfold halfSize; omega⟩ = .Ka := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hne_of_blk _ (by rw [hb']; decide), hb']; rfl
    have h2 : ∀ j : Fin (12 * n + 24), (decide (u ≠ ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Zb (blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩)) = false := fun j => by
      have hb' : blkOf n ⟨13 * n + 24 + j.val, by unfold halfSize; omega⟩ = .Kb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; change (_ && false) = false; exact Bool.and_false _
    have h3 : ∀ j : Fin (4 * n + 8), (decide (u ≠ ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Zb (blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩)) = false := fun j => by
      have hb' : blkOf n ⟨25 * n + 48 + j.val, by unfold halfSize; omega⟩ = .Za := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; change (_ && false) = false; exact Bool.and_false _
    have h4 : (List.finRange (3 * n + 7)).map (fun j =>
        decide (u ≠ ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩) &&
        blkAdj .Zb (blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩)) =
        (List.finRange (3 * n + 7)).map (fun j => decide (idx ≠ j)) := by
      apply List.map_congr_left; intro j _
      have hb' : blkOf n ⟨29 * n + 56 + j.val, by unfold halfSize; omega⟩ = .Zb := by
        unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega
      rw [hb']; simp only [blkAdj, Bool.and_true]
      apply decide_eq_decide.2; simp only [ne_eq, Fin.ext_iff, hu]; omega
    rw [List.map_congr_left (fun j _ => h0 j), List.map_congr_left (fun j _ => h1 j),
      List.map_congr_left (fun j _ => h2 j), List.map_congr_left (fun j _ => h3 j),
      h4, finRange_map_ne]
    simp only [reduceCtorEq, ↓reduceIte, List.map_const', List.length_finRange,
      List.append_assoc, List.replicate_append_replicate]
    have hadd1 : 12 * n + 24 + (4 * n + 8) = 16 * n + 32 := by omega
    have hadd2 : 3 * n + 7 - 1 - idx.val = 3 * n + 6 - idx.val := by omega
    simp only [← List.append_assoc, List.replicate_append_replicate, hadd1, hadd2]

private lemma adjBits_pureRow (g : FiniteGraph) (b : Block) (off len : ℕ) (idx : Fin len)
    (hoff : (b = .Ka ∧ off = g.n ∧ len = 12 * g.n + 24) ∨
            (b = .Kb ∧ off = 13 * g.n + 24 ∧ len = 12 * g.n + 24) ∨
            (b = .Za ∧ off = 25 * g.n + 48 ∧ len = 4 * g.n + 8) ∨
            (b = .Zb ∧ off = 29 * g.n + 56 ∧ len = 3 * g.n + 7)) :
    let u : Fin (halfSize g.n) := ⟨off + idx.val, by rcases hoff with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> unfold halfSize <;> omega⟩
    (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj u v) (Classical.propDecidable _)) =
      (List.finRange (halfSize g.n)).map (fun v => decide (u ≠ v) && blkAdj b (blkOf g.n v)) ∧
    (List.finRange (halfSize g.n)).map (fun v => decide (u ≠ v) && !(@decide ((halfGraph g).Adj u v) (Classical.propDecidable _))) =
      (List.finRange (halfSize g.n)).map (fun v => !(blkAdj b (blkOf g.n v))) := by
  intro u
  have hbu : blkOf g.n u = b := by
    rcases hoff with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (unfold blkOf; dsimp only [u]; split_ifs <;> first | rfl | omega)
  have hbne : blkOf g.n u ≠ .A := by
    rw [hbu]; rcases hoff with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> decide
  constructor
  · apply List.map_congr_left; intro v _; rw [decide_halfAdj_pure g hbne, hbu]
  · apply List.map_congr_left; intro v _; rw [decide_opp_pure g hbne, hbu]

private lemma blkMat_eq (n : ℕ) (A : Fin n → Fin n → Bool) (b : Fin 10) :
    blkMat n A b =
      (List.finRange ((blkCount b).1 * n + (blkCount b).2)).flatMap fun i =>
        evalSegs n i.val ((blkCount b).1 * n + (blkCount b).2 - 1 - i.val)
          (if b.val = 0 ∨ b.val = 5 then rowBits n A i.val else []) (blkSegs b) := rfl

lemma adjBits_gadget_eq (g : FiniteGraph) :
    adjBits (gadget g) = gadgetMat g.n (fun i j => @decide (g.graph.Adj i j) (Classical.propDecidable _)) := by
  classical
  set A : Fin g.n → Fin g.n → Bool := fun i j => @decide (g.graph.Adj i j) (Classical.propDecidable _)
  have hdecEq : ∀ (P : Prop) (d1 d2 : Decidable P), @decide P d1 = @decide P d2 := by
    intro P d1 d2; by_cases h : P <;> simp [h]
  unfold adjBits gadget gadgetMat
  dsimp only
  have hconv : (List.finRange (fullSize g.n)).flatMap (fun u =>
      (List.finRange (fullSize g.n)).map (fun v => decide ((fullGraph g).Adj u v))) =
      (List.finRange (fullSize g.n)).flatMap (fun u =>
      (List.finRange (fullSize g.n)).map (fun v =>
        @decide ((fullGraph g).Adj u v) (Classical.propDecidable _))) := by
    apply List.flatMap_congr; intro u _; apply List.map_congr_left; intro v _; exact hdecEq _ _ _
  rw [hconv]
  have hfin10 : (List.finRange 10).flatMap (blkMat g.n A) =
      blkMat g.n A ⟨0, by omega⟩ ++ blkMat g.n A ⟨1, by omega⟩ ++ blkMat g.n A ⟨2, by omega⟩ ++
      blkMat g.n A ⟨3, by omega⟩ ++ blkMat g.n A ⟨4, by omega⟩ ++ blkMat g.n A ⟨5, by omega⟩ ++
      blkMat g.n A ⟨6, by omega⟩ ++ blkMat g.n A ⟨7, by omega⟩ ++ blkMat g.n A ⟨8, by omega⟩ ++
      blkMat g.n A ⟨9, by omega⟩ := by
    simp [List.finRange_succ, List.append_assoc]
  rw [hfin10, finRange_full_flatMap, finRange_half_flatMap, finRange_half_flatMap]
  simp only [List.append_assoc]
  have hrow_same (s : Bool) (u : Fin (halfSize g.n)) :
      (List.finRange (fullSize g.n)).map (fun v =>
        @decide ((fullGraph g).Adj (liftV g.n s u) v) (Classical.propDecidable _)) =
      if s then
        (List.finRange (halfSize g.n)).map (fun v =>
          decide (u ≠ v) && !(@decide ((halfGraph g).Adj u v) (Classical.propDecidable _))) ++
        (List.finRange (halfSize g.n)).map (fun v =>
          @decide ((halfGraph g).Adj u v) (Classical.propDecidable _))
      else
        (List.finRange (halfSize g.n)).map (fun v =>
          @decide ((halfGraph g).Adj u v) (Classical.propDecidable _)) ++
        (List.finRange (halfSize g.n)).map (fun v =>
          decide (u ≠ v) && !(@decide ((halfGraph g).Adj u v) (Classical.propDecidable _))) := by
    rw [finRange_full_map]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      · apply List.map_congr_left; intro v _; exact decide_fullAdj_same g false u v
      · apply List.map_congr_left; intro v _; exact decide_fullAdj_opp g false u v
    · simp only [↓reduceIte]
      congr 1
      · apply List.map_congr_left; intro v _; exact decide_fullAdj_opp g true u v
      · apply List.map_congr_left; intro v _; exact decide_fullAdj_same g true u v
  simp_rw [hrow_same]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hrep : ∀ (a b : ℕ) (x : Bool), a = b → List.replicate a x = List.replicate b x := by
    intro a b x h; rw [h]
  have hB0 : (List.finRange g.n).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v =>
        @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)) ++
      (List.finRange (halfSize g.n)).map (fun v =>
        decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)))) =
      blkMat g.n A ⟨0, by omega⟩ := by
    rw [blkMat_eq]
    have hfin : ∀ (f : ℕ → List Bool), (List.finRange (1 * g.n + 0)).flatMap (fun i => f i.val) =
        (List.finRange g.n).flatMap (fun i => f i.val) := by
      intro f; have h : 1 * g.n + 0 = g.n := by omega
      rw [show List.finRange (1 * g.n + 0) = (List.finRange g.n).map (Fin.cast h.symm) by
        apply List.ext_getElem <;> simp [h]]
      rw [List.flatMap_map]; rfl
    change _ = (List.finRange (1 * g.n + 0)).flatMap (fun i =>
      evalSegs g.n i.val (1 * g.n + 0 - 1 - i.val) (rowBits g.n A i.val) (blkSegs ⟨0, by omega⟩))
    rw [hfin (fun k => evalSegs g.n k (1 * g.n + 0 - 1 - k) (rowBits g.n A k) (blkSegs ⟨0, by omega⟩))]
    apply List.flatMap_congr; intro i _
    rw [map_halfAdj_A g i, map_halfAdj_opp_A g i, finRange_map_negDiag g.n A i]
    simp only [blkSegs, evalSegs, evalSeg, rowBits, i.isLt, ↓reduceDIte, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, A]
  have hB5 : (List.finRange g.n).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v =>
        decide ((⟨i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) ++
      (List.finRange (halfSize g.n)).map (fun v =>
        @decide ((halfGraph g).Adj ⟨i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) =
      blkMat g.n A ⟨5, by omega⟩ := by
    rw [blkMat_eq]
    have hfin : ∀ (f : ℕ → List Bool), (List.finRange (1 * g.n + 0)).flatMap (fun i => f i.val) =
        (List.finRange g.n).flatMap (fun i => f i.val) := by
      intro f; have h : 1 * g.n + 0 = g.n := by omega
      rw [show List.finRange (1 * g.n + 0) = (List.finRange g.n).map (Fin.cast h.symm) by
        apply List.ext_getElem <;> simp [h]]
      rw [List.flatMap_map]; rfl
    change _ = (List.finRange (1 * g.n + 0)).flatMap (fun i =>
      evalSegs g.n i.val (1 * g.n + 0 - 1 - i.val) (rowBits g.n A i.val) (blkSegs ⟨5, by omega⟩))
    rw [hfin (fun k => evalSegs g.n k (1 * g.n + 0 - 1 - k) (rowBits g.n A k) (blkSegs ⟨5, by omega⟩))]
    apply List.flatMap_congr; intro i _
    rw [map_halfAdj_A g i, map_halfAdj_opp_A g i, finRange_map_negDiag g.n A i]
    simp only [blkSegs, evalSegs, evalSeg, rowBits, i.isLt, ↓reduceDIte, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, A]
  have hB1 : (List.finRange (12 * g.n + 24)).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj ⟨g.n + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)) ++
      (List.finRange (halfSize g.n)).map (fun v => decide ((⟨g.n + i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨g.n + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)))) = blkMat g.n A ⟨1, by omega⟩ := by
    rw [blkMat_eq]; change _ = (List.finRange (12 * g.n + 24)).flatMap _
    apply List.flatMap_congr; intro i _
    obtain ⟨h1, h2⟩ := adjBits_pureRow g .Ka g.n (12 * g.n + 24) i (Or.inl ⟨rfl, rfl, rfl⟩)
    rw [h1, h2, map_half_ne_blkOf g.n _ .Ka (by unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega) g.n (12 * g.n + 24) i rfl (Or.inl ⟨rfl, rfl, rfl⟩),
      map_half_blkOf_const g.n (fun b => !(blkAdj .Ka b))]
    simp only [blkCount, blkSegs, evalSegs, evalSeg, blkAdj, Bool.not_true, ↓reduceIte, one_mul, add_zero,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, List.replicate_append_replicate]
    simp only [List.append_assoc, List.replicate_append_replicate]
    rw [hrep (g.n + (12 * g.n + 24) + (12 * g.n + 24) + (4 * g.n + 8) + (3 * g.n + 7)) (32 * g.n + 63) false (by omega),
      hrep (12 * g.n + 24 - 1 - i.val + (19 * g.n + 39)) (12 * g.n + 23 - i.val + (19 * g.n + 39)) true (by omega)]
  have hB2 : (List.finRange (12 * g.n + 24)).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj ⟨13 * g.n + 24 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)) ++
      (List.finRange (halfSize g.n)).map (fun v => decide ((⟨13 * g.n + 24 + i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨13 * g.n + 24 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)))) = blkMat g.n A ⟨2, by omega⟩ := by
    rw [blkMat_eq]; change _ = (List.finRange (12 * g.n + 24)).flatMap _
    apply List.flatMap_congr; intro i _
    obtain ⟨h1, h2⟩ := adjBits_pureRow g .Kb (13 * g.n + 24) (12 * g.n + 24) i (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    rw [h1, h2, map_half_ne_blkOf g.n _ .Kb (by unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega) (13 * g.n + 24) (12 * g.n + 24) i rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
      map_half_blkOf_const g.n (fun b => !(blkAdj .Kb b))]
    simp only [blkCount, blkSegs, evalSegs, evalSeg, blkAdj, Bool.not_true, Bool.not_false, reduceCtorEq, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, List.replicate_append_replicate]
    simp only [List.append_assoc, List.replicate_append_replicate]
    rw [hrep (7 * g.n + 15 + (g.n + (12 * g.n + 24) + (12 * g.n + 24))) (32 * g.n + 63) false (by omega),
      hrep (4 * g.n + 8 + (3 * g.n + 7)) (7 * g.n + 15) true (by omega),
      hrep (12 * g.n + 24 - 1 - i.val) (12 * g.n + 23 - i.val) true (by omega)]
  have hB3 : (List.finRange (4 * g.n + 8)).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj ⟨25 * g.n + 48 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)) ++
      (List.finRange (halfSize g.n)).map (fun v => decide ((⟨25 * g.n + 48 + i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨25 * g.n + 48 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)))) = blkMat g.n A ⟨3, by omega⟩ := by
    rw [blkMat_eq]; change _ = (List.finRange (4 * g.n + 8)).flatMap _
    apply List.flatMap_congr; intro i _
    obtain ⟨h1, h2⟩ := adjBits_pureRow g .Za (25 * g.n + 48) (4 * g.n + 8) i (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    rw [h1, h2, map_half_ne_blkOf g.n _ .Za (by unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega) (25 * g.n + 48) (4 * g.n + 8) i rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))),
      map_half_blkOf_const g.n (fun b => !(blkAdj .Za b))]
    simp only [blkCount, blkSegs, evalSegs, evalSeg, blkAdj, Bool.not_true, Bool.not_false, reduceCtorEq, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, List.replicate_append_replicate]
    simp only [List.append_assoc, List.replicate_append_replicate]
    rw [hrep (3 * g.n + 7 + (g.n + (12 * g.n + 24))) (16 * g.n + 31) false (by omega),
      hrep (4 * g.n + 8 - 1 - i.val) (4 * g.n + 7 - i.val) true (by omega)]
  have hB4 : (List.finRange (3 * g.n + 7)).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj ⟨29 * g.n + 56 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)) ++
      (List.finRange (halfSize g.n)).map (fun v => decide ((⟨29 * g.n + 56 + i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨29 * g.n + 56 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _)))) = blkMat g.n A ⟨4, by omega⟩ := by
    rw [blkMat_eq]; change _ = (List.finRange (3 * g.n + 7)).flatMap _
    apply List.flatMap_congr; intro i _
    obtain ⟨h1, h2⟩ := adjBits_pureRow g .Zb (29 * g.n + 56) (3 * g.n + 7) i (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
    rw [h1, h2, map_half_ne_blkOf g.n _ .Zb (by unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega) (29 * g.n + 56) (3 * g.n + 7) i rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))),
      map_half_blkOf_const g.n (fun b => !(blkAdj .Zb b))]
    simp only [blkCount, blkSegs, evalSegs, evalSeg, blkAdj, Bool.not_true, Bool.not_false, reduceCtorEq, ↓reduceIte,
      one_mul, add_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, List.replicate_append_replicate]
    simp only [List.append_assoc, List.replicate_append_replicate]
    rw [hrep (12 * g.n + 24 + (4 * g.n + 8)) (16 * g.n + 32) true (by omega),
      hrep (3 * g.n + 7 - 1 - i.val + g.n) (3 * g.n + 6 - i.val + g.n) true (by omega)]
  have hB6 : (List.finRange (12 * g.n + 24)).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v => decide ((⟨g.n + i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨g.n + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) ++
      (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj ⟨g.n + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) = blkMat g.n A ⟨6, by omega⟩ := by
    rw [blkMat_eq]; change _ = (List.finRange (12 * g.n + 24)).flatMap _
    apply List.flatMap_congr; intro i _
    obtain ⟨h1, h2⟩ := adjBits_pureRow g .Ka g.n (12 * g.n + 24) i (Or.inl ⟨rfl, rfl, rfl⟩)
    rw [h1, h2, map_half_ne_blkOf g.n _ .Ka (by unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega) g.n (12 * g.n + 24) i rfl (Or.inl ⟨rfl, rfl, rfl⟩),
      map_half_blkOf_const g.n (fun b => !(blkAdj .Ka b))]
    simp only [blkCount, blkSegs, evalSegs, evalSeg, blkAdj, Bool.not_true, ↓reduceIte, one_mul, add_zero,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, List.replicate_append_replicate]
    simp only [List.append_assoc, List.replicate_append_replicate]
    rw [hrep (g.n + (12 * g.n + 24) + (12 * g.n + 24) + (4 * g.n + 8) + (3 * g.n + 7)) (32 * g.n + 63) false (by omega),
      hrep (12 * g.n + 24 - 1 - i.val + (19 * g.n + 39)) (12 * g.n + 23 - i.val + (19 * g.n + 39)) true (by omega)]
  have hB7 : (List.finRange (12 * g.n + 24)).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v => decide ((⟨13 * g.n + 24 + i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨13 * g.n + 24 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) ++
      (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj ⟨13 * g.n + 24 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) = blkMat g.n A ⟨7, by omega⟩ := by
    rw [blkMat_eq]; change _ = (List.finRange (12 * g.n + 24)).flatMap _
    apply List.flatMap_congr; intro i _
    obtain ⟨h1, h2⟩ := adjBits_pureRow g .Kb (13 * g.n + 24) (12 * g.n + 24) i (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    rw [h1, h2, map_half_ne_blkOf g.n _ .Kb (by unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega) (13 * g.n + 24) (12 * g.n + 24) i rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
      map_half_blkOf_const g.n (fun b => !(blkAdj .Kb b))]
    simp only [blkCount, blkSegs, evalSegs, evalSeg, blkAdj, Bool.not_true, Bool.not_false, reduceCtorEq, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, List.replicate_append_replicate]
    simp only [List.append_assoc, List.replicate_append_replicate]
    rw [hrep (g.n + (12 * g.n + 24) + (12 * g.n + 24)) (25 * g.n + 48) false (by omega),
      hrep (4 * g.n + 8 + (3 * g.n + 7) + (13 * g.n + 24 + i.val)) (7 * g.n + 15 + (13 * g.n + 24 + i.val)) true (by omega),
      hrep (12 * g.n + 24 - 1 - i.val) (12 * g.n + 23 - i.val) true (by omega)]
  have hB8 : (List.finRange (4 * g.n + 8)).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v => decide ((⟨25 * g.n + 48 + i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨25 * g.n + 48 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) ++
      (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj ⟨25 * g.n + 48 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) = blkMat g.n A ⟨8, by omega⟩ := by
    rw [blkMat_eq]; change _ = (List.finRange (4 * g.n + 8)).flatMap _
    apply List.flatMap_congr; intro i _
    obtain ⟨h1, h2⟩ := adjBits_pureRow g .Za (25 * g.n + 48) (4 * g.n + 8) i (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    rw [h1, h2, map_half_ne_blkOf g.n _ .Za (by unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega) (25 * g.n + 48) (4 * g.n + 8) i rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))),
      map_half_blkOf_const g.n (fun b => !(blkAdj .Za b))]
    simp only [blkCount, blkSegs, evalSegs, evalSeg, blkAdj, Bool.not_true, Bool.not_false, reduceCtorEq, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, List.replicate_append_replicate]
    simp only [List.append_assoc, List.replicate_append_replicate]
    rw [hrep (g.n + (12 * g.n + 24)) (13 * g.n + 24) false (by omega),
      hrep (4 * g.n + 8 - 1 - i.val) (4 * g.n + 7 - i.val) true (by omega)]
  have hB9 : (List.finRange (3 * g.n + 7)).flatMap (fun i =>
      (List.finRange (halfSize g.n)).map (fun v => decide ((⟨29 * g.n + 56 + i.val, by unfold halfSize; omega⟩ : Fin (halfSize g.n)) ≠ v) &&
        !(@decide ((halfGraph g).Adj ⟨29 * g.n + 56 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) ++
      (List.finRange (halfSize g.n)).map (fun v => @decide ((halfGraph g).Adj ⟨29 * g.n + 56 + i.val, by unfold halfSize; omega⟩ v) (Classical.propDecidable _))) = blkMat g.n A ⟨9, by omega⟩ := by
    rw [blkMat_eq]; change _ = (List.finRange (3 * g.n + 7)).flatMap _
    apply List.flatMap_congr; intro i _
    obtain ⟨h1, h2⟩ := adjBits_pureRow g .Zb (29 * g.n + 56) (3 * g.n + 7) i (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
    rw [h1, h2, map_half_ne_blkOf g.n _ .Zb (by unfold blkOf; dsimp only; split_ifs <;> first | rfl | omega) (29 * g.n + 56) (3 * g.n + 7) i rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))),
      map_half_blkOf_const g.n (fun b => !(blkAdj .Zb b))]
    simp only [blkCount, blkSegs, evalSegs, evalSeg, blkAdj, Bool.not_true, Bool.not_false, reduceCtorEq, ↓reduceIte,
      one_mul, add_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc, List.replicate_append_replicate]
    simp only [List.append_assoc, List.replicate_append_replicate]
    rw [hrep (12 * g.n + 24 + (4 * g.n + 8)) (16 * g.n + 32) true (by omega),
      hrep (3 * g.n + 7 - 1 - i.val) (3 * g.n + 6 - i.val) true (by omega)]
  rw [hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9]

/-! ## Section 3b: Multi-stack Turing machine for `(g₁, g₂) ↦ (gadget g₁, gadget g₂)` -/

open Computability Turing Turing.TM2 Turing.TM2.Stmt StateTransition

def evalsRefl {α : Type*} (f : α → Option α) (a : α) :
    EvalsToInTime f a (some a) 0 :=
  ⟨⟨0, rfl⟩, le_rfl⟩

def evalsMono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

def evalsStep {α : Type*} (f : α → Option α) {a b : α} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simp [flip, h]⟩, le_rfl⟩

def evalsTrans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) :=
  evalsMono (EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂) (by omega)

def evalsCast {α : Type*} {f : α → Option α} {a b c : α} {m : ℕ}
    (h : EvalsToInTime f a (some b) m) (heq : b = c) : EvalsToInTime f a (some c) m :=
  heq ▸ h

lemma encodeNat_zero : Computability.encodeNat 0 = [] := rfl

lemma encodeNat_pos {k : ℕ} (hk : 0 < k) :
    Computability.encodeNat k =
      decide (k % 2 = 1) :: Computability.encodeNat (k / 2) := by
  unfold Computability.encodeNat
  cases h : (k : Num) with
  | zero =>
    have : k = 0 := by simpa using congrArg (fun x : Num => (x : ℕ)) h
    omega
  | pos p =>
    have hp : k = (p : ℕ) := by simpa using congrArg (fun x : Num => (x : ℕ)) h
    subst hp
    cases p with
    | one => rfl
    | bit0 q =>
      simp only [Computability.encodeNum, Computability.encodePosNum, PosNum.cast_bit0]
      have hmod : ((q : ℕ) + (q : ℕ)) % 2 = 0 := by omega
      have hdiv : ((q : ℕ) + (q : ℕ)) / 2 = (q : ℕ) := by omega
      simp [hmod, hdiv]
    | bit1 q =>
      simp only [Computability.encodeNum, Computability.encodePosNum, PosNum.cast_bit1]
      have hmod : ((q : ℕ) + (q : ℕ) + 1) % 2 = 1 := by omega
      have hdiv : ((q : ℕ) + (q : ℕ) + 1) / 2 = (q : ℕ) := by omega
      simp [hmod, hdiv]

def fromBitsRev (acc : ℕ) : List Bool → ℕ
  | [] => acc
  | b :: t => fromBitsRev (2 * acc + if b then 1 else 0) t

lemma fromBitsRev_append (acc : ℕ) (l₁ l₂ : List Bool) :
    fromBitsRev acc (l₁ ++ l₂) = fromBitsRev (fromBitsRev acc l₁) l₂ := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons b t ih => exact ih (2 * acc + if b then 1 else 0)

lemma fromBitsRev_encodeNat_reverse (n : ℕ) :
    fromBitsRev 0 (Computability.encodeNat n).reverse = n := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · rw [encodeNat_pos hk, List.reverse_cons, fromBitsRev_append,
        ih (k / 2) (Nat.div_lt_self hk (by omega))]
      simp only [fromBitsRev]
      by_cases hmod : k % 2 = 1 <;> simp [hmod] <;> omega

lemma length_encodeNat_le (n : ℕ) : (Computability.encodeNat n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [encodeNat_zero]
    · rw [encodeNat_pos hk, List.length_cons]
      have := ih (k / 2) (Nat.div_lt_self hk (by omega))
      omega

lemma length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b t ih => simp only [delimit, List.length_cons, ih]; omega

def emitBits (delim : Bool) (l : List Bool) : List Bool :=
  if delim then l.flatMap (fun b => [true, b]) else l

lemma emitBits_nil (delim : Bool) : emitBits delim [] = [] := by
  cases delim <;> rfl

lemma emitBits_append (delim : Bool) (l₁ l₂ : List Bool) :
    emitBits delim (l₁ ++ l₂) = emitBits delim l₁ ++ emitBits delim l₂ := by
  cases delim <;> simp [emitBits]

lemma emitBits_cons (delim : Bool) (b : Bool) (l : List Bool) :
    emitBits delim (b :: l) = (if delim then [true, b] else [b]) ++ emitBits delim l := by
  cases delim <;> simp [emitBits]

lemma emitBits_true_delimit (l : List Bool) :
    emitBits true l ++ [false] = delimit l := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [emitBits, delimit, ← ih]

lemma length_emitBits_le (delim : Bool) (l : List Bool) :
    (emitBits delim l).length ≤ 2 * l.length := by
  cases delim
  · simp [emitBits]; omega
  · induction l with
    | nil => simp [emitBits]
    | cons b t ih =>
      simp only [emitBits, ↓reduceIte, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
      omega

inductive Tape
  | src | pA | uN | iBef | iAft | rowTmp | rowFwd | matSave | tmp | tmp2 | outRev | out
  deriving DecidableEq

instance : Fintype Tape :=
  ⟨{.src, .pA, .uN, .iBef, .iAft, .rowTmp, .rowFwd, .matSave, .tmp, .tmp2, .outRev, .out},
    by intro k; cases k <;> simp⟩

structure Mem where
  src : List Bool := []
  pA : List Bool := []
  uN : List Bool := []
  iBef : List Bool := []
  iAft : List Bool := []
  rowTmp : List Bool := []
  rowFwd : List Bool := []
  matSave : List Bool := []
  tmp : List Bool := []
  tmp2 : List Bool := []
  outRev : List Bool := []
  out : List Bool := []

@[simp] def Mem.toStk (m : Mem) : Tape → List Bool
  | .src => m.src
  | .pA => m.pA
  | .uN => m.uN
  | .iBef => m.iBef
  | .iAft => m.iAft
  | .rowTmp => m.rowTmp
  | .rowFwd => m.rowFwd
  | .matSave => m.matSave
  | .tmp => m.tmp
  | .tmp2 => m.tmp2
  | .outRev => m.outRev
  | .out => m.out

@[simp] lemma update_src (m : Mem) (l : List Bool) : Function.update m.toStk .src l = { m with src := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_pA (m : Mem) (l : List Bool) : Function.update m.toStk .pA l = { m with pA := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_uN (m : Mem) (l : List Bool) : Function.update m.toStk .uN l = { m with uN := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_iBef (m : Mem) (l : List Bool) : Function.update m.toStk .iBef l = { m with iBef := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_iAft (m : Mem) (l : List Bool) : Function.update m.toStk .iAft l = { m with iAft := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_rowTmp (m : Mem) (l : List Bool) : Function.update m.toStk .rowTmp l = { m with rowTmp := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_rowFwd (m : Mem) (l : List Bool) : Function.update m.toStk .rowFwd l = { m with rowFwd := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_matSave (m : Mem) (l : List Bool) : Function.update m.toStk .matSave l = { m with matSave := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_tmp (m : Mem) (l : List Bool) : Function.update m.toStk .tmp l = { m with tmp := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_tmp2 (m : Mem) (l : List Bool) : Function.update m.toStk .tmp2 l = { m with tmp2 := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_outRev (m : Mem) (l : List Bool) : Function.update m.toStk .outRev l = { m with outRev := l }.toStk := by funext k; cases k <;> rfl
@[simp] lemma update_out (m : Mem) (l : List Bool) : Function.update m.toStk .out l = { m with out := l }.toStk := by funext k; cases k <;> rfl

def matTape (gIdx : Bool) : Tape := if gIdx then .src else .pA

inductive Phase
  | unwrapG1 | revG1 | revOut
  | parseDim (gIdx : Bool) | bin2uPop (gIdx : Bool) | bin2uDbl1 (gIdx addOne : Bool) | bin2uDbl2 (gIdx : Bool)
  | mkN (gIdx : Bool) | mkNRest (gIdx : Bool)
  | encNCheck (gIdx : Bool) | encNDiv (gIdx : Bool) | encNRest (gIdx : Bool)
  | restoreMat (gIdx : Bool) | graphDone1 (gIdx : Bool) | graphDone2 (gIdx : Bool)
  | blkInit (gIdx : Bool) (b : Fin 10) | blkInitRest (gIdx : Bool) (b : Fin 10)
  | rowStart (gIdx : Bool) (b : Fin 10) | loadRow (gIdx : Bool) (b : Fin 10)
  | loadRowRest (gIdx : Bool) (b : Fin 10) | revRow (gIdx : Bool) (b : Fin 10)
  | rowEnd (gIdx : Bool) (b : Fin 10) | blkClearIBef (gIdx : Bool) (b : Fin 10)
  | segStep (gIdx : Bool) (b : Fin 10) (k : Fin 8) (st : Fin 5)
  deriving DecidableEq

abbrev PhaseCode :=
  Fin 3 ⊕ (Fin 11 × Bool) ⊕ (Bool × Bool) ⊕ (Fin 8 × Bool × Fin 10) ⊕ (Bool × Fin 10 × Fin 8 × Fin 5)

def phaseEquiv : Phase ≃ PhaseCode where
  toFun
    | .unwrapG1 => .inl 0 | .revG1 => .inl 1 | .revOut => .inl 2
    | .parseDim g => .inr (.inl (0, g)) | .bin2uPop g => .inr (.inl (1, g))
    | .bin2uDbl2 g => .inr (.inl (2, g)) | .mkN g => .inr (.inl (3, g))
    | .mkNRest g => .inr (.inl (4, g)) | .encNCheck g => .inr (.inl (5, g))
    | .encNDiv g => .inr (.inl (6, g)) | .encNRest g => .inr (.inl (7, g))
    | .restoreMat g => .inr (.inl (8, g)) | .graphDone1 g => .inr (.inl (9, g))
    | .graphDone2 g => .inr (.inl (10, g))
    | .bin2uDbl1 g a => .inr (.inr (.inl (g, a)))
    | .blkInit g b => .inr (.inr (.inr (.inl (0, g, b))))
    | .blkInitRest g b => .inr (.inr (.inr (.inl (1, g, b))))
    | .rowStart g b => .inr (.inr (.inr (.inl (2, g, b))))
    | .loadRow g b => .inr (.inr (.inr (.inl (3, g, b))))
    | .loadRowRest g b => .inr (.inr (.inr (.inl (4, g, b))))
    | .revRow g b => .inr (.inr (.inr (.inl (5, g, b))))
    | .rowEnd g b => .inr (.inr (.inr (.inl (6, g, b))))
    | .blkClearIBef g b => .inr (.inr (.inr (.inl (7, g, b))))
    | .segStep g b k st => .inr (.inr (.inr (.inr (g, b, k, st))))
  invFun
    | .inl i => match i.val with | 0 => .unwrapG1 | 1 => .revG1 | _ => .revOut
    | .inr (.inl (i, g)) => match i.val with
      | 0 => .parseDim g | 1 => .bin2uPop g | 2 => .bin2uDbl2 g | 3 => .mkN g
      | 4 => .mkNRest g | 5 => .encNCheck g | 6 => .encNDiv g | 7 => .encNRest g
      | 8 => .restoreMat g | 9 => .graphDone1 g | _ => .graphDone2 g
    | .inr (.inr (.inl (g, a))) => .bin2uDbl1 g a
    | .inr (.inr (.inr (.inl (i, g, b)))) => match i.val with
      | 0 => .blkInit g b | 1 => .blkInitRest g b | 2 => .rowStart g b | 3 => .loadRow g b
      | 4 => .loadRowRest g b | 5 => .revRow g b | 6 => .rowEnd g b | _ => .blkClearIBef g b
    | .inr (.inr (.inr (.inr (g, b, k, st)))) => .segStep g b k st
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | ⟨i, g⟩ | ⟨g, a⟩ | ⟨i, g, b⟩ | ⟨g, b, k, st⟩
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · rfl
    · fin_cases i <;> rfl
    · rfl

instance : Fintype Phase := Fintype.ofEquiv _ phaseEquiv.symm

abbrev Code := Stmt (fun _ : Tape => Bool) Phase Bool
abbrev Config := Cfg (fun _ : Tape => Bool) Phase Bool

def jump (l : Phase) : Code := .load (fun _ => false) (.goto fun _ => l)

def more (k : Tape) (yes no : Code) : Code :=
  .peek k (fun _ b => b.isSome) (.branch id yes no)

def moveLoop (self next : Phase) (kSrc kDst : Tape) : Code :=
  more kSrc (.pop kSrc (fun _ b => b.getD false) (.push kDst id (jump self))) (jump next)

def clearLoop (self next : Phase) (kSrc : Tape) : Code :=
  more kSrc (.pop kSrc (fun _ _ => false) (jump self)) (jump next)

def unwrapLoop (self next : Phase) (kSrc kDst : Tape) : Code :=
  .pop kSrc (fun _ b => b.getD false)
    (.branch id (.pop kSrc (fun _ b => b.getD false) (.push kDst id (jump self))) (jump next))

def pushOut (delim : Bool) (f : Bool → Bool) (k : Code) : Code :=
  if delim then .push .outRev (fun _ => true) (.push .outRev f k) else .push .outRev f k

def pushRep (delim : Bool) (bit : Bool) : ℕ → Code → Code
  | 0, k => k
  | m + 1, k => pushOut delim (fun _ => bit) (pushRep delim bit m k)

def pushTrues (t : Tape) : ℕ → Code → Code
  | 0, k => k
  | m + 1, k => .push t (fun _ => true) (pushTrues t m k)

def nextSeg (gIdx : Bool) (b : Fin 10) (k : Fin 8) : Phase :=
  if h : k.val + 1 < 8 then .segStep gIdx b ⟨k.val + 1, h⟩ ⟨0, by omega⟩
  else .rowEnd gIdx b

def segProgram (gIdx : Bool) (b : Fin 10) (k : Fin 8) (st : Fin 5) : Code :=
  let delim := !gIdx
  let self (j : Fin 5) := Phase.segStep gIdx b k j
  let nxt := nextSeg gIdx b k
  match (blkSegs b)[k.val]? with
  | none => jump (.rowEnd gIdx b)
  | some (.lin a c bit) =>
    match st.val with
    | 0 => more .uN
        (.pop .uN (fun _ _ => false) (.push .tmp (fun _ => true) (pushRep delim bit a (jump (self ⟨0, by omega⟩)))))
        (pushRep delim bit c (jump (self ⟨1, by omega⟩)))
    | _ => moveLoop (self ⟨1, by omega⟩) nxt .tmp .uN
  | some .diag =>
    match st.val with
    | 0 => more .iBef
        (.pop .iBef (fun _ _ => false) (.push .tmp (fun _ => true) (pushOut delim (fun _ => true) (jump (self ⟨0, by omega⟩)))))
        (pushOut delim (fun _ => false) (jump (self ⟨1, by omega⟩)))
    | 1 => moveLoop (self ⟨1, by omega⟩) (self ⟨2, by omega⟩) .tmp .iBef
    | 2 => more .iAft
        (.pop .iAft (fun _ _ => false) (.push .tmp (fun _ => true) (pushOut delim (fun _ => true) (jump (self ⟨2, by omega⟩)))))
        (jump (self ⟨3, by omega⟩))
    | _ => moveLoop (self ⟨3, by omega⟩) nxt .tmp .iAft
  | some .matRaw =>
    match st.val with
    | 0 => more .rowFwd
        (.pop .rowFwd (fun _ v => v.getD false) (.push .rowTmp id (pushOut delim id (jump (self ⟨0, by omega⟩)))))
        (jump (self ⟨1, by omega⟩))
    | _ => moveLoop (self ⟨1, by omega⟩) nxt .rowTmp .rowFwd
  | some .matNeg =>
    match st.val with
    | 0 => more .iBef
        (.pop .iBef (fun _ _ => false) (.push .tmp (fun _ => true)
          (.pop .rowFwd (fun _ v => v.getD false) (.push .rowTmp id (pushOut delim (fun v => !v) (jump (self ⟨0, by omega⟩)))))))
        (jump (self ⟨1, by omega⟩))
    | 1 => more .tmp
        (.pop .tmp (fun _ v => v.getD false) (.push .iBef id (jump (self ⟨1, by omega⟩))))
        (.pop .rowFwd (fun _ v => v.getD false) (.push .rowTmp id (pushOut delim (fun _ => false) (jump (self ⟨2, by omega⟩)))))
    | 2 => more .iAft
        (.pop .iAft (fun _ _ => false) (.push .tmp (fun _ => true)
          (.pop .rowFwd (fun _ v => v.getD false) (.push .rowTmp id (pushOut delim (fun v => !v) (jump (self ⟨2, by omega⟩)))))))
        (jump (self ⟨3, by omega⟩))
    | 3 => moveLoop (self ⟨3, by omega⟩) (self ⟨4, by omega⟩) .tmp .iAft
    | _ => moveLoop (self ⟨4, by omega⟩) nxt .rowTmp .rowFwd

def program : Phase → Code
  | .unwrapG1 => unwrapLoop .unwrapG1 .revG1 .src .tmp
  | .revG1 => moveLoop .revG1 (.parseDim false) .tmp .pA
  | .parseDim gIdx => unwrapLoop (.parseDim gIdx) (.bin2uPop gIdx) (matTape gIdx) .tmp
  | .bin2uPop gIdx =>
    more .tmp
      (.pop .tmp (fun _ b => b.getD false) (.branch id (jump (.bin2uDbl1 gIdx true)) (jump (.bin2uDbl1 gIdx false))))
      (jump (.mkN gIdx))
  | .bin2uDbl1 gIdx addOne =>
    more .uN
      (.pop .uN (fun _ _ => false) (.push .tmp2 (fun _ => true) (.push .tmp2 (fun _ => true) (jump (.bin2uDbl1 gIdx addOne)))))
      (if addOne then .push .tmp2 (fun _ => true) (jump (.bin2uDbl2 gIdx)) else jump (.bin2uDbl2 gIdx))
  | .bin2uDbl2 gIdx => moveLoop (.bin2uDbl2 gIdx) (.bin2uPop gIdx) .tmp2 .uN
  | .mkN gIdx =>
    more .uN
      (.pop .uN (fun _ _ => false) (.push .tmp2 (fun _ => true) (pushTrues .tmp 64 (jump (.mkN gIdx)))))
      (pushTrues .tmp 126 (jump (.mkNRest gIdx)))
  | .mkNRest gIdx => moveLoop (.mkNRest gIdx) (.encNCheck gIdx) .tmp2 .uN
  | .encNCheck gIdx =>
    more .tmp (jump (.encNDiv gIdx))
      (pushOut (!gIdx) (fun _ => false) (jump (.blkInit gIdx ⟨0, by omega⟩)))
  | .encNDiv gIdx =>
    more .tmp
      (.pop .tmp (fun _ _ => false)
        (more .tmp
          (.pop .tmp (fun _ _ => false) (.push .tmp2 (fun _ => true) (jump (.encNDiv gIdx))))
          (pushOut (!gIdx) (fun _ => true) (pushOut (!gIdx) (fun _ => true) (jump (.encNRest gIdx))))))
      (pushOut (!gIdx) (fun _ => true) (pushOut (!gIdx) (fun _ => false) (jump (.encNRest gIdx))))
  | .encNRest gIdx => moveLoop (.encNRest gIdx) (.encNCheck gIdx) .tmp2 .tmp
  | .blkInit gIdx b =>
    more .uN
      (.pop .uN (fun _ _ => false) (.push .tmp (fun _ => true) (pushTrues .iAft (blkCount b).1 (jump (.blkInit gIdx b)))))
      (pushTrues .iAft (blkCount b).2 (jump (.blkInitRest gIdx b)))
  | .blkInitRest gIdx b => moveLoop (.blkInitRest gIdx b) (.rowStart gIdx b) .tmp .uN
  | .rowStart gIdx b =>
    more .iAft
      (.pop .iAft (fun _ _ => false)
        (if b.val = 0 ∨ b.val = 5 then jump (.loadRow gIdx b) else jump (.segStep gIdx b ⟨0, by omega⟩ ⟨0, by omega⟩)))
      (jump (.blkClearIBef gIdx b))
  | .loadRow gIdx b =>
    more .uN
      (.pop .uN (fun _ _ => false) (.push .tmp (fun _ => true)
        (.pop (matTape gIdx) (fun _ v => v.getD false)
          (.push .rowTmp id (.push .matSave id (jump (.loadRow gIdx b)))))))
      (jump (.loadRowRest gIdx b))
  | .loadRowRest gIdx b => moveLoop (.loadRowRest gIdx b) (.revRow gIdx b) .tmp .uN
  | .revRow gIdx b => moveLoop (.revRow gIdx b) (.segStep gIdx b ⟨0, by omega⟩ ⟨0, by omega⟩) .rowTmp .rowFwd
  | .segStep gIdx b k st => segProgram gIdx b k st
  | .rowEnd gIdx b =>
    more .rowFwd
      (.pop .rowFwd (fun _ _ => false) (jump (.rowEnd gIdx b)))
      (.push .iBef (fun _ => true) (jump (.rowStart gIdx b)))
  | .blkClearIBef gIdx b =>
    more .iBef
      (.pop .iBef (fun _ _ => false) (jump (.blkClearIBef gIdx b)))
      (if b.val = 0 then jump (.restoreMat gIdx)
       else if h : b.val + 1 < 10 then jump (.blkInit gIdx ⟨b.val + 1, h⟩)
       else jump (.graphDone1 gIdx))
  | .restoreMat gIdx => moveLoop (.restoreMat gIdx) (.blkInit gIdx ⟨1, by omega⟩) .matSave (matTape gIdx)
  | .graphDone1 gIdx => clearLoop (.graphDone1 gIdx) (.graphDone2 gIdx) .uN
  | .graphDone2 gIdx =>
    more .matSave
      (.pop .matSave (fun _ _ => false) (jump (.graphDone2 gIdx)))
      (if gIdx then jump .revOut else .push .outRev (fun _ => false) (jump (.parseDim true)))
  | .revOut =>
    more .outRev
      (.pop .outRev (fun _ v => v.getD false) (.push .out id (jump .revOut)))
      .halt

def machine : FinTM2 where
  K := Tape
  k₀ := .src
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Phase
  main := .unwrapG1
  σ := Bool
  initialState := false
  m := program

/-! ## Section 3c: Evaluation proofs for `machine` -/

abbrev cfg (l : Phase) (S : Tape → List Bool) : Config := ⟨some l, false, S⟩

lemma step_cfg (l : Phase) (S : Tape → List Bool) :
    machine.step (cfg l S) = some (TM2.stepAux (program l) false S) := rfl

lemma stepAux_pushOut (delim : Bool) (f : Bool → Bool) (k : Code) (v : Bool) (S : Tape → List Bool) :
    TM2.stepAux (pushOut delim f k) v S =
      TM2.stepAux k v (Function.update S .outRev ((emitBits delim [f v]).reverse ++ S .outRev)) := by
  cases delim <;> simp [pushOut, emitBits, TM2.stepAux]

lemma stepAux_pushRep (delim : Bool) (bit : Bool) (m : ℕ) (k : Code) (v : Bool) (S : Tape → List Bool) :
    TM2.stepAux (pushRep delim bit m k) v S =
      TM2.stepAux k v (Function.update S .outRev ((emitBits delim (List.replicate m bit)).reverse ++ S .outRev)) := by
  induction m generalizing S with
  | zero => simp [pushRep, emitBits_nil]
  | succ m ih =>
    simp only [pushRep, stepAux_pushOut, ih, Function.update_idem, Function.update_self]
    congr 1; funext tp; by_cases ht : tp = .outRev
    · subst ht; simp only [Function.update_self]
      have h1 : emitBits delim (bit :: List.replicate m bit) =
          emitBits delim [bit] ++ emitBits delim (List.replicate m bit) := by
        cases delim <;> simp [emitBits]
      rw [List.replicate_succ, h1, List.reverse_append, List.append_assoc]
    · simp [ht]

lemma stepAux_pushTrues (t : Tape) (m : ℕ) (k : Code) (v : Bool) (S : Tape → List Bool) :
    TM2.stepAux (pushTrues t m k) v S =
      TM2.stepAux k v (Function.update S t (List.replicate m true ++ S t)) := by
  induction m generalizing S with
  | zero => simp [pushTrues]
  | succ m ih =>
    simp only [pushTrues, TM2.stepAux, ih, Function.update_idem, Function.update_self]
    congr 1; funext tp; by_cases ht : tp = t
    · subst ht; simp only [Function.update_self, List.replicate_succ', List.append_assoc]; rfl
    · simp [ht]

lemma evals_moveLoop {self next : Phase} {kSrc kDst : Tape} (hne : kSrc ≠ kDst)
    (hprog : program self = moveLoop self next kSrc kDst) :
    ∀ (xs : List Bool) (S : Tape → List Bool), S kSrc = xs →
      Nonempty (EvalsToInTime machine.step (cfg self S)
        (some (cfg next (Function.update (Function.update S kSrc []) kDst (xs.reverse ++ S kDst))))
        (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro S hS
    have hstep : machine.step (cfg self S) = some (cfg next S) := by
      rw [step_cfg, hprog]; simp [moveLoop, more, jump, TM2.stepAux, hS]; rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext t
    by_cases h1 : t = kDst
    · subst h1; simp [hne.symm]
    · by_cases h2 : t = kSrc
      · subst h2; simp [h1, hS]
      · simp [h1, h2]
  | cons x t ih =>
    intro S hS
    have hstep : machine.step (cfg self S) =
        some (cfg self (Function.update (Function.update S kSrc t) kDst (x :: S kDst))) := by
      rw [step_cfg, hprog]; simp [moveLoop, more, jump, TM2.stepAux, hS, Function.update_of_ne hne.symm]; rfl
    obtain ⟨hrest⟩ := ih (Function.update (Function.update S kSrc t) kDst (x :: S kDst))
      (by simp [hne])
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext k
    by_cases h1 : k = kDst
    · subst h1; simp [hne.symm, List.reverse_cons, List.append_assoc]
    · by_cases h2 : k = kSrc
      · subst h2; simp [h1]
      · simp [h1, h2]

lemma evals_clearLoop {self next : Phase} {kSrc : Tape}
    (hprog : program self = clearLoop self next kSrc) :
    ∀ (xs : List Bool) (S : Tape → List Bool), S kSrc = xs →
      Nonempty (EvalsToInTime machine.step (cfg self S)
        (some (cfg next (Function.update S kSrc []))) (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro S hS
    have hstep : machine.step (cfg self S) = some (cfg next S) := by
      rw [step_cfg, hprog]; simp [clearLoop, more, jump, TM2.stepAux, hS]; rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext t; by_cases h : t = kSrc <;> simp [h, hS]
  | cons x t ih =>
    intro S hS
    have hstep : machine.step (cfg self S) = some (cfg self (Function.update S kSrc t)) := by
      rw [step_cfg, hprog]; simp [clearLoop, more, jump, TM2.stepAux, hS]; rfl
    obtain ⟨hrest⟩ := ih (Function.update S kSrc t) (by simp)
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext k; by_cases h : k = kSrc <;> simp [h]

lemma evals_unwrapLoop {self next : Phase} {kSrc kDst : Tape} (hne : kSrc ≠ kDst)
    (hprog : program self = unwrapLoop self next kSrc kDst) :
    ∀ (xs rest : List Bool) (S : Tape → List Bool), S kSrc = delimit xs ++ rest →
      Nonempty (EvalsToInTime machine.step (cfg self S)
        (some (cfg next (Function.update (Function.update S kSrc rest) kDst (xs.reverse ++ S kDst))))
        (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro rest S hS
    have hstep : machine.step (cfg self S) = some (cfg next (Function.update S kSrc rest)) := by
      rw [step_cfg, hprog]; simp [unwrapLoop, jump, TM2.stepAux, delimit, hS]; rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext k
    by_cases h1 : k = kDst
    · subst h1; simp [hne.symm]
    · by_cases h2 : k = kSrc
      · subst h2; simp [h1]
      · simp [h1, h2]
  | cons x t ih =>
    intro rest S hS
    have hstep : machine.step (cfg self S) =
        some (cfg self (Function.update (Function.update S kSrc (delimit t ++ rest)) kDst (x :: S kDst))) := by
      rw [step_cfg, hprog]; simp [unwrapLoop, jump, TM2.stepAux, delimit, hS, Function.update_of_ne hne.symm]; rfl
    obtain ⟨hrest⟩ := ih rest (Function.update (Function.update S kSrc (delimit t ++ rest)) kDst (x :: S kDst))
      (by simp [hne])
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext k
    by_cases h1 : k = kDst
    · subst h1; simp [hne.symm, List.reverse_cons, List.append_assoc]
    · by_cases h2 : k = kSrc
      · subst h2; simp [h1]
      · simp [h1, h2]

lemma evals_bin2uDbl1 (gIdx addOne : Bool) :
    ∀ (k : ℕ) (m : Mem), m.uN = List.replicate k true →
      Nonempty (EvalsToInTime machine.step (cfg (.bin2uDbl1 gIdx addOne) m.toStk)
        (some (cfg (.bin2uDbl2 gIdx)
          { m with uN := [], tmp2 := List.replicate (2 * k + if addOne then 1 else 0) true ++ m.tmp2 }.toStk))
        (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hstep : machine.step (cfg (.bin2uDbl1 gIdx addOne) m.toStk) =
        some (cfg (.bin2uDbl2 gIdx)
          { m with uN := [], tmp2 := List.replicate (2 * 0 + if addOne then 1 else 0) true ++ m.tmp2 }.toStk) := by
      rw [step_cfg]
      cases addOne
      · simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_zero,
          List.head?_nil, Option.isSome_none, id_eq, cond_false, Bool.false_eq_true, ↓reduceIte,
          Nat.mul_zero, Nat.zero_add, List.nil_append]
        congr 1; congr 1; funext t; cases t <;> simp [hm]
      · simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_zero,
          List.head?_nil, Option.isSome_none, id_eq, cond_false, ↓reduceIte,
          update_tmp2, Nat.mul_zero, Nat.zero_add, List.replicate_one, List.singleton_append]
        rfl
    exact ⟨evalsStep machine.step hstep⟩
  | succ k ih =>
    intro m hm
    let m' : Mem := { m with uN := List.replicate k true, tmp2 := true :: true :: m.tmp2 }
    have hstep : machine.step (cfg (.bin2uDbl1 gIdx addOne) m.toStk) =
        some (cfg (.bin2uDbl1 gIdx addOne) m'.toStk) := by
      rw [step_cfg]
      simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_succ,
        List.head?_cons, Option.isSome_some, cond_true, List.tail_cons, update_uN, update_tmp2]
      rfl
    obtain ⟨hrest⟩ := ih m' rfl
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by omega)) ?_⟩
    congr 1; funext t; cases t <;> try rfl
    simp only [Mem.toStk, m']
    have h1 : 2 * (k + 1) + (if addOne then 1 else 0) = (2 * k + if addOne then 1 else 0) + 2 := by
      cases addOne <;> omega
    rw [h1, List.replicate_add (2 * k + if addOne then 1 else 0) 2, List.append_assoc]; rfl

lemma evals_bin2u (gIdx : Bool) :
    ∀ (bits : List Bool) (acc : ℕ) (m : Mem),
      m.tmp = bits → m.uN = List.replicate acc true → m.tmp2 = [] →
      Nonempty (EvalsToInTime machine.step (cfg (.bin2uPop gIdx) m.toStk)
        (some (cfg (.mkN gIdx) { m with tmp := [], uN := List.replicate (fromBitsRev acc bits) true }.toStk))
        ((bits.length + 1) * (3 * fromBitsRev acc bits + 4))) := by
  intro bits
  induction bits with
  | nil =>
    intro acc m htmp huN htmp2
    have hstep : machine.step (cfg (.bin2uPop gIdx) m.toStk) = some (cfg (.mkN gIdx) m.toStk) := by
      rw [step_cfg]; simp [program, more, jump, TM2.stepAux, htmp]; rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by simp [fromBitsRev])) ?_⟩
    congr 1; funext t; cases t <;> simp [fromBitsRev, htmp, huN]
  | cons b t ih =>
    intro acc m htmp huN htmp2
    have hstep : machine.step (cfg (.bin2uPop gIdx) m.toStk) =
        some (cfg (.bin2uDbl1 gIdx b) { m with tmp := t }.toStk) := by
      rw [step_cfg]; cases b <;> (simp [program, more, jump, TM2.stepAux, htmp]; rfl)
    obtain ⟨hd1⟩ := evals_bin2uDbl1 gIdx b acc { m with tmp := t } huN
    set acc' := 2 * acc + if b then 1 else 0
    have hd1' : EvalsToInTime machine.step (cfg (.bin2uDbl1 gIdx b) { m with tmp := t }.toStk)
        (some (cfg (.bin2uDbl2 gIdx) { m with tmp := t, uN := [], tmp2 := List.replicate acc' true }.toStk))
        (acc + 1) := by
      refine evalsCast hd1 ?_; congr 1; funext k; cases k <;> simp [acc', htmp2]
    obtain ⟨hd2⟩ := evals_moveLoop (self := .bin2uDbl2 gIdx) (next := .bin2uPop gIdx)
      (kSrc := .tmp2) (kDst := .uN) (by decide) rfl (List.replicate acc' true)
      { m with tmp := t, uN := [], tmp2 := List.replicate acc' true }.toStk rfl
    have hd2' : EvalsToInTime machine.step
        (cfg (.bin2uDbl2 gIdx) { m with tmp := t, uN := [], tmp2 := List.replicate acc' true }.toStk)
        (some (cfg (.bin2uPop gIdx) { m with tmp := t, uN := List.replicate acc' true, tmp2 := [] }.toStk))
        (acc' + 1) := by
      refine evalsCast (evalsMono hd2 (by simp)) ?_
      congr 1; funext k; cases k <;> simp
    obtain ⟨hrest⟩ := ih acc' { m with tmp := t, uN := List.replicate acc' true, tmp2 := [] } rfl rfl rfl
    have hacc_le : ∀ (cs : List Bool) (a : ℕ), a ≤ fromBitsRev a cs := by
      intro cs
      induction cs with
      | nil => intro a; exact le_rfl
      | cons c cs ihc =>
        intro a
        have h1 : a ≤ 2 * a + if c then 1 else 0 := by omega
        exact le_trans h1 (ihc _)
    have htot := evalsTrans (evalsStep machine.step hstep) (evalsTrans hd1' (evalsTrans hd2' hrest))
    refine ⟨evalsCast (evalsMono htot ?_) ?_⟩
    · simp only [fromBitsRev, List.length_cons]
      have hmul : (t.length + 1 + 1) * (3 * fromBitsRev acc' t + 4) =
          (t.length + 1) * (3 * fromBitsRev acc' t + 4) + (3 * fromBitsRev acc' t + 4) := by ring
      have hacc1 : acc ≤ acc' := by dsimp [acc']; omega
      have hacc2 : acc' ≤ fromBitsRev acc' t := hacc_le t acc'
      change 1 + (acc + 1 + (acc' + 1 + (t.length + 1) * (3 * fromBitsRev acc' t + 4))) ≤
        (t.length + 1 + 1) * (3 * fromBitsRev acc' t + 4)
      omega
    · congr 1; funext k; cases k <;> simp [fromBitsRev, acc', htmp2]

lemma evals_mkN_loop (gIdx : Bool) :
    ∀ (k : ℕ) (m : Mem), m.uN = List.replicate k true →
      Nonempty (EvalsToInTime machine.step (cfg (.mkN gIdx) m.toStk)
        (some (cfg (.mkNRest gIdx)
          { m with uN := [], tmp2 := List.replicate k true ++ m.tmp2,
                   tmp := List.replicate (64 * k + 126) true ++ m.tmp }.toStk))
        (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hstep : machine.step (cfg (.mkN gIdx) m.toStk) =
        some (cfg (.mkNRest gIdx) { m with uN := [], tmp := List.replicate 126 true ++ m.tmp }.toStk) := by
      rw [step_cfg]
      simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_zero,
        List.head?_nil, Option.isSome_none, id_eq, cond_false, stepAux_pushTrues, update_tmp]
      rfl
    exact ⟨evalsStep machine.step hstep⟩
  | succ k ih =>
    intro m hm
    let m' : Mem := { m with uN := List.replicate k true, tmp2 := true :: m.tmp2,
                             tmp := List.replicate 64 true ++ m.tmp }
    have hstep : machine.step (cfg (.mkN gIdx) m.toStk) = some (cfg (.mkN gIdx) m'.toStk) := by
      rw [step_cfg]
      simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_succ,
        List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons, update_uN, update_tmp2,
        stepAux_pushTrues, update_tmp]
      rfl
    obtain ⟨hrest⟩ := ih m' rfl
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext t; cases t <;> try rfl
    · simp only [Mem.toStk, m', ← List.append_assoc, List.replicate_append_replicate]
      have h64 : 64 * k + 126 + 64 = 64 * (k + 1) + 126 := by omega
      rw [h64]
    · simp only [Mem.toStk, m', List.replicate_succ', List.append_assoc]; rfl

lemma evals_mkN (gIdx : Bool) (n : ℕ) (m : Mem) (huN : m.uN = List.replicate n true)
    (htmp : m.tmp = []) (htmp2 : m.tmp2 = []) :
    Nonempty (EvalsToInTime machine.step (cfg (.mkN gIdx) m.toStk)
      (some (cfg (.encNCheck gIdx)
        { m with uN := List.replicate n true, tmp := List.replicate (fullSize n) true, tmp2 := [] }.toStk))
      (2 * n + 2)) := by
  obtain ⟨h1⟩ := evals_mkN_loop gIdx n m huN
  obtain ⟨h2⟩ := evals_moveLoop (self := .mkNRest gIdx) (next := .encNCheck gIdx)
    (kSrc := .tmp2) (kDst := .uN) (by decide) rfl (List.replicate n true)
    { m with uN := [], tmp2 := List.replicate n true ++ m.tmp2,
             tmp := List.replicate (64 * n + 126) true ++ m.tmp }.toStk (by simp [htmp2])
  refine ⟨evalsCast (evalsMono (evalsTrans h1 h2) (by simp; omega)) ?_⟩
  congr 1; funext t; cases t <;> simp [htmp, htmp2, fullSize]

lemma evals_encNDiv (gIdx : Bool) :
    ∀ (k : ℕ) (m : Mem), m.tmp = List.replicate k true →
      Nonempty (EvalsToInTime machine.step (cfg (.encNDiv gIdx) m.toStk)
        (some (cfg (.encNRest gIdx)
          { m with tmp := [], tmp2 := List.replicate (k / 2) true ++ m.tmp2,
                   outRev := (emitBits (!gIdx) [true, decide (k % 2 = 1)]).reverse ++ m.outRev }.toStk))
        (k / 2 + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · intro m hm
      have hstep : machine.step (cfg (.encNDiv gIdx) m.toStk) =
          some (cfg (.encNRest gIdx)
            { m with tmp := [],
                     outRev := (emitBits (!gIdx) [false]).reverse ++ ((emitBits (!gIdx) [true]).reverse ++ m.outRev) }.toStk) := by
        rw [step_cfg]
        simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_zero,
          List.head?_nil, Option.isSome_none, cond_false,
          stepAux_pushOut, update_outRev]
        rfl
      refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
      congr 1; funext t; cases t <;> try simp [hm]
      simp only [Mem.toStk, ← List.append_assoc, ← List.reverse_append, ← emitBits_append]; rfl
    · intro m hm
      have hstep : machine.step (cfg (.encNDiv gIdx) m.toStk) =
          some (cfg (.encNRest gIdx)
            { m with tmp := [],
                     outRev := (emitBits (!gIdx) [true]).reverse ++ ((emitBits (!gIdx) [true]).reverse ++ m.outRev) }.toStk) := by
        rw [step_cfg]
        simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_one,
          List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons, update_tmp,
          List.head?_nil, Option.isSome_none, Bool.false_eq_true,
          stepAux_pushOut, update_outRev]
        rfl
      refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
      congr 1; funext t; cases t <;> try simp [hm]
      simp only [Mem.toStk, ← List.append_assoc, ← List.reverse_append, ← emitBits_append]; rfl
    · intro m hm
      let m' : Mem := { m with tmp := List.replicate k true, tmp2 := true :: m.tmp2 }
      have hstep : machine.step (cfg (.encNDiv gIdx) m.toStk) =
          some (cfg (.encNDiv gIdx) m'.toStk) := by
        rw [step_cfg]
        simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_succ,
          List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons, update_tmp, update_tmp2]
        rfl
      obtain ⟨hrest⟩ := ih k (by omega) m' rfl
      refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
      congr 1; funext t; cases t <;> try rfl
      · simp only [Mem.toStk]
        have h1 : (k + 2) / 2 = k / 2 + 1 := by omega
        rw [h1, List.replicate_succ', List.append_assoc]; rfl
      · simp only [Mem.toStk]
        have h2 : (k + 2) % 2 = k % 2 := by omega
        rw [h2]

lemma evals_encN (gIdx : Bool) :
    ∀ (k : ℕ) (m : Mem), m.tmp = List.replicate k true → m.tmp2 = [] →
      Nonempty (EvalsToInTime machine.step (cfg (.encNCheck gIdx) m.toStk)
        (some (cfg (.blkInit gIdx ⟨0, by omega⟩)
          { m with tmp := [], tmp2 := [],
                   outRev := (emitBits (!gIdx) (delimit (Computability.encodeNat k))).reverse ++ m.outRev }.toStk))
        (6 * k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m htmp htmp2
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hstep : machine.step (cfg (.encNCheck gIdx) m.toStk) =
          some (cfg (.blkInit gIdx ⟨0, by omega⟩)
            { m with outRev := (emitBits (!gIdx) [false]).reverse ++ m.outRev }.toStk) := by
        rw [step_cfg]
        simp only [program, more, jump, TM2.stepAux, Mem.toStk, htmp, List.replicate_zero,
          List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, stepAux_pushOut, update_outRev]
        rfl
      refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
      congr 1; funext t; cases t <;> simp [htmp, htmp2, encodeNat_zero, delimit]
    · have h1 : machine.step (cfg (.encNCheck gIdx) m.toStk) = some (cfg (.encNDiv gIdx) m.toStk) := by
        rw [step_cfg]
        have hne : (List.replicate k true).head?.isSome = true := by
          cases k with | zero => omega | succ k => simp
        simp [program, more, jump, TM2.stepAux, htmp, hne]; rfl
      obtain ⟨h2⟩ := evals_encNDiv gIdx k m htmp
      let m2 : Mem := { m with tmp := [], tmp2 := List.replicate (k / 2) true ++ m.tmp2,
                               outRev := (emitBits (!gIdx) [true, decide (k % 2 = 1)]).reverse ++ m.outRev }
      obtain ⟨h3⟩ := evals_moveLoop (self := .encNRest gIdx) (next := .encNCheck gIdx)
        (kSrc := .tmp2) (kDst := .tmp) (by decide) rfl (List.replicate (k / 2) true) m2.toStk
        (by simp [m2, htmp2])
      let m3 : Mem := { m with tmp := List.replicate (k / 2) true, tmp2 := [],
                               outRev := (emitBits (!gIdx) [true, decide (k % 2 = 1)]).reverse ++ m.outRev }
      have h3' : EvalsToInTime machine.step (cfg (.encNRest gIdx) m2.toStk)
          (some (cfg (.encNCheck gIdx) m3.toStk)) (k / 2 + 1) := by
        refine evalsCast (evalsMono h3 (by simp)) ?_
        congr 1; funext t; cases t <;> simp [m2, m3, htmp2]
      obtain ⟨h4⟩ := ih (k / 2) (Nat.div_lt_self hk (by omega)) m3 rfl rfl
      refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step h1) (evalsTrans h2 (evalsTrans h3' h4))) (by omega)) ?_⟩
      congr 1; funext t; cases t <;> try rfl
      simp only [Mem.toStk, m3, ← List.append_assoc, ← List.reverse_append, ← emitBits_append]
      rw [encodeNat_pos hk, delimit]; rfl

lemma evals_seg_lin_loop (gIdx : Bool) (b : Fin 10) (k : Fin 8) (a c : ℕ) (bit : Bool)
    (hseg : (blkSegs b)[k.val]? = some (.lin a c bit)) :
    ∀ (t : ℕ) (m : Mem), m.uN = List.replicate t true →
      Nonempty (EvalsToInTime machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk)
        (some (cfg (.segStep gIdx b k ⟨1, by omega⟩)
          { m with uN := [], tmp := List.replicate t true ++ m.tmp,
                   outRev := (emitBits (!gIdx) (List.replicate (a * t + c) bit)).reverse ++ m.outRev }.toStk))
        (t + 1)) := by
  intro t
  induction t with
  | zero =>
    intro m hm
    have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
        some (cfg (.segStep gIdx b k ⟨1, by omega⟩)
          { m with outRev := (emitBits (!gIdx) (List.replicate c bit)).reverse ++ m.outRev }.toStk) := by
      rw [step_cfg]
      simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hm,
        List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, stepAux_pushRep, update_outRev]
      rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp; cases tp <;> simp [hm]
  | succ t ih =>
    intro m hm
    let m' : Mem := { m with uN := List.replicate t true, tmp := true :: m.tmp,
                             outRev := (emitBits (!gIdx) (List.replicate a bit)).reverse ++ m.outRev }
    have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
        some (cfg (.segStep gIdx b k ⟨0, by omega⟩) m'.toStk) := by
      rw [step_cfg]
      simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hm,
        List.replicate_succ, List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons,
        update_uN, update_tmp, stepAux_pushRep, update_outRev]
      rfl
    obtain ⟨hrest⟩ := ih m' rfl
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext tp; cases tp <;> try rfl
    · simp only [Mem.toStk, m', List.replicate_succ', List.append_assoc]; rfl
    · simp only [Mem.toStk, m', ← List.append_assoc, ← List.reverse_append, ← emitBits_append,
        List.replicate_append_replicate]
      have hmul : a + (a * t + c) = a * (t + 1) + c := by ring
      rw [hmul]

lemma evals_seg_diag_loop (gIdx : Bool) (b : Fin 10) (k : Fin 8) (isAft : Bool)
    (hseg : (blkSegs b)[k.val]? = some .diag) :
    ∀ (t : ℕ) (m : Mem), (if isAft then m.iAft else m.iBef) = List.replicate t true →
      Nonempty (EvalsToInTime machine.step
        (cfg (.segStep gIdx b k (if isAft then ⟨2, by omega⟩ else ⟨0, by omega⟩)) m.toStk)
        (some (cfg (.segStep gIdx b k (if isAft then ⟨3, by omega⟩ else ⟨1, by omega⟩))
          (if isAft then
            { m with iAft := [], tmp := List.replicate t true ++ m.tmp,
                     outRev := (emitBits (!gIdx) (List.replicate t true)).reverse ++ m.outRev }
           else
            { m with iBef := [], tmp := List.replicate t true ++ m.tmp,
                     outRev := (emitBits (!gIdx) (List.replicate t true ++ [false])).reverse ++ m.outRev }).toStk))
        (t + 1)) := by
  intro t
  induction t with
  | zero =>
    intro m hm
    cases isAft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
      have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
          some (cfg (.segStep gIdx b k ⟨1, by omega⟩)
            { m with outRev := (emitBits (!gIdx) [false]).reverse ++ m.outRev }.toStk) := by
        rw [step_cfg]
        simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hm,
          List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte, stepAux_pushOut, update_outRev]
        rfl
      refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
      congr 1; funext tp; cases tp <;> simp [hm]
    · simp only [↓reduceIte] at hm ⊢
      have hstep : machine.step (cfg (.segStep gIdx b k ⟨2, by omega⟩) m.toStk) =
          some (cfg (.segStep gIdx b k ⟨3, by omega⟩) m.toStk) := by
        rw [step_cfg]
        simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hm,
          List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rfl
      refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
      congr 1; funext tp; cases tp <;> simp [hm, emitBits_nil]
  | succ t ih =>
    intro m hm
    cases isAft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
      let m' : Mem := { m with iBef := List.replicate t true, tmp := true :: m.tmp,
                               outRev := (emitBits (!gIdx) [true]).reverse ++ m.outRev }
      have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
          some (cfg (.segStep gIdx b k ⟨0, by omega⟩) m'.toStk) := by
        rw [step_cfg]
        simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hm,
          List.replicate_succ, List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons,
          update_iBef, update_tmp, stepAux_pushOut, update_outRev]
        rfl
      obtain ⟨hrest⟩ := ih m' rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at hrest
      refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
      congr 1; funext tp; cases tp <;> try rfl
      · simp only [Mem.toStk, m', List.replicate_succ', List.append_assoc]; rfl
      · simp only [Mem.toStk, m', ← List.append_assoc, ← List.reverse_append, ← emitBits_append,
          List.replicate_succ, List.cons_append, List.nil_append]
    · simp only [↓reduceIte] at hm ⊢
      let m' : Mem := { m with iAft := List.replicate t true, tmp := true :: m.tmp,
                               outRev := (emitBits (!gIdx) [true]).reverse ++ m.outRev }
      have hstep : machine.step (cfg (.segStep gIdx b k ⟨2, by omega⟩) m.toStk) =
          some (cfg (.segStep gIdx b k ⟨2, by omega⟩) m'.toStk) := by
        rw [step_cfg]
        simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hm,
          List.replicate_succ, List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons,
          update_iAft, update_tmp, stepAux_pushOut, update_outRev]
        rfl
      obtain ⟨hrest⟩ := ih m' rfl
      simp only [↓reduceIte] at hrest
      refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
      congr 1; funext tp; cases tp <;> try rfl
      · simp only [Mem.toStk, m', List.replicate_succ', List.append_assoc]; rfl
      · simp only [Mem.toStk, m', ← List.append_assoc, ← List.reverse_append, ← emitBits_append,
          List.replicate_succ, List.cons_append, List.nil_append]

lemma evals_seg_matRaw_loop (gIdx : Bool) (b : Fin 10) (k : Fin 8)
    (hseg : (blkSegs b)[k.val]? = some .matRaw) :
    ∀ (xs : List Bool) (m : Mem), m.rowFwd = xs →
      Nonempty (EvalsToInTime machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk)
        (some (cfg (.segStep gIdx b k ⟨1, by omega⟩)
          { m with rowFwd := [], rowTmp := xs.reverse ++ m.rowTmp,
                   outRev := (emitBits (!gIdx) xs).reverse ++ m.outRev }.toStk))
        (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro m hm
    have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
        some (cfg (.segStep gIdx b k ⟨1, by omega⟩) m.toStk) := by
      rw [step_cfg]
      simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hm,
        List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp; cases tp <;> simp [hm, emitBits_nil]
  | cons x t ih =>
    intro m hm
    let m' : Mem := { m with rowFwd := t, rowTmp := x :: m.rowTmp,
                             outRev := (emitBits (!gIdx) [x]).reverse ++ m.outRev }
    have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
        some (cfg (.segStep gIdx b k ⟨0, by omega⟩) m'.toStk) := by
      rw [step_cfg]
      simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hm,
        List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons, Option.getD_some,
        id_eq, update_rowFwd, update_rowTmp, stepAux_pushOut, update_outRev]
      rfl
    obtain ⟨hrest⟩ := ih m' rfl
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext tp; cases tp <;> try rfl
    · simp only [Mem.toStk, m', List.reverse_cons, List.append_assoc]; rfl
    · simp only [Mem.toStk, m', ← List.append_assoc, ← List.reverse_append, ← emitBits_append,
        List.cons_append, List.nil_append]

lemma evals_seg_matNeg_loop (gIdx : Bool) (b : Fin 10) (k : Fin 8) (isAft : Bool)
    (hseg : (blkSegs b)[k.val]? = some .matNeg) :
    ∀ (xs rest : List Bool) (m : Mem),
      (if isAft then m.iAft else m.iBef) = List.replicate xs.length true →
      m.rowFwd = xs ++ rest →
      Nonempty (EvalsToInTime machine.step
        (cfg (.segStep gIdx b k (if isAft then ⟨2, by omega⟩ else ⟨0, by omega⟩)) m.toStk)
        (some (cfg (.segStep gIdx b k (if isAft then ⟨3, by omega⟩ else ⟨1, by omega⟩))
          (if isAft then
            { m with iAft := [], tmp := List.replicate xs.length true ++ m.tmp,
                     rowFwd := rest, rowTmp := xs.reverse ++ m.rowTmp,
                     outRev := (emitBits (!gIdx) (xs.map (!·))).reverse ++ m.outRev }
           else
            { m with iBef := [], tmp := List.replicate xs.length true ++ m.tmp,
                     rowFwd := rest, rowTmp := xs.reverse ++ m.rowTmp,
                     outRev := (emitBits (!gIdx) (xs.map (!·))).reverse ++ m.outRev }).toStk))
        (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro rest m hcnt hrow
    cases isAft
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.replicate_zero,
        List.nil_append, List.reverse_nil, List.map_nil, emitBits_nil] at hcnt hrow ⊢
      have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
          some (cfg (.segStep gIdx b k ⟨1, by omega⟩) m.toStk) := by
        rw [step_cfg]
        simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hcnt,
          List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rfl
      refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
      congr 1; funext tp; cases tp <;> simp [hcnt, hrow]
    · simp only [↓reduceIte, List.length_nil, List.replicate_zero,
        List.nil_append, List.reverse_nil, List.map_nil, emitBits_nil] at hcnt hrow ⊢
      have hstep : machine.step (cfg (.segStep gIdx b k ⟨2, by omega⟩) m.toStk) =
          some (cfg (.segStep gIdx b k ⟨3, by omega⟩) m.toStk) := by
        rw [step_cfg]
        simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hcnt,
          List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rfl
      refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
      congr 1; funext tp; cases tp <;> simp [hcnt, hrow]
  | cons x t ih =>
    intro rest m hcnt hrow
    cases isAft
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.replicate_succ,
        List.cons_append] at hcnt hrow ⊢
      let m' : Mem := { m with iBef := List.replicate t.length true, tmp := true :: m.tmp,
                               rowFwd := t ++ rest, rowTmp := x :: m.rowTmp,
                               outRev := (emitBits (!gIdx) [!x]).reverse ++ m.outRev }
      have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
          some (cfg (.segStep gIdx b k ⟨0, by omega⟩) m'.toStk) := by
        rw [step_cfg]
        simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hcnt, hrow,
          List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons, Option.getD_some,
          id_eq, update_iBef, update_tmp, update_rowFwd, update_rowTmp, stepAux_pushOut, update_outRev]
        rfl
      obtain ⟨hrest⟩ := ih rest m' rfl rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at hrest
      refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
      congr 1; funext tp; cases tp <;> try rfl
      · simp only [Mem.toStk, m', List.reverse_cons, List.append_assoc]; rfl
      · simp only [Mem.toStk, m']
        rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ', List.replicate_succ, List.cons_append]
      · simp only [Mem.toStk, m', ← List.append_assoc, ← List.reverse_append, ← emitBits_append,
          List.map_cons, List.cons_append, List.nil_append]
    · simp only [↓reduceIte, List.length_cons, List.replicate_succ, List.cons_append] at hcnt hrow ⊢
      let m' : Mem := { m with iAft := List.replicate t.length true, tmp := true :: m.tmp,
                               rowFwd := t ++ rest, rowTmp := x :: m.rowTmp,
                               outRev := (emitBits (!gIdx) [!x]).reverse ++ m.outRev }
      have hstep : machine.step (cfg (.segStep gIdx b k ⟨2, by omega⟩) m.toStk) =
          some (cfg (.segStep gIdx b k ⟨2, by omega⟩) m'.toStk) := by
        rw [step_cfg]
        simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, hcnt, hrow,
          List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons, Option.getD_some,
          id_eq, update_iAft, update_tmp, update_rowFwd, update_rowTmp, stepAux_pushOut, update_outRev]
        rfl
      obtain ⟨hrest⟩ := ih rest m' rfl rfl
      simp only [↓reduceIte] at hrest
      refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
      congr 1; funext tp; cases tp <;> try rfl
      · simp only [Mem.toStk, m', List.reverse_cons, List.append_assoc]; rfl
      · simp only [Mem.toStk, m']
        rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ', List.replicate_succ, List.cons_append]
      · simp only [Mem.toStk, m', ← List.append_assoc, ← List.reverse_append, ← emitBits_append,
          List.map_cons, List.cons_append, List.nil_append]

lemma evals_seg_matNeg_mid (gIdx : Bool) (b : Fin 10) (k : Fin 8)
    (hseg : (blkSegs b)[k.val]? = some .matNeg) :
    ∀ (t : ℕ) (mid : Bool) (rest : List Bool) (m : Mem),
      m.tmp = List.replicate t true → m.rowFwd = mid :: rest →
      Nonempty (EvalsToInTime machine.step (cfg (.segStep gIdx b k ⟨1, by omega⟩) m.toStk)
        (some (cfg (.segStep gIdx b k ⟨2, by omega⟩)
          { m with tmp := [], iBef := List.replicate t true ++ m.iBef,
                   rowFwd := rest, rowTmp := mid :: m.rowTmp,
                   outRev := (emitBits (!gIdx) [false]).reverse ++ m.outRev }.toStk))
        (t + 1)) := by
  intro t
  induction t with
  | zero =>
    intro mid rest m htmp hrow
    have hstep : machine.step (cfg (.segStep gIdx b k ⟨1, by omega⟩) m.toStk) =
        some (cfg (.segStep gIdx b k ⟨2, by omega⟩)
          { m with rowFwd := rest, rowTmp := mid :: m.rowTmp,
                   outRev := (emitBits (!gIdx) [false]).reverse ++ m.outRev }.toStk) := by
      rw [step_cfg]
      simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, htmp, hrow,
        List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, id_eq, update_rowFwd, update_rowTmp,
        stepAux_pushOut, update_outRev]
      rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp; cases tp <;> simp [htmp]
  | succ t ih =>
    intro mid rest m htmp hrow
    have hstep : machine.step (cfg (.segStep gIdx b k ⟨1, by omega⟩) m.toStk) =
        some (cfg (.segStep gIdx b k ⟨1, by omega⟩)
          { m with tmp := List.replicate t true, iBef := true :: m.iBef }.toStk) := by
      rw [step_cfg]
      simp only [program, segProgram, hseg, more, jump, TM2.stepAux, Mem.toStk, htmp,
        List.replicate_succ, List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons,
        Option.getD_some, id_eq, update_tmp, update_iBef]
      rfl
    obtain ⟨hrest⟩ := ih mid rest { m with tmp := List.replicate t true, iBef := true :: m.iBef } rfl hrow
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext tp; cases tp <;> try rfl
    simp only [Mem.toStk, List.replicate_succ', List.append_assoc]; rfl

lemma evals_seg (gIdx : Bool) (b : Fin 10) (k : Fin 8) (n i aft : ℕ) (row : List Bool) (m : Mem)
    (huN : m.uN = List.replicate n true)
    (hiBef : m.iBef = List.replicate i true)
    (hiAft : m.iAft = List.replicate aft true)
    (hrowFwd : m.rowFwd = row)
    (hrowTmp : m.rowTmp = [])
    (htmp : m.tmp = [])
    (hrowLen : (blkSegs b)[k.val]? = some .matNeg → row.length = i + 1 + aft) :
    Nonempty (EvalsToInTime machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk)
      (some (cfg (match (blkSegs b)[k.val]? with | none => .rowEnd gIdx b | some _ => nextSeg gIdx b k)
        { m with outRev := (match (blkSegs b)[k.val]? with
          | none => m.outRev
          | some s => (emitBits (!gIdx) (evalSeg n i aft row s)).reverse ++ m.outRev) }.toStk))
      (2 * n + 2 * i + 2 * aft + 2 * row.length + 10)) := by
  cases hseg : (blkSegs b)[k.val]? with
  | none =>
    have hstep : machine.step (cfg (.segStep gIdx b k ⟨0, by omega⟩) m.toStk) =
        some (cfg (.rowEnd gIdx b) m.toStk) := by
      rw [step_cfg]; simp [program, segProgram, hseg, jump, TM2.stepAux]; rfl
    exact ⟨evalsMono (evalsStep machine.step hstep) (by omega)⟩
  | some s =>
    cases s with
    | lin a c bit =>
      obtain ⟨h1⟩ := evals_seg_lin_loop gIdx b k a c bit hseg n m huN
      obtain ⟨h2⟩ := evals_moveLoop (self := .segStep gIdx b k ⟨1, by omega⟩) (next := nextSeg gIdx b k)
        (kSrc := .tmp) (kDst := .uN) (by decide) (by simp [program, segProgram, hseg])
        (List.replicate n true)
        { m with uN := [], tmp := List.replicate n true ++ m.tmp,
                 outRev := (emitBits (!gIdx) (List.replicate (a * n + c) bit)).reverse ++ m.outRev }.toStk
        (by simp [htmp])
      refine ⟨evalsCast (evalsMono (evalsTrans h1 h2) (by simp; omega)) ?_⟩
      congr 1; funext tp; cases tp <;> simp [evalSeg, huN, htmp]
    | diag =>
      obtain ⟨h1⟩ := evals_seg_diag_loop gIdx b k false hseg i m hiBef
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨h2⟩ := evals_moveLoop (self := .segStep gIdx b k ⟨1, by omega⟩)
        (next := .segStep gIdx b k ⟨2, by omega⟩) (kSrc := .tmp) (kDst := .iBef)
        (by decide) (by simp [program, segProgram, hseg]) (List.replicate i true)
        { m with iBef := [], tmp := List.replicate i true ++ m.tmp,
                 outRev := (emitBits (!gIdx) (List.replicate i true ++ [false])).reverse ++ m.outRev }.toStk
        (by simp [htmp])
      have h2' : EvalsToInTime machine.step
          (cfg (.segStep gIdx b k ⟨1, by omega⟩)
            { m with iBef := [], tmp := List.replicate i true ++ m.tmp,
                     outRev := (emitBits (!gIdx) (List.replicate i true ++ [false])).reverse ++ m.outRev }.toStk)
          (some (cfg (.segStep gIdx b k ⟨2, by omega⟩)
            { m with iBef := List.replicate i true, tmp := [],
                     outRev := (emitBits (!gIdx) (List.replicate i true ++ [false])).reverse ++ m.outRev }.toStk))
          (i + 1) := by
        refine evalsCast (evalsMono h2 (by simp)) ?_
        congr 1; funext tp; cases tp <;> simp [htmp]
      obtain ⟨h3⟩ := evals_seg_diag_loop gIdx b k true hseg aft
        { m with iBef := List.replicate i true, tmp := [],
                 outRev := (emitBits (!gIdx) (List.replicate i true ++ [false])).reverse ++ m.outRev } hiAft
      simp only [↓reduceIte] at h3
      obtain ⟨h4⟩ := evals_moveLoop (self := .segStep gIdx b k ⟨3, by omega⟩) (next := nextSeg gIdx b k)
        (kSrc := .tmp) (kDst := .iAft) (by decide) (by simp [program, segProgram, hseg])
        (List.replicate aft true)
        { m with iBef := List.replicate i true, iAft := [], tmp := List.replicate aft true ++ [],
                 outRev := (emitBits (!gIdx) (List.replicate aft true)).reverse ++
                   ((emitBits (!gIdx) (List.replicate i true ++ [false])).reverse ++ m.outRev) }.toStk
        (by simp)
      refine ⟨evalsCast (evalsMono (evalsTrans h1 (evalsTrans h2' (evalsTrans h3 h4))) (by simp; omega)) ?_⟩
      congr 1; funext tp; cases tp <;> try simp [hiBef, hiAft, htmp]
      simp only [Mem.toStk, evalSeg, ← List.append_assoc, ← List.reverse_append, ← emitBits_append]
    | matRaw =>
      obtain ⟨h1⟩ := evals_seg_matRaw_loop gIdx b k hseg row m hrowFwd
      obtain ⟨h2⟩ := evals_moveLoop (self := .segStep gIdx b k ⟨1, by omega⟩) (next := nextSeg gIdx b k)
        (kSrc := .rowTmp) (kDst := .rowFwd) (by decide) (by simp [program, segProgram, hseg])
        row.reverse
        { m with rowFwd := [], rowTmp := row.reverse ++ m.rowTmp,
                 outRev := (emitBits (!gIdx) row).reverse ++ m.outRev }.toStk
        (by simp [hrowTmp])
      refine ⟨evalsCast (evalsMono (evalsTrans h1 h2) (by simp; omega)) ?_⟩
      congr 1; funext tp; cases tp <;> simp [evalSeg, hrowFwd, hrowTmp]
    | matNeg =>
      have hlen := hrowLen hseg
      have hiLt : i < row.length := by omega
      let mid : Bool := row[i]'hiLt
      have hsplit : row = row.take i ++ (mid :: row.drop (i + 1)) := by
        have h1 := List.take_append_drop i row
        have h2 : row.drop i = mid :: row.drop (i + 1) := List.drop_eq_getElem_cons hiLt
        rw [h2] at h1; exact h1.symm
      have htakeLen : (row.take i).length = i := by simp; omega
      have hdropLen : (row.drop (i + 1)).length = aft := by simp; omega
      obtain ⟨h1⟩ := evals_seg_matNeg_loop gIdx b k false hseg (row.take i) (mid :: row.drop (i + 1)) m
        (by simp [hiBef, htakeLen]) (by rw [hrowFwd, ← hsplit])
      simp only [Bool.false_eq_true, ↓reduceIte, htakeLen] at h1
      obtain ⟨h2⟩ := evals_seg_matNeg_mid gIdx b k hseg i mid (row.drop (i + 1))
        { m with iBef := [], tmp := List.replicate i true ++ m.tmp,
                 rowFwd := mid :: row.drop (i + 1), rowTmp := (row.take i).reverse ++ m.rowTmp,
                 outRev := (emitBits (!gIdx) ((row.take i).map (!·))).reverse ++ m.outRev }
        (by simp [htmp]) rfl
      obtain ⟨h3⟩ := evals_seg_matNeg_loop gIdx b k true hseg (row.drop (i + 1)) []
        { m with iBef := List.replicate i true ++ [], tmp := [],
                 rowFwd := row.drop (i + 1), rowTmp := mid :: ((row.take i).reverse ++ m.rowTmp),
                 outRev := (emitBits (!gIdx) [false]).reverse ++
                   ((emitBits (!gIdx) ((row.take i).map (!·))).reverse ++ m.outRev) }
        (by simp [hiAft, hdropLen]) (by simp)
      simp only [↓reduceIte, hdropLen] at h3
      obtain ⟨h4⟩ := evals_moveLoop (self := .segStep gIdx b k ⟨3, by omega⟩)
        (next := .segStep gIdx b k ⟨4, by omega⟩) (kSrc := .tmp) (kDst := .iAft)
        (by decide) (by simp [program, segProgram, hseg]) (List.replicate aft true)
        { m with iBef := List.replicate i true ++ [], iAft := [], tmp := List.replicate aft true ++ [],
                 rowFwd := [], rowTmp := (row.drop (i + 1)).reverse ++ (mid :: ((row.take i).reverse ++ m.rowTmp)),
                 outRev := (emitBits (!gIdx) ((row.drop (i + 1)).map (!·))).reverse ++
                   ((emitBits (!gIdx) [false]).reverse ++
                     ((emitBits (!gIdx) ((row.take i).map (!·))).reverse ++ m.outRev)) }.toStk
        (by simp)
      have hrowRev : (row.drop (i + 1)).reverse ++ (mid :: ((row.take i).reverse ++ m.rowTmp)) = row.reverse := by
        rw [hrowTmp, List.append_nil]
        conv_rhs => rw [hsplit]
        simp [List.reverse_append, List.append_assoc]
      have h4' : EvalsToInTime machine.step
          (cfg (.segStep gIdx b k ⟨3, by omega⟩)
            { m with iBef := List.replicate i true ++ [], iAft := [], tmp := List.replicate aft true ++ [],
                     rowFwd := [], rowTmp := (row.drop (i + 1)).reverse ++ (mid :: ((row.take i).reverse ++ m.rowTmp)),
                     outRev := (emitBits (!gIdx) ((row.drop (i + 1)).map (!·))).reverse ++
                       ((emitBits (!gIdx) [false]).reverse ++
                         ((emitBits (!gIdx) ((row.take i).map (!·))).reverse ++ m.outRev)) }.toStk)
          (some (cfg (.segStep gIdx b k ⟨4, by omega⟩)
            { m with iBef := List.replicate i true, iAft := List.replicate aft true, tmp := [],
                     rowFwd := [], rowTmp := row.reverse,
                     outRev := (emitBits (!gIdx) (evalSeg n i aft row .matNeg)).reverse ++ m.outRev }.toStk))
          (aft + 1) := by
        refine evalsCast (evalsMono h4 (by simp)) ?_
        congr 1; funext tp; cases tp <;> try (simp [hrowRev]; done)
        simp only [Mem.toStk, Function.update_apply, reduceCtorEq, ↓reduceIte, evalSeg]
        simp only [← List.append_assoc, ← List.reverse_append, ← emitBits_append]
      obtain ⟨h5⟩ := evals_moveLoop (self := .segStep gIdx b k ⟨4, by omega⟩) (next := nextSeg gIdx b k)
        (kSrc := .rowTmp) (kDst := .rowFwd) (by decide) (by simp [program, segProgram, hseg])
        row.reverse
        { m with iBef := List.replicate i true, iAft := List.replicate aft true, tmp := [],
                 rowFwd := [], rowTmp := row.reverse,
                 outRev := (emitBits (!gIdx) (evalSeg n i aft row .matNeg)).reverse ++ m.outRev }.toStk rfl
      refine ⟨evalsCast (evalsMono (evalsTrans h1 (evalsTrans h2 (evalsTrans h3 (evalsTrans h4' h5))))
        (by simp [htakeLen, hdropLen]; omega)) ?_⟩
      congr 1; funext tp; cases tp <;> simp [hiBef, hiAft, hrowFwd, hrowTmp, htmp]

lemma evals_segs (gIdx : Bool) (b : Fin 10) (n i aft : ℕ) (row : List Bool) :
    ∀ (k : ℕ) (hk : k < 8) (m : Mem),
      m.uN = List.replicate n true →
      m.iBef = List.replicate i true →
      m.iAft = List.replicate aft true →
      m.rowFwd = row →
      m.rowTmp = [] →
      m.tmp = [] →
      (b.val = 0 ∨ b.val = 5 → row.length = i + 1 + aft) →
      Nonempty (EvalsToInTime machine.step (cfg (.segStep gIdx b ⟨k, hk⟩ ⟨0, by omega⟩) m.toStk)
        (some (cfg (.rowEnd gIdx b)
          { m with outRev := (emitBits (!gIdx) (evalSegs n i aft row ((blkSegs b).drop k))).reverse ++ m.outRev }.toStk))
        ((8 - k) * (2 * n + 2 * i + 2 * aft + 2 * row.length + 10))) := by
  intro k hk
  induction hrem : 8 - k generalizing k with
  | zero => omega
  | succ r ih =>
    intro m huN hiBef hiAft hrowFwd hrowTmp htmp hrowLen
    have hmatNeg : (blkSegs b)[k]? = some .matNeg → row.length = i + 1 + aft := by
      intro hseg
      have hb : b.val = 0 ∨ b.val = 5 := by
        fin_cases b <;> simp [blkSegs] at hseg ⊢
        all_goals (exfalso; rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp at hseg)
      exact hrowLen hb
    obtain ⟨h1⟩ := evals_seg gIdx b ⟨k, hk⟩ n i aft row m huN hiBef hiAft hrowFwd hrowTmp htmp hmatNeg
    cases hseg : (blkSegs b)[k]? with
    | none =>
      rw [hseg] at h1
      have hge : (blkSegs b).length ≤ k := by
        by_contra hlt; push_neg at hlt; simp [List.getElem?_eq_getElem hlt] at hseg
      have hdrop : (blkSegs b).drop k = [] := List.drop_eq_nil_of_le hge
      refine ⟨evalsCast (evalsMono h1 (by rw [Nat.succ_mul r]; omega)) ?_⟩
      congr 1; funext tp; cases tp <;> simp [hdrop, evalSegs, emitBits_nil]
    | some s =>
      rw [hseg] at h1
      have hlt : k < (blkSegs b).length := by
        by_contra hge; push_neg at hge; simp [List.getElem?_eq_none hge] at hseg
      have hdrop : (blkSegs b).drop k = s :: (blkSegs b).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
        have hget : (blkSegs b)[k]'hlt = s := by simpa [List.getElem?_eq_getElem hlt] using hseg
        rw [hget]
      by_cases hk1 : k + 1 < 8
      · have hnxt : nextSeg gIdx b ⟨k, hk⟩ = .segStep gIdx b ⟨k + 1, hk1⟩ ⟨0, by omega⟩ := by
          simp [nextSeg, hk1]
        rw [hnxt] at h1
        obtain ⟨h2⟩ := ih (k + 1) hk1 (by omega)
          { m with outRev := (emitBits (!gIdx) (evalSeg n i aft row s)).reverse ++ m.outRev }
          huN hiBef hiAft hrowFwd hrowTmp htmp hrowLen
        refine ⟨evalsCast (evalsMono (evalsTrans h1 h2) (by rw [Nat.succ_mul r]; omega)) ?_⟩
        congr 1; funext tp; cases tp <;> try rfl
        simp only [Mem.toStk, hdrop, evalSegs, List.flatMap_cons, emitBits_append,
          List.reverse_append, List.append_assoc]
      · have hnxt : nextSeg gIdx b ⟨k, hk⟩ = .rowEnd gIdx b := by simp [nextSeg, hk1]
        rw [hnxt] at h1
        have hlen8 : (blkSegs b).length ≤ 8 := by fin_cases b <;> decide
        have hdrop2 : (blkSegs b).drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
        refine ⟨evalsCast (evalsMono h1 (by rw [Nat.succ_mul r]; omega)) ?_⟩
        congr 1; funext tp; cases tp <;> try rfl
        simp only [Mem.toStk, hdrop, hdrop2, evalSegs, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]

lemma evals_loadRow_loop (gIdx : Bool) (b : Fin 10) :
    ∀ (xs rest : List Bool) (m : Mem),
      m.uN = List.replicate xs.length true →
      m.toStk (matTape gIdx) = xs ++ rest →
      Nonempty (EvalsToInTime machine.step (cfg (.loadRow gIdx b) m.toStk)
        (some (cfg (.loadRowRest gIdx b)
          (Function.update
            { m with uN := [], tmp := List.replicate xs.length true ++ m.tmp,
                     rowTmp := xs.reverse ++ m.rowTmp, matSave := xs.reverse ++ m.matSave }.toStk
            (matTape gIdx) rest)))
        (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro rest m huN hmat
    have hstep : machine.step (cfg (.loadRow gIdx b) m.toStk) = some (cfg (.loadRowRest gIdx b) m.toStk) := by
      rw [step_cfg]
      simp only [program, more, jump, TM2.stepAux, Mem.toStk, huN, List.length_nil,
        List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp
    by_cases ht : tp = matTape gIdx
    · subst ht; simpa [Function.update_self] using hmat
    · cases tp <;> simp [ht, huN]
  | cons x t ih =>
    intro rest m huN hmat
    have hstep : machine.step (cfg (.loadRow gIdx b) m.toStk) =
        some (cfg (.loadRow gIdx b)
          (Function.update
            { m with uN := List.replicate t.length true, tmp := true :: m.tmp,
                     rowTmp := x :: m.rowTmp, matSave := x :: m.matSave }.toStk
            (matTape gIdx) (t ++ rest))) := by
      rw [step_cfg]
      cases gIdx
      · simp only [program, more, jump, TM2.stepAux, Mem.toStk, matTape, huN, List.length_cons,
          List.replicate_succ, List.head?_cons, Option.isSome_some, id_eq, cond_true, List.tail_cons,
          update_uN, update_tmp, update_rowTmp, update_matSave]
        have hmt : m.pA = x :: (t ++ rest) := by simpa [matTape] using hmat
        simp only [hmt, List.head?_cons, List.tail_cons, Option.getD_some, id_eq]
        congr 1; congr 1; funext tp; cases tp <;> simp [Function.update_apply, matTape]
      · simp only [program, more, jump, TM2.stepAux, Mem.toStk, matTape, huN, List.length_cons,
          List.replicate_succ, List.head?_cons, Option.isSome_some, id_eq, cond_true, List.tail_cons,
          update_uN, update_tmp, update_rowTmp, update_matSave]
        have hmt : m.src = x :: (t ++ rest) := by simpa [matTape] using hmat
        simp only [hmt, List.head?_cons, List.tail_cons, Option.getD_some, id_eq]
        congr 1; congr 1; funext tp; cases tp <;> simp [Function.update_apply, matTape]
    let m1 : Mem := if gIdx then
      { m with src := t ++ rest, uN := List.replicate t.length true, tmp := true :: m.tmp,
               rowTmp := x :: m.rowTmp, matSave := x :: m.matSave }
      else
      { m with pA := t ++ rest, uN := List.replicate t.length true, tmp := true :: m.tmp,
               rowTmp := x :: m.rowTmp, matSave := x :: m.matSave }
    have hm1_eq : m1.toStk = Function.update
        { m with uN := List.replicate t.length true, tmp := true :: m.tmp,
                 rowTmp := x :: m.rowTmp, matSave := x :: m.matSave }.toStk
        (matTape gIdx) (t ++ rest) := by
      funext tp; cases gIdx <;> cases tp <;> rfl
    rw [← hm1_eq] at hstep
    obtain ⟨hrest⟩ := ih rest m1 (by cases gIdx <;> rfl) (by cases gIdx <;> rfl)
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext tp
    cases gIdx <;> cases tp <;> simp [m1, matTape, List.replicate_succ', List.reverse_cons, List.append_assoc]

lemma evals_rowEnd (gIdx : Bool) (b : Fin 10) :
    ∀ (xs : List Bool) (m : Mem), m.rowFwd = xs →
      Nonempty (EvalsToInTime machine.step (cfg (.rowEnd gIdx b) m.toStk)
        (some (cfg (.rowStart gIdx b) { m with rowFwd := [], iBef := true :: m.iBef }.toStk))
        (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro m hm
    have hstep : machine.step (cfg (.rowEnd gIdx b) m.toStk) =
        some (cfg (.rowStart gIdx b) { m with iBef := true :: m.iBef }.toStk) := by
      rw [step_cfg]; simp [program, more, jump, TM2.stepAux, hm]; rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp; cases tp <;> simp [hm]
  | cons x t ih =>
    intro m hm
    have hstep : machine.step (cfg (.rowEnd gIdx b) m.toStk) =
        some (cfg (.rowEnd gIdx b) { m with rowFwd := t }.toStk) := by
      rw [step_cfg]; simp [program, more, jump, TM2.stepAux, hm]; rfl
    obtain ⟨hrest⟩ := ih { m with rowFwd := t } rfl
    exact ⟨evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by simp; omega)⟩

def nextBlkPhase (gIdx : Bool) (b : Fin 10) : Phase :=
  if b.val = 0 then .restoreMat gIdx
  else if h : b.val + 1 < 10 then .blkInit gIdx ⟨b.val + 1, h⟩
  else .graphDone1 gIdx

lemma evals_blkClearIBef (gIdx : Bool) (b : Fin 10) :
    ∀ (t : ℕ) (m : Mem), m.iBef = List.replicate t true →
      Nonempty (EvalsToInTime machine.step (cfg (.blkClearIBef gIdx b) m.toStk)
        (some (cfg (nextBlkPhase gIdx b) { m with iBef := [] }.toStk)) (t + 1)) := by
  intro t
  induction t with
  | zero =>
    intro m hm
    have hstep : machine.step (cfg (.blkClearIBef gIdx b) m.toStk) = some (cfg (nextBlkPhase gIdx b) m.toStk) := by
      rw [step_cfg]
      simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_zero,
        List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      unfold nextBlkPhase; split_ifs <;> rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp; cases tp <;> simp [hm]
  | succ t ih =>
    intro m hm
    have hstep : machine.step (cfg (.blkClearIBef gIdx b) m.toStk) =
        some (cfg (.blkClearIBef gIdx b) { m with iBef := List.replicate t true }.toStk) := by
      rw [step_cfg]; simp [program, more, jump, TM2.stepAux, hm, List.replicate_succ]; rfl
    obtain ⟨hrest⟩ := ih { m with iBef := List.replicate t true } rfl
    exact ⟨evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by omega)⟩

lemma evals_blkInit_loop (gIdx : Bool) (b : Fin 10) :
    ∀ (k : ℕ) (m : Mem), m.uN = List.replicate k true →
      Nonempty (EvalsToInTime machine.step (cfg (.blkInit gIdx b) m.toStk)
        (some (cfg (.blkInitRest gIdx b)
          { m with uN := [], tmp := List.replicate k true ++ m.tmp,
                   iAft := List.replicate ((blkCount b).1 * k + (blkCount b).2) true ++ m.iAft }.toStk))
        (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hstep : machine.step (cfg (.blkInit gIdx b) m.toStk) =
        some (cfg (.blkInitRest gIdx b) { m with iAft := List.replicate (blkCount b).2 true ++ m.iAft }.toStk) := by
      rw [step_cfg]
      simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_zero,
        List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, stepAux_pushTrues, update_iAft]
      rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp; cases tp <;> simp [hm]
  | succ k ih =>
    intro m hm
    let m' : Mem := { m with uN := List.replicate k true, tmp := true :: m.tmp,
                             iAft := List.replicate (blkCount b).1 true ++ m.iAft }
    have hstep : machine.step (cfg (.blkInit gIdx b) m.toStk) = some (cfg (.blkInit gIdx b) m'.toStk) := by
      rw [step_cfg]
      simp only [program, more, jump, TM2.stepAux, Mem.toStk, hm, List.replicate_succ,
        List.head?_cons, Option.isSome_some, ↓reduceIte, List.tail_cons, update_uN, update_tmp,
        stepAux_pushTrues, update_iAft]
      rfl
    obtain ⟨hrest⟩ := ih m' rfl
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext tp; cases tp <;> try rfl
    · simp only [Mem.toStk, m', ← List.append_assoc, List.replicate_append_replicate]
      have hmul : (blkCount b).1 * k + (blkCount b).2 + (blkCount b).1 = (blkCount b).1 * (k + 1) + (blkCount b).2 := by ring
      rw [hmul]
    · simp only [Mem.toStk, m', List.replicate_succ', List.append_assoc]; rfl

def matBits (n : ℕ) (A : Fin n → Fin n → Bool) : List Bool :=
  (List.finRange n).flatMap (fun i => (List.finRange n).map (A i))

lemma matBits_drop_cons (n : ℕ) (A : Fin n → Fin n → Bool) (i : ℕ) (hi : i < n) :
    ((List.finRange n).drop i).flatMap (fun r => (List.finRange n).map (A r)) =
      rowBits n A i ++ ((List.finRange n).drop (i + 1)).flatMap (fun r => (List.finRange n).map (A r)) := by
  rw [List.drop_eq_getElem_cons (by simp [hi]), List.flatMap_cons]
  simp [rowBits, hi]

def rowStepCost (n len : ℕ) : ℕ := 40 * n + 20 * len + 120

lemma evals_rowLoop (gIdx : Bool) (b : Fin 10) (n : ℕ) (A : Fin n → Fin n → Bool) :
    let len := (blkCount b).1 * n + (blkCount b).2
    ∀ (rem : ℕ) (hrem : rem ≤ len) (m : Mem),
      m.uN = List.replicate n true →
      m.iBef = List.replicate (len - rem) true →
      m.iAft = List.replicate rem true →
      m.rowTmp = [] →
      m.rowFwd = [] →
      m.tmp = [] →
      (b.val = 0 ∨ b.val = 5 →
        m.toStk (matTape gIdx) = ((List.finRange n).drop (len - rem)).flatMap (fun r => (List.finRange n).map (A r)) ∧
        m.matSave = (((List.finRange n).take (len - rem)).flatMap (fun r => (List.finRange n).map (A r))).reverse) →
      Nonempty (EvalsToInTime machine.step (cfg (.rowStart gIdx b) m.toStk)
        (some (cfg (.blkClearIBef gIdx b)
          (if b.val = 0 ∨ b.val = 5 then
            Function.update
              { m with iBef := List.replicate len true, iAft := [], matSave := (matBits n A).reverse,
                       outRev := (emitBits (!gIdx) (((List.finRange len).drop (len - rem)).flatMap fun (i : Fin len) =>
                         evalSegs n i.val (len - 1 - i.val) (rowBits n A i.val) (blkSegs b))).reverse ++ m.outRev }.toStk
              (matTape gIdx) []
           else
            { m with iBef := List.replicate len true, iAft := [],
                     outRev := (emitBits (!gIdx) (((List.finRange len).drop (len - rem)).flatMap fun (i : Fin len) =>
                       evalSegs n i.val (len - 1 - i.val) [] (blkSegs b))).reverse ++ m.outRev }.toStk)))
        (rem * rowStepCost n len + 1)) := by
  intro len rem
  induction rem with
  | zero =>
    intro hrem m huN hiBef hiAft hrowTmp hrowFwd htmp hmat
    have hdrop : (List.finRange len).drop (len - 0) = [] := by simp
    have hstep : machine.step (cfg (.rowStart gIdx b) m.toStk) = some (cfg (.blkClearIBef gIdx b) m.toStk) := by
      rw [step_cfg]
      simp only [program, more, jump, TM2.stepAux, Mem.toStk, hiAft, List.replicate_zero,
        List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp
    by_cases hA : b.val = 0 ∨ b.val = 5
    · have hlen : len = n := by dsimp [len]; rcases hA with h0 | h0 <;> simp [blkCount, h0]
      obtain ⟨hmt, hms⟩ := hmat hA
      rw [hlen] at hmt hms; simp only [Nat.sub_zero, List.drop_eq_nil_of_le (by simp : (List.finRange n).length ≤ n),
        List.take_of_length_le (by simp : (List.finRange n).length ≤ n)] at hmt hms
      simp only [hA, ↓reduceIte, hdrop, List.flatMap_nil, emitBits_nil, List.reverse_nil, List.nil_append]
      by_cases ht : tp = matTape gIdx
      · subst ht; rw [Function.update_self]; simpa using hmt
      · cases tp <;> simp [ht, hiBef, hiAft, hms, matBits]
    · simp only [hA, ↓reduceIte, hdrop, List.flatMap_nil, emitBits_nil, List.reverse_nil, List.nil_append]
      cases tp <;> simp [hiBef, hiAft]
  | succ rem ih =>
    intro hrem m huN hiBef hiAft hrowTmp hrowFwd htmp hmat
    set idx := len - (rem + 1)
    have hidxLt : idx < len := by omega
    have hidxSucc : len - rem = idx + 1 := by omega
    have haftEq : len - 1 - idx = rem := by omega
    have hdropCons : (List.finRange len).drop idx = ⟨idx, hidxLt⟩ :: (List.finRange len).drop (idx + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hidxLt])]; simp
    by_cases hA : b.val = 0 ∨ b.val = 5
    · have hlen : len = n := by dsimp [len]; rcases hA with h0 | h0 <;> simp [blkCount, h0]
      have hidxN : idx < n := by omega
      obtain ⟨hmt, hms⟩ := hmat hA
      have hstep1 : machine.step (cfg (.rowStart gIdx b) m.toStk) =
          some (cfg (.loadRow gIdx b) { m with iAft := List.replicate rem true }.toStk) := by
        rw [step_cfg]
        simp only [program, more, jump, TM2.stepAux, Mem.toStk, hiAft, List.replicate_succ,
          List.head?_cons, Option.isSome_some, cond_true, List.tail_cons, update_iAft, hA, ↓reduceIte]
        rfl
      let row := rowBits n A idx
      have hrowLen : row.length = n := by simp [row, rowBits, hidxN]
      have hmtSplit : ({ m with iAft := List.replicate rem true } : Mem).toStk (matTape gIdx) =
          row ++ ((List.finRange n).drop (idx + 1)).flatMap (fun r => (List.finRange n).map (A r)) := by
        have : ({ m with iAft := List.replicate rem true } : Mem).toStk (matTape gIdx) = m.toStk (matTape gIdx) := by
          cases gIdx <;> rfl
        rw [this, hmt, matBits_drop_cons n A idx hidxN]
      obtain ⟨h2⟩ := evals_loadRow_loop gIdx b row
        (((List.finRange n).drop (idx + 1)).flatMap (fun r => (List.finRange n).map (A r)))
        { m with iAft := List.replicate rem true } (by simp [huN, hrowLen]) hmtSplit
      let m2 : Mem := if gIdx then
        { m with src := ((List.finRange n).drop (idx + 1)).flatMap (fun r => (List.finRange n).map (A r)),
                 uN := [], iAft := List.replicate rem true, tmp := List.replicate n true,
                 rowTmp := row.reverse, matSave := row.reverse ++ m.matSave }
        else
        { m with pA := ((List.finRange n).drop (idx + 1)).flatMap (fun r => (List.finRange n).map (A r)),
                 uN := [], iAft := List.replicate rem true, tmp := List.replicate n true,
                 rowTmp := row.reverse, matSave := row.reverse ++ m.matSave }
      have h2' : EvalsToInTime machine.step (cfg (.loadRow gIdx b) { m with iAft := List.replicate rem true }.toStk)
          (some (cfg (.loadRowRest gIdx b) m2.toStk)) (n + 1) := by
        refine evalsCast (evalsMono h2 (by omega)) ?_
        congr 1; funext tp; cases gIdx <;> cases tp <;> simp [m2, matTape, htmp, hrowTmp, hrowLen]
      obtain ⟨h3⟩ := evals_moveLoop (self := .loadRowRest gIdx b) (next := .revRow gIdx b)
        (kSrc := .tmp) (kDst := .uN) (by decide) rfl (List.replicate n true) m2.toStk (by cases gIdx <;> rfl)
      let m3 : Mem := { m2 with uN := List.replicate n true, tmp := [] }
      have h3' : EvalsToInTime machine.step (cfg (.loadRowRest gIdx b) m2.toStk)
          (some (cfg (.revRow gIdx b) m3.toStk)) (n + 1) := by
        refine evalsCast (evalsMono h3 (by simp)) ?_
        congr 1; funext tp; cases gIdx <;> cases tp <;> simp [m2, m3]
      obtain ⟨h4⟩ := evals_moveLoop (self := .revRow gIdx b) (next := .segStep gIdx b ⟨0, by omega⟩ ⟨0, by omega⟩)
        (kSrc := .rowTmp) (kDst := .rowFwd) (by decide) rfl row.reverse m3.toStk (by cases gIdx <;> rfl)
      let m4 : Mem := { m3 with rowTmp := [], rowFwd := row }
      have h4' : EvalsToInTime machine.step (cfg (.revRow gIdx b) m3.toStk)
          (some (cfg (.segStep gIdx b ⟨0, by omega⟩ ⟨0, by omega⟩) m4.toStk)) (n + 1) := by
        refine evalsCast (evalsMono h4 (by simp [hrowLen])) ?_
        congr 1; funext tp; cases gIdx <;> cases tp <;> simp [m2, m3, m4, hrowFwd]
      obtain ⟨h5⟩ := evals_segs gIdx b n idx rem row 0 (by omega) m4
        rfl (by cases gIdx <;> exact hiBef) (by cases gIdx <;> rfl) rfl rfl rfl (fun _ => by omega)
      simp only [Nat.sub_zero, List.drop_zero] at h5
      let m5 : Mem := { m4 with outRev := (emitBits (!gIdx) (evalSegs n idx rem row (blkSegs b))).reverse ++ m4.outRev }
      obtain ⟨h6⟩ := evals_rowEnd gIdx b row m5 rfl
      let m6 : Mem := { m5 with rowFwd := [], iBef := List.replicate (idx + 1) true }
      have h6' : EvalsToInTime machine.step (cfg (.rowEnd gIdx b) m5.toStk)
          (some (cfg (.rowStart gIdx b) m6.toStk)) (n + 1) := by
        refine evalsCast (evalsMono h6 (by omega)) ?_
        congr 1; funext tp; cases gIdx <;> cases tp <;> simp [m2, m3, m4, m5, m6, hiBef, List.replicate_succ]
      have hmat6 : b.val = 0 ∨ b.val = 5 →
          m6.toStk (matTape gIdx) = ((List.finRange n).drop (len - rem)).flatMap (fun r => (List.finRange n).map (A r)) ∧
          m6.matSave = (((List.finRange n).take (len - rem)).flatMap (fun r => (List.finRange n).map (A r))).reverse := by
        intro _
        constructor
        · rw [hidxSucc]; cases gIdx <;> rfl
        · rw [hidxSucc]
          have htake : (List.finRange n).take (idx + 1) = (List.finRange n).take idx ++ [⟨idx, hidxN⟩] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hidxN])]; simp
          rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.reverse_append]
          cases gIdx <;> simp [m2, m3, m4, m5, m6, hms, row, rowBits, hidxN]
      obtain ⟨hrest⟩ := ih (by omega) m6 rfl (by rw [hidxSucc]) (by cases gIdx <;> rfl) rfl rfl rfl hmat6
      have htot := evalsTrans (evalsStep machine.step hstep1)
        (evalsTrans h2' (evalsTrans h3' (evalsTrans h4' (evalsTrans h5 (evalsTrans h6' hrest)))))
      refine ⟨evalsCast (evalsMono htot ?_) ?_⟩
      · simp only [rowStepCost, Nat.succ_mul]; omega
      · congr 1; funext tp
        have houtEq : (emitBits (!gIdx) (((List.finRange len).drop (len - rem)).flatMap fun i =>
              evalSegs n i.val (len - 1 - i.val) (rowBits n A i.val) (blkSegs b))).reverse ++
            ((emitBits (!gIdx) (evalSegs n idx rem row (blkSegs b))).reverse ++ m.outRev) =
            (emitBits (!gIdx) (((List.finRange len).drop idx).flatMap fun i =>
              evalSegs n i.val (len - 1 - i.val) (rowBits n A i.val) (blkSegs b))).reverse ++ m.outRev := by
          rw [hdropCons, List.flatMap_cons, emitBits_append, List.reverse_append, List.append_assoc, hidxSucc]
          dsimp only; rw [haftEq]
        simp only [hA, ↓reduceIte]
        by_cases ht : tp = matTape gIdx
        · subst ht; cases gIdx <;> simp [matTape]
        · cases gIdx <;> cases tp <;> try (simp [ht, matTape, m2, m3, m4, m5, m6, row, huN, hrowTmp, hrowFwd, htmp]; done)
          all_goals (dsimp only [Mem.toStk, m2, m3, m4, m5, m6]; rw [Function.update_of_ne ht]; exact houtEq)
    · have hstep1 : machine.step (cfg (.rowStart gIdx b) m.toStk) =
          some (cfg (.segStep gIdx b ⟨0, by omega⟩ ⟨0, by omega⟩) { m with iAft := List.replicate rem true }.toStk) := by
        rw [step_cfg]
        simp only [program, more, jump, TM2.stepAux, Mem.toStk, hiAft, List.replicate_succ,
          List.head?_cons, Option.isSome_some, cond_true, List.tail_cons, update_iAft, hA, ↓reduceIte]
        rfl
      obtain ⟨h5⟩ := evals_segs gIdx b n idx rem [] 0 (by omega) { m with iAft := List.replicate rem true }
        huN hiBef rfl hrowFwd hrowTmp htmp (fun h => absurd h hA)
      simp only [Nat.sub_zero, List.drop_zero, List.length_nil] at h5
      let m5 : Mem := { m with iAft := List.replicate rem true,
                               outRev := (emitBits (!gIdx) (evalSegs n idx rem [] (blkSegs b))).reverse ++ m.outRev }
      obtain ⟨h6⟩ := evals_rowEnd gIdx b [] m5 hrowFwd
      let m6 : Mem := { m5 with rowFwd := [], iBef := List.replicate (idx + 1) true }
      have h6' : EvalsToInTime machine.step (cfg (.rowEnd gIdx b) m5.toStk)
          (some (cfg (.rowStart gIdx b) m6.toStk)) 1 := by
        refine evalsCast h6 ?_
        congr 1; funext tp; cases tp <;> simp [m5, m6, hiBef, List.replicate_succ]
      obtain ⟨hrest⟩ := ih (by omega) m6 huN (by rw [hidxSucc]) rfl hrowTmp rfl htmp (fun h => absurd h hA)
      have htot := evalsTrans (evalsStep machine.step hstep1) (evalsTrans h5 (evalsTrans h6' hrest))
      refine ⟨evalsCast (evalsMono htot ?_) ?_⟩
      · simp only [rowStepCost, Nat.succ_mul]; omega
      · congr 1; funext tp
        have houtEq : (emitBits (!gIdx) (((List.finRange len).drop (len - rem)).flatMap fun i =>
              evalSegs n i.val (len - 1 - i.val) [] (blkSegs b))).reverse ++
            ((emitBits (!gIdx) (evalSegs n idx rem [] (blkSegs b))).reverse ++ m.outRev) =
            (emitBits (!gIdx) (((List.finRange len).drop idx).flatMap fun i =>
              evalSegs n i.val (len - 1 - i.val) [] (blkSegs b))).reverse ++ m.outRev := by
          rw [hdropCons, List.flatMap_cons, emitBits_append, List.reverse_append, List.append_assoc, hidxSucc]
          dsimp only; rw [haftEq]
        simp only [hA, ↓reduceIte]
        cases tp <;> try (simp [m5, m6, hrowFwd]; done)
        exact houtEq

lemma length_matBits (n : ℕ) (A : Fin n → Fin n → Bool) : (matBits n A).length = n * n := by
  unfold matBits
  rw [List.length_flatMap]
  have h : (List.finRange n).map (fun i => ((List.finRange n).map (A i)).length) = List.replicate n n := by
    apply List.ext_getElem <;> simp
  rw [h, List.sum_replicate, smul_eq_mul]

def blkStepCost (n : ℕ) : ℕ := 5000 * n * n + 20000 * n + 30000

lemma evals_blk (gIdx : Bool) (b : Fin 10) (n : ℕ) (A : Fin n → Fin n → Bool) (m : Mem)
    (huN : m.uN = List.replicate n true)
    (hiBef : m.iBef = []) (hiAft : m.iAft = [])
    (hrowTmp : m.rowTmp = []) (hrowFwd : m.rowFwd = []) (htmp : m.tmp = [])
    (hmat : b.val = 0 ∨ b.val = 5 → m.toStk (matTape gIdx) = matBits n A ∧ m.matSave = []) :
    Nonempty (EvalsToInTime machine.step (cfg (.blkInit gIdx b) m.toStk)
      (some (cfg (if h : b.val + 1 < 10 then .blkInit gIdx ⟨b.val + 1, h⟩ else .graphDone1 gIdx)
        (if b.val = 5 then
          Function.update
            { m with matSave := (matBits n A).reverse,
                     outRev := (emitBits (!gIdx) (blkMat n A b)).reverse ++ m.outRev }.toStk
            (matTape gIdx) []
         else
          { m with outRev := (emitBits (!gIdx) (blkMat n A b)).reverse ++ m.outRev }.toStk)))
      (blkStepCost n)) := by
  set len := (blkCount b).1 * n + (blkCount b).2
  have hlen_le : len ≤ 12 * n + 24 := by
    fin_cases b <;> simp only [len, blkCount] <;> omega
  obtain ⟨h1⟩ := evals_blkInit_loop gIdx b n m huN
  let m1 : Mem := { m with uN := [], tmp := List.replicate n true ++ m.tmp,
                           iAft := List.replicate len true ++ m.iAft }
  obtain ⟨h2⟩ := evals_moveLoop (self := .blkInitRest gIdx b) (next := .rowStart gIdx b)
    (kSrc := .tmp) (kDst := .uN) (by decide) rfl (List.replicate n true) m1.toStk (by simp [m1, htmp])
  let m2 : Mem := { m with uN := List.replicate n true, iAft := List.replicate len true, tmp := [] }
  have h2' : EvalsToInTime machine.step (cfg (.blkInitRest gIdx b) m1.toStk)
      (some (cfg (.rowStart gIdx b) m2.toStk)) (n + 1) := by
    refine evalsCast (evalsMono h2 (by simp)) ?_
    congr 1; funext tp; cases tp <;> simp [m1, m2, htmp, hiAft]
  obtain ⟨h3⟩ := evals_rowLoop gIdx b n A len le_rfl m2 rfl (by simp [m2, hiBef, len]) rfl hrowTmp hrowFwd rfl
    (by
      intro hA; obtain ⟨hmt, hms⟩ := hmat hA
      have hmt2 : m2.toStk (matTape gIdx) = m.toStk (matTape gIdx) := by cases gIdx <;> rfl
      rw [hmt2, hmt, hms]
      simp [matBits, len, Nat.sub_self])
  have hsub0 : (blkCount b).1 * n + (blkCount b).2 - len = 0 := Nat.sub_self _
  rw [hsub0, List.drop_zero] at h3
  have hblkEq : (if b.val = 0 ∨ b.val = 5 then
      ((List.finRange len).flatMap fun i => evalSegs n i.val (len - 1 - i.val) (rowBits n A i.val) (blkSegs b))
    else
      ((List.finRange len).flatMap fun i => evalSegs n i.val (len - 1 - i.val) [] (blkSegs b))) =
      blkMat n A b := by
    unfold blkMat; split_ifs with hA <;> simp [hA, len]
  by_cases h0 : b.val = 0
  · have hA : b.val = 0 ∨ b.val = 5 := Or.inl h0
    let m3 : Mem := if gIdx then
      { m with src := [], iBef := List.replicate len true, iAft := [], matSave := (matBits n A).reverse,
               outRev := (emitBits (!gIdx) (blkMat n A b)).reverse ++ m.outRev }
      else
      { m with pA := [], iBef := List.replicate len true, iAft := [], matSave := (matBits n A).reverse,
               outRev := (emitBits (!gIdx) (blkMat n A b)).reverse ++ m.outRev }
    have h3' : EvalsToInTime machine.step (cfg (.rowStart gIdx b) m2.toStk)
        (some (cfg (.blkClearIBef gIdx b) m3.toStk)) (len * rowStepCost n len + 1) := by
      refine evalsCast h3 ?_
      congr 1; funext tp
      simp only [hA, ↓reduceIte] at hblkEq ⊢
      dsimp only [len] at hblkEq ⊢
      rw [hblkEq]
      cases gIdx <;> cases tp <;> simp [m2, m3, matTape, huN, htmp, len]
    obtain ⟨h4⟩ := evals_blkClearIBef gIdx b len m3 (by cases gIdx <;> rfl)
    have hnxt0 : nextBlkPhase gIdx b = .restoreMat gIdx := by simp [nextBlkPhase, h0]
    rw [hnxt0] at h4
    obtain ⟨h5⟩ := evals_moveLoop (self := .restoreMat gIdx) (next := .blkInit gIdx ⟨1, by omega⟩)
      (kSrc := .matSave) (kDst := matTape gIdx) (by cases gIdx <;> decide) rfl
      (matBits n A).reverse ({ m3 with iBef := [] } : Mem).toStk (by cases gIdx <;> rfl)
    have hlt10 : b.val + 1 < 10 := by omega
    have hb1 : (⟨b.val + 1, hlt10⟩ : Fin 10) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hne5 : b.val ≠ 5 := by omega
    have hbound : (n + 1) + ((n + 1) + ((len * rowStepCost n len + 1) + ((len + 1) + ((matBits n A).reverse.length + 1)))) ≤ blkStepCost n := by
      rw [List.length_reverse, length_matBits]
      have hmul : len * rowStepCost n len ≤ (12 * n + 24) * (40 * n + 20 * (12 * n + 24) + 120) := by
        unfold rowStepCost; exact Nat.mul_le_mul hlen_le (by omega)
      have hexp : (12 * n + 24) * (40 * n + 20 * (12 * n + 24) + 120) = 3360 * (n * n) + 13920 * n + 14400 := by ring
      have hblk : blkStepCost n = 5000 * (n * n) + 20000 * n + 30000 := by unfold blkStepCost; ring
      omega
    obtain ⟨hmt, hms⟩ := hmat hA
    refine ⟨evalsCast (evalsMono (evalsTrans h1 (evalsTrans h2' (evalsTrans h3' (evalsTrans h4 h5)))) hbound) ?_⟩
    simp only [hlt10, ↓reduceDIte, hb1, hne5, ↓reduceIte]
    congr 1; funext tp
    cases gIdx <;> (dsimp only [matTape, Mem.toStk] at hmt; cases tp <;> (simp [m3, matTape, hmt, hms, hiBef, hiAft, Function.update]; try exact hmt.symm))
  · by_cases h5 : b.val = 5
    · have hA : b.val = 0 ∨ b.val = 5 := Or.inr h5
      let m3 : Mem := if gIdx then
        { m with src := [], iBef := List.replicate len true, iAft := [], matSave := (matBits n A).reverse,
                 outRev := (emitBits (!gIdx) (blkMat n A b)).reverse ++ m.outRev }
        else
        { m with pA := [], iBef := List.replicate len true, iAft := [], matSave := (matBits n A).reverse,
                 outRev := (emitBits (!gIdx) (blkMat n A b)).reverse ++ m.outRev }
      have h3' : EvalsToInTime machine.step (cfg (.rowStart gIdx b) m2.toStk)
          (some (cfg (.blkClearIBef gIdx b) m3.toStk)) (len * rowStepCost n len + 1) := by
        refine evalsCast h3 ?_
        congr 1; funext tp
        simp only [hA, ↓reduceIte] at hblkEq ⊢
        dsimp only [len] at hblkEq ⊢
        rw [hblkEq]
        cases gIdx <;> cases tp <;> simp [m2, m3, matTape, huN, htmp, len]
      obtain ⟨h4⟩ := evals_blkClearIBef gIdx b len m3 (by cases gIdx <;> rfl)
      have hlt10 : b.val + 1 < 10 := by omega
      have hnxt5 : nextBlkPhase gIdx b = .blkInit gIdx ⟨b.val + 1, hlt10⟩ := by simp [nextBlkPhase, h0, hlt10]
      rw [hnxt5] at h4
      have hbound : (n + 1) + ((n + 1) + ((len * rowStepCost n len + 1) + (len + 1))) ≤ blkStepCost n := by
        have hmul : len * rowStepCost n len ≤ (12 * n + 24) * (40 * n + 20 * (12 * n + 24) + 120) := by
          unfold rowStepCost; exact Nat.mul_le_mul hlen_le (by omega)
        have hexp : (12 * n + 24) * (40 * n + 20 * (12 * n + 24) + 120) = 3360 * (n * n) + 13920 * n + 14400 := by ring
        have hblk : blkStepCost n = 5000 * (n * n) + 20000 * n + 30000 := by unfold blkStepCost; ring
        omega
      refine ⟨evalsCast (evalsMono (evalsTrans h1 (evalsTrans h2' (evalsTrans h3' h4))) hbound) ?_⟩
      simp only [hlt10, ↓reduceDIte, h5, ↓reduceIte]
      congr 1; funext tp; cases gIdx <;> cases tp <;> simp [m3, matTape, hiBef, hiAft]
    · have hA : ¬ (b.val = 0 ∨ b.val = 5) := by omega
      let m3 : Mem := { m with iBef := List.replicate len true, iAft := [],
                               outRev := (emitBits (!gIdx) (blkMat n A b)).reverse ++ m.outRev }
      have h3' : EvalsToInTime machine.step (cfg (.rowStart gIdx b) m2.toStk)
          (some (cfg (.blkClearIBef gIdx b) m3.toStk)) (len * rowStepCost n len + 1) := by
        refine evalsCast h3 ?_
        congr 1; funext tp
        simp only [hA, ↓reduceIte] at hblkEq ⊢
        dsimp only [len] at hblkEq ⊢
        rw [hblkEq]
        cases tp <;> simp [m2, m3, huN, htmp, len]
      obtain ⟨h4⟩ := evals_blkClearIBef gIdx b len m3 rfl
      have hnxt : nextBlkPhase gIdx b = if h : b.val + 1 < 10 then .blkInit gIdx ⟨b.val + 1, h⟩ else .graphDone1 gIdx := by
        simp [nextBlkPhase, h0]
      rw [hnxt] at h4
      have hbound : (n + 1) + ((n + 1) + ((len * rowStepCost n len + 1) + (len + 1))) ≤ blkStepCost n := by
        have hmul : len * rowStepCost n len ≤ (12 * n + 24) * (40 * n + 20 * (12 * n + 24) + 120) := by
          unfold rowStepCost; exact Nat.mul_le_mul hlen_le (by omega)
        have hexp : (12 * n + 24) * (40 * n + 20 * (12 * n + 24) + 120) = 3360 * (n * n) + 13920 * n + 14400 := by ring
        have hblk : blkStepCost n = 5000 * (n * n) + 20000 * n + 30000 := by unfold blkStepCost; ring
        omega
      refine ⟨evalsCast (evalsMono (evalsTrans h1 (evalsTrans h2' (evalsTrans h3' h4))) hbound) ?_⟩
      simp only [h5, ↓reduceIte]
      congr 1; funext tp; cases tp <;> simp [m3, hiBef, hiAft]

lemma evals_graphDone2 (gIdx : Bool) :
    ∀ (xs : List Bool) (m : Mem), m.matSave = xs →
      Nonempty (EvalsToInTime machine.step (cfg (.graphDone2 gIdx) m.toStk)
        (some (cfg (if gIdx then .revOut else .parseDim true)
          { m with matSave := [],
                   outRev := if gIdx then m.outRev else false :: m.outRev }.toStk))
        (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro m hm
    have hstep : machine.step (cfg (.graphDone2 gIdx) m.toStk) =
        some (cfg (if gIdx then .revOut else .parseDim true)
          { m with outRev := if gIdx then m.outRev else false :: m.outRev }.toStk) := by
      rw [step_cfg]
      cases gIdx
      · simp [program, more, jump, TM2.stepAux, hm]; rfl
      · simp [program, more, jump, TM2.stepAux, hm]; congr 1; congr 1; funext tp; cases tp <;> simp [hm]
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    cases gIdx <;> (congr 1; funext tp; cases tp <;> simp [hm])
  | cons x t ih =>
    intro m hm
    have hstep : machine.step (cfg (.graphDone2 gIdx) m.toStk) =
        some (cfg (.graphDone2 gIdx) { m with matSave := t }.toStk) := by
      rw [step_cfg]; simp [program, more, jump, TM2.stepAux, hm]; rfl
    obtain ⟨hrest⟩ := ih { m with matSave := t } rfl
    exact ⟨evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by simp; omega)⟩

lemma evals_revOut :
    ∀ (xs : List Bool) (S : Tape → List Bool), S .outRev = xs →
      Nonempty (EvalsToInTime machine.step (cfg .revOut S)
        (some ⟨none, false, Function.update (Function.update S .outRev []) .out (xs.reverse ++ S .out)⟩)
        (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
    intro S hS
    have hstep : machine.step (cfg .revOut S) = some ⟨none, false, S⟩ := by
      rw [step_cfg]; simp [program, more, TM2.stepAux, hS]; rfl
    refine ⟨evalsCast (evalsMono (evalsStep machine.step hstep) (by omega)) ?_⟩
    congr 1; funext tp; cases tp <;> (simp [Function.update, hS]; try (split_ifs <;> rfl))
  | cons x t ih =>
    intro S hS
    have hstep : machine.step (cfg .revOut S) =
        some (cfg .revOut (Function.update (Function.update S .outRev t) .out (x :: S .out))) := by
      rw [step_cfg]; simp [program, more, jump, TM2.stepAux, hS]; rfl
    obtain ⟨hrest⟩ := ih (Function.update (Function.update S .outRev t) .out (x :: S .out)) (by simp [Function.update])
    refine ⟨evalsCast (evalsMono (evalsTrans (evalsStep machine.step hstep) hrest) (by (try simp); omega)) ?_⟩
    congr 1; funext tp; cases tp <;> (simp only [Function.update_apply, reduceCtorEq, ↓reduceIte, List.reverse_cons, List.append_assoc]; rfl)

def graphStepCost (n : ℕ) : ℕ := 60000 * n * n + 250000 * n + 400000

lemma evals_graph (gIdx : Bool) (g : FiniteGraph) (otherSrc : List Bool) (outAcc : List Bool) :
    let m0 : Mem := if gIdx then { src := encodeGraph g, outRev := outAcc }
                    else { src := otherSrc, pA := encodeGraph g, outRev := outAcc }
    let m1 : Mem := if gIdx then { outRev := (encodeGraph (gadget g)).reverse ++ outAcc }
                    else { src := otherSrc, outRev := (delimit (encodeGraph (gadget g))).reverse ++ outAcc }
    Nonempty (EvalsToInTime machine.step (cfg (.parseDim gIdx) m0.toStk)
      (some (cfg (if gIdx then .revOut else .parseDim true) m1.toStk))
      (graphStepCost g.n)) := by
  classical
  intro m0 m1
  set n := g.n
  set A : Fin n → Fin n → Bool := fun i j => @decide (g.graph.Adj i j) (Classical.propDecidable _)
  have hadjEq : adjBits g = matBits n A := by
    unfold adjBits matBits; apply List.flatMap_congr; intro i _; apply List.map_congr_left; intro j _
    by_cases h : g.graph.Adj i j <;> simp [A, h]
  have hencG : encodeGraph g = delimit (Computability.encodeNat n) ++ matBits n A := by
    unfold encodeGraph; rw [hadjEq]
  -- 1. parseDim
  obtain ⟨h1⟩ := evals_unwrapLoop (self := .parseDim gIdx) (next := .bin2uPop gIdx)
    (kSrc := matTape gIdx) (kDst := .tmp) (by cases gIdx <;> decide) rfl
    (Computability.encodeNat n) (matBits n A) m0.toStk (by cases gIdx <;> simp [m0, matTape, hencG])
  let ma : Mem := if gIdx then { src := matBits n A, tmp := (Computability.encodeNat n).reverse, outRev := outAcc }
                  else { src := otherSrc, pA := matBits n A, tmp := (Computability.encodeNat n).reverse, outRev := outAcc }
  have h1' : EvalsToInTime machine.step (cfg (.parseDim gIdx) m0.toStk) (some (cfg (.bin2uPop gIdx) ma.toStk))
      ((Computability.encodeNat n).length + 1) := by
    refine evalsCast h1 ?_; congr 1; funext tp; cases gIdx <;> cases tp <;> simp [m0, ma, matTape]
  -- 2. bin2u
  obtain ⟨h2⟩ := evals_bin2u gIdx (Computability.encodeNat n).reverse 0 ma
    (by cases gIdx <;> rfl) (by cases gIdx <;> rfl) (by cases gIdx <;> rfl)
  rw [fromBitsRev_encodeNat_reverse, List.length_reverse] at h2
  -- 3. mkN
  obtain ⟨h3⟩ := evals_mkN gIdx n { ma with tmp := [], uN := List.replicate n true } rfl rfl (by cases gIdx <;> rfl)
  -- 4. encN
  obtain ⟨h4⟩ := evals_encN gIdx (fullSize n)
    { ma with uN := List.replicate n true, tmp := List.replicate (fullSize n) true, tmp2 := [] } rfl rfl
  -- 5. All 10 blocks!
  let mB (k : ℕ) : Mem :=
    let pref := ((List.finRange 10).take k).flatMap (blkMat n A)
    let outR := (emitBits (!gIdx) pref).reverse ++
      ((emitBits (!gIdx) (delimit (Computability.encodeNat (fullSize n)))).reverse ++ outAcc)
    if k ≤ 5 then
      if gIdx then { src := matBits n A, uN := List.replicate n true, outRev := outR }
      else { src := otherSrc, pA := matBits n A, uN := List.replicate n true, outRev := outR }
    else
      if gIdx then { uN := List.replicate n true, matSave := (matBits n A).reverse, outRev := outR }
      else { src := otherSrc, uN := List.replicate n true, matSave := (matBits n A).reverse, outRev := outR }
  have hBstep (k : ℕ) (hk : k < 10) :
      Nonempty (EvalsToInTime machine.step (cfg (.blkInit gIdx ⟨k, hk⟩) (mB k).toStk)
        (some (cfg (if h : k + 1 < 10 then .blkInit gIdx ⟨k + 1, h⟩ else .graphDone1 gIdx) (mB (k + 1)).toStk))
        (blkStepCost n)) := by
    obtain ⟨hb⟩ := evals_blk gIdx ⟨k, hk⟩ n A (mB k)
      (by dsimp [mB]; split_ifs <;> rfl) (by dsimp [mB]; split_ifs <;> rfl)
      (by dsimp [mB]; split_ifs <;> rfl) (by dsimp [mB]; split_ifs <;> rfl)
      (by dsimp [mB]; split_ifs <;> rfl) (by dsimp [mB]; split_ifs <;> rfl)
      (by
        intro hA; dsimp only at hA; dsimp [mB]
        rcases hA with rfl | rfl <;> (cases gIdx <;> simp [matTape]))
    refine ⟨evalsCast hb ?_⟩
    congr 1; funext tp
    have htake : (List.finRange 10).take (k + 1) = (List.finRange 10).take k ++ [⟨k, hk⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk])]; simp
    have hout : (emitBits (!gIdx) (blkMat n A ⟨k, hk⟩)).reverse ++
        ((emitBits (!gIdx) (((List.finRange 10).take k).flatMap (blkMat n A))).reverse ++
          ((emitBits (!gIdx) (delimit (Computability.encodeNat (fullSize n)))).reverse ++ outAcc)) =
        (emitBits (!gIdx) (((List.finRange 10).take (k + 1)).flatMap (blkMat n A))).reverse ++
          ((emitBits (!gIdx) (delimit (Computability.encodeNat (fullSize n)))).reverse ++ outAcc) := by
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        emitBits_append, List.reverse_append, List.append_assoc]
    by_cases hk5 : k = 5
    · subst hk5; cases gIdx <;> cases tp <;> (dsimp only [mB]; try (simp [matTape, Function.update]; done))
      all_goals (simp only [Mem.toStk, Function.update_of_ne (by decide : Tape.outRev ≠ Tape.pA),
        Function.update_of_ne (by decide : Tape.outRev ≠ Tape.src), matTape, ↓reduceIte, le_refl,
        Nat.not_le.2 (by omega : 5 < 6)]; exact hout)
    · by_cases hkle : k ≤ 5
      · have hkle1 : k + 1 ≤ 5 := by omega
        cases gIdx <;> cases tp <;> (dsimp only [mB]; try (simp [hk5, hkle, hkle1]; done))
        all_goals (simp only [Mem.toStk, hk5, hkle, hkle1, ↓reduceIte]; exact hout)
      · have hkle1 : ¬ (k + 1 ≤ 5) := by omega
        cases gIdx <;> cases tp <;> (dsimp only [mB]; try (simp [hk5, hkle, hkle1]; done))
        all_goals (simp only [Mem.toStk, hk5, hkle, hkle1, ↓reduceIte]; exact hout)
  obtain ⟨hb0⟩ := hBstep 0 (by omega)
  obtain ⟨hb1⟩ := hBstep 1 (by omega)
  obtain ⟨hb2⟩ := hBstep 2 (by omega)
  obtain ⟨hb3⟩ := hBstep 3 (by omega)
  obtain ⟨hb4⟩ := hBstep 4 (by omega)
  obtain ⟨hb5⟩ := hBstep 5 (by omega)
  obtain ⟨hb6⟩ := hBstep 6 (by omega)
  obtain ⟨hb7⟩ := hBstep 7 (by omega)
  obtain ⟨hb8⟩ := hBstep 8 (by omega)
  obtain ⟨hb9⟩ := hBstep 9 (by omega)
  rw [dif_pos (by omega : 0 + 1 < 10)] at hb0
  rw [dif_pos (by omega : 1 + 1 < 10)] at hb1
  rw [dif_pos (by omega : 2 + 1 < 10)] at hb2
  rw [dif_pos (by omega : 3 + 1 < 10)] at hb3
  rw [dif_pos (by omega : 4 + 1 < 10)] at hb4
  rw [dif_pos (by omega : 5 + 1 < 10)] at hb5
  rw [dif_pos (by omega : 6 + 1 < 10)] at hb6
  rw [dif_pos (by omega : 7 + 1 < 10)] at hb7
  rw [dif_pos (by omega : 8 + 1 < 10)] at hb8
  rw [dif_neg (by omega : ¬ (9 + 1 < 10))] at hb9
  let ma4 : Mem :=
    { ma with uN := List.replicate n true, tmp := [], tmp2 := [],
              outRev := (emitBits (!gIdx) (delimit (Computability.encodeNat (fullSize n)))).reverse ++ ma.outRev }
  have h4_eq : ma4.toStk = (mB 0).toStk := by
    funext tp; cases gIdx <;> cases tp <;> simp [ma, ma4, mB, emitBits_nil]
  have h4' := evalsCast h4 (congrArg (cfg (.blkInit gIdx ⟨0, by omega⟩)) h4_eq)
  -- 6. graphDone1 + graphDone2
  obtain ⟨hd1⟩ := evals_clearLoop (self := .graphDone1 gIdx) (next := .graphDone2 gIdx)
    (kSrc := .uN) rfl (List.replicate n true) (mB 10).toStk (by cases gIdx <;> rfl)
  let mB10 : Mem := mB 10
  let md1 : Mem := { mB10 with uN := [] }
  have hd1' : EvalsToInTime machine.step (cfg (.graphDone1 gIdx) (mB 10).toStk)
      (some (cfg (.graphDone2 gIdx) md1.toStk)) (n + 1) := by
    refine evalsCast (evalsMono hd1 (by simp)) ?_
    congr 1; funext tp; cases gIdx <;> cases tp <;> rfl
  obtain ⟨hd2⟩ := evals_graphDone2 gIdx (matBits n A).reverse md1 (by cases gIdx <;> rfl)
  have hblks := evalsTrans hb0 (evalsTrans hb1 (evalsTrans hb2 (evalsTrans hb3
    (evalsTrans hb4 (evalsTrans hb5 (evalsTrans hb6 (evalsTrans hb7 (evalsTrans hb8 hb9))))))))
  have hall := evalsTrans h1' (evalsTrans h2 (evalsTrans h3 (evalsTrans h4'
    (evalsTrans hblks (evalsTrans hd1' hd2)))))
  refine ⟨evalsCast (evalsMono hall ?_) ?_⟩
  · have hlenN : (Computability.encodeNat n).length ≤ n := length_encodeNat_le n
    have hmul : ((Computability.encodeNat n).length + 1) * (3 * n + 4) ≤ (n + 1) * (3 * n + 4) :=
      Nat.mul_le_mul (by omega) le_rfl
    have hexp1 : (n + 1) * (3 * n + 4) = 3 * (n * n) + 7 * n + 4 := by ring
    have hmatL : (matBits n A).reverse.length = n * n := by rw [List.length_reverse, length_matBits]
    have hblk10 : blkStepCost n = 5000 * (n * n) + 20000 * n + 30000 := by unfold blkStepCost; ring
    have hgcost : graphStepCost n = 60000 * (n * n) + 250000 * n + 400000 := by unfold graphStepCost; ring
    have hfs : fullSize n = 64 * n + 126 := rfl
    omega
  · congr 1; funext tp
    have hencOut : encodeGraph (gadget g) =
        delimit (Computability.encodeNat (fullSize n)) ++ gadgetMat n A := by
      unfold encodeGraph; congr 1; exact adjBits_gadget_eq g
    have htake10 : ((List.finRange 10).take 10).flatMap (blkMat n A) = gadgetMat n A := by
      rw [List.take_of_length_le (by simp)]; rfl
    cases gIdx <;> cases tp <;> try rfl
    · simp only [Mem.toStk, md1, mB10, mB, m1, htake10, Nat.not_le.2 (by omega : 5 < 10), ↓reduceIte,
        Bool.not_false, Bool.false_eq_true]
      rw [hencOut, ← emitBits_true_delimit (delimit (Computability.encodeNat (fullSize n)) ++ gadgetMat n A),
        emitBits_append, List.reverse_append, List.reverse_append]
      simp only [List.reverse_singleton, List.cons_append, List.nil_append, List.append_assoc]
    · simp only [Mem.toStk, md1, mB10, mB, m1, htake10, Nat.not_le.2 (by omega : 5 < 10), ↓reduceIte,
        Bool.not_true]
      rw [hencOut, List.reverse_append, List.append_assoc]; simp [emitBits]

lemma length_adjBits (g : FiniteGraph) : (adjBits g).length = g.n * g.n := by
  classical
  unfold adjBits
  rw [List.length_flatMap]
  have h : (List.finRange g.n).map (fun u => ((List.finRange g.n).map (fun v => decide (g.graph.Adj u v))).length) =
      List.replicate g.n g.n := by
    apply List.ext_getElem <;> simp
  rw [h, List.sum_replicate, smul_eq_mul]

lemma length_encodeGraph_ge (g : FiniteGraph) : g.n * g.n + 1 ≤ (encodeGraph g).length := by
  unfold encodeGraph
  rw [List.length_append, length_delimit, length_adjBits]
  omega

lemma length_encodeGraph_le (g : FiniteGraph) : (encodeGraph g).length ≤ g.n * g.n + 2 * g.n + 1 := by
  unfold encodeGraph
  rw [List.length_append, length_delimit, length_adjBits]
  have := length_encodeNat_le g.n
  omega

noncomputable def pairMachine_poly :
    TM2ComputableInPolyTime encodeGraphPair encodeGraphPair (fun p => (gadget p.1, gadget p.2)) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 150000 * Polynomial.X ^ 2 + Polynomial.C 600000 * Polynomial.X + Polynomial.C 1000000
  outputsFun := fun ⟨g1, g2⟩ => by
    let p1 := encodeGraph g1
    let p2 := encodeGraph g2
    let inp := encodeGraphPair (g1, g2)
    let out := encodeGraphPair (gadget g1, gadget g2)
    have hinp : inp = delimit p1 ++ p2 := rfl
    have hout : out = delimit (encodeGraph (gadget g1)) ++ encodeGraph (gadget g2) := rfl
    -- 1. unwrapG1
    let h1 := Classical.choice (evals_unwrapLoop (self := .unwrapG1) (next := .revG1)
      (kSrc := .src) (kDst := .tmp) (by decide) rfl p1 p2 ({ src := inp } : Mem).toStk hinp)
    -- 2. revG1
    let h2 := Classical.choice (evals_moveLoop (self := .revG1) (next := .parseDim false)
      (kSrc := .tmp) (kDst := .pA) (by decide) rfl p1.reverse
      ({ src := p2, tmp := p1.reverse } : Mem).toStk rfl)
    have h1' : EvalsToInTime machine.step (cfg .unwrapG1 ({ src := inp } : Mem).toStk)
        (some (cfg .revG1 ({ src := p2, tmp := p1.reverse } : Mem).toStk)) (p1.length + 1) := by
      refine evalsCast h1 ?_; congr 1; funext tp; cases tp <;> simp
    have h2' : EvalsToInTime machine.step (cfg .revG1 ({ src := p2, tmp := p1.reverse } : Mem).toStk)
        (some (cfg (.parseDim false) ({ src := p2, pA := p1 } : Mem).toStk)) (p1.length + 1) := by
      refine evalsCast (evalsMono h2 (by simp)) ?_; congr 1; funext tp; cases tp <;> simp
    -- 3. graph 1 (delimited)
    let h3 := Classical.choice (evals_graph false g1 p2 [])
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at h3
    -- 4. graph 2 (raw)
    let h4 := Classical.choice (evals_graph true g2 [] (delimit (encodeGraph (gadget g1))).reverse)
    simp only [↓reduceIte] at h4
    -- 5. revOut
    have houtRev : (encodeGraph (gadget g2)).reverse ++ (delimit (encodeGraph (gadget g1))).reverse = out.reverse := by
      rw [hout, List.reverse_append]
    let h5 := Classical.choice (evals_revOut out.reverse ({ outRev := out.reverse } : Mem).toStk rfl)
    have h4' : EvalsToInTime machine.step
        (cfg (.parseDim true) ({ src := p2, outRev := (delimit (encodeGraph (gadget g1))).reverse } : Mem).toStk)
        (some (cfg .revOut ({ outRev := out.reverse } : Mem).toStk)) (graphStepCost g2.n) := by
      refine evalsCast h4 ?_; congr 1; funext tp; cases tp <;> first | exact houtRev | rfl
    have hhalt : (⟨none, false, Function.update (Function.update ({ outRev := out.reverse } : Mem).toStk .outRev [])
        .out (out.reverse.reverse ++ ({ outRev := out.reverse } : Mem).toStk .out)⟩ : Config) =
        haltList machine out := by
      unfold haltList machine; dsimp only; congr 1; funext tp; cases tp <;> simp
    have h5' := evalsCast h5 hhalt
    have hinit : initList machine (inp.map (Equiv.refl Bool).invFun) = cfg .unwrapG1 ({ src := inp } : Mem).toStk := by
      unfold initList machine cfg; dsimp only; congr 1; funext tp; cases tp <;> simp
    have hout_map : out.map (Equiv.refl Bool).invFun = out := by simp
    have hhalt2 : haltList machine (out.map (Equiv.refl Bool).invFun) = haltList machine out :=
      congrArg (haltList machine) (List.map_id out)
    change EvalsToInTime machine.step (initList machine (inp.map (Equiv.refl Bool).invFun))
      (some (haltList machine (out.map (Equiv.refl Bool).invFun))) _
    rw [hinit, hhalt2]
    have hall := evalsTrans h1' (evalsTrans h2' (evalsTrans h3 (evalsTrans h4' h5')))
    refine evalsMono hall ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, sq, List.length_reverse]
    change (p1.length + 1) + ((p1.length + 1) + (graphStepCost g1.n + (graphStepCost g2.n + (out.length + 1)))) ≤
      150000 * (inp.length * inp.length) + 600000 * inp.length + 1000000
    have hL1 : g1.n * g1.n + 1 ≤ p1.length := length_encodeGraph_ge g1
    have hL2 : g2.n * g2.n + 1 ≤ p2.length := length_encodeGraph_ge g2
    have hLinp : inp.length = 2 * p1.length + 1 + p2.length := by
      rw [hinp, List.length_append, length_delimit]
    have hn1_le : g1.n ≤ inp.length := by
      have : g1.n ≤ g1.n * g1.n := Nat.le_mul_self g1.n
      omega
    have hn2_le : g2.n ≤ inp.length := by
      have : g2.n ≤ g2.n * g2.n := Nat.le_mul_self g2.n
      omega
    have hn1_sq : g1.n * g1.n ≤ inp.length := by omega
    have hn2_sq : g2.n * g2.n ≤ inp.length := by omega
    have houtLen : out.length ≤ 2 * ((64 * g1.n + 126) * (64 * g1.n + 126) + 2 * (64 * g1.n + 126) + 1) + 1 +
        ((64 * g2.n + 126) * (64 * g2.n + 126) + 2 * (64 * g2.n + 126) + 1) := by
      rw [hout, List.length_append, length_delimit]
      have ho1 := length_encodeGraph_le (gadget g1)
      have ho2 := length_encodeGraph_le (gadget g2)
      have hn1g : (gadget g1).n = 64 * g1.n + 126 := rfl
      have hn2g : (gadget g2).n = 64 * g2.n + 126 := rfl
      rw [hn1g] at ho1; rw [hn2g] at ho2
      omega
    have hsq1 : (64 * g1.n + 126) * (64 * g1.n + 126) = 4096 * (g1.n * g1.n) + 16128 * g1.n + 15876 := by ring
    have hsq2 : (64 * g2.n + 126) * (64 * g2.n + 126) = 4096 * (g2.n * g2.n) + 16128 * g2.n + 15876 := by ring
    have hg1c : graphStepCost g1.n = 60000 * (g1.n * g1.n) + 250000 * g1.n + 400000 := by unfold graphStepCost; ring
    have hg2c : graphStepCost g2.n = 60000 * (g2.n * g2.n) + 250000 * g2.n + 400000 := by unfold graphStepCost; ring
    have hLinp_le : inp.length ≤ inp.length * inp.length := Nat.le_mul_self inp.length
    omega

end OMA_wpc_gi_R1_H1

namespace CompTM2

open Turing

inductive CompΛ (Λ₁ Λ₂ : Type) : Type
  | run1 (l : Λ₁)
  | copy1
  | copy2
  | run2 (l : Λ₂)
  deriving DecidableEq

instance {Λ₁ Λ₂ : Type} [Fintype Λ₁] [Fintype Λ₂] : Fintype (CompΛ Λ₁ Λ₂) :=
  Fintype.ofEquiv (Λ₁ ⊕ Unit ⊕ Unit ⊕ Λ₂)
    { toFun := fun
        | Sum.inl l => CompΛ.run1 l
        | Sum.inr (Sum.inl ()) => CompΛ.copy1
        | Sum.inr (Sum.inr (Sum.inl ())) => CompΛ.copy2
        | Sum.inr (Sum.inr (Sum.inr l)) => CompΛ.run2 l
      invFun := fun
        | CompΛ.run1 l => Sum.inl l
        | CompΛ.copy1 => Sum.inr (Sum.inl ())
        | CompΛ.copy2 => Sum.inr (Sum.inr (Sum.inl ()))
        | CompΛ.run2 l => Sum.inr (Sum.inr (Sum.inr l))
      left_inv := by rintro (l | ⟨⟩ | ⟨⟩ | l) <;> rfl
      right_inv := by rintro (l | _ | _ | l) <;> rfl }

section CompDef

variable {α β γ : Type} {a : α → List Bool} {b : β → List Bool} {c : γ → List Bool}
  {f : α → β} {g : β → γ}
  (M₁ : TM2ComputableInPolyTime a b f) (M₂ : TM2ComputableInPolyTime b c g)

abbrev CompK := M₁.tm.K ⊕ M₂.tm.K ⊕ Unit
abbrev Compσ := M₁.tm.σ × M₂.tm.σ × Option Bool

abbrev CompΓ : CompK M₁ M₂ → Type
  | Sum.inl k => M₁.tm.Γ k
  | Sum.inr (Sum.inl k) => M₂.tm.Γ k
  | Sum.inr (Sum.inr ()) => Bool

def liftStmt1 :
    TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompΛ M₁.tm.Λ M₂.tm.Λ) (Compσ M₁ M₂)
  | .halt => .goto fun _ => CompΛ.copy1
  | .goto l => .goto fun v => CompΛ.run1 (l v.1)
  | .load fn q => .load (fun v => (fn v.1, v.2)) (liftStmt1 q)
  | .peek i fn q => .peek (Sum.inl i) (fun v o => (fn v.1 o, v.2)) (liftStmt1 q)
  | .push i fn q => .push (Sum.inl i) (fun v => fn v.1) (liftStmt1 q)
  | .pop i fn q => .pop (Sum.inl i) (fun v o => (fn v.1 o, v.2)) (liftStmt1 q)
  | .branch p q₁ q₂ => .branch (fun v => p v.1) (liftStmt1 q₁) (liftStmt1 q₂)

def liftStmt2 :
    TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ →
      TM2.Stmt (CompΓ M₁ M₂) (CompΛ M₁.tm.Λ M₂.tm.Λ) (Compσ M₁ M₂)
  | .halt => .halt
  | .goto l => .goto fun v => CompΛ.run2 (l v.2.1)
  | .load fn q => .load (fun v => (v.1, fn v.2.1, v.2.2)) (liftStmt2 q)
  | .peek i fn q =>
      .peek (Sum.inr (Sum.inl i)) (fun v o => (v.1, fn v.2.1 o, v.2.2)) (liftStmt2 q)
  | .push i fn q => .push (Sum.inr (Sum.inl i)) (fun v => fn v.2.1) (liftStmt2 q)
  | .pop i fn q =>
      .pop (Sum.inr (Sum.inl i)) (fun v o => (v.1, fn v.2.1 o, v.2.2)) (liftStmt2 q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (liftStmt2 q₁) (liftStmt2 q₂)

def compKDecEq : DecidableEq (CompK M₁ M₂) := by
  letI := M₁.tm.kDecidableEq
  letI := M₂.tm.kDecidableEq
  infer_instance

abbrev compTM : FinTM2 where
  K := CompK M₁ M₂
  kDecidableEq := compKDecEq M₁ M₂
  kFin := by
    letI := M₁.tm.kFin
    letI := M₂.tm.kFin
    infer_instance
  k₀ := Sum.inl M₁.tm.k₀
  k₁ := Sum.inr (Sum.inl M₂.tm.k₁)
  Γ := CompΓ M₁ M₂
  Λ := CompΛ M₁.tm.Λ M₂.tm.Λ
  main := CompΛ.run1 M₁.tm.main
  ΛFin := by
    letI := M₁.tm.ΛFin
    letI := M₂.tm.ΛFin
    infer_instance
  σ := Compσ M₁ M₂
  initialState := (M₁.tm.initialState, M₂.tm.initialState, none)
  σFin := by
    letI := M₁.tm.σFin
    letI := M₂.tm.σFin
    infer_instance
  Γk₀Fin := M₁.tm.Γk₀Fin
  m
    | CompΛ.run1 l => liftStmt1 M₁ M₂ (M₁.tm.m l)
    | CompΛ.copy1 =>
        .pop (Sum.inl M₁.tm.k₁) (fun v o => (v.1, v.2.1, o.map M₁.outputAlphabet)) <|
          .branch (fun v => v.2.2.isSome)
            (.push (Sum.inr (Sum.inr ())) (fun v => v.2.2.getD false) (.goto fun _ => CompΛ.copy1))
            (.goto fun _ => CompΛ.copy2)
    | CompΛ.copy2 =>
        .pop (Sum.inr (Sum.inr ())) (fun v o => (v.1, v.2.1, o)) <|
          .branch (fun v => v.2.2.isSome)
            (.push (Sum.inr (Sum.inl M₂.tm.k₀))
              (fun v => M₂.inputAlphabet.symm (v.2.2.getD false)) (.goto fun _ => CompΛ.copy2))
            (.goto fun _ => CompΛ.run2 M₂.tm.main)
    | CompΛ.run2 l => liftStmt2 M₁ M₂ (M₂.tm.m l)

end CompDef

section Sim

variable {α β γ : Type} {a : α → List Bool} {b : β → List Bool} {c : γ → List Bool}
  {f : α → β} {g : β → γ}
  (M₁ : TM2ComputableInPolyTime a b f) (M₂ : TM2ComputableInPolyTime b c g)

def embedStk1 (S : ∀ k, List (M₁.tm.Γ k)) : ∀ k, List (CompΓ M₁ M₂ k)
  | Sum.inl k => S k
  | Sum.inr (Sum.inl _) => []
  | Sum.inr (Sum.inr ()) => []

def embed1 (cfg : M₁.tm.Cfg) : (compTM M₁ M₂).Cfg where
  l := match cfg.l with
    | some l => some (CompΛ.run1 l)
    | none => some CompΛ.copy1
  var := (cfg.var, M₂.tm.initialState, none)
  stk := embedStk1 M₁ M₂ cfg.stk

lemma update_embedStk1 (S : ∀ k, List (M₁.tm.Γ k)) (i : M₁.tm.K) (v : List (M₁.tm.Γ i)) :
    @Function.update (CompK M₁ M₂) (fun k => List (CompΓ M₁ M₂ k))
      (compKDecEq M₁ M₂) (embedStk1 M₁ M₂ S) (Sum.inl i) v =
      embedStk1 M₁ M₂ (@Function.update M₁.tm.K (fun k => List (M₁.tm.Γ k))
        M₁.tm.kDecidableEq S i v) := by
  let : DecidableEq (CompK M₁ M₂) := compKDecEq M₁ M₂
  let : DecidableEq M₁.tm.K := M₁.tm.kDecidableEq
  funext k
  cases k with
  | inl j =>
    by_cases h : j = i
    · subst h
      rw [Function.update_self, embedStk1, Function.update_self]
    · rw [Function.update_of_ne (by simp [h]), embedStk1, embedStk1, Function.update_of_ne h]
  | inr j =>
    rw [Function.update_of_ne (by simp)]
    cases j <;> rfl

lemma stepAux_liftStmt1 (q : TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ)
    (v : M₁.tm.σ) (S : ∀ k, List (M₁.tm.Γ k)) :
    @TM2.stepAux (CompK M₁ M₂) (CompΓ M₁ M₂) (CompΛ M₁.tm.Λ M₂.tm.Λ) (Compσ M₁ M₂)
      (compKDecEq M₁ M₂) (liftStmt1 M₁ M₂ q)
      (v, M₂.tm.initialState, none) (embedStk1 M₁ M₂ S) =
      embed1 M₁ M₂ (@TM2.stepAux M₁.tm.K M₁.tm.Γ M₁.tm.Λ M₁.tm.σ
        M₁.tm.kDecidableEq q v S) := by
  induction q generalizing v S with
  | halt => rfl
  | goto l => rfl
  | load fn q ih => exact ih (fn v) S
  | peek i fn q ih => exact ih (fn v (S i).head?) S
  | push i fn q ih =>
    simp only [liftStmt1, TM2.stepAux]
    rw [update_embedStk1]
    exact ih v _
  | pop i fn q ih =>
    simp only [liftStmt1, TM2.stepAux]
    rw [update_embedStk1]
    exact ih (fn v (S i).head?) _
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt1, TM2.stepAux]
    cases p v
    · exact ih₂ v S
    · exact ih₁ v S

lemma run_sim1 (s : ℕ) (cfg d : M₁.tm.Cfg)
    (h : (flip bind M₁.tm.step)^[s] (some cfg) = some d) :
    (flip bind (compTM M₁ M₂).step)^[s] (some (embed1 M₁ M₂ cfg)) = some (embed1 M₁ M₂ d) := by
  induction s generalizing cfg with
  | zero =>
    change some cfg = some d at h
    cases Option.some.inj h
    rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases cfg with ⟨_ | l, v, S⟩
    · have hz : (flip bind M₁.tm.step)^[s] none = none :=
        Function.iterate_fixed (f := flip bind M₁.tm.step) (x := none) rfl s
      change (flip bind M₁.tm.step)^[s] none = some d at h
      rw [hz] at h
      contradiction
    · change (flip bind M₁.tm.step)^[s] (some (TM2.stepAux (M₁.tm.m l) v S)) = some d at h
      have hs : (compTM M₁ M₂).step (embed1 M₁ M₂ ⟨some l, v, S⟩) =
          some (embed1 M₁ M₂ (TM2.stepAux (M₁.tm.m l) v S)) := by
        show some (TM2.stepAux (liftStmt1 M₁ M₂ (M₁.tm.m l)) (v, M₂.tm.initialState, none) (embedStk1 M₁ M₂ S)) = _
        exact congrArg some (stepAux_liftStmt1 M₁ M₂ (M₁.tm.m l) v S)
      have hbind : flip bind (compTM M₁ M₂).step (some (embed1 M₁ M₂ ⟨some l, v, S⟩)) =
          (compTM M₁ M₂).step (embed1 M₁ M₂ ⟨some l, v, S⟩) := rfl
      rw [hbind, hs]
      exact ih _ h

def embedStk2 (S : ∀ k, List (M₂.tm.Γ k)) : ∀ k, List (CompΓ M₁ M₂ k)
  | Sum.inl _ => []
  | Sum.inr (Sum.inl k) => S k
  | Sum.inr (Sum.inr ()) => []

def embed2 (cfg : M₂.tm.Cfg) : (compTM M₁ M₂).Cfg where
  l := cfg.l.map CompΛ.run2
  var := (M₁.tm.initialState, cfg.var, none)
  stk := embedStk2 M₁ M₂ cfg.stk

lemma update_embedStk2 (S : ∀ k, List (M₂.tm.Γ k)) (i : M₂.tm.K) (v : List (M₂.tm.Γ i)) :
    @Function.update (CompK M₁ M₂) (fun k => List (CompΓ M₁ M₂ k))
      (compKDecEq M₁ M₂) (embedStk2 M₁ M₂ S) (Sum.inr (Sum.inl i)) v =
      embedStk2 M₁ M₂ (@Function.update M₂.tm.K (fun k => List (M₂.tm.Γ k))
        M₂.tm.kDecidableEq S i v) := by
  let : DecidableEq (CompK M₁ M₂) := compKDecEq M₁ M₂
  let : DecidableEq M₂.tm.K := M₂.tm.kDecidableEq
  funext k
  cases k with
  | inl j =>
    rw [Function.update_of_ne (by simp)]
    rfl
  | inr j =>
    cases j with
    | inl j =>
      by_cases h : j = i
      · subst h
        rw [Function.update_self, embedStk2, Function.update_self]
      · rw [Function.update_of_ne (by simp [h]), embedStk2, embedStk2, Function.update_of_ne h]
    | inr j =>
      cases j
      rw [Function.update_of_ne (by simp)]
      rfl

lemma stepAux_liftStmt2 (q : TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ)
    (v : M₂.tm.σ) (S : ∀ k, List (M₂.tm.Γ k)) :
    @TM2.stepAux (CompK M₁ M₂) (CompΓ M₁ M₂) (CompΛ M₁.tm.Λ M₂.tm.Λ) (Compσ M₁ M₂)
      (compKDecEq M₁ M₂) (liftStmt2 M₁ M₂ q)
      (M₁.tm.initialState, v, none) (embedStk2 M₁ M₂ S) =
      embed2 M₁ M₂ (@TM2.stepAux M₂.tm.K M₂.tm.Γ M₂.tm.Λ M₂.tm.σ
        M₂.tm.kDecidableEq q v S) := by
  induction q generalizing v S with
  | halt => rfl
  | goto l => rfl
  | load fn q ih => exact ih (fn v) S
  | peek i fn q ih => exact ih (fn v (S i).head?) S
  | push i fn q ih =>
    simp only [liftStmt2, TM2.stepAux]
    rw [update_embedStk2]
    exact ih v _
  | pop i fn q ih =>
    simp only [liftStmt2, TM2.stepAux]
    rw [update_embedStk2]
    exact ih (fn v (S i).head?) _
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt2, TM2.stepAux]
    cases p v
    · exact ih₂ v S
    · exact ih₁ v S

lemma run_sim2 (s : ℕ) (cfg d : M₂.tm.Cfg)
    (h : (flip bind M₂.tm.step)^[s] (some cfg) = some d) :
    (flip bind (compTM M₁ M₂).step)^[s] (some (embed2 M₁ M₂ cfg)) = some (embed2 M₁ M₂ d) := by
  induction s generalizing cfg with
  | zero =>
    change some cfg = some d at h
    cases Option.some.inj h
    rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases cfg with ⟨_ | l, v, S⟩
    · have hz : (flip bind M₂.tm.step)^[s] none = none :=
        Function.iterate_fixed (f := flip bind M₂.tm.step) (x := none) rfl s
      change (flip bind M₂.tm.step)^[s] none = some d at h
      rw [hz] at h
      contradiction
    · change (flip bind M₂.tm.step)^[s] (some (TM2.stepAux (M₂.tm.m l) v S)) = some d at h
      have hs : (compTM M₁ M₂).step (embed2 M₁ M₂ ⟨some l, v, S⟩) =
          some (embed2 M₁ M₂ (TM2.stepAux (M₂.tm.m l) v S)) := by
        show some (TM2.stepAux (liftStmt2 M₁ M₂ (M₂.tm.m l)) (M₁.tm.initialState, v, none) (embedStk2 M₁ M₂ S)) = _
        exact congrArg some (stepAux_liftStmt2 M₁ M₂ (M₂.tm.m l) v S)
      have hbind : flip bind (compTM M₁ M₂).step (some (embed2 M₁ M₂ ⟨some l, v, S⟩)) =
          (compTM M₁ M₂).step (embed2 M₁ M₂ ⟨some l, v, S⟩) := rfl
      rw [hbind, hs]
      exact ih _ h

end Sim

section CopyAndMain

variable {α β γ : Type} {a : α → List Bool} {b : β → List Bool} {c : γ → List Bool}
  {f : α → β} {g : β → γ}
  (M₁ : TM2ComputableInPolyTime a b f) (M₂ : TM2ComputableInPolyTime b c g)

def stkCopy1 (xs acc : List Bool) : ∀ k, List (CompΓ M₁ M₂ k)
  | Sum.inl k =>
      @dite _ (k = M₁.tm.k₁) (M₁.tm.kDecidableEq k M₁.tm.k₁)
        (fun h => h ▸ xs.map M₁.outputAlphabet.invFun) (fun _ => [])
  | Sum.inr (Sum.inl _) => []
  | Sum.inr (Sum.inr ()) => acc

def stkCopy2 (tmp dst : List Bool) : ∀ k, List (CompΓ M₁ M₂ k)
  | Sum.inl _ => []
  | Sum.inr (Sum.inl k) =>
      @dite _ (k = M₂.tm.k₀) (M₂.tm.kDecidableEq k M₂.tm.k₀)
        (fun h => h ▸ dst.map M₂.inputAlphabet.invFun) (fun _ => [])
  | Sum.inr (Sum.inr ()) => tmp

lemma run_copy1 (xs acc : List Bool) (o : Option Bool) :
    (flip bind (compTM M₁ M₂).step)^[xs.length + 1]
      (some ⟨some CompΛ.copy1, (M₁.tm.initialState, M₂.tm.initialState, o),
        stkCopy1 M₁ M₂ xs acc⟩) =
      some ⟨some CompΛ.copy2, (M₁.tm.initialState, M₂.tm.initialState, none),
        stkCopy2 M₁ M₂ (xs.reverse ++ acc) []⟩ := by
  induction xs generalizing acc o with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip, Option.bind_some,
      List.reverse_nil, List.nil_append]
    change some (@TM2.stepAux (CompK M₁ M₂) (CompΓ M₁ M₂) _ _ (compKDecEq M₁ M₂) _ _ _) = _
    simp only [TM2.stepAux, stkCopy1, dite_true, List.map_nil, List.head?_nil, Option.map_none,
      Option.isSome_none, cond_false]
    let : DecidableEq (CompK M₁ M₂) := compKDecEq M₁ M₂
    congr 1; congr 1
    funext k
    cases k with
    | inl j =>
      by_cases h : j = M₁.tm.k₁
      · subst h; rw [Function.update_self]; simp [stkCopy2]
      · rw [Function.update_of_ne (by simp [h])]; simp [stkCopy1, stkCopy2, h]
    | inr j =>
      rw [Function.update_of_ne (by simp)]
      cases j with
      | inl j =>
        by_cases h : j = M₂.tm.k₀
        · subst h; simp [stkCopy1, stkCopy2]
        · simp [stkCopy1, stkCopy2, h]
      | inr j => cases j; rfl
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep : (compTM M₁ M₂).step
        ⟨some CompΛ.copy1, (M₁.tm.initialState, M₂.tm.initialState, o),
          stkCopy1 M₁ M₂ (x :: xs) acc⟩ =
        some ⟨some CompΛ.copy1, (M₁.tm.initialState, M₂.tm.initialState, some x),
          stkCopy1 M₁ M₂ xs (x :: acc)⟩ := by
      change some (@TM2.stepAux (CompK M₁ M₂) (CompΓ M₁ M₂) _ _ (compKDecEq M₁ M₂) _ _ _) = _
      simp only [TM2.stepAux, stkCopy1, dite_true, List.map_cons, List.head?_cons, Option.map_some,
        Equiv.invFun_as_coe, Equiv.apply_symm_apply, Option.isSome_some, cond_true,
        Option.getD_some, List.tail_cons]
      let : DecidableEq (CompK M₁ M₂) := compKDecEq M₁ M₂
      congr 1; congr 1
      funext k
      cases k with
      | inl j =>
        rw [Function.update_of_ne (by simp)]
        by_cases h : j = M₁.tm.k₁
        · subst h; rw [Function.update_self]; simp [stkCopy1]
        · rw [Function.update_of_ne (by simp [h])]; simp [stkCopy1, h]
      | inr j =>
        cases j with
        | inl j =>
          rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; rfl
        | inr j =>
          cases j; rw [Function.update_self, Function.update_of_ne (by simp)]; rfl
    have hbind : flip bind (compTM M₁ M₂).step
        (some ⟨some CompΛ.copy1, (M₁.tm.initialState, M₂.tm.initialState, o),
          stkCopy1 M₁ M₂ (x :: xs) acc⟩) =
        (compTM M₁ M₂).step ⟨some CompΛ.copy1, (M₁.tm.initialState, M₂.tm.initialState, o),
          stkCopy1 M₁ M₂ (x :: xs) acc⟩ := rfl
    rw [hbind, hstep, ih (x :: acc) (some x)]
    simp [List.reverse_cons, List.append_assoc]

lemma run_copy2 (tmp dst : List Bool) (o : Option Bool) :
    (flip bind (compTM M₁ M₂).step)^[tmp.length + 1]
      (some ⟨some CompΛ.copy2, (M₁.tm.initialState, M₂.tm.initialState, o),
        stkCopy2 M₁ M₂ tmp dst⟩) =
      some (embed2 M₁ M₂ (initList M₂.tm ((tmp.reverse ++ dst).map M₂.inputAlphabet.invFun))) := by
  induction tmp generalizing dst o with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip, Option.bind_some,
      List.reverse_nil, List.nil_append]
    change some (@TM2.stepAux (CompK M₁ M₂) (CompΓ M₁ M₂) _ _ (compKDecEq M₁ M₂) _ _ _) = _
    simp only [TM2.stepAux, stkCopy2, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
    let : DecidableEq (CompK M₁ M₂) := compKDecEq M₁ M₂
    congr 1; simp only [embed2, initList, Option.map_some]
    congr 1
    funext k
    cases k with
    | inl j => rw [Function.update_of_ne (by simp)]; rfl
    | inr j =>
      cases j with
      | inl j =>
        rw [Function.update_of_ne (by simp)]
        by_cases h : j = M₂.tm.k₀
        · subst h; simp [stkCopy2, embedStk2]
        · simp [stkCopy2, embedStk2, h]
      | inr j => cases j; rw [Function.update_self]; rfl
  | cons x tmp ih =>
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep : (compTM M₁ M₂).step
        ⟨some CompΛ.copy2, (M₁.tm.initialState, M₂.tm.initialState, o),
          stkCopy2 M₁ M₂ (x :: tmp) dst⟩ =
        some ⟨some CompΛ.copy2, (M₁.tm.initialState, M₂.tm.initialState, some x),
          stkCopy2 M₁ M₂ tmp (x :: dst)⟩ := by
      change some (@TM2.stepAux (CompK M₁ M₂) (CompΓ M₁ M₂) _ _ (compKDecEq M₁ M₂) _ _ _) = _
      simp only [TM2.stepAux, stkCopy2, List.head?_cons, Option.isSome_some, cond_true,
        Option.getD_some, List.tail_cons]
      let : DecidableEq (CompK M₁ M₂) := compKDecEq M₁ M₂
      congr 1; congr 1
      funext k
      cases k with
      | inl j => rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; rfl
      | inr j =>
        cases j with
        | inl j =>
          by_cases h : j = M₂.tm.k₀
          · subst h
            rw [Function.update_self, Function.update_of_ne (by simp)]
            simp [stkCopy2, Equiv.invFun_as_coe]
          · rw [Function.update_of_ne (by simp [h]), Function.update_of_ne (by simp)]
            simp [stkCopy2, h]
        | inr j =>
          cases j; rw [Function.update_of_ne (by simp), Function.update_self]; rfl
    have hbind : flip bind (compTM M₁ M₂).step
        (some ⟨some CompΛ.copy2, (M₁.tm.initialState, M₂.tm.initialState, o),
          stkCopy2 M₁ M₂ (x :: tmp) dst⟩) =
        (compTM M₁ M₂).step ⟨some CompΛ.copy2, (M₁.tm.initialState, M₂.tm.initialState, o),
          stkCopy2 M₁ M₂ (x :: tmp) dst⟩ := rfl
    rw [hbind, hstep, ih (x :: dst) (some x)]
    simp [List.reverse_cons, List.append_assoc]

end CopyAndMain

private lemma local_growth {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (q : TM2.Stmt Γ Λ σ) (k : K) :
    ∃ B : ℕ, ∀ v S, ((TM2.stepAux q v S).stk k).length ≤ (S k).length + B := by
  induction q with
  | halt => exact ⟨0, fun _ _ => le_rfl⟩
  | goto _ => exact ⟨0, fun _ _ => le_rfl⟩
  | load fn _ ih => obtain ⟨B, h⟩ := ih; exact ⟨B, fun v S => h (fn v) S⟩
  | peek i fn _ ih => obtain ⟨B, h⟩ := ih; exact ⟨B, fun v S => h (fn v (S i).head?) S⟩
  | branch p _ _ hl hr =>
    obtain ⟨a, ha⟩ := hl
    obtain ⟨b, hb⟩ := hr
    refine ⟨max a b, fun v S => ?_⟩
    simp only [TM2.stepAux]
    cases p v
    · exact (hb v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ha v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | push i fn _ ih =>
    obtain ⟨B, h⟩ := ih
    refine ⟨B + 1, fun v S => (h v (Function.update S i (fn v :: S i))).trans ?_⟩
    by_cases e : k = i
    · subst k; simp only [Function.update_self, List.length_cons]; omega
    · rw [Function.update_of_ne e]; omega
  | pop i fn _ ih =>
    obtain ⟨B, h⟩ := ih
    refine ⟨B, fun v S => (h (fn v (S i).head?) (Function.update S i (S i).tail)).trans ?_⟩
    by_cases e : k = i
    · subst k; simp
    · rw [Function.update_of_ne e]

private lemma output_len_bound {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (M : TM2ComputableInPolyTime ea eb f) :
    ∃ Q : Polynomial ℕ, ∀ x : α, (eb (f x)).length ≤ Q.eval (ea x).length := by
  let m := M.tm
  letI : DecidableEq m.K := m.kDecidableEq
  letI : Fintype m.Λ := m.ΛFin
  choose cost hcost using fun l : m.Λ => local_growth (m.m l) m.k₁
  let B := Finset.univ.sup cost
  have run_bound (s : ℕ) (cfg d : m.Cfg)
      (he : (flip bind m.step)^[s] (some cfg) = some d) :
      (d.stk m.k₁).length ≤ (cfg.stk m.k₁).length + s * B := by
    induction s generalizing cfg with
    | zero =>
      change some cfg = some d at he
      simp [Option.some.inj he]
    | succ s ih =>
      rw [Function.iterate_succ_apply] at he
      rcases cfg with ⟨_ | l, v, S⟩
      · have hz : (flip bind m.step)^[s] none = none :=
          Function.iterate_fixed (f := flip bind m.step) (x := none) rfl s
        change (flip bind m.step)^[s] none = some d at he
        rw [hz] at he
        contradiction
      · have hr := ih (TM2.stepAux (m.m l) v S) he
        have hc := hcost l v S
        have hl : cost l ≤ B := Finset.le_sup (f := cost) (Finset.mem_univ l)
        dsimp only
        rw [Nat.succ_mul]
        omega
  refine ⟨Polynomial.X + M.time * Polynomial.C B, fun x => ?_⟩
  let r := M.outputsFun x
  have hh := run_bound r.steps (initList m ((ea x).map M.inputAlphabet.invFun))
    (haltList m ((eb (f x)).map M.outputAlphabet.invFun)) r.evals_in_steps
  have ho : (haltList m ((eb (f x)).map M.outputAlphabet.invFun)).stk m.k₁ =
      (eb (f x)).map M.outputAlphabet.invFun := by simp [haltList]
  have hi (k : m.K) (xs : List (m.Γ m.k₀)) : ((initList m xs).stk k).length ≤ xs.length := by
    by_cases e : k = m.k₀
    · subst k; simp [initList]
    · simp [initList, e]
  have h0 := hi m.k₁ ((ea x).map M.inputAlphabet.invFun)
  rw [List.length_map] at h0
  rw [ho, List.length_map] at hh
  have ht : r.steps * B ≤ M.time.eval (ea x).length * B := Nat.mul_le_mul_right _ r.steps_le_m
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  omega

private lemma poly_mono (P : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) : P.eval m ≤ P.eval n := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

theorem tm2_poly_comp {α β γ : Type} {a : α → List Bool} {b : β → List Bool} {c : γ → List Bool}
    {f : α → β} {g : β → γ}
    (M₁ : TM2ComputableInPolyTime a b f) (M₂ : TM2ComputableInPolyTime b c g) :
    Nonempty (TM2ComputableInPolyTime a c (fun x => g (f x))) := by
  obtain ⟨Q, hQ⟩ := output_len_bound M₁
  let T : Polynomial ℕ :=
    M₁.time + Polynomial.C 2 * Q + Polynomial.C 2 + M₂.time.comp Q
  refine ⟨{
    tm := compTM M₁ M₂
    inputAlphabet := M₁.inputAlphabet
    outputAlphabet := M₂.outputAlphabet
    time := T
    outputsFun := fun x => by
      let r₁ := M₁.outputsFun x
      let r₂ := M₂.outputsFun (f x)
      let y := b (f x)
      have hinit : initList (compTM M₁ M₂) ((a x).map M₁.inputAlphabet.invFun) =
          embed1 M₁ M₂ (initList M₁.tm ((a x).map M₁.inputAlphabet.invFun)) := by
        simp only [initList, embed1, compTM]
        congr 1
        funext (k : CompK M₁ M₂)
        cases k with
        | inl j =>
          by_cases h : j = M₁.tm.k₀
          · subst h; simp [embedStk1]
          · simp [embedStk1, h]
        | inr j =>
          cases j <;> simp [embedStk1]
      have hmid : embed1 M₁ M₂ (haltList M₁.tm (y.map M₁.outputAlphabet.invFun)) =
          ⟨some CompΛ.copy1, (M₁.tm.initialState, M₂.tm.initialState, none),
            stkCopy1 M₁ M₂ y []⟩ := by
        simp only [embed1, haltList]
        congr 1
        funext (k : CompK M₁ M₂)
        cases k with
        | inl j =>
          by_cases h : j = M₁.tm.k₁
          · subst h; simp [embedStk1, stkCopy1]
          · simp [embedStk1, stkCopy1, h]
        | inr j => cases j <;> rfl
      have hhalt : embed2 M₁ M₂ (haltList M₂.tm ((c (g (f x))).map M₂.outputAlphabet.invFun)) =
          haltList (compTM M₁ M₂) ((c (g (f x))).map M₂.outputAlphabet.invFun) := by
        simp only [embed2, haltList, Option.map_none, compTM]
        congr 1
        funext (k : CompK M₁ M₂)
        cases k with
        | inl j => simp [embedStk2]
        | inr j =>
          cases j with
          | inl j =>
            by_cases h : j = M₂.tm.k₁
            · subst h; simp [embedStk2]
            · simp [embedStk2, h]
          | inr j => cases j; simp [embedStk2]
      have h1 := run_sim1 M₁ M₂ r₁.steps _ _ r₁.evals_in_steps
      have h2 := run_copy1 M₁ M₂ y [] none
      have h3 := run_copy2 M₁ M₂ y.reverse [] none
      have h4 := run_sim2 M₁ M₂ r₂.steps _ _ r₂.evals_in_steps
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
      let s1 := y.length + 1
      refine ⟨⟨r₂.steps + (s1 + (s1 + r₁.steps)), ?_⟩, ?_⟩
      · show (flip bind (compTM M₁ M₂).step)^[r₂.steps + (s1 + (s1 + r₁.steps))]
          (some (initList (compTM M₁ M₂) ((a x).map M₁.inputAlphabet.invFun))) =
          some (haltList (compTM M₁ M₂) ((c (g (f x))).map M₂.outputAlphabet.invFun))
        rw [hinit, Function.iterate_add_apply _ r₂.steps,
          Function.iterate_add_apply _ s1,
          Function.iterate_add_apply _ s1, h1, hmid, h2, h3, h4, hhalt]
      · have hle1 : r₁.steps ≤ M₁.time.eval (a x).length := r₁.steps_le_m
        have hley : y.length ≤ Q.eval (a x).length := hQ x
        have hle2 : r₂.steps ≤ (M₂.time.comp Q).eval (a x).length := by
          rw [Polynomial.eval_comp]
          exact r₂.steps_le_m.trans (poly_mono M₂.time hley)
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
  }⟩

end CompTM2

theorem OMA.solution : OMA.R_wpc_graph_isomorphism_in_p_R1.H1 := by
  refine ⟨OMA_wpc_gi_R1_H1.gadget, ?_, OMA_wpc_gi_R1_H1.gadget_iso, ?_⟩
  · intro g
    exact ⟨rfl,
      OMA_wpc_gi_R1_H1.gadget_regular g,
      OMA_wpc_gi_R1_H1.gadget_diam g,
      OMA_wpc_gi_R1_H1.gadget_clique g,
      OMA_wpc_gi_R1_H1.gadget_conn g⟩
  · intro a ⟨M₂⟩
    exact CompTM2.tm2_poly_comp OMA_wpc_gi_R1_H1.pairMachine_poly M₂
