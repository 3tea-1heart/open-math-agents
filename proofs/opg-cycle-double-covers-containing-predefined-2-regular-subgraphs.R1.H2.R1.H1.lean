import OMAReductions.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H2_R1

namespace Core
open OMA.S_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs
section Basic

/-- Membership bit of an edge (with `S`-bit `s` and colour `col`) in the even set indexed by
`r`: `C`, `A △ C`, `B △ C` or `A △ B △ C`. -/
def bit (s : Bool) (col : Fin 3) (r : Bool × Bool) : Bool :=
  s ^^ (r.1 && decide (col ≠ 2)) ^^ (r.2 && decide (col ≠ 1))

theorem bit_two : ∀ (s : Bool) (col : Fin 3), ∃ p q : Bool × Bool, p ≠ q ∧
    bit s col p = true ∧ bit s col q = true ∧
    ∀ r, bit s col r = true → r = p ∨ r = q := by
  decide

theorem bit_det : ∀ (s₁ s₂ : Bool) (c₁ c₂ : Fin 3) (p q : Bool × Bool), p ≠ q →
    bit s₁ c₁ p = true → bit s₁ c₁ q = true → bit s₂ c₂ p = true → bit s₂ c₂ q = true →
    c₁ = c₂ := by
  decide

theorem bit_even : ∀ (s : Fin 3 → Bool) (r : Bool × Bool),
    ((Finset.univ.filter fun i => s i = true).card = 0 ∨
      (Finset.univ.filter fun i => s i = true).card = 2) →
    ((Finset.univ.filter fun i => bit (s i) i r = true).card = 0 ∨
      (Finset.univ.filter fun i => bit (s i) i r = true).card = 2) := by
  decide

theorem bit_ff (s : Bool) (col : Fin 3) : bit s col (false, false) = s := by
  cases s <;> rfl

variable {V : Type} {G : SimpleGraph V}

open Classical in
/-- The `S`-bit of a pair of vertices. -/
noncomputable def sb (S : G.Subgraph) (u v : V) : Bool := decide (S.Adj u v)

theorem sb_iff (S : G.Subgraph) (u v : V) : sb S u v = true ↔ S.Adj u v := by
  unfold sb
  simp

theorem sb_comm (S : G.Subgraph) (u v : V) : sb S u v = sb S v u := by
  unfold sb
  exact decide_eq_decide.mpr ⟨fun h => h.symm, fun h => h.symm⟩

/-- The even subgraph indexed by `r`. -/
def X (G : SimpleGraph V) (c : Sym2 V → Fin 3) (S : G.Subgraph) (r : Bool × Bool) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ bit (sb S u v) (c s(u, v)) r = true
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap, sb_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

/-- The connected component of `u` in `X r`, as a subgraph of `G`. -/
def comp (c : Sym2 V → Fin 3) (S : G.Subgraph) (r : Bool × Bool) (u : V) :
    G.Subgraph where
  verts := {x | (X G c S r).Reachable u x}
  Adj x y := (X G c S r).Adj x y ∧ (X G c S r).Reachable u x
  adj_sub h := h.1.1
  edge_vert h := h.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.trans h.1.reachable⟩⟩

theorem comp_connected (c : Sym2 V → Fin 3) (S : G.Subgraph) (r : Bool × Bool)
    (u : V) : (comp c S r u).Connected := by
  have hu : u ∈ (comp c S r u).verts := SimpleGraph.Reachable.refl u
  have key : ∀ (a b : V) (p : (X G c S r).Walk a b) (ha : a ∈ (comp c S r u).verts),
      (comp c S r u).coe.Reachable ⟨a, ha⟩ ⟨b, (show (X G c S r).Reachable u b from
        ha.trans p.reachable)⟩ := by
    intro a b p
    induction p with
    | nil => intro ha; exact SimpleGraph.Reachable.refl _
    | cons h p ih =>
      intro ha
      have ha' : _ ∈ (comp c S r u).verts :=
        (show (X G c S r).Reachable u _ from ha.trans h.reachable)
      have hstep : (comp c S r u).coe.Adj ⟨_, ha⟩ ⟨_, ha'⟩ := ⟨h, ha⟩
      exact hstep.reachable.trans (ih ha')
  rw [SimpleGraph.Subgraph.connected_iff]
  refine ⟨?_, ⟨u, hu⟩⟩
  have hpre : (comp c S r u).coe.Preconnected := by
    intro x y
    obtain ⟨p⟩ := x.2
    obtain ⟨q⟩ := y.2
    exact (key u x.1 p hu).symm.trans (key u y.1 q hu)
  exact ⟨hpre⟩

/-- At each vertex of a properly 3-edge-coloured cubic graph the three colours appear on three
neighbours, and every neighbour is the one carrying its colour. -/
theorem rainbow [Fintype V] [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (c : Sym2 V → Fin 3)
    (hc : ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) (w : V) :
    ∃ y : Fin 3 → V, (∀ i, G.Adj w (y i)) ∧ (∀ i, c s(w, y i) = i) ∧
      ∀ z, G.Adj w z → z = y (c s(w, z)) := by
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := G.neighborFinset w)
    (t := (Finset.univ : Finset (Fin 3))) (fun a _ => c s(w, a))
    (fun _ _ => Finset.mem_univ _)
    (by
      intro a₁ a₂ ha₁ ha₂ heq
      by_contra hne
      exact hc w a₁ a₂ ((G.mem_neighborFinset w a₁).mp ha₁)
        ((G.mem_neighborFinset w a₂).mp ha₂) hne heq)
    (by rw [G.card_neighborFinset_eq_degree, hreg w]; simp)
  have hsurj' : ∀ i : Fin 3, ∃ a, G.Adj w a ∧ c s(w, a) = i := by
    intro i
    obtain ⟨a, ha, h⟩ := hsurj i (Finset.mem_univ _)
    exact ⟨a, (G.mem_neighborFinset w a).mp ha, h.symm⟩
  choose y hy hyc using hsurj'
  refine ⟨y, hy, hyc, ?_⟩
  intro z hz
  by_contra hne
  exact hc w z (y (c s(w, z))) hz (hy _) hne (by rw [hyc])

/-- Every vertex has degree `0` or `2` in each of the four even subgraphs. -/
theorem X_deg [Fintype V] [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (c : Sym2 V → Fin 3)
    (hc : ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w))
    (S : G.Subgraph) (hS : IsTwoRegular S) (r : Bool × Bool) (w : V)
    (hw : ∃ z, (X G c S r).Adj w z) : {z | (X G c S r).Adj w z}.ncard = 2 := by
  classical
  obtain ⟨y, hy, hyc, hyall⟩ := rainbow hreg c hc w
  have hyinj : Function.Injective y := by
    intro i j h
    rw [← hyc i, ← hyc j, h]
  have hset : {z | (X G c S r).Adj w z} =
      ↑((Finset.univ.filter fun i : Fin 3 => bit (sb S w (y i)) i r = true).image y) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hz, hb⟩
      refine ⟨c s(w, z), ?_, (hyall z hz).symm⟩
      rw [← hyall z hz]
      exact hb
    · rintro ⟨i, hi, rfl⟩
      refine ⟨hy i, ?_⟩
      rw [hyc i]
      exact hi
  have hP : (Finset.univ.filter fun i : Fin 3 => sb S w (y i) = true).card = 0 ∨
      (Finset.univ.filter fun i : Fin 3 => sb S w (y i) = true).card = 2 := by
    by_cases hwS : w ∈ S.verts
    · right
      have h2 := hS w hwS
      have hSset : S.neighborSet w =
          ↑((Finset.univ.filter fun i : Fin 3 => sb S w (y i) = true).image y) := by
        ext z
        simp only [SimpleGraph.Subgraph.mem_neighborSet, Finset.coe_image, Set.mem_image,
          Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, sb_iff]
        constructor
        · intro hz
          have hzG := S.adj_sub hz
          refine ⟨c s(w, z), ?_, (hyall z hzG).symm⟩
          rw [← hyall z hzG]
          exact hz
        · rintro ⟨i, hi, rfl⟩
          exact hi
      rw [hSset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hyinj] at h2
      exact h2
    · left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      rw [sb_iff] at hi
      exact hwS (S.edge_vert hi)
  have hE := bit_even (fun i => sb S w (y i)) r hP
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hyinj]
  rcases hE with h0 | h2
  · exfalso
    obtain ⟨z, hz⟩ := hw
    have hz' : z ∈ {z | (X G c S r).Adj w z} := hz
    rw [hset, Finset.mem_coe, Finset.mem_image] at hz'
    obtain ⟨i, hi, _⟩ := hz'
    exact Finset.card_ne_zero_of_mem hi h0
  · exact h2

/-- Two connected subgraphs whose neighbourhoods are saturated in the same graph `H` and
which share a vertex have the same vertices. -/
theorem sat_sub {H : SimpleGraph V} {K K' : G.Subgraph} (hK : K.Connected)
    (hsK : ∀ x ∈ K.verts, ∀ y, K.Adj x y ↔ H.Adj x y)
    (hsK' : ∀ x ∈ K'.verts, ∀ y, K'.Adj x y ↔ H.Adj x y) {u : V} (hu : u ∈ K.verts)
    (hu' : u ∈ K'.verts) : K.verts ⊆ K'.verts := by
  intro x hx
  obtain ⟨⟨hpre⟩, _⟩ := SimpleGraph.Subgraph.connected_iff.mp hK
  obtain ⟨p⟩ := hpre ⟨u, hu⟩ ⟨x, hx⟩
  have key : ∀ (a b : K.verts) (_ : K.coe.Walk a b), a.1 ∈ K'.verts → b.1 ∈ K'.verts := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h _ ih =>
      intro ha
      apply ih
      have h1 : H.Adj _ _ := (hsK _ (Subtype.prop _) _).mp h
      exact K'.edge_vert ((hsK' _ ha _).mpr h1).symm
  exact key _ _ p hu'

theorem sat_eq {H : SimpleGraph V} {K K' : G.Subgraph} (hK : K.Connected)
    (hK' : K'.Connected) (hsK : ∀ x ∈ K.verts, ∀ y, K.Adj x y ↔ H.Adj x y)
    (hsK' : ∀ x ∈ K'.verts, ∀ y, K'.Adj x y ↔ H.Adj x y) {u : V} (hu : u ∈ K.verts)
    (hu' : u ∈ K'.verts) : K = K' := by
  have hv : K.verts = K'.verts :=
    Set.Subset.antisymm (sat_sub hK hsK hsK' hu hu') (sat_sub hK' hsK' hsK hu' hu)
  refine SimpleGraph.Subgraph.ext hv ?_
  funext x y
  apply propext
  by_cases hx : x ∈ K.verts
  · rw [hsK x hx, hsK' x (hv ▸ hx)]
  · have hx' : x ∉ K'.verts := hv ▸ hx
    exact iff_of_false (fun h => hx (K.edge_vert h)) (fun h => hx' (K'.edge_vert h))

/-- **3-edge-colourable case.** A properly 3-edge-coloured cubic graph has, for every
2-regular subgraph `S`, a cycle double cover containing every cycle of `S`. -/
theorem core [Fintype V] [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (c : Sym2 V → Fin 3)
    (hc : ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w))
    (S : G.Subgraph) (hS : IsTwoRegular S) :
    ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
      (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
      ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞 := by
  classical
  let 𝒞 : Set G.Subgraph := {K | IsCycleSubgraph K ∧
    ∃ r, ∀ x ∈ K.verts, ∀ y, K.Adj x y ↔ (X G c S r).Adj x y}
  have hcomp : ∀ r u v, (X G c S r).Adj u v → comp c S r u ∈ 𝒞 := by
    intro r u v huv
    refine ⟨⟨comp_connected c S r u, ?_⟩, r, fun x hx y => ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩⟩
    intro x hx
    have hn : (comp c S r u).neighborSet x = {z | (X G c S r).Adj x z} := by
      ext z
      exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
    rw [hn]
    apply X_deg hreg c hc S hS r x
    by_cases hxu : x = u
    · subst hxu
      exact ⟨v, huv⟩
    · obtain ⟨p⟩ := (show (X G c S r).Reachable u x from hx).symm
      cases p with
      | nil => exact absurd rfl hxu
      | cons h _ => exact ⟨_, h⟩
  refine ⟨𝒞, fun C hC => hC.1, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h u v =>
    have huv : G.Adj u v := he
    obtain ⟨p, q, hpq, hp, hq, hall⟩ := bit_two (sb S u v) (c s(u, v))
    have hXp : (X G c S p).Adj u v := ⟨huv, hp⟩
    have hXq : (X G c S q).Adj u v := ⟨huv, hq⟩
    have hKp := hcomp p u v hXp
    have hKq := hcomp q u v hXq
    have hu_p : u ∈ (comp c S p u).verts := SimpleGraph.Reachable.refl u
    have hne : comp c S p u ≠ comp c S q u := by
      intro heq
      obtain ⟨y₁, y₂, hy12, hys⟩ := Set.ncard_eq_two.mp (hKp.1.2 u hu_p)
      have hy1 : (comp c S p u).Adj u y₁ := by
        have : y₁ ∈ (comp c S p u).neighborSet u := by rw [hys]; exact Set.mem_insert _ _
        exact this
      have hy2 : (comp c S p u).Adj u y₂ := by
        have : y₂ ∈ (comp c S p u).neighborSet u := by
          rw [hys]; exact Set.mem_insert_of_mem _ rfl
        exact this
      have hy1' : (comp c S q u).Adj u y₁ := heq ▸ hy1
      have hy2' : (comp c S q u).Adj u y₂ := heq ▸ hy2
      exact hc u y₁ y₂ hy1.1.1 hy2.1.1 hy12
        (bit_det _ _ _ _ p q hpq hy1.1.2 hy1'.1.2 hy2.1.2 hy2'.1.2)
    have hset : {C ∈ 𝒞 | s(u, v) ∈ C.edgeSet} = {comp c S p u, comp c S q u} := by
      ext K
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hKc, r, hr⟩, hK⟩
        have hKuv : K.Adj u v := hK
        have huK : u ∈ K.verts := K.edge_vert hKuv
        have hXr : (X G c S r).Adj u v := (hr u huK v).mp hKuv
        rcases hall r hXr.2 with h | h
        · left
          subst h
          exact sat_eq hKc.1 (comp_connected c S _ u) hr
            (fun x hx y => ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩) huK (SimpleGraph.Reachable.refl u)
        · right
          subst h
          exact sat_eq hKc.1 (comp_connected c S _ u) hr
            (fun x hx y => ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩) huK (SimpleGraph.Reachable.refl u)
      · rintro (rfl | rfl)
        · exact ⟨hKp, ⟨hXp, SimpleGraph.Reachable.refl u⟩⟩
        · exact ⟨hKq, ⟨hXq, SimpleGraph.Reachable.refl u⟩⟩
    rw [hset, Set.ncard_pair hne]
  · intro C hCS hC
    refine ⟨hC, (false, false), ?_⟩
    intro x hx y
    show C.Adj x y ↔ G.Adj x y ∧ bit (sb S x y) (c s(x, y)) (false, false) = true
    rw [bit_ff, sb_iff]
    constructor
    · intro h
      exact ⟨C.adj_sub h, hCS.2 h⟩
    · rintro ⟨_, hxy⟩
      have hsub : C.neighborSet x ⊆ S.neighborSet x := fun _ h => hCS.2 h
      have heq : C.neighborSet x = S.neighborSet x :=
        Set.eq_of_subset_of_ncard_le hsub (by rw [hS x (hCS.1 hx), hC.2 x hx])
      have hy : y ∈ S.neighborSet x := hxy
      rw [← heq] at hy
      exact hy

end Basic
end Core

namespace CubT

def bit (g i j : ℕ) : Bool := g.testBit (10 * i + j)
def setb (g i j : ℕ) : ℕ := g ||| (1 <<< (10 * i + j)) ||| (1 <<< (10 * j + i))
def row (g i : ℕ) : ℕ := (g >>> (10 * i)) % 1024
def pop (x : ℕ) : ℕ := (List.range 10).countP (fun j => x.testBit j)
def deg (g i : ℕ) : ℕ := pop (row g i)

def edges (g n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => ((List.range n).filter fun j => i < j && bit g i j).map fun j => (i, j)

-- coloring: used masks for colors 0,1,2
def tryc (c u m : ℕ) (k : ℕ → Option (List ℕ)) (rest : Option (List ℕ)) : Option (List ℕ) :=
  if u &&& m = 0 then
    match k (u ||| m) with
    | some cs => some (c :: cs)
    | none => rest
  else rest

def colr : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Option (List ℕ)
  | [], _, _, _ => some []
  | (a, b) :: es, u0, u1, u2 =>
    let m := (1 <<< a) ||| (1 <<< b)
    tryc 0 u0 m (fun v => colr es v u1 u2)
      (tryc 1 u1 m (fun v => colr es u0 v u2)
        (tryc 2 u2 m (fun v => colr es u0 u1 v) none))

-- prefix cut of size 1
def cross (g n k : ℕ) : ℕ := ((edges g n).filter fun e => e.1 < k && k ≤ e.2).length
def bridge (g n : ℕ) : Bool := (List.range n).any fun k => 2 ≤ k && k + 2 ≤ n && cross g n k == 1

def leaf (g n : ℕ) : Bool := (colr (edges g n) 0 0 0).isSome || bridge g n

-- subsets of a list
def subs : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: xs => let s := subs xs; s ++ s.map (x :: ·)

def addAll (g i : ℕ) (l : List ℕ) : ℕ := l.foldl (fun g j => setb g i j) g

def go (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, i, nxt, g =>
    if i = n then (if nxt = n then leaf g n else true)
    else if nxt ≤ i then true
    else
      let need := 3 - deg g i
      let old := (List.range' (i + 1) (nxt - (i + 1))).filter fun j => !bit g i j && deg g j < 3
      (subs old).all fun c =>
        if c.length ≤ need && nxt + (need - c.length) ≤ n then
          let nw := need - c.length
          go n fuel (i + 1) (nxt + nw) (addAll g i (c ++ List.range' nxt nw))
        else true

def init : ℕ := setb (setb (setb (setb 0 0 1) 0 2) 1 2) 0 3
def all (n : ℕ) : Bool := go n (n + 1) 1 4 init


lemma mem_subs {l c : List ℕ} (h : c.Sublist l) : c ∈ subs l := by
  induction h with
  | slnil => simp [subs]
  | cons x _ ih => simp [subs, ih]
  | cons_cons x _ ih => simp [subs, ih]

lemma testBit_setb (g i j x y : ℕ) (hj : j < 10) (hi : i < 10) (hy : y < 10) :
    bit (setb g i j) x y = (bit g x y || decide (x = i ∧ y = j) || decide (x = j ∧ y = i)) := by
  simp only [bit, setb, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  have h1 : decide (10 * i + j = 10 * x + y) = decide (x = i ∧ y = j) := by
    rw [decide_eq_decide]; omega
  have h2 : decide (10 * j + i = 10 * x + y) = decide (x = j ∧ y = i) := by
    rw [decide_eq_decide]; omega
  rw [h1, h2]

lemma row_testBit (g i j : ℕ) (hj : j < 10) : (row g i).testBit j = bit g i j := by
  simp only [row, bit]
  rw [show (1024:ℕ) = 2^10 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hj]

lemma deg_eq (g i : ℕ) : deg g i = ((Finset.range 10).filter fun j => bit g i j).card := by
  simp only [deg, pop]
  rw [List.countP_eq_length_filter]
  have : ((Finset.range 10).filter fun j => bit g i j) = ((List.range 10).filter fun j => (row g i).testBit j).toFinset := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter, List.mem_range]
    constructor <;> rintro ⟨h1,h2⟩ <;> refine ⟨h1, ?_⟩
    · rwa [row_testBit _ _ _ h1]
    · rwa [row_testBit _ _ _ h1] at h2
  rw [this, List.toFinset_card_of_nodup (List.nodup_range.filter _)]

def used (u0 u1 u2 : ℕ) : ℕ → ℕ
  | 0 => u0 | 1 => u1 | _ => u2

lemma colr_spec : ∀ (es : List (ℕ × ℕ)) (u0 u1 u2 : ℕ) (cs : List ℕ), colr es u0 u1 u2 = some cs →
    cs.length = es.length ∧
    (∀ t (ht : t < es.length), cs.getD t 0 < 3 ∧
      (used u0 u1 u2 (cs.getD t 0)).testBit es[t].1 = false ∧
      (used u0 u1 u2 (cs.getD t 0)).testBit es[t].2 = false) ∧
    ∀ s t (hs : s < es.length) (ht : t < es.length), s < t → cs.getD s 0 = cs.getD t 0 →
      es[s].1 ≠ es[t].1 ∧ es[s].1 ≠ es[t].2 ∧ es[s].2 ≠ es[t].1 ∧ es[s].2 ≠ es[t].2 := by
  intro es
  induction es with
  | nil => intro u0 u1 u2 cs h; simp [colr] at h; subst h; simp
  | cons e es ih =>
    intro u0 u1 u2 cs h
    obtain ⟨a, b⟩ := e
    have step : ∀ c v0 v1 v2, c < 3 → (used u0 u1 u2 c &&& ((1 <<< a) ||| (1 <<< b))) = 0 →
        (∀ d, d < 3 → used v0 v1 v2 d = if d = c then used u0 u1 u2 d ||| ((1 <<< a) ||| (1 <<< b)) else used u0 u1 u2 d) →
        (colr es v0 v1 v2).map (c :: ·) = some cs →
        cs.length = ((a, b) :: es).length ∧
        (∀ t (ht : t < ((a, b) :: es).length), cs.getD t 0 < 3 ∧
          (used u0 u1 u2 (cs.getD t 0)).testBit ((a, b) :: es)[t].1 = false ∧
          (used u0 u1 u2 (cs.getD t 0)).testBit ((a, b) :: es)[t].2 = false) ∧
        ∀ s t (hs : s < ((a, b) :: es).length) (ht : t < ((a, b) :: es).length), s < t → cs.getD s 0 = cs.getD t 0 →
          ((a, b) :: es)[s].1 ≠ ((a, b) :: es)[t].1 ∧ ((a, b) :: es)[s].1 ≠ ((a, b) :: es)[t].2 ∧
          ((a, b) :: es)[s].2 ≠ ((a, b) :: es)[t].1 ∧ ((a, b) :: es)[s].2 ≠ ((a, b) :: es)[t].2 := by
      intro c v0 v1 v2 hc hfree hv hm
      obtain ⟨cs', hcs', rfl⟩ := Option.map_eq_some_iff.mp hm
      obtain ⟨hl, h1, h2⟩ := ih v0 v1 v2 cs' hcs'
      have fa : (used u0 u1 u2 c).testBit a = false := by
        have := congrArg (fun z => Nat.testBit z a) hfree
        simpa [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] using this
      have fb : (used u0 u1 u2 c).testBit b = false := by
        have := congrArg (fun z => Nat.testBit z b) hfree
        simpa [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] using this
      refine ⟨by simp [hl], ?_, ?_⟩
      · intro t ht
        cases t with
        | zero => exact ⟨hc, fa, fb⟩
        | succ t =>
          obtain ⟨hd, ha, hb⟩ := h1 t (by simpa using ht)
          simp only [List.getD_cons_succ, List.getElem_cons_succ]
          rw [hv _ hd] at ha hb
          split_ifs at ha hb
          · simp only [Nat.testBit_or, Bool.or_eq_false_iff] at ha hb
            exact ⟨hd, ha.1, hb.1⟩
          · exact ⟨hd, ha, hb⟩
      · intro s t hs ht hst heq
        cases s with
        | zero =>
          cases t with
          | zero => omega
          | succ t =>
            obtain ⟨hd, ha, hb⟩ := h1 t (by simpa using ht)
            simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            rw [hv _ hd, if_pos heq.symm] at ha hb
            simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] at ha hb
            omega
        | succ s =>
          cases t with
          | zero => omega
          | succ t =>
            exact h2 s t (by simpa using hs) (by simpa using ht) (by omega) heq
    have tc : ∀ c u m k rest, tryc c u m k rest = some cs →
        (u &&& m = 0 ∧ (k (u ||| m)).map (c :: ·) = some cs) ∨ rest = some cs := by
      intro c u m k rest h
      unfold tryc at h
      split_ifs at h with hu
      · split at h
        · rename_i cs' hk; exact Or.inl ⟨hu, by rw [hk]; exact h⟩
        · exact Or.inr h
      · exact Or.inr h
    simp only [colr] at h
    rcases tc _ _ _ _ _ h with ⟨hf, hm⟩ | h
    · exact step 0 _ _ _ (by omega) hf (by intro d hd; interval_cases d <;> rfl) hm
    rcases tc _ _ _ _ _ h with ⟨hf, hm⟩ | h
    · exact step 1 _ _ _ (by omega) hf (by intro d hd; interval_cases d <;> rfl) hm
    rcases tc _ _ _ _ _ h with ⟨hf, hm⟩ | h
    · exact step 2 _ _ _ (by omega) hf (by intro d hd; interval_cases d <;> rfl) hm
    simp at h

lemma mem_edges {g n a b : ℕ} : (a, b) ∈ edges g n ↔ a < b ∧ b < n ∧ bit g a b := by
  simp only [edges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, _, j, ⟨hj, hij, hb⟩, rfl, rfl⟩; exact ⟨hij, hj, hb⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨a, by omega, b, ⟨h2, h1, h3⟩, rfl, rfl⟩

lemma addAll_bit (i : ℕ) (hi : i < 10) : ∀ (l : List ℕ) (g x y : ℕ), (∀ j ∈ l, j < 10) → y < 10 →
    bit (addAll g i l) x y = (bit g x y || decide (x = i ∧ y ∈ l) || decide (y = i ∧ x ∈ l)) := by
  intro l
  induction l with
  | nil => intro g x y _ _; simp [addAll]
  | cons j l ih =>
    intro g x y hl hy
    simp only [addAll, List.foldl_cons] at ih ⊢
    rw [ih _ x y (fun k hk => hl k (List.mem_cons_of_mem _ hk)) hy,
      testBit_setb g i j x y (hl j (by simp)) hi hy]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    tauto

structure Canon (n G0 : ℕ) : Prop where
  hn : n ≤ 10
  hn6 : 6 ≤ n
  sym : ∀ x y, x < 10 → y < 10 → bit G0 x y = bit G0 y x
  out : ∀ x y, x < 10 → y < 10 → bit G0 x y → x < n ∧ y < n ∧ x ≠ y
  deg3 : ∀ x, x < n → deg G0 x = 3
  e01 : bit G0 0 1
  e02 : bit G0 0 2
  e12 : bit G0 1 2
  e03 : bit G0 0 3
  par : ∀ v, 4 ≤ v → v < n → ∃ p, p < v ∧ bit G0 p v
  mono : ∀ u v p, 4 ≤ u → u < v → v < n → p < 10 → bit G0 p v → ∃ q, q ≤ p ∧ bit G0 q u

lemma init_bit (x y : ℕ) (hy : y < 10) : bit init x y = decide
    ((x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨ (y = 0 ∧ (x = 1 ∨ x = 2 ∨ x = 3)) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) := by
  simp only [init]
  rw [testBit_setb _ _ _ _ _ (by omega) (by omega) hy, testBit_setb _ _ _ _ _ (by omega) (by omega) hy,
    testBit_setb _ _ _ _ _ (by omega) (by omega) hy, testBit_setb _ _ _ _ _ (by omega) (by omega) hy]
  apply Bool.eq_iff_iff.mpr
  simp only [bit, Nat.zero_testBit, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
  omega

def Inv (n G0 i nxt g : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ n ∧ 4 ≤ nxt ∧ nxt ≤ n ∧
  (∀ v, 4 ≤ v → v < n → (v < nxt ↔ ∃ p, p < i ∧ bit G0 p v)) ∧
  ∀ x y, x < 10 → y < 10 → bit g x y = (bit init x y || (bit G0 x y && decide (x < i ∨ y < i)))

lemma inv_sub {n G0 i nxt g : ℕ} (C : Canon n G0) (I : Inv n G0 i nxt g) {x y : ℕ}
    (hx : x < 10) (hy : y < 10) (h : bit g x y) : bit G0 x y := by
  rw [I.2.2.2.2.2 x y hx hy] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · rw [init_bit x y hy] at h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [C.e01, C.e02, C.e03, (C.sym 0 1 (by omega) (by omega)) ▸ C.e01,
      (C.sym 0 2 (by omega) (by omega)) ▸ C.e02, (C.sym 0 3 (by omega) (by omega)) ▸ C.e03,
      C.e12, (C.sym 1 2 (by omega) (by omega)) ▸ C.e12]
  · exact h.1

lemma deg_le {g h x : ℕ} (H : ∀ y, y < 10 → bit g x y → bit h x y) : deg g x ≤ deg h x := by
  rw [deg_eq, deg_eq]
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
  exact ⟨hy.1, H y hy.1 hy.2⟩

lemma go_spec {n G0 : ℕ} (C : Canon n G0) : ∀ fuel i nxt g, Inv n G0 i nxt g → go n fuel i nxt g = true →
    ∃ g', (∀ x y, x < 10 → y < 10 → bit g' x y = bit G0 x y) ∧ leaf g' n = true := by
  intro fuel
  induction fuel with
  | zero => intro i nxt g _ h; simp [go] at h
  | succ fuel ih =>
    intro i nxt g I h
    have hn := C.hn
    have hn6 := C.hn6
    obtain ⟨hi1, hin, hx4, hxn, hfr, hg⟩ := id I
    unfold go at h
    by_cases hi : i = n
    · subst hi
      have hnx : nxt = i := by
        by_contra hne
        have := (hfr nxt hx4 (by omega)).mpr (by
          obtain ⟨p, hp, hb⟩ := C.par nxt hx4 (by omega); exact ⟨p, by omega, hb⟩)
        omega
      rw [if_pos rfl, if_pos hnx] at h
      refine ⟨g, fun x y hx hy => ?_, h⟩
      apply Bool.eq_iff_iff.mpr
      refine ⟨inv_sub C I hx hy, fun hb => ?_⟩
      rw [hg x y hx hy]
      have := C.out x y hx hy hb
      simp [hb, this.1]
    rw [if_neg hi] at h
    have hlt : i < nxt := by
      by_contra hle
      have : ∃ p, p < i ∧ bit G0 p i := C.par i (by omega) (by omega)
      have := (hfr i (by omega) (by omega)).mp
      have := (hfr i (by omega) (by omega)).mpr ‹_›
      omega
    rw [if_neg (by omega)] at h
    simp only at h
    set need := 3 - deg g i
    set old := (List.range' (i + 1) (nxt - (i + 1))).filter fun j => !bit g i j && deg g j < 3
    set c := old.filter fun j => bit G0 i j
    -- new frontier
    have hnew : ∀ v, nxt ≤ v → v < n → (bit G0 i v ↔ ∀ u, nxt ≤ u → u ≤ v → bit G0 i u) := by
      intro v hv hvn
      refine ⟨fun hb u hu huv => ?_, fun H => H v hv le_rfl⟩
      rcases eq_or_lt_of_le huv with rfl | huv
      · exact hb
      obtain ⟨q, hq, hqb⟩ := C.mono u v i (by omega) huv hvn (by omega) hb
      have : ¬ q < i := fun hqi => by
        have := (hfr u (by omega) (by omega)).mpr ⟨q, hqi, hqb⟩; omega
      obtain rfl : q = i := by omega
      exact hqb
    set nw := ((Finset.Ico nxt n).filter fun v => bit G0 i v).card
    have hnw : nxt + nw ≤ n := by
      have := Finset.card_filter_le (Finset.Ico nxt n) (fun v => bit G0 i v)
      simp only [Nat.card_Ico] at this; omega
    have hblk : ∀ v, nxt ≤ v → v < n → (bit G0 i v ↔ v < nxt + nw) := by
      intro v hv hvn
      constructor
      · intro hb
        have hs : Finset.Ico nxt (v + 1) ⊆ (Finset.Ico nxt n).filter fun v => bit G0 i v := by
          intro u hu
          simp only [Finset.mem_Ico, Finset.mem_filter] at hu ⊢
          exact ⟨⟨hu.1, by omega⟩, (hnew v hv hvn).mp hb u hu.1 (by omega)⟩
        have := Finset.card_le_card hs
        simp only [Nat.card_Ico] at this; omega
      · intro hv'
        by_contra hb
        have hs : ((Finset.Ico nxt n).filter fun v => bit G0 i v) ⊆ Finset.Ico nxt v := by
          intro u hu
          simp only [Finset.mem_Ico, Finset.mem_filter] at hu ⊢
          refine ⟨hu.1.1, ?_⟩
          by_contra hle
          exact hb ((hnew u hu.1.1 hu.1.2).mp hu.2 v hv (by omega))
        have := Finset.card_le_card hs
        simp only [Nat.card_Ico] at this; omega
    have hgold : ∀ j, j < 10 → (bit g i j ↔ bit G0 i j ∧ (j < i ∨ bit init i j)) := by
      intro j hj
      rw [hg i j (by omega) hj]
      constructor
      · intro hb
        refine ⟨inv_sub C I (by omega) hj (by rw [hg i j (by omega) hj]; exact hb), ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
        rcases hb with hb | ⟨_, hb | hb⟩
        · exact Or.inr hb
        · omega
        · exact Or.inl hb
      · rintro ⟨hb, hb' | hb'⟩ <;> simp [hb, hb']
    have hinit : ∀ j, j < 10 → bit init i j → j < 4 := by
      intro j hj hb
      rw [init_bit i j hj] at hb; simp at hb; omega
    have hcnd : c.Nodup := ((List.nodup_range').filter _).filter _
    have hcmem : ∀ j, j ∈ c ↔ i < j ∧ j < nxt ∧ bit G0 i j ∧ ¬ bit g i j := by
      intro j
      simp only [c, old, List.mem_filter, List.mem_range'_1, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3, _⟩, h4⟩; exact ⟨by omega, by omega, h4, by simp [h3]⟩
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨⟨⟨by omega, by omega⟩, by simpa using h4, ?_⟩, h3⟩
        have : deg g j < deg G0 j := by
          rw [deg_eq, deg_eq]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨i, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨by omega, (C.sym i j (by omega) (by omega)) ▸ h3⟩
            · simp only [Finset.mem_filter, Finset.mem_range, not_and]
              intro _ hb
              apply h4
              rw [hg i j (by omega) (by omega)]
              rw [hg j i (by omega) (by omega)] at hb
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
              rcases hb with hb | ⟨hb, hb'⟩
              · left; rw [init_bit j i (by omega)] at hb; rw [init_bit i j (by omega)]
                simp at hb ⊢; omega
              · right; exact ⟨(C.sym j i (by omega) (by omega)) ▸ hb, hb'.symm⟩
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
            exact ⟨hy.1, inv_sub C I (by omega) hy.1 hy.2⟩
        rw [C.deg3 j (by omega)] at this; exact this
    have hcount : deg g i + c.length + nw = 3 := by
      rw [← C.deg3 i (by omega), deg_eq, deg_eq, ← List.toFinset_card_of_nodup hcnd]
      have e : ((Finset.range 10).filter fun j => bit G0 i j) =
          ((Finset.range 10).filter fun j => bit g i j) ∪ c.toFinset ∪ Finset.Ico nxt (nxt + nw) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, List.mem_toFinset, hcmem,
          Finset.mem_Ico]
        constructor
        · rintro ⟨hj, hb⟩
          by_cases hgj : bit g i j
          · exact Or.inl (Or.inl ⟨hj, hgj⟩)
          have hij : i < j := by
            have := C.out i j (by omega) hj hb
            by_contra hle
            exact hgj ((hgold j hj).mpr ⟨hb, Or.inl (by omega)⟩)
          by_cases hjn : j < nxt
          · exact Or.inl (Or.inr ⟨hij, hjn, hb, hgj⟩)
          · exact Or.inr ⟨by omega, (hblk j (by omega) (C.out i j (by omega) hj hb).2.1).mp hb⟩
        · rintro ((⟨hj, hb⟩ | ⟨_, h2, hb, _⟩) | ⟨h1, h2⟩)
          · exact ⟨hj, inv_sub C I (by omega) hj hb⟩
          · exact ⟨by omega, hb⟩
          · exact ⟨by omega, (hblk j h1 (by omega)).mpr h2⟩
      rw [e, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Nat.card_Ico]
      · omega
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, List.mem_toFinset, hcmem] at h1 h2
        exact h2.2.2.2 h1.2
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, List.mem_toFinset, hcmem,
          Finset.mem_Ico] at h1 h2
        rcases h1 with ⟨hj, hb⟩ | h1
        · rcases ((hgold j hj).mp hb).2 with h3 | h3
          · omega
          · have := hinit j hj h3; omega
        · omega
    have hcm : c ∈ subs old := mem_subs List.filter_sublist
    rw [List.all_eq_true] at h
    have h := h c hcm
    have hcond : (decide (c.length ≤ need) && decide (nxt + (need - c.length) ≤ n)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [if_pos hcond] at h
    have hnw' : need - c.length = nw := by omega
    simp only [hnw'] at h
    apply ih (i + 1) (nxt + nw) _ _ h
    refine ⟨by omega, by omega, by omega, hnw, ?_, ?_⟩
    · intro v hv hvn
      constructor
      · intro hlt'
        by_cases hvx : v < nxt
        · obtain ⟨p, hp, hb⟩ := (hfr v hv hvn).mp hvx; exact ⟨p, by omega, hb⟩
        · exact ⟨i, by omega, (hblk v (by omega) hvn).mpr hlt'⟩
      · rintro ⟨p, hp, hb⟩
        by_cases hvx : v < nxt
        · omega
        by_cases hpi : p < i
        · exact absurd ((hfr v hv hvn).mpr ⟨p, hpi, hb⟩) hvx
        obtain rfl : p = i := by omega
        exact (hblk v (by omega) hvn).mp hb
    · intro x y hx hy
      have hl : ∀ j ∈ c ++ List.range' nxt nw, j < 10 := by
        intro j hj
        simp only [List.mem_append, hcmem, List.mem_range'_1] at hj; omega
      rw [addAll_bit i (by omega) _ g x y hl hy]
      have key : ∀ j, j < 10 → ((bit g i j ∨ j ∈ c ++ List.range' nxt nw) ↔ bit G0 i j) := by
        intro j hj
        simp only [List.mem_append, hcmem, List.mem_range'_1]
        constructor
        · rintro (hb | ⟨_, _, hb, _⟩ | ⟨h1, h2⟩)
          · exact inv_sub C I (by omega) hj hb
          · exact hb
          · exact (hblk j h1 (by omega)).mpr (by omega)
        · intro hb
          by_cases hgj : bit g i j
          · exact Or.inl hgj
          have hij : i < j := by
            have := C.out i j (by omega) hj hb
            by_contra hle
            exact hgj ((hgold j hj).mpr ⟨hb, Or.inl (by omega)⟩)
          by_cases hjn : j < nxt
          · exact Or.inr (Or.inl ⟨hij, hjn, hb, hgj⟩)
          · have := (hblk j (by omega) (C.out i j (by omega) hj hb).2.1).mp hb
            exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      have gsym : bit g x y = bit g y x := by
        rw [hg x y hx hy, hg y x hy hx, C.sym x y hx hy, init_bit x y hy, init_bit y x hx]
        congr 1
        · rw [decide_eq_decide]; omega
        · congr 1; rw [decide_eq_decide]; tauto
      apply Bool.eq_iff_iff.mpr
      rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true]
      simp only [decide_eq_true_eq]
      by_cases hxi : x = i
      · subst hxi
        have hk := key y hy
        constructor
        · rintro ((hb | ⟨_, hb⟩) | ⟨rfl, hb⟩)
          · exact Or.inr ⟨hk.mp (Or.inl hb), Or.inl (by omega)⟩
          · exact Or.inr ⟨hk.mp (Or.inr hb), Or.inl (by omega)⟩
          · exact Or.inr ⟨hk.mp (Or.inr hb), Or.inl (by omega)⟩
        · intro hb
          have hb' : bit G0 x y := by
            rcases hb with hb | hb
            · exact inv_sub C I hx hy (by rw [hg x y hx hy, hb]; rfl)
            · exact hb.1
          rcases hk.mpr hb' with h1 | h1
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr ⟨rfl, h1⟩)
      by_cases hyi : y = i
      · subst hyi
        have hk := key x hx
        rw [gsym, C.sym x y hx hy]
        constructor
        · rintro ((hb | ⟨h1, _⟩) | ⟨_, hb⟩)
          · exact Or.inr ⟨hk.mp (Or.inl hb), Or.inr (by omega)⟩
          · exact absurd h1 hxi
          · exact Or.inr ⟨hk.mp (Or.inr hb), Or.inr (by omega)⟩
        · intro hb
          have hb' : bit G0 y x := by
            rcases hb with hb | hb
            · apply inv_sub C I hy hx
              rw [hg y x hy hx, init_bit y x hx]
              rw [init_bit x y hy] at hb
              simp at hb; simp; omega
            · exact hb.1
          rcases hk.mpr hb' with h1 | h1
          · exact Or.inl (Or.inl h1)
          · exact Or.inr ⟨rfl, h1⟩
      rw [hg x y hx hy]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hxi, hyi, false_and, or_false]
      have : (x < i ∨ y < i) ↔ (x < i + 1 ∨ y < i + 1) := by omega
      rw [this]

def encRow (f : ℕ → ℕ → Bool) (x : ℕ) : ℕ :=
  (List.range 10).foldl (fun acc y => if f x y then acc ||| (1 <<< (10 * x + y)) else acc) 0

lemma encRow_bit (f : ℕ → ℕ → Bool) (x : ℕ) (a b : ℕ) (hb : b < 10) :
    bit (encRow f x) a b = (decide (a = x) && f x b) := by
  have H : ∀ (l : List ℕ) (acc : ℕ), (∀ y ∈ l, y < 10) →
      bit (l.foldl (fun acc y => if f x y then acc ||| (1 <<< (10 * x + y)) else acc) acc) a b =
        (bit acc a b || (decide (a = x ∧ b ∈ l) && f x b)) := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons y l ih =>
      intro acc hl
      rw [List.foldl_cons, ih _ (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
      have hy := hl y (by simp)
      split_ifs with hf
      · simp only [bit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
        have : decide (10 * x + y = 10 * a + b) = decide (a = x ∧ b = y) := by
          rw [decide_eq_decide]; omega
        rw [this]
        by_cases hby : b = y
        · subst hby; simp [hf]; tauto
        · simp [hby]
      · by_cases hby : b = y
        · subst hby; simp [hf]
        · simp [hby]
  unfold encRow
  rw [H _ _ (fun y hy => List.mem_range.mp hy)]
  simp [bit, hb]

def enc (f : ℕ → ℕ → Bool) : ℕ := (List.range 10).foldl (fun acc x => acc ||| encRow f x) 0

lemma enc_bit (f : ℕ → ℕ → Bool) (a b : ℕ) (ha : a < 10) (hb : b < 10) : bit (enc f) a b = f a b := by
  have H : ∀ (l : List ℕ) (acc : ℕ),
      bit (l.foldl (fun acc x => acc ||| encRow f x) acc) a b = (bit acc a b || (decide (a ∈ l) && f a b)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x l ih =>
      intro acc
      rw [List.foldl_cons, ih]
      have : bit (acc ||| encRow f x) a b = (bit acc a b || bit (encRow f x) a b) := by
        simp [bit, Nat.testBit_or]
      rw [this, encRow_bit f x a b hb]
      by_cases hax : a = x
      · subst hax; simp; tauto
      · simp [hax]
  unfold enc
  rw [H]
  simp [bit, ha]

lemma inv0 {n G0 : ℕ} (C : Canon n G0) : Inv n G0 1 4 init := by
  have hn6 := C.hn6
  have h0 : ∀ j, j < 10 → bit G0 0 j → j = 1 ∨ j = 2 ∨ j = 3 := by
    intro j hj hb
    have hd := C.deg3 0 (by omega)
    rw [deg_eq] at hd
    have hs : ({1, 2, 3} : Finset ℕ) ⊆ (Finset.range 10).filter fun j => bit G0 0 j := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [C.e01, C.e02, C.e03]
    have he := Finset.eq_of_subset_of_card_le hs (by rw [hd]; decide)
    have : j ∈ ({1, 2, 3} : Finset ℕ) := by rw [he]; simp [hj, hb]
    simpa using this
  refine ⟨le_rfl, by omega, le_rfl, by omega, ?_, ?_⟩
  · intro v hv hvn
    constructor
    · intro h; omega
    · rintro ⟨p, hp, hb⟩
      obtain rfl : p = 0 := by omega
      have := h0 v (by have := C.hn; omega) hb; omega
  · intro x y hx hy
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨Or.inl, ?_⟩
    rintro (h | ⟨hb, h | h⟩)
    · exact h
    · obtain rfl : x = 0 := by omega
      rw [init_bit 0 y hy]; simp; exact h0 y hy hb
    · obtain rfl : y = 0 := by omega
      rw [C.sym x 0 hx hy] at hb
      rw [init_bit x 0 hy]; simp; exact h0 x hx hb

lemma all_ok (n : ℕ) (h : n = 6 ∨ n = 8 ∨ n = 10) : all n = true := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

open SimpleGraph

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def at' (L : List V) (d : V) (i : ℕ) : V := L.getD i d

def Good (L : List V) (d : V) : Prop :=
  L.Nodup ∧ 4 ≤ L.length ∧
  (∀ v, 4 ≤ v → v < L.length → ∃ q, q < v ∧ G.Adj (at' L d q) (at' L d v) ∧
      ∀ j < q, ∀ z, G.Adj (at' L d j) z → z ∈ L) ∧
  ∀ u v p, 4 ≤ u → u < v → v < L.length → p < L.length →
    G.Adj (at' L d p) (at' L d v) → ∃ q, q ≤ p ∧ G.Adj (at' L d q) (at' L d u)

omit [Fintype V] in
lemma at'_app (L : List V) (d w : V) (i : ℕ) (hi : i < L.length) : at' (L ++ [w]) d i = at' L d i := by
  simp [at', List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

omit [Fintype V] in
lemma at'_last (L : List V) (d w : V) : at' (L ++ [w]) d L.length = w := by
  simp [at']

omit [Fintype V] in
lemma at'_mem (L : List V) (d : V) (i : ℕ) (hi : i < L.length) : at' L d i ∈ L := by
  simp [at', List.getD_eq_getElem?_getD, hi]

omit [Fintype V] in
lemma mem_at' (L : List V) (d x : V) (hx : x ∈ L) : ∃ i < L.length, at' L d i = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨i, hi, by simp [at', List.getD_eq_getElem?_getD, hi]⟩

lemma extend (hconn : G.Connected) (d : V) : ∀ k (L : List V), L.length + k = Fintype.card V → Good G L d →
    ∃ M : List V, L <+: M ∧ M.length = Fintype.card V ∧ Good G M d := by
  intro k
  induction k with
  | zero => intro L hL hG; exact ⟨L, List.prefix_rfl, by omega, hG⟩
  | succ k ih =>
    intro L hL hG
    classical
    obtain ⟨hnd, h4, hpar, hmono⟩ := hG
    obtain ⟨w0, hw0⟩ : ∃ w, w ∉ L := by
      by_contra h
      push Not at h
      have : (Finset.univ : Finset V) ⊆ L.toFinset := fun w _ => List.mem_toFinset.mpr (h w)
      have := Finset.card_le_card this
      rw [Finset.card_univ, List.toFinset_card_of_nodup hnd] at this
      omega
    have hex : ∃ i, i < L.length ∧ ∃ w, w ∉ L ∧ G.Adj (at' L d i) w := by
      obtain ⟨P⟩ := hconn.preconnected (at' L d 0) w0
      obtain ⟨e, _, hd1, hd2⟩ := P.exists_boundary_dart {x | x ∈ L} (at'_mem L d 0 (by omega)) hw0
      obtain ⟨i, hi, he⟩ := mem_at' L d e.fst hd1
      exact ⟨i, hi, e.snd, hd2, he ▸ e.adj⟩
    obtain ⟨hi, w, hw, hadj⟩ := Nat.find_spec hex
    have hmin : ∀ j < Nat.find hex, ∀ z, G.Adj (at' L d j) z → z ∈ L := by
      intro j hj z hz
      by_contra hzL
      exact Nat.find_min hex hj ⟨by omega, z, hzL, hz⟩
    set i := Nat.find hex
    have hG' : Good G (L ++ [w]) d := by
      refine ⟨?_, by simp; omega, ?_, ?_⟩
      · rw [List.nodup_append]; exact ⟨hnd, by simp, by simp; exact fun a ha e => hw (e ▸ ha)⟩
      · intro v hv4 hv
        simp at hv
        by_cases hvl : v < L.length
        · obtain ⟨q, hq, h, hcl⟩ := hpar v hv4 hvl
          refine ⟨q, hq, ?_, ?_⟩
          · rwa [at'_app L d w q (by omega), at'_app L d w v hvl]
          · intro j hj z hz
            rw [at'_app L d w j (by omega)] at hz
            exact List.mem_append_left _ (hcl j hj z hz)
        · obtain rfl : v = L.length := by omega
          refine ⟨i, hi, ?_, ?_⟩
          · rwa [at'_app L d w i hi, at'_last]
          · intro j hj z hz
            rw [at'_app L d w j (by omega)] at hz
            exact List.mem_append_left _ (hmin j hj z hz)
      · intro u v p hu4 huv hv hp h
        simp at hv hp
        rw [at'_app L d w u (by omega)]
        by_cases hvl : v < L.length
        · rw [at'_app L d w v hvl] at h
          by_cases hpl : p < L.length
          · rw [at'_app L d w p hpl] at h
            obtain ⟨q, hq, h'⟩ := hmono u v p hu4 huv hvl hpl h
            exact ⟨q, hq, by rwa [at'_app L d w q (by omega)]⟩
          · obtain ⟨q, hq, h', _⟩ := hpar u hu4 (by omega)
            exact ⟨q, by omega, by rwa [at'_app L d w q (by omega)]⟩
        · obtain rfl : v = L.length := by omega
          rw [at'_last] at h
          have hpl : p < L.length := by
            by_contra hpl
            obtain rfl : p = L.length := by omega
            rw [at'_last] at h; exact G.irrefl h
          rw [at'_app L d w p hpl] at h
          have hip : i ≤ p := by
            by_contra hle; exact hw (hmin p (by omega) w h)
          obtain ⟨q, hq, h', hcl⟩ := hpar u hu4 (by omega)
          have hqi : q ≤ i := by
            by_contra hle; exact hw (hcl i (by omega) w hadj)
          exact ⟨q, by omega, by rwa [at'_app L d w q (by omega)]⟩
    obtain ⟨M, hM, hl, hGM⟩ := ih (L ++ [w]) (by simp; omega) hG'
    exact ⟨M, (List.prefix_append L [w]).trans hM, hl, hGM⟩

lemma edges_eq {g g' n : ℕ} (hn : n ≤ 10) (h : ∀ x y, x < 10 → y < 10 → bit g x y = bit g' x y) :
    edges g n = edges g' n := by
  unfold edges
  apply List.flatMap_congr
  intro i hi
  have hi := List.mem_range.mp hi
  congr 1
  apply List.filter_congr
  intro j hj
  have hj := List.mem_range.mp hj
  rw [h i j (by omega) (by omega)]

lemma third [DecidableEq V] {a b c : V} (hreg : G.IsRegularOfDegree 3) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) :
    ∃ d, G.Adj a d ∧ d ≠ b ∧ d ≠ c := by
  have h3 : (G.neighborFinset a).card = 3 := hreg a
  obtain ⟨d, hd⟩ : (((G.neighborFinset a).erase b).erase c).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem, Finset.card_erase_of_mem, h3]
    · omega
    · simpa using hab
    · simp [hac, hbc.symm]
  simp only [Finset.mem_erase, mem_neighborFinset] at hd
  exact ⟨d, hd.2.2, hd.2.1, hd.1⟩

lemma solve (hn10 : Fintype.card V ≤ 10) (hn6 : 6 ≤ Fintype.card V) (hev : Even (Fintype.card V))
    (hk : OMA.S_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs.IsKConnected G 2)
    (hreg : G.IsRegularOfDegree 3) (htri : ¬ G.CliqueFree 3) :
    ∃ c : Sym2 V → Fin 3, ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w) := by
  classical
  set n := Fintype.card V with hndef
  have hconn : G.Connected := by
    have := hk.2 ∅ (by simp)
    rw [Finset.coe_empty, Set.compl_empty] at this
    exact G.induceUnivIso.connected_iff.mp this
  obtain ⟨a, b, c, hab, hac, hbc⟩ : ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
    unfold CliqueFree at htri
    push Not at htri
    obtain ⟨t, ht⟩ := htri
    obtain ⟨a, b, c, h1, h2, h3, _⟩ := is3Clique_iff.mp ht
    exact ⟨a, b, c, h1, h2, h3⟩
  obtain ⟨d, had, hdb, hdc⟩ := third G hreg hab hac hbc.ne
  let L0 : List V := [a, b, c, d]
  have hL0 : Good G L0 a := by
    refine ⟨?_, by simp [L0], fun v h1 h2 => by simp [L0] at h2; omega,
      fun u v p h1 h2 h3 => by simp [L0] at h3; omega⟩
    simp [L0, hab.ne, hac.ne, had.ne, hbc.ne, hdb.symm, hdc.symm]
  obtain ⟨M, hpre, hMl, hnd, _, hpar, hmono⟩ := extend G hconn a (n - 4) L0 (by simp [L0]; omega) hL0
  let f := at' M a
  have hf0 : ∀ i < 4, f i = at' L0 a i := by
    intro i hi
    obtain ⟨t, rfl⟩ := hpre
    simp [f, at', List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < L0.length by simpa [L0])]
  have finj : ∀ i j, i < n → j < n → f i = f j → i = j := by
    intro i j hi hj e
    simp only [f, at', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < M.length by omega),
      List.getElem?_eq_getElem (show j < M.length by omega), Option.getD_some] at e
    exact (List.Nodup.getElem_inj_iff hnd).mp e
  have fsurj : ∀ x : V, ∃ i < n, f i = x := by
    intro x
    have : M.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hMl])
    have hx : x ∈ M := List.mem_toFinset.mp (this ▸ Finset.mem_univ x)
    obtain ⟨i, hi, e⟩ := mem_at' M a x hx
    exact ⟨i, by omega, e⟩
  let G0 := enc fun i j => decide (i < n ∧ j < n ∧ G.Adj (f i) (f j))
  have hG0 : ∀ i j, i < 10 → j < 10 → (bit G0 i j ↔ i < n ∧ j < n ∧ G.Adj (f i) (f j)) := by
    intro i j hi hj; simp [G0, enc_bit _ i j hi hj]
  have hA : ∀ i j, i < n → j < n → (bit G0 i j ↔ G.Adj (f i) (f j)) := by
    intro i j hi hj; rw [hG0 i j (by omega) (by omega)]; simp [hi, hj]
  have C : Canon n G0 := by
    refine ⟨hn10, hn6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hx hy
      apply Bool.eq_iff_iff.mpr
      rw [hG0 x y hx hy, hG0 y x hy hx, G.adj_comm]; tauto
    · intro x y hx hy h
      obtain ⟨h1, h2, h3⟩ := (hG0 x y hx hy).mp h
      exact ⟨h1, h2, fun e => h3.ne (e ▸ rfl)⟩
    · intro x hx
      rw [deg_eq, ← hreg (f x), ← card_neighborFinset_eq_degree]
      apply Finset.card_bij (fun j _ => f j)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        simpa using ((hG0 x j (by omega) hj.1).mp hj.2).2.2
      · intro i hi j hj e
        simp only [Finset.mem_filter, Finset.mem_range] at hi hj
        exact finj i j ((hG0 x i (by omega) hi.1).mp hi.2).2.1 ((hG0 x j (by omega) hj.1).mp hj.2).2.1 e
      · intro y hy
        obtain ⟨j, hj, rfl⟩ := fsurj y
        refine ⟨j, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, (hA x j hx hj).mpr (by simpa using hy)⟩
    · rw [hA 0 1 (by omega) (by omega), hf0 0 (by omega), hf0 1 (by omega)]; exact hab
    · rw [hA 0 2 (by omega) (by omega), hf0 0 (by omega), hf0 2 (by omega)]; exact hac
    · rw [hA 1 2 (by omega) (by omega), hf0 1 (by omega), hf0 2 (by omega)]; exact hbc
    · rw [hA 0 3 (by omega) (by omega), hf0 0 (by omega), hf0 3 (by omega)]; exact had
    · intro v hv hvn
      obtain ⟨q, hq, h, _⟩ := hpar v hv (by omega)
      exact ⟨q, hq, (hA q v (by omega) hvn).mpr h⟩
    · intro u v p hu huv hvn hp10 h
      have hp : p < n := ((hG0 p v hp10 (by omega)).mp h).1
      obtain ⟨q, hq, h'⟩ := hmono u v p hu huv (by omega) (by omega) ((hA p v hp hvn).mp h)
      exact ⟨q, hq, (hA q u (by omega) (by omega)).mpr h'⟩
  have hcases : n = 6 ∨ n = 8 ∨ n = 10 := by
    obtain ⟨m, hm⟩ := hev; omega
  obtain ⟨g', hg', hleaf⟩ := go_spec C (n + 1) 1 4 init (inv0 C) (all_ok n hcases)
  have hee := edges_eq hn10 hg'
  unfold leaf at hleaf
  rw [hee] at hleaf
  set E := edges G0 n with hE
  have hEm : ∀ i j, (i, j) ∈ E ↔ i < j ∧ j < n ∧ G.Adj (f i) (f j) := by
    intro i j; rw [hE, mem_edges]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hA i j (by omega) h2).mp h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hA i j (by omega) h2).mpr h3⟩
  cases hcol : colr E 0 0 0 with
  | none =>
    rw [hcol] at hleaf
    simp only [Option.isSome_none, Bool.false_or, bridge, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hleaf
    obtain ⟨k, hkn, ⟨hk2, hkn2⟩, hcr⟩ := hleaf
    unfold cross at hcr
    rw [hee] at hcr
    obtain ⟨⟨x, y⟩, hxy⟩ := List.length_eq_one_iff.mp hcr
    have hxm : (x, y) ∈ E.filter fun e => e.1 < k && k ≤ e.2 := by rw [hxy]; simp
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hxm
    obtain ⟨hxE, hxk, hyk⟩ := hxm
    obtain ⟨_, hyn, _⟩ := (hEm x y).mp hxE
    have huniq : ∀ i j, i < k → k ≤ j → j < n → G.Adj (f i) (f j) → i = x := by
      intro i j hi hj hjn h
      have : (i, j) ∈ E.filter fun e => e.1 < k && k ≤ e.2 := by
        simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨(hEm i j).mpr ⟨by omega, hjn, h⟩, hi, hj⟩
      rw [hxy] at this; simp at this; exact this.1
    obtain ⟨z, hzk, hzx⟩ : ∃ z < k, z ≠ x := ⟨if x = 0 then 1 else 0, by split_ifs <;> omega, by split_ifs <;> omega⟩
    exfalso
    let S : Finset V := {f x}
    have hc := hk.2 S (by simp [S])
    have hz : f z ∈ ((S : Set V)ᶜ) := by
      simp only [S, Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact fun e => hzx (finj z x (by omega) (by omega) e)
    have hy : f y ∈ ((S : Set V)ᶜ) := by
      simp only [S, Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact fun e => by have := finj y x hyn (by omega) e; omega
    obtain ⟨P⟩ := hc.preconnected ⟨f z, hz⟩ ⟨f y, hy⟩
    let T : Set ↥((S : Set V)ᶜ) := {w | ∃ i < k, f i = w.val}
    obtain ⟨e, _, h1, h2⟩ := P.exists_boundary_dart T ⟨z, hzk, rfl⟩ (by
      rintro ⟨i, hi, e⟩; have := finj i y (by omega) hyn e; omega)
    obtain ⟨i, hi, hie⟩ := h1
    obtain ⟨j, hj, hje⟩ := fsurj e.snd.val
    have hjk : k ≤ j := by by_contra h; exact h2 ⟨j, by omega, hje⟩
    have hadj : G.Adj (f i) (f j) := by rw [hie, hje]; exact e.adj
    have := huniq i j hi hjk hj hadj
    subst this
    exact e.fst.property (by simp [S, hie])
  | some cs =>
    obtain ⟨hl, hcs, hdis⟩ := colr_spec E 0 0 0 cs hcol
    let idx : V → ℕ := fun v => (fsurj v).choose
    have hidx : ∀ v, idx v < n ∧ f (idx v) = v := fun v => (fsurj v).choose_spec
    let col : ℕ → ℕ → ℕ := fun i j => cs.getD (E.idxOf (min i j, max i j)) 0
    let cf : Sym2 V → Fin 3 := Sym2.lift ⟨fun u v => ⟨col (idx u) (idx v) % 3, Nat.mod_lt _ (by omega)⟩,
      fun u v => by simp only [col, min_comm (idx u), max_comm (idx u)]⟩
    have hpos : ∀ u v, G.Adj u v → ∃ t, ∃ ht : t < E.length,
        (E[t] = (idx u, idx v) ∨ E[t] = (idx v, idx u)) ∧ col (idx u) (idx v) = cs.getD t 0 := by
      intro u v huv
      have hne : idx u ≠ idx v := fun e => huv.ne (by rw [← (hidx u).2, ← (hidx v).2, e])
      have hmem : (min (idx u) (idx v), max (idx u) (idx v)) ∈ E := by
        rw [hEm]
        refine ⟨by omega, max_lt (hidx u).1 (hidx v).1, ?_⟩
        rcases le_total (idx u) (idx v) with h | h
        · rw [min_eq_left h, max_eq_right h, (hidx u).2, (hidx v).2]; exact huv
        · rw [min_eq_right h, max_eq_left h, (hidx u).2, (hidx v).2]; exact huv.symm
      refine ⟨E.idxOf _, List.idxOf_lt_length_of_mem hmem, ?_, rfl⟩
      rw [List.getElem_idxOf]
      rcases le_total (idx u) (idx v) with h | h
      · left; rw [min_eq_left h, max_eq_right h]
      · right; rw [min_eq_right h, max_eq_left h]
    refine ⟨cf, fun u v w huv huw hvw heq => ?_⟩
    obtain ⟨s, hs, hse, hsc⟩ := hpos u v huv
    obtain ⟨t, ht, hte, htc⟩ := hpos u w huw
    have heq' : col (idx u) (idx v) % 3 = col (idx u) (idx w) % 3 := congrArg Fin.val heq
    rw [hsc, htc, Nat.mod_eq_of_lt (hcs s hs).1, Nat.mod_eq_of_lt (hcs t ht).1] at heq'
    have hvw' : idx v ≠ idx w := fun e => hvw (by rw [← (hidx v).2, ← (hidx w).2, e])
    have huv' : idx u ≠ idx v := fun e => huv.ne (by rw [← (hidx u).2, ← (hidx v).2, e])
    have huw' : idx u ≠ idx w := fun e => huw.ne (by rw [← (hidx u).2, ← (hidx w).2, e])
    rcases lt_trichotomy s t with hst | rfl | hst
    · have := hdis s t hs ht hst heq'
      rcases hse with e1 | e1 <;> rcases hte with e2 | e2 <;> rw [e1, e2] at this <;> simp at this
    · rcases hse with e1 | e1 <;> rcases hte with e2 | e2 <;> rw [e1] at e2 <;> simp at e2 <;> omega
    · have := hdis t s ht hs hst heq'.symm
      rcases hse with e1 | e1 <;> rcases hte with e2 | e2 <;> rw [e1, e2] at this <;> simp at this

end CubT

namespace Cub

def bit (g i j : ℕ) : Bool := g.testBit (10 * i + j)
def setb (g i j : ℕ) : ℕ := g ||| (1 <<< (10 * i + j)) ||| (1 <<< (10 * j + i))
def row (g i : ℕ) : ℕ := (g >>> (10 * i)) % 1024
def pop (x : ℕ) : ℕ :=
  let x := (x &&& 0x155) + ((x >>> 1) &&& 0x155)
  let x := (x &&& 0x33) + ((x >>> 2) &&& 0x33) + (x >>> 8)
  (x &&& 0xf) + (x >>> 4)
def deg (g i : ℕ) : ℕ := pop (row g i)

def edges (g n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => ((List.range n).filter fun j => i < j && bit g i j).map fun j => (i, j)

-- coloring: used masks for colors 0,1,2
def tryc (c u m : ℕ) (k : ℕ → Option (List ℕ)) (rest : Option (List ℕ)) : Option (List ℕ) :=
  if u &&& m = 0 then
    match k (u ||| m) with
    | some cs => some (c :: cs)
    | none => rest
  else rest

def colr : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Option (List ℕ)
  | [], _, _, _ => some []
  | (a, b) :: es, u0, u1, u2 =>
    let m := (1 <<< a) ||| (1 <<< b)
    tryc 0 u0 m (fun v => colr es v u1 u2)
      (tryc 1 u1 m (fun v => colr es u0 v u2)
        (tryc 2 u2 m (fun v => colr es u0 u1 v) none))


def PE : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 6), (4, 8), (5, 7), (5, 9), (6, 9), (7, 8)]
def pet : ℕ := 128929866157091644767854445582
def petL : List (List (ℕ × ℕ)) := [[(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 6), (4, 8), (5, 7), (5, 9), (6, 9), (7, 8)],
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 6), (4, 9), (5, 7), (5, 8), (6, 8), (7, 9)],
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 6), (5, 9), (6, 8), (7, 9)],
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 6), (5, 8), (6, 9), (7, 8)]]

def hasTri (g n : ℕ) : Bool := (edges g n).any fun e => (row g e.1 &&& row g e.2) != 0

def leaf (g n : ℕ) : Bool := hasTri g n || (colr (edges g n) 0 0 0).isSome || (n == 10 && petL.contains (edges g n))

def sw (b : Bool) (u v x : ℕ) : ℕ := if b then (if x = u then v else if x = v then u else x) else x
def rl (g x : ℕ) : ℕ := sw (!bit g 4 6) 6 7 (sw (!bit g 4 8) 8 9 x)

def subs : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: xs => let s := subs xs; s ++ s.map (x :: ·)

def addAll (g i : ℕ) (l : List ℕ) : ℕ := l.foldl (fun g j => setb g i j) g

def go (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, i, nxt, g =>
    if i = n then (if nxt = n then leaf g n else true)
    else if nxt ≤ i then true
    else
      let need := 3 - deg g i
      let old := (List.range' (i + 1) (nxt - (i + 1))).filter fun j => !bit g i j && deg g j < 3
      (subs old).all fun c =>
        if c.length ≤ need && nxt + (need - c.length) ≤ n then
          let nw := need - c.length
          go n fuel (i + 1) (nxt + nw) (addAll g i (c ++ List.range' nxt nw))
        else true

def init : ℕ := setb (setb (setb 0 0 1) 0 2) 0 3
def all (n : ℕ) : Bool := go n (n + 1) 1 4 init


lemma mem_subs {l c : List ℕ} (h : c.Sublist l) : c ∈ subs l := by
  induction h with
  | slnil => simp [subs]
  | cons x _ ih => simp [subs, ih]
  | cons_cons x _ ih => simp [subs, ih]

lemma testBit_setb (g i j x y : ℕ) (hj : j < 10) (hi : i < 10) (hy : y < 10) :
    bit (setb g i j) x y = (bit g x y || decide (x = i ∧ y = j) || decide (x = j ∧ y = i)) := by
  simp only [bit, setb, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  have h1 : decide (10 * i + j = 10 * x + y) = decide (x = i ∧ y = j) := by
    rw [decide_eq_decide]; omega
  have h2 : decide (10 * j + i = 10 * x + y) = decide (x = j ∧ y = i) := by
    rw [decide_eq_decide]; omega
  rw [h1, h2]

lemma row_testBit (g i j : ℕ) (hj : j < 10) : (row g i).testBit j = bit g i j := by
  simp only [row, bit]
  rw [show (1024:ℕ) = 2^10 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hj]

lemma pop_eq : ∀ x < 1024, pop x = (List.range 10).countP (fun j => x.testBit j) := by decide +kernel

lemma deg_eq (g i : ℕ) : deg g i = ((Finset.range 10).filter fun j => bit g i j).card := by
  simp only [deg]
  rw [pop_eq (row g i) (Nat.mod_lt _ (by omega))]
  rw [List.countP_eq_length_filter]
  have : ((Finset.range 10).filter fun j => bit g i j) = ((List.range 10).filter fun j => (row g i).testBit j).toFinset := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter, List.mem_range]
    constructor <;> rintro ⟨h1,h2⟩ <;> refine ⟨h1, ?_⟩
    · rwa [row_testBit _ _ _ h1]
    · rwa [row_testBit _ _ _ h1] at h2
  rw [this, List.toFinset_card_of_nodup (List.nodup_range.filter _)]

lemma addAll_bit (i : ℕ) (hi : i < 10) : ∀ (l : List ℕ) (g x y : ℕ), (∀ j ∈ l, j < 10) → y < 10 →
    bit (addAll g i l) x y = (bit g x y || decide (x = i ∧ y ∈ l) || decide (y = i ∧ x ∈ l)) := by
  intro l
  induction l with
  | nil => intro g x y _ _; simp [addAll]
  | cons j l ih =>
    intro g x y hl hy
    simp only [addAll, List.foldl_cons] at ih ⊢
    rw [ih _ x y (fun k hk => hl k (List.mem_cons_of_mem _ hk)) hy,
      testBit_setb g i j x y (hl j (by simp)) hi hy]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    tauto

structure Canon (n G0 : ℕ) : Prop where
  hn : n ≤ 10
  hn6 : 4 ≤ n
  sym : ∀ x y, x < 10 → y < 10 → bit G0 x y = bit G0 y x
  out : ∀ x y, x < 10 → y < 10 → bit G0 x y → x < n ∧ y < n ∧ x ≠ y
  deg3 : ∀ x, x < n → deg G0 x = 3
  e01 : bit G0 0 1
  e02 : bit G0 0 2
  e03 : bit G0 0 3
  par : ∀ v, 4 ≤ v → v < n → ∃ p, p < v ∧ bit G0 p v
  mono : ∀ u v p, 4 ≤ u → u < v → v < n → p < 10 → bit G0 p v → ∃ q, q ≤ p ∧ bit G0 q u

lemma init_bit (x y : ℕ) (hy : y < 10) : bit init x y = decide
    ((x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨ (y = 0 ∧ (x = 1 ∨ x = 2 ∨ x = 3))) := by
  simp only [init]
  rw [testBit_setb _ _ _ _ _ (by omega) (by omega) hy, testBit_setb _ _ _ _ _ (by omega) (by omega) hy,
    testBit_setb _ _ _ _ _ (by omega) (by omega) hy]
  apply Bool.eq_iff_iff.mpr
  simp only [bit, Nat.zero_testBit, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
  omega

def Inv (n G0 i nxt g : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ n ∧ 4 ≤ nxt ∧ nxt ≤ n ∧
  (∀ v, 4 ≤ v → v < n → (v < nxt ↔ ∃ p, p < i ∧ bit G0 p v)) ∧
  ∀ x y, x < 10 → y < 10 → bit g x y = (bit init x y || (bit G0 x y && decide (x < i ∨ y < i)))

lemma inv_sub {n G0 i nxt g : ℕ} (C : Canon n G0) (I : Inv n G0 i nxt g) {x y : ℕ}
    (hx : x < 10) (hy : y < 10) (h : bit g x y) : bit G0 x y := by
  rw [I.2.2.2.2.2 x y hx hy] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · rw [init_bit x y hy] at h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
    exacts [C.e01, C.e02, C.e03, (C.sym 0 1 (by omega) (by omega)) ▸ C.e01,
      (C.sym 0 2 (by omega) (by omega)) ▸ C.e02, (C.sym 0 3 (by omega) (by omega)) ▸ C.e03]
  · exact h.1

lemma deg_le {g h x : ℕ} (H : ∀ y, y < 10 → bit g x y → bit h x y) : deg g x ≤ deg h x := by
  rw [deg_eq, deg_eq]
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
  exact ⟨hy.1, H y hy.1 hy.2⟩

lemma go_spec {n G0 : ℕ} (C : Canon n G0) : ∀ fuel i nxt g, Inv n G0 i nxt g → go n fuel i nxt g = true →
    ∃ g', (∀ x y, x < 10 → y < 10 → bit g' x y = bit G0 x y) ∧ leaf g' n = true := by
  intro fuel
  induction fuel with
  | zero => intro i nxt g _ h; simp [go] at h
  | succ fuel ih =>
    intro i nxt g I h
    have hn := C.hn
    have hn6 := C.hn6
    obtain ⟨hi1, hin, hx4, hxn, hfr, hg⟩ := id I
    unfold go at h
    by_cases hi : i = n
    · subst hi
      have hnx : nxt = i := by
        by_contra hne
        have := (hfr nxt hx4 (by omega)).mpr (by
          obtain ⟨p, hp, hb⟩ := C.par nxt hx4 (by omega); exact ⟨p, by omega, hb⟩)
        omega
      rw [if_pos rfl, if_pos hnx] at h
      refine ⟨g, fun x y hx hy => ?_, h⟩
      apply Bool.eq_iff_iff.mpr
      refine ⟨inv_sub C I hx hy, fun hb => ?_⟩
      rw [hg x y hx hy]
      have := C.out x y hx hy hb
      simp [hb, this.1]
    rw [if_neg hi] at h
    have hlt : i < nxt := by
      by_contra hle
      have : ∃ p, p < i ∧ bit G0 p i := C.par i (by omega) (by omega)
      have := (hfr i (by omega) (by omega)).mp
      have := (hfr i (by omega) (by omega)).mpr ‹_›
      omega
    rw [if_neg (by omega)] at h
    simp only at h
    set need := 3 - deg g i
    set old := (List.range' (i + 1) (nxt - (i + 1))).filter fun j => !bit g i j && deg g j < 3
    set c := old.filter fun j => bit G0 i j
    -- new frontier
    have hnew : ∀ v, nxt ≤ v → v < n → (bit G0 i v ↔ ∀ u, nxt ≤ u → u ≤ v → bit G0 i u) := by
      intro v hv hvn
      refine ⟨fun hb u hu huv => ?_, fun H => H v hv le_rfl⟩
      rcases eq_or_lt_of_le huv with rfl | huv
      · exact hb
      obtain ⟨q, hq, hqb⟩ := C.mono u v i (by omega) huv hvn (by omega) hb
      have : ¬ q < i := fun hqi => by
        have := (hfr u (by omega) (by omega)).mpr ⟨q, hqi, hqb⟩; omega
      obtain rfl : q = i := by omega
      exact hqb
    set nw := ((Finset.Ico nxt n).filter fun v => bit G0 i v).card
    have hnw : nxt + nw ≤ n := by
      have := Finset.card_filter_le (Finset.Ico nxt n) (fun v => bit G0 i v)
      simp only [Nat.card_Ico] at this; omega
    have hblk : ∀ v, nxt ≤ v → v < n → (bit G0 i v ↔ v < nxt + nw) := by
      intro v hv hvn
      constructor
      · intro hb
        have hs : Finset.Ico nxt (v + 1) ⊆ (Finset.Ico nxt n).filter fun v => bit G0 i v := by
          intro u hu
          simp only [Finset.mem_Ico, Finset.mem_filter] at hu ⊢
          exact ⟨⟨hu.1, by omega⟩, (hnew v hv hvn).mp hb u hu.1 (by omega)⟩
        have := Finset.card_le_card hs
        simp only [Nat.card_Ico] at this; omega
      · intro hv'
        by_contra hb
        have hs : ((Finset.Ico nxt n).filter fun v => bit G0 i v) ⊆ Finset.Ico nxt v := by
          intro u hu
          simp only [Finset.mem_Ico, Finset.mem_filter] at hu ⊢
          refine ⟨hu.1.1, ?_⟩
          by_contra hle
          exact hb ((hnew u hu.1.1 hu.1.2).mp hu.2 v hv (by omega))
        have := Finset.card_le_card hs
        simp only [Nat.card_Ico] at this; omega
    have hgold : ∀ j, j < 10 → (bit g i j ↔ bit G0 i j ∧ (j < i ∨ bit init i j)) := by
      intro j hj
      rw [hg i j (by omega) hj]
      constructor
      · intro hb
        refine ⟨inv_sub C I (by omega) hj (by rw [hg i j (by omega) hj]; exact hb), ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
        rcases hb with hb | ⟨_, hb | hb⟩
        · exact Or.inr hb
        · omega
        · exact Or.inl hb
      · rintro ⟨hb, hb' | hb'⟩ <;> simp [hb, hb']
    have hinit : ∀ j, j < 10 → bit init i j → j < 4 := by
      intro j hj hb
      rw [init_bit i j hj] at hb; simp at hb; omega
    have hcnd : c.Nodup := ((List.nodup_range').filter _).filter _
    have hcmem : ∀ j, j ∈ c ↔ i < j ∧ j < nxt ∧ bit G0 i j ∧ ¬ bit g i j := by
      intro j
      simp only [c, old, List.mem_filter, List.mem_range'_1, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3, _⟩, h4⟩; exact ⟨by omega, by omega, h4, by simp [h3]⟩
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨⟨⟨by omega, by omega⟩, by simpa using h4, ?_⟩, h3⟩
        have : deg g j < deg G0 j := by
          rw [deg_eq, deg_eq]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨i, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨by omega, (C.sym i j (by omega) (by omega)) ▸ h3⟩
            · simp only [Finset.mem_filter, Finset.mem_range, not_and]
              intro _ hb
              apply h4
              rw [hg i j (by omega) (by omega)]
              rw [hg j i (by omega) (by omega)] at hb
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
              rcases hb with hb | ⟨hb, hb'⟩
              · left; rw [init_bit j i (by omega)] at hb; rw [init_bit i j (by omega)]
                simp at hb ⊢; omega
              · right; exact ⟨(C.sym j i (by omega) (by omega)) ▸ hb, hb'.symm⟩
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
            exact ⟨hy.1, inv_sub C I (by omega) hy.1 hy.2⟩
        rw [C.deg3 j (by omega)] at this; exact this
    have hcount : deg g i + c.length + nw = 3 := by
      rw [← C.deg3 i (by omega), deg_eq, deg_eq, ← List.toFinset_card_of_nodup hcnd]
      have e : ((Finset.range 10).filter fun j => bit G0 i j) =
          ((Finset.range 10).filter fun j => bit g i j) ∪ c.toFinset ∪ Finset.Ico nxt (nxt + nw) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, List.mem_toFinset, hcmem,
          Finset.mem_Ico]
        constructor
        · rintro ⟨hj, hb⟩
          by_cases hgj : bit g i j
          · exact Or.inl (Or.inl ⟨hj, hgj⟩)
          have hij : i < j := by
            have := C.out i j (by omega) hj hb
            by_contra hle
            exact hgj ((hgold j hj).mpr ⟨hb, Or.inl (by omega)⟩)
          by_cases hjn : j < nxt
          · exact Or.inl (Or.inr ⟨hij, hjn, hb, hgj⟩)
          · exact Or.inr ⟨by omega, (hblk j (by omega) (C.out i j (by omega) hj hb).2.1).mp hb⟩
        · rintro ((⟨hj, hb⟩ | ⟨_, h2, hb, _⟩) | ⟨h1, h2⟩)
          · exact ⟨hj, inv_sub C I (by omega) hj hb⟩
          · exact ⟨by omega, hb⟩
          · exact ⟨by omega, (hblk j h1 (by omega)).mpr h2⟩
      rw [e, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Nat.card_Ico]
      · omega
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, List.mem_toFinset, hcmem] at h1 h2
        exact h2.2.2.2 h1.2
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, List.mem_toFinset, hcmem,
          Finset.mem_Ico] at h1 h2
        rcases h1 with ⟨hj, hb⟩ | h1
        · rcases ((hgold j hj).mp hb).2 with h3 | h3
          · omega
          · have := hinit j hj h3; omega
        · omega
    have hcm : c ∈ subs old := mem_subs List.filter_sublist
    rw [List.all_eq_true] at h
    have h := h c hcm
    have hcond : (decide (c.length ≤ need) && decide (nxt + (need - c.length) ≤ n)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [if_pos hcond] at h
    have hnw' : need - c.length = nw := by omega
    simp only [hnw'] at h
    apply ih (i + 1) (nxt + nw) _ _ h
    refine ⟨by omega, by omega, by omega, hnw, ?_, ?_⟩
    · intro v hv hvn
      constructor
      · intro hlt'
        by_cases hvx : v < nxt
        · obtain ⟨p, hp, hb⟩ := (hfr v hv hvn).mp hvx; exact ⟨p, by omega, hb⟩
        · exact ⟨i, by omega, (hblk v (by omega) hvn).mpr hlt'⟩
      · rintro ⟨p, hp, hb⟩
        by_cases hvx : v < nxt
        · omega
        by_cases hpi : p < i
        · exact absurd ((hfr v hv hvn).mpr ⟨p, hpi, hb⟩) hvx
        obtain rfl : p = i := by omega
        exact (hblk v (by omega) hvn).mp hb
    · intro x y hx hy
      have hl : ∀ j ∈ c ++ List.range' nxt nw, j < 10 := by
        intro j hj
        simp only [List.mem_append, hcmem, List.mem_range'_1] at hj; omega
      rw [addAll_bit i (by omega) _ g x y hl hy]
      have key : ∀ j, j < 10 → ((bit g i j ∨ j ∈ c ++ List.range' nxt nw) ↔ bit G0 i j) := by
        intro j hj
        simp only [List.mem_append, hcmem, List.mem_range'_1]
        constructor
        · rintro (hb | ⟨_, _, hb, _⟩ | ⟨h1, h2⟩)
          · exact inv_sub C I (by omega) hj hb
          · exact hb
          · exact (hblk j h1 (by omega)).mpr (by omega)
        · intro hb
          by_cases hgj : bit g i j
          · exact Or.inl hgj
          have hij : i < j := by
            have := C.out i j (by omega) hj hb
            by_contra hle
            exact hgj ((hgold j hj).mpr ⟨hb, Or.inl (by omega)⟩)
          by_cases hjn : j < nxt
          · exact Or.inr (Or.inl ⟨hij, hjn, hb, hgj⟩)
          · have := (hblk j (by omega) (C.out i j (by omega) hj hb).2.1).mp hb
            exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      have gsym : bit g x y = bit g y x := by
        rw [hg x y hx hy, hg y x hy hx, C.sym x y hx hy, init_bit x y hy, init_bit y x hx]
        congr 1
        · rw [decide_eq_decide]; omega
        · congr 1; rw [decide_eq_decide]; tauto
      apply Bool.eq_iff_iff.mpr
      rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true]
      simp only [decide_eq_true_eq]
      by_cases hxi : x = i
      · subst hxi
        have hk := key y hy
        constructor
        · rintro ((hb | ⟨_, hb⟩) | ⟨rfl, hb⟩)
          · exact Or.inr ⟨hk.mp (Or.inl hb), Or.inl (by omega)⟩
          · exact Or.inr ⟨hk.mp (Or.inr hb), Or.inl (by omega)⟩
          · exact Or.inr ⟨hk.mp (Or.inr hb), Or.inl (by omega)⟩
        · intro hb
          have hb' : bit G0 x y := by
            rcases hb with hb | hb
            · exact inv_sub C I hx hy (by rw [hg x y hx hy, hb]; rfl)
            · exact hb.1
          rcases hk.mpr hb' with h1 | h1
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr ⟨rfl, h1⟩)
      by_cases hyi : y = i
      · subst hyi
        have hk := key x hx
        rw [gsym, C.sym x y hx hy]
        constructor
        · rintro ((hb | ⟨h1, _⟩) | ⟨_, hb⟩)
          · exact Or.inr ⟨hk.mp (Or.inl hb), Or.inr (by omega)⟩
          · exact absurd h1 hxi
          · exact Or.inr ⟨hk.mp (Or.inr hb), Or.inr (by omega)⟩
        · intro hb
          have hb' : bit G0 y x := by
            rcases hb with hb | hb
            · apply inv_sub C I hy hx
              rw [hg y x hy hx, init_bit y x hx]
              rw [init_bit x y hy] at hb
              simp at hb; simp; omega
            · exact hb.1
          rcases hk.mpr hb' with h1 | h1
          · exact Or.inl (Or.inl h1)
          · exact Or.inr ⟨rfl, h1⟩
      rw [hg x y hx hy]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hxi, hyi, false_and, or_false]
      have : (x < i ∨ y < i) ↔ (x < i + 1 ∨ y < i + 1) := by omega
      rw [this]

def encRow (f : ℕ → ℕ → Bool) (x : ℕ) : ℕ :=
  (List.range 10).foldl (fun acc y => if f x y then acc ||| (1 <<< (10 * x + y)) else acc) 0

lemma encRow_bit (f : ℕ → ℕ → Bool) (x : ℕ) (a b : ℕ) (hb : b < 10) :
    bit (encRow f x) a b = (decide (a = x) && f x b) := by
  have H : ∀ (l : List ℕ) (acc : ℕ), (∀ y ∈ l, y < 10) →
      bit (l.foldl (fun acc y => if f x y then acc ||| (1 <<< (10 * x + y)) else acc) acc) a b =
        (bit acc a b || (decide (a = x ∧ b ∈ l) && f x b)) := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons y l ih =>
      intro acc hl
      rw [List.foldl_cons, ih _ (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
      have hy := hl y (by simp)
      split_ifs with hf
      · simp only [bit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
        have : decide (10 * x + y = 10 * a + b) = decide (a = x ∧ b = y) := by
          rw [decide_eq_decide]; omega
        rw [this]
        by_cases hby : b = y
        · subst hby; simp [hf]; tauto
        · simp [hby]
      · by_cases hby : b = y
        · subst hby; simp [hf]
        · simp [hby]
  unfold encRow
  rw [H _ _ (fun y hy => List.mem_range.mp hy)]
  simp [bit, hb]

def enc (f : ℕ → ℕ → Bool) : ℕ := (List.range 10).foldl (fun acc x => acc ||| encRow f x) 0

lemma enc_bit (f : ℕ → ℕ → Bool) (a b : ℕ) (ha : a < 10) (hb : b < 10) : bit (enc f) a b = f a b := by
  have H : ∀ (l : List ℕ) (acc : ℕ),
      bit (l.foldl (fun acc x => acc ||| encRow f x) acc) a b = (bit acc a b || (decide (a ∈ l) && f a b)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x l ih =>
      intro acc
      rw [List.foldl_cons, ih]
      have : bit (acc ||| encRow f x) a b = (bit acc a b || bit (encRow f x) a b) := by
        simp [bit, Nat.testBit_or]
      rw [this, encRow_bit f x a b hb]
      by_cases hax : a = x
      · subst hax; simp; tauto
      · simp [hax]
  unfold enc
  rw [H]
  simp [bit, ha]

lemma inv0 {n G0 : ℕ} (C : Canon n G0) : Inv n G0 1 4 init := by
  have hn6 := C.hn6
  have h0 : ∀ j, j < 10 → bit G0 0 j → j = 1 ∨ j = 2 ∨ j = 3 := by
    intro j hj hb
    have hd := C.deg3 0 (by omega)
    rw [deg_eq] at hd
    have hs : ({1, 2, 3} : Finset ℕ) ⊆ (Finset.range 10).filter fun j => bit G0 0 j := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [C.e01, C.e02, C.e03]
    have he := Finset.eq_of_subset_of_card_le hs (by rw [hd]; decide)
    have : j ∈ ({1, 2, 3} : Finset ℕ) := by rw [he]; simp [hj, hb]
    simpa using this
  refine ⟨le_rfl, by omega, le_rfl, by omega, ?_, ?_⟩
  · intro v hv hvn
    constructor
    · intro h; omega
    · rintro ⟨p, hp, hb⟩
      obtain rfl : p = 0 := by omega
      have := h0 v (by have := C.hn; omega) hb; omega
  · intro x y hx hy
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨Or.inl, ?_⟩
    rintro (h | ⟨hb, h | h⟩)
    · exact h
    · obtain rfl : x = 0 := by omega
      rw [init_bit 0 y hy]; simp; exact h0 y hy hb
    · obtain rfl : y = 0 := by omega
      rw [C.sym x 0 hx hy] at hb
      rw [init_bit x 0 hy]; simp; exact h0 x hx hb

def used (u0 u1 u2 : ℕ) : ℕ → ℕ
  | 0 => u0 | 1 => u1 | _ => u2

lemma colr_spec : ∀ (es : List (ℕ × ℕ)) (u0 u1 u2 : ℕ) (cs : List ℕ), colr es u0 u1 u2 = some cs →
    cs.length = es.length ∧
    (∀ t (ht : t < es.length), cs.getD t 0 < 3 ∧
      (used u0 u1 u2 (cs.getD t 0)).testBit es[t].1 = false ∧
      (used u0 u1 u2 (cs.getD t 0)).testBit es[t].2 = false) ∧
    ∀ s t (hs : s < es.length) (ht : t < es.length), s < t → cs.getD s 0 = cs.getD t 0 →
      es[s].1 ≠ es[t].1 ∧ es[s].1 ≠ es[t].2 ∧ es[s].2 ≠ es[t].1 ∧ es[s].2 ≠ es[t].2 := by
  intro es
  induction es with
  | nil => intro u0 u1 u2 cs h; simp [colr] at h; subst h; simp
  | cons e es ih =>
    intro u0 u1 u2 cs h
    obtain ⟨a, b⟩ := e
    have step : ∀ c v0 v1 v2, c < 3 → (used u0 u1 u2 c &&& ((1 <<< a) ||| (1 <<< b))) = 0 →
        (∀ d, d < 3 → used v0 v1 v2 d = if d = c then used u0 u1 u2 d ||| ((1 <<< a) ||| (1 <<< b)) else used u0 u1 u2 d) →
        (colr es v0 v1 v2).map (c :: ·) = some cs →
        cs.length = ((a, b) :: es).length ∧
        (∀ t (ht : t < ((a, b) :: es).length), cs.getD t 0 < 3 ∧
          (used u0 u1 u2 (cs.getD t 0)).testBit ((a, b) :: es)[t].1 = false ∧
          (used u0 u1 u2 (cs.getD t 0)).testBit ((a, b) :: es)[t].2 = false) ∧
        ∀ s t (hs : s < ((a, b) :: es).length) (ht : t < ((a, b) :: es).length), s < t → cs.getD s 0 = cs.getD t 0 →
          ((a, b) :: es)[s].1 ≠ ((a, b) :: es)[t].1 ∧ ((a, b) :: es)[s].1 ≠ ((a, b) :: es)[t].2 ∧
          ((a, b) :: es)[s].2 ≠ ((a, b) :: es)[t].1 ∧ ((a, b) :: es)[s].2 ≠ ((a, b) :: es)[t].2 := by
      intro c v0 v1 v2 hc hfree hv hm
      obtain ⟨cs', hcs', rfl⟩ := Option.map_eq_some_iff.mp hm
      obtain ⟨hl, h1, h2⟩ := ih v0 v1 v2 cs' hcs'
      have fa : (used u0 u1 u2 c).testBit a = false := by
        have := congrArg (fun z => Nat.testBit z a) hfree
        simpa [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] using this
      have fb : (used u0 u1 u2 c).testBit b = false := by
        have := congrArg (fun z => Nat.testBit z b) hfree
        simpa [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] using this
      refine ⟨by simp [hl], ?_, ?_⟩
      · intro t ht
        cases t with
        | zero => exact ⟨hc, fa, fb⟩
        | succ t =>
          obtain ⟨hd, ha, hb⟩ := h1 t (by simpa using ht)
          simp only [List.getD_cons_succ, List.getElem_cons_succ]
          rw [hv _ hd] at ha hb
          split_ifs at ha hb
          · simp only [Nat.testBit_or, Bool.or_eq_false_iff] at ha hb
            exact ⟨hd, ha.1, hb.1⟩
          · exact ⟨hd, ha, hb⟩
      · intro s t hs ht hst heq
        cases s with
        | zero =>
          cases t with
          | zero => omega
          | succ t =>
            obtain ⟨hd, ha, hb⟩ := h1 t (by simpa using ht)
            simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            rw [hv _ hd, if_pos heq.symm] at ha hb
            simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] at ha hb
            omega
        | succ s =>
          cases t with
          | zero => omega
          | succ t =>
            exact h2 s t (by simpa using hs) (by simpa using ht) (by omega) heq
    have tc : ∀ c u m k rest, tryc c u m k rest = some cs →
        (u &&& m = 0 ∧ (k (u ||| m)).map (c :: ·) = some cs) ∨ rest = some cs := by
      intro c u m k rest h
      unfold tryc at h
      split_ifs at h with hu
      · split at h
        · rename_i cs' hk; exact Or.inl ⟨hu, by rw [hk]; exact h⟩
        · exact Or.inr h
      · exact Or.inr h
    simp only [colr] at h
    rcases tc _ _ _ _ _ h with ⟨hf, hm⟩ | h
    · exact step 0 _ _ _ (by omega) hf (by intro d hd; interval_cases d <;> rfl) hm
    rcases tc _ _ _ _ _ h with ⟨hf, hm⟩ | h
    · exact step 1 _ _ _ (by omega) hf (by intro d hd; interval_cases d <;> rfl) hm
    rcases tc _ _ _ _ _ h with ⟨hf, hm⟩ | h
    · exact step 2 _ _ _ (by omega) hf (by intro d hd; interval_cases d <;> rfl) hm
    simp at h

lemma mem_edges {g n a b : ℕ} : (a, b) ∈ edges g n ↔ a < b ∧ b < n ∧ bit g a b := by
  simp only [edges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, _, j, ⟨hj, hij, hb⟩, rfl, rfl⟩; exact ⟨hij, hj, hb⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨a, by omega, b, ⟨h2, h1, h3⟩, rfl, rfl⟩

def covers : List (List (List ℕ)) := [[[0, 1, 4, 6, 2], [0, 1, 5, 9, 3], [0, 2, 7, 8, 3], [1, 4, 8, 7, 5], [2, 6, 9, 5, 7], [3, 8, 4, 6, 9]],
  [[0, 1, 4, 8, 3], [0, 1, 5, 7, 2], [0, 2, 6, 9, 3], [1, 4, 6, 9, 5], [2, 6, 4, 8, 7], [3, 8, 7, 5, 9]],
  [[0, 1, 4, 6, 2], [0, 1, 5, 9, 3], [0, 2, 7, 5, 1, 4, 8, 3], [2, 6, 9, 3, 8, 7], [4, 6, 9, 5, 7, 8]],
  [[0, 1, 4, 6, 2], [0, 1, 5, 7, 8, 3], [0, 2, 7, 5, 9, 3], [1, 4, 8, 7, 2, 6, 9, 5], [3, 8, 4, 6, 9]],
  [[0, 1, 4, 8, 3], [0, 1, 5, 9, 6, 2], [0, 2, 7, 8, 4, 6, 9, 3], [1, 4, 6, 2, 7, 5], [3, 8, 7, 5, 9]],
  [[0, 1, 5, 7, 2], [0, 1, 4, 6, 9, 3], [0, 2, 6, 4, 8, 3], [1, 4, 8, 7, 2, 6, 9, 5], [3, 8, 7, 5, 9]],
  [[0, 1, 4, 6, 2], [0, 1, 5, 7, 2, 6, 9, 3], [0, 2, 7, 8, 3], [1, 4, 8, 3, 9, 5], [4, 6, 9, 5, 7, 8]],
  [[0, 1, 5, 7, 2, 6, 4, 8, 3], [0, 1, 4, 8, 7, 2], [0, 2, 6, 9, 3], [1, 4, 6, 9, 5], [3, 8, 7, 5, 9]]]

def tab : List (ℕ × ℕ × ℕ) := [(23058502659972547590, 0, 0),
  (29014219671035050144580618, 1, 0),
  (29014242729533312070582284, 5, 0),
  (42501444712814831764486, 1, 0),
  (42524503215474802212864, 4, 0),
  (29056721115747864976343052, 2, 0),
  (29056744174246126900249610, 7, 0),
  (49517601571993924098911667210, 0, 0),
  (49517601595052426758884212748, 99, 3),
  (49546615791664959146908762112, 6, 0),
  (49546615814723457408834765830, 99, 9),
  (49517644073434133314115993612, 3, 0),
  (49517644096492635974086444042, 99, 5),
  (49546658293105168362113090566, 99, 9),
  (49546658316163666624036995072, 99, 63),
  (89131683423454876720767696908, 1, 0),
  (89131683437290007343749153802, 5, 0),
  (89160697643125911768764793862, 99, 9),
  (89160697656961037993699704832, 0, 0),
  (89131725924899589535597364234, 6, 0),
  (89131725938734720158580916236, 99, 3),
  (89160740144570624583594459136, 99, 15),
  (89160740158405750808531469318, 99, 9),
  (118842244366882715319634265094, 4, 0),
  (118842244380717845942615719936, 1, 0),
  (118871258586553750369778843660, 99, 3),
  (118871258600388876594713756682, 99, 485),
  (118842286868322924534836494336, 0, 0),
  (118842286882158055157820048390, 99, 921),
  (118871301087993959584981074954, 99, 5),
  (118871301101829085809918083084, 99, 51),
  (164720865288976370785845260, 0, 0),
  (164720888347479030756295690, 99, 5),
  (174392271846176802231829510, 7, 0),
  (174392294904675064155734016, 1, 0),
  (164753922000723446056649738, 3, 0),
  (164753945059226106029195276, 99, 3),
  (174425328557923877502631936, 0, 0),
  (174425351616422139428635654, 99, 873),
  (49682322437282900467550028806, 99, 9),
  (49682322460341403127520477184, 99, 15),
  (49691993843840100901143494668, 99, 3),
  (49691993866898599163067401226, 99, 5),
  (49682355493990143943193395200, 1, 0),
  (49682355517048646603165942790, 99, 9),
  (49692026900547344376786863114, 99, 725),
  (49692026923605842638712864780, 99, 51),
  (89296404288743853089403961344, 2, 0),
  (89296404302578983712387515398, 99, 9),
  (89306075695301053522997429258, 99, 5),
  (89306075709136179747934437388, 4, 0),
  (89296437345455600164676862982, 99, 9),
  (89296437359290730787658317824, 99, 207),
  (89306108752012800598270328844, 99, 3),
  (89306108765847926823205241866, 99, 197),
  (119006965232171691690418013194, 99, 5),
  (119006965246006822313401565196, 99, 3),
  (119016636638728892121863995392, 3, 0),
  (119016636652564018346801005574, 99, 777),
  (119006998288878935166063476748, 99, 371),
  (119006998302714065789044933642, 99, 197),
  (119016669695436135597509460998, 99, 777),
  (119016669709271261822444371968, 2, 0)]

def cycE (c : List ℕ) : List (ℕ × ℕ) := c.zip (c.drop 1 ++ c.take 1)

def mkG (es : List (ℕ × ℕ)) : ℕ := es.foldl (fun g e => setb g e.1 e.2) 0

def cycG (c : List ℕ) : ℕ := mkG (cycE c)

def cycOK (c : List ℕ) : Bool :=
  3 ≤ c.length && decide c.Nodup && c.all (fun x => x < 10) &&
  (cycE c).all (fun e => bit pet e.1 e.2) &&
  c.all (fun x => deg (cycG c) x == 2)

def covOK (D : List (List ℕ)) : Bool :=
  D.all cycOK && decide (D.map cycG).Nodup &&
  PE.all (fun e => (D.filter fun c => bit (cycG c) e.1 e.2).length == 2)

def subG (m : ℕ) : ℕ := mkG ((List.range 15).filterMap fun k => if m.testBit k then some (PE.getD k (0, 0)) else none)

def evenG (s : ℕ) : Bool := (List.range 10).all fun x => deg s x == 0 || deg s x == 2

def entOK (t : ℕ × ℕ × ℕ) : Bool :=
  if t.2.1 = 99 then
    t.2.2.testBit 0 && (List.range 10).any (fun v => !t.2.2.testBit v) &&
    PE.all (fun e => bit t.1 e.1 e.2 || (t.2.2.testBit e.1 == t.2.2.testBit e.2))
  else
    t.2.1 < covers.length && (covers.getD t.2.1 []).any (fun c => cycG c == t.1)

def lastE (v : ℕ) : ℕ := [2, 4, 6, 8, 10, 12, 13, 14, 14, 13].getD v 0

def vOK (k s v : ℕ) : Bool := deg s v ≤ 2 && (lastE v != k || deg s v != 1)

def cOK (k s : ℕ) : Bool := vOK k s (PE.getD k (0, 0)).1 && vOK k s (PE.getD k (0, 0)).2

def evGo : ℕ → ℕ → ℕ → Bool
  | 0, _, s => s == 0 || tab.any (fun t => t.1 == s)
  | fuel + 1, k, s =>
    let s' := setb s (PE.getD k (0, 0)).1 (PE.getD k (0, 0)).2
    (!cOK k s || evGo fuel (k + 1) s) && (!cOK k s' || evGo fuel (k + 1) s')

def tabOK : Bool := tab.all entOK && evGo 15 0 0


lemma all6 : all 6 = true := by decide +kernel
lemma all8 : all 8 = true := by decide +kernel
lemma all10 : all 10 = true := by decide +kernel
lemma all_ok (n : ℕ) (h : n = 6 ∨ n = 8 ∨ n = 10) : all n = true := by
  rcases h with rfl | rfl | rfl
  exacts [all6, all8, all10]

lemma covers_ok : covers.all covOK = true := by decide +kernel
lemma tab_ok : tabOK = true := by decide +kernel

lemma PE_spec : ∀ i < 10, ∀ j < 10, (bit pet i j = true ↔ (min i j, max i j) ∈ PE) := by decide +kernel
lemma PE_lt : ∀ e ∈ PE, e.1 < e.2 ∧ e.2 < 10 := by decide +kernel
lemma PE_idx : ∀ k < 15, PE.getD k (0, 0) ∈ PE := by decide +kernel
lemma PE_inj : ∀ j < 15, ∀ k < 15, PE.getD j (0, 0) = PE.getD k (0, 0) → j = k := by decide +kernel
lemma PE_mem : ∀ e ∈ PE, ∃ k < 15, PE.getD k (0, 0) = e := by decide +kernel

def rlOK (es : List (ℕ × ℕ)) : Bool :=
  let g := mkG es
  (List.range 10).all fun i => rl g i < 10 && rl g (rl g i) == i &&
    (List.range 10).all fun j => bit pet i j == bit g (rl g i) (rl g j)

lemma rl_ok : petL.all rlOK = true := by decide +kernel

lemma mkG_aux (x y : ℕ) (hy : y < 10) : ∀ (es : List (ℕ × ℕ)) (g : ℕ), (∀ e ∈ es, e.1 < 10 ∧ e.2 < 10) →
    (bit (es.foldl (fun g e => setb g e.1 e.2) g) x y = true ↔ bit g x y = true ∨ (x, y) ∈ es ∨ (y, x) ∈ es) := by
  intro es
  induction es with
  | nil => intro g _; simp
  | cons e es ih =>
    intro g hes
    obtain ⟨a, b⟩ := e
    have hab := hes (a, b) (by simp)
    rw [List.foldl_cons, ih _ (fun e he => hes e (List.mem_cons_of_mem _ he)),
      testBit_setb g a b x y hab.2 hab.1 hy]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, Prod.mk.injEq]
    tauto

lemma mkG_bit (es : List (ℕ × ℕ)) (hes : ∀ e ∈ es, e.1 < 10 ∧ e.2 < 10) (x y : ℕ) (hy : y < 10) :
    bit (mkG es) x y = true ↔ (x, y) ∈ es ∨ (y, x) ∈ es := by
  unfold mkG
  rw [mkG_aux x y hy es 0 hes]
  simp [bit]

lemma cycE_mem {c : List ℕ} {e : ℕ × ℕ} (h : e ∈ cycE c) : e.1 ∈ c ∧ e.2 ∈ c := by
  unfold cycE at h
  obtain ⟨h1, h2⟩ := List.of_mem_zip h
  refine ⟨h1, ?_⟩
  rcases List.mem_append.mp h2 with h2 | h2
  · exact List.mem_of_mem_drop h2
  · exact List.mem_of_mem_take h2

lemma cycOK_spec {c : List ℕ} (h : cycOK c = true) :
    3 ≤ c.length ∧ c.Nodup ∧ (∀ x ∈ c, x < 10) ∧ (∀ e ∈ cycE c, bit pet e.1 e.2 = true) ∧
    ∀ x ∈ c, deg (cycG c) x = 2 := by
  simp only [cycOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

lemma cycG_bit {c : List ℕ} (hc : ∀ x ∈ c, x < 10) (x y : ℕ) (hy : y < 10) :
    bit (cycG c) x y = true ↔ (x, y) ∈ cycE c ∨ (y, x) ∈ cycE c :=
  mkG_bit _ (fun _ he => ⟨hc _ (cycE_mem he).1, hc _ (cycE_mem he).2⟩) x y hy

lemma cycG_pet {c : List ℕ} (h : cycOK c = true) {x y : ℕ} (hx : x < 10) (hy : y < 10)
    (hb : bit (cycG c) x y = true) : bit pet x y = true ∧ x ∈ c ∧ y ∈ c := by
  obtain ⟨_, _, hlt, hp, _⟩ := cycOK_spec h
  rcases (cycG_bit hlt x y hy).mp hb with he | he
  · exact ⟨hp _ he, cycE_mem he⟩
  · have := hp _ he
    rw [PE_spec y hy x hx, min_comm, max_comm, ← PE_spec x hx y hy] at this
    exact ⟨this, (cycE_mem he).2, (cycE_mem he).1⟩

lemma subG_lt (m : ℕ) : ∀ e ∈ (List.range 15).filterMap (fun k => if m.testBit k then some (PE.getD k (0, 0)) else none),
    e.1 < 10 ∧ e.2 < 10 := by
  intro e he
  obtain ⟨k, hk, he⟩ := List.mem_filterMap.mp he
  split_ifs at he
  obtain rfl := Option.some.inj he
  have := PE_lt _ (PE_idx k (List.mem_range.mp hk))
  omega

lemma subG_bit (m k : ℕ) (hk : k < 15) : bit (subG m) (PE.getD k (0, 0)).1 (PE.getD k (0, 0)).2 = m.testBit k := by
  have hlt := PE_lt _ (PE_idx k hk)
  apply Bool.eq_iff_iff.mpr
  unfold subG
  rw [mkG_bit _ (subG_lt m) _ _ hlt.2]
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro (⟨j, hj, he⟩ | ⟨j, hj, he⟩) <;> split_ifs at he with hm <;> have he := Option.some.inj he
    · have := PE_inj j hj k hk he; subst this; exact hm
    · have := PE_lt _ (PE_idx j hj); rw [he] at this; simp only at this; omega
  · intro hm
    exact Or.inl ⟨k, hk, by simp [hm]⟩



def pre (m k : ℕ) : ℕ := mkG ((List.range k).filterMap fun j => if m.testBit j then some (PE.getD j (0, 0)) else none)

lemma pre_succ (m k : ℕ) : pre m (k + 1) = if m.testBit k then setb (pre m k) (PE.getD k (0, 0)).1 (PE.getD k (0, 0)).2 else pre m k := by
  unfold pre mkG
  rw [List.range_succ, List.filterMap_append]
  split_ifs with h <;> simp [h]

lemma pre_lt (m k : ℕ) (hk : k ≤ 15) : ∀ e ∈ (List.range k).filterMap (fun j => if m.testBit j then some (PE.getD j (0, 0)) else none),
    e.1 < 10 ∧ e.2 < 10 := by
  intro e he
  obtain ⟨j, hj, he⟩ := List.mem_filterMap.mp he
  exact subG_lt m e (List.mem_filterMap.mpr ⟨j, List.mem_range.mpr (by have := List.mem_range.mp hj; omega), he⟩)

lemma pre_sub (m k : ℕ) (hk : k ≤ 15) (x y : ℕ) (hy : y < 10) (h : bit (pre m k) x y) : bit (subG m) x y := by
  unfold pre at h; unfold subG
  rw [mkG_bit _ (pre_lt m k hk) _ _ hy] at h
  rw [mkG_bit _ (subG_lt m) _ _ hy]
  have up : ∀ e, e ∈ (List.range k).filterMap (fun j => if m.testBit j then some (PE.getD j (0, 0)) else none) →
      e ∈ (List.range 15).filterMap (fun j => if m.testBit j then some (PE.getD j (0, 0)) else none) := by
    intro e he
    obtain ⟨j, hj, he⟩ := List.mem_filterMap.mp he
    exact List.mem_filterMap.mpr ⟨j, List.mem_range.mpr (by have := List.mem_range.mp hj; omega), he⟩
  exact h.imp (up _) (up _)

lemma lastE_spec : ∀ k < 15, k ≤ lastE (PE.getD k (0, 0)).1 ∧ k ≤ lastE (PE.getD k (0, 0)).2 := by decide +kernel

lemma pre_closed (m v : ℕ) (hv : v < 10) (y : ℕ) (hy : y < 10) :
    bit (pre m (lastE v + 1)) v y = bit (subG m) v y := by
  have hl : lastE v < 15 := by interval_cases v <;> decide
  apply Bool.eq_iff_iff.mpr
  refine ⟨pre_sub m _ (by omega) v y hy, fun h => ?_⟩
  unfold pre; unfold subG at h
  rw [mkG_bit _ (subG_lt m) _ _ hy] at h
  rw [mkG_bit _ (pre_lt m _ (by omega)) _ _ hy]
  have dn : ∀ e, (e.1 = v ∨ e.2 = v) →
      e ∈ (List.range 15).filterMap (fun j => if m.testBit j then some (PE.getD j (0, 0)) else none) →
      e ∈ (List.range (lastE v + 1)).filterMap (fun j => if m.testBit j then some (PE.getD j (0, 0)) else none) := by
    intro e hev he
    obtain ⟨j, hj, he⟩ := List.mem_filterMap.mp he
    refine List.mem_filterMap.mpr ⟨j, List.mem_range.mpr ?_, he⟩
    have hj := List.mem_range.mp hj
    split_ifs at he
    obtain rfl := Option.some.inj he
    obtain ⟨h1, h2⟩ := lastE_spec j hj
    rcases hev with rfl | rfl <;> omega
  exact h.imp (dn _ (Or.inl rfl)) (dn _ (Or.inr rfl))

lemma vOK_of (m k v : ℕ) (hk : k < 15) (hv : v < 10) (he : evenG (subG m) = true) : vOK k (pre m (k + 1)) v = true := by
  simp only [evenG, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at he
  have hd := he v hv
  have hle : deg (pre m (k + 1)) v ≤ deg (subG m) v := deg_le fun y hy h => pre_sub m _ (by omega) v y hy h
  simp only [vOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨by omega, ?_⟩
  by_cases hl : lastE v = k
  · right
    subst hl
    have : deg (pre m (lastE v + 1)) v = deg (subG m) v := by
      rw [deg_eq, deg_eq]; congr 1
      apply Finset.filter_congr
      intro y hy
      rw [pre_closed m v hv y (Finset.mem_range.mp hy)]
    omega
  · exact Or.inl hl

lemma cOK_of (m k : ℕ) (hk : k < 15) (he : evenG (subG m) = true) : cOK k (pre m (k + 1)) = true := by
  have := PE_lt _ (PE_idx k hk)
  simp only [cOK, Bool.and_eq_true]
  exact ⟨vOK_of m k _ hk (by omega) he, vOK_of m k _ hk this.2 he⟩

lemma evGo_spec (m : ℕ) (he : evenG (subG m) = true) : ∀ fuel k, k + fuel = 15 → evGo fuel k (pre m k) = true →
    subG m = 0 ∨ ∃ t ∈ tab, t.1 = subG m := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk h
    obtain rfl : k = 15 := by omega
    simp only [evGo, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
    exact h
  | succ fuel ih =>
    intro k hk h
    have hc := cOK_of m k (by omega) he
    simp only [evGo, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    apply ih (k + 1) (by omega)
    rw [pre_succ] at hc ⊢
    split_ifs at hc ⊢
    · exact h.2.resolve_left (by rw [hc]; simp)
    · exact h.1.resolve_left (by rw [hc]; simp)

lemma mkG_lt_aux : ∀ (es : List (ℕ × ℕ)) (g : ℕ), g < 2 ^ 100 → (∀ e ∈ es, e.1 < 10 ∧ e.2 < 10) →
    es.foldl (fun g e => setb g e.1 e.2) g < 2 ^ 100 := by
  intro es
  induction es with
  | nil => intro g hg _; exact hg
  | cons e es ih =>
    intro g hg hes
    obtain ⟨a, b⟩ := e
    obtain ⟨ha, hb⟩ := hes (a, b) (by simp)
    simp only at ha hb
    apply ih _ _ (fun e he => hes e (List.mem_cons_of_mem _ he))
    simp only [setb, Nat.one_shiftLeft]
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow hg (Nat.pow_lt_pow_right (by omega) (by omega)))
      (Nat.pow_lt_pow_right (by omega) (by omega))

lemma cycG_lt {c : List ℕ} (hc : ∀ x ∈ c, x < 10) : cycG c < 2 ^ 100 :=
  mkG_lt_aux _ 0 (Nat.two_pow_pos _) (fun _ he => ⟨hc _ (cycE_mem he).1, hc _ (cycE_mem he).2⟩)

lemma cycG_comm {c : List ℕ} (hc : ∀ x ∈ c, x < 10) (x y : ℕ) (hx : x < 10) (hy : y < 10) :
    bit (cycG c) x y = bit (cycG c) y x := by
  apply Bool.eq_iff_iff.mpr
  rw [cycG_bit hc x y hy, cycG_bit hc y x hx, or_comm]

open SimpleGraph
open OMA.S_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def at' (L : List V) (d : V) (i : ℕ) : V := L.getD i d

def Good (L : List V) (d : V) : Prop :=
  L.Nodup ∧ 4 ≤ L.length ∧
  (∀ v, 4 ≤ v → v < L.length → ∃ q, q < v ∧ G.Adj (at' L d q) (at' L d v) ∧
      ∀ j < q, ∀ z, G.Adj (at' L d j) z → z ∈ L) ∧
  ∀ u v p, 4 ≤ u → u < v → v < L.length → p < L.length →
    G.Adj (at' L d p) (at' L d v) → ∃ q, q ≤ p ∧ G.Adj (at' L d q) (at' L d u)

omit [Fintype V] in
lemma at'_app (L : List V) (d w : V) (i : ℕ) (hi : i < L.length) : at' (L ++ [w]) d i = at' L d i := by
  simp [at', List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

omit [Fintype V] in
lemma at'_last (L : List V) (d w : V) : at' (L ++ [w]) d L.length = w := by
  simp [at']

omit [Fintype V] in
lemma at'_mem (L : List V) (d : V) (i : ℕ) (hi : i < L.length) : at' L d i ∈ L := by
  simp [at', List.getD_eq_getElem?_getD, hi]

omit [Fintype V] in
lemma mem_at' (L : List V) (d x : V) (hx : x ∈ L) : ∃ i < L.length, at' L d i = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨i, hi, by simp [at', List.getD_eq_getElem?_getD, hi]⟩

lemma extend (hconn : G.Connected) (d : V) : ∀ k (L : List V), L.length + k = Fintype.card V → Good G L d →
    ∃ M : List V, L <+: M ∧ M.length = Fintype.card V ∧ Good G M d := by
  intro k
  induction k with
  | zero => intro L hL hG; exact ⟨L, List.prefix_rfl, by omega, hG⟩
  | succ k ih =>
    intro L hL hG
    classical
    obtain ⟨hnd, h4, hpar, hmono⟩ := hG
    obtain ⟨w0, hw0⟩ : ∃ w, w ∉ L := by
      by_contra h
      push Not at h
      have : (Finset.univ : Finset V) ⊆ L.toFinset := fun w _ => List.mem_toFinset.mpr (h w)
      have := Finset.card_le_card this
      rw [Finset.card_univ, List.toFinset_card_of_nodup hnd] at this
      omega
    have hex : ∃ i, i < L.length ∧ ∃ w, w ∉ L ∧ G.Adj (at' L d i) w := by
      obtain ⟨P⟩ := hconn.preconnected (at' L d 0) w0
      obtain ⟨e, _, hd1, hd2⟩ := P.exists_boundary_dart {x | x ∈ L} (at'_mem L d 0 (by omega)) hw0
      obtain ⟨i, hi, he⟩ := mem_at' L d e.fst hd1
      exact ⟨i, hi, e.snd, hd2, he ▸ e.adj⟩
    obtain ⟨hi, w, hw, hadj⟩ := Nat.find_spec hex
    have hmin : ∀ j < Nat.find hex, ∀ z, G.Adj (at' L d j) z → z ∈ L := by
      intro j hj z hz
      by_contra hzL
      exact Nat.find_min hex hj ⟨by omega, z, hzL, hz⟩
    set i := Nat.find hex
    have hG' : Good G (L ++ [w]) d := by
      refine ⟨?_, by simp; omega, ?_, ?_⟩
      · rw [List.nodup_append]; exact ⟨hnd, by simp, by simp; exact fun a ha e => hw (e ▸ ha)⟩
      · intro v hv4 hv
        simp at hv
        by_cases hvl : v < L.length
        · obtain ⟨q, hq, h, hcl⟩ := hpar v hv4 hvl
          refine ⟨q, hq, ?_, ?_⟩
          · rwa [at'_app L d w q (by omega), at'_app L d w v hvl]
          · intro j hj z hz
            rw [at'_app L d w j (by omega)] at hz
            exact List.mem_append_left _ (hcl j hj z hz)
        · obtain rfl : v = L.length := by omega
          refine ⟨i, hi, ?_, ?_⟩
          · rwa [at'_app L d w i hi, at'_last]
          · intro j hj z hz
            rw [at'_app L d w j (by omega)] at hz
            exact List.mem_append_left _ (hmin j hj z hz)
      · intro u v p hu4 huv hv hp h
        simp at hv hp
        rw [at'_app L d w u (by omega)]
        by_cases hvl : v < L.length
        · rw [at'_app L d w v hvl] at h
          by_cases hpl : p < L.length
          · rw [at'_app L d w p hpl] at h
            obtain ⟨q, hq, h'⟩ := hmono u v p hu4 huv hvl hpl h
            exact ⟨q, hq, by rwa [at'_app L d w q (by omega)]⟩
          · obtain ⟨q, hq, h', _⟩ := hpar u hu4 (by omega)
            exact ⟨q, by omega, by rwa [at'_app L d w q (by omega)]⟩
        · obtain rfl : v = L.length := by omega
          rw [at'_last] at h
          have hpl : p < L.length := by
            by_contra hpl
            obtain rfl : p = L.length := by omega
            rw [at'_last] at h; exact G.irrefl h
          rw [at'_app L d w p hpl] at h
          have hip : i ≤ p := by
            by_contra hle; exact hw (hmin p (by omega) w h)
          obtain ⟨q, hq, h', hcl⟩ := hpar u hu4 (by omega)
          have hqi : q ≤ i := by
            by_contra hle; exact hw (hcl i (by omega) w hadj)
          exact ⟨q, by omega, by rwa [at'_app L d w q (by omega)]⟩
    obtain ⟨M, hM, hl, hGM⟩ := ih (L ++ [w]) (by simp; omega) hG'
    exact ⟨M, (List.prefix_append L [w]).trans hM, hl, hGM⟩

lemma edges_eq {g g' n : ℕ} (hn : n ≤ 10) (h : ∀ x y, x < 10 → y < 10 → bit g x y = bit g' x y) :
    edges g n = edges g' n := by
  unfold edges
  apply List.flatMap_congr
  intro i hi
  have hi := List.mem_range.mp hi
  congr 1
  apply List.filter_congr
  intro j hj
  have hj := List.mem_range.mp hj
  rw [h i j (by omega) (by omega)]


omit [Fintype V] [DecidableRel G.Adj] in
lemma sat_sub {H : SimpleGraph V} {K K' : G.Subgraph} (hK : K.Connected)
    (hsK : ∀ x ∈ K.verts, ∀ y, K.Adj x y ↔ H.Adj x y)
    (hsK' : ∀ x ∈ K'.verts, ∀ y, K'.Adj x y ↔ H.Adj x y) {u : V} (hu : u ∈ K.verts)
    (hu' : u ∈ K'.verts) : K.verts ⊆ K'.verts := by
  intro x hx
  obtain ⟨⟨hpre⟩, _⟩ := SimpleGraph.Subgraph.connected_iff.mp hK
  obtain ⟨p⟩ := hpre ⟨u, hu⟩ ⟨x, hx⟩
  have key : ∀ (a b : K.verts) (_ : K.coe.Walk a b), a.1 ∈ K'.verts → b.1 ∈ K'.verts := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h _ ih =>
      intro ha
      apply ih
      have h1 : H.Adj _ _ := (hsK _ (Subtype.prop _) _).mp h
      exact K'.edge_vert ((hsK' _ ha _).mpr h1).symm
  exact key _ _ p hu'

omit [Fintype V] [DecidableRel G.Adj] in
lemma sat_eq {H : SimpleGraph V} {K K' : G.Subgraph} (hK : K.Connected)
    (hK' : K'.Connected) (hsK : ∀ x ∈ K.verts, ∀ y, K.Adj x y ↔ H.Adj x y)
    (hsK' : ∀ x ∈ K'.verts, ∀ y, K'.Adj x y ↔ H.Adj x y) {u : V} (hu : u ∈ K.verts)
    (hu' : u ∈ K'.verts) : K = K' := by
  have hv : K.verts = K'.verts :=
    Set.Subset.antisymm (sat_sub G hK hsK hsK' hu hu') (sat_sub G hK' hsK' hsK hu' hu)
  refine SimpleGraph.Subgraph.ext hv ?_
  funext x y
  apply propext
  by_cases hx : x ∈ K.verts
  · rw [hsK x hx, hsK' x (hv ▸ hx)]
  · have hx' : x ∉ K'.verts := hv ▸ hx
    exact iff_of_false (fun h => hx (K.edge_vert h)) (fun h => hx' (K'.edge_vert h))

structure Lab where
  f : ℕ → V
  idx : V → ℕ
  hidx : ∀ v, idx v < 10 ∧ f (idx v) = v
  hf : ∀ i, i < 10 → idx (f i) = i
  adj : ∀ i j, i < 10 → j < 10 → (bit pet i j = true ↔ G.Adj (f i) (f j))

omit [Fintype V] [DecidableRel G.Adj] in
lemma Lab.adj' (L : Lab G) (u v : V) : bit pet (L.idx u) (L.idx v) = true ↔ G.Adj u v := by
  have := L.adj _ _ (L.hidx u).1 (L.hidx v).1
  rwa [(L.hidx u).2, (L.hidx v).2] at this

omit [Fintype V] [DecidableRel G.Adj] in
lemma Lab.card (L : Lab G) (g : ℕ) (u : V) :
    {v | bit g (L.idx u) (L.idx v) = true}.ncard = deg g (L.idx u) := by
  rw [deg_eq]
  have : {v | bit g (L.idx u) (L.idx v) = true} = L.f '' ↑((Finset.range 10).filter fun j => bit g (L.idx u) j) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h; exact ⟨L.idx v, ⟨(L.hidx v).1, h⟩, (L.hidx v).2⟩
    · rintro ⟨j, ⟨hj, h⟩, rfl⟩; rwa [L.hf j hj]
  rw [this, Set.ncard_image_of_injOn, Set.ncard_coe_finset]
  intro i hi j hj e
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
  rw [← L.hf i hi.1, ← L.hf j hj.1, e]


def cyc (L : Lab G) (c : List ℕ) (hc : cycOK c = true) : G.Subgraph where
  verts := {x | L.idx x ∈ c}
  Adj x y := bit (cycG c) (L.idx x) (L.idx y) = true
  adj_sub {x y} h := (L.adj' G x y).mp (cycG_pet hc (L.hidx x).1 (L.hidx y).1 h).1
  edge_vert {x y} h := (cycG_pet hc (L.hidx x).1 (L.hidx y).1 h).2.1
  symm := ⟨fun x y h => by
    have hlt := (cycOK_spec hc).2.2.1
    rw [cycG_bit hlt _ _ (L.hidx x).1, or_comm, ← cycG_bit hlt _ _ (L.hidx y).1]; exact h⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma cyc_isCycle (L : Lab G) (c : List ℕ) (hc : cycOK c = true) : IsCycleSubgraph (cyc G L c hc) := by
  obtain ⟨hlen, _, hlt, _, hdeg⟩ := cycOK_spec hc
  refine ⟨?_, ?_⟩
  · have hmem : ∀ k (hk : k < c.length), L.f (c.getD (k) 0) ∈ (cyc G L c hc).verts := by
      intro k hk
      show L.idx (L.f (c.getD (k) 0)) ∈ c
      rw [List.getD_eq_getElem _ _ hk, L.hf _ (hlt _ (List.getElem_mem hk))]; exact List.getElem_mem hk
    have h0 := hmem 0 (by omega)
    have step : ∀ k (hk : k + 1 < c.length), (cyc G L c hc).Adj (L.f (c.getD (k) 0)) (L.f (c.getD (k + 1) 0)) := by
      intro k hk
      show bit (cycG c) (L.idx (L.f (c.getD (k) 0))) (L.idx (L.f (c.getD (k + 1) 0))) = true
      have a := hlt _ (List.getElem_mem (show k < c.length by omega))
      have b := hlt _ (List.getElem_mem hk)
      rw [List.getD_eq_getElem _ _ (show k < c.length by omega), List.getD_eq_getElem _ _ hk, L.hf _ a, L.hf _ b, cycG_bit hlt _ _ b]
      left
      unfold cycE
      rw [List.mem_iff_getElem]
      refine ⟨k, by simp; omega, ?_⟩
      simp only [List.getElem_zip, Prod.mk.injEq, true_and]
      rw [List.getElem_append_left (by simp; omega)]
      simp
    have reach : ∀ k (hk : k < c.length), (cyc G L c hc).coe.Reachable ⟨_, h0⟩ ⟨_, hmem k hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact Reachable.refl _
      | succ k ih =>
        intro hk
        have hs : (cyc G L c hc).coe.Adj ⟨_, hmem k (by omega)⟩ ⟨_, hmem (k + 1) hk⟩ := step k hk
        exact (ih (by omega)).trans hs.reachable
    have all : ∀ x : (cyc G L c hc).verts, (cyc G L c hc).coe.Reachable ⟨_, h0⟩ x := by
      rintro ⟨x, hx⟩
      obtain ⟨k, hk, e⟩ := List.getElem_of_mem (show L.idx x ∈ c from hx)
      have : (⟨x, hx⟩ : (cyc G L c hc).verts) = ⟨_, hmem k hk⟩ := Subtype.ext (by show x = L.f (c.getD k 0); rw [List.getD_eq_getElem _ _ hk, e, (L.hidx x).2])
      rw [this]; exact reach k hk
    rw [Subgraph.connected_iff]
    exact ⟨⟨fun x y => (all x).symm.trans (all y)⟩, ⟨_, h0⟩⟩
  · intro x hx
    exact (L.card G (cycG c) x).trans (hdeg _ hx)

def bitsOf (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bitsOf p k ||| (if p k then 1 <<< k else 0)

lemma bitsOf_bit (p : ℕ → Bool) : ∀ n k, (bitsOf p n).testBit k = (decide (k < n) && p k) := by
  intro n
  induction n with
  | zero => intro k; simp [bitsOf]
  | succ n ih =>
    intro k
    simp only [bitsOf, Nat.testBit_or, ih]
    split_ifs with h
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases e : n = k
      · subst e; simp [h]
      · simp [e]; rw [show decide (k < n) = decide (k ≤ n) by rw [decide_eq_decide]; omega]
    · by_cases e : n = k
      · subst e; simp [h]
      · simp; rw [show decide (k < n) = decide (k ≤ n) by rw [decide_eq_decide]; omega]

lemma bitsOf_lt (p : ℕ → Bool) : ∀ n, bitsOf p n < 2 ^ n := by
  intro n
  induction n with
  | zero => simp [bitsOf]
  | succ n ih =>
    simp only [bitsOf]
    apply Nat.or_lt_two_pow
    · exact ih.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    · split_ifs
      · rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) (by omega)
      · exact Nat.two_pow_pos _

lemma subG_out (m i j : ℕ) (hi : i < 10) (hj : j < 10) (h : bit (subG m) i j = true) : bit pet i j = true := by
  rw [PE_spec i hi j hj]
  unfold subG at h
  rw [mkG_bit _ (subG_lt m) _ _ hj] at h
  rcases h with h | h <;> obtain ⟨k, hk, he⟩ := List.mem_filterMap.mp h <;> split_ifs at he <;>
    have he := Option.some.inj he <;> have hm := PE_idx k (List.mem_range.mp hk) <;>
    have hl := PE_lt _ hm <;> rw [he] at hm hl <;> simp at hl
  · rwa [min_eq_left hl.1.le, max_eq_right hl.1.le]
  · rwa [min_eq_right hl.1.le, max_eq_left hl.1.le]

lemma covOK_spec {D : List (List ℕ)} (h : covOK D = true) :
    (∀ c ∈ D, cycOK c = true) ∧ (D.map cycG).Nodup ∧
    ∀ e ∈ PE, (D.filter fun c => bit (cycG c) e.1 e.2).length = 2 := by
  simp only [covOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma pet_cover (L : Lab G) (S : G.Subgraph) (hne : S.edgeSet.Nonempty) (hS : IsTwoRegular S)
    (hdel : (G.deleteEdges S.edgeSet).Connected) :
    ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
      (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
      ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞 := by
  classical
  let p : ℕ → Bool := fun k => decide (S.Adj (L.f (PE.getD k (0, 0)).1) (L.f (PE.getD k (0, 0)).2))
  let m := bitsOf p 15
  have hm : m < 32768 := bitsOf_lt p 15
  have hSm : ∀ u v, bit (subG m) (L.idx u) (L.idx v) = true ↔ S.Adj u v := by
    intro u v
    have hu := (L.hidx u).1
    have hv := (L.hidx v).1
    by_cases hadj : G.Adj u v
    · have hpe := (PE_spec _ hu _ hv).mp ((L.adj' G u v).mpr hadj)
      obtain ⟨k, hk, e⟩ := PE_mem _ hpe
      have key : bit (subG m) (L.idx u) (L.idx v) = bit (subG m) (PE.getD k (0, 0)).1 (PE.getD k (0, 0)).2 := by
        rw [e]
        rcases le_total (L.idx u) (L.idx v) with h | h
        · simp [min_eq_left h, max_eq_right h]
        · simp only [min_eq_right h, max_eq_left h]
          apply Bool.eq_iff_iff.mpr
          unfold subG
          rw [mkG_bit _ (subG_lt m) _ _ hv, mkG_bit _ (subG_lt m) _ _ hu, or_comm]
      rw [key, subG_bit m k hk, bitsOf_bit]
      simp only [hk, decide_true, Bool.true_and, p, decide_eq_true_eq, e]
      rcases le_total (L.idx u) (L.idx v) with h | h
      · simp [min_eq_left h, max_eq_right h, (L.hidx u).2, (L.hidx v).2]
      · simp only [min_eq_right h, max_eq_left h, (L.hidx u).2, (L.hidx v).2]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
    · exact iff_of_false (fun h => hadj ((L.adj' G u v).mp (subG_out m _ _ hu hv h))) (fun h => hadj (S.adj_sub h))
  have hcardS : ∀ u, deg (subG m) (L.idx u) = (S.neighborSet u).ncard := by
    intro u
    rw [← L.card G]
    congr 1; ext v; exact hSm u v
  have heven : evenG (subG m) = true := by
    simp only [evenG, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
    intro i hi
    have := hcardS (L.f i)
    rw [L.hf i hi] at this
    rw [this]
    by_cases hv : L.f i ∈ S.verts
    · exact Or.inr (hS _ hv)
    · left
      rw [Set.ncard_eq_zero (Set.toFinite _)]
      ext w; simp only [Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      exact fun h => hv (S.edge_vert h)
  have hm0 : m ≠ 0 := by
    intro h0
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | h u v =>
      have := (hSm u v).mpr he
      rw [h0] at this
      have hz : subG 0 = 0 := by decide +kernel
      rw [hz] at this; simp [bit] at this
  have htab := tab_ok
  simp only [tabOK, Bool.and_eq_true, List.all_eq_true] at htab
  have hent := evGo_spec m heven 15 0 rfl htab.2
  have hs0 : subG m ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero hm0
    have hk15 : k < 15 := by
      by_contra h
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h) : 2 ^ 15 ≤ 2 ^ k))] at hk
      simp at hk
    have := subG_bit m k hk15
    rw [h0, hk] at this
    simp [bit] at this
  obtain ⟨t, ht, hts⟩ := hent.resolve_left hs0
  have hto := htab.1 t ht
  unfold entOK at hto
  split_ifs at hto with h99
  · exfalso
    simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, Bool.not_eq_true', List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq] at hto
    obtain ⟨⟨h0, v, hv, hvt⟩, hcut⟩ := hto
    obtain ⟨P⟩ := hdel.preconnected (L.f 0) (L.f v)
    let T : Set V := {x | t.2.2.testBit (L.idx x) = true}
    obtain ⟨d, _, d1, d2⟩ := P.exists_boundary_dart T (by simp [T, L.hf 0 (by omega), h0]) (by simp [T, L.hf v hv, hvt])
    have hd := d.adj
    rw [deleteEdges_adj] at hd
    have hpe := (PE_spec _ (L.hidx d.fst).1 _ (L.hidx d.snd).1).mp ((L.adj' G _ _).mpr hd.1)
    rcases hcut _ hpe with h | h
    · apply hd.2
      show S.Adj d.fst d.snd
      rw [← hSm, ← hts]
      rcases le_total (L.idx d.fst) (L.idx d.snd) with q | q
      · simpa [min_eq_left q, max_eq_right q] using h
      · simp only [min_eq_right q, max_eq_left q] at h
        rw [hts] at h ⊢
        unfold subG at h ⊢
        rw [mkG_bit _ (subG_lt m) _ _ (L.hidx d.fst).1] at h
        rw [mkG_bit _ (subG_lt m) _ _ (L.hidx d.snd).1]
        exact h.symm
    · apply d2
      show t.2.2.testBit (L.idx d.snd) = true
      have d1' : t.2.2.testBit (L.idx d.fst) = true := d1
      rcases le_total (L.idx d.fst) (L.idx d.snd) with q | q
      · simp only [min_eq_left q, max_eq_right q] at h; rw [← h, d1']
      · simp only [min_eq_right q, max_eq_left q] at h; rw [h, d1']
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hto
  obtain ⟨hci, c0, hc0, hc0e⟩ := hto
  set D := covers.getD t.2.1 [] with hD
  have hDm : D ∈ covers := by rw [hD, List.getD_eq_getElem _ _ hci]; exact List.getElem_mem hci
  obtain ⟨hDc, hDnd, hD2⟩ := covOK_spec (List.all_eq_true.mp covers_ok D hDm)
  let K : {c // c ∈ D} → G.Subgraph := fun c => cyc G L c.1 (hDc c.1 c.2)
  have Kinj : Function.Injective K := by
    intro a b e
    apply Subtype.ext
    apply List.inj_on_of_nodup_map hDnd a.2 b.2
    apply Nat.eq_of_testBit_eq
    intro q
    by_cases hq : q < 100
    · have i : q / 10 < 10 := by omega
      have j : q % 10 < 10 := by omega
      have eq : q = 10 * (q / 10) + q % 10 := by omega
      rw [eq]
      change bit (cycG a.1) _ _ = bit (cycG b.1) _ _
      apply Bool.eq_iff_iff.mpr
      have := congrArg (fun H : G.Subgraph => H.Adj (L.f (q / 10)) (L.f (q % 10))) e
      simp only [K, cyc, L.hf _ i, L.hf _ j] at this
      exact iff_of_eq this
    · have ha := cycG_lt (cycOK_spec (hDc a.1 a.2)).2.2.1
      have hb := cycG_lt (cycOK_spec (hDc b.1 b.2)).2.2.1
      have hp : 2 ^ 100 ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (ha.trans_le hp), Nat.testBit_lt_two_pow (hb.trans_le hp)]
  refine ⟨Set.range K, ?_, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩; exact cyc_isCycle G L c.1 _
  · intro e he
    induction e using Sym2.ind with
    | h u v =>
      have hu := (L.hidx u).1
      have hv := (L.hidx v).1
      have hpe := (PE_spec _ hu _ hv).mp ((L.adj' G u v).mpr he)
      have h2 := hD2 _ hpe
      let A := D.attach.filter fun c => bit (cycG c.1) (L.idx u) (L.idx v)
      have hAnd : A.Nodup := (List.nodup_attach.mpr (List.Nodup.of_map _ hDnd)).filter _
      have hAlen : A.length = 2 := by
        rw [← h2]
        have : A.map Subtype.val = D.filter fun c => bit (cycG c) (min (L.idx u) (L.idx v)) (max (L.idx u) (L.idx v)) := by
          have hD' : D.attach.map Subtype.val = D := List.attach_map_subtype_val D
          conv_rhs => rw [← hD']
          rw [List.filter_map]
          congr 1
          apply List.filter_congr
          intro c _
          have hlt := (cycOK_spec (hDc c.1 c.2)).2.2.1
          simp only [Function.comp]
          rcases le_total (L.idx u) (L.idx v) with q | q
          · rw [min_eq_left q, max_eq_right q]
          · rw [min_eq_right q, max_eq_left q]; exact cycG_comm hlt _ _ hu hv
        rw [← this, List.length_map]
      have hset : {C ∈ Set.range K | s(u, v) ∈ C.edgeSet} = K '' ↑A.toFinset := by
        ext C
        constructor
        · rintro ⟨⟨c, rfl⟩, hC⟩
          refine ⟨c, ?_, rfl⟩
          simp only [Finset.mem_coe, List.mem_toFinset, A, List.mem_filter, List.mem_attach, true_and]
          exact hC
        · rintro ⟨c, hc, rfl⟩
          simp only [Finset.mem_coe, List.mem_toFinset, A, List.mem_filter, List.mem_attach, true_and] at hc
          exact ⟨⟨c, rfl⟩, hc⟩
      rw [hset, Set.ncard_image_of_injective _ Kinj, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup hAnd, hAlen]
  · intro C hCS hC
    let c1 : {c // c ∈ D} := ⟨c0, hc0⟩
    have hadj : ∀ x y, (K c1).Adj x y ↔ S.Adj x y := by
      intro x y
      show bit (cycG c0) (L.idx x) (L.idx y) = true ↔ _
      rw [hc0e, hts]; exact hSm x y
    have hSK : S = K c1 := by
      refine SimpleGraph.Subgraph.ext ?_ ?_
      · ext x
        constructor
        · intro hx
          have h2 := hS x hx
          obtain ⟨y, hy⟩ : (S.neighborSet x).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
          exact (K c1).edge_vert ((hadj x y).mpr hy)
        · intro hx
          have h2 := (cyc_isCycle G L c0 (hDc c0 hc0)).2 x hx
          obtain ⟨y, hy⟩ : ((K c1).neighborSet x).Nonempty := Set.nonempty_of_ncard_ne_zero (by
            change ((cyc G L c0 (hDc c0 hc0)).neighborSet x).ncard ≠ 0; omega)
          exact S.edge_vert ((hadj x y).mp hy)
      · funext x y; exact propext (hadj x y).symm
    obtain ⟨u, hu⟩ := (SimpleGraph.Subgraph.connected_iff.mp hC.1).2
    have hsat : ∀ x ∈ C.verts, ∀ y, C.Adj x y ↔ S.spanningCoe.Adj x y := by
      intro x hx y
      have heq : C.neighborSet x = S.neighborSet x :=
        Set.eq_of_subset_of_ncard_le (fun z hz => hCS.2 hz) (by rw [hC.2 x hx, hS x (hCS.1 hx)]) (Set.toFinite _)
      exact Set.ext_iff.mp heq y
    have : C = S := sat_eq G (H := S.spanningCoe) hC.1 (hSK ▸ (cyc_isCycle G L c0 (hDc c0 hc0)).1)
      hsat (fun _ _ _ => Iff.rfl) hu (hCS.1 hu)
    exact ⟨c1, hSK.symm.trans this.symm⟩

lemma solve (hn10 : Fintype.card V ≤ 10) (hn6 : 6 ≤ Fintype.card V) (hev : Even (Fintype.card V))
    (hk : IsKConnected G 2) (hreg : G.IsRegularOfDegree 3)
    (hno : ¬ ∃ c : Sym2 V → Fin 3, ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w))
    (htri : G.CliqueFree 3) (S : G.Subgraph) (hne : S.edgeSet.Nonempty) (hS : IsTwoRegular S)
    (hdel : (G.deleteEdges S.edgeSet).Connected) :
    ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
      (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
      ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞 := by
  classical
  set n := Fintype.card V with hndef
  have hconn : G.Connected := by
    have := hk.2 ∅ (by simp)
    rw [Finset.coe_empty, Set.compl_empty] at this
    exact G.induceUnivIso.connected_iff.mp this
  obtain ⟨a⟩ := hconn.nonempty
  obtain ⟨b, c, d, hbc, hbd, hcd, hN⟩ := Finset.card_eq_three.mp (show (G.neighborFinset a).card = 3 from hreg a)
  have hab : G.Adj a b := by rw [← mem_neighborFinset, hN]; simp
  have hac : G.Adj a c := by rw [← mem_neighborFinset, hN]; simp
  have had : G.Adj a d := by rw [← mem_neighborFinset, hN]; simp
  have hdb := hbd.symm
  have hdc := hcd.symm
  let L0 : List V := [a, b, c, d]
  have hL0 : Good G L0 a := by
    refine ⟨?_, by simp [L0], fun v h1 h2 => by simp [L0] at h2; omega,
      fun u v p h1 h2 h3 => by simp [L0] at h3; omega⟩
    simp [L0, hab.ne, hac.ne, had.ne, hbc, hdb.symm, hdc.symm]
  obtain ⟨M, hpre, hMl, hnd, _, hpar, hmono⟩ := extend G hconn a (n - 4) L0 (by simp [L0]; omega) hL0
  let f := at' M a
  have hf0 : ∀ i < 4, f i = at' L0 a i := by
    intro i hi
    obtain ⟨t, rfl⟩ := hpre
    simp [f, at', List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < L0.length by simpa [L0])]
  have finj : ∀ i j, i < n → j < n → f i = f j → i = j := by
    intro i j hi hj e
    simp only [f, at', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < M.length by omega),
      List.getElem?_eq_getElem (show j < M.length by omega), Option.getD_some] at e
    exact (List.Nodup.getElem_inj_iff hnd).mp e
  have fsurj : ∀ x : V, ∃ i < n, f i = x := by
    intro x
    have : M.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hMl])
    have hx : x ∈ M := List.mem_toFinset.mp (this ▸ Finset.mem_univ x)
    obtain ⟨i, hi, e⟩ := mem_at' M a x hx
    exact ⟨i, by omega, e⟩
  let G0 := enc fun i j => decide (i < n ∧ j < n ∧ G.Adj (f i) (f j))
  have hG0 : ∀ i j, i < 10 → j < 10 → (bit G0 i j ↔ i < n ∧ j < n ∧ G.Adj (f i) (f j)) := by
    intro i j hi hj; simp [G0, enc_bit _ i j hi hj]
  have hA : ∀ i j, i < n → j < n → (bit G0 i j ↔ G.Adj (f i) (f j)) := by
    intro i j hi hj; rw [hG0 i j (by omega) (by omega)]; simp [hi, hj]
  have C : Canon n G0 := by
    refine ⟨hn10, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hx hy
      apply Bool.eq_iff_iff.mpr
      rw [hG0 x y hx hy, hG0 y x hy hx, G.adj_comm]; tauto
    · intro x y hx hy h
      obtain ⟨h1, h2, h3⟩ := (hG0 x y hx hy).mp h
      exact ⟨h1, h2, fun e => h3.ne (e ▸ rfl)⟩
    · intro x hx
      rw [deg_eq, ← hreg (f x), ← card_neighborFinset_eq_degree]
      apply Finset.card_bij (fun j _ => f j)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        simpa using ((hG0 x j (by omega) hj.1).mp hj.2).2.2
      · intro i hi j hj e
        simp only [Finset.mem_filter, Finset.mem_range] at hi hj
        exact finj i j ((hG0 x i (by omega) hi.1).mp hi.2).2.1 ((hG0 x j (by omega) hj.1).mp hj.2).2.1 e
      · intro y hy
        obtain ⟨j, hj, rfl⟩ := fsurj y
        refine ⟨j, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, (hA x j hx hj).mpr (by simpa using hy)⟩
    · rw [hA 0 1 (by omega) (by omega), hf0 0 (by omega), hf0 1 (by omega)]; exact hab
    · rw [hA 0 2 (by omega) (by omega), hf0 0 (by omega), hf0 2 (by omega)]; exact hac
    · rw [hA 0 3 (by omega) (by omega), hf0 0 (by omega), hf0 3 (by omega)]; exact had
    · intro v hv hvn
      obtain ⟨q, hq, h, _⟩ := hpar v hv (by omega)
      exact ⟨q, hq, (hA q v (by omega) hvn).mpr h⟩
    · intro u v p hu huv hvn hp10 h
      have hp : p < n := ((hG0 p v hp10 (by omega)).mp h).1
      obtain ⟨q, hq, h'⟩ := hmono u v p hu huv (by omega) (by omega) ((hA p v hp hvn).mp h)
      exact ⟨q, hq, (hA q u (by omega) (by omega)).mpr h'⟩
  have hcases : n = 6 ∨ n = 8 ∨ n = 10 := by
    obtain ⟨m, hm⟩ := hev; omega
  obtain ⟨g', hg', hleaf⟩ := go_spec C (n + 1) 1 4 init (inv0 C) (all_ok n hcases)
  have hee := edges_eq hn10 hg'
  have hnt : hasTri g' n = false := by
    unfold hasTri
    rw [hee, List.any_eq_false]
    rintro ⟨i, j⟩ hij h
    obtain ⟨hij1, hjn, hb⟩ := mem_edges.mp hij
    simp only [bne_iff_ne, ne_eq] at h
    obtain ⟨k, hk'⟩ := Nat.exists_testBit_of_ne_zero h
    have hk10 : k < 10 := by
      by_contra hkk
      have hr : row g' i < 2 ^ 10 := Nat.mod_lt _ (by omega)
      have := Nat.testBit_lt_two_pow (hr.trans_le (Nat.pow_le_pow_right (by omega) (show 10 ≤ k by omega)))
      rw [Nat.testBit_and, this] at hk'; simp at hk'
    rw [Nat.testBit_and, row_testBit _ _ _ hk10, row_testBit _ _ _ hk10, hg' i k (by omega) hk10,
      hg' j k (by omega) hk10, Bool.and_eq_true] at hk'
    have h1 := (hA i j (by omega) hjn).mp hb
    have h2 := ((hG0 i k (by omega) hk10).mp hk'.1).2.2
    have h3 := ((hG0 j k (by omega) hk10).mp hk'.2).2.2
    exact htri _ (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)
  unfold leaf at hleaf
  rw [hnt, hee] at hleaf
  set E := edges G0 n with hE
  have hEm : ∀ i j, (i, j) ∈ E ↔ i < j ∧ j < n ∧ G.Adj (f i) (f j) := by
    intro i j; rw [hE, mem_edges]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hA i j (by omega) h2).mp h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hA i j (by omega) h2).mpr h3⟩
  cases hcol : colr E 0 0 0 with
  | some cs =>
    exfalso
    apply hno
    obtain ⟨hl, hcs, hdis⟩ := colr_spec E 0 0 0 cs hcol
    let idx : V → ℕ := fun v => (fsurj v).choose
    have hidx : ∀ v, idx v < n ∧ f (idx v) = v := fun v => (fsurj v).choose_spec
    let col : ℕ → ℕ → ℕ := fun i j => cs.getD (E.idxOf (min i j, max i j)) 0
    let cf : Sym2 V → Fin 3 := Sym2.lift ⟨fun u v => ⟨col (idx u) (idx v) % 3, Nat.mod_lt _ (by omega)⟩,
      fun u v => by simp only [col, min_comm (idx u), max_comm (idx u)]⟩
    have hpos : ∀ u v, G.Adj u v → ∃ t, ∃ ht : t < E.length,
        (E[t] = (idx u, idx v) ∨ E[t] = (idx v, idx u)) ∧ col (idx u) (idx v) = cs.getD t 0 := by
      intro u v huv
      have hne : idx u ≠ idx v := fun e => huv.ne (by rw [← (hidx u).2, ← (hidx v).2, e])
      have hmem : (min (idx u) (idx v), max (idx u) (idx v)) ∈ E := by
        rw [hEm]
        refine ⟨by omega, max_lt (hidx u).1 (hidx v).1, ?_⟩
        rcases le_total (idx u) (idx v) with h | h
        · rw [min_eq_left h, max_eq_right h, (hidx u).2, (hidx v).2]; exact huv
        · rw [min_eq_right h, max_eq_left h, (hidx u).2, (hidx v).2]; exact huv.symm
      refine ⟨E.idxOf _, List.idxOf_lt_length_of_mem hmem, ?_, rfl⟩
      rw [List.getElem_idxOf]
      rcases le_total (idx u) (idx v) with h | h
      · left; rw [min_eq_left h, max_eq_right h]
      · right; rw [min_eq_right h, max_eq_left h]
    refine ⟨cf, fun u v w huv huw hvw heq => ?_⟩
    obtain ⟨s, hs, hse, hsc⟩ := hpos u v huv
    obtain ⟨t, ht, hte, htc⟩ := hpos u w huw
    have heq' : col (idx u) (idx v) % 3 = col (idx u) (idx w) % 3 := congrArg Fin.val heq
    rw [hsc, htc, Nat.mod_eq_of_lt (hcs s hs).1, Nat.mod_eq_of_lt (hcs t ht).1] at heq'
    have hvw' : idx v ≠ idx w := fun e => hvw (by rw [← (hidx v).2, ← (hidx w).2, e])
    have huv' : idx u ≠ idx v := fun e => huv.ne (by rw [← (hidx u).2, ← (hidx v).2, e])
    have huw' : idx u ≠ idx w := fun e => huw.ne (by rw [← (hidx u).2, ← (hidx w).2, e])
    rcases lt_trichotomy s t with hst | rfl | hst
    · have := hdis s t hs ht hst heq'
      rcases hse with e1 | e1 <;> rcases hte with e2 | e2 <;> rw [e1, e2] at this <;> simp at this
    · rcases hse with e1 | e1 <;> rcases hte with e2 | e2 <;> rw [e1] at e2 <;> simp at e2 <;> omega
    · have := hdis t s ht hs hst heq'.symm
      rcases hse with e1 | e1 <;> rcases hte with e2 | e2 <;> rw [e1, e2] at this <;> simp at this

  | none =>
    rw [hcol] at hleaf
    simp only [Option.isSome_none, Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hleaf
    obtain ⟨h10, hP⟩ := hleaf
    have hr := List.all_eq_true.mp rl_ok E hP
    have hElt : ∀ e ∈ E, e.1 < 10 ∧ e.2 < 10 := by
      rintro ⟨i, j⟩ h
      obtain ⟨h1, h2, _⟩ := mem_edges.mp h
      simp only; omega
    have hmk : ∀ i j, i < 10 → j < 10 → bit (mkG E) i j = bit G0 i j := by
      intro i j hi hj
      apply Bool.eq_iff_iff.mpr
      rw [mkG_bit E hElt i j hj, hE, mem_edges, mem_edges]
      constructor
      · rintro (h | h)
        · exact h.2.2
        · rw [C.sym i j hi hj]; exact h.2.2
      · intro h
        obtain ⟨h1, h2, h3⟩ := C.out i j hi hj h
        rcases Nat.lt_or_gt_of_ne h3 with q | q
        · exact Or.inl ⟨q, h2, h⟩
        · exact Or.inr ⟨q, h1, (C.sym i j hi hj) ▸ h⟩
    simp only [rlOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    let R := rl (mkG E)
    let idx0 : V → ℕ := fun v => (fsurj v).choose
    have hidx0 : ∀ v, idx0 v < 10 ∧ f (idx0 v) = v := fun v => by
      obtain ⟨h1, h2⟩ := (fsurj v).choose_spec
      exact ⟨by show (fsurj v).choose < 10; omega, h2⟩
    let L : Lab G :=
      { f := fun i => f (R i)
        idx := fun v => R (idx0 v)
        hidx := fun v => ⟨(hr _ (hidx0 v).1).1.1, by
          show f (rl (mkG E) (rl (mkG E) (idx0 v))) = v
          rw [(hr _ (hidx0 v).1).1.2]; exact (hidx0 v).2⟩
        hf := fun i hi => by
          show R (idx0 (f (R i))) = i
          have hRi : R i < 10 := (hr i hi).1.1
          have : idx0 (f (R i)) = R i := finj _ _ (by have := (hidx0 (f (R i))).1; omega) (by omega) (hidx0 _).2
          rw [this]; exact (hr i hi).1.2
        adj := fun i j hi hj => by
          rw [(hr i hi).2 j hj, hmk _ _ (hr i hi).1.1 (hr j hj).1.1]
          exact hA _ _ (by have := (hr i hi).1.1; show R i < n; unfold R; omega)
            (by have := (hr j hj).1.1; show R j < n; unfold R; omega) }
    exact pet_cover G L S hne hS hdel

end Cub

theorem OMA.solution : OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H2_R1.H1 := by
  intro V _ G _ h10 h6 hev hk hreg S hne hS hdel
  by_cases hcol : ∃ c : Sym2 V → Fin 3, ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w →
      c s(u, v) ≠ c s(u, w)
  · obtain ⟨c, hc⟩ := hcol
    exact Core.core hreg c hc S hS
  · by_cases htri : G.CliqueFree 3
    · exact Cub.solve G h10 h6 hev hk hreg hcol htri S hne hS hdel
    · exact absurd (CubT.solve G h10 h6 hev hk hreg htri) hcol
