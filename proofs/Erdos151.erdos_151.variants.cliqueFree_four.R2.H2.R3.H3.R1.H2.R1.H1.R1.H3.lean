import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3_H3_R1_H2_R1_H1_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384108
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384119
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384152
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384311

/-!
# Erdős 151 at order 61 for graphs without four-cliques

Under the branch hypothesis H(61) = 13 a counterexample forces a
subgraph with a triangle in a vertex link. This supplies a four-clique.
The proof uses minimal obstructions, Hall matching on triangle incidences,
the seven-vertex link bound and weighted pivot counts.
-/

-- Credit: @ThatServerGuy
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383470
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383252
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382371
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383764

namespace LocalFacts151
open Finset SimpleGraph
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/reductions/Erdos151.erdos_151.R3.lean#L19-L24
def H1 : Prop := ∀ (n : ℕ) (G R : SimpleGraph (Fin n)) (N : Finset (Fin n)),
  R ≤ G → R.CliqueFree 3 → (N.filter fun x => ∃ y ∈ N, G.Adj x y).card ≤ 7 →
  ∃ A ⊆ N, R.IsIndepSet (A : Set (Fin n)) ∧
    ∀ q : Finset (Fin n), q.Nonempty →
      Maximal (fun t : Finset (Fin n) => t ⊆ N ∧ G.IsClique (t : Set (Fin n))) q →
      (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/reductions/Erdos151.erdos_151.R3.lean#L100-L151
lemma H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hnonempty : sizes.Nonempty :=
    ⟨0, fun _ _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  have hfinite : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s, hs⟩ := hk F hF
    simpa [hs.card_eq] using Finset.card_le_univ s
  exact (hnonempty.csSup_mem hfinite) F hF

/-- Any vertex neighborhood misses every maximal clique, bounding `τ(G)` by `n - deg(v)`. -/
lemma neighborhood_bound {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (hv : Erdos151.H n ≤ (univ.filter (G.Adj v)).card) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  let N := univ.filter (G.Adj v)
  have hhit : G.IsCliqueTransversal Nᶜ := by
    intro t ht
    by_contra! h
    have hAdj (w : Fin n) (hw : w ∈ t) : G.Adj v w :=
      (mem_filter.mp (not_not.mp (by simpa only [mem_compl] using h w hw))).2
    have hc : G.IsClique (↑(insert v t) : Set (Fin n)) := by
      rw [coe_insert]
      exact ht.1.1.insert (fun w hw _ => hAdj w hw)
    have hv' : v ∈ t := ht.1.2 hc (subset_insert _ _) (mem_insert_self _ _)
    exact G.irrefl (hAdj v hv')
  refine (csInf_le' (show Nᶜ.card ∈ {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}
    from ⟨Nᶜ, hhit, rfl⟩)).trans ?_
  rw [card_compl, Fintype.card_fin]
  exact Nat.sub_le_sub_left hv n

/-- Any triangle-free graph `F` with an edge inside every big maximal clique of `G` yields the bound. -/
lemma bound_of_hitting {n : ℕ} (G F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3)
    (hit : ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  obtain ⟨s, hs⟩ := H_attained F hF
  have htransversal : G.IsCliqueTransversal sᶜ := by
    intro t ht
    obtain ⟨u, hu, v, hv, huv⟩ := hit t ht
    by_cases hsu : u ∈ s
    · by_cases hsv : v ∈ s
      · exact (hs.isIndepSet hsu hsv huv.ne huv).elim
      · exact ⟨v, hv, mem_compl.mpr hsv⟩
    · exact ⟨u, hu, mem_compl.mpr hsu⟩
  apply csInf_le'
  exact ⟨sᶜ, htransversal, by rw [card_compl, Fintype.card_fin, hs.card_eq]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/reductions/Erdos151.erdos_151.R3.lean#L219-L243
lemma erase_in_link {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (U q : Finset V) (v : V) (hv : v ∈ q) (hq : G.IsBigMaximalClique q) (hU : q ⊆ U) :
    (q.erase v).Nonempty ∧
    Maximal (fun t : Finset V => t ⊆ U.filter (G.Adj v) ∧ G.IsClique (t : Set V))
      (q.erase v) := by
  classical
  have hc := hq.2
  refine ⟨card_pos.mp (by rw [card_erase_of_mem hv]; omega), ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro x hx
    obtain ⟨hxv, hxq⟩ := mem_erase.mp hx
    exact mem_filter.mpr ⟨hU hxq, hq.1.1 hv hxq hxv.symm⟩
  · intro x hx y hy hxy
    exact hq.1.1 (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy
  · intro t ht hqt
    have hcl : G.IsClique (↑(insert v t) : Set V) := by
      rw [coe_insert]
      exact ht.2.insert (fun x hx _ => (mem_filter.mp (ht.1 hx)).2)
    have hsub : q ⊆ insert v t := by
      intro x hx
      by_cases he : x = v
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert_of_mem (hqt (mem_erase.mpr ⟨he,hx⟩))
    intro x hx
    exact mem_erase.mpr ⟨(mem_filter.mp (ht.1 hx)).2.ne.symm,
      hq.1.2 hcl hsub (mem_insert_of_mem hx)⟩

end LocalFacts151

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos151.erdos_151.R3.H1.lean#L3-L1040 (via LTS Wiki)

/-
The seven-vertex link extension in Erdős problem 151

The finite criterion and the earlier exhaustive C++ verification are due to
ellisjr in the parent reduction (PR 17956). Here the Lean kernel checks a
finite certificate, including all graph relabellings and exceptional cases.
-/

/- ## Finite classification of seven-vertex graph masks -/

namespace SevenMasks

/-- The edge (i,j), i<j, occupies bit j*(j-1)/2 + i. -/
def inside (s : Nat) : Nat :=
  (#[0, 0, 0, 1, 0, 2, 4, 7, 0, 8, 16, 25, 32, 42, 52, 63, 0, 64, 128, 193, 256, 322, 388, 455, 512, 584, 656, 729, 800, 874, 948, 1023, 0, 1024, 2048, 3073, 4096, 5122, 6148, 7175, 8192, 9224, 10256, 11289, 12320, 13354, 14388, 15423, 16384, 17472, 18560, 19649, 20736, 21826, 22916, 24007, 25088, 26184, 27280, 28377, 29472, 30570, 31668, 32767, 0, 32768, 65536, 98305, 131072, 163842, 196612, 229383, 262144, 294920, 327696, 360473, 393248, 426026, 458804, 491583, 524288, 557120, 589952, 622785, 655616, 688450, 721284, 754119, 786944, 819784, 852624, 885465, 918304, 951146, 983988, 1016831, 1048576, 1082368, 1116160, 1149953, 1183744, 1217538, 1251332, 1285127, 1318912, 1352712, 1386512, 1420313, 1454112, 1487914, 1521716, 1555519, 1589248, 1623104, 1656960, 1690817, 1724672, 1758530, 1792388, 1826247, 1860096, 1893960, 1927824, 1961689, 1995552, 2029418, 2063284, 2097151] : Array Nat)[s]?.getD 0

def MaxClique (g q : Nat) : Prop :=
  q ≠ 0 ∧ inside q &&& g = inside q ∧
    ∀ v : Fin 7, q.testBit v.val = false →
      inside (q ||| 2^v.val) &&& g ≠ inside (q ||| 2^v.val)

def Indep (r s : Nat) : Prop := inside s &&& r = 0

def Stable (g s : Nat) : Prop :=
  Indep g s ∧ ∀ q < 128, MaxClique g q → s &&& q ≠ 0



/-- Pull back the candidate graph along each of these vertex permutations. -/
def permutations : List (List Nat) := [[1, 0, 2, 3, 4, 5, 6],
  [2, 1, 0, 3, 4, 5, 6],
  [0, 2, 1, 3, 4, 5, 6],
  [3, 1, 2, 0, 4, 5, 6],
  [0, 3, 2, 1, 4, 5, 6],
  [0, 1, 3, 2, 4, 5, 6],
  [4, 1, 2, 3, 0, 5, 6],
  [0, 4, 2, 3, 1, 5, 6],
  [0, 1, 4, 3, 2, 5, 6],
  [0, 1, 2, 4, 3, 5, 6],
  [5, 1, 2, 3, 4, 0, 6],
  [0, 5, 2, 3, 4, 1, 6],
  [0, 1, 5, 3, 4, 2, 6],
  [0, 1, 2, 5, 4, 3, 6],
  [0, 1, 2, 3, 5, 4, 6],
  [6, 1, 2, 3, 4, 5, 0],
  [0, 6, 2, 3, 4, 5, 1],
  [0, 1, 6, 3, 4, 5, 2],
  [0, 1, 2, 6, 4, 5, 3],
  [0, 1, 2, 3, 6, 5, 4],
  [0, 1, 2, 3, 4, 6, 5],
  [0, 3, 4, 1, 2, 6, 5],
  [0, 1, 3, 2, 5, 4, 6],
  [0, 2, 1, 3, 4, 6, 5],
  [0, 2, 1, 3, 5, 4, 6],
  [0, 2, 1, 4, 3, 5, 6],
  [2, 0, 4, 1, 6, 3, 5],
  [3, 1, 6, 0, 4, 5, 2],
  [1, 0, 2, 4, 3, 5, 6],
  [2, 3, 0, 1, 4, 6, 5],
  [6, 3, 5, 4, 2, 0, 1],
  [0, 2, 1, 4, 3, 6, 5],
  [0, 1, 3, 2, 4, 6, 5],
  [0, 1, 4, 5, 2, 3, 6],
  [0, 2, 1, 3, 6, 4, 5],
  [1, 0, 2, 3, 5, 4, 6]]
def permutationsE : List (List Nat) := [[0, 2, 1, 4, 3, 5, 7, 6, 8, 9, 11, 10, 12, 13, 14, 16, 15, 17, 18, 19, 20],
  [2, 1, 0, 5, 4, 3, 8, 7, 6, 9, 12, 11, 10, 13, 14, 17, 16, 15, 18, 19, 20],
  [1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 12, 11, 13, 14, 15, 17, 16, 18, 19, 20],
  [4, 5, 2, 3, 0, 1, 9, 7, 8, 6, 13, 11, 12, 10, 14, 18, 16, 17, 15, 19, 20],
  [3, 1, 5, 0, 4, 2, 6, 9, 8, 7, 10, 13, 12, 11, 14, 15, 18, 17, 16, 19, 20],
  [0, 3, 4, 1, 2, 5, 6, 7, 9, 8, 10, 11, 13, 12, 14, 15, 16, 18, 17, 19, 20],
  [7, 8, 2, 9, 4, 5, 6, 0, 1, 3, 14, 11, 12, 13, 10, 19, 16, 17, 18, 15, 20],
  [6, 1, 8, 3, 9, 5, 0, 7, 2, 4, 10, 14, 12, 13, 11, 15, 19, 17, 18, 16, 20],
  [0, 6, 7, 3, 4, 9, 1, 2, 8, 5, 10, 11, 14, 13, 12, 15, 16, 19, 18, 17, 20],
  [0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11, 12, 14, 13, 15, 16, 17, 19, 18, 20],
  [11, 12, 2, 13, 4, 5, 14, 7, 8, 9, 10, 0, 1, 3, 6, 20, 16, 17, 18, 19, 15],
  [10, 1, 12, 3, 13, 5, 6, 14, 8, 9, 0, 11, 2, 4, 7, 15, 20, 17, 18, 19, 16],
  [0, 10, 11, 3, 4, 13, 6, 7, 14, 9, 1, 2, 12, 5, 8, 15, 16, 20, 18, 19, 17],
  [0, 1, 2, 10, 11, 12, 6, 7, 8, 14, 3, 4, 5, 13, 9, 15, 16, 17, 20, 19, 18],
  [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15, 16, 17, 18, 20, 19],
  [16, 17, 2, 18, 4, 5, 19, 7, 8, 9, 20, 11, 12, 13, 14, 15, 0, 1, 3, 6, 10],
  [15, 1, 17, 3, 18, 5, 6, 19, 8, 9, 10, 20, 12, 13, 14, 0, 16, 2, 4, 7, 11],
  [0, 15, 16, 3, 4, 18, 6, 7, 19, 9, 10, 11, 20, 13, 14, 1, 2, 17, 5, 8, 12],
  [0, 1, 2, 15, 16, 17, 6, 7, 8, 19, 10, 11, 12, 20, 14, 3, 4, 5, 18, 9, 13],
  [0, 1, 2, 3, 4, 5, 15, 16, 17, 18, 10, 11, 12, 13, 20, 6, 7, 8, 9, 19, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 10, 11, 12, 13, 14, 20],
  [3, 6, 9, 0, 4, 7, 1, 5, 8, 2, 15, 18, 19, 16, 17, 10, 13, 14, 11, 12, 20],
  [0, 3, 4, 1, 2, 5, 10, 11, 13, 12, 6, 7, 9, 8, 14, 15, 16, 18, 17, 20, 19],
  [1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20],
  [1, 0, 2, 3, 5, 4, 10, 12, 11, 13, 6, 8, 7, 9, 14, 15, 17, 16, 18, 20, 19],
  [1, 0, 2, 6, 8, 7, 3, 5, 4, 9, 10, 12, 11, 14, 13, 15, 17, 16, 19, 18, 20],
  [4, 0, 3, 11, 13, 10, 2, 5, 1, 12, 16, 18, 15, 20, 17, 7, 9, 6, 14, 8, 19],
  [4, 18, 16, 3, 0, 15, 9, 7, 19, 6, 13, 11, 20, 10, 14, 5, 2, 17, 1, 8, 12],
  [0, 2, 1, 7, 6, 8, 4, 3, 5, 9, 11, 10, 12, 14, 13, 16, 15, 17, 19, 18, 20],
  [5, 1, 3, 2, 4, 0, 8, 9, 6, 7, 17, 18, 15, 16, 19, 12, 13, 10, 11, 14, 20],
  [20, 14, 19, 11, 16, 7, 13, 18, 9, 4, 12, 17, 8, 2, 5, 10, 15, 6, 0, 3, 1],
  [1, 0, 2, 6, 8, 7, 3, 5, 4, 9, 15, 17, 16, 19, 18, 10, 12, 11, 14, 13, 20],
  [0, 3, 4, 1, 2, 5, 6, 7, 9, 8, 15, 16, 18, 17, 19, 10, 11, 13, 12, 14, 20],
  [0, 6, 7, 10, 11, 14, 1, 2, 8, 12, 3, 4, 9, 13, 5, 15, 16, 19, 20, 17, 18],
  [1, 0, 2, 3, 5, 4, 10, 12, 11, 13, 15, 17, 16, 18, 20, 6, 8, 7, 9, 14, 19],
  [0, 2, 1, 4, 3, 5, 11, 10, 12, 13, 7, 6, 8, 9, 14, 16, 15, 17, 18, 20, 19]]
def exceptions : List Nat := [236, 1260, 3308, 3948, 7916, 34028, 35052, 35185, 36076, 36274, 36716, 36724, 39584, 39585, 39587, 39657, 40684, 101612, 101740, 102252, 104012, 104020, 104022, 104052, 104096, 104100, 104108, 104156, 104172, 104177, 104180, 106208, 106209, 106220, 106353, 106354, 112468, 112492, 112500, 128876, 128884, 237292, 241524, 255574, 255655, 255662, 257772, 257905, 515820]

-- Each integer represents a column of a truth table; each row represents a graph.
def top (width : Nat) := 2^(2^width)-1
def col (width hi j : Nat) :=
  if j < width then (top width / (2^(2^j)+1)) <<< 2^j
  else if hi.testBit (j-width) then top width else 0
def allOf (U : Nat) (xs : List Nat) (f : Nat → Nat) :=
  xs.foldl (fun acc x => acc &&& f x) U
def anyOf (xs : List Nat) (f : Nat → Nat) :=
  xs.foldl (fun acc x => acc ||| f x) 0
def present (m : Nat) := (List.range 21).filter m.testBit

def cliqueWord (w p s : Nat) := allOf (top w) (present (inside s)) (col w p)
def indepWord (w p s : Nat) := top w ^^^ anyOf (present (inside s)) (col w p)
def maxWord (w p s : Nat) :=
  cliqueWord w p s &&&
    (top w ^^^ anyOf ((List.range 7).filter fun v => !s.testBit v)
      (fun v => cliqueWord w p (s ||| 2^v)))
def stableWord (w p s : Nat) :=
  indepWord w p s &&&
    (top w ^^^ anyOf ((List.range 127).map Nat.succ |>.filter fun q => s &&& q == 0)
      (maxWord w p))
def dropWord (w p : Nat) (perm : List Nat) :=
  (List.range 21).foldl (fun acc j =>
    let x := col w p j
    let y := col w p (perm[j]?.getD 21)
    (x &&& (top w ^^^ y)) ||| ((top w ^^^ (x ^^^ y)) &&& acc)) 0

def knownWord (w p : Nat) :=
  anyOf (exceptions.filter fun g => g >>> w == p) (fun g => 2^(g % (2^w)))
def coveredWord (w p : Nat) :=
  (permutationsE.foldl (fun acc e => acc ||| dropWord w p e) 0) |||
    anyOf (List.range 128) (stableWord w p) ||| knownWord w p


private def rawCol : Nat → Nat → Nat
  | 0, _ => 0
  | w+1, j => if w=j then top w <<< 2^w else
      rawCol w j * (1 + 2^(2^w))

private theorem rawCol_bound (w j : Nat) : rawCol w j < 2^(2^w) := by
  induction w with
  | zero => simp [rawCol]
  | succ w ih =>
    have hp : 0 < 2^(2^w) := by positivity
    rw [rawCol, pow_succ 2 w, show 2^w * 2 = 2^w + 2^w by omega, pow_add]
    split
    · rw [Nat.shiftLeft_eq, top]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp
    · have h : rawCol w j ≤ 2^(2^w)-1 := by omega
      calc rawCol w j * (1+2^(2^w)) ≤ (2^(2^w)-1) * (1+2^(2^w)) := Nat.mul_le_mul_right _ h
           _ < _ := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ 2^(2^w))]

private theorem raw_fold (w j i : Nat) :
    (rawCol w j * (1+2^(2^w))).testBit i =
      if i < 2^w then (rawCol w j).testBit i else (rawCol w j).testBit (i-2^w) := by
  rw [show rawCol w j * (1+2^(2^w)) = 2^(2^w)*rawCol w j + rawCol w j by ring,
    Nat.testBit_two_pow_mul_add _ (rawCol_bound w j)]

private theorem rawCol_at (w j i : Nat) (hj : j < w) (hi : i < 2^w) :
    (rawCol w j).testBit i = i.testBit j := by
  induction w generalizing i with
  | zero => omega
  | succ w ih =>
    rw [rawCol]
    by_cases h : i < 2^w
    · by_cases k : w=j
      · subst j
        simp [Nat.testBit_shiftLeft, Nat.not_le.mpr h, Nat.testBit_lt_two_pow h]
      · have hjw : j < w := by omega
        simp [k, raw_fold, h, ih i hjw h]
    · have le : 2^w ≤ i := by omega
      have small : i-2^w < 2^w := by rw [pow_succ] at hi; omega
      have hform : i = 2^w + (i-2^w) := by omega
      by_cases k : w=j
      · subst j
        simp only [if_true, Nat.testBit_shiftLeft, decide_eq_true le, Bool.true_and,
          top, Nat.testBit_two_pow_sub_one, decide_eq_true small]
        conv_rhs => rw [hform, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow small]
        rfl
      · have hjw : j < w := by omega
        simp only [if_neg k, raw_fold, if_neg h]
        rw [ih _ hjw small]
        conv_rhs => rw [hform, Nat.testBit_two_pow_add_gt hjw]

private theorem columns_match : ∀ j : Fin 21, col 21 0 j = rawCol 21 j := by decide +kernel

private theorem col_at {i j : Nat} (hi : i < 2^21) (hj : j < 21) :
    (col 21 0 j).testBit i = i.testBit j := by
  rw [columns_match ⟨j,hj⟩, rawCol_at _ _ _ hj hi]

private theorem all_at_aux (xs : List Nat) (f : Nat → Nat) (u i : Nat) :
    (xs.foldl (fun acc x => acc &&& f x) u).testBit i = true ↔
      u.testBit i = true ∧ ∀ x ∈ xs, (f x).testBit i = true := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih => simp [ih, and_assoc]

private theorem any_at_aux {α : Type} (xs : List α) (f : α → Nat) (u i : Nat) :
    (xs.foldl (fun acc x => acc ||| f x) u).testBit i = true ↔
      u.testBit i = true ∨ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih => simp [ih, or_assoc]

private theorem top_at {w i : Nat} (hi : i < 2^w) : (top w).testBit i = true :=
  (Nat.testBit_two_pow_sub_one (2^w) i).trans (decide_eq_true hi)

private theorem all_at (xs : List Nat) (f : Nat → Nat) {i : Nat} (hi : i<2^21) :
    (allOf (top 21) xs f).testBit i = true ↔ ∀ x ∈ xs, (f x).testBit i = true := by
  simp only [allOf, all_at_aux, top_at hi, true_and]

private theorem any_at (xs : List Nat) (f : Nat → Nat) (i : Nat) :
    (anyOf xs f).testBit i = true ↔ ∃ x ∈ xs, (f x).testBit i = true := by
  simp only [anyOf, any_at_aux, Nat.zero_testBit, Bool.false_eq_true, false_or]
private theorem inside_small_fin : ∀ q : Fin 128, inside q < 2^21 := by decide +kernel

private theorem inside_small (q : Nat) : inside q < 2^21 := by
  by_cases h : q < 128
  · exact inside_small_fin ⟨q,h⟩
  · unfold inside
    rw [getElem?_neg]
    · decide
    · exact h

private theorem incl_bits {m g : Nat} (hm : m < 2^21) :
    (∀ j ∈ present m, g.testBit j = true) ↔ m &&& g = m := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hmj : m.testBit j = true
    · have hj : j < 21 := by
        by_contra! fail
        have : m < 2^j := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) fail)
        simp [Nat.testBit_lt_two_pow this] at hmj
      have := h j (by simp [present,hj,hmj])
      simp [hmj,this]
    · simp [hmj]
  · intro eqn j hj
    have hjm : m.testBit j = true := by simpa [present] using (List.mem_filter.mp hj).2
    have := congrArg (fun a : Nat => a.testBit j) eqn
    simpa [hjm] using this

private theorem disj_bits {m g : Nat} (hm : m < 2^21) :
    (¬ ∃ j ∈ present m, g.testBit j = true) ↔ m &&& g = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hmj : m.testBit j = true
    · have hj : j < 21 := by
        by_contra! fail
        have : m < 2^j := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) fail)
        simp [Nat.testBit_lt_two_pow this] at hmj
      have ng : ¬g.testBit j = true := fun hg => h ⟨j,by simp [present,hj,hmj],hg⟩
      simp [hmj,ng]
    · simp [hmj]
  · intro eqn ⟨j,hj,hg⟩
    have hjm : m.testBit j = true := (List.mem_filter.mp hj).2
    have := congrArg (fun a : Nat => a.testBit j) eqn
    simp [hjm,hg] at this

private theorem clique_at {g : Nat} (hg : g<2^21) (q : Nat) :
    (cliqueWord 21 0 q).testBit g = true ↔ inside q &&& g = inside q := by
  rw [cliqueWord, all_at _ _ hg, ← incl_bits (inside_small q)]
  apply forall_congr'; intro j
  apply forall_congr'; intro hj
  rw [col_at hg (List.mem_range.mp (List.mem_filter.mp hj).1)]

private theorem indep_at {g : Nat} (hg : g<2^21) (s : Nat) :
    (indepWord 21 0 s).testBit g = true ↔ Indep g s := by
  rw [indepWord, Nat.testBit_xor]
  simp only [top_at hg, Bool.true_xor,
    Bool.not_eq_true']
  rw [← Bool.not_eq_true, any_at, Indep, ← disj_bits (inside_small s)]
  apply not_congr; apply exists_congr; intro j
  constructor <;> rintro ⟨hj,H⟩ <;> refine ⟨hj,?_⟩
  · rwa [col_at hg (List.mem_range.mp (List.mem_filter.mp hj).1)] at H
  · rwa [col_at hg (List.mem_range.mp (List.mem_filter.mp hj).1)]

private theorem max_at {g : Nat} (hg : g<2^21) (q : Nat) (hpos : q≠0) :
    (maxWord 21 0 q).testBit g = true ↔ MaxClique g q := by
  simp only [maxWord, Nat.testBit_and, Bool.and_eq_true, clique_at hg, Nat.testBit_xor,
    top_at hg, Bool.true_xor,
    Bool.not_eq_true', ← Bool.not_eq_true, any_at, MaxClique]
  constructor
  · rintro ⟨hc,hn⟩
    refine ⟨hpos,hc,?_⟩
    intro v hv hcl
    exact hn ⟨v.val, by simp [hv], hcl⟩
  · rintro ⟨_,hc,hn⟩
    refine ⟨hc,?_⟩
    rintro ⟨v,hv,hcl⟩
    simp only [List.mem_filter,List.mem_range,Bool.not_eq_true'] at hv
    exact hn ⟨v,hv.1⟩ (by simpa using hv.2) hcl

private theorem stable_at {g : Nat} (hg : g<2^21) (s : Nat) :
    (stableWord 21 0 s).testBit g = true ↔ Stable g s := by
  simp only [stableWord, Nat.testBit_and, Bool.and_eq_true, indep_at hg, Nat.testBit_xor,
    top_at hg, Bool.true_xor,
    Bool.not_eq_true', ← Bool.not_eq_true, any_at, Stable]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h q hq hmax hdisj
    have h0 := hmax.1
    have hmem : q ∈ (List.range 127).map Nat.succ := by
      exact List.mem_map.mpr ⟨q-1,List.mem_range.mpr (by omega), by omega⟩
    exact h ⟨q, List.mem_filter.mpr ⟨hmem,by simp [hdisj]⟩, (max_at hg q h0).2 hmax⟩
  · rintro h ⟨q,hq,hmax⟩
    rcases List.mem_filter.mp hq with ⟨hmem,hd⟩
    rcases List.mem_map.mp hmem with ⟨k,hk,rfl⟩
    exact h _ (by have := List.mem_range.mp hk; omega) ((max_at hg _ (by omega)).1 hmax)
      (beq_iff_eq.mp hd)
private theorem mod_next_bit (x j : Nat) :
    x % 2^(j+1) = x % 2^j + (if x.testBit j then 2^j else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt (x / 2^j) (by decide : 0 < 2)
  by_cases b : x / 2^j % 2 = 1
  · simp [b]
  · simp [show x / 2^j % 2 = 0 by omega]

private theorem next_lt_bit (g h j : Nat) :
    ((g.testBit j && !h.testBit j) ||
     (!(g.testBit j ^^ h.testBit j) && decide (h % 2^j < g % 2^j))) =
        decide (h % 2^(j+1) < g % 2^(j+1)) := by
  rw [mod_next_bit, mod_next_bit]
  have hg := Nat.mod_lt g (by positivity : 0 < 2^j)
  have hh := Nat.mod_lt h (by positivity : 0 < 2^j)
  cases g.testBit j <;> cases h.testBit j <;> simp <;> omega

private theorem perm_index_bound :
    ∀ e ∈ permutationsE, ∀ k : Fin 21, e[k.val]?.getD 21 < 21 := by
  intro e he
  have h : permutationsE.all (fun el =>
      (List.range 21).all (fun k => decide (el[k]?.getD 21 < 21))) = true := by decide +kernel
  intro k
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h e he) k.val
    (List.mem_range.mpr k.isLt))

theorem no_drop (g h : Nat) (hg : g<2^21) (hh : h<2^21) (hle : g≤h)
    (e : List Nat) (he : e ∈ permutationsE)
    (bits : ∀ k : Fin 21, h.testBit k.val = g.testBit (e[k.val]?.getD 21)) :
    (dropWord 21 0 e).testBit g = false := by
  let step := fun (acc j : Nat) =>
    let x := col 21 0 j
    let y := col 21 0 (e[j]?.getD 21)
    (x &&& (top 21 ^^^ y)) ||| ((top 21 ^^^ (x ^^^ y)) &&& acc)
  have comp (j : Nat) (hj : j ≤ 21) :
      ((List.range j).foldl step 0).testBit g = decide (h % 2^j < g % 2^j) := by
    induction j with
    | zero => simp [Nat.mod_one]
    | succ j ih =>
      have hj' : j < 21 := by omega
      rw [List.range_succ, List.foldl_append]
      have bc : g.testBit (e[j]?.getD 21) = h.testBit j := (bits ⟨j,hj'⟩).symm
      have hb : e[j]?.getD 21 < 21 := perm_index_bound e he ⟨j,hj'⟩
      simp only [List.foldl_cons, List.foldl_nil, step, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_xor, col_at hg hj', col_at hg hb, bc, ih (by omega)]
      have ht : (top 21).testBit g = true := by
        simpa only [top, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using hg
      simpa only [ht, Bool.true_xor, Fin.val_mk] using next_lt_bit g h j
  change ((List.range 21).foldl step 0).testBit g = false
  simpa only [Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt hh, Nat.not_lt.mpr hle, decide_false]
    using comp 21 (by decide)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem sieve_all : coveredWord 21 0 = top 21 := by decide +kernel

theorem classified (g : Nat) (hg : g < 2^21)
    (hc : ∀ e ∈ permutationsE, ∃ h, g ≤ h ∧ h < 2^21 ∧
      ∀ k : Fin 21, h.testBit k.val = g.testBit (e[k.val]?.getD 21)) :
    (∃ s < 128, Stable g s) ∨ g ∈ exceptions := by
  have H : (coveredWord 21 0).testBit g = true := by
    rw [sieve_all]
    exact top_at hg
  simp only [coveredWord, Nat.testBit_or, Bool.or_eq_true] at H
  rcases H with (hD | hA) | hK
  · have dropped := (any_at_aux permutationsE (dropWord 21 0) 0 g).mp hD
    obtain ⟨e, he, hd⟩ := dropped.resolve_left (by simp)
    obtain ⟨h, hle, hh, bits⟩ := hc e he
    rw [no_drop g h hg hh hle e he bits] at hd
    contradiction
  · obtain ⟨s, hs, ha⟩ := (any_at (List.range 128) (stableWord 21 0) g).mp hA
    exact Or.inl ⟨s, List.mem_range.mp hs, (stable_at hg s).1 ha⟩
  · right
    change (anyOf (exceptions.filter fun x => x >>> 21 == 0)
      (fun x => 2 ^ (x % 2^21))).testBit g = true at hK
    obtain ⟨x, hx, xe⟩ := (any_at _ _ g).mp hK
    have hxmem := (List.mem_filter.mp hx).1
    have hquot := beq_iff_eq.mp (List.mem_filter.mp hx).2
    rw [Nat.shiftRight_eq_div_pow] at hquot
    have hlt : x < 2^21 := (Nat.div_eq_zero_iff.mp hquot).resolve_left (by decide)
    have xeq : x % 2^21 = g := of_decide_eq_true ((Nat.testBit_two_pow).symm.trans xe)
    have xg : x = g := (Nat.mod_eq_of_lt hlt).symm.trans xeq
    exact xg ▸ hxmem

end SevenMasks

/- ## Decision trees for the exceptional graphs -/

namespace SevenMasks

/-- Vertex masks of triples of distinct vertices. -/
def triples : List Nat := [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112]

def Extends (g r : Nat) : Prop :=
  ∃ s < 128, Indep r s ∧
    ∀ q < 128, MaxClique g q → s &&& q ≠ 0 ∨ inside q &&& r ≠ 0

private inductive RedTree where
  | pick (s : Nat)
  | triangle (q : Nat)
  | split (i : Nat) (blue red : RedTree)

private def testMax (g q : Nat) : Bool :=
  q != 0 && (inside q &&& g == inside q) &&
    (List.range 7).all (fun i => q.testBit i || (inside (q ||| 2^i) &&& g != inside (q ||| 2^i)))

private theorem testMax_of {g q : Nat} (h : MaxClique g q) : testMax g q = true := by
  simp only [testMax, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true]
  refine ⟨⟨h.1, h.2.1⟩, fun i hi => ?_⟩
  cases hb : q.testBit i with
  | false => exact Or.inr (h.2.2 ⟨i,hi⟩ hb)
  | true => exact Or.inl rfl

/-- The two masks store the edges that have already been found red and blue.
At a leaf the same vertex set works for every completion of those colors. -/
private def testTree (g : Nat) (qs : List Nat) : RedTree → Nat → Nat → Bool
  | .pick s, lo, blue =>
    decide (s < 128) && (inside s &&& g &&& blue == inside s &&& g) &&
      qs.all (fun q => (s &&& q != 0) || (inside q &&& lo != 0))
  | .triangle q, lo, _ => triples.contains q && (inside q &&& lo == inside q)
  | .split i off on, lo, blue =>
    testTree g qs off lo (blue ||| 2^i) && testTree g qs on (lo ||| 2^i) blue

private def verifies (g : Nat) (t : RedTree) : Bool :=
  testTree g ((List.range 128).filter (testMax g)) t 0 0

private theorem trim_blue {x g r blue : Nat} (h : x &&& g &&& blue = x &&& g)
    (hg : r &&& g = r) (hb : blue &&& r = 0) : x &&& r = 0 := by
  calc
    x &&& r = (x &&& g) &&& r := by rw [Nat.and_assoc, Nat.and_comm g r, hg]
    _ = (x &&& g &&& blue) &&& r := by rw [h]
    _ = 0 := by rw [Nat.and_assoc (x &&& g), hb, Nat.and_zero]

private theorem trim_red {x lo r : Nat} (hr : lo &&& r = lo) :
    x &&& lo &&& r = x &&& lo := by rw [Nat.and_assoc, hr]

private theorem tree_sound {g r : Nat} (hg : r &&& g = r)
    (ht : ∀ q ∈ triples, inside q &&& r ≠ inside q)
    {qs : List Nat} (hq : ∀ q < 128, MaxClique g q → q ∈ qs)
    (t : RedTree) (lo blue : Nat) (hl : lo &&& r = lo) (hb : blue &&& r = 0)
    (h : testTree g qs t lo blue = true) : Extends g r := by
  induction t generalizing lo blue with
  | pick s =>
    simp only [testTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne] at h
    refine ⟨s,h.1.1,trim_blue h.1.2 hg hb,?_⟩
    intro q hq' hm
    rcases h.2 q (hq q hq' hm) with hit | red
    · exact Or.inl hit
    · right
      intro hz
      apply red
      rw [← trim_red (x := inside q) hl, Nat.and_right_comm (inside q), hz, Nat.zero_and]
  | triangle q =>
    simp only [testTree, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    apply (ht q h.1 ?_).elim
    simpa only [h.2] using (trim_red (x := inside q) hl)
  | split i off on ih₀ ih₁ =>
    simp only [testTree, Bool.and_eq_true] at h
    obtain ⟨h₀,h₁⟩ := h
    cases hi : r.testBit i with
    | false =>
      apply ih₀ lo (blue ||| 2^i) hl _ h₀
      simp [Nat.and_or_distrib_right, hb, Nat.two_pow_and, hi]
    | true =>
      apply ih₁ (lo ||| 2^i) blue _ hb h₁
      simp [Nat.and_or_distrib_right, hl, Nat.two_pow_and, hi]

private theorem verifies_sound {g r : Nat} (hg : r &&& g = r)
    (ht : ∀ q ∈ triples, inside q &&& r ≠ inside q) {t : RedTree}
    (hv : verifies g t = true) : Extends g r := by
  apply tree_sound hg ht (qs := (List.range 128).filter (testMax g)) _ t 0 0 (by simp) (by simp) hv
  exact fun q hq hm => List.mem_filter.mpr ⟨List.mem_range.mpr hq,testMax_of hm⟩

end SevenMasks

namespace SevenMasks

/-- The 49 seven-vertex graph representatives without a stable transversal. -/
def exceptionalMasks : List Nat := [236, 1260, 3308, 3948, 7916, 34028, 35052, 35185, 36076, 36274, 36716, 36724, 39584, 39585, 39587, 39657, 40684, 101612, 101740, 102252, 104012, 104020, 104022, 104052, 104096, 104100, 104108, 104156, 104172, 104177, 104180, 106208, 106209, 106220, 106353, 106354, 112468, 112492, 112500, 128876, 128884, 237292, 241524, 255574, 255655, 255662, 257772, 257905, 515820]

private def redCertificates : List (Nat × RedTree) := [
  (236, (.split 2 (.pick 103) (.pick 120))),
  (1260, (.split 2 (.pick 71) (.pick 120))),
  (3308, (.split 2 (.pick 71) (.pick 120))),
  (3948, (.split 2 (.pick 71) (.pick 104))),
  (7916, (.split 2 (.pick 71) (.split 3 (.pick 75) (.split 6 (.pick 85) (.split 11 (.pick 106) (.split 12 (.pick 116) (.triangle 38))))))),
  (34028, (.split 2 (.pick 7) (.pick 120))),
  (35052, (.split 2 (.pick 7) (.pick 120))),
  (35185, (.split 0 (.pick 7) (.pick 120))),
  (36076, (.split 2 (.pick 7) (.pick 120))),
  (36274, (.split 1 (.pick 7) (.pick 120))),
  (36716, (.split 2 (.pick 7) (.pick 104))),
  (36724, (.split 2 (.pick 7) (.pick 112))),
  (39584, (.split 5 (.pick 15) (.pick 49))),
  (39585, (.split 12 (.pick 53) (.pick 74))),
  (39587, (.split 9 (.pick 57) (.pick 70))),
  (39657, (.split 0 (.pick 7) (.pick 104))),
  (40684, (.split 2 (.pick 7) (.split 3 (.pick 11) (.split 6 (.pick 21) (.split 11 (.pick 106) (.split 12 (.pick 116) (.triangle 38))))))),
  (101612, (.split 2 (.pick 7) (.pick 120))),
  (101740, (.split 2 (.pick 7) (.pick 120))),
  (102252, (.split 2 (.pick 7) (.pick 104))),
  (104012, (.split 2 (.pick 7) (.pick 104))),
  (104020, (.split 15 (.pick 77) (.pick 50))),
  (104022, (.split 4 (.pick 11) (.pick 84))),
  (104052, (.split 16 (.pick 114) (.split 5 (.pick 13) (.pick 112)))),
  (104096, (.split 5 (.pick 15) (.pick 112))),
  (104100, (.split 10 (.pick 43) (.pick 84))),
  (104108, (.split 15 (.pick 85) (.pick 42))),
  (104156, (.split 2 (.pick 7) (.pick 104))),
  (104172, (.split 2 (.pick 7) (.split 16 (.pick 106) (.split 6 (.pick 21) (.split 12 (.pick 116) (.split 3 (.pick 11) (.split 9 (.pick 120) (.triangle 25)))))))),
  (104177, (.split 0 (.pick 7) (.pick 40))),
  (104180, (.split 2 (.pick 7) (.pick 112))),
  (106208, (.split 5 (.pick 15) (.pick 112))),
  (106209, (.split 5 (.pick 13) (.pick 112))),
  (106220, (.split 2 (.pick 7) (.split 3 (.pick 11) (.split 12 (.pick 116) (.split 9 (.pick 120) (.split 5 (.split 10 (.split 7 (.split 15 (.split 6 (.pick 85) (.triangle 25)) (.split 11 (.pick 42) (.triangle 38))) (.pick 104)) (.pick 84)) (.pick 3))))))),
  (106353, (.split 0 (.pick 7) (.split 5 (.pick 13) (.split 8 (.pick 22) (.split 10 (.pick 41) (.split 11 (.pick 50) (.triangle 35))))))),
  (106354, (.split 1 (.pick 7) (.pick 104))),
  (112468, (.split 15 (.pick 77) (.pick 50))),
  (112492, (.split 2 (.pick 7) (.pick 72))),
  (112500, (.split 2 (.pick 7) (.pick 112))),
  (128876, (.split 2 (.pick 7) (.pick 72))),
  (128884, (.split 2 (.pick 7) (.pick 80))),
  (237292, (.split 2 (.pick 7) (.split 3 (.pick 11) (.split 6 (.pick 21) (.split 9 (.pick 120) (.triangle 25)))))),
  (241524, (.split 2 (.pick 7) (.pick 9))),
  (255574, (.split 4 (.pick 11) (.pick 20))),
  (255655, (.split 0 (.pick 11) (.split 1 (.pick 21) (.split 9 (.pick 25) (.split 2 (.pick 38) (.triangle 7)))))),
  (255662, (.split 3 (.pick 11) (.pick 20))),
  (257772, (.split 2 (.pick 7) (.split 3 (.pick 11) (.split 6 (.pick 21) (.split 10 (.pick 37) (.split 16 (.pick 74) (.split 17 (.pick 84) (.triangle 70)))))))),
  (257905, (.split 5 (.pick 13) (.pick 96))),
  (515820, (.split 2 (.pick 7) (.pick 40)))]

private theorem all_verified :
    redCertificates.all (fun pair => verifies pair.1 pair.2) = true := by decide +kernel

/-- Local extension for the exceptional graph representatives. -/
theorem exceptional_extends {g r : Nat} (he : g ∈ exceptionalMasks) (hg : r &&& g = r)
    (ht : ∀ q ∈ triples, inside q &&& r ≠ inside q) : Extends g r := by
  have hk : redCertificates.map Prod.fst = exceptionalMasks := by decide
  rw [← hk] at he
  obtain ⟨pair,hpair,hg'⟩ := List.mem_map.mp he
  cases pair with
  | mk g' t =>
    change g' = g at hg'
    subst g'
    exact verifies_sound hg ht (List.all_eq_true.mp all_verified (g,t) hpair)

end SevenMasks

/- ## Vertex masks and finite sets -/

namespace SevenMasks

open Finset

def vset (s : ℕ) : Finset (Fin 7) :=
  univ.filter (fun i => s.testBit i.val)

@[simp] theorem mem_vset (s : ℕ) (i : Fin 7) :
    i ∈ vset s ↔ s.testBit i.val = true := by
  simp [vset]

theorem vset_or_single (s : ℕ) (v : Fin 7) :
    vset (s ||| 2 ^ v.val) = insert v (vset s) := by
  ext i
  by_cases h : i = v
  · subst i
    simp [Nat.testBit_or]
  · have hv : v.val ≠ i.val := fun e => h (Fin.ext e.symm)
    simp [Nat.testBit_or, h, hv]

theorem exists_vset (q : Finset (Fin 7)) : ∃ s < 128, q = vset s := by
  induction q using Finset.induction_on with
  | empty => exact ⟨0, by decide, by simp [vset]⟩
  | insert v q _ ih =>
      obtain ⟨s, hs, rfl⟩ := ih
      exact ⟨s ||| 2 ^ v.val, show s ||| 2 ^ v.val < 2 ^ 7 from
        Nat.or_lt_two_pow hs (Nat.pow_lt_pow_right (by decide : 1 < 2) v.isLt),
        (vset_or_single s v).symm⟩

theorem vset_inter_nonempty_iff (s t : ℕ) (hs : s < 128) (_ht : t < 128) :
    (vset s ∩ vset t).Nonempty ↔ s &&& t ≠ 0 := by
  constructor
  · rintro ⟨i, hi⟩ h
    obtain ⟨hsi, hti⟩ := Finset.mem_inter.mp hi
    have hbit := congrArg (fun n : ℕ => n.testBit i.val) h
    simp [Nat.testBit_and, (mem_vset _ _).mp hsi, (mem_vset _ _).mp hti] at hbit
  · intro h
    by_contra he
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 7
    · by_cases hb : s.testBit i = true
      · have ht : t.testBit i ≠ true := fun hti =>
          he ⟨⟨i, hi⟩, Finset.mem_inter.mpr ⟨(mem_vset _ _).mpr hb, (mem_vset _ _).mpr hti⟩⟩
        simp [Nat.testBit_and, hb, Bool.eq_false_iff.mpr ht]
      · simp [Nat.testBit_and, Bool.eq_false_iff.mpr hb]
    · have hsi : s < 2 ^ i :=
        hs.trans_le (show 2 ^ 7 ≤ 2 ^ i from Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_and, Nat.testBit_lt_two_pow hsi]

theorem maximal_clique_iff_insert (G : SimpleGraph (Fin 7)) (q : Finset (Fin 7)) :
    Maximal (fun t : Finset (Fin 7) => G.IsClique (t : Set (Fin 7))) q ↔
      G.IsClique (q : Set (Fin 7)) ∧
        ∀ v ∉ q, ¬ G.IsClique ((insert v q : Finset (Fin 7)) : Set (Fin 7)) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro v hv hcl
    exact hv (h.2 hcl (Finset.subset_insert _ _) (Finset.mem_insert_self ..))
  · rintro ⟨hq, hno⟩
    refine ⟨hq, ?_⟩
    intro t hcl hqt v hvt
    by_contra hv
    exact hno v hv (hcl.subset (Finset.insert_subset hvt hqt))

end SevenMasks

/- ## Encoding the edges of a simple graph -/

namespace SevenGraphs
open SimpleGraph

private def pack : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => Nat.bit (f 0) (pack n (fun k => f (k+1)))

private theorem pack_test (n i : ℕ) (f : ℕ → Bool) :
    (pack n f).testBit i = (decide (i < n) && f i) := by
  induction n generalizing i f with
  | zero => simp [pack]
  | succ n ih =>
    cases i with
    | zero => simp [pack]
    | succ j => simpa [pack, Nat.testBit_bit_succ] using ih j (fun k => f (k+1))

private theorem pack_bound (n : ℕ) (f : ℕ → Bool) : pack n f < 2 ^ n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (fun k => f (k+1))
    rw [pack, pow_succ]
    cases f 0 <;> simp only [Nat.bit_false, Nat.bit_true] <;> omega

def edgeNo (i j : Fin 7) : ℕ := j.val * (j.val - 1) / 2 + i.val

def lo : Fin 21 → Fin 7 := ![0,0,1,0,1,2,0,1,2,3,0,1,2,3,4,0,1,2,3,4,5]
def hi : Fin 21 → Fin 7 := ![1,2,2,3,3,3,4,4,4,4,5,5,5,5,5,6,6,6,6,6,6]

private theorem pair_ok : ∀ k : Fin 21,
    lo k < hi k ∧ edgeNo (lo k) (hi k) = k.val := by decide
private theorem edge_ok : ∀ i j : Fin 7, i < j →
    ∃ k : Fin 21, edgeNo i j = k.val ∧ lo k = i ∧ hi k = j := by decide

noncomputable def graphMask (G : SimpleGraph (Fin 7)) : ℕ := by
  classical
  exact pack 21 fun k => if h : k < 21 then decide (G.Adj (lo ⟨k,h⟩) (hi ⟨k,h⟩)) else false

theorem maskBound (G : SimpleGraph (Fin 7)) : graphMask G < 2^21 := pack_bound _ _

theorem adjBit (G : SimpleGraph (Fin 7)) (i j : Fin 7) (hij : i < j) :
    (graphMask G).testBit (edgeNo i j) = true ↔ G.Adj i j := by
  obtain ⟨k,h,hi',hj'⟩ := edge_ok i j hij
  simp [graphMask, pack_test, h, k.isLt, hi', hj']

theorem subMask {R G : SimpleGraph (Fin 7)} (hRG : R ≤ G) :
    graphMask R &&& graphMask G = graphMask R := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 21
  · let e : Fin 21 := ⟨k,hk⟩
    have he := pair_ok e
    by_cases h : (graphMask R).testBit k = true
    · have hr := (adjBit R (lo e) (hi e) he.1).mp (he.2.symm ▸ h)
      have hg := (adjBit G (lo e) (hi e) he.1).mpr (hRG hr)
      rw [he.2] at hg
      change (graphMask G).testBit k = true at hg
      simp [h,hg]
    · simp_all
  · simp [graphMask, pack_test, hk]

end SevenGraphs

/- ## Cliques and independent sets in the graph encoding -/

namespace SevenGraphs
open SevenMasks SimpleGraph Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem inside_table : ∀ q : Fin 128, inside q.val < 2^21 ∧
    ∀ k : Fin 21, (inside q.val).testBit k.val =
      (q.val.testBit (lo k).val && q.val.testBit (hi k).val) := by decide

private theorem and_all (m n : ℕ) :
    m &&& n = m ↔ ∀ k, m.testBit k = true → n.testBit k = true := by
  constructor
  · intro h k hm
    simpa [Nat.testBit_and, hm] using congrArg (fun a : ℕ => a.testBit k) h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    cases hm : m.testBit k <;> simp_all [Nat.testBit_and]

private theorem and_none (m n : ℕ) :
    m &&& n = 0 ↔ ∀ k, m.testBit k = true → n.testBit k = false := by
  constructor
  · intro h k hm
    simpa [Nat.testBit_and, hm] using congrArg (fun a : ℕ => a.testBit k) h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    cases hm : m.testBit k <;> simp_all [Nat.testBit_and]

private theorem bitPair {q k : ℕ} (hq : q < 128) (h : (inside q).testBit k = true) :
    ∃ i j : Fin 7, i < j ∧ i ∈ vset q ∧ j ∈ vset q ∧ edgeNo i j = k := by
  have ht := inside_table ⟨q,hq⟩
  have hk : k < 21 := by
    by_contra! hn
    have hb : inside q < 2^k := ht.1.trans_le (Nat.pow_le_pow_right (by decide) hn)
    exact Bool.noConfusion (h.symm.trans (Nat.testBit_lt_two_pow hb))
  let e : Fin 21 := ⟨k,hk⟩
  have hh := ht.2 e
  have hm := Bool.and_eq_true_iff.mp (hh.symm.trans h)
  exact ⟨lo e, hi e, (pair_ok e).1, (mem_vset ..).mpr hm.1,
      (mem_vset ..).mpr hm.2, (pair_ok e).2⟩

private theorem pairBit {q : ℕ} (hq : q < 128) {i j : Fin 7}
    (hij : i < j) (hi' : i ∈ vset q) (hj' : j ∈ vset q) :
    (inside q).testBit (edgeNo i j) = true := by
  obtain ⟨e,he,hl,hh⟩ := edge_ok i j hij
  simpa [he, hl, hh, (mem_vset ..).mp hi', (mem_vset ..).mp hj'] using (inside_table ⟨q,hq⟩).2 e

theorem clique_mask (G : SimpleGraph (Fin 7)) {q : ℕ} (hq : q < 128) :
    inside q &&& graphMask G = inside q ↔ G.IsClique (vset q : Set (Fin 7)) := by
  rw [and_all]
  constructor
  · intro h i hi' j hj' hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact (adjBit G i j hlt).mp (h _ (pairBit hq hlt hi' hj'))
    · exact ((adjBit G j i hgt).mp (h _ (pairBit hq hgt hj' hi'))).symm
  · intro h k hk
    obtain ⟨i,j,hij,hi',hj',rfl⟩ := bitPair hq hk
    exact (adjBit G i j hij).mpr (h hi' hj' hij.ne)

theorem indep_mask (R : SimpleGraph (Fin 7)) {q : ℕ} (hq : q < 128) :
    Indep (graphMask R) q ↔ R.IsIndepSet (vset q : Set (Fin 7)) := by
  unfold Indep
  rw [and_none]
  constructor
  · intro h i hi' j hj' hn hadj
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact Bool.noConfusion (((adjBit R i j hlt).mpr hadj).symm.trans
          (h _ (pairBit hq hlt hi' hj')))
    · exact Bool.noConfusion (((adjBit R j i hgt).mpr hadj.symm).symm.trans
          (h _ (pairBit hq hgt hj' hi')))
  · intro h k hk
    obtain ⟨i,j,hij,hi',hj',rfl⟩ := bitPair hq hk
    exact Bool.eq_false_iff.mpr (fun hb => h hi' hj' hij.ne ((adjBit R i j hij).mp hb))

end SevenGraphs

/- ## Interpreting a transversal certificate -/

namespace SevenGraphs
open SevenMasks SimpleGraph Finset

private theorem triple_valid : ∀ q ∈ triples, q < 128 ∧ (vset q).card = 3 := by decide

theorem noTriangle (R : SimpleGraph (Fin 7)) (ht : R.CliqueFree 3) :
    ∀ q ∈ triples, inside q &&& graphMask R ≠ inside q := by
  intro q hq h
  obtain ⟨hb,hc⟩ := triple_valid q hq
  exact ht _ ⟨(clique_mask R hb).mp h, hc⟩

theorem realize (G R : SimpleGraph (Fin 7)) (h : Extends (graphMask G) (graphMask R)) :
    ∃ A : Finset (Fin 7), R.IsIndepSet (A : Set (Fin 7)) ∧
      ∀ q : Finset (Fin 7), q.Nonempty →
        Maximal (fun t : Finset (Fin 7) => G.IsClique (t : Set (Fin 7))) q →
        (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y := by
  classical
  obtain ⟨s,hs,hI,hcover⟩ := h
  refine ⟨vset s, (indep_mask R hs).mp hI, ?_⟩
  intro t ht hmax
  obtain ⟨q,hq,rfl⟩ := exists_vset t
  have hM := (maximal_clique_iff_insert G _).mp hmax
  have hq0 : q ≠ 0 := by rintro rfl; simp [vset] at ht
  have hmc : MaxClique (graphMask G) q := by
    refine ⟨hq0,(clique_mask G hq).mpr hM.1,?_⟩
    intro v hv hbad
    have bound : q ||| 2^v.val < 2^7 :=
      Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by decide : 1 < 2) v.isLt)
    have hx := (clique_mask G bound).mp hbad
    rw [vset_or_single] at hx
    exact hM.2 v (by simp [hv]) hx
  rcases hcover q hq hmc with hit | red
  · obtain ⟨v,hv⟩ := (vset_inter_nonempty_iff s q hs hq).mpr hit
    exact Or.inl ⟨v,(mem_inter.mp hv).2,(mem_inter.mp hv).1⟩
  · right
    by_contra! hn
    apply red
    apply (indep_mask R hq).mpr
    intro i hi j hj _
    exact hn i hi j hj
end SevenGraphs

/- ## Vertex permutations and the canonical graph encoding -/

namespace SevenGraphs
open SevenMasks SimpleGraph

private def edgeRow (m : Fin 36) := permutationsE[m.val]?.getD []
private def inverseVertex (m : Fin 36) (i : Fin 7) : Fin 7 :=
  let p := permutations[m.val]?.getD []
  ⟨p.idxOf i.val % 7, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
private theorem perm_data :
    permutationsE = (List.finRange 36).map edgeRow ∧
    (∀ (m : Fin 36) (i j : Fin 7), inverseVertex m i = inverseVertex m j → i = j) ∧
    (∀ (m : Fin 36) (k : Fin 21),
       ((edgeRow m)[k.val]?.getD 21) =
         edgeNo (min (inverseVertex m (lo k)) (inverseVertex m (hi k)))
                (max (inverseVertex m (lo k)) (inverseVertex m (hi k)))) := by decide

private theorem unsortedBit (G : SimpleGraph (Fin 7)) (i j : Fin 7) (hne : i ≠ j) :
    (graphMask G).testBit (edgeNo (min i j) (max i j)) = true ↔ G.Adj i j := by
  rcases lt_or_gt_of_ne hne with h | h
  · simpa [min_eq_left h.le, max_eq_right h.le] using adjBit G i j h
  · simpa [min_eq_right h.le, max_eq_left h.le, G.adj_comm] using adjBit G j i h

theorem perm_not_smaller (G : SimpleGraph (Fin 7))
    (hmin : ∀ σ : Equiv.Perm (Fin 7), graphMask G ≤ graphMask (G.comap σ))
    (e : List ℕ) (he : e ∈ permutationsE) :
    ∃ h : ℕ, graphMask G ≤ h ∧ h < 2^21 ∧ ∀ k : Fin 21,
        h.testBit k.val = (graphMask G).testBit (e[k.val]?.getD 21) := by
  rw [perm_data.1] at he
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp he
  have inj : Function.Injective (inverseVertex m) := fun _ _ h => perm_data.2.1 m _ _ h
  let σ := Equiv.ofBijective (inverseVertex m) ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  refine ⟨graphMask (G.comap σ),hmin σ,maskBound _,?_⟩
  intro k
  have hlt := (pair_ok k).1
  have a := adjBit (G.comap σ) (lo k) (hi k) hlt
  rw [(pair_ok k).2] at a
  have b := unsortedBit G (inverseVertex m (lo k)) (inverseVertex m (hi k)) (inj.ne hlt.ne)
  rw [perm_data.2.2 m k]
  apply Bool.eq_iff_iff.mpr
  exact a.trans b.symm
end SevenGraphs

/- ## Reduction to a minimum representative under relabelling -/

namespace SevenCanonical

open SimpleGraph Finset

def colorable (G R : SimpleGraph (Fin 7)) : Prop :=
  ∃ A : Finset (Fin 7), R.IsIndepSet (A : Set (Fin 7)) ∧
    ∀ q : Finset (Fin 7), q.Nonempty →
      Maximal (fun t : Finset (Fin 7) => G.IsClique (t : Set (Fin 7))) q →
      (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y

private theorem of_comap (G R : SimpleGraph (Fin 7)) (σ : Equiv.Perm (Fin 7))
    (h : colorable (G.comap σ) (R.comap σ)) : colorable G R := by
  obtain ⟨B, hind, hit⟩ := h
  refine ⟨B.map σ.toEmbedding, ?_, ?_⟩
  · rw [SimpleGraph.isIndepSet_iff] at hind ⊢
    intro x hx y hy hn hadj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact hind hi hj (ne_of_apply_ne σ hn) hadj
  · intro q hq hmax
    let p := q.map σ.symm.toEmbedding
    have memP {i : Fin 7} : i ∈ p ↔ σ i ∈ q := Finset.mem_map_equiv
    have maxP : Maximal (fun t : Finset (Fin 7) =>
        (G.comap σ).IsClique (t : Set (Fin 7))) p := by
      constructor
      · intro i hi j hj hne
        exact hmax.1 (memP.mp hi) (memP.mp hj) (σ.injective.ne hne)
      · intro t hcl hpt i hit'
        have projected : G.IsClique ((t.map σ.toEmbedding : Finset (Fin 7)) : Set (Fin 7)) := by
          intro x hx y hy hne
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
          exact hcl ha hb (ne_of_apply_ne σ hne)
        have covers : q ⊆ t.map σ.toEmbedding := by
          intro x hx
          apply Finset.mem_map_equiv.mpr
          apply hpt
          exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
        exact memP.mpr (hmax.2 projected covers (Finset.mem_map.mpr ⟨i, hit', rfl⟩))
    rcases hit p hq.map maxP with ⟨i, hi, hb⟩ | ⟨i, hi, j, hj, hij⟩
    · exact Or.inl ⟨σ i, memP.mp hi, Finset.mem_map.mpr ⟨i, hb, rfl⟩⟩
    · exact Or.inr ⟨σ i, memP.mp hi, σ j, memP.mp hj, hij⟩

theorem of_minimal (encode : SimpleGraph (Fin 7) → ℕ)
    (finiteCase : ∀ G R : SimpleGraph (Fin 7),
      (∀ σ : Equiv.Perm (Fin 7), encode G ≤ encode (G.comap σ)) →
      R ≤ G → R.CliqueFree 3 → colorable G R) :
    ∀ G R : SimpleGraph (Fin 7), R ≤ G → R.CliqueFree 3 → colorable G R := by
  classical
  intro G R hRG htri
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun π : Equiv.Perm (Fin 7) => encode (G.comap π)) Finset.univ_nonempty
  apply of_comap G R σ
  apply finiteCase
  · intro τ
    exact hmin (τ.trans σ) (Finset.mem_univ _)
  · exact fun _ _ h => hRG h
  · exact htri.comap (SimpleGraph.Iso.comap σ R).isContained

end SevenCanonical

/- ## Restoring the original link and its isolated vertices -/

open SimpleGraph Finset

private theorem imageClique {U V : Type*} [DecidableEq V] (G : SimpleGraph V) (f : U → V)
    {s : Finset U} (hs : (G.comap f).IsClique (s : Set U)) :
    G.IsClique (s.image f : Set V) := by
  rintro _ hx _ hy hne
  obtain ⟨x, hsx, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y, hsy, rfl⟩ := Finset.mem_image.mp hy
  exact hs hsx hsy (ne_of_apply_ne f hne)

private theorem transferSeven (finiteCase :
    ∀ (G R : SimpleGraph (Fin 7)), R ≤ G → R.CliqueFree 3 →
      ∃ A : Finset (Fin 7), R.IsIndepSet (A : Set (Fin 7)) ∧
        ∀ q : Finset (Fin 7), q.Nonempty →
          Maximal (fun t : Finset (Fin 7) => G.IsClique (t : Set (Fin 7))) q →
          (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y) : LocalFacts151.H1 := by
  classical
  intro n G R N hRG htri hbound
  let S := N.filter fun x => ∃ y ∈ N, G.Adj x y
  have subN : S ⊆ N := Finset.filter_subset _ _
  have active {x y} (hx : x ∈ N) (hy : y ∈ N) (h : R.Adj x y) : x ∈ S :=
    Finset.mem_filter.mpr ⟨hx, y, hy, hRG h⟩
  by_cases hS : S.Nonempty
  · obtain ⟨s, hs⟩ := hS
    let : Nonempty (↥S) := ⟨⟨s, hs⟩⟩
    let e : S ↪ Fin 7 := (Fintype.equivFin S).toEmbedding.trans
      (Fin.castLEEmb (by rw [Fintype.card_coe]; exact hbound))
    let f (i : Fin 7) : Fin n := (Function.invFun e i).val
    let g (z : Fin n) : Fin 7 := if hz : z ∈ S then e ⟨z, hz⟩ else 0
    have inverse {z} (hz : z ∈ S) : f (g z) = z := by
      simp only [g, dif_pos hz, f]
      exact congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨z, hz⟩)
    have lands (i) : f i ∈ N := subN (Function.invFun e i).property
    have noTri : (R.comap f).CliqueFree 3 := by
      intro c hc
      have inj : Set.InjOn f (c : Set (Fin 7)) := by
        intro x hx y hy he
        by_contra hn
        have bad : R.Adj (f x) (f y) := hc.isClique hx hy hn
        exact bad.ne he
      exact htri (c.image f) ⟨imageClique R f hc.isClique,
        (Finset.card_image_of_injOn inj).trans hc.card_eq⟩
    obtain ⟨B, hind, hit⟩ := finiteCase (G.comap f) (R.comap f) (fun _ _ h => hRG h) noTri
    let A := B.image f ∪ (N \ S)
    have inN : A ⊆ N := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact lands i
      · exact (Finset.mem_sdiff.mp h).1
    refine ⟨A, inN, ?_, ?_⟩
    · rw [SimpleGraph.isIndepSet_iff] at hind ⊢
      intro x hx y hy hne hadj
      have lift_mem {v} (hv : v ∈ A) (ht : v ∈ S) : v ∈ B.image f :=
        (Finset.mem_union.mp hv).resolve_right (fun h => (Finset.mem_sdiff.mp h).2 ht)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (lift_mem hx (active (inN hx) (inN hy) hadj))
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (lift_mem hy (active (inN hy) (inN hx) hadj.symm))
      exact hind hi hj (ne_of_apply_ne f hne) hadj
    · intro q hq hmax
      by_cases hqs : q ⊆ S
      · have start : (G.comap f).IsClique ((q.image g : Finset (Fin 7)) : Set (Fin 7)) := by
          intro i hi j hj hne
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
          change G.Adj (f (g u)) (f (g v))
          rw [inverse (hqs hu), inverse (hqs hv)]
          exact hmax.1.2 hu hv (ne_of_apply_ne g hne)
        obtain ⟨Q, extended, maximal⟩ := Finite.exists_le_maximal
          (p := fun t : Finset (Fin 7) => (G.comap f).IsClique (t : Set (Fin 7))) start
        have qsub : q ⊆ Q.image f := by
          intro z hz
          exact Finset.mem_image.mpr ⟨g z, extended (Finset.mem_image_of_mem g hz), inverse (hqs hz)⟩
        have Qin : Q.image f ⊆ N := by
          intro z hz
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
          exact lands i
        have back : Q.image f ⊆ q := hmax.2 ⟨Qin, imageClique G f maximal.1⟩ qsub
        have proj {i} (hi : i ∈ Q) : f i ∈ q := back (Finset.mem_image_of_mem f hi)
        rcases hit Q ((hq.image g).mono extended) maximal with ⟨i, hi, hiB⟩ | ⟨i, hi, j, hj, hij⟩
        · exact Or.inl ⟨f i, proj hi, Finset.mem_union_left _ (Finset.mem_image_of_mem f hiB)⟩
        · exact Or.inr ⟨f i, proj hi, f j, proj hj, hij⟩
      · obtain ⟨z, hz, hnot⟩ := Finset.not_subset.mp hqs
        exact Or.inl ⟨z, hz, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmax.1.1 hz, hnot⟩)⟩
  · refine ⟨N, Subset.rfl, ?_, ?_⟩
    · rw [SimpleGraph.isIndepSet_iff]
      intro x hx y hy _ hxy
      exact hS ⟨x, active hx hy hxy⟩
    · intro q hq hmax
      obtain ⟨x, hx⟩ := hq
      exact Or.inl ⟨x, hx, hmax.1.1 hx⟩

theorem knownSeven151 : LocalFacts151.H1 := by
  apply transferSeven (SevenCanonical.of_minimal SevenGraphs.graphMask ?_)
  intro G R hmin hRG htri
  apply SevenGraphs.realize
  have hsub := SevenGraphs.subMask hRG
  rcases SevenMasks.classified _ (SevenGraphs.maskBound G)
      (SevenGraphs.perm_not_smaller G hmin) with ⟨s,hs,hstable⟩ | he
  · refine ⟨s,hs,?_,fun q hq hm => Or.inl (hstable.2 q hq hm)⟩
    apply (SevenGraphs.indep_mask R hs).mpr
    have hG := (SevenGraphs.indep_mask G hs).mp hstable.1
    intro x hx y hy hne hr
    exact hG hx hy hne (hRG hr)
  · exact SevenMasks.exceptional_extends he hsub (SevenGraphs.noTriangle R htri)


/-
A minimal obstruction to a triangle-free hitting graph

Retain the original family of maximal cliques, testing just those that
are still cliques in the graph under consideration. A successful graph
after deleting the negative edges of a balanced signing can be enlarged
by all its positive edges. Every remaining triangle avoids the positive
edges, and every lost maximal clique contains a positive edge.

The elementary triangle helpers are adapted from the parent reduction
Erdos151.erdos_151.R3.H2.R1.H2.R1 by @ThatServerGuy.
-/

namespace SignedCore151

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G J : SimpleGraph (Fin n)} {P N : Finset (Sym2 (Fin n))}

lemma two {t : Finset (Fin n)} (ht : 2 ≤ t.card) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y := one_lt_card.mp ht

lemma on_pair {t : Finset (Fin n)} {x y : Fin n} :
    (s(x,y) ∈ t.sym2 ∧ ¬(s(x,y)).IsDiag) ↔ x ∈ t ∧ y ∈ t ∧ x ≠ y := by
  simp only [mk_mem_sym2_iff, Sym2.mk_isDiag_iff, and_assoc, ne_eq]

lemma hit_pair {t : Finset (Fin n)} (h : (∃ e ∈ P, (e ∈ t.sym2 ∧ ¬(e).IsDiag))) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ s(x,y) ∈ P := by
  obtain ⟨e,he,hon⟩ := h
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hx,hy,hne⟩ := on_pair.mp hon
    exact ⟨x,hx,y,hy,hne,he⟩

lemma active_adj {x y : Fin n} (h : (∃ q ∈ G.cliqueFinset 3, (s(x,y) ∈ q.sym2 ∧ ¬(s(x,y)).IsDiag))) : G.Adj x y := by
  obtain ⟨t,ht,hon⟩ := h
  obtain ⟨hx,hy,hne⟩ := on_pair.mp hon
  exact ((G.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)).1) hx hy hne

lemma subtriangle {t : Finset (Fin n)} {x y : Fin n}
    (hc : G.IsClique (t : Set (Fin n))) (hc3 : 3 ≤ t.card)
    (hs : ({x,y} : Finset (Fin n)) ⊆ t) (hne : x ≠ y) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ (s(x,y) ∈ q.sym2 ∧ ¬(s(x,y)).IsDiag) := by
  obtain ⟨q,hp,hq,h3⟩ :=
    exists_subsuperset_card_eq hs (show ({x,y} : Finset (Fin n)).card ≤ 3 by
      rw [card_pair hne]; decide) hc3
  refine ⟨q, mem_cliqueFinset_iff.mpr (G.isNClique_iff.mpr ⟨?_,h3⟩), hq,
    on_pair.mpr ⟨hp (by simp),hp (by simp),hne⟩⟩
  exact fun _ hx _ hy hne' => hc (hq hx) (hq hy) hne'

lemma untouched {t : Finset (Fin n)}
    (h : (G.deleteEdges N).IsClique (t : Set (Fin n))) : ¬ (∃ e ∈ N, (e ∈ t.sym2 ∧ ¬(e).IsDiag)) := by
  intro hh
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := hit_pair hh
  exact (deleteEdges_adj.mp (h hx hy hne)).2 hxy

lemma negative_triangle {t : Finset (Fin n)} (ht : G.IsBigMaximalClique t)
    (hn : ∀ e ∈ N, (∃ q ∈ G.cliqueFinset 3, (e ∈ q.sym2 ∧ ¬(e).IsDiag))) (hit : (∃ e ∈ N, (e ∈ t.sym2 ∧ ¬(e).IsDiag))) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ (∃ e ∈ N, (e ∈ q.sym2 ∧ ¬(e).IsDiag)) := by
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := hit_pair hit
  have hs : ({x,y} : Finset (Fin n)) ⊆ t :=
    insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
  have h3 : 3 ≤ t.card := by
    by_contra ho
    have eq := eq_of_subset_of_card_le hs (by rw [card_pair hne]; omega)
    obtain ⟨u,hu,hon⟩ := hn _ hxy
    obtain ⟨hx',hy',_⟩ := on_pair.mp hon
    obtain ⟨huc,h3⟩ := G.isNClique_iff.mp (mem_cliqueFinset_iff.mp hu)
    have hu' : t ⊆ u := eq ▸ insert_subset_iff.mpr ⟨hx', singleton_subset_iff.mpr hy'⟩
    have := card_le_card (ht.1.2 huc hu')
    omega
  obtain ⟨q,hq,hqt,hon⟩ := subtriangle ht.1.1 h3 hs hne
  exact ⟨q,hq,hqt,_,hxy,hon⟩

lemma sign_lift (sub : J ≤ G) (hd : Disjoint P N)
    (hp : ∀ e ∈ P, ∃ t ∈ J.cliqueFinset 3, e ∈ t.sym2 ∧ ¬e.IsDiag)
    (hn : ∀ e ∈ N, ∃ t ∈ J.cliqueFinset 3, e ∈ t.sym2 ∧ ¬e.IsDiag)
    (bal : ∀ t ∈ J.cliqueFinset 3, (∃ e ∈ P, e ∈ t.sym2 ∧ ¬e.IsDiag) ↔
      (∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag))
    (F : SimpleGraph (Fin n)) (le : F ≤ J.deleteEdges N) (free : F.CliqueFree 3)
    (hit : ∀ t, G.IsBigMaximalClique t →
      (J.deleteEdges N).IsClique (t : Set (Fin n)) → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) :
    ∃ R : SimpleGraph (Fin n), R ≤ J ∧ R.CliqueFree 3 ∧ ∀ t, G.IsBigMaximalClique t →
      J.IsClique (t : Set (Fin n)) → ∃ x ∈ t, ∃ y ∈ t, R.Adj x y := by
  let R : SimpleGraph (Fin n) := {
    Adj x y := F.Adj x y ∨ s(x,y) ∈ P
    symm := by
      constructor
      intro x y h
      rw [Sym2.eq_swap]
      exact h.imp Adj.symm id
    loopless := by
      constructor
      intro x h
      exact h.elim (fun e => e.ne rfl) (fun e => (active_adj (hp _ e)).ne rfl)
  }
  have rl : R ≤ J.deleteEdges N := by
    intro x y h
    exact h.elim (fun a => le a) fun e =>
      deleteEdges_adj.mpr ⟨active_adj (hp _ e),disjoint_left.mp hd e⟩
  have rj : R ≤ J := rl.trans (deleteEdges_le _)
  refine ⟨R,rj,?_,?_⟩
  · intro t ht
    have jt : t ∈ J.cliqueFinset 3 := mem_cliqueFinset_iff.mpr (IsNClique.mono rj ht)
    have nt := untouched (N := N) (IsClique.mono rl (R.isNClique_iff.mp ht).1)
    refine free t (F.isNClique_iff.mpr ⟨?_,(R.isNClique_iff.mp ht).2⟩)
    intro x hx y hy ne
    exact ((R.isNClique_iff.mp ht).1 hx hy ne).resolve_right fun e =>
      nt ((bal t jt).mp ⟨_,e,on_pair.mpr ⟨hx,hy,ne⟩⟩)
  intro t tg tj
  by_cases bad : ∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag
  · have big : J.IsBigMaximalClique t :=
      ⟨⟨tj,fun _ hc => tg.1.2 (IsClique.mono sub hc)⟩,tg.2⟩
    obtain ⟨q,hq,hqt,qn⟩ := negative_triangle big hn bad
    obtain ⟨x,hx,y,hy,_,e⟩ := hit_pair ((bal _ hq).mpr qn)
    exact ⟨x,hqt hx,y,hqt hy,Or.inr e⟩
  have keep : (J.deleteEdges N).IsClique (t : Set (Fin n)) :=
    fun _ hx _ hy ne => deleteEdges_adj.mpr ⟨tj hx hy ne,
      fun e => bad ⟨_,e,on_pair.mpr ⟨hx,hy,ne⟩⟩⟩
  obtain ⟨x,hx,y,hy,e⟩ := hit t tg keep
  exact ⟨x,hx,y,hy,Or.inl e⟩

lemma minimal (G : SimpleGraph (Fin n))
    (bad : ¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) :
    let Good := fun J : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ J ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → J.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    ∃ J : SimpleGraph (Fin n), J ≤ G ∧ ¬ Good J ∧
      (∀ L : SimpleGraph (Fin n), L < J → Good L) ∧ ¬ J.CliqueFree 3 ∧
      (let active := fun e : Sym2 (Fin n) => ∃ t ∈ J.cliqueFinset 3, e ∈ t.sym2 ∧ ¬e.IsDiag
       let hits := fun (X : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) =>
         ∃ e ∈ X, e ∈ t.sym2 ∧ ¬e.IsDiag
       ∀ P N : Finset (Sym2 (Fin n)), Disjoint P N →
         (∀ e ∈ P, active e) → (∀ e ∈ N, active e) → N.Nonempty →
         (∀ t ∈ J.cliqueFinset 3, hits P t ↔ hits N t) → False) := by
  intro Good
  let small := fun k : ℕ => ∃ J : SimpleGraph (Fin n),
    J.edgeFinset.card = k ∧ J ≤ G ∧ ¬ Good J
  have ex : ∃ k, small k := by
    refine ⟨_,G,rfl,le_rfl,?_⟩
    rintro ⟨F,sub,free,hit⟩
    exact bad ⟨F,sub,free,fun t tg => hit t tg tg.1.1⟩
  obtain ⟨J,cnt,sub,fail⟩ := Nat.find_spec ex
  have least (L : SimpleGraph (Fin n)) (lt : L < J) : Good L := by
    by_contra no
    have h := Nat.find_min' ex (m := L.edgeFinset.card) ⟨L,rfl,lt.le.trans sub,no⟩
    exact (card_lt_card (edgeFinset_ssubset_edgeFinset.mpr lt)).not_ge (cnt.trans_le h)
  refine ⟨J,sub,fail,least,?_,?_⟩
  · intro free
    refine fail ⟨J,le_rfl,free,?_⟩
    intro t tg tj
    obtain ⟨x,hx,y,hy,ne⟩ := two tg.2
    exact ⟨x,hx,y,hy,tj hx hy ne⟩
  intro active hits P N hd hp hn non bal
  have lt : J.deleteEdges N < J := by
    refine lt_of_le_not_ge (deleteEdges_le _) ?_
    intro h
    obtain ⟨e,he⟩ := non
    induction e using Sym2.inductionOn with
    | _ x y => exact (deleteEdges_adj.mp (h (active_adj (hn _ he)))).2 he
  obtain ⟨F,le,free,hit⟩ := least _ lt
  exact fail (sign_lift sub hd hp hn bal F le free hit)


lemma active_of_minimal (G J : SimpleGraph (Fin n)) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      ∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z := by
  intro Good fail least x y edge
  by_contra none
  let L : SimpleGraph (Fin n) := {
    Adj a b := J.Adj a b ∧ ¬(a = x ∧ b = y) ∧ ¬(b = x ∧ a = y)
    symm := by
      constructor
      exact fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩
    loopless := by
      constructor
      exact fun _ e => e.1.ne rfl
  }
  have lt : L < J := lt_of_le_not_ge (fun _ _ h => h.1) fun h => (h edge).2.1 ⟨rfl,rfl⟩
  obtain ⟨F,sub,free,hit⟩ := least _ lt
  let R : SimpleGraph (Fin n) := {
    Adj a b := F.Adj a b ∨ (a = x ∧ b = y) ∨ (b = x ∧ a = y)
    symm := by
      constructor
      exact fun _ _ e => e.imp Adj.symm Or.symm
    loopless := by
      constructor
      rintro _ (h|⟨rfl,e⟩|⟨rfl,e⟩)
      · exact h.ne rfl
      · exact edge.ne e
      exact edge.ne e
  }
  have le : R ≤ J := by
    rintro a b (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact lt.le (sub h)
    · exact edge
    exact edge.symm
  refine fail ⟨R,le,?_,?_⟩
  · have old {a b c : Fin n} (ab : R.Adj a b) (ac : R.Adj a c) (bc : R.Adj b c) :
        F.Adj a b := by
      rcases ab with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · exact (none ⟨c,le ac,le bc⟩).elim
      exact (none ⟨c,le bc,le ac⟩).elim
    intro t tri
    obtain ⟨a,b,c,ab,ac,bc,eq⟩ := is3Clique_iff.mp tri
    exact free t (is3Clique_iff.mpr
      ⟨a,b,c,old ab ac bc,old ac ab bc.symm,old bc ab.symm ac.symm,eq⟩)
  intro t tg tj
  by_cases h : x ∈ t ∧ y ∈ t
  · exact ⟨x,h.1,y,h.2,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  have keep : L.IsClique (t : Set (Fin n)) := by
    intro a ha b hb ne
    exact ⟨tj ha hb ne,fun e => h ⟨e.1 ▸ ha,e.2 ▸ hb⟩,fun e => h ⟨e.1 ▸ hb,e.2 ▸ ha⟩⟩
  obtain ⟨a,ha,b,hb,e⟩ := hit _ tg keep
  exact ⟨a,ha,b,hb,Or.inl e⟩

end SignedCore151


/- A link bound inside an edge-minimal obstruction. -/

namespace SignedCore151

open Finset SimpleGraph
open scoped Classical

-- The star construction below is adapted from @ellisjr's extend_star.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/reductions/Erdos151.erdos_151.R3.lean#L245-L309
/-- In an edge-minimal obstruction, every incident vertex has at least
eight neighbours that are nonisolated in its link. We only require the
old triangle-free graph to hit surviving maximal cliques of the ambient
graph. Deleting the star preserves precisely the obligations avoiding v. -/
theorem many (small : LocalFacts151.H1) {n : ℕ}
    (G J : SimpleGraph (Fin n)) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    J ≤ G → ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      ∀ v u, J.Adj v u →
      let N := univ.filter (J.Adj v)
      8 ≤ (N.filter fun x => ∃ y ∈ N, J.Adj x y).card := by
  intro Good sub bad minimal v u hvu N
  by_contra! few
  let L : SimpleGraph (Fin n) := {
    Adj := fun x y => J.Adj x y ∧ x ≠ v ∧ y ≠ v
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => J.irrefl h.1⟩
  }
  have lt : L < J :=
    ⟨fun _ _ h => h.1, fun h => (@h v u hvu).2.1 rfl⟩
  obtain ⟨R, rsub, tf, hit⟩ := minimal L lt
  obtain ⟨A, hA, indep, link⟩ := small n J R N (rsub.trans lt.le) tf (by omega)
  have hN {x} (hx : x ∈ A) := (mem_filter.mp (hA hx)).2
  have hvA : v ∉ A := fun h => J.irrefl (hN h)
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => R.Adj x y ∨ (x = v ∧ y ∈ A) ∨ (y = v ∧ x ∈ A)
    symm := ⟨fun _ _ e => e.elim (fun h => Or.inl h.symm)
      (fun h => Or.inr h.symm)⟩
    loopless := ⟨by
      intro x h
      rcases h with h | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
      · exact R.irrefl h
      · exact hvA ha
      · exact hvA ha⟩
  }
  have old {x y} (hx : x ≠ v) (hy : y ≠ v) (exy : F.Adj x y) : R.Adj x y :=
    exy.resolve_right (fun h => h.elim (fun e => hx e.1) (fun e => hy e.1))
  have leaf {y} (e : F.Adj v y) : y ∈ A := by
    rcases e with e | ⟨_, ha⟩ | ⟨_, ha⟩
    · exact ((rsub e).2.1 rfl).elim
    · exact ha
    · exact (hvA ha).elim
  have no_at {x y} (hx : F.Adj v x) (hy : F.Adj v y) (e : F.Adj x y) : False :=
    indep (leaf hx) (leaf hy) e.ne (old hx.ne.symm hy.ne.symm e)
  apply bad
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x y e
    rcases e with e | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · exact (rsub e).1
    · exact hN ha
    · exact (hN ha).symm
  · intro t ht
    obtain ⟨x,y,z,exy,exz,eyz,_⟩ := is3Clique_iff.mp ht
    by_cases hx : x = v
    · subst x; exact no_at exy exz eyz
    by_cases hy : y = v
    · subst y; exact no_at exy.symm eyz exz
    by_cases hz : z = v
    · subst z; exact no_at exz.symm eyz.symm exy
    exact tf _ (is3Clique_triple_iff.mpr ⟨old hx hy exy, old hx hz exz, old hy hz eyz⟩)
  · intro t ht clique
    by_cases hv : v ∈ t
    · have hbig : J.IsBigMaximalClique t := by
        refine ⟨⟨clique, ?_⟩, ht.2⟩
        intro q hq htq
        exact ht.1.2 (fun _ hx _ hy hxy => sub (hq hx hy hxy)) htq
      obtain ⟨hne, hmax⟩ :=
        LocalFacts151.erase_in_link J univ t v hv hbig (subset_univ _)
      rcases link (t.erase v) hne hmax with ⟨x,hx,ha⟩ | ⟨x,hx,y,hy,e⟩
      · exact ⟨v,hv,x,mem_of_mem_erase hx,Or.inr (Or.inl ⟨rfl,ha⟩)⟩
      · exact ⟨x,mem_of_mem_erase hx,y,mem_of_mem_erase hy,Or.inl e⟩
    · have not_v {x} (hx : x ∈ t) : x ≠ v := fun h => hv (h ▸ hx)
      obtain ⟨x,hx,y,hy,e⟩ :=
        hit t ht (fun _ ha _ hb hab => ⟨clique ha hb hab, not_v ha, not_v hb⟩)
      exact ⟨x,hx,y,hy,Or.inl e⟩

end SignedCore151


/- The triangle incidence map has trivial kernel over the rationals. -/

namespace Signed151

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}

def On (e : Sym2 (Fin n)) (t : Finset (Fin n)) : Prop :=
  e ∈ t.sym2 ∧ ¬e.IsDiag

def Active (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : Prop :=
  ∃ t ∈ G.cliqueFinset 3, On e t

def Hits (X : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) : Prop :=
  ∃ e ∈ X, On e t

def Rigid (G : SimpleGraph (Fin n)) : Prop :=
  ∀ P N : Finset (Sym2 (Fin n)), Disjoint P N →
    (∀ e ∈ P, Active G e) → (∀ e ∈ N, Active G e) → N.Nonempty →
    (∀ t ∈ G.cliqueFinset 3, Hits P t ↔ Hits N t) → False

private noncomputable def incidence (X : Finset (Sym2 (Fin n))) (Y : Finset (Finset (Fin n))) :
    (X → ℚ) →ₗ[ℚ] (Y → ℚ) where
  toFun f t := ∑ e : X with On e.val t.val, f e
  map_add' f g := by
    funext t
    simp only [Pi.add_apply, sum_add_distrib]
  map_smul' r f := by
    funext t
    simp [Finset.mul_sum]

/-- The signs of any vector annihilated by incidence balance on every triangle. -/
private lemma signs {G : SimpleGraph (Fin n)} {X : Finset (Sym2 (Fin n))}
    (f : X → ℚ) (hf : incidence X ((G.cliqueFinset 3).filter (Hits X)) f = 0)
    (t : Finset (Fin n)) (ht : t ∈ G.cliqueFinset 3) :
    Hits ((univ.filter fun e : X => 0 < f e).image Subtype.val) t ↔
    Hits ((univ.filter fun e : X => f e < 0).image Subtype.val) t := by
  have hsum : ∀ e : X, On e.val t → (∑ i : X with On i.val t, f i) = 0 := by
    intro e he
    exact congrFun hf ⟨t, mem_filter.mpr ⟨ht, e.val, e.property, he⟩⟩
  constructor
  · rintro ⟨x, hx, hx'⟩
    by_contra hn
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    apply (hsum e hx').not_gt
    apply sum_pos' _ ⟨e, mem_filter.mpr ⟨mem_univ _,hx'⟩, (mem_filter.mp he).2⟩
    intro i hi
    exact not_lt.mp fun h => hn ⟨i.val, mem_image.mpr
      ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩, (mem_filter.mp hi).2⟩
  · rintro ⟨x, hx, hx'⟩
    by_contra hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    apply (hsum e hx').not_lt
    apply sum_neg' _ ⟨e, mem_filter.mpr ⟨mem_univ _,hx'⟩, (mem_filter.mp he).2⟩
    intro i hi
    exact not_lt.mp fun h => hp ⟨i.val, mem_image.mpr
      ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩, (mem_filter.mp hi).2⟩

/-- Every family of triangle edges meets at least as many distinct triangles. -/
theorem hall (G : SimpleGraph (Fin n)) (h : Rigid G) (X : Finset (Sym2 (Fin n)))
    (hx : ∀ e ∈ X, Active G e) :
    X.card ≤ ((G.cliqueFinset 3).filter (Hits X)).card := by
  let Y := (G.cliqueFinset 3).filter (Hits X)
  suffices hinj : Function.Injective (incidence X Y) by
    simpa only [Module.finrank_pi, Fintype.card_coe] using
      LinearMap.finrank_le_finrank_of_injective hinj
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  let P := (univ.filter fun e : X => 0 < f e).image Subtype.val
  let N := (univ.filter fun e : X => f e < 0).image Subtype.val
  have hd : Disjoint P N := by
    refine disjoint_left.mpr fun x hp hn => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,hji⟩ := mem_image.mp hn
    have eq : j = i := Subtype.ext hji
    subst j
    exact (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le
  have ha (U : Finset X) : ∀ e ∈ U.image Subtype.val, Active G e := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact hx i.val i.property
  have hb : ∀ t ∈ G.cliqueFinset 3, Hits P t ↔ Hits N t := signs f hf
  funext e
  apply le_antisymm
  · exact not_lt.mp fun he => h N P hd.symm (ha _) (ha _)
      ⟨e.val, mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩⟩
      (fun t ht => (hb t ht).symm)
  · exact not_lt.mp fun he => h P N hd (ha _) (ha _)
      ⟨e.val, mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩⟩ hb

end Signed151

namespace Weighted151

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

def Free (S : Finset (Fin n)) : Prop :=
  ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S

def Stable (S : Finset (Fin n)) : Prop :=
  (∀ x ∉ S, ¬ Free G (insert x S)) ∧
  (∀ a ∈ S, ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ¬ Free G (insert x (insert y (S.erase a))))

def Active (x y : Fin n) : Prop :=
  G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z

noncomputable def weight (S : Finset (Fin n)) (x : Fin n) : ℕ :=
  2 * (S.filter (G.Adj x)).card - (S.filter (Active G x)).card

end Weighted151

namespace Weighted151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

lemma internal_active (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S)
    (xy : G.Adj x y) : Active G x y := by
  refine ⟨xy,?_⟩
  by_contra none
  apply free {x,y} _ (insert_subset hx (singleton_subset_iff.mpr hy))
  refine ⟨⟨?_,?_⟩,(card_pair xy.ne).ge⟩
  · change G.IsClique (({x,y} : Finset (Fin n)) : Set (Fin n))
    rw [coe_insert,coe_singleton,isClique_pair]
    exact fun _ => xy
  intro t cl sub z hz
  by_contra h
  simp only [mem_insert,mem_singleton,not_or] at h
  exact none ⟨z,cl (sub (mem_insert_self _ _)) hz (Ne.symm h.1),
    cl (sub (mem_insert_of_mem (mem_singleton_self _))) hz (Ne.symm h.2)⟩

end Weighted151

/- Free sets inside a designated subset. -/

namespace Block151

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ}

def Free (G : SimpleGraph (Fin n)) (L S : Finset (Fin n)) : Prop :=
  S ⊆ L ∧ ∀ T ⊆ S, G.IsClique (T : Set (Fin n)) → 2 ≤ T.card →
    ∃ x ∈ L, ∀ y ∈ T, G.Adj x y

def Small (G : SimpleGraph (Fin n)) : Prop :=
  ∀ L : Finset (Fin n), ∃ S, Free G L S ∧ (1 ≤ L.card → 1 ≤ S.card) ∧
    (3 ≤ L.card → 2 ≤ S.card) ∧ (6 ≤ L.card → 3 ≤ S.card) ∧ (9 ≤ L.card → 4 ≤ S.card)

end Block151

namespace Block151

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G J : SimpleGraph (Fin n)} {P E L : Finset (Fin n)}
  {A B : Fin n → Finset (Fin n)} {v : Fin n}

lemma flip_count (E P : Finset (Fin n)) (r : Fin n → Fin n → Prop) [∀ x y, Decidable (r x y)] :
    ∑ y ∈ E, (P.filter fun x => r x y).card = ∑ x ∈ P, (E.filter (r x)).card := by
  simp only [card_filter]
  rw [sum_comm]

lemma flip_mem (W : Fin n → Finset (Fin n)) (ss : ∀ x ∈ P, W x ⊆ E) :
    ∑ y ∈ E, (P.filter fun x => y ∈ W x).card = ∑ x ∈ P, (W x).card := by
  rw [flip_count E P (fun x y => y ∈ W x)]
  refine sum_congr rfl ?_
  intro x hx
  have e : E.filter (fun y => y ∈ W x) = W x := by
    ext y
    exact mem_filter.trans ⟨And.right,fun h => ⟨ss x hx h,h⟩⟩
  rw [e]

end Block151

/- A neighbour bound and three vertex deletions at small orders. -/
namespace Block151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
lemma local_even (C : Finset (Fin n)) (k : ℕ)
    (eq : ∀ v ∈ C, (C.filter (G.Adj v)).card = k) : Even (C.card * k) := by
  let H := G.induce (C : Set (Fin n))
  have he (v : C) : H.degree v = k := by
    rw [← H.card_neighborFinset_eq_degree]
    rw [← eq v v.property]
    refine card_bij (fun y _ => y.val) ?_ ?_ ?_
    · exact fun y hy => mem_filter.mpr ⟨y.property, (H.mem_neighborFinset _ _).mp hy⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · exact fun y hy => ⟨⟨y, (mem_filter.mp hy).1⟩,
        (H.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2, rfl⟩
  have hs : Fintype.card (C : Set (Fin n)) = C.card :=
    (Fintype.card_congr (show (C : Set (Fin n)) ≃ C from Equiv.refl _)).trans
      (Fintype.card_coe C)
  have h := H.sum_degrees_eq_twice_card_edges
  simp only [he, sum_const, card_univ, hs, smul_eq_mul] at h
  exact ⟨H.edgeFinset.card, h.trans (two_mul _ )⟩


variable {L : Finset (Fin n)}

private lemma addOutside (v : Fin n) (hv : v ∈ L)
    {S : Finset (Fin n)} (hs : Free G ((L.erase v).filter fun u => ¬ G.Adj v u) S) :
    Free G L (insert v S) := by
  have sub : ((L.erase v).filter fun u => ¬ G.Adj v u) ⊆ L :=
    (filter_subset _ _).trans (erase_subset _ _)
  refine ⟨insert_subset_iff.mpr ⟨hv,hs.1.trans sub⟩,?_⟩
  intro T ht cl sz
  have nv : v ∉ T := by
    intro vt
    obtain ⟨u,hu,ne⟩ := exists_mem_ne (show 1 < T.card by omega) v
    exact (mem_filter.mp (hs.1 ((mem_insert.mp (ht hu)).resolve_left ne))).2 (cl vt hu ne.symm)
  obtain ⟨x,hx,H⟩ := hs.2 T (fun u hu =>
    (mem_insert.mp (ht hu)).resolve_left fun e => nv (e ▸ hu)) cl sz
  exact ⟨x, sub hx, H⟩

private lemma attain (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s k : ℕ)
    (ih : ∀ T, s ≤ T.card → ∃ S, Free G T S ∧ k ≤ S.card)
    (hl : s + k + 1 ≤ L.card ∨ s + k = L.card ∧ ¬ Even (L.card * k)) :
    ∃ S, Free G L S ∧ k + 1 ≤ S.card := by
  by_cases wide : ∃ v ∈ L, k + 1 ≤ (L.filter (G.Adj v)).card
  · obtain ⟨v,hv,e⟩ := wide
    exact ⟨_,⟨filter_subset _ _,fun T h _ _ => ⟨v,hv,fun y hy => (mem_filter.mp (h hy)).2⟩⟩,e⟩
  push Not at wide
  have find : ∃ v ∈ L, s + (L.filter (G.Adj v)).card + 1 ≤ L.card := by
    rcases hl with big | ⟨eq,odd⟩
    · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < L.card by omega)
      have := wide v hv
      exact ⟨v,hv,by omega⟩
    by_contra! none
    apply odd
    exact local_even (G := G) L k (fun v hv => by have := none v hv; have := wide v hv; omega)
  obtain ⟨v,hv,small⟩ := find
  have eq : (L.erase v).filter (G.Adj v) = L.filter (G.Adj v) := by
    ext u
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  have big := card_filter_add_card_filter_not (s := L.erase v) (G.Adj v)
  rw [eq,card_erase_of_mem hv] at big
  obtain ⟨S,hS,hsize⟩ := ih ((L.erase v).filter fun u => ¬ G.Adj v u) (by omega)
  have nv : v ∉ S := fun h => notMem_erase v L (mem_filter.mp (hS.1 h)).1
  exact ⟨_,addOutside v hv hS,by rw [card_insert_of_notMem nv];omega⟩

theorem small (G : SimpleGraph (Fin n)) : Small G := by
  classical
  have a0 : ∀ T : Finset (Fin n), 0 ≤ T.card → ∃ S, Free G T S ∧ 0 ≤ S.card := by
    intro T _
    refine ⟨∅,⟨empty_subset _,?_⟩,by simp⟩
    intro S sub _ sz
    have := card_le_card sub
    simp at this
    simp [this] at sz
  have a1 : ∀ T : Finset (Fin n), 1 ≤ T.card → ∃ S, Free G T S ∧ 1 ≤ S.card :=
    fun _ h => attain G 0 0 a0 (.inl h)
  have a2 : ∀ T : Finset (Fin n), 3 ≤ T.card → ∃ S, Free G T S ∧ 2 ≤ S.card :=
    fun _ h => attain G 1 1 a1 (.inl h)
  have a3 : ∀ T : Finset (Fin n), 6 ≤ T.card → ∃ S, Free G T S ∧ 3 ≤ S.card :=
    fun _ h => attain G 3 2 a2 (.inl h)
  intro L
  by_cases h : 9 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := attain (L := L) G 6 3 a3 (by
      by_cases e : L.card = 9
      · rw [e]; decide
      exact .inl (by omega))
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  by_cases j : 6 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := a3 _ j
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  by_cases k : 3 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := a2 _ k
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  by_cases o : 1 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := a1 _ o
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  obtain ⟨S,hS,_⟩ := a0 L (by omega)
  exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
end Block151

namespace LocalFacts151
open Finset SimpleGraph
open scoped Classical

-- Credit to @ellisjr and @sun-jiao for the guarded deletion, link, and saturation arguments.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1754c18909a09b22d7f1e5ea6935c3369721e1bd/reductions/Erdos151.erdos_151.R3.lean#L729-L991
/-- In a triangle, none of the three edges can be a newly added edge whose endpoints
had no common neighbor. -/
lemma old_triangle_side {V : Type} (G : SimpleGraph V) (u v : V)
    (apart : ¬ ∃ w, G.Adj u w ∧ G.Adj v w) {x y z : V}
    (xy : (G ⊔ edge u v).Adj x y) (xz : (G ⊔ edge u v).Adj x z)
    (yz : (G ⊔ edge u v).Adj y z) : G.Adj x y := by
  have xnz := xz.ne
  have ynz := yz.ne
  change G.Adj x y ∨ (edge u v).Adj x y at xy
  change G.Adj x z ∨ (edge u v).Adj x z at xz
  change G.Adj y z ∨ (edge u v).Adj y z at yz
  rcases xy with old | added
  · exact old
  rcases (edge_adj ..).mp added with ⟨h | h, _⟩
  · obtain ⟨rfl, rfl⟩ := h
    have ax : G.Adj x z := xz.resolve_right (by simp [edge_adj, Ne.symm xnz, Ne.symm ynz])
    have ay : G.Adj y z := yz.resolve_right (by simp [edge_adj, Ne.symm xnz, Ne.symm ynz])
    exact (apart ⟨z, ax, ay⟩).elim
  · obtain ⟨rfl, rfl⟩ := h
    have ax : G.Adj x z := xz.resolve_right (by simp [edge_adj, Ne.symm xnz, Ne.symm ynz])
    have ay : G.Adj y z := yz.resolve_right (by simp [edge_adj, Ne.symm xnz, Ne.symm ynz])
    exact (apart ⟨z, ay, ax⟩).elim

/-- Every graph has a spanning extension with the same triangles in which every
nonedge has a common neighbor. Every original big maximal clique is still maximal. -/
lemma saturate_triangles {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ F : SimpleGraph (Fin n), G ≤ F ∧
      (∀ ⦃x y z⦄, F.Adj x y → F.Adj x z → F.Adj y z → G.Adj x y) ∧
      (∀ t, G.IsBigMaximalClique t → F.IsBigMaximalClique t) ∧
      (∀ u v, u ≠ v → ¬ F.Adj u v → ∃ w, F.Adj u w ∧ F.Adj v w) := by
  let P (F : SimpleGraph (Fin n)) : Prop :=
    ∀ ⦃x y z⦄, F.Adj x y → F.Adj x z → F.Adj y z → G.Adj x y
  have base : P G := by
    intro x y z h _ _
    exact h
  obtain ⟨F, gf, best⟩ := Finite.exists_le_maximal base
  have old : P F := best.1
  refine ⟨F, gf, old, ?_, ?_⟩
  · intro t ht
    refine ⟨⟨ht.1.1.mono gf, ?_⟩, ht.2⟩
    intro s hs ts x hx
    by_contra xt
    have allAdj (y) (hy : y ∈ t) : G.Adj x y := by
      obtain ⟨a, b, ha, hb, ab⟩ := one_lt_card_iff.mp ht.2
      have third : ∃ z ∈ t, y ≠ z := by
        by_cases ya : y = a
        · exact ⟨b, hb, ya ▸ ab⟩
        · exact ⟨a, ha, ya⟩
      obtain ⟨z, hz, yz⟩ := third
      exact old (hs hx (ts hy) (fun h => xt (h ▸ hy)))
        (hs hx (ts hz) (fun h => xt (h ▸ hz))) (hs (ts hy) (ts hz) yz)
    have bigger : G.IsClique (↑(insert x t) : Set (Fin n)) := by
      rw [coe_insert]
      exact ht.1.1.insert (fun y hy _ => allAdj y hy)
    exact xt (ht.1.2 bigger (subset_insert _ _) (mem_insert_self _ _))
  · intro u v uv missing
    by_contra apart
    have extP : P (F ⊔ edge u v) := by
      intro x y z xy xz yz
      exact old (old_triangle_side F u v apart xy xz yz)
        (old_triangle_side F u v apart xz xy yz.symm)
        (old_triangle_side F u v apart yz xy.symm xz.symm)
    exact (lt_sup_edge F u v uv missing).not_ge (best.2 extP le_sup_left)

lemma transversal_mono_cliques {n : ℕ} (G F : SimpleGraph (Fin n))
    (keep : ∀ t, G.IsBigMaximalClique t → F.IsBigMaximalClique t) :
    G.cliqueTransversalNumber ≤ F.cliqueTransversalNumber := by
  have ex : {k | ∃ T : Finset (Fin n), F.IsCliqueTransversal T ∧ T.card = k}.Nonempty := by
    refine ⟨univ.card, univ, ?_, rfl⟩
    intro t ht
    obtain ⟨x, _, hx, _, _⟩ := one_lt_card_iff.mp ht.2
    exact ⟨x, hx, mem_univ _⟩
  obtain ⟨T, hits, size⟩ := Nat.sInf_mem ex
  exact csInf_le' ⟨T, (fun t ht => hits t (keep t ht)), size⟩

/-- A big maximal clique escapes every open neighborhood. -/
lemma escapes_neighbor {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (v : V) (t : Finset V) (ht : G.IsBigMaximalClique t) :
    ∃ x ∈ t, ¬ G.Adj v x := by
  by_contra! allAdj
  have bigger : G.IsClique (↑(insert v t) : Set V) := by
    rw [coe_insert]
    exact ht.1.1.insert (fun x hx _ => allAdj x hx)
  exact G.irrefl (allAdj v (ht.1.2 bigger (subset_insert _ _) (mem_insert_self _ _)))

end LocalFacts151

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y z a : Fin n}

lemma triple {T : Finset (Fin n)} {a b c : Fin n}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    3 ≤ T.card ∧ (T.card ≤ 3 → ∀ d ∈ T, d = a ∨ d = b ∨ d = c) := by
  have size : ({a,b,c} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem (by simp [ab, ac]), card_pair bc]
  have sub : ({a,b,c} : Finset (Fin n)) ⊆ T :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  refine ⟨size.ge.trans (card_le_card sub), ?_⟩
  intro small d hd
  rw [← eq_of_subset_of_card_le sub (small.trans size.ge)] at hd
  simpa only [mem_insert, mem_singleton] using hd

/-- A maximal clique cannot consist entirely of neighbours of any vertex. -/
lemma misses {t : Finset (Fin n)} (ht : G.IsBigMaximalClique t) (v : Fin n) :
    ∃ u ∈ t, ¬ G.Adj v u := by
  by_contra! all
  have h : G.IsClique (↑(insert v t) : Set (Fin n)) := by
    rw [coe_insert]
    exact ht.1.1.insert (fun u hu _ => all u hu)
  have hv : v ∈ t := ht.1.2 h (subset_insert v t) (mem_insert_self v t)
  exact G.irrefl (all v hv)

lemma blocked {T : Finset (Fin n)} (free : Free G S)
    (sub : T ⊆ S) (bad : ¬ Free G (insert x T)) :
    ∃ t, G.IsBigMaximalClique t ∧ t ⊆ insert x T ∧ x ∈ t := by
  unfold Free at bad
  push Not at bad
  obtain ⟨t, ht, hin⟩ := bad
  refine ⟨t, ht, hin, ?_⟩
  by_contra hx
  apply free _ ht
  intro y hy
  exact sub ((mem_insert.mp (hin hy)).resolve_left (fun e => hx (e ▸ hy)))

lemma weight_lower (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    (S.filter (G.Adj x)).card ≤ weight G S x := by
  have inc : S.filter (Active G x) ⊆ S.filter (G.Adj x) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
  have := card_le_card inc
  unfold weight
  omega

lemma lone_lower (ha : a ∈ S.filter (G.Adj x)) (lone : ¬Active G x a) :
    (S.filter (G.Adj x)).card + 1 ≤ weight G S x := by
  have inc : S.filter (Active G x) ⊂ S.filter (G.Adj x) := by
    refine ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩, ?_⟩
    exact fun back => lone (mem_filter.mp (back ha)).2
  have := card_lt_card inc
  unfold weight
  omega

lemma neighbor (free : Free G S) (bad : ¬ Free G (insert x S)) :
    (S.filter (G.Adj x)).Nonempty := by
  obtain ⟨t,ht,sub,hx⟩ := blocked free (Subset.refl _) bad
  have h := ht.2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (t.erase x).card by
    rw [card_erase_of_mem hx]; omega)
  obtain ⟨ne, mem⟩ := mem_erase.mp ha
  exact ⟨a, mem_filter.mpr ⟨(mem_insert.mp (sub mem)).resolve_left ne, ht.1.1 hx mem ne.symm⟩⟩

/-- When removing a neighbour fails, a blocker contains a different neighbour
missing the removed one. If its spoke is active there is a second such
remaining neighbour, joined to the first. -/
lemma failed (free : Free G S) (ha : a ∈ S.filter (G.Adj x))
    (bad : ¬ Free G (insert x (S.erase a))) :
    ∃ c ∈ S.filter (G.Adj x), c ≠ a ∧ ¬G.Adj a c ∧
      (Active G x c → ∃ b ∈ S.filter (G.Adj x), b ≠ a ∧ G.Adj c b) := by
  obtain ⟨t,ht,sub,hx⟩ := blocked free (erase_subset _ _) bad
  have kept {u} (hu : u ∈ t) (ne : x ≠ u) :
      u ∈ S.filter (G.Adj x) ∧ u ≠ a := by
    obtain ⟨h, m⟩ := mem_erase.mp ((mem_insert.mp (sub hu)).resolve_left ne.symm)
    exact ⟨mem_filter.mpr ⟨m, ht.1.1 hx hu ne⟩, h⟩
  obtain ⟨c,hc,miss⟩ := misses ht a
  have xc : x ≠ c := fun e => miss (e ▸ (mem_filter.mp ha).2.symm)
  refine ⟨c,(kept hc xc).1,(kept hc xc).2,miss,?_⟩
  rintro ⟨_,z,xz,cz⟩
  obtain ⟨b,hb,mb⟩ := misses ht z
  have xb : x ≠ b := fun e => mb (e ▸ xz.symm)
  have cb : c ≠ b := fun e => mb (e ▸ cz.symm)
  exact ⟨b,(kept hb xb).1,(kept hb xb).2,ht.1.1 hc hb cb⟩

lemma replace (free : Free G S) (bad : ¬ Free G (insert x S))
    (light : weight G S x < 4) :
    ∃ a ∈ S, Free G (insert x (S.erase a)) := by
  by_contra! none
  let N := S.filter (G.Adj x)
  have step (a : Fin n) (ha : a ∈ N) := failed free ha (none a (mem_filter.mp ha).1)
  obtain ⟨a,ha⟩ := neighbor free bad
  obtain ⟨c,hc,ca,miss,extend⟩ := step a ha
  have bound : N.card ≤ 3 := (weight_lower G S x).trans (by omega)
  by_cases big : 3 ≤ N.card
  · have all (u : Fin n) (hu : u ∈ N) : Active G x u := by
      by_contra h
      have : N.card + 1 ≤ weight G S x := lone_lower hu h
      omega
    obtain ⟨b,hb,ba,cb⟩ := extend (all c hc)
    have cover := (triple ha hb hc ba.symm ca.symm cb.ne.symm).2 bound
    obtain ⟨d,hd,db,_,extend'⟩ := step b hb
    obtain ⟨e,he,eb,de⟩ := extend' (all d hd)
    rcases cover d hd with rfl|rfl|rfl <;> rcases cover e he with rfl|rfl|rfl
      <;> first | exact db rfl | exact eb rfl | exact G.irrefl de | exact miss de | exact miss de.symm
  · have only_lone {u v : Fin n} (hu : u ∈ N) (hv : v ∈ N) (vu : v ≠ u)
        (ext : Active G x v → ∃ b ∈ N, b ≠ u ∧ G.Adj v b) : ¬ Active G x v := by
      intro h
      obtain ⟨b,hb,bu,vb⟩ := ext h
      exact big (triple hu hv hb vu.symm bu.symm vb.ne).1
    have lone := only_lone ha hc ca extend
    obtain ⟨d,hd,dc,_,extend'⟩ := step c hc
    have lone' := only_lone hc hd dc extend'
    have eq : ({c,d} : Finset (Fin n)) = N := by
      apply eq_of_subset_of_card_le
      · exact insert_subset hc (singleton_subset_iff.mpr hd)
      · rw [card_pair dc.symm]; omega
    have empty : S.filter (Active G x) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨us,hu⟩ := mem_filter.mp hu
      have h : u ∈ N := mem_filter.mpr ⟨us,hu.1⟩
      rw [← eq, mem_insert, mem_singleton] at h
      rcases h with h | h
      · exact lone (h ▸ hu)
      · exact lone' (h ▸ hu)
    change 2 * N.card - (S.filter (Active G x)).card < 4 at light
    rw [← eq, card_pair dc.symm, empty] at light
    simp at light

noncomputable def Q (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) :
    Finset (Fin n) := Sᶜ.filter fun x => Free G (insert x (S.erase a))

lemma old_block (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) :
    a ∈ S.filter (G.Adj x) ∧
      ∀ z, G.Adj x z → G.Adj a z →
        ∃ b ∈ S.filter (G.Adj x), b ≠ a ∧ G.Adj a b ∧ ¬ G.Adj z b := by
  obtain ⟨out, rep⟩ := mem_filter.mp hx
  have xout := mem_compl.mp out
  obtain ⟨t,ht,sub,xt⟩ := blocked free (Subset.refl _) (stable.1 x xout)
  have at' : a ∈ t := by
    by_contra absent
    apply rep t ht
    intro u hu
    rcases mem_insert.mp (sub hu) with h | h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => absent (e ▸ hu),h⟩)
  refine ⟨mem_filter.mpr ⟨ha,ht.1.1 xt at' (fun e => xout (e.symm ▸ ha))⟩, ?_⟩
  intro z xz az
  obtain ⟨b,bt,miss⟩ := misses ht z
  have xb : x ≠ b := fun h => miss (h ▸ xz.symm)
  have ab : a ≠ b := fun h => miss (h ▸ az.symm)
  exact ⟨b, mem_filter.mpr ⟨(mem_insert.mp (sub bt)).resolve_left xb.symm,
    ht.1.1 xt bt xb⟩, ab.symm, ht.1.1 at' bt ab, miss⟩

lemma two_weight (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) : 2 ≤ weight G S x := by
  obtain ⟨ma, more⟩ := old_block free stable ha hx
  by_cases act : Active G x a
  · obtain ⟨_, z, xz, az⟩ := act
    obtain ⟨b,mb,ba,_⟩ := more z xz az
    have sub : ({a,b} : Finset (Fin n)) ⊆ S.filter (G.Adj x) :=
      insert_subset ma (singleton_subset_iff.mpr mb)
    exact (card_pair ba.symm).ge.trans ((card_le_card sub).trans (weight_lower G S x))
  · exact le_trans (Nat.succ_le_succ (card_pos.mpr ⟨_,ma⟩)) (lone_lower ma act)

/-- A pair at a common pivot forces a clique not using the pivot.
Every common neighbour of the pair misses a remaining vertex of this clique. -/
lemma joined (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (hy : y ∈ Q G S a) (xy : x ≠ y) :
    G.Adj x y ∧ ∀ z, G.Adj x z → G.Adj y z →
      ∃ c ∈ S.filter (G.Adj x), c ≠ a ∧ G.Adj y c ∧ ¬G.Adj z c := by
  obtain ⟨xo, fx⟩ := mem_filter.mp hx
  obtain ⟨yo, fy⟩ := mem_filter.mp hy
  have none := stable.2 a ha x (mem_compl.mp xo) y (mem_compl.mp yo) xy
  obtain ⟨t,ht,sub,xt⟩ := blocked fy (Subset.refl _) none
  have yt : y ∈ t := by
    by_contra absent
    apply fx t ht
    intro u hu
    rcases mem_insert.mp (sub hu) with h | h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun e => absent (e ▸ hu)))
  refine ⟨ht.1.1 xt yt xy,?_⟩
  intro z xz yz
  obtain ⟨c,ct,miss⟩ := misses ht z
  have xc : x ≠ c := fun h => miss (h ▸ xz.symm)
  have yc : y ≠ c := fun h => miss (h ▸ yz.symm)
  obtain ⟨ca,cs⟩ := mem_erase.mp
    ((mem_insert.mp ((mem_insert.mp (sub ct)).resolve_left xc.symm)).resolve_left yc.symm)
  exact ⟨c,mem_filter.mpr ⟨cs,ht.1.1 xt ct xc⟩,ca,ht.1.1 yt ct yc,miss⟩

/-- When a second replacement exists, the first has at least three neighbours.
If its weight is below four, no third replacement can occur. -/
lemma shared (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (hy : y ∈ Q G S a) (xy : x ≠ y) :
    3 ≤ weight G S x ∧
       (weight G S x < 4 → Q G S a ⊆ ({x,y} : Finset (Fin n))) := by
  obtain ⟨ma, old⟩ := old_block free stable ha hx
  have xa := (mem_filter.mp ma).2
  have ya := (mem_filter.mp (old_block free stable ha hy).1).2
  obtain ⟨edge, new⟩ := joined stable ha hx hy xy
  obtain ⟨b,mb,ba,ab,yb⟩ := old y edge ya.symm
  obtain ⟨c,mc,ca,yc,ac⟩ := new a xa ya
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo, unique⟩ := triple ma mb mc ba.symm ca.symm bc
  have lower := weight_lower G S x
  refine ⟨lo.trans lower,?_⟩
  intro light z hz
  have cover := unique (by omega)
  by_contra out
  rw [mem_insert, mem_singleton] at out
  push Not at out
  obtain ⟨xz, new'⟩ := joined stable ha hx hz out.1.symm
  have yz := (joined stable ha hy hz out.2.symm).1
  have za := (mem_filter.mp (old_block free stable ha hz).1).2
  obtain ⟨d,md,da,yd,zd⟩ := new z xz yz
  obtain ⟨e,me,ea,ze,ae⟩ := new' a xa za
  have dc : d = c := ((cover d md).resolve_left da).resolve_left (fun h => yb (h ▸ yd))
  have ec : e = c := ((cover e me).resolve_left ea).resolve_left (fun h => ae (h.symm ▸ ab))
  exact zd ((ec.trans dc.symm) ▸ ze)

lemma pivot_cost (free : Free G S) (stable : Stable G S) (ha : a ∈ S) :
    ∑ x ∈ Q G S a, (4 - weight G S x) ≤ 2 := by
  by_cases light : ∃ x ∈ Q G S a, weight G S x < 4
  · obtain ⟨x,hx,low⟩ := light
    by_cases second : ∃ y ∈ Q G S a, x ≠ y
    · obtain ⟨y,hy,xy⟩ := second
      obtain ⟨high, sub⟩ := shared free stable ha hx hy xy
      have high' := (shared free stable ha hy hx xy.symm).1
      have eq : Q G S a = {x,y} :=
        Subset.antisymm (sub low) (insert_subset hx (singleton_subset_iff.mpr hy))
      rw [eq, sum_pair xy]
      omega
    · push Not at second
      have eq : Q G S a = {x} := by
        ext y
        rw [mem_singleton]
        exact ⟨fun hy => (second y hy).symm, fun h => h.symm ▸ hx⟩
      have lo := two_weight free stable ha hx
      rw [eq, sum_singleton]
      omega
  · push Not at light
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (light x hx))]
    exact Nat.zero_le _

lemma old_block_add (free : Free G S) (stable : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    (hx : x ∈ Q G S a) :
    a ∈ S.filter (G.Adj x) ∧
      ∀ z, G.Adj x z → G.Adj a z →
        ∃ b ∈ S.filter (G.Adj x), b ≠ a ∧ G.Adj a b ∧ ¬ G.Adj z b := by
  obtain ⟨out, rep⟩ := mem_filter.mp hx
  have xout := mem_compl.mp out
  obtain ⟨t,ht,sub,xt⟩ := blocked free (Subset.refl _) (stable x xout)
  have at' : a ∈ t := by
    by_contra absent
    apply rep t ht
    intro u hu
    rcases mem_insert.mp (sub hu) with h | h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => absent (e ▸ hu),h⟩)
  refine ⟨mem_filter.mpr ⟨ha,ht.1.1 xt at' (fun e => xout (e.symm ▸ ha))⟩, ?_⟩
  intro z xz az
  obtain ⟨b,bt,miss⟩ := misses ht z
  have xb : x ≠ b := fun h => miss (h ▸ xz.symm)
  have ab : a ≠ b := fun h => miss (h ▸ az.symm)
  exact ⟨b, mem_filter.mpr ⟨(mem_insert.mp (sub bt)).resolve_left xb.symm,
    ht.1.1 xt bt xb⟩, ab.symm, ht.1.1 at' bt ab, miss⟩

lemma two_weight_add (free : Free G S) (stable : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    (hx : x ∈ Q G S a) : 2 ≤ weight G S x := by
  obtain ⟨ma, more⟩ := old_block_add free stable ha hx
  by_cases act : Active G x a
  · obtain ⟨_, z, xz, az⟩ := act
    obtain ⟨b,mb,ba,_⟩ := more z xz az
    have sub : ({a,b} : Finset (Fin n)) ⊆ S.filter (G.Adj x) :=
      insert_subset ma (singleton_subset_iff.mpr mb)
    exact (card_pair ba.symm).ge.trans ((card_le_card sub).trans (weight_lower G S x))
  · exact le_trans (Nat.succ_le_succ (card_pos.mpr ⟨_,ma⟩)) (lone_lower ma act)


end Weighted151.P65

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
lemma stableCap65 {n b : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (cap : ∀ T : Finset (Fin n), Free G T → T.card ≤ b) (full : S.card = b) :
    Stable G S := by
  constructor
  · intro x hx fr
    have bound := cap _ fr
    rw [card_insert_of_notMem hx,full] at bound
    omega
  · intro a ha x hx y hy ne fr
    have bound := cap _ fr
    have no_y : y ∉ S.erase a := fun h => hy (mem_of_mem_erase h)
    have no_x : x ∉ insert y (S.erase a) := by
      intro h
      exact hx (mem_of_mem_erase ((mem_insert.mp h).resolve_left ne))
    rw [card_insert_of_notMem no_x, card_insert_of_notMem no_y,
      card_erase_of_mem ha,full] at bound
    omega

lemma starCap65 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Free G (univ.filter (G.Adj v)) := by
  intro t ht sub
  have all (x : Fin n) (hx : x ∈ t) := (mem_filter.mp (sub hx)).2
  have cl : G.IsClique (↑(insert v t) : Set (Fin n)) := by
    rw [coe_insert]
    exact ht.1.1.insert (fun x hx _ => all x hx)
  have hv : v ∈ t := ht.1.2 cl (subset_insert v t) (mem_insert_self v t)
  exact G.irrefl (all _ hv)

end Weighted151.P65

/- Private charges across two incident stars. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
noncomputable def charge {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) : ℕ :=
  if ∃ y ∉ S, G.Adj y a ∧ ¬ Active G y a ∧ ∀ b ∈ S, G.Adj y b → b = a then 1 else 0
end Weighted151.P65

/- Equality in the weighted pivot count forces a private lone mate at every pivot. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y a : Fin n}

/-- At equality every pivot carries two units, and every positive contribution
occurs at only one pivot. -/
lemma exact_count (free : Free G S) (stable : Stable G S)
    (tight : 2 * S.card ≤ ∑ x ∈ Sᶜ, (4 - weight G S x)) :
    (∀ a ∈ S, (∑ x ∈ Q G S a, (4 - weight G S x)) = 2) ∧
    (∀ x, weight G S x < 4 → ∀ a ∈ S, x ∈ Q G S a →
      ∀ b ∈ S, x ∈ Q G S b → a = b) := by
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then 4 - weight G S x else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      4 - weight G S x ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (stable.1 x (mem_compl.mp hx)) low
      have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
      simpa [f, rep] using le
    · exact (Nat.sub_eq_zero_of_le (le_of_not_gt low)).le.trans (Nat.zero_le _)
  have col (a : Fin n) (ha : a ∈ S) :
      (∑ x ∈ Sᶜ, f x a) ≤ 2 := by
    simpa only [Q, sum_filter, f] using pivot_cost free stable ha
  have total : (∑ _a ∈ S, 2) ≤ ∑ x ∈ Sᶜ, (4 - weight G S x) := by
    simpa [mul_comm] using tight
  constructor
  · intro a ha
    have bound := total.trans (sum_le_sum row)
    rw [sum_comm (s := Sᶜ)] at bound
    have eq : (∑ x ∈ Sᶜ, f x a) = 2 := by
      by_contra ne
      exact bound.not_gt (sum_lt_sum col ⟨a, ha, (col a ha).lt_of_ne ne⟩)
    simpa only [Q, sum_filter, f] using eq
  intro x low a ha xa b hb xb
  by_contra ab
  have bound := (sum_le_sum col).trans total
  rw [sum_comm (s := S)] at bound
  apply bound.not_gt
  apply sum_lt_sum row
  refine ⟨x,(mem_filter.mp xa).1,?_⟩
  have sub : ({a,b} : Finset (Fin n)) ⊆ S :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  apply lt_of_lt_of_le _ (sum_le_sum_of_subset sub (f := f x))
  rw [sum_pair ab]
  simp only [f, if_pos (mem_filter.mp xa).2, if_pos (mem_filter.mp xb).2]
  omega

/-- If a light replacement shares its pivot, it has three active neighbours
and can also replace the other endpoint of its original blocking triangle. -/
lemma exact_shared (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (low : weight G S x < 4)
    (hy : y ∈ Q G S a) (xy : x ≠ y) :
    ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
  obtain ⟨ma, old⟩ := old_block free stable ha hx
  have xa := (mem_filter.mp ma).2
  have ya := (mem_filter.mp (old_block free stable ha hy).1).2
  obtain ⟨edge, new⟩ := joined stable ha hx hy xy
  obtain ⟨b,mb,ba,ab,_⟩ := old y edge ya.symm
  obtain ⟨c,mc,ca,_,ac⟩ := new a xa ya
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo, cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have all := cover ((weight_lower G S x).trans (by omega))
  refine ⟨b, (mem_filter.mp mb).1, ba.symm,
    mem_filter.mpr ⟨(mem_filter.mp hx).1, ?_⟩⟩
  by_contra bad
  obtain ⟨d,md,db,miss,more⟩ := failed free mb bad
  have dc : d = c := ((all d md).resolve_left
    (fun h => miss (h.symm ▸ ab.symm))).resolve_left db
  have active : Active G x d := by
    by_contra lone
    have := lone_lower md lone
    omega
  obtain ⟨e,me,eb,de⟩ := more active
  have ea : e = a := (all e me).resolve_right (fun h =>
    de.ne (dc.trans (h.resolve_left eb).symm))
  subst d
  subst e
  exact ac de.symm

/-- A saturated pivot gets its two units from a single vertex, whose only
neighbour in the free set is the pivot itself, by a lone edge. -/
lemma exact_mate (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S)
    (tight : 2 * S.card ≤ ∑ x ∈ Sᶜ, (4 - weight G S x))
    (a : Fin n) (ha : a ∈ S) :
    ∃ y ∉ S, G.Adj y a ∧ ¬ Active G y a ∧ ∀ b ∈ S, G.Adj y b → b = a := by
  obtain ⟨cost, unique⟩ := exact_count free stable tight
  have pay := cost a ha
  have light : ∃ x ∈ Q G S a, weight G S x < 4 := by
    by_contra! none
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (none x hx))] at pay
    contradiction
  obtain ⟨x,hx,low⟩ := light
  have singleton : Q G S a = {x} := by
    ext y
    rw [mem_singleton]
    refine ⟨?_, fun h => h.symm ▸ hx⟩
    intro hy
    by_contra yx
    obtain ⟨b,hb,ab,xb⟩ := exact_shared free stable ha hx low hy (Ne.symm yx)
    exact ab (unique x low a ha hx b hb xb)
  rw [singleton, sum_singleton] at pay
  obtain ⟨ma,old⟩ := old_block free stable ha hx
  have lower := weight_lower G S x
  have lone : ¬ Active G x a := by
    rintro ⟨_, z, xz, az⟩
    obtain ⟨b,mb,ba,ab,_⟩ := old z xz az
    apply ba.symm
    apply unique x low a ha hx b (mem_filter.mp mb).1
    refine mem_filter.mpr ⟨(mem_filter.mp hx).1, ?_⟩
    by_contra bad
    obtain ⟨c,mc,cb,miss,_⟩ := failed free mb bad
    have ca : c ≠ a := fun h => miss (h.symm ▸ ab.symm)
    have := (triple ma mb mc ba.symm ca.symm cb.symm).1
    omega
  refine ⟨x, mem_compl.mp (mem_filter.mp hx).1, (mem_filter.mp ma).2, lone, ?_⟩
  have := lone_lower ma lone
  have small : (S.filter (G.Adj x)).card ≤ 1 := by omega
  exact fun b hb xb => card_le_one.mp small b (mem_filter.mpr ⟨hb, xb⟩) a ma

end Weighted151.P65

/- A pivot lacking a private lone mate saves one unit in the total deficit. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- Count the deficit twice. A replacement with two or more possible pivots
charges its deficit once at each of them. A light replacement with only one
pivot charges twice there, and no other replacement can use that pivot. -/
lemma save (G : SimpleGraph (Fin n)) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (sub : P ⊆ S) :
    (∑ x ∈ Sᶜ, (4 - weight G S x)) + P.card ≤ 2*S.card + ∑ a ∈ P, charge G S a := by
  let cost := fun (x a : Fin n) =>
    if ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b then 4 - weight G S x else 2 * (4 - weight G S x)
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then cost x a else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      2 * (4 - weight G S x) ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (stable.1 x (mem_compl.mp hx)) low
      by_cases more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
      · obtain ⟨b,hb,ab,xb⟩ := more
        have pair : ({a,b} : Finset (Fin n)) ⊆ S :=
          insert_subset ha (singleton_subset_iff.mpr hb)
        apply le_trans _ (sum_le_sum_of_subset pair (f := f x))
        rw [sum_pair ab]
        have lo (u : Fin n) : 4 - weight G S x ≤ cost x u := by
          unfold cost
          split <;> omega
        simp only [f, if_pos rep, if_pos (mem_filter.mp xb).2]
        rw [two_mul]
        exact Nat.add_le_add (lo a) (lo b)
      · have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa only [f, if_pos rep, cost, if_neg more] using le
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt low),mul_zero]
      exact Nat.zero_le _
  have col (a : Fin n) (ha : a ∈ S) :
      (∑ x ∈ Q G S a, cost x a) ≤ 2 + 2 * charge G S a := by
    by_cases special : ∃ x ∈ Q G S a, weight G S x < 4 ∧ ¬ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
    · obtain ⟨x,hx,low,only⟩ := special
      have singleton : Q G S a = {x} := by
        ext y
        rw [mem_singleton]
        refine ⟨?_,fun h => h.symm ▸ hx⟩
        intro hy
        by_contra yx
        exact only (exact_shared free stable ha hx low hy (Ne.symm yx))
      rw [singleton, sum_singleton]
      simp only [cost, if_neg only]
      have lower := two_weight free stable ha hx
      by_cases small : weight G S x ≤ 2
      · obtain ⟨ma,old⟩ := old_block free stable ha hx
        have bound := weight_lower G S x
        have lone : ¬ Active G x a := by
          rintro ⟨_,z,xz,az⟩
          obtain ⟨b,mb,ba,ab,_⟩ := old z xz az
          apply only
          refine ⟨b,(mem_filter.mp mb).1,ba.symm,mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩⟩
          by_contra bad
          obtain ⟨c,mc,cb,miss,_⟩ := failed free mb bad
          have ca : c ≠ a := fun h => miss (h.symm ▸ ab.symm)
          have := (triple ma mb mc ba.symm ca.symm cb.symm).1
          omega
        have one : charge G S a = 1 := by
          unfold charge
          apply if_pos
          refine ⟨x,mem_compl.mp (mem_filter.mp hx).1,(mem_filter.mp ma).2,lone,?_⟩
          have := lone_lower ma lone
          have few : (S.filter (G.Adj x)).card ≤ 1 := by omega
          exact fun b hb xb => card_le_one.mp few b (mem_filter.mpr ⟨hb, xb⟩) a ma
        omega
      · omega
    · apply le_trans _ ((pivot_cost free stable ha).trans (Nat.le_add_right _ _))
      apply sum_le_sum
      intro x hx
      by_cases low : weight G S x < 4
      · have more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
          by_contra none
          exact special ⟨x,hx,low,none⟩
        simp only [cost, if_pos more, le_refl]
      · simp [cost, Nat.sub_eq_zero_of_le (le_of_not_gt low)]
  have total : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤
      2 * S.card + 2 * ∑ a ∈ S, charge G S a := by
    calc
      _ ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by rw [mul_sum]; exact sum_le_sum row
      _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
      _ ≤ ∑ a ∈ S, (2 + 2 * charge G S a) := by
        apply sum_le_sum
        intro a ha
        simpa only [Q, sum_filter, f] using col a ha
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, mul_comm S.card]
  have split : (∑ a ∈ S \ P, charge G S a) + (∑ a ∈ P, charge G S a) =
      ∑ a ∈ S, charge G S a := sum_sdiff sub
  have rest : (∑ a ∈ S \ P, charge G S a) ≤ S.card - P.card := by
    calc
      _ ≤ ∑ _a ∈ S \ P, (1 : ℕ) := by
        apply sum_le_sum
        intro a _
        unfold charge
        split <;> omega
      _ = _ := by simp [card_sdiff_of_subset sub]
  have := card_le_card sub
  omega

end Weighted151.P65

/- Partners for pure anchors in an equality star. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}
def Private (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s u : Fin n) : Prop :=
  u ∉ S ∧ G.Adj u s ∧ ¬ Active G u s ∧ ∀ b ∈ S, G.Adj u b → b = s
def Pure (G : SimpleGraph (Fin n)) (s : Fin n) : Prop := ∀ b, ¬ Active G s b
def Row (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s t x : Fin n) : Prop :=
  x ∉ S ∧ G.Adj x s ∧ G.Adj x t ∧
    ∀ b ∈ S, b ≠ s → b ≠ t → G.Adj x b → G.Adj t b
def Partner (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s t : Fin n) : Prop :=
  t ∈ S ∧ s ≠ t ∧ ∃ x, Row G S s t x
noncomputable def partners (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s : Fin n) :=
  S.filter (Partner G S s)
end Weighted151.P65

namespace Weighted151

open Finset SimpleGraph
open scoped Classical

theorem weighted_exact65 {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (free : Free G S) :
    4*n + (∑ x ∈ S, (univ.filter (Active G x)).card) + (∑ x ∈ S, (S.filter (G.Adj x)).card) +
      (∑ y ∈ Sᶜ, (weight G S y - 4)) = (∑ y ∈ Sᶜ, (4 - weight G S y)) +
        4*S.card + 2*(∑ x ∈ S, (univ.filter (G.Adj x)).card) := by
  have add (y : Fin n) :
      weight G S y + (S.filter (Active G y)).card = 2 * (S.filter (G.Adj y)).card := by
    have e : S.filter (Active G y) ⊆ S.filter (G.Adj y) := by
      intro z hz
      obtain ⟨h,a⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨h,a.1⟩
    have := card_le_card e
    unfold weight
    omega
  have mid : (∑ y ∈ S, weight G S y) = ∑ x ∈ S, (S.filter (G.Adj x)).card := by
    refine sum_congr rfl ?_
    intro x hx
    have eq : S.filter (Active G x) = S.filter (G.Adj x) := by
      ext z
      simp only [mem_filter]
      exact ⟨fun ⟨a,b⟩ => ⟨a,b.1⟩,fun ⟨a,b⟩ => ⟨a,internal_active G S free hx a b⟩⟩
    have e := add x
    rw [eq] at e
    omega
  have sy (x y : Fin n) : Active G x y ↔ Active G y x :=
    ⟨fun ⟨h,z,a,b⟩ => ⟨h.symm,z,b,a⟩,fun ⟨h,z,a,b⟩ => ⟨h.symm,z,b,a⟩⟩
  have swap (R : Fin n → Fin n → Prop) [DecidableRel R] (sym : ∀ a b, R a b ↔ R b a) :
      (∑ y, (S.filter (R y)).card) = ∑ x ∈ S, (univ.filter (R x)).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [sym]
  have tot := sum_congr (s₁ := univ) rfl (fun y _ => add y)
  rw [sum_add_distrib,← mul_sum,swap (Active G) sy,swap G.Adj G.adj_comm,
      ← sum_add_sum_compl S (weight G S),mid] at tot
  have diff (y : Fin n) : weight G S y + (4 - weight G S y) =
      4 + (weight G S y - 4) := by omega
  have bal := sum_congr (s₁ := Sᶜ) rfl (fun y _ => diff y)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_compl,Fintype.card_fin] at bal
  have h := card_le_univ S
  rw [Fintype.card_fin] at h
  omega

end Weighted151

/- A free set which cannot grow by one vertex, under a global bound one larger. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y z a c : Fin n}

/-- Adjacent replacements with a common remaining contact missing the pivot. -/
def together (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) :
    SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∧ ∃ c ∈ S.erase a, ¬ G.Adj a c ∧ G.Adj x c ∧ G.Adj y c
  symm := ⟨fun _ _ ⟨h,c,hc,ac,xc,yc⟩ => ⟨h.symm,c,hc,ac,yc,xc⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- A contact missing the pivot forces a third neighbour whenever two
replacements meet. It is then the only possible common remaining contact. -/
lemma contact (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (hy : y ∈ Q G S a) (xy : G.Adj x y)
    (low : weight G S x ≤ 3) (hc : c ∈ S.erase a) (ac : ¬ G.Adj a c) (xc : G.Adj x c) :
    3 ≤ weight G S x ∧
      ∀ d ∈ S.erase a, G.Adj x d → (¬ G.Adj a d ∨ G.Adj y d) → d = c := by
  obtain ⟨ma,old⟩ := old_block_add free maxi ha hx
  have ya := (mem_filter.mp (old_block_add free maxi ha hy).1).2
  obtain ⟨b,mb,ba,ab,yb⟩ := old y xy ya.symm
  obtain ⟨ca,cs⟩ := mem_erase.mp hc
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  have mc : c ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨cs,xc⟩
  obtain ⟨size,cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have lower := weight_lower G S x
  refine ⟨size.trans lower, ?_⟩
  intro d hd xd alt
  obtain ⟨da,ds⟩ := mem_erase.mp hd
  have db : d ≠ b := by
    rintro rfl
    exact alt.elim (fun h => h ab) yb
  exact ((cover (lower.trans low) d (mem_filter.mpr ⟨ds,xd⟩)).resolve_left da).resolve_left db

/-- A free choice in the auxiliary graph may be combined with every
lighter replacement. -/
lemma combine (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    {W T R : Finset (Fin n)} (good : Block151.Free (together G S a) W T)
    (useR : ∀ x ∈ R, x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ T)) :
    Free G (S.erase a ∪ R) := by
  intro t ht sub
  have out (u : Fin n) (h : u ∈ R) : u ∉ S :=
    mem_compl.mp (mem_filter.mp (useR u h).1).1
  obtain ⟨x,xt,xr⟩ : ∃ x ∈ t, x ∈ R := by
    by_contra! none
    exact free t ht (fun u hu => mem_of_mem_erase ((mem_union.mp (sub hu)).resolve_right (none u hu)))
  obtain ⟨y,yt,yr,xy⟩ : ∃ y ∈ t, y ∈ R ∧ x ≠ y := by
    by_contra! none
    apply (mem_filter.mp (useR x xr).1).2 t ht
    intro y hy
    rcases mem_union.mp (sub hy) with h|h
    · exact mem_insert_of_mem h
    exact mem_insert.mpr (.inl (none y hy h).symm)
  obtain ⟨c,ct,ac⟩ := misses ht a
  have hc : c ∈ S.erase a := by
    apply (mem_union.mp (sub ct)).resolve_right
    intro cr
    exact ac (mem_filter.mp (old_block_add free maxi ha (useR c cr).1).1).2.symm
  let U := t ∩ R
  have xu : x ∈ U := mem_inter.mpr ⟨xt,xr⟩
  have yu : y ∈ U := mem_inter.mpr ⟨yt,yr⟩
  have sz : 1 < U.card := one_lt_card.mpr ⟨x,xu,y,yu,xy⟩
  have near (u : Fin n) (hu : u ∈ U) : G.Adj u c :=
    ht.1.1 (mem_inter.mp hu).1 ct (fun e => out _ (mem_inter.mp hu).2 (e.symm ▸ mem_of_mem_erase hc))
  have adj (u : Fin n) (hu : u ∈ U) (v : Fin n) (hv : v ∈ U) (ne : u ≠ v) : G.Adj u v :=
    ht.1.1 (mem_inter.mp hu).1 (mem_inter.mp hv).1 ne
  have inside : U ⊆ T := by
    intro u hu
    obtain ⟨v,hv,vu⟩ := exists_mem_ne sz u
    obtain ⟨hq,low,take⟩ := useR u (mem_inter.mp hu).2
    exact take (contact free maxi ha hq (useR v (mem_inter.mp hv).2).1
      (adj u hu v hv vu.symm) low hc ac (near u hu)).1
  have clique : (together G S a).IsClique (U : Set (Fin n)) :=
    fun u hu v hv ne => ⟨adj u hu v hv ne,c,hc,ac,near u hu,near v hv⟩
  obtain ⟨z,_,hits⟩ := good.2 U inside clique sz
  have uniq := (contact free maxi ha (useR x xr).1 (useR y yr).1
    (adj x xu y yu xy) (useR x xr).2.1 hc ac (near x xu)).2
  obtain ⟨_,d,hd,ad,zd,xd⟩ := hits x xu
  have zc : G.Adj z c := (uniq d hd xd (.inl ad)) ▸ zd
  obtain ⟨w,wt,zw⟩ := misses ht z
  apply zw
  rcases mem_union.mp (sub wt) with hw|hw
  · have ne (u : Fin n) (hu : u ∈ R) : u ≠ w :=
      fun e => out u hu (e.symm ▸ mem_of_mem_erase hw)
    rw [uniq w hw (ht.1.1 xt wt (ne x xr)) (.inr (ht.1.1 yt wt (ne y yr)))]
    exact zc
  exact (hits w (mem_inter.mpr ⟨wt,hw⟩)).1

/-- A pivot can cover at most five units of deficiency. -/
lemma slack_cost (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (cap : ∀ T, Free G T → T.card ≤ S.card + 1) (ha : a ∈ S) :
    ∑ x ∈ Q G S a, (4 - weight G S x) ≤ 5 := by
  let C := (Q G S a).filter fun x => weight G S x = 2
  let W := (Q G S a).filter fun x => weight G S x = 3
  obtain ⟨T,good,pos,two,three,_⟩ := Block151.small (together G S a) W
  have useR (x : Fin n) (hx : x ∈ C ∪ T) :
      x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ T) := by
    rcases mem_union.mp hx with h | h
    · obtain ⟨hq,e⟩ := mem_filter.mp h
      exact ⟨hq,by omega,fun t => by omega⟩
    obtain ⟨hq,e⟩ := mem_filter.mp (good.1 h)
    exact ⟨hq,by omega,fun _ => h⟩
  have sep : Disjoint (S.erase a) (C ∪ T) := by
    refine disjoint_left.mpr ?_
    intro x xs hx
    exact mem_compl.mp (mem_filter.mp (useR x hx).1).1 (mem_of_mem_erase xs)
  have apart : Disjoint C T := by
    refine disjoint_left.mpr ?_
    intro x xc xt
    have := (mem_filter.mp xc).2
    have := (mem_filter.mp (good.1 xt)).2
    omega
  have size := cap _ (combine free maxi ha good useR)
  rw [card_union_of_disjoint sep,card_union_of_disjoint apart,card_erase_of_mem ha] at size
  have enough : C.card * 2 + W.card ≤ 5 := by omega
  calc
    ∑ x ∈ Q G S a, (4 - weight G S x)
        = ∑ x ∈ Q G S a, ((if weight G S x = 2 then 2 else 0) +
            if weight G S x = 3 then 1 else 0) := by
          refine sum_congr rfl ?_
          intro x hx
          have := two_weight_add free maxi ha hx
          split_ifs <;> omega
    _ = C.card * 2 + W.card := by
      rw [sum_add_distrib,← sum_filter,← sum_filter]
      simp only [sum_const,smul_eq_mul,mul_one,C,W]
    _ ≤ 5 := enough

/-- Total deficiency for an inclusion-maximal free set at most one short of
the largest free set. -/
lemma slack (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (cap : ∀ T, Free G T → T.card ≤ S.card + 1) :
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ 5 * S.card := by
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then 4 - weight G S x else 0
  calc
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by
      apply sum_le_sum
      intro x hx
      by_cases low : weight G S x < 4
      · obtain ⟨a,ha,rep⟩ := replace free (maxi x (mem_compl.mp hx)) low
        have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa [f, rep] using le
      · exact (Nat.sub_eq_zero_of_le (le_of_not_gt low)).le.trans (Nat.zero_le _)
    _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
    _ ≤ ∑ _a ∈ S, 5 := by
      apply sum_le_sum
      intro a ha
      simpa only [Q, sum_filter, f] using slack_cost free maxi cap ha
    _ = 5 * S.card := by simp [mul_comm]

end Weighted151.P65

/- Divide the deficit of a replacement between its possible pivots. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {a x y : Fin n}

/-- A light replacement incident to an auxiliary edge has weight three
and an alternative pivot. -/
lemma second_pivot (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (ha : a ∈ S) (hx : x ∈ Q G S a) (low : weight G S x ≤ 3) (hy : y ∈ Q G S a)
    (adj : (together G S a).Adj x y) :
    weight G S x = 3 ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
  obtain ⟨xy,c,hc,ac,xc,_⟩ := adj
  obtain ⟨ma,old⟩ := old_block_add free maxi ha hx
  have ya := (mem_filter.mp (old_block_add free maxi ha hy).1).2
  obtain ⟨b,mb,ba,ab,_⟩ := old y xy ya.symm
  obtain ⟨ca,cs⟩ := mem_erase.mp hc
  have mc : c ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨cs,xc⟩
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo, cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have all := cover ((weight_lower G S x).trans (by omega))
  refine ⟨Nat.le_antisymm low (lo.trans (weight_lower G S x)), b, (mem_filter.mp mb).1, ba.symm,
    mem_filter.mpr ⟨(mem_filter.mp hx).1, ?_⟩⟩
  by_contra bad
  obtain ⟨d,md,db,miss,more⟩ := failed free mb bad
  have dc : d = c := ((all d md).resolve_left
    (fun h => miss (h.symm ▸ ab.symm))).resolve_left db
  have active : Active G x d := by
    by_contra lone
    have := lone_lower md lone
    omega
  obtain ⟨e,me,eb,de⟩ := more active
  have ea : e = a := (all e me).resolve_right (fun h =>
    de.ne (dc.trans (h.resolve_left eb).symm))
  subst d
  subst e
  exact ac de.symm


/-- The extra vertices in C are isolated among the selected vertices. -/
lemma add_isolated {H : SimpleGraph (Fin n)} {C W T : Finset (Fin n)}
    (good : Block151.Free H W T)
    (no : ∀ x ∈ C, ∀ y ∈ C ∪ T, ¬ H.Adj x y) :
    Block151.Free H (C ∪ W) (C ∪ T) := by
  refine ⟨union_subset_union (Subset.refl _) good.1, ?_⟩
  intro U sub cl sz
  have inside : U ⊆ T := by
    intro x xu
    apply (mem_union.mp (sub xu)).resolve_left
    intro xc
    obtain ⟨y,yu,yx⟩ := exists_mem_ne sz x
    exact no x xc y (sub yu) (cl xu yu yx.symm)
  obtain ⟨z,zw,hits⟩ := good.2 U inside cl sz
  exact ⟨z,mem_union_right _ zw,hits⟩

/-- With slack at most two, the deficit per pivot is bounded by twice
the size of a largest allowed collection of simultaneous replacements. -/
lemma split_slack {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (h : ℕ) (small : h ≤ 2)
    (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (cap : ∀ T, Free G T → T.card ≤ S.card + h) :
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ (2*(h+1)) * S.card := by
  let cost := fun (x a : Fin n) =>
    if ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b then 4 - weight G S x else 2 * (4 - weight G S x)
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then cost x a else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      2 * (4 - weight G S x) ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (maxi x (mem_compl.mp hx)) low
      by_cases more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
      · obtain ⟨b,hb,ab,xb⟩ := more
        have pair : ({a,b} : Finset (Fin n)) ⊆ S :=
          insert_subset ha (singleton_subset_iff.mpr hb)
        apply le_trans _ (sum_le_sum_of_subset pair (f := f x))
        rw [sum_pair ab]
        have lo (u : Fin n) : 4 - weight G S x ≤ cost x u := by
          unfold cost
          split <;> omega
        simp only [f, if_pos rep, if_pos (mem_filter.mp xb).2]
        rw [two_mul]
        exact Nat.add_le_add (lo a) (lo b)
      · have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa only [f, if_pos rep, cost, if_neg more] using le
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt low),mul_zero]
      exact Nat.zero_le _

  have col (a : Fin n) (ha : a ∈ S) : (∑ x ∈ Q G S a, cost x a) ≤ 4 * (h+1) := by
    let both := fun x => weight G S x = 3 ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
    let C := (Q G S a).filter fun x => weight G S x ≤ 3 ∧ ¬ both x
    let W := (Q G S a).filter both
    obtain ⟨T,good,pos,two,three,four⟩ := Block151.small (together G S a) W
    have usable (x : Fin n) (hx : x ∈ C ∪ T) : x ∈ Q G S a ∧ weight G S x ≤ 3 := by
      rcases mem_union.mp hx with h | h
      · obtain ⟨hq,lo,_⟩ := mem_filter.mp h
        exact ⟨hq,lo⟩
      obtain ⟨hq,eq,_⟩ := mem_filter.mp (good.1 h)
      exact ⟨hq,eq.le⟩
    have no (x : Fin n) (hx : x ∈ C) (y : Fin n) (hy : y ∈ C ∪ T) :
        ¬ (together G S a).Adj x y := by
      obtain ⟨hq,lo,none⟩ := mem_filter.mp hx
      exact fun adj => none (second_pivot free maxi ha hq lo (usable y hy).1 adj)
    have useR (x : Fin n) (hx : x ∈ C ∪ T) :
        x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ C ∪ T) :=
      ⟨(usable x hx).1,(usable x hx).2,fun _ => hx⟩
    have sep : Disjoint (S.erase a) (C ∪ T) := by
      refine disjoint_left.mpr ?_
      intro x xs hx
      exact mem_compl.mp (mem_filter.mp (usable x hx).1).1 (mem_of_mem_erase xs)
    have apart : Disjoint C T := by
      refine disjoint_left.mpr ?_
      intro x xc xt
      exact (mem_filter.mp xc).2.2 (mem_filter.mp (good.1 xt)).2
    have size := cap _ (combine free maxi ha (add_isolated good no) useR)
    rw [card_union_of_disjoint sep,card_union_of_disjoint apart,card_erase_of_mem ha] at size
    have enough : C.card * 4 + W.card ≤ 4 * (h+1) := by omega
    calc
      (∑ x ∈ Q G S a, cost x a) ≤ ∑ x ∈ Q G S a,
          ((if weight G S x ≤ 3 ∧ ¬ both x then 4 else 0) +
            if both x then 1 else 0) := by
        apply sum_le_sum
        intro x hx
        have lower := two_weight_add free maxi ha hx
        by_cases m : both x
        · have e := m.1
          simp only [cost,if_pos m.2,if_pos m]
          omega
        by_cases light : weight G S x ≤ 3
        · rw [if_pos (And.intro light m)]
          unfold cost
          split <;> omega
        · have e : 4 - weight G S x = 0 := by omega
          simp [cost,e]
      _ = C.card * 4 + W.card := by
        rw [sum_add_distrib,← sum_filter,← sum_filter]
        simp only [sum_const,smul_eq_mul,mul_one,C,W]
      _ ≤ 4 * (h+1) := enough
  have total : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤ 2 * ((2*(h+1)) * S.card) := by
    calc
      _ ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by rw [mul_sum]; exact sum_le_sum row
      _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
      _ ≤ ∑ _a ∈ S, 4 * (h+1) := by
        apply sum_le_sum
        intro a ha
        simpa only [Q, sum_filter, f] using col a ha
      _ = _ := by rw [sum_const,smul_eq_mul]; ring
  omega

end Weighted151.P65

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

lemma priv_Q {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (s u : Fin n) (priv : Private G S s u) : u ∈ Q G S s := by
  refine mem_filter.mpr ⟨mem_compl.mpr priv.1,?_⟩
  by_contra bad
  obtain ⟨T,ht,sub,ut⟩ := blocked free (erase_subset _ _) bad
  obtain ⟨b,bt,bu⟩ := exists_mem_ne ht.2 u
  obtain ⟨bs,hb⟩ := mem_erase.mp ((mem_insert.mp (sub bt)).resolve_left bu)
  exact bs (priv.2.2.2 b hb (ht.1.1 ut bt bu.symm))

end Weighted151.P65

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {a b : Fin n}

private lemma link_pair (ab : ¬ G.Adj a b) :
    G.IsIndepSet (({a,b} : Finset (Fin n)) : Set (Fin n)) := by
  intro x hx y hy _ xy
  simp only [mem_coe,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact G.irrefl xy | exact ab xy | exact ab xy.symm

/-- In a nonempty link with no isolated vertices, either a vertex sees
everything else, or the link can be split into two independent sets. -/
private lemma link_four (few : A.card ≤ 4)
    (active : ∀ x ∈ A, ∃ y ∈ A, G.Adj x y) :
    ∃ B ⊆ A, G.IsIndepSet (B : Set (Fin n)) ∧
      (G.IsIndepSet ((A \ B : Finset (Fin n)) : Set (Fin n)) ∨
       ∃ z ∈ B, ∀ y ∈ A \ B, G.Adj z y) := by
  by_cases universal : ∃ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y
  · obtain ⟨x,hx,all⟩ := universal
    refine ⟨{x},singleton_subset_iff.mpr hx,?_,Or.inr ⟨x,mem_singleton_self _,?_⟩⟩
    · intro y hy z hz yz
      exact (yz ((mem_singleton.mp hy).trans (mem_singleton.mp hz).symm)).elim
    · intro y hy
      obtain ⟨m,h⟩ := mem_sdiff.mp hy
      exact all y m fun e => h (mem_singleton.mpr e.symm)
  obtain empty | ⟨a,ha⟩ := A.eq_empty_or_nonempty
  · subst A
    exact ⟨∅,Subset.refl _,by simp,Or.inl (by simp)⟩
  obtain ⟨b,hb,ab,miss⟩ : ∃ b ∈ A, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra! none
    exact universal ⟨a,ha,none⟩
  let R := A \ {a,b}
  have pair : ({a,b} : Finset (Fin n)) ⊆ A :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  have short : R.card ≤ 2 := by
    unfold R
    rw [card_sdiff_of_subset pair, card_pair ab]
    omega
  by_cases edge : ∃ e ∈ R, ∃ f ∈ R, G.Adj e f
  swap
  · refine ⟨{a,b},pair,link_pair miss,Or.inl ?_⟩
    exact fun {e} he {f} hf _ ef => edge ⟨e,he,f,hf,ef⟩
  obtain ⟨e,he,f,hf,ef⟩ := edge
  have two {x y : Fin n} (hx : x ∈ R) (hy : y ∈ R) (xy : G.Adj x y) :
      R = {x,y} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
    rwa [card_pair xy.ne]
  obtain ⟨c,hc,ac⟩ := active a ha
  have cr : c ∈ R := mem_sdiff.mpr ⟨hc,by
    rw [mem_insert,mem_singleton]
    exact fun h => h.elim ac.ne.symm (fun h => miss (h ▸ ac))⟩
  obtain ⟨d,dr,cd⟩ : ∃ d ∈ R, G.Adj c d := by
    have cc := cr
    rw [two he hf ef,mem_insert,mem_singleton] at cc
    rcases cc with h | h
    · exact ⟨f,hf,h.symm ▸ ef⟩
    · exact ⟨e,he,h.symm ▸ ef.symm⟩
  have hd := (mem_sdiff.mp dr).1
  have all (z : Fin n) (hz : z ∈ A) : z = a ∨ z = b ∨ z = c ∨ z = d := by
    by_cases h : z ∈ ({a,b} : Finset (Fin n))
    · rcases mem_insert.mp h with h | h
      · exact .inl h
      · exact .inr (.inl (mem_singleton.mp h))
    have zr : z ∈ R := mem_sdiff.mpr ⟨hz,h⟩
    rw [two cr dr cd,mem_insert,mem_singleton] at zr
    exact .inr (.inr zr)
  have bc : ¬ G.Adj b c := by
    intro bc
    apply universal
    refine ⟨c,hc,?_⟩
    intro z hz cz
    rcases all z hz with rfl | rfl | rfl | rfl
    · exact ac.symm
    · exact bc.symm
    · exact (cz rfl).elim
    · exact cd
  have bd : G.Adj b d := by
    obtain ⟨z,hz,bz⟩ := active b hb
    rcases all z hz with rfl | rfl | rfl | rfl
    · exact (miss bz.symm).elim
    · exact (G.irrefl bz).elim
    · exact (bc bz).elim
    · exact bz
  have ad : ¬ G.Adj a d := by
    intro ad
    apply universal
    refine ⟨d,hd,?_⟩
    intro z hz dz
    rcases all z hz with rfl | rfl | rfl | rfl
    · exact ad.symm
    · exact bd.symm
    · exact cd.symm
    · exact (dz rfl).elim
  refine ⟨{a,d},insert_subset ha (singleton_subset_iff.mpr hd),link_pair ad,Or.inl ?_⟩
  have rest : A \ {a,d} ⊆ ({b,c} : Finset (Fin n)) := by
    intro z hz
    obtain ⟨m,h⟩ := mem_sdiff.mp hz
    simp only [mem_insert,mem_singleton] at h ⊢
    rcases all z m with h' | h' | h' | h'
    · exact (h (.inl h')).elim
    · exact .inl h'
    · exact .inr h'
    · exact (h (.inr h')).elim
  exact fun {_} hx {_} hy h => link_pair bc (rest hx) (rest hy) h

/-- At most four active neighbours suffice for a local independent transversal.
Include all lone neighbours together with the side selected in the active link. -/
lemma small_active (G : SimpleGraph (Fin n)) (v : Fin n)
    (few : (univ.filter (Active G v)).card ≤ 4) :
    ∃ I : Finset (Fin n), I ⊆ univ.filter (G.Adj v) ∧
      G.IsIndepSet (I : Set (Fin n)) ∧
      ∀ t, G.IsBigMaximalClique t → v ∈ t → (t ∩ I).Nonempty := by
  let A := univ.filter (Active G v)
  have active (x : Fin n) (hx : x ∈ A) : ∃ y ∈ A, G.Adj x y := by
    obtain ⟨vx,y,vy,xy⟩ := (mem_filter.mp hx).2
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,vy,x,vx,xy.symm⟩,xy⟩
  obtain ⟨B,sub,ind,split⟩ := link_four few active
  let I := (univ.filter (G.Adj v)) \ (A \ B)
  have both {x y : Fin n} (hx : x ∈ I) (hy : y ∈ I) (xy : G.Adj x y) : x ∈ B := by
    obtain ⟨mx,nx⟩ := mem_sdiff.mp hx
    have vx := (mem_filter.mp mx).2
    have vy := (mem_filter.mp (mem_sdiff.mp hy).1).2
    by_contra out
    exact nx (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,vx,y,vy,xy⟩,out⟩)
  refine ⟨I,sdiff_subset,?_,?_⟩
  · intro x hx y hy ne xy
    exact ind (both hx hy xy) (both hy hx xy.symm) ne xy
  intro t ht vt
  by_contra miss
  have rest {z : Fin n} (hz : z ∈ t) (zv : z ≠ v) : z ∈ A \ B := by
    by_contra no
    have vz := ht.1.1 vt hz zv.symm
    exact miss ⟨z,mem_inter.mpr ⟨hz,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,vz⟩,no⟩⟩⟩
  rcases split with other | ⟨z,hz,all⟩
  · obtain ⟨x,hx,xv⟩ := exists_mem_ne (show 1 < t.card from ht.2) v
    have xr := rest hx xv
    obtain ⟨_,z,vz,xz⟩ := (mem_filter.mp (mem_sdiff.mp xr).1).2
    obtain ⟨y,hy,zy⟩ := LocalFacts151.escapes_neighbor G z t ht
    have yv : y ≠ v := fun e => zy (e.symm ▸ vz.symm)
    have xy : x ≠ y := fun e => zy (e ▸ xz.symm)
    exact other xr (rest hy yv) xy (ht.1.1 hx hy xy)
  · have vz := (mem_filter.mp (sub hz)).2.1
    obtain ⟨y,hy,zy⟩ := LocalFacts151.escapes_neighbor G z t ht
    have yv : y ≠ v := fun e => zy (e.symm ▸ vz.symm)
    exact zy (all y (rest hy yv))

end Weighted151.P65

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

def Row62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (s t x : Fin n) : Prop :=
  x ≠ v ∧ x ∉ S ∧ x ∉ Q G S s ∧ G.Adj x s ∧ G.Adj x t ∧
    ((¬ Active G x t ∧ (∃ A : Finset (Fin n), A.card ≤ 1 ∧
      ∀ b ∈ S, b ≠ s → b ≠ t → G.Adj x b → b ∈ A ∧ Active G x b)) ∨
      (∀ b ∈ S, b ≠ s → b ≠ t → G.Adj x b → G.Adj t b))

def Partner62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (s t : Fin n) : Prop :=
  t ∈ S ∧ s ≠ t ∧ ∃ x, Row62 G v S s t x

noncomputable def partners62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (s : Fin n) :=
  S.filter (Partner62 G v S s)

noncomputable def skipped62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (s : Fin n) :=
  univ.filter fun x => G.Adj s x ∧ x ∉ S ∧ x ≠ v ∧ 5 ≤ weight G S x ∧
    ¬ (weight G S x = 5 ∧ ∃ b ∈ S, b ≠ s ∧ G.Adj x b ∧ ¬ Active G x b)

end Weighted151.P65

/- Sharpen the pivot budget by retaining empty and low-cost columns.
The estimate works even when S minus P contains non-pure vertices. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- A good anchor has at least one replacement of weight at most three. -/
def Good (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) : Prop :=
  ∃ x ∈ Q G S a, weight G S x ≤ 3

/-- An active light replacement that has a contact missing its anchor has
weight three and can replace a second anchor. -/
private lemma second62 {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x a c : Fin n} (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (low : weight G S x ≤ 3) (act : Active G x a)
    (hc : c ∈ S) (ca : c ≠ a) (xc : G.Adj x c) (ac : ¬ G.Adj a c) :
    3 ≤ weight G S x ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
  obtain ⟨ma,old⟩ := old_block free stable ha hx
  obtain ⟨_,z,xz,az⟩ := act
  obtain ⟨b,mb,ba,ab,_⟩ := old z xz az
  have mc : c ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hc,xc⟩
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo,cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have all := cover ((weight_lower G S x).trans low)
  refine ⟨lo.trans (weight_lower G S x),b,(mem_filter.mp mb).1,ba.symm,
    mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩⟩
  by_contra bad
  obtain ⟨d,md,db,miss,more⟩ := failed free mb bad
  have dc : d = c := ((all d md).resolve_left
    (fun h => miss (h.symm ▸ ab.symm))).resolve_left db
  have active : Active G x d := by
    by_contra lone
    have := lone_lower md lone
    omega
  obtain ⟨e,me,eb,de⟩ := more active
  have ea : e = a := (all e me).resolve_right (fun h =>
    de.ne (dc.trans (h.resolve_left eb).symm))
  subst d
  subst e
  exact ac de.symm

/-- Count missed contributions at all anchors, separating the extra
allowance on S minus P. At equality every singleton replacement in P
is light and harmless. -/
lemma save62 (G : SimpleGraph (Fin n)) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (sub : P ⊆ S) :
    let L := S \ P
    let D := (∑ x ∈ Sᶜ, (4 - weight G S x)) + P.card +
      2 * (L.filter fun a => ¬ Good G S a).card +
      (L.filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card +
      (P.filter fun a => Weighted151.P65.Q G S a = ∅).card
    let B := 2 * S.card + ∑ a ∈ P, charge G S a
    D ≤ B ∧ (B ≤ D → ∀ a ∈ P, ∀ x, Q G S a = {x} →
      weight G S x ≤ 3 ∧
      (¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b)) := by
  intro L D B
  let cost := fun (x a : Fin n) =>
    if ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b then 4 - weight G S x else 2 * (4 - weight G S x)
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then cost x a else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      2 * (4 - weight G S x) ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (stable.1 x (mem_compl.mp hx)) low
      by_cases more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
      · obtain ⟨b,hb,ab,xb⟩ := more
        have pair : ({a,b} : Finset (Fin n)) ⊆ S :=
          insert_subset ha (singleton_subset_iff.mpr hb)
        apply le_trans _ (sum_le_sum_of_subset pair (f := f x))
        rw [sum_pair ab]
        have lo (u : Fin n) : 4 - weight G S x ≤ cost x u := by
          unfold cost
          split <;> omega
        simp only [f, if_pos rep, if_pos (mem_filter.mp xb).2]
        rw [two_mul]
        exact Nat.add_le_add (lo a) (lo b)
      · have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa only [f, if_pos rep, cost, if_neg more] using le
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt low),mul_zero]
      exact Nat.zero_le _
  have col (a : Fin n) (ha : a ∈ S) :
      (∑ x ∈ Q G S a, cost x a) ≤ 2 + 2 * charge G S a := by
    by_cases special : ∃ x ∈ Q G S a, weight G S x < 4 ∧ ¬ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
    · obtain ⟨x,hx,low,only⟩ := special
      have singleton : Q G S a = {x} := by
        ext y
        rw [mem_singleton]
        refine ⟨?_,fun h => h.symm ▸ hx⟩
        intro hy
        by_contra yx
        exact only (exact_shared free stable ha hx low hy (Ne.symm yx))
      rw [singleton, sum_singleton]
      simp only [cost, if_neg only]
      have lower := two_weight free stable ha hx
      by_cases small : weight G S x ≤ 2
      · obtain ⟨ma,old⟩ := old_block free stable ha hx
        have bound := weight_lower G S x
        have lone : ¬ Active G x a := by
          rintro ⟨_,z,xz,az⟩
          obtain ⟨b,mb,ba,ab,_⟩ := old z xz az
          apply only
          refine ⟨b,(mem_filter.mp mb).1,ba.symm,mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩⟩
          by_contra bad
          obtain ⟨c,mc,cb,miss,_⟩ := failed free mb bad
          have ca : c ≠ a := fun h => miss (h.symm ▸ ab.symm)
          have := (triple ma mb mc ba.symm ca.symm cb.symm).1
          omega
        have one : charge G S a = 1 := by
          unfold charge
          apply if_pos
          refine ⟨x,mem_compl.mp (mem_filter.mp hx).1,(mem_filter.mp ma).2,lone,?_⟩
          have := lone_lower ma lone
          have few : (S.filter (G.Adj x)).card ≤ 1 := by omega
          exact fun b hb xb => card_le_one.mp few b (mem_filter.mpr ⟨hb, xb⟩) a ma
        omega
      · omega
    · apply le_trans _ ((pivot_cost free stable ha).trans (Nat.le_add_right _ _))
      apply sum_le_sum
      intro x hx
      by_cases low : weight G S x < 4
      · have more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
          by_contra none
          exact special ⟨x,hx,low,none⟩
        simp only [cost, if_pos more, le_refl]
      · simp [cost, Nat.sub_eq_zero_of_le (le_of_not_gt low)]
  let pay := fun a => ∑ x ∈ Q G S a, cost x a
  have lower : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤ ∑ a ∈ S, pay a := by
    rw [mul_sum]
    simpa only [pay, Q, sum_filter, f] using (sum_le_sum row).trans_eq sum_comm
  have onP (a : Fin n) (ha : a ∈ P) :
      pay a + (if Q G S a = ∅ then 2 else 0) ≤ 2 + 2 * charge G S a := by
    split
    next empty => simp [pay, empty]
    next => simpa only [add_zero] using col a (sub ha)
  have onL (a : Fin n) (ha : a ∈ L) :
      pay a + (if ¬ Good G S a then 4 else 0) +
        (if Good G S a ∧ ¬ ∃ u, Private G S a u then 2 else 0) ≤ 4 := by
    by_cases good : Good G S a
    · have upper : pay a ≤ 2 + 2 * charge G S a := col a (mem_sdiff.mp ha).1
      by_cases mate : ∃ u, Private G S a u
      · have one : charge G S a = 1 := if_pos (show ∃ y ∉ S, G.Adj y a ∧ ¬ Active G y a ∧
            ∀ b ∈ S, G.Adj y b → b = a from mate)
        simp only [good, mate, not_true_eq_false, and_false, if_false]
        omega
      · have zero : charge G S a = 0 := by
          apply if_neg
          exact fun ⟨u,h⟩ => mate ⟨u,h⟩
        simp only [good, mate, not_true_eq_false, not_false_eq_true, and_self, if_true, if_false]
        omega
    · have zero : pay a = 0 := by
        apply sum_eq_zero
        intro x hx
        have high : 4 ≤ weight G S x := by
          by_contra h
          exact good ⟨x,hx,by omega⟩
        simp [cost,Nat.sub_eq_zero_of_le high]
      simp [good,zero]
  have lsum := sum_le_sum onL
  have psum := sum_le_sum onP
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← mul_sum] at lsum psum
  have split : (∑ a ∈ L, pay a) + (∑ a ∈ P, pay a) = ∑ a ∈ S, pay a := sum_sdiff sub
  have cards : L.card + P.card = S.card := card_sdiff_add_card_eq_card sub
  constructor
  · unfold D B
    omega
  intro eq a ha x single
  have enough : 2 ≤ pay a := by
    by_contra low
    have strict : pay a + (if Q G S a = ∅ then 2 else 0) < 2 + 2 * charge G S a := by
      rw [if_neg (by simp [single])]
      omega
    have total := sum_lt_sum onP ⟨a,ha,strict⟩
    simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← mul_sum] at total
    unfold D B at eq
    omega
  unfold pay at enough
  rw [single, sum_singleton] at enough
  have low : weight G S x ≤ 3 := by
    unfold cost at enough
    split at enough <;> omega
  refine ⟨low,?_⟩
  by_cases act : Active G x a
  swap
  · exact Or.inl act
  right
  intro b hb ba xb
  by_contra ab
  have hx : x ∈ Q G S a := by simp [single]
  obtain ⟨high,more⟩ := second62 free stable (sub ha) hx low act hb ba xb ab
  simp only [cost, if_pos more] at enough
  omega

end Weighted151.P65

/- Counting partners for a pure anchor with any replacement. Rows with
two lone contacts are retained up to weight five. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    {s t u v x y : Fin n}

private lemma separates62 (pure : Pure G s) (xs : G.Adj x s) (ys : G.Adj y s) :
    ¬ G.Adj x y := fun xy => pure x ⟨xs.symm, y, ys.symm, xy⟩

/-- Two lone contacts consume four units of weight. At most one more
contact survives, and that one must be active. -/
private lemma residual62 (ms : s ∈ S.filter (G.Adj x)) (mt : t ∈ S.filter (G.Adj x))
    (st : s ≠ t) (ls : ¬ Active G x s) (lt : ¬ Active G x t) (low : weight G S x ≤ 5) :
    ∃ A : Finset (Fin n), A.card ≤ 1 ∧
      ∀ b ∈ S, b ≠ s → b ≠ t → G.Adj x b → b ∈ A ∧ Active G x b := by
  let C := S.filter (G.Adj x)
  let A := S.filter (Active G x)
  have sub : ({s,t} : Finset (Fin n)) ⊆ C :=
    insert_subset ms (singleton_subset_iff.mpr mt)
  have incl : A ⊆ C \ {s,t} := by
    intro z hz
    obtain ⟨h,az⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,az.1⟩,?_⟩
    rw [mem_insert,mem_singleton]
    exact fun h => h.elim (fun e => ls (e ▸ az)) (fun e => lt (e ▸ az))
  have hi := card_le_card incl
  have count := card_sdiff_add_card_eq_card sub
  rw [card_pair st] at count
  change 2*C.card - A.card ≤ 5 at low
  refine ⟨A,by omega,?_⟩
  intro b hb bs bt xb
  have left : b ∈ C \ {s,t} := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb,xb⟩, by simp [bs,bt]⟩
  have pos := card_pos.mpr ⟨_,left⟩
  have eq : A = C \ {s,t} := eq_of_subset_of_card_le incl (by omega)
  have mem : b ∈ A := eq.symm ▸ left
  exact ⟨mem,(mem_filter.mp mem).2⟩

private lemma find_partner62 (free : Free G S) (stable : Stable G S)
    (hs : s ∈ S) (pure : Pure G s) (mate : u ∈ Q G S s)
    (xv : x ≠ v) (hx : x ∉ S) (xs : G.Adj x s) (xu : x ≠ u)
    (kept : x ∉ skipped62 G v S s) :
    ∃ t ∈ partners62 G v S s, Row62 G v S s t x := by
  have us := (mem_filter.mp (old_block free stable hs mate).1).2
  have no : x ∉ Q G S s := fun rep =>
    separates62 pure xs us (joined stable hs rep mate xu).1
  have ms : s ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hs,xs⟩
  have lone : ¬ Active G x s := by
    rintro ⟨_,z,xz,sz⟩
    exact pure x ⟨xs.symm,z,sz,xz⟩
  have heavy (h : 5 ≤ weight G S x) : weight G S x = 5 ∧
      ∃ b ∈ S, b ≠ s ∧ G.Adj x b ∧ ¬ Active G x b := by
    by_contra absent
    exact kept (mem_filter.mpr ⟨mem_univ _,xs.symm,hx,xv,h,absent⟩)
  by_cases two : ∃ b ∈ S, b ≠ s ∧ G.Adj x b ∧ ¬ Active G x b
  · obtain ⟨t,ht,ts,xt,nt⟩ := two
    have low : weight G S x ≤ 5 := by
      by_cases h : 5 ≤ weight G S x
      · exact (heavy h).1.le
      omega
    have mt : t ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨ht,xt⟩
    have row : Row62 G v S s t x :=
      ⟨xv,hx,no,xs,xt,.inl ⟨nt,residual62 ms mt ts.symm lone nt low⟩⟩
    exact ⟨t,mem_filter.mpr ⟨ht,ht,ts.symm,x,row⟩,row⟩
  have low : weight G S x < 5 := lt_of_not_ge (fun h => two (heavy h).2)
  have bad : ¬ Free G (insert x (S.erase s)) :=
    fun f => no (mem_filter.mpr ⟨mem_compl.mpr hx,f⟩)
  obtain ⟨t,mt,ts,_,more⟩ := failed free ms bad
  obtain ⟨ht,xt⟩ := mem_filter.mp mt
  have act : Active G x t := by
    by_contra absent
    exact two ⟨t,ht,ts,xt,absent⟩
  obtain ⟨c,mc,cs,tc⟩ := more act
  have lower := lone_lower ms lone
  have cover := (triple ms mt mc ts.symm cs.symm tc.ne).2 (by omega)
  have row : Row62 G v S s t x := by
    refine ⟨xv,hx,no,xs,xt,.inr ?_⟩
    intro b hb bs bt xb
    have eq := ((cover b (mem_filter.mpr ⟨hb,xb⟩)).resolve_left bs).resolve_left bt
    exact eq.symm ▸ tc
  exact ⟨t,mem_filter.mpr ⟨ht,ht,ts.symm,x,row⟩,row⟩

/-- A blocker either extends by the other contact or would require two
distinct residual contacts. -/
private lemma insert_partner62 (pure : Pure G s) (row : Row62 G v S s t x)
    (free : Free G T) (sub : ∀ z ∈ T, G.Adj z s ∨ z ∈ (S.erase s).erase t) :
    Free G (insert x T) := by
  obtain ⟨_,_,_,xs,xt,prop⟩ := row
  by_contra bad
  obtain ⟨C,cl,incl,xc⟩ := blocked free (Subset.refl _) bad
  have keep (z : Fin n) (hz : z ∈ C) (zx : z ≠ x) :
      z ∈ S ∧ z ≠ s ∧ z ≠ t ∧ G.Adj x z := by
    have xz := cl.1.1 xc hz zx.symm
    rcases sub z ((mem_insert.mp (incl hz)).resolve_left zx) with zs | h
    · exact (separates62 pure xs zs xz).elim
    obtain ⟨zt,h⟩ := mem_erase.mp h
    obtain ⟨zs,mem⟩ := mem_erase.mp h
    exact ⟨mem,zs,zt,xz⟩
  obtain ⟨z,hz,miss⟩ := misses cl t
  have zx : z ≠ x := fun e => miss (e.symm ▸ xt.symm)
  obtain ⟨mem,zs,zt,xz⟩ := keep z hz zx
  rcases prop with ⟨_,A,small,active⟩ | all
  · obtain ⟨za,_,b,xb,zb⟩ := active z mem zs zt xz
    obtain ⟨w,hw,bw⟩ := misses cl b
    have wx : w ≠ x := fun e => bw (e.symm ▸ xb.symm)
    obtain ⟨m,ws,wt,xw⟩ := keep w hw wx
    have wa := (active w m ws wt xw).1
    have wz := card_le_one.mp small w wa z za
    exact bw (wz.symm ▸ zb.symm)
  exact miss (all z mem zs zt xz)

/-- Two rows with the same partner would give an improving exchange. -/
private lemma partner_unique62 (free : Free G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (hs : s ∈ S) (pure : Pure G s) (mate : u ∈ Q G S s) (us : G.Adj u s)
    (ht : t ∈ S) (st : s ≠ t) (rx : Row62 G v S s t x) (ry : Row62 G v S s t y) : x = y := by
  by_contra xy
  let R := (S.erase s).erase t
  have sub : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have fr : Free G R := fun C hc h => free C hc (h.trans sub)
  have fx : Free G (insert x R) := insert_partner62 pure rx fr (fun _ h => Or.inr h)
  have fy : Free G (insert y (insert x R)) := by
    apply insert_partner62 pure ry fx
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact Or.inl rx.2.2.2.1
    · exact Or.inr h
  have fu : Free G (insert u (insert y (insert x R))) := by
    by_contra bad
    obtain ⟨C,cl,incl,uc⟩ := blocked fy (Subset.refl _) bad
    apply (mem_filter.mp mate).2 C cl
    intro z hz
    rcases mem_insert.mp (incl hz) with e | h
    · exact mem_insert.mpr (.inl e)
    by_cases zu : z = u
    · exact mem_insert.mpr (.inl zu)
    have uz := cl.1.1 uc hz (Ne.symm zu)
    rcases mem_insert.mp h with rfl | h
    · exact (separates62 pure us ry.2.2.2.1 uz).elim
    rcases mem_insert.mp h with rfl | h
    · exact (separates62 pure us rx.2.2.2.1 uz).elim
    exact mem_insert_of_mem (mem_of_mem_erase h)
  have ux : u ≠ x := fun e => rx.2.2.1 (e ▸ mate)
  have uy : u ≠ y := fun e => ry.2.2.1 (e ▸ mate)
  have xo : x ∉ R := fun h => rx.2.1 (sub h)
  have yo : y ∉ insert x R := fun h =>
    ry.2.1 (sub ((mem_insert.mp h).resolve_left (Ne.symm xy)))
  have uo : u ∉ insert y (insert x R) := fun h =>
    mem_compl.mp (mem_filter.mp mate).1
      (sub ((mem_insert.mp ((mem_insert.mp h).resolve_left uy)).resolve_left ux))
  have size : R.card + 1 = (S.erase s).card :=
    card_erase_add_one (mem_erase.mpr ⟨st.symm,ht⟩)
  have := card_erase_add_one hs
  have bound := cap _ fu
  rw [card_insert_of_notMem uo,card_insert_of_notMem yo,card_insert_of_notMem xo] at bound
  omega

/-- Apart from v, u and the skipped rows, every neighbour of s contributes
a distinct partner witnessed away from the centre. -/
lemma partner_count62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u : Fin n) (hs : s ∈ S) (pure : Pure G s) (mate : u ∈ Q G S s) :
    (univ.filter (G.Adj s)).card ≤ (partners62 G v S s).card + (skipped62 G v S s).card + 2 := by
  let N := univ.filter (G.Adj s)
  let X := (N \ {v,u}) \ skipped62 G v S s
  have vs : G.Adj v s := (mem_filter.mp (show s ∈ univ.filter (G.Adj v) from star ▸ hs)).2
  have us := (mem_filter.mp (old_block free stable hs mate).1).2
  have hits (x : Fin n) (hx : x ∈ X) :
      ∃ t ∈ partners62 G v S s, Row62 G v S s t x := by
    obtain ⟨h,keep⟩ := mem_sdiff.mp hx
    obtain ⟨xn,hx⟩ := mem_sdiff.mp h
    rw [mem_insert, mem_singleton, not_or] at hx
    have xs := (mem_filter.mp xn).2.symm
    have out : x ∉ S := by
      rw [star]
      exact fun h => separates62 pure vs xs (mem_filter.mp h).2
    exact find_partner62 free stable hs pure mate hx.1 out xs hx.2 keep
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using hits
  have inject : X.card ≤ (partners62 G v S s).card := by
    apply card_le_card_of_injOn f
    · exact fun x hx => (hf x hx).1
    intro x hx y hy eq
    obtain ⟨ht,st,_⟩ : Partner62 G v S s (f x) := (mem_filter.mp (hf x hx).1).2
    exact partner_unique62 free cap hs pure mate us ht st (hf x hx).2 (eq.symm ▸ (hf y hy).2)
  have small : ({v,u} : Finset (Fin n)).card ≤ 2 := by
    by_cases ne : v = u
    · simp [ne]
    · exact (card_pair ne).le
  have cover : N ⊆ (X ∪ skipped62 G v S s) ∪ {v,u} := by
    intro x hx
    by_cases h : x ∈ ({v,u} : Finset (Fin n))
    · exact mem_union_right _ h
    apply mem_union_left
    by_cases k : x ∈ skipped62 G v S s
    · exact mem_union_right _ k
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,h⟩,k⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_right inject _)) small))

end Weighted151.P65

/- A maximal clique forced by a partner, allowing an additional contact at the first mate. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

/-- The two mates are adjacent, and an obstructing clique uses them both. -/
lemma force62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u t w : Fin n) (hs : s ∈ S) (pure : Pure G s) (um : u ∈ Q G S s)
    (ht : Partner62 G v S s t) (mate : w ∈ Q G S t) :
    G.Adj u w ∧ ∃ T, G.IsBigMaximalClique T ∧ u ∈ T ∧ w ∈ T ∧
      T ⊆ insert u (insert w ((S.erase t).erase s)) := by
  obtain ⟨ts,st,x,_,xout,notmate,xs,xt,row⟩ := ht
  have wt := (mem_filter.mp (old_block free stable ts mate).1).2
  obtain ⟨wc,rep⟩ := mem_filter.mp mate
  have wout := mem_compl.mp wc
  have sw : ¬ G.Adj s w := fun h => pure w (internal_active G _ rep
    (mem_insert_of_mem (mem_erase.mpr ⟨st,hs⟩)) (mem_insert_self _ _) h)
  have us := (mem_filter.mp (old_block free stable hs um).1).2
  have uout := mem_compl.mp (mem_filter.mp um).1
  have xu : x ≠ u := fun e => notmate (e.symm ▸ um)
  have uw : u ≠ w := fun e => sw (e ▸ us.symm)
  have xw : x ≠ w := fun e => sw (e ▸ xs.symm)
  have miss : ¬ G.Adj x u := fun e => pure x ⟨xs.symm,u,us.symm,e⟩
  let B := (S.erase t).erase s
  have bs : B ⊆ S.erase t := erase_subset _ _
  have sub : B ⊆ S := bs.trans (erase_subset _ _)
  have no : ¬ Free G (insert x (insert u (insert w B))) := by
    intro yes
    have ub := cap _ yes
    have wB : w ∉ B := fun h => wout (sub h)
    have uB : u ∉ insert w B :=
      fun h => uout (sub ((mem_insert.mp h).resolve_left uw))
    have xB : x ∉ insert u (insert w B) :=
      fun h => xout (sub ((mem_insert.mp ((mem_insert.mp h).resolve_left xu)).resolve_left xw))
    have bc : B.card = S.card - 1 - 1 := by
      unfold B
      rw [card_erase_of_mem (mem_erase.mpr ⟨st,hs⟩),card_erase_of_mem ts]
    rw [card_insert_of_notMem xB,card_insert_of_notMem uB,card_insert_of_notMem wB,bc] at ub
    omega
  unfold Free at no
  push Not at no
  obtain ⟨T,cl,inside⟩ := no
  have nx : x ∉ T := by
    intro hx
    have rem (b : Fin n) (bt : b ∈ T) (bx : b ≠ x) :
        b = w ∨ b ∈ B := by
      have h := (mem_insert.mp (inside bt)).resolve_left bx
      have bu : b ≠ u := fun e => miss (cl.1.1 hx (e ▸ bt) xu)
      exact mem_insert.mp ((mem_insert.mp h).resolve_left bu)
    rcases row with ⟨alone,A,small,star⟩ | ext
    · have info (b : Fin n) (bt : b ∈ T) (bx : b ≠ x) : b ∈ A ∧ Active G x b := by
        have xb := cl.1.1 hx bt bx.symm
        have h := (rem b bt bx).resolve_left
          (fun e => alone ⟨xt,w,e ▸ xb,wt.symm⟩)
        exact star b (sub h) (mem_erase.mp h).1 (mem_erase.mp (bs h)).1 xb
      obtain ⟨b,bt,bx⟩ := exists_mem_ne cl.2 x
      obtain ⟨ba,_,z,xz,bz⟩ := info b bt bx
      obtain ⟨d,dt,zd⟩ := misses cl z
      have dx : d ≠ x := fun e => zd (e.symm ▸ xz.symm)
      exact zd ((card_le_one.mp small d (info d dt dx).1 b ba).symm ▸ bz.symm)
    obtain ⟨b,bt,tb⟩ := misses cl t
    have bx : b ≠ x := fun e => tb (e.symm ▸ xt.symm)
    have h := (rem b bt bx).resolve_left (fun e => tb (e.symm ▸ wt.symm))
    exact tb (ext b (sub h) (mem_erase.mp h).1 (mem_erase.mp (bs h)).1
      (cl.1.1 hx bt bx.symm))
  have ut : u ∈ T := by
    by_contra absent
    apply rep T cl
    intro b bt
    have h := (mem_insert.mp (inside bt)).resolve_left (fun e => nx (e ▸ bt))
    have h' := (mem_insert.mp h).resolve_left (fun e => absent (e ▸ bt))
    exact (mem_insert.mp h').elim (fun e => mem_insert.mpr (.inl e))
      (fun hb => mem_insert_of_mem (bs hb))
  have within : T ⊆ insert u (insert w B) := fun b bt =>
    (mem_insert.mp (inside bt)).resolve_left (fun e => nx (e ▸ bt))
  have win : w ∈ T := by
    by_contra absent
    apply (mem_filter.mp um).2 T cl
    intro b bt
    rcases mem_insert.mp (within bt) with h|h
    · exact mem_insert.mpr (.inl h)
    obtain ⟨ne,bm⟩ := mem_erase.mp ((mem_insert.mp h).resolve_left (fun e => absent (e ▸ bt)))
    exact mem_insert_of_mem (mem_erase.mpr ⟨ne,mem_of_mem_erase bm⟩)
  exact ⟨cl.1.1 ut win uw,T,cl,ut,win,within⟩

end Weighted151.P65

/- A triangle of mates is incompatible with two maximal cliques at a light mate. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
  {s u t w r z : Fin n}

/-- If a third mate sees both endpoints of a forced edge, it must miss
a remaining neighbour of the first endpoint. -/
lemma trace62 {T : Finset (Fin n)} (cl : G.IsBigMaximalClique T)
    (ut : u ∈ T) (wt : w ∈ T) (sub : T ⊆ insert u (insert w ((S.erase t).erase s)))
    (uz : G.Adj u z) (wz : G.Adj w z) :
    ∃ b ∈ S.filter (G.Adj u), b ≠ s ∧ G.Adj w b ∧ ¬ G.Adj z b := by
  obtain ⟨b,bt,zb⟩ := misses cl z
  have bu : b ≠ u := fun e => zb (e.symm ▸ uz.symm)
  have bw : b ≠ w := fun e => zb (e.symm ▸ wz.symm)
  have rem := (mem_insert.mp ((mem_insert.mp (sub bt)).resolve_left bu)).resolve_left bw
  obtain ⟨bs,bm⟩ := mem_erase.mp rem
  exact ⟨b,mem_filter.mpr ⟨mem_of_mem_erase bm,cl.1.1 ut bt bu.symm⟩,
    bs,cl.1.1 wt bt bw.symm,zb⟩

/-- Two pure anchors with a common supported partner cannot themselves be
partners if the first mate is light. The second mate need not be light. -/
lemma exclude62_pair {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u t w r z : Fin n) (hs : s ∈ S) (pure : Pure G s) (um : u ∈ Q G S s)
    (light : weight G S u ≤ 3) (ht : t ∈ S) (also : Pure G t) (wm : w ∈ Q G S t)
    (sr : Partner62 G v S s r) (tr : Partner62 G v S t r) (zm : z ∈ Q G S r) :
    ¬ Partner62 G v S s t := by
  intro st
  obtain ⟨uw,A,acl,ua,wa,asub⟩ := force62 G v S free stable cap s u t w hs pure um st wm
  obtain ⟨uz,B,bcl,ub,zb,bsub⟩ := force62 G v S free stable cap s u r z hs pure um sr zm
  have wz := (force62 G v S free stable cap t w r z ht also wm tr zm).1
  obtain ⟨a,ma,as',wa',_⟩ := trace62 acl ua wa asub uz wz
  obtain ⟨b,mb,bs,_,wb⟩ := trace62 bcl ub zb bsub uw wz.symm
  have ms := (old_block free stable hs um).1
  have lone : ¬ Active G u s := by
    rintro ⟨us,d,ud,sd⟩
    exact pure u ⟨us.symm,d,sd,ud⟩
  have bound := lone_lower ms lone
  have ab : a ≠ b := fun e => wb (e ▸ wa')
  have three := (triple ms ma mb as'.symm bs.symm ab).1
  omega

end Weighted151.P65

/- Charge omitted partner rows to the excess above weight four. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

/-- At weight five a second pure contact would retain the row. Above
weight five, every pure contact costs two units of weight. -/
lemma skip_row62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S T : Finset (Fin n)) (sub : T ⊆ S) (pure : ∀ s ∈ T, Pure G s)
    (x : Fin n) :
    let k := (T.filter fun s => x ∈ skipped62 G v S s).card
    let w := weight G S x
    (T.card ≤ 2 → k ≤ w - 4) ∧
    2*k ≤ 3*(w - 4) ∧
    (w - 4 < k → w = 6 ∧ 3 ≤ (T.filter (G.Adj x)).card) := by
  let D := T.filter fun s => x ∈ skipped62 G v S s
  let B := T.filter (G.Adj x)
  let A := S.filter (Active G x)
  have lone (s : Fin n) (hs : s ∈ T) : ¬ Active G x s := by
    rintro ⟨xs,y,xy,sy⟩
    exact pure s hs x ⟨xs.symm,y,sy,xy⟩
  have sep : Disjoint B A := by
    refine disjoint_left.mpr ?_
    intro s sb sa
    exact lone s (mem_filter.mp sb).1 (mem_filter.mp sa).2
  have inc : B ∪ A ⊆ S.filter (G.Adj x) := by
    intro s h
    rcases mem_union.mp h with hb|ha
    · obtain ⟨st,xs⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨sub st,xs⟩
    obtain ⟨ss,active⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ss,active.1⟩
  have twice : 2 * B.card ≤ weight G S x := by
    have count := card_le_card inc
    rw [card_union_of_disjoint sep] at count
    change 2 * B.card ≤ 2 * (S.filter (G.Adj x)).card - A.card
    omega
  have seen : D ⊆ B := by
    intro s h
    obtain ⟨st,skipped⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨st,(mem_filter.mp skipped).2.1.symm⟩
  have high : 1 ≤ D.card → 5 ≤ weight G S x := by
    intro pos
    obtain ⟨s,h⟩ := card_pos.mp pos
    exact (mem_filter.mp (mem_filter.mp h).2).2.2.2.2.1
  have five : weight G S x = 5 → D.card ≤ 1 := by
    intro eq
    by_contra! many
    obtain ⟨s,hs,t,ht,st⟩ := one_lt_card.mp many
    obtain ⟨tt,xt⟩ := mem_filter.mp (seen ht)
    have no := (mem_filter.mp (mem_filter.mp hs).2).2.2.2.2.2
    exact no ⟨eq,t,sub tt,st.symm,xt,lone t tt⟩
  have := card_le_card seen
  have := card_le_card (show D ⊆ T from filter_subset _ _)
  change (T.card ≤ 2 → D.card ≤ weight G S x - 4) ∧
    2 * D.card ≤ 3 * (weight G S x - 4) ∧
    (weight G S x - 4 < D.card → weight G S x = 6 ∧ 3 ≤ B.card)
  omega

/-- The two-anchor bound, the general bound, and the only possible
exception to charging one unit of excess per omission. -/
lemma skip62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S T : Finset (Fin n)) (sub : T ⊆ S) (pure : ∀ s ∈ T, Pure G s) :
    let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
    let m := ∑ s ∈ T, (skipped62 G v S s).card
    (T.card ≤ 2 → m ≤ E) ∧
    2*m ≤ 3*E ∧
    (E < m → ∃ x ∈ Sᶜ.erase v, weight G S x = 6 ∧ 3 ≤ (T.filter (G.Adj x)).card) := by
  have incl (s) (_ : s ∈ T) : skipped62 G v S s ⊆ Sᶜ.erase v := by
    intro x hx
    obtain ⟨_,out,ne,_⟩ := (mem_filter.mp hx).2
    exact mem_erase.mpr ⟨ne,mem_compl.mpr out⟩
  dsimp only
  rw [← Block151.flip_mem (skipped62 G v S) incl]
  have row := skip_row62 G v S T sub pure
  refine ⟨fun two => sum_le_sum (fun x _ => (row x).1 two),?_,?_⟩
  · rw [mul_sum,mul_sum]
    exact sum_le_sum fun x _ => (row x).2.1
  intro more
  by_contra absent
  apply more.not_ge
  refine sum_le_sum ?_
  intro x hx
  by_contra! bad
  exact absent ⟨x,hx,(row x).2.2 bad⟩

end Weighted151.P65

/- Cover all weight-at-most-four rows confined to a set of anchors
with harmless, mutually nonadjacent mates. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    {x y a b : Fin n}

/-- Two pivots of one row must lie in every original blocker of that row. -/
private lemma commonMate62 (stable : Stable G S) (xa : x ∈ Q G S a) (xb : x ∈ Q G S b)
    (ab : a ≠ b) : G.Adj a b := by
  have bad := stable.1 x (mem_compl.mp (mem_filter.mp xa).1)
  unfold Free at bad
  push Not at bad
  obtain ⟨C,cl,sub⟩ := bad
  have both {u} (h : x ∈ Q G S u) : u ∈ C := by
    by_contra out
    apply (mem_filter.mp h).2 C cl
    intro z hz
    rcases mem_insert.mp (sub hz) with eq | m
    · exact mem_insert.mpr (.inl eq)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => out (e ▸ hz),m⟩)
  exact cl.1.1 (both xa) (both xb) ab

/-- Insert a harmless mate in the presence of a new vertex y seeing the anchor.
Any other vertex added outside the old star must miss the mate. -/
private lemma add62 (free : Free G T) (xa : x ∈ Q G S a) (edge : G.Adj x a)
    (safe : ¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b)
    (ya : G.Adj y a) (near : ∀ z ∈ T, G.Adj x z → z = y ∨ z ∈ S.erase a) :
    Free G (insert x T) := by
  by_contra bad
  obtain ⟨C,cl,sub,xc⟩ := blocked free (Subset.refl _) bad
  have step {z} (hz : z ∈ C) (zx : z ≠ x) : z = y ∨ z ∈ S.erase a :=
    near z ((mem_insert.mp (sub hz)).resolve_left zx) (cl.1.1 xc hz zx.symm)
  obtain ⟨z,hz,az⟩ := misses cl a
  have zx : z ≠ x := fun e => az (e.symm ▸ edge.symm)
  have zy : z ≠ y := fun e => az (e.symm ▸ ya.symm)
  obtain ⟨za,mem⟩ := mem_erase.mp ((step hz zx).resolve_left zy)
  rcases safe with lone | rest
  · apply (mem_filter.mp xa).2 C cl
    intro w hw
    by_cases wx : w = x
    · exact mem_insert.mpr (.inl wx)
    apply mem_insert_of_mem
    apply (step hw wx).resolve_left
    rintro rfl
    exact lone ⟨edge,w,cl.1.1 xc hw (Ne.symm wx),ya.symm⟩
  · exact az (rest z mem za (cl.1.1 xc hz zx.symm))

/-- If every single deletion fails and no independent pair works, the
four contacts would have to induce both an independent triple and an
edge inside that same triple. -/
private lemma pair62 (free : Free G S) (stable : Stable G S) (out : x ∉ S)
    (low : weight G S x ≤ 4)
    (no : ∀ a ∈ S.filter (G.Adj x), ¬ Free G (insert x (S.erase a))) :
    ∃ a ∈ S.filter (G.Adj x), ∃ b ∈ S.filter (G.Adj x),
      a ≠ b ∧ ¬ G.Adj a b ∧ Free G (insert x ((S.erase a).erase b)) := by
  let N := S.filter (G.Adj x)
  have existsA : ∃ a ∈ N, ∀ c ∈ N, ¬ Active G x c → ¬ Active G x a := by
    by_cases h : ∃ a ∈ N, ¬ Active G x a
    · obtain ⟨a,ha,h⟩ := h
      exact ⟨a,ha,fun _ _ _ => h⟩
    obtain ⟨a,ha⟩ := neighbor free (stable.1 x out)
    exact ⟨a,ha,fun c hc nc => (h ⟨c,hc,nc⟩).elim⟩
  obtain ⟨a,ma,first⟩ := existsA
  obtain ⟨b,mb,ba,ab,_⟩ := failed free ma (no a ma)
  by_contra! none
  have erased : (S.erase a).erase b ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  obtain ⟨C,cl,sub,xc⟩ := blocked free erased (none a ma b mb ba.symm ab)
  have kept {z} (hz : z ∈ C) (zx : z ≠ x) : z ∈ N ∧ z ≠ a ∧ z ≠ b := by
    obtain ⟨zb,h⟩ := mem_erase.mp ((mem_insert.mp (sub hz)).resolve_left zx)
    obtain ⟨za,m⟩ := mem_erase.mp h
    exact ⟨mem_filter.mpr ⟨m,cl.1.1 xc hz zx.symm⟩,za,zb⟩
  obtain ⟨c,cc,ac⟩ := misses cl a
  have cx : c ≠ x := fun e => ac (e.symm ▸ (mem_filter.mp ma).2.symm)
  obtain ⟨mc,ca,cb⟩ := kept cc cx
  have act : Active G x c := by
    by_contra nc
    have na := first c mc nc
    have bound : N.card + 1 ≤ weight G S x := lone_lower ma na
    obtain ⟨lo,cover⟩ := triple ma mb mc ba.symm ca.symm cb.symm
    have all := cover (show N.card ≤ 3 by omega)
    have sup : S.filter (Active G x) ⊆ {b} := by
      intro z hz
      obtain ⟨m,hz⟩ := mem_filter.mp hz
      rw [mem_singleton]
      rcases all z (mem_filter.mpr ⟨m,hz.1⟩) with e | e | e
      · exact (na (e ▸ hz)).elim
      · exact e
      · exact (nc (e ▸ hz)).elim
    have small := card_le_card sup
    rw [card_singleton] at small
    change 2 * N.card - (S.filter (Active G x)).card ≤ 4 at low
    omega
  obtain ⟨_,z,xz,cz⟩ := act
  obtain ⟨d,dc,zd⟩ := misses cl z
  have dx : d ≠ x := fun e => zd (e.symm ▸ xz.symm)
  have dnc : d ≠ c := fun e => zd (e.symm ▸ cz.symm)
  obtain ⟨md,da,db⟩ := kept dc dx
  have size : ({a,b,c,d} : Finset (Fin n)).card = 4 := by
    rw [card_insert_of_notMem (by simp [Ne.symm ba,Ne.symm ca,Ne.symm da]),
      card_insert_of_notMem (by simp [Ne.symm cb,Ne.symm db]),card_pair dnc.symm]
  have eq : ({a,b,c,d} : Finset (Fin n)) = N := by
    apply eq_of_subset_of_card_le
    · exact insert_subset ma (insert_subset mb (insert_subset mc (singleton_subset_iff.mpr md)))
    rw [size]
    exact (weight_lower G S x).trans low
  have all (u) (h : u ∈ N) : u = a ∨ u = b ∨ u = c ∨ u = d := by
    rw [← eq] at h
    simpa only [mem_insert,mem_singleton] using h
  have active (u) (h : u ∈ N) : Active G x u := by
    by_contra nu
    have ub : N.card + 1 ≤ weight G S x := lone_lower h nu
    rw [← eq,size] at ub
    omega
  have bd : G.Adj b d := by
    have fr : Free G (S.erase a) := fun t ht h => free t ht (h.trans (erase_subset _ _))
    have cc' : c ∈ (S.erase a).filter (G.Adj x) := mem_filter.mpr
      ⟨mem_erase.mpr ⟨ca,(mem_filter.mp mc).1⟩,(mem_filter.mp mc).2⟩
    have rem {u} (h : u ∈ (S.erase a).filter (G.Adj x)) : u ∈ N ∧ u ≠ a := by
      obtain ⟨m,xu⟩ := mem_filter.mp h
      obtain ⟨ua,m⟩ := mem_erase.mp m
      exact ⟨mem_filter.mpr ⟨m,xu⟩,ua⟩
    have classify {u} (h : u ∈ (S.erase a).filter (G.Adj x)) (uc : u ≠ c) :
        u = b ∨ u = d :=
      ((all u (rem h).1).resolve_left (rem h).2).imp_right fun k => k.resolve_left uc
    obtain ⟨e,me,ec,_,ext⟩ := failed fr cc' (none a ma c mc ca.symm ac)
    obtain ⟨f,mf,fc,ef⟩ := ext (active e (rem me).1)
    rcases classify me ec with rfl | rfl <;> rcases classify mf fc with rfl | rfl <;>
      first | exact (G.irrefl ef).elim | exact ef | exact ef.symm
  have bc : ¬ G.Adj b c := by
    obtain ⟨e,ec,be⟩ := misses cl b
    have ex : e ≠ x := fun h => be (h.symm ▸ (mem_filter.mp mb).2.symm)
    obtain ⟨me,ea,eb⟩ := kept ec ex
    have eqc : e = c := (((all e me).resolve_left ea).resolve_left eb).resolve_right
      (fun h => be (h.symm ▸ bd))
    exact eqc ▸ be
  obtain ⟨e,me,ed,_,ext⟩ := failed free md (no d md)
  obtain ⟨f,mf,fd,ef⟩ := ext (active e me)
  have tri {u} (h : u ∈ N) (ud : u ≠ d) : u = a ∨ u = b ∨ u = c :=
    (all u h).imp_right (fun k => k.imp_right (fun h => h.resolve_right ud))
  rcases tri me ed with rfl | rfl | rfl <;> rcases tri mf fd with rfl | rfl | rfl <;>
    first | exact G.irrefl ef | exact ab ef | exact ab ef.symm | exact ac ef |
      exact ac ef.symm | exact bc ef | exact bc ef.symm

/-- A row of weight at most four confined to the indicated anchors is itself
one of their mates. Otherwise two anchors can be exchanged for three vertices. -/
lemma cover62 (G : SimpleGraph (Fin n)) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (sub : P ⊆ S) (m : Fin n → Fin n) (unique : ∀ a ∈ P, Q G S a = {m a})
    (safe : ∀ a ∈ P, ¬ Active G (m a) a ∨ ∀ b ∈ S, b ≠ a → G.Adj (m a) b → G.Adj a b)
    (ind : ∀ a ∈ P, ∀ b ∈ P, ¬ G.Adj (m a) (m b))
    (x : Fin n) (out : x ∉ S) (low : weight G S x ≤ 4)
    (inside : ∀ a ∈ S, G.Adj x a → a ∈ P) : ∃ a ∈ P, x = m a := by
  by_contra! none
  have no (a : Fin n) (ma : a ∈ S.filter (G.Adj x)) : ¬ Free G (insert x (S.erase a)) := by
    intro yes
    have ha := inside a (mem_filter.mp ma).1 (mem_filter.mp ma).2
    have hx : x ∈ Q G S a := mem_filter.mpr ⟨mem_compl.mpr out,yes⟩
    rw [unique a ha] at hx
    exact none a ha (mem_singleton.mp hx)
  obtain ⟨a,ma,b,mb,ab,miss,fr⟩ := pair62 free stable out low no
  have xa := (mem_filter.mp ma).2
  have xb := (mem_filter.mp mb).2
  have ha := inside a (mem_filter.mp ma).1 xa
  have hb := inside b (mem_filter.mp mb).1 xb
  have ua : m a ∈ Q G S a := by rw [unique a ha]; exact mem_singleton_self _
  have ub : m b ∈ Q G S b := by rw [unique b hb]; exact mem_singleton_self _
  have lone : m a ≠ m b := fun e => miss (commonMate62 stable ua (e.symm ▸ ub) ab)
  let R := (S.erase a).erase b
  have rs : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have aedge := (mem_filter.mp (old_block free stable (sub ha) ua).1).2
  have bedge := (mem_filter.mp (old_block free stable (sub hb) ub).1).2
  have fa : Free G (insert (m a) (insert x R)) := by
    apply add62 fr ua aedge (safe a ha) xa
    intro z hz _
    exact (mem_insert.mp hz).imp_right mem_of_mem_erase
  have fb : Free G (insert (m b) (insert (m a) (insert x R))) := by
    apply add62 fa ub bedge (safe b hb) xb
    intro z hz bz
    have h := (mem_insert.mp hz).resolve_left (fun e => ind b hb a ha (e ▸ bz))
    rcases mem_insert.mp h with eq | zr
    · exact .inl eq
    · exact .inr (mem_erase.mpr ⟨(mem_erase.mp zr).1,rs zr⟩)
  have ox : x ∉ R := fun h => out (rs h)
  have outside (z : Fin n) (hz : z ∈ P) (mem : m z ∈ Q G S z) :
      m z ∉ insert x R := fun h => mem_compl.mp (mem_filter.mp mem).1
        (rs ((mem_insert.mp h).resolve_left (none z hz).symm))
  have ob : m b ∉ insert (m a) (insert x R) := fun h =>
    outside b hb ub ((mem_insert.mp h).resolve_left lone.symm)
  have first := card_erase_add_one (sub ha)
  have last : R.card + 1 = (S.erase a).card :=
    card_erase_add_one (mem_erase.mpr ⟨ab.symm,sub hb⟩)
  have bound := cap _ fb
  rw [card_insert_of_notMem ob,card_insert_of_notMem (outside a ha ua),
    card_insert_of_notMem ox] at bound
  omega

end Weighted151.P65

/- A common supported partner separates private mates of pure anchors.
Three such anchors cannot share a row of weight six. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

/-- A private mate and any mate at a partner form a maximal pair. -/
lemma force_lone62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u r z : Fin n) (hs : s ∈ S) (pure : Pure G s) (priv : Private G S s u)
    (hr : Partner62 G v S s r) (mate : z ∈ Q G S r) : G.Adj u z ∧ ¬ Active G u z := by
  have um := priv_Q G S free s u priv
  obtain ⟨uz,T,cl,ut,zt,sub⟩ := force62 G v S free stable cap s u r z hs pure um hr mate
  refine ⟨uz,?_⟩
  rintro ⟨_,w,uw,zw⟩
  obtain ⟨b,bm,bs,_⟩ := trace62 cl ut zt sub uw zw
  exact bs (priv.2.2.2 b (mem_filter.mp bm).1 (mem_filter.mp bm).2)

end Weighted151.P65

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

/-- Simultaneous replacements for arbitrary slack.
A replacement with two distinct pivots uses an active edge at each. -/
lemma universal_slack {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (h : ℕ)
    (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (cap : ∀ T, Free G T → T.card ≤ S.card + h) :
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ (2*(h+1)) * S.card +
      ∑ a ∈ S, ((univ.filter (Active G a)).card - 9) := by
  let cost := fun (x a : Fin n) =>
    if ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b then 4 - weight G S x else 2 * (4 - weight G S x)
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then cost x a else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      2 * (4 - weight G S x) ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (maxi x (mem_compl.mp hx)) low
      by_cases more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
      · obtain ⟨b,hb,ab,xb⟩ := more
        have pair : ({a,b} : Finset (Fin n)) ⊆ S :=
          insert_subset ha (singleton_subset_iff.mpr hb)
        apply le_trans _ (sum_le_sum_of_subset pair (f := f x))
        rw [sum_pair ab]
        have lo (u : Fin n) : 4 - weight G S x ≤ cost x u := by
          unfold cost
          split <;> omega
        simp only [f, if_pos rep, if_pos (mem_filter.mp xb).2]
        rw [two_mul]
        exact Nat.add_le_add (lo a) (lo b)
      · have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa only [f, if_pos rep, cost, if_neg more] using le
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt low),mul_zero]
      exact Nat.zero_le _

  have col (a : Fin n) (ha : a ∈ S) : (∑ x ∈ Q G S a, cost x a) ≤
      4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9) := by
    let both := fun x => weight G S x = 3 ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
    let C := (Q G S a).filter fun x => weight G S x ≤ 3 ∧ ¬ both x
    let W := (Q G S a).filter both
    obtain ⟨T,good,pos,two,three,four⟩ := Block151.small (together G S a) W
    have usable (x : Fin n) (hx : x ∈ C ∪ T) : x ∈ Q G S a ∧ weight G S x ≤ 3 := by
      rcases mem_union.mp hx with h | h
      · obtain ⟨hq,lo,_⟩ := mem_filter.mp h
        exact ⟨hq,lo⟩
      obtain ⟨hq,eq,_⟩ := mem_filter.mp (good.1 h)
      exact ⟨hq,eq.le⟩
    have no (x : Fin n) (hx : x ∈ C) (y : Fin n) (hy : y ∈ C ∪ T) :
        ¬ (together G S a).Adj x y := by
      obtain ⟨hq,lo,none⟩ := mem_filter.mp hx
      exact fun adj => none (second_pivot free maxi ha hq lo (usable y hy).1 adj)
    have useR (x : Fin n) (hx : x ∈ C ∪ T) :
        x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ C ∪ T) :=
      ⟨(usable x hx).1,(usable x hx).2,fun _ => hx⟩
    have sep : Disjoint (S.erase a) (C ∪ T) := by
      refine disjoint_left.mpr ?_
      intro x xs hx
      exact mem_compl.mp (mem_filter.mp (usable x hx).1).1 (mem_of_mem_erase xs)
    have apart : Disjoint C T := by
      refine disjoint_left.mpr ?_
      intro x xc xt
      exact (mem_filter.mp xc).2.2 (mem_filter.mp (good.1 xt)).2
    have size := cap _ (combine free maxi ha (add_isolated good no) useR)
    rw [card_union_of_disjoint sep,card_union_of_disjoint apart,card_erase_of_mem ha] at size
    have bound : W.card ≤ (univ.filter (Active G a)).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hq,_,b,_,ab,xb⟩ := mem_filter.mp hx
      have xa := (mem_filter.mp (old_block_add free maxi ha hq).1).2
      exact mem_filter.mpr ⟨mem_univ _, internal_active G _ (mem_filter.mp xb).2
        (mem_insert_of_mem (mem_erase.mpr ⟨ab,ha⟩)) (mem_insert_self _ _) xa.symm⟩
    have enough : C.card * 4 + W.card ≤
      4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9) := by omega
    calc
      (∑ x ∈ Q G S a, cost x a) ≤ ∑ x ∈ Q G S a,
          ((if weight G S x ≤ 3 ∧ ¬ both x then 4 else 0) +
            if both x then 1 else 0) := by
        apply sum_le_sum
        intro x hx
        have lower := two_weight_add free maxi ha hx
        by_cases m : both x
        · have e := m.1
          simp only [cost,if_pos m.2,if_pos m]
          omega
        by_cases light : weight G S x ≤ 3
        · rw [if_pos (And.intro light m)]
          unfold cost
          split <;> omega
        · have e : 4 - weight G S x = 0 := by omega
          simp [cost,e]
      _ = C.card * 4 + W.card := by
        rw [sum_add_distrib,← sum_filter,← sum_filter]
        simp only [sum_const,smul_eq_mul,mul_one,C,W]
      _ ≤ 4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9) := enough
  have total : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤
      2 * ((2*(h+1)) * S.card + ∑ a ∈ S, ((univ.filter (Active G a)).card - 9)) := by
    calc
      _ ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by rw [mul_sum]; exact sum_le_sum row
      _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
      _ ≤ ∑ a ∈ S, (4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9)) := by
        apply sum_le_sum
        intro a ha
        simpa only [Q, sum_filter, f] using col a ha
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum]; ring
  omega

end Weighted151.P65

/- The order 61 case. -/

namespace Order61
open Finset SimpleGraph
open scoped Classical
def Goal1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  (¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
    ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
  ∃ J : SimpleGraph (Fin n),
  let V := Fin n
  let good := fun L : SimpleGraph V =>
    ∃ F : SimpleGraph V, F ≤ L ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set V) →
        ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
  let P := fun v => univ.filter (J.Adj v)
  let q := fun v => (P v).card
  let M := fun v => ∑ x ∈ P v, ((P v).filter (J.Adj x)).card
  J ≤ G ∧ ¬ good J ∧ (∀ L, L < J → good L) ∧
  J.edgeFinset.card ≤ (J.cliqueFinset 3).card ∧
  (∀ v u, J.Adj v u → 2 ≤ ((P v).filter (J.Adj u)).card) ∧
  (∀ v, (P v).Nonempty → 8 ≤ q v ∧ 2*q v + 2 ≤ M v)

def Goal2 : Prop := ∀ (n : ℕ) (G J : SimpleGraph (Fin n)) (v : Fin n),
  let V := Fin n
  let N := fun x => univ.filter (G.Adj x)
  let A := fun x y => G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z
  let p := fun x => (univ.filter (A x)).card
  let free := fun S : Finset V => ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let w := fun (S : Finset V) (y : V) =>
    2*(S.filter (G.Adj y)).card - (S.filter (A y)).card
  let P := univ.filter (J.Adj v)
  let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
  let h := (P.filter fun x => 9 ≤ (univ.filter (J.Adj x)).card).card
  n = 61 → (∀ S, free S → S.card ≤ 12) →
  (∀ x, (N x).card ≤ 12) → (∀ x, p x = 0 ∨ 5 ≤ p x) →
  (∀ u z, u ≠ z → ¬ G.Adj u z → ∃ w, G.Adj u w ∧ G.Adj z w) →
  J ≤ G → (∀ x y, J.Adj x y → 2 ≤ ((univ.filter (J.Adj x)).filter (J.Adj y)).card) →
  (∀ x, (univ.filter (J.Adj x)).Nonempty → 8 ≤ (univ.filter (J.Adj x)).card) →
  9 ≤ P.card → 91 ≤ M + 7*P.card + h →
  ∃ S : Finset V, S.card = 12 ∧ free S ∧ v ∉ S ∧
      P ⊆ S ∧ P ⊆ univ.filter (A v) ∧ (∀ x ∈ P, 8 ≤ p x) ∧
      (∀ s ∈ S \ P, p s = 0 → G.Adj v s) ∧
      (∑ y ∈ Sᶜ, (4 - w S y)) ≤ 24 ∧
      M + 7*P.card + h + (∑ y ∈ Sᶜ.erase v, (w S y - 4)) +
        (∑ x ∈ S \ P, (min 4 (p x) + 2*(12 - (N x).card))) ≤ 72 + (∑ y ∈ Sᶜ, (4 - w S y))

def Goal3 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n)),
  let V := Fin n
  let N := fun x => univ.filter (G.Adj x)
  let A := fun x y => G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z
  let p := fun x => (univ.filter (A x)).card
  let free := fun S : Finset V => ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let w := fun (S : Finset V) (y : V) =>
    2*(S.filter (G.Adj y)).card - (S.filter (A y)).card
  n = 61 → (∀ S, free S → S.card ≤ 12) →
  (∀ x, (N x).card ≤ 12) → (∀ x, p x = 0 ∨ 5 ≤ p x) →
  9 ≤ P.card → P.card ≤ 10 →
  (S.card = 12 ∧ free S ∧ v ∉ S ∧
      P ⊆ S ∧ P ⊆ univ.filter (A v) ∧ (∀ x ∈ P, 8 ≤ p x) ∧
      (∀ s ∈ S \ P, p s = 0 → G.Adj v s)) →
  15 + (∑ y ∈ Sᶜ, (4 - w S y)) ≤ P.card + 24 + (∑ y ∈ Sᶜ.erase v, (w S y - 4)) +
        (∑ x ∈ S \ P, (min 4 (p x) + 2*(12 - (N x).card)))

end Order61

/- Matching in a sparse link. -/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- If every vertex has at least two neighbours in the link and the total
degree is at most twice the order plus one, distinct edges of the link
can choose distinct incident vertices. -/
lemma assign (J : SimpleGraph (Fin n)) (P : Finset (Fin n))
    (many : ∀ x ∈ P, 2 ≤ (P.filter (J.Adj x)).card)
    (few : ∑ x ∈ P, (P.filter (J.Adj x)).card ≤ 2*P.card + 1) :
    let E := {e : Finset (Fin n) // ∃ a ∈ P, ∃ b ∈ P, J.Adj a b ∧ e = {a,b}}
    ∃ f : E → Fin n, Function.Injective f ∧ ∀ x, f x ∈ x.val := by
  intro E
  let ends : E → Finset (Fin n) := fun e => e.val
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' ends).mp
  intro s
  let T := s.biUnion ends
  have tp : T ⊆ P := by
    intro a ha
    obtain ⟨e,_,ae⟩ := mem_biUnion.mp ha
    obtain ⟨x,xp,y,yp,_,eq⟩ := e.property
    change a ∈ e.val at ae
    rw [eq,mem_insert,mem_singleton] at ae
    rcases ae with rfl|rfl
    · exact xp
    exact yp
  have pair (e : E) (he : e ∈ s) : (T.filter fun x => x ∈ ends e).card = 2 := by
    have sub : ends e ⊆ T := fun _ h => mem_biUnion.mpr ⟨e,he,h⟩
    have eq : (T.filter fun x => x ∈ ends e) = ends e := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun hx => sub hx)
    obtain ⟨a,_,b,_,ab,ee⟩ := e.property
    rw [eq,show ends e = {a,b} from ee,card_pair ab.ne]
  have localbound (x : Fin n) :
      (s.filter fun e => x ∈ ends e).card ≤ (P.filter (J.Adj x)).card := by
    let f := fun y : Fin n => ({x,y} : Finset (Fin n))
    rw [← card_image_of_injective _ (show Function.Injective (fun e : E => e.val) from Subtype.val_injective)]
    apply le_trans _ (card_image_le (f := f) (s := P.filter (J.Adj x)))
    apply card_le_card
    intro p hp
    obtain ⟨e,mem,rfl⟩ := mem_image.mp hp
    have hx : x ∈ e.val := (mem_filter.mp mem).2
    obtain ⟨a,ap,b,bp,ab,ee⟩ := e.property
    rw [ee,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mem_image.mpr ⟨b,mem_filter.mpr ⟨bp,ab⟩,ee.symm⟩
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ap,ab.symm⟩,(pair_comm _ _).trans ee.symm⟩
  have count : s.card * 2 ≤ ∑ x ∈ T, (P.filter (J.Adj x)).card := by
    calc
      _ = ∑ _e ∈ s, (2:ℕ) := by rw [sum_const,smul_eq_mul]
      _ = ∑ e ∈ s, (T.filter fun x => x ∈ ends e).card :=
        sum_congr rfl fun e he => (pair e he).symm
      _ = ∑ x ∈ T, (s.filter fun e => x ∈ ends e).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ _ := sum_le_sum fun x _ => localbound x
  have elsewhere : (P \ T).card * 2 ≤ ∑ x ∈ P \ T, (P.filter (J.Adj x)).card := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun x hx => many x (mem_sdiff.mp hx).1
  have eq := sum_sdiff (f := fun x => (P.filter (J.Adj x)).card) tp
  have card := card_sdiff_add_card_eq_card tp
  change s.card ≤ T.card
  omega

end Assignment61

/- Double coverage at every edge. -/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical
lemma double_of_minimal {n : ℕ} (G J : SimpleGraph (Fin n)) (subG : J ≤ G) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      ∀ x y, J.Adj x y → 2 ≤ ((univ.filter (J.Adj x)).filter (J.Adj y)).card := by
  intro Good fail least x y edge
  by_contra! few
  let L : SimpleGraph (Fin n) := {
    Adj a b := J.Adj a b ∧ ¬(a = x ∧ b = y) ∧ ¬(b = x ∧ a = y)
    symm := by
      constructor
      exact fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩
    loopless := by
      constructor
      exact fun _ e => e.1.ne rfl
  }
  have lt : L < J := lt_of_le_not_ge (fun _ _ h => h.1) fun h => (h edge).2.1 ⟨rfl,rfl⟩
  obtain ⟨F,sub,free,hit⟩ := least _ lt
  have none : ¬ ∃ c, F.Adj x c ∧ F.Adj y c := by
    rintro ⟨c,xc,yc⟩
    have cx := lt.le (sub xc)
    have cy := lt.le (sub yc)
    have only {z} (xz : J.Adj x z) (yz : J.Adj y z) : z = c := by
      apply (card_le_one.mp (show ((univ.filter (J.Adj x)).filter (J.Adj y)).card ≤ 1 by omega))
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,xz⟩,yz⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cx⟩,cy⟩
    apply fail
    refine ⟨F,sub.trans lt.le,free,?_⟩
    intro t tg tj
    by_cases h : x ∈ t ∧ y ∈ t
    · have cl : G.IsClique (↑(insert c t) : Set (Fin n)) := by
        rw [coe_insert]
        apply tg.1.1.insert
        intro z hz cz
        by_cases ex : x = z
        · exact ex ▸ subG cx.symm
        by_cases ey : y = z
        · exact ey ▸ subG cy.symm
        exact (cz (only (tj h.1 hz ex) (tj h.2 hz ey)).symm).elim
      have hc := tg.1.2 cl (subset_insert c t) (mem_insert_self c t)
      exact ⟨x,h.1,c,hc,xc⟩
    exact hit _ tg (fun _ ha _ hb ne =>
      ⟨tj ha hb ne,fun e => h ⟨e.1 ▸ ha,e.2 ▸ hb⟩,fun e => h ⟨e.1 ▸ hb,e.2 ▸ ha⟩⟩)
  let R : SimpleGraph (Fin n) := {
    Adj a b := F.Adj a b ∨ (a = x ∧ b = y) ∨ (b = x ∧ a = y)
    symm := by
      constructor
      exact fun _ _ e => e.imp Adj.symm Or.symm
    loopless := by
      constructor
      rintro _ (h|⟨rfl,e⟩|⟨rfl,e⟩)
      · exact h.ne rfl
      · exact edge.ne e
      exact edge.ne e
  }
  have le : R ≤ J := by
    rintro a b (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact lt.le (sub h)
    · exact edge
    exact edge.symm
  have drop {c} (ac : R.Adj x c) (bc : R.Adj y c) : False := by
    refine none ⟨c,?_,?_⟩
    · exact ac.resolve_right (fun q => q.elim (fun h => bc.ne h.2.symm) (fun h => ac.ne h.1.symm))
    · exact bc.resolve_right (fun q => q.elim (fun h => bc.ne h.2.symm) (fun h => ac.ne h.1.symm))
  refine fail ⟨R,le,?_,?_⟩
  · have old {a b c : Fin n} (ab : R.Adj a b) (ac : R.Adj a c) (bc : R.Adj b c) :
        F.Adj a b := by
      rcases ab with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · exact (drop ac bc).elim
      exact (drop bc ac).elim
    intro t tri
    obtain ⟨a,b,c,ab,ac,bc,eq⟩ := is3Clique_iff.mp tri
    exact free t (is3Clique_iff.mpr
      ⟨a,b,c,old ab ac bc,old ac ab bc.symm,old bc ab.symm ac.symm,eq⟩)
  intro t tg tj
  by_cases h : x ∈ t ∧ y ∈ t
  · exact ⟨x,h.1,y,h.2,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  have keep : L.IsClique (t : Set (Fin n)) := by
    intro a ha b hb ne
    exact ⟨tj ha hb ne,fun e => h ⟨e.1 ▸ ha,e.2 ▸ hb⟩,fun e => h ⟨e.1 ▸ hb,e.2 ▸ ha⟩⟩
  obtain ⟨a,ha,b,hb,e⟩ := hit _ tg keep
  exact ⟨a,ha,b,hb,Or.inl e⟩

end Assignment61

/- Strict link surplus at every nonempty minimal centre. -/
namespace Assignment61
open SimpleGraph Finset
open scoped Classical
theorem dense {n : ℕ}
    (G J : SimpleGraph (Fin n)) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    J ≤ G → ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      ∀ v u, J.Adj v u →
      let N := univ.filter (J.Adj v)
      (∀ x ∈ N, 2 ≤ (N.filter (J.Adj x)).card) →
      2*N.card + 2 ≤ ∑ x ∈ N, (N.filter (J.Adj x)).card := by
  intro Good sub bad minimal v u hvu N many
  by_contra! few
  let L : SimpleGraph (Fin n) := {
    Adj := fun x y => J.Adj x y ∧ x ≠ v ∧ y ≠ v
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => J.irrefl h.1⟩
  }
  have lt : L < J :=
    ⟨fun _ _ h => h.1, fun h => (@h v u hvu).2.1 rfl⟩
  obtain ⟨R, rsub, tf, hit⟩ := minimal L lt
  let E := {e : Finset (Fin n) // ∃ a ∈ N, ∃ b ∈ N, J.Adj a b ∧ e = {a,b}}
  obtain ⟨f,inj,mem⟩ := assign J N many (by omega)
  let red := fun e : E => ∃ a ∈ e.val, ∃ b ∈ e.val, R.Adj a b
  let A := N.filter (fun a => ∃ e : E, f e = a ∧ ¬ red e)
  have hA : A ⊆ N := filter_subset _ _
  have indep : R.IsIndepSet (A : Set (Fin n)) := by
    intro a ma b mb _ ab
    let e : E := ⟨{a,b},a,hA ma,b,hA mb,lt.le (rsub ab),rfl⟩
    have re : red e := ⟨a,mem_insert_self _ _,b,mem_insert_of_mem (mem_singleton_self _),ab⟩
    have h : f e ∈ ({a,b} : Finset _) := mem e
    have ga : f e ∈ A := by
      rw [mem_insert,mem_singleton] at h
      rcases h with ha|hb
      · exact ha.symm ▸ ma
      exact hb.symm ▸ mb
    obtain ⟨d,equal,no⟩ := (mem_filter.mp ga).2
    exact no ((inj equal).symm ▸ re)
  have hN {x} (hx : x ∈ A) := (mem_filter.mp (hA hx)).2
  have hvA : v ∉ A := fun h => J.irrefl (hN h)
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => R.Adj x y ∨ (x = v ∧ y ∈ A) ∨ (y = v ∧ x ∈ A)
    symm := ⟨fun _ _ e => e.elim (fun h => Or.inl h.symm)
      (fun h => Or.inr h.symm)⟩
    loopless := ⟨by
      intro x h
      rcases h with h | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
      · exact R.irrefl h
      · exact hvA ha
      · exact hvA ha⟩
  }
  have old {x y} (hx : x ≠ v) (hy : y ≠ v) (exy : F.Adj x y) : R.Adj x y :=
    exy.resolve_right (fun h => h.elim (fun e => hx e.1) (fun e => hy e.1))
  have leaf {y} (e : F.Adj v y) : y ∈ A := by
    rcases e with e | ⟨_, ha⟩ | ⟨_, ha⟩
    · exact ((rsub e).2.1 rfl).elim
    · exact ha
    · exact (hvA ha).elim
  have no_at {x y} (hx : F.Adj v x) (hy : F.Adj v y) (e : F.Adj x y) : False :=
    indep (leaf hx) (leaf hy) e.ne (old hx.ne.symm hy.ne.symm e)
  apply bad
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x y e
    rcases e with e | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · exact (rsub e).1
    · exact hN ha
    · exact (hN ha).symm
  · intro t ht
    obtain ⟨x,y,z,exy,exz,eyz,_⟩ := is3Clique_iff.mp ht
    by_cases hx : x = v
    · subst x; exact no_at exy exz eyz
    by_cases hy : y = v
    · subst y; exact no_at exy.symm eyz exz
    by_cases hz : z = v
    · subst z; exact no_at exz.symm eyz.symm exy
    exact tf _ (is3Clique_triple_iff.mpr ⟨old hx hy exy, old hx hz exz, old hy hz eyz⟩)
  · intro t ht clique
    by_cases hv : v ∈ t
    · have hbig : J.IsBigMaximalClique t := by
        refine ⟨⟨clique, ?_⟩, ht.2⟩
        intro q hq htq
        exact ht.1.2 (fun _ hx _ hy hxy => sub (hq hx hy hxy)) htq
      obtain ⟨a,ha,av⟩ := exists_mem_ne ht.2 v
      have na : a ∈ N := mem_filter.mpr ⟨mem_univ _,clique hv ha av.symm⟩
      have pair : ∃ b ∈ t, b ≠ v ∧ b ≠ a := by
        by_contra! no
        obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (many a na))
        obtain ⟨nz,az⟩ := mem_filter.mp hz
        have vz := (mem_filter.mp nz).2
        have cl : J.IsClique (↑(insert z t) : Set (Fin n)) := by
          rw [coe_insert]
          apply clique.insert
          intro x hx _
          by_cases eq : x = v
          · exact eq ▸ vz.symm
          exact (no x hx eq) ▸ az.symm
        have hzt : z ∈ t := hbig.1.2 cl (subset_insert z t) (mem_insert_self z t)
        exact az.ne (no z hzt vz.ne.symm).symm
      obtain ⟨b,hb,bv,ba⟩ := pair
      have nb : b ∈ N := mem_filter.mpr ⟨mem_univ _,clique hv hb bv.symm⟩
      let e : E := ⟨{a,b},a,na,b,nb,clique ha hb ba.symm,rfl⟩
      have subN : e.val ⊆ N := insert_subset na (singleton_subset_iff.mpr nb)
      have subt : e.val ⊆ t := insert_subset ha (singleton_subset_iff.mpr hb)
      by_cases re : red e
      · obtain ⟨z,hz,w,hw,zw⟩ := re
        exact ⟨z,subt hz,w,subt hw,Or.inl zw⟩
      have fe : f e ∈ A := mem_filter.mpr ⟨subN (mem e),e,rfl,re⟩
      exact ⟨v,hv,_,subt (mem e),Or.inr (Or.inl ⟨rfl,fe⟩)⟩
    · have not_v {x} (hx : x ∈ t) : x ≠ v := fun h => hv (h ▸ hx)
      obtain ⟨x,hx,y,hy,e⟩ :=
        hit t ht (fun _ ha _ hb hab => ⟨clique ha hb hab, not_v ha, not_v hb⟩)
      exact ⟨x,hx,y,hy,Or.inl e⟩

end Assignment61

open Finset SimpleGraph
open scoped Classical

theorem Order61.step1 : Order61.Goal1 := by
  intro n G bad
  obtain ⟨J,sub,fail,least,_tri,rigid⟩ := SignedCore151.minimal G bad
  have act := SignedCore151.active_of_minimal G J fail least
  have many := SignedCore151.many knownSeven151 G J sub fail least
  have hall : J.edgeFinset.card ≤ (J.cliqueFinset 3).card := by
    refine (Signed151.hall J rigid J.edgeFinset ?_).trans (card_le_card (filter_subset _ _))
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have xy : J.Adj x y := by simpa using he
      obtain ⟨z,xz,yz⟩ := act x y xy
      refine ⟨{x,y,z}, mem_cliqueFinset_iff.mpr
        (is3Clique_iff.mpr ⟨x,y,z,xy,xz,yz,rfl⟩),?_⟩
      exact SignedCore151.on_pair.mpr ⟨by simp,by simp,xy.ne⟩
  have two := Assignment61.double_of_minimal G J sub fail least
  refine ⟨J,sub,fail,least,hall,two,?_⟩
  intro v ne
  obtain ⟨u,hu⟩ := ne
  have vu : J.Adj v u := (mem_filter.mp hu).2
  refine ⟨(many v u vu).trans (card_le_card (filter_subset _ _)),?_⟩
  exact Assignment61.dense G J sub fail least v u vu
    (fun x hx => two v x (mem_filter.mp hx).2)


/- Recover the full neighbourhood bound at a high-score vertex. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

private lemma without_centre61 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S : Finset (Fin n)) (free : Free G S)
    (NS : univ.filter (G.Adj v) ⊆ S) (pos : (univ.filter (G.Adj v)).Nonempty) :
    v ∉ S := by
  intro vs
  obtain ⟨x,hx⟩ := pos
  have vx := (mem_filter.mp hx).2
  have start : G.IsClique (({v,x} : Finset (Fin n)) : Set (Fin n)) := by
    rw [coe_insert,coe_singleton,isClique_pair]
    exact fun _ => vx
  obtain ⟨T,ext,mx⟩ := Finite.exists_le_maximal
    (p := fun t : Finset (Fin n) => G.IsClique (t : Set (Fin n))) start
  apply free T ⟨mx,(card_pair vx.ne).ge.trans (card_le_card ext)⟩
  intro y hy
  by_cases vy : v = y
  · exact vy ▸ vs
  exact NS (mem_filter.mpr ⟨mem_univ _,mx.1 (ext (mem_insert_self _ _)) hy vy⟩)

private lemma squeeze_cost61 {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (cap : ∀ T, Free G T → T.card ≤ 12) (fr : Free G S)
    (maxi : ∀ x ∉ S, ¬ Free G (insert x S)) (lo : 9 ≤ S.card)
    (p : Fin n → ℕ) (pdef : ∀ x, p x = (univ.filter (Active G x)).card)
    (pressure : 240 + 91 ≤ (∑ y ∈ Sᶜ, (4 - weight G S y)) + 26*S.card -
        (∑ x ∈ S, (p x - 9))) :
    S.card = 12 ∧ (∑ y ∈ Sᶜ, (4 - weight G S y)) ≤ 24 := by
  let h := 12 - S.card
  have hi := cap S fr
  have cost := universal_slack G S h fr maxi (fun T f => by
    have := cap T f
    unfold h
    omega)
  simp only [← pdef] at cost
  have size : S.card = 12 := by
    unfold h at cost
    interval_cases S.card <;> omega
  have w := split_slack G S 0 (by decide) fr maxi (fun T f => by
    have := cap T f
    omega)
  exact ⟨size,by omega⟩

end Weighted151.P65

open Weighted151 Weighted151.P65 Finset SimpleGraph
open scoped Classical
set_option maxHeartbeats 1400000 in
theorem Order61.step2 : Order61.Goal2 := by
  intro n G J v V N A p free w P M h hn cap deg pos dia sub two low q score
  have act (x y : Fin n) (xy : J.Adj x y) : Active G x y := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < _ from lt_of_lt_of_le (by decide : 0 < 2) (two x y xy))
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    exact ⟨sub xy,z,sub (mem_filter.mp h1).2,sub h2⟩
  let U := univ.filter (Active G v)
  have PA : P ⊆ U := fun x hx =>
    mem_filter.mpr ⟨mem_univ _,act v x (mem_filter.mp hx).2⟩
  have UN : U ⊆ N v := fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩
  have PN := PA.trans UN
  have large (x : Fin n) (hx : x ∈ P) :
      8 ≤ (univ.filter (J.Adj x)).card ∧ (univ.filter (J.Adj x)).card ≤ p x := by
    have vx : J.Adj v x := (mem_filter.mp hx).2
    refine ⟨low x ⟨v,mem_filter.mpr ⟨mem_univ _,vx.symm⟩⟩,card_le_card ?_⟩
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,act _ _ (mem_filter.mp ha).2⟩
  have freeN : Free G (N v) := starCap65 G v
  let pool := univ.filter (fun T : Finset (Fin n) => N v ⊆ T ∧ Free G T)
  have init : N v ∈ pool := mem_filter.mpr ⟨mem_univ _,Subset.refl _,freeN⟩
  obtain ⟨S,hS,big⟩ := exists_max_image pool Finset.card ⟨N v,init⟩
  obtain ⟨NS,fr⟩ := (mem_filter.mp hS).2
  have PS := PN.trans NS
  have maxi : ∀ x ∉ S, ¬ Free G (insert x S) := by
    intro x hx f
    have inpool : insert x S ∈ pool :=
      mem_filter.mpr ⟨mem_univ _,NS.trans (subset_insert x S),f⟩
    have bound := big _ inpool
    rw [card_insert_of_notMem hx] at bound
    omega
  have out := without_centre61 G v S fr NS
    (card_pos.mp (lt_of_lt_of_le (by omega : 0 < P.card) (card_le_card PN)))
  let i := fun x => (S.filter (G.Adj x)).card
  have extra (x) (hx : x ∈ S) (no : ¬G.Adj v x) : 5 ≤ p x ∧ 1 ≤ i x := by
    have ne : v ≠ x := fun e => out (e.symm ▸ hx)
    obtain ⟨y,vy,xy⟩ := dia v x ne no
    have inside := NS (mem_filter.mpr ⟨mem_univ _,vy⟩)
    have pl : 0 < p x := card_pos.mpr ⟨y,mem_filter.mpr
      ⟨mem_univ _,internal_active G S fr hx inside xy⟩⟩
    exact ⟨(pos x).resolve_left pl.ne',card_pos.mpr ⟨y,mem_filter.mpr ⟨inside,xy⟩⟩⟩
  let f := fun x => min 9 (p x) + i x
  have lower : 8*P.card+h+M ≤ ∑ x ∈ P, f x := by
    have hsplit : h = ∑ x ∈ P, if 9 ≤ (univ.filter (J.Adj x)).card then 1 else 0 := by
      unfold h
      exact card_filter _ _
    rw [hsplit,mul_comm]
    unfold M
    simp only [f,sum_add_distrib]
    have aux : P.card * 8 = ∑ _x ∈ P, 8 := by simp
    rw [aux,← sum_add_distrib]
    apply Nat.add_le_add
    · apply sum_le_sum
      intro x hx
      obtain ⟨a,b⟩ := large x hx
      split <;> omega
    · refine sum_le_sum fun x _ => card_le_card ?_
      intro y hy
      exact mem_filter.mpr ⟨PS (mem_filter.mp hy).1,sub (mem_filter.mp hy).2⟩
  let subcost := fun x => min 4 (p x) + 2*(12 - (N x).card)
  let B := S \ P
  have rebate : (∑ x ∈ B, subcost x) + (U \ P).card + 2*(S \ N v).card ≤
      (∑ x ∈ B, f x) + 2*(∑ x ∈ B, (12 - (N x).card)) := by
    have eq₁ : B.filter (Active G v) = U \ P := by
      ext x
      simp only [B,U,mem_sdiff,mem_filter,mem_univ,true_and]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h =>
        ⟨⟨NS (mem_filter.mpr ⟨mem_univ _,h.1.1⟩),h.2⟩,h.1⟩⟩
    have eq₂ : B.filter (fun x => ¬G.Adj v x) = S \ N v := by
      ext x
      simp only [B,N,mem_sdiff,mem_filter,mem_univ,true_and]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
        ⟨⟨h.1,fun xp => h.2 (mem_filter.mp (PN xp)).2⟩,h.2⟩⟩
    rw [← eq₁,← eq₂,card_filter,card_filter,mul_sum,mul_sum,
        ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    unfold subcost f
    by_cases vx : G.Adj v x
    · rw [if_neg (not_not.mpr vx)]
      by_cases actv : Active G v x
      · obtain ⟨_,z,vz,xz⟩ := id actv
        have xact : 0 < p x := card_pos.mpr ⟨v,mem_filter.mpr
          ⟨mem_univ _,vx.symm,z,xz,vz⟩⟩
        rw [if_pos actv]
        have := (pos x).resolve_left xact.ne'
        omega
      · rw [if_neg actv]
        omega
    · have pair := extra x (mem_sdiff.mp hx).1 vx
      rw [if_neg (show ¬Active G v x from fun ax => vx ax.1),if_pos vx]
      omega
  have saving : 2*(∑ x ∈ S, (N x).card) + 2*(∑ x ∈ B, (12 - (N x).card))
      ≤ 24*S.card := by
    have add : (∑ x ∈ S, (N x).card) + (∑ x ∈ S, (12 - (N x).card)) = S.card * 12 := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _x ∈ S, 12 := sum_congr rfl (fun x _ => Nat.add_sub_of_le (deg x))
        _ = _ := by simp
    have le : (∑ x ∈ B, (12 - (N x).card)) ≤ (∑ x ∈ S, (12 - (N x).card)) :=
      sum_le_sum_of_subset sdiff_subset
    omega
  have vweight : weight G S v = 2*(N v).card - U.card := by
    have ea : S.filter (Active G v) = U := by
      ext x
      exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
        fun h => mem_filter.mpr ⟨NS (UN h),(mem_filter.mp h).2⟩⟩
    have en : S.filter (G.Adj v) = N v := by
      ext x
      exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
        fun h => mem_filter.mpr ⟨NS h,(mem_filter.mp h).2⟩⟩
    unfold weight
    rw [ea,en]
  have vpart := sum_erase_add (s := Sᶜ) (fun y => weight G S y - 4) (mem_compl.mpr out)
  have ae (T : Finset (Fin n)) (x : Fin n) : T.filter (A x) = T.filter (Active G x) := by
    ext y
    simp only [mem_filter]
    rfl
  have pe (x) : p x = (univ.filter (Active G x)).card := congrArg Finset.card (ae _ _)
  have we (T : Finset V) (y) : w T y = weight G T y := by
    unfold w weight
    rw [ae]
  have exactw := weighted_exact65 G S fr
  simp only [← pe] at exactw
  change 4*n + (∑ x ∈ S,p x) + (∑ x ∈ S,i x) + (∑ y ∈ Sᶜ, (weight G S y - 4)) =
    (∑ y ∈ Sᶜ, (4 - weight G S y)) + 4*S.card + 2*(∑ x ∈ S, (N x).card) at exactw
  have sumcap : (∑ x ∈ S, (p x - 9)) + (∑ x ∈ S, f x) =
      (∑ x ∈ S, p x) + (∑ x ∈ S, i x) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by unfold f; omega
  have fpart : (∑ x ∈ B, f x) + (∑ x ∈ P, f x) = ∑ x ∈ S, f x := sum_sdiff PS
  have cA := card_sdiff_add_card_eq_card PA
  have cN := card_sdiff_add_card_eq_card NS
  have close : 240 + (M + 7*P.card+h) + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
      (∑ x ∈ B, subcost x) + (∑ x ∈ S, (p x - 9)) ≤
      (∑ y ∈ Sᶜ, (4 - weight G S y)) + 26*S.card := by omega
  obtain ⟨size,cost⟩ := squeeze_cost61 G S cap fr maxi (q.trans (card_le_card PS)) p
    pe (by omega)
  simp only [ae,we]
  refine ⟨S,size,fr,out,PS,PA,fun x hx => (large x hx).1.trans (large x hx).2,?_,cost,?_⟩
  · intro x hx px
    by_contra no
    have := extra x (mem_sdiff.mp hx).1 no
    omega
  · change M + 7*P.card + h + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
        (∑ x ∈ B, subcost x) ≤ 72 + (∑ y ∈ Sᶜ, (4 - weight G S y))
    omega

/- The total charge allowed for missing private mates and for skipped rows. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

noncomputable def missed61 (G : SimpleGraph (Fin n)) (S P : Finset (Fin n)) :=
  P.filter fun a => ¬ ∃ x, Private G S a x

noncomputable def deficit61 (G : SimpleGraph (Fin n)) (s : Fin n) :=
  12 - (univ.filter (G.Adj s)).card

noncomputable def excess61 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) :=
  ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)

lemma charged61 (G : SimpleGraph (Fin n)) (S P : Finset (Fin n)) :
    (∑ a ∈ P, charge G S a) + (missed61 G S P).card = P.card := by
  have pos : ∑ a ∈ P, charge G S a = (P.filter fun a => ∃ x, Private G S a x).card := by
    rw [card_filter]
    apply sum_congr rfl
    intro a _
    unfold charge Private
    split <;> rfl
  rw [pos]
  exact card_filter_add_card_filter_not (s := P) (fun a => ∃ x, Private G S a x)

lemma count61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (size : S.card = 12) (free : Free G S) (stable : Stable G S) (sub : P ⊆ S)
    (short :
      P.card + 24 + excess61 G v S +
        (∑ x ∈ S \ P, (min 4 (univ.filter (Active G x)).card + 2*deficit61 G x)) <
        15 + ∑ y ∈ Sᶜ, (4 - weight G S y)) :
    let L := S \ P
    let T := L.filter (Good G S)
    let C := missed61 G S P
    let K := P.filter fun a => Weighted151.P65.Q G S a = ∅
    let H := (L.filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u)
    let fee := ∑ x ∈ L, min 4 (univ.filter (Active G x)).card
    let D := ∑ x ∈ L, deficit61 G x
    let total := P.card + 2*(L.card - T.card) + C.card + K.card + H.card +
      excess61 G v S + fee + 2*D
    total ≤ 14 ∧ (total = 14 → ∀ a ∈ P, ∀ x, Q G S a = {x} →
      weight G S x ≤ 3 ∧ (¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b)) := by
  intro L T C K H fee D total
  obtain ⟨saved,tight⟩ := save62 G S P free stable sub
  have m := charged61 G S P
  have part : T.card + (L.filter fun a => ¬ Good G S a).card = L.card :=
    card_filter_add_card_filter_not (s := L) (Good G S)
  rw [sum_add_distrib,← mul_sum] at short
  dsimp only [total,D,fee,K,C,H,L] at *
  constructor
  · omega
  intro eq
  apply tight
  omega

end Weighted151.P65

/- A private replacement excludes any second replacement at the same anchor. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

lemma notPrivatePivot61 {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (a x u : Fin n)
    (ha : a ∈ S) (priv : Private G S a u) (ne : x ≠ u) : x ∉ Q G S a := by
  intro hx
  have qu : u ∈ Q G S a := by
    refine mem_filter.mpr ⟨mem_compl.mpr priv.1,?_⟩
    by_contra bad
    obtain ⟨y,my,ya,_,_⟩ := failed free (mem_filter.mpr ⟨ha,priv.2.1⟩) bad
    exact ya (priv.2.2.2 y (mem_filter.mp my).1 (mem_filter.mp my).2)
  exact priv.2.2.1 ⟨priv.2.1,x,(joined stable ha hx qu ne).1.symm,
    (mem_filter.mp (old_block free stable ha hx).1).2.symm⟩

end Weighted151.P65

/- Two-element covers of the blocking cliques of a row of weight four. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

def Cover61 (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) (T : Finset (Fin n)) : Prop :=
  T.card = 2 ∧ T ⊆ S.filter (G.Adj x) ∧
  Free G (insert x (S \ T)) ∧
  G.IsIndepSet (((S \ T).filter (G.Adj x)) : Set (Fin n)) ∧
  ∀ y ∈ (S \ T).filter (G.Adj x), ∃ a ∈ T, G.Adj y a

private lemma residual61 {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {x : Fin n}
    (free : Free G S) (R : Finset (Fin n)) (inc : R ⊆ S.filter (G.Adj x))
    (size : (S.filter (G.Adj x)).card = R.card + 2)
    (ind : G.IsIndepSet (R : Set (Fin n)))
    (near : ∀ y ∈ R, ∃ a ∈ S.filter (G.Adj x), G.Adj y a) :
    Cover61 G S x (S.filter (G.Adj x) \ R) := by
  let N := S.filter (G.Adj x)
  let T := N \ R
  have eq : (S \ T).filter (G.Adj x) = R := by
    ext y
    constructor
    · intro h
      obtain ⟨ys,xy⟩ := mem_filter.mp h
      obtain ⟨ys,yt⟩ := mem_sdiff.mp ys
      by_contra yr
      exact yt (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ys,xy⟩,yr⟩)
    · intro h
      obtain ⟨ys,xy⟩ := mem_filter.mp (inc h)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ys,fun t => (mem_sdiff.mp t).2 h⟩,xy⟩
  have hit (y : Fin n) (hy : y ∈ R) : ∃ a ∈ T, G.Adj y a := by
    obtain ⟨a,ha,ya⟩ := near y hy
    exact ⟨a,mem_sdiff.mpr ⟨ha,fun ar => ind hy ar ya.ne ya⟩,ya⟩
  refine ⟨by rw [card_sdiff_of_subset inc,size]; omega,sdiff_subset,?_,?_,?_⟩
  · by_contra bad
    obtain ⟨C,cl,sub,xc⟩ := blocked free sdiff_subset bad
    have kept {y} (yc : y ∈ C) (yx : y ≠ x) : y ∈ R := by
      rw [← eq]
      exact mem_filter.mpr ⟨(mem_insert.mp (sub yc)).resolve_left yx,cl.1.1 xc yc yx.symm⟩
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (C.erase x).card by
      rw [card_erase_of_mem xc]; have := cl.2; omega)
    obtain ⟨yx,yc⟩ := mem_erase.mp hy
    have yr := kept yc yx
    obtain ⟨a,ha,ya⟩ := hit y yr
    obtain ⟨z,zc,az⟩ := misses cl a
    have zx : z ≠ x := fun e => az (e.symm ▸ (mem_filter.mp (mem_sdiff.mp ha).1).2.symm)
    have zy : z ≠ y := fun e => az (e.symm ▸ ya.symm)
    exact ind (kept zc zx) yr zy (cl.1.1 zc yc zy)
  · rw [eq]; exact ind
  · rw [eq]; exact hit

/-- With four active neighbours, every one of them has a neighbour within the four. -/
private lemma noIso61 {G : SimpleGraph (Fin n)} {N : Finset (Fin n)}
    (size : N.card = 4)
    (step : ∀ a ∈ N, ∃ c ∈ N, c ≠ a ∧ ¬ G.Adj a c ∧ ∃ b ∈ N, b ≠ a ∧ G.Adj c b) :
    ∀ a ∈ N, ∃ b ∈ N, G.Adj a b := by
  intro a ha
  by_contra! iso
  obtain ⟨c,hc,ca,_,b,hb,ba,cb⟩ := step a ha
  obtain ⟨d,hd,db,bd,e,he,eb,de⟩ := step b hb
  have da : d ≠ a := fun h => iso e he (h ▸ de)
  have dc : d ≠ c := fun h => bd (h.symm ▸ cb.symm)
  have all : N = {a,b,c,d} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ha (insert_subset hb
      (insert_subset hc (singleton_subset_iff.mpr hd))))
    rw [size,card_insert_of_notMem (by simp [ba.symm,ca.symm,da.symm]),
      card_insert_of_notMem (by simp [cb.ne.symm,db.symm]),card_pair dc.symm]
  obtain ⟨u,hu,uc,_,w,hw,wc,uw⟩ := step c hc
  have ua : u ≠ a := fun h => iso w hw (h ▸ uw)
  have wa : w ≠ a := fun h => iso u hu (h ▸ uw.symm)
  simp only [all,mem_insert,mem_singleton,ua,wa,uc,wc,false_or] at hu hw
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;>
    first | exact G.irrefl uw | exact bd uw | exact bd uw.symm

lemma pairCover61 (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n)
    (free : Free G S) (stable : Stable G S) (out : x ∉ S) (wt : weight G S x = 4)
    (no : ∀ a ∈ S, x ∉ Q G S a) :
    ∃ T, Cover61 G S x T ∧ G.IsIndepSet (T : Set (Fin n)) ∧
      ((∃ a ∈ S, Active G x a) → ∃ U, Cover61 G S x U ∧ G.IsIndepSet (U : Set (Fin n)) ∧ U ≠ T) := by
  let N := S.filter (G.Adj x)
  let A := S.filter (Active G x)
  have ia : A ⊆ N := fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have size : N.card ≤ 4 := (weight_lower G S x).trans wt.le
  change 2*N.card - A.card = 4 at wt
  have step (a) (ha : a ∈ N) := failed free ha (fun good =>
    no a (mem_filter.mp ha).1 (mem_filter.mpr ⟨mem_compl.mpr out,good⟩))
  obtain ⟨a,ha⟩ := neighbor free (stable.1 x out)
  have edgeA {u v : Fin n} (hu : u ∈ N) (hv : v ∈ N) (uv : G.Adj u v) : u ∈ A := by
    obtain ⟨us,xu⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨us,xu,v,(mem_filter.mp hv).2,uv⟩
  by_cases two : N.card = 2
  · have sz : N.card = (∅ : Finset (Fin n)).card + 2 := by simp [two]
    refine ⟨_,residual61 free ∅ (empty_subset _) sz ?_ ?_,?_,?_⟩
    · exact fun _ h => (notMem_empty _ h).elim
    · simp
    · intro y hy z hz _ yz
      have : 0 < A.card := card_pos.mpr ⟨y,edgeA (mem_sdiff.mp hy).1 (mem_sdiff.mp hz).1 yz⟩
      omega
    rintro ⟨z,hz,xz⟩
    have : 0 < A.card := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,xz⟩⟩
    omega
  by_cases three : N.card = 3
  · have diff : (N \ A).card = 1 := by
      rw [card_sdiff_of_subset ia]
      omega
    obtain ⟨d,eq⟩ := card_eq_one.mp diff
    have hd : d ∈ N := (mem_sdiff.mp (show d ∈ N \ A by simp [eq])).1
    obtain ⟨c,hc,cd,_,ext⟩ := step d hd
    have ac : Active G x c := by
      by_contra miss
      have m : c ∈ N \ A := mem_sdiff.mpr ⟨hc,fun h => miss (mem_filter.mp h).2⟩
      exact cd (mem_singleton.mp (eq ▸ m))
    obtain ⟨b,hb,_,cb⟩ := ext ac
    have keep (u : Fin n) (hu : u ∈ N) (v : Fin n) (hv : v ∈ N) (uv : G.Adj u v) :
        Cover61 G S x (N \ {u}) := by
      apply residual61 free {u} (singleton_subset_iff.mpr hu)
      · change N.card = _
        simp [three]
      · intro y hy z hz ne
        exact (ne ((mem_singleton.mp hy).trans (mem_singleton.mp hz).symm)).elim
      · intro y hy
        obtain rfl := mem_singleton.mp hy
        exact ⟨v,hv,uv⟩
    have safe (u : Fin n) (hu : u ∈ A) : G.IsIndepSet (↑(N \ {u}) : Set (Fin n)) := by
      intro y hy z hz yz e
      obtain ⟨ym,ny⟩ := mem_sdiff.mp hy
      obtain ⟨zm,nz⟩ := mem_sdiff.mp hz
      have big := (triple (edgeA ym zm e) (edgeA zm ym e.symm) hu yz
        (fun h => ny (mem_singleton.mpr h)) (fun h => nz (mem_singleton.mpr h))).1
      omega
    refine ⟨_,keep c hc b hb cb,safe c (edgeA hc hb cb),
      fun _ => ⟨_,keep b hb c hc cb.symm,safe b (edgeA hb hc cb.symm),?_⟩⟩
    intro e
    have m : c ∈ N \ {b} := mem_sdiff.mpr ⟨hc,fun h => cb.ne (mem_singleton.mp h)⟩
    rw [e] at m
    exact (mem_sdiff.mp m).2 (mem_singleton_self _)
  have four : N.card = 4 := by omega
  have step4 : ∀ d ∈ N, ∃ c ∈ N, c ≠ d ∧ ¬ G.Adj d c ∧
      ∃ b ∈ N, b ≠ d ∧ G.Adj c b := by
    intro d hd
    obtain ⟨c,hc,cd,dc,f⟩ := step d hd
    refine ⟨c,hc,cd,dc,f ?_⟩
    by_contra miss
    have h : N.card + 1 ≤ weight G S x := lone_lower hc miss
    change N.card + 1 ≤ 2*N.card - A.card at h
    omega
  have near := noIso61 four step4
  have keep (u v : Fin n) (hu : u ∈ N) (hv : v ∈ N) (uv : u ≠ v) (miss : ¬G.Adj u v) :
      Cover61 G S x (N \ {u,v}) := by
    have inc : ({u,v} : Finset (Fin n)) ⊆ N :=
      insert_subset hu (singleton_subset_iff.mpr hv)
    apply residual61 free {u,v} inc
    · change N.card = _
      rw [four,card_pair uv]
    · intro y hy z hz _ yz
      simp only [mem_coe,mem_insert,mem_singleton] at hy hz
      rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
        first | exact G.irrefl yz | exact miss yz | exact miss yz.symm
    · exact fun y hy => near y (inc hy)
  obtain ⟨c,hc,ca,ac,b,hb,ba,cb⟩ := step4 a ha
  have sz : ({a,b,c} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem (by simp [ba.symm,ca.symm]),card_pair cb.ne.symm]
  obtain ⟨d,hd,miss⟩ := not_subset.mp (show ¬N ⊆ {a,b,c} from fun h => by
    have := card_le_card h; omega)
  simp only [mem_insert,mem_singleton,not_or] at miss
  obtain ⟨da,db,dc⟩ : d ≠ a ∧ d ≠ b ∧ d ≠ c := miss
  have all : N = {a,b,c,d} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ha (insert_subset hb
      (insert_subset hc (singleton_subset_iff.mpr hd))))
    rw [four,card_insert_of_notMem (by simp [ba.symm,ca.symm,da.symm]),
      card_insert_of_notMem (by simp [cb.ne.symm,db.symm]),card_pair dc.symm]
  have matchPair (u v w z : Fin n) (hu : u ∈ N) (hv : v ∈ N) (hw : w ∈ N) (hz : z ∈ N)
      (uv : u ≠ v) (wz : w ≠ z) (uw : u ≠ w) (uz : u ≠ z) (vw : v ≠ w) (vz : v ≠ z)
      (e : ¬G.Adj u v) (f : ¬G.Adj w z) :
      ∃ T, Cover61 G S x T ∧ G.IsIndepSet (T : Set (Fin n)) ∧
        ((∃ a ∈ S, Active G x a) → ∃ U, Cover61 G S x U ∧ G.IsIndepSet (U : Set (Fin n)) ∧ U ≠ T) := by
    have eq1 : N \ {u,v} = {w,z} := by
      symm
      have one := keep u v hu hv uv e
      apply eq_of_subset_of_card_le
      · exact insert_subset (mem_sdiff.mpr ⟨hw,by simp [uw.symm,vw.symm]⟩)
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hz,by simp [uz.symm,vz.symm]⟩))
      rw [one.1,card_pair wz]
    have eq2 : N \ {w,z} = {u,v} := by
      symm
      have one := keep w z hw hz wz f
      apply eq_of_subset_of_card_le
      · exact insert_subset (mem_sdiff.mpr ⟨hu,by simp [uw,uz]⟩)
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hv,by simp [vw,vz]⟩))
      rw [one.1,card_pair uv]
    have ind (r t : Fin n) (miss : ¬G.Adj r t) :
        G.IsIndepSet (↑({r,t} : Finset (Fin n)) : Set (Fin n)) := by
      intro y hy z hz _ yz
      simp only [mem_coe,mem_insert,mem_singleton] at hy hz
      rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
        first | exact G.irrefl yz | exact miss yz | exact miss yz.symm
    refine ⟨_,keep u v hu hv uv e,eq1.symm ▸ ind w z f,
      fun _ => ⟨_,keep w z hw hz wz f,eq2.symm ▸ ind u v e,?_⟩⟩
    intro same
    rw [eq1,eq2] at same
    have : u ∈ ({w,z} : Finset (Fin n)) := same ▸ mem_insert_self _ _
    simp [uw,uz] at this
  by_cases bd : G.Adj b d
  · have ab : ¬G.Adj a b := by
      obtain ⟨u,hu,ub,bu,_⟩ := step4 b hb
      simp only [all,mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl
      · exact fun h => bu h.symm
      · exact (ub rfl).elim
      · exact (bu cb.symm).elim
      · exact (bu bd).elim
    have ad : G.Adj a d := by
      obtain ⟨u,hu,au⟩ := near a ha
      simp only [all,mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl <;>
        first | exact (G.irrefl au).elim | exact (ab au).elim | exact (ac au).elim | exact au
    have cd : ¬G.Adj c d := by
      obtain ⟨u,hu,ud,du,_⟩ := step4 d hd
      simp only [all,mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl <;>
        first | exact (ud rfl).elim | exact (du ad.symm).elim | exact (du bd.symm).elim |
          exact fun h => du h.symm
    exact matchPair a b c d ha hb hc hd ba.symm dc.symm ca.symm da.symm cb.ne.symm db.symm ab cd
  exact matchPair a c b d ha hc hb hd ca.symm db.symm ba.symm da.symm cb.ne dc.symm ac bd

end Weighted151.P65

/- Pair exchanges at two covered anchors. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

private lemma tripleBlocked61 {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (cap : ∀ T, Free G T → T.card ≤ S.card) {x a b u w : Fin n}
    (out : x ∉ S) (cov : Cover61 G S x {a,b}) (uo : u ∉ S) (wo : w ∉ S)
    (xu : x ≠ u) (xw : x ≠ w) (uw : u ≠ w) :
    ∃ T, G.IsBigMaximalClique T ∧ ∀ d ∈ T, d = x ∨ d = u ∨ d = w ∨ d ∈ S \ {a,b} := by
  let B := S \ {a,b}
  have sub : B ⊆ S := sdiff_subset
  have inc : ({a,b} : Finset (Fin n)) ⊆ S := cov.2.1.trans (filter_subset _ _)
  have no : ¬ Free G (insert x (insert u (insert w B))) := by
    intro yes
    have ub := cap _ yes
    have wb : w ∉ B := fun h => wo (sub h)
    have ub' : u ∉ insert w B := fun h => uo (sub ((mem_insert.mp h).resolve_left uw))
    have xb : x ∉ insert u (insert w B) := fun h =>
      out (sub ((mem_insert.mp ((mem_insert.mp h).resolve_left xu)).resolve_left xw))
    have size : B.card = S.card - 2 := by
      unfold B
      rw [card_sdiff_of_subset inc,cov.1]
    rw [card_insert_of_notMem xb,card_insert_of_notMem ub',card_insert_of_notMem wb,size] at ub
    omega
  unfold Free at no
  push Not at no
  obtain ⟨T,cl,inside⟩ := no
  exact ⟨T,cl,fun d ht => by simpa only [mem_insert] using inside ht⟩

/-- A private mate sees neither a covering row nor a remaining anchor. -/
private lemma privateMiss61 {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x a b u : Fin n} (cov : Cover61 G S x {a,b}) (pa : Private G S a u) :
    x ≠ u ∧ ¬ G.Adj u x ∧ ∀ d ∈ S \ {a,b}, ¬ G.Adj u d := by
  have ab : a ≠ b := by
    intro eq
    have := cov.1
    simp [eq] at this
  obtain ⟨bs,xb⟩ := mem_filter.mp (cov.2.1 (by simp : b ∈ ({a,b} : Finset (Fin n))))
  have xa := (mem_filter.mp (cov.2.1 (mem_insert_self _ _))).2
  refine ⟨fun h => ab (pa.2.2.2 b bs (h ▸ xb)).symm,
    fun h => pa.2.2.1 ⟨pa.2.1,x,h,xa.symm⟩,?_⟩
  intro d hd ud
  obtain ⟨ds,dn⟩ := mem_sdiff.mp hd
  exact dn (mem_insert.mpr (.inl (pa.2.2.2 d ds ud)))

/-- Every covered pair of private anchors requires a lone edge of mates. -/
lemma forcePair61 (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (cap : ∀ T, Free G T → T.card ≤ S.card) (x a b u w : Fin n)
    (out : x ∉ S) (cov : Cover61 G S x {a,b}) (pa : Private G S a u)
    (pb : Private G S b w) : G.Adj u w ∧ ¬ Active G u w := by
  have bs := (mem_filter.mp (cov.2.1 (by simp : b ∈ ({a,b} : Finset (Fin n))))).1
  have ab : a ≠ b := by
    intro eq
    have := cov.1
    simp [eq] at this
  have uw : u ≠ w := fun h => ab (pa.2.2.2 b bs (h.symm ▸ pb.2.1)).symm
  obtain ⟨xu,mx,mu⟩ := privateMiss61 cov pa
  have rev : Cover61 G S x {b,a} := by rw [pair_comm]; exact cov
  obtain ⟨xw,mx',mw⟩ := privateMiss61 rev pb
  rw [pair_comm b a] at mw
  obtain ⟨T,cl,inside⟩ := tripleBlocked61 cap out cov pa.1 pb.1 xu xw uw
  have allU (ut : u ∈ T) (d : Fin n) (dt : d ∈ T) (du : d ≠ u) : d = w := by
    have ud := cl.1.1 ut dt du.symm
    rcases inside d dt with rfl | h | h | h
    · exact (mx ud).elim
    · exact (du h).elim
    · exact h
    · exact (mu d h ud).elim
  have ut : u ∈ T := by
    by_contra nu
    have wt : w ∈ T := by
      by_contra nw
      apply cov.2.2.1 T cl
      intro d dt
      rcases inside d dt with h | h | h | h
      · exact mem_insert.mpr (.inl h)
      · exact (nu (h ▸ dt)).elim
      · exact (nw (h ▸ dt)).elim
      · exact mem_insert_of_mem h
    obtain ⟨d,dt,dw⟩ := exists_mem_ne cl.2 w
    have wd := cl.1.1 wt dt dw.symm
    rcases inside d dt with rfl | h | h | h
    · exact mx' wd
    · exact nu (h ▸ dt)
    · exact dw h
    · exact mw d h wd
  obtain ⟨d,dt,du⟩ := exists_mem_ne cl.2 u
  have wt : w ∈ T := allU ut d dt du ▸ dt
  refine ⟨cl.1.1 ut wt uw,?_⟩
  rintro ⟨_,z,uz,wz⟩
  obtain ⟨c,ct,zc⟩ := misses cl z
  have cu : c ≠ u := fun h => zc (h.symm ▸ uz.symm)
  exact zc ((allU ut c ct cu).symm ▸ wz.symm)

/-- Two distinct rows cannot use the same pair if even one endpoint is private. -/
lemma distinctPair61 (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (cap : ∀ T, Free G T → T.card ≤ S.card) (x y a b u : Fin n)
    (outx : x ∉ S) (outy : y ∉ S) (covx : Cover61 G S x {a,b})
    (covy : Cover61 G S y {a,b}) (pa : Private G S a u) : x = y := by
  by_contra xy
  obtain ⟨xu,mx,mu⟩ := privateMiss61 covx pa
  obtain ⟨yu,my,_⟩ := privateMiss61 covy pa
  obtain ⟨T,cl,inside⟩ := tripleBlocked61 cap outx covx outy pa.1 xy xu yu
  have nu : u ∉ T := by
    intro ut
    obtain ⟨d,dt,du⟩ := exists_mem_ne cl.2 u
    have ud := cl.1.1 ut dt du.symm
    rcases inside d dt with rfl | rfl | h | h
    · exact mx ud
    · exact my ud
    · exact du h
    · exact mu d h ud
  have xt : x ∈ T := by
    by_contra nx
    apply covy.2.2.1 T cl
    intro d dt
    rcases inside d dt with h | h | h | h
    · exact (nx (h ▸ dt)).elim
    · exact mem_insert.mpr (.inl h)
    · exact (nu (h ▸ dt)).elim
    · exact mem_insert_of_mem h
  have rem (d : Fin n) (dt : d ∈ T) (dx : d ≠ x) (dy : d ≠ y) :
      d ∈ (S \ {a,b}).filter (G.Adj x) :=
    mem_filter.mpr ⟨(((inside d dt).resolve_left dx).resolve_left dy).resolve_left
      (fun e => nu (e ▸ dt)),cl.1.1 xt dt dx.symm⟩
  have pick : ∃ p ∈ ({a,b} : Finset (Fin n)), ∀ d ∈ T, d ≠ x → d ≠ y → G.Adj d p := by
    by_cases someLeft : ∃ z ∈ T, z ≠ x ∧ z ≠ y
    · obtain ⟨z,zt,zx,zy⟩ := someLeft
      have zr := rem z zt zx zy
      obtain ⟨p,hp,zp⟩ := covx.2.2.2.2 z zr
      refine ⟨p,hp,?_⟩
      intro d dt dx dy
      by_cases dz : d = z
      · exact dz.symm ▸ zp
      exact (covx.2.2.2.1 (rem d dt dx dy) zr dz (cl.1.1 dt zt dz)).elim
    exact ⟨a,mem_insert_self _ _,fun d dt dx dy => (someLeft ⟨d,dt,dx,dy⟩).elim⟩
  obtain ⟨p,hp,all⟩ := pick
  obtain ⟨d,dt,pd⟩ := misses cl p
  have dx : d ≠ x := fun e => pd (e.symm ▸ (mem_filter.mp (covx.2.1 hp)).2.symm)
  have dy : d ≠ y := fun e => pd (e.symm ▸ (mem_filter.mp (covy.2.1 hp)).2.symm)
  exact pd (all d dt dx dy).symm

end Weighted151.P65

/- Count the ordered covers supported on private anchors by a triangle-free relation. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

private lemma crossCount61 (K I : Finset (Fin n)) (E : Fin n → Fin n → Prop)
    (sym : ∀ a b, E a b → E b a) (sub : I ⊆ K)
    (ind : ∀ a ∈ I, ∀ b ∈ I, ¬ E a b) :
    ((K ×ˢ K).filter fun p => E p.1 p.2).card ≤ 2 * ∑ a ∈ K \ I, (K.filter (E a)).card := by
  have small : (∑ a ∈ I, (K.filter (E a)).card) ≤ ∑ a ∈ K \ I, (K.filter (E a)).card := by
    calc
      _ = ∑ a ∈ I, ((K \ I).filter (E a)).card := by
        refine sum_congr rfl ?_
        intro a ha
        congr 1
        ext b
        simp only [mem_filter,mem_sdiff]
        exact ⟨fun h => ⟨⟨h.1,fun hb => ind a ha b hb h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
      _ = ∑ b ∈ K \ I, (I.filter (E b)).card := by
        simp only [card_filter]
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun a _ =>
          if_congr ⟨sym a b,sym b a⟩ rfl rfl
      _ ≤ _ := sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ sub)
  have total := sum_sdiff (f := fun a => (K.filter (E a)).card) sub
  have count : ((K ×ˢ K).filter fun p => E p.1 p.2).card = ∑ a ∈ K, (K.filter (E a)).card := by
    simp only [card_filter,sum_product]
  omega

private lemma mantelCount61 (K : Finset (Fin n)) (E : Fin n → Fin n → Prop)
    (sym : ∀ a b, E a b → E b a)
    (tri : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, E a b → E a c → E b c → False) :
    2 * ((K ×ˢ K).filter fun p => E p.1 p.2).card ≤ K.card * K.card := by
  rcases K.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨x,hx,mx⟩ := K.exists_max_image (fun a => (K.filter (E a)).card) h
  let I := K.filter (E x)
  have sub : I ⊆ K := filter_subset _ _
  have ind : ∀ a ∈ I, ∀ b ∈ I, ¬ E a b := fun a ha b hb =>
    tri x hx a (sub ha) b (sub hb) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have maxsum : (∑ a ∈ K \ I, (K.filter (E a)).card) ≤ (K \ I).card * I.card := by
    simpa only [sum_const, smul_eq_mul] using
      (sum_le_sum (s := K \ I) (g := fun _ => I.card) (fun a ha => mx a (mem_sdiff.mp ha).1))
  have quad (a b : ℕ) : 4 * (a * b) ≤ (a + b) * (a + b) := by
    rcases le_total a b with h|h
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
  have eq := quad (K \ I).card I.card
  rw [card_sdiff_add_card_eq_card sub] at eq
  have := crossCount61 K I E sym sub ind
  omega

private lemma twoCount61 (K I : Finset (Fin n)) (E : Fin n → Fin n → Prop)
    (sym : ∀ a b, E a b → E b a)
    (tri : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, E a b → E a c → E b c → False)
    (sub : I ⊆ K) (size : K.card = 10) (eight : I.card = 8)
    (ind : ∀ a ∈ I, ∀ b ∈ I, ¬ E a b) :
    ((K ×ˢ K).filter fun p => E p.1 p.2).card ≤ 32 := by
  apply (crossCount61 K I E sym sub ind).trans
  have two : (K \ I).card = 2 := by rw [card_sdiff_of_subset sub,size,eight]
  by_cases has : ∃ a ∈ K \ I, ∃ b ∈ K \ I, E a b
  · obtain ⟨a,ha,b,hb,ab⟩ := has
    have ak := (mem_sdiff.mp ha).1
    have bk := (mem_sdiff.mp hb).1
    have ne : a ≠ b := by
      rintro rfl
      exact tri a ak a ak a ak ab ab ab
    have pair : K \ I = {a,b} := by
      symm
      exact eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
        (by rw [two,card_pair ne])
    have dis : Disjoint (K.filter (E a)) (K.filter (E b)) := by
      exact disjoint_left.mpr fun c ha' hb' =>
        tri a ak b bk c (mem_filter.mp ha').1 ab (mem_filter.mp ha').2 (mem_filter.mp hb').2
    have ub := card_le_card (union_subset (filter_subset (E a) K) (filter_subset (E b) K))
    rw [card_union_of_disjoint dis,size] at ub
    rw [pair,sum_pair ne]
    omega
  · have bound : (∑ a ∈ K \ I, (K.filter (E a)).card) ≤ ∑ _a ∈ K \ I, I.card := by
      refine sum_le_sum fun a ha => card_le_card ?_
      intro b hb
      by_contra miss
      exact has ⟨a,ha,b,mem_sdiff.mpr ⟨(mem_filter.mp hb).1,miss⟩,(mem_filter.mp hb).2⟩
    rw [sum_const,smul_eq_mul,two,eight] at bound
    omega

private lemma coverCost61 (G : SimpleGraph (Fin n)) (S K : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (priv : ∀ a ∈ K, ∃ u, Private G S a u)
    (x : Fin n) (out : x ∉ S) (wt : weight G S x = 4) (near : ∀ a ∈ S, G.Adj x a → a ∈ K) :
    2 + (if ∃ a ∈ S, Active G x a then 2 else 0) ≤
      ((K ×ˢ K).filter fun p => Cover61 G S x {p.1,p.2}).card := by
  have no (a) (ha : a ∈ S) (hx : x ∈ Q G S a) : False := by
    obtain ⟨u,pu⟩ := priv a (near a ha (mem_filter.mp (old_block free stable ha hx).1).2)
    apply notPrivatePivot61 G S free stable a x u ha pu _ hx
    rintro rfl
    have one : (S.filter (G.Adj x)).card ≤ 1 := by
      rw [← card_singleton a]
      exact card_le_card fun y hy =>
        mem_singleton.mpr (pu.2.2.2 y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
    change 2 * (S.filter (G.Adj x)).card - (S.filter (Active G x)).card = 4 at wt
    omega
  let C := (K ×ˢ K).filter fun p => Cover61 G S x {p.1,p.2}
  have orient (T) (cov : Cover61 G S x T) :
      ∃ F : Finset (Fin n × Fin n), F.card = 2 ∧ F ⊆ C ∧ ∀ p ∈ F, ({p.1,p.2} : Finset _) = T := by
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp cov.1
    have sub : ({a,b} : Finset (Fin n)) ⊆ K := fun c hc =>
      near c (mem_filter.mp (cov.2.1 hc)).1 (mem_filter.mp (cov.2.1 hc)).2
    have ha := sub (mem_insert_self _ _)
    have hb := sub (show b ∈ ({a,b} : Finset (Fin n)) by simp)
    have flip : ({b,a} : Finset (Fin n)) = {a,b} := pair_comm b a
    refine ⟨{(a,b),(b,a)},card_pair (fun h => ne (congrArg Prod.fst h)),?_,?_⟩
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,cov⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,show Cover61 G S x {b,a} by rw [flip]; exact cov⟩
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl
      · rfl
      · exact flip
  obtain ⟨T,ct,_,more⟩ := pairCover61 G S x free stable out wt no
  obtain ⟨F,sizeF,incF,eqF⟩ := orient T ct
  split
  · rename_i act
    obtain ⟨U,cu,_,ne⟩ := more act
    obtain ⟨H,sizeH,incH,eqH⟩ := orient U cu
    have dis : Disjoint F H := disjoint_left.mpr fun p f h =>
      ne ((eqH p h).symm.trans (eqF p f))
    have le := card_le_card (union_subset incF incH)
    rw [card_union_of_disjoint dis,sizeF,sizeH] at le
    exact le
  · simpa [sizeF] using card_le_card incF

/-- Each row consumes at least two ordered pairs. An active contact needs four. -/
private lemma pairCount61 (G : SimpleGraph (Fin n)) (S R K : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (priv : ∀ a ∈ K, ∃ u, Private G S a u) (out : ∀ x ∈ R, x ∉ S)
    (wt : ∀ x ∈ R, weight G S x = 4) (near : ∀ x ∈ R, ∀ a ∈ S, G.Adj x a → a ∈ K) :
    ∃ E : Fin n → Fin n → Prop, (∀ a b, E a b → E b a) ∧
      (∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, E a b → E a c → E b c → False) ∧
      (∀ a b, E a b → a ≠ b ∧ ∀ u w, Private G S a u → Private G S b w → G.Adj u w) ∧
      2 * (R.card + (R.filter (fun x => ∃ a ∈ S, Active G x a)).card) ≤
        ((K ×ˢ K).filter fun p => E p.1 p.2).card := by
  let E := fun a b => ∃ x ∈ R, Cover61 G S x {a,b}
  have lone (a b) (h : E a b) (u w) (pa : Private G S a u) (pb : Private G S b w) :
      G.Adj u w ∧ ¬ Active G u w := by
    obtain ⟨x,hx,cov⟩ := h
    exact forcePair61 G S cap x a b u w (out x hx) cov pa pb
  refine ⟨E,?_,?_,?_,?_⟩
  · intro a b h
    obtain ⟨x,hx,cov⟩ := h
    exact ⟨x,hx,by rw [pair_comm]; exact cov⟩
  · intro a ha b hb c hc ab ac bc
    obtain ⟨u,pu⟩ := priv a ha
    obtain ⟨w,pw⟩ := priv b hb
    obtain ⟨z,pz⟩ := priv c hc
    obtain ⟨uw,no⟩ := lone a b ab u w pu pw
    exact no ⟨uw,z,(lone a c ac u z pu pz).1,(lone b c bc w z pw pz).1⟩
  · intro a b h
    refine ⟨?_,fun u w pa pb => (lone a b h u w pa pb).1⟩
    rintro rfl
    obtain ⟨x,_,cov⟩ := h
    have := cov.1
    simp at this
  let C := fun x => (K ×ˢ K).filter fun p => Cover61 G S x {p.1,p.2}
  have dis : (R : Set (Fin n)).PairwiseDisjoint C := by
    intro x hx y hy xy
    refine disjoint_left.mpr fun p px py => xy ?_
    obtain ⟨u,pu⟩ := priv p.1 (mem_product.mp (mem_filter.mp px).1).1
    exact distinctPair61 G S cap x y p.1 p.2 u (out x hx) (out y hy)
      (mem_filter.mp px).2 (mem_filter.mp py).2 pu
  have ex (a b) : (∃ x ∈ R, Cover61 G S x {a,b}) → E a b := fun h => h
  clear_value E
  refine le_trans (b := (R.biUnion C).card) ?_ (card_le_card ?_)
  swap
  · intro p hp
    obtain ⟨x,hx,cov⟩ := mem_biUnion.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp cov).1,ex _ _ ⟨x,hx,(mem_filter.mp cov).2⟩⟩
  rw [card_biUnion dis]
  calc
    _ = ∑ x ∈ R, (2 + if ∃ a ∈ S, Active G x a then 2 else 0) := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const,smul_eq_mul]
      ring
    _ ≤ _ := sum_le_sum fun x hx => coverCost61 G S K free stable priv x (out x hx)
      (wt x hx) (near x hx)

/-- Every active row has two distinct covers, and every other row has one.
The induced graph of covers on the private anchors is triangle-free. -/
lemma mantel61 (G : SimpleGraph (Fin n)) (S R K : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (_sub : K ⊆ S) (priv : ∀ a ∈ K, ∃ u, Private G S a u) (out : ∀ x ∈ R, x ∉ S)
    (wt : ∀ x ∈ R, weight G S x = 4) (near : ∀ x ∈ R, ∀ a ∈ S, G.Adj x a → a ∈ K) :
    4 * (R.card + (R.filter (fun x => ∃ a ∈ S, Active G x a)).card) ≤ K.card * K.card := by
  obtain ⟨E,sym,tri,_,cost⟩ := pairCount61 G S R K free stable cap priv out wt near
  have := mantelCount61 K E sym tri
  omega

/-- An independent set of eight mates among ten anchors leaves only two
anchors outside, and all the cover edges must meet one of these two. -/
lemma mantelIndependent61 (G : SimpleGraph (Fin n)) (S R K : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (_sub : K ⊆ S) (priv : ∀ a ∈ K, ∃ u, Private G S a u) (out : ∀ x ∈ R, x ∉ S)
    (wt : ∀ x ∈ R, weight G S x = 4) (near : ∀ x ∈ R, ∀ a ∈ S, G.Adj x a → a ∈ K)
    (I : Finset (Fin n)) (inc : I ⊆ K) (ten : K.card = 10) (eight : I.card = 8)
    (ind : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ u w, Private G S a u → Private G S b w → ¬ G.Adj u w) :
    R.card + (R.filter (fun x => ∃ a ∈ S, Active G x a)).card ≤ 16 := by
  obtain ⟨E,sym,tri,edge,cost⟩ := pairCount61 G S R K free stable cap priv out wt near
  have no : ∀ a ∈ I, ∀ b ∈ I, ¬ E a b := by
    intro a ha b hb ab
    obtain ⟨u,pu⟩ := priv a (inc ha)
    obtain ⟨w,pw⟩ := priv b (inc hb)
    obtain ⟨ne,adj⟩ := edge a b ab
    exact ind a ha b hb ne u w pu pw (adj u w pu pw)
  have := twoCount61 K I E sym tri inc ten eight no
  omega

end Weighted151.P65

/- A large independent set of private mates improves the count of covers. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

private lemma mantelCut61 (K I : Finset (Fin n)) (E : Fin n → Fin n → Prop)
    (sym : ∀ a b, E a b → E b a)
    (tri : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, E a b → E a c → E b c → False)
    (inc : I ⊆ K) (half : K.card ≤ 2*I.card)
    (ind : ∀ a ∈ I, ∀ b ∈ I, ¬ E a b) :
    ((K ×ˢ K).filter fun p => E p.1 p.2).card ≤ 2 * ((K.card - I.card) * I.card) := by
  rcases K.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨x,hx,mx⟩ := K.exists_max_image (fun a => (K.filter (E a)).card) h
  let N := K.filter (E x)
  have sub : N ⊆ K := filter_subset _ _
  have bd (A : Finset (Fin n)) (ha : A ⊆ K) (no : ∀ a ∈ A, ∀ b ∈ A, ¬ E a b)
      (large : N.card ≤ A.card) :
      ((K ×ˢ K).filter fun p => E p.1 p.2).card ≤ 2 * ((K.card - A.card) * A.card) := by
    apply (crossCount61 K A E sym ha no).trans
    apply Nat.mul_le_mul_left
    rw [← card_sdiff_of_subset ha]
    simpa only [sum_const,smul_eq_mul] using
      sum_le_sum (s := K \ A) (g := fun _ => A.card)
        (fun a ha => (mx a (mem_sdiff.mp ha).1).trans large)
  rcases le_total N.card I.card with le|le
  · exact bd I inc ind le
  have no : ∀ a ∈ N, ∀ b ∈ N, ¬ E a b := fun a ha b hb =>
    tri x hx a (sub ha) b (sub hb) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  apply (bd N sub no le_rfl).trans
  apply Nat.mul_le_mul_left
  have low := card_le_card sub
  have eq : K.card - I.card = (K.card - N.card) + (N.card - I.card) := by omega
  have eq' : N.card = (N.card - I.card) + I.card := by omega
  have good := Nat.mul_le_mul_right (N.card - I.card) (show K.card - N.card ≤ I.card by omega)
  rw [eq]
  nth_rw 2 [eq']
  nlinarith

lemma mantelGen61 (G : SimpleGraph (Fin n)) (S R K : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (priv : ∀ a ∈ K, ∃ u, Private G S a u) (out : ∀ x ∈ R, x ∉ S)
    (wt : ∀ x ∈ R, weight G S x = 4) (near : ∀ x ∈ R, ∀ a ∈ S, G.Adj x a → a ∈ K)
    (I : Finset (Fin n)) (inc : I ⊆ K) (half : K.card ≤ 2*I.card)
    (ind : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ u w, Private G S a u → Private G S b w → ¬ G.Adj u w) :
    R.card + (R.filter (fun x => ∃ a ∈ S, Active G x a)).card ≤ (K.card - I.card) * I.card := by
  obtain ⟨E,sym,tri,edge,cost⟩ := pairCount61 G S R K free stable cap priv out wt near
  have no : ∀ a ∈ I, ∀ b ∈ I, ¬ E a b := by
    intro a ha b hb ab
    obtain ⟨u,pu⟩ := priv a (inc ha)
    obtain ⟨w,pw⟩ := priv b (inc hb)
    obtain ⟨ne,adj⟩ := edge a b ab
    exact ind a ha b hb ne u w pu pw (adj u w pu pw)
  have := mantelCut61 K I E sym tri inc half no
  omega

end Weighted151.P65

/- The neighbourhood of a full pure anchor forces lone links to all active anchors. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

lemma fullLink61 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (cap : ∀ T, Free G T → T.card ≤ 12)
    (s a : Fin n) (hs : s ∈ S) (pure : Pure G s) (vs : G.Adj v s)
    (deg : (univ.filter (G.Adj s)).card = 12) (ha : a ∈ S) (va : Active G v a) :
    ∃ x ∈ Sᶜ.erase v, G.Adj s x ∧ G.Adj x a ∧ ¬ Active G x a ∧
      (Partner62 G v S s a ∨ 6 ≤ weight G S x) := by
  let N := univ.filter (G.Adj s)
  have apart (z : Fin n) (hz : z ∈ S) : ¬ G.Adj s z :=
    fun edge => pure z (internal_active G S free hs hz edge)
  have away : a ∉ N := fun h => apart a ha (mem_filter.mp h).2
  have bad := (stableCap65 cap deg).1 a away
  obtain ⟨C,cl,inc,ac⟩ := blocked (starCap65 G s) (Subset.refl _) bad
  obtain ⟨x,xc,xa⟩ := exists_mem_ne cl.2 a
  have edge := cl.1.1 xc ac xa
  have sx := (mem_filter.mp ((mem_insert.mp (inc xc)).resolve_left xa)).2
  have out : x ∉ S := fun h => apart x h sx
  have lone : ¬ Active G x a := by
    rintro ⟨_,z,xz,az⟩
    obtain ⟨y,yc,zy⟩ := misses cl z
    have ya : y ≠ a := fun h => zy (h.symm ▸ az.symm)
    have yx : y ≠ x := fun h => zy (h.symm ▸ xz.symm)
    have sy := (mem_filter.mp ((mem_insert.mp (inc yc)).resolve_left ya)).2
    exact pure y ⟨sy,x,sx,cl.1.1 yc xc yx⟩
  have xv : x ≠ v := fun e => lone (e.symm ▸ va)
  have sa : s ≠ a := by
    intro e
    obtain ⟨_,z,vz,az⟩ := va
    exact pure v ⟨vs.symm,z,e.symm ▸ az,vz⟩
  refine ⟨x,mem_erase.mpr ⟨xv,mem_compl.mpr out⟩,sx,edge,lone,?_⟩
  by_cases high : 6 ≤ weight G S x
  · exact .inr high
  have cannot : x ∉ Q G S s := by
    intro h
    exact lone (internal_active G _ (mem_filter.mp h).2 (mem_insert_self _ _)
      (mem_insert_of_mem (mem_erase.mpr ⟨sa.symm,ha⟩)) edge)
  have ls : ¬ Active G x s := by
    rintro ⟨_,y,xy,sy⟩
    exact pure x ⟨sx,y,sy,xy⟩
  have ms : s ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hs,sx.symm⟩
  have ma : a ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨ha,edge⟩
  exact .inl ⟨ha,sa,x,xv,out,cannot,sx.symm,edge,.inl
    ⟨lone,residual62 ms ma sa ls lone (by omega)⟩⟩

end Weighted151.P65

/- Equality in the contact deficit leaves more private pairs than a triangle-free
graph on twelve vertices can hold. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

private lemma activeAway61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (hn : n = 61) (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12)
    (size : S.card = 12) (free : Free G S) (stable : Stable G S) (sub : P ⊆ S)
    (q : 9 ≤ P.card) (big : ∀ a ∈ P, 8 ≤ (univ.filter (Active G a)).card) :
    ∃ x ∈ Sᶜ.erase v, ∃ a ∈ S, Active G x a := by
  by_contra! none
  have inside (a) (ha : a ∈ P) : 7 ≤ (S.filter (G.Adj a)).card := by
    have inc : univ.filter (Active G a) ⊆ insert v (S.filter (G.Adj a)) := by
      intro x hx
      obtain ⟨ax,z,az,xz⟩ := (mem_filter.mp hx).2
      by_cases xv : x = v
      · exact mem_insert.mpr (.inl xv)
      have xs : x ∈ S := by
        by_contra out
        exact none x (mem_erase.mpr ⟨xv,mem_compl.mpr out⟩) a (sub ha) ⟨ax.symm,z,xz,az⟩
      exact mem_insert_of_mem (mem_filter.mpr ⟨xs,ax⟩)
    have bound := (big a ha).trans ((card_le_card inc).trans (card_insert_le _ _))
    omega
  have one := (sum_le_sum big).trans (sum_le_sum_of_subset sub)
  have two := (sum_le_sum inside).trans (sum_le_sum_of_subset sub)
  have upper := sum_le_sum (s := S) (fun a _ => deg a)
  rw [sum_const,smul_eq_mul] at one two upper
  have defic := save G S ∅ free stable (empty_subset _)
  rw [card_empty,sum_empty] at defic
  have eq := weighted_exact65 G S free
  omega

lemma pureLimit61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (hn : n = 61) (cap : ∀ T, Free G T → T.card ≤ 12)
    (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12) (size : S.card = 12)
    (free : Free G S) (out : v ∉ S) (sub : P ⊆ S)
    (q : 9 ≤ P.card) (big : ∀ a ∈ P, 8 ≤ (univ.filter (Active G a)).card)
    (defi : 24 ≤ ∑ y ∈ Sᶜ, (4 - weight G S y))
    (excess : (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) = 0)
    : False := by
  have stable := stableCap65 cap size
  have priv (a : Fin n) (ha : a ∈ S) : ∃ u, Private G S a u :=
    exact_mate G S free stable (by omega) a ha
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using priv
  let R := (Sᶜ.erase v) \ S.image f
  have outs (x : Fin n) (hx : x ∈ R) : x ∉ S :=
    mem_compl.mp (mem_of_mem_erase (mem_sdiff.mp hx).1)
  have wt (x : Fin n) (hx : x ∈ R) : weight G S x = 4 := by
    obtain ⟨h,missing⟩ := mem_sdiff.mp hx
    have upper := single_le_sum (s := Sᶜ.erase v) (f := fun y => weight G S y - 4)
      (fun _ _ => Nat.zero_le _) h
    by_contra ne
    obtain ⟨a,ha,ok⟩ := replace free (stable.1 x (outs x hx)) (by omega)
    have notEq : x ≠ f a := fun e => missing (mem_image.mpr ⟨a,ha,e.symm⟩)
    apply notPrivatePivot61 G S free stable a x (f a) ha (hf a ha) notEq
    exact mem_filter.mpr ⟨mem_of_mem_erase h,ok⟩
  obtain ⟨x,hx,a,ha,hxa⟩ := activeAway61 G v S P hn deg size free stable sub q big
  have remain : x ∈ R := by
    apply mem_sdiff.mpr
    refine ⟨hx,?_⟩
    intro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    have eq := (hf b hb).2.2.2 a ha hxa.1
    exact (hf b hb).2.2.1 (eq ▸ hxa)
  have nonzero : 0 < (R.filter fun y => ∃ b ∈ S, Active G y b).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨remain,a,ha,hxa⟩⟩
  have many : 36 ≤ R.card := by
    have subR : Sᶜ.erase v ⊆ R ∪ S.image f := by
      intro y hy
      by_cases m : y ∈ S.image f
      · exact mem_union_right _ m
      exact mem_union_left _ (mem_sdiff.mpr ⟨hy,m⟩)
    have lower := (card_le_card subR).trans (card_union_le _ _)
    rw [card_erase_of_mem (mem_compl.mpr out),card_compl,Fintype.card_fin] at lower
    have : (S.image f).card ≤ S.card := card_image_le
    omega
  have bound := mantel61 G S R S free stable (fun T h => (cap T h).trans_eq size.symm)
    (Subset.refl _) (fun a ha => ⟨f a,hf a ha⟩) outs wt (fun _ _ _ ha _ => ha)
  rw [size] at bound
  omega

end Weighted151.P65

/- Eliminate a non-pure anchor by covering all light rows with few pivots. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

private lemma fewRows61 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (sub : P ⊆ S) (size : S.card = 12) (q : P.card = 9)
    (hn : n = 61) (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12) (out : v ∉ S)
    (s u : Fin n) (hs : s ∈ S) (pure : Pure G s) (priv : Private G S s u)
    (part : ∀ a ∈ P, Partner62 G v S s a)
    (support : ∀ a ∈ P, (Q G S a).Nonempty)
    (safe : ∀ a ∈ P, ∀ x, Q G S a = {x} →
      (¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b))
    (excess : (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) ≤ 1) : False := by
  have sep (a : Fin n) (ha : a ∈ P) (b : Fin n) (hb : b ∈ P)
      (x y : Fin n) (hx : x ∈ Q G S a) (hy : y ∈ Q G S b) : ¬ G.Adj x y := by
    obtain ⟨ux,lone⟩ := force_lone62 G v S free stable cap s u a x hs pure priv (part a ha) hx
    have uy := (force_lone62 G v S free stable cap s u b y hs pure priv (part b hb) hy).1
    exact fun xy => lone ⟨ux,y,uy,xy⟩
  have pick (a : Fin n) (ha : a ∈ P) : ∃ x, x ∈ Q G S a := support a ha
  have : Nonempty (Fin n) := ⟨v⟩
  choose! m hm using pick
  have unique (a : Fin n) (ha : a ∈ P) : Q G S a = {m a} := by
    ext x
    rw [mem_singleton]
    refine ⟨?_,fun e => e.symm ▸ hm a ha⟩
    intro hx
    by_contra ne
    exact sep a ha a ha x (m a) hx (hm a ha) (joined stable (sub ha) hx (hm a ha) ne).1
  have all := cover62 G S P free stable cap sub m unique
    (fun a ha => safe a ha _ (unique a ha))
    (fun a ha b hb => sep a ha b hb _ _ (hm a ha) (hm b hb))
  let D := Sᶜ.erase v
  let B := D.filter fun x => 4 < weight G S x
  have low : B.card ≤ 1 := calc
    _ = ∑ _ ∈ B, (1 : ℕ) := by simp
    _ ≤ ∑ x ∈ B, (weight G S x - 4) := by
      apply sum_le_sum
      intro x hx
      have lt : 4 < weight G S x := (mem_filter.mp hx).2
      omega
    _ ≤ ∑ x ∈ D, (weight G S x - 4) := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ 1 := excess
  let N := fun a => univ.filter (G.Adj a)
  let L := S \ P
  have lsz : L.card = 3 := by
    rw [show L = S \ P from rfl,card_sdiff_of_subset sub,size,q]
  have small : (L.biUnion N).card ≤ 36 := calc
    _ ≤ ∑ a ∈ L, (N a).card := card_biUnion_le
    _ ≤ ∑ _ ∈ L, (12 : ℕ) := sum_le_sum fun a _ => deg a
    _ = 36 := by rw [sum_const,smul_eq_mul,lsz]
  have inc : D ⊆ B ∪ (L.biUnion N ∪ P.image m) := by
    intro x hx
    by_cases big : 4 < weight G S x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,big⟩)
    apply mem_union_right
    by_cases near : ∃ a ∈ L, G.Adj x a
    · obtain ⟨a,ha,e⟩ := near
      exact mem_union_left _ (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,e.symm⟩⟩)
    have inside (a : Fin n) (ha : a ∈ S) (xa : G.Adj x a) : a ∈ P := by
      by_contra hp
      exact near ⟨a,mem_sdiff.mpr ⟨ha,hp⟩,xa⟩
    obtain ⟨a,ha,e⟩ := all x (mem_compl.mp (mem_of_mem_erase hx)) (le_of_not_gt big) inside
    exact mem_union_right _ (mem_image.mpr ⟨a,ha,e.symm⟩)
  have bound := (card_le_card inc).trans (card_union_le _ _)
  have ub := card_union_le (L.biUnion N) (P.image m)
  have db : D.card = 48 := by
    unfold D
    rw [card_erase_of_mem (mem_compl.mpr out),card_compl,Fintype.card_fin,size,hn]
  have : (P.image m).card ≤ P.card := card_image_le
  omega

lemma nonpure61 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (hn : n = 61) (cap : ∀ T, Free G T → T.card ≤ 12)
    (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12)
    (pos : ∀ x, (univ.filter (Active G x)).card = 0 ∨ 5 ≤ (univ.filter (Active G x)).card)
    (size : S.card = 12) (free : Free G S) (out : v ∉ S)
    (sub : P ⊆ S) (nine : P ⊆ univ.filter (Active G v)) (q : 9 ≤ P.card)
    (small : P.card ≤ 10) (big : ∀ a ∈ P, 8 ≤ (univ.filter (Active G a)).card)
    (links : ∀ s ∈ S \ P, (univ.filter (Active G s)).card = 0 → G.Adj v s)
    (bad : P.card + 24 + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
       (∑ x ∈ S \ P, (min 4 (univ.filter (Active G x)).card +
         2*(12-(univ.filter (G.Adj x)).card))) <
       15 + (∑ y ∈ Sᶜ, (4 - weight G S y))) :
    ∀ s ∈ S \ P, Pure G s := by
  intro z hz w zw
  let L := S \ P
  let p := fun x => (univ.filter (Active G x)).card
  let f := fun x => min 4 (p x) + 2*(12-(univ.filter (G.Adj x)).card)
  let C := ∑ x ∈ L, f x
  let D := ∑ y ∈ Sᶜ, (4 - weight G S y)
  let E := ∑ y ∈ Sᶜ.erase v, (weight G S y - 4)
  change P.card + 24 + E + C < 15 + D at bad
  have stable := stableCap65 cap size
  have ub := save G S ∅ free stable (empty_subset _)
  rw [sum_empty,card_empty] at ub
  have dh : D ≤ 24 := by unfold D; omega
  have zp : 0 < p z := card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,zw⟩⟩
  have many : 5 ≤ p z := (pos z).resolve_left (Nat.ne_of_gt zp)
  have fz : 4 ≤ f z := by unfold f; omega
  have cost : 4 ≤ C := fz.trans
    (single_le_sum (s := L) (f := f) (fun _ _ => Nat.zero_le _) hz)
  have forbid (dense : 24 ≤ D) (no : E = 0) : False :=
    pureLimit61 G v S P hn cap deg size free out sub q big dense no
  have qeq : P.card = 9 := by
    rcases small.eq_or_lt with eq|lt
    · exact (forbid (by omega) (by omega)).elim
    · omega
  have deficit : 23 ≤ D := by omega
  have excess : E ≤ 1 := by omega
  have maxcost : C ≤ 5 := by omega
  let I := L.erase z
  have inc : I ⊆ S := (erase_subset _ _).trans sdiff_subset
  have card : I.card = 2 := by
    unfold I L
    rw [card_erase_of_mem hz,card_sdiff_of_subset sub,size,qeq]
  have pick : ∃ s ∈ I, ∃ u, Private G S s u := by
    have lim := save G S I free stable inc
    have miss := charged61 G S I
    have enough : (missed61 G S I).card ≤ 1 := by unfold D at deficit; omega
    by_contra! no
    have all : I ⊆ missed61 G S I := fun a ha =>
      mem_filter.mpr ⟨ha,fun ⟨u,hu⟩ => no a ha u hu⟩
    have := card_le_card all
    omega
  obtain ⟨s,si,u,priv⟩ := pick
  obtain ⟨sz,sl⟩ := mem_erase.mp si
  have st : f s ≤ 1 := by
    have ub' := single_le_sum (s := I) (f := f) (fun _ _ => Nat.zero_le _) si
    have ct : (∑ a ∈ I, f a) + f z = C := sum_erase_add L f hz
    omega
  have full : (univ.filter (G.Adj s)).card = 12 := by
    have := deg s
    unfold f at st
    omega
  have ps : p s = 0 := by
    have dich : p s = 0 ∨ 5 ≤ p s := pos s
    unfold f at st
    omega
  have pure : Pure G s := by
    intro x act
    have gt : 0 < p s := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,act⟩⟩
    omega
  have part (a) (ha : a ∈ P) : Partner62 G v S s a := by
    obtain ⟨x,hx,_,_,_,choice⟩ := fullLink61 G v S free cap s a (inc si)
      pure (links s sl ps) full (sub ha) (mem_filter.mp (nine ha)).2
    have low : weight G S x - 4 ≤ E := single_le_sum (s := Sᶜ.erase v)
      (f := fun y => weight G S y - 4) (fun _ _ => Nat.zero_le _) hx
    exact choice.resolve_right (by omega)
  have cs : ∀ T, Free G T → T.card ≤ S.card := by rw [size]; exact cap
  have stop := fewRows61 G v S P free stable cs sub size qeq hn deg out
    s u (inc si) pure priv part
  by_cases all : ∀ a ∈ P, ∃ y, Private G S a y
  · refine stop ?_ ?_ excess
    · intro a ha
      obtain ⟨y,hy⟩ := all a ha
      exact ⟨y,priv_Q G S free a y hy⟩
    · intro a ha x eq
      obtain ⟨y,hy⟩ := all a ha
      have mem := priv_Q G S free a y hy
      rw [eq,mem_singleton] at mem
      subst x
      exact .inl hy.2.2.1
  push Not at all
  obtain ⟨a,ha,none⟩ := all
  have miss := charged61 G S P
  have posm : 0 < (missed61 G S P).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,fun ⟨y,hy⟩ => none y hy⟩⟩
  obtain ⟨saved,tight⟩ := save62 G S P free stable sub
  unfold D at deficit
  refine stop ?_ (fun b hb x eq => (tight (by omega) b hb x eq).2) excess
  intro b hb
  by_contra no
  have m : 0 < (P.filter fun a => Weighted151.P65.Q G S a = ∅).card :=
    card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,not_nonempty_iff_eq_empty.mp no⟩⟩
  omega

end Weighted151.P65

/- Count lone contacts at a full set of pure anchors. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

private noncomputable def loneP61 (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) :=
  P.filter fun a => G.Adj x a ∧ ¬ Active G x a

private lemma loneBound61 (G : SimpleGraph (Fin n)) (S P : Finset (Fin n))
    (sub : P ⊆ S) (x : Fin n) : 2 * (loneP61 G P x).card ≤ weight G S x := by
  have inc : loneP61 G P x ∪ S.filter (Active G x) ⊆ S.filter (G.Adj x) := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · exact mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have dis : Disjoint (loneP61 G P x) (S.filter (Active G x)) := disjoint_left.mpr fun _ h h' =>
    (mem_filter.mp h).2.2 (mem_filter.mp h').2
  have bd := card_le_card inc
  rw [card_union_of_disjoint dis] at bd
  unfold weight
  omega

private lemma loneTotal61 (G : SimpleGraph (Fin n)) (Y P : Finset (Fin n))
    (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12)
    (big : ∀ a ∈ P, 8 ≤ (univ.filter (Active G a)).card) :
    (∑ x ∈ Y, (loneP61 G P x).card) ≤ 4 * P.card := by
  have bd (a) (ha : a ∈ P) : (Y.filter fun x => G.Adj x a ∧ ¬ Active G x a).card ≤ 4 := by
    let T := Y.filter fun x => G.Adj x a ∧ ¬ Active G x a
    have rev (x) (h : Active G a x) : Active G x a := by
      obtain ⟨ax,z,az,xz⟩ := h
      exact ⟨ax.symm,z,xz,az⟩
    have inc : T ∪ univ.filter (Active G a) ⊆ univ.filter (G.Adj a) := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hx with h|h
      · exact (mem_filter.mp h).2.1.symm
      exact (mem_filter.mp h).2.1
    have dis : Disjoint T (univ.filter (Active G a)) := disjoint_left.mpr fun x hx h =>
      (mem_filter.mp hx).2.2 (rev x (mem_filter.mp h).2)
    have le := (card_le_card inc).trans (deg a)
    rw [card_union_of_disjoint dis] at le
    have := big a ha
    change T.card ≤ 4
    omega
  have ub := sum_le_sum bd
  rw [sum_const,smul_eq_mul,mul_comm] at ub
  simp only [loneP61,card_filter] at ub ⊢
  rw [sum_comm]
  exact ub

private lemma pureTotal61 (G : SimpleGraph (Fin n)) (v : Fin n) (S L : Finset (Fin n))
    (vs : ∀ s ∈ L, G.Adj v s) (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12) :
    (∑ x ∈ Sᶜ.erase v, (L.filter (G.Adj x)).card) ≤ 11 * L.card := by
  have bd (s) (hs : s ∈ L) : ((Sᶜ.erase v).filter fun x => G.Adj x s).card ≤ 11 := by
    have inc : (Sᶜ.erase v).filter (fun x => G.Adj x s) ⊆ (univ.filter (G.Adj s)).erase v := by
      intro x hx
      obtain ⟨h,e⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp h).1,mem_filter.mpr ⟨mem_univ _,e.symm⟩⟩
    have le := card_le_card inc
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,(vs s hs).symm⟩)] at le
    have := deg s
    omega
  have ub := sum_le_sum bd
  rw [sum_const,smul_eq_mul,mul_comm] at ub
  simp only [card_filter] at ub ⊢
  rw [sum_comm]
  exact ub

private lemma linkTotal61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P L : Finset (Fin n))
    (cap : ∀ T, Free G T → T.card ≤ 12) (free : Free G S) (sub : P ⊆ S) (inc : L ⊆ S)
    (va : P ⊆ univ.filter (Active G v)) (pure : ∀ s ∈ L, Pure G s)
    (vs : ∀ s ∈ L, G.Adj v s) (full : ∀ s ∈ L, (univ.filter (G.Adj s)).card = 12) :
    L.card * P.card ≤ ∑ x ∈ Sᶜ.erase v, (L.filter (G.Adj x)).card * (loneP61 G P x).card := by
  let Y := Sᶜ.erase v
  have bd (s) (hs : s ∈ L) :
      P.card ≤ ∑ x ∈ Y, if G.Adj x s then (loneP61 G P x).card else 0 := by
    have all : P ⊆ (Y.filter fun x => G.Adj x s).biUnion (loneP61 G P) := by
      intro a ha
      obtain ⟨x,hx,sx,xa,no,_⟩ := fullLink61 G v S free cap s a (inc hs) (pure s hs)
        (vs s hs) (full s hs) (sub ha) (mem_filter.mp (va ha)).2
      exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,sx.symm⟩,mem_filter.mpr ⟨ha,xa,no⟩⟩
    rw [← sum_filter]
    exact (card_le_card all).trans card_biUnion_le
  have le := sum_le_sum bd
  rw [sum_const,smul_eq_mul,sum_comm] at le
  apply le.trans
  exact sum_le_sum fun x _ => by
    rw [card_filter,sum_mul]
    simp only [ite_mul,one_mul,zero_mul,le_refl]

/-- Charge a row with k pure contacts and j lone P contacts by kj+4.
When k is positive the column sums pay the charge. Otherwise its mate
or its one or two covers account for the remainder. -/
private lemma coverDemand61 (Y B R A : Finset (Fin n)) (k j : Fin n → ℕ) (l q : ℕ)
    (size : Y.card = 48) (ub : ∀ x ∈ Y, j x ≤ 4)
    (links : l*q ≤ ∑ x ∈ Y, k x * j x) (pureSum : ∑ x ∈ Y, k x ≤ 11*l)
    (loneSum : ∑ x ∈ Y, j x ≤ 4*q) (few : B.card ≤ q)
    (mate : ∀ x ∈ B, 1 ≤ j x)
    (rest : ∀ x ∈ Y, k x = 0 → x ∉ B → x ∈ R)
    (two : ∀ x ∈ R, x ∉ A → 2 ≤ j x) :
    l*q + 192 ≤ 7*q + 44*l + 2*(R.card + A.card) := by
  have row (x) (hx : x ∈ Y) :
      k x * j x + 4 ≤ j x + 4*k x + (if x ∈ B then 3 else 0) +
        (if x ∈ R then 2 else 0) + (if x ∈ A then 2 else 0) := by
    by_cases h : k x = 0
    · rw [h,zero_mul]
      by_cases b : x ∈ B
      · rw [if_pos b]
        have := mate x b
        omega
      have m := rest x hx h b
      rw [if_pos m]
      by_cases a : x ∈ A
      · rw [if_pos a]
        omega
      have := two x m a
      omega
    have le := Nat.mul_le_mul_left (k x - 1) (ub x hx)
    have eq : k x = (k x - 1) + 1 := by omega
    have small : k x * j x ≤ j x + 4*k x - 4 := by
      nth_rw 1 [eq]
      rw [Nat.add_mul,one_mul]
      omega
    omega
  have pay (C : Finset (Fin n)) (c : ℕ) : (∑ x ∈ Y, if x ∈ C then c else 0) ≤ C.card * c := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card fun _ h => (mem_filter.mp h).2)
  have total := sum_le_sum row
  rw [sum_add_distrib,sum_const,smul_eq_mul,size] at total
  simp only [sum_add_distrib,← mul_sum] at total
  have := pay B 3
  have := pay R 2
  have := pay A 2
  omega

set_option maxHeartbeats 1000000 in
lemma countPure61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (hn : n = 61) (cap : ∀ T, Free G T → T.card ≤ 12)
    (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12)
    (size : S.card = 12) (free : Free G S) (out : v ∉ S) (sub : P ⊆ S)
    (va : P ⊆ univ.filter (Active G v)) (big : ∀ a ∈ P, 8 ≤ (univ.filter (Active G a)).card)
    (pure : ∀ s ∈ S \ P, Pure G s) (vs : ∀ s ∈ S \ P, G.Adj v s)
    (full : ∀ s ∈ S \ P, (univ.filter (G.Adj s)).card = 12)
    (priv : ∀ a ∈ P, ∃ u, Private G S a u)
    (spent : ∀ x ∈ Sᶜ.erase v, 5 ≤ weight G S x → ∃ s ∈ S \ P, G.Adj x s)
    (cases : (P.card = 10 ∧ excess61 G v S ≤ 4) ∨
      (P.card = 9 ∧ excess61 G v S ≤ 3 ∧ ∃ I ⊆ P, I.card = 8 ∧
        ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ u w, Private G S a u → Private G S b w → ¬ G.Adj u w)) :
    False := by
  have stable := stableCap65 cap size
  have limit (T) (h : Weighted151.Free G T) : T.card ≤ S.card := (cap T h).trans_eq size.symm
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using priv
  have priv (a) (ha : a ∈ P) : ∃ u, Private G S a u := ⟨f a,hf a ha⟩
  let L := S \ P
  let Y := Sᶜ.erase v
  let B := P.image f
  let k := fun x => (L.filter (G.Adj x)).card
  let j := fun x => (loneP61 G P x).card
  let R := Y.filter fun x => k x = 0 ∧ x ∉ B
  let A := R.filter fun x => ∃ a ∈ S, Active G x a
  have outside (x) (h : x ∈ R) : x ∉ S :=
    mem_compl.mp (mem_of_mem_erase (mem_filter.mp h).1)
  have no (x) (h : x ∈ R) (s) (hs : s ∈ L) (e : G.Adj x s) : False := by
    have pos : 0 < k x := card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,e⟩⟩
    exact (Nat.ne_of_gt pos) (mem_filter.mp h).2.1
  have near (x) (h : x ∈ R) (a) (ha : a ∈ S) (e : G.Adj x a) : a ∈ P := by
    by_contra ap
    exact no x h a (mem_sdiff.mpr ⟨ha,ap⟩) e
  have wt (x) (h : x ∈ R) : weight G S x = 4 := by
    have small : weight G S x < 5 := by
      by_contra! high
      obtain ⟨s,hs,e⟩ := spent x (mem_filter.mp h).1 high
      exact no x h s hs e
    by_contra ne
    obtain ⟨a,ha,ok⟩ := replace free (stable.1 x (outside x h)) (by omega)
    have pivot : x ∈ Q G S a := mem_filter.mpr ⟨mem_compl.mpr (outside x h),ok⟩
    have pa := near x h a ha (mem_filter.mp (old_block free stable ha pivot).1).2
    have neq : x ≠ f a := fun e => (mem_filter.mp h).2.2 (mem_image.mpr ⟨a,pa,e.symm⟩)
    exact notPrivatePivot61 G S free stable a x (f a) ha (hf a pa) neq pivot
  have two (x) (h : x ∈ R) (na : x ∉ A) : 2 ≤ j x := by
    have inc : S.filter (G.Adj x) ⊆ loneP61 G P x := by
      intro a ha
      obtain ⟨sa,xa⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨near x h a sa xa,xa,fun act => na (mem_filter.mpr ⟨h,a,sa,act⟩)⟩
    have eq := wt x h
    unfold weight at eq
    apply le_trans _ (card_le_card inc)
    omega
  have mate (x) (h : x ∈ B) : 1 ≤ j x := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,(hf a ha).2.1,(hf a ha).2.2.1⟩⟩
  have ub (x) (h : x ∈ Y) : j x ≤ 4 := by
    have ex : excess61 G v S ≤ 4 := cases.elim And.right (fun h => h.2.1.trans (by decide))
    have small : weight G S x - 4 ≤ excess61 G v S :=
      single_le_sum (f := fun y => weight G S y - 4) (fun _ _ => Nat.zero_le _) h
    have := loneBound61 G S P sub x
    unfold j
    omega
  have ys : Y.card = 48 := by
    unfold Y
    rw [card_erase_of_mem (mem_compl.mpr out),card_compl,Fintype.card_fin,size,hn]
  have demand := coverDemand61 Y B R A k j L.card P.card ys ub
    (linkTotal61 G v S P L cap free sub sdiff_subset va pure vs full)
    (pureTotal61 G v S L vs deg) (loneTotal61 G Y P deg big)
    card_image_le mate (fun _ h z u => mem_filter.mpr ⟨h,z,u⟩) two
  have ls : L.card = 12 - P.card := by rw [show L = S \ P from rfl,card_sdiff_of_subset sub,size]
  rw [ls] at demand
  rcases cases with ⟨ten,_⟩|⟨nine,_,I,inc,eight,ind⟩
  · have bd : 4*(R.card + A.card) ≤ P.card * P.card :=
      mantel61 G S R P free stable limit sub priv outside wt near
    rw [ten] at demand bd
    omega
  have bd : R.card + A.card ≤ (P.card - I.card) * I.card :=
    mantelGen61 G S R P free stable limit priv outside wt near I inc (by omega) ind
  rw [nine] at demand bd
  rw [eight] at bd
  omega

end Weighted151.P65

/- All active pivots partner one good pure anchor. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- Privacy at the partner also suffices to force a lone edge. -/
lemma forcePartnerPrivate61 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u r z : Fin n) (hs : s ∈ S) (pure : Pure G s) (um : u ∈ Q G S s)
    (hr : Partner62 G v S s r) (priv : Private G S r z) :
    G.Adj u z ∧ ¬ Active G u z := by
  have zm := priv_Q G S free r z priv
  obtain ⟨uz,T,cl,ut,zt,sub⟩ := force62 G v S free stable cap s u r z hs pure um hr zm
  refine ⟨uz,?_⟩
  rintro ⟨_,w,uw,zw⟩
  obtain ⟨b,bt,wb⟩ := misses cl w
  have bu : b ≠ u := fun e => wb (e.symm ▸ uw.symm)
  have bz : b ≠ z := fun e => wb (e.symm ▸ zw.symm)
  have rem := (mem_insert.mp ((mem_insert.mp (sub bt)).resolve_left bu)).resolve_left bz
  obtain ⟨br,bs⟩ := mem_erase.mp (mem_of_mem_erase rem)
  exact br (priv.2.2.2 b bs (cl.1.1 zt bt bz.symm))

/-- If at least nine anchors have harmless mates all joined to one outside
vertex by lone edges, then at least three units of excess are needed. -/
private lemma soloBound61 (G : SimpleGraph (Fin n)) (v : Fin n) (S R : Finset (Fin n))
    (hn : n = 61) (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (size : S.card = 12) (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card) (out : v ∉ S) (sub : R ⊆ S)
    (big : 9 ≤ R.card) (low : excess61 G v S ≤ 2) (u : Fin n)
    (support : ∀ a ∈ R, (Q G S a).Nonempty)
    (lone : ∀ a ∈ R, ∀ x ∈ Q G S a, G.Adj u x ∧ ¬ Active G u x)
    (safe : ∀ a ∈ R, ∀ x, Q G S a = {x} →
      ¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b) : False := by
  have sep (a) (ha : a ∈ R) (b) (hb : b ∈ R)
      (x y : Fin n) (hx : x ∈ Q G S a) (hy : y ∈ Q G S b) : ¬ G.Adj x y := by
    obtain ⟨ux,no⟩ := lone a ha x hx
    exact fun xy => no ⟨ux,y,(lone b hb y hy).1,xy⟩
  have pick (a : Fin n) (ha : a ∈ R) : ∃ x, x ∈ Q G S a := support a ha
  have : Nonempty (Fin n) := ⟨v⟩
  choose! m hm using pick
  have unique (a : Fin n) (ha : a ∈ R) : Q G S a = {m a} := by
    ext x
    rw [mem_singleton]
    refine ⟨?_,fun e => e.symm ▸ hm a ha⟩
    intro hx
    by_contra ne
    exact sep a ha a ha x (m a) hx (hm a ha) (joined stable (sub ha) hx (hm a ha) ne).1
  have all := cover62 G S R free stable cap sub m unique
    (fun a ha => safe a ha _ (unique a ha))
    (fun a ha b hb => sep a ha b hb _ _ (hm a ha) (hm b hb))
  let X := Sᶜ.erase v
  let H := X.filter fun x => 5 ≤ weight G S x
  let N := fun a => univ.filter (G.Adj a)
  let Y := (S \ R).biUnion N
  have count : X.card = 48 := by
    have eq := card_erase_add_one (mem_compl.mpr out)
    rw [card_compl,Fintype.card_fin] at eq
    unfold X
    omega
  have heavy : H.card ≤ excess61 G v S := by
    unfold H excess61
    rw [card_filter]
    apply sum_le_sum
    intro x _
    split <;> omega
  have bound : Y.card ≤ (S \ R).card * 12 := by
    calc
      _ ≤ ∑ a ∈ S \ R, (N a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ S \ R, 12 := sum_le_sum fun a _ => deg a
      _ = _ := by rw [sum_const,smul_eq_mul]
  have incl : X ⊆ (Y ∪ H) ∪ R.image m := by
    intro x hx
    by_cases mem : x ∈ Y
    · exact mem_union_left _ (mem_union_left _ mem)
    by_cases large : 5 ≤ weight G S x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,large⟩))
    have localize (a : Fin n) (ha : a ∈ S) (xa : G.Adj x a) : a ∈ R := by
      by_contra no
      exact mem (mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,no⟩,
        mem_filter.mpr ⟨mem_univ _,xa.symm⟩⟩)
    obtain ⟨a,ha,eq⟩ := all x (mem_compl.mp (mem_of_mem_erase hx)) (by omega) localize
    exact mem_union_right _ (mem_image.mpr ⟨a,ha,eq.symm⟩)
  have cost := (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add bound heavy)) card_image_le))
  have := card_sdiff_add_card_eq_card sub
  omega


/-- One good pure anchor cannot partner all nine or ten pivots. If there
are fewer than nine private pivots, the budget is tight, so every pivot
is supported, every singleton mate is harmless, and the good mate is private. -/
lemma solo61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (hn : n = 61) (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (lo : 9 ≤ P.card) (hi : P.card ≤ 10) (size : S.card = 12)
    (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card) (out : v ∉ S) (sub : P ⊆ S)
    (pure : ∀ s ∈ S \ P, Pure G s) (_adj : ∀ s ∈ S \ P, G.Adj v s)
    (short :
      P.card + 24 + excess61 G v S +
        (∑ x ∈ S \ P, (min 4 (univ.filter (Active G x)).card + 2*deficit61 G x)) <
        15 + ∑ y ∈ Sᶜ, (4 - weight G S y))
    (s : Fin n) (one : (S \ P).filter (Good G S) = {s})
    (part : ∀ a ∈ P, Partner62 G v S s a) : False := by
  have sm : s ∈ (S \ P).filter (Good G S) := by rw [one]; exact mem_singleton_self _
  obtain ⟨sl,good⟩ := mem_filter.mp sm
  have hs := (mem_sdiff.mp sl).1
  have ps := pure s sl
  have ctx := count61 G v S P size free stable sub short
  dsimp only at ctx
  rw [one,card_singleton] at ctx
  obtain ⟨budget,tight⟩ := ctx
  have diff := card_sdiff_add_card_eq_card sub
  have low : excess61 G v S ≤ 2 := by omega
  by_cases many : (missed61 G S P).card + 9 ≤ P.card
  · let R := P \ missed61 G S P
    have inc : R ⊆ P := sdiff_subset
    have big : 9 ≤ R.card := by
      have eq := card_sdiff_add_card_eq_card (show missed61 G S P ⊆ P from filter_subset _ _)
      unfold R
      omega
    have priv (a : Fin n) (ha : a ∈ R) : ∃ x, Private G S a x := by
      by_contra no
      exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨inc ha,no⟩)
    have all (a : Fin n) (ha : a ∈ R) (x : Fin n) (hx : x ∈ Q G S a) : Private G S a x := by
      obtain ⟨w,pw⟩ := priv a ha
      by_cases e : x = w
      · exact e.symm ▸ pw
      exact (notPrivatePivot61 G S free stable a x w (sub (inc ha)) pw e hx).elim
    obtain ⟨u,um,_⟩ := good
    apply soloBound61 G v S R hn deg size free stable cap out (inc.trans sub) big low u
    · intro a ha
      obtain ⟨x,px⟩ := priv a ha
      exact ⟨x,priv_Q G S free a x px⟩
    · intro a ha x hx
      exact forcePartnerPrivate61 G v S free stable cap s u a x hs ps um
        (part a (inc ha)) (all a ha x hx)
    intro a ha x eq
    exact Or.inl (all a ha x (by rw [eq]; exact mem_singleton_self _)).2.2.1
  have kc : (P.filter fun a => Weighted151.P65.Q G S a = ∅).card = 0 := by omega
  have hc : ((S \ P).filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card = 0 := by
    omega
  have pr : ∃ u, Private G S s u := by
    by_contra no
    have h : s ∈ (S \ P).filter (fun a => Good G S a ∧ ¬ ∃ u, Private G S a u) :=
      mem_filter.mpr ⟨sl,good,no⟩
    rw [card_eq_zero.mp hc] at h
    exact notMem_empty _ h
  obtain ⟨u,pu⟩ := pr
  have safe := tight (by omega)
  apply soloBound61 G v S P hn deg size free stable cap out sub lo low u
  · intro a ha
    apply nonempty_iff_ne_empty.mpr
    intro no
    have hit : a ∈ P.filter (fun b => Q G S b = ∅) := mem_filter.mpr ⟨ha,no⟩
    rw [card_eq_zero.mp kc] at hit
    exact notMem_empty _ hit
  · intro a ha x hx
    exact force_lone62 G v S free stable cap s u a x hs ps pu (part a ha) hx
  exact fun a ha x eq => (safe a ha x eq).2

end Weighted151.P65

/- With just one good pure anchor it has every active anchor as a partner.
A missing partner costs at least two units of excess at a full anchor.
With a degree deficit instead, at least seventeen distinct pairs must
fit among ten private mates, eight of them mutually nonadjacent. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

private lemma deficitCase61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (hn : n = 61) (cap : ∀ T, Free G T → T.card ≤ 12)
    (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12)
    (size : S.card = 12) (free : Free G S) (out : v ∉ S) (sub : P ⊆ S)
    (va : P ⊆ univ.filter (Active G v)) (vs : ∀ s ∈ S \ P, G.Adj v s)
    (ten : P.card = 10) (priv : ∀ a ∈ P, ∃ u, Private G S a u)
    (s u : Fin n) (sl : s ∈ S \ P) (pure : Pure G s) (mate : Private G S s u)
    (delta : (∑ x ∈ S \ P, deficit61 G x) = 1) (ex : excess61 G v S = 0) : False := by
  have stable := stableCap65 cap size
  have limit (T) (h : Weighted151.Free G T) : T.card ≤ S.card := (cap T h).trans_eq size.symm
  let L := S \ P
  have hs := (mem_sdiff.mp sl).1
  have ls : L.card = 2 := by unfold L; rw [card_sdiff_of_subset sub,size,ten]
  have star : S = univ.filter (G.Adj v) := by
    apply eq_of_subset_of_card_le _ ((deg v).trans_eq size.symm)
    intro a ha
    by_cases ap : a ∈ P
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (va ap)).2.1⟩
    exact mem_filter.mpr ⟨mem_univ _,vs a (mem_sdiff.mpr ⟨ha,ap⟩)⟩
  have light (x) (hx : x ∈ Sᶜ.erase v) : weight G S x ≤ 4 := by
    have h : weight G S x - 4 ≤ excess61 G v S :=
      single_le_sum (f := fun y => weight G S y - 4) (fun _ _ => Nat.zero_le _) hx
    omega
  let D := partners62 G v S s
  have many : 9 ≤ D.card := by
    have skip : skipped62 G v S s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨_,xo,xv,wt,_⟩ := (mem_filter.mp hx).2
      exact (light x (mem_erase.mpr ⟨xv,mem_compl.mpr xo⟩)).not_gt wt
    have ds : deficit61 G s ≤ 1 := (single_le_sum (f := deficit61 G)
      (fun _ _ => Nat.zero_le _) sl).trans_eq delta
    have h := partner_count62 G v S star free stable limit s u hs pure (priv_Q G S free s u mate)
    rw [skip,card_empty] at h
    unfold deficit61 at ds
    unfold D
    omega
  have eight : 8 ≤ (D ∩ P).card := by
    have inc : D \ P ⊆ L.erase s := by
      intro a ha
      obtain ⟨ad,ap⟩ := mem_sdiff.mp ha
      obtain ⟨as',pa⟩ := mem_filter.mp ad
      exact mem_erase.mpr ⟨pa.2.1.symm,mem_sdiff.mpr ⟨as',ap⟩⟩
    have bd := card_le_card inc
    rw [card_erase_of_mem sl,ls] at bd
    have := card_sdiff_add_card_inter D P
    omega
  obtain ⟨I,inc,ic⟩ := exists_subset_card_eq eight
  have ip : I ⊆ P := inc.trans inter_subset_right
  have forced (a) (ha : a ∈ I) (z) (hz : Private G S a z) :
      G.Adj u z ∧ ¬ Active G u z :=
    force_lone62 G v S free stable limit s u a z hs pure mate
      (mem_filter.mp (mem_inter.mp (inc ha)).1).2 (priv_Q G S free a z hz)
  have ind (a) (ha : a ∈ I) (b) (hb : b ∈ I) (_ : a ≠ b) (y z)
      (hy : Private G S a y) (hz : Private G S b z) : ¬ G.Adj y z := by
    obtain ⟨uy,lone⟩ := forced a ha y hy
    exact fun yz => lone ⟨uy,z,(forced b hb z hz).1,yz⟩
  let N := fun a => (univ.filter (G.Adj a)).erase v
  have demand : (L.biUnion N).card ≤ 21 := by
    have eq (a) (ha : a ∈ L) : (N a).card + deficit61 G a = 11 := by
      have le := deg a
      unfold N deficit61
      rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,(vs a ha).symm⟩)]
      have : 0 < (univ.filter (G.Adj a)).card :=
        card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,(vs a ha).symm⟩⟩
      omega
    have count := sum_congr (s₂ := L) rfl eq
    rw [sum_add_distrib,sum_const,smul_eq_mul,ls] at count
    change (∑ x ∈ L, deficit61 G x) = 1 at delta
    have upper : (L.biUnion N).card ≤ ∑ a ∈ L, (N a).card := card_biUnion_le
    omega
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using priv
  let Y := Sᶜ.erase v
  let B := P.image f
  let R := Y \ (L.biUnion N ∪ B)
  have outside (x) (h : x ∈ R) : x ∉ S :=
    mem_compl.mp (mem_of_mem_erase (mem_sdiff.mp h).1)
  have near (x) (h : x ∈ R) (a) (ha : a ∈ S) (e : G.Adj x a) : a ∈ P := by
    by_contra ap
    have xv := (mem_erase.mp (mem_sdiff.mp h).1).1
    exact (mem_sdiff.mp h).2 (mem_union_left _ (mem_biUnion.mpr ⟨a,
      mem_sdiff.mpr ⟨ha,ap⟩,mem_erase.mpr ⟨xv,mem_filter.mpr ⟨mem_univ _,e.symm⟩⟩⟩))
  have wt (x) (h : x ∈ R) : weight G S x = 4 := by
    have small := light x (mem_sdiff.mp h).1
    by_contra ne
    obtain ⟨a,ha,ok⟩ := replace free (stable.1 x (outside x h)) (by omega)
    have pivot : x ∈ Q G S a := mem_filter.mpr ⟨mem_compl.mpr (outside x h),ok⟩
    have pa := near x h a ha (mem_filter.mp (old_block free stable ha pivot).1).2
    have neq : x ≠ f a := fun e =>
      (mem_sdiff.mp h).2 (mem_union_right _ (mem_image.mpr ⟨a,pa,e.symm⟩))
    exact notPrivatePivot61 G S free stable a x (f a) ha (hf a pa) neq pivot
  have bd := mantelIndependent61 G S R P free stable limit sub (fun a ha => ⟨f a,hf a ha⟩)
    outside wt near I ip ten ic ind
  have ys : Y.card = 48 := by
    unfold Y
    rw [card_erase_of_mem (mem_compl.mpr out),card_compl,Fintype.card_fin,size,hn]
  have bs : B.card ≤ P.card := card_image_le
  have ub := card_union_le (L.biUnion N) B
  have lb : Y.card - (L.biUnion N ∪ B).card ≤ R.card := le_card_sdiff _ _
  omega

lemma missing61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (hn : n = 61) (cap : ∀ T, Free G T → T.card ≤ 12)
    (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12)
    (size : S.card = 12) (free : Free G S) (out : v ∉ S) (sub : P ⊆ S)
    (va : P ⊆ univ.filter (Active G v)) (big : ∀ a ∈ P, 8 ≤ (univ.filter (Active G a)).card)
    (pure : ∀ s ∈ S \ P, Pure G s) (vs : ∀ s ∈ S \ P, G.Adj v s)
    (q : 9 ≤ P.card) (small : P.card ≤ 10)
    (bad : P.card + 24 + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
       (∑ x ∈ S \ P, (min 4 (univ.filter (Active G x)).card +
         2*(12-(univ.filter (G.Adj x)).card))) <
       15 + (∑ y ∈ Sᶜ, (4 - weight G S y)))
    (s : Fin n) (only : ((S \ P).filter (Good G S)) = {s}) :
    ∀ a ∈ P, Partner62 G v S s a := by
  obtain ⟨sl,gs⟩ : s ∈ S \ P ∧ Good G S s :=
    mem_filter.mp (show s ∈ (S \ P).filter (Good G S) by rw [only]; exact mem_singleton_self _)
  obtain ⟨saving,_⟩ := count61 G v S P size free (stableCap65 cap size) sub bad
  rw [only,card_singleton,card_sdiff_of_subset sub,size] at saving
  have priv (miss : (missed61 G S P).card = 0) (a) (ha : a ∈ P) :
      ∃ u, Private G S a u := by
    by_contra no
    have hi : 0 < (missed61 G S P).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,no⟩⟩
    omega
  by_cases delta : (∑ x ∈ S \ P, deficit61 G x) = 0
  · have full (x) (hx : x ∈ S \ P) : (univ.filter (G.Adj x)).card = 12 := by
      have le := deg x
      have ds : deficit61 G x ≤ 0 :=
        (single_le_sum (f := deficit61 G) (fun _ _ => Nat.zero_le _) hx).trans_eq delta
      unfold deficit61 at ds
      omega
    intro a ha
    obtain ⟨x,hx,sx,_,_,p|hi⟩ := fullLink61 G v S free cap s a (mem_sdiff.mp sl).1
      (pure s sl) (vs s sl) (full s sl) (sub ha) (mem_filter.mp (va ha)).2
    · exact p
    have ex : weight G S x - 4 ≤ excess61 G v S :=
      single_le_sum (f := fun y => weight G S y - 4) (fun _ _ => Nat.zero_le _) hx
    have spent (y) (hy : y ∈ Sᶜ.erase v) (high : 5 ≤ weight G S y) :
        ∃ t ∈ S \ P, G.Adj y t := by
      by_cases e : x = y
      · exact ⟨s,sl,e ▸ sx.symm⟩
      have ye : y ∈ (Sᶜ.erase v).erase x := mem_erase.mpr ⟨Ne.symm e,hy⟩
      have bd : weight G S y - 4 ≤ ∑ z ∈ (Sᶜ.erase v).erase x, (weight G S z - 4) :=
        single_le_sum (f := fun z => weight G S z - 4) (fun _ _ => Nat.zero_le _) ye
      have eq : (∑ z ∈ (Sᶜ.erase v).erase x, (weight G S z - 4)) +
          (weight G S x - 4) = excess61 G v S :=
        sum_erase_add _ (fun z => weight G S z - 4) hx
      omega
    exact (countPure61 G v S P hn cap deg size free out sub va big pure vs full
      (priv (by omega)) spent (.inl ⟨by omega,by omega⟩)).elim
  have ps : ∃ u, Private G S s u := by
    by_contra no
    have hi : 0 < ((S \ P).filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card :=
      card_pos.mpr ⟨s,mem_filter.mpr ⟨sl,gs,no⟩⟩
    omega
  obtain ⟨u,pu⟩ := ps
  exact (deficitCase61 G v S P hn cap deg size free out sub va vs (by omega)
    (priv (by omega)) s u sl (pure s sl) pu (by omega) (by omega)).elim

end Weighted151.P65

/- Four-for-three exchange across pure anchors. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- Choose one partner per relevant row, with no reuse of rows or partners. -/
lemma select61 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u : Fin n) (hs : s ∈ S) (pure : Pure G s) (mate : u ∈ Q G S s) :
    ∃ D : Finset (Fin n), D ⊆ partners62 G v S s ∧
      (univ.filter (G.Adj s)).card ≤ D.card + (skipped62 G v S s).card + 2 ∧
      ∃ g : Fin n → Fin n, Set.InjOn g D ∧ ∀ a ∈ D, Row62 G v S s a (g a) := by
  let N := univ.filter (G.Adj s)
  let X := (N \ {v,u}) \ skipped62 G v S s
  have us := (mem_filter.mp (old_block free stable hs mate).1).2
  have hits (x : Fin n) (hx : x ∈ X) :
      ∃ t ∈ partners62 G v S s, Row62 G v S s t x := by
    obtain ⟨h,keep⟩ := mem_sdiff.mp hx
    obtain ⟨xn,hx⟩ := mem_sdiff.mp h
    rw [mem_insert, mem_singleton, not_or] at hx
    have xs := (mem_filter.mp xn).2.symm
    have out : x ∉ S := by
      exact fun h => pure x (internal_active G S free hs h xs.symm)
    exact find_partner62 free stable hs pure mate hx.1 out xs hx.2 keep
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using hits
  let D := X.image f
  have inject : X.card ≤ D.card := by
    apply card_le_card_of_injOn f
    · exact fun x hx => mem_image_of_mem f hx
    intro x hx y hy eq
    obtain ⟨ht,st,_⟩ : Partner62 G v S s (f x) := (mem_filter.mp (hf x hx).1).2
    exact partner_unique62 free cap hs pure mate us ht st (hf x hx).2 (eq.symm ▸ (hf y hy).2)
  have small : ({v,u} : Finset (Fin n)).card ≤ 2 := by
    by_cases ne : v = u
    · simp [ne]
    · exact (card_pair ne).le
  have cover : N ⊆ (X ∪ skipped62 G v S s) ∪ {v,u} := by
    intro x hx
    by_cases h : x ∈ ({v,u} : Finset (Fin n))
    · exact mem_union_right _ h
    apply mem_union_left
    by_cases k : x ∈ skipped62 G v S s
    · exact mem_union_right _ k
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,h⟩,k⟩)
  have lift (a) (ha : a ∈ D) : ∃ x ∈ X, f x = a := mem_image.mp ha
  choose! g hg using lift
  refine ⟨D,?_,(card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_right inject _)) small)),g,?_,?_⟩
  · intro a ha
    rw [← (hg a ha).2]
    exact (hf _ (hg a ha).1).1
  · intro a ha b hb h
    exact (hg a ha).2.symm.trans ((congrArg f h).trans (hg b hb).2)
  intro a ha
  have r := (hf _ (hg a ha).1).2
  rw [(hg a ha).2] at r
  exact r

section
variable {G : SimpleGraph (Fin n)} {S B : Finset (Fin n)}
    {s t v x y a u w : Fin n}

private lemma noMateEdge61 (hs : s ∈ S) (ps : Pure G s) (st : s ≠ t)
    (wm : w ∈ Q G S t) : ¬ G.Adj w s := by
  intro ws
  exact ps w (internal_active G _ (mem_filter.mp wm).2 (mem_insert_of_mem
    (mem_erase.mpr ⟨st,hs⟩)) (mem_insert_self _ _) ws.symm)

private lemma noRowEdge61 (hs : s ∈ S) (ps : Pure G s) (st : s ≠ t)
    (sa : s ≠ a) (row : Row62 G v S t a y) : ¬ G.Adj y s := by
  intro ys
  obtain ⟨_,_,_,_,ya,prop⟩ := row
  apply ps y
  rcases prop with ⟨_,_,_,more⟩ | more
  · obtain ⟨_,z,yz,sz⟩ := (more s hs st sa ys).2
    exact ⟨ys.symm,z,sz,yz⟩
  exact ⟨ys.symm,a,(more s hs st sa ys).symm,ya⟩

private lemma safeAdd61 (um : u ∈ Q G S s) (ok : Free G B)
    (contact : ∀ z ∈ B, G.Adj u z → z ∈ S.erase s) :
    Free G (insert u B) := by
  by_contra bad
  obtain ⟨C,cl,incl,uc⟩ := blocked ok (Subset.refl _) bad
  apply (mem_filter.mp um).2 C cl
  intro z zc
  by_cases zu : z = u
  · exact mem_insert.mpr (.inl zu)
  exact mem_insert_of_mem (contact z ((mem_insert.mp (incl zc)).resolve_left zu)
    (cl.1.1 uc zc (Ne.symm zu)))


private lemma bothRowsFree61 (free : Free G S) (ps : Pure G s) (pt : Pure G t)
    (rx : Row62 G v S s a x) (ry : Row62 G v S t a y)
    (xy : x ≠ y) (rs : B ⊆ (S.erase s).erase a) (rt : B ⊆ (S.erase t).erase a) :
    Free G (insert y (insert x B)) := by
  have ok : Free G B := fun T cl sub => free T cl (sub.trans (rs.trans
    ((erase_subset _ _).trans (erase_subset _ _))))
  have fx := insert_partner62 ps rx ok (fun _ h => Or.inr (rs h))
  have fy := insert_partner62 pt ry ok (fun _ h => Or.inr (rt h))
  by_contra bad
  obtain ⟨C,cl,inside,yc⟩ := blocked fx (Subset.refl _) bad
  have xc : x ∈ C := by
    by_contra nx
    apply fy C cl
    intro d dc
    rcases mem_insert.mp (inside dc) with h|h
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun e => nx (e ▸ dc)))
  have xa := rx.2.2.2.2.1
  have ya := ry.2.2.2.2.1
  rcases rx.2.2.2.2.2 with left|more
  · exact left.1 ⟨xa,y,cl.1.1 xc yc xy,ya.symm⟩
  obtain ⟨d,dc,ad⟩ := misses cl a
  have dx : d ≠ x := fun e => ad (e.symm ▸ xa.symm)
  have dy : d ≠ y := fun e => ad (e.symm ▸ ya.symm)
  have rem := (mem_insert.mp ((mem_insert.mp (inside dc)).resolve_left dy)).resolve_left dx
  obtain ⟨da,rest⟩ := mem_erase.mp (rs rem)
  obtain ⟨ds,mem⟩ := mem_erase.mp rest
  exact ad (more d mem ds da (cl.1.1 xc dc dx.symm))

end

/-- Four-for-three exchange. Removing both pure anchors and their common
partner makes room for both rows and both mates unless a cross edge exists. -/
lemma crossEdge61 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u t w a x y : Fin n) (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s)
    (ht : t ∈ S) (pt : Pure G t) (wm : w ∈ Q G S t) (st : s ≠ t)
    (nonadj : ¬ G.Adj u w) (ha : a ∈ S) (sa : s ≠ a) (ta : t ≠ a)
    (rx : Row62 G v S s a x) (ry : Row62 G v S t a y) :
    G.Adj u y ∨ G.Adj w x := by
  by_contra! no
  have us := (mem_filter.mp (old_block free stable hs um).1).2
  have wt := (mem_filter.mp (old_block free stable ht wm).1).2
  have xs := rx.2.2.2.1
  have yt := ry.2.2.2.1
  have ux : u ≠ x := fun e => rx.2.2.1 (e ▸ um)
  have wy : w ≠ y := fun e => ry.2.2.1 (e ▸ wm)
  have uw : u ≠ w := fun e => noMateEdge61 hs ps st wm (e ▸ us)
  have uy : u ≠ y := fun e => noMateEdge61 ht pt st.symm um (e.symm ▸ yt)
  have wx : w ≠ x := fun e => noMateEdge61 hs ps st wm (e.symm ▸ xs)
  have xy : x ≠ y := fun e => noRowEdge61 hs ps st sa ry (e ▸ xs)
  let R := ((S.erase s).erase t).erase a
  have sub : R ⊆ S := (erase_subset _ _).trans
    ((erase_subset _ _).trans (erase_subset _ _))
  have rs : R ⊆ (S.erase s).erase a := by
    intro z hz
    obtain ⟨za,hz⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨za,mem_of_mem_erase hz⟩
  have rt : R ⊆ (S.erase t).erase a := by
    intro z hz
    obtain ⟨za,zh⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨za,mem_erase.mpr ⟨(mem_erase.mp zh).1,sub hz⟩⟩
  have fy := bothRowsFree61 free ps pt rx ry xy rs rt
  have fu : Free G (insert u (insert y (insert x R))) := by
    apply safeAdd61 um fy
    intro z hz uz
    rcases mem_insert.mp hz with rfl|h
    · exact (no.1 uz).elim
    rcases mem_insert.mp h with rfl|h
    · exact (separates62 ps us xs uz).elim
    exact mem_of_mem_erase (rs h)
  have fw : Free G (insert w (insert u (insert y (insert x R)))) := by
    apply safeAdd61 wm fu
    intro z hz wz
    rcases mem_insert.mp hz with rfl|h
    · exact (nonadj wz.symm).elim
    rcases mem_insert.mp h with rfl|h
    · exact (separates62 pt wt yt wz).elim
    rcases mem_insert.mp h with rfl|h
    · exact (no.2 wz).elim
    exact mem_of_mem_erase (rt h)
  have xo : x ∉ R := fun h => rx.2.1 (sub h)
  have yo : y ∉ insert x R := fun h => ry.2.1 (sub ((mem_insert.mp h).resolve_left xy.symm))
  have uo : u ∉ insert y (insert x R) := fun h => mem_compl.mp (mem_filter.mp um).1
    (sub ((mem_insert.mp ((mem_insert.mp h).resolve_left uy)).resolve_left ux))
  have wo : w ∉ insert u (insert y (insert x R)) := fun h => mem_compl.mp (mem_filter.mp wm).1
    (sub ((mem_insert.mp ((mem_insert.mp ((mem_insert.mp h).resolve_left
      uw.symm)).resolve_left wy)).resolve_left wx))
  have count : R.card + 1 = ((S.erase s).erase t).card := card_erase_add_one
    (mem_erase.mpr ⟨ta.symm,mem_erase.mpr ⟨sa.symm,ha⟩⟩)
  have one := card_erase_add_one hs
  have two := card_erase_add_one (mem_erase.mpr ⟨st.symm,ht⟩)
  have bound := cap _ fw
  rw [card_insert_of_notMem wo,card_insert_of_notMem uo,card_insert_of_notMem yo,
    card_insert_of_notMem xo] at bound
  omega

section
variable {G : SimpleGraph (Fin n)} {S P D E F : Finset (Fin n)}
    {s t r u w v : Fin n} {f g j : Fin n → Fin n}

/-- Each common partner contributes a distinct element of one of the two
neighbour lists. -/
private lemma crossRows61 (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card)
    (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s)
    (ht : t ∈ S) (pt : Pure G t) (wm : w ∈ Q G S t) (st : s ≠ t)
    (nonadj : ¬ G.Adj u w) (ds : D ⊆ partners62 G v S s)
    (dt : E ⊆ partners62 G v S t)
    (fi : Set.InjOn f D) (fr : ∀ a ∈ D, Row62 G v S s a (f a))
    (gi : Set.InjOn g E) (gr : ∀ a ∈ E, Row62 G v S t a (g a)) :
    (D ∩ E).card ≤ ((E.image g).filter (G.Adj u)).card +
      ((D.image f).filter (G.Adj w)).card := by
  let A := E.filter (fun a => G.Adj u (g a))
  let B := D.filter (fun a => G.Adj w (f a))
  have sub : D ∩ E ⊆ A ∪ B := by
    intro a ha
    obtain ⟨ad,ae⟩ := mem_inter.mp ha
    obtain ⟨as',sa,_⟩ : Partner62 G v S s a := (mem_filter.mp (ds ad)).2
    have ta := (mem_filter.mp (dt ae)).2.2.1
    rcases crossEdge61 G v S free stable cap s u t w a (f a) (g a) hs ps um ht pt wm st
      nonadj as' sa ta (fr a ad) (gr a ae) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨ae,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ad,h⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · apply card_le_card_of_injOn g
    · intro a ha
      obtain ⟨ae,h⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image_of_mem _ ae,h⟩
    intro a ha b hb h
    exact gi (mem_filter.mp ha).1 (mem_filter.mp hb).1 h
  apply card_le_card_of_injOn f
  · intro a ha
    obtain ⟨ad,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ ad,h⟩
  intro a ha b hb h
  exact fi (mem_filter.mp ha).1 (mem_filter.mp hb).1 h

private lemma crossCapacity61 (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s)
    (ds : D ⊆ partners62 G v S s) (B : Finset (Fin n))
    (ok : ∀ x ∈ B, G.Adj u x ∧ x ∉ S ∧ x ∉ (P ∩ D).biUnion (Q G S)) :
    1 + ((P ∩ D).biUnion (Q G S)).card + B.card ≤ 12 := by
  let A := (P ∩ D).biUnion (Q G S)
  have ns : s ∉ A := by
    intro h
    obtain ⟨a,_,m⟩ := mem_biUnion.mp h
    exact mem_compl.mp (mem_filter.mp m).1 hs
  have dis : Disjoint (insert s A) B := by
    apply Finset.disjoint_left.mpr
    intro x h b
    rcases mem_insert.mp h with rfl|h
    · exact (ok _ b).2.1 hs
    exact (ok _ b).2.2 h
  have sub : insert s A ∪ B ⊆ univ.filter (G.Adj u) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hx with h|h
    · rcases mem_insert.mp h with rfl|h
      · exact (mem_filter.mp (old_block free stable hs um).1).2
      obtain ⟨a,ha,m⟩ := mem_biUnion.mp h
      have pa := (mem_filter.mp (ds (mem_inter.mp ha).2)).2
      exact (force62 G v S free stable cap s u a x hs ps um pa m).1
    exact (ok x h).1
  have bound := (card_le_card sub).trans (deg u)
  rw [card_union_of_disjoint dis,card_insert_of_notMem ns,add_comm A.card 1] at bound
  exact bound

private lemma crossFresh61 (ht : t ∈ S) (pt : Pure G t) (td : t ∉ D)
    (gr : ∀ a ∈ E, Row62 G v S t a (g a))
    {x : Fin n} (h : x ∈ (E.image g).filter (G.Adj u)) :
    G.Adj u x ∧ x ∉ S ∧ x ∉ (P ∩ D).biUnion (Q G S) := by
  obtain ⟨im,ux⟩ := mem_filter.mp h
  obtain ⟨a,ae,rfl⟩ := mem_image.mp im
  have row := gr a ae
  refine ⟨ux,row.2.1,?_⟩
  intro m
  obtain ⟨b,bp,mb⟩ := mem_biUnion.mp m
  exact noMateEdge61 ht pt (fun e => td (e.symm ▸ (mem_inter.mp bp).2)) mb row.2.2.2.1

end

/-- Two good anchors. Each mate must pay for the anchor itself, for all
distinct mates at its partners in P, and for its share of the cross edges. -/
lemma crossTwo61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (s u t w : Fin n) (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s)
    (ht : t ∈ S) (pt : Pure G t) (wm : w ∈ Q G S t) (st : s ≠ t)
    (nonadj : ¬ G.Adj u w) (D E : Finset (Fin n))
    (ds : D ⊆ partners62 G v S s) (dt : E ⊆ partners62 G v S t)
    (td : t ∉ D) (se : s ∉ E)
    (fs : ∃ f : Fin n → Fin n, Set.InjOn f D ∧ ∀ a ∈ D, Row62 G v S s a (f a))
    (ft : ∃ g : Fin n → Fin n, Set.InjOn g E ∧ ∀ a ∈ E, Row62 G v S t a (g a)) :
    2 + ((P ∩ D).biUnion (Q G S)).card + ((P ∩ E).biUnion (Q G S)).card +
      (D ∩ E).card ≤ 24 := by
  obtain ⟨f,fi,fr⟩ := fs
  obtain ⟨g,gi,gr⟩ := ft
  have both := crossRows61 free stable cap hs ps um ht pt wm st nonadj ds dt fi fr gi gr
  have first := crossCapacity61 (P := P) free stable cap deg hs ps um ds
    ((E.image g).filter (G.Adj u)) (fun _ h => crossFresh61 ht pt td gr h)
  have second := crossCapacity61 (P := P) free stable cap deg ht pt wm dt
    ((D.image f).filter (G.Adj w)) (fun _ h => crossFresh61 hs ps se fr h)
  omega

private lemma crossDouble61 {G : SimpleGraph (Fin n)} {S P D E F : Finset (Fin n)}
    {s t r u v : Fin n} {g j : Fin n → Fin n}
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s) (ds : D ⊆ partners62 G v S s)
    (ht : t ∈ S) (pt : Pure G t) (td : t ∉ D) (gr : ∀ a ∈ E, Row62 G v S t a (g a))
    (hr : r ∈ S) (pr : Pure G r) (rd : r ∉ D) (jr : ∀ a ∈ F, Row62 G v S r a (j a))
    (tr : t ≠ r) (tf : t ∉ F) :
    1 + ((P ∩ D).biUnion (Q G S)).card + ((E.image g).filter (G.Adj u)).card +
      ((F.image j).filter (G.Adj u)).card ≤ 12 := by
  let X := (E.image g).filter (G.Adj u)
  let Y := (F.image j).filter (G.Adj u)
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ae,ax⟩ := mem_image.mp (mem_filter.mp hx).1
    obtain ⟨b,bf,bx⟩ := mem_image.mp (mem_filter.mp hy).1
    have ta : t ≠ b := fun e => tf (e.symm ▸ bf)
    have nt := noRowEdge61 ht pt tr ta (jr b bf)
    rw [bx,← ax] at nt
    exact nt (gr a ae).2.2.2.1
  rw [add_assoc _ X.card Y.card,← card_union_of_disjoint dis]
  apply crossCapacity61 free stable cap deg hs ps um ds
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact crossFresh61 ht pt td gr h
  exact crossFresh61 hr pr rd jr h

/-- With three good anchors, cross edges from two other lists are distinct
at every mate. This pays for all three pairwise intersections at once. -/
lemma crossThree61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (s u t w r z : Fin n) (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s)
    (ht : t ∈ S) (pt : Pure G t) (wm : w ∈ Q G S t)
    (hr : r ∈ S) (pr : Pure G r) (zm : z ∈ Q G S r)
    (st : s ≠ t) (sr : s ≠ r) (tr : t ≠ r)
    (uw : ¬ G.Adj u w) (uz : ¬ G.Adj u z) (wz : ¬ G.Adj w z)
    (D E F : Finset (Fin n)) (ds : D ⊆ partners62 G v S s)
    (dt : E ⊆ partners62 G v S t) (dr : F ⊆ partners62 G v S r)
    (td : t ∉ D) (rd : r ∉ D) (se : s ∉ E) (re : r ∉ E) (sf : s ∉ F) (tf : t ∉ F)
    (fs : ∃ f : Fin n → Fin n, Set.InjOn f D ∧ ∀ a ∈ D, Row62 G v S s a (f a))
    (ft : ∃ g : Fin n → Fin n, Set.InjOn g E ∧ ∀ a ∈ E, Row62 G v S t a (g a))
    (fr : ∃ j : Fin n → Fin n, Set.InjOn j F ∧ ∀ a ∈ F, Row62 G v S r a (j a)) :
    3 + ((P ∩ D).biUnion (Q G S)).card + ((P ∩ E).biUnion (Q G S)).card +
      ((P ∩ F).biUnion (Q G S)).card + (D ∩ E).card + (D ∩ F).card + (E ∩ F).card ≤ 36 := by
  obtain ⟨f,fi,fx⟩ := fs
  obtain ⟨g,gi,gx⟩ := ft
  obtain ⟨j,ji,jx⟩ := fr
  have de := crossRows61 free stable cap hs ps um ht pt wm st uw ds dt fi fx gi gx
  have df := crossRows61 free stable cap hs ps um hr pr zm sr uz ds dr fi fx ji jx
  have ef := crossRows61 free stable cap ht pt wm hr pr zm tr wz dt dr gi gx ji jx
  have first := crossDouble61 (P := P) free stable cap deg hs ps um ds
    ht pt td gx hr pr rd jx tr tf
  have second := crossDouble61 (P := P) free stable cap deg ht pt wm dt
    hs ps se fx hr pr re jx sr sf
  have third := crossDouble61 (P := P) free stable cap deg hr pr zm dr
    hs ps sf fx ht pt tf gx st se
  omega

end Weighted151.P65

/- Lists of partners of distinct good pure anchors must intersect
at a pivot with a private mate. This separates the first mates. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

lemma backLone61 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u r z : Fin n) (hs : s ∈ S) (pure : Pure G s) (um : u ∈ Q G S s)
    (hr : Partner62 G v S s r) (priv : Private G S r z) : G.Adj u z ∧ ¬ Active G u z := by
  have zm := priv_Q G S free r z priv
  obtain ⟨uz,T,cl,ut,zt,sub⟩ := force62 G v S free stable cap s u r z hs pure um hr zm
  refine ⟨uz,?_⟩
  rintro ⟨_,w,uw,zw⟩
  have sub' : T ⊆ insert z (insert u ((S.erase s).erase r)) := by
    rw [insert_comm,erase_right_comm]
    exact sub
  obtain ⟨b,bm,br,_⟩ := trace62 cl zt ut sub' zw uw
  exact br (priv.2.2.2 b (mem_filter.mp bm).1 (mem_filter.mp bm).2)

lemma skipTwo61 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (s t : Fin n) (hs : s ∈ S) (ps : Pure G s) (ht : t ∈ S) (pt : Pure G t) (st : s ≠ t) :
    (skipped62 G v S s).card + (skipped62 G v S t).card ≤ excess61 G v S := by
  have sub : ({s,t} : Finset (Fin n)) ⊆ S := insert_subset hs (singleton_subset_iff.mpr ht)
  have pure : ∀ a ∈ ({s,t} : Finset (Fin n)), Pure G a := by simp [ps,pt]
  have m := (skip62 G v S {s,t} sub pure).1 (by simp [st])
  simpa [st,excess61] using m

lemma defSum61 (G : SimpleGraph (Fin n)) (L : Finset (Fin n))
    (s t : Fin n) (hs : s ∈ L) (ht : t ∈ L) (st : s ≠ t) :
    deficit61 G s + deficit61 G t ≤ ∑ x ∈ L, deficit61 G x := by
  have sub : ({s,t} : Finset (Fin n)) ⊆ L := insert_subset hs (singleton_subset_iff.mpr ht)
  simpa [st] using sum_le_sum_of_subset (f := deficit61 G) sub

lemma apart61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (size : S.card = 12) (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card)
    (small : (S \ P).card ≤ 3)
    (cost : (missed61 G S P).card + excess61 G v S +
        (∑ x ∈ S \ P, deficit61 G x) ≤ 5)
    (s u t w : Fin n) (hs : s ∈ S \ P) (ps : Pure G s) (um : u ∈ Q G S s)
    (light : weight G S u ≤ 3)
    (ht : t ∈ S \ P) (pt : Pure G t) (wm : w ∈ Q G S t) (st : s ≠ t) :
    ¬ Partner62 G v S s t ∧ ¬ G.Adj u w := by
  have sm := (mem_sdiff.mp hs).1
  have tm := (mem_sdiff.mp ht).1
  obtain ⟨D,ds,bd,_⟩ := select61 G v S free stable cap s u sm ps um
  obtain ⟨E,et,be,_⟩ := select61 G v S free stable cap t w tm pt wm
  have sk := skipTwo61 G v S s t sm ps tm pt st
  have df := defSum61 G (S \ P) s t hs ht st
  have cmb := card_union_add_card_inter D E
  have ub := card_le_card (union_subset (ds.trans (filter_subset _ _))
    (et.trans (filter_subset _ _)))
  have somePivot : ∃ r ∈ D ∩ E, ∃ z, Private G S r z := by
    by_contra! none
    have subset : D ∩ E ⊆ (S \ P).erase s ∪ missed61 G S P := by
      intro r h
      have sr := (mem_filter.mp (ds (mem_inter.mp h).1)).2
      by_cases rp : r ∈ P
      · exact mem_union_right _ (mem_filter.mpr ⟨rp,fun ⟨z,hz⟩ => none r h z hz⟩)
      exact mem_union_left _ (mem_erase.mpr ⟨sr.2.1.symm,mem_sdiff.mpr ⟨sr.1,rp⟩⟩)
    have low := (card_le_card subset).trans (card_union_le _ _)
    have er := card_erase_of_mem hs
    unfold deficit61 at df cost
    omega
  obtain ⟨r,h,z,priv⟩ := somePivot
  have sr := (mem_filter.mp (ds (mem_inter.mp h).1)).2
  have tr := (mem_filter.mp (et (mem_inter.mp h).2)).2
  obtain ⟨uz,lone⟩ := backLone61 G v S free stable cap s u r z sm ps um sr priv
  have wz := (backLone61 G v S free stable cap t w r z tm pt wm tr priv).1
  exact ⟨exclude62_pair G v S free stable cap s u t w r z sm ps um light tm pt wm
    sr tr (priv_Q G S free r z priv),fun uw => lone ⟨uz,w,uw,wz.symm⟩⟩


lemma listCount61 (G : SimpleGraph (Fin n)) (S P D : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (sub : P ⊆ S) :
    let I := (P ∩ D).biUnion (Q G S)
    let C := missed61 G S P
    let K := P.filter fun a => Weighted151.P65.Q G S a = ∅
    (P ∩ D).card ≤ I.card + C.card ∧
      ((P ∩ D).card = I.card + C.card → K.card = 0 → C.card = 0) := by
  intro I C K
  let R := (P ∩ D) \ C
  have get (a : Fin n) (ha : a ∈ R) : ∃ u, Private G S a u := by
    obtain ⟨h,hn⟩ := mem_sdiff.mp ha
    exact by_contradiction fun no => hn (mem_filter.mpr ⟨(mem_inter.mp h).1,no⟩)
  choose! f hf using get
  have pivot {a : Fin n} (h : a ∈ R) : a ∈ P ∩ D := (mem_sdiff.mp h).1
  have inj : Set.InjOn f R := by
    intro a ha b hb eq
    exact (hf b hb).2.2.2 a (sub (mem_inter.mp (pivot ha)).1) (eq ▸ (hf a ha).2.1)
  have into : R.image f ⊆ I := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact mem_biUnion.mpr ⟨a,pivot ha,priv_Q G S free a _ (hf a ha)⟩
  have ce := card_image_of_injOn inj
  have ci := card_le_card into
  have lit := card_le_card (inter_subset_right (s₁ := P ∩ D) (s₂ := C))
  have dec : R.card + ((P ∩ D) ∩ C).card = (P ∩ D).card := card_sdiff_add_card_inter _ _
  refine ⟨by omega,?_⟩
  intro eq k
  have allC : (P ∩ D) ∩ C = C := eq_of_subset_of_card_le inter_subset_right (by omega)
  have allI : R.image f = I := eq_of_subset_of_card_le into (by omega)
  by_contra pos
  obtain ⟨c,hc⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
  have cm := (mem_inter.mp (show c ∈ (P ∩ D) ∩ C from allC.symm ▸ hc)).1
  have cp := (mem_inter.mp cm).1
  have ne : (Q G S c).Nonempty := by
    by_contra! zero
    have mk : c ∈ K := mem_filter.mpr ⟨cp,zero⟩
    have posk := card_pos.mpr ⟨c,mk⟩
    omega
  obtain ⟨x,xm⟩ := ne
  have xi : x ∈ I := mem_biUnion.mpr ⟨c,cm,xm⟩
  rw [← allI] at xi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp xi
  have ca := (hf a ha).2.2.2 c (sub cp) (mem_filter.mp (old_block free stable (sub cp) xm).1).2
  exact (mem_sdiff.mp ha).2 (ca ▸ hc)


lemma chooseLists61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P T : Finset (Fin n))
    (size : S.card = 12) (free : Free G S) (stable : Stable G S)
    (cap : ∀ R, Free G R → R.card ≤ S.card)
    (small : (S \ P).card ≤ 3)
    (cost : (missed61 G S P).card + excess61 G v S +
        (∑ x ∈ S \ P, deficit61 G x) ≤ 5)
    (inc : T ⊆ S \ P) (pure : ∀ s ∈ T, Pure G s) (good : ∀ s ∈ T, Good G S s)
    (s : Fin n) (hs : s ∈ T) :
    ∃ u ∈ Q G S s, weight G S u ≤ 3 ∧ ∃ D : Finset (Fin n),
      D ⊆ partners62 G v S s ∧
      (univ.filter (G.Adj s)).card ≤ D.card + (skipped62 G v S s).card + 2 ∧
      D ⊆ S \ T ∧ D.card + T.card ≤ (P ∩ D).card + (S \ P).card ∧
      ∃ f : Fin n → Fin n, Set.InjOn f D ∧ ∀ a ∈ D, Row62 G v S s a (f a) := by
  obtain ⟨u,um,light⟩ := good s hs
  have sm := (mem_sdiff.mp (inc hs)).1
  obtain ⟨D,ds,bd,f⟩ := select61 G v S free stable cap s u sm (pure s hs) um
  have sub : D ⊆ S \ T := by
    intro t ht
    have rel := (mem_filter.mp (ds ht)).2
    refine mem_sdiff.mpr ⟨rel.1,?_⟩
    intro tm
    obtain ⟨w,wm,_⟩ := good t tm
    exact (apart61 G v S P size free stable cap small cost s u t w (inc hs)
      (pure s hs) um light (inc tm) (pure t tm) wm rel.2.1).1 rel
  refine ⟨u,um,light,D,ds,bd,sub,?_,f⟩
  have missing : D \ P ⊆ (S \ P) \ T := by
    intro a h
    obtain ⟨ad,ap⟩ := mem_sdiff.mp h
    obtain ⟨aS,aT⟩ := mem_sdiff.mp (sub ad)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨aS,ap⟩,aT⟩
  have bound := card_le_card missing
  have part := card_sdiff_add_card_inter D P
  rw [inter_comm] at part
  rw [card_sdiff_of_subset inc] at bound
  have := card_le_card inc
  omega

lemma joint61 (S T D E : Finset (Fin n)) (size : S.card = 12) (sub : T ⊆ S)
    (a : D ⊆ S \ T) (b : E ⊆ S \ T) :
    D.card + E.card + T.card ≤ 12 + (D ∩ E).card := by
  have bd := card_le_card (union_subset a b)
  rw [card_sdiff_of_subset sub] at bd
  have := card_le_card sub
  have := card_union_add_card_inter D E
  omega

end Weighted151.P65

/- Two consequences of equality in the missed-partner bound. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- If omissions at these two pure anchors exhaust the excess, every
positive-excess row sees at least one anchor outside P. -/
lemma spent61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (s t : Fin n) (hs : s ∈ S \ P) (ht : t ∈ S \ P) (ne : s ≠ t)
    (ps : Pure G s) (pt : Pure G t)
    (eq : (skipped62 G v S s).card + (skipped62 G v S t).card = excess61 G v S) :
    ∀ x ∈ Sᶜ.erase v, 5 ≤ weight G S x → ∃ a ∈ S \ P, G.Adj x a := by
  let T : Finset (Fin n) := {s,t}
  have sub : T ⊆ S \ P := insert_subset hs (singleton_subset_iff.mpr ht)
  have pure (a) (ha : a ∈ T) : Pure G a := by
    simp only [T,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ps
    exact pt
  let k := fun x => (T.filter fun a => x ∈ skipped62 G v S a).card
  have inc (a) (_ : a ∈ T) : skipped62 G v S a ⊆ Sᶜ.erase v := by
    intro x hx
    obtain ⟨_,xs,xv,_⟩ := (mem_filter.mp hx).2
    exact mem_erase.mpr ⟨xv,mem_compl.mpr xs⟩
  have paid : (∑ x ∈ Sᶜ.erase v, k x) = excess61 G v S := by
    unfold k
    rw [Block151.flip_mem (skipped62 G v S) inc]
    unfold T
    rw [sum_pair ne,eq]
  have bd (x) (_ : x ∈ Sᶜ.erase v) : k x ≤ weight G S x - 4 :=
    (skip_row62 G v S T (sub.trans sdiff_subset) pure x).1 (card_pair ne).le
  intro x hx high
  have pos : 0 < k x := by
    by_contra! no
    have small := sum_lt_sum bd ⟨x,hx,by omega⟩
    exact paid.not_lt small
  obtain ⟨a,ha⟩ := card_pos.mp pos
  obtain ⟨at',skipped⟩ := mem_filter.mp ha
  exact ⟨a,sub at',(mem_filter.mp skipped).2.1.symm⟩

/-- A good pure anchor forces private mates at its partners to be independent. -/
lemma eight61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s : Fin n) (hs : s ∈ S) (ps : Pure G s) (good : Good G S s)
    (D : Finset (Fin n)) (inc : D ⊆ partners62 G v S s) (many : 8 ≤ (P ∩ D).card) :
    ∃ I ⊆ P, I.card = 8 ∧
      ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ u w, Private G S a u → Private G S b w → ¬ G.Adj u w := by
  obtain ⟨I,sub,size⟩ := exists_subset_card_eq many
  obtain ⟨y,ym,_⟩ := good
  have edge (a) (ha : a ∈ I) (u) (pa : Private G S a u) :=
    force62 G v S free stable cap s y a u hs ps ym
      (mem_filter.mp (inc (mem_inter.mp (sub ha)).2)).2 (priv_Q G S free a u pa)
  refine ⟨I,sub.trans inter_subset_left,size,?_⟩
  intro a ha b hb _ u w pu pw uw
  obtain ⟨_,T,cl,yt,ut,within⟩ := edge a ha u pu
  have yw := (edge b hb w pw).1
  obtain ⟨c,ct,wc⟩ := misses cl w
  have cy : c ≠ y := fun e => wc (e.symm ▸ yw.symm)
  have cu : c ≠ u := fun e => wc (e.symm ▸ uw.symm)
  have mem := mem_of_mem_erase ((mem_insert.mp
    ((mem_insert.mp (within ct)).resolve_left cy)).resolve_left cu)
  exact (mem_erase.mp mem).1 (pu.2.2.2 c (mem_of_mem_erase mem) (cl.1.1 ut ct cu.symm))

end Weighted151.P65

/- With several good anchors, the lists of selected partners and the lists
of mates at those partners both have to fit the same degree budget. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

set_option maxHeartbeats 800000 in
lemma threeGood61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P T : Finset (Fin n))
    (size : S.card = 12) (free : Free G S) (stable : Stable G S)
    (cap : ∀ R, Free G R → R.card ≤ S.card) (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (sub : P ⊆ S) (q : 9 ≤ P.card) (small : P.card ≤ 10)
    (inc : T ⊆ S \ P) (pure : ∀ s ∈ T, Pure G s) (good : ∀ s ∈ T, Good G S s)
    (bound : P.card + 2*((S \ P).card - T.card) + (missed61 G S P).card +
        (P.filter fun a => Weighted151.P65.Q G S a = ∅).card + excess61 G v S +
        2*(∑ x ∈ S \ P, deficit61 G x) ≤ 14)
    (three : T.card = 3) : False := by
  have len := card_sdiff_of_subset sub
  have mx : (S \ P).card ≤ 3 := by omega
  have cost : (missed61 G S P).card + excess61 G v S + (∑ x ∈ S \ P, deficit61 G x) ≤ 5 :=
    by omega
  have build := chooseLists61 G v S P T size free stable cap mx cost inc pure good
  have ts : T ⊆ S := inc.trans sdiff_subset
  have apart := apart61 G v S P size free stable cap mx cost
  have join := joint61 S T (size := size) (sub := ts)
  have count (D) := listCount61 G S P D free stable sub
  have omit' (D : Finset (Fin n)) (a) (h : D ⊆ S \ T) (ha : a ∈ T) : a ∉ D :=
    fun ha' => (mem_sdiff.mp (h ha')).2 ha
  obtain ⟨s,t,r,st,sr,tr,eq⟩ := card_eq_three.mp three
  have hs : s ∈ T := by simp [eq]
  have ht : t ∈ T := by simp [eq]
  obtain ⟨u,um,lu,D,ds,bd,dsub,db,f⟩ := build s hs
  obtain ⟨w,wm,lw,E,et,be,esub,eb,g⟩ := build t ht
  have uw := (apart s u t w (inc hs) (pure s hs) um lu (inc ht) (pure t ht) wm st).2
  have ce := (count E).1
  have de := join D E dsub esub
  have hr : r ∈ T := by simp [eq]
  obtain ⟨z,zm,_,F,fr,bf,fsub,fb,j⟩ := build r hr
  have uz := (apart s u r z (inc hs) (pure s hs) um lu (inc hr) (pure r hr) zm sr).2
  have wz := (apart t w r z (inc ht) (pure t ht) wm lw (inc hr) (pure r hr) zm tr).2
  have cd := (count D).1
  have cf := (count F).1
  have df := join D F dsub fsub
  have ef := join E F esub fsub
  have cross := crossThree61 G v S P free stable cap deg s u t w r z
    (ts hs) (pure s hs) um (ts ht) (pure t ht) wm (ts hr) (pure r hr) zm st sr tr uw uz wz
    D E F ds et fr (omit' D t dsub ht) (omit' D r dsub hr)
    (omit' E s esub hs) (omit' E r esub hr) (omit' F s fsub hs) (omit' F t fsub ht) f g j
  have sk := (skip62 G v S T ts pure).2.1
  have tot := sum_le_sum_of_subset (f := deficit61 G) inc
  change 2 * (∑ x ∈ T, (skipped62 G v S x).card) ≤ 3 * excess61 G v S at sk
  simp only [eq,sum_insert (show s ∉ ({t,r} : Finset (Fin n)) by simp [st,sr]),
    sum_insert (show t ∉ ({r} : Finset (Fin n)) by simp [tr]),sum_singleton] at sk tot
  have ds1 : 10 ≤ D.card + (skipped62 G v S s).card + deficit61 G s := by
    unfold deficit61
    clear * - bd
    omega
  have et1 : 10 ≤ E.card + (skipped62 G v S t).card + deficit61 G t := by
    unfold deficit61
    clear * - be
    omega
  have fr1 : 10 ≤ F.card + (skipped62 G v S r).card + deficit61 G r := by
    unfold deficit61
    clear * - bf
    omega
  have lower : 45 + 3*(missed61 G S P).card ≤ 2*(D.card + E.card + F.card) := by
    clear * - ds1 et1 fr1 sk tot cost
    omega
  have cap' : 3*(D.card + E.card + F.card) ≤ 60 + 3*(missed61 G S P).card := by
    clear * - cross de df ef db eb fb mx three cd ce cf
    linarith only [cross,de,df,ef,db,eb,fb,mx,three,cd,ce,cf]
  clear * - lower cap'
  omega

lemma fullPaid61 (G : SimpleGraph (Fin n)) (S P : Finset (Fin n))
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (d : (∑ x ∈ S \ P, deficit61 G x) = 0) (c : (missed61 G S P).card = 0) :
    (∀ s ∈ S \ P, (univ.filter (G.Adj s)).card = 12) ∧ (∀ a ∈ P, ∃ u, Private G S a u) := by
  constructor
  · intro s hs
    have m := single_le_sum (f := deficit61 G) (fun a _ => Nat.zero_le _) hs
    rw [d] at m
    unfold deficit61 at m
    have := deg s
    omega
  intro a ha
  by_contra fail
  have m : a ∈ missed61 G S P := mem_filter.mpr ⟨ha,fail⟩
  exact (card_pos.mpr ⟨a,m⟩).ne' c

set_option maxHeartbeats 800000 in
lemma twoGood61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P T : Finset (Fin n))
    (size : S.card = 12) (free : Free G S) (stable : Stable G S)
    (cap : ∀ R, Free G R → R.card ≤ S.card) (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (sub : P ⊆ S) (q : 9 ≤ P.card) (small : P.card ≤ 10)
    (inc : T ⊆ S \ P) (pure : ∀ s ∈ T, Pure G s) (good : ∀ s ∈ T, Good G S s)
    (bound : P.card + 2*((S \ P).card - T.card) + (missed61 G S P).card +
        (P.filter fun a => Weighted151.P65.Q G S a = ∅).card + excess61 G v S +
        2*(∑ x ∈ S \ P, deficit61 G x) ≤ 14)
    (hn : n = 61) (out : v ∉ S) (va : P ⊆ univ.filter (Active G v))
    (big : ∀ a ∈ P, 8 ≤ (univ.filter (Active G a)).card)
    (pu : ∀ s ∈ S \ P, Pure G s) (vs : ∀ s ∈ S \ P, G.Adj v s)
    (two : T.card = 2) : False := by
  have len := card_sdiff_of_subset sub
  have mx : (S \ P).card ≤ 3 := by omega
  have cost : (missed61 G S P).card + excess61 G v S + (∑ x ∈ S \ P, deficit61 G x) ≤ 5 :=
    by omega
  have build := chooseLists61 G v S P T size free stable cap mx cost inc pure good
  have ts : T ⊆ S := inc.trans sdiff_subset
  have apart := apart61 G v S P size free stable cap mx cost
  have join := joint61 S T (size := size) (sub := ts)
  have count (D) := listCount61 G S P D free stable sub
  have omit' (D : Finset (Fin n)) (a) (h : D ⊆ S \ T) (ha : a ∈ T) : a ∉ D :=
    fun ha' => (mem_sdiff.mp (h ha')).2 ha
  obtain ⟨s,t,st,eq⟩ := card_eq_two.mp two
  have hs : s ∈ T := by simp [eq]
  have ht : t ∈ T := by simp [eq]
  obtain ⟨u,um,lu,D,ds,bd,dsub,db,f⟩ := build s hs
  obtain ⟨w,wm,lw,E,et,be,esub,eb,g⟩ := build t ht
  have uw := (apart s u t w (inc hs) (pure s hs) um lu (inc ht) (pure t ht) wm st).2
  have ce := (count E).1
  have de := join D E dsub esub
  obtain ⟨cd,tight⟩ := count D
  have cross := crossTwo61 G v S P free stable cap deg s u t w (ts hs) (pure s hs) um
    (ts ht) (pure t ht) wm st uw D E ds et (omit' D t dsub ht) (omit' E s esub hs) f g
  have sk := skipTwo61 G v S s t (ts hs) (pure s hs) (ts ht) (pure t ht) st
  have df := defSum61 G (S \ P) s t (inc hs) (inc ht) st
  have total : 20 ≤ D.card + E.card + (skipped62 G v S s).card + (skipped62 G v S t).card +
      (∑ x ∈ S \ P, deficit61 G x) := by
    have sum : 20 ≤ D.card + E.card + (skipped62 G v S s).card + (skipped62 G v S t).card +
        (deficit61 G s + deficit61 G t) := by
      clear * - bd be
      unfold deficit61
      omega
    exact sum.trans (Nat.add_le_add_left df _)
  have lower : (S \ P).card + P.card = 12 ∧ 2 ≤ (S \ P).card := by omega
  have lim : D.card + E.card + P.card ≤ 26 + (missed61 G S P).card := by
    linarith only [cross,de,db,eb,cd,ce,two,lower.1]

  have tight' : D.card + E.card + P.card = 26 + (missed61 G S P).card ∧
      (P.filter fun a => Weighted151.P65.Q G S a = ∅).card = 0 ∧
      (∑ x ∈ S \ P, deficit61 G x) = 0 ∧
      (skipped62 G v S s).card + (skipped62 G v S t).card = excess61 G v S := by
    clear * - total lim sk bound two lower
    omega
  obtain ⟨a,k,d,spent⟩ := tight'
  have c := tight (by linarith only [cross,de,db,eb,cd,ce,two,lower.1,a]) k
  obtain ⟨full,priv⟩ := fullPaid61 G S P deg d c
  have paid := spent61 G v S P s t (inc hs) (inc ht) st (pure s hs) (pure t ht) spent
  have cap' : ∀ T, Free G T → T.card ≤ 12 := size ▸ cap
  apply countPure61 G v S P hn cap' deg size free out sub va big pu vs full priv paid
  by_cases ten : P.card = 10
  · exact Or.inl ⟨ten,by omega⟩
  refine Or.inr ⟨by omega,by omega,?_⟩
  have enough : 8 ≤ (P ∩ D).card ∨ 8 ≤ (P ∩ E).card := by
    clear * - q small ten db eb two lower a c
    omega
  rcases enough with many|many
  · exact eight61 G v S P free stable cap s (ts hs) (pure s hs) (good s hs) D ds many
  exact eight61 G v S P free stable cap t (ts ht) (pure t ht) (good t ht) E et many

end Weighted151.P65

open Finset Weighted151 Weighted151.P65
open scoped Classical

set_option maxHeartbeats 500000 in
theorem Order61.step3 : Order61.Goal3 := by
  intro n G v S P _V _N _A _p _free _w hn cap deg pos q small star
  have eq (T : Finset (Fin n)) (x : Fin n) :
      T.filter (_A x) = T.filter (Active G x) := by
    ext y
    simp only [mem_filter]
    rfl
  obtain ⟨size,free,out,sub,va,big,links⟩ := star
  simp only [_w,_p,_N,eq] at pos va big links ⊢
  by_contra! bad
  have stable := stableCap65 (G := G) cap size
  have limit (T) (h : Weighted151.Free G T) : T.card ≤ S.card := (cap T h).trans_eq size.symm
  have pure := nonpure61 G v S P hn cap deg pos size free out sub va q small big links bad
  have vs (a) (h : a ∈ S \ P) : G.Adj v a := by
    apply links a h
    exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun _ m => pure a h _ (mem_filter.mp m).2)
  let T := (S \ P).filter (Good G S)
  have inc : T ⊆ S \ P := filter_subset _ _
  have pu (s) (hs : s ∈ T) := pure s (inc hs)
  have good (s) (hs : s ∈ T) : Good G S s := (mem_filter.mp hs).2
  have b := (count61 G v S P size free stable sub bad).1
  have bound : P.card + 2*((S \ P).card - T.card) + (missed61 G S P).card +
      (P.filter fun a => Weighted151.P65.Q G S a = ∅).card + excess61 G v S +
      2*(∑ x ∈ S \ P, deficit61 G x) ≤ 14 := by
    unfold T
    clear * - b
    omega
  have len := card_sdiff_of_subset sub
  have cnt := card_le_card inc
  have cases : T.card = 3 ∨ T.card = 2 ∨ T.card = 1 ∨ T.card = 0 := by omega
  rcases cases with three|two|one|zero
  · exact threeGood61 G v S P T size free stable limit deg sub q small inc pu good bound three
  · exact twoGood61 G v S P T size free stable limit deg sub q small inc pu good bound
      hn out va big pure vs two
  · obtain ⟨s,only⟩ := card_eq_one.mp one
    have part := missing61 G v S P hn cap deg size free out sub va big pure vs q small bad s only
    exact solo61 G v S P hn deg q small size free stable limit out sub pure vs bad s only part
  have ten : P.card = 10 := by omega
  have spent : excess61 G v S = 0 := by omega
  obtain ⟨full,priv⟩ := fullPaid61 G S P deg (by omega) (by omega)
  apply countPure61 G v S P hn cap deg size free out sub va big pure vs full priv _
    (Or.inl ⟨ten,by omega⟩)
  intro x hx hx'
  have m := single_le_sum (f := fun x => weight G S x - 4) (fun _ _ => Nat.zero_le _) hx
  unfold excess61 at spent
  omega

/- The triangle count forces positive surplus at a degree-eight vertex
or equality throughout the nonisolated part of the obstruction. -/

namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

-- count_six and the star extension below reuse @ThatServerGuy's earlier proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H2.R1.H1.lean#L1292-L1531
private lemma count_six (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] :
    let N := fun v => univ.filter (J.Adj v)
    6 * (J.cliqueFinset 3).card ≤
      ∑ v, ∑ u ∈ N v, ((N v).filter (J.Adj u)).card := by
  intro N
  let T := J.cliqueFinset 3
  let incid := fun (v u : Fin n) (t : Finset (Fin n)) => v ∈ t ∧ u ∈ t
  have first (t) (ht : t ∈ T) :
      6 ≤ ∑ v : Fin n, ∑ u ∈ N v, if incid v u t then (1:ℕ) else 0 := by
    obtain ⟨cl,sz⟩ := J.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)
    have inside (v) (hv : v ∈ t) : 2 ≤ ∑ u ∈ N v, if incid v u t then (1:ℕ) else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      have eq := card_erase_of_mem hv
      have sub : t.erase v ⊆ (N v).filter fun u => incid v u t := by
        intro u hu
        obtain ⟨ne,h⟩ := mem_erase.mp hu
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cl hv h ne.symm⟩,hv,h⟩
      have := card_le_card sub
      omega
    have z := sum_le_sum inside
    rw [sum_const, smul_eq_mul, sz] at z
    exact z.trans (sum_le_sum_of_subset (subset_univ _))
  have last (v u : Fin n) (hu : u ∈ N v) :
      (∑ t ∈ T, if incid v u t then (1:ℕ) else 0) ≤ ((N v).filter (J.Adj u)).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    have vu : J.Adj v u := (mem_filter.mp hu).2
    let B := (N v).filter (J.Adj u)
    have sub : T.filter (incid v u) ⊆ B.image (fun w => ({v,u,w} : Finset (Fin n))) := by
      intro t ht
      obtain ⟨ht,hv,hu⟩ := mem_filter.mp ht
      obtain ⟨cl,sz⟩ := J.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)
      have more : ¬ t ⊆ ({v,u} : Finset (Fin n)) := by
        intro sub
        have := card_le_card sub
        rw [card_pair vu.ne, sz] at this
        omega
      obtain ⟨w,hw,no⟩ := not_subset.mp more
      simp only [mem_insert,mem_singleton,not_or] at no
      have h : w ∈ B := mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,cl hv hw (Ne.symm no.1)⟩,cl hu hw (Ne.symm no.2)⟩
      refine mem_image.mpr ⟨w,h,eq_of_subset_of_card_le ?_ ?_⟩
      · exact insert_subset_iff.mpr ⟨hv,insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hw⟩⟩
      rw [card_insert_of_notMem (by simp [vu.ne, Ne.symm no.1]),card_pair (Ne.symm no.2),sz]
    exact (card_le_card sub).trans card_image_le
  calc
    _ = ∑ _t ∈ T, (6:ℕ) := by simp [T,mul_comm]
    _ ≤ ∑ t ∈ T, ∑ v : Fin n, ∑ u ∈ N v, if incid v u t then (1:ℕ) else 0 := sum_le_sum first
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      rw [sum_comm]
      exact sum_le_sum (last v)

/-- Each edge of a link contributes at both ends. -/
lemma link_even61 (J : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    ∃ m : ℕ, (∑ x ∈ A, (A.filter (J.Adj x)).card) = 2*m := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x A hx ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m + (A.filter (J.Adj x)).card,?_⟩
    have count : (∑ y ∈ A, ((insert x A).filter (J.Adj y)).card) =
        (∑ y ∈ A, (A.filter (J.Adj y)).card) + (A.filter (J.Adj x)).card := by
      rw [card_filter (J.Adj x),← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [filter_insert,J.adj_comm y x]
      split
      · rw [card_insert_of_notMem (fun h => hx (mem_filter.mp h).1)]
      simp
    rw [sum_insert hx,filter_insert,if_neg (J.irrefl (v := x)),count,hm]
    omega

lemma euler61 (G J : SimpleGraph (Fin n)) :
  let V := Fin n
  let good := fun L : SimpleGraph V =>
    ∃ F : SimpleGraph V, F ≤ L ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set V) →
        ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
  let P := fun v => univ.filter (J.Adj v)
  let q := fun v => (P v).card
  let M := fun v => ∑ x ∈ P v, ((P v).filter (J.Adj x)).card
  let high := fun v => ((P v).filter fun x => 9 ≤ q x).card
  J ≤ G ∧ ¬ good J ∧ (∀ L, L < J → good L) ∧
  J.edgeFinset.card ≤ (J.cliqueFinset 3).card ∧
  (∀ v u, J.Adj v u → 2 ≤ ((P v).filter (J.Adj u)).card) ∧
  (∀ v, (P v).Nonempty → 8 ≤ q v ∧ 2*q v + 2 ≤ M v) →
  (∀ v, q v ≤ 8 ∨ (q v = 9 ∧ M v + high v ≤ 27)) →
    (∃ v, q v = 8 ∧ 24 < M v) ∨
    ((∀ v, 0 < q v → q v = 8 ∧ M v = 24) ∧ (∃ v, 0 < q v) ∧
      (J.cliqueFinset 3).card = J.edgeFinset.card) := by
  intro V good P q M high data none
  obtain ⟨_,bad,_,hall,_,low⟩ := data
  have pos : ∃ v, 0 < q v := by
    by_contra! nonpos
    apply bad
    refine ⟨⊥,bot_le,cliqueFree_bot (by decide),?_⟩
    intro t ht cl
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp ht.2
    have present : 0 < q x := card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,cl hx hy ne⟩⟩
    exact ((nonpos x).not_gt present).elim
  have qeq (v) : q v = J.degree v := by
    rw [← J.card_neighborFinset_eq_degree]
    unfold q
    apply congrArg Finset.card
    ext x
    simp [P]
  have enough : ∑ v, 3 * q v ≤ ∑ v, M v := by
    have z := count_six J
    rw [← mul_sum]
    simp_rw [qeq]
    rw [J.sum_degrees_eq_twice_card_edges]
    exact le_trans (by omega : _ ≤ 6 * (J.cliqueFinset 3).card) z
  by_cases hit : ∃ v, q v = 8 ∧ 24 < M v
  · exact Or.inl hit
  have upper (v) (_ : v ∈ univ) : M v ≤ 3*q v := by
    rcases none v with small | nine
    · by_cases hv : (P v).Nonempty
      · have exact8 := le_antisymm small (low v hv).1
        have le := le_of_not_gt (fun h => hit ⟨v,exact8,h⟩)
        omega
      simp [M,q,not_nonempty_iff_eq_empty.mp hv]
    omega
  have sq : (J.cliqueFinset 3).card = J.edgeFinset.card := by
    have le : 6 * (J.cliqueFinset 3).card ≤ ∑ v, 3 * q v :=
      (count_six J).trans (sum_le_sum upper)
    rw [← mul_sum] at le
    simp_rw [qeq] at le
    rw [J.sum_degrees_eq_twice_card_edges] at le
    omega
  refine Or.inr ⟨?_,pos,sq⟩
  intro v hv
  have equal : 3*q v ≤ M v := by
    by_contra! lt
    exact enough.not_gt (sum_lt_sum upper ⟨v,mem_univ _,lt⟩)
  have ub := upper v (mem_univ _)
  have lo := (low v (card_pos.mp hv)).1
  obtain ⟨m,hm⟩ := link_even61 J (P v)
  change M v = 2*m at hm
  have := none v
  omega

-- The star construction below is adapted from @ellisjr's extend_star.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/reductions/Erdos151.erdos_151.R3.lean#L245-L309
/-- The exterior signing on the link admits no independent set meeting all
maximal link cliques still unhit. -/
lemma linkBlock61 (G J : SimpleGraph (Fin n)) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    J ≤ G → ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      ∀ v u, J.Adj v u →
      let N := univ.filter (J.Adj v)
      ∃ R : SimpleGraph (Fin n), R ≤ J ∧ R.CliqueFree 3 ∧
        ∀ A ⊆ N, R.IsIndepSet (A : Set (Fin n)) →
          ∃ t : Finset (Fin n), t.Nonempty ∧
            Maximal (fun Q : Finset (Fin n) => Q ⊆ N ∧ J.IsClique (Q : Set (Fin n))) t ∧
            (∀ x ∈ t, x ∉ A) ∧ ∀ x ∈ t, ∀ y ∈ t, ¬ R.Adj x y := by
  intro Good sub bad minimal v u hvu N
  let L : SimpleGraph (Fin n) := {
    Adj := fun x y => J.Adj x y ∧ x ≠ v ∧ y ≠ v
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => J.irrefl h.1⟩
  }
  have lt : L < J :=
    ⟨fun _ _ h => h.1, fun h => (@h v u hvu).2.1 rfl⟩
  obtain ⟨R, rsub, tf, hit⟩ := minimal L lt
  refine ⟨R,rsub.trans lt.le,tf,?_⟩
  intro A hA indep
  by_contra none
  have link (t : Finset (Fin n)) (ne : t.Nonempty)
      (maxi : Maximal (fun Q : Finset (Fin n) => Q ⊆ N ∧ J.IsClique (Q : Set (Fin n))) t) :
      (∃ x ∈ t, x ∈ A) ∨ ∃ x ∈ t, ∃ y ∈ t, R.Adj x y := by
    by_contra! no
    exact none ⟨t,ne,maxi,no⟩
  have hN {x} (hx : x ∈ A) := (mem_filter.mp (hA hx)).2
  have hvA : v ∉ A := fun h => J.irrefl (hN h)
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => R.Adj x y ∨ (x = v ∧ y ∈ A) ∨ (y = v ∧ x ∈ A)
    symm := ⟨fun _ _ e => e.elim (fun h => Or.inl h.symm)
      (fun h => Or.inr h.symm)⟩
    loopless := ⟨by
      intro x h
      rcases h with h | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
      · exact R.irrefl h
      · exact hvA ha
      · exact hvA ha⟩
  }
  have old {x y} (hx : x ≠ v) (hy : y ≠ v) (exy : F.Adj x y) : R.Adj x y :=
    exy.resolve_right (fun h => h.elim (fun e => hx e.1) (fun e => hy e.1))
  have leaf {y} (e : F.Adj v y) : y ∈ A := by
    rcases e with e | ⟨_, ha⟩ | ⟨_, ha⟩
    · exact ((rsub e).2.1 rfl).elim
    · exact ha
    · exact (hvA ha).elim
  have no_at {x y} (hx : F.Adj v x) (hy : F.Adj v y) (e : F.Adj x y) : False :=
    indep (leaf hx) (leaf hy) e.ne (old hx.ne.symm hy.ne.symm e)
  apply bad
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x y e
    rcases e with e | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · exact (rsub e).1
    · exact hN ha
    · exact (hN ha).symm
  · intro t ht
    obtain ⟨x,y,z,exy,exz,eyz,_⟩ := is3Clique_iff.mp ht
    by_cases hx : x = v
    · subst x; exact no_at exy exz eyz
    by_cases hy : y = v
    · subst y; exact no_at exy.symm eyz exz
    by_cases hz : z = v
    · subst z; exact no_at exz.symm eyz.symm exy
    exact tf _ (is3Clique_triple_iff.mpr ⟨old hx hy exy, old hx hz exz, old hy hz eyz⟩)
  · intro t ht clique
    by_cases hv : v ∈ t
    · have hbig : J.IsBigMaximalClique t := by
        refine ⟨⟨clique, ?_⟩, ht.2⟩
        intro q hq htq
        exact ht.1.2 (fun _ hx _ hy hxy => sub (hq hx hy hxy)) htq
      obtain ⟨hne, hmax⟩ :=
        LocalFacts151.erase_in_link J univ t v hv hbig (subset_univ _)
      rcases link (t.erase v) hne hmax with ⟨x,hx,ha⟩ | ⟨x,hx,y,hy,e⟩
      · exact ⟨v,hv,x,mem_of_mem_erase hx,Or.inr (Or.inl ⟨rfl,ha⟩)⟩
      · exact ⟨x,mem_of_mem_erase hx,y,mem_of_mem_erase hy,Or.inl e⟩
    · have not_v {x} (hx : x ∈ t) : x ≠ v := fun h => hv (h ▸ hx)
      obtain ⟨x,hx,y,hy,e⟩ :=
        hit t ht (fun _ ha _ hb hab => ⟨clique ha hb hab, not_v ha, not_v hb⟩)
      exact ⟨x,hx,y,hy,Or.inl e⟩

end Assignment61

/- Every triangle in the equality case must be maximal. The incidence
argument adapts the strict Hall and signed extension arguments by @ThatServerGuy. -/
namespace Assignment61.Mark
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}

def On (e : Sym2 (Fin n)) (t : Finset (Fin n)) : Prop :=
  e ∈ t.sym2 ∧ ¬e.IsDiag

def Active (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : Prop :=
  ∃ t ∈ G.cliqueFinset 3, On e t

def Hits (X : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) : Prop :=
  ∃ e ∈ X, On e t

private noncomputable def incidence (X : Finset (Sym2 (Fin n))) (Y : Finset (Finset (Fin n))) :
    (X → ℚ) →ₗ[ℚ] (Y → ℚ) where
  toFun f t := ∑ e : X with On e.val t.val, f e
  map_add' f g := by
    funext t
    simp only [Pi.add_apply, sum_add_distrib]
  map_smul' r f := by
    funext t
    simp [Finset.mul_sum]

/-- The signs of any vector annihilated by incidence balance on every triangle. -/
private lemma signs {G : SimpleGraph (Fin n)} {X : Finset (Sym2 (Fin n))}
    {Q : Finset (Fin n)} (f : X → ℚ)
    (hf : incidence X (((G.cliqueFinset 3).filter (Hits X)).erase Q) f = 0)
    (t : Finset (Fin n)) (ht : t ∈ G.cliqueFinset 3) (hneq : t ≠ Q) :
    Hits ((univ.filter fun e : X => 0 < f e).image Subtype.val) t ↔
    Hits ((univ.filter fun e : X => f e < 0).image Subtype.val) t := by
  have hsum : ∀ e : X, On e.val t → (∑ i : X with On i.val t, f i) = 0 := by
    intro e he
    exact congrFun hf ⟨t, mem_erase.mpr ⟨hneq, mem_filter.mpr ⟨ht, e.val, e.property, he⟩⟩⟩
  constructor
  · rintro ⟨x, hx, hx'⟩
    by_contra hn
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    apply (hsum e hx').not_gt
    apply sum_pos' _ ⟨e, mem_filter.mpr ⟨mem_univ _,hx'⟩, (mem_filter.mp he).2⟩
    intro i hi
    exact not_lt.mp fun h => hn ⟨i.val, mem_image.mpr
      ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩, (mem_filter.mp hi).2⟩
  · rintro ⟨x, hx, hx'⟩
    by_contra hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    apply (hsum e hx').not_lt
    apply sum_neg' _ ⟨e, mem_filter.mpr ⟨mem_univ _,hx'⟩, (mem_filter.mp he).2⟩
    intro i hi
    exact not_lt.mp fun h => hp ⟨i.val, mem_image.mpr
      ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩, (mem_filter.mp hi).2⟩


variable {G : SimpleGraph (Fin n)} {P N : Finset (Sym2 (Fin n))}

private lemma on_pair {t : Finset (Fin n)} {x y : Fin n} :
    On s(x,y) t ↔ x ∈ t ∧ y ∈ t ∧ x ≠ y := by
  simp only [On, mk_mem_sym2_iff, Sym2.mk_isDiag_iff, and_assoc, ne_eq]

private lemma hit_pair {t : Finset (Fin n)} (h : Hits P t) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ s(x,y) ∈ P := by
  obtain ⟨e,he,hon⟩ := h
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hx,hy,hne⟩ := on_pair.mp hon
    exact ⟨x,hx,y,hy,hne,he⟩

private lemma active_adj {x y : Fin n} (h : Active G s(x,y)) : G.Adj x y := by
  obtain ⟨t,ht,hon⟩ := h
  obtain ⟨hx,hy,hne⟩ := on_pair.mp hon
  exact ((G.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)).1) hx hy hne

private lemma subtriangle {t : Finset (Fin n)} {x y : Fin n}
    (hc : G.IsClique (t : Set (Fin n))) (hc3 : 3 ≤ t.card)
    (hs : ({x,y} : Finset (Fin n)) ⊆ t) (hne : x ≠ y) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ On s(x,y) q := by
  obtain ⟨q,hp,hq,h3⟩ :=
    exists_subsuperset_card_eq hs (show ({x,y} : Finset (Fin n)).card ≤ 3 by
      rw [card_pair hne]; decide) hc3
  refine ⟨q, mem_cliqueFinset_iff.mpr (G.isNClique_iff.mpr ⟨?_,h3⟩), hq,
    on_pair.mpr ⟨hp (by simp),hp (by simp),hne⟩⟩
  exact fun _ hx _ hy hne' => hc (hq hx) (hq hy) hne'

private lemma untouched {t : Finset (Fin n)}
    (h : (G.deleteEdges N).IsClique (t : Set (Fin n))) : ¬ Hits N t := by
  intro hh
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := hit_pair hh
  exact (deleteEdges_adj.mp (h hx hy hne)).2 hxy

private lemma negative_triangle {t : Finset (Fin n)} (ht : G.IsBigMaximalClique t)
    (hn : ∀ e ∈ N, Active G e) (hit : Hits N t) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ Hits N q := by
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := hit_pair hit
  have hs : ({x,y} : Finset (Fin n)) ⊆ t :=
    insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
  have h3 : 3 ≤ t.card := by
    by_contra ho
    have eq := eq_of_subset_of_card_le hs (by rw [card_pair hne]; omega)
    obtain ⟨u,hu,hon⟩ := hn _ hxy
    obtain ⟨hx',hy',_⟩ := on_pair.mp hon
    obtain ⟨huc,h3⟩ := G.isNClique_iff.mp (mem_cliqueFinset_iff.mp hu)
    have hu' : t ⊆ u := eq ▸ insert_subset_iff.mpr ⟨hx', singleton_subset_iff.mpr hy'⟩
    have := card_le_card (ht.1.2 huc hu')
    omega
  obtain ⟨q,hq,hqt,hon⟩ := subtriangle ht.1.1 h3 hs hne
  exact ⟨q,hq,hqt,_,hxy,hon⟩

private lemma other_triangle {Q t : Finset (Fin n)} (hQ : ¬ G.IsBigMaximalClique Q)
    (ht : G.IsBigMaximalClique t)
    (hn : ∀ e ∈ N, Active G e) (hit : Hits N t) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ Hits N q ∧ q ≠ Q := by
  obtain ⟨q,hq,hqt,hh⟩ := negative_triangle ht hn hit
  by_cases eq : q = Q
  · subst q
    obtain ⟨z,zt,zq⟩ := not_subset.mp
      (show ¬t ⊆ Q from fun inc => hQ ((Subset.antisymm inc hqt : t = Q) ▸ ht))
    obtain ⟨x,hx,y,hy,hne,he⟩ := hit_pair hh
    have xz : x ≠ z := fun e => zq (e ▸ hx)
    have yz : y ≠ z := fun e => zq (e ▸ hy)
    refine ⟨{x,y,z},mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr
      ⟨ht.1.1 (hqt hx) (hqt hy) hne, ht.1.1 (hqt hx) zt xz,
        ht.1.1 (hqt hy) zt yz⟩), ?_, ⟨_,he,on_pair.mpr ⟨by simp,by simp,hne⟩⟩, ?_⟩
    · exact insert_subset (hqt hx) (insert_subset (hqt hy) (singleton_subset_iff.mpr zt))
    · intro h
      exact zq (h ▸ (show z ∈ ({x,y,z} : Finset _) by simp))
  · exact ⟨q,hq,hqt,hh,eq⟩


def Good (G L : SimpleGraph (Fin n)) : Prop :=
  ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
    ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
      ∃ x ∈ t, ∃ y ∈ t, F.Adj x y

variable {J : SimpleGraph (Fin n)}

private theorem impossible {Q : Finset (Fin n)} (hQ : ¬ J.IsBigMaximalClique Q)
    (sub : J ≤ G) (bad : ¬ Good G J) (minimal : ∀ L, L < J → Good G L) (hd : Disjoint P N)
    (hp : ∀ e ∈ P, Active J e) (hn : ∀ e ∈ N, Active J e)
    (hb : ∀ t ∈ J.cliqueFinset 3, t ≠ Q → (Hits P t ↔ Hits N t))
    (special : Hits P Q → Hits N Q) (ne : N.Nonempty ∨ P.Nonempty) : False := by
  have fwd : ∀ t ∈ J.cliqueFinset 3, Hits P t → Hits N t := by
    intro t ht
    by_cases e : t = Q
    · exact e.symm ▸ special
    · exact (hb t ht e).mp
  have nonempty : N.Nonempty := by
    rcases ne with h|⟨e,he⟩
    · exact h
    obtain ⟨q,hq,heq⟩ := hp _ he
    obtain ⟨a,ha,_⟩ := fwd q hq ⟨_,he,heq⟩
    exact ⟨a,ha⟩
  have lt : J.deleteEdges N < J := by
    refine lt_of_le_not_ge (deleteEdges_le _) ?_
    intro h
    obtain ⟨e,he⟩ := nonempty
    induction e using Sym2.inductionOn with
    | _ x y => exact (deleteEdges_adj.mp (h (active_adj (hn _ he)))).2 he
  obtain ⟨F,le,free,hit⟩ := minimal _ lt
  apply bad
  let R : SimpleGraph (Fin n) := {
    Adj x y := F.Adj x y ∨ s(x,y) ∈ P
    symm := by
      constructor
      intro x y h
      rw [Sym2.eq_swap]
      exact h.imp Adj.symm id
    loopless := by
      constructor
      intro x h
      exact h.elim (fun e => e.ne rfl) (fun e => (active_adj (hp _ e)).ne rfl)
  }
  have rl : R ≤ J.deleteEdges N := by
    intro x y h
    exact h.elim (fun a => le a) fun e =>
      deleteEdges_adj.mpr ⟨active_adj (hp _ e),disjoint_left.mp hd e⟩
  have rj : R ≤ J := rl.trans (deleteEdges_le _)
  refine ⟨R,rj,?_,?_⟩
  · intro t ht
    have jt : t ∈ J.cliqueFinset 3 := mem_cliqueFinset_iff.mpr (IsNClique.mono rj ht)
    have nt := untouched (N := N) (IsClique.mono rl (R.isNClique_iff.mp ht).1)
    refine free t (F.isNClique_iff.mpr ⟨?_,(R.isNClique_iff.mp ht).2⟩)
    intro x hx y hy ne
    exact ((R.isNClique_iff.mp ht).1 hx hy ne).resolve_right fun e =>
      nt (fwd t jt ⟨_,e,on_pair.mpr ⟨hx,hy,ne⟩⟩)
  intro t tg tj
  by_cases bad : ∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag
  · have big : J.IsBigMaximalClique t :=
      ⟨⟨tj,fun _ hc => tg.1.2 (IsClique.mono sub hc)⟩,tg.2⟩
    obtain ⟨q,hq,hqt,qn,ne⟩ := other_triangle hQ big hn bad
    obtain ⟨x,hx,y,hy,_,e⟩ := hit_pair ((hb _ hq ne).mpr qn)
    exact ⟨x,hqt hx,y,hqt hy,Or.inr e⟩
  have keep : (J.deleteEdges N).IsClique (t : Set (Fin n)) :=
    fun _ hx _ hy ne => deleteEdges_adj.mpr ⟨tj hx hy ne,
      fun e => bad ⟨_,e,on_pair.mpr ⟨hx,hy,ne⟩⟩⟩
  obtain ⟨x,hx,y,hy,e⟩ := hit t tg keep
  exact ⟨x,hx,y,hy,Or.inl e⟩

/-- One nonmaximal triangle may be discarded. -/
theorem erase_bound (G J : SimpleGraph (Fin n)) (sub : J ≤ G) (bad : ¬ Good G J) (minimal : ∀ L, L < J → Good G L) (X : Finset (Sym2 (Fin n)))
    (hx : ∀ e ∈ X, Active J e) (Q : Finset (Fin n)) (hQ : ¬ J.IsBigMaximalClique Q) :
    X.card ≤ (((J.cliqueFinset 3).filter (Hits X)).erase Q).card := by
  let Y := ((J.cliqueFinset 3).filter (Hits X)).erase Q
  suffices hinj : Function.Injective (incidence X Y) by
    simpa only [Module.finrank_pi, Fintype.card_coe] using
      LinearMap.finrank_le_finrank_of_injective hinj
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  let P := (univ.filter fun e : X => 0 < f e).image Subtype.val
  let N := (univ.filter fun e : X => f e < 0).image Subtype.val
  have hd : Disjoint P N := by
    refine disjoint_left.mpr fun x hp hn => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,hji⟩ := mem_image.mp hn
    have eq : j = i := Subtype.ext hji
    subst j
    exact (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le
  have ha (U : Finset X) : ∀ e ∈ U.image Subtype.val, Active J e := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact hx i.val i.property
  have hb : ∀ t ∈ J.cliqueFinset 3, t ≠ Q → (Hits P t ↔ Hits N t) := signs f hf
  have empty : ¬ (N.Nonempty ∨ P.Nonempty) := by
    intro non
    by_cases hn : Hits N Q
    · exact impossible hQ sub bad minimal hd (ha _) (ha _) hb (fun _ => hn) non
    · exact impossible hQ sub bad minimal hd.symm (ha _) (ha _) (fun t ht nt => (hb t ht nt).symm)
        (fun hit => (hn hit).elim) non.symm
  funext e
  apply le_antisymm
  · exact not_lt.mp fun he => empty (Or.inr
      ⟨e.val, mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩⟩)
  · exact not_lt.mp fun he => empty (Or.inl
      ⟨e.val, mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩⟩)

end Assignment61.Mark

namespace Assignment61
open Finset SimpleGraph Mark
open scoped Classical
variable {n : ℕ}

lemma active61 (J : SimpleGraph (Fin n))
    (many : ∀ v u, J.Adj v u → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj u)).card) :
    ∀ e ∈ J.edgeFinset, Active J e := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have xy : J.Adj x y := by simpa using he
    obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide) (many x y xy))
    obtain ⟨h,yz⟩ := mem_filter.mp hz
    have xz := (mem_filter.mp h).2
    exact ⟨{x,y,z},mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩),
      on_pair.mpr ⟨by simp,by simp,xy.ne⟩⟩

lemma noFour61 (G J : SimpleGraph (Fin n))
    (sub : J ≤ G) (bad : ¬ Good G J) (minimal : ∀ L, L < J → Good G L)
    (many : ∀ v u, J.Adj v u → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj u)).card)
    (eq : (J.cliqueFinset 3).card = J.edgeFinset.card) :
    ∀ v a b c, J.Adj v a → J.Adj v b → J.Adj v c →
      J.Adj a b → J.Adj a c → J.Adj b c → False := by
  intro v a b c va vb vc ab ac bc
  let Q : Finset (Fin n) := {a,b,c}
  have qt : Q ∈ J.cliqueFinset 3 :=
    mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
  have qn : ¬ J.IsBigMaximalClique Q := by
    intro h
    have vv : ∀ x ∈ Q, J.Adj v x := by
      intro x hx
      simp only [Q,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact va
      · exact vb
      · exact vc
    have ext : J.IsClique (↑(insert v Q) : Set (Fin n)) := by
      rw [coe_insert]
      exact h.1.1.insert fun x hx _ => vv x hx
    exact J.irrefl (vv v (h.1.2 ext (subset_insert v Q) (mem_insert_self _ _)))
  have lower := erase_bound G J sub bad minimal J.edgeFinset (active61 J many) Q qn
  have inc : (((J.cliqueFinset 3).filter (Hits J.edgeFinset)).erase Q) ⊆
      (J.cliqueFinset 3).erase Q := by
    intro t ht
    exact mem_erase.mpr ⟨(mem_erase.mp ht).1,(mem_filter.mp (mem_of_mem_erase ht)).1⟩
  exact (card_erase_lt_of_mem qt).not_ge (eq.le.trans (lower.trans (card_le_card inc)))

end Assignment61

/- A four-cycle in a cubic link extends to a perfect incidence matching.
A hypothetical Hall defect leaves at most one partially covered triangle
off the cycle. Two-edge connectivity then propagates membership at the
ends of a rim edge, giving two different partially covered triangles. -/

namespace Assignment61
open Finset SimpleGraph Mark
open scoped Classical

namespace Rim
variable {n : ℕ} {J : SimpleGraph (Fin n)} {X : Finset (Sym2 (Fin n))}
  {v a b c d : Fin n} {t : Finset (Fin n)}

private lemma three (cubic : ∀ x y, J.Adj x y →
    ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 3)
    (e : Sym2 (Fin n)) (he : e ∈ J.edgeFinset) :
    3 ≤ ((J.cliqueFinset 3).filter (On e)).card := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have xy : J.Adj x y := by simpa using he
    refine le_trans (cubic x y xy).ge ?_
    apply card_le_card_of_injOn (fun z => ({x,y,z} : Finset (Fin n)))
    · intro z hz
      obtain ⟨hx,yz⟩ := mem_filter.mp hz
      have xz := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr
        (is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩),on_pair.mpr ⟨by simp,by simp,xy.ne⟩⟩
    intro z hz w _ eq
    obtain ⟨hx,yz⟩ := mem_filter.mp hz
    have xz := (mem_filter.mp hx).2
    change ({x,y,z} : Finset (Fin n)) = {x,y,w} at eq
    have h : z ∈ ({x,y,w} : Finset (Fin n)) := eq ▸
      (show z ∈ ({x,y,z} : Finset (Fin n)) by simp)
    simpa [xz.ne.symm,yz.ne.symm] using h

private lemma edges (e : Sym2 (Fin n)) (h : On e {a,b,c}) :
    e = s(a,b) ∨ e = s(a,c) ∨ e = s(b,c) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hx,hy,ne⟩ := on_pair.mp h
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | exact .inl rfl | exact .inr (.inl rfl)
            | exact .inr (.inr rfl) | exact .inl Sym2.eq_swap
            | exact .inr (.inl Sym2.eq_swap) | exact .inr (.inr Sym2.eq_swap)

private def Gap (X : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) : Prop :=
  ∃ e ∉ X, On e t

private noncomputable def count (X : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) :=
  (X.filter fun e => On e t).card

private lemma degree (ht : t ∈ J.cliqueFinset 3) :
    count X t + (if Gap X t then 1 else 0) ≤ 3 := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp
    (J.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)).2
  let A : Finset (Sym2 (Fin n)) := {s(a,b),s(a,c),s(b,c)}
  have inc (e) (he : On e {a,b,c}) : e ∈ A := by
    simp only [A,mem_insert,mem_singleton]
    exact edges e he
  have sub : (X.filter fun e => On e {a,b,c}) ⊆ A :=
    fun e he => inc e (mem_filter.mp he).2
  unfold count
  split
  · next h =>
    obtain ⟨e,ex,he⟩ := h
    have less := card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨e,inc e he,fun h => ex (mem_filter.mp h).1⟩)
    exact Nat.lt_of_lt_of_le less card_le_three
  · exact (card_le_card sub).trans card_le_three

private lemma rim (a' : s(v,a) ∉ X) (b' : s(v,b) ∉ X) :
    count X {v,a,b} ≤ if s(a,b) ∈ X then 1 else 0 := by
  have inc : (X.filter fun e => On e {v,a,b}) ⊆
      ({s(a,b)} : Finset (Sym2 (Fin n))).filter (· ∈ X) := by
    intro e he
    obtain ⟨ex,h⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_singleton.mpr ?_,ex⟩
    exact ((edges e h).resolve_left (fun eq => a' (eq ▸ ex))).resolve_left
      (fun eq => b' (eq ▸ ex))
  exact (card_le_card inc).trans_eq (by rw [card_filter,sum_singleton])

private lemma insert_sum {α : Type} [DecidableEq α] (f : α → ℕ) (x : α) (s : Finset α) :
    ∑ t ∈ insert x s, f t ≤ f x + ∑ t ∈ s, f t := by
  by_cases h : x ∈ s
  · rw [insert_eq_of_mem h]
    omega
  rw [sum_insert h]

private lemma lost (va : s(v,a) ∉ X) (vb : s(v,b) ∉ X) (vc : s(v,c) ∉ X) (vd : s(v,d) ∉ X) :
    (∑ t ∈ ({ {v,a,b}, {v,b,c}, {v,c,d}, {v,d,a} } : Finset (Finset (Fin n))), count X t) ≤
    (if s(a,b) ∈ X then 1 else 0) + (if s(b,c) ∈ X then 1 else 0) +
    (if s(c,d) ∈ X then 1 else 0) + (if s(d,a) ∈ X then 1 else 0) := by
  refine le_trans (insert_sum _ _ _) ?_
  rw [add_assoc, add_assoc]
  apply Nat.add_le_add (rim va vb)
  refine le_trans (insert_sum _ _ _) ?_
  apply Nat.add_le_add (rim vb vc)
  refine le_trans (insert_sum _ _ _) ?_
  rw [sum_singleton]
  exact Nat.add_le_add (rim vc vd) (rim vd va)

private lemma gap_bound (cubic : ∀ x y, J.Adj x y →
    ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 3)
    (inc : X ⊆ J.edgeFinset) (R : Finset (Finset (Fin n))) :
    let Y := (J.cliqueFinset 3 \ R).filter (Hits X)
    3 * X.card + (Y.filter (Gap X)).card ≤ 3 * Y.card + ∑ t ∈ R, count X t := by
  intro Y
  let T := J.cliqueFinset 3
  have lb : 3 * X.card ≤ ∑ t ∈ T, count X t := calc
    _ = ∑ _ ∈ X, (3 : ℕ) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ e ∈ X, (T.filter (On e)).card := sum_le_sum fun e he => three cubic e (inc he)
    _ = _ := by simp only [count,card_filter]; rw [sum_comm]
  have cover : T ⊆ (T \ R) ∪ R := by
    intro t ht
    by_cases h : t ∈ R
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨ht,h⟩)
  have dis : Disjoint (T \ R) R := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have ub := lb.trans (sum_le_sum_of_subset cover)
  have eq : (∑ t ∈ Y, count X t) = ∑ t ∈ T \ R, count X t := by
    apply sum_subset (filter_subset _ _)
    intro t ht nt
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem fun e he =>
      nt (mem_filter.mpr ⟨ht,e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩)
  rw [sum_union dis,← eq] at ub
  have lim := sum_le_sum (s := Y) (fun t h => degree (X := X)
    (mem_sdiff.mp (mem_filter.mp h).1).1)
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,mul_comm] at lim
  have named : (∑ t ∈ Y, count X t) + (Y.filter (Gap X)).card ≤ 3 * Y.card := lim
  omega

private def Mixed (J : SimpleGraph (Fin n)) : Prop :=
  ∀ p v, J.Adj p v → ∀ f : Fin n → Prop,
    (∃ x, J.Adj p x ∧ x ≠ v ∧ f x) → (∃ y, J.Adj p y ∧ y ≠ v ∧ ¬ f y) →
    ∃ a b c d, J.Adj p a ∧ a ≠ v ∧ f a ∧ J.Adj p b ∧ b ≠ v ∧ ¬ f b ∧ J.Adj a b ∧
      J.Adj p c ∧ c ≠ v ∧ f c ∧ J.Adj p d ∧ d ≠ v ∧ ¬ f d ∧ J.Adj c d ∧ (a ≠ c ∨ b ≠ d)

private noncomputable def holes (J : SimpleGraph (Fin n)) (X : Finset (Sym2 (Fin n)))
    (R : Finset (Finset (Fin n))) :=
  ((J.cliqueFinset 3 \ R).filter (Hits X)).filter (Gap X)

private lemma hole {p x y : Fin n} {R : Finset (Finset (Fin n))}
    (px : J.Adj p x) (py : J.Adj p y) (xy : J.Adj x y)
    (yes : s(p,x) ∈ X) (no : s(p,y) ∉ X) (out : ({p,x,y} : Finset (Fin n)) ∉ R) :
    ({p,x,y} : Finset (Fin n)) ∈ holes J X R :=
  mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr
    ⟨mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨px,py,xy⟩),out⟩,
    _,yes,on_pair.mpr ⟨by simp,by simp,px.ne⟩⟩,
    _,no,on_pair.mpr ⟨by simp,by simp,py.ne⟩⟩

private lemma propagate {p : Fin n} {R : Finset (Finset (Fin n))}
    (mixed : Mixed J) (center : ∀ t ∈ R, v ∈ t)
    (few : (holes J X R).card ≤ 1) (pv : J.Adj p v)
    (hit : ∃ x, J.Adj p x ∧ x ≠ v ∧ s(p,x) ∈ X) :
    ∀ y, J.Adj p y → y ≠ v → s(p,y) ∈ X := by
  intro y py yv
  by_contra miss
  obtain ⟨a,b,c,d,pa,av,fa,pb,bv,fb,ab,pc,cv,fc,pd,dv,fd,cd,ne⟩ :=
    mixed p v pv (fun x => s(p,x) ∈ X) hit ⟨y,py,yv,miss⟩
  have h1 := hole pa pb ab fa fb (R := R) fun h =>
    (show v ∉ ({p,a,b} : Finset (Fin n)) by simp [pv.ne.symm,av.symm,bv.symm]) (center _ h)
  have h2 := hole pc pd cd fc fd (R := R) fun h =>
    (show v ∉ ({p,c,d} : Finset (Fin n)) by simp [pv.ne.symm,cv.symm,dv.symm]) (center _ h)
  have eq := card_le_one.mp few _ h1 _ h2
  have ac : a = c := by
    have ad : a ≠ d := fun e => fd (e ▸ fa)
    have mem : a ∈ ({p,c,d} : Finset (Fin n)) := eq ▸
      (show a ∈ ({p,a,b} : Finset (Fin n)) by simp)
    simpa [pa.ne.symm,ad] using mem
  have bd : b = d := by
    have bc : b ≠ c := fun e => fb (e.symm ▸ fc)
    have mem : b ∈ ({p,c,d} : Finset (Fin n)) := eq ▸
      (show b ∈ ({p,a,b} : Finset (Fin n)) by simp)
    simpa [pb.ne.symm,bc] using mem
  exact (ne.elim (· ac) (· bd))

private lemma third (nf : ∀ v a b c, J.Adj v a → J.Adj v b → J.Adj v c →
    J.Adj a b → J.Adj a c → J.Adj b c → False)
    (cubic : ∀ x y, J.Adj x y → ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 3)
    (va : J.Adj v a) (vb : J.Adj v b) (vc : J.Adj v c)
    (ab : J.Adj a b) (bc : J.Adj b c) :
    ∃ z, J.Adj a z ∧ J.Adj v z ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d := by
  let U := (univ.filter (J.Adj v)).filter (J.Adj a)
  have more : ¬ U ⊆ {b,d} := by
    intro h
    have := (card_le_card h).trans card_le_two
    have eq : U.card = 3 := cubic _ _ va
    omega
  obtain ⟨z,hz,no⟩ := not_subset.mp more
  obtain ⟨h,az⟩ := mem_filter.mp hz
  simp only [mem_insert,mem_singleton,not_or] at no
  exact ⟨z,az,(mem_filter.mp h).2,az.ne.symm,no.1,
    fun eq => nf v a b c va vb vc ab (eq ▸ az) bc,no.2⟩

end Rim
open Rim

lemma rimHall61 {n : ℕ} (J : SimpleGraph (Fin n))
    (nf : ∀ v a b c, J.Adj v a → J.Adj v b → J.Adj v c →
      J.Adj a b → J.Adj a c → J.Adj b c → False)
    (cubic : ∀ x y, J.Adj x y → ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 3)
    (mixed : ∀ p v, J.Adj p v → ∀ f : Fin n → Prop,
      (∃ x, J.Adj p x ∧ x ≠ v ∧ f x) → (∃ y, J.Adj p y ∧ y ≠ v ∧ ¬ f y) →
      ∃ a b c d, J.Adj p a ∧ a ≠ v ∧ f a ∧ J.Adj p b ∧ b ≠ v ∧ ¬ f b ∧ J.Adj a b ∧
        J.Adj p c ∧ c ≠ v ∧ f c ∧ J.Adj p d ∧ d ≠ v ∧ ¬ f d ∧ J.Adj c d ∧ (a ≠ c ∨ b ≠ d))
    (v a b c d : Fin n) (va : J.Adj v a) (vb : J.Adj v b) (vc : J.Adj v c)
    (vd : J.Adj v d) (ab : J.Adj a b) (bc : J.Adj b c) (cd : J.Adj c d)
    (da : J.Adj d a) (_ac : a ≠ c) (_bd : b ≠ d) :
    let W : Finset (Sym2 (Fin n)) := {s(v,a),s(v,b),s(v,c),s(v,d)}
    let R : Finset (Finset (Fin n)) := {{v,a,b},{v,b,c},{v,c,d},{v,d,a}}
    ∀ X ⊆ J.edgeFinset \ W, X.card ≤ ((J.cliqueFinset 3 \ R).filter (Hits X)).card := by
  intro W R X sub
  by_contra! defect
  have exc (e) (he : e ∈ W) : e ∉ X := fun h => (mem_sdiff.mp (sub h)).2 he
  have ma : s(v,a) ∉ X := exc _ (by simp [W])
  have mb : s(v,b) ∉ X := exc _ (by simp [W])
  have mc : s(v,c) ∉ X := exc _ (by simp [W])
  have md : s(v,d) ∉ X := exc _ (by simp [W])
  have gap := gap_bound cubic (sub.trans sdiff_subset) R
  have loss := lost ma mb mc md
  have cost : 3 + (holes J X R).card ≤
      (if s(a,b) ∈ X then 1 else 0) + (if s(b,c) ∈ X then 1 else 0) +
      (if s(c,d) ∈ X then 1 else 0) + (if s(d,a) ∈ X then 1 else 0) := by
    apply le_trans _ loss
    change 3 + (((J.cliqueFinset 3 \ R).filter (Hits X)).filter (Gap X)).card ≤
      ∑ t ∈ R, count X t
    dsimp only at gap
    omega
  have ub (x y : Fin n) : (if s(x,y) ∈ X then 1 else 0) ≤ 1 := by split <;> decide
  have u1 := ub a b
  have u2 := ub b c
  have u3 := ub c d
  have u4 := ub d a
  have few : (holes J X R).card ≤ 1 := by omega
  have hitA : ∃ x, J.Adj a x ∧ x ≠ v ∧ s(a,x) ∈ X := by
    by_cases ha : s(a,b) ∈ X
    · exact ⟨b,ab,vb.ne.symm,ha⟩
    have hd : s(d,a) ∈ X := by by_contra no; rw [if_neg ha,if_neg no] at cost; omega
    exact ⟨d,da.symm,vd.ne.symm,Sym2.eq_swap ▸ hd⟩
  have hitB : ∃ x, J.Adj b x ∧ x ≠ v ∧ s(b,x) ∈ X := by
    by_cases hb : s(b,c) ∈ X
    · exact ⟨c,bc,vc.ne.symm,hb⟩
    have ha : s(a,b) ∈ X := by by_contra no; rw [if_neg hb,if_neg no] at cost; omega
    exact ⟨a,ab.symm,va.ne.symm,Sym2.eq_swap ▸ ha⟩
  have center (t) (h : t ∈ R) : v ∈ t := by
    simp only [R,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp
  have avoid (z) (zv : z ≠ v) (za : z ≠ a) (zb : z ≠ b) (zc : z ≠ c)
      (zd : z ≠ d) (p) : ({p,z,v} : Finset (Fin n)) ∉ R := by
    intro h
    have hz : z ∈ ({p,z,v} : Finset (Fin n)) := by simp
    simp only [R,mem_insert,mem_singleton] at h
    rcases h with e|e|e|e <;> rw [e] at hz <;> simp [zv,za,zb,zc,zd] at hz
  obtain ⟨x,ax,vx,xa,xb,xc,xd⟩ := third (d := d) nf cubic va vb vc ab bc
  obtain ⟨y,by',vy,yb,yc,yd,ya⟩ := third (d := a) nf cubic vb vc vd bc cd
  have yesA := propagate mixed center few va.symm hitA x ax vx.ne.symm
  have yesB := propagate mixed center few vb.symm hitB y by' vy.ne.symm
  have h1 := hole ax va.symm vx.symm yesA
    (show s(a,v) ∉ X by rw [Sym2.eq_swap]; exact ma)
    (avoid x vx.ne.symm xa xb xc xd a)
  have h2 := hole by' vb.symm vy.symm yesB
    (show s(b,v) ∉ X by rw [Sym2.eq_swap]; exact mb)
    (avoid y vy.ne.symm ya yb yc yd b)
  have eq := card_le_one.mp few _ h1 _ h2
  have z : a ∈ ({a,x,v} : Finset (Fin n)) := by simp
  rw [eq] at z
  simp [ab.ne,ya.symm,va.ne.symm] at z

end Assignment61

/- An alternating partial signing of reserved triangles is incompatible
with a matching of the remaining rows to unused incident columns. -/
namespace Assignment61
open Finset SimpleGraph Mark
open scoped Classical
namespace Mark
variable {n : ℕ}

lemma noSigns61 (G J : SimpleGraph (Fin n))
    (sub : J ≤ G) (bad : ¬ Good G J) (minimal : ∀ L, L < J → Good G L)
    (many : ∀ v u, J.Adj v u → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj u)).card)
    (P N : Finset (Sym2 (Fin n))) (incP : P ⊆ J.edgeFinset) (incN : N ⊆ J.edgeFinset)
    (dis : Disjoint P N) (ne : N.Nonempty ∨ P.Nonempty)
    (bal : ∀ t ∈ J.cliqueFinset 3, Hits P t ↔ Hits N t) : False := by
  have no : ¬ J.IsBigMaximalClique ∅ := by
    intro h
    simpa using h.2
  apply impossible no sub bad minimal dis
    (fun e he => active61 J many _ (incP he)) (fun e he => active61 J many _ (incN he))
    (fun t ht _ => bal t ht) _ ne
  rintro ⟨e,_,he,_⟩
  simp at he

end Mark

private lemma enlargeHits61 {A : Finset (Sym2 (Fin n))} {t : Finset (Fin n)}
    (h : Hits A t) (e : Sym2 (Fin n)) : Hits (insert e A) t := by
  obtain ⟨x,hx,m⟩ := h
  exact ⟨x,mem_insert_of_mem hx,m⟩

private lemma grow61 (G J : SimpleGraph (Fin n))
    (sub : J ≤ G) (bad : ¬ Good G J) (minimal : ∀ L, L < J → Good G L)
    (many : ∀ v u, J.Adj v u → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj u)).card)
    (R : Finset (Finset (Fin n))) (f : Finset (Fin n) → Sym2 (Fin n))
    (inj : Set.InjOn f (↑(J.cliqueFinset 3 \ R)))
    (fit : ∀ t ∈ J.cliqueFinset 3 \ R, f t ∈ J.edgeFinset ∧ On (f t) t)
    (k : ℕ) (P N : Finset (Sym2 (Fin n))) (incP : P ⊆ J.edgeFinset)
    (incN : N ⊆ J.edgeFinset) (dis : Disjoint P N) (ne : N.Nonempty ∨ P.Nonempty)
    (bal : ∀ t ∈ R, Hits P t ∧ Hits N t)
    (used : ∀ t ∈ J.cliqueFinset 3 \ R, f t ∈ P ∪ N → Hits P t ∧ Hits N t)
    (bound : J.edgeFinset.card ≤ P.card + N.card + k) : False := by
  induction k using Nat.strong_induction_on generalizing P N with
  | h k ih =>
    have step (A B : Finset (Sym2 (Fin n))) (ha : A ⊆ J.edgeFinset)
        (hb : B ⊆ J.edgeFinset) (sep : Disjoint A B)
        (start : ∀ t ∈ R, Hits A t ∧ Hits B t)
        (done : ∀ t ∈ J.cliqueFinset 3 \ R, f t ∈ A ∪ B → Hits A t ∧ Hits B t)
        (bd : J.edgeFinset.card ≤ A.card + B.card + k) :
        ∀ t ∈ J.cliqueFinset 3, Hits A t → Hits B t := by
      intro t ht hit
      by_contra no
      have tr : t ∈ J.cliqueFinset 3 \ R :=
        mem_sdiff.mpr ⟨ht,fun h => no (start t h).2⟩
      have fresh : f t ∉ A ∪ B := fun h => no (done t tr h).2
      have avoidA : f t ∉ A := fun h => fresh (mem_union_left _ h)
      have avoidB : f t ∉ B := fun h => fresh (mem_union_right _ h)
      have lower := card_lt_card (show A ∪ B ⊂ J.edgeFinset from
        ⟨union_subset ha hb,fun h => fresh (h (fit t tr).1)⟩)
      rw [card_union_of_disjoint sep] at lower
      refine ih (k-1) (by omega) A (insert (f t) B) ha
        (insert_subset (fit t tr).1 hb) (Finset.disjoint_insert_right.mpr ⟨avoidA,sep⟩)
        (.inl (insert_nonempty _ _)) ?_ ?_ ?_
      · exact fun q hq => ⟨(start q hq).1,enlargeHits61 (start q hq).2 _⟩
      · intro q hq m
        by_cases e : f q = f t
        · have h : q = t := inj hq tr e
          subst q
          exact ⟨hit,f t,mem_insert_self _ _,(fit t tr).2⟩
        have old : f q ∈ A ∪ B := by
          rcases mem_union.mp m with a|b
          · exact mem_union_left _ a
          exact mem_union_right _ ((mem_insert.mp b).resolve_left e)
        exact ⟨(done q hq old).1,enlargeHits61 (done q hq old).2 _⟩
      rw [card_insert_of_notMem avoidB]
      omega
    apply noSigns61 G J sub bad minimal many P N incP incN dis ne
    intro t ht
    refine ⟨step P N incP incN dis bal used bound t ht,?_⟩
    apply step N P incN incP dis.symm (fun q hq => (bal q hq).symm) _ (by omega) t ht
    intro q hq m
    rw [union_comm] at m
    exact (used q hq m).symm

lemma noExtend61 (G J : SimpleGraph (Fin n))
    (sub : J ≤ G) (bad : ¬ Good G J) (minimal : ∀ L, L < J → Good G L)
    (many : ∀ v u, J.Adj v u → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj u)).card)
    (P N : Finset (Sym2 (Fin n))) (R : Finset (Finset (Fin n)))
    (incP : P ⊆ J.edgeFinset) (incN : N ⊆ J.edgeFinset)
    (dis : Disjoint P N) (ne : N.Nonempty)
    (bal : ∀ t ∈ R, Hits P t ∧ Hits N t)
    (f : Finset (Fin n) → Sym2 (Fin n))
    (inj : Set.InjOn f (↑(J.cliqueFinset 3 \ R)))
    (fit : ∀ t ∈ J.cliqueFinset 3 \ R, f t ∈ J.edgeFinset \ (P ∪ N) ∧ On (f t) t) :
    False := by
  apply grow61 G J sub bad minimal many R f inj
    (fun t ht => ⟨(mem_sdiff.mp (fit t ht).1).1,(fit t ht).2⟩)
    J.edgeFinset.card P N incP incN dis (.inl ne) bal
  · exact fun t ht m => ((mem_sdiff.mp (fit t ht).1).2 m).elim
  omega


/-- The given Hall estimate is for column sets. Invert its matching to
assign an unused column to every remaining row. -/
private lemma inverseHall61 (X : Finset (Sym2 (Fin n))) (Y : Finset (Finset (Fin n)))
    (d : Sym2 (Fin n)) (size : Y.card ≤ X.card)
    (hall : ∀ A ⊆ X, A.card ≤ (Y.filter (Hits A)).card) :
    ∃ f : Finset (Fin n) → Sym2 (Fin n), Set.InjOn f Y ∧
      ∀ t ∈ Y, f t ∈ X ∧ On (f t) t := by
  let T := fun e : X => Y.filter (On e.val)
  have h (A : Finset X) : A.card ≤ (A.biUnion T).card := by
    let B := A.image Subtype.val
    have inc : B ⊆ X := by
      intro e he
      obtain ⟨z,_,rfl⟩ := mem_image.mp he
      exact z.property
    have eq : B.card = A.card := card_image_of_injective A Subtype.val_injective
    rw [← eq]
    apply (hall B inc).trans
    apply card_le_card
    intro t ht
    obtain ⟨ty,e,em,oe⟩ := mem_filter.mp ht
    obtain ⟨z,za,rfl⟩ := mem_image.mp em
    exact mem_biUnion.mpr ⟨z,za,mem_filter.mpr ⟨ty,oe⟩⟩
  obtain ⟨g,inj,fit⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp h
  have image : univ.image g = Y := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨e,_,rfl⟩ := mem_image.mp ht
      exact (mem_filter.mp (fit e)).1
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    exact size
  have ex (t : Finset (Fin n)) (ht : t ∈ Y) : ∃ e : X, g e = t := by
    rw [← image] at ht
    obtain ⟨e,_,he⟩ := mem_image.mp ht
    exact ⟨e,he⟩
  let f := fun t => if ht : t ∈ Y then (ex t ht).choose.val else d
  have fv (t : Finset (Fin n)) (ht : t ∈ Y) : f t = (ex t ht).choose.val := dif_pos ht
  refine ⟨f,?_,?_⟩
  · intro t ht q hq eq
    rw [fv t ht,fv q hq] at eq
    exact (ex t ht).choose_spec.symm.trans
      ((congrArg g (Subtype.ext eq)).trans (ex q hq).choose_spec)
  intro t ht
  rw [fv t ht]
  refine ⟨(ex t ht).choose.property,?_⟩
  have mem := (mem_filter.mp (fit (ex t ht).choose)).2
  rw [(ex t ht).choose_spec] at mem
  exact mem


private lemma rimCard61 {v a b c d : Fin n}
    (va : v ≠ a) (vb : v ≠ b) (vc : v ≠ c) (_vd : v ≠ d)
    (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d) (da : d ≠ a) (ac : a ≠ c) (bd : b ≠ d) :
    ({{v,a,b},{v,b,c},{v,c,d},{v,d,a}} : Finset (Finset (Fin n))).card = 4 := by
  have first : ({v,a,b} : Finset (Fin n)) ∉ ({ {v,b,c},{v,c,d},{v,d,a} } :
      Finset (Finset (Fin n))) := by
    simp only [mem_insert,mem_singleton,not_or]
    refine ⟨?_,?_,?_⟩
    · intro eq
      have h := eq ▸ (show a ∈ ({v,a,b} : Finset _) by simp)
      simp [va.symm,ab,ac] at h
    · intro eq
      have h := eq ▸ (show a ∈ ({v,a,b} : Finset _) by simp)
      simp [va.symm,ac,da.symm] at h
    intro eq
    have h := eq ▸ (show b ∈ ({v,a,b} : Finset _) by simp)
    simp [vb.symm,bd,ab.symm] at h
  have second : ({v,b,c} : Finset (Fin n)) ∉ ({ {v,c,d},{v,d,a} } :
      Finset (Finset (Fin n))) := by
    simp only [mem_insert,mem_singleton,not_or]
    constructor
    · intro eq
      have h := eq ▸ (show b ∈ ({v,b,c} : Finset _) by simp)
      simp [vb.symm,bc,bd] at h
    intro eq
    have h := eq ▸ (show b ∈ ({v,b,c} : Finset _) by simp)
    simp [vb.symm,bd,ab.symm] at h
  have last : ({v,c,d} : Finset (Fin n)) ≠ {v,d,a} := by
    intro eq
    have h := eq ▸ (show c ∈ ({v,c,d} : Finset _) by simp)
    simp [vc.symm,cd,ac.symm] at h
  rw [card_insert_of_notMem first,card_insert_of_notMem second,card_pair last]

lemma noCycle61 (G J : SimpleGraph (Fin n))
    (sub : J ≤ G) (bad : ¬ Good G J) (minimal : ∀ L, L < J → Good G L)
    (many : ∀ v u, J.Adj v u → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj u)).card)
    (eq : (J.cliqueFinset 3).card = J.edgeFinset.card)
    (v a b c d : Fin n) (va : J.Adj v a) (vb : J.Adj v b) (vc : J.Adj v c) (vd : J.Adj v d)
    (ab : J.Adj a b) (bc : J.Adj b c) (cd : J.Adj c d) (da : J.Adj d a) (ac : a ≠ c) (bd : b ≠ d)
    (hall :
      let W : Finset (Sym2 (Fin n)) := {s(v,a),s(v,b),s(v,c),s(v,d)}
      let R : Finset (Finset (Fin n)) := {{v,a,b},{v,b,c},{v,c,d},{v,d,a}}
      ∀ X ⊆ J.edgeFinset \ W, X.card ≤ ((J.cliqueFinset 3 \ R).filter (Hits X)).card) :
    False := by
  let W : Finset (Sym2 (Fin n)) := {s(v,a),s(v,b),s(v,c),s(v,d)}
  let R : Finset (Finset (Fin n)) := {{v,a,b},{v,b,c},{v,c,d},{v,d,a}}
  let P : Finset (Sym2 (Fin n)) := {s(v,a),s(v,c)}
  let N : Finset (Sym2 (Fin n)) := {s(v,b),s(v,d)}
  have both : P ∪ N = W := by
    ext e
    simp only [P,N,W,mem_union,mem_insert,mem_singleton]
    tauto
  have rp : R ⊆ J.cliqueFinset 3 := by
    intro t ht
    simp only [R,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨va,vb,ab⟩)
    · exact mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨vb,vc,bc⟩)
    · exact mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨vc,vd,cd⟩)
    exact mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨vd,va,da⟩)
  have incP : P ⊆ J.edgeFinset := by simp [P,insert_subset_iff,va,vc]
  have incN : N ⊆ J.edgeFinset := by simp [N,insert_subset_iff,vb,vd]
  have incW : W ⊆ J.edgeFinset := both ▸ union_subset incP incN
  have size : (J.cliqueFinset 3 \ R).card ≤ (J.edgeFinset \ W).card := by
    have r4 : R.card = 4 := rimCard61 va.ne vb.ne vc.ne vd.ne ab.ne bc.ne cd.ne da.ne ac bd
    have w4 : W.card ≤ 4 := (card_insert_le _ _).trans (by
      have u := card_insert_le s(v,b) ({s(v,c),s(v,d)} : Finset (Sym2 (Fin n)))
      have h := card_insert_le s(v,c) ({s(v,d)} : Finset (Sym2 (Fin n)))
      rw [card_singleton] at h
      omega)
    rw [card_sdiff_of_subset rp,card_sdiff_of_subset incW,eq,r4]
    omega
  obtain ⟨f,inj,fit⟩ := inverseHall61 _ _ s(v,a) size hall
  rw [← both] at fit
  apply noExtend61 G J sub bad minimal many P N R incP incN _ (insert_nonempty _ _) _ f inj fit
  · simp [P,N,va.ne,vc.ne]
    exact ⟨⟨ab.ne.symm,bc.ne⟩,da.ne,cd.ne.symm⟩
  intro t ht
  simp only [R,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact ⟨⟨s(v,a),by simp [P],by simp [On,va.ne]⟩,⟨s(v,b),by simp [N],by simp [On,vb.ne]⟩⟩
  · exact ⟨⟨s(v,c),by simp [P],by simp [On,vc.ne]⟩,⟨s(v,b),by simp [N],by simp [On,vb.ne]⟩⟩
  · exact ⟨⟨s(v,c),by simp [P],by simp [On,vc.ne]⟩,⟨s(v,d),by simp [N],by simp [On,vd.ne]⟩⟩
  exact ⟨⟨s(v,a),by simp [P],by simp [On,va.ne]⟩,⟨s(v,d),by simp [N],by simp [On,vd.ne]⟩⟩

end Assignment61

/- The eight-vertex links in the equality case are cubic. -/
namespace Assignment61
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {J : SimpleGraph (Fin n)} {A : Finset (Fin n)}

private structure LinkShape61 (J : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Prop where
  size : A.card = 8
  sum : (∑ x ∈ A, (A.filter (J.Adj x)).card) = 24
  tri : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, J.Adj a b → J.Adj a c → J.Adj b c → False
  bad : ∀ x ∈ A, (A.filter (J.Adj x)).card ≤ 3 → ∀ f : Fin n → Bool,
    (∀ a ∈ A.erase x, ∀ b ∈ A.erase x, J.Adj a b → f a ≠ f b) → False

/-- Removing a low-degree vertex leaves an edge outside any closed neighbourhood.
Otherwise that neighbourhood's open part and its complement give a colouring. -/
private lemma leftover61 (H : LinkShape61 J A) (c x : Fin n) (hc : c ∈ A) (hx : x ∈ A)
    (small : (A.filter (J.Adj x)).card ≤ 3) :
    let C := (A \ A.filter (J.Adj c)).erase c
    ∃ a ∈ C.erase x, ∃ b ∈ C.erase x, J.Adj a b := by
  intro C
  by_contra none
  apply H.bad x hx small (fun a => decide (J.Adj c a))
  intro a ha b hb ab he
  have ma := mem_of_mem_erase ha
  have mb := mem_of_mem_erase hb
  by_cases ca : J.Adj c a
  · by_cases cb : J.Adj c b
    · exact H.tri c hc a ma b mb ca cb ab
    simp [ca,cb] at he
  by_cases cb : J.Adj c b
  · simp [ca,cb] at he
  have ac : a ≠ c := fun e => cb (e ▸ ab)
  have bc : b ≠ c := fun e => ca (e ▸ ab.symm)
  have m (y) (hy : y ∈ A.erase x) (yc : y ≠ c) (cy : ¬ J.Adj c y) : y ∈ C.erase x :=
    mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_erase.mpr ⟨yc,mem_sdiff.mpr
      ⟨mem_of_mem_erase hy,fun h => cy (mem_filter.mp h).2⟩⟩⟩
  exact none ⟨a,m a ha ac ca,b,m b hb bc cb,ab⟩

private lemma lowVertex61 (H : LinkShape61 J A) : ∃ x ∈ A, (A.filter (J.Adj x)).card ≤ 3 := by
  by_contra! huge
  have le := sum_le_sum (s := A) (f := fun _ => 4)
    (g := fun x => (A.filter (J.Adj x)).card) (fun x hx => huge x hx)
  rw [sum_const,smul_eq_mul,H.size,H.sum] at le
  omega

/-- The independent neighbourhoods of adjacent vertices cannot cover the link. -/
private lemma neighbourLow61 (H : LinkShape61 J A) (c a : Fin n) (hc : c ∈ A) (ha : a ∈ A)
    (large : 4 ≤ (A.filter (J.Adj c)).card) (ca : J.Adj c a) :
    (A.filter (J.Adj a)).card ≤ 3 := by
  by_contra! other
  have eq : A.filter (J.Adj a) = A \ A.filter (J.Adj c) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨ym,ay⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨ym,fun h => H.tri c hc a ha y ym ca (mem_filter.mp h).2 ay⟩
    rw [card_sdiff_of_subset (filter_subset _ _),H.size]
    omega
  obtain ⟨x,hx,sm⟩ := lowVertex61 H
  obtain ⟨b,hb,d,hd,e⟩ := leftover61 H c x hc hx sm
  have mb := mem_of_mem_erase (mem_of_mem_erase hb)
  have md := mem_of_mem_erase (mem_of_mem_erase hd)
  rw [← eq] at mb md
  exact H.tri a ha b (mem_filter.mp mb).1 d (mem_filter.mp md).1
    (mem_filter.mp mb).2 (mem_filter.mp md).2 e

/-- Outside the closed neighbourhood of a high-degree vertex there are
exactly three vertices. They form a path with a high-degree middle vertex. -/
private lemma path61 (H : LinkShape61 J A) (c : Fin n) (hc : c ∈ A)
    (large : 4 ≤ (A.filter (J.Adj c)).card) :
    (A.filter (J.Adj c)).card = 4 ∧
    ∃ z ∈ A, 4 ≤ (A.filter (J.Adj z)).card ∧ z ≠ c ∧ ¬ J.Adj c z ∧
      ∀ y ∈ A, y ≠ c → y ≠ z → J.Adj c y ∨ J.Adj z y := by
  let C := (A \ A.filter (J.Adj c)).erase c
  have inc : C ⊆ A := (erase_subset _ _).trans sdiff_subset
  have rem := leftover61 H c
  have pick : ∃ a ∈ C, ∃ b ∈ C, J.Adj a b ∧ (A.filter (J.Adj a)).card ≤ 3 := by
    obtain ⟨x,hx,sm⟩ := lowVertex61 H
    obtain ⟨a,ma,b,mb,e⟩ := rem x hc hx sm
    have ha : a ∈ C := mem_of_mem_erase ma
    have hb : b ∈ C := mem_of_mem_erase mb
    by_cases h : (A.filter (J.Adj a)).card ≤ 3
    · exact ⟨a,ha,b,hb,e,h⟩
    exact ⟨b,hb,a,ha,e.symm,neighbourLow61 H a b (inc ha) (inc hb) (by omega) e⟩
  obtain ⟨a,ha,z,hz,az,small⟩ := pick
  have cs : C.card = 7 - (A.filter (J.Adj c)).card := by
    have h : c ∈ A \ A.filter (J.Adj c) :=
      mem_sdiff.mpr ⟨hc,fun h => J.irrefl (mem_filter.mp h).2⟩
    unfold C
    rw [card_erase_of_mem h,card_sdiff_of_subset (filter_subset _ _),H.size]
    omega
  obtain ⟨u,mu,w,mw,uw⟩ := rem a hc (inc ha) small
  have pair : C.erase a = {u,w} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset mu (singleton_subset_iff.mpr mw))
    rw [card_erase_of_mem ha,card_pair uw.ne]
    omega
  have two := congrArg Finset.card pair
  rw [card_erase_of_mem ha,card_pair uw.ne] at two
  have all (b) (hb : b ∈ C) (ba : b ≠ a) : b = u ∨ b = w := by
    have : b ∈ C.erase a := mem_erase.mpr ⟨ba,hb⟩
    simpa [pair] using this
  have zv (y) (hy : y ∈ C) (yz : y ≠ z) : J.Adj z y := by
    by_cases ay : y = a
    · exact ay.symm ▸ az.symm
    rcases all z hz az.ne.symm with ez|ez <;> rcases all y hy ay with ey|ey
    · exact (yz (ey.trans ez.symm)).elim
    · rw [ez,ey]; exact uw
    · rw [ez,ey]; exact uw.symm
    exact (yz (ey.trans ez.symm)).elim
  have high : 4 ≤ (A.filter (J.Adj z)).card := by
    by_contra! low
    obtain ⟨b,hb,d,hd,bd⟩ := rem z hc (inc hz) (by omega)
    obtain ⟨bz,bc⟩ := mem_erase.mp hb
    obtain ⟨dz,dc⟩ := mem_erase.mp hd
    exact H.tri z (inc hz) b (inc bc) d (inc dc) (zv b bc bz) (zv d dc dz) bd
  obtain ⟨zc,rest⟩ := mem_erase.mp hz
  have cz : ¬ J.Adj c z := fun h => (mem_sdiff.mp rest).2 (mem_filter.mpr ⟨inc hz,h⟩)
  refine ⟨by omega,z,inc hz,high,zc,cz,?_⟩
  intro y hy yc yz
  by_cases cy : J.Adj c y
  · exact Or.inl cy
  exact Or.inr (zv y (mem_erase.mpr ⟨yc,mem_sdiff.mpr ⟨hy,
    fun h => cy (mem_filter.mp h).2⟩⟩) yz)

/-- The high vertices have two common neighbours. Their two units of
surplus pay for these common neighbours, leaving no other deficits. -/
private lemma shortBig61 (H : LinkShape61 J A) (x y : Fin n) (hx : x ∈ A) (hy : y ∈ A)
    (short : (A.filter (J.Adj x)).card ≤ 2) (xy : J.Adj x y) :
    4 ≤ (A.filter (J.Adj y)).card := by
  have someHigh : ∃ c ∈ A, 4 ≤ (A.filter (J.Adj c)).card := by
    by_contra! none
    have lt : (∑ a ∈ A, (A.filter (J.Adj a)).card) < ∑ _a ∈ A, 3 :=
      sum_lt_sum (fun a ha => by have := none a ha; omega) ⟨x,hx,by omega⟩
    rw [H.sum,sum_const,smul_eq_mul,H.size] at lt
    omega
  obtain ⟨c,hc,high⟩ := someHigh
  obtain ⟨dc,z,hz,big,zc,cz,cover⟩ := path61 H c hc high
  have dz := (path61 H z hz big).1
  let D : Finset (Fin n) := {c,z}
  let B := A.filter (J.Adj c)
  let F := A.filter (J.Adj z)
  have inc : D ⊆ A := insert_subset hc (singleton_subset_iff.mpr hz)
  have size : D.card = 2 := card_pair zc.symm
  have out (a) (ha : a ∈ A) (no : a ∉ D) : J.Adj c a ∨ J.Adj z a := by
    simp only [D,mem_insert,mem_singleton,not_or] at no
    exact cover a ha no.1 no.2
  have dis : B ∪ F ⊆ A \ D := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨ma,ca⟩ := mem_filter.mp h
      refine mem_sdiff.mpr ⟨ma,?_⟩
      simp only [D,mem_insert,mem_singleton,not_or]
      exact ⟨ca.ne.symm,fun e => cz (e ▸ ca)⟩
    obtain ⟨ma,za⟩ := mem_filter.mp h
    refine mem_sdiff.mpr ⟨ma,?_⟩
    simp only [D,mem_insert,mem_singleton,not_or]
    exact ⟨fun e => cz (e ▸ za.symm),za.ne.symm⟩
  have common : 2 ≤ (B ∩ F).card := by
    have le := card_le_card dis
    rw [card_sdiff_of_subset inc,H.size,size] at le
    have eq := card_union_add_card_inter B F
    change B.card = 4 at dc
    change F.card = 4 at dz
    omega
  have into (a) (ha : a ∈ B ∩ F) : A.filter (J.Adj a) ⊆ D := by
    intro b hb
    obtain ⟨ca,za⟩ := mem_inter.mp ha
    obtain ⟨mb,ab⟩ := mem_filter.mp hb
    by_contra miss
    rcases out b mb miss with cb|zb
    · exact H.tri c hc a (mem_filter.mp ca).1 b mb (mem_filter.mp ca).2 cb ab
    exact H.tri z hz a (mem_filter.mp za).1 b mb (mem_filter.mp za).2 zb ab
  have dist (a) (ha : a ∈ A) :
      (A.filter (J.Adj a)).card + (if a ∈ B ∩ F then 1 else 0) ≤
        3 + (if a ∈ D then 1 else 0) := by
    by_cases wa : a ∈ B ∩ F
    · have := card_le_card (into a wa)
      rw [if_pos wa]
      omega
    rw [if_neg wa]
    by_cases da : a ∈ D
    · rw [if_pos da]
      simp only [D,mem_insert,mem_singleton] at da
      rcases da with rfl|rfl <;> omega
    rcases out a ha da with ca|za
    · have := neighbourLow61 H c a hc ha high ca
      omega
    have := neighbourLow61 H z a hz ha big za
    omega
  have xw : x ∈ B ∩ F := by
    by_contra miss
    have score := sum_lt_sum dist ⟨x,hx,by rw [if_neg miss]; omega⟩
    have fw : A.filter (· ∈ B ∩ F) = B ∩ F := by
      ext a
      exact mem_filter.trans ⟨And.right,fun h => ⟨(mem_filter.mp (mem_inter.mp h).1).1,h⟩⟩
    have fd : A.filter (· ∈ D) = D := by
      ext a
      exact mem_filter.trans ⟨And.right,fun h => ⟨inc h,h⟩⟩
    rw [sum_add_distrib,sum_add_distrib,H.sum,sum_const,smul_eq_mul,H.size,
      ← card_filter,← card_filter,fw,fd,size] at score
    omega
  have yd := into x xw (mem_filter.mpr ⟨hy,xy⟩)
  simp only [D,mem_insert,mem_singleton] at yd
  rcases yd with rfl|rfl
  · exact high
  exact big

/-- At a degree-two slot, each of the two others in its triangle must
give a high slot in the opposite link. Those high slots are adjacent
in the third link, which is impossible. -/
lemma cubic61 (J : SimpleGraph (Fin n)) :
    let P := fun v => univ.filter (J.Adj v)
    (∀ v, 0 < (P v).card → (P v).card = 8 ∧
      (∑ x ∈ P v, ((P v).filter (J.Adj x)).card) = 24) →
    (∀ v x, J.Adj v x → 2 ≤ ((P v).filter (J.Adj x)).card) →
    (∀ v a b c, J.Adj v a → J.Adj v b → J.Adj v c →
      J.Adj a b → J.Adj a c → J.Adj b c → False) →
    (∀ v x, J.Adj v x → ((P v).filter (J.Adj x)).card ≤ 3 → ∀ f : Fin n → Bool,
      (∀ a ∈ (P v).erase x, ∀ b ∈ (P v).erase x, J.Adj a b → f a ≠ f b) → False) →
    ∀ v x, J.Adj v x → ((P v).filter (J.Adj x)).card = 3 := by
  intro P all8 two tri bad
  have mem (a b) : b ∈ P a ↔ J.Adj a b := by simp [P]
  have swap (a b) : (P a).filter (J.Adj b) = (P b).filter (J.Adj a) := by
    ext y
    simp only [mem_filter,mem,and_comm]
  have shape (v x) (vx : J.Adj v x) : LinkShape61 J (P v) := by
    obtain ⟨size,degree⟩ := all8 v (card_pos.mpr ⟨x,(mem v x).mpr vx⟩)
    refine ⟨size,degree,?_,?_⟩
    · exact fun a ha b hb c hc => tri v a b c
        ((mem v a).mp ha) ((mem v b).mp hb) ((mem v c).mp hc)
    exact fun a ha => bad v a ((mem v a).mp ha)
  have lower (v x) (vx : J.Adj v x) : 3 ≤ ((P v).filter (J.Adj x)).card := by
    by_contra! small
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((P v).filter (J.Adj x)).card from
      lt_of_lt_of_le (by decide) (two v x vx))
    obtain ⟨yv,xy⟩ := mem_filter.mp hy
    have vy := (mem v y).mp yv
    have left := shortBig61 (shape v x vx) x y ((mem v x).mpr vx) yv (by omega) xy
    have right := shortBig61 (shape x v vx.symm) v y ((mem x v).mpr vx.symm)
      ((mem x y).mpr xy) (by rw [swap x v]; omega) vy
    rw [swap v y] at left
    rw [swap x y] at right
    have low := neighbourLow61 (shape y v vy.symm) v x
      ((mem y v).mpr vy.symm) ((mem y x).mpr xy.symm) left vx
    omega
  intro v x vx
  have lo := lower v x vx
  by_contra ne
  have lt : (∑ _a ∈ P v, 3) < ∑ a ∈ P v, ((P v).filter (J.Adj a)).card :=
    sum_lt_sum (fun a ha => lower v a ((mem v a).mp ha)) ⟨x,(mem v x).mpr vx,by omega⟩
  have H := shape v x vx
  rw [sum_const,smul_eq_mul,H.size,H.sum] at lt
  omega

end Assignment61

/- The six two-step paths in a triangle-free cubic link have
only four possible endpoints. -/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

lemma fourCycle61 (J : SimpleGraph (Fin n)) (v : Fin n)
    (size : (univ.filter (J.Adj v)).card = 8)
    (tri : ∀ v a b c, J.Adj v a → J.Adj v b → J.Adj v c →
      J.Adj a b → J.Adj a c → J.Adj b c → False)
    (cubic : ∀ x y, J.Adj x y → ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 3) :
    ∃ a b c d, J.Adj v a ∧ J.Adj v b ∧ J.Adj v c ∧ J.Adj v d ∧
      J.Adj a b ∧ J.Adj b c ∧ J.Adj c d ∧ J.Adj d a ∧ a ≠ c ∧ b ≠ d := by
  let H := univ.filter (J.Adj v)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < H.card by rw [show H.card = 8 from size]; decide)
  have va := (mem_filter.mp ha).2
  let B := H.filter (J.Adj a)
  let R := fun b => (H.filter (J.Adj b)).erase a
  have three : B.card = 3 := cubic v a va
  have left : (H \ insert a B).card = 4 := by
    have inc : insert a B ⊆ H := insert_subset ha (filter_subset _ _)
    have miss : a ∉ B := fun h => J.irrefl (mem_filter.mp h).2
    rw [card_sdiff_of_subset inc,card_insert_of_notMem miss,three,show H.card = 8 from size]
  have two (b) (hb : b ∈ B) : (R b).card = 2 := by
    obtain ⟨bh,ab⟩ := mem_filter.mp hb
    unfold R H
    rw [card_erase_of_mem (mem_filter.mpr ⟨ha,ab.symm⟩),cubic v b (mem_filter.mp bh).2]
  have inc : B.biUnion R ⊆ H \ insert a B := by
    intro c hc
    obtain ⟨b,hb,cb⟩ := mem_biUnion.mp hc
    obtain ⟨bh,ab⟩ := mem_filter.mp hb
    obtain ⟨ca,cm⟩ := mem_erase.mp cb
    obtain ⟨ch,bc⟩ := mem_filter.mp cm
    refine mem_sdiff.mpr ⟨ch,fun h => ?_⟩
    have ac := (mem_filter.mp ((mem_insert.mp h).resolve_left ca)).2
    exact tri v a b c va (mem_filter.mp bh).2 (mem_filter.mp ch).2 ab ac bc
  by_contra none
  have dis : (B : Set (Fin n)).PairwiseDisjoint R := by
    intro b hb d hd bd
    refine disjoint_left.mpr fun c hc hc' => none ?_
    obtain ⟨bh,ab⟩ := mem_filter.mp hb
    obtain ⟨dh,ad⟩ := mem_filter.mp hd
    obtain ⟨ca,cm⟩ := mem_erase.mp hc
    obtain ⟨ch,bc⟩ := mem_filter.mp cm
    have dc := (mem_filter.mp (mem_of_mem_erase hc')).2
    exact ⟨a,b,c,d,va,(mem_filter.mp bh).2,(mem_filter.mp ch).2,(mem_filter.mp dh).2,
      ab,bc,dc.symm,ad.symm,ca.symm,bd⟩
  have bound := card_le_card inc
  rw [card_biUnion dis,sum_congr rfl two,sum_const,smul_eq_mul,three,left] at bound
  omega

end Assignment61

/- A bipartite link after deleting a vertex of degree at most three would
allow the star to be restored. Orient the bipartition against the minority. -/

namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

private lemma orientSmall61 {D : Finset (Fin n)} (tiny : D.card ≤ 1) (f : Fin n → Bool) :
    ∃ b, ∀ y ∈ D, f y = b := by
  by_cases ne : D.Nonempty
  · obtain ⟨x,hx⟩ := ne
    exact ⟨f x,fun y hy => congrArg f (card_le_one.mp tiny y hy x hx)⟩
  exact ⟨false,fun y hy => False.elim (ne ⟨y,hy⟩)⟩

private lemma alt61 (a b c : Bool) (h : a ≠ b) : (a = c ↔ ¬ b = c) ∧ (a ≠ c ↔ ¬ b ≠ c) := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma splitLink61 (J R : SimpleGraph (Fin n)) (sub : R ≤ J)
    (N : Finset (Fin n)) (x : Fin n) (low : (N.filter (J.Adj x)).card ≤ 3)
    (f : Fin n → Bool) (color : ∀ a ∈ N.erase x, ∀ b ∈ N.erase x, J.Adj a b → f a ≠ f b) :
    ∃ A ⊆ N, R.IsIndepSet (A : Set (Fin n)) ∧
      ∀ a ∈ N, ∀ b ∈ N, J.Adj a b → ¬ R.Adj a b → a ∈ A ∨ b ∈ A := by
  let D := N.filter (J.Adj x)
  have pick : ∃ h : Fin n → Prop,
      (∀ a ∈ N, a ≠ x → ∀ b ∈ N, b ≠ x → J.Adj a b → (h a ↔ ¬ h b)) ∧
      (∀ a ∈ D, R.Adj x a → h x → ¬ h a) ∧
      (∀ a ∈ D, ¬ R.Adj x a → h x ∨ h a) := by
    by_cases few : (D.filter (R.Adj x)).card ≤ 1
    · obtain ⟨c,hc⟩ := orientSmall61 few f
      refine ⟨fun a => a = x ∨ f a ≠ c,?_,?_,fun _ _ _ => Or.inl (Or.inl rfl)⟩
      · intro a ha ax b hb bx ab
        have h := color a (mem_erase.mpr ⟨ax,ha⟩) b (mem_erase.mpr ⟨bx,hb⟩) ab
        simpa only [ax,bx,false_or] using (alt61 (f a) (f b) c h).2
      intro a ha e _
      exact fun h => (h.resolve_left (mem_filter.mp ha).2.ne.symm) (hc a (mem_filter.mpr ⟨ha,e⟩))
    have part := card_filter_add_card_filter_not (s := D) (R.Adj x)
    change D.card ≤ 3 at low
    have few' : (D.filter fun y => ¬ R.Adj x y).card ≤ 1 := by omega
    obtain ⟨c,hc⟩ := orientSmall61 few' f
    refine ⟨fun a => a ≠ x ∧ f a = c,?_,fun _ _ _ hx => (hx.1 rfl).elim,?_⟩
    · intro a ha ax b hb bx ab
      have h := color a (mem_erase.mpr ⟨ax,ha⟩) b (mem_erase.mpr ⟨bx,hb⟩) ab
      simpa only [ne_eq,ax,bx,not_false_eq_true,true_and] using (alt61 (f a) (f b) c h).1
    intro a ha e
    exact Or.inr ⟨(mem_filter.mp ha).2.ne.symm,hc a (mem_filter.mpr ⟨ha,e⟩)⟩
  obtain ⟨h,diff,hit,miss⟩ := pick
  refine ⟨N.filter h,filter_subset _ _,?_,?_⟩
  · intro a ha b hb _ e
    obtain ⟨am,ah⟩ := mem_filter.mp ha
    obtain ⟨bm,bh⟩ := mem_filter.mp hb
    by_cases ax : a = x
    · subst a
      exact hit b (mem_filter.mpr ⟨bm,sub e⟩) e ah bh
    by_cases bx : b = x
    · subst b
      exact hit a (mem_filter.mpr ⟨am,(sub e).symm⟩) e.symm bh ah
    exact (diff a am ax b bm bx (sub e)).mp ah bh
  intro a am b bm e no
  simp only [mem_filter,am,bm,true_and]
  by_cases ax : a = x
  · subst a
    exact miss b (mem_filter.mpr ⟨bm,e⟩) no
  by_cases bx : b = x
  · subst b
    exact (miss a (mem_filter.mpr ⟨am,e.symm⟩) (fun p => no p.symm)).symm
  exact or_iff_not_imp_left.mpr fun na => by_contra fun nb => na ((diff a am ax b bm bx e).mpr nb)


lemma noSplit61 (G J : SimpleGraph (Fin n)) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    let P := fun v => univ.filter (J.Adj v)
    J ≤ G → ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      (∀ v a, J.Adj v a → 2 ≤ ((P v).filter (J.Adj a)).card) →
      ∀ v x, J.Adj v x → ((P v).filter (J.Adj x)).card ≤ 3 →
      ∀ f : Fin n → Bool, (∀ a ∈ (P v).erase x,
        ∀ b ∈ (P v).erase x, J.Adj a b → f a ≠ f b) → False := by
  intro Good P sub bad minimal low v x vx tiny f color
  obtain ⟨R,le,_,block⟩ := linkBlock61 G J sub bad minimal v x vx
  obtain ⟨A,inc,ind,hit⟩ := splitLink61 J R le (P v) x tiny f color
  obtain ⟨t,⟨a,ha⟩,maxi,dis,no⟩ := block A inc ind
  have one (b : Fin n) (hb : b ∈ t) : a = b := by
    by_contra ne
    have e := maxi.1.2 ha hb ne
    exact dis b hb ((hit a (maxi.1.1 ha) b (maxi.1.1 hb) e (no a ha b hb)).resolve_left (dis a ha))
  have pos := low v a (mem_filter.mp (maxi.1.1 ha)).2
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) pos)
  obtain ⟨m,az⟩ := mem_filter.mp hz
  have cl : J.IsClique ((insert z t : Finset (Fin n)) : Set (Fin n)) := by
    rw [coe_insert]
    exact maxi.1.2.insert fun b hb _ => (one b hb) ▸ az.symm
  have zt : z ∈ t := maxi.2 ⟨insert_subset m maxi.1.1,cl⟩
    (subset_insert _ _) (mem_insert_self _ _)
  exact az.ne (one z zt)

end Assignment61

/- In a triangle-free cubic graph on eight vertices after deleting one vertex,
every nontrivial cut has at least two edges. -/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

private lemma smallSide61 (J : SimpleGraph (Fin n)) (L : Finset (Fin n)) (p v a b : Fin n)
    (tri : ∀ v a b c, J.Adj v a → J.Adj v b → J.Adj v c → J.Adj a b → J.Adj a c → J.Adj b c → False)
    (cubic : ∀ x y, J.Adj x y → ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 3)
    (sub : L ⊆ (univ.filter (J.Adj p)).erase v) (ne : L.Nonempty)
    (cut : ∀ x ∈ L, ∀ y, J.Adj p y → y ≠ v → y ∉ L → J.Adj x y → x = a ∧ y = b) :
    4 ≤ L.card := by
  have pal {x} (h : x ∈ L) := (mem_filter.mp (mem_of_mem_erase (sub h))).2
  let D := fun x => (univ.filter (J.Adj p)).filter (J.Adj x)
  have step (x) (hx : x ∈ L) (y) (hy : y ∈ D x) (yv : y ≠ v) (yl : y ∉ L) :
      x = a ∧ y = b := by
    obtain ⟨py,xy⟩ := mem_filter.mp hy
    exact cut x hx y (mem_filter.mp py).2 yv yl xy
  have seed : ∃ x ∈ L, x ≠ a := by
    obtain ⟨x,hx⟩ := ne
    by_cases xa : x = a
    · have side : D x ⊆ insert v (insert b (L.erase x)) := by
        intro y hy
        by_cases yv : y = v
        · exact mem_insert.mpr (Or.inl yv)
        by_cases yl : y ∈ L
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm,yl⟩))
        exact mem_insert_of_mem (mem_insert.mpr (Or.inl (step x hx y hy yv yl).2))
      have eq : (D x).card = 3 := cubic p x (pal hx)
      have bd := card_le_card side
      have := card_insert_le v (insert b (L.erase x))
      have := card_insert_le b (L.erase x)
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (L.erase x).card by omega)
      exact ⟨y,mem_of_mem_erase hy,xa ▸ (mem_erase.mp hy).1⟩
    exact ⟨x,hx,xa⟩
  have degree (x) (hx : x ∈ L) (xa : x ≠ a) : 2 ≤ (L.filter (J.Adj x)).card := by
    have follow : D x ⊆ insert v (L.filter (J.Adj x)) := by
      intro y hy
      by_cases yv : y = v
      · exact mem_insert.mpr (Or.inl yv)
      exact mem_insert_of_mem (mem_filter.mpr ⟨by_contradiction fun yl => xa (step x hx y hy yv yl).1,
        (mem_filter.mp hy).2⟩)
    have eq : (D x).card = 3 := cubic p x (pal hx)
    have := (card_le_card follow).trans (card_insert_le _ _)
    omega
  obtain ⟨x,hx,xa⟩ := seed
  have lower := degree x hx xa
  have other : ∃ y ∈ L.filter (J.Adj x), y ≠ a := by
    by_contra! only
    have one : (L.filter (J.Adj x)).card ≤ 1 :=
      card_le_one.mpr fun s hs t ht => (only s hs).trans (only t ht).symm
    omega
  obtain ⟨y,hy,ya⟩ := other
  obtain ⟨yl,xy⟩ := mem_filter.mp hy
  have lower' := degree y yl ya
  have dis : Disjoint (L.filter (J.Adj x)) (L.filter (J.Adj y)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact tri p x y z (pal hx) (pal yl) (pal (mem_filter.mp hz).1)
      xy (mem_filter.mp hz).2 (mem_filter.mp hz').2
  have bd := card_le_card (union_subset (filter_subset (J.Adj x) L) (filter_subset (J.Adj y) L))
  rw [card_union_of_disjoint dis] at bd
  omega

lemma mixed61 (J : SimpleGraph (Fin n))
    (eight : ∀ v u, J.Adj v u → (univ.filter (J.Adj v)).card = 8)
    (tri : ∀ v a b c, J.Adj v a → J.Adj v b → J.Adj v c → J.Adj a b → J.Adj a c → J.Adj b c → False)
    (cubic : ∀ x y, J.Adj x y → ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 3) :
    ∀ p v, J.Adj p v → ∀ f : Fin n → Prop, (∃ x, J.Adj p x ∧ x ≠ v ∧ f x) →
      (∃ y, J.Adj p y ∧ y ≠ v ∧ ¬ f y) →
      ∃ a b c d, J.Adj p a ∧ a ≠ v ∧ f a ∧ J.Adj p b ∧ b ≠ v ∧ ¬ f b ∧ J.Adj a b ∧
        J.Adj p c ∧ c ≠ v ∧ f c ∧ J.Adj p d ∧ d ≠ v ∧ ¬ f d ∧ J.Adj c d ∧ (a ≠ c ∨ b ≠ d) := by
  rintro p v pv f ⟨x,px,xv,fx⟩ ⟨y,py,yv,fy⟩
  let N := (univ.filter (J.Adj p)).erase v
  have sz : N.card = 7 := by
    unfold N
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,pv⟩),eight p v pv]
  let L := N.filter f
  let R := N.filter (fun t => ¬ f t)
  have part : L.card + R.card = N.card := card_filter_add_card_filter_not (s := N) f
  have m {t} (h : J.Adj p t) (e : t ≠ v) : t ∈ N :=
    mem_erase.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have lm : L.Nonempty := ⟨x,mem_filter.mpr ⟨m px xv,fx⟩⟩
  have rm : R.Nonempty := ⟨y,mem_filter.mpr ⟨m py yv,fy⟩⟩
  have cross (a b : Fin n) : ∃ c ∈ L, ∃ d ∈ R, J.Adj c d ∧ (a ≠ c ∨ b ≠ d) := by
    by_contra! none
    have l := smallSide61 J L p v a b tri cubic (filter_subset _ _) lm (by
      intro c hc d pd dv dl cd
      have dr : d ∈ R := mem_filter.mpr ⟨m pd dv,fun h => dl (mem_filter.mpr ⟨m pd dv,h⟩)⟩
      have both := none c hc d dr cd
      exact ⟨both.1.symm,both.2.symm⟩)
    have r := smallSide61 J R p v b a tri cubic (filter_subset _ _) rm (by
      intro d hd c pc cv cr dc
      have cl : c ∈ L := mem_filter.mpr ⟨m pc cv,by_contradiction fun h => cr (mem_filter.mpr ⟨m pc cv,h⟩)⟩
      have both := none c cl d hd dc.symm
      exact ⟨both.2.symm,both.1.symm⟩)
    omega
  obtain ⟨a,al,b,br,ab,_⟩ := cross v v
  obtain ⟨c,cl,d,dr,cd,ne⟩ := cross a b
  have h {x} (hx : x ∈ N) := (mem_filter.mp (mem_of_mem_erase hx)).2
  obtain ⟨am,fa⟩ := mem_filter.mp al
  obtain ⟨bm,fb⟩ := mem_filter.mp br
  obtain ⟨cm,fc⟩ := mem_filter.mp cl
  obtain ⟨dm,fd⟩ := mem_filter.mp dr
  exact ⟨a,b,c,d,h am,(mem_erase.mp am).1,fa,h bm,(mem_erase.mp bm).1,fb,ab,
    h cm,(mem_erase.mp cm).1,fc,h dm,(mem_erase.mp dm).1,fd,cd,ne⟩

end Assignment61

/- No equality case remains. -/
namespace Assignment61
open SimpleGraph Finset
open scoped Classical

lemma regular61 {n : ℕ} (G J : SimpleGraph (Fin n))
    (sub : J ≤ G) (bad : ¬ Mark.Good G J) (minimal : ∀ L, L < J → Mark.Good G L)
    (many : ∀ v u, J.Adj v u → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj u)).card)
    (eq : (J.cliqueFinset 3).card = J.edgeFinset.card)
    (all8 : ∀ v, 0 < (univ.filter (J.Adj v)).card → (univ.filter (J.Adj v)).card = 8 ∧
      (∑ x ∈ univ.filter (J.Adj v), ((univ.filter (J.Adj v)).filter (J.Adj x)).card) = 24)
    (pos : ∃ v, 0 < (univ.filter (J.Adj v)).card) : False := by
  have tri := noFour61 G J sub bad minimal many eq
  have no := noSplit61 G J sub bad minimal many
  have cubic := cubic61 J all8 many tri no
  have eight (v u) (h : J.Adj v u) :=
    (all8 v (card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩⟩)).1
  have mixed := mixed61 J eight tri cubic
  obtain ⟨v,hv⟩ := pos
  obtain ⟨a,b,c,d,va,vb,vc,vd,ab,bc,cd,da,ac,bd⟩ := fourCycle61 J v (all8 v hv).1 tri cubic
  have hall := rimHall61 J tri cubic mixed v a b c d va vb vc vd ab bc cd da ac bd
  exact noCycle61 G J sub bad minimal many eq v a b c d va vb vc vd ab bc cd da ac bd hall

end Assignment61

/- A link on eight vertices with more than twelve edges contains
a triangle. Adapt the degree-four path analysis to strict surplus. -/
namespace Assignment61
namespace Rich
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {J : SimpleGraph (Fin n)} {A : Finset (Fin n)}

private structure LinkShape61 (J : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Prop where
  size : A.card = 8
  low : ∃ x ∈ A, (A.filter (J.Adj x)).card ≤ 3
  tri : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, J.Adj a b → J.Adj a c → J.Adj b c → False
  bad : ∀ x ∈ A, (A.filter (J.Adj x)).card ≤ 3 → ∀ f : Fin n → Bool,
    (∀ a ∈ A.erase x, ∀ b ∈ A.erase x, J.Adj a b → f a ≠ f b) → False

/-- Removing a low-degree vertex leaves an edge outside any closed neighbourhood.
Otherwise that neighbourhood's open part and its complement give a colouring. -/
private lemma leftover61 (H : LinkShape61 J A) (c x : Fin n) (hc : c ∈ A) (hx : x ∈ A)
    (small : (A.filter (J.Adj x)).card ≤ 3) :
    let C := (A \ A.filter (J.Adj c)).erase c
    ∃ a ∈ C.erase x, ∃ b ∈ C.erase x, J.Adj a b := by
  intro C
  by_contra none
  apply H.bad x hx small (fun a => decide (J.Adj c a))
  intro a ha b hb ab he
  have ma := mem_of_mem_erase ha
  have mb := mem_of_mem_erase hb
  by_cases ca : J.Adj c a
  · by_cases cb : J.Adj c b
    · exact H.tri c hc a ma b mb ca cb ab
    simp [ca,cb] at he
  by_cases cb : J.Adj c b
  · simp [ca,cb] at he
  have ac : a ≠ c := fun e => cb (e ▸ ab)
  have bc : b ≠ c := fun e => ca (e ▸ ab.symm)
  have m (y) (hy : y ∈ A.erase x) (yc : y ≠ c) (cy : ¬ J.Adj c y) : y ∈ C.erase x :=
    mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_erase.mpr ⟨yc,mem_sdiff.mpr
      ⟨mem_of_mem_erase hy,fun h => cy (mem_filter.mp h).2⟩⟩⟩
  exact none ⟨a,m a ha ac ca,b,m b hb bc cb,ab⟩

/-- The independent neighbourhoods of adjacent vertices cannot cover the link. -/
private lemma neighbourLow61 (H : LinkShape61 J A) (c a : Fin n) (hc : c ∈ A) (ha : a ∈ A)
    (large : 4 ≤ (A.filter (J.Adj c)).card) (ca : J.Adj c a) :
    (A.filter (J.Adj a)).card ≤ 3 := by
  by_contra! other
  have eq : A.filter (J.Adj a) = A \ A.filter (J.Adj c) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨ym,ay⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨ym,fun h => H.tri c hc a ha y ym ca (mem_filter.mp h).2 ay⟩
    rw [card_sdiff_of_subset (filter_subset _ _),H.size]
    omega
  obtain ⟨x,hx,sm⟩ := H.low
  obtain ⟨b,hb,d,hd,e⟩ := leftover61 H c x hc hx sm
  have mb := mem_of_mem_erase (mem_of_mem_erase hb)
  have md := mem_of_mem_erase (mem_of_mem_erase hd)
  rw [← eq] at mb md
  exact H.tri a ha b (mem_filter.mp mb).1 d (mem_filter.mp md).1
    (mem_filter.mp mb).2 (mem_filter.mp md).2 e

/-- Outside the closed neighbourhood of a high-degree vertex there are
exactly three vertices. They form a path with a high-degree middle vertex. -/
private lemma path61 (H : LinkShape61 J A) (c : Fin n) (hc : c ∈ A)
    (large : 4 ≤ (A.filter (J.Adj c)).card) :
    (A.filter (J.Adj c)).card = 4 ∧
    ∃ z ∈ A, 4 ≤ (A.filter (J.Adj z)).card ∧ z ≠ c ∧ ¬ J.Adj c z ∧
      ∀ y ∈ A, y ≠ c → y ≠ z → J.Adj c y ∨ J.Adj z y := by
  let C := (A \ A.filter (J.Adj c)).erase c
  have inc : C ⊆ A := (erase_subset _ _).trans sdiff_subset
  have rem := leftover61 H c
  have pick : ∃ a ∈ C, ∃ b ∈ C, J.Adj a b ∧ (A.filter (J.Adj a)).card ≤ 3 := by
    obtain ⟨x,hx,sm⟩ := H.low
    obtain ⟨a,ma,b,mb,e⟩ := rem x hc hx sm
    have ha : a ∈ C := mem_of_mem_erase ma
    have hb : b ∈ C := mem_of_mem_erase mb
    by_cases h : (A.filter (J.Adj a)).card ≤ 3
    · exact ⟨a,ha,b,hb,e,h⟩
    exact ⟨b,hb,a,ha,e.symm,neighbourLow61 H a b (inc ha) (inc hb) (by omega) e⟩
  obtain ⟨a,ha,z,hz,az,small⟩ := pick
  have cs : C.card = 7 - (A.filter (J.Adj c)).card := by
    have h : c ∈ A \ A.filter (J.Adj c) :=
      mem_sdiff.mpr ⟨hc,fun h => J.irrefl (mem_filter.mp h).2⟩
    unfold C
    rw [card_erase_of_mem h,card_sdiff_of_subset (filter_subset _ _),H.size]
    omega
  obtain ⟨u,mu,w,mw,uw⟩ := rem a hc (inc ha) small
  have pair : C.erase a = {u,w} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset mu (singleton_subset_iff.mpr mw))
    rw [card_erase_of_mem ha,card_pair uw.ne]
    omega
  have two := congrArg Finset.card pair
  rw [card_erase_of_mem ha,card_pair uw.ne] at two
  have all (b) (hb : b ∈ C) (ba : b ≠ a) : b = u ∨ b = w := by
    have : b ∈ C.erase a := mem_erase.mpr ⟨ba,hb⟩
    simpa [pair] using this
  have zv (y) (hy : y ∈ C) (yz : y ≠ z) : J.Adj z y := by
    by_cases ay : y = a
    · exact ay.symm ▸ az.symm
    rcases all z hz az.ne.symm with ez|ez <;> rcases all y hy ay with ey|ey
    · exact (yz (ey.trans ez.symm)).elim
    · rw [ez,ey]; exact uw
    · rw [ez,ey]; exact uw.symm
    exact (yz (ey.trans ez.symm)).elim
  have high : 4 ≤ (A.filter (J.Adj z)).card := by
    by_contra! low
    obtain ⟨b,hb,d,hd,bd⟩ := rem z hc (inc hz) (by omega)
    obtain ⟨bz,bc⟩ := mem_erase.mp hb
    obtain ⟨dz,dc⟩ := mem_erase.mp hd
    exact H.tri z (inc hz) b (inc bc) d (inc dc) (zv b bc bz) (zv d dc dz) bd
  obtain ⟨zc,rest⟩ := mem_erase.mp hz
  have cz : ¬ J.Adj c z := fun h => (mem_sdiff.mp rest).2 (mem_filter.mpr ⟨inc hz,h⟩)
  refine ⟨by omega,z,inc hz,high,zc,cz,?_⟩
  intro y hy yc yz
  by_cases cy : J.Adj c y
  · exact Or.inl cy
  exact Or.inr (zv y (mem_erase.mpr ⟨yc,mem_sdiff.mpr ⟨hy,
    fun h => cy (mem_filter.mp h).2⟩⟩) yz)

private lemma bound61 (H : LinkShape61 J A)
    (rich : 24 < ∑ x ∈ A, (A.filter (J.Adj x)).card) : False := by
  have someHigh : ∃ c ∈ A, 4 ≤ (A.filter (J.Adj c)).card := by
    by_contra! none
    have le : (∑ a ∈ A, (A.filter (J.Adj a)).card) ≤ ∑ _a ∈ A, 3 :=
      sum_le_sum fun a ha => by have := none a ha; omega
    rw [sum_const,smul_eq_mul,H.size] at le
    omega
  obtain ⟨c,hc,high⟩ := someHigh
  obtain ⟨dc,z,hz,big,zc,cz,cover⟩ := path61 H c hc high
  have dz := (path61 H z hz big).1
  let D : Finset (Fin n) := {c,z}
  let B := A.filter (J.Adj c)
  let F := A.filter (J.Adj z)
  have inc : D ⊆ A := insert_subset hc (singleton_subset_iff.mpr hz)
  have size : D.card = 2 := card_pair zc.symm
  have out (a) (ha : a ∈ A) (no : a ∉ D) : J.Adj c a ∨ J.Adj z a := by
    simp only [D,mem_insert,mem_singleton,not_or] at no
    exact cover a ha no.1 no.2
  have dis : B ∪ F ⊆ A \ D := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨ma,ca⟩ := mem_filter.mp h
      refine mem_sdiff.mpr ⟨ma,?_⟩
      simp only [D,mem_insert,mem_singleton,not_or]
      exact ⟨ca.ne.symm,fun e => cz (e ▸ ca)⟩
    obtain ⟨ma,za⟩ := mem_filter.mp h
    refine mem_sdiff.mpr ⟨ma,?_⟩
    simp only [D,mem_insert,mem_singleton,not_or]
    exact ⟨fun e => cz (e ▸ za.symm),za.ne.symm⟩
  have common : 2 ≤ (B ∩ F).card := by
    have le := card_le_card dis
    rw [card_sdiff_of_subset inc,H.size,size] at le
    have eq := card_union_add_card_inter B F
    change B.card = 4 at dc
    change F.card = 4 at dz
    omega
  have into (a) (ha : a ∈ B ∩ F) : A.filter (J.Adj a) ⊆ D := by
    intro b hb
    obtain ⟨ca,za⟩ := mem_inter.mp ha
    obtain ⟨mb,ab⟩ := mem_filter.mp hb
    by_contra miss
    rcases out b mb miss with cb|zb
    · exact H.tri c hc a (mem_filter.mp ca).1 b mb (mem_filter.mp ca).2 cb ab
    exact H.tri z hz a (mem_filter.mp za).1 b mb (mem_filter.mp za).2 zb ab
  have dist (a) (ha : a ∈ A) :
      (A.filter (J.Adj a)).card + (if a ∈ B ∩ F then 1 else 0) ≤
        3 + (if a ∈ D then 1 else 0) := by
    by_cases wa : a ∈ B ∩ F
    · have := card_le_card (into a wa)
      rw [if_pos wa]
      omega
    rw [if_neg wa]
    by_cases da : a ∈ D
    · rw [if_pos da]
      simp only [D,mem_insert,mem_singleton] at da
      rcases da with rfl|rfl <;> omega
    rcases out a ha da with ca|za
    · have := neighbourLow61 H c a hc ha high ca
      omega
    have := neighbourLow61 H z a hz ha big za
    omega
  have score := sum_le_sum dist
  have fw : A.filter (· ∈ B ∩ F) = B ∩ F := by
    ext a
    exact mem_filter.trans ⟨And.right,fun h => ⟨(mem_filter.mp (mem_inter.mp h).1).1,h⟩⟩
  have fd : A.filter (· ∈ D) = D := by
    ext a
    exact mem_filter.trans ⟨And.right,fun h => ⟨inc h,h⟩⟩
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,H.size,
    ← card_filter,← card_filter,fw,fd,size] at score
  omega
end Rich
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

lemma rich61 (G J : SimpleGraph (Fin n))
    (sub : J ≤ G)
    (bad : ¬ ∃ F : SimpleGraph (Fin n), F ≤ J ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → J.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y)
    (minimal : ∀ L, L < J → ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y)
    (many : ∀ v u, J.Adj v u → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj u)).card)
    (v : Fin n) (q8 : (univ.filter (J.Adj v)).card = 8)
    (rich : 24 < ∑ x ∈ univ.filter (J.Adj v), ((univ.filter (J.Adj v)).filter (J.Adj x)).card) :
    ∃ a b c, J.Adj v a ∧ J.Adj v b ∧ J.Adj v c ∧ J.Adj a b ∧ J.Adj a c ∧ J.Adj b c := by
  let A := univ.filter (J.Adj v)
  by_contra none
  have tri (a) (ha : a ∈ A) (b) (hb : b ∈ A) (c) (hc : c ∈ A)
      (ab : J.Adj a b) (ac : J.Adj a c) (bc : J.Adj b c) : False :=
    none ⟨a,b,c,(mem_filter.mp ha).2,(mem_filter.mp hb).2,(mem_filter.mp hc).2,ab,ac,bc⟩
  suffices low : ∃ x ∈ A, (A.filter (J.Adj x)).card ≤ 3 by
    apply Rich.bound61 (A := A) (J := J) _ rich
    exact ⟨q8,low,tri,fun x hx => noSplit61 G J sub bad minimal many v x (mem_filter.mp hx).2⟩
  by_contra! all
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card from q8.symm ▸ (by decide : 0 < 8))
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A.filter (J.Adj x)).card by have := all x hx; omega)
  obtain ⟨ym,xy⟩ := mem_filter.mp hy
  let B := A.filter (J.Adj x)
  have eq : A.filter (J.Adj y) = A \ B := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨zm,yz⟩ := mem_filter.mp hz
      exact mem_sdiff.mpr ⟨zm,fun h => tri x hx y ym z zm xy (mem_filter.mp h).2 yz⟩
    unfold B
    rw [card_sdiff_of_subset (filter_subset _ _)]
    have h := all x hx
    have l := all y ym
    change A.card = 8 at q8
    omega
  obtain ⟨R,le,_,block⟩ := linkBlock61 G J sub bad minimal v x (mem_filter.mp hx).2
  have ind : R.IsIndepSet (B : Set (Fin n)) := by
    intro a ha b hb _ ab
    obtain ⟨am,xa⟩ := mem_filter.mp (show a ∈ B from ha)
    obtain ⟨bm,xb⟩ := mem_filter.mp (show b ∈ B from hb)
    exact tri x hx a am b bm xa xb (le ab)
  obtain ⟨t,⟨a,ha⟩,maxi,dis,_⟩ := block B (filter_subset _ _) ind
  have other (b) (hb : b ∈ t) : J.Adj y b :=
    (mem_filter.mp (show b ∈ A.filter (J.Adj y) from eq.symm ▸
      (show b ∈ A \ B from mem_sdiff.mpr ⟨maxi.1.1 hb,dis b hb⟩))).2
  have one (b : Fin n) (hb : b ∈ t) : a = b := by
    by_contra ne
    exact tri y ym a (maxi.1.1 ha) b (maxi.1.1 hb) (other a ha) (other b hb)
      (maxi.1.2 ha hb ne)
  exact (other a ha).ne (one y (maxi.2 ⟨insert_subset ym maxi.1.1,by
    rw [coe_insert]
    exact maxi.1.2.insert (fun b hb _ => other b hb)⟩
    (subset_insert _ _) (mem_insert_self _ _))).symm

end Assignment61

/- A common neighbourhood cannot be a clique. Adapt the edge-deletion argument of @ThatServerGuy. -/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical
lemma separate61 {n : ℕ} (G J : SimpleGraph (Fin n)) (subG : J ≤ G) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      ∀ x y, J.Adj x y → ∃ a b, J.Adj x a ∧ J.Adj y a ∧
        J.Adj x b ∧ J.Adj y b ∧ a ≠ b ∧ ¬ J.Adj a b := by
  intro Good fail least x y edge
  by_contra few
  let L : SimpleGraph (Fin n) := {
    Adj a b := J.Adj a b ∧ ¬(a = x ∧ b = y) ∧ ¬(b = x ∧ a = y)
    symm := by
      constructor
      exact fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩
    loopless := by
      constructor
      exact fun _ e => e.1.ne rfl
  }
  have lt : L < J := lt_of_le_not_ge (fun _ _ h => h.1) fun h => (h edge).2.1 ⟨rfl,rfl⟩
  obtain ⟨F,sub,free,hit⟩ := least _ lt
  have none : ¬ ∃ c, F.Adj x c ∧ F.Adj y c := by
    rintro ⟨c,xc,yc⟩
    have cx := lt.le (sub xc)
    have cy := lt.le (sub yc)
    apply fail
    refine ⟨F,sub.trans lt.le,free,?_⟩
    intro t tg tj
    by_cases h : x ∈ t ∧ y ∈ t
    · have cl : G.IsClique (↑(insert c t) : Set (Fin n)) := by
        rw [coe_insert]
        apply tg.1.1.insert
        intro z hz cz
        by_cases ex : x = z
        · exact ex ▸ subG cx.symm
        by_cases ey : y = z
        · exact ey ▸ subG cy.symm
        apply subG
        by_contra no
        exact few ⟨c,z,cx,cy,tj h.1 hz ex,tj h.2 hz ey,cz,no⟩
      have hc := tg.1.2 cl (subset_insert c t) (mem_insert_self c t)
      exact ⟨x,h.1,c,hc,xc⟩
    exact hit _ tg (fun _ ha _ hb ne =>
      ⟨tj ha hb ne,fun e => h ⟨e.1 ▸ ha,e.2 ▸ hb⟩,fun e => h ⟨e.1 ▸ hb,e.2 ▸ ha⟩⟩)
  let R : SimpleGraph (Fin n) := {
    Adj a b := F.Adj a b ∨ (a = x ∧ b = y) ∨ (b = x ∧ a = y)
    symm := by
      constructor
      exact fun _ _ e => e.imp Adj.symm Or.symm
    loopless := by
      constructor
      rintro _ (h|⟨rfl,e⟩|⟨rfl,e⟩)
      · exact h.ne rfl
      · exact edge.ne e
      exact edge.ne e
  }
  have le : R ≤ J := by
    rintro a b (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact lt.le (sub h)
    · exact edge
    exact edge.symm
  have drop {c} (ac : R.Adj x c) (bc : R.Adj y c) : False := by
    refine none ⟨c,?_,?_⟩
    · exact ac.resolve_right (fun q => q.elim (fun h => bc.ne h.2.symm) (fun h => ac.ne h.1.symm))
    · exact bc.resolve_right (fun q => q.elim (fun h => bc.ne h.2.symm) (fun h => ac.ne h.1.symm))
  refine fail ⟨R,le,?_,?_⟩
  · have old {a b c : Fin n} (ab : R.Adj a b) (ac : R.Adj a c) (bc : R.Adj b c) :
        F.Adj a b := by
      rcases ab with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · exact (drop ac bc).elim
      exact (drop bc ac).elim
    intro t tri
    obtain ⟨a,b,c,ab,ac,bc,eq⟩ := is3Clique_iff.mp tri
    exact free t (is3Clique_iff.mpr
      ⟨a,b,c,old ab ac bc,old ac ab bc.symm,old bc ab.symm ac.symm,eq⟩)
  intro t tg tj
  by_cases h : x ∈ t ∧ y ∈ t
  · exact ⟨x,h.1,y,h.2,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  have keep : L.IsClique (t : Set (Fin n)) := by
    intro a ha b hb ne
    exact ⟨tj ha hb ne,fun e => h ⟨e.1 ▸ ha,e.2 ▸ hb⟩,fun e => h ⟨e.1 ▸ hb,e.2 ▸ ha⟩⟩
  obtain ⟨a,ha,b,hb,e⟩ := hit _ tg keep
  exact ⟨a,ha,b,hb,Or.inl e⟩

variable {n : ℕ} {J : SimpleGraph (Fin n)}

def Separated61 (J : SimpleGraph (Fin n)) : Prop :=
  ∀ x y, J.Adj x y → ∃ a b, J.Adj x a ∧ J.Adj y a ∧
    J.Adj x b ∧ J.Adj y b ∧ a ≠ b ∧ ¬ J.Adj a b

end Assignment61

/- Triangle containment allows the small-link reduction inside a class
of graphs, including the class excluding four-cliques. -/

namespace Threshold151
open Finset SimpleGraph LocalFacts151 Weighted151
open scoped Classical
variable {n : ℕ}

/-- Retaining just the spokes to an independent set meeting all the demands
at the centre loses a triangle and cannot decrease the transversal number. -/
private lemma prune_active {G : SimpleGraph (Fin n)} {v x y : Fin n}
    (vx : G.Adj v x) (vy : G.Adj v y) (xy : G.Adj x y)
    (I : Finset (Fin n)) (sub : I ⊆ univ.filter (G.Adj v))
    (ind : G.IsIndepSet (I : Set (Fin n)))
    (hit : ∀ t, G.IsBigMaximalClique t → v ∈ t → (t ∩ I).Nonempty) :
    ∃ D : SimpleGraph (Fin n), D.cliqueFinset 3 ⊂ G.cliqueFinset 3 ∧
      G.cliqueTransversalNumber ≤ D.cliqueTransversalNumber := by
  let D : SimpleGraph (Fin n) := {
    Adj := fun p q => G.Adj p q ∧ (p = v → q ∈ I) ∧ (q = v → p ∈ I)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let : DecidableRel D.Adj := fun _ _ => Classical.propDecidable _
  have le : D ≤ G := fun _ _ h => h.1
  have leaf {z} (h : z ∈ I) : D.Adj v z := by
    have adj := (mem_filter.mp (sub h)).2
    exact ⟨adj,fun _ => h,fun e => (adj.ne.symm e).elim⟩
  have never {a b} (va : D.Adj v a) (vb : D.Adj v b) (ab : D.Adj a b) : False :=
    ind (va.2.1 rfl) (vb.2.1 rfl) ab.ne (le ab)
  refine ⟨D,⟨?_,?_⟩,?_⟩
  · intro t ht
    exact mem_cliqueFinset_iff.mpr (IsNClique.mono le (mem_cliqueFinset_iff.mp ht))
  · intro rev
    have tri : ({v,x,y} : Finset (Fin n)) ∈ G.cliqueFinset 3 :=
      mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨vx,vy,xy⟩)
    obtain ⟨a,b,c⟩ := is3Clique_triple_iff.mp (mem_cliqueFinset_iff.mp (rev tri))
    exact never a b c
  have hu : D.IsCliqueTransversal univ := by
    intro t ht
    obtain ⟨a,_,ha,_,_⟩ := one_lt_card_iff.mp ht.2
    exact ⟨a,ha,mem_univ _⟩
  obtain ⟨T,hT,sz⟩ := Nat.sInf_mem (s := {k | ∃ T, D.IsCliqueTransversal T ∧ T.card = k})
    ⟨_,univ,hu,rfl⟩
  refine Nat.sInf_le (s := {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}) ⟨T,?_,sz⟩
  intro t ht
  by_cases vt : v ∈ t
  · obtain ⟨a,ha⟩ := hit t ht vt
    obtain ⟨at',ai⟩ := mem_inter.mp ha
    have va := leaf ai
    have edge : D.IsBigMaximalClique {v,a} := by
      refine ⟨⟨?_,?_⟩,by rw [card_pair va.ne]⟩
      · change D.IsClique (({v,a} : Finset (Fin n)) : Set (Fin n))
        rw [coe_insert,coe_singleton,isClique_pair]
        exact fun _ => va
      intro u cu su z zu
      by_contra no
      simp only [mem_insert,mem_singleton,not_or] at no
      exact never va (cu (su (by simp)) zu (Ne.symm no.1)) (cu (su (by simp)) zu (Ne.symm no.2))
    obtain ⟨z,hz,tz⟩ := hT _ edge
    exact ⟨z,(insert_subset vt (singleton_subset_iff.mpr at')) hz,tz⟩
  have away {z} (h : z ∈ t) : z ≠ v := fun e => vt (e ▸ h)
  apply hT t
  refine ⟨⟨?_,fun u cu => ht.1.2 (cu.mono le)⟩,ht.2⟩
  intro a ha b hb ab
  exact ⟨ht.1.1 ha hb ab,fun e => (away ha e).elim,fun e => (away hb e).elim⟩

/-- A violating graph in any class closed under shrinking its triangle
set yields one in the same class with diameter at most two, and with
every positive active degree at least five. -/
lemma minimal_hereditary {R : SimpleGraph (Fin n) → Prop} (G : SimpleGraph (Fin n))
    (hG : R G) (bad : n - Erdos151.H n < G.cliqueTransversalNumber)
    (hereditary : ∀ G D : SimpleGraph (Fin n), D.cliqueFinset 3 ⊆ G.cliqueFinset 3 → R G → R D) :
    ∃ F : SimpleGraph (Fin n), R F ∧ n - Erdos151.H n < F.cliqueTransversalNumber ∧
      (∀ u v, u ≠ v → ¬ F.Adj u v → ∃ w, F.Adj u w ∧ F.Adj v w) ∧
      (∀ v, (univ.filter (Active F v)).card = 0 ∨ 5 ≤ (univ.filter (Active F v)).card) := by
  let pred := fun k => ∃ D : SimpleGraph (Fin n), R D ∧
    (D.cliqueFinset 3).card = k ∧ n - Erdos151.H n < D.cliqueTransversalNumber
  have ex : ∃ k, pred k := ⟨_,G,hG,rfl,bad⟩
  obtain ⟨D,hD,he,hbad⟩ := Nat.find_spec ex
  obtain ⟨F,_,old,keeps,diam⟩ := saturate_triangles D
  have sub : F.cliqueFinset 3 ⊆ D.cliqueFinset 3 := by
    intro t ht
    obtain ⟨a,c,d,ac,ad,cd,eq⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
    exact mem_cliqueFinset_iff.mpr (is3Clique_iff.mpr
      ⟨a,c,d,old ac ad cd,old ad ac cd.symm,old cd ac.symm ad.symm,eq⟩)
  have hf := hereditary D F sub hD
  have fail := hbad.trans_le (transversal_mono_cliques D F keeps)
  refine ⟨F,hf,fail,diam,?_⟩
  intro v
  by_cases zero : (univ.filter (Active F v)).card = 0
  · exact .inl zero
  right
  by_contra! small
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
  obtain ⟨vx,y,vy,xy⟩ := (mem_filter.mp hx).2
  obtain ⟨I,inc,ind,hit⟩ := Weighted151.P65.small_active F v (by omega)
  obtain ⟨J,strict,le⟩ := prune_active vx vy xy I inc ind hit
  have lo := Nat.find_min' ex (m := (J.cliqueFinset 3).card)
    ⟨J,hereditary F J strict.1 hf,rfl,fail.trans_le le⟩
  exact (((card_lt_card strict).trans_le (card_le_card sub)).trans_eq he).not_ge lo

end Threshold151

/- A counterexample at order 61 must contain a subgraph with a rich link. -/
namespace Order61
open Finset SimpleGraph Assignment61
open scoped Classical

def Obstruction {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ J : SimpleGraph (Fin n),
    let P := fun v => univ.filter (J.Adj v)
    let M := fun v => ∑ x ∈ P v, ((P v).filter (J.Adj x)).card
    let high := fun v => ((P v).filter fun x => 9 ≤ (P x).card).card
    J ≤ G ∧ Separated61 J ∧
    (∀ v, (P v).Nonempty → 8 ≤ (P v).card ∧ 2*(P v).card + 2 ≤ M v) ∧
    (∀ v, (P v).card ≤ 8 ∨ ((P v).card = 9 ∧ M v + high v ≤ 27)) ∧
    (∃ v, (P v).card = 8 ∧ 24 < M v ∧ ∃ a b c,
      J.Adj v a ∧ J.Adj v b ∧ J.Adj v c ∧ J.Adj a b ∧ J.Adj a c ∧ J.Adj b c)

lemma down61 {n : ℕ} (G D : SimpleGraph (Fin n))
    (inc : D.cliqueFinset 3 ⊆ G.cliqueFinset 3) (no : ¬ Obstruction G) : ¬ Obstruction D := by
  rintro ⟨J,le,sep,lo,hi,top⟩
  refine no ⟨J,?_,sep,lo,hi,top⟩
  intro v u vu
  obtain ⟨a,_,va,ua,_⟩ := sep v u vu
  have tri : ({v,u,a} : Finset (Fin n)) ∈ D.cliqueFinset 3 :=
    mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨le vu,le va,le ua⟩)
  exact (is3Clique_triple_iff.mp (mem_cliqueFinset_iff.mp (inc tri))).1


lemma extract61 {n : ℕ} (F : SimpleGraph (Fin n)) (hn : n = 61)
    (hh : Erdos151.H n = 13) (fault : n - Erdos151.H n < F.cliqueTransversalNumber) :
    Obstruction F := by
  by_contra no
  obtain ⟨G,absent,bad,dia,pos⟩ :=
    Threshold151.minimal_hereditary (R := fun D => ¬ Obstruction D) F no fault down61
  have nh : ¬ ∃ J : SimpleGraph (Fin n), J ≤ G ∧ J.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, J.Adj x y := by
    rintro ⟨J,_,tf,hit⟩
    exact bad.not_ge (LocalFacts151.bound_of_hitting G J tf hit)
  have deg (x : Fin n) : (univ.filter (G.Adj x)).card ≤ 12 := by
    by_contra! h
    exact bad.not_ge (LocalFacts151.neighborhood_bound G x (by omega))
  have cap (S : Finset (Fin n)) (free : Weighted151.Free G S) : S.card ≤ 12 := by
    have cover : G.IsCliqueTransversal Sᶜ := by
      intro t ht
      obtain ⟨x,hx,h⟩ := not_subset.mp (free _ ht)
      exact ⟨x,hx,mem_compl.mpr h⟩
    have h : G.cliqueTransversalNumber ≤ Sᶜ.card :=
      Nat.sInf_le (s := {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}) ⟨_,cover,rfl⟩
    rw [card_compl,Fintype.card_fin] at h
    omega
  obtain ⟨J,sub,fail,least,rank,two,many⟩ := step1 n G nh
  let A := fun x y => G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z
  have attrib (x) : univ.filter (A x) = univ.filter (Weighted151.Active G x) := by
    ext y
    simp only [mem_filter]
    rfl
  have pos' (x) : (univ.filter (A x)).card = 0 ∨ 5 ≤ (univ.filter (A x)).card := by
    rw [attrib]
    exact pos x
  have low : ∀ v, (univ.filter (J.Adj v)).card ≤ 8 ∨
      ((univ.filter (J.Adj v)).card = 9 ∧
        (∑ x ∈ univ.filter (J.Adj v), ((univ.filter (J.Adj v)).filter (J.Adj x)).card) +
        ((univ.filter (J.Adj v)).filter (fun x => 9 ≤ (univ.filter (J.Adj x)).card)).card ≤ 27) := by
    intro v
    by_contra! hv
    let P := univ.filter (J.Adj v)
    let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
    let h := (P.filter fun x => 9 ≤ (univ.filter (J.Adj x)).card).card
    change 8 < P.card ∧ (P.card = 9 → 27 < M + h) at hv
    have q : 9 ≤ P.card := by omega
    have edge : 2*P.card + 2 ≤ M := (many v (card_pos.mp (by change 0 < P.card; omega))).2
    have pressure : 91 ≤ M + 7*P.card + h := by omega
    obtain ⟨S,sz,fr,nv,ps,pa,big,links,low,bd⟩ :=
      step2 n G J v hn cap deg pos' dia sub two (fun x ne => (many x ne).1) q pressure
    have small : P.card ≤ 10 := by
      unfold M h P at *
      omega
    have cost := step3 n G v S P hn cap deg pos' q small ⟨sz,fr,nv,ps,pa,big,links⟩

    unfold M h P at *
    omega
  rcases euler61 G J ⟨sub,fail,least,rank,two,many⟩ low with ⟨v,eight,rich⟩|⟨reg,ne,eq⟩
  · exact absent ⟨J,sub,separate61 G J sub fail least,many,low,
      v,eight,rich,rich61 G J sub fail least two v eight rich⟩
  exact regular61 G J sub fail least two eq reg ne

theorem no_obstruction {n : ℕ} (G : SimpleGraph (Fin n)) (no : G.CliqueFree 4) :
    ¬ Obstruction G := by
  rintro ⟨J,sub,_,_,_,v,_,_,a,b,c,va,vb,vc,ab,ac,bc⟩
  let t : Finset (Fin n) := {a,b,c}
  have triangle : G.IsNClique 3 t := is3Clique_triple_iff.mpr ⟨sub ab,sub ac,sub bc⟩
  obtain ⟨cl,sz⟩ := G.isNClique_iff.mp triangle
  have joined (x) (hx : x ∈ t) : G.Adj v x := by
    simp only [t,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact sub va
    · exact sub vb
    exact sub vc
  have vn : v ∉ t := fun h => G.irrefl (joined v h)
  apply no (insert v t)
  refine G.isNClique_iff.mpr ⟨?_,by rw [card_insert_of_notMem vn,sz]⟩
  rw [coe_insert]
  exact cl.insert (fun x hx _ => joined x hx)

end Order61

namespace K4Mid
open SimpleGraph

theorem answer : ∀ (n : ℕ), n = 61 → Erdos151.H n = 13 →
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  intro n hn hh G hG
  exact le_of_not_gt fun bad => Order61.no_obstruction G hG (Order61.extract61 G hn hh bad)

end K4Mid

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3_H3_R1_H2_R1_H1_R1.H3 := by
  exact K4Mid.answer
