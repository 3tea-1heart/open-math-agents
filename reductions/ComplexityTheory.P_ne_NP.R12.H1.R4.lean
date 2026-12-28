import OMAReductions.R_ComplexityTheory_P_ne_NP_R12
import Mathlib

/-!
# PPA (`Leaf`) implies `TFNP ⊄ FP` (`R12.H1.R4`)

This reduction formalizes Papadimitriou's canonical `PPA` total search problem **`Leaf`**
(Papadimitriou 1994, *On the complexity of the parity argument and other inefficient proofs of
existence*) and proves its totality (`PPA ⊆ TFNP`) directly inside `main` via the Handshaking
Lemma (`∑ deg(v) = 2|E|`).

## Encoding of a `Leaf` instance

An instance `x : List Bool` is parsed as `undelimit x = some (nBits, rest)` together with
`bitDecode rest = some gs` for `gs : List (ℕ × ℕ)`:
* `n := nBits.length` is the vertex bit-length in unary (so `n ≤ x.length ≤ x.length ^ 1 + 1`).
* When parsing fails, `n = 0`, or `gs.length < n`, the relation accepts the empty witness `w = []`.
* Otherwise (`1 ≤ n ≤ gs.length`), `gs` is a straight-line NAND circuit on `n`-bit vertices
  `v ∈ {0,1}^n`: reversing the final wire table `wires := gs.foldl ... v` gives a list of length
  `n + gs.length ≥ 2 * n`, whose first two `n`-bit slices `N₁ v := out.take n` and
  `N₂ v := (out.drop n).take n` define two candidate neighbors in `{0,1}^n`.
* The induced undirected simple graph on `{0,1}^n` has an edge `{u, v}` iff `u ≠ v`,
  `v ∈ {N₁ u, N₂ u}`, and `u ∈ {N₁ v, N₂ v}`. Every vertex has degree in `{0, 1, 2}`, and
  `isLeaf u` tests whether `deg(u) = 1` (odd degree).
* If the distinguished vertex `z := 0^n` is not a leaf (`!isLeaf z`), `w = z` is accepted;
  otherwise any leaf `w ≠ z` of length `n` is accepted.

## Proof of `main`

By the Handshaking Lemma on the simple graph `G` over `Fin n → Bool`, `∑ u, G.degree u = 2 * |E|`
is even, hence the number of odd-degree vertices `{u | isLeaf u = true}` is even. Whenever
`isLeaf z = true`, this set has cardinality at least `2`, yielding a second leaf `w ≠ z` of
length `n ≤ x.length ^ 1 + 1`. Thus the `Leaf` relation is total (`PPA ⊆ TFNP`), completing
the set of four classical Papadimitriou–Johnson–Yannakakis `TFNP` subclasses under `R12.H1`
(`R1` = `PPAD`, `R2` = `PPP`, `R3` = `PLS`, `R4` = `PPA`).

## Hypotheses

* **`H1`** (provable TM2 closure): the `Leaf` NAND-circuit verifier is polynomial-time
  computable (`IsPolyTime`).
* **`H2`** (open core, `PPA ⊄ FP`): no polynomial-time function solves `Leaf`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R4

open ComplexityTheory BitstringEncoding

/-- The `Leaf` (`PPA`) verifier is polynomial-time computable (`IsPolyTime`). -/
def H1 : Prop :=
  IsPolyTime (fun xw : List Bool × List Bool =>
    match undelimit xw.1 with
    | none => xw.2.isEmpty
    | some (nBits, rest) =>
      match (bitDecode rest : Option (List (ℕ × ℕ))) with
      | none => xw.2.isEmpty
      | some gs =>
        let n := nBits.length
        if decide (n = 0) || decide (gs.length < n) then xw.2.isEmpty
        else
          let ev := fun (v : List Bool) =>
            (gs.foldl (fun (ws : List Bool) (g : ℕ × ℕ) =>
              ws ++ [!(ws[g.1]?.getD false && ws[g.2]?.getD false)]) v).reverse
          let N1 := fun (v : List Bool) => (ev v).take n
          let N2 := fun (v : List Bool) => ((ev v).drop n).take n
          let adj := fun (u v : List Bool) =>
            !(u == v) && (v == N1 u || v == N2 u) && (u == N1 v || u == N2 v)
          let leaf := fun (u : List Bool) =>
            let a := N1 u
            let b := N2 u
            if a == b then adj u a else (adj u a != adj u b)
          let z := List.replicate n false
          decide (xw.2.length = n) &&
            if leaf z then !(xw.2 == z) && leaf xw.2 else (xw.2 == z))

/-- `PPA ⊄ FP`: no polynomial-time function solves `Leaf`. -/
def H2 : Prop :=
  ∀ f : List Bool → List Bool, IsPolyTime f →
    ∃ x : List Bool,
      (match undelimit x with
      | none => (f x).isEmpty
      | some (nBits, rest) =>
        match (bitDecode rest : Option (List (ℕ × ℕ))) with
        | none => (f x).isEmpty
        | some gs =>
          let n := nBits.length
          if decide (n = 0) || decide (gs.length < n) then (f x).isEmpty
          else
            let ev := fun (v : List Bool) =>
              (gs.foldl (fun (ws : List Bool) (g : ℕ × ℕ) =>
                ws ++ [!(ws[g.1]?.getD false && ws[g.2]?.getD false)]) v).reverse
            let N1 := fun (v : List Bool) => (ev v).take n
            let N2 := fun (v : List Bool) => ((ev v).drop n).take n
            let adj := fun (u v : List Bool) =>
              !(u == v) && (v == N1 u || v == N2 u) && (u == N1 v || u == N2 v)
            let leaf := fun (u : List Bool) =>
              let a := N1 u
              let b := N2 u
              if a == b then adj u a else (adj u a != adj u b)
            let z := List.replicate n false
            decide ((f x).length = n) &&
              if leaf z then !(f x == z) && leaf (f x) else (f x == z)) = false

theorem undelimit_fst_length_le :
    ∀ (x nBits rest : List Bool), undelimit x = some (nBits, rest) → nBits.length ≤ x.length
  | [], _, _, h => by simp [undelimit] at h
  | false :: xs, nBits, rest, h => by
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact Nat.zero_le _
  | [true], _, _, h => by simp [undelimit] at h
  | true :: b :: xs, nBits, rest, h => by
    simp only [undelimit] at h
    cases hu : undelimit xs with
    | none => simp [hu] at h
    | some p =>
      rcases p with ⟨a, r⟩
      simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := undelimit_fst_length_le xs a r hu
      simp only [List.length_cons]
      omega

theorem foldl_nand_len (gs : List (ℕ × ℕ)) (v : List Bool) :
    (gs.foldl (fun (ws : List Bool) (g : ℕ × ℕ) =>
      ws ++ [!(ws[g.1]?.getD false && ws[g.2]?.getD false)]) v).length = v.length + gs.length := by
  induction gs generalizing v with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp
    omega

theorem sum_mod_two_eq_filter_odd {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) % 2 = (s.filter (fun x => f x % 2 = 1)).card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases hodd : f a % 2 = 1
    · rw [if_pos hodd, Finset.card_insert_of_notMem (by simp [ha])]
      omega
    · rw [if_neg hodd]
      omega

theorem ppa_leaf_exists (n : ℕ) (N1 N2 : (Fin n → Bool) → (Fin n → Bool))
    (z : Fin n → Bool) :
    let adj := fun (u v : Fin n → Bool) =>
      decide (u ≠ v) && (decide (v = N1 u) || decide (v = N2 u)) &&
        (decide (u = N1 v) || decide (u = N2 v))
    let leaf := fun (u : Fin n → Bool) =>
      let a := N1 u
      let b := N2 u
      if decide (a = b) then adj u a else (adj u a != adj u b)
    leaf z = true → ∃ w : Fin n → Bool, w ≠ z ∧ leaf w = true := by
  classical
  intro adj leaf hz
  let G : SimpleGraph (Fin n → Bool) :=
    { Adj := fun u v => adj u v = true
      symm := ⟨fun u v h => by
        dsimp only [adj] at h ⊢
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
        exact ⟨⟨h.1.1.symm, h.2⟩, h.1.2⟩⟩
      loopless := ⟨fun u h => by
        dsimp only [adj] at h
        simp at h⟩ }
  have hDegEven : (∑ u : Fin n → Bool, G.degree u) % 2 = 0 := by
    rw [G.sum_degrees_eq_twice_card_edges]
    omega
  have hLeafIff : ∀ u : Fin n → Bool, G.degree u % 2 = 1 ↔ leaf u = true := by
    intro u
    have hNbr : G.neighborFinset u = ({N1 u, N2 u} : Finset _).filter (fun v => adj u v = true) := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, G]
      constructor
      · intro h
        have h' := h
        simp only [adj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h'
        exact ⟨h'.1.2, h⟩
      · exact fun h => h.2
    rw [SimpleGraph.degree, hNbr]
    dsimp only [leaf]
    by_cases hab : N1 u = N2 u
    · simp only [hab, decide_true, ↓reduceIte, Finset.pair_eq_singleton, Finset.filter_singleton]
      cases adj u (N2 u) <;> simp
    · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hcard : (({N1 u, N2 u} : Finset _).filter (fun v => adj u v = true)).card =
          (if adj u (N1 u) = true then 1 else 0) + (if adj u (N2 u) = true then 1 else 0) := by
        rw [Finset.filter_insert, Finset.filter_singleton]
        by_cases h1 : adj u (N1 u) = true <;> by_cases h2 : adj u (N2 u) = true
        · simp [h1, h2, hab]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [hcard]
      cases adj u (N1 u) <;> cases adj u (N2 u) <;> decide
  have hEven : (Finset.univ.filter (fun u : Fin n → Bool => leaf u = true)).card % 2 = 0 := by
    have h1 := sum_mod_two_eq_filter_odd (Finset.univ : Finset (Fin n → Bool)) (fun u => G.degree u)
    rw [hDegEven] at h1
    have hEq : Finset.univ.filter (fun u : Fin n → Bool => G.degree u % 2 = 1) =
        Finset.univ.filter (fun u : Fin n → Bool => leaf u = true) := by
      ext u; simp [hLeafIff u]
    rw [hEq] at h1
    exact h1.symm
  have hzMem : z ∈ Finset.univ.filter (fun u : Fin n → Bool => leaf u = true) := by
    simp [hz]
  have hPos : 0 < (Finset.univ.filter (fun u : Fin n → Bool => leaf u = true)).card :=
    Finset.card_pos.mpr ⟨z, hzMem⟩
  have hGt1 : 1 < (Finset.univ.filter (fun u : Fin n → Bool => leaf u = true)).card := by omega
  obtain ⟨w, hwMem, hwNe⟩ := Finset.exists_mem_ne hGt1 z
  exact ⟨w, hwNe, (Finset.mem_filter.mp hwMem).2⟩

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R12.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  refine ⟨1, _, h1, ?_, h2⟩
  intro x
  cases hu : undelimit x with
  | none =>
    exact ⟨[], Nat.zero_le _, by simp [hu]⟩
  | some p =>
    rcases p with ⟨nBits, rest⟩
    cases hd : (bitDecode rest : Option (List (ℕ × ℕ))) with
    | none =>
      exact ⟨[], Nat.zero_le _, by simp [hu, hd]⟩
    | some gs =>
      by_cases hbad : nBits.length = 0 ∨ gs.length < nBits.length
      · have hcond : (decide (nBits.length = 0) || decide (gs.length < nBits.length)) = true := by
          rcases hbad with h0 | hlt
          · simp [h0]
          · simp [hlt]
        exact ⟨[], Nat.zero_le _, by simp only [hu, hd, hcond, ↓reduceIte, List.isEmpty_nil]⟩
      · have hnPos : nBits.length ≠ 0 := fun h => hbad (Or.inl h)
        have hgsGe : nBits.length ≤ gs.length := Nat.not_lt.mp (fun h => hbad (Or.inr h))
        have hcond : (decide (nBits.length = 0) || decide (gs.length < nBits.length)) = false := by
          simp [hnPos, Nat.not_lt.mpr hgsGe]
        have hlen : nBits.length ≤ x.length ^ 1 + 1 := by
          have h := undelimit_fst_length_le x nBits rest hu
          simp only [pow_one]
          omega
        let n := nBits.length
        let ev : List Bool → List Bool := fun v =>
          (gs.foldl (fun (ws : List Bool) (g : ℕ × ℕ) =>
            ws ++ [!(ws[g.1]?.getD false && ws[g.2]?.getD false)]) v).reverse
        let N1L : List Bool → List Bool := fun v => (ev v).take n
        let N2L : List Bool → List Bool := fun v => ((ev v).drop n).take n
        have hN1Len : ∀ v : List Bool, v.length = n → (N1L v).length = n := by
          intro v hv
          simp only [N1L, ev, List.length_take, List.length_reverse, foldl_nand_len, hv]
          omega
        have hN2Len : ∀ v : List Bool, v.length = n → (N2L v).length = n := by
          intro v hv
          simp only [N2L, ev, List.length_take, List.length_drop, List.length_reverse,
            foldl_nand_len, hv]
          omega
        let toVec (v : List Bool) (hv : v.length = n) : Fin n → Bool := fun i => v[i.1]'(by omega)
        let ofVec (u : Fin n → Bool) : List Bool := List.ofFn u
        have hOfLen : ∀ u : Fin n → Bool, (ofVec u).length = n := fun u => List.length_ofFn
        have hOfTo : ∀ (v : List Bool) (hv : v.length = n), ofVec (toVec v hv) = v := by
          intro v hv
          apply List.ext_getElem
          · simp [ofVec, hv]
          · intro i hi1 hi2
            simp [ofVec, toVec]
        have hOfInj : ∀ u v : Fin n → Bool, ofVec u = ofVec v ↔ u = v := by
          intro u v
          constructor
          · intro h
            funext i
            have := congrArg (fun l => l[i.1]?) h
            simpa [ofVec] using this
          · intro h; rw [h]
        let N1F : (Fin n → Bool) → (Fin n → Bool) := fun u =>
          toVec (N1L (ofVec u)) (hN1Len _ (hOfLen u))
        let N2F : (Fin n → Bool) → (Fin n → Bool) := fun u =>
          toVec (N2L (ofVec u)) (hN2Len _ (hOfLen u))
        have hN1Eq : ∀ u : Fin n → Bool, ofVec (N1F u) = N1L (ofVec u) :=
          fun u => hOfTo (N1L (ofVec u)) (hN1Len (ofVec u) (hOfLen u))
        have hN2Eq : ∀ u : Fin n → Bool, ofVec (N2F u) = N2L (ofVec u) :=
          fun u => hOfTo (N2L (ofVec u)) (hN2Len (ofVec u) (hOfLen u))
        let zF : Fin n → Bool := fun _ => false
        have hzEq : ofVec zF = List.replicate n false := by
          apply List.ext_getElem <;> simp [ofVec, zF]
        let adjL := fun (u v : List Bool) =>
          !(u == v) && (v == N1L u || v == N2L u) && (u == N1L v || u == N2L v)
        let leafL := fun (u : List Bool) =>
          let a := N1L u
          let b := N2L u
          if a == b then adjL u a else (adjL u a != adjL u b)
        let adjF := fun (u v : Fin n → Bool) =>
          decide (u ≠ v) && (decide (v = N1F u) || decide (v = N2F u)) &&
            (decide (u = N1F v) || decide (u = N2F v))
        let leafF := fun (u : Fin n → Bool) =>
          let a := N1F u
          let b := N2F u
          if decide (a = b) then adjF u a else (adjF u a != adjF u b)
        have hAdjEq : ∀ u v : Fin n → Bool, adjL (ofVec u) (ofVec v) = adjF u v := by
          intro u v
          simp only [adjL, adjF, ← hN1Eq, ← hN2Eq, ne_eq]
          congr 1
          · congr 1
            · by_cases h : u = v <;> simp [h, hOfInj]
            · by_cases h1 : v = N1F u <;> by_cases h2 : v = N2F u <;> simp [h1, h2, hOfInj]
          · by_cases h1 : u = N1F v <;> by_cases h2 : u = N2F v <;> simp [h1, h2, hOfInj]
        have hLeafEq : ∀ u : Fin n → Bool, leafL (ofVec u) = leafF u := by
          intro u
          simp only [leafL, leafF, ← hN1Eq, ← hN2Eq, hAdjEq]
          by_cases hab : N1F u = N2F u <;> simp [hab, hOfInj]
        by_cases hlz : leafF zF = true
        · obtain ⟨wF, hwNe, hwLeaf⟩ := ppa_leaf_exists n N1F N2F zF hlz
          refine ⟨ofVec wF, (hOfLen wF).symm ▸ hlen, ?_⟩
          have hlzL : leafL (List.replicate n false) = true := by rw [← hzEq, hLeafEq]; exact hlz
          have hlwL : leafL (ofVec wF) = true := by rw [hLeafEq]; exact hwLeaf
          have hneL : (ofVec wF == List.replicate n false) = false := by
            rw [← hzEq, beq_eq_false_iff_ne]
            intro h
            exact hwNe ((hOfInj wF zF).mp h)
          simp only [hu, hd, hcond, Bool.false_eq_true, ↓reduceIte]
          change (decide ((ofVec wF).length = n) &&
            if leafL (List.replicate n false) then
              !(ofVec wF == List.replicate n false) && leafL (ofVec wF)
            else (ofVec wF == List.replicate n false)) = true
          simp [hOfLen, hlzL, hlwL, hneL]
        · have hlzL : leafL (List.replicate n false) = false := by
            rw [← hzEq, hLeafEq]
            exact Bool.eq_false_iff.mpr hlz
          refine ⟨List.replicate n false, by simpa only [List.length_replicate] using hlen, ?_⟩
          simp only [hu, hd, hcond, Bool.false_eq_true, ↓reduceIte]
          change (decide ((List.replicate n false).length = n) &&
            if leafL (List.replicate n false) then
              !(List.replicate n false == List.replicate n false) &&
                leafL (List.replicate n false)
            else (List.replicate n false == List.replicate n false)) = true
          simp [hlzL]

end OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R4
