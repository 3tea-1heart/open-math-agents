import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @ordinarybob

/-!
Multi-block linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1`.
-/

namespace R45Leaf

private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)

private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2

private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]

private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]

private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0

private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']

private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none

private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp

private theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym

private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)

private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub

private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)

private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)

private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P

private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩

private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _

private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩

private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)

private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []

private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2

private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h

private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs

private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))

private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)

private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs

private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)

private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)

private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f

private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v

private def wAdjB7 (w i j : Nat) : Bool :=
  if i == j then false else let a := min i j; let b := max i j; w.testBit (b * (b - 1) / 2 + a)

private def xEdges (w : Nat) : List (Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).filterMap fun b =>
    if a < b && wAdjB7 w a b then some (a, b) else none

private def xNonEdges (w : Nat) : List (Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).filterMap fun b =>
    if a < b && !wAdjB7 w a b then some (a, b) else none

private def xInd3 (w : Nat) : List (Nat × Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).flatMap fun b =>
    if a < b && !wAdjB7 w a b then (List.range 7).filterMap fun c =>
      if b < c && !wAdjB7 w a c && !wAdjB7 w b c then some (a, b, c) else none
    else []

private def yEdges : List (Nat × Nat) :=
  [(0,1),(0,4),(1,7),(2,3),(2,5),(3,6),(4,5),(4,6),(5,7),(6,7)]
private def yNonEdges : List (Nat × Nat) :=
  [(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(2,4),(2,6),(2,7),(3,4),(3,5),(3,7),(4,7),(5,6)]
private def yInd3 : List (Nat × Nat × Nat) :=
  [(0,2,6),(0,2,7),(0,3,5),(0,3,7),(0,5,6),(1,2,4),(1,2,6),(1,3,4),(1,3,5),(1,5,6),(2,4,7),(3,4,7)]
private def rPairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
private def rTris : List (Nat × Nat × Nat) := [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
private def pPairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
private def pTris : List (Nat × Nat × Nat) := [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]

private def bMask : Nat → Nat
  | 0 => 22
  | 1 => 42
  | 2 => 137
  | _ => 69

private def aMask (a0 a1 a2 a3 : Nat) : Nat → Nat
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | _ => a3

private def vXY (x y : Nat) : Nat := x * 8 + y
private def vXR (x r : Nat) : Nat := 56 + x * 4 + r
private def vYR (y r : Nat) : Nat := 84 + y * 4 + r
private def vRR (r1 r2 : Nat) : Nat := 116 + r2 * (r2 - 1) / 2 + r1
private def vRP (r k : Nat) : Nat := 122 + r * 4 + k

private def mkMask : List Nat → Nat
  | [] => 0
  | v :: vs => bit v ||| mkMask vs

private def mkPos (vs : List Nat) : Nat × Nat := (mkMask vs, 0)
private def mkNeg (vs : List Nat) : Nat × Nat := (0, mkMask vs)

private def lexGeR (r base : Nat) : List (Nat × Nat) :=
  let us := (List.range 7).map (fun x => vXR x r) ++ (List.range 8).map (fun y => vYR y r) ++ (List.range 4).map (fun k => vRP r k)
  let vs := (List.range 7).map (fun x => vXR x (r + 1)) ++ (List.range 8).map (fun y => vYR y (r + 1)) ++ (List.range 4).map (fun k => vRP (r + 1) k)
  (List.range 19).flatMap fun i =>
    let u := us[i]!
    let v := vs[i]!
    let eq := base + i
    if i == 0 then
      [(bit u, bit v), (bit eq, bit u ||| bit v), (bit u ||| bit v ||| bit eq, 0)]
    else
      let eqp := base + (i - 1)
      let c1 := [(bit u, bit eqp ||| bit v)]
      if i + 1 < 19 then
        c1 ++ [(bit eq, bit eqp ||| bit u ||| bit v), (bit u ||| bit v ||| bit eq, bit eqp)]
      else c1

private def clausesOf (w a0 a1 a2 a3 : Nat) : List (Nat × Nat) :=
  let xe := xEdges w
  let xne := xNonEdges w
  let xi3 := xInd3 w
  let xIn := fun x k => (aMask a0 a1 a2 a3 k).testBit x
  let yIn := fun y k => (bMask k).testBit y
  let c1 := (List.range 4).map fun r => mkPos [vRP r 0, vRP r 1, vRP r 2, vRP r 3]
  let k4_1 := xe.flatMap fun (x1, x2) => yEdges.map fun (y1, y2) =>
    mkNeg [vXY x1 y1, vXY x1 y2, vXY x2 y1, vXY x2 y2]
  let k4_2 := xe.flatMap fun (x1, x2) => (List.range 8).flatMap fun y => (List.range 4).map fun r =>
    mkNeg [vXY x1 y, vXY x2 y, vXR x1 r, vXR x2 r, vYR y r]
  let k4_3 := (List.range 7).flatMap fun x => yEdges.flatMap fun (y1, y2) => (List.range 4).map fun r =>
    mkNeg [vXY x y1, vXY x y2, vXR x r, vYR y1 r, vYR y2 r]
  let k4_4 := xe.flatMap fun (x1, x2) => rPairs.map fun (r1, r2) =>
    mkNeg [vXR x1 r1, vXR x1 r2, vXR x2 r1, vXR x2 r2, vRR r1 r2]
  let k4_5 := yEdges.flatMap fun (y1, y2) => rPairs.map fun (r1, r2) =>
    mkNeg [vYR y1 r1, vYR y1 r2, vYR y2 r1, vYR y2 r2, vRR r1 r2]
  let k4_6 := (List.range 7).flatMap fun x => (List.range 8).flatMap fun y => rPairs.map fun (r1, r2) =>
    mkNeg [vXY x y, vXR x r1, vXR x r2, vYR y r1, vYR y r2, vRR r1 r2]
  let k4_7 := (List.range 7).flatMap fun x => rTris.map fun (r1, r2, r3) =>
    mkNeg [vXR x r1, vXR x r2, vXR x r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let k4_8 := (List.range 8).flatMap fun y => rTris.map fun (r1, r2, r3) =>
    mkNeg [vYR y r1, vYR y r2, vYR y r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let k4_9 := [mkNeg (rPairs.map fun (r1, r2) => vRR r1 r2)]
  let cx_1 := yInd3.flatMap fun (y1, y2, y3) => (List.range 4).map fun r =>
    mkPos [vYR y1 r, vYR y2 r, vYR y3 r]
  let cx_2 := yNonEdges.flatMap fun (y1, y2) => rPairs.map fun (r1, r2) =>
    mkPos [vYR y1 r1, vYR y1 r2, vYR y2 r1, vYR y2 r2, vRR r1 r2]
  let cx_3 := (List.range 8).flatMap fun y => rTris.map fun (r1, r2, r3) =>
    mkPos [vYR y r1, vYR y r2, vYR y r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let cx_4 := [mkPos (rPairs.map fun (r1, r2) => vRR r1 r2)]
  let cy_1 := xi3.flatMap fun (x1, x2, x3) => (List.range 4).map fun r =>
    mkPos [vXR x1 r, vXR x2 r, vXR x3 r]
  let cy_2 := xne.flatMap fun (x1, x2) => rPairs.map fun (r1, r2) =>
    mkPos [vXR x1 r1, vXR x1 r2, vXR x2 r1, vXR x2 r2, vRR r1 r2]
  let cy_3 := (List.range 7).flatMap fun x => rTris.map fun (r1, r2, r3) =>
    mkPos [vXR x r1, vXR x r2, vXR x r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let hn := (List.range 4).flatMap fun k =>
    let xsk := (List.range 7).filter (fun x => xIn x k)
    let ysk := (List.range 8).filter (fun y => yIn y k)
    (xsk.flatMap fun x => ysk.flatMap fun y => (List.range 4).map fun r =>
      mkNeg [vXY x y, vXR x r, vYR y r, vRP r k]) ++
    (xsk.flatMap fun x => rPairs.map fun (r1, r2) =>
      mkNeg [vXR x r1, vXR x r2, vRR r1 r2, vRP r1 k, vRP r2 k]) ++
    (ysk.flatMap fun y => rPairs.map fun (r1, r2) =>
      mkNeg [vYR y r1, vYR y r2, vRR r1 r2, vRP r1 k, vRP r2 k]) ++
    (rTris.map fun (r1, r2, r3) =>
      mkNeg [vRR r1 r2, vRR r1 r3, vRR r2 r3, vRP r1 k, vRP r2 k, vRP r3 k])
  let hc2 := pTris.flatMap fun (k1, k2, k3) =>
    ((List.range 7).flatMap fun x =>
      if xIn x k1 || xIn x k2 || xIn x k3 then []
      else
        ((List.range 8).filterMap fun y =>
          if yIn y k1 || yIn y k2 || yIn y k3 then none else some (mkPos [vXY x y])) ++
        ((List.range 4).map fun r => mkPos [vXR x r, vRP r k1, vRP r k2, vRP r k3])) ++
    ((List.range 8).flatMap fun y =>
      if yIn y k1 || yIn y k2 || yIn y k3 then []
      else (List.range 4).map fun r => mkPos [vYR y r, vRP r k1, vRP r k2, vRP r k3]) ++
    (rPairs.map fun (r1, r2) =>
      mkPos [vRR r1 r2, vRP r1 k1, vRP r1 k2, vRP r1 k3, vRP r2 k1, vRP r2 k2, vRP r2 k3])
  let hc3 := pPairs.flatMap fun (k1, k2) =>
    (xne.flatMap fun (x1, x2) =>
      if xIn x1 k1 || xIn x1 k2 || xIn x2 k1 || xIn x2 k2 then []
      else
        ((List.range 8).filterMap fun y =>
          if yIn y k1 || yIn y k2 then none else some (mkPos [vXY x1 y, vXY x2 y])) ++
        ((List.range 4).map fun r => mkPos [vXR x1 r, vXR x2 r, vRP r k1, vRP r k2])) ++
    (yNonEdges.flatMap fun (y1, y2) =>
      if yIn y1 k1 || yIn y1 k2 || yIn y2 k1 || yIn y2 k2 then []
      else
        ((List.range 7).filterMap fun x =>
          if xIn x k1 || xIn x k2 then none else some (mkPos [vXY x y1, vXY x y2])) ++
        ((List.range 4).map fun r => mkPos [vYR y1 r, vYR y2 r, vRP r k1, vRP r k2])) ++
    ((List.range 7).flatMap fun x =>
      if xIn x k1 || xIn x k2 then []
      else (List.range 8).flatMap fun y =>
        if yIn y k1 || yIn y k2 then []
        else (List.range 4).map fun r => mkPos [vXY x y, vXR x r, vYR y r, vRP r k1, vRP r k2]) ++
    ((List.range 7).flatMap fun x =>
      if xIn x k1 || xIn x k2 then []
      else rPairs.map fun (r1, r2) =>
        mkPos [vXR x r1, vXR x r2, vRR r1 r2, vRP r1 k1, vRP r1 k2, vRP r2 k1, vRP r2 k2]) ++
    ((List.range 8).flatMap fun y =>
      if yIn y k1 || yIn y k2 then []
      else rPairs.map fun (r1, r2) =>
        mkPos [vYR y r1, vYR y r2, vRR r1 r2, vRP r1 k1, vRP r1 k2, vRP r2 k1, vRP r2 k2]) ++
    (rTris.map fun (r1, r2, r3) =>
      mkPos [vRR r1 r2, vRR r1 r3, vRR r2 r3, vRP r1 k1, vRP r1 k2, vRP r2 k1, vRP r2 k2, vRP r3 k1, vRP r3 k2])
  let hc4 := (List.range 4).flatMap fun k =>
    let xsOut := (List.range 7).filter (fun x => !xIn x k)
    let ysOut := (List.range 8).filter (fun y => !yIn y k)
    (xi3.flatMap fun (x1, x2, x3) =>
      if xIn x1 k || xIn x2 k || xIn x3 k then []
      else ysOut.map fun y => mkPos [vXY x1 y, vXY x2 y, vXY x3 y]) ++
    (xne.flatMap fun (x1, x2) =>
      if xIn x1 k || xIn x2 k then []
      else yNonEdges.flatMap fun (y1, y2) =>
        if yIn y1 k || yIn y2 k then []
        else [mkPos [vXY x1 y1, vXY x1 y2, vXY x2 y1, vXY x2 y2]]) ++
    (xsOut.flatMap fun x => yInd3.filterMap fun (y1, y2, y3) =>
      if yIn y1 k || yIn y2 k || yIn y3 k then none
      else some (mkPos [vXY x y1, vXY x y2, vXY x y3])) ++
    (xne.flatMap fun (x1, x2) =>
      if xIn x1 k || xIn x2 k then []
      else ysOut.flatMap fun y => (List.range 4).map fun r =>
        mkPos [vXY x1 y, vXY x2 y, vXR x1 r, vXR x2 r, vYR y r, vRP r k]) ++
    (xsOut.flatMap fun x => yNonEdges.flatMap fun (y1, y2) =>
      if yIn y1 k || yIn y2 k then []
      else (List.range 4).map fun r =>
        mkPos [vXY x y1, vXY x y2, vXR x r, vYR y1 r, vYR y2 r, vRP r k]) ++
    (xsOut.flatMap fun x => ysOut.flatMap fun y => rPairs.map fun (r1, r2) =>
      mkPos [vXY x y, vXR x r1, vXR x r2, vYR y r1, vYR y r2, vRR r1 r2, vRP r1 k, vRP r2 k])
  let lex := lexGeR 0 138 ++ lexGeR 1 156 ++ lexGeR 2 174
  c1 ++ k4_1 ++ k4_2 ++ k4_3 ++ k4_4 ++ k4_5 ++ k4_6 ++ k4_7 ++ k4_8 ++ k4_9 ++
  cx_1 ++ cx_2 ++ cx_3 ++ cx_4 ++ cy_1 ++ cy_2 ++ cy_3 ++ hn ++ hc2 ++ hc3 ++ hc4 ++ lex

private def unitCl (u : Nat × Bool) : Nat × Nat :=
  if u.2 then (bit u.1, 0) else (0, bit u.1)

private def localClausesOfCube (c : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool)) : List (Nat × Nat) :=
  clausesOf c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2.1 c.1.2.2.2.2 ++ c.2.map unitCl

private def replay (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Option (BTree (Nat × Nat)) :=
  match steps with
  | 0 => some t
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => none
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => none
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => none
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => none
            | some (cl, st3) =>
              replay bits mask perChunkM1 (t.set dst cl) st3 s chainFuel

private theorem replay_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf t', t.All (validCl a) →
      replay bits mask perChunkM1 t st steps cf = some t' → t'.All (validCl a)
  | 0, t, _, _, t', ht, h => by
    simp only [replay, Option.some.injEq] at h
    exact h ▸ ht
  | s + 1, t, st, cf, t', ht, h => by
    unfold replay at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨cl, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a cl := runChain_sound ht cf st2 (t.get h0) cl st3 (t.get_all ht h0) h3
              exact replay_sound s (t.set dst cl) st3 cf t' (t.set_all ht dst cl hcl) h

private def checkExport (t : BTree (Nat × Nat)) (e : Nat × (Nat × Nat)) : Bool :=
  let c := t.get e.1
  Nat.beq c.1 e.2.1 && Nat.beq c.2 e.2.2

private def blockCheck (depth tokBits tokMask perChunkM1 steps chainFuel fMask impMask : Nat)
    (F known : List (Nat × Nat)) (chunks : List Nat) (exports : List (Nat × (Nat × Nat))) : Bool :=
  match loadTree depth (filterMask fMask F ++ filterMask impMask known) with
  | none => false
  | some t =>
    match replay tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel with
    | none => false
    | some t' => exports.all (checkExport t')

private theorem blockCheck_sound {depth tokBits tokMask perChunkM1 steps chainFuel fMask impMask : Nat}
    {F known : List (Nat × Nat)} {chunks : List Nat} {exports : List (Nat × (Nat × Nat))}
    (h : blockCheck depth tokBits tokMask perChunkM1 steps chainFuel fMask impMask F known chunks exports = true)
    {a : Nat → Bool} (hF : ∀ cl ∈ F, validCl a cl) (hK : ∀ cl ∈ known, validCl a cl) :
    ∀ cl ∈ exports.map Prod.snd, validCl a cl := by
  unfold blockCheck at h
  cases hload : loadTree depth (filterMask fMask F ++ filterMask impMask known) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    dsimp only at h
    have hInit : ∀ cl ∈ filterMask fMask F ++ filterMask impMask known, validCl a cl := by
      intro cl hcl
      rcases List.mem_append.mp hcl with h1 | h2
      · exact hF cl (mem_filterMask h1)
      · exact hK cl (mem_filterMask h2)
    have ht : t.All (validCl a) := loadTree_all hInit hload
    cases hrep : replay tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel with
    | none => rw [hrep] at h; cases h
    | some t' =>
      rw [hrep] at h
      dsimp only at h
      have ht' : t'.All (validCl a) := replay_sound steps t _ chainFuel t' ht hrep
      intro cl hcl
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcl
      have hchk := List.all_eq_true.mp h e he
      unfold checkExport at hchk
      rw [Bool.and_eq_true] at hchk
      have hp : (t'.get e.1).1 = e.2.1 := Nat.eq_of_beq_eq_true hchk.1
      have hn : (t'.get e.1).2 = e.2.2 := Nat.eq_of_beq_eq_true hchk.2
      have hv : validCl a (t'.get e.1) := t'.get_all ht' e.1
      rcases e with ⟨sl, p, n⟩
      have heq : t'.get sl = (p, n) := Prod.ext hp hn
      exact heq ▸ hv

private theorem append_valid {a : Nat → Bool} {A B : List (Nat × Nat)}
    (hA : ∀ cl ∈ A, validCl a cl) (hB : ∀ cl ∈ B, validCl a cl) :
    ∀ cl ∈ A ++ B, validCl a cl := by
  intro cl h
  exact (List.mem_append.mp h).elim (hA cl) (hB cl)

private theorem empty_not_valid {a : Nat → Bool} (h : validCl a (0, 0)) : False := by
  obtain ⟨_, ⟨v, hv⟩⟩ := h
  simp at hv

private def eqCl : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | (p1, n1) :: r1, (p2, n2) :: r2 =>
    match Nat.beq p1 p2 with
    | false => false
    | true =>
      match Nat.beq n1 n2 with
      | false => false
      | true => eqCl r1 r2
  | _, _ => false

private theorem eqCl_sound : ∀ (l1 l2 : List (Nat × Nat)), eqCl l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqCl] at h
  | _ :: _, [], h => by simp [eqCl] at h
  | (p1, n1) :: r1, (p2, n2) :: r2, h => by
    unfold eqCl at h
    cases hp : Nat.beq p1 p2 with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h; dsimp only at h
      cases hn : Nat.beq n1 n2 with
      | false => rw [hn] at h; cases h
      | true =>
        rw [hn] at h; dsimp only at h
        rw [Nat.eq_of_beq_eq_true hp, Nat.eq_of_beq_eq_true hn, eqCl_sound r1 r2 h]

private theorem refute_bin_local
    {cubes : List ((Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool))}
    {cf : ((Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool)) → List (Nat × Nat)}
    (localCubes : List ((Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool)))
    (hCubes : cubes = localCubes)
    (hEq : localCubes.all (fun c => eqCl (cf c) (localClausesOfCube c)) = true)
    (hRef : ∀ c ∈ localCubes, ∀ a : Nat → Bool, (∀ cl ∈ localClausesOfCube c, validCl a cl) → False) :
    ∀ c ∈ cubes, ∀ asg : Nat → Bool,
      (∀ cl ∈ cf c,
        cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ asg v = true) ∨ (cl.2.testBit v = true ∧ asg v = false)) → False := by
  subst hCubes
  intro c hc asg hF
  have heq : cf c = localClausesOfCube c := eqCl_sound _ _ (List.all_eq_true.mp hEq c hc)
  rw [heq] at hF
  exact hRef c hc asg hF


private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) :=
  ((944196, 11, 28, 37, 67), [(126, true), (122, true)])
private def F_0 : List (Nat × Nat) := localClausesOfCube cube_0

private def known_0_0 : List (Nat × Nat) := []
private def c_0_0_0 : List Nat := [
0x80b8a0024d94a269426f88e689b2180c6679b9ffe240092a4d94b874953a386599759b6337c3e16e678ee76d91a5e9b6203a239d414c4c98e1f8565faf1f166ac89983166c0092874a5e9b6203a239f298e1f97d8fdf0f85b9a114d9b0024d86d71894aaa899a0024a0a025d00250024a94a970e43aaf6f509428d0188001cf7553a6180061989e118766d0340c0061588de5866259a4058500387e236a775dd,
0x635903fc5c000fd17c5c5d05c001bd674fd67400dab6bd3c00934504a54f36c6f11e359b2bb2cf67ca4e30d74f14000934508d5291bf4008c69bf0369976716b670024a0581a9b79000388735e15ff1500388c0b1574f020024d89a1f4a78f0024acfc16aec2a0a73ee3800e1ddb7529be34004953a5b905e300094a02990390ee9c9b9fc7fd4164400645a33ecfb0024a380ee4938b0025273e37e265400653,
0xe40501400092b87679d4172739ddce4d5393b9740024ae1c50169d5679d4172736203a8eb1214000e1dd174935c71d8170004e9368e9d2622731680092b87a69d54ea9fabaa374a739dc3a3bdce575d4dfd8bdf450b305f6745a170ee23524c461e3f0fd67da23fc500018d640ff3f00092a4d51c663ca66cf5242e06fc45298521e33abbe38037aadb170001754719a6d1685c1680062993690fc17c006745c,
0xcfa917a871002520def41c42467aa0755bd0024a949a24f6bd39c370ed43bd2663c8710668e62e6b7b5a200387e21ddd3f6d785939ddd1749d0601a40038773b1564c0092a52e1f76e0b78de850e3d9263f7c5d1d5679d464c39af5a23b9d14e67773850003874d53d738e59c9a2003879ce78745d24d53d5224086e9e9b61764c009293a4d9d23be735d00092a525d1d54e936169d2a8e73310393bebd64825,
0x3c96e490ef64b8f198660024a771485aceee356e62f7f3cca0df59217d9de3c543f27b3f78667f85790ff81875ba6603d075003877519e771d54d87d00297a6c501400092a4de1d8c67b7c75066a5a9b998270f02bbde3a1369a211293387daeca12933e19800e1dd1749484d96b731ce9ca40689bdaf4e552ce3bec71679d4762f61c4009365275696bd87162f7f19b7d9998f0c42b2e0579a699b68088940c,
0x8e99f002527f2027fd4167800df37e62c00a6a53770ff0024a9fe863bcfd0027bc95fc3d000900233975208c00e21c0695e13cc00e21d3769d74d0e30024a948bd221439e0ee2800092a520f0929b9430e090af47d00328bfdfc1d40092a5219cf3999250ec3c24c94af728e40e58552faec3e1c400ddb781980092b8769376e0b78e0f7a1c6739ddce14027199354e4ee1400092b8772c7dbdc75679db51d6b,
0xe2195dfcbd8049062f7dc830898264a829f9268669617736659ae6d22caaaf6db9028e29b3fba5cac303304ebeb6c00595345f914ba4009e3290cebe05013cfedb0011345e47a3a9f00388cb249695cd7295c595344528600388769d35957e462049268d92400771f9992600024a3ddb85b57024619ce61e0001d03af8818001d6f58e9e400388741da695bd0024a50f5e911a20024aa5a9c7c83a65a9ac4af5,
0xe21659255cca1db8168e57d1c71ed9d480094b88655a52f5cdc2328001184514a57d1044d4192400e1edb76dd8bfa4981647a7e8ea7a64844e73c2d63c00094b88925aa2f601c8308bf2f89022eca47dca1cd6f99491b525955f45249001fa216748355546114a3752002e9ca3524611451b280025d1f47d0014e834dece7520031d48e0dca0008660d563110024d94a8ea78c889666a461a1ab7c6daf800252,
0xdad65d4a49768e35715f4f1db6577f2f58bc22fc85dcd995a92fcf000388dadd3dac00a82fe098249e385003855576b461144414adac00dad4edac00e1f888362da6378955c7b651ca3a9576c43dfda59998b72a17c626b02819b7b8500252806056577e002527ea00a7320aa6600e4379e37800252e1f88ca1db8168ea7d1c992d971f676a5ac23d538362daa655099fa9e3200df6b00388735cac536700387,
0x3b8a09cf08bf1bd38e8669534734a00024ae1cf2846d6222fc7637f62e1786a6da7c0092b87e21db720ee281a5b6673c8308735bd5191b843359e5faa180092a52e1cbd242f8c82fc981db720eea82d99cce36f7284d14646e10cd6797ea4900252e1d3950dc5b5e2f4a4f04f5db72195b64bd80708925ad24260a828683a114bcf00025244d1c9912f2420e9d64900252e1f883c1ad91f7e9d69f8394199385,
0x24d892196d29f003889e68273682001f07b66ba18009375ed682b92400dc77062400929143b5c3590005897e57d1258800e1d89ddb778cf6adecf02811591d354f69e716d78bd294668e81595dfdfe62e6585ca00024a93652e1d5d6a9ad71492912d78bd2928201502a23a5fe9966e85c3162f7c9a66cdfe2276dd86db5ebf06a0ac88d329c9e017af4140d2be2800092b87e224950164a89f9a829fa39db,
0x94b882f19775f9365700223000024ae1c79752fee4c0092b87720eeb3f920024de22258698edaa11712d11544e6d18e002529b3410bf91000100325be1800e1dd875313c4c0092a443ba8edc400a62557eb5a0036f651892df7299a19d480092b88729cd48f4c65dfaa42e090ee00024d94a1999a6d0c6169a52b7bc49a42fd8e34c001c36e8fa3e800e21a8c39cdca0006a29865e382a71fc7c00348d59b0d5,
0xdb5be6f8004e69e903990021183ad8e600094b886c7722f373bd1d7e5c002689b4cd7c511052680093652a6754869f099a690c7840024d5227b89b8300382e0d0340c0052136429a10018f684f86280040f846290300252e1f888039565f707dea074d5f75195db76e15c009345115d7814400a36ee8feee00009e5396001ec7be6be54009283a0d014aef940037619b7adf18c6718f3f99c001ed7ab3b7a800,
0xe1f8879de174980e98008561886d30e9400c228167ba40004fdc17713ba3003706bba2003877539ea6f9e001fb0fadce840092b87751d8a82fe7e027b86e100198655b93e1b90027f1d7a00004817a73120004938ce7c0093a717c6710024ae1c273befe76124e339e00255a1e3fa1c009483b066660640094a69b043b06666e740094a022bd96e70004a65e9066a9c5f1e6c00e21cd9f2384c60d8d2d0e6800,
0x805d4a67b40025282a054b299807b300387e21ce73568ec800e1f8872dca57fb10024a936529179b9c031ec00092a4d94a69e943106a66ebc0092a520ec1999ba506bae00387e99a4789a40020e8b83ea67ad00387691e2eb000a067b74bab0024a9365294e458be6240df1e9e699b831ea800065f1993a90025f93a3aea000936529a66baf031e9666e940094a539520294c00928380daff67a5398e3ae9c00,
0x8362d0f69da61d3f00005557d8e2289569d8135aefc0086a1752fbe001324b239eee17a39b37fbbd0026ae27bc0021127ed1eec00e8caab455a84bba00252809ff4b66700252804bda22f90d19eeda67556488e17d8a255a76b07ea4800252ed256a82017e299ed000e1d324b23995a9e7fa99751d8bdbb90024d89a234c3b80024d8962252fb70020d8b43dac3b60004a7c2fba20330d29ced40094b8795a9e,
0x6da26ee26c0c66e99e5e779c9600af0024d9499914caff05b3804bda3af4847bb896d1559b604a264a5d91a3bcb523314c00dc3bd8461aeeed89b6175ca167b2558b638557c10014ba3a86ef400935324b3bb56a8e84a26b447fef5fe9b5b3e8caf0024d94a659b9ed0c5b69b2221fc0093652e1f88ed256a79324b3b9552659b9ed0c5b39b1fbee296be5b6750531fea7aaad47e4af601deef25f8cc5300388,
0x76468ef2d48ccaf0037020e1752d72846167b2d89562d8e155f08009ae6dee8830005320cc9f05324b3bb85d5a9b612e8ed114c00ed256ee52c995ed3240093652e1fc24b154f0fb99b8313266c4a55aee0be6daf420dd8660830024d948af56977a3a12898c9b447f999fe139b16fcf5f0c0093652e1f88ed0af5694b5de8e84a26806d16d998889d89b2f60c5d49995f139d3dcb73f080093652e2211896d9,
0x94b879b0319b829f10bbbd1d8765b00a400949996cdd92f6f4f100094bbc97a337fed7665b3b18bd922f9967bf0a7b6e44290024d94ad9b441215a5b6da26ee38f4c26c0c66ef0bbc97a337fed46642d1a2f4f0c00e21de72580f0800937885694b84a26b66d16d812356d48cc959a980778950024de23c22bd5a52e1289ad9b45b6048d5b52332566a601de2bc00936522be11895996ced16d8bd04a26bd129,
0x9b03199a6ee8e67b6999b1b86b0c03b4c680b6f492000a73b6efec30024d158dab6ad19a612ee9f04c2c31197d556284428c4adef920009355a52e1289ad16f012356d42540093652257c3849294c029ee1b6158dab6a69e1bc4ef25ee6e33b5fc5665b32f4c8be66eb1bbf923c0976a0e75f90a40094b877fe029bac132037662f4763c500252e1fc2b4cd24f4bbbd2f62f5d4663c400387761d96c0bb0024d,
0xf08120c6697c67196a5f91483000534c92c8e4c985fbb9b55a86c530024a9365220e184b5305461289a1b85ed999bb4f08318e66955a717c645968530024a9378814e408e532558af0a77020e48691def09805f6d98492956b9b9a66c7c3b8a20ef6f056b6b86b4cd25ca167b28c0a40092a4d9483199a6ee8fbab6b8611ad3b3ebc0b4ef06af4b7dd999d99e6c0092a4d94bbc8ce45b5c95921bc89bb84a65e,
0x5f6d9847b490239558ea70dbc15adae1a34b4cd20b172bd1d8765c0659d77fcc151adf840f1957267f4c10024a94b873a8efa22cf80786662dab41d82762d836f4a773a0debdbecde3a8009365297a677c5964cfb0327b4eefb7845bcb66d839ec10c6c600ec33240093652e22408e5bc36a71b06330ded7be6f4efc248b60da829d74f5a324004c95420d3056a18eee65ee4af0024a9365284a2686ed9b4666,
0x3874ce338ead76ab6e747b10a60e8bbb43a80092a4d94ad8b460f049338ce45b52c10b4d200388a629d729d3bd8c90024a99262914c100387e21d4dcd5f74cb40022fb4386266d36583f67a9c2bc0092a45905254ea2f8f6d7b62d0976bd267900d996c066e85405aecb42da9c20c0094b87bd2f62f5d4660530002914f7cde8af3061b20e6d4b6180a40092a4de1f884a53056a18996689afb8325def0980,
0x7caa0b0c0092a418f53a9665d9901a292bc9c000e1f76199a340d85de8997477cb6bbe13d4752e407b65668c009283a012cf01000936d78bd03266da04a5bb52643593a358007accdcfa640024a92e4c9164b003890065392000936528ea414963d8dabdb683604a6e97c319a6c87c6340024d94a6f9c2180c66b9c6030037011c465f64680d1ba3447003796a9aa001f27f296558007c5f99aea07b9f24f951,
0x94b883d646f1a62307898ce78b5c37712ff4d14631908533c6002288a6b5f1800e23c47376d6fb79f140094b884d14674c968417b9e5ef80197f1000e21c48c17ff0c007b9ff997bf00387e212d5054c8bed7711c58c1345197f423ba0019e7f265505eeec00092a52e1f880e697a702776f85661d3dc1b77e8b7a0a668679b00252808c10e69c679fc995417bb89001a86f8f5ce800e21cd6a1ab21edf001f9,
0x23b315d800936158494c2d83faeed3b3c090b33e9b81bf28435d8090014a610d125d838e04bd2fca0024ae209684183c849774d76703102b827d0176002520be69f16779f2d0e18300024a9483a012730c02f96e69033c5b400c002520bc2db4fc90025251bc425a109a57b9e42f80004b4f260b7c800387717c3f1c00e1ddf91cf6f1bc78a6ada65d4f180094b88988c1e26339e2d70ddc48c2ff5a4c6f1c00,
0xc3400e210b4f1d3651cd72af9c340052a8d8257600252e23b0a5a9cefd2d5062f7ad56f1809778f5918af8a262307898ce78ee83731aff02400e22aca61d32bc00e1fc7b5ed88cc0cbfc30027c97203f6000900252e1e699b3c5f12729de7cb40378d9be0257652b0d1166e0b0afb4d80720090014c6103f25ed3b3d830b0d123a389970da40087b34bc340092a52e20968417b2f32174d97c41ef12687c3427,
0x661957b36edc3c60024ae209684043c85832bdd38fdc0c41c31e7210038753212116629b9df03030602ff723c9b4e6c0b3ba003884d146f21d325a100fdaf5ee795cf95cc400e1f88711c58c3c75a16977e473d9074911598a29a66ad7523000252e21de3d6462be28988c18cc399e037bfcc6c352d5054c8bed77113451908c340094b887fe6e0eccc52230b5e0d5da10b370d4d12374d106512b271ca27afd,
0x5e00094b87808c42f9809ed4872212b64be00387723c2f0800e229d2be5574c436bd4a7b3cb002d4b4c10f1800db5bede7ba000d335ed435c0051133f29568be30b5ed8017c4117c5bfe72ee9485e241c86300003ff1bba0012d5062f55a30b5ed88cf31ee83ff280cbffc99a66cf1b310038777e473da628a699ab5d4f2800e1c30f16cfb4e72b408e0b2369966e6f845c854a610d125e1111183c8a3175290,
0x2394c19c949985b002a8a688eaa0000a834967d2002d8b6403f440092834386bbb2816f4000dc1bff3c00288b6aeca200034386bb648cd044009341102a6902800e1f88711c55ffce0024d036fd0440a9a7cd000cd28b3e33400cad74cac0092a4d06c28cfa5d04c34aee54000c1950c1002520e4379e3cc0024a934ef09d92e2b8f96c2207b40088005328fefe8f00387601c8746d9f1b798402c659789b845,
0x84c46a62cc8b61300388769d3a6fda0008c7ea9cf640005435998150012f55511f60008fce4ae14a842b800144a8e3aa8c00a6b128eb1200376ddfacde7d700387e21cd5fdd8739a7f5800e222fb5e338c1d09ddcd5b57025a30000ce337d50038719985788503efd4003884d169797d30024d4b5334a63a9d9eeefe686586f1a7401a400334a43340092a458f5332500092a5daf4250585baed2d856a891712,
0x9897b795e5002a6836d7b60058426e52a8d7f68900376ddf4fde76d6800092e7b6340094b1c748c63070f0dd790038719985de9e27477c5e44f13c00dab6cdd8666176d61c0061d8d680f93e4009cdd29ee899067b0015692fdd731cc001d5a6ddc9ee37766f6f740092b87b320eb73dca3a113cad9491c5b700092a4091124f70009292b4c4e8f6c00928380f26e0f000511337f2369da76002b23feb200197,
0x348d66b08662000274b7610640007f5f465166000702b72990870001422a0a80024a1e926438702b729908a8000142a2bc0500092b88a7655515d3a5a9b7e827ac2f50e9450024aa9b5a09e9cbd43a5140001fcdcf93b001455990e43800759f32b6512b40085a195292a0022d8ed1a468009365db32364c0db19d9246800934cf4a91a89eafcd9fc33c006435f18862001264ee3e759f393c028812600388,
0x748e19cd6a00252667bc7f202a5b3152400861ebcfd370018c64a1888e6842400e21d3bf9d71cd465a937525091cc0092a520e839f42bc001d2f5e7773eb300252e2200a61d37dea0abc00e1dd1267b2b6aa600252e2200651d37dea093c0092a61b2df19afa505a420024a916418f5258d800e229ba99d387000934db19d9219c0090873bd08aacf5bd2a1c22800934070373e01c00936207ea8da425589227,
0x24a64ac8917600036fd2b5f0024ae21d375e9bbf827d6c00651a57f77399589dca16d28009f30fc3c00a1e8d84348001fa6c9e97b33bcf8009b36007f360024dd6994891faa371c00277b6b86c3c0092a458f525b74007c9d9bd9d9002dda68897f2f922400936262129abcc007c872bdadd0029cac1faac000e1d80799e74d5e700387799fba4ef38ca93003876016879ecc00387789d17396bb2c004c14c,
0x63f7684b6a77fc2b65c6f3bbc0024de1e5789a12939dff0ad971bce95c00936527c602b0e69a683186e66f8800e21cd712d171000937888914a51a2173741c3f410024da3655893e100387e21dd783761998578000e1f79de9d1df1803e3e00029bd91f2d90007b9ec5cd73002a0d95f2d94005292b8420db63df00388729cdbdbde0012251d4b39522002e4b9519b9000ade7a9d640f400093626922628eb6c,
0x6bdd273e776bc00e1f8840f76ddddf725c6da982702d98404551a8d9b9cd7f67765f4e858b19af3f5dca67477cdedaf001dc7569b2000093788631996bf76acddf725fcdaa96a701c71ad9f7e101161651a8d9ba68735fd8874e06c21da75d209cab4ef92001c0024de23ceb67df8404585946a366e9a1cd7f5ff88701d3b440841cda6d32081c0025280ac3a6be3001cf765d900387dd9df77c009378789bbc,
0x839522f6ff71a5b1506cbd46c00387c5593de466da9c58420db61cf0014e4c4cea434c7e9977180093788c5308f39cab67dff26109b3568841bd75af0024d94a699af460c52a9997500387e23e3aeb652029a071fc7afbfa5a9c5d5af71903ddb7777dc9da982703ce752d98404551a8d9b9cd7f677c0597762164d66bcfdd129b7bdf01c0024de21d2ace739dc8e735925188420a2499a6ea42197f59771800,
0x24ae1e7f7af3f85a176bb4576027c787a001e300a9c2dc289b8bf0a00092a520e8390a296be802c482700800949c67e8b7756ea9bba00b42c9b0280024a93652beaff27b122f6cd6e4f109428af740384ae7d45fba07a895ba4095759e3e389d67cd8100a518b0020022a8ae9f6d26d859e30024a4e9746486c665b87569c0ebd1be84d8eabba6a1513400719fa96e90361d50024a94b87771e3a5f036543a,
0x1b18c2b8d87993dc58826485e3bc7a0a00020a9c7f0b99fc820024a0ebd120b4cd2ca4062bb2080092a524e974648b9a703a312faa8cd8001c67565b65cd8d30b9000804e9741b1921b00093652e1d8c13592425e389b16b89e6809412b8005d08ea71fcb8a1b2e6661340092b8713480799996e0f94f716839520a192178e13be5d3c47a8aa15ebabd0f390aec03a5e9c09dfa2deec99a6e864366bafc76028,
0x4e8b91529cbe83a06000e1c80631c0855eb760187f05e6e0180024a94b87a5a9c7503af453dc5afaaec1812f3fd2e170bdb49b22206000929fa2deea99a6e864bf0b2fc09e97d17940605e002520b42c9b02c0024ae1d8f64974178e13bc80975c03c5d81b215137ae6e2bd0f390aec03a5e9c09dfa2defcbb26e0d84d0024a9ff1e7ac27cff458586c0024ae1de878968de466da9c5843dfb62d98354e4c428,
0x6f918875c0a1fa7076811028002ff0b265d5e16862236d42800252eac18d9d638099677297a6daf0600092b8720196703017f1d8a5a9c7508e4d539744ee6b4180024de1f8874ab3786739df82735464d22472828c559373f79539314ac66da9c5842d8b65c81341815080630f970082761b8009c617a5900800e1e96a71d44f71683952008020024a4e8d82e6aea723a0eafa1500092a4de3e269665bb8818,
0x135db1095fe3dd496e961487ed70170024da5e9bd581be475c8844d0024a9378709ddb57dd4a82fe0766c8875c708d01080092b887283505dfa0e805d64170024a94b87a5a9cbe5d40e93950f222f435002524ea330a0420cc17a72ff3102d0b1419b26586223886166d43300252e1d635f8c4a5ddc703637503300388729fa65e1612de99af3f05c0801afbaec332da5dd643505c0092a4d659dca5e9bd583a,
0x71960a0800080093652072e704a5b8778f708dada4c4a5ddc703661b81c002528081c507bf7fe6585b626ff612a81c000807f1c00d41c002524c417b3c10e1a5bb403307042d9c8065a027f153a70ce8bc2fda66c884100021283d29108009365207202659dca5e9bd582f06e6cd7621070006095358e0f8bc8007366aadc0610b107000a06e383c3300387062124a58483e11b5ed025f86b4c332019670017,
0x41854001234e104148005c16d25818002779f010060100024ae1ec37c982a6ea009c7409afe072699b2c1922238ceca5b9833a1d870f7f903b4a65d11137b9998b2a8280024d948310866ed39fd0700026d2583c99b40180024a9365e972263be5a05c00936d8b5e12942e78cc1296e5fe3c100038800903dd9df7276a77bcef7ed984146a35cd9de7c0420db5ed0e1acfb4c1805e125098472a1125d835ea33,
0x751d862674659aaa5f7cdc9db4f463594418cafca38277facf1fc6a244009289118ebf18c0094b8720a98a91a5800f57528a6aab6806325f08200252e1f8876a97a6cc22bda8dd482dd1d4626b6dca32e557ca2a012080092a5269f7f62f70e568a9d2017ed005f2a26b6442080094b87abfda96298ad0c2a5e9c76e9eac5fb1e80094b879569dac2b7872af76eb9a64c31b00041106a745e000181489651927,
0x9b35e888b600296a70afbfc8c21e782300094b872ba015f143449fba8696f69d4694b10024dbcaf0048ae0025b97f8f29000a549b7ec9b00252e2082845585c49176a97a6cc22bda8dd4a469f7f62f70e5674401ad96b8f9663ca549b7ec910024a93652e1f7475189dcb959d09b8c97c596013b6f2bc2cf0482f96ec8e3ca40024d94a95805407fa6e0c42b9b35e8889b0024a94b87a62a469773800bc3d4c2,
0x62772995ec2d80094b888a6116fa289185e2dc91a5a9c2bcd82d8c2a852b74dfd6977399589dc9ec2440094b87e2255a761c801d34c5a5259db5dcd80024de1cb9bc8ae048418caf5a39c82469d5161cb3c20244002d8cea630af6896a852e245122440094a007eaa1338009d0b62d80093652805fb50d408c9fe9b8310ae6cd7a222e400ce9aa2dc00936522c4418c88c26c96a0c12bca017ed407fa6e0c42b,
0x901ab20800339fda5a6e3604436000948829d28a804e2a84e87ee9cab0c22080050eb68c8e8003daa61a5dcd89dcb7c2da478c9be5f05e3d5124c46338800ae47a2d80094882eea473d9a933a00a72b930fb42080094b87e205e2daa144a00a62ac769f7a5e9b20a47ad9fb75256aa8c320800948824b896388975b97c554c3807b49d6408f2d520800934b110632c2ab6049fbbc8e2002aff692ba61a5dcdfd,
0x361c73bc0d8013fd29fd769f49ba9bd003106e6cd76210340093652bc412bbc40bd5014029c3a2fabfcc26940df246bd740d00284a54974040094a017eea24000092a75a10793f800937da6977362772df0e87eaf104aef18dab6b1013bc0094b87a5a9c752a2a78c33a00093652a354a7f6659ba160c7709b37c62e21dfdb56d0fe3600092b8820a55a746cabe478c9be5b85e4c52b3629875dd3d6efe9e078,
0x40440801fa3393f7f66e0c42b9b35d8840d00252408c21e3dadcd89dcb7c62c40ae6a9a29f81000092a4d8a21069af1e0012e06ef10063c2ef56ac79100001b28d8410200387a5eb176d010024a936a150a2884040bc412c2ef51e5ab1e37369989dcb7c62c63e03811e00094a007e86b3bc00e1e96ab5d42080093652e22a14ff4a7f5da7d26ea6f400c41b9b35d8846b0024d94b8820a28843ba91cf66a596,
0xe1dfc65a057ca56a6ddb040009be489abbf80c0d0000d92c010040092a4d94b8884929942334e810151cd6836ddef6f29091036468c7ba91d04bbc12bc6109d28a8fe78b54e18ee5a98531419a865482404c72f03a9986506b70dcb7cdcebf75c7b1fafce442707b400340092a523d9006a69c2f03abfd0600252e20783d9a9801427ea963a1d369504002526a19520a007e9421e00093652035a8654b791c82,
0xa02800252801fa4fdfd7b26526000a32108a28d60e312440094b7b6558b1fa325b97c902019d47e00387402569d680723922201eb3ed35f2f4e1474076699b2c1e3e23966ca380e54bc442aa661f800e1f8891c10a677fa9500416567201ebfb8575c20736729de7cb41d1e1b7b9d680b3ed3e498b4841d4ca699b2c188eca3952f110aa9987b0036d694200024a09ecf0806a07ec8078008cc9894c0d06800,
0x8a184a34978c5833880092b87956878c64609d83bf8977617138800db76f6fb7b8a2461f994a90ced6a8a9d1f8388e10038876a049547e00388dfc28081be76a2891a049542800387e21cd9ca779f2d0743861fb6e747b1bd9d7e8828a6500958280024d94a328d57cf7028805986ddf0a18989a66b4bd723681d85ad2a1f8f1d1bc0a00092a8809c91260e08402852b950a000cca988e0e0002108a3dfe6984,
0x8028e704b93880094ac3809964fc0094b87e2379de9a0db899735ce1521298ac380999df3703e0f75fcc400277b40992640094828a5a9c7c9960fcc498a1203454f28e1ee87b0243003149b4eff7fc2d9ba699b2300a0008a2463d4af38400e21cd742771ec00e1f887f196b0df298a9ba8212034541ec2876ce1736724fc978c971a7a56761fbbd9aa72c280024ae1d6e5f1d8ed1f8bfa40a20274fc0038a10,
0x9c40d0012583e2f9325306800e1f88b62d70041a4e925310288453f98a128a40d151711d1be8a246239c7389967ca9ba807e07820bf9d8004007f0e1a58e200255a760723800e21cd1ee729de7cb43861d22891a55a76071d0006109660d7b8c8747f15602696a71490303f7fecf9b88ec847400387659f2a5a9b38940721d1e4acf6b4741d0009494ba38b96a9c16636e31e17dc2669aca95000094b87389db,
0x46131311962c204aa75ac75f97612d5537f082097d9ca5c9253a9ceded9562f7d80617afa6b9b742118aa13ae50a00094a729de7c3aaf92f4ea0024ae1fb4cca446b5ce8e67c49400e1f798e9ce9f0c40020e8bbb4ae4740038753c28de63a73a7c0a00094b8865a04aa75a7e69655028735ca9ca779f0eabe4bd0a00092a52e1f6d2dc20dedad804bd752ffbe03a902780a0009365294e489a80d86e660c669,
0xaa9d455c0094a00705fb3a2aa7dd97e5572d35fe5080094b888a647118eaed25653996816aaa9e997e52d54e0a5c9064e9cd9c941801f7e55973a800f86906ec1f39ac150400949a96b20023fe1b069007d3a000d16b1068fe7841800de63a683b29f1250003f3dab13a80093788735c49ca7c04a3fb51bb344d49b0d10020d8b46c118008a2469569dabe1cac03ff44740a22991c6c0a00094b87e202853d46,
0x8b94f5f60d9569dac21c7283f658b05ba729e2ceb59ce0e9aa6b6444c8bdbfefcd68e3a839c0779d5c000f71addbbb29de7c0a56e0024de21cd712729f3dc255ad6f0562540094a9eed18255e027e5965080094b8859e0d5f54e83a2e735c4a7bb49c9575b5428083f5069750400659425080093652801f765f957bd2e9a44e0c6665b4009569dabd6700387a7bb4959577e52d7d9425069ba9dd450800e1ea0,
0x24d3124c0094a027e5965040051923460ea00252b456da351630437092f424c0093787e204289ad971dc80a1253abba24e2d5f54e83a2e735c450a723463f4b9bb15428003885057050a0e53d7d83655a76b0871ca0fd962c093609f9a82a974c93000935c5aadbbb29de7c0a4930024d94a01a38c88966686e1a6d9710024a94b879ca78b59ce0eb7b6a9ad804bda3afc24dd899b7f8698b24c0092a52e1f88,
0x55d810020e8457d5dd1b60400e220d8b69d59ea974d7c00388b65c75c20e53c938362d9569d59eb08703f6597ca82a974c930014198026553cc9e0e7c21adec97c0008e81378a617b00252e217d3a9cd9ca7c24ea05ee024ff08c53b16b5aa2209300252e1d54304e70ddadc22f4dbbb1f0409763146c1f25ec00504934b49300252e229eed04655d414b4c124d4e736720dc24bd17000388918ea5d9cd46272,
0x6bc00a86a9f69a5001236ba0d60800e20936087b742739dd8f6954e48d1424c0092b878362d6b914590ed5ff39739a5694004e27df6aafaa5ae0024a94b8864a024fd966a95c221caf6b35c830caa48630a9709ca069400304e75520ea795764800949413043909a9763c0094b88605414b4c160d8c737b2539345a1ad8362d956b059c3960a7839d82002529c8240def4630009197646d83002a05f181a7bb4,
0xe1f885058f4b4c19ce78b3d8c744370937b6b4b260fba7354e5fc4639e0e550b200252e21d02dc905520e0faa2cc38d03da76f6697db7fa5f400658bdf4b297459bf2be318b20025224f6ddbdbe2ddad919b75058f30678240375520e95900a5a9c3a2ff69cc67cb2024c0094aa06be02659b05f1166d2a19561c5edb70011682e8d458004c52b4628dd2a046d000451124c5a5835b000252304905520ea7957,
0x6e3ba55dd01ee0d8b6739dd825fda5591ce3bb7b6fe024fd966a95c235ca1ea97a730c83a1176c864c92fb6c93000c13b15431a0e6fc0094a46451b0608c11ef6d2ddad2415431a0e6e00094b885f1579191b60ceaa354a4b60b80996812a96ddcddb76fd29b7003879ca779f308747c60b1ad6aa6eb14881103e4a1b700252e1f88ee94e5f5cd83a729ddd16b72d318e7306026ab0822157002a255cc600252,
0x94b87e20c155157db5ce9ca770ddd1743082cbb17f2f96fc00949ad900909e1aa99d919bad6115570024a94b888093f658a02c9ad6aa40912729e3294c8bdc808655dbfee97d7360d8b582ce4ed28000919b06fc00e217c57d7d555d3919183ab5aa354a7375f55c00e1f88db5ce9df14743b12c800e1ca06b5d173a772800092b87902729e329739aa23697a7027218a02800092a52e1f8824dc8b64b2a81b7,
0x659a9a5cb023ddbe1563081d37140094b87e21d07353460d4653a108b4469561c83ab076d32654c370000949394938d839959f8f6402018229cc80c6f3141305bf00252e1f6d281c874515b66739dd1c63dce4a2a04e60e750c6a667e804a0003876fdce2c8a04fea03058c28000e1f884d54772d1c42ad9c51c7ec9bf00252e1f88738b29ca774fdf2740c165bb10ddfcbe4a0000938b94f6fd41282a024c00,
0xa6d653d8c3659437cb8dc802040204a5565002526a1951e0c2a557a7e165002524c92f39e0a6ae75715c9a5e9b0bcc39a66c6a1950662230881e36de2b246450f5a49657ea07c80ac0038854e0d8b72fa86920200a74dfa99b3d698452b3202b000e1ddb6f5c90025260dc5718f630d96a5df22c3857140094b876a19523ddb54e0d8b69d871c600252e1dc56a19523ddb54d638362d871c500252e1f883d8c3,
0x1ee730e4eca5e758392fdad38571143b000700ac716972b00031932839c6002524b4c1f30399ce78b3cac838c639f7e9d4ac002671166e11400e1f8876dda081c50025260d7c6b1537188f3d9a9700009494163d2d306739e2cf63037700ac839656b1c51194e54ce659400949c9a5e9b715a86548230b8d0415350d63835f87ea8a7140094b883d8c3659a950df230b8d58c2074dc5002529191b60dc945297,
0x71ed94714ba3a0a020003b008020004451952d65002565c20a4714b3b000e220e490ec73534728086595c8362d9561cac0b05efcce173574df2de0080014e3a95c0024a93652e1e673d8459966e656d90c43b331d80fe69b5a97a73580ddfc85efcc634909c089cc0800252e1e720df08bd0f6761953b00094b87e21c8456d9471bf596a0115967c9c644f7e4b4c12b0ec60d7c539cd9cb080dcac00252e21d0,
0x304085957b472d96fe56839244c9c0760b099cf6e043f995a8a735885cf57f18b6b38023f1a6996374c0800387659f647f402c3857c9d43c0b000252654f63219699b7f8698b7000094a0a4f6086fd8f9e037091c0654f67ef206fc00e1dd48171a7000094b87a81c675201655bf0014ba3a0a5ec0094a02505963b14ba3a056577f7f98b995ed5c00046517718ec0014752e8e2e9ed994ba003884b4c159408,
0x2468a1671b0740a547493bb0a0009364b96a5e8980d002480364e020000041a020289224e0040092a4d8be4b9152989a5a0a00092b880362f8ce454a428023798e9a03127c734a053d7f83a2e918ac497b44513848cb68340800387722d946d4649d14835389f7da81eb45778d2b00092b8791c93455d14e5249cf8d72e0ea667e7ee9cbe83a28000e212551dc7472d924c0094b87e209391ca0decac5c12d,
0xfe6e58431752c1a80773440055152506a05f0b000256ed29e118c65052d550a0630ac6fa468a06c2800092a4de21cd519343a923729422b2fd272cd3c79d6ecd92b00092a4d27a38b35673c6246ecac0024d94ac9b043199a6e86dff665aa0f9fbaf8e81677f62ca00024ddb76eecbb19ca779f2d104ad40a0a00a60eed0c66314134ac1bd01d0a000935475a09f1592470a0e157b411942528c65b4d1a34a0,
0x93787e221289ad971dc8494288b895db7b2ec6729f16e8e5240a00092a526b7dc91278b3ad649132256468a29d95567872b009c3a2820250596aa6042540094b884b79d5d82d462ffbf1fad69d7c98a00024a94bba6017d2560d8b5349561cac0270fc3a6a8bdbfefcd68e3a81410779d254000a37b6b4a0838d16017d8362da765559eb02c03f5c5aa0a00093652e1e468a08ea765559eb02c171655aa80a67,
0x6daa95d5f134400e1f888b8d0db4a0746739dd8f739cd2554d2800092a52e21adf72449ca784913263d57254c15f5553aa02919187359645a8ddbdb4812a934000db7b2ec6729de7cf72396f1320197d25541630c128000a817c25400918064b4c15d98c462a05557c01800936528093f5051665b14c1aa05f1553a92b4610b5de8d36856812699b2daaa5f18840657f5d34006001fa65de985b3fb080601800,
0x2aa662a80083a115f55846d1f00252e1cc630e97a71db368f06f82091a04408f100388735ca4d0f00030ccb0863680092a52e1f88db76e34aa0254d1838c6ed1c8746d99ce77115ce73596519343a9237ca1072b069e46c7ea43705c3804ee9f8d10038763d419ccc17458cec8d200387e22a02557d3aa46736779f1d1ec581b44d14b5764613127318c15f2344009365280916658b04c7b4463c15de8d15a04,
0x55152919162840094b87e23b48397d918ea28cb7655aa735d480a724d59228c00936526be0180916a528e65a04896a95d5f12a9b628c0094b87e21c8b65b7115966a9f247cc63c4c3804909ca779f280a5e9c30488f19db36af4dfce362f7d081ca4d13c53d7d5f83e21abe164a3286bdcfce46ef38886169b3513539a284009198346d0d1b1025d4a62a9580fabeb14597f6bd65ce58595ecfca153c00948c8,
0xede944c52ba460446110d593e1a86a000c68397d551529191628c0094b8863d419e12d3058c0dc775520e8b846cc2a228c0eeea6c734d7570a100252280d1dedad2858f506784b4c10918c0dc77550ac838462800094877241951dc00e1f885520ea88a3ee9537354635210b64ac720ac002529e5f78030e35000e1f883a983736d92ddc8959fba5a9c3a30d69c207c9d3c813c42ca3002a0254a128cc68397d,
0xb66739ddcd739463a9239fa103b86c70e430b40094a017c1b3390006b4ac2b00094b874b4c17db400b60e47d7db66463a976721184c4d16b5aa2402d0036dec5c4c609c3440093652e1f88ed1c876ed96de9960c6834c9030fba54e689b1ad70dee0c42ddb88f99af4f3dcd4ab230b400936672126e2100093652e1e024fcdb659aa9b06f8046aed1c8b65b73c4689caf4a00882b000e1e0e47d7db664672116,
0x490db0012360a2d34000e1f88729cb56cac0024a94887804a03ba44ed0a100387491398b9d4a64a00024a9ea7e3b8870020e845281bc004f93634c2d0024de1f88280ddb50846586f286a02542d7ca2e3417ddb6463a9cd9ca779f3dc74639ec53255406c51181a12052976a36f46e92d82e040b087aa66565e16018001a9ad284a10036d3486a0024a93787e22a028df20b4db9a66c7c4acdb4e41abb4721d1,
0x1740092a52e1f8880490a38c3a5e9c725c5769db9cf09a637f3b5143383d62f7da145d85ebe3973faf413ce30c728130025230554240df00252e212063d419cecf305d0241becc2a25524603cb69a53806514974dfca9f2a6ea47680f0024a94b87e20d031a01ed0c3a5dc9715da76e73ad0ee8e284480008361049d160024a8ba44490f10024ae1f88db5d01ee739dd8f73aa07c86f2b31734164284c68ba44,
0x958e6000e537e0e8b8791e4004fd416c1a54d90d3940094879a81a56e0c67c9362410d304790025263d419e0c1242b939a7481200a60790011604c6f3c40f04c00928138ba4037e784fd41340eda145d8b6465f41300252696af82e00ce17eccc861740092b8803e0e47e118b52f37d3f506a0341a504d322485d9ce78740886faff46e0b26c130024ae1ced3bb717fa657b58bdfdd47607958562bf2af22285,
0xdb4db1a946255234412b59e10b65c8eca7cb449e36c00e21c7742d99ccdb4598f658d03d564a6304768db0023a8de7c0a000e1f880a006de77a8e9a03136e9f237734015fd6b4d9c8746d99cc4539999b0df23069ba8026018003df7cdc0e60008723500a701300388019c7b6445658dbdedad6a8131edbe9191b1e60d47d2e3993f505b04f93642c06002524b4c137d0b2422e004c64d98f7ca73a5a9b401c9,
0x25541304df2420e8bab92180094b87e220d84123b65107212b5a24f36aa074c206537331d8999b72864da0038863d419e0df9020ea5100a58e874c203680094b87e21ca219411a8c137c9083a2ecc0461b12384110b652b7209c5ca56b35fe0ee6e2180093652e1c9548d104ad67842d972168279ce3de024ff06c30da21a0e56a2547e660c42b321a22180086a9f47c0037daf8b8f70027cb449e27800e1dad,
0x9115a4c8448066ea29ff80196a62043680092a52e1e739dced219ce4822e9015aa14448026ea61ff81196368003c4a13188600387e20db219c7b651603ea06b9a5450f7369d09ce77529ce3c4a13180f002524832e8b88d37f098094a0036d368da0020e8455a3dc0092a524822e910df4ca0b8068a3680094b8863d419ccc137dd02420e8bb6da880f69f8d3a2564000f002525193421b6ddbcda9e5678252b,
0x30e7aec96e9c96100252e220e3dd5ab65c74d27959eb02c3d13226eb19ff53c0092b8836941451c7b654f55e7d5755e3c6409e2853b4da002584015e00252a5a9c2bcc25740094a007de9855c0093652a87daa60f55283db18311126c56a238bac1ae49053c0048d2b4414a002524d27959eb01b22e56bdc2c278240c8b266e0d1ffb1914002a036a7959c958252b3680092a52e21c76b9a5b64da7436d4822e,
0x6b4f50f596b18790c4449b15a88e2eb06b92407900387e21674355d71c7bb676d3dcdaabcce55e98a8204659a799dd49bab61122e568da0025257a8a8ba01550da00252e1f8803e2853cda6b76d58567575c7742d99ddce5895ea2e2e8055a4b0447fa6e03c0094b88abcce82d5756e987edda9ea9730d5431a2e58800e1f88a854a7296171fda742d9a62773d43d73ac6110435bd61002529e6b01b22e2c201,
0x50a56319005069c0fec60c4c79a66c35ec16ec601d9971e400e1f889180f42c798a20d4b92b8410db64c171dc84f0da3462eed25631900632963a1cd74c2003c009495a550df321ad9b86a345ffa81967c8d10024d94a0e56954894c847e663680094b8836aa14ac79838f756ad971e55ac0b0f44c8b1a6e99c79002521e6551b0958b941569543226e7fd96b1a040f6981e40093652e21c71ece5f6ad9db698,
0xc6699b0d7221c71edd0b66739dc44610c7394c6506c10e426a5c880024a94b87e2201ed0c3a5ddb76ab465e2d7bd23a2ced8e1ce70e843b8e50024a93652e1f8859c46564c736aa031a01ed1c830e9776cdf736729de7c8fdd18e1c36ee8022055bd30f38f92b3f3209c88003889e5347bdd365cdf00388506c1631cd9e5f77bd97368009bac67fcd10024d94b87e220d5f55983a2e0fa10892d971dc8603b4,
0x90d42346a0319c80c5d330ed99b04335d97c8dbb7b0dc996d40b0e5002729de7c2362d8e1312340094b88a86551b1caac22ef717d2c1ad2560130f6e1aa7a0a48d00252838f75697d2c22d322a1954d1ac3d122000e207c838f75f6d98b5c759c7c0024ae1f882215a5f62d59dc71edd0576d99ce771126e345ff0f596a61f676bdaa5e9bd01380d1f23b65d5f9c31f1fb21c8d73b031f00093652e222e0f8d1,
0x739ad1f00093652e21c7742d99ce773dc798b6a1697da506980f4d10c66c35ec10e426a5c790024a94b875f5534c62e809413b5aaa80c670dce284790024ae1f8803fba1e47c221c71edd0b66739dcf72362d5f5534c62e504eda80c670ca1481ce03c00a85a5f6941a61530f4d1110436108d00252e2088235cd51a794d0e51b2b08b97d2c09530d41ec9146b4880024a93652e1f888b57d54d2b4c62e0f941,
0xb662571dc8956b02c209f452b344950c5419b0d7b05bc63077db7b21e40093652e1fba1e456838f75f6d98b495221c8a8655ac1410c5809b03f35daab07b2630560024a94b871597d54d318ba02505421b1aaa82438e1d170e7c9cc86738560024d94b888b446256a1956b08b941568880c66c35ec1e758c0e5cd9e1461f3dcb35ad6f056158009b8d17fc3d704880024d94b870c4439b0d7b0439f3278cd3dc,
0x9b8d11f03da5f340e4340dabd0d800948793447ca5c390d2c92340093652e1f880c6699b0d7b079d0e4eba5ddaa60c7800f5bb5aa0ddcec928b76e996622e7c1541e40093652e205691aa11e48df69a5a61413d5aadb47b7414a9cc3d344319b0d7b043909a971580093652e1e55872b01b2098b92b255411f0319b0d7b058c0e6739e3dc6b76dec9d1234009b8d17fc3d65a981f87c0024d94b87e220e3dd5a,
0xb043d0024a9495d2222e236af339ef4e1c16c4ed809c3b0554184610024a9f4ed70e85f708d00252a66b5404c22200094a6e344887fd7d7062eeb4c24047c002460f43d0036d2dc7900252e1f881edd09ce770f5271e66e345ff6a9ce5362eeb6b5404c20f40094b871e44380ab56aa2e7394d1e40092a4d94b87236025060b449966aaa06b951db9ce3b5b32b0a0a2e85dc0360c6697c04931afd8e43d00252,
0xfc0094b875f5598ba10a66d9405c800d803443f31dc100c0092a52e1f88159678b6465f5598ba9920901185cd9ca778fdc31f0c7800bc9b8d1a1ef47fc390e834761aac9e5daf5d13c8e952c610024d94b877060299e6e0c6699b0d736ac131bcced0e7747071f000936524d2797e9c199e6e0c6699b0df35ea0368610024d94b8871c7b742d99cd161583d1f0319a66c35c618b57d49e2e10e997050180839,
0xb503134e6c03c00949689e50c80172e54576c4060024de1f88019294c02803c7900e0e3dd5ab662571dc80f45659e2d9197d00c00936528357d9197647e669b4317ba6c35db685d724410b48c3d003870f461834034ad314417d5662e84142b65c800c00e1f8800e465da28842d97203f8b87c736729f09ef71556b63900c00e1d235a0db279ce901aa9e2d66447c00252ac7b4f44c6345411a8c1cc03b272cd,
0xfc955046a30595631cd519684312c4f5721ddd4b869607f5a9a66c7d01935e5db34556ecdec31fccf9eb7bb3b15800e21315495343d17535597349e0fc00e1f888b43d4c55254ed98e20c505c89f28e3b1cd4a56843c3d00387e21678b40f0f6d972165556389f1cd5380603c00e22111bfd84be384327c539cd0f400e1d295640f722d98446f4bd0c03c0093652e217b84406735c463a729f05504a668fdbb,
0x8031b37dd89a734f2406003879ddd11845643e0ca005600387bd30776061003c9f326cb04d71580093652e200695bb473605319965058c99e6e0c66cb04d7018004b53e504c6ed1130f40094a0e8a40f4b5308093f505964f8953b001561284bd0f549324568e815956636e85f709ae6d2a40f0038803c3d9569d72a1c158015a5367353f54cc12558c03c00e1c56722d98446f4bd0c1580093787e217b89611,
0x2c00091a09954a9001354f50c298008446f4bd0c284004b5304fd704fb8d44d1550c0f0025201a46239671b255a747c8a61c03d2d8094165aa98100600387e22094ac955046a30595631db735725a10c03c0094b87e200f11a992086c041010f47c0192b4c5538e2025067c65aa0319cd7d9d4ed10f4d27976ca074dfa445977a5ec9af3cd40a601800005361f00094b87e2006721dbe369ba8856735349e5d3,
0x2f000e220e8a4c10ddcddb5a8654da03cf55d996461f25569be151e2f00054c0f03c0094a720df0899dfc9baff3303700252db5a86b08f03c00e2006db5a8ded9503cbc1f13f34e29304daa74b023a967c9d369806002528b6466b15323cda00082040d30024a936522f0461b2466b2434c47823e8a8159680a679b8319b2c135cbc00252e1e0e8a4a1b65c8299d4a5aa0504c12c22d919ac54c8f2f000954ce,
0x9cc9c721d1b6461459cd2700093652e2256ed20a814c65c99663267efdcd9966e51a160c6246d66c35c9c0024de1e0e8a4a1b65c85eca68943b9f18cb46a0751956636e27fc14c83b00252e21cd3c146c611f27266b343b0ec0093652e1ccc54cdb838a1b65c85eca68950a5662447e669b4317ba699b0d76edb5180cc002992081036c00e1e465da10b65c829a08a520981d3c330004a47c5713f2f29920810,
0x50596a80c6817b443dc844ca0b645658210459597351984b6d6a1ac9d485dc72a0ec0093652e1c9c3043f0c66e7fd9681656722d9842125649c0026cb04d70fc009378783a29286d97217b29a253943f39cc10eccc0ec00e1d413b2a0565d447d956626ddbb7085e165c8e700387db595752a05040f304e50038791976842d97209f5c90c8291195924838de0011042d2327c0094b87e215303c3ba65010e7cc,
0x83605a280f0024d94839306c90fe120d031344340020e28456003874a47c1091c1143b4fcdb6592d3046f7c97b0de9b739db6543b00252e23798e9a0310931edd01bcac9ce99406fd0e78d306a24743b00387e20068e9a00a1259f0014a5c8736d95196946c060025201a0d0ed2d4c2024fd413b1961f03d4fa0e4a12f5610f71915a3a0565598db76e85f709b6190180094b87e20bc3783ba6482404db27202,
0x43ddb44d39d01514781be44d70a83a21af59d76d1ed163415ba2e387eab50a80094b87e22739e2cf741d16a0c22042a6b1b52628a83516841598fe954702a002466960d4ac9f0a80093652e1f884b456a6482404349cecf7402fdb76f6a26c0fcc2204d736ac73bc2a1b82bd77da03cf565a05959dba6c4303c009b8d17fd1c65a05a56588406e0024de202b10f5d74c0f3d5967da05d0295a486e10c0003da6,
0x701c6d51110ec00ecbb19f2d1c63bb275320ec0094b87e21413b2a0255d40a911d515043cc827d4d999597358e0bc004913243c2a0024d94b87e212d4c13f504ec1f03d4fa0e8a5284bd0f71915a39fe816659bb7f85c3162e6cdefb7db5ce9ddd0ec7067ec2bd780f00252e1f88019c7b643b0a00f8093f50596a802a1be111590f4f9c64568e81595db5ce742770180092a4de1e99209010f4c6815d47dbb4,
0x5291f037685cd57d6910c370036d6af7b7003b005291f1a17c95fa5aa063e7810d696a63f7ea940ec009197642043000a60ec3b0012c4c9110f400e1e0575296a6f852e11e9b924431720ed946a60491a940ec007f4daa503b0024de1f880bcc10ee0575291a5a9ba838507cb81a98c47a699b266dedcd4901935e1adf146432cda7c555c84e2a5b50bc00e203b1a98cdedcd701684b10c0ec00a81f20ef7b,
0x86c3b0813a74d064d0240003b519c44196da343b0024d365bb6d46513acd0ec009378863026f3278bfc240ddcdec94648cd4dee2462f7d0ee669ba192fdb209000936520c4ca9a66c6c8d7181bb0ec00081ac1d8370024d94b87e220e8a43d8043b84625b65c77202f304372402f003874fd411f2a02982f7536d7037b0bc009497b4a12f30cbd433250043b0024de1f8884625b65c77203b0dca60bc3700388,
0x30e97715db7687b741169ce77ad22d5352373a389d6843b82400252e1c46091c8b651c111299b8d10f83deccc310e463786c09000566101b03b10d4d1390f54c430024de1f88734439de7c155d18e30f9d555e484300252536792f600c8c4e00388736729de7c8ffc66ec2c1a2f410c0092b6d6b28a90d040ec0093652e229e95bb482a05ecdfb820c6d4d72dffada5a9c1f14127d53090c10fc31998d147226,
0x45755cde12344319a66c35dbb3706db51970b0499952b7b04a00252e1f881edd05391648e739dc3d0f83409a389604430e9776ddaad026000c6ae5571100094a01400c6a71410d0340024de1c43db9ce9f8aca2d11456fd110c6a8941e3434d5697084260fc260024d94b87e20c3a5f0976dda84ba2344319a4491292bd0dec110009d684dc443001284bd0c0f40092a52e1f88091c7b651c110d10f83decfb4,
0xf92b4ba1046c6c3455d31d5ea62040980092a4d94b880984e0f43e128c6505530fd8c734f04592748e79112437de008e197bf4499a431038d9346d46ecdd03800936523043f848313443f00252e1e0130e97a71dbdfc4a12800e21291f0425713f7c8c1736a06304e003880f43e139cd4586c1284a00252e1e777477b9d68062f7d2410fafac91644e0024a93652e212748d349e6438e1ca7eafdc8cbd9f911,
0x1093f7c8c1a5a9ba80107144660d530dc0e0024a9483d0f81b118216a5ac09a4348d318fc8f9e03f0d1419d4c621d0f06c001b2103602600246098210024d949c5a5e9bd00c37c81b31aa2e45410878d35c3f9a77f0839d62f7df6a5ddc2be165ab180584ad6327c1b00252e1f8803a0d8b446742730e4349604430e9776ddaad00e002520047c10b094fcc10e4390000e918264a44e46c7b49c0e002520f49f,
0xe602a32e669ba1a3018b4f77f7502100387de77a8de779f1d106e2998821eef980a8240028e52e057fb7f9958b85c210029e95bb4820c6511f906c0065999de77adf0f8038000047c06948b62129893fb0f79de999df0f80180092b87e2233916d78bc0d00e47018f603b79dea3a680c40a27c734ac4a47c24dd19cc0f7c999df0f800c0092a9bbdc2703c00e1d9603df60bc245edc8b640edb76fdec1b4a47c,
0x85e650e80092b879cc3aa5e9cc25db44f7f62f7d0dc41b5e0e4bcc085e650e4000a94341e142cebe0dc00e1f883c13451b06c65d38435a9e6387e92365e2db5c410a96c43d7a50def750b39af47dfe178537dd52be7d9074f83400387e236d74677739cd5bc6fb5c412596c0ac0093652e1f880877bdb42fa394b51e017f9ce9ba770c5d09b3b1edf067ec2bd78210038884798b642a71fb29f3bb0bc00e1c21,
0xdfddbe369730cc550c0b0024d94b87e203a83a14b5c41016669b82e804c344d0fa5d5176dc9139d3080349f2d0b9b860480bb4ec00b068bd00b00387e21437537fdf4374f9f6d52177f90c9a26b0ba220feeb1282ddbc20b037074c4e6f73c294a75e82e0013c4d04e1380041c37afa9c2d4370013e5810b13800e21d00d04a0027cb4386b4c040b29cbd0371a13eb010c02ee60fc00e21cd0d0340002a4bcc0,
0xe1c9704928745ce9dc320024a94b87e21447e6a031a0130d1343e97a71514fa7e76f7f04b6ddb9d19ce77c2427736122b02ee8831afef512d230cad725d6f8428bc40980c400340460c80093652106d78bd16a2eb491a2d56523536380fafd344310ca699b2d41242d4aec07b0ab9b4310038874dda1382e002bfbd44c0840092b7b9d58b24864afc1200252e1e2998a634fdf9a8021722d98442bdec3902d8b,
0x1bb046887ed206c008f472b541b0024a07c1db3efe09c0b0038791cf60180e0900b06dc8b64317cac3a5a9ba82624cd00042128bf7fa96d74140505834ded8bdf4050027e4a09705800928324c9240d37b9d58b1dc16b12bf2a8050f66e0e2bdb2a3d014000de78b3e4107c169a4aa0580092827bf81d9a4aa0f416531210dc0007c1db4c1d0024a0f52fb281622e6505800e1dd173a770d000
]
private def chunks_0_0 : List Nat := c_0_0_0
private def exp_0_0 : List (Nat × (Nat × Nat)) := [
(476,0x0,0x100000000000000200000000000000),
(388,0x2600000000000000,0x1000000000000000000000000000000000000000),
(389,0x4000000000000000000000000000,0x400000000000000404000000002000400),
(391,0x1000010004000,0x90000000000000),
(36,0x10000000,0x88000040000000),
(409,0x200400000620000000000000000000000,0x1000000000000020060000000000a00000),
(410,0x600004000600000000600000000000000,0x2000000000000060000400006010000000000000),
(905,0x0,0x400040004000000000000400),
(906,0x200000000000000000000000,0x20000200000011000000000000),
(250,0x600000600000000000000,0x40006000000000000000),
(400,0x1400000000000400000000000000000000,0x800000000000004000090000000000000),
(907,0x6000600000000000000000000000,0x22000000000000000000000),
(908,0x0,0x20020000200000000000000000),
(909,0x4000130000,0x8011200000000),
(910,0x400000000000000000000000,0x1000000000000040000000010000000000),
(769,0x10000010000000001000000010001200,0x2000000),
(911,0x0,0x88000000400000),
(846,0x40000000000000000000000000000000000,0x200000000000000),
(412,0x2400000000000040e00000000000000,0xa00020000000000000000),
(94,0xc00000c00000000000000,0x40004000000000000000),
(251,0x80800000000000000,0x2000000000040400000000000000000),
(89,0x440000000001000010000000,0x2400000000000000004080000000000000),
(91,0x1000000000420000400000000010000000,0x400000000000000206000000000001000),
(371,0x440000000000000000000000,0x400000000000400004000000000000000),
(402,0x500000400000000000000000000000,0x400000000000000007000000000000400),
(79,0x400000400000000001000000000000,0x400000000000200006080010000000000),
(101,0x1000000000000000000000000200000000000000,0x0),
(112,0x400000000001000400000000,0x40000200602040284000000000001),
(116,0x1000004000400000000000004400000000,0x800000000040000000000000000000000),
(226,0x0,0x100000000016000000),
(242,0x500000000000702000000000000000,0x400000000000000004000000000000000),
(34,0x20000200000000002000000,0x20020000000c000004000000),
(243,0x1000000040400000000000001400000000,0x40000000000000200000000),
(252,0x1800000000400000000004000000000000,0x40000000000010000000000000),
(254,0x3000000000000004000000000000000000,0x40000000000000000010000000),
(394,0x4000000000000000000000020000000000000000,0x2000000000000000000000000000000000000000),
(413,0x0,0x800000000000004000000000a00000000),
(414,0x1000000000000004000000000240000000,0x800000000040000000010000000000000),
(417,0x200020020000000220000000000,0x200000000000000000000),
(444,0x100000000000202000000000000000,0x10000000000000000010001000),
(483,0x1000000000400000000000004440000000,0x2800000000040000004000000000000000),
(517,0x40004000,0x240004000400),
(541,0x1000044000500404500004000000000000,0x55000004000800000),
(607,0x1000000000000400000020000000000000,0x800000040000000400000000030000000),
(744,0x502000170000000000000000000000,0x4040000000000000000000000000),
(784,0x120000002000000000000000000000,0x10000000000000010100000000800001),
(124,0x20000000001000000000000,0x202000000004000000000),
(870,0x1000000000440000004000000000000000,0x110000001000000000000000),
(893,0x2000000000000000,0x880400200000000400000000000000000),
(900,0x42000000,0x20000010000000),
(355,0x500000000600000000000000000000,0x5050000000000010000000000000),
(392,0x100000000000000000000000000000000000,0x80000000000000000020000000000000000),
(584,0x200020220020022000000201000000000,0x200000000),
(645,0x0,0x80000202000000020000000000000000),
(641,0x18000010000000000000000000001000,0x400),
(212,0x0,0x202200020000000040000000000),
(798,0x10100000000003102000000060000000,0x10000000000000000000000a04000),
(807,0x10100000000003102000000404000000,0x400),
(249,0x500000000720000000000000000000,0x40005000000000000000),
(843,0x10001010000000100000000200,0x10011000000000011000000000000000),
(735,0x10001010100010100000000000,0x10010000010000001000000200000400),
(849,0x100000000000000000103000000000000000,0x40010010000010000000000000200000000),
(857,0x30000010000000100000000000000000,0x10000000000000200000000),
(880,0x80020000000000000000000000000000,0x2000000200000010000000000000),
(786,0x100000000000000002000000000000600,0x200000000006000000),
(901,0x0,0x100000005100),
(912,0xa0000000000,0x1000000000),
(397,0x100000000000000000000000000400,0x100030000100000001000000000800000),
(913,0x100000000000,0x2020000200000200000000000000),
(914,0x4000000,0x2000020200200000000000000000),
(767,0x100000000000000012000000000000400,0x2100120200000004000400000000),
(489,0xa000000,0x80000002020000020000000000000000),
(411,0x20200000000000000,0x20206000000000000000),
(915,0x400000,0x11001000100000),
(916,0x0,0x8000101000000010000000000000000),
(917,0x0,0x11001000105000),
(749,0x8010010000000000090000000000000,0x100000000004000000000000),
(80,0x210010000000000000000000000000,0x40004000100000009000),
(86,0x100030000002000000000000000000,0x40008000101000000020000000000000000),
(393,0x60000600000000000000,0x26000000000000000),
(416,0x40400000000000000000000000,0x420000020000000000000000000000),
(258,0x4400000000000000,0x0),
(898,0x800000040400000000000000000000000,0x40000000000000000000),
(899,0x200000002000002200000000028000000,0x80020000000000020000000000000000),
(153,0x2200000000000000000000000000,0x40022000004000000000007000),
(918,0x100000000002030000000000000400,0x80000000100100000200000000000000000),
(919,0x4,0x100020000002000000200000000000000),
(920,0x100002020020000000000000000000000,0x200000004000000000000),
(445,0x700000000000005000000000000000,0x40000000000000000000000000000000000),
(921,0x100000000000000000000000004,0x30000000100000001100000000000000),
(924,0x400000400000440000000200000000000,0x80000000000000),
(24,0x0,0xa0000000200000),
(646,0x18000010000000000010000000000000,0x100000000004000000000000),
(926,0x6000600000000000000000000000,0x20000000000000000000000),
(71,0x0,0x40000400044000000000100000),
(927,0x1000004000400000000000004400000000,0x40000000000000000000000),
(440,0x6600000000000000000,0x44000000000000000),
(928,0x200002001000000000100,0x20002000200000300000001),
(925,0x2000400000000000000000000000,0x40020400200010000000000000),
(929,0x100000000000310000000000000000,0x80000000000000000000000000000000000),
(930,0x100030000000000000000000000000,0x80000000000000000023000000000808000),
(931,0x1000000000400000004000000400000400,0xa00000000),
(933,0x100030000000000000000000000000,0x400000000600000005000000000001000),
(934,0x1400000000000000000000000000000000,0x80000000000000000400c000800004000),
(932,0x600000,0x1000000000000000040000000000000000),
(935,0xc00000000000040000000400000000000,0x4000000000004000),
(936,0x1400000000000400000000000000000000,0x800000000000000040080000000200000),
(937,0x1400000000000000000000000000000000,0x80000000000440004000c000000004001),
(939,0x400000000000000000000000,0x400000000000000006200000000000000),
(940,0x200000000000000000,0x2000000200000100000001),
(419,0x100030000000000000000000000000,0x400000000200000007200000000001000),
(941,0x0,0x10000000000000000400a0000000000000),
(942,0x200000,0x1000000000000000040080000000000000),
(944,0x100030000000000000000000000000,0x3000000000000200),
(945,0x100030000000000000000000000000,0x3000000000000400),
(948,0x100000020000200000020000000000200,0x200000000022001000100200000),
(949,0x10000000000000001000000000,0x1000000100000100000001),
(950,0x20000000000000000000000000,0x100000000000020000000080000000000),
(951,0x4000000000000000000000,0x1000000000000040000000080000000000),
(952,0x100000220002000000000000000000600,0x200000002000000800004000),
(947,0x300000020000000000000000000000000,0x200000000000000000000000000),
(614,0x4000000000000000000000,0x800000000000004000000000800000000),
(957,0x20000000000000000000000000,0x100000000000000020000000000880000),
(959,0x10000000000000000000000000,0x1000000100000102000001),
(126,0x400000000040040000000800000000,0x180000002000000000000000000000000),
(956,0x200020020000000000000000000000000,0x200000000020000000000000000),
(186,0x400000000000060000000000000000,0x400000000600000000000000004000000),
(40,0x500030006000000000000000000604,0x1000081000000000200000003704000000005000),
(82,0x20000000004000600,0x200220000000000000000000000),
(130,0x400020000004000404,0x2000000040000400040404000400001000),
(179,0x100030000000000000000000000000,0x100000000000000000200000000002000000),
(200,0x30000010000001000000000004000400,0x1000000000000000),
(336,0x40000000000000000000000000,0x800000400000000440000000000000000),
(341,0x0,0x800000000040004400000000000000000),
(425,0x400000000006002000000000000000,0x1000000000000000000000000000000000000000),
(70,0x500010004000000000000000000000,0x82800040000000000063500000000010180),
(563,0x400000000000040000020000000000400,0x2000000000000400044004000400004000),
(586,0x1c00000000000000000000000000000000,0x2000000000000000000000000000000000),
(611,0x100000100000,0x800000000044040040000010000000000),
(213,0x4000000000000000100000100444,0x2800000440004040040000200000005000),
(3,0x100000000000,0x5000000040),
(418,0x400000000400000200000000000400,0x40004000040004000000881000),
(623,0x4000000000000000100000200000,0x2800000040004440040004000000800000),
(706,0x0,0x800000400040000400000000000000000),
(734,0x100000000202002000000000000000,0x100000000004000400000400),
(904,0x1400000000000000000000000000000000,0x2800000000000004040010000000000000),
(922,0x100010000002000000000000001000,0x80000010020010000000030000000000400),
(943,0x400000000000000000000000000,0x800000000000004040000000200000000),
(958,0x0,0x800000004000004040000000000000000),
(962,0x700000200000000000000000000000,0x2000000000000000000500000000000004),
(963,0x204410100000000000000000000000,0x1000000022000c0),
(964,0x704410000000000000000000000000,0x10000400000000000000000001000000022004c0),
(966,0x700000000000000000000000000000,0x2000000000000000000700000000000004),
(967,0x204410100000000000000000000014,0x1000010020000c0),
(968,0x14,0x201400000000),
(11,0x704410000000000000000000000005,0x10000400000000000000000001000050020000c0),
(47,0x704410000000000000000000000005,0x10000400000000000000000001001010020000c0),
(174,0x30000000000001000000000200000000,0x2000000),
(8,0x100410000000000000000000000000,0x1000042800000000000004040700000000000000),
(780,0x410000000000000000200000000,0x2800200000000004000500001002000000),
(800,0x704000000400400000004200000000,0x100001000000001040080020000c0),
(969,0x4400000000000000000200000000,0x2000400000000004000600000002000000),
(816,0x300414000000040000000200000000,0x1000042800000000000004000700001002000000),
(214,0x44,0x4004400040000000080000000000),
(953,0x700000000000001000000000000000,0x1000040000000000000000000000000000000000),
(965,0x40000000054,0x5000),
(970,0x30200010000000440000000200000000,0x100008002080080),
(961,0x500010000000000000000000000000,0x400000000000000000700000000000010),
(189,0x700010000000000000000000000004,0x400000004000600001400000000),
(375,0x700050000000400000000000000044,0x1000000010000000000000000700080400005000),
(654,0x2000040040000000000000000000000000,0x4040000000000000000),
(33,0x400000000000000,0x1000004040000000004010080040000400),
(971,0x0,0x20001400000000),
(192,0x1400000400000000000020000000000000,0x0),
(595,0x104000500000,0x120010c2000000),
(810,0x1000000400440000000022000000000000,0x400000000000000004000000000000000),
(972,0x4000,0x20000808000),
(973,0x700000400000000000000000000000,0x300000000000004),
(9,0x0,0x80a000),
(16,0x400104000500000,0x40044000040011011000000000),
(161,0x4000400000,0x40044004040000001000020000),
(976,0x84,0x1100000000),
(977,0x0,0x10101100000000),
(679,0x3000000000000000400000000010000000,0x400000010001000000000),
(90,0x400000000400021004110000000,0x400040010001000080000),
(147,0x400000000000000000000000000,0x2000000000000400000001000000000000),
(204,0x100000000000,0x40044040040000010000010000),
(104,0x1000000400404400000000000010000000,0x2000000000000040040000000000004000),
(978,0x50500000000000000000000000,0x400000000040000000000000000000000),
(979,0x400400000601000000000000,0x400000000000040004080010000000000),
(980,0x0,0x40044040040000010000010000),
(981,0x700000400000404000000000000000,0x1000000004000400),
(982,0x400000000000000000000000,0x400000000000000004400000000000000),
(785,0x1000000000000004400000004040000000,0x4000000000004000),
(674,0x1000000400040000000000000000000000,0x4000000000004000),
(695,0x3000200050000000000000000000000000,0x10010000010c000000000080),
(20,0x0,0x82000200020000),
(984,0x0,0x8000010010101000010000000000000),
(985,0x0,0x10010000100000000000000000),
(530,0x1100001000000000000,0x1000001100000000010000),
(689,0x3000000000000004000000001000000000,0x10000000),
(629,0x1000004400000400000000000000000000,0x2000000000000004000000000200000100),
(59,0x0,0x88004000000000),
(986,0x100001000000000000000000000,0x100000008000000000000),
(987,0x2000000000000000000000,0x200000000000200000004000000000000),
(731,0x80000020000000002001000000000110,0x100000000000000000284000000000000),
(988,0x1800000000000000000000000000000200,0x2400000000040000404000000000000000),
(459,0x1000000000000000000000000000000000,0x2000000000040004404000000000000000),
(634,0x1800000000000000000010000000000000,0x2400000000000000004004000000000000),
(248,0xc00c00000000000000,0x44000000000000000),
(390,0x1100000000000000,0x0),
(78,0x40040000000000600000000000000,0x400000000000000044000000000809000),
(376,0x1000000400400000400000000014000000,0x4000000000004004005000001000),
(396,0x1800000000000000000010000000000000,0x2000000000000000004004000000000000),
(415,0x1000000000000000,0x4400000000000000),
(648,0x20000010000000100000000010000004,0x1001000100004000000000),
(484,0x1000005500000000000000000000000000,0x50000000000000000000000),
(293,0x8000800000000000000000000000,0x800800001010002000000),
(97,0x20000000000080080000800220000000000,0x800000020000000200000),
(206,0x21000000000c80008000000000400000000,0x80004c080040080000000110000000000),
(281,0x4000000000400000000000000,0x2020000400001100044100200000800000),
(297,0x10000000000000000000000000,0x10000000000000010000000000880000),
(172,0x20000000000000000000000000000000000,0x80000800000000082000000),
(269,0x9000090000000000000000000000,0x100900000000000000000000000),
(314,0x100000104000,0x808200),
(324,0x30000010000000000000000000004000,0x10000000000000),
(19,0x200000,0x4040000000040011000000100000),
(167,0x1000001000450400000000000000000000,0x1008008000010100c2000000),
(111,0x1000000000440400000000000000000000,0x880800800000000082000000),
(357,0x1000000000000000,0x8000001000000000000000808000000),
(399,0x8000000000100001080000000008000,0x100000000000080),
(543,0x20000010000001000000009000100000,0x800000),
(550,0x20000010000000000000109000100000,0x10000000000000200800000),
(6,0x100000100000,0x808200),
(137,0x80000000000000009000100400,0x800800800004000000800000),
(102,0x400000000000000,0x40400000000040080200000800000),
(539,0x30000010000000000000000010000000,0x10000000000000000000000),
(565,0x0,0x2000000000000400000005000000000000),
(577,0x400040004000400000080000000000000,0x1000000400000000040000000000000000),
(590,0x1000000000000000,0x8000100010000000000000000000000),
(677,0x100010000000000000000000008000,0x40004000007000000000001000),
(686,0x30000000000000000000000000000000,0x8000100010000000000000000000000),
(690,0x0,0x400000040000000004400000000000000),
(699,0x400000404000000000000000000010000,0x40004000000011001000080000),
(114,0x90000000000000000040000000,0x10800900004000000000000),
(264,0x400400400000000000000,0x1000000004000000000000000000000000),
(310,0x100000,0x1800000004040000040000000000000000),
(328,0x400300014000000440000000000000000,0x1000041800000000040000000700001000000000),
(361,0x40004000000000000000000000000,0x400000000000400004001000000000000),
(714,0x40400000000000000000000000,0x400000000000000006000000000001400),
(715,0x300070100000000000000000000000,0x400000000400000000000000000000000),
(658,0x2800004000000060000000400000000000,0x400000000060002000200000200000040),
(486,0x300070000000000000000000000000,0x400000000440000000000000000000000),
(687,0x30000010000000000000001000000000,0x8000000010000000000000000000000),
(754,0x2000000000000000400000000000000000,0x40000000040000000008000000000),
(136,0x3000000000000000000000000000000600,0x800000000440400000004000000000000),
(732,0x400000000000000000000000,0x2000000000000400000001000000000000),
(795,0x20000010000000101000000000000000,0x10010000000000200000000),
(821,0x2000000044000040000000080000000000,0x30000000),
(839,0x28000010000000000010000000000000,0x100000000104000000000080),
(782,0x8400,0x100000000000),
(841,0x100000000000103000000000000000,0x80018000001000000000000000000000000),
(858,0x0,0x110000100010000000000000),
(862,0x100000000000103000000000000000,0x40018000001000000000000000000000000),
(863,0x400000400000040000400600000000000,0x2000000000000000000000000000000000),
(875,0x400000400000000000000000000000000,0x40000000040004000000000004000),
(975,0x1b0100030000000002000000000000000,0x4000000000000),
(739,0x8000000000200000200000000000c100,0x444000000000000000000000000000),
(289,0x20000000000000000000000000,0x44000000060000008c000000000000),
(989,0x6000000,0x110000001000000000000000),
(990,0x111000000000000000000000004,0x10000000000000000100000000000000),
(370,0x200050000000000000000000000000,0x808000000000000050000000000080000),
(867,0x2020200050000000100000000010000000,0x800000000040000000000000000000000),
(991,0x300050000000000000000000000000,0x1000000000000000000000044000000000001000),
(479,0x0,0x100000000000001000000000000000),
(992,0x28000010000000000000000000000000,0x10000000000000000000),
(832,0x10000000000000020000008000,0x10000000000010001000000000000000),
(451,0x8080,0x100000001100000000000000),
(993,0x2000000000000000000000000000000000,0x800040400040000040000000000000000),
(598,0x2800300050000000000000000000000000,0x40000000000000700000000000000),
(955,0x2000300010000000040000000000000000,0x1000040000000000000000000000000000),
(478,0x0,0x400400000000000000400000000000000),
(472,0x200,0xc00000000440000404000000000000000),
(994,0x3000000000000000000000000000000000,0x800000400040000000000000000000000),
(127,0x0,0x400000040040000400000000000000000),
(372,0x20000110000000100000000020200000,0x10000000000000000000000000000000),
(462,0x500000400000000000000000000000,0x410010000001000005000000000000400),
(43,0x0,0x40c00000000),
(52,0x100002000000000000000000200000600,0x200010000000000000),
(76,0x20010010010000100000100010000000,0x10000001000000000000000000000000),
(50,0x800000000400000004000000000000500,0x400000000000001),
(65,0x400000000000000000000000,0x1000000000000000000400000000000081),
(1,0x20100110400000100000000000000000,0x410000040000000001000000000000000),
(22,0xc00000000004000000000000000000000,0x1000000040000000000010000000000000),
(27,0x20010000000000100000000000000000,0x8000001000000000000200020000000),
(23,0x244000500000000000000000000000,0x1000000000000c0),
(81,0x1000100000000000000000000000,0x200000044000000000000000000000),
(83,0x44000500000000000000000000000,0x400440000001000000000000c0),
(93,0x30000000000000000000000000000000,0x200040045000000000000000000000),
(107,0x330100010000000000000000000000000,0x0),
(121,0x330100000000000000000000000000000,0x110010000000000000000000000),
(98,0x400004000000004040000000000000000,0x1000000101010000000000000000),
(154,0x228130000000000000000000000000000,0x100000000000002000000000200000000),
(163,0xc00004000400000000000400000000000,0x1000000000000000000000000000000000),
(173,0x880466000000000006000000000000000,0x400000000000),
(176,0x830566000000000007000000000000000,0x200050000002000000400000000000),
(139,0x30000000000000000000004200000000,0x10100100000000000000000000),
(182,0x500000000002007000000000000000,0x1000040000000000000000000500000000000000),
(184,0x0,0x180000000000002000200000200000040),
(205,0x30000000000000000000000000000000,0x8000000000001000000000200000000),
(181,0x330100200000000000000000000000000,0x10010000000000000000000000),
(215,0x20310010000000000000000000000000,0x2000080010400000000001400000000000000000),
(231,0x300000000000000000000000200000000,0x2200000000000000000),
(253,0x180000000000000002000000000004000,0x200000000040000000),
(255,0x300000000000000000000000000000000,0x80000000000002000000000200000000),
(106,0x20100100010000003000000000000000,0x80008000010000001000000000000000000),
(129,0x300000000000002000000000200000000,0x200000000000000000),
(238,0x20100000000000003000000000000000,0x80008000010000001000000000200000000),
(256,0x300000000000002000000001000000000,0x200000000000000000),
(257,0x328100010000000000000000000000000,0x100000000000080),
(63,0xf28144000000002007000000000000000,0x20000810000000000000012005004010000000c0),
(119,0x300101000000002003000000000000000,0x8000000000000000000000000000000),
(15,0x300000000000000004000000000000000,0x800400000040000200000000200000000),
(29,0x400004400000000000000000000000010,0x40000000400000000070000000),
(31,0x100000000000301000000000000000,0x40000000000000000000000000000000000),
(144,0x188506030000000000000000000000000,0x10000000000000000005000000000000c0),
(151,0x0,0x8000000000001010000000200000000),
(223,0x110102000000001300000000040000000,0x1000000000004000),
(125,0x30000000000000000000000000000000,0x800200000000000500000000010000000),
(122,0x0,0x10100000001000000000000000),
(224,0x200000000,0x3000200000000004000500000002000000),
(152,0x405,0x40004000004000000000000000),
(318,0x4000000000000000,0x800000400040000000000000000000000),
(319,0x200720020000004200000000000000000,0x1000040100010100000000001200000200000040),
(141,0x30000010000000000000000000000000,0x800200000040000000000000000000000),
(225,0x0,0x3800200000040004000500000000000000),
(25,0x400004000400000000000000000000000,0x400000000000001),
(115,0x30100120000000000000000000000000,0x2000000200000000000001),
(195,0x0,0x1000002000004000200000004000000000000000),
(69,0x300100010000000000000000000000000,0x1000000100000000000001),
(292,0x100030000000000000000000000000,0x1000002000004000000000004400000000000000),
(358,0x30000010000000000000000000000000,0x100000000000000000000000000),
(364,0x1000000000000000000000,0x8000100000000001000000020008000),
(233,0x10101000000000000000000000,0x244000000000000000000000000000),
(320,0x4000000000000000,0x800000400000000000000000020000000),
(379,0x10000000000000000020000000,0x1000000100000002000001),
(384,0x200500030004000000000000020000000,0x40000000000000700000000000081),
(395,0x400,0x20000020000000),
(398,0x1400000000000000004000000000000000,0x800000000000000000010000020000000),
(429,0x30001000100000000000000020000000,0x10000000000000000000000000),
(420,0x30000100000000000000000020000000,0x10000000000000000000000000),
(197,0x300000200000000000000000020000000,0x0),
(177,0x1000100020440000004000000000000000,0x40000000000200000002000000000000000),
(456,0x100000000000002000000000000000,0x30000000000000000010001000),
(452,0x100000000000001000000000000000,0x40000000030000000000000000010000000),
(68,0x4000000000000000000000,0x800040000000004000400000000000080),
(453,0x200002200000000000000000020000000,0x200000000000001),
(347,0x10505000000000000000000000,0x44000000000000000000000000000),
(356,0x20000000000000000000000000,0x446004000000000000000000000000),
(185,0x200020020000000000000000000000000,0x2020000000400000000),
(235,0x200000000000000000000000020000000,0x464400000000000200000000000001),
(378,0x200020020000000000000000000000000,0x800400004000000000000000000000000),
(447,0x206000000000000000,0x2000000100420200000000000600000000000000),
(0,0x400100000400000000000000000000004,0x1000040000000040000000000700000000000000),
(7,0x2400000000000000000000000000000000,0x0),
(12,0xc00000000004400000000000000000000,0x2000000000000000000000000000000000),
(148,0x10000000000000000020000000,0x1000000100000000000001),
(209,0x1400100010000000004000000000000000,0x800000000000000003000000020000000),
(239,0x10000000000000000000000000,0x1000000000000600),
(169,0x0,0x20200000002020000000000200000),
(211,0x10000010100000000000000404000000,0x100000000000000000020000000),
(162,0x200500210005000000000000020000000,0x2800040000000000000700000000000001),
(131,0x4000000000000000000000,0x800040000000044000000000000000000),
(227,0x400000000004040000000000000000,0x80000200000000000000000000200000),
(44,0x40040000000000000000000000,0x400000000c0000000000),
(110,0x200000000000000000000000,0x100000000000000000200000000000081),
(134,0x180000000200000000000000000000000,0x200000010000000000000),
(159,0x100002000200002000000000000000000,0x200000002000001),
(171,0x100000300000000000000000000000,0x3000000000000200),
(207,0x1000100000000000000020000000,0x10000000000100000000000001),
(240,0x200000000000000000000000,0x200000000000200000200000000000001),
(277,0x100000000000000000000000,0x10000000000000000100000000000081),
(92,0x1030500000040504000000000020000000,0x808000410000202000000000000000000),
(18,0x300000000200000000000000000000000,0x20000202000010000000000000),
(229,0x0,0x2000080000200000000000045000000000000000),
(39,0x0,0x2000004000400000004000000000000000),
(157,0x484,0x11000000000001000000000000000),
(286,0x100000000020000000000000000000,0x110030000000000000000000000800000),
(246,0x440000004000000000000000000000,0x100000000000000000200000000000081),
(133,0x100000000200000000000000020000000,0x200000210000002000001),
(342,0x30000000000000000000000000000000,0x8000100000000000000000020000000),
(348,0x30000000000000000000000200000000,0x110000000000000000000000000),
(349,0x338100000000000000000000000000000,0x2000000000200000000),
(222,0x10000010100001000000000000000000,0x100000000000000000002200000),
(53,0x530140000304002004000008000000000,0x800200004001000000114000000000001),
(120,0x500000000002005000000000000000,0x1000040000000000000000000500000000000000),
(135,0x330100000000002000000000000000000,0x110000000000000000000000000),
(140,0x18700000102400000000000000000000,0x200000010000000000010000000000000),
(96,0x100000000000002002000000400000400,0x200000000000000000),
(123,0x400100000440000000000000000000004,0x1000040000000000000000000700000000000000),
(165,0x20020000000000000000000000,0x400004400000000000000000000000),
(175,0x30000010000000000000000000000000,0x1000000000200000000),
(210,0x300000000000002004000000000000000,0x800400000040000200000000000000000),
(218,0x300000000000002004000000000000000,0x800400000040000000000000000000000),
(85,0x0,0x100400004400000000200000000000081),
(41,0x2000002000000000000000000000,0x400400400000000000000000000000),
(58,0x390300000000400005000000000000000,0x40020400000000000000600000000000000),
(66,0x180020000000000002000000000004000,0x10000000000000),
(67,0x330100200000000000000000000000000,0x8000000000000000000000000000000),
(37,0x320300010000000000000000000000000,0x2000080000400000000001400100000000000080),
(14,0x2004200,0x10000000000000),
(2,0x400100000000000000000000000000004,0x1000042000004000000000000700000000000000),
(5,0x400104000400004000000000000000004,0x1000040800400000000000000700000000000000),
(13,0x4400000000000000000,0x1000000000400000000000000000000000000000),
(46,0x100020000000000000000000000004,0x100420400400000003300000000000000),
(42,0x120000000000000000000000000004,0x40100000020000002002300004000000080),
(77,0x50050000000000000000000000,0x400000000000000000000000),
(17,0x4000000580004000000004046000000000000000,0x1000000000002000000002000000000000000000),
(32,0x400004000000004040000004040000000,0x2000000000022000000000000000),
(45,0x40040000000000000000000000,0x400000100000000012000000),
(49,0x4000000580004000002004044000000000000000,0x10000000000020200000020002000000000000c0),
(51,0x0,0x20200000002000000000000000),
(28,0x14,0x200034000000),
(21,0x180000000202000000000000000000000,0x2000000000000c0),
(4,0x400104000000000000000000000000004,0x1000042800400000000002000700000000000000),
(10,0x2000014,0x200030000000),
(26,0x400000400000000000020200000000005,0x3000000000404000400000000004000000)
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem chk_0_0 : blockCheck 10 10 1023 127 1074 63 0x3000000000000ba00000000005ffc0000000000bff8010000010001000410400410400000002588580100209110010000009180080018000580018b811080040248000010820000a308100200000a2082000011101dcc010554001000111d9c014010010c119011d8025100413264000000000400000514000000000000220000200400034c00448080000000600e000400000004000000002e000213284d10000000000000000000000000000000440040400004000040044004004004000400004004204000020061820821feee6ebeec010490370000820020ea62cebeec00000000001010000011854694000000011010000000001000301245082e02240cc8089008800000a7ff747747010000820af7ff77707028a280a8277777c77702082a82cb77f77777011111182cb2cb2cb2cba18e28a1dfbbbb82226022259640499659ea96590596c96496ffeeffeeeffe000000000000000200008000000000000002000000000000000208000000000000000000000000200000000280000000000a8a28a28e28e28a000ea842aa8af2737332e357404772c477677767664244200c0013530000667344000040704000000063372f30600506443b3c0e807504440073bee003770400043734000377040003fffffbe3fcf9fd6f1a82c 0x0 F_0 known_0_0 chunks_0_0 exp_0_0 = true := by decide +kernel
private def known_0_1 : List (Nat × Nat) := exp_0_0.map Prod.snd

private def c_0_1_0 : List Nat := [
0x1090f8001ed3a292e1143d000cb88c106376210c4b4c2a87b61e000400d7d2e33674c97a1d8004289b46443a0007bc1984b4bd0e4001e43d09b61c0003e8cb50211620a6f4eba614de564d5bf24688e9c68ad29a54c1988552a555c29bb108825c1a0e426861341e830ed3cb1351706000fa32e70660c56219214678c495a70600196b223bc61d09be70006851ca3e86c82e1c344036f9d3391d02c73530a610007be1ba94038f9d0a11d3d07352fc38,
0x87c760421bd230814c180306484d0c268606d3dbfc410006f2043fd20878e200003e87b5ffa3515a1f9bf9040dc78c62aca1c43adfe0fd62e72e1f80065ccfe0020f42660c3f2a31c43dc7d0847fe000fa310208e9c56c0846a8ea1f1ed3a30f5f63fc49c39cdb3fb7ae211880003e8320f1a0f6208d456bfd3790f8f69d175cff0739b6832fedeb884620001d723b75c000fa3ff6202b60423a87d0f5880007fa6f21f1ed3a2fd9f6310620000aa954,
0x6200cc69b5187281507b3c64e6442f23551a1b80616b3fa725880003de7c597135666c9d9e44075ac41c695487c619f69d81086f5078fa40a1f8690030648d5069900428d97b9fd38e15cb8b100007b58820587ec40001ef37a745883fc42839cdb3fb444349880008827b5d69d175cfd9f624775a000fa20500681d068213fb108820ad1248e9d6c3c84439cddbc24586b1d680065d0e8640c541e99d530084d101df4189364419ddc42000cb9c6954,
0x7fe1c1f69d1400fed1b0100649783800087e6ed163032366b221800800ffdf69d17f6ff0db0700e0000fa07e04499e210003de7d1f633f46c83c380c81a44111107174e8c03800075cfd9f624787e001c695487c760421bc09b101052ec45846cd619b2cebb0001ef3e8cb8c33ed41e3e83f0c81a48d51d104320070d5071538bb01e25b4bc6f8192365d8000fa1675d81c0d7a30500e9d760003e8cb4c8b3346a4d41135175a000f7b2d41282cd043b,
0x3de588f42144dabb11d02c04c9818800035428108a5d37ebb00032e17c619f6a0f1f41f864235474640502604ba0c9d18be000cb88c44145846cc18364268613420d69e6b133b030fc2f8001f13e90e0b131004881d06bad64ecf19343926b1091aa3a3541c1c69543b02105f22c60646cd60700007bcf8b2e67e641f6a0f1f4349ffaec37a309029710648d97b9c70227f45f0215d22f8001f13f48013204d0810f8b88c27fe000f7b2e3db10e00190,
0x17c7641988540a980de9291448d51d191140c9d9e326872588f420e4280702dc317d060d881ed3b0554a78f737627d56070000c40aa94f376211a63fb6200021e9d17f8939fd9b6108f5d8800065c4d49333364ecf1933108742f8f6bff41e99e224457d0624d93bb8008d4514424ba8242343b17c000833bb776001971863070fc8c1bb88a0010c26869f110001ef3e81f8642354748000e0a04c0975d31bf4b8af4403ff000e34aa1d81082f85f000,
0x62e0021f9bb45846cd93bd77a00196a3547464593b3c64d119f4400364fb1161bb7d8001973102c50e49a9267fe28107a6030c00d06c4388c00196b2e71ac40b13d746a8e8c8b27678c9a1c93524cffcaa0a041e211301860060c981c450007d1970ad0fc83cc340529c758dcbfd7ae000f79f465c7a107214307041880ad058815301bd061058933fd3b2c40001ef3e88d51d05b8628d923c2235f03d110d2620000f69d53b04945f0003decb597070,
0x65acb8c33ed41f04207bfc1a46d9111e82c41f869a3524c644c81d6372938b00003decba1fc1037674473a2c236814d93bf79260cd043b41cebcb108226a4999983064e9759e04617c000fa32e0e075c5f4457d82b46e3102c41fa2120f4ce82cc306e87ec5c380003dec71dec0088c1f8161622c08143e8dc3a28d86e0003e27d10a2673d008837162416c5dfe0eb8326d8881a55d00459f1aa0ee8956541637b118001b88206ec7390024472ceb317,
0x3b63ec9f2643767890c97a87098051235474070d4aac17c000f79d7817040eac1724a7a56e97a3d01c0003240e09bceb83017c7b4ea94e0600005f38d1b853a028be0007d1968303ac6e5303fd3602b508a3510064593b3c64c974232004b8e98180003de7d196b2e30cfb507c1081eff0694191b88d4c899064e8d99e32635e888f41621a64d4933ff1b8000f79f465cf5c160ac40a8d8de98982c53d089aa1b8000fa0be2c10011a8ad1b82f8001ef,
0x3de9bd2ec3862e1f8bd3483764609f0d210a5512e80065cd20833f631291da40003de349fdb480007bd96a353220718813e3762106e3fb62e000fa1bc10aaf50d1b0620000f79f465a975882354746440e3173764f8de08557a868d825d0007bd970dc2c0641fd8d346c4d4190a04c0c5c001ef058289303100004987d8854ba000f79f465c8d46e1907f6ff11b0d235e5e9111e82c0001a4106772370001ef65c7b43826f3b05509a0f706634c42989,
0x26e414d8bef2b8c8991ba9340c6d92bc4412d901220717c000fa1bc06c859069b035aff47f1d64de2149e94d7dec88ef1dc4d02f8001f465a5fd38830807085f991a4de6f5021b17de815910338664f4180003de7d196b2e7cee0cd8bef7f05651f03063461e19a0f42660c5f25d36d040e8a6f40ac5c160300007d21fbfb7f9064db3488348a0d81aa26a444ec9ad4de834eb0361f66d8001bc8164f9378846900012ec0b82105da417a5ba7a12e800,
0x36c744db0003de7d196ac153e0b1bf981428089921e8412cf0b11a0877100a080065c484c19416ba7b4728e500083909a683d1110ee37f644a54b139405078d2e25d00039c7294b4582107280065cfb5f419031aae0908003decb8d63883a2b041637f41f110ef1832b2fa0d90e50007c4fa32e4e29c0bf1d726f0152e92629c39c910fd3602cc72a1640e8348112139c71455a0538c73cb58b3000759adbfd6e0974001f13e8cb8d08be4e29c0bf1d7,
0x354210691bd64e8787d205546cf0de00306416c8e20d5ee8d8e10574105c4109c73fa2f8000853b28b5f03da4ba00197106230624ddbf648e6d8001ef65acb8c320f4260b0c220537a2f842955376211fd8e50007bcfa32d26b0f8c51bc43ca64d801c57a2f8001ef3e8cb59711920e6285f10c22c6c4599bc06c859069b03546b5fea3a1fc759379d9620974ef15964e3949d9373b0504db38d30c83c1601c1a4a554cbca3b8999321e83c65e859800,
0x282745fe41917c000f7b2e43c844fb18667e79df42354286c81622540a744d900065a4717ba0506600c9aa0d3146b5168e51ca00196b2e634610c3213620000f7b221ca0b10a1e83ce5887280046a3959fa1e1ca000de9d1294ff075af7000cb597235474640d53e845a61907a133bc610acb2464ecf1931c24150ec7294a5466f4728000b63acb13fc3c66ec931271c4394001ef3e2cb59738d1ca6191aa3a41e84cc81de3085659225d26a5505f18a,
0x17c00196b10644c90ac9603daff20c8eb260628d5327364cf0de11c5ee70902a061565800032e71a538c31d541e84dfe4192c0815301bd05f0591b21e3126a8a79600007bc160822c0580001d6372ff5b82250007bcf89f465acb9378be3da761c69542683dced8853b20cd2e9894d09908e22d40aa54ef1843c46c0d69bd804565923fd41a55592b3c6e40901a9bb64e82d5636e0bd0e0bd0be000cb4db0be620c88ac8e53782149a98a64e6c8d523a,
0x3206a91a9411ca000f79f465abdde11bb3a2521162053780d99fa0d358c0c162143d079dc1a24634611b51b0430dbceb1dc4d0dbc001f465ce34c1bed41c84d0c1e82c0bdcdd9482368b0de03641a6b181b174de9a2220856fe5519f9e7706770820a8518634ad356078f252f1a02c000191162706001feb7067e000eba2580a5398b80065cfd91da47312bdc001ef3cc77cbd1541041e94aa5d4de75e029252c00005f1d78208949316036d014f694e,
0x7de5719132375304d8d8be0007d19738d62e54937c03282c89919de7dcc6c829b12c057083325312d14bab1f2c0000fa3ef2b2414d5c38474e1dc30314ce9ad4a82b0d20812f9410007bcfa32e2fcc41913ef2b2810829ab7e46f4eba3a71a9bdf69867a083e1c02c0565894ab850f497d330691ca000f79f4218458d88be2c07b473b6f620fb5fe322376744aca051ca9bceba25370498911271046c0de21117c00196b2e1ca0ccde135314fa1939b2,
0x31a580001f13e8414d8bf8350c8cae1a064b04d04a0a63a090cea07204d913937d4b60f01e95417c000f89f44e0fcceb905362fe0d4322646ea4ef15c6369a4d0325412d9012207166000f79f465acb91f0b317c9c53817e7e675d12b1780a414931ed362bdce8a05104581913242c4fbcac9e84289b81602e46a8e903a0d0b62ac9837a238628d5327860cf0e285b0007d1969844309a4f008b2528b6051b02c0000fa0be342394b01ed7e2745021b1,
0x3548d0c536f752c69fc15d22c684b000065c60d0c1c53ae415fc3226362f9b78004de9a04294d7f0c88eeb1b17c714001f465c715913f8408458829b23aee34a926f8070e1c1a6e2b26851a25d29a550d80a8100210b011851860cb00006f66aca0a344dc00196b1a636611b52187f42f8eba6f4d0776033f822c6c8a940338adecd5941468714001f42b26851a28e4ba534b01b038a000f69d17e26c80032e2a5104aa403378210ec4377d24608dbcf,
0x58a979c283c412a4c1d0f50007c4cfa091825ccb80f51ea000f79f465c8108b10537a75db7c384c2394acc1d3566191d20f0580ad4ab854be72434a6a2c0000ee9de4d0394001f465c6c5fc1a86f857191ba9636c41f6986826545099de0b6000fa32e86a0c02d9602fc9c4729b17f06a0ae322646ea58db107da61a09951426778180003e88108b10537a75d37b6f4c23948c9bc10a858a69b01ca0020191a6de000fa32d1665808c90726e6f10b1b0,
0x31c984002602906ec422f73da76c92a600006f042b3f24c771300002326f19f9e01f1034ee2684be000f79f13e8cb59717e2c06c42db7c47cc698db107da6188c90781c83d099bc3148599f95b2dec75c010c3bc3d4eb9d682103e06c1723c348f01d55baad149bfc3d06f41d17a205071048243bc000f7b2e4de2147c13b3b8348421d84c83e8f18f53a68d4c801c2d8ab4190f50007bc160264c074c001ef8705e87137a56074dfe0f557a0711a82c,
0x4309a11a23e51cfea1b82402e714c715b63afa9301543c02157c01700077c4222c4c00008c9bc10a7147c3703b8714001f4362df18d31b6d6da907213430981fc0be3ae775340be0008f92fa603ae894931e067efe60b260000cb537a68888980ee9597de430f42613782159f9353ce628adb1d57a7b4db2f71ce745e12da38200dbfa06886980001772a85e81e0327ac814d036657a000fa32d2906ec422f73da76cbb9541ee40cf00a767ea3d463f0,
0x65cc698dc3330e83d0998320c460dda150e02cceba6f1083dc9d8d317c8108b1bd364dbca64388305e8ed9e24c81c0001f4362fe0d43237ce570a8c1317c0007c9057cefe0598003de7d11f1b63da5443826f1085507b8d33b6990f117a870e6cd89773a66a51d0700007d1970174e29c0bf1d716641512b1780a6c49337c634dad0c26911652094c141de40c0b8003e27d1969de17c8108b10537a6c8ebb6f71a549378e54dcdf0bb959636dadb51a1,
0x1082f90cc0f1ee428f69db2ee990d49d34743d40032d3782150d40d216628ada3763a3d47a80065a75d378b33da2f89f1bc10a8689e90b7ce629f79592b68dd8e8f5166000dd8847f62f8001ef2a25ddf3c387de564598d310a5e89f07d1a46ed1d10a4326a45980065a550858846906289f21a2b68dd8e8f5166000fa32d65c1c1911586f9074c89b17128d51ca0422c414d09bd7e46acebbb76de9bca09ae870e19c214941a60dc520e0e0000f7b2d,
0x3da76cc4a643c42cce982c87038d029106f4748d2a5e46e03cc8be15d06a40895a558d40cc01839ab98fe97116a3d40032d46a8e8c89a92d82cc001bc10a8dd0d1b30e0000f79f43af02d9fa377fa3b1f1b7a3a60b015a004b89799b05b0007bcf89f465a05cbfa710e0580d885b6f88f98d31b86661df6a0f81c2cc7cbe77de5647aa6f81705e0840d81e3496e9e82f47b5fe41e1d6758f0110560de88f29337a5a20e31d0480e9048170003d49f1bb,
0x3be76c8185b000cb42da714e05fdf99d7232cfc82c2d0b600196b2e0b660d09a184be61c2d8003de7c4fa32d65c4188c13736c624dd97f30e7b50aa0f1660b09e9b185816d02b804de7483808446eff47d991666f858f8ec352d148837a2b4ab0d2a5e330ba007811030b99799fd16c16c0010570875d3793d000cb8bf3107da61938a0f1ea8108b1bd3a5091b7b3f7ce3d4001ef3e27d196b2e3630ae163800b69bc3811927c3ecdd88417c3dc85219,
0x4207044080065a3d4bf99146a580780f000108dfe90c22c3a0d08003de7d0e91bc4086c615c2c40a3a01611141e851338e63d03c07800065c4188c189376adcb00001e0c70af95c2c27997bbdd3763c0001ed77a5700032e24a5849a1e2312ea8a080065c60d0c44477875e029b920449c7808a24a3c0001f467e748de20445a6c4d9c2c1ea000fa32d634c6c7a85b3090cd0c33f3a4810d8c2b8590b48e22d2906ccadb1d338829061c46c82517ba72,
0x467a1049fd3410ece40e763857cae1610644d0a09891c6c7d653450ecc797804708e000f79f165c60e039062306d9a42b453e624dd9ed1ee864f11a95c0d287605e6165c05c0e70007bcf89f465acb8c71a13a4810d8bef8570b1028e8366444730f04e29c0bf9d780a6e49737845a4089118939c39c8c0f71de48040980568a7c451df6989960a82e40e204001f465c39c9292010260d0c28c3be29d1895a6ac39c001ef63857dd8b451542058f206,
0x1ba69507a145d06198e15f1581b4380767c4ff1181bb0ac8c8380003da798b08760004a8d4a283770409f26f0e01c0001ef3e8cb59708120e42cbf9914e28d423c237faf848611636e3b0d8a1c42244217c2c1a6d442f0dd34a625bd20f42808904c3b0ec60e0391836c6ed0a9a92b506d5e0843be9bd49c0500a3f57219b08e000f7b1c2be570b0c283d2798f10f70ec000f79f465c74a059bc4089bc7d9b17df0ae1620505800dbfa0f42881c11444,
0x65c0c0c1b6b3228e4b0047000cb509987478da8c528e060000180173dc11c2d88120a1c0eba7002e000fa1b13510b040800408414de9d76de394380007f08108b1d284816c001ef3e8cb59723e0b6c899215831411cbf2711ea6451a8703a46f1021b18570b1029b305883d0a26730c7a01131c2be824560af3410ec81914312c7da2b1e1027b4f116108e001fe1bb464f88cc2f0102000f79f13e8cba11bfd7c26848b1b71d842cd8a112210b069b51,
0xecf91f30320baa483b0003de7c5969d80ecf990a285058035492870386ed1cc2631469d200760007c5f53e43da760b0a8501aa1c1a84c40e130001f47281a5e5020858835058da00673596262656cd99425e678c986d0003e8cb82398364884d464447f41a41037f85882c6d1cd65898995b366509799e32615e000fa1062306ec422157a2530d49a68125681019e4122040032d31c1440995941282c34b5f39a475313a658a2148c8fb1c61c00032d,
0x15e000fa32d22c1311f33f2fe6443835039a4747187641e99c1102301882546b5f662988260003de7d01602b0ec2043b0003de7d19682c05698998a9231cb147d8850ec000278662b21c0001ef3e8cb83804c0ec6190782c0562054901c03a8e5740146a013c33159098000fa0697940810320b39a475313b466c7012f0810007d18d31c2bec90560763da760a6076000f95f107600020457b1a63857d920da098c758f31f0ec7b4e8c22098000f7961,
0x46813da81cd23a3751e3703ec914708522083f9bf88517a6b54a919804835ca020678bd440a62412c91078d0620604029485226ec420355beafc650dd0007d0718ad208214198fb52b0cdca3244c4cf19b3264bc374001f417882ce691d1b46c1f03fd7bc26d93a451c70947f08535a3ed03433338c919e0da0007d8718ec84b0d120433666c9193b3c860c986d0003e8cb51bbe37c21305e20b39a4745742c15e8e4c523c4803b02600065a6444db3f,
0x27c6ec42035558428c48d80007bc0e0164ce058001f13e8cb4f71d2098362160511b44586ea35474f80fb17f322c9c738e81c238d2191d09e73505ae90480803881641ac19490ab1cc42c260003e27d21a433150c9108b3c100c9a1922001a3a0060524fe3a0001ef4ce0714a29209ee9974a6239a3a0002401c24121a432866c919e3261ce000fa0dd7bcf80fb0ad6669006e8003e8c9c6ebe03ec2b5200e12090d219433648cf1930dd0007bcfa32d,
0x1b0000f79f465a7d90b1d929a2a1461846485890f2207b078dd380c06c85103a0d02013592a5e0580851aae903813d4a0da0007d19697f1b42b4a69d910a0cd2033364e375f00d8472a500b0d80007bc278d86a00740b0145d0360001ef65a8d14a84f728205a820f39a61d311472c43406e8003e8cb51aa3a322c9c0b2941b06c1f014d3b2368000d8866c9108b3c64d0c1ec03609a81c6c0003e2cb59721a10a0cd4928d79403506a8863461d09983,
0x1b0000f7b2d1b01a5460712fe38c19a955241980e81646aba1a80140e2000fa32d29a6c056a1a46a610c8b242c4f619383667881c268e30007bcfa32d1b4534d837042c611921627b078dd383642881d0684d678c9d9432a6581c5a4a0b21e084c5292472070388004ba0cd4a8da0007d196b2e1b0368d814d3b22152e833480464a511c474f794a9ad64e914103941021a20120d0a482507a14678bd53387a648014bf181290a44dd88406aafd6f8ca,
0xd08d11d20d41282c27b9410273585a6241e340b1184620606221485ea6ec4203500aafdc42913da328bd02d0007d19694d3602a1ec28c308374001f465a5fc1694d87c6c056bd8474c6a19c3d7dad21e882d0007bcfa32d65c0cc6e816528a4834bca0408350582d39a9888e94766c3402925e2c499ce031a86661c40a5a1f684d1d0a03064a89f3483126ed5c82d0007c596a3547237427bda6a03614928d72820406a0f51061c6e8003de0740a2e8,
0x650cf07380065acb871b242c4561be3d8322ca5d732830ccf107b471904047300065acba1998742660c9db481c6000f7b2d65c764388dd86661d07a131a660c9f348376f447b90a4325e8a61e27641c4001ef65a588ac37c6a2178c886946aa48118dd0007bc8c91c0e2588ac37c0bc1a54a29209e00d06b04042d403880065a61188213430a322236a084f294720609e7098415b3141c4001ef3e8cb4389bc05a4648e0dd3b20cc6d25d79408054402,
0x1901d83b0003e8c6c2443343442d9995b55667c10209090000f79f165acb9b80e80903e0859e33b8605341836d64ecc31d810883c7d0d22f4745e9a7f112035498480007d1969846208394636a3ce1a5e5020052a390320d41282c019cd4c4cd92f1c04b4db0adb766f0b018f027592a441303a87a50cbd0480900021f1192947b4e8b107a6521fb0842063a0001bc0e25361f1ed3a23988c94a238f4c73b10290fd8421030e2001921586f8f6194b47,
0x878204001f465a120389586f864457235090000f7b2d86661c85a0f666ae80e0d80e2001971d910a3751bc3308e2bd99bed4723609513e3126ec422b9090000f79f465a45816c1d0e2120ec88546ef8c3b1911ba61d1ca0f09e0b015b50102a486c02d0008f08cb522c4c4023876000cb8a6848648588ac37c0d2ca546328306cf03b3703c6e9d0a08940e1347391c090000f79f13e809001a0b5240706c089000cb59719146a8e4b004f30cd41079cd,
0x2081d8001d910acfc3b09b48a13c0004809e76442a370ec1200032e102c6c27a372b62bc760f85747700b2682fcdac278003decb4c220e5189a0f3bca3b88348200333eab51201c1d80011a8d855a08dbf8af0007d1968af46a8e45718a2164d4c231009e84d0c37825d111a2b1e2d024d731981e2980aa04f000cb44d85247c62885935308c4027a18518de09706968ac78b40935cc66078a602a82bc001f465cdf0348ae5188d51d2a230626cc323e,
0x2c413d93b3c1022244dbfd8806c1ec0710008d46c07e53883d3380c112000fa1e315e4104d8ad46a204001f465acccc891546a2b4278003de7d0278811d811cb10ef3c679c82214150225068215240706c0470008f0fb3de3543bc0007662011c2380065a42d0d18a3548d07600065cc9c4089b67e2bc3b0f85747700b2682fcdac408003e8c90b133c3c7100823d83602bc0032e472ae1228762c4a64f398641c580c18810007d1969845189a0541dc,
0x2b0df02f06915ca49820031260019698462086146268290da834bca3769850689b06aeb8bb9ed0a4001968330a43688c8698042bcc22134311117a806126978030003dec90b13250f49790a00f020bec578003decb4bf8521b0a34449621a6d450780c0a400196b2e6350ccc3a133064f8dd884214ae4c4889000cb59719102cc9c2931a86661d0998327c6ec4210a572624290004728f84d8810007d192162678d45930528728d4570520007d038b24,
0xa20b45e2094167348e88100c1202397f09e1c4de43e3da744448e21d68fc81989108fa07d3ed00c0002931a08e6f21f1193da7458808908e0019205208ed74f69d1112f64758367f88344dbca04236149052000eb97b89b112000fa32d37851dec1b035a4550318a384c9d9e052000cb60e84837851e1f1ed3a22248c8522b039cc5115090001968e31cc5608a98a112000f7b2d3b2214a38bd00d074498dd30e2250781c1b0018001ef3e846429162,
0x6fe1f0001f405a2b51d0930007bc428331b4a54291622ba34da885e41ea3406071000cb59731a86661d0998327c6ec422c4432428d48520007d1968bc4167348e8ae46a8e8238331b45fcc8816524ce8ba9ed3a235d1b0470007bcfa32d05a11cb115d314454859b031cf60de0366b88350a021038a482380065a11cde051308a319d04808e00085a1a3541440032d62063a1e9750900021f11987ac402380009e5758d4331c642d0d1aa05a00196b2e,
0x1268e54a0162fc460831bb108854aa1a987ab1001002000cb59743c3145f8c313521e4550789387cf60a51ed3a2f4cd38be1f424c001ef3781850f2a23480b17429202c24c0023a52a08dbf8800004643e1bc0f800161ac5046dfc3e0002d85d46b8700007d196b2e08e4583894d36024c3e31a1d06f1b821a0ec6118818e427111b528f0e10f0c69753da7447a30769811c001f465a588aebd850c200c51bc06c43d0f20d0181f1311cd5d21991d295,
0x518520c715b0e0c74ce18d4108308301211c625718af0007bd96b2e1270ccc385241e84c1618346a4f8c89bb1081c10c90a3206a56109b0007bd969622ba34da89910bc83d1a80c046a344980065a0083e15d322ccd1a90b26a6383335039a3608ea920dedfc010003decb59743330e38c85ac541e84d9982c3061c11a93b3202108c07c000cb59707c00461188213519110c707031a460831bb108854aa1a987ab11bf802000cb5971622ba63946183,
0x8090a80bb7e3fc75d3826f37adbc72c383f680ce49fa3fa9a8260062b21a4400020e211c16a3947c26c5f1846202f509a18519111fd01341282ce691d0900c5bf8ae4ce4593114d6ae19874336810b98b23990040019704887a634aa118108120000512326f05f00065a638c228c17a000f7b2d2c45744d8511de638f3a944280704d800378f69ec09b0007bd96c1d0047644289b232471168af2c45742f18e52400d820236fe0080032d65cc6cc2310,
0x8e638ba806062634030003e8a30541152086a8239d63727d8238008881d935a2f0d011c001f465c460831bb3128551f1a934c0c53788406852d620a8062000fa02d1ee52cea8a8772b10588310007bcef88a7e8ef1338d402e8494b1ab05a001ba9ba02e000fa32e2a877c0326f71c04cc6906820855fb3b97e82b8931d73749600300065ca31473ca3128351d836376520098003e8cb84226029046c8c03631a835461ac150c0ca68ae00c000fa32d,
0x6dc26c000f7214864eaba23528d8400003de7d1973902a49c424183230418dda15352131378712082a0d82c25546251ca9403805907a144ce7f404279100551620b1090000ef88a7809ecde080000758dc8ef0e2000fa32d1085501a2c4150454a598a4728fa1b1a6412568cf04c0007d1072135181e85416222a1ed4c36279a99e220480001447c1196b60c40031b00c1447c35b372465380e300c00196b2e308c4219a0e426861b53902a4d9d38959,
0x10c834aa33d14aa110907f46a6400e2aa5240c8260001088644d84c098000fa1b03544546e800214864d489b0007bcfa4100e2410541b043c6f08e22d4fc200690d7136498eb8dd55493cea9df1f4a181ab3d41a1c4001f465c6411aa9a056e68572e283e920d30dd0007bd96b2e136641d12395346286a3404246ac4d80037a6ea0b0d7000aa84d9272aa754debdb5a093e0fa223d026c001ef3e21101aa0741a0f99e963508c946a1c22e2849041ba,
0x6e2190692626acf450a1f4248846483c40096d2d35f054970150003de878de27e2aa0dc4320741a4999ea8442486d4307f19201d1aa004da96c0e35f0f6a492e02a090000f79f165acb803322648574ac84f0626382417e7da61938a0f0e29bc6ea1e37847116a7e0986ec7d15537a0dc4320741a5519e8a51a4a11092860fe03403a353fa6400e1c7528a48c502a064568df25b1c449864a004b8d7c030003905c0f1b421c4000f7b2e098554de837,
0x158768ad31337c0f030a5a40009838800478d70f1a6d090000f79f465acb87c104620c899215d6f8638151bd2aa4fcde21e54469c1602b47ca90c510f55ed1cc032521453cba1be078968130a14da9708135c19c588150003de1202621f4243503f95424c86d1a82a192070ad26d0641ed4902a0007d0d59b122c904ed04c000cb5971907448d51ca9a0fe6290914f3561200032d65c6f8241a747c62815155378b3557aa23001fca7a123560a8001ef,
0x2f42a407b9b0febadc981b0007d196b2e3148e51f436852640d381b412c7da2b1e37c0f038be358677054a642a65341d0345229681281b0007bc1607158a968bd07b04c9b4388003de7d196b2e6485750f2a20580ad520712c41fc5098a21e4555793068e600d5b252148b8ba1e837c0f136a5a04c284001ef3e8cb59723947d0d8c801c34e8254a2a831cb14549531580e8ad0a10007bcfa32d65c120c523947c6400e1a75286389dac53b02a4a994d,
0x2ba6f4c884c4248d54d07f1cc001ce9850e2001c81184e26ec1500065c5f8c327141e84cddc101f49bc1501b2b2e74c281b0007bd96b2e0366f41b8860985510d8d230a87d092210fe8d4c801c0e01c4de348238c10c7294314454508e22e078cf3a6d036000e43494d4388001c70827f4508003e8cb5513e330877161a64152324828710007bcfa32d65c5549f9bc30a2858d98481c42d0d13b1a406cba95b46e6418e9dc46a6f93202c04c78d62a5a,
0x6aa1f00013524c6ae1c22e1ea000f79f42b056d8d87c63a2a4df39b4b4e4d7580f0f80002629a4241fc7a00065acb8c89902ea3c40013f37a2182621b1e0000f78e82c43221d1fa4009912e1c73b6cc54938505082d068372aa184758d22e21a53586f534474e68e8000428aa3a23b4c4c758003de1fd4d1bd2aa474738c7190099088e82a8769c9aeb01ed54740003e2284b80c141282ccf9cd64a5a8df03c4b43a00026d4b83387380065a6f071955,
0x4ea684001f13b0284b886f4d61a54915c3b4584fe9c96dcd400886662653dd117f0007c40c2e8626051d135029e198b08003e24d4931ab0cc725a81fd01a3613a95c0007bcfd2004c8970e38613b6cc475a921a4e14b8a0b6dc724758003de474a09fa400990e38613b63ad800d23b45c4931c9282000638f5240768aa1351425c4331cd6a0504003935d6480001ef01ed547a8003decb43f91d1ce0983e3332164561998e648a90740f53b4e4d7580f,
0xf8000f79f465acb81517e30c06d38a0f4266ee080fa4de1c4ac8e61e03c51aa390580ac7a1bd2aa1f0741842163e09d98a1a48dcbd1e33b89900d8003e27d196b242baa90b1333216454c70e82822b8758c704c3d4bf90a2a8e88ed1a12e271cfe80d3669d4d5b3d41a0900fb0c1d0000f78615ca134083252e8968df1b30007c437a6b0d2a48d09cd6dc448e49ab3fa0346c275342000f79f13e882105b5004819903a0d224cf4e196337c96808007,
0x7c4a0ae75cc70c08aed5de6784a966282001d000e4ea9681e007418c38e19410001a4332926a0571b71da392584fe8eb0007d0563db7f907cd39f81d0000fa10a2a88644dad87447695515a3788d9c299820276d04a0b398990cf0f5240b9c5719b38450d9296b39a398000482148644dad8744568de23633076d320c81ea78db9afa090000421d82aa6f02443a3ce951eaa517f86a4d39f8090000f7b2d2b06107c13b1a4d20bd40d46e78cee264,
0x7f8758d39f80c20011b25174475a0f9e729e8fc94a6658e6ac1286639ad40128003e27d0b88413fa2d42027c506095a399f258824d1824040ba103a9200ee58128003e2c94ba16b33c305048250007bd378481cc348421d81e0554de2a41d08d928ba283e79ca7a3f83099963a6d3560947a8eb2e2104fe8b52827680712c692a29a3b252d6038001f13e868dab2e82cc0442b0615cca293a80e33e9690480704881c070003e84805714128cbf4d1941,
0x31477c8aa5483c944d4bfc3f069c070003de0383f91a23a198690254447a0671204b803daa80e0007bcaa0803d639c900f50cc000f78d204af6cec1d54de094001ef3e8cb4128f52407adcdbaf1521858815d3146389ab4b0f0e8963825000d21628610007bd003304b839cef8d11ae6e9289263ac094001ef65a1f0c510b22ac40c73242c40386b8803aaf34dd2a41a440830a364a2095d11e701ed5563a004b809d98a0d524298070003e82b1ed8e8,
0x3bf059279d7182000f79bd06eb4106b3d43e8486a29d3be8d927bdb3d08883300065c8d51c86604a5f8c327141e84c3880e37a0dd4d20d0fecf50900e0007d196b2e01ca687a07f15c9bc3e2123146ac85a4129ec40eb98082cb2c0700065acb8acb7c2de1c4c521321661cc33670cc0019702530c03909b9d30a0380032d65ce40832713125803818a31c42c128003de7d196b2e2fc61938a0f4260b01580e1ee3e84226f1ae6ea0694e620758aeaa4,
0x4c8398001ef3e80b146ac53be2a51b153158504001ef2580b146ac53be1ed1b2227b64b0001f465aa89619810f62a614a222a677e0c12c0007bcfa32d21645487b1031cc915c8d20cc398b112c3783acaaa121086acd8a6f483058eb8e60007bd0f2a26b8d1c1622264a5d146bea3be8d89600037835caaa6f1083ac000e61d0a88de0d72aa9bc420e60007bc1607f51aa488d1df0f68d9113db1d000060aa259a1fc730003de6f0a51551a82114ea6f,
0x2ba638ae23e528584efbf678054cd395c000f7d521a7162534b080065acb8c5189566d30ef95c000cb4c89872b0518001ef2763dcaa2d81060d1379d57ea92cf38b17064e1dc433282000f781c2583dcaa2d80680b137bb93aa4b00032d1089bc961912b08de199d61f04b0001ef65acb89bad6058a35569df31cd314a189258000f7b2d65c5f8c30f13209c507a132ea070389591cc6291f29431ce707c13b690868691a72585e8a0aa27c6758ee1e3,
0x7660b4ae98e2c2ee5611df3aaa4ca71d72fe07214a9d51a62441ad04242a4d5a4105a00107a670168240296f47ca50d38164f27f40417f000cb8c4c1b2b43f4cc19b5ce5bc001f13e82b8ae20f4ce1bc1120b3985e4618443fa0213d9a762e920b08003decb80e02c528a34c49df698570001f465acb98d98441c84d0c1df114d31fb24b7789c8c48ae4ce0b52c07f74a0b4001f465a4b107a144ce504a315226eb59d98ae2b86110c3bc1145040032d,
0xce5c8338002a036cbb17b2f037c7000065c658da8e01c88046d80065c1606d97b2a0658da8503f81400032d32a36cda1fc1b60009b1502623b8a80003de1603013622e434748580007c504a0b3985c0220b85e8c31929a033ea20e20003e27d1b9b0404807d05af33986dc002d00981ed091a100002d04a0b00a731739c264abe8b59e716ee0c7e07b30a00197294572624bf8001089bcdc8d72080b41680065a38cc8b222ba584001ef3e8cb597152,
0x2ba638bf81c02c83d0a2673fa0202823e86c825059cc0ce69cd2115296d50cf1660a0000f79f13e88b4f3b8350220cf58d65881ec7e0b72f21105c2883566c5860670007d196b2e3146248ab4c2b4aa8ea9980529bd321da10c788c2a91342140f3b7336ec95c286f2d682db68500007c4fa3830f61e19a9c404881d0683e67aa21a39a464abd0b5811168bf8280e00ce390b295e2ec364280001be3a48490d1dc390001172263a86f8001b65d8b70df,
0x2c6291c8d9000b596c0b11ac000f79f165a6f0dc91c4df1101a26777c350baaac2f46380e1e751c8b4c51a4610ba008850000cb9a637931a0b4001d53b69a00d8003e27d196b2e036038733902304190aa713006a4bb941378584a9137238ecc168f72a81418d984426358cc0d941082ce10242b681cc703e6f29c8ed80e0007bd96b2e39836535a670385fcc70122ea56cc49c25c6364001f1888ef0ea8444965e4378d90005998e8d60007bd96b24,
0x1c8000f79f4228491fb9d6776dc1f19e615c1bcb89eb0f6965e68e20007bd968d9476798ef81b2a84cc920e01ac6f0dc91923911135a671a85e8f3a2d15e628c72395280706c8002b056c579c27948185780065a61d9995d1c0000f79f465acb8c002d3cc77c0d9542064906c98728c5751aa396662c4c490b5b0568c71b951911014b854d699d04bca1a80e90697a52232013a001b2001968d63786e48c91c4df110280344ce720713be3fa454baaac,
0x65c388c718d2163e10d15a3147051f206410829fd1a7396399f18e415c604a9c206ac0e9e53e459c9ac0d9bd8884a0dd0e200075a222684d6771e54201cc000f89f47c62b8a6953162d581d2c57c8a44143ca3cc971358c5778aa0b80451c8000fa32d65ca30148e2782628c4a3c2b47050320c67af2935c44778d3cdc1d6730f30a70a90f66e9548e20007bcf8b2d25c6291ca3e51ca521b01c41699ce5c447786e0048e43be550710e2000c29163f7,
0x888388ddb922926f44324620a75c2b0003decb9bc9df0364cc819243126e4ad2d833c0b1b00e20007bd35a677940b1068372345243d9bb2c4de4ef81b266491df0c85588012e3311b2000f8b2d65cecc6c9bb236388c39461c05751aa392166394638541672c2b26b794819069c103e568c493360e77c2b0003e31100606f3707f4bc8b624e4902b1df5feba1161a30ac00197148378388ac1752b6c6cc6b1d5187050320c7940fd35bbc1c4000fa32d,
0x25c638c018951829dc295a1acab104a0b0746e5b685f134ac93797a5d0734ed1e7022c58070003e8cb59700601cfb4c1b9041c84d0c2710ac392111df036550818a7518634ba98e216ccca91197666f0acac55862c4030003e8cb5971bb2362914618d2ea6388598a6668f8a91487666f0aca1a58ab0cd38b115c534720003e27d0538a46bc8351602403e6a505b0a396290001f465a5dc2b15230e5199115d46a8e47010b31ca3014b85722825058d9,
0x70a36504c441c4158001f465acb9d9bc83248d51cbae3cc77c0d9542064900737c2ee61c53a8c31a63d503cd4de9a0ee0565a26f1f81480ac0019698a17a42c2b0003e27d196b2e1622b88900e30e560c510b29e638c018951829dc295a5b0ab104a0b3722681d26f5d0ac8ed01139ac30070003e8cb8071582b6c6d8e85614ea30c6ad13785208e0b238481d0509401c001970d62d86f0dc98d239111461c24d6819e50560007bcf89f465acb8c510b,
0x2ee358c915228c6450795825838c2b00065acb91c96031263cb615131c3580032d65c60d07213430158dd91b1ac560adb1b30ec74a9148382648de20a4189144ab642089c8ee056000cb46b28c31c42cc5333472548c90d6000cb5970a42ee2c9d9bc83248d51cb91314448a7980312568e0a0679429935aae79b1106b0002a4524a303746a8e506b91316f288b38e10c2c8001f465a158a918728cc88ac37c46a8e5d718a3be06c8590331ca30148a7,
0x58806cea9db05861137a6442899d920863b4788f38230443f0e21fd16e434001f4208390dc99e4de82442385044b11bf8ee000b46198e6440844efc42296824cf0ea0005489c43331ec88731041d2881088ea0f48521d07e3acee5fa9df1ee3a40032e554b08c487e47c850d31e729695cef8ea0007bd970e43729bc421542fe17cb143a0f4aaa0498947c3a4001f41502b5610e6000410a59b91089bc720000a24eda40d6000cb42b11820c0a90a9a9,
0x6f08690d0010891d82d05a000f89f43cc06cef9542486e537c4410c76935a672aa4345f1401c663d913244faa319e00d088081e51fd416818e41c22f251c5d90d0007bcf89f41d45488d11d86663d4607a040f29c1a0b41a17c5d81f528c24c590d0007bcc90d446a5e83f1e745a3a8001f465c4608302a42a6a46b0e9766f20c9235472eb8c49602b463ccc10c1d46f0770a815a8b48e10d1089bcdc9d579a5396a9d715c904748003de7d1968f7,
0x6fe550a690c4b42b8c783c51859c5212c000cb4239876448443d28c31e45cc92358841f905a67397110373cd2f2a8037847000468841bd540874d59170007d1ab1af2b444c001ef65c548fb3c83ce8451231b08e634c7b63218350bd1e6458f39ab0470007d19702d3cc06cef954206490868514546bc899523ec648f39d65a2844c687621a000f79f13e8cb5971876448443d28c31a63cad2d333cd582fa09200092210c041a8d4b8b6532473c8d113,
0x43c6f0aa91c37a2185295440c834e100306ec95529740786f92d0560007d196b2e7209c42b0dd08e13ca90313246391c96031460c8aa8c15011c0032d65cc9c7498341c84d0c10d37646c2390b0a23e05f40b37861d37c442aac89920864d6cf19333231ea30523ca40c834e08372ce11c0032d08e6f0a415530ec899233c64c4b0a0a8c22e63c238003e82905410437311135bca40c834e08372ce504001f47906491a8ad22a410501b937e9be22086,
0x34aa48b501c0aeba05000046a6490faa3098134001ef65c8810887e46a6480e190064a48c79086764fcde83200000d0383210c7681a305064000aa0322b40f0df25b09a554dea2b5461301900009b02100104190134001f4150454820a00ac13d93b3c64c2f908c3a0f4158001ef3e86f0df95537a218aa14d1a42f9e41922188d45482c0fca94509700d01b9358be0007bd0f84c700a8d1e90c2200b03f3854b4a95c1a0b078284f416a4cc2ec5f000,
0x3770407d26f0ac0c90f1bc2aa8b48e27e37a218269540580ac690a043e131632a531e2854901c47262c882b034a025743500ae730bc8090007d196bc83244d48b23915c62952b27142cf0e120841873003b982e01dcf3a914da011aaae7140000f79f13e813d93b3c64c0c8de15537a218aa0d209a0b03f0ad7064548214d1446fd2d0a07906483f90c54a63c5083c5245c0b506e3901942bae93faba00a0320007bcf8a1f098e01632a522063c5083c,
0x1007acc00d22f4b70a78771400010f2843788b48e14a37a0c8264013569bceba3d064000f79f465ca8c160324de200dc8d22082a0500be47aac0981eb3005e96e077064000f79f4316fbd1c81c524a34c79df5aaf6c5641f4b07ac5f0003e8a94931df3ae9491e8ac7de960500003decb4431543b00c8e133c64e6382b2395280701900065a62cc51350ac000f79f440c82852ac631ea480e2393164588837a350695fe2e4158244b38320007bcf89f4,
0x25a01c001ef3e2849450575d00692e026192968931bf24c000fa07e15a845c19041446fd2d03c2cef6c562227f87a1fc1f91d2000f79f406413d93b3c64c3a50f8a05460b03f0ad422e0c821bc1446e4dfa6f4b4434ec0842aa2195294d0786a0b3bfc1580c8001ef2a84284d85f744ab0868003de6f48d18f1d25508517f0be070b12350fc3a4001ef65c34875a2042277c3f235038641f5a4e7b679d110e90007bcfa32e43e130d59b14de8f558116,
0x45a4713f0ea4cc8896f18f008130d8b3d4de905069d63ae0dc948040007c40d1551082282226f2e3058eba413502f208a09416754d00bb008708ba19e3363f402000418be5cc004526010001ef3e27d04326f3ac410543495242797401a34a970890f5350b9608b983aa77c93a9307c110021695ce7080d0003e27d0861160ac63c5732754acf1931df1d2878de11c4fc7080688a40c8210520c2aa294e6007524498d43fc158aa8b3ba2122b90d2898,
0x7d0ec26f1ae6e4eaab029c2b8eba41064001520073be01c001f465a67da3a0921e6451a80970a089a5a6b136028efa93012000f7a395280700d0003e8454a79a7744ff11b0ac0120010f21166653dd12367b6888fc1e700e000f79f41ba359883240120c9e419246a8e41602b0086f4038eb43c8443f0040007d10c90a136b11d10a870a568a5a0933c01c001f465c0108509b588434c00a82c4a988a877008000f79f41a401c6a1624241f90f1bc,
0x2163e09db482a21850d18f70a0690498a2b68dcccb1d33e771320f55ce670e0942012000f79f465acb80390b276d20a898f03462cc540d0f8b3d5d2ab4de641d105f3b08d51f9161582a4bb807000cb597310648561be18e652ca19e01a316158c511529e601d100900e8d4c919126001c001ef3e80b0158071ee8644d88021ab611b15a4de588de1db330219320481ea405739c200e000f79f41a401c192361580f8de8eb00e000fa2b00fe2b97103e,
0x37a420aa98f37806824158574c400680065a628c8930090000f79f465acb81602b012ca47818f0340f9883242b06282b32822a53c431da678600aa9bc548b2d579910a8a482f962094034e384818e8012e33101a000f89f43f47f41300d0306cd3aae83626948900d0007c4fa3851528250591212a73503b0c03e150001ef3e217cb88543fa7248136e134d4174011090000f79f465a42c9db480c26285487c5744582f83e0007d196b7c2eec6d880ac,
0x648454c5327678c9803154218b04691bd2aa3ac1b29940e8343f08f7945e978a663d001c001ef65a42c9db482a24f8c50d231e0d95c20d0fcf2935a6a0dc2d4b800d0007bcc901c0904208828d64e63c0393b690ae8038003de7d1880a86484559e32600c551608d2142734b896a1ce6f81e0264b401c000863b45557883611e81c0300065c0182397e7da61938a0f4261c4020073770407d26f01a62c0d18f2a23c18837c008000f780d46a134c901c,
0x1ae6e50910135c7090303e0007c4069da108904bf9cd134c317401108e000fa32d31e0f9be1776210385610b276d214818a3beb3d1fba207c000f79f465acb9948a907c4588931014cc90ac20641a6299403729eb019e180378708aa90121e0d4dcb880643dcbf9db0be990b10c807c000fa32d3770407d26f00e034c78a90124581f086620554ac1bc314b000380027e4304300d0007d0549162242185315541a0d8048003de7d19680900e035880a8,
0x64ecf1930064de6e4eb0541a423cbd2e10bf065469df00c0003f07a8049981b3ca41a23c001ef4225e8cc9eb5e22280032e300f71481df0c20007b90a3aaf702a0003e8768250065e221085219296e88cc0ac2b4018001f4152024a98841584290cba233c568250003de7d196951210431880a832435192115208588c507e0f4c9d4cb3c3786e60126d3c611c001ef3e8cb41f15121043095b10324351921586f8638c532915cb0194112378cf023a6f,
0xa5bd739af06a670a120d15401c001ef3e8cb8bf3ed30c9c507a130580ac38a9570a8250580707c11cc78062a84d48b0561a42a593ac137a3ac2a33c648c42072cf520e88efc1947e018001f40a8c4054324208c984887a11e758f1a6d0a8000fa2e15502b01d167122000fa32d65c869679b03326415c07e2f4b856ec193d077d78a9064c605920540007bd96b2e00c42c9db4831434967aba32017d5c17a0fc018001ef3e8cb5880a86484548218a,
0xe11c2380065a6288598e866580a91920a8000fa16c35e0d5069ac1fa11d378842770cca92d132411c0040d3ab0cdd715232411c0032d766c883895230e84c1f0003e8cb40398f2a24208618e324b45d70ad8660f8421df4dea41e68b153e01c001ef3e852d699af0bf06dc1a098840f8001ef3e8580c91520902b593acf22a41219b2467801caa17f29617c0e1af7068515507a00e000f79f41089bceb4277ea77d1029c520ad4cc81c41e99c05a09,
0x3677cc010321c44c478003e8410721b935e9be2215a6fe6794aa0970a11c0032e2304190a98031211d920952b001cde05411e01c0032d31442cc71603241204a8003e8c9cac33c15ac981088f0007d0721af2b43b82a0003de7c4fa1372a4470c91c22c08190418f35a295b690c45aa54160b104283d0a26753e7f4f38220106f475b352c4a05d40f72f217dd78b4088bc5862883306a0b3abc35e0840005408e38ca936b324861d701b3be3dc23800,
0x678c985a0ad22a2ec8410c324eb80d9df206b4c5385f2b4e0ccf07e6c02f00018f52e1e9089623327a03daf1176000a92d13242d0001f465a628761151502780032d2b0df0c505621663946394134548c93ae3cc06cef9242060384d0003e8519d71e603677c9210337203853c441b2268001f465c634c4a8c47606cef9242066e453a6f888afdbf8980007d0aa94837a2b4821b94df1104337f218a556080912a000fa32e08e2b4a91193242a1d728f,
0x7d19689a30e548c93ae3cc06cef95424840c070a72ee038001ef65acb83b0b4314f848594f580638f3980058a7933987888b7c710790ec000f7b2d65c5611b9872a42d0c918d75cae0f31df3ce550bd2df1a82d00032d65c279938bc30e5485a19231aeb922ab803677c3b1243ac1d8001f465cc905e33c31a6259329747653c978bb1501e8f31df218b84450a7162afc5e0003dea314a98f05842086267163111503cd1ac000f79f470a8244f327,
0x2f2268001522906481b24541a759e54444d62540032d30e548c92453ac7713408f0007d07c1041501d80032d0ecc6cc39526d45200b95b63a7050320c7940fd35bbc02e0019698a0acf85e590b58099c58c4453e7580b817000cb4ac37c314158592c01621d80032d378554a409537a38cac37c314e441b94f224835a18a601c000f79f465c01cc1a0e4268606b39470a8243b1bc1300384a88f6c07d4161e603677caa10314eab02f97a0f41f88c807,
0x2ba6284f11552a6c016211428d704780065cdadb521851ee144f20b2ea6248310e08a8ec0b9df162550478003e26ece594806c835e526b7781bc2297908a000fa23b03677c81abf14e05c003ca14c9ad4c44479a0380032d65c13cae97530e6250990630601c001f465c62c033904e20f80382a37660c8da0e4268606b38541672c0701713cc9c3b08f648cf19309515a4545d9082182683d07e59899de6c4400c000f7b83422350f59994cebc43706f,
0x37ae6c9007c0007bd9683e2b223c4aa0e4268601f9871c056085a49581080c71e7058e0d3387b888a61e683f0007d19715215c2c9c2a09168c6db50bc2ea56d1b98963a418870e202e6ece094840c831e503f4d6ef01f8003de0b058a6729b110cf9d6448e9c7100065a629e5915580d71338b1449110829a737475d240bc000cb5971583144b94f18016800147b6a2b10805900065acb8c1c0704a418c49753146454f36b12a000f79f465a01ca908f,
0x3840dd929552d65d0dd8690fc3ac692de0f80019721926666ccf189286b40e687e00079c66b734b8c947a96b5ea1bc3e0003decb59703f7da61907a130581c54a9590fc23d6007c314640ba83f0007d04f15d620868a89193602a41b20d14c6b4a208f0007bcfa0f10f82785687e2bac4207151276a40549df1a4534a997a3d63520c87b48d041369bd1ea4803f0003e8cb56018a2ba56d1b87c636c420731d0fe3e206951276a401e29a3b899054b55,
0x2aa1a4dd8840fc2f0001bd1ae3acaa8f72666ed0c8b44cd0e9e510140c730e13252d65d03487e168000f38b27940a135a6a4b82d4378c72e22d00020641ac041a9c22ccbc0cc0b20007bd4d1bd1ae3acaaa6f2a84ccdd9da2fe481800f503a8004a8003de7d196b2e6da4708c984648560c518e22a1f0a51bd06ea690fa0d320070d8b717949984787b2c479d169a757c920431d74de1f0002d05770404326f11e000f79f415c1fcb107c4ccf290320d,
0x7bcfa32d65c6190782c056a55c2a094161f04a98a2bac40719190f8000fa10b22a2a04a8003de7d19687c1e238d9215831442cc709515c1fcb10b45522f2081b920273061bca40c709929742d60e834ae20fc3483e0003e29ac379790dae20ea8fa1ee21061a6c186001378bc3ce389e50284d69a92e06f190404e617916a3e87b8841780010320d6027081b9cc64a5acba1550de6ec4226b0fc1a4710004cd0e9e510140c834e61c206ec94b5974,
0x5a00dc7587e00030d8db4563cc945a06f4d6f2834a0641a1f9c79df0f8000fa32d65c60c389590f84608302a42b01cc49750a86288598431cc90b0161238548570c352aaa8589af06a4f5c220d4de6b06b8fd4b07542a00070a82505b6d1789bc6bad00461bc34a6b186000f8979168110e13474fc819e526b71c9b148023046000f79f17042101a17f5200700b20f42899cfeb4f0de078bc844168709a3b734189ecf39bf4e8968080bc000c94b58b4,
0x7941fd0338338479d808690001bd35a677941a43fa0d530e0c1b8d766a55475a683f46ec643ae24876c280003e8cb59711c232548a40ae37611c4c1753146389728c300e1505b6d0f81bd35bca0d28354c03706a35c75b794d0550ed9e6248140238003e25e4220b877899d8407f3ce5cc3e0003e27d196b2e20c854c018908ea3cbab1f70a2a0c518e41282c12b6d0f8c918db4563c661781e70fc5e4b98440feef1338470001bd35bca0d28190687e,
0x6aafcc4aac0bc074b12000f63d50a01d0009ad33b517945890683723a468738f57364802380065c580c1a0e4261a62226b6a2f28b120d0f60dc8d03f000cb8bf39004a00196b2e4e20fcde05441c84d0c18607c564239611c601c700256485608598e518e51c2a0b0fc140e6101372722221fa4ce1fc6438300e00034c444d6365e520d06e0d4a487e00035d4c2460f675d094168021a4001f10a05e45a069888ef0dc84424e06cdc3ae0a000135a67,
0x7c000f79f13e8cb597050232549b694a7da619881bd06e83d9215d53487d0698e320070d8bca11e9983db8355279da68542a6dccd38b457c3104326c0a0000fa0ac0745682a0003e8cb59701d63661e19a1381660d3792a2a2d209f1d93122a4dd97563e865a2b1e3306797815315a140001ef3e8cb59715d322074c320f53434cde8d72c44748d0e71523d5cd92003a000f7b2d65ce441f98e8169bc23b87068218ed14923a468903003762105320d,
0x1e234d1cb832f46106907d8164f87b90a37631cc4a364c876c3f000168bd437871000a5434a12356cf42624141a9bceb83782c130001ef3e81414a86953487c7881c3626ad9eb812384654910840c709ba0500006f475955376b104d8690007d19738541282c280f1472a68de8d71d65548e91a4de3dc851bb14c2a4c4a1940c834e18352c68d8cf1db298990ed0f52401400032d232529881bd06e5750fa0d31ccf40d0503141400032e0e20f909986,
0xa76549b8e1300019718947ca50d30162a69b1b99d90fc000f79f465acb81601c51a1c58d9e00fc6a44798947c068d318e2a62a1b995b0e2001a62ac3be23c001f465acb91a1892eac7cc534563c678cc1535e02a03f00065acb99215d31c068bf95c31277c61bf62a61c4001ef3e8cb9f698641e84c1602b0a02b83f84c70a8250587e238465b6b10648574b11ea69a340d225c1ea1c5b99c22a6831720ac3205682a094552554de8500007bd96b2e,
0x65c2f0c4a3e86c699059536da30cc715d2b6dacd821845a7805e000518069b5a676481bc5a0c3000cb4ba98e178aa8d48bc000e1504a0b046db4118003de7d05ea956480b1338220de82c5a36d178000fa1c268a8190420a636db5920235546bcd61a92a63f51a2951782c53793d1ae7552787e000cb5972392c0624c71750e2000f89f465a1c507a670de5e4223bc6d6c90ae8b431c709033ca0fc260ad1af35254d1a0bc04608c0019e33054d73b73,
0x2f45c01bb770aac504c00047c06933b60778fdc4a00065a70903208414831b687e25c8ecef9e62282518eb1b2ba639a918a518039c1a340344483c2c801c001971800fc5d4c498d7821f80032d31ca31473ca3149ac3e06f0fc0019710642a600388231787090420a6da2614636b2ba30d8f87e046000f8b2e3128f80d29434c83d338162a61bcfeb7368e5e4041d90889ed379b918600196b2e31c574bab1b6d66258ea1333026171812130000fa32d,
0x2b4679b007f1a65881180037a0dd4c20741a1ede52a94d6e61de07c0007c4ddbae3cc08c37bbc2f2110118004d6d445d170046000fa32e238464a914815c6ec1198341c84d0c00e178a31c2a0b6da2603e2347820b4ef81b228250070003decb59718a25c1f03f1890de835338350581fd1b1df3ccab0bd05e0f8000fa32e2ba5d4adb6a150a38a99897ec4b80d9e61302600032d65c638c6975178000f8b2d518e504a18a2ba5d4ad9643c02943d20d,
0x7bcf89f41a63d4b817a0881fd691bd2410e1cda7c3621f8001ef3e2cb58d98768a83d8f0d33305c1798b807a000f79f13e8cb51a23947d0d8c8a092ba5d61998734c3ee05b4841e9bc1602b85234cec85272254ca60ad3b4218adb1407a0ecdf855522968b80261948001d80065acb81190607e644ae97530e6250781a0460011c96007e000f79f465acb8c1a0e42686146187728e15c895d41282cc8a3907e1f0aa9bb046eb8871df036624818a7,
0xfe0f4dd95537a0dc4339a41a7a1e521d210ce4118003e2eb9691df036798de9032e0554a00c03d0825058ba07a000f79f13e8cb59711820c0a90a980076624bab1f31c645998fb816545a43ae4de3dced9d94c87881eb240fc8513382241282c4c382068768430ba0de2d0bcb1837e2e05699f6188ccd5a951641edb896214612d2d03b0007c569120600474089cd6162d0490ba0007c4fa0ae362b48de91d45c734f40b42f2588220b867ca20cf898,
0x41c84d0c01b30e77c8183b2c424da89fd044721059013980ec001f40766f46bc444ce0ac3f91a23a7a0739201ea0ec001f4076e69232676c02b9de2487ee0ec001f465acb8151bb3065550721337a0dcc3a0741a0f5230ae490fe83f07f4ce08a2220b3727308083d00058954b51730ef03f0003e80ed091b135ce259eb8b07a000f43af5307e85e1c81f60ec0032d65c08c1d9831786350721343102cba9871c09be2219164876535a676a2dfd1cb83,
0x238464a436d376821059c20488359e8153062f109a18518f2852b8e6087640a80065acb883215352b09e50a54cc9acadb0402a638eca3e4de6246ba125a01ec0a80065acb8c895d2eb0ccc38fb41e84ce418380e7f4830423130a40e8003decb42800e046074c895d86661c7da0f3900b00e1fd51a108070003e8cb91c83d75c0ec832150e26247dc0b6905d4e426f1ee7e8fe9e217e14d33b516fea341597a5581083f9a952a0740e8003e8cb597183,
0x3ae2a46a2414246ac1e8003de7d196b2e41e84c0e1842ba6380d17f312210f4a6f0cc35e0b2d018275c54a124826ac1d8003de7c4fa32d65cfb4c31901e283d099752384640e18431cc9011ab903a348d8b3d3561990320d22c448aa8eb384090422d016882dc601d0006ee081554de0dceca5d60808c001ef3e27d196b2e02afb4c31901e283cba9196da070c720b0488359e81d8209bceca5d608054001ef572348330eb4243040e8003e27d19701d,
0x2b4660298f72fe7542f09902c9bdc19fd3b2974d087b608cd41201f168709b9ae36166281d8003de7d0421df3d29bd498d7016b41048a90f6679710530007bcf8b2e3128f94a1a686c1784c8167067f43d8080a0210f4a6f2e06e4ea8442449ecd385000040c9e1d50ce9bcd3bda3b2219a30fc6a82dc5a0500008600d9df1ee108001ef65acb80e03d3128fa14a9434c77cc71032ba06db583d0007bcfa32d2ea638bf8843be9bcdc8d73aa5396829d,
0x65acb8de00e46a8e80a81d076644ae97586661e05a0f4269bc699833b24608302a42a545a40dc3526247bac247c76c549a64c8530f11da10c5c18a05501c000f8b2d65c4708c9522906ec1d98317883909a1805aa300d9df2062501ea6b7948341b81f0a09bceca5d45ac205798a076000fa0d782ca60eb8a90f6905091ab0a0000f8c44778030dc8443fa538bc8b707a000f79f13e8cb59710642a600d4bb95840ec1ea144ce0a421184648574c7050,
0x4ba0cca882a42a8f82909b34c2a40a95315a0540032d0768d5f19914ba0ec0032d65c0ec151bb30c4f8aaa0f31c6f40d0f43146451e03b000cb59709b0764651e18e6a46280d20f5be6181d8003de7d196b2e322ccd1ca403122b41d98641e3d06982c1ea6f4bd2c40fe468900a97360ec001ef3e858038b9c5a82a5c2034558178bd2dd0f60ec0032e468624babe17bc0740032d46a3c4c8ac22ba8de199877c054507c0c4465e83d8150007bcf89f4,
0xe26a5ce11e2b4759200ad5a8e1454b94412678b792300a75cdd20f5c4e68298003de7d196b2e30c83c6997a0fea68de9ba79a538eb24015a14c2a835554b50c705300081d06b9867a9fc2a8003e8e1454a09246150298003decb88314f30c83c6997a5b61e02800065acb8ae975308478a8c0e3ac8ddf021630e83e094292f488cc49e820c940c81bd46a2c03fa8d6002701d8003e8cb59726f3b2214ec0f721476d321e203a0ecae97546e611d1189,
0x374f348e8a920a7ac689204b83d4330003decb5971ea3ac5e88f14e30875cdd15d31c14cc883f73461907853000cb8299862a4b7c3f85300083d6687f0a6000f7b2d65c0ec29a3532219cf506603883d6f986076001468660cc00077be30ce000f79ea3ac5e8a7083374a74330003decb5970530cc6190782c51a1780e17a4721fcc529a4786e8eb14e0a6000f7b2d20c4dcc70712b8b7cf5352478198001f465acb8c8b33472140c018952614d0a960,
0x3d49bc299527581fcf03830a6000f7b2e30c84c298d20fa4291b3a20a60019697a0fe14c3c18a20e1c4c2419422b85fe1a70a6000fa32d65c8e51f01a3206391b21615869d70878000cb5971072606103c2af5b6600388003e8cb59715d2ea610f03a23210389521647e199480ac5a86a8298007a8dc0fb25783d065f003b0007bcfa32e084056081d51f43dcef9e90768e82981d20c6190782c056a354a81c0cc5e86985e48a054001ef3e81fd4d1bd,
0xa083d33986044f51d73f64127a8299524482b8a99b033e56cd3a3e5ee1400032d30e644ae8530007bcfa02c05614c698507a8154baa377442b51fc27833068280006669512001d744f551b3fc0faf6cd3a270aa000fa32e3b29bceb07130c3c509a390f05e83f866534a54de9ba252155998507448d8563db7f8b85139a70a0000fa32d2ba5d4c21e081ce8949a3f0aa2b01b2d40aa000f78d20fa201c4078000cb5d73ac322780ae8710007bc1d9d9,
0xce7a8f01d6422588a71223ae6e8d81a78409203d9b143a140001f435ed59818366b05981180002a1411aa3a04615483215772054001ef65c6187899041e84c1d97546c764f53db1369bc691d644e1547f0665446b50683706a0d8aa855000cb4c240e3c041e1498a0cc000fa32d36069d5123e308628838550000aa080f14de08c428230007d196b2e0a00a8ddc1030c9bd079d910a4f8aab1037a574c701a3148f12019115a3d1f08500007bcfa32e,
0x34c46c898230007bcfa32d3b27a8f026f71cc90aea112c47583fa67044825058190470803dbcd598140c70190007d0d80fe2a66b5fb20d3760d8a4023000cb5971df03640ca71d7374141240bc31a0480c9a720eaa07f18a074d50b1b25032000f7a3a0267980d8233b27a8f026f2f4575089d629c6e8280bc20eb30d507b84004c0028c5301ec28000498f80fb023000cb8169bb29046d160854dee38dc0230a0574bab6a3c063409a4c026000f79f4,
0x15c0659fa3c6e07d9fd15304677cf301b0aa574baa3731a698d528c03ae145390e416115b02bf05804c001ef3e8cb5970ef314f851cc3641282c2a8941786348cb1f10a9bc3342014e568cf3600380b15b08f0aa0018db6a116d15de35a4ce0e83faa95225e8dd0cb29c80062866000cb8dd948236214e5a6f71c1558d88b060ef0c6a6763e1fda29716b40e9549ba6dc154001f465d081e50a740c834e08372b4d4c9418d2f46e8280550000edf21bb,
0x46a0661002970ae4504a0b03a901f082388899c23b510fe588070003de7c5fa8230f81147e1022464a03d9bb706eb869b513ccd81de3f7088220b8a9b39a08c001d7374904281ab4241140032e1786350e1a733ec94ba02320648cef9d762208c001ef33c0e9f229b3cc6f4dd3cd2501ecdd97a6c034c118003de764f526f2c41ede68505982f00e8003de7d1968ad480444ec9ea4de589089d635a8341b8361f64a4c71ba0a0064001ef3e8cb8a9013,
0x3a000f79f13e8cb4c3815888ef00634f3fa065c19ea7ea074c7a8c0522a4119bd3745388112816c2982220d2f2090e6a0b0180010907e552ded03a4106e75c9192811008c001f4798f35bd9b148275c7e40103a0000c98f0f6a300c8003de7d1e63cd6f66c4862413d60640026b4ced44b10153241fd1a8150000554618f21045cc5a3402a001e507b41a4681b8150007bc6a3c822c04c001f465acb8ac80e02afb4c1a0e426860099871c014d9215d,
0x1a6d450798706063c1f9923225197008237a4741b8a952ab10d48300000dcc5b7b4688f921c3645ca08d5077412769afa88522530440370007c4fa1163b48b8d720d04882ce6b0c2e22e01b8003e27d09e1383b4f20c923515c08837b0c2e22e01800065a5491e192472914c50230007d196a0e426860061527906491aa3915c08c1826f3b28f12298a018000c7a8c0461ec1180079a875209d71f90041800003a588f003048a08c001ef3d48f122b52,
0x23c83dd61d508e000f7bd47ea8dc7b9df3d2a4c1b97a1a6d444120f5c002d481ba4126a491c1b33c8f8ad1a608a000f785f106a341b80022c415bd9d73747dc1a0003de7d196a6f3b2214423d41ee76d321e20460c01b8343246449c23731e0ccbf81c0be850a607b35eb10180003de7d196b2e46a8e41f98970863c1a05f2a2ab0c218e35e560a98ad068000fa03746a0fc5718f2700dc001f465a648c893846e2a419a955886a41b8003de7d19697a,
0x18000f79f13e8cb41a1b108a648c893864e63c548477a8fd51b8f73be7a54985041e8513398701682c2a9e83ae5e90908237adb94aa822e2f806a8445100d00022e78c154001ef65c0680e189524aa8161a9474140001ef3e87a8eb047648844ac33c3603f8ce1ad40c11c001f446a0fc5718f270114000344720fdd718b31e755e691f48275c1a0003de7d1969923224e0c783408a7a8eb0472b05890885f06e6c0bf9533befd81a00065b0ccc39e0,
0x30ec919e32608c8d11d18b3122b4282402c484422baf08c000f7be03528456204b0f43ec3a8464b4118002cf0f4aa94a9a90a0000fa32d46a8e41fbae31663c2110c2a2610c73246f8c9c56b3c64c0d1379d910a218ed2407fa11508a336a3108d406e41644920b1839a0d0001aa332bc4228003aaf342391f53eff4ebbe0482899fc034000cb59715226e6491c83f31263968830000cb59700c30701c8c106054854180342a44dcc923907e624c72d1,
0x316bc4863433b4f35378460007d19728c782a5cc59890f42a108830068f51201e61762288603000076537b8e3acf287f2063380d0003e06986a8ec81b5969bcdd1d629c0c0001ef65acb88c10642a600180343246449c32731e11823bf57a88dc7b9df526141f01a90ccc9108b3c64c34da896741e02ccc20900a679738fd33602c0032d65d0ccc3acf41e6240d0660008e9480b00a0000f79f465acb9379d910a211ea2371ee5fc199db03899107a14,
0x422c91be1e603677ceb1b05be40c7f0340566b5929745508341d02441202c0032d30ec91be03008cc9d9e0670ee871088470f463d460300007d0d83e00681dc0023447462c580d602e19c001d90689bd4618f79aa801a00065a64599a3929e62c230003e8cb59718006064599a35472eb85698969c06cefab151840c53b852b48241d0300007d193b3c64c0c0c7847360118ec8344dea81e683000087108b510f5111503cd08e000fa1b07c09011a199,
0xccb3d1f9901588d41180065a41c8c98a10aae1379928630416780c000cb59700c0160a8dd98323683909a18060df0c39e004602c0032d06061d920344388442387a31ea30180003e86c0338340ee9011a23a7bc664c5b271acc99c28bb5e282c861083967684d26f0f4f3566034000cf192b272e8ccce091140c6b4338003de7d0119483b27a8f00364de845069d63606b47f0300007bcf89f465c02cc1a0e42686018152046648ec9ea3c08d5d726f,
0x3e876442a377c6f849f33308c0c016052108d1454a1963c458891983b429986a5540c70c338003770409f26f10a11c001ef2eedf18db102a3038c781a316030698233770409f26f10a08c001ef3e8cb41199108c0c11aba268a1f45602b0585a18f2dd2f4b84f40347c294df509b37a8a0d3a473b09bcdd1d52044a0671c34b88307a88e5ce08c001d93c09bd481d67d4479141d534eff01a00046e08ceca6f3ac7548f0230001198fba2060000fa32e,
0x316a796590837a63c3b9bb82055537885068000f79f40ee9bc400d21d017c8b1b11528b9551e83528883b8003b22152015533e2110489b70ad2c3b8003de7d0692dd1d07a02fa2e22c6c4338003de7d18db102a3038c781a31611c33a6f0688dd558663c02a4851161a40dcbd0340007bcfa32d322ccc2303046ae89a282b058c783b9e03aca408f0803aa3491b0ac068b841a0003de7d1f08801a4b74bd07b3d01fd492550be6f48b22e3621dc001ef,
0x70000f79f465a628c8a350582b5201113b278137a8d3ac2647dae813a19c001ef3e8cb41a18a32211818235744d14160ad63c900991d93c02b854a6f520ac1550803acfa8dec1f0ce0d0001ef3e8cb8332cf214640692352f4b741607f0f67a15829237a17d171163620d0000236520d03e3102a263c0d18b01808c0032d2b01dc0d18f31c5443e00065acb8c598a29eabcc00770007bd96b2e1a60d1921582c4844c8b3308cca11aa39300e899e07f,
0x5c21f463aac4009700e33104c000f79f465c348132e13010642312b3bec9d46b3c0bec988b091152098001ef1a4098130003e88e81c02b5c2098001ef3e8cb98db102a30382398f03462c060d306819c332cf29e428c80d246a5e96e82b0582b4f42e11580e0d522734cff4ec8264de0300005083277c1c0003de780eb28d5204787d8fe0be6a8ea83656881d069bd374c548109c19cba12e1a504c9e81c167386820359cd2e0a242002600025c1c25a,
0x42608c0632404c6ee0826f3b22141995537a2181a0d3422f811a2953160356080901600077acd5326481a0003de7d19702643c6c01a1aa4688e8c58770560b14c9920386408428d31eae4691df077064f52e104c001972af222600d694f41af201b2cd2946f41a0003de7c4fa32d65c34cb1211360098d53e0222764d6a6f40c8344019c0483499e20964e64423235300e8815ab10a8b84130003de7d11a23a3160ac162a852ae15048261ee429d1054,
0xfa31cad1fa4b8e8d3204966876ccc23209200193b3c64c0d063a004c8188edb120800001a29270a82c1c170396514529c240c0d00006e0d09ac1c0003e20d0a283841082da81c1184568b5064068000119cb2e00e0001c2410730b81c73f47f47a8145c80d0001ef3e2348ec0a12e01b93586852407011ae90ca0448894f5d0e884cb1204c000f89cc202720fe818028ba0118003e82b8d8a1f0180011a29531603560809012000f7b2e016fb4c320f,
0x7d1468260fa2b04d9533bef6d23a22350100de8eb092001149f93d0100001ef3e8cb8c901c320a34130ac13654cefa4735087cde8eb068001562363be098001ef3e86ee080471f4555379bd10c7641980909af68158ad01a62de423903487c0e18f51a4f19c8d21420e0b800d0007c596b2e01a458c781a018a941310a300e895819208062888849068191490995d00442bb50168730068003e2e141c0a56168340f8640007081a20a4182581a000,
0x188f48b1eb0ce000f7ac14947ac338003decb81a239316124c490a25611869327678c982b83c1a87ad1e8660007d08b03c0182b152a3f3be0f0001bd1d615c0000c54a59c1e1df4a48fcf422233c8292d9c237e4041e0003de1242f9160ae3483e8f71008d8ed8c74c8124001f40ae031528653be8d8563db48e888201a80ae0004dad90ca000f89bd1ae1a4759554dee147b90a43226ded20b2b48d8119983b65c1320b80883d53a2e61b02d4fe857,
0xa426dc295a46c82ccc1db0469907a8c72e02e1730b53fa0500c2e8094000f7b2e6485880684a46a8e8c901c320198de857234ae4c780d000a8c500660007bcfa02c15a1991a295316e1504a0b0ce6f46b8572aa9bc7b90a432765d1068218458c784a5720701186d2e05e463b6e3f4724250003e21105c30b666c9d9e3260d659dc41983b6bc5324381ea9f0812e734afe0e12fc0da000368354d6835e506b0007bc6a05f210ae4c78680007bc3387f,
0xca000f78570a477d4685f54aad110b7b0a4001d7192270958f40520007bd970d30a46480e13831e068bf9892b8140280004720fcc598f094148001ef468a542818b09463c1f992038440132b906a15d06a9f14c140001ef210544864331a8588250003decb8c320f1a60358842e8165442393e6909bcc78f7214864bfba20388d42529570a82c118143fa061d086b2e0034001f12b48d8cc1db4c83d4639701702d5730180007c40a0185d0050001f1,
0x52a040d4869108149379b90886491cbae836754910080007bc9c2e031ea495505d088000f7b2d2a23ecc78a207e64593b3c0966fd2d01e000a55621a9020000fa32e2c41487b80851a5fda798f2a24e0c923975c624ea8264c826c1a9af3c4a55069700d4294a10080007bcf89f465a17c9e18f3d00fcc919102c155939fd678c980401e0ca6f46b91d4de694e69d92f2c60220b8362fbdfc30b5f8114e12744f6830081bf4b40200023d316ded1a065,
0x8443193984648cf1931c2042818d48ab14a040349df5aa0dc5704c01a000f7b2d65c0348c106054854c000846a8e9dc9923226a49c32758463c0f0f72fe754ed81c4de99107a14066788c3b24678c98221bd23a115c187a0963ec3a9bf4b4020001f13e87a03d8552cebc98299804807d04a0b33c248e69535e8fbc228005aeb803d844000d20424331cc9bd921b96783f8e10a540c078001f465a2b45805041e851339870441b9922094160200f07a,
0x3c87c1923a0cc078001ef3e80b010908316ded1a2395aa0d0540320007bd96b2e31e068c5a3d260ac0c518064ecf1931c240c6b5a69623d60f0108003de7d196b2e7906491aa390560b00f0112c43503faa53be8d8c494f314c9d9e326078078001ef3e27d1969ea1a0d352e1b035a3d50320d3840917520b314691b6b3e5d0044088003decb89590c300e886a236706b781907a5aa078001f465acb88c10642a548c03c83248d51c83f75c624c798e,
0x41ec90098f7214864c03a203c6f46b94a2aa9bde41923b23691aa3945b00852b85728cf19297441a82c08b276e46601ab6d6dc588c530d030790fd00d0007bcfa32d0640b0080a5150e150320b384db59e0b464eca19618e654068bf98b0bc0714f962092078001ef3e815c6901e0640ac160ac042f20c92390225883f8671a804d529df7b6ff11104035004c001f443e0848418b6f6e011a1534ba6c05426f45ace45f1b90420011aa3a32419819000,
0x99db04447786e6058213168d11f02d036489fb8210008f48418f3d0a31c187a042001e419275c06cef9e620604d33c4401a6e49381e0007bcfa0d32f41fc6a2d921829cc7a8c026000f79f4238464a4152376f20c93ae46a8e40d9df3cc40c06a670560b0048117fc5e8c787f1a8a316c8a7012000fa02207a82ce600d0007bcfa02b058044b107f1a8b64860a731ea30048000104708c80d377040aaa6f37a21819a5d0120200032d65c034c3310,
0x64c62593846012000dc1b924e0c8001ef65a34cb10213168d11c81a32263d93a1722ecf19337b14859ce0a06418f2935c446826e40c8003de7d009a354746481681b3be798818191a65881098b03463d0b9176f629d6b8130008f4841e8042000fa2676c0b822234f35e0656b8190007d0568b0042f20c901e75c4040d9df3cc6e48181388899c098003de0846996204462d1e9083d0084001ef3e8cb91a2390340b40e18d31e06cefaac22e40c53822,
0x31606e221b91ae5391e9d7012000f89f465acb8043ed30683909a180126f46b8572aa9be221bb0669ad338192a44688e82230ed44c798b2c4a30f40ce0400a5e50554b882d0320d33a73584af603e3d51d0080007bcfa3c83248d51cbae05606cf31030265e86991c022064001ef3e83509a10c24aef8c78c95188012e0a7662ab00980065acb80498764804cdd9552360c937c4406621935a6702a065e4192218b051c98f518291e520638259cad325,
0x3245489c19128c63cac20f866071a417f01a0019683f75c63c21151308638ac00d000cb5973ed30683909a180126eca403230f111be015012000f79f4012f20c9235472eb80d9df3cc40c0c91c23252006a6b4ce0ac160132f47a9a68d04b83d40f0205182f5751c2410b90090090007d0103ca416819b69c25ea080001f465ac91be1586522b8c5328264cf1a381e0007d1969876f80545744422c6e46b8b12020780c80065a548c39466f88e5d7015,
0x65cc8190b1965ecdc013c7326e3412a7107c0200223447401803802000cb59700e0166f00400901a61907a130206ee080472aa9bcc21bd10cdf0ac18e03462c8b00c4741340400065acb8091846f8560c701a316628a79807440408e1303248d40f07f69ae0c080003de7d1968d3322128b12350fe0b1580574321a008116152040001ef8165449f11969063c698f7214864bfba20382cc1601070a82c0a0233fa06035ba12e0048001ef65a4181500d,
0x3c8324a527638c668d5a074185b41201f05c00cce9c23520d505a6f604a007d1cc15475579b0f3ce6914580d000801b43a64b8030001ef20c8549c407352ee46a3612783e4ec1df1929be14a003aada4b780b000912149e1014000f79eb7743e5321dd012000f89f415c1d037b9f22483535a930d8029058080007bcf89f415c1fcab0b90e81bda820741a1b0480ff5cc28c0788d4b401c0028d73c018001ef028180fe936318688ffa023e072802000,
0x3aa2a979bdb61e79cd228b006000f89f451aa48ef82647ef6d1102901c790648c68084693b18238c6ad57a9140e830e102406a70d04a0b1f4c081d1cc7945a53584116a7f4070003e27d0fd2004b87259b0cd0509690682406a09d058fa5b67303197901c000fa32e300abcde00d51aa48131a94440a4070c94009719b0284b48344f8351f4034001ef3e27d0a527639e718cd20704807c1aa0b1f47304f9794b4104079fd5cc2d4070003de7c4fa00c,
0x7a0038000433be4f0078003e8ec4af9575422a1da9882a69cdd81a06d2038001ef3e8cb801b1c01a4190a9387626a5dc8d42be55d612a12782a0c49e92a6d1153887006000f7b2e320fa18f95768a26d8f0d27d4840068003decb59700b2fc618c80f14e25d4c701a5726286910f0063f07c9c61a87ad0627678a70c7f8030007bcf89f43800340700c3c8324634042349d96398238c668d5aaf40e830b69bc3840900f83505c00ce1a0b1f49bd811cc,
0x3de3dcbf93c3aa76c6a2642acce0f105c5bc168849391b6038001ef3e27d1972a176255caf9880726245440468800dbf39533421cd02e754e824ce9e90483dd03bab0060000180e4e09bc4213c296974768030007548f9223a875870a4001c000f79f165acb801956670ed8e7b350b8468fd1fd01c6407897531c0695c98a1a45e86f131318688009ec3ca7fc018003e2004f99f23a00040032e20c854d4bb958403a0380f51b0a4c496d3561c93c277,
0x27c6501b15802a000fa32d31c5605407a2a6b84b81973984440a8003de7d01601202685d9db7b052935d7a004b8e98090003d01660201a31604c000123d08e0fb9ab024000fa2176766ac14a3875e8012e3a6024000fa1ad3546c08881000098d3136801c0018e00d016000f8b2e2304190a938352ee56100380e0380595639ecd47e1fd01ea36149892da6ac392784eef480180065acb8071df3b0a36149892dab40d598e4ee560ba8f21e625407000,
0x65acb8ef81c00a4e07d1b8484098c002f03cebcfd2004b8188270cc66cbb903a914b40900f88c41282c0aae62fae5c5a93e1ec1ccb80150007d1d22581580780032e2f8fb4c180245846d0982d6b2f3c898a43706090495a246f0d032e70500152e29118c014001ef65c3488c11b3061e46782d2b4970e0bba5cee907a81c000cb4c71913284e80c8003e8cb89e14c31a0e85395a03000196b2e5dc9081334c0745f9f6a711f40bd2d08c5cc2d40a951,
0x32e02a014ad02637040c7b9002f870401206414b8dac828074694c125c5223fc630050000147d09b370014001f400a29cea90300a000f89f4
]
private def chunks_0_1 : List Nat := c_0_1_0
private def exp_0_1 : List (Nat × (Nat × Nat)) := [
(998,0x0,0x1000002000000020400000004000000000000000),
(1082,0x400004000000004040001000000000000,0x200000),
(1084,0x10000000000000001000000000,0x3000200000000000000500000200000000),
(1085,0x766000000000000000000000000000,0x1000000000000c0),
(941,0x30000010000000000000000010000000,0x0),
(940,0x404000040000000000000000000000,0x20000200200200200000000000),
(1086,0x30000010000000000000000020000000,0x800200000000000400000000000000000),
(1089,0x10,0x20000202000000201000000000),
(747,0x400000000004204042000000000000000,0x22002020000000200000000),
(1091,0x405,0x100000001000),
(219,0x30000010100000000000001000001000,0x400),
(288,0x100100020200000200000000000000000,0x40000000010100000000000000000000000),
(437,0x20000010100000000000000020000000,0x100000002000080),
(604,0x20000000000000000000000000,0x20000000020002000002000000c0),
(548,0x20000000000000000020000000,0x2000000200000000000001),
(758,0x30000010000000000000000020000000,0x2000000),
(830,0x300000020000000000000000020000000,0x0),
(898,0x400000000600002000000000000000,0x1000000000000000000000000000000000000000),
(433,0x10000000000000000000000000,0x3800200000040000000500000000000000),
(228,0x5,0x2000000000404000004000000000000000),
(466,0x400004000004004000000000000000000,0x11001000000000),
(351,0x10100000000000000014000000,0x100000002000080),
(90,0x600004000000002004000000000000000,0x800400000000000000600000020000000),
(21,0x10,0x400050000000),
(217,0x20000000000000000400000000,0x20000000020002000000000000c0),
(78,0x2000000000000000000000000000,0x20000002200000000000000000),
(128,0x2000000,0x440000000400000000000000000),
(136,0x30000010000000000000000000000000,0x440000000400000000002000000),
(80,0x100002000200000000000000000000000,0x2000000000200000000),
(111,0x500000000002700000000000000000,0x4000500000000000000),
(188,0x400000000,0x200000202000000000000000),
(48,0x2020200000000000000000000004,0x2000200000200000000),
(127,0x10001000100000000000000000000000,0x10000000000100000200000001),
(154,0x10001000100000000000000000000000,0x1000000000200000000),
(220,0x2000000000000000000000000000,0x80000000000002000000000200000000),
(160,0x0,0x10001000001010001000000000004000),
(244,0x0,0x11001000100000),
(325,0x2000000000000000000,0x20000000000000000010001000),
(87,0x2000020000000000000000000000,0x200200800800002000042000000),
(222,0x800080000000000000000000000,0x2004004000000000000000000000000),
(26,0x404,0x20000000001000001100000000000000),
(223,0x400000000000404000000000000000,0x20020000000000000000001000),
(163,0x10010000000000000000000000004,0x10000001100001001100000600000000),
(44,0x30000010000000000000000000000400,0x100000001000000200000000),
(274,0x100000000000000000,0x8000101000000000000000000000000),
(85,0x406000000000000000000000000000,0x400000000000000600000000002000000),
(25,0x6000000,0x10000000000000),
(71,0x400040040000000000000000000000,0x200000000012000000),
(96,0x310100200000000000000004200000000,0x1010010000001000000000000000),
(157,0x100002000000000000000000000000000,0x2200000000402000000),
(117,0x2000002000000000000000000000,0x2000000000400000000),
(22,0x10000010010000000000004200000404,0x100000001100000400004000),
(148,0x2000020000000000000000000000,0x2000000000400000000),
(179,0x400000000060020000000000000000,0x2000000000000000000000000000000000000000),
(83,0x100000000000000000,0x110000000001000001000202000),
(62,0x10100000000000000014000000,0x100000000000080),
(65,0x100000000000000000000404,0x20000000000000001100000000000000),
(58,0x330100020000000000000000000000000,0x0),
(112,0x30400010000000404000000000000000,0x200002020000000000010000000000000),
(119,0x30000000100000000000000000000000,0x10000100000110001002000001),
(82,0x400000000000404000000000000000,0x20000000000000000010001000),
(28,0x100000020000000000000000014000000,0x2000000200000000000000000000),
(69,0x700000010000000000000000000000,0x400000020000000600000000000000000),
(47,0x700000000000000000000000000000,0x100400000030000000600000000000000000),
(55,0x14,0x20200022000000001400000000),
(99,0x200000200020000000000000000000014,0x22200002000000001600000000),
(37,0x10000000000001100000004040000000,0x1000000000004000),
(19,0x10000000,0x480040000000),
(16,0x20020000000000020000010000000,0x100002002000202000010001002000000),
(32,0x1000000040040000000000000000000000,0x400000004000000000000),
(49,0x130000000000000000000000000000,0x110000000000000000300000000000001),
(31,0x200000020000000000000100000100000,0x100000002000000000000040400000000),
(1,0x4,0x400000000000000),
(3,0x1002000020000000000000010000000,0x800800000080042000000),
(5,0x1000000000000004400000004040000000,0x4000000000000000),
(6,0x400004000000000,0x40040040004040010001000000000),
(7,0x1000000000040000000000000000000214,0x40040000044004000001000000400),
(8,0x400000000000000000000001,0x2000000000000400004000000000000000),
(9,0x1000000000040000400000000002000200,0x4000000000004010000000000000),
(11,0x1000000000000,0x1000000000000000040000004000000000),
(12,0x10100000100000001000000000000000,0xc0000000010000000000010000210000000),
(14,0x200000500000000000000000000000,0x20000000000040005000400000004000),
(0,0x2c000000000000000000000000000000000,0x0),
(2,0x10300010500000402c00001040000004,0x40000000000240000844310000210000400),
(10,0x10100000100000003000000000000000,0x40000000010000000000010000210000000),
(13,0x400040404000400000008000000000000,0x1000000000000000040000000000000000),
(15,0x0,0x80000000000002000000000a00000000),
(18,0x0,0x440400400014000000000000),
(17,0x1000000040000000000000000000000000,0x40400000014004200000000),
(23,0x205400400000000000000000000000,0x1000000404202000),
(24,0x40400000000000000000000000,0x400000000000000600000000014000000),
(29,0x3030200400000004000000000000000000,0x10000001000000000010000000),
(4,0x1000310440400004102020004042020000,0xc00040000040402441314000634004001)
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem chk_0_1 : blockCheck 11 11 2047 127 1145 65 0x3000000000000000000000003dbec00000000001bc80480010100000016180100100000400003b938020012a3000010000121800000303002032ab0011080040248000c30c32c00c30010030c00082082000001c41cdc001dcc40008019990c00c01c01181d199199025100412064080000000400010514400400000000c2000000000000c400cc0088800000000c000000080000000000002e000213284d10000000000000000000000000000000440000400000000004000000000004000000004004204000020161125960ecaceebeec09041027012006092046cccebeec000000000000000000018506140000000010100000000010002022c7086e00040888101000000000af7f747707000028000ae7f777707028010068077777c777000031800277f77733031351003cf2cba8b06800000001dd000002222032259659609659ed90d86196586506effcffeeeeee000000000000000200000000000000080002000008000000200000000000000000000000080000000000000080000000000002a0a81a28428c80069800010a607070677657302455710377377067700470000017070007503304000000700000000007272772643776f16f0c0c80760404c072031012370000013334000177040003ffdf6bc3fca06d6b12808 0x7bbff6efffdef8fd88fed6bfbfbf7f37fddb2e0e4f924bef08210c037f7829677fd7ec892fff3efc13c5be24ef7c3faf0d9300b7819 F_0 known_0_1 chunks_0_1 exp_0_1 = true := by decide +kernel
private def known_0_2 : List (Nat × Nat) := known_0_1 ++ exp_0_1.map Prod.snd

private def c_0_2_0 : List Nat := [
0x4f803c0047a487536cc9acb320017fc7a54f70921a4a1c4e5ab799054b70c0047a3a69192739771f3b05cd343b12cc5ddc20011e90c5ab46d10553ab26409f1571e248d5352739771f3b05cd343b12cc5da36000beee15c330aaaa20d229fa0b5b986608476220800616dd5c40870d20756db20882aba208008f490ea6db13592cd575b663109a7e82fb28dd6e18008f4a96e098598c90e59db1b840017dc9597e1989330bb280b6133734f8160c5c95,
0x9fa74ec8c415c17081c5c063345434b0b2ce0017fc7a487535250e2ae6b82cc1909fa0017d9d3b22615705c06bb455768d7616dd4c18870d321e16b73074e216b4b398c85ae0c41000bed7f4798f570ecc9d330a919529674893b0ee26aa686e8cc995966920b012198c761f0920b26af91c167000bf97fdb1af52ce635b642d3f6208e81b08bc079d85c164e2f0550f10b4348584007e071967000a5cb393274e160002fb0cc499b9b0b01e1621318b,
0xae60011fd349673190b13f538caab9a180845b0b6000b84a9ebd0005fcaaac9b734705b09f2be31b4915d16c000bf97fc791d029ae19851b003cec2e0b268e09f2be8bc77271244ae60023ca574b694ccad15000a34b3db342e59c002fb7c12565fd325db2fc002fb0676f5aa441000cbd81ae9606002d9a1746c0023d5bc354cbe6d4d24f0a05acd9d93d3a2dfc952cf52d2d2564c674cb38008f459d2f25f96659c0047a2ce9692b1d32ce0011b167,
0x8028868a96c00117e9f5344169e2b996c80324cb6000b634d2765340009e26f5733165b200d152d80023d25e4bf2ce9f0005ff1e63d23f4d54d259cc642c4fd4e5a16545b121d4d49478993b2bb794915cd3e3e23890c2ae63109817d946ea5b0002e0a7d1740c5258bc2e6ab341a7c0017f05513b4c58caa80d2e9ede0005fcbfd52d9372ae5ac13455b22c058c5da7cd087c13e1d313a9f0005f71ea7b57a3b0918c29202d85b0002fb24c03d8582d,
0x2d80017f4798f474cf1243494959572b964ecae1c2e0972b9ede42402b096c152516f6f5352533fa9050b096b780017dc7938a7312392172efb9545afb7a0017daff8f36f1351c5398486ca8e9470fb8d0abab780017fc793fa90523a5bb2a3a6d49e57c6aeade0005ff1eaab1d33c490d57218b8638a1dcb9aac002a6da23b0791702b98bd558004798f51a648cb34171f12fa6191ecad2752d9260017dc796c2d901096c8d324659a0b8f89e2b9a61,
0x7d33315453108cc81572af46b710000e12e4c84b90008f291ecab8b72e4fd4e5826556bd545c10011e4fea47b2b389c589663c9055ca410011e5351c548f655c5b9727ea72c12a76556bd545bd000bed7f2ff8f50fdb0abf568ab18cb200542b95731c63cc2d5c90d13ef75b98050cd092ab0154a4a0e12c3395f4965c8b7aac0017f2ff8f45b2b9abf568ab18cb200542b98e31e6176501690d6e6f76ab252b795352d57a3b0616122e008564c0ac33,
0x52ea1217c405106956cb9554c004da373b3001a2ec251ec5c80013f5385c870ba76422b89f8001762e4f8d56000bfe3cd2427ea719555648e96c74b8b3434942332055e9e917d240007b0ca99d2e5558005957d27b1692a86d74c5700bba11490002fe8f45b19432c49c74cf1243495559208551f0e629283b0910958300613edccb60008f31e920a6ab7a94ae1dc132a674f61727d2b49b252457371120800b86861572b264170c005c132a674f6172,
0x13ef75b98661827c44aae06515fd2703b0011e86083e9c68617025280c304002fb8f40eeb982112a30671dab5c094a0303b000bfc710e89ec304002fe5ff1e8f21f15c0dc671b5a57ead156252632c80150ae8bcc2c4d89fb28dcc60c2d8760544ac2512a0023cc7a650cb1271d33c52f121a4ab4094acd83b3fa8fd2d83b0011e535524aace629283b71691cca99d27e859f49b42e4ba09942f0760017f2bf090dad842e00a3420da0005fd14a663aa,
0x5c0f609f8005f6bf97fc7a43285d3c0699936d96e2f1250c653fad60554a44fa4aa804fea809549d5c59402528f0cc27bd88fc0844a80028051cc2947000a956898527e0017f3317300344f800aa0d6aa694028e6144a8005f6bfe3cc7a51aa566934d6a8f827383b9e8bb585b7515cc6590869a720bd05b277151a67224a48917cfc25eaa33a01d8005f6bf97fc7aac124e2fd3ea692cd05a4998c9e26f3dc3165b01db61568ab18c82a15cc718590d,
0x49474cec24649cca09016c01a13d7038fad85c9a7a5a9f8d3a08b6590809461c333680001b03830a5c8002fb7b11f81096c000bfa3cc5f8d32451ccb38f91b130b1557e83c9546d27e0023d095a7c97e2fcb38d2254002fb5fd58176d22306c5585abf12b17e304699232cd07c7c8d918ab6895000255408876a64fd60ad15972cd079855e24a034d4d6830b54c8950011e89fa43a9b6c6a84b35e24fc0014727e4fc002fb8f5500ca24e4b4ca1ae821,
0x69cd4c192816ea86681c9390f1fd3c0698f0fc98cb2057eab26482a4f8dcd8f134511708b934f9c73f012c8482230e199360eca721386f0e4704fd98f2841d8002fe30a0d9a7ce39f80964241181430e1993653877944288000bf84f07948109ca506f0e47054e0005108223aadf8ef151440005d44662a1af0c4a200021444a8409a1340007a10214e4bc000ef1ab310510ef0005f6bf97fc7a62aafd07a780d3321564c9632dd53f82a90ee01b989f,
0x656480b62e06e31ae48c887e55eae10764b4085a7a880701d8002fb5fcbfe3d18554a1d92d02169ea201b02a068c79bac876e6dad4088769b675ae825a8d6fd9ca167e483d5f855812e3c178396307722b8a41c6b54c53a65189edf0a2f5742f45e23884a3cdf900055859df90008f323d30b71000865f92ac6d6001a6b59b3b51866a596721f10a317704ae1b28001720e1c7ad1000bf98cb210d282d07a8157ed364f409a8cdd59c82f5100017f2ff,
0x81caf95ca381820021d8734107588c9af3c65fe2a0005f6bf97fc7a8a838817dbe43167529281a0717410c576d675a4a8259090961da0814aba88cc48890001aa5a0b79254002fe69d09279cf102b0962e8000e620612a080d82d45b1a78ae0017f3e092af5c12aac84b211a743b40e8203987c3ad150002fe0ac130d59ee35e5321d8000e675866a590f8c5dc12b8822000cb9ab3ac528eb0006830ed3d3f20015585ba88000bee3d1d33b091927328,
0x820017f41140e8323ac760d34c8b3d0357e21e2f42d07c304002fb8f2bb69118360cc2c8a13f0ed2cd0bc69b62a069a4e1488d358aaf0585529af1412926183b0005fcbfe3d5b65b8b5a39c743689243b243a9a92993b2b662e602aa0f2689e034d2d632c824882a0689f26331c63cdd5ee9e24ff21c8b005510fc9701f107d12060b4d6a609612c3b8a881c3b00050340c60c5469d1fc1236b6e6304002fe8f2e2e12a4704a7f6951ec6a8f8060a6a,
0x4b21f0609b4000c20a4b8a720a956a5ab6ba35cbf0733ac3352c87c182524002074191d4294764f14c89580f30676cf990d166f74bf00028281d064750a412a3b1843ac4aca21f92920003986e3ac504002fe8f33b12226a3b86552dc827c2aa15f38f47003479b081e6001043175beaf18f8c1000bed7f47960cc2c79926228761ee9205c0304208733ac1b9c54ec4889a8ee17e8168e15f04100081d064750831d834d32a064ac439f385a58c1f201,
0x40e3352c88164ce6d7738134ea7912abf0a34d4f98410009356fb26b72a0161000082e442506e40e104002fb5fd1e6762444d4770ca9992c096c909d87c2481702d257d4d51c593b57700da0005fc758ef2c02922052e8d162e524002074191d63b12b3f24a4a2218308b8cb1b5f6a4660b6949000bfa3d018638c782090f1e6524da2074191d63b12b402758ef1f91eab01301845c76e580a8008200126adfb72a018fb0157880400073282759c50cd,
0x56897571b1962cc50780f0000bfda8d035689758cb006023c22a0006b210624000af570ad5838632ad24cdc0b22b820880030b02ee140b000bf97f988308b0171b005f8c054b40e000614c0aa75c16aee02d1568c660580041f1d897a1e6be0015a1676bc0017d9233366108930b24c60ced9425e00023cc699231f259c8f4c2524002fb8f517e4453448d1ce59c746e2924da57b638104eb1de2928509199b308528a21f90820017dafe082851082c2,
0x4f8c7a1fdac03ec21bad9484b0907a879310104002fe5ff1e820b4e6a60cab9a81306761a8d038f0b815fab48eec659002a4f8c718f43f0df5e968b4f9c694812b5a1866209696333676ca10410007e4de14225a0017f07913d09061c334644b4618005fd1e8c29de5801e612594616dd6799148fe3611ba521e0075ef02f8b01be2f0c38670b81286f000cee06a821e00017dafe8f496810c0b822779600f0502d35acd9d93c104208005fed4681c54,
0x3c66bccf94a0de0017f33b5801e44f424b28c2e79c0d4105fd688d830a5fc0024d5be8058d40d000bee3d1232fec59202722fe0017dc7a31e30d041232242a58330b9e71755c1140c4c59eea72676614f40d846e8c92903e55cd699d8008f55e968b4f4649481f35a67600126adf402c8c618005f6bf9ee3d804b6b00fb086eb65212c240f26bcc78f50de0017dafe5fe759782084291d5afa78a64105ee3d8aea08540b4e6a340c192b4632c8015025,
0x5f6bb8f999324cb9985c1100104605c488160017f2196a24d15fc54000bf97fac035eaf18db1e5620a98cb215250c92cd9d502865a8ab48640017db1a5dcde009814616b99bf02d6d50c95a432000c0503a082fe2059d8005fe9356fb016016e54b301000bed03a08736fdd4159d2fe9658b3005dc5fc0024d5bec058080069b67547259b72e6d6f97f000bf97fb4e6a60c940a196a340d3c53257ead2b9934632c80ec02a4f8c718f43f0e41bd7017f,
0x8e81bd40a196a340d5a319054c795e1af31e97440ab8644821842dd13e1bc00359b3a1bd03a080f81bc0047a8ead7e96c918be90ebdb1e5786bcc78b257027d8406f000bed7f2ff8f5535273286565262fd3448d1ce59c7449210437a5a042f619dc488ea9356fdb9816b01912bc636c795882a634c85490410008422a4769b4a05a6d9d93d02e058005fc81d040817370c9084549b4a054db59b3a895452591f10459331f030a193ec4c8449e624000,
0x11ea479af2983f0ff9ee72339495a6254e0e2928b0418c8ed5d565d4b8d2b5275f9676862823dc0017f05691f495c8c8f000ad1af4996bc0017f2ff632c801527c63c3f0cf9e329523c002fe5fed39a9a816a340d5a3196400a93e31e87e1ca2b9af3c667ca5458000bfd288b6628c5875c57000bf97fac08901bda9a81432d455a319054c795e1af31eae18330822427d040b20de000eb2f03108215c0b261027e240008d34d22fc0b000bf97fcb3,
0x92a00103a085d41f182358b3aa0a478005fe7b903a085e01f040d9d7af4b140ae0b308dcc80e26280017fa5116cbf58b31452c7b8002ff0de7b8eb2f04109445b2fd62cc514b06f000bf97f9ee40e8217507cb3af5d4083014a865a8b004f14c95a255632c81ac02a4f89758e31e69d0fc393232252b8c7c240f27b80030b8ba45002bdd6460017dafe5ff1ea3ab5fa5b4ca48c5f91090dcbc58042d798cb200549f18f1e23dc9445b316628bf54b1ee,
0x5fcb015e18f5702c98320822459c002fe5ff1e63d52d92317e444c648e90cfea6a38a654ced27628b022414e2cea05a8ab46320a98f2bc31eae18330822427d040b229c0017dc7969ad4ece8216bc95cb3b19640f853e2d258c788f622f1b8abad59670006bd5e14e6367f93e14c3c4538002fb8f2c50eb48f8b0085af3196409f0f149995cd36ce9674aef85692c63d88bc6e2aeb56c5000281a07255412555d4bf25700033e720a7499000c11ac282,
0x6a4a39820008f31e8232b40d349698b51716a0523b4d7b27f52b5bf4d41610b19533af8614a2f998aa1743aa3d96ed502a763078a5e27a0b00017f2ff636c793e02a63211a92c528503e1af0005fcbfd601af578c6d8f27c0547898c94c08c7fe9292f8a4b48002fe5fe81d042ea0f8f6540c95432d45602b435ec655e02a63c538002fe0de53905a0fa66a042a8f86d4d4eceb98954b48eb31440e8203e06f0011d5afb1400059cf720741020569000,
0x71681d042475d41f0feb227b2f5d3525d50271529237a5838970598320d7c002fe5fe7b903a085d41f1ecbd75020c052b51600ad12aa5d632c81b402a4f80958e18b87eab03933e8490943c80b31ec207ab5800001802b737ba0b08a30b67c0017f2ff3ac5398a278a5b4ca48c5f98cb4a2c35e0b0c659002a4f8c714c28195d40dac19f5d4b8c3933e34f101452d2000d35acbd903cc119f1e64183352cb175300014c27d500798f30005d41f182358,
0x4bb046dcb1f6e4c993e82a630c81492b564a4f4002fe0deb49afa0b41f4cd8a4da5021547c207410d4dacd258504e468a5d822c7db92bc0de0023d278a5b4c9af4918be90dafc293dcfd503a08734a094f34d6a6d65470d14bb0458035f000bf97fc798f4b015e18f570c198409f01a02c5953171681d042475cc7f59126a4ba715a9dac4a4a06d9a37a58ad1702e7b30c64c80385266b25e3a95730a4002fe5ff1e63d358580af0c7ab861027c058b2,
0x4a4d364202e6d30c5eeabd07d1783b0005f6bf97fc7aa6445034b190542ba90834638d45babdd558045b98410de650d407646e949a6c846d30c55e83e8bc1bc002fe5fe26c77c5e0ec0023d25a48c8dd689851b0225aa45e04635c1f4330de001a9c5d0820017f47a32c6a81d8950ed580209d3494c9d95b318171ce59c744921bd0a2108a936940b4d6a6d65ec81e27a9e09a0551f0e6292c2500c011ba33e0760017f2ffa671da3aa0727a1f0eb0d1,
0x69ad4db2823357094398c1000bf80e0157bb09678b4e6a81cc6ba8b35e6ade233b05e4655c3de41096459b82182000ca0760ec001468a86a826c002fb5fcd455baac9913249a375022dcc3b3196430d83c822182c784db4e6a60900ac250ec0017f2ff8f4069acc40b0c071292bda78f751ba93012ea00e82f7bc304002fe112056128739e26bcd5abc128c05f589b000d35acd9d909446890d75161cde21ab0f8964668c11120017f2ff8f40a83b237,
0x5f6bf97fc7a04296ad9b6b4408dd5bcc96e69181b185172b45c7b19642a9dad35dae2a4c638236730cc1784f20af79c0515292dc51fa1645f31edd93274c1d8002fb5fd1eab025f91d3e524a504f14da39b2865709a819224945253e1833b117c88b066165b17006f3ba2e49209b6a2add564c89924d1baa7f022dcc3b24671ea9c60b5aae321011b4e84a96839a375a2c661b0c70f30ccd79ab20aced8f2bc0de0017dafe9f88dd68b2186c1e4110c1,
0x642e3c17aa77bc415acb650306accbb8058042d981db53c42c002fe20aae16018f356ac43e259410c416fa828744140033b32ecc141105000bed7f47a330481700764e24a0a19851724f52d20948ce3d53b5aae208e1984f20ae003b0005fcbfda73530832100093d71e3a1ad2bd54e8449e8005f60863fad2000bf97f87669cd4e3f8419e76cdb5ab4003210ee8b971e4f4741e46b4ab95eaa741a1d80042e9c6ac89e8005fe3a06c1e4788a3c60800,
0x1820023d24e650cacb62d2b66dad5bcc96e64d13f8764913f060c8469c41578ae03b01d8003547c000460b2127a2549454021686104ad1182000ec22046eb446c18527a0017d82f27a7611b8c12403040014053a5e5e213d000614ee94321600011c250e6414c29431ae8dc828005f6414921793b0414002fe8f442cec22046e2e5232d106ca2dc7b21788a9c17bde20ad94d5997580521981f953c414002fe8f49c494540280a750c209172f106e246,
0x5f71e63d16c5a56cdb5ab7992dcd3f9794bebc494540280a76a842a430824920b97894bd53b9868b3c5aa0dc632c8417bde47ee3d8825b4ae748bc8008f330117dbb62132895247442c400047940c91e673366200028c00b8d6e02488186b34566022f98f6eddc3d40d08fc002fb5fcbfcec22046eb809203620b3c6128f668b0d549a7a3125e40034e6a8414828008f329c6e28b632c85e250a05ef7860a5b4ae748828009808bd1fdbb254b189932a,
0x632c859e50a05e3052d9d2b1c95e35bd77bd2440cb80014f7d700b920a41400001048e2cc00005fd1e64202394e371a710584aaf553b1964206439d0a7003040c25b6b274929a4433a45d1c1383907f941148688e75d8adf20a0017dc7912abc494540280a76a842a430824920b9a5ea9e8c3458d60903980b922d51c00dc030c85ac98048e96dcbcc74886c04a8003a4602605bb7acd25741800011e52999d22e8e09c1c83fc954a41802dae1cc0000,
0x30e000c80b7b00640016c5a4b805cdb36d6e6264b739089fc11c250e60618f0896d30c5592ae6327901703e7ba224002fe1ae37145b197882268d2c0410c04cb9d4290224002fb5fd1e92faf1251500a029d62b4bc923c456eab264b45268dce4227f0e606218b1e7003704f819632f628d00b410ca044ac060265cea14820a000bcb286589418aab75593249a3734fe601a7354047094828957b0f7c0c80a700254002fb8f27611023724932c6e28b,
0x5f6bf97fc7a6ea0443b54d494c9d95b3173027d2831556eab2649349a6dcd3fbe07ae08dc04844ad0941500a69c1cc0c319642d655a5159816ec2e99c1130ec298448663057880a000bf90451335665d6028266a2240047a490f742e9ac8768228987b32e174002fe0a611089a114308be65a8b1124c82e8683d2174003d4470228448005f71e83b1943509204aa5269ad4dac9053b04900cb285a4226d993456e1d80025062aadd564c96e69fc11c25,
0xb6317d2224311558037aeda44e20cd18360cc2d3c54f626ab26437590edcc4aa171001859424e010749c5a47014001468da6a82540028169ad4c1188084aca0040800014fa0588a000beeb05525da1bc002fb97c1bd76d22b6c668c1b06616b593c2dc8e70993e05d0ed40c0500a000bee9b4da502c4da6b536b3320403756500440c876000bed7fa8d52a26daa3e065036a73a506eb3a008aac6e6174002fb0153218ac0946c94273b2869c08405000,
0x56475000048362b6c1d42a390001c738d54f60ed18b02266060eae42f200103a0c8eb1d8990005f61f042509226000288757b0414003677b921428b081000001d80a20a86440522ac022a9b4b391c0280030b100200002fb5ff1e94a905ac0bb4cd31351b3484db4d416ca234db19c893a2fcecb104140008a96682e474d220a0023488a8be228002191014da474b38d222a2f880000bed7f2ffac0bb6beb77638050153191000017dc798f402a59c69,
0x3fd36a9b2814926a8e9b4d6a61547c24a64ecc5cc5257b212212a560f860cda9d65c4205102e744d07a98d3054eea4d659b36a00229d9aa60d1624a764400017f47a32c97128353650cad25149ac66ecd418136317d290f43fc85ebfabd9487f8002fb5fcbfd702d87b0211ce282536ff4d3a1e500c718e82a4fac64cfab522463d0b8005f6bf918c2a5c0b61ec3dc7be21145b9c942a094dabd34e879df280012c70ff0008eac523b2103d2002c342a,
0x35966d100005fd1e8cd183a6ca05249aa3a6d35a9abf0aa3e09fa4a73149698b27662f656e4254ac1f1101d65b6b9d7008132107a982a77526b2cd93f000bfa3d48536a96d1fa4a656940cb1aa0aa3e1cc52508f095a2c358929d8da8003a66a12e250afecaca4c5f54a8fd1f8008f4b6d722265a87f8e99943514d92e250490669a9b286569490b94947effa0e9137b16ad7159110096c0047954f4e1cb2734887491f8008f492921b8c3fc0017f47a,
0x492afda9d9daea206bd1d683a1f1100005ff1ea9b25c3346eda71054913f01930890a6d553b4f1d156a10a8936a0023cb8f72e2e5224ec7b8f7d32a739da858d4995632374da8005fd1e89f905611214dab0b9ef17d101d33286a29b25c4a0921a9c8c6509484047e4b68fe154a73626055e8f49484fc002e0302b6d6a3884b60017f47a494c9d95b314a0b88cb1aa5029242a8f869ad4decb98a4b4c52b07c84a880eb2db5ceb804099083d4c153ba9,
0xbee3cc7a818e4c3d82d22469dbf1594e490145bc502005213373554c40fc2054dcc50004794ca9cdf222f99cc40004794893b0ee2654e6aa1f211f000e6ccfa861e60017dafe8f4658d54da5029255f8f869ad4dacd9daea08440a5a040759cd97f19a1f12ca9b43cc42bd1b48127ccec2ee240c7d58a8623ec618dc226eb4e55e27971513079820000bec82ae28646d2bdb26702bb8da0005f7075a7d91240c40002fb5fc604c292036a658d5281,
0x54f4e1cba654e69110b3e43526555f5701bac64bd00069f644531b52f40017f1dd0aa1e1c7c2784847d429a2512418ecb1c2f447c003677b8b898a0005fed3db18e83b2002b617aa1243d933145d45e8002fb617231bab9366d1fc0e87f2405e8533de3b290017aea4cec90bd0007363cd410f3000bec918a966d424cd9de616954350146f0cd8003140f8ba99330b6eb1fc8cbde05f1659226766c0023d02d22464dbf1594e487920280192a2da5b26,
0x736758ec1815145fc3e25921e6d20ed7a3680023d5364b86eda7353490c910b9815b6b50ecb883ba5e8bd0005c085e3f30b42e0016dad471085c169d93b2001cd8f3536a0a11a1e33e9f5920005f71e8918a922464dbf3994ce9c90f240500372c8b1d6334e1882b23b20017dafe0f109d428f334448c89106326e658e159500878bd0005f6bf97fc7a4400829b25c3346eda735320a9227e0326112158a17a3ba1e2138f32462a48f91f000bfa3c97a,
0x4a0920cd34e6a6ca195905b28948a4b086172322f96c10096d1fca73626055ed3c1e9291a2a315260800047a49c4fd9432b0c4525b8c5f48ce6ceca5c36888010020000bfda7353065651408f3504c1985b7584e65ccfc85038466061d900087a4597a0011ea7e25a376d4d4093f0011e89fd4d49cca1959496e317d2311f2f53f12d1bb6a6a048f8008f46d29b17a3346ec82a48610c524297a000bed7f196354a0524abf6a6d66ced750422052dae0,
0xa12b9276ba96416521250e7fa69d58a8033eed88921e00117d1123943e4dc9b8005f685d75a11368000cd1961a45cc002e21a4f60690006273a06949e1000017f4798f422a39cb38e883e4525f2647a48f97a04153525327656cc52800632c6aa6d2814923e02ab4d6a6d65ecb98a4b562df87c0090a0eb3746e620402b8b7ba0b18330b9eedd42402e8bf31923983316c8521a163fb57adda6ab1e6764a173754080002fe5ff1e8101d33286a29b25c,
0x6509c0fb75b28164e419376ca00b50005f6bf97f96aafeaf49bb455168c53b2b2440c659003204a9ea12c3db2807dba96a000bed0f28b4629d8bcc5f47289a48a1f5d754cb51d72d40017f2ff4400c90b9b49d060429a895b6b51c41792f20017dafe5feca1960b43453a14283084f0680a82254f095c4805018c71100005fcbfc191b49d060544adb5a8e20bcd949db092128153680017f32d57aef804b1c26ea9d0f18194a85d0f0005b6a95c438e,
0x2b2a01bf1b34e43f1e99c800117e304699231f239a1391520e3146c2595b506a114445e89892e47487099979000bfe3d17949c918ad328302660191434a53a0c3da2512592ad38f54e590002ff8f4652bfa5254e6d0191799d09fcbc8008f2ca0258b44272ea34c6aaa8e51239b4000bfe3c8329d0a545a1794271a6352daaa891dc78b830eb716b38d2f20017f0f430edd82ad5d554e261516cb285e4002fb5fcbfcb50f404812c141876ecca18e078,
0x2647a4bd427108a140fb7d6eb6502cc24326a0064b0d77ae752a8a9368569393ce39c8b145964001219539ac77743cda0005f71ea9724a5e25e50b9a8afea9cda0339e2f60b25ac610590002fb5ff1e9272462b4ca0c09980640ce789434a53a1ec3dc30f6894aa890816b06b55a6ecc2213ab65545914281f430dd545d94782581099c842e0023cc698d56c6442448d675cee4622c1308dea532c00017dc7a8e71d2451323d25e82c884648610c98a9,
0x8f74b938491a0954d231957169a0191a49d055894000251410bc928000bed7fc7a48ce2c190339d0f61ee2955122d0ab1a4320948a19871ac2e213b8f50a07dbad9405a43d0ba4a5e3565539c82c04a1553762500010987509a4b18e31e080dd955218516f04e41c80011ea83a15426a2c3a84d6534418431c63cada62b76390e45e0a4342e0017daff8f40a18e31e2c941283c738e884e4509709640d943080640ce788f49d0f61ee1870803585c376,
0x462190773d8109424d3d0e43c0017dafe8f49490a969516bad94ba957aae4d62170011e8af1525f294a1e9c8000bedee0331dcca2028b49cf3a0de800a46a2da2969000bed7f194338578a92f93455fc5a04d650c7819ab97b0f71a2c492d20950ab2151e578002fe5fe691fd95e3453a142a9f06509d960152350a1d4ab92bc0005a04d2bcc78af00037a654cc95c2c0000d219c544ae5a295a30e2e0af3bb2bc0016e2f576a568002ff8f31e8ad128,
0xbee76bbb54ee240a06a6e6e742ca80326720002fb3286908d42703edd684d0c0f6a092ac0cb72ba8af0005f608a86b0b2340017f2ff3453a14283284eca19607802a61e142dc202c20e422026472caf11a2020023d25242aa2cb4b3876aad952ba9710b90e58005f71e8dd9cb33890c8d21e72535dec022a1ac2c8d0004f80f211a200011e8e421737672cce243234879c92d8aff1255c9c8000bed7f8f9012ea58e29395a0165dc236169f09917a,
0x961e0c3adc390cb55eca568aea552ae4710720002fe5fea2d0c27684a0158e31d0549e98cb2187b42a4c2f1834720002ffa0941e39c74427228e44e82020c825b282020017daff168135944866380c8198407b0414991e92f4211841cb50a07ce4375b28878ce15e506856a642a5b0e714da8250c710e40008f494945a1543c0017dafe84e1e011187616b72ca509847439fe9a7562a00cfbb622472c002fb5fca140fb75b280b4e44240f0089c21c8,
0x8dc562761645e35fcea2bd632d1412a7684a0e8001582b8bc8c8d5b28aaadbb1580011e48284d610c70202482d51a6355b15b555270c884891acac15c5e5188b0191ab894ca2b8d984dd8d883a0740017dc738e84c8f497a1085a8b50005fc5917892c86a751a2b194ec09612a48000bed7f427036359841875b888a39c744261358e0402647a4bd08439672c002da5ace35110005fd1e5940b43453a142ce784e054e42138d31aaaa46b49e720002fe,
0x4444a000164250404002fe5ff1e63d101a5c928ca1a84a4570e403a0653a14aa8949365016a484271a6355b1aa92212246b2c11b2312538df30a4bc6e2b13b0b22f1afe7515eb1968a0953b4250740023c84d2d49218e4698d56c6aa4e1080912359582c11b24ba538de9200030b8fc924004739145a8004798bf2450fd534a6580ae0005f6bf97fc793900c819ce87b0a55449cb03edd6ca02d07484e34c6ab63552442448d7188b046c4a71be61497,
0x492101ec59405a4c8f497a39621192285152449f61936fca00aca554e4e71db1c44587dd6e2b151661d903ce170ad5c7bd11604a0002fb5ff1ea9724a49c4fcddb282b80c819a4948d3a1ec59405aa55449288e71d109c8a20a134e5b08638c79428402647a4bd084649424549127d864dbf2802b2955393b63889016e2b1578a2dbb1b184c03823adb818d21750470011e634c6ab633852246b5e4588b046cab694e37c978dc560d4aa871e2e0c3adc,
0x4a48790a96908e0046bb95486cd0d418157a2a9d4847000bed7f0476175f41ab1c20cdfd6e38813eb5080bb325011c002fe08eb704f901250cd1d9abd5c8ea4238005fd2f173abd7524a00047a3506b121ae7724ea47c8fe63c404002fb8f411cd41ac95e90c1ab95642b50731b608e0017f0dc6fe4198f21736cb91d4b3c57a11c002ff8f4668cb2e2662f7cde83a20211e8250748d1ce3a2139144a274032650e2c2583a000bee3d0b409aca18e033,
0x65aaf5a2ba95c096d721811340017f47a08e9fc1e31c63a4187f27c31cb726b09f486c20ca21e77ccd1d9ab608e0017dafe8f44c8bd04739a650ce24372a0044d0d7954561fc15c1ccc6190835056e48368fb7aedf673adc7bae603d85570817cd199f388564238008f485518a5655cf5d8c027a72e48ae0005fea4e56a312b0001aac495724a0002fe04a05590c27a1e35c004bc134d169789a000bed759287524055c89a6368c55709a000bed7f47a,
0x4faac5ccbfa5cc31a4aa5c000e10e585f4900014150b732b990b80034667ce215939600142b840be075ebce77ba1ecd199f388564e40005fce5400d572b8c718f27f2c8b82bf96237ae48368fb7af4e58c3216fa0956e449730a2c5ca31358ab8b20005fc0ac13b2137a0023d1cd32094945a7e430590002fe57aae4d6162000bf97f82a20c3f9bfb925b827cae0005fd1e84d243978e56ab958a5eaf57010136c27d6e09a000d15d4ae72b00017f1a8,
0x20d09e2131e50c1c9539bd742e25ce9272580017f05542ec6262384976f740e4fb8847205ca18348a2ce40005f6ac5243f57f40d57531992b4286343542e002c6be55e25900028553f0f4ce2f143c268002fe5ff1e82389a2c890cca1a84a4a2d0c276391635ff2e04b66056db9813e11184319054c713fa7e26500889847000bed7f2ff54eac98cb200540941aa7a63909585b894fe9f82a9323d25e8c4d62554ded6e1c884e85d2e1a333e318e4000,
0x6aa198cb9d0d45e4002fe72a004ae31e37ae4a9cb186fa85d6e0557305900009a33c2d02389a001410bcd2e258002d8ad70c80017dc7a8e71d109c8a096e2e6ba4608e9d94caa22c8ada9ba7fafa4c8bd12c0f6a092abddb72191732ee32611c002f15ee878ca2b6000bfa3d1c85e2bdd9a1943509495ea1577c37036b217af4e53b000a5ed14e4000532a884d1cb2c84b10f194338bdc6b9289544b0002fb5fcbc4965374fe7a4bd1c8730b70c7078,
0x7b739d4f99e16812deeb8b9ae1ed3b1cb2f290dca964002588ae31e1340017dafe8f31e8ca1a8b06af4bcab631c85e3dd2e4d0b718c31b6412450a99533a27e6246b51e385c24833130f41a8100d4ba2b12860e50bdb33997424cd59ae615b168bc80050aa7e1ea9f0011e63d1644866a2c19d22f29110bc91630c6d9046b988aca41b84430ba00e28f8ab172139e10e0ad80047948f5f248a760011e52226e4488f10d12e3260017dafe0aa1e1c4c27,
0x9aee49219a82c88621528b51e015edb189ce9f558bdd66a1ec52bea0100023d04b01103cf687b038a9dca00272490cb2218854a3c02b1864297078d573020200027a564c80b200038d1242592c000bfa3d19e16812c23b8b9aef6d3b4e77ba1ece592c4a467141c2702b2a894047000bf97f92c2c8c729b82a52766d8ca18358ac8960005ff1e93fd7d56c5929724342a5e549964000bf8b12bd9551080a92c0011e94caa2a6e9febe9323d25e89609a,
0x486f04788e664211c002fe5ff1e84d0083d29fe6883c638c742582a63342a154354a4588ce4aa50605613808000bf97fc7a40e0210848b2f49fe6883c638c742582a20c9f26bb1931d35a8542a86a9489b19447690c0400001117e3050444d2469746b47320e3112e41d19099931474020002fe8f411d42c2702a1e2551bd2c43ed8412c4a50f6cdd374ff5f4041792c86a0f6a43096e4a6b8080008621528b00af6e73bdd0f668ccf8c62f20023d008,
0x33d5de07cd10aaa9eb328546309c0e3940049d9c924308e3c58c8e648924635c835d161e6620e5667beaf8fe0011e63d1d232a9a0730005f6bfa3d2f15ee650d425257a860238f1154ea405d25952c202abb3048dfd7a8aa00060423bbe7523f97231c4ff5f4238005fe0a02580b63d599e0847000bfe3d57f01072297b4105012c05b1e33d5deb340f9a2a152942787a0704d21808e52de08f11ccc840400055cac99009a0011e90da1854ee5001392,
0x2728f0a6d7287c94c788005f6bf97fc792c8ac98cb200540d58e31e6169f8c4ae4422a9e95b944ec399224918d720d7458799883957ac33c22a80047a1543f88099435011d292b25c0c650a8f108e0017fc7a5eeb9cac22605012c05d25486c7a5856654ee49cb8022020017f16257ac6cd62ae1fc0017f2ff1543f8b12bd63d2a8d402820c05573cd784e89880a8513e6396e0aa000bed068fe2b0ea423aeb1fc0017f2ff8f31e81404b0174965831e,
0xbf97fc7a3286a1290aa41a86153a93516f6e738f17169d87312c9231ae364835d0292c3901636c781531999c82a5620e1540026647241d1c480c6e8df1c0808002647a4bd1012020023cc7b91091295da48c318e9312c000bee48c6b906ba052587998839a31334484e51e29a2026785a3dd0f6744e20ad578fa88080050a536afcb52020017fc7905012c05b1e33d03e68d6650a4c8bd427038e5001276724399224918d720d7458799883899a24,
0x4a44c8bd07b154bdd73c1e1540023c9a87fc1f0cd9971e35f127c918f62a880a533326f8ae8aa000859150ed17275c808008f295c550aa0011e47325715481905483266ba2c3c3e998535124892723c4004798bf1ee44244a97690550005fc11c789a8154af4238005ff1e97bae744c90c3682809602e92b1eacd2c1c92a7004e5c788005f6bf9c5cd772a004ae31c63c9fcde9322f4e4836d661f6f5c5a4e7a72f758c3216fa1ec1aadc490e602a86d,
0x5d08921f13929a8f0238005fcbfe3cc7a01011c5538b0da9d8809941cc949223fe92295e35c6f4151b241c6e5d04c8f497ab0e1f0998f1636c7a6702a632020002fe998891a31391e2678963985b86383c10684f10d8e0725675f4d9c240b2019bd0f1000bf82a92c0e472cf5a82580cd4960005f6bfa13c3e0f2abc8b9883d6c618eb207082514857d08a0d57345a258001428f11e20023d2f75ce90d13101000bfe3d0280974958f19eaef03e68a85,
0x8f2aa15357431aae86225342c3a476991188000e78ed5b28ce272af18908c620005ff1e63d10c4a6fd0ccaa8ace3c476d824a48ad218e83b8a9c1c3e56333b4860005ff1e90b22a1d23b5290f1806f8c8990c0011e954567b0490df99dc54e3c40047915494c239a91e3331542064242e88618208e001b032e1e307e802e51e20017949d40c859f30399dac6478800ae471c5500008ed817c2e883e11c0047999811d222a8b047beba04700082909133,
0x62a9fd09ae2638f7c268c4000bfe3cc7a8d56c683c6b4871b127c62374ca1290328cd3a2502958da8641d0005f6a04042ed334ba56f3270100017dafe5ff1e63d03a5bd5b993b2b6626994aa8962a0cc324738e884e4500849d4112338b05012c05d25638c78cf40f9a359984055afaa149917a84e0540e39408f5f127a709232223190c489609c90036333b46212c4a6fe4749504568cdf4d651d83a23254c320cfd52808000bfd0b3e61d24b0002ff,
0x7495c1d0005f71e634c914171ae3624faf31b59412a06737110b154a6bb4cca27242540002ff8f31aad8d078d71b127c626500ca742954335dab6ce129a0017daff626a553fb156380cc1438b25c0017daff8f294ccc83a8e682e8192e626a553fb156380cc1438b0740017dafe5feb8976bdf427228964e8064ca1c5828096c70cb1aa8013148507c616c20eb5095dc574df2824ab6e4970004fe1358e12c000bed7fc7949f185940320673727400a,
0x5012d8e1aa8013142a81e712571152524ac650620005f6bf97fc7a716e5c1404b638658d540098a4280f07c616c20ae1d6227425153d815a9492b1943303b0ada2c8ea1323ba1015a0017dafe5ff1e63d1508bf1ee4424729b1ce3a20ba064ba3c56e5c4bb4623317be84e4512c9d00c99432c7160a025b1c32c6aa004c52140783e30b728c20eb113a12f605683a2b88a9292563286607615b4591d4264774200e80047a494938e9d835e257000479,
0x4886a4ca9d5964024002fe8f4e2e6ba4638e0241e1cf98a09d8f1bd72405a13a2002a68a12a780120017dafe5fe0aa4e3217240c41390a636e113e027000bed7f2ff638c741527c642688c58314f0710e78005fc6a8a810a00ae498e0090120023cc7a486910e91c7000bed7f03c84a3e1c2127356620f01463880017daff336611412556676e573306616ae01a4bb420c65568146e85e4003f1a0d375ee164000bf8cb1aa4f03e212950000bf97fc7a,
0xa2939cd53f11680f1efc2502a1b2138ad4111d63b8c404e69c6610733e7acb0809000b8c5b43a1880017d87c2f265c939883c0518568005fcbfe3c92c20cf7cd503c9b335a12c8a03c09c3e3f19cf4e456a4b1c22907198a7e0a980f0005fcbfcd49957fe3de5ecb777e39d4a18a15a000edbaf336a78138005f6210e24010f8078002fb5fcbfe3cc7a5c4bb598bdf427228964e89ce5900f07c2f2211ec00905012d8e1aa98a155c495c8c2311230ad,
0x67aba0048008f317e3dc880131aad8d078d71b1224628db5b4954df01200239c74a071e00f328012024002fb5fe0c819cdc9d0c553fae25dac71efa1309a078002fb5fcbfe3cb2c01294cca99d48895e0001e6264ba00a954fe2d18abf163800a73826054f75c93210360c613b7519f488d2d96427228048005c4f7c5a4e82c939c0f0005f6bf97fc7a0126698998325c9e14aa7f48cc566031c63a71c0102a0509f1cab196420c40f21326948985b75,
0x1880023cc918d71b23692a44294ccad53497638c1b2766339d6e09f61121509cd30740017f2de0c8c9d74a13a36afcc72dc56e27d84009000bf97fcd40100e8620095bd5b832327656cc58992e5d2a553fa1362ac718e9060040a81427c35c6398c83c9ac33248cd8aec0200047a8bf1ed231c71980017fc7a43282d4ac69b6341e7445f8f671c1924e650310004790131a64881e8d71b19432c8da4a910a5332a6752bd538006681e27884c9ed57b02,
0x19f09a12a460220561381f03a5901882b64233c002ff8f31e9b9bde0022567802f72168d90826494c7a309644a6654ce8fa0fca11d51640011ea6022a072948d499c1481f5171640016528cc262c20013fd16992570002fe8f31e9220cc48671cd49954a72f462213a36afe429ae60c33d9459484d4653fd16992310002fb5fc0f025c2684ae2c0a833a320b6125166e6050678005f71eadb52260cc2edbcc824a029bac614548ba43a526e6660c0120,
0x5ec5f52008c000bf8a509e70c278002fe0f2215021e84bca84812bc666214002fe5ff1e52999533afd92b8fa550a9957bde778a121381539e7111749a1c68ac6c03837075c001ec90ca9ce780014c1810aa308d1196339c4000bfa3ccbe15121212be002a1b27153984ec799087233e68cb225333a1f9423a6654a98b20005f71ea6022a98e0e52959f35a4791707d338704d01572c80017dafe8f484e8dabf90a6b98330813e572dd161650cb01e04b,
0xa0f17e3dc888d71b23146dada4aa7088c000bed7f473a060ea2fc7b910231712ed7be84e8d92c57f214d118b35cc19842785b8ab08196119ee2c6608c000bed7f2ff8f4668c1a785b8ab0620cfb6d4898330bb6f21664cc80144d13fb758c318e43c7f6e6f60120013013c1c8964354ad18cb200820a85727c646c7a9480d3af301154c77c80e5293b899959cd69cf4f6a414a19123c8b8531200c06611a8f926c21613872382a092adb913c63cf408c,
0x9684e9480a052408002fe57e12cd504b000bed7f8320660286791e8d56c635c6c20518abb56d9d833c002fe42746d5fc852b8688c59aa60c9e15616123c0017f2ff52b3766f3dc34462d7127855840909abf90a6a983161204002a74e49c2408002ff43282d4adb118868946d517b9385714e419e0017daff8f42310ca0b52b1a6d8d078bf1ece3a4e6500c81980a18868946d517b9385714e41180017f2ff522c841531e6f2aec620001191a6355b1,
0x10b09c391c13d09544f153000bf97fc799808ad2b836070f79db98c1c423d0f54c3493fe26c648ca8b96c2358cc4e07d28384e1e4432043d454ca602704e0017dc79ace76890bee4a73066020d000beeb654028f218903ed3c20017f2ff8f31e9222433aead18cb206460a9c000d71e5c91583906e618ee0008f26aa5f4842585ecd84c706ea9929be93ae0016a2a5a845ec002fb9d8760ee97b2488b8960005ff1e467b2871693c1446b6391a905a7f,
0x7dc484138005f6bfa3c9e13d4094a989e98009d29d67ad2fb89089e000bfc1c8371d229e60ba630c6360922e520a5c7d2f32605f51a9b8b5e3e41b14069e4d842c270e4704f425513c278003e0a728101c8373d4618f50005ff1e66022b4a60d81c0e27d2ede7faa8b5ea75f6a040000e41b8a7120e98c6a2e4f6bcc9817d46a6e07c88f281114f50005fcbfc12a0d04e0e41b8e914f305d318d8248b9482af1f4bcc9817d46a6e2d78f906c501a7936,
0x70fa5542a637009c0047a0720dc53ba631a8b94222a4a41f4ce1a038255c428005f6bf97fab4228c65900416460a85727c0c2c79c000d13c09cb91d83a68ac900a745c09c002fb5fcbfe3c8859808ad29836070edcc62931f29ea7fc648ca8d517466242a0cd299984f2880a88631a09d6ac2f04e0023d03906e29dd318631a8b93d8fa260710530604548d5291361f2a7042c270e4704fd98f284214004cf90c6e153930000bee3ccc004e94eb3d69,
0x48f1acc3a4f1ace3e124ed1180003ac856101d4000091182163d82704e0017dafe5ff1e634c914171ae3624faf31b59412a23c88576d224a67698330b49248570c859928493fc800a0c65c002a10a0023cc5f91091c815078c318e39a0ba0609c8f213650e2c25827000bed7f4795db6da9119a306c1985db74f0b71564859933209a27f6eb21e3fb737b0090c01dc72ee44139aa1512fa424257c0054364e2a7309d8f3210e467cd18859808ad29836,
0x71e114228005f64d81988c2a6230002fe5bc19193ae920484e552bf13c054c742750a55c004793356d9713df492f62ca0754271a6352da48f1adc6a4f5b861c6b2a9848e3e76953000bed7fc79650cb127c6b9231a923b8b050c788119a096bb509936000b7974a1313d334810005f6bf97f8320662316f56e0c8c9cd32e952a84d5f89eb15334c730b6eac6d584876ee230002dc56e27d8409e000bee3c99a5c4bb5efa497b16503aa138d31a96b53b,
0x8f31e9540b11ac94cca9c597095d2922e7bc854519360011e90b22a6c09596abdeb3e358002fb8f292cd499597a49529ae1906d80662a8760230002fb60ebb6db5220de60d8330b41e602642acb6edd5b9c8708a0017dafe8f409d40957334659712ed662f7c460456502d0d128584e056552bb4271a6355078f71ae6524e04e0017dc798f40cd24bd8b281d509c698d56c683c7b8d71b2a98cc994580d4a4e4a71be4b84530eb711104500035954c24,
0x4a505855800551339531ad770b394823326c0017daff26c859b03e75aa39c5598a654a50558008f294e6819d7f9280b40e74664d8004798f466835caab586f5ec08c8d72462fc7b198919d83aea829289b3902a6aa05897d4a6654e2cb84ae949173de42a28c460008f4859150394acc85ef5392fa0023c9a935a7b07d2a7afeb9d172e8894d0929a166c0292a2be02a60017f9363527b1538b0aff2f16a2e73208ba8ba935d07160322b684a309b000,
0x95407c35b7560f4889b0008c22ac55800492f629130790a1d58419ab581ae550ee000bfa3cc7a5c460ea1adc01a27e6524b48c938d499571e94e5eaa86c0b84558005fcca196045968afc25c85618e2d833085b827a913110d11a6d88cc0d00017f479118b883a9057be008159bd1dc2d1c6b19642c6e554ed0d6054d14275602ae48c6baa720cd49950d094d050680011ea2fc7b910331233b0157186650ab0011e63d13615718d251d2b46652b6257,
0x3615b1172d4b4a1f8000b1a823586b0005ff1e4d49ad7709114829475cc60c8a7b5b30ac430005f71e52999533a9112bbae722f7a9cb21388fb9ab2ec0fcb56cf4274562181b0383701f8002a854d6c16cda14560d81c1b83880023cc7a49496cb456cafe938a9a5332afd8cea44550a99d73b8a82a1043c2710e0010b4c72a654c0047a72ee3ce3a4e2d00017fc798f55b2bfa4e7c8aa2b39ad7709114a3ae7226456cd8bb6054c002fb5fc06ed6427,
0x7bd504e9356551331a144a50825e11a7b878051b9b7755874c002d55b2ba2cfcdb3a40023d2164549486b08654cb55b00d6000bee3cc7a550d806b3ae48890ce3d6b33042d171241ac0017dc798f4ec1220cc48671cd49952d094e5ea2a24a94917198240710002fb8f31e983a0fb6d4883d2ac60cc2dbac876e609000b9f0c221c3f39748890ce39a932a94e5ea2a24a9491719824021c004798f41f90b4c710caa01cb60632ad06b3ae48890ce3d6b,
0x7bd5047d53904cc618e0906ad6c2272a855e25c71c3987936c0801422ef75bbb83080218002d95d16866d890000bfe3d2163b892921a2a75ce89c82524ac5f5ef1a935a21871d3904c290483186388b9739e1598abe15ad93e55f89aa3589a9f8ab341aaaa9c430007c8d81f82d934b2d8f08005f71e63d54175c910e39a932aaa25ebe424a9391722a240948cc1dc0011e63d1d31ac92aa0bae48871eb3a4e7c874c002fb8f294cca99d48895dd73a2,
0xa06c11c54209e7609a8005f71e8cc9ba24214129238b5613c1b18126a0017d9aa968e7c6520f9e2ab15a37384804c480008d32463608641f1b4954b13b41404380090ac1a91482906218002fb5fcbfe3c8680640cc772e233460ea1adc01a27c9b0868d324635c6c4966a4caa5397b1bd051098dd2c509578968afc928a86221a0002fb5fcbfe3cc5f8f722055c6b8d421e5a2bf90a1ad834aaa440b6ca2bb622710e98864a6654cea444aeeb9d1390,
0x1204d6428bc000bed7f307968afe4286b3b4c45834aa5501a816d945762f0ab039632051bb9703f0bc4a1acbafe2f0004bd332500004798f414170b504a66e9294669411961a06a2802f0ec3730842f0002fb360604c294524928c350005f6bfc74839632c840a06a6eedcc751700b2e0cf298831ea408cbd50b2000ef98628a768002fb559325b9c87028e0e12040038f74ab0005f71e583a0fb6d4895656c616dd52dd7f90f695b99354a72f663921,
0x33460ea194060cc2c3d2dc90a1150783206692490aac6ea24006c870c2dcc12143486eba78567162fb8c325398e2400047a286514dd3ee4a4a990a9b006c50c004798f494d0b4c7455304d825206ca95f4145000bfa3d25b286e3d27194afe6a267a5257a606154a42860017fc79acf5b1f757f4a76950b0e9983082b8943000bed7f2ff8f31e927d79650cac190331dcb88cd183a860349b0878bf1ee442478c3189c7a4a280484280bcb6d48837b06,
0x5f62c08e9e723a0023caa82fafb929924000bf95f8ca41f0915a0ca000bed7f2ff8f4242b0b072d4b725a2bf90a76988b0661040ccd1400d649484caab586f55dbd801a77c1902db28558bd1e14867a1c71ea2f7500c286a2488b8480005f6bf8ec1dd2104911c1ea000070084240200017dc795501650b2537dcfa40e4fb8490940a0976ee7a0003972e07840032871602cef8005f64148183371640c0014075c2c4b80005f6bf97fc798f4bb6db522,
0x2480023d07a54aa9ddb98ca50a0d5ca56846f793d4dbb531911a87a000bfe3d57f14d5110aa2b4ac4ec74bde47a8b2711d2b525bcb8c4e32e5b83d0005f6bf97fc7960e11507b9eb6d4883d0320663b95630b6ea4d806c876e64902f3ee54cee08e93a9fe636a2a1645695c713de0bc0017fc7a7c03890abe84a4634002d406d33ea222ba8a4e8002a7b5e474002ff8f31e929a1698e8aa60bb831a9489d3e0520c602f11d348389f42a554e6e02f000,
0x6eb21643b0741ee7830aaca7223db9b186420901b03876e630c827a5b119232c358cd51d2908f000bfc92306616dd642c8760e83c30aac0bcdcc53a2b06c38a7f92400148aca3a20bc28c53a2b2480019404571612c3d000b6ce2183d94650e2c2586b000bf97fc7a1955052546345c17a4286b60d2aa915ac37aaecb53a2622f617380d3be0c8169563d24c83d390274f7a6d9240bc0023cc7a4ae9591513a00028e9ca156424ed1ea2c2de5c4579ab,
0xbf983d1b57f21588b062ac0b435800b281858330790a1a0002fb5fcbfe3c8681791ae48c6a8bf1ee442478e71d048244758e5c3d0320663ba9eae25b866aa1bae13e4d80685ea82afc6530741e1842f0008f492a3193a7bd3898f124b6ce2035b072d4e88168ca0bd2155db1114ee40ab216a727a4993212788b4528a915e6ac2f0005fe491170a742c8ac7108fa4565016b072d4e88652bb622558f49322788b4528a975a65d411240011e98330b,
0x57b0aa521090011e6b657fb4a328a99954a6328002fb5fc484a19140b642ced425908426b8a386b43d8650005f660eb0aed1780016e2ac0942418386b9681a025000b6d48800b0b6eadce43890000bed7f2ff8f4eb1cb8680d6bb6db52215066aa1baead8c1985a496eb5044fc8590f1fd5a114268e79b9b198480a8b907963c2412ddabaff38d295a5b21028581853bc5ec250fc0dc820c79af7bc5f052944480128002fb8f4855293ed32866090090,
0x1c4424002fb5feb645892145c4256a2a506d33ea222b04730474da989c2c4002ff9fe389158e91b2628dc2a731b6aa60909000bee3c9e128159ced18624245263bee4a63280007e2c816c3f0008f21292214019496d6a4612126c0cacc74a6128002fb26a328849a932a494a28ca000bec9094322816ceb9090011e8848ca49ce3c650008f3184558ca49ee3c9a8009220ea35d7910e49000479910910a00ca26a2ac650005fd1e8ca1a899f5fd29181,
0x5fcbfe3cc7a0640cc25307968afe42b1160cc22ca0688d31aad8d078bf1ee4446b8d890d224620d686455bd87b888ad619a95423825000156142410ab000e35115413341f8002e2334500281ea0d4b0577d420a0002b6c6d9be4a8358004161ac340005f6bfa3d2edb6d4883799aa86c1985a496eb1cd05d0313f21406c878feab09a373120091cf8681504922fc7b910129252438c318dd739e9e01f86513a7bd388589091b367c250005ff3011588f,
0xa373226483c156b880699a07517e3da461620b0160008f32441d46b49e0e80047991091e308cc760eb8015412ac0046d3900586a4b802c0004e85a3e07bc0b23fbdd70610016000a72c846cb83168f741710945d36d73839afe7b1538b40011e4522e898152129db033a424004791948b852117980675298d90011e88b0a3338855290ca0011e63d24a49d46235c918be91c663b075d504588007be101c1c7f9fcf60558008f31a6d8a471981a0002fb,
0x5502edde03a0011e63d2534cafd8facce4a50e50aae814c8b82f0005ff1e9153e44a5338e042b1ae339741a445c3a173b6c694a9c250008f521a854648cb3410b22ab76949e699c1ae0f0002fe8f434038bde63d3888324676121a851cf8c9195544d07c80e8003df492f62ca02734504c684278473a46102c00010026b1c04e002b000804e0b16f56e64ec257489e60e020002fe8f41785e2dc094ca1960450f412e5a2bf90a27983308a44c443420b,
0x14c3a2503ef8caa9d551850740017dafe8f31e89d3de1a007dba83a4fea258e1060ae94d32bf63eaaa12921e406855538a66520e80047a42c8a9f25bb4a5339541c035a35c671a41fa15ce6584b5ae551758521ef302b80011a285e92354716102bb957996142b8006740e81d0008f31e8d49954a68a9f22525506edcba430bc000628be6e8128000106160b40737301c0017f47a84d0940a82584f0919083a0789c5233977234e5ef05e42cf90255bb,
0x1620023d5a78cc948588008f31e938cec72ee469c857156f792b13aa96581298ab000bed7fc7a1a007dba8ab42c8aadd8e914e949f822e93e700faaa814c43cd20d711af31532ab72a2c553b6c5cf2593fa896390b07ead97a42ac003d0406118588005ff1e63d253b5169ce14a04a48794246542a2987422e7de441553cc1560017fc7a3769490ad4b8cc298744a07df19553aaa30a15c002ff8f31e81e27148c179223977234e41d1bb4a4856a5c66,
0xb40017da3d58e595fb9f715248d33b1617c0017d87b0b4039170670ca4c4e705a000bfa3cc918d698525c8343858099c892728901d5949046a47babe84acb93b8b1000c2e7b83a000bf97f82c5c53e8218ea04ec51ee84a01d09a1281504a08e13c24642dcc55c6b0752463d82c0011e66324b922582362538db1be370ab0011e63d46b9232223183a4e691c55c86a15192328b44c73b1cb9b454e1185883a00152e330b400080d540b142d6ec53b2a,
0x5ce4a0468005fd1e80a82511b09e123210793a9ee84d9dac79de071550701cbd0f48cf341e0005f61ec070a10ce8b89d9ce0ca4811ac860785898d83c000bed7f47a84d0940a82584f0919083cb76919cbb911e6aa29c923778f7a76ceb1a007deecfa380dd43d8cea1272ce714c17c0017f4640b509a12cce04ac642d00017c16846ccc9541680047a38a675232af72ec61902a8b76ef276bdf7ba01c070be000bed463460b50305f13145cbb17458f,
0x38aa31d34a824a040002ff0bce5dcd8e3550474ec98ab5adbd9d22e5ce0f0002fb8f31e82d42b17c0f0ca9c53ea919cbaa80cb25a063240f60405492361666c169126fc9b13723d0200017dae845cb9c901ccb08be9cab6f23a194002fb5180f2554cc0cb03046b19848374d4ae845c4ed73a3d1842989022c2342a4b73de32e2941e00090c58a248c2000bec3d80e14219d1713b39c1949023590c588328008f4f76064ed778aa25bb97a009191719c,
0xb4e3a9389a29f4670a93d82bc2102f0008f31e92921e42b52e33253941194b02444aee5c2d22e6524f053a3d45ab145496d7ee168000a61405a6d1c0c5ce168002fe8f31e8082534ca655fb2440789490f2158cd2823285a90cf36531ec358eed542ae0aaec18c5bb9308cc080005fd1e938a4614ce5d94aa854e47501b950ab6d5de233a8a1680047a38a7d53883c000bee3d22a42cf9131a5237690d2b010b2818985b886eb2315347f7bd67c1e246,
0x91131a318107b8c527d0ea0200017f4798f404139a470b417a324a016898e761f5b4ee5d0b0a75188b9951315508f56386045829aa648633826901bbb0aa040000a92dcfdc300005ff1e82f0a71d28b846a7114c8f8fa8602628f5160a92dc3cdfb99f846ac42f0005f71ea4319c32890dcbb9154e23531a5647cab98c5397bc2104115e11a0017daff8f2856a5c66a7494ec64655cebacb01ca2630312b8e247a1edef16b39c234002fb5ff1e90b233,
0x4ca3a0fa9a04c69adf11baa50911d9d8954a2f8002fe5ff1e42d3a371703d44a8505109d8f01503959985b9408e3a44b08d0c101c7690c322912c4ad5ab82c40005e0c0180004798f4696272d972490d221ba11a0023cc7a4a6a311532a4c6aa0789cd4889b672a031601800049a142178002fb06701c1622e14e290551a9142375eeb199da168002fb8f42989021539a98c160005f6bfd283286560c819a4c8fa415844851e8120161e92f44c858c7b,
0xa91b237a0a8dc5e8994892664e5120540011ae48c888c62c4588005fcafc4f2bb6872a94281584e2f8002fe5ff1e9abcfa5b8b887209f730c202a8a0aee2f85885a48c4c9d1cd11620017dc798f49490ad4b8cc94d32d9c941194552471848cc13cd17bb4081992180e8b8500a0000bfc768e980f530610a745c29851b2d351298610005fcbfdd1b8b81ea141409614109d170159343080047aaee9185f05a162e8cbd4d11620017fc798f485915a53,
0x11a180002fe0f041a13b1e0e2168002fe5ff1e42a0e9058e8cefb8b81ea1668a896100a292ca912d09c9931e02a072b330b728182038ed21967d2238c5ab5702a00005829d1702c000bed7f04706616816407a4a8b9460a41435a0d4bdd57c135dfb1eacc150002ff746e2e07a859a2a241452584e5e89931e038c2dca04708e0017f01032c67a40a5864ecad98bd79ce2f9abadc7301542a46b1632463d810000bfa3ca618c293e440aa3df24513a53,
0x5ff1e63d46b9231ee444630a8afd5db1b63d2a81502802ac6613a85686b88165774a4856a5c664a6996504651556028522e7c428c160008f31e9234e2716ec921a440589490ad4b14c94d32a2e155600160008f2284161ba35294d543ff0580017fc7a6af3e9710e41415dd2305a142150300aa0a80017fc798f485915a534ca3a0fa9a04c69ae333f337528232a4455ce5d8c56ca73609c88a1000bf97f8541d20b1d19df716a141409684ec780ad66,
0x642e56d69545f43a03282a54c475171a2380db24b31c0fab513fb753708c6ca0c78480f00047a38a9490f54b79aa10508008f31e929d4b42cf912928c778aa1c7a46338f35418a0000bfdee3149f43a8300008f32441d46bb28985258ab907090d916043920972a53886d8159854000bfa3c99633d2052c327656cc5ebce705898630a4f9102aa48a274a71b237a0a8dc5e8994892664e512054352ffd5f02c000bf8522e86a0af8f7c430f0150002fe,
0x2d404016250650cac190334991f4c390557e1543c30884e1523dc8898d18c3003c48e9cdc78a00b43a88331c1629c455a53a96859290a75187011749f654a0c5307d348aa1babd074f65032c2446231c0800090ca9ddd9ac5074a0588008f49c4faa5243c8545a0a69408ba880a70ca8cc558003173e8683d81400017f10604ec71ee8c805cc64328005fcbfe3cc7a140654cebf64882852327172f6d5543bc50952d0b4434a56ed4a545b240f0e51bb,
0x4ac381eb8be000bfc740ec348308002fbb6420c418005fe3a6c0c9a3422485f0005f6bfe3cc7a4a69aaa5a164a43a4f90ed46c2101130bb2844e84b8b728f5d7550b0fa8b8523e31e22ac002fb276208e707d000ac15db1b0a80017f25402123926327656ba52819e6ae0b01e2bf576d0e5528502b09c080005fcbfd07ab0640ad1a1a8584e05627c4b0500f00002c41f34558343640ad0160005fc1695db43954a140ac270580017dafe5ff1e63d213,
0x8362ac002fb5ff1e63d2471562350a8b49411945f26919c3a2840ec46c08985d94226e2deb8246e62f4c4a8f1c0ecc468003db05d590ce0011e84919433890ca5b973db05d538be000bed7f8e8184fe0d023656408985d94226e2deb8241c0dccc2aaa1240017daff8f49485f22e18e209158e934a6847689246c23411028616e2eca08d000bed7f8e81846911b0821040023d19433890ca5ae772e7b6bfaa718e0023d0be9808ac9e083b66308ca19c,
0x84cc618eb2000c01446882a409ad349941040017dc7a48c2ac5e882456246d9c04067561ee81c728248ced721ce7bcf92a81a7064410008f294d351ef830aa0490005f71e44202261765089d09716e51ebaeaa161f5170a432a3c5ffa531220017daff8f23a041092184690d022e8c88d8488228668d585ad899844dc95a64892e1f1a531040010a8b417d282328bd000bfe3cc7a4a49a50ad4b1d094e84195ae43b1222574007bd1b3977ae38d540d5,
0x347141ae2bc18e0023cc7a514352dcb444a29993923d17c0017d884044c2dd2113a12f5d7550b11a2ad1708342c29c5209232a2f4004794a64f0418830011ead188d4d6948f6c1754e234002fb8f48d842022616e9089d097aebaa8589145c2aed188d1469490a8b00011e8530ab42a94855800122248ca97714820e600910002983ea151560023c8a7905300bba53106244004798f568cce243296e4a901ed48ea9c580c7843430468008f49e26f27c,
0x7649da9026b4d26505f0008f31e9233b27929453923d4dc9d0ca89217a0017f08217a2c202093034a286a321b729bde588d17c2c00047992341635c6caf8c8130c838da884f7a531746765c2af1740023cc918d698510a3c4cc354002fb246210cfc95b66af049a10630ac4698005f666ccb9231a00017da824ab42c65b0d5dcba9e1afd570338002fb5ff1e83e2ea7ae29463a8a1a82fadcb44a969bd28a72246949e522c39c3a01c2d869751c5f000,
0x11e63d19533b265370b64e48f45f0008f548135a693282c0002fb33665c422ee16d0111b0a771735d3b0cc72429c002ff05031c6328a420ed07a8a7000bec3da824aaf76dcaee5d45e4498005f6bf97f83206620c3d8ce7bb3b406424638014418005f71e86807c5d4f5c699a716109c5f01f6eb652124ed00ef74074264f8235230ab7648b8488831268599083914829cd48830011e846bb24ed48135a693282340047a8088d9454deb729bc5e88d,
0x5fecbe0007c4b2cb18d0625005418e028124000cfc9557884158b1d6402f9400830006a8d724c64ecad988549f4d85712e93245a96e09f730c20794aa1f62ea3dc888c318c41d024f13793e08263ac82134279da24c5387c5d4f5c528c912469d400c617c208002fb5ff1e44240446c24923b8b05031d450c617c2480021086e1c86480033f255a22bc1928405f0005f6bfe3cc7a160919c582818ea2adc8be4a624aa5b944a4990938c26888b05b092,
0x8f61a4002fb5ff489858696322b81a0356ea8da3f834000bfe3c892336341940e791131871db91d837523b8b05031c758d71240023cc7a4ae4eaa5cf64a4660de15b1d8001288e31c60023cc918d698510a5391a39c004798f5222630e01ba9d11e9be4c894ea58e30011e63d25727552d292643783800047932a755350dd000330013921b20017f2ff600c694031c054c6592ab51ae0017d87c4b2cb2dc92315269c49092000932b7398324b705d000,
0x578208003610681a4002fb5fcbfc412bf0aad845d19665f0007c4aa0685a83487c4b2cb019033124a087619f50d09c768845dc38e4a883034af22801a000bfcd3a9662caf10827d500c74768005f648c549a719a38c73b0b6eb1fc760002240b5bf0e7000f62022e21c60017ddb95dcc297330b492dd5714f58ff0117b0cd3e6248002fb3ac1a541255b72bb97e9842f2b99bab0661721e3fcfe5708d908564116ab5b9869000beccd8d05dcca0490e7,
0x5dc66cd3aea64ecb16f8320663f48819f7ee1c87e43fa44c1a79b230489e1e0110000bfe3c8eb8103788490c21f2446ad765e888511c3f4a61c8381c32200023dcc647a43c004794dc9d06e90c0011e93926c9ec424002fe578b00c7ae6570c187e8005f63b1770f1504bf5852e6570c187b8005f666cd3aea6580cc7899f5783b57e8f1000bf97f8eb62c39d5e2c060c63d5c0f1000bfedca821043b0759a36b8af0760001aec00d1abc1d8000cfc95,
0x8662700047a4c89c90ad4b8cd3da50465a992f1572c43c41c00010921844c1fd2287e10487a51602cac1f8008f3246bb22144694c381c30820018330bb6f3208a3757bb21db98240830fda3a789080146332b49a43e48a1a43b5d81fcb14427943803f0011e6db090300e7d3c04164631995a4d21f2450d21daec0fd10c903ca94e092af0820023c87287f4898330b990451babdd23217d93a4d21f2450d21daec0fd10c903ca94e092af2260017daff,
0x8b207417bde03a0017f522b290900a87931e3d5a3c254f03e8002fe578b015c18f138002d60527b01c0002fe8f31e87ba552202081fabc58063d5c2cd60cc206ad2221a44ad602b8f7319943d801677da3a4648e9e27b0dd274f7a73bdd00b0961201507e0017f2ff8f31e9ae0eb6d00946f03f1a0ca1962517eb47a35c918f72223187045843d33274a968586ea524886f20a09c3386807403f000bf9572b98c88d44e4cc35ad807d2e873c8b93c2e7,
0x9240d80047a37c7d8702524d2879ef2153f228c1b3a506c0023d2644e552e334f694090d1a4f006e0e498037000bf97fc7a3463ac7d30b6ea9267991415d1fd718241e0da01281db6cb70481092189913954b8cd3da502434693c01b839260074004798f4431299be3ec70c702524d245def2153f28b85190c0011e63d54b42c948fb26a9827e8fe1172180017fc798f49993a54b42c375f25014a4991224cc518a50de1c17232688b0f94704240043f,
0xbed7f2fc580271be312610b356e92606a1c04f9db18628c0019f35e78ca5037000bfd8330bb6e272642fc62edd54b47f62cf6171836000bed2aa621ab1ee444c68c6074cf9970e4af12ca4d1f90fd95bd75db4896e4e76176dc4f9147850413c32303a0017dafe5ff1e528b286560c819a4d3361c18409c03a1ca13c3f0f36da912dc12062185a499e636c8a0225c63c1b40364cc9d10b3e4a02a32c919d2aa0740047906e0d929a6a42c7ea608a4,
0x2cec204f8a3000bfd8db1e5600a22903f0011e63d208098e2d2301d1611ee48c6b8d898636a2144694c9c19d32a8a174356998abd8d8360011e527a478d72440e8005f6bf97fc7a32c6a834ab4632c80152b0638c78c5aac07e8223ac7703a3b01b52221b0fc39037146a08d18eb0220ccdeb2816a131efbdd9aee2c5b4e748c66e7b2df486f5dc906e02200008c0d336b8c383df6102d47d3280220017dafe656cc45a8b68aef75bc2c0976045c2811,
0x48c0763d8b02260017f42484a054880005fd6dcde90d610271fabea238095ee8058481e4c78f568f0953c109000bf98eb205686b9a1c449cc4628e07900c0143b90c71677c84b08b6e2707abf57f4470bc3dd3724343b8005fe0caca3752180017f47a48c0745847b9235d910a233de1dc3b800016c204e0241eafd5b99785586e4848005fcbfccf2b0640ad22201589713c140e0000bf90404c68e28c1b19e8969f00ab20888ad06d8005f60ccf709c,
0x410b8c8c19734e54514ae96c245c8d0005049557e918000bf95e2c035e068002fe03484c9a011498c9d95b315d2d841f8e015c44c8ba824aabf15e2c035e044002fe33e65c3942787e1e55814f3e0c815a1170003dd2a88232eba8898005fcbfc6d8f74aa9443bab035c62e1fab45581c98c9a30543ad8e10915c02d840241eadccc78060f3090570005fcd1d3c11000a2b8869137ba63c8e2c07ea2b800306616270573f56b02b80047ab285d5c58d5,
0x35449509869242ad29911c632c81a3872054ac04c31c08018defbdd228c2c869830862ee92926580270c7b0805641005b282253c50437381aab4cdb784aa4980012634649d0412a65002d840f531e6ccaf926000bfaca11284863c3c92a000c042619b6501487d30824e001412550f6bf0930000352548d1aa24a84c34921568471900725600dc8d0005fd2d08327f63849400069a44c2e64cc8228101ee921000d861fab4560c808e000498c9d98913,
0xeea092a8f75f81dc002fe5fe1dc138b86c2b8974c8a1ee945fabfa4b29bc75bd71c836e8127f638c748327c35c1dc002fb06648e0e0db000bf95fabb35c2e0002ff426ba48db611b63dd28bf50ee9657526f560f5dae1ae87e394725320e5165a382fa4a02dba8b8610f747a90d3661dc002fe5ff1e63d2bc580270c7b08b586f40680b13e59c591df4109180e8f71609563d9a3922356359514c2ee910aa44a6656c70e446c025653471640017f2ff,
0x1a61dc002fe5fe1dd8db1e9540a80a86c63309c8db6113207d2619f32ec9d432e94265a975495688b000f800560ad0d711b000d844ca4c03ec9d74a1391407c001aa24a1a509899000bed7f2ff4995b993ae94264184c9ae165408190331a048ed99a703e545ba9d12246dd6e0f213ec200f8005f61dccb19e498c9d988b2234d86d75025c484e450271ee44c499231a07453787700002558343640ad08d0004fe9f18e8b20004689324c64ecad988b2,
0x3e851084778ea2445ea13268044002fe0a8afcd70bd000bf9b08994995b993b2b662ba5098271261dc48a7f164c70d71061220017dafe5ff1e681032066340918a90c4f743e1a77ae544721d11b76cc8d9121ce6dc6aadc8f72204fb988c2c202a8c81e4ac65518f56ac661202a110c71d22801222f5170b0b465d93a23d12200185b758fe46c003186410981780e6ea01c8939836e120640005f667ccbaea92aac58db1d64020d3f8c834f408d7033,
0x3805212014000beccf8404211dc33c7534efdd58b1b63ac8041a7f028ba9e3040000bf8203f7580069decaa50c05613840000bfe3aa4d5be14a3bdb963469d4b040000bed0993424418647183222ab18330b492dd664c874fe101b9bdd04816c8a01c90909a12c277c0ac0360914111d63b8c832f0e96f824000bfc6431e04cf08291a73363ad6fc301900017f87213868d808eb336da1718c8000bed7f2ff0fe68ccf8eb2b248e041eb58024400011,
0x9e0e5e5bb7348c60809c863384993c3b057ead109b202233cc8a0005f7099574648710ad75aec45c4980047a3287e138914000bfe3d2644e49b10a8b490c650d44a04d31955909a632790778db0011e86423d4e49b2d1840000bed7f47a04809c2a2bf90af7dee98e60cc215659405a44406b732d41ec680402462a4d38e72b235526a598f73180a3891908f53926cb46050004794cc9d1373e4352aa0640005fcbfd8e31d054ac58c9eb56a244002fb,
0x90e84dbc1342445f1602b83e6c354013000095526a5941049d3a8d58f7222634630b616c0019f7ee450c5aac24c84158ac8636c8112ab590ac198459405b6b211b737b0a1803bbd24e0017f2ff034b018f4aa0540558cc270fea19babbd05b3ac03b7324c001580545a0c6d1281a2280017dc792461008a2b0a36c809106191cad0c1d1c84c4442db0b7bb3b5c79c448e16c002fb5fd1e63d18b344ab06da3d4cc9d13754b7c8654d4a524d47388a243,
0x920017f9e0310ad024b207e4e21572d85a8641d2a935468c8248008f31e921a4427071d3a2733f44e40047a4e29c8fc938000bf9602b83104d8000d02609549a8005f6bf8cb9ab504955985b9580851082ee590c2912ae690ac18988005f616c9893026649d41337b72bb9852e660d2155c21326816c002fe8eab7e3bdb9420a087619f954a180ac272660017f208428c056fac01d8c8adccaa50c05613931000bed7f123152c5873b06616dd642cc9,
0x26c8d987db40a261ced942092000544f2b674888d823000bec0a05b2624d5042148eb1dc1184925e84c9118322251924c0e0280017daff452488c19db222c19249365c6c5d8d0eb0920017daff8f49553a8d53366fd14c7b911318910a80c318cc1aac222c1985a496eb2157185290edcc9b35c1d6da2420239f69e2553dd1e0f09d004e272f22780494e29c89c2401b0298741893e23e56c45ea92b71d2823000bfa432a73506b08b0490ac1e458c27,
0x33efdd58b1b64108ed62b550cf61de80d1160017f85b1d409da8bdf5c4668c1b321e93542d8005f6bf82d99231661c8508bb683e2d9caa108c3d4119f1da16c002fb9d53e83dbd833efdecb884562c3d8ea801160017d8f40a4f604205b9d41eccfbf7562c6ed60ed61e16c004d51e525a12aea2cd1302d8009f535677332086148002ff60cc2d24b7523721d1b0ea9f56d0c3cf8116dcc270005f6341412550f76e5eeaee04e461854ea5ccc192491b,
0x5fd1e42d99f7ee1b10801a580c7a5501584ea1879b445dcba9731a761a3fc6ab8a48e3302d8005f6a092adb95dcb998508b00067dfbab164108e132b550cef676bdf7ba01c0706c00016d2aa4d33efdc36210562c8211c2656aa19deced7bef740380e0b60017dafe5fe0696031e9540a81401563309d4334477abb82aceb34e61c06974610148360005fc4cc2d8f79540543642733efdd432c0b72c357305b0008402db08116a0adcb0e5cc16c002fe,
0x12205508427580a18c7891000bee3cc7a9f4d9071ae26649e21327c1b68f5332744dd52dff9a92809483ead345c63d7628659f0f86d8005fcbfc038b1420ad58cc240542218e3890aa034c3ba46103d13f8521f20017fbfd8103c0750979f5374475b4665094c38439de3c000351838b88780005fcbfdce85501a61de5b081e814a6a8ea334d45710b1000bf97fac031ee755e05563c61c15028018c65ef80d00ec21b9cf80a4668752e26a201c002fb,
0x6342a4088005f6bfe825078e71d00820ba071e008a50650cac1903349805011a139141242759405a22c48c755be9363b9336342a4080005f616c918a922469c73a754b23563dc8898d18c200f0122f7dec0271f201ddb21004463dceab19dac80488005f6bf95ac24044351c4b640aab70c3822000bf97f8db31eb010828056ac718c82a1f20017f28684f08c0a81b5632a98421013836c002fe5fe3e5450db1d4d457119a6649fd3c0b26380a083425,
0x7b8ed8138226c968c642dc4e48151699231661d398390ab579de59202800048b649f438d714f5b58cc9844d51e8244002ff1d49fda8b325c4244002ff31eac58c31d641098488141d409d3fb517becc9710140002c5cebdf9da244004798f568c6427240a8b5398149f49a8601f63ba94953c15028001ee39cb77611e7814000bf97fc798f4b00c7abc63d2a8140ff02b09d43007b463212327240ae4539a4432a6a529aa87fe01c004755be9363b933,
0x164c70d71060440017f4fa174154d71ed1727c45b8931a14093c27c84c088002fb5fcbfe3d09932c6a997c000d29e109c262a01547c27c0514965518b63892a7b24e6500c80a1d61a048d41255116c29249425c476c0a0004b23dc492103cc050002fb5ff1e9283286560c819a4c49408ca4b7142717e4504909c0b4458110b648c5491234e39d3aa5900e8400a28a1f2f611b4011d4b89b2007000bf97fc798f40515ab198480a86a31c63c245efbd8,
0x921380888b0b648c54b161e09d4038006c20503b88d3541a40a000498ba59388d00084cb5077000bed7f47a028932b7327656cc574a4e4274b648c5f0441f1753d79ce2943bcfa1746482a80d35c7b5840b91e47c6550b71f624c48d0211a0cc698140009e13e4261220017dafe5ff1e81381f1c824d080770734081992346c69c8d95122439ce89b7a40b713b3980aa7b5d90b9b4680936077000bf93f8b26386b883039000bf8110271263428127f,
0x54eb9ecd004000d85aba540b60017f2ff8f2c718eb740540a002319716e602324735d4813e357a04010002fe00ac71ba00c008e60060005f6bfc19594218c198582e50495449db900abb975374230c289b2ad4200b8002fe5fe3403e2ea232f5c178a56431181502e638f740282e0000512a19eb5d3e9aba130ee09c1cae2127408110492a253cd1822000bece49d1246124005b1114914118005f6bfe39c7441605128007650cac1903349808d09877,
0x5c4ba50987700808903a0ca064ad2a25833d3e8e33d704e3901c85a9cf408f6bdd0661260385c145098061234a315c73ab160cc2dbac8422aab4c78040007fcf81480180017f8060180101959405cf7585a0741940c9583d4a8724cf4fa22a168f8004000bf97fc790094081ccfa1746492a5204f015406adca0693d3b1ae3dac2049b8b4f9378298f2050c6c7d8a70f8ba9eb8c79ce294418c67bb0c10831a1921313a42745a070748967281791c5a3,
0xbc0017f2ff8f20a8143197169da8f9fd986985329a97c72ac140005fcbfc7bdb960035cd1c505620a99032556a124002675376e41e80039267ccb94f078000248d02a253cd182e000bf97f9575762798db1e9540a8140741ecc65909370595fce4451a14a3d1882c000b80db5575b6eacff5a30580017f05ba66aeda1caa50a056138220014b648c5f0082f50988d2680fc0650303e3805711703444d412555f80100025433c0f01600c000bed7f85b,
0x34c3902d1ed0582280e02e5049544988bb72135832ee5d4c788c1367341c587a4384e036d18cb73a010002fe5ff40a0782850aa243db1c63d09c1e015038178758c650014c3a3190380023cc5f43e8e53288a000bfe3d074486e69751510929b1200ef070e5ab7d623201d00051fb46075ca074000becd38c75dc178002fe3a8b802f5250a61109ba310e947ed181d72814c002ff202b9c7141e9721d0002ff8f5095c58bf4ec82518d1f48638acc190,
0x56884c1fb196404d005072054ac00fb4706ec70c5cf1130ab279b73b283e895066848c2104079208130c7b2b81a66ced9420280017dafe8f40727b24649c0880a32f1320d2ca10c4269248d8555c53d64da3671e7616e09d240e2190d6c05f0740a00017aad109b20a4402890b9f9e73c4110005fd1e925243662b88c1adc7301550980a0d2eb1560900380017dafe5ff1e926327656cc52824e00882d079e92f44c92a258410678e33d74a4089712e9,
0x4ea3213922d40a90139a6a5a2674cab211c2134002fe8f4c66121105a20544ba37866948140005f71e9098240c32389a00a2442a0c19d8222ab18330b492dd664c876e60b1d74f09c14fd232b4050090004799d891139a6a32a0b0002fe5ff1e98cc240544f40a87963c9484e0220500b1040c3336620969630500017fc7a1ee3402f2641865fc75a402f80b0002d11b0614140005049557e0f70440017dafe5fe658d525441724e81c5f02816c8e0bd,
0x60cc215651db280b43bb731163400881b344668138517be06c002ff8f40b00d843b70760278420cc919cb84d54e14c751272602a4642724ea8b502a4227c06c0047a3290a929066000bee3cc7a72ea9ea0d7f75c135080670d82a4738c84e49d502a424e69a964bf609a0017f2ff7b0f72d601b63d2a81508e86c06c00043b70762a0bae09aa344bbe09c6e4568d3964214c002fe5fe1358f4aa0540561b04d0011e63d5ac1ee965ef4e26389fc938a9,
0x5001fd5adb96eae74895a37729c8242403e8f1c5328b54ad003d8003ba0bc890e70f663da62b1500c74178008f4ad58cc241b8221203a44e568c3d8006ea46def02f642372d5a18480b14178005fcb004e2b831ec6d58874000bed412550f76e6062ee5d4461879360a60017d813b284318584d3d25e81006292c13d4125566f6e5772ea61e4d8288001a067c8c84f0001283298709a00105d038f006e790074276502701b000bf8122bf0a9214ee987,
0x5d41214338a7733b02231002a0017dafe8f30e9772ea5be69d9d3f74fe2718e4aa1fe055c54279d83cd398cc0be0001786c33ec055882f000bed7f2ff2462a4d395905e9fd448b263872c1510656217d3eb193ba61db73016ea12173399110752b12e03020bc002fb8f491ab52e02406d44400092c1f17536e05eac42d1cb05e0017d9e92f4080364962462a43e2ea34e565b707b30e0bc243d8492449db0f90fe0017f47a0aa4183c05a63909e121cb,
0x860382205c144144fca6009adb98b2ee01c0017dab10bebb8c210e55ac2dba84d908134005b963e35c2f8006029356fab1b7235d8f85100034180a4d5beac6dc82f0880018e8c501d0980700033e68c548d705e0017dafe5ff1e4288531a01fc13bdf7ba10c0742605e8424585f2462a4d3b784b29340ab6e5d4ce93fb1c0544187fb193bae2a762444e6995881a9198ffc222a871e054002fe5feb004e2b831ec7a5502a20c3fc0ab198b6774c3c27,
0x918b892a183416bd91284e90a1440004d40e8309924da076e63ea795c4f7124a8eb2814613051000a092adb909a000680150861342e2824ab6e4218008f481d0613225740cfcc7d4c0b8adc85f4929e558d9484c170002fe1526ad6021056ac64578df616f7045ae22651f68184d00006c54c956c410c003006a49540d8005f6bb8c22e6492b88c19db5ec054002fb5ff1e80da548fa6ee472524261dc82b0890ad6c300ea02a81d0613225609defbdd,
0x672099dcac056a840130005fea287cd5a7bca4d51826464c7140026000bed7f47a7fafdd710a94eb1f4cd1833b102105c78058b803fd9405b48803a13744afd5628d3badcc2106648c9c890397480a9ea33391100018311b8020924287f00017c2e3167ee2a4300005fec294b37e05ac2d24b7523723243ae24a8de0c1a0b50036a64db30be001733066169255c48c5c4950c1a0b5ec894274850b80017d8515dcb7d03a824aa22c8c30a60cc2d24ab8,
0xb28c20d385f1f22cd2ca6776cb70c39b10f0b6e13a3f140918750277365e8100a90f6180002fb5fcbb96faea34e81c30259110170132548fb239712137bef6124875b28ce8472dc30f5903c11f84e09c5005c000bf905c780ff6529102600e84c54abf33e1b0c3a10558498130004921fd7107f000bfaca02da4401d09abf90a774c3b085b8ab1b988e5c4668ec02c210e29d10264f0098003d876c3e4470005f6bfa3d00db70108332462400a1cbaa7,
0x4a860c3120b09418493a1309c04c000604171e00880db281858321390a138068005f6bfa3d007048afe429dd30ec19842dc5580b5b98785c4036dc19a3b00b0840420cc9189038fa82eb93c0280ce69c1307b01a0017d8672470e8338005ff1e63d05f4b2099ef0e59c4c7841a754e432116a054e69a8e819d32a4005223804c0017f5ac1f2c79dc90756a8403d8005f6f60421a711c1e0002fb5fcbfe3d2548fa6ee472e2426f7dec3dc4924143a884,
0x5ff1e8218510b803580bf76b881c918a97fb0218b2e24b31f4c19d84171e17007fb280b691007426afd561dd6e62e42106648c9c9c7aa76db51874305ab4a28038005fcbfc06a07418934225b905ec618db1d640a4a06ac256a0a99280d000034099e949a046dc82f8f11f5713d849236eca00d00004c132548fb23971213492414893080d8ae108013000bf905c7800e0915fc8530ec195611233e1b09321004c0017d813b28c1985a4957123171210,
0x650cb12824e32c6aa7b25449482e49d0366317d2180d0b64715fab44264d01fb1964007c3902a56062c1bb1c558004dedb76104344e0223463ac0304c16c2d5c599b7ba91c6c86e9cef5c00800410424030005fc029a3bac01760800b086e63d40318f8481e4008005fcbfd711835b8e602a846426c6691069054c2edbb1c976070068005f6bfe3d0320660512832b494525b8c5f01c01d040773d323805122a4495199306a072163c02400e0017dafe,
0xb0c218cb201380a81aa7c638c2c039d6530010002b4b6e0fd901bd560c200389c3ac1f066a5962e020002540080195a5b707ec80deab0610270039d633e44c7e41073c4369918b0080005b07334ed1c5ad327ba62c86807000bed81b51a65379468ac6c8789eda416e12f1701f1b36a1c030009cf561eb804606d9299004000bf97fab407ec65901bd054ac18e0638800583939206f35c39804000bf97fc798f4d39a98080214b92f8238e71d002007,
0xbfa3d00441001905a0f4a81547c3597b3496552560f935cde88a32e90c68b920bc05c020008f54b648c5f98c90c042132680181f9bd610271fa87c5d4f64760824ba018003036bc6f58409c7ea1f1eca5400c018002fe17b2d0928554f0d79cc1bd610120c5d644f8d452a071844020002fe8f47a696c918bf3192180417b2d0928554f0d79cc1bd610120c5d644f8d452a071844010002fb5fcbfd09934008d35acbd9ab002181a78a64d79469bd,
0x11245099348bf3192180b5696dc1fb196406f4152b0610c704e02269ad65ec825ab00393c532316435ee80584a1cceb298008001a3b9e282038004da4f062c86bdd00b09692a88876034002fb5fcbfd81d354f0d78deb08138089a6b5951b5602c3196400a81a8254f8c718598b21af7402c250e67594c00b000bfa3cc7a41683e99a549681547c3d9a6b495cc4aa4ad6fdc59bd114075845311ba7f4242614d462df0a0633aaa2662a0abeea974006,
0x52cd65802825c666c070003ad23d8080b000bf97fb2f968d1d5a073632c80eb02a1bcac18f44706e0684a3eb6020180047a49553593b2b66202296a132692462fa4300acbdcf00e568f5d8cb20a723795844700a0017f2ff8f49e29935e51ada95a5b7632c8015025560c70f144731643402bdd061561ebb594ac9528aa3718310147aae0e52f01b8120e70940280000b09692873510758a743b00a0017dafe5ff1e819b2865893a7b24a6620100352d,
0x51a929b54f606693994004000bf80235400683d5fcb46d4a34018005f71e802cf649c9699432b0425262f8030222f65a36a51a00c00213268044002fb5fcbfc03278a64a35b52b4632c801502b06a0955831c63cc222389c0620412e8731020397e425410f7ded0126029514131746e66d454400e4e142b07971200c1c185022e556a45685a0f8018008f33b12226a32a664df15d022000eb037602251f5810000bfd2e873102bf212a08024c058ba8a,
0x9d8c718f26a402f84fcac62528bc010005fcbfe3d53251ada95a3196400a815ab0638c79844473cc8043a0105e07e57e26001a0017f2ff8f4cad98bd9ab093a7b25611490c02a8d6d4ad2dbb196400a812ab063878806805000bf9a3b9e098062929d663c1587e1af00a0017dc7a066ca19624e9ed4b5254916635622fcc6486015a3bac053494010bb740008002fb5fcbfd46a786bc1618cb200540d412a7c638c2cf100d00a0017dafe8f4afe5a008,
0x4798f497c01a074184ca8192b4a8d35ac80442689401005494525b8cf68be9392d246651676df80d65ed1dd6018
]
private def chunks_0_2 : List Nat := c_0_2_0
private def exp_0_2 : List (Nat × (Nat × Nat)) := [
(1432,0x10000000000000000000000000000,0x10000000100001001100000600000000),
(14,0x400000000000000004100020000,0x800044000000400040010000000000000),
(1276,0x10000000000000000000000000000000,0x100001001100000600004000),
(565,0x1000000000000004400000004040000000,0x0),
(770,0x1800000040000000000000000000000000,0x400000004000000000000),
(1088,0x1000000040000000000000000000000000,0x40400000014004000000000),
(1214,0x1000000040400000000000004400020000,0x800040000040400040010000000000000),
(1300,0x0,0x200000000016000000),
(1394,0x400000000000000004000020000,0x800044000000400040010001000000000),
(158,0x500,0x400000000000),
(326,0x100000000000000000000000,0x240000054000000000000000000000),
(363,0x1004000004000,0x90000000000000),
(369,0x100000000000000000000000,0x1000100008100000081),
(720,0x1010,0x11000000001001100008000004000),
(469,0xc0c00000000000000000000000,0x40000040000000000000000000000),
(1116,0x400000000400021004010920000,0x400040010000002080000),
(381,0x2000000000400000800820004100000200,0x40000000000800040000040480004011400000004400),
(512,0x0,0x800080088000080000200400),
(705,0x80000000200000000000,0x800000088000000000200400),
(751,0xc00000000000000000000000,0x40080040c00000010000000000000),
(1037,0x4000000000808800000000000000000000,0x80008000000000004000),
(768,0x10000000000000000000000000000000000,0x800000008000000000000400),
(1040,0x2000c00000000000000000000000000,0x20000040000000c00000000000000000000),
(1034,0x300000400000000000000000000000,0x400000000000000000400000000000000),
(1110,0x10000000000000000000000004000000000,0x80000000008000001000005000),
(493,0x10000000000000000000000004000000000,0x80000000008000000000005000),
(1166,0x10000000080000000008800000000000000,0x800000000014000000000000),
(1172,0x30000000080000000000000000000000000,0x800000000002000000),
(1176,0xa00a0000000000000000000000,0x2a00000000000000000000000),
(1197,0x10000000080000000000c00000000000000,0x8000000008c0000044004000002000000),
(861,0x2000000040000000000000080000000400,0x800040000040000044000000000000000),
(771,0x10000000080000000000000000000000000,0x800800000004000204000000),
(485,0x404000000000000000000000000,0x88000000000000000c0000000000280000),
(829,0x20004000010200,0x40000040400000000000200305000),
(58,0x100040400000000000004000000000,0x800000000000400001000000000000000),
(154,0x0,0x800000040040404000010000000000000),
(721,0x0,0x98000040000000),
(266,0x50000500000000000000000000000,0x50004000000000000000000000),
(383,0x10000000000000,0x11100000001),
(24,0x4000000004000000004000520000,0x800000040004000044080010230001000),
(136,0x80000000008800009000100400,0x80800004000002800000),
(92,0x1004000000000,0x800000040044404044000000000080000),
(117,0x4000000004000001004000120000,0x800000040044400444080010000080000),
(110,0x400000000400000000000000000000000,0x400000400000000000001),
(148,0x0,0x800000040044004000000000100000000),
(9,0x100000400000000000004000000000,0x800000000000400001000000000000000),
(260,0x4000000000,0x4000000040404000400000000000),
(305,0x840800000000000000,0x40000000000000000000000000004000000000000000),
(488,0x40c00000000000000,0x4000000000000000000000000000c000000000000000),
(242,0x80000000008800000000001010,0x80000000000a000000),
(318,0x200000500000000000000000000000,0x800000010000000500000000000000000),
(377,0xc0c00000000000000,0x40400000000000000000),
(31,0x100000400404040000004000000000,0xc00000000000000401000000000000000),
(127,0x1400000400000000000000000002000000,0x40000000400000000010000000),
(209,0x4000000000,0x2000004040000000404000000010000000),
(370,0x440000000000004000000000,0x2000000000000000404000000010000000),
(345,0x8001000000000001000000000004000,0x2020200000004000004000000000000000),
(351,0x660000000000000000000000,0x4040000000000000000000000000),
(541,0x1000000000000000,0x8000000010000000000000202000000),
(545,0x4100,0x2000004000004000000400000000000000),
(584,0x1000010004000,0x10000000000000),
(295,0x20000010010000000000120000000000,0x1000000000000080000000000),
(343,0x8000010000010000010100000000000,0x100000000004000000000000),
(444,0x0,0x484000000000),
(458,0xc0c0000000000000000000000,0x440000000000000000000000000),
(455,0x28000010000000000000100000000000,0x0),
(99,0x0,0x2000000000400000000400000000000000),
(402,0x2000000000080008c00000000000000,0x4000000000a00040004000000000000004),
(629,0x0,0x2000000020400000004000000000000010),
(153,0x0,0x10010001000000010000000000000000),
(229,0x30300000000000000000000000,0x10000000000000000000000),
(253,0x10000000000000000000000000,0x10000000000010010000000000000000),
(108,0x400000000040404000c10100000000604,0x40000000002800000400400840404000005002001000),
(169,0x60060000000000000000000000,0x4400000000000000000000000),
(301,0x1400004000000000000000000000000010,0x800000000000000040000001000000000),
(332,0x1400100000000000400000000000000000,0x42800000020000000004700001000000000),
(335,0x40400000000000100000100000,0x800000000000040040000000000000000),
(376,0x8000800000000800000000000000,0x800800020000002000000),
(454,0x100030000000000000000000000000,0x300000000000004),
(172,0x40000480000000800000000000000,0x400048008000a4000006000000),
(29,0x1400000000000000000400000000000200,0x2800000000000000044010001000000000),
(203,0x20000000000000000000000000,0x200000000000014),
(8,0x400000000000000000,0x3000000000400000004000000000000000),
(347,0x400040004000400000000000000000000,0x1800000400000000040000000000000000),
(352,0x400000404000000000000000000030000,0x40004000000011001000000000),
(355,0x100020000000403001104010030114,0x40000480844218051102000081),
(195,0x400000400000400000020000000000000,0x1800000004000004000000000000000000),
(285,0x400000000400400400400000000000000,0x1800000000000000040010001000000000),
(206,0x400100000400000400000000000000200,0x43800000000000000005310001002000000),
(74,0x400000000000000000000000,0x1000000000000040004000100000001000),
(299,0x344000500000003000000000000000,0x60000400000390000000000004),
(378,0x0,0x200040045000000100000000000001),
(132,0x400000000400000400200000010000000,0x3800000020000000004000001002000000),
(116,0x400000000000000000000000,0x1000004000000040400000000040000000),
(157,0x400,0x3000000000004040004000000000000000),
(257,0x400000000000000,0x3000000000400000004004080000000000),
(342,0x10000000,0x3800000000400000404000001002000000),
(68,0xc00000000400040000010000000000000,0x3000000000000000004000001000000000),
(380,0x100000000000203000004040000000,0x20000100000000200040000000080),
(139,0x800044020400400000410110010000000,0x40004040404084401002000410),
(237,0xc00000000400000000000004010004000,0x3000000000000000400010001002000000),
(359,0x100020000000000000000000008090,0x1300000000000000),
(213,0x800144020400000203400004050108100,0x40044000000380000002000081),
(466,0xc00144020400400002400024150108100,0x1000000040044040000380081002000481),
(475,0x800144020500000202400000010000000,0x40044000000390000002000080),
(133,0x600000000600000000000000,0x3000000020000040006010000000000000),
(134,0x4000600000000200000000000000,0x3000000020000000006010400000004000),
(473,0x60000600000000000000000000000,0x60004000000000000000000000),
(88,0xc00004004600600040020004100000000,0x20060000802080281001000000080),
(105,0x100000301620000000000000000000,0x60004040005080000000000000),
(319,0x6000600000000000000000000000,0x0),
(258,0x10,0x4040000040404000401000000000),
(478,0x10000000000010,0x400000004000),
(489,0x344000500220000000000000000000,0x80400000000000),
(284,0x120000000000000000000000000000,0x110000000000000000300000000000081),
(313,0x100000000000003000000000000000,0x300000000000000004000000),
(121,0xc00000000400000000010000000000010,0x3000000000000000004000001000000000),
(142,0xc00100100400000003421004000008104,0x810000000401040012001100014020000c1),
(143,0x400000000020004000010000,0x2000000000000400004000001000000010),
(187,0xc00000000404000000000000000000000,0x2000000000000000000000000000000000),
(291,0x400004000400000400600000000000000,0x3000000000000000044010401002004000),
(106,0x100000200000000000000000000000,0x2000082000000000000000047500000000000004),
(79,0x140000700600000000000000000000,0x3000000060004040007580400000004000),
(125,0x40000500000000000000000004101,0x2000000040004000000500000000000080),
(103,0x0,0x400000000000010),
(201,0x10000000001000000000000000,0x10010000000c000402000000),
(38,0x0,0x400000040044000000000002000),
(73,0x400000,0x440004000040000000000100000),
(86,0x300000540000001020000000002000,0xc0000000010000000000110001002010080),
(179,0x100000000000101000000000000000,0x140000000000000000000000000000000000),
(57,0x400400000601000000000000,0x400000000000040004000010000000000),
(70,0x1000040060040400000c10000010000410,0x40000000002000000404400840404004001002005000),
(89,0x10000000,0x40404000040400000000000000000),
(160,0x100030020000003000000000001000,0x4000000000200000000000000020a000000),
(100,0x20000000000200,0x40400000040044080000200000000),
(83,0x0,0x1000000004000040040000000000000000),
(124,0x8000090000000000000000000000,0x900900000000040000000),
(193,0x10000000000000000000000,0x10000001000000005000000000),
(170,0x8000080000001000000000000000,0x10000900800010001042000000),
(198,0x20000000800080000000000220000000000,0x80000000000),
(205,0x440000000000,0x80800800004010082000000),
(207,0x880000000000000000000000,0x800000010000000000000),
(212,0x2000000000000400e00000000000000,0x4400000000000000804000000000000000),
(146,0x800000000002200,0x80800800004000002000000),
(175,0x100070000000000000000000000000,0x400000000440000000000000000000000),
(189,0x28000000080080000000800000000000000,0x800000000800000080002a00000),
(130,0x20000000080080000000800000000000000,0x800000000800000080002000000),
(185,0x400000000000000000000008000,0x2400000000400000004000000000000000),
(214,0x24000000000000008000000000000000000,0x8000000800000000000000000000000000),
(216,0x20000000000000440000000000,0x200005000000010),
(220,0x60600000000000000000000000,0x400000000040000000000000000000000),
(51,0x1000000000400000400000000010000000,0x2000040000000400040000000000000000),
(226,0x1000000400000000400000004060000000,0x2000000000000000004000000000000000),
(230,0x4000008000000008000000004000000000,0x80000800000011001000000000),
(236,0x4000008000080000000800004000000000,0x8000000008000000000000080000000000),
(129,0x20000000080080000000000000000000000,0x80800000080002000000),
(240,0x4000008000080000000800000000000000,0x20000000000000880000000081000000000),
(246,0x4000000000000000000800000000000000,0x880800000081002000000),
(252,0x0,0x30000000000000880000000080000000000),
(270,0x1800000400000009000000000000000,0x400000000000000004200000000000000),
(64,0x1000008080044400600000000000000,0x8000a000000),
(111,0x4010000000,0x8000000080008000480000000000),
(155,0x0,0x10000000000000080000000090000000000),
(54,0xcc000000000000000000000000,0x40000040000000000000000000000),
(28,0x0,0x20000000004000000000001010),
(53,0x40000840400c10000000000000,0x400000080440080844104000002001000),
(62,0x2000000040000040000000080000000000,0x1000000000000000040000001000000000),
(162,0x800000000000400,0x80000080008010081000005000),
(223,0x2000000440040040400000000010000000,0x1000000000000000040000001002000000),
(267,0x8000000000000,0x10001000100000),
(271,0x100010920000,0x2000000),
(274,0x80000000000800000000000000,0x880800004081002000000),
(25,0x80000000000000000000000000,0x10000000000000080000000080000000000),
(279,0x10000008000000000000000000000000000,0x80000800000000002000000),
(292,0x40400000000000000000000000,0x40400000040040000000000000000),
(183,0x40000000000000000000000000,0x1000000000000040000000080000000000),
(177,0x0,0x800000404000000040000000000000000),
(281,0x800000040000000400000000000000000,0x1000000004400000044000000000000000),
(152,0x1000000040400000400400000010000000,0x400000000040000000000000000),
(282,0x21000010000000,0x40000000),
(188,0x40000000000000000000000000,0x1000000000000040040000000000000000),
(199,0x2000000010001000,0x4001000080800000800200000000000080),
(63,0x10000000000000b000000014001000,0x4000000080800000800300000000000080),
(275,0x80000000000c00000000000000,0x1100000000c000000040000000000000000),
(304,0x80c00000000c00000000000000,0x1000000000000000840000000002000000),
(309,0x800000000000000000000000,0x10000000000000080000000010000000000),
(77,0x1000000000400000400421004010000000,0x40000040044010001000000000),
(81,0x1000000400400000000400104000100000,0x40004040044011011000004000),
(138,0x0,0x80800800001000002000000),
(218,0x800000010100000,0x18000000008000000800000001042000000),
(56,0x40000000000000000000000000,0x800000400000040040000000000000000),
(144,0x100000,0x800000004040000040000000000000000),
(118,0xc00000400000000000000,0x4000000000000000),
(140,0x0,0x2400000000400400004000000000000000),
(34,0x100000000000000000000000000000,0x400000000000000001400000000000000),
(11,0x2000000040000040000400000010000000,0x1400000000000000400000001002000000),
(45,0x40400c0000000000000000000000,0x404400800000010000000000000),
(59,0xc00c0000000000000000000000,0x4400000000000000000000000),
(60,0x20000000000000000000000000000000000,0xc02000000000000c00000000000000000),
(72,0x24000000000080008000800020000000000,0x800880000081002000000),
(93,0x800080000000000220000000000,0x800000000080000000000),
(33,0x10000000000000000000800000000000000,0x80080800000081002000000),
(43,0x300000400000000000000000000000,0x400000040040000000300000000000004),
(78,0x80080000000000000000000000,0x80000001c000000000000),
(82,0x1000000000440400000000400000000000,0x80800800000010002000000),
(115,0x0,0x10000000000000080080000010000000000),
(67,0x80000000000000000000000,0x800088010001000080400),
(20,0xc00000000000000010000000,0x22000000000000800004010000000000000),
(26,0x30000000000000008000000000000000000,0x80000000000000002000000),
(76,0x20000000000000000000000000000000000,0x80000800000000002000000),
(94,0x4000008000408000000420004010000000,0x2400000840000000004010001002000000),
(119,0x88000008800004010104100,0x10000000000000800800000001002000000),
(0,0x10000200,0x4000000000000000),
(6,0x2000000044080040000020000000000200,0x40080040480848001000010005000),
(7,0x2000000040400000000000000000000400,0x400040000040040044000004000000000),
(5,0x2800000040400000000000001000001000,0x40000040080840000000210000400),
(10,0x100000000c0400000000800000000000000,0x40000040000000014000000000400),
(13,0x10000000000000000000800020000020000,0x80000080800010000010204400),
(15,0x100000000c4400000000000001000001000,0x40000040080000000080800000400),
(16,0xc0000c00000000000000,0x40000000000000000),
(1,0x2000100040400000000c00000000000200,0x40000000000400040000040000005000004010000000)
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem chk_0_2 : blockCheck 11 11 2047 127 1282 87 0x3000000000005aa00000000031b6c0000000000bbe8010600180004400210200020010000002ff80006004b8a3800180005c2000000081802858918111080040248000ca080a0000200800b080000000100001fbc1034011d1c0000002eead001000c00e0202c8c8c8211004122640000900802800002a80800c10410400a0000201ae00170017329998800006204000680880188811111002e00041331cd10000000000000008000200000000000c40080c0000000004804000c40000400000000c004204000020441053040bebd7affec2604407f00000010217a3538fe6c00000000002020220021c507140000000230300000000030202232c5089c04440008111028a8a228affbfcd74706b8aa8fcaffdfff703099a888aa8fffffcdff0ffe2feb82fffff5370034112f04305f041541eb92fa415fffe2a68af9ae955ff551df7dff87dfdfc3107017ffffffffeffe000000400000000a8002e03402000080020000020001801050801a000200000200000000c000842200000000000000000002227ae7a8faebaa208dbefaeb80f0f0bdfdfefdc0edf7d4197f3f3ff16a48788c000d0f500551758c0800803000000000cf0f0bb4f14ff36ffb0cb8c0f448fcc0edcde0edffcc080d75fc000530000003ffff7bf3dcb9fd2b0a820 0xff35ffff4ef3effe58ef95da652413008f3bf17270ea75d654383487fafb7f51f75779edf8e35f3d557bfff422257bff340c75b4cbfedfbd0efccf037bafffe3bf F_0 known_0_2 chunks_0_2 exp_0_2 = true := by decide +kernel
private def known_0_3 : List (Nat × Nat) := known_0_2 ++ exp_0_2.map Prod.snd

private def c_0_3_0 : List Nat := [
0x4e9f973aea59e5edf8dd32302b107e10ba841c49b54656ad3080000f08b041bd55f201d5a39159049f080006be00dad907ba81e041b55c1e0016042584d20d14a139ac78ed95c788d031084c56be00daece9a22bd8560ac000b156342584cbf228311504b917602a0569f973aea59f74f044a28230d618e0e3b21e29fdd420ed9507a1090771e6b6080015182a53fc1c001602c55ea0cd8d6081ca764eec8f7e350911e0b9de404ba17855c27d8c608,
0x4597398f0da590b715be0f000c699525d65400162ac684c7840153fa881e11635542775641dc7b4983d8d25d654a0a94ae40540ad752cfba784163d2b59099401000580add58174c200016032eb9d5c18f39459e36843dd35b983c002c058d84019af9568cbab82cfba6009162c75903c40100058cb997524e052ff59700084d5318eacb62697935a5d65ca0aebae45d95c05627e41f75307907004d6c0100058ab1a1331a4baca9415295c8bb01502b,
0x4b4c7801000580b1419af91eb12d971041ea00162c26ae0b3ee9e0ea8cd569fa13baa88241dc7b483d4eec8f08288deabb620a3f4bc0f5000b156360f585851412e4054b9c7aa5a172c79c9a531766247a80058ab196e2df1b82ec7a830728e4d29807782f54138f5000b1b09a5a5b8b7c6e0f5060e5111a5362ef052ee14000c7993a23c26001632c759099709000580b14ec9da004a348232a06712d7cd7059f74f07d3f568cc58eacb4d7844002c0,
0x3b418ceec8f27b54511b028893bdc8aae08ac60e20930c600162c254598283c2c271af5511a53028b7d2d3ed0ecd302e35300618d1945eba27b09f86300109a08c358630285620f6ba3d5149e3b640ea2340c98a18db7063001096130f5454790f8d2f076886773adb463d4004251ea888f252f076dec7a800b6c62c7a80058ab1a5141186b0c6056111eac699528d504b901502b04eb9d752cfba783aa33d5a7e10403a203bae4c010bb5846256e5de,
0x61e66dd6a613b350d0e02a5e4f040024e4ff751db0004b4cb929b134bac5dbddd40ea939e93ad0009fd2b3d26f6001633fb7ee0a59700058d4ad2d2f35d60a53fa567eef49299ec00018e9fab4662b2d330f5000b00319d9458369642dc56e18c002c058d51820a207ab7c1eb0295cf5458152b56e18c002c058ab1b044b24940097a823066c699525d51aa0a949e15c8bb01502b06a09d272e75d4b3cbdbf1ba646018e0b0c7518ec9da10600800544,
0x549faa8ae7c1400165b1dc2553989b8c4bc8a18c608000bf188a82954bb060a7e7037469fdd420f7e0000540f0766e880058ab197554f054bf172282b6c002b85d359e3d4002c058ab18011e23bf83146c5020977d9561349512c19d705eabe47abc17e2765160dab474ad79aeb054ded76a534c37e001000580ad3082b75a46041ac8a4f6b919a8168a6cd2d1800580b1820a207ab7c1eb0295cf54695ad656efc4002c558d4fd5a3b65c6ba576283,
0x3b4aba9836cc2888d2999331a9683b327c22a09272ec6d80018f38c4b48a16e61400088d29bed32696b08800580b1563426618b0819d364688a18d282a52e31c52e45d888ea70300540d413a4eb7e6357397b86317883918814e445600741ef55adcaa006171b636c000b15631dd91e4f511b1363d34427b0ca60a0a94ae45d80a813a4e5ce5ec8c39108a01ce5bd51832aa98000c16ba576251096605b004f09e0012724fba982c002c558ca09722ec,
0x506b901a8ac6a683d208036ba8311c24347b391cb8ac000db29fab46637de980005808b06d2c85b8addb6000004bd17c2fec0e787065b6ae03d567df8964929b6530c2c764ed303458ad2958020008805dac4c2c002981d93ba8805de0a082b7309df0173344bdb9123048169530000b1a12a2cc254c1415295d893b0aadc4b4c7911a53312ad0ed606060e2a9c4389887c618a323d74c0002c056e2eced615000cab09e0f9a29696fd300014ff042b4,
0x5da84de95d502d20ebfa4e668cceb2c538ff0299a8a546e74d1aa3ab64629cb4468189f05280084b098f89e446a74e43a3c3f262c528a5000b15632eb5e69fc152e35d898541af2158001602c558d836480023b877ab0d64ac088d46c500b6410ed31363ccaa25833ae0bd57cd301ea2b1160dab46bae95af34fe0a971aec4c2a0d79002000b029fab4100e31ca4a210f0461ac318142b1b430f506b901a8036a62b0002c084b0992d193496decf619b,
0xa56b51432cc59eac0ed5f15b1585541342401be9d1735c8bb15502a068b9d75391514111790da17384d7aa970466e5c585852e001a51900c252ce22f2000b01629e23be20d7aaf93dca36284b4c2636852d2b568adcba2d6312450b99cb296294001dec187b8002c058c9952d5c563cad15ba5331274c002c058ab1a12c26158ad15b974c2064d3dacc5a492d35a533dc6e589b7b51a4108a1344bb2d19544b68f2118b9c40520aa03c318bc1d5aaae4,
0x818a494900084b099062388807c4eaa3590e00212c26baa84ee3c83486904ea3fd000b15160a50f0a394bad472c4a0ef561208769ec5cf514bac528006d174d452cc59ebacbf99056076af88dc5504a29d2aa2500022831172c001604b24d66e4e2134250d309400058ab99ec104622ff527368000b015b98150cac1662f3000b186d26563d71511a533b8b50ed0833a6be56a0001b8625555b6ba6a296797fa74aa16a0001b8ab9c58dc000b0162ac6,
0xbb4055660a6102f4911b178cc225a1b334f67b0002c058a770ef561ac888d46c502087698f4b46551aa25ddd65cecd495f74d0add5a2d65a2be48a5182e6358a5993524001602c558ca495bab45f34606b1933964516b3474960a9bdae4336a0d490005254ad4900084b099142397194617aca282321e1aa4146d0c641cc49ac8dd1c1d6766002af56565c001604264b42b197228719461ca2f510f288e5c1110d0d6b2c3181521d20a364776c9d9c46,
0x66ae459982c3d8001628a5a7ea499724a96521eee9e23be7b8f63b651a16c822285c6bb1eb32ac26a0eb2bc14468918bc66beec3dd68a5000b015bab4326be52d51402ab304484e666de53ddf7001461c62f9782f040041b439079c6420447594002c558cba9b402a052b919528290e00162ac65f91414160c5c9774152ea65c00162ac64952c8f65dd5d4da0150295c8ca9411ec000b01629df3dced9469045c6bb1eb32ac26a0cf619b56ead17cd14,
0xbe0f58e2551172cd1c986b0906e6a08000453bc16d41a82001602fc8a0e59411e10377448781c5d8b9d7a9b98889fd3f5440d64d199ad8058945c89c408843c001ec8a0e599760c03774573aea5f1508f600058a92a439ec782eb5552923c4a3ae9a8a59e5fe9d2a83d80010e2205f0f04002c5158a39452ee75a0015a2aa5e8a48002c6a562b132dc5158001db5dd5d2bb1eb1e250612ccd9ec438aaa958ac4a27b0002f45f0bf9b04d124a01c04005,
0xa92bf831800580b14529d93bb5824793d446c4d8f1eca7e43cf11ee51b140825df49521d952f25ea881f8bad228adcdc8a5000b027786625ef54ba1b99009ec23b335e4001602c551d7f8bc2cc59e9ec87a205ea08a7791d0b17c4dc86b668ccc1682c72211022af25f8a097627f4fc7108780090eca945282388bb1272f2000b0162ac621e92a59487514eb5582a8be34eaa0ad80de4d0902e45d85cc150345cebc9c884521e0016060a6555057a841,
0x440f0647af560488e77aae090c619233313e380bc04800018d8f61344782a47a2cc1eb083180058018ced5f127a7b17aaf804608a9cd467165ccdcaae090b21160da5be18c002c558d23d8c2231e2c4d923325049e97233313e380bc2c800010510549be0f596139349e2e4e21ec000b17079d927a7b17aa20a9218dc9904172785645470c6001600231544bdd59ec000b01629e23be7b946c5020977f09a4a654db0ec8635ea08c5512f75643c00063,
0xa8cb9d89c44a8812022391240b488c19f202b3c2c3b8756c092f0480005ed3d04849e944e2048000b19254b290e18ceea2c0f07b0ed2c2c243716e2de4ca18c002c058ab1b07b6c106c699531e5eabe546a82446785722ec05409d3f2e77aa5edf68074f41d9c9dc0aa4640938ab3a6c0963ab73d8001602c50c6c699528d505828f0ae45d89f8bda7a0907b0eca2ca56b115b8630007b1e0a92a567b0002c0a88c097aab74414acf600058a7696122c,
0xc10ab827b0c58408d1a2c83bb23dd5a23627111dc2f230272c705321c0001630eb1354dd73a8208abb1c8a7e2405ed691185e40021322871888eef5bf862b1e622363d8b20004254548e1111a958e002132294426a0f600009e7770a2234a6634c98764b4fb709a4e504bb02780009f82d67ae9a749455418109e00228396bf003487800bbf2cafc39601a18c002c058ab18878635f9141cb2823c21e2e8ae45d8764eec8f5eabe01527e27a88c11cef,
0x7298492f25a47d5180e3a365672d6782608eccdf680058109aa6292568add7a5dec22eb9624a258e7622040790683ddc000581096134b290ebcaa31d9618ad15baf9649778c6bae20f289aa41186b01d0820fb8f20e6abab000c7a8c0d6450b7192000580b1565b1da9984935b1363c8a198a5d4bc96a8c39451aa0a022f510e785763a339754d3f0479205edfea7a6ab42599acf04cc30002f45698217900058076af8d465e8be17f5b60c643d25553,
0x3c47b946c50bbebcaa31d9618ad15baf964888eef317326975cab9d1d6120002c558c381d5afc8a0e59411e15c8bb01527e5cebaaea1076ca19cecd465f0bf887867000b01634260ecee0220671f0e4dc89205a4460b98c1955519f8a23a981f9f22b775c24e512de822b1e1ac4080f20d07867000c79f6b245f2ad165b1d4b4464c0bf1000b015b887596e53092287da0016017b4f4ee189b1e7daadc43acb729849143b8000c917cab4100b2d8eb8c,
0x51aefdde8d621e000849075d43e00042584c84107dc79073547000058ab197e4505058317202a5d441dc0b7e01a294002c558d77cf0ca75a41bc901305c8e44150445ce24c0031363cfb5922f55f2ad0402cb63ae31ca6124bc9691f546944e8e08aad86a72e03bfd6ab4240dae75d4122efa501a38317e3815d841d3f5d40ce000ee1de8df1402400058b374010a5090770ef561ac088d46c503b4c7a9836c5f34fd923ed004001602c558c1229f867,
0x14a001602c558c19ced1e2be3586a34a756c24d7a2f85fcb48b986f240a9d723600540d41a05c5cee44cd8a5c1154d572bc396114eeac8584b793286700019cecd6091f51911af4718c4ea80670010961310f626fb433b245eabe55a080596c75c66124bd51a5132b23120d0ca414188e121a3d3c971cc38f30ce00212c2643a8a6201e34716e90623b230001602c5447530ee292568add7a2f9bbc08cc6bb1326eb956ca28230d6038931c0d507c1ee,
0x84c24c8c54c568adeef18d76264dd72ad95abc8b9adb3c383208a7a94f49c7c4355a54a5aa4078c084107b356190c26aa2a6671a22f99c39400163425626c79f6b245eabe55a2cb63b8492d25e302cad642ad746bc88c37e703454778f33227291e918001095861d4486e04004264828ecc137e000654da1832a2c300042543c868c1995368545790002e672ca5ac8000bd15a080a98e308780058ab1ab0d46126bfa56aad2e6b6d53a82a74b925602a,
0x4c20a976bb8000b15633ad3b2769160835f2ad2958ac3a677d72aeb514985752ed054bac002c558caa9e0d2b15877d72a8e5dca2930aea5da0a9d680058aeb4562e651c9fd770ac000604c99cb296eac002c558cbf95697354ed829d05b59e77b0604bba6b917502a70200160067395586a33c15f0bfaa52adc2c5cf092a7524d82f884b94eb91690350ce000ec9da45820d7cab4a57848e50000ce294ec9da21e728ee1de0911408c2520ce00160425,
0x756945be2d65e55c208c3786b2da038e06a8380002c555a451c6ad64a6944c996d000b0162ac684b099472f3b9e66c7c2e65d4d513f82a0f4b9176b1e8d024d410ca65cfb52924e56d724bd9e10664108a31a59e9765130c45515e97d3080f0c5079398f94c8b716d2ec328002c06e0e0096d320014ee5c98257d3589c93e7c24e4004353d73c29800084b33108435944000ee1deac91a000093504cb9dfa527da00162ac6a562b0efae551d775772ea,
0x7da9a125b7b33775141ae40540d173b536dc01dbf1bf7aa755360262accd8e4cb924c8664c926000b1a1330f624a0ca98265c8bb19b0344fed4eea36e6fc6fdd99d54d8864ab569952fb40042584c8a50ec4081478ed923807511a0620c98a505b736e0006c8c153b766002133b343287641af3000b0162bb8554764ed2b456ebe4118ca3be7b946c500b6380ee0484a4c7a8c4ef1acab4c09935903800009376c92971ae65d2bb1eb2830291ecb6973,
0x8743a1fa2b419412c002c058ab197aaf95e4ad208b0f86a98603bf48960a4823553c2ff55b2db2ac001602c576cb8d732e95d8f5aeea8350412cf719b208559569734d8be55a30f4a2dedd5a5210eef42580058008e8c3bd4a49b0002c058ab19c98075eadf011d184a2985c5a2406664efcab7054fd0ab000580b15634263b87782446851b1402d90491a94989d18728bd57c8875e4ad208c3580f0c579cad5b71edc991424e0c1679813270eaff27b,
0xbd41bd612e4c240d46e2bc37227c002c0b7c4bcba1b9296310002c03b478af8d6127b29cdcacc5a57f837ac25c98481aaae71627c002c058ab19161d93bb5824793d440bd4118672e66e4979e2be329d662d2bfc1bc902e40540d01aae7722cd5c5845860ab990b1813e5e08088a1faccc620c77aa114002c055aada779e14a514033800580b1563067702bac7021c3b276914126126cb92504b3bea3aee99b5d40a9722ed50455811a6c55ae2c19b1a,
0x68008002c056f4ac566123be328650003125d0dc94b1c000162dd1bd4a39664a7c2078577104514f6065000580b1556ab6726786f8c5020845167893a562b3091dfbd424c002c0c20add691892e8328ec9ddac02e49e8411269296e5f07ac7113f893000b0162ac618f7a8efad64f694ce9a4b63cd1c1501b5c8f540b0076683280036cbbcc78638001594af090ac000b001189f56c19ef89dc91e20c338005805cc621da3c57c44fd6194e775662d2,
0x426d54339ca14a18c0042584d20d192136aa20cec9ddac04f60a20b2781f40042670337641a136aa20ceed601596dae7863000b15634253b478af8d618284ee0a845454c310d50f44cbd17c2fe7180c1105d1096e05474ddb6ce59118f591ea5d6a1280960016154a5be2e5c887d24123d692534b529e6ee07b6ce5b0306349d84d762820960020b1eb08a001630020974fc228675eabe4499731c0328ed1e2be35845dca7726b31690b9bd41bd6fae4,
0xac0122344501589495bb1e71b462568d6326605582c8598b4ad99340ce002128635eabe10d21c618765152283b7460229dc3bc94a280630004ee0a84508a00212a1e5e4c317a24356818e0a13b82a82c22d0f44c291c62223528fb00cdd70218c001dc3bd582280804a4e303180009619c31a2c4407642580084abd57c08343558247b0c8288aa0ac160ce00162c2584c8797930c5fc8fc319ee0b72a83ecad09177c3180084d7443187d9bb330b9bb3,
0xbe212c25800436aa66e863000bd159cdd096c38cd4a649d7957344dbba4fd05a345849ad3798d0960016284b94d21d46a8289abb09fc644fc7c0e024d592bed5904b000b156528d89ac449fcaa0b8168e384b001094c219600509e584359210460904ba7e18ced1e2ac305022a2a618869132f4718888c5d4d0cf5397e4505051357613f4fa7c18dab2004001c0dddb6c19c000630cebd15a3b8a57848318005810957921a5eac3011a2a3b6114ee1de,
0x8a718258673be7baf289355aacc3ec2b58650a4620b3db23c2d5c4b5e295222b415819c0042530a6d6e0226718294004dd61d1e259b17126000339d914b375874789669398bae6bcb7762690f28824c3380055aaccf0c2bbca51d0587d58624d222b421eee05280058b094cb98536aa39132fd71894c49800bc29396daecb892443e8000ceaccf0c2b280758a393c3ba19c004dd61d1e259a4e62f23d735e5bbb1348793f5fa61505a6b0ce000ed1e2,
0xbe212e9198c4fca097604b001094cd067af57d89a23238c55a0a045444c79c64d144e89a47952100359145f15be49291b4abd019c0019736a548a900058c770ef561ac11a1139da718e2929dedc040c15a33532ec0c179242a4b8e159b54fe48ce095600137556ab3324786f8928bc2772b01262680026f46cb1e4a0002c64c89658f5edb813dc2aae724c000339dc3bc2966eaad1d163d61adb8de19c001805a71bc7400044689dc60a5000b160a13b,
0x4c8442f7ae7ac11a27ba2c158ad30806700019c25cdd55aaccf0df12512b6f79dcac049a3798cbec12c00425464548c2953096ad18ebb8096000ed56182812c2580056843ddc156000910d50a53b923edf953000b15631523b877ab0d6014a89d469da3195e9c638aa4655af6830856664cab35246548002c58281142595214b23cd49972a6758a39e03de511599ee51b29a9a9520002015a38cc046a4004253195ea8cb8c44e89a479952a4200a9000,
0x764eed6027b0509da0b27871c004250ce8c8a94142a6764ee93c27a82ca9000580b151608333254ce02b7c2031d665ea3dca342db6009c71af79c190c294a9800a6ac2ce3000bdf38ae23173820005652b5cb8092f3133800015a080158b95c50a433200162989177855d60aca5677ce9dd1bd4a397819059ebc468a8a01ea0a435c46d054c002c058a770ef5608d029513a8d45820e91b8c158f215a2b70fc624a900058ab1a6eaad566784944ad,
0xafccd4179245daf20155e05d42d4004258284ec2287d3b478af88bb567374a18b53263698f222a334e0c198b14ae2851b17bcb134a21f05642898dc0351175c3e8003ac2d69d2cf50d7796261416a001689814a69698f1d6001514c48b5a74b3ef55de588b718f25a286000a9083332668a1de53ac71a6eaad0fa1f4002c03c383226ab3ba251188a0b49c50d731eb380adee78c7286000c48bbc2aeb177a8a3d6002f29c6bde93a432ec127246e21d6,
0x177854ed3ac1594ad729df3a6641452615d4bb4150670007030a8673b4788a1867000b1441e1018eb32f51df3dc19c3ede551a770cd0b50ce000e307d3192185adef3b81f4000a53b97bca999a12693af82ad5d2338c03ab0fa0026e86755aacccd1282681f4ee4a1bdeb6c338008de3a16dd8f0fa0016042586b0460921e09671d1607d3b877ab0c683b42b0a90833338415b99a3122d66e93455aacc74128b1f1bd6d84b000b15630a544ee31c507e,
0x318fdaf081b7f47ac0007d9baab5599283d77bc931dc0fa000c047bb1e7ac005ef8de770a980058b096132273b97943eacaa6ac2d56bb716a511155759ab454a920f44b3d5afc395d48f1213978553913acfd6bad6a5f1066de6682d87d001098d998247654800425b831011c22636a5100036170b756c11430010961321e8117050e8b5000b16f7c868e49298baadb886002d8c254e669275f05d2f4803b91232ddd2d2562f81f4002c558c8b033989,
0xfe00212c263d66ad2e8b5788511154d5baa54907a25480d7cf8a04a674c53a191000b143e9da3c57c6b0aae0b8a3882ab338180a552fd9ba8d189b1e71897913b31657795889ab0fa001602c558cadc439353818096931363ce322207d3c277b062b30fea38829159babf52f32b356b2987311bc52a80d98c1822d5b3944a2a3bc4aca37f26455107d000b1a12c263d69751f0b52888aa6ad151de54912a403e30e5021d54788ed189ab73c3a4d5800,
0x1ca00162de5bdf21ae21800b6eaccd13149d7c1c8ae900e39400426448c4d8f38c9a289cee5e50897be4347247c2d58b94455b356ea9cb2a496907b740880016042584cb2a9ab0b55b7c411bb747c2d4a222a9ab754a938541e8952d4f56bf0e4e5ae7478908223979c8e46831196d2110002c53c277b062b351c4166eafdbbcc4d8f38c4bd3452d07f5b86456530e623789414aa036632545d45c817060ae747c3943b1da73c72df204405ee459a919,
0x17c00162ac60887007294455aacef8ab05a44845f1dc8d029513870718b9129dde054a39752d69c6035bf844000b02f2b0b046645c644444ee45dbdafb88601d58be29674ca18be000b16e0253bbd6bd475c45ac03cc8800594512f2944000b1472944bcac72530a51277c42d9c1560d816604e1ca00162ac63b91a052a27638e32f05de5d4a0c152e428800162ac655aacef8ab05a4484729dc8d029513870318e3172253bbc0a9472ea5ac41806b7f,
0xac37956531c94c1f400093458664ed561177794c9aca6392d3098da1260016287f14a772f2893594ca98b9040b721e5325d9557c589ab4bb8fdc498003197d83f80055aacef8999568200d4a2c7146358e8a40faa28efa7f5d8a0c3fa442aa2f89418c2a61f4002c53547208205b7ef2a83f80058ab19732ea4fe0a8efc6851cfd2258674886a8e41040fa0005f128bde19c0006730a65c3e9740fe1126eaad5677c4940bebde498ee044000b6cc058f,
0x1ff28c0280084b09ae0a13880d7d11210306554002c084b7568ab5f6b80e508033a385c98d4a31fe13c001aa5846ac02cb209e014002c53357c0aa808390171b02a800ad00028005cd53d2719a356001455e8a9e668d500063aee0c88004588a12207f718e285a8a558e28e20317287310931da568292e6404bae5100042646c7b0a180084c8c1189d524c000d49da1268a11238c1ca000e02ae3acaa29d2cf50d779626141260003ecdd1266a4ed5f1,
0x4ba304aaa825c8bb01502749cb9dea814723818172d209e0016299a7e77c127124010ba5f3814722cd417011698d002e2a86c05540042584c3e145076584305f9955b8284e2035a444840c18c100109a6add56b483cc119447488471a042aa001414b25d9845270c10006343f8b514b0820f19155c64c2780563ce306b005000b2a5304f000b0162ac684a01587311504036552e459e304153675d4a29615cb06a00caadd5a2a13daf83971e840b9187,
0x58afd82204f0fe7208284f00109613041bb0f59aadd54275ea78a229888c22c9c532a320649fc09e00162b1a7e609c22000580b15630440fa784ef60c848ace6e8e5288664ed41b00a2eee89936222e46d31e09e6318e3f68e693af08175c6b99761925041ac5aa277143ae5b4238430799cd70182c69f982700a002ec46e6aad6eead8218200162ac6840f9a0f027634e3c78dd896cce5aad70bab7185a80058ab185a8a509e928d5c20bad07aec31a,
0x56e28c002c563428413bce5c8a0c518004402ec208ac7aaad0ba3bec209ed662d266b22a183337840943e8009baab5599e10ce19c002c558c89dc638a9e80c027aad566648f0df18d36bc755e5722c2efa8600d628c3e9105ceba868ddd5d8c3527a513365f0909195a41ac00220176104563d55685d3080fd59828c002c5390a38909055a4f568a31a79c2843e80058b7465505c0b67203580058ac72f2a7e3c2b99760a350413ee8caa39017027800,
0x8d36bc7530b72208efa8600072a82d8084402b15a6105a4cd64502f784bb417002000b156342584c7209084c184b49721190545d0c0ae756894456385baa84ebd12644531004000580b143e8030b6441b02e754e345722ec0100cde15b704eb49ead140060016031a1436dde72d24fe464be1a14a2add8900800072090ad26d646451bd501145008b34634284163ce666a0d722ec0069fcbe251624e1957003000b01628a3066f08508275c8a0de7b18,
0x8f71ca75821060ea060800b815fad7c7b16a00163567324b75320a5000b003eded380c795bab01b4604518003b277456292c201f40022c440764358005804bc8e981096001602f55f020c97863ac123cc422b105376361e155ae4ed7c7b31e4ad271815d24762e2d201000001af510758247877104784028000a7744ef60c006001602c558c00831af45f0bf825c0784f0c4029d93bb5824793d0ce2951398c0d6e31c51e23dd3d0185e563948e432ad,
0x380f55552bc20a27cdf09f000c06365f2192001604dd8788ad0f9dc91ebd57c0830c77c6aa12e60230800008be22d66ea1f868be031808000b015b1880c6acd7a0b5000b000421f9bb1b0358a3598b485a9d93bb582479671582955ba9206b228ba2e466a05a29ae96689393d98f5c42e05d393010001601c0106add7c9d618ead1431df3dc9ec5a9dc14b68e450da66ac7abf0b5000b185ab1363c36ad18a5182942d7a64668e4d6e84716a001632db,
0x91ebd44189f0000206109f00a39515a1f3b923d7a883010002360e53b894a37d661ca000729e124c51247a52acc3940022c10628d7aacc0817c23697b28800162c6fbc294247ae745820c880a35ea5f9660408da498002c056cb6e37c8f45820ce02f956eaf55a2b3372394002c058ab18ed1e2be35862aab61929284fadb8de9912848f5ce8b03c02a380f55722bc0e44158988e6a126d6949c94ebd03189f000b0162a2b43f7ca47af55f08b03c023,
0x598510002c01462b16652956ea4ab3974372b415406350b4e96a955000b01161c0146add665293ac31eb3a865a07b942944000b14ee1deac12d546a2c5a628d42acc24c001600e53b9582341694a51bd16083380c797cab76d836ad19cbace394002c0494394ecc8f4a51aa379265eabe27792f0c6ab4c00e0a8ceb4728000d610051df07acf55662d2a525eeb38fcab6784930005808b0419c0146be55bacc5a4ad063c61bd4940f71441ca00115a1f,
0x16b3750fc345f018c5a8005802e66ea2b43e77247af55f027d161c00c676af8aaa25c5cc8e0e0a523705c80058031ced1e2be35862aab61ca2097aaf90061ad59c9c6aa5cd662d2a529ea305a766ac6a1833304af61eadd30beb7dc88b917200247d8345870253abc5994a46e1d6372a19552c4bbd850728005800147292613e51247d8345820ce05a8146be55bacc56831d42deac1831c002c0288764ee93d2aa881e0af55f0208978633c25d21791d,
0x56d270b9acc5a54a53d2a78c169d9ab1a860ccc12bd87ab74d2505f978e469d12656f4af0905f000624c99ca16e498002c551b0bcbbacfb1e394c4aeb39551872800580b155b8aca5677f091155d66f87280058a18e75ab33c2a36c78e818e001628b53c2a34638b9000b02b0d608d076916083158be55bab431228c002c50102e45a9e1be2a34639dcac08ad16083146be56628585e5f8319345fc020005b813e5f8c7cddb1f6bc31b93310ab463800,
0x25c18c7297324c4702f800580ad86e2cc5a54a63033586049872af45f0bf9598bba945ceff2864f4d00a20003123289300093929d7a0631b8001662d2a537aa30461584b7f092511b8774650004581ae47af51042e40000513f3745c85f4581acecaf57836f82f80018e20c2faf55f360c651991ca17c002c058a624652b72ee2b2959dfc24a38bc1be29c328002eb39551872800580764ee8ac56ea48c48c7000b00419695eabe5aa84018e394f0e0c,
0x696775f4080024e29c88300be000040a30be3091606b1727657adf17836f8040005803084f8c7107376362f919262443ab71594ad729d315cbc1c5a5055ab6c610001ca66464800580b15631da3c57c45a8c256c37064acc5a4498a20e55e8be159a1f2ce2ecb9d275b7174c9ae24c89419aa8e702b9c1a09a6a030800189bd4ab961612288001c99265ea87c5c2db24c001600231054f2453350444a9df926000b002f9da3c57c45c9449ba87d7aaf8,
0x8da4129845759901e13c31a5f3110ed7f85567184b705186680027f0d0ba4b38007c09fca22e90d0510002c058c2b8559932aa001602b424ec74c9887716510efbe8bba9297318f49c5380027f5ccf587aa4a6246b133144000b6cc426c4a09297cae9568c75f427f19200162ac65e8bf887b8a5684945d0305b77845c250722b9d7482a2209fd7234b7d00486100058ab190e2925e8be17f31d24a87c200ba9bb1b05f5e117094173ae90544413fae4,
0x49cb9ae1d16358704002c002a05174b3449c318bd9ab000b0162ac656ead0c99673bf7747c2e65d4d512702a31e5ed76a524d94c22baad9454bdc980e3424100a8c6028cd0d5000200439679a1000b15ec46d208b30a71836fa2308200084a8521559c6b0c253a94e000b010f8530811b061063192ab5c98b88f65397c8239df6063838b58e50d8d155334cadd8ab7184001602c558d098a22b732659cefddd1f0b99753d86a8938154a231e5ed76a52,
0x3be865182464fe675e64d95c69ca8db9ba252d9b9284944e00ea80058a3b44f2ed3a6001602c63822b8c9dc34caba98909a394001629aa3befdd3f8275d8fd1419c1000b15635dd51cba9fa02a35400162ac6064c68a23018d90ed56a2b5680c093b93716ea2d7955136b3cd51dfbbaa39753f4054510002c558c9fd71ae65d83b54198f2f6fd07e02ab786a8001c555ae4ed7c723566a8e0944288000c426c38a001569a1716510aa944000600bddf0,
0x8f6c6915c727514c22bc0784f0c62f4c48728c1231f056ead0c9a1b446a9d1fa7f49c77cc78f8bf6d5061000580b8d732e90623d59a9df560945bc23f000b14bd97749c4526cae359f46dcdd1296ca11aa37d94488c0010e342b3cbd97749d36571d1b73744a5b2846a8e025121b001094e51a12f65dd274d95cd472e1a3ca2c6b0f8000581096133018d90ed56a2b568e4dc5daf066c68e510e342b3cbd9773a6ea29845714901e13c318bc6aa62439,
0x56c4ba6eaf543e308002c058ab18f085f3b28a0614dd8788ad0faf55f0eb811d180c6ef4e9a641323c21dae75d4c695a5c3b996f0ef81704eb91768d150624987bee4ac17c00327640088a243b5684959a9d52f65dce9d2694ae498d2ed148248e0aea03674c001a13aac68e09ca148e48ea8005800ceed38b0af7b1679d5000b0239c722f6c6aae83371615c23acf667214a2000581096130c25eabe1d7023a3018d63943288754e2aad726e2ed7833,
0xac35823422b0ee8a26ec6c148ab6b38db726e51290c98f663c972b72aec74d61670be000c9bb12ce4b8002c00aa2e173af575c0cd3fb1a5d872941c7d56edf0c9a51192001602c558cb6d3246fa16b745a98858e18d7a2f821ee295a27f148b8d734b6ae1731fbb124d032419d796ab5d2eadc632a60cec1db2070acf69421480018d1c11920002fc5516a308648635e8be159a1f9ba17c003011928a247a2b8de94ab30c90009b064af543e324002c0,
0x2ce000ee560a16890e98002ce8905231363c65ce99dc457598b3800182b058522b43ebd677822a50ab42b84747d0f1679c1bd477d3fa835d874c002c05fa9792d33256f84169335914f1417aed94a5dcd0c82112ccce08008e50f156b8d9de36d7aaf943e304608003b2776b048f4388accbcdd8d95992918f49cb8d74aec8b8a0d692fdc2098700967000be17f0ba2ae00114224626c7a8c3945eabe46da1f3b9376360c11480016018531a17cee1de,
0x448c4d8f50b3aa18d7a2f89a26a50f8b832f37636391242acd285e15a4785739192205d1a5929352001602c558c5ccc43014ba942f0cb45ceba4152ed3aa8a1d4518728bd57c8871700bc1839166a465f89814fe1e8ef9d5000b01629971c021d5b92926b1129a33515d29cf091069687d7a8336566a93f9df3aa001602c6184784ab8632ce74ed7b9355a2ea6ec3c5ea8ac4c8f004723d73b1a4483368c444450e44cb921142b4b0832b7c09fd41aec,
0x5ba4401534b5da0c4d48005805ccc43011c09425a08756e4d573c445a406e539e1b5ee448c97c4b41e98907a000b0162ac65b6648c021f47cbd57c023a3018d143013729755b9358794d16903315d29d959aa3c277d41ae45d80a815a4e5ceb3ea8900624600002c02ce6a56d99245687d1f1dc91ebd57c22404746031b13450c06391973734d15b8ae066cacd51df4fea0d7616700074cd49d93bb23d15cdd8d894174a7f49eb2d7ea92352001602c5,
0x3881e8002c058c74ed7b9355a2ea6ec3c5ea8ac4c8f004723d73b1a448336945188888f846a2872228490ad2c20465f019f0c0685ea860000b156307a457376362db3a742e37a50bc28905a9885ce764ee9e10c60a8882f85c85f85a04c6c0130002c558c77247a24626c78c01a9310c043d24a4ba941142e77514601501b5eabe5722ed1701001802f722f559a9057e277d4187a000b0162ac60c6bd17c4d143e2e26ec6c722acd285e14c8484f0ae7,
0x43f3743000058ab18b9b0149417e6eadb1b91bd322505a523d6eae79148919ab1e9a206d0e3d532e4142f8005808ad0fc8f5ea8901191caa91116953466b2282f8000be59ccd84c18455cf08630c01e8ee560456892b304c0001e8eec8f4573763647bacc948c7a4e5d832deb040356bd43d000580b1563224148c4d8f0c1582c2915a1f5eb3be9402255a15c23a3e878b3ce0dea3bea0d7202a1cd2957517734222642b330660d5696107e4c484925a,
0x4320c697c423f91620487a6960599a485598ac168a4f4e2984efae26a0a383d00084a87e1ca468cec103d0005802d4610602e6c042fa2b43ebd41191caa94d16948a66a4a8113bf0be001602c558d3756d8dc54e991282cc5a44996eae706b229723350de058953345f32155a60c3b4aa95e2ae6c064c2e09a6a017c002c6098768f15f1ac31545a8c20c05cd8085f30a8717a2f85fc87e6eadb1b949e37a648bb23d9aa28060ea0260000c6bd17c2b3,
0x58ab18d0aa71488fd3f9dfb9e3e1753d86a80a8070fc944bb56609256023467811680044002c525c6acefbd5b9e3e013aea6a8bb4074a211a2485200058ab1a134ddb02ab63831a726e35c5bb1b5f1ecaa92e35677ee78f85ccba9aa24e05403a5117b31ebb4d0a521254c046c0733483d14a2130428400425454888c18920014c22b904a5e234002c058ab1a1318838a5cc6b31e4a54e21c3bf4c8942f0c3fa694c22bae75d309e1882a221311722ed,
0x49cb9974d708a6b3d695fd0fa234002c03b9581159c0acd1ed5bd7e4a41f95a3c70f40016018531a6442f9dc3bd586b04684561dced4dd8d8ad15baf40c61e96dc7b55a4b82f8008df42cc40a555a325c987a000b016305f3c37c463a92568add7a2f932618c11c3b0f428515a1f75c23452264b5f0f1c9aad0be0024318f716939732e9ae1774efad64a2290002c64942353214411a0021e43fa68ab5c9b8db5e044bd97749cb9974ddd2da77c46800,
0x148a18efa7b182942299dc66a8ae37c8a14a24c002c058ab1973b34054059720c1001779622dc63c968520003b478af88b5184370b9ad224cab8702aa12624c002c00f4620b9adb45687cee48f5ea700119c577e2855b9dabe2ab88e2d224c1e8003ab1c035850800580b14611e1be21e846c8f380adceb2b0598b4850a530fd779432d621c4502b9771491b47e0407b0bd6b853c0f4001e3bca5695f852000626c78608a10008ae6ed668f759d2918f,
0x5cc0593fb408d09e83d0005807015bab03ac17c002c058ab182605f0f424c611573c37c56086345687d851dc91ebd4e002356ead0eb0a432f841472cc5a477c3827b5c80d01ab35a690c04f3332ee22426000602b0c31a1f5f024c0007a0c61817a2f85fc55ef8a1f5b62e049dc02acc7a859973b86a43d0003b2776b007d27a2b1282d2568ab8609745c49ec4980058c1e93243c12758247c6f16a620f0aadb5ee4c3d00058070049ab73acac1662d2,
0xbd245677cbc5ea87c648003ac290702a850caaa9d2cf14a000c298d322224ed5f15541817c17343e2d25e53a112001602b456ebd17c9930c65cc449de8d10bd662b05a294527ae91120013d089238b316952985f18230e0c66b0c19989e50c2296f089000b45a025113c001602c558c78617a8d598e0d584615a2945a00165c80a81aaeab96224002c058a308ab9e1be218e17a8d598b3cbb8570be614c6991524ad15bab0762be5c18237160d6b82e4,
0x32f7a48a90563d3bd67bd55eb0bc0da1f170d187e000580adc2f9d6148b314342f3dc398001e1be30bd6607d0be33c003b8a5784864800192614449570f4aa8ec87a00033ced1e2be3584610c92e677647a2b9bb2f1538dca74b31692aabd518230afd5be94464800580adc678c20f47843ec2f59833c000c93105cc701d952433c000630c0be0f0a1f25137465800580620b98c956e17ceb0a45990bd431dec18324002c53b478ab08a555cbf955197,
0x3044b8004254548884918ba9a4980045a13c278002c002a04deb1210002088e1dc598b4a94a4a4f515617c608c2f5b063358601899989e6722284500058c768f15f1ac2aaa2aa4a5f0bf9eb21f168aba6ed3a326af06e58f5a54a630d5a69e9404d4ac208000ecd6091e31d5522bbe255e6e8b58aa5cc6e24a8d4b31695297ad56c6380019e2d4611731f958247c554948ae353d69ba371662d2a5356c7e00058a398ed1e2ac22962aa4a55cbf9c9aaa,
0x192044318605e8be17f1573c37c50fa8d569374c2d8fb065f874134022001602c558c1e87e18531a31c450c22ae786f8aaa51b0bd5bab42eeb31679935f2ac02b8235a2e4dc6b8b7629593289b0660aeb831a5ccba9278553bf1a14aa8eb70d40c7a2b43f84525011022001602c558d098c4173208add5a1935f2228f0a8d85eb31582d14b49958f2523b92852527a13c05490bd649e77d9b8f8abad509353080f09d0792eb094b84500084d7ed22a3a,
0x7eec4838a5172864c43931000b0162ac656ead1581935f208e8c2520e2e0dec289ae0e2dc900f1d643d74aec4a2349bc93100093c3127f6f2c19ce870262b91a482e170e44878001b757d56b8dae01c5ec0fc000b005a9883c37c617acf0aee4c639dcac35806db8d4486344531d762adc74000b716bcc78c70007723455f4ff5c17308a000b1431860196bd17c2fe2ae786f8a1f51b376c7d90b062f8bf0e85cd7849a5608d0614c690f4fe1e8002c5,
0x58a38114518728bd40e0402ce92d2d3d575609e4eae40e05b4002c5624b2d47167001841142b4a30be4ab000580b14ee1deac35823422b0eea36179da9ba5dd662cf1b8a9c7e13144874d8f14456f84050ab4a30be49880058a4d0cd944756969892cb51c510002c058a4d4361155aeffa355706705100013449e9fd65934000b01732e95d8a249a1971c01c094b4b26800160228a30e517c88724aeada48682680016018531a8a098b1d4feb9974ddd,
0x5245595a181448be4118f9a5c18971ae95d80c5288d2716de4078f9000b15635af93ae4e3046101ee4466a51300de4878701f2b907c8002696be4ec608c2e446698049e9fd65934000bb1eb0123000016052e2684a431224756b9ae1934000b0162c2531a66d1231363c558b693510e4556bc9d71ae512ea28300c496580d0eea521041e836d88cd435a613c11c20b2da00212c2680f09e18a144265490ca25811312d223836a6680025a4d6710c0000,
0xb16d7b9301e3f18337c4fea0d760fc00109527ae94a2335eb24b30aec114294a316fd6394384f17a1ca4647860cc5d4d1f8000c6a3e4496fd8f5188888a0cd3624b45f0e2119b5ee447c800581376c7aa714c7664793d4381dccbe101f859c701350d9275a5c5a252944e20a60003e5569a17263f2d7c20a5d07a0d8a631a66d1231e2ac59d2d17c38852c530005804a4312e35ccbb0188a6716e8e3ca835f265c928a6000b016296d268add58610,
0x51c4147032b55b12dd1d7021e001602c545687d7a8231f2ba8852241f946085a287b065c828fc001094c2bae450a568c5bf58e50e13c5e8729191e1833175348500058a8f91231ea313bd2d2280ae72ccb9151f8002b85dd214e2dd7057448381920f9000b0162ac614c8ad0fc8f840bd57c41e04706c7c8fc21e93d71ae65d2bb130d704a2e2c2bbab56e1b19982d634e85419977e88a015027a317e5120a6000b158327f5ccbb2b8283716df00790f,
0x10d4ec1db8241142280058b0961340784f0c50820f98967d0ed7f3050aace113b3d688a4949000b156342584cba815099216b91ec0120e2fa2982b480f09e18b6a98884107d9f2da84d0ed566b09d1e5a75b386543880058b5fcc11948556708f10222681cb680058abd57c84056849493be863ad2e9728eb5efa5c88122680016031e7289684399323200160224626c78ab25e4b443d14518728be443925302d2e971198c16bdc890f000b14cb915,
0x72204809000580b1612c260461c56bb4b4a492ac4929bf8c68c9a5d1f115daa2101f214c2021d292f56bfd1230f0aace1036e01c4002c058ab187caea054bb418d2f71603cb694e1f200162c260a61010ebd5afe09e1559c5da44e97b7029200162c608c25f2975afb08335c9b910ae03c38ddd1f241ea59496a81c4002c058b09494dfc91464dc58f80ae03daa14942167cb6a14855671ac1134eb68acf3cb52c5f000582afe656cb5564e89d5e596d,
0x4bc96956d70494f81c9cef78ab5ed2daf5f284e9715205f0c107ae35dacce3f376002d648788f3fe83948b30744af80900058c0e87488f33075ce4d6f498af9ff88f0010991b23b3c662847a6dade43c002c55eabe10e197bd2456778e00ae3f0002c584c8c47caf8438864cb9d13664565c95c1c03e4004261688769d21c4326cc7c80058b0987e4ddb1e43cc2a28232b1ca184580f09e18cc44321c57aaf92681015a125642fa1a5d2e51d182d7be9,
0x9ba428c2997bd223c8ab1e024380ba25a55a52dc99c4b5e048002c51f2048c699b4484554710563cfc5eaa5a4946056b94b8c0711c8daf21400087a284394611207145687c8507100137438871000b14cbde922b3bc7005721e00213228439461122c728663422c0784f0c6622190e21c4002f8a742d07e0005eabe429ab42cec3c7c80058a65d7ea8e11e00162c260245007cc901f887c298b40813769d21c30a65f085e922aa3882b1363c381ec3d5,
0x2520010e2f45f0bf87e21f59f3765e42f1b8929695297ad182ad46bab6e2a47a2821e0016042584c2981188223923d662d2a530be30071a798319aa28860e5199a2458e50cc6dfc08a4a57a40784f0c4c9cc41f0865aa21025d37693c5f3389c81b52121400162af55f287e6e8dca4eb316952985f18306335860cceabb1a0e2ad09298d336a3965b2b4bc298002c032e3809a871000b14f0df151b0bedc177598b3d3d0a63ba77c7e0715ea87c29840,
0xb0162acd4d69750006c670cec158335c8e85418120010961322e45e7400880084c8c4b41d001000162c178320080404c0221e87413102430a2a9734f4428ed1e221e614cb88f1c0a388291559f0bc70af543f3765e0dc494b4a94bd67ab186ad250ab72b24781bbd2c780100084c2088e48f5a54a6f4c60a78c4e8c33555c97a1832b6670b854a4a97887d1a2f8b7f09e2f1292a48a522a04370744709622ea3840042584c865129f1b488a91c1b5,
0x43a87abf92e000b0162ac60463a0f325363d1112d2df6a2a3a85a0a67a7a44c91c000b01632654bcc4d8d0920660c9a88f03d33ce0b43d1d000047ace11e001630935b71bd321e91c2001628aca578497428e0f4001600c93b4adc26000581098a921d5ea08c088123b289189b1e9df1115697399549c04093886974f48080010961323146674009000580b151231363d3bd56d9f1c0020ed3620e2add2f01251b0bd6bacf4d6975001e90ef42ca2008,
0xb154705c5c2d625c2766ac5dd53901000b14cb97837caa2b6356b50a78f113134c979299ea4963f570dea4f6b3d9d1141fa00162a7651ad605e80e68ab9d9e0fd202051ea8fd0009492e9e9262001604263105ce650e01c2a9d574ef716d5849033072a898d3165211d147ab89733e01c22962a0e4002c558c2b172e120f4ba17728a4c2ba97682a0f4000c29970f4471572bc9dee2dab0e84a62481c9ea3d08189e0e80007688e2ba23800212c26,
0x4a2ba4808005d8d3927940000b15471df0e093d7613c000b147061037c7687411c548d595600f6b09ddd281f2020b9722ed2794bca02909cabeed5901000748de164280000f43167caa049e00058c995309902560016331a73a0c878adf20200098a526356247e800554af07ed9f0720e4002c0184ab551b939dee2c19b1a2696a0cf931550699ab25e4a6a78f50fd56f8416948a06acd5724530e0304cba7b256b707e8001fa404f10fd000a9eb6134,
0x4ca6348e02a5db0f90024f4a2ba4a58005ceba928ddd3be470002ba3b294c4199331a9c53797b202001601882e732acf8e154ed48742ba3b27682fab728020cc9b1e31aeb87eacd52a77d27a515d23a0002c5202c7a77c44280769500e01d05248e14b4eea39ac20a01f0bd678e8000b7dcc25a296000df2766b0300ca9bd2bc524002c056f841582a03027652d140000b01628921fb2f166a8d5ae405501d93b439529ab731aeb8c993c280059a6a4f,
0x2963f49a30c1c252c005a854ea7693b525b3840740000f40e4c21966183a1551409de52ed414e53b49c1c80055aab8b98e02800008097399567d53d276a4538a5b1363d1112e9403d276a37aba1d0d452f25a3cc3a00045059a538001311fa9498d57c296001502ba1c0614af1a53a5138a51761d00001c9019943a293839000b0156cef7164d019da86344c4a71013b4a815d1a6202001602b720252c808004bc94cf314e000b15635be76264d500e5,
0x584b38a928ebd43d54f2d859eba9ab035228b9176b3a02d1993d9e94010584d09c87ad0a0584307a0f0211a007a001602c556f841622cc5a57aa452d666a45229a021829ecaf000580aa95e0e82965ccbb99f55aa8d544ef716d5819a9e6344c4d315256f841622cc5a57aa451df66a9ee298c12960016288f584b39430f559e45015b3a688bb53d8ed400774470787b0548002c554ea75a9610584b39471be2a4620a014b9de52c002adad854800140,
0x7a001602c5540870729da3b24055ba283105ce6539454f49d12092286d48c9bae23823e3614e59b2f146ad7138e4ed600e6b03a0002c501e5b6155ab138001360fd11e0001ea1c1ea0f400011024769b11d91060f4002c058a0e69594b1ea0f4c417399567c702a7a4eadc47ac259c769472ba548b60743562930b16d9e98de0e4002c055aa8dc9cef7164d04e0920665ded431a2620f41e800540395b10f5000afd5d363138001602c558c67cd315e,
0x80f09e18c1182484107df38133754fdaa25cbd57c0230720f40421c424768ec8e5450d89ca22412450ea618d022ab5c9b8b2680ccbbda86344c4093589ae7a53408f4ca2b8c9802000b15631aa40093d732ecb86a0dfa02a04efec4780058a0385e91c31e6b28b012000b14c417399423d53d278d853966cbc6a4a356b89c726e2ed65706b0ba807011000044091da3b36f91660232f3bd5698801065a9f808000b001e8e8022048ed10156e620b98e0,
0x25818c091882e61401ca24a98948c6c504fe1dd733f7bba048002c584ac4e8c228b7c65c388e04bc8f5691f736a74253c2a4b85897b9ba51881e2393e2a26ec1c800580b1612ab655ae2c19b1a02204a8c4444516f8cba5e47a92cfbba136a971bda837e4b90188350563919aacf3745da7742a508dbd038590240011254c262634e55a829c6840900030868cae0110010961340f82149203c1142083e73008000b016342584d8140140f82149249dad,
0xf62b70f5000aed559ad1d000162ac6080942f0ae70544417217e934a9db00bd00085d0fcf113800047cdd42e87cc208f000b0162ac655a620b9a1754ed829d00b16c6581e84007cf54299e1c18b56af0dc5a54a6450355b6cd57246f4a13441848f5cec79c5029629746ac85c32e66d141541926a1570a511e000ef0e1b1e0f40042584c0e50ccc75f11890f039001096134e63048690eaf80720016042584d01d0820f9cc608d118643abd57c023,
0x7aa02dac4e91d14a63053c66aaae1831f1473b01289c000c056dd5e2552299a8e80009ea94b33146001602c50a0f61ea81518d6c19a2db51b0bedc556598b3c89585ae0c5011b8b5562fdf0b581989d18f89c0010990ccc75e8be17f18a11e2726eaad566786f892817c28ca9c6f0a67705e88f000b16134f10a62f4ee468ac0966858e8a055c87a80b02ed82588094e8b32f68ac20228cc29a848228c004b77ae95080800c20ad07e8003322b3080ac,
0x692d88771592b056c5520e238001602c507c27080ca73c2140802cf2184d09f3140ee47015d705daba81890b5b76e146d2e202001c5aab7c21188e3018e14d08e00058a9e946c5a2395588e000580b156303312c0a5c5add5ce9e94691caac4f8002c0046c529144b26800162c2655603df0b5808c9d199b1f9003418a2e44520e98a91c000b31691003c23a13d5298c15799ac301460998a08200b23c850891923988080058a270f08dca4f155662d2,
0x51a0512717b2169417391c000ba5eb0144a11ec0a000580b1811934628c66b6acf06545217c6c8f6948ee03e4a0f557382920200162c262e6404ee1de8d1586b00e10a10bd46acc59f55a53912268471ec570512e2d5580f6b12e93a31f9d84f914883a42c89b14bfbda949843751123f409012000b0163425628c641902d4a4b5dbaa1034567d111e4b324b6ce59d27c001602c60eec518c83306425814c4bbda949c5b385cea26fcad75570c128bf8,
0x580b1aef85095a4f96dc7b202a9d5b0327170fd8a3c30451101838e4a523c41d3f272b9d7545c5a57b4aadf90d170c5b9df74373c5b80058ab1a1282a050bb5aa210344249861e42734be3e4ae2944e4002c53b8778240508a0a3656c7b2029498cc442960016001256cab4f0850202e2c19b14634524ee0777b15c167c2f8d84c637d660240016003e238f61ead7002ab3e17c6c0289389f5b08f66aca480058a5dcbd9104a0b9c9f00058a684bbda8,
0x5810990a80882f0641cc1186b01e1888f3046190ea135eabe09606302285e6e812be2788ed2b61b9584b9acc5a40f85b89c1d040294d5ea78b542c0e0a8c871553ad192020002c058ab18cb06f5c80a81a8b05d554e9e2ddbc174d6a858a8c3805b800022620088005810950b81232c2d9ac14b07c2de2814e6e6d995b2105aac32cf90c21a4b503812000b005bde5504785720dcabc0d5690b70011c00a24e16e7846e527abcb4a74d36240f185b800,
0xb02129942647e41ca14b4f608d8b1463518dba8821c6db550c8fa59279efd762f2270004259d227037d3b5c86e29e9e33e92241b83b3285d858a106ea0dc002c084b2e9baa10b3f39047c89aeebeac592d93d630fcc8b138000f1cc406c6714e0379853061708f000b0212c263046190992c3f20e4094ba6ea842cf92d266654090000de48172012024001604256bed610800db3f13099995072002134e9a7abd9e49e34ae8a58f314bb720009000,
0xa584e4002c084cd7e3fa13628c68ca46304a5c5ea9320f0db6b5b1ea3006c50cac0b0130ed10a1d000212c265e8be235b8a72a89a174c4628886ac31e16e00212c3508b0460921606e86a87af48d62700059f306ab214837000b1612c6c5ab4a53d4601f94f19a80f8615545181286b0450b21a30766c0900084b09a18c080240dc4e37642023e44a21afec4d0a0256b0f540681200078c478364e66704780058109837d3b5c86e04e2132580e4fc89c,
0x2400294c8a5b6cd4950b70010961353cab6b7647a7a8c3181283358615544e4318110285bd9f11e4e644a21aeec4d8cc2e45518e2f99c11e0016042584c608c31a24524b18a3193f30b9114e82664b5ca9e49b4f689c8005810961321016e608c3213258d7cfcce95ec3a0f19f4452c518cc80150d6ac30b7000b1a9e8364c4bb4bca5f1d0002128b71d13a49cc893c73129ea265dae4817cb66a82dc004265f5279349c349902e065b2442c4d8cc2e,
0x63261816c4b265660fc92d11e001601e3b640ea232e481805836b335ec3a0b1000580652bf92d21a7e6d1132972434003756ed2e8af000580b1612c2649c23d46a7ab0927da4b146350c03b80566723c389393046523192a2e2840991522b28858f5181428a15b8c911e002d94482b20017b52c4d2548004264274a9ac4e9272002129b18c68a8ce45f254002382dd11e001601e1c18ad86e5278aa5cd662d27aca9c0924eaa82dd6e88f8c028d9ac30,
0x3000b44b33321a05aab2e40747d01dd9c32a0ec00314634592955564e86000046c8e0b74be0003046513a2fa73e96cb200011e2589c9822c823c002c058a0aeb82ed5d40c485adb51a9fa9716d000b15c588f01ed4e74afa12cc69cfa5b2c8001628965baa353d27e93b27c4b000628c689c939000b15c580f11f182364705ba23c0042586b0450b21a85660e15162000b0162c2584d0c60440a11f1b146a7a2bc842cf90d427559ac4e92c48a644b14,
0xca0557c5f1062ab4a4901716048002c52e6a9c635b05b6a3617db8a5cb3167d142c44d18a31a863022051801420c5c580f6ae4e4c119411e0c4002c058a0ac18aed062001602c584ae2d9980f6aed4c954634205c4af13211ec7a8c09611e000ec87d430872df0a1000b00418a10e2add141c0322258004264a488647952b6512047800580b1612bd67aa14c8e2f82e6a9c802cc59f29c9a5f12c50c60440a2dae2c0788f6ae5f146a7a974d750859f,
0x12c0013d0a60ca00212c267162586310d628c6802a13baa6c50d4110cb0d61880500155c86b358c11ea2b10d000b00098a38d91748680058ab187e3605aa02ead3d55ba9ea308a64a01e2563140523180048f11e3f16ad5aab625800426628c6802a133046501da2163ce50329d93bb7faa5071aa019400355b420156aa5d5ba9e853005000764eedfea8d5283888f0012804036cbd4194001e3b651212dafa076000280537aa0c4002c00241401d840,
0x5a4a9c019da00a2593d46066a04d99d57628c686f8257aa15032ad501a071c580300156eac48f63d7a4878c95544117f0a555c194002c058c0d6455295c8cd6362db8a60c13246f5ceea010b1e00ac529c43808b31218805000b1a12c26af60a509dd5934608d8b60442869131f100a001602c60060d6455295c8cd6362db0de0c13246f91eea01088063c382c02b7c0400c002c000a2593d4600cacd6f2003026f55aab33b4e0958d0030011b16ed5a,
0x1450d812800580b15632f28227e61a8256295b409833be276837ae4054baae9d46a934fc0980084b09914cd588078d86226420dcdafa6c9d31817b3351d048451825000b0162ac6628c66b68330645f047b35bc97953d461504484f0ae4666480150265d4d9aeddd3bf573928007b7c8a2563920733a69eaf674c7d24f0a878cc30510130012e4dc012000bd57cb55aaf8398a1daba21c492dd400a001600125eabe4203d6062787062b61b949cb9acc,
0x84d4f2b69010448a5c74449ce78c060386b7289860929ac1161880c000b0162ac684c5cd53bb36c0d49098120747870606f5c8bb0150350682c1753355bb74e1806114601496025026d600280085f77d6d83a000b1a134e95ec095149e31d09881cb1a97e96d4d98e2ea97c1d2ed04a001602c60660c8be3351464841c800580b15633146335b4198322f8cd6f2a7a8c2a08909e15c8ccc9002aa7a098f1b66912949283c69596a618c083f27d05430c,
0xd29393e4b93860e8002c007094989d1198a3c858c992ea1a42eb33070001d43cc4bb2e4b639507000274813026001633194a523dddded1017e64a53fafd25455825000b016342584c8a6204d53c76c9860ee88c89a060131e4e552ecc57512652906956ac7999ccb0ba681c3a58026002884b9626f3129013000c6a1d00c000b0162ac684cb316900556cab4f094e5fc14217ddf2291723dae75d29389f2a7766d490980c5f2d54180296350e802800,
0x51b77d6dc7b95a4517f2cf04a04d8a00c4520c17c9012c428441c448637b69fcc424c00c002c606512e3d2f55f2bc87ec1186b0c605013026000c119436453c1280058d096132136aa028130295cf14dae0254531026a9e3b64c307709488c8411340c0265ee7124e7509492abd202600009b5d0709d0baa7807417589a5291f7b6fc9557bc1a0098004bb315d44994a4abc2e9df0d05060305d00174ee8e0ea7e7648c05d000b01cab3398a3524caec,
0x91278e62061628c682ed2d2b2a34bbd560700016042506629dc59f904621c4294763288af69af0c200212b1463535841d2d2b20ea8c22632a174bbd560ba000089860220016285b0ba940882e70ba0021318f8f687d22b5839e9d66cb047414482e80084a249115ed317536df03a000b016342584c0c98a2299ac08c41cc4888249115ed317536df038000bd5aa85302600212c1199885ab5005000b156342642e0fa6e80332c2d802ca73c37c4a7050,
0x1001e83599a30a0600052b0f41e80042584c886d94c4077119113c081862c7382f190f75a5ab20da7e43680058aa36dc58431e1a4002c014208c0c38b066060002c684b0998ca213c76ca62446445032b521044cee6bb28095eb907b065000b021331463408c4183b4432818f518030d525157f8547e4a31b34503586485f56e64c0c000882b9d7525003063edc24e78f1ed763d243f220031646a606000425454898d885d000b16132130262841c011,
0xadb4f22303306b22a0631a5c8cd696c53500304baa78030001602c558c608ca06511ecd61848a7175a29e48f5eabe40988743f7562e47b362b9c60a64bc20a8882e45da1b58f3b5100624ba09432e6cca806d000db1160da4f6d084a0005800e0c11940ca060478c70d287d7a823044e380c00084c2151083b6351e9cabc01e823c0031e8880886daf976a0844280058ab180c2f55f204d0fdd51fa6c434c7b4c9785282e7054441722ed0db42e47bb5,
0x1e00ed8d038000b1617a8d18eb3c2bb8b71c26eb802b5d4f980e81d000b0162ac60313750faf511f0c62f40a070608ca0650468ac36c2f51b6e063acf31e15d32250716e397382b03af980c00084c84c08c8948a78c1c038000589662d290823c002c558d096044c48230d41c42f6401b5285af4b28ad1bae76291f0880ee6be6edcca74070001662cf07015c1c00058cc5d902640da0016042655a0161ac318110280c2cc5a50bc36a1302322409db2,
0x304650328389bb6a2362ad3430bd662cf076764ee87d27a8710c1a60700021285d9880ed15313aff7b5b50fd0f48b16383b000b0212c26442c4d8f05d0474257aaf94283f4d887a0d68d8d99d4486174002c5716e52b802b0baba9ec2ed3c80669789b5f32807ea2c0f417400083940daa5157fad50a8463701360016042584c87d1589f5eb23c1183855ae2c19b1a076886503946d4c282eca2aff4a4f256a8549192e3890700016301d640c2a1e4a0,
0x42c86ab5003000b0212c2681102a08c3507084c08c8902678ed94c488d0302ecdd48a1866b02345627e4781d64624a9c03a420f302735f9d20e0002c058d0958a3190643b8538334455a90835f0c2b302742f9d2c81d35af0c20005082d0c215c23acf6670bed8b20b5e184002ad0bac52b6861142174002c084b35811b8b066c692dd2d2b25d53903b1061381d11aa307e51314736a20185388522174002cc6a4da42704e00123c50a2ba531b01d800,
0x43979eb1362a96635ebbd349e05cefc4bbba060002c058d099665e409d5b59ac2f0aec82f5daf1e0ca01c1d93ba176622257240be3aae35cf7fc66a1807e1ea172b456eef8ba27b0ba001634254448deb51ccb492adc91e3b640bc770a788cb8dd340c4f89c8bc85d0017f6df5fc100ad03d21cbce0e0002c058d09a6b02345627d14c8f03ac5e623206462641d2e7598b4a29b359157f1c5dfd0ae06000425006620c20b52ae786f88180710c61ac11,
0x8a6cd6455fc7177f42b85d000b0163425628c64190330bb23c50acc5a57902733585ec80780614448deb55a47256b8179f9144ac891b2d8049ceda97d6ec9d42700084d310f24ab44a629c912205e7e5768a21502bcca8610001756656d66b0bc2bb200717aefeb76b7d6d492d710ba00162ac684b0987eded0f56f920a1cba08e2624ab3517992437639aa351ab2062e3c02e800580b1563426426915af818628c64190330ba2868a0fdbda1eadf080,
0x6280cc16b8b6660900b3d404800160023106e2c19b1a0bb460401290ba002f6d4c31a7282e800580b1a1321f09cb316956da790bc11a2b06b22976b3510a0881838eb5e63c76ba844b4e26204e0003f43d04ebdac668c09f1004a427000580b1612c26b7c87120dd04713125598a35027c97de66286b9bb0330b6e2da98241aef5c27000580b1a6ea1f5ea23e18c5e8140602702345627e4781d62ec81918995ce1747eded0f4b1ca1cc4030001662d2,
0x30a4647c85d0017b4a1ac798813800319bda0eaf49a631257c1d80084b0984021c48283121a3832aee93a83a000b0212c2607609109b5f09c3f43d03a628c6419ded7176f843dbb438904fca0c4868e2154ff32a9d41200084c20e6b2299880ea8c0802520e8002c058d099662d2adb4f2178234520d64546c988bb59aa2b10a0881853871cea2d78ed31e138000a15a55b69e03b076001602c509d6a2361a185ea36dc27a598b5cc78c11fa3343d05d,
0x14258a18c080c2c668c22c1004a40c00058d096135edb7c87120a0c47090e621e4076c501d5858543bece5af74e9d43080045850c1d8000800c41200058b096131882ae0615680586b0c60440a048bd409c9243e14d09a1485ea3463acc5aedd87e87a076764ee93d430870d30180000ed1604e626c78309e3b6511a064c5adf152bc03b000b0162c2584c8951b3943a821c2ea1847b5a8d3a4332e59d2d25e7647d54713c4b66fdff56f8a8a1c30800,
0x16a30a2aa1707c5cc49cbc6eaf5a6eaa74f43f06e527598b4a94c2f8c31830636566b0c1998900f4add5e8e05b41495a1d95f23983a555326e49288eb672240000903b27749ea18438189c21904a2240002c558d09613061628c66f2592b4f0b81347f448e2dcabd5bb76f80789c8ea05c37a1c48224218aea7ae7d60440a0ec3a6d3597418635238900008b085061000b14f0b6a8a00610b83e9bb6a2361284f50bd46db8598b5dbb0fd8c01e8122f5,
0xba69ea184ac6662669e5551268b06231463351914241154949c91f5b520d874c31917020fca0c4865c18603600024f04b541260017cd576288b038dd424a264002c551b77d6d892000764eec8f27a8610e25236d6f98c86b5ea240002c058ab180c09030865a282fc6e685d410b6c18d966eda85c8bb15b0dc54e9e81527e598b4a94b605d5180585d3b4ec50490931ca1aea22f503000038dd420e24c002c058c1e95babd5b4d3d6e265124001602c6,
0x5ce06c208001cc292f51ee3bf77d3dc7b18314c48000580b156342584c0d95b2ad3c2bf82828dbbe2423d8935eabe5790308220321ac4b8622569fa2c632891293bb44b692622384446941b00058d0961322843890493a0c47090cf230c4283bdafb55052256fca2447aed0c3bf99c8a89ae895000b18191016291111622458e0ec22cc486224c002c058ab1a12c262e6a9db0090124787060dca4eb316906f5c8bb0150b006a0d1272e75d4b759aa50,
0x580b18c219642e0f85b4dd06c1e95b84112024d5a354132c518c8324a426ef1c7b06c00162ac6bcaa087360c5c9734152ea13600160083046266f28e6c1864cc68f8132001602c558c051275d4132b6e3dab606478406114050ba8839df5ad82c4c80058054e379e1c18ad83a3bd1320029fe0010624c001d991e1f5491408d29496953cc00c7a948228f6240002c05eabe47eab4598b4a9f9892e8240ec9dd91e4f420a52372c658f2b63c233e2e57d,
0x9c8b00a000581094f0e0c56c37293c552e6b31695297aca9d3d10f1831829e0614a0cd44e314903792a0431b4e09a3fa82810d6ac320c47090ec9d9c1200016007a56ead17a2f96a80507319302b8303a1091f14617518db9c3958a015000b1546c2fb705dd6627a94eac2c209ea5c4840a8005811c00a24e0827842813e12008c49adb4a0b9c85bd502b6c00a00055a525c5893000b018a319066948be52555a40448000580ad86e17c5a42dc20800,
0x5eabe409a1f08014d5a0804277543487a482871062384867c4f256a32a8f40aa2c0761740a80058ab1a13319074ee910b5e4e6a30c517202ad4c0585b92c3d5722ec5623dd271f92f463eb8b4b2de054002c058ab1a2e1335cedc4152635da5e930015000b016342642e0f80aa284820517aaf90800c5eb1e156c37293973598b4830adb12d1bd3248a750cd4180140014a53d4600c2c52f210d71618400014a309484802485ebe1664a72c562218b14,
0x84c20c11b8b0628a120a1ca30831122382867c4188005801e95bab46a8f1c2eb1ea300643a0d65d4d1eb8031000b001887a56ead1aa3c705a20c1185d63d462220198f6b9d2802d0010983f12631a7c655a293d8628aa05d000b01633146335b41982d0fcac0c9ad168699416800580b156342584c8a120a1ca30831122384867c4f24ab076c52b6833a280c9c5c7b10e942f0db95cf5c4fc82a216522152e4746655dd4965357b93ab6406200212c26,
0x4350c4c39838564b40a800580050c40b500aab4ab9e186b0c60401505a1a463c2fb70b30c7a509300c44182371c1d11404ea30050002c00f433d5bab0326b452d074000b01633146320cc195ed71621cc985d0f580d58031000b016302d062c518cd6d067450195ed71621cc985d0f580d5802d000b0162c2584c8a120a1c4188e1219f13c92aedc9f92910a9d1995774a693ac516bcd7cb94e84264cded1a86a65088e80b3be5fe25a8a0ba00160425,
0xb90b6d909be2b60500018834c57c348000d66151231e062784098240d21c41880007c090120003100144295786b10ccd3b50e2001602b61b82d4b9ad20e20c4002c00f4adc7e9892e8291662d21cca18efa7b18294229c7b05a001605be02a1e82fab71cd801662d22e82904182350c65cf71df0e09ed722ec1820d5272507164fa432ad1c0054002c0448c668c08302aad86e0b52e61c5690150007840aaf82ae87c298be17a054002c084a4a604216,
0x31eb31678874a12602b85d05a0021323946a7340a800028764eec8f27a0554907a430871e0af82ae6358e8403109fc1f3d6028001628153102d4d32ad3c28601f8cf0f41f56902d63380219af58b810029ae75d376d2707031e6f88801500036c468d9b5ee381680058085d2946f6335980a87a0faade949b9ace0540021830b6f835af502a0016001402abd57ca1f0800b418b19448614c4ab70d20f8122527ac787062b61b949cb9acc5a4186f5135,
0x20000c0360293750ba1f8686217aaf83c223e2f01db7c0b50c1d9448c668c09f252050002c558c1e867e106401b5662d24a142d15ae7ada0a8880575c97f4ec9dd27a1c0df02d000b001687a56ead1493543b2074733200daf1e8587e03a0016019303a8ad8a033abeb3e17b204a178573ae9ae2424efad649e0740006d9430bc0e98fae2b323c8f8560b98efad149e074002c084b0990e2413b374114238a307c5124ab076c50198150db2861781d,
0x3367753fa4f584004002c6bd45016101c5b699237ae091e97929b1303800162d298c11869e38b5be9417ade40392b02a11132e07000018bd4380c294058407694c60194e2ef2018000b01630965b60d5322ed5c04ac0e800580b15632aa208bf9b00965b6ab82e0b606a991281936a0b9c4d018000b190c00143843d7a2fe5b717637b3591e0c11438a002001602c61c06145ca20628bd4198320820e6b6b3585f1853d00104c1612842e6b52b1ca828,
0x58c85e362528dec658f5668f6210cb0348a7346222e418221c0b1814f62529f918006001602c558d09801a0f0297c4f11da002610cb21716d3755b0dc2e6249662d21641bdb02e40540d4582e75d4b76e9d461c14fc0c2d568c94000800ba41606553c440bd40c00058a2d46145542e0f8b9cdd7ac2c86e527598b4800c6c9790be94c601f8d94290e00b04569e38b32ebd6f2220194004002c50021e95e0180a2f548001c554be17f3600a8ab82e0a5,
0xbfb0c2df01831b7f040bc77ae07c0a0005802a89786632656c0c062102f4c0c00058ab1ab8db5030f5dea2550ea1c1852ea5680aa028180010961301f110f1cbfab40701e997a7b6671fd0856a4447c510a3602a060002c6006620c22ad2ae0601a4535c8ba4380140380758c8850280016057e56e1a70101d0003958cd6d5f2ad093e02320c853f81c000b000a19b61e9fd5bb070280019ac8aad0e2ef2018000b181a4535c8ba43824f336050002c0,
0x327708692b4560df1e3b790202d19f01000087d15af503ac528a2ec7acf4c032566f8c194181d000b026ea17868620c23202ae87d15d0b5eac52f68332c54521881c31a075763d67a60192b37c60ca0c130004fe93d8301d000b02128aa25e12ee515b02b3111c22246e7380e00084c8851b01502a000c68184fe93d83018000bb1eb3d30e00192b37c030001602c6598b4a178149ba85e1a5b38bc620c23202ae87d15d0b5eac52b68330643c02bb35,
0xec63d2c8b871c21e9119360ed8d6b0d28dcd901891dc082d00233e06c00212c265f204d09a14a0e0e8188005803380399310e57dc71ac4b201c002c04fe93d8388756e4bd90af55f249e3da59170e381680031a0400800042e94a36028000b00c418455a0161ac3103a0413fa4f596c1d5b810000b15732e95d80a0273140214517aaf91f214c7eddc4acfddeb817020001eb01000c0400007a098ac0c9ad14a20a0002c0628f4d2b0751f20cdc5887,
0x6c001602c558c0b57382a052b924d0366a60c41991d25ee8cbfa8305a0017c8fd1001e8188310001c06097f0bc0d8002c084b099288688f6966b8db52eea9c03af55f204c5c0fd10084d0a38e0f40c6c10876bcc1db1d0105a831209823281941680084a8e121bba2e4a4d513da05a0016003323a4bdd1e0400e00016ae65d2bb0032564a2f4c258075ea018002c006cbd419d141544bc25dca7ac349145e700cd900300058014c03bd67a72686a875,
0x5f221d0b85091a00c5b4ad5b71eda9afe228210181185e4b3cc080cbfd0442f44b86b0c5f6a4b6f666d41ae46dc0950789500600160006632c780398409085e3d88488864c4380600142eb322b00e001602c5050620c22ad2ae0161ac31811028080e56280190faf50674505501c00ee2cc7aa71b05ddeb87b00c001602c684b09a360063203c416d1419cbe409ae71fa49d0987a8f6964ad85571c21c1b2414188e0f8a2135c734b5006000608ca065,
0xb1407008000580b180c58a04cac0143491e0ce00b2ec7a893c44379030000310817a60a0003f7b98098000fdbb8fdc0e00058157c4503363abe55a0100008ac3b8e59ba37006188ad0016c72adae10d573431020c79ca074450030005ed09c6342608a49ec1c0800084a141ec570abe01af69264a42242703b8627c4b1216434bd4c1a1e0180018f50b0e8510ab006000b0162ac684c0986e006bda17d89b1963c8a11615600f461ca18432c122282f5,
0xa001602c50070bd46acf32c5dc7e00c628c66f681003043aafda0ae00ac19ae67b0b917a80b0a005d0fdd57af37402c3586360a040316a6dd8382556c863d27d7100600162988850140592529bb12c6e5225135c16bb8b01e0717a818b14060002c6a280c88e81c2fe220383d4038001602c6050d247833802cbb1ea24f110de40e0005eabe409dd5b28060002c531a0766e8dc54e040c40504a512d6b889a44a26b8228716e4807c7a0314517aaf9,
0x6372758052502f92c80300085d13992a309643c9c65d57800280058b3750ba396381fd46de0390b997501b2cef61279057fc00c000013b877a34561ac07680a003c201e802a2c32e616f680630865a9f801000b1403a2b0ef0bd46cdd2ceb3cbb8dc00d57eb82e67b093c82bfe00c000c400600c001602c5628c66f6dbe30a6257a8870181a50f8054a5374b98e197963e17a8d030014001848a0948060000d287c5d0504a5375c5c4b8d95c217acf,
0x71538c1037f7ae20c060009ba19e758cb0a62f85e806000c4d8cb1e9a200c300cb2ae87cf0cdd00c2f8299dc17a00c002c058a00c33a17318014f0e0c56649291b354fcba57628261d1e1281eb32402c13b60012b3c0622710ce500180058b081f341e03c1f20db943b4200561970d6030002c0bcac72434ebbde015db9c6046014002c558c770ef5613b400d9a80642e89c02b8a9d60bd8e2edbc00a97500300137559ceb2502f92c8060002b07e86b,
0x1a03e71875550de9bf888106f5c0c0003c3830302b30ce85cc65232489f8082e65d20500c07fbbb7b512253584060002c54581e03d0ac7ed854ed00b0e464db0251550b440c0006297d00a0003b90820f41b3b4030f0e0c0c0acc33a1731948c9227ebc4b9af08101583f6f6dcc458c52ec80c000b499ac60020001602c558c0190ba1f3197958e4869d77bce35f5bda89301253598b48ccab76075faff3355ad22aaad3a01a03e928096f43a9ec088,
0x8628d8fbcc41e74280a80084b756e357a86a85a0881c000b156321744e631c503002ac7146a8961d12d2a8177ae054002c684aace759921d4070565ed4720540ecc43e30c51942b3b70c80a80084a8e11123739c074002c558cb31693359140bd7682a5d578271875784f5c170887917d512253b7a665bd00f038001602c558c0600321743e89cc65e5714c7291c860613aef8def38d7d6f6a24c0494d662d266a6655bad105ec0976dfe054b597553a,
0x1a0010ba529ba4a15981c000b156318c038b480ea277140c19a92405f22971aed0c40a9755e09c6c72434eb1d4f08173c8bea20d12253336130ccb0351ce09bf80d01a001602c558d37559ceb2502f9324f75ce304152e40e00599c48a66a0c1c50802f15f93d8ae73c074000acbda1ac3f81c000b0162ac684b0998a0159baace7592817c94ac8a64318b752adb5066f5de401703e1fa25ad20ff38eb80ac1fa071aadb40533d90f247b790d5060f1,
0xb22b7419c6e02684eea81e008baa2591001605db03d754e954bf004000b16b82cf03f5c40200b012d8002000580b14101080e6b9ede38a19c56e5b0287aa6c17686c06ad2c2db6054e0119f804001096135c66b70d507c1136285a15ab2316fd58da8804000162c2584c954833d7b8cd6c0bc3541f044d8a16856ac8c5bf5636a200f80058a636a61851f29fd2b2e67ae0980b81e0010943583b58e614f8a1643c60cc5d4d03a0016901d02a0000a80d,
0x1a1448288e3b43f42fc05458910cb80d0001fc6d1aca2c0340000c3c21815986742f48cc627e248b9976010504c3a3c5e132411c0687f0267687e87a03ac500a5d901800162ac64401505dbf632602c220f16c0ce404d7059e04c005ed44894c391da584fdaee85401a0016000642e87cc65e563948e434ebbe3786475f5bda893012cc332adef55de018001602c558d0980180c03077ab09da038034300cb2ae87c299929ba9900a8ac1fb7b40eb14,
0x8c801400185a9a0100000892124e0bc1900218d7a2f85fc010ecd603bb23c9e8050c087cf0806002001602c684a19d0ba27318e28180054fd795732ec3c3832c828261d784c90867280527a04f8621151bd1900a00162ac663948e434ebbe3786475f54301e83eaae568b31693352e80beaa8b35daefa9d02abfcd1d73ad64a2014000048d077c06313632c780680642e87c02804000b14f086056619d0bd233189f8922ec020a0987478bc27acc9027,
0xad16ec6a5200200002188ad4010002179ba010ef59a8563846100400109422c144544ecf78c294e0deb6804000b1a12af45f0bf90f18331600c0215743e620b9cdd07a1141250f3c20c235803000610cb21716d375b02ad54e5cc020000080150b8673b877a3401c00600c0057a318014002c558c1806595743e786f8c2b9ba01829ab217c7723456163742d32015bda2b00206b6296456e80501605db03d7012a9d2aacf2fd5c0882ea008001ec3f5,
0xb5b09e6a80aadad540480058000627c0f25b1317a80a0100016000129c7ee3506a15ace00300084c00627c0f84f0c653ad26a40110ec4a989130a29f900a0016000189f03e13af525a4b0fc803aa694a4531963ccd411004000b1400c4fb5ac165e27601ed600180084a00627c0fa48840a544e2ec008002c084a00800c2781f0d60bc198230490b1c700618d0d18330e8797a92d3c0010c219642f374a58458288a89db146327bc19ca756d5b4be092,
0x6b00a8072eda5e015c880b1407ed7ba9000a0016042500313e07d2442061dcb92d5207ec0580084b09800c4f81f49203c2742083c02a153440140042600313e07c0784f52116806000b0162ac600313e07dad84f37402ab629c94a37b13632c792e4405ea08a6928d4eccf1ac02a036b924d0643f6bdd48005000b0212c2600313e07d2480f09d0820f2e767e650120051d0034a700ab3169352012bd69e48a06acd572453260059a080500000627c0f,
0x6014002c084b09800c4f81f0429240742083e098085ea0160a41582d0b515187628c6419a5229d1b2d44a756d65569012008010002c084b09800c4f81f492d6c0784e84107a1d9aac652914e8d96a2ae4a756cb31a959f0252f004009b427e496008000b0212c2600313e07d2480e84107af500b29d5b2d22e767c09004a780d6452e466a05a29930682014002c558d09400c4f81f6b613c3129c94a37b13632c79154d6045348f241651a9da1eb3c,
0x81f49203c2741e4b4aec7488b2e405800b5094a37b1963cd20110090010961300189f03e925ad80f09d0820f2e46dcc395c8f8544a69bab502fd2946f6b0c653b56601000162ac684b09800c4f81f492d6c0784f0c50820f308658128048104ba04ce65ea014a72528dec4d8cb1ea313bd14a2a04534a2c28d4eccf1ac02a03203d720493743002505a30e7a1c025c008001604a756cb4802835914b919a86f02d14c9834100a00000c4f81f09eaf53c,
0x84c00627c0fa496b603c2742083d46a7651e825ac2ff62b34c2d4bf9a06e98d049064b919e02a01200212c2600313e07d2480e841078082e767c0900901000162c6c59aa340580084b09800c4f81f492d6c0784e84107a528df3bd6da766b03005f9ba01200212c2600313e07d2480f09d0820f0176a004a528df0a989b199de8a6b30082bb1d222ab851f4458a8080010961300189f03e9240784e8410780b2e46dcc394a2b91d00580058109800c4f,
0xa496b603c2742083d3239c026d60601ba092b901502e5ceb492802c66c04c002c558c00627c0fb5b09dc98104c8561ce401026d60072e7086940f43361bc0400042584c00627c0fa4901e13a1041e9d0dd27562c3906f2e466c3446a334026001602c684b09800c4f81f492d6c0784e8410798f8f69541900c628c69ac0234e935dc59ba4eb3518b0f71bcbb59b0ec49cba5ecce1020001562a66ac034002c501d1f573aec0849f1f580c000b1563425,
0x51a5b9d220723647d69014000b1400c4f81f09c0747d5cebb02127c02c5ed2c95a8020580042500313e07d2484e8412a80c8013494c26e600058002ab54ad580a80084b09800c4f81f49203c2742083d3a166374050002c058d0961300189f03e925ad80f09d0820f25a5763a4455705c4a619e013349d24e79a69e00681002663e3dbaf4aa0c80631a6b09d26b9ba4eb3518b0e41bcb9176b361a893999b341d810dec809000b156342584c00627c0f,
0x1062008d6a54722616c580125c8db92c2b91f15c94d33a0500c29b02a020002c684b09800c4f81f492d6c0784e84107b15658a42693a464d3b06e8176b0598dd0f65c834c682e766825d3c9e87b62804c20703000162801030e4dd784601eb3d4201702e0016280e084b9c0c00058c990ad017668f6d3c81700000627c0f84e331283361869e4f40a040e3f845bd502e00162c2584c00627c0fa496b603c2742083d390146b00540b393a262fd041ba,
0x84c00627c0fa4901e13a1041e530b892c2b844acfa072260600042584c00627c0fa4901e13a1041e534ae99cb445300a00084a00627c0fa4884004c2d454c6529188ad40240042584c00627c0fa496b603c2742083c04c74570530b895c31167d2946f6333bd6da295582fd47b586589d40480084b09800c4f81f492d6c0784e84107ab929a670b914c2ba6e2b19884a51be77adb5562fd483586589d0048005810961300189f03e9240784e8410780b,
0x380016042584c00627c0fa4901e13a1041f1d0fd95c25a6dc0c8005810961300189f03e9240784e841078090291d0fd94c25a5c6cf95c0120016042500313e07d24420ae4a697225a574c42528dec4d8f2dba10a42602f702800162c2500313e07c10a48842362cd016b5e17d9c598b3e1550429a5c88981401200162c2584c00627c0fa4901e13c3142083e044099cc020bbd9caac026362cd5af0bd662cf8540623e14d2e444c0a008000b0162c25,
0x41e574a69880252f0bb11226444d03819000b4a5380b5ae024002c058b0961300189f03e925ad80f09d0820f01129d5b0825a4620b9d9f628c66b692d0662a5292dd97803dac276b395580c113b44020002c058ab1a12c2600313e07c10a4901e13a1041e022098092e76a0bb819572574b91b730e4b0ae42d3f46760b1e487a4de0a81c9f8c4d8d2520663bc7101166c8553cb9c72146946a78a268040400084a00627c0fa48842750a84f2c699b0de,
0x3b558841828000d59c584dae0b3c1200058a00627c0f84ea214240059e03c1581a7160680011e22cb4810000580b156342584c00627c0f821492d6c0784f0c50820fa0aa3cc41a45f525e7cca498d3e95b42d06531268504812ab22c4bb03d67146a76678d60150495c807c0000189f03ed68c04ead600f00084a00627c0f821492d6c0784e842360090331d15c28f92f3e441504016ab2ce4bb1809d5ac01d000b0162c2584c00627c0fa4901e13a10,
0x5c80a973aea0343002d39340e10810179034001602c558d0961300189f03e9240784e84107976b380366782040e0698b4d41dec518d0231c6232073ef81b0f848c46800f712a98f4a009007acf1fe098179d93ba4e906a054665a09f96b68e0680000189e0a20c41a8390760fc218447e15d169c04098130000500ac169e23bf50c3f5be05000000c4f81f0620d41c3cd0749c1fe05e001628760f866c1680045820c729693c4b86f502b00000627dad,
0x84b09800c4f81f492d6c0784e84107afa92f3e6524ce62a2fc11833a7cd6176a754bec01d52634c07080e80058109400c4f81f492d6c07420c4d8ccef04601c5fcf86b00cd3abaaa1a0680042584c00627c0fa496b603c278628410781d034ae4ae94d02862009176811399294ef03c2fd55cbb6b09d00a000580b156342584c00627c0f821492d6c0784f0c50820f8e8ae00fcd263d3ea80252442a2dac188348ad951c2da0931204ce68b0e92bb280,
0xb5b01e13a1041ea740a12d85567cb91b730eb48a6c2d8e90595c161b3807c134e017e069ac2214e80740a00000313e07c1080f09e18c0897b04c57c3d5c81b81300058000627c0fb5b01e4bd6da789d14782306ad62362e49a51f5c701f000b0162ac684b09800c4f81f042925ad80f09e18a1041e052cf97236e61d5b14d85b4123a4088133995c161b3806910c5803a9d145a8faeca01ac46c5c82fc2d252054e4d03ba45ce10810179028001602c6,
0x570584b2c9736ed613928b51e4b4ae80e6ace928219e5d40810384d048b3c11d22026001602c584b09800c4f81f042925ad80f09e18a1041e069ac0bf01e6dd6792d2bb4123a19e812ab15c14f34803189b1900ea666344901800162ac684c00627c0f84e8862c0495c80a80629985f3ea7cd0c67808806000003349d24fa4f004dd798f0189540600084b09800c4f81f49203c2742083d3b1659a51f18f5002baaacdb81a000b0212c2600313e07d24,
0x313e07d244210b51556a632948060005810961300189f03e9240742083d7aaf8010650c10142e76a0bbab65473600642d4555a98ca5201000212c2600313e07c10a4909e18a10019022621e4442c4d8cb1ea1601c11348855410aea90a1a0300042584c00627c0fa4901e13a1041f380064ef726885290138f8ae4ae9b702ca6c0a80c00000627c0fb5b01e4ba746b11f40b2e43ce3e871b9002c001602c584b09800c4f81f042925ad80f09d0820f,
0x8a40580042584c00627c0fa4901e13a1041e5c8db9872c31f15c93702cc4d8cd0d00ea4003800580b161300189f03ed6c0784f0c510a529888540a27651aa41ae4cd264055044bb51605800001748e70504fc028001602c558d0961300189f03e9240784f0c50820f0265c8db9872c31f15c9370393f189b1a442948190331de38a6233642a9e462b9c72135266a7651a2fd55cd0678d5e5d829078a2df1013000b0000c4f81f0409695da0804c00425,
0x8a4085ae3cb4ec9d6ce01600109400c4f81f4910815d29a5c80a0005810961300189f03e924278628400d2214a4622b52b60187926221574804cae94d2e404c002c600313e07d2480f09e3a1fb140c69ce0f08ee04c002c058d0961300189f03e925ad80f09e18a1041e5ccbbab6547360064163c90f60a8136aa01caec7433c7ed5c14f2cb5a9ae01603488662215748050502648eec680380063342eb301a000b1400c4f81f01d46a8f9f53e66801b,
0x30401e365a801204e3a2b851ebea7cca4a2a058c459f0252f0a79322256709991340e01c002c000313ed6ab63f6b34541a16aa058002c084a00627c0fa48840a69762e40649981300109400c4f81f0429240784e8400381302cc4d8ca2aa2b05a1ec150391f15c93729aa400a4c02e53c80380000313e07c07570a3e634490380016042584c00627c0fa496b603c2742083d10a52310ad8061e40291d0fdab851ebea7d4a4a193ec5418f5d4be544b3c,
0x94e2a5663525ead54050070010961300189f03e084270080210f41300e8766ab14632032d401653a0100042600313e07d2480f09e18a0f4a46200880c913310060005810961300189f03e925ad80f09d0820f8d80240b14d02804cbb17231004aab1330167e65392c598d49aa80a02c0016042584c00627c0f821492d6c0784f0c50820f8e92f4a60162ea5c6cfcbc2643ccfccfb150baad0d22716058002c058b0961300189f03e9240784e84107994,
0x84c00627c0fa4901e13a0f8e8ae147cc99f2bea5218831f4815b2f5b0e0c804000580b1612c2600313e07d24b5b01e13a1041f1b2d400953a01cca1820271d15c28f26d3e57d4a462a8aa902215eac4c198a992e08d6680b85f6716780f6b09d65dd1fa1aea8038005810961300189f03e9240784e841078078e8ae0a628f26c5d4b8b152b88a644d9f978c50d15175ea4b40c0a9b3802c0380084c00627c0fa496b603a0f572a4009937aacc5805cc2,
0x84e83cca1821c6885019370260200400058d0961300189f03e0852480f09e18a1041e02a3dadb0291d09b00c32860a3b013628c6419477262bd6b551701400212c2600313e07c278628aa901f33fabd57c40881337e2347163d03910c0d0260021300189f03e9240741e530ae171018001602c684b09800c4f81f49203c2742083c05474570a3c9b4c962a622b518f56d45ec3af55f00c98a4fe4520280000189f03d5ca900284dcc44ed014001602c6,
0x58ab1a12c2600313e07d24b5b01e13c3142083c03a640145ccbbce29af198bdab65db1cc150fb5ced162933c5a4d71a9c2a064c518d22a04408d2eb1e7175a8042299ac0450a813734e901601433c824fd9fd50810de6807000b0212c2600313e07d2480f09e18a1041eae4ae9372e46dd8b2033c87a0ae2ab25902421c0b33b0040b81400000627c0f026ae54813762c04c0042600313e07d2480f09d07c7488aae147cd30260021300189f03e92407,
0xb50026cfcbc3e653099c0825c5d57a8180060016042600313e07d2480f09d078043ca01cc219604a00802c745704da64a8f29d6a18aca756c02114af50075b40100084b09800c4f81f49203c2742083d5c937520c5a76c2d45453ad41a26334ed109f243a0157a805000b1a12c2600313e07d2480f09d0820f8d89912ec7b5b6c4d8d0328f4bd5caa1d1f6bb63300800468a9da213e40080042584c00627c0fa4901e13a1041f1d28bd3b344020002c0,
0x720038603913f645c018005810961300189f03e925ad80f09d0820f018530c459f0245d5294c98dec4d8cb1e9868a58ab224b6014962f642a875c68bf6b09d57dd1e4b8ab0fb005000b161300189f03e085ad84f0c57ab5543a06c3bc088156c9a341388c44e8e805000b0162c2584c00627c0fa4901e13a1041f6a00480c298622cf8129785d4899332244c903804000b0212c2600313e07d2480f09e18a1041e7949b3159128a408986633324ae222,
0x368ae001c6c008795322db8f6030ae1779af198c32ed9120d1ae4d2064c798d2221c9438018005810961300189f03e9240784f0c50820f03488929188022ad95180c2b9224bb99e2e26de6221543ae917acd29a7404021fb26645d6900400000627c0f84f0c60480d8b140d3c01e020010002c058ab1a12c2600313e07d24b5b01e13c3142083d47803008014b997733cad8ae27651a618dbcd39133418ad11626c69114c442a876cb2f50640cda433c,
0x89f03c9b8f0652020002c058ab1a12c2600313e07d2480f09d0820f3385c88d13322681d459125fef40c3489204f609a570778ea410a627a201c002c058b0961300189f03e9240784e84107988b3e54402c6c0132f099913b440140042500313e07d24421321352db5f6a400280084b09800c4f81f49203c2742083c0200c298620ce14a00800212c2600313e07d2480f09d0820f2e65dcae16336e010002c684b09800c4f81f492d6c0784e84107c74,
0x81f09e8d0090120016042584c00627c0fa4901e13a1041e6dc0512c0140016300189f03c9bd876520c805800580b161300189f03e9240784e83d2aa677d4c5811d126340cdc5d1a0125d6ab51351a8200500000313e07dad80e2fd3a35801200162ac684b09800c4f81f492d6c0742083e365a801202d66a90aad0bcd0afba07195662cf6aa01ca500831ea25732ea7b00a881aed7f898126b297c74500380084a004041e51b342d92a2201000163001,
0x58b0961300189f03e9240784e84107a905f740e328084d463c08a6e9120290eaf5016024f297733a9553396351afa98b1b7a2408c9631a4100cdc5d1aa260200000189f03e13c313e53113380a000b0162ac684c00627c0fa4901e13c3141e02cf2a554cefaa623160460890ea154b8c6819b8b01458eab0092e20317fba94c47092fae35da9392602a13a805752890120016280189f03ed6c0784e9d145d9601eb3e17a086780800739101800000c4f,
0x41e80cf41e4503025722ec8b00a8170271c69f573ad22ea6ecbd4db22e05503c01084331c980f59e3f9883d5492030002c584b09800c4f81f49203c2742083cb89b72c65deab05904081c502033d038d40ae4016001602c584c00627c0fa4901d07a702c0c40bbd563421650412c0405c40500058c00627c0f8211ec1931a0147952900975e2f26e41301200000c4f81e4de1f1e85c6fc13e80a000005293af31f1f52aae45d8fb07227d3d0024002c0,
0x6ae62700400aad951807010024fd00b9120440526a4eabec0100084a00627c0f84f0c4f94c40348880580058109800c4f81f492d6c0741e044c31512586edae132014001602c584b09800c4f81f492d6c0784e83d0eaf59a4c7a81a224eaa32cb009022618a8a6a2585dcddb1034216504009000b0162ac684c00627c0fa4901e13a0f91285404a64990e71d200a0164b00625c140c410390c0b2b3cba8fe01200162ac684c00627c0fa4901e13c31,
0xc4fa4800ab9a119ba004002c084b09800c4f81f49203c2742083c034dd00460cca9b1
]
private def chunks_0_3 : List Nat := c_0_3_0
private def exp_0_3 : List (Nat × (Nat × Nat)) := [
(0,0x0,0x0)
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem chk_0_3 : blockCheck 11 11 2047 127 1315 68 0x30000000001affe00000000000bec0000000000cbc80200001001410000080080000200000077f06007800023900040000443002000180804851111011080040248000400408008000002000c0000000000001514231003135f003e0023262c01000c03242e309402c25100413264000014000000000000000081041000080000001dc00150011100898008004406000380088188811110002e000403318d10008000000000008200000208000000cc0040c0000440000800c000c0400c00040040c00c204000020412414021c8a5baf7ec000000ec00100000018f1d1efe6c00000000002020022221c587142002080230300020020030003032c7081c0444000819908800208aadf9fcffcf04888a0d8affeffff030a2ea80a20fbffdccfe0ebffbef96ffffff3f00042028ad78a464bf4b63820003ffb3a28009e1fa1a74046e771ffb43a81d81002057ffdbfff9dffe000000000000000000010400000200000000008002400000000002020000000000000000000010020000000280000000000788eae88093eaaa400590d32f9afcfcc9fffffcf48ccffc5fff6daf3f00cc5880005d4d000fe5fecc0804cc10000000006b8faea0dcf7e9fc8e8c8cc0c0ccccc0ffcfc0c9fe4c08cefdfc00c333000003fff57b73fcb9f9731e820 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff0bef6960b1ae15fbf77efeba0f24880082bdd3b5eeb9af935854388b0a9c644b5dea38ea470c6fcc5c75763c00c51e97300f33bf49dc478016640e0ebf7ca77745 F_0 known_0_3 chunks_0_3 exp_0_3 = true := by decide +kernel

private theorem refute_cube_0 (a : Nat → Bool) (hF : ∀ cl ∈ F_0, validCl a cl) : False := by
  have hk0 : ∀ cl ∈ known_0_0, validCl a cl := by simp [known_0_0]
  have he0 : ∀ cl ∈ exp_0_0.map Prod.snd, validCl a cl := blockCheck_sound chk_0_0 hF hk0
  have hk1 : ∀ cl ∈ known_0_1, validCl a cl := he0
  have he1 : ∀ cl ∈ exp_0_1.map Prod.snd, validCl a cl := blockCheck_sound chk_0_1 hF hk1
  have hk2 : ∀ cl ∈ known_0_2, validCl a cl := append_valid hk1 he1
  have he2 : ∀ cl ∈ exp_0_2.map Prod.snd, validCl a cl := blockCheck_sound chk_0_2 hF hk2
  have hk3 : ∀ cl ∈ known_0_3, validCl a cl := append_valid hk2 he2
  have he3 : ∀ cl ∈ exp_0_3.map Prod.snd, validCl a cl := blockCheck_sound chk_0_3 hF hk3
  exact empty_not_valid (he3 (0, 0) (by simp [exp_0_3]))

private def localBin : List ((Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool)) := [cube_0]

private theorem refute_localBin : ∀ c ∈ localBin, ∀ a : Nat → Bool, (∀ cl ∈ localClausesOfCube c, validCl a cl) → False := by
  intro c hc a hF
  simp only [localBin, List.mem_singleton] at hc
  subst hc
  exact refute_cube_0 a hF

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 :=
  R45Leaf.refute_bin_local R45Leaf.localBin rfl (by decide +kernel) R45Leaf.refute_localBin
