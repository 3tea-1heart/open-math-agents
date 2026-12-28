import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1

-- Credit: Original BTree bitset resolution checker from RamseyNumbers.ramsey_number_four_five.R1.H2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H4.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H1.lean

namespace Cert_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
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
      have hkp : 1 ≤ k := by omega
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
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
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
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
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
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

private def checkAll (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat))
    (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask m (L ++ C)) with
  | none => false
  | some t => runSteps bits mask perChunkM1 t (.mk 0 0 chunks) steps fuel

theorem refute (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat)) (chunks : List Nat)
    (h : checkAll depth bits mask perChunkM1 steps fuel m L C chunks = true) (a : Nat → Bool)
    (hL : ∀ cl ∈ L, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hC : ∀ cl ∈ C, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) :
    False := by
  have hAll : ∀ cl ∈ filterMask m (L ++ C), validCl a cl := by
    intro cl hcl
    rcases List.mem_append.mp (mem_filterMask hcl) with h1 | h2
    · exact hL cl h1
    · exact hC cl h2
  unfold checkAll at h
  cases hload : loadTree depth (filterMask m (L ++ C)) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t _ fuel (loadTree_all hAll hload) h

set_option maxRecDepth 100000 in
private def cert0 : List Nat := [
  0x9c0009966699e6b9b411048d29a80100a1385215696092205c175b4688572b02a5bd1f060170955e0b82f5a5900c26f0026599a679ae6d04412348a2291b25c44a13daf5ac761f04e6cdb81b8d55b66e,
  0x996669aa6b9b41104a1385215665961c02a0b8745fd7a0602557a720026599a6a9ae6d48411048022b56c1c1f37c18f116710026599a679aa6b9b4d5044d284e6f85215359212b56d15db42216c82c70,
  0x1d0700a97f5b024169905e82f0615e9d4009966a9ac360dc117b0ad6296319c225fa740026599a679aa6b9b411048d20040284e1485609175a49c8450c8360dd5b4c81601a2f480ad8c18a8c6329cc00,
  0x104044e0060211e9c4009966699e6a9ae6d048d284e14855a4114320fdac0dd599cc00996679ac5b348595b4d56c2700026599a679aa6b9b411048d284e148560609c289c1b515c5b9ccd69c67463d96,
  0x99709d800996679ac11349b015e735b0676ea740026599a679aa6b9b45a2b41234a139c614642156582a0bc299c98f6907409d7a568189cc00996669ae6d9cc11048010083311c3b564454695a06016,
  0x19170251f9e0270a1a5221a20aa77578255e86e63c360dd325a4459e4009a82f0b9900c1379dc009966699e6a9ae6d34a13852156267761c575e179199bb379a20ac3456a780002f568409dc0099418,
  0x6458e620389d400996669ae6d0ac12009f30b6700026599a679aa6b9b41134a136be149c215812756c47f20c809d0d59e56c6e96d19e780026599a679aa6b9b45a2b411048d20040284d218527685520,
  0x9ec009966699e6a9ae6d3548834a137c2140ba1568a7a0026599a679aa6b9b4340ccd284e148559d56026385bf710d55e5831c6790026599a679aa6b9b4d620c123480284e148559d11df3122740026a,
  0x9b6799d01184e7b9f21409a1565032561560c43e54887002799ec2621c300d9529f0009966b560110c5565483521c009966699e6a9ae6d9e811048d200a13711f3850488559d690e156087558316b03e,
  0x7c0d521c009966699e6a9ae6d0d03363c1234a1385215588465859c356750026599a679aa6b9b411048d20040284e148546d9d47321e700ac2a0b4d668888711a47b43e215ac0c5669ec00996669aa6b,
  0x9966a9ad5863c115584421c00996669aa6b9b4879f275048026458f7cc489f4009966b0e03a045549f0009966a9ac3b0458f0e1540ea750026599a679aa6b9b675620123480284df3850488558f1199c,
  0x6cc825c818058819ee7e9f6700ac2a0b4d6689ed221a40c83e63d66111520026a621910a27d0026599a679aa6b9b67d0581134a133582685087854300cc3255152670363558858440111a282c889f800,
  0x60c705f88655de8060de6a0356083d7bcab9fc009966699e6a9ae6d0cc3234a137c214356156727e0026599e6b16c5c164d260db53567b0026599a679aa6b9b411048d20040284d716ca148545681455,
  0x84e148559614999119ed10a82000575e458a04009966699e6a9ae6d1705916cd284d83850d5855b828a1685e800026599a679aa6b9b67b044d200613852158199d9f18f149b46582f0b9906705d168d5,
  0x9958a140015869706840026599a679aa6b9b67e9fc1134a1385215674801fc83a0282670d5485e87c0ad0d19055c5d1601860d966d9c019d7e608de2ada80f5f1a0c00996669aa6b9b42e0441200402,
  0x34a138521566e8335a85a199c355e8554310c19055d9d1745a16018219b6658886e4725f982378ab6a1f10f68200032a0a860026599a679aa6b9b45b170d284db8850d5856090d033674861ee845e018,
  0xa8299f55e154705e97f096880026599a679aa6b9b4d284e148559381c282219fa1c000ac27568de0026599a679aa6b9b45c16cd284db88507b856090ac276228414db6212830026599a679aa6b9b411,
  0x9966699e6a9ae6d34a138521564e070a027221a5a20009966699e6a9ae6da201234a1306214a0615a1c2a0a59f221b61505d9f57a156890026599a679aa6b9b4de0441234a13852158245d1517815e87,
  0x15c535e28b0026599a679aa6b9b42f0a8d284d6985030855901760909d60a28009966699e6a9ae6da06880bd61048d284c2a0a42785215696092205d6d1795e9902047c1d0300da7d6b0561fdb1a1c00,
  0x9ae6d3795e048d284e1485609174549f4555e8255de8a0026599a679aa6b9b587044123480100a1309e14855966903f114370c93256c068bc16482302b63162a32a1c00996679acd5a2686a1c18a2a88,
  0x8ce096e28c3c8f13cd4da38009966699e6a9ae6d048d200a1385215690276219415a8c5ddfb3c8f13ce3453633a3400996679acd2719c74168c002669b4522b05300a7d0ac2a0b536a20009966699e6a,
  0x3715e0595c375ab0f835565a120c81828416ba8a0026a15456646870026599e6b349b420db7a0c009966699e6a9ae6da0c123480284e8ba1e140a82985635a3686a28180583c56c4563c555dd7a8d05d,
  0x9aa6b9b683044123480100a13a2a14a3c2e855f37c0d5091f48228c3ccf15350225198514aa45c0da40009966699e6a9ae6d0cc2734a138521581a0a20e8f0026599a679aa6b9b41234a138521567c88,
  0x852888568e35a701ea9181d870a027a1df35dd951745c5ea8a65818a18410d96958c22a40009966699e6a9ae6d8d429a1c1234a135de148d2158ce901705916d833542408a080b83c572910026599a67,
  0x26a0a42861e8e0026599e6b9e07c349b22b4576d4d55b68114c185e2820026599a679aa6b9b4d284e148559f694340cd2754800996679ac7c349b41f6780026599a679aa6b9b678048d200a1354a82,
  0x79c4211126a2c009966699e6a9ae6da3811048d20061345e148560b67da50d02764d890b872650745c4ad16d6ca2ca13dcf27291244d3ea4800996679acd2741cf448a1002669b4013ecf74f5db28691,
  0x9b66e044123480100a138521585a1790e449164691e901d8c345e8201c0ba2e92a4c280b1ed7ec426507415db3a50009966699e6a9ae6d34a138521567da582c3409d891ae930026599a6b9b55204401,
  0x99e6a9ae6d044123480100a13852158119b670d555c2f0d0317c13735807825a215088694447b51c1e5a90551a321b22b681a158e6584810800996669ae6d1084604412004027b66e0026599a679aa6b,
  0x6960b0d0396246b64c2e499942bc745c4460026599e6b1f278349b2a0457355b5a14009966699e6a9ae6d9b811048d20040284c42850c3855e77a03a11206651266247c0511a2bdb35c4743200099666,
  0x9966699e6a9ae6d048d2006136ca1416c5c855b5818d5a0607654880e60b155779a2699b0ae92d358ce34932369363893a3993e3a84a900026599a679aa6b9b404a147630c11048d20061379e148559f,
  0x385796fc71701534743e2d0b64d6380026599a679a2699aa6b9b26d044123480100a1346a14855a582c34154525c57716c5c2b8a492db86d8d555c2e64c394d633932349363693a3893e3984a3aa0800,
  0xd0316b1a90fa38002659ad5804a388e571158731b5c45c8e18e8009966699e6a9ae6d16c5c34a136e21428a1585e168e4009966699e6a9ae6d35488048d20040284e148560714e815c5721cc6d05826,
  0x9ed588448e0009966699e6a9ae6d8e011048d284ca428a145c6151284f8116b1da85139b96e07235579320009966699e6a9ae6d34a138521585a17320468104266c2ea1832a419d2007f20e8220a3a,
  0x9aa6b9b4340ac27378d284e1485605819942088115c5b61e35109b11fc436ace15c05a6e8676f28d002679ae8d35689108009966699e6a9ae6d34a13852156959f0d0460026599a6b9b42c0a01104801,
  0x84e14856058199415c5b20e83a29b15de87a34009966699e6a9ae6d11811048d20040284e8d46a14855a4824d5221f06882f0aa051705da26816dd7a5e6769bc801fc74569990d8376b2820026599a67,
  0x4de3b8f23e8fd8e6345315dafa28009966699e6a9ae6d1e81234a13852158145716e8ca0e8aa257720e876c63a0026599a679aa6b9b4d284e14856063c1c973105a24009966699e6a9ae6d0d027048d2,
  0x8f800996679ac12349716bc73a1a8d0026599a679aa6b9b42e0441234801009b046a8617171a1c6d0b58d7b43e628054d9322d2820026599a679aa6b9b68234a131e8d6852708568d7c0d58223a0bc31,
  0x8245c1757aa0979355b0a1c550b58f0fd8b56d328ca2f8c630a3400996669aa6b9b4740480263c3f1155b4ca2f8c2318c98ba08009966699e6a9ae6d0b8320d03134a1385215825a222282a345716d96,
  0x8fa1485605a342b09cdea2d590585716c4561d999c83c1d05d571776d8dca4800996679ae3f8e012349b86c05da1d7aa2c00996679acd5220d2a05796d85d8fc009966699e6a9ae6d048d200a1385215,
  0x16c5c6c19535681a5400996669aa6b9b68704a135c614a205c855958f8009966699e6a9ae6d34a136ca148fa1515c5b65a720026599e6a9acd26d4d5a05796345a8f8009966699e6a9ae6d1181234a13,
  0x22214a05796d2151685d205c2660728f8009966699e6a9ae6d048d200a136c1b585287a20818557a5dc5a174af6611c1c9c2371f432a720026599a679aa6b9b42e0c8340c4d284e72850838560a8f9af,
  0x9c2958167267e3e15c5b8ea83220780026599a679aa6b9b66e09cde1e81234a135658806016850458560620e0a164691e19f204755e85864d770f15c62cdc1c9c29c8009966699e6a9ae6d9c8d284cd5,
  0x9e1461d89856351085a176066c4822047f6f1c019e970026599a679aa6b9b4d284e14855a4824d517561640374dc077ca96002679ae83358889c23aa28009966699e6a9ae6da28d284e928507a35a15,
  0xa36980026599a679aa6b9b47a35a139c2148fa1509e72652970026599a679aa6b9b45716c1234a13a2a14a5e15a34273795961d89058450f05d6655c6d87437177108009966699e6a9ae6da58d284c2b,
  0x996679ac420b8d2a5e3f8e5b0a1a8b0026599a679aa6b9b69334a1361e1409e15696970026599a679aa6b9b4d284e1485594820278fda5108009966699e6a9ae6d34a138521567e0510a97a2e3f0ae08,
  0x9ae6da2cd284c7a35a149c0428542e0ca8d09e3e698836d4d5a05796545da6400996669aa6b9b4110480100a138521564c58a0589050a446a8d0026599a679aa6b9b4d284e1485608650d509df010800,
  0x26599a679aa6b9b4270cc1200a1362562622148546c61e350b961650d5a35991d1715de8c8d0f33c8f18cd4da68009966b16c7304971a3400996669ae6d0ac2a0b412009367d40aa2c009966699e6a,
  0x99e6a9ae6d1e0123480284e8ba6214a6e9a85699a3457a7296359f37c0d5a328920e0a6c441a1d375dc070911c7d00da7400996669aa6b9b42e0ca13852158599685e9c0026599e6b048d25c5afa1e9b,
  0x290a25c44f129af5ac76a144e82db81c8d55e69d0026599a679aa6b9b41234a1390e14912159161691a1791e9d1d8c3a1446a5e0b6959f0b827651895847435571284af3dcf27291244d3e1e00099666,
  0x498af6417916e7b000c8a1a7ba00831e0009966699e6a9ae6d34a1385215670d57c1210d007498c80026599a679ae6d290a2048d25c5af12a940026599a679aa6b9b6940441234a1305e14322158e078,
  0x9ca1567e3ea3457a2a980026d012981e0009966699e6a9ae6d34a138521566e049f99d8721b866181e0179ee6e0ba8616caea40838e63f548d52bd79a5c009966699e6a9ae6d34a1385215670d57c034,
  0xb2948563a6929a002679ac78a369a7c29635483a3289a64009a82f0d0314dd8d2b4780026599a6a9ae6da62130b8321e214a6615a345765a9200292a54780026599a679aa6b9b47834a13a4a141e8d6,
  0x4fa920026599a679aa6b9b638048d200a13a4a1410a15a34576c699a699f09cde56606058801fc824740606d771d18f105382b5bc6e8678e8009966699e6a9ae6d9c1f0044123480100a13355f346a14,
  0x57811048d20040284df30951f8500a2b2155dd9fa668da0a9a0026599a679aa6b9b4d284db08507b1e4d5222154857881db42b475205bc60e83a48f33c5cd4190f76a990026599e6b349c6419cd2689b,
  0x46a14a382737a8f85606580780cc801fcd562599a32731c8f26f0a120a820026599a679aa6b9b5f034a1335614a3215a25a420e990026599e6b16c5c164d26c183356980026599a679aa6b9b4a4a60de,
  0x6a5ac6703ea5c009966699e6a9ae6da5cd2006709521a866189563a06017a61b1a0a6ea682e0ca9c15c582b1b0640d50c5215e0ad02c664d58a0fa990026599a679aa6b9b442044123480100a1315e99,
  0x26599a679aa6b9b411048d20040284e4346a14910040161591616918c4a741334e53a521791e995c5b26be059561c158559521b5c9b39fa190601606c812099d8611d47c831fc0a4700c49c340c67a,
  0x6e1b68507b8fe150601782578a018309c6614e066507c6c47f7046e664450fcd46aa1d0026599a679aa6b9b4d284e14856168761e87e9d85e0588221a50009966699e6a9ae6d290a234a13816148569d,
  0x60175e18348698a0db120e0609d980711f2ed2d2e2200026599a679aa6b9b6815e4123480284db416a142061570a071c83c66027878080191c3292b87c004a4ca4b61e0026599a679aa6b9b41534a13,
  0x44d2006138521566c7630cd31f20979c3967a990026599a679aa6b9b4d394cd284e148559b952556c079316201099431827826210026599a679aa6b9b66e044123480100a138521567c88874c69c21f,
  0xa1385215825981e8c65c9b56c055149770717987cdc7d0ca470c28e800996679ae6d351713148804a2087c551481c5dd720026599a679aa6b9b4761f0d284e1485606824275c4009966699e6a9ae6d,
  0x880d231a1d6e0885c8009966699e6a9ae6d9c23a048d200a1309e148560620a1e02006474165e1726c04a14d7764c1c0f11c4acca880009966b2222004a1f12853071775c8009966699e6a9ae6d048d2,
  0x9b66e048d200a138521567e995c572315b56e1b03184a88270a063a09e1e64c080183c4712b32a1f0026599a6a9ae6d7d01200a1332a144721530998874009966b0601c049785dc5388000996679ae6d,
  0x9b4a234a136be1485449134a587d9c5ca097c0c6a08009942b0d0275856006172002671ec796fa1f0026599a679aa6b9b4d284e148544c12e5895e2187d94820c57fc2766de830d710026599a679aa6b,
  0x9aa6b9b613852156559814a820026599a679aa6b9b68288011048d20040284dff5e6145c8340ce156719d585571ec793161f20c8620039498726a5b30e088665b6a117806d1f2e69a0026599a679aa6b,
  0x44123480100a135e5b88507a318838559d69827950817ed9394c6c5e016475a35f0b42da7347d35376914601d45c07470c7a114d3f1c775891a580099a6d3c8f30094d406730010b3a9d1a100099666,
  0x851778541c64d965e8270e59d79c831fc8006c68701c1235251bdb3209bf304c946dfc0026599a679aa6b9b45214c1234a136ce1420a156f9bf1957c0588d674270adfca44009966699e6a9ae6da1a20,
  0x14dc15e016a451f06d1901d170755809dfb31e84758f7745c67488f78400996679acd2735e1395d6001013c8f378cc70026599a6b9b4b42e4120091ea44009966699e6a9ae6d2944d044123480184e91,
  0x79de8850390ba1564dfc0026599a6a9ae6d09d7284c2e851938569a0026599a679aa6b9b411048d20040284daf852551244a854a3a6a6e0b832a08347f220a59791ec793161f1ca0b2048868e0720c7f,
  0x26599a679aa6b9b4c534a13881b2850337f2151ac6a1496f060175e16d1986e87c4e7047f211a668e6e0a5e8a58009966699e6a9ae6d34a1385215825a59b9f029a200026599a6a9ae6da681100613,
  0x856057847630cd31f1b31de96881fb695a49b8c70026599a6a9ae6d7f29a0440184ca579e140e615651930b9fb0026599a679aa6b9b46b1a85234a135be1406017855785b6081986e9b8326987f6f620,
  0x9aa6b9b411048d2006138521567e059b971a38c566de7820760e444625611741c6e5771d2960026599a679aa6b9b57134a13852156959f7f1e10026ea39e85c4009966699e6a9ae6d2897134a136ca14,
  0x852158145b17221784009966699e6a9ae6d1d8c334e7834a13785fb850c5855a46966ea58009966699e6a9ae6da58113480184e570d29a8525879e156cc39625931bc720b96105c1c5f9fb0026599a67,
  0x855fb6760467161200790e5a9494383251b06d771560b664881b473709791c6950026599a6b9b41805c11005207ec009966699e6a9ae6d20e8334a13786140ce9a8559d884009966699e6a9ae6d34a13,
  0x8521566d9fa3a210026599a679aa6b9b47b22011048d20040284db4886146da1581e9566e0509c2ba385d8798902043a49ed3c8f33c5e39c8009966699e6a9ae6d0d033a682e048d20061349a1401c08,
  0x48d2008bc039b8151780591d2fa72002679b69531672a28009966699e6a9ae6d868d284e1b8521c856048f800996679aa6b88657048d2961af6cc555de1f070701c979a54009966699e6a9ae6d34a13,
  0x479520026599a679aa6b9b6940ce9a31e57044123480184e58851b26be156759c20c2ea71870e5259c8c99ed77158735e1b8061791c5fda4000996669ae6d0701b048024711b0227b0026599a679ae6d,
  0x728a0026599a679aa6b9b68a044123480100a13a4214885e18560566e8e950270ae5564e066c0822061e02006549600f12b3291c071771d19962c4519ded6f0431698944c00996669ae6d0601604802,
  0x9ad78044120601b5e5771c46d7f58d0d4316a28b0026599a679aa6b9b621784d200a13852158159ba3a54955b16c28ca248120c7f692091768a1d1991143f6b03764c2a878064aa90002659ac125dd7a,
  0x1187b1e4865f8889e204a48f17350643dda3cded6a835a40009966699e6a9ae6da425734a13961b2851af856559519c9b82ea1832a098781d9d150831fda520889a2c731a28a6f471235bfa6c009966a,
  0x84e908507485599644bf878360ddac768009966699e6a9ae6d298c6a5c5c17411048d20040284e433517985244060170721591578581f15a51f85a46150082e0090dc3885e4765a8a665908220a1b82f,
  0x26599a679aa6b9b653885e1220113480184e836ddb4851b61fc808559b816070a6541742a9568a7683c6b1aa105991b8746f23fa401805e9201c084828b000f33c5e343de2a4000996669aa6b9b5f0,
  0x8505c176156de8a1fe877683c6a8456646e1d1795b41744c009966699e6a9ae6d94e1934a138621444e15a6c7b1e4c5a5488a2e0795c2f0ba587c1af31a556da5449807021fb490303028a5e5901cde1,
  0x9b5daa548834a1395e14962156be070b9f0319b62a5717a02aa1e8a87c7144c009966699e6a9ae6d8848834a136d2142061566e0581c290a91331a837c05c16e3a768009966699e6a9ae6d350d284db6,
  0x9966699e6a9ae6d0bc2e7f033a6811048d20040284d57850180721547d9d8100920dfb46db6035da718f73d1cd2a4009966699e6a9ae6d1250234a439124591a477349625cf4511da0026599a679aa6b,
  0x99e6b349b5a268ca54009966699e6a9ae6d1ec7931695044123480100a1344c88851b48548181ca966e050a42a09d8887808019525803c4a92b114ca4701c47d77024561d683665b6a486ea41bc7f000,
  0x70dc876890026599a679aa6b9b6890f0123480284e39852158245da2a876c1b11d07f645996b0450ddf3878bf8e8009966699e6a9ae6d31883048d200a137ce14116158299d1705b6563a0ba8900265,
  0x9b68934a1361e14855951705d65a8a0dc366346e62e328c63a0b445a1da46c48344c00996669ae6d048024aa2f8c1648e8009966699e6a9ae6d0a81234a138ea14856086905b31883a0db1a1e8a5dc5d,
  0x81cdd71068285c0408f771913000541a5c0884009966699e6a9ae6d884123480284e148560566e95a388144c270ad936221e02006549600f12a4ac453291c071771d687665b01d2890026599a679aa6b,
  0x84cd46c9b8850681ce156f57764d951de4b070276be4c675359c8c94851c01e4d002679a2699aa6c9364e93e12942512a4009966699e6a9ae6d0529a0441234a136ce14156155de8a6706f1c82e88582,
  0xa68009966699e689aa6b9b433a68113480184e148559d670831fc800ba9c61e070e55679c1d44c82948a900e4d1524e1cc6d5e2790624f0028a1c5bf6f88d938009966699e6a9ae6da5e80048d200402,
  0xa4d1ce875e02d059ed590359e400996669ae6da2811048021c5776fc1c370dd5e068a686f6081d44df4328c24724d0026599a6b9b4032f8110051844c00996669aa6b9b58b64411048010083e0b5ed,
  0xdc3662a790026599a679aa6b9b4320ba9c9ba8234a1393454850822061581e796764e1cc6d5e1c46341838431562120026599a679aa6b9b4d284e14855a56988393400996669aa6b9b5872081104801,
  0x9b4c5a34682f05b1cc113480184cd493a141c6156f877671af9545495191621bf94c6f9e64d205c2374dc609f4074aa4621d0026599a6a9ae6d84e14855956602f1c06f5867993481875c23724e0026a,
  0x9966699e6a9ae6da58123480284e3e786147f215a2657961b26be4f84a08671a4a387a318837cdf09c287a29770721d82841a3454939956602f584362f4b54ce790026a63a7d1be8d0026599a679aa6b,
  0x674831fdb8194735f18b700160fa9686618494c99c91b0211c05cba48410784009966699e6a9ae6d3505216411048d20040284db36c95679e141f01d00e15674832a11f4d41c3251c01d2131672a5800,
  0x99a6a9ae6d19473044120040262dbd0f88d7b5bf3f14343a890026599e6b349c671cf67f000996669ae6d0b42ba681104801009ed1943e5e16405a720026599a679aa6b9b682048d20040284c2b85215,
  0x56011048010081b47e9162c3e59e12000651cdbd030009966699e6a9ae6da5e8264411048d20040284c1585272855a2221fc409cf3da895e018059791c5bf3751f2a0b9a451e4718b0303e4964f00265,
  0x1fe4f0d28a1ec8d7f1e16fd021c5cf3da895e179062120026599a679aa6b9b40c044123480100a135e214060168557984a16074e185dbf82c71a15838106d6f69147c1ba59530fa8a0026599a6a9ae6d,
  0x9ae6d9b811048d20040284e12852158159f66e8115c1805c1c5e11f14cb86c1203148846c0d4b6700ac2a319a29c8009966699e6a9ae6d0c82e95cd284e58851b26be15a185214e0b644822067267483,
  0x9aa6b9b5f07fcc034a1331803851268542f68a8a000380e9a993c009966699e6a9ae6da5c11048d20040284e148560566e8115c18071948217847c2809cc52e19f7c1f1220c60a9a2848009966699e6a,
  0x93d610711f2e4a84997a0026599a679aa6b9b5f0048d284cc600e14855a28242f49807020c0491fb5e9890dc385e5991ce8a0026599a6b9b578044120040206179a28347c9572e41b47de10026599a67,
  0x85657961b26bc5214db320881a299c5ca7d9c1a43197a0026599a679aa6b9b47b3148834a135ea145ca7d9c02a854c668a8a0026599a679aa6b9b68a78411048d20040284c330d2148559d1fc0c63d90,
  0x848009966699e6a9ae6d044d20061385215810c334de70e4356884066a930026599a679aa6b9b6571d8113480184e58851b28547c82da511a931ade7624399c8009966699e6a9ae6d8f8d284e7285212,
  0xa130601c8517847e152e194820c57a1f10ac2a0a1a56887da4c009966699e6a9ae6d9ba72044123480100a13852158159f1628115c7c1f41805c1c6d6065e11747cc514c662e11b0352da4c2b0a9a2,
  0x48635ad75156970026599a679aa6b9b69734a1390c14054d4a5214912159161691a5631e4785e795e8761dcc334e12a4db28147c9c9b31aa20650c50a1e8a04009966699e6a9ae6da04570441234801,
  0x14a8612453128a3855b36617567434135b83585f1817c0582247c0a49c0b231c408d670f97648806480e09e4009966699e6a9ae6d1d8c334c113480184de7a5e146ce151f07d68839680c7002659ac11,
  0x94c4d18db8664d617d7c0882347d180280b45c17470b25e8009966699e6a9ae6d34a13852156585f1917a1284f6bdb81da12002659ac125f0226057a0026599a679aa6b9b4c7044123480100a136be14,
  0x34900725cc3da790026599e6b34c7d34a976ce120026599a679aa6b9b4d584a7934a135ea141d8d3856976cc7d1f1a268027a4c009966699e6a9ae6d35411048d20040284daf852551244a28e1595175,
  0x5d8da6f48a5e9a80f9252c8c146d620026599a6a9ae6d950340ac27044120040290e5358a444664501c08919ef46df832a793964728a862c9180751a028e474cf23cd4d25d4f538fa5e800996679adfc,
  0x1fc83700c70026599a679aa6b9b47634cc7848d284e97851b38547c689a009d7a0026599a679aa6b9b411048d2006138521581d968485f180646be829544a28c345f1815d4161346360db305c88224dc,
  0x34a136be1495449128a3a185314a15a097517c606cc4d5f183058175d8e031d9d8487b219bd25c00996679adc43488c6e2120026599a679aa6b9b42795011048d20040284e53851198540a47cdc68da0,
  0x99a679aa6b9b48134a13852156747f20dc025c009966699e6a9ae6da74a40441234a130c82e5e9af850971244aa1a15358135d45fa5c4d6cdb81ec886f5a321a930026599a679aa6b9b6935897a04412,
  0x7190031c003d8f753cf5438002047f20dc0214009966699e689aa6b9b411048d2006138521581e52220a97f2792088125c2ba68f2a1d7541173059ef305359324b604d6701b873c85438f676d6200265,
  0x58853a699d25cc79e6209c8009966699e6b9b47b1e4d5218110480100a720311a60c1379d6d550a84393502e200026a9ae6d849a943a3b8f23d9c8009966b380115d8df5596706e120026599e6b349c9,
  0x9966699e6a9ae6d0f03e34a136ae142321568d780026599a679aa6b9b4d284db08528c8559e3c1c97310588000208816f1620026599a679aa6b9b4d284daf85215814320ba861806417e82145b362c3e,
  0x2103c68e8a0026599a679aa6b9b463048d200a1385215185628819e1ec793548809dbc824d69c1f3a28455e1c31d1833815e5701678400996669ae6d2b05815c11048010091f60c173816f5781ba2800,
  0xa24009955e570165e4001143f6aa710026599a679aa6b9b62020c7f044123480100881589b0468612b44b63e71784009966699e6a9ae6d7841234a13852156602767959204456646017c5b215ba62db0,
  0x1159917d7c35a396d888a28009966699e6a9ae6da28d284c64851b1854627847b1e48821a7166461589bc67a8909e85688d69c1795e06d0002a0f179a1400996669ae6d38011048010096c0691f5f8ac,
  0x99e689aa6b9b46d044d2006137f61492e1565a072ba524d4a9930de002669aa6d014ac160014d40b2b9900d0314d06d0026599a679aa6b9b41234a138521567d9b1b451141983782b09c16a1d9156453
]
set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x9ae6d044d284e14855a682c5118c61810de0f9e16369c0c45b2b85f6c1fd1e4af6f2915b29804e960026505cdf7de91002669aa6d2b058009fd1985f640340c5366382d784009a98a0c58c7f40099666,
  0x9ae6d310591705f7f4d284d8a632140e0468569982427a70009966699e689aa6b9b405a70123480184c5916c5c2b85f8521581e52220a96c1b8146793598b25e700fa874d5819324b378009966699e6a,
  0x9b4024c553002669b525005200026599a6b9b4110052039800994e6a4400994e5628009b4a356c009966699e6a9ae6d9b8450dc3b04412004024c95b46a2f3129d8c2318c98a62c61784009966699e6a,
  0x99a6a9ae6d84e1485592a40009a991944009a98f94000996669aa6b9b613852158599685d33002659ac110497f938009966b044125d68d002659ad670461d002659ac1157577002659ad560453100266,
  0x85215a2c009966699e6a9ae6d34a13672148559b0026599a679aa6b9b4d284d9b85215a6c00996669aa6b9b59984e15851710026599a6a9ae6d662138561465000996669aa6b9b59484e158519200265,
  0x34a9e0026599a679aa6b9b4d284da685215694009966699e6a9ae6d34a13696148563f0026599a679aa6b9b4d284da48521567c009966699e6a9ae6d34a1367e148559d0026599a679aa6b9b4d284d9d,
  0x9aa6b9b4d284e04852157f8009966b045fe7d400996669ae6d048027d5cc0026599e6b730d2a8800996679acd272ea10026599e6b728d272400996679adc934aa00026599e6b71cd2a7c00996679adc6,
  0x9b6a6a061385215986603665d5e42a64e5ea9c00996679ae95348886d2a60026b95ea5002689a66c842a40026599a679aa6b9b4d284e0985215a8c009966699e6a9ae6d34a1381614856040026599a67,
  0x7c0d682462570ad1853766437a2400a25bc570009966699e6a9ae6d97411048d20040284e5e46a14a76156787c36579572700ac2d0a8d6a8d326885c174508bc896c6301fe316ee32aa000996669aa6b,
  0x6b1bc6e86218c676618f82047222516d866aa800996669aa6b9b4ad184120098faa5590b441569380601602006479ac000270ddacaa4009966699e6a9ae6d880d284c7b1e4d521a146aa150b59e5e427,
  0xaa2891645b17e0862c792205118e075702a5e6aa0026599a679aa6b9b6aa0441234a13140518519462d8f8542711d9e5e6871797f371b66dc83a24009966699e6a9ae6d34a136c614a26152088120c7f,
  0x9aa6b9b6891e411048d20040284ea746a141645f0161562c63571625e59e9c29c3597f0026a1405114d946442ba2400996679acd26c4866a82d5e4250696fa9c009966699e6a9ae6da9cd284e148565f,
  0x9b4270d4360441234801009ed5c5b10b46118d627d6201e4d56adf038415576aa0026599a679aa6b9b59d044123480100a13aaa142b05815e1547e081ecd55fd9210a8809cd6a9ea31715c0026599a67,
  0x174628556281cad1842a664e17c15d484d905d5e0591d01938105ed10dcc0291f06d6e3617f0026599a6b9b55a0441200402059594691d1040401938574009966b04e760455a0856e384009966699e6b,
  0x9966699e6a9ae6d0116220c11048d20040284c5a2b461850e163e1557616364d885d5e5b97f0601606da44751f0180a4e0417b5cc10e9c0026599a679aa6b9b4043129b35488044123480100a136da14,
  0x2d52470a72c1185f026a700099a6b9b4d957a238892f020065497f0026599a6b56812564414e00801952aa8009966699e6a9ae6daa8d284db185215678835fc7f6902ba7062179b621489169bb38400,
  0x8521589a9c1645b1705f82079354886da073582a7fc2767a252057f7095a18c169457c1d4e10026599a679aa6b9b4e1044123480100a1395450146149519463e1594c270ad9ea1e255fd5aaa81805807,
  0x67d36854882b2078a8009aa2aa057f89628568009966699e6a9ae6d386260441234801008ac16057a262547db05fcd55681806d6f8a8009a2699b22a8ae2c8b6a48ba9c0026599a679aa6b9b41234a13,
  0x5bc4204e2a0026599a679ae6da72611f15c044123480100a298a95a0d4e17b4ac16057a242d47db05dc1b354185bd7f0026a9ae6da06609765e568009966699e6a9ae6d568d200a139c02b0b42a850d6,
  0x2b119044019e0171406245d6c2b5770026599e6b0d4365dd7134a76144526d15c0026599a679ae6d57011048d2004020d5ed0b5770622a384ac16057a251f6c01b3556f8ac0099e6ba9a9516057a20d5,
  0x8547c67a2b0006118c516f17f0026599a679aa6b9b57f044123480100a1385215678278ac7630cd31f60967da21705d3542a7c1775711f5e42546407021377c4379d971148509e22a0026599a6b9b40a,
  0x6c0d54b82d5781806d6f8ac009966699e6a9ae6da2a5f5fcd9044123480100a138aea8a16145c43e854591705f7b69a2142d1d5a35788805a395f0d65dc009966699e6a9ae6da503f97cd284ea88529b,
  0x84ded8502d8557868a8a0026a9ae6d97e8a97a5d8ac0099e6a9ae6da7261208818a47c8ad5a97e8a97a5d5dc009966699e6a9ae6d5de28044123480100a13a0625850d988e15a162264cac16057a211f,
  0x734f9a9c00a8aa1a809a8ac009966699e6a9ae6d8ae95044123480100a13a987b1e4d5222142b05815e88a2a1547ea71645c824d69c1835e4170696f578009966699e6a9ae6d0f83f0f011048d200402,
  0x9b62a044123480100a135de148559e09d5e1d8d31f5a2a8c3ca145c1762b6d0ac15e8847db50926f78400996679aa6b786a763c5018811a4079354615b28505ce05bdc215e2b0026599e6b8acd2425cf,
  0xa6e991d8c334c7d1f05c175e7678350e5a25462a7a19f3562b0026599a679aa6b9b5e18ac11048d20040279e816d0392b05747c220791802d1705d6f1488762c458c9328c62f8c22a0026599a679aa6b,
  0x9992d4ac06784009966699e6a9ae6d0569414062044d284d6e8501d8556c678616658b1143b8ca3a8c69d0026599a679aa6b9b411048d20040284e4346a1491004014c4a76159159d85a4685e47811e1,
  0x44d284d6e8501d8556c8586185d9982c370d95558c165a42a9c0c667da2221510026599e6a9ac3c34a9d785b415d2b62e51198090026599a6b9b45204412004025bc1805c1c5b51f2ed17398094ac00,
  0x24009a80910190630458ca3a8c4420026599a679aa6b9b427a8cd284c5c17614855a20a8095459f6d0c515d991083663c524ad6f4b4182fe0058c009a9e14ad8b94466664009966699e6a9ae6d14062,
  0x58cd26d07a31857a2a706669d0026599a679aa6b9b59d13050880d284e9d1e4888503ca2a1568027108009966699e6a9ae6d1d8c334c7d1f0113480184e148559e58e9979c5c174350e5a21099f7a0c5,
  0x3a9cd3194d3f16598a643b6637160e3453e238e2271e58c800a86a03a8400026a9ae6d97c621865e10a5d66400785aa0b57e0026599a6b9b41104801008b39ed1f2dc0f5f91c05c420026599e6b9b442,
  0x2fc377c538060070351c9c40099681a985706565059f1800bfa74009966699e689a66a9ae6d86a9d044123480100a1994e1895255881b11ec7931486a29aa9c57e63d99a05b4568b747c40068f0a7906,
  0x94e7186615950360d6189560a7b6200b479315ab231a24b008a48f13c1cb58c0099e6d58d5131a957c0c56a8009966699e6a9ae6d94c123480295255881b11ecc5219f06a97e0b69d97d9997a519425d,
  0xa94572dc7b31662852324ad1f856097fe190644031a18596643b4f07ce63a79c5838ea238d1389e52713e3e8fc789630005c1756322220a54508c8009966699e6a9ae6d86a32044123480100a136aa14,
  0x231630026599e6b3468334858149b158c8c6adaa0026599e6a9ae6d97c5118c610465e8825d314425b96c074d10026599a679a2699aa6b9b41405656a521a09c280d658a06a6a555a044123480100a13,
  0x9ae6d6aa5f144631865e8816f974c510a620026599a679a2699ae6da06a65692b0441234801008b79881947d65102643b6637160e238e2794ee6a8009966699e6a9ae6d6a8d284de1850360d6156ae0a,
  0x5fdb15c4831fc36aa6320026599a679aa6b9b4d284e148559e09e32825941e8c69c1aa22220a545158c009966699e6a9ae6d58c12348021645b60dff05e8a786621acc26d25f2ce5e4725d6a80099e6a,
  0x2ec460026599a679aa6b9b41394e19066350b82a0f029114461305c3480100a1395218a165085255a4814a52153ccf178616736174189458d43514822050f8ccb76f2341ba4e0d800996679ad5a34850,
  0x84e14855a28d4bb5c445691f031446002679b436314467c0bb0026599a679ae6d044d2009b015c741c28c5ba4e3ccf18d233514e80d800996679ae6d9c02e0f029314118ac36a516e5c1e11c0175b521,
  0x9ae6da05898a0113480100a2588e224a02d6221e150bf020066c55236083119c310dcd6accf7b841115696481715d7061e193c618a329231506001063ca9e70c001d07070cbb0026599a679aa6b9b4d2,
  0x5801e88d6e88a194a21810570315b0a30573c6076b4004c0436b4f1a789a26d3e5c00099a6d1143f0092a690009966699e6a9ae6d048d200a13852156882a879912fdf3115a47c0c5118009966699e6a,
  0x3041d474d76ea552aa54462532fc00996679acd26ddb114846000276515a5fd060026599a679aa6b9b45c17632044123480284d06850505fc6289a156c571894831182b70e51879cd2fc080191d549a4,
  0x10e850026599e6b118d2a0db6a48009966699e6a9ae6d1ac6a1481134801625926c443114d86adee33c460026599a679aa6b9b62ba8d945fc1104801008143188311a819c05916cd98798860df401869,
  0x35c6ca24575bdb16c219316184c17010dcd6acf233e9e3add33f8fd4f93d27e500026599e6b648d215e836da920026599a6a9ae6d5fe280440100a816222588e224a2921645b3058364817074457ddee,
  0x9b5c034a1335c7f851608543f0f1a3a48009966699e6a9ae6d5c4d2009a4a496089a2588e224a0415a417940836ddb1a250f0026599a679ae6d01a2b6757f048d20040254815a51719451e471b65a563,
  0x3ccf119e350d96e5c4e869041515ae335ad0026599a6a9ae6d6b5062fc11048010ae1e02006a15529450f1645b1d4c11a5835f18b076929416035dba954ab9511894c3f0003f5e2500026599a679aa6b,
  0x73c08019055496088e224a0f350c9f504bf002669b5a4114022c1280d8009966699e6a9ae6d86a2b986818a05d20482044d200a13052258503f88e15226224a02d87988018546c5b01fcd815e8c6ed93,
  0x4026e28c3ccf273d055054327dad0026599a679aa6b9b6a3650d284cc620e147d215828457c1ff2f6320026599a679aa6b9b45c1763234801009ad898505fe256c5b05c4831fe8c6ec3667c2b70e1e,
  0x620066b5bb318835c5b11144114e086b987a30cd3ccf23c54d118009966699e689aa6b9b5ad0544661e52048d200a13318832a6146c6151560a6044592e089328c3ccf23c54d6ec009966699e6b9b4d2,
  0xa138997f852255c5948542b87808019526916082223a32223c928105ad3cdae318cd4754d47e323a929002669b402504ed4fe320026599a679aa6b9b681366283480284e2585223856224a02d8c929,
  0x90e14912159161691a1791e040269b8f9638a661204820fc88224bf419291645b8e5836c0c6076559c25487a53119886457f6b400996669ae6d2acc104401460460026599a679aa6b9b4460441234801,
  0x189353892344009966699e6b9b4d10441200402a0695a987b31486220582dd2b47e1906440861653c0eda78ea3e1e23f00974ceb271214f80758c0022cce7509c4f0090026599a679aa6b9b69c34a13,
  0x40290db5910c521888915216d24605ce0628582dc5291d655bd1f290e48651a860d13c0f389223889454fcea10800996679aa6b9b65f18c611441134a5e60db09741d3156e10819002669b5d40053a,
  0x64009966699e6a9ae6d044123480100a13852158288c6ac357841958db51087b21888a0c582dd2b47c1a02565391d174cea245dc788f80fc003c0f33a5dc024009966699e6a9ae6da048b33811048d2,
  0x9b445314885e012008195965f2cc1697a5d4711b020f80026599a679aa6b9b415958270a02d96281a56a6044123480100aa51e4582dd2ba291f0681b8640910165861c63b4ee4f0ea4e8fc788063e1ef,
  0x3480259416390196d25f2ce5e9751c46c0858c009966699e6a9ae6d054d495828960582dc524ac11048d200402a951f34c1b8659d026186b53a4f0a2018fc6c1ef1e4fa749e23a8190026599a679aa6b,
  0x99a679aa6b9b656a50179c04596281a9819a8c11048d200402a94582dd2b1e5780fd1f068f859409100ce718ed3b9d33a88641dce6d400996679acd26d5b0144190026599a679aa6b9b445314885e012,
  0x5de11018a6d57f338e058db40026599a679aa6b9b445314c6044123480100a136d214160b74ae1547c1a8640958d6586007338e474c8668dd52493e3f0f9535dc275b5001b50657f338e03e04000265,
  0x1705b0fc123480284ea53c0f3851ad4fe152890766019221b0a085514a353c5818d1458cdce0026599a679aa6b9b4d284dce850f1855a306400996679ae9e349077203f0026599c3f064591ec8860e8a,
  0x889ce629986c282154528d43c605658d0e435e3374cf03ccf1515780026599a679aa6b9b47b220d200a135e21459615390d768dd33c4f03cd457880f24948660009966699e6a9ae6d05015958270a258,
  0x5150c0029e3add574d0c6d0009966699e6a9ae6d044d2006138521582a0210dab7b8cf7fc009966699e6a9ae6d89027a8d94048d200a137fc761e8c6851f39c215115b4204835fe0aa04593662360df4,
  0x32811048010092b478170728047d712dd0c0026599a6b9b50c048025c459a0017470d7365c019a034ac00996669ae6d3292ba50272dc525fc11048010092847e810701e35dff16680701626d0f33a0e9,
  0x35c43865ba7b5ab860596c57133c415a6278962388970734f23f8fda793e4f4eb27dd3430009966699e6a9ae6d6910c044d200613786140f03e855a36accf7b81d3628060e815c4614ac00996669ae6d,
  0x48027852a41cca3cd1c8c8430026599a6b9b48894019048027852a41cca3cd1c8c92b0026599a679aa6b9b6a304412348010082b6e21e31488020066d9521612b64a005817f14cb81991f0711e7c96f,
  0x6dc00996679acd26c5b714c3f0026599a679aa6b9b5a4044123480100a1385215828590fd8305c1d10d2b6c25595253119c43351f372031497f64c3c3c5e14a8ca3cd455349406400996669ae6d94019,
  0x7fc009966699e6b9b5710441234801008525fdb1a04d87fc1c47cb77843c0f967430009966699e6a9ae6d430123480284cc620e149c21587808019524741982200580880fc1e35c591a5ba9544695253,
  0x22008019b65485806592801605fe272e0668951f88c1c8891e4a0e435dff700e5165695c441430009966699e6a9ae6d690123480284d0c85280854176291e391ff35c7f471a33283c78419001d33c9df,
  0x8a482048d200a1332814054d44aa14471ad854d7289d3810f31304b8c9786dd0c3194b5289226cf2251945157f8ccb764e358d181129b01ec88788190026599a679aa6b9b6a304412348010082b6e21e,
  0x801602203f078d71645f6ea5511a5494da40026599a679aa6b9b552869a45e0113480184e1e852158285960c170758a0643c0fa5059dee220dc305b080c525fd93784009966699e6a9ae6da721a7862b,
  0x99a679ae6d30cd30440179e2b0026699e6b9b62b0501535294675ad28a041304b692995e0009966699e6a9ae6da721a5e0123480284e148559e8a47c204826dd0c318839c21e020065491d391e182192,
  0x8126e0a42c0a1ed850448559e8a6288961746959012238892e4c00a4a000996669ae6da50120092888a238e01c57e170019d2884b89d928a0008a22628800996669aa6b9b4a284e17852168559d00265,
  0x67616349b256a4d9847c6be82126600026599a679aa6b9b59d980d284daf85076855a28fc7d8580067682142600026599e6a9ad9d97cd2981b2986170026599a679aa6b9b69c67578044123480100a13,
  0xb4356b63d0c5906305c17ea3a0a811d8d66c29888cd505e3c8896f8ee19861343ccf03a54519800996669aa6b9b59d0ca138521565596171fd0029e3d8f54f1340026a4d0ad7f58e199ad0026599e6b,
  0x641f04683004d3701cad7c96c05e95002679ad9da515a98695355f0358138fe6fa9a88980009966699e6a9ae6d674320b811048d20040290e60912587f64595c5815e469591a01005290ac4d86d91d1f,
  0x642770c0ad63854a566f9800067660a985014594a30009966699e6a9ae6d6769534a1335a147c2153560816e8c6c4f020ea0a8905a98009966699e6a9ae6d67658a8d9f044120040295c5c1746235656,
  0x44123480100a1390e578524495a159151a91804014a491e609dc7635a8c7c078354578226f0026599a679aa6b9b59f8fcd284c88851a285677002679aa6b676940a82fa307634ea367e3f1705d3547c,
  0x9966699e6a9ae6d674491281104a13a8e14358c6855972944d7c175051510026599e6b9b59d85c1134a5e97681981af1d8d3a8d9f188643556b05551a30006745014594980009966699e6a9ae6d67658,
  0x4c1ad0026a676a39dc5d0bd89982957f40099a6a9b4320b9fd0086d160ac0f9360b5ad0c5906258c17c660026599e6a9ae6d6762409c281981134a6fa31516bc7634ea367e3f138a63167a5ac1565c00,
  0x69a0b354841456d700dfa5800674dea598c0026a1b4580f9906305f7f4009a98961c58198009966699e6a9ae6da719d198d284dfd8507635a157c0d5821a115c5b8a4831e0a26c62598281626232be22,
  0x5d6c4bc00999304bc08164009966699e6a9ae6da719da058934a132be144c21588a0688e29894a2630009966699e6a9ae6d6742e044d20061319a147f6154cd8c81c5c1645b2b85f1d8c334c7d461b8,
  0x7cd36894d602aa34c05088a9588d596b4009966699e6a9ae6d675ad0ac11048d200a130d033852968558c1662688a2588d72356086845716d905c60a1745a2bc5118c741fc832024e700222c11d47813,
  0x9966699e6a9ae6d67658044123480100a1390e578524495a159151a91804014a491d2f9b8290b1ed1118c6b6260cc2b8945988a235c8d58205716d33a54009966699e6a9ae6d674c4a50a41981200a26,
  0xc0205a5ec058074797c2d69a0026599a679aa6b9b69c6766e0c82e044123480100a1385a14a05b285629935931f1af9568614c52a0a541265328991a6a250b6237b6220f92e2d13244c21079644bc00,
  0x44123480100aa39dd9f4682f0a8c535059a56222c6816ca238a625289f40026599a679aa6b9b59d7c270044123480100a13314048519f46a151da08685af20e60a1e816205414d94604bd071f4365a6,
  0x8b14680469a606bc7634ea35ac62a6800996679aa6b9b69c67681648d26ca2928a2588e22a6a7761c763586a6be706527d151a60002f0a859a68009ac140569a2c4009966699e6a9ae6da719d31805,
  0x220c4029ad6cd30a5e22a06239e8009966699e6a9ae6da719d28a2634a138a61481a15a6800996679ae6d6769a044d2545af1d8d3a8e3f67c4e298c59e96b055f40026599a679ae6d675f40441234801,
  0x5adf30567a0026599a679a26a9ae6da6811048d20040284e258527a854c6015a246a52054a95a24b0724c8e12e88e226b4009966699e6a9ae6d67411048d20040284df34da143581504e1567da2468c5,
  0x84da0852156b4009946a1ad6d5bc177d000996679ad9d1406418811349af5c4d31856e5b01d1b0009a98861d891b12f0026599a679ae6d6752f0441234801009f40a42c7b4446b5516bc7634ea3138a6,
  0xa26546059117e530717c62c160f9ef020ab4658d0026599a679aa6b9b59d9b832044d21b1af1d8c334dad6cda5184637d16c4cd8d05c5f46407439c942aa01fc80701680026599a679aa6b9b47c1f4d2,
  0x48d2634c56e168a1c51a1a89605b36446017db66b57c9e4da20621428009966699e6b9b59d0c8a5044d2005af30cd36b5b3184631a96c4cc1d2f1185a000996669aa6b9b59d5a011048019568714686,
  0x99a679a26a9ae6d6758d044123480184c151b21442a151d9af14686a26876445f81d815f18b94a4b0583e2a5ef930c14d5680026599a6b9b59d5e8110480100a724680463400996679aa6b9b59d0506c,
  0x1b07514686a26876cc6017e076057c6b48836a7970081884009966699e6a9ae6d67604a8c1234a130cdaf8507734dad855b3184637d19681c5f1f90a6e0736057c6f4da1d40099c7987dbf1d50a00265,
  0x3f13ea80009966699e6b9b6a034801008f23cdd0441433b14825568001683d93e3b2a0002669b5c900539441680026599a679aa6b9b59d4bc11048d20040284e43852448564591a475a0c60151a05015,
  0x9cc88225fc441d2754f6271d750c003e89275d100026599a679ae6d6746a1486b0441234801009af1d87730cd36b5f45bda51b8170707f361bd45d1f460b401cc92e91d54d6e139b831568390e752cf3,
  0x3fdd20026599a6b9b53e04412004023d9393e88f7b54b3f2a00026599a679aa6b9b59da8011048d20040284db35c6146b4d920881855af954491285356e5480e53060164757c2d0b64d5180f8d8599a3,
  0x9aa6b9b59d0441234801009af1dcd36b5b36946a1adf41fcd8201b85bc6e6f5181e4c587c17070c945e1d47c072d1535a0e7a80f23cd4b23d0b78c7e9009079242905d2459147e585002659ac1161586,
  0x5015a5143044123480184cc600ca685185856551485312a5482e536b4d92088180c180597c195b83161f2211968c070207f45c6e7fdb45a000404f2759ff002669b58aa44017fd4e23c6e0026599a67,
  0x850d522215465a301c080287f361171b91f461ffa78c93d8f74f1cd3b8ef5196b0026599a679ae6d675a5044d2004d820db31a8521adaf30cd34616b02c4e45db805cd55bd430026599a679aa6b9b59d,
  0x5a11a0100550dad36482205af9545214e861255b12a5480d7594c180584d5ad7335883475a32d0b62208947d353743e59a737f291441db754f6271d71b8009966699e6a9ae6d67411048d20040284db8,
  0x80c110058205c1d08119460082c91b5ac009966699e6a9ae6d1ec8834a136f61421a1568d430026599e6b67451349af1daa31d4270e62b5a0009966699e6a9ae6d67681044123480100a136ca1485593,
  0x9cc00401045016b002659ae030456b60d82135ea0026599a6b9b417074200441200402460b2470087a96b0026599a679aa6b9b59d048d284db88504d296155ac5381d81369bd7008a2d000996669ae6d,
  0x402461ef7e0b20fa0c8f63c8ee7303a917f16b400ea3312e514f344000994e46293a3c949a44009966699e6a9ae6d676864382e1405315811048d20040284c5f5adc646a14056156057c81cda391d1,
  0x77cc65a0009966699e6a9ae6d67414056941b011048d2006135a2145c5b38545f181ad6be5556c4a951435f253058b47a8c614e07604dc070da6f48a4411760c072951983000996669aa6b9b41d11811,
  0x135430581e6e118358b202d170817614c4681d817bdf8368cc6f52e229687f279410f2400f35194d25a482794a9264a79a114561038d4e0026599a679b59d9b8543918a0057874c2e41282538fa3ed4f,
  0x5b0140541d1d56e1926c0026599a6a9ae6d675921aa1364e14856690026599a679a2699aa6b9b26d6742e9ba21044123480100a131ba14832154697a010056be939568656c49128519505fa35b394d73,
  0x40284c4d13ca5125518528d85414054d4819938148214c650cdbf6f97c2341668df1020cd7c91f0706e0026599a6a9ae6d6745114a1364e14856210026599e6b67411349af1d8d36b5b39a46318697,
  0x4601e4cc00996669aa6b9b59d295714cc11048010082c7b52e1119054cb989c0028a27814009966699e6a9ae6d31488044d20061316614855a068cd8325184bc009966699e6a9ae6d675924bc11048d2,
  0xe18869716468965252410f24001200a19119812a54092cea9314d4b8f372000996679ae9f349c8444cd0026599a679aa6b9b69c6752f044123480184e14855a1822298162588e221662717c732f17c,
  0x9b04d13cd4a35330026599a679a26a9ae6d67414056945c8123480284e434ce14910a728e1591459918c591e08686271cc681817c2141e335a3722520b0a94b8a89318192d940026599a689aa6b9b59d,
  0x5c411048d20040284c2c0a2388515f06215070256591a15cc45e9766bc535d4009966b1284d044125d52f0026599a679aa6b9b69c67433354c5220d284d72166144be2285623682258a4a28a20556d92,
  0x695b21fcd86f56e1a06e0026599a679aa6b9b69c6766c044123480100a1395621852546ce1594dad1b93314208685948a51a8140489459888a788d755c8731a0b25cd1808c2c0026599a679aa6b9b59d,
  0x918a52f2477d4a13dcf23ed391dc009966699e6a9ae6d6742a0bc113480184daf850761dcc334e151ba971846c18c145b1f4075b64616e1f8b242859820bc4cc00996679ad9da05921d0701aa78044d2,
  0x45c07549537e0101de9f718f73d5df7549f3ec0099a6d3ccf23c402534770026599a679aa6b9b5a534a4320cd891077914c356e4691ca13dcf2719f50026599a6a9ae6d0a82f0440190d18910c991459,
  0x4e23c8f4fb0026599a6a9ae6d164110480190ca52f644625889146f1524691cfb1a0bc5f118078770026599a679aa6b9b59d01070a54113480184d33850517d615a3c82828d82147f235182d5ae8f63c,
  0x99a679aa6b9b59d350170ac27884551446819cf23480284d28a18a173e140cc2fa55128560a6c8826f88d6b9bf4110d77cf551141020f3730770026599a6a9ae6d1dc110062288e25288a57c80702117,
  0x7e2251a0162897c124bd0026599a679aa6b9b59d294bd038bc05c1da560253a558845514a81a387034a1390d88a3c6f952149105494e15915f582a46208851fe476f8772369f719ae434f574c6700265,
  0xa364e87c14056948d01c7d6339e0d9204826f8bd00d5b2aa9a62225150ab88df8888161657c474b53ec009966699e6a9ae6d674fb1c011048d2006138edf5851178541d46067165f2888c93280888e0a,
  0x3c504530eb3b940288009966699e6a9ae6d674591cc1234a1388a1488e158960b28a054bc49818155f0ca0581e7e203119330026599a679aa6b9b69c67533048d200a5515452145b29528164a2994c70,
  0x99a679aa6b9b69c6768164868044123480100a431cdb2912291f0d9915af91a55952534cc042f0a546a9a622470562514c5488d815f2228d01c0581e8cc46461f700c07398a2718f73a8eb530f2000f2,
  0x315721642107a2260e2305c1d895f246a260200a014a47c51f4741b2c16a5f04a6bc009966699e6a9ae6d67464044123480184daf850c334c7c855a1354c55c8592c9180841e5f0735b41d5a93300265
]
set_option maxRecDepth 100000 in
private def cert2 : List Nat := [
  0x1ca23982a0026599a679aa6b9b59d2c82a0bcd284c59850c52f21582027002659ac276bc125c873050235cc1e000210781f5ec270026599a679aa6b9b59d0ac3409d92044123480100a1385215820d5,
  0x4a197a5411048d20040284e439ea149102b0d0338564553a460b2350a4fb82d713c8601902717d3307a55952534600330d5b29e8791d91a2459118c5012086851a21414054cd5c97c60416072347de33,
  0x1344e60c6b0026599a679ae6d674c41486b044017f8d38ac3e669fa05d1701d27488b60a800674c45c69014a1a0026a4a21a0a8c40026599a679ae6d310d40441200402469280026599a679aa6b9b59d,
  0x996679aa6b9b59d4a0d2610ba398cf041bf484c56e04e1c58954800996669ae6d5481606c110480100a1d47c3e03deb66800996669aa6b9b4c45613104401060170f9185d9172e81405407609222d98b,
  0x409cf3d8fc8c8d40026599e6b9b52831488349eba11d63ddc6744e433c0099a6d4a00f404e8008cf758983dd3f76cfc281477ac00404e8758f75009803c0099a6a9ae6d310078ee3c48a3d0f9a913800,
  0x23c009966699e6b9b4c522011048010080f468cf3d8eb4f139002669b528a78010093923c92504914e8074eccf0026599a679aa6b9b59d4a0c4489cc044123480290c3e47a4459e4533e466e04991dfc,
  0x7ac1033d0e35000996679aa6b674c404cd30581b049fe8743e62c491297c668009966699e6a9ae6d675282d8d200a4366a445da45052949195205c4e350084e5b82f84991d897f0b9405025352e73cfc,
  0xa437ae44022454e6466e0be1264762d897f03e2e501409ed535cf3f1cc0026599a679aa6b9b59d4a0c405d22048d200a437303e47a446a645352466e04991dfc409cf3d8fc8c9eb002679b4c522139,
  0x6a4e84090e73d3f3f0d40026599a679aa6b9b5283102e9b8521e48850e4303c4a9118b9143e919a991d34478009aa6b9b4c48ee3c8f5a90f9a7534009966699e6a9ae6d6752813a219ba860441234801,
  0x6fe941358b91c3e7f1ed59d013a2378da348cd453f1cf3dc9876d402800851c8f0026599a679aa6b9b59d4a0c423d9a5d811048d20040290c14a5244549cc9154d0180e9191e6e0492f98b91c3e7f1ed,
  0x601c5d82a0026599a679ae6d675283102a348016cdad36482205fea2c5320c7f3606b04c8f49d250f9a87d8d0350009966699e6a9ae6d4a0c9044123480100a43352441ccbc1a00c915436688d91976,
  0xa1a210f9b28524488d87231b37b4d8856458882a365674c646688dd91c885da9ea50e84093f73cfc350009966699e6b9b59d4a0c40d011048d200402350c3861fea2e2114ca856cd86cd1f8f8d986558,
  0x3102a34a1390e4d852446b48220615915fea2e4614e821fc83125a291c89221fc409cf3d8d40c5a76a43e61c009966699e6a9ae6d675283126ea6989812811c5fe6a011048d20040284e438942e0c9bf,
  0x91e238893001c082e5fb47d5806d7639a9403e9e3dcea759870026599a6a9ae6d674c49b8110480100a135e2140b83285593869879605c95e56468a419834936826b5fe0a8009966699e6a9ae6d67528,
  0x9966699e6a9ae6d675283126934a138521564c6515e6c6cc536b4d9670c522187545a2620c69d0660026599a679aa6b9b528310340cc53a2c7b22086204110480100a4320cd86f64412a45a698991a25,
  0x61d51a6989896238893001c087ed5704df0318c0a8d8c0026599a6a9ae6d9604b044120040295e56468046328d0026599a679aa6b9b59d4a0c434a136ce141a8701d215a361f938140719c55cd39a400,
  0x9aa6b9b59d4a0c40cc81044d290e8b9107f20cd8915b69185412647a6989622251c43d88e1f6a2221cd3001c08300d07ed5704d216001b5da9476a9e3dcea758650026699e6a9ae6d674c49a4651a99b,
  0x7f99b1ecd531488630bb1958854430a6a2588e22165300f44801c0869dfb35d663000099a679aa6b9b59d4a0c4a2e81a6cd5314830aaa3a3551a6989896238893001c08301fb7c15704d880026599a67,
  0x1122362622176a36e4701d24e19847164044681407157828009966699e6a9ae6d674c4044123480100a1385215828d85611805c1c45d1a02c660026599a679aa6b9b59d310660482fa36691f0d920881,
  0x31121348ba60c64172816ca5d82a5e81a177f8490a80099cc41da2b1f0390ea3f818009966699e6a9ae6da719d4a0c4044123480100a138521581a290a992301788129b15c5b12e281d8c334e2b1f225,
  0x3acf634a57561a57414f960d300db37f93c14621a05b2890e82022377e2224146138002e84e60c2a0026599a6b9b5280a8120094d4750e64903a79d1391c9002654a1c9391d964800996679ae6d67528,
  0x1c92601c087ee0172400996669ae6d67528a18b604412004020a9c901410468e63ad3433d8a3d93c13800996679ad283a1033484e729d9500903ac00996679aa6b9b59d4a0c47ee560742e0ca6e0d0f7,
  0x398eb7f18a391d3724009966699e6b9b59d4a0c47265d04802a8e5e358c620e177ce8b54445494009966699e6b9b59d4a0c40e43b0441234801495e7a2c131fc83201816e01b1ec79354c587dc16a44e,
  0x9ae6d6752834a136ce1414a153ac340bd9549400996669ae6d6752831125044120044d296694be1f9b82e0ca8605694a0a8b1a0391fc83360807017c79dee2e81672406041234399233d033ac0099528,
  0x7ad214e40039939604009966699e6a9ae6d675283101234a13605b68501b22488855a8671b80fa86134a54bda91a1bea517c7008d2e9bf304eb39934628e4344e8001043a140518f63ac009966699e6a,
  0x6e07b354c5221c1234b649807021fb804b947c1b5d8e6a500f33e843ddd64e4009966b4a02e0456706d395da94234004a073135be6fc8d0a8009966699e6b9b59d4a02e0c8d26e0c550cb60a98102010,
  0x6891a0b80467de8356170026599e6b9b59d4a0c481217349b2819fe1244a28d25364822064f4e6825442e360009966699e6b9b59d4a0c40e4340ec11048d20040279d20a2c131fc83360e8148538682a,
  0x481262b8af642820026599a6a9ae6d674c40126e0b832a1a1c960ae044011721b85e820e5207ba1807c218667f8fc009966699e6a9ae6d3107630cd38ac11048d20040284c390ea145e23f856a51f656,
  0x7fa9ba965646804014a49863e8fd9b1f4d57c0d604ea31505c1743b0dd37554ad05d8e55c480bc784d8ac868009a9900bc788686d0e83b0026b9b59d310340ec397fa82862194c41f0867f1f4009a8c4,
  0xca0aa0400996679ad9d4a0c486a8134850146866cc6017c7c25e0a002679ad9d4a0c486a907f97a190768181405475a04009966699e6a9ae6d67528312818295a04412004029762497a23888d896217,
  0x4a0c43662366c11048d200402888d54c007020b97ed1f55c1b5d8e6a500f718f73a9d66f8004a21a6f5be17a060026599e6b675283121a7fa04044d234e061f26c6cc2fa5c6118c145b15705e0a0002e,
  0x700008686017dc07a40099e6b9b59d310330c99ba8cd5358c67c1be0026599a679aa6b9b59d3121aa2cd290c7f20db691206a8c539144a0d24691d906f9617a4c929d2701c087ecd90026599a679ae6d,
  0x7a00099e6b9b4c4354c57a17a002679ad9d4a21a9b82e0c8768597a1b039050151d69c0026599e6a9ae6da719d4a0c486a29a04d28160a140516cc7c2088166c7b354c5221bea2c7f20de95c64f894d9,
  0x58da3911f938cc14d82628cb489ad01c083d93a4015024dde33c00996669b528868cf31c0239141508996b4003122b6b439a70009966699e6a9ae6d674c47f8d284c7630cd38ae14a72155e99f68439,
  0x99a679aa6b9b59d4a21a9e411048d290db8910739158b33e460fa474bc4d0557c058da9396714c1d609c1001e97048a62c00996669aa6b9b5283121a9b8519e5a8044120040262ca34bc4d29415a517c,
  0x9164691c4a28d7c058e4710da47ccc32cdb8743e488070200a399ad628f7524cf0026599e6b675283121a146066a0d26cc8a0f9d36a4cf40104761dd3d9c400128711bf135d30012874dd13d4cf00265,
  0x14cd5218d290c4a1cde99124591a4731c893dd837361237cea8758d0026599a6b9b528868155e011048010091a0b805634890026599a679aa6b9b5283121a22089704110480100a439e47a358c623244,
  0x9158d918d691d839c81707558875ee9ecb26e0009966699e6a9ae6d675283121a63411048d2006439e5b8910739158b91a4728d2f295e748014054b25f27b36d6750c009966699e6a9ae6d4a0c486943,
  0x28c2a74d7c79d2022816390b26f4db8741a0897660e949ec1c6280e470070213a525003dc98502160026599a679aa6b9b59d4a0c486a168ad78145c017c7b354c5218113480190c346ce060324433c4a,
  0x1cc649aa30d143002679ae6d30cd35e8cf0026599a679aa6b9b59d4a0c48682e0ca6ea1a60044123480100a1390e5f1805fa703485244a2ccf8564581da09185397839975431e8d63188c6e27991c4a,
  0x7a09e39011048d20040284c5031db3852163a89b8559b47cc522207404a84f92401d540026599a679aa6b9b59d4a0c4868e08ae6e044123480100a137fa9b66d54850503148804c1a8560747ca8490c8,
  0x3121a8ac9760e9927811048d20040284dfe37ce08521d5597d854e9391c731c883aa07468538486d2910b0026b3124f0e14322dd442d545f5740551f0026599a679aa6b9b59d4a0c4868165da2b811c0,
  0x9966699e6a9ae6d675283121a33c34a2c7b1e4d52208634a1390e066da149104a15a159164691cc73ddcd3d10126da00e51f5c46017c0c7a48b7510b054138495761018278009966699e6a9ae6d67528,
  0x35614855a03d2a14210122da80f45988a23585600602f0026699e6d674c48682f0b9fe66cc5780f56a5a70f435164a74912601d010026599a679aa6b9b59d312a334a130ce1427a15671a18ac391e400,
  0x7c9ee5f4c70bc082c8169791b9764f0026599e6a9ae6d675283121a93dc07a19b34a605c5b33dc3927860031a9319838f4f505e3c7ca018ecb953d4c2688b0026599a679aa6b9b4c486a2666cd284e25,
  0x26599e6a9ae6d675285f4d20597695a579665a96e0d83ce297c009966699e6a9ae6d675283121a8ae04701e81805f1e4110064397d9b6f47a3188c910c52204a1ce7e7c1bf915830d24605cdf38247,
  0x6ce4485879914761e8d631a4666c7b354c5221be7c28b0d08c21a06128568fa476fcc71782f0e65c97d7d3d2a14210193ce09d4c88661881c009966699e6a9ae6d674d284e148560722e4f5c43850d7d,
  0xba1433e15686680026599a679aa6b9b59d4a0c486a07014a47fa43960769a24485e90914648e646a8ccf91c349ba960c8000cc3233d9f9a0009966699e689aa6b9b59d4a0c486a04701e834a4314051,
  0x6e6149a215a723967286220009966699e6a9ae6d675283121a81c88044123480100a13961b6852a516215959904686017cae2b09731cf7734f4681350e69c0026599a679aa6b9b4c48ac7ca70d284c39,
  0x3542e0019d4a21a81c2e379fd7c000996679aa6b9b4c486a079b99b355f00d2a3640af499f2860a705e194c27c180009961a81c6016d8305df2804afa8c009966699e6a9ae6d674c481ea334a130d033,
  0x5e0c334e2b5b26e1101755dfa0511a010af49a430026599a679aa6b9b59d3121a81c11048d20040284e4396214912a58564595a4646804014a40ca47140518708886c7635a7e182605c60b0d1f066ea3,
  0x48d20040284e585e07630cd38ae178526e5e8448563967e0867a9012c7c11e266e625174627e81805d6c45c072b51a05160556231062254c610026599a679ae6d674c486a070b9fe184630441200402,
  0x26599e6b675283121a0b86134a9b140511da996e6660026599a679aa6b9b59d4a0c486a070b9fe90c11
]

private def cert : List Nat := cert0 ++ cert1 ++ cert2

end Cert_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro a hF hC
  exact Cert_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1.refute 10 10 1023 63 764 86 0x1ff00002ad480000a952000000148000000000000000000000ab520000001480000000000000000000000000000000d4800000052000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035200002ad4800000312000dabd4800000352000000d480000035200000000000000700000000000000000000000100060000000040000ff00c3a010180400000000000000000000000000000100000fff402140180000000000000000100000000000000000000000000008371774bf7ff00000000000000000000000000000048530681c7ff0008110481cfff00000000008fe4f7f03000000000000fd7fbff300000098ffdffd00000000000000000000f2bfbeee000000da6fdff800000064aa20d00000000000010400040000000000000000004067003d8e6e00000020000000000002930100879e00000000000000000000000400718798000000000200008020006e4e20000370000000000010006000460e600003663e06e6f39ee037000000000000002200a405bfae0000000000001000a0cf7b800e01ec9fffffffff01fcbf31ffffff0000200d33830e943720090283089437 _ _ Cert_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1.cert (by decide +kernel) a hF hC
