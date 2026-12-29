import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1

-- Step RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2: refuted by CDCL resolution certificate.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H1.lean
-- Credit: @para1lel

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2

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
0xc1f0836d074266d1c10841b640070358a5e434061bddb800d9f68dac0100804cf73ecff40d07425d4105d003a2a880576d00367da369dac01008043ab3dcfb3fd0341d0975041743a0c3344cb96b6c,
0xcff40d07425d412040115d00305f6f07c20dbb6d6e5b20741b085c16402b01d8adb800d9f68dac0100804cf73ecff40d07425d411a1dad0776f00367da36b004020133dcfb3fd0341d09750481004574,
0xd07425d4105d0035e71b0576fc577100367da36b004020133dcfb3fd0341d09750417400d7a6400b0cd8ddc000d9f68dac0100804cf73ecff40d07425d4111d0641d9cadbc00d9f68dac0100804cf73e,
0xdac0100804cf73ecff40d07425d41204011ad07c1ede9675921705f151d97446bdcc007fe04818a3dc800d9f68dac0100804cf73ecff40d07425d4121f088229d622800d9f68dac0100804cf73ecff40,
0x3ab3dcfb3fd0341d0975041743a0e9304bf3025c30000d9f68dac0100804cf73ecff40d07425d412044781e87b76ac265c5eb0800d9f68dac0100804cf73ecff40d07425d4112087e215d9dd000d9f68,
0xd097504810200731b19d73c7bde000d9f68dac0100804cf73ecff40d07425d41017c6d70f77002b5aa473dd800d9f68dac0100804cf73ecff40d07425d4105d0035e1770577500367da369dac0100804,
0xbe8b8be800d9cd233edb8acfdde400d9f68dac0100804cf73ecff40d07425d412040115d0035d817db818c56a967415a484d0e5b5ae41915c6a7a5941845d762b900367da36b004020133dcfb3fd0341,
0xc2f085695a00367da76b3aa0634d0750f24360e45164550c00d9f6a588f39bd4300367da36b004020133dcfb3fd0341d097504811302c4de60634d073f62b8b4ae27dfbbe9435163fbe13b27c00be6ee,
0x4810046c46a83156800d9f68da76b00402010eacf73ecff40d07425d41204011058183a4c00e2ca6cda6064440971d626c46a82027d43348cfb6ccc41cfd99d68569454e30227c00dab6b302f135cdd,
0x48100457400c16063785d979a65d70345e1745c5f17a302f8dd84d0e5b5b11aa56820b68cf81a0441ef8002dbb6907b6800d9f6b0103827d5a1304e62af800367da36b004020133dcfb3fd0341d0975,
0x55b1be98add837be000d9f68dac0100804cf73ecff40d07425d4110a428706fa00367da36b004020133dcfb3fd0341d097504176be01b055b10e039ddaf800367da36b004020133dcfb3fd0341d0975,
0xd07425d412040115d003db71a09c631d5baa582517ac4c2000d9f68dac0100804cf73ecff40d07425d4120403713c446cb0200367da36b004020133dcfb3fd0341d09750417400d7666c63be36dc681b,
0x71863de800d9f68dac0100804cf73ecff40d07425d4100457400db5084337a3761645a14d95de400d9f68dac0100804cf73ecff40d07425d410045f71999a72057dd800d9f68dac0100804cf73ecff40,
0xb15d81c77b00367dac04de189c0a93c728fc22c812c4cde70800367da36b004020133dcfb3fd0341d09750481005708de85e175d6740631631407de879c4bc2000d9f68dac0100b3dcfb3fd0341d0a96,
0xd0341d0975040115d00305818de2f803c0c6257c30302c2019c769e18f7b06d79deb1a75c5e0e44d174716a95ab681f33e0681107be000d9f68dac0100804cf73ecff40d07425d41204702b21c71305e,
0xdac0100804cf73ecff40d07425d412040115d00312e8da48310e5b4de800d9f68dac0100804cf73ecff40d07425d4120417400c6919dd8a645dc2000b68cfb8ee141eda00367da36b004020133dcfb3f,
0xd07425d4105d003055790376e13429db76d00367da36b004020133dcfb3fd0341d0975040115d003deb7bdba9279c3915c59adf6e00367da36b004020133dcfb3fd0341d0975040280d9a6dec00d9f68,
0xc56a96776dc097f626fa0a02903c195d97b0540b5e40ddeab9ae400d9f68dac0100804cf73ecff40d07425d41205818c576d5dac871c0f0304b17aa8a4c5d065d8db400d9f68dac0100804cf73ecff40,
0xdac0100804cf73ecff40d07425d51b4711345705c1400d9f68dac0100804cf73ecff40d07425d410c098903d760541b6c4350e370be000d9f68dac0100804cf73ecff40d07425d4105d00305818de2f8,
0x367da369dac0100804cf73ecff40d07425d51b0417400ce8ac102412de2be0e8849428209310a59525d2ef05483224290f8ccbb00367da36b004020133dcfb3fd0341d097548171c452000367da369,
0x367da369dac0100804cf73ecff40d07425d412040115d0033a0160600506efa70427b107114c75741e808422ac06aab42ec5120409042eede2be0e2721b868ab310979525d59571002e287e1d29520,
0x17711b88c4341063565cb70acdb513457239dd5f4a32182400bc6f95036d00367da369dac0100804cf73ecff40d07425d51b47102412ddb725224b1100367da36b00402cf73ecff40d0742128316ae09,
0x5fac40845c14dd8740191b2fa7a17e00367da369dac01008043ab3dcfb3fd0341d09750491b040115d0033a016ae4e93011c1781506f15a228f6c6fa1cc0f5c44c0941d7a05358dd115c58ac2096e2bf,
0xae7020f191c8400d9f68dac0100804cf73ecff40d07425d411b202d0fdaeae400d9f68dac0100804cf73ecff40d07425d412040115d00305818ae40501d7c03b1b5e69a17af88257603d8914046131b4,
0xd0341d0975041743a0e93007a165d01a92030cd132e5c868cfdb800d9f68dac0100804cf73ecff40d07425d4105d003c083b0f0406ad900b40dc6dab00367da36b004020133dcfb3fd0341d097603c0c,
0x18de7654576ac00d9f68dac0100804cf73ecff40d07425d412040115d00303ab51a779ac987db82cb118209f6e00367da36b00402cf73ecff40d074218469a586900367da369dac01008043ab3dcfb3f,
0x5d4105d00305818c871b035abdee8d0b29206e936db706ac00d9f68dac0100804cf73ecff40d07425d4100457400c16061abc871b0357c5e80ead71d03c19a4ecadb83e0eac06ec5d05713a59c3a5c1d,
0x221d068c6ea4c00d9f68dac0100804cf73ecff40d07425d411058185fa8dc6dab037785f00e6ac00d9f68dac0100804cf73ecff40d07425d4110b43d0fdada3400d9f68dac0100804cf73ecff40d0742,
0xb1053b4acd3fb2100367da36b004020133dcfb3fd0341d0975040115d0030357c03aa91c877741a31baa900367da36b004020133dcfb3fd0341d0975040115d00305818c6c0d5f31803b7bc7419b287c,
0x5d003058186ae93a36a95e69a06c156c68fc540f1c8777419f7246e02da301d8ac744c140460858e30321b1853b4ad13f8d3332117ee1a281c900367da36b004020133dcfb3fd0341d0975048111a466,
0xd07425d41204011058186ae93a340f031895f29c13050118c06d02184469c86c784400d9f68dac0100804cf73ecff40d07425d410aa1a41c86e7421100367da36b004020133dcfb3fd0341d097504011,
0xdac0100804cf73ecff40d07425d416c758a06702132b5de40fc71c900367da36b004020133dcfb3fd0341d09750417400c16061abaa579a6a115d9c9c0af8628076ac00d9f68dac0100804cf73ecff40,
0x367da36b004020133dcfb3fd0341d097504810045c96d1715dac503c53625e80857100367da36b004020133dcfb3fd0341d09750417400e9c0141506e8fc568803c635c5a3680611a9d35c400d9f68,
0x4020133dcfb3fd0341d09750481004718a704a845e8a4db45c4216f9890b80b6bb755c400d9f6b004041301d5fe9300367da36b004020133dcfb3fd0341d0975048100457400c5315855745a315e11,
0xcff40d07425d4120457c5e8e9300085c40e629c913050119be5c400d9f68dac0100804cf73ecff40d07425d4100457400d7a5e69abe1715fa8f5d80f6244c119bf5c4000541bdd68f02e8f00367da36b,
0xd0975040115d0035c40601c0d5d99bad579a681506f026c6b261c350e02e0c5c1608255f86117ac3a4c00d9f68dac0100804cf73ecff40d07425d412aeebf18c787e17e00367da369dac0100804cf73e,
0xcf73ecff40d07425d4105d0036444aa72a8016a219b1c6901c1a878b259f0d4637a9ea00367da36b004020133dcfb3fd0341d097504b1d61c1c0bb1c1a466b06a800367da36b004020133dcfb3fd0341,
0x5e5ea7a800d9f68dac0100804cf73ecff40d07425d4120444c140466fa9c00367da36b004020133dcfb3fd0341d0975048100457400d91129ea179f0b1c1cc705d67c631d5cb7a800d9f68dac0100804,
0x7d025a1c2ea26c101466662a200367da36b004020133dcfb3fd0341d0975048100444a6f9b40b8356ba9300367da36b004020133dcfb3fd0341d0975040115d003a4c1605d7671c0f0317ca718902809,
0x5d9c703d89647250244aa4ea21845e1531c6901cc75b801726a242ea1c1d78329caa8900367da36b0073dcfb3fa2717074251e1e3a2400d9f68dac0100804cf73ecff40d07425d41204174b1c1cc705d,
0xda76b004020133dcfb3fd0341d097546d1c44d1544681a040098e6153e6300367da369dac0100804cf73ecff40d07425d4105d0e828094952a200367da36b004020133dcfb3fd0341d0975048105d29c,
0x250a52b2539a16894c00d9f68da76b004020133dcfb3fd0341d0975041743a263978ebaa000d9f68da76b004020133dcfb3fd0341d0975041743a11ca8a635a0eb9794fa06f95013d4ea80a0400d9f68,
0xda76b00402010eacf73ecff40d07425d412040115d0033a29c470170541b6c5b76e02ec528761d860742501435a33757a056590557c2bf1c5da19878c719558f11b8906310d5406dc3d5fc31681546a8,
0xa259e17ac1ae06aaa00018c557828900367da36b004020133dcfb3fd0341d097504810045747aa9ca068905c1506e536dc2e61e8e0140edd69a022a11745cb1a5300367dac020104a0c586a0400d9f68,
0x804cf73ecff40d07425d412040115d0037aa9ca06535e005ac9876282e6f9b7700130917671c0f02591aa05c1e1db94c00d9f68dac0100804cf73ecff40d07425d412040115d0036faab660256a035,
0x367da36b004020133dcfb3fd0341d09750445d172c6aa000074255f861178547986100367da36b004020133dcfb3fd0341d0975048105d003a7253018070357661d790542e0c5b794c00d9f68dac01,
0x804cf73ecff40d07425d4120445414ec4aa400d9f68dac0100804cf73ecff40d07425d412040115d00394c166c00601c0d66eb57269ac08380d6b261d820b861aa2a1740081aa9402eac18c67af061,
0xab2b01ab1700367da36b004020133dcfb3fd0341d0975040115d003c72bcb180f1d6adac06ac5c00c08217a2f800367da36b004020133dcfb3fd0341d09750417400d866401f0e1e8b0c00d9f68dac01,
0x367da36b004020133dcfb3fd0341d0975048100457494c166c061aa1d0aa6f8b0c357a022c5c05726b503c09a52a1029c900367da36b004020133dcfb3fd0341d0975048100457400f171a5f0b1075,
0x6431800367da36b004020133dcfb3fd0341d0975048100457400db0c5f1caf2c603c75ad5950146a64f1700367da36b004020133dcfb3fd0341d0975048100457400e961a46719ac47e195164227a317,
0x2022c5463ac06a6812017902412c4b78bb2be0e2721b868c4342a2975652ec00d9f68dac0100804cf73ecff40d07425d410725c3c5dc900367da36b004020133dcfb3fd0341d09750417400f020e035,
0x133dcfb3fd0341d09750417400c056840e5e711b88d03fa2c59400d9f68da76b004020133dcfb3fd0341d0975048100457400ce894c166c061c61c90b846c5187a38053a4c003979a6aa8aa5d0a85e8,
0xcfb3fd0341d09750417400c4c076b047311b8906310d5404feb70f57f09b280aca89514eaf0bc8e526c004fd404a2784e800da3694713adb49126e5098d6826c0045511bde4c4e93a00367da36b00402,
0x9993a00367da369dac01008043ab3dcfb3fd0341d0975041743a25e4e8ebbca4b394df4be7d37c00d9f68dac0100804cf73ecff40d07425d6e2b75028b000d9cd434ae072400d9f68da76b004020133d,
0x5d0e8244aa93d4053d4d546669464b2f4aa0013d446f993000c0e7aa00b392c00da76d4453a92cba4e8004fd40bdd4000367da369dac0100804cf73ecff40d07425d4105d0e892efe4be4b000df53d4d,
0xc528761d86074257a289a3056591f07d07174457656b017563c700f5949b5e5c98b0c4355013fadc3d5027f24c2a8bd24e542e95137c9b001404e8bd00367da369dac0100804cf73ecff40d07425d410,
0xa6c668b6d9344bd00367da36b004020133dcfb3fd0341d0975040197a31c74c0f15eb58b0d53fadc3d502808aa00367da369dac0100804cf73ecff40d07425d412040115d0033a1ea94c16067181302e,
0xd0975059e82a8df15cbd8b0fe2a800d9f68dac0100804cf73ecff40d07425d4120406970dcf174df00367da36b004020133dcfb3fd0341d09750417400c6915c58656b28b05d015f475c254197f60409,
0xdac0100804cf73ecff40d07425d4105d0500c68161c0726c00d9f68dac0100804cf73ecff40d07425d4120417400e53059b06e019187182ec4c26caa0881d6086100367da36b004020133dcfb3fd0341,
0xd07425d412040112f5c37405c1e1d1794544e8001ac57794bd00367da36b004020133dcfb3fd0341d0975048105d0031a4df1887f225f8c4e9a654240940d15db2c61e52ec0026dea184132a800d9f68,
0x7b9faac73a03d4d1ac70796ad655a31500502c53ce2c15ef39065dd53c00d9f68dac0100804cf73ecff40d07425d4100457400c1770dd37405c06dc85e463035a353400d9f68dac0100804cf73ecff40,
0xcff40d07425d4120417400f777b9fa534351c1b068c150357909000d9f68dac0100804cf73ecff40d07425d4105d003074246081d00367da36b004020133dcfb3fd0341d0975048100457400c17ddd3a,
0xdac0100804cf73ecff40d07425d412040110777705cbb53c24544571645b7442400367da36b004020133dcfb3fd0341d097504810075df79b2a0d7296c1b2c9825c957f54400d9f68dac0100804cf73e,
0x133dcfb3fd0341d097504816c7019b1ec9178545456500367da36b004020133dcfb3fd0341d0975048100457400c1dddc245d9c703c0c188606271c689cbc940a8457977f2a073296e32609000d9f68,
0x199f892f29c99b00e1e815deab62d93442400367da36b004020133dcfb3fd0341d0975049f0b1f2acac577aad83072d7ee4b00367da36b004020133dcfb3fd0341d09753f0feb75ea00367da36b00402,
0xd07425d4120401126db4058aa5d9c703c0caa718be2c9b15890645c02694a840a59400d9f68dac0100804cf73ecff40d07425d4120409b1301d092532a8165d9c703d89c94095946937c5d7c2c7a6c63,
0x180841ea9a719930341b67b1c02e4f00367da36b004020133dcfb3fd0341d09750406b1e1d093000d9f68dac0100804cf73ecff40d07425d4115d9c703060c62c592c00d9f68dac0100804cf73ecff40,
0x457400db4534691887f225f8654224e94d00367da36b004020133dcfb3fd0341d0975048100457400db4dde4b53c2293dee536b01c14d00367da36b004020133dcfb3fd0341d09750417400f77931f7,
0x5d00326c246f9b405965dde4b53c0dc614d0853a68d992245518ddf09000d9f68dac0100804cf73ecff40d07425d4100457400d79a681b18860b194f00367da36b004020133dcfb3fd0341d097504810,
0x77c5500367da36b004020133dcfb3fd0341d09750417400da37b86353400d9f68dac0100804cf73ecff40d07425d412040116d28e0d40e6b94f4e800d9f68dac0100804cf73ecff40d07425d41204011,
0x764f53455058175d9c703c608458976ddf0247818d9e15400d9f68dac0100804cf73ecff40d07425d4105d0031887f2259393c00d9f68dac0100804cf73ecff40d07425d4105d003ddd4d931a015463,
0x17591124357d1a60945500367da36b004020133dcfb3fd0341d097526c240b846a1d87156532a965059760968c03c096242400367da36b004020133dcfb3fd0341d0975040115d003c500501d86ddd3a,
0x695b30956500367da36b004020133dcfb3fd0341d0975048105d0030931b1a41737eb27a22c160d4656e117502761d741a2a270a38393a00367da36b004020133dcfb3fd0341d0975040695d9c7b200f,
0xc0ac07a05d15c58655d700367da36b004020133dcfb3fd0341d0975040240745505cdf5945779f18699b30945500367da36b004020133dcfb3fd0341d0975040110931b0341d15417ac80e5f0134eb18,
0x804cf73ecff40d07425d412041746c0c33460a82cf775c00d9f68dac0100804cf73ecff40d07425d4241a45508c4375c1771ec81744f7d05500367da36b004020133dcfb3fd0341d09750417400cdf,
0xb810954e0a7f0bf54c00da4ab3dc9482c9a944ba54e5754c00d9f69dacea98a685a251002e3830fb8a800d9cd23360d84400d9f68dac0100804cf73ecff40d07425d4105d1ff830bf83000d9f68dac01,
0xc0d06dbc065b75e0135f0c0dc8cd846023e60a00367da369dac0100804cf73ecff40d07425d412040115d0030931bb29e9058175d9c7b205414c3713dd1769cbb1db07d0585901cc697875e2a348cd,
0xda369dac0100804cf73ecff40d07425d51b4fd284fa774a000d9ef1bc0e398800d9f68dac0100804cf73ecff40d07425d41104cf95f2023025300367da36b004020133dcfb3fd0341d09750481004574,
0x350abad71d97262064ba69d2894c00d9f68da76b00402010eacf73ecff40d07425d51b040115d0e803423348a0250c827a53c568809e013d4bf3025ca74ba5925659d28bc12950a769d2772c8b200367,
0x349a32c9fb3d4bf302595f29d04d6494cff41ed35996796a56232692ea5c23a0898e664ca7ebf1292c800bcef650a660013f4faf398c00d9f68da76b00402010eacf73ecff40d07425d4105d0e834ae2,
0x5f0133febd95967598a127266801324b4bfbf4a400367da369dac01008043ab3dcfb3fd0341d0975041743a1fd964bf59800d9f68da76b00402010eacf73ecff40d07425d51b040115d0033a00d08c33,
0x29000d9f68dac0100b3dcfb3fd0341d0a9671a892c800d9f68da76b004020133dcfb3fd0341d09750491b040115d0033a00d08c43c081b3485458c537445868cb2334a4294955e2e2890195931d6b00e,
0x133dcfb3fd0341d097504011b86e340907c700fad4d5b7457165d22c800d9f68dac0100804cf73ecff40d07425d412040110931bb282310de954f02b01b3b203306dbb828b21505374457292e1b8d07,
0x367dac02010741919916c00d9f68dac0100804cf73ecff40d07425d6b1356dc3d5fc8189e3510380e8b09c5900367da36b004020133dcfb3fd0341d0975048100445716c597445700367da36b00402,
0x367da36b00402cf73ecff40d07420c82aa1c2a00367da36b004020133dcfb3fd0341d0975048100457426c17aca2c014071653a1a418dd5537601a5e97c0205900367da36b0073dcfb3f17479a6153,
0x133dcfb3fd0341d0975048100457400c2a1a49bac9ef0140716c327a0595dac8b240f0601a6259154d7c0242703b1367c53161d159800d9f68dac0100804cf73ecff40d07425d4105d0031dc7368c32,
0x4020133dcfb3fd0341d0975048100457400c69656b017439135d6761b5071c600367da36b004020133dcfb3fd0341d0975040115d0030a97603c0c6468109de7c4d8214c4db15bb00367da36b00402,
0x5d0030a86905dc619f14a599a0c45d014077629b16ea70217c04c1aded900e5b106c195e20800367da36b004020133dcfb3fd0341d0975048100a8696ec1771867c52960c45d79dcf161bb00367da36b,
0xd9f68dac0100804cf73ecff40d07425d4100457400c2a599bb8217603c0c62591a045bc977b09c36c4d826944d05326b157cca4533032cb2f2d6ec00d9f68dac0100804cf73ecff40d07425d41204011,
0x367dac0403c0c645bb00367da36b004020133dcfb3fd0341d0975048100457400c2a1a5666ec88656b071839134176a9760c40f031896443268f25dec271b1a574414c98535f3293032cb2f2d59800,
0xda36b004020133dcfb3fd0341d0975044671d458a74c003ad0b4b1b4220a00367da36b004020133dcfb3fd0341d0975048100457400c696ed7605dc62206766e960140717718641d8135b50641b5e208,
0x367da36b004020133dcfb3fd0341d0975041740a966125bb5d8178209bac9ef0140716c32c6253174796516600367da36b004020133dcfb3fd0341d0975048101a417761cf829d6070156c65300367,
0x367da36b004020133dcfb3fd0341d0975040115d0030a9667b81726eb20140716c327a459c61ec1619514db15e018c6da66cc0e0971916400d9f68dac0100804cf73ecff40d07425d41006c156c5b1,
0x5d0e8360e4395459127f364d90009e252579551d47400d9f68dac0100804cf73ecff40d07425d4105d0030617802d7a5ec1a94c00d9f68dac0100804cf73ecff40d07425d4105d0030140e5e31b06208,
0xb6cd95e01927d7b27c00d9f68da76b00402010eacf73ecff40d07425d4173490702ccd5e97b8ae67425683b0ed475fb53a6423cd9c93075552bc78d900367da369dac0100804cf73ecff40d07425d410,
0x40115d003656b014c39137196d6da36400d9f68da76b004020133dcfb3fd0341d0975048100457400c2a59ab105c597a449c61907b1b1134586d5951516314dd6c64e9302086696494f1b6980a50ccf,
0x9c26d5711d00367dacd8516469113b3b400d9f68dac0100b3dcfb3fd0341d0976ad0d936400d9f68dac0100804cf73ecff40d07425d410044631d458720ec00367da36b004020133dcfb3fd0341d0975,
0xac05414c39137196c5b530208758723644927c0dc6c185e00b5ec1a6f51d8190734cce424edc91629c26f48c9f00367da369dab6b00402010eacf73ecff40d07425d42aac503422dc41cd3338edc9162,
0x16c9f0c44ec51aa18c39ac05900367da36b004020133dcfb3fd0341d09750417416c6401d9a16c00d9f68da76adac01008043ab3dcfb3fd0341d0975048100457400c2a59ab17b80f5d817165e93b195,
0x6b5aa19c66ce4397db3bcf03100367da36b004020133dcfb3fd0341d09750442a77de61d3667a765a043113b636b76227c00d9f68dac0100804cf73ecff40d07425d4100457400c2a59ab17b80f5d859,
0xcff40d07425d4105d17601c0d3648819d9b36400d9f68dac0100804cf73ecff40d07425d4120417400c171a596acc5d0e5d66c4d900367da36b004020133dcfb3fd0341d097504011a043113847ce314,
0xcfb3fd0341d0975048100457400dbb5d8171a590c604d6c5b53b46719b087701947400d9f68dac0100804cf73ecff40d07425d4120417400c6922a9666c5d015d85e0193b400d9f68dac0100804cf73e,
0x61e5dec346edb16d8ed067083b400d9f68dac0100804cf73ecff40d07425d412040115d0030a85915c496ed7627c690c51d01c0d3647d20dd17686e0619b5e4646c5de0d0d900367da36b004020133d,
0xcff40d07425d4173b51d3b400128310c40015ced79ced00367da36b004020133dcfb3fd0341d0975048101a47c1b9cf47400d9f68dac0100804cf73ecff40d07425d4120401115c6905c7d20dd17686e,
0xa8ed77c9f12f7b09c367a5a5dbc1427c00d9f68dac0100804cf73ecff40d07425d4100442a16457364313b57603c0c6ed89dec270db2569414c997cca4c0cab2cb2f2d3b400d9f68dac0100804cf73e,
0xd09750417400c571f0884747378c17d53565db550319e48c00d9f68dac0100804cf73ecff40d07425d412040110a85726de920c871d1d17986e125e83b400d9f68dac0100804cf73ecff40d07425d410,
0xc60070359bacc674ec00d9f68dac0100804cf73ecff40d07425d4114ae891d69d66e084ec00d9f68dac0100804cf73ecff40d07425d4120417400c6975a991752b00367da36b004020133dcfb3fd0341,
0xda36b004020133dcfb3fd0341d0975048110a85915c9f26de03b46948de8125bb5d8174ec83dbc7419296a745d301d8b4ace4045900367da36b004020133dcfb3fd0341d09750417400d7605d3b6c438,
0x133dcfb3fd0341d097504810044594ec0f03189c60096d1b05e8550513b00367da36b004020133dcfb3fd0341d0975048100457400c591a5f016c83dbc6415ec404e967a1b0174387d1820954300367,
0xcf73ecff40d07425d4100457400de8b20ec0601a54d7c67c0a5140048c3248c00d9f68dac0100804cf73ecff40d07425d4100457405d434ede815eb24e80501c1806b755f17a0213a00367da36b00402,
0x5d46913c44c09f40585d1e5c553800d9f68dac0100804cf73ecff40d07425d412040115d0031a45b5d80f03059ac9bb626c7014095153b0d4166d1b0ae153154148299f5f00a51400d9f68dac0100804,
0xd0341d0975044170601a5f17a0228f55400aa5f410d5300367da36b004020133dcfb3fd0341d0975048100457400c6916d45539e8b20ec0619514dcb7686651400d9f68dac0100804cf73ecff40d0742,
0x804cf73ecff40d07425d4120417400c6916d4505de83b1954ac5d14db17613a0cc550180dad05500367da36b004020133dcfb3fd0341d097504555c6c55c67760385500367da36b004020133dcfb3f,
0x481015457ca9e8ca4ec5d94e03dbb165890d7256c32615400d9f68dac0100804cf73ecff40d07425d417c093b50cec00367da36b004020133dcfb3fd0341d097516d4505c55c093b15400d9f68dac01,
0x6cf160cc09676a60153b00367da36b004020133dcfb3fd0341d09750469672c534e800d9f68dac0100804cf73ecff40d07425d410045b36d843104196fcec00367da36b004020133dcfb3fd0341d0975,
0x367da36b004020133dcfb3fd0341d0975040115d00305c0f6552b1741b05695c540902b16a504351400d9f68dac0100804cf73ecff40d07425d4100457400c575d93a19c666545d14ec576c4305818,
0x7805915c4f4ec17169954ac5d14db105433c555c199da06145ad6ad0145500367da36b004020133dcfb3fd0341d09750469da6c0857000d9f68dac0100804cf73ecff40d07425d412040111605a7445a,
0x417400c690a85716ab065430176a9a1df40954500367da36b004020133dcfb3fd0341d09750417400c69c09e815c5a6545d54d3b00367da36b004020133dcfb3fd0341d0975048100457400c69155f0,
0x5d0031a42a515e8114517d1901c4790d5db6c81659800d9f68dac0100804cf73ecff40d07425d412041741a42a05d3b50d457a0456cabfc605d0180d65d6200367da36b004020133dcfb3fd0341d0975,
0x10c3e058187ceaa3b05b02433676ac014ec00367da36b004020133dcfb3fd0341d09750417400c691542a7c1625d80c5994e7a057169951755315400d9f68dac0100804cf73ecff40d07425d41204011,
0x271654c00d9f68dac0100804cf73ecff40d07425d4100457400c0503a9da50660faac53800d9f68dac0100804cf73ecff40d07425d4100457400c6915576539e8b24571693a654661745354ec576c2a,
0x19827c518d0b16600367da36b004020133dcfb3fd0341d09750417405c0f54c05588186da950cd4e54c00d9f68dac0100804cf73ecff40d07425d4120446905ddadd4665716200367dac04c0b7967443,
0x6d94e0ccec00367da36b004020133dcfb3fd0341d097504810045741a5da588660159a58800c0a95b014e0eb7953800d9f68dac0100804cf73ecff40d07425d4105d0030aab501407588186d833ab581,
0xcf73ecff40d07425d412040115d00315c5aac995ac00714c2c0fa8761ac409d4e00367da36b004020133dcfb3fd0341d09750417400c69154ec05d3bc082a7a057169954ac5d14c1b5980f54c5b58818,
0x61cec00367da36b004020133dcfb3fd0341d0975048100457400c69154ec539e80ec3c101e36405d1e40601c0da5976652b265d8c19c17ccc0b20d2b7681b06334a57350a9f815400d9f68dac0100804,
0xd0975048100457400c691549b17479c4e9619d9564c571e8057a1dab1187058250b9b27e03851400d9f68dac0100804cf73ecff40d07425d4105d0031a45526d457a045145e317479a586764df80142e,
0xcfb3fd0341d0975048105d0691549bb1cec515f005d4373c24061531d52b055556dc070b98750c00d9f68dac0100804cf73ecff40d07425d41204469769621a95300367da36b004020133dcfb3fd0341,
0x539957bd4314c5b4e82419818768ec00367da36b004020133dcfb3fd0341d097504810044693b03b7c1435d80f6ed890d7436d1b009744c4f45d185714d3a16d65198187696200367da36b004020133d,
0xd0975048105d0031a47c221cf4746c68cec00367da36b004020133dcfb3fd0341d09751549b3b29c4ec1615400d9f68dac0100804cf73ecff40d07425d412040115d0031a45526cec515f4589e815c5a,
0x4020133dcfb3fd0341d0975048100457400c691547c22176030ec0593b78c57655a314c6c7454300367da36b004020133dcfb3fd0341d09750444410c416fd3b00367da36b004020133dcfb3fd0341,
0x5d412045f4b104359400d9f68dac0100804cf73ecff40d07425d41204011c09d8071da0602a09db60cdf67d42c09716af962304f68b6293f8c5b516200145815fdb549c588003f9018054500367da36b,
0x14de310c41791666fb21304f68b6e03f94300367dac0126c276116600367da36b004020133dcfb3fd0341d097504811c0988669da0616526d84c6c646756258800d9f68dac0100804cf73ecff40d0742,
0x34906b796800367da36b004020133dcfb3fd0341d097504174474ecac80758800d9f68dac0100804cf73ecff40d07425d412040115d0031a4551f08850c1773d2bc091d760ec1b195018070359a19962,
0x367da36b004020133dcfb3fd0341d09750417400c2a165bb09d82a1c2c64c00d9f68dac0100804cf73ecff40d07425d412040115d003b1df47c03a53ac46b9be0b42c0bf1aac01c20e94accc0b42d2,
0x133dcfb3fd0341d0975048105d0037d03b0d5f0641bb1d87501c0d5dab061eb305c2e73df81a96800367da36b004020133dcfb3fd0341d09751a4551f08850d62058175d80f0312364df47c1680ed23,
0xcff40d07425d4105d003acd9f349bd00367da36b004020133dcfb3fd0341d0975048105d003b1f1ab7ae0419ad00367da36b004020133dcfb3fd0341d09750417400f1ab86df4119f00367da36b00402,
0x4dcd8394e48c7068d4b658800bb6ec4dd370021a27218858fe6fc00d9f68dac0100804cf73ecff40d07425d4105d003c6ab00545720c6a6b4c148102410a7851bd0f46129c00d9f68dac0100804cf73e,
0x394e48c7068d4b62d800d9f68da76b00402010eacf73ecff40d07425d41246c100457400ce81a6c77d2c405818065cf589f020c6ac6c0d6436ea500f02eb5ab5c9b85026fcc12fee03f8d58989c968eb,
0x804cf73ecff40d07425d51b041743a25e9a96a4dc00d9f68da76b00402010eacf73ecff40d07425d41246c10045743a2c77d0177c018064053131bdb9c9a52e103cd5409bf638c18989c969373acd8,
0x804cf73ecff40d07425d412040115d2c76d007310d8039c9392945f0d539501926474bd303d633935137b000d9f68da76b00402010eacf73ecff40d07425d4105d0e8bb6ff4bdbf00367da369dac01,
0x51d1cc15bf4290b492776fc00b9a36441bf00367da369dac01008043ab3dcfb3fd0341d0975048100457400ce8b1db406019312266fcd87b179471069a14c9689c874f5c16ee8d91053000d9f68dac01,
0x2bed8530af00367da369dac0100804cf73ecff40d07425d412040115d0033a2c7060193061d85902270a1274af6fd79039c9a51373ad6b9865b5a8af00367da369dac0100804cf73ecff40d07425d51b,
0xdac0100804cf73ecff40d07425d4105d0e8c2a435b92fc7d2f00367da369dac01008043ab3dcfb3fd0341d0975041743a0d835aff2d800d9f68dac0100804cf73ecff40d07425d4105d1f47a026310b6,
0xc16e48d9344b0db9e52c00367da36b004020133dcfb3fd0341d0975046945f00f405116391100367da369dac0100804cf73ecff40d07425d51b51d484292549274494004bd1144a3644400d9f68da76a,
0xcff40d07425d51b0417400ce80980501cc4444e9038d0972545e695c6c972611c41a5d3ad69940909956a96d2c84ae74bd13455279dc9000367da369dac0100804cf73ecff40d07425d4105d0e84089c,
0x640501cc419f14a6d99520af494903029403cd56391136d102631f5a557c8090002328c13444400d9f68da76b004020133dcfb3fd0341d0975041743a0db39f0026000d9f68da76b00402010eacf73e,
0x417400ec77d1e8075f06082606019ac9ea8b00764090c72ca356dc3d50287465c5125446e939c9000367da369dac0100804cf73ecff40d07425d412040115d0e8b1df405dcf1bc587a1b47c02651c18,
0x48105d0033a06f014db5e31f4701545d70753231a9068b09800367da36b004020133dcfb3fd0341d097504811b1c17b10750601924083b286758a9b24000d9f68dac0100804cf73ecff40d07425d412,
0x4174acab520c6a30d2039c00d9f68da76b00402010eacf73ecff40d07425d412041743a0171bc581d498acab520c6a03120750d104cf95ea59db14a2bc00d9f68da76b004020133dcfb3fd0341d0975,
0xcff40d07425d412040115d06f1d4af2fcc0262b2ad46a031d45f01326000d9f68dac0100804cf73ecff40d07425d4105d06f160752bce73122086e18270af00367da36b004020133dcfb3fd0341d0975]
set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
0xa35875540724000d9f68dac0100804cf73ecff40d07425d412040115d003b1df41bc587a01db11b41d4227c182098af260900f42d6418701c5800367dad113623e8ed342bc00d9f68dac0100804cf73e,
0xd07425d4120417400ec707015240557a05753ab0ac9957c007aa45b096870c155b286118400d9f68dac0100804cf73ecff40d07425d412040115d003b1c1db11b408982ac1ad098831a9bd29df80682e,
0xcff40d07425d4100457400f1aac01c20e94acc0e2600015d4e0c9f024000d9f68dac0100804cf73ecff40d07425d4120417400df405dcf161d61846e1b2b268c0716000d9f68dac0100804cf73ecff40,
0xd0341d09750417400df403c0c7c0731dd9e025895fc2639c00d9f68dac0100804cf73ecff40d07425d412040115d0030143ab11ae0b02d608262606f221cfc70160717829c00d9f68dac0100804cf73e,
0x894f70e800ba6e53ecf900367da36b004020133dcfb3fd0341d0975048105d003b1df409b1a6b6b3070c134b1c86ad0b7f5c49506d6ee8bab57390b845f558fd98198b800367da36b004020133dcfb3f,
0x2dcde8dd9819c9000367da36b004020133dcfb3fd0341d0975048100457400ec77d0585d80f0309039c3a29ec46bab220c2c0b46e609cf09b542e077221cd2bf1c7a6b6469258be374d0e43e4c12feec,
0x48100457400ec77d0585d80f0eab261c577a01d07ec460883099252431a6b41c304d1c72e748066368e31a9988e8de07c00d9f68dac0100804cf73ecff40d07425d412b1df45d8757c0afae5198d631,
0x15430ac45500367da36b004020133dcfb3fd0341d0975048100457400ec75d80f7a01db11b46b82260ab0c69ad09883070c134498a521fb882e340a58489000367da36b004020133dcfb3fd0341d0975,
0x5d4105d0030641c5e09800367da369dac01008043ab3dcfb3fd0341d0975041743a0db3a4e29f8e3b9cd130ee0970d024000d9f68dac0100804cf73ecff40d07425d4105d00324057ac195aa42507687,
0xd082007a8707800d9f68dac0100804cf73ecff40d07425d412040115d003b1df41617603c3a07c051545a7a01db11b46b875089f02bd8209925262943009007c00d9f68dac0100804cf73ecff40d0742,
0x3d7605db17583a0001f078201654e080000785978c3b08000d9f68dac0100804cf73ecff40d07425d4120417400c1f0785964d4e5d9e805dcf1bc6e1b2b268c0707c00d9f68dac0100b3dcfb3fd0341,
0x774d5ff50d381f00367da36b004020133dcfb3fd0341d0975048100457400c1f081f41143860968096c415400d9f68dac0100804cf73ecff40d07425d4120417400c1f0805716ab065438aa41d48eb1,
0x367da36b004020133dcfb3fd0341d0975048100457400c1f0edf01c72ab1025075825ff290e3256c32608000d9f68dac0100804cf73ecff40d07425d4120401107c207d03b115f00eb51155b46c025,
0xd9f68dac0100804cf73ecff40d07425d41204011746b26286ac95dac98166c31815400d9f68dac0100804cf73ecff40d07425d4120417400df005db20e3186e80601c0d056b261d9b5f8631902eacc3a,
0x48f1c02da1302d2b450634ccc8405800367da36b004020133dcfb3fd0341d0975048100457400c1fb1c207c0721c72a746c407523ca43a5d9cb03c0c18c64154052631ca905103ab0a946a061da15400,
0x957a5f17f0202000367da36b004020133dcfb3fd0341d0975048100457400c1fb1c20154400f1900180703576ac98705c7b1e07a0b5ba76ac46301d1602f240c1b82d83f820002d2b34fe24000d9c1c,
0xd07425d4105d00308025a1c30c700f5d9811842e5e2ca0603a00367da36b004020133dcfb3fd0341d0975048100457400c1fb1c2015c5a53ab2656b07c00501c5daa43814472261b0c700f5d8170e813,
0x5d4105d0e84bd274c1124f675c7efbc30ee3c0e53cf1216000d9f68dac0100804cf73ecff40d07425d4105d00315c98c700f5da2c154aa061555e055002ca2c90815400d9f68dac0100804cf73ecff40,
0x41743a0587ee02285021850a43e43c25305b71f16000bcef45106100367da369dab6b004020133dcfb3fd0341d0975041743a05835b1f55d589b05800367da369dab6b00402010eacf73ecff40d0742,
0xda369dab6b00402010eacf73ecff40d07425d51b041743a0c13d4b6bff244c0db4c8f33d2f69c88c5b55895b0ea0d1e2d0b39f08c00367390e5beca700367da369dab6b004020133dcfb3fd0341d0975,
0x5648c00367da369dac0100804cf73ecff40d07425d412040115d0033a2c7082b2ac00501da37462c310d55e0187a979039c96857c404a723058b85ff271fb2ab1f359304bc580036a5b5589b0aa00367,
0xc8d2248561a130d44d2a9dc8c00367da369dab6b00402010eacf73ecff40d07425d4105d0e8c7d59c8d44c030d3acf43ca862bc00d9f68da76b004020133dcfb3fd0341d0975041743a11c3590bc7f23,
0x4020133dcfb3fd0341d09750491b0417400ec7acab0074c43545847106230f5948912bf234fd44bc8580015f565619c4af00367da369dab6b004020133dcfb3fd0341d097546c105d11c230af36d32,
0xe800d9ee0814d123000d9f68dac0100804cf73ecff40d07425d41204020aca8705e2c6ca8c2300f1605800367da36b004020133dcfb3fd0341d0975040115d005a900e022a5dd41823000d9f68da76b,
0x10eacf73ecff40d07425d412040115d0033a01fb1c2015c5a53ab2656b07c00501c5daa45c58c7216c98075d10e8550c314619641617603ea43a4c003aa506178230c43410841a5c346e15036dbf8da,
0xda36b004020133dcfb3fd0341d0975048100441f0803a1541d089b416000d9f68dac0100804cf73ecff40d07425d412040115d0037a07b1c9f00fb27b105c655921bf257372615400d9f68da76b00402,
0xdac0100804cf73ecff40d07425d4120417473726ca32ccb61885cc424a222bc00d9f68dac0100804cf73ecff40d07425d412040115d00307c200e8587a07b1cab07c06fd3dd17345cd3592d389100367,
0x85a1d31cb400367da369dac0100804cf73ecff40d07425d41246ec708058ac8b205e2c6e8922b91c94902b85c94229a2cc00d9f68dac0100804cf73ecff40d07425d412045c76b8180bdbe2c800d9f68,
0x2441d51eb27c2960140719c982bc6f2d0652cf1cb280f06ab45f00e08000d9f68dac0100804cf73ecff40d07425d412b1c200eab2098b22ce2c885c94229a2cc00d9f68dac010133dcfb3f64994a61ea,
0xb1c5860891076c41e871172b2ac1f0a59920140719f25261900f420304f5302e0a383a0982f6f8167a9ba84cf608000c72dc3543a00367da369dac0100804cf73ecff40d07425d412040115d2c70803a,
0x859fe2741f00367da36b004020133dcfb3fd0341d083a0b287618270e800d9f68dac0100804cf73ecff40d07425d4105d0036099009c3a00367da36b004020133dcfb3fd0341d0975048100457400c1f,
0x26c1e1643a01eb215c877a45800367da36b004020133dcfb3fd0341d0975048100457400c1f0802a26c1e1659348d4e0e807036b2c75873b47b1e07a0b1e87683b0f0196331c02da1302d2b44fe3321d,
0x46a378d0b92cc0042621878a92bc00d9f68dac0100804cf73ecff40d07425d4105d003218870ec3c641bb0357665f1b05c5e0601aafac224400d9f68dac0100804cf73ecff40d07425d4105d01f1a42a,
0x133dcfb3fd0341d09750417400c1f1a4586085721887c75870b5e907525246b503f1c0731a2cc5ea58632d109886e94211aae636460b400367b8aea860d1468a12749c8de2f840b94d2412d0002beea,
0x6b1b090af00367da36b004020133dcfb3fd0341d0975048100457400c1f1a4586085721887c75877a2b50752503c0cc7019070b36fb1a1782ea5ab618c0a5f01ab21c304c6a710b300367da36b00402,
0x367da36b004020133dcfb3fd0341d09750417400c1f1a45860857218872bc1d095e9b45e30b8a61e2cd29800d9f68dac0100804cf73ecff40d07425d412040115d0031a5b40d5906ec0d65c5e2bdc1,
0x2cc00d9f68da76b004020133dcfb3fd0341d097546c105d0e844d33c8b1f5bcaf00367da36b004020133dcfb3fd0341d0975048100445815f1d61cb4628b329ad28801d6d0356ed7640a0f274a1850a6,
0xc98af00367da369dac0100804cf73ecff40d07425d41246c100457400c6960857218873d4bf301b4c64351e9906ec0d3197665e1485417178f624de65e5ba51d489388f2cd334e0afbac93002358d919,
0xd9f68dac0100804cf73ecff40d07425d4120401107c691605721887c7587298f562b252bc1d6d0930d60e83cae426147050124c00d9f68dac0100804cf73ecff40d07425d4127a5e00902eca818ca5b7,
0x5f09806aca24c00d9f68dac0100804cf73ecff40d07425d4100457400c7a03c0cc717c0641c06b1aae47505c13b01d04446a46912712341789300367dac020101f1a45721f1d61c930b5e92441d24400,
0xad97c0701ac6ac81d4af42507b88af002e3b4cc82bc00d9f68dac0100804cf73ecff40d07425d41004574014072617cb281a2b800d9f68dac0100804cf73ecff40d07425d410045740b493ad2b503405,
0x5d4105d003061555e0af00367da36b004020133dcfb3fd0341d0975048100457407cc12fcc02da8ec64932bc240b8186f89300367da36b004020133dcfb3fd0341d0975040115d0032bab56280f0331c,
0xcff40d07425d412040117a01d6d0aeac8a624c9300367da36b004020133dcfb3fd0341d09750417401407262c3c700f5d8b30f4aead00e2b800260afb28242cc00d9f68dac0100804cf73ecff40d0742,
0xdac0100804cf73ecff40d07425d4105d0031b86fac0ae00367da36b004020133dcfb3fd0341d09750417400c1f24c86acab1ac00501c0f1bc7726176739d3054130617d24c00d9f68dac0100804cf73e,
0x417400eb07e875179eeafc3b2d000d9f68dac0100804cf73ecff40d07425d412040115d003608930a4286d1906ec3401c0d5d9be05c18065d3a6b1cb1aa8a840b638082baad1aab06747524c00d9f68,
0x5d003608930a4286d1906ec340357665dbe05c18066ca74d79c72c6beaa8056a102cb41aaac1d6bc0ec2dafe8e178c02e1013fad62d0008622086c9c2e000d9f68dac0100804cf73ecff40d07425d412,
0xda36b004020133dcfb3fd0341d09750417400c0501c986431c0f00f2cd7629800d9f68dac0100804cf73ecff40d07425d4105d0a6244c12fcb624400d9f68dac0100804cf73ecff40d07425d41204011,
0x133dcfb3fd0341d0975048100457400d8224c912b8a60a5b40d1be0601974c9100367da36b004020133dcfb3fd0341d09750417407c86202b27e8070f199534a600367dac0424cb429ab22449100367,
0x74226d0b400367da36b004020133dcfb3fd0341d0975048100457424c1f21880ac9fa01d995343e0f5b47a42229800d9f68dac0100804cf73ecff40d07425d412040110e44d6d09300367da36b00402,
0x5c1837cae66c67199f824400d9f68dac0100804cf73ecff40d07425d4120417424493298b47a0400e1e06c351d3750d39896280f014075d8b324400d9f68dac0100804cf73ecff40d07425d41204011,
0x79cb300367da36b004020133dcfb3fd0341d0975048100470211037059b4a702908f137885d29800d9f68dac0100804cf73ecff40d07425d412040115d0032446908093608290a1b4641bb0d0075d9be,
0xd9f68dac0100804cf73ecff40d07425d4120401108c216d02100367da36b004020133dcfb3fd0341d0975048100457400c69298b36d03608434795be1e466d8416d75cfd806ad799a634072980013823,
0x41e9a704b06019799d31b0b300367da36b004020133dcfb3fd0341d0975048100457400c91085237a44ca70466d016060190def874f1c1b86c1bc0f7999568f3a0f6a803738a873902dab6380808c00,
0x79837d8b6679765d8763d818dd782300367da36b004020133dcfb3fd0341d097504810045742442108c932cc691f0887c843105be7e016198ec4759a01cb300367da36b004020133dcfb3fd0341d0975,
0x221e210c91228ec0700d6d6b30e4b300367da36b004020133dcfb3fd0341d0975058174ec9100367da36b004020133dcfb3fd0341d0975048100457400c910842324cb3299e91329c1184b6d35d065c1,
0x2cc58165930e97601c0dce01731c312e5e766d970ec4019c5d7cc2300368079e912a8d79b39cf33b31c002211d718b900367da36b004020133dcfb3fd0341d0975040115d00308c1e1404f7a5e750c7c,
0xd0975048100457400c2a0c41f6d0356400601c0dac98765c7a1e02f179f50e800d9f68dac0100804cf73ecff40d07425d4105d0030ac526083100367da36b004020133dcfb3fd0341d09750417408c1e,
0x78cb3640350f1b27801605c7176dcb1e289ac0b300367da36b004020133dcfb3fd0341d0975048105d02a0c41f78c0601c0d5dab261d9705c780bc5e6c9e40d4b300367da36b004020133dcfb3fd0341,
0xc41f1a4b3075b40e8356400601c0d5dab261d9baad9705c2f179ba6fabe7c41c0606374f1b1a82d628b9b52d53143a001013fad62e400d9f68dac0100804cf73ecff40d07425d412040115d0030a831,
0x48100442a0c6b5ac9870bdbe05818065d31a9f71eaabb00090f58a31400d9f68dac0100804cf73ecff40d07425d4105d00601eb52e400d9f68dac0100804cf73ecff40d07425d412040115d00308c2a,
0xc6901716b003d31d76ab5940542f17b14a39a018c08c54c700367da36b004020133dcfb3fd0341d0975040115d0030140f026a503a8ec642fab2a61d4c700367da36b004020133dcfb3fd0341d0975,
0x5f02f021aedd4c700367da36b004020133dcfb3fd0341d0975040115d0031a40574c6a31c7a7dec5c642f0540ec528cc6e9a0203d17b156806331c00d9f68dac0100804cf73ecff40d07425d41004574,
0xc51aea3a8c18c15038087bd770f418c6cdb00367da36b004020133dcfb3fd0341d0975048110a81605dbe6b82f36800d9f68dac0100804cf73ecff40d07425d412040115d02a014986e8c70601a6f97a,
0x314da6e8c7ac0db0bdbe061ea379ef18e966645e0e800d9f68dac0100804cf73ecff40d07425d4105d0050f6b9c6e2c038d44198eb8613344de00367da36b004020133dcfb3fd0341d0975040115d005,
0xc230c41f1a43a21880ac80501c980c9a36906f03dd373976060155e03a000230a8310e8b4145e80e800d9f68dac0100804cf73ecff40d07425d412040115d00308c2a0c41f1a5820983a7a01d2e590,
0xd9f68dac0100804cf73ecff40d07425d412040115d00308c2a0e82150c30a1c2678c7b15472201e00f9b436a8e0ce8c6f80806019675d301c6f68cc500367da36b004020133dcfb3fd0341d097504174,
0x179c06902f1040b614e200367da36b004020133dcfb3fd0341d0975040115d03a50c0501c9836dd30601aa717c302d2b410837800d9f68dac0100804cf73ecff40d07425d4105d0031bc6e1b1a336c00,
0x48102186e1edcf38c00d9f68dac0100804cf73ecff40d07425d4120402a36ce22187b7d1cf244e200367da36b004020133dcfb3fd0341d0975048100a82150cdb0c99d78325c9f26739c27341907098,
0x314de3880603576620170bc7706019c6ea50b5e01c9e3a842602d811dc00d9f68dac0100804cf73ecff40d07425d4120417400e9c702b3070151dc6f7387700367da36b004020133dcfb3fd0341d0975,
0x220ec7c8913b400d9f68dac0100804cf73ecff40d07425d41204011085d374818171be7884339c00da02da704bcd336cddde7907331400d9f68dac0100804cf73ecff40d07425d4105d0230a83a08543,
0x1c400d9f68dac0100804cf73ecff40d07425d4105d0230e8ed37877c085105ce25d8061dc00d9f68dac0100804cf73ecff40d07425d4105d0030a8210ac5212313a1e8a6001ccccc560c0d36ce71a45d,
0xd657606b585f3553018bb403c421d7880de00367da36b004020133dcfb3fd0341d0975040115d0030a8217a3021444505817d51e3a7176d640cd635562d8c0f1e01c5db72c78a25a36545e6b4c134ad0,
0xac5212180ccceda70de60c0d08c00d9f68dac0100804cf73ecff40d07425d416cd302cd9e5cdced00367da36b004020133dcfb3fd0341d0975048100457400c3a08477a71be79c43c083778817d51a6,
0x4020133dcfb3fd0341d0975048105d0030842b1231360005ccceda71830343ab045e21c686647700367dac02010651f59a0e800d9f68dac0100804cf73ecff40d07425d4105d00308c2a0e8211dc71,
0x457400e9c37834105b46c82905e8a60da65d81c0680fdbd7cc700e028690e99d768833b800d9f68dac0100804cf73ecff40d07425d412040115d0036f829c4d800143ab045e21c68664de00367da36b,
0xd9f68dac0100804cf73ecff40d07425d4105d00308c211dcee060193c0edccd80634283c800d9f68dac0100804cf73ecff40d07425d410118346d8f000367da36b004020133dcfb3fd0341d097504810,
0x709d00367da36b004020133dcfb3fd0341d0975040115d00603576610170a4286cdb50681c6e4f300367da36b004020133dcfb3fd0341d0975048105d023084f2018075d83a05f0279434105b23c800,
0xd760e9db714831d85c6699d1a325025d4aab2619f2777cb800367da36b004020133dcfb3fd0341d0975040115d00308c2a079b306b6f5f17a30008b3f72420b88609d270fa7fa975dc271740ba2a9f,
0x4020133dcfb3fd0341d097508c2a0789d2e01727400d9f68dac0100804cf73ecff40d07425d4100457400c34014983c1b5068295f183038f900367da36b004020133dcfb3fd0341d09750481004574,
0x770f200367da36b004020133dcfb3fd0341d09750417400c233c81e13c9d7943a014076358009c9d00367da36b004020133dcfb3fd0341d0975040f20a85013c34104f33e49d058186cc9d00367da36b,
0xc08173cc00d9f68dac0100804cf73ecff40d07425d412040115d02327493148391341e6a9b50b019070980143a3c9da21c686689d00367da36b004020133dcfb3fd0341d09750483a20c76669df1a067,
0x7a101c084405f5478f59d635562c3c780641d9cb274000782143c00d9f68dac0100804cf73ecff40d07425d4117a30210017780641d9cb40400d9f68dac0100804cf73ecff40d07425d4105d0062e576,
0xd07425d412040110a4286d034b05e40673cbeb3bce51000367da36b004020133dcfb3fd0341d09750417407c8720468ac99901d0100367da36b004020133dcfb3fd0341d0975040115d00308c9d3cd0f,
0x804cf73ecff40d07425d41204423404310e91027f4f44819769d420f4d6774e44c00d9f68dac0100804cf73ecff40d07425d410044290a1b5be834ce5e4cef3c44800d9f68dac0100804cf73ecff40,
0x64675e6faac5150eead45ed93f0ceb70ce00367da36b004020133dcfb3fd0341d0975409043fe1445c00d9f68dac0100804cf73ecff40d07425d4120417400ebfaa19402d8ca302d45400d9f68dac01,
0xda36b004020133dcfb3fd0341d09750401124c391341e27daa0b09f00367da36b004020133dcfb3fd0341d0975048100457400c23275010c5760e99b05c68191820a42844c1e6d2c40d083b05ed7e018,
0x8c9d4049f2b831608290a1906ec07037385d83a05ce316d9a1a1137341e055b45e434062c133800d9f68dac0100804cf73ecff40d07425d4105d00308c9d4043127d820a1906ec07037383389d00367,
0x7380fdc17604cee00367da36b004020133dcfb3fd0341d0975048105d00308c9d01807037385d83a05ce316d9a1a110a1e8a60c150b6bb3f000d9f68dac0100804cf73ecff40d07425d412040115d003,
0xdec0a0697c44000d9f68dac0100804cf73ecff40d07425d412040db38cec16d9a675df1a325c9dcdc98fc00367da36b004020133dcfb3fd0341d097504023274ce43cfc3b8db0581938cecae85bc7036,
0x62f55d6359784811cdd16748344000d9f68dac0100804cf73ecff40d07425d412040115d0030d828dee8a0681cdbeba6746920dd144c00d9f68dac0100804cf73ecff40d07425d4100457400c0962d8c,
0x1a06f77f2573727c98ee00367da36b004020133dcfb3fd0341d09750417400cce440053e580634283e400d9f68dac0100804cf73ecff40d07425d412040115d00308c9d3390f36cfc05f542457644113,
0xac48a1e8a6001ccccc560c0d36cde05818c08e33b1a916c15738ee00367da36b004020133dcfb3fd0341d0975048105d00308c9d3390f3b84f140f901807037385d83a61017448e30705b66b1a2299d,
0xb1df3c800d9f68dac0100804cf73ecff40d07425d412040115d0233b8520e44d6d5aa0641c2602c014f20e9da1a48777c5b3b800d9f68dac0100804cf73ecff40d07425d4105d00308c9d3390f3b82a,
0xc528e5e0653009024000d9f68dac0100804cf73ecff40d07425d50f48cf23f0172457678c0f1ec72671df0242c614f900367da36b004020133dcfb3fd0341d09750417443d23018075d817c08e36205b,
0xda36b00402cf73ecff40d074208cee2402a14430c52871a026155f415400d9f68dac0100804cf73ecff40d07425d4100457400c23274ce43cee48cf236cf90149874b1cae87603c3377dce5d82c0f815,
0xe817c08e36205b6682f7819d1a1f8c9f251bf267349000367da36b004020133dcfb3fd0341d0975040115d00308c9d3390f3b923154e236c05261d220c76781ced3f4dd3992171e3108266009000367,
0x3390f3b9231549001807035760e817c08e36205b669e067468c9c2dc9726751cd060191b06f6d9e60cd667e05500367da36b004020133dcfb3fd0341d0975048105d023274ce43cee1542a2400601d76,
0x5db4edd41504c185f1790382300367da36b004020133dcfb3fd0341d09750481043d2336c172457678c0f1ec72671a47832520727c99cd1bc00d9f68dac0100804cf73ecff40d07425d4120417408c9d,
0x367da36b004020133dcfb3fd0341d097504810045d1735cfd345cd399215400d9f68dac0100804cf73ecff40d07425d4100457400c23274ce43cee48c90154db1bce33f05b015e02634fc71ce03f4d,
0xcf73ecff40d07425d4120401148de81c43713de96d04c1bc00d9f68dac0100804cf73ecff40d07425d41208d0143c557a30213c17b1dcc1a05500367dac020110143cdb1bce316de0d3c552006866455,
0x804cf73ecff40d07425d41208c5548c6f1c42ab1c86201a403d7605f026f042099811bc00d9f68dac0100804cf73ecff40d07425d41208c5548de926ec7218800c9e67803d1c400d9f68dac0100804,
0xcff40d07425d4120417400c176f3180edb1091780603b00045144b31c400d9f68dac0100804cf73ecff40d07425d41208d231bc1f16071218800c9a4ab9e003c3c5d8176f0420998110800d9f68dac01,
0x48100457400f1d0140705db8054135e17c062085c44200367da36b004020133dcfb3fd0341d097504823155231bc58109e81c5e90ed7603dbb0f5b878189d3751d3b500ec00d9f68dac0100804cf73e,
0x457400c5803eb403a8ec65251d71a67c1b352cab8903413058d6363985800367da36b004020133dcfb3fd0341d0975040115d003adb1c0381bc671a1d45800367da36b004020133dcfb3fd0341d0975,
0x60ac905dbc098420f4581c46fac62c354d4b8c4200367ad2b603c7100367da36b004020133dcfb3fd0341d09750440ea3b194947a444e68d6378c4b71bc00d9f68dac0100804cf73ecff40d07425d410,
0x7bc0f0f5761620806c157382000367da36b004020133dcfb3fd0341d0975040115d00305f195f013739c206c5c5e1d00605800367da36b004020133dcfb3fd0341d0975048105d00308f1d0790f074b4,
0x40115d0030790f074b42b9b40d834641bb6f80d5d816060df74d7906c3200367da36b004020133dcfb3fd0341d0975048100457400c23c740501c550ec1e43c1d2d0206d1901a435108db218800c9a4,
0xa0320029c4ede210800d9f68dac0100804cf73ecff40d07425d412040115d0030c9e912c4e79b661cc801b36577dcd0b68d6ab6204c39d8dae640370ec00d9f68dac0100804cf73ecff40d07425d412,
0x367da36b004020133dcfb3fd0341d097504810084db6a0420dc7bae1a42005500069220667e03b00367da36b004020133dcfb3fd0341d0975048105d00308c200c83b1a47c7601605d761089f6ed82,
0xc0b5969b54d635562c3c69c145f0c0b40fa8443200367da36b004020133dcfb3fd0341d09750417400c23080320a8520c42b12021c4e87a298001733a78c560c0d36c3b39c1b5d80f15416063026a421,
0x16000d9f68dac0100804cf73ecff40d07425d4105d0035d80c0c9e912c476ee9c140ed24f336343b00367da36b004020133dcfb3fd0341d0975040115d0030a8520c42b12180ccceda71a84ec4260c37,
0x12c4e79b3ccec5827dbb6400dce197ce45ea35d81645cb105800367da36b004020133dcfb3fd0341d09750417400c230802105c4b13847a7050c08183b493ccd8d01807037386397b5e597ce4088268d,
0x35b5c60347946f00367da36b004020133dcfb3fd0341d09750417400c200843b05c58148310ac48c098079f33a70ed16000d9f68dac0100804cf73ecff40d07425d412040115d00308c200843b05de9,
0x417400c200846f5d80c0c85827dbb608280c800080211607524ca61600013c5079c7500367da36b004020133dcfb3fd0341d0975048100457400c23080211606905dd817479c4e960ac2919f086581b,
0xd0975048100457400c23080210c81e43c1d2d031609b40a0346ed906f97601c0d05818a797bc6d975e41506ea8761d01a45e7e86a7d863a82bc0202da382100367da36b004020133dcfb3fd0341d0975,
0x6d79c20185e1da02c83ac45800367da36b004020133dcfb3fd0341d0975048100457400c1e43c1d2d031609b40a0346ed906f97601c0d0629e5e468190157543200367da36b004020133dcfb3fd0341,
0x5d00308c200843216017c08070369e0e868191e5754461041504d836e4281bc00d9f68dac0100804cf73ecff40d07425d412040115d00308c200843227c31608286ed905d8070373805e9e5ec3a44868,
0xcfb3fd0341d09750417400c170d828def13a28180541bae85c178871a19917000d9f68dac0100804cf73ecff40d07425d412045d87545c16dda1a85c00367da36b004020133dcfb3fd0341d097504810,
0x133dcfb3fd0341d0975048171a5d81769619308754151780008c20084321784b1705c00367da36b004020133dcfb3fd0341d0975048105d00308c21798811d1d505413a485e00367da36b004020133d,
0x517c30372b2cfa1bc00d9f68dac0100804cf73ecff40d07425d4120401108c20084321605e1a85224c39134506a82c77c5b1d07621c7d799dadec181a800080211606f1702a1dc6a00367da36b00402,
0x133dcfb3fd0341d0975048100457400c23080210c8581a9cc1a064195d5148930e44d13c506aac57942c20c4177c676545d7606fded8f302cbb30f71d000d9f68dac0100804cf73ecff40d07425d411,
0xc09d87945d0d041715b30607d00367da36b004020133dcfb3fd0341d0975040115d003080211606a1d016d50912e1c562c0517755637580d35b1d4c05f18f050296987b002ccd707500367da36b00402,
0x80581d0671ec47141f811c00d9f68dac0100804cf73ecff40d07425d4100457400c20084581a8741f4162447b2e028ded830500e5f07b00367da36b004020133dcfb3fd0341d09750481008c201606a,
0xd0341d097504823080210c8581a9767300f03068190657574d1d06720c7711ddf6734fd384700020084580a8771dc00d9f68dac0100804cf73ecff40d07425d412045da05818c09e5b14460a5a919c00,
0xaab1ad5758d6c75304bf3da29894f71a800d9f6b0102111cdb19c8021da419c00d9f68dac0100804cf73ecff40d07425d4120401108c21744831d9d577d9cd374fd386700367da36b004020133dcfb3f,
0x4020133dcfb3fd0341d09750481004423080210c85811cdb19c691f0883b1d1058911da9c7546a24c391344f6a82c1bf7b63cc0b32cb3dc6700367da36b004020133dcfb3fd0341d09750417400f54,
0xcfb3fd0341d0975048105d0031482b1228a60015015d5a786819c00d9f68dac0100804cf73ecff40d07425d4105d00308021160475d80f030670a8520ac48a1cde6001606333c09a93145800367da36b,
0x804cf73ecff40d07425d4100457408c200843211c5805c5e38c5b19ddfc9c6a01c5c0e44d0b1aa08400d9f68dac0100804cf73ecff40d07425d41216e9e67468c95d5c986a00367da36b004020133d,
0xd07425d412040115d00301c0d0e9797681811c00d9f68dac0100804cf73ecff40d07425d4105d06c36c0603576610176c428229f90c800d9f68dac0100b3dcfb3fd0341d08681529608c00d9f68dac01,
0x16dd124c39135aa56b190b05913c32b14176c52b11c5804dd5c541a0297916000d9f68dac0100804cf73ecff40d07425d4105d00305d7a0219c6740b03978dc41816000d9f68dac0100804cf73ecff40,
0xd07425d412040115d003c72c610c4c0a58316418069da5f03a0385900367da36b004020133dcfb3fd0341d09750417400cf0ded8062c0b16400d9f68dac0100804cf73ecff40d07425d412040115d003,
0xb105e00367da36b004020133dcfb3fd0341d09750417400c2115c5b08c5a1631aac302ded8d0143a6777610c29c598317372304f68a6d73245c00367334c834a2617000d9f68dac0100804cf73ecff40,
0x4020133dcfb3fd0341d09750481108c5e4e86576816063026a6c50a46700367da36b004020133dcfb3fd0341d097536c1706d53060f01705c00367da36b004020133dcfb3fd0341d09750481113850,
0x8c5a6545374458c6ab01785901807035760e98305c1b768280a702062c63c1f6dd86c16000d9f68dac0100804cf73ecff40d07425d412040110842314dd1178db19c1b055d51645d1705900367da36b,
0xdac0100804cf73ecff40d07425d412040115d1d11601f48c0601f383cc475d83a1b01b055da776c6af018ce44c0f9b6ce9f60cc4700367da36b004020133dcfb3fd0341d0975048100457400c2115c5b,
0x133dcfb3fd0341d0975048100457400ce816dd11601f48c4736f02c71d503eb5015b60ceac6358119427a75ad3a4c0038d3dca9125ca82b008892275dcc4340fe88e5d2a89c3af10c3cf116400d9f68,
0xc18768650eb140142c5e155055d517000d9f68dac0100804cf73ecff40d07425d412040115d00316c5807d2311c17c0b1a06c15c72c67540f10eb5014590601add57c5e80816400d9f68da76b00402,
0x804cf73ecff40d07425d41106c15b1abc0f86a00367da36b004020133dcfb3fd0341d0975048100457400dda1943ac50050b17806c15af06700367da36b004020133dcfb3fd0341d09750481004574,
0x6416b270217000d9f68dac0100804cf73ecff40d07425d4100457400c5b11c59170671a9791bc135f00e0299d16400d9f68dac0100804cf73ecff40d07425d412045d5066c6af03e1bc00d9f68dac01,
0x97549164000a8520f9f016000d9f68dac0100804cf73ecff40d07425d4120401116dd11601f48c4736c5c1644c142c411c00d9f68dac0100804cf73ecff40d07425d4120442108c1f5d93a03c65c71da,
0xea9d01c0e36d8c0219c34c5989d022b20416400d9f68dac0100804cf73ecff40d07425d41130714a74593289c8122325c5900367da369dac0100804cf73ecff40d07425d4105d0e83a6007fcc4342a2,
0x367da36b004020133dcfb3fd0341d0975048100457400c5bc6ac7070595d80f672a40240a6305900367da36b004020133dcfb3fd0341d0975048100457400c5b744470aab06b4c105f026c8337e065,
0x804cf73ecff40d07425d4105d0030845708c5a6543a0790f076a908c00d9f68dac0100804cf73ecff40d07425d4105d0030845716c231699514c470aaa9162b010c4c7c85d16429121807e0050e83a,
0x7f8d233ca982cc3988d7375419085900367da36b004020133dcfb3fd0341d0975b21a80604700367da36b004020133dcfb3fd0341d09750417400f1a43c17c09bd67ede334f6412020e800d9f68dac01,
0xd07425d4105d003698146943c62c5bd575ad605b00367da36b004020133dcfb3fd0341d09750417400f1a304f6b785c0035c7fdfe4005b00367da36b004020133dcfb3fd0341d097504174138c0d71ff,
0x75c65b7e0c3e1fb308a281c8e9755419cd738645bed4611c00c12f251867002113e86500367da36b004020133dcfb3fd0341d09750417400c4d0358bd5459d635a16400d9f68dac0100804cf73ecff40,
0x43c37c0b54d558b0f1b07f4f819c00d9f68da76b004020133dcfb3fd0341d0975048100457400ce80a85a7444d0a44e0c448c69836010f10df8035f21e4db0e97611c37c09a6d505c16d7c3a4590f1b0,
0x971853406f00367da36b004020133dcfb3fd0341d0975048105d003084231681fb1d0fc685c6b6b33480db7dff36d06d735ad6067231bd5d86700367da36b004020133dcfb3fd0341d0975048105d003,
0x804cf73ecff40d07425d41204423b1cb90601a6dd7c05608ad48c421ffb84cb1d000d9f68da76b00402010eacf73ecff40d07425d412040115d0e808ec72e576b201a5f0e93008c421ffb84d132cc3,
0x8ec72e474c6c76ad40e7257c7fee104c9c6ddfd7ecfe1d000d9f68da76b004020133dcfb3fd0341d0975041743a02323076348a52aed883602250cb284c3952512e876001ffb84cb1d800d9f68dac01]
set_option maxRecDepth 100000 in
private def cert2 : List Nat := [
0x11c1fb1d6543c431305d19c510c03e163141c9642e46f05db2a30331d0c13d4bf302e05f01a04f1b6dc193faa48340fad5c9356e129ca1bfc614c44700367da36b004020133dcfb3fd0341d097504811,
0x3cc71aa6c7594670f8a40697c3000edcab54208c15800d9f68dac0100b3dcfb3fd0341d08561529615000d9f68da76b00402010eacf73ecff40d07425d412040115d0033a02115c230a85a65453aa5d1,
0x701bb24740002348ca416200b89fd2706f00367da36b004020133dcfb3fd0341d097504471c66c5b6861001083531d16000d9f68dac0100804cf73ecff40d07425d41204011084231504714dd107d23,
0x46c100457400c2348cf31c77234874b1acac706f40c5803c3e802e25dab5c68a3271040391c5f10080e6952e5f980ef1bc00d9f68dac0100804cf73ecff40d07425d4105d00308d231c7721846f0fb1a,
0x4c74b28a406c3ec687400367da369dac01008043ab3dcfb3fd0341d09750491b0417400ce8304f52fc1806900c75d5015785dd1c3d8c89a65959c7400367da369dac01008043ab3dcfb3fd0341d0975,
0x3cda31c4561bcc13d4bf303195f29d5907605c131d2e1b8d9f41cad28c3eb2a6683018069320cdacbfda74b5299cc1300023b22c90687600367da36b004020133dcfb3fd0341d09750417400c2311c1f,
0x8c5411c537441f48cf304c4f0df02aa6c75946705c405d8a46c00f06b1cad97c8a8c0160fa7f41300367da369dac01008043ab3dcfb3fd0341d0975040115d0033a02115c231505a11d9558c5307d23,
0x75872dcdf0599f9158c13d4bf162e34262831a2e2365c2e928bbef03801300367da5088a09ea88a02e928bbef03805800372422057f6002705600367da36b004020133dcfb3fd0341d09750481004421,
0xb18611b0db7e4060356604c00d9f68da76b00402010eacf73ecff40d07425d412040115d0033a02115c231505a11d9558c537441f48c131b0db018070357666b1dc6eb305d640601ac09dd621840702c,
0x4020133dcfb3fd0341d0975048100457400c2311dd11b0db01c0d66b1bacc18134930e5da6a8660b1f90c8490c800d9f68dac0100804cf73ecff40d07425d412040115d02311dd107d2304c4410ec4,
0x804cf73ecff40d07425d412040115d0030842315c5416847654530c840c6ab0acf0213c371100d05f54aa5f2171760a45d03c5bc717c8a8593483cb79b0414fa7f056000931004f3644000367da36b,
0x10f7613c00d9f68dac0100804cf73ecff40d07425d4105d003084571505a6545316040ac05e13c3715aa96982910000d9f68dac0100804cf73ecff40d07425d4105d0030790f2d2b016000d9f68dac01,
0x395424f24d16c0080dfe3305900367da36b004020133dcfb3fd0341d097504719b140e06d9ab186615800d9f68dac0100804cf73ecff40d07425d4105d0030842314c40c6b7bb201bb28f01758d7cc05,
0x61036697b5900b5dc0a3217c4005916ccc19f243612e5093c9067b37167c046c00367da369dab6b004020133dcfb3fd0341d097546d5d559609ae855b06700367da76adacea16f243d15d9b85b00367,
0x16d8b1645b00367da369dac0100804cf73ecff40d07425d51b16c6723e4e9489616c00d9f69dacea19f244b9424f248254969446700367da369dac01008043ab3dcfb3fd0341d097546c110845758c0d,
0x9a567964c8dd40502d7b16c00d9f68dac0100804cf73ecff40d07425d42115c0d0601716c0a0399ddd46c02c1a5e85b00367da369dac0100804cf73ecff40d07425d4100457400d6314d035f29d40164,
0x51004588b756699716754a592525824af2bd13e1b000d9f68da76b00402010eacf73ecff40d07425d41246c100457400ce808c47c6ab34700d061f31741706c156f59fc710316cbf300f65f01a401d5,
0x23e5219c00d9f68da76b004020133dcfb3fd0341d097546d1c80dfe4148f9486f00367da369dac01008043ab3dcfb3fd0341d09750491b040115d0033a023c6ab0471a3070c13d4bf300f65f2df99a52,
0xcff40d07425d51b1746f19c7150b24575565826ea14be19c00d9f68da76b00402010eacf73ecff40d07425d51b472f4c891658277c90b01c400d9f68da76b004020133dcfb3fd0341d097546d1c19d05,
0xcff40d07425d4100457400ce8084571505a11d9558c53160400cb1aac00d68c4f158431745b5d93a03d64c706cdc8d240c672a5005f0e933e5c30e624f941bd45b00367da369dab6b00402010eacf73e,
0xcff40d07425d410045743a00d060d240ca9279005f0e9028cf9709919f1c03d7605f755e80b19c00d9f68dac0100b3dcfb3fd0341d081b415767f2624d93e5064a19c00d9f68da76b00402010eacf73e,
0xcf73ecff40d07425d51b47105c8af456d1f4590e9dcb1bd4a526a6c2d95ea086c00367da36b004020133dcfb3fd0341d0975048105d003acc0d05db20cc366343a0e800d9f68da76b00402010eacf73e,
0xdac01008043ab3dcfb3fd0341d0975041743a11c416f098af22c0a130d169e259970bc1d000d9f68da76b00402010eacf73ecff40d07425d4105d0e8348e933e5c988991c400d9f68da76adac0100804,
0x11d9558c53160400cb1aac2b30344f061da158430a5f3a1c5d16c5cdc8d240ede19c3a5d93a6a00f59033c71b21bc6c4293e4e5141c57c051a51d0ab2807625656961500e800902434d47600367da369,
0x14c321784eac15a0e43200367da36b004020133dcfb3fd0341d09750401108c47100320e84d0e6c56d41706c614ac3200367da369dac0100804cf73ecff40d07425d41246c100457400c2108c571505a,
0x6c346d5b61383a000390d1f60d00012f7b10000d9f68dac0100804cf73ecff40d07425d4105d0034af1a134930e5f9569a609c3a00367da36b004020133dcfb3fd0341d09750417400c2115c5416995,
0xda36b004020133dcfb3fd0341d0975040115d0030c831180852131365a990a029035bb641760e41b6d44e00367da36b004020133dcfb3fd0341d097504810044320c5d11b46b1c1da058180e8406ed76,
0x1add9694140a400d9f68dac0100804cf73ecff40d07425d4100457400c320c44e0e8690a5bb7e45f1b48120197adc0d0e5900c400d9f68dac0100804cf73ecff40d07425d4105d003134296082900367,
0xd9f68dac0100804cf73ecff40d07425d412040115d0036d2b70a86b1c1da76454d89e9d8c8768c2c00367da36b004020133dcfb3fd0341d0975040115d0030c84e0a4310a0361031360a87adc1817c2c,
0x606217c600b04d10d8303439150310a82f6c98005d766a00f0f1a4689b075c65218873021f0a000d9f68dac0100804cf73ecff40d07425d41204011745da1ac3900367dac02010547a46821d990c400,
0xcff40d07425d4100457400c320a50f0a02a1482b1228ac4d8017f337906b1fb3774b3606f345d83b03c0c1542c00367da36b004020133dcfb3fd0341d0975048105d0030c82943c4b0a03610364c4e87,
0xcfb3fd0341d097504810044320a4280b1d1178391b46b1c016060346cc43105f50b000d9f68dac0100804cf73ecff40d07425d4320a50f0a0691502c79881ddde90629c0b000d9f68dac0100804cf73e,
0x7a4171a5cf0a400d9f68dac0100804cf73ecff40d07425d4120417400c320a50f0a02c1808521313a59950ac571e8311b7770629c109e905c6973c280010f799e1198417903100367da36b004020133d,
0x654261e9e178b77a70180b000d9f68dac0100804cf73ecff40d07425d4105d00315c54168536542b00367da36b004020133dcfb3fd0341d0975048105d00343c6021484a599515c7a0c46dddc18a7042,
0xd07425d412040115d00343c2c0a9d1b10391b46b1c04c10c16c09b2afc33791f615c300f9a3c51ed0180d1c864ad03100367da36b004020133dcfb3fd0341d09750417400c2843c2b08060214840a713,
0x5d0030a00601c0dacc510c1880d800d9f68dac0100b3dcfb3fd0341d08541a07ec51e40bc3400367da36b004020133dcfb3fd0341d09750417400f1b79c0d38da30c800d9f68dac0100804cf73ecff40,
0x4020133dcfb3fd0341d09750450f1508679f020dc44058177addb1e03b00367da36b004020133dcfb3fd0341d09750417400c540d9a3abc86145e70e800d9f68dac0100804cf73ecff40d07425d410,
0xa02a43c2c1a43a1c1d20ec445d84005c1b065bc09a87a28300e800d9f6b0100f031a411000d9f68dac0100804cf73ecff40d07425d4120417400c280a97605c1bc0978015880c02f7004000367da36b,
0x367da36b004020133dcfb3fd0341d0975040115d0030a10f0b069150200e85f1b77720313a59d20ec1879c2665440144630319262c090e800d9f68dac0100804cf73ecff40d07425d412040115d003,
0xb2b0ab83001d870c4000b0470c42c00367da36b004020133dcfb3fd0341d097504810044280a90f0b069150200d03a13046a71b405818d7437dddf51af61931d2d80440675e6f1810982c000820d034,
0xc5f61e03100367da36b004020133dcfb3fd0341d09750481004470211d10e800d9f68dac0100804cf73ecff40d07425d4105d02861d8601c3400367da36b004020133dcfb3fd0341d09750417400c28,
0x17c6d20a967099618c4800367da36b004020133dcfb3fd0341d0975040115d0030a0311a454080487486021484658310006b1c1f612000d9f68dac0100804cf73ecff40d07425d4120a02a0b01fafc3a,
0x2111c540c400d9f68dac0100804cf73ecff40d07425d4120417400c280a82c0d0300bd8264026018070357605dba6f01c0543112021ac8570b000d9f68dac0100804cf73ecff40d07425d4105d003,
0x6e81b12000d9f68dac0100804cf73ecff40d07425d4100457400d7c3034e0200a5e8170d0b40758ca4c340034fd4034d483400367da36b004020133dcfb3fd0341d0975041740180d65c47002cbd4c34,
0x133dcfb3fd0341d09750441776c7878acca4c3f3decb0fc00d9f68dac0100804cf73ecff40d07425d4120a1ba6f01c12c00d9f68dac0100804cf73ecff40d07425d412040110a82c2d01d6d035368b2,
0xa02a0b0510c1e761c3d0397c068146e03f00367da36b004020133dcfb3fd0341d097504810045740a02a0b031a581811c8418dd270b4d0517c30034648480fdbc12c980c00561c3400367da36b00402,
0x6f1b2c601a79d7c0f40a0398a0fc00d9f68dac0100804cf73ecff40d07425d4100457400c2806047655965d9c51e1e2aa83d0258a0140e5dd7c0504800367da36b004020133dcfb3fd0341d097504811,
0xdac0100804cf73ecff40d07425d412040115d0030a02a0b0181a45411c346543f2d01d6d1be0d42f369876f0c70d000d9f68dac0100804cf73ecff40d07425d412040115d0030a02a0b0476583f12017,
0x5c220c0426bd870680e5f00e00367da36b004020133dcfb3fd0341d0975048100457400c2a0b29606054200470d10fa71e778b020dc510f35905f546c35871414d54785f18c6540a18d920dc00d9f68,
0xdc00d9f68dac0100804cf73ecff40d07425d4105d0031ac706802200367da36b004020133dcfb3fd0341d0975048100457400c280a82c0c45f1b482ddf13060260dc3a746b8655960ac351e80dafdf2,
0x804cf73ecff40d07425d412040115d0030a02a0c40e93c2268da01e19e0ddbcafce3930980d1d21803700367da36b004020133dcfb3fd0341d09750417400c28058175e1766bc0f0241c5dea374c14,
0x2103a111d2721a221863301db1e1e2b303d3eecb87a212783a00367da36b004020133dcfb3fd0341d097504810045740a02a0c40e14430a1d870980501e4f08837211d2261bc6bc170dc00d9f68dac01,
0xd07425d4100457400c310383768c690d060689db300781d6aad6f55d603c00367da36b004020133dcfb3fd0341d0975041c30d03400367da36b004020133dcfb3fd0341d097504011058175d80f22470,
0xd0341d0975040115d0030b0310381605f545d80f0e9a30f06b1b9db714600e8000a8370fc860f03c00367da36b004020133dcfb3fd0341d097504810045d17c87a0fc00d9f68dac0100804cf73ecff40,
0xdac0100804cf73ecff40d07425d4100457400c2a0c40e0dc4b68ce30f03f1a434748600fc00d9f68dac0100804cf73ecff40d07425d4105d0280c40e088bd0142f61c3c00367da36b004020133dcfb3f,
0x5d4100457400c3f65862181d20fc00d9f68dac0100804cf73ecff40d07425d41004489211d20fc00d9f68dac0100804cf73ecff40d07425d412040110a8310dc3a6cb1812c3f22470211d20e800d9f68,
0x1f3861f390c02f729f81a03a00367da36b004020133dcfb3fd0341d0975048105d0030a02a0b0310dd820983a018070357661c170bdb212c350fc6b2b9e50dc00d9f68dac0100804cf73ecff40d0742,
0xdc850e9c8744680dc00d9f68dac0100804cf73ecff40d07425d4120417400c2a0b03103b3a1f8851c03a68cdb21c3c0e4450d4166c83a00367da36b004020133dcfb3fd0341d0975040115d0280a80e,
0x804cf73ecff40d07425d4105d0032143a1c1a336c2221f330e7343b7350f000d9f68dac0100804cf73ecff40d07425d41204011721d11a03a00367da36b004020133dcfb3fd0341d09750481004431,
0xc3103806037380d97665b39a7062180187757906c3600367da36b004020133dcfb3fd0341d0975040115d0280a831038371f8850e8700f00601f385db3905dcac0868620300bdf80fc00d9f68dac01,
0xd800c08427944110400d9f68dac0100804cf73ecff40d07425d4110581776c4500367da36b004020133dcfb3fd0341d097504810c09b27943310800d9f68dac0100804cf73ecff40d07425d41004574,
0xa7016060419303b00367da36b004020133dcfb3fd0341d09750417400c310dc602131370d95098181ea9c7884200367da36b004020133dcfb3fd0341d09750a8310dc3f1ac700d8db1041605c4571460,
0xd9f68dac0100804cf73ecff40d07425d412040115d0030a02a0b03103b3a0dc3f0d842744697483b111761001706c196f026a1e8a0c03000367da36b004020133dcfb3fd0341d097504810045d10ec86,
0x217c0dcc13da1084cc9020000dcc98761c3fc370021a866112783700367da36b004020133dcfb3fd0341d097504810045740a02a0b03143cb4074da12dbcb10697486b1c0ae161f70bd8701cc70d800,
0x75826d0260d4082143ab107021c5802000d9f68dac0100804cf73ecff40d07425d412040115d0030a02a0b0310383043cb4074da6f1ba0d86021195658e31e80d2c9f3aaabf31c3d0d1876286b0882f,
0xdac0100804cf73ecff40d07425d4100457400c2c0c40e020571505a0ad9568c39160620180dce018ce9765e73906ddd02000d9f68dac0100804cf73ecff40d07425d412040115d0030a82c0c43043cb4,
0xcfb3fd0341d0975040115d0030a00808c7e2148215c54655a3160391880601c0dce016061765e41b056c67771cce73a7e843133026ce910cc0b7daad0f86a19072a755c30290165453fe0503800d9f68,
0xda36b004020133dcfb3fd0341d0975040115d0030a0231f8852080e09b3a0f006037385db3905f74c0818599791041b38ddd654620a800da36b021e67906993f350e733cd02600367da36b004020133d,
0xcff40d07425d412040115d00308c7e21482b1006037385d979ce41b0576f776bb93c3ed79f8d7c2f00367da36b004020133dcfb3fd0341d09750417400c0808c82655a3ac062ce03ece5eedbc2c00367,
0x21dca68f39ce02c00367da36b004020133dcfb3fd0341d0975048100457400c0808c7e2143a208700382a0e6c405818d742c38c2f6835ed7df82f43e0e1516c862097130a800d9f68dac0100804cf73e,
0x3800d9f68dac0100804cf73ecff40d07425d4105d0030a0231f8850e8821c00e09b3a0b0390a818d749b12427a2c0d68cdb680bdd7b5f03800d9f68dac0100804cf73ecff40d07425d4100457400c68,
0x61be5e02e015870a800d9f68dac0100804cf73ecff40d07425d4100457400c0843c1d1631a2181b5dac56ec3508c00d9f68dac0100804cf73ecff40d07425d412044232143a1c00e0790f07458b1087,
0xb702f0000e8de2f8d0b50b000d9f68dac0100804cf73ecff40d07425d4105d0030200e0a9907e44717c2a00367da36b004020133dcfb3fd0341d0975048100457400c280200e6d2c60d6c51841b0f424,
0x457400c280200e0790f2d01d609b4b13191a454302c608c70720630a880219f9112b17b9760f41b821874942c460e50bf0b5cf2434edc884ac08c00d9f68dac0100804cf73ecff40d07425d40840907,
0x133dcfb3fd0341d09750482861d8a0bb256df260b000d9f68dac0100804cf73ecff40d07425d4100440803823224707a5e67203d18ddf0a800d9f68da76adac01008043ab3dcfb3fd0341d097504810,
0xd0975048100457400c280202f5d80f0331c6272502726679b81e072065db02400d9f68dac0100804cf73ecff40d07425d4120417400c280200e05ce3090180b00501d782bc156e02f00367da36b00402,
0x986e05818cd027cd6c42ec0700367da36b004020133dcfb3fd0341d0975040115d0030200e7a5e61283dce9dfcab290244468d7601c0dce02cce4187757906c0700367da36b004020133dcfb3fd0341,
0xcfb3fd0341d0975040115d0030202301c571505a655a30e4620180dce0187e9765e73a06f397740600367da36b004020133dcfb3fd0341d0975048100457400c0e08c2a01c6993c621fdd10e733c4d95,
0x185f1b777a59d10606915080749e911e8101e995e063015df61c2d01800d9f68dac0100804cf73ecff40d07425d4120a008039e906c1c5d80f6ec3d77db862751d3750d380700367da36b004020133d,
0xd9f68dac0100804cf73ecff40d07425d410044280200e08c067a44c11a9cc66c60581830377b45e63f43db35df0906b1c9d002400d9f68dac0100804cf73ecff40d07425d412040115d0030a00803823,
0xcf73ecff40d07425d4105d00308c060246993c6222439ccd9505b3415ce3cd4ed01800d9f68dac0100804cf73ecff40d07425d4105d0030200e0180915c54169950e45f061a31100d5db1b53c4c02400,
0x133dcfb3fd0341d09750417400c280200e0182b08060211950a69c0f4160602438c0900367da36b004020133dcfb3fd0341d0975048110a006084571505a1601f04c4c142c401800d9f68dac0100804,
0x5d4105d0030a00e0182b08060211960341606318ddc3203000d9f68dac0100804cf73ecff40d07425d4105d0030a008038060ac2018084c4d951e90f0a427025e97887f2444138c0900367da36b00402,
0x6d00c04c17d51c5d546e679c31cdc20517c302d0334fa8580c00367da36b004020133dcfb3fd0341d09750417400c28038060ac201808465596034e3c61e704c00d9f68dac0100804cf73ecff40d0742,
0x133dcfb3fd0341d0975048105d0030a008038060ac20180846540c0b42eb0416060e30900c00367da36b004020133dcfb3fd0341d0975048100457400c28038060ac2018084c4d956587a035e209756,
0xd09750417400c28038060ac20180846547a3dcfa8681900367da36b004020133dcfb3fd0341d0975048105d0030a008038060ac2018084655961e80d025916ec0b5d99e05c6d73c1300367da36b00402,
0x6400d9f68dac0100804cf73ecff40d07425d412040115d0030a00e0182b080602119565a991e80d0246ddddcf0601771473708145f00a62819b91344310d8f41400367da36b004020133dcfb3fd0341,
0x804cf73ecff40d07425d4105d0030a00e0182b0806021196a645c67dbd336de8750407000d9f68dac0100804cf73ecff40d07425d4105d0030a0060ac20180846547acbf48cc349cc74accb4bb974c,
0xd9f68dac0100804cf73ecff40d07425d412040115d0030a00e0182b0806021313655961e80d0246993c7f0158704c27030b407525171f27e1b40b8350519ecbb47064e3071c571c1801400d9f68dac01,
0x4020133dcfb3fd0341d09750417400c28038060ac2018084655961e80d0159e87a193301300367da36b004020133dcfb3fd0341d09750417400c280200e0182b0806021195a640538e4bb281b03000,
0x39322c917204c00d9f68da76b00402010eacf73ecff40d07425d41246c100457400ce80a00e0182b080602119565a991e80d47018055036780bdd40a3217c069006e0132fcf69666952c0a00367da36b,
0x8c4b706400d9f68dac0100804cf73ecff40d07425d4105d0030a00e0182b08060212992fcf62db058d41400367da369dac01008043ab3dcfb3fd0341d097546c105d0030a00e0182b080602119565914,
0xc280200e0182b080602131365596a647a034090141e2d19038c1b67dbdc71030286d73c13064d64923802800d9f68dac0100804cf73ecff40d07425d4105d0030a00e0182b08060211951e8058d637,
0x38c0c0600a5d9c56b80f1ad25c71cf0641ab8edf4140a00367da36b004020133dcfb3fd0341d09750417400c28038060ac2018084658d240c1306800d9f68dac0100804cf73ecff40d07425d41204174,
0xc280200e0182b080602119565a9903409078b4075906d03538c0a0f42406293055556e00a00367da36b004020133dcfb3fd0341d0975048100457400c280200e0182b0806021313656991e8090141d,
0x1417349c7064e40685cb7905ba51643a3c05400d9f68dac0100804cf73ecff40d07425d4105d0030a008038060ac2018084a6405b8edf4140c00367da36b004020133dcfb3fd0341d09750481004574,
0x65596a647a034090141e2d01d641b40d40a058175d9aea4c0f4971c030d205486172de416e94590e8f63c3900a00367da36b004020133dcfb3fd0341d09750417400c28038060ac201808465596a647a,
0x133dcfb3fd0341d09750417400c280200e0182b080602119565a991e80d02405029e926c07c706d0899e02c0b00367da36b004020133dcfb3fd0341d0975048100457400c280200e0182b0806021313,
0x804cf73ecff40d07425d4120417400c280200e0182b080602131365596a647a034090140a7a49b01f1c03d7605ce302dc3ae9cfc62d1b3cd328d0440accc14138e4194990b8f40c00367da36b00402,
0x367da36b004020133dcfb3fd0341d0975048105d0030a008038060ac2018084656991e8090140a7a49b01f1c03d7605ce302dc373c0c304f50501300400d9f68dac01]

private def cert : List Nat := cert0 ++ cert1 ++ cert2

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2.refute 10 10 1023 63 866 81 0x1f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4800000352000007f4800001b5200000000000000000000000000000000000000000000000c892000000c48000000000000000000000000000000000000000000000000000000000000000000000000195200000000000000352000000d4800001892000007f4800000000000000000000000000f4ae5f610000000000000000001000300000000000800000007e11a801056010200fff1c10010000f7ff60ec3000000fff0794379e000000eb86a4b6000000080480a3004ead00804c023000ead0000200000002000000000000005204100a8b16530000000c0000007c8d7fafaf339200083048020000ee910e80800810fb65c6b02c0008fffdc271a80030fffbbff9400000fff3de9ff56d380003df9ff5e938000ea5601a8fc0000ea5601a8fe00000200001c4a7000041100000780080010044086040003051299400590400208cca086040003259f5b48ef9bf834280012000000000000a0000000030e3e0a9850000030e3e0ed872000030180000901000000c0000680000004cdc0c10d0388004cdc0c06de788004c0000000000400020000800080080008b020089c000f6fe5ff077b685ffffffffffffff7ffffffffffeff60953300000150846048c700012a _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2.cert (by decide +kernel) a hF hC
